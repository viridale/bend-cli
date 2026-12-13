#!/usr/bin/env bash
# Purpose: `bend <file> --check-only` with an exact allowlist for known
#   foreign-effect diagnostics, so unexpected, @unsafe, or stale defs stay visible.
# Expected output: nothing per clean file, the remaining output of each other
#   file under a "== <file>" line, then "chk: <n> ok, <m> with errors";
#   exit 0 when every file is clean, else 1.
# Run: tools/chk.sh [-e expected.tsv] [file.bend...]
#
# With no files it checks every .bend file in the repo but PROOF.bend files
# (bend PROOF.bend checks those), skipping .git, .claude, tmp and build.
# Defaults to tools/chk-expected.tsv, with one
# <repo-relative file><TAB><listed def> per line.
# Only those exact foreign-effect diagnostics are hidden (and each listed def
# for a checked file must appear); blank lines and lines beginning with # are
# ignored.
# - "N TODOs found" in a LAWS.bend, when N is its number of laws.
set -euo pipefail

root=$(cd "$(git rev-parse --show-toplevel)" && pwd -P)
want_bend=$(cat "$root/BEND_VERSION" 2>/dev/null || true)
have_bend=$(bend version 2>/dev/null | awk '{print $2}' || true)
if [ -n "$want_bend" ] && [ -n "$have_bend" ] && [ "$have_bend" != "$want_bend" ]; then
  printf 'chk.sh: repo pins Bend %s; installed Bend is %s\n' "$want_bend" "$have_bend" >&2
fi

usage() { echo 'usage: tools/chk.sh [-e expected.tsv] [file.bend...]' >&2; exit 2; }
expected_file=$(dirname "${BASH_SOURCE[0]}")/chk-expected.tsv
while getopts e: opt; do
  case $opt in e) expected_file=$OPTARG ;; *) usage ;; esac
done
shift $((OPTIND - 1))
expected_rows=''
if [ -n "$expected_file" ]; then
  [ -r "$expected_file" ] || { echo "chk: cannot read $expected_file" >&2; exit 2; }
  while IFS=$'\t' read -r path name extra || [ -n "${path:-}${name:-}${extra:-}" ]; do
    [[ $path == \#* || -z $path ]] && continue
    if [ -z "${name:-}" ] || [ -n "${extra:-}" ]; then
      echo "chk: expected tab-separated file and def in $expected_file" >&2
      exit 2
    fi
    expected_rows+="$path"$'\t'"$name"$'\n'
  done <"$expected_file"
fi
if [ $# -eq 0 ]; then
  cd "$root"
  files=()
  while IFS= read -r f; do files+=("$f"); done < <(
    find . \( -path ./.git -o -path ./.claude -o -path ./tmp -o -path ./build \) -prune \
      -o -name '*.bend' ! -name PROOF.bend -print | LC_ALL=C sort)
else
  files=("$@")
fi

ok=0 bad=0
for file in "${files[@]}"; do
  [ -r "$file" ] || { echo "chk: cannot read $file" >&2; bad=$((bad + 1)); continue; }
  file_key=$(cd "$(dirname "$file")" && pwd -P)/$(basename "$file")
  case $file_key in "$root"/*) file_key=${file_key#"$root"/} ;; esac
  out=$(bend "$file" --check-only 2>&1 </dev/null) && rc=0 || rc=$?
  keep=()
  seen_rows=''
  listing=0 todo_ok=0 suppressed=0
  if [ "$(basename "$file")" = LAWS.bend ]; then
    n=$(LC_ALL=C grep -c '^law ' "$file" || true)
    [[ $out == *"Error: $n TODOs found."* || $out == *"Error: $n TODO found."* ]] && todo_ok=1
  fi
  while IFS= read -r line; do
    case $line in
      'Error: '*' defs rely on unsafe or foreign code:'|'Error: '*' def relies on unsafe or foreign code:')
        listing=1; continue ;;
      'defs that depend on '*': '*)
        if [ "$listing" = 1 ]; then
          on=${line%%: *}
          IFS=, read -r -a names <<<"${line##*: }"
          for name in "${names[@]}"; do
            name=${name# }
            row="$file_key"$'\t'"$name"
            if [ "$on" = 'defs that depend on foreign effects' ] &&
              [[ $'\n'"$expected_rows" == *$'\n'"$row"$'\n'* ]]; then
              suppressed=1
              seen_rows+="$row"$'\n'
            else
              keep+=("- $name: ${on#defs that }")
            fi
          done
          continue
        fi ;;
      'Hint: '*)
        # It repeats the listed names.
        if [ "$listing" = 1 ]; then continue; fi ;;
      *) listing=0 ;;
    esac
    case $line in
      'SOME PROOFS FAIL'|'ALL PROOFS CHECK'|'Use --verdict for mathematical validity.') continue ;;
      'Error: '*' TODOs found.'|'Error: '*' TODO found.'|'The code is incomplete, and not a valid proof yet.')
        if [ "$todo_ok" = 1 ]; then suppressed=1; continue; fi ;;
    esac
    keep+=("$line")
  done <<<"$out"
  while IFS=$'\t' read -r path name; do
    [ -n "$path" ] && [ "$path" = "$file_key" ] || continue
    row="$path"$'\t'"$name"
    if [[ $'\n'"$seen_rows" != *$'\n'"$row"$'\n'* ]]; then
      keep+=("- $name: expected foreign effect not reported")
    fi
  done <<<"$expected_rows"
  if [ "${#keep[@]}" -eq 0 ] && { [ "$rc" = 0 ] || [ "$suppressed" = 1 ]; }; then
    ok=$((ok + 1))
  else
    echo "== $file (exit $rc)"
    if [ "${#keep[@]}" -gt 0 ]; then printf '%s\n' "${keep[@]}"; fi
    bad=$((bad + 1))
  fi
done
echo "chk: $ok ok, $bad with errors"
[ "$bad" -eq 0 ]
