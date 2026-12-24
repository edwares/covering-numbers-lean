#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
for name in certificate links appendix constructions; do
  (cd checks && python3 -B "$name.py") > "$tmp/$name.log"
  diff -u "logs/$name.log" "$tmp/$name.log"
done
python3 -B independent/marked.py > "$tmp/marked.log"
python3 -B independent/replay_extra.py independent/standalone.cpp > "$tmp/full.cpp"
g++ -std=c++17 -O3 -Wall -Wextra -D_GLIBCXX_ASSERTIONS -ftrapv "$tmp/full.cpp" -o "$tmp/full"
"$tmp/full" > "$tmp/full.log"
for name in marked full; do
  diff -u "logs/$name.log" "$tmp/$name.log"
done
echo "All six numerical logs match."
