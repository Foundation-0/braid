#!/bin/sh
# Serial execution. All build products go to a fresh temporary directory.
set -eu
cd "$(dirname "$0")"
export CUDA_VISIBLE_DEVICES="" LC_ALL=C
sha256sum -c SHA256SUMS
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
gcc -std=c11 -O3 -Wall -Wextra -Werror verify.c -o "$work/verify"
gcc -std=c11 -O1 -g -Wall -Wextra -Werror -fno-omit-frame-pointer -no-pie \
    -fsanitize=address,undefined -fno-sanitize-recover=all verify.c -o "$work/sanitized"
export ASAN_OPTIONS=detect_leaks=1:halt_on_error=1
export UBSAN_OPTIONS=halt_on_error=1:print_stacktrace=1
python3 -I -B suite.py "$work/verify" > "$work/base"
python3 -I -O -B suite.py "$work/verify" > "$work/optimized"
python3 -I -B -W error suite.py "$work/verify" > "$work/strict"
python3 -I -O -B -W error suite.py "$work/sanitized" > "$work/sanitized.out"
for other in optimized strict sanitized.out; do
    cmp "$work/base" "$work/$other"
done
cat "$work/base"
sha256sum < "$work/base"
for cert in examples/*.cert; do
    python3 -I -B certify.py < "$cert" > "$work/result"
    "$work/verify" < "$cert" | cmp "$work/result" -
    grep -qx ACCEPT "$work/result"
done
echo "Byte-identical results across four interpreter modes, including ASan and UBSan"
