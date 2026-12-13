/* One certificate on stdin. Standalone C11 with checked 128-bit arithmetic. */
#include <stdio.h>
#include <stdlib.h>

typedef __int128 Int;
typedef struct { Int n, d; } Q;

static void need(int ok) {
    if (!ok) {
        puts("REJECT");
        exit(1);
    }
}

static Int times(Int a, Int b) {
    Int r;
    need(!__builtin_mul_overflow(a, b, &r));
    return r;
}

static Int plus(Int a, Int b) {
    Int r;
    need(!__builtin_add_overflow(a, b, &r));
    return r;
}

static Int magnitude(Int a) {
    return a < 0 ? times(a, -1) : a;
}

static Int gcd128(Int a, Int b) {
    while (b) {
        Int t = a % b;
        a = b;
        b = t;
    }
    return a;
}

static Q reduced(Int n, Int d) {
    need(d > 0);
    Int g = gcd128(magnitude(n), d);
    return (Q){n / g, d / g};
}

static Q q(long long x) { return (Q){x, 1}; }
static Q neg(Q x) { return (Q){times(-1, x.n), x.d}; }
static int sign(Q x) { return (x.n > 0) - (x.n < 0); }
static int equal(Q x, Q y) { return x.n == y.n && x.d == y.d; }

static Q add(Q x, Q y) {
    Int g = gcd128(x.d, y.d);
    return reduced(plus(times(x.n, y.d / g), times(y.n, x.d / g)),
                   times(x.d / g, y.d));
}

static Q sub(Q x, Q y) { return add(x, neg(y)); }

static Q mul(Q x, Q y) {
    Int g = gcd128(magnitude(x.n), y.d), h = gcd128(magnitude(y.n), x.d);
    return reduced(times(x.n / g, y.n / h), times(x.d / h, y.d / g));
}

static Q divide(Q x, Q y) {
    need(y.n != 0);
    return mul(x, (Q){times(sign(y), y.d), magnitude(y.n)});
}

/* Canonical ASCII. A zero sentinel follows the payload, never inside a token. */
static unsigned char record[65537];
static size_t cursor;

static Int digits(void) {
    size_t start = cursor;
    Int x = 0;
    while (record[cursor] >= '0' && record[cursor] <= '9') {
        need(cursor - start < 37);
        x = plus(times(x, 10), record[cursor++] - '0');
    }
    need(cursor > start && (cursor == start + 1 || record[start] != '0'));
    return x;
}

static Q read_q(void) {
    need(record[cursor] == ' ');
    ++cursor;
    int negative = record[cursor] == '-';
    cursor += negative;
    Int n = digits(), d = 1;
    if (negative) {
        need(n != 0);
        n = times(-1, n);
    }
    if (record[cursor] == '/') {
        ++cursor;
        d = digits();
        need(d > 1 && gcd128(magnitude(n), d) == 1);
    }
    return (Q){n, d};
}

static int read_int(int lo, int hi) {
    Q x = read_q();
    need(x.d == 1 && x.n >= lo && x.n <= hi);
    return (int)x.n;
}

static void expect(Q x) { need(equal(x, read_q())); }
static void expect_int(long long n) { expect(q(n)); }

/* Bound numerators after lifting to a common grid. These limits leave
   headroom for order-four minors and products of three Schur entries. */
static void read_grid(Q *bars, int count, int limit) {
    Int grid = 1;
    for (int i = 0; i < count; ++i) {
        bars[i] = read_q();
        need(bars[i].d <= limit && magnitude(bars[i].n) <= limit);
        grid = times(grid / gcd128(grid, bars[i].d), bars[i].d);
        need(grid <= limit);
    }
    for (int i = 0; i < count; ++i)
        need(times(magnitude(bars[i].n), grid / bars[i].d) <= limit);
}

#include "hodge.inc"
#include "geometry.inc"
#include "diameter.inc"

int main(void) {
    size_t len = fread(record, 1, sizeof record, stdin);
    need(!ferror(stdin) && len >= 2 && len < sizeof record && record[len - 1] == '\n');
    int tag = record[0];
    cursor = 1;
    if (tag == 'H' || tag == 'L') {
        verify_hodge(tag == 'L');
    } else if (tag == 'D') {
        verify_diameter();
    } else {
        need(tag == 'G' || tag == 'K' || tag == 'A');
        verify_geometry(tag);
    }
    need(cursor == len - 1);
    puts("ACCEPT");
    return 0;
}
