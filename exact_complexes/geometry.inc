/* Exact checks for signed squared separations. Matrices retain vertex indices.
   Bit 0 is dropped for the anchored Gram, bit 5 is the border in the K5 test. */
typedef struct { Q a[7][7]; } GeoMatrix;
typedef struct { int pos, neg; Q det; } GeoInertia;

/* Laplace expansion on the first remaining row, including nonsymmetric minors. */
static Q geo_minor(const GeoMatrix *m, unsigned rows, unsigned cols)
{
    if (!rows)
        return q(1);
    int i = __builtin_ctz(rows);
    Q det = q(0);
    int parity = 0;
    for (unsigned left = cols; left; left &= left - 1, parity ^= 1) {
        int j = __builtin_ctz(left);
        if (sign(m->a[i][j])) {
            Q cofactor = geo_minor(m, rows & (rows - 1), cols ^ (1u << j));
            Q term = mul(m->a[i][j], cofactor);
            det = parity ? sub(det, term) : add(det, term);
        }
    }
    return det;
}

/* Sum principal minors by order. Since a real symmetric matrix has only
   real eigenvalues, Descartes' variations for det(tI - G) and det(tI + G)
   count the positive and negative eigenvalues exactly (skip zero terms). */
static GeoInertia geo_inertia(const GeoMatrix *g, unsigned mask)
{
    Q e[5];
    int n = __builtin_popcount(mask);
    for (int i = 0; i <= n; ++i)
        e[i] = q(0);
    for (unsigned k = mask; k; k = (k - 1) & mask) {
        int i = __builtin_popcount(k);
        e[i] = add(e[i], geo_minor(g, k, k));
    }
    GeoInertia result = {0, 0, e[n]};
    int last_p = 1, last_n = 1;
    for (int i = 1; i <= n; ++i) {
        int s = sign(e[i]);
        if (s) {
            int p = (i & 1) ? -s : s;
            result.pos += p != last_p;
            result.neg += s != last_n;
            last_p = p;
            last_n = s;
        }
    }
    return result;
}

typedef struct { Q a, b, c; } GeoRegion;

static int geo_nonempty(GeoRegion r)
{
    if (sign(r.a) < 0)
        return sign(sub(mul(r.b, r.b), mul(q(4), mul(r.a, r.c)))) >= 0;
    return sign(r.a) || sign(r.b) || sign(r.c) >= 0;
}

static void geo_check_region(GeoRegion r, Q trial, int feasible)
{
    Q value = add(mul(add(mul(r.a, trial), r.b), trial), r.c);
    need((sign(value) >= 0) == feasible);
    expect(r.a);
    expect(r.b);
    expect(r.c);
}

/* Schur out a maximal nonsingular principal subblock of B. For each
   remaining base direction the diagonal is now zero. Its couplings to
   U,V form a row of T. Only the apex off-diagonal is free. */
static void geo_completion(const GeoMatrix *g, GeoInertia base, GeoInertia full, Q trial)
{
    unsigned pivot = 6u;
    if (!sign(base.det))
        pivot = sign(g->a[1][1]) ? 2u : (sign(g->a[2][2]) ? 4u : 0u);
    Q d = geo_minor(g, pivot, pivot);
    unsigned u = pivot | 8u, v = pivot | 16u;
    unsigned active = 0;
    for (unsigned row = 2; row <= 4; row <<= 1) {
        if (pivot & row)
            continue;
        if (sign(geo_minor(g, pivot | row, u)) || sign(geo_minor(g, pivot | row, v)))
            active = pivot | row;
    }

    GeoRegion all = {q(0), q(0), q(0)}, empty = {q(0), q(0), q(-1)};
    GeoRegion euclidean = empty, lorentz = empty;
    if (!active) {
        /* -4 det(R) = D^2 - 2 center D + c for the two normal vectors.
           Recover c from the principal border at the supplied trial. */
        Q center = add(trial, mul(q(2), divide(geo_minor(g, u, v), d)));
        Q b = mul(q(-2), center);
        Q value = mul(q(-4), divide(geo_minor(g, u | v, u | v), d));
        Q c = sub(value, mul(trial, add(trial, b)));
        GeoRegion outside = {q(1), b, c}, inside = {q(-1), neg(b), neg(c)};
        int su = sign(d) * sign(geo_minor(g, u, u));
        int sv = sign(d) * sign(geo_minor(g, v, v));
        if (su >= 0 && sv >= 0) {
            if (!base.neg)
                euclidean = inside;
            if (base.neg == 1)
                lorentz = inside;
        }
        /* With a positive base of rank < 2 only two negative eigenvalues
           can overflow the remaining signature. At rank 2 it is split. */
        if (!base.neg)
            lorentz = (base.pos == 2 || (su < 0 && sv < 0)) ? outside : all;
    } else if (!base.neg && (pivot || !sign(geo_minor(g, 6u, 24u)))) {
        /* Each rank of T forces one positive and one negative direction.
           In the rank-one case, -d times the augmented determinant is
           the form on ker T scaled by d^2. Its slope is the product of
           the two mixed borders, even if their row order flips a sign. */
        Q slope = mul(geo_minor(g, active, u), geo_minor(g, active, v));
        Q value = neg(mul(d, geo_minor(g, active | u | v, active | u | v)));
        if (sign(slope)) {
            Q b = q(sign(slope));
            lorentz = (GeoRegion){q(0), b, mul(b, sub(divide(value, slope), trial))};
        } else if (sign(value) >= 0) {
            lorentz = all;
        }
    }
    expect_int(geo_nonempty(euclidean));
    expect_int(geo_nonempty(lorentz));
    geo_check_region(euclidean, trial, full.neg == 0);
    geo_check_region(lorentz, trial, full.neg <= 1 && full.pos <= 3);
}

static void geo_five(GeoMatrix *bars, const GeoMatrix *g, int missing)
{
    for (int i = 0; i < 5; ++i)
        bars->a[5][i] = bars->a[i][5] = q(1);
    bars->a[5][5] = q(0);
    GeoInertia full = geo_inertia(g, 30u);
    int proper_psd = 1;
    for (unsigned k = 1; k <= 31; ++k) {
        int count = __builtin_popcount(k);
        if (count < 2)
            continue;
        Q cm = geo_minor(bars, k | 32u, k | 32u);
        expect(cm);
        /* Every principal minor of each four-point Gram occurs here.
           On s vertices, CM = (-1)^s 2^(s-1) det Gram. */
        if (k < 31) {
            if (((count & 1) ? -sign(cm) : sign(cm)) < 0)
                proper_psd = 0;
        } else {
            need(equal(cm, mul(q(-16), full.det)));
        }
    }
    expect_int(full.pos);
    expect_int(full.neg);
    expect_int(4 - full.pos - full.neg);
    expect_int(full.neg == 0);
    expect_int(full.pos <= 3 && full.neg <= 1);
    expect_int(proper_psd);
    expect_int(proper_psd && full.neg > 0);
    if (!missing)
        return;

    /* The mixed border has determinant (M - d D)/2. */
    GeoInertia base = geo_inertia(g, 6u);
    Q d = base.det;
    Q hu = geo_minor(g, 14u, 14u), hv = geo_minor(g, 22u, 22u);
    Q mixed = geo_minor(g, 14u, 22u);
    Q f = mul(q(-4), mul(d, full.det));
    Q m = add(mul(d, bars->a[3][4]), mul(q(2), mixed));
    need(equal(f, mul(q(4), sub(mul(mixed, mixed), mul(hu, hv)))));
    expect(d);
    expect(hu);
    expect(hv);
    expect(m);
    expect(f);
    expect_int(!sign(f));

    geo_completion(g, base, full, bars->a[3][4]);
}

static void geo_apices(const GeoMatrix *g, int b)
{
    unsigned mask = (1u << b) - 2u;
    GeoInertia base = geo_inertia(g, mask);
    need(sign(base.det) != 0);
    expect(base.det);
    expect_int(base.pos);
    expect_int(base.neg);

    /* Obtain each normal inner product as an augmented minor divided by
       the base determinant. Pair and triangle tests include zero heights. */
    GeoMatrix residual;
    Q diagonal = q(1), triangle = q(1);
    for (int i = 0; i < 3; ++i) {
        unsigned row = mask | (1u << (b + i));
        for (int j = i; j < 3; ++j) {
            unsigned col = mask | (1u << (b + j));
            Q r = divide(geo_minor(g, row, col), base.det);
            residual.a[i][j] = residual.a[j][i] = r;
            if (i == j) {
                expect(r);
                diagonal = mul(diagonal, r);
            } else {
                triangle = mul(triangle, r);
            }
        }
    }
    for (int i = 0; i < 3; ++i)
        for (int j = i + 1; j < 3; ++j)
            expect(residual.a[i][j]);
    int rank_one_or_less = equal(triangle, diagonal);
    for (int i = 0; i < 3; ++i)
        for (int j = i + 1; j < 3; ++j) {
            Q r = residual.a[i][j];
            int ok = equal(mul(r, r), mul(residual.a[i][i], residual.a[j][j]));
            expect_int(ok);
            rank_one_or_less &= ok;
        }
    expect(triangle);
    expect(diagonal);
    expect_int(equal(triangle, diagonal));

    /* Independently check the rank criterion, then apply inertia additivity. */
    GeoInertia normal = geo_inertia(&residual, 7u);
    need(rank_one_or_less == (normal.pos + normal.neg <= 1));
    int p = base.pos + normal.pos, n = base.neg + normal.neg;
    expect_int(n == 0 && p <= b);
    expect_int(n <= 1 && p <= b - 1);
}

static void verify_geometry(int tag)
{
    int b = tag == 'A' ? read_int(2, 4) : 2;
    int count = b + 3;
    GeoMatrix bars, g;
    Q values[21];
    int index = 0;
    read_grid(values, count * (count - 1) / 2, tag == 'A' ? 100 : 10000);
    for (int i = 0; i < count; ++i) {
        bars.a[i][i] = q(0);
        for (int j = i + 1; j < count; ++j)
            bars.a[i][j] = bars.a[j][i] = values[index++];
    }
    for (int i = 1; i < count; ++i)
        for (int j = i; j < count; ++j) {
            Q sum = add(bars.a[0][i], bars.a[0][j]);
            g.a[i][j] = g.a[j][i] = divide(sub(sum, bars.a[i][j]), q(2));
        }
    if (tag == 'A')
        geo_apices(&g, b);
    else
        geo_five(&bars, &g, tag == 'K');
}
