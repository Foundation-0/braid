/* Labelled integral lengths. A four-point restriction has a 3 by 3
   anchored Gram. Positive lengths and all triangle inequalities give
   nonnegative principal minors of orders one and two. Its determinant
   therefore decides PSD, and strict positivity decides definiteness.
   Once all five restrictions pass, every proper principal minor of the
   full Gram is nonnegative, so only its determinant remains. */

static long long diameter_minor(long long g[4][4], int first_row, int omit) {
    /* Three successive rows, with column omit deleted. */
    int cols[3], n = 0;
    for (int c = 0; c < 4; ++c)
        if (c != omit) cols[n++] = c;
    int i = cols[0], j = cols[1], k = cols[2];
    long long *a = g[first_row], *b = g[first_row + 1], *c = g[first_row + 2];
    return a[i] * (b[j]*c[k] - b[k]*c[j])
         - a[j] * (b[i]*c[k] - b[k]*c[i])
         + a[k] * (b[i]*c[j] - b[j]*c[i]);
}

static long long diameter_gram(int d[5][5], int omit) {
    int anchor = omit == 0 ? 1 : 0;
    int vertices[4], n = 0;
    for (int v = 0; v < 5; ++v)
        if (v != anchor && v != omit) vertices[n++] = v;
    /* Doubled Gram entries have magnitude <= 32. All determinant
       partial sums have magnitude <= 24 * 32^4 = 25165824. */
    long long g[4][4];
    for (int i = 0; i < n; ++i)
        for (int j = 0; j < n; ++j) {
            int a = d[anchor][vertices[i]], b = d[anchor][vertices[j]];
            int c = d[vertices[i]][vertices[j]];
            g[i][j] = a*a + b*b - c*c;
        }
    if (n == 3) return diameter_minor(g, 0, 3);
    long long det = 0;
    for (int j = 0; j < 4; ++j)
        det += (j & 1 ? -1 : 1) * g[0][j] * diameter_minor(g, 1, j);
    return det;
}

static int diameter_triangles(int d[5][5]) {
    for (int i = 0; i < 5; ++i)
        for (int j = i + 1; j < 5; ++j)
            for (int k = 0; k < 5; ++k)
                if (d[i][j] > d[i][k] + d[k][j]) return 0;
    return 1;
}

static void verify_diameter(void) {
    int m = read_int(1, 4);
    long long total = 1, local = 0, strict = 0, obstructed = 0, strict_bad = 0;
    for (int j = 0; j < 10; ++j) total *= m; /* at most 1048576 */
    expect_int(total);
    for (long long index = 0; index < total; ++index) {
        long long code = index;
        int d[5][5] = {{0}};
        for (int i = 0; i < 5; ++i)
            for (int j = i + 1; j < 5; ++j) {
                d[i][j] = d[j][i] = 1 + (int)(code % m);
                code /= m;
            }
        if (!diameter_triangles(d)) continue;
        int psd = 1, regular = 1;
        for (int omit = 0; omit < 5; ++omit) {
            long long det = diameter_gram(d, omit);
            if (det < 0) {
                psd = 0;
                break;
            }
            if (!det) regular = 0;
        }
        if (psd) {
            ++local;
            strict += regular;
            if (diameter_gram(d, -1) < 0) {
                ++obstructed;
                strict_bad += regular;
            }
        }
    }
    expect_int(local);
    expect_int(strict);
    expect_int(obstructed);
    expect_int(strict_bad);
}
