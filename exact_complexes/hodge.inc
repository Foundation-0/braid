/* Up to six vertices: 15 edges, 20 triangles and 15 tetrahedra.
   Higher faces enter closure but cannot change H_0 through H_2. */
enum { H_VERTICES = 6, H_EDGES = 15, H_TRIANGLES = 20 };
typedef struct {
    int count[4], simplex[4][H_TRIANGLES];
} Faces;

typedef struct {
    int rows, cols;
    long long a[H_VERTICES + H_TRIANGLES][H_TRIANGLES];
} Incidence;

static int bit_count(int bits) {
    int count = 0;
    for (; bits; bits &= bits - 1) ++count;
    return count;
}

static Faces induced_faces(const int *present, int vertices) {
    Faces faces = {0};
    for (int s = 1; s <= vertices; ++s) {
        if ((s & vertices) != s || !present[s]) continue;
        int k = bit_count(s) - 1;
        if (k <= 3) faces.simplex[k][faces.count[k]++] = s;
    }
    return faces;
}

static Incidence boundary(const Faces *faces, int k) {
    Incidence b = {.rows = faces->count[k-1], .cols = faces->count[k]};
    for (int j = 0; j < b.cols; ++j) {
        int s = faces->simplex[k][j];
        for (int i = 0; i < b.rows; ++i) {
            int removed = s ^ faces->simplex[k-1][i];
            if (bit_count(removed) == 1)
                b.a[i][j] = (bit_count(s & (removed - 1)) & 1) ? -1 : 1;
        }
    }
    return b;
}

static void check_chain(const Incidence *lower, const Incidence *upper) {
    need(lower->cols == upper->rows);
    for (int i = 0; i < lower->rows; ++i) {
        for (int j = 0; j < upper->cols; ++j) {
            long long value = 0;
            for (int k = 0; k < lower->cols; ++k)
                value += lower->a[i][k] * upper->a[k][j];
            need(value == 0);
        }
    }
}

/* Fraction-free elimination on selected columns. Each pivot and entry
   of the trailing matrix is a signed minor. Column norms are at most
   sqrt(6), even for [B1; B2^t], and minors have order <= 15. Thus
   Hadamard gives |entry| < 700000 and |cross product difference| < 10^12. */
static int incidence_rank(Incidence b, int selected) {
    long long previous = 1;
    int r = 0;
    for (int j = 0; j < b.cols && r < b.rows; ++j) {
        if (!(selected & (1 << j))) continue;
        int p = r;
        while (p < b.rows && !b.a[p][j]) ++p;
        if (p == b.rows) continue;
        for (int k = j; k < b.cols; ++k) {
            long long tmp = b.a[p][k];
            b.a[p][k] = b.a[r][k];
            b.a[r][k] = tmp;
        }
        long long pivot = b.a[r][j];
        for (int i = r + 1; i < b.rows; ++i) {
            for (int k = j + 1; k < b.cols; ++k) {
                if (!(selected & (1 << k))) continue;
                long long num = pivot * b.a[i][k] - b.a[i][j] * b.a[r][k];
                need(num % previous == 0);
                long long value = num / previous;
                need(value > -700000 && value < 700000);
                b.a[i][k] = value;
            }
        }
        previous = pivot;
        ++r;
    }
    return r;
}

static int all_columns_rank(Incidence b) {
    return incidence_rank(b, (1 << b.cols) - 1);
}

static int unsigned_rank(Incidence b) {
    for (int i = 0; i < b.rows; ++i)
        for (int j = 0; j < b.cols; ++j)
            b.a[i][j] = b.a[i][j] != 0;
    return all_columns_rank(b);
}

/* Join the components of the greedy forest by flipping the second
   component if necessary. Later flips preserve all internal parities. */
static int verify_parity(const Incidence *b, int rank_m) {
    int component[H_VERTICES], parity[H_VERTICES] = {0}, odd[H_VERTICES] = {0};
    for (int i = 0; i < b->rows; ++i) component[i] = i;
    for (int j = 0; j < b->cols; ++j) {
        int u = 0, v = 0;
        for (int i = 0; i < b->rows; ++i) {
            if (b->a[i][j] < 0) u = i;
            if (b->a[i][j] > 0) v = i;
        }
        int left = component[u], right = component[v];
        if (left != right) {
            int flip = parity[u] == parity[v];
            odd[left] |= odd[right];
            for (int i = 0; i < b->rows; ++i) {
                if (component[i] != right) continue;
                component[i] = left;
                parity[i] ^= flip;
            }
        }
        int frustrated = parity[u] == parity[v];
        odd[left] |= frustrated;
        expect_int(frustrated);
    }
    int bipartite = 0, unbalanced = 0;
    int imbalance[H_VERTICES] = {0};
    for (int i = 0; i < b->rows; ++i)
        imbalance[component[i]] += parity[i] ? -1 : 1;
    for (int i = 0; i < b->rows; ++i) {
        if (i == component[i] && !odd[i]) {
            ++bipartite;
            unbalanced |= imbalance[i] != 0;
        }
    }
    need(b->rows - bipartite == rank_m);
    return bipartite - unbalanced;
}

static void verify_cycle(const Incidence *b1, const Incidence *b2, int beta1) {
    Incidence constraints = *b1;
    int m = b1->cols;
    for (int j = 0; j < b2->cols; ++j) {
        for (int i = 0; i < m; ++i)
            constraints.a[constraints.rows][i] = b2->a[i][j];
        ++constraints.rows;
    }
    int h[H_EDGES], support = 0, gcd = 0;
    for (int j = 0; j < m; ++j) {
        /* A primitive circuit is given by minors of order <= 14. */
        h[j] = read_int(-279936, 279936);
        if (!h[j]) continue;
        if (!support) need(h[j] > 0);
        support |= 1 << j;
        int a = h[j] < 0 ? -h[j] : h[j];
        while (a) {
            int r = gcd % a;
            gcd = a;
            a = r;
        }
    }
    if (!beta1) {
        need(!support);
        return;
    }
    need(gcd == 1);
    for (int i = 0; i < constraints.rows; ++i) {
        long long residual = 0;
        for (int j = 0; j < m; ++j) residual += constraints.a[i][j] * h[j];
        need(residual == 0);
    }
    /* Every smaller support must be independent. For equal cardinality,
       the subset containing the lowest differing index is earlier. */
    int size = bit_count(support);
    for (int s = 1; s < (1 << m); ++s) {
        int k = bit_count(s), diff = s ^ support;
        if (k < size || (k == size && (s & (diff & -diff))))
            need(incidence_rank(constraints, s) == k);
    }
}

typedef Q EdgeMatrix[H_EDGES][H_EDGES];

/* A symmetric idempotent fixing each generator has precisely the
   requested image once its trace equals the rank of those generators. */
static void verify_projection(EdgeMatrix p, const Incidence *b, int transpose, int rank) {
    int m = transpose ? b->cols : b->rows;
    int generators = transpose ? b->rows : b->cols;
    Q trace = q(0);
    for (int i = 0; i < m; ++i) {
        for (int j = 0; j < m; ++j) {
            p[i][j] = read_q();
            if (i > j) need(equal(p[i][j], p[j][i]));
        }
        trace = add(trace, p[i][i]);
    }
    need(equal(trace, q(rank)));
    for (int i = 0; i < m; ++i) {
        for (int j = 0; j <= i; ++j) {
            Q value = q(0);
            for (int k = 0; k < m; ++k)
                value = add(value, mul(p[i][k], p[j][k]));
            need(equal(value, p[i][j]));
        }
        for (int j = 0; j < generators; ++j) {
            Q value = q(0);
            for (int k = 0; k < m; ++k) {
                long long c = transpose ? b->a[j][k] : b->a[k][j];
                if (c) value = add(value, mul(p[i][k], q(c)));
            }
            need(equal(value, q(transpose ? b->a[j][i] : b->a[i][j])));
        }
    }
}

/* The three cochains share exactly the oriented edge basis above.
   Test harmonic components on that basis and energies in the full space. */
static void verify_lock(int m, Q *chains, EdgeMatrix harmonic, int triple) {
    int pure = 1;
    for (int k = 0; k < 3; ++k) {
        for (int i = 0; i < m; ++i) {
            Q projected = q(0);
            for (int j = 0; j < m; ++j)
                projected = add(projected, mul(harmonic[i][j], chains[k * m + j]));
            expect(projected);
            if (!k) pure &= equal(projected, chains[i]);
        }
    }
    int subsets[] = {1, 3, 5, 6, 7};
    Q energy[5];
    for (int s = 0; s < 5; ++s) {
        energy[s] = q(0);
        for (int i = 0; i < m; ++i) {
            Q entry = q(0);
            for (int k = 0; k < 3; ++k)
                if (subsets[s] & (1 << k))
                    entry = add(entry, chains[k * m + i]);
            energy[s] = add(energy[s], mul(entry, entry));
        }
        expect(energy[s]);
    }
    expect_int(triple && pure && sign(energy[0]) > 0 &&
               sign(sub(energy[1], energy[0])) > 0 &&
               sign(sub(energy[2], energy[0])) > 0 && sign(energy[4]) == 0);
}

static void verify_hodge(int lock) {
    int n = read_int(1, H_VERTICES), all = (1 << n) - 1;
    int f = read_int(n, all), previous = 0;
    int present[1 << H_VERTICES] = {0};
    present[0] = 1;
    for (int i = 0; i < f; ++i) {
        int s = read_int(1, all);
        need(s > previous);
        for (int bit = 1; bit <= s; bit <<= 1)
            if (s & bit) need(present[s ^ bit]);
        present[s] = 1;
        previous = s;
    }
    int colors[3] = {0};
    for (int i = 0; i < n; ++i) {
        need(present[1 << i]);
        colors[read_int(0, 2)] |= 1 << i;
    }
    Faces faces = induced_faces(present, all);
    Incidence b1 = boundary(&faces, 1), b2 = boundary(&faces, 2);
    Incidence b3 = boundary(&faces, 3);
    check_chain(&b1, &b2);
    check_chain(&b2, &b3);
    int m = b1.cols, r1 = all_columns_rank(b1), r2 = all_columns_rank(b2);
    int beta1 = m - r1 - r2, rank_m = unsigned_rank(b1);
    Q chains[3 * H_EDGES];
    if (lock) read_grid(chains, 3 * m, 10000);
    expect_int(n - r1);
    expect_int(beta1);
    expect_int(b2.cols - r2 - all_columns_rank(b3));
    expect_int(rank_m);
    int borromean = beta1 > 0;
    for (int c = 0; c < 3; ++c) {
        Faces pair = induced_faces(present, all ^ colors[c]);
        int holes = pair.count[1] - all_columns_rank(boundary(&pair, 1))
                                  - all_columns_rank(boundary(&pair, 2));
        expect_int(holes);
        borromean &= colors[c] != 0 && holes == 0;
    }
    expect_int(borromean);
    int shear = verify_parity(&b1, rank_m);
    verify_cycle(&b1, &b2, beta1);
    EdgeMatrix grad, curl;
    verify_projection(grad, &b1, 1, r1);
    verify_projection(curl, &b2, 0, r2);
    EdgeMatrix harmonic;
    for (int i = 0; i < m; ++i)
        for (int j = 0; j < m; ++j) {
            harmonic[i][j] = sub(q(i == j), add(grad[i][j], curl[i][j]));
            expect(harmonic[i][j]);
        }
    expect_int(shear);
    if (lock) verify_lock(m, chains, harmonic, borromean);
}
