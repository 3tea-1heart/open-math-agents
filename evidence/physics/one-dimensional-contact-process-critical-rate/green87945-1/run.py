# SPDX-License-Identifier: Apache-2.0
# Contact process survival certificate by green87945.
# Based on SamPetkov #331938 (50fcc204), stage 2, which builds on
# magnusbjorklof #324824, #330870 and #295780. See README for attribution.
# Changes: eleven-site comparison, new fitted weight tables, reduced
# support argument, precomputed cone images and directed dot-product test.
# Upper-check structural code, adapted from #331938 by SamPetkov.
# New exterior algorithm and exact fallback for individual inequalities.
import os
import json
for key in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[key] = "1"
from fractions import Fraction
import numpy as np


def verify(cert, depth):
    D = 10**18
    S = D * D

    def rev(a, b):
        return int(format(a, f"0{b}b")[::-1], 2)

    def check(ok, msg):
        if not ok:
            raise ValueError(f"UPPER CERT FAILED: {msg}")

    def integers(value):
        if type(value) is list:
            return all(map(integers, value))
        return type(value) is int

    check(all(map(integers, cert.values())), "integer data")
    NUM, DEN = cert["NUM"], cert["DEN"]
    M_CONE, A_HEAD, C_GAUGE = cert["M_CONE"], cert["A_HEAD"], cert["C_GAUGE"]
    R_BASE, R, LHEAD = cert["R_BASE"], cert["R"], cert["LHEAD"]
    K_DATA, Y_DATA = cert["K_DATA"], cert["Y_DATA"]
    HEAD, GAUGE = cert["HEAD"], cert["GAUGE"]

    check(1 <= depth <= 7, "depth")
    depth -= 1
    extra = cert["EXTRA"]
    check(len(extra) == 1024 and extra[0] == 0, "ten-bit gauge")
    check(all(extra[h] == -extra[rev(h, 10)] for h in range(1024)), "ten-bit skew")
    check(A_HEAD == 7 and M_CONE == 8 and 4 <= C_GAUGE <= 16, "dimensions")
    T = 37
    N = max(54, T + 4 * depth)
    lhead_pairs = [(i, j) for i in range(A_HEAD) for j in range(i + 2, A_HEAD)]

    check(NUM > 0 and DEN > 0, "rate")
    check(len(R) == 14 and len(R_BASE) == 14 and min(R) > 0 and min(R_BASE) > 0, "R")
    check(R[A_HEAD:] == R_BASE[A_HEAD:], "R tail match")
    check(len(LHEAD) == len(lhead_pairs), "LHEAD len")
    check(len(HEAD) == 32 and all(len(h) == A_HEAD and all(len(r) == A_HEAD for r in h) for h in HEAD), "HEAD shape")
    check(len(GAUGE) == 256 and all(len(g) == C_GAUGE and all(len(r) == C_GAUGE for r in g) for g in GAUGE), "GAUGE shape")
    check(A_HEAD < M_CONE, "A_HEAD < M_CONE")

    # 1. Exact symmetric grounded Laplacian L = L_tridiag(R) + L_head
    L_mat = [[0] * (N + 1) for _ in range(N)]
    for i in range(N):
        a, b = R[min(13, i)], R[min(13, i + 1)]
        L_mat[i][i] = a + b
        if i > 0:
            L_mat[i][i - 1] = -a
        L_mat[i][i + 1] = -b
    for w, (i, j) in zip(LHEAD, lhead_pairs):
        L_mat[i][j] -= w
        L_mat[j][i] -= w
        L_mat[i][i] += w
        L_mat[j][j] += w

    for i in range(N):
        for j in range(i + 1, N):
            check(L_mat[i][j] == L_mat[j][i], ("L sym", i, j))
    for j in range(N - 1):
        check(sum(L_mat[i][j] for i in range(N)) == (R[0] if j == 0 else 0), ("L colsum", j))

    def entry(data, e, i, j, bits, sign):
        if min(i, j) < 0 or abs(i - j) >= len(data[0][0]):
            return 0
        if i <= j:
            return data[e][min(12, i)][j - i]
        return sign * data[rev(e, bits)][min(12, j)][i - j]

    def k3(e, i, j):
        return entry(K_DATA, e, i, j, 3, 1)

    def y4(e, i, j):
        return entry(Y_DATA, e, i, j, 4, -1)

    for data, count, width in ((K_DATA, 8, 4), (Y_DATA, 16, 9)):
        check(len(data) == count, "data count")
        for a in data:
            check(len(a) == 13 and all(len(row) == width for row in a), "band")
            check(a[12] == data[0][12], "common tail")
        check(not any(data[0][0]), "vacuum row")

    for e in range(8):
        for i in range(13):
            check(k3(e, i, i) == k3(rev(e, 3), i, i), "K reversal")

    def kernel5(e, i, j):
        if 0 <= i < A_HEAD and 0 <= j < A_HEAD:
            return HEAD[e][i][j]
        return k3((e >> 1) & 7, i, j)

    for e in range(32):
        re = rev(e, 5)
        for i in range(A_HEAD):
            for j in range(A_HEAD):
                check(HEAD[e][i][j] == HEAD[re][j][i], ("HEAD sym", e, i, j))
    check(not any(HEAD[0][0]) and all(HEAD[0][i][0] == 0 for i in range(A_HEAD)), "HEAD vacuum")

    L_nz = [tuple((k, v) for k, v in enumerate(row) if v) for row in L_mat]

    def p5_entry(e, i, j):
        acc = S if i == j else 0
        for k_idx, lik in L_nz[i]:
            kv = kernel5(e, k_idx, j)
            if kv:
                acc -= lik * kv
        return acc

    K5, P5 = [], []
    for e in range(32):
        K5_e = [[kernel5(e, i, j) for j in range(N)] for i in range(N)]
        P5_e = [[p5_entry(e, i, j) for j in range(N)] for i in range(N)]
        for j in range(26):
            check(K5_e[0][j] >= 0, ("loss", e, j))
            col = [P5_e[i][j] for i in range(N)]
            check(min(col) >= 0, ("P5 neg", e, j, min(col)))
            check(sum(col) == S - R[0] * K5_e[0][j], ("col mass", e, j))
        K5.append(K5_e)
        P5.append(P5_e)
    check([P5[0][i][0] for i in range(N)] == [S] + [0] * (N - 1), "P5[0] col 0")

    # Explicit exact-int intertwining verification P_e L = L P_{rev(e)}^T on 0..21 x 0..21
    for e in range(32):
        re = rev(e, 5)
        for i in range(22):
            for j in range(22):
                lhs = sum(P5[e][i][k] * L_mat[k][j] for k in range(28) if P5[e][i][k] and L_mat[k][j])
                rhs = sum(L_mat[i][k] * P5[re][j][k] for k in range(28) if L_mat[i][k] and P5[re][j][k])
                check(lhs == rhs, ("intertwining", e, i, j))

    # 2. The initial survival estimate.
    vec = [1] + [0] * (N - 1)
    for e in (16, 8, 4, 2, 1):
        vec = [sum(P5[e][i][j] * vec[j] for j in range(N) if vec[j] and P5[e][i][j]) for i in range(N)]
    S5 = S**5
    loss = S5 - sum(vec)
    check(loss * 1000 > 338 * S5, "singleton survival")

    # 3. Exact cone invariance (M_CONE..21 + translation-invariant i>=22 tail moment)
    H_CONE_INT = [((i - M_CONE + 1) << (i - M_CONE)) if i >= M_CONE else 0 for i in range(N + 8)]
    for e in range(32):
        for i in range(M_CONE, 22):
            def term(j):
                return P5[e][i][j] * H_CONE_INT[i + 1] - P5[e][i + 1][j] * H_CONE_INT[i]
            check(all(term(j) >= 0 for j in range(M_CONE)), ("cone head", e, i))
            val = 0
            for j in range(M_CONE, i + 6):
                val += term(j) * H_CONE_INT[j]
                check(val >= 0, ("cone ray", e, i, j))
        for i in range(22, 26):
            for d in range(-4, 5):
                check(P5[e][i][i + d] == P5[0][22][22 + d], ("tail translation inv", e, i, d))
    moment = 0
    n_tail = 22 - M_CONE + 1
    for d in range(-4, 5):
        a = P5[0][22][22 + d] << (d + 4)
        check(moment + (n_tail + d) * (n_tail + 1) * a >= 0, ("truncated tail", d))
        moment += d * a
    check(moment >= 0, "full tail")

    # 4. Exact GAUGE, Y_DATA, and full G skew-symmetry
    for h in range(256):
        rh = rev(h, 8)
        for i in range(C_GAUGE):
            for j in range(C_GAUGE):
                check(GAUGE[h][i][j] == -GAUGE[rh][j][i], ("GAUGE skew", h, i, j))
    check(not any(GAUGE[0][0]) and all(GAUGE[0][i][0] == 0 for i in range(C_GAUGE)), "GAUGE vacuum")
    for e in range(16):
        for i in range(13):
            check(y4(e, i, i) == -y4(rev(e, 4), i, i), "Y skew")
    def plus(a, b, c=1):
        return [[u + c * v for u, v in zip(r, s, strict=True)] for r, s in zip(a, b, strict=True)]

    def tr(a):
        return list(zip(*a, strict=True))

    def mul_sp(a_nz, b_nz, n_out):
        out = [[0] * n_out for _ in a_nz]
        for row_nz, dest in zip(a_nz, out):
            for i, coeff in row_nz:
                for j, v in b_nz[i]:
                    dest[j] += coeff * v
        return out

    N_G = 54

    def p3_base(e, i, j):
        a, b = R_BASE[min(13, i)], R_BASE[min(13, i + 1)]
        return S * (i == j) - (a + b) * k3(e, i, j) + a * k3(e, i - 1, j) + b * k3(e, i + 1, j)

    P3 = [[[p3_base(e, i, j) for j in range(N_G)] for i in range(N_G)] for e in range(8)]
    Y4 = [[[y4(e, i, j) for j in range(N_G)] for i in range(N_G)] for e in range(16)]
    P3_T_nz = [[tuple((j, P3[e][j][i]) for j in range(N_G) if P3[e][j][i]) for i in range(N_G)] for e in range(8)]
    P3_nz = [[tuple((j, P3[e][i][j]) for j in range(N_G) if P3[e][i][j]) for i in range(N_G)] for e in range(8)]
    Y4_nz = [[tuple((j, Y4[e][i][j]) for j in range(N_G) if Y4[e][i][j]) for i in range(N_G)] for e in range(16)]
    YP_nz = {
        (b, d): [tuple((j, v) for j, v in enumerate(row) if v) for row in mul_sp(Y4_nz[b], P3_nz[d], N_G)]
        for b in range(16)
        for d in range(8)
    }
    S2 = S * S
    G = []
    for h in range(256):
        a, b, d = (h >> 4) & 7, (h >> 2) & 15, (h >> 1) & 7
        mat = mul_sp(P3_T_nz[rev(a, 3)], YP_nz[(b, d)], N_G)
        gblk = GAUGE[h]
        for i in range(C_GAUGE):
            for j in range(C_GAUGE):
                mat[i][j] = S2 * gblk[i][j]
        G.append(mat)
    for h in range(256):
        rh = rev(h, 8)
        for i in range(T):
            for j in range(T):
                check(G[h][i][j] == -G[rh][j][i], ("G skew", h, i, j))
    check(not any(G[0][0]) and all(G[0][i][0] == 0 for i in range(N_G)), "G vacuum")

    # Compute all relevant exterior columns exactly, shared across local words.
    # The outer product only needs rows < T and grows by four per step.
    letters = [[[(j, x) for j, x in enumerate(row) if x] for row in p] for p in P5]
    stages = [d for d in (3, 5) if d < depth] + [depth]
    rays = []
    for tag in range(16):
        stages_cols = {d: [] for d in stages}

        def visit(rows, tail, d):
            if depth - d in stages:
                columns = stages_cols[depth - d]
                partial = [0] * T
                for i, col in enumerate(zip(*rows, strict=True)):
                    if i < M_CONE:
                        columns.append(col)
                    else:
                        partial = [x + H_CONE_INT[i] * y for x, y in zip(partial, col, strict=True)]
                        columns.append(partial)
            if d == 0:
                return
            width = len(rows[0]) + 4
            for e in (2 * tail, 2 * tail + 1):
                mapped = [[0] * width for _ in range(T)]
                for row, dst in zip(rows, mapped, strict=True):
                    for v, nz in zip(row, letters[e]):
                        if v:
                            for j, z in nz:
                                dst[j] += v * z
                visit(mapped, e & 15, d - 1)
        visit([[int(i == j) for j in range(T)] for i in range(T)], tag, depth)
        for d, columns in stages_cols.items():
            check(len(columns) == (T + 4 * d) * (1 << d), "exterior count")
            check(all(min(row) >= 0 for row in columns), "nonnegative exterior")
        rays.append(stages_cols)

    # Power-of-two scaling to absolute size at most 2^240.
    # All final stored endpoints are integer-valued binary64.
    def floor_float(x, shift):
        a = x >> shift
        n = max(0, abs(a).bit_length() - 52)
        return float((a >> n) << n)

    def down(rows, shift):
        return np.array([[floor_float(x, shift) for x in row] for row in rows])

    def bracket(cols):
        shift = max(0, max(max(row) for row in cols).bit_length() - 240)
        lo = down(cols, shift)
        hi = np.array([[-floor_float(-x, shift) for x in row] for row in cols])
        return lo, hi

    bounds = [{d:bracket(cols) for d, cols in table.items()} for table in rays]

    # A signed lower bound for each dot product, including rounding.
    # Inputs are integer-valued, and outputs are rounded down to integers.
    def apply(rows, pair):
        lo, hi = pair
        p = np.maximum(rows, 0.) @ lo.T
        n = np.maximum(-rows, 0.) @ hi.T
        z = np.floor((p - n) - (p + n) * 2.**-40)
        check(np.isfinite(z).all(), "nonfinite")
        return z

    def test(mat, u, v, w):
        shift = max(0, max(abs(x) for row in mat for x in row).bit_length() - 240)
        a = down(mat, shift)
        if a.min() >= 0:
            return 0
        left = apply(a.T, bounds[u][depth]).T
        bad = np.nonzero(left.min(axis=1) < 0)[0]
        if not len(bad):
            return 0
        fallbacks = 0
        # Short right prefixes already certify many rows by invariance.
        for d in stages:
            failed = []
            for s in range(0, len(bad), 128):
                idx = bad[s:s + 128]
                out = apply(left[idx], bounds[v][d])
                if d < depth:
                    failed.extend(idx[out.min(axis=1) < 0])
                    continue
                # Re-evaluate each unresolved pair at full depth exactly.
                for i, j in zip(*np.nonzero(out < 0)):
                    x, y = rays[u][depth][idx[i]], rays[v][depth][j]
                    val = sum(xi * sum(b * yj for b, yj in zip(row, y) if b and yj)
                              for xi, row in zip(x, mat) if xi)
                    check(val >= 0, ("failed", w, int(idx[i]), int(j)))
                    fallbacks += 1
            bad = np.array(failed, dtype=np.intp)
        return fallbacks

    P5_G = [[row[:N_G] for row in P5[e][:N_G]] for e in range(32)]
    K5_G = [[row[:N_G] for row in K5[e][:N_G]] for e in range(32)]
    P5_G_nz = [[tuple((j, v) for j, v in enumerate(row) if v) for row in P5_G[e]] for e in range(32)]
    P5_G_T_nz = [[tuple((j, P5_G[e][j][i]) for j in range(N_G) if P5_G[e][j][i]) for i in range(N_G)] for e in range(32)]
    G_nz = [[tuple((j, v) for j, v in enumerate(row) if v) for row in G[h]] for h in range(256)]

    def block5(w):
        res = K5_G[w >> 4]
        scale = 1
        for j in (3, 2, 1, 0):
            e = (w >> j) & 31
            scale *= S
            r_nz = [tuple((c, v) for c, v in enumerate(row) if v) for row in res]
            res = plus(mul_sp(r_nz, P5_G_nz[e], N_G), K5_G[e], scale)
        return res

    # Extend the comparison by one letter on both sides. The extra scalar
    # gauge acts only at index 0. All products in this step are exact.
    def extend(rows, e):
        nz = [[(i, x) for i, x in enumerate(row) if x] for row in rows]
        return mul_sp(nz, P5_G_nz[e], T)

    checked = 0
    fallbacks = 0
    for base in range(512):
        if base & 16 or base > rev(base, 9):
            continue
        w0, w1 = base, base | 16
        diff = plus(block5(w1), block5(w0), -1)
        for w in (w0, w1):
            coeff = -DEN if (w & 16) else NUM * (((w >> 3) & 1) + ((w >> 5) & 1))
            left = mul_sp(G_nz[w >> 1], P5_G_nz[w & 31], N_G)
            right = mul_sp(P5_G_T_nz[rev(w >> 4, 5)], G_nz[w & 255], N_G)
            mat_raw = [[coeff * diff[i][j] + DEN * S * (left[i][j] - right[i][j]) for j in range(33)] for i in range(33)]
            u, v = rev(w >> 5, 4), w & 15
            for x in (0, 1):
                e = 2 * u + x
                p = tr(extend(tr(mat_raw), e))
                a = P5[e][0]
                for y in (0, 1):
                    f = 2 * v + y
                    wide = extend(p, f)
                    b = P5[f][0]
                    ca = extra[(x << 9) | w] * DEN * S**5
                    cb = extra[(w << 1) | y] * DEN * S**5
                    for i in range(T):
                        wide[0][i] += ca * b[i]
                        wide[i][0] -= cb * a[i]
                    fallbacks += test(wide, e & 15, f & 15, (x, w, y))
            checked += 1
    check(checked == 272, "coverage")
    print("classes", checked, "total depth", depth + 1, "exact rechecks", fallbacks,
          "singleton survival lower bound", str((loss * 10**9) // S5) + "/1000000000")
    return Fraction(NUM, DEN)


# Each row of these tables contains signed hexadecimal integers, with
# common denominator 10**18. No floating-point data enter the witness.

K_DATA = """
0 0 0 0
a9ec52852f92070 1fbbc1309a837fe a5f036e654bdce 290531b0b0df45
aea14d144a8073e 189f15b5d3f4ada 90fc94d68c1704 34c686e
a6826f6917ba162 137c665567d020e 1580fd06793523 3d2cbc869859c
ba17d8dd5657428 bdf43ad9c46f74 147730a01b2068 2d25c7b4f1c10
bb0f4bcc7d964ce 1aa7ed1e2f96800 1d5d461a99f400 121f964e4cc00
befc55dae6c0800 191a07055f6ec00 2b75e73bd0e800 c026468dfa400
bb7d9b5cc96cc00 eeea1295c28400 3a6f014b686000 81e0f189d7400
b87b659155e6c00 ae46a73a584400 1c416004bc1800 96c47b37a2400
bbe3cdf5b567c00 3c1d1ae7ec0800 1edb0670330c00 a6d03229ab400
bc16a5569abe000 38b1d359e21000 22dfd8765e8c00 dd494bdb14c00
bc2b85f739ac000 3cab6796a4c000 2323b1a0de9c00 ceb9ad7e30c00
bc8e490b99f8000 3cb6a5600d9000 24c96ade9b0000 e00e43ffc6c00
2d54e8cbb101744 1ccf69da9693e60 9fb8273ea872f2 52e5ad287703e4
a5755e4139f884c 1a5a8798ffb38db da7dfdc6eb2b82 198544b376150e
9d3d8bcffb037c6 1abad3a40156f86 869aed5cf1ee9c bf49a3d054da0
a2e83118fe66ebd 132d97adef2f268 1878914f6f1cae 1a2cbb8
b68ed0f0b8e4cac ef48c322c97cd9 10197d9e02e870 293244c0b493c
bbdb80fed4aeb46 1bbb99afcc9b400 23c4f4d46f4800 3fd3c376eb800
c01a47f478bec00 1a5c4bcb719c000 3209b93b0f7000 c640b6f954800
bc024a01a48d000 ef86c4fa021800 3c8647710b3800 9f57a34243800
b82e7621ed9e400 b24042733ea000 1fede22fe5a000 9fedd04135800
bbd24695f074800 3d530d42d0a400 1ff8292c620800 a765ca25a4400
bc0b917607f6000 3909cabb203000 22e1eda5018000 ddff573cc7800
bc29231389de800 3cb18d860ad000 23268a63686000 cec1f8e88d000
bc8e490b99f8000 3cb6a5600d9000 24c96ade9b0000 e00e43ffc6c00
dc2840fe40a1bf9 2828334c63064da 645458fe787e27 b4ef3f53ccf3
a247e79f923d5e9 1b22a0efa4d2e7a e0abf47f04a963 834428c9aba9d
a23accfd4afc28e 218e667f5d194bf 37ac76966446e3 3682b74545a66
b249d892257d49c eba0e513c58823 c8e5ad614e5aa 49338cba402a4
b67b88664ca23da b1441602a1d662 2659205548da4c 2399bef4d111c
b398fc31d7a943c 18b931d5596f400 b680610841000 4b27ab50b1800
bd50294338ef800 160e3a9bf437c00 1a216caac99800 4f06f21720800
baaacc90f1d4800 f3ed713fe8d400 35ab0498f3d400 7f0e70e008000
b92ec31e1a1e800 a39597b437e800 12ba35d7f54400 793ade9e99800
bc38568cab90000 3ae79aa34e1000 1def132f349000 9b631d8f54000
bbf53cbdbcc2c00 38fe401c2efc00 23158ac898cc00 db21c75a7d400
bc1f40a4cefd400 3cdf5637dc3800 22fe3901813c00 cfae265eb4c00
bc8e490b99f8000 3cb6a5600d9000 24c96ade9b0000 e00e43ffc6c00
ddf738fc532ff42 2ca203aae4f0451 3f0eadbfbb26e7 3613172
a3a625bbfd4ebd0 148a58f3358c746 96e51f050e30a3 b01d576682d09
9cb269017cd7656 1615813b204a381 3ca390035bc1e7 4510f6edfd748
ab330ff80e91d58 f98ec6f84d53c7 8ef45b1ffe0bf 1e7c429fcce6c
b44997d5319ab6c ce5e6395fb6c44 253a0e9f7db3d0 13529c68f5d9c
b515d1491676f08 19e441c9a7f0400 11b2e00f1c1c00 774baafd9cc00
be6729b3546fc00 1754ae8ca4d3400 207f41d6516000 54e9a6a5d9000
bb2dce12fd5d800 f4f1e99e207000 37a02af0510c00 9ca3b1b484c00
b8dfa429485ec00 a7acb89be33c00 164f0dc2436400 82ef76af62000
bc259753ee03000 3c3483f77a8000 1f0159ebee2400 9c1e8b4c86000
bbe95318a645800 395dd1f441ac00 231567dbe67000 dbeeab70dd400
bc1cdc4c97c1400 3ce44d79388000 23026806deec00 cf9e248cf5400
bc8e490b99f8000 3cb6a5600d9000 24c96ade9b0000 e00e43ffc6c00
2d54e8cbb101744 500fe059bbcc43 25c89632867c94 666fc381a339
a5755e4139f884c 19285ae0af566ea 9cc5642747751b 501bb88b5fe45
9d3d8bcffb037c6 14fc8ccca26e339 863cb6efdabeb7 34c6874
a2e83118fe66ebd 1dac55205851778 23fa4793a6f5fb 1a2cbb8
b68ed0f0b8e4cac e838878aa9a833 13054d30a52d24 2e761d02f7d64
bbdb80fed4aeb46 1bbb99afcc9b400 23c4f4d46f4800 3fd3c376eb800
c01a47f478bec00 1a5c4bcb719c000 3209b93b0f7000 c640b6f954800
bc024a01a48d000 ef86c4fa021800 3c8647710b3800 9f57a34243800
b82e7621ed9e400 b24042733ea000 1fede22fe5a000 9fedd04135800
bbd24695f074800 3d530d42d0a400 1ff8292c620800 a765ca25a4400
bc0b917607f6000 3909cabb203000 22e1eda5018000 ddff573cc7800
bc29231389de800 3cb18d860ad000 23268a63686000 cec1f8e88d000
bc8e490b99f8000 3cb6a5600d9000 24c96ade9b0000 e00e43ffc6c00
50268dd38291ff6 1e25aa63411a64f c146fc1d591a24 4ada3f51d03f5e
a04129e00c1754c 15d3a89821b8dcc b847886f3fcb83 335eeb629ad34
95ad018bb08a0d9 13ecdd8285836d1 9246ef6a055fbe 51533c45c045a
9dd6b59fe94e36f 1eb1857fd6a769a 1d37a40ec8daa0 5e296b1992afc
b20a4a31c24300b 1101ff6b7cdcdda c58bf1c83ece0 2a93c7fb5fc7c
bd4f1ff5d189c70 1cf6e4a63eac800 29d98081b06800 70a68c8e06400
c11b1bd61628c00 1baabe9b7790000 381cc0148ed400 ce705607a2c00
bc79f8c5dc42000 f09a0283a81400 3e6437f1df9000 bd8d40c9b7c00
b7d98e5f916e800 b6845cd4991800 2381f6864cf000 a99b6c2e52000
bbbd7f91d452800 3e9eead5a5a800 210d72947b6800 a7fd466b46800
bbffabe40647c00 396469f9ee6000 22e600b9d08000 dea8945d14400
bc26f05a900dc00 3cb54378fe3000 232abbbcd1f400 cebe0b147c400
bc8e490b99f8000 3cb6a5600d9000 24c96ade9b0000 e00e43ffc6c00
ddf738fc532ff42 2930b6abfc04f53 95e6c9f482257e 9cab2de63dfc2
a3a625bbfd4ebd0 1e9e45c55d75536 f6ca711d6940d1 3b3b397
9cb269017cd7656 2a29c786d5a1804 706425cb182a94 122612ea9ae5f7
ab330ff80e91d58 13d828cc2eb2d28 3c08490c239f7a 1a2cbb8
b44997d5319ab6c cbc8b3a41e6747 27c53e95b35888 7d4c38956d8c
b515d1491676f08 19e441c9a7f0400 11b2e00f1c1c00 774baafd9cc00
be6729b3546fc00 1754ae8ca4d3400 207f41d6516000 54e9a6a5d9000
bb2dce12fd5d800 f4f1e99e207000 37a02af0510c00 9ca3b1b484c00
b8dfa429485ec00 a7acb89be33c00 164f0dc2436400 82ef76af62000
bc259753ee03000 3c3483f77a8000 1f0159ebee2400 9c1e8b4c86000
bbe95318a645800 395dd1f441ac00 231567dbe67000 dbeeab70dd400
bc1cdc4c97c1400 3ce44d79388000 23026806deec00 cf9e248cf5400
bc8e490b99f8000 3cb6a5600d9000 24c96ade9b0000 e00e43ffc6c00
de6e7bc61b7236e 2d49cffa4c6e680 75ce1d5ac629cb a1ae84074e847
a49b6ffba5d2ff6 17209b20844cd73 b886513398fcc4 2dc0bdf6085e
9ab06c05bc91aa0 1c4fd12671fd644 836ff5400e2dcf 1094b6d2b7f105
a37025bbf5481bd 1592ca343937888 2ba704450ef36d 37afeb878721c
b1c7245ef2966de e84f7c9af3c3ab 25599d5ec65118 5f5e100
b6abd46e7f6da33 1b1528ce49b5c00 17abf440178c00 a51d627d18400
bf73c6319fa4400 18a2aa790b9d000 26aca67277b000 5afaa1a0e5000
bba78273c881c00 f6209c50003800 39893f9e0b6800 ba932b55c4800
b88db6c6e19ec00 abd217a44b4800 19e52ba3123400 8c8614a713000
bc12ba90d999400 3d7c8402920000 20177734419000 9cbb1f6c2b000
bbdd9ac84bb7000 39bab99ab86800 23177d0a896400 dca3fc8ed8c00
bc1a7b97b319800 3ce8fc8d242c00 2306f8d6300400 cf8cae33c7400
bc8e490b99f8000 3cb6a5600d9000 24c96ade9b0000 e00e43ffc6c00
"""

Y_DATA = """
0 0 0 0 0 0 0 0 0
0 1be81e76f3cd3c0 106190b743a9bf8 90202309ed2434 2fad05a5a9abf0 c43a6d17c8914 1f47438b1bb18 -e5cc74ed6544 2d51c84a6acc
0 221a9c8190a5574 172842075bab868 6dada97d338cf8 247b45ac7f6584 7e4d04641e4b8 db2124c4ed54 30baf7305ab0 298739248738
0 22fbe05eed0c530 1750362d78de2cc 6462e6eef56683 1590e209ffcbc0 252f392115898 859ea5a74bac 1900092f90 -15a2e2b9806c
0 2440455125995dc 18a86b6ffab3d6f 7979e16d877f70 1495a014a47ed8 2a14fcdb53504 121a6a200e6e4 -21cced3520d8 -186e3a7919e8
0 22b74fc137ce7d0 1ac7e455d95dc3c 7e138f2dd178d0 16a36186cd0c48 2932ec0f05260 9a55a7cacdd4 58695bfec564 2f193e975dc
0 23d92dcf744cf68 18334abdd3f455c 5b2cc5d0867270 fbf9daea321ac 331b8338c14a8 7ae4352adca0 964e7116278 20e7ac52a08
0 254c3eb83d249c8 1521575a7f6a808 368cae8d948758 b2b34af722c9c 2cf36f8398e00 5fe73fcf6ad0 6233c1e9e60 1f079846eec
0 25dfa9a80a2b000 137a10bf5f1f100 23607a89db4c00 83a1bc78b2c00 30699dac15c00 47f99c9d8e00 59afb58c00 1182a44e100
0 26b4e0bce800800 1217570ea798900 18fe65b3a2d200 834085ab6d700 33035ed229b00 34e4d920e700 2676aff400 1b59aee0b00
0 26c5bc3b68c3900 1211bc831113500 187a376063d100 8c6fe92c40d00 383f7a051ad00 375fe4cc1200 125223f6e00 f91b026b00
0 26bdd12fc8aca00 1224e849ba4ab00 198b6d6631c400 8f6270d3dda00 38af924dbb400 2be98d6b6500 120c7a41300 5673346100
0 26d0783e4ea7c00 121dae5f7415700 193ed69155a900 8ec4be9a08a00 39d4aa1edf800 2b923dad7f00 128291bb000 5bfdcb8f00
-17d78338 eeafa72 -3b36d1a2 7d38b22d -474652df 1419702b 219619a -2faf080 0
a618ed04cf81bc 1cba02afc6afa9c 1549309b1e6b290 94db6063a230d8 2c5ae3d9009640 9c2fdbcce846e 29eff447924f0 c367a426f8d4 9d92dbee118
54baf8e98ff0d3 251fa7cdb6f57f2 15e099207af652b 7bf93963086952 1a9ce73911b1ad 606af6b24d548 17224a96aea0 9aed2798b70 37ab05b37b5c
-224954018fd750 25bdde7fa6142d9 16425429efa419b 6ffde0385b9e82 186e818470e5f4 3c8e1dee6d674 6f6a46284a54 994d6f74592c -5c1048e89e78
-266de8f9e6b069 25449f45c788f98 17f909248c8afe9 7bff145e0270a4 144a62d2d26de0 2125920c9c948 64d55b52acd4 1ebff5e3b344 bce22c134b8
-f7fc78993ca1d 232be47c921577d 19c530ce294052c 8118cc88781d30 16e1bfb1631ab4 20efae7f75cb8 14b83d0995480 73b87d99b34 3ca266a3a08
-81bc7277218e 23d346babd9c828 183359720b3e57c 5af74d8f8772a4 fa9e801915724 3464e097d6db0 784cd691aec4 a6e18169b18 179bfa221ac
3c3d55724964c 2574f2260f48dac 1514883fbe28230 35dc96b9475a9c b227f455326bc 2d5f88e299820 5d44fdd8ba40 7c5a115340c 14c70656784
-e0d21af4ba00 25ea373dc585300 137b665f6779c00 233422f3483100 83591ee67df00 30c1d52086a00 4360fa952600 1c25157ed00 1172fedf700
83cf2ad3ea00 26c043f89aeed00 121793a24b0a500 18ff3d2fbc1900 82fa569833100 338333a232000 307a44e4f900 3f488ade00 1b022388000
-2dd6cddc0600 26c8ff1c411d500 1211bcff1e6e200 187a9f49f16000 8c26db1915200 38c2c3f627a00 346c2614a700 13d119af200 f2d7a4fe00
-fa6fdf9e300 26bdd3418529800 1224ffd24465700 198d6be756aa00 8ef257cc81100 3918957d11800 2b8da1817900 1212cf80400 5637999700
0 26d0783e4ea7c00 121dae5f7415700 193ed69155a900 8ec4be9a08a00 39d4aa1edf800 2b923dad7f00 128291bb000 5bfdcb8f00
92ebcc995f3c21a 6d9ba36e9b22ac6 245267f83b28291 10b08415d3f8045 2ecdccb62d3056 10a8293ca0ce39 25a29cdda491f 4f39227daeec 12f33a153b74
d5117aedc98989 1b09c6bd5dc2087 16039b6d8ce9218 6d2a245cd4b46b 2cca4f4e27ad8e 9fda80e4e8163 f022e9821570 -95a6c6298918 1c8a7be63508
-cddc5542863f0a 1f3dea89f52e214 15b04d8e134a41e 6d512307d237c9 2508b4ded781c6 4feef15b5f790 b5afe005f668 94b34840c6e0 305ba3942b48
-1fd0f855fe4c61 256dc19b4a08630 18b707ba7fcaa60 473bfd6b2d0cd0 18abfea2bffe54 2a369a39998c0 -10cc8e7d54e0 a321fb63ce8 -2e5b85078910
-56cf2a716c2d43 266ecd3cae8bff6 1851bebd06903bf 8571e87908a134 14b078ed6d2ccc 2db3ba8c1b184 474d1aa20428 61ed009763c4 -1d320df569bc
-e59960f9678c0 2314f34ff2a6789 1a98276ed069654 7acfbc7173d188 17c8eda3db04f4 2b036fa5e674c 6779c41185a0 50e73e755f78 25b5adbbb10
-1eaf146eb03d5 23cb4826d2c6770 182b9840b73bc6c 5bd25cebcc9734 fb087fb20374c 33d1934fa66fc 6f85bda5af84 c33f70e7108 1235b3e0e5c
-3229c63417a10 253c444169441ec 1530e02b8f2d5b0 36b6ea6dd0e068 b24ef3613ada8 2dc92d33f92e8 558600981a30 80e2f901c2c 1449bab7c10
f2f566773e00 25cd6dfe8802700 1381533e13b4d00 2358c28d284800 83909c8cc3400 30ee26df06200 41da61d49e00 2f1ac3c3200 10faab31400
-15e7e81021c00 26b4b952f51db00 1216b1d5b568500 190969cb03b400 827ed66da4c00 33d170a828500 2b951ad09a00 2367a19ca00 fac829b300
-b6675f7e4f00 26c8918a4efb500 120ffc2e990fb00 188c09fee3ec00 8b6cec519b600 39639d7536100 2dbe9cefd700 2a6e3392600 cf9d763500
-1ac6590ef800 26be6fdd7785d00 1224c1de96baa00 198cca81661600 8f123393af600 3a00a1b673e00 2b69d24fb700 126228c3900 5696f7a700
0 26d0783e4ea7c00 121dae5f7415700 193ed69155a900 8ec4be9a08a00 39d4aa1edf800 2b923dad7f00 128291bb000 5bfdcb8f00
90e653c4f091d1b 69a1b87628b985e 235ccc00d01539f da7c781cf1a60f 301c024e482e7a 10bfa10b291f70 268bec9f5af62 4de66b444658 19117a01a654
d16596761ad678 1b5096ef4385f05 152442c82e5027c 83d13d62747836 2330396e6f5fd5 a070811500aa5 12a2313dde8f0 -62c5601a4374 e7fd07f4f78
-b8df4047d88bd3 1f57f58de786556 16c874d013db9c0 5a1a6a54f04419 2ab87732f742ce 9ffa9b90c16a8 -11a0429b52fb4 fb750d21e480 -865cebeeee8
-7135e63a0b96ef 25ca4d9055090f6 1838d24c46fa0a4 62b3989ea3c641 c2161b5051d6c -6f1c3cdce1c4 3cbb2cedc283c -85f4f94199b0 -14f03352e1ac
-2cfebe958ae68c 23eb559639445fa 16bdf9402aeccbd 9c1e9fb64fa068 13f24198423fa8 12fdc6bb9ab68 e94e8f306e8 54040d67d4f4 -2548ba52404
25fba3a34ce6af 23a29b7ca1c33b6 190817c669a1fb4 81d659a5ccdefc 16be02f9de7cd8 1dd75286212f0 1a84b93e85318 -234ec08b3378 -4ff592aa78
-3e4c2ac54bcb5 23c8ae180054300 182ae2293b3b090 5bc7bf590e71bc f8de42ba172bc 34ceb2d47c620 6da6b0b29c78 b378d9dcc34 136ee1bb068
895afbcbf3d8 25664211746fbc8 15218972c9465a4 361fd1f29a61d0 b19484435fbdc 2dee2ea5296e0 558debf2e634 834cde5bc94 1222fcd71c8
1b4808d87a00 25d93589c61b100 13819bbbfbae500 232d2c4851bc00 8354d4af4db00 3114aaf834600 3f6dd7880200 33a62c40500 12f312b1e00
-de3a3c3b7900 26c05246f027400 12171d8ad13a500 19099d09ff2d00 82368e2a94400 33e6c64e12a00 2acc49cf0900 1efede4b400 19df90ef400
-e4e3b8415b00 26cb7a868b9c300 121017f8c8e7400 188ceb7dfd2100 8b64306648400 3979a7c854b00 2e6309bcad00 1763495c800 1108d327a00
-2552cf920800 26be7529199b400 1224ce19b1fdf00 198ce23b1cb100 8f08202f96a00 39fbd99512800 2ba425466000 1252e2b3000 569ced8800
0 26d0783e4ea7c00 121dae5f7415700 193ed69155a900 8ec4be9a08a00 39d4aa1edf800 2b923dad7f00 128291bb000 5bfdcb8f00
-92ebcc995f3c21a -102de453cacbf7f dbfa535346faed 79c6b1929b480e 3be4f3a2c6947f 9ffff0a6844a8 1593a9189b93d 3d2b48075034 1e484fd68c
-d5117aedc98989 22907c4b92a5a2c 132f075e4d687b4 7fec879792d167 2e3b03e7618d9e cccd6c89fb854 b0329be34440 7379e86fab3c -325cd37c5c4c
cddc5542863f0a 20acdeb52cae6c0 16870debc058da4 69806932daa58d 23192ddd2d62c1 3e75c37d129f4 e217e51a4020 285c7cddc664 ff97cf2931c
1fd0f855fe4c61 1ea3cdf5d898518 17e5859fd67201c 89e3a0b20350b4 f9a9cab38709c 1f3745ee64f20 e30db3488b3c -45cb25b79fb8 -7961923eb30
56cf2a716c2d43 213a51d6a9ed943 18dd6f8b8ab1c16 769bf9e58d9450 148810a864c300 4d2e65c8aeb88 29af70642dac 92186ee0470 72abedc4d4
e59960f9678c0 239ec33483627e0 19d9b934087c158 8618cd142c7fb0 11c80e0bbacd98 23bf6f8a279d4 195c8e843f678 -1d494e56cd4 -406bcbc1670
1eaf146eb03d5 23bf382b731bd64 1877aa1347ae51c 5c535c66aaff4c eb3560c3a7d4c 2dfd33c32acc0 624ef06bcc30 796ae4eb974 17cb8374c28
3229c63417a10 2545851a29b1c78 151a5943c47d8a8 3649ce298019bc b16c992c10fc0 2ea78fe43bea8 586e3d16237c 742116fb454 f65b955888
-f2f566773e00 25bf61ea8ebc100 138d6675f259a00 244195d28d6d00 7e3f47a476800 2ea3ef6a06500 3d7c603f4c00 1b2c3c0d100 37b16e5800
15e7e81021c00 269fd201135e400 1212a26c0bb3e00 196886bb986700 83394e4c55800 332516b0ebe00 2a4f3c276e00 3c0e45e7600 964acc5700
b6675f7e4f00 26c2d6bd9d56c00 120f06601c9c600 187af90b888f00 8c83100705600 390b37cf35700 2ae60a151b00 3956638aa00 c942414400
1ac6590ef800 26bdd0368fdcd00 1224d3a4492bf00 19890d44d29d00 8f12a4d362600 3a0359f82eb00 2accb518db00 12345691e00 5714231c00
0 26d0783e4ea7c00 121dae5f7415700 193ed69155a900 8ec4be9a08a00 39d4aa1edf800 2b923dad7f00 128291bb000 5bfdcb8f00
-77b0a32da7ef834 15512f35815061 1379252e8bd16a8 9cca4d5f0aad61 3d7308fc390a6b 9b35139bd01af 18d37a99a2065 2fe6e86efb14 745ba91dc80
-2df7016e041390 245692d7f84983d 15e918509e154e4 77d793d819f3ba 2b94937925071b c6d4d3dace66e 314fe30d7f50 77b8ef9d5600 -180e476a7cec
7ac4c29d76f2a0 25c32c2c8a7b310 134661b036584eb 7c3c9049903d13 2603a4a402850f 46c0ead8387b4 -bbe9fefcbbd4 c62f72495af8 -14c373a15158
-158b0b7b1a0ff7 20311f0e8ad4b62 187d3aed4557bd5 731e55fc6a8d8f 17063c60932628 1e54f11a2956c a8fa39c989d4 -654c2525a54 -2af2ed9ac44
180752c5a217b4 2484e16da48ca76 1705f11200bce44 7bade05ddbe66c 15baa04188997c 3d5360a4e2ed8 6f9c808b2d74 a0877479abc 1aa41f760c4
32f0ac0e8229c 236d915eaa07f6c 1aa72aa579a8f74 7920cb81159910 1508b6ae1eb144 3055f1889dcc4 fa2a90b3a424 1841acec41f8 -707fa37b424
-1b20a6e71dcce 23b7b8149b3c1ac 1877c1bfb7ab52c 5c45063643a05c e95b00c5fc214 2f8913c27374c 5b4edff72b80 c570cfe8728 4a2c0dc23c
70ef0c10cad60 256ddb31da7b7d0 150c4862716efe0 35aed67deeec50 b015a6377eac4 2f6ba0b856aec 538777c14254 a22c3835168 cbfe77a324
-1b25f1fb05e00 25c9af34777cc00 138e83cb7058a00 2417d5e50eaa00 7db84642fe100 2efd9c83ffe00 3897c5380500 208a7e81a00 55ea1d2a00
1ed38506d4300 26aaffe2be27200 1212e2039077200 196ad7b4b46300 82fb5c7b81000 3369234420900 292a31bf8400 33dcef43800 870ab1a800
8ec0cb8ed300 26c610ebda8cf00 120eec443227000 187b0155757300 8c507de609600 39291bed9f400 2b91b4964800 34bd3275200 afc38bdd00
9420799a000 26bdf6053d1aa00 1224e1c8e53d600 198c1be7e02b00 8efc2a5eaaf00 39f124e2e0b00 2b1990972000 12333877b00 56f05fd600
0 26d0783e4ea7c00 121dae5f7415700 193ed69155a900 8ec4be9a08a00 39d4aa1edf800 2b923dad7f00 128291bb000 5bfdcb8f00
0 1d809826b81a828 1b5dc4107ed4a7b b49914e882730b 4d3b156e106c12 be0ef1950ff2c 1c8af78c3eef6 16d91c11fed4 490af99656c
0 247985d41966420 12b2189938f9a93 8821344a0a2dc2 2dc631f40cb2ad 866fd0418e4fc e6d1626237b4 400ab6531e60 -4bd85133674
0 1fd7c717c3af815 171d2e2ca048755 5cd71371c4beed 27fca4b5d46a59 59e363b2ce678 -67f23941d410 7c0e4caf2f54 -4bb010d3818
0 219ff06dadcaa90 17f4f197e3f8e99 7317523c11ff3a 157e32389f8b2c 10c510826e650 a411f7319784 -a21b36c1018 -1048edaf0820
0 24a9731f20964bd 178fa08d4eb5d5f 7c4485f7742fa0 161b99b019a7a0 39ab3c061e088 636cf9695c5c 65945a2aa90 1e597310b90
0 23ad73d64126285 1ad8cdc2f9258b4 7b1d94d89bf8b0 1553fb48586a40 26474ebffa3b8 f7164bcd9df4 2d34c7d14060 -6c062647ad4
0 23b792b470567d8 186ccbc23a7ea20 5d3775beec0b80 e90f6d1d17010 2dc7783f44b40 5c881fe5c618 cd5535248e4 2f539fee6c
0 25372bb6ba5b22c 1527854b3bf8500 368e0948b928a8 b0d4e44abe528 2f21f3d75dba8 518a6d3dd7d8 908953a1564 c4a0b25344
0 25ae7263d1e8a00 13937acef5a2400 24401f3e999500 7e1fb186fde00 2f09c67c5c500 3a4a5f3faf00 1f49bf25d00 8deefdd000
0 269ff620bc7dc00 121236856403900 196d2bea518a00 82a8350e5b900 335fa3c4e6a00 27b1d8cce000 3039fc0d500 125223f6e00
0 26c5149f83fcd00 120db9c97c01d00 1887d54b2bc800 8c34af9d27200 3956dc3dac400 2c096755bd00 32cdbbc6000 ea6feab500
0 26bee5604dbae00 12241e2d8b14200 198e21ee3ff400 8eea886f7fa00 3a06637003200 2a86110c4100 124e6a4a400 56f05fd600
0 26d0783e4ea7c00 121dae5f7415700 193ed69155a900 8ec4be9a08a00 39d4aa1edf800 2b923dad7f00 128291bb000 5bfdcb8f00
169d8314e38c96 1f0c9a6bcaaf85f 1d10217fc4d6e60 c09dbe62c8c222 4d7e29503aa67c bd269da543ba6 1ee78369aca04 3719fb0137bc -7d502581720
14ccdf33dc848c 24ffa7b77cef967 1575c21509c9e3c 84f4d731954f1a 2b4e2d3f66d03f 98c679ccc2a30 12beb04973080 79042c055cb8 -2e27f65d96b0
-38274c406d781f 2193d10280e2334 165f23f70d8345e 6b4e8b4c5dda37 223d9f5d50b2e7 5f7c2906a9b7c -41075acf04ac 8a1a77268434 135646bb17a0
-3286db7f451b26 21f36f621eb9c26 172e62542e39a17 79646140d4d9fc 1a0022bde7a6f4 -fb4897b16288 563d7d818c7c 5368351462fc -2f6cad2af85c
c8bd71f0f09f2 24e525e453f7db6 16d4f881c7a04aa 7d4a72515edaf4 15a941ac58ab90 56ccb3203c3c4 -2b2bd923181c f1531dd908c 1b99e8d744
bdf20ce240cb3 239189fcd00718c 1ac1165dce7c678 77db701e2caa9c 15f2f6445f083c 28766af0599bc de37d4dbb9d4 4e4d9ef63e18 -7155bc49434
-293a489972644 23b5b55c2420170 186c0d1e2006e80 5d17d053c045ac e739488b89900 2eb6950c15b18 5b74e7e44618 a281d24f320 62174dfe1c
3d793446f14b0 255f86957a35898 1519689b5d29b28 35ee77c710e970 b0644c604ac38 2f25f5c8a8814 5356ff62c81c 8e477520990 12e5945af00
-c75d1b113b00 25b9709b4c78500 139418e5654e100 2414f40df02000 7e03b5cb48000 2f15d6c05e700 3a476a451000 12186603300 f43159f800
80725e7edf00 26aba3cf0539900 1212671868e1d00 196fd9763c0e00 8261933df5f00 3360d77a66400 2791e1152300 29d98ff7700 1b35eb9ab00
-2dcd83a25700 26c82c8c0c7db00 120da5b3d6b7300 188a04046fe500 8c2c478380100 395907ae83700 2cbf97f82e00 260aa765e00 11c9cb7c000
-aa9852bf000 26beebbe1e3e500 12242f9d2fa5000 198fa71573fe00 8ee94ce748b00 39f784903a700 2ad8ca940200 1229e848200 5714231c00
0 26d0783e4ea7c00 121dae5f7415700 193ed69155a900 8ec4be9a08a00 39d4aa1edf800 2b923dad7f00 128291bb000 5bfdcb8f00
17d78338 -841ee1758b3cc 359c6b77f71fac 1b779cbd0c947c eeed81e029d82 -37569ca173fdc 2c712e068473 12fa5495fd31c -193dff890fc
-a618ed04cf81bc 148935b79aa5a43 14fd95fcb162f69 8c80811e5a9dd9 2660b8ee68a53d b7d3f862bfe9b 1111b3039ffa0 -794f38a1ce5c 33bf5e35d9e0
-54baf8e98ff0d3 245486c5e549caa 170a11cfb4db134 62b42d346db163 1c52ea9d62ca6a 69ed33bf5b5c8 -4ced1782b30 123d6ca4927c4 -3f146eb5f9ac
224954018fd750 253282bef5bcc88 1508e7732a4addf 6c7b77bd012f77 1d7336f6ff2540 3b8406361ee00 -63094f8edecc 994edf1e64ec -305f59ecac50
266de8f9e6b069 23f10e4df5006aa 177cb85005b1623 81e089ddd88140 1318ed560bdb7c 3b340bcc540c8 -19904a636480 3faf5608623c -2f6d098c2a8
f7fc78993ca1d 2253fb9b1d8edc5 1a40495e8d30748 812b972e244aec 16a287a4827e24 28130cdb54e70 117c40c221238 1afcb6b37e14 6dda77cb60
81bc7277218e 23c84fe29967cfc 180a41a4d4fd584 5bf9445f782460 10296e925922b8 35e0e5b559b30 719156008224 bc2f1ec8460 1dedce6a228
-3c3d55724964c 2550b355cd34250 15306c1b7034390 366036e935dee4 af735c732c608 30a82e6a246a0 578eee124c90 94c3c843c94 1005780773c
e0d21af4ba00 25fa919c489a600 136857ae7b1d900 2320ee85903a00 8621656dfdf00 322793a9eba00 41bee285a100 37d6af16400 10fc28a9800
-83cf2ad3ea00 26c22443ac95400 1211404a2046000 18f600d0870c00 83f38ea946f00 33e091d758200 2eb227653300 2922a68ec00 15801dcd700
2dd6cddc0600 26c96e89eb75200 120fc9336a76100 1886ee77204e00 8bf2367ce0200 38de4403e0c00 321b924c9c00 35d49808000 81b5bf6300
fa6fdf9e300 26be5f771091700 1224fb33dc2b100 1987023cf2dd00 8fbae56090c00 38811b73a3a00 2ab831ed8a00 12410110000 56a8d94a00
0 26d0783e4ea7c00 121dae5f7415700 193ed69155a900 8ec4be9a08a00 39d4aa1edf800 2b923dad7f00 128291bb000 5bfdcb8f00
0 18462e6bed7f4 313a67e26ad30c e311ee877ccc0 b56e7b86d6ab7 -4b93f006b15f -b410ac8efde4 90fda6397c10 b68de497ebbc
0 2140d692e4f5a88 158460f29accbd3 97b412a40bc6e4 2802b78a58bba6 d80db38338523 8491679d6b9c -10ee177ee71b4 2632d76fb654
0 228ac62f059a23b 17648c9639f90ac 62b7d9553ce3a5 1962dff05b7ae7 a2f42174008d4 -3d2a02e9c938 a5abe3c32ce4 7ed84fe6d38
0 28c68c386b88148 13cdd78ebb35de4 6eca5364b9bf55 1adfa1e13f25c8 618581b3a0624 442ea7495b78 17e4003c42d0 -3405d436d374
0 23fbcb288fbd5b8 181a7dc7833bf09 80a642d19953b4 13d3a08ec34f7c 290d24d680580 6aa9ca7e4a08 463b6cbab790 -d66a584f56c
0 227b1573c815bb8 1a34792ae07457c 7be9af50e4bac8 16e11abbedcc7c 3b747b3873128 8244ec6eec28 3e1a8d27f8f4 190032a4d1c
0 23c4aea7abeb9e4 180d80a30d5a5f4 5bc2e4538eb240 101db4957b8604 36daf0efc0d18 72b76dca8ec8 b798a6db6e0 1da9716d410
0 2577d455769be78 15235f6a0fc1b54 35af61453bda54 af385fe902554 30af3e49369e0 589b42e7e0d8 949db9e2aa4 1278e1594a4
0 2605f5dfbbacf00 1368d936684ee00 22f7590408d500 85e4b57a9f700 31f8cbf918700 41c88c1d6000 2f235536900 114f9af7800
0 26cdd0edeed9700 12114ec28e03800 18f972bb004200 83f1c6502c600 33dfe61af5500 2e386e164700 1dd00092700 12557e45700
0 26cccedf1ffdf00 120fb1305078c00 188507f7388f00 8bed3eac76c00 38f811b32d000 3290a383c000 2df0bdd1200 85ab06cd00
0 26be56757b88a00 122533d9ab8c100 1985d016cd2000 8fac29e4b0000 388759f949d00 2bf702916700 1205c5a4100 56c0b0ce00
0 26d0783e4ea7c00 121dae5f7415700 193ed69155a900 8ec4be9a08a00 39d4aa1edf800 2b923dad7f00 128291bb000 5bfdcb8f00
77b0a32da7ef834 5feefd04f66c628 2341ed4fb048934 f0c56f19c4c978 3d8092a3a4caff f00184362d51c 194d5e58b68e4 ab3555d841f0 -4f07d3cf0254
2df7016e041390 1b0d078e73b6d10 167a2b1405a57c0 5fe4b286762bb9 37493c63d9f11f 62bef39deebb3 b07af4a7740 ef9107846240 -1349127c095c
-7ac4c29d76f2a0 2225d07ec3a8fdf 16771b8f24476e3 74f0695f92dce4 161d4be25e8707 56bfe90f34238 deda5009946c -3deb73fd2c5c 1939caaf2004
158b0b7b1a0ff7 22f8c50781368bf 160fd4f5d65a8f9 663471d43a4c0c 1b67932e15a18c 3552d7f4f05c4 b6202a718a8 a3c4d502ca68 -b29c6c1a1c4
-180752c5a217b4 267e19750f085b8 17318067533ec8b 8229af88174844 1438d0ae7b0090 2959b5e948180 ddd6b081e3bc -3afe31444a84 -6e69585e8c8
-32f0ac0e8229c 231a40279db0aec 1ac68807b70a3d4 7b5c24f5943210 170b1ec2bbf078 3ad93c008d554 472d5570dab8 59695db7c148 -1179712d194
1b20a6e71dcce 23bcd53a3f1b1b4 17ff36fa798a464 5ca2a4a38a6154 101ed2c670fdc4 36418bd7e0e54 69607745c1d0 edc8a533598 134739d74f4
-70ef0c10cad60 254448c25bb5f48 153ddb0d1187928 36906d20b06dd8 af2a0c1cd4858 3115a323b3508 5106d286b080 9eb3e0b3dfc 1267104d9ac
1b25f1fb05e00 25ea1b8f863c500 136e99916ace100 231c3d651f3600 864a367f15000 3242b2dc1c800 3f3b98d95400 540bc961c00 ad9f2f0100
-1ed38506d4300 26c29fa845f2f00 12104f13b6ce000 18fe8d8407c000 837d690780900 34291319a0300 29787eca4700 3dc935c7b00 b2d05e0000
-8ec0cb8ed300 26cc7ccf186b600 120e0b925c66700 189788f3a3cb00 8b1bcb73ecf00 39a3ec42c0100 2c8232398100 32898f88900 a6e49c0000
-9420799a000 26bed3354758900 1224fecc6117800 1984cd4c3d1500 8f93f48018400 396b8090b0d00 2af7fd99be00 127c3c7bf00 56a8d94a00
0 26d0783e4ea7c00 121dae5f7415700 193ed69155a900 8ec4be9a08a00 39d4aa1edf800 2b923dad7f00 128291bb000 5bfdcb8f00
75a8233f16ef114 5ce54589c3230a8 22a62f1601caace d7fbe43b56e0ab 381ad320203b9c 101dbcd61a6568 48b41a50c3355 42f9c85b0324 -745671d08554
24099ce97c6f84 1edaccf87f28216 15ad9b10202b259 7334285f129766 3021ceab71a085 5370362fabc5b ac755501e74 1261b84bf2694 -1f3e4d7b228
-7b82437f324180 20bbec6d508e579 183c92e6982d519 63019719a7d28f 20d8505ab1a96f 409e01f4f5620 1074d1c783dec -25e492a11688 50f722a53c4
-36d57007a2e52b 2693c20f2ff0d88 131a34dd71e22e9 75d2c64dcc6e7c 1d4aaaaf69587c 27abc2df48128 -111db72d4d4 e32d04146044 -1e62c42b2fc4
-1f5157653f73ff 25399566f393820 18351c4e4a3ede7 7f7b04c2e6055c 127b5c7730a71c 33dc62a2bf4cc c1e8d69ed190 -5243631b625c e7784ba633c
15e45ed028e055 225f07e5b45de6e 1a48deea083d82c 7e86f51fc81ea4 1705577169ad68 2bf2eedefa898 1224a9e87ae7c 19ffe3f6c690 -12764a73e60
10d2b6258c397 23bb78366ccf9dc 17fe84ee2a9e9b8 5c8d69263fcc34 1004718dcf034c 36fcb88c92d4c 683768d847c8 1014452f8708 1494c0d12e0
-37b84a8411634 256f6e1a3ee7558 152e0b48d34cff8 35fbffeb6365c4 ae458f8f259c8 31484164e18ec 4fa7819a34f4 c57d10c274c 16dfb8e1920
d73604477e00 25f62af108f6500 136e863c5e79c00 22f806ccf0fd00 85d5000732c00 326f01ff09900 3d00e7e77500 47ada994900 150174e0300
-1687488f58f00 26ce307d2b59b00 12109d299f2fc00 1901f370dd5300 8320d4bb80500 3436e62039f00 2a4bbe159800 296b4b34f00 16c673ac300
-bcf62cd2f700 26cf6cba6edc100 120e191d7d16200 18984e9ffbb500 8b218dec38500 3999313b4f300 2f11c10ffd00 224bc3a1000 c32e92df00
-152096044900 26beee3a65d1100 12251316ec8f000 19846fe8d0ca00 8fa6b1ede1200 392b534a38700 2b92d8a65900 125f2dd3100 56babaed00
0 26d0783e4ea7c00 121dae5f7415700 193ed69155a900 8ec4be9a08a00 39d4aa1edf800 2b923dad7f00 128291bb000 5bfdcb8f00
-90e653c4f091d1b -e2bd1b6f6e83d8 bbc366405e4338 7dab2208b02888 40ba36bbcccad1 8a90123221deb 2dc5fd4dfbf83 21fdd67356e0 -10bdd7a88694
-d16596761ad678 26ff659936a3d58 109bc72a6fb685a 94d0f5c639564c 29fcb732b8d3f3 c0f6f0dcb8b0a 5e465be42cd0 6618b3a71110 b5d8341f3c0
b8df4047d88bd3 228e6245976f5cf 134a1305e157cba 768367cf435740 246379aac0f5cb 76fc983281cac 533f90d8faa4 9803da32375c -4a3a787621c
7135e63a0b96ef 1e6c83c7e83e32e 16e68a6208cf658 6a9e6a9c81cfd4 1b9a4d45a7ed68 424de19f15818 -2d4bdee05c0c 9629a9ef394 -7a24cc60d2c
2cfebe958ae68c 251872ea7f5bb42 17d0ab85bf55e83 759b89224083e8 174e642dbaf4cc 2649e8ecd40b8 9281025daf28 52cd859438c4 -1ef61ad1624c
-25fba3a34ce6af 242cd5f59623dc5 1a175b133d287e4 81efe50d3f7ff0 138d7f6b57a8b0 33402bba07e50 e19488267fec 24e89ecc1b6c 6968a85510c
3e4c2ac54bcb5 23ad8c74e65b460 184ff37d7fda25c 5d2fa685778838 f3325ec3ddd54 2f697b4d19080 62aec64d4270 b4f82e2fc98 822a65ed8c
-895afbcbf3d8 254a2edb63799c8 15276d08fb99784 36210203f4a054 ae94b5dfc6254 3188c116a8d54 57d1fd490f6c 8effb884160 dc7140bb60
-1b4808d87a00 25db6618cc8ce00 137b0d52dcdd200 240ac064a33600 80c4f67f8e600 2ff2b47668900 3bfcf9475900 223091ce700 5c09b75100
de3a3c3b7900 26aceb5dd09e100 120c8695ff9da00 195dbb67d44b00 845c0a3ede700 335ea90e9e900 29e9a0afe200 3d950e56f00 12dbf9ea000
e4e3b8415b00 26c673447baee00 120d3f8715ded00 1882064c258e00 8ca0615eaa900 39084c24c6000 29f7a4e2fc00 3f777b29e00 7c016f0e00
2552cf920800 26bec7e837df300 1224884e15de400 19895cb5ed7100 8f16906b3ec00 3a04ffac1d700 2a351c834c00 1249f1e1800 56fc4b9800
0 26d0783e4ea7c00 121dae5f7415700 193ed69155a900 8ec4be9a08a00 39d4aa1edf800 2b923dad7f00 128291bb000 5bfdcb8f00
-75a8233f16ef114 2b44197d7a6100 12f848e1740f12f 9fc70989be0983 37b800e51e9e4f a9b0e7cd02250 2ebeb3c2e37dd 1775cebe0f518 -b66d1af194e0
-24099ce97c6f84 26c52c0e6fde776 135ee6d7607ea32 8f572484c40449 2f4715e2035552 8bf2d4fe6c116 -92a3168af060 15471c196a428 10f79bc65c0c
7b82437f324180 2605f431bbd6e33 10ba74d5497c180 7f363b2cdaff79 240121fcfe72a4 89450e8b89b6c 2c559f5f22e4 2c0c2905f97c -e46c393d10
36d57007a2e52b 20f44d61f62301e 17137740b6a60df 6494eaa5857d81 1db627e9cdd090 357eff03bc104 -4d78f89e4d3c e1763fa17c18 -22200490ed18
1f5157653f73ff 251afc9ddde3a4f 1695e548bbe4abc 7fac9e7d5404c8 15b9fe5b25aaac 2fae7ca027150 b6d50fca439c -273256e362c8 1e0dbaacb80
-15e45ed028e055 2416eb94fad1b60 1a11cf11092ec38 7bd5d206304808 1563e7b0711284 362c2f5dc73b4 b13fe446dba8 387046f4a404 -ae87bf63d8
-10d2b6258c397 23a670ad675bbb8 184f0a3124be0fc 5d4333fc55a548 f11eaf73d7e64 30a6885692f94 5f5decb2e338 db2ac6db05c 7a83928940
37b84a8411634 2572dd60399b6f4 15183cc1fb0aed4 35858771ffc6bc ada4046652ec4 3209e8f597c60 5614d3b6ccc0 9c2084cc5c4 12084d73ee4
-d73604477e00 25e6315695fb300 137c200707c5900 23e0c9e9c62c00 806cd86019c00 30183724b1a00 38779dd14000 2529461a100 6949386a00
1687488f58f00 26b82dc5a1a8700 120ccfc47bc0c00 195eb158372e00 843b2c4e0ed00 33984ab261d00 2927f58b2400 2fc5620bc00 d8648e8e00
bcf62cd2f700 26c995d1f7e8400 120d325f0cebc00 1881539994f300 8c6dd88dde200 39290b8974800 2a8a9560c300 3b0c7ba4200 731c895000
152096044900 26bee66c26e9d00 12249c3d5c50700 198a4713f68300 8f07b5a480c00 39ffedc7fbb00 2aaef39f9d00 1207431c500 56f05fd600
0 26d0783e4ea7c00 121dae5f7415700 193ed69155a900 8ec4be9a08a00 39d4aa1edf800 2b923dad7f00 128291bb000 5bfdcb8f00
-169d8314e38c96 1dec9440bcadaac 1adfd54a7224324 af1a3ed8478396 4c317dfa421ab7 de71068735d7e 241ac2a8ba03b f897ff881a7c -5dc3ec70d9fc
-14ccdf33dc848c 24e3f092b528821 11a4867e0db329a 8bf477c6466677 3480d0d9a3e118 bb1d887cf40b 336d116dcc08c -1efb0b5843e4 328c8d343928
38274c406d781f 2061673481b5236 14f42100dddbcd3 6557852dd00b9c 2a5082f5bb6096 6a42bde18dee0 dfcbe849935c 485d3c8e0c38 -10a3e6151a90
3286db7f451b26 23dabbcf2a1f094 1419d403eefd207 75ec47178e8c98 1a214b38f94444 2a937c1d33700 -80cd0fd49998 edd1be9e7658 -2e50f87ad074
-c8bd71f0f09f2 26a61c2246c7fce 170ec309c688329 7885c7fc8f8c94 18d3deddfae530 306001e8815e0 -c42a9cf8e90 1988299a41cc -725e9448d2c
-bdf20ce240cb3 23a88d48105dc0d 1abad29a1ac379c 7c233312c916f4 155c44dfd55760 302a7cca1088c e5df5f062d84 33a699e21a94 -a757e7fd5c
293a489972644 23aaa8105fd46a8 1842827db56f2ec 5dfb8d0cdca904 f093e021b05f0 2fb55c90f9d04 5923fbcf1714 ec0c7d1383c eadcf22200
-3d793446f14b0 253da13fc19b514 1534dc49b373578 3666e08fe4cdf4 addddbf13e284 3221376b03cf0 52a088ef6a5c 9d5d866f1f4 bee0dac5c4
c75d1b113b00 25ca538b49a5100 1380fb70cafbc00 24067ffacdfb00 80b21c627ab00 3033641f7ad00 3b24a69a6e00 19d4c347700 10d1b0c6600
-80725e7edf00 26ad44569cc1600 120c140abf9a000 196276eaa34d00 83e64fe6ea100 33801f5cb5c00 282265af8200 24f69c21900 1b90d141f00
2dcd83a25700 26c8c38530c9f00 120bf3f95382b00 188eacc31c8100 8c4366fffd300 394cccf29e300 2c08f6160a00 357c4df3300 86937c1400
aa9852bf000 26bfd34b4f55600 1223d9c7ef0e800 198f68028e0900 8efbf75554600 39dcff9827700 2a3b06788a00 12421f2a300 5702417900
0 26d0783e4ea7c00 121dae5f7415700 193ed69155a900 8ec4be9a08a00 39d4aa1edf800 2b923dad7f00 128291bb000 5bfdcb8f00
0 1f920d1e3e2ee80 1cfe521e5f4f9e6 b917e2318443d0 5210f7062ab76d a2506dcb7d206 3daf545ab00d1 6a8d24f1ae70 -3be2915d028c
0 2573d16b34458b8 144c3c248ad873a 8848da6d649959 301417869ec49d 6e49d15f71c34 146ef432c3efc 55b2681e9414 29194a0239ec
0 2299cd06c0c0acd 14126a2bfdeb955 720f8172bb8fb2 23af763d86a1e4 751f6705f81c8 188198950cae0 27560531c43c -1bf6a1427008
0 2444651c6d0c7be 14198814b628a93 769fa7523a3bff 1d7fe3e55a40f4 11a3d40e915e0 -6f32a8858014 c654a36c49cc -c575f4bd74c
0 25abcbff60b348a 170177fb0461b98 7a1d234e6e54c0 183478ef945994 3b9684def91e8 7674da360acc -2b7a95f0590c -a9b8d31c4a4
0 23a61c177d2261f 1a3a9802c5afcf8 7d07f32d1fab1c 149977cda3a8ac 2e3c4db8ecea8 1386b4589062c 28903cb814e8 -37ceb9cf48
0 23aa5118ae3d500 18407c768b56d34 5de9eb8337b1ec ee4b77b17822c 30f901916f0ec 53f0e3f3d4c8 f948575eeb8 38577361a0
0 25667292b85cb68 152648e3f50e5e4 35d0f4be4db214 acd9aafe17644 3288747ad18e0 4ffd0940f4c4 bb8daf5eea4 15043505390
0 25d57ec634f8100 13815a6dff73800 23e016ae1e5a00 802cf0c357100 307e73ea56b00 383da442c600 1be089e3500 112a5a39400
0 26b9060e3fa7c00 120c2ecaf318f00 19673291359500 838045cb3d800 3395224f0e300 2735a7aeca00 25fdfce7c00 1e921701000
0 26cbe235fbd9700 120bd72a5e77600 189136d3479100 8c37bf6a3aa00 396ccc1db4700 2b57b511ed00 3516fa02300 65dd083700
0 26bfd9c7abf9f00 1223ec76d582f00 198fd4bdec8700 8eee764390600 39f5ce18c2e00 2a14b981bd00 1386f790b00 58d921e800
0 26d0783e4ea7c00 121dae5f7415700 193ed69155a900 8ec4be9a08a00 39d4aa1edf800 2b923dad7f00 128291bb000 5bfdcb8f00
"""

HEAD = """
0 0 0 0 0 0 0
aa0785028a58e00 1fee6457c206fe0 a6cc01b4b831c8 29b88301558b50 4f8eca95aa1 17551bb2011f
aed0da8cc7e590b 18b8829918e9770 9202e50cafe800 b4f57f75e76e 200012346e40
a690aba4b65b480 138b9ff9f5919c0 1628dfae87c5e6 3ea3e035396c9
ba1d0ba45c06000 be702ce285d6b8 1480eb2e8f3136
bb127706a6c6700 1aa83974afd7f90
befc638b737c100
e42b577c7daa 79774e51287b 584d3aa2c763 36f9bc8b1623 275b4127f79d 167395ffcc5e 7b6f92faa2d
c0afa7c6da82 aa60df62611ed00 201e0e1869d9120 a6f18426365b48 29b80ad27239c2 -d8144654fe6 111c8b72c128
9810d0e2de51 20185ade526cadb aec7b46544c0f35 189661479312420 91b25ca207df78 80ac3d545cd1 194c626bd4d0
6f460429d435 a884ab5e5a45e0 18b3d0d580a97c0 a6a14a6512dcd80 1384286f9882320 15df1c191a66bc 3ea4e0785befc
53397f7f4994 2aed09f89db3ac 91d81a99f49270 1381cb01200b1e0 ba1d7b88bd4f400 be4b2706382e68 1485ea3903c2ef
34a76d4e72be 150472b0e619 97b0efee97a5 15ca2e3534f27b be4cba1dfd5570 bb14ceb31723e00 1aa890bdd482530
19d2d69f2f49 2e5071ae6336 27a13df63d1b 3eb11bf46c17a 14854db1d7d7b8 1aa883466b8b570 befcb185e027280
2d3da8c6353abcc 1c91cede0f04097 9d1cf1a4ceb806 5276538320dd10 3c0240e7c973 17752ae540d5 f49ddbaba93
50d9d8b632eb9e a5a1a97d39bb08f 1a7244a777bb307 da8c46a98956a0 198038c737ebc6 f743d8fb43a d4f90d401dc
261f5067c8621c 193e17327c675b6 9d496fcc9cd305d 1abafdce8e457e0 86c94e196ba890 c315ad8540fbd 15cf2257b485
13c8799a051e2 9db03582411f48 150c4f6f5ceb450 a2f99c971b56c00 13341b7f1fdb4b0 191a96c4d26c4d 11e7c60216fb
1c95009c766c 5fe970e0215a1 86fe1ca79ae2c8 1db29e4d8834020 b69490c15af2480 efbe04b59762a0 102005ecab5244
14ff2fc91aad -d41a5389a64 7bd8e4e9244d 242ca4d93fed7e e86d5fbf2575d0 bbe095d40fb5980 1bbbaeebfac6db0
468e8c90a7 5724bc32bd7 122d5752f2ab 780361ad410 13075d0a2aaae7 1bbb74d1f14b4b0 c01a2fae29bdd80
2d2b47fb1b85eda 1c9c375bcc143d5 9d1f56bf95e07f 52709d1925cc2c 41c696d6c635 203efddba10a 163a5f54055e
521a498174dd55 a5b616661dea742 1a62f1c5d0b01cf d97eb2b4915f18 1972a69089ed4e 2d671928d61e 890bc6328a
290974615e2b70 19533d288f4ffb7 9d35f956acf5534 1ab30facb0971c0 86e60a94346010 c5ff0a2ef246f 2791446b959
1f619d4c310b3 9e2ccea61db878 150ed8f92a62e70 a2f26e403c2dd80 13355beea28dd00 1957c7fd6d3a39 5dce287de8e
1ed8c2520e10 5c701e276b529 86bcc21ac328c0 1daee1c0f4ee440 b694905b8eeb500 ef96e828c74188 101dc23f8deb4d
1adb58622947 -5d83af425dd 8079e6ac361d 24315b8bdc8f98 e87e9c08047a68 bbddfa018412f80 1bbbc64da8d0de0
7056fece85c 1f1d8c503af 80c96e98811 67b0d24aa44 1309cef60ace1d 1bbbb800e2b5730 c01a4fd5df8e980
dc0cc4d38d69952 280c7cd28aa19d8 6397ffbb8094cc fbd5a7fcc3d6 1af268733ad7 44eca92552f a29b9f6b80
a2541cdf0e17880 1b39ac5e580ce10 e14b254223a580 8803eb4804b3a ce125ba30a0 ef9d9d046d1
a243ad08b9c59eb 2192d5573e3c2e0 3833548004ccb0 3d598b67e26be 127aec6f8410
b24c9246d5d6880 ec03927aa78848 cf9308562c50e 49aa4c8479bee
b67e1bf74f93180 b18ca09571ffe8 2658238973c0c6
b39ac434c727880 18b8ec210ccd8c0
bd500a779439800
dc0b7fc3e8a6c78 280a25fcd53b49e 628a1ec21c8555 8d3f37ee36e3 1f071ef3e031 6c2dc7317c6 6ab432650d
284ca4e3759d13f a24242883112272 1b1355f345427ac e08a4276069b70 8431d9091af9f -1178c0ff9660 4cd2a67cb8
64ff3902053e74 1b2dbf645bc9ce8 a24371f4c1ade21 218a621b7eb3e60 37ed8744c5cd82 3b849c5178143 64c120a605
121097b5313e6 e1423f13f521f8 219c880929249e0 b24efac4bfadb80 ebdaeedbce1690 cc85a59d159ee 4910913dedf01
a4672ee5d98 8dd142708c3ee 38568da24a3f6e ebf17c96979b48 b67f2b9ad78f780 b1872edb791c60 265abd0b3fb2be
81571dfbeac 61edf39fd3f 40daf35c39752 cc7fde161995e b17182445f7780 b39c82f43894000 18b95e8e55576c0
17293cf02a70 a8651dc4c72 9caa453714d 49b8c33bc2a48 2660845fbf156e 18b985b08f4ec20 bd5065d11be6b80
ddebe78d58e8f0a 2c74975369ca715 3d6ec0a15a2bc3 3b3f031bb113 11e76913495c 17f70537d1 40b31d31f0
2918e61e52410ee a3a4e94b821a51e 148534d92497c5e 97253cb6d4e968 b05fd608e7f16 196d04994817 7fc735bdc4
9695a3f9762603 1ea01ebec7ffee6 9cc45ac214666c7 161193ade9e94b0 3cfaba9e4ee53e 48f2d790b032a 65fb0ab7c8
9d142426caff4 f743c035ccb700 2a32cd319f2a920 ab335c7a379d080 f9daaaf5809d88 9c1260d029eea 1e64a9d0a2f3c
11aaae5a36a2 b04fd6583942 70d19575648b34 13db393f9a09540 b44e7b78146de80 ceb6f4066b7e48 25362677f06554
5af0cb336bc -166fcdb28f21 12e32694ea9b27 3c7d1eb5aad452 cc2426fabd52c8 b5187a02507dc80 19e3fef00d4aed0
bd9e989213 122f135bc7b5 11d97892bd01 e3c56477d67 27cc0836be0ac6 19e445285302f70 be66f8b2ef53380
ddde65801361631 2c7c31deb8f7c6c 3ca6595066995b 38c9f1db8587 a3d92845778 bf403662a9 2ceb5d0d950
292cd456e5512ca a3a2190ae362d0d 1474a7cea748955 96e20c5b7f9360 b3b087a045b54 154451460397 3fe739efeb
96ad574c0183a7 1eb27c1b3382835 9cba49927082d7a 1609fc00589e0e0 3d25891cfa017a 47eedcb0f7789 3f5c6f675b
a13a1f6fb9f08 f7bb15d32d3098 2a3426edec0bfc0 ab32ccacd184500 fa00685d6b1668 9a5ef6f0031f2 1d5f159b46c64
faa63a74aee 8dc1d8c55f2f 70f0563380c098 13dbe1ec07aabb0 b4500be41fd0300 ceb32526577e08 25317538b63988
4d032580d8e -257abcba958d 126a63bccae5b2 3c607405c8fc30 cc197049d2e658 b5186e411196b00 19e42c636cc0410
980048a66d7 1c84cdf11208 b94f53bd7e4 fd35a19b099 27d18f20acd016 19e49d9a5101700 be676063d5e4980
2d432704bc6f587 4dcf5838625f22 2559a8450d0cb5 2d1f7188fbb5 32876e6ee4e 8e4c08c31fb 16b99351d8e1
1cbb4e61588bf6a a55ecf86c5a93c1 19240d911ac3a49 9cd50cf1a3b808 57a11f9af8b35 -93f2ce0ccb9 c90d2614903
9e9c8818502acb 1a68fb4b2570e06 9d43391ce30be47 1506b5237ec3c80 86ab5089aeb3b8 98d3092b2f71 b7fda81819
531b90b5ec52e0 da9b526bfd7f20 1ab927fe075e3b0 a2f9ddab93ac900 1db1cf9dde4c780 245c9b3d027d08 c912fd38c1
1a8844c5bc8b 19f337b8280d38 872a0e2faea8f0 1334de4c99c0ec0 b6930def033f580 e880585d4939c0 130651c06dda6b
18ce262b6e7 1a4d0d945b5e c1a629ed653cf 18e3266501f7ee ef7311b68975b0 bbde02a5f366c80 1bbbac2e36b2030
70118f76cb7 621b889e0e 94f9142771 b0ab0215c6 10187f77bf8f81 1bbb8642714abf0 c01a5a2c1ed0280
5026ffd6dcb1dbc 1e121b215e0cf54 c16876bc1a2983 4af42c3e847f70 174f6575a5dc 5b36c1d0369 ce786b59910
a0227e886a77bc4 15beab64173090b b7fe448afd0c60 3fcd626402202 -32947c9cab2 fb9dd001d4
95ad188b0be10c4 13fe86fec3c8eb0 92b67d8dd15778 5c42fcddd313c 73f51ee02f
9ddb2caff556700 1eb7ed51cb8dd80 1d7c537fc41dc7 5e01f091d32ec
b20d15aa602a080 1105580cbf5cd20 c5ac24b0cb437
bd506fdb8e5cd00 1cf72f20c9a9f60
c11b3ebaec03400
5011c2298019d5a 1e18b2e132a13f6 c0ce7746384afd 4a99edf2b26ea4 d8d5fef3889 f983a0ec6a c0ea95e6827
1e23641988be2f8 a00be998e533a0d 15c3e442250c17e b83e6d7e2b6e08 41b78c9246025 -130895cef8e5 311df69239f
c0dd347a507754 15c80d3f9c473e7 95ad344811e7f2f 13fa4f1411e3250 92bd686ce1ed10 5997eb8dfff0a 52183a512bd
4b14415aa9c400 b7f66352e96a50 13f680ab4a8f500 9ddfbb5fc786400 1eb7428f9ea6310 1d904c36d7494b 5d6182dc10d67
66e66c8e870 36d8bfa4a0ac6 92bb089bcae348 1eb6a2d1e298800 b20eaa12441f980 11054606439e470 c519330e7cb68
9e053e4405 -131dad0c0ab6 56fe2c136ce52 1d862b92a35722 11057d340d9dcb0 bd50e95de0b6e80 1cf6e49200fa8a0
fdfd27224b4 693c4d9d2bf 85a7eb91b75 5e6828658ee79 c5fb75da0940e 1cf7528040b4380 c11b6b3cf431300
dde0234220e6f4a 292bb5863f95870 95f79f0e5bbe44 96017aa6f7420 182a77ac096 c6bf4e466a 22cf3f16d50
2c8f2e5a681eb13 a375320e04e7fd2 1e880052b285136 f673d878e44130 78d73c5cbcc0 -38838f7de37b 84519811f03
3ed67b3cb0f9c7 1486283ed5a7c2d 9cbb55449cefa88 2a2b71a5a47f4c0 70a8a0c283ca60 12d585f8a398a0 1a47aedc251
19691e50238c 97089f1449d2c8 1624c67cf9b0000 ab3918080377680 13dc8af13536a70 3c6c7c30de6314 1e8b97442c6
12496bd3ac8 b36e0fed2b121 3d07cacf47b188 f9c67ed88a1818 b44c354b3b8ac80 cbffbe1f741188 27be2a9d36a706
27352d0deab 996080bb20d 45799bce03dac 962c34a67130a cea30203bafc48 b51959855f25480 19e40697cf8fd70
1106ac55bf02 65d0ae2471a 76a8ec17600 1edb136f6412e 253df83d00f0e4 19e459f8c444d10 be67090d02db080
de78e614f0ed3c0 2d3d471c953908a 75da8a57cf8f7c a3a047021fc64 5c20e688f2c 439172ecdd 23712c4ed63
a4701704536f25d 170da24e661b876 b875ac088dd490 a3ebf10b70cb -21592eac4ba3 6b396c9e1e0
9ab534e3104df3b 1c58f26938c04e0 83ac25c4cb6178 1170295502e259 29ee8bcbabe
a3770f533230380 1596f43be44f5e0 2c12a91e94ed94 379729489c40e
b1c914228564e80 e896a0903b2188 255a7c867deeaa
b6ad5d82520ee80 1b154eafb527820
bf73dc35bbee680
de635509e37903c 2d3bf511f580417 765b7896c0d265 9a158fc31dd7e 30fed7b727e 371499ccb3b 8b424056940
2d4f7568add59d8 a46b893362ad456 17005ed570edf05 b8caed9046f148 a4e0c04c30ef -1bc9fcde527e 7d569d2c95f
75b46c1999b088 170de23ca1d3d97 9ab8cf669e5c60f 1c4fad1093e51f0 8387de2328c2b8 1187e217bbdb5b 80e69a03a24
a0fa8f8c55154 b87df129c06828 1c56333bdd8c010 a37b5373c938000 1596db8410a9d20 2bf8e47a396a4a 36cdeadc7e3f0
301cd3fb6d6 7e81d503098c 83e0c5de065d70 1599740717c3e20 b1cd354a87e6c80 e89fab28918a20 254e0db13d233a
2bf487e9a0c -30dcd9347fb1 10d0596288621a 2bdf2478b07642 e884b22ffb22e8 b6aebabf3fdcb00 1b14cd95cbd9e60
455f2063d68 268e35c8bc5 13c908075f5 380f208efe1d0 2560fe3490fb64 1b1569b2a2bbe20 bf739ce63975900
a7f7167fbc26 3d68385667d 3263ca36cc4 26988ca347c 189d32fcf14 c1b2853963 481e747ef6
aa05b3fd3898541 1fdd9148d2f6461 a4a6d77ab2ed98 284adab1332606 -e32bb2f4e86 74a3c215cf
aec0db57fb977c7 18a08040557fa30 91479b2e112a48 9a8c7d94d55f 12bbec11700
a688d4230851280 1383c6ccb9fa8c0 16071066ef43af 3cf08e728e8a1
ba1a419df6b1700 be2dce44d369a0 1470eade6c22d4
bb101dc9ec5bb80 1aa77e20ca18560
befc208f058d600
2d2b3abe9d06341 1cbbe8ec46b2e1a 9ebfb5da6f110d 52d404c95cf5b8 471cb9195db 174876e801 2446aab809c7
4e3e9dc9d9bae1 a56ba146d79b89c 1a5091da3e5ea40 da5d905f202738 19a006fc52d4ef 3162efbe03c 32530a267df
266fef16e4df98 1910faf85c39e58 9d48cc75c781df2 1ab6cd9c961f400 86e3673be0c690 bee6e575d099e 538eb7ae33
4681586dcfc2 9c26966dd23348 1504f56bd9c3660 a2fbeb170829f00 1333578737bf110 18aa6e0b9c5da5 63772f1b03
8fb1fd348f 510b4dbb944e0 86aff279b1f428 1db2b403e222bb0 b691eaef20b6500 ef4d107cfa8260 1015d42ba5e0a7
142e8099b81 -24f519af8584 66de0337601c 24621932e7ac18 e87bc887c80c90 bbdd05548212f00 1bbb9b1035ba1b0
a2f92fb8539 d06bdbc5d8f d18f70b90e8 ad4c83fde42 130e2f7bbac3ed 1bbbdaad6c3cb90 c01a93e3e36d780
dc12990a99c8439 283d047f888bc9a 63f3ff78aff92b 2f0b7a4427a3 3f3b0ce410 9f4325418e 23c626a4fc4
a22d8c93c4ec02c 1b024b13b649b9d e06272aa76aa28 868a703ef29d2 -157b31fe5e0a 1a32f8adfd6
a236f799f776535 218ea7f70aee460 3828514c281ab4 3cb5a09ce9eee 117c2a6491d
b24dcd583c6a100 ec27e15eeded10 ce7e149ff85fc 4868a1f247b56
b67e5843d493300 b172c17c5ce6d8 26576d789b18d6
b3996da7b425480 18b96a844516a30
bd505acbb482800
dddecca81c75b2b 2c95f9bfafe12d0 3db40b26af7c1e 6d0eb2ff1e 18ee54a1e4 2b93a8f5e1 12004b60694c
293b4dffc5ef6b5 a377f6c346f0e9c 1477263b48a12b9 96f0f452df3b10 b36c79f7b0802 f42c26c26fe a6efa842e86
94fcdcbd793117 1e9adf0a88eab5c 9cabd658ceb1e31 1620c5108555df0 3c8628d1b505c0 45f051010d0d6 d81814724b0
9c54de3855278 f650c2d7698b98 2a2cc6d39c385e0 ab3fa896a649580 f9be6fd2d21148 96c16938026a3 1df31a51bdc21
1219d58c12f 615b48eed170 70a30ab3b830fc 13e02d477de7a30 b44ed58b76f6000 ceafe2d615edf0 25352e72dc22bc
106d03d2b38 -43dad8836381 127bc2d9feea25 3c381c4a4ecfd0 cbee3319b8a3f0 b51832cbacf4200 19e42a9b9ffcbf0
d4d2cc6e24 6f4a4fa0df0 4205a8ef32 132a8054859 27c14e5602d416 19e46401428e330 be6721e88d7c500
501708357161c2d 1e04a34fd402b2e c07b73eee6e092 4aaf28b885357c 4015ac39417 27dda0ff175 117404ef1ebc
a02621c49a343f7 15bc50f1b12a553 b79c4881e86258 390c9351e325b -982637d1701 58ef17b4d05
95b53472027a5a9 13fad90b8157160 922cdd8db12a68 58adcaf23a60e 6d877572f2d
9de29bb6b9d0d80 1eb6009d016bd30 1d706a1c185063 5d9418982413c
b20cd3970013b00 1107d2cd407ec80 c5134ec096062
bd51dcac34e7180 1cf6a3859f275c0
c11ae1201d8fc80
de5aa68ba872243 2d40580725455f0 76457ae220db2d 9b733138f0a92 166969430af 47ba994ae5 6916a4414b6
a4734defe572ba9 170014ae042c973 b849c16d0d90b8 86ab5eb725b9 -34c5557c2010 d234ca3dfc5
9abb82f437fc3fd 1c4dd5a96a7ba60 83d1ac614b0858 10e662dd71188d d0da6eae416
a37c69ea78b5b00 159e98a1cd826b0 2ba9cec31552b2 36d023b50a8bc
b1cc3e4091dd980 e89474cb5bc190 2550acd91e7d46
b6af024b667d600 1b1544745433d50
bf73f04ea467a80
"""

GAUGE = """
0 0 0 0 0 0 0 0
0 6dbabafada70dc b06533a7c65448 89d53f48c01be8 4772873bc1f2a8 1e27736d24cfbb a1de567955260
0 d1bd23458ad028 10ae11bce0fa4f0 ad7eca627d6b88 500755ca217534 1c2729fba88d16
0 f2ac2d8acf70b8 1184ee2b6538c80 b05e884ba5d0f8 4b716bad1784f0
0 f5cf28dade27a0 11ab3254c257810 ba978a302e8838
0 e5be199e7e3510 1229530c02e4db0
0 ed21a687db1330
0
-1bded4833c58 447b841e4c14 -2a42fdcfb12a 7caadc5c6ff 19cc93ed9243 -22c361246103 12ba90aeda4e -362df886359
1c6be8b139c84 1c6bee3fb90f1 6dbabcaf3c2c10 b06538a7618d80 89d544dbe91f00 47728bc77a1bb4 1e27736d2e6d03 a1de5679cdebe
-1e65daaad -6dbabdbe50b864 -a105e12 d1bd282022f828 10ae1219953d920 ad7ecee1249730 500755ca3aa718 1c2729fbbc54f1
-2ac79d752 -b065399e4f62e8 -d1bd272c3db6a8 10db0130d f2ac2fb0257db8 1184ee3efe9bb90 b05e884bdcb5a0 4b716bad429dc8
-285042941 -89d545b9a43950 -10ae120b0164e00 -f2ac2e08af6220 89ffcf2a f5cf28bef98e50 11ab3254c8fbe40 ba978a3081f808
-289abf45d -47728cc5c3dac0 -ad7ece04d1a578 -1184ee1bd950840 -f5cf26d9f15708 1286bb16e e5be199f39a570 1229530c0c17670
196ec1 -1e27736cffe706 -500755c9c1cdd4 -b05e884adc0300 -11ab3254b17ee10 -e5be199d480488 fd4561 ed21a688a1eb78
1f4c6d -a1de56767e660 -1c2729fb32d5cf -4b716bac1f2b7c -ba978a2ee2d340 -1229530beb091f0 -ed21a686a36370 f4b513
-c62a82c6f5d ccd323d5cb4 -3efcc5694e8 -71564bbf0ce b5c7cbb80cf -b06c2eb07e8 607f0a3879a -219a56af071
-55d0bfe9b40ef -4cb01010cce93 6f3935564c87b4 b1427086beb328 89c561fefee588 47253690ea2814 1e5b61ce7f5c4d a33bd7fadd280
-149bc42cb5565d -8314e64c45c1f8 -ca3f4142c27ce d152d5ea532d28 10b4c05abf32350 acc8ae65131d90 5086f557452960 1c5a35198a9504
-153fc03e5537da -c5ef37c8bd63b0 -e699596db860d8 -62babf9fe235f f32fb8fd0234c8 116fdc366d95d70 b08dbc9a00fd70 4b9027e202dd54
-d626a5b502805 -94f4cb798c6f30 -1157a2ec4f9a920 -f69c9438d195a8 -1af8dc5a69a1b f564fe7cba7a48 119da3a7cc2f480 ba1ba81a008a18
-6a07502206570 -4baabe458f2398 -ad8183bb7f3e08 -114672281cc3370 -f7b5f37c37f8e0 113aa512c1557 e49beffd56ea80 121cbb72b7e4580
-26f8031ce2996 -1f3d1f778706a4 -4e1bc6b6f24f4c -acb40e3cd18580 -11a40dbd2390ff0 -e4b01b39aedfc8 -4909208f5105 ed15e61a692918
-5e9a786a0cba -9a60ca1191869 -1aefa63aefdf45 -4ba48aedd7a5d4 -b97b3a36c227f0 -1222112ac89f070 -ec68babfc37d30 c70ffa0f6f31
-465b40360ff5 331f4286c919 -1432976a604b -fe829de4690 2c435d308e73 -2b91b65284f8 1832efd56dee -5cfa4e6a8ff
-55d0f55516775 -4cb00f93e453d 6f393af1ce6eb8 b14278cbf8e4b8 89c56e2a8508a8 472543c0bd3b6c 1e5b61da57ab37 a33bd84b0614a
-149bd4983cf851 -8314e5bb0f66f0 -ca3d720f302cd d153014790faf8 10b4c45e0390c30 acc8f462dd61d0 5086f5874ca090 1c5a352da5ca51
-154020f4ef891e -c5ef3b7beec928 -e698bc0412f480 -62ab9a01e84a8 f331236c82daa8 116ff5153684680 b08dbd71f97300 4b902836dc98c8
-d6426ce1129a5 -94f4f86e7b2f48 -11577a0b6613770 -f6989e92958f38 -1a99abe75599a f56b8a3695d6e8 119da3dde9fca60 ba1ba961150740
-6a66f4d159901 -4baba72de8ba58 -ad79a6a40ecbc0 -1145b110ad2c960 -f7a3c9f3d1f440 127a18ee36dbb e49bfac4886500 121cbbb24ece370
-280b980a51917 -1f45ab64cdc963 -4e18b7b07207d0 -acb39f043e9058 -11a3ffac5fac0b0 -e4b0027c7c86f8 -48f00bf6c481 ed15ef2ad82468
-8e01b0f3eeb2 -9bd9581f3e6c8 -1ae73f4ab3b5f4 -4ba35b27dc00ac -b978d284ac18f8 -12220d176497270 -ec68790a5aee48 c726f77dad41
3f73a55797a 5d70224c0c4 -d5d1e4419ae ff4e396a944 2b0b2bcd9a0 -2533a01316ad 2541b0454dde -c22a427c083
649910686e4f2 24bc9279981efc 90df80920af400 c60de70f53d848 9636ca736e6c10 47538ed5d2130c 1d0e942105ad5f 981bef445282a
-488a29ff035928 -6a80758e14b0ac 15e4cb69781fc7 e84699e6ccf180 1153b5928b5f840 aec78ffc979bc8 4ed4471ee44534 1b685426155c79
-6f3d78dc577b94 -d5769430346378 -e131bfd6479b68 72714660cbaea f10844837ab1d8 11c3e871010b430 b06616dc479070 4c6d68593870d8
-4c18ace6dc4200 -9f9f09430191a0 -113de92e476c0c0 -f29e85a8652730 -acaaf3502cfba f877968c1f5a78 11ae8226a97f480 bb34b61393c4b8
-1e7e91e66809b2 -48b26208eee020 -a75af76ffbc210 -1157a346cde7510 -f8c84a49412868 -b8efd7b9422e e65a4d712b0b50 121a61c1ae6f500
-a91cac7b9f37a -1d7030d31b4d50 -4cc6540434cc40 -b0b6c0a463e028 -11704e09cc11450 -e6f199bac08eb8 1d2ad1199eeb9 ec1854cbbe6758
-346465eccc72e -9a2131ab53a68 -1b8132f9707463 -4e84d0bcf3eb38 -b8c9646090e298 -1236b863d930520 -ec057fc5f01b98 -ea96007c286f
-1c421284297b 2bb4deccc7f9 -10883de91ba2 -b9ce6637b9e 1bb31d976620 -1f0acc156cfc fa24c833878 -37459ffba39
647e056acde82 24bc6eb0ff34b2 90de4cad2f0a70 c60c9028d02158 9636b99db59a78 475687300d5c44 1d0db85880c5e4 9817229af253c
-488fc2c3dc071c -6a80eeec3a7da8 15e143e5d79f3f e841855f377a20 1153679805bfed0 aec6e1a134e318 4ed04ec60d81dc 1b6712515fa61a
-6f518a9546bf74 -d57634427c1190 -e1362b274b1ef8 71f93010dabbe f0fdc64cfde7c8 11c36990be26680 b05d4376732b98 4c689e5b8e7318
-4c5b06ae5736d0 -9f9b061b6e16e0 -113df3987a6e1f0 -f2a012fe30bb48 -ad13ccc5071e8 f8717aced644a8 11adfcab67a70a0 bb300f78a62848
-1f242536ff1b99 -48aa6cb61370ac -a75968aeb38268 -1157266935da060 -f8c5bc9bcd1a48 -b61b413a717a e655786ec178c8 121a48e6f210910
-ac439c7878e3c -1d751e1986c51f -4cd07c4686c238 -b0bc4c0bf1d750 -11708c7861ecf40 -e6f2aa23a95bc0 1d30bec9274d0 ec1a70b14f99b8
-2fa3dc72fd018 -9aeefb640e611 -1b924a16ddbb62 -4e8d626eb04e70 -b8c934cc21f108 -12366af82f0f570 -ebffcefaf8f8a8 -e4c00f506c05
-29013852383 1b0eb871f53 2a6ed45bd78 -aa44d9e7cf6 15d795ac0ca7 -20de11f1ccd8 16fa1636080d -67093cb9009
5cad8d2e916aa 2404314298a892 8d49975e3c7660 c9cebd6caf9100 960ea13bad7688 47deabd2b3434c 1d4bcebfda4d35 9abbde8aa5e77
-47e312d4ad3088 -6ab5a673069384 a4cb458c2573c e44b726cf52c00 115c18b6106c220 af0385862fdd30 4f457ef0e03d00 1bb7b969da9f4e
-6fe3c889478268 -d118e189af66f0 -e925f063798a40 -75b9a725b1ced f269e8a49e03f8 11b1b617ebc9440 b073532d41a4b0 4ca59375553bf0
-4b95bde9e111cc -9eefd43b0a41e0 -10fe3d6a28d9230 -fc0d2459c1ea38 -b04d23010a4a0 f7466ad0938350 11a0883d923ed20 bac28201d1b1a0
-1f83293019afb1 -496571be679244 -a14ea034d8e308 -1120f6b577172e0 -f9de033c9a8af8 -5df85854f1e2 e55efe937f2fe0 120d911e4a15a40
-b65b9b6c7cdc0 -1e7368bb00eb37 -4b292cc54a2f38 -ab2541da5a1af8 -116deb952ebbdb0 -e5d3c9592e18f8 1a4d6dc4b21fb ec0a4b4285e530
-36c43d75b0146 -a1fe022f65103 -1c3b7f01fd355a -4ca880bc185bc0 -b837977819a8b8 -12293ce87f926e0 -eb53d5f4b03a80 -2367d6fb9e4e
-1f6c924d1b17 1ebfd88ad2ef -e2c8ccff3bd -10160b623e18 39c3423ba0b7 -4b2ea3b059e7 305f150e42e5 -be8a6eed968
5ca87ab4e9f88 2403fec8f6be00 8d494d852eadb8 c9cdaabfd1d838 960bf98b253f48 47d9d224ac0c74 1d4dc35634a7b1 9b436a1bdf0bc
-47e40e77ba82c8 -6ab625c491ec5c a4c6eb1e051f0 e44a27b0ec0e90 115be1ccf00b040 aefc9cee7c2e68 4f4a781c9efe60 1bc6897f6cbec6
-6fe708a8189218 -d119414e868bb8 -e9246b5cfb2b38 -75c843f362661 f2656bde14ad90 11b114808c7f560 b0790ac1a6ffc0 4cb365f7a62dac
-4b9d548c8011cc -9ee9c5291e0b70 -10fd6aa2e5c1e20 -fc09d9296e0850 -b0a243cf0b838 f738556bad1608 11a0b3c29dabec0 bac8702bc566a0
-1f8e32d93d3e74 -4944ec38e8c4f8 -a11c1318001940 -111fcdb66dd4dd0 -f9e228560f6ea0 -73069935a438 e55ff5cf9dbb08 120daa1da45ce40
-b5d4aeb82f450 -1e77a9174b5a39 -4b360fa8108618 -ab2adb5ee38de8 -116dff7b8630a30 -e5d2d4e7e2c560 1a58f1e221cea ec09fb48bc07f0
-34dcde5edf011 -a1ec648b669b4 -1c527e5b2e3ba0 -4cb207b5aea160 -b838fc44a72f18 -12290bff368fcc0 -eb5119fcb8d390 -222989e16609
86560f8af8a882b 65db49912846de9 3234f320547aa80 14be5fc925769c0 7c78a93b847e6c 1ae432c6473c14 7dbe4d340c1db 209919f4b4e5e
32d857a05078c15 258d32348b5a820 18219fc854f29c0 12545e85dd4a420 ae347f8e1b7650 4b72dd4747e668 1f54444594f191 9ed5f4460b434
4105d09a2cb8a0 -45f54801f1b28c -1254c91f4030d6 c981fb2dea9488 10394424661b780 ab903a3b47a0d8 4e5660e8d00d60 1a9c3039e305a2
-4832ca517d4a30 -d7dac0134b5ad0 -f56dc0616574b0 -d42c0ac940c0f f270ee4d0859d0 11ab74f015e60c0 ae95b719256578 4a603a36e3050c
-342594f2403bee -959ff82a72e370 -105d44a57821790 -ebff3b8fa66b00 3fe727a26b0bd f8103e814b5d38 11af075b6ff3530 bb4e55b567cef8
-1a53ec8ed6878a -4b9a8c5898d984 -a819845f216360 -116478bcc376a20 -f371e09442bf80 12865e78f5373 e5176a4b3bb088 122186d0ae0f310
-93e7427015caa -1f220e215c1f0c -4fae0db89b696c -b52be975a31020 -11bdcb278c31320 -e5b352be610b08 -162b2bf62c145 ec0bad8cb4f950
-301f810552b46 -a0af94ee35d6e -1b731e6321c18f -4cb61ec83763e4 -bac41af9217b50 -121370ef34ace50 -eca516f925b140 -367edc4afb51
864c58ee3985b6a 65de5549fc982f7 322b3e0c5f6b940 14b1168f617b3a0 7cb07d9a8ca40c 1ac35331cf6bf0 7cf6c8a6387c0 20b610d210e47
32d58062c28b060 25983c020481db3 181a86f81840c00 124e9cc6a671c30 ae052b00003420 4b60f5bad18c84 1f5262e7d88505 9f509b12f8163
3fe1df2fe27c1e -4668ef45ec9d50 -12f651d85d9db3 c901965cfc7978 1035804a8468df0 ab80313adc6998 4e561b13aea9b8 1aa4c65de70efb
-492a2507bb9008 -d8310f5add61a0 -f5ea8855583ce8 -da2e907629378 f24c4b52bbfb98 11ab95d1bde9070 ae9c0bcd86cf20 4a699b0646de08
-34e1661e2dd996 -95bebc7f194d60 -10608d9995e8de0 -ec26399a7d3d90 3f66d881d7680 f81de3c5730c78 11afb75bb284140 bb5995ede9de48
-1b1fc51d61762e -4ba3f5ea7715a4 -a831c746e01a20 -11658aaa078d8b0 -f3727522de5130 135eea324c300 e52307b4b4eb80 1222446856c74c0
-9373c9b43529f -1f181ce6f3bc06 -4faadc28d5df7c -b528d08984ce68 -11bd667c5bd2b40 -e5aabaaa5a8a78 -15a7f2dacebd1 ec140ec033afb0
-2d7b304932866 -a25129e29ecc7 -1b8c08029cd7c9 -4cbfccd7770248 -bac552b0babb38 -1213399ef7d07c0 -eca00155688d70 -30f52c5c4cd2
7d534a5dba647b0 5eff448a23bafb1 2f03abb09c1aca0 1372523cc376370 7ca97ad21c8984 1bed319e9bad15 7ce4ca484f3a3 2085ace7c5e6e
2f08ed7af116820 22c70be78e83540 16fd3484091d4a0 120aacef8a4dff0 ad70aae033f5f8 4c62aeb3959f7c 1f3efb7743ed2b a0507c6dddb34
2d152e76f14890 -5a2a22eeffb918 -1ed39268be12f9 c795b7c2db25d8 104836c1e4fbe20 abb02fdb89d728 4e6cc0bd9071b8 1ad534f01f2fbd
-529d8685c3a048 -e2bc3d0df09cf0 -ff9f4a31926310 -1503aba3c5d774 f4c29f529077a0 1197143490fbed0 aeb152154a5820 4a92a01bc9b6d4
-395ded2bc0ca00 -9b3728cc9fc068 -10c643133ec59c0 -eefcabd6215b00 30dcf0994a8a6 f71fca56d3bcd8 11a3f3698733280 badff27d364050
-1da5aa593e3cea -4d4d899653bc28 -a8a77ba954e8d0 -1115e72e4b35ae0 -f5b043b8563b90 1ccdbbe88899f e41d81d1ed9808 121528719143b50
-aaafd15fe2868 -1f496eb129d361 -4e6aea78b3c080 -b1b9878d8f77e0 -11c0bb114fb1120 -e47e12f7078aa0 -1a281bddb7431 ec048dc8b57198
-327efff15b690 -99f9f7e42cba4 -1a79fc055340ba -4cd7e5b1a16174 -ba152cc00b4f98 -1206be9c9a11c10 -ebfe89baff5268 92055ff3cac6
7d4c27f5f4f7113 5f066ce77e46693 2f01a492fe9ab40 136ef0056bd1e60 7cb7a3cc115d68 1be59b1273749a 7cc83f98f6a4a 2176a890cffbc
2ecfc76ca0b90c0 22e8ea9c344d8d2 16fe6d16fad4cb0 120ec116dec9ef0 ada5f9e61fc8b8 4c6d7adb59d7a4 1f4c5d0ebc00c7 a036fe3192824
2cfd07ecd00a52 -5a84b136558844 -1ef2defa4ca58b c7bc117d068640 1049b60985143f0 ab9f5d4ccea7b0 4e6f527c040c08 1ac76cade3031e
-52bdd1bf1c1574 -e3217172233228 -ffe2153f6c6b50 -1507b6ee45cbaa f4b8675322a620 119568699afdf10 aea54b755f2030 4a7c887fa24b38
-3970cc04533d1e -9b713aeeba1080 -10c921a7e46ec70 -ef049d4f4f0368 309f08eca1663 f71be613d17888 11a33441746b080 bacf393ea875c0
-1da6a41e69e9a6 -4d5f359a15eed8 -a8bc1ce23dbd78 -11162a197941e30 -f5adbb5f6ea7a0 1d3c27207a402 e41496a37ccd20 121467c2ff563c0
-aa30cfaf33858 -1f425dd897011d -4e68f858af73a4 -b1bb0e19901440 -11c1076b044cf20 -e483cffbcb9fd8 -1a7de30522e14 ebfe04978d61a0
-31adffd575807 -99ac5a5f1b3b1 -1a7980c2d1c189 -4cd66e949a9aa0 -ba185528ea7fa8 -120706e3e63dcd0 -ec02912c857490 8ddb2a85f614
5473b2a80b21f69 59360c84d34a560 2de26ed1404c720 14715149a910e00 6c35ab88dc6ecc 1b9d83e11c85f4 8003777734b1c 1eab59dfaa0c6
1e65030fd002718 20647c294591c20 16b9801998c3de0 12215909bd8a400 aef03db069ce78 4a4fdc64989848 1eb0a316a45392 a3bd5bbff4b54
-26c04488322f08 -69414a4097a964 -1b2e6394828483 caf35a01f4ab78 107f49b0add42b0 aa48c487b15c18 4ebdc611851000 1b337f5f18afa0
-82408bace98cb8 -e7905de51baea0 -fcf425d8bf1b20 -97dbb153b4840 ee1d123a9bf0e0 11c5aba75d80580 ae79b46d342cd8 4b11f5b6120efc
-53311cfbe33a98 -9b61d6a114d980 -106513fdbecb630 -e591e194eb99f0 -2c640dfe30319 fac8149dfe67b8 11991dbddc04670 bc79911a7231c8
-26dc9fb5c6b4fa -4e60f45d3304d4 -a7a79dd22e6888 -114e44c520985e0 -f8c764afba52a0 39bf7b4e843e8 e7c1f40dca4860 1218c35ad3bc850
-d78a7ea271b45 -1fa24c07170aa3 -4f6c02a06a9ff0 -b48c927c362ab0 -11a80f9bdbc3bc0 -e7dea3b09acd70 9c4f23b2f02e ea84e1e5a4b830
-3def3dfaed37b -9d33a40ba1ffb -1b8b403dc6cb75 -4e344c4f3833ac -b85ebfc90a55d8 -12459bf7e87c190 -ecf66feff0e030 -176b65d7b5d19
5474d573c7afdc6 593502bb4a2916f 2ddf6e73a9120c0 1470f5d39b9ce30 6c36a34d749700 1b9d5140304c21 8029f39e659a1 1e62b04431f20
1e6590785be3107 2038d8c6652296a 16b7368cd03b9e0 121d8e76ba95470 aec4be6ebad748 4a4ee215438ed0 1eacf1f61a7dc5 a39a9ceffd84e
-272edad2f14b72 -6953de528c934c -1b5d9af6dca21d caae2a43fb3180 107c62abb7423d0 aa46e611124090 4ebec6986be544 1b35f86f9b3f82
-81c6d13d33cfc0 -e79b8bd0760758 -fd0003a8bcbeb8 -99cc1703c9dfa ee0944688d3260 11c58ccaf224750 ae7e4a5b7fb0b8 4b15a31469ee34
-530910d40ee6c8 -9b4e8378337118 -10637b16bf58b20 -e58c4b19a9cde8 -2c0970b12ad2b faceda26e30ba0 119937918441470 bc7805f568d908
-275271fced3dac -4e636f23dbf7cc -a7a5c62dcb5b08 -114e12374e94d70 -f8bb2de1047cc0 3af697ee36f64 e7c1212185a9b0 12187bff4e91ef0
-d9449638eb68e -1f9f81d433baf0 -4f68ed566fddb0 -b48d76cd1b4d08 -11a822d6d91dfd0 -e7dfc08fe65790 9a887f7b30bd ea808fd7fdb2a0
-3bf1929884129 -9ecfe473fcc16 -1b963ad2c88009 -4e3b465ee450c0 -b862e6de2a3700 -1245c6140c31870 -ecf85b95b704c8 -179fd4e86cc03
549929c4af89d6d 58571a2591103db 2eca08345f55c20 134fbbb45da2160 6dea191aa8386c 1b90778445e7e9 81760cbe350c2 1f4277f025803
1e79e30d1e71460 2038645d6634308 16418168af00370 11fda08300d30d0 aed2b5bda0a808 4aa5e1fe61a9e4 1ecec0ffcd9c41 a546de288230f
-26d4d920d3b2c6 -69257454baa778 -25f2ec0180e97a c27d0c54203e10 108b199949805b0 aa4b1208442eb0 4f0313d3060c78 1b71a00a186f80
-7decb6ccb420c0 -e7589f86d79a60 -102b51dbbc09d30 -1a356d5a9e2a9e f0ab52b882f540 11ab001b5774650 ae9e020c15eb40 4b47ec00f056f8
-5227949482e7fc -9a33c69497ef78 -102206f370baeb0 -ee24fc463d7d58 -26c64ba0f469e f915cc13f729a0 118e25d9e767710 bc0b9d4158f650
-27c138bd0ac472 -4f026b51dc2294 -a23d369903a118 -1102f000d266290 -fa383937a06748 3dbb2fef81496 e6c6b5dad988d0 120bebc6b797840
-e1795d2cf6486 -208fccba317984 -4dcc96f1c5adec -aed4831e294490 -11abb6486abd760 -e694f403fe45c0 5a4eaee40c36 ea73c9c1b91a70
-3e08481c20231 -a51c0fbdc92e9 -1c5518e51e0fff -4c72fe7496c2b4 -b7f707ad1760a0 -12365b36e1e8540 -ec52db817ed008 -b49b4e685c4a
549bb35927174e0 5857374d9b60102 2eca46c526e5780 134d0ce1c29bb20 6e09dfd29f8df4 1b87572cb9d710 812147d814dd4 1f724890eaf6a
1e73b2e86a3b761 202e907a025aac0 1642ac61552e8b0 11ff8d7f8e157f0 aee763eba3b838 4ac3bf9644fff4 1ed9f6ee173902 a5e833ae04a12
-26d782ab9638b6 -6961a85c82ad28 -25ff95093038ee c28110b101aa88 108aab85ef5d6c0 aa510fa9119490 4f06376ebb1184 1b71f1bbea42d1
-7dde886262b108 -e7716547029438 -102b5589223de50 -1a3c1035a75867 f093c746509960 11a9852e3846b50 ae95e048f9e600 4b3b1183809a48
-521053a05ccd14 -9a1c9e0d52d5d0 -101fe8413c321d0 -ee18584e594498 -2729194703bd3 f90452528c1910 118dadccc910470 bbff57e658a780
-27d397c4ec966e -4f3550e57212bc -a261553d78cb70 -1103c56b1b5c160 -fa435ea8c9fb10 3cf9fbaf21f88 e6c2b280b3d4a8 120b61753f36fc0
-e11306d95ae9a -208fd763bc1de2 -4dcef3ffa33954 -aed34416929cb8 -11ab8d3e0bd6de0 -e6928211d31ae8 5a42b3fd0ef2 ea70036f7b9450
-3c874222255e8 -a4d1d5ea8a7e4 -1c57bdfdcf82b2 -4c6bf378294630 -b7eed6a2187598 -1235e666f4c6100 -ec4fa144f614f8 -b4e347a03df6
-8644c8483e794e2 -32945853de29d27 -3f5ad7ab2cecb0 4953dcd4189920 3532c2b28c0d86 1a8f6317fcc97b 95f0257a70624 2fe3abf73c5ff
-65d1449545b81ca -2580eef02f02780 46ec7af4f7f0a0 d882c0338ca550 95f21b6b85a818 4bb9051d920370 1f261c4f747997 a045d3224ae80
-3217a73fe7b3940 -18113d845bdfa70 1422de4c93f358 f628d6a867f3e8 10629c91b5569f0 a832a97de37cb8 4fb0f2abde94a8 1b6c610c7078dd
-14a0674e99e4ea0 -1249261efa56fb0 -c8cc7809ee08a8 d978dcd83aa70 ec1baaee169f00 11644242de448d0 b52b1c0b436070 4cb40597186828
-7b973c49157cc8 -adf86352e6c6b0 -103724909cac820 -f2838e8754f110 -4174579dfc0c1 f35797f79b9b68 11bd87a987e53c0 bac35771ebf290
-19e48cacbcd5d0 -4b5dbb1101b4fc -aba70e4753a0a8 -11af86c64d307a0 -f841f5e0506600 -14f5469495480 e5ad7e4114f520 12134f1dca7ade0
-77e66569cd728 -1f5795e67854df -4e526a256db97c -ae9537b31545d0 -11af5937aa24a10 -e51d81842fbf90 15e38ef5b59ee eca3063371e110
-1b2d4bffc376b -9f6e83ba57dc6 -1a9659f08a267e -4a59063e64830c -bb4cfbf6e3d048 -1221967e1250710 -ec0d9867ed1e88 355e6d7f41c9
-7498b69ac2aad4a -255a637cbcba046 2291a88a0fb066 5f650d8c152d30 38a90ea8f69438 1a2ab7ae691e94 976ae38aa4d72 2f471fd86c031
-58b310069d3f739 -1bc0309572730b0 954b76f97e4528 ea33390ead2558 984273a91d4230 4ae12dd73e84a8 1f4da01de7d52f a189ad3415eaa
-2cb961c515ef2c0 -147523afb00ba70 2f9a0a8f1f2990 fc4ee630ac6068 107592aab9edeb0 a7230774d561c0 5019ba7508fabc 1b94ee957e4cc6
-134741395262a60 -11abbabc15b8210 -ccbd4b18056310 c6bf0c4808318 ecf23c2a295fd8 114c7c59d776200 b55253af9dd070 4cc309f93e7ed4
-782a21624346d8 -ab9b7f8c8023a0 -106955646fd7870 -f6e31049595f70 -4f791600939dc f29c5931f80118 11b0cc2ab3e47b0 ba3e3af25d5f60
-1c30a179b7028d -4bf7a66397f258 -aa10065aef1018 -11780137fb45cc0 -f9c5dc883ce060 -47798119fc88 e494fed94dea00 1206697621fc080
-8d55196208ddc -1fc07530b1e36c -4c19a86953a854 -aa8031d1cf3ac0 -11a961f99012f40 -e403af82f0c6c8 1130977142df7 ec927adbb03638
-214261103cf49 -9b26ec270ab7c -19562920537a1b -4a3fd41faf2324 -ba5aedba13d5c8 -121a026630f9d60 -eb6033d3c1f6e8 f5be96f35a6e
-749746c1d72dea1 -25574850453ef2f 22d9330d201e94 5f941ab91b0560 38d51dc18a29bc 1a3256109c195a 97aaf75cab71d 2f854e4ce20c0
-58a93169ba0c900 -1bb7abff9070020 956ade0e296780 ea1d3a54a01830 983725a5e16350 4ae6a319970980 1f617eef3e4ed2 a2cf2e668fbf2
-2cb2194e46bf6e0 -146a120ed360450 2fc97b2ff8b2ce fc3b1f32744270 1074e5fd9865e40 a726a7a595f1b0 502fc1a3a80388 1bacccf1e24288
-1341b8becb8c5c0 -11a31920d389f30 -cc8cd037e501b0 c660caa38c7f7 eced84ef5d1310 114c531c83dca40 b56034d7499d20 4cd33eb88dcb64
-77f6f834453344 -ab35efaf1e5930 -1065fd3b8b80fa0 -f6dced2b8f5400 -4f51c4ef6ed2c f29733998336d8 11b13ea27b9f670 ba46c1c706de38
-1c0ad156d84f2f -4b78325bec3068 -a9b720418d7748 -1176f8fc4981ab0 -f9bafe38f0fec0 -4ba5d9445bde e49a2e42a52378 1206cb6696f2780
-89f666ea9f352 -1f9a00baaf919b -4c1fa6cd42cb10 -aa850c26948360 -11a999d5df1fb40 -e4032756a16318 1153caf52f7f9 ec957a679958d8
-1dc2af9d36aa7 -990afc154c094 -1967bd3d85ca3b -4a4c52fc3d8ea0 -ba650c928b1b38 -121a3ca73517ec0 -eb606c40e32b40 f6ddee67d7bb
-250d8a4b0dc27be -12236f3487c249f 757bb0b19bbd70 654c6eed1c0d0c 4bbf5e45425f94 1afa8de43a0e22 99e78b391cff2 2dc448f773711
-1f2877962c1cd7b -fed65896681a71 b711721cb848e0 e57613d6e2b400 a78c7197d164c8 49a0577fd78144 1f87e14b104d79 9dfe4ad7ca396
-155c47b6e632560 -1193765ad4fdf50 1dbf76545a6506 f2423551b0fa48 10d286fd0146f70 a768516437d0d8 4ff9c2052a5dc4 1b49ef44c70048
-da48127699b828 -1171ecdcb149270 -ddda2d8494afc0 8a3d1b2a83cb8 ea0af03afc7440 11b65f702f9c650 b27fe339ca14f8 4bd2eed446f924
-6c08e3f6e477e4 -a84b8e70fb19d0 -102e542c1cf7400 -e9e0e7f4060a00 -950876270c04c f964bb55b26ee0 11ad9f4b2cee5d0 bb3175b8551198
-27489cd1a5aec6 -4d366d48e35adc -a8656231bc46b8 -1153e04af781350 -f93cf235b8af78 -1880448d4c1ae e6ae93007cf3c0 12341ce93e25cb0
-d86fe678403c8 -1f625db90ca413 -4e21378c7ef550 -b253d4cbc5e200 -1196df3eb180d60 -e8ae2d318123a0 1e7075db4bc27 ecdfdb3a8412f8
-36cd2ea84d4f7 -9522c77e591ec -1ac1ff82cf09d6 -4dc8e91f585e84 -b94fa1a464d768 -124eebb1834d740 -ec869915d4af88 -cc7726ab4106
-251dce2a4096fc3 -121b5eb16686fb4 75f523cdf1fa8c 655b457836afa4 4c0f67ff6c73ec 1b06fb9baef77d 9a010aefd4b09 2d6128384112d
-1f14d4bda9ac790 -fe6587b823d860 b7133391177418 e576d885099580 a789fa17f8c920 499cd9e7d1c5b0 1f90d12e13792f 9e73c252844e7
-155779f74b4cee0 -119355e029e4780 1db7394007c935 f23e5e97662d28 10d1fc5e88bf6d0 a75ef3afb62d78 50042953e20a68 1b52e4d120e14b
-da469f751c00d8 -1171c6909de93f0 -dddcc40e86afe0 89b93c39405f2 e9fd7479b00770 11b589c0ec5dd50 b2867fb93b2d60 4bd9129168b18c
-6bfd8a2b076bc4 -a83e91cc042f38 -102dc6008c10ee0 -e9e2a5fd086a00 -9593d6ddb900c f95b4b7cf73368 11add09c5905670 bb3495ff821a58
-272652a88288a2 -4d094648ae4444 -a839b41e324820 -1152b5f7a838d50 -f93962930c73e0 -18930f9566229 e6b0e79775ecb8 123443fe40625e0
-d6d35faed5e4a -1f6efaa057060f -4e2805ad118fd0 -b254cdd17bfaf0 -1196d04af526a90 -e8ac7c687bf170 1e8aca0ba85fb ece197e37fb7c0
-335d680ae581b -96ed495f34c13 -1ad26164e0e4a4 -4dcc990fc1bf6c -b94f6ca5bcd900 -124ed000da15210 -ec84f02490bc58 -cace2cd79906
-24b55ea2c57d2b3 -10d3a592a6873c1 823ab81d897098 7bcfda48ab405c 4b2d679f3056e0 1b2df48ed324e2 9aab4296fee54 2fd8003d6a55a
-1f20b503e5c5c16 -f00402407cbf48 bd8f82738265f0 fafa46a1e52390 a6736b6b611e50 4a23c8ec9982b8 1fae42464370e9 9f1621ea5e51c
-1546abab984e3b0 -112700dacfa6650 15a14de6e2dd92 f901d85bd841e8 10c8e7a5b580690 a7a322f2ccf828 5047c0815ea1b0 1b768d980b9e04
-d6d5ce0666f9e0 -11291e658c452e0 -e5045bb8928840 -158232b1d65f8 ea8b9211d46ce8 11a330adcf09ae0 b27430ba3f7238 4bf9e5b42f3cfc
-6aed2972b0bb70 -a65b81e65d3a48 -fdf2a4f21d5050 -f1539fd796b528 -9f2384cb40dd4 f8244c28a0f798 119f2b4e50269c0 babe38c8058b58
-277d34d89dc78a -4d82167c9a841c -a258459770e778 -1117800bdc0c3f0 -fa72abbb1f3208 -133857e5ff14b e5b2f57113fc00 122737b35d4d7f0
-df4ea9a1f4f6a -2061ccce0734a0 -4c99890ebdcfc4 -aca51151c901b0 -1194eb04c8175a0 -e787602aaf1ae0 1b9d386e672ac eccfaabaf38190
-36b69b18816b3 -9dd7f8cde0df8 -1ba5129cbb0991 -4beece256f3668 -b8c10cfc688568 -124168748e17200 -ebd38522ac2c78 -75f30d08872
-24bea5a4fb7f553 -10d5a0baec24f56 8264aae71c83a0 7beb955ac4470c 4b3a8913e98ef4 1b2873b83199b4 9ab807aaac8e8 2fce68e07ad93
-1efc49984e06099 -f160db3d1b699e bd87772a432f78 fb035c4873a270 a699cde0dfab40 4a5d5a910d5c90 1fc27fc8b5a7c9 9f44d27d4a6ad
-1546fed9d189f50 -1127e3d95b82980 15ea69e759dbb8 f8f0ec4e42e248 10c9f3dc210cc50 a7cea87f5a1f80 5053b3cb28fd6c 1b6d9f465d7424
-d6d48b303cb120 -112910a55741f40 -e516d0c1f18640 -171c608f118c5 ea8344e4359a88 11a3c4afd2087f0 b2724e7823e210 4be95247395a44
-6adf5fe2ae6980 -a63af7ebaf42f8 -fde34402318860 -f157429bf99c58 -9f377f703d2c6 f82629c29a25e0 119efb617535b50 bab3a08647b4f0
-277037750dbea6 -4d5e9035758704 -a24bfafc2263e8 -1117883390f8af0 -fa6ce0e8e3f080 -12d3eeb2d6520 e5b2267a3e94a0 1226d6105bd9cc0
-dea06b746502d -205e983778d0ca -4c9bd21e1e0e30 -aca32161557f40 -1194adafe3cd830 -e783c1f1102c60 1bad4cd640e03 eccdb83ee8c680
-35816b804bd73 -9d5e25d6b649a -1ba8752b2e1717 -4bed53eb6306e4 -b8bcceba2db728 -12411de2a8496a0 -ebd127862b5e30 -72b5222af65
0 102408d658c9fc0 141eb69df421540 c54228e3078318 607c2e693a06cc 2142f6ba3b3ae8 abb2ef065eb21 3620438086d18
0 fa28a67ecc9470 10ab5bcaa054060 a6e86052a2ce10 4d6c852498b53c 1f09026981c013 a0cf4654beaa6
0 e7670060e54a68 10522c0e320c430 a706a583efb1c0 4e5eedd15900a0 1b9aa1a7b4574a
0 f0f43603881c08 1175b0e764c3bd0 b226b1013c6be8 4c02e7af811fc0
0 f5178b5e5c9e80 11abf609e2ebef0 baefb93810daa8
0 e50adb07b4f8b0 1225ca13113d7e0
0 ecd03ae8d6e0c8
0
a4379ea52d3 102851ac84e481e 143708991d665b0 c5c1f00bed7280 609c434cead6c8 2139148497b478 adfedb6816e0e 356d0ca4c7c01
-101f5bddd64970c 29f326712b7b fa0a5535956750 10a6c859ddaedf0 a6ba882e54fd70 4d5de50d70e090 1f0cf1ab8c226e a18f630463d43
-14197a798ff0c30 -f9ccce7189fd38 -4f8e8e3dd2c e736b3c51d9958 10505aede274950 a70a9daee9ad60 4e61312f2ebdc0 1ba3cbb016f71b
-c523355e62e468 -10a980a812eff90 -e76886767ed670 -461443b649c f0f3b6f91046d0 1176c1c1f0e7430 b22478be6b68e0 4bffece7fe0998
-5fde0abc5a651c -a6e88065688590 -10514acfed171b0 -f0debf5941e470 b03395dd7e0 f523a193a22500 11abad5a4a76100 bae604e4164f60
-2157ecbed08b58 -4d3c9f9b473298 -a6b95511a8a7a8 -1171e5ae5061f50 -f4fa2dec608330 1237823488ba e5061a6e2619b8 122528610e7c820
-add54f78e812a -1f0cc1d99519ee -4e4ed11407a418 -b2179ec5a37950 -11aba1753200c00 -e509d9611d6508 -363a55a417f ecc93b5790aec8
-35dac970c8f06 -a226f45070da1 -1b91cff8385a38 -4bf72681ae957c -baec52f87890d0 -1225c2b74969d40 -ecd2f1ffd69880 -4b521353c30
1ccc73c54ecfd1 11f8273a02a5acb 14fc8d0f5e8f6a0 c7f8b95d6cce58 60875c4a60d0f4 21593794a67fa2 b15770e514a55 353f7195df68a
-e14436c51005b7 1e9679ab27c24a 10b42ed0f170d10 110297d90637a60 a5ef1636916bb0 4d52841dd95dbc 1f2c3e4bfe7bcb a28685f4cc463
-12f72981e87fca0 -ef65d72b0c20b0 45811ef6bd754 e96836d24b5540 1058d56734f8970 a6ad9fa97786f8 4e923f5991b528 1bcf63b9ef8769
-c152d5a1657c48 -10b2fae60ebdd20 -ec3520582bb918 -6832a3655a34f f3328d6b939d90 115ef577cdd16b0 b2518733893e40 4c2b30c6796ae0
-5fd37f70d3bd00 -a8488f774e9728 -10a049dfd6f7970 -f45d449ff22578 -94df43eb2af0 f3f54fb2519db0 11a244496856550 ba7cfed236d448
-231f97c35ef6b0 -4e48f98c26230c -a74c184a447770 -112984e8f640920 -f747bb24277388 997da041f452 e4113e1c11d848 12194882a81b660
-bcefb161180da -1f0767d398b848 -4cdbc887f18bac -ae5e76825d1a58 -11af8b153caffe0 -e3cc90a2e474e8 -46811be0b0f7 ecc52309dfb630
-380d72d1d318e -9bbaae43158f6 -1a8c8d2b7505de -4c10346e516330 -ba2ab82e417348 -1218c31ee6192b0 -ec28eba1eecc00 c5ad3f19be44
1d4e2aff5cdf2b 11f02bf1d035516 150290c140180d0 c7e114ca835848 60c476854e61a8 213cb0c6b616a6 b11a209ff10b2 36049ba2ee1e9
-dfd88f100e2440 1dcd88984432e1 10b3d37a2312f90 1102c2a0d9454c0 a604163b0c7390 4d743ca5c37514 1f2d5565feafef a242fe8a66bb7
-1307b694cc15900 -eee45b0c057228 446b279096a03 e970a5e5165d30 105a70e15de2c90 a6cc9f94616d00 4e9396b3c70580 1bc76f447ac002
-c15e7a7dd022c0 -10b28777a4810b0 -ec3d321171d1b0 -6657a4f03894a f3529c8f9b6ae0 116000dcbc782f0 b2517c11d0bd50 4c21b19a0959a0
-5fc7458c71fe30 -a836165ca15e98 -109e4caf5a85270 -f42a1b146aa4c0 -6e6563f695c3 f3fd69b3d3acf8 11a233a9ff1bda0 ba75f446feb808
-23126e552875b0 -4e35c3aac270e4 -a731b0d7a38488 -11277503a132f70 -f737f55bd50228 8c92e4bf90d3 e40fea4a976c28 1218ea647e6eb80
-bba44050f6e50 -1f078ba5e83d4f -4ce3c5497114a0 -ae5bea4f92bfd8 -11af6888f2e2eb0 -e3caa58102d628 -4772200e02e9 ecc13f82345d40
-3665f8765f208 -9c8729d990886 -1a9eed8ab688fb -4c0dcfa65f8634 -ba2896faa1e5e0 -12188d24bfbaf60 -ec289665713be8 c395cddb5c28
a035060ad7e559 13aaf0e437c9eb7 156956aeff2f170 c5b89447a7b4d8 6209b16e559658 20fb8ba049b196 ad13fb5070556 345c7a9ccff69
-40ace83a0ace69 31bcba741034a5 10ae4eae01cda80 106a07a8a464ce0 ad9a4d809debf8 4bd2b312d26270 1ef3c1f94c3e99 9e3d5376bfcb6
-dfe3b6d7f161e0 -eba35d964d1880 -1a4869abc4df e5788193ad7c08 10bbaccf062a130 a62970c593a4d8 4dfe1eb8f14d48 1b95013500344b
-b7b5597d937920 -10a3cba8b6251d0 -eb68c43ecef0e8 20d28406e3046 ecaf28e1375338 119e4a759224600 b119dc3509e248 4cc474f79d9544
-654aa770546c68 -a6f42a08295588 -104db892dc01ee0 -ec5bcfe8a98408 -7ded8b48e27fe fa956567e59d58 11a5b826914cd30 bb742271a22480
-29bd28b9635414 -4f892af077ab80 -a6585c35a49880 -11320186b57b530 -f878dc518b5d40 805615b6a063 e6cda51285d100 122e1c44d4886f0
-d912651548790 -1edb62894ab47c -4e7c2466cdf6a4 -b2e6bd2ea0f710 -1197bfbe62e9c80 -e85411fc4920d8 16cb10814e0e1 ec692844de0e38
-3de155ad6b535 -992460f568d08 -1bc3b5a516492a -4e692196b9de74 -b86b8f322ba890 -1248baad87554b0 -ecafd3ef894b88 -faa93dbc04f6
9fd59575a617e0 13adefef972e279 156f33eac8cd6f0 c60b9d7ec68570 61f31ca8dcf79c 20f8fcfa005e96 ae6dccb6a7a71 33f59bd4cfa5e
-402ded0f1a6be6 31e98487e15c3a 10a94744fdd9400 10662c6a35b6bf0 ad8928edff7598 4bd9a10165eac4 1ef574608a6a4e 9e575ccfff92d
-dfade780371ec0 -eb56290ee4ba38 -2135cc8f4886 e55fd4d8d5e5a8 10bc4a9e0423750 a64261f900bef0 4e001616450794 1b92bd0db51c6b
-b75f1381fe0d50 -109e4f3bc8361a0 -eb494b93a2f640 214e83a561172 ecc643e3ed00d8 119fcfd93fa7ef0 b11a144fae3608 4cbd834722936c
-652f6c435ce478 -a6f9431f225248 -104edca2dc3b7f0 -ec5e39963b1590 -7d4810f65753b fa9fefda4388c0 11a5a3e8ebc6660 bb6d51b47eee58
-29d192c3374af0 -4f8fd7511afd7c -a64e1a0ac5be68 -11303da048b3380 -f85e374dc7bb00 955f8fd3e70c e6cc882aca2be8 122dc489dbf7f30
-db22f8e20339c -1ef2f55f1ade47 -4e80405ff78d20 -b2ddf4e3d68510 -119753b5e513030 -e8504a238a10b8 16cd391886969 ec665075946190
-3ba60ba21313a -9bb20a9276546 -1bcc5743b2b557 -4e5e798c74ede8 -b861e278a458e0 -12485950fde2e30 -ecadfb2d5bcd28 -fb7f1d5dc1f9
9efc4c51991dc6 13d17fdf81fced9 15ea77d4f39efc0 cd833d6e9807d0 621fd2d283dd70 20f26714e56b00 afc37dc31fc98 355839e165dba
-43f9e15565648b 3581c5ed084057 10a11ded1c78d40 112c812d4c606b0 ac38371bc6fcf8 4c7013b1d31674 1f1c98c17edde3 a035328f39269
-df3c447316d0b0 -e9a4dc2648d0d8 -aec665169d9fb e63d85089f40f8 10b49372971d210 a6c09dcdfe38d0 4e3215c2ea2444 1bc8f9da51ba5b
-b4f4f4d9378dd0 -106739455badd00 -f1c52605eba440 -b60cd8db25fe2 eea322644cf650 1188881ad9b22e0 b12b5cd44854a8 4ce1003480f05c
-644c5f0a758804 -a51d41ab8dc210 -1005a73e87701f0 -f43dcffe2f92a0 -7941541550a37 f8c99f77466e98 119abf990539140 baf5b773370ea0
-2a5912a6013378 -503ea1b4ddcd50 -a13c8f52cdb920 -10e94960da9fa10 -f9deaaa85c4ff0 bd82f51d4655 e5d3e63f62b088 1220bb825a60260
-e286b9a63fe14 -1fd8a4340a9872 -4cdc3681e96a9c -ad309f9299e1b0 -119a330b49b9fe0 -e702b447466e98 12b9e4e304a1a ec554f2dfbb7c0
-3e8bb413abe5a -a132ec8a0b8c8 -1c6d1482e5ea0a -4c95bbedc11a1c -b7e69ef5642970 -1238a32ef80edc0 -ec05c02c576610 -37c33914c5cf
9f1d7680608111 13ce7620271a08f 15ece0baffca280 cd86f145420048 622bfc95652c04 20e5dffc63112a b097a55d113f1 34f3c199e344a
-41cb3907a384c8 33de96d1023c70 109cfd3b0f29e90 11292668f569df0 ac3607e0dc71b0 4c900ba3c81a70 1f20c979fff3b1 9f8877d1e18db
-df5afd7603d798 -e95c98eed43948 -ab889224ecd4c e6464e4a509a90 10b6e9e2a493c50 a6f4678ee23db0 4e37e2e571db28 1bbff595f346be
-b50dfdff9810d8 -1064452ab9a01d0 -f19773c9028e80 -b4bd7f5929f0e eec51237c87bc8 118a7f806fc4480 b12bbd06dbb430 4cd5699b5cd18c
-64798312603dd8 -a568cc17de9c20 -100a8ba07aec360 -f45b56b6005568 -7947ddda7d6b2 f8cfe16d5de240 119a85c19485990 bae9d43b105040
-2a357d7b584e54 -502bef0ac41488 -a140815f428410 -10e7b7ac5950590 -f9b9e7fc995b20 d9d534105616 e5d0a4d28d6cf8 122036556055620
-e1c698ed1ae86 -1fe04c39c4416d -4ce7288cdf3534 -ad37b0c419c6c0 -119a7b542003760 -e7034b5ab40168 12ae7ecb829ca ec526c8a680f90
-3cd3da69427d3 -a143696f6b1d6 -1c716425464a9f -4c94237176fa48 -b7e24355bb62c8 -1238179aa0717d0 -ebff6e9f9ccb08 -34c42ccfc0e6
-617ddcb8dec2a -739aef0387a12 45bafcdbe0beb8 6d8f0c493b86c0 4b57968829d010 1e2cb6d4ad6502 a4e0cf14acb14 36bb73c061174
-2e5f5246d2709 -233bbc6383a7f5 693c91dbf76d2c d4b492a19dfc10 9f49404fc4d758 488cf3dfcbbc94 1d66128194085c 991e2e1f3c21a
-50c06ce5cad29 -93342bbc8e04a0 -18831d518ad90b df9eb121d9a990 11330ba90c4a6c0 a71d38f06a7368 4cb573b80bca2c 1b6cad69b9a93a
-220e2cedd2c59 -c83281ea439158 -eab2caf602cbb8 -89c649577a6ba f20873d6e8b6b8 115658567ad00f0 b0aef509f18690 4e7ae2b831d728
-1ddc9af753129 -980abeb44401f8 -1174baf60c4ce30 -f242e4ee9434e8 a5cc38ac79ede f8ed9ccbd72fe8 117050e55d90ea0 b8ca5cbb4b5be0
-19fa0b18b822d -48d0f4833d9da8 -b06e743f82b1d8 -11d348a6fdb8af0 -f8c38c53933bd0 f8e79d1f4c92 e6f7e83ad78008 12371eb372e8bb0
-42ea73270eae -1d334d4956dfff -4ee9e30fe68200 -b05e431388f638 -11ada608d8f7390 -e64de252774d58 -1ca754d1194bc ec0d18adf69128
-606dfe2d8038 -9ac47b8107a28 -1b77ae02de82ad -4c59b4873384d0 -bb20253d0a5e60 -121959949462e60 -ec0f168d942820 f1b8eb0e5dc3
-1fa6d2fe63bac -cfc08c8b72c2a 4a56ae193c1820 7443bb4c3a4a98 4c1a31eae12a20 1f0b747399f604 afb0ad49969c2 365096c85d83b
-89ffb4a5e17c4 -319ce75f702758 6a531262a385a8 d8c364c864aa40 9f0e9daa371ec0 48c23f0531df68 1dbfa1750d8435 9d490cad29172
-197c2bf247de38 -ac2b2b17fde8d0 -25903451849598 e5b891af60ad40 113f7b076a59ac0 a722f9e58bc6a8 4d6c4e2f02bf20 1bdc9b4f859342
-18c5811505954d -dd75107485a218 -fd3a148a066a00 -f38cf8324f20c f3764d9927ba98 11429e076240f30 b1029a1ae76780 4ebbf0ba625084
-f47526fd99139 -a2b9ada4114cc0 -1207994122001d0 -f60deda0b568b8 994e715adc1e8 f83904833b2ea8 116492df155d9c0 b86470729c9cc8
-676f109ad5b24 -4b32907f51ac04 -ae6c3170d07a58 -1182d34baa0f4f0 -fa53d5678fbb38 1e8b9f84b0115 e5d16fc2568910 122a51f7033d800
-25f5ddf9d654c -1df763816170bd -4ca5000261a1cc -acaca744f24980 -11a645c64f59f50 -e5402525e91ad0 -2171c253b1ef6 ebf9ff61a3bb80
-8cf3d18ad880 -900ee94c7db69 -19da2bc6670f80 -4c914302dc8a2c -ba0889b9a52b48 -1212906c2e3c080 -eb60321ea89908 1ad3847aec968
-2dfe971b2e295 -d88837e6c5475 4a138e88063358 7467cd5584cce4 4c6b1da0a2bd9c 1ea11c762cf56c ac04f931948e6 3944a1ab0327a
-9936c991c4b8c -31e115c6641fce 6a2e49e6d0fb54 d8d1c1269a8e00 9f17d9afdfa828 48c08ec51c0104 1db4fc4658c04c 9c2c9b5bdc210
-1ade4e5a38b08a -ae562df0f25110 -2597b7a8d33bc8 e5f0dcf62ad360 1141b9436f45910 a71cbdac465d28 4d5b3e22104db0 1bc8f08d07c964
-199cf3c8393cf7 -de462e60e6c700 -fd0aa0bbe5f988 -ef968c351be16 f39bd37128f888 11426376108abe0 b0f83eebfdd3e0 4eb425b60e30ac
-fde6176419d60 -a34dcc6e4c4d50 -120597edc6e3180 -f5e057ac262200 9b068ea6b7e58 f834f8fc102d28 11640a542932c40 b8625a699369d0
-716c693d6cd72 -4bf5bab5c1ba0c -ae81cb94079300 -1180eb8774b4c50 -fa3e9cd6bab648 1ec15999f8c75 e5caa4613b1988 122a2e741c08c80
-2741b76641600 -1e0aa794dcc7d7 -4ca3db3f657608 -acab90e36b28c0 -11a6728134aa8f0 -e546498d4a9918 -21c96b4e5fb18 ebf728b2bf1878
-b16d685a3a58 -91e780e361dd2 -19d0d30fd665c4 -4c8927a018a7e0 -ba05f7520dc8b0 -1212cb3503ce0e0 -eb64ae5decfd48 1a9fb218b473b
0 18ef880e1e9fce 72f02c14fb0034 7c1cb3fb06a5b0 4f56c98591f128 20162935fffe68 b3883aab71826 32b3a7ccb93d2
0 ae52e3107340c0 e88539ce1bb578 a5012d85aeeb70 4a2f31c2d36994 1e0b55fb4081e3 9ca84dc3c0fe2
0 ec11998eeb2638 115ca555334c630 a885ec10cd7678 4bc9a533cb3cac 1baacac0d3c219
0 ee67168bbcbe68 117a1910619af70 af3bff184879f0 4ebfcdb5dcd30c
0 fa23cec0951998 11819710a41e0f0 ba612cc250a748
0 e95aff8dce6950 12500cd96b42280
0 ec0591863d7c18
0
-2dd5496d7eb2 18c34a364eb88d 726590de48db1c 7be80cb76aeb8c 4f7211e84a543c 201bd694f2c096 b436930f1ee5a 32ae574e8b5ec
-19167738cfb876 172168a160841 ade007d6685dc0 e83501f33f5898 a4d38f559800f0 4a17815b43c458 1e09fed7d4271c 9c454c92fdad4
-736c7db17cecf0 -aeb16a41f92820 -8cee315a3118 ebad9d5f950b08 1159636adc1a330 a8715d9fb42bc8 4bcdf2880a3914 1ba936c83f57e1
-7c8413a92b8e70 -e8a0081acab580 -ec4c9e92de8680 -2dba3cbef996 ee5356dc53eae8 117a482ef87f8a0 af452ad2d434b0 4ec70a29b76e98
-4f9a71c0740e3c -a505fa95748c40 -115e3cc6e575090 -ee7be1c4e94de8 -570ea5f5ca7 fa2ee89220ff08 11822479b21a320 ba69f1cefe2c18
-2045becb056cfa -4a3e69f3c8588c -a89a6051376528 -117acbe0fdd2c00 -fa2738747d65f0 88013e49be7 e960706555b320 12507279a1233c0
-b4640856f8d9a -1e21f0750e8eb9 -4bdb9d14b26c8c -af438e556249a8 -1181d7c11486f50 -e95b3fb2650c50 2353df007ad ec08cb45931d68
-3337e23a30ebe -9f9c9e6a8171a -1bc9012e14ed0b -4ec805fa396508 -ba651726160a68 -1250162a2f04e00 -ec049421eccb10 1a54341195c
-104889996eee4 175272d268b3a3 722156f9f15bd4 805b1bbce370f0 4f9c29b9258984 204d6d463559f2 b64275f332a0c 3391472588f81
-19b678d3b04024 -21b588570c8b0 aaaa4d53c4f800 ef3a9b19c8bf10 a4d912e7384260 4a798bc9c09338 1e4a7ff52ae80b 9eae42f30a22e
-727376e4f8298c -b04d151f6b3500 -ce3e531016b90 e7b0f9e58caf60 11684585dbae6f0 a8778b7f223728 4c4d2fd44311cc 1bf40ce7519e29
-7a0ad35ad5aa60 -e75f06473e0750 -f0cade6c3533f8 -f29aaad5ff034 f0574ddd50f090 116327178f55d40 af65d5214b43e8 4ef7fbcef098e4
-4ea0d9c4eb1dd8 -a4200ec923f8e8 -1116cfd15590c00 -f8b7e707e69080 54ac5ff7653f f8c1204e7b2af8 1175c4d554b0fc0 b9fbe70234a578
-20b5cedf01dae6 -4b1e59d8c414d8 -a277ac671852e8 -11451241ab01440 -fb38943ed33848 54ccf3bd1bdb e865cf5a2ad9d8 1243538090dd600
-bc72bc740f5c3 -1f1c2951bff621 -4a5cca49255384 -a97e488388c898 -117ff743da87ba0 -e82bc1f2d49d10 -2a01cd2b396a ebfa7f3ff41750
-3593d1d87cce4 -a520f3f9184ce -1c7c0287c663a1 -4cc881bd7da02c -b9d19236956650 -1241f40d0af2e10 -eb52714a9ba158 c637d4f6d693
-f1179a1ed52a 17230f294e7fad 721599f9d3cdf0 806eef467c9788 4f65d917bcafbc 204df465de2640 b687a27982eda 33c4a64aa2b2b
-1b29d2f1142f57 -cf77fecb6b42 aaa53915a00518 ef2ffef77ea200 a4cfecfd29ab28 4a78c397d450f8 1e53e776645026 9f68b1f5822c9
-73537ab73765f8 -b09574bc59f6d0 -ceba8cdd4b5af e7a4073ab65c88 11673bf08ddba20 a86ecbd06b0ef8 4c5265cc24a590 1bfa9f61713ba4
-7a98c35a2dbe48 -e7b62df46cbdf0 -f0ce545b41e100 -f2e6882a538bc f04c148f825ba8 11625047bf2c8d0 af63543acda558 4ef5fff4d9a734
-4f019d09b893c0 -a457fb8677daa0 -1115a4b13962ff0 -f8a7087771ed80 53d33ab95f35 f8b5595993bef0 117567a457124a0 b9f75f176df9f8
-20d0bcd3db6858 -4b134ec90e8ce4 -a22c9b44202868 -11415027814ea70 -fb1fd42b5ef6e8 5433d79eca54 e85ce1f007baa8 1242dd0a868b9b0
-bbaeca5b187b4 -1f17389a8552cd -4a62ee23912810 -a98690cb5229b8 -1180a1028e33ca0 -e83722fd27cd68 -3360e26f344f ebf28403db5be8
-32f56d8412731 -a39ee49418ecd -1c816c40e21d54 -4cd0ec6836eacc -b9db92ba18ee00 -124296a435eaf20 -eb5ae919460e70 befee074a662
24fe74024f994d9 1f2bd01eb49d389 155acdb0730f140 d9dc6ee6903328 6bc88f1d78c18c 276bbe37275b98 d8693a37a2383 3704a22567206
12027ac5285c892 fed8b89d865f0f 1185dbd4afd0300 11681547def5390 a7f18d330e8388 4cfffe3176aa30 1f5b3046337424 952ce04994a04
-76909c98834bf4 -b7f2c1eaa4c880 -1f11c3123a0d10 dcf6aa01dca630 1026542e0b7a080 a81ca1fb3bd3e8 4e17fc9c59a628 1ac3dd6f4f3e17
-654c3ef10f9448 -e602ddf5991a90 -f2fe40db19fa08 -922907be2bef0 e99c9c3bacbd08 11519a49f409190 b24f2b4e2d1280 4dcaf50e4f2a48
-4bf8b194cc624c -a7dc124b770388 -10d82c4ac88bcb0 -ea38b92aad1650 93f4a04dedc10 f93b2baf112da0 1196bd33d8f8930 b9514012ab7d60
-1b970a298dd908 -49d4714406a754 -a78b370cd0fb00 -11b58ac9375fd60 -f94b2b2dbdebc0 1a3bccb43f09b e8ad3df2469fc8 124efaa5b687be0
-98ad0c6fbdf8a -1f9531fed9b1bc -50098ab643ed94 -b288bc90dea040 -11ade3082688a00 -e6b0d89a13c2a8 -1e77dde9d9e03 ec86f8354b3440
-2c9412e01bed4 -a031fedc7a883 -1b6d8a800a6257 -4be3de276514d0 -bb384d9b5b0858 -1234516b0fa39c0 -ece07b612b7ac0 cc80b33f139b
229b4b46ca1e2a2 1d6cd34127caa03 14c5ade9ba41190 d7c148cb9a64e0 6b49c396336b00 27d2089fabbede d892b7703881a 3884816409678
10cfc35930ab72d eec9f8690bc47c 1155aa32158dd30 1199a57710f2c30 a6b5ae0dcd42e0 4e1130ca484ee0 1f406b1c034786 96e9ffbfb98f8
-7d977f20f46ba0 -c06fc7a2018470 -1edc96c7d57e5b e04d4a53bad510 102e2479596f610 a8cc68a61313e0 4e1b891951955c 1afb9409630597
-6b16baca9cb12c -ef9d174ac7bba0 -face6659535e78 -ed978a0e366a8 ebe66f25ba7f10 1142ad414479030 b25cb3643d4260 4dece23d365fd4
-4e828267b29528 -abb0b1df4ce728 -1130d2d68fc21e0 -ed14a36451eaa0 8a8910c5c9457 f840eeeba60df0 118c257371427e0 b8dee509fd70e8
-1d876f7b4feaba -4aef14f97b5624 -a7a9e620e2c3a8 -1161cad0ecad3b0 -fbc3a8b72a8de8 235f151749c15 e7a1de2fd75e18 1241f422e4f6fa0
-abc61112bd74f -1fad0a527ac508 -4ea5d7e5fb7124 -aed66feb99bb60 -11b0efbc7a2d5c0 -e57120c4d16440 -22d595d4a8b6e ec7b18b0c18580
-311f27de2e6fc -97e64a2bba8b4 -1a584bb7e1d70a -4c0014df3d0c6c -ba669b86d74768 -12274c3b569dd10 -ec36e98104a7c8 190ca0d5bb60c
2292af365d9d118 1d730bb7f149df7 14c009ff2cdb160 d7ad9845d1a468 6b36b11917e95c 27e97590554f08 d8e1b05afe0c7 392e1e7182623
10cc07cf6657a62 eed80fc5e379d2 1157341a40ae780 1199c7cca092cb0 a69e14364043a0 4de9658c969c50 1f35cbb0140d69 977ec27e34b3a
-7bd2bed22e49d0 -c1806a73cf5138 -1f74fc05e6d4d9 e04e7a23919e58 102bfb171896cb0 a893434d3a2f18 4e0940757b49d4 1b03369c0e6d8d
-6bbed861cd205c -f02eb212a66430 -fabef15e771c60 -ed513d5006a9c ebd5650a29daa0 114092d72e436d0 b24e15a306fbb8 4deb25d6ed00a4
-4ec6d5cdd41cd4 -abe533a5e2c9f0 -112f42d724d7ee0 -ed0837aaf53ee0 8a7bef169309c f8335011869840 118b824c6e2f350 b8da3cbe7bc668
-1d8a5800306d55 -4ae2fe683c9ad0 -a789330d94dfd0 -1160c90425fc550 -fbbc53b6088b90 2331bf8eb80a0 e79b144a7cf7f0 1241a7ef2bf4190
-aaf10e375af8a -1fa602cbc0508e -4eab4d1258c9a4 -aedc31d2270c40 -11b161800c54010 -e576dd13e4ded8 -231914f6e517f ec7776160ec918
-3024ddbe9fb33 -97b5d3e370168 -1a636b0f7419f3 -4c067a4b257c54 -ba6de424d85508 -12279791c7b9da0 -ec3a20bc345a08 18df7c1b85bb0
184d7a3eb04bf3a 1c0dc906f184247 14dfafc00ff1430 d784c6c8f21f78 6ad3d2237529b0 26e0d545190f42 d9f8cc053b5fa 37f72e7da50c3
b3801b03ddd6f8 e34702fa3232ca 11f475deaa48d60 111f91f13807990 ad17847dc31be0 4bfdcff95309b4 1f2884f5041786 94f76666dbe5a
-909f277b9606a8 -c4145b9f8473a0 -18e371617ec042 dc6db1312645f8 10cdaea69b042b0 a5ff93f6034520 4d518df62174f0 1b880a666682f9
-8ef476bf895b48 -eefa2b67f92d68 -f3f41adf74b6f8 -33b32cece5bc0 e9ed77a7270570 113ea1e5fc4e0b0 b1057380aed7d8 4f900e2fdffda4
-613360526dabb8 -ab04c53bd11bd8 -10be8aa50337b10 -e4809b2c8a8970 160939814f83c fb2b598d209400 11a4d8d1a317360 bac2c2e8f7dc68
-2649d37351560e -4c7b95de9bdbc8 -a6b1a8d8cbe920 -1198781aa482c60 -fc63865a245958 2fa5d629bd7d8 ea6c3f75c916e8 124ac5c397f6130
-db11c0ccf2c95 -1f769ab96873c8 -4f290056b8c494 -b298291f43f670 -118bdc19ccd9e90 -e9eb18d5b61cb8 -13318e5a16853 eb7eed923733a8
-397b47a032233 -96f0d23edf6b2 -1b3fa536100670 -4dfc0835660670 -b939d4d8a2a358 -125831087f268c0 -ec90286ef2c478 -32a32516f2f4
1845119a82c60c1 1c110adeedf179c 14d6ba775c3ed80 d76faacbe5b300 6b0738960adb2c 26eb270dfee442 da01c223605d4 378e798cd1efe
b43594bcf4eb29 e29e34dc2ef98a 11ee317cf2c5630 111b7096b718fe0 aceedd8723f1c0 4be6c1da228948 1f2a4ef22a4d59 94d23115dc22c
-90f4bffc784220 -c463a10ee65648 -195c5a24c3dae1 dc212fc4542d28 10cb29d1e425e60 a5ebe06f177820 4d593dd979b724 1b8811f8fda18d
-8ed13b6465f2e0 -eef1e64e1ced50 -f40ecadeadc930 -354af39c0d7bf e9e53eac05fcb0 113eb1c677a3b90 b10da23cc9e378 4f9091a3b80c9c
-6107166bc241cc -aaf5cd1b699d40 -10bebd53e37f360 -e485fb27933800 165cb4448b8af fb34c2165598e8 11a54118ce53cc0 bac2d43bf3e228
-26927904733a88 -4cb89779b3f0b8 -a6e7e3d0f0c630 -11995d11e401a30 -fc6088d5d73b70 30573ef41b1cc ea72491861adc8 124ae4e58f3b760
-db7854b5990e9 -1f9220ad753433 -4f38dd9d731aac -b297b7d5c36c88 -118b7c8217c3e60 -e9e392e4f9c168 -12cebf61d1289 eb82947846efa0
-38bb885e22ac8 -98c093de2412c -1b45476d22dbbc -4df113a919ddd8 -b92c7745bc1058 -12576cfdb6fdd70 -ec87b951e69e78 -2d29a84c2f5f
183dc31879ac7fe 1bc506fdf452a60 150e71b007c28a0 d77d286c798ca8 6af2f5321e18cc 271e5c68fb83c0 d98c3358ea2ed 39edd037f9504
b49e701c17fc1a dde553f4167a26 11c56fbf0fc6c60 116ed8a3fe98fa0 ac0e5f3a6b42e0 4cac56af6e93c4 1f3f00298c8fec 969fb8940a298
-90a3cd362393f0 -c4c2f371ce13c8 -249242a18dcc16 d90a42480a8618 10d0c9ac491ed50 a65cd73ae8cdc8 4d8efb1613ea84 1bb843f0baffe2
-8be2696ecbbaa8 -ed8987552f7bc8 -f8c98aa00c03d8 -1371b2523a800b ec7d78314fa2c8 1124f345812d2e0 b12e2cbac260c0 4fa3b970f751f4
-6002e8694d748c -a96d1f02887df8 -10832f32bb72910 -ed4794e2e7c168 1f2400e367aba f9578782d3f388 119b09564e87090 ba447b8b914648
-26f1ea578bddc2 -4d3c06bcc27964 -a1570899a379a8 -114ef84575787b0 -fdc4722e4ba188 32382fb7830b0 e974a851e25d40 123d90038544120
-e2671cd49de9e -206e908d182818 -4da28d92118f00 -ad0d4242702250 -118d67172700ca0 -e89d6166ffd328 -16c5d2c5adac5 eb72684a1b0220
-3a42a4e26e0a0 -9e2561d8cabd9 -1c058fe358f53e -4c234423013394 -b8c1f3ed9cf978 -1247f3fb69c0f50 -ebe64afba34768 922f6698409d
183b6653cc7c428 1bc8da15ea36e98 150c09b4f12b750 d7544ee8233870 6b0512e20c6a34 273b5fa4c44a88 d7ca34539827e 3a561051161a4
b4e88c3b0115d9 ddefeacc324b9a 11c4baeb34e1c40 116cd0ac987cc70 abf5f6b08017f0 4caf3db4364fc0 1f502d15cdd722 96e7fcb2ae0b2
-90bed97ddedb80 -c4f127c90c1460 -248e2bda836816 d8e6755e542a60 10cecacb43467a0 a65eca2bb2a438 4d9ab21e4d51c0 1bba42f979bcba
-8c16f58cbc82c0 -ed97e00be53f20 -f8b2ba4d11cea0 -137aea3349596c ec6e28c8d4acc8 11250628c4de0a0 b12d32cf2ea6c8 4fa04867730d64
-601da1eb3338d8 -a96843d744b288 -10819dd6f2fecb0 -ed448c894bfff0 1ef7fc7161f54 f95c3de0110250 119acee5826e000 ba402757ec3a08
-270497bb3c73f6 -4d79ae170d3e6c -a186886865a960 -114f30e189fc7e0 -fdc0fb3e418648 32cf5c853eb39 e9712deb3421d8 123d53679dc9950
-e1c8ae6e209cb -2071667fcda766 -4da6e306858e30 -ad0be506efe898 -118d68612af9af0 -e89e381b4b11b0 -16df3fd2a81e7 eb70453f0c8760
-394cc9bbd26d5 -9dacda4057b44 -1bfcddf159b635 -4c140ce96ed980 -b8b596a7de5fe8 -124774e5dcd23a0 -ebe34d714d39c0 92dc10eb1b1e
-546bae1ef36adea -1e3bcdee2ee4584 296206373935dc 830afdbeda7ac0 53c3c9c7eb4620 27150b29ebf82e d60975d847c0a 3f195b15c7ab8
-591c559f432adf6 -201da592eda03a7 6b13e8c4fb6714 e84de5fa12aa68 9bbe0ec9b015a8 4eabaaef222b40 1faa6790831da1 9d629f391ef35
-2dc2bc3ff6f3580 -16909b47473e550 1e9f7c51091dbf fd9ed1c7050e38 10681159048e710 a7c9ac05a3c468 4f6f2132fdb748 1b8d5bd20c9031
-1464aa4dc5a2730 -1209f0571ff97d0 -c9b2b9d97206c8 99ce49d24d1ea e56f880686ff30 114c5ccebebf280 b48cd4f330bd30 4e397f02c139a8
-6b2615192c2dac -ae0c0b67261848 -10732fc7d838e40 -ee17567047dc40 2a4b44c04f09a f8aa8ff936e1c0 11a846df85760a0 b8694bd1eaedf0
-1afdabb99d5854 -49afc555f5d3a4 -a9c8155c6b1e18 -11c5ae7634e9540 -fadfd0cfebe068 -3afa14b99c570 e7e3c37bb925b0 1246372d6e24000
-7e4de8156f038 -1eb525d71c176e -4eb112d5b4f060 -ae70be22b60108 -1198c6079633750 -e7baa4c41cee80 -958fc1572071 ecfe254f2641e8
-1a6806ff7d368 -a219c0d51a8a7 -1afaf4f5076ee8 -4ae7568327a708 -bc5ec38edd3f78 -12175e652fd2bb0 -ea77be85473958 1803aa669cf58
-4959cd5d0d0b0e7 -15f971b8e58885d 6c9b8b41104804 91633192cacf88 5556d70e7d20c4 26825e8f60f3d8 dbdde9367a75a 3d3a07e825b46
-4de5ba97b64976c -17952cdee4153e2 b3a011fed8c500 f96c316a39bfc8 9d77d37751ae48 4d625cd6e99ec8 1fc14c9fff8bc3 9d5f28c579477
-290bbcba552f1a0 -1369580b1696b40 313ba33c1f9c5e 1012b7d33076590 106d776f72a8780 a6ba2f4c03faf0 4fc45c054b4aec 1ba7273ba6231f
-12feeec2bbd32d0 -1160cdfff738720 -cdd8db75d80370 b0fefc9b858e2 e58dfd8e4cd518 113a3aab57e7880 b4996a6da2e1c0 4e498dd576eeb4
-6a9d152315c3f8 -aeee28a10fab90 -10c9c8db72568c0 -f19e56f3a78cf0 129a1bbf68d96 f8168c13b933f8 119ac265cadb8d0 b7e5febb0ba080
-1d60941ffe3ca2 -4a5bb2dbe23e14 -a7f92fd54b3ba8 -1198cd55c5bb880 -fc30aa114859b0 -2ed8936676721 e6cc9f39edf9b8 12386484ebab250
-9010db2857744 -1ecc8d9fbb7455 -4c4becaf1ab0ac -ab19cbdd8ecc58 -118c9e75c458020 -e6cf713ec63f00 -d7a744e235d3 ece814f84673a0
-22de0fa3dc70d -a36c0e32d4a4c -19fffe1ebbb21d -4aa0efbb8863ec -bb9b4bdad32a70 -120fa5e1c1dbce0 -e9d73814216d78 2399c482d7b1f
-4959401abe345a5 -15f36252dc62fa5 6ca370060490c0 9178a65a6f8e98 5571a8d2948694 26a1e0fe6a225c da30a67cb2036 3dee564658172
-4de7b7fcd289a15 -178870bd70d2ea0 b3b2f4e2604728 f9359ab7520da0 9d72de3f724dd0 4d93ac2ebef350 1fd65784b93146 9e080041a5947
-28fab16728c4740 -13540bcd3b28ae0 31447acb0b3570 100bdaea95d0870 106b260c4688b70 a6ed8c2b9f1fb8 4fdc1e73726888 1bb05a6cb395f5
-12f4ad154c8d030 -115446c35e3d590 -cdff4871c87598 aaee924caaed4 e563ed3c3c21c0 113c0bf31887c90 b4a4c6b2ca6638 4e477693bbd8a0
-6a42d282a38d04 -ae8f3af59727f0 -10cc5343e662570 -f1d1bb79971788 122749d281cdd f841a772c7f898 119b3dc74d9d0d0 b7e1c58ff2c748
-1d179a3e427402 -49fae479937918 -a7f17afbb76838 -1199d29200482e0 -fc212cafaaa108 -2bfd7f88758fc e6d23145fa12a8 123824392ebdb90
-8e52dd84bef9b -1ed5a7d7b295e7 -4c55a69977781c -ab0b8b303443c8 -118bd006420b0b0 -e6c71095eb9d40 -d6d2cbd8d1bc ece30a8aff6090
-1eb9cab573459 -a27bc3ad6a933 -1a1249ec641152 -4a9a552314c560 -bb99ed043bcf90 -120fe0fafa6f990 -e9df689df0d308 22f92322e28b8
-185718d51c0df7e -b34e44558b95b2 90ecff26c58098 8f2b96a81c2f08 617734d16f6190 2642106e82fa2e dafc0d45214bf 39c8638de7c8e
-1c0d6656a18c091 -e3351da55f5038 c428179eb39680 eefab0a27edce8 aaffc58142b4e8 4c7353c8e75d58 1f6fc00779e3a6 96bb85c650b96
-14d81ced2dcfc30 -11f1473b847cf80 18f4d893554d47 f3f6a304d86680 10be6e8a2b3fb90 a6a5df4e0f8d50 4f27f3e3d766c0 1b41af1ae571f5
-d71cfa766132b8 -111e300a7bdbf70 -dc612b77e887e8 33c5be3719ace e48009b6e50b78 1197cf91f2a9f10 b29e70e58096e0 4e027b4b9e44a4
-6aad865603b520 -ad00251be166c0 -10cc5f158f89570 -e9e2a43e111c08 -15b5c0733f338 fc5b54c7e8abc8 118c294155456f0 b93dfd708a11e0
-26ca43f6420930 -4bc88029a4ceec -a5c91c9c5448f8 -113cb0a2df4db60 -fb19a6d42569a0 -2f89287367920 e9ecc744217b38 12583a8d4f95fb0
-da33ed92b9ec8 -1f43b134cc2a34 -4d59e1e264843c -b1022782c3b2d8 -11a4c38af7b24c0 -ea6badc9f47370 13263792c6e48 ec8e4d02cae478
-35eaf4e9b2ff6 -977a1e1b17009 -1b8f31b0404e53 -4f8692f088c728 -babd698202ece0 -124aa6d47196ad0 -eb8014b53ae800 3004b00c4618
-182424be8111da0 -a7afe29d3f17b2 98277b744f6048 a028b8980ba308 60df576e97ac88 267769689b7478 db5fea14d5a1c 3bbdea63ca687
-1bec6fcbe2b3b2d -d75470d5083698 c8ef809906bfb0 1036d4073614d60 a9f68c046c0d58 4cdf6e0df75ce4 1f9e337445e9ad 98680623deea2
-14b8b503959a6b0 -11981ffa37c2e80 f8d06bd849124 fa097a9078c3c0 10b1a1237980550 a6f0c89021e438 4f732e75c407a4 1b6c61ffa22ed8
-d4f40a6dfac8e8 -10dc1f1ee945d50 -e2f854a529cf00 -664691342ad0a e4fece614e6390 118632cbfb3f120 b284f23d990ef0 4e1b9a69f7af8c
-699cdbabbbb3c4 -ab317ac04f2aa0 -10856bfea0ad650 -f25da00f041518 -1b7cb28b5af22 fb2670e6f5c6f8 117e0db93c21530 b8c38881f008e0
-277056e0866b04 -4c9a61c0204f28 -a02334a22ace08 -10ff9e8a228b680 -fc4f19238b2e30 -29184357cce8c e8f498602e1548 124a33e22df1560
-e1b8ba96c70bc -202e62e8c93f42 -4be366f6bea258 -ab21d8de04aec0 -11a2e0186e2b4d0 -e936b4ae81eca0 10a378fb0a52a ec7a229afcde60
-39b76f1269ff8 -9ec202c914d2a -1c3bdcba0bfd37 -4d956abe940074 -ba2a25b253fe50 -123ca48a0b665b0 -eacb4246374d20 f55df2270e50
-18276affe358278 -a7b22ea8f53760 983322ee47ed00 a019944a75f000 611595fac1a904 2680a665d97f5a d88f45cda73c0 3cd99b872a906
-1c060ee2081e0b0 -d685b6167d223f c8f980cf926f20 10366378efbb310 a9fd7900490050 4ced8c2fcc0208 1fa7163f3694f9 985d69a73b00a
-14b55cedf96ae70 -1191c533ca79e20 f69fbf73cdd97 f9e704200213c8 10b186f1356d680 a70455d10766c0 4f7b3dbce914bc 1b637afd4e8df7
-d4ce0d8d0984f0 -10d810a303d9020 -e2f68d562faa50 -68ca70b387186 e4f373210f3c60 118720398ab1710 b288e1dc273c28 4e0fb780c16154
-6985e8b58e23e4 -aaf8a6d50e57a0 -10843f2c3e0ca70 -f279f8b13e79c8 -1bdf2726765e4 fb35be63264eb0 117e23c7d57d3c0 b8bb0cd4056908
-276c3ab0ea36f6 -4c92d0f728f6a8 -a01e65e900a150 -110060d754f2c60 -fc4b7ffe9e7060 -27f6a4e8e3737 e8f45035622780 1249cca9f2f9420
-e10bde0b772ca -2039fac79f079a -4be3e759866cbc -ab1662ed1982c8 -11a285b2d66fbf0 -e934ad8aaf9668 108dee2640d80 ec758e8cca2588
-37593eb0031be -9ec7649e00bb7 -1c410ece479152 -4d8b2820f91bcc -ba2541b9b4deb8 -123c84f69aeb910 -eacc5e1c00fd10 f25a8fd7de85
-a027c97ebf6a43 41323711673453 e04d6367229d38 b841c053246418 65bb33904b19ec 29d125d9f05c30 d7356aa1200e6 3e07e28d9a606
-13a9577f7880b20 -32ec8abc188626 eb77ae3694af68 10a122419cda600 a70724f7e34b58 4f962fa5d2e3b0 1ee177b7875c39 98de0b6d8d07e
-156119d45b31950 -10a7bc293fbd860 391c20292d96 eb5f285e2851b0 1050b53582254f0 a67643434be568 4e83d573031918 1bbf07e00364b4
-c5f2fd8a6b7020 -10665a4367fb150 -e5676ffffb0fe0 -2240b7cc202a9 ec68e97c263f68 1132726329ee4e0 b2e8cba76300e8 4e624c3845f090
-6161439dbf39dc -ad7cf62353eaa8 -10bb089184fe7a0 -ecc274da464280 7df59a03c7719 f8743e7b0d4fa8 1197987514e5f80 b860713592f6d0
-21400733bdfc20 -4babc11cb2a664 -a5f7a6fc8cfc68 -119cadd6ecdf960 -fa81966f6ff338 -778268d3db02 e852a5bf817db0 124821ae944c190
-ae687cd5ed7fc -1ef411f8b26176 -4dee1ff00b1d88 -b10e8a56a7b118 -11a55d726915bf0 -e6c8ef7e331510 -16bc3e464fd71 ecab0c089a20a0
-343350e6d5e38 -9e92f508ab890 -1b7bac49c2545e -4cb1f2fe9ef070 -bb6f5ee47588d8 -122de254d54f930 -ec67bc6c4c1540 f921112ccc1d
-83d0c66b6d0acd 5baa9d82ee125f ed51be7ed40de0 bcbda60a64bde0 65063d215570d8 29d1f62ab6f51c dc1aeea63ac68 3ded27a5546de
-117d005318287c0 -13dd8090e38f89 fdf03682462b60 11078c211359e10 a5f777c3b97b40 4f8783e70100c8 1f0435b06bb5cc 9cd4215600fe4
-142e4555547e210 -fff2a02a40af30 5002293419de8 ef169e3314b220 105554250e33ef0 a61ce75fc1f600 4eada40532ed68 1bfe2c998c71da
-c218d7ae344900 -107142f0bf1e550 -ea7565a18098a0 -8ff6a0cfa0d48 eef3597f2664b0 111ab8283acbe50 b310ef28d381a0 4e74b455b198e8
-61a21cc90814d4 -af8be79f1a3800 -110cc5723fa88e0 -f006bafb390658 7756e7e516902 f75cd5b31140c8 118d8c5db724050 b7e8ac9da28450
-22d46e9e59cf56 -4caabfd5ef6a4c -a6200283fed7b0 -114798525492750 -fce2370e3f9f68 3160ca7ce21a e747426a9f78f0 123af39812a2200
-befd654536c7e -1efd309f21f516 -4c766aec136498 -ad73a82a67e188 -11a7c6030b19590 -e596303327da18 -1b1cc810f89fd ec9d3fd29c8598
-36d4c0354c689 -97e7d1a9de140 -1a7e96228de36a -4cf1c564942a08 -baa516c2d0b898 -1221d781a37a4e0 -ebc3857c156b08 1bac1f7b20c27
-83b909ab0671c9 5b802b86169acc ed548136c1c6d8 bcd5ba31684a10 65213669afb160 29d4a64d904320 da01ba27350bc 3ee28f86d89e1
-117e879ecf4e596 -13c926fbe84c7e fd6b43810e5120 1108bacfc7785f0 a61fb4681f3170 4fa2482139e490 1f03ad3659e681 9d17404ada3ea
-144043041769f20 -ff1fe4213dd2c8 4f4efede82354 ef3b0766710fb0 105849a0d15f420 a62ab8e0b43138 4ea4a4c645d504 1bf2dcd14f83ea
-c1d7bbc4c69870 -106e27e45ba5f70 -ea768046d6f708 -8df038ccc2216 ef0c19be5e3c38 111a49d494156c0 b30b23163d8138 4e69b841f60030
-618fca7ae4e124 -af9086e8f62be0 -110b2b08fcdf4b0 -efd186b2c5f8c0 796a6247f3f94 f75b4d17918e08 118d92faab808f0 b7e9b745d40d48
-22bb5fea02e652 -4cb7cc96ee1fb0 -a62c38d3852c58 -1146d9ed378ba40 -fce790d5edfd38 1e7bd91901e5 e749262c6bc0d8 123b22a23a67b40
-bd1b82df933a6 -1f031e69a85366 -4c837f058744d4 -ad72cb7bf8e720 -11a7db27603ad90 -e59579d1d6d808 -1b0dde9a80d62 ec9ea8abe34830
-35688cc68e0f7 -985fa84e09e00 -1a803368153bdd -4ce82d94375e60 -baa078996adae8 -1221a4234780920 -ebc1f7796e7420 1bbde06656d1e
0 6f9deddbc8ba20 f03a941d8e0860 b694f9ea644458 6962c88acf6120 2898c52b9924b4 dcfd74bb8c6ae 3bb94d0b2cfbf
0 fc0bd714b6a190 105f221bc2d0660 adfa43d9ce1630 4d7e8e27017b48 1f39b26d16820c 9957797aa16e4
0 e92768dfdca920 10c38b1175b7860 a59418cff89d18 4df64005105684 1b8ac6f904e62e
0 e8ad9ad57e06b0 11605be56b6e6b0 b1af3bc2999a68 4edec9cbe60710
0 fc850396c986e8 1193bbab601de90 b930fc2cbc6d20
0 ea0e94a2f9f2c0 124a807b5aa1e70
0 ebf42a0b586b78
0
-5217e6c43ac3 6fd12768da0b5a f0580ad158d210 b6a1f908226568 699669d7efa874 28952456f8e0ce dad18de369d24 3cd505859bd29
-6f8575301394e2 -15a2b720b7e3 fc02429183de68 105f71411fc1130 adfc4714a932f8 4d7b8c15337d84 1f3280d324d0b2 98f34d20d20c6
-f00bfcb1932fe0 -fc0f7c12563e58 -1062d458baa1 e92c366b3bc918 10c3ff37a63fa00 a59d0d5cea94d0 4dedb6c5715024 1b86a29f3002ed
-b680791fffd678 -105eaa91d930360 -e9241632503850 76041159ae4 e8b68dd74b68b8 1161778ba6481e0 b1adbf4d3c1860 4ee02e67a3f640
-692272a70f7d48 -add5dd1b857fb0 -10c12c521e4a040 -e8a15c82f05a78 7df876d5e7b fc93300409be38 1193c0d48578130 b93272fa7632f8
-28be6117d2a7e4 -4d7d8282dea15c -a5a0cb3f49ed20 -116251e8d1cce60 -fc9a526d3e58c8 -33f27f9ab1f ea0f5f2dc21c60 124a83db1e74350
-ddfad0cd82155 -1f3afa6238c67b -4df34fc75ed028 -b1b279587e2790 -1193f44a445b500 -ea0f3962a86bd8 41e349fb25 ebf40c4d80b198
-3bc6d3607874a -9921e08cdce21 -1b75b4e151bc83 -4edccd38ab7824 -b934699bb7d078 -124a8df9d9f0870 -ebf437947c3e90 2a49938ec2
-1e204e0eab60b 71996cc29d875d f2c5aabd541290 c0362164b21028 68eae95cff582c 28e08abbd7ebf0 db84de7eb4de4 3e4a287d6aa28
-720bc257135adc 1bdd82dba55e2 fa2de38a461fb8 113995ac872f960 ac885e6d099490 4e1d4010bdeb70 1f5faf049543b9 9919c3eb3596e
-efe336d28b5558 -fa56569af267b8 -b2fb19f826666 eb58d8608609b0 10bb5f958dbcf20 a639afe5c7c778 4e2e6e1b9f7c74 1bb042d4af3448
-b403cdeecb4e40 -1031626dc261000 -ee9a615e05a9e8 -dac01b1ad0166 ead427fea6b300 114a52430ede350 b1cf6269ce0e70 4efde3ec536558
-683d08d5870e44 -ac3ae0ae3bfb78 -1081302efdfd2c0 -f14366540f5568 83695070446f fac38bee1a2438 1189848c34432e0 b8b33f90fae0d0
-292604ac502a0e -4e1f093d2032c4 -a046bc6ba0fd40 -11169e68aaa36f0 -fdfdabaaac2e48 393779efe532 e91243e6a9b9d0 123c610c08129a0
-e5fcc56956502 -202dd9094a979c -4c625533715da8 -ac02ace8ad5c38 -119606c22069b30 -e8c7ca9f2b29d8 -420fd7537186 ebdaf5b1116c80
-3e739331b422b -a025fd611a63a -1c162ba422bc68 -4cfe037795f600 -b8ba6ba3a61908 -123b548328e8820 -eb538c805e0060 bcd17ba6dfac
-1dc190353f42c 717a9b284f33c0 f2e037223eaa88 c030bd0d539c78 68fb74a9416d54 28dbf936c401c6 db93bba341e28 3e1fe04c704c9
-71a22ce4a336c2 1713f4dbee447 fa02e449679100 113a20eee36ae80 ac9026f1932bd8 4e139258faf694 1f5f0315239ca0 99a2828af8095
-f0141d03f74db0 -fa1744026411d8 -b19fe70d6ba06 eb594edf488570 10bbd42b3b5de90 a631b19d824df8 4e2bacefe65864 1bae54d6798544
-b40ff2dd924648 -1030817fa116a80 -ee9638fe8b95b8 -db3f33a689b0d ead7c5380c9740 114ad9924cb26a0 b1d07111688868 4ef4ba6b91f020
-6853ef0cfaa314 -ac496cbf4c6ad8 -1080b0101d5cf60 -f147f779c9b5c0 8676b0f69b3b fad3b23cb16a60 1189f81ea9539b0 b8b1e0cd499308
-292557fad64060 -4e08ab175ff6e0 -a034b2719cb810 -1117fbcbac4dd30 -fe0a37404968a8 3ee33185c17c e919c8df9aead0 123c83c41d58730
-e5e2fffce5b4c -202bd97fbf356c -4c5abeb7dc87ac -ac054abab37c70 -11961e709a34160 -e8c3854a55b830 -3ceda9f687d5 ebdd09792f84e0
-3e411b2d0d4fa -a0c3876e64c86 -1c12745008a960 -4cfeb9b23460b0 -b8bb7ed3f89b60 -123b066b2ca3390 -eb4e59f88b96f0 bff372652e0c
-1c6c4b6bc7135 55d07e4514e69 149bc91e6984c0 153fbaf7475e1b d627af01c83b6 6a083ecedf082 26faaa79a5f88 5f18227883c6
-1c6c455587840 4cafd3e891b93 8314eb42d3b140 c5ef355f4967f0 94f4e6677c2148 4baaf349c39ec8 1f3da61f818ef6 9a78905a23ea8
-1449562d1 -6f3936461564a4 ca3f58d3cbb1d e6995abf2d5ca8 1157a3eb43bf640 ad81b0ed6acf28 4e1c37d332bf28 1af0e6b7c95f0b
-aa6c30a4 -b14271186731d0 -d152d583195cf8 62baaf135ebe6 f69c9521c2d840 11467228fc43400 acb4139a5a78c8 4ba4a83f406410
-a1e630e1 -89c562a15332f8 -10b4c05b24b3aa0 -f32fbb7bf8c1f8 1af89118ba4f9 f7b5e2b57ce5b0 11a40bb4d350630 b97af5d786c560
-a25e9280 -47253769426c2c -acc8af287c5b38 -116fdc7d8f7f840 -f565081ab92f58 -113c84f6515e7 e4afde1881a408 122208228585180
-797b1ddb -1e5b623e3d6bc0 -5086f55af1e7cc -b08dbf19e4bfb8 -119da4190c24e60 -e49c0894a82da0 48d425ea7244 ec683bc0abb258
-616fab5f -a33bdd99c89fc -1c5a351e1cb743 -4b9029ebe611ac -ba1badedc57f78 -121cbcb6339ee20 -ed1611c3560e08 -c778f8c5c306
0 917d5372c09ea 15a73b159dc90d 153960d1f72dcd d60f8c6d1ca82 68746029efd2c 26164d9ad8219 3b8c6a62c3cf
0 85a869ed849d98 c6f6edbb7561b8 94d273be3da1e8 4b481fae6c9190 1f62686d3ab2e5 9993bc85eb364
0 e6abd988775628 115ce4981afed20 acb753b379b510 4e9dbf4ffed130 1b188767203ec5
0 f741514b1b20a8 112e1bc1960ba20 acea188a76aa40 4bbdcacca97c48
0 f710bee28962e8 1196452bcf7b0f0 b8f956ad7057d8
0 e38cebd8aa5940 1214f9b6b312e80
0 ec58697b6fc220
0
1c6c90f67b0f1 917ee81fcfc21 15a79d9e19eadb 153ab3a0f2de07 d6485fc95ea0e 68e6bb1722746 269c21fb1978c 4169d0459678
-917cfcfb036da 2539ae50b710 85a8c39fe0e178 c6f80f3fb3d660 94d56383c3a588 4b4d9f52fb627c 1f68657c897a78 99a7109ed989e
-15a754a1467bf5 -85a8665b587ac0 25a26a9eef e6abf97e6d0d10 115ce63447e6790 acb692f47170e0 4e9d48eae2d4e0 1b147b5f51398a
-1539fbeed09d55 -c6f6e52deaecc0 -e6ab4ddd8874c8 30c05b9b63 f7413db95048f8 112dfe7ef060f60 ace9e8c21d2d18 4bbc7ada129a50
-d637201899151 -94d24cf4fb1330 -115cc20c6503f00 -f74032fcb52fb0 11db4db7466 f70f182aa32aa0 1196426a6290920 b8f89ca056d318
-68f80331f48e4 -4b47a252f86b1c -acb046b9cf9460 -112dd8b2a827310 -f70b0736c8a698 23272550fff e38d02ebc7fc60 1214faec3620860
-27584fecb9a08 -1f63b76ff598ca -4e92563ea9fee0 -ace7b63aac9970 -11961cd741c7d00 -e38cb38faf92a8 d8db41035 ec5874d55e7b00
-6e964af94b41 -99c9acd32ea5e -1afbb266bd9a74 -4bb7d303d03070 -b8f306b345ab30 -1214f207a9a1dd0 -ec5876b76c6000 -582f8ecf4e
1d2012a408d67 8d2bbc1e4b86b 19753d52412cec 18bd5f8fba4ba1 f4ccc413e8722 68250b622b285 26047e263acb1 8c7bfff36453
ca90034df254f 3215fb7f393fae ac206152e1f9b8 dd5f393e3108b0 a2b75eab1dd8d0 4b38a62eb0d294 1df768d3d3f5d5 8fec027dd6283
-4a344e7b107308 -6a3e54b3981898 2562b1acde64b4 fd185509a45fa8 1206a3d1dc82830 ae664bbba7e270 4ca52e72237e40 19d9c2fb46b8fe
-7436a7486fb1ac -d8c06c37ce0450 -e5cff1fb15a738 f21d41ed4a81d f60365b7ae3648 1182a85a8a7f940 acaefd2ef8b708 4c951576a92594
-4c159e625a1eb8 -9f12430b9f5918 -1140b6a8be41c70 -f386f0442f7678 -99c02b153cb16 fa539cca0ec368 11a67da3fa6e7b0 ba0e4bdedb5620
-1f31f4376536aa -48d01a9d3e574c -a735847bcdcb48 -11433e0b52869b0 -f83cee9df13998 -1e738cbf10097 e543bb6bdd6190 1212ebc5c190870
-afd9ba14662c2 -1dcbe5e8770ba5 -4d72e1dade01a4 -b10298422e3bc8 -11647b9ab080b90 -e5cf43209cb928 219ab9cfe3e1d eb63cc6a16f240
-340e80ca76e13 -9f03af36554c4 -1be8ed048a16c0 -4ebb566302e654 -b8618f91b78a78 -122a251708aab60 -ebf7ae8310d090 -1aab99c8a4c5d
65e7248b7685b 7772b127fe7af 1905364efc9ac3 198fdba36233c3 f325e93addb5c 6525db7a2664a 26895aafce2dc 9b915ed79500
9144b2e7954ef 2eef6a7f66e5b5 a86f77c29758c8 e18c0d5507c118 a26bbef9b89090 4b7268869613a4 1e35f1881255fc 9329b951a527a
-4b10fb7c0ebabc -6a4706b0633c64 182ab2a826a1d1 fb3ff949a064e0 120d07c3b1d3560 ae6f345d4f11b8 4d14befd67b0fc 1a1b2131d1a6c9
-725221263abb50 -d91afe1fff67e8 -ee158c68183990 -536af80cf2fc f7734bb5e088b8 116cab4f23dcd80 acbd4490e52100 4cae8b1f34a6f8
-4bff81a7763820 -9f0ce94c58cdf0 -11029fd6c5c7110 -fd1e256d9837f0 -9de6fef41574e f8fb13d185d1f0 1197e2d82a3bf80 b9807e7a8819b0
-1ff0d1f6a83c74 -4a0206bf808564 -a174e8a36b4bb0 -110d8dd38cd26c0 -f950b7ea5fca78 -199e0ba0d6f04 e442f7940d7848 12047cfb9e31840
-b96504456374e -1ecef375901ce6 -4bc9a4175d7cec -ab79faced7fc78 -1161b23e08149a0 -e4b21430804238 1e6fa0de5960d eb4727d5940ee8
-3992a135158e0 -a6722d7ebe69b -1c90c33ad9899e -4cdb4c2f64a358 -b7cc97591b57b8 -121ca665a7f4040 -eb495236653d38 -ec8aac0e8a4d
64966cac7d92b 7c9fc1f5d41db 18e2f0d73d3ca8 19a12fcc2072a1 f6b7ab3658a4c 6625b3d40d9d2 27505ecf7379a 96e5b92b9f2c
a8e4dbf8e2f34 2e187961609fe6 a844b6787ebe88 e176af23d5d6d0 a27c336ef1b1b0 4b698ea771ad10 1e422859b3c852 92d8a4853a876
-4ac370f1bef6f4 -6a4160fc6cf8b4 182fdcb5fb49a1 fb2b685f3be7f0 120b9f37cc6b2f0 ae5acdece9ff68 4d1955e7203120 1a19d35004036e
-7244b1157fb2c0 -d931378591fd88 -ee100f46243638 -4847d2ebdef9 f775035d75ea48 116c9df2150a1b0 acc0035c2e11b0 4cae784bcfd404
-4c0c1342a7cfc4 -9f3e2a065ac068 -1102e2cfd3376c0 -fd0ff9c720e2a8 -9d92b78e00976 f8fe156312bb10 1197fc1b09cb720 b97fc8a4f1dbf0
-2002bb98634994 -4a139b01a5fb40 -a14cf2c4239ad0 -110ab8d7298f0a0 -f93609f4af9e78 -18b2e4e4182d6 e442df8556a440 120462cf21dc420
-b896415d273a3 -1eca7d18e539f7 -4bc8989473c8bc -ab7b4f31c6bce0 -1161eece4de1de0 -e4b4ea97c961d8 1e548881ccbd8 eb4529fd97e400
-3781f01f3ea49 -a5df75c372114 -1c92952d4ccae9 -4cdf9e421531a8 -b7d57f8fb09ba0 -121d0ea9ca8b090 -eb4ce2bbb939c8 -ef10150899b7
74b83134643a204 58bf9487ec99320 2cb12eb5905e120 134017673b0e790 77dcb43d88f72c 1c0b2ae0e492f2 8b58a2f39020e 213a8a36c4068
253b6c761bb105a 1bb7ba151030870 146cc65953e6e00 11a5668ed3be440 ab5443cbe934c0 4bd4ddd4c7d944 1fabb90b5904dd 9c1c1e199fe3e
-23b9bb463109ec -958cc287371ef8 -3002e84e493a6e ccb36e71e11920 1068815f859ceb0 aa098285bfa9f8 4c1c8c6341f110 196897420cf5cc
-5fd8a82e0372d0 -ea4b3f903962b0 -fc4beb6f51e138 -c64b93de75670 f6e28eb9de3550 1178126969e5be0 aa7e7dc7b35cf0 4a43db726de2d8
-38ec42cff9e00c -984d88d38200a0 -1075024d5416500 -ece9182b9bcb50 4f9fa49828c10 f9c99d0c0f0660 11a924f27343290 ba5b2c8e7c49d8
-1aafaacc23cefc -4ae7781fda9a98 -a7201a5135dd80 -114c59be536b270 -f29b7c24889930 4b348f8bbf17 e3fd836e81de08 1219cb2ff4bbe30
-9794ede17b47a -1f5b6c8d21e90a -5027070bb2fb30 -b55c44bb4600e8 -11b159293ab2420 -e49d326740b9d0 -11886a12d4fde eb5cb5faaf0138
-2e9fa7b3e2fae -a370c0bbc0110 -1bb2984fee5e27 -4cd51e51117500 -ba49b835567f08 -1206f83b8acacc0 -ec97a3345d4a68 -f8f033c07a3b
6caac21ee2f856f 52c7c926f5a2ba6 29f5f32387e7b60 12339ba21faab30 77f7bda3fcc0a0 1d59b83825ee44 8c6bd098caeb9 221851d4c38f3
2298f5a7b8a6f18 1974718882b0270 138faebb2361a60 116e7ddd7c9df20 aa4ea79f344e40 4cb332133eded4 1f9dd23bbcf814 9cf8120605593
-359fa179662c2a -a6843e39dfb170 -36894fd71873c2 d03d932b40b7c8 1071b98861943a0 a9fa0c42ad1b28 4c278f7924f6a8 198e31dc487a66
-671c7c0b8b741c -f549a7aa99ef98 -106015525699f40 -17c7d011e027da f975a614d6d260 1160e18b8f5a3e0 aaa1ed52445df0 4a6f053cc97b50
-3cebcf9b015b7e -9dcd500aabdba0 -10de4ea212162c0 -efe0b73b8b6878 401e4632cd574 f8cbe32df5b730 119d8b59599f130 b9e5ff65245100
-1d58f683146b50 -4ceb69cdb86708 -a7ca24f4155ab0 -10fe6c8a6a98800 -f4b820c4200510 fafe41fd3c31 e3046f5d6cfe68 120d2876b25d750
-ad35dab0403a4 -1f8dd86c8a2f8d -4edb1cd78fbcc0 -b1e0ffd40e5e78 -11b374b91241370 -e3628ae8625fb8 -156411e0026d9 eb549778896368
-33d1ca50ae6fc -9c2f45e799ad8 -1aa11648b50f5c -4cdbe8481b7d74 -b986efb086b180 -11f9765027066a0 -ebeb26e02ba1e8 -2ea321d9e5b9
6cb3120d75398d9 52c72ab4b2c9a34 29f3af7eea88f00 122fac78a9cc220 77eb3fb6fd5118 1d8efe15219338 8e3c456e2575a 224520a8a00fc
2299fa351ed5820 197daabf3963300 138ed6da15998b0 116b2eaf2786a10 aa31b58f6f6e30 4cc2e883dec4e8 1fa7fe7ad659aa 9c294da21830e
-35f45e622e8a70 -a753a4f20235a8 -366e1e5ed09092 d03f990fdd4e70 1070691ee0d97b0 a9db1048f25868 4c1c05813c7c90 198524fd47b5fc
-678f5ec49ebf9c -f5b541d84cd988 -105f4ea2e1ae860 -17c008fb275ab1 f96e03efec0060 115ff5b8fc77a50 aaa11ef404b1b8 4a768801990774
-3d2dcdfa75b10a -9e1125154a79a0 -10dcbdae7f3d700 -efd28092e008e8 3fb5a19872cd0 f8ba8e0fea35d0 119d6ffb9dffca0 b9ec9626511a18
-1d3d2a28abe9c4 -4cb9ed9cc61fc0 -a770dc36c5efe0 -10fbf771cfed5c0 -f4af5701c44a98 edd965a5736c e3014bef7e3c58 120d51e49b126f0
-acf6b17d8a693 -1fa18ef902082f -4ef55110f820e4 -b1eee5a97b9c08 -11b45f3c06396c0 -e36c1be605d148 -15b302345a73b eb5355a7b0bcc8
-33d76988163b0 -9dc2af6fbf14a -1abed066aa521b -4cebcf82d9f4ec -b99747eb7cf2b8 -11fa22124f38860 -ebf109d030dde8 -3158bd3994e3
495cb44bf6c87d0 4de67a18b6c4800 2906c4783cb2fa0 12fa1603d048620 6a6c96079c989c 1d52ab35d76712 8f99c624eee85 22808cb6ea3d7
15f78a36c30bd9f 1793149b19e28b0 1367b198dfa98b0 115c139691f39b0 aebfc115234ad0 4a51923422f954 1ed1e283d459e9 a41337b30a21a
-6d28d414225968 -b386f2ddf45e00 -312644a65f4c9c cdcaa4c0ff4088 10c9513ba5f5d40 a7fd75ca483430 4c5ac0c6a49240 1a127ea0fff7ba
-91483f1a1fcaf8 -f9598347bc9250 -101183301199fa0 -b118523fb48ae f1a0d30b627658 11995b10d268a10 ab1fa4f079de90 4aa648533bff2c
-555d8fb28617d0 -9d71c1bc2cc900 -106d5cee30b8fd0 -e594d54c47b310 -127e560338c83 fc3ebdf15a6bf0 118ced65a661220 bb9ed3f0df3828
-269cd299e2260e -4d724a875b52b4 -a6d6c09ffc3090 -113ba2e9311cbb0 -f81d3f1486fb68 2fc5debb6a709 e6d3537a30ff30 120fc7801121020
-db8f510a83d5a -1fd1e3d013e1eb -4fcbb8358d6230 -b499513274ea80 -119a9e5f46765a0 -e6c9046d8b1f20 daeab12d6ecd e9d95644e037b0
-3c2b4ed200240 -9fbb85ecd29f0 -1bb8455f16faad -4e4ccba272d014 -b7e72c00bfc770 -12384f074c9b7e0 -ece5df32806030 -237c87a61e00e
4959e6e95b3b5be 4d283f69b5fe230 29c5fe795b51ae0 1215d6d9f24b0b0 6c0471831f4e80 1d74adff37d574 92518df16272f 241adb5c23d2b
160d144932ebb08 172f8bf56aa2e50 135015c005c5be0 114471fb8924ce0 ae715256683428 4ae71c010d6db0 1ee77e5fcac651 a4e49edb75c36
-6afaaa9906ba54 -b61e6c26600378 -3e0adce2ab422c c805c7301698a0 10cf8045e40dad0 a822b1fe0c8d58 4c7b4fc4e16ab0 1a2c1411637ca3
-8e5a53fae1e1d0 -f83ecba8379fb0 -1065e1b638948d0 -1c3faeac0fedf9 f43d280d859f18 117dbb87f5f58e0 ab383eb6666f78 4acd5c2b0c77a0
-54782f99b73eb0 -9c47eca866bfa0 -102af29338ffbc0 -ee2a95945414b0 -d9a85adb0cd7 fa6e6ccf893280 11811c0ecd60dd0 bb2caaae5c4a00
-2728336ee4a3d8 -4e48e994c91d8c -a19605b35f4548 -10f0762c45ab270 -f98291fe84eec0 32cbaa493800b e5d2db0683e038 1202bd4df77a480
-e43b095d5daac -20c86bbd4a621c -4e2c7379f33434 -aeef3e1a80ec08 -119e37b18a252f0 -e5850640c77760 96128de93cbe e9c680f016a738
-3e09c08581964 -a58274122eae9 -1c748d54d75e78 -4c86d892501c18 -b779de087fd2a0 -1228f2523b21650 -ec41cc01f5d230 -1760f0fa0ab84
496a10773baef18 4d19f7994c952a3 29c646bd8903e60 121498c716e2e10 6bf406fa9e2ffc 1d897b498bd0f8 92c95611e80a4 247ef1cf771f6
161024ee203a3a0 1737830b2a82ef2 134fdd6a184f9c0 1143f828bedade0 ae63a1db4d3ea0 4af3e6595fb958 1eddd4c46c330d a4486237a05aa
-6b0e43b729972c -b6a9df9cbe62a8 -3e18ee3bf87ec4 c80ccdcf1cca08 10cf1528e3f2dd0 a81b8e2e7fc948 4c709997fedc5c 1a388211b542d8
-8e26069d8bf078 -f81bc784371dd8 -10659da5cd1cad0 -1c470a6bcfa865 f42edc7e0a4f10 117cf2e2fec4a60 ab378cb9394df8 4ae92af5a6e6d8
-545a2c63cdd738 -9c396773380518 -102b7d6776accc0 -ee3a28c055a8c0 -ece25f046206 fa5c1a568f7600 1180a8ac22cbec0 bb3abf8d4fedf8
-2743c9d4f87f5a -4e6e473cca72fc -a1a145576ba1e8 -10f065bbe984bd0 -f9870d8637b678 3239d2d5529c2 e5c9560f4d9698 1202bf378840d60
-e34a58e41e648 -20cde8e41283d4 -4e3999cb6a9db4 -aef1fd7e1e9338 -119e54ca34c84b0 -e587e428b95b10 91fe23f040fd e9c4193e954e38
-3cbc8bf527865 -a52ab45fb9ae1 -1c718860b9aec8 -4c76585c0ba5a4 -b7694edde3a680 -122838140ceac60 -ec3d63c1966348 -17492894f9009
-7d6b6500d0bc9ce -2ebeae352a57940 -2c0859fde0f9b6 5346ca0c73c204 39ca29b31c245c 1df0607a1d4948 ab233c7bfea6a 327e092458596
-5ed1d0bfecda7c5 -22b35f4028a0f60 5c636c1e3489c4 e32ccfc5d2f570 9b8601f3097710 4d895f720ec838 1f580ffadb0d1e 9aaa289ec3749
-2ed5fdaf791a1c0 -16f2cfc55c5ef00 1f41c01325c4d2 ff7522e108bd48 10c557cc0f0b520 a8a800d28f79c8 4e7cd45699dc30 1a8b3fd1512ae4
-135bca04d032600 -120589398330770 -c78e1f36b7aeb8 14d541737f39d8 eee6fd42983a60 11157ed81925860 b1c81db2924918 4ce353bad017b0
-7b67398257ee10 -ad440e96e07538 -10496662a433570 -f4fc23dca57f20 -32be216db9ee6 f5a31ed5546e88 11c18fb23214240 ba1fbcd245cf70
-1b0c80820dd5a2 -4c557318f8e3bc -abd5a48953fa28 -119ae7ba551bcd0 -f74127d2eb69b8 -1de5dc8a760c0 e4875f1f5e98d8 120731710aa3630
-766b5977725ea -1f4256341d419c -4e6d4074d02a04 -aead07908117a0 -11a386403d3c5c0 -e4159ac27192d8 1a8ba3c9f1a69 ec032074689858
-198e3da7e92b1 -a0a6747032e8e -1ad55ad487d31a -4a8bc483325d04 -bad6b33bfb2570 -12148e3477921f0 -ebfdd5b79fd398 -8d8440480728
-6cd3f95bca5f905 -227a3e5c77b5fc9 358ac3cee39968 671e924eb0e930 3d2588f2d475f0 1d97ab22969084 ad5d565e88abc 343cda95ff55c
-52b1effa908c887 -19738e44bdfae3a a64a5ec545f000 f52c0b9071eeb8 9ded99acdc0aa0 4d159569f9f0cc 1f8c83be95fd07 9c89d54b73d28
-29eea83f75a0a60 -1373589789055f0 36c2698fc528a6 105de02d4fbc5b0 10dd9ebd18f1060 a7c6ab57d26618 4edbd674b0c43c 1aa9873b511de0
-12300f59b7015f0 -1168901b607bd50 -d01dda07d6f170 17be7f92eb1c3f efded146a24588 10fe722e5df5150 b1e6ec97add590 4ce62c5d5ede30
-77c3a46e1c4b14 -a9e312acb58580 -106e7a9405bcd60 -f97e9a18f76900 -408c227310481 f4b2e21b20a720 11b3fadcf8f1290 b991035350bb48
-1d2a92ce41ebaf -4c306fd2d2d1e4 -a9b067c85131b8 -11622b5958bd580 -f8e37f7f6cfc80 -10e518395671a e36d3d60d2fbf8 11fa10e04970cc0
-8a4c2a8890697 -1f8e9cf0776cef -4c3455648479d0 -aaa2ea6d034708 -119d2ba3c69ee30 -e2f8dbc731fd10 1600d30018e16 ebf32953933398
-1f5babc6c8c43 -9becb9c89c3b8 -19a62f3ff5989d -4a77fa815b6800 -b9e64e46062ed0 -120c9dcd1791930 -eb4c1fd73a8f90 35a59c001e48
-22a4713b6f8a04c -10c9f39de5404d9 7e357a6d5f59b8 6b70374d77469c 4ebb96febbaa74 1da9037a6b2778 ab65219dc6392 306e8f9530532
-1d7c5a60fae675b -eddd14e049edf0 c08feec0995a68 efc533d0bc2448 abd11f40ad1048 4b0595444d37c8 1fa90d01053108 97a753bcd7939
-14bda6417659940 -115ae3a10c27980 1edd85c65e1597 faaa77b21c4648 112ffd6fd1d02a0 a7a6b809b092c0 4ea6de9c6b69d0 1a5ed50fcfc4b1
-d7a93f98d49240 -119bb702ed082a0 -e06a052c104ad8 ece114469fc14 ed10e642ba1268 1161cee1a8c1f30 aed710bae9a550 4c032fb4f5fd44
-6b6a53b21b2e58 -a6c302ebece0f0 -102eb56c37bf470 -ebe66eb1eba660 -8a73b909a6400 fbc64b47df9b68 11b0f951f8863b0 ba68d60d7dbd80
-27db38d0f64cc0 -4debd7d85848f4 -a89ebfd0d13b30 -1140de29b825cd0 -f830bcd426da68 -22c4893b6cde8 e57196f7174f98 1227598ac401a50
-d6c2a9a312905 -1f4da8b0e75a21 -4e1f6dc84967e0 -b25b194f8456b0 -118c095654bb7a0 -e7a0697cb8b668 22e0a683fb8ce ec376ac34c28a0
-35ab63a927d9e -98fe6a8e2e5fa -1b07206c69693c -4dea1f529a3794 -b8dbaae7137530 -1241c664b717910 -ec79d6a837e048 -1902139364e4e
-22653732ac2d50d -f8dbefc46f819c 8811cdae4e7df8 831d46f47dc6d0 4d8752055d0268 1db07be29032cc ade7b6658776f 336dfea7f715e
-1d4dce66f879630 -e01cc06f954148 c3e10f557511e0 10426c36ec97b90 aa43da2e9d9398 4b5c2d98b6cbf0 1fe526c4f9940a 9a2da23185dab
-14923e79357aa40 -11009b7b35ae370 173a8491357dbb 10007a050988840 11251c55b56f030 a7d99405166d38 4efe5d969e9abc 1a86267012d518
-d4d787e587e7b0 -116c264a87f2290 -e743f1b2f34530 450dbf81695d4 eda82cd8d47c58 11500f09aa509d0 aed8526a49c888 4c291edf3d1d8c
-6a0fda8f624788 -a4d4c1a1e56450 -fdea32945b8b78 -f3906467718158 -9410c8b5a143d fa8956687c2dd8 11a26665a4f2900 b9f53a74600520
-27eed7f9167f9a -4e68e783f1cfb0 -a316c936f6d738 -11084619abe4ee0 -f970768d368368 -1d58d2126781d e476f27bf07110 121a554798c5ad0
-e011bf1d90a16 -2044f2fdf00526 -4c7b004b16a7ec -aca87d0aebe9a8 -1189b4538159f30 -e67a8e6a77b6f0 1fef76b676d62 ec243812e38248
-39bbf44e9b48a -a03f9550105f2 -1bc3c47b23ed35 -4c044d651a33cc -b84640e5f9bef8 -123433497dfdf60 -ebc784b4a36520 -cd27a7073118
-225361e48ab1f6d -f9368493f8e910 88008af064e2e8 832b33a4682cf0 4d8b0c4356e820 1dc912cb758ea6 aeae027400eec 340673f3713e9
-1d5e94e3c78c6ed -dff23b93e557b3 c3f46bb72db340 10432a112b42390 aa48339aed0230 4b74a8858c94b4 1febda52c3b0f3 99d49d3317c06
-14933fbf702b9a0 -1103707fc1ec240 16fa0124d8a258 1000e0359ccdb90 11255aa26ed9c60 a7e274947ce568 4efbb6f5ecac4c 1a74e48c56462c
-d4acbbb86783c0 -1166e1c2532db50 -e7136f48ad5d60 4595f558e4ade edac44bbbe95a8 11505d5a51dbff0 aed87440093000 4c230d59896e9c
-69f956d95e2618 -a487bcc39421b8 -fdbb8d517226d0 -f386d351867be0 -9395bc719f4d3 fa903bf7379d20 11a26b86bc33730 b9f1ab58b9c788
-2802496abe341c -4e56c2634ae150 -a3060f69b8aa18 -11072dcf7087ef0 -f95a534388b740 -1c356e44550d2 e4780e044f1a88 121a4df9747ce20
-df145d4d24026 -204d7f57e95812 -4c8b8e8e49c404 -acaa2c25e85af8 -1189908091c8030 -e6770295fa3920 201186c6c9e35 ec250eb5b6d100
-37e327a0df271 -a0d571f0327bc -1bdaf93e7d3ffa -4c028debb81750 -b83f00481b7508 -1233b67eed6a0e0 -ebc33b15bb3b30 -caf7cb5e89d9
-1cb9d780f138d5 e10a36198dced6 130993c289b6ec0 c1b3d81795be20 5fe917d3539530 232343d42361fa bc79f469f3fcb 377807e4ca0c3
-120295aef28aecd -1c34f3dbe6f733 efcf1980252520 10b592dfc4e52c0 a853df273cded0 4e54e5a12a2a94 1f080ed087a68e 9b9d8fd6cd638
-14f8fe5214c2ab0 -10b6cd9b4ee2bd0 -4b26afd973dc1 ebf14f7a15a880 109f47254649a30 a752f8092eb478 4ce4c8460c5bb4 1a977a9487fcc0
-c7c02365d845c8 -11056ca0bee8be0 -e9ad396d157200 6562bc718c5f2 f451d4ea6a4520 11298ce3ae95aa0 ae6280a910af60 4c17842c093dc8
-5fad869c6b4038 -a61739d16553e0 -105b716f1820260 -f3436bb6a78c50 9812797c8c1a f75062f2a17c10 11afb58c9959580 ba2f9f8940a5e8
-2181a2a5f7c806 -4d551e25685208 -a690688042b258 -115c0f3df8a7ca0 -f3ce38b857b248 -78e19b6b0627 e3cdb4a7aa7128 1218e153830c170
-b0e9f25e073a7 -1f4459a447863c -4e9b6a9869f348 -b24fa1415d0b10 -11a21a64c81b560 -e40ebf571f8968 47f48a7b5f39 ec2a0fb041da88
-346eb96e46b40 -a3f8597962ada -1bd2d88e41b0f7 -4c22fc022a77ac -ba7663e7b88238 -1218f38ab880ac0 -ecc25a36705c48 -c3fcd823c022
0 fd24c0f1c8bf69 13d9aa75df58100 c429ce449264c8 5fd358e06ff2ec 2356a238588c32 c01867e76ca54 37d47d8733dae
0 100c541517f92f0 11181fdbe70fa50 a78cc9da9517d8 4e748542c5dee4 1f394306781e80 9d5be5cc4ab7a
0 ef3e3d51a58478 10aa06979281d60 a6f9aa06469698 4d15ef758b32d0 1ac693a96f8d6c
0 f6d2e987404d78 1111ff4cca4ea60 ae8aaebda87a00 4c2fcff2657438
0 f609868b61c2b0 11a587e850852d0 b9b46efa7b9448
0 e2d2ebcefa82e0 120c16e91c00810
0 ec1c8d42cf06d0
0
5a98f314684c fcd16ee172ee76 13d84119e285820 c46f41421ca270 60194504557418 233fe98599ffa8 c09e136720ab1 38950cfb71465
-fcfe9ba957702c -3114d7fd24f5 100a45290f63ed0 111a925623f9050 a7b04e177296a0 4e638fababdea8 1f2e20d9835ced 9d2d94d5c674d
-13e316af92ab5c0 -1003c2654a8a310 838b4e0ba83 ef3807681ef550 10a92af221f0360 a6fca89f7539a8 4d05d2a95f9c88 1abcd506474814
-c41642bf32f800 -11163019d728bc0 -ef2c7e78512b20 d358adae782 f6d93f1e264620 111270262fb6020 ae8cc9fdb9a6e0 4c35345d1a90e8
-5fcf707c1fb928 -a79475c7c1ce30 -10a910dd62f5f10 -f6be066c33f4a0 97401b2a118 f6105202b6bfa8 11a5d2f77b80070 b9bc53d631eaa0
-234c7604ef0792 -4e6a4e0aea882c -a6d823fc2a57a8 -111111a3a953f50 -f60b68345061a0 -8607766989d e2d7e40bfea628 120c83e627aad90
-bf575ccb19366 -1f45b9b1d06c22 -4d20e78e4bcffc -ae892bd3ff9dc0 -11a576030c9ef20 -e2d067937dc9e8 24bbeef32e3 ec1f7b7520add8
-3688d609677b9 -9d580e7c0728b -1ac9f71894096a -4c2b8884044b34 -b9b1aab02e1aa8 -120be81027aed80 -ec1ac9e2f15180 1a7df67f4e6
827082eedb3068 11877dfd84f6dda 1439aadfbc9b820 c249a5f90cc188 61b253de60b1f0 22b479f93e4c08 be59773b55796 37acc977b4952
-5ae78c0c96e96a 1389c7e4360662 ff8f9af6cb7530 107365081061d20 afa0f64c729740 4c9701d80e8798 1ef4304ed4ce3a 98161794bc345
-ed3eae80b77190 -fdaf5af53520a0 -51a3c2dd4ff0a ea7308cb5f10b0 110dccdbeb92920 a629775480b328 4c766e84b792c4 1a7c11ccc8ec67
-bc67a6aa1dbb40 -11081fbe5a686e0 -ef24315d199ae8 904bbd2fb70b8 f01272b91c96d0 1147fc9fd7830b0 ad736fe848b738 4cf55c2278b8a4
-64e28ee0e8d5d4 -a5ffd22b41fc70 -10555afef5eca20 -eee96ab32bf750 -76c1dd1f4e24d fce5e690923488 11a7a31b125b4c0 baa5e2619b94e0
-29e692d0e12362 -4f88c6158af600 -a60fe766c96628 -111a184415c87e0 -f75ae80e87c140 -334723a78fb3 e592f44df294f0 1221c6cf70f83c0
-dd8d75c41580f -1f11e58efdaa93 -4eaef350941770 -b31131525082c0 -118db5beeb57ef0 -e749a65cfa0f68 1b0038cd54830 ebc2688884ac70
-3d045a6240009 -9d6a80b4e1e5e -1bf40f981be702 -4e70f7c5a5b304 -b7e80ea22877b0 -123ae9bc6e1b100 -ec9d2f8a6d34a8 -1bada80db8ad1
821333de0e20b5 11985b9e3897a27 14a776b74dd0370 c9e15b6dc2c970 6199d93cb55990 22f108738ae6f0 c1714af57ccd4 37c22e909dc70
-5dd871059ead10 15e9a5b56d8343 feaefc4d33dbf8 113dfc61687ae50 ae58be58d87158 4d482d82bce638 1f1ac01a581f5f 9974aa7eddb5c
-ecb6e29bf6ec48 -fb6e9d89e10d80 -11dffe13e33edb ec009b669fd518 110781a2b3f2dc0 a6965c33f53e30 4c9fad5b35bc34 1ab540d34ecc90
-b9953252ee5140 -10e110c01a99da0 -f4cea403d31be0 -4d6caa395ff76 f2115e31e830b8 1130b0ce6df0b10 ad87b91681e918 4d1c41464fa8e4
-641a4f0f45a260 -a461d3fef76b88 -100cddad84319c0 -f6f6bf7cd13b50 -72945ae271039 faef94db67e048 119ccb8d6a39310 ba367a4eeca0c8
-2a5236b2d44dd8 -504d3225e65b14 -a10f7159b25d10 -10d2ac49273f5f0 -f8bf241c917c30 -5d80873964 e49db792cf9f18 1214fe5f3bb7e00
-e501711054c3c -1ffe41e666038c -4d068f4a67077c -ad644f70b02ed0 -119041f45262950 -e5fcf52d3aff58 16ff73d08639d ebb2e61c3db460
-3f7d63a288f89 -a35fb5356ab44 -1c9479a55b84f0 -4ca40e756dcacc -b76a7ac36d1cf8 -122b393e7b47c00 -ebf46e2ed93a78 -f655c697911d
8264864d97562c 119949efef6d5bb 14aaa15e44179a0 c9dd2869780b40 61a1d249a4cee8 22f46bd50dd934 c22b2407b3b39 37d97b334f434
-5da86439f57f45 153e58d4d05edd fee96c19387490 113d47266c68ec0 ae55c6ac624d28 4d41461f265f04 1f1d3b55aaf3d1 99085ae22f8d2
-ec9575720179b8 -fb68908cc10780 -11b447c7a1fce7 ec0241ea647d68 11074f14c3cd8f0 a695107f0953f0 4c9eb194553a2c 1ab1d8e5c9a30b
-b969079c604630 -10dca2f82f35970 -f4b0103da6b668 -4dc336dd763f3 f20e31c732f370 11312e9bbb807d0 ad8e9d374f20d0 4d2003dd7c23d4
-642b135b5046b0 -a480c8939f66b8 -100e9134dfddcf0 -f70de49111e6d0 -738cc14c904e9 faf39a42c45d58 119d368b17c72a0 ba392b7f2d2f90
-2a602bd65f13fc -504df7545dc704 -a0ed34e72603c8 -10d2055fe1fef30 -f8c18db1d80508 8625c367ac3 e4a2bb0f41fce0 121517397b057b0
-e4ded672a085d -200cfdd3216f7e -4d0b07aaaabd8c -ad64b2c40d4dd8 -119058995d9bc40 -e5fb11faf035c0 172b925a10ced ebb3a6c2775f98
-3e1595af99790 -a312f6bb16f43 -1c919e8af9040f -4ca459249d2864 -b76af37babc4f8 -122afafa85d5010 -ebf036d7e84140 -f413cff5723c
-35fef96247675 -75e044d9bcb44 46103943fa1e04 6eb01a9e87bb08 4af18de5606018 1f3062641c28e2 b419bd89c0d0e 3764157cc2d4c
-43b7ee416d11c -268b5b729a1c94 67ce2ae9c68948 cf40b2a65f1fc8 9e0c4902769768 4909e8e85850ac 1e52d237eb0f0f a278340cdbaf3
-48974431b4d1c -902eafda4cc0d0 -d9967822e72f9 e71fdeb23cbf90 10f033cbf934b00 a10df1e97357e8 4b1bceada9dc34 1c3a165f2f6686
-26824c109847e -cc32b760457790 -e6fdb4341a9470 5be97f84883ae fb6a549e745998 11204befbd983d0 ab1e42a2b13b40 4ca32537fa1a8c
-20930d77887f5 -97e4abae72d0a0 -117c2474967b9c0 -f38c4ca32da8e8 aa7d2f0a8e14c fa153cc40934a0 116da6c16bb05e0 b831ec0fa98850
-1eea275f08fe8 -49476bdab61154 -b065f84690acf0 -11bc4fa1c664e20 -f76353d9c91700 c2d4e43a6462 e5d2d28bb4af58 1228fb9d3ce0a80
-3f394ad0a7f3 -1d668fd9842c24 -4f524f79e4d238 -b06b09e68b17d0 -119ff8a924f4080 -e557e7bd58e250 -1a1fcf0d2eeca eb52a9b7402b08
-6d2d195844a3 -9ddfbca93246e -1bce6308b012b1 -4c948410b46324 -bab0a868484240 -120cab159fbca30 -ec03530e779ae0 250f15713b06
-7d9d4608c3870 -92d79d35ed07d 4b32927b80ee60 72ace16083ced8 4bc569ff822650 1f9b4450b649e0 b8993cfa95b3c 3d80e4ae7fa01
-8aa375e9f616f -30fc52bc104d5a 6acf3eb35e90c4 d992d03db6d0b8 9ee8cfe0bc6db0 49b452c68ba01c 1eaedc1dbddc7d a749fb317a932
-1ac008ded2dda5 -aa76e67edfdfc0 -180a739a6abb14 ee4ebe6c83b950 1100aa18a6841b0 a1247a6108a468 4ba9c7727859a4 1c753fe7f2efe7
-1a7da9f817bd29 -e276861b5e3280 -fb2bc482e55770 74408746cd3f fd080f8a6e8bd8 1108c7dbf20f630 ab730912938ce8 4ce6ced4789494
-fcffc014bde98 -a2f38cce8a8b50 -1208e7c8a2607d0 -f7374fab3d3500 9eeb628afd228 f92a61a2399d18 11619e944d89e70 b7df78105f9718
-7472788ebc30a -4c6d3a5d6a5164 -ae27ef9e091c48 -116552c57908350 -f8abdd676aa1c0 1aa1e9dfccd50 e4ad8aa4ac4360 121d544e7251f30
-27ba7acda0651 -1e49f0810e161c -4d15ddce849f20 -acc22d9ace4f40 -1198cd160aac8d0 -e4545dccdcb570 -1f0b9011279b9 eb48a4ac4c28b8
-bb31204030c4 -94d28ab4bb532 -1a0b88323efac0 -4ca5674d647a2c -b98875eebd8418 -1205aa4a9e30420 -eb54bad691f6f8 e5b4cee09bea
22ae421efb2e4 18374a1ffd9cdb 7203df1bd13394 79d8860e2afdcc 4ea95c4fcd1460 20c4a8b898bd34 bd8f885a80322 37fe7b8f51333
-18aa377e29b852 31ebe0553d3c4 af7b7290e26360 e71b0d62d6b308 a4200d2d8c94e0 4b2fca07d990a8 1f1d367533747a a4fb34268a57e
-72a947207771f8 -ab237008812a58 c491f8b489d10 f08936c0b8d368 11160451236cdf0 a282ee79d02ea0 4a4c91223ed5b0 1c4fccc1e188d7
-8045e0ad5e6618 -ef80efee5abbf8 -e8075ca38aebb0 f04cd68020a27 f8b300dc6f62c0 1145b7949cd2e20 a9797930cf99a8 4cb23cdf891a94
-4fa6fea299fff0 -a4fa9ed884b420 -116ac5095d1a950 -f0637b61180628 -4f96e28120e2 fb464c9507c7b8 11804314c716be0 b9ccb24ba679a8
-20a4b0b1c54bbc -4aadaca363bf24 -a89b318957e0e8 -11632ef836b2470 -f8b78aca4d4688 -45d217bb8771 e8352cae071610 124242a8f861290
-b783085d75f6c -1e616dd431c14b -4c502d8bc77cb8 -af5baf50855ff8 -11751bf2cbf0b10 -e85b54e5e3ee90 325a82656d7c eb58a6fb70ec08
-35c00cbae5ea5 -a167fbede40ba -1bfc5ad4e58058 -4eea98e53a13e0 -b9f074d65d4388 -1242b0a240ad860 -ebf36ebda30f40 -c0e5eadd2628
0 176dd1ddab4a16 72465cf160bf08 7c59256dde4868 4efe3a715ec18c 20e48f599982ae bf643dd40b423 3972af4e226c8
0 ac8083955a9e20 efa1043a5ca658 a448d244dce9c8 4b6a482b4ed9f4 1f5972e0522888 a78d70c2de27c
0 edb10a201b3c98 1120e22388993a0 a271594f9048b0 4ac79abce97dac 1c991f6aeff430
0 fabb7dd17fd088 112e6cb87dccb50 a9af7b0ded1a20 4cf4613adcaa64
0 f9ce8af3a56da8 117417a8c99baa0 b96a25d80937e0
0 e73b2a39bec158 12356ff563d1cd0
0 eb488179521fb8
0
1603ab6dea3a8 16843f1b57daa5 71ea9a90e299a8 7c70752585c34c 4ef5fafd9a85ac 20bdf039ccfbd6 bf0d91d9fa116 3a948aa71d35f
-192bb4a38726c3 d287fcce5816 ac4c1610c26cf0 efc80af33ec718 a44de9c3af63c8 4b4b834cd83660 1f56b8fcfaf716 a7d8ab5e2e088
-72ef49cd5e7744 -ad138752022b50 119d62d296ad edc3184b593ff8 11216e93c575e40 a26ad4b9ef2890 4acd1b9f6f0d10 1c8ce65dc89064
-7c6e239bd81fec -efa9f278682978 -edc3b51f0f7388 -4a150923603 fab80a4e16d918 112e346fc043f90 a9ba77c3565828 4cf182af9ff728
-4efe7e7f4592dc -a4611d4a385180 -11225d92bcd9f70 -fab87027341778 -60bb15fbbb4 f9c3e51cbaf640 117489d8ed2de00 b969b91244ccf0
-2107e5fd35313a -4babff2e6506a8 -a272cf0a33aa70 -112bbc2b0b5b990 -f9c23468076128 -8a999e08fbd e73c1d0ae31880 123544be9c6b610
-bf163268acc86 -1f77c948ef7147 -4ae5eb0c8a78d4 -a9b3f30f279738 -117425d85c92790 -e73ac3dd99ca48 -15282b7d65f eb44aa27327618
-36555509e9b94 -a798fdf2f2f40 -1ca1396e4bcbbf -4ce078cb2a2fc8 -b95b3dbc53b0c0 -1234daec309e5b0 -eb467921d8b190 -1e570c23427
24c32edfd7a7549 1ef076bff406ab5 1535434a1cc3670 d6191995836528 6ac1df2b6de674 27b289737cb390 e292d3596f105 3897be8d851ac
10bc16f135ac080 f070fbce952458 11110d8afdd6080 1119753e2ba2af0 a602bdf5eb1c70 4d94d2b6555610 207e94d9316566 9e390442f4d8a
-832509840a8ba8 -be476d95c3df90 -1682fc1d4116db e444c990814798 fd9673f806c9f8 a241bc0f3f47f8 4c8d6a58b8972c 1b8fb2f1a1cf28
-7c019ef34c6a38 -fb6f762c7f1030 -f99473b73a1900 f04b46ec65f3 f11ccb3a316a40 11167f77c610ac0 ac9972de4b9238 4be1d63e98e99c
-4b52d55d8e4794 -a6c573420d78b0 -10ce713b052c270 -eac486127a0b78 9d27251a70991 fa68e536b25848 11947f8afa046e0 b8ba30af3b4618
-1bee571b63f5a2 -4a615e358b3d28 -a7d48c19edf748 -11a449028d60d60 -f82a5b6c522ed8 1373af3ba2c5e e7853f9e455890 124145ac11711a0
-9a0b64a3c5e40 -1fc34dfbcbefe9 -5062fc1db0d7f4 -b286ccf654bba0 -119fa7db1505090 -e5b592b5233bf0 -1b91fbd9def49 ebd41f20bda708
-2e0b1f00552ca -a1600abef8718 -1b9d652b193f9c -4c11624da25414 -bac723016aeff0 -122757a0be38600 -eccda2f61cc130 966c76e3062
2244753c3c1da92 1d4b996602bce0a 1493f6287ddfc90 d486c55cb09600 69c1a0e4728708 283834417b7f9a e37a95d085b9a 3b6e902906d05
f95ffc6467e787 e155a2d671b55f 10fec2676b36e20 1167cce65187090 a4706839dd9b00 4e71c7d1cd15d8 205b388e32b948 a0f55dc43d0f4
-87c43529d07600 -c4d1b5e8ea6b68 -1792fd84bc30b5 e73ab338cc8c08 fdb2f622f12fe0 a2dae87a580ba8 4c66fe41c710a0 1bbf5806a0ca72
-83b57991852d00 -104c7282a806020 -fff8a87163ccb8 -4377327f0f908 f393becfd09060 11065dbcfb04b60 ac98f335f7e120 4c02105cee4a2c
-4de149b79206a0 -aa705e2b4c99a0 -1121a348a18f650 -ed90473a77d578 94bc632d1d12d f95d9f34814cf0 1188e97735a7a10 b8402332befd58
-1dda5d36218e02 -4b75b9db395440 -a7cbe286886e80 -11518f418952710 -faa9a246c831d0 1b1f898eac657 e671b70f1e9d58 1233c70df45bec0
-ad93186ef2c87 -1fef821533137d -4f08b4a8476edc -aede987fd795a0 -11a2dfbd47a05d0 -e47c8b93a68ad0 -203cd8c6b5521 ebc2fe783c09d0
-320a386d86a13 -99fff3471343c -1a8dbaafa56ee6 -4c2b3e05d1750c -b9f8339e3a2ae0 -121a650dcd49840 -ec25ba610f1d90 cb07acd04727
181e9273e1666d7 1beb41b16b9af8b 14b1c8d9235f140 d4bb82f78d0d80 69a98b40ec8234 27a51f83b6bdfa e273b3420c7a6 394e6edb9cc95
a7d694c0983ce9 d792ff7a7a0c25 11900c8fc1d8ea0 10d50193284dd30 ab20b96fc404d0 4cb083ed1e35ec 2035c0ae09b70e 9e2c5860f53f6
-9855884d2933a8 -c920bfe2c026e0 -1026e12630e983 e2a5001d46bdb8 10846f32be6deb0 a01970ae425338 4be5cee1304f2c 1c342a8d9b64a6
-a0292f0ae1bc88 -1036f76e3b23f90 -fa2a451fb0aca8 6526e979b22c3 f267ffcb220f30 10ff979b24ec640 ab2572329fbc08 4d9081530c9bf4
-60b840812ffd64 -aa106033111908 -10b382c49486000 -e509e70633ce60 1bed00824f6f3 fc4d284d8fee60 11a316d522f9010 ba26ac86e5f1e8
-26e39758688d54 -4d0f7e434bdd44 -a71732f2fe6570 -1186b7c398f2e40 -fb2290b5ab8ba0 292376a3ba297 e93a736ce688e8 123c8f651476350
-dc7b1df94065e -1fb0764dcd3fbc -4f799ff9c1f8ec -b280a53b7467a8 -117da1f371a3c60 -e8edfb06bb19a8 -1067437fdb719 eacbc5c7a76d78
-3af37b3a4801c -9a5c6eb6fce53 -1b70059fea64db -4e12b8ce027bcc -b8bb04bdc5a3d0 -1249bc71e11aa40 -ec763022f40df0 -f4225152d774
1804f48943e0ec9 1bb3158038a393c 14ed4f66a05ffb0 d4a4c617562550 6994d02927bf08 27c63f5caee9a0 e36ac8ac4988c 3bd5baa82c821
a7f43e39d360c8 d38d82df0eb0b2 115586cd665e0b0 1134b9275610080 aa373f77a5b6e0 4d5ec1b54d0108 2045f764bb06de a03e9e3873ba6
-97f64c92a0bd80 -ca1f9296a2b7f8 -1a2ee0a8e1b8cc e0320527f484b8 10845cc9ab018e0 a0be271ede91e0 4c144474e7d554 1c4ff1a7b4fbe0
-9c9be24204af10 -1022601d50e26b0 -10079e753742cd0 -9c0b96d896078 f50e13b242b6b8 10e8a99b2e9cc10 ab5132a64c03e8 4da092af89db74
-5fa49937782414 -a8935fa84eb640 -1075b6ebff3c7e0 -edc50327a84a80 2525e1fa658f0 fa85f2c5a0b788 119911540905310 b9a648e52ed308
-2750d28318523c -4da0030784c2fc -a189abaae7c618 -113e00f99a89780 -fc7f0738836728 2bed270a59c3c e842d96bb0aed0 122f4b1f7518e00
-e4ad68665593f -209a14e52acd60 -4de81531201fb4 -ad05867afed6e0 -117f4950285ed90 -e7a626dde2a510 -141ec427fa60a eabd266d1b1128
-3be9bd0ca6dff -9f55f51521de3 -1c25e47028abc0 -4c491a751f93d8 -b84eed21f92208 -123a1093314ced0 -ebd0637bc66638 -320510a7546e
181361116d5f545 1ba1310e003ad80 14f1b6015482c80 d4891a3964b028 6998b8fc40834c 27dbed9d5a4086 e36e1adc42462 3c6cf22a7db92
a7b650601af06b d409287b9f503a 11556459d607470 113068ccc8d5ba0 aa3416c7639740 4d6d114f9a533c 203b82bd7a5850 9fe0c24c702c5
-98447adfef0d18 -ca2846f721f408 -1a6371380078af e00d0585205b98 108481ae3bd2d30 a0add36d305fd8 4c0d2a993edb60 1c4d8cc9457589
-9cc8fd01cf5108 -102328bd5e91d90 -1005c8ae297cf80 -9ad9a4e0d09b2 f5178027478d58 10e6d999aae1610 ab547988db0f40 4dac7f2b570374
-5fb2c2fd2ac3cc -a8a26d77366d30 -107409d20f72360 -edaca1425f8118 255e581af28ae fa6a5b8d28e4c8 1198f8635fa0670 b9a7cfa2ed6120
-2752e87e9765ae -4dd85b091de460 -a1aabea8a96a98 -113e2a29f6e0f30 -fc8930efa691f8 2a86d721bb5e6 e83e39e87a6478 122ef1ba7d6fa80
-e3d9fd57a53a5 -209bd4106cc6a2 -4dec65572f69e8 -ad0bd99b6bce90 -117f9c5b00c3ad0 -e7a6f16f3f8588 -142f9a69c6b70 eab9857735e490
-3b2f1d9988f91 -9f57f4b9ddb83 -1c20e041db11ee -4c40d8e1393998 -b8433cd59b9308 -12392a01017f590 -ebc6ec596023b8 -2e136a7275a3
-54974d53fd98d70 -1e3c94a02ea1712 296f2d97b5f046 7f7d973bbfe020 52bb2760b6964c 27d0f042fd748e e29a430958fd4 3df781e5452c2
-58333cc4950b6d5 -2009924b359a440 6d3acad3cae3e4 e8bd214e6be3a8 9a890a7ed302b0 4f1959c2eb0c78 20a6e08106dc38 a62e3b53c3a63
-2eaf80846074be0 -1626c354c3c1c70 28a58190e655d4 1030462a3348430 101e7087f8ac7f0 a2463255e26978 4dd8cadd69a32c 1c6a3205c793ca
-1347dac44559b40 -11ed9bdfbda55c0 -c19655eaf6e680 1a34a773d283dd ede9561de7d020 11032d8804caaa0 aed8cd70abbbe8 4c7d149a3eaef8
-6cb389aaf1e2e8 -ae12d469b14778 -1080e867ccc8e60 -f0a8c9156e6ee8 24bccaed64420 fa3d93ab5d08a0 11abee1c0f58f90 b7fe0e50f357f8
-1a9a118a2e1d1b -4a089eb6c59150 -a9d77d23524d08 -11ab1e7600af000 -f925b10e613780 -3d896e8cadfc4 e6987164e081b8 1236a7b0e6cd6d0
-80b6a0e34acec -1ed01750c2d5f9 -4ee92ece965090 -ae8c00dd027898 -118daadc8b0f630 -e6bf46b4a59b50 -550aca8304d6 ec573842bd38f0
-1c994768853fc -a2f71d3de7faf -1b220c64c7c8d3 -4b1598e1d1fb88 -bbf3376fe34670 -120ab1cf3741f10 -ea688332ea8e70 bc120f60b6de
-4979ac3f9b6a280 -15ef029d0d8f742 6b498474ea838c 8e0f53abe85ba0 54953193879bd0 27498ac24ffdf8 e560ec33a7ddf 3d00c9905ccff
-4d0a51d57734138 -173e2f413834786 b628420726ce58 f8195e09d2d540 9c805dec2e5588 4e9557bf740a30 20eb0704785858 a58cae8c26657
-29b792a9d4f9e40 -1332c0152a3ea00 3deed4c0b3accc 106137ae1a35970 1029e41bbf7d820 a1c0f030f3b9c0 4e41e97f638df0 1c6b36a4cbd00f
-1209df7bf90b9a0 -113845d9cd741f0 -c83f2e205432c0 1be07929f49526 ee039cc0bd7b38 10f22fcf0147410 aef97b070aee68 4c7112522dc96c
-6baa259e04ff94 -ae237874a12990 -10d232e2a6b9870 -f46d85fd90cbb0 db98118de2d9 f9bb4d8387acc0 119eed814fd2170 b76d62c127ed50
-1d34db92df19ec -4a8e8395461f04 -a809b7fec20768 -117f0779cc68550 -fa5dd45de65e60 -2f2bc4d243752 e58c76e0872e70 12288cdd9a5e220
-91e27eadaeaac -1f03cbe838132a -4c7d4ceeb945f8 -ab35955a61ea48 -11814094bdeef30 -e5d2da008969a0 -95916856b150 ec3d813c462838
-2097bc5e77b20 -a39a6a5a69885 -1a290379f9dd90 -4ad520e354ac1c -bb3cf745610288 -12037d602d23730 -e9cc95b07c3df0 1708c812c1ed9
-184a272045e50f7 -b3e5ec059e31c0 90e1eb0a334ed0 8c2e7f0caf97c0 603ee7f83e3ba4 26f04ec9b29194 e2646b546c848 3a260d0ee8696
-1bc9dacff2e49f1 -de025a5a00dd01 c4ff72edbde6b8 edc9b94fc603c8 a998057811a4e8 4d2a4219b0a484 206bbc01062e16 9e6ee5a9e2d30
-1505f6f6d390f60 -11c155c9bcead30 24c7bc9bd55e98 f8deb92a0f8c08 10839ec8cfe4b00 a1448212b32ab0 4da148cfbcaa2c 1c0e0799d627cd
-d71d58d2bf1da8 -116d56c75dbb9f0 -d8f084370a00f0 1375d3dd9003e1 ed45a92ef2c280 114e8309d6da710 ad0f047d95a538 4c28d2881bff3c
-6ab0b1df19a09c -abf8f3e89d2a00 -10cf3e4ea06a740 -ec7d4e55d92108 -1f87f883e634e fdbd77b083acf0 118d6bec9708440 b8c48c51439758
-272cf1fe8a26e6 -4c6cb75000c540 -a6267aae0ea188 -1124655ff43bd20 -f95c174fa9af00 -3285ef2edc8b9 e89c70667b8e28 1247f70006eaba0
-dc0895db90d5c -1f45e70e13e18f -4d83f1f2b2c718 -b12962528f87f8 -119b13a86bbb1c0 -e974f480c303a8 16c1815b9960c ebe618433f0568
-38a300540bda7 -98a936bf29243 -1bb67a6835ce03 -4f9ec58793f104 -ba42782bb3d128 -123d686d29b4160 -eb70e864454278 -91820462bef6
-17f76ba5e29179c -a834e4053c3889 97ddbc75ac1068 9cc6d9b8a4d328 5fb86f6b857f30 2752ed21e91b7e e5797b616dfa8 3bf57e4332895
-1bc4cdd7f18954d -d33c5b48cbbe9e ca2e61efe0a960 1023d1da16b1020 a89611bfbee9c8 4dab4a1db31af0 20a528f9e6d49e 9e755d345b4da
-14e44ae57d60ff0 -1154201215d8b70 1a31ae860a2222 1005d42605ec230 1073fa6643785f0 a194816e887f90 4df6fbeac992c4 1c1a60d1ca3f7d
-d48ddc2755eb88 -1130eded822d440 -e01d23b9f77c70 992e1d8f3fd76 eda584fb1af2d0 113dbf0e5c41710 ad1b05aa433760 4c4fa016e6bb50
-69928aea2fe984 -aa15c4376f8a58 -108434db63f1770 -f53769ed8a8b20 -2641789927c80 fc7cf369e33e98 11801679952c990 b84eea595b90f8
-27d2006ded34fc -4d4dbf8074da30 -a09952de085360 -10e722071855860 -fa5fb9f56c8eb0 -29f5e5250a0da e7a99a08992528 1239979a8e27100
-e2f4b3c57e3dc -20579f1d11645a -4c1b7c8e20b940 -ab4ce3caf5c908 -1198dd43c2f90e0 -e83f24ca515ab0 141eb435fa327 ebc8e12df6e9c8
-38a751910eb4c -9ff4bfe4b924f -1c5eb4afb1083d -4da39873c8eddc -b9a7490d98ebf0 -122f1ec6e9cf490 -eabcc2ee73b2a8 2d2dd1e8ebe2
-9f0e24adb979a4 431a066cdd91ee dfd9b146ce8d10 b568d388307848 64914aa0718534 2a743cb8779c8e e371edd05367c 3e1bbdcb40654
-13d314c6e6157cc -341cf200164e8a ea107ed911e8c0 106b23c89cca9c0 a54e83d09b5be8 5050734b6a8cc4 1fe1ba87043df1 a0c834d15b60e
-15e0da3923e3810 -10a18dc4b0c42c0 aee9050f01cd8 f19e19b98cddd8 10055e46d29b750 a13652e5259b28 4cdd76b590dca4 1c6ba57f55e1a4
-cdc5c06ebcff18 -112ec4a5ed30b80 -e6649a847ba748 b3b19e3550ce8 f431f10bac45c0 10e8b0ccf2141a0 ad312e55b8b030 4c91c44630ab7c
-61420b1f6c91e0 -ac3455e4879498 -10b34be2bd11840 -ee9ee5c52186d0 79a106ed9096b f9e0d7efee3a80 119a2cc2140cfd0 b7df1a46aeb0e0
-2155fad4fcb3b0 -4c4077ab07a9e4 -a66c9c343b0100 -1184dc64c9682a0 -f8a6944562d178 -a62213a63347 e7040abd0c5b78 1238453f1766d00
-b14af53ae46ae -1f1f0402aca761 -4e23994c4fe2d0 -b11fbd681a9c58 -119a4ea30dd27a0 -e5cc41b5860380 -12787d01bbb93 ec04770071d148
-353c48e7e89c1 -a09082c8dafae -1bb4c3a815d367 -4cd039d7ef83bc -baec5f5420fa28 -12200e11c13b400 -ec4e60cb298460 3a04ffbafb8c
-825fc70a795f00 5d6d5029ebc7e9 ecd7f80617a888 b9c2ea8bf7fd30 6426b7f73dd670 2a3cc4bfe6bd88 e507af561b012 40313da3d4cb1
-118a6fc0612b36e -161ce465ecffe5 fb76a25d613170 10e39d39f11b370 a4844388333e90 5059fab8a7bd68 2006d4b4c392a0 a2e37800b6e43
-14b32cbb04c54a0 -fe1fc22b313050 11a1edc049d774 f4b5a7d6386170 100c44d4cc4fe90 a102bcb6579cc8 4d0c40ba8f22fc 1c84f8835bc67e
-c9bf365680aa88 -113e09d4993e980 -ec17f566919758 4e2d18ebb0f44 f6f81c03dc42e8 10d12becd724f80 ad6a53544e67b8 4cad3eebd2e958
-61604b5001c558 -ae3005f9e3b890 -110324dbebee440 -f1cb3ceea4ad28 75255a833ea02 f8c0d53fbf1640 1190929bbfcd390 b7741e82d167b0
-22e15766c4d4e0 -4d5eec65baa630 -a695380efec680 -1130978fea6d1d0 -fb03dfc55066a0 -1aec4a6b5e53 e5fcc187873ef0 122b6bbfd3a0ca0
-c0b52056a8dab -1f3b45d174a482 -4cb343d3146700 -ad878b6e78a590 -119d142c21ef720 -e4a1e099284080 -172f0a5bc6285 ebf2c13c727aa0
-368728a0c5bde -99cd45fddacc5 -1aab375ea6e797 -4d0903599b73cc -ba2a0b3dfe36f8 -1214a268396a280 -ebb20ea6c8e968 f5a5c579f411
16049f1eb4eff 7238e2e22d8b89 f00efeebe62de8 b42ff15e712ca8 686fac810522c8 29152d7281f73c e5cf51b4fdf04 3eb43ec5df07e
-715ace6f5c65db -1d2f5802edf5e fa7082512487d0 10321e3c66a8ca0 ac455225deb880 4e1767da6d8b78 2026b1197f483a a03cb22dd316b
-f2b5709194db10 -fa2668f869b660 b1c92ef853435 ee7e1acd77af80 107ee33e65e1f00 a04c3fc22d5060 4c5c92f8994f50 1c1b8ed8192825
-c03d2fd9e539e0 -11398062d9baf40 -eb4a208e56c018 daec21b142bdf f137c36078f858 1116e4e89eeef70 ac0064873f6098 4d02831c93dc54
-689ead43a9d984 -ac6d9fa48ee0b0 -10b795f77fa0750 -eab6b99d121c38 -7acbf613b16a fe073c5df7d098 1195ea5763be690 b8bae9868a2688
-28fb33e37def5e -4e10132e953028 -a6192c26d4e4b8 -114a5585cc6e0a0 -fac901e357ac28 -346868410499 e8c482586bcdd0 123b2acada13ef0
-e0aab9665ef51 -1f603113a22d3c -4e22a787aff008 -b1cd70ec5ce820 -1189ead37b78fc0 -e917d4b3504498 3d87480d2431 eb50463c1b4a28
-3ca10efdc4e1f -9a279d926a3d2 -1ba3cc055ea87d -4efd7318ec406c -b8bb7f9e60b888 -123cc5a243fd490 -ebdf32361361e8 -bf82febe5f4c
0 74191695a156b5 f25790db5ed218 bda459ca385270 67c8d76db2a044 293d728b8c34b4 e95fd5e7b6277 3f4ad4200b9a7
0 f909aad4aecd18 110e8a474ebba20 aae6335d15dc08 4eac208e39f238 2051a410980386 a0b074e9d12a5
0 f187b9558d5e30 1074fccc8ef1650 a0d7bc71f4a370 4c8422706ad7a0 1c4b8349b13973
0 f351d18d1925e8 10ffdeb884bd070 ac25bb5d890160 4d35b78eea9e44
0 fc1b60b5d2b8e8 118beef7fece520 b849ea237d96d0
0 e7ce0363de65c0 122d48404f3c0c0
0 eb37e453a10120
0
-116e27453ac5 7429320cfaa17d f25376b275f718 bd9f27a96c6300 67f1b918e2b69c 2934a93ae7fcca e7a750094d6f4 3fa88cf12cbfb
-73bf5c89e6efe8 -4b0391b02652 f9175b53831dc8 111078a44779220 aaefb3efad4208 4eb6548281be14 204c8ce209d1de a0d2eebf81060
-f28b012bc834b8 -f8bd887b3e2378 -189a14ea447 f187df51c70388 107151ece31c100 a0d7c7f8c98260 4c9d6d929b335c 1c4a7b320cae6c
-bdae479379c0e0 -110fe4b77ddaaa0 -f183108dbae7c0 -3fa1625e2e2 f33b6b74a6e638 1100df619e429f0 ac33571d00e848 4d2c1fae4bf0d8
-67c3f44b6051c8 -aace26f14a8e38 -1072aaba6415730 -f3520ae9f05288 4100bd6041a fc3cbb05271b28 118c02ef1a86750 b83b78c08b5f50
-29504342c275ec -4e947f7e1367a0 -a0d72c1010e290 -1102442f95e9c00 -fc1ae5a59051c0 1fa9f2068c73 e7c6dbf77adb70 122c441d7965a20
-e909e2493b35b -20689e5b17c31e -4c9660a3040e64 -ac334a4479c578 -118cc8fe7ca2e40 -e7d41ea5f1c3c0 -413bcf11776 eb2eca47eac740
-3e223932e729b -a129b8bb85580 -1c40d1c3ee8801 -4d2515fa056228 -b83e6b44bc93e0 -122c509526d2130 -eb2c6bfe1c1218 414d03724cd
0 1c6bf52634000 0 0 0 0 0 0
0 6dbabcdc2cd694 b06538b9a4c7a8 89d5450eddc250 47728be1e8c2b4 1e27736d24cfbb a1de567955260
0 d1bd27ed3ed758 10ae121ccdc46f0 ad7ecea119dd60 500755ca217534 1c2729fba88d16
0 f2ac2f68626db0 1184ee2a1df7740 b05e884ba5d0f8 4b716bad1784f0
0 f5cf270bcadcc0 11ab3254c257810 ba978a302e8838
0 e5be199e7e3510 1229530c02e4db0
0 ed21a687db1330
0
1c6c1c3558a94 1c6c3ad50dbeb 49a5502e4 5bbafd063 844acf282 904bf6c6f 7df202c4 62ca6a6d
-55d0db15f6f04 -4cafe1e20ada6 6f393e00fffaf4 b1427cfe58e740 89c57487e62438 47254b1b7aba24 1e5b6249f94bba a33bdde61fca6
-149bd87c9553c1 -8314ed29d05298 -ca3dfafc7ddfb d152f7792e5b88 10b4c38c7424180 acc8e76cf7a330 5086f579f6e438 1c5a352a77d9dd
-1540248bd2d93d -c5ef43c64d8f98 -e698c8e58ef008 -62ac938397d4c f3310f0b02f218 116ff3db62afd00 b08dbfe4c6f130 4b902a3a131d20
-d644239be92a4 -94f5301dbf8400 -11577f0b2cb0f80 -f6990c25db7d70 -1aa3756a74f28 f56ae1c6c443d0 119da44db357820 ba1baf2dc66360
-6a6aeaebd7208 -4bac2c846b7af4 -ad7a7213970e60 -1145c2eb3f63130 -f7a565c8ab91c8 125e22ed98768 e49c1361032bd8 121cbcf67c0b5a0
-280ff039a1527 -1f464c7b8304e8 -4e192e7936e2a4 -acb3a24d1ef890 -11a3fdaa7697410 -e4afc4ee714428 -48baf3353234 ed161af79be698
-8ec47f073240 -9bf56f67e7606 -1ae88eaf4b039e -4ba371f0eebdec -b9788eeff89a20 -122203f77caa310 -ec67f9af684f70 c79060e9abce
3d353b7bc3e7c 3f66b5ab25c2c 4a800208a8784 1d3d7389fb85a 1a005ec6ea6e7 1e58f2341bd60 41f8f3d60494 5ce1a7f94fdc
84e3558be3388 26e90c3dbd8346 937dd5fd9bea40 c7dc735863bd40 97b89cd9dca710 48ee08f2071288 1d3206f8c734ef 9aa69629b65c0
-4659596516cb7c -681abbd088f610 1904bc79a91b67 ea4ebac03272f0 116e116d434a790 b06ac6d59110f0 4ee771b68b62ec 1b7697d648dcc0
-6e03bf60943690 -d406ff307feda0 -df6dcf863291f8 8671790054e29 f202e19ffe2400 11d2445dd41a240 b05bd5e52130a0 4c593de157a300
-4bc272bf333008 -9ef2f43508fd00 -113119122d9c1a0 -f215b92e12f658 -a712e6f0ba026 f8c051aa0850d8 11ad97f1b8d6fa0 bb201e4e4f2768
-1ed90e0188d100 -485bbbf52966cc -a70b0c394d1170 -11564fec213f7f0 -f8f15f574f60e8 -f6f40becd034 e64f0c244749e8 12196b0b29e1040
-ac2b66c10780c -1d6f9ddac85b39 -4cc6f7da9b50cc -b0b46613342930 -11704f958207f70 -e6f308c95a6800 1ce9c69c3fdcc ec1207c58744f8
-300b01cac1676 -9ad37311af234 -1b8a3fc2559abe -4e849d402930d8 -b8c4d0a6179b10 -12366b3c177fae0 -ec0399dcf79e78 -eaeb4bb01278
33bfb6135c4b4 4969b73634bc2 58475d3a9d373 1cff1f215c46f 1c0283d9dbcb5 22ec86ba10902 40f3f595995e 61a1b518c454
750b0c997526e 26f2a8528fbcfe 900ae5faa1f140 cb9cfc207bac50 979ae53cdc4620 498034a629910c 1d6c10f02d8b5f 9db171c75c4b7
-461bae1d2290c8 -674a0e6d5f317c d826cdacd0849 e65ffd6ec46820 117725753774fc0 b09a967a2b71b8 4f5b3f042d4d38 1bd113e1cea837
-6ec4f7c7d9220c -ceeecf88c0bf70 -e71e73d54d3ac0 -611a6e726f332 f361bdcd9aaae8 11bde2e154a0730 b072bfc34e3230 4c9aaec300f4e8
-4b1f9fc6a43280 -9dfcea57d219e8 -10efe41bc183550 -fb87ded90d3028 -ab409780c4e78 f77242c51da188 11a044fc52f4bd0 bab5f4358b9420
-1f70c89ce1e732 -4916a54b2d31ec -a0fff41789eef8 -11204a71e24c260 -fa0c9fb1515b98 -af18f8361774 e55a94bcba85a0 120ce7734c51220
-b5a37fb0847c1 -1e6c2b47bbce39 -4b20d915486a64 -ab18e66132a6c0 -116d6dffbf28dd0 -e5d23d7063d000 1a155c979a117 ec0399bb4badf0
-350d4ddecfe1b -a19b6bf0dd104 -1c3a9cdf20df84 -4c9b3a27c4e0b8 -b82f6d7dbf7780 -12292efb8a66fc0 -eb5821c78addb0 -297f4e002c48
86544072a40c974 65c56ca08d81e5a 32067e4881e9ca0 149774d1b2cd8c0 7b44ed0b142c6c 19b8a975a637a8 777059903145a 1ae8b1bed7719
32834e98edf5980 2576a94fb676320 180bacffedb2250 124824146125f50 ade51c13d69330 4b55c33ef67a00 1f5675819eb9a1 9fc9fc344d5c4
3e18dd921f9948 -4735c4b4b20e00 -157a6a88d0bcfe c906f3dd5874c8 1037fe05c76b720 abaf164fd72848 4e518318923a60 1a9b79467fb8a4
-49e39330687470 -d872a3a500cc68 -f5d8fbbf72bde8 -d51a3ba3fc991 f297faf631b770 11b009650e1ea70 ae9223919ffd28 4a579b970f5d28
-3552a0eeaccb18 -95e5965626b5b0 -10601ec051dbaf0 -ebffdf6dad4650 41988c7a045b2 f83f302eabac78 11af129b3eb5690 bb49a3d759f668
-1b77ee0b4aad01 -4bc0d070bb3818 -a8317f977387d0 -1164a12cd53f9c0 -f366bb579c8978 141d524cb2bbf e517a9c19eaf08 1221553e56dd8f0
-964ff9481af49 -1f2bc6bbec2d82 -4fbc13fd015ddc -b53b81678dff90 -11be7093ed4fd20 -e5b8f1ea9d6ce0 -164729b636084 ec09c26c4b55f8
-2dd0f41334ef6 -a1bd00e850550 -1b8915d06fbc08 -4ccf294728cec0 -bad739d8e74bb8 -1214377852f9460 -ecaa2dbe21bc60 -393e6ca99092
7d41209fecf7ee1 5edf30c2d9fe512 2ed760dc4872ba0 135e7e891675730 7b75099102f6e0 1b0eb44b42ff93 77201f7591112 1ad568005fac8
2edf3b6d438a0be 22aeab0b894aa20 16ef375edd5cda0 120686c0c24b160 ad3f7b8e4d5368 4c4eb9b8847ae0 1f42ca832ae7a7 a08e29152988f
2c43e3a0546ba4 -5c59931b6b9730 -1fbc684a00b11f c7901344929430 104879eb4ddf9a0 abcb70fcb60958 4e6a0184d10010 1acbd90ca25b2c
-531a41c4477e64 -e3843e446a45c0 -ffc53c0bb156a8 -14daf77e1af173 f4edcd3af457b0 119a6c051b24200 aeab1c09c21da0 4a84da261bc078
-39b025024e7fba -9bb6e0e1652090 -10c81921831b3f0 -eeeba421a20840 32124e283c7dc f73a6b7fcaaac0 11a388f721a4b40 bad3e80ef982d0
-1dd742bbb0f548 -4d93e42777f194 -a8afb03dd7dee0 -11156a137189ab0 -f5aa62f4b545d0 1d70b612626c0 e4167964fb60d0 1214782c2c9f420
-ab5ba3868dd75 -1f5fdd6abdbbca -4e76426cd3e688 -b1bd789131e850 -11c11ea02b083b0 -e483a5dd1acd40 -1a7c136a67557 ebfdafbca04af8
-326ee9fbd235a -9ae8ef727dbc9 -1a838c8147b57b -4cd845f0efd564 -ba19017fb3a190 -1206fdff68a1cd0 -ec0255aa4b0c70 8d957d826252
547f56d6b62ab0e 591a2ebce313660 2dc20c45467c780 146028d88a2a0f0 6ae30fc3a21288 1ae7f66e7a5f43 7ec2613b8d76f 1b399f21b44ee
1e3266dff7c9aba 2015ea02af3c3b8 1691741e76be320 120729f6c780e70 aded80ae008a68 499e21c382acf4 1eb4049a61d8b1 a1ac8b575e603
-291205ef7242f2 -6ba60230c89ae8 -1f1bea0838fd7f c9893d80e08568 1071dac1b5e3ca0 a9bbd94a271378 4eb02a02447f10 1af5ae466e9336
-8359d8b51a52f0 -e89487d9abc8c8 -fd9832fd316ab8 -9a73b97361ada ee11663f9ff588 11c5bfacadb4400 ae73b2ecf3bef0 4aeea86f5a4268
-53c287315dedb8 -9b99100cd745a0 -10638af282a3760 -e560d4d1fa8448 -2a3e68cc0abe2 fae1638907d358 1198ebd056a2cf0 bc6687fbae60d0
-278e07b1e6d6f0 -4e60a3db3761a0 -a780cb7d2f4d98 -114c75a5b31d070 -f8bc06ffa12040 3a24be27cefa2 e7bb4490853ac8 1217a94a82ff450
-da62f48958e11 -1fba64a2a02bb0 -4f8817279cd744 -b49fc02da5cbf8 -11a8dfbf6800e30 -e7e7fc73b92de0 94c792a4711e ea78e5b0b50648
-3b8819cecb8d6 -9f389d95be8c4 -1ba7a448992539 -4e4e0c505f6338 -b871c31cdeab60 -124677407146780 -ecff2161e4fcd8 -180612eff9580
5482264fac3590b 583f0df13e8c6b3 2eba3804a0270e0 13430ea1d3152c0 6c622b3cfb22f8 1aabb75b345c40 823151a10cf65 1c7478f1b0f83
1e50e55da8e9d95 2000b6bf2b68ea0 1614691a3676d60 11eb959d357eff0 adecb18fc9c390 4a1b31d98db8ac 1ed84f2270b966 a248fe4eb8acd
-29509c0bf98cc2 -6db23afcb04858 -287d03083c3226 c1c65cdddaa9e8 10818c07441b890 a9f63c235abc90 4eef32e3806c44 1b1a00d734d6c7
-7f4ced6a84c71c -e9019c36558308 -102a1d2f18613e0 -19bb65e086af2b f0df1122269210 11ad0159d434f60 ae8dde645ed428 4b114535c8c92c
-52a21f39beb738 -9a81d747dee320 -1018caa9c1684a0 -edab083d6cc4d0 -237094e319c1b f92a59f862e940 118d76b74e6c750 bbeb652517d708
-2805c4ee748f9e -4f674f279bcbf8 -a2875c933494b8 -110803910055590 -fa7bb84ac40b68 3b2010dbaf41f e6bb658cdfaa88 120a3ac9dbfda90
-e2585b40034bb -20b9e43f8b4210 -4df8343647ab38 -aee690856039e8 -11ac20c5d462c50 -e6975cf9e09330 5565c720ccd7 ea6634122e2bb0
-3c48adbc5eee9 -a4a589652083a -1c5c3fb5651d3c -4c68a8384d4470 -b7e6d810b9ec68 -12358c1dbd1f560 -ec4e386c0978a0 -b7d814b71c06
-748e63da96ef2da -2531ceb29b8c86c 239e686b62db52 5fadddb7925684 38f1d1a541a3fc 1add0e9f6038f6 98e53cec39521 2dfeaf7b3d6d8
-58dbc46c8549540 -1bb0df6263a0101 95c25329923c68 ea42182b7d7158 985dd14cf25510 4b093c0fdb2f98 1f6f24bcd9d9c6 a3b8c291338d6
-2cab34466801a80 -145f5d92e25c170 3018dd7519508a fc51fabdf271d0 107632714ee0e60 a73627820516d8 503a35f7b791b8 1bbe3818d45e3c
-133ceaa42f450f0 -119bcc133a95580 -cc5d9d1bfb3d40 c6c2fdf448c84 ecefaa285cb978 114c340a5e1da30 b5672cff0c7240 4ce0a697bc30a0
-77cda567ab34cc -aaf933c3879e90 -1064b843b0bf220 -f6de532d629a58 -4f9231af86ac2 f2922931952310 11b1b1414078a30 ba51c2c7ca4e70
-1c00cde17b12e1 -4b6eb4276e5e48 -a9bd6677b53628 -1177822aef7f7b0 -f9c4d54b2962a8 -53f8c0960321 e49f9d28824588 12075024205f2b0
-89d3df30cebc8 -1f95c75fc12b0b -4c1b3601599858 -aa81a4086749f0 -11a965ccf9e08c0 -e4006bf95f9118 1182e91516f8e ec997da6bd8160
-1dcb154a1a518 -98f06313ae520 -196052e07696de -4a44a2adfd14e0 -ba5e0691a5d230 -1219f63aee742b0 -eb5dde76ea33d0 f92ffcd912bb
-2519b41d8926fcf -120334a17658615 76efb3ac874348 65b1ffd2777730 4c34a7485c8afc 1bbd4afc4ac60e 994626a2c9e06 2bd8d5143335a
-1f3281b297c49fd -fdb7597f80b0a0 b7fe9ade2e0050 e6041cd38a68d8 a7dd24e9d64930 49d8821480d404 1f9d10768ecefe 9fd37b7400631
-15519ba41316cd0 -1183a70c6ac4540 1f1e73835fd975 f2c3008532bef8 10d66754d087730 a78b41a2c19350 5013e22a29bf80 1b6fea9b854881
-d98e35ee6c7158 -1166effccae2240 -dd3bcac50da918 8ddeb7c5e5dfd ea1d93bcb3a300 11b6781b0567d80 b2913c228d38b0 4bebfb4ce4bb60
-6b97ce7ff9fecc -a7eaa0cc88cf78 -102959c09f6be70 -e9c8cc946c0ed0 -94c6e10a1a8ec f95f94e7322d88 11ae300384cf6d0 bb3db6207814e8
-27017c5ec5f114 -4cf60d05681c60 -a8356a3cb72670 -11532069bedf3a0 -f93d48f4430798 -18d557d4b02c2 e6b40a26f01390 12348ca7bb02f30
-d89d2151ed7de -1f70992fd67906 -4e1ed587674770 -b24cc4e2745cb0 -11969739283f4d0 -e8aa48e5975f98 1e96234fea1cd ece23ea3bb82f8
-36453c58b8610 -96f88319cf44c -1ac00f2da5732c -4dbd951208a980 -b94939d197fdc8 -124e9a6bb5a29f0 -ec84809533cca0 -cb1373059095
-24be71993199784 -10c218d77925253 8329e0a553e040 7c5cbe26e422f4 4b680e6498942c 1bd1f13965b505 9974d0a4a2fd9 2fae22ef923a8
-1ef061192c87929 -f12d799ccc37e9 be582c7ba9d670 fb845d045b7550 a6c1f0d4540950 4a523f88647514 1fbbd5f72152c8 a1c61d7f58eee
-1537f7605851120 -110cc244bfa01a0 171c98af760083 f9976e584848c0 10ce20abcf363a0 a7da0aaafe7f50 505dbc6d1927b8 1b9d547e0c8997
-d62111992a8400 -11153233b799c30 -e420732c9748a0 -105ed772f8ea9 eab8f8096489a0 11a54ad3b969db0 b284ea734b3978 4c0dae9f978bc4
-6abeda7235b814 -a5fc3adf51b270 -fdad38fe73dbb0 -f13f787b94a4e0 -9e624843c5b66 f8308f406ae938 119f96693accf50 bac2ebf4381f90
-277d078cc22408 -4d65e70356ace4 -a2411fe7799328 -11176c67e9fa8a0 -fa71708f391468 -1304e6e99fe57 e5b57f4f7ee6c8 12271db164bb4f0
-e0743750857e8 -207fd601decc6c -4c99a516df6014 -ac93e337394fd0 -11941e6a9ebcb70 -e7803b21843840 1bab08881752a eccc5850a48190
-36cfaf72775bb -9ea66d62ac15d -1b9c011268fe95 -4bd602ee7ae2c4 -b8adada437ae20 -1240ade9649b2c0 -ebd025cd173a30 -897bcc9cc52
0 102e591c74e3492 14300724c224440 c5a019fa123d58 5fe5882d3ad9c8 2164a3ff9a4488 addedfb7b265d 35895f6ad28d8
0 f9c121724bff58 10a8b8d022fd0a0 a6c65891962170 4d49ba7f0b2280 1f0f6d1ff080e7 a274096784b6f
0 e740eb87af1c48 104f00ea6ebb410 a6cbb06a6efe38 4e5433bb106cc4 1b9c885de9928c
0 f0d5c6400a5678 11728882df15720 b21d20d1cbc678 4c004f5807a734
0 f4ffdd3c017a80 11abaaf5151ec40 baeb78f0601bf8
0 e506a93e65c0d8 122537ca415dca0
0 ecc90626d77c58
0
1ca2d783c3325d 11f518a5d52015e 14f8c69ff4bd7f0 c7d82396b80d40 5fc2d973498d08 2189583f434b98 b1937341ac542 35d30a41e132b
-e084588c6699f0 1d7e05efa2bf53 10b7aa5dfbc7bc0 11060db677ecfd0 a61ea91ae15d58 4d5401a061e168 1f36b1aec04d17 a2e02ab14bffe
-13130da1eba7d20 -ef7f6b91f7c7b8 4bd97232e38e8 e9b3790b6f3b00 105ba3c7524f9f0 a68e1a656f77d8 4e8b68dcb23b2c 1bbdbf92f64da9
-c1b6d7b2d56618 -10b4f4c22851490 -ebe105c4654c90 -64db36958e384 f34718f4f440d8 115c0168b759fc0 b24ee6962ff168 4c248ee252737c
-5fdda29a112ec4 -a837193a3acba0 -109d9e5ace0f220 -f4455890ae8fa8 -91154490438a f3cf9387fd2910 11a263943c0fed0 ba7ee469c47c08
-2316db7273a4fa -4e2d645fcb87ac -a7355c783d3058 -1128f68f6b74b40 -f74a11e2b0bf98 7ce5c70cc9a0 e412c69a4e1f60 12195e3478b14a0
-bbf5a44547dce -1f13c1048bd508 -4ced8ff16f0380 -ae5fca23723758 -11af9b5b3ba9c20 -e3cb18afad2108 -45aacc829cf2 ecc510eecc4d20
-3660e1b1c8772 -9cae54962e054 -1a9e591fd831bf -4c0aa1115639a4 -ba2674d2ebb2b8 -1218721c6df8af0 -ec26ff54a59228 c5425d8249ac
9f85e419e3f644 13b22c50a9f35ba 1568467d5c38240 c60b5263f574b0 615c40cdc89a48 2149c6a07b1b8c ae9c2d8e7078e 34392b59e09b1
-40f8d89f33d4b4 328a9044500a48 10aa77d7d2c41d0 1067469634d7ec0 ad789ece695e68 4bab71235a837c 1ef55e39c5e76c 9f23f9b1f21b0
-e0315e027d4548 -ebf2dfd6ab7728 6cc58a3d3d9 e55c1da26b0aa8 10b9731b13df320 a5eccb49863180 4deccfe53f2c8c 1b85d12e49a021
-b7dfc605374180 -10a0c732eafe0f0 -eb4a111d760c40 218dd53e70b6c ecaa5773be0358 119c564d95c8230 b10ab9bc6293a8 4cb0ac36c8c998
-65840740799a94 -a701b90be0c1a0 -104d8b702548fd0 -ec55305bb42b38 -7e0ac8f876416 fa89e8d4af9860 11a53d257b6cd40 bb6a21b325cfd0
-29f9ac2ccf8512 -4f87918295ae1c -a64223127efe78 -1131323ae151d20 -f87690acecad50 80222bcabf23 e6c8f8bf591728 122da86d2942670
-db3c3edc3d5a0 -1eea246d53662a -4e7ca2dbbb4330 -b2e1a62fa53300 -119762a68b1b1d0 -e84ffeaf9bc2f8 16d3364c195bf ec66c85ac18b88
-3b7b7e090f2a0 -9b474a7564794 -1bccf759c641fc -4e61ddf05c5f6c -b85de7b50d9150 -1247f9687f93090 -eca9440e713700 -f8ad1ef817f2
9e0b8f0bf88286 13d9310d592e100 15e18cc824200b0 cdd20674b2ce08 615806ea146378 2153e100d7bff0 b0ea5bf444032 34c207131a849
-4232db7d0d72cb 33d0248bf40702 109e553da9c5730 112e7fd8b0fd5a0 ac484b585313d8 4c3b1a3b9c1b58 1f199d853b29b7 a08f249e87d5a
-dfdb5c98d33dd0 -e9de4767a43ef0 -aba992abbd98b e664d20cdce510 10b4b963a19a8a0 a66a30376df868 4e248b2fa4f3e8 1bc04a9106bc88
-b55fd5a4bae0b8 -1069ad500dcc6c0 -f19dcf04c60ea0 -b46b3eeec5e44 eea09afccb2b90 118487ba36b2880 b120684a8949f0 4cd8173579e3bc
-6496199a612f94 -a56a2abbd53ff8 -1007a3694bac600 -f448f21bbabfe8 -7a45b35a9ebcf f8a0fae5074ed0 1199fcba46a7830 bae915e6cb4a78
-2a599c0feffba2 -504085f8ea3c1c -a129cf508dda80 -10e7e5a3d884c80 -f9d63273a50200 ae8957c17499 e5c5a9a7f30d98 121f96332567880
-e2cafbc51b5de -1ff15b43101a0a -4cea5468057de0 -ad33c3c8fb08d0 -119a3efc3850b60 -e70485f1af7700 12406fe92830d ec4806cd0a6430
-3c8f5ab39cdb1 -a0eb5fc2603b2 -1c730fb3ce03c9 -4c8cec1468d4c8 -b7d4cbe7ba9c40 -12379145333fa50 -ebff81f62fc250 -3a5e39a6f84d
-462020e1d2c3f -c4416120f99c1 4a27c9e485e89c 747af70f5eada0 4c48baa6cf2918 1f493a3ded4ca1 af21aaf33cdf8 35ce105c060d7
-9c2c6654bc8e7 -32c912415ab460 6a211fbc1eb9dc d8f747495e1b08 9f31d93289dd38 48c8bd9af29078 1db42d1487136a 9f0a1273f335c
-1acde003acb1d7 -add698ecf72110 -2569340b94def8 e60e4cfbe588f0 11425aee5743fe0 a71401702fc490 4d5182afda2d88 1bdf81695da1cd
-1993cd345428f8 -de3dbc3d9ad728 -fd0af62f6ddf50 -efbc9669be780 f38e7d3c1a95c0 1140a7e61242080 b0ea0067423888 4eb51137f33f78
-fe63db2c0293f -a3628e2233ce68 -1206acd78dbca10 -f5e7b0e222fe10 9a1fba0fc1e10 f81f9ab1292330 116360663208e60 b85ecc67ba3618
-7236f7035cf58 -4c0524fd0a9778 -ae7d8808ac7090 -11808d5dc9b1dc0 -fa4054dca91000 1df3212cb0500 e5c27565597138 1229ef0133d55a0
-27003bd72e388 -1e04c5cd4a47d2 -4ca339d15c5734 -acaddec7f0ba40 -11a6aa3622fb730 -e54ab026029338 -2203cee4de038 ebf4eca4d5a3c0
-aaaabe2a1086 -915ce6ffaa5ca -19d22e408c48af -4c8d7a95d1f480 -ba09d40e09a580 -1212fa0ddf7f850 -eb669c6dae8cf8 1a8c0fc00422b
0 18b58af4b48242 72e4c8dbd5e804 7c1bd26f4d1400 4f67d21ffcd070 2093f2060115fe b5057f2c1d73e 328464b94d421
0 ae47a688360820 e8558e47f544b8 a4d3cc5118f7c0 4a55f0136651b0 1e28a2a43a0488 9f2ff4ba89110
0 ebf927f8271288 115af02c127a890 a8a1dbbb245448 4bde10a24ae254 1bc017c5846e54
0 ee66bcf9be2a18 117b40ecc1e31f0 af41d0d86da340 4ec1374a6aa40c
0 fa344e6c1b23e8 1181cc75eab4dc0 ba613e908669e0
0 e95bc5d38ce300 124ffad16100130
0 ec04e86298e8c8
0
cf652f83f70 172c0d62b52436 72a8c5e2e8f00c 804864df53d618 4f7eef20879bfc 20a4c560e10ca4 b7c37b19c5fb8 364549f3fd613
-19bce90ce4aec2 -27153c96b23cb ab330ef2a53410 ef7e76249e0350 a4dac0bba60470 4aa0ed21827c2c 1e68c75f59195d a13ce0eccf9a6
-72cd0e51ecfda8 -afe7aca218c040 -c3187b9dcdb9a e80608aed708b8 116947637ba25a0 a88d38f0ee0d48 4c5cbf99cde7e0 1bf39425704eaf
-7a3c4a7e248088 -e73c3046586380 -f080b4a7e3e1d8 -f090e3ee0f6b4 f05729a707cb48 116281b98cbc320 af69bcb0ad62c0 4eea42ece1f558
-4ef819463b73b8 -a466c2b083c6b0 -1116fc9d6244410 -f8ac76a3554f48 47ba76ae0261 f8aa000f125570 1175c8a9a8b2670 b9f6b6b4773180
-20d21011537ce0 -4b34deb9562bf8 -a2485e777a6500 -11415e1652613d0 -fb29ad91c3f9c8 466d4924a83d e8612cc4436d08 1242f6809d3d7e0
-bc79056f6908e -1f2f1abcb90876 -4a74e6116e05cc -a98a3523d334c0 -11809145e80bf90 -e834236d8441f0 -2fe5e8cc69b8 ebf5a98df13710
-337f4dd9ec632 -a43364cb88c93 -1c7c96a072fffa -4cc2775e623a68 -b9cdd65e77bc40 -1241f834d4b3cd0 -eb55546ac06918 c2e2bb851f4f
22b5d76e213c651 1d6fb5538189244 14be71c81f38430 d7893c8707d728 6b25ad76150ac0 27a265230d76dc d6e78ac46e3a9 37e3b7748148d
10901a2f6d1f050 ef7ccc16945072 115c3251289e570 119bd4b387164e0 a6a9489ab10700 4dd7169223e32c 1f48895b66d01e 99aff85877946
-7c1a39a319beac -c17c7187d9a440 -1f929f802a76c6 e06f866bf2ff70 102dce51f9e0ef0 a895267c42b500 4e17475182eddc 1b06c947f8f959
-6bf1f308155ea8 -f075264ff281d0 -fad2dfa9b15fe0 -ece8f10810dc4 ebdfa936199048 114076f9098c550 b25570a535c9d0 4de3c6d7938208
-4ee844bd3ae5a4 -ac15f49c0ca188 -11307ce8b5fb5d0 -ed0b2b3bf6aab0 8a444038d61b7 f8260fd8d97a90 118bc9b8d8155e0 b8d6cf25fa4df8
-1d9930da4d66b4 -4ae86f314a721c -a770ae624550c0 -115ff051565cae0 -fbb8fa7fcadcb8 225180f61b5e4 e79d1261d395d8 12418223486d700
-ab042198278ec -1fa410ed1f6cb3 -4eaa5d0983e874 -aedebd475a7e50 -11b172115f7ded0 -e57657bd011db0 -230d1fadecb6a ec77382f152c20
-3023e6bd0c4dd -97887f175ea94 -1a69732df827a3 -4c11c8f99bcdbc -ba7667f8e91478 -1227d4e02419b80 -ec3afb49faaf90 18debc86307a1
18595a6cad86710 1c0fdf01fe15bfc 14d0653d31b0ed0 d71229f1c1f330 6ac774f1fd5264 26d8d42590dbae dae7c68781d8a 365570f42a1b3
b316ed11fcd842 e2cb823667d211 11e80f57f8441f0 1119a380b304fd0 acef1cc2f98ba0 4baf20a3af58d0 1f3edb097d0d11 973e2ad3fa7c2
-9145fb698da1d8 -c4985162694c90 -19afb07bab8758 dc211af7b29878 10cbec1a3089230 a5b3a98e6659a0 4d570df038d758 1b8f299f98a6df
-8f19fadf2d5b78 -ef1a5fec63b7b8 -f4211bb5b2f6b8 -342b59d0d1034 e9f478c6b47e60 113cb823f5ef5e0 b105d491b7fb18 4f8b2b25a1ced0
-613e984ce524f4 -ab16bb654f6830 -10bffd1f56b6a00 -e47f7892fe5e38 16b25aa20a7f1 fb1a2761696508 11a4f3c091f7980 babf04449bc930
-26876394f2b060 -4cb2f7fcc931c0 -a6e3089d154df8 -119891fcdd77c20 -fc5518dfc51aa0 2f8441c7b2bc7 ea6e669d5177e8 124aae9a2713410
-db9342575fb7e -1f8a36a0310c33 -4f3241b3b97324 -b298b6a3fcf630 -118ba9f252c1970 -e9e66cf2c18498 -12f3b149048e7 eb809fbf61e940
-3916f3c4b7b3c -98d569e48c1a4 -1b4683471b3f17 -4df42657cf9e20 -b93025fcd39d00 -1257982bc4e3fb0 -ec8950eac03738 -2e4627a94cd7
184833767e77920 1bc4463ff172773 15090ade2cfc9e0 d7014337610938 6a8f1418643804 272ee6dc432bee ddb9c8acdef72 39407aef7db1e
b401880304e1a4 de56b7a93972eb 11ba8d9adc13a20 116cd801715a790 abe98f3522a2b0 4c70e833288e64 1f4dc02c6eb7aa 989f23ef356ee
-910b60073c88e0 -c56e238f902c48 -24ad03866cbf48 d901c3f6509108 10cea53c55c35e0 a616b65c209718 4d83f2f9c98424 1bb492a91bf849
-8c3a7882a08d98 -edbd5fd7fa3e50 -f8a9afaf4a7018 -1360eadc7c14fb ec72925d6fbb10 11221260b408910 b124c482771da8 4f9e7199c86fe0
-603b76c8707a48 -a98841f5e10498 -10821c8d2793ea0 -ed4039c38c2c40 1ed96befc99da f93b714962cdc8 119acd1fefb1e60 ba42d622694fb0
-270df7e45850c4 -4d7ad86c3f2b50 -a187e400e50758 -114eb709a91d280 -fdb28397faf618 324a71b2b6f15 e971795e76e748 123d6c5f0577580
-e1dbd8e4e9674 -20708ccffa8706 -4dac120b5f1c0c -ad15d15011bc70 -118da273a3882c0 -e89cbd05de14f8 -16b28627a8e1b eb72ba6f89edc8
-395734698bbed -9dbb3c747471d -1c032fa5f7daf2 -4c186a49f8f4ac -b8b098bd428018 -1246daefb5752a0 -ebdb6602244808 9840bfad9943
-49702b3a45ddf64 -15e481c81fe2c6a 6d0ba8fd2c7904 9132637c9ae0e8 556db0b06cbfd0 26dbaccc436552 dce50536e8de9 3b354c172abff
-4de4c6c3ceb989c -1789f6ba86d1620 b3756698b97f60 f935daa74452c8 9d70b8cc6232c0 4d9f0acd85f528 1fe7e3121b870e 9fe6c8f263246
-28fda8b49efe120 -1350613434aa460 312c655ec2fc6c 100e875b23fa3a0 106c6f486c070d0 a6f354ca294b50 4fdef89a3b25c8 1bbd48baa840d8
-12f094a8c736d60 -114f2475338ace0 -cdb14bea84d260 af419090c5022 e5895ecf278f70 113c2e8e27b25c0 b4a1853e9de150 4e4d73977db39c
-6a0bc93ca0b038 -ae4273b1db3338 -10c932d977f8a60 -f1b7cc94ab1fc8 1266edbd8059f f8306652c1ada8 119b211c81f4370 b7e833bf0c49e8
-1d0b21f74c0b22 -4a05093bb6b194 -a81ddc8be8e6a8 -119ba2722388060 -fc451938981c58 -2e36de4e0612a e6d15391ff6118 1238780297d8770
-8e5b2aaeafbd6 -1edf1ea2968032 -4c65bfea0c0a78 -ab1306fda6a808 -118c195dee8ecf0 -e6c736a86d8490 -d4a312b894d6 ece81a8ed3f168
-1e8589a2c2d6e -a239b7d4d5988 -1a1220d5c9f3a8 -4a99fad242c658 -bb95c2d347b068 -120f608b56ffd50 -e9d75cb3be4940 237733cd98a0d
-1818049540ca405 -a82c5de473226d 98639e98d13e00 a0449dfd23d228 60e00678cc19e0 26cb1b53bd94ca dc22145b007c0 3bfe987c3a888
-1bf60cac1ea70cd -d77c61efb80a0f c90be3b0530aa0 1037bc7c58b8640 aa33b0b28096f0 4d097491fe6b94 1fa6d8082b50f3 996dc75a77d32
-14ae9ca53341f60 -1187af314228c70 ff4e1dec6678d fa2b92ba923670 10b58e715426890 a72021f77cd888 4f7bb637d4306c 1b6506bc49e008
-d47eb7455973a8 -10cf5e0ff9695a0 -e2982605600320 -66860ad4b4c0a e50d05f31b2988 118711e28d565f0 b28de1d0367fc0 4e17f9c8d45c40
-699d95a9fb8544 -ab256f09e743b0 -108699945991d60 -f288f3bf99f838 -1c9e944109940 fb1c36f623ff88 117dfdadab717f0 b8b9e564b2a888
-277babbb40dc24 -4c9eb408236ee0 -a00e08b9f2a238 -10feb9ae2cbc850 -fc3c9e6dc67838 -28969f5299e4b e8eeb20f05c4d8 1249474a5603d30
-e1c70131a39dc -20440e9aa676d4 -4be7b8bdef10ec -ab1ae8a0588f60 -11a29ec1ca370d0 -e934ba44f84270 107284d5c67df ec6f7506899ab8
-37214667a38a2 -9e1fddc4ea464 -1c3bd665723f7f -4d8a35311930cc -ba1f7fc1161c88 -123c154c9611010 -eac8aad5a7deb0 f13eb67bdd10
-81a27d2816feb9 5ab1939daf1da2 ed0a9e56429168 bc9f6213e79d20 651e3f6aaa1eac 29d6b775d146b0 dcf1077073f08 3e0572b3767bd
-119cdde7a4d489f -12bd954d11bc0a fd7feb23794e28 11098e1cff296e0 a61909b91884c8 4f703a1236ae28 1f0781ce4e96e5 9d0e21e2cf07d
-144661914eae9f0 -ff6054e5d98f68 514e7ff369554 ef31db251533e0 10565b1d47c1340 a5fe258b7c2610 4eab6740a0e74c 1bf106d7b98252
-c1fbd9d9e30e00 -106f262eace9380 -ea67a68f055310 -8f1d69ca9885c eefc15354dee68 111a907c6bf94c0 b315fba44bc540 4e76fc06996db4
-619280a4a94368 -af7e3a0b00cce8 -110b92b0a6dea70 -eff1f379ea2c60 78704baf4bbc6 f766cb88a0d848 118dd65de3f59f0 b7eaf45a523f20
-22c1d9016c5d84 -4caacafd8602f4 -a625133344ac18 -11479ba572a9bd0 -fce860e7d81090 2897e80212f4 e748a29d52e4b8 123ace8629a5fd0
-bd1270be38ac2 -1f02db13ecb07b -4c822aae9e6240 -ad70f9356af818 -11a7cf75e85f9f0 -e59623bbda4510 -1b2eb83fb4b9a ec99573982c6d0
-35a2cb132127b -98bd13c6b732e -1a7f62816c10ac -4ce55c3de6f664 -ba9ff872889e68 -1221bf1903e14e0 -ebc4a3fc083b60 1b75abdb8c3a0
0 6fac868fce0f61 f04cfd9b43a410 b69a03a3c2b0b0 6954a255739e4c 28bd0caf14c84c dcf2168fe75b2 3c1e79f65d43d
0 fbfc997d323478 105df86d37e00d0 addc538fffce80 4d7982c76efa4c 1f35009b9cbb80 998ef57fa3f20
0 e90e5b25b52078 10c085fa76ba6c0 a5a80dd9ba97c0 4dec6387fd6a30 1b76b6f7423009
0 e8a12be5c7ed58 11638b9b5d0b860 b1add2395c0b28 4ed90b25f31490
0 fcab893fa79e98 1193e1a19891fd0 b932fde2194980
0 ea0fa207a967d8 124a8e2e24b1cb0
0 ebf4d189773010
0
-8965627685b9 70f2bb206d2b75 f2d45ac8c9d178 c02ce36a7471a8 68a322fce04c38 290dd0d94cce3a e0ce69c285c67 3bfededa6011e
-7282b5700f7900 1deaf589a9807 fa0f280493fa30 113bd104e54cd50 ac7be1a7d05c48 4e119d3a127538 1f60ee43a49274 9905043c4dac2
-f05cc464982690 -fa387a23ae1be8 -ae62ce127ee48 eb42a6707f4d78 10b6248448e1110 a609d00940ea38 4e312706cc1028 1ba737421257f4
-b41ddbe60d9070 -1032006e76e2d50 -ee982ea9be3988 -dcfb48935fd9a ea9cdfbcd3d768 114ad1b7fbccdf0 b1e1f6f90389f0 4f09b092e2e244
-685976893c2914 -ac3df270262510 -107e08b77b2c2c0 -f13a672095fd68 7c0bba84f675 fae9f1548d0e38 118a8be19363d30 b8b0d9900b8f70
-292c726f089494 -4e13d23bb7427c -a03266a01189a8 -1117c62b2d7a0e0 -fe0e120d2d4e98 4c86c364cc9b e91a4e977d7318 123b91ee8be83e0
-e683e1fa616b8 -2030e43af98cc6 -4c506eb0702ea4 -ac062bad5e8ac0 -11967aea6fe6f70 -e8c45c9df05f50 -3cd819d382d0 ebd0b3c3342090
-3e0bf2fccd78e -a07c1cab7832b -1c11f9d2e41936 -4d097b9b5c67d4 -b8c28d8a010e90 -123ac12e93b1010 -eb46aca69176c0 bf1eb9489f6a
0 917dab2b2337c 15a75a37c410bd 1539f985167dd1 d636ba8db582c 68f634d1f8ee3 2757092efad02 6e6c39b1cb48
0 85a8715d4ea1c8 c6f6df968e74e0 94d23c689b0a80 4b475c362d2788 1f63b9083ef722 99cafd8436c96
0 e6ab48871a2430 115cbf83ae21050 acaf872193a5f8 4e926c27dc8744 1afbf76d17f708
0 f74037a66e2cc8 112dc6a4a891910 ace79e35830ae0 4bb79dc5d7a474
0 f70a439f37e7b8 11961a134c013c0 b8f2926b175548
0 e38c8c12e54908 1214e89ed29fa60
0 ec57ffc5520660
0
6ea1b30ecc85d 8a3f86451dac4 1acafc88c21a33 1aa51e6f7017d9 100809da37432d 748087d502ee2 2769799b603b0 bbb3a7429dc3
82a4ea1483591 314a7d7110d214 aa84db84068f08 e25b3befb6daf8 a31876f4c4eac0 4c549d18ecd158 1e4800cee5cf09 9538ecfb3a572
-4ac7d45e81cb1c -6a923f0ae083b4 17b61ea130a2de faf4d2ae84c190 120841814e29fc0 ae149074d52298 4d1c38b6f3ed98 1a0b2d7dca10a1
-726134a5875f40 -d95b7219155bc8 -ee2d9d46c4a140 -6321dac64236 f747ea3c9ee710 1166c49367edc90 acc543fc6198c0 4c9a027dd54398
-4c2b8626babf7c -9f52243a815278 -11013e3642ee970 -fcfacb99c74408 -9dd80b893fb7e f8ca406c069a80 1198cbf55050080 b9797a36eada48
-1feca887e88c1c -49ae2d6c944d40 -a0a9a6db840488 -1103dbdf1a19fc0 -f8f766d1e7e810 -17c79e0ea7847 e450f3a3b6dba0 1204b608f672600
-b8963123f099a -1ebbe5bdaee6f0 -4bb7243939696c -ab7b7e63a4dcb8 -1161e55daed7a90 -e4ae5879bdeda0 1ee5886894f54 eb4b5d57d61b40
-39831d594c48a -a7742b016307c -1c9dd4cc5a7272 -4cfea2c0108190 -b7ec7326fff3d8 -121d643dc4e1b10 -eb47e0475f4878 -e92b5632e44b
6cc863d6c5c4a7f 52a421fdccbe360 29eafc781fe8160 122c5dc23a8d180 779c00bc45e6d4 1d35793fdbe0e4 8b7df0580075b 200f9f015a143
22785af9371ba3d 198657fe11f89c3 1376e0aa0beb320 11649a18925c890 a9b0eeb72efe58 4c3b0eacbef918 1fa18ec269a8f6 9c65e7bcfdc12
-35ffa331e0c298 -a6da9e4badbbf0 -36de14e26db308 d0242f076fb178 106da295e5ead50 a9a304615efca0 4c300f96d32734 19a683d841a7a2
-678e52aa593884 -f594388884af58 -105c21ead567550 -17ae4f8c0bfaac f9790500e85550 1160d78128b9a50 aaa06b18914048 4a829ce6490984
-3d443574ad9f5c -9e1b898d9a45b0 -10db5067e91bef0 -efc87b76065230 40203c7fd6e1d f8c94f02fcce50 119d09eddf61430 b9f12665e2cf70
-1d72d3307b0931 -4d0bc814784794 -a79c996c2ce840 -10fd0972275d750 -f4bc607cc49788 f08adc361c05 e2f5669fe5a770 120cfdb5d402000
-ad9885a43b474 -1fa634531dc27f -4eec651384cc94 -b1eea609cbd500 -11b4b3c284b7320 -e3763cdc02abc0 -16429286e5b0c eb4d578c121c08
-343e60dab6bed -9dd491bc37b64 -1ab40ca4103a83 -4ce764953d9aa4 -b9970182d525d0 -11fa6d1849fa120 -ebf697879d9ef8 -36007357cd72
4979fc0a7e8c8ac 4d146aea56b7e56 29a9d3f23ea5020 120adf12873be60 6bcd0a9843b3d8 1d4130f8c204b2 92e3a999f1d66 20e6217727846
160a00543c11f54 172bfea12f32bc0 133df03890fcf50 11352767d190ca0 ae25b00a117460 4a88cfd3426b68 1f067707f732a2 a2944f81b26cf
-6b27e906cc6ec8 -b6bcac98821f60 -3dd245d700a150 c80964b2b6d590 10d0409e3b3fa30 a80df6f59841d8 4c71ecdba05d6c 1a3b2a980b3641
-8e303c2a98bf20 -f7e115763f61d8 -105c5b857fb3650 -1bf0219f35edd2 f456ebd9f12e28 117f0ddcd465880 ab2e88e1f9e028 4afdfb62ff3ac0
-549cf9e29ae9d0 -9c84649f19eac0 -102a5c4ef538b00 -ee25c9c994bff0 -fe0d27771ad0 fa479e001e4100 11801ddba05d670 bb4d00ef249540
-2772f65de638de -4eca371c37a170 -a1cd75ddbd4278 -10f183c8e12a540 -f9bb44dba6a1d8 2e65166c18e6a e5c0969fc375b0 12032066b1ba2a0
-e3f68b0bb9c8a -20e0b4a2837cd0 -4e422823d34d08 -aef0acb0f80b20 -119e60f8ebdbff0 -e58b784ba01c40 8e6d43074308 e9c5bf4498e700
-3c7e3d2322f28 -a509d28224664 -1c6d7074d49fba -4c691cad766eec -b75d48591cc920 -1227d1d2275fa50 -ec3b6a81d37d30 -172803c7f1f98
-224f3e348d881ed -f8ab8267083ade 8887959dfec588 83b8fddc765120 4de3e7bafd276c 1de8093bbbc72f ae1a1a5b3c3ed 326e18eb19074
-1d47b12a0199624 -e1dd5772c4da61 c4df9df49142f8 104ab6f5848e570 aa6ab8b3f49c00 4b9630d7aece28 1ff5aa54c7d984 99a0bcbaac4a6
-148bcca31f29150 -11049278a2b0980 175c88843d80a6 ffd5107279b620 11211b9a85f2b00 a7e8d641a859f0 4f098a5b2baf94 1a8114b1244144
-d4478747708e10 -115e7940fb84440 -e6eb8aeed62338 43929ba61fcf2 ed8d6db6523988 115194939663890 aee0752d3321c0 4c2ed58ed0fbcc
-69c0522f689d04 -a42b427e5d4330 -fd871361367e18 -f3944374f16670 -95304824f009a fa9f96ec991ac0 11a2a9039b385d0 b9fa8c7a59fd00
-2837f7e199e0c8 -4e8a478c14f59c -a2f309c78f7728 -110610723753270 -f95dc73cfb2908 -1b9d5fa3a01e3 e4761f26c70268 121a5f8703ab7a0
-e1ce8c2e80c57 -2077c62ce1219a -4c823da7f8c364 -ac99f6247afc20 -11893fb3eee2af0 -e676b7b7787958 200f626e64af5 ec250cce3b8018
-38a5644de875c -a0c51d4fac66e -1bc63670e2dd7b -4bf66316a5d00c -b837a2c161fa58 -12336b351a7e430 -ebc08138d73698 -c98001772265
0 fca03d89bf11e6 13e1c075c461830 c4539ba1263268 5fed62e53e5350 234aec53f7723e bfe38938c837f 375116b9349db
0 100296e8b258750 111ae93da46d290 a7a349a2e4cad8 4e545a462c59f8 1f47fba3f058ab 9dcbe50b8565f
0 ef3759441ff578 10a76b58dbb1a40 a6ced2f7842e20 4d192f0eb04358 1abba3939439b0
0 f6bd2db415c1d8 1112687af72e2c0 ae8e9076e68e90 4c293d655ade88
0 f62048b2f8b770 11a5fc98d490c60 b9b491e494c870
0 e2d69686a82690 120c1147d6586b0
0 ec1ab5cb506af0
0
82bb85bcde1de6 11820087d444c2b 14b1c54f33f4060 c9b86ddebdb6d8 61810feae64498 22f99f90a633ce c0cb36e34810e 371339ef473d5
-5d594da5d3d977 1639a2fa121c6f fe6dd21e273060 113bdfa470e0950 ae4e7f63d696d8 4d53e1b651bb50 1f2fa3c99fe7ab 999d2d21839aa
-ed16a512f7d748 -fb7011fff7d0d8 -11c271f9954d8b ec0a2e2d0eaf38 11046d17b6c5200 a66752c1dce408 4cb667bff113c0 1aa90aa123183a
-b9810cfa16ac88 -10ddbcc0f05cd30 -f4966292ad1528 -4d6ea3c7d668d f1ed0f14b3a778 11314f8801dc3c0 ad99a7f576e8e8 4d0ecabaf190dc
-6450d284faa0fc -a4a9e400ac1238 -100e86db70934e0 -f715a45c8cf598 -74c13324bb787 fb143e19650528 119d93edba54eb0 ba22b8eaa3f050
-2a5ace373cc3c4 -5036512c843210 -a0da240f4080c0 -10d38e2e0fa8ae0 -f8d8c642fdc708 22fbc61f5bf2 e4a00347c43ba8 12139ba36849fe0
-e4a3bf9da6c66 -200d2a8e0ef3ca -4d12daa370ba48 -ad701ca4d118e8 -1190e5d86c60cf0 -e5fce87bb41a00 1738badd13ded eba7bc86496b68
-3e94b92192ba4 -a323aa6ab35b4 -1c8b88f7ab589e -4ca73295f00ddc -b7683c4b08e798 -122a36457caca20 -ebe3be34075c60 -f23af5c38e39
0 177c405103d7db 72814958151270 7c594104fd9a1c 4eab4846d07838 21215e76b0d338 bfc30c42c18c5 364b9788e4e2d
0 ad4a8d65060718 eff60d77633368 a40014b1e00e38 4bc08d9cb1582c 1f8f6ebcd4e414 a75a0dff908ea
0 edffe3da602360 111da3f95294400 a2568b8abc87d8 4b00d0b01decb4 1c99a62754cfdf
0 fa917874a33f58 112b3d83f8a1960 a9c83ac8772b18 4cdc2c7d40b484
0 f9c9b7a4077090 1174c5df79e6eb0 b9551637079a80
0 e73b269db46578 12344de5c2d6c80
0 eb3fe64178ec70
0
182b5336af665c0 1b94d6bcc054caa 14edb61b4321ee0 d47e0b57d9d270 697c75eb8f8390 27e5c76e5c6c7c e44fb2ac607ce 39687ea76946a
a6b3f20f422017 d4a2c4c846c413 115394f2236fb20 112d0340e039030 a9f30ba46a7ba8 4d6c7daf6bbb00 2062dc976e617e 9efc6593a2f93
-983ea7ea38edc0 -ca210404b9c220 -1a8cb2d72ea5e8 dff3546b5e45e0 1083e4f72bbf8e0 a0977f24cfaf58 4c179a8b496b7c 1c515925f610da
-9cc3227d05c1f8 -1022f479e623a20 -1003e6317698570 -983d965df448c f547524feb5c18 10e5b4fd4ab9dd0 ab5272fd8c1108 4db8c5490f63ec
-5ff04a8da39b74 -a8dc0119cc0f48 -107403afd1e7460 -ed9ff180a6c110 26944df3b8a63 fa4c19ee830ed8 1198aa8fac32d70 b9abd4d6afd838
-273f590088c7d6 -4dbe710bc89380 -a1bdad718cdb68 -113ea15016d75d0 -fc7332a31665f8 29df2c4045110 e83351f5800ea0 122e507cc069130
-e4bfab1bd6a63 -20a64f1c9d6912 -4df4af9092c2dc -ad1e767a440db8 -11803e1278080e0 -e7ab00a8665588 -149f4b3bb5fe9 eaaef2fac7fee0
-3b974bb07f9e8 -9eb78bbd84b2e -1c1819ad950f2a -4c4697e09602d8 -b83a64a14c8b98 -12383803cf8ab10 -ebbf732c54e040 -2f0ce6c56146
0 73c3b7f08de577 f2b606c4486db8 bd51a491e6b890 67d90dfd054430 2958a3cedc8186 ea2e302d83389 3eb0e8bb904c4
0 f8e1b6a9bcdf50 110f24aa5193c60 aafc6b9b70e9e0 4e91df612e0a04 205e0c675e852a a016a146851a0
0 f1bc85673c8740 10729ecc38088d0 a0b6fa7e066c60 4c80f3de8557ec 1c572c0d61f35a
0 f33dcd8c3fdef0 110176a02be1990 ac30b56e7f2770 4d4d77b4d4f3e4
0 fc222da59af900 118bdc35bc49910 b835b89fc11dc8
0 e7c4c94d858f40 122ac1122b352a0
0 eb1f486fb43568
0
"""

EXTRA = """
-12a05f200 198ee8142f5 -2c19799615d -f855c2be49 -13aa18f3cf3 -1b8c3e0c9de -40c43e085b3 -4be5addd199
-4537b4b6b68 67c87c9686e 2eae66ce077 -ef22e17529 -bf6ffd3453 -40deda8734f -4f0fda88323 55c5eceba3f
3d4ce54cad1 2b12c0a3c56e 28e3e5003d8a -71162859b15 -73fa555d308 107af227596f 11bb8f20972d 1c4e7a9baed
15c536ea0ea 54f48b0e004e 60f25731850c 53050c1f450 8112b49b7a7 15c51611cf98 19bc4709b30e 0
-90f6609f63a -122b7092e890 162489a03c6c 1630deb335e9 b983183ebe4 143aa12deb85 14fca39ad613 15ef58b650bb
1312b9c397ac 184593b3cf2 7a8648ae3fe 7e55466bc44 137baabf9a01 1e69c301edf2 -3a3ce0d7eb1 15f9a339edab
156d16cf0aec d4ec96de661 bae02670071 9fdcee12c85 98bf415de82 -2ba0b9db00 -2304c2391c7 b71ce7b45cf
a0ceaba9786 -adaddb2e7b -211e24892be -1dd71b2271c c15eaa2cad 0 0 0
-cc5083792f8 0 2980d891658 5ab6c139641 -183d8b2ccc8 636ea1b5ea0 0 c932f8d7458
6522ac65a37 16d3d24e91b0 16b897059c48 0 2c173a828284 30bf9a62266b 10156b974d30 1c8b2ae5ce29
-be1452ef38 0 -3d889ad9ba5 -749d0319e99 6d23ad5f8000 6a3ffb8f26bd d4d22699160 f96c4cce536
-9f6178251 -1be7b06e974 0 0 0 c5a70859d22 c421aca9fca 23cbddf9aa58
28c8bc7ad7b2 0 0 1df2de0be2cb 2de35ddd819 42c0742f028 604ad8b6e9a 84f05d79786
0 20bfc040ed6 eec4957d84 12536b5271e 0 542dda6b0d9 77c037cb258 -eb2a1e25b2
e96bf3a2ae6 d1f669fcede -5447744e46 -74b4739616 bea4d039ed 1be430abf71 0 0
0 0 0 0 0 0 0 -39099a54fef
-d918ee085b9 -1093347c7e9e -1514ea2ea1d4 0 -78343984dc1 0 14389a46000b 294756e6c028
-4196e306a6b 0 -11acc4d98d60 1f9e40dc3bc -206395d8c10 5f438843473 7d1877ae00b -19bdf9fe36c
0 0 0 0 -2e7144a251eb a6c269b8c82 -bfb06eb2d2 -16e6f96e26a1
-c2ffed42e94 -15454aed8d15 18ee303ee278 e6977371cf2 0 160c1567f25c -a6b9c3e44e5 0
-bee774b7d77 0 1817eb9faf5c 1d350f89af80 -3fea365ec54 -ec12bba24e 0 4710ab38c9a
21b477e5eed -5c4cb17a91f -68e0606e977 0 0 0 0 0
-10d7e55ec754 -a3c17fbeaae 0 -2f186068867 -bfea0b2360a 1fa46168db75 1e9d6574a5e9 0
-13a5f4acfcd4 0 42269f1eb85 2c54debd1b4 16cd79140d80 -59e1f8997c9 116f5522fa8c eb76fd1a930
2aaa2aa6454 2441acef488 93704c02165 bd48f8829af 0 0 0 -c94e718e585
-f5b9a7f3354 -19232e486420 -100acefe5bbe 10ea73fe0ed4 0 -47b400a9501 -a6736e4e1df -d2af43fd683
0 0 0 -9369ed9ec25 52b672a3b01 46d8ba3037e 633114127f -659ddac935
-14f072fa48c ece37f401b -3d8d566443d -3a444a7ba24 0 0 0 0
0 0 0 0 0 0 0 2e29f15adaa0
0 0 0 0 0 0 0 0
0 0 c4b31cbfc14 -2045de29bc3f 0 0 0 0
-4d85201a853b 0 -5ab2a4941ea 0 -4761c6e0653f -6bacedd4bd19 -183485a2829e 0
-1d72214487d 0 0 -7fa863a32c4 5b45aec97c8 0 0 -786c9ca6eb
0 0 0 0 0 0 0 -22024728d3a
-78f4fd05ead -a089889500c -c3f2f127bc1 0 0 1447e1826afc -293639377e4 -9a293e2668
-9263e5a6883 0 0 0 56bf572bd92d 6d23ad5f8000 -62ee298d534e 0
-3aef8bf1ba6 0 0 -46cb74e63069 0 -1690946def8a -7b20e5fe86b -9fd757f072a
0 -3447ba0e650 0 0 0 -135219d67cc0 -7cf8c3fc6aa 42cee1e5b47
-15a3cf9d8c9e -1235083046ed 0 0 0 0 0 0
0 0 0 0 0 0 0 6674083e648
-1dbd7ca9a2a0 -fd968d8d561 145936d091bc -ae63ab8db2b 0 0 0 0
1116fe6ad392 12f7cb994ca4 0 62b0ba0cddc -41df086a22a e746bcbbd36 0 0
-25ad87d25524 -51425608622 -bcb50d88c4a -2c9cc3f4d83 -6c13d8b8541 -9124f314fd -272e42a7b6d 0
0 0 0 0 -172683aa38d6 -33a140707a54 -129bac63f306 0
42f8cdc9afbc 1368508a1a4f 1efc36f2fddd -da5427a047c -738494f6cc7 204be8ec172 11eb48096ba0 13a276331b84
0 0 0 0 -4ed5302993a -4e0847d617c6 -882960145f5 -15e73ef02397
0 0 -421e8d8cc79 -b41e6d49cb 0 721b80467de 443659773c1 -ee38f24f91
0 0 0 0 0 0 0 2619e145374
2d6b499e0131 0 4ffcc39afd9 0 6d23ad5f8000 0 99560d5ca60 3bfa60379d44
20b45dbd825e 0 0 0 107b15138b5e 23803153068f 2de077da95b6 0
0 0 44508c8bb03 -2abea780d37 -60950dcb9b7 0 0 0
0 0 0 754d8eec9e4 150da8b06879 e042af570e 0 43f4a594737a
17c9118e6e69 0 1999bb3b5e9 147d563f50a7 18649d96dc38 377da07f2c0c 0 0
ba63736f2b9 16576d5e3dd 87345453eb9 882ee81a8a8 -3a2443b6a5f -21c3b0bbebb 0 0
0 0 0 0 e3680f20652 0 -bb67b34e788 d7e06818f37
0 0 -136be7218265 0 0 0 0 2b3282521611
b03ea7c578 92927891b67 90c74e5e846 0 0 139bed918bb6 27df9364fe6a 0
2b1a1a6be602 4ce61c95c8d 0 7b81d93c59e 0 -1a97fe7131fd 0 -4dc2f10716f
0 432423dbf3a -2599b89a24f -4e1d64d2f85 0 0 0 0
0 0 0 0 0 -64f55b485441 0 0
1867f290a26 0 ea957ae7616 0 0 5bc5fd9e59c3 0 edb53d0fb14
0 -1269ecd3ff54 0 -571705fe6b7 7b21bb1a459 -217278f4d6b8 0 143770f27144
"""


def tables():
    def rev(i, n):
        return int(format(i, f'0{n}b')[::-1], 2)

    def numbers(table):
        return iter(int(value, 16) for value in table.split())

    def bands(table, n, width):
        values = numbers(table)
        data = [[[next(values) for _ in range(width)] for _ in range(13)] for _ in range(n)]
        if next(values, None) is not None:
            raise ValueError("long band table")
        return data

    def square(table, bits, size, sign):
        # Store the smaller word of each reversal pair. For a palindrome
        # store its upper triangle, including the diagonal.
        values = numbers(table)
        data = [[[0] * size for _ in range(size)] for _ in range(1 << bits)]
        for e in range(1 << bits):
            r = rev(e, bits)
            if r < e:
                continue
            for a in range(size):
                for b in range(a if e == r else 0, size):
                    value = next(values)
                    data[e][a][b] = value
                    data[r][b][a] = sign * value
        if next(values, None) is not None:
            raise ValueError("long square table")
        return data

    values = numbers(EXTRA)
    extra = [0] * 1024
    for e in range(1024):
        r = rev(e, 10)
        if e < r:
            extra[e] = next(values)
            extra[r] = -extra[e]
    if next(values, None) is not None:
        raise ValueError("long scalar table")
    return {
        'K_DATA': bands(K_DATA, 8, 4),
        'Y_DATA': bands(Y_DATA, 16, 9),
        'HEAD': square(HEAD, 5, 7, 1),
        'GAUGE': square(GAUGE, 8, 8, -1),
        'EXTRA': extra,
        'NUM': 172232334379,
        'DEN': 100000000000,
        'A_HEAD': 7,
        'C_GAUGE': 8,
        'M_CONE': 8,
        'R': [279667669041592832, 461254645157835072, 402848853725495936, 401435659322033024,
              365585207817158912, 332687399120562624, 374952209997229184, 364348800000000000,
              326943360000000000, 311393050000000000, 287254120000000000, 285813750000000000,
              286383170000000000, 285688410000000000],
        'R_BASE': [280286380000000000, 461176180000000000, 402844570000000000, 401434440000000000,
              365622040000000000, 332731270000000000, 374959330000000000, 364348800000000000,
              326943360000000000, 311393050000000000, 287254120000000000, 285813750000000000,
              286383170000000000, 285688410000000000],
        'LHEAD': [111821134493219, 141366605906962, 156535272556519, 47748689321202, 71894952284468,
              39993337302682, -19095360107537, -77524773494088, 75197991535715, -58582128537405,
              -90519175977321, 79290805211957, -162918205223411, 76274507271935, 73871944384331],
    }


if __name__ == '__main__':
    upper = verify(tables(), depth=6)
    print(json.dumps({"interval": ["1.5517", str(upper)]}))
