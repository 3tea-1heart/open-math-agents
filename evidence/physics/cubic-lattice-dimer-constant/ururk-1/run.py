# SPDX-License-Identifier: Apache-2.0
# Modified by ururk using Codex (GPT-6) from Cameron-Lyons #331893,
# commit 80224244844d16f4eb937bcba52f0ef779265e48. Changes include
# joint boundary-weight tuning, sparse column updates, storing only
# representative convolution matrices and scaled gate proposals.
"""Ten-layer lower bound for the cubic dimer constant.

Adapted from tanaeem-moosa #326875 (f9c353b3411bb2c118970b8dd02301e822e835b0),
magnusbjorklof #323741 (eb4fdd11c949634288291d039fd965a77439cf2a)
and treybeathard-jpg #299454 (9edea0b54f02a7785eb1f8549faf1e7935b07c90).
See README.md for the earlier Apache-2.0 sources.

Changes by Cameron-Lyons with OpenAI Codex:
- Evaluate the exact numerator on the 2,940 live mask-pair orbits
  using signed 22-bit limbs and integer trace contractions.
- Compute whole convolution blocks with symmetric left factors.
- Use rank 320, a single variational step and less buffer storage.
- Exploit parity in the norm proposal, with residual extrapolation.
"""

import itertools
import json
import math
import os
import sys
import time
from fractions import Fraction as F

os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["OMP_NUM_THREADS"] = "1"
os.environ["VECLIB_MAXIMUM_THREADS"] = "1"
os.environ["MKL_NUM_THREADS"] = "1"
import numpy as np

start = time.monotonic()


def log(*items):
    import resource
    print(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss, round(time.monotonic() - start, 2), *items, file=sys.stderr, flush=True)


MONO = F(178, 1024)
PLANAR = F(1195, 1024)
HEIGHT = 10
N = 1 << HEIGHT
FULL = N - 1
ENDS = (1 << (HEIGHT - 1)) + 1


def require(condition):
    if not condition:
        raise ArithmeticError("certificate check failed")


def filling(mask):
    """Exact weights of coverings internal to one z column."""
    if not mask:
        return F(1)
    first = mask & -mask
    rest = mask ^ first
    result = MONO * filling(rest) if first & ENDS else F(0)
    if rest & (2 * first):
        result += filling(rest ^ (2 * first))
    return result


FILL = [filling(i) for i in range(N)]
DEG = [(i & ENDS).bit_count() for i in range(N)]
REV = np.array([int(f"{i:0{HEIGHT}b}"[::-1], 2) for i in range(N)], dtype=np.int64)
HALF_MASKS = [s for s in range(N) if s <= REV[s]]
REV_PAIRS = [(s, int(REV[s])) for s in HALF_MASKS if s < REV[s]]
SUBSETS = [np.array([i for i in range(N) if i & s == i]) for s in range(N)]


def fill_reversed_inplace(arr, parity):
    """Fill arr[REV[s]] = arr[s] * parity in small tiles (low memory)."""
    for start_i in range(0, len(REV_PAIRS), 64):
        chunk = REV_PAIRS[start_i : start_i + 64]
        src = [s for s, _ in chunk]
        dst = [rs for _, rs in chunk]
        arr[dst] = arr[src] * parity


def enforce_peq_inplace(arr, sl, sr):
    """Replace arr by 0.5 * (arr + P_l arr[REV] P_r) in small tiles."""
    half = arr.dtype.type(0.5)
    parity = (sl[:, None] * sr[None, :]).astype(arr.dtype)
    for start_i in range(0, len(REV_PAIRS), 32):
        chunk = REV_PAIRS[start_i : start_i + 32]
        src = [s for s, _ in chunk]
        dst = [rs for _, rs in chunk]
        tmp = (arr[src] + arr[dst] * parity) * half
        arr[src] = tmp
        arr[dst] = tmp * parity
    pal = [s for s in HALF_MASKS if s == REV[s]]
    for s in pal:
        arr[s] = (arr[s] + arr[s] * parity) * half
    return arr


def check_peq(arr, parity):
    """Verify arr[REV[s]] == arr[s] * parity in small tiles."""
    for start_i in range(0, len(REV_PAIRS), 64):
        chunk = REV_PAIRS[start_i : start_i + 64]
        src = [s for s, _ in chunk]
        dst = [rs for _, rs in chunk]
        require(np.array_equal(arr[dst], arr[src] * parity))
    for s in HALF_MASKS:
        if s == REV[s]:
            require(np.array_equal(arr[s], arr[s] * parity))


def union_product_sym(a, b, sign_l, sign_r):
    """Disjoint subset convolution exploiting exact z-reflection P-parity.

    Assumes a[REV[s]] = P_l a[s] P_m and b[REV[s]] = P_m b[s] P_r where
    P_l = diag(sign_l), P_r = diag(sign_r), P_m^2 = I.
    Then result[REV[s]] = P_l result[s] P_r identically.
    """
    d = a.shape[1]
    c = b.shape[2]
    result = np.empty((N, d, c), dtype=a.dtype)
    at = a.transpose(0, 2, 1)
    parity = (sign_l[:, None] * sign_r[None, :]).astype(a.dtype)
    for s in HALF_MASKS:
        parts = SUBSETS[s]
        for first in range(0, len(parts), 80):
            where = slice(first, first + 80)
            left = at[parts[::-1][where]].reshape(-1, d)
            right = b[parts[where]].reshape(-1, c).astype(a.dtype, copy=False)
            if first == 0:
                np.matmul(left.T, right, out=result[s])
            else:
                result[s] += left.T @ right
            del left, right
    del at
    fill_reversed_inplace(result, parity)
    return result


# Numerical proposal only. The entire section can be replaced with any
# search giving P-equivariant symmetric integer arrays and a block-diagonal
# positive matrix witness.
ROOT = (float(PLANAR) ** (np.array(DEG)[:, None, None] / 2)).astype("f")


def act_sym(g, x, sl, sr):
    return union_product_sym(g[::-1], x, sl, sr)[::-1]


def joint_sym(a, b, sl, sr):
    blocks = union_product_sym(a, b, sl, sr)
    # Square-free multiplication by the column matching polynomial.
    # Each vertical edge and each allowed end monomer acts once.
    for i in range(HEIGHT - 1):
        q = blocks.reshape(-1, 4, 1 << i, *blocks.shape[1:])
        q[:, 3] += q[:, 0]
    for i in (0, HEIGHT - 1):
        q = blocks.reshape(-1, 2, 1 << i, *blocks.shape[1:])
        for k in range(0, 1 << i, 32):
            q[:, 1, k:k+32] += np.float32(float(MONO)) * q[:, 0, k:k+32]
    return blocks[::-1]


def orth(y):
    """Use a small double-precision Gram matrix during the trial search."""
    wide = y.astype("d")
    gram = wide.T @ wide
    left = np.linalg.cholesky(gram)
    return y @ np.linalg.inv(left.T).astype("f")


def grow_sym(u, v, sign, rank, rng, extra):
    """Enlarge the corner keeping exact z-reflection parity sectors."""
    h = ROOT * u
    corner = joint_sym(h * v, h, sign, sign)
    d = len(v)
    width = min(rank + 20, 2 * rank, N * d)
    we = (width + 1) // 2
    wo = width - we
    sr = np.concatenate([np.ones(we, dtype=np.int64), -np.ones(wo, dtype=np.int64)])
    z = rng.standard_normal((N, d, width), dtype=np.float32)
    enforce_peq_inplace(z, sign, sr)
    for _ in range(extra + 1):
        y = (ROOT * act_sym(corner, ROOT * z, sign, sr)).reshape(N * d, width)
        qe = orth(y[:, :we])
        qo = orth(y[:, we:])
        q = np.concatenate([qe, qo], axis=1)
        del y, qe, qo
        z = q.reshape(N, d, width)
    ay = (ROOT * act_sym(corner, ROOT * z, sign, sr)).reshape(N * d, width)
    del corner, z
    red_e = q[:, :we].T @ ay[:, :we]
    red_o = q[:, we:].T @ ay[:, we:]
    del ay
    ev_e, vec_e = np.linalg.eigh((red_e + red_e.T) * 0.5)
    ev_o, vec_o = np.linalg.eigh((red_o + red_o.T) * 0.5)
    all_ev = np.concatenate([ev_e, ev_o])
    all_sec = np.concatenate([np.ones(we, dtype=np.int64), -np.ones(wo, dtype=np.int64)])
    all_pos = np.concatenate([np.arange(we), np.arange(wo)])
    keep = np.argsort(np.abs(all_ev))[::-1][:rank]
    ke = sorted([int(all_pos[k]) for k in keep if all_sec[k] == 1])
    ko = sorted([int(all_pos[k]) for k in keep if all_sec[k] == -1])
    ev_sel = np.concatenate([ev_e[ke], ev_o[ko]])
    v_new = (ev_sel / np.max(np.abs(all_ev))).astype("f")
    w_e = (q[:, :we] @ vec_e[:, ke]).reshape(N, d, len(ke))
    w_o = (q[:, we:] @ vec_o[:, ko]).reshape(N, d, len(ko))
    del q
    w = np.concatenate([w_e, w_o], axis=2) * ROOT
    del w_e, w_o
    sign_new = np.concatenate([np.ones(len(ke), dtype=np.int64), -np.ones(len(ko), dtype=np.int64)])
    t = act_sym(joint_sym(w.transpose(0, 2, 1), h, sign_new, sign), w, sign_new, sign_new) * ROOT
    del w, h
    t += t.transpose(0, 2, 1)
    enforce_peq_inplace(t, sign_new, sign_new)
    t /= np.linalg.norm(t)
    return t, v_new, sign_new


def search():
    rng = np.random.default_rng(44)
    a = np.ones((N, 1, 1), "f")
    v = np.ones(1, "f")
    sign = np.ones(1, dtype=np.int64)
    for d, steps, extra in ((12, 7, 1), (24, 4, 1), (40, 3, 1), (64, 3, 1)):
        for i in range(steps):
            a, v, sign = grow_sym(a, v, sign, d, rng, extra)
            log("step", d, i)
    rng = np.random.default_rng(71602)
    for d, k in ((88, 2), (112, 2), (120, 3), (144, 3), (256, 3)):
        a, v, sign = grow_sym(a, v, sign, d, rng, k)
        log("step", d, f"(e={(sign==1).sum()},o={(sign==-1).sum()})")
    return a, v, sign


def dot(a, b):
    return np.einsum("ijk,ijk->", a, b, dtype=np.float64, optimize=False)


def norm_step(a, r):
    # In the search r is even under layer reversal. Its update
    # vanishes off parity blocks, so only one mask per pair is needed.
    y = np.zeros_like(r, dtype="d")
    for i in range(0, len(HALF_MASKS), 32):
        m = np.array(HALF_MASKS[i : i + 32])
        z = a[m]
        t = z @ r @ z
        t[m < REV[m]] *= 2
        y += t.sum(axis=0, dtype=np.float64)
    return (y + y.T) * 0.5


def apply_transfer_sym(b, a, sign):
    # Only for proposing weights. Avoid allocating two extra copies.
    a *= ROOT
    b *= ROOT
    c = joint_sym(b, a, sign, sign)
    t = act_sym(c, b, sign, sign)
    del c
    t *= ROOT
    a /= ROOT
    b /= ROOT
    t += t.transpose(0, 2, 1)
    t *= np.float32(0.5)
    enforce_peq_inplace(t, sign, sign)
    return t


def improve_sym(a, b, r, sign, step=0.95, n_cg=5):
    mask_bd = sign[:, None] == sign[None, :]
    r = (r * mask_bd).astype("f")
    for _ in range(20):
        t = norm_step(a, r) * mask_bd
        q = np.linalg.norm(t)
        r = (t / q).astype("f")
    g = apply_transfer_sym(b, a, sign)
    s = dot(a, g)
    log("estimated slab ratio", s / (q * dot(b, b)))
    d_ev, u = np.linalg.eigh(r.astype("d"))
    inv = np.linalg.inv(r.astype("d")).astype("f")
    g *= np.float32(q / s)
    rhs = np.zeros_like(r, dtype="d")
    for i in range(0, N, 64):
        sl = slice(i, i + 64)
        ar = a[sl] @ r
        g[sl] = inv @ (g[sl] - r @ ar) @ inv
        rhs += np.sum(ar @ g[sl], axis=0, dtype="d")
    rhs = (rhs + rhs.T) * mask_bd
    div = q * (1 + d_ev[:, None] / d_ev + d_ev / d_ev[:, None])
    x = np.zeros_like(r)
    for it in range(n_cg):
        h = rhs if not it else (rhs - norm_step(a, x)) * mask_bd
        x = (u @ ((u.T @ h @ u) / div) @ u.T).astype("f")
    for i in range(0, N, 64):
        sl = slice(i, i + 64)
        z = a[sl] @ x @ inv
        g[sl] -= z + z.transpose(0, 2, 1)
    log("tangent norm", float(np.linalg.norm(g)))
    a += np.float32(step) * g
    del g
    a += a.transpose(0, 2, 1)
    enforce_peq_inplace(a, sign, sign)
    a /= np.linalg.norm(a)
    return a, r


def variational(a, v, sign):
    b = a * v[:, None] * v
    r = np.diag(v**2).astype("f")
    for step in (0.94, 0.98):
        b = apply_transfer_sym(a, b, sign)
        b /= np.linalg.norm(b)
        a, r = improve_sym(a, b, r, sign, step=step)
    b = apply_transfer_sym(a, b, sign)
    b /= np.linalg.norm(b)
    log("transfer complete")
    return a, b, r


def finish(a, v, sign):
    a, b, start_r = variational(a, v, sign)
    scale = 1 << 24
    # Multiply by ROOT and symmetrize both transpose and z-reflection parity
    # in tiles before rounding, preserving exact integer symmetries.
    ai = np.empty(a.shape, dtype=np.int32)
    a *= ROOT
    a += a.transpose(0, 2, 1)
    enforce_peq_inplace(a, sign, sign)
    for s0 in range(0, N, 64):
        sl = slice(s0, s0 + 64)
        ai[sl] = np.rint(a[sl] * (scale // 2)).astype(np.int32)
    del a
    bi = np.empty(b.shape, dtype=np.int32)
    b += b.transpose(0, 2, 1)
    b *= ROOT
    enforce_peq_inplace(b, sign, sign)
    for s0 in range(0, N, 64):
        sl = slice(s0, s0 + 64)
        bi[sl] = np.rint(b[sl] * (scale // 2)).astype(np.int32)
    del b
    require(ai.min() >= -(1 << 24) and ai.max() <= 1 << 24)
    require(bi.min() >= -(1 << 24) and bi.max() <= 1 << 24)
    true_root = float(PLANAR) ** (np.array(DEG)[:, None, None] * 0.5)
    mask_bd = sign[:, None] == sign[None, :]
    r = (start_r.astype("d")) * mask_bd
    history = []
    for i in range(55):
        y = np.zeros_like(r, dtype="d")
        for i0 in range(0, len(HALF_MASKS), 32):
            sel = np.array(HALF_MASKS[i0:i0 + 32])
            z = ai[sel].astype("d") / scale / true_root[sel]
            part = z @ r @ z
            part[sel < REV[sel]] *= 2
            y += np.sum(part, axis=0, dtype="d")
        t = (y + y.T) * 0.5 * mask_bd
        q = np.linalg.norm(t)
        t /= q
        if np.max(np.abs(t - r)) < 1e-14:
            log("norm search", i)
            break
        # Small residual least squares step in the proposal only.
        history.append((t, (t - r).ravel()))
        history = history[-6:]
        residuals = np.stack([h[1] for h in history])
        gram = residuals @ residuals.T
        gram += np.eye(len(gram)) * (1e-13 * np.trace(gram))
        coeff = np.linalg.solve(gram, np.ones(len(gram)))
        coeff /= np.sum(coeff)
        r = sum(c * pair[0] for c, pair in zip(coeff, history))
        r = (r + r.T) * 0.5
        r /= np.linalg.norm(r)
    ri = np.rint(r * 2**53).astype(np.int64)
    ri = ri * mask_bd
    limit = F(math.ceil((q + 2.0e-10) * scale**2 * 10**6), 10**6)
    return ai, bi, ri, sign, limit


def positive(g):
    """Prove positivity using integer lower bounds on Schur complements."""
    require(g.dtype == object and np.array_equal(g, g.T))
    g = g * (1 << 48)
    while len(g):
        pivot = g[0, 0]
        require(isinstance(pivot, int) and pivot > 0)
        if len(g) == 1:
            return
        v = g[1:, 0]
        g = g[1:, 1:] + ((-v[:, None]) * v[None, :]) // pivot
        ix = np.arange(len(g))
        g[ix, ix] -= len(g)


def positive_block(g, sign):
    """Prove positivity of a block-diagonal symmetric matrix via its parity blocks."""
    require(g.dtype == object and np.array_equal(g, g.T))
    mask_bd = sign[:, None] == sign[None, :]
    require(np.array_equal(g, g * mask_bd))
    for s in (1, -1):
        idx = np.where(sign == s)[0]
        if len(idx):
            positive(g[np.ix_(idx, idx)])


def small_parts(m, bits, count):
    """Signed expansion, including a signed most significant digit."""
    radix = 1 << bits
    rest = m
    parts = []
    for _ in range(count - 1):
        limb = ((rest + radix // 2) % radix) - radix // 2
        parts.append(limb.astype(np.float64))
        rest = (rest - limb) // radix
    require(rest.min() >= -(radix // 2) and rest.max() <= radix // 2)
    parts.append(rest.astype(np.float64))
    return parts


def norm_certificate(a, r, sign, limit):
    d = a.shape[1]
    require(d <= 256 and r.shape == (d, d) and r.dtype == np.int64)
    require(limit > 0 and r.min() >= -(1 << 54) and r.max() <= 1 << 54)
    require(a.min() >= -(1 << 24) and a.max() <= 1 << 24)
    mask_bd = sign[:, None] == sign[None, :]
    parity_i32 = (sign[:, None] * sign[None, :]).astype(np.int32)
    require(np.array_equal(r, r * mask_bd))
    check_peq(a, parity_i32)
    planes = small_parts(r, 11, 5)
    r_obj = r.astype(object)
    positive_block(r_obj, sign)
    log("norm test")
    mask_list = np.array(HALF_MASKS, dtype=np.int64)
    weights = np.where(mask_list < REV[mask_list], 2, 1)
    labels = np.array(DEG)[mask_list]
    terms = np.zeros((3, d, d), dtype=object)
    for start_i in range(0, len(mask_list), 64):
        ms = mask_list[start_i : start_i + 64]
        ws = weights[start_i : start_i + 64]
        ls = labels[start_i : start_i + 64]
        u, v = small_parts(a[ms].astype(np.int64), 13, 2)
        for k, limb in enumerate(planes):
            l = u @ limb
            h = v @ limb
            for powers, left, right in ((0, l, u), (1, l, v), (2, h, v)):
                val = (left @ right).astype(np.int64)
                val *= ws[:, None, None]
                for i in range(3):
                    sel = val[ls == i]
                    if len(sel):
                        w = sel.sum(axis=0)
                        if powers == 1:
                            w = w + w.T
                        terms[i] += w.astype(object) * (1 << (11 * k + 13 * powers))
                del val
            del l, h
    for i in range(3):
        terms[i] *= mask_bd
    p, q = PLANAR.numerator, PLANAR.denominator
    e = p * p * terms[0] + p * q * terms[1] + q * q * terms[2]
    positive_block(r_obj * (limit.numerator * p**2) - e * limit.denominator, sign)
    log("norm certified")


def squared(a):
    return sum(int(v) for v in np.sum(np.multiply(a, a, dtype=np.int64), axis=2).flat)


def checked_union_sym(a, b):
    """One matrix per reversal orbit. All A_i have been checked symmetric."""
    d = a.shape[1]
    out = np.empty((len(HALF_MASKS), d, d), dtype=np.int64)
    for index, s in enumerate(HALF_MASKS):
        parts = SUBSETS[s]
        value = np.zeros((d, d), dtype=np.float64)
        for start_i in range(0, len(parts), 96):
            sel = slice(start_i, start_i + 96)
            left = a[parts[::-1][sel]].reshape(-1, d).astype(np.float64)
            right = b[parts[sel]].reshape(-1, d).astype(np.float64)
            value += left.T @ right
            del left, right
        out[index] = value
    return out


def weighted_trace(x, sign):
    """Sum only live pairs, modulo order and simultaneous mask reversal."""
    d = x.shape[1]
    require(d <= 256 and x.dtype == np.int64)
    require(x.min() >= -(1 << 52) and x.max() <= 1 << 52)
    # Merge the full traces before any digit expansion. Balanced digits
    # need not transform by a sign change individually.
    parity = sign[:, None] * sign[None, :]
    stored = {s: i for i, s in enumerate(HALF_MASKS)}
    groups = {}
    for i in range(N):
        for j in SUBSETS[FULL ^ i]:
            j = int(j)
            w = FILL[FULL ^ i ^ j]
            if not w:
                continue
            r, s = int(REV[i]), int(REV[j])
            key = min((i, j), (j, i), (r, s), (s, r))
            groups[key] = groups.get(key, F(0)) + w

    def split(rows):
        # Three signed base-2^22 digits. The last is signed, not truncated.
        ranks = [stored[min(i, int(REV[i]))] for i in rows]
        # Advanced indexing copies. Apply the parity to the full integer.
        vals = x[ranks]
        for k, i in enumerate(rows):
            if i > REV[i]:
                vals[k] *= parity
        digits = []
        for _ in range(2):
            t = (vals + (1 << 21)) >> 22
            digits.append((vals - (t << 22)).astype(np.int32))
            vals = t
        require(vals.min() >= -(1 << 21) and vals.max() <= (1 << 21))
        return digits + [vals.astype(np.int32)]

    items = sorted(groups)
    val = F(0)
    for k in range(0, len(items), 36):
        tile = items[k:k+36]
        left = split([i for i, _ in tile])
        right = split([j for _, j in tile])
        right = [np.ascontiguousarray(y.transpose(0, 2, 1)) for y in right]
        sums = [0] * len(tile)
        for l, a in enumerate(left):
            for m, b in enumerate(right):
                prod = np.einsum("ijk,ijk->i", a, b, dtype=np.int64, optimize=False)
                for h, q in enumerate(prod):
                    sums[h] += int(q) << (22 * (l + m))
        val += sum(groups[t] * z for t, z in zip(tile, sums))
        del left, right
    log("weighted trace orbits", len(items))
    return val


def rayleigh(a, b, sign):
    d = a.shape[1]
    require(0 < d <= 256 and a.shape == b.shape == (N, d, d))
    require(sign.shape == (d,) and sign.dtype == np.int64 and np.all((sign == 1) | (sign == -1)))
    parity_i32 = (sign[:, None] * sign[None, :]).astype(np.int32)
    for t in (a, b):
        require(t.dtype == np.int32 and np.array_equal(t, t.transpose(0, 2, 1)))
        require(t.min() >= -(1 << 24) and t.max() <= (1 << 24))
        check_peq(t, parity_i32)
    aa, bb = squared(a), squared(b)
    log("squared norms", aa, bb)
    require(0 < aa < 1 << 52 and 0 < bb < 1 << 52)
    norm = sum(
        F(sum(map(int, np.sum(np.multiply(z, z, dtype=np.int64), axis=1)))) / PLANAR**deg
        for z, deg in zip(b, DEG)
    )
    x = checked_union_sym(a, b)
    log("checked convolution", int(x.max()))

    value = weighted_trace(x, sign)
    require(norm > 0 and value > 0)
    return value / norm


def slab():
    a, b, r, sign, limit = finish(*search())
    score = rayleigh(a, b, sign)
    del b
    log("checking norm", float(score / limit))
    norm_certificate(a, r, sign, limit)
    del a, r
    return score / limit


# Helical map (13*x + 12*y mod L, x + y + z mod 2).
# Both forward jumps exchange the layer labels. In gate(), p and q
# use the arrival labels. Thus i is the incoming mask with its labels
# exchanged and swap(i) is the actual incoming mask of the state.
def swap(x):
    return ((x & 1) << 1) | (x >> 1)


def gate():
    mat = np.zeros((4, 4, 4, 4), dtype=np.int64)
    for j, i, p, q in itertools.product(range(4), repeat=4):
        if (i & p) or ((i | p) & q) or (q & j):
            continue
        rest = 3 ^ i ^ p ^ q
        f = PLANAR ** (p | q).bit_count() * (MONO ** rest.bit_count() + (rest == 3))
        n = f * (1 << 30)
        require(n.denominator == 1 and 0 <= n.numerator < 1 << 33)
        mat[j, swap(i), p, j | q] += n.numerator
    return mat.reshape(16, 16)


def helical(offset=13, iters=360, f64_at=198):
    mat = gate()
    require(mat.min() >= 0 and int(mat.sum(axis=1).max()) < 1 << 33)
    n = 4 ** (offset - 2)
    batch = 1 << 13
    q = np.ones((16, n), dtype=np.float32)
    image = np.empty((4, n, 4), dtype=q.dtype)
    for i in range(iters):
        if i == f64_at:
            del image
            q = q.astype(np.float64)
            image = np.empty((4, n, 4), dtype=q.dtype)
        gate_matrix = (mat / ((1 << 30) * 2.7)).astype(q.dtype)
        for start_i in range(0, n, batch):
            s = slice(start_i, start_i + batch)
            block = gate_matrix @ q[:, s]
            image[:, s, :] = block.reshape(4, 4, -1).transpose(0, 2, 1)
        if i % 48 == 47:
            image /= image[0, 0, 0]
        q, image = image.reshape(16, n), q.reshape(4, n, 4)
    del image
    require(q.min() > 0 and np.isfinite(q.max()))
    q *= (1 << 52) / q.max()
    np.rint(q, out=q)
    require(q.min() > 0 and q.max() <= 1 << 52)
    dest = q.reshape(4, n, 4)
    base = 1 << 26
    mu = 0
    lo_min = float("inf")
    hi_max = 0.0
    for start_i in range(0, n, batch):
        s = slice(start_i, start_i + batch)
        source = q[:, s].astype(np.int64)
        target = dest[:, s, :].transpose(0, 2, 1).reshape(16, -1).astype(np.int64)
        hi, lo = source // base, source % base
        yh, yl = np.zeros_like(hi), np.zeros_like(lo)
        for row, values in enumerate(mat):
            for col, value in enumerate(values):
                if value:
                    yh[row] += value * hi[col]
                    yl[row] += value * lo[col]
        approx = (yh.astype(float) * base + yl) / target
        lo_min = min(lo_min, float(np.min(approx)))
        hi_max = max(hi_max, float(np.max(approx)))
        mu = max(mu, int(np.ceil(np.max(approx))) + 1)
        require(0 < mu < 1 << 33)
        require(np.all(yh - mu * (target // base) <= (mu * (target % base) - yl) // base))
    log("helical spread", (hi_max - lo_min) / (1 << 30))
    return F(mu, 1 << 30)


def exp_upper(x):
    require(0 < x < 4)
    term = total = F(1)
    for i in range(1, 61):
        term *= x / i
        total += term
    return total + term * x / 61 / (1 - x / 62)


def main():
    p = slab()
    log("Ten-layer base >=", p)
    c = helical()
    log("Two-layer base <=", c)
    grid = 10**14
    low, high = 44000000000000, 46000000000000
    while high - low > 1:
        mid = (high + low) // 2
        if exp_upper(F(8 * mid, grid)) <= p / c:
            low = mid
        else:
            high = mid
    require(exp_upper(F(8 * low, grid)) <= p / c)
    require(F(low, grid) >= F("0.4498355"))
    print(json.dumps({"interval": [str(F(low, grid)), "0.4576"]}))


if __name__ == "__main__":
    main()
