"""One-sided uniqueness certificate for the hard-core model on Z^2.

Adapted from Part I by Samuil Petkov in lefttosolve2/open-math-agents
PR #331225 (Apache-2.0), following the lower bounds credited in README.md.
Modified for Cameron-Lyons with OpenAI Codex on 2026-12-21.
Changes include radius-eight geometry, exact root masks, packed construction,
cache bounds and refinement checked directly on every uncompressed edge.

Modified for green87945 with OpenAI Codex, 2026-12-26.
Adapted from Cameron-Lyons #332324 (Apache-2.0). New radius-nine adaptive
projection on discovering a wall, shared transition families, filtered
presence masks and new certificate parameters.
"""

import gc
import json
import sys
from array import array
from fractions import Fraction as Q

import numpy as np


def require(ok, msg="certificate failed"):
    if not ok:
        raise ArithmeticError(msg)


Z_SCALE = 500000
BLOCK = 1024

# Off-shell sites where we carry positive knowledge of availability.
AVAIL_R3 = (
    (-2, -1),
    (-2, 0),
    (-2, 1),
    (-1, -2),
    (-1, 2),
    (0, -2),
    (0, 2),
    (1, -1),
    (1, 1),
)


def _build_lut(mapping, n_bits):
    """Precompute 8-bit chunk lookup tables for an exact linear bit-map."""
    luts = []
    for ch in range((n_bits + 7) // 8):
        base = ch * 8
        tbl = [0] * 256
        any_nz = False
        for b in range(8):
            dst = mapping.get(1 << (base + b), 0)
            if dst:
                any_nz = True
                step = 1 << b
                for m in range(step, 256, step * 2):
                    for k in range(m, m + step):
                        tbl[k] |= dst
        if any_nz:
            luts.append((base, tbl))
    return luts


def _apply_lut(x, luts):
    res = 0
    for shift, tbl in luts:
        b = (x >> shift) & 255
        if b:
            res |= tbl[b]
    return res


def lower_automaton(radius, budget):
    """Build exact local-geometry deletion-tree automaton tracking:
    - `wall`: certainly deleted sites (exact on shell 1 and rear diagonals)
    - `flag`: subset of rear diagonals deleted as earlier siblings of parent
    - `avail`: certainly available sites inside `avail_pts`
    """
    pitch = 2 * radius + 3
    n_bits = pitch * pitch

    def bit(x, y):
        return 1 << (x + radius + 1 + (y + radius + 1) * pitch)

    def expand(a):
        return (a << 1) | (a >> 1) | (a << pitch) | (a >> pitch)

    origin = bit(0, 0)
    points = [
        (x, y)
        for x in range(-radius, radius + 1)
        for y in range(-radius, radius + 1)
        if abs(x) + abs(y) <= radius
    ]
    mirror_lut = _build_lut({bit(x, y): bit(x, -y) for x, y in points}, n_bits)
    rear = bit(-1, 1) | bit(-1, -1)
    shell1_rear = bit(-1, 0) | bit(1, 0) | bit(0, 1) | bit(0, -1) | rear
    shell2 = [bit(x, y) for x, y in points if abs(x) + abs(y) == 2 and x >= 0]
    shell2_mask = sum(shell2)
    adaptive = radius == 9
    avail_pts = AVAIL_R3
    if adaptive:
        avail_pts = [
            (x, y) for x, y in points
            if 2 <= abs(x) + abs(y) <= 4 and (abs(x) + abs(y) > 2 or x >= 0)
        ]
    avail_box = sum(bit(x, y) for x, y in avail_pts if abs(x) + abs(y) <= radius)
    require(len(shell2) == 5 and min(radius, budget) >= 4)

    # On discovering a new deletion, share the local transition across
    # all histories with this same four-step projection.
    short = sum(bit(x, y) for x, y in points if not adaptive or abs(x) + abs(y) <= 4)
    moves = []
    for u, v in ((1, 0), (0, 1), (0, -1)):
        table_w = {}
        table_a = {}
        for x, y in points:
            a = x * u + y * v - 1
            b = y * u - x * v
            if abs(a) + abs(b) <= radius:
                tb = bit(a, b)
                table_w[bit(x, y)] = tb
                if tb & avail_box:
                    table_a[bit(x, y)] = tb
        moves.append((bit(u, v), _build_lut(table_w, n_bits), _build_lut(table_a, n_bits)))

    crop_cache = {}

    def crop(wall, flag=0, avail=0):
        visible = crop_cache.get(wall)
        if visible is None:
            region = origin
            visible = 0
            for k in range(radius):
                region |= expand(region)
                visible |= region & wall
                region &= ~wall
                if visible.bit_count() >= budget:
                    break
            visible |= wall & rear
            if len(crop_cache) >= 660000:
                crop_cache.clear()
            # Restrict carried presence to two steps beyond sites that
            # can be reached in two steps through the retained geometry.
            access = avail_box
            if adaptive:
                region = origin
                for _ in range(2):
                    region = (region | expand(region)) & ~visible
                for _ in range(2):
                    region |= expand(region)
                access &= region
            visible = (visible, access & ~visible)
            crop_cache[wall] = visible
        visible, access = visible
        av = avail & access
        reflected = _apply_lut(visible, mirror_lut)
        if reflected < visible:
            return reflected, _apply_lut(flag, mirror_lut), _apply_lut(av, mirror_lut)
        if reflected == visible:
            rf = _apply_lut(flag, mirror_lut)
            ra = _apply_lut(av, mirror_lut)
            if (rf, ra) < (flag, av):
                return reflected, rf, ra
        return visible, flag, av

    ids, keys = {}, []
    cache, actions, scenarios = {}, array("i"), {}
    cases, offsets = array("i"), array("i", [0])

    flags = (0, bit(-1, -1), bit(-1, 1), rear)
    encode_flag = {mask: i for i, mask in enumerate(flags)}
    mask = (1 << n_bits) - 1

    def pack(wall, flag, avail):
        return (wall << (n_bits + 2)) | (avail << 2) | encode_flag[flag]

    # New states are appended to keys and visited in that same loop.
    def state(wall, flag=0, avail=0):
        key = pack(*crop(wall, flag, avail))
        sid = ids.get(key)
        if sid is None:
            sid = len(keys)
            require(sid + 1 < 1 << 22)
            ids[key] = sid
            keys.append(key)
        return sid

    # The incoming flag is used only in filtering second-shell resolutions.
    def scenario(wall, av_resolved):
        ckey = (wall << n_bits) | av_resolved
        sc = cache.get(ckey)
        if sc is not None:
            return sc
        removed = wall | origin
        av_cur = (av_resolved | (shell1_rear & ~wall)) & ~removed
        row = []
        for v, lw, la in moves:
            if not (removed & v):
                nextwall = _apply_lut(removed, lw)
                newrear = _apply_lut(removed & ~(wall | origin), lw) & rear
                nextav = _apply_lut(av_cur, la)
                row.append(state(nextwall, newrear, nextav))
                removed |= v
                av_cur &= ~v
        row = sorted(row) + [-1] * (3 - len(row))
        code = ((row[0] + 1) << 44) | ((row[1] + 1) << 22) | (row[2] + 1)
        sc = scenarios.get(code)
        if sc is None:
            sc = len(scenarios)
            scenarios[code] = sc
            actions.extend(row)
        if len(cache) >= 1400000:
            cache.clear()
        cache[ckey] = sc
        return sc

    # All four prefixes of the root order, in each child's frame.
    roots = []
    for prior in range(4):
        earlier = 0
        if prior >= 1:
            earlier |= bit(-1, -1)
        if prior >= 2:
            earlier |= bit(-2, 0)
        if prior >= 3:
            earlier |= bit(-1, 1)
        roots.append(state(bit(-1, 0) | earlier, earlier & rear, avail_box & ~earlier))

    short_cases = {}
    for key in keys:
        wall, flag, av = key >> (n_bits + 2), flags[key & 3], (key >> 2) & mask
        required = [expand(v) for v, _, _ in moves if wall & v]
        w0 = wall & short
        skey = pack(w0, flag, av)
        other = short_cases.get(skey)
        if other is None:
            # opts[1:] always introduce at least one new wall.
            opts = [w0]
            for t in shell2:
                if not ((w0 | av) & t):
                    opts += [w | t for w in opts]
            other = set()
            for w in opts[1:]:
                if all(w & adj & ~flag for adj in required):
                    cw, _, cav = crop(w, 0, av | (shell2_mask & ~w))
                    other.add(scenario(cw, cav))
            short_cases[skey] = other
        # The one extension with no new wall uses the long mask.
        found = other.copy()
        if all(wall & adj & ~flag for adj in required):
            cw, _, cav = crop(wall, 0, av | (shell2_mask & ~wall))
            found.add(scenario(cw, cav))

        require(bool(found), "state without extensions")
        cases.extend(sorted(found))
        offsets.append(len(cases))

    keys.clear()
    ids.clear()
    crop_cache.clear()
    cache.clear()
    scenarios.clear()
    short_cases.clear()
    raw = (
        np.array(actions, dtype=np.int32).reshape(-1, 3),
        np.array(cases, dtype=np.int32),
        np.array(offsets, dtype=np.int32),
    )
    del actions[:]
    gc.collect()
    require(all(0 <= x < len(raw[2]) - 1 for x in roots))
    return raw


def collapse_automaton(data):
    """Propose a partition by refinement. Prove coverage on the ORIGINAL
    edge arrays. All merges are checked at the end, independently of the
    numerical names used for colors.
    """
    r, c, f = data
    n = len(f) - 1
    widths = np.diff(f)
    require(0 < n < 4000000 and 0 < len(c) < 64000000 and 0 < len(r) < 12000000)
    require(r.shape[1] == 3 and r.min() >= -1 and r.max() < n)
    require(c.min() >= 0 and c.max() < len(r) and f[0] == 0 and f[-1] == len(c))
    require(0 < widths.min() <= widths.max() <= 32)
    # Scatter each case into a single slot in the state's row.
    owner = np.repeat(np.arange(n, dtype=np.int32), widths)
    W = int(widths.max())
    dest = owner * W + (np.arange(len(c), dtype=np.int32) - f[owner])
    # Repeated options count once in the row signature.
    color = np.zeros(n + 1, dtype=np.int32)
    color[-1] = -1
    rows = np.empty((n, W), dtype=np.int32)
    count = 1
    while True:
        triples = color[r]
        triples.sort(axis=1)
        require(count < 1 << 21)
        signature = triples[:, 0].astype(np.int64) + 1
        for i in (1, 2):
            signature <<= 21
            signature += triples[:, i] + 1
        _, rep, tr = np.unique(signature, return_index=True, return_inverse=True)
        tr = tr.astype(np.int32)
        del signature, triples
        rows.fill(-1)
        rows.ravel()[dest] = tr[c]
        rows.sort(axis=1)
        for start in range(0, n, 1 << 15):
            part = rows[start : start + (1 << 15)]
            part[:, 1:][part[:, 1:] == part[:, :-1]] = -1
            part.sort(axis=1)
        # Fingerprints avoid a second N-by-W copy. uint64 wrap is intentional.
        # The proof below checks the resulting quotient by exact edge IDs.
        h = color[:-1].astype(np.uint64)
        powers = np.power(np.uint64(1000003), np.arange(W + 1, dtype=np.uint64))
        h *= powers[-1]
        for start in range(0, n, 1 << 15):
            block = slice(start, start + (1 << 15))
            h[block] += (rows[block] + 1).astype(np.uint64) @ powers[:-1][::-1]
        _, roots, index = np.unique(h, return_index=True, return_inverse=True)
        grp = index.astype(np.int32)
        del index, h
        if len(roots) == count:
            break
        require(count < len(roots))
        color[:-1] = grp
        count = len(roots)
    del dest
    # Check every original edge, using the proposed state and action maps.
    a = rows[roots]
    del rows
    a[:, 1:][a[:, 1:] == a[:, :-1]] = -1
    a.sort(axis=1)
    index = np.empty(count + 1, dtype=np.int32)
    index[color[roots]] = np.arange(count)
    index[-1] = -1
    require(np.array_equal(index[color[:-1]], grp))
    target = np.append(grp, np.int32(-1))
    children = np.sort(target[r[rep]], axis=1)
    require(children.min() >= -1 and children.max() < count)
    for j in range(0, len(r), 1 << 18):
        s = slice(j, j + (1 << 18))
        require(np.array_equal(np.sort(target[r[s]], axis=1), children[tr[s]]))
    widths = (a >= 0).sum(1)
    require(widths.min() >= 1)
    reduced = a[a >= 0]
    ranges = np.r_[0, np.cumsum(widths)].astype(np.int32)
    codes = np.repeat(np.arange(count, dtype=np.int64), widths) * len(children) + reduced
    require(np.all(codes[1:] > codes[:-1]))
    for j in range(0, len(c), 1 << 18):
        s = slice(j, j + (1 << 18))
        wanted = grp[owner[s]].astype(np.int64) * len(children) + tr[c[s]]
        pos = np.searchsorted(codes, wanted)
        require(pos.max() < len(codes) and np.array_equal(codes[pos], wanted))
    print(
        f"[lower] states {n} -> {count}, edges {len(c)} -> {len(reduced)}, actions {len(children)}",
        file=sys.stderr,
        flush=True,
    )
    return children, reduced, ranges


def _group_by_width(data):
    rows, cases, offsets = data
    at = offsets[:-1]
    d = (rows >= 0).sum(1)[cases]
    degree = d[at]
    require(np.all(np.minimum.reduceat(d, at) == np.maximum.reduceat(d, at)))
    widths = np.diff(offsets)
    by_width = []
    for w in np.unique(widths):
        which = np.flatnonzero(widths == w)
        by_width.append((which, cases[at[which, None] + np.arange(w)]))
    return rows, by_width, degree


def _log_down(x):
    """Exact integer lower bound on Z_SCALE * log(x) with error < 2 scaled units."""

    def small(y):
        z = (y - 1) / (y + 1)
        return 2 * sum(z**k / k for k in range(1, 32, 2))

    require(x >= 1)
    n = 0
    while x >= 2:
        n += 1
        x /= 2
    require(n <= 16)
    return int((small(x) + n * small(Q(2))) * Z_SCALE)


def _lower_mesh(A, n, slopes):
    cutoff = [A / (1 + A) ** d for d in range(4)]
    odds = sorted(
        {A * k * k / (n * n) for k in range(1, n + 1) if A * k * k / (n * n) > cutoff[-1]} | set(cutoff)
    )
    starts = np.array([odds.index(y) for y in cutoff])
    h = np.array([_log_down(1 + x) for x in odds], dtype=np.int64)
    p = np.array([int(Z_SCALE * x / (1 + x)) for x in odds], dtype=np.int64)
    s = np.array([_log_down(A / x) for x in odds], dtype=np.int64)
    require(p.min() >= 15000 and 0 < h[0] and h[-1] < 700000 and s.min() >= 0 and s.max() < 2100000)
    require(np.all(np.diff(h) > 0))
    width = np.diff(h) + 2
    require(width.max() < 100000 and p.max() < Z_SCALE)
    w2 = width**2 * 8 // Z_SCALE + 1
    v = slopes.astype(np.int64)[:, None]
    beta = v * s + 2 * np.abs(v)
    curv = (
        np.maximum(beta[:, :-1], beta[:, 1:])
        + np.maximum(v, 0) * Z_SCALE**2 // p[:-1]
        + np.minimum(v, 0) * Z_SCALE**2 // (p[1:] + 1)
        + 1
    )
    return starts, h, p, s, w2, beta, curv


def _narrow_domains(data, degree, denominator, starts, h, s, rounds=6):
    edges, cases, offsets = data
    low = starts[degree].copy()
    high = np.full(len(low), len(h) - 1, dtype=np.int64)
    for _ in range(rounds):
        min_sum = np.append(h[low], 0)[edges].sum(axis=1)
        max_sum = np.append(h[high] + 2, 0)[edges].sum(axis=1)
        least = np.minimum.reduceat(min_sum[cases], offsets[:-1])
        most = np.maximum.reduceat(max_sum[cases], offsets[:-1])
        before = np.searchsorted(-s, -most, side="right") - 1
        after = np.searchsorted(-s * denominator, 2 * denominator - (denominator - 1) * least)
        low = np.maximum(low, before)
        high = np.minimum(high, after)
        require(np.all(low <= high))
    return low, high


def _warm_start(old, m, slopes, F, h, cut, prev, upper):
    if F is None:
        return (
            np.maximum(-h[upper, None] * slopes, -h[cut, None] * slopes).astype(np.int32) + Z_SCALE * m
        )
    right = np.searchsorted(prev * m, slopes * old, side="left").clip(1, len(prev) - 1)
    left = right - 1
    w = (slopes * old - prev[left] * m).astype(np.int64)
    div = ((prev[right] - prev[left]) * m).astype(np.int64)
    W = np.empty((len(F), len(slopes)), dtype=np.int32)
    for j in range(0, len(F), BLOCK):
        sub = slice(j, j + BLOCK)
        t = F[sub].astype(np.int64)
        W[sub] = (t[:, left] * (div - w) + t[:, right] * w) * m // (div * old)
    return W


def _child_sums(rows, by_width, F):
    X = np.vstack((F, np.zeros(F.shape[1], dtype=np.int32)))
    R_arr = np.empty((len(rows), F.shape[1]), dtype=np.int32)
    for j in range(0, len(rows), 16384):
        sub = slice(j, j + 16384)
        a, b, c = rows[sub].T
        R_arr[sub] = X[a] + X[b] + X[c]
    del X
    B = np.empty_like(F)
    for which, indices in by_width:
        for j in range(0, len(which), BLOCK):
            sub = slice(j, j + BLOCK)
            B[which[sub]] = R_arr[indices[sub]].max(axis=1)
    return B


def _choose_slopes(B, mid, slopes):
    # Heuristic only. Any one of these slopes suffices for an upper bound.
    length = len(mid) + 1
    change = np.searchsorted(-mid, np.diff(B, axis=1) // np.diff(slopes))
    flat = change + (length * np.arange(len(B)))[:, None]
    counts = np.bincount(flat.ravel(), minlength=len(B) * length)
    return np.cumsum(counts.reshape(len(B), length)[:, :-1], axis=1, dtype=np.int32)


def _bound_block(B, lo, hi, denominator, mid, slopes, curv, cells, p, w2, beta, h, lines):
    B += (np.maximum(-B, 0) + denominator - 1) // denominator
    k = _choose_slopes(B, mid, slopes)
    b = B[np.arange(len(B))[:, None], k].astype(np.int64)
    remainder = (
        (np.maximum(0, b + curv[k, cells]) * (Z_SCALE - p[:-1]) // Z_SCALE + 1) * w2 // (64 * Z_SCALE)
    ) + 2

    def end(side):
        j = cells + side
        val = b + beta[k, j]
        return (val * p[j] + np.maximum(0, val)) // Z_SCALE + remainder

    # A knot has to cover both incident cells.
    G = np.zeros((len(B), len(h)), dtype=np.int64)
    G[:, :-1] = end(0)
    np.maximum(G[:, 1:], end(1), out=G[:, 1:])
    np.maximum(G, 0, out=G)
    require(G.max() < 1100000000)
    G[np.arange(len(h)) < lo[:, None]] = -1100000000
    G[np.arange(len(h)) > hi[:, None]] = -1100000000
    V = G.astype(np.int32)
    buf = np.empty_like(V)
    result = np.empty_like(B)
    for j, line in enumerate(lines):
        np.subtract(V, line, out=buf)
        result[:, j] = buf.max(axis=1)
    # Cover the log uncertainty at the knot and demand strict slack.
    return result + (2 * np.abs(slopes) + 12)


def certify_lower_band(data, A, denominator, levels, init_state=None):
    """Find and strictly certify an exact integer concave potential table F with T(F) <= F."""
    rows, by_width, degree = _group_by_width(data)
    N = len(degree)
    old, F, prev = init_state if init_state is not None else (0, None, None)
    for n, m, rounds, freeze in levels:
        require(1 <= m <= 98 and 1 <= denominator <= 1024)
        slopes = np.arange(-2 * m, 4 * m + 1, dtype=np.int32)
        if m > 30:
            slopes = slopes[
                ((slopes >= -m // 6) & (slopes <= 3 * m // 2))
                | ((slopes >= -m // 2) & (slopes <= 2 * m) & (slopes % 2 == 0))
                | (slopes % 6 == 0)
            ]
        elif m > 8:
            slopes = slopes[
                ((slopes >= -m // 2) & (slopes <= 2 * m))
                | (slopes % 3 == 0)
                | (slopes == -2 * m)
                | (slopes == 4 * m)
            ]
        starts, h, p, s, w2, beta, curv = _lower_mesh(A, n, slopes)
        cut, upper = _narrow_domains(data, degree, denominator, starts, h, s)
        F = _warm_start(old, m, slopes, F, h, cut, prev, upper)
        prev = slopes
        old = m
        mid = ((s[1:] + s[:-1]) // 2).astype(np.int32)
        lines = (slopes[:, None] * h).astype(np.int32)
        # Group states with similar domain endpoints. Include both adjacent
        # cells at every retained knot, also for singleton domains.
        order = np.argsort((cut // 12) * (len(h) + 1) + upper, kind="stable")
        groups = []
        for first in range(0, N, BLOCK):
            idx = order[first : first + BLOCK]
            begin = max(int(cut[idx].min()) - 1, 0)
            end = min(int(upper[idx].max()) + 2, len(h))
            require(end > begin + 1)
            groups.append((idx, begin, end))
        for r in range(rounds):
            require(F.min() > -310000000 and F.max() < 310000000)
            B = _child_sums(rows, by_width, F)
            T = np.empty_like(F)
            for sub, begin, end in groups:
                kh = slice(begin, end)
                kc = slice(begin, end - 1)
                cells = np.arange(end - begin - 1)
                T[sub] = _bound_block(
                    B[sub],
                    cut[sub] - begin,
                    upper[sub] - begin,
                    denominator,
                    mid[kc],
                    slopes,
                    curv[:, kc],
                    cells,
                    p[kh],
                    w2[kc],
                    beta[:, kh],
                    h[kh],
                    lines[:, kh],
                )
            del B
            require(T.min() > -425000000 and T.max() < 425000000)
            if r % 5 == 0 and N > 100000:
                print(f"m={m} iteration={r+1} max deficit={int((T-F).max())}",
                      file=sys.stderr, flush=True)
            if np.all(T <= F):
                print(
                    f"[lower] CERTIFIED through {A} D={denominator} m={m} "
                    f"round={r + 1} min_slack={int((F - T).min())}",
                    file=sys.stderr,
                    flush=True,
                )
                return (old, F, prev)
            if r < freeze:
                F = (T * 2 + F) // 3 if (n > 90 and r < 9) else T
            else:
                F = np.maximum(F, T + 10)
            del T
    raise ArithmeticError(f"lower contraction failed at A={A}")


def earlier():
    low = Q(0)
    for top, d, r, b, levels in [
        (Q(27, 10), 1, 5, 6, [(46, 7, 40, 18)]),
        (Q(283, 100), 38, 6, 7, [(46, 7, 20, 20), (96, 14, 30, 12)]),
    ]:
        require(top > low and (1 + low) ** d >= (1 + top) ** (d - 1))
        data = collapse_automaton(lower_automaton(r, b))
        certify_lower_band(data, top, d, levels)
        del data
        gc.collect()
        low = top
    return low


def main():
    low = earlier()
    data = collapse_automaton(lower_automaton(9, 8))
    state = None
    for A, d, levels in [
        (Q(292, 100), 58, [(46, 7, 20, 20), (112, 16, 32, 16)]),
        (Q(295, 100), 180, [(210, 36, 42, 20)]),
    ]:
        require(A > low and (1 + low) ** d >= (1 + A) ** (d - 1))
        state = certify_lower_band(data, A, d, levels, init_state=state)
        low = A
    # The problem permits Blanca et al.'s published upper bound.
    print(json.dumps({"interval": [str(low), "5.3506"]}))


if __name__ == "__main__":
    main()
