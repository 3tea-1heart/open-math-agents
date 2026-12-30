# SPDX-License-Identifier: Apache-2.0
# Modified by green87945 with OpenAI Codex, December 2026.
# Based on FMP-engineer #344376 and Cameron-Lyons #334300.
# Added gap-nine detours, sharper shared-middle estimates, selected
# length-13 states, projected refunds and a thinning argument.
# Directed geodesic transfer adapted from nikcron, PR #262674,
# lefttosolve2/open-math-agents. Conditional pattern bounds and
# tighter local refunds developed with Codex for Cameron-Lyons.
from fractions import Fraction as F
import sys

import numpy as np

# Charges in ten-millionths of a natural logarithm.
MILLION = 10**7

P = F('0.22952')
Q = 1-P
SPAN = 9
CHORD = 15
BASE = 12
ALL_LIMIT = 994000
TRIPLE_LIMIT = 308000
SCALE = 1 << 28
PAIR_GUARDS = {2: (6, 5), 4: (6, 3), 6: (4, 3), 8: (3, 2),
               10: (2, 1), 12: (1, 1), 14: (0, 1)}
TRIPLE_GUARDS = {3: (5, 5), 5: (5, 3), 7: (3, 3), 9: (2, 2)}
STEP = np.array([1, -1, 64, -64, 4096, -4096], np.int32)
MOVES = np.array([0, 2, 3, 4, 5], np.int32)


def floor(x):
    return x.numerator // x.denominator


def ceil(x):
    return -floor(-x)


def score(x):
    # Floor a dyadic lower bound before taking the first eight positive terms.
    y = F(floor(x*2**54), 2**54)
    assert 0 <= y <= x < 1
    return floor(MILLION*sum(y**k/k for k in range(1,9)))


def arm(u, v, s):
    # Counts of earlier pairs, triples, and triples also sharing the middle.
    h = Q**u * (1-P*P)**(v-s)
    return h, h*Q**s


def price(d, x, y):
    a, b = x
    c, e = y
    den = (Q+P*a)*(Q+P*c)
    if d == 3:
        den = Q*den + P*(Q+P*b)*(Q+P*e)
    return score(P**d*b*e/den)


def prices():
    chord = floor(MILLION * sum(P**k/k for k in range(1, 25)))
    assert P < F(1,2) and chord < 3000000
    assert chord >= 2*(ALL_LIMIT+TRIPLE_LIMIT)
    delta = ceil(MILLION * P**5*Q/(1-P**3)**2)
    # Long uncharged pairs cover the middle-arc losses at both legs.
    assert delta <= 6000
    for r in range(5):
        old = min(8, 4*(4-r))
        assert price(2,arm(r,old,0),arm(r,old,0)) >= 16*delta
    tables, budgets = {}, {}
    unit = arm(0,0,0)
    for d, limit in [(2, ALL_LIMIT), (3, TRIPLE_LIMIT)]:
        sums = [0]
        for k in range(12):
            a = arm(k,0,0) if d==2 else arm(0,k,0)
            val = price(d,a,unit)
            sums.append(min(limit, sums[-1]+val))
        assert sums[-1]==limit
        budgets[d] = np.array(sums,dtype=np.int32)
        inc = np.diff(budgets[d])
        assert np.all(inc[1:] <= inc[:-1])
        # Ignore entries already zeroed by a leg limit.
        table = np.zeros((7,9,4,7,9,4),dtype=np.int32)
        active = {}
        for u in range(7):
            for v in range(9):
                if (d==2 and not inc[u]) or (d==3 and not inc[v]):
                    continue
                for s in range(1 if d==2 else min(v,3)+1):
                    active[u,v,s] = arm(u,v,s)
        for i,x in active.items():
            for j,y in active.items():
                if j<=i:
                    table[i+j] = table[j+i] = price(d,x,y)
        tables[d] = table
    return chord, delta, tables, budgets


COST_CHORD, CORRECTION, PRICE, BUDGET = prices()


def distance(x):
    # Signed base-64 digits, each coordinate in [-31,31].
    a = ((x+32) & 63)-32
    b = (((x+32*65) >> 6) & 63)-32
    c = (x+32*65) >> 12
    return abs(a)+abs(b)+abs(c)


def adjacent(x):
    ax = abs(x)
    return (ax == 1) | (ax == 64) | (ax == 4096)


def prefer(V, i, w):
    """Conclusive comparisons in a possibly truncated prefix."""
    actual = V[i+1]
    da, db = w-V[i], actual-V[i]
    aa, bb = abs(da), abs(db)
    value = np.zeros_like(aa)
    if i < 2:
        return value
    for k in range(min(i, 6), 0, -1):
        last = V[i-k+1]-V[i-k]
        axis = abs(last)
        side = np.where(da==last,1,-1)
        value = np.where(axis==bb,np.where(aa==bb,side,1),
                         np.where(axis==aa,-1,value))
    a, b = adjacent(w-V[i-2]), adjacent(actual-V[i-2])
    return np.where(a!=b,np.where(b,1,-1),value).astype(np.int32)


def neighbours(x, y):
    """Each common neighbour and its input row. All arrays are batched."""
    a = x[:, None]+STEP
    r, l = np.nonzero(adjacent(a-y[:, None]))
    return r, a[r, l]


def candidates(V, i, j, d):
    """Simple bypasses, excluding all vertices of the supplied window."""
    a = V[i][:, None]+STEP
    r, l = np.nonzero(distance(a-V[j][:, None]) == d-1)
    w = a[r, l]
    good = np.ones(len(r), bool)
    for k in range((i+1) % 2, len(V), 2):
        good &= w != V[k][r]
    if j-i == d:
        good &= prefer([x[r] for x in V[:i+2]], i, w) > 0
    r, w = r[good], w[good]
    if d == 2:
        return r, w, w
    pos, z = neighbours(w, V[j][r])
    r, w = r[pos], w[pos]
    good = np.ones(len(r), bool)
    for k in range(i % 2, len(V), 2):
        good &= z != V[k][r]
    return r[good], w[good], z[good]


def leg(V, i, j, w, z, reverse, d):
    """Earlier possible bypasses sharing the specified outer arc."""
    pairs, triples, shared = (np.zeros_like(w) for _ in range(3))
    a, step = (j, -1) if reverse else (i, 1)
    for gap in range(2, j-i, 2):
        k = a + gap*step
        hit = adjacent(V[k]-w)
        if gap == 2:
            hit &= prefer(V, min(k, a), w) >= 0
        pairs += hit
    for gap, (left, right) in TRIPLE_GUARDS.items():
        if gap > j-i:
            continue
        k = a + gap*step
        r, m = neighbours(w, V[k])
        if not len(r):
            continue
        good = np.ones(len(m), bool)
        start, stop = min(a, k), max(a, k)
        for t in range(max(0, start-left), min(len(V), stop+right+1)):
            if (t-a) % 2 == 0:
                good &= m != V[t][r]
        if gap == 3:
            if reverse:
                good &= prefer([v[r] for v in V[:k+2]], k, m) >= 0
            else:
                good &= prefer(V, a, w)[r] >= 0
        same_middle = (m == z[r]) if d == 3 else np.zeros(len(m), bool)
        if gap == j-i:
            # Remove the current triple. At equal span prefer the most
            # recent axis within [i,j] for the differing radial direction.
            good &= ~same_middle
            aa, bb = abs(m-V[k][r]), abs(z[r]-V[k][r])
            worse = np.zeros(len(m), bool)
            for s in range(i, j):
                axis = abs(V[s+1]-V[s])[r]
                worse = np.where(axis == aa, False, np.where(axis == bb, True, worse))
            good &= ~worse
        np.add.at(triples, r[good], 1)
        np.add.at(shared, r[good & same_middle], 1)
    return pairs, triples, shared


def charge(V, i, j, d):
    rows, w, z = candidates(V, i, j, d)
    out = np.zeros_like(V[0])
    if not len(rows):
        return out
    X = [x[rows] for x in V]
    m, n, a = leg(X, i, j, w, z, False, d)
    r, t, b = leg(X, i, j, z, w, True, d)
    assert np.all((a <= n) & (b <= t))
    assert np.all((m <= 6) & (r <= 6) & (n <= 8) & (t <= 8) & (a <= 3) & (b <= 3))
    val = PRICE[d][m,n,a,r,t,b]
    for u, v in [(m, n), (r, t)]:
        # Keep the cumulative charge of every leg within both limits.
        h = u if d == 2 else v
        val = np.minimum(val, BUDGET[d][h+1]-BUDGET[d][h])
        room = ALL_LIMIT - BUDGET[2][u] - BUDGET[3][v]
        val = np.minimum(val, np.maximum(room, 0))
    np.add.at(out, rows, val)
    return out


def refund(V,i,j,w,z,d):
    # The amount charged for a possible false detour is bounded
    # from above by considering only guaranteed earlier pair conflicts.
    a,b = np.zeros_like(w),np.zeros_like(w)
    for g in range(2,j-i,2):
        l,r = adjacent(V[i+g]-w),adjacent(V[j-g]-z)
        if g==2:
            if not (d==3 and j-i==3):
                l &= prefer(V,i,w)>0
            r &= prefer(V,j-g,z)>0
        a += l
        b += r
    assert np.all((a<=6)&(b<=6))
    return np.minimum(PRICE[d][a,0,0,b,0,0],
                      ALL_LIMIT-BUDGET[2][np.maximum(a,b)])


def chords(V):
    """Chord cost minus refunds for shorter intervals inside this chord."""
    n = len(V)-1
    result = np.zeros_like(V[0])
    rows = np.flatnonzero(adjacent(V[0]-V[-1]))
    if not len(rows):
        return result
    X = [x[rows] for x in V]
    cost = np.full(len(rows), COST_CHORD, np.int32)
    for rev, Y in enumerate([X, X[::-1]]):
        # A provisional shortcut uses Y[n] as the internal vertex next
        # to Y[0]. It cannot have seen Y[n] in its guard.
        top = np.zeros_like(cost)
        pairs = np.zeros_like(cost)
        triples = np.zeros_like(cost)
        for g, guards in PAIR_GUARDS.items():
            if n-g <= guards[0 if rev else 1]:
                continue
            possible = adjacent(Y[n]-Y[g])
            if g == 2 and rev:
                possible &= prefer(X, n-g, Y[n]) >= 0
            pairs += possible
            sel = np.flatnonzero(possible)
            if len(sel):
                prefix = [v[sel] for v in X]
                i = n-g if rev else 0
                top[sel] += refund(prefix,i,i+g,Y[n][sel],Y[n][sel],2)
        for g, guards in TRIPLE_GUARDS.items():
            guard = guards[0 if rev else 1]
            if n-g <= guard:
                continue
            r, u = neighbours(Y[n], Y[g])
            good = np.ones(len(r), bool)
            for k in range(0, g+guard+1, 2):
                good &= u != Y[k][r]
            if g == 3 and rev:
                good &= prefer([v[r] for v in X[:n-g+2]], n-g, u) >= 0
            np.add.at(triples, r[good], 1)
            h = r[good]
            if len(h):
                i = n-g if rev else 0
                ar,br = (u[good],Y[n][h]) if rev else (Y[n][h],u[good])
                np.add.at(top,h,refund([v[h] for v in X],i,i+g,ar,br,3))
        cost -= np.minimum(top,np.minimum(ALL_LIMIT, BUDGET[2][pairs]+BUDGET[3][triples]))
    # Reserve both reverse radial budgets when the other end of the
    # provisional interval may be more than 14 steps from this chord.
    if n > 7:
        cost -= 2*TRIPLE_LIMIT
    assert np.all(cost >= 0)
    result[rows] = cost
    return result


def reverse_refunds(V):
    """Triples using one of the reverse legs of a chord of gap <=7."""
    n = len(V)-1
    rows, u = neighbours(V[0], V[n])
    X = [x[rows] for x in V]
    out = np.zeros_like(V[0])
    for g, (left, right) in TRIPLE_GUARDS.items():
        for Y, guard in [(X, right), (X[::-1], left)]:
            if not guard < n-g <= 7:
                continue
            good = adjacent(Y[n]-Y[g])
            if g==3 and Y is not X:
                good &= prefer(X,n-g,Y[n]) >= 0
            for k in range(1, g+guard+1, 2):
                good &= u != Y[k]
            if np.any(good):
                A = [v[good] for v in X]
                ar,br = u[good],Y[n][good]
                if Y is X:
                    limit = refund(A,0,g,ar,br,3)
                else:
                    limit = refund(A,n-g,n,br,ar,3)
                np.add.at(out,rows[good],np.minimum(limit,BUDGET[3][1]))
    return out


def nearby(V):
    """Two genuine triples with a common middle arc and union span <=13."""
    n = len(V)-1
    rows, w, z = candidates(V, 0, n, 3)
    count = np.zeros_like(V[0])
    if not len(rows):
        return count
    X = [x[rows] for x in V]
    pairs = np.zeros_like(w)
    for k in range(n-3, 1, -2):
        if n-k > SPAN:
            break
        possible = adjacent(X[k]-w)
        if n-k == 3:
            possible &= prefer(X, k, w) >= 0
        for j in range(3, min(k+3, SPAN, n-2)+1, 2):
            pair = possible & adjacent(X[j]-z)
            if j-k == 3:
                pair &= prefer(X,k,w) <= 0
            pairs += pair
    np.add.at(count, rows, pairs)
    return count*CORRECTION


def distant(V,g):
    """Union span >=15 and source separation g in {6,8,10,12,14}."""

    count = np.zeros_like(V[0])
    rows, w = neighbours(V[0], V[g])
    good = np.ones(len(w), bool)
    for k in range(1, len(V), 2):
        good &= w != V[k][rows]
    rows, w = rows[good], w[good]
    if not len(w):
        return count
    X = [x[rows] for x in V]
    z = w[:, None]+STEP
    valid = np.ones_like(z, dtype=bool)
    for k in range(0, len(V), 2):
        valid &= z != X[k][:, None]
    seen = np.zeros_like(z)
    possible = np.zeros_like(w)
    for j in TRIPLE_GUARDS:
        via = adjacent(z-X[j][:, None])
        seen += via
        possible += np.any(via & valid, axis=1)
    later = sum(g+t >= 15 for t in TRIPLE_GUARDS)
    multi = np.sum(seen*np.minimum(later, 5-seen)*valid, axis=1)
    np.add.at(count, rows, np.minimum(possible*later, multi).astype(np.int32))
    return count*CORRECTION


def projected_refund(V):
    """Cover a gap-seven chord and gap-nine detour using 14 of 16 steps."""
    out = np.zeros_like(V[0])
    for rev,Y in enumerate((V,V[::-1])):
        rows = np.flatnonzero(adjacent(Y[0]-Y[7]) & (distance(Y[14]-Y[0])<=4))
        if not len(rows):
            continue
        X = [x[rows] for x in Y]
        a = adjacent(X[9]-X[0])
        if not rev:
            a &= prefer(X[5:],2,X[0]) >= 0
        else:
            a &= prefer(X[::-1],5,X[0]) > 0
        # guaranteed counted pairs
        u = a.astype(np.int32) + adjacent(X[11]-X[0]) + adjacent(X[13]-X[0])

        # The other internal vertex must be adjacent to the chord end
        # and within three steps of site 14. The triple guard excludes
        # sites 5 through 14 from this choice.
        z = X[0][:,None]+STEP
        possible = distance(z-X[14][:,None]) <= 3
        for j in range(5,15,2):
            possible &= z != X[j][:,None]
        count = np.sum(possible,axis=1)
        room = ALL_LIMIT-BUDGET[2][u]
        one = np.minimum(room, PRICE[3][u,0,0,0,0,0])
        two = np.minimum(np.maximum(0,room-BUDGET[3][1]), PRICE[3][u,1,0,0,0,0])
        out[rows] += (count >= 1)*one + (count >= 2)*two
    return out


def incremental_cost(n, V):
    """Contributions using this full window of n steps, charged at its end."""
    out = np.zeros_like(V[0])
    for d, rules in [(2, PAIR_GUARDS), (3, TRIPLE_GUARDS)]:
        for gap, (left, right) in rules.items():
            if left+gap+right == n:
                out += charge(V, left, n-right, d)
    if n % 2:
        out += chords(V)
        if 5 <= n <= 13:
            out -= nearby(V)
        if n == 9:
            out -= distant(V,6)+distant(V,8)
    elif n >= 6:
        out -= reverse_refunds(V)
        if n == 14:
            out -= projected_refund(V)
        if n >= 10:
            out -= distant(V,n)
    return out


def recoding_table():
    # The canonical basis scans the word from newest to oldest. A fresh
    # last step selects and possibly reverses the new first coordinate.
    tab = np.arange(4096, dtype=np.uint64)
    out = []
    for s in map(int, MOVES):
        block = 0
        for k in range(0, 12, 3):
            old = (tab >> k) & 7
            shifted = np.where(old//2 == s//2, (old ^ s) & 1,
                               np.where(old//2 < s//2, old+2, old))
            block = block + (shifted << k)
        out.append(block)
    return np.array(out, dtype=np.uint64)


def extend(w, j, length, recode):
    new = np.zeros_like(w)
    for k in range(0, 3*length, 12):
        new |= recode[j, (w >> k) & 4095] << k
    # The newest direction is 0 and takes the low three bits.
    return (new & ((1 << (3*length))-1)) << 3


def walk(w, length):
    origin = np.zeros(len(w), dtype=np.int32)
    sites = [origin]
    used = np.zeros_like(origin)
    for k in range(3*length-3, -1, -3):
        s = ((w >> k) & 7).astype(np.int32)
        sites.append(sites[-1]+STEP[s])
        used = np.maximum(used, (s >> 1)+1)
    return sites, used


def transfer():
    # Row 0 kills invalid continuations. Row 1 is the one-step walk.
    # Includes short prefix rows and one zero sentinel.
    size = 18103793
    chunk = 1 << 15
    dest = np.zeros((size, 5), np.int32)
    cost = np.zeros_like(dest)
    word = np.array([0], np.uint64)
    parent = np.array([0], np.int32)
    left, right = 1, 2
    recode = recoding_table()
    for length in range(1, CHORD+1):
        if length == BASE:
            first = left
        n = length+1
        words, parents = [], []
        end = right
        for t in range(left, right, chunk):
            stop = min(t+chunk, right)
            sl = slice(t, stop)
            w = word[t-left:stop-left]
            f = parent[t-left:stop-left]  # remove the oldest step
            sites, used = walk(w, length)
            dest[sl] = dest[f]
            cost[sl] = cost[f]
            land = sites[-1][:, None]+STEP[MOVES]
            dest[sl][land == 0] = 0
            active = (land != 0)
            if length > 1:
                active &= dest[sl] != 0

            # Generate just one representative for steps on unused axes.
            canon = ((MOVES[None, :]//2 < used[:, None]) |
                     (MOVES[None, :] == 2*used[:, None]))
            if n > BASE:
                eligible = distance(land) <= CHORD+2-n
                if n == 13:
                    # One end of the 7+9 projection may be a move away.
                    eligible |= (distance(land) == 5) & (
                        adjacent(sites[7])[:,None] |
                        (distance(land-sites[7][:,None]) == 2))
                # Some provisional windows finish on an extension even
                # though we will retain only a shorter suffix.
                if n in (13,14,15):
                    a,b = np.nonzero(active & canon & ~eligible)
                    if len(a):
                        V = [x[a] for x in sites]+[land[a,b]]
                        cost[t+a,b] += incremental_cost(n,V)
                active &= eligible
            i, j = np.nonzero(active & canon)
            if len(i) and n <= CHORD:
                V = [x[i] for x in sites]+[land[i, j]]
                cost[t+i, j] += incremental_cost(n, V)
                prev = dest[f[i], j]
                if n == 2:
                    prev[:] = 1
                else:
                    assert np.all((prev >= left) & (prev < right))
                words.append(extend(w[i], j, length, recode))
                parents.append(prev)
                assert end+len(i) <= size
                dest[t+i, j] = np.arange(end, end+len(i), dtype=np.int32)
                end += len(i)

            # These directions still contribute separately to the sum.
            for line in (cost, dest):
                seg = line[sl]
                for a in (1, 2):
                    ix = (used == a)
                    seg[ix, 2*a:] = seg[ix, 2*a-1, None]
        if n > CHORD:
            break
        word, parent = np.concatenate(words), np.concatenate(parents)
        del words, parents
        left, right = right, end
    assert right == size and first == 1117894
    return first, dest, cost


def exp_upper(x):
    # Upper bound on exp(-x) on [-1,2].
    def series(y, n):
        value = F(1)
        for k in range(n, 0, -1):
            value = 1-y*value/k
        return value

    if x >= 0:
        return series(x, 18)
    den = series(-x, 17)
    assert den > 0
    return 1/den


def make_weights(cost):
    # Split c into 10000*h+l, l in [0,9999]. Round each factor upwards.
    hi = np.array([ceil(SCALE*P*exp_upper(F(h, 1000)))
                   for h in range(-1000, 2001)], dtype=np.int64)
    lo = np.array([ceil(SCALE*exp_upper(F(l, MILLION)))
                   for l in range(10000)], dtype=np.int64)
    assert min(hi.min(), lo.min()) > 0 and max(hi.max(), lo.max()) <= SCALE
    assert -MILLION <= cost.min() and cost.max() <= 2*MILLION
    for t in range(0, len(cost), 1 << 17):
        b = cost[t:t+(1 << 17)]
        h, l = np.divmod(b, 10000)
        b[:] = (hi[h+1000]*lo[l]+SCALE-1)//SCALE


def lower_bound():
    first, dest, weight = transfer()
    print("Active states:", len(dest)-first, "signed cost range:",
          weight.min(), weight.max(), file=sys.stderr, flush=True)
    make_weights(weight)
    # Only a strict componentwise contraction in integers certifies P.
    # The sentinel for invalid moves, index zero, has value zero.
    v = np.full(len(dest), 1 << 30, dtype=np.int64)
    v[:first] = 0
    u = v.copy()
    rows = 1 << 16
    for iteration in range(45):
        assert v[first:].min() > 0 and v.max() < (1 << 32)
        slack = 1 << 62
        for t in range(first, len(dest), rows):
            sl = slice(t, t+rows)
            ids = dest[sl]
            if iteration == 0:
                assert np.all((ids == 0) | ((ids >= first) & (ids < len(dest))))
            total = (weight[sl]*v[ids]).sum(axis=1, dtype=np.int64)
            slack = min(slack, int((SCALE*v[sl]-total).min()))
            u[sl] = 1 + total//SCALE
        if iteration >= 31 and slack > 0:
            # Extract a uniform ratio directly from the unrounded products.
            saving = SCALE
            for t in range(first, len(dest), rows):
                sl = slice(t,t+rows)
                total = (weight[sl]*v[dest[sl]]).sum(axis=1, dtype=np.int64)
                saving = min(saving, int(((SCALE*v[sl]-total)//v[sl]).min()))
            rho = F(SCALE-saving,SCALE)
            assert 0 < rho < 1
            # Independent thinning along the first n edges of a geodesic.
            # Leave a strict margin at the reported decimal endpoint.
            low = F(ceil(MILLION*P/rho)-1, MILLION)
            assert P <= low < 1 and rho*low < P
            print("Base probability", P, "sweep", iteration+1,
                  "minimum slack", slack, "ratio bound", rho,
                  "vector range", v[first:].min(), v.max(),
                  "decay factor", rho*low/P, file=sys.stderr)
            return low
        u, v = v, u
    raise AssertionError("No strict contraction")


if __name__ == "__main__":
    import json
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    low = lower_bound()
    high = F('0.3472964')
    # Published comparison with triangular bond percolation.
    assert 0 < high < F(1,2) and high**3 - 3*high + 1 < 0
    print(json.dumps({"interval": [str(low), str(high)]}))
