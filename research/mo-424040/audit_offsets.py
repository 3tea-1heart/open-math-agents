"""Independent audits of both parity offsets and the compressed subgraph."""
from fractions import Fraction
from itertools import permutations, product, groupby
from math import ceil
import sys

X, Y, G = (Fraction(x, 10**12) for x in (1685018324890,916125949427,839286755214))
D, M = 10**9, 2382975780
E = (1, 1)


def moves(state, parity, d):
    u, v = state
    if state == E:
        return ([] if d else [E]) + [(2 + parity, 2 + parity)]
    top = 1 << (u.bit_length() - 1)
    add = (1 + parity) * top
    out = [(u + add, v + add)]
    if u % 2 == (parity ^ d):
        out.append((u // 2 + add // 2, v))
    if v % 2 == (parity ^ d):
        out.append((u, v // 2 + add // 2))
    if u % 2 == v % 2 == (parity ^ d):
        out.append((u // 2, v // 2))
    return out


def weight(s, parity, d):
    h = s[0].bit_length() - 1
    z = G ** h
    if h:
        for u in s:
            bits = [(u >> j) & 1 for j in range(h)]
            r = sum(i == j for i, j in zip(bits, bits[1:]))
            z *= X ** (int(bits[0] == (parity ^ d)) - r) * Y ** int(bits[-1] == parity)
    return z


def audit_upper(d):
    budgets = []
    for h in range(4):
        for s in product(range(1 << h, 2 << h), repeat=2):
            budgets.append(sum(ceil(D * weight(t, 0, d) / weight(s, 1, d))
                               for t in moves(s, 1, d)))
    assert max(budgets) <= M
    print("offset", d, "largest rounded budget", max(budgets))


def direct(n):
    a321 = a123 = 0
    for odds in permutations(range(1, n+1, 2)):
        for evens in permutations(range(2, n+1, 2)):
            a = [0] * n
            a[::2], a[1::2] = odds, evens
            a321 += all(max(a[:j]) < a[j] or a[j] < min(a[j+1:]) for j in range(1,n-1))
            a123 += all(min(a[:j]) > a[j] or a[j] > max(a[j+1:]) for j in range(1,n-1))
    return a321, a123


def audit_small():
    layers = [{E: 1}, {E: 1}]
    compressed = [{"": 1}, {"": 1}]
    print("n 321 opposite-parity-321 123")
    for n in range(12):
        a, b = (v.get(E, 0) for v in layers)
        assert (a, a if n % 2 else b) == direct(n)
        assert [a, b] == [v.get("", 0) for v in compressed]
        print(n, a, b, a if n % 2 else b)
        for d in range(2):
            nxt = {}
            for s, k in layers[d].items():
                for t in moves(s, (n+1) % 2, d):
                    nxt[t] = nxt.get(t, 0) + k
            layers[d] = nxt
            nxt = {}
            for w, k in compressed[d].items():
                for t in edges(w, d):
                    if len(t) <= 11-(n+1):
                        nxt[t] = nxt.get(t, 0) + k
            compressed[d] = nxt


# Independent string version of the walk in mafei-12's proof-en.md (sections 2, 4).
def cost(w):
    if not w:
        return 0
    runs = [len(list(group)) for _, group in groupby(w)]
    if w[0] == "1":
        runs.insert(0, 0)
    runs[0] += len(w)
    return len(w) + len(runs)-1 + sum(x % 2 for x in runs[:-1])


def edges(w, d=0):
    if w.startswith("0"):
        yield w[1:]
        if (len(w)-len(w.lstrip("0"))) % 2:
            yield "0"+w
    u = "".join("1" if b == "0" else "0" for b in w)
    c = "0" if d else "1"
    if len(w) % 2 != d:
        yield u+c
        if (len(u)-len(u.rstrip(c))) % 2:
            yield u+c*3
    else:
        yield u
        yield u+c*2


def exact_baseline():
    words, index, rows = [""], {"": 0}, []
    for w in words:
        row = []
        for t in edges(w):
            if cost(t) <= 30:
                if t not in index:
                    index[t] = len(words)
                    words.append(t)
                row.append(index[t])
        rows.append(row+[-1]*(4-len(row)))
    assert len(rows) == 132105
    v = [1]+[0]*len(rows)
    for _ in range(269):
        v = [v[a]+v[b]+v[c]+v[d] for a,b,c,d in rows]+[0]
    assert v[0] > 0
    assert all(100000*(v[a]+v[b]+v[c]+v[d]) >= 230001*v[i]
               for i,(a,b,c,d) in enumerate(rows))
    print("cutoff 30, unscaled root", v[0])


if __name__ == "__main__":
    audit_small()
    audit_upper(0)
    audit_upper(1)
    if "--baseline" in sys.argv:
        exact_baseline()
