"""Independent integer audit of QueueBounds.lean. Python 3.10+, no packages."""
from fractions import Fraction
from itertools import permutations, product
from math import ceil
from pathlib import Path

P, D, M = 2251893, 1000000, 2383200
X, Y, G = Fraction(169, 100), Fraction(9164, 10000), Fraction(8344, 10000)
E = (1, 1)  # two sentinel bits, FIFO head at the low end


def moves(state, parity):
    u, v = state
    if state == E:
        return [E, (2 + parity, 2 + parity)]
    top = 1 << (u.bit_length() - 1)
    add = (1 + parity) * top
    out = [(u + add, v + add)]
    if u % 2 == parity:
        out.append((u // 2 + add // 2, v))
    if v % 2 == parity:
        out.append((u, v // 2 + add // 2))
    if u % 2 == v % 2 == parity:
        out.append((u // 2, v // 2))
    return out


def flip(state):
    return tuple(x ^ ((1 << (x.bit_length() - 1)) - 1) for x in state)


def audit_lower():
    # Store absolute parities with the next index taken to be odd.
    graph = {}
    todo = [E]
    while todo:
        s = todo.pop()
        if s in graph:
            continue
        graph[s] = [flip(z) for z in moves(s, 1) if z[0] < 512]
        todo.extend(graph[s])
    x = {s: int(s == E) for s in graph}
    for _ in range(160):
        x = {s: sum(x[t] for t in row) for s, row in graph.items()}
    assert x[E] > 0
    ratios = [Fraction(sum(x[t] for t in graph[s]), z) for s, z in x.items() if z]
    assert min(ratios) >= Fraction(P, D)
    print("height 8:", len(graph), "states,", len(ratios), "positive entries")
    print("v(empty) =", x[E], "  floor(10^6 min ratio) =", int(D * min(ratios)))


def weight(state, parity):
    h = state[0].bit_length() - 1
    z = G ** h
    if h:
        for u in state:
            bits = [(u >> j) & 1 for j in range(h)]
            r = sum(i == j for i, j in zip(bits, bits[1:]))
            z *= X ** (int(bits[0] == parity) - r) * Y ** int(bits[-1] == parity)
    return z


def audit_upper():
    # At depth 3, first, second and last bits vary independently.
    budgets = []
    for h in range(4):
        for s in product(range(1 << h, 2 << h), repeat=2):
            budgets.append(sum(ceil(D * weight(t, 0) / weight(s, 1)) for t in moves(s, 1)))
    assert max(budgets) <= M
    print("largest rounded budget =", max(budgets))


def direct(n):
    good = 0
    for odds in permutations(range(1, n + 1, 2)):
        for evens in permutations(range(2, n + 1, 2)):
            a = [0] * n
            a[::2], a[1::2] = odds, evens
            # Test the middle element of a decreasing triple directly.
            if all(max(a[:j]) < a[j] or a[j] < min(a[j+1:]) for j in range(1, n-1)):
                good += 1
    return good


def audit_small():
    ref = dict(map(int, row.split()) for row in
               Path(__file__).with_name("counts-0-50.txt").read_text().splitlines())
    counts = {E: 1}
    for n in range(12):
        assert counts.get(E, 0) == direct(n) == ref[n], n
        new = {}
        for s, k in counts.items():
            for t in moves(s, (n+1) % 2):
                new[t] = new.get(t, 0) + k
        counts = new
    print("n = 0..11: direct permutations, FIFO returns and table agree")


if __name__ == "__main__":
    audit_small()
    audit_upper()
    audit_lower()
