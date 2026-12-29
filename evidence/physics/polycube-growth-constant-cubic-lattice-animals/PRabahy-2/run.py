# SPDX-License-Identifier: Apache-2.0
"""Certified lower bound for the growth constant of fixed polycubes. Method, proof and credits: README.md.

Everything before the line "everything from here on is part of the proof" only proposes data (which states to keep,
where each move goes, two vectors). The functions audit, ladder_counts and prove then check that data exactly."""
import os
for _v in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[_v] = "1"
import base64, json, sys, time, zlib
from fractions import Fraction
import numpy as np

A, B, RUNS = 31, 38, 6            # steps 1, A, B on the integers; at most RUNS runs in a stored state
G = B - A
SH = 11                           # a stored key is (mask << SH) | word number
U32, U64 = np.uint32, np.uint64
MT = np.uint64                    # the type of a mask
T0 = time.monotonic()


def log(*a):
    print("%7.1f" % (time.monotonic() - T0), *a, file=sys.stderr, flush=True)


# ---------------------------------------------------------------- run words
# A mask is a set of positions 0..B-1. Its runs are its maximal intervals, from low to high. A word gives
# each run the number of its block, blocks numbered by first appearance.
WORDS = [()]
_i = 0
while _i < len(WORDS):
    if len(WORDS[_i]) < RUNS + 1:
        WORDS += [WORDS[_i] + (c,) for c in range(1, max(WORDS[_i], default=0) + 2)]
    _i += 1
NUM = {w: i for i, w in enumerate(WORDS)}
LEN = np.array([len(w) for w in WORDS], np.uint8)
FIRST = [int(np.searchsorted(LEN, r)) for r in range(RUNS + 3)]   # words with r runs are FIRST[r]:FIRST[r+1]
STORED = FIRST[RUNS + 1]


def canon(w):
    s = {}
    return NUM[tuple(s.setdefault(c, len(s) + 1) for c in w)]


def tables():
    occ = np.zeros((2, 2, 2, RUNS + 1, STORED), np.uint16)
    vac = np.zeros((2, STORED), np.uint16)
    erase = np.zeros((RUNS + 1, len(WORDS)), np.uint16)
    for i, w in enumerate(WORDS):
        for j, c in enumerate(w):
            if w.count(c) > 1:
                erase[j, i] = canon(w[:j] + w[j + 1:])
        if not 0 < i < STORED:
            continue
        vac[0, i], vac[1, i] = i, erase[0, i]
        for first in (0, 1):
            for drop in range(first + 1):
                for last in (0, 1):
                    for mid in range(len(w) + 1):
                        j = {w[0]} if first else set()
                        if last:
                            j.add(w[-1])
                        if mid:
                            j.add(w[mid - 1])
                        n = tuple(0 if c in j else c for c in w[drop:]) + (() if last else (0,))
                        occ[first, drop, last, mid, i] = canon(n)
    return occ, vac, erase


OCC, VAC, ERASE = tables()


def starts(m):
    return m & ~(m << MT(1))


# ---------------------------------------------------------------- heuristic part: which states to keep
def unpack_model(t):
    """Tables for a pairwise score: word, (runs, contacts), byte pairs of the mask, runs, pairs of runs."""
    t = t.astype(np.float64)
    cut = np.cumsum([0, 2048, 256, B, B * B, B * B, 32 * (B - 4), 16 * (A - 1), 16 * (G - 1)])
    word, rc, pos, same, diff, w5, q6, qa = (t[cut[i]:cut[i + 1]] for i in range(8))
    same, diff = same.reshape(B, B), diff.reshape(B, B)
    w5, q6, qa = w5.reshape(-1, 32), q6.reshape(-1, 16), qa.reshape(-1, 16)
    nb = (B + 7) // 8
    bit = ((np.arange(256)[:, None] >> np.arange(8)) & 1).astype(np.float64)
    x = np.arange(65536, dtype=np.int64)
    p = np.zeros(8 * nb)
    p[:B] = pos
    d = np.zeros((8 * nb, 8 * nb))
    d[:B, :B] = diff
    pairs = []
    for a in range(nb):
        for b in range(a + 1, nb):
            full = ((x & 255) << (8 * a)) | ((x >> 8) << (8 * b))
            tab = (bit @ d[8 * a:8 * a + 8, 8 * b:8 * b + 8] @ bit.T).T.ravel()   # index lo + 256 hi

            def mine(ps):
                s = sorted({q >> 3 for q in ps})
                if len(s) == 1:
                    s = [s[0], s[0] + 1] if s[0] < nb - 1 else [nb - 2, nb - 1]
                return s == [a, b]
            for i in range(B - 4):
                if mine(range(i, i + 5)):
                    tab += w5[i][(full >> i) & 31]
            for i in range(A - 1):
                if mine((i, i + 1, i + G, i + G + 1)):
                    tab += q6[i][((full >> i) & 3) + 4 * ((full >> (i + G)) & 3)]
            for c, v in ((a, x & 255), (b, x >> 8)):
                if (a, b) == ((c, c + 1) if c < nb - 1 else (nb - 2, nb - 1)):
                    tab += bit[v] @ p[8 * c:8 * c + 8]
                    e = d[8 * c:8 * c + 8, 8 * c:8 * c + 8]
                    tab += np.einsum("ij,jk,ik->i", bit[v], e, bit[v])
            pairs.append((8 * a, 8 * b, tab.astype(np.float32)))
    y = np.arange(1 << (2 * G))                          # positions 0..G-1 and A..B-1
    ends = sum(qa[i][((y >> i) & 3) + 4 * ((y >> (G + i)) & 3)] for i in range(G - 1)).astype(np.float32)
    run = np.zeros(NR, np.float32)
    ind = np.zeros((NR, B))
    for s in range(B):
        for l in range(1, min(32, B + 1 - s)):
            ind[s * 32 + l, s:s + l] = 1
    e = same - diff
    for k in range(NR):
        run[k] = ind[k] @ np.triu(e, 1) @ ind[k]
    cross = (ind @ e @ ind.T).astype(np.float32)
    return word.astype(np.float32), rc.astype(np.float32).ravel(), (pairs, ends), run, cross


NR = 32 * B
CAPS = (0, 12, 13, 12, 12, 9, 8)          # most contacts of a stored mask with 1, 2, ... runs
BIG = np.float32(1 << 20)


def all_masks():
    """The masks with few runs and contacts, in increasing order, in chunks."""
    cap = np.array(CAPS + (0,), np.uint8)

    def grow(m, steps):
        for _ in range(steps):
            z = ((m[:, None] << MT(1)) | np.array([0, 1], MT)).ravel()
            r = np.bitwise_count(starts(z))
            m = z[(r <= RUNS) & (np.bitwise_count(z) <= cap[np.minimum(r, RUNS + 1)])]
        return m
    head = grow(np.zeros(1, MT), B - 24)
    for lo in range(0, len(head), 8):
        m = grow(head[lo:lo + 8], 24)
        for k in range(0, len(m), 1 << 17):
            z = m[k:k + (1 << 17)]
            yield z[z != 0]


def base_score(model, m, rid, nr):
    word, rc, pairs, run, cross = model
    s = rc[(nr.astype(np.intp) << 5) + np.bitwise_count(m)]
    pairs, ends = pairs
    s = s + ends[(m & MT((1 << G) - 1)) | ((m >> MT(A)) << MT(G))]
    for a, b, tab in pairs:
        s = s + tab[((m >> MT(a)) & MT(255)) | (((m >> MT(b)) & MT(255)) << MT(8))]
    for c in rid:
        s += run[c]
    return s


def run_ids(m, r):
    out, rest = [], m.copy()
    for _ in range(r):
        u = rest & (~rest + MT(1))
        s = rest + u
        e = s & ~rest & (~(s & ~rest) + MT(1))       # first vacancy above the run
        out.append((np.bitwise_count(u - MT(1)).astype(np.intp) << 5) + np.bitwise_count(e - u))
        rest &= ~(e - u)
    return out


def choose(keep, value, bias):
    """All (mask, word) with positive score, in increasing order of key, and a first guess of their values."""
    group = {}
    for r in range(1, RUNS + 1):
        ws = WORDS[FIRST[r]:FIRST[r + 1]]
        ij = [(i, j) for j in range(r) for i in range(j)]
        S = np.array([[w[i] == w[j] for w in ws] for i, j in ij], np.float32).reshape(len(ij), len(ws))
        group[r] = (ij, S, keep[0][FIRST[r]:FIRST[r + 1]], value[0][FIRST[r]:FIRST[r + 1]])
    # one allocation each, filled in place (memory that is never written costs nothing)
    table, v = np.empty(CAPACITY, U64), np.empty(CAPACITY, np.float32)
    table[0] = v[0] = 0
    n = 1
    seen = 0
    for m0 in all_masks():
        seen += len(m0)
        n0 = np.bitwise_count(starts(m0))
        ks, vs = [], []
        for r in range(1, RUNS + 1):
            m = m0[n0 == r]
            if not len(m):
                continue
            ij, S, kw, vw = group[r]
            rid = run_ids(m, r)
            nr = np.full(len(m), r)
            b = base_score(keep, m, rid, nr) + np.float32(bias)
            D = np.empty((len(m), len(ij)), np.float32)
            V = np.empty_like(D)
            for k, (i, j) in enumerate(ij):
                at = rid[i] * NR + rid[j]
                D[:, k] = keep[4].take(at)
                V[:, k] = value[4].take(at)
                # a pair of contacts at distance A forces equal blocks
                si, li, sj, lj = rid[i] >> 5, rid[i] & 31, rid[j] >> 5, rid[j] & 31
                f = (si + A < sj + lj) & (sj < si + A + li)
                D[f, k] += BIG
                b[f] -= BIG
            # skip masks for which no word can score
            best = b + kw.max() + np.maximum(D, 0).sum(axis=1)
            t = np.flatnonzero(best > 0)
            if not len(t):
                continue
            score = D[t] @ S if len(ij) else np.zeros((len(t), 1), np.float32)
            score += kw
            row, w = np.nonzero(score > -b[t][:, None])
            t = t[row]
            ks.append((m[t].astype(U64) << U64(SH)) | (w + FIRST[r]).astype(U64))
            bv = base_score(value, m, rid, nr)
            vs.append(bv[t] + vw[w] + (np.einsum("ij,ij->i", V[t], S.T[w]) if len(ij) else np.float32(0)))
        if not ks:
            continue
        k = np.concatenate(ks)
        o = np.argsort(k)
        table[n:n + len(k)] = k[o]
        v[n:n + len(k)] = np.exp(np.concatenate(vs)[o] / np.float32(UNIT))
        n += len(k)
    log("candidate masks", seen)
    table, v = table[:n], v[:n]
    seed = U64((1 << (B - 1 + SH)) | 1)
    if table[np.searchsorted(table, seed)] != seed:
        raise ValueError("the starting state is not stored")
    return table, v


# ---------------------------------------------------------------- heuristic part: where each move goes
def literal(keys):
    """The two exact moves in the coding by words (used for proposing only)."""
    m = (keys >> U64(SH)).astype(MT)
    w = (keys & U64((1 << SH) - 1)).astype(np.intp)
    first = (m & MT(1)).astype(np.intp)
    drop = ((m & MT(3)) == 1).astype(np.intp)
    last = (m >> MT(B - 1)).astype(np.intp)
    mid = np.bitwise_count(starts(m) & MT((2 << (B - A)) - 1)) * ((m >> MT(B - A)) & MT(1)).astype(np.uint8)
    wv = VAC[drop, w]
    return (m >> MT(1), wv), ((m >> MT(1)) | MT(1 << (B - 1)), OCC[first, drop, last, mid, w])


def pack(m, w):
    return (m.astype(U64) << U64(SH)) | w.astype(U64)


def find(table, k):
    at = np.searchsorted(table, k)
    np.minimum(at, len(table) - 1, out=at)
    at[table[at] != k] = 0
    return at


def route(table, val, m, w, wide, depth=4):
    """For states that are not stored: a stored simplification of large value. Level d + 1 forgets one more contact
    than level d and is tried where nothing was found so far (for wide: level 2 is tried everywhere)."""
    n = len(m)
    best = np.zeros(n, np.intp)
    bv = np.zeros(n, np.float32)
    who, least = np.arange(n), np.zeros(n, np.int8)     # least: removals are made in one order only
    for d in range(depth):
        nm, nw, nh, nl = [], [], [], []
        rest = m
        for j in range(RUNS + 1):
            u = rest & (~rest + MT(1))
            s = rest + u
            e = s & ~rest                               # the vacancy above the run that starts at u
            single = (e >> MT(1)) == u
            er = ERASE[j, w]
            for part in (0, 1):
                ok = (u != 0) & (least <= 2 * j + part)
                if part == 0:
                    t = np.flatnonzero(ok & (~single | (er != 0)))
                    y, z = m[t] ^ u[t], np.where(single[t], er[t], w[t])
                else:
                    t = np.flatnonzero(ok & ~single)
                    y, z = m[t] ^ (e[t] >> MT(1)), w[t]
                if not len(t):
                    continue
                f = np.zeros(len(t), np.intp)
                g = np.flatnonzero(LEN[z] <= RUNS)
                f[g] = find(table, pack(y[g], z[g]))
                h = who[t]
                x = val[f]
                o = np.flatnonzero(x > bv[h])
                if d:                                   # one state may occur several times: best last
                    o = o[np.argsort(x[o], kind="stable")]
                bv[h[o]], best[h[o]] = x[o], f[o]
                if d + 1 < depth:
                    q = np.flatnonzero(f == 0)
                    nm.append(y[q])
                    nw.append(z[q])
                    nh.append(h[q])
                    nl.append(np.full(len(q), 2 * j + part, np.int8))
            rest = rest & ~(e - u)
        if not nh:
            break
        m, w, who, least = map(np.concatenate, (nm, nw, nh, nl))
        if d or not wide:
            q = best[who] == 0
            m, w, who, least = m[q], w[q], who[q], least[q]
        if not len(who):
            break
    return best


def propose_moves(table, val, s, again, chunk=1 << 15):
    n = len(table)
    moved = 0
    for lo in range(1, n, chunk):
        sl = slice(lo, min(lo + chunk, n))
        for c, (m, w) in enumerate(literal(table[sl])):
            k = pack(m, w)
            k[w == 0] = 0
            if again:
                at = s[c, sl].astype(np.intp)
                at[table[at] != k] = 0
            else:
                at = find(table, k)
            t = np.flatnonzero((at == 0) & (w != 0))
            if len(t):
                at[t] = route(table, val, m[t], w[t].astype(np.intp), again)
                moved += len(t)
            s[c, sl] = at
    s[:, 0] = 0
    log("moves simplified", moved, "of", 2 * n)


def spans(cuts, size=1 << 16):
    return [slice(i, min(i + size, hi)) for lo, hi in zip(cuts[:-1], cuts[1:]) for i in range(lo, hi, size)]


def sweeps(x, s, seed, sp, count, R, r):
    """x <- (x[D] + R x[E]) / r in place, rows in increasing order; returns the growth of the last sweep."""
    a, b = np.empty(1 << 16, np.float32), np.empty(1 << 16, np.float32)
    f, g = np.float32(1 / r), np.float32(R / r)
    for k in range(count):
        old = float(x[seed])
        for sl in sp:
            n = sl.stop - sl.start
            x.take(s[1, sl], out=a[:n], mode="clip")
            x.take(s[0, sl], out=b[:n], mode="clip")
            a[:n] *= f
            b[:n] *= g
            np.add(a[:n], b[:n], out=x[sl])
        ratio = float(x[seed]) / old
        if k % 8 == 7 or k + 1 == count:
            x *= np.float32(1 / float(x[seed]))
    return ratio


# ---------------------------------------------------------------- data of the heuristic part
UNIT = 256
CAPACITY = 94_000_000
PILOTS, FINAL, READY, START = (28,), 56, 40, 1.02
LOWER, UPPER = "7.545", "9.3835"
KEEP = (
    "c-rlmcX(B0w#L`l2~CO!(jkCU=^g0^q5_Jd6dj5>NOMpWMMM#?03xV>%7_Rey+f#xVklBV5d`U>V<;ASP0o7n@9@l>J9kE}wCDcCKF>Kh+57ue"
    "dDpwjmzbHQjxHD~9hE)Us8~<7RzaI!lf{NFhVHfw$$M;3%4j`jxoxfw(WGEl=!c+3sGv$l{i22`vqN3Ny}Y~i3}sXvI}+7Oms0xKrpv>VGia_R"
    "_&%Q>EJ%q<nWA@mnYxFPltH<*BG{}ZJ~7-X_$Hi7#r!C{&xKc7m!NNuKGZ(cC>WgTCu<Wb&H5N?Z{PU3P&)mrBGxXrtQ1wX>RRD_?CtPbeW%k("
    "&_xZgTH#J!)M|SsOV(?6mBTt%GwZCzIuWe)<E**O4(cZzQ$ZUXmC*vLXiY4$R(osf;PpJWUGhEJp`unPoG#p7r^8vbTY;7-%A#$Vn>A3{P=4+l"
    "Q%M`?qZG1KHp-5nE1LJXaFOsN9SujTt@ZY)+N<u?Hk{!3LQB<NqpY+wx3lVPQ~YJCqh&$7KcRi<YGsv(Ppd6m&?$5gf3t^PQVosqyrGBGTu<s?"
    "=v}X)t$NS~TD?#%JEf@L{qS~gt}kqoe;`-MP#cexl+_-vzlE}5OF?VzlT=L)23fqI;<VoS>4?%;9V-!<5lT%ocUpAlP>|h*Te?&wRN4xKs@w6P"
    "kfpbpR>lh0ouOAkxviLuv)a)eqSqs{z74ip*RAW;b?dry-MVgFx2{{)t?Slx>$-K_x^B)DSfW*r&d<sETCSCvt8e{nkG3tLN24sNyY13RU5kX<"
    "Lm}&>*;;O&hX&hZe@y#zZI-tQ-DZ9ChGMiTrF8gud~al79~z#S{Qrq}2W`?md_AtC+M#(`p*6f#YCZ22TE%OP*792d>k|0BLEE)OJGEPfbdVKE"
    "I;)F1ufxg!Uekl!evd!vYdsH7H~SK==0As{y_3)P)?U@?d2wGGPVc$Bou~LR9cJyR@MIsYg_bXRc6hmW_Z?o_T0})`O9-l|j}P_iDyj=I71LDj"
    "?63G)FRkT1$w&GJ{<Od9{d~P=(`uE}Wbf*Wy{OKIpNKjVj@AnQ!mIovjw^$@>gF%`0WYQ#3Mr@Jy`>L8+Fd&6qy0;N)1UC>KFHVkao?z1+JN1k"
    "cmZYdmQhLJ6rbkb`hVlLAh=IG{WVX(meUfeCgb5-{+nk}99rig@jic<JF$Mzm+CHk<&Su>-=VDDE-K_F{X74kC@cxe>M<YU$Gn6Jn&HV;{+JK+"
    "T^_>9zhPx3uaEC-eVG633*gu=kM|3nOLut3sPowNuQ8n+wARDk-xIxpB7fB?r-k6%lbzW#%RloEy$|yK;$3_=8kXsZ7t$JEgKed}Yt+Sm<L)z2"
    "52?9-N?gjSyrofHWVG|ok$#)Tdv84K=@0k|NPG`$JL*{?wb(a$20S_){qKC69%NT-kcsm$dKBA|y_XmCdwm>H?n`tY^){XfmfY`eaIclJYpxFl"
    "_gu>9|H<AtK_%Vq&3q2KpR)8yr-9zUn}E4sMF)Ir=9j`DFH2kt=r6imTl^zmPK<sp7p4cr^a%RbcqO&4kdk3z4R7o-JUzBO<4<{vUk=ysY}^S{"
    "7Hw0}GSYuPv&IHB)tK0=2Hnn<jHfSQM;nkihur(|w3XlCJHrF;G_|rS6WP$!|0qvq1Vwe9H}y@PPwnv3G}NQPezN}v3txm8b$wsB9dU}}OBJPs"
    "L4Ta}lY-)E;m?6<IXywu5g6wqmnQjMSoRe0$mSKW@@0?>``tS3|5pu}0DB+w7QWeQ=v88Rn+ADx;xG}UU+|7z4!*Vahxz=}lZeCrU6IBktr^mm"
    "z_-qp30wxkmp1-)Kjq!LHd)aZ&b$O_alYICtiH`aT2u1+IC=UexMfg(uLK*u@?XiQX=KUA-X4h`BlFLz<wPn{Q+)Z+E2@X3gCRrl?r|SWR;?x{"
    "+9K~k-fjJAYVWw9Jkpwgc^SQJck2|9EP=e2ybd`w2@fav>u~t$D*3daidvD0TdzbxRG5!E2OK%)>8O^|uGFFmezkpJT2NUHVZw5%>4$cwPEv!S"
    "c_)G7QsVdqJh}QVGd`#Q-@5ttc=nz}>k!z#03VK0-^P+bZT(t$)<ke?NbOz?Gv6krN8w5b*m@98XVVX^tpm=+(>m0NW%Pwn<Y^VHr^h_+t2|mC"
    "`L*`bSUjyvX2-&i;g(7zw8I<Hrw)34U3+()6XaESI>EQ(^a#sCAKZYa{e6L7Pp_XHl%V!L3GR1lnB`Ytc+r^(b$ye=qM(dw_(Pyn5>GRz6g{Ml"
    "U+)~UFsQD3ya)BIq!w6S<<<nh{;6gi)v`WW|2^zog|srdkr`=SkY7*wU+I-4wZ<~&#wM<qsQhZjEHIU<uNJz|`E6Ekhu$Z%*Iy?m{`a*uD4<t-"
    "3{%X_m@PL1S@k6q>E=wT+vr(;y-BjnjszyVY1b#g&7RBmQ)`=2%ewfx>gey%;oCE7CHPL}%5gr5nd@~QLD&A29<ha*@POB3@-F04Qq0<h`?G2W"
    "{3`ViewASEiKCa#@%H+RKDvV$_a~}A357kg&LB0B`6P)dwb9d%#~(7k&SkdQ#w<7_9I4W${lY)-%B7!}aJOJZ2fFD2_HAOebn54ibk*}z^%H)?"
    "&-i7e6xTY|PGB}n;v`_!Cw!0&((PZc&&)YtDCdK|{#Om5d+qeYNXx){o`j6E=-EYw+`{`C=C;NDHGL$jF8D#DbqnuB!@uH|pINsz(mtTm45bGi"
    "X5U7pwfy>?x$Xj;Vk7qLXZrq(iaZG%k1+it`U#{xAHL(?II)dRKMEuUdSj&RW!|_9Zc)mtrJ#5YiQB;JC|z<c=b0~<<BoeqD*gea{pT4l6X%gZ"
    "bge#2Hh;&fwM<A$!0RHCSAzd4<ZM7vJW)*n%_FRd(s^I<yQj$<T0-X>#I%q`uM^!Rbcre0bJAD%BK+Qs^f5l3Zr#uS#vC231L!KK;CH!tnsx8P"
    "tO4wQ&u3FjhI{1y_h<2OiT~gcU1MNXf1bakRN4xMj{2@Y$e{>6?||Gp_|}tIYdmaR;oITB9DLl4o#TBL8h!)4UJ78qGWz8o<wAOW!(==Q-4~D+"
    "k6k0Fo;%>t3_RUQubocJFEFW|@}4T76U5+;Gb^3uGrde^{z$9V$eF^KDi+*-gI}AFI*B=WKM{%e_%1yAlRClq>_w37Llm9^!-ZhCgh(D@;)*50"
    "eX;5wexC-**Om8AYECqB-}_+Smkj8IH3`@hhtx!*&cWMr#5FRlUm)u~{?q!EN;Ca!a_|lK-xX#gfZ<|x?!dASVM1zMB)-SV*1A_w3q!;-auOTh"
    "k#kYJ&%~Z(<m)~r^E8|{e!;SHWNfjks;g021TSNmN-q+-m0&iS&+X*-X--=?bs4LYIqO_qwM<6RVA$IY{XOt_7FN!Ke-*TsC`aiMXOoz#uJ@PW"
    "d|w#a7j(Md<1n(U5Bqb&`^YrC%ky4C??|hiNScp?)10^_P)lAQyYEy*{Y)G$P+PC1FGOnU>qK<`9BoTZy+vH*mynkPOA23OPrE=ie!%IazaJyB"
    "-Xwnek(HT=?#wmd_0PZEF*y&w!y)A13*_J)xUtV8lVQQ@=(SN-=I~i`xnoE?LoM8a+;n>Ay83o{n9z?C+Hh*%C!l_q*Ew%~oijixtp=?g)aoo6"
    "K?WtzPjA2Oc_K`vcOZJ-63KD=TnF#2e{#5u?mPyp=8`{S=~icMXlA+%mVQY!n#X%AxpZSwO)(`>t9RmQ3RU(-XQcYrHjUc5g4%fF6W7c1?p0o0"
    "mv72k_?&)Y#(4ZD&6v+psS|G6?At@hH%*pV!<#rq-`wj#D`$x+ZfR_SqAZUUvi@49iK=LmbWji5y|ztDmC;UXwp=Gv!BShi3RxZ7qH^}UHL+|w"
    "%WQ}Aqog91%EoH3b}759)32&!CG00HS6bVsncAyj$S-9}mCo{6PAhNit&zpBKfj$}zgbB;kG5ECQWo|dR(&gs{*^kb>Ds6x*pc5d+5%O!Drl@>"
    "E$uH>16d6$+D;+;aoeT$)K{yJHCt;{+Ai_^GwoylS4z+hRkGUnTNtk^TT}G6<};@?vjojyPj*|Yf%-!8l*jgA|6{C6V?Th;*BSx>mvml7H5p`D"
    "STTEs-5so<C1HQOW+^MOqHHk|=IDTyC>3^9!@9RXZUno2(=k=I`)rziR>*eh1$);z;{O)awR5caNzKsKNBzLB6mk;uIMya<xC*j*76_hJ6HC!I"
    ";8E8ODzH&lP{@wq)oxJB3ZmyV7CUF_P7vSCs>(c_p)|GvT-RZL1<PyS^Rp6oRR^z@Rs^K0f!iYdzn?ga0jv4gw?|u5$I9BT8b>s~$Dd!gQ{Hme"
    "YNXd^e|>wH{l#p*YTFLQ;bk>ek7i|pGT2e=(S26X&T0X_CGfdTiK=2*ZIzN$(oV4dG3+mlCzWhFdt49NFX*44g-Vaq-D(MXXYee8eXAAlYn#ei"
    "0sE2qQ;YbNw3_xb8j{$*3I8H^AA!5mv|YFJd^7rEkhqX&CV<{fol*&l_!4Ecu>Uczc*=^}Vbuezwdk(}4)fW+5{4cjT4n7n^#5HcV7DCqH(`HX"
    "+pN^!dYIJ>t*w<|PgU@rLOklh%8!Zu56WaG;Xr*Wj{oskGY&M4YBeiwL)S4h?&bRfa3}^zWo-lgMZ=aPqB|B{(da$Nieg0POU1yic!k+l4gA*W"
    "9Eh*N>-(`k2JEV%e+GN%vVRozA4KCJ@~sNqox}6M;=uO|uS%AijJn;blLh6l_h}G5KtAol=d4zN?^84$CS<h8|GNsouA^9#+vb4g58SCq{%<A@"
    ")yVX_$(y#sV?R>2Xbo9@58r2D{}vc`P)WLnd_4tfIcy<&BX`Q<(Pr|o9#MGMsuKSqAYGoAe#f3l>|X<eHet&y?2q7=i2d2ghI!z39!+=IZ^XYG"
    "jH^!ddWzp8@lPbrGf@i;YZ3@-g+HmV>0a1z0X)*!5->eP29^V_Jy?1#s8zw<r?CHLtl0)XQxlI!c7LJutT>Lvcj13v^I%@w6@GlDGL{z0QiGqf"
    "zbW;nG@jPQrwIS<VgD>D&1Pb8g!q*sf1+$IeEUvc<9#BCM3c*>sjn$~Z(+@e&@q171OCxSJq`LJ;cq(f<2d&#Q^CgL&3r6~{J-{I%Z09^Fk>H4"
    "Yl8)MgK%Zywg&&}vFmGI3(436aJDXW@&t@dV~g-FiHvGMy^d2(^7jzmn~=f9>@w1hf^TNx|0_So<7*hK_UQpCN-~J#vx%_!2oY>x>1;Xq+X@t_"
    "*rOI%afV8~8O*Yv|Fq`9*92_YPPMIu#Pe75??(S3>P}<3-D2TaUGk$npLM}3;#DG?i6WnVMNd32j7HKP5UNcaW{|(D^**S@6RAvmPX+D^dD;j6"
    "@3#;r9-~_n!k+9ln0y_qJIMGgSd;~3#p3x)4ZZTe+Wgdvg;b8Z@T0L!U}r@l`OuZPU7*e$hCQE>18Kl#w>q;rAGIYvIoF2{v=xaV`wAx2=4WSn"
    "9RzETVa32?7B#a5*|l1q<HK2SOjILqzDzvN6N@j2S`2lkg3SQQ9JXFh+X#DvI~$b?zc+KY2;Pkc|Gn7121d0;e**Ql9H@6jMh@`!jeLw@-%d~&"
    "34@|xXh4)Vz{-4Riv^`Md{3laRfip$u_i0oHk$}#CLd$yzd6W@WNKkgDsT)vCsHkr<8w~-&(j3_Obc!Yl-Dv)e`cwGtt1Nj@G~P8Cc?uAFUwj#"
    ">rMx#hL#8}ciKfXMJm+^6@`_%`MH37eXjJsS3y5BtjS=b;PW~3wYIgk$};PDePj*j8spW*25126zte_*Q*FA|R4c9)inX%z%+*xfI-oEI_Dv*$"
    "&8(j$S_w7LQY#84))18{`d;6vlg%c>+uGwAVKwxO=GxuV@b!^?$mde@e9q+2+B)egtF6{rX8Ea+8>u6;z;TV91=$AnESOKQd-SN{th};OgDP2d"
    "Sg=&j*eC4oYOR%k{kgQ6mGOAk*V+*057C+cmId&1krh%ytgJ@uUZzLvQL<qj`X|{Fu)VeBBe}lDSS7MM4n|a_4$M<`8*i<c4Vr4Yl~GkqwyN+u"
    "mgiN;t+iy%Xqfwo-OH1bs)N3&<km<v$J&MTxmRo~&pX<Knq`GmTO&DD2)U6RbC|SV0H24goz(={imIhAu~J0f3GiJ)o^-USpx+()=2$7trlYMi"
    "9G*)*u1FO3g70{k^E~nwSV7g)XG9?_yl#dcarB8-Z48;w(^}zwZdKOjSeZg+f6~e^U2M>6;QI{wn`<%l)z?t$yUg=Ph~IqncegLG?j>u%{=&LP"
    "?_l2<?sq1d@zj;KZMr=Nf{n4SB>G2US44kP^iR`%^iOBD>1vIzuN?lp4~oB%)xF@^Oc>JHCR;aq)gEGh8CBO{K2K_@dVt6rBGt*hp~CdQs(DDP"
    "p!bO1IqJ%bL~A+nds!U*4@BAwp4ZSo_MfG4bj70)bjP+f3;W-IUu&(d+QQ;S@a7fx6Hr~2QWs`gZyRQVU~Wm>hkq5w)=$8vA^7|X{#|&z#Vj}<"
    "|0{w=4fKDF-UraXPu+Od%Ldp}nr3;xw-5Uwoud={n!@upm@HpLLs$4yM0LTV5mJYNdky?Ms^0c7-t~m73$MigE%xnaa_NR2UsK&)V{cz_u%j;7"
    "yLuYF52U*GCVvL`y+rsODosgbEY>5T%#pu8NB)~_A%8l^ss7<ERy^3OtwCa_QcB*?i@w~cW}eMjdWm4X-|boK)1VUX{K1LjJfXKZo#wX1p3|Cp"
    "jbM!5?uBh^P}RN&N(UR0vxj>7Vs^xPA*<zef=|4Z=iqr^`zmO{^E{#9oV)YcA}?i){I1|lzr!=x(4dfg95f5U$%8^MYU$%tjZE1V9v12zZXbTm"
    "P6Q1U3Kj+*rTiDolL*f"
)
VALUE = (
    "c-rlodvM&>RmacnPtsbi)ysNVvK2p5$BFIOE-4+R3?2BVg_H>l!?Z(TN(Pd4C@{2XNG3F9N=k-5c+9}mg~Fth4zzXJ)X=m6Cho%|eo2YnPrY{~"
    "Yo*mnEA46}t$us>oFh>Z8atNlVVFU`o%ODM_jk`d@AEzPu0{S_em;7s^r_$jvR>B7p~V-<z7+YZ$ic{?rQeGjiu`KnrO5ju+e(j=>Pk(eiwpNx"
    "yerrfR0R8ETab!&$S(%bpjO^5MQxQ0VKTZqNNX`#7R>6bwn$zp!)?LO1`o)Gf<w^>eV;t9<Jz@2qq}5GYr|dgntoePE#55`^qL-948o&}KUnNp"
    "e0ct|6|vys!LLPY<S&AkqkH6I!STp@<R!VP9rBF+QcxK*%a$M;8PQ*dQbr5m{vaN_PaX<Nkw*DjsgY^@q<&crNP~PX{FJ<#nf>}j*&#nIU(%Pu"
    "%bM4N`meee{f(eOT7!n*Nr}iK(kTy>{yq8&!FHL6Rt7s{v$V@F&#jT?q)Z+SKPJ!0fc~;>lRuCa`GS5hOoSKpNfl`ho(=AoLiCB?pxi5eDxp4E"
    "x;uC}_=tQMO?_VeLGF=~{<c0U{{}aIAO4CoN<o|S({jI5$#3b4;ejxv<@z1nDSs^+<m2H7nDb4U3P<#Dnbqe?4}}xqBc)TN1B*W+&&wy|nXnak"
    "{zkrAYL$9ycUb>2d^zmY=k&1toSc)p<qP415|gLo!}<i0?UnudZ20Byg6`6<>1V?4hF=X2h6fh*^Y4SDhqX6+D*Q$$dPIx*O!%$vAN9TZX?=WQ"
    "dSSb!v|g_u<?6M1tzN6w>a}{UUaQyYwR){ytJmuF|Md#!Fhz1&Qv0@6s$~nG?^ywbGMUjqy{Z><NRzs#`(#x9ZbdwNNOnpyuNq!)I^(bKxw7k{"
    "@>8;r{=B4hvQN_5wqiYW(^LPMK1PTC5&hvUb;`dfdypaWziPcM9oA7D;eCyNXEpDyoWEvtig%XxG~Xt9P4O+`_ojKx_`mj<*E#eivQ-xNp3!pI"
    "E)VM!4YjB-JY-xaG|JcpsYAjRY2?`$-^=-{99xx3k0x}Cr^`jPOup~>+r{@q)-0E#{tn!wbO9f;I|FbKlO|aQjavLCCX+llt5s6ToH=+JTjs5V"
    "S1n0;kA#e5v|rQu33xVXLY-&UAUubx+9(ZpZv|d31GNRHRX}-`wQPsUG&1-jyKa#Jv$EWug|{)N<=`mGy&*MT1WExE*T_82#Q3yp-nE)`y^g)f"
    "N4BAxh)f}2T7RF>0%H}(GDkejAVX2BiL3~+RS{|Pj4G50E=3xtuD!+IHlq=dX|$BnPcl~Ei3*9Lxuol+9IaJJJ<pVLuME1?NLg?zkD-aTddLG("
    "#CG%WHm$$Qdb3DVfJQ_n&`}gxaX78@XG^-qtr4<bj%R<|m-irL3H@Avx6dM13eT8@N{Ty4d~rZc6XrJ={vJZQwEJFCKl(N?wGWNYGoFCP(@->O"
    "6Rz6?pW|3#5w0u9FC%zkO8Xca<@s0MHa_>Fvp`09BCk*J9%kJlPp08&*lA{wyBrD9@G}lQ^Rm;|iS^w)S7dyUS&#9VfWIgj8rSpiHoz*zc@!HD"
    "=tYmeS?#)R-q?!;V(7FNp8inHFUGK#d8Wyng1<a#6j*T-4<Cox<s0Ony<#3Vt>&+fL#-dV=g@rC=O*|!h91VDIu3We+H=Evwi`+z+z(*c$5mbP"
    "Rt@s#JB1xBdLsNa1y|RQ^~M=#r!4vRDBL^=rAa;mv~E6NwoPEqf|?%FdiWjl>@M4b#!J%h_b2d{M(Y8wmBl0SaFa*s&||y%CUW+D#K{`sA%~tn"
    "1I1~N%&1rt_Q73}6^ih7>8A4k4(63h(W!jisRhJRJ$}>eK40WD0p**^<hzKPYBV#7Js*Py(|Q^4oyB?sd{4pK&`sB+-C{YzqHs$87{8kJykWeK"
    "qqz*PkrmXq9qw-hXe~f3!nZNC+&)ND_HZ||qI$U<e=9@UNoYKQq!}bG^3Gz<VWMkg74ThRQJC{Q@icTSN0!iJM$i1HcC3syMO&7o|A_Yx?**?6"
    "XKw)$?7-j3@Zc0ax*tkuWVOtH@s{w#PV%5-@*<kw4_6~-%rft-A%~sIRUippPr+4|SMHWi2<{WBxoOX+pL3fgZ{xJ#UUXK(3d7`!Cy=q{woWc~"
    "dMxD0JRvnJew&DEpCjG{wL19q+dfg*?U>b&+SxmBI%77qSU7V>PI`8Wp}&PYbZWF$ig)n*>Ah5xJ9j;J$8ovY^HriDr{4!VE|S5As09T_*@M*Q"
    "EZ#WDdlcKxI5HjNi8<ZEcr%*1#$DBlWdOE7cXfrBx=a2E99cnapY-~&-Z5#0r<44f^=cim$_OhPy03C-hE_to|4secRqhnDS^gOeJ`bhK{8a{y"
    "pJi4GU%Uc^|LP#-ow{M$M#s%*c$s^XCF63*>Br^k)IO^)hSPGaU2<yUjvL0gzrfuIR_ldc)~U52$y;$wAm^zlIe0sWq*3oY4F5KG&CfD>se>sw"
    "8XJLj5)6>kCg!$C|Nro?s8~lj&*<00;@<Lanmkp9My;Af99d+&BQj|RxoiDYHP7DlV>Vrf<$B0Ut?<^$--bo44mP7VvqAwW$8^DUR>|m)qrB1U"
    "^rAm0V~*|X<y%NP#kzg2oj5#=Iu@R0exKS%oS5$8FT*?oZ%b{DEaApx`4{xC2<1^YGR$e+#R9VpdD@CoXnuxgN07GmI^O#eVm_7DPI(DQ4UhNn"
    "Hk_Yk-ZW!<{!T&Ds9omS{_95f9;hXl)gs@dqbfQoHBCp+fLV8xJHu#eguj{{t=|aC?V{pY$JZ#|!6J*yNqCnLm1*~lQKyx34_<?v&)qQV?16`2"
    "=5@%ov4V)9;1rS?ei%l7HrnIe$Q;kS6P~z_S(Er?J=Dw!Rs{`@7=FmPubP!jcH`}xtDt#8gqZuDbP^fXfmmEuITjyrEIs7Wax++NAJLM=6WZ|J"
    "Cb4eSx?YR>G4E0{PHprie<kpM45;;wYq3Hb-kC+pA@D>D`=xl9H4`^o)2wbK&{6~5+W|7{^PDkDY+2@*@b0VYrmM#`V!^umjpVm>I5O!byjQbm"
    "pLU(yd?tUlWW3gQ$|0zQQ0R38UDBoaU0L0}M@%~ft-(VY$i$YxtRJl)509@H`|cI%&Z_Z_uSymEmh;S-SIgup|Fy?Hw`q}Vd5Eepx7;aALhX{?"
    "3VN9L3e-T&s_|Md=6eB|TS5Ul#5}(YYA=fYE@{+x8@)wDai3USvi+SGs96y>9l3>G;lFvydbVkTw=%cLx!XWGJIJTQL{^JDkF*6ncAMDOkj4}>"
    ">jk1dd7B7qGgxAbtZ39~ZW|+Y(mxLql`SjWEq?oJ3mI*~eg95e_sWE$o;!mE?~&W<hu(VK1#fo_sc!y1dorPVf{a)IT^s?k)quWU(eL4Zd1AMg"
    "xXtSic|zng^&(I7g=)B_o)Ozyt|h8%H=!J~dz?(PmM-!X&oAZMD)QwRefS&XyDPpISV{i0U8`oXed9*Zz?|>GMdS)kWWiupiN$lvxT-{aTHQRw"
    "x2sT@&|2U38Y7d}itYBs#n7)+nv48917BzKD4ZmrkY-k`?;M_j^Q%;(aU`rJ6HP*Q9k_KJxXX5>tRi%in^KOJPU}gyw>_b1s_vW`5(@Pa>ksHU"
    "F|0RD9_pmyXh#F)!KWRq^&n-7SXF+Fd~Ve+#uIsT`8u-n_`X~X^CMKwfVBf^Xfx0EqQRJ4gNvNDQ>)JKvOQV5+evO3K;P<ED~p~CZDo+N84a|{"
    "Mj7^cRF2&etkMjfUU;<~=n1sFnRvDR$^~RF<X6M0f!Mi#oeH#ytvAhhr5GY#0DUE}#(A%AIkdM{vff=7Hy6>A?OR*FPz8cmBtvavJwwnHvea4G"
    "{C@P2bHo`iKIIrCM%S>k*B132Ls&abHfi$tgNzSCWfuOeI$m%DX8PNNeKKeuB8Cv{%p~f4Upe`#2=?d@+W}2NH^EbR?2|<PlRE3WO93kw#=gY2"
    "5&U-q`J>2Rg3}gy+fL+5F@Fg82N|D6BI_H^`)-*@+bS9FA`PPsVFl~!is)$p-E{EUAY;zIxc+lc9b)zcW?SbI@Pt+4UMLM>)j9N7q|2If{%f$o"
    "CUj}1EfM4%@c6Nv<SW?EvTQB-OZ(1sRC*l=E^*Kg4U4@NvG_17FUW7RHV{7vES2>Wlyc;o^ga2gTxPC$RYWTB*|_U(1M;P@Zl4+&>{q*=Ao|XF"
    "pO%6DO=4bW_UZGOs6~G@#9Yi{uLB+?eD}MEb}liagE%x#S@2G@OxDBSI3qE!=nU0PXGF|@*R%d6yxGno`ncCmgj#hUgxZ<qUeWw-oX;WV83LU3"
    "__waqytf3(ZWG%Lvpse5JB#Z9^l;VBX-dpkFNR4kIsaz0IIGs+b2a3z3ixkw`TOClAHC<%tJ%LFOPT+bbQ|lByXAX*ugv_<azvc$Q$vj?7sE%!"
    "|Il*3-Q&CWwii4D*A`#aqgG%Sg+KGYh~yj<S^kTAt?%>o?L?(stOLD_zvcbptzB#ff86I!bJtG(ECbCEDHVQ(HQ_y`%^zZ=I`|)F{hZH_A>sJ4"
    "{RUXa{IBF)v*nLU{J-Aivz>*6`(G1s4EpJxWq@)rlwtWEKk2Z3u#WXB(BFE`AGZFOpM`{Q(X$*s33OHPU5IMr&+s{jCtTLq<(-*%_v}_|-wF0w"
    "ns2+@NuO`)U*K8mnyPrh_)Eg`fS+;LIjJINt5_vkhyJX;viy+n`RmbtAM>;Bzm{djz2CB3{o_a#!Ftu?uvU-0yIlSWM-4qZkwL3{_-~hY4<_kG"
    "_wTFt%K%(1_<m97J2Pz_|2E&^J7D}AbK3FaYxu8ar2_JIc>Xc}>h*J!HLM>Kt7CSGdN)?Etk~!CuOM|B`nyE_EclL98SCdfpI1u4^MLIoSJH!9"
    "?TJEtoyUJKfA{*ybOUnq!pVf6bH$L*`l>;fe-IC-WAzv{$$US8c3XXSpbxrB{B_WU^dP_Wb_KWJgm)-;WH{v~R5euYdGxW~_i8%CI{B-tbdeQi"
    "b*ub`c2j{9-n+$Qt7nU0Xbpi1Y?ps4vn<c-#{OH$A4NR?@(5VBoE*O$KF%{Q&dPDG4tem%VV*zl<1OTY6kN2ien57xljXy_V$}UIa(O2>C9PH&"
    "+sJSYGUD@(pr6ywm}2BCdad<cu_`n%#rP5Z0rH&ZogsctVclxat!u@snPdDFJn=m9Gte;<QYDtZt-9M;|BG<k2wm%eH}E+^lyC9hcr=OarJduo"
    "mi23pyHQR+zY@FGiRExR!8(h*8>Nf8Q`rA3_Nr#gu-96uzm1>5)4N%J8X6~j_o|lphDENS=Qp6gj{9}UUoEerk+`3bReE-tVs<xi-No1(d~{)p"
    "IP2RvegphXvHA(te}i`#{hn}?)ydpCx6};i<rH&Yg}&|a9mR{*B7G$kD)FHiW}jfj>)ahCE>Gb3#<^LiQ!I}j#h>cr7_p^1W2bg?)Xhq?SLfCD"
    "B>Yt~uNrPPF>Y0~5ebb)%br~z!YcTyC*wECYid=X77H}`&eXKiZ;<0^`=U*9lGwC<*m!92-KtlK{3h3*?RXx;3+v#lk@amabDG&Fh=-GoO*^o^"
    "?HaYZeOknR!*PNYs*v0Gk3(nD^O8y5?C8VzuR*W2A7JYg)lT~xyt-KRH2xb{cMY|;lFuQv(Pn70A^!}sk1)3zs<wM~oEddq8P<zs{~7Ri7j%zv"
    "H;4XCdX+Hmu>a3u+4&fF)9#ypw?ikxlTED9j+Si?{53diWZk&iw;TJfapc_&2g8gTUaprT#Fym{qi>$mPVVSLz7+G1vi@Oa*<PmYT(_b5-Ljny"
    "-}WoNLB2IiJ3t1p{fsU$P%Yfgsv(Rl)X#cdvK_-R$7chK+kWjL{7m7$-K?MRoMHQxNyl?*#ju*;m(%!P4U!lRx0A;~Kc%(bF~!isB%^O2o9%b^"
    "I}RImyt#oD;>1si(Ie11$GYAA8=N8k9nM~4Xkq?;0z<H%xc"
)


def MODEL():
    a, b = (unpack_model(np.frombuffer(zlib.decompress(base64.b85decode(z)), "<i2")) for z in (KEEP, VALUE))
    return a, b, 6.62 * UNIT, Fraction(LOWER), Fraction("7.5445")


# ---------------------------------------------------------------- everything from here on is part of the proof
LABEL = np.zeros((STORED, RUNS), np.uint8)
for _i, _w in enumerate(WORDS[:STORED]):
    LABEL[_i, :len(_w)] = _w


def blocks(keys):
    """The blocks of stored states as bit sets, one row per block number."""
    m = keys >> U64(SH)
    w = (keys & U64((1 << SH) - 1)).astype(np.intp)
    if (m >> U64(B)).any() or (w >= STORED).any():
        raise ValueError("key out of range")
    rest = m.astype(MT)
    out = np.zeros((RUNS + 1, len(keys)), MT)
    col = np.arange(len(keys))
    for j in range(RUNS):
        low = rest & (~rest + MT(1))
        top = (rest + low) & ~rest
        lab = LABEL[w, j]
        if ((low != 0) != (lab != 0)).any():
            raise ValueError("word and mask disagree")
        out[lab, col] |= top - low                      # row 0 only ever receives 0
        rest &= ~(top - low)
    if rest.any() or out[0].any():
        raise ValueError("word and mask disagree")
    return out[1:]


def audit(table, s, seed):
    """Every stored move is a true move followed by forgetting: see README, Lemma 1."""
    n = len(table)
    if not (s.shape == (2, n) and s.dtype == np.int32 and 0 < seed < n and s.min() >= 0 and s.max() < n
            and not s[:, 0].any()):
        raise ValueError("bad move table")
    start = blocks(table[seed:seed + 1])[:, 0]
    if start[0] != 1 << (B - 1) or start[1:].any():
        raise ValueError("bad starting state")
    near = MT(1 | 1 << (B - A) | 1 << (B - 1))         # positions at distance B, A, 1 from the new one
    for lo in range(1, n, 1 << 15):
        sl = slice(lo, min(lo + (1 << 15), n))
        old = blocks(table[sl])
        for c in (0, 1):
            to = s[c, sl]
            exact = np.zeros((RUNS + 1, len(to)), MT)
            exact[:RUNS] = old >> MT(1)
            joins = (old & near) != 0 if c else np.zeros(old.shape, bool)
            lost = ((old == 1) & ~joins).any(axis=0)    # a block whose only position leaves the window
            if c:
                exact[RUNS] = np.bitwise_or.reduce(np.where(joins, exact[:RUNS], MT(0)), axis=0) | MT(1 << (B - 1))
                exact[:RUNS][joins] = 0
            live = to != 0
            if (live & lost).any():
                raise ValueError("a component was lost")
            new = blocks(table[np.where(live, to, seed)])
            have = np.bitwise_or.reduce(new, axis=0)
            bad = ((exact != 0) & ((exact & have) == 0)).any(axis=0)
            for d in new:
                inside = np.zeros(len(to), bool)
                for e in exact:
                    inside |= (d & ~e) == 0
                bad |= ~inside
            if (bad & live).any():
                raise ValueError("a move invents a connection or forgets a component")


def ladder_counts():
    """M(code) of README, Lemma 2. Bits 0..G are the sites b..b+G, bits G+1..2G+1 the sites b+A..b+B."""
    h = G + 1
    last = 1 << (2 * h - 1)
    nb = [0] * (2 * h)
    for i in range(2 * h):
        for j in range(2 * h):
            if (i // h == j // h and abs(i - j) == 1) or abs(i - j) == h:
                nb[i] |= 1 << j

    def comp(S, i):
        seen = new = 1 << i
        while new:
            k = new.bit_length() - 1
            new ^= 1 << k
            t = nb[k] & S & ~seen
            seen |= t
            new |= t
        return seen
    low_ok = [S & 1 and comp(S, 0) == S for S in range(2 * last)]
    high_ok = [S & last and comp(S, 2 * h - 1) == S for S in range(2 * last)]
    M, known = np.ones(last, np.int64), {}
    for code in range(1, last, 2):
        C = comp(code | last, 0)
        if not C & last:
            continue
        if C not in known:
            free = C & ~(1 | last)
            sub, count = free, 1
            while True:
                if low_ok[sub | 1] and high_ok[C ^ (sub | 1)]:
                    count += 1
                if not sub:
                    break
                sub = (sub - 1) & free
            known[C] = count
        M[code] = known[C]
    return M


def ladders(table):
    M = ladder_counts()
    at, mult = [], []
    for lo in range(0, len(table), 1 << 17):
        m = (table[lo:lo + (1 << 17)] >> U64(SH)).astype(np.intp)
        v = M[(m & ((2 << G) - 1)) | (((m >> A) & ((1 << G) - 1)) << (G + 1))]
        t = np.flatnonzero(v > 1)
        at.append(t + lo)
        mult.append(v[t])
    return np.concatenate(at), np.concatenate(mult)


Q = 10 ** 6


def discount(R, r):
    """An integer c with c / 2^20 <= (r/R)^B."""
    a = (r / R) ** B
    return (a.numerator << 20) // a.denominator


def right_side(V, X, s, sl, marks, mult, c, p):
    """Q max(X[D], M (r/R)^B V[D]) + p X[E], the second term of the maximum only at marked states (rounded down)."""
    t = X.take(s[1, sl]).astype(U64)
    lo, hi = np.searchsorted(marks, (sl.start, sl.stop)) if len(marks) else (0, 0)
    if lo < hi:
        i = marks[lo:hi]
        g = (V[s[1, i]].astype(U64) * (mult[lo:hi] * c).astype(U64)) >> U64(20)
        t[i - sl.start] = np.maximum(t[i - sl.start], g)
    t *= U64(Q)
    t += X.take(s[0, sl]).astype(U64) * U64(p)
    return t


def prove(V, X, s, seed, marks, mult, R, r):
    """All inequalities of README, Lemma 3, in unsigned 64-bit integers."""
    n = s.shape[1]
    P, p = int(R * Q), int(r * Q)
    if not (Fraction(P, Q) == R and Fraction(p, Q) == r and 0 < p <= P < 1 << 24 and V.dtype == X.dtype == U32
            and V.shape == X.shape == (n,) and V[0] == X[0] == 0 and X[seed] > 0):
        raise ValueError("bad vectors")
    c = discount(R, r)
    if not (0 <= c <= 1 << 20 and int(mult.max()) < 1 << 10 and (np.diff(marks) > 0).all()):
        raise ValueError("bad ladder data")
    none = np.zeros(0, np.int64)
    for lo in range(0, n, 1 << 16):
        sl = slice(lo, min(lo + (1 << 16), n))
        if (X[sl] < V[sl]).any():
            raise ArithmeticError("order")
        if (right_side(V, V, s, sl, none, none, c, P) < V[sl].astype(U64) * U64(p)).any():
            raise ArithmeticError("waiting inequality")
        if (right_side(V, X, s, sl, marks, mult, c, P) < X[sl].astype(U64) * U64(P)).any():
            raise ArithmeticError("ready inequality")


def lower(V, X, s, sp, marks, mult, R, r, rate, what):
    """Heuristic: reduce entries of X until its inequality holds everywhere."""
    c, P, q = discount(R, r), int(R * Q), int(rate * Q)
    for k in range(400):
        ch = 0
        for sl in sp:
            t = right_side(V, X, s, sl, marks, mult, c, P)
            x = X[sl]
            f = np.flatnonzero(t < x.astype(U64) * U64(q))
            if len(f):
                ch += len(f)
                x[f] = t[f] // U64(q)
        if k % 5 == 0 or not ch:
            log(what, "repair", k, ch)
        if not ch:
            return


def main():
    keep, value, bias, R, r = MODEL()
    table, v = choose(keep, value, bias)
    del keep, value
    n = len(table)
    log("states", n - 1)
    seed = int(np.searchsorted(table, U64((1 << (B - 1 + SH)) | 1)))
    cuts = [1] + [int(np.searchsorted(table, U64(1 << (b + SH)))) for b in range(1, B)] + [n]
    sp = spans(cuts)
    s = np.empty((2, n), np.int32)
    propose_moves(table, v, s, False)
    for k in PILOTS:
        g = sweeps(v, s, seed, sp, k, float(r), float(r))
        log("pilot growth", g * float(r))
        propose_moves(table, v, s, True)
    for a in (table, s):
        a.setflags(write=False)
    audit(table, s, seed)
    log("moves audited")
    marks, mult = ladders(table)
    log("ladders", len(marks), int(mult.max()))
    del table
    for k in range(FINAL // 8):
        g = sweeps(v, s, seed, sp, 8, float(R), float(r))
        log("waiting growth", g * float(r))
    x = v * np.float32(START)
    c = np.float32(discount(R, r) / (1 << 20))
    gift = v[s[1, marks]] * mult.astype(np.float32) * c
    a, b = np.empty(1 << 16, np.float32), np.empty(1 << 16, np.float32)
    f = np.float32(1 / float(R))
    where = [(sl, *np.searchsorted(marks, (sl.start, sl.stop))) for sl in sp]
    for k in range(READY):
        old = float(x[seed])
        for sl, lo, hi in where:
            m = sl.stop - sl.start
            x.take(s[1, sl], out=a[:m], mode="clip")
            if lo < hi:
                i = marks[lo:hi] - sl.start
                a[i] = np.maximum(a[i], gift[lo:hi])
            x.take(s[0, sl], out=b[:m], mode="clip")
            a[:m] *= f
            np.add(a[:m], b[:m], out=x[sl])
        if k % 8 == 7:
            log("ready growth", float(R) * float(x[seed]) / old, "ratio", float(x[seed] / v[seed]))
    scale = np.float32(4.2e9 / float(x.max()))
    x *= scale
    v *= scale
    log("least ratio", min(float((x[sl] / np.maximum(v[sl], 1)).min()) for sl in [slice(1, 1 << 20)]))
    X = x.view(U32)
    V = v.view(U32)
    for sl in sp:                                       # round down in place
        X[sl] = x[sl].astype(U32)
        V[sl] = v[sl].astype(U32)
    none = np.zeros(0, np.int64)
    lower(V, V, s, sp, none, none, R, r, r, "waiting")
    lower(V, X, s, sp, marks, mult, R, r, R, "ready")
    for sl in sp:
        bad = np.count_nonzero(X[sl] < V[sl])
        if bad:
            log("order fails", sl, bad)
            break
    prove(V, X, s, seed, marks, mult, R, r)
    log("proved", R)
    print(json.dumps({"interval": [LOWER, UPPER]}))


if __name__ == "__main__":
    main()
