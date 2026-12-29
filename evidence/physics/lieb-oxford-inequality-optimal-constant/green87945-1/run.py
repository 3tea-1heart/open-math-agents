#!/usr/bin/env python3
"""Lieb-Oxford constant: certified enclosure  1.44423075... <= C_LO <= (9/10 - DELTA) (4 pi/3)^(1/3),  DELTA = 3.126e-6.

The proof is in README.md; section numbers below refer to it.  What is verified here:
  part 1  variance()    piecewise polynomial comparisons (exact arithmetic)              (README 3)
  part 2  budget()      the pair weights c(rho, vc) respect the budget                        (README 4)
  part 3  row()         the local inequality Phi >= DELTA for densities <= Z0, one row of the
                        table for every range of the distance to the nearest particle         (README 8)
  part 4  spikes()      the same for densities with arbitrarily high spikes                   (README 9)
  part 5  lower_end()   energy of the BCC Wigner crystal (Ewald sums, tail bound)             (README 10)
Python 3 + NumPy, no input, no network.  Rounding errors: README 11.
"""
# SPDX-License-Identifier: Apache-2.0
# Adapted by green87945 from detochenko, open-math-agents PR #370591,
# commit 9aca1a6f768a38a8cf5f688d4d7c19039bb0692c. Changes include
# two-scale variance weights, pair allocation at the denser end, new
# distance rows, spike reserves and enclosures, and dyadic Ewald sums.
import json
import sys
import time
from fractions import Fraction as Fr
from math import comb
import numpy as np

T_START = time.time()
OK = []                                     # results of all checks


def check(name, cond, info=""):
    OK.append(bool(cond))
    print("[%s] %-66s %s  (%.0f s)" % ("ok" if cond else "FAILED", name, info, time.time() - T_START), flush=True)


# ------------------------------------------------------------------ parameters
DELTA_STR = "3.126e-6"
DELTA = float(DELTA_STR)                    # the gain
MU = 4.e-5                                # weight of the packing inequality
Z0 = 5.                                     # densities above Z0 (in units of the density at the particle) are "spikes"
TAU = 3 / 5
BUDGET = .3 * (TAU ** 3 / 3 - TAU ** 7 / 7)
KAPPA = .77964
RS = 1.224744872
DBALL = 3.5                                 # test balls of the k-part: centres within DBALL * t of the particle
SAFE = 1 - 1e-9

# pair weights: share (in 1/10000) of the budget given to the distance RHO[i] with the threshold VC[j]
RHO = np.array([1.143, 1.165, 1.20001, 1.25, 1.36, 1.45, 1.55, 1.65, 1.75, 1.85, 1.95, 2.05, 2.2, 2.4, 2.7, 3.0])
VC = np.array([0.0, 0.2, 0.4, 0.6, 0.76, 0.92, 1.17, 9.0])
SHARE = np.array([[0, 0, 0, 0, 0, 153, 0, 1252], [0, 0, 0, 0, 0, 93, 0, 93], [0, 0, 0, 0, 0, 120, 0, 0], [0, 0, 0, 0, 0, 93, 71, 0],
                  [0, 0, 0, 0, 0, 263, 28, 0], [0, 0, 0, 0, 0, 163, 58, 0], [35, 24, 0, 0, 72, 217, 68, 0], [40, 0, 0, 0, 0, 317, 240, 0],
                  [91, 48, 0, 0, 0, 354, 254, 0], [224, 119, 46, 53, 0, 551, 265, 0], [108, 92, 62, 49, 148, 227, 143, 364], [104, 66, 35, 39, 0, 188, 74, 402],
                  [89, 65, 41, 44, 0, 145, 66, 0], [86, 68, 49, 52, 0, 121, 73, 0], [58, 50, 41, 42, 0, 72, 51, 0], [230, 209, 183, 187, 0, 262, 210, 0]])
CBAR = SHARE * 1e-4 * BUDGET * SAFE / RHO[:, None] ** 2          # c(rho, vc)
COEF = 2 / 3 * CBAR / RHO[:, None] ** 2                          # T_+(v, z) = (1/v) sum COEF [min(z, (rho/v)^3) - 1]_+^2


# ------------------------------------------------------------------ part 1: the variance lemma (README 3)
def variance():
    """Two-scale variance test of §3. All polynomial operations use fractions."""
    tau = Fr(3, 5)
    # In row i, column j-i, parameters for floor(8 s^(1/3))=i, floor(8 t^(1/3))=j.
    table = [
        [(50000, 0), (50000, 0), (47000, 300), (38523, 3634), (31000, 11900), (24233, 27855), (21000, 40600), (18000, 57500)],
        [(47395, 260), (47000, 300), (37847, 4107), (31000, 11900), (24404, 27307), (21000, 40600), (18000, 57500)],
        [(41790, 1705), (40578, 2311), (31000, 11900), (24974, 25482), (20000, 45500), (18000, 57500)],
        [(36000, 5600), (33139, 8833), (25000, 25400), (20000, 45500), (18000, 57500)],
        [(28910, 15790), (28000, 17700), (20657, 42279), (17000, 64600)],
        [(23863, 29095), (25703, 23432), (19000, 51100)],
        [(24146, 28134), (24941, 25589)],
        [(24901, 25718)]
    ]
    param = {(i, j): (Fr(e, 100000), Fr(l, 100000))
             for i, row in enumerate(table) for j, (e, l) in enumerate(row, i)}
    grid = [Fr(i, 8) for i in range(9)]

    def add(*ps):
        return [sum((p[i] for p in ps if i < len(p)), Fr(0)) for i in range(max(map(len, ps)))]

    def scale(c, p):
        return [c * x for x in p]

    def mul(p, q):
        r = [Fr(0)] * (len(p) + len(q) - 1)
        for i, a in enumerate(p):
            for j, b in enumerate(q):
                r[i + j] += a * b
        return r

    def mon(c, n):
        return [Fr(0)] * n + [Fr(c)]

    def val(p, x):
        return sum(c * x ** i for i, c in enumerate(p))

    def bernstein(p, a, b):
        q = [Fr(0)]
        for c in reversed(p):
            q = add(mul(q, [a, b - a]), [c])
        n = len(p) - 1
        return [sum(Fr(comb(j, k), comb(n, k)) * q[k] for k in range(j + 1)) for j in range(n + 1)]

    def cover(test, a, b, depth=12):
        if test(a, b):
            return True
        if not depth:
            return False
        m = (a + b) / 2
        return cover(test, a, m, depth - 1) and cover(test, m, b, depth - 1)

    def pointwise(e, l):
        # After multiplication by x^2 (x = 1/kappa), the three Bernstein
        # coefficients in b at eta=1 are p, p-x^2/2 and l*x^3.
        p = add(mul([1 - e + 2*l, l], [1, -2, 1]), mon(e, 2))
        ps = [p, add(p, mon(Fr(-1, 2), 2)), mon(l, 3)]

        def test(a, b):
            return all(u >= 0 and w >= 0 and (v >= 0 or v*v <= u*w)
                       for u, v, w in zip(*(bernstein(r, a, b) for r in ps)))
        return 0 < e <= Fr(1, 2) and l >= 0 and cover(test, Fr(0), Fr(1))

    check("variance: pointwise comparison on all 36 scale pairs",
          all(pointwise(*p) for p in set(param.values())))

    # F(x^3), g(x^3), M(x^3), N(x^3) with M'=F and N'=g.
    F = [Fr(0), Fr(3, 2), Fr(0), Fr(-1, 2)]
    g = add([1], scale(-1, F))
    M = add(mon(Fr(9, 8), 4), mon(Fr(-1, 4), 6))
    N = add(mon(1, 3), scale(-1, M))
    c1 = (1 - tau) - (1 - tau ** 5) / 5
    c2 = -1 + (tau ** -2 + tau ** 2) / 2
    low = add(mon(Fr(3, 4) * c1, 6), mon(-c2 / 2, 9))
    q = Fr(1, 4)
    high = add([q * (tau ** 11 / 11 - tau ** 7 / 7)],
               mon(q * (Fr(1, 7) - 4), 7), mon(q * (Fr(3, 5) - Fr(1, 11) - 1), 11),
               mon(q * Fr(12, 5), 6), mon(q * 2, 9))
    assert val(low, tau) == val(high, tau)
    integral, results = Fr(0), []
    for i, (a, b) in enumerate(zip(grid, grid[1:])):
        K, L = [Fr(0)], [Fr(0)]
        for j in range(i, 8):
            e, l = param[i, j]
            h = add([val(N, grid[j + 1])], scale(-1, N if i == j else [val(N, grid[j])]))
            K = add(K, scale(2 * (1 - e), mul(F, h)))
            L = add(L, scale(2 * l, mul(F, h)))
        for j in range(i + 1):
            e, _ = param[j, i]
            h = add(M if i == j else [val(M, grid[j + 1])], [-val(M, grid[j])])
            K = add(K, scale(2 * e, mul(g, h)))
        # Continuous primitive of 3 x^4 K(x^3), with its offset from earlier bins.
        U = [Fr(0)] * 5 + [3 * c / (j + 5) for j, c in enumerate(K)]
        U[0] = integral - val(U, a)
        integral = val(U, b)
        S = add(U, mul(mon(Fr(3, 4), 5), L))
        for lo, hi, V in [(a, min(b, tau), low), (max(a, tau), b, high)]:
            if lo >= hi:
                continue
            P = add(V, scale(-1, S))
            if lo == 0:
                results.append(not any(P[:6]))
                P = P[6:]
            results.append(cover(lambda l, h: min(bernstein(P, l, h)) > 0, lo, hi))
    check("variance: all polynomial pieces positive (exact), tau=3/5", all(results))


def budget():
    def qs(t):
        return Fr(3,10)*(t**3/3-t**7/7)
    assert __debug__ and np.finfo(np.float64).eps == 2.**-52
    assert TAU == 3/5 and np.min(RHO) >= 8/7+1e-10 and VC.min() >= 0
    assert np.all(SHARE >= 0) and SHARE.sum() == 10000
    total = short = Fr()
    for rho, row in zip(RHO,COEF):
        r = Fr(float(rho))
        for a in row:
            w = Fr(float(a))*r**4*Fr(3,2)
            total += w
            if r < Fr(6,5):
                short += w
    check("pair budget for short and for all distances (exact)",
          short <= qs(Fr(4,7)) and total <= qs(Fr(3,5)), str(np.count_nonzero(SHARE))+" weights")


# Part 3: row enclosures. Grids are chosen freely, then treated as dyadics.
def cube(x):
    return x*x*x


def cosine_bounds():
    # cos(pi*j/65536) to absolute error < 1e-11 by Taylor through degree 32.
    n = 65536
    x = np.arange(n+1, dtype=float)*(3.141592653589793/n)
    c = np.full_like(x, 1.)
    for j in range(32, 1, -2):
        c = 1 - c*x*x/(j*(j-1))
    assert np.all(np.diff(c)<0)
    return c, n


COS, MESH = cosine_bounds()
NEG_COS = -COS


def angle_hi(t):
    # Upper bound on the fraction of azimuths. Values outside [-1,1] clip.
    return np.minimum(np.searchsorted(NEG_COS, 1.e-11-t, side="right"), MESH) / MESH


def share_up(C, xa, xb, ca, cb):
    # Bound the fraction on a circle on an entire rectangular cell.
    def threshold(x,c):
        a = C-x*c-1.e-12
        d = (1-x*x)*(1-c*c)
        d = np.where(a<0, np.maximum(d-1.e-12, 1.e-28), d+1.e-12)
        return a/np.sqrt(d)-1.e-11
    C1 = np.maximum(C, 1.e-8)
    assert np.all((C==0)|(C>=1.e-8)) and xa>0.1
    c = np.clip(xb / C1, ca, cb)
    x = np.clip(cb / C1, xa, xb)
    if C[0,0]==0:
        x[0]=np.where(cb[0]<0,xa,xb)
    t = np.minimum(threshold(xb,c),threshold(x,cb))
    return np.where(C>=1,0,angle_hi(t))


def share_low(C, xa, xb, ca, cb):
    t = -1.e300
    for x in (xa,xb):
        for c in (ca,cb):
            a = C-x*c+1.e-12
            d = (1-x*x)*(1-c*c)
            d = np.where(a>0,np.maximum(d-1.e-12,1.e-28),d+1.e-12)
            t = np.maximum(t,a/np.sqrt(d)+1.e-11)
    return 1-angle_hi(-t)


LEVEL = {0:(.01,120,60),1:(.005,220,115),2:(.0032,264,150)}


def row(rp,bp,rmax,lam,y0,y1,m,level):
    dv,nth,nr=LEVEL[level]
    end=RS*rp
    assert 0 <= rp < 1 and 0<=m<=1 and (rp==0 or end*end > 1.50000000001*rp*rp)
    v=np.unique(np.r_[np.linspace(0,2,round(2/dv)+1),RHO[RHO<2],VC[VC<2],rp,end,2*rmax])
    c=np.cos(np.linspace(np.pi,0,nth+1))
    c[0],c[-1]=-1.,1.
    assert v[0]==0 and v[-1]==2 and v[1]>.001 and np.all(np.diff(c)>0)
    v1,v2,ca,cb=v[:-1],v[1:],c[None,:-1],c[None,1:]
    # Positive expressions avoid cancellation on short cells.
    vol=np.outer((v2-v1)*(v2*v2+v1*v2+v1*v1),np.diff(c)/2)
    assert vol.size < 250000
    K,w,E=np.zeros_like(vol),np.zeros_like(vol),0.
    if bp:
        grid=np.linspace(bp,rmax,nr+1)
        assert grid[0]==bp and grid[-1]==rmax and .4<=bp<rmax<=.98 and nr<=200
        xb=1.
        for r in grid[1:]:
            xa=bp/r+1.e-13
            assert bp<r<=rmax and xa<xb-1.e-7
            e=(1-cube(r))*(1-y0-y1*(r-bp)/(rmax-bp))
            q=cube(r)+e
            z=np.cbrt(q)
            assert e>1.e-6 and .4<z<.9999 and abs(cube(z)-q)<1.e-14
            # Outward bounds on phi and S by monotonicity in z.
            u,l=z+1.e-12,z-1.e-12
            phi0=.5*(1-u)*(1-u)*(2+u)/r
            phi1=.5*(1-l)*(1-l)*(2+l)/r
            s0=.5*(1-u)*(1+u)/(u*u*r)
            s1=.5*(1-l)*(1+l)/(l*l*r)
            factor=lam*(xb-xa)*.5*r/(1-r)
            E+=factor*phi0*(phi0/2+s0*e)
            small=v1[:,None]/(2*r)
            big=v1[:,None]/2
            # Inflating the cap by reducing its cosine can only help the upper bound.
            K+=factor*phi1*s1*share_up(small*SAFE,xa,xb,ca,cb)
            cover=share_up(big,xa,xb,ca,cb)-share_low(v2[:,None]/(2*r)/SAFE,xa,xb,ca,cb)
            w+=factor*phi1*(.5*(1-r)*(2+r)/(1+r+r*r))*np.maximum(cover,0)
            xb=xa
    K/=SAFE
    w/=SAFE
    E*=SAFE
    assert np.all(np.isfinite(K)) and np.all(np.isfinite(w))
    assert max(K.max(),w.max(),E) < .01
    inn,sh=v2<=rp,(v1>=rp)&(v2<=end)
    act = (RHO[None] >= v2[:, None]) / v2[:, None]
    cm = (act * np.einsum("vt,rt->vr", (VC[None] >= v2[:, None]) * 1., COEF)).sum(1) * SAFE
    # Base term plus discontinuous jumps. For an individual share use
    # w=min(vc,rho). At z >= (w/v1)^3 the full capped quadratic is active.
    # At smaller z use zero. Split at all cap and activation levels.
    nv = len(v1)
    rhoid, tid = np.nonzero(SHARE)
    cen = np.minimum(np.maximum(cube(RHO[None, :] / v2[:, None])*SAFE, 1), Z0)
    vst = np.where(v1[:, None]>0,v1[:, None],1.e-20)
    cut = np.minimum(np.maximum(cube(VC[None, :] / vst)/SAFE, 1), Z0)
    top = np.minimum(np.maximum(cube(RHO[None, :] / vst)/SAFE, 1), Z0)
    cuts = np.sort(np.concatenate([cen, cut, top, np.broadcast_to([1.,1.5,2.,3.,4.,Z0],(nv,6))],1),1)
    rcap = cen[:, rhoid]
    zact = np.minimum(cut[:,tid],top[:,rhoid])
    tc = (act[:,rhoid] * COEF[rhoid,tid]) * SAFE
    G = np.zeros_like(K)
    for a,b in zip(cuts.T,cuts.T[1:]):
        if not (b>a).any(): continue
        ok = tc * (zact <= a[:,None])
        Ai = (ok*(rcap > a[:,None])).sum(1)
        Di = (ok*(rcap <= a[:,None])*(rcap-1)**2).sum(1)
        # Tangent at u^3 for any u in [1,2]. Maximize using a supporting
        # line to the concave quadratic at the trial point y.
        u = np.clip(np.cbrt(a),1,2)
        slope = np.where(inn, MU * 4 / 3 * u, 0)
        Di += np.where(inn, slope - MU*(1+u*u*u*u/3), 0)
        N, Ai = K - slope[:, None], Ai[:, None]
        lo,hi = (a-1)[:,None], (b-1)[:,None]
        y = np.clip(N / np.maximum(2 * Ai, 1e-10), lo, hi)
        diff = N-2*Ai*y
        val = Ai*y*y + np.where(diff>=0,diff*hi,diff*lo) - Di[:,None]
        G = np.maximum(G, np.where((b>a)[:,None], val, 0))
    # z < 1: psi = 1 - z

    def low_part(w):
        q = cm[:, None] - w + 2*MU/9
        # If q is small, a linear bound on the interval [0,1] suffices.
        linear = 4*MU/3 + np.maximum(-q,0)
        H = np.where(q > 1.e-9, np.minimum(linear, (4*MU/3)**2 / (4*np.maximum(q,1.e-9))), linear)
        rest = np.maximum(w - cm[:, None], 0)
        return np.where(inn[:,None], H, np.where(sh[:,None], np.maximum(MU*(m-1)+H,rest),rest))

    pack = MU * (cube(rp) - 1 + m * cube(rp) * (1 / KAPPA - 1))
    n = DELTA - pack + (vol * low_part(np.zeros_like(w))).sum() / SAFE + 2.e-10
    Phi = E + pack - (vol * np.maximum(G, low_part(w))).sum() / SAFE - 2.e-10
    Kv = K.max(1)
    assert np.isfinite(Phi) and np.isfinite(n) and np.isfinite(Kv).all()
    assert Fr(170997,100000)**3 < 5
    Ks = np.where(inn, np.maximum(Kv - MU*4/3*1.70997 + 1.e-14, 0), Kv)
    return Phi, max(1.e-16,n) if n>0 else n, v, Kv, Ks


# ------------------------------------------------------------------ part 4: spikes (README 9)
HB = .01
NB = 200
SDN, SUP = 1 - 2.**-28, 1 + 2.**-28


def to_bins(v, f):
    """Upper bound on exact decimal bins, retaining even sub-ulp intersections."""
    out = np.zeros(NB)
    assert len(v) == len(f) + 1 and v[0] == 0 and v[-1] >= 2
    for a, b, x in zip(v[:-1], v[1:], f):
        assert 0 <= x <= 1 and a < b and (b <= 2 or x == 0 or a < 2)
        if x > 0:
            s, t = float(a).as_integer_ratio()
            i = (100 * s) // t
            s, t = float(b).as_integer_ratio()
            j = -((-100 * s) // t)
            out[i:j] = np.maximum(out[i:j], max(x, 1e-20))
    return out


class Spike:
    """Cellwise bound with a shared budget from the two row estimates."""
    def __init__(self, nt, na, nd, nx, nz):
        from fractions import Fraction as Q
        t = np.linspace(Z0 ** (-1/3) * (1 + 1e-10), .95, nt + 1)
        a = np.linspace(.2, TAU - 1e-11, na + 1)
        t1, t2, a1, a2 = t[:-1], t[1:], a[:-1], a[1:]
        assert Q(float(t[0])) ** 3 * Q(float(Z0)) >= 1
        assert .4 < t[0] < t[-1] <= 1 and .1 < a[0] < a[-1] < .75
        assert 1 < Z0 <= 10 and 1 <= DBALL <= 8
        assert 0 < nt <= 512 and 0 < na <= 512 and 0 < nd*nx <= 65536
        assert np.all((RHO > .1) & (RHO < 10)) and np.all((COEF >= 0) & (COEF <= 1))
        assert COEF.size <= 4096
        self.t1, self.a2 = t1, a2
        # Exact one-dimensional antiderivatives before conversion to binary64.
        def integral(grid, primitive):
            out = [primitive(Q(float(x))) for x in grid]
            return np.array([float(b - a) for a, b in zip(out, out[1:])])
        D = Q(float(DBALL)) ** 3
        self.A = SDN * np.outer(integral(t, lambda x: -1/(4*D*x**4)),
                                integral(a, lambda x: x**4/8 - x**8/16))
        self.B = SUP * np.outer(integral(t, lambda x: -1/(7*D*x**7)),
                                integral(a, lambda x: x/2 - x**5/10))
        R = np.outer(t2, a2)
        d = np.linspace(0, 2 * R.max() * SUP, nd + 1)
        q = np.minimum(2., d / R[..., None] * SDN)
        self.ov = ((2-q)*(2-q)*(4+q)) * (SUP/16)
        self.z = 1 + (Z0 - 1) * (np.arange(nz + 1) / nz) ** 1.5
        self.z[0], self.z[-1] = 1., Z0
        self.f = np.minimum((t2*t2*t2)[:, None] * self.z[1:] * SUP, 1)
        x = np.linspace(-1, 1, nx + 1)
        assert d[0] == 0 and d[-1] < 2 and x[0] == -1 and x[-1] == 1
        assert all(np.diff(grid).min() > 1e-9 for grid in (t,a,d,x,self.z))
        self.d1, self.d2, self.x1, self.x2 = d[:-1,None], d[1:,None], x[None,:-1], x[None,1:]
        # Integrals of the two linear functions against 3*d^2 dd dx/2.
        b, h = self.d1, self.d2 - self.d1
        area = h * (self.x2 - self.x1) * (SUP/2)
        self.w1 = area * (1.5*b*b + b*h + .25*h*h)
        self.w2 = area * (1.5*b*b + 2*b*h + .75*h*h)

    def cert(self, n, P, va, vb, Kbin, iters=50):
        """Any admissible multipliers certify a bound. The iteration searches for good ones."""
        d1,d2,x1,x2 = self.d1,self.d2,self.x1,self.x2
        va, vb = max(va - 1e-6, 0.), vb + 1e-6
        # Extremal squared distances on a box. The minimum meets a lower face.
        def dist2(r, d, x):
            return r*r + d*d + 2*r*d*x
        min2 = np.minimum(dist2(va, np.clip(-va*x1, d1, d2), x1),
                          dist2(np.clip(-d1*x1, va, vb), d1, x1))
        max2 = np.maximum.reduce([dist2(r, d, x2) for r in (va,vb) for d in (d1,d2)])
        lo = np.sqrt(np.maximum(min2 - 1e-11, 0)) * SDN
        hi = np.sqrt(max2 + 1e-11) * SUP
        # The old, less restrictive set of active weights is enough for this step.
        coeff = np.where(COEF >= 1e-20, COEF, 0.)
        co = np.einsum("dxt,rt->dxr", (VC <= lo[...,None]) * 1., coeff)
        co *= (RHO >= hi[...,None]) / hi[...,None] * SDN
        r = RHO / hi[...,None]
        cap = (r*r*r*SDN)[...,None]
        y = np.maximum(np.minimum(self.z[:-1],cap) - 1, 0)
        T = np.einsum("dxr,dxrz->dxz", co, y*y) * SDN
        del y
        i, j = np.floor((lo - 1e-6) / HB).astype(int), np.floor((hi + 1e-6) / HB).astype(int)
        pad = np.concatenate([Kbin, np.zeros(j.max() + 2)])
        Km = np.max([pad[np.minimum(np.maximum(i,0) + k, j)] for k in range(int((j-i).max())+2)],0)
        Tex = np.maximum(T - Km[...,None] * (self.z[1:] - 1) * SUP, 0) * SDN
        ok = vb / self.t1[:,None] + self.a2[None] + 1e-10 <= DBALL
        A, B = self.A * ok, self.B * ok
        p = np.minimum(1, P / (self.a2*self.a2*self.a2) * SDN)[None] * ok
        q, s, best = np.minimum(p, .3), .5, 0.
        for it in range(iters):
            assert np.all((q >= 0) & (q <= p)) and 1e-6 <= s <= 1e6
            q = np.where(q >= 1e-20, q, 0.)
            F = np.einsum("td,tz->dz", np.einsum("ta,tad->td", 2*q*B, self.ov), self.f) * SUP
            debit = (s*T + Tex)*SDN
            H1, H2 = F[:-1,None,:] - debit, F[1:,None,:] - debit
            k1, k2 = H1.argmax(2), H2.argmax(2)
            loss = (self.w1 * np.take_along_axis(H1,k1[...,None],2)[...,0] +
                    self.w2 * np.take_along_axis(H2,k2[...,None],2)[...,0]).sum()
            paid = (A*q*(2-q)).sum() * SDN
            best = max(best, paid - (loss + s*n)*SUP)
            if best > 1.3 * n:
                break
            # The following update does not enter the certificate.
            h1, h2 = np.einsum("dx,tdx->td", self.w1, self.f[:,k1]), np.einsum("dx,tdx->td", self.w2, self.f[:,k2])
            fill = np.einsum("td,tad->ta", h1, self.ov[...,:-1]) + np.einsum("td,tad->ta", h2, self.ov[...,1:])
            used = (self.w1 * np.take_along_axis(T,k1[...,None],2)[...,0] +
                    self.w2 * np.take_along_axis(T,k2[...,None],2)[...,0]).sum()
            step = .4 * .97 ** it
            q = np.clip(q + step * (1 - q - fill * B / np.maximum(A,1e-300)), 0, p)
            s = np.clip(s * np.exp(np.clip(step*(used/n - 1),-.6,.6)), 1e-6, 1e6)
        return best / n * SDN


def spikes(n, Kb, Ks, coarse, fine, reserve=0.):
    """Each nonzero bin is tested with P <= (n+reserve)/max K^s."""
    assert 1e-20 <= n <= 1 and 0 <= reserve <= 1
    assert all(len(b) == NB and np.all((b >= 0) & (b <= 1)) for b in (Kb,Ks))
    reserve = reserve if reserve >= 1e-20 else 0.
    worst, count, bad = 9., 0, 0
    todo = [(i, i + 10) for i in range(0, NB, 10)]
    while todo:
        i, j = todo.pop()
        k = Ks[i:j].max()
        if k == 0:
            continue
        count += 1
        P = (n + reserve) / max(k,1e-20) * SDN
        r = coarse.cert(n, P, i * HB, j * HB, Kb)
        if not r >= 1.01 and j - i > 2:
            h = (i + j) // 2
            todo += [(i, h), (h, j)]
            continue
        if not r >= 1.01:
            r = fine.cert(n, P, i * HB, j * HB, Kb)
        if not r >= 1.01 and j - i > 1:
            todo += [(i, i + 1), (i + 1, j)]
            continue
        worst = min(worst, r)
        bad += not r >= 1.001
    return worst, count, bad


# ------------------------------------------------------------------ part 5: lower end (README 10)
def lower_end():
    """BCC Ewald lower endpoint by outward dyadic arithmetic, §10."""
    from math import isqrt
    digits, bits, cutoff = 360, 1280, 800
    S = 1 << bits

    def up(p, q):
        return -(-p // q)

    def atan_bound(k):
        # Alternating series, even number of terms, then add the next for upper.
        lo = hi = 0
        power = k
        for j in range(320):
            d = power * (2*j + 1)
            term = -S if j % 2 else S
            lo += term // d
            hi += up(term, d)
            power *= k * k
        return lo, hi + up(S, 641 * power)

    l5, h5 = atan_bound(5)
    l239, h239 = atan_bound(239)
    pl, ph = 16*l5 - 4*h239, 16*h5 - 4*l239
    al, ah = S, 2*S
    while ah - al > 1:
        m = (al + ah) // 2
        if m**3 <= 2*S**3:
            al = m
        else:
            ah = m
    assert 10*pl > 31*S and 4*al > 5*S and 10*ah < 13*S

    def pos_exp(x, upper):
        # Input and output scaled by S. Bound exp(x/S) in the requested direction.
        assert 0 < x <= 2048*S
        v = up(x, 2048) if upper else x // 2048
        term = total = S
        for j in range(1, 201):
            if upper:
                term = up(v * term, j*S)
            else:
                term = ((v * term) >> bits) // j
            total += term
        if upper:
            total += term
        for _ in range(11):
            total = up(total * total, S) if upper else (total * total) >> bits
        return total

    direct = [0] * (cutoff + 1)
    dual = [0] * (cutoff + 1)
    for i in range(isqrt(cutoff) + 1):
        for j in range(isqrt(cutoff - i*i) + 1):
            for k in range(isqrt(cutoff - i*i - j*j) + 1):
                n = i*i + j*j + k*k
                if n == 0:
                    continue
                m = 1 << ((i > 0) + (j > 0) + (k > 0))
                if i % 2 == j % 2 == k % 2:
                    direct[n] += m
                if (i+j+k) % 2 == 0:
                    dual[n] += m
    upper_sum = 0
    for n in range(1, cutoff + 1):
        if direct[n]:
            # x=pi R^2, R=(2^(1/3)/2) sqrt(n). Lower-bound the positive
            # series for erf(sqrt(x))/R by Horner recursion downwards.
            r = isqrt((al * al * n) // 4)
            xl = (pl * al**2 * n) // (4*S*S)
            xh = up(ph * ah**2 * n, 4*S*S)
            h = S
            for j in range(2800, 0, -1):
                h = S + ((h * (2*xl)) >> bits) // (2*j+1)
            term = up(S*S, r) - (2*h*S) // pos_exp(xh, True)
            assert term >= 0
            upper_sum += direct[n] * term
        if dual[n]:
            x = (pl * n * S*S) // (ah**2)
            upper_sum += dual[n] * up(S**3, x * pos_exp(x, False))

    first = cutoff + 1
    tail = up(108 * first**2 * S, 3**first)
    lower = ((3*S - upper_sum - tail) * 10**digits) // (2*S)
    check("BCC Ewald sum with outward dyadic bounds", lower > 14442 * 10**(digits-4))
    t = str(lower)
    return t[0] + "." + t[1:]


def upper_end():
    """Machin upper bound and upward rounding of the cube root."""
    def atan_sum(k, n):
        return sum(Fr((-1)**j, (2*j+1) * k**(2*j+1)) for j in range(n))
    pi_hi = 16*atan_sum(5, 41) - 4*atan_sum(239, 40)
    scale = 10**30
    t = (scale*(Fr(9, 10)-Fr(DELTA_STR)))**3 * (4*pi_hi/3)
    lo, hi = scale, 2*scale
    assert lo**3 < t < hi**3
    while hi - lo > 1:
        m = (lo+hi) // 2
        if m**3 < t:
            lo = m
        else:
            hi = m
    digits = str(hi)
    return digits[0] + "." + digits[1:]

# ------------------------------------------------------------------ the table: (packing radius, r_max, lambda, y0, y1, m, level)
# row k covers beta in [ROWS[k][0], ROWS[k-1][0]), beta = half the distance to the nearest particle in units of s; the first row covers all larger beta
ROWS = [
    (.948, 0, 0, 0, 0, .98, 0), (.9455, .97, 1, .899, -.047, .985, 0), (.943, .97, 1, .894, -.065, .985, 0),
    (.9405, .97, 1, .891, -.085, .985, 0), (.938, .97, 1, .883, -.096, .985, 0), (.9355, .97, 1, .878, -.112, .985, 0),
    (.9335, .97, 1, .873, -.134, .985, 1), (.932, .97, 1, .865, -.142, .985, 1), (.931, .97, 1, .86, -.149, .985, 0),
    (.93, .97, 1, .852, -.142, .985, 1), (.929, .97, 1, .847, -.148, .985, 1), (.928, .97, 1, .844, -.153, .985, 1),
    (.927, .97, 1, .841, -.162, .985, 1), (.9265, .965, 1, .838, -.135, .985, 1), (.926, .965, 1, .838, -.14, .985, 1),
    (.9255, .965, 1, .838, -.145, .985, 1), (.925, .965, 1, .833, -.143, .985, 1), (.9245, .965, 1, .833, -.145, .985, 1),
    (.924, .965, 1, .828, -.143, .985, 1), (.9235, .965, 1, .828, -.146, .985, 1), (.923, .965, 1, .828, -.157, .985, 1),
    (.9225, .965, 1, .825, -.162, .985, 1), (.922, .965, 1, .822, -.162, .985, 1), (.9215, .965, 1, .819, -.162, .985, 1),
    (.9205, .965, 1, .814, -.155, .985, 1), (.92, .955, 1, .814, -.105, .985, 1), (.919, .965, 1, .8, -.139, .985, 1),
    (.918, .965, 1, .8, -.153, .985, 1), (.917, .965, 1, .8, -.167, .985, 1), (.9155, .965, 1, .8, -.181, .985, 1),
    (.914, .96, 1, .797, -.174, .985, 1), (.9125, .955, 1, .792, -.15, .985, 1), (.9105, .95, 1, .787, -.126, .985, 1),
    (.908, .95, 1, .787, -.163, .985, 1), (.905, .95, 1, .779, -.186, .985, 1), (.901, .95, 1, .768, -.218, .985, 1),
    (.896, .945, 1, .757, -.217, .985, 1), (.892, .93, 1, .746, -.15, .985, 0), (.887, .93, 1, .738, -.195, .985, 0),
    (.881, .92, 1, .72, -.145, .985, 0), (.88, .905, 1, .715, -.078, .985, 0), (.876, .905, 1, .72, -.11, .985, 0),
    (.871, .905, 1, .655, -.02, .9875, 0), (.865, .895, 1, .65, .01, .9875, 0), (.859, .89, 1, .643, -.02, .9875, 0),
    (.854, .885, 1, .623, -.016, .9875, 0), (.849, .88, 1, .612, -.015, .9875, 0), (.845, .875, 1, .578, .035, .9875, 0),
    (.841, .87, .761, .672, -.074, .9875, 0), (.8395, .87, .728, .618, .012, .9875, 0), (.837, .86, 1, .586, .038, .9875, 0),
    (.833, .86, 1, .554, .064, .9875, 0), (.829, .86, .655, .59, .093, .9875, 0), (.8275, .85, .931, .517, .154, .9875, 0),
    (.825, .85, .913, .509, .156, .9875, 0), (.821, .85, .588, .569, .156, .9875, 0), (.818, .845, .836, .489, .184, .9875, 0),
    (.817, .84, .803, .481, .219, .9875, 0), (.8155, .84, .792, .473, .227, .9875, 0), (.813, .84, .776, .468, .223, .99, 0),
    (.8125, .835, .751, .468, .246, .99, 0), (.8115, .835, .746, .468, .243, .99, 0), (.81, .835, .736, .468, .238, .99, 0),
    (.808, .84, .481, .667, -.074, .99, 0), (.805, .835, .468, .633, .036, .99, 0), (.8025, .83, .449, .622, .079, .99, 0),
    (.7985, .83, .434, .611, .081, .9925, 0), (.7945, .825, .412, .603, .11, .9925, 0), (.7915, .82, .393, .603, .121, .9925, 0),
    (.7865, .82, .379, .598, .112, .9925, 0), (.7805, .815, .357, .595, .123, .9925, 0), (.7725, .81, .332, .592, .126, .9925, 0),
    (.77, .8, .295, .6, .141, .9925, 0), (.767, .8, .284, .711, -.11, .9925, 0), (.762, .795, .271, .674, 0, .9925, 0),
    (.754, .795, .251, .64, .05, .9925, 0), (.744, .785, .223, .627, .109, .9925, 0), (.729, .79, .191, .607, .099, .9925, 0),
    (.709, .765, .153, .651, .095, .9925, 0), (.701, .76, .114, .64, .106, .9925, 0), (.7, .75, .101, .643, .129, .9925, 0),
    (.65, .75, .1, .684, .046, .9925, 0), (.55, .71, .075, .673, .061, .995, 0), (.45, .585, .105, .678, .056, .995, 0),
    (0, .55, .008, .75, 0, .995, 0),
]


def refine(rows):
    # Refine only the distance intervals with small margins.
    result = []
    for i,(rp,b,l,y,z,t,g) in enumerate(rows):
        args = (b,l,y+(.02 if i else 0),z,max(t,.986),1 if 4<=i<=37 else g)
        if i in (6,7,9,10,11,12,24,25,26,29,32):
            result.append(((rp+rows[i-1][0])/2,*args))
        result.append((rp,*args))
    return result


ROWS = refine(ROWS)



def main():
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    variance()
    budget()
    coarse, fine = Spike(60, 45, 40, 32, 60), Spike(100, 75, 60, 48, 90)
    assert all(a[0] > b[0] for a, b in zip(ROWS[:-1], ROWS[1:])) and ROWS[-1][0] == 0
    bp, block = 0, []
    for k, (rp, rmax, lam, y0, y1, m, level) in enumerate(ROWS):
        assert k == 0 or (rp < bp < rmax < 1 and 0 < lam <= 1 and 0 <= m <= 1)
        Phi, n, v, K, Ks = row(rp, bp, rmax, lam, y0, y1, m, level)
        worst, count, bad = spikes(n, to_bins(v, K), to_bins(v, Ks), coarse, fine, max(0.,Phi-DELTA-1.e-11)) if n > 0 else (9., 0, 0)
        print(k, "beta", rp, "lower %.11g spike %.6f boxes %d bad %d" % (Phi, worst, count, bad), flush=True)
        block.append((Phi, worst, count, bad))
        bp = rp
        if k % 10 == 0 or k == len(ROWS) - 1:
            P = min(b[0] for b in block)
            check("rows down to beta = %-6g: Phi >= DELTA, spikes" % rp, P >= DELTA * (1 + 1e-3) and not any(b[3] for b in block),
                  "min Phi %.4e, worst spike ratio %.3f (%d certificates)" % (P, min(b[1] for b in block), sum(b[2] for b in block)))
            block = []
    low = lower_end()
    high = upper_end()
    if not all(OK):
        sys.exit("some check failed: no claim")
    print("all %d checks passed; Lieb-Oxford constant in [%s..., %s...]" % (len(OK), low[:20], high[:20]))
    print(json.dumps({"interval": [low, high]}))


if __name__ == "__main__":
    main()
