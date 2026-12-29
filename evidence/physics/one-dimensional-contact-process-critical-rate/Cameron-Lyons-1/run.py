# SPDX-License-Identifier: Apache-2.0
# Modified by Cameron-Lyons with OpenAI Codex (gpt-6.3-astra).
# Extinction verifier adapted from Samuil Petkov (SamPetkov), #331938, stage 1,
# after #301940, #302016, #294414, #292847 and #288286.
# This version keeps the last input symbol as an explicit occupied-branch state,
# propagates separate dual images and radii, and checks the covered word count.
"""Lower bound for the basic contact process on the line, infection per neighbour."""

import os

for name in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS", "VECLIB_MAXIMUM_THREADS"):
    os.environ[name] = "1"
if os.uname().machine.lower() in ("x86_64", "amd64"):
    os.environ["OPENBLAS_CORETYPE"] = "Haswell"
    os.environ["NPY_DISABLE_CPU_FEATURES"] = (
        "AVX512F,AVX512CD,AVX512_KNL,AVX512_KNM,AVX512_SKX,AVX512_CLX,AVX512_CNL,AVX512_ICL"
    )

import gc
import json
import sys
import time
from fractions import Fraction
from itertools import pairwise

import numpy as np

T0 = time.time()


def _log(*args):
    print("[%5.1fs]" % (time.time() - T0), *args, file=sys.stderr, flush=True)


def verify_lower_bound():
    N = 202
    P = 6697
    CHI = 84
    DEPTH = 13
    REG = 0.007
    POLISH = 7

    LAM = P / 4096.0
    CREDIT = 85 / 32768.0
    MARGIN = 2.0**-15
    HEIGHT = 4096
    LIMIT = 8_000_000
    T01, T11 = 0.11, 0.55

    # --- Untrusted Part A: construct candidate MPS potential & dual metrics ---
    def operator(n, l):
        I, O = np.eye(2), np.diag([0.0, 1.0])
        D = np.array([[0.0, 0.0], [1.0, -1.0]])
        F = l * np.array([[-1.0, 1.0], [0.0, 0.0]])
        W = np.zeros((8, 2, 2, 8))
        W[0, :, :, 0] = W[1, :, :, 1] = I
        W[1, :, :, 0] = D
        W[1, :, :, 2] = W[3, :, :, 0] = O
        W[1, :, :, 3] = W[2, :, :, 0] = F
        for b in range(2):
            for c in range(2):
                W[4 + b, c, b, 4 + c] = W[6 + b, b, c, 6 + c] = 1
        s = np.zeros((1, 2, 2, 8))
        s[0, 1, 1, 1] = s[0, 1, 1, 2] = s[0, 1, 0, 0] = 1
        s[0, 1, 1, 0] = -1 - l
        s[0, 1, 1, 5] = l
        s[0, 0, 0, 0] = -1
        s[0, 0, 0, 6] = s[0, 0, 1, 7] = 1
        e = np.zeros((8, 2, 2, 1))
        e[0, :, :, 0], e[1, :, :, 0], e[2, :, :, 0], e[3, :, :, 0] = I, D + F, F, O
        for b in range(2):
            e[4 + b, :, b, 0] = 1
            e[6 + b, b, 1, 0] = 1
        return [s] + [W] * (n - 2) + [e]

    def gmres(op, pre, b, x, m, tol):
        r = b - op(x)
        beta, nb = float(np.linalg.norm(r)), float(np.linalg.norm(b)) + 1e-300
        if beta <= tol * nb:
            return x
        V, Z, H = [r / beta], [], np.zeros((m + 1, m), dtype=np.float64)
        for j in range(m):
            Z.append(pre(V[j]))
            w = op(Z[j])
            for _ in range(2):
                for i in range(j + 1):
                    c = float(V[i] @ w)
                    H[i, j] += c
                    w = w - c * V[i]
            H[j + 1, j] = float(np.linalg.norm(w))
            e = np.zeros(j + 2, dtype=np.float64)
            e[0] = beta
            y = np.linalg.lstsq(H[: j + 2, : j + 1], e, rcond=None)[0]
            if float(np.linalg.norm(H[: j + 2, : j + 1] @ y - e)) <= tol * nb or H[j + 1, j] < 1e-14 * beta:
                break
            V.append(w / H[j + 1, j])
        for c, z in zip(y, Z):
            x = x + c * z
        return x

    def sym(a):
        return (a + a.T) / 2

    def low(G):
        return np.linalg.cholesky(G + 1e-14 * np.trace(G) / len(G) * np.eye(len(G)))

    class Solver:
        def __init__(s, n, l):
            s.n, s.l, s.W = n, l, operator(n, l)
            s.T = np.array([[1 - T01, T01], [1 - T11, T11]])
            s.pi = np.array([1 - T11, T01]) / (1 - T11 + T01)
            s.U = [np.ones((1, 2, 1)) for _ in range(n)]
            s.L, s.R = [None] * (n + 1), [None] * (n + 1)
            o4, o3, o2 = np.ones((2, 1, 1, 1)), np.ones((2, 1, 1)), np.ones((2, 1))
            s.L[0], s.R[n] = (o4, o3, o2, o2), (o4, o3, o2)
            s.v = s.shift = 0.0
            for i in range(n - 1, 0, -1):
                s.canon_r(i)
                s.up_r(i)

        def reward(s, i):
            return np.array([-1.0, s.l]) if i == 0 else np.ones(2)

        def canon_r(s, i):
            U = s.U[i]
            b = U.shape[2]
            B = [low(s.R[i + 1][1][q]) for q in (0, 1)]
            Q, r = np.linalg.qr(np.concatenate([np.sqrt(s.pi[q]) * (U[:, q] @ B[q]) for q in (0, 1)], 1).T)
            s.U[i] = np.stack(
                [np.linalg.solve(B[q].T, Q[q * b : (q + 1) * b]).T / np.sqrt(s.pi[q]) for q in (0, 1)], 1
            )
            s.U[i - 1] = np.tensordot(s.U[i - 1], r.T, (2, 0))

        def canon_l(s, i):
            U = s.U[i]
            a = U.shape[0]
            B = [low(s.L[i][1][q]) for q in (0, 1)]
            Q, r = np.linalg.qr(np.concatenate([np.sqrt(s.pi[q]) * (B[q].T @ U[:, q]) for q in (0, 1)], 0))
            s.U[i] = np.stack(
                [np.linalg.solve(B[q].T, Q[q * a : (q + 1) * a]) / np.sqrt(s.pi[q]) for q in (0, 1)], 1
            )
            s.U[i + 1] = np.tensordot(r, s.U[i + 1], (1, 0))

        def up_r(s, i):
            U, W, T = s.U[i], s.W[i], s.T
            R, G, g = s.R[i + 1]
            out = np.zeros((2, U.shape[0], W.shape[0], U.shape[0]))
            RU = np.einsum("qbwc,asc->qbwas", R, U)
            for a, o, c, d in zip(*np.nonzero(W)):
                out[o][:, a, :] += W[a, o, c, d] * (U[:, o] @ RU[o][:, d, :, c])
            GG = np.stack([U[:, o] @ G[o] @ U[:, o].T for o in (0, 1)])
            s.R[i] = (
                np.tensordot(T, out, (1, 0)),
                np.tensordot(T, GG, (1, 0)),
                T @ np.stack([U[:, o] @ g[o] for o in (0, 1)]),
            )

        def up_l(s, i):
            U, W, T = s.U[i], s.W[i], s.T
            L, G, g, f = s.L[i]
            out = np.zeros((2, U.shape[2], W.shape[3], U.shape[2]))
            LU = np.einsum("qawc,csb->qawsb", L, U)
            for a, o, c, d in zip(*np.nonzero(W)):
                out[o][:, d, :] += W[a, o, c, d] * (U[:, o].T @ LU[o][:, a, c, :])
            GG = np.stack([U[:, o].T @ G[o] @ U[:, o] for o in (0, 1)])
            gg = np.stack([g[o] @ U[:, o] for o in (0, 1)])
            ff = np.stack([s.reward(i)[o] * (f[o] @ U[:, o]) for o in (0, 1)])
            s.L[i + 1] = (np.tensordot(T, out, (1, 0)), np.tensordot(T, GG, (1, 0)), T @ gg, T @ ff)

        def local(s, i, two, x, tol):
            Lc, Gl, gl, fl = s.L[i]
            j = i + 2 if two else i + 1
            Rc, Gr, gr = s.R[j]
            W, F = s.W[i], s.reward(i)
            a, b = Gl.shape[1], Gr.shape[1]
            if two:
                W = (
                    np.tensordot(W, s.W[i + 1], (3, 0))
                    .transpose(0, 1, 3, 2, 4, 5)
                    .reshape(W.shape[0], 4, 4, -1)
                )
                fo, la = np.array([0, 0, 1, 1]), np.array([0, 1, 0, 1])
                p = np.array([s.pi[u] * s.T[u, v] for u in (0, 1) for v in (0, 1)])
                F = F[fo]
            else:
                fo = la = np.array([0, 1])
                p = s.pi
            d, sp = len(p), np.sqrt(p)
            Bl, Br = [low(G) for G in Gl], [low(G) for G in Gr]
            iBl, iBr = [np.linalg.inv(B) for B in Bl], [np.linalg.inv(B) for B in Br]
            keys = {}
            for w, o, c, r in zip(*np.nonzero(W)):
                keys.setdefault((o, c, r), []).append((w, W[w, o, c, r]))
            K = sorted(keys, key=lambda k: (k[0], k[2], k[1]))
            LM = np.stack(
                [
                    sp[o]
                    / sp[c]
                    * iBl[fo[o]]
                    @ sum(v * Lc[fo[o]][:, w, :] for w, v in keys[(o, c, r)])
                    @ iBl[fo[c]].T
                    for o, c, r in K
                ]
            )
            kc = np.array([k[1] for k in K])
            grp = sorted({(k[0], k[2], la[k[1]]) for k in K})
            RM = np.stack([iBr[lc] @ Rc[la[o]][:, r, :].T @ iBr[la[o]].T for o, r, lc in grp])
            G_idx = np.zeros((len(grp), len(K)), dtype=np.float64)
            O_idx = np.zeros((d, len(grp)), dtype=np.float64)
            for gi, g_key in enumerate(grp):
                O_idx[g_key[0], gi] = 1.0
                for q, k in enumerate(K):
                    if (k[0], k[2], la[k[1]]) == g_key:
                        G_idx[gi, q] = 1.0
            g = np.stack([sp[o] * np.outer(iBl[fo[o]] @ gl[fo[o]], iBr[la[o]] @ gr[la[o]]) for o in range(d)])
            f = np.stack(
                [sp[o] * F[o] * np.outer(iBl[fo[o]] @ fl[fo[o]], iBr[la[o]] @ gr[la[o]]) for o in range(d)]
            )
            M = d * a * b
            zero = lambda m: (np.zeros(m), np.eye(m))
            EL = [
                np.linalg.eigh(sym(iBl[q] @ Lc[q][:, 0, :] @ iBl[q].T)) if i > 0 else zero(a) for q in (0, 1)
            ]
            ER = [
                np.linalg.eigh(sym(iBr[q] @ Rc[q][:, 1, :] @ iBr[q].T)) if j < s.n else zero(b)
                for q in (0, 1)
            ]
            VL, VR = np.stack([EL[q][1] for q in fo]), np.stack([ER[q][1] for q in la])
            den = np.stack(
                [np.minimum(EL[fo[o]][0][:, None] + ER[la[o]][0][None, :], 0) - 1.5 for o in range(d)]
            )
            VLt, VRt = VL.transpose(0, 2, 1), VR.transpose(0, 2, 1)

            def H64(X):
                Tm = LM @ X[kc]
                S64 = np.tensordot(G_idx, Tm, (1, 0)) @ RM
                return np.tensordot(O_idx, S64, (1, 0)) - s.shift * X

            op = lambda z: np.append((H64(z[:M].reshape(d, a, b)) + z[M] * g).ravel(), g.ravel() @ z[:M])
            pre = lambda z: np.append((VL @ ((VLt @ z[:M].reshape(d, a, b) @ VR) / den) @ VRt).ravel(), z[M])
            X0 = np.stack([sp[o] * Bl[fo[o]].T @ x[:, o] @ Br[la[o]] for o in range(d)])
            X0 = X0 - (g * X0).sum() / (g * g).sum() * g
            z = gmres(
                op, pre, np.append((-f - s.shift * X0).ravel(), 0.0), np.append(X0.ravel(), s.v), 25, tol
            )
            if s.target >= 60:
                # Keep a sensitive micro-solve from destabilizing the remaining sites.
                delta = z[:M].reshape(d, a, b) - X0
                dv = float(z[M] - s.v)
                fraction = min(
                    1.0, 0.00004 / (float(np.linalg.norm(delta)) + 1e-25), 0.000003 / (abs(dv) + 1e-25)
                )
                if fraction < 1:
                    z[M] = s.v + fraction * dv
                    z[:M] = X0.ravel() + fraction * delta.ravel()
            s.v, X = float(z[M]), z[:M].reshape(d, a, b)
            raw = [iBl[fo[o]].T @ X[o] @ iBr[la[o]] / sp[o] for o in range(d)]
            return np.stack(raw, 1), Bl, Br, iBl, iBr

        def split(s, i, res, chi, right):
            x, Bl, Br, iBl, iBr = res
            a, _, b = x.shape
            q = np.sqrt(s.pi)
            Y = np.concatenate(
                [
                    np.concatenate([q[u] * q[v] * Bl[u].T @ x[:, 2 * u + v] @ Br[v] for v in (0, 1)], 1)
                    for u in (0, 1)
                ],
                0,
            )
            Q, S, V = np.linalg.svd(Y, full_matrices=False)
            k = max(1, min(chi, int((S > 1e-12 * S[0]).sum())))
            A = np.stack([iBl[u].T @ Q[u * a : (u + 1) * a, :k] / q[u] for u in (0, 1)], 1)
            B = np.stack([V[:k, v * b : (v + 1) * b] @ iBr[v] / q[v] for v in (0, 1)], 1)
            if right:
                s.U[i], s.U[i + 1] = A, S[:k, None, None] * B
                s.up_l(i)
            else:
                s.U[i], s.U[i + 1] = A * S[:k], B
                s.up_r(i + 1)

        def sweep(s, chi, tol, two):
            s.target = chi
            n = s.n
            if two:
                for right in (True, False):
                    for i in range(n - 1) if right else range(n - 2, -1, -1):
                        x = np.tensordot(s.U[i], s.U[i + 1], (2, 0))
                        s.split(i, s.local(i, True, x.reshape(x.shape[0], 4, -1), tol), chi, right)
                return
            for i in range(n):
                s.U[i] = s.local(i, False, s.U[i], tol)[0]
                if i < n - 1:
                    s.canon_l(i)
                    s.up_l(i)
            for i in range(n - 1, -1, -1):
                s.U[i] = s.local(i, False, s.U[i], tol)[0]
                if i > 0:
                    s.canon_r(i)
                    s.up_r(i)

    def regauge(M, p, q, tol):
        n, w, w2 = len(M), np.sqrt([1 - p, p]), np.sqrt([1 - q, q])
        r, C = np.ones((1, 1)), []
        for A in M[:-1]:
            Q, r2 = np.linalg.qr(np.concatenate([w[b] * (r @ A[b]) for b in (0, 1)], 0))
            C.append(np.stack(np.split(Q, 2)) / w[:, None, None])
            r = r2
        C.append(np.stack([r @ M[-1][b] for b in (0, 1)]))
        Z, out = np.ones((1, 1)), [None] * n
        for i in range(n - 1, 0, -1):
            Q, S, Y = np.linalg.svd(
                np.concatenate([w2[b] * (C[i][b] @ Z) for b in (0, 1)], 1), full_matrices=False
            )
            k = max(1, int((S > tol).sum()))
            g = np.sqrt(S[:k])
            out[i] = np.stack(np.split(g[:, None] * Y[:k], 2, axis=1)) / w2[:, None, None]
            Z = Q[:, :k] * g
        out[0] = np.stack([C[0][b] @ Z for b in (0, 1)])
        return out

    def coordinates(M, p, q, floor):
        n, w, w2 = len(M), np.sqrt([1 - p, p]), np.sqrt([1 - q, q])
        R, K = [np.ones((1, 1))], []
        for j in range(n - 1):
            A = M[j]
            Q, r = np.linalg.qr(np.concatenate([w[b] * (R[-1] @ A[b]) for b in (0, 1)], 0))
            K.append(np.stack(np.split(Q, 2)) / w[:, None, None])
            R.append(r)
        K.append(np.stack([R[-1] @ M[n - 1][b] for b in (0, 1)]))
        C, L, U, g = [None] * n, [np.ones((1, 1))] * (n + 1), np.ones((1, 1)), np.ones(1)
        for i in range(n - 1, 0, -1):
            X = [K[i][b] @ U * g for b in (0, 1)]
            K[i] = None
            U, S, _ = np.linalg.svd(np.concatenate([w2[b] * X[b] for b in (0, 1)], 1), full_matrices=True)
            g = np.maximum(np.sqrt(np.concatenate([S, np.zeros(len(U) - len(S))])), floor)
            C[i] = np.stack([(U / g).T @ x for x in X])
            L[i] = (U / g).T @ R[i]
            R[i] = None
        C[0] = np.stack([K[0][b] @ U * g for b in (0, 1)])
        return C, L

    def join(Y, Z, M, want_q, images=None, separate=False):
        """Propose a common upper bound, or propagate heuristic covariance images."""
        L = np.linalg.cholesky(M)
        d, U = np.linalg.eigh(L.T @ (Y - Z) @ L)
        k = int((d <= 0).sum())
        Q = new = None
        if want_q:
            if len(d) - k <= k:
                t = np.linalg.solve(L.T, U[:, k:] * np.sqrt(d[k:]))
                Q = Z + t @ t.T
            else:
                t = np.linalg.solve(L.T, U[:, :k] * np.sqrt(-d[:k]))
                Q = Y + t @ t.T
            Q = sym(Q)
        if images is not None:
            G = L @ U
            # For the occupied branch a positive or negative eigenspace goes
            # to a different next label. Both are retained until that merge.
            if separate:
                a, b = G[:, k:].T @ images[0], G[:, :k].T @ images[1]
                return Q, (a.T @ a, b.T @ b)
            cutoff = 0.000001 * max(1e-25, d.max(), -d.min())
            prob = np.clip(0.5 + 0.5 / cutoff * d, 0, 1)
            a = (G.T[prob > 0] * np.sqrt(prob[prob > 0])[:, None]) @ images[0]
            b = (G.T[prob < 1] * np.sqrt(1 - prob[prob < 1])[:, None]) @ images[1]
            new = a.T @ a + b.T @ b
        return Q, new

    def prefixes(C, k):
        Pmat = np.ones((1, 1))
        for A in C[:k]:
            Pmat = np.concatenate([Pmat @ A[0], Pmat @ A[1]])
        return Pmat

    def metrics(C, c, depth, steps, good=0.55, p=0.5, reg=REG):
        unit = lambda x: x * len(x) / np.trace(x) + reg * np.eye(len(x))
        n, Pmat = len(C), prefixes(C, depth)
        w = np.ones(1)
        for _ in range(depth):
            w = np.concatenate([(1 - p) * w, p * w])
        G = [None] * n
        G[depth] = unit((Pmat * w[:, None]).T @ Pmat)
        for i in range(depth, n - 1):
            G[i + 1] = unit((1 - p) * C[i][0].T @ G[i] @ C[i][0] + p * C[i][1].T @ G[i] @ C[i][1])
        best, pick = np.inf, [g.astype(np.float32) if g is not None else None for g in G]
        for t in range(steps):
            Q, pairs = np.ones((1, 1)), [None] * n
            for i in range(n - 1, depth - 1, -1):
                p0, p1 = sym(C[i][0] @ Q @ C[i][0].T), sym(C[i][1] @ Q @ C[i][1].T)
                Q = join(p0, p1, G[i], True)[0]
                pairs[i] = (p0, p1)
            a = np.maximum(((Pmat @ Q) * Pmat).sum(1), 0.0) / (c * c)
            am = float(a.mean())
            _log(
                "metric",
                t,
                "mean",
                round(am, 5),
                "max",
                round(float(a.max()), 6),
                "frac",
                round(float((a < 0.94).mean()), 4),
            )
            if am < best:
                best = am
                pick = [g.astype(np.float32) if g is not None else None for g in G]
            if best < good or t + 1 == steps:
                del pairs
                break
            e = 0.75 if t < 8 else 0.72
            reg = min(reg, max(0.001, reg * (0.8 if t >= 7 else 1.0)))
            G[depth] = (1 - e) * G[depth] + e * unit((Pmat * (a**1.25)[:, None]).T @ Pmat)
            for i in range(depth, n - 1):
                p0, p1 = pairs[i]
                G[i + 1] = (1 - e) * G[i + 1] + e * unit(join(p0, p1, G[i], False, C[i])[1])
                pairs[i] = None
        del Pmat, G
        gc.collect()
        return pick

    # Numerical enclosures use only the stored values of the proposals.
    # Factorizations, coordinate choices and metric selection are untrusted.
    UNIT, UF, TINY, EPS = 2.0**-53, 1e-290, 1e-200, 2.0**-14

    def gam(k):
        if k * UNIT >= 1e-3:
            raise ArithmeticError("inner product length too large")
        return 1.02 * k * UNIT

    def mirror(A):
        return np.tril(A) + np.tril(A, -1).T

    def guard(*matrices):
        for X in matrices:
            if not np.isfinite(X).all() or not (np.max(np.abs(X)) < 2.0**50):
                raise ArithmeticError("magnitude bound")

    def dyadic(U):
        H = [x.copy() for x in U]
        H[1] = np.tensordot(H[0][0], H[1], (1, 0))
        H[-2] = np.tensordot(H[-2], H[-1][:, :, 0], (2, 0))
        H[0], H[-1] = np.eye(2)[None, :, :], np.eye(2)[:, :, None]
        for i in range(1, len(H) - 1):
            H[i] = np.rint(H[i] * 2.0**30) / 2.0**30
            if not np.isfinite(H[i]).all() or abs(H[i]).max() > 2.0**9:
                raise ArithmeticError("core out of range")
            if not (H[i] * 2.0**30 == np.rint(H[i] * 2.0**30)).all():
                raise ArithmeticError("core not dyadic multiple of 2^-30")
        return H

    def drift_site(H, c, i):
        n, X = len(H), H[i]
        z, o = X[:, 0], X[:, 1]
        if i == 0:
            w = H[1].shape[2]
            rows = [
                np.concatenate([-z, np.zeros((1, 2 + w)), [[1.0, c - 1.0]]], 1),
                np.concatenate([-LAM * o, [[0.0, 1.0]], LAM * H[1][1:2, 1], [[0.0, c + LAM]]], 1),
            ]
            return rows, [abs(r) for r in rows]
        zp, op = H[i - 1][:, 0], H[i - 1][:, 1]
        birth, heal, birthp, healp = LAM * (o - z), z - o, LAM * (op - zp), zp - op
        pair, size = [], []
        for y in (0, 1):
            for f, acc in ((lambda t: t, pair), (abs, size)):
                Xy = f(X[:, y])
                if y == 0:
                    d0, d1 = np.zeros((len(zp), X.shape[2])), f(healp) @ f(z) + f(op) @ f(birth)
                else:
                    d0, d1 = f(birthp) @ f(o), f(healp) @ f(o)
                drop = f(H[i - 1][:, y])
                if i < n - 1:
                    left = np.concatenate([Xy, d0, d1], 0)
                    prev = np.concatenate([np.zeros((len(Xy), len(Xy))), f(zp), f(op)], 0)
                    waiting = np.zeros((len(left), 2 * len(Xy)))
                    waiting[:, y * len(Xy) : (y + 1) * len(Xy)] = prev
                    blocks = [np.concatenate([left, waiting], 1), f(H[i + 1][:, y]), drop, np.ones((1, 1))]
                    T = np.zeros((sum(t.shape[0] for t in blocks), sum(t.shape[1] for t in blocks)))
                    r = k = 0
                    for t in blocks:
                        T[r : r + t.shape[0], k : k + t.shape[1]] = t
                        r, k = r + t.shape[0], k + t.shape[1]
                else:
                    last = f(heal if y else birth)
                    T = np.concatenate(
                        [
                            Xy,
                            d0 + f(zp) @ last,
                            d1 + f(op) @ last,
                            np.ones((1, 1)),
                            drop[:, 1:2],
                            np.ones((1, 1)),
                        ],
                        0,
                    )
                acc.append(T)
        return pair, size

    class Sector:
        def __init__(self, H, c, b, part):
            self.H, self.c, self.b, self.part = H, c, b, part
            self.keep = [np.array([0])]
            for prev, nxt in pairwise(H):
                r, _, s = prev.shape
                total = s + 2 * r + nxt.shape[2] + r + 1
                if b:
                    self.keep.append(np.r_[: total - r - 1, total - 1])
                else:
                    self.keep.append(np.r_[:s, total - r - 1 : total])
            self.keep.append(np.array([0]))

        def __len__(self):
            return len(self.H)

        def __getitem__(self, i):
            pair = drift_site(self.H, self.c, i)[self.part]
            if i == 0:
                pair = [pair[self.b], pair[self.b]]
            index = np.ix_(self.keep[i], self.keep[i + 1])
            return [A[index] for A in pair]

    def h_at(H, X):
        t = np.ones((len(X), 1))
        for A, b in zip(H, X.T):
            t = np.where(b[:, None] == 1, t @ A[:, 1], t @ A[:, 0])
        return t[:, 0]

    def direct_drift(H, x):
        n, h = len(x), lambda y: h_at(H, np.array([y]))[0]
        if x[0] == 0:
            return -1 + h(list(x[1:]) + [1]) - h(x)
        d = LAM * (1 + h([1] + list(x[:-1])) - h(x))
        for i in range(n):
            y = list(x)
            y[i] = 1 - y[i]
            rate = 1 if x[i] else LAM * ((x[i - 1] if i else 0) + (x[i + 1] if i < n - 1 else 1))
            if rate:
                d += rate * (h(y) - h(x))
        return d

    def dominate(pairs, metric):
        m = len(metric)
        w = np.sqrt(np.diag(metric) / np.trace(metric) + 1e-12)
        if not (np.isfinite(w).all() and (w > 2.0**-30).all() and (w < 2.0).all()):
            raise ArithmeticError("scaling weights")
        ww = np.outer(w, w)
        Nmat = join(pairs[0][0], pairs[1][0], metric, True)[0]
        slack = max(0.0, -min(np.linalg.eigvalsh((Nmat - Y) * ww)[0] for Y, _ in pairs))
        rt = np.sqrt(np.maximum(np.diag(Nmat), 0))
        pad = (
            4 * (np.maximum(pairs[0][1], pairs[1][1]) @ w + gam(m + 4) * rt * (rt @ w)) / w
            + 4 * slack / w**2
            + 1e-40
        )
        Nmat = mirror(Nmat + np.diag(pad))
        for Y, err in pairs:
            S = Nmat - Y
            L = np.linalg.cholesky(S - 0.6 * np.diag(pad))
            guard(Nmat, Y, L)
            E = S - L @ L.T
            R = err + gam(m + 2) * (abs(L) @ abs(L).T) + gam(2) * (abs(S) + abs(E)) + TINY
            off = abs(E) + R
            if not (
                (np.diag(E) - np.diag(R)) * w > 1.0001 * ((off - np.diag(np.diag(off))) @ w) + TINY
            ).all():
                raise ArithmeticError("order check failed")
        return Nmat

    def congruence(A, Q, B, g):
        rb = B.sum(axis=1)
        E = g * (B @ abs(Q) @ B.T) + 3.0 * UF * (1.0 + rb[None, :] + rb[:, None]) + TINY
        res = mirror((A @ Q) @ A.T)
        guard(res, E)
        return res, np.maximum(E, E.T)

    # At positive depths index the live prefix by its last letter.
    def contexts(i):
        return (0,) if i == 0 else ((1,) if i == 1 else (0, 1))

    class Last:
        """Keep only the reachable waiting block at each cut and last bit."""

        def __init__(self, H, c, part):
            self.H, self.c, self.b, self.part = H, c, 1, part
            self.core = Sector(H, c, 1, part)
            self.keep = [{0: np.array([0])}]
            for i, (prev, nxt) in enumerate(pairwise(H), 1):
                r, _, a = prev.shape
                after = nxt.shape[2]
                self.keep.append(
                    {
                        z: np.r_[:a, a + z * r : a + (1 + z) * r, a + 2 * r : a + 2 * r + after + 1]
                        for z in contexts(i)
                    }
                )
            self.keep.append({z: np.array([0]) for z in contexts(len(H))})

        def __len__(self):
            return len(self.H)

        def __getitem__(self, i):
            M = self.core[i]
            return {
                z: {y: M[y][np.ix_(ii, jj)] for y, jj in self.keep[i + 1].items()}
                for z, ii in self.keep[i].items()
            }

    def last_coordinates(M, p, q, floor):
        """Balance incoming histories separately for each ending bit."""
        n = len(M)
        R, K = [{0: np.ones((1, 1))}, {1: M[0][0][1]}], [None]
        for i in range(1, n - 1):
            x = M[i]
            X = {z: {} for z in contexts(i)}
            rr = {}
            w = {z: (1.0 if i == 1 else np.sqrt(p if z else 1 - p)) for z in contexts(i)}
            for y in (0, 1):
                a = [w[z] * (R[-1][z] @ x[z][y]) for z in contexts(i)]
                Q, rr[y] = np.linalg.qr(np.concatenate(a))
                for z, t in zip(contexts(i), np.split(Q, [len(a[0])] if len(a) == 2 else [])):
                    X[z][y] = t / w[z]
            K.append(X)
            R.append(rr)
        x = M[n - 1]
        K.append({z: {y: R[-1][z] @ x[z][y] for y in (0, 1)} for z in (0, 1)})
        C, L = [None] * n, [None] * (n + 1)
        U = L[n] = {z: np.ones((1, 1)) for z in (0, 1)}
        for i in range(n - 1, 0, -1):
            C[i], L[i], V = {}, {}, {}
            for z in contexts(i):
                X = [K[i][z][y] @ U[y] for y in (0, 1)]
                B, S, _ = np.linalg.svd(
                    np.concatenate([np.sqrt(1 - q) * X[0], np.sqrt(q) * X[1]], 1), full_matrices=True
                )
                g = np.maximum(np.sqrt(np.concatenate([S, np.zeros(len(B) - len(S))])), floor)
                V[z] = B * g
                C[i][z] = [(B / g).T @ x for x in X]
                L[i][z] = (B / g).T @ R[i][z]
            U = V
            K[i] = R[i] = None
        L[0] = {0: np.ones((1, 1))}
        C[0] = {0: {1: U[1]}}
        return C, L

    def last_metrics(C, c, depth, steps, good=0.7, reg=0.004):
        """Fit dual weights. Sum incoming images only within a common child label."""
        n = len(C)
        W = [None] * n
        P = {1: C[0][0][1]}
        B = (0, 1)
        for i in range(1, depth):
            P = {y: np.concatenate([P[z] @ C[i][z][y] for z in P]) for y in B}

        def normalize(X):
            mass = sum(np.trace(x) for x in X.values())
            count = sum(len(x) for x in X.values())
            return {z: x * (count / mass) + reg * np.eye(len(x)) for z, x in X.items()}

        W[depth] = normalize({z: P[z].T @ P[z] for z in B})
        for i in range(depth, n - 1):
            W[i + 1] = normalize({y: sum(C[i][z][y].T @ W[i][z] @ C[i][z][y] for z in B) for y in B})
        best, pick = np.inf, None
        for t in range(steps):
            Q = {z: np.ones((1, 1)) for z in B}
            pairs = [None] * n
            for i in range(n - 1, depth - 1, -1):
                pairs[i] = {z: tuple(sym(C[i][z][y] @ Q[y] @ C[i][z][y].T) for y in B) for z in B}
                Q = {z: join(*pairs[i][z], W[i][z], True)[0] for z in B}
            a = {z: np.maximum(((P[z] @ Q[z]) * P[z]).sum(1), 0) / (c * c) for z in B}
            vals = np.concatenate(list(a.values()))
            loss = float(vals.mean())
            _log(
                "last metric",
                t,
                "mean",
                round(loss, 5),
                "max",
                round(float(vals.max()), 6),
                "frac",
                round(float((vals < 0.94).mean()), 4),
            )
            if loss < best:
                best = loss
                pick = [None if w is None else {z: w[z].astype(np.float32) for z in B} for w in W]
            if best < good or (t >= 31 and best < 0.92) or t + 1 == steps:
                del pairs
                break
            e = 0.68 if t < 7 else 0.62

            def mix(w, x, e=e):
                return {z: (1 - e) * w[z] + e * x[z] for z in B}

            W[depth] = mix(W[depth], normalize({z: (P[z] * a[z][:, None]).T @ P[z] for z in B}))
            for i in range(depth, n - 1):
                nexts = [join(*pairs[i][z], W[i][z], False, C[i][z], True)[1] for z in B]
                W[i + 1] = mix(W[i + 1], normalize({y: nexts[0][y] + nexts[1][y] for y in B}))
                pairs[i] = None
        return pick

    def alphabet(i, b):
        return (b,) if i == 0 else (0, 1)

    def bounds(M, mag, C, L, G, depth):
        """Verify suffix enclosures and assemble the forward error vectors."""
        n, b = len(M), M.b
        labels = lambda i: contexts(i) if b else (0,)
        S = {z: np.ones((1, 1)) for z in labels(n)}
        Q, v = [None] * n + [S], [None] * n
        for i in range(n - 1, -1, -1):
            old = S
            S, Q[i], v[i] = {}, {}, {}
            Mi, magi = M[i], mag[i]
            for z in labels(i):
                g = G[i][z].astype(np.float64) if i >= depth else None
                R = L[i][z]
                spairs, qpairs = [], []
                v[i][z] = {}
                for y in alphabet(i, b):
                    nxt = y if b else 0
                    T = Mi[z][y] if b else Mi[y]
                    B = magi[z][y] if b else magi[y]
                    A, D, Z = C[i][z][y], L[i + 1][nxt], old[nxt]
                    guard(T, B, A, D, Z, R)
                    if max(*T.shape, *A.shape, *D.shape, *Z.shape, *R.shape) > 3 * CHI + 1:
                        raise ArithmeticError("local dimensions")
                    if not (np.diag(Z) > 0).all():
                        raise ArithmeticError("suffix diagonal")
                    size = np.sqrt(np.diag(Z)) + UF
                    k = sum(T.shape) + sum(A.shape)
                    scaled = 1.01 * (abs(D) @ size) + TINY
                    E = gam(k + 12) * (abs(R) @ B + abs(A) @ abs(D)) + TINY
                    rho = 1.01 * ((abs(R @ T - A @ D) + E) @ size) + TINY
                    v[i][z][y] = (
                        1.01 * (rho + gam(k) * (abs(A) @ scaled)) + TINY,
                        1.01 * UF * (float(scaled.sum()) + 1.0) + TINY,
                    )
                    guard(rho, *v[i][z][y])
                    if i >= depth:
                        w = np.sqrt(np.diag(g) / np.trace(g))
                        if not ((w > 2.0**-30) & (w < 2)).all():
                            raise ArithmeticError("error weights")
                        Y, Ec = congruence(A, Q[i + 1][nxt], abs(A), gam(2 * A.shape[1] + 2))
                        extra = (1 + 1 / EPS) * 1.01 * rho * (rho @ w) / w + TINY
                        Y = (1 + EPS) * Y
                        qpairs.append(
                            (
                                Y + np.diag(extra),
                                (1 + 2 * EPS) * Ec + gam(4) * (abs(Y) + np.diag(extra)) + TINY,
                            )
                        )
                    if i:
                        spairs.append(congruence(T, Z, B, gam(4 * k + 12)))
                if qpairs:
                    Q[i][z] = dominate(qpairs, g)
                if spairs:
                    W = R.T @ (g if i >= depth else np.eye(len(R))) @ R
                    S[z] = dominate(spairs, sym(W / np.trace(W)) + 1e-9 * np.eye(len(W)))
                    if i == 1 and b == 0:
                        _log("height", float(np.sqrt(S[z][1, 1])))
                        if not S[z][1, 1] < HEIGHT**2:
                            raise ArithmeticError("potential range")
            L[i + 1] = G[i] = None
        return Q, v

    def cover(C, Q, v, threshold, depth, b, batch=800):
        """Each list element denotes a disjoint prefix family at a common depth."""
        if not MARGIN < threshold < 1:
            raise ArithmeticError("drift shift")
        n, count, accounted = len(C), 0, 0
        stack = [(0, {0: (np.ones((1, 1)), np.zeros(1))})]
        while stack:
            i, live = stack.pop()
            children = {}
            for z, (Pmat, r) in live.items():
                for y in alphabet(i, b):
                    err, u = v[i][z][y]
                    row = Pmat @ C[i][z][y]
                    new_r = (r + abs(Pmat) @ err + u) * (1 + 1e-9) + TINY
                    guard(row, new_r)
                    children.setdefault(y if b else 0, []).append((row, new_r))
            i += 1
            rem = {}
            for z, cs in children.items():
                p = np.concatenate([h[0] for h in cs])
                r = np.concatenate([h[1] for h in cs])
                count += len(p)
                if i >= depth:
                    Hq = Q[i][z]
                    k, ap = 2 * len(Hq) + 2, abs(p)
                    s = 1.01 * np.sqrt(np.maximum(np.diag(Hq), 0)) + TINY
                    a = ((p @ Hq) * p).sum(1) + gam(k) * (ap @ s) ** 2 + 3 * UF * (ap.sum(1) + 1.0) + TINY
                    gap = (threshold - MARGIN) - 1.01 * r
                    closed = np.isfinite(a) & np.isfinite(gap) & (gap > 0) & (a < (1 - 1e-9) * gap * gap)
                    if i == n and not closed.all():
                        raise ArithmeticError("insufficient drift bound")
                    accounted += int(np.count_nonzero(closed)) << (n - i)
                    p, r = p[~closed], r[~closed]
                if len(p):
                    rem[z] = (p, r)
            for j in range(0, max((len(p) for p, _ in rem.values()), default=0), batch):
                stack.append(
                    (
                        i,
                        {
                            z: (p[j : j + batch].copy(), r[j : j + batch].copy())
                            for z, (p, r) in rem.items()
                            if j < len(p)
                        },
                    )
                )
            if count > LIMIT:
                raise ArithmeticError("too many prefixes")
        if accounted != 1 << (n - 1):
            raise ArithmeticError("incomplete word cover")
        _log("covered", b, accounted, "words by", count, "visited prefixes")

    _log(f"Solving MPS potential for lambda = {P}/4096 (N={N}, CHI={CHI})")
    S = Solver(N, LAM)
    sched = [(8, 2, 1e-5), (16, 2, 1e-5), (24, 2, 1e-5), (36, 1, 1e-5), (50, 1, 1e-5), (64, 1, 1e-6)]
    sched.append((CHI, 1, 1e-6))
    for chi, sw, tol in sched:
        S.shift = 0 if chi <= 16 else (0.29 if chi <= 36 else (0.46 if chi <= 50 else 0.68))
        for _ in range(sw):
            S.sweep(chi, tol, True)
            _log("sweep", chi, round(S.v, 10))
            if chi >= 36 and not (0.001 < S.v < 0.009):
                raise ArithmeticError("diverging")
    S.shift = 0.64
    for p_i in range(POLISH):
        S.sweep(CHI, 1e-7 if p_i == 0 and POLISH >= 3 else 1e-8, False)

        _log("fine", p_i, round(S.v, 10))
        if not (0.002 < S.v < 0.007):
            raise ArithmeticError("diverging")

    swap = lambda cores: [x.transpose(1, 0, 2) for x in cores]
    H = dyadic(swap(regauge(swap(S.U), 0.3, 0.3, 1e-12)))
    c = round(S.v * 2**20) / 2.0**20

    del S
    if not (
        MARGIN < c - CREDIT < c + CREDIT < 1
        and CREDIT == 85 / 32768
        and MARGIN == 1 / 32768
        and 0 < P < 2**13
        and Fraction(LAM) == Fraction(P, 4096)
        and c.as_integer_ratio()[1] <= 2**20
        and (c - 1.0).as_integer_ratio()[1] <= 2**20
        and (c + LAM).as_integer_ratio()[1] <= 2**20
    ):
        raise ArithmeticError("dyadic range / binary64 exactness check failed")
    gc.collect()
    _log(f"Rounded trial potential (c={c:.7f})")

    old_err = np.seterr(invalid="raise", divide="raise", over="raise")
    try:
        for b in (0, 1):
            thresh = c + CREDIT if b else c - CREDIT
            M = Last(H, c, 0) if b else Sector(H, c, 0, 0)
            mag = Last(H, c, 1) if b else Sector(H, c, 0, 1)
            rng = np.random.default_rng(0)
            for _ in range(6):
                bits = (rng.random(N) < 0.4).astype(int).tolist()
                bits[0] = b
                ref = direct_drift(H, bits)
                z, x = 0, np.ones((1, 1))
                for i, y in enumerate(bits):
                    x = x @ (M[i][z][y] if b else M[i][y])
                    z = y if b else 0
                if abs(x[0, 0] - c - ref) > 1e-9:
                    raise ArithmeticError("transfer matrices disagree with generator")
            if b:
                C, L = last_coordinates(M, 0.1, 0.1, 0.0025)
                _log("conditioned coordinates")
                G = last_metrics(C, thresh, DEPTH, 39, good=0.825, reg=0.004)
            else:
                C, L = coordinates(M, 0.1, 0.1, 0.0025)
                _log("drop coordinates")
                G = metrics(C, thresh, DEPTH, 39, good=0.72, reg=0.007)
                C = [{0: t} for t in C]
                L = [{0: t} for t in L]
                G = [{0: t} for t in G]
            _log("metrics", b)
            if max(max(t.shape) for t in H) > CHI:
                raise ArithmeticError("core rank")
            Q, v = bounds(M, mag, C, L, G, DEPTH)
            del G, L
            gc.collect()
            _log("suffix bounds", b)
            cover(C, Q, v, thresh, DEPTH, b)
            del M, mag, C, Q, v
            gc.collect()
    finally:
        np.seterr(**old_err)
    return Fraction(P, 4096)


if __name__ == "__main__":
    print(json.dumps({"interval": [str(verify_lower_bound()), "1.942"]}))
