import OMAReductions.R_heisenberg_icosahedron_single_metamagnetic_transition_R1_H2_R1

/-!
Proof of OMA.R_heisenberg_icosahedron_single_metamagnetic_transition_R1_H2_R1.H3 (the low branch): two ground states at the same
field h > 0, both with magnetisation below 4.80, have the same magnetisation.

Method (n_v = twelve star vectors of the icosahedron, X = (1/4) sum_v s_v n_v^T, G = X X^T, M = magnetisation):
  1. BranchStmt: for 0 <= h <= 2.945 an explicit family of configurations with a three-fold axis along the field solves twelve
     quadratic equations. A contraction with rational data gives existence and enclosures on 13 field cells.
  2. IdentStmt, GaugeStmt: after a rotation that makes X symmetric, the energy minus the energy of the branch is an exact sum over
     the six axes of the icosahedron plus a square. DomStmt: near the branch each axis term, completed by quadratic terms whose sum
     over the axes is not positive, is bounded below by a positive multiple of the squared deviation (S-procedure with rational
     multipliers, polynomial models with error bounds in the angle, integer arithmetic in the kernel).
  3. win1, win2, win3: three rounded sum of squares inequalities for the zero field energy with the square of the distance of G to a
     curve G(M) on the right side, for M in [0, 3.3], [3.1, 4.45], [4.3, 4.8]. A checker with a soundness proof (IcoSOS) evaluates
     the certificates in the kernel; the rounding errors are part of the inequalities.
  4. LocStmt: the windows and the energy of the branch force G of a ground state with M < 4.80 into the region where 2. applies, so
     that its magnetisation is the one of the branch. HighStmt: for h >= 2.945 the decagon state has a lower energy than every
     state with M < 4.80.

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/heisenberg-icosahedron-single-metamagnetic-transition.R1.H2.R1.lean
-- Credit: @budnitzjacob-design (reduction R1.H2.R1, which this step belongs to); @mrjohnson27 (reduction R1 and its public lemmas in IcoGraph)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/398099 (step R1.H2.R1.H2, the checker IcoSOS is an adapted version of the one there)
-- Credit: @king-p3nguin

Prior work: a computer-assisted proof that the transition is unique, with other certificates and not in Lean, was published before this
file in https://github.com/RyGuy108/conjecture-lab (problems/icosahedron_spin_jump, December 2026). The mathematical result is
therefore not new. The certificates, the checkers and the proofs below were made for this file; no data or code was taken from
that repository.
-/

namespace LowB
open OMA.S_heisenberg_icosahedron_single_metamagnetic_transition

/-- Spin space. -/
abbrev V := EuclideanSpace ℝ (Fin 3)

/-- Conjugate of the golden ratio. -/
noncomputable def fb : ℝ := (1 - Real.sqrt 5) / 2

/-- Length of the star vectors. -/
noncomputable def lenS : ℝ := Real.sqrt (1 + fb ^ 2)

/-- Star vectors: the vertices with the golden ratio replaced by its conjugate. -/
noncomputable def star0 : Fin 12 → V :=
  ![!₂[0, 1, fb], !₂[0, 1, -fb], !₂[0, -1, fb], !₂[0, -1, -fb],
    !₂[1, fb, 0], !₂[1, -fb, 0], !₂[-1, fb, 0], !₂[-1, -fb, 0],
    !₂[fb, 0, 1], !₂[fb, 0, -1], !₂[-fb, 0, 1], !₂[-fb, 0, -1]]

/-- Unit star vectors. -/
noncomputable def nv (v : Fin 12) : V := lenS⁻¹ • star0 v

/-- Antipodal vertex. -/
def anti : Fin 12 → Fin 12 := ![3, 2, 1, 0, 7, 6, 5, 4, 11, 10, 9, 8]

/-- Magnetisation along `e`. -/
noncomputable def mag (s : Fin 12 → V) (e : V) : ℝ := ∑ v, inner ℝ (s v) e

/-- Energy in a field of strength `h` along `e`. -/
noncomputable def En (h : ℝ) (s : Fin 12 → V) (e : V) : ℝ := energy 0 s - h * mag s e

/-- The matrix `X = (1/4) sum_v s_v n_v^T` (row = spin component, column = lattice component). -/
noncomputable def Xm (s : Fin 12 → V) (i j : Fin 3) : ℝ := (1 / 4) * ∑ v, s v i * nv v j

/-- The matrix `G = X X^T` (spin components). -/
noncomputable def Gm (s : Fin 12 → V) (i j : Fin 3) : ℝ := ∑ k, Xm s i k * Xm s j k

/-! ### The exact branch: scaled unknowns `z = (al0..al3, be0..be3, el0..el3)` at the field `h` -/

noncomputable def q0 (z : Fin 12 → ℝ) : ℝ := z 8 * z 0
noncomputable def q1 (z : Fin 12 → ℝ) : ℝ := z 8 * z 1 + z 9 * z 0
noncomputable def q2 (z : Fin 12 → ℝ) : ℝ := z 8 * z 2 + z 9 * z 1 + z 10 * z 0
noncomputable def q3 (z : Fin 12 → ℝ) : ℝ := z 8 * z 3 + z 9 * z 2 + z 10 * z 1 + z 11 * z 0
noncomputable def q4 (z : Fin 12 → ℝ) : ℝ := z 9 * z 3 + z 10 * z 2 + z 11 * z 1
noncomputable def q5 (z : Fin 12 → ℝ) : ℝ := z 10 * z 3 + z 11 * z 2
noncomputable def q6 (z : Fin 12 → ℝ) : ℝ := z 11 * z 3
noncomputable def r0 (z : Fin 12 → ℝ) : ℝ := z 8 * z 4
noncomputable def r1 (z : Fin 12 → ℝ) : ℝ := z 8 * z 5 + z 9 * z 4
noncomputable def r2 (z : Fin 12 → ℝ) : ℝ := z 8 * z 6 + z 9 * z 5 + z 10 * z 4
noncomputable def r3 (z : Fin 12 → ℝ) : ℝ := z 8 * z 7 + z 9 * z 6 + z 10 * z 5 + z 11 * z 4
noncomputable def r4 (z : Fin 12 → ℝ) : ℝ := z 9 * z 7 + z 10 * z 6 + z 11 * z 5
noncomputable def r5 (z : Fin 12 → ℝ) : ℝ := z 10 * z 7 + z 11 * z 6
noncomputable def r6 (z : Fin 12 → ℝ) : ℝ := z 11 * z 7
noncomputable def u0 (h : ℝ) (z : Fin 12 → ℝ) : ℝ := z 0 * z 0 + h ^ 2 * (z 4 * z 4)
noncomputable def u1 (h : ℝ) (z : Fin 12 → ℝ) : ℝ :=
  2 * (z 0 * z 1) + h ^ 2 * (2 * (z 4 * z 5)) + 2 * (z 0 * z 4)
noncomputable def u2 (h : ℝ) (z : Fin 12 → ℝ) : ℝ :=
  2 * (z 0 * z 2) + z 1 * z 1 + h ^ 2 * (2 * (z 4 * z 6) + z 5 * z 5) + 2 * (z 0 * z 5 + z 1 * z 4)
noncomputable def u3 (h : ℝ) (z : Fin 12 → ℝ) : ℝ :=
  2 * (z 0 * z 3 + z 1 * z 2) + h ^ 2 * (2 * (z 4 * z 7 + z 5 * z 6)) + 2 * (z 0 * z 6 + z 1 * z 5 + z 2 * z 4)
noncomputable def u4 (h : ℝ) (z : Fin 12 → ℝ) : ℝ :=
  2 * (z 1 * z 3) + z 2 * z 2 + h ^ 2 * (2 * (z 5 * z 7) + z 6 * z 6)
    + 2 * (z 0 * z 7 + z 1 * z 6 + z 2 * z 5 + z 3 * z 4)
noncomputable def u5 (h : ℝ) (z : Fin 12 → ℝ) : ℝ :=
  2 * (z 2 * z 3) + h ^ 2 * (2 * (z 6 * z 7)) + 2 * (z 1 * z 7 + z 2 * z 6 + z 3 * z 5)
noncomputable def u6 (h : ℝ) (z : Fin 12 → ℝ) : ℝ :=
  z 3 * z 3 + h ^ 2 * (z 7 * z 7) + 2 * (z 2 * z 7 + z 3 * z 6)
noncomputable def u7 (z : Fin 12 → ℝ) : ℝ := 2 * (z 3 * z 7)

/-- The twelve quadratic equations of the exact branch. -/
noncomputable def sysF (h : ℝ) (z : Fin 12 → ℝ) : Fin 12 → ℝ :=
  ![q0 z - Real.sqrt 5 * z 0 - 2 / 5 * Real.sqrt 5 * (h ^ 2 * z 2) - 1 / 45 * (h ^ 4 * (q4 z + 2 / 3 * (h ^ 2 * q6 z))),
    q1 z - z 1 - 1 / 45 * (h ^ 4 * q5 z),
    q2 z + Real.sqrt 5 * z 2 + 2 / 3 * (h ^ 2 * (q4 z + 2 / 3 * (h ^ 2 * q6 z))) - 1 / 45 * (h ^ 4 * q6 z),
    q3 z - z 3 + 2 / 3 * (h ^ 2 * q5 z),
    r0 z + 5 * z 4 + 2 * z 1 + h ^ 2 * (6 / 5 * z 3 + 2 * z 6) - 1 - 1 / 45 * (h ^ 4 * (r4 z + 2 / 3 * (h ^ 2 * r6 z))),
    r1 z + Real.sqrt 5 * z 5 - 2 * Real.sqrt 5 * (2 / 5 * z 2 + z 5 + 3 / 5 * (h ^ 2 * z 7)) - 1 / 45 * (h ^ 4 * r5 z),
    r2 z - z 6 + 2 / 3 * (h ^ 2 * (r4 z + 2 / 3 * (h ^ 2 * r6 z))) - 1 / 45 * (h ^ 4 * r6 z),
    r3 z + Real.sqrt 5 * z 7 + 2 / 3 * (h ^ 2 * r5 z),
    1 - u0 h z + 1 / 45 * (h ^ 4 * (u4 h z + 2 / 3 * (h ^ 2 * u6 h z))),
    1 / 45 * (h ^ 4 * (u5 h z + 2 / 3 * (h ^ 2 * u7 z))) - u1 h z,
    1 / 45 * (h ^ 4 * u6 h z) - u2 h z - 2 / 3 * (h ^ 2 * (u4 h z + 2 / 3 * (h ^ 2 * u6 h z))),
    1 / 45 * (h ^ 4 * u7 z) - u3 h z - 2 / 3 * (h ^ 2 * (u5 h z + 2 / 3 * (h ^ 2 * u7 z)))]

/-- `z` solves the branch equations at the field `h`. -/
def Sys (h : ℝ) (z : Fin 12 → ℝ) : Prop := ∀ i, sysF h z i = 0

noncomputable def x0 (h : ℝ) (z : Fin 12 → ℝ) : ℝ := z 0 + h ^ 2 * z 2 / 5
noncomputable def x1 (h : ℝ) (z : Fin 12 → ℝ) : ℝ := 2 / 5 * (h ^ 2 * z 2) + h ^ 2 * z 5 + 3 / 5 * (h ^ 4 * z 7)
/-- Half of the magnetisation of the branch. -/
noncomputable def pi3 (h : ℝ) (z : Fin 12 → ℝ) : ℝ :=
  2 * (h * z 1) + 6 / 5 * (h ^ 3 * z 3) + 6 * (h * z 4) + 2 * (h ^ 3 * z 6)
/-- Energy of the branch at the field `h` (field term included). -/
noncomputable def E3 (h : ℝ) (z : Fin 12 → ℝ) : ℝ := -6 * z 8 - 2 * (h ^ 2 * z 10) - h * pi3 h z

/-! ### Functions of `c = <n, e>` on one axis (gradient quotients are divided by `h^3`, the quadratic one by `h^6`) -/

noncomputable def Wf (h c : ℝ) : ℝ := h ^ 3 * (c ^ 4 - 2 / 3 * c ^ 2 + 1 / 45)
noncomputable def pn (h : ℝ) (z : Fin 12 → ℝ) (c : ℝ) : ℝ := h * z 1 * c + h ^ 3 * z 3 * c ^ 3
noncomputable def pe (h : ℝ) (z : Fin 12 → ℝ) (c : ℝ) : ℝ := h * z 4 + h ^ 3 * z 6 * c ^ 2
noncomputable def mn (h : ℝ) (z : Fin 12 → ℝ) (c : ℝ) : ℝ := z 0 + h ^ 2 * z 2 * c ^ 2
noncomputable def me (h : ℝ) (z : Fin 12 → ℝ) (c : ℝ) : ℝ := h ^ 2 * z 5 * c + h ^ 4 * z 7 * c ^ 3
noncomputable def lp (h : ℝ) (z : Fin 12 → ℝ) (c : ℝ) : ℝ := z 8 + h ^ 2 * z 10 * c ^ 2
noncomputable def lm (h : ℝ) (z : Fin 12 → ℝ) (c : ℝ) : ℝ := h * z 9 * c + h ^ 3 * z 11 * c ^ 3
noncomputable def gpn (h : ℝ) (z : Fin 12 → ℝ) (c : ℝ) : ℝ := h ^ 2 * q5 z * c
noncomputable def gpe (h : ℝ) (z : Fin 12 → ℝ) (c : ℝ) : ℝ :=
  h ^ 2 * r4 z + 2 / 3 * (h ^ 4 * r6 z) + h ^ 4 * r6 z * c ^ 2
noncomputable def gmn (h : ℝ) (z : Fin 12 → ℝ) (c : ℝ) : ℝ :=
  h * q4 z + 2 / 3 * (h ^ 3 * q6 z) + h ^ 3 * q6 z * c ^ 2
noncomputable def gme (h : ℝ) (z : Fin 12 → ℝ) (c : ℝ) : ℝ := h ^ 3 * r5 z * c
noncomputable def vE (h : ℝ) (z : Fin 12 → ℝ) (c : ℝ) : ℝ :=
  h * u4 h z + 2 / 3 * (h ^ 3 * u6 h z) + h ^ 3 * u6 h z * c ^ 2
noncomputable def vO (h : ℝ) (z : Fin 12 → ℝ) (c : ℝ) : ℝ :=
  (h ^ 2 * u5 h z + 2 / 3 * (h ^ 4 * u7 z)) * c + h ^ 4 * u7 z * c ^ 3
noncomputable def t2 (h : ℝ) (z : Fin 12 → ℝ) : ℝ :=
  z 8 * u6 h z + z 9 * (u5 h z + 2 / 3 * (h ^ 2 * u7 z)) + z 10 * (u4 h z + 2 / 3 * (h ^ 2 * u6 h z))
    + Real.sqrt 5 * (h ^ 2 * (z 7 * z 7) + 2 * (z 2 * z 7)) - (z 3 * z 3 + 2 * (z 3 * z 6))
noncomputable def t4 (h : ℝ) (z : Fin 12 → ℝ) : ℝ :=
  h ^ 2 * (z 9 * u7 z + z 10 * u6 h z + z 11 * (u5 h z + 2 / 3 * (h ^ 2 * u7 z)))
noncomputable def t6 (h : ℝ) (z : Fin 12 → ℝ) : ℝ := h ^ 4 * (z 11 * u7 z)
noncomputable def Cc (h : ℝ) (z : Fin 12 → ℝ) (c : ℝ) : ℝ :=
  15 / 8 * (t2 h z + 2 / 3 * t4 h z + 19 / 45 * t6 h z) + t4 h z + 2 / 3 * t6 h z + t6 h z * c ^ 2

/-- Reference values on an axis: symmetric part `ph` and antisymmetric part `mh` of the branch spins. -/
noncomputable def ph (h : ℝ) (z : Fin 12 → ℝ) (n e : V) : V := pn h z (inner ℝ n e) • n + pe h z (inner ℝ n e) • e
noncomputable def mh (h : ℝ) (z : Fin 12 → ℝ) (n e : V) : V := mn h z (inner ℝ n e) • n + me h z (inner ℝ n e) • e

/-- Contribution of one axis to the energy difference; `dp`, `dm` are the deviations, `x = Delta n`. -/
noncomputable def Tax (h : ℝ) (z : Fin 12 → ℝ) (n e dp dm x : V) : ℝ :=
  Cc h z (inner ℝ n e) * Wf h (inner ℝ n e) ^ 2
    + 2 * Wf h (inner ℝ n e) * (inner ℝ (gpn h z (inner ℝ n e) • n + gpe h z (inner ℝ n e) • e) dp
        + inner ℝ (gmn h z (inner ℝ n e) • n + gme h z (inner ℝ n e) • e) dm)
    + (lp h z (inner ℝ n e) - 1) * inner ℝ dp dp + 2 * lm h z (inner ℝ n e) * inner ℝ dp dm
    + (lp h z (inner ℝ n e) - Real.sqrt 5) * inner ℝ dm dm + 2 * Real.sqrt 5 * inner ℝ (dm - x) (dm - x)

/-- The two constraints on an axis (they say that both spins of the axis are unit vectors). -/
noncomputable def K1 (h : ℝ) (z : Fin 12 → ℝ) (n e dp dm : V) : ℝ :=
  2 * (inner ℝ (ph h z n e) dp + inner ℝ (mh h z n e) dm) + Wf h (inner ℝ n e) * vE h z (inner ℝ n e)
    + inner ℝ dp dp + inner ℝ dm dm
noncomputable def K2 (h : ℝ) (z : Fin 12 → ℝ) (n e dp dm : V) : ℝ :=
  2 * (inner ℝ (ph h z n e) dm + inner ℝ (mh h z n e) dp) + Wf h (inner ℝ n e) * vO h z (inner ℝ n e)
    + 2 * inner ℝ dp dm

/-! ### Quantities of a configuration relative to the branch -/

noncomputable def ps (s : Fin 12 → V) (v : Fin 12) : V := (1 / 2 : ℝ) • (s v + s (anti v))
noncomputable def ms (s : Fin 12 → V) (v : Fin 12) : V := (1 / 2 : ℝ) • (s v - s (anti v))
noncomputable def dpv (h : ℝ) (z : Fin 12 → ℝ) (e : V) (s : Fin 12 → V) (v : Fin 12) : V := ps s v - ph h z (nv v) e
noncomputable def dmv (h : ℝ) (z : Fin 12 → ℝ) (e : V) (s : Fin 12 → V) (v : Fin 12) : V := ms s v - mh h z (nv v) e
/-- `Delta = X - (x0 1 + x1 e e^T)`. -/
noncomputable def De (h : ℝ) (z : Fin 12 → ℝ) (e : V) (s : Fin 12 → V) (i j : Fin 3) : ℝ :=
  Xm s i j - ((if i = j then x0 h z else 0) + x1 h z * (e i * e j))
/-- A matrix applied to a vector. -/
noncomputable def ap (D : Fin 3 → Fin 3 → ℝ) (y : V) : V := WithLp.toLp 2 fun i => ∑ j, D i j * y j

/-! ### Multipliers of the global quadratic terms -/

/-- The ten global terms of one axis; `x = Delta n`, `g = Delta e`. -/
noncomputable def Fsum (U : Fin 10 → ℝ) (n e dp x g : V) : ℝ :=
  2 * U 0 * inner ℝ g dp + U 1 * inner ℝ n x ^ 2 + U 2 * (inner ℝ n e * inner ℝ n x * inner ℝ e x)
    + U 3 * (inner ℝ n e ^ 2 * inner ℝ e x ^ 2) + U 4 * inner ℝ e x ^ 2 + U 5 * inner ℝ x x + U 6 * inner ℝ g g
    + U 7 * (inner ℝ n e ^ 2 * inner ℝ x x) + U 8 * (inner ℝ n e * inner ℝ x g) + U 9 * (inner ℝ n e ^ 2 * inner ℝ g g)

/-- Conditions under which the sum of the global terms over the six axes plus `U0^2 |g|^2` is nonpositive. -/
def Glob (U : Fin 10 → ℝ) : Prop :=
  4 / 5 * U 1 + 2 * U 5 + 2 / 5 * U 7 ≤ 0 ∧
  8 / 5 * U 1 + 4 * U 5 + 4 / 5 * U 7 + 4 / 5 * U 2 + 2 / 5 * U 3 + 2 * U 4 + 6 * U 6 + 4 / 5 * U 7 + 2 * U 8 + 2 * U 9
    + U 0 ^ 2 ≤ 0 ∧
  6 / 5 * U 1 + 3 * U 5 + 3 / 5 * U 7 + 4 / 5 * U 2 + 2 / 5 * U 3 + 2 * U 4 + 6 * U 6 + 4 / 5 * U 7 + 2 * U 8 + 2 * U 9
    + 4 / 5 * U 3 + U 0 ^ 2 ≤ 0 ∧
  2 / 5 * U 1 + U 5 + 1 / 5 * U 7 + 2 / 5 * U 1 ≤ 0 ∧
  (2 / 5 * U 1 + U 5 + 1 / 5 * U 7 - 1 / 5 * U 2) ^ 2 ≤
    (6 / 5 * U 1 + 3 * U 5 + 3 / 5 * U 7 + 4 / 5 * U 2 + 2 / 5 * U 3 + 2 * U 4 + 6 * U 6 + 4 / 5 * U 7 + 2 * U 8 + 2 * U 9
      + 4 / 5 * U 3 + U 0 ^ 2) * (2 / 5 * U 1 + U 5 + 1 / 5 * U 7 + 2 / 5 * U 1)

/-! ### Data -/

/-- Value of the polynomial with integer coefficients `l` (constant term first) at `t`. -/
noncomputable def pev (l : List ℤ) (t : ℝ) : ℝ := l.foldr (fun c a => (c : ℝ) + t * a) 0

/-- Field cells, in units of 1/10000. -/
def cellL : List (ℤ × ℤ) := [(0, 5000), (5000, 10000), (10000, 15000), (15000, 19500), (19500, 22000), (22000, 24000), (24000, 26000), (26000, 27000), (27000, 27600), (27600, 28200), (28200, 28600), (28600, 29000), (29000, 29450)]

/-- Field in cell `j` at the parameter `t` in `[-1, 1]`. -/
noncomputable def hh (j : ℕ) (t : ℝ) : ℝ :=
  ((((cellL.getD j (0, 0)).1 + (cellL.getD j (0, 0)).2 : ℤ) : ℝ) + (((cellL.getD j (0, 0)).2 - (cellL.getD j (0, 0)).1 : ℤ) : ℝ) * t) / 20000

/-- Centre polynomials of the branch in cell `j`, component `i`, powers of `t`; unit `10^-11`. -/
def cenL : List (List (List ℤ)) := [
 [[99886140320, -227471088, -113235090, 508295, 136989, 6113, 1101], [-19072123813, 52763493, 27205091, 830071, 216000, 5195, 919], [2525534582, 10450807, 5295088, 70109, 18060, 323, 56], [-1318039053, -14170138, -7187965, -103434, -26533, -407, -69], [19080554194, -35670974, -18193586, -361354, -94453, -2535, -456], [-705995733, -18862140, -9577522, -147666, -38453, -949, -172], [1183547974, 11264617, 5732710, 101216, 26330, 630, 112], [-62016013, -1338454, -683500, -14383, -3734, -84, -15], [223748102777, 283440992, 143386290, 1673633, 428231, 5926, 1004], [23628301670, 42589308, 20450885, -857225, -231336, -10520, -1906], [-6781386742, -37407917, -18956807, -254566, -65808, -1327, -235], [-262793982, 6617784, 3408987, 100916, 26261, 628, 109]],
 [[98984785904, -669211760, -106116070, 2052128, 280205, 25451, 2424], [-18847452388, 179058981, 38023639, 2930219, 333236, 20068, 1738], [2568480365, 33087247, 6188935, 236925, 24909, 1082, 70], [-1376400641, -45058139, -8494622, -343158, -34809, -1239, -63], [18931923982, -116100874, -22952246, -1302415, -153716, -10535, -1008], [-783868689, -60286336, -11508336, -525391, -61016, -4090, -412], [1230266674, 36325757, 7051431, 357146, 40632, 2460, 215], [-67605408, -4374254, -869929, -50202, -5585, -306, -24], [224909025139, 891442324, 164424651, 5500803, 549621, 18471, 1040], [23784258985, 105466425, 8404654, -3483674, -480313, -44617, -4321], [-6935177429, -118549802, -22230902, -876259, -95839, -5156, -451], [-234667705, 22377010, 4722476, 354822, 39791, 2181, 153]],
 [[97243784321, -1057514833, -84342893, 5811671, 744814, 78576, 7466], [-18307703238, 378958873, 65694597, 6742746, 675919, 54725, 4565], [2661743617, 61583007, 8311247, 490118, 39422, 1580, -50], [-1503840872, -84377783, -11499817, -677772, -48676, -895, 245], [18594625748, -229523507, -35591975, -3163887, -348065, -33398, -3318], [-955814646, -114996914, -16575153, -1266092, -140179, -14272, -1574], [1334724826, 70360289, 10426079, 822726, 82484, 6563, 504], [-80335963, -8664377, -1335785, -111334, -10293, -654, -30], [227403063762, 1634404288, 212326116, 10780533, 781588, 23540, -1063], [23991522537, 77391147, -28841144, -10001555, -1300199, -138468, -12952], [-7269940545, -221564989, -30327642, -1938775, -184428, -14199, -1188], [-167468778, 47002617, 8018540, 785494, 70840, 3790, 28]],
 [[94981933507, -1159414220, -22606306, 11418213, 1375561, 142567, 12946], [-17293876510, 652050868, 100100397, 10678575, 1012189, 84756, 6320], [2812664848, 89676191, 9749847, 596234, 24162, -3615, -1110], [-1710962110, -123077966, -13275600, -730805, -9547, 9268, 2191], [18002804380, -370208904, -52055580, -5565653, -621005, -65822, -6588], [-1245094358, -177077375, -22846841, -2301001, -275442, -33339, -3914], [1512953058, 109494516, 14142962, 1286229, 115621, 7514, 89], [-102535732, -13747476, -1816633, -157286, -11136, -208, 95], [231359560247, 2322607231, 236390370, 12493664, 497954, -43941, -12889], [23944804001, -168673923, -102503277, -19803479, -2374800, -234640, -18633], [-7816510767, -327591247, -37761421, -2956168, -266587, -20873, -1280], [-42813916, 79344356, 11557006, 1045812, 57697, -3404, -1496]],
 [[93176223657, -622891949, 17684170, 4215482, 294169, 16889, 712], [-15990371517, 588374196, 51977313, 3350348, 182923, 7641, 66], [2978087974, 69177527, 3892571, 89978, -8133, -1875, -230], [-1937226984, -94116316, -5003883, -52333, 20946, 3736, 446], [17275677658, -324575325, -27836195, -1994564, -138792, -8698, -440], [-1586469466, -150125161, -12114778, -892898, -71173, -5459, -377], [1723087081, 91549445, 6818692, 370895, 14328, -391, -166], [-128973987, -11504303, -835559, -37416, -399, 180, 29], [235593845565, 1752273499, 92208851, 2237107, -68747, -19791, -2261], [23343534195, -375011310, -74065053, -7164226, -471412, -22318, -349], [-8430366313, -261790081, -17381307, -891709, -43744, -1116, 115], [112794413, 68643142, 5235572, 195327, -7638, -2488, -315]],
 [[92140330678, -408341187, 30246191, 3562809, 195095, 7143, -71], [-14741287217, 650179726, 47400182, 2509786, 98542, 573, -454], [3115614668, 66997464, 2602357, -33511, -17284, -2230, -208], [-2122846687, -89516023, -2927288, 148649, 36245, 4462, 430], [16587984075, -358333959, -26804578, -1703496, -97437, -4143, -12], [-1902017884, -163528343, -11970921, -836242, -58543, -3616, -167], [1912268079, 95993513, 5786443, 220783, -1832, -1737, -248], [-152606837, -11897601, -658654, -15263, 1417, 274, 29], [239058560736, 1682426139, 64874184, 386246, -168004, -21570, -1883], [22381383012, -578776339, -78869006, -5774018, -269636, -3888, 916], [-8963579580, -267272513, -14772862, -623028, -16265, 1274, 285], [254315340, 71231588, 3798787, 5382, -21868, -3000, -278]],
 [[91476475831, -237823955, 56820572, 5359705, 239253, -2948, -2201], [-13229689544, 872981775, 64711393, 3200805, 49049, -15598, -2784], [3259388352, 76227712, 1748473, -303330, -57113, -6441, -517], [-2311645244, -97828760, -682431, 707514, 118911, 13967, 1275], [15748780237, -489434520, -39677886, -2630403, -127180, 863, 1223], [-2284711188, -223641170, -18721667, -1474546, -103538, -4890, 70], [2129063834, 121533013, 6850505, 79643, -44096, -8438, -1027], [-179125251, -14641677, -685860, 13065, 6678, 893, 79], [242682489022, 1939045944, 60898629, -2199784, -539986, -58873, -4536], [20857796359, -972245215, -119972463, -7841017, -195617, 29089, 5629], [-9562398156, -334190237, -18706808, -633366, 27090, 9779, 1364], [411551236, 85490785, 2986862, -345867, -75111, -8555, -675]],
 [[91266836514, -14072365, 20965581, 815625, 6160, -1380, -125], [-11763717685, 544423629, 19750421, 363113, -12646, -1862, -119], [3376296179, 39233611, -161539, -103534, -7778, -359, -7], [-2456812842, -46539878, 1171034, 229199, 17247, 917, 32], [14915853780, -313926466, -13271020, -407021, -3180, 809, 80], [-2667833351, -145637466, -6726835, -273865, -8095, -2, 20], [2326746066, 70880984, 1559838, -57462, -9640, -729, -38], [-202545342, -8247271, -125088, 9888, 1027, 54, 1], [245717421934, 1048949513, 10339972, -886712, -71887, -3263, -70], [19102326253, -693354537, -39103885, -985103, 18159, 3623, 229], [-10107683488, -196952050, -5185309, -17062, 10242, 940, 52], [544887484, 45427223, 18494, -129710, -10255, -474, -10]],
 [[91301357145, 35597343, 8965940, 174583, -1367, -228, -9], [-10840695928, 366082644, 7635799, 48388, -4229, -250, -7], [3438177487, 22669158, -285582, -35198, -1402, -29, 0], [-2527216811, -24430598, 927660, 78987, 3343, 94, 1], [14377919510, -215723925, -5483446, -86221, 911, 144, 7], [-2919248466, -101638773, -2938895, -69937, -924, 22, 2], [2443841995, 45148128, 396792, -30485, -2213, -89, -2], [-216013379, -5131758, -21423, 3876, 195, 5, 0], [247418073068, 644363230, 1742356, -309959, -12944, -277, 1], [17888978994, -495372850, -15617307, -163299, 7369, 480, 14], [-10436073168, -128084437, -1823757, 16660, 2588, 118, 3], [617014764, 26583679, -281469, -44948, -1852, -39, 0]],
 [[91409782462, 73492229, 9960011, 152922, -4260, -354, -11], [-10077676467, 397049780, 7802893, 3395, -7164, -335, -6], [3482068550, 21057337, -532641, -47497, -1656, -19, 2], [-2571678907, -19657424, 1489563, 109633, 4330, 101, 0], [13923867727, -238650370, -5965717, -72038, 2789, 236, 9], [-3134855047, -114261044, -3378479, -76141, -585, 47, 2], [2535443137, 46291093, 153087, -52124, -3242, -116, -2], [-226328316, -5164337, 6875, 5616, 239, 4, 0], [248711073455, 647177246, -449559, -424083, -15478, -209, 11], [16834591815, -559524838, -16378587, -82989, 12968, 634, 11], [-10699358424, -135086739, -1651554, 42546, 3940, 151, 2], [668665794, 24856096, -598639, -61251, -2206, -29, 2]],
 [[91560606510, 71915458, 4727074, 33672, -1516, -61, -1], [-9394296134, 281961098, 3415229, -16060, -2010, -50, 0], [3515451674, 12569863, -354843, -17449, -342, 1, 0], [-2599761346, -9129710, 939779, 41850, 1015, 12, 0], [13509236909, -172716652, -2785546, -13650, 1013, 43, 1], [-3335031150, -84110664, -1674000, -23269, -21, 9, 0], [2612752335, 30868232, -74296, -22855, -846, -17, 0], [-234888563, -3393385, 17366, 2159, 51, 0, 0], [249786368201, 427900600, -1260533, -157591, -3284, -6, 2], [15856278574, -409697542, -7354185, 6499, 3674, 92, 0], [-10928861276, -93438944, -607081, 21684, 1041, 21, 0], [708128813, 14872260, -419009, -22687, -465, -1, 0]],
 [[91723588829, 91174251, 4887633, 18971, -2173, -69, 0], [-8816875261, 295360977, 3266635, -34132, -2504, -47, 1], [3539027007, 10930273, -467619, -20110, -317, 5, 0], [-2613910256, -4835032, 1216114, 50399, 1117, 8, 0], [13152569838, -183986663, -2839535, -3715, 1486, 51, 1], [-3510134665, -91085816, -1813371, -23063, 73, 9, 0], [2673994668, 30268293, -233151, -30333, -1024, -18, 0], [-241587781, -3296386, 31537, 2562, 49, -1, 0], [250635813951, 420862249, -2284814, -183720, -3195, 26, 3], [15007580471, -438911372, -7219679, 39540, 4573, 84, -1], [-11117976683, -95572055, -450302, 30854, 1249, 19, 0], [736008357, 12909103, -566268, -26380, -451, 4, 0]],
 [[91939539528, 126127279, 6255932, -3815, -4681, -125, 1], [-8174862836, 347266220, 3767680, -81690, -4705, -56, 4], [3559943069, 9741284, -764183, -32031, -374, 20, 1], [-2618186465, 1192305, 1984942, 85701, 1885, 5, -1], [12748772830, -220547931, -3566369, 16133, 3305, 101, 0], [-3712099953, -111489023, -2477543, -31396, 255, 10, -1], [2736949273, 32428591, -577036, -56691, -1930, -29, 0], [-248424636, -3516567, 62172, 4186, 61, -3, 0], [251518002226, 459611827, -4479116, -297626, -4283, 135, 9], [14042768613, -527485134, -8652016, 116542, 8527, 92, -8], [-11322778363, -109145329, -275976, 60158, 2273, 21, -2], [760621024, 11394329, -944356, -42652, -609, 18, 1]]]

/-- Weights of the components in the error bound. -/
def wtL : List ℤ := [21, 29, 11, 11, 21, 10, 10, 1, 64, 46, 36, 4]
/-- Radii of the cells, unit `10^-11`. -/
def rhoL : List ℤ := [40, 200, 700, 3200, 500, 450, 1300, 80, 80, 80, 80, 80, 110]

def cen (j i : ℕ) : List ℤ := (cenL.getD j []).getD i []
def rad (j i : ℕ) : ℤ := wtL.getD i 0 * rhoL.getD j 0

/-- `z` is within the error bound of the centre polynomials of cell `j` at `t`. -/
def Near (j : ℕ) (t : ℝ) (z : Fin 12 → ℝ) : Prop :=
  ∀ i : Fin 12, |z i * 10 ^ 11 - pev (cen j i.val) t| ≤ ((rad j i.val : ℤ) : ℝ)

/-- Localisation radii for `Delta`, unit 1/10000. -/
def deL : List ℤ := [980, 950, 780, 750, 1250, 650, 520, 390, 455, 600, 440, 330, 370]
noncomputable def del (j : ℕ) : ℝ := (deL.getD j 0 : ℝ) / 10000

/-- Windows: (end points and middle in 1/1000; coefficients of y in 10^-10, of cz and ct in 10^-6; error in 10^-6). -/
structure Win where
  a : ℤ
  b : ℤ
  m : ℤ
  y : List ℤ
  cz : List ℤ
  ct : List ℤ
  ep : ℤ

def win1 : Win := ⟨0, 3300, 1650, [-122431464426, 10630888414, 3228288759, -5112061, -4824754, -604710], [974271, -43415, -19347], [1940693, -58249, -10724], 100⟩
def win2 : Win := ⟨3100, 4450, 3775, [-85357113547, 24173735104, 3029777749, -117124726, -89518223, -9489809], [747991, -237136, -92707], [1823239, 30495, 81342], 100⟩
def win3 : Win := ⟨4300, 4800, 4550, [-64878334351, 28570445866, 2517254613, -203115900, -216787616, 586082005], [507378, -378964, -65308], [1898774, 166150, 70306], 50⟩

/-- The window inequality for all unit configurations with magnetisation in the window. -/
def Win.Holds (w : Win) : Prop :=
  ∀ s : Fin 12 → V, (∀ v, ‖s v‖ = 1) → (w.a : ℝ) / 1000 ≤ mag s ez → mag s ez ≤ (w.b : ℝ) / 1000 →
    pev w.y (mag s ez - (w.m : ℝ) / 1000) / 10 ^ 10
      - 1 / 5 * (pev w.cz (mag s ez - (w.m : ℝ) / 1000) / 10 ^ 6) * Gm s 2 2
      - 1 / 10 * (pev w.ct (mag s ez - (w.m : ℝ) / 1000) / 10 ^ 6) * (Gm s 0 0 + Gm s 1 1)
      + 1 / 10 * ∑ i, ∑ j, Gm s i j ^ 2 ≤ energy 0 s + (w.ep : ℝ) / 10 ^ 6

end LowB

namespace LowB
open OMA.S_heisenberg_icosahedron_single_metamagnetic_transition

/-- BRANCH: in every field cell the branch equations have a solution near the centre polynomials. -/
def BranchStmt : Prop :=
  ∀ (j : ℕ) (t : ℝ), j < 13 → |t| ≤ 1 → ∃ z : Fin 12 → ℝ, Sys (hh j t) z ∧ Near j t z

/-- Symmetric part of the deviation, summed over the six axes. -/
noncomputable def dPs (h : ℝ) (z : Fin 12 → ℝ) (e : V) (s : Fin 12 → V) : V := (1 / 2 : ℝ) • ∑ v, dpv h z e s v

/-- IDENT: constraints, exact energy identity and magnetisation of a configuration in the symmetric gauge. -/
def IdentStmt : Prop :=
  ∀ (h : ℝ) (z : Fin 12 → ℝ) (e : V) (s : Fin 12 → V), Sys h z → ‖e‖ = 1 → (∀ v, ‖s v‖ = 1) →
    (∀ i j, Xm s i j = Xm s j i) →
    (∀ v, K1 h z (nv v) e (dpv h z e s v) (dmv h z e s v) = 0) ∧
    (∀ v, K2 h z (nv v) e (dpv h z e s v) (dmv h z e s v) = 0) ∧
    En h s e - E3 h z = 1 / 2 * (∑ v, Tax h z (nv v) e (dpv h z e s v) (dmv h z e s v) (ap (De h z e s) (nv v)))
      + inner ℝ (dPs h z e s) (dPs h z e s) ∧
    mag s e = 2 * pi3 h z + 2 * inner ℝ (dPs h z e s) e

/-- TRIAL: the branch energy is the energy of a unit configuration. -/
def TrialStmt : Prop :=
  ∀ (h : ℝ) (z : Fin 12 → ℝ), Sys h z → ∃ u : Fin 12 → V, (∀ v, ‖u v‖ = 1) ∧ energy h u = E3 h z

/-- DOM: domination on one axis. -/
def DomStmt : Prop :=
  ∀ j : ℕ, j < 13 → ∃ U : Fin 10 → ℝ, Glob U ∧
    ∀ (t : ℝ) (z : Fin 12 → ℝ) (n e dp dm x g : V), |t| ≤ 1 → Near j t z → ‖n‖ = 1 → ‖e‖ = 1 → 0 ≤ inner ℝ n e →
      inner ℝ e x = inner ℝ n g → ‖x‖ ≤ del j → K1 (hh j t) z n e dp dm = 0 → K2 (hh j t) z n e dp dm = 0 →
      1 / 1024 * inner ℝ dp dp ≤ Tax (hh j t) z n e dp dm x + Fsum U n e dp x g

/-- Square of the reference matrix `x0 1 + x1 ez ez^T`. -/
noncomputable def Tsq (a b : ℝ) (i j : Fin 3) : ℝ := if i = j then (if i = 2 then (a + b) ^ 2 else a ^ 2) else 0

/-- LOC: a configuration of energy at most the branch energy has its matrix `G` close to the reference. -/
def LocStmt : Prop :=
  win1.Holds → win2.Holds → win3.Holds →
    ∀ (j : ℕ) (t : ℝ) (z : Fin 12 → ℝ) (s : Fin 12 → V), j < 13 → |t| ≤ 1 → Near j t z → (∀ v, ‖s v‖ = 1) →
      0 ≤ mag s ez → mag s ez < 4.80 → energy (hh j t) s ≤ E3 (hh j t) z →
      ∃ R g : ℝ, 0 < g ∧ g ≤ x0 (hh j t) z ∧ g ≤ x0 (hh j t) z + x1 (hh j t) z ∧ del j < g ∧ 0 ≤ R ∧
        R ≤ del j * (2 * g - del j) ∧ ∑ i, ∑ k, (Gm s i k - Tsq (x0 (hh j t) z) (x1 (hh j t) z) i k) ^ 2 ≤ R ^ 2

/-- HIGH: from the field 2.945 on, configurations of low magnetisation are not ground states. -/
def HighStmt : Prop :=
  win1.Holds → win2.Holds → win3.Holds →
    ∀ (h : ℝ) (s : Fin 12 → V), 2.945 ≤ h → (∀ v, ‖s v‖ = 1) → 0 ≤ mag s ez → mag s ez < 4.80 →
      ∃ u : Fin 12 → V, (∀ v, ‖u v‖ = 1) ∧ energy h u < energy h s

/-- GAUGE: rotation to the symmetric gauge. -/
def GaugeStmt : Prop :=
  ∀ (a b R g d : ℝ) (s : Fin 12 → V), (∀ v, ‖s v‖ = 1) → 0 < g → g ≤ a → g ≤ a + b → 0 ≤ d → d < g → 0 ≤ R →
    R ≤ d * (2 * g - d) → ∑ i, ∑ k, (Gm s i k - Tsq a b i k) ^ 2 ≤ R ^ 2 →
    ∃ (s' : Fin 12 → V) (e : V), (∀ v, ‖s' v‖ = 1) ∧ ‖e‖ = 1 ∧ energy 0 s' = energy 0 s ∧ mag s' e = mag s ez ∧
      (∀ i j, Xm s' i j = Xm s' j i) ∧
      ∑ i, ∑ j, (Xm s' i j - ((if i = j then a else 0) + b * (e i * e j))) ^ 2 ≤ d ^ 2

/-- LOCALMIN: in the symmetric gauge and near the branch, energy at most the branch energy forces the magnetisation. -/
def LocalMinStmt : Prop :=
  ∀ (j : ℕ) (t : ℝ) (z : Fin 12 → ℝ) (e : V) (s : Fin 12 → V), j < 13 → |t| ≤ 1 → Sys (hh j t) z → Near j t z →
    ‖e‖ = 1 → (∀ v, ‖s v‖ = 1) → (∀ i k, Xm s i k = Xm s k i) →
    ∑ i, ∑ k, De (hh j t) z e s i k ^ 2 ≤ del j ^ 2 → En (hh j t) s e ≤ E3 (hh j t) z →
    mag s e = 2 * pi3 (hh j t) z

end LowB

namespace LowB.Branch

/-- Terms `(c, p, a, b)` of `135 F_i`: `c h^(2p) Z_a Z_b` with `Z = (z, 1, sqrt 5)`. -/
def T : List (List (ℤ × ℕ × ℕ × ℕ)) :=
 [[(135, 0, 0, 8), (-135, 0, 0, 13), (-54, 1, 2, 13), (-3, 2, 1, 11), (-3, 2, 2, 10), (-3, 2, 3, 9), (-2, 3, 3, 11)],
  [(135, 0, 0, 9), (-135, 0, 1, 12), (135, 0, 1, 8), (-3, 2, 2, 11), (-3, 2, 3, 10)],
  [(135, 0, 0, 10), (135, 0, 1, 9), (135, 0, 2, 8), (135, 0, 2, 13), (90, 1, 1, 11), (90, 1, 2, 10), (90, 1, 3, 9), (57, 2, 3, 11)],
  [(135, 0, 0, 11), (135, 0, 1, 10), (135, 0, 2, 9), (-135, 0, 3, 12), (135, 0, 3, 8), (90, 1, 2, 11), (90, 1, 3, 10)],
  [(-135, 0, 12, 12), (270, 0, 1, 12), (675, 0, 4, 12), (135, 0, 4, 8), (162, 1, 3, 12), (270, 1, 6, 12), (-3, 2, 5, 11), (-3, 2, 6, 10), (-3, 2, 7, 9), (-2, 3, 7, 11)],
  [(-108, 0, 2, 13), (135, 0, 4, 9), (135, 0, 5, 8), (-135, 0, 5, 13), (-162, 1, 7, 13), (-3, 2, 6, 11), (-3, 2, 7, 10)],
  [(135, 0, 4, 10), (135, 0, 5, 9), (-135, 0, 6, 12), (135, 0, 6, 8), (90, 1, 5, 11), (90, 1, 6, 10), (90, 1, 7, 9), (57, 2, 7, 11)],
  [(135, 0, 4, 11), (135, 0, 5, 10), (135, 0, 6, 9), (135, 0, 7, 8), (135, 0, 7, 13), (90, 1, 6, 11), (90, 1, 7, 10)],
  [(135, 0, 12, 12), (-135, 0, 0, 0), (-135, 1, 4, 4), (6, 2, 0, 7), (6, 2, 1, 3), (6, 2, 1, 6), (3, 2, 2, 2), (6, 2, 2, 5), (6, 2, 3, 4), (4, 3, 2, 7), (2, 3, 3, 3), (4, 3, 3, 6), (6, 3, 5, 7), (3, 3, 6, 6), (2, 4, 7, 7)],
  [(-270, 0, 0, 1), (-270, 0, 0, 4), (-270, 1, 4, 5), (6, 2, 1, 7), (6, 2, 2, 3), (6, 2, 2, 6), (6, 2, 3, 5), (4, 3, 3, 7), (6, 3, 6, 7)],
  [(-270, 0, 0, 2), (-270, 0, 0, 5), (-135, 0, 1, 1), (-270, 0, 1, 4), (-180, 1, 0, 7), (-180, 1, 1, 3), (-180, 1, 1, 6), (-90, 1, 2, 2), (-180, 1, 2, 5), (-180, 1, 3, 4), (-270, 1, 4, 6), (-135, 1, 5, 5), (-114, 2, 2, 7), (-57, 2, 3, 3), (-114, 2, 3, 6), (-180, 2, 5, 7), (-90, 2, 6, 6), (-57, 3, 7, 7)],
  [(-270, 0, 0, 3), (-270, 0, 0, 6), (-270, 0, 1, 2), (-270, 0, 1, 5), (-270, 0, 2, 4), (-180, 1, 1, 7), (-180, 1, 2, 3), (-180, 1, 2, 6), (-180, 1, 3, 5), (-270, 1, 4, 7), (-270, 1, 5, 6), (-114, 2, 3, 7), (-180, 2, 6, 7)]]

/-- Rounded inverse Jacobians of the cells: 144 entries plus `2^13`, row by row, as digits to the base `2^14`. -/
def YL : List ℕ :=
 [0x89e60f27f39ffc7ffa4037dddff89006000801e0037ffe0007fa9ff8802dffe8475ff17ffe0727f7dffc8005fff813200b8001fff80060158002000816600d8002000800200080020007ffa000800200080020407e4dfa37fb1ffc8e69ea082d9ff67d420287f71ffe800602780660057fe214d7cd600f8005fc08075fff7ffdf337f7dfff8015ffd8399ffa7ffe0007f51ffa800600080960008001ffe800602580020008001ff97d15fb97f99ffb801ded18381ff17ffe03a7f7a000800a00080ae0057fe20027cbe013800600080a20037ffe0017e7e00080020017ff9fe58002000800200580020008001f9e8002000800200080020008002000,
  0x89de0f87f41ffd7fb241b7da1ff9901dffc802a0037fe5ffe7fa5ff88189ff18489ff07fd60747f79ffc801dff8813a00b8009ff7802a0158002002816200d800600080120017fea0027fb6002800600080120417e2df9f7fa9ffc8f35e8b8309ff47d1602c7f65ffe802202a806e0057ee615f7cb60108029fbd807dfff7fe1f317f75ffe80bdfe583c5ff97fde0047f49ffb8031ffd808e0008011ff180360247ffe0037ff9ff97cf1fb77f95ffb8115ebe83a1ff07fda03d7f72000803e00280b60057ee20157caa0138039ffe80a60027fe200a7e820007fee00c7fb9fe68005ffe800e0057ffe0007ff1f9e80020017ffdffc80020008002001,
  0x89de1057f55fff7ea64537d1dffd9069ff380460037fa9ffa7f99ff78471fd184b9fee7f820787f6dffd804dfe8813e00b8059fdf80820167ff6006815a00d802a00180320037f3600d7f2a0058025fff802e0427dddf987f91ffa9135e598375ff17cae0367f4dffe806e02f807a0067ca61877c6e0128081fb6808dffe7f99f2c7f61ffd8271fac8425ff67f8e00d7f39ffc8079ff68081fff8091fcf809a0227fea0097fe9ff97ca1fb37f81ffa8349e9683e5fee7f820447f6200180b200580be0067cb603d7c7e01580a5ffa80b20027fb601d7e960017f5a02c7f25fe9801dff8802a0057fde0027fd9f9c7fe600c7fd9ff68005ffe800a002,
  0x8a221177f7a0027bde4bc7c36005911dfe080760027f3dff27f85ff68915f9b8511feb7ee20807f59ffe807dfcc813e00a81c1fa1813e0147fb6012814200d80a600380660067cda0347e4200b809dffa805e0447d31f8b7f69ff8952ddff8431feb7bd20487f1e0008102038809a00878a61d07bea016812dfa880adffc7f01f227f3dffb85fdf4584d9ff07ede01e7f15ffd80b1fe88061ffd8261f89815601e7f9a0167fc5ffa7c05fae7f65ff88715e508455fe97ede0527f4a003817600a80d2007792607f7c2e0188165ff180ca0017fba03c7ebe0047d2a0787e21fef8085feb805a0057f9200b7fc5f9b7efe0377f5dfef802dff6801e004,
  0x8aca1287fae008775a53d7b3200f9235fc780b60007ea5fe97f6dff48e51f588581fe87e1608c7f3dfff805dfa9812a0088515f35825600f7f16026811200d817e00780a200978c60767d3e0138171ff180960447c31f7d7f31ff49aa5d8c851dfe37a960617ee200281ce04380be00a739a22f7b3e01b8229f9480d9ffa7e1df117f0dff88b49ebc85d1fe97dd20377ee20018099fd68039ffb85f1f20824e0177eee02a7f95ffb7b35fa97f45ff68b8de0084d1fe57dfe0637f26006825201080ea008750a0c97bca01a824dfe680e1fff802605e7ef200778da0f17cd9ff78159fd4809a0037f6601b7fc9f9b7c2a0967e6dfec80b1fe4804a004,
  0x8b961337fe200c72aa5ad7a5e0199369faf80f1ffd7e09fe07f55ff29309f1785f1fe57d4209a7f1e0017fe1f89810200489c9eb483860087e2204080d600f827200b80d200c74560bb7c620198269fe680ca0437b21f717f01ff1a02dd2285f1fdc793e07a7ea600582aa04e80de00c6eb228b7a9a0218339f7f8101ff77d19efe7eddff49149e2d86d9fe17c860547eaa004802dfc48009ff88a79eac834a0107dfe0427f5dffe7a71fa57f2dff48f79dbd8531fe17d220737f0a008831601580fe009715a1097b6e01d832dfd980fdffe80e207d7f2e00b737a1777b9e0008279fba80de0007f8e0307fe5f9d77ae1147d49fee8199fca8086003,
  0x8c9e13680160116d5661679a202394e9f93812dffa7d3dfd57f35ff098b5ec98685fe17c220ad7ef60047ed9f6180c5ffe915ddfa851dffd7c76067807e01283a200e81060106eae10d7b7601f83b9fd6810204279c9f657ec9feda719ca986e5fd4777a09b7e6200983c6059810a00f68962fa79d202784adf63813dff37b99ee27e9dff09a1dd688851fd67a860807e5200a7f51fab7fcdff4916de09849e0077c720657f120027995fa57f11ff39399d7e8585fdd7c1e0857eee00b83f2018811200a6d2214b7b0601f843dfca811dffc821e09f7f7600f6b9622c7a1600c843df928135ffb804204f801dfa16fe61d87b9dff48349fa080e5fff,
  0x8d7a12d8036015696a64d794e0299639f7f8155ff67c65fcb7f19fef9e51e7c8721fdd7ae60c37eca0077d6df3c807dff89a85d2f86d1ff07a4a097801a01784c600f8132012692e1517aae0248515fc6813a03f7875f5c7e95febadd1c4187bdfcd75a20bb7e1a00d84e606281320116296361791a02c863df468175fef79d1ec17e51feba4b9c898a09fcb77f60b67de60117e1df917f89ff099c9d558611ffd7a720917eb600778e1fab7f01ff29695d5c85a1fdb7b3e0927eda00e84b601a811e00a695617d7aae0218541fbc8139ff983a20bf7fc2014629e2e8788a0188665f658195ff5817a0728069fa665e62bd79bdfff85a1f6b8155ff9,
  0x8dd61218042016681264d795a02c96d5f788165ff57bd1fc47f05feda1f9e4c8785fdb7a060d27eae0097c55f258049ff4a11dca887edfe878a20b97fd201a857200e814601365da1737a4202685f1fbc815603e77a5f597e7dfe9b1f1c0b8835fc9746e0cf7df201085a2066814a0125ee239c78ae02f8749f338199fed7879eaa7e1dfe7acb1beb8b4dfc275f20e07d960177d2df7f7f59fed9ff1cd78715ff678e20b17e7600c7889fb27efdff297b1d5a858dfdb7ad60977ed600f851e019812600a67261937a8202185e1fb38149ff884b60d27ff20185c5e363778a02087fdf4481d5ff08286089809dfaa5e5e35e786e006877df4381a9ff4,
  0x8dfa111804201667e6635799202c9725f768165ff47b55fc07ef5feda519e2687ddfd979460df7e9600b7b55f13801dff0a6fdc3688ddfe1771a0d87f9201e85fa00c8156013633e18779f202786a1fb3816a03c7701f597e69fe8b539be78891fc773720e07dd20128636068815a0135bf23c7785e0318829f2481b5fea7739e957dedfe4b431b5c8c79fbb73fe1077d4a01c7c4df717f31feaa591c6a87fdff0776a0ce7e3a00f785dfba7f01ff397fdd668561fdc7a9e0987ed6010856e017812a00a657e1a07a62021865dfac8155ff785a60e1801a01a56e63c876b60268971f288211fec838609d80d1fae57723ea774600d8941f1e81f1ff0,
  0x8df2100803a01668a260979f202b9735f7a815dff47ae5fbc7ee9feca7f5e05882dfd8788a0ec7e7e00d7a61f047ff5fedac8dbd089b9fda759a0f57f560218666009815e013610619379b60278739fad817e03b7679f597e59fe8b805bce88d5fc672920ee7db601486b6068816601459823e6782203288edf1781c9fe875fde817dbdfe1bbbdad28d9dfb471fe12f7cfa0227b71f637f0dfe8ab11c0488d5feb75f20ec7dfe013784dfc47f09ff497a5d7f8521fde7a920967ede01085aa015812e00a64221a57a4e02186c1fa7815dff6868e0ee803e01c51c642275f602b8ad5f0d8245fe8848a0ae80fdfb150b646d76320148b09efa823dfeb,
  0x8dc60ee802e0156a0e5d17a6202a9711f818149ff47a81fb97eddfecaa75dea8871fd777e60f77e6600f7989ef87fd1febb171b7c8a75fd5743e10f7f2202586b600581660135f42198798602787b1fa7818a03a760df5b7e4dfe7ba49bbf890dfc571de0f97da2016871a067817201457a23fa77fa0338989f0e81ddfe774d5e6f7d91fdec2c9a578eb1fae70161547cb20277aa5f597ee9fe6b009bac8995fe674961067dca0177859fcf7f11ff596cdda084d1fe07aaa0927eee01085d6012812e00a631a1a67a420208711fa38161ff587520f7805e01e4d4e46b75520308c11ef58271fe585760bd8129fb34aa64dd754201a8caded9827dfe6,
  0x8d6a0d6801a0136c9e57e7b0a02796a5f8e812dff57a0dfb67ed1febad4ddcf88c1fd677261047e4e0117891eec7fadfe8b715b218b41fcf72aa12c7ee6028870a000816a0135d6e196795e026882dfa28196039759df5f7e45fe7bca9bb78941fc5711a1057d8e018877a063817601455d640877de0338a2df0481edfe57371e597d5dfdbcb7d9c48ffdfa66db61837c5a02d79b5f4d7ec5fe4b5f5b498a71fe172f21267d8a01b7881fdd7f21ff79521dd2845dfe37af20897f0200f85fe00e812a00962161a07a3a01f8761f9f8165ff48836101807e02048364ba74a20348d85eda82a5fe186960cd8155fb6437a55a742e0208ea9eb282c9fe1]

/-- Value of a coefficient list at `2^256`. -/
def ev (l : List ℤ) : ℤ := l.foldr (fun c s => c + 2 ^ 256 * s) 0

/-- Sum of the absolute coefficients. -/
def nrm (l : List ℤ) : ℕ := l.foldr (fun c s => c.natAbs + s) 0

/-- A packed polynomial `l` with integer coefficients: `v = ev l`, `nrm l ≤ b`, and an error radius `r`. -/
structure M where
  v : ℤ
  b : ℕ
  r : ℕ

def M.add (m n : M) : M := ⟨Int.add m.v n.v, Nat.add m.b n.b, Nat.add m.r n.r⟩
def M.sc (c : ℤ) (m : M) : M := ⟨Int.mul c m.v, Nat.mul c.natAbs m.b, Nat.mul c.natAbs m.r⟩
def M.mul (m n : M) : M := ⟨Int.mul m.v n.v, Nat.mul m.b n.b, Nat.add (Nat.mul m.r (Nat.add n.b n.r)) (Nat.mul m.b n.r)⟩
def pk (l : List ℤ) (r : ℕ) : M := ⟨ev l, nrm l, r⟩

/-- Offsets that make the digits nonnegative. -/
def off : ℕ → ℕ
  | 0 => 0
  | n + 1 => 2 ^ 255 + 2 ^ 256 * off n

/-- Sum of the absolute digits. -/
def dg : ℕ → ℕ → ℕ
  | 0, u => u
  | n + 1, u => Nat.add (Nat.add (Nat.sub (Nat.mod u (2 ^ 256)) (2 ^ 255)) (Nat.sub (2 ^ 255) (Nat.mod u (2 ^ 256)))) (dg n (Nat.div u (2 ^ 256)))

/-- Bound of the values on `[-1, 1]`. -/
def M.bd (m : M) : ℕ :=
  Nat.add m.r (match Int.add m.v (off 21) with
    | .ofNat u => if m.b < 2 ^ 255 then dg 21 u else m.b
    | .negSucc _ => m.b)

def sm (f : ℕ → M) : ℕ → M
  | 0 => pk [] 0
  | n + 1 => (sm f n).add (f n)

def ns (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => ns f n + f n

/-- Quadratic form with the terms `L`. -/
def Qf (P x : ℕ → M) (L : List (ℤ × ℕ × ℕ × ℕ)) : M :=
  L.foldr (fun w s => (((x w.2.2.2).mul ((P w.2.1).mul (x w.2.2.1))).sc w.1).add s) (pk [] 0)

/-- Its derivative in the direction `k`. -/
def Df (P x : ℕ → M) (k : ℕ) (L : List (ℤ × ℕ × ℕ × ℕ)) : M :=
  L.foldr (fun w s => (if w.2.2.2 = k then ((P w.2.1).mul (x w.2.2.1)).sc w.1 else pk [] 0).add
    ((if w.2.2.1 = k then ((P w.2.1).mul (x w.2.2.2)).sc w.1 else pk [] 0).add s)) (pk [] 0)

/-! ### Data of a cell -/

def hn (j : ℕ) : M := pk [(cellL.getD j (0, 0)).1 + (cellL.getD j (0, 0)).2, (cellL.getD j (0, 0)).2 - (cellL.getD j (0, 0)).1] 0
def pw (j : ℕ) : ℕ → M
  | 0 => pk [1] 0
  | p + 1 => (hn j).mul ((hn j).mul (pw j p))
def Pm (j p : ℕ) : M := (pw j p).sc (400000000 ^ (4 - p))
def Zm (j f a : ℕ) : M := if a < 12 then pk (cen j a) (f * (rad j a).natAbs) else if a = 12 then pk [10 ^ 11] 0 else pk [223606797750] 1
def Y (j i m : ℕ) : ℤ := ((YL.getD j 0 / 2 ^ (14 * (12 * i + m)) % 2 ^ 14 : ℕ) : ℤ) - 2 ^ 13
def N0 : ℕ := 135 * 10 ^ 11 * 400000000 ^ 4 * 4096
def Dm (j m k : ℕ) : M := Df (Pm j) (Zm j 1) k (T.getD m [])
def Qm (j m : ℕ) : M := Qf (Pm j) (Zm j 0) (T.getD m [])
def Am (j i k : ℕ) : M := (pk [if i = k then (N0 : ℤ) else 0] 0).add ((sm (fun m => (Dm j m k).sc (Y j i m)) 12).sc (-(wtL.getD k 0)))

def chk (j : ℕ) : Bool := (List.range 12).all fun i =>
  Nat.ble (5 * ns (fun k => (Am j i k).bd) 12) (3 * N0) &&
  Nat.ble (5 * ns (fun m => (Y j i m).natAbs * (Qm j m).bd) 12) (2 * (rhoL.getD j 0).natAbs * N0)

theorem pev_nil (t : ℝ) : pev [] t = 0 := rfl
theorem pev_cons (a : ℤ) (l : List ℤ) (t : ℝ) : pev (a :: l) t = a + t * pev l t := rfl
theorem ev_cons (a : ℤ) (l : List ℤ) : ev (a :: l) = a + 2 ^ 256 * ev l := rfl
theorem nrm_cons (a : ℤ) (l : List ℤ) : nrm (a :: l) = a.natAbs + nrm l := rfl

theorem ev_cast (l : List ℤ) : ((ev l : ℤ) : ℝ) = pev l (2 ^ 256) := by
  induction l with
  | nil => simp [ev, pev_nil]
  | cons a l ih => rw [ev_cons, pev_cons, ← ih]; push_cast; ring

theorem ex_add : ∀ l m : List ℤ, ∃ k, (∀ t, pev k t = pev l t + pev m t) ∧ nrm k ≤ nrm l + nrm m
  | [], m => ⟨m, by simp [pev_nil], by simp [nrm]⟩
  | l, [] => ⟨l, by simp [pev_nil], by simp [nrm]⟩
  | a :: l, b :: m => by
    obtain ⟨k, h, h'⟩ := ex_add l m
    refine ⟨(a + b) :: k, fun t => ?_, ?_⟩
    · simp only [pev_cons, h]; push_cast; ring
    · simp only [nrm_cons]; omega

theorem ex_sc (c : ℤ) : ∀ l : List ℤ, ∃ k, (∀ t, pev k t = c * pev l t) ∧ nrm k ≤ c.natAbs * nrm l
  | [] => ⟨[], by simp [pev_nil], by simp [nrm]⟩
  | a :: l => by
    obtain ⟨k, h, h'⟩ := ex_sc c l
    refine ⟨(c * a) :: k, fun t => ?_, ?_⟩
    · simp only [pev_cons, h]; push_cast; ring
    · simp only [nrm_cons, Int.natAbs_mul, mul_add]; omega

theorem ex_mul : ∀ l m : List ℤ, ∃ k, (∀ t, pev k t = pev l t * pev m t) ∧ nrm k ≤ nrm l * nrm m
  | [], m => ⟨[], by simp [pev_nil], by simp [nrm]⟩
  | a :: l, m => by
    obtain ⟨k, h, h'⟩ := ex_mul l m
    obtain ⟨p, g, g'⟩ := ex_sc a m
    obtain ⟨q, f, f'⟩ := ex_add p (0 :: k)
    refine ⟨q, fun t => ?_, ?_⟩
    · simp only [f, g, pev_cons, h]; push_cast; ring
    · simp only [nrm_cons, add_mul, Int.natAbs_zero, zero_add] at f' ⊢; omega

theorem pev_le {t : ℝ} (ht : |t| ≤ 1) (l : List ℤ) : |pev l t| ≤ nrm l := by
  induction l with
  | nil => simp [pev_nil, nrm]
  | cons a l ih =>
    rw [pev_cons, nrm_cons]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]; push_cast; rw [Nat.cast_natAbs, Int.cast_abs]
    have := mul_le_mul ht ih (abs_nonneg _) zero_le_one
    linarith

theorem nrm_le (l : List ℤ) : nrm l < 2 ^ 255 → nrm l ≤ (ev l).natAbs := by
  induction l with
  | nil => simp [nrm]
  | cons a l ih => rw [nrm_cons, ev_cons]; omega

theorem dg_le : ∀ (n : ℕ) (l : List ℤ) (u : ℕ), (u : ℤ) = ev l + off n → nrm l < 2 ^ 255 → nrm l ≤ dg n u
  | 0, l, u, h, h' => by have := nrm_le l h'; simp only [off, dg] at h ⊢; omega
  | n + 1, [], u, h, h' => by simp [nrm]
  | n + 1, a :: l, u, h, h' => by
    have := dg_le n l (u / 2 ^ 256)
    rw [ev_cons, off] at h
    rw [nrm_cons] at h' ⊢
    push_cast at h
    have h1 := this (by omega) (by omega)
    show _ ≤ (u % 2 ^ 256 - 2 ^ 255) + (2 ^ 255 - u % 2 ^ 256) + dg n (u / 2 ^ 256)
    omega

/-- `x` is enclosed by the packed polynomial `m` at `t`. -/
def Mem (t : ℝ) (m : M) (x : ℝ) : Prop := ∃ l, m.v = ev l ∧ nrm l ≤ m.b ∧ |x - pev l t| ≤ m.r

theorem mem_pk {t x : ℝ} (l : List ℤ) (r : ℕ) (h : |x - pev l t| ≤ r) : Mem t (pk l r) x := ⟨l, rfl, le_rfl, h⟩

theorem mem_zero (t : ℝ) : Mem t (pk [] 0) 0 := mem_pk _ _ (by simp [pev_nil])

theorem ev_eq {k : List ℤ} {v : ℤ} (h : pev k (2 ^ 256) = v) : v = ev k := by
  have := ev_cast k; rw [h] at this; exact_mod_cast this.symm

theorem mem_add {t x y : ℝ} {m n : M} : Mem t m x → Mem t n y → Mem t (m.add n) (x + y) := by
  rintro ⟨l, h1, h2, h3⟩ ⟨k, g1, g2, g3⟩
  obtain ⟨q, f, f'⟩ := ex_add l k
  refine ⟨q, ev_eq ?_, f'.trans (Nat.add_le_add h2 g2), ?_⟩
  · show _ = ((m.v + n.v : ℤ) : ℝ)
    rw [f, h1, g1]; push_cast; rw [ev_cast, ev_cast]
  · show _ ≤ ((m.r + n.r : ℕ) : ℝ)
    rw [f]; push_cast
    calc _ = |(x - pev l t) + (y - pev k t)| := by ring_nf
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add h3 g3)

theorem mem_sc {t x : ℝ} {m : M} (c : ℤ) : Mem t m x → Mem t (m.sc c) (c * x) := by
  rintro ⟨l, h1, h2, h3⟩
  obtain ⟨q, f, f'⟩ := ex_sc c l
  refine ⟨q, ev_eq ?_, f'.trans (Nat.mul_le_mul_left _ h2), ?_⟩
  · show _ = ((c * m.v : ℤ) : ℝ)
    rw [f, h1]; push_cast; rw [ev_cast]
  · show _ ≤ ((c.natAbs * m.r : ℕ) : ℝ)
    rw [f, ← mul_sub, abs_mul]; push_cast; rw [Nat.cast_natAbs, Int.cast_abs]
    exact mul_le_mul_of_nonneg_left h3 (abs_nonneg _)

theorem mem_mul {t x y : ℝ} {m n : M} (ht : |t| ≤ 1) : Mem t m x → Mem t n y → Mem t (m.mul n) (x * y) := by
  rintro ⟨l, h1, h2, h3⟩ ⟨k, g1, g2, g3⟩
  obtain ⟨q, f, f'⟩ := ex_mul l k
  refine ⟨q, ev_eq ?_, f'.trans (Nat.mul_le_mul h2 g2), ?_⟩
  · show _ = ((m.v * n.v : ℤ) : ℝ)
    rw [f, h1, g1]; push_cast; rw [ev_cast, ev_cast]
  · show _ ≤ ((m.r * (n.b + n.r) + m.b * n.r : ℕ) : ℝ)
    have a1 : |pev l t| ≤ m.b := (pev_le ht l).trans (by exact_mod_cast h2)
    have a2 : |pev k t| ≤ n.b := (pev_le ht k).trans (by exact_mod_cast g2)
    have a3 : |y| ≤ n.b + n.r := by
      calc |y| = |pev k t + (y - pev k t)| := by ring_nf
        _ ≤ _ := (abs_add_le _ _).trans (add_le_add a2 g3)
    rw [f]; push_cast
    calc _ = |(x - pev l t) * y + pev l t * (y - pev k t)| := by ring_nf
      _ ≤ _ := (abs_add_le _ _).trans (by
        rw [abs_mul, abs_mul]
        exact add_le_add (mul_le_mul h3 a3 (abs_nonneg _) (Nat.cast_nonneg _)) (mul_le_mul a1 g3 (abs_nonneg _) (Nat.cast_nonneg _)))

theorem mem_bd {t x : ℝ} {m : M} (ht : |t| ≤ 1) : Mem t m x → |x| ≤ m.bd := by
  rintro ⟨l, h1, h2, h3⟩
  have key : nrm l + m.r ≤ m.bd := by
    show _ ≤ m.r + (match m.v + off 21 with
      | .ofNat u => if m.b < 2 ^ 255 then dg 21 u else m.b
      | .negSucc _ => m.b)
    split
    · next u hu =>
      split_ifs with hb
      · have := dg_le 21 l u (by rw [← h1]; exact hu.symm) (h2.trans_lt hb); omega
      · omega
    · omega
  calc |x| = |(x - pev l t) + pev l t| := by ring_nf
    _ ≤ m.r + nrm l := (abs_add_le _ _).trans (add_le_add h3 (pev_le ht l))
    _ ≤ m.bd := by rw [add_comm]; exact_mod_cast key

theorem mem_sm {t : ℝ} {f : ℕ → M} {g : ℕ → ℝ} (h : ∀ m, Mem t (f m) (g m)) (n : ℕ) :
    Mem t (sm f n) (∑ m ∈ Finset.range n, g m) := by
  induction n with
  | zero => exact mem_zero t
  | succ n ih => rw [Finset.sum_range_succ]; exact mem_add ih (h n)

theorem ns_eq (f : ℕ → ℕ) (n : ℕ) : ns f n = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Finset.sum_range_succ, ← ih]; rfl

/-! ### Quadratic forms -/

noncomputable def Qr (P x : ℕ → ℝ) (L : List (ℤ × ℕ × ℕ × ℕ)) : ℝ :=
  L.foldr (fun w s => w.1 * (x w.2.2.2 * (P w.2.1 * x w.2.2.1)) + s) 0

noncomputable def Dr (P x : ℕ → ℝ) (k : ℕ) (L : List (ℤ × ℕ × ℕ × ℕ)) : ℝ :=
  L.foldr (fun w s => (if w.2.2.2 = k then w.1 * (P w.2.1 * x w.2.2.1) else 0)
    + ((if w.2.2.1 = k then w.1 * (P w.2.1 * x w.2.2.2) else 0) + s)) 0

theorem mem_Q {t : ℝ} (ht : |t| ≤ 1) {P x : ℕ → M} {P' x' : ℕ → ℝ} (hP : ∀ p, Mem t (P p) (P' p)) (hx : ∀ a, Mem t (x a) (x' a))
    (L : List (ℤ × ℕ × ℕ × ℕ)) : Mem t (Qf P x L) (Qr P' x' L) := by
  induction L with
  | nil => exact mem_zero t
  | cons w L ih => exact mem_add (mem_sc _ (mem_mul ht (hx _) (mem_mul ht (hP _) (hx _)))) ih

theorem mem_D {t : ℝ} (ht : |t| ≤ 1) {P x : ℕ → M} {P' x' : ℕ → ℝ} (hP : ∀ p, Mem t (P p) (P' p)) (hx : ∀ a, Mem t (x a) (x' a))
    (k : ℕ) (L : List (ℤ × ℕ × ℕ × ℕ)) : Mem t (Df P x k L) (Dr P' x' k L) := by
  induction L with
  | nil => exact mem_zero t
  | cons w L ih =>
    refine mem_add ?_ (mem_add ?_ ih) <;> split_ifs <;>
      first | exact mem_zero t | exact mem_sc _ (mem_mul ht (hP _) (hx _))

/-- A quadratic form is exactly linear between two points, with the derivative at the middle. -/
theorem q_sub (P x y m : ℕ → ℝ) (d : Fin 12 → ℝ) (h1 : ∀ a, x a + y a = 2 * m a)
    (h2 : ∀ a, x a - y a = ∑ k : Fin 12, if a = k then d k else 0) (L : List (ℤ × ℕ × ℕ × ℕ)) :
    Qr P x L - Qr P y L = ∑ k : Fin 12, Dr P m k L * d k := by
  have e : ∀ (b : ℕ) (c : ℝ), ∑ k : Fin 12, (if b = k then c else 0) * d k = c * (x b - y b) := fun b c => by
    rw [h2, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by split_ifs <;> ring
  induction L with
  | nil => simp [Qr, Dr]
  | cons w L ih =>
    simp only [Qr, Dr, List.foldr_cons] at ih ⊢
    simp only [add_mul, Finset.sum_add_distrib, e, ← ih]
    linear_combination w.1 * P w.2.1 * ((x w.2.2.2 - y w.2.2.2) * h1 w.2.2.1 + (x w.2.2.1 - y w.2.2.1) * h1 w.2.2.2) / 2

/-- Scaled powers of the field. -/
noncomputable def Pr (h : ℝ) (p : ℕ) : ℝ := 400000000 ^ (4 - p) * (h * 20000) ^ (2 * p)

/-- Scaled unknowns, with the constants `1` and `sqrt 5` as components 12 and 13; `u` are the coordinates in the box of cell `j`. -/
noncomputable def Zr (j : ℕ) (t : ℝ) (u : Fin 12 → ℝ) (a : ℕ) : ℝ :=
  if h : a < 12 then pev (cen j a) t + rad j a * u ⟨a, h⟩ else if a = 12 then 10 ^ 11 else Real.sqrt 5 * 10 ^ 11

theorem mem_P {j : ℕ} {t : ℝ} (ht : |t| ≤ 1) (p : ℕ) : Mem t (Pm j p) (Pr (hh j t) p) := by
  have h1 : Mem t (hn j) (hh j t * 20000) := mem_pk _ _ (by
    simp only [pev_cons, pev_nil, hh]; push_cast; ring_nf; simp)
  have h2 : ∀ p, Mem t (pw j p) ((hh j t * 20000) ^ (2 * p)) := fun p => by
    induction p with
    | zero => exact mem_pk _ _ (by simp [pev_cons, pev_nil])
    | succ p ih =>
      have := mem_mul ht h1 (mem_mul ht h1 ih)
      rwa [show hh j t * 20000 * (hh j t * 20000 * (hh j t * 20000) ^ (2 * p)) = (hh j t * 20000) ^ (2 * (p + 1)) by ring] at this
  have := mem_sc (400000000 ^ (4 - p)) (h2 p)
  push_cast at this
  exact this

theorem mem_Z (j f : ℕ) {t : ℝ} {u : Fin 12 → ℝ} (hu : ∀ i, |u i| ≤ f) (a : ℕ) : Mem t (Zm j f a) (Zr j t u a) := by
  unfold Zm Zr
  split_ifs with h h'
  · refine mem_pk _ _ ?_
    rw [add_sub_cancel_left, abs_mul]; push_cast; rw [Nat.cast_natAbs, Int.cast_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right (hu _) (abs_nonneg _)
  · exact mem_pk _ _ (by norm_num [pev_cons, pev_nil])
  · refine mem_pk _ _ ?_
    have h1 : (2.23606797749 : ℝ) ≤ Real.sqrt 5 := Real.le_sqrt_of_sq_le (by norm_num)
    have h2 : Real.sqrt 5 ≤ 2.23606797751 := (Real.sqrt_le_left (by norm_num)).2 (by norm_num)
    simp only [pev_cons, pev_nil]; push_cast
    rw [abs_le]; constructor <;> linarith

set_option maxHeartbeats 2000000 in
theorem link0 (h : ℝ) (x : ℕ → ℝ) (z : Fin 12 → ℝ) (hz : ∀ i : Fin 12, x i = 10 ^ 11 * z i) (h1 : x 12 = 10 ^ 11) (h2 : x 13 = Real.sqrt 5 * 10 ^ 11) (i : Fin 12) :
    Qr (Pr h) x (T.getD i []) = 135 * 20000 ^ 8 * 10 ^ 22 * sysF h z i := by
  have e0 : x 0 = _ := hz 0
  have e1 : x 1 = _ := hz 1
  have e2 : x 2 = _ := hz 2
  have e3 : x 3 = _ := hz 3
  have e4 : x 4 = _ := hz 4
  have e5 : x 5 = _ := hz 5
  have e6 : x 6 = _ := hz 6
  have e7 : x 7 = _ := hz 7
  have e8 : x 8 = _ := hz 8
  have e9 : x 9 = _ := hz 9
  have e10 : x 10 = _ := hz 10
  have e11 : x 11 = _ := hz 11
  fin_cases i <;>
  · simp only [Qr, Pr, T, sysF, q0, q1, q2, q3, q4, q5, q6, r0, r1, r2, r3, r4, r5, r6, u0, u1, u2, u3, u4, u5, u6, u7, h1, h2, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, List.getD_cons_zero, List.getD_cons_succ, List.foldr_cons, List.foldr_nil]
    simp
    ring

theorem chk_all : ∀ j < 13, chk j = true := by
  intro j hj
  interval_cases j <;> decide +kernel

theorem branch : BranchStmt := by
  intro j t hj ht
  have hc := chk_all j hj
  simp only [chk, List.all_eq_true, List.mem_range, Bool.and_eq_true, Nat.ble_eq, ns_eq, Finset.sum_range] at hc
  have hN : (0 : ℝ) < N0 := by norm_num [N0]
  obtain ⟨rho, hr⟩ : ∃ x : ℤ, x = rhoL.getD j 0 := ⟨_, rfl⟩
  have hr0 : 0 < rho := hr ▸ (by decide : ∀ j < 13, 0 < rhoL.getD j 0) j hj
  have hrad : ∀ k, rad j k = wtL.getD k 0 * rho := fun k => by rw [hr]; rfl
  rw [← hr] at hc
  have hr1 : (0 : ℝ) < rho := by exact_mod_cast hr0
  have hP : ∀ p, Mem t (Pm j p) (Pr (hh j t) p) := mem_P ht
  -- derivative at a point of the box, bound of the contraction matrix
  let D : (Fin 12 → ℝ) → Fin 12 → Fin 12 → ℝ := fun u m k => Dr (Pr (hh j t)) (Zr j t u) k (T.getD m [])
  let F : (Fin 12 → ℝ) → Fin 12 → ℝ := fun u m => Qr (Pr (hh j t)) (Zr j t u) (T.getD m [])
  let S : (Fin 12 → ℝ) → (Fin 12 → ℝ) → Fin 12 → ℝ := fun u v i =>
    ∑ m : Fin 12, (Y j i m : ℝ) * ∑ k : Fin 12, D u m k * ((wtL.getD k 0 : ℤ) * v k)
  have hA : ∀ u : Fin 12 → ℝ, (∀ i, |u i| ≤ 1) → ∀ (v : Fin 12 → ℝ) (i : Fin 12), |N0 * v i - S u v i| ≤ 3 / 5 * N0 * ‖v‖ := by
    intro u hu v i
    have h1 : ∀ k : Fin 12, |(if i = k then (N0 : ℝ) else 0) + ((-(wtL.getD k 0) : ℤ) : ℝ) * ∑ m : Fin 12, (Y j i m : ℝ) * D u m k| ≤ (Am j i k).bd := by
      intro k
      have := mem_sm (fun m => mem_sc (Y j i m) (mem_D ht hP (mem_Z j 1 (by simpa using hu)) k (T.getD m []))) 12
      rw [Finset.sum_range] at this
      refine mem_bd ht (mem_add (mem_pk _ _ ?_) (mem_sc _ this))
      simp only [pev_cons, pev_nil, Fin.ext_iff]
      split_ifs <;> simp
    have h2 : N0 * v i - S u v i
        = ∑ k : Fin 12, ((if i = k then (N0 : ℝ) else 0) + ((-(wtL.getD k 0) : ℤ) : ℝ) * ∑ m : Fin 12, (Y j i m : ℝ) * D u m k) * v k := by
      simp only [S, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm, sub_eq_add_neg, ← Finset.sum_neg_distrib]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      push_cast; ring
    rw [h2]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have h3 : 5 * ∑ k : Fin 12, ((Am j i k).bd : ℝ) ≤ 3 * N0 := by exact_mod_cast (hc i i.2).1
    calc _ ≤ ∑ k : Fin 12, ((Am j i k).bd : ℝ) * ‖v‖ := Finset.sum_le_sum fun k _ => by
          rw [abs_mul]; exact mul_le_mul (h1 k) (norm_le_pi_norm v k) (abs_nonneg _) (Nat.cast_nonneg _)
      _ ≤ _ := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  -- the rounded inverse Jacobian is invertible
  have hY : ∀ w : Fin 12 → ℝ, (∀ i : Fin 12, ∑ m : Fin 12, (Y j i m : ℝ) * w m = 0) → w = 0 := by
    intro w hw
    let A : Matrix (Fin 12) (Fin 12) ℝ := fun i m => Y j i m
    let E : Matrix (Fin 12) (Fin 12) ℝ := fun m k => D 0 m k * (wtL.getD k 0 : ℤ)
    refine Matrix.eq_zero_of_mulVec_eq_zero (M := A) (fun h0 => ?_) (funext hw)
    obtain ⟨v, hv, hv'⟩ := Matrix.exists_mulVec_eq_zero_iff.2 (show (A * E).det = 0 by rw [Matrix.det_mul, h0, zero_mul])
    refine hv (norm_le_zero_iff.1 ?_)
    have h1 : ‖v‖ ≤ 3 / 5 * ‖v‖ := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => by
      have h2 := hA 0 (by simp) v i
      have h3 : S 0 v i = 0 := by
        have := congrFun hv' i
        rw [← Matrix.mulVec_mulVec] at this
        simpa [S, Matrix.mulVec, dotProduct, A, E, mul_assoc] using this
      rw [h3, sub_zero, abs_mul, abs_of_pos hN] at h2
      rw [Real.norm_eq_abs]
      nlinarith
    linarith
  -- the contraction
  have hNr : (0 : ℝ) < rho * N0 := mul_pos hr1 hN
  let G : (Fin 12 → ℝ) → Fin 12 → ℝ := fun u i => u i - (∑ m : Fin 12, (Y j i m : ℝ) * F u m) / (rho * N0)
  have hB : ∀ u : Fin 12 → ℝ, u ∈ Metric.closedBall (0 : Fin 12 → ℝ) 1 → ∀ i, |u i| ≤ 1 := fun u hu i =>
    (norm_le_pi_norm u i).trans (mem_closedBall_zero_iff.1 hu)
  have hG : ∀ u ∈ Metric.closedBall (0 : Fin 12 → ℝ) 1, ∀ w ∈ Metric.closedBall (0 : Fin 12 → ℝ) 1, ‖G u - G w‖ ≤ 3 / 5 * ‖u - w‖ := by
    intro u hu w hw
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    have hm : ∀ i, |((1 / 2 : ℝ) • (u + w)) i| ≤ 1 := fun i => by
      have h1 := abs_le.1 (hB u hu i)
      have h2 := abs_le.1 (hB w hw i)
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      rw [abs_le]; constructor <;> linarith
    have h1 : ∀ m : Fin 12, F u m - F w m = rho * ∑ k : Fin 12, D ((1 / 2 : ℝ) • (u + w)) m k * ((wtL.getD k 0 : ℤ) * (u - w) k) := by
      intro m
      rw [Finset.mul_sum]
      refine (q_sub _ _ _ (Zr j t ((1 / 2 : ℝ) • (u + w))) (fun k => rad j k * (u k - w k)) (fun a => ?_) (fun a => ?_) _).trans
        (Finset.sum_congr rfl fun k _ => ?_)
      · simp only [Zr, Pi.smul_apply, Pi.add_apply, smul_eq_mul]; split_ifs <;> ring
      · unfold Zr
        split_ifs with h h'
        · rw [Finset.sum_eq_single ⟨a, h⟩ (fun k _ hk => if_neg fun e => hk (Fin.ext e.symm)) (by simp)]
          simp; ring
        all_goals rw [Finset.sum_eq_zero fun k _ => if_neg (by omega)]; ring
      · rw [hrad]; push_cast; simp only [D, Pi.sub_apply]; ring
    have h2 : (G u - G w) i = (N0 * (u - w) i - S ((1 / 2 : ℝ) • (u + w)) (u - w) i) / N0 := by
      have h3 : ∑ m : Fin 12, (Y j i m : ℝ) * F u m - ∑ m : Fin 12, (Y j i m : ℝ) * F w m = rho * S ((1 / 2 : ℝ) • (u + w)) (u - w) i := by
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl fun m _ => by rw [← mul_sub, h1]; ring
      simp only [G, Pi.sub_apply] at h3 ⊢
      field_simp
      linear_combination -h3
    rw [h2, Real.norm_eq_abs, abs_div, abs_of_pos hN, div_le_iff₀ hN]
    linarith [hA _ hm (u - w) i]
  have h0 : ‖G 0‖ ≤ 2 / 5 := (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i => by
    have h1 : ∀ m : Fin 12, |F 0 m| ≤ (Qm j m).bd := fun m => mem_bd ht (mem_Q ht hP (mem_Z j 0 (by simp)) _)
    have h2 : 5 * ∑ m : Fin 12, |(Y j i m : ℝ)| * ((Qm j m).bd : ℝ) ≤ 2 * (rho * N0) := by
      have := (hc i i.2).2
      rw [← Int.ofNat_le] at this
      push_cast at this
      rw [abs_of_pos hr0] at this
      have h3 : ((5 * ∑ m : Fin 12, |Y j i m| * ((Qm j m).bd : ℤ) : ℤ) : ℝ) ≤ ((2 * rho * N0 : ℤ) : ℝ) := by exact_mod_cast this
      push_cast at h3; linarith
    simp only [G, Pi.zero_apply, zero_sub, norm_neg, Real.norm_eq_abs, abs_div, abs_of_pos hNr]
    rw [div_le_iff₀ hNr]
    have h3 : |∑ m : Fin 12, (Y j i m : ℝ) * F 0 m| ≤ ∑ m : Fin 12, |(Y j i m : ℝ)| * ((Qm j m).bd : ℝ) :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ => by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (h1 m) (abs_nonneg _))
    linarith
  have h00 : (0 : Fin 12 → ℝ) ∈ Metric.closedBall (0 : Fin 12 → ℝ) 1 := Metric.mem_closedBall_self zero_le_one
  have hM : Set.MapsTo G (Metric.closedBall 0 1) (Metric.closedBall 0 1) := fun u hu => mem_closedBall_zero_iff.2 (by
    have h1 := hG u hu 0 h00
    have h2 : ‖u‖ ≤ 1 := mem_closedBall_zero_iff.1 hu
    have h3 := norm_add_le (G u - G 0) (G 0)
    rw [sub_add_cancel] at h3
    rw [sub_zero] at h1
    linarith)
  have hC : ContractingWith (3 / 5) (hM.restrict G _ _) := ⟨by
    rw [← NNReal.coe_lt_coe]; norm_num, LipschitzWith.of_dist_le_mul fun x y => by
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
    exact (hG x x.2 y y.2).trans (le_of_eq (by norm_num))⟩
  obtain ⟨u, hu, hfix, -⟩ := hC.exists_fixedPoint' Metric.isClosed_closedBall.isComplete hM h00 (edist_ne_top _ _)
  have hF : F u = 0 := hY _ fun i => by
    have h1 := congrFun hfix.eq i
    simp only [G, sub_eq_self, div_eq_zero_iff, hNr.ne', or_false] at h1
    exact h1
  have hz : ∀ i : Fin 12, Zr j t u i = 10 ^ 11 * (Zr j t u i / 10 ^ 11) := fun i => by field_simp
  refine ⟨fun i => Zr j t u i / 10 ^ 11, fun i => ?_, fun i => ?_⟩
  · have h1 := link0 (hh j t) (Zr j t u) _ hz (by simp [Zr]) (by simp [Zr]) i
    rw [show Qr (Pr (hh j t)) (Zr j t u) (T.getD i []) = 0 from congrFun hF i] at h1
    exact (mul_eq_zero.1 h1.symm).resolve_left (by norm_num)
  · have h1 : Zr j t u i = pev (cen j i) t + rad j i * u i := by simp [Zr]
    have h2 : (0 : ℝ) ≤ rad j i := by
      rw [hrad]; push_cast; exact mul_nonneg (by exact_mod_cast (by decide : ∀ k : Fin 12, 0 ≤ wtL.getD k 0) i) hr1.le
    rw [div_mul_cancel₀ _ (by norm_num), h1, add_sub_cancel_left, abs_mul, abs_of_nonneg h2]
    exact mul_le_of_le_one_right h2 (hB u hu i)

end LowB.Branch

/-!
Low branch, part IDENT: the exact energy identity `ident : IdentStmt` and the trial state `trial : TrialStmt`.

1. Star vectors: `nv (anti v) = -nv v`, unit length, and the isotropic sums over the twelve vertices of products of two
   and of four linear forms (`sum2`, `sum4`). The sums of `c^6` and `c^8`, `c = <n_v, e>`, depend on `e`, but they satisfy
   one linear relation (`sum8`), which makes the sum of `(15/8) w^2 - w c^2` vanish.
2. Energy: with `p = ps`, `m = ms` the exchange energy is `|sum s|^2 / 4 - sum |p|^2 / 2 + (sqrt5 / 2) sum |m|^2 - 4 sqrt5 |X|^2`.
3. One axis: the twelve branch equations, multiplied by powers of the field, are the coefficients of six polynomial
   identities in `c`; a seventh one follows from them (`axis`).
4. One vertex: `Tax` in terms of `p`, `m`, `X n` (`tax_vertex`). Here the unit length of the two spins enters.
5. The sum over the vertices is `ident`. The symmetry of `X` is not used.
6. For `e = (1,1,1) / sqrt3` the function `w` vanishes at all vertices, so the reference state consists of unit vectors and all
   deviations are zero: its energy is `E3`. A reflection takes `e` to the field direction (`trial`).
-/

namespace LowB.Ident
open OMA.S_heisenberg_icosahedron_single_metamagnetic_transition

/-! ### 1. Star vectors: norm, antipode, isotropic sums -/

theorem inner3 (x y : V) : inner ℝ x y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  rw [IcoGraph.inner_coord, Fin.sum_univ_three]

theorem sum12 (f : Fin 12 → ℝ) : ∑ i, f i =
    f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 := by
  simp only [Fin.sum_univ_castSucc, Fin.sum_univ_zero, zero_add]
  rfl

theorem s5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)

theorem fb_sq : fb ^ 2 = fb + 1 := by
  unfold fb
  linear_combination s5_sq / 4

theorem fb4 : fb ^ 4 = 3 * fb + 2 := by linear_combination (fb ^ 2 + fb + 2) * fb_sq

theorem k2 : lenS⁻¹ ^ 2 = (3 - fb) / 5 := by
  have h : lenS ^ 2 = 1 + fb ^ 2 := Real.sq_sqrt (by positivity)
  rw [inv_pow, h]
  apply inv_eq_of_mul_eq_one_right
  linear_combination (2 - fb) / 5 * fb_sq

theorem k4 : lenS⁻¹ ^ 4 = (2 - fb) / 5 := by
  linear_combination (lenS⁻¹ ^ 2 + (3 - fb) / 5) * k2 + 1 / 25 * fb_sq

theorem k6 : lenS⁻¹ ^ 6 = (7 - 4 * fb) / 25 := by
  linear_combination lenS⁻¹ ^ 2 * k4 + (2 - fb) / 5 * k2 + 1 / 25 * fb_sq

theorem k8 : lenS⁻¹ ^ 8 = (5 - 3 * fb) / 25 := by
  linear_combination (lenS⁻¹ ^ 4 + (2 - fb) / 5) * k4 + 1 / 25 * fb_sq

theorem len2 : lenS⁻¹ ^ 2 * (1 + fb ^ 2) = 1 := by
  rw [k2]
  linear_combination (2 - fb) / 5 * fb_sq

/-- The star vectors as linear forms (without the factor `1 / lenS`). -/
noncomputable def lf (a : V) : Fin 12 → ℝ :=
  ![a 1 + fb * a 2, a 1 - fb * a 2, -a 1 + fb * a 2, -a 1 - fb * a 2,
    a 0 + fb * a 1, a 0 - fb * a 1, -a 0 + fb * a 1, -a 0 - fb * a 1,
    a 2 + fb * a 0, -a 2 + fb * a 0, a 2 - fb * a 0, -a 2 - fb * a 0]

theorem inner_nv (v : Fin 12) (a : V) : inner ℝ (nv v) a = lenS⁻¹ * lf a v := by
  rw [inner3]
  fin_cases v <;> simp [nv, star0, lf] <;> ring

theorem nv_self (v : Fin 12) : inner ℝ (nv v) (nv v) = 1 := by
  rw [inner3]
  fin_cases v <;> simp [nv, star0] <;> linear_combination len2

theorem anti_anti (v : Fin 12) : anti (anti v) = v := by
  revert v
  decide

theorem sum_anti {M : Type*} [AddCommMonoid M] (f : Fin 12 → M) : ∑ v, f (anti v) = ∑ v, f v :=
  Equiv.sum_comp (⟨anti, anti, anti_anti, anti_anti⟩ : Equiv.Perm (Fin 12)) f

theorem nv_anti (v : Fin 12) : nv (anti v) = -nv v := by
  unfold nv
  rw [← smul_neg]
  congr 1
  ext i
  fin_cases v <;> fin_cases i <;> simp [anti, star0]

theorem sum2 (a b : V) : ∑ v, inner ℝ (nv v) a * inner ℝ (nv v) b = 4 * inner ℝ a b := by
  simp only [inner_nv]
  simp only [sum12, lf, Matrix.cons_val, inner3]
  linear_combination 4 * (a 0 * b 0 + a 1 * b 1 + a 2 * b 2) * len2

theorem sum4 (a b c d : V) :
    ∑ v, inner ℝ (nv v) a * inner ℝ (nv v) b * (inner ℝ (nv v) c * inner ℝ (nv v) d) =
      4 / 5 * (inner ℝ a b * inner ℝ c d + inner ℝ a c * inner ℝ b d + inner ℝ a d * inner ℝ b c) := by
  have h1 : lenS⁻¹ ^ 4 * (1 + fb ^ 4) = 3 / 5 := by
    rw [k4, fb4]
    linear_combination -3 / 5 * fb_sq
  have h2 : lenS⁻¹ ^ 4 * fb ^ 2 = 1 / 5 := by
    rw [k4]
    linear_combination (1 - fb) / 5 * fb_sq
  simp only [inner_nv]
  simp only [sum12, lf, Matrix.cons_val, inner3]
  linear_combination 4 * (a 0 * b 0 * c 0 * d 0 + a 1 * b 1 * c 1 * d 1 + a 2 * b 2 * c 2 * d 2) * h1
    + 4 * (a 0 * b 0 * (c 1 * d 1 + c 2 * d 2) + a 1 * b 1 * (c 0 * d 0 + c 2 * d 2)
      + a 2 * b 2 * (c 0 * d 0 + c 1 * d 1) + (a 0 * b 1 + a 1 * b 0) * (c 0 * d 1 + c 1 * d 0)
      + (a 0 * b 2 + a 2 * b 0) * (c 0 * d 2 + c 2 * d 0) + (a 1 * b 2 + a 2 * b 1) * (c 1 * d 2 + c 2 * d 1)) * h2

/-- The sums of `c^6` and `c^8`, `c = <n_v, e>`, for a unit vector `e` (they are not constant). -/
theorem sum8 (e : V) (he : inner ℝ e e = 1) :
    ∑ v, inner ℝ (nv v) e ^ 8 = 28 / 15 * (∑ v, inner ℝ (nv v) e ^ 6 - 1) := by
  have h60 : lenS⁻¹ ^ 6 * (1 + fb ^ 6) = 2 / 5 := by
    rw [k6]
    linear_combination (-4 * fb ^ 5 + 3 * fb ^ 4 - fb ^ 3 + 2 * fb ^ 2 + fb + 3) / 25 * fb_sq
  have h62 : lenS⁻¹ ^ 6 * fb ^ 2 = (3 - fb) / 25 := by
    rw [k6]
    linear_combination (3 - 4 * fb) / 25 * fb_sq
  have h64 : lenS⁻¹ ^ 6 * fb ^ 4 = (2 + fb) / 25 := by
    rw [k6, fb4]
    linear_combination -12 / 25 * fb_sq
  have h80 : lenS⁻¹ ^ 8 * (1 + fb ^ 8) = 7 / 25 := by
    rw [k8, show fb ^ 8 = (fb ^ 4) ^ 2 by ring, fb4]
    linear_combination (-27 * fb - 18) / 25 * fb_sq
  have h82 : lenS⁻¹ ^ 8 * fb ^ 2 = (2 - fb) / 25 := by
    rw [k8]
    linear_combination (2 - 3 * fb) / 25 * fb_sq
  have h84 : lenS⁻¹ ^ 8 * fb ^ 4 = 1 / 25 := by
    rw [k8, fb4]
    linear_combination -9 / 25 * fb_sq
  have h86 : lenS⁻¹ ^ 8 * fb ^ 6 = (1 + fb) / 25 := by
    rw [k8, show fb ^ 6 = fb ^ 4 * fb ^ 2 by ring, fb4, fb_sq]
    linear_combination (-9 * fb - 9) / 25 * fb_sq
  have s6 : ∑ v, inner ℝ (nv v) e ^ 6 = 8 / 5 * (e 0 ^ 6 + e 1 ^ 6 + e 2 ^ 6)
      + 12 / 5 * (3 - fb) * (e 1 ^ 4 * e 2 ^ 2 + e 0 ^ 4 * e 1 ^ 2 + e 2 ^ 4 * e 0 ^ 2)
      + 12 / 5 * (2 + fb) * (e 1 ^ 2 * e 2 ^ 4 + e 0 ^ 2 * e 1 ^ 4 + e 2 ^ 2 * e 0 ^ 4) := by
    simp only [inner_nv, sum12, lf, Matrix.cons_val]
    linear_combination 4 * (e 0 ^ 6 + e 1 ^ 6 + e 2 ^ 6) * h60
      + 60 * (e 1 ^ 4 * e 2 ^ 2 + e 0 ^ 4 * e 1 ^ 2 + e 2 ^ 4 * e 0 ^ 2) * h62
      + 60 * (e 1 ^ 2 * e 2 ^ 4 + e 0 ^ 2 * e 1 ^ 4 + e 2 ^ 2 * e 0 ^ 4) * h64
  have s8 : ∑ v, inner ℝ (nv v) e ^ 8 = 28 / 25 * (e 0 ^ 8 + e 1 ^ 8 + e 2 ^ 8)
      + 112 / 25 * (2 - fb) * (e 1 ^ 6 * e 2 ^ 2 + e 0 ^ 6 * e 1 ^ 2 + e 2 ^ 6 * e 0 ^ 2)
      + 56 / 5 * (e 1 ^ 4 * e 2 ^ 4 + e 0 ^ 4 * e 1 ^ 4 + e 2 ^ 4 * e 0 ^ 4)
      + 112 / 25 * (1 + fb) * (e 1 ^ 2 * e 2 ^ 6 + e 0 ^ 2 * e 1 ^ 6 + e 2 ^ 2 * e 0 ^ 6) := by
    simp only [inner_nv, sum12, lf, Matrix.cons_val]
    linear_combination 4 * (e 0 ^ 8 + e 1 ^ 8 + e 2 ^ 8) * h80
      + 112 * (e 1 ^ 6 * e 2 ^ 2 + e 0 ^ 6 * e 1 ^ 2 + e 2 ^ 6 * e 0 ^ 2) * h82
      + 280 * (e 1 ^ 4 * e 2 ^ 4 + e 0 ^ 4 * e 1 ^ 4 + e 2 ^ 4 * e 0 ^ 4) * h84
      + 112 * (e 1 ^ 2 * e 2 ^ 6 + e 0 ^ 2 * e 1 ^ 6 + e 2 ^ 2 * e 0 ^ 6) * h86
  have H : ∑ v, inner ℝ (nv v) e ^ 8 = 28 / 15 * (inner ℝ e e * ∑ v, inner ℝ (nv v) e ^ 6 - inner ℝ e e ^ 4) := by
    rw [s6, s8, inner3]
    ring
  rw [H, he]
  ring

/-! Sums with a matrix `D` applied to the star vectors. -/

/-- Transposed matrix. -/
def tp (D : Fin 3 → Fin 3 → ℝ) (i j : Fin 3) : ℝ := D j i

theorem inner_ap (D : Fin 3 → Fin 3 → ℝ) (x y : V) : inner ℝ (ap D x) y = inner ℝ x (ap (tp D) y) := by
  simp only [inner3, ap, tp, Fin.sum_univ_three]
  ring

theorem sum_ap (D : Fin 3 → Fin 3 → ℝ) (a b : V) :
    ∑ v, inner ℝ (nv v) a * inner ℝ (ap D (nv v)) b = 4 * inner ℝ (ap D a) b := by
  simp only [inner_ap, sum2]

theorem sum_ap3 (D : Fin 3 → Fin 3 → ℝ) (a b c d : V) :
    ∑ v, inner ℝ (nv v) a * inner ℝ (nv v) b * (inner ℝ (nv v) c * inner ℝ (ap D (nv v)) d) =
      4 / 5 * (inner ℝ a b * inner ℝ (ap D c) d + inner ℝ a c * inner ℝ (ap D b) d
        + inner ℝ (ap D a) d * inner ℝ b c) := by
  simp only [inner_ap, sum4]

theorem inner_bas (n : V) (i : Fin 3) : inner ℝ n (EuclideanSpace.single i 1) = n i := by
  simp [EuclideanSpace.inner_single_right]

theorem inner_bas' (n : V) (i : Fin 3) : inner ℝ (EuclideanSpace.single i 1) n = n i := by
  rw [real_inner_comm, inner_bas]

/-- `<n, D n>` as a sum of products of two linear forms. -/
theorem diag_ap (D : Fin 3 → Fin 3 → ℝ) (n : V) : inner ℝ n (ap D n) =
    ∑ i, inner ℝ n (EuclideanSpace.single i 1) * inner ℝ n (WithLp.toLp 2 (D i)) := by
  simp only [inner_bas]
  simp only [inner3, ap, Fin.sum_univ_three]
  ring

theorem sum_tr (D : Fin 3 → Fin 3 → ℝ) : ∑ v, inner ℝ (nv v) (ap D (nv v)) = 4 * ∑ i, D i i := by
  simp only [diag_ap]
  rw [Finset.sum_comm]
  simp only [sum2, inner_bas', ← Finset.mul_sum]

theorem sum_tr2 (D : Fin 3 → Fin 3 → ℝ) (a b : V) :
    ∑ v, inner ℝ (nv v) a * inner ℝ (nv v) b * inner ℝ (nv v) (ap D (nv v)) =
      4 / 5 * (inner ℝ a b * ∑ i, D i i + inner ℝ (ap D a) b + inner ℝ (ap D b) a) := by
  simp only [diag_ap, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [sum4]
  simp only [inner_bas, inner_bas']
  simp only [inner3, ap, Fin.sum_univ_three]
  ring

theorem sum_apap (D : Fin 3 → Fin 3 → ℝ) :
    ∑ v, inner ℝ (ap D (nv v)) (ap D (nv v)) = 4 * ∑ i, ∑ j, D i j ^ 2 := by
  have h : ∀ v, inner ℝ (ap D (nv v)) (ap D (nv v)) =
      ∑ i, inner ℝ (nv v) (WithLp.toLp 2 (D i)) * inner ℝ (nv v) (WithLp.toLp 2 (D i)) := by
    intro v
    simp only [inner3, ap, Fin.sum_univ_three]
    ring
  simp only [h]
  rw [Finset.sum_comm]
  simp only [sum2, ← Finset.mul_sum]
  simp only [inner3, Fin.sum_univ_three, pow_two]

/-! ### 2. Energy -/

-- Source of `adj`, `edge_adj`, `energy_edges`, `energy_field`: PR 398099 (high branch), @king-p3nguin
/-- Adjacency table of the icosahedron in the vertex order of the statement: row `i` is a bit mask. -/
def adj (i j : Fin 12) : Bool :=
  Nat.testBit ((![1364, 2648, 1441, 2722, 835, 908, 3091, 3116, 565, 314, 2245, 1226] : Fin 12 → ℕ) i) j.val

theorem edge_adj : ∀ i j : Fin 12, IsEdge i j ↔ adj i j = true := by
  intro i j
  rw [IcoGraph.edge_iff]
  revert i j
  decide

/-- The energy with the thirty edges written out. -/
theorem energy_edges (h : ℝ) (s : Fin 12 → V) :
    energy h s =
      (inner ℝ (s 0) (s 2) + inner ℝ (s 0) (s 4) + inner ℝ (s 0) (s 6) + inner ℝ (s 0) (s 8)
      + inner ℝ (s 0) (s 10) + inner ℝ (s 1) (s 3) + inner ℝ (s 1) (s 4) + inner ℝ (s 1) (s 6)
      + inner ℝ (s 1) (s 9) + inner ℝ (s 1) (s 11) + inner ℝ (s 2) (s 5) + inner ℝ (s 2) (s 7)
      + inner ℝ (s 2) (s 8) + inner ℝ (s 2) (s 10) + inner ℝ (s 3) (s 5) + inner ℝ (s 3) (s 7)
      + inner ℝ (s 3) (s 9) + inner ℝ (s 3) (s 11) + inner ℝ (s 4) (s 6) + inner ℝ (s 4) (s 8)
      + inner ℝ (s 4) (s 9) + inner ℝ (s 5) (s 7) + inner ℝ (s 5) (s 8) + inner ℝ (s 5) (s 9)
      + inner ℝ (s 6) (s 10) + inner ℝ (s 6) (s 11) + inner ℝ (s 7) (s 10) + inner ℝ (s 7) (s 11)
      + inner ℝ (s 8) (s 9) + inner ℝ (s 10) (s 11)) - h * mag s ez := by
  classical
  have hE : (∑ i, ∑ j, if i < j ∧ IsEdge i j then (inner ℝ (s i) (s j) : ℝ) else 0) =
      ∑ i, ∑ j, if i < j ∧ adj i j = true then (inner ℝ (s i) (s j) : ℝ) else 0 :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      if_congr (and_congr_right fun _ => edge_adj i j) rfl rfl
  unfold energy mag
  rw [hE]
  simp only [sum12]
  simp (disch := decide) only [if_pos, if_neg]
  ring

theorem energy_field (h : ℝ) (s : Fin 12 → V) : energy h s = energy 0 s - h * mag s ez := by
  rw [energy_edges h, energy_edges 0]
  ring

/-- The exchange energy depends only on the inner products of the spins. -/
theorem energy_congr (s t : Fin 12 → V) (H : ∀ u v, inner ℝ (s u) (s v) = inner ℝ (t u) (t v)) :
    energy 0 s = energy 0 t := by
  simp only [energy_edges, H, zero_mul]

/-- The adjacency quadratic form in terms of pair sums, pair differences and star moments (one spin component). -/
theorem quad (x : Fin 12 → ℝ) :
    x 0 * (x 2 + x 4 + x 6 + x 8 + x 10) + x 1 * (x 3 + x 4 + x 6 + x 9 + x 11) + x 2 * (x 5 + x 7 + x 8 + x 10)
      + x 3 * (x 5 + x 7 + x 9 + x 11) + x 4 * (x 6 + x 8 + x 9) + x 5 * (x 7 + x 8 + x 9) + x 6 * (x 10 + x 11)
      + x 7 * (x 10 + x 11) + x 8 * x 9 + x 10 * x 11
      = 1 / 4 * (∑ v, x v) ^ 2 - 1 / 2 * ∑ v, (1 / 2 * (x v + x (anti v))) ^ 2
        + Real.sqrt 5 / 2 * ∑ v, (1 / 2 * (x v - x (anti v))) ^ 2
        - 4 * Real.sqrt 5 * ∑ j, (1 / 4 * ∑ v, x v * nv v j) ^ 2 := by
  have g1 : Real.sqrt 5 * lenS⁻¹ ^ 2 = (1 + Real.sqrt 5) / 2 := by
    rw [k2, fb]
    linear_combination 1 / 10 * s5_sq
  have g2 : Real.sqrt 5 * lenS⁻¹ ^ 2 * fb = -1 := by
    rw [g1, fb]
    linear_combination -1 / 4 * s5_sq
  have g3 : Real.sqrt 5 * lenS⁻¹ ^ 2 * fb ^ 2 = (Real.sqrt 5 - 1) / 2 := by
    rw [fb_sq, mul_add, g2, g1]
    ring
  have hn : ∀ v j, nv v j = lenS⁻¹ * star0 v j := fun v j => rfl
  simp only [hn, Fin.sum_univ_three, sum12, anti, star0, Matrix.cons_val]
  linear_combination 1 / 4 * ((x 4 + x 5 - x 6 - x 7) ^ 2 + (x 0 + x 1 - x 2 - x 3) ^ 2
      + (x 8 - x 9 + x 10 - x 11) ^ 2) * g1
    + 1 / 2 * ((x 4 + x 5 - x 6 - x 7) * (x 8 + x 9 - x 10 - x 11) + (x 0 + x 1 - x 2 - x 3) * (x 4 - x 5 + x 6 - x 7)
      + (x 8 - x 9 + x 10 - x 11) * (x 0 - x 1 + x 2 - x 3)) * g2
    + 1 / 4 * ((x 8 + x 9 - x 10 - x 11) ^ 2 + (x 4 - x 5 + x 6 - x 7) ^ 2 + (x 0 - x 1 + x 2 - x 3) ^ 2) * g3

/-- Energy through pair sums, pair differences and the matrix `X`. -/
theorem energy_pm (s : Fin 12 → V) :
    energy 0 s = 1 / 4 * inner ℝ (∑ v, s v) (∑ v, s v) - 1 / 2 * ∑ v, inner ℝ (ps s v) (ps s v)
      + Real.sqrt 5 / 2 * ∑ v, inner ℝ (ms s v) (ms s v) - 4 * Real.sqrt 5 * ∑ i, ∑ j, Xm s i j ^ 2 := by
  have hp : ∀ v i, ps s v i = 1 / 2 * (s v i + s (anti v) i) := fun v i => rfl
  have hm : ∀ v i, ms s v i = 1 / 2 * (s v i - s (anti v) i) := fun v i => rfl
  have hS : ∀ i, (∑ v, s v) i = ∑ v, s v i := fun i => by simp
  have q0 := quad (fun v => s v 0)
  have q1 := quad (fun v => s v 1)
  have q2 := quad (fun v => s v 2)
  rw [energy_edges, Fin.sum_univ_three (fun i => ∑ j, Xm s i j ^ 2)]
  simp only [inner3, hp, hm, hS, Finset.sum_add_distrib, Xm, pow_two] at q0 q1 q2 ⊢
  linear_combination q0 + q1 + q2

theorem sum_ps (s : Fin 12 → V) : ∑ v, ps s v = ∑ v, s v := by
  unfold ps
  rw [← Finset.smul_sum, Finset.sum_add_distrib, sum_anti s]
  module

theorem sum_ap_ms (s : Fin 12 → V) (D : Fin 3 → Fin 3 → ℝ) :
    ∑ v, inner ℝ (ap D (nv v)) (ms s v) = 4 * ∑ i, ∑ j, D i j * Xm s i j := by
  have h1 : ∑ v, inner ℝ (ap D (nv v)) (s (anti v)) = -∑ v, inner ℝ (ap D (nv v)) (s v) := by
    rw [← sum_anti (fun v => inner ℝ (ap D (nv v)) (s v)), ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [nv_anti, inner_ap, inner_ap, inner_neg_left, neg_neg]
  have h2 : ∑ v, inner ℝ (ap D (nv v)) (ms s v) = ∑ v, inner ℝ (ap D (nv v)) (s v) := by
    simp only [ms, real_inner_smul_right, inner_sub_right, ← Finset.mul_sum, Finset.sum_sub_distrib, h1]
    ring
  rw [h2]
  simp only [Xm, inner3, ap, Fin.sum_univ_three, sum12]
  ring

/-! ### 3. One axis -/

section
variable {h : ℝ} {z : Fin 12 → ℝ}

/-- The branch equations as polynomial identities in `c = <n, e>`. -/
theorem axis (hz : Sys h z) (c : ℝ) :
    (lp h z c * pn h z c + lm h z c * mn h z c - pn h z c = Wf h c * gpn h z c ∧
     lp h z c * pe h z c + lm h z c * me h z c - pe h z c + (pi3 h z - h) = Wf h c * gpe h z c ∧
     lp h z c * mn h z c + lm h z c * pn h z c + Real.sqrt 5 * mn h z c - 2 * Real.sqrt 5 * x0 h z = Wf h c * gmn h z c ∧
     lp h z c * me h z c + lm h z c * pe h z c + Real.sqrt 5 * me h z c - 2 * Real.sqrt 5 * (x1 h z * c)
       = Wf h c * gme h z c) ∧
    (pn h z c ^ 2 + pe h z c ^ 2 + 2 * c * (pn h z c * pe h z c) + mn h z c ^ 2 + me h z c ^ 2
       + 2 * c * (mn h z c * me h z c) = 1 + Wf h c * vE h z c ∧
     2 * (pn h z c * mn h z c + pe h z c * me h z c + c * (pn h z c * me h z c + pe h z c * mn h z c))
       = Wf h c * vO h z c) ∧
    pn h z c * gpn h z c + pe h z c * gpe h z c + c * (pn h z c * gpe h z c + pe h z c * gpn h z c)
       + mn h z c * gmn h z c + me h z c * gme h z c + c * (mn h z c * gme h z c + me h z c * gmn h z c)
      = h * z 4 * (h ^ 2 * r4 z + 2 / 3 * (h ^ 4 * r6 z)) + z 0 * (h * q4 z + 2 / 3 * (h ^ 3 * q6 z))
        + h ^ 3 * (t2 h z * c ^ 2 + t4 h z * c ^ 4 + t6 h z * c ^ 6) := by
  have F0 := hz 0
  have F1 := hz 1
  have F2 := hz 2
  have F3 := hz 3
  have F4 := hz 4
  have F5 := hz 5
  have F6 := hz 6
  have F7 := hz 7
  have F8 := hz 8
  have F9 := hz 9
  have F10 := hz 10
  have F11 := hz 11
  simp only [sysF, Matrix.cons_val, q0, q1, q2, q3, q4, q5, q6, r0, r1, r2, r3, r4, r5, r6, u0, u1, u2, u3, u4, u5,
    u6, u7] at F0 F1 F2 F3 F4 F5 F6 F7 F8 F9 F10 F11
  simp only [lp, lm, pn, pe, mn, me, Wf, gpn, gpe, gmn, gme, vE, vO, x0, x1, pi3, t2, t4, t6, q4, q5, q6, r4, r5, r6,
    u4, u5, u6, u7]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · linear_combination h * c * F1 + h ^ 3 * c ^ 3 * F3
  · linear_combination h * F4 + h ^ 3 * c ^ 2 * F6
  · linear_combination F0 + h ^ 2 * c ^ 2 * F2
  · linear_combination h ^ 2 * c * F5 + h ^ 4 * c ^ 3 * F7
  · linear_combination -F8 - h ^ 2 * c ^ 2 * F10
  · linear_combination -h * c * F9 - h ^ 3 * c ^ 3 * F11
  · linear_combination -h ^ 3 * c ^ 2 * (z 11 * F11 + (z 3 + z 6) * F3 + z 7 * F2 + (z 2 + h ^ 2 * z 7) * F7 + z 3 * F6)

/-! ### 4. One vertex -/

/-- `w = W / h^3`; the sums of `wb` and of `wc` over the vertices vanish. -/
noncomputable def wb (c : ℝ) : ℝ := c ^ 4 - 2 / 3 * c ^ 2 + 1 / 45
noncomputable def wc (c : ℝ) : ℝ := 15 / 8 * wb c ^ 2 - wb c * c ^ 2

/-- `Tax` for a pair average `p`, a pair difference `m` and a vector `y = X n`. The first two coefficients do not depend
on `n`. -/
theorem tax_vertex (hz : Sys h z) (n e p m y x : V) (hn : inner ℝ n n = 1) (he : inner ℝ e e = 1)
    (h1 : inner ℝ p p + inner ℝ m m = 1) (h0 : inner ℝ p m = 0)
    (hx : x = x0 h z • n + (x1 h z * inner ℝ n e) • e) :
    Tax h z n e (p - ph h z n e) (m - mh h z n e) (y - x) =
      h ^ 6 * (t2 h z + 2 / 3 * t4 h z + 19 / 45 * t6 h z) * wc (inner ℝ n e)
      + (h ^ 6 * (1 / 45 * t4 h z + 2 / 135 * t6 h z) - h ^ 3 * (h * z 4 * (h ^ 2 * r4 z + 2 / 3 * (h ^ 4 * r6 z))
          + z 0 * (h * q4 z + 2 / 3 * (h ^ 3 * q6 z)))) * wb (inner ℝ n e)
      + lp h z (inner ℝ n e) - inner ℝ p p + Real.sqrt 5 * inner ℝ m m
      + (pi3 h z - h) * (2 * inner ℝ p e - inner ℝ (ph h z n e) e) - 2 * Real.sqrt 5 * inner ℝ x (mh h z n e)
      - 4 * Real.sqrt 5 * (inner ℝ y m - inner ℝ y (mh h z n e)) + 2 * Real.sqrt 5 * inner ℝ (y - x) (y - x) := by
  obtain ⟨⟨A1, A2, A3, A4⟩, -, A7⟩ := axis hz (inner ℝ n e)
  rw [hx]
  simp only [Tax, ph, mh, inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, hn, he, h0, real_inner_comm n e, real_inner_comm n p, real_inner_comm e p,
    real_inner_comm n m, real_inner_comm e m, real_inner_comm n y, real_inner_comm e y, real_inner_comm y m]
  simp only [Cc, Wf, wb, wc] at A1 A2 A3 A4 A7 ⊢
  linear_combination lp h z (inner ℝ n e) * h1
    + (pn h z (inner ℝ n e) + pe h z (inner ℝ n e) * inner ℝ n e - 2 * inner ℝ n p) * A1
    + (pn h z (inner ℝ n e) * inner ℝ n e + pe h z (inner ℝ n e) - 2 * inner ℝ e p) * A2
    + (mn h z (inner ℝ n e) + me h z (inner ℝ n e) * inner ℝ n e - 2 * inner ℝ n m) * A3
    + (mn h z (inner ℝ n e) * inner ℝ n e + me h z (inner ℝ n e) - 2 * inner ℝ e m) * A4
    - h ^ 3 * (inner ℝ n e ^ 4 - 2 / 3 * inner ℝ n e ^ 2 + 1 / 45) * A7

/-- The two constraints. -/
theorem constr (hz : Sys h z) (n e p m : V) (hn : inner ℝ n n = 1) (he : inner ℝ e e = 1)
    (h1 : inner ℝ p p + inner ℝ m m = 1) (h0 : inner ℝ p m = 0) :
    K1 h z n e (p - ph h z n e) (m - mh h z n e) = 0 ∧ K2 h z n e (p - ph h z n e) (m - mh h z n e) = 0 := by
  obtain ⟨-, ⟨A5, A6⟩, -⟩ := axis hz (inner ℝ n e)
  simp only [K1, K2, ph, mh, inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, hn, he, h0, real_inner_comm n e, real_inner_comm n p, real_inner_comm e p,
    real_inner_comm n m, real_inner_comm e m]
  constructor
  · linear_combination h1 - A5
  · linear_combination -A6

/-! ### 5. Sums over the vertices and the energy identity -/

theorem sum_c2 {e : V} (he : inner ℝ e e = 1) : ∑ v, inner ℝ (nv v) e ^ 2 = 4 := by
  simp only [pow_two, sum2, he, mul_one]

theorem sum_c4 {e : V} (he : inner ℝ e e = 1) : ∑ v, inner ℝ (nv v) e ^ 4 = 12 / 5 := by
  have H := sum4 e e e e
  rw [he] at H
  rw [show (12 / 5 : ℝ) = 4 / 5 * (1 * 1 + 1 * 1 + 1 * 1) by norm_num, ← H]
  exact Finset.sum_congr rfl fun v _ => by ring

theorem sum_const12 (a : ℝ) : ∑ _v : Fin 12, a = 12 * a := by
  rw [sum12]
  ring

theorem sum_wb {e : V} (he : inner ℝ e e = 1) : ∑ v, wb (inner ℝ (nv v) e) = 0 := by
  simp only [wb, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_c2 he, sum_c4 he, sum_const12]
  norm_num

theorem sum_wc {e : V} (he : inner ℝ e e = 1) : ∑ v, wc (inner ℝ (nv v) e) = 0 := by
  have hc : ∀ c : ℝ, wc c = 15 / 8 * c ^ 8 - 7 / 2 * c ^ 6 + 19 / 12 * c ^ 4 - 7 / 90 * c ^ 2 + 1 / 1080 := by
    intro c
    unfold wc wb
    ring
  simp only [hc, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_c2 he, sum_c4 he, sum8 e he,
    sum_const12]
  ring

theorem sum_lp {e : V} (he : inner ℝ e e = 1) :
    ∑ v, lp h z (inner ℝ (nv v) e) = 12 * z 8 + 4 * (h ^ 2 * z 10) := by
  simp only [lp, Finset.sum_add_distrib, ← Finset.mul_sum, sum_c2 he, sum_const12]
  ring

theorem sum_ph {e : V} (he : inner ℝ e e = 1) : ∑ v, ph h z (nv v) e = (2 * pi3 h z) • e := by
  refine ext_inner_right ℝ fun a => ?_
  have H : ∀ v, inner ℝ (ph h z (nv v) e) a = h * z 1 * (inner ℝ (nv v) e * inner ℝ (nv v) a)
      + h ^ 3 * z 3 * (inner ℝ (nv v) e * inner ℝ (nv v) e * (inner ℝ (nv v) e * inner ℝ (nv v) a))
      + h * z 4 * inner ℝ e a + h ^ 3 * z 6 * inner ℝ e a * inner ℝ (nv v) e ^ 2 := by
    intro v
    simp only [ph, pn, pe, inner_add_left, real_inner_smul_left]
    ring
  rw [sum_inner, real_inner_smul_left]
  simp only [H, Finset.sum_add_distrib, ← Finset.mul_sum, sum2, sum4, sum_c2 he, he, sum_const12]
  unfold pi3
  ring

/-- The reference matrix `x0 1 + x1 e e^T`. -/
noncomputable def Xz (h : ℝ) (z : Fin 12 → ℝ) (e : V) (i j : Fin 3) : ℝ :=
  (if i = j then x0 h z else 0) + x1 h z * (e i * e j)

theorem ap_Xz (n e : V) : ap (Xz h z e) n = x0 h z • n + (x1 h z * inner ℝ n e) • e := by
  ext i
  fin_cases i <;> simp [ap, Xz, inner3, Fin.sum_univ_three] <;> ring

theorem ap_De (s : Fin 12 → V) (n e : V) : ap (De h z e s) n = ap (Xm s) n - ap (Xz h z e) n := by
  ext i
  simp only [ap, De, Xz, PiLp.sub_apply, ← Finset.sum_sub_distrib, sub_mul]

theorem sum_ap_mh (D : Fin 3 → Fin 3 → ℝ) {e : V} (he : inner ℝ e e = 1) :
    ∑ v, inner ℝ (ap D (nv v)) (mh h z (nv v) e) = 4 * ∑ i, ∑ j, D i j * Xz h z e i j := by
  have H : ∀ v, inner ℝ (ap D (nv v)) (mh h z (nv v) e) = z 0 * inner ℝ (nv v) (ap D (nv v))
      + h ^ 2 * z 2 * (inner ℝ (nv v) e * inner ℝ (nv v) e * inner ℝ (nv v) (ap D (nv v)))
      + h ^ 2 * z 5 * (inner ℝ (nv v) e * inner ℝ (ap D (nv v)) e)
      + h ^ 4 * z 7 * (inner ℝ (nv v) e * inner ℝ (nv v) e * (inner ℝ (nv v) e * inner ℝ (ap D (nv v)) e)) := by
    intro v
    simp only [mh, mn, me, inner_add_right, real_inner_smul_right, real_inner_comm (nv v) (ap D (nv v))]
    ring
  simp only [H, Finset.sum_add_distrib, ← Finset.mul_sum, sum_tr, sum_tr2, sum_ap, sum_ap3, he]
  simp only [inner3, ap, Xz, x0, x1, Fin.sum_univ_three]
  simp
  ring

end

theorem ident : IdentStmt := by
  intro h z e s hz he hs _
  have hee : inner ℝ e e = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  have hss : ∀ v, inner ℝ (s v) (s v) = 1 := fun v => by rw [real_inner_self_eq_norm_sq, hs, one_pow]
  have h1 : ∀ v, inner ℝ (ps s v) (ps s v) + inner ℝ (ms s v) (ms s v) = 1 := by
    intro v
    simp only [ps, ms, inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, hss]
    ring
  have h0 : ∀ v, inner ℝ (ps s v) (ms s v) = 0 := by
    intro v
    simp only [ps, ms, inner_sub_right, inner_add_left, real_inner_smul_left, real_inner_smul_right, hss,
      real_inner_comm (s v) (s (anti v))]
    ring
  have hd : dPs h z e s = (1 / 2 : ℝ) • ∑ v, s v - pi3 h z • e := by
    simp only [dPs, dpv, Finset.sum_sub_distrib, sum_ps, sum_ph hee]
    module
  have hM : mag s e = inner ℝ (∑ v, s v) e := (sum_inner _ _ _).symm
  refine ⟨fun v => (constr hz _ _ _ _ (nv_self v) hee (h1 v) (h0 v)).1,
    fun v => (constr hz _ _ _ _ (nv_self v) hee (h1 v) (h0 v)).2, ?_, ?_⟩
  · have ht := fun v => tax_vertex hz (nv v) e (ps s v) (ms s v) (ap (Xm s) (nv v)) (ap (Xz h z e) (nv v))
      (nv_self v) hee (h1 v) (h0 v) (ap_Xz _ _)
    simp only [← ap_De] at ht
    simp only [dpv, dmv, ht, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_wb hee, sum_wc hee,
      sum_lp hee, sum_ap_mh _ hee, sum_ap_ms, sum_apap, ← sum_inner, sum_ps, sum_ph hee]
    rw [En, energy_pm, hd, hM]
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, hee,
      real_inner_comm (∑ v, s v) e, show ∀ i j, De h z e s i j = Xm s i j - Xz h z e i j from fun _ _ => rfl,
      E3, Fin.sum_univ_three]
    ring
  · rw [hd, hM, inner_sub_left, real_inner_smul_left, real_inner_smul_left, hee]
    ring

/-! ### 6. The trial state -/

section
variable {h : ℝ} {z : Fin 12 → ℝ}

theorem ph_neg (n e : V) : ph h z (-n) e = ph h z n e := by
  simp only [ph, inner_neg_left, pn, pe, smul_neg, ← neg_smul]
  congr 2 <;> ring

theorem mh_neg (n e : V) : mh h z (-n) e = -mh h z n e := by
  simp only [mh, inner_neg_left, mn, me, smul_neg, neg_add, ← neg_smul]
  congr 2 <;> ring

theorem w_axis (k : ℝ) (hk : k ^ 2 = 1 / 3) (v : Fin 12) : Wf h (inner ℝ (nv v) (!₂[k, k, k] : V)) = 0 := by
  have hA : (lenS⁻¹ * (k + fb * k)) ^ 2 = (3 + 4 * fb) / 15 := by
    rw [mul_pow, k2]
    linear_combination (3 - fb) / 5 * (1 + fb) ^ 2 * hk - fb / 15 * fb_sq
  have hB : (lenS⁻¹ * (k - fb * k)) ^ 2 = (7 - 4 * fb) / 15 := by
    rw [mul_pow, k2]
    linear_combination (3 - fb) / 5 * (1 - fb) ^ 2 * hk + (4 - fb) / 15 * fb_sq
  have hc : inner ℝ (nv v) (!₂[k, k, k] : V) ^ 2 = (3 + 4 * fb) / 15 ∨
      inner ℝ (nv v) (!₂[k, k, k] : V) ^ 2 = (7 - 4 * fb) / 15 := by
    rw [inner_nv]
    fin_cases v <;> simp [lf] <;> first | (left; linear_combination hA) | (right; linear_combination hB)
  unfold Wf
  rcases hc with H | H
  · linear_combination h ^ 3 * (inner ℝ (nv v) (!₂[k, k, k] : V) ^ 2 + (3 + 4 * fb) / 15 - 2 / 3) * H
      + h ^ 3 * (16 / 225) * fb_sq
  · linear_combination h ^ 3 * (inner ℝ (nv v) (!₂[k, k, k] : V) ^ 2 + (7 - 4 * fb) / 15 - 2 / 3) * H
      + h ^ 3 * (16 / 225) * fb_sq

end

theorem norm_one {x : V} (hx : inner ℝ x x = 1) : ‖x‖ = 1 :=
  (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp (by rw [← real_inner_self_eq_norm_sq, hx])

theorem trial : TrialStmt := by
  intro h z hz
  obtain ⟨k, hk⟩ : ∃ k : ℝ, k ^ 2 = 1 / 3 := ⟨Real.sqrt (1 / 3), Real.sq_sqrt (by norm_num)⟩
  obtain ⟨e, hW, hee⟩ : ∃ e : V, (∀ v, Wf h (inner ℝ (nv v) e) = 0) ∧ inner ℝ e e = 1 :=
    ⟨!₂[k, k, k], w_axis k hk, by rw [inner3]; simp; linear_combination 3 * hk⟩
  obtain ⟨s, hs⟩ : ∃ s : Fin 12 → V, ∀ v, s v = ph h z (nv v) e + mh h z (nv v) e := ⟨_, fun _ => rfl⟩
  have hu : ∀ v, ‖s v‖ = 1 := by
    intro v
    apply norm_one
    obtain ⟨-, ⟨A5, A6⟩, -⟩ := axis hz (inner ℝ (nv v) e)
    rw [hW] at A5 A6
    simp only [hs, ph, mh, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, hee, nv_self,
      real_inner_comm (nv v) e]
    linear_combination A5 + A6
  have hp : ∀ v, ps s v = ph h z (nv v) e := by
    intro v
    rw [ps, hs, hs, nv_anti, ph_neg, mh_neg]
    module
  have hm : ∀ v, ms s v = mh h z (nv v) e := by
    intro v
    rw [ms, hs, hs, nv_anti, ph_neg, mh_neg]
    module
  have hX : Xm s = Xz h z e := by
    funext i j
    have H := sum_ap_ms s (fun a b => if a = i then (if b = j then 1 else 0) else 0)
    simp only [hm, sum_ap_mh _ hee] at H
    simpa using H.symm
  obtain ⟨-, -, H, -⟩ := ident h z e s hz (norm_one hee) hu (fun i j => by simp only [hX, Xz, eq_comm, mul_comm])
  have hE : En h s e = E3 h z := by
    refine sub_eq_zero.mp (H.trans ?_)
    simp [dPs, dpv, dmv, hp, hm, ap_De, hX, Tax, hW]
  let R := (Submodule.span ℝ {e - ez})ᗮ.reflection
  have hR : R e = ez := Submodule.reflection_sub ((norm_one hee).trans IcoGraph.ez_norm.symm)
  refine ⟨fun v => R (s v), fun v => (R.norm_map _).trans (hu v), ?_⟩
  rw [energy_field, energy_congr _ s fun u v => R.inner_map_map _ _, ← hE, En, mag, mag, ← hR]
  simp only [R.inner_map_map]

end LowB.Ident

namespace LowB.Dom

noncomputable section

/-- Quadratic form in the plane of `n` and `e`. -/
def q8 (h : ℝ) (z : Fin 12 → ℝ) (c s : ℝ) (U : Fin 10 → ℝ) (m1 m2 m5 n2 n5 bd p0 p1 r0 r1 y0 y1 y o : ℝ) : ℝ :=
  let P0 := pn h z c * c + pe h z c
  let P1 := pn h z c * s
  let M0 := mn h z c * c + me h z c
  let M1 := mn h z c * s
  let G0 := 64 * (gpn h z c * c + gpe h z c)
  let G1 := 64 * (gpn h z c * s)
  let H0 := 64 * (gmn h z c * c + gme h z c)
  let H1 := 64 * (gmn h z c * s)
  let w := Wf h c / 64
  let k1 := m1 * c + m2
  let k2 := m1 * s
  let ba := lp h z c + m5 * w - bd
  let ax := lm h z c + n5 * w
  let o0 := H0 + m5 * M0 + n5 * P0
  let o1 := H1 + m5 * M1 + n5 * P1
  (ba - 1 - 1 / 1024) * (p0 ^ 2 + p1 ^ 2) + (ba + Real.sqrt 5) * (r0 ^ 2 + r1 ^ 2)
    + (ba - Real.sqrt 5 + 2 * (k1 * M0 + n2 * P0) + (U 1 + U 2 + U 3 + U 7 + U 8 + U 9) * c ^ 2 + U 4 + U 5 + U 6) * y0 ^ 2
    + (ba - Real.sqrt 5 + 2 * (k2 * M1) + (U 7 - U 1) * c ^ 2 + U 1 + U 5) * y1 ^ 2
    + (U 6 + U 9 * c ^ 2) * y ^ 2 + (4096 * Cc h z c + 64 * (m5 * vE h z c + n5 * vO h z c)) * o ^ 2
    + 2 * (ax * (p0 * r0 + p1 * r1)
      + (ax + k1 * P0 + n2 * M0 + U 0 * c) * (p0 * y0) + k2 * P0 * (p0 * y1) - U 0 * s * (p0 * y) + (G0 + m5 * P0 + n5 * M0) * (p0 * o)
      + (k1 * P1 + n2 * M1 + U 0 * s) * (p1 * y0) + (ax + k2 * P1) * (p1 * y1) + U 0 * c * (p1 * y) + (G1 + m5 * P1 + n5 * M1) * (p1 * o)
      + (ba - Real.sqrt 5 + k1 * M0 + n2 * P0) * (r0 * y0) + k2 * M0 * (r0 * y1) + o0 * (r0 * o)
      + (k1 * M1 + n2 * P1) * (r1 * y0) + (ba - Real.sqrt 5 + k2 * M1) * (r1 * y1) + o1 * (r1 * o)
      + (k1 * M1 + n2 * P1 + k2 * M0 + (2 * U 1 + U 2 + U 8) / 2 * (c * s)) * (y0 * y1) - U 8 / 2 * (c * s) * (y0 * y)
      + (o0 + 32 * (k1 * vE h z c + n2 * vO h z c)) * (y0 * o) + U 8 / 2 * c ^ 2 * (y1 * y) + (o1 + 32 * (k2 * vE h z c)) * (y1 * o))

/-- Quadratic form in the direction orthogonal to `n` and `e`. -/
def q4 (h : ℝ) (z : Fin 12 → ℝ) (c : ℝ) (U : Fin 10 → ℝ) (m5 n5 bd p2 r2 y2 g2 : ℝ) : ℝ :=
  let w := Wf h c / 64
  let ba := lp h z c + m5 * w - bd
  let ax := lm h z c + n5 * w
  (ba - 1 - 1 / 1024) * p2 ^ 2 + (ba + Real.sqrt 5) * r2 ^ 2 + (ba - Real.sqrt 5 + U 5 + U 7 * c ^ 2) * y2 ^ 2 + (U 6 + U 9 * c ^ 2) * g2 ^ 2
    + 2 * (ax * (p2 * r2) + ax * (p2 * y2) + U 0 * (p2 * g2) + (ba - Real.sqrt 5) * (r2 * y2) + U 8 / 2 * c * (y2 * g2))

/-- Reduction to the positivity of the two quadratic forms. -/
def AxisStmt : Prop :=
  ∀ (h : ℝ) (z : Fin 12 → ℝ) (n e dp dm x g : V) (U : Fin 10 → ℝ) (m1 m2 m5 n2 n5 bd d s : ℝ), ‖n‖ = 1 → ‖e‖ = 1 →
    0 ≤ s → inner ℝ n e ^ 2 + s ^ 2 = 1 → inner ℝ e x = inner ℝ n g → ‖x‖ ≤ d → K1 h z n e dp dm = 0 → K2 h z n e dp dm = 0 →
    (|m1| + |m2| + |n2|) * d ≤ bd →
    (∀ p0 p1 r0 r1 y0 y1 y o, 0 ≤ q8 h z (inner ℝ n e) s U m1 m2 m5 n2 n5 bd p0 p1 r0 r1 y0 y1 y o) →
    (∀ p2 r2 y2 g2, 0 ≤ q4 h z (inner ℝ n e) U m5 n5 bd p2 r2 y2 g2) →
    1 / 1024 * inner ℝ dp dp ≤ Tax h z n e dp dm x + Fsum U n e dp x g

/-- `l` are the right edges of the direction cells (`64 tan (theta/2)`), the first cell starts at `a`. -/
def Mesh : ℤ → List ℤ → Prop
  | a, [] => a = 64
  | a, b :: l => a < b ∧ b ≤ 64 ∧ Mesh b l

/-- The direction `(c, s)` lies between the edges `a` and `b`. -/
def Btw (a b : ℤ) (c s : ℝ) : Prop :=
  0 ≤ s * (64 ^ 2 - (a : ℝ) ^ 2) - c * (128 * a) ∧ s * (64 ^ 2 - (b : ℝ) ^ 2) - c * (128 * b) ≤ 0

/-- Some cell of a mesh contains the direction. -/
def CoverStmt : Prop :=
  ∀ (l : List ℤ) (a : ℤ) (c s : ℝ), 0 ≤ a → Mesh a l → 0 ≤ c → 0 ≤ s → c ^ 2 + s ^ 2 = 1 →
    0 ≤ s * (64 ^ 2 - (a : ℝ) ^ 2) - c * (128 * a) → a < 64 →
    ∃ (l1 l2 : List ℤ) (a' b : ℤ), a :: l = l1 ++ a' :: b :: l2 ∧ a' < b ∧ 0 ≤ a' ∧ b ≤ 64 ∧ Btw a' b c s

/-- Coordinates relative to the middle direction `(X, Y) / Z` of a cell. -/
def TurnStmt : Prop :=
  ∀ (a b : ℤ) (c s X Y Z u : ℝ), 0 ≤ a → a < b → b ≤ 64 → 0 ≤ c → 0 ≤ s → c ^ 2 + s ^ 2 = 1 → Btw a b c s →
    X = 4 * 64 ^ 2 - ((a : ℝ) + b) ^ 2 → Y = 4 * 64 * ((a : ℝ) + b) → Z = 4 * 64 ^ 2 + ((a : ℝ) + b) ^ 2 → u < 1 →
    |X * (128 * a) - Y * (64 ^ 2 - (a : ℝ) ^ 2)| ≤ u * (Z * (64 ^ 2 + (a : ℝ) ^ 2)) →
    |X * (128 * b) - Y * (64 ^ 2 - (b : ℝ) ^ 2)| ≤ u * (Z * (64 ^ 2 + (b : ℝ) ^ 2)) →
    ∃ S C : ℝ, |S| ≤ u ∧ c = X / Z * C - Y / Z * S ∧ s = Y / Z * C + X / Z * S ∧ C ≤ 1 - S ^ 2 / 2 ∧
      1 - S ^ 2 / 2 - C ≤ u ^ 4 / (2 * (2 - u ^ 2) ^ 2)

lemma cover : CoverStmt := by
  intro l
  induction l with
  | nil => intro a c s _ hm _ _ _ _ h; exact absurd hm h.ne
  | cons b l ih =>
    intro a c s ha hm hc hs h1 h2 _
    obtain ⟨hab, hb, hm⟩ := hm
    by_cases h : s * (64 ^ 2 - (b : ℝ) ^ 2) - c * (128 * b) ≤ 0
    · exact ⟨[], l, a, b, rfl, hab, ha, hb, h2, h⟩
    · have hb' : b < 64 := by
        refine lt_of_le_of_ne hb fun e => h ?_
        subst e; push_cast; linarith
      obtain ⟨l1, l2, a', b', e, H⟩ := ih b c s (ha.trans hab.le) hm hc hs h1 (not_le.mp h).le hb'
      exact ⟨a :: l1, l2, a', b', by rw [e]; rfl, H⟩

/-- Monotonicity of the sine, for the angles of `(c, s)` and `(p, q)` relative to `(X, Y)`. -/
lemma turn_rot {c s X Y Z p q N u : ℝ} (h1 : c ^ 2 + s ^ 2 = 1) (h2 : X ^ 2 + Y ^ 2 = Z ^ 2) (h3 : p ^ 2 + q ^ 2 = N ^ 2)
    (hN : 0 < N) (hC : 0 ≤ c * X + s * Y) (hP : 0 ≤ p * X + q * Y) (h : 0 ≤ c * q - s * p)
    (hu : |X * q - Y * p| ≤ u * (Z * N)) : s * X - c * Y ≤ u * Z := by
  by_contra hn
  rw [not_le] at hn
  have l0 : |X * q - Y * p| < (s * X - c * Y) * N := by
    refine hu.trans_lt ?_
    rw [← mul_assoc]; exact mul_lt_mul_of_pos_right hn hN
  have hS : 0 < s * X - c * Y := pos_of_mul_pos_left ((abs_nonneg _).trans_lt l0) hN.le
  have e1 := pow_lt_pow_left₀ l0 (abs_nonneg _) two_ne_zero
  rw [sq_abs] at e1
  have l1 : (c * X + s * Y) * N < p * X + q * Y := by
    refine lt_of_pow_lt_pow_left₀ 2 hP ?_
    have e2 : ((s * X - c * Y) * N) ^ 2 + ((c * X + s * Y) * N) ^ 2 = (X * q - Y * p) ^ 2 + (p * X + q * Y) ^ 2 := by
      linear_combination (X ^ 2 + Y ^ 2) * N ^ 2 * h1 - (X ^ 2 + Y ^ 2) * h3
    linarith
  have e3 : (X * q - Y * p) * (c * X + s * Y) - (p * X + q * Y) * (s * X - c * Y) = (c * q - s * p) * Z ^ 2 := by
    linear_combination (c * q - s * p) * h2
  have l2 := mul_le_mul_of_nonneg_right ((le_abs_self (X * q - Y * p)).trans l0.le) hC
  have l3 := mul_lt_mul_of_pos_left l1 hS
  have l4 := mul_nonneg h (sq_nonneg Z)
  linarith

lemma turn_cos {S C u : ℝ} (h : S ^ 2 + C ^ 2 = 1) (hC : 0 ≤ C) (hS : |S| ≤ u) (hu : u < 1) :
    C ≤ 1 - S ^ 2 / 2 ∧ 1 - S ^ 2 / 2 - C ≤ u ^ 4 / (2 * (2 - u ^ 2) ^ 2) := by
  have h1 : S ^ 2 ≤ u ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg S) hS 2
  have h2 : 0 < 2 - u ^ 2 := by linarith [pow_lt_one₀ ((abs_nonneg S).trans hS) hu two_ne_zero]
  have h3 : 0 ≤ 1 - C := by nlinarith
  have k := mul_nonneg h3 (by linarith [mul_nonneg hC h3] : 0 ≤ u ^ 2 - (1 - C))
  have k := pow_le_pow_left₀ (mul_nonneg h3 h2.le) (by linarith : (1 - C) * (2 - u ^ 2) ≤ u ^ 2) 2
  refine ⟨by linarith [sq_nonneg (1 - C)], ?_⟩
  rw [le_div_iff₀ (by positivity), show 1 - S ^ 2 / 2 - C = (1 - C) ^ 2 / 2 by linear_combination (-1 / 2) * h]; linarith

lemma turn : TurnStmt := by
  intro a b c s X Y Z u ha hab hb hc hs h1 ⟨ba, bb⟩ hX hY hZ hu ua ub
  have ha' : (0 : ℝ) ≤ a := by exact_mod_cast ha
  have hab' : (a : ℝ) < b := by exact_mod_cast hab
  have hb' : (b : ℝ) ≤ 64 := by exact_mod_cast hb
  generalize (a : ℝ) = a at *
  generalize (b : ℝ) = b at *
  have hX0 : 0 ≤ X := by rw [hX]; nlinarith
  have hY0 : 0 ≤ Y := by rw [hY]; linarith
  have hZ0 : 0 < Z := by rw [hZ]; positivity
  have h2 : X ^ 2 + Y ^ 2 = Z ^ 2 := by rw [hX, hY, hZ]; ring
  clear hX hY hZ
  have hC : 0 ≤ c * X + s * Y := by positivity
  have s1 : s * X - c * Y ≤ u * Z := by
    refine turn_rot (N := 64 ^ 2 + b ^ 2) h1 h2 (by ring) (by positivity) hC ?_ (by linarith) ub
    exact add_nonneg (mul_nonneg (by nlinarith) hX0) (mul_nonneg (by linarith) hY0)
  have s2 : -s * X - c * -Y ≤ u * Z := by
    refine turn_rot (p := 64 ^ 2 - a ^ 2) (q := -(128 * a)) (N := 64 ^ 2 + a ^ 2) (by linarith) (by linarith) (by ring) (by positivity)
      (by linarith) ?_ (by linarith) ?_
    · have := add_nonneg (mul_nonneg (by nlinarith : 0 ≤ 64 ^ 2 - a ^ 2) hX0) (mul_nonneg (by linarith : 0 ≤ 128 * a) hY0)
      linarith
    · rw [← abs_neg]; refine le_of_eq_of_le (congrArg _ ?_) ua; ring
  have h3 : ((s * X - c * Y) / Z) ^ 2 + ((c * X + s * Y) / Z) ^ 2 = 1 := by
    rw [div_pow, div_pow, ← add_div, div_eq_one_iff_eq (by positivity)]
    linear_combination (X ^ 2 + Y ^ 2) * h1 + h2
  have h4 : |(s * X - c * Y) / Z| ≤ u := by
    rw [abs_le, le_div_iff₀ hZ0, div_le_iff₀ hZ0]; exact ⟨by linarith, s1⟩
  refine ⟨(s * X - c * Y) / Z, (c * X + s * Y) / Z, h4, ?_, ?_, turn_cos h3 (div_nonneg hC hZ0.le) h4 hu⟩
  · field_simp; linear_combination (-c) * h2
  · field_simp; linear_combination (-s) * h2

/-- Orthonormal vectors `f`, `u` that complete `e`, with `n = <n, e> e + s f`. -/
lemma axis_frame (n e : V) (s : ℝ) (hn : ‖n‖ = 1) (he : ‖e‖ = 1) (hs : inner ℝ n e ^ 2 + s ^ 2 = 1) :
    ∃ f u : V, (∀ v : V, inner ℝ n v = inner ℝ n e * inner ℝ e v + s * inner ℝ f v) ∧
      ∀ v w : V, inner ℝ v w = inner ℝ e v * inner ℝ e w + inner ℝ f v * inner ℝ f w + inner ℝ u v * inner ℝ u w := by
  have ho : Orthonormal ℝ (({0} : Set (Fin 3)).domRestrict fun _ => e) :=
    ⟨fun _ => he, fun i j hij => (hij (Subsingleton.elim i j)).elim⟩
  obtain ⟨b, hb⟩ := ho.exists_orthonormalBasis_extension_of_card_eq (by simp)
  have hb0 : b 0 = e := hb 0 rfl
  have P : ∀ v w : V, inner ℝ v w = inner ℝ e v * inner ℝ e w + inner ℝ (b 1) v * inner ℝ (b 1) w + inner ℝ (b 2) v * inner ℝ (b 2) w := by
    intro v w
    rw [← b.sum_inner_mul_inner v w, Fin.sum_univ_three, hb0, real_inner_comm e v, real_inner_comm (b 1) v, real_inner_comm (b 2) v]
  have h1 := P n n
  rw [real_inner_self_eq_norm_sq, hn, real_inner_comm n e] at h1
  obtain ⟨p, q, hpq, e1, e2⟩ : ∃ p q : ℝ, p ^ 2 + q ^ 2 = 1 ∧ inner ℝ (b 1) n = s * p ∧ inner ℝ (b 2) n = s * q := by
    by_cases h0 : s = 0
    · subst h0
      refine ⟨1, 0, by norm_num, ?_, ?_⟩ <;> nlinarith [sq_nonneg (inner ℝ (b 1) n : ℝ), sq_nonneg (inner ℝ (b 2) n : ℝ)]
    · refine ⟨inner ℝ (b 1) n / s, inner ℝ (b 2) n / s, ?_, by field_simp, by field_simp⟩
      field_simp; linarith
  refine ⟨p • b 1 + q • b 2, -q • b 1 + p • b 2, fun v => ?_, fun v w => ?_⟩
  · rw [P n v, e1, e2, real_inner_comm n e, inner_add_left, real_inner_smul_left, real_inner_smul_left]; ring
  · rw [P v w]; simp only [inner_add_left, real_inner_smul_left]
    linear_combination (-(inner ℝ (b 1) v * inner ℝ (b 1) w) - inner ℝ (b 2) v * inner ℝ (b 2) w) * hpq

lemma axis : AxisStmt := by
  intro h z n e dp dm x g U m1 m2 m5 n2 n5 bd d s hn he hs hcs hex hx hK1 hK2 hbd h8 h4
  obtain ⟨f, u, N, P⟩ := axis_frame n e s hn he hcs
  rw [N g] at hex
  obtain ⟨y, hy⟩ : ∃ y, y = inner ℝ n e * inner ℝ f g - s * inner ℝ e g := ⟨_, rfl⟩
  have g0 : (inner ℝ e g : ℝ) = inner ℝ n e * inner ℝ e x - s * y := by rw [hy, hex]; linear_combination (-(inner ℝ e g : ℝ)) * hcs
  have g1 : (inner ℝ f g : ℝ) = s * inner ℝ e x + inner ℝ n e * y := by rw [hy, hex]; linear_combination (-(inner ℝ f g : ℝ)) * hcs
  have key : 0 ≤ Tax h z n e dp dm x + Fsum U n e dp x g - 1 / 1024 * inner ℝ dp dp
      + (m1 * inner ℝ n x + m2 * inner ℝ e x + m5 * (Wf h (inner ℝ n e) / 64)) * K1 h z n e dp dm
      + (n2 * inner ℝ e x + n5 * (Wf h (inner ℝ n e) / 64)) * K2 h z n e dp dm
      - (m1 * inner ℝ n x + m2 * inner ℝ e x) * (inner ℝ dp dp + inner ℝ dm dm) - n2 * inner ℝ e x * (2 * inner ℝ dp dm)
      - bd * (inner ℝ dp dp + inner ℝ dm dm) := by
    refine (add_nonneg (h8 (inner ℝ e dp) (inner ℝ f dp) (inner ℝ e dm - inner ℝ e x) (inner ℝ f dm - inner ℝ f x)
      (inner ℝ e x) (inner ℝ f x) y (Wf h (inner ℝ n e) / 64)) (h4 (inner ℝ u dp) (inner ℝ u dm - inner ℝ u x) (inner ℝ u x) (inner ℝ u g))).trans_eq ?_
    simp only [Tax, Fsum, K1, K2, ph, mh, q8, q4, inner_add_left, real_inner_smul_left]
    rw [N dp, N dm, N x, P dp dp, P dp dm, P dm dm, P (dm - x) (dm - x), P g dp, P x x, P g g, P x g, inner_sub_right, inner_sub_right,
      inner_sub_right, g0, g1]
    clear h8 h4 hK1 hK2 hbd hex hy g0 g1 N P
    generalize inner ℝ n e = c at hcs ⊢
    generalize pn h z c = pn, pe h z c = pe, mn h z c = mn, me h z c = me, lp h z c = lp, lm h z c = lm, gpn h z c = gpn, gpe h z c = gpe,
      gmn h z c = gmn, gme h z c = gme, vE h z c = vE, vO h z c = vO, Cc h z c = Cc, Wf h c = W, Real.sqrt 5 = r5
    generalize inner ℝ e dp = p0, inner ℝ f dp = p1, inner ℝ u dp = p2, inner ℝ e dm = d0, inner ℝ f dm = d1, inner ℝ u dm = d2,
      inner ℝ e x = x0, inner ℝ f x = x1, inner ℝ u x = x2, inner ℝ u g = g2
    linear_combination -(U 1 * x1 ^ 2 + (U 6 + U 9 * c ^ 2) * (x0 ^ 2 + y ^ 2)) * hcs
  -- cubic terms
  have hB : |(inner ℝ e x : ℝ)| ≤ d := (abs_real_inner_le_norm e x).trans (by rwa [he, one_mul])
  have hA : |(inner ℝ n x : ℝ)| ≤ d := (abs_real_inner_le_norm n x).trans (by rwa [hn, one_mul])
  have k1 := real_inner_self_nonneg (x := dp + dm)
  have k2 := real_inner_self_nonneg (x := dp - dm)
  rw [real_inner_add_add_self] at k1
  rw [real_inner_sub_sub_self] at k2
  rw [hK1, hK2] at key
  generalize (inner ℝ e x : ℝ) = B at *
  generalize (inner ℝ n x : ℝ) = A at *
  generalize (inner ℝ dp dm : ℝ) = Q at *
  have hS : 0 ≤ inner ℝ dp dp + inner ℝ dm dm := by linarith
  have c1 : -((|m1| + |m2|) * d) ≤ m1 * A + m2 * B := by
    have a1 := neg_abs_le (m1 * A)
    have a2 := neg_abs_le (m2 * B)
    rw [abs_mul] at a1 a2
    linarith [mul_le_mul_of_nonneg_left hA (abs_nonneg m1), mul_le_mul_of_nonneg_left hB (abs_nonneg m2)]
  have c2 : |n2 * B * (2 * Q)| ≤ |n2| * d * (inner ℝ dp dp + inner ℝ dm dm) := by
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hB (abs_nonneg _)) (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_nonneg _)
      (mul_nonneg (abs_nonneg _) ((abs_nonneg _).trans hB))
  linarith [mul_le_mul_of_nonneg_right c1 hS, mul_le_mul_of_nonneg_right hbd hS, neg_abs_le (n2 * B * (2 * Q))]

section
/-! Integer operations written with recursors (fast in the kernel) -/

def zn (m n : ℕ) : ℤ := Nat.rec (Int.ofNat (Nat.sub m n)) (fun k _ => Int.negSucc k) (Nat.sub n m)
def zA (a b : ℤ) : ℤ :=
  Int.rec (fun m => Int.rec (fun n => Int.ofNat (Nat.add m n)) (fun n => zn m (Nat.succ n)) b)
    (fun m => Int.rec (fun n => zn n (Nat.succ m)) (fun n => Int.negSucc (Nat.succ (Nat.add m n))) b) a
def zS (a b : ℤ) : ℤ :=
  Int.rec (fun m => Int.rec (fun n => zn m n) (fun n => Int.ofNat (Nat.add m (Nat.succ n))) b)
    (fun m => Int.rec (fun n => Int.negSucc (Nat.add m n)) (fun n => zn n m) b) a
def zM (a b : ℤ) : ℤ :=
  Int.rec (fun m => Int.rec (fun n => Int.ofNat (Nat.mul m n)) (fun n => zn 0 (Nat.mul m (Nat.succ n))) b)
    (fun m => Int.rec (fun n => zn 0 (Nat.mul (Nat.succ m) n)) (fun n => Int.ofNat (Nat.mul (Nat.succ m) (Nat.succ n))) b) a
def zD (a b : ℤ) : ℤ :=
  Int.rec (fun m => Nat.rec 0 (fun m _ => Int.rec (fun n => Int.ofNat (Nat.div n (Nat.succ m))) (fun n => Int.negSucc (Nat.div n (Nat.succ m))) a) m) (fun _ => Int.ediv a b) b
def ab (a : ℤ) : ℤ := Int.rec (fun n => Int.ofNat n) (fun n => Int.ofNat (Nat.succ n)) a

lemma zn_eq (m n : ℕ) : zn m n = m - n := by
  rw [← Int.subNatNat_eq_coe]; unfold zn Int.subNatNat; simp only [Nat.sub_eq]; cases n - m <;> rfl
lemma z_eq (a b : ℤ) : zA a b = a + b ∧ zS a b = a - b ∧ zM a b = a * b := by
  rcases a with m | m <;> rcases b with n | n <;> refine ⟨?_, ?_, ?_⟩ <;>
    simp only [zA, zS, zM, zn_eq, Int.negSucc_eq, Int.ofNat_eq_natCast, Nat.succ_eq_add_one, Nat.add_eq, Nat.mul_eq] <;> push_cast <;> ring
lemma zA_eq (a b : ℤ) : zA a b = a + b := (z_eq a b).1
lemma zS_eq (a b : ℤ) : zS a b = a - b := (z_eq a b).2.1
lemma zM_eq (a b : ℤ) : zM a b = a * b := (z_eq a b).2.2
lemma zD_eq (a b : ℤ) : zD a b = a / b := by
  rcases b with m | m
  · cases m with
    | zero => exact (Int.ediv_zero a).symm
    | succ m => rcases a with n | n <;> rfl
  · rfl
lemma ab_eq (a : ℤ) : ab a = |a| := by
  rcases a with m | m
  · exact (abs_of_nonneg (Int.natCast_nonneg m)).symm
  · exact (abs_of_neg (Int.negSucc_lt_zero m)).symm

/-! Enclosures by polynomials of degree 1 in `t` and 2 in `s` with integer coefficients (unit `2^-32`) -/

structure TB where
  (a b c d e f r : ℤ)

def ev (t s : ℝ) (x : TB) : ℝ := x.a + x.b * s + x.c * s ^ 2 + t * (x.d + x.e * s + x.f * s ^ 2)

def Enc (t s : ℝ) (x : TB) (y : ℝ) : Prop := (|t| ≤ 1 ∧ |s| ≤ 1) ∧ |2 ^ 32 * y - ev t s x| ≤ (x.r : ℝ)

/-- Evaluate an integer to a literal before it is used. -/
def fz {α : Type} (z : ℤ) (k : ℤ → α) : α :=
  Int.rec (fun n => Nat.rec (k (Int.ofNat 0)) (fun m _ => k (Int.ofNat (Nat.succ m))) n)
    (fun n => Nat.rec (k (Int.negSucc 0)) (fun m _ => k (Int.negSucc (Nat.succ m))) n) z

lemma fz_eq {α : Type} (z : ℤ) (k : ℤ → α) : fz z k = k z := by
  rcases z with n | n <;> cases n <;> rfl

def fc {α : Type} (x : TB) (k : TB → α) : α :=
  TB.rec (fun a b c d e f r => fz a fun a => fz b fun b => fz c fun c => fz d fun d => fz e fun e => fz f fun f =>
    fz r fun r => k ⟨a, b, c, d, e, f, r⟩) x

lemma fc_eq {α : Type} (x : TB) (k : TB → α) : fc x k = k x := by cases x; simp only [fc, fz_eq]

/-- One step of the check: the evaluated value `v` encloses the same number. -/
lemma st {P : Prop} {t s y : ℝ} {x : TB} {k : TB → Bool} (H : fc x k = true) (h : Enc t s x y)
    (K : ∀ v, Enc t s v y → k v = true → P) : P := K x h (by rwa [fc_eq] at H)

def sm (k : ℤ) (x : TB) : TB := ⟨zM k x.a, zM k x.b, zM k x.c, zM k x.d, zM k x.e, zM k x.f, zM (ab k) x.r⟩
/-- Add `k` with the error `q`. -/
def ac (k q : ℤ) (x : TB) : TB := ⟨zA x.a k, x.b, x.c, x.d, x.e, x.f, zA x.r q⟩
def dv (m : ℤ) (x : TB) : TB := ⟨zD x.a m, zD x.b m, zD x.c m, zD x.d m, zD x.e m, zD x.f m, zA (zD x.r m) 7⟩
def qm (p m : ℤ) (x : TB) : TB := dv m (sm p x)
def tm (x : TB) : TB := dv 2 ⟨x.d, x.e, x.f, zM 2 x.a, zM 2 x.b, zM 2 x.c, zA (zM 2 x.r) (zA (ab x.d) (zA (ab x.e) (ab x.f)))⟩
def tz : TB := ⟨0, 0, 0, 0, 0, 0, 0⟩
instance : Add TB := ⟨fun x y => ⟨zA x.a y.a, zA x.b y.b, zA x.c y.c, zA x.d y.d, zA x.e y.e, zA x.f y.f, zA x.r y.r⟩⟩
instance : Sub TB := ⟨fun x y => x + sm (-1) y⟩

variable {t s u v : ℝ} {x y : TB}

lemma Enc.cg (h : Enc t s x u) (e : u = v) : Enc t s x v := e ▸ h

lemma Enc.add (h : Enc t s x u) (h' : Enc t s y v) : Enc t s (x + y) (u + v) := by
  refine ⟨h.1, ?_⟩; have h := h.2; have h' := h'.2; change |_ - ev t s ⟨_, _, _, _, _, _, _⟩| ≤ ((zA _ _ : ℤ) : ℝ)
  simp only [ev, zA_eq, abs_le] at *; push_cast; constructor <;> linarith

lemma Enc.sm (k : ℤ) (h : Enc t s x u) : Enc t s (sm k x) (k * u) := by
  have := mul_le_mul_of_nonneg_left h.2 (abs_nonneg (k : ℝ))
  rw [← abs_mul] at this
  refine ⟨h.1, ?_⟩; simp only [ev, Dom.sm, zM_eq, ab_eq]; push_cast; refine le_trans (le_of_eq ?_) this; congr 1; simp only [ev]; ring

lemma Enc.sub (h : Enc t s x u) (h' : Enc t s y v) : Enc t s (x - y) (u - v) := (h.add (h'.sm (-1))).cg (by push_cast; ring)

lemma Enc.ac {k q : ℤ} (h : Enc t s x u) (hk : |2 ^ 32 * v - (k : ℝ)| ≤ (q : ℝ)) : Enc t s (ac k q x) (u + v) := by
  refine ⟨h.1, ?_⟩; have h := h.2
  simp only [ev, Dom.ac, zA_eq, abs_le] at *; push_cast; constructor <;> linarith

lemma Enc.tz (h : Enc t s x u) : Enc t s tz 0 := ⟨h.1, by simp [ev, Dom.tz]⟩

lemma dq (n : ℤ) {m : ℤ} (hm : 0 < m) : |(n : ℝ) / m - ((n / m : ℤ) : ℝ)| ≤ 1 := by
  have h1 := Int.emod_nonneg n hm.ne'
  have h2 := Int.emod_lt_of_pos n hm
  have h3 : ((n % m : ℤ) : ℝ) + m * ((n / m : ℤ) : ℝ) = n := by exact_mod_cast Int.emod_add_mul_ediv n m
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have : (n : ℝ) / m - ((n / m : ℤ) : ℝ) = ((n % m : ℤ) : ℝ) / m := by field_simp; linarith
  rw [this, abs_div, abs_of_pos hm', div_le_one hm', abs_of_nonneg (by exact_mod_cast h1)]; exact_mod_cast h2.le

lemma b1 (hu : |u| ≤ 1) (hv : |v| ≤ 1) : |u * v| ≤ 1 := by
  rw [abs_mul]; exact mul_le_one₀ hu (abs_nonneg v) hv
lemma b2 (hs : |s| ≤ 1) : |s ^ 2| ≤ 1 := by rw [pow_two]; exact b1 hs hs
lemma b3 (hs : |s| ≤ 1) : |2 * s ^ 2 - 1| ≤ 1 := by
  have := (sq_le_one_iff_abs_le_one s).2 hs; exact abs_le.2 ⟨by linarith [sq_nonneg s], by linarith⟩
lemma bm (hv : |v| ≤ 1) (u : ℝ) : |u * v| ≤ |u| := by
  rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg u) hv

lemma Enc.dv {m : ℤ} (hm : 0 < m) (h : Enc t s x (m * u)) : Enc t s (dv m x) u := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  obtain ⟨⟨ht, hs⟩, h⟩ := h
  refine ⟨⟨ht, hs⟩, ?_⟩
  have h1 := dq x.a hm; have h2 := b1 (dq x.b hm) hs; have h3 := b1 (dq x.c hm) (b2 hs); have h4 := b1 ht (dq x.d hm)
  have h5 := b1 ht (b1 (dq x.e hm) hs); have h6 := b1 ht (b1 (dq x.f hm) (b2 hs)); have h7 := dq x.r hm
  have h8 : |2 ^ 32 * u - ev t s x / m| ≤ (x.r : ℝ) / m := by
    rw [le_div_iff₀ hm', ← abs_of_pos hm', ← abs_mul, abs_of_pos hm']; refine le_trans (le_of_eq ?_) h; congr 1; field_simp
  have e : ev t s x / m = x.a / m + x.b / m * s + x.c / m * s ^ 2 + t * (x.d / m + x.e / m * s + x.f / m * s ^ 2) := by simp only [ev]; ring
  rw [e] at h8; simp only [ev, Dom.dv, zD_eq, zA_eq]; push_cast; rw [abs_le] at *; constructor <;> linarith

lemma Enc.qm (p : ℤ) {m : ℤ} (hm : 0 < m) (h : Enc t s x u) : Enc t s (qm p m x) (p / m * u) := by
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  exact Enc.dv hm ((h.sm p).cg (by field_simp))

lemma Enc.tm (h : Enc t s x u) : Enc t s (tm x) (t * u) := by
  refine Enc.dv (by norm_num) ?_
  obtain ⟨⟨ht, hs⟩, h⟩ := h
  have h1 := bm (b3 ht) x.d; have h2 := bm (b1 (b3 ht) hs) x.e; have h3 := bm (b1 (b3 ht) (b2 hs)) x.f
  have h4 := (bm ht (2 ^ 32 * u - ev t s x)).trans h
  refine ⟨⟨ht, hs⟩, ?_⟩; simp only [ev, zM_eq, zA_eq, ab_eq] at *; push_cast
  rw [abs_le] at h1 h2 h3 h4 ⊢; constructor <;> linarith
end

section
/-- Product; `s^3`, `s^4`, `t^2` are replaced by their Chebyshev approximations. -/
def mul (x y : TB) : TB :=
  TB.rec (fun a b c d e f r => TB.rec (fun A B C D E F R =>
    fz (zA (zM b C) (zM c B)) fun p => fz (zM c C) fun q => fz (zM d D) fun t0 => fz (zA (zM d E) (zM e D)) fun t1 =>
    fz (zA (zA (zM d F) (zM e E)) (zM f D)) fun t2 => fz (zA (zM e F) (zM f E)) fun t3 => fz (zM f F) fun t4 =>
    fz (zA (zA (zM b F) (zM c E)) (zA (zM e C) (zM f B))) fun m => fz (zA (zM c F) (zM f C)) fun n =>
    fz (zS (zM 8 t0) t4) fun u0 => fz (zA (zM 8 t1) (zM 6 t3)) fun u1 => fz (zM 8 (zA t2 t4)) fun u2 =>
    dv 68719476736
      ⟨zA (zS (zM 16 (zM a A)) (zM 2 q)) u0, zA (zA (zM 16 (zA (zM a B) (zM b A))) (zM 12 p)) u1,
       zA (zM 16 (zA (zA (zM a C) (zM b B)) (zA (zM c A) q))) u2, zS (zM 16 (zA (zM a D) (zM d A))) (zM 2 n),
       zA (zM 16 (zA (zA (zM a E) (zM b D)) (zA (zM d B) (zM e A)))) (zM 12 m),
       zM 16 (zA (zA (zA (zM a F) (zM b E)) (zA (zM c D) (zM d C))) (zA (zA (zM e B) (zM f A)) n)),
       zA (zA (zM 4 (zA (zA (ab p) (ab m)) (ab t3))) (zM 2 (zA (zA (ab q) (ab n)) (ab t4)))) (zA (zA (zA (ab u0) (ab u1)) (ab u2))
          (zM 16 (zA (zA (zM (zA (zA (zA (ab a) (ab b)) (ab c)) (zA (zA (ab d) (ab e)) (ab f))) R)
            (zM r (zA (zA (zA (ab A) (ab B)) (ab C)) (zA (zA (ab D) (ab E)) (ab F))))) (zM r R))))⟩) y) x

instance : Mul TB := ⟨mul⟩

variable {t s u v : ℝ} {x y : TB}

lemma ev_le (ht : |t| ≤ 1) (hs : |s| ≤ 1) (x : TB) :
    |ev t s x| ≤ |(x.a : ℝ)| + |(x.b : ℝ)| + |(x.c : ℝ)| + (|(x.d : ℝ)| + |(x.e : ℝ)| + |(x.f : ℝ)|) := by
  have h1 := bm hs x.b; have h2 := bm (b2 hs) x.c; have h3 := bm ht x.d; have h4 := bm (b1 ht hs) x.e; have h5 := bm (b1 ht (b2 hs)) x.f
  have h0 := abs_le.1 (le_refl |(x.a : ℝ)|)
  simp only [ev]; rw [abs_le] at h1 h2 h3 h4 h5 ⊢; constructor <;> linarith [h0.1, h0.2]

lemma Enc.mul (h : Enc t s x u) (h' : Enc t s y v) : Enc t s (x * y) (u * v) := by
  obtain ⟨a, b, c, d, e, f, r⟩ := x
  obtain ⟨A, B, C, D, E, F, R⟩ := y
  obtain ⟨⟨ht, hs⟩, h⟩ := h
  change Enc t s (Dom.mul _ _) _
  simp only [Dom.mul, fz_eq]; refine Enc.dv (by norm_num) ⟨⟨ht, hs⟩, ?_⟩
  simp only [zA_eq, zS_eq, zM_eq, ab_eq]
  have h' := h'.2
  have nx := ev_le ht hs ⟨a, b, c, d, e, f, r⟩; have ny := ev_le ht hs ⟨A, B, C, D, E, F, R⟩
  set X := ev t s ⟨a, b, c, d, e, f, r⟩ with hX
  set Y := ev t s ⟨A, B, C, D, E, F, R⟩ with hY
  have q2 := b3 ht
  have s2 := (sq_le_one_iff_abs_le_one s).2 hs
  have q3 : |4 * s ^ 3 - 3 * s| ≤ 1 := abs_le.2 ⟨by linarith [mul_nonneg (neg_le_iff_add_nonneg.1 (abs_le.1 hs).1) (sq_nonneg (2 * s - 1))],
    by linarith [mul_nonneg (sub_nonneg.2 (abs_le.1 hs).2) (sq_nonneg (2 * s + 1))]⟩
  have q4 : |8 * s ^ 4 - 8 * s ^ 2 + 1| ≤ 1 := abs_le.2 ⟨by linarith [sq_nonneg (2 * s ^ 2 - 1)], by linarith [mul_nonneg (sq_nonneg s) (sub_nonneg.2 s2)]⟩
  have w1 := bm q3 (b * C + c * B : ℤ); have w2 := bm q4 (c * C : ℤ)
  have w3 := bm (b1 ht q3) (b * F + c * E + (e * C + f * B) : ℤ); have w4 := bm (b1 ht q4) (c * F + f * C : ℤ)
  have w5 := bm q3 (e * F + f * E : ℤ); have w6 := bm q4 (f * F : ℤ)
  have w7 := bm q2 (8 * (d * D) - f * F : ℤ); have w8 := bm (b1 q2 hs) (8 * (d * E + e * D) + 6 * (e * F + f * E) : ℤ)
  have w9 := bm (b1 q2 (b2 hs)) (8 * (d * F + e * E + f * D + f * F) : ℤ)
  have wA := bm (b1 q2 q3) (e * F + f * E : ℤ); have wB := bm (b1 q2 q4) (f * F : ℤ)
  have e1 : |X * (2 ^ 32 * v - Y)| ≤ (|(a : ℝ)| + |(b : ℝ)| + |(c : ℝ)| + (|(d : ℝ)| + |(e : ℝ)| + |(f : ℝ)|)) * R := by
    rw [abs_mul]; exact mul_le_mul nx h' (abs_nonneg _) ((abs_nonneg _).trans nx)
  have e2 : |(2 ^ 32 * u - X) * Y| ≤ r * (|(A : ℝ)| + |(B : ℝ)| + |(C : ℝ)| + (|(D : ℝ)| + |(E : ℝ)| + |(F : ℝ)|)) := by
    rw [abs_mul]; exact mul_le_mul h ny (abs_nonneg _) ((abs_nonneg _).trans h)
  have e3 : |(2 ^ 32 * u - X) * (2 ^ 32 * v - Y)| ≤ (r : ℝ) * R := by
    rw [abs_mul]; exact mul_le_mul h h' (abs_nonneg _) ((abs_nonneg _).trans h)
  push_cast at w1 w2 w3 w4 w5 w6 w7 w8 w9 wA wB ⊢
  clear nx ny h h' q2 q3 q4 ht hs
  rw [abs_le] at w1 w2 w3 w4 w5 w6 w7 w8 w9 wA wB e1 e2 e3 ⊢
  simp only [hX, hY, ev] at e1 e2 e3 ⊢; push_cast
  constructor
  · linear_combination 4 * w1.1 + 2 * w2.1 + 4 * w3.1 + 2 * w4.1 + 2 * w5.1 + w6.1 + w7.1 + w8.1 + w9.1 + 2 * wA.1 + wB.1 + 16 * e1.1 + 16 * e2.1 + 16 * e3.1
  · linear_combination 4 * w1.2 + 2 * w2.2 + 4 * w3.2 + 2 * w4.2 + 2 * w5.2 + w6.2 + w7.2 + w8.2 + w9.2 + 2 * wA.2 + wB.2 + 16 * e1.2 + 16 * e2.2 + 16 * e3.2
end

section
def Vc (α : Type) : ℕ → Type
  | 0 => Unit
  | n + 1 => α × Vc α n
/-- Symmetric matrices (upper triangular rows). -/
def Sy (α : Type) : ℕ → Type
  | 0 => Unit
  | n + 1 => (α × Vc α n) × Sy α n

section
variable {α β : Type}

def vm (f : α → β) : (n : ℕ) → Vc α n → Vc β n
  | 0, _ => ()
  | n + 1, v => (f v.1, vm f n v.2)
def mm (f : α → β) : (n : ℕ) → Sy α n → Sy β n
  | 0, _ => ()
  | n + 1, A => ((f A.1.1, vm f n A.1.2), mm f n A.2)

/-- Evaluate a function of all entries with `F`. -/
def fv (F : α → (β → Bool) → Bool) (n : ℕ) : Vc α n → (Vc β n → Bool) → Bool :=
  Nat.rec (motive := fun n => Vc α n → (Vc β n → Bool) → Bool) (fun _ k => k ()) (fun _ ih v k => F v.1 fun a => ih v.2 fun w => k (a, w)) n
def fs (F : α → (β → Bool) → Bool) (n : ℕ) : Sy α n → (Sy β n → Bool) → Bool :=
  Nat.rec (motive := fun n => Sy α n → (Sy β n → Bool) → Bool) (fun _ k => k ())
    (fun n ih v k => F v.1.1 fun a => fv F n v.1.2 fun w => ih v.2 fun B => k ((a, w), B)) n

variable {F : α → (β → Bool) → Bool} {f : α → β}
lemma fv_eq (hF : ∀ x k, F x k = k (f x)) : ∀ n v (k : _ → _), fv F n v k = k (vm f n v)
  | 0, _, _ => rfl
  | n + 1, v, k => (hF _ _).trans (fv_eq hF n _ _)
lemma fs_eq (hF : ∀ x k, F x k = k (f x)) : ∀ n v k, fs F n v k = k (mm f n v)
  | 0, _, _ => rfl
  | n + 1, v, k => ((hF _ _).trans (fv_eq hF n _ _)).trans (fs_eq hF n _ _)
end

def dot : (n : ℕ) → Vc ℝ n → Vc ℝ n → ℝ
  | 0, _, _ => 0
  | n + 1, v, w => v.1 * w.1 + dot n v.2 w.2
def QF : (n : ℕ) → Sy ℝ n → Vc ℝ n → ℝ
  | 0, _, _ => 0
  | n + 1, A, v => A.1.1 * v.1 ^ 2 + 2 * v.1 * dot n A.1.2 v.2 + QF n A.2 v.2

def ew (a b : ℤ) (n : ℕ) : Vc ℤ n → Vc ℤ n → (Vc ℤ n → Bool) → Bool :=
  Nat.rec (motive := fun n => Vc ℤ n → Vc ℤ n → (Vc ℤ n → Bool) → Bool) (fun _ _ k => k ())
    (fun _ ih v w k => fz (zS (zM a v.1) (zM b w.1)) fun x => ih v.2 w.2 fun u => k (x, u)) n
/-- Elimination without division, `a C - b b^T`. -/
def es (a : ℤ) (n : ℕ) : Vc ℤ n → Sy ℤ n → (Sy ℤ n → Bool) → Bool :=
  Nat.rec (motive := fun n => Vc ℤ n → Sy ℤ n → (Sy ℤ n → Bool) → Bool) (fun _ _ k => k ())
    (fun n ih b C k => fz (zS (zM a C.1.1) (zM b.1 b.1)) fun x => ew a b.1 n C.1.2 b.2 fun u => ih b.2 C.2 fun D => k ((x, u), D)) n
def psd (n : ℕ) : Sy ℤ n → Bool :=
  Nat.rec (motive := fun n => Sy ℤ n → Bool) (fun _ => true)
    (fun n ih M => and (Int.rec (fun k => Nat.blt 0 k) (fun _ => false) M.1.1) (es M.1.1 n M.1.2 M.2 ih)) n

lemma ew_s {a b : ℤ} {n : ℕ} {v w : Vc ℤ (n + 1)} {k : Vc ℤ (n + 1) → Bool} :
    ew a b (n + 1) v w k = ew a b n v.2 w.2 fun u => k (zS (zM a v.1) (zM b w.1), u) := fz_eq _ fun x => ew a b n v.2 w.2 fun u => k (x, u)
lemma es_s {a : ℤ} {n : ℕ} {b : Vc ℤ (n + 1)} {C : Sy ℤ (n + 1)} {k : Sy ℤ (n + 1) → Bool} :
    es a (n + 1) b C k = ew a b.1 n C.1.2 b.2 fun u => es a n b.2 C.2 fun D => k ((zS (zM a C.1.1) (zM b.1 b.1), u), D) :=
  fz_eq _ fun x => ew a b.1 n C.1.2 b.2 fun u => es a n b.2 C.2 fun D => k ((x, u), D)

def ic (z : ℤ) : ℝ := z

lemma ew_ok (a b : ℤ) : ∀ (n : ℕ) (v w : Vc ℤ n) (k : Vc ℤ n → Bool), ew a b n v w k = true →
    ∃ u, k u = true ∧ ∀ x, dot n (vm ic n u) x = a * dot n (vm ic n v) x - b * dot n (vm ic n w) x
  | 0, _, _, _, H => ⟨(), H, fun _ => by simp [dot]⟩
  | n + 1, v, w, k, H => by
    obtain ⟨u, hu, e⟩ := ew_ok a b n v.2 w.2 _ (ew_s.symm.trans H)
    refine ⟨_, hu, fun x => ?_⟩
    simp only [dot, vm, e, ic, zS_eq, zM_eq]; push_cast; ring

lemma es_ok (a : ℤ) : ∀ (n : ℕ) (b : Vc ℤ n) (C : Sy ℤ n) (k : Sy ℤ n → Bool), es a n b C k = true →
    ∃ D, k D = true ∧ ∀ x, QF n (mm ic n D) x = a * QF n (mm ic n C) x - dot n (vm ic n b) x ^ 2
  | 0, _, _, _, H => ⟨(), H, fun _ => by simp [QF, dot]⟩
  | n + 1, b, C, k, H => by
    obtain ⟨u, H, e⟩ := ew_ok a b.1 n _ _ _ (es_s.symm.trans H)
    obtain ⟨D, H, e'⟩ := es_ok a n _ _ _ H
    refine ⟨_, H, fun x => ?_⟩
    simp only [QF, mm, dot, vm, e, e', ic, zS_eq, zM_eq]; push_cast; ring

lemma psd_ok : ∀ (n : ℕ) (M : Sy ℤ n), psd n M = true → ∀ x, 0 ≤ QF n (mm ic n M) x
  | 0, _, _, _ => le_refl _
  | n + 1, ((a, b), C), H, x => by
    change and (Int.rec (fun k => Nat.blt 0 k) (fun _ => false) a) (es a n b C (psd n)) = true at H
    rw [Bool.and_eq_true] at H
    have ha : 0 < a := by rcases a with k | k <;> simp at H ⊢; exact H.1
    obtain ⟨D, H, e⟩ := es_ok a n b C _ H.2
    have h := psd_ok n D H x.2
    have ha' : (0 : ℝ) < a := by exact_mod_cast ha
    refine nonneg_of_mul_nonneg_right (a := (a : ℝ)) ?_ ha'
    rw [e] at h; simp only [QF, mm]; simp only [ic]
    linarith [sq_nonneg (a * x.1 + dot n (vm ic n b) x.2)]

def EV (t s : ℝ) : (n : ℕ) → Vc TB n → Vc ℝ n → Prop
  | 0, _, _ => True
  | n + 1, v, w => Enc t s v.1 w.1 ∧ EV t s n v.2 w.2
def ES (t s : ℝ) : (n : ℕ) → Sy TB n → Sy ℝ n → Prop
  | 0, _, _ => True
  | n + 1, A, R => (Enc t s A.1.1 R.1.1 ∧ EV t s n A.1.2 R.1.2) ∧ ES t s n A.2 R.2

def rs : (n : ℕ) → Vc TB n → ℤ
  | 0, _ => 0
  | n + 1, v => zA v.1.r (rs n v.2)
def vo : (n : ℕ) → Vc ℤ n
  | 0 => ()
  | n + 1 => (0, vo n)
def ra : (n : ℕ) → Vc ℤ n → Vc TB n → Vc ℤ n
  | 0, _, _ => ()
  | n + 1, c, v => (zA c.1 v.1.r, ra n c.2 v.2)
/-- Subtract the row sums of the radii from the diagonal. -/
def sd : (n : ℕ) → Vc ℤ n → Sy TB n → Sy TB n
  | 0, _, _ => ()
  | n + 1, c, A => ((ac (zM (-1) (zA c.1 (zA A.1.1.r (rs n A.1.2)))) 0 A.1.1, A.1.2), sd n (ra n c.2 A.1.2) A.2)

def wq : (n : ℕ) → Vc ℤ n → Vc ℝ n → ℝ
  | 0, _, _ => 0
  | n + 1, c, v => c.1 * v.1 ^ 2 + wq n c.2 v.2

lemma wq_vo : ∀ n v, wq n (vo n) v = 0
  | 0, _ => rfl
  | n + 1, v => by simp [wq, vo, wq_vo n]

variable {t s : ℝ}

lemma row_le (a : ℝ) : ∀ (n : ℕ) (c : Vc ℤ n) (X : Vc TB n) (R x : Vc ℝ n), EV t s n X R →
    2 * a * dot n (vm (ev t s) n X) x - rs n X * a ^ 2 - wq n (ra n c X) x ≤ 2 ^ 32 * (2 * a * dot n R x) - wq n c x
  | 0, _, _, _, _, _ => by simp [dot, rs, wq]
  | n + 1, c, X, R, x, h => by
    have ih := row_le a n c.2 X.2 R.2 x.2 h.2
    have h1 := abs_le.1 h.1.2
    simp only [dot, vm, wq, ra, rs, zA_eq]; push_cast
    linarith [mul_nonneg (neg_le_iff_add_nonneg'.1 h1.1) (sq_nonneg (a + x.1)), mul_nonneg (sub_nonneg.2 h1.2) (sq_nonneg (a - x.1))]

lemma sd_le : ∀ (n : ℕ) (c : Vc ℤ n) (A : Sy TB n) (R : Sy ℝ n) (x : Vc ℝ n), ES t s n A R →
    QF n (mm (ev t s) n (sd n c A)) x ≤ 2 ^ 32 * QF n R x - wq n c x
  | 0, _, _, _, _, _ => by simp [QF, wq]
  | n + 1, c, A, R, x, h => by
    have ih := sd_le n (ra n c.2 A.1.2) A.2 R.2 x.2 h.2
    have h2 := row_le x.1 n c.2 A.1.2 R.1.2 x.2 h.1.2
    have e : ev t s (ac (zM (-1) (zA c.1 (zA A.1.1.r (rs n A.1.2)))) 0 A.1.1) = ev t s A.1.1 - (c.1 + (A.1.1.r + rs n A.1.2)) := by
      simp only [ev, ac, zM_eq, zA_eq]; push_cast; ring
    simp only [QF, mm, sd, wq, e]
    linarith [mul_nonneg (neg_le_iff_add_nonneg'.1 (abs_le.1 h.1.1.2).1) (sq_nonneg x.1)]

/-! The hull of the parameter square: eight vertices -/

def vt (f : ℤ → ℤ → ℤ) (g : ℤ → ℤ → ℤ → ℤ) (x : TB) : ℤ := g (f x.a x.d) (f x.b x.e) (f x.c x.f)
def ck (n : ℕ) (B : Sy TB n) (f : ℤ → ℤ → ℤ) (g : ℤ → ℤ → ℤ → ℤ) : Bool := fs (fun x => fz (vt f g x)) n B (psd n)
def ck4 (n : ℕ) (B : Sy TB n) (f : ℤ → ℤ → ℤ) : Bool :=
  and (ck n B f fun a b c => zA (zA a b) c) (and (ck n B f fun a b c => zA (zS a b) c)
    (and (ck n B f fun a b _ => zA (zM 2 a) b) (ck n B f fun a b _ => zS (zM 2 a) b)))
/-- Positivity test of a symmetric matrix of enclosures. -/
def pos (n : ℕ) (A : Sy TB n) : Bool := fs fc n (sd n (vo n) A) fun B => and (ck4 n B zA) (ck4 n B zS)

lemma dot_lin (a b : ℝ) (f g : TB → ℝ) : ∀ (n : ℕ) (B : Vc TB n) (x : Vc ℝ n),
    dot n (vm (fun y => a * f y + b * g y) n B) x = a * dot n (vm f n B) x + b * dot n (vm g n B) x
  | 0, _, _ => by simp [dot]
  | n + 1, B, x => by simp only [dot, vm, dot_lin a b f g n]; ring
lemma QF_lin (a b : ℝ) (f g : TB → ℝ) : ∀ (n : ℕ) (B : Sy TB n) (x : Vc ℝ n),
    QF n (mm (fun y => a * f y + b * g y) n B) x = a * QF n (mm f n B) x + b * QF n (mm g n B) x
  | 0, _, _ => by simp [QF]
  | n + 1, B, x => by simp only [QF, mm, dot_lin a b f g n, QF_lin a b f g n]; ring
lemma vm_vm {α β γ : Type} (g : β → γ) (f : α → β) : ∀ (n : ℕ) (B : Vc α n), vm g n (vm f n B) = vm (fun y => g (f y)) n B
  | 0, _ => rfl
  | n + 1, B => congrArg (Prod.mk _) (vm_vm g f n B.2)
lemma mm_mm {α β γ : Type} (g : β → γ) (f : α → β) : ∀ (n : ℕ) (B : Sy α n), mm g n (mm f n B) = mm (fun y => g (f y)) n B
  | 0, _ => rfl
  | n + 1, B => congrArg₂ Prod.mk (congrArg (Prod.mk _) (vm_vm g f n B.1.2)) (mm_mm g f n B.2)

variable {n : ℕ} {B : Sy TB n} {x : Vc ℝ n}

lemma ck_ok {f : ℤ → ℤ → ℤ} {g : ℤ → ℤ → ℤ → ℤ} (h : ck n B f g = true) (x : Vc ℝ n) : 0 ≤ QF n (mm (fun y => ic (vt f g y)) n B) x := by
  rw [ck, fs_eq (f := vt f g) (fun _ _ => fz_eq _ _)] at h; have := psd_ok n _ h x; rwa [mm_mm] at this

lemma comb3 {f g k F : TB → ℝ} {a b c : ℝ} (hf : 0 ≤ QF n (mm f n B) x) (hg : 0 ≤ QF n (mm g n B) x)
    (hk : 0 ≤ QF n (mm k n B) x) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (h : ∀ y, F y = a * f y + 1 * (b * g y + c * k y)) : 0 ≤ QF n (mm F n B) x := by
  rw [funext h, QF_lin, QF_lin]; positivity

lemma ck4_ok {f : ℤ → ℤ → ℤ} (h : ck4 n B f = true) (hs : |s| ≤ 1) (x : Vc ℝ n) :
    0 ≤ QF n (mm (fun y => ((f y.a y.d : ℤ) : ℝ) + ((f y.b y.e : ℤ) : ℝ) * s + ((f y.c y.f : ℤ) : ℝ) * s ^ 2) n B) x := by
  simp only [ck4, Bool.and_eq_true] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨s1, s2⟩ := abs_le.1 hs
  rcases le_total 0 s with h0 | h0
  · refine comb3 (ck_ok h1 x) (ck_ok h3 x) (ck_ok h4 x) (sq_nonneg s) (b := (1 - s) * (1 + 3 * s) / 4) (c := (1 - s) ^ 2 / 4)
      (div_nonneg (mul_nonneg (by linarith) (by linarith)) (by norm_num)) (by positivity) fun y => ?_
    simp only [ic, vt, zA_eq, zS_eq, zM_eq]; push_cast; ring
  · refine comb3 (ck_ok h2 x) (ck_ok h4 x) (ck_ok h3 x) (sq_nonneg s) (b := (1 + s) * (1 - 3 * s) / 4) (c := (1 + s) ^ 2 / 4)
      (div_nonneg (mul_nonneg (by linarith) (by linarith)) (by norm_num)) (by positivity) fun y => ?_
    simp only [ic, vt, zA_eq, zS_eq, zM_eq]; push_cast; ring

lemma pos_ok {A : Sy TB n} {R : Sy ℝ n} (ht : |t| ≤ 1) (hs : |s| ≤ 1) (H : pos n A = true) (h : ES t s n A R) (x : Vc ℝ n) : 0 ≤ QF n R x := by
  rw [pos, fs_eq (f := fun x => x) (fun x k => fc_eq x k), Bool.and_eq_true] at H
  have h1 := sd_le n (vo n) A R x h
  rw [wq_vo, sub_zero] at h1
  have a1 := ck4_ok H.1 hs x; have a2 := ck4_ok H.2 hs x
  rw [mm_mm] at a1 a2
  obtain ⟨t1, t2⟩ := abs_le.1 ht
  have h2 : 0 ≤ QF n (mm (ev t s) n (sd n (vo n) A)) x := by
    refine comb3 a1 a2 a2 (a := (1 + t) / 2) (b := (1 - t) / 2) (c := 0) (by linarith) (by linarith) le_rfl fun y => ?_
    simp only [ev, zA_eq, zS_eq]; push_cast; ring
  linarith
end

def hor (l : List ℤ) : (TB → Bool) → Bool :=
  List.rec (fun k => k tz) (fun c _ ih k => ih fun a => fc (ac (zD (zM c 4294967296) 100000000000) 1 (tm a)) k) l

/-- Unknown `i` of the branch in the field cell `j`. -/
def zi (j i : ℕ) (k : TB → Bool) : Bool :=
  hor (cen j i) fun a => fc (ac 0 (rad j i * 4294967296 / 100000000000 + 1) a) k

/-- Functions of `t` alone. -/
structure FL where
  (a1 ab a3 b0 a0 m0 a2 m2 l0 l2 l1 l3 f0 fg gp e0 eg e2 w0 w2 w1 w3 c0 c2 hs : TB)

def fld (j : ℕ) (k : FL → Bool) : Bool :=
  fc ⟨((cellL.getD j (0, 0)).1 + (cellL.getD j (0, 0)).2) * 4294967296 / 20000, 0, 0,
    ((cellL.getD j (0, 0)).2 - (cellL.getD j (0, 0)).1) * 4294967296 / 20000, 0, 0, 2⟩ fun h =>
  zi j 0 fun z0 => zi j 1 fun z1 => zi j 2 fun z2 => zi j 3 fun z3 => zi j 4 fun z4 => zi j 5 fun z5 =>
  zi j 6 fun z6 => zi j 7 fun z7 => zi j 8 fun z8 => zi j 9 fun z9 => zi j 10 fun zA => zi j 11 fun zB =>
  fc (h * h) fun h2 => fc (h2 * h) fun h3 => fc (h2 * h2) fun h4 =>
  fc (z9 * z3 + zA * z2 + zB * z1) fun q4 => fc (zA * z3 + zB * z2) fun q5 => fc (zB * z3) fun q6 =>
  fc (z9 * z7 + zA * z6 + zB * z5) fun r4 => fc (zA * z7 + zB * z6) fun r5 => fc (zB * z7) fun r6 =>
  fc (z3 * z3) fun z33 => fc (z3 * z6) fun z36 => fc (z2 * z7) fun z27 => fc (z7 * z7) fun z77 => fc (h2 * z77) fun y77 =>
  fc (sm 2 (z5 * z7) + z6 * z6) fun p1 => fc (z6 * z7) fun p2 =>
  fc (sm 2 (z1 * z3) + z2 * z2 + h2 * p1 + sm 2 (z0 * z7 + z1 * z6 + z2 * z5 + z3 * z4)) fun u4 =>
  fc (sm 2 (z2 * z3) + h2 * sm 2 p2 + sm 2 (z1 * z7 + z2 * z6 + z3 * z5)) fun u5 =>
  fc (z33 + y77 + sm 2 (z27 + z36)) fun u6 => fc (sm 2 (z3 * z7)) fun u7 =>
  fc (u5 + qm 2 3 (h2 * u7)) fun v5 => fc (u4 + qm 2 3 (h2 * u6)) fun v4 =>
  fc (y77 + sm 2 z27) fun p3 =>
  fc (z8 * u6 + z9 * v5 + zA * v4 + ⟨9603838834, 0, 0, 0, 0, 0, 1⟩ * p3 - (z33 + sm 2 z36)) fun t2 =>
  fc (z9 * u7 + zA * u6 + zB * v5) fun p4 => fc (h2 * p4) fun t4 => fc (zB * u7) fun p5 => fc (h4 * p5) fun t6 =>
  fc (h * z1) fun a1 => fc (h2 * z2) fun a2 => fc (h3 * z3) fun a3 => fc (h * z4) fun b0 => fc (z0 + h2 * z5) fun m0 =>
  fc (a1 + h3 * z6) fun ab => fc (a2 + h4 * z7) fun m2 => fc (h * z9) fun l1 => fc (h2 * zA) fun l2 => fc (h3 * zB) fun l3 =>
  fc (h2 * q5) fun gp => fc (h4 * r6) fun f2 => fc (h3 * q6) fun e2 => fc (h * q4 + qm 2 3 e2) fun e0 =>
  fc (sm 64 (h2 * r4 + qm 2 3 f2)) fun f0 => fc (sm 64 (gp + f2)) fun fg => fc (sm 64 gp) fun gp =>
  fc (sm 64 (e0 + h3 * r5)) fun eg => fc (sm 64 e0) fun e0 => fc (sm 64 e2) fun e2 =>
  fc (h * v4) fun w0 => fc (h3 * u6) fun w2 => fc (h2 * v5) fun w1 => fc (h4 * u7) fun w3 =>
  fc (sm 4096 (qm 15 8 (t2 + qm 2 3 t4 + qm 19 45 t6) + t4 + qm 2 3 t6)) fun c0 => fc (sm 4096 t6) fun c2 => fc (qm 1 64 h3) fun hs =>
  k ⟨a1, ab, a3, b0, z0, m0, a2, m2, z8, l2, l1, l3, f0, fg, gp, e0, eg, e2, w0, w2, w1, w3, c0, c2, hs⟩

/-- Sine of the angle between the middle and the edge `a` of a cell, rounded up. -/
def edg (X Y Z a : ℤ) : ℤ := ab (X * (128 * a) - Y * (4096 - a * a)) * 4294967296 / (Z * (4096 + a * a)) + 1

/-- Enclosures of `(c, s)` in the cell with the edges `a`, `b`. -/
def dir (a b : ℤ) (k : TB → TB → Bool) : Bool :=
  fz (a + b) fun q => fz (16384 - q * q) fun X => fz (256 * q) fun Y => fz (16384 + q * q) fun Z =>
  fz (edg X Y Z a) fun u1 => fz (edg X Y Z b) fun u2 => fz (if u1 ≤ u2 then u2 else u1) fun u => fz (u * u) fun w =>
  fz (36893488147419103232 - w) fun m => decide (u < 4294967296) &&
  fc ⟨4294967296, 0, -(w / 8589934592), 0, 0, 0, w * w * 4294967296 / (2 * (m * m)) + 2⟩ fun C =>
  fc (qm X Z C - qm Y Z ⟨0, u, 0, 0, 0, 0, 0⟩) fun c => fc (qm Y Z C + qm X Z ⟨0, u, 0, 0, 0, 0, 0⟩) fun s => k c s

/-- Functions of `t` and the direction. -/
structure AX where
  (c s c2 cs P0 P1 M0 M1 lp lm G0 G1 H0 H1 vE vO Cc hw : TB)

def axs (F : FL) (c s : TB) (k : AX → Bool) : Bool :=
  fc (c * c) fun c2 => fc (c * s) fun cs => fc (F.a3 * c2) fun x => fc (F.ab + x) fun y => fc (F.a1 + x) fun x =>
  fc (F.b0 + c2 * y) fun P0 => fc (cs * x) fun P1 =>
  fc (F.m0 + F.m2 * c2) fun x => fc (F.a0 + F.a2 * c2) fun y => fc (c * x) fun M0 => fc (s * y) fun M1 =>
  fc (F.l0 + F.l2 * c2) fun lp => fc (F.l1 + F.l3 * c2) fun x => fc (c * x) fun lm =>
  fc (F.f0 + F.fg * c2) fun G0 => fc (F.gp * cs) fun G1 =>
  fc (F.e2 * c2) fun y => fc (F.eg + y) fun x => fc (F.e0 + y) fun y => fc (c * x) fun H0 => fc (s * y) fun H1 =>
  fc (F.w0 + F.w2 * c2) fun vE => fc (F.w1 + F.w3 * c2) fun x => fc (c * x) fun vO => fc (F.c0 + F.c2 * c2) fun Cc =>
  fc (ac 95443717 1 (c2 * c2 - qm 2 3 c2)) fun x => fc (F.hs * x) fun hw =>
  k ⟨c, s, c2, cs, P0, P1, M0, M1, lp, lm, G0, G1, H0, H1, vE, vO, Cc, hw⟩

/-- Bound of the cubic terms. -/
def bdi (de m1 m2 n2 : ℤ) : ℤ := (ab m1 + ab m2 + ab n2) * de * 4294967296 / 10240000 + 1

/-- Positivity of the two matrices; multipliers in units of `1/1024`. -/
def ent (A : AX) (U : Fin 10 → ℤ) (de m1 m2 m5 n2 n5 : ℤ) : Bool :=
  fc (ac (m2 * 4194304) 0 (qm m1 1024 A.c)) fun k1 => fc (qm m1 1024 A.s) fun k2 =>
  fc (ac (-bdi de m1 m2 n2) 0 (A.lp + qm m5 1024 A.hw)) fun ba => fc (ac (-4299161600) 0 ba) fun ap =>
  fc (ac (-9603838834) 1 ba) fun am => fc (ac 9603838834 1 ba) fun a5 => fc (A.lm + qm n5 1024 A.hw) fun ax =>
  fc (k1 * A.M0 + qm n2 1024 A.P0) fun A0 => fc (k1 * A.M1 + qm n2 1024 A.P1) fun A1 => fc (k2 * A.M0) fun B0 => fc (k2 * A.M1) fun B1 =>
  fc (A.H0 + (qm m5 1024 A.M0 + qm n5 1024 A.P0)) fun o0 => fc (A.H1 + (qm m5 1024 A.M1 + qm n5 1024 A.P1)) fun o1 =>
  fs fc 8
    ((sm 16 ap, tz, sm 4 ax, tz, sm 32 (ax + (k1 * A.P0 + qm n2 1024 A.M0) + qm (U 0) 1024 A.c), sm 16 (k2 * A.P0), sm 64 (qm (-U 0) 1024 A.s),
        sm 8 (A.G0 + (qm m5 1024 A.P0 + qm n5 1024 A.M0)), ()),
      (sm 16 ap, tz, sm 4 ax, sm 32 (k1 * A.P1 + qm n2 1024 A.M1 + qm (U 0) 1024 A.s), sm 16 (ax + k2 * A.P1), sm 64 (qm (U 0) 1024 A.c),
        sm 8 (A.G1 + (qm m5 1024 A.P1 + qm n5 1024 A.M1)), ()),
      (a5, tz, sm 8 (am + A0), sm 4 B0, tz, sm 2 o0, ()), (a5, sm 8 A1, sm 4 (am + B1), tz, sm 2 o1, ()),
      (sm 64 (ac ((U 4 + U 5 + U 6) * 4194304) 0 (am + sm 2 A0 + qm (U 1 + U 2 + U 3 + U 7 + U 8 + U 9) 1024 A.c2)),
        sm 32 (A1 + B0 + qm (2 * U 1 + U 2 + U 8) 2048 A.cs), sm 128 (qm (-U 8) 2048 A.cs), sm 16 (o0 + sm 32 (k1 * A.vE + qm n2 1024 A.vO)), ()),
      (sm 16 (ac ((U 1 + U 5) * 4194304) 0 (am + sm 2 B1 + qm (U 7 - U 1) 1024 A.c2)), sm 64 (qm (U 8) 2048 A.c2), sm 8 (o1 + sm 32 (k2 * A.vE)), ()),
      (sm 256 (ac (U 6 * 4194304) 0 (qm (U 9) 1024 A.c2)), tz, ()), (sm 4 (A.Cc + sm 64 (qm m5 1024 A.vE + qm n5 1024 A.vO)), ()), ()) (pos 8) &&
  fs fc 4
    ((sm 4 ap, sm 2 ax, sm 8 ax, sm 16 (ac (U 0 * 4194304) 0 tz), ()), (a5, sm 4 am, tz, ()),
      (sm 16 (ac (U 5 * 4194304) 0 (am + qm (U 7) 1024 A.c2)), sm 32 (qm (U 8) 2048 A.c), ()), (sm 64 (ac (U 6 * 4194304) 0 (qm (U 9) 1024 A.c2)), ()), ()) (pos 4)

/-- Direction cells: right edge, five local multipliers. -/
abbrev DC := ℤ × ℤ × ℤ × ℤ × ℤ × ℤ

def cel (F : FL) (U : Fin 10 → ℤ) (de a : ℤ) (x : DC) : Bool :=
  fz x.2.1 fun m1 => fz x.2.2.1 fun m2 => fz x.2.2.2.1 fun m5 => fz x.2.2.2.2.1 fun n2 => fz x.2.2.2.2.2 fun n5 =>
  dir a x.1 fun c s => axs F c s fun A => ent A U de m1 m2 m5 n2 n5

def lop (F : FL) (U : Fin 10 → ℤ) (de : ℤ) : ℤ → List DC → Bool
  | _, [] => true
  | a, x :: L => cel F U de a x && lop F U de x.1 L

def msh : ℤ → List DC → Bool
  | a, [] => decide (a = 64)
  | a, x :: L => decide (a < x.1) && (decide (x.1 ≤ 64) && msh x.1 L)

def glo (U : Fin 10 → ℤ) : Bool :=
  let L := 4 * U 2 + 2 * U 3 + 10 * U 4 + 30 * U 6 + 4 * U 7 + 10 * U 8 + 10 * U 9
  let X := (6 * U 1 + 15 * U 5 + 3 * U 7 + L + 4 * U 3) * 1024 + 5 * (U 0 * U 0)
  let Y := (4 * U 1 + 5 * U 5 + U 7) * 1024
  let Z := (2 * U 1 + 5 * U 5 + U 7 - U 2) * 1024
  decide (4 * U 1 + 10 * U 5 + 2 * U 7 ≤ 0 ∧ (8 * U 1 + 20 * U 5 + 4 * U 7 + L) * 1024 + 5 * (U 0 * U 0) ≤ 0 ∧ X ≤ 0 ∧ Y ≤ 0 ∧ Z * Z ≤ X * Y)

/-- The check of the field cell `j` with the data `d`. -/
def chk (j : ℕ) (d : List ℤ × List DC) : Bool :=
  msh 0 d.2 && (glo (fun i => d.1.getD i 0) && fld j fun F => lop F (fun i => d.1.getD i 0) (deL.getD j 0) 0 d.2)

section
variable {t s u : ℝ} {x : TB} {z : Fin 12 → ℝ} {j : ℕ} {P : Prop}

lemma Enc.two (h : Enc t s x u) : Enc t s (Dom.sm 2 x) (2 * u) := (h.sm 2).cg (by norm_num)
lemma Enc.tt (h : Enc t s x u) : Enc t s (Dom.qm 2 3 x) (2 / 3 * u) := (h.qm 2 (by norm_num)).cg (by norm_num)
lemma Enc.sf (h : Enc t s x u) : Enc t s (Dom.sm 64 x) (64 * u) := (h.sm 64).cg (by norm_num)

lemma hor_ok (ht : |t| ≤ 1) (hs : |s| ≤ 1) : ∀ (l : List ℤ) (k : TB → Bool), hor l k = true →
    (∀ v, Enc t s v (pev l t / 10 ^ 11) → k v = true → P) → P
  | [], k, H, K => K Dom.tz ⟨⟨ht, hs⟩, by simp [ev, Dom.tz, pev]⟩ H
  | c :: l, k, H, K => hor_ok ht hs l _ H fun a ha H => st H ((ha.tm.ac (v := c / 10 ^ 11) (by
      have := dq (c * 4294967296) (m := 100000000000) (by norm_num)
      rw [zD_eq, zM_eq]; push_cast at this ⊢; convert this using 2; ring)).cg (by rw [show pev (c :: l) t = c + t * pev l t from rfl]; ring)) K

lemma zi_ok {k : TB → Bool} (ht : |t| ≤ 1) (hs : |s| ≤ 1) (hz : Near j t z) (i : Fin 12) (H : zi j i.val k = true)
    (K : ∀ v, Enc t s v (z i) → k v = true → P) : P :=
  hor_ok ht hs _ _ H fun a ha H => st H ((ha.ac (v := z i - pev (cen j i.val) t / 10 ^ 11) (by
      have h1 := (abs_le.1 (dq (rad j i.val * 4294967296) (m := 100000000000) (by norm_num))).2
      have h2 := abs_le.1 (hz i)
      push_cast at h1 ⊢; rw [abs_le]; constructor <;> linarith [h2.1, h2.2])).cg (by ring)) K

lemma s5e : |2 ^ 32 * Real.sqrt 5 - ((9603838834 : ℤ) : ℝ)| ≤ ((1 : ℤ) : ℝ) := by
  have h1 : (9603838834 / 2 ^ 32 : ℝ) ≤ Real.sqrt 5 := Real.le_sqrt_of_sq_le (by norm_num)
  have h2 : Real.sqrt 5 ≤ (9603838835 / 2 ^ 32 : ℝ) := Real.sqrt_le_iff.2 (by norm_num)
  rw [abs_le]; push_cast; constructor <;> linarith

structure FL.Ok (F : FL) (t s h : ℝ) (z : Fin 12 → ℝ) : Prop where
  a1 : Enc t s F.a1 (h * z 1)
  ab : Enc t s F.ab (h * z 1 + h ^ 3 * z 6)
  a3 : Enc t s F.a3 (h ^ 3 * z 3)
  b0 : Enc t s F.b0 (h * z 4)
  a0 : Enc t s F.a0 (z 0)
  m0 : Enc t s F.m0 (z 0 + h ^ 2 * z 5)
  a2 : Enc t s F.a2 (h ^ 2 * z 2)
  m2 : Enc t s F.m2 (h ^ 2 * z 2 + h ^ 4 * z 7)
  l0 : Enc t s F.l0 (z 8)
  l2 : Enc t s F.l2 (h ^ 2 * z 10)
  l1 : Enc t s F.l1 (h * z 9)
  l3 : Enc t s F.l3 (h ^ 3 * z 11)
  f0 : Enc t s F.f0 (64 * (h ^ 2 * r4 z + 2 / 3 * (h ^ 4 * r6 z)))
  fg : Enc t s F.fg (64 * (h ^ 2 * q5 z + h ^ 4 * r6 z))
  gp : Enc t s F.gp (64 * (h ^ 2 * q5 z))
  e0 : Enc t s F.e0 (64 * (h * LowB.q4 z + 2 / 3 * (h ^ 3 * q6 z)))
  eg : Enc t s F.eg (64 * (h * LowB.q4 z + 2 / 3 * (h ^ 3 * q6 z) + h ^ 3 * r5 z))
  e2 : Enc t s F.e2 (64 * (h ^ 3 * q6 z))
  w0 : Enc t s F.w0 (h * (u4 h z + 2 / 3 * (h ^ 2 * u6 h z)))
  w2 : Enc t s F.w2 (h ^ 3 * u6 h z)
  w1 : Enc t s F.w1 (h ^ 2 * (u5 h z + 2 / 3 * (h ^ 2 * u7 z)))
  w3 : Enc t s F.w3 (h ^ 4 * u7 z)
  c0 : Enc t s F.c0 (4096 * (15 / 8 * (t2 h z + 2 / 3 * t4 h z + 19 / 45 * t6 h z) + t4 h z + 2 / 3 * t6 h z))
  c2 : Enc t s F.c2 (4096 * t6 h z)
  hs : Enc t s F.hs (1 / 64 * h ^ 3)

lemma fld_ok {k : FL → Bool} (ht : |t| ≤ 1) (hs : |s| ≤ 1) (hz : Near j t z) (H : fld j k = true)
    (K : ∀ F : FL, F.Ok t s (hh j t) z → k F = true → P) : P := by
  obtain ⟨h, eh⟩ : ∃ h, h = hh j t := ⟨_, rfl⟩
  rw [← eh] at K
  refine st H (y := h) ⟨⟨ht, hs⟩, ?_⟩ fun _ e H => ?_
  · have h1 := dq (((cellL.getD j (0, 0)).1 + (cellL.getD j (0, 0)).2) * 4294967296) (m := 20000) (by norm_num)
    have h2 := b1 ht (dq (((cellL.getD j (0, 0)).2 - (cellL.getD j (0, 0)).1) * 4294967296) (m := 20000) (by norm_num))
    simp only [ev, eh, hh]; push_cast at h1 h2 ⊢; rw [abs_le] at *; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have zi (i : Fin 12) {k} := @zi_ok t s z j P k ht hs hz i
  refine zi 0 H fun _ E0 H => zi 1 H fun _ E1 H => zi 2 H fun _ E2 H => zi 3 H fun _ E3 H => zi 4 H fun _ E4 H => zi 5 H fun _ E5 H => ?_
  refine zi 6 H fun _ E6 H => zi 7 H fun _ E7 H => zi 8 H fun _ E8 H => zi 9 H fun _ E9 H => zi 10 H fun _ EA H => zi 11 H fun _ EB H =>
  st H ((e.mul e).cg (v := h ^ 2) (by ring)) fun _ h2 H => st H ((h2.mul e).cg (v := h ^ 3) (by ring)) fun _ h3 H =>
  st H ((h2.mul h2).cg (v := h ^ 4) (by ring)) fun _ h4 H =>
  st H (((E9.mul E3).add (EA.mul E2)).add (EB.mul E1)) fun _ (Q4 : Enc t s _ (LowB.q4 z)) H =>
  st H ((EA.mul E3).add (EB.mul E2)) fun _ (Q5 : Enc t s _ (q5 z)) H => st H (EB.mul E3) fun _ (Q6 : Enc t s _ (q6 z)) H => ?_
  refine st H (((E9.mul E7).add (EA.mul E6)).add (EB.mul E5)) fun _ (R4 : Enc t s _ (r4 z)) H =>
  st H ((EA.mul E7).add (EB.mul E6)) fun _ (R5 : Enc t s _ (r5 z)) H => st H (EB.mul E7) fun _ (R6 : Enc t s _ (r6 z)) H => ?_
  refine st H (E3.mul E3) fun _ z33 H => st H (E3.mul E6) fun _ z36 H => st H (E2.mul E7) fun _ z27 H => st H (E7.mul E7) fun _ z77 H =>
  st H (h2.mul z77) fun _ y77 H => st H ((E5.mul E7).two.add (E6.mul E6)) fun _ p1 H => st H (E6.mul E7) fun _ p2 H =>
  st H ((((E1.mul E3).two.add (E2.mul E2)).add (h2.mul p1)).add (((E0.mul E7).add (E1.mul E6)).add (E2.mul E5) |>.add (E3.mul E4)).two)
    fun _ (U4 : Enc t s _ (u4 h z)) H =>
  st H (((E2.mul E3).two.add (h2.mul p2.two)).add (((E1.mul E7).add (E2.mul E6)).add (E3.mul E5)).two) fun _ (U5 : Enc t s _ (u5 h z)) H => ?_
  refine st H ((z33.add y77).add (z27.add z36).two) fun _ (U6 : Enc t s _ (u6 h z)) H => st H (E3.mul E7).two fun _ (U7 : Enc t s _ (u7 z)) H =>
  st H (U5.add (h2.mul U7).tt) fun _ v5 H => st H (U4.add (h2.mul U6).tt) fun _ v4 H => st H (y77.add z27.two) fun _ p3 H => ?_
  have s5 : Enc t s ⟨9603838834, 0, 0, 0, 0, 0, 1⟩ (Real.sqrt 5) := ⟨⟨ht, hs⟩, by simpa [ev] using s5e⟩
  refine st H (((((E8.mul U6).add (E9.mul v5)).add (EA.mul v4)).add (s5.mul p3)).sub (z33.add z36.two)) fun _ (T2 : Enc t s _ (t2 h z)) H =>
  st H (((E9.mul U7).add (EA.mul U6)).add (EB.mul v5)) fun _ p4 H => st H (h2.mul p4) fun _ (T4 : Enc t s _ (t4 h z)) H =>
  st H (EB.mul U7) fun _ p5 H => st H (h4.mul p5) fun _ (T6 : Enc t s _ (t6 h z)) H => ?_
  refine st H (e.mul E1) fun _ a1 H => st H (h2.mul E2) fun _ a2 H => st H (h3.mul E3) fun _ a3 H => st H (e.mul E4) fun _ b0 H =>
  st H (E0.add (h2.mul E5)) fun _ m0 H => st H (a1.add (h3.mul E6)) fun _ ab H => st H (a2.add (h4.mul E7)) fun _ m2 H =>
  st H (e.mul E9) fun _ l1 H => st H (h2.mul EA) fun _ l2 H => st H (h3.mul EB) fun _ l3 H => ?_
  refine st H (h2.mul Q5) fun _ gp H => st H (h4.mul R6) fun _ f2 H => st H (h3.mul Q6) fun _ e2 H => st H ((e.mul Q4).add e2.tt) fun _ e0 H =>
  st H ((h2.mul R4).add f2.tt).sf fun _ f0 H => st H (gp.add f2).sf fun _ fg H =>
  st H gp.sf fun _ gp H => st H (e0.add (h3.mul R5)).sf fun _ eg H =>
  st H e0.sf fun _ e0 H => st H e2.sf fun _ e2 H => ?_
  refine st H (e.mul v4) fun _ w0 H => st H (h3.mul U6) fun _ w2 H => st H (h2.mul v5) fun _ w1 H => st H (h4.mul U7) fun _ w3 H =>
  st H ((((((T2.add T4.tt).add (T6.qm 19 (by norm_num))).qm 15 (by norm_num)).add T4).add T6.tt |>.sm 4096).cg (by push_cast; rfl)) fun _ c0 H => ?_
  refine st H ((T6.sm 4096).cg (by push_cast; rfl)) fun _ c2 H => st H ((h3.qm 1 (by norm_num)).cg (by push_cast; rfl)) fun _ hs H => ?_
  exact K _ (by exact ⟨a1, ab, a3, b0, E0, m0, a2, m2, E8, l2, l1, l3, f0, fg, gp, e0, eg, e2, w0, w2, w1, w3, c0, c2, hs⟩) H
end

section
variable {t s p q h : ℝ} {z : Fin 12 → ℝ}

lemma edg_ok (X Y a : ℤ) {Z : ℤ} (hZ : 0 < Z) :
    1 ≤ edg X Y Z a ∧ |(X : ℝ) * (128 * a) - Y * (64 ^ 2 - (a : ℝ) ^ 2)| ≤ (edg X Y Z a : ℝ) / 2 ^ 32 * (Z * (64 ^ 2 + (a : ℝ) ^ 2)) := by
  have hD : 0 < Z * (4096 + a * a) := mul_pos hZ (by linarith [mul_self_nonneg a])
  have hD' : (0 : ℝ) < ((Z * (4096 + a * a) : ℤ) : ℝ) := by exact_mod_cast hD
  have h1 := (abs_le.1 (dq (|X * (128 * a) - Y * (4096 - a * a)| * 4294967296) hD)).2
  have h0 : 0 ≤ |X * (128 * a) - Y * (4096 - a * a)| * 4294967296 / (Z * (4096 + a * a)) := by positivity
  rw [edg, ab_eq]
  refine ⟨by linarith, ?_⟩
  rw [sub_le_iff_le_add', div_le_iff₀ hD'] at h1
  have e1 : (X : ℝ) * (128 * a) - Y * (64 ^ 2 - (a : ℝ) ^ 2) = X * (128 * a) - Y * (4096 - a * a) := by ring
  rw [e1, div_mul_eq_mul_div, le_div_iff₀ (by norm_num)]; push_cast at h1 ⊢
  refine le_trans (le_of_eq (by ring)) (h1.trans (le_of_eq (by ring)))

/-- The parameter `s` depends only on the direction. -/
lemma dir_ok {a b : ℤ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 64) (hp : 0 ≤ p) (hq : 0 ≤ q) (h1 : p ^ 2 + q ^ 2 = 1)
    (hB : Btw a b p q) {k0 : TB → TB → Bool} (H0 : dir a b k0 = true) (ht : |t| ≤ 1) :
    ∃ s : ℝ, |s| ≤ 1 ∧ ∀ (P : Prop) (k : TB → TB → Bool), dir a b k = true → (∀ C S, Enc t s C p → Enc t s S q → k C S = true → P) → P := by
  simp only [dir, fz_eq, Bool.and_eq_true, decide_eq_true_eq] at H0 ⊢
  have hZ : 0 < 16384 + (a + b) * (a + b) := by linarith [mul_self_nonneg (a + b)]
  obtain ⟨hu, -⟩ := H0
  obtain ⟨a1, a2⟩ := edg_ok (16384 - (a + b) * (a + b)) (256 * (a + b)) a hZ
  obtain ⟨-, b2'⟩ := edg_ok (16384 - (a + b) * (a + b)) (256 * (a + b)) b hZ
  generalize edg (16384 - (a + b) * (a + b)) (256 * (a + b)) (16384 + (a + b) * (a + b)) a = ua at *
  generalize edg (16384 - (a + b) * (a + b)) (256 * (a + b)) (16384 + (a + b) * (a + b)) b = ub at *
  obtain ⟨u, eu⟩ : ∃ u, u = if ua ≤ ub then ub else ua := ⟨_, rfl⟩
  rw [← eu] at hu ⊢
  have c1 : ua ≤ u ∧ ub ≤ u := by rw [eu]; split_ifs <;> omega
  have hZ' : (0 : ℝ) ≤ 16384 + (a + b) * (a + b) := by linarith [mul_self_nonneg ((a : ℝ) + b)]
  have hu0 : (0 : ℝ) < u := by exact_mod_cast (by omega : 0 < u)
  have hu' : (u : ℝ) < 4294967296 := by exact_mod_cast hu
  have E {w e : ℤ} {L : ℝ} (he : e ≤ u) (h : L ≤ (e : ℝ) / 2 ^ 32 * (((16384 + (a + b) * (a + b) : ℤ) : ℝ) * (64 ^ 2 + (w : ℝ) ^ 2))) :
      L ≤ (u : ℝ) / 2 ^ 32 * ((4 * 64 ^ 2 + ((a : ℝ) + b) ^ 2) * (64 ^ 2 + (w : ℝ) ^ 2)) := by
    have he' : (e : ℝ) ≤ u := by exact_mod_cast he
    push_cast at h
    refine (h.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right he' (by norm_num)) (mul_nonneg hZ' (by positivity)))).trans (le_of_eq (by ring))
  obtain ⟨S, C, hS, e1, e2, e3, e4⟩ := turn a b p q _ _ _ ((u : ℝ) / 2 ^ 32) ha hab hb hp hq h1 hB rfl rfl rfl
    (by rw [div_lt_one (by norm_num)]; linarith) (E c1.1 ((le_of_eq (by push_cast; ring_nf)).trans a2)) (E c1.2 ((le_of_eq (by push_cast; ring_nf)).trans b2'))
  have hs : |S * 2 ^ 32 / u| ≤ 1 := by
    rw [abs_div, abs_mul, abs_of_pos hu0, div_le_one hu0, abs_of_pos (by norm_num : (0 : ℝ) < 2 ^ 32), ← le_div_iff₀ (by norm_num)]; exact hS
  refine ⟨S * 2 ^ 32 / u, hs, fun P k H K => ?_⟩
  have ES : Enc t (S * 2 ^ 32 / u) ⟨0, u, 0, 0, 0, 0, 0⟩ S := by
    refine ⟨⟨ht, hs⟩, le_of_eq ?_⟩
    simp only [ev]; push_cast; rw [abs_eq_zero]; field_simp; ring_nf
  refine st H.2 (y := C) ⟨⟨ht, hs⟩, ?_⟩ fun _ EC H => ?_
  · have hw : (u : ℝ) * u < 36893488147419103232 := by nlinarith
    have hm : (0 : ℤ) < 2 * ((36893488147419103232 - u * u) * (36893488147419103232 - u * u)) := by
      have := sub_pos.2 (by exact_mod_cast hw : u * u < 36893488147419103232); positivity
    have d2 := (abs_le.1 (dq (u * u * (u * u) * 4294967296) hm)).2
    have d4 := (bm (b2 hs) (((u * u : ℤ) : ℝ) / (8589934592 : ℤ) - ((u * u / 8589934592 : ℤ) : ℝ))).trans (dq (u * u) (by norm_num))
    have e5 : (S * 2 ^ 32 / u) ^ 2 * (u * u) = S ^ 2 * 2 ^ 64 := by field_simp
    have e7 := mul_le_mul_of_nonneg_left e4 (by norm_num : (0 : ℝ) ≤ 2 ^ 32)
    have e6 : (2 : ℝ) ^ 32 * (((u : ℝ) / 2 ^ 32) ^ 4 / (2 * (2 - ((u : ℝ) / 2 ^ 32) ^ 2) ^ 2))
        = (u * u * (u * u) * 4294967296) / (2 * ((36893488147419103232 - u * u) * (36893488147419103232 - u * u))) := by
      have h3 : (36893488147419103232 - (u : ℝ) * u) ≠ 0 := by linarith
      rw [show (2 - ((u : ℝ) / 2 ^ 32) ^ 2) = (36893488147419103232 - u * u) / 2 ^ 64 by ring]; field_simp; ring
    rw [e6] at e7
    simp only [ev]; push_cast at d2 d4 ⊢
    generalize (S * 2 ^ 32 / u) ^ 2 = σ at *
    generalize ((u : ℝ) * u * (u * u) * 4294967296) / (2 * ((36893488147419103232 - u * u) * (36893488147419103232 - u * u))) = T at *
    rw [abs_le] at d4 ⊢
    constructor <;> linarith [d4.1, d4.2]
  · refine st H (((EC.qm _ hZ).sub (ES.qm _ hZ)).cg (v := p) ?_) fun _ Ec H => st H (((EC.qm _ hZ).add (ES.qm _ hZ)).cg (v := q) ?_) fun _ Es H => K _ _ Ec Es H
    · rw [e1]; push_cast; ring
    · rw [e2]; push_cast; ring

structure AX.Ok (A : AX) (t w h : ℝ) (z : Fin 12 → ℝ) (p q : ℝ) : Prop where
  c : Enc t w A.c p
  s : Enc t w A.s q
  c2 : Enc t w A.c2 (p ^ 2)
  cs : Enc t w A.cs (p * q)
  P0 : Enc t w A.P0 (pn h z p * p + pe h z p)
  P1 : Enc t w A.P1 (pn h z p * q)
  M0 : Enc t w A.M0 (mn h z p * p + me h z p)
  M1 : Enc t w A.M1 (mn h z p * q)
  lp : Enc t w A.lp (LowB.lp h z p)
  lm : Enc t w A.lm (LowB.lm h z p)
  G0 : Enc t w A.G0 (64 * (gpn h z p * p + gpe h z p))
  G1 : Enc t w A.G1 (64 * (gpn h z p * q))
  H0 : Enc t w A.H0 (64 * (gmn h z p * p + gme h z p))
  H1 : Enc t w A.H1 (64 * (gmn h z p * q))
  vE : Enc t w A.vE (LowB.vE h z p)
  vO : Enc t w A.vO (LowB.vO h z p)
  Cc : Enc t w A.Cc (4096 * LowB.Cc h z p)
  hw : Enc t w A.hw (Wf h p / 64)

lemma axs_ok {P : Prop} {F : FL} {c' s' : TB} {k : AX → Bool} (hF : F.Ok t s h z) (ec : Enc t s c' p) (es : Enc t s s' q)
    (H : axs F c' s' k = true) (K : ∀ A : AX, A.Ok t s h z p q → k A = true → P) : P := by
  refine st H (ec.mul ec) fun _ c2 H => st H (ec.mul es) fun _ cs H =>
    st H (hF.a3.mul c2) fun _ x H => st H (hF.ab.add x) fun _ y H => st H (hF.a1.add x) fun _ x H =>
    st H (hF.b0.add (c2.mul y)) fun _ P0 H => st H (cs.mul x) fun _ P1 H => ?_
  refine st H (hF.m0.add (hF.m2.mul c2)) fun _ x H => st H (hF.a0.add (hF.a2.mul c2)) fun _ y H =>
    st H (ec.mul x) fun _ M0 H => st H (es.mul y) fun _ M1 H =>
    st H (hF.l0.add (hF.l2.mul c2)) fun _ Lp H => st H (hF.l1.add (hF.l3.mul c2)) fun _ x H => st H (ec.mul x) fun _ Lm H => ?_
  refine st H (hF.f0.add (hF.fg.mul c2)) fun _ G0 H => st H (hF.gp.mul cs) fun _ G1 H =>
    st H (hF.e2.mul c2) fun _ y H => st H (hF.eg.add y) fun _ x H => st H (hF.e0.add y) fun _ y H =>
    st H (ec.mul x) fun _ H0 H => st H (es.mul y) fun _ H1 H => ?_
  refine st H (hF.w0.add (hF.w2.mul c2)) fun _ E H => st H (hF.w1.add (hF.w3.mul c2)) fun _ x H => st H (ec.mul x) fun _ O H =>
    st H (hF.c0.add (hF.c2.mul c2)) fun _ C H =>
    st H (((c2.mul c2).sub c2.tt).ac (v := 1 / 45) (by rw [abs_le]; norm_num)) fun _ x H => st H (hF.hs.mul x) fun _ W H => ?_
  refine K _ ?_ H
  constructor <;> refine Enc.cg (by assumption) ?_ <;>
    (try simp only [pn, pe, mn, me, LowB.lp, LowB.lm, gpn, gpe, gmn, gme, LowB.vE, LowB.vO, LowB.Cc, Wf]) <;> ring
end

section
variable {t s p q h u v : ℝ} {z : Fin 12 → ℝ} {x : TB}

lemma Enc.qn (k : ℤ) (h : Enc t s x u) : Enc t s (Dom.qm k 1024 x) (k / 1024 * u) := (h.qm k (by norm_num)).cg (by push_cast; rfl)
lemma Enc.qh (k : ℤ) (h : Enc t s x u) : Enc t s (Dom.qm k 2048 x) (k / 2048 * u) := (h.qm k (by norm_num)).cg (by push_cast; rfl)
lemma Enc.au (k : ℤ) (h : Enc t s x u) : Enc t s (Dom.ac (k * 4194304) 0 x) (u + k / 1024) := h.ac (by push_cast; rw [abs_le]; constructor <;> linarith)

lemma EV.mk {n : ℕ} {a : TB} {v : Vc TB n} {a' : ℝ} {v' : Vc ℝ n} (h : Enc t s a a') (hv : EV t s n v v') : EV t s (n + 1) (a, v) (a', v') := ⟨h, hv⟩
lemma ES.mk {n : ℕ} {a : TB} {v : Vc TB n} {B : Sy TB n} {a' : ℝ} {v' : Vc ℝ n} {B' : Sy ℝ n} (h : Enc t s a a') (hv : EV t s n v v')
    (hB : ES t s n B B') : ES t s (n + 1) ((a, v), B) ((a', v'), B') := ⟨⟨h, hv⟩, hB⟩
lemma EV.nil : EV t s 0 () () := trivial
lemma ES.nil : ES t s 0 () () := trivial

lemma ent_ok {A : AX} {U : Fin 10 → ℤ} {de m1 m2 m5 n2 n5 : ℤ} (hA : A.Ok t s h z p q) (H : ent A U de m1 m2 m5 n2 n5 = true) :
    (∀ p0 p1 r0 r1 y0 y1 y o, 0 ≤ q8 h z p q (fun i => U i / 1024) (m1 / 1024) (m2 / 1024) (m5 / 1024) (n2 / 1024) (n5 / 1024) (bdi de m1 m2 n2 / 2 ^ 32) p0 p1 r0 r1 y0 y1 y o) ∧
    ∀ p2 r2 y2 g2, 0 ≤ q4 h z p (fun i => U i / 1024) (m5 / 1024) (n5 / 1024) (bdi de m1 m2 n2 / 2 ^ 32) p2 r2 y2 g2 := by
  have h5 := s5e
  refine st H ((hA.c.qn m1).au m2) fun _ k1 H => st H (hA.s.qn m1) fun _ k2 H =>
  st H ((hA.lp.add (hA.hw.qn m5)).ac (v := -(bdi de m1 m2 n2 : ℝ) / 2 ^ 32) (by push_cast; rw [abs_le]; constructor <;> linarith)) fun _ ba H =>
  st H (ba.ac (v := -1 - 1 / 1024) (by push_cast; rw [abs_le]; constructor <;> linarith)) fun _ ap H =>
  st H (ba.ac (v := -Real.sqrt 5) (by push_cast at h5 ⊢; rw [abs_le] at *; constructor <;> linarith [h5.1, h5.2])) fun _ am H =>
  st H (ba.ac (v := Real.sqrt 5) h5) fun _ a5 H => st H (hA.lm.add (hA.hw.qn n5)) fun _ ax H =>
  st H ((k1.mul hA.M0).add (hA.P0.qn n2)) fun _ A0 H => st H ((k1.mul hA.M1).add (hA.P1.qn n2)) fun _ A1 H =>
  st H (k2.mul hA.M0) fun _ B0 H => st H (k2.mul hA.M1) fun _ B1 H =>
  st H (hA.H0.add ((hA.M0.qn m5).add (hA.P0.qn n5))) fun _ o0 H => st H (hA.H1.add ((hA.M1.qn m5).add (hA.P1.qn n5))) fun _ o1 H => ?_
  rw [Bool.and_eq_true] at H
  have H1 := (fs_eq (f := fun x => x) (fun x k => fc_eq x k) 8 _ (pos 8)).symm.trans H.1
  have H2 := (fs_eq (f := fun x => x) (fun x k => fc_eq x k) 4 _ (pos 4)).symm.trans H.2
  obtain ⟨⟨ht, hs⟩, -⟩ := hA.c
  constructor
  · intro p0 p1 r0 r1 y0 y1 y o
    have R := pos_ok ht hs H1 (.mk (ap.sm 16) (.mk ap.tz (.mk (ax.sm 4) (.mk ap.tz (.mk (((ax.add ((k1.mul hA.P0).add (hA.M0.qn n2))).add (hA.c.qn (U 0))).sm 32)
        (.mk ((k2.mul hA.P0).sm 16) (.mk ((hA.s.qn (-U 0)).sm 64) (.mk ((hA.G0.add ((hA.P0.qn m5).add (hA.M0.qn n5))).sm 8) .nil)))))))
      (.mk (ap.sm 16) (.mk ap.tz (.mk (ax.sm 4) (.mk ((((k1.mul hA.P1).add (hA.M1.qn n2)).add (hA.s.qn (U 0))).sm 32) (.mk ((ax.add (k2.mul hA.P1)).sm 16)
        (.mk ((hA.c.qn (U 0)).sm 64) (.mk ((hA.G1.add ((hA.P1.qn m5).add (hA.M1.qn n5))).sm 8) .nil))))))
      (.mk a5 (.mk ap.tz (.mk ((am.add A0).sm 8) (.mk (B0.sm 4) (.mk ap.tz (.mk (o0.sm 2) .nil)))))
      (.mk a5 (.mk (A1.sm 8) (.mk ((am.add B1).sm 4) (.mk ap.tz (.mk (o1.sm 2) .nil))))
      (.mk ((((am.add (A0.sm 2)).add (hA.c2.qn (U 1 + U 2 + U 3 + U 7 + U 8 + U 9))).au (U 4 + U 5 + U 6)).sm 64)
        (.mk (((A1.add B0).add (hA.cs.qh (2 * U 1 + U 2 + U 8))).sm 32) (.mk ((hA.cs.qh (-U 8)).sm 128) (.mk ((o0.add (((k1.mul hA.vE).add (hA.vO.qn n2)).sm 32)).sm 16) .nil)))
      (.mk ((((am.add (B1.sm 2)).add (hA.c2.qn (U 7 - U 1))).au (U 1 + U 5)).sm 16) (.mk ((hA.c2.qh (U 8)).sm 64) (.mk ((o1.add ((k2.mul hA.vE).sm 32)).sm 8) .nil))
      (.mk (((hA.c2.qn (U 9)).au (U 6)).sm 256) (.mk ap.tz .nil)
      (.mk ((hA.Cc.add (((hA.vE.qn m5).add (hA.vO.qn n5)).sm 64)).sm 4) .nil .nil))))))))
      (p0 / 4, p1 / 4, r0, r1, y0 / 8, y1 / 4, y / 16, o / 2, ())
    refine R.trans_eq ?_
    simp only [QF, dot, q8]; push_cast; ring
  · intro p2 r2 y2 g2
    have R := pos_ok ht hs H2 (.mk (ap.sm 4) (.mk (ax.sm 2) (.mk (ax.sm 8) (.mk ((ap.tz.au (U 0)).sm 16) .nil))) (.mk a5 (.mk (am.sm 4) (.mk ap.tz .nil))
      (.mk (((am.add (hA.c2.qn (U 7))).au (U 5)).sm 16) (.mk ((hA.c.qh (U 8)).sm 32) .nil) (.mk (((hA.c2.qn (U 9)).au (U 6)).sm 64) .nil .nil))))
      (p2 / 2, r2, y2 / 4, g2 / 8, ())
    refine R.trans_eq ?_
    simp only [QF, dot, q4]; push_cast; ring
end

/-- Multipliers in units of 1/1024: for every field cell the ten global ones, then the direction cells. -/
def domD : List (List ℤ × List DC) := [
 ([0, -824, -219, -8, -131, 298, 53, 153, 0, 0], [(27, 591, 61, 85, 0, 0), (64, 729, 0, 100, 0, 0)]),
 ([-50, -891, -226, -15, -124, 274, 59, 368, -100, 7], [(27, 530, 146, 326, 0, 41), (64, 768, 4, 403, 38, 22)]),
 ([-104, -901, -118, -3, -157, 257, 61, 510, -195, 8], [(26, 487, 209, 526, 15, 59), (64, 759, 18, 601, 114, 11)]),
 ([-174, -751, 0, -24, -132, 155, 49, 636, -265, 19], [(25, 408, 226, 785, 78, 77), (64, 651, 46, 852, 242, 0)]),
 ([-212, -1111, 373, -62, -306, 202, 90, 1076, -592, 92], [(19, 267, 327, 1422, 20, 373), (35, 566, 136, 1531, 149, 249), (64, 832, 15, 1569, 313, -113)]),
 ([-269, -1112, 697, -83, -453, 185, 118, 1226, -806, 145], [(18, 208, 360, 1724, 101, 411), (34, 574, 123, 1809, 282, 157), (64, 797, 48, 1816, 547, -257)]),
 ([-314, -1018, 877, -119, -517, 151, 113, 1225, -862, 196], [(17, 155, 397, 1943, 195, 386), (34, 599, 112, 1979, 432, 21), (64, 692, 100, 1659, 761, -295)]),
 ([-327, -1123, 1081, -146, -595, 183, 132, 1294, -1008, 247], [(17, 321, 293, 2292, 355, 88), (34, 648, 107, 2346, 486, 0), (64, 734, 166, 1517, 805, -82)]),
 ([-332, -1123, 1143, -148, -630, 195, 133, 1263, -984, 231], [(17, 346, 288, 2431, 407, 33), (34, 672, 131, 2273, 516, 0), (64, 684, 164, 1557, 805, 0)]),
 ([-333, -1267, 1473, -218, -716, 248, 140, 1284, -1056, 241], [(14, 371, 215, 2497, 369, 0), (24, 505, 168, 2645, 437, 113), (39, 978, 338, 0, 664, -439), (64, 657, 92, 1797, 864, -382)]),
 ([-340, -1305, 1571, -248, -751, 245, 155, 1365, -1140, 252], [(14, 417, 201, 2512, 419, -105), (24, 557, 151, 2663, 486, -8), (40, 941, 373, 29, 760, -608), (64, 722, 122, 1713, 991, -1030)]),
 ([-333, -1168, 1362, -275, -693, 123, 155, 1557, -1126, 250], [(14, 402, 241, 2422, 469, -284), (24, 509, 221, 2556, 533, -190), (41, 936, 408, 0, 821, -591), (64, 734, 168, 1593, 990, -936)]),
 ([-340, -1398, 1954, -345, -871, 310, 154, 1239, -1101, 247], [(13, 505, 152, 2362, 513, -388), (22, 625, 117, 2567, 560, -234), (34, 879, 330, -140, 726, -671), (45, 697, 257, 964, 1157, -1526), (64, 636, 43, 1914, 1111, -1323)])]

lemma glo_ok {U : Fin 10 → ℤ} (H : glo U = true) : Glob fun i => U i / 1024 := by
  simp only [glo, decide_eq_true_eq] at H
  obtain ⟨h1, h2, h3, h4, h5⟩ := H
  simp only [Glob]
  replace h1 := (Int.cast_le (R := ℝ)).2 h1; replace h2 := (Int.cast_le (R := ℝ)).2 h2; replace h3 := (Int.cast_le (R := ℝ)).2 h3
  replace h4 := (Int.cast_le (R := ℝ)).2 h4; replace h5 := (Int.cast_le (R := ℝ)).2 h5
  push_cast at h1 h2 h3 h4 h5
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith

lemma msh_ok : ∀ (L : List DC) (a : ℤ), msh a L = true → Mesh a (L.map (·.1))
  | [], a, h => by simpa [msh, Mesh] using h
  | x :: L, a, h => by
    simp only [msh, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1, h.2.1, msh_ok L _ h.2.2⟩

lemma lop_ok {F : FL} {U : Fin 10 → ℤ} {de : ℤ} : ∀ (L : List DC) (a : ℤ), lop F U de a L = true → ∀ (l1 l2 : List ℤ) (a' b : ℤ),
    a :: L.map (·.1) = l1 ++ a' :: b :: l2 → ∃ x : DC, x.1 = b ∧ cel F U de a' x = true
  | [], a, _, l1, l2, a', b, e => by
    have := congrArg List.length e
    simp only [List.map_nil, List.length_cons, List.length_nil, List.length_append] at this; omega
  | x :: L, a, H, l1, l2, a', b, e => by
    simp only [lop, Bool.and_eq_true] at H
    rcases l1 with _ | ⟨c, l1⟩
    · simp only [List.map_cons, List.nil_append, List.cons.injEq] at e
      exact ⟨x, e.2.1, e.1 ▸ H.1⟩
    · simp only [List.map_cons, List.cons_append, List.cons.injEq] at e
      exact lop_ok L _ H.2 l1 l2 a' b e.2

lemma chk_ok {j : ℕ} {d : List ℤ × List DC} (H : chk j d = true) :
    ∃ U : Fin 10 → ℝ, Glob U ∧
      ∀ (t : ℝ) (z : Fin 12 → ℝ) (n e dp dm x g : V), |t| ≤ 1 → Near j t z → ‖n‖ = 1 → ‖e‖ = 1 → 0 ≤ inner ℝ n e →
        inner ℝ e x = inner ℝ n g → ‖x‖ ≤ del j → K1 (hh j t) z n e dp dm = 0 → K2 (hh j t) z n e dp dm = 0 →
        1 / 1024 * inner ℝ dp dp ≤ Tax (hh j t) z n e dp dm x + Fsum U n e dp x g := by
  simp only [chk, Bool.and_eq_true] at H
  obtain ⟨Hm, Hg, H⟩ := H
  refine ⟨fun i => ((d.1.getD i 0 : ℤ) : ℝ) / 1024, glo_ok Hg, fun t z n e dp dm x g ht hz hn he hc hx hd k1 k2 => ?_⟩
  have hc1 : inner ℝ n e ≤ 1 := by have := real_inner_le_norm n e; rwa [hn, he, one_mul] at this
  have hq : 0 ≤ 1 - inner ℝ n e ^ 2 := by nlinarith
  have hs := Real.sqrt_nonneg (1 - inner ℝ n e ^ 2)
  have hcs : inner ℝ n e ^ 2 + Real.sqrt (1 - inner ℝ n e ^ 2) ^ 2 = 1 := by rw [Real.sq_sqrt hq]; ring
  obtain ⟨l1, l2, a, b, el, hab, ha, hb, hB⟩ := cover _ 0 _ _ le_rfl (msh_ok _ _ Hm) hc hs hcs (by push_cast; nlinarith) (by norm_num)
  obtain ⟨k0, H0⟩ : ∃ k0, dir a b k0 = true := fld_ok ht (s := 0) (by simp) hz H fun F _ H => by
    obtain ⟨y, rfl, H⟩ := lop_ok _ _ H l1 l2 a b el
    simp only [cel, fz_eq] at H; exact ⟨_, H⟩
  obtain ⟨σ, hσ, HD⟩ := dir_ok ha hab hb hc hs hcs hB H0 ht
  refine fld_ok ht hσ hz H fun F hF H => ?_
  obtain ⟨y, rfl, H⟩ := lop_ok _ _ H l1 l2 a b el
  simp only [cel, fz_eq] at H
  refine HD _ _ H fun C S hC hS H => axs_ok hF hC hS H fun A hA H => ?_
  have R := ent_ok hA H
  refine axis (hh j t) z n e dp dm x g _ _ _ _ _ _ _ (del j) _ hn he hs hcs hx hd k1 k2 ?_ R.1 R.2
  have h1 := dq ((|y.2.1| + |y.2.2.1| + |y.2.2.2.2.1|) * deL.getD j 0 * 4294967296) (m := 10240000) (by norm_num)
  have h2 := (abs_le.1 h1).2
  simp only [bdi, ab_eq, del, abs_div]; push_cast at h2 ⊢
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 1024)]
  linarith

/-- Kernel evaluation of the check, one field cell after another. -/
lemma chks : ∀ j < 13, chk j (domD.getD j ([], [])) = true := by intro j hj; interval_cases j <;> decide +kernel

/-- DOM: domination on one axis. -/
theorem dom : DomStmt := fun j hj => chk_ok (chks j hj)

end

end LowB.Dom

namespace IcoSOS
noncomputable section

/-! ## 1. The checker: numbers are packed into large natural numbers, loops are written with recursors -/

def sumR (n : ℕ) (f : ℕ → ℕ) : ℕ := Nat.rec 0 (fun k ih => Nat.add (f k) ih) n
def sumL {α : Type} (l : List α) (f : α → ℕ) : ℕ := List.rec 0 (fun a _ ih => Nat.add (f a) ih) l
/-- the sum over the elements with `c a` -/
def sumC {α : Type} (l : List α) (c : α → Bool) (f : α → ℕ) : ℕ := List.rec 0 (fun a _ ih => Bool.rec ih (Nat.add (f a) ih) (c a)) l
def sel {α : Type} (b : Bool) (x y : α) : α := Bool.rec y x b
def allR (n : ℕ) (f : ℕ → Bool) : Bool := Nat.rec true (fun k ih => sel (f k) ih false) n
def allL {α : Type} (l : List α) (f : α → Bool) : Bool := List.rec true (fun a _ ih => sel (f a) ih false) l
/-- `force n k = k n`; the kernel evaluates `n` first, so that closed terms are recognised in its cache. -/
def force {α : Type} (n : ℕ) (k : ℕ → α) : α := Nat.rec (k 0) (fun m _ => k (Nat.succ m)) n
def nthL {α : Type} (d : α) (l : List α) : ℕ → α := List.rec (fun _ => d) (fun a _ ih n => Nat.rec a (fun m _ => ih m) n) l
def lenL {α : Type} (l : List α) : ℕ := List.rec 0 (fun _ _ ih => Nat.succ ih) l
def blt (a b : ℕ) : Bool := Nat.ble (Nat.succ a) b
def shl (a n : ℕ) : ℕ := Nat.shiftLeft a n
def absd (a b : ℕ) : ℕ := Nat.add (Nat.sub a b) (Nat.sub b a)
/-- digit `i` of `x` in base `2^w` -/
def dig (w x i : ℕ) : ℕ := Nat.mod (Nat.shiftRight x (Nat.mul w i)) (Nat.pow 2 w)
/-- `2^0 + 2^s + ... ` (`n` terms) -/
def ones (s n : ℕ) : ℕ := Nat.div (Nat.sub (Nat.pow 2 (Nat.mul s n)) 1) (Nat.sub (Nat.pow 2 s) 1)

/-! constants: `sqrt5` is represented by `rho` modulo `Th = rho^2 - 5` -/
def kap : ℕ := 160
def rho : ℕ := 0x10000000000000000000000000000000000000000
def Th : ℕ := 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffb
/-- width of the fields of packed vectors -/
def kK : ℕ := 352
/-- number of class slots is `2^lC` -/
def lC : ℕ := 11
def nC : ℕ := 2048
/-- residue of `(a-oa) + (b-ob) sqrt5` -/
def res (oa ob a b : ℕ) : ℕ := Nat.mod (Nat.add (Nat.add a (Nat.sub Th oa)) (Nat.mul rho (Nat.add b (Nat.sub Th ob)))) Th

/-! the 120 automorphisms as packed tables; index `r + 120` means `r` followed by complex conjugation -/
def GT : ℕ := 0x465701238a9b574623018a9b912a4307865b2a910743865b930a5126874b0a932651874b5306974a812b06534a97812b4127965a830b27415a96830b465710329b8a574632109b8a803b4217965a3b801742965a821b5036974a1b823650974a5216874b903a16524b87903a4037865b921a37405b86921a64750123a8b975642301a8b9b1286305a47928b10563a479b3087124a56908b32471a5697304b568a129047368b5a1296125b478a309256178b4a30964751032b9a875643210b9a8a0396215b47839a01562b478a2197034b56819a23470b5687214a569b038147269a5b0386035a479b218356079a4b2181b8263054a97821b05634a970a9362154b87930a15624b8702138a9b456713029b8a4567956a830b42176a950b834217856b921a43076b851a9243073b8071245a96803b24715a962a9170345b86912a34705b8620318a9b547631209b8a5476947a812b50367a942b815036847b903a51267b843a90512619a2430768b5a219074368b508b3421769a5b308174269a50213a8b967451302b9a86745b748a309621548b709a36215a749b218630549a718b2630539a0512678b4a039265178b428b1503679a4b128365079a42031a8b976543120b9a87654b658a129703458b629a17034a659b038712459a638b071242561874b09a361254b8709a32741a5690b83412769a50b8349a7812b0563a7492b8105636b85a1290743856b29a1074389ab45670123ab89674501233560974a18b260354a9718b23740b5681a92403768b51a9248b7903a1562b7483a9015626a95b0381742956a38b0174298ba45671032ba98674510320473865b29a173045b8629a10653a4792b81530679a42b8159a6830b2471a6590b8324717b84a3092651847b09a3265189ab54762301ab89765423011472965a38b072145a9638b01652b4783a90521678b43a9058b6921a3470b6581a9234707a94b2183650947a18b2365098ba54763210ba9876543210
def ADJ : ℕ := 0x4ca8c513a235c2cc1338c343aa25a1a58554
def adjb (u v : ℕ) : ℕ := Nat.mod (Nat.shiftRight ADJ (Nat.add (Nat.mul 12 u) v)) 2
def nib (P v : ℕ) : ℕ := Nat.mod (Nat.shiftRight P (Nat.mul 4 v)) 16
def pc (r : ℕ) : ℕ := dig 48 GT r
def vp (r v : ℕ) : ℕ := nib (pc r) v
def autOK : Bool := allR 120 fun r => allR 12 fun u => sel (blt (vp r u) 12) (allR 12 fun v => Nat.beq (adjb (vp r u) (vp r v)) (adjb u v)) false
def trip (a b c : ℕ) : ℕ := Nat.add a (Nat.add (Nat.mul 16 b) (Nat.mul 256 c))
def fl (r : ℕ) : ℕ := trip (vp r 0) (vp r 2) (vp r 8)
def ap3 (P f : ℕ) : ℕ := trip (nib P (nib f 0)) (nib P (nib f 1)) (nib P (nib f 2))
def ipc (q : ℕ) : ℕ := sumR 12 fun v => shl v (Nat.mul 4 (vp q v))
def FT : ℕ := sumR 120 fun r => shl r (Nat.mul 8 (fl r))
def ixf (f : ℕ) : ℕ := dig 8 FT f
/-- index of `g_k o g_q`, verified; 1000 if the verification fails -/
def cmp (k q : ℕ) : ℕ := force (ixf (ap3 (pc k) (fl q))) fun f => sel (blt f 120) (sel (allR 12 fun v => Nat.beq (vp f v) (vp k (vp q v))) f 1000) 1000
/-- index `r` with `g_q o g_r = g_f`, verified; 1000 if the verification fails -/
def dvd (q f : ℕ) : ℕ := force (ixf (ap3 (ipc q) (fl f))) fun r => sel (blt r 120) (sel (allR 12 fun v => Nat.beq (vp f v) (vp q (vp r v))) r 1000) 1000
def lo (k : ℕ) : ℕ := Nat.mod k 120
def hi (k : ℕ) : ℕ := Nat.div k 120
/-- composition of two elements of the group of order 240 -/
def gm (h k : ℕ) : ℕ := Nat.add (cmp (lo h) (lo k)) (Nat.mul 120 (Nat.mod (Nat.add (hi h) (hi k)) 2))
/-- index `r` with `q r = k q'` -/
def rix (k q q' : ℕ) : ℕ := force (cmp (lo k) q') fun f => sel (blt f 120) (Nat.add (dvd q f) (Nat.mul 120 (hi k))) 1000

/-! letters `3v+c`: `c = 0` is `z_v`, `c = 1` is `w_v = x_v + i y_v`, `c = 2` is the conjugate of `w_v` -/
def tw (b c : ℕ) : ℕ := sel (Nat.beq b 0) c (Nat.mod (Nat.mul 2 c) 3)
def act (r j : ℕ) : ℕ := Nat.add (Nat.mul 3 (vp (lo r) (Nat.div j 3))) (tw (hi r) (Nat.mod j 3))
def cjL (j : ℕ) : ℕ := Nat.add (Nat.mul 3 (Nat.div j 3)) (tw 1 (Nat.mod j 3))
/-- width of the exact codes of monomials -/
def wW : ℕ := 112
def codeL (B : ℕ) (l : List ℕ) : ℕ := sumL l fun j => Nat.pow B j
/-- the codes of the 240 images of a letter -/
def PK (j : ℕ) : ℕ := sumR 240 fun r => shl (Nat.pow 8 (act r j)) (Nat.mul wW r)
def IL (l : List ℕ) : ℕ := sumL l PK

/-! table of classes, perfect hash (only the test in `put` matters for the proof) -/
structure Tab where
  DISP : ℕ
  SL : ℕ
  REP : ℕ
  RND : ℕ
  MSK : ℕ
section
variable (T : Tab)
def cr (j : ℕ) : ℕ := dig 40 T.RND j
def PJ (j : ℕ) : ℕ := sumR 240 fun r => shl (cr T (act r j)) (Nat.mul 40 r)
def JL (l : List ℕ) : ℕ := sumL l (PJ T)
def oJ : ℕ := ones 40 240
def hJ : ℕ := shl oJ 39
def MSKp : ℕ := Nat.mul T.MSK oJ
def hs0 (J : ℕ) : ℕ := Nat.mod (Nat.land J (MSKp T)) 0xffffffffff
def hsh (J : ℕ) : ℕ := Nat.shiftRight (Nat.mul (hs0 T J) (hs0 T J)) 24
/-- position in the hash table; `SL` gives the number of the class at each position -/
def hps (J : ℕ) : ℕ := Nat.mod (Nat.add (Nat.div (hsh T J) 128) (dig 12 T.DISP (Nat.mod (hsh T J) 128))) 4096
def cid (J : ℕ) : ℕ := Nat.mod (Nat.shiftRight T.SL (Nat.mul lC (hps T J))) nC
def repA (n : ℕ) : ℕ → List ℕ := Nat.rec (fun _ => []) (fun _ ih x => force (Nat.mod x 64) fun j => sel (blt j 36) (j :: ih (Nat.shiftRight x 6)) []) n
def rep (i : ℕ) : List ℕ := repA 7 (dig 42 T.REP i)
/-- marks (bit 0 of each field) of the fields of `J` equal to `c` -/
def mrk (J c : ℕ) : ℕ := Nat.shiftRight (Nat.sub (Nat.land (Nat.sub (Nat.add J hJ) (Nat.mul c oJ)) hJ) (Nat.land (Nat.sub (Nat.sub (Nat.add J hJ) (Nat.mul c oJ)) oJ) hJ)) 39
def pV : ℕ := sumR 240 fun p => shl p (Nat.mul 40 (Nat.sub 239 p))
/-- position of the lowest field of `J` equal to `c` -/
def pos (J c : ℕ) : ℕ := dig 40 (Nat.mul (Nat.sub (mrk J c) (Nat.land (mrk J c) (Nat.pred (mrk J c)))) pV) 239
def cJ (i : ℕ) : ℕ := sumL (rep T i) (cr T)
def cI (i : ℕ) : ℕ := codeL 8 (rep T i)
def BIG (n : ℕ) : ℕ := Nat.pow 2 (Nat.mul kK n)
/-- the number `d` at the class of a monomial with image codes `I`; a failed test gives a number that is too large for the final test -/
def put (d I J : ℕ) : ℕ := force (cid T J) fun i => force (pos J (cJ T i)) fun p =>
  sel (blt p 240) (sel (Nat.beq (dig wW I p) (cI T i)) (shl d (Nat.mul kK i)) (BIG nC)) (BIG nC)
def putL (d : ℕ) (l : List ℕ) : ℕ := put T d (IL l) (JL T l)
end

/-! blocks: `sum G_ij S(v_i, v_j)` with `G = L L^T`; `row x t` is the row of `L` that belongs to generator `t` with representative `x`: `m` digits of `wl` bits with offset `half wl` -/
structure Blk where
  ch : ℕ
  m : ℕ
  wl : ℕ
  cnt : ℕ → ℕ
  gq : ℕ → ℕ → ℕ
  row : ℕ → ℕ → ℕ
def half (w : ℕ) : ℕ := Nat.pow 2 (Nat.pred w)
def kP : ℕ := 0x1000000000000
def sP : ℕ := 0x23c6ef372fe94
section
variable (b : Blk)
/-- entry `k` of a row as residue -/
def lent (R k : ℕ) : ℕ := Nat.add (dig b.wl R k) (Nat.sub Th (half b.wl))
def gij (H : ℕ → List (ℕ × Bool)) (x t y u : ℕ) : ℕ := force (b.row x t) fun R => force (b.row y u) fun R' => Nat.mod (Nat.mul (lenL (H b.ch)) (sumR b.m fun k => Nat.mul (lent b R k) (lent b R' k))) Th
def NB (x : ℕ) : ℕ := sumR (b.cnt x) fun t => force (b.row x t) fun R => sumR b.m fun k => absd (dig b.wl R k) (half b.wl)
/-! the symmetry list of a block is a group and the signs are multiplicative -/
def enc (e : ℕ × Bool) : ℕ := Nat.add (Nat.mul 2 e.1) (sel e.2 1 0)
def xnb (a b : Bool) : Bool := sel a b (sel b false true)
def chOK (ch : List (ℕ × Bool)) : Bool := sel (blt (lenL ch) 256) (sel (allL ch fun e => blt e.1 240)
  (allL ch fun h => Nat.beq (sumL ch fun k => Nat.pow 256 (enc (gm h.1 k.1, xnb h.2 k.2))) (sumL ch fun k => Nat.pow 256 (enc k))) false) false
end

/-! sectors: the generators of the blocks are `q . a` with `a` from a common list of representatives -/
structure Sec where
  nr : ℕ
  reps : List (List ℕ)
  blks : List Blk
/-- list of the different images of a monomial (from its vector of codes `J`): number, representatives, table of indices -/
def scan (J nr : ℕ) : ℕ := (Nat.rec (fun n R X _ => Nat.add n (Nat.add (shl R 8) (shl X 2048)))
  (fun r ih n R X U => sel (Nat.beq (dig 40 U r) 0) (ih (Nat.succ n) (Nat.add R (shl r (Nat.mul 8 n))) (Nat.add X (Nat.mul n (mrk J (dig 40 J r)))) (Nat.add U (mrk J (dig 40 J r)))) (ih n R X U)) nr : ℕ → ℕ → ℕ → ℕ → ℕ) 0 0 0 0
section
variable (T : Tab) (H : ℕ → List (ℕ × Bool)) (s : Sec)
def nre : ℕ := lenL s.reps
def rp (x : ℕ) : List ℕ := nthL [] s.reps x
def Im (y : ℕ) : ℕ := IL (rp s y)
def scn (y : ℕ) : ℕ := scan (JL T (rp s y)) s.nr
def nim (y : ℕ) : ℕ := Nat.mod (scn T s y) 256
def rim (y t : ℕ) : ℕ := Nat.mod (Nat.shiftRight (scn T s y) (Nat.mul 8 (Nat.succ t))) 256
def idx (y r : ℕ) : ℕ := dig 40 (Nat.shiftRight (scn T s y) 2048) r
def idxOK (y r : ℕ) : Bool := sel (blt r 240) (sel (blt (idx T s y r) (nim T s y)) (force (rim T s y (idx T s y r)) fun r' => sel (blt r' 240) (Nat.beq (dig wW (Im s y) r) (dig wW (Im s y) r')) false) false) false
/-- sum of the images `q^{-1} k q'` of representative `y` over the elements `k` with sign `sg` -/
def etab (y c q q' : ℕ) (sg : Bool) : ℕ := sumC (H c) (fun e => xnb e.2 sg) fun e => force (rix e.1 q q') fun r =>
  sel (idxOK T s y r) (shl 1 (Nat.mul kK (idx T s y r))) (BIG (nim T s y))
def pm (n g Ep Em : ℕ) : ℕ := sel (blt Ep (BIG n)) (sel (blt Em (BIG n)) (Nat.add (Nat.mul g Ep) (Nat.mul (Nat.sub Th g) Em)) (BIG n)) (BIG n)
def phi (x y : ℕ) : ℕ := sumL s.blks fun b => sumR (b.cnt x) fun t => force (b.gq x t) fun q => sumR (b.cnt y) fun u => force (b.gq y u) fun q' => force b.ch fun c =>
  pm (nim T s y) (gij b H x t y u) (etab T H s y c q q' true) (etab T H s y c q q' false)
def phiT (x y : ℕ) : ℕ := sumL s.blks fun b => Nat.mul (Nat.mul (b.cnt x) (b.cnt y)) (Nat.mul (Nat.mul 2 (lenL (H b.ch))) Th)
def phiN (x y : ℕ) : ℕ := sumL s.blks fun b => Nat.mul (Nat.mul (lenL (H b.ch)) (Nat.mul 2 (lenL (H b.ch)))) (Nat.mul (NB b x) (NB b y))
def Ia (x : ℕ) : ℕ := sumL (rp s x) fun j => force (cjL j) PK
def Ja (x : ℕ) : ℕ := sumL (rp s x) fun j => force (cjL j) (PJ T)
def Ib (y r : ℕ) : ℕ := sumL (rp s y) fun j => force (act r j) PK
def Jb (y r : ℕ) : ℕ := sumL (rp s y) fun j => force (act r j) (PJ T)
def term (x y : ℕ) : ℕ := sumR (nim T s y) fun t => force (Nat.mod (dig kK (phi T H s x y) t) Th) fun d => sel (Nat.beq d 0) 0
   (force (rim T s y t) fun r => put T (Nat.mod (Nat.mul (sel (Nat.beq x y) 1 2) d) Th) (Nat.add (Ia s x) (Ib s y r)) (Nat.add (Ja T s x) (Jb T s y r)))
def phiOK (x y : ℕ) : Bool := sel (blt (phi T H s x y) (BIG (nim T s y))) (sel (blt (phiT H s x y) (Nat.pow 2 kK)) (blt (Nat.mul 8 (phiN H s x y)) rho) false) false
def secP : ℕ := sumR (nre s) fun y => sumR (Nat.succ y) fun x => sel (phiOK T H s x y) (term T H s x y) (BIG nC)
def secN : ℕ := sumR (nre s) fun y => sumR (Nat.succ y) fun x => Nat.mul 2 (phiN H s x y)
def secT : ℕ := sumR (nre s) fun y => Nat.mul (Nat.succ y) (Nat.mul (nim T s y) Th)
def repOK (x : ℕ) : Bool := sel (Nat.ble (lenL (rp s x)) 3) (allL (rp s x) fun j => blt j 36) false
def blkOK (nch : ℕ) (b : Blk) : Bool := sel (blt b.ch nch) (sel (allR (nre s) fun x => allR (b.cnt x) fun t => blt (b.gq x t) 120) (Nat.ble (half b.wl) Th) false) false
def secOK (nch : ℕ) : Bool := sel (allR (nre s) (repOK s)) (allL s.blks (blkOK s nch)) false
end

/-! vectors indexed by classes -/
def sumD (f : ℕ → ℕ → ℕ) (dep : ℕ) : ℕ → ℕ → ℕ := Nat.rec (fun P lo => f lo P)
  (fun d ih P lo => Nat.add (ih (Nat.mod P (Nat.pow 2 (Nat.mul kK (Nat.pow 2 d)))) lo) (ih (Nat.shiftRight P (Nat.mul kK (Nat.pow 2 d))) (Nat.add lo (Nat.pow 2 d)))) dep
/-- sum of `f i d` over all slots `i` with contents `d`; too large if `P` is not a vector -/
def bnd (f : ℕ → ℕ → ℕ) (P : ℕ) : ℕ := sel (blt P (BIG nC)) (sumD (fun i d => force (Nat.mod d Th) fun d => sel (Nat.beq d 0) 0 (force i fun i => f i d)) lC P 0) (BIG nC)
def rz (c : ℤ × ℤ) : ℕ := Nat.mod (Nat.add (Int.toNat (Int.emod c.1 Th)) (Nat.mul rho (Int.toNat (Int.emod c.2 Th)))) Th
/-- a pair `(a, a+1)` = `(w_v, conj w_v)` in a sorted list and the rest of the list; first component 0 if there is none -/
def fpA (l : List ℕ) : ℕ → ℕ × List ℕ := List.rec (fun a => (0, [a])) (fun b t ih a => sel (sel (Nat.beq (Nat.mod a 3) 1) (Nat.beq b (Nat.succ a)) false) (a, t) ((ih b).1, a :: (ih b).2)) l
def fpr (l : List ℕ) : ℕ × List ℕ := List.rec (0, []) (fun a t _ => fpA t a) l
section
variable (T : Tab)
def scal (c : ℤ × ℤ) (R : ℕ) : ℕ := force (rz c) fun c => bnd (fun i d => shl (Nat.mod (Nat.mul c d) Th) (Nat.mul kK i)) R
def mulM (R : ℕ) : ℕ := bnd (fun i d => sel (Nat.ble (lenL (rep T i)) 6) (sumR 12 fun v => put T d (Nat.add (PK (Nat.mul 3 v)) (IL (rep T i))) (Nat.add (PJ T (Nat.mul 3 v)) (JL T (rep T i)))) (BIG nC)) R
/-- the vector `R` multiplied by a polynomial in `M` (Horner) -/
def ap (R : ℕ) (p : List (ℤ × ℤ)) : ℕ := List.rec 0 (fun c _ ih => Nat.add (scal c R) (mulM T ih)) p
/-- replaces `w_v conj w_v` by `1 - z_v^2`; `d` and `e` are residues of opposite numbers -/
def nfT (fuel : ℕ) : ℕ → ℕ → List ℕ → ℕ := Nat.rec (fun d _ l => putL T d l) (fun _ ih d e l => force (fpr l).1 fun a => sel (Nat.beq a 0) (putL T d l)
   (Nat.add (ih d e (fpr l).2) (ih e d (Nat.pred a :: Nat.pred a :: (fpr l).2)))) fuel
def nfV (R : ℕ) : ℕ := bnd (fun i d => sel (Nat.beq (fpr (rep T i)).1 0) (shl d (Nat.mul kK i)) (nfT T 3 d (Nat.sub Th d) (rep T i))) R
end

/-! certificate: multiplier polynomials in `M` with their sectors, and the negative target: polynomials in `M` with lists of monomials; coefficients `(a,b)` mean `a + b sqrt5` -/
structure Cert where
  tab : Tab
  chs : List (List (ℕ × Bool))
  parts : List (List (ℤ × ℤ) × List Sec)
  tp : List (List (ℤ × ℤ) × List (List ℕ × ℤ × ℤ))
def nmz (c : ℤ × ℤ) : ℕ := Nat.add (Int.natAbs c.1) (Nat.mul 3 (Int.natAbs c.2))
def apN (ν : ℕ) (p : List (ℤ × ℤ)) : ℕ := List.rec 0 (fun c _ ih => Nat.add (Nat.mul (nmz c) ν) (Nat.mul 12 ih)) p
section
variable (C : Cert)
def Cert.H (c : ℕ) : List (ℕ × Bool) := nthL [] C.chs c
def Cert.partP (p : List (ℤ × ℤ) × List Sec) : ℕ := ap C.tab (sumL p.2 fun s => secP C.tab C.H s) p.1
def Cert.tgP (p : List (ℤ × ℤ) × List (List ℕ × ℤ × ℤ)) : ℕ := ap C.tab (sumL p.2 fun t => putL C.tab (rz t.2) t.1) p.1
def Cert.vP : ℕ := Nat.add (sumL C.parts C.partP) (sumL C.tp C.tgP)
def Cert.vT : ℕ := Nat.mul (Nat.mul (Nat.add (lenL C.parts) (lenL C.tp)) (Nat.mul 13 nC)) Th
def Cert.vN : ℕ := Nat.add (sumL C.parts fun p => apN (sumL p.2 fun s => secN C.H s) p.1) (sumL C.tp fun p => apN (sumL p.2 fun t => nmz t.2) p.1)
def Cert.chk1 : Bool := sel autOK (sel (allL C.chs chOK) (sel (allL C.parts fun p => allL p.2 fun s => secOK s (lenL C.chs))
  (allL C.tp fun p => allL p.2 fun t => sel (Nat.ble (lenL t.1) 7) (allL t.1 fun j => blt j 36) false) false) false) false
def Cert.chkT : Bool := sel (blt C.vT (Nat.pow 2 kK)) (sel (allL C.parts fun p => sel (blt (sumL p.2 fun s => secT C.tab s) (Nat.pow 2 kK)) (blt (Nat.mul 8 (sumL p.2 fun s => secN C.H s)) rho) false)
  (sel (allL C.tp fun p => sel (blt (Nat.mul (lenL p.2) Th) (Nat.pow 2 kK)) (blt (Nat.mul 8 (sumL p.2 fun t => nmz t.2)) rho) false) (blt (Nat.mul 64 C.vN) rho) false) false) false
def err2 (d a b : ℕ) : ℕ := sel (sel (Nat.beq (res (half kap) (half kap) a b) d) (blt (Nat.mul 4 (Nat.add (absd a (half kap)) (Nat.mul 3 (absd b (half kap))))) rho) false)
  (Nat.add (absd (Nat.add (Nat.mul a kP) (Nat.mul b sP)) (Nat.add (Nat.mul (half kap) kP) (Nat.mul (half kap) sP))) (absd b (half kap))) (BIG nC)
/-- bound (in units of `1/kP`) for the absolute value of the small number with residue `d` -/
def err (d : ℕ) : ℕ := force (Nat.mod (Nat.add d (half kap)) rho) fun a => force (Nat.div (Nat.add d (half kap)) rho) fun b =>
  sel (blt b (half kap)) (err2 d a (Nat.add b (half kap))) (err2 d (Nat.add a 5) (Nat.sub b (half kap)))
/-- the L1 norm of the residual, in units of `1/kP`; an exact certificate has the value 0 -/
def Cert.resid : ℕ := force (nfV C.tab C.vP) fun P => sel (blt P (BIG nC)) (sumD (fun _ d => force (Nat.mod d Th) fun d => sel (Nat.beq d 0) 0 (err d)) lC P 0) (BIG nC)
/-- the final test: the residual is at most `eps / kP` -/
def Cert.chk2 (eps : ℕ) : Bool := sel (Nat.ble C.resid eps) (blt eps (BIG nC)) false
end

/-! the target of a window: `S (y(M) - cz(M) Gzz / 5 - ct(M) Gt / 10 + |G|^2 / 10 - energy)`; the scalar products of the star vectors enter through the orbits of pairs -/
/-- class of an ordered pair of vertices: 0 equal, 1 antipodes, 2 neighbours, 3 distance two -/
def pcl (u v : ℕ) : ℕ := sel (Nat.beq u v) 0 (sel (Nat.beq (adjb u v) 1) 2 (sel (Nat.beq (nib 0x89ab45670123 v) u) 1 3))
/-- representative pair `(0, prt i)` of the class `i` -/
def prt (i : ℕ) : ℕ := nib 0x1230 i
/-- `sum over pairs of n_u.n_v (letter u, letter v)` on the average: weights 1, -1, -sqrt5, sqrt5 -/
def orbL (c d : ℕ) : List (List ℕ × ℤ × ℤ) := [([c, d], 1, 0), ([c, Nat.add 9 d], -1, 0), ([c, Nat.add 6 d], 0, -1), ([c, Nat.add 3 d], 0, 1)]
/-- products of the weights `(1, -1, -sqrt5, sqrt5)` of the first pair with `5 n_u.n_v` of the second pair -/
def wq : List (List (ℤ × ℤ)) := [[(5, 0), (-5, 0), (0, -1), (0, 1)], [(-5, 0), (5, 0), (0, 1), (0, -1)], [(0, -5), (0, 5), (5, 0), (-5, 0)], [(0, 5), (0, -5), (-5, 0), (5, 0)]]
/-- a product of two forms: letters `(a, 0), (b, prt i), (c, u), (d, v)` -/
def qF (a b c d : ℕ) : List (List ℕ × ℤ × ℤ) := Nat.rec [] (fun i ih => Nat.rec ih (fun u ih => Nat.rec ih (fun v ih =>
  (force (Nat.add (Nat.mul 3 (prt i)) b) fun j => force (Nat.add (Nat.mul 3 u) c) fun k => force (Nat.add (Nat.mul 3 v) d) fun l => ([a, j, k, l], nthL (0, 0) (nthL [] wq i) (pcl u v))) :: ih) 12) 12) 4
/-- negative target: `pY, pZ, pT` are polynomials in `M`, `kG` and `kE` integers -/
def tgW (pY pZ pT : List (ℤ × ℤ)) (kG kE : ℤ) : List (List (ℤ × ℤ) × List (List ℕ × ℤ × ℤ)) :=
  [(pY, [([], 1, 0)]), (pZ, orbL 0 0), (pT, orbL 1 2), ([(2 * kG, 0)], qF 0 0 0 0), ([(kG, 0)], qF 1 2 1 2), ([(4 * kG, 0)], qF 0 1 0 2), ([(kG, 0)], qF 1 1 2 2),
    ([(kE, 0)], [([0, 6], 1, 0), ([1, 8], 1, 0)])]
end
end IcoSOS

namespace IcoSOS
open Finset

/-! ## 2. Loops -/

theorem sumR_eq (n : ℕ) (f : ℕ → ℕ) : sumR n f = ∑ i ∈ range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sum_range_succ, ← ih]; exact Nat.add_comm (f n) (sumR n f)

theorem sumL_eq {α : Type} (l : List α) (f : α → ℕ) : sumL l f = (l.map f).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, List.sum_cons, ← ih]; rfl

@[simp] theorem sel_true {α : Type} (x y : α) : sel true x y = x := rfl
@[simp] theorem sel_false {α : Type} (x y : α) : sel false x y = y := rfl

theorem sel_and {a b : Bool} : sel a b false = true ↔ a = true ∧ b = true := by cases a <;> simp

theorem allR_iff (n : ℕ) (f : ℕ → Bool) : allR n f = true ↔ ∀ i < n, f i = true := by
  induction n with
  | zero => simp [allR]
  | succ n ih => exact (sel_and (a := f n) (b := allR n f)).trans (by rw [ih, Nat.forall_lt_succ_right, and_comm])

theorem allL_iff {α : Type} (l : List α) (f : α → Bool) : allL l f = true ↔ ∀ a ∈ l, f a = true := by
  induction l with
  | nil => simp [allL]
  | cons a l ih => exact (sel_and (a := f a) (b := allL l f)).trans (by rw [ih, List.forall_mem_cons])

theorem force_eq {α : Type} (n : ℕ) (k : ℕ → α) : force n k = k n := by cases n <;> rfl

theorem lenL_eq {α : Type} (l : List α) : lenL l = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.length_cons, ← ih]; rfl

theorem blt_iff {a b : ℕ} : blt a b = true ↔ a < b := Iff.of_eq Nat.ble_eq

theorem shl_eq (a n : ℕ) : shl a n = a * 2 ^ n := Nat.shiftLeft_eq a n

theorem dig_eq (w x i : ℕ) : dig w x i = x / 2 ^ (w * i) % 2 ^ w := by
  change (x >>> (w * i)) % 2 ^ w = _
  rw [Nat.shiftRight_eq_div_pow]

/-! ## 3. Digits -/

theorem digit (w : ℕ) (i : ℕ) : ∀ (n : ℕ) (d : ℕ → ℕ), (∀ j < n, d j < 2 ^ w) → i < n →
    dig w (∑ j ∈ range n, d j * 2 ^ (w * j)) i = d i := by
  have e : ∀ m (d : ℕ → ℕ), ∑ j ∈ range (m + 1), d j * 2 ^ (w * j) = d 0 + 2 ^ w * ∑ j ∈ range m, d (j + 1) * 2 ^ (w * j) := fun m d => by
    rw [sum_range_succ', add_comm, mul_sum, mul_zero, pow_zero, mul_one]
    exact congrArg _ (sum_congr rfl fun j _ => by rw [mul_add, pow_add]; ring)
  induction i with
  | zero =>
    rintro (_ | m) d h hi
    · omega
    rw [dig_eq, e, mul_zero, pow_zero, Nat.div_one, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (h 0 hi)]
  | succ i ih =>
    rintro (_ | m) d h hi
    · omega
    have h1 := ih m (fun j => d (j + 1)) (fun j hj => h (j + 1) (by omega)) (by omega)
    rw [dig_eq] at h1 ⊢
    rw [e, show w * (i + 1) = w + w * i by ring, pow_add, ← Nat.div_div_eq_div_mul,
      Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt (h 0 (by omega)), zero_add]
    exact h1

theorem sumD_eq (f : ℕ → ℕ → ℕ) (dep : ℕ) : ∀ P lo, P < 2 ^ (kK * 2 ^ dep) →
    sumD f dep P lo = ∑ i ∈ range (2 ^ dep), f (lo + i) (dig kK P i) := by
  induction dep with
  | zero =>
    intro P lo h
    rw [pow_zero, mul_one] at h
    rw [pow_zero, sum_range_one, dig_eq, mul_zero, pow_zero, Nat.div_one, Nat.mod_eq_of_lt h]
    rfl
  | succ d ih =>
    intro P lo h
    have e : sumD f (d + 1) P lo = sumD f d (P % 2 ^ (kK * 2 ^ d)) lo + sumD f d (P >>> (kK * 2 ^ d)) (lo + 2 ^ d) := rfl
    rw [pow_succ, mul_two, mul_add, pow_add] at h
    rw [e, Nat.shiftRight_eq_div_pow, ih _ _ (Nat.mod_lt _ (by positivity)), ih _ _ (Nat.div_lt_of_lt_mul h), pow_succ, mul_two, sum_range_add]
    refine congrArg₂ _ (sum_congr rfl fun i hi => ?_) (sum_congr rfl fun i _ => ?_)
    · obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le (show i + 1 ≤ 2 ^ d from mem_range.mp hi)
      rw [dig_eq, dig_eq, show kK * 2 ^ d = kK * i + (kK + kK * s) by rw [hs]; ring, pow_add, Nat.mod_mul_right_div_self, pow_add, Nat.mod_mul_right_mod]
    · rw [add_assoc, dig_eq, dig_eq, Nat.div_div_eq_div_mul, ← pow_add, ← mul_add]

/-! ## 4. The ring of the coefficients and its residues -/

abbrev R5 := Zsqrtd 5

theorem rho_sq : ((rho : ℕ) : ZMod Th) * ((rho : ℕ) : ZMod Th) = ((5 : ℤ) : ZMod Th) := by
  rw [← Nat.cast_mul, show rho * rho = Th + 5 by decide +kernel, Nat.cast_add, ZMod.natCast_self, zero_add]
  norm_num

/-- the residue: `sqrt5` goes to `rho` -/
def piR : R5 →+* ZMod Th := Zsqrtd.lift ⟨((rho : ℕ) : ZMod Th), rho_sq⟩

theorem piR_apply (x : R5) : piR x = ((x.re + x.im * (rho : ℤ) : ℤ) : ZMod Th) := by
  simp [piR, Zsqrtd.lift]

noncomputable def toR : R5 →+* ℝ := Zsqrtd.lift ⟨Real.sqrt 5, by rw [Real.mul_self_sqrt (by norm_num)]; norm_num⟩

theorem toR_apply (x : R5) : toR x = (x.re : ℝ) + x.im * Real.sqrt 5 := by
  simp [toR, Zsqrtd.lift]

/-- a norm on the coefficients -/
def nm (x : R5) : ℕ := x.re.natAbs + 3 * x.im.natAbs

theorem nm_one : nm 1 = 1 := rfl

theorem nm_neg (x : R5) : nm (-x) = nm x := by simp [nm]

theorem nm_add (x y : R5) : nm (x + y) ≤ nm x + nm y := by
  simp only [nm, Zsqrtd.re_add, Zsqrtd.im_add]
  omega

theorem nm_mul (x y : R5) : nm (x * y) ≤ nm x * nm y := by
  have h1 := Int.natAbs_add_le (x.re * y.re) (5 * x.im * y.im)
  have h2 := Int.natAbs_add_le (x.re * y.im) (x.im * y.re)
  simp only [Int.natAbs_mul, show Int.natAbs 5 = 5 from rfl] at h1 h2
  simp only [nm, Zsqrtd.re_mul, Zsqrtd.im_mul]
  nlinarith [Nat.zero_le (x.im.natAbs * y.im.natAbs)]

theorem nm_sum {ι : Type} (s : Finset ι) (f : ι → R5) : nm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, nm (f i) :=
  le_sum_of_subadditive nm (by simp [nm]) nm_add s f

/-- the residue determines small numbers -/
theorem piR_inj {x : R5} (h : piR x = 0) (hs : 2 * nm x < rho) : x = 0 := by
  rw [piR_apply, ZMod.intCast_zmod_eq_zero_iff_dvd] at h
  obtain ⟨k, h⟩ := h
  simp only [nm, rho, Th] at h hs
  have h1 : k = 0 := by omega
  rw [h1] at h
  exact Zsqrtd.ext (by change x.re = 0; omega) (by change x.im = 0; omega)

theorem piR_inj' {x y : R5} (h : piR x = piR y) (hx : 4 * nm x < rho) (hy : 4 * nm y < rho) : x = y := by
  have h1 := nm_add x (-y)
  rw [nm_neg] at h1
  exact add_neg_eq_zero.mp (piR_inj (by rw [map_add, map_neg, h, add_neg_cancel]) (by omega))

theorem Th_pos : 0 < Th := by decide +kernel

theorem res_cast (oa ob a b : ℕ) (ha : oa ≤ Th) (hb : ob ≤ Th) :
    ((res oa ob a b : ℕ) : ZMod Th) = piR ⟨(a : ℤ) - oa, (b : ℤ) - ob⟩ := by
  change (((a + (Th - oa) + rho * (b + (Th - ob))) % Th : ℕ) : ZMod Th) = _
  rw [ZMod.natCast_mod, piR_apply]
  push_cast [Nat.cast_sub ha, Nat.cast_sub hb]
  simp only [ZMod.natCast_self]
  ring

theorem modTh (d : ℕ) : ((Nat.mod d Th : ℕ) : ZMod Th) = (d : ZMod Th) := ZMod.natCast_mod d Th

/-! ## 5. Letters, monomials and the average over the automorphisms -/

/-- the vertex of a letter -/
def vx (j : ℕ) : Fin 12 := Fin.ofNat 12 (j / 3)

/-- value of a letter: `z`, `w` or the conjugate of `w` -/
noncomputable def vl (z : Fin 12 → ℝ) (w : Fin 12 → ℂ) (j : ℕ) : ℂ :=
  if j % 3 = 0 then (z (vx j) : ℂ) else if j % 3 = 1 then w (vx j) else starRingEnd ℂ (w (vx j))

noncomputable def ev (z : Fin 12 → ℝ) (w : Fin 12 → ℂ) (l : List ℕ) : ℂ := (l.map (vl z w)).prod

def AdjP (g : Equiv.Perm (Fin 12)) : Prop := ∀ u v : Fin 12, adjb (g u).val (g v).val = adjb u.val v.val

open Classical in
/-- the automorphisms of the graph -/
noncomputable def Aut : Finset (Equiv.Perm (Fin 12)) := univ.filter AdjP

theorem mem_Aut {g : Equiv.Perm (Fin 12)} : g ∈ Aut ↔ AdjP g := by simp [Aut]

theorem one_mem_Aut : (1 : Equiv.Perm (Fin 12)) ∈ Aut := mem_Aut.mpr fun _ _ => rfl

theorem card_Aut_pos : 0 < (Aut.card : ℝ) := by
  exact_mod_cast Finset.card_pos.mpr ⟨1, one_mem_Aut⟩

theorem sum_Aut_mul {h : Equiv.Perm (Fin 12)} (hh : h ∈ Aut) (F : Equiv.Perm (Fin 12) → ℝ) :
    ∑ g ∈ Aut, F (g * h) = ∑ g ∈ Aut, F g := by
  have H := mem_Aut.mp hh
  refine sum_equiv (Equiv.mulRight h) (fun g => ?_) fun _ _ => rfl
  rw [mem_Aut, mem_Aut]
  exact ⟨fun G u v => (G (h u) (h v)).trans (H u v), fun G u v => by simpa using (G (h⁻¹ u) (h⁻¹ v)).trans (H (h⁻¹ u) (h⁻¹ v)).symm⟩

/-- average (sum over the automorphisms) of the real part of a monomial -/
noncomputable def A (z : Fin 12 → ℝ) (w : Fin 12 → ℂ) (l : List ℕ) : ℝ := ∑ g ∈ Aut, (ev (z ∘ g) (w ∘ g) l).re

section
variable (z : Fin 12 → ℝ) (w : Fin 12 → ℂ)

theorem ev_nil : ev z w [] = 1 := rfl
theorem ev_cons (j : ℕ) (l : List ℕ) : ev z w (j :: l) = vl z w j * ev z w l := by simp [ev]
theorem ev_append (l l' : List ℕ) : ev z w (l ++ l') = ev z w l * ev z w l' := by simp [ev]

theorem A_perm {l l' : List ℕ} (h : l.Perm l') : A z w l = A z w l' :=
  sum_congr rfl fun g _ => by rw [ev, ev, (h.map (vl (z ∘ g) (w ∘ g))).prod_eq]

/-! digits of letters -/

theorem dm (v : ℕ) {c : ℕ} (hc : c < 3) : (3 * v + c) / 3 = v ∧ (3 * v + c) % 3 = c := by omega

theorem mod3 (j : ℕ) : j % 3 < 3 := Nat.mod_lt _ (by norm_num)

theorem tw_lt (b c : ℕ) (hc : c < 3) : tw b c < 3 := by
  unfold tw
  cases Nat.beq b 0
  · exact mod3 _
  · exact hc

theorem cjL_def (j : ℕ) : cjL j = 3 * (j / 3) + tw 1 (j % 3) := rfl
theorem act_def (r j : ℕ) : act r j = 3 * vp (r % 120) (j / 3) + tw (r / 120) (j % 3) := rfl

theorem vx_of (v : Fin 12) (c : ℕ) (hc : c < 3) : vx (3 * v.val + c) = v := by
  apply Fin.ext
  change (3 * v.val + c) / 3 % 12 = v.val
  omega

theorem vl_of (b : ℕ) {c : ℕ} (hc : c < 3) :
    vl z w (3 * b + c) = if c = 0 then (z (vx (3 * b)) : ℂ) else if c = 1 then w (vx (3 * b)) else starRingEnd ℂ (w (vx (3 * b))) := by
  rw [vl, (dm b hc).2, vx, (dm b hc).1, vx, Nat.mul_div_cancel_left b (by norm_num)]

/-! complex conjugation of letters -/

theorem vl_cjL (j : ℕ) : vl z w (cjL j) = starRingEnd ℂ (vl z w j) := by
  have hc := mod3 j
  rw [cjL_def, vl_of z w _ (tw_lt 1 _ hc)]
  conv_rhs => rw [← Nat.div_add_mod j 3, vl_of z w _ hc]
  generalize j % 3 = c at hc ⊢
  interval_cases c <;> simp [show tw 1 0 = 0 from rfl, show tw 1 1 = 2 from rfl, show tw 1 2 = 1 from rfl]

theorem ev_cjL (l : List ℕ) : ev z w (l.map cjL) = starRingEnd ℂ (ev z w l) := by
  induction l with
  | nil => simp [ev_nil]
  | cons j l ih => rw [List.map_cons, ev_cons, ih, vl_cjL, ev_cons, map_mul]

/-! action of the group of order 240 on letters -/

/-- the permutation belonging to an index -/
def IsPerm (r : ℕ) (σ : Equiv.Perm (Fin 12)) : Prop := σ ∈ Aut ∧ ∀ v : Fin 12, (σ v).val = vp r v.val

theorem adj_rows : ∀ u v : Fin 12, (∀ x : Fin 12, adjb u.val x.val = adjb v.val x.val) → u = v := by
  decide +kernel

theorem exists_perm (h : autOK = true) {r : ℕ} (hr : r < 120) : ∃ σ, IsPerm r σ := by
  have h1 := fun u hu => sel_and.mp ((allR_iff _ _).mp ((allR_iff _ _).mp h r hr) u hu)
  have h3 : ∀ u v : Fin 12, adjb (vp r u.val) (vp r v.val) = adjb u.val v.val := fun u v =>
    Nat.eq_of_beq_eq_true ((allR_iff _ _).mp (h1 u.val u.isLt).2 v.val v.isLt)
  let f : Fin 12 → Fin 12 := fun u => ⟨vp r u.val, blt_iff.mp (h1 u.val u.isLt).1⟩
  have hf : Function.Injective f := fun u v huv => adj_rows u v fun x => by
    rw [← h3 u x, ← h3 v x, show vp r u.val = vp r v.val from congrArg Fin.val huv]
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf), mem_Aut.mpr h3, fun v => rfl⟩

theorem act_lt (h : autOK = true) {r j : ℕ} (hj : j < 36) : act r j < 36 := by
  obtain ⟨σ, hσ⟩ := exists_perm h (Nat.mod_lt r (show 0 < 120 by norm_num))
  have h1 := hσ.2 ⟨j / 3, by omega⟩
  have h2 := tw_lt (r / 120) _ (mod3 j)
  rw [act_def]
  dsimp only at h1
  omega

theorem vl_act {r j : ℕ} (hj : j < 36) {σ : Equiv.Perm (Fin 12)} (hσ : IsPerm (r % 120) σ) :
    vl z w (act r j) = if r / 120 = 0 then vl (z ∘ σ) (w ∘ σ) j else starRingEnd ℂ (vl (z ∘ σ) (w ∘ σ) j) := by
  have hc := mod3 j
  have e : vp (r % 120) (j / 3) = (σ (vx j)).val := by
    rw [hσ.2]; congr 1; change j / 3 = j / 3 % 12; omega
  rw [act_def, e, vl_of z w _ (tw_lt _ _ hc), show vx (3 * (σ (vx j)).val) = σ (vx j) from vx_of _ 0 (by norm_num), vl]
  generalize j % 3 = c at hc ⊢
  rcases r / 120 with _ | b
  · rw [if_pos rfl]; rfl
  · rw [if_neg (Nat.succ_ne_zero b), show tw (b + 1) c = tw 1 c from rfl]
    interval_cases c <;> simp [show tw 1 0 = 0 from rfl, show tw 1 1 = 2 from rfl, show tw 1 2 = 1 from rfl]

theorem ev_act {r : ℕ} {l : List ℕ} (hl : ∀ j ∈ l, j < 36) {σ : Equiv.Perm (Fin 12)} (hσ : IsPerm (r % 120) σ) :
    ev z w (l.map (act r)) = if r / 120 = 0 then ev (z ∘ σ) (w ∘ σ) l else starRingEnd ℂ (ev (z ∘ σ) (w ∘ σ) l) := by
  induction l with
  | nil => simp [ev_nil]
  | cons j l ih =>
    rw [List.map_cons, ev_cons, ih fun j hj => hl j (List.mem_cons_of_mem _ hj), vl_act z w (hl j List.mem_cons_self) hσ, ev_cons]
    split_ifs
    · rfl
    · rw [map_mul]

theorem A_act (h : autOK = true) (r : ℕ) {l : List ℕ} (hl : ∀ j ∈ l, j < 36) : A z w (l.map (act r)) = A z w l := by
  obtain ⟨σ, hσ⟩ := exists_perm h (Nat.mod_lt r (show 0 < 120 by norm_num))
  refine (sum_congr rfl fun g _ => ?_).trans (sum_Aut_mul hσ.1 fun g => (ev (z ∘ g) (w ∘ g) l).re)
  rw [ev_act _ _ hl hσ]
  split_ifs
  · rfl
  · rw [Complex.conj_re]; rfl

/-! composition -/

theorem tst {f : ℕ} {P : ℕ → Bool} (h : sel (blt f 120) (sel (allR 12 P) f 1000) 1000 < 240) :
    sel (blt f 120) (sel (allR 12 P) f 1000) 1000 = f ∧ f < 120 ∧ ∀ v < 12, P v = true := by
  cases h1 : blt f 120
  · rw [h1, sel_false] at h; omega
  cases h2 : allR 12 P
  · rw [h1, h2, sel_true, sel_false] at h; omega
  exact ⟨rfl, blt_iff.mp h1, (allR_iff _ _).mp h2⟩

theorem cmp_spec {k q : ℕ} (h : cmp k q < 240) : cmp k q < 120 ∧ ∀ v < 12, vp (cmp k q) v = vp k (vp q v) := by
  unfold cmp at h ⊢
  rw [force_eq] at h ⊢
  obtain ⟨e, h1, h2⟩ := tst h
  rw [e]; exact ⟨h1, fun v hv => Nat.eq_of_beq_eq_true (h2 v hv)⟩

theorem dvd_spec {q f : ℕ} (h : dvd q f < 240) : dvd q f < 120 ∧ ∀ v < 12, vp f v = vp q (vp (dvd q f) v) := by
  unfold dvd at h ⊢
  rw [force_eq] at h ⊢
  obtain ⟨e, h1, h2⟩ := tst h
  rw [e]; exact ⟨h1, fun v hv => Nat.eq_of_beq_eq_true (h2 v hv)⟩

theorem tw_tw : ∀ b < 2, ∀ b' < 2, ∀ c < 3, tw b (tw b' c) = tw ((b + b') % 2) c := by decide +kernel

theorem act_act (r k j : ℕ) :
    act r (act k j) = 3 * vp (r % 120) (vp (k % 120) (j / 3)) + tw (r / 120) (tw (k / 120) (j % 3)) := by
  have h := dm (vp (k % 120) (j / 3)) (tw_lt (k / 120) _ (mod3 j))
  rw [act_def r, act_def k, h.1, h.2]

theorem gm_act {a k j : ℕ} (ha : a < 240) (hk : k < 240) (hj : j < 36) (hg : gm a k < 240) :
    act (gm a k) j = act a (act k j) := by
  have e : gm a k = cmp (a % 120) (k % 120) + 120 * ((a / 120 + k / 120) % 2) := rfl
  obtain ⟨h2, h3⟩ := cmp_spec (show cmp (a % 120) (k % 120) < 240 by omega)
  rw [act_act, tw_tw _ (by omega) _ (by omega) _ (mod3 j), ← h3 _ (by omega), act_def, e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h2,
    Nat.add_mul_div_left _ _ (by norm_num), Nat.div_eq_of_lt h2, zero_add]

theorem rix_act {k q q' j : ℕ} (hq : q < 120) (hq' : q' < 120) (hj : j < 36)
    (hr : rix k q q' < 240) : act q (act (rix k q q') j) = act k (act q' j) := by
  have e : rix k q q' = sel (blt (cmp (k % 120) q') 120) (dvd q (cmp (k % 120) q') + 120 * (k / 120)) 1000 := by
    unfold rix; rw [force_eq]; rfl
  cases h1 : blt (cmp (k % 120) q') 120
  · rw [e, h1, sel_false] at hr; omega
  rw [h1, sel_true] at e
  have h2 := blt_iff.mp h1
  obtain ⟨-, h3⟩ := cmp_spec (show cmp (k % 120) q' < 240 by omega)
  obtain ⟨h4, h5⟩ := dvd_spec (show dvd q (cmp (k % 120) q') < 240 by omega)
  rw [act_act, act_act, Nat.mod_eq_of_lt hq, Nat.mod_eq_of_lt hq', Nat.div_eq_of_lt hq, Nat.div_eq_of_lt hq', ← h3 _ (by omega), h5 _ (by omega), e,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h4, Nat.add_mul_div_left _ _ (by norm_num), Nat.div_eq_of_lt h4, zero_add]
  rfl

theorem tw_comm : ∀ b < 2, ∀ c < 3, tw b (tw 1 c) = tw 1 (tw b c) := by decide +kernel

theorem act_cjL {r j : ℕ} (hr : r < 240) : act r (cjL j) = cjL (act r j) := by
  have h1 := dm (j / 3) (tw_lt 1 _ (mod3 j))
  have h2 := dm (vp (r % 120) (j / 3)) (tw_lt (r / 120) _ (mod3 j))
  rw [act_def, cjL_def, cjL_def, act_def, h1.1, h1.2, h2.1, h2.2, tw_comm _ (by omega) _ (mod3 j)]

theorem cjL_lt {j : ℕ} (hj : j < 36) : cjL j < 36 := by
  have h1 := tw_lt 1 _ (mod3 j)
  rw [cjL_def]; omega

/-! three properties of the average -/

theorem A_mulM (l : List ℕ) : ∑ v ∈ range 12, A z w (3 * v :: l) = (∑ v, z v) * A z w l := by
  have e : ∀ v : Fin 12, A z w (3 * v.val :: l) = ∑ g ∈ Aut, z (g v) * (ev (z ∘ g) (w ∘ g) l).re := fun v => sum_congr rfl fun g _ => by
    have h : vl (z ∘ g) (w ∘ g) (3 * v.val) = ((z ∘ g) (vx (3 * v.val)) : ℝ) := vl_of _ _ v.val (c := 0) (by norm_num)
    rw [ev_cons, h, show vx (3 * v.val) = v from vx_of v 0 (by norm_num), Complex.re_ofReal_mul]; rfl
  rw [Finset.sum_range fun v => A z w (3 * v :: l), sum_congr rfl fun v _ => e v, sum_comm, A, mul_sum]
  exact sum_congr rfl fun g _ => by rw [← sum_mul, Equiv.sum_comp g z]

theorem A_rel (hu : ∀ v, z v ^ 2 + Complex.normSq (w v) = 1) {a : ℕ} (ha : a % 3 = 1) (l : List ℕ) :
    A z w (a :: (a + 1) :: l) = A z w l - A z w ((a - 1) :: (a - 1) :: l) := by
  obtain ⟨b, rfl⟩ : ∃ b, a = 3 * b + 1 := ⟨a / 3, by omega⟩
  unfold A
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun g _ => ?_
  have h := hu (g (vx (3 * b)))
  rw [ev_cons, ev_cons, ev_cons, ev_cons, vl_of _ _ b (c := 1) (by norm_num), vl_of _ _ b (c := 2) (by norm_num), show 3 * b + 1 - 1 = 3 * b + 0 from rfl,
    vl_of _ _ b (c := 0) (by norm_num), if_neg one_ne_zero, if_pos rfl, if_neg two_ne_zero, if_neg (by norm_num), if_pos rfl, ← mul_assoc, ← mul_assoc]
  simp only [Function.comp_apply]
  rw [Complex.mul_conj, ← Complex.ofReal_mul, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  linear_combination (ev (z ∘ g) (w ∘ g) l).re * h

theorem A_abs (hu : ∀ v, z v ^ 2 + Complex.normSq (w v) = 1) (l : List ℕ) : |A z w l| ≤ Aut.card := by
  have h1 : ∀ (g : Equiv.Perm (Fin 12)) (j : ℕ), ‖vl (z ∘ g) (w ∘ g) j‖ ≤ 1 := fun g j => by
    have h2 := hu (g (vx j))
    rw [Complex.normSq_eq_norm_sq] at h2
    have h3 : ‖w (g (vx j))‖ ≤ 1 := by nlinarith [sq_nonneg (z (g (vx j)))]
    have h4 : |z (g (vx j))| ≤ 1 := by rw [← sq_abs] at h2; nlinarith [sq_nonneg ‖w (g (vx j))‖]
    unfold vl
    split_ifs <;> simpa
  have h5 : ∀ g : Equiv.Perm (Fin 12), ‖ev (z ∘ g) (w ∘ g) l‖ ≤ 1 := fun g => by
    induction l with
    | nil => simp [ev_nil]
    | cons j l ih => rw [ev_cons, norm_mul]; exact mul_le_one₀ (h1 g j) (norm_nonneg _) ih
  exact (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ 1 fun g _ => (Complex.abs_re_le_norm _).trans (h5 g)).trans (by simp))

end

/-- the coefficient `a + b sqrt5` -/
def cz (c : ℤ × ℤ) : R5 := ⟨c.1, c.2⟩

/-- value of a polynomial in `M` -/
noncomputable def evP (p : List (ℤ × ℤ)) (M : ℝ) : ℝ := match p with
  | [] => 0
  | c :: p => toR (cz c) + M * evP p M

/-- value of the negative target of a certificate -/
noncomputable def Cert.tval (C : Cert) (z : Fin 12 → ℝ) (w : Fin 12 → ℂ) : ℝ :=
  (C.tp.map fun p => evP p.1 (∑ v, z v) * (p.2.map fun t => toR (cz t.2) * A z w t.1).sum).sum

/-- Soundness of the checker: for unit configurations with nonnegative multipliers the negative target is at most the bound for the residual. -/
def SoundStmt : Prop :=
  ∀ (C : Cert) (z : Fin 12 → ℝ) (w : Fin 12 → ℂ) (eps : ℕ), C.chk1 = true → C.chkT = true → C.chk2 eps = true →
    (∀ v, z v ^ 2 + Complex.normSq (w v) = 1) → (∀ p ∈ C.parts, 0 ≤ evP p.1 (∑ v, z v)) → C.tval z w * kP ≤ Aut.card * eps

/-- the component of a spin along the field -/
noncomputable def zS (s : Fin 12 → EuclideanSpace ℝ (Fin 3)) (v : Fin 12) : ℝ := s v 2
/-- the planar component of a spin as a complex number -/
noncomputable def wS (s : Fin 12 → EuclideanSpace ℝ (Fin 3)) (v : Fin 12) : ℂ := ⟨s v 0, s v 1⟩

open OMA.S_heisenberg_icosahedron_single_metamagnetic_transition in
/-- Value of the target `tgW` for a spin configuration. -/
def TvalStmt : Prop :=
  ∀ (C : Cert) (pY pZ pT : List (ℤ × ℤ)) (kG kE : ℤ) (s : Fin 12 → EuclideanSpace ℝ (Fin 3)), C.tp = tgW pY pZ pT kG kE → (∀ v, ‖s v‖ = 1) →
    C.tval (zS s) (wS s) = Aut.card * (evP pY (LowB.mag s ez) + 4 / 3 * evP pZ (LowB.mag s ez) * LowB.Gm s 2 2
      + 4 / 3 * evP pT (LowB.mag s ez) * (LowB.Gm s 0 0 + LowB.Gm s 1 1) + 640 / 3 * kG * ∑ i, ∑ j, LowB.Gm s i j ^ 2 + kE / 30 * energy 0 s)

end IcoSOS

namespace IcoSOS
open Finset

/-! ## 6. Codes of monomials -/

theorem codeL_def (B : ℕ) (l : List ℕ) : codeL B l = (l.map fun j => B ^ j).sum := sumL_eq _ _

theorem codeL_count (w N : ℕ) (l : List ℕ) (h : ∀ j ∈ l, j < N) :
    codeL (2 ^ w) l = ∑ j ∈ range N, l.count j * 2 ^ (w * j) := by
  induction l with
  | nil => simp [codeL_def]
  | cons a t ih =>
    change (2 ^ w) ^ a + codeL (2 ^ w) t = _
    rw [ih fun j hj => h j (List.mem_cons_of_mem _ hj)]
    simp [List.count_cons, add_mul, sum_add_distrib, h a List.mem_cons_self, ← pow_mul, add_comm]

theorem code_perm (w : ℕ) {l l' : List ℕ} (h : l.length < 2 ^ w) (h' : l'.length < 2 ^ w)
    (e : codeL (2 ^ w) l = codeL (2 ^ w) l') : l.Perm l' := by
  rw [List.perm_iff_count]
  intro a
  have hN : ∀ j ∈ l ++ l' ++ [a], j < (l ++ l' ++ [a]).sum + 1 := fun j hj => Nat.lt_succ_of_le (List.single_le_sum (by simp) _ hj)
  have d : ∀ k : List ℕ, k.length < 2 ^ w → (∀ j ∈ k, j ∈ l ++ l' ++ [a]) → dig w (codeL (2 ^ w) k) a = k.count a := fun k hk hs => by
    rw [codeL_count w _ k fun j hj => hN j (hs j hj)]
    exact digit w a _ (fun j => k.count j) (fun j _ => lt_of_le_of_lt List.count_le_length hk) (hN a (by simp))
  rw [← d l h (by simp +contextual), ← d l' h' (by simp +contextual), e]

theorem IL_def (l : List ℕ) : IL l = ∑ r ∈ range 240, codeL 8 (l.map (act r)) * 2 ^ (wW * r) := by
  induction l with
  | nil => simp [IL, sumL_eq, codeL_def]
  | cons a t ih =>
    change PK a + IL t = _
    rw [ih, PK, sumR_eq, ← sum_add_distrib]
    refine sum_congr rfl fun r _ => ?_
    rw [shl_eq]
    exact (add_mul _ _ _).symm

theorem dig_IL (h : autOK = true) {l : List ℕ} (hl : ∀ j ∈ l, j < 36) (hn : l.length ≤ 7) {r : ℕ} (hr : r < 240) :
    dig wW (IL l) r = codeL 8 (l.map (act r)) := by
  rw [IL_def]
  refine digit wW r 240 (fun r => codeL 8 (l.map (act r))) (fun r _ => ?_) hr
  have h1 : (l.map fun j => 8 ^ act r j).sum ≤ (l.map fun j => 8 ^ act r j).length • 8 ^ 35 := List.sum_le_card_nsmul _ _ fun x hx => by
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
    exact Nat.pow_le_pow_right (by norm_num) (Nat.le_of_lt_succ (act_lt h (hl j hj)))
  rw [List.length_map, smul_eq_mul] at h1
  rw [codeL_def, List.map_map]
  exact lt_of_le_of_lt (h1.trans (Nat.mul_le_mul_right _ hn)) (by decide +kernel)

theorem code8_perm {l l' : List ℕ} (h : l.length ≤ 7) (h' : l'.length ≤ 7) (e : codeL 8 l = codeL 8 l') : l.Perm l' :=
  code_perm 3 (Nat.lt_succ_of_le h) (Nat.lt_succ_of_le h') e

/-! ## 7. Symmetric forms -/

def sgn (b : Bool) : ℝ := if b then 1 else -1

theorem sgn_xnb (a b : Bool) : sgn a * sgn (xnb a b) = sgn b := by
  cases a <;> cases b <;> simp [sgn, xnb]

theorem enc_inj : Function.Injective enc := by
  rintro ⟨a, s⟩ ⟨b, t⟩ h
  change 2 * a + sel s 1 0 = 2 * b + sel t 1 0 at h
  cases s <;> cases t <;> simp only [sel_true, sel_false] at h <;> first | omega | rw [show a = b by omega]

theorem chOK_spec {ch : List (ℕ × Bool)} (h : chOK ch = true) : (∀ e ∈ ch, e.1 < 240) ∧
    ∀ a ∈ ch, (ch.map fun k => (gm a.1 k.1, xnb a.2 k.2)).Perm ch := by
  obtain ⟨h1, h2⟩ := sel_and.mp h
  obtain ⟨h2, h3⟩ := sel_and.mp h2
  rw [blt_iff, lenL_eq] at h1
  refine ⟨fun e he => blt_iff.mp ((allL_iff _ _).mp h2 e he), fun a ha => ?_⟩
  have h4 := Nat.eq_of_beq_eq_true ((allL_iff _ _).mp h3 a ha)
  rw [sumL_eq, sumL_eq] at h4
  rw [← List.map_perm_map_iff enc_inj, List.map_map]
  refine code_perm 8 (by simpa using h1) (by simpa using h1) ?_
  rw [codeL_def, codeL_def, List.map_map, List.map_map]
  exact h4

theorem re_sum_mul_sum {α : Type} (l l' : List α) (f g : α → ℂ) :
    ((l.map f).sum * (l'.map g).sum).re = (l.map fun a => (l'.map fun b => (f a * g b).re).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have h : (f a * (l'.map g).sum).re = (l'.map fun b => (f a * g b).re).sum := by
      clear ih
      induction l' with
      | nil => simp
      | cons b l' ih => rw [List.map_cons, List.sum_cons, mul_add, Complex.add_re, ih, List.map_cons, List.sum_cons]
    rw [List.map_cons, List.sum_cons, add_mul, Complex.add_re, ih, h, List.map_cons, List.sum_cons]

theorem sum_list_swap {ι α : Type} (s : Finset ι) (l : List α) (f : ι → α → ℝ) :
    ∑ g ∈ s, (l.map (f g)).sum = (l.map fun a => ∑ g ∈ s, f g a).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, sum_add_distrib, ih]

section
variable (z : Fin 12 → ℝ) (w : Fin 12 → ℂ)

/-- the form `sum over the symmetry list of sign * (h . u)` -/
noncomputable def Vf (ch : List (ℕ × Bool)) (u : List ℕ) : ℂ :=
  (ch.map fun e => ((sgn e.2 : ℝ) : ℂ) * ev z w (u.map (act e.1))).sum

/-- average of `Re (conj V_u * V_v)` -/
noncomputable def Sf (ch : List (ℕ × Bool)) (u v : List ℕ) : ℝ :=
  ∑ g ∈ Aut, ((Vf (z ∘ g) (w ∘ g) ch u).re * (Vf (z ∘ g) (w ∘ g) ch v).re + (Vf (z ∘ g) (w ∘ g) ch u).im * (Vf (z ∘ g) (w ∘ g) ch v).im)

theorem Sf_comm (ch : List (ℕ × Bool)) (u v : List ℕ) : Sf z w ch u v = Sf z w ch v u :=
  sum_congr rfl fun g _ => by ring

theorem conj_Vf {ch : List (ℕ × Bool)} (hc : ∀ e ∈ ch, e.1 < 240) (u : List ℕ) :
    starRingEnd ℂ (Vf z w ch u) = (ch.map fun e => ((sgn e.2 : ℝ) : ℂ) * ev z w ((u.map cjL).map (act e.1))).sum := by
  rw [Vf, map_list_sum, List.map_map]
  congr 1
  refine List.map_congr_left fun e he => ?_
  rw [Function.comp_apply, map_mul, Complex.conj_ofReal, ← ev_cjL, List.map_map, List.map_map]
  congr 2
  exact List.map_congr_left fun j _ => (act_cjL (hc e he)).symm

theorem Sf_eq (hA : autOK = true) {ch : List (ℕ × Bool)} (hch : chOK ch = true) {u v : List ℕ} (hu : ∀ j ∈ u, j < 36)
    (hv : ∀ j ∈ v, j < 36) :
    Sf z w ch u v = ch.length * (ch.map fun e => sgn e.2 * A z w (u.map cjL ++ v.map (act e.1))).sum := by
  obtain ⟨hc, hp⟩ := chOK_spec hch
  -- expand the product
  have e1 : Sf z w ch u v = (ch.map fun a => (ch.map fun k =>
      sgn a.2 * sgn k.2 * A z w ((u.map cjL).map (act a.1) ++ v.map (act k.1))).sum).sum := by
    simp only [A, mul_sum, ← sum_list_swap]
    refine sum_congr rfl fun g _ => ?_
    rw [show ∀ x y : ℂ, x.re * y.re + x.im * y.im = (starRingEnd ℂ x * y).re by intro x y; simp, conj_Vf _ _ hc, Vf, re_sum_mul_sum]
    congr 1
    refine List.map_congr_left fun a _ => congrArg _ (List.map_congr_left fun k _ => ?_)
    rw [ev_append, mul_mul_mul_comm, ← Complex.ofReal_mul, Complex.re_ofReal_mul]
  -- every inner sum has the same value
  rw [e1, List.map_congr_left (g := fun _ => (ch.map fun e => sgn e.2 * A z w (u.map cjL ++ v.map (act e.1))).sum), List.map_const',
    List.sum_replicate, nsmul_eq_mul]
  intro a ha
  have hpa := hp a ha
  rw [← ((hpa.map fun k : ℕ × Bool => sgn a.2 * sgn k.2 * A z w ((u.map cjL).map (act a.1) ++ v.map (act k.1))).sum_eq), List.map_map]
  congr 1
  refine List.map_congr_left fun k hk => ?_
  have h2 : v.map (act (gm a.1 k.1)) = (v.map (act k.1)).map (act a.1) := by
    rw [List.map_map]
    exact List.map_congr_left fun j hj => gm_act (hc a ha) (hc k hk) (hv j hj) (hc _ (hpa.subset (List.mem_map_of_mem hk)))
  have h3 : ∀ j ∈ u.map cjL ++ v.map (act k.1), j < 36 := by
    simp only [List.mem_append, List.mem_map]
    rintro _ (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
    · exact cjL_lt (hu i hi)
    · exact act_lt hA (hv i hi)
  rw [Function.comp_apply, h2, ← List.map_append, A_act z w hA a.1 h3, sgn_xnb]

end

/-! ## 8. Packed vectors -/

/-- `P` contains in its fields the residues of coefficients `c i` with `v = sum of c i * β i`; `T` bounds the sum of the digits and `ν` the sum of the norms. -/
def Rep (n : ℕ) (β : ℕ → ℝ) (P T ν : ℕ) (v : ℝ) : Prop :=
  ∃ (c : ℕ → R5) (d : ℕ → ℕ), P = ∑ i ∈ range n, d i * 2 ^ (kK * i) ∧ ∑ i ∈ range n, d i ≤ T ∧
    (∀ i, ((d i : ℕ) : ZMod Th) = piR (c i)) ∧ ∑ i ∈ range n, toR (c i) * β i = v ∧ ∑ i ∈ range n, nm (c i) ≤ ν

/-- the same, unless a test has failed (then the number is too large) -/
def RC (n : ℕ) (β : ℕ → ℝ) (P T ν : ℕ) (v : ℝ) : Prop := P < BIG n → Rep n β P T ν v

section
variable {n : ℕ} {β : ℕ → ℝ}

theorem RC_big (T ν : ℕ) (v : ℝ) : RC n β (BIG n) T ν v := fun h => absurd h (lt_irrefl _)

theorem RC_zero : RC n β 0 0 0 0 := fun _ =>
  ⟨fun _ => 0, fun _ => 0, by simp, by simp, by simp, by simp, by simp [nm]⟩

theorem RC_mono {P T T' ν ν' : ℕ} {v v' : ℝ} (h : RC n β P T ν v) (hT : T ≤ T') (hν : ν ≤ ν') (hv : v = v') :
    RC n β P T' ν' v' := fun hlt => by
  obtain ⟨c, d, h1, h2, h3, h4, h5⟩ := h hlt
  exact ⟨c, d, h1, h2.trans hT, h3, h4.trans hv, h5.trans hν⟩

theorem RC_add {P P' T T' ν ν' : ℕ} {v v' : ℝ} (h : RC n β P T ν v) (h' : RC n β P' T' ν' v') :
    RC n β (P + P') (T + T') (ν + ν') (v + v') := fun hlt => by
  obtain ⟨c, d, rfl, h2, h3, rfl, h5⟩ := h (lt_of_le_of_lt (Nat.le_add_right _ _) hlt)
  obtain ⟨c', d', rfl, h2', h3', rfl, h5'⟩ := h' (lt_of_le_of_lt (Nat.le_add_left _ _) hlt)
  refine ⟨fun i => c i + c' i, fun i => d i + d' i, ?_, ?_, fun i => by rw [Nat.cast_add, h3, h3', map_add], ?_,
    (sum_le_sum fun i _ => nm_add _ _).trans ?_⟩
  · simp only [add_mul, sum_add_distrib]
  · rw [sum_add_distrib]; exact Nat.add_le_add h2 h2'
  · simp only [map_add, add_mul, sum_add_distrib]
  · rw [sum_add_distrib]; exact Nat.add_le_add h5 h5'

theorem RC_sumR (k : ℕ) {P T ν : ℕ → ℕ} {v : ℕ → ℝ} (h : ∀ i < k, RC n β (P i) (T i) (ν i) (v i)) :
    RC n β (∑ i ∈ range k, P i) (∑ i ∈ range k, T i) (∑ i ∈ range k, ν i) (∑ i ∈ range k, v i) := by
  induction k with
  | zero => simpa using RC_zero
  | succ k ih =>
    simp only [sum_range_succ]
    exact RC_add (ih fun i hi => h i (Nat.lt_succ_of_lt hi)) (h k (Nat.lt_succ_self k))

theorem RC_sumL {α : Type} (l : List α) {P T ν : α → ℕ} {v : α → ℝ} (h : ∀ a ∈ l, RC n β (P a) (T a) (ν a) (v a)) :
    RC n β (sumL l P) (sumL l T) (sumL l ν) (l.map v).sum := by
  induction l with
  | nil => exact RC_zero
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons]
    exact RC_add (h a List.mem_cons_self) (ih fun b hb => h b (List.mem_cons_of_mem _ hb))

theorem RC_single {i : ℕ} (hi : i < n) {d T : ℕ} {γ : R5} (hd : (d : ZMod Th) = piR γ) (hT : d ≤ T) :
    RC n β (d * 2 ^ (kK * i)) T (nm γ) (toR γ * β i) := fun _ => by
  refine ⟨fun j => if j = i then γ else 0, fun j => if j = i then d else 0, ?_, ?_, fun j => ?_, ?_, ?_⟩
  · simp [ite_mul, hi]
  · simpa [hi] using hT
  · dsimp only; split_ifs
    · exact hd
    · simp
  · simp [apply_ite, ite_mul, hi]
  · simp [apply_ite nm, show nm 0 = 0 from rfl, hi]

theorem Rep_mul {P T ν g : ℕ} {γ : R5} {v : ℝ} (hg : (g : ZMod Th) = piR γ) (h : Rep n β P T ν v) :
    Rep n β (g * P) (g * T) (nm γ * ν) (toR γ * v) := by
  obtain ⟨c, d, rfl, h2, h3, rfl, h5⟩ := h
  refine ⟨fun i => γ * c i, fun i => g * d i, ?_, ?_, fun i => by rw [Nat.cast_mul, h3, hg, map_mul], ?_, (sum_le_sum fun i _ => nm_mul _ _).trans ?_⟩
  · simp only [mul_sum, mul_assoc]
  · rw [← mul_sum]; exact Nat.mul_le_mul_left _ h2
  · simp only [mul_sum, map_mul, mul_assoc]
  · rw [← mul_sum]; exact Nat.mul_le_mul_left _ h5

/-- digits of a packed vector are the residues -/
theorem digit_of {P T : ℕ} {d : ℕ → ℕ} (h1 : P = ∑ i ∈ range n, d i * 2 ^ (kK * i)) (h2 : ∑ i ∈ range n, d i ≤ T)
    (hT : T < 2 ^ kK) {i : ℕ} (hi : i < n) : dig kK P i = d i := by
  rw [h1]
  exact digit kK i n d (fun j hj => lt_of_le_of_lt ((single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.mpr hj)).trans h2) hT) hi

/-- a linear map applied to a packed vector, digit by digit -/
theorem RC_bind {m : ℕ} {β' : ℕ → ℝ} {P T ν : ℕ} {v : ℝ} (h : Rep n β P T ν v) (hT : T < 2 ^ kK) (hν : 8 * ν < rho)
    (F : ℕ → ℕ → ℕ) (Tb κ : ℕ) (μ : ℝ)
    (hF : ∀ i < n, ∀ d γ, d < Th → (d : ZMod Th) = piR γ → RC m β' (F i d) Tb (κ * nm γ) (μ * (toR γ * β i))) :
    RC m β' (∑ i ∈ range n, sel (Nat.beq (dig kK P i % Th) 0) 0 (F i (dig kK P i % Th))) (n * Tb) (κ * ν) (μ * v) := by
  obtain ⟨c, d, h1, h2, h3, h4, h5⟩ := h
  refine RC_mono (RC_sumR n (T := fun _ => Tb) (ν := fun i => κ * nm (c i)) (v := fun i => μ * (toR (c i) * β i)) fun i hi => ?_) (by simp)
    (by rw [← mul_sum]; exact Nat.mul_le_mul_left _ h5) (by rw [← mul_sum, h4])
  have e1 : ((dig kK P i % Th : ℕ) : ZMod Th) = piR (c i) := by rw [ZMod.natCast_mod, digit_of h1 h2 hT hi, h3]
  cases hb : Nat.beq (dig kK P i % Th) 0
  · rw [sel_false]; exact hF i hi _ _ (Nat.mod_lt _ Th_pos) e1
  · rw [Nat.eq_of_beq_eq_true hb, Nat.cast_zero] at e1
    have e3 := (single_le_sum (f := fun i => nm (c i)) (fun _ _ => Nat.zero_le _) (mem_range.mpr hi)).trans h5
    rw [sel_true, piR_inj e1.symm (by omega)]
    exact RC_mono RC_zero (Nat.zero_le _) (Nat.zero_le _) (by simp)

end

theorem nC_eq : nC = 2 ^ lC := by decide

theorem RC_bnd {β β' : ℕ → ℝ} {P T ν : ℕ} {v : ℝ} (h : RC nC β P T ν v) (hT : T < 2 ^ kK) (hν : 8 * ν < rho)
    (f : ℕ → ℕ → ℕ) (Tb κ : ℕ) (μ : ℝ)
    (hF : ∀ i < nC, ∀ d γ, d < Th → (d : ZMod Th) = piR γ → RC nC β' (f i d) Tb (κ * nm γ) (μ * (toR γ * β i))) :
    RC nC β' (bnd f P) (nC * Tb) (κ * ν) (μ * v) := by
  unfold bnd
  cases hb : blt P (BIG nC)
  · rw [sel_false]; exact RC_big _ _ _
  · have h1 := blt_iff.mp hb
    have h2 := RC_bind (h h1) hT hν f Tb κ μ hF
    rw [sel_true, sumD_eq _ _ _ _ (by rw [← nC_eq]; exact h1), ← nC_eq]
    simp only [force_eq, zero_add]
    exact h2

/-! ## 9. Class vectors -/

theorem repA_spec (n : ℕ) : ∀ x, (repA n x).length ≤ n ∧ ∀ j ∈ repA n x, j < 36 := by
  induction n with
  | zero => exact fun x => ⟨le_rfl, fun j hj => absurd hj List.not_mem_nil⟩
  | succ n ih =>
    intro x
    change (force (x % 64) fun j => sel (blt j 36) (j :: repA n (x >>> 6)) []).length ≤ _ ∧ ∀ j ∈ force (x % 64) fun j => sel (blt j 36) (j :: repA n (x >>> 6)) [], _
    rw [force_eq]
    cases hb : blt (x % 64) 36
    · exact ⟨Nat.zero_le _, fun j hj => absurd hj List.not_mem_nil⟩
    · exact ⟨Nat.succ_le_succ (ih _).1, List.forall_mem_cons.mpr ⟨blt_iff.mp hb, (ih _).2⟩⟩

section
variable (z : Fin 12 → ℝ) (w : Fin 12 → ℂ) (T : Tab)

theorem rep_len (i : ℕ) : (rep T i).length ≤ 7 := (repA_spec 7 _).1
theorem rep_lt (i : ℕ) : ∀ j ∈ rep T i, j < 36 := (repA_spec 7 _).2

/-- value of a class slot -/
noncomputable def bc (i : ℕ) : ℝ := A z w (rep T i)

theorem RC_put (hA : autOK = true) {l : List ℕ} (hl : ∀ j ∈ l, j < 36) (hn : l.length ≤ 7) {d Tb : ℕ} {γ : R5}
    (hd : (d : ZMod Th) = piR γ) (hT : d ≤ Tb) {I : ℕ} (hI : I = IL l) (J : ℕ) :
    RC nC (bc z w T) (put T d I J) Tb (nm γ) (toR γ * A z w l) := by
  have hi : cid T J < nC := Nat.mod_lt _ (by decide)
  unfold put
  rw [force_eq, force_eq, hI]
  generalize cid T J = i at hi ⊢
  generalize pos J (cJ T i) = p
  cases h1 : blt p 240
  · rw [sel_false]; exact RC_big _ _ _
  cases h2 : Nat.beq (dig wW (IL l) p) (cI T i)
  · rw [sel_true, sel_false]; exact RC_big _ _ _
  have h4 := code8_perm (by simpa using hn) (rep_len T i) ((dig_IL hA hl hn (blt_iff.mp h1)).symm.trans (Nat.eq_of_beq_eq_true h2))
  rw [sel_true, sel_true, shl_eq]
  exact RC_mono (RC_single hi hd hT) le_rfl le_rfl (by rw [bc, ← A_perm z w h4, A_act z w hA p hl])

theorem RC_putL (hA : autOK = true) {l : List ℕ} (hl : ∀ j ∈ l, j < 36) (hn : l.length ≤ 7) {d Tb : ℕ} {γ : R5}
    (hd : (d : ZMod Th) = piR γ) (hT : d ≤ Tb) : RC nC (bc z w T) (putL T d l) Tb (nm γ) (toR γ * A z w l) :=
  RC_put z w T hA hl hn hd hT rfl _

/-! multiplication by polynomials in `M` -/

theorem rz_cast (c : ℤ × ℤ) : ((rz c : ℕ) : ZMod Th) = piR (cz c) := by
  have h : ∀ a : ℤ, (((a % (Th : ℤ)).toNat : ℕ) : ZMod Th) = (a : ZMod Th) := fun a => by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (Int.emod_nonneg _ (by have := Th_pos; omega)), ZMod.intCast_mod]
  change ((((c.1 % (Th : ℤ)).toNat + rho * (c.2 % (Th : ℤ)).toNat) % Th : ℕ) : ZMod Th) = _
  rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, h, h, piR_apply]
  simp only [cz]
  push_cast
  ring

theorem rz_lt (c : ℤ × ℤ) : rz c < Th := Nat.mod_lt _ Th_pos

theorem RC_scal {β : ℕ → ℝ} (c : ℤ × ℤ) {R Tb ν : ℕ} {v : ℝ} (h : RC nC β R Tb ν v) (hT : Tb < 2 ^ kK) (hν : 8 * ν < rho) :
    RC nC β (scal c R) (nC * Th) (nmz c * ν) (toR (cz c) * v) := by
  unfold scal
  rw [force_eq]
  refine RC_bnd h hT hν _ Th (nmz c) (toR (cz c)) fun i hi d γ _ hd => ?_
  rw [shl_eq]
  have e : ((Nat.mod (Nat.mul (rz c) d) Th : ℕ) : ZMod Th) = piR (cz c * γ) := by
    rw [modTh, map_mul, ← hd, ← rz_cast]; exact Nat.cast_mul _ _
  exact RC_mono (RC_single hi e (Nat.mod_lt _ Th_pos).le) le_rfl (nm_mul _ _) (by rw [map_mul, mul_assoc])

theorem RC_mulM (hA : autOK = true) {R Tb ν : ℕ} {v : ℝ} (h : RC nC (bc z w T) R Tb ν v) (hT : Tb < 2 ^ kK) (hν : 8 * ν < rho) :
    RC nC (bc z w T) (mulM T R) (nC * (12 * Th)) (12 * ν) ((∑ v, z v) * v) := by
  unfold mulM
  refine RC_bnd h hT hν _ (12 * Th) 12 (∑ v, z v) fun i _ d γ hd1 hd => ?_
  cases h1 : Nat.ble (lenL (rep T i)) 6
  · rw [sel_false]; exact RC_big _ _ _
  have h2 : (rep T i).length ≤ 6 := by rw [← lenL_eq]; exact Nat.le_of_ble_eq_true h1
  rw [sel_true, sumR_eq]
  refine RC_mono (RC_sumR 12 (T := fun _ => Th) (ν := fun _ => nm γ) (v := fun v => toR γ * A z w (3 * v :: rep T i)) fun v hv => ?_) (by simp) (by simp)
    (by rw [← mul_sum, A_mulM, bc]; ring)
  exact RC_put z w T hA (l := 3 * v :: rep T i) (List.forall_mem_cons.mpr ⟨by omega, rep_lt T i⟩) (Nat.succ_le_succ h2) hd hd1.le rfl _

theorem RC_ap (hA : autOK = true) {R Tb ν : ℕ} {v : ℝ} (h : RC nC (bc z w T) R Tb ν v) (hT : Tb < 2 ^ kK) (hν : 8 * ν < rho)
    (p : List (ℤ × ℤ)) (hp : 8 * apN ν p < rho) :
    RC nC (bc z w T) (ap T R p) (13 * nC * Th) (apN ν p) (evP p (∑ v, z v) * v) := by
  induction p with
  | nil => exact RC_mono RC_zero (Nat.zero_le _) le_rfl (by simp [evP])
  | cons c p ih =>
    have e : apN ν (c :: p) = nmz c * ν + 12 * apN ν p := rfl
    exact RC_mono (RC_add (RC_scal c h hT hν) (RC_mulM z w T hA (ih (by omega)) (by decide +kernel) (by omega))) (le_of_eq (by ring)) le_rfl
      (by rw [evP]; ring)

/-! the relation `w * conj w = 1 - z^2` -/

theorem fpA_spec (l : List ℕ) : ∀ a, (fpA l a).1 ≠ 0 →
    (a :: l).Perm ((fpA l a).1 :: ((fpA l a).1 + 1) :: (fpA l a).2) ∧ (fpA l a).1 % 3 = 1 := by
  induction l with
  | nil => exact fun a h => absurd rfl h
  | cons b t ih =>
    intro a h
    have e : fpA (b :: t) a = sel (sel (Nat.beq (a % 3) 1) (Nat.beq b (a + 1)) false) (a, t) ((fpA t b).1, a :: (fpA t b).2) := rfl
    cases hb : sel (Nat.beq (a % 3) 1) (Nat.beq b (a + 1)) false <;> rw [hb] at e <;> rw [e] at h ⊢
    · obtain ⟨h1, h2⟩ := ih b h
      exact ⟨((h1.cons a).trans (List.Perm.swap _ _ _)).trans ((List.Perm.swap _ _ _).cons _), h2⟩
    · obtain ⟨h1, h2⟩ := sel_and.mp hb
      rw [Nat.eq_of_beq_eq_true h2]
      exact ⟨List.Perm.refl _, Nat.eq_of_beq_eq_true h1⟩

theorem RC_nfT (hA : autOK = true) (hu : ∀ v, z v ^ 2 + Complex.normSq (w v) = 1) (n : ℕ) : ∀ (d e : ℕ) (γ : R5) (l : List ℕ),
    d ≤ Th → e ≤ Th → (d : ZMod Th) = piR γ → (e : ZMod Th) = piR (-γ) → (∀ j ∈ l, j < 36) → l.length ≤ 7 →
    RC nC (bc z w T) (nfT T n d e l) (2 ^ n * Th) (2 ^ n * nm γ) (toR γ * A z w l) := by
  induction n with
  | zero =>
    intro d e γ l hd _ h1 _ hl hn
    rw [pow_zero, one_mul, one_mul]
    exact RC_putL z w T hA hl hn h1 hd
  | succ n ih =>
    intro d e γ l hd he h1 h2 hl hn
    change RC _ _ (force (fpr l).1 fun a => sel (Nat.beq a 0) (putL T d l) (nfT T n d e (fpr l).2 + nfT T n e d ((a - 1) :: (a - 1) :: (fpr l).2))) _ _ _
    rw [force_eq]
    cases hb : Nat.beq (fpr l).1 0
    · have h3 : (fpr l).1 ≠ 0 := fun h => by rw [h] at hb; exact absurd hb (by decide)
      obtain ⟨h4, h5⟩ : l.Perm ((fpr l).1 :: ((fpr l).1 + 1) :: (fpr l).2) ∧ (fpr l).1 % 3 = 1 := by
        cases l with
        | nil => exact absurd rfl h3
        | cons a t => exact fpA_spec t a h3
      have h6 := fun j hj => hl j (h4.symm.subset hj)
      rw [List.forall_mem_cons, List.forall_mem_cons] at h6
      have h8 := h4.length_eq
      rw [List.length_cons, List.length_cons] at h8
      have r1 := ih d e γ (fpr l).2 hd he h1 h2 h6.2.2 (by omega)
      have r2 := ih e d (-γ) (((fpr l).1 - 1) :: ((fpr l).1 - 1) :: (fpr l).2) he hd h2 (by rw [neg_neg]; exact h1)
        (List.forall_mem_cons.mpr ⟨by omega, List.forall_mem_cons.mpr ⟨by omega, h6.2.2⟩⟩) (by rw [List.length_cons, List.length_cons]; omega)
      rw [sel_false]
      exact RC_mono (RC_add r1 r2) (le_of_eq (by ring)) (le_of_eq (by rw [nm_neg]; ring)) (by rw [A_perm z w h4, A_rel z w hu h5, map_neg]; ring)
    · rw [sel_true]
      exact RC_mono (RC_putL z w T hA hl hn h1 hd) (Nat.le_mul_of_pos_left _ (by positivity)) (Nat.le_mul_of_pos_left _ (by positivity)) rfl

theorem RC_nfV (hA : autOK = true) (hu : ∀ v, z v ^ 2 + Complex.normSq (w v) = 1) {R Tb ν : ℕ} {v : ℝ}
    (h : RC nC (bc z w T) R Tb ν v) (hT : Tb < 2 ^ kK) (hν : 8 * ν < rho) :
    RC nC (bc z w T) (nfV T R) (nC * (8 * Th)) (8 * ν) v := by
  unfold nfV
  rw [← one_mul v]
  refine RC_bnd h hT hν _ (8 * Th) 8 1 fun i hi d γ hd1 hd => ?_
  cases hb : Nat.beq (fpr (rep T i)).1 0
  · rw [sel_false, one_mul]
    refine RC_nfT z w T hA hu 3 d (Th - d) γ (rep T i) hd1.le (Nat.sub_le _ _) hd ?_ (rep_lt T i) (rep_len T i)
    rw [map_neg, ← hd, Nat.cast_sub hd1.le, ZMod.natCast_self, zero_sub]
  · rw [sel_true, shl_eq, one_mul]
    exact RC_mono (RC_single hi hd le_rfl) (by omega) (by omega) rfl

end
end IcoSOS

namespace IcoSOS
open Finset

/-! ## 10. Gram matrices `L L^T` -/

theorem s5_bd : |(kP : ℝ) * Real.sqrt 5 - sP| ≤ 1 := by
  have h1 : ((kP : ℝ) * Real.sqrt 5) ^ 2 = 5 * (kP : ℝ) ^ 2 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]; ring
  have h2 : (sP : ℝ) ^ 2 ≤ 5 * (kP : ℝ) ^ 2 := by exact_mod_cast (show sP ^ 2 ≤ 5 * kP ^ 2 by decide +kernel)
  have h3 : 5 * (kP : ℝ) ^ 2 ≤ ((sP : ℝ) + 1) ^ 2 := by exact_mod_cast (show 5 * kP ^ 2 ≤ (sP + 1) ^ 2 by decide +kernel)
  rw [← h1] at h2 h3
  have h4 := le_of_sq_le_sq h2 (by positivity)
  have h5 := le_of_sq_le_sq h3 (by positivity)
  rw [abs_le]; constructor <;> linarith

theorem absd_natAbs (a c : ℕ) : ((a : ℤ) - c).natAbs = absd a c := by
  change _ = a - c + (c - a); omega

theorem absd_real (a c : ℕ) : ((absd a c : ℕ) : ℝ) = |(a : ℝ) - c| := by
  rw [← absd_natAbs, Nat.cast_natAbs]; push_cast; rfl

theorem sumL_const {α : Type} (l : List α) (c : ℕ) : sumL l (fun _ => c) = lenL l * c := by
  rw [sumL_eq, lenL_eq]; simp

section
variable (b : Blk) (H : ℕ → List (ℕ × Bool))

/-- entry `k` of the row of `L` of a generator -/
def Lz (x t k : ℕ) : R5 := ⟨(dig b.wl (b.row x t) k : ℤ) - half b.wl, 0⟩

/-- entries of the Gram matrix `L L^T` -/
def Gz (x t y u : ℕ) : R5 := ∑ k ∈ range b.m, Lz b x t k * Lz b y u k

/-- norm of a row of `L` -/
def nbt (x t : ℕ) : ℕ := ∑ k ∈ range b.m, nm (Lz b x t k)

theorem lent_cast (hw : half b.wl ≤ Th) (x t k : ℕ) : ((lent b (b.row x t) k : ℕ) : ZMod Th) = piR (Lz b x t k) := by
  change ((dig b.wl (b.row x t) k + (Th - half b.wl) : ℕ) : ZMod Th) = _
  rw [piR_apply, Nat.cast_add, Nat.cast_sub hw, ZMod.natCast_self]
  simp [Lz, sub_eq_add_neg]

theorem gij_cast (hw : half b.wl ≤ Th) (x t y u : ℕ) :
    ((gij b H x t y u : ℕ) : ZMod Th) = piR (((lenL (H b.ch) : ℕ) : R5) * Gz b x t y u) := by
  unfold gij
  rw [force_eq, force_eq, modTh, sumR_eq, map_mul, map_natCast, Gz, map_sum]
  change ((lenL (H b.ch) * ∑ k ∈ range b.m, lent b (b.row x t) k * lent b (b.row y u) k : ℕ) : ZMod Th) = _
  push_cast
  simp only [lent_cast b hw, map_mul]

theorem gij_lt (x t y u : ℕ) : gij b H x t y u < Th := by
  unfold gij; rw [force_eq, force_eq]; exact Nat.mod_lt _ Th_pos

theorem NB_eq (x : ℕ) : NB b x = ∑ t ∈ range (b.cnt x), nbt b x t := by
  simp only [NB, nbt, force_eq, sumR_eq, nm, Lz, absd_natAbs, Int.natAbs_zero, mul_zero, add_zero]

theorem nm_Gz (x t y u : ℕ) : nm (Gz b x t y u) ≤ nbt b x t * nbt b y u := by
  refine (nm_sum _ _).trans ?_
  rw [nbt, sum_mul]
  exact sum_le_sum fun k hk => (nm_mul _ _).trans (Nat.mul_le_mul_left _
    (single_le_sum (f := fun k => nm (Lz b y u k)) (fun _ _ => Nat.zero_le _) hk))

end

/-! ## 11. What the tests of a sector mean -/

structure SecGood (H : ℕ → List (ℕ × Bool)) (s : Sec) : Prop where
  len : ∀ x < nre s, (rp s x).length ≤ 3
  let36 : ∀ x < nre s, ∀ j ∈ rp s x, j < 36
  blk : ∀ b ∈ s.blks, chOK (H b.ch) = true ∧ half b.wl ≤ Th ∧ ∀ x < nre s, ∀ t < b.cnt x, b.gq x t < 120

theorem sec_good {H : ℕ → List (ℕ × Bool)} {s : Sec} {nch : ℕ} (h : secOK s nch = true) (hH : ∀ c < nch, chOK (H c) = true) :
    SecGood H s := by
  obtain ⟨h1, h2⟩ := sel_and.mp h
  have h3 := fun x hx => sel_and.mp ((allR_iff _ _).mp h1 x hx)
  refine ⟨fun x hx => ?_, fun x hx j hj => blt_iff.mp ((allL_iff _ _).mp (h3 x hx).2 j hj), fun b hb => ?_⟩
  · rw [← lenL_eq]; exact Nat.le_of_ble_eq_true (h3 x hx).1
  · obtain ⟨k1, k2⟩ := sel_and.mp ((allL_iff _ _).mp h2 b hb)
    obtain ⟨k2, k3⟩ := sel_and.mp k2
    exact ⟨hH _ (blt_iff.mp k1), Nat.le_of_ble_eq_true k3, fun x hx t ht => blt_iff.mp ((allR_iff _ _).mp ((allR_iff _ _).mp k2 x hx) t ht)⟩

/-! ## 12. Vectors indexed by the images of a representative -/

theorem RC_pm {n : ℕ} {β : ℕ → ℝ} {Ep Em L g : ℕ} {γ : R5} {vp vm : ℝ} (hp : RC n β Ep L L vp) (hm : RC n β Em L L vm)
    (hg : g < Th) (hg' : (g : ZMod Th) = piR γ) : RC n β (pm n g Ep Em) (2 * L * Th) (nm γ * (2 * L)) (toR γ * (vp - vm)) := by
  unfold pm
  cases h1 : blt Ep (BIG n)
  · rw [sel_false]; exact RC_big _ _ _
  cases h2 : blt Em (BIG n)
  · rw [sel_false]; exact RC_big _ _ _
  have h3 : ((Th - g : ℕ) : ZMod Th) = piR (-γ) := by rw [Nat.cast_sub hg.le, ZMod.natCast_self, zero_sub, hg', map_neg]
  refine RC_mono (RC_add (fun _ => Rep_mul hg' (hp (blt_iff.mp h1))) fun _ => Rep_mul h3 (hm (blt_iff.mp h2))) ?_
    (le_of_eq (by rw [nm_neg]; ring)) (by rw [map_neg]; ring)
  rw [← add_mul]
  change (g + (Th - g)) * L ≤ _
  rw [Nat.add_sub_cancel' hg.le]
  nlinarith [Nat.zero_le (L * Th)]

theorem list_sum_sub {α : Type} (l : List α) (f g : α → ℝ) : (l.map f).sum - (l.map g).sum = (l.map fun a => f a - g a).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons]; rw [← ih]; ring

theorem sel_sgn (a : Bool) (x : ℝ) : sel (xnb a true) x 0 - sel (xnb a false) x 0 = sgn a * x := by cases a <;> simp [xnb, sgn]

theorem nm_nat (L : ℕ) : nm ((L : ℕ) : R5) = L := by simp [nm]

section
variable (z : Fin 12 → ℝ) (w : Fin 12 → ℂ) (T : Tab) (H : ℕ → List (ℕ × Bool)) (s : Sec)

/-- the monomial of a generator -/
def ga (x q : ℕ) : List ℕ := (rp s x).map (act q)

/-- value of a slot of the vector of the pair `(x,y)` -/
noncomputable def bi (x y t : ℕ) : ℝ := A z w ((rp s x).map cjL ++ (rp s y).map (act (rim T s y t)))

/-- the contribution of a block to the pair `(x,y)` -/
noncomputable def bval (b : Blk) (x y : ℕ) : ℝ := ∑ t ∈ range (b.cnt x), ∑ u ∈ range (b.cnt y),
  toR (Gz b x t y u) * Sf z w (H b.ch) (ga s x (b.gq x t)) (ga s y (b.gq y u))

/-- value of the pair `(x,y)` of representatives -/
noncomputable def vpair (x y : ℕ) : ℝ := (s.blks.map fun b => bval z w H s b x y).sum

/-- value of a sector: a sum of squares -/
noncomputable def vsec : ℝ := (s.blks.map fun b => ∑ x ∈ range (nre s), ∑ y ∈ range (nre s), bval z w H s b x y).sum

variable {H s}

theorem ga_lt (hA : autOK = true) (hs : SecGood H s) {x : ℕ} (hx : x < nre s) (q : ℕ) : ∀ j ∈ ga s x q, j < 36 := by
  intro j hj
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hj; exact act_lt hA (hs.let36 x hx i hi)

theorem mem_app (hA : autOK = true) (hs : SecGood H s) {x y : ℕ} (hx : x < nre s) (hy : y < nre s) (r : ℕ) :
    ∀ j ∈ (rp s x).map cjL ++ (rp s y).map (act r), j < 36 := by
  intro j hj
  rcases List.mem_append.mp hj with h | h
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h; exact cjL_lt (hs.let36 x hx i hi)
  · exact ga_lt hA hs hy r j h

theorem sumC_eq {α : Type} (l : List α) (c : α → Bool) (f : α → ℕ) : sumC l c f = sumL l fun a => sel (c a) (f a) 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change sel (c a) (Nat.add (f a) (sumC l c f)) (sumC l c f) = Nat.add (sel (c a) (f a) 0) (sumL l _)
    rw [ih]; cases c a
    · exact (Nat.zero_add _).symm
    · rfl

theorem RC_etab (hA : autOK = true) (hs : SecGood H s) {x y c q q' : ℕ} (hx : x < nre s) (hy : y < nre s) (hq : q < 120) (hq' : q' < 120) (sg : Bool) :
    RC (nim T s y) (bi z w T s x y) (etab T H s y c q q' sg) (lenL (H c)) (lenL (H c))
      ((H c).map fun e => sel (xnb e.2 sg) (A z w ((ga s x q).map cjL ++ (ga s y q').map (act e.1))) 0).sum := by
  have gy := hs.let36 y hy
  have hn : (rp s y).length ≤ 7 := (hs.len y hy).trans (by norm_num)
  rw [etab, sumC_eq]
  rw [← mul_one (lenL (H c)), ← sumL_const (H c) 1]
  refine RC_sumL (H c) fun e _ => ?_
  cases xnb e.2 sg
  · exact RC_mono RC_zero (Nat.zero_le _) (Nat.zero_le _) rfl
  rw [sel_true, sel_true, force_eq]
  cases h2 : idxOK T s y (rix e.1 q q')
  · rw [sel_false]; exact RC_big _ _ _
  obtain ⟨h3, h4⟩ := sel_and.mp h2
  obtain ⟨h4, h5⟩ := sel_and.mp h4
  rw [force_eq] at h5
  obtain ⟨h5, h6⟩ := sel_and.mp h5
  rw [blt_iff] at h3 h4 h5
  have h8 := code8_perm (by simpa using hn) (by simpa using hn) (((dig_IL hA gy hn h3).symm.trans (Nat.eq_of_beq_eq_true h6)).trans (dig_IL hA gy hn h5))
  rw [sel_true, shl_eq]
  refine RC_mono (RC_single (γ := 1) h4 (by simp) le_rfl) le_rfl (le_of_eq nm_one) ?_
  rw [map_one, one_mul, bi, ← A_perm z w (h8.append_left _), ← A_act z w hA q (mem_app hA hs hx hy _), List.map_append, ga, ga]
  simp only [List.map_map]
  congr 2 <;> refine List.map_congr_left fun j hj => ?_
  · exact act_cjL (by omega)
  · exact rix_act hq hq' (gy j hj) h3

theorem RC_phi (hA : autOK = true) (hs : SecGood H s) {x y : ℕ} (hx : x < nre s) (hy : y < nre s) :
    RC (nim T s y) (bi z w T s x y) (phi T H s x y) (phiT H s x y) (phiN H s x y) (vpair z w H s x y) := by
  unfold phi phiT phiN
  refine RC_sumL s.blks fun b hb => ?_
  obtain ⟨hc, hw, hq⟩ := hs.blk b hb
  simp only [force_eq, sumR_eq]
  refine RC_mono (RC_sumR _ (T := fun _ => _) (ν := fun t => _) fun t ht => RC_sumR _ (T := fun _ => 2 * lenL (H b.ch) * Th)
    (ν := fun u => lenL (H b.ch) * (2 * lenL (H b.ch)) * (nbt b x t * nbt b y u)) fun u hu => RC_mono (RC_pm
      (RC_etab z w T hA hs hx hy (hq x hx t ht) (hq y hy u hu) true) (RC_etab z w T hA hs hx hy (hq x hx t ht) (hq y hy u hu) false)
      (gij_lt b H x t y u) (gij_cast b H hw x t y u)) le_rfl ?_ ?_) (le_of_eq ?_) (le_of_eq ?_) rfl
  · refine (Nat.mul_le_mul_right _ ((nm_mul _ _).trans (Nat.mul_le_mul (nm_nat _).le (nm_Gz b x t y u)))).trans (le_of_eq ?_)
    ring
  · rw [Sf_eq z w hA hc (ga_lt hA hs hx _) (ga_lt hA hs hy _), list_sum_sub, map_mul, map_natCast, ← lenL_eq]
    simp only [sel_sgn]; ring
  · simp only [sum_const, card_range, smul_eq_mul]
    exact (Nat.mul_assoc _ _ _).symm
  · simp only [← mul_sum]
    rw [← sum_mul, ← NB_eq, ← NB_eq]
    rfl

/-! ## 13. Sectors -/

theorem IL_append (l l' : List ℕ) : IL (l ++ l') = IL l + IL l' := by
  simp only [IL, sumL_eq, List.map_append, List.sum_append]

theorem IL_map (l : List ℕ) (g : ℕ → ℕ) : (sumL l fun j => force (g j) PK) = IL (l.map g) := by
  simp only [IL, sumL_eq, List.map_map, force_eq, Function.comp_def]

/-- a symmetric double sum from the entries on and above the diagonal -/
theorem tri_sum (n : ℕ) (v : ℕ → ℕ → ℝ) (hs : ∀ x y, v x y = v y x) :
    ∑ y ∈ range n, ∑ x ∈ range (y + 1), ((sel (Nat.beq x y) 1 2 : ℕ) : ℝ) * v x y = ∑ x ∈ range n, ∑ y ∈ range n, v x y := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : ∀ x ∈ range n, ((sel (Nat.beq x n) 1 2 : ℕ) : ℝ) * v x n = v x n + v n x := fun x hx => by
      rw [show Nat.beq x n = false from Bool.eq_false_iff.mpr (mt Nat.eq_of_beq_eq_true (mem_range.mp hx).ne), hs n x, sel_false]; push_cast; ring
    rw [sum_range_succ, ih, sum_range_succ, sum_congr rfl h, show Nat.beq n n = true from Nat.beq_refl n]
    simp only [sum_range_succ, sum_add_distrib, sel_true]
    push_cast; ring

theorem RC_term (hA : autOK = true) (hs : SecGood H s) {x y : ℕ} (hx : x < nre s) (hy : y < nre s) :
    RC nC (bc z w T) (sel (phiOK T H s x y) (term T H s x y) (BIG nC)) (nim T s y * Th) (2 * phiN H s x y)
      (((sel (Nat.beq x y) 1 2 : ℕ) : ℝ) * vpair z w H s x y) := by
  cases hok : phiOK T H s x y
  · rw [sel_false]; exact RC_big _ _ _
  obtain ⟨h1, h2⟩ := sel_and.mp hok
  obtain ⟨h2, h3⟩ := sel_and.mp h2
  have hf : sel (Nat.beq x y) 1 2 ≤ 2 := by cases Nat.beq x y <;> decide
  unfold term
  simp only [force_eq, sumR_eq, sel_true]
  generalize sel (Nat.beq x y) 1 2 = f at hf
  refine RC_bind (RC_phi z w T hA hs hx hy (blt_iff.mp h1)) (blt_iff.mp h2) (blt_iff.mp h3)
    (fun t d => put T (Nat.mod (Nat.mul f d) Th) (Nat.add (Ia s x) (Ib s y (rim T s y t))) (Nat.add (Ja T s x) (Jb T s y (rim T s y t)))) Th 2 f fun t _ d γ _ hd => ?_
  have e : ((Nat.mod (Nat.mul f d) Th : ℕ) : ZMod Th) = piR (((f : ℕ) : R5) * γ) := by
    rw [modTh, map_mul, map_natCast, ← hd]; exact Nat.cast_mul _ _
  refine RC_mono (RC_put z w T hA (mem_app hA hs hx hy (rim T s y t)) ?_ e (Nat.mod_lt _ Th_pos).le ?_ _) le_rfl
    ((nm_mul _ _).trans (Nat.mul_le_mul_right _ ((nm_nat _).le.trans hf))) (by rw [map_mul, map_natCast, bi, mul_assoc])
  · have := hs.len x hx
    have := hs.len y hy
    rw [List.length_append, List.length_map, List.length_map]; omega
  · rw [IL_append, ← IL_map, ← IL_map]; rfl

theorem RC_sec (hA : autOK = true) (hs : SecGood H s) :
    RC nC (bc z w T) (secP T H s) (secT T s) (secN H s) (vsec z w H s) := by
  unfold secP secT secN
  simp only [sumR_eq]
  refine RC_mono (RC_sumR (nre s) fun y hy => RC_sumR (y + 1) fun x hx => RC_term z w T hA hs (x := x) (by omega) hy) (le_of_eq ?_) le_rfl
    ((tri_sum _ _ fun x y => ?_).trans ?_)
  · exact sum_congr rfl fun y _ => by rw [sum_const, card_range, smul_eq_mul]; rfl
  · unfold vpair bval
    congr 1
    refine List.map_congr_left fun b _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun u _ => sum_congr rfl fun t _ => by rw [Sf_comm, Gz, sum_congr rfl fun k _ => mul_comm _ _]; rfl
  · simp only [vpair, vsec, sum_list_swap]

theorem sq_sum {ι κ : Type} (I : Finset ι) (K : Finset κ) (F : κ → ι → ℝ) :
    ∑ p ∈ I, ∑ q ∈ I, ∑ k ∈ K, F k p * F k q = ∑ k ∈ K, (∑ p ∈ I, F k p) ^ 2 := by
  rw [sum_congr rfl fun p _ => sum_comm, sum_comm]
  exact sum_congr rfl fun k _ => by rw [sq, sum_mul_sum]

variable (H s)

theorem vsec_nonneg : 0 ≤ vsec z w H s := by
  refine List.sum_nonneg fun a ha => ?_
  obtain ⟨b, -, rfl⟩ := List.mem_map.mp ha
  let F (f : ℂ → ℝ) (i : ℕ × Equiv.Perm (Fin 12)) (x : ℕ) : ℝ :=
    ∑ t ∈ range (b.cnt x), toR (Lz b x t i.1) * f (Vf (z ∘ i.2) (w ∘ i.2) (H b.ch) (ga s x (b.gq x t)))
  have e : ∀ x y, bval z w H s b x y = ∑ i ∈ range b.m ×ˢ Aut, F Complex.re i x * F Complex.re i y + ∑ i ∈ range b.m ×ˢ Aut, F Complex.im i x * F Complex.im i y := by
    intro x y
    simp only [F, sum_mul_sum, ← sum_add_distrib]
    rw [sum_comm]
    refine sum_congr rfl fun t _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun u _ => ?_
    rw [Gz, map_sum, Sf, sum_mul_sum, ← sum_product']
    exact sum_congr rfl fun i _ => by rw [map_mul]; ring
  simp only [e, sum_add_distrib, sq_sum]
  positivity

end

/-! ## 14. Soundness of the complete test -/

theorem nthL_mem {α : Type} (d : α) (l : List α) : ∀ n < lenL l, nthL d l n ∈ l := by
  induction l with
  | nil => intro n h; exact absurd h (Nat.not_lt_zero n)
  | cons a l ih =>
    intro n h
    cases n with
    | zero => exact List.mem_cons_self
    | succ n => exact List.mem_cons_of_mem _ (ih n (Nat.lt_of_succ_lt_succ h))

theorem sumL_le {α : Type} {l : List α} {a : α} (f : α → ℕ) (h : a ∈ l) : f a ≤ sumL l f := by
  rw [sumL_eq]
  exact List.single_le_sum (by simp) _ (List.mem_map_of_mem h)

theorem err2_spec {d a b : ℕ} (h : err2 d a b < BIG nC) {c : R5} (hd : (d : ZMod Th) = piR c) (hc : 4 * nm c < rho) :
    |toR c| * kP ≤ err2 d a b := by
  have hl : half kap ≤ Th := by decide +kernel
  unfold err2 at h ⊢
  generalize hq : sel (Nat.beq _ _) _ false = q at h ⊢
  cases q
  · rw [sel_false] at h; exact absurd h (lt_irrefl _)
  rw [sel_true]
  obtain ⟨h2, h3⟩ := sel_and.mp hq
  have h4 : c = ⟨(a : ℤ) - half kap, (b : ℤ) - half kap⟩ := by
    refine piR_inj' ?_ hc ?_
    · rw [← res_cast _ _ _ _ hl hl, Nat.eq_of_beq_eq_true h2, hd]
    · rw [nm, absd_natAbs, absd_natAbs]; exact blt_iff.mp h3
  have hk : |(kP : ℝ)| = kP := abs_of_nonneg (Nat.cast_nonneg _)
  change _ ≤ ((absd (a * kP + b * sP) (half kap * kP + half kap * sP) + absd b (half kap) : ℕ) : ℝ)
  rw [Nat.cast_add, absd_real, absd_real, ← hk, ← abs_mul, toR_apply, h4]
  push_cast
  rw [show ((a : ℝ) - half kap + ((b : ℝ) - half kap) * Real.sqrt 5) * kP = (a * kP + b * sP - (half kap * kP + half kap * sP)) +
    ((b : ℝ) - half kap) * ((kP : ℝ) * Real.sqrt 5 - sP) by ring]
  refine (abs_add_le _ _).trans (add_le_add_right ?_ _)
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) s5_bd

theorem err_spec {d : ℕ} (h : err d < BIG nC) {c : R5} (hd : (d : ZMod Th) = piR c) (hc : 4 * nm c < rho) : |toR c| * kP ≤ err d := by
  unfold err at h ⊢
  rw [force_eq, force_eq] at h ⊢
  cases h1 : blt (Nat.div (Nat.add d (half kap)) rho) (half kap)
  · rw [h1, sel_false] at h; rw [sel_false]; exact err2_spec h hd hc
  · rw [h1, sel_true] at h; rw [sel_true]; exact err2_spec h hd hc

/-- SOUNDNESS. If the three tests succeed, then for every unit configuration for which the multiplier polynomials are nonnegative, the negative target
is at most `|Aut| * eps / kP`. -/
theorem Cert.sound : SoundStmt := by
  intro C z w eps h1 h2 h3 hu hM
  obtain ⟨hA, h1⟩ := sel_and.mp h1
  obtain ⟨hH, h1⟩ := sel_and.mp h1
  obtain ⟨hS, hG⟩ := sel_and.mp h1
  obtain ⟨k1, h2⟩ := sel_and.mp h2
  obtain ⟨k2, h2⟩ := sel_and.mp h2
  obtain ⟨k3, h2⟩ := sel_and.mp h2
  obtain ⟨m1, m2⟩ := sel_and.mp h3
  have m1 := Nat.le_of_ble_eq_true m1
  have m2 := blt_iff.mp m2
  have hN : 64 * C.vN < rho := blt_iff.mp h2
  have eN : C.vN = sumL C.parts (fun p => apN (sumL p.2 fun s => secN C.H s) p.1) + sumL C.tp (fun p => apN (sumL p.2 fun t => nmz t.2) p.1) := rfl
  -- the complete vector
  have r : RC nC (bc z w C.tab) C.vP C.vT C.vN ((C.parts.map fun p => evP p.1 (∑ v, z v) * (p.2.map (vsec z w C.H)).sum).sum + C.tval z w) := by
    refine RC_mono (RC_add (RC_sumL C.parts (T := fun _ => 13 * nC * Th) fun p hp => ?_) (RC_sumL C.tp (T := fun _ => 13 * nC * Th) fun p hp => ?_)) (le_of_eq ?_) le_rfl rfl
    · obtain ⟨m1, m2⟩ := sel_and.mp ((allL_iff _ _).mp k2 p hp)
      have m3 := sumL_le (fun p => apN (sumL p.2 fun s => secN C.H s) p.1) hp
      exact RC_ap z w C.tab hA (RC_sumL p.2 fun s hs => RC_sec z w C.tab (H := C.H) hA (sec_good ((allL_iff _ _).mp ((allL_iff _ _).mp hS p hp) s hs)
        fun c hc => (allL_iff _ _).mp hH _ (nthL_mem [] C.chs c hc))) (blt_iff.mp m1) (blt_iff.mp m2) p.1 (by omega)
    · obtain ⟨m1, m2⟩ := sel_and.mp ((allL_iff _ _).mp k3 p hp)
      have m3 := sumL_le (fun p => apN (sumL p.2 fun t => nmz t.2) p.1) hp
      refine RC_ap z w C.tab hA (RC_sumL p.2 (T := fun _ => Th) fun t ht => ?_) (by rw [sumL_const]; exact blt_iff.mp m1) (blt_iff.mp m2) p.1 (by omega)
      obtain ⟨h5, h6⟩ := sel_and.mp ((allL_iff _ _).mp ((allL_iff _ _).mp hG p hp) t ht)
      exact RC_putL z w C.tab hA (fun j hj => blt_iff.mp ((allL_iff _ _).mp h6 j hj)) (by rw [← lenL_eq]; exact Nat.le_of_ble_eq_true h5) (rz_cast t.2) (rz_lt t.2).le
    · rw [sumL_const, sumL_const]
      change _ = (lenL C.parts + lenL C.tp) * (13 * nC) * Th
      ring
  -- the residual
  have r := RC_nfV z w C.tab hA hu r (blt_iff.mp k1) (by omega)
  unfold Cert.resid at m1
  rw [force_eq] at m1
  generalize nfV C.tab C.vP = P at r m1
  cases hb : blt P (BIG nC)
  · rw [hb, sel_false] at m1; omega
  have hP := blt_iff.mp hb
  obtain ⟨c, d, e1, e2, e3, e4, e5⟩ := r hP
  rw [hb, sel_true, sumD_eq _ _ _ _ (by rw [← nC_eq]; exact hP), ← nC_eq] at m1
  simp only [force_eq] at m1
  have hk : (0 : ℝ) ≤ kP := Nat.cast_nonneg _
  have hc : (0 : ℝ) ≤ Aut.card := Nat.cast_nonneg _
  have h5 : 0 ≤ (C.parts.map fun p => evP p.1 (∑ v, z v) * (p.2.map (vsec z w C.H)).sum).sum := by
    refine List.sum_nonneg fun a ha => ?_
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
    refine mul_nonneg (hM p hp) (List.sum_nonneg fun a ha => ?_)
    obtain ⟨s, -, rfl⟩ := List.mem_map.mp ha
    exact vsec_nonneg z w C.H s
  refine (mul_le_mul_of_nonneg_right (by linarith : _ ≤ ∑ i ∈ range nC, toR (c i) * bc z w C.tab i) hk).trans
    (le_trans ?_ (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr m1) hc))
  rw [Nat.cast_sum, sum_mul, mul_sum]
  refine sum_le_sum fun i hi => ?_
  have f1 : ((Nat.mod (dig kK P i) Th : ℕ) : ZMod Th) = piR (c i) := by
    rw [modTh, digit_of e1 e2 (by decide +kernel) (mem_range.mp hi), e3]
  have f2 := (single_le_sum (f := fun i => nm (c i)) (fun _ _ => Nat.zero_le _) hi).trans e5
  have f3 := (single_le_sum (f := fun i => sel (Nat.beq (Nat.mod (dig kK P i) Th) 0) 0 (err (Nat.mod (dig kK P i) Th))) (fun _ _ => Nat.zero_le _) hi).trans m1
  have f4 : |toR (c i)| * kP ≤ ((sel (Nat.beq (Nat.mod (dig kK P i) Th) 0) 0 (err (Nat.mod (dig kK P i) Th)) : ℕ) : ℝ) := by
    cases hz : Nat.beq (Nat.mod (dig kK P i) Th) 0
    · rw [hz, sel_false] at f3
      rw [sel_false]
      exact err_spec (by omega) f1 (by omega)
    · rw [Nat.eq_of_beq_eq_true hz, Nat.cast_zero] at f1
      rw [piR_inj f1.symm (by omega), map_zero, abs_zero, zero_mul]
      exact Nat.cast_nonneg _
  calc toR (c i) * bc z w C.tab i * kP ≤ |toR (c i)| * Aut.card * kP := mul_le_mul_of_nonneg_right ((le_abs_self _).trans (by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (A_abs z w hu _) (abs_nonneg _))) hk
    _ = Aut.card * (|toR (c i)| * kP) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left f4 hc

end IcoSOS

namespace IcoSOS
noncomputable section

/-! ## Decoder of the packed data of the certificates. Nothing has to be proved about it: everything that matters is tested by the checker. -/

/-- symmetry list: 9 bits per element, index and sign -/
def mkCh (n x : ℕ) : List (ℕ × Bool) := Nat.rec [] (fun i ih => force (dig 9 x i) fun d => (Nat.div d 2, Nat.beq (Nat.mod d 2) 1) :: ih) n
/-- with the elements followed by complex conjugation, `s` = sign of the conjugation -/
def chX (s : Bool) (l : List (ℕ × Bool)) : List (ℕ × Bool) := l ++ l.map fun e => (Nat.add e.1 120, xnb e.2 s)
def mkCs (B : List (List (ℕ × Bool))) : List (List (ℕ × Bool)) := B.map (chX true) ++ (B.map (chX false) ++ B)

/-- shape of a block: numbers of all generators and of those of degree at most 2 (they come first); generator `i` has 11 bits: 4 for the representative, 7 for the group element -/
structure BShp where
  n : ℕ
  k : ℕ
  G : ℕ
/-- shape of a sector: first channel, number of symmetries, number of representatives and of those of degree 3 (they come first), representatives (18 bits), blocks -/
structure SShp where
  c : ℕ
  nr : ℕ
  r : ℕ
  o : ℕ
  R : ℕ
  bl : List BShp
def mkRp (R n o : ℕ) : List (List ℕ) := Nat.rec (fun _ => []) (fun _ ih i => repA 3 (dig 18 R i) :: ih (Nat.succ i)) (Nat.sub n o) o
/-- the generators `i` with representative `x`, as numbers `i + 64 q` -/
def gl (n G x : ℕ) : List ℕ := Nat.rec [] (fun i ih => force (dig 11 G i) fun g => sel (Nat.beq (Nat.mod g 16) x) (Nat.add i (Nat.mul 64 (Nat.div g 16)) :: ih) ih) n
/-- row `i` of the matrix with the columns `cs`, digits of 40 bits with offset. Column `q` is a number `s + 32 W + 1024 X`; its entries in the rows `i ≥ q` are the digits `i - q` of `X` in base `2^W`, minus `2^(W-1)`, times `2^s` -/
def rowC (cs : List ℕ) (i : ℕ) : ℕ := List.rec (fun _ => 0) (fun c _ ih q => Nat.add (force (Nat.mod c 32) fun s => force (Nat.mod (Nat.div c 32) 32) fun W =>
  sel (Nat.ble q i) (Nat.sub (Nat.add (shl (dig W (Nat.div c 1024) (Nat.sub i q)) s) (half 40)) (shl (half W) s)) (half 40)) (shl (ih (Nat.succ q)) 40)) cs 0
def mkBk (c n G o m : ℕ) (cs : List ℕ) : Blk where
  ch := c
  m := m
  wl := 40
  cnt := fun x => lenL (gl n G (Nat.add x o))
  gq := fun x t => Nat.div (nthL 0 (gl n G (Nat.add x o)) t) 64
  row := fun x t => rowC cs (Nat.mod (nthL 0 (gl n G (Nat.add x o)) t) 64)
/-- reads `m` columns of a matrix with `n` rows from the stream `x` -/
def pCs (n m : ℕ) : ℕ → ℕ → (List ℕ → ℕ → List Blk) → List Blk := Nat.rec (fun _ x k => k [] x)
  (fun _ ih q x k => force (Nat.add 10 (Nat.mul (Nat.sub n q) (Nat.mod (Nat.div x 32) 32))) fun z => ih (Nat.succ q) (Nat.shiftRight x z) fun l y => k (Nat.mod x (Nat.pow 2 z) :: l) y) m
/-- reads the blocks of a sector: for each shape the number of columns (5 bits) and the columns; blocks without columns are left out -/
def pBl (S : List BShp) (f : BShp → ℕ) (o : ℕ) : ℕ → ℕ → List Blk := List.rec (fun _ _ => []) (fun b _ ih c x => force (Nat.mod x 32) fun m => force (f b) fun n =>
  pCs n m 0 (Nat.shiftRight x 5) fun l y => sel (Nat.beq m 0) (ih (Nat.succ c) y) (mkBk c n b.G o m l :: ih (Nat.succ c) y)) S
/-- sector with all generators -/
def secA (s : SShp) (x : ℕ) : Sec := ⟨s.nr, mkRp s.R s.r 0, pBl s.bl BShp.n 0 s.c x⟩
/-- sector with the generators of degree at most 2 -/
def secB (s : SShp) (x : ℕ) : Sec := ⟨s.nr, mkRp s.R s.r s.o, pBl s.bl BShp.k s.o s.c x⟩

/-- sorted insertion of a letter -/
def insS (j : ℕ) (l : List ℕ) : List ℕ := List.rec [j] (fun a t ih => sel (Nat.ble j a) (j :: a :: t) (a :: ih)) l
/-- code of a list of at most 6 letters, see `rep` -/
def codR (l : List ℕ) : ℕ := List.rec 63 (fun a _ ih => Nat.add a (Nat.mul 64 ih)) l
/-- the representatives of the classes, one after another, from a stream of bytes `x`: `p` moves on by `c / 36`, then `c < 252` gives a new class = class `p` with one more letter `c mod 36` -/
def tbR (n : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ := Nat.rec (fun _ _ R _ => R) (fun _ ih i p R x => force (Nat.mod x 256) fun c => force (Nat.add p (Nat.div c 36)) fun p =>
  sel (blt c 252) (force (codR (insS (Nat.mod c 36) (repA 7 (dig 42 R p)))) fun r => force (Nat.succ i) fun i => ih i p (Nat.add R (shl r (Nat.mul 42 (Nat.pred i)))) (Nat.shiftRight x 8)) (ih i p R (Nat.shiftRight x 8))) n
/-- sum of `f i` for `lo ≤ i < lo + 2^d` -/
def sumB (f : ℕ → ℕ) (d : ℕ) : ℕ → ℕ := Nat.rec (fun lo => force lo f) (fun d ih lo => Nat.add (ih lo) (ih (Nat.add lo (Nat.pow 2 d)))) d
/-- the table with pseudorandom letters, without classes -/
def tb0 (D M : ℕ) : Tab := ⟨D, 0, 0, Nat.land (Nat.pow 3 1000) (Nat.mul 0xfffffffff (ones 40 36)), M⟩
/-- table of `N` classes from displacements, mask of the hash function and the stream `x` of `n` bytes -/
def mkTb (D M N n x : ℕ) : Tab := ⟨D, sumB (fun i => sel (blt i N) (shl i (Nat.mul lC (hps (tb0 D M) (JL (tb0 D M) (repA 7 (dig 42 (tbR n 1 0 63 x) i)))))) 0) lC 0, tbR n 1 0 63 x, (tb0 D M).RND, M⟩

end
end IcoSOS

namespace IcoSOS
open Finset

/-! ## 15. The target of a window -/

theorem autOK_true : autOK = true := by decide +kernel

/-- the classes in terms of the graph: for antipodes `u`, `v` every vertex is `u`, `v` or a neighbour of one of them -/
theorem pcl_eq : ∀ u v : Fin 12, pcl u v = if u = v then 0 else if adjb u v = 1 then 2 else
    if ∀ x : Fin 12, x = u ∨ x = v ∨ adjb u x = 1 ∨ adjb v x = 1 then 1 else 3 := by decide +kernel

theorem pcl_inv {g : Equiv.Perm (Fin 12)} (hg : g ∈ Aut) (u v : Fin 12) : pcl (g u) (g v) = pcl u v := by
  have G := mem_Aut.mp hg
  have h : (∀ x : Fin 12, x = g u ∨ x = g v ∨ adjb (g u) x = 1 ∨ adjb (g v) x = 1) ↔ ∀ x : Fin 12, x = u ∨ x = v ∨ adjb u x = 1 ∨ adjb v x = 1 := by
    rw [← g.forall_congr_right]
    simp only [G _ _, g.injective.eq_iff]
  rw [pcl_eq, pcl_eq, G u v]
  simp only [g.injective.eq_iff, h]

/-- for each class: second vertex of the representative, number of pairs, `5 n_u.n_v` -/
def pr (i : ℕ) : Fin 12 := Fin.ofNat 12 (prt i)
def nP (i : ℕ) : ℤ := if i < 2 then 12 else 60
def n5L (i : ℕ) : ℤ × ℤ := nthL (0, 0) [(5, 0), (-5, 0), (0, -1), (0, 1)] i
noncomputable def n5 (i : ℕ) : ℝ := toR (cz (n5L i))

/-- the automorphisms are transitive on the pairs of each class -/
theorem trans_pairs : ∀ u v : Fin 12, ∃ r : Fin 120, vp r 0 = u ∧ vp r (pr (pcl u v)) = v := by decide +kernel

theorem cls_sum (H : ℕ → ℂ) : ∑ u : Fin 12, ∑ v : Fin 12, H (pcl u v) = ∑ i ∈ range 4, nP i * H i := by
  rw [← Fintype.sum_prod_type' fun u v : Fin 12 => H (pcl u v), Finset.sum_comp H fun p : Fin 12 × Fin 12 => pcl p.1 p.2,
    show univ.image (fun p : Fin 12 × Fin 12 => pcl p.1 p.2) = range 4 by decide +kernel]
  have h : ∀ i ∈ range 4, ((univ.filter fun p : Fin 12 × Fin 12 => pcl p.1 p.2 = i).card : ℤ) = nP i := by decide +kernel
  exact sum_congr rfl fun i hi => by rw [nsmul_eq_mul, ← h i hi, Int.cast_natCast]

theorem sum_AutC {h : Equiv.Perm (Fin 12)} (hh : h ∈ Aut) (F : Equiv.Perm (Fin 12) → ℂ) : ∑ g ∈ Aut, F (g * h) = ∑ g ∈ Aut, F g := by
  apply Complex.ext
  · simpa only [Complex.re_sum] using sum_Aut_mul hh fun g => (F g).re
  · simpa only [Complex.im_sum] using sum_Aut_mul hh fun g => (F g).im

/-- a sum over all pairs with weights depending on the class is invariant -/
theorem pair_inv (f : ℕ → ℂ) (Φ : Fin 12 → Fin 12 → ℂ) {g : Equiv.Perm (Fin 12)} (hg : g ∈ Aut) :
    ∑ u : Fin 12, ∑ v : Fin 12, f (pcl u v) * Φ (g u) (g v) = ∑ u : Fin 12, ∑ v : Fin 12, f (pcl u v) * Φ u v := by
  rw [← Equiv.sum_comp g fun u => ∑ v : Fin 12, f (pcl u v) * Φ u v]
  refine sum_congr rfl fun u _ => ?_
  rw [← Equiv.sum_comp g fun v => f (pcl (g u) v) * Φ (g u) v]
  exact sum_congr rfl fun v _ => by rw [pcl_inv hg]

/-- such a sum is an average over the automorphisms of the values at the four representative pairs -/
theorem orb (f : ℕ → ℂ) (Φ : Fin 12 → Fin 12 → ℂ) :
    ∑ g ∈ Aut, ∑ i ∈ range 4, nP i * (f i * Φ (g 0) (g (pr i))) = Aut.card * ∑ u : Fin 12, ∑ v : Fin 12, f (pcl u v) * Φ u v := by
  have h1 : ∀ u v : Fin 12, ∑ g ∈ Aut, Φ (g u) (g v) = ∑ g ∈ Aut, Φ (g 0) (g (pr (pcl u v))) := by
    intro u v
    obtain ⟨r, hr, hr'⟩ := trans_pairs u v
    obtain ⟨σ, hσ, hσ'⟩ := exists_perm autOK_true r.isLt
    rw [← sum_AutC hσ fun g => Φ (g 0) (g (pr (pcl u v)))]
    simp only [Equiv.Perm.mul_apply, show σ 0 = u from Fin.ext ((hσ' 0).trans hr), show σ (pr (pcl u v)) = v from Fin.ext ((hσ' _).trans hr')]
  rw [← nsmul_eq_mul, ← sum_const, ← sum_congr rfl fun g hg => pair_inv f Φ hg, sum_comm, sum_comm (s := Aut)]
  simp only [← mul_sum]
  rw [← cls_sum fun i => f i * ∑ g ∈ Aut, Φ (g 0) (g (pr i))]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun v _ => by rw [← mul_sum, h1 u v]

/-! values of the lists of terms at one configuration -/
noncomputable def TS (z : Fin 12 → ℝ) (w : Fin 12 → ℂ) (l : List (List ℕ × ℤ × ℤ)) : ℂ := (l.map fun t => (toR (cz t.2) : ℂ) * ev z w t.1).sum

theorem TS_A (z : Fin 12 → ℝ) (w : Fin 12 → ℂ) (l : List (List ℕ × ℤ × ℤ)) :
    (l.map fun t => toR (cz t.2) * A z w t.1).sum = (∑ g ∈ Aut, TS (z ∘ g) (w ∘ g) l).re := by
  induction l with
  | nil => simp [TS]
  | cons t l ih =>
    rw [List.map_cons, List.sum_cons, ih]
    simp only [TS, A, List.map_cons, List.sum_cons, sum_add_distrib, mul_sum, Complex.re_sum, Complex.add_re, Complex.re_ofReal_mul]

theorem rec_sum {α : Type} (h : α → ℂ) (G : ℕ → List α → List α) (k : ℕ → ℂ) (n : ℕ) (hG : ∀ u l, ((G u l).map h).sum = k u + (l.map h).sum)
    (l : List α) : ((Nat.rec l G n : List α).map h).sum = ∑ u ∈ range n, k u + (l.map h).sum := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, add_comm (∑ u ∈ range n, k u), add_assoc, ← ih]
    exact hG n _

theorem wq_eq : ∀ i < 4, ∀ u < 12, ∀ v < 12, cz (60, 0) * cz (nthL (0, 0) (nthL [] wq i) (pcl u v)) = cz (nP i, 0) * (cz (n5L i) * cz (n5L (pcl u v))) := by
  decide +kernel

theorem TS_qF (z : Fin 12 → ℝ) (w : Fin 12 → ℂ) (a b c d : ℕ) : 60 * TS z w (qF a b c d) = (∑ i ∈ range 4, nP i * (n5 i * (vl z w a * vl z w (3 * prt i + b)))) *
    ∑ u ∈ range 12, ∑ v ∈ range 12, n5 (pcl u v) * (vl z w (3 * u + c) * vl z w (3 * v + d)) := by
  let X : ℕ → ℕ → ℕ → ℂ := fun i u v => (toR (cz (nthL (0, 0) (nthL [] wq i) (pcl u v))) : ℂ) * ev z w [a, 3 * prt i + b, 3 * u + c, 3 * v + d]
  have h : TS z w (qF a b c d) = ∑ i ∈ range 4, ∑ u ∈ range 12, ∑ v ∈ range 12, X i u v := by
    unfold TS qF
    simp only [force_eq]
    rw [rec_sum _ _ fun i => ∑ u ∈ range 12, ∑ v ∈ range 12, X i u v]
    · exact add_zero _
    · intro i l
      rw [rec_sum _ _ fun u => ∑ v ∈ range 12, X i u v]
      intro u l
      rw [rec_sum _ _ (X i u)]
      exact fun v l => rfl
  rw [h, mul_sum, sum_mul]
  refine sum_congr rfl fun i hi => ?_
  rw [mul_sum, mul_sum]
  refine sum_congr rfl fun u hu => ?_
  rw [mul_sum, mul_sum]
  refine sum_congr rfl fun v hv => ?_
  have e := congrArg toR (wq_eq i (mem_range.mp hi) u (mem_range.mp hu) v (mem_range.mp hv))
  rw [map_mul, map_mul, map_mul, toR_apply (cz (60, 0)), toR_apply (cz (nP i, 0))] at e
  replace e := congrArg (fun x : ℝ => (x : ℂ)) e
  simp only [cz, X, n5, ev_cons, ev_nil] at e ⊢
  push_cast at e ⊢
  linear_combination vl z w a * vl z w (3 * prt i + b) * vl z w (3 * u + c) * vl z w (3 * v + d) * e

/-! the star vectors: twice their components as elements of the ring, scalar products, the matrix `G` -/
def st : Fin 12 → Fin 3 → R5 := ![![0, 2, ⟨1, -1⟩], ![0, 2, ⟨-1, 1⟩], ![0, -2, ⟨1, -1⟩], ![0, -2, ⟨-1, 1⟩], ![2, ⟨1, -1⟩, 0], ![2, ⟨-1, 1⟩, 0],
  ![-2, ⟨1, -1⟩, 0], ![-2, ⟨-1, 1⟩, 0], ![⟨1, -1⟩, 0, 2], ![⟨1, -1⟩, 0, -2], ![⟨-1, 1⟩, 0, 2], ![⟨-1, 1⟩, 0, -2]]

theorem st_dot : ∀ u v : Fin 12, 5 * ∑ k, st u k * st v k = cz (n5L (pcl u v)) * ⟨10, -2⟩ := by decide +kernel

theorem star_eq (v : Fin 12) (k : Fin 3) : toR (st v k) = 2 * LowB.star0 v k := by
  fin_cases v <;> fin_cases k <;> simp [LowB.star0, st, toR_apply, LowB.fb] <;> ring

theorem nv_dot (u v : Fin 12) : n5 (pcl u v) = 5 * ∑ k, LowB.nv u k * LowB.nv v k := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h0 : 0 < 1 + LowB.fb ^ 2 := by positivity
  have hl : LowB.lenS⁻¹ ^ 2 * (10 - 2 * Real.sqrt 5) = 4 := by
    rw [show 10 - 2 * Real.sqrt 5 = (1 + LowB.fb ^ 2) * 4 by unfold LowB.fb; linear_combination -h5, inv_pow, LowB.lenS, Real.sq_sqrt h0.le, inv_mul_cancel_left₀ h0.ne']
  have h := congrArg toR (st_dot u v)
  simp only [Fin.sum_univ_three, map_mul, map_ofNat, map_add, star_eq] at h
  rw [toR_apply ⟨10, -2⟩] at h
  push_cast at h
  simp only [LowB.nv, PiLp.smul_apply, smul_eq_mul, Fin.sum_univ_three, n5]
  linear_combination -(LowB.lenS⁻¹ ^ 2 / 4) * h - toR (cz (n5L (pcl u v))) / 4 * hl

section
variable (s : Fin 12 → EuclideanSpace ℝ (Fin 3))

theorem Gm_eq (a b : Fin 3) : 80 * LowB.Gm s a b = ∑ u : Fin 12, ∑ v : Fin 12, n5 (pcl u v) * (s u a * s v b) := by
  have e : ∀ k, LowB.Xm s a k * LowB.Xm s b k = 1 / 16 * ∑ u, ∑ v, (s u a * LowB.nv u k) * (s v b * LowB.nv v k) := by
    intro k
    rw [← sum_mul_sum, LowB.Xm, LowB.Xm]
    ring
  simp only [LowB.Gm, e, nv_dot, Fin.sum_univ_three, mul_add, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by ring

theorem Gm_symm (a b : Fin 3) : LowB.Gm s a b = LowB.Gm s b a := sum_congr rfl fun _ _ => mul_comm _ _

/-- the letters `z, w, conj w` as linear forms of the spin components, and the forms `80 G_cd` -/
noncomputable def kpa (c : ℕ) : Fin 3 → ℂ := if c = 0 then ![0, 0, 1] else if c = 1 then ![1, Complex.I, 0] else ![1, -Complex.I, 0]
noncomputable def Lt (c : ℕ) (v : Fin 12) : ℂ := ∑ a, kpa c a * (s v a : ℂ)
noncomputable def Fm (c d : ℕ) : ℂ := ∑ u : Fin 12, ∑ v : Fin 12, n5 (pcl u v) * (Lt s c u * Lt s d v)

theorem vl_g (g : Equiv.Perm (Fin 12)) (v : ℕ) {c : ℕ} (hc : c < 3) : vl (zS s ∘ g) (wS s ∘ g) (3 * v + c) = Lt s c (g (Fin.ofNat 12 v)) := by
  rw [vl, vx, show (3 * v + c) / 3 = v by omega, show (3 * v + c) % 3 = c by omega, Lt, Fin.sum_univ_three]
  interval_cases c <;> apply Complex.ext <;> simp [kpa, zS, wS]

theorem vl_0 (g : Equiv.Perm (Fin 12)) {c : ℕ} (hc : c < 3) : vl (zS s ∘ g) (wS s ∘ g) c = Lt s c (g 0) := by simpa using vl_g s g 0 hc

theorem Fm_S (c d : ℕ) : Fm s c d = ∑ a, ∑ b, kpa c a * kpa d b * ((80 * LowB.Gm s a b : ℝ) : ℂ) := by
  simp only [Fm, Lt, Gm_eq]
  push_cast
  simp only [Fin.sum_univ_three, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by ring

/-- value of a list of terms, summed over the automorphisms -/
noncomputable def Vs (l : List (List ℕ × ℤ × ℤ)) : ℝ := (∑ g ∈ Aut, TS (zS s ∘ g) (wS s ∘ g) l).re

theorem re60 {x y : ℂ} {n : ℕ} (h : 60 * x = n * y) : x.re = n * (y.re / 60) := by
  have h1 := congrArg Complex.re h
  simp at h1
  linarith

theorem Vs_orbL {c d : ℕ} (hc : c < 3) (hd : d < 3) : Vs s (orbL c d) = Aut.card * ((Fm s c d).re / 60) := by
  refine re60 ?_
  rw [Fm, ← orb (fun i => (n5 i : ℂ)) fun u v => Lt s c u * Lt s d v, mul_sum]
  refine sum_congr rfl fun g _ => ?_
  simp only [sum_range_succ, sum_range_zero, zero_add]
  change 60 * ((toR (cz (1, 0)) : ℂ) * (vl _ _ c * (vl _ _ d * 1)) + ((toR (cz (-1, 0)) : ℂ) * (vl _ _ c * (vl _ _ (3 * 3 + d) * 1)) +
    ((toR (cz (0, -1)) : ℂ) * (vl _ _ c * (vl _ _ (3 * 2 + d) * 1)) + ((toR (cz (0, 1)) : ℂ) * (vl _ _ c * (vl _ _ (3 * 1 + d) * 1)) + 0)))) =
    ((12 : ℤ) : ℂ) * ((toR (cz (5, 0)) : ℂ) * (Lt s c (g 0) * Lt s d (g 0))) + ((12 : ℤ) : ℂ) * ((toR (cz (-5, 0)) : ℂ) * (Lt s c (g 0) * Lt s d (g (Fin.ofNat 12 3)))) +
    ((60 : ℤ) : ℂ) * ((toR (cz (0, -1)) : ℂ) * (Lt s c (g 0) * Lt s d (g (Fin.ofNat 12 2)))) + ((60 : ℤ) : ℂ) * ((toR (cz (0, 1)) : ℂ) * (Lt s c (g 0) * Lt s d (g (Fin.ofNat 12 1))))
  rw [vl_0 s g hc, vl_0 s g hd, vl_g s g _ hd, vl_g s g _ hd, vl_g s g _ hd]
  simp only [toR_apply, cz]
  push_cast
  ring

theorem Vs_qF {a b c d : ℕ} (ha : a < 3) (hb : b < 3) (hc : c < 3) (hd : d < 3) : Vs s (qF a b c d) = Aut.card * ((Fm s a b * Fm s c d).re / 60) := by
  refine re60 ?_
  have e : ∀ u : Fin 12, Fin.ofNat 12 u.val = u := fun u => Fin.ext (Nat.mod_eq_of_lt u.isLt)
  rw [← mul_assoc, Fm, ← orb (fun i => (n5 i : ℂ)) fun u v => Lt s a u * Lt s b v, mul_sum, sum_mul]
  refine sum_congr rfl fun g hg => ?_
  rw [TS_qF, Fm, ← pair_inv (fun i => (n5 i : ℂ)) (fun u v => Lt s c u * Lt s d v) hg, Finset.sum_range (n := 12)]
  simp only [Finset.sum_range (n := 12), vl_0 s g ha, vl_g s g _ hb, vl_g s g _ hc, vl_g s g _ hd, e]
  rfl

theorem unit_S (hs : ∀ v, ‖s v‖ = 1) (v : Fin 12) : zS s v ^ 2 + Complex.normSq (wS s v) = 1 := by
  have h1 : inner ℝ (s v) (s v) = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, hs v]; norm_num
  rw [IcoGraph.inner_coord, Fin.sum_univ_three] at h1
  rw [Complex.normSq_apply]
  change s v 2 ^ 2 + (s v 0 * s v 0 + s v 1 * s v 1) = 1
  linarith
end

open OMA.S_heisenberg_icosahedron_single_metamagnetic_transition

theorem mag_S (s : Fin 12 → EuclideanSpace ℝ (Fin 3)) : LowB.mag s ez = ∑ v, zS s v := by
  refine sum_congr rfl fun v _ => ?_
  unfold ez
  simp [EuclideanSpace.inner_single_right, zS]

theorem edge_pcl : ∀ i j : Fin 12, IsEdge i j ↔ pcl i j = 2 := by
  intro i j
  rw [IcoGraph.edge_iff]
  revert i j
  decide +kernel

theorem Vs_energy (s : Fin 12 → EuclideanSpace ℝ (Fin 3)) : Vs s [([0, 6], 1, 0), ([1, 8], 1, 0)] = Aut.card * (energy 0 s / 30) := by
  have h := orb (fun i => if i = 2 then 1 else 0) fun u v => ((inner ℝ (s u) (s v) : ℝ) : ℂ)
  have h1 : ∑ u : Fin 12, ∑ v : Fin 12, (if pcl u v = 2 then 1 else 0 : ℂ) * ((inner ℝ (s u) (s v) : ℝ) : ℂ) = ((2 * energy 0 s : ℝ) : ℂ) := by
    rw [IcoGraph.energy_split, zero_mul, sub_zero, IcoGraph.exch_double]
    push_cast
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
    rw [IcoGraph.A_edge]
    simp only [edge_pcl]
    split_ifs <;> simp
  have h2 : ∀ g : Equiv.Perm (Fin 12), ∑ i ∈ range 4, (nP i : ℂ) * ((if i = 2 then 1 else 0) * ((inner ℝ (s (g 0)) (s (g (pr i))) : ℝ) : ℂ)) =
      ((60 * inner ℝ (s (g 0)) (s (g 2)) : ℝ) : ℂ) := fun g => by simp [nP, show pr 2 = 2 from rfl]
  have h3 : ∀ g : Equiv.Perm (Fin 12), (TS (zS s ∘ g) (wS s ∘ g) [([0, 6], 1, 0), ([1, 8], 1, 0)]).re = inner ℝ (s (g 0)) (s (g 2)) := by
    intro g
    rw [IcoGraph.inner_coord, Fin.sum_univ_three]
    simp [TS, ev, vl, vx, toR_apply, cz, zS, wS]
    ring
  rw [h1, sum_congr rfl fun g _ => h2 g] at h
  rw [Vs, Complex.re_sum, sum_congr rfl fun g _ => h3 g]
  have h4 : ∑ g ∈ Aut, 60 * inner ℝ (s (g 0)) (s (g 2)) = Aut.card * (2 * energy 0 s) := by exact_mod_cast h
  rw [← mul_sum] at h4
  linarith

theorem tval_tgW : TvalStmt := by
  intro C pY pZ pT kG kE s hC _
  have h0 : Vs s [([], 1, 0)] = Aut.card := by simp [Vs, TS, ev, toR_apply, cz]
  have hk : ∀ k : ℤ, evP [(k, 0)] (∑ v, zS s v) = k := fun k => by simp [evP, toR_apply, cz]
  have h1 : C.tval (zS s) (wS s) = (C.tp.map fun p => evP p.1 (∑ v, zS s v) * Vs s p.2).sum := by simp only [Cert.tval, TS_A, Vs]
  rw [h1, hC, mag_S]
  simp only [tgW, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h0, hk, Vs_energy]
  rw [Vs_orbL s, Vs_orbL s, Vs_qF s, Vs_qF s, Vs_qF s, Vs_qF s]
  · simp [Fm_S, kpa, Fin.sum_univ_three, Gm_symm s 1 0, Gm_symm s 2 0, Gm_symm s 2 1]
    ring
  all_goals norm_num

/-! ## 16. From a certificate to the window inequality -/

/-- a multiplier `c` or `c + d M` with integer coefficients that is nonnegative for `a <= 1000 M <= b` -/
def linOK (a b : ℤ) (p : List (ℤ × ℤ)) : Bool := match p with
  | [c] => decide (0 ≤ c.1 ∧ c.2 = 0)
  | [c, d] => decide ((0 ≤ 1000 * c.1 + d.1 * a ∧ 0 ≤ 1000 * c.1 + d.1 * b) ∧ c.2 = 0 ∧ d.2 = 0)
  | _ => false

theorem lin_nonneg {a b : ℤ} {p : List (ℤ × ℤ)} (h : linOK a b p = true) {M : ℝ} (ha : (a : ℝ) / 1000 ≤ M) (hb : M ≤ (b : ℝ) / 1000) : 0 ≤ evP p M := by
  match p, h with
  | [c], h =>
    obtain ⟨h1, h2⟩ := of_decide_eq_true h
    simpa [evP, toR_apply, cz, h2] using h1
  | [c, d], h =>
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := of_decide_eq_true h
    have h1' : (0 : ℝ) ≤ 1000 * c.1 + d.1 * a := by exact_mod_cast h1
    have h2' : (0 : ℝ) ≤ 1000 * c.1 + d.1 * b := by exact_mod_cast h2
    simp only [evP, toR_apply, cz, h3, h4]
    push_cast
    rcases le_total (0 : ℝ) d.1 with hd | hd
    · linarith [mul_le_mul_of_nonneg_left ha hd]
    · linarith [mul_le_mul_of_nonpos_left hb hd]

theorem parts_nonneg {a b : ℤ} {l : List (List (ℤ × ℤ) × List Sec)} (h : allL l (fun p => linOK a b p.1) = true) (M : ℝ)
    (ha : (a : ℝ) / 1000 ≤ M) (hb : M ≤ (b : ℝ) / 1000) : ∀ p ∈ l, 0 ≤ evP p.1 M := fun p hp => lin_nonneg ((allL_iff _ _).mp h p hp) ha hb

theorem pev_nil (t : ℝ) : LowB.pev [] t = 0 := rfl
theorem pev_cons (c : ℤ) (l : List ℤ) (t : ℝ) : LowB.pev (c :: l) t = c + t * LowB.pev l t := rfl

/-- The window inequality from a certificate with target `tgW`; `S` is the scale of the certificate and `eps / (S kP)` the bound for its residual. -/
theorem win_of_cert (hsound : SoundStmt) (W : LowB.Win) (C : Cert) (S : ℤ) (eps : ℕ) (pY pZ pT : List (ℤ × ℤ)) (kG kE : ℤ)
    (h1 : C.chk1 = true) (h2 : C.chkT = true) (h3 : C.chk2 eps = true) (htp : C.tp = tgW pY pZ pT kG kE)
    (hS : 0 < S) (hG : 6400 * kG = 3 * S) (hE : kE = -30 * S) (heps : (eps : ℤ) * 10 ^ 6 ≤ S * kP * W.ep)
    (hp : ∀ M : ℝ, (W.a : ℝ) / 1000 ≤ M → M ≤ (W.b : ℝ) / 1000 → ∀ p ∈ C.parts, 0 ≤ evP p.1 M)
    (hY : ∀ M : ℝ, evP pY M = S * (LowB.pev W.y (M - (W.m : ℝ) / 1000) / 10 ^ 10))
    (hZ : ∀ M : ℝ, evP pZ M = -(3 * S / 20) * (LowB.pev W.cz (M - (W.m : ℝ) / 1000) / 10 ^ 6))
    (hT : ∀ M : ℝ, evP pT M = -(3 * S / 40) * (LowB.pev W.ct (M - (W.m : ℝ) / 1000) / 10 ^ 6)) : W.Holds := by
  intro s hs ha hb
  have h := hsound C (zS s) (wS s) eps h1 h2 h3 (unit_S s hs) (by rw [← mag_S]; exact hp _ ha hb)
  rw [tval_tgW C pY pZ pT kG kE s htp hs, hY, hZ, hT, mul_assoc] at h
  have h4 := le_of_mul_le_mul_left h card_Aut_pos
  have hG' : (6400 : ℝ) * kG = 3 * S := by exact_mod_cast hG
  have he : (eps : ℝ) * 10 ^ 6 ≤ S * kP * W.ep := by exact_mod_cast heps
  have hSP : (0 : ℝ) < S * kP := mul_pos (by exact_mod_cast hS) (by exact_mod_cast (show 0 < kP by decide +kernel))
  rw [show (kG : ℝ) = 3 * S / 6400 by linarith, show (kE : ℝ) = -30 * S by exact_mod_cast hE] at h4
  exact le_of_mul_le_mul_left (by linarith) hSP

end IcoSOS

namespace IcoSOS
noncomputable section
def WT : Tab := mkTb 0x110a001e1030000a20c400300e01601226400002701f0f30930540d60000030010000050bd00b00300104926001c03603d00303f0c000002800501500000601407c00700c01c03100a02000400501b05b00805903702d00602c02500600005900300103b0040030580450cf0bd01503701d05b00e00401100802f00002f01500b0260ee05800010201801701d09900804a02b00700800200502c14007100000000301d03f01002b00d06600506c0000190630ac00300003f00401300601f009 0x1e414c343c 1763 1806
  0x5a1e182afc601812544e120c0690180c0648180c0648180c06242d991b0c4b1e1b180c4b1b180f0c09271815120f0c0648150c06242718b41e1b185a1b18fcfc1b5d1e1b18127bfc18150f4e1e1b1815120c03481b18120f0c275d7b1e1b1815120f0c0603481b120c036c18066cfc1e15120f064836421e841e182a1b120c2721631b0927fc1e1806241e1890211b120c09931b0c094b1b0c094b5a201a381e18120c06483e184e201a140e261206481e84180624393615120f241e1b120f0c481f19161007251e1815120f0c064812481913253c1904251e181203241815571610251e1815120f0c0624271824631b15571c10281b0f094b1b6f1e3c1e1815120f0c06482c1806481e1806481e18120c06484e0d2b0600fc1e1b18120f066c1e1b15361e1b18120f0c0648661e120f06b45d4e0c064869213621122d2112094bab18301b0c2d1b0c0927fcfcfcfc3f213f180c2a211b09276987215a1b12302240211b51221c132e211b120c096ffc6987215a1b1230211b51221c132e211b120c0903fc215a1be4211b51211b1209b7fc2118120c06481b180c2a21f3211b2d211b120927fc211b12094bfcfc5a185a1812302112096f2b7e1c13311b361e122a1b120c4b1e1b120c0903480c094b1e4e0c09060324142f692b1a0e0b2c1b1809066c21181206481b18120c06242151211b18120c09060300fcfc1e3f2160211e1b1812301e182a211e1b18120c060300fcfc63185a1812541b120c27452187181230211b0927421e841e182a1b120c4b66221c130d0a0725211b180c09064b221f1c130d0a25211e1b18120c094b1925211b0c094b1f19251e4e211e1b18120c09060348fcfc1e4e5a12e45a1230231d29211b51120c096ffc21631b09b7fcfc3c1e3c1e182a1b0c092721631b0927fcfc1b1230511b0c09b7fcfcfc120c0906241206481e18120c066cfc1e18120c0690180c0648180c0648871b1230291b511b0c094b211b094b1e18120c06242d0903fcfc1e1b18120c0906036c0603481e18120c060300fc0cbd0c0903fc18fc1e180c0624120c48066c120cfcfcfcfcfcfc180c064848180c0624b4211254f9fc0c750c096f096f1b180f0c094bbd361ea815120fc01b150f2d1e1815120f0c066c1b096f120f0c066c4e0c064824120c094e1e1b150c09961b180f0c0906271b180f0c090603240348090648211e1b1812240f0906036c211e36211e1b1812271e1575211e1b15120f2a211e1b1815120f094b092a211e36211e1b1815120f0c0906036c1e15120f092a211b15120f090603241b120f090324180c24211e1b1815120f0c09060348180f0c0906032415120f0d0c0907060301241b180c032415120f0c0908060324211a1814120f09080603241b180f0c0b090603241b180c0301241b180f0c090603022421152a211e1b1815120f0c0906036c0f092a1b0f090603241b180f0c06241e1815120f0c0624211e1b1815120f0c090603241b0f090603242118150c09060324150f0c060324211e1b1815120f0c0b090605032415120f0c09060324211e1b1815120f0c090605034809271e1536211e1b1815120f0c0906036c211e1b151227211e1b15120f0c094e211e1b12094b211e1b150f090603240c090603481e1815120f0c241e1b120f09060324211814120f090806032415120f0c0906032422211e1d1c1b1815120f0c09060324211e1b1815120f0c090603241b180f0c0624211e1b1815120f0c090603241e1815120f0c062418120f0603241b120f090324211e1b1a181514120f0e0c0908060324211e1b1815120f0c0906036c1e15361e15120f0c2a21122d15120f0c0a090603242118150c09060324180c241b180f0c090603241b180f0c09060324150f0c090324180c24211e1b1815120f0c090603481b180c090603241e1b150c090603241b180f0c09060324180f0c062415120f0c090603241e1b150c090603241b180f0c090603241b180f0c0a09060324180f0c06241b180f0c09060324211527211e1b1815120f0c090603481b094b1b0f0906032403240948181224180c090324180c0906032460211e1815090603241b39211e1b1815120f0c090603241b0f511b0f0906271b0f0906032409060324090603480906481e1b159c120c09066f2118150c09066f1b156f1b0f0903240324211e1b1209060324120c2a211e1b1815120f0c09060390090627180c0906034809241b180f0c090603242f0924213f32211e1b1827211e1b1815120f0c090603240e2f1b0927192b1a0e0b08261b1809060324221c1916100a070425211e1b1815120f0c0906032447153323201d1a1714110e0b08052615120f0c2a19100a07281d2f0f092a1007281d110b0805260f0c090603242f2d180c0906241b180f0c090603240b26094815120f0c09064b360f0c2d0f0903242d1b180f0c0906032409240301241b19180c04030201241a18100f0d0c0807060201240a09060301483c180f0c06240906240b080526090603240100
def WC : List (List (ℕ × Bool)) := mkCs [mkCh 24 0x76b75aecb5faed66a54fa350a813a9bcbe55238fc762d118740e01, mkCh 24 0x76b71aeca5f2ed64a54f2350a803a1bcbe54238f8762c110740c01, mkCh 20 0x2793496492391486411f8f42611078341609038140601, mkCh 20 0x2713094482311084401f0f02611078341609038140601, mkCh 20 0x2713496482391084411f0f42411078301608030140401, mkCh 20 0x2793094492311486401f8f02411078301608030140401]
def WS0 : SShp := ⟨0, 240, 15, 6, 0x3fffffc903f2c1fc003ffc0fc603f0c0fc807f14100001818018001a1c01c2008040, [⟨25, 13, 0x420240080a0040c01000006308600c028670cc030238460d21a00680901002c0500e⟩, ⟨11, 4, 0x48010040800002180308e11804808⟩, ⟨37, 21, 0xc21a4288010c4008400600a000040c618a30062940290720c318638ac01801c03109210320648ad156034048080162a80500e⟩, ⟨28, 12, 0x18434851002188010800c0140000818c314600c5280520e318038062123205580901002c5500a⟩, ⟨10, 4, 0x610a2200300818c320c31c840c9⟩, ⟨6, 0, 0x610a2200300818c3⟩, ⟨7, 2, 0x1882906108200423846⟩, ⟨7, 2, 0x1083105208200423846⟩, ⟨8, 2, 0x204448808c1142004538a6⟩, ⟨12, 6, 0x204448808c1142004830c7158030538a6⟩, ⟨8, 2, 0x20434889002202304838c6⟩, ⟨10, 4, 0x810d2224008808c120e418630c7⟩]⟩
def WS1 : SShp := ⟨12, 120, 11, 6, 0x3ffc1fca03f040fc703f10004001a1c1201059180181007000, [⟨25, 9, 0x620240083201400818c218030c200420860080000028670cc1182380900e0180400a⟩, ⟨14, 4, 0x9002028010218030021042000008c11c03806⟩, ⟨36, 14, 0x184408011121884100211420630c51803202304008a12003005000014a0148390618c31c538a91502980480700c0205500a⟩, ⟨36, 14, 0x184408011121884100211420630c51803202304008a12003005000014a0148390618c31c538a91502980480700c0205500a⟩, ⟨14, 4, 0x61002188010818c3202304800c020e418630c7⟩, ⟨14, 4, 0x61002188010818c3202304800c020e418630c7⟩]⟩
def WS2 : SShp := ⟨12, 120, 8, 4, 0xfca07f041fc707f1010410191c01c7007040, [⟨16, 6, 0xc0100000610820042101200400c3286400e01402006⟩, ⟨8, 2, 0x800002080102400802804⟩, ⟨24, 10, 0x20030050000202304508011843485100214600c82904188314538a600e01402006⟩, ⟨20, 6, 0x20030050000202304508011843485100214600c828c414c01402006⟩, ⟨8, 2, 0x200300808c1184288820c5⟩, ⟨6, 0, 0x800c0202304610a2⟩]⟩
def W1 : Cert := ⟨WT, WC, [([(244140625000, 0)], []),
  ([(0, 0), (244140625000, 0)], [secB WS0 0x72578a89aa52674614c901cb8a656f0d4533c5a882230395a4017e3852cf2de2d2550f954c4469f9e41f19a4442040b15ca0b308012ec0db20b0c2c26d2b7cd02d66624127a147a09adcddd91c88b0d0c848d715bc5a30659156b8b3acd2155f3df4d468e8ff9cceb14030d0721ab6978347d2d67d7502adc206ae5a21d29abb1ef6fd4c2a39b32fc9abd17b99789b531e658cc8472802e8c43eabcd2e4690ceeb059dbff1c27629fd310841978a68cfdf0f0d97cd7305735cc513e3c5a0c6f88b38341d547041c450958f943cffcfce29305e0b4e3004d312f7ab8d75d0e0c950b6496ebd126849f491f57170c3d40c25a15b4a9e0b6e15d127d970536198146f359360a83c8c5d7499fe5b93f0bd4854221e8695d2d80f17751bb6f0c3b3fc82acc6b4b5a4bd538b4b28632a1d9031074ffb59c541dfcb56e1c706031a2b4d2842c0c4c03cef8be12d63c92e4d1add4af286d3b8f7c49f95a75ea3ded46f7074e0bb04bbd4e10ec00dd0f615e88eccdf314d395c1462a5595d187d809388cd98db0216f0e7c4ed4375cbe89a6b22d54385dffa28a625a6e17a561b11e9c0721325853e7d4762fac9f21bc28d1a8605caf9296d52937f709036cf571b962,
    secB WS1 0x306b6be91d37ae9ce0f1531a28e5aa21a783f280cc028136869606f23516135b1bb877a3512661bc966193a8fd4e59b01ba80c77c0a52279ddc99553b2ca85ae2dbb1655c4acc9af570ae0087365aa3b2b17953fe5ef9441bb420464a317ab8285de522198c5cd1a484899acf867631b62f8db66b6f77ca8b97daccd09537bf1267c235405f41bc85ebc8e104bc93fc4321abe6b4b2b5191208cd17b17081bb07aff718c6a7e46228f8620eaa6a8efdf0456207917318c1e5d18ca7fd2d6c765cf60130d1ffa228c5649b65ea88ad5d1b38a65607f05129251a926c82d3a68d6b2a642,
    secB WS2 0x43ad30e7c6c5306ff79c670c224cf91263c53eb3922cff679bacc3e77a45ec01172af010e3f172636e6700b11cf4947c3e6421046f05957684533ca9e1]),
  ([(805664062500, 0), (-244140625000, 0)], [secB WS0 0xe858f07569702f72c3f26e8885931bfc8a14e89c9566da0390021edc2db6dc09eba0b326222bbf4483da4a070c93cc20e21f0393c82e59fdcc67bf1fa95c239a47aa2d2df67c68185af7dc81648881273e894025b98a0dba8894bd545e0e4a1a978251b2c1cfdd359f66f333be755e1707407bcf5f5d248ee857895b401abd543af7d7d657218c4ba5ebf5a5bc11ef34e5d13ab15c7b2d6aab86fe0d696ac3a22f63fb1283fd54dc11ae8d1d168305fbfc09c6a602e1a305ebb54e97fea68d9ed2261a1417bb5ab32e1f5e5ecbe3ed4d132470c11705f66f55c25c286836841edb17e8c21a86236f3c755a2b85db611270ab7fdaff4418c190c18d2aaf918ed5dc6c7b1aa974de3ec1768a26ed1eaf6c9a9ee8f2419d1b7daddd21954d91eddb41862ec869cae2dc7f1639fd27e7409031611e305389d6e8219171467300541ea0cffbb16ed521d0fc8dd27d5b7ea517dd624db20ab88394e4e07446b620d0670751d037b98b5bdd103776fe2a4c31249e539f34023629a09cfa601b12cf3372a956449ca153fc2268ebada32b6cdbc846d3c5fbb955bcdabf0b2164bd34f6c3a4cd2eb9e401,
    secB WS1 0x234ed26df08d76b83939b291a4990623201238a075039fd5eb48e297da7ec824258f78cda55fe46d785094022bc9038635526289b198ce03da36917e9e4ec7cf0df61c426ae5915798805525b41927baca71658c199b916665b6adb909b11a76c7b05888f4863bcaafa7e7f6fe58821e99a4a61d776d2d578b6185833d8bae007a2579a9cd5c40a3842fb920bc215683907a4568642c89b834be98795fd28ac0812f5f7134cae75be230cd296d110344ff60ce259c0a3071d84dc4e6c247b4f373074c457a1f20a2aea9d2d030e7fa6cb085f7170c6ab5090413aa1133b1e230e918dae9dbfed5aab5a68233b1cca9b44827737239f1022f90c8958434a434549bdbd652262,
    secB WS2 0xf274595133c22de8298e0be39ec2604fb9a8985c20debc5c9272df7b251ad51ddebb15d7d8bc3563be021014c3325f09a61])],
  tgW [(-923159221546138364554720051200, 0), (462828138283201567129600, 0), (22531687907710659842801664000, 0), (72255229229919276892160000, 0), (1154775721015928422400000, 0), (-4255268329167519744000000, 0)] [(-10483889559128619614208000000, 0), (-215646072063613992960000000, 0), (204213614040789811200000000, 0)]
    [(-10595462765439979880448000000, 0), (120646156361442263040000000, 0), (56597580942095155200000000, 0)] 32985348833280000000000000 (-2111062325329920000000000000000)⟩
def W2 : Cert := ⟨WT, WC, [([(244140625000, 0)], [secA WS0 0x3d0e46b0a2d955209abff6f9b302a53e6c9eb2ccd118fff1c14e72858f4fe078ae7a22b1ad9138fcb3d1be266b13c4f82391b8ebcb447466bb95380efb54de4320319fad51de679236d6d450ffcc32fa6672c11abd06544e2678e1dc4cd6bc6514bc046842cc043dbc53e142afb2230d2870a0644382c4ef877694686a3535c957bebafa85f3f19583c8740c28c0eaa69fa05a0fda59df62589147fce31558142180717a601284fa15db5015e80e7fd0daa614f1c89ac661fc35359d419da9a2127d0867ffbdc62dfee51d1c852d36348042fe26ac06f1c02ff43d8f2a7ae62f10d1531d889c25e7047e3ba090ed2a6851e4bc1bc8839cf48b93b744e6edd2e4525d5744f37db5cd6fe4d2be40d02e430d6d33aef2f733dd53797caf7820c6244e8c8a39a2f607774e62c1c4acdf76c535fceddf6472a9a7ce09847d9a803eaf748a1855a11d647ae244b543af228560e886126a8dbd5af8989ebd085fd91cf327c454ac1f96dbe625a04562e957368c03d48f5491facfebb82355f24660f22ed27aaedd1491051f6386a5a00354d23fd794077145118f7a109c7c62b16133bc09cee7098df11fa161fc8f4cc57176389ce9171dddc25b373f96ebb952bfec351381b9a4b88d6bdb02fab6e490fd9d6da8f89a1dfe7abb81e02e456028c7620ee39eecdf931e01669dfd92047b6bb6c88cdf3650863774a54669c92862125a61ec23e024f9b247772e1f7ce21baac0dfa526f0deb9e66d0b9c1e4a8665308f00b27e7b0ceac7630cdbfedfd13b6297b7a47cb918057dc77ade9ee578f5613cecec1fd971c7ac929ae9dca42832e5747f1307d7d78253c3647106518a6bcaf117d16e4297e1d246bfe9ee352935261133cb2e504a019ccff118faaf32b66bf914352f52abbf3b09a7c8bb423ccf67878416078b3e28b7aea3c08ac15874333758eb6753e5d7cf1a13f8b76b3c34b3ad4a14c5c5132851343543032eb6f3e5383323d14b5eb8d411c8a4019e4c923210a1430e8f364c24edb093044bdd2e2e490bd6d64a1308de0e26f10fe52553accaf29372100b69cc82c2ca7a85bb736fd52bedb0bc29e9442633234fd0b3cdb6f389351afaaf035930c406ca042641cd11320f8cdd719d8890014ad0df750dd763cf330473793b2e32fd2d78e1b122ab71cd996dea4ece94d8e44bdb4c8205e1ad956d03c3e1363d9681d117f6de8553a9fa691312edbcbb2b16cdf754b38bd9b0a89dcf2a019037e4239ce43f5df93e87f2fb08279ff35580ebdd679687fcd00bd25726b4a368f2ed3eab6c4abf2365f9f4bf829c8e633cbb19bbc4d8f81759859495204304191a502d0f72d16f4d351977b7aa4c5021d5a96f859b5d006df38a7bc040559820af8f7154bf4817dbea92924ea16d8b263b7d7ce55fdc4355523fdfb282414723246bcf13b222b146ec97d1631ca7c0d8051db1834f830df906f2ecea0c230a9638f4aec573619b4c6899df4e53906908a809eeb647534ea776e120a8a74fa83f746ba5660a65d6c22b77ca67a80f0f882eb673764993e21bc870e9fe222bb3128381b69a2ed3c1937467b6cb19423b99a457663237c8c764e7695ae32591b956fb21e729ebfcf48a0a618ae90ca4ca27d7194cebe1af229958cf4bb67552055f310cfd5b7c207a5ccc9db729e3557def5cd1b7c314a923550c0f011c46b4206c52ea8200af8702a9a5918ce0c5b75da27a2f0de51777d7161c3af3520dcc00edb4187743be3c1381a1d0eb46c757a8c002741a460dd3d0c1a010c1c8df6b54cc10bf37e331fd68eb9a1148650af51aa01eed2b5279e0488d11cf9448760423c99069abfbc933ff7778b6e1c4bd935d373350e076877192e599d671fe8e291213605eacd94de36b546fd61022bdd3db6b4caf7c76058f2b00633d81322f483946b2d884191bb36b7344c13cf163f7631a5331fb75a5002d9f2422247dda42816c7bfa3b458d3964808d12a32104489bfc3cd65c3e8c1583e2cb3b94f26b9c8c70149e6d0c454204e25418fa3115c0b556d3692ecbc8d386ecf7acca018b6bb0707bf70328e961ebe7c0c46e6dae03abc2dd48f40cd365fc52bb74836e457f1a8d77c548c3b0b3468bd2179efdbf50c411c38ec5d60c44c2fd45cab8cb09c0cf92d983bd4fd6e287bbbe85c991f63222781c9903d3d3351a2d311b82ee84c5147ecf1dd418f17cf3f22ec729150c22744c3a84ffa5456fd4c3b8f37bfff365acccf16c5b3a81c54cde33756d01499edadbfdf0ff89faf4320e56a45d46e73e84d9aca42da03972ecf3778e2c3d68f53b82107845711af44b506844c6fdc45ef11141550573c34f75c42b119bad53113f5b0ecca174a8e8ccf05a2486db4af4e7aa774948e1fd13b42124f73ceddf5c735ead2c9c2d54a80f6e469ba7c88f629c5e56638e7460e9a27d93b3ed2875c8c625cd4478b53a508906a951d0d1678caee7cea1a120ea7980f5bf542e7c38f81c8ce02f3db91906155e88dd9809f4a422cf3d52b1de8699eca629568b8e98889ab9523ae35ce596627a2fe82661bdbbfe5a630be2db2a8eb0b3040938e5c43976165f61aa4d3dd8caa0e8b51a40aa3082640ab036be7bb0b1e2a0e9eddc8bbd46a202b5add0ed8c4c54f4369171d3a1cfb2b2a8115fa6bf6e2f39a4c3a70f1cc6b1b05493cfc51957412550cbf49343374067b98e20646690bf91e23063607daece849c910b8454ed5e4d2b1f2687d7703093491fcc8a3e3d7d786c1cf36d02b2a96aea98b7d1662c0ddba78cfa5c921e2770299fed4ca951a05aa8b2b4353a71a86da4945fd6e921b24fb2434c0704cd40e1ed397ff05488ae289f13a21c4cc5c4d831d36a95584f9c03f0417753bb93d320f49819f3685750aa89bc82584fa16ea34df086d288aa4cda9471b68d7459494eb667c3c3e5ef2d1bc6eb5d202135a07d510bf36cf46c1c1c2c33b88f11159567397b934a2d5fc96d26639ea69b4ad408d61bd10a7521d0310ada9d4bf19198e5bfdad0530deaa6eccbf8cbad1fea67be1f1529834eb30de1bb563f446826,
    secA WS1 0x39b81c67c99c2bca4a8b99d5abb40c992da788a8377aa342b759a68306eda0f5055b0bed6ec3577e841e75bddf2b0e548ae64dd0ffcf879ef785dba99ab4c7140f24a53d9a6299ef9e360be5fc7a5f85a0e225a1dba30b1ea733158cd6efce5eb08e64b058b521d28776253884df4c8f922557bd5fd46aae4fc576cdc87408690682c368122f3dc92182e407b3874fd46c619918d963297d7aaf63acef81b598353344e4e71ed9a1bdc9d45dbe3e1f634e38e5b19caf034b62a739c22d2209d3314b81e321bd6100cb50f5ceb6f4e0abccee9a9050b8ecacd75147f68c7ae5aa3a733200b3ceadac25c34cb82c83c71b9d5f7b34894b291f3c2bc5d3f2381b71dd1a5d498c48042bc3989a608e4605cca60ad5509af4ef56fa2f790cb08b02f2264f0ea1934c960374101636b7073308f1950f988fb7edaf232ab91df07ca2196b17d4115513addf1acbbfd7c772a955990426374efc392c7b6e3105101d5ebf214fdc56732fcaf86ae5c0bb1c5350e941afb12f1363b578cb398c88f114dd1aca13fac44ee64b95804c84cd660702a8590c14b0b932c31814f2fab0c32a3e52578e84a8eee0a495fd99126692f5d8374eef026211fd95cc1791df61c5590db894690b89a816c888adf6e5d478e41975b255b15a8f4e2acf37e969cc94ee6ed5f5c4311ae405941604319f9661f2c572327307654583fabff1f9aeeaf6e0358ad1e4c27b92e13dc62f7febe9be656ab15521f09512f6e6f4772bebbfc288d51d58729b3213c5ae2cc69f77247bbdd46200a80890d4b588b69a0d996ca79d692ecc79778582b998726a0c6786ccbe5d4a7839a19766be371e77cf86fca764e2767f829febd10e3adaa5e98c47e94e9fb8cd6c6db87f3f347010a179b6d1b42c3fad94b1c120918af7e174b27c55756f41e41e48d3093ebff61fab3f7a0b8e5e5a1a58735289ec8d867f1343dc0e3ca8684cd1f97fe07f6cc01e0129488e6e31bc692d75535920055087ec1171a8994597db169a3dd4c92f2a5a96f8898218f59cb0049dee5bf74381513ac2e0e37205b3975ec89d58efab3288678e0f93e49a79dccf87932781ed016eaba490dcb779fda0c14e3d7b02ba2e9d3396cfe044b2ce59822372a8b288e68584ec5f5567378120c75c24582ec9d95abb5b9ab9042f5bcdc6b429c121c5508726e99b6b95b4b90d0572b142f29bbef19df881a4410a46c344f196624031a4e0cd0826d7c3219655dee27b9113c3b168508e847e32f366cdf28138cb612d7b7b22c743e7ce6593655f7e699f94f546f353ddd8e59072660bdf2d45d8f2806252ad36795f171d801ae90136a9cf7c75823e9b9cf4f648791231e732dd90ac4195e8660798cabdf2c03d61b9e65fac54b721f7762815dc59d9e8a0398c48644f9da8760ba0eda2292d328f9ae2af438a63bdda270776e6443a22ee9d88bc70212ef72483c554b5728e72a3d2e410f2069cb86a348e025763318c5f22c8ca2aa25077ef8a95dddb070b15f25489ed7673f42794fb475ba8f65313796bae8ae6ccd4481b94e64ec94891bd3aaaeaa168d8f515d4826c54e0dfe246db88205d0e148f9193f2ba326033a8218a49f5e78d841a225cbd86d841d9b1b6a7a67edfd79e00aa784a3c7ad15b8b8e351bea1cf2da4912aa3f4aa7b2c3af74387b5e5a6d356b1806e16c8831ffe8b2e287883612c8659f8c91da43a91362747f05cd58615f64a4c1c63ce59977e1c5d0a77311f97dddb1594b9b3838f2f097416c318905b9725f4509d8ee549a30b6357c77819eec21cf14ad50924f1b54285d9d7fd61640fc969a7af3be7bbcd5bf3a877f0ee99515cb6fe19f43c1d9cca998b5b459f0d54eae57b9098cf454cf36b60139144ae74c251d31335793cb8afa7e566428fd183e33c89654b7d89c443a0e121fc183fee907dc5012317582d8d7ab6f8460903d41ecef878932736334b6cb05eac77465e354fafc9d09567762bdc12b6edb24fd128eb2c8e4b0d935d87b80f89f5cea2518b5643d0230c7183885aaa9a219225b8efdb7e7ab63d3a5d7718de7f1dbb245fe705fb2ac786ffdc9dfb967c6b139ac334ec65f0cc82212a4a17d6f069df0615828ac5f3ddf7e00c8e879b5d76266aab6c54152c6cd31ca9ef11948d45387ce27e3fbd2b22ce008cbbc9c777590ccbe770a1d71fe07f115ce09944f4ce0887435f05c5af5394de84d45a0dcb6666802d04f6ee62340e1c8362fa15f7ea6da2b3ffd85cbb7fd09299b2da0dc91ff7cffbae2987188b313f6cbbeb0bd429f7af6f257f581fca8cf7617ca44958aa7b60eb3d2e47ab2075674b9d4730783aa153414679b589e217079f0f1985bff9450821362c65d7ae8f45606b842518b7946ec1c4c36d7cbfeb74e205f42b6ecb72f1bd0024a55a311f501d6b430e12a104f2211e7376de2d150a43241060987e3c80df92c8b2ac109d6c218aec5c69aa54b8257b3e94c698f461384e08ebe1b41850ebbe0e52b68f055fdb73942f1a0e354810f1a31ae494af61fbc05abaa9df75767f6e7b302e4798a711c687b64078cff2682d26036eae9452ee4012f861d0cb34aeed86b2a1ac11655dca9c9d71b505b34b9caf0662a9f406f6fe836acebb8269474b138a0baa10748f44eadf50334d88298e65a659256e52cc90e769ed835899a28db824503a5efe10eba7279b736c608cb26bcaf4484ebc7731aebfff3c35e6dd00aa963961c8b1fb4c5b83e5e72e20e54b7151ee68a5fbbc4af1147a054cdd914bd4dd3c47ffdae548443e5ae49290362313a1daeb68a4a2f3edb0626bc3c0c6b38773193afd7fdf3d05fe872065365dc59ffb5ffbe275e2217005d22a0dc1d63db70cb811225d003a8461f2baf44b961d76362a2fce303decb4223b56db47eddb110606e71f405e5bbcd8b8686afd2efb6a11edafe1bf766d68469186ee1fa4dfc40aa47343947c42decf6878318be64ec6be5c17ac24d984c38b76382977496253c8237e47af8207db8367c7782aa387124977f8d882460e7da90270e6086f4c164f0d0595a5ca5756c7a97516c0264637df9071cefde96199e6abab89c724447e8ce264dfef493d2b66163f0d74ca09222975653589f5ae7a288696246b77c7491a881e065716a198f39d3184c43f742a18cae788db6ba2c5dcb74e5642e48c305c6a94f683c368a17e1a07c6f57ae277d5b54c66a6b82cac9b9a76c8022885f40d0decd98df0ed6560214674e43da01c99d71cba51a3f20fd981b79a41fd5bbe065fc1b95d6da6b23083a235de04959993d6351e2dc9f7ad9170c323caf409b92ec896567ba8f912702739f221633be14962fc1657663aa6702482bc8c7571a2f528026e6e784ceb3db2dad1ab805476af58d3599355b13964cd5923cfca67b8313b6bb6553943ae7aef31ecf42420eefb8934742529f9947200959f4bd8cec66fc558e910a1c40b80afa20cc9bc22b9c82adbecfcc4b26bcb38c98cf47ad2794a9b82d837d27409023db1b43b040b8dbbbddf2a68b7ec197a7cad0ecb50e9a89723d33ba6a2e50f35fa90cf6bb57954e40d77c9b3589631f60287ead07c93998ed54c7a6a6550f198b5d84fe38af0eb2edf3b33487490670d2935bf7c7a58f02368bab8e3cd6fd4c873f481046835c973efb8c863a1e8fa52fdfa072728a0772154d41ddda209ae5331513a67d4b51e61ae100ac38d77e8a50c9ea050993e9635c0a329c998d91a1addc952224c6ef0a2cd2ad8b07201d34a06455bc9338f7094660d4d2b2bd44c711f3befd4170fc3d13bb6e43d70ac08dbc72df1a1026c0a9b70ed3f310c3ee540d06bf27dc451b3950fbb101cbef8a7cf8422e9e44a9cc15632323bf2fe3cee74750fc110b439033d708294a343852c19af32b14aa6c443310bfefbc1f11b4d12bc314ba2c0cb8dc3cf36b3d649e503d8ecf3f90faa68,
    secA WS2 0x323f25aba4a7a871a2cfefe675a5a45dc9f31317d9e989a986d27dc8311c048ab106f8783f59f47553da87bbab8d3691cfdf5fa0985447161a818a98dc084849a87b54a52f57134641bd367c7314d27a30cd9994c74d47a8cfafca1ce3e0ab4514d5b95b982292d059299a3eba659b4e8bdfa09899c1aa5527ff31af7b7ddb66eb476cf3875884de03f5d12404c52e1815cfeafa1ca296bad2567d83eb44fc2d7e92657f796da86bc3772c29ad64e6f652cce1edc2dfcc4db3a4309193495805fa4a1bf0df2c62285b076a353768fbc738a433e82c574d314d31dc553c75dd756e09035ee3dbb14f4e1340d85f08e0bc469d6f9e33b9da60fbe1d7015c9f8b86952cce19bee9c5061fd3af9b5009fcbab5fada5a0ed061b38172336d6159007c31ef2f617b63b715cf8aeb5d3ba6c9a83f21ff760aa35c98c51f544439c08ad68577e6dea181a41d5ca45428955c772dace9d3b245049b2b65944bba665f65eb36d386013d1e29e2d25a4e107c4d2abfaca6449152be48b46c58910c54716d0ec4ea9a393c47ffba0fc3e43ee8fa36334639365a4a4a23a7bede531219bc993ab42fac5ded2ab8579e6a64dda2db77ef0486f8d79ef0c49c3cb6c566ef39a362d259ff04e1e20d8391da9e8ff06457cb9bc9b7a24cd885bba02c4d39e3245f7d1e8192b37b9ef1807538a0094c822c2f26728697781ed89d4d31c116a2915000d17fc786ca569d401dec8c31b97492744062697a522d04f17714cb104385f18bc39604643829ac16bbfd3633d0bb22930568ed55754aafaeaef52b91d3f20675b9851eeb1d77139f0282af2160d258216ce4b90bbddcb7f38a5ee48e2cee984ca735f01287392b108a234fdcfd7196ff9f03918746239387e1a5afd000de891b71823d5e620ac64af17ad5641a184a7d965d5dfeb298d9c846cbdc58d5120efba4e4ba46e82b4322bba7a9fa335919c4492f2837c83841e1f438722e86730769f430527fdf132dc2977cdbb76aa6a930e52f4e6b0f4099bb226c5ae1aaf685dd9aed2376d848a08642ea8b26cae4dca4782363e1f722c98aa47782a9b57a59d675943dd51f4f783dd609bd920f354e2270f8e199506519769a8ee4e1b83b0f7238f3da0f1bd88b69b1ca2a0d0c58887af4c9a909f875f3af54d4c459a27d78a38f48ef9d7254a44cf4a795ce6bb48f89735132396e70b6689af2f4328aeba0643ccbc7328c25c366b2265]),
  ([(-756835937500, 0), (244140625000, 0)], [secB WS0 0xcc6c6fd5f4937df62290f8102990643021629c915af9986894ddb45058e49ec1073cea28104e9a596c177164674c9a98d6cba960eaa19b5514f5a4f8eac29aecc1fb0939947d84a06cbc664044ce8ab9cb673d2bb6b3da86218fb9e17410ef0148776658c7d505071c93ec39acc6773cd42ec913cc0c33ac9370bfc7e6d8eaacb37a1c7457be6fa09f712ae9e809fbe4ac254f10f441f3e88f85d414e7d87369684553513a0d7846fa967f2f2d7906ad8225b2e8138d2c9e826e707a60a1afac3dd88c50f941a0e0d0544ae59aa689a275a3ed394af25258a2101de620840a3a6000b4a7f7c5f9ca71c315c98ccf37ecf8069d6736b26bb78c0b7dfee31a1b2849648198fb7bfc22f4b4b6c0fe1ce0322443891d2c13ebd9bbe92484c7329c4cc10244f811f259e5677467e69aa119064b9e41c33cd31f4cc356039f310e2b4b5416e54f3bc12ebb255db2be1df308cb9a1,
    secB WS1 0xc99c371454283a34ed0891a3db90250c2a7059a8207b95496273f25558c068ef0abf71a988f3eca049079713626517bbd0761bc69dc2a20cc4c9fb1764e899185aa1eb172c35088d8e1b1134aa60aba81b06684ca66e4bc697a79c450b5c97f4ea495eba61fdb16b6979d01b81168ae7c569cb74db6c4403bda67decbb16c1,
    secB WS2 0x1155a740ae4ae0267ae41c7fb2f69e40d7d0164de14d82b867d4459c9efd2e827d6d064bb4a50c7eef1785078429ce88f6386b54a2ebaf3910800]),
  ([(1086425781250, 0), (-244140625000, 0)], [secB WS0 0x1c333286f098876a63d036ea62567a3923b1146b4ec309fc2a47b0fb62dc39e4b07e9cd5080cbf310d50b1a471c1958b898d505e8431577d005717657757318268fdbf281d3cd79e78b49a9a16444a2530402544f5602e20974a69943a268d2a615b48c63295f24235c15ad60937639ddaddde8eebee061640eca2f5ede0a1de4494c31887627115906916799535088d07bd93c4f782ba2f90b8fb7c8764960d39ea58a01ba3469ec6406e3e4cc6a061ca82792ad4bae1058d1c549c9447e8af05ae01,
    secB WS1 0xf1fd7f8193308228a0a9c8ea70f4ac895129d0abbaa4bb21aae555f322d7d1e2f73b6af491d3231445185929b0c623a49362276cc61e6c028391c63836c7ec7e1003e1a42b92ac44112618d477f6ffc2eb5c82375a5cce29feb909be8276cf50b7568b34b6921aac34a20fa2a51a1ac2,
    secB WS2 0xe150bd1230a8feef051cf42784710ec88400])],
  tgW [(-15541935395081681759342256193536, 0), (666372080170586504910235238400, 0), (203474831199176560415342592000, 0), (-13258220408688612097392640000, 0), (10088279549198257356800000000, 0), (-1068457506905429481881600000, 0)] [(-54388853801536683245568000000, 0), (-78160283970239106908160000000, 0), (15656820399548871475200000000, 0)]
    [(-242121513832610493628416000000, 0), (49283771738992442081280000000, 0), (-6868721266679454105600000000, 0)] 527765581332480000000000000 (-33776997205278720000000000000000)⟩
def W3 : Cert := ⟨WT, WC, [([(244140625000, 0)], [secA WS0 0x543bc98a429802704bf12d44e6675e10f1e32eccfcfae452a8968f6b233a1c3b18b59137e1a75fcaa1737d446183d91e63ef788c39ca7df12141a7da1a9c14becdb1a4294ccf2dd9d3a1faa0437d850421c4ce5af05a4637834e58654a0077b5153ea9de782820cd124cfc15c1860e639f992a14fa35a1982805f42045609731572b190ad36fabc38326153d1a4b4239aeebb7c3a12adce5c250e34d560d7fdadf97ed240a93d2184a2d5d077405d2cfad56cf9ee8661ddd2239d101670e9c7828b53deb0e61ac9bf1d82404f09b3da3af486380f34aa0445eed4ba26c5118a689845a55625b0e449b1f795457c5ef07006cb2d120895b845ef5d974906850b89415cc2817e654912d91e6d97dc2640b0dc26d28def316dccb3dee8b1725989b34cb91cee7073867a98ee50a313190e05cfe4cf5a484bca66f12dc169086f55b8277b978985d6f9ee9acac63744197b3036afd41eaa483433562bfba2b03952eb1e220f37ee1b3354de12bb554eebbd0b56ef9fe8831dd7593629f24b68f76d04aa485a55f063cfa6ad3d108479ab4e9c3dc6e04386e1af61948bc84b1eedd5e0635ed523dc567ef28a2718d7bb2ee90dbdaa3ea8e4baa6b4656f9495d5aeacef42e8b1a13e30f374ed8e8209448ed7180fba0ee8b01b29f5fa2997d2c4deb4e3c66d8c465569ac624e04de50945a0307c1dbb70b78d5471777e5fb5c7a827ea3cabdd85820d5fcad0e0a2c10d8b4ec71fa43189f9692e63058881de15c9616b5cce82561f93f9e6a1d1622e60347df5eb010ddc365465cd634c21100bc6095c19ce58756da5d2422e51b5da40a7a11271c88aa20ac7b827840061ea4584acf6cefd50be1c835e8f175308555a4499c8ba8c9b6894c64497f40ecb6ffc0915af687da95bdc0f5de043f0d3f289ea4658b21fa878a5aa5fdf34225aaa776faf4386eec5ade46c4f9b7d2c36decb1a255f4509d67274854416e12930f6ff4001e9ab5969352a2174d419323e73054d940d29ce805a5b9d9c0babbb951b33c3caabc701385447c385404683f3b26c08407b0f789ccb3250113f6f7b602ea4f370eb224bbb5aab8af1d558537086d42e4ace2f632e91f6d0d47f9e13377bac93759d7e26577aaaad082fd7c0d71c32e1ddaa584483af92997b7142c4db77ef47367c80231cb1f5460b48c046af5e3afbb75850ddddb47bf36c1d30b780ddde591c50969d36dca41035f5ac510b307e4cb20cd48377362c4e9b335964c37de24cb2de85eff7615ea693ea28c9c221ce7d91d20a2de0d07d89d8aa8cde9186bdb648005cb15d81d319bf20e92325d7d64956ffbdfdd1440eebef3acaeabbd0898e505f3b530fc9336c4ab5fa6db239851c198f390e14764ba146ae0d6b4413df84efa534bd1650f0f4a0c1ecc09c9fd1fba85ec91335ccec1b26e301888950fdc25cb8d4d4075f18b64758d39fa99a192a1f24ee0330f4db23afd2f162c6158d51e3aba47658966d281b8a3a3b359af55f0245a8ddba83ce58fb05e5733f3eae101a0d4ce03dd2f43c71618578b6bad433f3c43f06b97f15d0a769061ea2a39712c18f3750409bf590059e86eeb689e44485fb54801e8c54c690e5927debb8b2b158a38ad78d6aeb3f301d6e2bcdc8ac99425d1b930f7e3db7b9bcbf62a3f81949249dbd87535ccb9c30c9e45b8ab9afd22cee0c0396ebc05c3b05bed90462386204328bc53121792904301e603363769d24c7d418d887361a0599f90282da95e517e80e8b7c5ac784ed1167f72e453ac94d7008244811e6f57103a515d983fe7e6e1eb76320b5706f4345eaafb7a3a78cb6b96b67876980f603d292c1361254a05d198e545c8915be7f53192e295549937d27b918ff13d9e0b081eb47c759343cf5f5d8ca9c68ea14f6dae7a107f1b4c2c05f5ea05f8bd50e1a2e23a09972ad5094a03a3027ddfcbef781b150752b22ddef44b9d65e7224b4aaa6d197672cad31d54847504c8cfc16f2791544ede6f922181138933d18282faddec6f787d0de8b016f23d5c4e67da451461b418a51548ecc78e61e8e61e5d46bdae71a7f0a68e201ff68aeb6cf4017597d9616610e97f69d7c263c6bff59789ca76618f34eda48d107493c27f26de3dd27b0f3419b9f64f3240164b8598f59bcd2504908c3ab57b55edd3a1f629fb1a9a5147665167e0f1181ba28b07f8972232415cc8d6fb7cbac9905388c6a558a4b1422e8617347182331b380356eb857a7cea1989bf3d31a3c7ce87897406c7f866c5ae68ed4fb880fcab8264d0d77b8cc587d1e577d86d0fa47cc3f8c811c26838bf37eabbfe4daa2899068db973d6589911a797898c04da63005dacf82ffe0a3262bec35709511803626f2b27f783eb50d3b208093a586889512c2e9ab5620dee80a6eece121f0f413037cdc50429df2ccc17a584bdd18725ded63d88480574e3e961b05373af74e3b85b75cb3ad53bd9b1ae8e341fe868e2a835a85ecfbbbdea9c4156bea0916c5b81e07c5c62a6afe6313d50d57cc9aca4e3ecb1c6dd0558f599220d9a069b4b29d65b6e23dc3a7d1232cedb99ceaed1bea5fce11eb8d64d29a8e0b533cecffc3c165b553e0a14d8e28857e95e36cfa45e267a773ccfdd7745963624c69a873f629d1ccef82733989967b51810171098922835585e88ef85f2186d26cc88fd977dc7b6c83ef7e7d7a03812a6ad776ba86279cc07ee29aaa9f5888a5b0c18a108ce0753c343952cf713d531fb17983e10b39517b20f319f4d3861752b034dc33b54f60e71b06286c77284d10f9220c445981710cde076c6d184db2b869d851b585cd16fa4424556815f4f2a91dbd2405eea626884be0b8a596ee0c00f5747acd17df212d331fc7bc4df242524dcb403f8af189a5c522b3a3ddb25683fa694944123423183073bf2124aa8ef47eb8ae70bcea86e011e786aa6f1dc0286bb6caf79342e76a0ee89d3bbbab2d0061a1ebb820f553a47ee9693cb680d8bda199430d493bc7379ff2e0c408ccdffc48386307406e5b365ebb9dd084327eb70fd4365b40cd69157b4bb667eca87706fd32a6b985107f00c3f7857d06400f87b24365e0134a04ff3a391d5abf2651334232628d1af7a3311d22bb4c8b0a4d414a04810702153e98b61ccdf5685facaace680a75f0fc3947d67dec76970477f6c8d4ece4942d0be2694db6a30972263c2111d81087a959b312d9ae7bebed70bcba029824390c560ee52ef78eec803776c6cc5d5cbbc75392991e123d8265892dfb13883b896ab9f1c7e48ab4091f33d2dd7238dd92823635285868054308a80b44c9bb12e4b18c91b6ebaca14b0007e0ac0769eca98a185ba7d098a2d95a0adc79648200cabd47abc6544bb6e36d4a1f51a251c48377b0e1b66dcf6494c0fcf3f41283ff7442ff0a210098ef5cbea955ca4ca110b58698b0edb4638bcf99ca05541f930eb34037ac91f89c0576e74ee7daac36767b54f249e8b347a8091019218abe2280eb199a21ecb358d450f32dd5499a8bbe46d24c6be06,
    secA WS1 0xa414be8f3fe7564132906a7abe07773b58bbc2a9bf4f8f431c1d7f6dd64332735d14d3cb8338c390a7853f2b277132231f3b4411cbc78fa4e00d1dbd61611246baa66716a148ba343135f948d7279f508dd925dfd585f3d9c66245268d8614e33fbfc846a74ed08fcf874bb916de8eb8313071f7e10c98b9bb9826cc525ed2f3451d41a9a65f16d2d9da3ae53f6c638f0c83a59d7816c338842e0d96aecd6dc91944c23f51dbb8e4681ef9a3c054c4456483fed7cce383199819db68114bfb07170d31b3b6b2c291dd347f27220ad889242faa4b065a392b3e80b6f7b81ac12e62b17b1bcb396d8eeda524a5eafd07036ef51d269d15e19c299d4a7a2f5be7b1ab044ee0944584439036decd1fd6af6f4dde5b77cfdd603ce1948b2031535cd976a564ad1980837a9d32fb07f540be37efe49310811ed9b956ce3cb9cbc9d07b089440a733a737da77f81c2df9e1bb8fbe3d02f791eb037ec7e638380e3f7747772ba0ac05a8ce2e1ed90ed6a2b954382e1db259a006a90d7f9146a746339e076264f0450008f277871dc5a14f6425a82b3cce353da97a53406f61bc6f17d52060d976482027df6296effde1d71da4e41949dda1b521284a46c961d6986c18c96e6431599393e760feddf8dd34fdf4d64daeb1eedbad49b672cda9f373059724c5637576f6c68d5f9740e7e7cf65b970dbef19479f4c6099b6e2135d68d0056de5779f8114cca2ebb6f565bed8aaf4e696f2cb5e4df75d058bf597607c6cb04e073ffcf682142d6eadb49328a9ea1c923a138939f56a85fcd3aeff1406ed11a03e925aa611c88f79cd9901ea57e5d3283849a147bc7954ee676a9111c8b8a2c7d91c53b4dea2ec6fc14a4b1992caeea7ba1a6566d29c859e35024e410fa21cc4f427f7477d9a5c2ffd5a903bfbd9c6e352cbae469222b25bac4fbac7310aa2b2990f02ae27760ede1121c85e78daa8022f789faf56465052985c81ce41e1c7c3d60e279f8d9fd1dc0f03a0c6657075dbcf3f44fecdb7641a47d2c43680455b9555c0e8aed088b788f28b3159e756c218d5c1db2c84eb4470ad4f1f032ba81d4181adf6477223c5e42b045928b5695a8fc1872480a7e74c2937c145d6ae8d7688d7a700de88235de9b275bd3bfa42c0df6da06708eb1b11920189b952acd864503bb813eccc91462618b682b57f97b7f80ed1fd8c9c1fa64af155a26de4899ae94a694783280320d673632304f813f27d1e48c7e1cb216fa070d8895c1e82cd004707b97331ce34575094f2846e2ce6929e36b3ab539e0e0575b3df85d3f1ec24e0e1f16eee09622d20470dfa4cacc71f01047deffff7a2ecb78a0bc99858ea27de2e09472251994e695198e152ed16422c36a2e8fb9e574b884116f466386f4c9bf3d0a59a5dbfdfdfeb618c0197da3c8c66232898236dc8c1afa199e504716dac537f3a524e0f837ca4fd9da31c13a6e40fb69e3abdf281ad1531edebef78b62f8f609c41b481f6f0b60f13cab7def0a11ce0bffb65af17a1804c09b8136dd7a617d024ce08f8bf64fd3be5b2c0bc8313f4061080c3ef13ac299006b48b0319f64f343df112b4d0d1bb3e6ee8a454efcf3d54f839cb10bfc8b2deac7e6f8db85557fba51386fad36c40987283b96d32165d1ae318cb245fbe9c50ef2603bee81196fd59d774a641c4b0d5465a4b16c17ce824c0a496bfc593770106c0af293920bf0d4bee90502ff7c0734516d4170ba6f6d401a18bae356b98d46768b8b3330a753ef77633c474c0c13bf478db7b4e5d9d3e0fce9417e254b28c74eb0ab2cbd161ae38075983f850368fe48e69cd62d07830a70fd20fc2909f8fe0efea2fecaf762f05511bf0bf6f3df0afcefbcf416f925016d61c4ae936dea8ed1af64df73288c8dcb1726c9d14d52dd9823397c3b08b2630c9dc62245b6e46a0e591639702aeb4a9d8487418a049a243de1f47349f1acd1d9c961191f0af96529fcb969d23d14e637071510bd9f4ada05d12a021b021c67724026fb065e6aeabdea6b3231d54cea7566bccf435791ee0652d362e4e28425853bc534e7cf5ff15b8abb0b3180f896ede4f799a5c52a8f19813675c6e220110ac2f1981df6431bcffe2cb83d16eaecc95a78bfa043cd618c426965b8e53996de6c739c092be233dfa69d4e19da12e3e1eb5e42e1a92a0e97a0089bcc76a8cbafd1fb7230ba66501d2c67d3f15fcfc35cb5d01cc4e01506dc6bfab7b0647bfc6adcff0b7c7ee0cdca0381cd81c82ee5dc990d8d4668086d2be46696cd8c8436eed8bedf436781cabe226fd2f31f49d8ed6a3b6153adecb1910bd81a85716f3d9026cc7dff0ec015c81db8d7512567257ce9da0b41a6c332e6d512d549d79990cedc4c5d21018f1bfba81082a2cc7075e831ebe0f5b46942b30e5cf721f04ea1aefa7da7d4577811db50701efd7f5e0b49998257f4097b0e14162684b4e3f283f57660d76f0ef56ed87330ec9a6226ab60033a072b8a473297fcfcf722c7aa423283d6abaddb8fec60ec350f6ad13a72c642d06a1560ef6239967588cf1822bcae953aac9e7f0734ddf6d53f3f70e24b636c42f71d5a3e59fd0ec9f3273b3eae9e5a783952280a5a250cf9053bd5ac52f0fb56287c3a24238406bffedcf3e593834195aeb3c50d30b7ffd2fc59b14cd5634593e79466c28eb4330f4f4fb5ba6243969c5d4734b35a5a3d8a3f798e8bc3ffb3b79ad3ecb0395cc25f961cfed2bcafc0507ee6c594c1bd48f476b8d3f06dc723cef9054eaf221446b610fd08ec533891dae18cbb05ae80fccee19f30430ded195009cf456d38efad9bb68c9b3dc54f9a86d4ce8fef09a5385237c14d48d3cab50f7a17dea0fec3e62ebb823fe990554fd5ecf16cbfaafcb891e4eed9fe9759bc6a9b5a1bf8a3b78ccb674fc4783980bbc53436714e3f4b4f072361f6b3f748517b65478fdcb9ede1a0a2c43c6528947f2f41aea3f6492fbbadadb11384a40f637508a83b417def907175445f2564daa7e7c28211eb4e80dbe11ccefe67eebb7205affe83acd3dcdf90c6ce7976b2628b7ebd268b1ba029a7960fe00961a375cdf97f351eb1f08222aaafa41f328e24cb2b93df991224b11320eb751577d879ddb2f0ea164e96df44604df3466c9aebdc5dffbd68608f4d0defd71fe48f3c1d749cbfa18ce9e20dde20e0d92a6dcdbfcd1eb1bcea0cf24f9dca8b6b1ed8693837c43dd6042c5b7e540461c6f357ffc15dfa103f96b40a4ef515683c3bed8d31bf841baaddb4fbf8dcbfff02f07d66e3901e0717c849d5a1b37dd43a64b6c4f7c4bf2e0e90257ab3b81deae8d83a4735d850867e43ff5dd30d681d417debef4a91a336b0a108678241e57cccd6359c426c48d9b7311409e98738b14d48158da543329dcb1ee0ec6a370545ec68e42d3cb1f231c5eceb1aaf57f4238221934bb63b686846a968eb7954566c20783d527589bdeeca524e95598ffd3ddc05200f1e3fbbb92ff0bfea31516839d379aaeebc9c42f14cf47d39d7d3a313e207aa9328e8721ba3beed714aebd5d1ebe5d70db69f98dc8d43ff44e0297f187c3f896ae9307ff850ba9f9d297eb842c7474e56420e0b8e3ddf0a76b4c6b6213d43321af119f6700664c973f95d338ae12d9fb43e8e7975e6e2b547ef2edf249f1a3b81f01c1b992d10de6e5efbd2e274967cfe6a47c017df1ba1342f22743475e1c839a3df727792c3a6772dd684628a45be89cf86f5611747ad5ca50cfb8befe9fabea5bf2fe9c79a5d1cfbae7c4fda2a4689190da3c2e48f0f13d02e8d2902b5b8d102602a9eb54efe299335056a394ae88ad3320c7fd71cf3b6c45e2b4c9c05a57bb6142a6cc96b8616e80d1e0cd9336ed697a51bef753e6355940f7ba1e2ba4426349195ae6b006d3ba85759b5f965552c73133c177999592455eb853bd126eae88439dce85853d82f879be95f128960535541dc04c66ac66a75d2b1be96d60a17e74ac79b5924559483f6c3fc2669b20f13440c0ea131c702521851ebf1158ec3e02c8b5ea1513055131e0800a272f729f5c0f2c9235fcf7d18bc9212069f40c195341df8bcb9833331c62b79c7083d75694e3d48cabf484bed2cf227384959e58f47afd0a17992b4eebbcaecb4b20becd8c5e7cbe54033d1cbb2f9d0eac4ea6c43b9f39722aab56c80e84a2f43c6ee386fe5731bb98ecbcb043fa68b611b926eb6e2be379472aa8,
    secA WS2 0x8e33a5503e26a5be7eb8a58d34a111614a90a7b0b295a19e57aab13f5ac96ab5192a926542c765fc983d118db664b55ac81f6c37f354d46c848acfc1949b102648af2569633c4769bacc39b0e222d1bfb490c0e1edb77c69b943e9c1eced2dd392c2f36a43fb2702fe22e03d603bba10b28040118fc7745e0e563ab9ecf4796132971dccaf5da6313b8e8c099872ecf04de241f0902dc4c7b98c7eabf1b23e0b16f3fcc32ca24d375141cb72b9bc9433901a21b05b05ce376f6d85808a4c4063c7ad436ac200a468593a93f889f7705f2db7964e56e2fb53cbfb648c8301f3a635872e5957db7db35d20e182b473de8728f447c5148a82dd876843b61bb7a8eb870c261c81975ec85fe81080035b48122060902698890eb6429dc0099827d6e58cfe53190fade9994a4f28e9c4d97d23ebfd43cd60e0e219dea865cddef5ede885f19b15d2a8b2046239e7979204da87df9aeea0d93329ade5d5bb3fc60891c762572ae83358dfcfc9f672a31886acdec46493394cfda91491dbbdc5bac7e06b2ee999aff8a1c2908660adec56718b6df32894a5714fef3ff5b0c2283574da39bd09cb1e94b6e3beb9086093de8c4f7cd46bc582d0d176927b919459805c67a2d829a17f6d9bb226915c6d55cb350f20810a2ef51a96a6f8f4d20c14ea1c0eb0b4e9d4b939f64b8811a73d177a1901d655acc88a9ad06d91ee676d38f08fc11497611f3228727c27b4e888716ea4e85b942665f1b4372357d06dfa6ce9a0410f508639c819bae66c5ba83b49bf9891f0bf19b772cbc435a41796820ba27afb1e0da6c72829e14f91b6612e6944262db1ccabe7cfda1c6ae4095d5e8e79a599e691a37a8646c6e211a5454dc8f221eaea974e526c5b28a69f6e92336c0c8f4604589d93369592ce8ce77da38fd2a3e869f72e2a7acd682890b385e4435677846c61d1ab875cabc515db60d60209b16acc318502651f7363971c97bb485558d12278819ddf57a0236184f1c9b6da266a815157c7b92158819e467a31d7f79719c2b7d7690d7927677745faa530d090e9ce50b1c93b79c1ef63450b752cc663854baf6c3eeee19e609ab231d6e6514a55f9a47636e21e21d1ecee387d97675860a914be814fafcc8bdbffcb791afab3bd7a161fececab9526491582e8e7ce6018c7a244efb3f339d755482322387f4c50163cd228c1fbafb3b6b9dc90906c1b9e5dc95cde0d7d34a25b74fad6909120656f53b9e185e0276e4a9d0b256cb072193986c30c08eca15cc857e2ffd7e513e3e203861134e9bfe72748f075f0d01497b6790cca7bee20b63048f2ad806d4f5b357a64049ae43e36f79d6dbf1012e8f7ad5fc19ed7ce6b5e3f54d0da1b7aa5215729c10d23cf52e71d7d0de58299aec7999f579f984d3b6dd6bc58d65722a3]),
  ([(-1049804687500, 0), (244140625000, 0)], [secB WS0 0x961e832b832df9259b663d62fba107025bd540d8f72e7363dfa65f92becd616a25c841872e8b0404f04c38f66a9b023d33c1414fb6b8d72b04fe4cd49f002e6b0c97149728553a4d18bfbcb9f10373883d2cacd9096cab3dcd0d9681b5b9037d31775b2151e7e2f613dc37dedff5b018d29e1eccbdbbdcf26963b8f86b7d80e2a4eaf722d9943ea6ad39ff460fd09ce1d7af32e756b3e835b7a605bfe15e7b9a294f673ee121c5d9593f5943aea152977e2cc75ea993fa2131cf1df2b892c8b64b205a3bbda116ada7631bc4860b19f52bff14df8fb343fb0e09dd3339a8947cba3b2432757a64b3badba4f7c3bb0a16523a414040f11b2304451351a23e9b31a4258b46c00d2254a9f206c1fd10f4b3f05e6b93345cf1063e1e2915c3a2441dc53ce3e5543499012ba7c8b91f0017a8774376497467566ba680ff943f35fb2b1959b6cb5db33359609c090cd086af8e821,
    secB WS1 0x7bab529c8b85a096446798a291f286b64fd0c0c4e01f9dde96932d616cce57cf9c36502aea3e53ddd5d17eed2bb9629f8148597e9614e77c28056f889472ed9a344a5b98364eb39434e7584ea70e166ee5f3532e245570aab76e18086b7f9d31b35cb673efaa01656aeabd5472f1c316edde5d1dbde521da3ae5a65aa0843bd8e5f12ff2499166c65941336097de22e14a14c7e6f189701,
    secB WS2 0x8c70b6036d46b5339740f1f8beb6229e30c246af382ad60c46bb31ddde93505a2b23b88c42352a4c094c033bb1040ad8193a5a61ec1]),
  ([(1171875000000, 0), (-244140625000, 0)], [secB WS0 0x1094a91b2e02000017adc386c0778272584a16fd2487ecae1353f48fcb9c9935fc00b75dc2dfdc670f425d39c070dc332629ae94b81b7ee8217777285bf77a6075b75e57fd82c7ce7cf7b56ecc77649525b396b21f210e09a122916599741a6a389eb648a14c2906b1782be72419282f3bf3be0528fd6f7eef3fe22053cf57c8c6346d0238a71908860d415ce0cf72c5194afc1d2cfa4cd6c1929d46230692344ab7cd1b06d32248ca13a546431b18fe273221,
    secB WS1 0x98ea9987f63024f8b59ab2c8d6221695954a7c94df91719e9a785f4696556078c4180fa879ca93e1680574c4ac15846a8a760a56c803b3031d5df09b6ba49b632e825040d6e521daac0044a76de256b5d14face4a917b904c274c27ceb2b7a653d238dc45d066621fe27c0612e3b11a433b3689f01,
    secB WS2 0x1b591634fd4f1a4d4319159d5db29516d05b22114d84b07cc90400])],
  tgW [(-2448985718963765648550206950604800, 0), (2397149971251940393550628467507200, 0), (-1033497734393427272168464449536000, 0), (225316973296521745053652090880000, 0), (-24409786014526089149703782400000, 0), (1055791479730621269409792000000, 0)] [(-2376888185048189745758208000000, 0), (-581879843663045858426880000000, 0), (176472650678587411660800000000, 0)]
    [(-3510512852871064156372992000000, 0), (639918182420932177428480000000, 0), (-94989022620573027532800000000, 0)] 8444249301319680000000000000 (-540431955284459520000000000000000)⟩
end

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
/-- the kernel checks of the three certificates, one after another -/
theorem Wok : (W1.chk1 = true ∧ W1.chkT = true ∧ W1.chk2 1570311800188679498925824582742546841600 = true) ∧
    (W2.chk1 = true ∧ W2.chkT = true ∧ W2.chk2 24880101838005856344148956601219687645184 = true) ∧
    (W3.chk1 = true ∧ W3.chkT = true ∧ W3.chk2 154183172063233663994069093484466903449600 = true) :=
  ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel⟩, ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩, ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩

end IcoSOS

namespace LowB.Win
open IcoSOS
theorem holds1 : LowB.win1.Holds :=
  win_of_cert Cert.sound _ W1 70368744177664000000000000000 _ _ _ _ _ _ Wok.1.1 Wok.1.2.1 Wok.1.2.2 rfl
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (parts_nonneg (by decide +kernel))
    (fun M => by simp only [LowB.win1, evP, pev_cons, pev_nil, toR_apply, IcoSOS.cz]; push_cast; ring)
    (fun M => by simp only [LowB.win1, evP, pev_cons, pev_nil, toR_apply, IcoSOS.cz]; push_cast; ring)
    (fun M => by simp only [LowB.win1, evP, pev_cons, pev_nil, toR_apply, IcoSOS.cz]; push_cast; ring)
theorem holds2 : LowB.win2.Holds :=
  win_of_cert Cert.sound _ W2 1125899906842624000000000000000 _ _ _ _ _ _ Wok.2.1.1 Wok.2.1.2.1 Wok.2.1.2.2 rfl
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (parts_nonneg (by decide +kernel))
    (fun M => by simp only [LowB.win2, evP, pev_cons, pev_nil, toR_apply, IcoSOS.cz]; push_cast; ring)
    (fun M => by simp only [LowB.win2, evP, pev_cons, pev_nil, toR_apply, IcoSOS.cz]; push_cast; ring)
    (fun M => by simp only [LowB.win2, evP, pev_cons, pev_nil, toR_apply, IcoSOS.cz]; push_cast; ring)
theorem holds3 : LowB.win3.Holds :=
  win_of_cert Cert.sound _ W3 18014398509481984000000000000000 _ _ _ _ _ _ Wok.2.2.1 Wok.2.2.2.1 Wok.2.2.2.2 rfl
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (parts_nonneg (by decide +kernel))
    (fun M => by simp only [LowB.win3, evP, pev_cons, pev_nil, toR_apply, IcoSOS.cz]; push_cast; ring)
    (fun M => by simp only [LowB.win3, evP, pev_cons, pev_nil, toR_apply, IcoSOS.cz]; push_cast; ring)
    (fun M => by simp only [LowB.win3, evP, pev_cons, pev_nil, toR_apply, IcoSOS.cz]; push_cast; ring)
end LowB.Win

/-!
Part LOC: from the three window inequalities to the localisation of `G = X X^T` (field cells) and to HIGH.

All tests are exact computations with integer polynomials: lists of coefficients (constant term first) in `T = 4 t`, and lists of such lists for
polynomials in `x` and `T`, where `x = 10^4 M - C(T)`. Bounds on intervals come from one Horner scheme for centre and radius (`iv`), regions are cut by bisection (`bis`).
-/

namespace LowB.Loc
open OMA.S_heisenberg_icosahedron_single_metamagnetic_transition
noncomputable section

/-! ### Polynomials: computation (written with recursors for the kernel) and values -/

section
variable {α : Type}
/-- sum of two lists of coefficients -/
def gad (f : α → α → α) (p : List α) : List α → List α :=
  List.rec (motive := fun _ => List α → List α) (fun q => q)
    (fun a p ih q => List.rec (motive := fun _ => List α) (a :: p) (fun b q _ => f a b :: ih q) q) p
/-- multiplication by the variable -/
def sft (z : α) (p : List α) : List α := List.rec (motive := fun _ => List α) [] (fun a p _ => z :: a :: p) p
/-- product -/
def gmu (f m : α → α → α) (z : α) (p q : List α) : List α :=
  List.rec (motive := fun _ => List α) [] (fun a _ ih => gad f (q.map (m a)) (sft z ih)) p
/-- value -/
def gev (e : α → ℝ) (x : ℝ) (p : List α) : ℝ := List.rec (motive := fun _ => ℝ) 0 (fun a _ ih => e a + x * ih) p
/-- centre and radius of the values on `|x - u| ≤ v`, if the coefficient `a` has centre `(f a).1` and radius `(f a).2` -/
def iv (u : ℤ) (v : ℕ) (f : α → ℤ × ℕ) (p : List α) : ℤ × ℕ :=
  List.rec (motive := fun _ => ℤ × ℕ) (0, 0)
    (fun a _ ih => ((f a).1 + u * ih.1, (f a).2 + u.natAbs * ih.2 + v * (ih.1.natAbs + ih.2))) p

theorem gev_ad {f : α → α → α} {e : α → ℝ} (h : ∀ a b, e (f a b) = e a + e b) (x : ℝ) :
    ∀ p q, gev e x (gad f p q) = gev e x p + gev e x q
  | [], _ => (zero_add _).symm
  | _ :: _, [] => (add_zero _).symm
  | a :: p, b :: q => by
    change e (f a b) + x * gev e x (gad f p q) = e a + x * gev e x p + (e b + x * gev e x q)
    rw [h, gev_ad h x p q]
    ring

theorem gev_mu {f m : α → α → α} {z : α} {e : α → ℝ} (h : ∀ a b, e (f a b) = e a + e b)
    (hm : ∀ a b, e (m a b) = e a * e b) (hz : e z = 0) (x : ℝ) :
    ∀ p q, gev e x (gmu f m z p q) = gev e x p * gev e x q
  | [], _ => (zero_mul _).symm
  | a :: p, q => by
    have h1 : ∀ q : List α, gev e x (q.map (m a)) = e a * gev e x q := by
      intro q
      induction q with
      | nil => exact (mul_zero _).symm
      | cons b q ih =>
        change e (m a b) + x * gev e x (q.map (m a)) = e a * (e b + x * gev e x q)
        rw [hm, ih]
        ring
    have h2 : ∀ r : List α, gev e x (sft z r) = x * gev e x r := by
      rintro (_ | ⟨b, r⟩)
      · exact (mul_zero _).symm
      · change e z + x * (e b + x * gev e x r) = _
        rw [hz, zero_add]
        rfl
    change gev e x (gad f (q.map (m a)) (sft z (gmu f m z p q))) = (e a + x * gev e x p) * gev e x q
    rw [gev_ad h, h1, h2, gev_mu h hm hz x p q]
    ring

theorem iv_sound {e : α → ℝ} {f : α → ℤ × ℕ} (hf : ∀ a, |e a - (f a).1| ≤ (f a).2) {u : ℤ} {v : ℕ} {x : ℝ}
    (hx : |x - u| ≤ v) : ∀ p : List α, |gev e x p - (iv u v f p).1| ≤ (iv u v f p).2
  | [] => by simp [gev, iv]
  | a :: p => by
    have h1 := hf a
    have h2 := iv_sound hf hx p
    change |e a + x * gev e x p - (((f a).1 + u * (iv u v f p).1 : ℤ) : ℝ)| ≤
      (((f a).2 + u.natAbs * (iv u v f p).2 + v * ((iv u v f p).1.natAbs + (iv u v f p).2) : ℕ) : ℝ)
    generalize iv u v f p = c at *
    generalize gev e x p = g at *
    have h3 : |g| ≤ |(c.1 : ℝ)| + c.2 := by
      have := abs_add_le (g - c.1) c.1
      rw [sub_add_cancel] at this
      linarith
    push_cast
    rw [Nat.cast_natAbs, Nat.cast_natAbs, Int.cast_abs, Int.cast_abs,
      show e a + x * g - ((f a).1 + u * c.1) = (e a - (f a).1) + u * (g - c.1) + (x - u) * g by ring]
    refine (abs_add_three _ _ _).trans ?_
    rw [abs_mul, abs_mul]
    gcongr
end

def ad : List ℤ → List ℤ → List ℤ := gad fun a b => a + b
def mu : List ℤ → List ℤ → List ℤ := gmu (fun a b => a + b) (fun a b => a * b) 0
def ad2 : List (List ℤ) → List (List ℤ) → List (List ℤ) := gad ad
def mu2 : List (List ℤ) → List (List ℤ) → List (List ℤ) := gmu ad mu []
def e1 (T : ℝ) : List ℤ → ℝ := gev (fun a => (a : ℝ)) T
def e2 (T x : ℝ) : List (List ℤ) → ℝ := gev (e1 T) x

theorem e1_ad (T : ℝ) (p q) : e1 T (ad p q) = e1 T p + e1 T q := gev_ad Int.cast_add T p q
theorem e1_mu (T : ℝ) (p q) : e1 T (mu p q) = e1 T p * e1 T q := gev_mu Int.cast_add Int.cast_mul Int.cast_zero T p q
theorem e2_ad (T x : ℝ) (p q) : e2 T x (ad2 p q) = e2 T x p + e2 T x q := gev_ad (e1_ad T) x p q
theorem e2_mu (T x : ℝ) (p q) : e2 T x (mu2 p q) = e2 T x p * e2 T x q := gev_mu (e1_ad T) (e1_mu T) rfl x p q
theorem e1_nil (T : ℝ) : e1 T [] = 0 := rfl
theorem e1_cons (T : ℝ) (a p) : e1 T (a :: p) = a + T * e1 T p := rfl
theorem e2_nil (T x : ℝ) : e2 T x [] = 0 := rfl
theorem e2_cons (T x : ℝ) (a p) : e2 T x (a :: p) = e1 T a + x * e2 T x p := rfl
theorem e1_pev (T : ℝ) (p : List ℤ) : e1 T p = pev p T := by
  induction p with
  | nil => rfl
  | cons a p ih => rw [e1_cons, ih]; rfl

/-- bounds for polynomials in one variable -/
def row (u : ℤ) (v : ℕ) (p : List ℤ) : ℤ × ℕ := iv u v (fun a => (a, 0)) p
theorem row_sound {u : ℤ} {v : ℕ} {T : ℝ} (h : |T - u| ≤ v) (p : List ℤ) : |e1 T p - (row u v p).1| ≤ (row u v p).2 :=
  iv_sound (fun a => by simp) h p

/-- bisection: `f n u` is a test on the interval `|x - u| ≤ 2^n` -/
def bis (f : ℕ → ℤ → Bool) (n : ℕ) : ℤ → Bool :=
  Nat.rec (motive := fun _ => ℤ → Bool) (fun u => f 0 u)
    (fun n ih u => f (n + 1) u || (ih (u - ((2 ^ n : ℕ) : ℤ)) && ih (u + ((2 ^ n : ℕ) : ℤ)))) n

theorem bis_sound {f : ℕ → ℤ → Bool} {Q : ℝ → Prop}
    (hf : ∀ n u, f n u = true → ∀ x : ℝ, |x - u| ≤ ((2 ^ n : ℕ) : ℝ) → Q x) :
    ∀ n u, bis f n u = true → ∀ x : ℝ, |x - u| ≤ ((2 ^ n : ℕ) : ℝ) → Q x
  | 0, u, h, x, hx => hf 0 u h x hx
  | n + 1, u, h, x, hx => by
    rcases (Bool.or_eq_true _ _).mp h with h | h
    · exact hf _ _ h x hx
    · obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h
      push_cast [pow_succ] at hx
      rw [abs_le] at hx
      rcases le_total x u with hc | hc
      · exact bis_sound hf n _ h1 x (by push_cast; rw [abs_le]; constructor <;> linarith)
      · exact bis_sound hf n _ h2 x (by push_cast; rw [abs_le]; constructor <;> linarith)

/-! ### The window check -/

/-- `10^(4 n) l(U / 10^4)`, `n` the length of `l` -/
def hom (U : List (List ℤ)) (l : List ℤ) : List (List ℤ) :=
  List.rec (motive := fun _ => List (List ℤ)) []
    (fun a l ih => ad2 [[a * ((10000 ^ (l.length + 1) : ℕ) : ℤ)]] (mu2 U ih)) l

theorem e2_hom {U : List (List ℤ)} {T x u : ℝ} (h : e2 T x U = 10 ^ 4 * u) :
    ∀ l, e2 T x (hom U l) = (10 ^ 4) ^ l.length * pev l u
  | [] => by simp [hom, e2_nil, pev]
  | a :: l => by
    change e2 T x (ad2 [[a * ((10000 ^ (l.length + 1) : ℕ) : ℤ)]] (mu2 U (hom U l))) = _
    rw [e2_ad, e2_mu, h, e2_hom h l, e2_cons, e2_nil, e1_cons, e1_nil, ← e1_pev, ← e1_pev, e1_cons, List.length_cons]
    push_cast
    ring

/-- `10^4 (M - mid)` -/
def UU (w : Win) (C : List ℤ) : List (List ℤ) := [ad C [-10 * w.m], [1]]
/-- `2 10^37` times the upper bound of `|G - T(M)|^2` -/
def pE (w : Win) (H C E : List ℤ) (r : ℤ) : List (List ℤ) :=
  ad2 [ad (mu [20000000000000000000000000000000] E) [20000000000000000000000000000000 * (r + 10 * w.ep)]]
    (ad2 (mu2 [mu [250000000000000000000000000000] H] [C, [1]]) (ad2 (mu2 [[-20000]] (hom (UU w C) w.y))
      (ad2 (mu2 [[20]] (mu2 (hom (UU w C) w.cz) (hom (UU w C) w.cz)))
        (mu2 [[10]] (mu2 (hom (UU w C) w.ct) (hom (UU w C) w.ct))))))
def pA (w : Win) (C b : List ℤ) : List (List ℤ) := ad2 (hom (UU w C) w.cz) [mu [-10000] (mu b b)]
def pB (w : Win) (C a : List ℤ) : List (List ℤ) := ad2 (hom (UU w C) w.ct) [mu [-20000] (mu a a)]
/-- `2 10^37` times the upper bound of `|T(M) - (x0 1 + x1 ez ez^T)^2|^2` -/
def pS (w : Win) (C a b : List ℤ) (r : ℤ) : List (List ℤ) :=
  ad2 [[59400000000000000000000000 * (r * r)]]
    (ad2 (mu2 [[22]] (mu2 (pA w C b) (pA w C b))) (mu2 [[11]] (mu2 (pB w C a) (pB w C a))))
def up (c : ℤ × ℕ) : ℤ := c.1 + c.2
def dn (c : ℤ × ℕ) : ℤ := c.1 - c.2
/-- `A < 0` or `sqrt A + sqrt B ≤ sqrt K` -/
def tst (K A B : ℤ) : Bool := decide (A < 0 ∨ 0 ≤ K - A - B ∧ 4 * (A * B) ≤ (K - A - B) * (K - A - B))
def chk (w : Win) (H C E a b : List ℤ) (r K lo hi : ℤ) : Bool :=
  decide (10 * w.a ≤ lo ∧ hi ≤ 10 * w.b) &&
  bis (fun k T0 => decide (up (row T0 (2 ^ k) C) - 65536 ≤ lo ∧ hi ≤ dn (row T0 (2 ^ k) C) + 65536) &&
    bis (fun n u => decide (up (row T0 (2 ^ k) C) + u + ((2 ^ n : ℕ) : ℤ) < lo ∨ hi < dn (row T0 (2 ^ k) C) + u - ((2 ^ n : ℕ) : ℤ)) ||
      tst K (up (iv u (2 ^ n) (row T0 (2 ^ k)) (pE w H C E r))) (up (iv u (2 ^ n) (row T0 (2 ^ k)) (pS w C a b r)))) 16 0) 2 0

theorem up_ge {g : ℝ} {c : ℤ × ℕ} (h : |g - c.1| ≤ c.2) : g ≤ up c := by
  have := (abs_le.mp h).2
  unfold up
  push_cast
  linarith
theorem dn_le {g : ℝ} {c : ℤ × ℕ} (h : |g - c.1| ≤ c.2) : (dn c : ℝ) ≤ g := by
  have := (abs_le.mp h).1
  unfold dn
  push_cast
  linarith

/-- what a successful test says at a point -/
def Gd (K : ℝ) (X S : List (List ℤ)) (T x : ℝ) : Prop :=
  ∃ A B : ℝ, e2 T x X ≤ A ∧ e2 T x S ≤ B ∧ (A < 0 ∨ 0 ≤ K - A - B ∧ 4 * (A * B) ≤ (K - A - B) * (K - A - B))

theorem chk_sound {w : Win} {H C E a b : List ℤ} {r K lo hi : ℤ} (hc : chk w H C E a b r K lo hi = true) {T M : ℝ}
    (hT : |T| ≤ 4) (h1 : lo ≤ 10 ^ 4 * M) (h2 : 10 ^ 4 * M ≤ hi) :
    10 * (w.a : ℝ) ≤ lo ∧ (hi : ℝ) ≤ 10 * w.b ∧ Gd K (pE w H C E r) (pS w C a b r) T (10 ^ 4 * M - e1 T C) := by
  obtain ⟨h0, h⟩ := (Bool.and_eq_true _ _).mp hc
  have h0 := of_decide_eq_true h0
  refine ⟨by exact_mod_cast h0.1, by exact_mod_cast h0.2, ?_⟩
  generalize pE w H C E r = X at *
  generalize pS w C a b r = S at *
  refine bis_sound (Q := fun T => Gd K X S T (10 ^ 4 * M - e1 T C)) (fun k T0 hk T hT => ?_) 2 0 h T (by norm_num; exact hT)
  obtain ⟨h3, h4⟩ := (Bool.and_eq_true _ _).mp hk
  have h3 := of_decide_eq_true h3
  have hr := row_sound hT
  have c1 := up_ge (hr C)
  have c2 := dn_le (hr C)
  have h5 : ((up (row T0 (2 ^ k) C) - 65536 : ℤ) : ℝ) ≤ lo := by exact_mod_cast h3.1
  have h6 : (hi : ℝ) ≤ ((dn (row T0 (2 ^ k) C) + 65536 : ℤ) : ℝ) := by exact_mod_cast h3.2
  push_cast at h5 h6
  have hx0 : |10 ^ 4 * M - e1 T C - ((0 : ℤ) : ℝ)| ≤ ((2 ^ 16 : ℕ) : ℝ) := by
    norm_num [abs_le]
    constructor <;> linarith
  refine bis_sound (Q := fun x => x = 10 ^ 4 * M - e1 T C → Gd K X S T x) ?_ 16 0 h4 _ hx0 rfl
  intro n u hn x hx e
  rcases (Bool.or_eq_true _ _).mp hn with h7 | h7
  · exfalso
    have hx := abs_le.mp hx
    rcases of_decide_eq_true h7 with h7 | h7
    · have h7 : ((up (row T0 (2 ^ k) C) + u + ((2 ^ n : ℕ) : ℤ) : ℤ) : ℝ) < lo := by exact_mod_cast h7
      push_cast at h7 hx
      linarith [hx.2]
    · have h7 : (hi : ℝ) < ((dn (row T0 (2 ^ k) C) + u - ((2 ^ n : ℕ) : ℤ) : ℤ) : ℝ) := by exact_mod_cast h7
      push_cast at h7 hx
      linarith [hx.1]
  · exact ⟨_, _, up_ge (iv_sound hr hx _), up_ge (iv_sound hr hx _), by exact_mod_cast of_decide_eq_true h7⟩

/-! ### The inequality behind the check -/

/-- diagonal matrix with entries `p, p, q` -/
def dg (p q : ℝ) (i k : Fin 3) : ℝ := if i = k then (if i = 2 then q else p) else 0

theorem comb (G : Fin 3 → Fin 3 → ℝ) {N p q p' q' α β κ : ℝ} (hN : 0 ≤ N)
    (h1 : N * (∑ i, ∑ k, G i k ^ 2 - 2 * (q * G 2 2 + p * (G 0 0 + G 1 1)) + 2 * p ^ 2 + q ^ 2) ≤ α)
    (h2 : N * (2 * (p - p') ^ 2 + (q - q') ^ 2) ≤ β)
    (h3 : α < 0 ∨ 0 ≤ κ - α - β ∧ 4 * (α * β) ≤ (κ - α - β) * (κ - α - β)) :
    N * ∑ i, ∑ k, (G i k - dg p' q' i k) ^ 2 ≤ κ := by
  have e : ∑ i, ∑ k, (G i k - dg p' q' i k) ^ 2 = (G 0 0 - p') ^ 2 + (G 1 1 - p') ^ 2 + (G 2 2 - q') ^ 2 +
      (G 0 1 ^ 2 + G 0 2 ^ 2 + G 1 0 ^ 2 + G 1 2 ^ 2 + G 2 0 ^ 2 + G 2 1 ^ 2) := by
    simp [Fin.sum_univ_three, dg]
    ring
  rw [e]
  simp only [Fin.sum_univ_three] at h1
  set o := G 0 1 ^ 2 + G 0 2 ^ 2 + G 1 0 ^ 2 + G 1 2 ^ 2 + G 2 0 ^ 2 + G 2 1 ^ 2 with ho
  have o0 : 0 ≤ N * o := by positivity
  set a := G 0 0 - p with ha
  set b := G 1 1 - p with hb
  set c := G 2 2 - q with hc
  have s1 : N * (a ^ 2 + b ^ 2 + c ^ 2) + N * o ≤ α := by
    refine le_trans (le_of_eq ?_) h1
    rw [ha, hb, hc, ho]
    ring
  have s0 : 0 ≤ N * (a ^ 2 + b ^ 2 + c ^ 2) := by positivity
  have d0 : 0 ≤ N * (2 * (p - p') ^ 2 + (q - q') ^ 2) := by positivity
  rcases h3 with h3 | ⟨h3, h4⟩
  · linarith
  · set d := N * ((a + b) * (p - p') + c * (q - q')) with hd
    have d1 : d ^ 2 ≤ N * (a ^ 2 + b ^ 2 + c ^ 2) * (N * (2 * (p - p') ^ 2 + (q - q') ^ 2)) := by
      have : N * (a ^ 2 + b ^ 2 + c ^ 2) * (N * (2 * (p - p') ^ 2 + (q - q') ^ 2)) - d ^ 2 =
        N ^ 2 * (((a - b) * (p - p')) ^ 2 + (a * (q - q') - c * (p - p')) ^ 2 + (b * (q - q') - c * (p - p')) ^ 2) := by
        rw [hd]
        ring
      have : 0 ≤ N ^ 2 * (((a - b) * (p - p')) ^ 2 + (a * (q - q') - c * (p - p')) ^ 2 + (b * (q - q') - c * (p - p')) ^ 2) := by
        positivity
      linarith
    have d2 : N * (a ^ 2 + b ^ 2 + c ^ 2) * (N * (2 * (p - p') ^ 2 + (q - q') ^ 2)) ≤ α * β :=
      mul_le_mul (by linarith) h2 d0 (by linarith)
    have d3 : 2 * d ≤ κ - α - β := le_of_abs_le (abs_le_of_sq_le_sq (by rw [mul_pow, sq (κ - α - β)]; linarith) h3)
    have : N * ((G 0 0 - p') ^ 2 + (G 1 1 - p') ^ 2 + (G 2 2 - q') ^ 2 + o) =
        N * (a ^ 2 + b ^ 2 + c ^ 2) + N * o + N * (2 * (p - p') ^ 2 + (q - q') ^ 2) + 2 * d := by
      rw [hd, ha, hb, hc]
      ring
    linarith

theorem sqd {p A X d : ℝ} (h1 : |X - A| ≤ d) (h2 : |X + A| ≤ 3) : (p - X ^ 2) ^ 2 ≤ 11 / 10 * (p - A ^ 2) ^ 2 + 99 * d ^ 2 := by
  have h3 : (X ^ 2 - A ^ 2) ^ 2 ≤ (d * 3) ^ 2 := by
    rw [show X ^ 2 - A ^ 2 = (X - A) * (X + A) by ring, ← sq_abs, abs_mul]
    gcongr
    exact (abs_nonneg _).trans h1
  nlinarith [sq_nonneg (p - A ^ 2 - 10 * (A ^ 2 - X ^ 2))]

/-- A window inequality, an upper bound for the energy and the check give a bound for the distance of `G` from `diag (X^2, X^2, Y^2)`. -/
theorem core {w : Win} (hw : w.Holds) (l1 : w.y.length = 6) (l2 : w.cz.length = 3) (l3 : w.ct.length = 3)
    {H C E a b : List ℤ} {r K lo hi : ℤ} (hc : chk w H C E a b r K lo hi = true) {s : Fin 12 → V} (hs : ∀ v, ‖s v‖ = 1)
    {T h X Y : ℝ} (hT : |T| ≤ 4) (hH : e1 T H = 80000 * h) (h1 : lo ≤ 10 ^ 4 * mag s ez) (h2 : 10 ^ 4 * mag s ez ≤ hi)
    (hE : 10 ^ 7 * (energy 0 s - h * mag s ez) ≤ e1 T E + r)
    (hX : |X - e1 T a / 10 ^ 7| ≤ (r : ℝ) / 10 ^ 7) (hY : |Y - e1 T b / 10 ^ 7| ≤ (r : ℝ) / 10 ^ 7)
    (bX : |X + e1 T a / 10 ^ 7| ≤ 3) (bY : |Y + e1 T b / 10 ^ 7| ≤ 3) :
    2 * 10 ^ 37 * ∑ i, ∑ k, (Gm s i k - dg (X ^ 2) (Y ^ 2) i k) ^ 2 ≤ K := by
  obtain ⟨b1, b2, A, B, hA, hB, h3⟩ := chk_sound hc hT h1 h2
  have hW := hw s hs (by linarith) (by linarith)
  set M := mag s ez
  set u := M - (w.m : ℝ) / 1000 with hu
  have hU : e2 T (10 ^ 4 * M - e1 T C) (UU w C) = 10 ^ 4 * u := by
    simp only [UU, e2_cons, e2_nil, e1_ad, e1_cons, e1_nil, hu]
    push_cast
    ring
  refine comb (Gm s) (N := 2 * 10 ^ 37) (p := pev w.ct u / 10 ^ 6 / 2) (q := pev w.cz u / 10 ^ 6) (by norm_num)
    (le_trans ?_ hA) (le_trans ?_ hB) h3
  · have e : e2 T (10 ^ 4 * M - e1 T C) (pE w H C E r) = 2 * 10 ^ 37 * (10 * ((e1 T E + r) / 10 ^ 7 + h * M + w.ep / 10 ^ 6
        - pev w.y u / 10 ^ 10) + (pev w.cz u / 10 ^ 6) ^ 2 + (pev w.ct u / 10 ^ 6) ^ 2 / 2) := by
      simp only [pE, e2_ad, e2_mu, e2_hom hU, l1, l2, l3, e2_cons, e2_nil, e1_ad, e1_mu, e1_cons, e1_nil, hH]
      push_cast
      ring
    rw [e]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    linarith
  · have e : e2 T (10 ^ 4 * M - e1 T C) (pS w C a b r) = 2 * 10 ^ 37 * (11 / 10 * ((pev w.cz u / 10 ^ 6 - (e1 T b / 10 ^ 7) ^ 2) ^ 2
        + 2 * (pev w.ct u / 10 ^ 6 / 2 - (e1 T a / 10 ^ 7) ^ 2) ^ 2) + 297 * (r / 10 ^ 7) ^ 2) := by
      simp only [pS, pA, pB, e2_ad, e2_mu, e2_hom hU, l2, l3, e2_cons, e2_nil, e1_mu, e1_cons, e1_nil]
      push_cast
      ring
    rw [e]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    have k1 := sqd (p := pev w.ct u / 10 ^ 6 / 2) hX bX
    have k2 := sqd (p := pev w.cz u / 10 ^ 6) hY bY
    linarith

/-! ### Enclosures: `E3`, `x0`, `x0 + x1` are linear in `z`, with coefficients that are polynomials in `h` -/

/-- `p(4 t)` -/
def scl (p : List ℤ) : List ℤ := List.rec (motive := fun _ => List ℤ) [] (fun a _ ih => a :: mu [4] ih) p
theorem e1_scl (t : ℝ) : ∀ p, e1 t (scl p) = e1 (4 * t) p
  | [] => rfl
  | a :: p => by
    change (a : ℝ) + t * e1 t (mu [4] (scl p)) = a + 4 * t * e1 (4 * t) p
    rw [e1_mu, e1_scl t p, e1_cons, e1_nil]
    push_cast
    ring

/-- linear combinations of the components: values, centre polynomials, errors -/
def vl (z : Fin 12 → ℝ) (l : List (Fin 12 × ℤ)) : ℝ := List.rec (motive := fun _ => ℝ) 0 (fun a _ ih => a.2 * z a.1 + ih) l
def lin (j : ℕ) (l : List (Fin 12 × ℤ)) : List ℤ :=
  List.rec (motive := fun _ => List ℤ) [] (fun a _ ih => ad (mu [a.2] (cen j a.1.val)) ih) l
def er (j : ℕ) (l : List (Fin 12 × ℤ)) : ℤ :=
  List.rec (motive := fun _ => ℤ) 0 (fun a _ ih => a.2.natAbs * rad j a.1.val + ih) l

theorem lin_sound {j : ℕ} {t : ℝ} {z : Fin 12 → ℝ} (hn : Near j t z) :
    ∀ l, |10 ^ 11 * vl z l - e1 t (lin j l)| ≤ (er j l : ℝ)
  | [] => by simp [vl, lin, er, e1_nil]
  | a :: l => by
    have h1 := hn a.1
    have h2 := lin_sound hn l
    change |10 ^ 11 * (a.2 * z a.1 + vl z l) - e1 t (ad (mu [a.2] (cen j a.1.val)) (lin j l))| ≤
      ((a.2.natAbs * rad j a.1.val + er j l : ℤ) : ℝ)
    rw [← e1_pev] at h1
    rw [e1_ad, e1_mu, e1_cons, e1_nil, show 10 ^ 11 * (a.2 * z a.1 + vl z l) - ((a.2 + t * 0) * e1 t (cen j a.1.val) + e1 t (lin j l))
      = a.2 * (z a.1 * 10 ^ 11 - e1 t (cen j a.1.val)) + (10 ^ 11 * vl z l - e1 t (lin j l)) by ring]
    refine (abs_add_le _ _).trans ?_
    push_cast
    rw [abs_mul]
    gcongr

/-- `20000 h` as a polynomial in `t` -/
def hP (j : ℕ) : List ℤ := [(cellL.getD j (0, 0)).1 + (cellL.getD j (0, 0)).2, (cellL.getD j (0, 0)).2 - (cellL.getD j (0, 0)).1]
/-- a linear form `F0(z) + h^2 F2(z) + h^4 F4(z)` -/
abbrev Frm := List (Fin 12 × ℤ) × List (Fin 12 × ℤ) × List (Fin 12 × ℤ)
def Qf (j : ℕ) (F : Frm) : List ℤ := ad (mu [160000000000000000] (lin j F.1))
  (mu (mu (hP j) (hP j)) (ad (mu [400000000] (lin j F.2.1)) (mu (mu (hP j) (hP j)) (lin j F.2.2))))
def ma (c : ℤ × ℕ) : ℤ := c.1.natAbs + c.2
/-- the form is `5 p(4t) / 10^7` up to `5 r / 10^7` -/
def enc (j : ℕ) (F : Frm) (p : List ℤ) (r : ℤ) : Bool :=
  decide (ma (row 0 1 (ad (mu [8000000000000000000000] (scl p)) (mu [-1] (Qf j F)))) + (160000000000000000 * er j F.1 +
    ma (row 0 1 (hP j)) ^ 2 * (400000000 * er j F.2.1 + ma (row 0 1 (hP j)) ^ 2 * er j F.2.2)) ≤ 8000000000000000000000 * r)

theorem ma_ge {g : ℝ} {c : ℤ × ℕ} (h : |g - c.1| ≤ c.2) : |g| ≤ ma c := by
  have := abs_add_le (g - c.1) c.1
  rw [sub_add_cancel] at this
  unfold ma
  push_cast
  linarith

theorem e1_hP (j : ℕ) (t : ℝ) : e1 t (hP j) = 20000 * hh j t := by
  simp only [hP, hh, e1_cons, e1_nil]
  push_cast
  ring

theorem enc_sound {j : ℕ} {F : Frm} {p : List ℤ} {r : ℤ} (h : enc j F p r = true) {t : ℝ} (ht : |t| ≤ 1) {z : Fin 12 → ℝ}
    (hn : Near j t z) {L : ℝ} (hL : 5 * L = vl z F.1 + hh j t ^ 2 * (vl z F.2.1 + hh j t ^ 2 * vl z F.2.2)) :
    |L - e1 (4 * t) p / 10 ^ 7| ≤ (r : ℝ) / 10 ^ 7 := by
  have h0 : ((_ : ℤ) : ℝ) ≤ ((_ : ℤ) : ℝ) := Int.cast_le.mpr (of_decide_eq_true h)
  have hr := fun q => ma_ge (row_sound (u := 0) (v := 1) (by simpa using ht) q)
  have k := hr (ad (mu [8000000000000000000000] (scl p)) (mu [-1] (Qf j F)))
  generalize ma (row 0 1 (ad (mu [8000000000000000000000] (scl p)) (mu [-1] (Qf j F)))) = d at *
  have x := pow_le_pow_left₀ (abs_nonneg _) (hr (hP j)) 2
  have u0 := lin_sound hn F.1
  have u2 := lin_sound hn F.2.1
  have u4 := lin_sound hn F.2.2
  rw [sq_abs, e1_hP] at x
  simp only [Qf, e1_ad, e1_mu, e1_scl, e1_cons, e1_nil, e1_hP] at k
  push_cast at h0 k
  generalize (ma (row 0 1 (hP j)) : ℝ) = m at *
  generalize e1 t (lin j F.1) = p0 at *
  generalize e1 t (lin j F.2.1) = p2 at *
  generalize e1 t (lin j F.2.2) = p4 at *
  have y0 : 0 ≤ (20000 * hh j t) ^ 2 := sq_nonneg _
  have e : |160000000000000000 * (10 ^ 11 * vl z F.1 - p0) + (20000 * hh j t) ^ 2 * (400000000 * (10 ^ 11 * vl z F.2.1 - p2)
      + (20000 * hh j t) ^ 2 * (10 ^ 11 * vl z F.2.2 - p4))| ≤
      160000000000000000 * er j F.1 + m ^ 2 * (400000000 * er j F.2.1 + m ^ 2 * er j F.2.2) := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg y0, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 160000000000000000)]
    have h4 : |400000000 * (10 ^ 11 * vl z F.2.1 - p2) + (20000 * hh j t) ^ 2 * (10 ^ 11 * vl z F.2.2 - p4)| ≤
        400000000 * er j F.2.1 + m ^ 2 * er j F.2.2 := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg y0, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 400000000)]
      gcongr
    gcongr
  have := abs_le.mp e
  have := abs_le.mp k
  rw [abs_le]
  constructor <;> linarith

def FE : Frm := ([(8, -30)], [(10, -10), (1, -10), (4, -30)], [(3, -6), (6, -10)])
def FA : Frm := ([(0, 5)], [(2, 1)], [])
def FB : Frm := ([(0, 5)], [(2, 3), (5, 5)], [(7, 3)])

/-! ### Data and checks for the thirteen field cells -/

/-- `r`: tolerance (unit `10^-7`); `g`: lower bound of `x0` and `x0 + x1` (unit `10^-4`); `C`: polynomials near `10^4 M` for the three windows;
`E`, `a`, `b`: polynomials for `E3`, `x0`, `x0 + x1` (unit `10^-7`), all in powers of `T = 4 t`. -/
structure Dat where
  r : ℤ
  g : ℤ
  C : List (List ℤ)
  E : List ℤ
  a : List ℤ
  b : List ℤ

def dat : List Dat := [
  ⟨116, 9967, [[3819, 955], [37900], [46000]], [-134641522, -238713, -29834, 1], [9991768, -4105, -507, 1], [9993663, -3192, -412, -3]⟩,
  ⟨188, 9872, [[11452, 953], [11452, 953], [46000]], [-138459986, -715796, -29796, 2], [9927369, -11822, -440, 5], [9939799, -10648, -556, -10]⟩,
  ⟨477, 9706, [[19077, 953], [19077, 953], [46000]], [-146092421, -1192244, -29777, -2], [9807546, -17640, -249, 12], [9812828, -22137, -959, -26]⟩,
  ⟨1073, 9391, [[26338, 864], [26338, 864], [46000]], [-156874957, -1481153, -24283, -15], [9665562, -16736, 170, 22], [9575445, -38495, -1587, -51]⟩,
  ⟨262, 9097, [[31755, 490], [31755, 490], [46000]], [-167035632, -992136, -7658, -8], [9574069, -6359, 236, 8], [9260455, -36506, -938, -20]⟩,
  ⟨249, 8751, [[35337, 406], [35337, 406], [46000]], [-174579549, -883215, -5069, -9], [9543663, -1271, 285, 6], [8940539, -43029, -985, -19]⟩,
  ⟨689, 8240, [[38670, 429], [38670, 429], [46000]], [-181974773, -966365, -5363, -17], [9555069, 4585, 458, 8], [8522170, -63228, -1618, -35]⟩,
  ⟨65, 7892, [[41316, 229], [41316, 229], [41316, 229]], [-187969875, -516374, -1434, -3], [9600885, 5499, 153, 1], [8076484, -43450, -600, -7]⟩,
  ⟨52, 7642, [[42815, 144], [42815, 144], [42815, 144]], [-191334298, -321095, -542, -1], [9642624, 4551, 62, 0], [7771996, -31207, -268, -2]⟩,
  ⟨48, 7355, [[43995, 151], [43995, 151], [43995, 151]], [-193938184, -329938, -565, -1], [9683074, 5571, 65, 0], [7504238, -35857, -315, -2]⟩,
  ⟨66, 7140, [[45016, 104], [45016, 104], [45016, 104]], [-196163183, -225074, -261, 0], [9723145, 4302, 29, 0], [7250587, -26890, -159, -1]⟩,
  ⟨73, 6903, [[45865, 108], [45865, 108], [45865, 108]], [-197980642, -229314, -269, 0], [9759441, 4771, 29, 0], [7024927, -29569, -176, -1]⟩,
  ⟨91, 6609, [[46798, 126], [46798, 126], [46798, 126]], [-199949518, -263226, -354, -1], [9802064, 5910, 35, 0], [6760440, -36806, -246, -1]⟩]

def dt (j : ℕ) : Dat := dat.getD j ⟨0, 0, [], [], [], []⟩
/-- `80000 h` as a polynomial in `T` -/
def Hj (j : ℕ) : List ℤ := [4 * ((cellL.getD j (0, 0)).1 + (cellL.getD j (0, 0)).2), (cellL.getD j (0, 0)).2 - (cellL.getD j (0, 0)).1]
def Rj (j : ℕ) : ℤ := deL.getD j 0 * (2 * (dt j).g - deL.getD j 0)
/-- all conditions on the data of a cell except the window checks -/
def cck (j : ℕ) : Bool := enc j FE (dt j).E (dt j).r && (enc j FA (dt j).a (dt j).r && (enc j FB (dt j).b (dt j).r &&
  decide (1000 * (dt j).g + (dt j).r ≤ dn (row 0 4 (dt j).a) ∧ 1000 * (dt j).g + (dt j).r ≤ dn (row 0 4 (dt j).b) ∧
    up (row 0 4 (dt j).a) ≤ 14000000 ∧ up (row 0 4 (dt j).b) ≤ 14000000 ∧ (dt j).r ≤ 1000000 ∧ 0 ≤ deL.getD j 0 ∧ deL.getD j 0 < (dt j).g)))
def wck (w : Win) (i j : ℕ) (lo hi : ℤ) : Bool := chk w (Hj j) ((dt j).C.getD i []) (dt j).E (dt j).a (dt j).b (dt j).r
  (2000000000000000000000 * (Rj j * Rj j)) lo hi

set_option maxRecDepth 100000 in
theorem ck0 : ∀ j < 13, cck j = true := by decide +kernel
set_option maxRecDepth 100000 in
/-- one kernel computation per cell and window, so that memory is released in between -/
theorem ck1 : ∀ j < 13, wck win1 0 j 0 31800 = true ∧ wck win2 1 j 31800 44000 = true ∧ wck win3 2 j 44000 48000 = true := by
  intro j hj
  interval_cases j <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- the field enters the energy only through the magnetisation -/
theorem en_fld (h : ℝ) (s : Fin 12 → V) : energy h s = energy 0 s - h * mag s ez := by
  simp [energy, mag]

theorem loc : LocStmt := by
  intro w1 w2 w3 j t z s hj ht hn hs hM0 hM1 hE
  have ck := ck0 j hj
  simp only [cck, Bool.and_eq_true, decide_eq_true_eq] at ck
  obtain ⟨cE, cA, cB, g1, g2, b1, b2, b3, d0, d1⟩ := ck
  have hT : |4 * t| ≤ 4 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    linarith
  have eE := enc_sound cE ht hn (L := E3 (hh j t) z) (by simp [vl, FE, E3, pi3]; ring)
  have eA := enc_sound cA ht hn (L := x0 (hh j t) z) (by simp [vl, FA, x0]; ring)
  have eB := enc_sound cB ht hn (L := x0 (hh j t) z + x1 (hh j t) z) (by simp [vl, FB, x0, x1]; ring)
  have hr := row_sound (u := 0) (v := 4) (T := 4 * t) (by simpa using hT)
  have a1 := (Int.cast_le (R := ℝ).mpr g1).trans (dn_le (hr _))
  have a2 := (Int.cast_le (R := ℝ).mpr g2).trans (dn_le (hr _))
  have a3 := (up_ge (hr (dt j).a)).trans (Int.cast_le.mpr b1)
  have a4 := (up_ge (hr (dt j).b)).trans (Int.cast_le.mpr b2)
  have a5 : ((dt j).r : ℝ) ≤ 1000000 := by exact_mod_cast b3
  have a6 : (0 : ℝ) ≤ deL.getD j 0 := by exact_mod_cast d0
  have a7 : ((deL.getD j 0 : ℤ) : ℝ) < (dt j).g := by exact_mod_cast d1
  push_cast at a1 a2 a3 a4
  have eA' := abs_le.mp eA
  have eB' := abs_le.mp eB
  have eE' := abs_le.mp eE
  rw [en_fld] at hE
  have hH : e1 (4 * t) (Hj j) = 80000 * hh j t := by
    simp only [Hj, hh, e1_cons, e1_nil]
    push_cast
    ring
  have bX : |x0 (hh j t) z + e1 (4 * t) (dt j).a / 10 ^ 7| ≤ 3 := by rw [abs_le]; constructor <;> linarith
  have bY : |x0 (hh j t) z + x1 (hh j t) z + e1 (4 * t) (dt j).b / 10 ^ 7| ≤ 3 := by rw [abs_le]; constructor <;> linarith
  have key : 2 * 10 ^ 37 * ∑ i, ∑ k, (Gm s i k - Tsq (x0 (hh j t) z) (x1 (hh j t) z) i k) ^ 2 ≤
      ((2000000000000000000000 * (Rj j * Rj j) : ℤ) : ℝ) := by
    rcases le_total (mag s ez) 3.18 with h | h
    · exact core w1 rfl rfl rfl (ck1 j hj).1 hs hT hH (by push_cast; linarith) (by push_cast; linarith) (by linarith) eA eB bX bY
    · rcases le_total (mag s ez) 4.4 with h' | h'
      · exact core w2 rfl rfl rfl (ck1 j hj).2.1 hs hT hH (by push_cast; linarith) (by push_cast; linarith) (by linarith) eA eB bX bY
      · exact core w3 rfl rfl rfl (ck1 j hj).2.2 hs hT hH (by push_cast; linarith) (by push_cast; linarith) (by linarith) eA eB bX bY
  refine ⟨del j * (2 * ((dt j).g / 10 ^ 4) - del j), (dt j).g / 10 ^ 4, ?_, ?_, ?_, ?_, ?_, le_rfl, ?_⟩
  · linarith
  · linarith
  · linarith
  · unfold del
    linarith
  · unfold del
    exact mul_nonneg (by linarith) (by linarith)
  · refine le_of_mul_le_mul_left (key.trans (le_of_eq ?_)) (by norm_num : (0 : ℝ) < 2 * 10 ^ 37)
    unfold del Rj
    push_cast
    ring

/-! ### HIGH: the decagon state is lower from the field 2.945 on -/

-- Source: PR 398099 (high branch), @king-p3nguin: `adj` to `dec_energy` (the decagon trial state)
/-- Adjacency table of the icosahedron in the vertex order of the statement: row `i` is a bit mask. -/
def adj (i j : Fin 12) : Bool :=
  Nat.testBit ((![1364, 2648, 1441, 2722, 835, 908, 3091, 3116, 565, 314, 2245, 1226] : Fin 12 → ℕ) i) j.val

theorem edge_adj : ∀ i j : Fin 12, IsEdge i j ↔ adj i j = true := by
  intro i j
  rw [IcoGraph.edge_iff]
  revert i j
  decide

theorem sum12 (f : Fin 12 → ℝ) : ∑ i, f i =
    f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 := by
  simp only [Fin.sum_univ_castSucc, Fin.sum_univ_zero, zero_add]
  rfl

/-- The energy with the thirty edges written out. -/
theorem energy_edges (h : ℝ) (s : Fin 12 → V) :
    energy h s =
      (inner ℝ (s 0) (s 2) + inner ℝ (s 0) (s 4) + inner ℝ (s 0) (s 6) + inner ℝ (s 0) (s 8)
      + inner ℝ (s 0) (s 10) + inner ℝ (s 1) (s 3) + inner ℝ (s 1) (s 4) + inner ℝ (s 1) (s 6)
      + inner ℝ (s 1) (s 9) + inner ℝ (s 1) (s 11) + inner ℝ (s 2) (s 5) + inner ℝ (s 2) (s 7)
      + inner ℝ (s 2) (s 8) + inner ℝ (s 2) (s 10) + inner ℝ (s 3) (s 5) + inner ℝ (s 3) (s 7)
      + inner ℝ (s 3) (s 9) + inner ℝ (s 3) (s 11) + inner ℝ (s 4) (s 6) + inner ℝ (s 4) (s 8)
      + inner ℝ (s 4) (s 9) + inner ℝ (s 5) (s 7) + inner ℝ (s 5) (s 8) + inner ℝ (s 5) (s 9)
      + inner ℝ (s 6) (s 10) + inner ℝ (s 6) (s 11) + inner ℝ (s 7) (s 10) + inner ℝ (s 7) (s 11)
      + inner ℝ (s 8) (s 9) + inner ℝ (s 10) (s 11)) - h * mag s ez := by
  classical
  have hE : (∑ i, ∑ j, if i < j ∧ IsEdge i j then (inner ℝ (s i) (s j) : ℝ) else 0) =
      ∑ i, ∑ j, if i < j ∧ adj i j = true then (inner ℝ (s i) (s j) : ℝ) else 0 :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      if_congr (and_congr_right fun _ => edge_adj i j) rfl rfl
  unfold energy mag
  rw [hE]
  simp only [sum12]
  simp (disch := decide) only [if_pos, if_neg]
  ring

/-- The spin with coordinates `(r x, r y, z)`. -/
def spin (r x y z : ℝ) : V := !₂[r * x, r * y, z]

theorem inner_spin (r x y z x' y' z' : ℝ) :
    inner ℝ (spin r x y z) (spin r x' y' z') = r ^ 2 * (x * x' + y * y') + z * z' := by
  rw [IcoGraph.inner_coord, Fin.sum_univ_three]
  change r * x * (r * x') + r * y * (r * y') + z * z' = _
  ring

theorem inner_spin_ez (r x y z : ℝ) : inner ℝ (spin r x y z) ez = z := by
  simp [spin, ez, EuclideanSpace.inner_single_right]

/-- First planar component of the decagon state; `w` is `sqrt5` and `a` the sine of 72 degrees. -/
def px (a w : ℝ) : Fin 12 → ℝ :=
  ![a, a, -a, -a, -((w - 1) / 2 * a), (w - 1) / 2 * a, -((w - 1) / 2 * a), (w - 1) / 2 * a, 0, 0, 0, 0]

/-- Second planar component of the decagon state. -/
def py (w : ℝ) : Fin 12 → ℝ :=
  ![(w - 1) / 4, -((w - 1) / 4), (w - 1) / 4, -((w - 1) / 4),
    -((w + 1) / 4), -((w + 1) / 4), (w + 1) / 4, (w + 1) / 4, 0, 1, -1, 0]

/-- Height of the decagon state; the opposite spins `8` and `11` point along the field. -/
def pz (t : ℝ) : Fin 12 → ℝ := ![t, t, t, t, t, t, t, t, 1, t, t, 1]

/-- The decagon state. -/
def dec (r a w t : ℝ) (v : Fin 12) : V := spin r (px a w v) (py w v) (pz t v)

theorem dec_unit (r a w t : ℝ) (hw : w ^ 2 = 5) (ha : a ^ 2 = (5 + w) / 8) (hr : r ^ 2 = 1 - t ^ 2) (v : Fin 12) :
    ‖dec r a w t v‖ = 1 := by
  have h : r ^ 2 * (px a w v * px a w v + py w v * py w v) + pz t v * pz t v = 1 := by
    fin_cases v <;> simp only [px, py, pz, Matrix.cons_val, Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one] <;>
      first
      | linear_combination r ^ 2 * ha + r ^ 2 / 16 * hw + hr
      | linear_combination r ^ 2 * (w - 1) ^ 2 / 4 * ha + r ^ 2 * (w + 5) / 32 * hw + hr
      | linear_combination hr
      | ring
  have h1 : ‖dec r a w t v‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq, dec, inner_spin, h]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h1

theorem dec_mag (r a w t : ℝ) : mag (dec r a w t) ez = 2 + 10 * t := by
  simp only [mag, sum12, dec, inner_spin_ez, pz, Matrix.cons_val]
  ring

theorem dec_energy (r a w t : ℝ) (hw : w ^ 2 = 5) (ha : a ^ 2 = (5 + w) / 8) (hr : r ^ 2 = 1 - t ^ 2) :
    energy 0 (dec r a w t) = 10 * t + 20 * t ^ 2 - 5 * w * (1 - t ^ 2) := by
  simp only [energy_edges, dec, inner_spin, px, py, pz, Matrix.cons_val]
  linear_combination r ^ 2 * (w ^ 2 - 10 * w + 5) / 2 * ha + r ^ 2 * (w - 5) / 16 * hw - 5 * w * hr

/-- One unit configuration of magnetisation 5.12. -/
theorem trial : ∃ u : Fin 12 → V, (∀ v, ‖u v‖ = 1) ∧ mag u ez = 5.12 ∧ energy 0 u ≤ -5.0251208 := by
  have hw : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hw0 : 2.23606797 ≤ Real.sqrt 5 := Real.le_sqrt_of_sq_le (by norm_num)
  have ha : Real.sqrt ((5 + Real.sqrt 5) / 8) ^ 2 = (5 + Real.sqrt 5) / 8 := Real.sq_sqrt (by positivity)
  have hr : Real.sqrt (1 - 0.312 ^ 2) ^ 2 = 1 - 0.312 ^ 2 := Real.sq_sqrt (by norm_num)
  refine ⟨dec (Real.sqrt (1 - 0.312 ^ 2)) (Real.sqrt ((5 + Real.sqrt 5) / 8)) (Real.sqrt 5) 0.312, dec_unit _ _ _ _ hw ha hr, ?_, ?_⟩
  · rw [dec_mag]
    norm_num
  · rw [dec_energy _ _ _ _ hw ha hr]
    linarith

/-- the window checks at the field 2.945 against the trial state -/
def hck (w : Win) (c lo hi : ℤ) : Bool := chk w [235600] [c] [-201035208] [] [] 0 (-1) lo hi

set_option maxRecDepth 100000 in
theorem ck4 : hck win1 15900 0 31800 = true ∧ hck win2 37900 31800 44000 = true ∧ hck win3 46000 44000 48000 = true :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem high : HighStmt := by
  intro w1 w2 w3 h s hh hs hM0 hM1
  obtain ⟨u, hu, mu, eu⟩ := trial
  refine ⟨u, hu, ?_⟩
  rw [en_fld h u, en_fld h s, mu]
  by_contra hn
  have hE : 10 ^ 7 * (energy 0 s - 2.945 * mag s ez) ≤ e1 0 [-201035208] + ((0 : ℤ) : ℝ) := by
    rw [e1_cons]
    push_cast
    nlinarith [mul_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr hM1.le)]
  have key : ∀ {w : Win} {c lo hi : ℤ}, w.Holds → w.y.length = 6 → w.cz.length = 3 → w.ct.length = 3 → hck w c lo hi = true →
      (lo : ℝ) ≤ 10 ^ 4 * mag s ez → 10 ^ 4 * mag s ez ≤ hi → False := by
    intro w c lo hi hw l1 l2 l3 hc h1 h2
    have := core hw l1 l2 l3 hc hs (T := 0) (h := 2.945) (X := 0) (Y := 0) (by norm_num) (by rw [e1_cons]; norm_num) h1 h2 hE
      (by simp [e1_nil]) (by simp [e1_nil]) (by simp [e1_nil]) (by simp [e1_nil])
    have h0 : 0 ≤ 2 * 10 ^ 37 * ∑ i, ∑ k, (Gm s i k - dg (0 ^ 2) (0 ^ 2) i k) ^ 2 := by positivity
    have := h0.trans this
    norm_num at this
  rcases le_total (mag s ez) 3.18 with h | h
  · exact key w1 rfl rfl rfl ck4.1 (by push_cast; linarith) (by push_cast; linarith)
  · rcases le_total (mag s ez) 4.4 with h' | h'
    · exact key w2 rfl rfl rfl ck4.2.1 (by push_cast; linarith) (by push_cast; linarith)
    · exact key w3 rfl rfl rfl ck4.2.2 (by push_cast; linarith) (by push_cast; linarith)

end
end LowB.Loc

/-!
Low branch, last part.
1. Gauge. X = (1/4) sum s_v n_v^T, G = X X^T is near diag(a^2, a^2, (a+b)^2). With the positive root S of G and O = S^-1 X the
   spins O^T s_v and the field direction e = O^T ez have the same energy and magnetisation, their matrix O^T S O is symmetric, and
   its distance to a 1 + b e e^T is the distance of S to diag(a, a, a+b).
2. Local minimum. The inequality on one axis is summed over the vertices. The second and fourth moments of the star vectors give
   the sum of the global terms; it is nonpositive, so the symmetric deviations of the spins vanish.
3. Assembly. All ground states of low magnetisation at one field belong to the same solution z of the branch equations.
-/

namespace LowB.Glue
open OMA.S_heisenberg_icosahedron_single_metamagnetic_transition
open Matrix Finset

/-! ### Rotation to the symmetric gauge -/

abbrev M3 := Matrix (Fin 3) (Fin 3) ℝ

/-- Square of the Frobenius norm. -/
def fr (A : M3) : ℝ := ∑ i, ∑ j, A i j ^ 2

theorem fr_nonneg (A : M3) : 0 ≤ fr A := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

theorem fr_tr (A : M3) : fr A = (Aᵀ * A).trace := by
  simp only [fr, trace, diag_apply, mul_apply, transpose_apply, pow_two]
  exact sum_comm

theorem tr_sq_le (A B : M3) : (A * B).trace ^ 2 ≤ fr A * fr B := by
  have h := sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin 3 × Fin 3)) (fun p => A p.1 p.2) (fun p => B p.2 p.1)
  simp only [Fintype.sum_prod_type] at h
  have h3 : fr B = ∑ i, ∑ j, B j i ^ 2 := sum_comm
  rw [h3]
  simpa only [fr, trace, diag_apply, mul_apply] using h

theorem fr_mul_le (A B : M3) : fr (A * B) ≤ fr A * fr B := by
  have h : ∀ i j, (A * B) i j ^ 2 ≤ (∑ k, A i k ^ 2) * ∑ k, B k j ^ 2 := fun i j => by
    rw [mul_apply]; exact sum_mul_sq_le_sq_mul_sq _ _ _
  refine (sum_le_sum fun i _ => sum_le_sum fun j _ => h i j).trans (le_of_eq ?_)
  have h3 : fr B = ∑ i, ∑ j, B j i ^ 2 := sum_comm
  rw [h3, fr, sum_mul]
  exact sum_congr rfl fun i _ => (mul_sum _ _ _).symm

/-- A matrix applied to a vector: bound by the Frobenius norm. -/
theorem apply_sq_le (A : Fin 3 → Fin 3 → ℝ) (y : Fin 3 → ℝ) :
    ∑ i, (∑ j, A i j * y j) ^ 2 ≤ (∑ i, ∑ j, A i j ^ 2) * ∑ j, y j ^ 2 := by
  rw [sum_mul]
  exact sum_le_sum fun i _ => sum_mul_sq_le_sq_mul_sq _ _ _

theorem real_aux (g R d q : ℝ) (h0 : 0 < g) (hd0 : 0 ≤ d) (hd : d < g) (hR : R ≤ d * (2 * g - d))
    (h1 : q * (g * q) ≤ q * R) (h2 : q * (q * (2 * g - q)) ≤ q * R) : q ≤ d := by
  by_contra hc
  push Not at hc
  have hp : 0 < q := lt_of_le_of_lt hd0 hc
  have h3 : g * q ≤ R := le_of_mul_le_mul_left h1 hp
  have h4 : q * (2 * g - q) ≤ R := le_of_mul_le_mul_left h2 hp
  have h5 : 2 * g - q - d ≤ 0 := by
    by_contra h6
    push Not at h6
    nlinarith [mul_pos (sub_pos.mpr hc) h6]
  nlinarith [mul_pos (sub_pos.mpr hd) h0, mul_pos (sub_pos.mpr hd) (sub_pos.mpr hd)]

/-- Perturbation of the square root: `S^2` near `Y^2` with `Y >= g` gives `S` near `Y`. -/
theorem sqrt_near (S Y : M3) (g R d : ℝ) (hS : S.PosSemidef) (hY : (Y - g • (1 : M3)).PosSemidef) (hYt : Yᵀ = Y)
    (h0 : 0 < g) (hd0 : 0 ≤ d) (hd : d < g) (hR0 : 0 ≤ R) (hR : R ≤ d * (2 * g - d))
    (h : fr (S * S - Y * Y) ≤ R ^ 2) : fr (S - Y) ≤ d ^ 2 := by
  obtain ⟨D, hD⟩ : ∃ D : M3, D = S - Y := ⟨_, rfl⟩
  have hSD : S = Y + D := by rw [hD]; abel
  have hSt : Sᵀ = S := hS.isHermitian
  have hDt : Dᵀ = D := by rw [hD, transpose_sub, hSt, hYt]
  have hDt' : Dᴴ = D := hDt
  rw [← hD]
  have hN : fr D = (D * D).trace := by rw [fr_tr, hDt]
  have e1 : (D * (S * S - Y * Y)).trace = (D * S * D).trace + (D * Y * D).trace := by
    have : D * (S * S - Y * Y) = D * (D * S) + D * Y * D := by rw [hSD]; noncomm_ring
    rw [this, trace_add, trace_mul_comm D (D * S)]
  have p1 : 0 ≤ (D * S * D).trace := by
    have := (hS.mul_mul_conjTranspose_same D).trace_nonneg
    rwa [hDt'] at this
  have p2 : g * fr D ≤ (D * Y * D).trace := by
    have := (hY.mul_mul_conjTranspose_same D).trace_nonneg
    rw [hDt', Matrix.mul_sub, Matrix.sub_mul, trace_sub, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      trace_smul, smul_eq_mul, ← hN] at this
    linarith
  have e2 : (D * S * D).trace = (D * Y * D).trace + (D * (D * D)).trace := by
    rw [hSD, Matrix.mul_add, Matrix.add_mul, trace_add, Matrix.mul_assoc D D D]
  obtain ⟨q, hq0, hq⟩ : ∃ q : ℝ, 0 ≤ q ∧ q ^ 2 = fr D := ⟨_, Real.sqrt_nonneg _, Real.sq_sqrt (fr_nonneg D)⟩
  have c1 : (D * (S * S - Y * Y)).trace ≤ q * R := by
    refine abs_le_of_sq_le_sq' ?_ (mul_nonneg hq0 hR0) |>.2
    refine (tr_sq_le _ _).trans ?_
    rw [mul_pow, hq]
    exact mul_le_mul_of_nonneg_left h (fr_nonneg D)
  have c2 : -(q ^ 3) ≤ (D * (D * D)).trace := by
    refine abs_le_of_sq_le_sq' ?_ (pow_nonneg hq0 3) |>.1
    refine (tr_sq_le _ _).trans ((mul_le_mul_of_nonneg_left (fr_mul_le D D) (fr_nonneg D)).trans (le_of_eq ?_))
    rw [← hq]; ring
  rw [← hq] at p2 ⊢
  have : q ≤ d := real_aux g R d q h0 hd0 hd hR (by nlinarith) (by nlinarith)
  exact pow_le_pow_left₀ hq0 this 2

open scoped MatrixOrder in
theorem exists_sqrt (G : M3) (hG : G.PosSemidef) : ∃ S : M3, S.PosSemidef ∧ S * S = G :=
  ⟨CFC.sqrt G, (CFC.sqrt_nonneg G).posSemidef, CFC.sqrt_mul_sqrt_self G hG.nonneg⟩

/-- The transpose of `O` applied to a vector. -/
noncomputable def rot (O : M3) (y : V) : V := ap (fun i j => O j i) y

theorem rot_apply (O : M3) (y : V) (i : Fin 3) : rot O y i = ∑ j, O j i * y j := rfl

theorem inner_rot (O : M3) (hO : O * Oᵀ = 1) (x y : V) : (inner ℝ (rot O x) (rot O y) : ℝ) = inner ℝ x y := by
  have h : ∀ j k, ∑ i, O j i * O k i = if j = k then 1 else 0 := fun j k => by
    have := congrFun (congrFun hO j) k
    rwa [mul_apply, one_apply] at this
  rw [IcoGraph.inner_coord, IcoGraph.inner_coord]
  calc ∑ i, rot O x i * rot O y i = ∑ i, ∑ j, ∑ k, x j * y k * (O j i * O k i) := by
        refine sum_congr rfl fun i _ => ?_
        rw [rot_apply, rot_apply, sum_mul_sum]
        exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ring
    _ = ∑ j, ∑ k, x j * y k * ∑ i, O j i * O k i := by
        rw [sum_comm]
        refine sum_congr rfl fun j _ => ?_
        rw [sum_comm]
        exact sum_congr rfl fun k _ => (mul_sum _ _ _).symm
    _ = ∑ j, x j * y j := by simp [h]

theorem norm_rot (O : M3) (hO : O * Oᵀ = 1) (x : V) (hx : ‖x‖ = 1) : ‖rot O x‖ = 1 := by
  have h : ‖rot O x‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq, inner_rot O hO, real_inner_self_eq_norm_sq, hx, one_pow]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h

theorem Xm_rot (O : M3) (s : Fin 12 → V) (i j : Fin 3) :
    Xm (fun v => rot O (s v)) i j = (Oᵀ * of (Xm s)) i j := by
  simp only [Xm, rot_apply, mul_apply, transpose_apply, of_apply]
  simp only [sum_mul, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun k _ => sum_congr rfl fun v _ => by ring

theorem ez_apply (j : Fin 3) : ez j = if j = 2 then 1 else 0 := by simp [ez]

theorem gauge : GaugeStmt := by
  intro a b R g d s hs h0 ha hab hd0 hd hR0 hR h
  obtain ⟨Y, hY⟩ : ∃ Y : M3, Y = diagonal ![a, a, a + b] := ⟨_, rfl⟩
  have hYt : Yᵀ = Y := by rw [hY, diagonal_transpose]
  have hYg : (Y - g • (1 : M3)).PosSemidef := by
    have : Y - g • (1 : M3) = diagonal ![a - g, a - g, a + b - g] := by
      rw [hY]; ext i j; fin_cases i <;> fin_cases j <;> simp
    rw [this]
    refine Matrix.PosSemidef.diagonal fun i => ?_
    fin_cases i
    · exact sub_nonneg.mpr ha
    · exact sub_nonneg.mpr ha
    · exact sub_nonneg.mpr hab
  obtain ⟨S, hS, hSS⟩ := exists_sqrt (of (Xm s) * (of (Xm s))ᵀ) (posSemidef_self_mul_conjTranspose _)
  have hSt : Sᵀ = S := hS.isHermitian
  have hSY : fr (S - Y) ≤ d ^ 2 := by
    refine sqrt_near S Y g R d hS hYg hYt h0 hd0 hd hR0 hR (le_trans (le_of_eq ?_) h)
    refine sum_congr rfl fun i _ => sum_congr rfl fun k _ => ?_
    congr 1
    rw [Matrix.sub_apply, hSS]
    congr 1
    rw [hY, diagonal_mul_diagonal]
    fin_cases i <;> fin_cases k <;> simp [Tsq, pow_two]
  -- `S` is invertible because it is close to `Y >= g`
  have hdet : S.det ≠ 0 := by
    intro hc
    obtain ⟨v, hv, hv0⟩ := exists_mulVec_eq_zero_iff.mpr hc
    have h1 := apply_sq_le (S - Y) v
    have h2 : ∀ i, ∑ j, (S - Y) i j * v j = -(![a, a, a + b] i * v i) := fun i => by
      have h3 : ((S - Y) *ᵥ v) i = -(![a, a, a + b] i * v i) := by
        rw [sub_mulVec, hv0, hY, Pi.sub_apply, mulVec_diagonal, Pi.zero_apply, zero_sub]
      exact h3
    simp only [h2] at h1
    have h4 : 0 < ∑ j, v j ^ 2 := by
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
      exact sum_pos' (fun _ _ => sq_nonneg _) ⟨i, mem_univ i, sq_pos_iff.mpr hi⟩
    have h5 : g ^ 2 * ∑ j, v j ^ 2 ≤ ∑ i, (-(![a, a, a + b] i * v i)) ^ 2 := by
      rw [mul_sum]
      refine sum_le_sum fun i _ => ?_
      rw [neg_sq, mul_pow]
      refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0.le ?_ 2) (sq_nonneg _)
      fin_cases i
      · exact ha
      · exact ha
      · exact hab
    have h6 : fr (S - Y) * ∑ j, v j ^ 2 ≤ d ^ 2 * ∑ j, v j ^ 2 := mul_le_mul_of_nonneg_right hSY h4.le
    have h7 : g ^ 2 ≤ d ^ 2 := le_of_mul_le_mul_right (h5.trans (h1.trans h6)) h4
    exact absurd h7 (not_le.mpr (pow_lt_pow_left₀ hd hd0 two_ne_zero))
  have hu : IsUnit S.det := isUnit_iff_ne_zero.mpr hdet
  obtain ⟨O, hO⟩ : ∃ O : M3, O = S⁻¹ * of (Xm s) := ⟨_, rfl⟩
  have hSO : S * O = of (Xm s) := by rw [hO, ← Matrix.mul_assoc, mul_nonsing_inv S hu, Matrix.one_mul]
  have hOO : O * Oᵀ = 1 := by
    have : O * Oᵀ = S⁻¹ * (of (Xm s) * (of (Xm s))ᵀ) * S⁻¹ := by
      rw [hO, transpose_mul, transpose_nonsing_inv, hSt]; simp only [Matrix.mul_assoc]
    rw [this, ← hSS, ← Matrix.mul_assoc, nonsing_inv_mul S hu, Matrix.one_mul, mul_nonsing_inv S hu]
  have hOO' : Oᵀ * O = 1 := mul_eq_one_comm.mp hOO
  have hX : ∀ i j, Xm (fun v => rot O (s v)) i j = (Oᵀ * S * O) i j := fun i j => by
    rw [Xm_rot, ← hSO, Matrix.mul_assoc]
  refine ⟨fun v => rot O (s v), rot O ez, fun v => norm_rot O hOO _ (hs v), norm_rot O hOO _ IcoGraph.ez_norm, ?_, ?_, ?_, ?_⟩
  · simp only [energy, inner_rot O hOO, zero_mul]
  · simp only [mag, inner_rot O hOO]
  · intro i j
    have h1 : (Oᵀ * S * O)ᵀ = Oᵀ * S * O := by
      rw [transpose_mul, transpose_mul, transpose_transpose, hSt, Matrix.mul_assoc]
    rw [hX, hX, ← transpose_apply (Oᵀ * S * O), h1]
  · have h1 : ∀ i j, (Oᵀ * Y * O) i j = (if i = j then a else 0) + b * (rot O ez i * rot O ez j) := fun i j => by
      have h2 : ∑ k, O k i * O k j = if i = j then 1 else 0 := by
        have := congrFun (congrFun hOO' i) j
        rwa [mul_apply, one_apply] at this
      have h3 : ∀ i, rot O ez i = O 2 i := fun i => by simp [rot_apply, ez_apply]
      have h4 : (if i = j then a else 0) = a * (if i = j then 1 else 0) := by simp
      rw [h3, h3, h4, ← h2, hY, mul_apply]
      simp only [mul_diagonal, transpose_apply, Fin.sum_univ_three]
      simp
      ring
    have h5 : fr (Oᵀ * (S - Y) * O) = fr (S - Y) := by
      rw [fr_tr, fr_tr, transpose_mul, transpose_mul, transpose_transpose]
      rw [show Oᵀ * ((S - Y)ᵀ * O) * (Oᵀ * (S - Y) * O) = Oᵀ * ((S - Y)ᵀ * (O * Oᵀ) * (S - Y) * O) by
        simp only [Matrix.mul_assoc]]
      rw [hOO, Matrix.mul_one, trace_mul_comm, Matrix.mul_assoc, hOO, Matrix.mul_one]
    refine le_trans (le_of_eq ?_) (h5.le.trans hSY)
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [hX, ← h1, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_apply]

/-! ### Sums over the vertices -/

theorem inner3 (x y : V) : (inner ℝ x y : ℝ) = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  rw [IcoGraph.inner_coord, Fin.sum_univ_three]

theorem sum12 (f : Fin 12 → ℝ) : ∑ i, f i =
    f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 := by
  simp only [Fin.sum_univ_castSucc, Fin.sum_univ_zero, zero_add]
  rfl

theorem fb_sq : fb ^ 2 = fb + 1 := by
  unfold fb
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]

theorem len2 : lenS⁻¹ ^ 2 * (1 + fb ^ 2) = 1 := by
  have h : (0 : ℝ) < 1 + fb ^ 2 := by positivity
  rw [inv_pow, lenS, Real.sq_sqrt h.le, inv_mul_cancel₀ h.ne']

/-- Products of a star vector with a fixed vector, vertex by vertex. -/
theorem nv_inner (a : V) : (fun v => (inner ℝ (nv v) a : ℝ)) = fun v => lenS⁻¹ *
    (![a 1 + fb * a 2, a 1 - fb * a 2, -a 1 + fb * a 2, -a 1 - fb * a 2, a 0 + fb * a 1, a 0 - fb * a 1,
      -a 0 + fb * a 1, -a 0 - fb * a 1, fb * a 0 + a 2, fb * a 0 - a 2, -(fb * a 0) + a 2, -(fb * a 0) - a 2] : Fin 12 → ℝ) v := by
  funext v
  rw [nv, real_inner_smul_left, inner3]
  congr 1
  fin_cases v <;> simp [star0] <;> ring

theorem nv_norm (v : Fin 12) : ‖nv v‖ = 1 := by
  have h : ‖nv v‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner3, ← len2]
    fin_cases v <;> simp [nv, star0] <;> ring
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h

theorem m2 (a b : V) : ∑ v, (inner ℝ (nv v) a * inner ℝ (nv v) b : ℝ) = 4 * inner ℝ a b := by
  have h := fun a v => congrFun (nv_inner a) v
  simp only [h, sum12, inner3, Matrix.cons_val]
  linear_combination 4 * (a 0 * b 0 + a 1 * b 1 + a 2 * b 2) * len2

theorem m4 (a b c d : V) : ∑ v, (inner ℝ (nv v) a * inner ℝ (nv v) b * (inner ℝ (nv v) c * inner ℝ (nv v) d) : ℝ) =
    4 / 5 * (inner ℝ a b * inner ℝ c d + inner ℝ a c * inner ℝ b d + inner ℝ a d * inner ℝ b c) := by
  have h := fun a v => congrFun (nv_inner a) v
  have h4 : lenS⁻¹ ^ 4 * fb ^ 2 = 1 / 5 := by
    linear_combination (lenS⁻¹ ^ 2 * (1 + fb ^ 2) + 1) / 5 * len2 - lenS⁻¹ ^ 4 * (fb ^ 2 + fb + 1 + 1 - 3) / 5 * fb_sq
  have h5 : lenS⁻¹ ^ 4 * (1 + fb ^ 4) = 3 / 5 := by
    linear_combination (lenS⁻¹ ^ 2 * (1 + fb ^ 2) + 1) * len2 - 2 * h4
  simp only [h, sum12, inner3, Matrix.cons_val]
  linear_combination 4 * (a 0 * b 0 * (c 0 * d 0) + a 1 * b 1 * (c 1 * d 1) + a 2 * b 2 * (c 2 * d 2)) * h5
    + 4 * ((a 0 * b 0 + a 1 * b 1 + a 2 * b 2) * (c 0 * d 0 + c 1 * d 1 + c 2 * d 2)
      + (a 0 * c 0 + a 1 * c 1 + a 2 * c 2) * (b 0 * d 0 + b 1 * d 1 + b 2 * d 2)
      + (a 0 * d 0 + a 1 * d 1 + a 2 * d 2) * (b 0 * c 0 + b 1 * c 1 + b 2 * c 2)
      - 3 * (a 0 * b 0 * (c 0 * d 0) + a 1 * b 1 * (c 1 * d 1) + a 2 * b 2 * (c 2 * d 2))) * h4

/-! ### Quadratic forms of a symmetric matrix `D` at the star vectors -/

/-- The square of the traceless part of a symmetric matrix on the plane orthogonal to the unit vector `e`; `g = D e`. -/
theorem plane_sq (a b c d f k x y z p q r : ℝ) (he : x * x + y * y + z * z = 1) (h0 : p = a * x + b * y + c * z)
    (h1 : q = b * x + d * y + f * z) (h2 : r = c * x + f * y + k * z) :
    0 ≤ a ^ 2 + d ^ 2 + k ^ 2 + 2 * (b ^ 2 + c ^ 2 + f ^ 2) - 2 * (p * p + q * q + r * r) + (x * p + y * q + z * r) ^ 2
      - (a + d + k - (x * p + y * q + z * r)) ^ 2 / 2 := by
  obtain ⟨n, hn⟩ : ∃ n : ℝ, n = x * p + y * q + z * r := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = (a + d + k - n) / 2 := ⟨_, rfl⟩
  have key : (a - 2 * x * p + (n + m) * x ^ 2 - m) ^ 2 + (d - 2 * y * q + (n + m) * y ^ 2 - m) ^ 2
      + (k - 2 * z * r + (n + m) * z ^ 2 - m) ^ 2 + 2 * (b - x * q - p * y + (n + m) * (x * y)) ^ 2
      + 2 * (c - x * r - p * z + (n + m) * (x * z)) ^ 2 + 2 * (f - y * r - q * z + (n + m) * (y * z)) ^ 2 =
      a ^ 2 + d ^ 2 + k ^ 2 + 2 * (b ^ 2 + c ^ 2 + f ^ 2) - 2 * (p * p + q * q + r * r) + n ^ 2 - (a + d + k - n) ^ 2 / 2 := by
    have hk : a + d + k = 2 * m + n := by rw [hm]; ring
    linear_combination (4 * p - 2 * (n + m) * x) * h0 + (4 * q - 2 * (n + m) * y) * h1 + (4 * r - 2 * (n + m) * z) * h2
      + (2 * (p * p + q * q + r * r) - 4 * (n + m) * (x * p + y * q + z * r) - 2 * (n + m) * m
        + (n + m) ^ 2 * (x * x + y * y + z * z + 1)) * he
      - (2 * (x * p + y * q + z * r) + 2 * m) * hn + (a + d + k - n - 2 * m) / 2 * hk
  rw [← hn, ← key]
  positivity

theorem form_nonpos (A B C x y : ℝ) (hA : A ≤ 0) (hC : C ≤ 0) (h : B ^ 2 ≤ C * A) : A * x ^ 2 - 2 * B * (x * y) + C * y ^ 2 ≤ 0 := by
  rcases hA.lt_or_eq with h1 | h1
  · by_contra hc
    push Not at hc
    nlinarith [mul_neg_of_neg_of_pos h1 hc, sq_nonneg (A * x - B * y), mul_nonneg (sub_nonneg.mpr h) (sq_nonneg y)]
  · subst h1
    have hB : B = 0 := pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm (by linarith) (sq_nonneg B))
    subst hB
    nlinarith [mul_nonneg (neg_nonneg.mpr hC) (sq_nonneg y)]

noncomputable def bas (i : Fin 3) : V := EuclideanSpace.single i 1

theorem bas_apply (i j : Fin 3) : bas i j = if j = i then 1 else 0 := by simp [bas]

theorem bas_inner (y : V) (i : Fin 3) : (inner ℝ y (bas i) : ℝ) = y i := by
  simp [bas, EuclideanSpace.inner_single_right]

section
variable (D : Fin 3 → Fin 3 → ℝ)

/-- Row `i` of a matrix as a vector. -/
noncomputable def row (i : Fin 3) : V := WithLp.toLp 2 (D i)

theorem row_apply (i j : Fin 3) : row D i j = D i j := rfl

theorem ap_apply (y : V) (i : Fin 3) : ap D y i = inner ℝ y (row D i) := by
  rw [IcoGraph.inner_coord]
  change ∑ j, D i j * y j = ∑ j, y j * D i j
  exact sum_congr rfl fun j _ => mul_comm _ _

theorem ap3 (y : V) (i : Fin 3) : ap D y i = D i 0 * y 0 + D i 1 * y 1 + D i 2 * y 2 := by
  change ∑ j, D i j * y j = _
  rw [Fin.sum_univ_three]

theorem s5 : ∑ v, (inner ℝ (ap D (nv v)) (ap D (nv v)) : ℝ) = 4 * ∑ i, ∑ j, D i j ^ 2 := by
  simp only [IcoGraph.inner_coord (ap D (nv _)), ap_apply, Fin.sum_univ_three, sum_add_distrib, m2]
  simp only [inner3, row_apply]
  ring

theorem s7 (e : V) : ∑ v, (inner ℝ (nv v) e ^ 2 * inner ℝ (ap D (nv v)) (ap D (nv v)) : ℝ) =
    4 / 5 * (inner ℝ e e * ∑ i, ∑ j, D i j ^ 2 + 2 * inner ℝ (ap D e) (ap D e)) := by
  simp only [IcoGraph.inner_coord (ap D (nv _)), ap_apply, Fin.sum_univ_three, pow_two, mul_add, sum_add_distrib, m4]
  simp only [inner3, row_apply, ap3]
  ring

theorem ap_symm (hD : ∀ i j, D i j = D j i) (x y : V) :
    (inner ℝ x (ap D y) : ℝ) = inner ℝ y (ap D x) := by
  simp only [inner3, ap3]
  rw [hD 1 0, hD 2 0, hD 2 1]
  ring

theorem s1 (hD : ∀ i j, D i j = D j i) :
    ∑ v, (inner ℝ (nv v) (ap D (nv v)) : ℝ) ^ 2 = 4 / 5 * ((∑ i, D i i) ^ 2 + 2 * ∑ i, ∑ j, D i j ^ 2) := by
  have p : ∀ v, (inner ℝ (nv v) (ap D (nv v)) : ℝ) ^ 2 = ∑ i, ∑ k, (inner ℝ (nv v) (bas i) * inner ℝ (nv v) (row D i) *
      (inner ℝ (nv v) (bas k) * inner ℝ (nv v) (row D k)) : ℝ) := fun v => by
    rw [IcoGraph.inner_coord, pow_two, sum_mul_sum]
    simp only [ap_apply, bas_inner]
  simp only [p, Fin.sum_univ_three, sum_add_distrib, m4]
  simp only [inner3, row_apply, bas_apply]
  simp
  rw [hD 1 0, hD 2 0, hD 2 1]
  ring

theorem s2 (hD : ∀ i j, D i j = D j i) (e : V) :
    ∑ v, (inner ℝ (nv v) e * inner ℝ (nv v) (ap D (nv v)) * inner ℝ e (ap D (nv v)) : ℝ) =
      4 / 5 * ((∑ i, D i i) * inner ℝ e (ap D e) + 2 * inner ℝ (ap D e) (ap D e)) := by
  have p : ∀ v, (inner ℝ (nv v) e * inner ℝ (nv v) (ap D (nv v)) * inner ℝ e (ap D (nv v)) : ℝ) =
      ∑ i, (inner ℝ (nv v) e * inner ℝ (nv v) (ap D e) * (inner ℝ (nv v) (bas i) * inner ℝ (nv v) (row D i)) : ℝ) := fun v => by
    rw [ap_symm D hD e, IcoGraph.inner_coord (nv v) (ap D (nv v)), ← mul_sum]
    simp only [ap_apply, bas_inner]
    ring
  simp only [p, Fin.sum_univ_three, sum_add_distrib, m4]
  simp only [inner3, ap3, row_apply, bas_apply]
  simp
  rw [hD 1 0, hD 2 0, hD 2 1]
  ring

/-- The global terms of `Fsum` (without the first one) summed over the six axes: `T` the trace of `D`, `q` the sum of the squares of its
entries, `n = <e, D e>` and `G = |D e|^2`. -/
noncomputable def Qg (U : Fin 10 → ℝ) (T q n G : ℝ) : ℝ :=
  U 1 * (2 / 5 * (T ^ 2 + 2 * q)) + U 2 * (2 / 5 * (T * n + 2 * G)) + U 3 * (2 / 5 * (G + 2 * n ^ 2)) + U 4 * (2 * G)
    + U 5 * (2 * q) + U 6 * (6 * G) + U 7 * (2 / 5 * (q + 2 * G)) + U 8 * (2 * G) + U 9 * (2 * G)

/-- The global terms summed over the twelve vertices. -/
theorem sumF (hD : ∀ i j, D i j = D j i) (U : Fin 10 → ℝ) (e : V) (he : (inner ℝ e e : ℝ) = 1) (dp : Fin 12 → V) :
    ∑ v, Fsum U (nv v) e (dp v) (ap D (nv v)) (ap D e) = 2 * U 0 * inner ℝ (ap D e) (∑ v, dp v)
      + 2 * Qg U (∑ i, D i i) (∑ i, ∑ j, D i j ^ 2) (inner ℝ e (ap D e)) (inner ℝ (ap D e) (ap D e)) := by
  have h0 : ∑ v, (inner ℝ (ap D e) (dp v) : ℝ) = inner ℝ (ap D e) (∑ v, dp v) := (inner_sum _ _ _).symm
  have h3 : ∑ v, (inner ℝ (nv v) e ^ 2 * inner ℝ e (ap D (nv v)) ^ 2 : ℝ) =
      4 / 5 * (inner ℝ (ap D e) (ap D e) + 2 * inner ℝ e (ap D e) ^ 2) := by
    simp only [ap_symm D hD e (nv _), pow_two, m4, he]
    ring
  have h4 : ∑ v, (inner ℝ e (ap D (nv v)) ^ 2 : ℝ) = 4 * inner ℝ (ap D e) (ap D e) := by
    simp only [ap_symm D hD e (nv _), pow_two, m2]
  have h6 : ∑ _v : Fin 12, (inner ℝ (ap D e) (ap D e) : ℝ) = 12 * inner ℝ (ap D e) (ap D e) := by
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  have h8 : ∑ v, (inner ℝ (nv v) e * inner ℝ (ap D (nv v)) (ap D e) : ℝ) = 4 * inner ℝ (ap D e) (ap D e) := by
    simp only [real_inner_comm (ap D e) (ap D (nv _)), ap_symm D hD (ap D e) (nv _), m2]
    rw [ap_symm D hD]
  have h9 : ∑ v, (inner ℝ (nv v) e ^ 2 * inner ℝ (ap D e) (ap D e) : ℝ) = 4 * inner ℝ (ap D e) (ap D e) := by
    rw [← sum_mul]
    simp only [pow_two, m2, he, mul_one]
  simp only [Fsum, sum_add_distrib, ← mul_sum, h0, s1 D hD, s2 D hD, h3, h4, s5, h6, s7, h8, h9, he, one_mul, Qg]
  ring

/-- `Glob` makes the global terms, completed by the square of the symmetric deviation, nonpositive. -/
theorem glob_le (hD : ∀ i j, D i j = D j i) (U : Fin 10 → ℝ) (hU : Glob U) (e : V) (he : (inner ℝ e e : ℝ) = 1) :
    Qg U (∑ i, D i i) (∑ i, ∑ j, D i j ^ 2) (inner ℝ e (ap D e)) (inner ℝ (ap D e) (ap D e))
      + U 0 ^ 2 * inner ℝ (ap D e) (ap D e) ≤ 0 := by
  have hq : 0 ≤ ∑ i, ∑ j, D i j ^ 2 - 2 * inner ℝ (ap D e) (ap D e) + inner ℝ e (ap D e) ^ 2
      - (∑ i, D i i - inner ℝ e (ap D e)) ^ 2 / 2 := by
    refine (plane_sq (D 0 0) (D 0 1) (D 0 2) (D 1 1) (D 1 2) (D 2 2) (e 0) (e 1) (e 2) (ap D e 0) (ap D e 1) (ap D e 2)
      (by rw [← inner3, he]) (ap3 _ _ _) (by rw [ap3, hD 1 0]) (by rw [ap3, hD 2 0, hD 2 1])).trans (le_of_eq ?_)
    simp only [Fin.sum_univ_three, inner3]
    rw [hD 1 0, hD 2 0, hD 2 1]
    ring
  have hg : inner ℝ e (ap D e) ^ 2 ≤ inner ℝ (ap D e) (ap D e) := by
    have h1 := real_inner_mul_inner_self_le e (ap D e)
    rwa [he, one_mul, ← pow_two] at h1
  obtain ⟨c1, c2, c3, c4, c5⟩ := hU
  have h1 := mul_nonpos_of_nonpos_of_nonneg c1 hq
  have h2 := mul_nonpos_of_nonpos_of_nonneg c2 (sub_nonneg.mpr hg)
  have h3 := form_nonpos _ _ _ (∑ i, D i i) (inner ℝ e (ap D e)) c4 c3 c5
  refine le_trans (le_of_eq ?_) (add_nonpos (add_nonpos h1 h2) h3)
  rw [Qg]
  ring

end

/-! ### Parity: `(n, dm, x)` and `(-n, -dm, -x)` describe the same axis -/

theorem Tax_neg (h : ℝ) (z : Fin 12 → ℝ) (n e dp dm x : V) : Tax h z (-n) e dp (-dm) (-x) = Tax h z n e dp dm x := by
  simp only [Tax, Cc, Wf, gpn, gpe, gmn, gme, lp, lm, inner_neg_left, inner_neg_right, inner_add_left, inner_sub_left,
    inner_sub_right, real_inner_smul_left]
  ring

theorem K1_neg (h : ℝ) (z : Fin 12 → ℝ) (n e dp dm : V) : K1 h z (-n) e dp (-dm) = K1 h z n e dp dm := by
  simp only [K1, ph, mh, pn, pe, mn, me, Wf, vE, inner_neg_left, inner_neg_right, inner_add_left, real_inner_smul_left]
  ring

theorem K2_neg (h : ℝ) (z : Fin 12 → ℝ) (n e dp dm : V) : K2 h z (-n) e dp (-dm) = -K2 h z n e dp dm := by
  simp only [K2, ph, mh, pn, pe, mn, me, Wf, vO, inner_neg_left, inner_neg_right, inner_add_left, real_inner_smul_left]
  ring

theorem Fsum_neg (U : Fin 10 → ℝ) (n e dp x g : V) : Fsum U (-n) e dp (-x) g = Fsum U n e dp x g := by
  simp only [Fsum, inner_neg_left, inner_neg_right]
  ring

/-! ### The local minimum -/

theorem norm_ap_le (D : Fin 3 → Fin 3 → ℝ) (d : ℝ) (hd : 0 ≤ d) (hD : ∑ i, ∑ j, D i j ^ 2 ≤ d ^ 2) (y : V) (hy : ‖y‖ = 1) :
    ‖ap D y‖ ≤ d := by
  refine (sq_le_sq₀ (norm_nonneg _) hd).mp ?_
  have h1 := apply_sq_le D y
  rw [← EuclideanSpace.real_norm_sq_eq, hy, one_pow, mul_one] at h1
  rw [EuclideanSpace.real_norm_sq_eq]
  exact h1.trans hD

theorem del_nonneg : ∀ j < 13, 0 ≤ del j := by
  intro j hj
  unfold del
  refine div_nonneg (Int.cast_nonneg ?_) (by norm_num)
  revert j
  decide

theorem localmin (hI : IdentStmt) (hDom : DomStmt) : LocalMinStmt := by
  intro j t z e s hj ht hz hN he hs hX hDe hE
  obtain ⟨U, hU, hdom⟩ := hDom j hj
  obtain ⟨k1, k2, hid, hmag⟩ := hI (hh j t) z e s hz he hs hX
  have he1 : (inner ℝ e e : ℝ) = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  have hD : ∀ i k, De (hh j t) z e s i k = De (hh j t) z e s k i := fun i k => by
    simp only [De, hX i k, eq_comm (a := i), mul_comm (e i)]
  have hP : ∑ v, dpv (hh j t) z e s v = (2 : ℝ) • dPs (hh j t) z e s := by rw [dPs, smul_smul]; norm_num
  generalize dpv (hh j t) z e s = p at *
  generalize dmv (hh j t) z e s = m at *
  generalize De (hh j t) z e s = D at *
  generalize dPs (hh j t) z e s = P at *
  have hv : ∀ v, 1 / 1024 * inner ℝ (p v) (p v) ≤
      Tax (hh j t) z (nv v) e (p v) (m v) (ap D (nv v)) + Fsum U (nv v) e (p v) (ap D (nv v)) (ap D e) := fun v => by
    have hx := norm_ap_le D _ (del_nonneg j hj) hDe (nv v) (nv_norm v)
    rcases le_total 0 (inner ℝ (nv v) e : ℝ) with hc | hc
    · exact hdom t z _ e _ _ _ _ ht hN (nv_norm v) he hc (ap_symm D hD _ _) hx (k1 v) (k2 v)
    · have h1 := hdom t z (-nv v) e (p v) (-m v) (-ap D (nv v)) (ap D e) ht hN (by rw [norm_neg, nv_norm]) he
        (by rw [inner_neg_left]; linarith) (by rw [inner_neg_left, inner_neg_right, ap_symm D hD]) (by rwa [norm_neg])
        (by rw [K1_neg, k1]) (by rw [K2_neg, k2, neg_zero])
      rwa [Tax_neg, Fsum_neg] at h1
  have hsum := sum_le_sum fun v (_ : v ∈ univ) => hv v
  rw [sum_add_distrib, sumF D hD U e he1, ← mul_sum, hP, real_inner_smul_right] at hsum
  have hglob := glob_le D hD U hU e he1
  have hsq : 0 ≤ (inner ℝ (P - U 0 • ap D e) (P - U 0 • ap D e) : ℝ) := real_inner_self_nonneg
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, real_inner_comm (ap D e) P] at hsq
  have hzero : ∑ v, (inner ℝ (p v) (p v) : ℝ) ≤ 0 := by linarith
  have hall : ∀ v, p v = 0 := fun v => inner_self_eq_zero.mp
    ((sum_eq_zero_iff_of_nonneg fun v _ => real_inner_self_nonneg (x := p v)).mp
      (le_antisymm hzero (sum_nonneg fun _ _ => real_inner_self_nonneg)) v (mem_univ v))
  have hP0 : P = 0 := by
    rw [sum_eq_zero fun v _ => hall v] at hP
    exact (smul_eq_zero_iff_right two_ne_zero).mp hP.symm
  rw [hmag, hP0, inner_zero_left, mul_zero, add_zero]

/-! ### Assembly -/

theorem energy_field (h : ℝ) (s : Fin 12 → V) : energy h s = energy 0 s - h * mag s ez := by
  simp only [energy, mag, zero_mul, sub_zero]

/-- A ground state in a positive field has nonnegative magnetisation: compare it with the reversed state. -/
theorem mag_nonneg (h : ℝ) (h0 : 0 < h) (s : Fin 12 → V) (hs : ∀ v, ‖s v‖ = 1)
    (hmin : ∀ u : Fin 12 → V, (∀ v, ‖u v‖ = 1) → energy h s ≤ energy h u) : 0 ≤ mag s ez := by
  have h1 := hmin (fun v => -s v) fun v => by rw [norm_neg, hs]
  have h2 : energy 0 (fun v => -s v) = energy 0 s := by simp only [energy, inner_neg_neg, zero_mul]
  have h3 : mag (fun v => -s v) ez = -mag s ez := by simp only [mag, inner_neg_left, sum_neg_distrib]
  rw [energy_field h s, energy_field h, h2, h3] at h1
  by_contra hc
  push Not at hc
  linarith [mul_neg_of_pos_of_neg h0 hc]

def lo (j : ℕ) : ℤ := (cellL.getD j (0, 0)).1
def hi (j : ℕ) : ℤ := (cellL.getD j (0, 0)).2

/-- The field cells cover `[0, 2.945]`. -/
theorem exists_cell (h : ℝ) (h0 : 0 ≤ h) (h1 : h ≤ 2.945) : ∃ (j : ℕ) (t : ℝ), j < 13 ∧ |t| ≤ 1 ∧ hh j t = h := by
  by_contra hc
  have H : ∀ j < 13, (lo j : ℝ) ≤ 10000 * h → (hi j : ℝ) < 10000 * h := fun j hj h2 => by
    have hab : ∀ j < 13, lo j < hi j := by decide
    have hd := sub_pos.mpr (Int.cast_lt (R := ℝ).mpr (hab j hj))
    by_contra h3
    push Not at h3
    refine hc ⟨j, (20000 * h - (lo j + hi j)) / (hi j - lo j), hj, ?_, ?_⟩
    · rw [abs_div, abs_of_pos hd, div_le_one hd, abs_le]
      constructor <;> linarith
    · change (((lo j + hi j : ℤ) : ℝ) + ((hi j - lo j : ℤ) : ℝ) * _) / 20000 = h
      rw [Int.cast_add, Int.cast_sub, mul_div_cancel₀ _ hd.ne']
      ring
  have K : ∀ j < 13, (hi j : ℝ) < 10000 * h := fun j => by
    induction j with
    | zero => exact fun hj => H 0 hj (by rw [show lo 0 = 0 from rfl, Int.cast_zero]; linarith)
    | succ j ih =>
      have e : ∀ j < 12, lo (j + 1) = hi j := by decide
      exact fun hj => H _ hj (by rw [e j (by omega)]; exact (ih (by omega)).le)
  have h3 : ((29450 : ℤ) : ℝ) < 10000 * h := K 12 (by norm_num)
  norm_num at h1 h3
  linarith

/-- At a positive field all ground states of magnetisation below 4.80 have one magnetisation. -/
theorem low_value (hB : BranchStmt) (hI : IdentStmt) (hT : TrialStmt) (hD : DomStmt) (hL : LocStmt) (hH : HighStmt)
    (w1 : win1.Holds) (w2 : win2.Holds) (w3 : win3.Holds) (h : ℝ) (h0 : 0 < h) :
    ∃ m : ℝ, ∀ s : Fin 12 → V, (∀ v, ‖s v‖ = 1) → (∀ u : Fin 12 → V, (∀ v, ‖u v‖ = 1) → energy h s ≤ energy h u) →
      mag s ez < 4.80 → mag s ez = m := by
  rcases le_total 2.945 h with hh1 | hh1
  · refine ⟨0, fun s hs hmin hM => ?_⟩
    obtain ⟨u, hu, hlt⟩ := hH w1 w2 w3 h s hh1 hs (mag_nonneg h h0 s hs hmin) hM
    exact absurd (hmin u hu) (not_le.mpr hlt)
  · obtain ⟨j, t, hj, ht, hjt⟩ := exists_cell h h0.le hh1
    obtain ⟨z, hz, hN⟩ := hB j t hj ht
    obtain ⟨u, hu, hE⟩ := hT (hh j t) z hz
    refine ⟨2 * pi3 (hh j t) z, fun s hs hmin hM => ?_⟩
    have hle : energy (hh j t) s ≤ E3 (hh j t) z := by
      rw [← hE, hjt]
      exact hmin u hu
    obtain ⟨R, g, hg, ha, hab, hd, hR0, hR, hG⟩ := hL w1 w2 w3 j t z s hj ht hN hs (mag_nonneg h h0 s hs hmin) hM hle
    obtain ⟨s', e, hs', he, hen, hmag, hX, hDe⟩ :=
      gauge _ _ R g (del j) s hs hg ha hab (del_nonneg j hj) hd hR0 hR hG
    rw [← hmag]
    refine localmin hI hD j t z e s' hj ht hz hN he hs' hX hDe ?_
    rw [En, hen, hmag, ← energy_field]
    exact hle

/-- The low branch statement from the parts. -/
theorem final (hB : LowB.BranchStmt) (hI : LowB.IdentStmt) (hT : LowB.TrialStmt) (hD : LowB.DomStmt) (hL : LowB.LocStmt)
    (hH : LowB.HighStmt) (w1 : LowB.win1.Holds) (w2 : LowB.win2.Holds) (w3 : LowB.win3.Holds) :
    OMA.R_heisenberg_icosahedron_single_metamagnetic_transition_R1_H2_R1.H3 := by
  intro h s t h0 hs ht ms mt us ut
  obtain ⟨m, hm⟩ := low_value hB hI hT hD hL hH w1 w2 w3 h h0
  exact (hm s hs ms us).trans (hm t ht mt ut).symm

end LowB.Glue

theorem OMA.solution : OMA.R_heisenberg_icosahedron_single_metamagnetic_transition_R1_H2_R1.H3 :=
  LowB.Glue.final LowB.Branch.branch LowB.Ident.ident LowB.Ident.trial LowB.Dom.dom LowB.Loc.loc LowB.Loc.high LowB.Win.holds1 LowB.Win.holds2 LowB.Win.holds3
