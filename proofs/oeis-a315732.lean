import OMAStatements.S_oeis_a315732
import Mathlib

/-!
Proof of the conjectured recurrence and generating function for A315732.

Method: an explicit distance certificate. Every vertex outside the origin cell lies on one of the
rays through the vertices of the growth polygon or in one of the cones between them (split into a
finite corner, two boundary strips and an interior), and is written as base + k T + j U with a base
from a finite list. The certificate gives the distance of each code as v + lT k + lU j, with step
costs lT, lU read off the growth polygon in each region. A Boolean
checker, evaluated by the kernel, verifies that every neighbour of a coded vertex has a code of
value at most one more, that every coded vertex other than the base vertex has a neighbour of value
exactly one less, and that codes are injective. So the ball of radius n is the image of the codes
of value at most n, and the coordination sequence is a sum of explicit quasi-linear counts, which
satisfies both conjectures. The certificate data was produced by a script.
-/

namespace GalCert

/-- A target code given by affine forms in two free variables `k1 j1`. -/
structure Tgt where
  r : ℕ
  b : ℕ
  ka : ℕ
  kb : ℕ
  kc : ℕ
  ja : ℕ
  jb : ℕ
  jc : ℕ
  e : ℕ

def Tgt.dflt : Tgt := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩

/-- A rule: `s b e` is a target in the same region at base `b` (offsets derived by the checker),
`f t` an explicit target. -/
inductive Rule where
  | s (b e : ℕ)
  | f (t : Tgt)

structure Base (m : ℕ) where
  x : ℤ
  y : ℤ
  i : Fin m
  v : ℕ
  out : List (List Rule)
  pred : List Rule

structure Region (m : ℕ) where
  kind : ℕ
  Tx : ℤ
  Ty : ℤ
  Ux : ℤ
  Uy : ℤ
  tests : List (ℤ × ℤ × ℤ)
  px : ℤ
  py : ℤ
  pc : ℤ
  pM : ℤ
  qx : ℤ
  qy : ℤ
  qc : ℤ
  qM : ℤ
  lT : ℕ
  lU : ℕ
  al : ℕ
  be : ℕ
  bases : List (Base m)

structure Cfg (m : ℕ) where
  adj : Fin m → List (ℤ × ℤ × Fin m)
  x0 : ℤ × ℤ × Fin m
  L : ℕ
  regs : List (Region m)
  certs : List (List (List (Bool × ℕ × ℕ)))
  r0 : ℕ
  b0 : ℕ

variable {m : ℕ} [NeZero m]

def Base.dflt : Base m := ⟨0, 0, 0, 0, [], []⟩
def Region.dflt : Region m := ⟨0, 0, 0, 0, 0, [], 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, []⟩
def edflt : ℤ × ℤ × Fin m := (0, 0, 0)

def nbrs (adj : Fin m → List (ℤ × ℤ × Fin m)) (v : ℤ × ℤ × Fin m) : Finset (ℤ × ℤ × Fin m) :=
  ((adj v.2.2).map (fun d => (v.1 + d.1, v.2.1 + d.2.1, d.2.2))).toFinset

def ball (adj : Fin m → List (ℤ × ℤ × Fin m)) (x0 : ℤ × ℤ × Fin m) : ℕ → Finset (ℤ × ℤ × Fin m)
  | 0 => {x0}
  | n + 1 => ball adj x0 n ∪ (ball adj x0 n).biUnion (nbrs adj)

def sh (p d : ℤ × ℤ × Fin m) : ℤ × ℤ × Fin m := (p.1 + d.1, p.2.1 + d.2.1, d.2.2)

namespace Cfg
variable (C : Cfg m)

def reg (r : ℕ) : Region m := C.regs.getD r Region.dflt
def bas (r b : ℕ) : Base m := (C.reg r).bases.getD b Base.dflt

def dec (r b k j : ℕ) : ℤ × ℤ × Fin m :=
  ((C.bas r b).x + (k : ℤ) * (C.reg r).Tx + (j : ℤ) * (C.reg r).Ux,
   (C.bas r b).y + (k : ℤ) * (C.reg r).Ty + (j : ℤ) * (C.reg r).Uy, (C.bas r b).i)

def val (r b k j : ℕ) : ℕ := (C.bas r b).v + (C.reg r).lT * k + (C.reg r).lU * j

def Valid (r b k j : ℕ) : Prop :=
  r < C.regs.length ∧ b < (C.reg r).bases.length ∧ (1 ≤ (C.reg r).kind ∨ k = 0) ∧
    (2 ≤ (C.reg r).kind ∨ j = 0)

def ncases (kind : ℕ) : ℕ := if kind = 0 then 1 else if kind = 1 then 2 else 4

/-- Closure/Lipschitz rule check for source base `B` in region `R`, edge `d`, case `(kk, jj)`. -/
def okOut (R : Region m) (B : Base m) (d : ℤ × ℤ × Fin m) (kk jj : ℕ) (t : Tgt) : Bool :=
  let R' := C.reg t.r
  let B' := C.bas t.r t.b
  decide (t.r < C.regs.length) && decide (t.b < R'.bases.length) &&
  (decide (1 ≤ R'.kind) || (t.ka == 0 && t.kb == 0 && t.kc == 0)) &&
  (decide (2 ≤ R'.kind) || (t.ja == 0 && t.jb == 0 && t.jc == 0)) &&
  decide ((t.ka : ℤ) * R'.Tx + (t.ja : ℤ) * R'.Ux = (kk : ℤ) * R.Tx) &&
  decide ((t.kb : ℤ) * R'.Tx + (t.jb : ℤ) * R'.Ux = (jj : ℤ) * R.Ux) &&
  decide (B'.x + (t.kc : ℤ) * R'.Tx + (t.jc : ℤ) * R'.Ux = B.x + d.1 + (kk : ℤ) * R.Tx + (jj : ℤ) * R.Ux) &&
  decide ((t.ka : ℤ) * R'.Ty + (t.ja : ℤ) * R'.Uy = (kk : ℤ) * R.Ty) &&
  decide ((t.kb : ℤ) * R'.Ty + (t.jb : ℤ) * R'.Uy = (jj : ℤ) * R.Uy) &&
  decide (B'.y + (t.kc : ℤ) * R'.Ty + (t.jc : ℤ) * R'.Uy = B.y + d.2.1 + (kk : ℤ) * R.Ty + (jj : ℤ) * R.Uy) &&
  decide (B'.i = d.2.2) &&
  decide (R'.lT * t.ka + R'.lU * t.ja ≤ R.lT * kk) && decide (R'.lT * t.kb + R'.lU * t.jb ≤ R.lU * jj) &&
  decide (B'.v + R'.lT * t.kc + R'.lU * t.jc ≤ B.v + R.lT * kk + R.lU * jj + 1)

/-- Descending rule check: the target code is a neighbour one step closer. -/
def okPred (R : Region m) (B : Base m) (kk jj : ℕ) (t : Tgt) : Bool :=
  let R' := C.reg t.r
  let B' := C.bas t.r t.b
  let d := (C.adj B'.i).getD t.e edflt
  decide (t.r < C.regs.length) && decide (t.b < R'.bases.length) &&
  decide (t.e < (C.adj B'.i).length) &&
  (decide (1 ≤ R'.kind) || (t.ka == 0 && t.kb == 0 && t.kc == 0)) &&
  (decide (2 ≤ R'.kind) || (t.ja == 0 && t.jb == 0 && t.jc == 0)) &&
  decide ((t.ka : ℤ) * R'.Tx + (t.ja : ℤ) * R'.Ux = (kk : ℤ) * R.Tx) &&
  decide ((t.kb : ℤ) * R'.Tx + (t.jb : ℤ) * R'.Ux = (jj : ℤ) * R.Ux) &&
  decide (B'.x + (t.kc : ℤ) * R'.Tx + (t.jc : ℤ) * R'.Ux + d.1 = B.x + (kk : ℤ) * R.Tx + (jj : ℤ) * R.Ux) &&
  decide ((t.ka : ℤ) * R'.Ty + (t.ja : ℤ) * R'.Uy = (kk : ℤ) * R.Ty) &&
  decide ((t.kb : ℤ) * R'.Ty + (t.jb : ℤ) * R'.Uy = (jj : ℤ) * R.Uy) &&
  decide (B'.y + (t.kc : ℤ) * R'.Ty + (t.jc : ℤ) * R'.Uy + d.2.1 = B.y + (kk : ℤ) * R.Ty + (jj : ℤ) * R.Uy) &&
  decide (d.2.2 = B.i) &&
  decide (R'.lT * t.ka + R'.lU * t.ja = R.lT * kk) && decide (R'.lT * t.kb + R'.lU * t.jb = R.lU * jj) &&
  decide (B'.v + R'.lT * t.kc + R'.lU * t.jc + 1 = B.v + R.lT * kk + R.lU * jj)

/-- Zone membership of a base, and invariance of the zone under the region's translations. -/
def okZone (R : Region m) (B : Base m) : Bool :=
  R.tests.all (fun f => decide (f.2.2 ≤ f.1 * B.x + f.2.1 * B.y) &&
    (decide (R.kind = 0) || decide (0 ≤ f.1 * R.Tx + f.2.1 * R.Ty)) &&
    (decide (R.kind ≤ 1) || decide (0 ≤ f.1 * R.Ux + f.2.1 * R.Uy)))

def okCoord (R : Region m) (B : Base m) : Bool :=
  (decide (R.kind = 0) ||
    (decide (R.pc ≤ R.px * B.x + R.py * B.y) && decide (R.px * B.x + R.py * B.y < R.pc + R.pM))) &&
  (decide (R.kind ≤ 1) ||
    (decide (R.qc ≤ R.qx * B.x + R.qy * B.y) && decide (R.qx * B.x + R.qy * B.y < R.qc + R.qM)))

def okRegCoord (R : Region m) : Bool :=
  (decide (R.kind = 0) || (decide (0 < R.pM) && decide (R.px * R.Tx + R.py * R.Ty = R.pM))) &&
  (decide (R.kind ≤ 1) || (decide (R.px * R.Ux + R.py * R.Uy = 0) && decide (0 < R.qM) &&
    decide (R.qx * R.Ux + R.qy * R.Uy = R.qM) && decide (R.qx * R.Tx + R.qy * R.Ty = 0)))

/-- Step costs: a `T` step costs `lT`, a `U` step costs `lU`; `al` `T` steps and `be` `U` steps both cost
`al * lT`, which divides the global period `L`. -/
def okCost (L : ℕ) (R : Region m) : Bool :=
  (decide (R.kind = 0) || (decide (0 < R.lT) && decide (L % R.lT = 0))) &&
  (decide (R.kind ≤ 1) || (decide (0 < R.lU) && decide (0 < R.al) && decide (0 < R.be) &&
    decide (R.al * R.lT = R.be * R.lU) && decide (L % (R.al * R.lT) = 0)))

/-- Strict lexicographic order on base coordinates `(x, y, i)`. -/
def blt (a b : Base m) : Bool :=
  decide (a.x < b.x) || (decide (a.x = b.x) && (decide (a.y < b.y) ||
    (decide (a.y = b.y) && decide (a.i.val < b.i.val))))

/-- The bases of a region are listed in strictly increasing order, hence are distinct. -/
def sortedB : List (Base m) → Bool
  | a :: b :: l => blt a b && sortedB (b :: l)
  | _ => true

/-- Offsets `(kc, jc)` with `kc T + jc U = (dx, dy)` in region `R`, read off by the coordinate functionals. -/
def offs (R : Region m) (dx dy : ℤ) : ℕ × ℕ :=
  (if R.kind = 0 then 0 else ((R.px * dx + R.py * dy) / R.pM).toNat,
   if R.kind ≤ 1 then 0 else ((R.qx * dx + R.qy * dy) / R.qM).toNat)

def expOut (r : ℕ) (R : Region m) (B : Base m) (d : ℤ × ℤ × Fin m) (kk jj : ℕ) : Rule → Tgt
  | .f t => t
  | .s b e =>
    let B' := R.bases.getD b Base.dflt
    let o := offs R (B.x + d.1 + (kk : ℤ) * R.Tx + (jj : ℤ) * R.Ux - B'.x)
      (B.y + d.2.1 + (kk : ℤ) * R.Ty + (jj : ℤ) * R.Uy - B'.y)
    ⟨r, b, kk, 0, o.1, 0, jj, o.2, e⟩

def expPred (r : ℕ) (R : Region m) (B : Base m) (kk jj : ℕ) : Rule → Tgt
  | .f t => t
  | .s b e =>
    let B' := R.bases.getD b Base.dflt
    let d := (C.adj B'.i).getD e edflt
    let o := offs R (B.x + (kk : ℤ) * R.Tx + (jj : ℤ) * R.Ux - B'.x - d.1)
      (B.y + (kk : ℤ) * R.Ty + (jj : ℤ) * R.Uy - B'.y - d.2.1)
    ⟨r, b, kk, 0, o.1, 0, jj, o.2, e⟩

def ci (k j : ℕ) : ℕ := (if k = 0 then 0 else 1) + (if j = 0 then 0 else 2)
def kkOf (c : ℕ) : ℕ := c % 2
def jjOf (c : ℕ) : ℕ := c / 2

def okBase (r b : ℕ) : Bool :=
  let R := C.reg r
  let B := C.bas r b
  okZone R B && okCoord R B && decide (R.kind ≤ 2) &&
  (!decide (B.v = 0) || decide (C.dec r b 0 0 = C.x0)) &&
  (List.range (C.adj B.i).length).all (fun e => (List.range (ncases R.kind)).all (fun c =>
    C.okOut R B ((C.adj B.i).getD e edflt) (kkOf c) (jjOf c)
      (expOut r R B ((C.adj B.i).getD e edflt) (kkOf c) (jjOf c) ((B.out.getD e []).getD c (.f Tgt.dflt))))) &&
  (List.range (ncases R.kind)).all (fun c =>
    (decide (kkOf c = 0 ∧ jjOf c = 0 ∧ B.v = 0)) ||
      C.okPred R B (kkOf c) (jjOf c) (C.expPred r R B (kkOf c) (jjOf c) (B.pred.getD c (.f Tgt.dflt))))

def testOf (r : ℕ) (s : Bool) (r2 idx : ℕ) : ℤ × ℤ × ℤ :=
  (C.reg (if s then r2 else r)).tests.getD idx (0, 0, 0)

def okCert (r1 r2 : ℕ) (l : List (Bool × ℕ × ℕ)) : Bool :=
  decide ((l.map (fun t => (t.2.2 : ℤ) * (C.testOf r1 t.1 r2 t.2.1).1)).sum = 0) &&
  decide ((l.map (fun t => (t.2.2 : ℤ) * (C.testOf r1 t.1 r2 t.2.1).2.1)).sum = 0) &&
  decide (0 < (l.map (fun t => (t.2.2 : ℤ) * (C.testOf r1 t.1 r2 t.2.1).2.2)).sum)

def hasCert (r1 r2 : ℕ) : Bool :=
  C.okCert r1 r2 ((C.certs.getD r1 []).getD r2 [])

def check : Bool :=
  decide (0 < C.L) &&
  decide (C.r0 < C.regs.length) && decide (C.b0 < (C.reg C.r0).bases.length) &&
  decide ((C.bas C.r0 C.b0).v = 0) && decide (C.dec C.r0 C.b0 0 0 = C.x0) &&
  (List.range C.regs.length).all (fun r => okRegCoord (C.reg r) && okCost C.L (C.reg r) && sortedB (C.reg r).bases &&
    (List.range (C.reg r).bases.length).all (fun b => C.okBase r b)) &&
  (List.range C.regs.length).all (fun r1 => (List.range C.regs.length).all (fun r2 =>
    decide (r1 ≤ r2) || C.hasCert r1 r2))

end Cfg
end GalCert
namespace GalCert
namespace Cfg
variable {m : ℕ} [NeZero m] (C : Cfg m)

theorem all_range {p : ℕ → Bool} {n : ℕ} (h : (List.range n).all p = true) {i : ℕ} (hi : i < n) :
    p i = true := by
  rw [List.all_eq_true] at h
  exact h i (List.mem_range.mpr hi)

theorem kk_ci (k j : ℕ) : kkOf (ci k j) = if k = 0 then 0 else 1 := by
  unfold kkOf ci; split_ifs <;> simp_all

theorem jj_ci (k j : ℕ) : jjOf (ci k j) = if j = 0 then 0 else 1 := by
  unfold jjOf ci; split_ifs <;> simp_all

theorem ci_lt {K k j : ℕ} (hK : K ≤ 2) (h1 : 1 ≤ K ∨ k = 0) (h2 : 2 ≤ K ∨ j = 0) :
    ci k j < ncases K := by
  unfold ci ncases; split_ifs <;> omega

theorem kk_eq (k : ℕ) : ((k : ℤ)) = ((if k = 0 then 0 else 1 : ℕ) : ℤ) * ((k - 1 : ℕ) : ℤ) +
    ((if k = 0 then 0 else 1 : ℕ) : ℤ) := by
  split_ifs with h
  · simp [h]
  · have : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr h
    push_cast [Nat.cast_sub this]; ring

theorem kk_eqN (k : ℕ) : k = (if k = 0 then 0 else 1) * (k - 1) + (if k = 0 then 0 else 1) := by
  split_ifs with h <;> omega

theorem aff_le {vB vB' a b a' b' ka kb kc ja jb jc kk jj K1 J1 : ℕ} (h1 : a' * ka + b' * ja ≤ a * kk)
    (h2 : a' * kb + b' * jb ≤ b * jj) (h3 : vB' + a' * kc + b' * jc ≤ vB + a * kk + b * jj + 1) :
    vB' + a' * (ka * K1 + kb * J1 + kc) + b' * (ja * K1 + jb * J1 + jc) ≤
      vB + a * (kk * K1 + kk) + b * (jj * J1 + jj) + 1 := by
  have e1 : vB' + a' * (ka * K1 + kb * J1 + kc) + b' * (ja * K1 + jb * J1 + jc) =
      (vB' + a' * kc + b' * jc) + K1 * (a' * ka + b' * ja) + J1 * (a' * kb + b' * jb) := by ring
  have e2 : vB + a * (kk * K1 + kk) + b * (jj * J1 + jj) + 1 =
      (vB + a * kk + b * jj + 1) + K1 * (a * kk) + J1 * (b * jj) := by ring
  rw [e1, e2]
  exact Nat.add_le_add (Nat.add_le_add h3 (Nat.mul_le_mul_left _ h1)) (Nat.mul_le_mul_left _ h2)

theorem aff_eq {vB vB' a b a' b' ka kb kc ja jb jc kk jj K1 J1 : ℕ} (h1 : a' * ka + b' * ja = a * kk)
    (h2 : a' * kb + b' * jb = b * jj) (h3 : vB' + a' * kc + b' * jc + 1 = vB + a * kk + b * jj) :
    vB' + a' * (ka * K1 + kb * J1 + kc) + b' * (ja * K1 + jb * J1 + jc) + 1 =
      vB + a * (kk * K1 + kk) + b * (jj * J1 + jj) := by
  have e1 : vB' + a' * (ka * K1 + kb * J1 + kc) + b' * (ja * K1 + jb * J1 + jc) + 1 =
      (vB' + a' * kc + b' * jc + 1) + K1 * (a' * ka + b' * ja) + J1 * (a' * kb + b' * jb) := by ring
  have e2 : vB + a * (kk * K1 + kk) + b * (jj * J1 + jj) =
      (vB + a * kk + b * jj) + K1 * (a * kk) + J1 * (b * jj) := by ring
  rw [e1, e2, h1, h2, h3]

structure Facts (C : Cfg m) : Prop where
  Lpos : 0 < C.L
  r0 : C.r0 < C.regs.length
  b0 : C.b0 < (C.reg C.r0).bases.length
  v0 : (C.bas C.r0 C.b0).v = 0
  d0 : C.dec C.r0 C.b0 0 0 = C.x0
  reg : ∀ r < C.regs.length, okRegCoord (C.reg r) = true
  cost : ∀ r < C.regs.length, okCost C.L (C.reg r) = true
  sorted : ∀ r < C.regs.length, sortedB (C.reg r).bases = true
  base : ∀ r < C.regs.length, ∀ b < (C.reg r).bases.length, C.okBase r b = true
  cert : ∀ r1 < C.regs.length, ∀ r2 < C.regs.length, ¬ r1 ≤ r2 → C.hasCert r1 r2 = true

theorem facts (hc : C.check = true) : Facts C := by
  unfold check at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := hc
  refine ⟨h1, h2, h3, h4, h5, ?_, ?_, ?_, ?_, ?_⟩
  · intro r hr
    have := all_range h6 hr
    simp only [Bool.and_eq_true] at this
    exact this.1.1.1
  · intro r hr
    have := all_range h6 hr
    simp only [Bool.and_eq_true] at this
    exact this.1.1.2
  · intro r hr
    have := all_range h6 hr
    simp only [Bool.and_eq_true] at this
    exact this.1.2
  · intro r hr b hb
    have := all_range h6 hr
    simp only [Bool.and_eq_true] at this
    exact all_range this.2 hb
  · intro r1 h1' r2 h2' hne
    have := all_range (all_range h7 h1') h2'
    simp only [Bool.or_eq_true, decide_eq_true_eq] at this
    exact this.resolve_left hne

section
variable {C}

theorem okBase_parts {r b : ℕ} (h : C.okBase r b = true) :
    okZone (C.reg r) (C.bas r b) = true ∧ okCoord (C.reg r) (C.bas r b) = true ∧ (C.reg r).kind ≤ 2 ∧
    ((C.bas r b).v = 0 → C.dec r b 0 0 = C.x0) ∧
    (∀ e < (C.adj (C.bas r b).i).length, ∀ c < ncases (C.reg r).kind,
      C.okOut (C.reg r) (C.bas r b) ((C.adj (C.bas r b).i).getD e edflt) (kkOf c) (jjOf c)
        (expOut r (C.reg r) (C.bas r b) ((C.adj (C.bas r b).i).getD e edflt) (kkOf c) (jjOf c)
          (((C.bas r b).out.getD e []).getD c (.f Tgt.dflt))) = true) ∧
    (∀ c < ncases (C.reg r).kind, (kkOf c = 0 ∧ jjOf c = 0 ∧ (C.bas r b).v = 0) ∨
      C.okPred (C.reg r) (C.bas r b) (kkOf c) (jjOf c)
        (C.expPred r (C.reg r) (C.bas r b) (kkOf c) (jjOf c) ((C.bas r b).pred.getD c (.f Tgt.dflt))) = true) ∧
    True := by
  unfold okBase at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not] at h
  obtain ⟨⟨⟨⟨⟨hz, hco⟩, hk⟩, h0⟩, ho⟩, hp⟩ := h
  refine ⟨hz, hco, hk, ?_, ?_, ?_, ?_⟩
  · intro hv; rcases h0 with h0 | h0
    · exact absurd hv h0
    · exact h0
  · intro e he c hc
    exact all_range (all_range ho he) hc
  · intro c hc
    have := all_range hp hc
    simp only [Bool.or_eq_true, decide_eq_true_eq] at this
    exact this
  · trivial

theorem blt_trans {a b c : Base m} (h1 : blt a b = true) (h2 : blt b c = true) : blt a c = true := by
  unfold blt at *
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at *
  omega

theorem blt_ne {a b : Base m} (h : blt a b = true) (hx : a.x = b.x) (hy : a.y = b.y) (hi : a.i = b.i) :
    False := by
  have hv : a.i.val = b.i.val := by rw [hi]
  unfold blt at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  omega

theorem sortedB_pairwise : ∀ l : List (Base m), sortedB l = true → l.Pairwise (fun a b => blt a b = true)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: l, h => by
    have h' : blt a b = true ∧ sortedB (b :: l) = true := by simpa [sortedB] using h
    have ih := sortedB_pairwise (b :: l) h'.2
    refine List.Pairwise.cons ?_ ih
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact h'.1
    · exact blt_trans h'.1 (List.rel_of_pairwise_cons ih hc)

theorem out_sound (hc : C.check = true) {r b k j : ℕ} (hv : C.Valid r b k j) {e : ℕ}
    (he : e < (C.adj (C.bas r b).i).length) :
    ∃ r' b' k' j', C.Valid r' b' k' j' ∧
      C.dec r' b' k' j' = sh (C.dec r b k j) ((C.adj (C.bas r b).i).getD e edflt) ∧
      C.val r' b' k' j' ≤ C.val r b k j + 1 := by
  obtain ⟨hr, hb, hk1, hj1⟩ := hv
  have F := facts C hc
  obtain ⟨-, -, hK, -, ho, -, -⟩ := okBase_parts (F.base r hr b hb)
  have hci := ci_lt hK hk1 hj1
  have h := ho e he (ci k j) hci
  set t := expOut r (C.reg r) (C.bas r b) ((C.adj (C.bas r b).i).getD e edflt) (kkOf (ci k j))
    (jjOf (ci k j)) (((C.bas r b).out.getD e []).getD (ci k j) (.f Tgt.dflt))
  set d := (C.adj (C.bas r b).i).getD e edflt
  rw [kk_ci, jj_ci] at h
  unfold okOut at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hr', hb'⟩, hK1⟩, hK2⟩, ex1⟩, ex2⟩, ex3⟩, ey1⟩, ey2⟩, ey3⟩, hi⟩, hv1⟩, hv2⟩, hv3⟩ := h
  refine ⟨t.r, t.b, t.ka * (k - 1) + t.kb * (j - 1) + t.kc, t.ja * (k - 1) + t.jb * (j - 1) + t.jc,
    ⟨hr', hb', ?_, ?_⟩, ?_, ?_⟩
  · obtain h | h := hK1
    · exact Or.inl h
    · right; rw [h.1.1, h.1.2, h.2]; simp
  · obtain h | h := hK2
    · exact Or.inl h
    · right; rw [h.1.1, h.1.2, h.2]; simp
  · have ek := kk_eq k
    have ej := kk_eq j
    set kk := (if k = 0 then 0 else 1 : ℕ)
    set jj := (if j = 0 then 0 else 1 : ℕ)
    unfold dec sh
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp only
      push_cast
      rw [ek, ej]
      linear_combination ex3 + ((k - 1 : ℕ) : ℤ) * ex1 + ((j - 1 : ℕ) : ℤ) * ex2
    · simp only
      push_cast
      rw [ek, ej]
      linear_combination ey3 + ((k - 1 : ℕ) : ℤ) * ey1 + ((j - 1 : ℕ) : ℤ) * ey2
    · exact hi
  · have ek := kk_eqN k
    have ej := kk_eqN j
    set kk := (if k = 0 then 0 else 1 : ℕ)
    set jj := (if j = 0 then 0 else 1 : ℕ)
    unfold val
    have := aff_le (K1 := k - 1) (J1 := j - 1) hv1 hv2 hv3
    rw [← ek, ← ej] at this
    exact this

theorem pred_sound (hc : C.check = true) {r b k j : ℕ} (hv : C.Valid r b k j)
    (hpos : 0 < C.val r b k j) :
    ∃ r' b' k' j', C.Valid r' b' k' j' ∧ C.val r' b' k' j' + 1 = C.val r b k j ∧
      C.dec r b k j ∈ nbrs C.adj (C.dec r' b' k' j') := by
  obtain ⟨hr, hb, hk1, hj1⟩ := hv
  have F := facts C hc
  obtain ⟨-, -, hK, -, -, hp, -⟩ := okBase_parts (F.base r hr b hb)
  have hci := ci_lt hK hk1 hj1
  have h := hp (ci k j) hci
  set t := C.expPred r (C.reg r) (C.bas r b) (kkOf (ci k j)) (jjOf (ci k j))
    ((C.bas r b).pred.getD (ci k j) (.f Tgt.dflt))
  rw [kk_ci, jj_ci] at h
  rcases h with ⟨h1, h2, h3⟩ | h
  · exfalso
    unfold val at hpos
    split_ifs at h1 h2 with hk0 hj0 <;> simp_all
  unfold okPred at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hr', hb'⟩, he⟩, hK1⟩, hK2⟩, ex1⟩, ex2⟩, ex3⟩, ey1⟩, ey2⟩, ey3⟩, hi⟩, hv1⟩, hv2⟩, hv3⟩ := h
  refine ⟨t.r, t.b, t.ka * (k - 1) + t.kb * (j - 1) + t.kc, t.ja * (k - 1) + t.jb * (j - 1) + t.jc,
    ⟨hr', hb', ?_, ?_⟩, ?_, ?_⟩
  · obtain h | h := hK1
    · exact Or.inl h
    · right; rw [h.1.1, h.1.2, h.2]; simp
  · obtain h | h := hK2
    · exact Or.inl h
    · right; rw [h.1.1, h.1.2, h.2]; simp
  · have ek := kk_eqN k
    have ej := kk_eqN j
    set kk := (if k = 0 then 0 else 1 : ℕ)
    set jj := (if j = 0 then 0 else 1 : ℕ)
    unfold val
    have := aff_eq (K1 := k - 1) (J1 := j - 1) hv1 hv2 hv3
    rw [← ek, ← ej] at this
    exact this
  · unfold nbrs
    rw [List.mem_toFinset, List.mem_map]
    refine ⟨(C.adj (C.bas t.r t.b).i).getD t.e edflt, ?_, ?_⟩
    · rw [List.getD_eq_getElem _ _ he]; exact List.getElem_mem he
    · have ek := kk_eq k
      have ej := kk_eq j
      set kk := (if k = 0 then 0 else 1 : ℕ)
      set jj := (if j = 0 then 0 else 1 : ℕ)
      unfold dec
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · simp only
        push_cast
        rw [ek, ej]
        linear_combination ex3 + ((k - 1 : ℕ) : ℤ) * ex1 + ((j - 1 : ℕ) : ℤ) * ex2
      · simp only
        push_cast
        rw [ek, ej]
        linear_combination ey3 + ((k - 1 : ℕ) : ℤ) * ey1 + ((j - 1 : ℕ) : ℤ) * ey2
      · exact hi

end
end Cfg
end GalCert
namespace GalCert
namespace Cfg
variable {m : ℕ} [NeZero m] {C : Cfg m}

theorem zone_sound (hc : C.check = true) {r b k j : ℕ} (hv : C.Valid r b k j) :
    ∀ f ∈ (C.reg r).tests, f.2.2 ≤ f.1 * (C.dec r b k j).1 + f.2.1 * (C.dec r b k j).2.1 := by
  obtain ⟨hr, hb, hk1, hj1⟩ := hv
  have F := facts C hc
  obtain ⟨hz, -, -, -, -, -, -⟩ := okBase_parts (F.base r hr b hb)
  intro f hf
  unfold okZone at hz
  rw [List.all_eq_true] at hz
  have h := hz f hf
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h0, h1⟩, h2⟩ := h
  have t1 : 0 ≤ (k : ℤ) * (f.1 * (C.reg r).Tx + f.2.1 * (C.reg r).Ty) := by
    rcases h1 with h1 | h1
    · rcases hk1 with h | h
      · omega
      · simp [h]
    · exact mul_nonneg (by positivity) h1
  have t2 : 0 ≤ (j : ℤ) * (f.1 * (C.reg r).Ux + f.2.1 * (C.reg r).Uy) := by
    rcases h2 with h2 | h2
    · rcases hj1 with h | h
      · omega
      · simp [h]
    · exact mul_nonneg (by positivity) h2
  unfold dec
  linarith

theorem cert_sum (x y : ℤ) (l : List (Bool × ℕ × ℕ)) (tf : Bool → ℕ → ℤ × ℤ × ℤ)
    (h : ∀ t ∈ l, (tf t.1 t.2.1).2.2 ≤ (tf t.1 t.2.1).1 * x + (tf t.1 t.2.1).2.1 * y) :
    (l.map (fun t => (t.2.2 : ℤ) * (tf t.1 t.2.1).2.2)).sum ≤
      x * (l.map (fun t => (t.2.2 : ℤ) * (tf t.1 t.2.1).1)).sum +
      y * (l.map (fun t => (t.2.2 : ℤ) * (tf t.1 t.2.1).2.1)).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    have ha := h a (List.mem_cons_self ..)
    have hl := ih (fun t ht => h t (List.mem_cons_of_mem _ ht))
    have : (a.2.2 : ℤ) * (tf a.1 a.2.1).2.2 ≤ (a.2.2 : ℤ) * ((tf a.1 a.2.1).1 * x + (tf a.1 a.2.1).2.1 * y) :=
      mul_le_mul_of_nonneg_left ha (by positivity)
    nlinarith [this, hl]

theorem getD_test {l : List (ℤ × ℤ × ℤ)} {x y : ℤ}
    (h : ∀ f ∈ l, f.2.2 ≤ f.1 * x + f.2.1 * y) (i : ℕ) :
    (l.getD i (0, 0, 0)).2.2 ≤ (l.getD i (0, 0, 0)).1 * x + (l.getD i (0, 0, 0)).2.1 * y := by
  rcases lt_or_ge i l.length with hi | hi
  · rw [List.getD_eq_getElem _ _ hi]; exact h _ (List.getElem_mem hi)
  · rw [List.getD_eq_default _ _ hi]; simp

theorem zones_lt (hc : C.check = true) {r1 r2 : ℕ} (h1 : r1 < C.regs.length)
    (h2 : r2 < C.regs.length) (hne : ¬ r1 ≤ r2) (x y : ℤ)
    (z1 : ∀ f ∈ (C.reg r1).tests, f.2.2 ≤ f.1 * x + f.2.1 * y)
    (z2 : ∀ f ∈ (C.reg r2).tests, f.2.2 ≤ f.1 * x + f.2.1 * y) : False := by
  have F := facts C hc
  have hh := F.cert r1 h1 r2 h2 hne
  unfold hasCert okCert at hh
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hh
  obtain ⟨⟨s1, s2⟩, s3⟩ := hh
  set c2 := (C.certs.getD r1 []).getD r2 []
  have := cert_sum x y c2 (fun s i => C.testOf r1 s r2 i) (by
    intro t _
    unfold testOf
    split_ifs
    · exact getD_test z2 _
    · exact getD_test z1 _)
  beta_reduce at this
  rw [s1, s2] at this
  linarith

theorem no_two_zones (hc : C.check = true) {r1 r2 : ℕ} (h1 : r1 < C.regs.length)
    (h2 : r2 < C.regs.length) (hne : r1 ≠ r2) (x y : ℤ)
    (z1 : ∀ f ∈ (C.reg r1).tests, f.2.2 ≤ f.1 * x + f.2.1 * y)
    (z2 : ∀ f ∈ (C.reg r2).tests, f.2.2 ≤ f.1 * x + f.2.1 * y) : False := by
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact zones_lt (C := C) hc h2 h1 (not_le.mpr h) x y z2 z1
  · exact zones_lt (C := C) hc h1 h2 (not_le.mpr h) x y z1 z2

theorem coord_unique {a a' c M : ℤ} {k k' : ℕ} (hM : 0 < M) (ha : c ≤ a) (ha' : a < c + M)
    (hb : c ≤ a') (hb' : a' < c + M) (h : a + k * M = a' + k' * M) : k = k' := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hl | hl
  · have : (k : ℤ) + 1 ≤ k' := by exact_mod_cast hl
    nlinarith
  · have : (k' : ℤ) + 1 ≤ k := by exact_mod_cast hl
    nlinarith

theorem distinct_idx (hc : C.check = true) {r b b2 : ℕ} (hr : r < C.regs.length)
    (hb : b < (C.reg r).bases.length) (hb2 : b2 < (C.reg r).bases.length)
    (hx : (C.bas r b2).x = (C.bas r b).x) (hy : (C.bas r b2).y = (C.bas r b).y)
    (hi : (C.bas r b2).i = (C.bas r b).i) : b2 = b := by
  have hp := sortedB_pairwise _ ((facts C hc).sorted r hr)
  rw [List.pairwise_iff_getElem] at hp
  unfold bas at hx hy hi
  rw [List.getD_eq_getElem _ _ hb, List.getD_eq_getElem _ _ hb2] at hx hy hi
  rcases Nat.lt_trichotomy b2 b with h | h | h
  · exact (blt_ne (hp b2 b hb2 hb h) hx hy hi).elim
  · exact h
  · exact (blt_ne (hp b b2 hb hb2 h) hx.symm hy.symm hi.symm).elim

theorem dec_inj (hc : C.check = true) {r b k j r' b' k' j' : ℕ} (hv : C.Valid r b k j)
    (hv' : C.Valid r' b' k' j') (h : C.dec r b k j = C.dec r' b' k' j') :
    r = r' ∧ b = b' ∧ k = k' ∧ j = j' := by
  have F := facts C hc
  by_cases hr : r = r'
  · subst hr
    refine ⟨rfl, ?_⟩
    obtain ⟨hr, hb, hk1, hj1⟩ := hv
    obtain ⟨-, hb', hk1', hj1'⟩ := hv'
    obtain ⟨-, hco, hK, -, -, -, -⟩ := okBase_parts (F.base r hr b hb)
    obtain ⟨-, hco', -, -, -, -, -⟩ := okBase_parts (F.base r hr b' hb')
    have hrc := F.reg r hr
    unfold okRegCoord at hrc
    unfold okCoord at hco hco'
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hrc hco hco'
    unfold dec at h
    simp only [Prod.mk.injEq] at h
    obtain ⟨hx, hy, hi⟩ := h
    have hkk : k = k' := by
      rcases hrc.1 with h0 | ⟨hM, hT⟩
      · rcases hk1 with h | h
        · omega
        · rcases hk1' with h' | h'
          · omega
          · omega
      · rcases hco.1 with h0 | ⟨p1, p2⟩
        · omega
        rcases hco'.1 with h0 | ⟨q1, q2⟩
        · omega
        have hU : (j : ℤ) * ((C.reg r).px * (C.reg r).Ux + (C.reg r).py * (C.reg r).Uy) =
            (j' : ℤ) * ((C.reg r).px * (C.reg r).Ux + (C.reg r).py * (C.reg r).Uy) := by
          rcases hrc.2 with h2 | ⟨⟨⟨hU0, -⟩, -⟩, -⟩
          · rcases hj1 with h | h
            · omega
            rcases hj1' with h' | h'
            · omega
            simp [h, h']
          · rw [hU0]; simp
        refine coord_unique hM p1 p2 q1 q2 ?_
        rw [← hT]
        have := congrArg (fun z => (C.reg r).px * z) hx
        have h2 := congrArg (fun z => (C.reg r).py * z) hy
        linear_combination this + h2 - hU
    subst hkk
    have hjj : j = j' := by
      rcases hrc.2 with h0 | ⟨⟨⟨hU0, hM⟩, hQ⟩, hT0⟩
      · rcases hj1 with h | h
        · omega
        · rcases hj1' with h' | h'
          · omega
          · omega
      · rcases hco.2 with h0 | ⟨p1, p2⟩
        · omega
        rcases hco'.2 with h0 | ⟨q1, q2⟩
        · omega
        refine coord_unique hM p1 p2 q1 q2 ?_
        rw [← hQ]
        have := congrArg (fun z => (C.reg r).qx * z) hx
        have h2 := congrArg (fun z => (C.reg r).qy * z) hy
        linear_combination this + h2 - (k : ℤ) * hT0 + (k : ℤ) * hT0
    subst hjj
    refine ⟨?_, rfl, rfl⟩
    exact (distinct_idx hc hr hb hb' (by linarith) (by linarith) hi.symm).symm
  · exfalso
    have z1 := zone_sound hc hv
    have z2 := zone_sound hc hv'
    rw [← h] at z2
    exact no_two_zones hc hv.1 hv'.1 hr _ _ z1 z2

theorem cost_parts {L : ℕ} {R : Region m} (h : okCost L R = true) :
    (R.kind = 0 ∨ (0 < R.lT ∧ L % R.lT = 0)) ∧
    (R.kind ≤ 1 ∨ (0 < R.lU ∧ 0 < R.al ∧ 0 < R.be ∧ R.al * R.lT = R.be * R.lU ∧
      L % (R.al * R.lT) = 0)) := by
  unfold okCost at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  tauto

theorem cost_of (hc : C.check = true) (r : ℕ) : okCost C.L (C.reg r) = true := by
  rcases Nat.lt_or_ge r C.regs.length with h | h
  · exact (facts C hc).cost r h
  · have e : C.reg r = Region.dflt := by unfold reg; exact List.getD_eq_default _ _ h
    rw [e]
    simp [okCost, Region.dflt]

theorem val_zero (hc : C.check = true) {r b k j : ℕ} (hv : C.Valid r b k j)
    (h0 : C.val r b k j = 0) : C.dec r b k j = C.x0 := by
  have F := facts C hc
  obtain ⟨hr, hb, hk1, hj1⟩ := hv
  obtain ⟨-, -, -, hz, -, -, -⟩ := okBase_parts (F.base r hr b hb)
  obtain ⟨c1, c2⟩ := cost_parts (cost_of hc r)
  unfold val at h0
  have hv0 : (C.bas r b).v = 0 := by omega
  have hk : k = 0 := by
    rcases hk1 with h | h
    · rcases c1 with h' | ⟨h', -⟩
      · omega
      · have e : (C.reg r).lT * k = 0 := by omega
        rcases Nat.mul_eq_zero.mp e with h'' | h''
        · omega
        · exact h''
    · exact h
  have hj : j = 0 := by
    rcases hj1 with h | h
    · rcases c2 with h' | ⟨h', -⟩
      · omega
      · have e : (C.reg r).lU * j = 0 := by omega
        rcases Nat.mul_eq_zero.mp e with h'' | h''
        · omega
        · exact h''
    · exact h
  subst hk hj
  exact hz hv0

theorem mem_nbrs {adj : Fin m → List (ℤ × ℤ × Fin m)} {x y : ℤ × ℤ × Fin m} :
    y ∈ nbrs adj x ↔ ∃ e < (adj x.2.2).length, y = sh x ((adj x.2.2).getD e edflt) := by
  unfold nbrs sh
  rw [List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨d, hd, rfl⟩
    obtain ⟨e, he, rfl⟩ := List.getElem_of_mem hd
    exact ⟨e, he, by rw [List.getD_eq_getElem _ _ he]⟩
  · rintro ⟨e, he, rfl⟩
    exact ⟨_, by rw [List.getD_eq_getElem _ _ he]; exact List.getElem_mem he, rfl⟩

theorem ball_iff (hc : C.check = true) (n : ℕ) (x : ℤ × ℤ × Fin m) :
    x ∈ ball C.adj C.x0 n ↔ ∃ r b k j, C.Valid r b k j ∧ C.val r b k j ≤ n ∧ C.dec r b k j = x := by
  have F := facts C hc
  induction n generalizing x with
  | zero =>
    simp only [ball, Finset.mem_singleton, Nat.le_zero]
    constructor
    · rintro rfl
      refine ⟨C.r0, C.b0, 0, 0, ⟨F.r0, F.b0, Or.inr rfl, Or.inr rfl⟩, ?_, F.d0⟩
      unfold val; rw [F.v0]; simp
    · rintro ⟨r, b, k, j, hv, h0, rfl⟩
      exact val_zero hc hv h0
  | succ n ih =>
    simp only [ball, Finset.mem_union, Finset.mem_biUnion]
    constructor
    · rintro (h | ⟨z, hz, hxz⟩)
      · obtain ⟨r, b, k, j, hv, hle, hd⟩ := (ih x).mp h
        exact ⟨r, b, k, j, hv, by omega, hd⟩
      · obtain ⟨r, b, k, j, hv, hle, rfl⟩ := (ih z).mp hz
        obtain ⟨e, he, rfl⟩ := mem_nbrs.mp hxz
        have he' : e < (C.adj (C.bas r b).i).length := he
        obtain ⟨r', b', k', j', hv', hd', hval⟩ := out_sound hc hv he'
        exact ⟨r', b', k', j', hv', by omega, hd'⟩
    · rintro ⟨r, b, k, j, hv, hle, rfl⟩
      rcases Nat.lt_or_ge n (C.val r b k j) with hlt | hge
      · right
        obtain ⟨r', b', k', j', hv', hval, hmem⟩ := pred_sound hc hv (by omega)
        exact ⟨C.dec r' b' k' j', (ih _).mpr ⟨r', b', k', j', hv', by omega, rfl⟩, hmem⟩
      · left
        exact (ih _).mpr ⟨r, b, k, j, hv, hge, rfl⟩

end Cfg
end GalCert
namespace GalCert
namespace Cfg
variable {m : ℕ} [NeZero m]

/-- The number of `(k, j)` with `w + M * (k + j) = n`. -/
def gcnt (M w n : ℕ) : ℕ := if w ≤ n ∧ M ∣ (n - w) then (n - w) / M + 1 else 0

/-- The number of codes of value `n` with base `B` in region `R`. -/
def pcB (R : Region m) (B : Base m) (n : ℕ) : ℕ :=
  if R.kind = 0 then (if B.v = n then 1 else 0)
  else if R.kind = 1 then
    (if B.v ≤ n ∧ R.lT ∣ (n - B.v) then 1 else 0)
  else ((List.range R.al).map (fun ρ => ((List.range R.be).map (fun σ =>
    gcnt (R.al * R.lT) (B.v + R.lT * ρ + R.lU * σ) n)).sum)).sum

def pcard (C : Cfg m) (r b n : ℕ) : ℕ := pcB (C.reg r) (C.bas r b) n

def A (C : Cfg m) (n : ℕ) : ℕ :=
  ((List.range C.regs.length).map (fun r =>
    ((List.range (C.reg r).bases.length).map (fun b => C.pcard r b n)).sum)).sum

/-- The same count, by a single pass over the data. -/
def Af (C : Cfg m) (n : ℕ) : ℕ :=
  (C.regs.map (fun R => (R.bases.map (fun B => pcB R B n)).sum)).sum

theorem map_range_getD {α β : Type} (l : List α) (d : α) (f : α → β) :
    (List.range l.length).map (fun i => f (l.getD i d)) = l.map f := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    have h3 : i < l.length := by simpa using h2
    simp only [List.getElem_map, List.getElem_range]
    rw [List.getD_eq_getElem _ _ h3]

theorem Af_eq (C : Cfg m) (n : ℕ) : C.Af n = C.A n := by
  unfold Af A pcard bas reg
  rw [← map_range_getD C.regs Region.dflt]
  congr 1
  apply List.map_congr_left
  intro r _
  try dsimp only
  rw [← map_range_getD (C.regs.getD r Region.dflt).bases Base.dflt]

/-- Codes `(r, b, al * p + ρ, be * q + σ)` of value `n`, for one residue pair `(ρ, σ)`. -/
def sub (C : Cfg m) (r b n ρ σ : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  if (C.bas r b).v + (C.reg r).lT * ρ + (C.reg r).lU * σ ≤ n ∧
      (C.reg r).al * (C.reg r).lT ∣ (n - ((C.bas r b).v + (C.reg r).lT * ρ + (C.reg r).lU * σ)) then
    (Finset.HasAntidiagonal.antidiagonal ((n - ((C.bas r b).v + (C.reg r).lT * ρ + (C.reg r).lU * σ)) /
      ((C.reg r).al * (C.reg r).lT)) : Finset (ℕ × ℕ)).image
      (fun p => (r, b, (C.reg r).al * p.1 + ρ, (C.reg r).be * p.2 + σ))
  else ∅

def piece (C : Cfg m) (r b n : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  if (C.reg r).kind = 0 then (if (C.bas r b).v = n then {(r, b, 0, 0)} else ∅)
  else if (C.reg r).kind = 1 then
    (if (C.bas r b).v ≤ n ∧ (C.reg r).lT ∣ (n - (C.bas r b).v) then
      {(r, b, (n - (C.bas r b).v) / (C.reg r).lT, 0)} else ∅)
  else (Finset.range (C.reg r).al).biUnion fun ρ => (Finset.range (C.reg r).be).biUnion fun σ =>
    C.sub r b n ρ σ

def Sph (C : Cfg m) (n : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  (Finset.range C.regs.length).biUnion fun r =>
    (Finset.range (C.reg r).bases.length).biUnion fun b => C.piece r b n

/-- The largest value `v + lT ρ + lU σ` of a residue class start. -/
def vtop (C : Cfg m) (r b : ℕ) : ℕ :=
  if (C.reg r).kind ≤ 1 then (C.bas r b).v
  else (C.bas r b).v + (C.reg r).lT * ((C.reg r).al - 1) + (C.reg r).lU * ((C.reg r).be - 1)

variable {C : Cfg m}

theorem val_iff {v L s n : ℕ} (hL : 0 < L) :
    v + L * s = n ↔ v ≤ n ∧ L ∣ (n - v) ∧ s = (n - v) / L := by
  constructor
  · rintro rfl
    refine ⟨by omega, ⟨s, by omega⟩, ?_⟩
    rw [show v + L * s - v = L * s by omega, Nat.mul_div_cancel_left _ hL]
  · rintro ⟨h1, h2, rfl⟩
    rw [Nat.mul_div_cancel' h2]; omega

theorem split_val {lT lU al be v k j : ℕ} (hM : al * lT = be * lU) :
    v + lT * k + lU * j = (v + lT * (k % al) + lU * (j % be)) + al * lT * (k / al + j / be) := by
  have e1 : lT * k = lT * (k % al) + al * lT * (k / al) := by
    conv_lhs => rw [← Nat.mod_add_div k al]
    ring
  have e2 : lU * j = lU * (j % be) + al * lT * (j / be) := by
    conv_lhs => rw [← Nat.mod_add_div j be]
    rw [hM]; ring
  rw [e1, e2]; ring

theorem arith_fwd {v lT lU al be ρ σ p1 p2 n : ℕ} (hM : al * lT = be * lU) (hMp : 0 < al * lT)
    (hw : v + lT * ρ + lU * σ ≤ n ∧ al * lT ∣ n - (v + lT * ρ + lU * σ))
    (hp : p1 + p2 = (n - (v + lT * ρ + lU * σ)) / (al * lT)) :
    v + lT * (al * p1 + ρ) + lU * (be * p2 + σ) = n := by
  have h2 : lU * (be * p2) = al * lT * p2 := by rw [hM]; ring
  have e : v + lT * (al * p1 + ρ) + lU * (be * p2 + σ) =
      (v + lT * ρ + lU * σ) + al * lT * (p1 + p2) := by
    calc v + lT * (al * p1 + ρ) + lU * (be * p2 + σ)
        = (v + lT * ρ + lU * σ) + al * lT * p1 + lU * (be * p2) := by ring
      _ = (v + lT * ρ + lU * σ) + al * lT * (p1 + p2) := by rw [h2]; ring
  rw [e]
  exact (val_iff hMp).mpr ⟨hw.1, hw.2, hp⟩

theorem kind2_facts (hc : C.check = true) {r : ℕ} (h0 : ¬ (C.reg r).kind = 0) (h1 : ¬ (C.reg r).kind = 1) :
    0 < (C.reg r).lT ∧ 0 < (C.reg r).al ∧ 0 < (C.reg r).be ∧
      (C.reg r).al * (C.reg r).lT = (C.reg r).be * (C.reg r).lU ∧ C.L % ((C.reg r).al * (C.reg r).lT) = 0 := by
  obtain ⟨c1, c2⟩ := cost_parts (cost_of hc r)
  rcases c1 with h | ⟨hT, -⟩
  · exact absurd h h0
  rcases c2 with h | ⟨-, ha, hb, hM, hL⟩
  · omega
  exact ⟨hT, ha, hb, hM, hL⟩

theorem kind1_facts (hc : C.check = true) {r : ℕ} (h0 : ¬ (C.reg r).kind = 0) :
    0 < (C.reg r).lT ∧ C.L % (C.reg r).lT = 0 := by
  obtain ⟨c1, -⟩ := cost_parts (cost_of hc r)
  rcases c1 with h | h
  · exact absurd h h0
  · exact h

theorem mem_piece (hc : C.check = true) {r b n r' b' k j : ℕ} :
    (r', b', k, j) ∈ C.piece r b n ↔ r' = r ∧ b' = b ∧ (1 ≤ (C.reg r).kind ∨ k = 0) ∧
      (2 ≤ (C.reg r).kind ∨ j = 0) ∧ C.val r b k j = n := by
  unfold piece val
  by_cases h0 : (C.reg r).kind = 0
  · rw [if_pos h0]
    by_cases h1 : (C.bas r b).v = n
    · rw [if_pos h1, Finset.mem_singleton]
      simp only [Prod.mk.injEq]
      constructor
      · rintro ⟨rfl, rfl, rfl, rfl⟩
        exact ⟨rfl, rfl, Or.inr rfl, Or.inr rfl, by simp [h1]⟩
      · rintro ⟨rfl, rfl, hk, hj, hv⟩
        have hk' : k = 0 := by omega
        have hj' : j = 0 := by omega
        exact ⟨rfl, rfl, hk', hj'⟩
    · rw [if_neg h1]
      simp only [Finset.notMem_empty, false_iff]
      rintro ⟨rfl, rfl, hk, hj, hv⟩
      have hk' : k = 0 := by omega
      have hj' : j = 0 := by omega
      subst hk' hj'
      simp at hv
      exact h1 hv
  rw [if_neg h0]
  by_cases h2 : (C.reg r).kind = 1
  · obtain ⟨hT, -⟩ := kind1_facts hc h0
    rw [if_pos h2]
    by_cases h1 : (C.bas r b).v ≤ n ∧ (C.reg r).lT ∣ (n - (C.bas r b).v)
    · rw [if_pos h1, Finset.mem_singleton]
      simp only [Prod.mk.injEq]
      constructor
      · rintro ⟨rfl, rfl, rfl, rfl⟩
        refine ⟨rfl, rfl, Or.inl (by omega), Or.inr rfl, ?_⟩
        rw [mul_zero, add_zero]
        exact (val_iff hT).mpr ⟨h1.1, h1.2, rfl⟩
      · rintro ⟨rfl, rfl, hk, hj, hv⟩
        have hj' : j = 0 := by omega
        subst hj'
        rw [mul_zero, add_zero] at hv
        exact ⟨rfl, rfl, ((val_iff hT).mp hv).2.2, rfl⟩
    · rw [if_neg h1]
      simp only [Finset.notMem_empty, false_iff]
      rintro ⟨rfl, rfl, -, hj, hv⟩
      have hj' : j = 0 := by omega
      subst hj'
      rw [mul_zero, add_zero] at hv
      have := (val_iff hT).mp hv
      exact h1 ⟨this.1, this.2.1⟩
  rw [if_neg h2]
  obtain ⟨hT, hal, hbe, hM, -⟩ := kind2_facts hc h0 h2
  have hMp : 0 < (C.reg r).al * (C.reg r).lT := Nat.mul_pos hal hT
  simp only [Finset.mem_biUnion, Finset.mem_range]
  constructor
  · rintro ⟨ρ, hρ, σ, hσ, hmem⟩
    unfold sub at hmem
    split_ifs at hmem with hw
    · rw [Finset.mem_image] at hmem
      obtain ⟨⟨p1, p2⟩, hp, he⟩ := hmem
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl, rfl, rfl⟩ := he
      exact ⟨rfl, rfl, Or.inl (by omega), Or.inl (by omega), arith_fwd hM hMp hw hp⟩
    · simp at hmem
  · rintro ⟨h1, h2, -, -, hv⟩
    rw [h1, h2]
    refine ⟨k % (C.reg r).al, Nat.mod_lt _ hal, j % (C.reg r).be, Nat.mod_lt _ hbe, ?_⟩
    rw [split_val hM] at hv
    have hb := (val_iff hMp).mp hv
    unfold sub
    rw [if_pos (And.intro hb.1 hb.2.1), Finset.mem_image]
    refine ⟨(k / (C.reg r).al, j / (C.reg r).be), Finset.HasAntidiagonal.mem_antidiagonal.mpr hb.2.2, ?_⟩
    simp only [Nat.div_add_mod]

theorem mem_Sph (hc : C.check = true) {n r b k j : ℕ} :
    (r, b, k, j) ∈ C.Sph n ↔ C.Valid r b k j ∧ C.val r b k j = n := by
  unfold Sph Valid
  simp only [Finset.mem_biUnion, Finset.mem_range]
  constructor
  · rintro ⟨r', hr', b', hb', h⟩
    obtain ⟨rfl, rfl, hk, hj, hv⟩ := (mem_piece hc).mp h
    exact ⟨⟨hr', hb', hk, hj⟩, hv⟩
  · rintro ⟨⟨hr, hb, hk, hj⟩, hv⟩
    exact ⟨r, hr, b, hb, (mem_piece hc).mpr ⟨rfl, rfl, hk, hj, hv⟩⟩

theorem piece_fst (hc : C.check = true) {r b n : ℕ} {c : ℕ × ℕ × ℕ × ℕ} (h : c ∈ C.piece r b n) :
    c.1 = r ∧ c.2.1 = b := by
  obtain ⟨r', b', k, j⟩ := c
  have := (mem_piece hc).mp h
  exact ⟨this.1, this.2.1⟩

theorem mem_sub {r b n ρ σ : ℕ} {c : ℕ × ℕ × ℕ × ℕ} (hρ : ρ < (C.reg r).al) (hσ : σ < (C.reg r).be)
    (h : c ∈ C.sub r b n ρ σ) : c.2.2.1 % (C.reg r).al = ρ ∧ c.2.2.2 % (C.reg r).be = σ := by
  unfold sub at h
  split_ifs at h
  · rw [Finset.mem_image] at h
    obtain ⟨p, -, rfl⟩ := h
    simp only
    constructor
    · rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hρ]
    · rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hσ]
  · simp at h

theorem card_sub {r b n ρ σ : ℕ} (hal : 0 < (C.reg r).al) (hbe : 0 < (C.reg r).be) :
    (C.sub r b n ρ σ).card = gcnt ((C.reg r).al * (C.reg r).lT)
      ((C.bas r b).v + (C.reg r).lT * ρ + (C.reg r).lU * σ) n := by
  unfold sub gcnt
  split_ifs with hw
  · rw [Finset.card_image_of_injective]
    · simp
    · intro p q h
      have h1 := congrArg (fun x : ℕ × ℕ × ℕ × ℕ => x.2.2.1) h
      have h2 := congrArg (fun x : ℕ × ℕ × ℕ × ℕ => x.2.2.2) h
      simp only at h1 h2
      exact Prod.ext (Nat.eq_of_mul_eq_mul_left hal (Nat.add_right_cancel h1))
        (Nat.eq_of_mul_eq_mul_left hbe (Nat.add_right_cancel h2))
  · rfl

theorem lsum_range (f : ℕ → ℕ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, Finset.sum_range_succ, ih]; simp

theorem card_piece (hc : C.check = true) (r b n : ℕ) : (C.piece r b n).card = C.pcard r b n := by
  unfold piece pcard pcB
  by_cases h0 : (C.reg r).kind = 0
  · rw [if_pos h0, if_pos h0]
    split_ifs <;> simp
  rw [if_neg h0, if_neg h0]
  by_cases h2 : (C.reg r).kind = 1
  · rw [if_pos h2, if_pos h2]
    split_ifs <;> simp
  rw [if_neg h2, if_neg h2]
  obtain ⟨-, hal, hbe, -, -⟩ := kind2_facts hc h0 h2
  rw [Finset.card_biUnion, lsum_range]
  · apply Finset.sum_congr rfl
    intro ρ hρ
    rw [Finset.mem_range] at hρ
    rw [Finset.card_biUnion, lsum_range]
    · apply Finset.sum_congr rfl
      intro σ _
      exact card_sub hal hbe
    · intro s1 hs1 s2 hs2 hne
      rw [Function.onFun, Finset.disjoint_left]
      intro c h1 h2
      have hs1' : s1 < (C.reg r).be := by simpa using hs1
      have hs2' : s2 < (C.reg r).be := by simpa using hs2
      exact hne ((mem_sub hρ hs1' h1).2.symm.trans (mem_sub hρ hs2' h2).2)
  · intro r1 hr1 r2 hr2 hne
    rw [Function.onFun, Finset.disjoint_left]
    intro c h1 h2
    have hr1' : r1 < (C.reg r).al := by simpa using hr1
    have hr2' : r2 < (C.reg r).al := by simpa using hr2
    simp only [Finset.mem_biUnion, Finset.mem_range] at h1 h2
    obtain ⟨s1, hs1, h1⟩ := h1
    obtain ⟨s2, hs2, h2⟩ := h2
    exact hne ((mem_sub hr1' hs1 h1).1.symm.trans (mem_sub hr2' hs2 h2).1)

theorem card_Sph (hc : C.check = true) (n : ℕ) : (C.Sph n).card = C.A n := by
  unfold Sph A
  rw [Finset.card_biUnion, lsum_range]
  · apply Finset.sum_congr rfl
    intro r _
    rw [Finset.card_biUnion, lsum_range]
    · apply Finset.sum_congr rfl
      intro b _
      exact card_piece hc r b n
    · intro b1 _ b2 _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro c h1 h2
      exact hne ((piece_fst hc h1).2.symm.trans (piece_fst hc h2).2)
  · intro r1 _ r2 _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro c h1 h2
    simp only [Finset.mem_biUnion] at h1 h2
    obtain ⟨b1, -, h1⟩ := h1
    obtain ⟨b2, -, h2⟩ := h2
    exact hne ((piece_fst hc h1).1.symm.trans (piece_fst hc h2).1)

theorem ball_mono (n : ℕ) : ball C.adj C.x0 n ⊆ ball C.adj C.x0 (n + 1) := by
  intro x hx
  simp only [ball, Finset.mem_union]
  exact Or.inl hx

theorem sphere_eq (hc : C.check = true) (n : ℕ) :
    ball C.adj C.x0 (n + 1) \ ball C.adj C.x0 n =
      (C.Sph (n + 1)).image (fun c => C.dec c.1 c.2.1 c.2.2.1 c.2.2.2) := by
  ext x
  rw [Finset.mem_sdiff, Finset.mem_image, ball_iff hc, ball_iff hc]
  constructor
  · rintro ⟨⟨r, b, k, j, hv, hle, rfl⟩, hn⟩
    refine ⟨(r, b, k, j), (mem_Sph hc).mpr ⟨hv, ?_⟩, rfl⟩
    by_contra hne
    exact hn ⟨r, b, k, j, hv, by omega, rfl⟩
  · rintro ⟨⟨r, b, k, j⟩, hc', rfl⟩
    obtain ⟨hv, hval⟩ := (mem_Sph hc).mp hc'
    refine ⟨⟨r, b, k, j, hv, hval.le, rfl⟩, ?_⟩
    rintro ⟨r', b', k', j', hv', hle, hd⟩
    obtain ⟨rfl, rfl, rfl, rfl⟩ := dec_inj hc hv' hv hd
    omega

theorem card_step (hc : C.check = true) (n : ℕ) :
    ((ball C.adj C.x0 (n + 1)).card : ℤ) - (ball C.adj C.x0 n).card = C.A (n + 1) := by
  have h1 := Finset.card_sdiff_add_card_eq_card (ball_mono (C := C) n)
  have h2 : (ball C.adj C.x0 (n + 1) \ ball C.adj C.x0 n).card = C.A (n + 1) := by
    rw [sphere_eq hc, Finset.card_image_of_injOn, card_Sph hc]
    rintro ⟨r, b, k, j⟩ h1 ⟨r', b', k', j'⟩ h2 hd
    obtain ⟨hv, -⟩ := (mem_Sph hc).mp h1
    obtain ⟨hv', -⟩ := (mem_Sph hc).mp h2
    obtain ⟨rfl, rfl, rfl, rfl⟩ := dec_inj hc hv hv' hd
    rfl
  omega

theorem gcnt_rec {M w L n : ℕ} (hM : 0 < M) (hML : M ∣ L) (hw : w ≤ n) :
    gcnt M w (n + 2 * L) + gcnt M w n = 2 * gcnt M w (n + L) := by
  obtain ⟨c, rfl⟩ := hML
  unfold gcnt
  have e2 : n + 2 * (M * c) - w = (n - w) + M * (2 * c) := by
    rw [show M * (2 * c) = 2 * (M * c) by ring]; omega
  have e1 : n + M * c - w = (n - w) + M * c := by omega
  rw [e2, e1]
  have d2 : M ∣ (n - w) + M * (2 * c) ↔ M ∣ (n - w) := Nat.dvd_add_left (Dvd.intro _ rfl)
  have d1 : M ∣ (n - w) + M * c ↔ M ∣ (n - w) := Nat.dvd_add_left (Dvd.intro _ rfl)
  have q2 : ((n - w) + M * (2 * c)) / M = (n - w) / M + 2 * c := Nat.add_mul_div_left _ _ hM
  have q1 : ((n - w) + M * c) / M = (n - w) / M + c := Nat.add_mul_div_left _ _ hM
  have t2 : w ≤ n + 2 * (M * c) := by omega
  have t1 : w ≤ n + M * c := by omega
  simp only [d2, d1, q2, q1, t2, t1, hw, true_and]
  split_ifs <;> omega

theorem v_le_vtop (r b : ℕ) : (C.bas r b).v ≤ C.vtop r b := by
  unfold vtop; split_ifs <;> omega

theorem pcard_rec (hc : C.check = true) {r b n : ℕ} (hv : C.vtop r b < n) :
    C.pcard r b (n + 2 * C.L) + C.pcard r b n = 2 * C.pcard r b (n + C.L) := by
  have hvn : (C.bas r b).v < n := lt_of_le_of_lt (v_le_vtop r b) hv
  unfold pcard pcB
  by_cases h0 : (C.reg r).kind = 0
  · rw [if_pos h0, if_pos h0, if_pos h0]
    split_ifs <;> omega
  rw [if_neg h0, if_neg h0, if_neg h0]
  by_cases h2 : (C.reg r).kind = 1
  · rw [if_pos h2, if_pos h2, if_pos h2]
    obtain ⟨hT, hL⟩ := kind1_facts hc h0
    have hd : (C.reg r).lT ∣ C.L := Nat.dvd_of_mod_eq_zero hL
    have e2 : n + 2 * C.L - (C.bas r b).v = (n - (C.bas r b).v) + 2 * C.L := by omega
    have e1 : n + C.L - (C.bas r b).v = (n - (C.bas r b).v) + C.L := by omega
    rw [e2, e1]
    have d2 : (C.reg r).lT ∣ (n - (C.bas r b).v) + 2 * C.L ↔ (C.reg r).lT ∣ (n - (C.bas r b).v) :=
      Nat.dvd_add_left (Dvd.dvd.mul_left hd 2)
    have d1 : (C.reg r).lT ∣ (n - (C.bas r b).v) + C.L ↔ (C.reg r).lT ∣ (n - (C.bas r b).v) :=
      Nat.dvd_add_left hd
    have t2 : (C.bas r b).v ≤ n + 2 * C.L := by omega
    have t1 : (C.bas r b).v ≤ n + C.L := by omega
    have t0 : (C.bas r b).v ≤ n := by omega
    simp only [d2, d1, t2, t1, t0, true_and]
    split_ifs <;> omega
  rw [if_neg h2, if_neg h2, if_neg h2]
  obtain ⟨hT, hal, hbe, -, hL⟩ := kind2_facts hc h0 h2
  have hd : (C.reg r).al * (C.reg r).lT ∣ C.L := Nat.dvd_of_mod_eq_zero hL
  have hMp : 0 < (C.reg r).al * (C.reg r).lT := Nat.mul_pos hal hT
  have hk1 : ¬ (C.reg r).kind ≤ 1 := by omega
  unfold vtop at hv
  rw [if_neg hk1] at hv
  rw [← List.sum_map_add, ← List.sum_map_mul_left]
  congr 1
  apply List.map_congr_left
  intro ρ hρ
  rw [List.mem_range] at hρ
  rw [← List.sum_map_add, ← List.sum_map_mul_left]
  congr 1
  apply List.map_congr_left
  intro σ hσ
  rw [List.mem_range] at hσ
  apply gcnt_rec hMp hd
  have a1 : (C.reg r).lT * ρ ≤ (C.reg r).lT * ((C.reg r).al - 1) := Nat.mul_le_mul_left _ (by omega)
  have a2 : (C.reg r).lU * σ ≤ (C.reg r).lU * ((C.reg r).be - 1) := Nat.mul_le_mul_left _ (by omega)
  omega

theorem A_rec (hc : C.check = true) {V : ℕ}
    (hV : ∀ r < C.regs.length, ∀ b < (C.reg r).bases.length, C.vtop r b ≤ V) {n : ℕ}
    (hn : V < n) : C.A (n + 2 * C.L) + C.A n = 2 * C.A (n + C.L) := by
  unfold A
  rw [← List.sum_map_add, ← List.sum_map_mul_left]
  congr 1
  apply List.map_congr_left
  intro r hr
  rw [List.mem_range] at hr
  rw [← List.sum_map_add, ← List.sum_map_mul_left]
  congr 1
  apply List.map_congr_left
  intro b hb
  rw [List.mem_range] at hb
  exact pcard_rec hc (lt_of_le_of_lt (hV r hr b hb) hn)

end Cfg

theorem zero_of_window {g : ℕ → ℤ} {L N : ℕ} (hL0 : 0 < L) (hrec : ∀ n, N ≤ n → g (n + 2 * L) + g n = 2 * g (n + L))
    (hw : ∀ n, N ≤ n → n < N + 2 * L → g n = 0) : ∀ n, N ≤ n → g n = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rcases Nat.lt_or_ge n (N + 2 * L) with h | h
    · exact hw n hn h
    · obtain ⟨n', rfl⟩ : ∃ n', n = n' + 2 * L := ⟨n - 2 * L, by omega⟩
      have h1 := hrec n' (by omega)
      rw [ih n' (by omega) (by omega), ih (n' + L) (by omega) (by omega)] at h1
      linarith

open PowerSeries in
noncomputable def polyOf : List ℤ → PowerSeries ℤ
  | [] => 0
  | c :: l => PowerSeries.C c + PowerSeries.X * polyOf l

def conv (a : ℕ → ℤ) : List ℤ → ℕ → ℤ
  | [], _ => 0
  | c :: l, 0 => c * a 0
  | c :: l, n + 1 => c * a (n + 1) + conv a l n

open PowerSeries in
theorem coeff_mul_polyOf (a : ℕ → ℤ) (l : List ℤ) (n : ℕ) :
    coeff n (mk a * polyOf l) = conv a l n := by
  induction l generalizing n with
  | nil => simp [polyOf, conv]
  | cons c l ih =>
    rw [polyOf, mul_add, mul_comm (mk a) (C c), mul_left_comm, map_add, coeff_C_mul, coeff_mk]
    cases n with
    | zero => simp [conv]
    | succ n => rw [coeff_succ_X_mul, ih]; simp [conv]

open PowerSeries in
theorem coeff_polyOf (l : List ℤ) (n : ℕ) : coeff n (polyOf l) = l.getD n 0 := by
  induction l generalizing n with
  | nil => simp [polyOf]
  | cons c l ih =>
    cases n with
    | zero => simp [polyOf]
    | succ n => rw [polyOf, map_add, coeff_C, coeff_succ_X_mul, ih]; simp

open PowerSeries in
theorem gf_of_conv (a : ℕ → ℤ) (dl pl : List ℤ) (h : ∀ n, conv a dl n = pl.getD n 0) :
    mk a * polyOf dl = polyOf pl := by
  ext n
  rw [coeff_mul_polyOf, coeff_polyOf, h]

end GalCert

namespace GalCert
namespace Cfg
variable {m : ℕ} [NeZero m] {C : Cfg m}

def vbound (C : Cfg m) (V : ℕ) : Bool :=
  (List.range C.regs.length).all (fun r =>
    (List.range (C.reg r).bases.length).all (fun b => decide (C.vtop r b ≤ V)))

theorem vbound_spec {V : ℕ} (h : C.vbound V = true) :
    ∀ r < C.regs.length, ∀ b < (C.reg r).bases.length, C.vtop r b ≤ V := by
  intro r hr b hb
  have := all_range (all_range h hr) hb
  simpa using this

theorem lin_rec (hc : C.check = true) {V : ℕ} (hV : C.vbound V = true) (cs : List (ℤ × ℕ))
    (hs : ∀ p ∈ cs, 1 ≤ p.2) (n : ℕ) (hn : V ≤ n) :
    (cs.map fun p => p.1 * (C.A (n + 2 * C.L + p.2) : ℤ)).sum +
      (cs.map fun p => p.1 * (C.A (n + p.2) : ℤ)).sum =
      2 * (cs.map fun p => p.1 * (C.A (n + C.L + p.2) : ℤ)).sum := by
  induction cs with
  | nil => simp
  | cons p cs ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 := ih (fun q hq => hs q (List.mem_cons_of_mem _ hq))
    have hp := hs p (List.mem_cons_self ..)
    have h2 := A_rec hc (vbound_spec hV) (n := n + p.2) (by omega)
    rw [show n + p.2 + 2 * C.L = n + 2 * C.L + p.2 by omega,
      show n + p.2 + C.L = n + C.L + p.2 by omega] at h2
    have h3 : (C.A (n + 2 * C.L + p.2) : ℤ) + C.A (n + p.2) = 2 * C.A (n + C.L + p.2) := by
      exact_mod_cast h2
    linear_combination h1 + p.1 * h3

theorem lin_zero (hc : C.check = true) {V : ℕ} (hV : C.vbound V = true) (cs : List (ℤ × ℕ))
    (hs : ∀ p ∈ cs, 1 ≤ p.2)
    (hw : ∀ n < V + 2 * C.L, (cs.map fun p => p.1 * (C.A (n + p.2) : ℤ)).sum = 0) :
    ∀ n, (cs.map fun p => p.1 * (C.A (n + p.2) : ℤ)).sum = 0 := by
  have F := facts C hc
  intro n
  rcases Nat.lt_or_ge n (V + 2 * C.L) with h | h
  · exact hw n h
  · refine zero_of_window (g := fun n => (cs.map fun p => p.1 * (C.A (n + p.2) : ℤ)).sum)
      (L := C.L) (N := V) F.Lpos (fun n hn => lin_rec hc hV cs hs n hn) (fun n _ h2 => hw n h2) n
      (by omega)

end Cfg
end GalCert

namespace GalCert

theorem conv_cs (a : ℕ → ℤ) (l : List ℤ) (k : ℕ) :
    conv a l (k + l.length) = ((List.range l.length).map fun i => l.getD i 0 * a (k + l.length - i)).sum := by
  induction l generalizing k with
  | nil => simp [conv]
  | cons c l ih =>
    rw [List.length_cons, show k + (l.length + 1) = (k + l.length) + 1 by omega, conv, ih,
      List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
    simp only [List.getD_cons_zero, Nat.sub_zero, Function.comp_def, List.getD_cons_succ]
    congr 2
    apply List.map_congr_left
    intro i hi
    rw [List.mem_range] at hi
    congr 2
    omega

def csOf (l : List ℤ) (M : ℕ) : List (ℤ × ℕ) := (List.range l.length).map fun i => (l.getD i 0, M - i)

theorem csOf_pos (l : List ℤ) (M : ℕ) (hM : l.length ≤ M) : ∀ p ∈ csOf l M, 1 ≤ p.2 := by
  intro p hp
  unfold csOf at hp
  rw [List.mem_map] at hp
  obtain ⟨i, hi, rfl⟩ := hp
  rw [List.mem_range] at hi
  simp only
  omega

namespace Cfg
variable {m : ℕ} [NeZero m] {C : Cfg m}

theorem gf_from (hc : C.check = true) {V : ℕ} (hV : C.vbound V = true) (a : ℕ → ℤ)
    (ha : ∀ n, 1 ≤ n → a n = C.A n) (dl pl : List ℤ) (M : ℕ) (hM : dl.length ≤ M)
    (hP : pl.length ≤ M)
    (hw : ∀ n < V + 2 * C.L, ((csOf dl M).map fun p => p.1 * (C.A (n + p.2) : ℤ)).sum = 0)
    (hsmall : ∀ n < M, conv a dl n = pl.getD n 0) :
    PowerSeries.mk a * polyOf dl = polyOf pl := by
  apply gf_of_conv
  intro n
  rcases Nat.lt_or_ge n M with h | h
  · exact hsmall n h
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + M := ⟨n - M, by omega⟩
    rw [List.getD_eq_default _ _ (by omega),
      show k + M = (k + (M - dl.length)) + dl.length by omega, conv_cs]
    have hz := lin_zero hc hV (csOf dl M) (csOf_pos dl M hM) hw k
    unfold csOf at hz
    rw [List.map_map] at hz
    refine Eq.trans ?_ hz
    congr 1
    apply List.map_congr_left
    intro i hi
    rw [List.mem_range] at hi
    simp only [Function.comp_apply]
    rw [ha _ (by omega), show k + (M - dl.length) + dl.length - i = k + (M - i) by omega]

end Cfg
end GalCert

namespace GalCert
namespace Cfg
variable {m : ℕ} [NeZero m] {C : Cfg m}

theorem A_of_list {N : ℕ} {Av : List ℕ} (hAv : (List.range N).map C.Af = Av) {n : ℕ} (hn : n < N) :
    C.A n = Av.getD n 0 := by
  have h3 : n < ((List.range N).map C.Af).length := by simpa using hn
  rw [← hAv, ← Af_eq, List.getD_eq_getElem _ _ h3]
  simp

theorem window_of_list {N : ℕ} {Av : List ℕ} (hAv : (List.range N).map C.Af = Av) (cs : List (ℤ × ℕ))
    (W : ℕ) (hN : ∀ p ∈ cs, W + p.2 ≤ N)
    (hw : ∀ n < W, (cs.map fun p => p.1 * (Av.getD (n + p.2) 0 : ℤ)).sum = 0) :
    ∀ n < W, (cs.map fun p => p.1 * (C.A (n + p.2) : ℤ)).sum = 0 := by
  intro n hn
  refine Eq.trans ?_ (hw n hn)
  congr 1
  apply List.map_congr_left
  intro p hp
  have hlt : n + p.2 < N := by have := hN p hp; omega
  rw [A_of_list hAv hlt]

end Cfg
end GalCert

namespace GalCert
namespace Cfg
variable {m : ℕ} [NeZero m] (C : Cfg m)

/-- The global part of `check`. -/
def head : Bool :=
  decide (0 < C.L) &&
  decide (C.r0 < C.regs.length) && decide (C.b0 < (C.reg C.r0).bases.length) &&
  decide ((C.bas C.r0 C.b0).v = 0) && decide (C.dec C.r0 C.b0 0 0 = C.x0)

/-- The part of `check` for one region. -/
def regOk (r : ℕ) : Bool :=
  okRegCoord (C.reg r) && okCost C.L (C.reg r) && sortedB (C.reg r).bases &&
    (List.range (C.reg r).bases.length).all (fun b => C.okBase r b)

/-- The zone certificates for one source region. -/
def certRow (r1 : ℕ) : Bool :=
  (List.range C.regs.length).all (fun r2 => decide (r1 ≤ r2) || C.hasCert r1 r2)

theorem check_eq : C.check =
    (C.head && (List.range C.regs.length).all C.regOk && (List.range C.regs.length).all C.certRow) := rfl

/-- `check` from its parts, so that the kernel can evaluate each part in its own declaration. -/
theorem check_of_parts (hh : C.head = true) (hr : ∀ r < C.regs.length, C.regOk r = true)
    (hc : ∀ r < C.regs.length, C.certRow r = true) : C.check = true := by
  rw [check_eq]
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range]
  exact ⟨⟨hh, fun r h => hr r h⟩, fun r h => hc r h⟩

/-- Two consecutive blocks of a mapped range, for evaluating `Af` table chunks in separate declarations. -/
theorem rmap_app (f : ℕ → ℕ) (a b c : ℕ) {l1 l2 : List ℕ} (h1 : (List.range' a b).map f = l1)
    (h2 : (List.range' (a + b) c).map f = l2) : (List.range' a (b + c)).map f = l1 ++ l2 := by
  subst h1 h2
  rw [← List.map_append, List.range'_append_1]

end Cfg
end GalCert


namespace P315732
open OMA.S_oeis_a315732

/- Vertices with the same displacement use the same rule after translating
the target vertex index. These maps take the block offsets first and the index last. -/
/-- The six affine coefficients of a transition, in 2-bit fields. -/
def stepTo (r b coef : ℕ) : GalCert.Rule :=
  .f ⟨r, b, coef % 4, (coef >>> 2) % 4, (coef >>> 4) % 4, (coef >>> 6) % 4, (coef >>> 8) % 4, (coef >>> 10) % 4, 0⟩

set_option maxHeartbeats 4000000 in
/-- The low 5 bits select a transition pattern. The remaining 6-bit slots
give region numbers and tile indices. Each tile contains 10 vertices. -/
def moveAt (code i : ℕ) : List GalCert.Rule :=
  let p0 := (code >>> 5) % 64
  let v0 := p0 * 10 + i
  let p1 := (code >>> 11) % 64
  let v1 := p1 * 10 + i
  let p2 := (code >>> 17) % 64
  let v2 := p2 * 10 + i
  let p3 := (code >>> 23) % 64
  let v3 := p3 * 10 + i
  let p4 := (code >>> 29) % 64
  let v4 := p4 * 10 + i
  let p5 := (code >>> 35) % 64
  let v5 := p5 * 10 + i
  match code % 32 with
  | 0 => [.s v0 0, .s v0 0, .s v0 0, .s v0 0]
  | 1 => [.s v0 0, .s v0 0]
  | 2 => [stepTo p0 v1 0, stepTo p0 v1 17]
  | 3 => [stepTo p0 v1 0]
  | 4 => [.s v0 0]
  | 5 => [stepTo p0 v1 0, stepTo p2 v3 1]
  | 6 => [stepTo p0 v1 0, stepTo p0 v1 1088]
  | 7 => [stepTo p0 v1 16, stepTo p0 v1 33]
  | 8 => [stepTo p0 v1 0, stepTo p2 v3 64]
  | 9 => [stepTo p0 v1 16, stepTo p0 v1 33, .s v2 0, .s v2 0]
  | 10 => [stepTo p0 v1 0, stepTo p0 v1 17, .s v1 0, .s v1 0]
  | 11 => [stepTo p0 v1 0, .s v1 0, stepTo p0 v1 20, .s v1 0]
  | 12 => [stepTo p0 v1 0, stepTo p2 v1 1]
  | 13 => [stepTo p0 v1 16, .s v2 0, stepTo p0 v1 36, .s v2 0]
  | 14 => [stepTo p0 v1 0, .s v2 0, stepTo p0 v1 20, .s v2 0]
  | 15 => [stepTo p0 v1 0, stepTo p0 v1 17, .s v2 0, .s v2 0]
  | 16 => [stepTo p0 v1 16, .s v1 0, stepTo p0 v1 36, .s v1 0]
  | 17 => [stepTo p0 v1 0, .s v2 0]
  | 18 => [stepTo p0 v1 1024, stepTo p0 v1 2112]
  | 19 => [stepTo p0 v1 0, .s v2 0, stepTo p3 v1 4, .s v2 0]
  | 20 => [stepTo p0 v1 16, stepTo p0 v1 33, .s v1 0, .s v1 0]
  | 21 => [stepTo p0 v1 0, stepTo p2 v1 64]
  | 22 => [stepTo p0 v1 0, .s v1 0]
  | 23 => [stepTo p0 v1 0, stepTo p0 v1 1088, .s v2 0, .s v2 0]
  | 24 => [stepTo p0 v1 1024, stepTo p0 v1 2112, .s v2 0, .s v2 0]
  | 25 => [stepTo p0 v1 0, stepTo p2 v1 1, .s v1 0, .s v1 0]
  | 26 => [stepTo p0 v1 0, stepTo p2 v1 1, stepTo p3 v4 4, .s v5 0]
  | 27 => [stepTo p0 v1 0, stepTo p2 v3 1, stepTo p4 v1 4, .s v5 0]
  | _ => []

def changeEdge (e : ℕ) : GalCert.Rule → GalCert.Rule
  | .s b _ => .s b e
  | .f t => .f { t with e := e }

/-- Subtracting a common distance offset leaves just 27 distinct tile profiles.
Each 10-bit entry gives a relative distance in 4 bits, the outgoing edge
leading back in 3 bits and its reverse edge in 3 bits. Index 7 selects an explicit predecessor for a boundary case. -/
def tileAt (x y : ℤ) (d0 d1 d2 d3 d4 d5 d6 : ℕ) (offset profile : ℕ)
    (other : List (List GalCert.Rule) := []) : List (GalCert.Base 10) :=
  let patterns : List ℕ := [659248560782188795803062280832, 680408128470273473844015940921, 796772354239753342685521904149, 796792885910932836995187611264, 379200496399543053167906559264, 99423496260122794714676366643, 793075455540440648611240872466, 400226004517053840255670732086, 677929828306852524342639067447, 658009410635465358366051966592, 796772070897656284115635798326, 796772354239753342685236691061, 796657486108455411920386955904, 796792885910932678373455025792, 379200496806524593025343330592, 678762778989777632092776219960, 680408128470273421067457512761, 679168978323423057107546947896, 658009013956301369047147388192, 659248560782188795803062280304, 379200496417990044631732360480, 139037577924633946036236489012, 400226004517451282923022107959, 792939772395866164966554111283, 793075455540440525345561807154, 99423496278587800577011649843, 400226004517107883451199178038]
  let word := patterns.getD profile 0
  (List.finRange 10).map fun i =>
    let edges := (adj i).map fun a =>
      let act :=
        if a.1 = -1 ∧ a.2.1 = -1 then d0 else
        if a.1 = -1 ∧ a.2.1 = 0 then d1 else
        if a.1 = 0 ∧ a.2.1 = -1 then d2 else
        if a.1 = 0 ∧ a.2.1 = 0 then d3 else
        if a.1 = 0 ∧ a.2.1 = 1 then d4 else
        if a.1 = 1 ∧ a.2.1 = 0 then d5 else
        d6
      moveAt act a.2.2.val
    let bits := word >>> (10 * i.val)
    let k := (bits >>> 4) % 8
    let e := (bits >>> 7) % 8
    let pred := if k = 7 then other.getD e [] else (edges.getD k []).map (changeEdge e)
    ⟨x, y, i, offset + bits % 16, edges, pred⟩

set_option maxRecDepth 100000 in
def regsData : List (GalCert.Region 10) := [
  ⟨0, 0, 0, 0, 0, [(1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0)], 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    tileAt 0 0 2499 8515 4547 4 4899 131 6947 0 21 [[.f ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩]]⟩,
  ⟨1, -4, -1, 0, 0, [(1, -4, 0), (-1, 4, 0), (-4, -1, 17)], -4, -1, 17, 17, 0, 0, 0, 0, 10, 0, 0, 0,
    tileAt (-4) (-1) 2530 9222 4578 1 4196693 1704332 4198741 7 22⟩,
  ⟨0, 0, 0, 0, 0, [(1, 4, 0), (-1, -4, 0), (4, -1, 1), (-4, 1, -17)], 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    tileAt 4 (-1) 14787 16835 18883 4 6275 515 8323 7 8⟩,
  ⟨1, 8, -2, 0, 0, [(1, 4, 0), (-1, -4, 0), (4, -1, 34)], 4, -1, 34, 34, 0, 0, 0, 0, 20, 0, 0, 0,
    tileAt 8 (-2) 2503 27074 4551 1 61215301 546 69605957 17 8 ++
    tileAt 12 (-3) 14791 16839 18887 33 4706 2594 6754 27 8⟩,
  ⟨0, 0, 0, 0, 0, [(0, 1, 0), (0, -1, 0), (1, 0, 1), (-1, 0, -5)], 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    tileAt 1 0 4547 3 8643 4 6947 36 11043 1 23 ++
    tileAt 2 0 8643 4 12739 36 11043 68 15139 2 24 ++
    tileAt 3 0 12739 36 16835 68 15139 100 195 3 6 ++
    tileAt 4 0 16835 68 67 100 195 132 643 4 6 ++
    tileAt 5 0 67 100 515 132 643 163 675 5 6⟩,
  ⟨1, 5, 0, 0, 0, [(0, 1, 0), (0, -1, 0), (1, 0, 6)], 1, 0, 6, 5, 0, 0, 0, 0, 5, 0, 0, 0,
    tileAt 6 0 35914245 8342 578 1 674 33 2722 6 6 ++
    tileAt 7 0 578 1 2626 33 2722 65 4770 7 6 ++
    tileAt 8 0 2626 33 4674 65 4770 97 6818 8 6 ++
    tileAt 9 0 4674 65 6722 97 6818 129 8866 9 6 ++
    tileAt 10 0 6722 97 8770 129 8866 1 679 10 6⟩,
  ⟨0, 0, 0, 0, 0, [(-1, 4, 0), (1, -4, 0), (4, 1, 1), (-4, -1, -17)], 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    tileAt 4 1 4227 15139 6275 4 19235 643 21283 7 9⟩,
  ⟨1, 8, 2, 0, 0, [(-1, 4, 0), (1, -4, 0), (4, 1, 34)], 4, 1, 34, 34, 0, 0, 0, 0, 20, 0, 0, 0,
    tileAt 8 2 53349032 27426 61739688 1 4903 706 6951 17 9 ++
    tileAt 12 3 2790 15143 4838 33 19239 2754 21287 27 9⟩,
  ⟨0, 0, 0, 0, 0, [(-1, -4, 0), (1, 4, 0), (-4, 1, 1), (4, -1, -17)], 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    tileAt (-4) 1 323 899 2371 4 4963 771 7011 8 14⟩,
  ⟨1, -4, 1, 0, 0, [(-1, -4, 0), (1, 4, 0), (-4, 1, 34)], -4, 1, 34, 17, 0, 0, 0, 0, 10, 0, 0, 0,
    tileAt (-8) 2 4066252 930 4068300 1 4978 834 7026 18 14⟩,
  ⟨0, 0, 0, 0, 0, [(0, -1, 0), (0, 1, 0), (-1, 0, 1), (1, 0, -5)], 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    tileAt (-5) 0 7171 8547 9219 4 899 36 259 5 5 ++
    tileAt (-4) 0 9219 4 35 36 259 68 771 4 5 ++
    tileAt (-3) 0 35 36 387 68 771 100 803 3 5 ++
    tileAt (-2) 0 387 68 451 100 803 132 2851 2 5 ++
    tileAt (-1) 0 451 100 2499 132 2851 3 4899 1 25⟩,
  ⟨1, -5, 0, 0, 0, [(0, -1, 0), (0, 1, 0), (-1, 0, 6)], -1, 0, 6, 5, 0, 0, 0, 0, 5, 0, 0, 0,
    tileAt (-10) 0 7175 129 9223 1 962 33 3010 10 5 ++
    tileAt (-9) 0 9223 1 1026 33 3010 65 5058 9 5 ++
    tileAt (-8) 0 1026 33 3074 65 5058 97 7106 8 5 ++
    tileAt (-7) 0 3074 65 5122 97 7106 129 9154 7 5 ++
    tileAt (-6) 0 5122 97 7170 129 9154 342 3933068 6 5⟩,
  ⟨0, 0, 0, 0, 0, [(-2, -8, 1), (1, -4, 1), (2, 8, -14), (-1, 4, -1)], 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    tileAt (-3) (-1) 4579 35 8675 4 4419 451 6467 6 15⟩,
  ⟨1, -4, -1, 0, 0, [(-2, -8, 15), (1, -4, 1), (-1, 4, -1)], -2, -8, 15, 16, 0, 0, 0, 0, 10, 0, 0, 0,
    tileAt (-7) (-2) 4583 39 8679 1 5126 482 7174 16 15⟩,
  ⟨1, 8, -2, 0, 0, [(1, -4, 2), (-2, -8, 1), (2, 8, -14)], 1, -4, 2, 16, 0, 0, 0, 0, 20, 0, 0, 0,
    tileAt (-2) (-1) 8678 1311121 12774 1 1579345 33 1712465 5 16 [[.s 4 1, .s 104 3], [.f ⟨10, 40, 0, 0, 0, 0, 0, 0, 0⟩, .s 120 2]] ++
    tileAt (-1) (-1) 12774 1 16870 33 1712465 65 393228 5 1 ++
    tileAt 0 (-1) 16870 33 20966 65 393228 129 2228364 5 1 ++
    tileAt 1 (-2) 18918 20966 25062 97 129 161 193 15 1 ++
    tileAt 1 (-1) 20966 65 97 129 2228364 193 2492549 5 1 ++
    tileAt 2 (-2) 25062 97 27110 161 193 225 257 15 1 ++
    tileAt 2 (-1) 97 129 161 193 2492549 257 10883205 5 1 ++
    tileAt 3 (-2) 27110 161 29158 225 257 289 8781893 15 1 ++
    tileAt 3 (-1) 161 193 225 257 10883205 8781893 19273861 6 17 ++
    tileAt 4 (-2) 29158 225 31206 289 8781893 353 10617349 15 1 ++
    tileAt 5 (-3) 4594 31206 8690 321 353 1 385 25 1 ++
    tileAt 5 (-2) 31206 289 321 353 10617349 385 36045381 15 1 ++
    tileAt 6 (-2) 321 353 1 385 36045381 417 52824645 15 1 ++
    tileAt 7 (-2) 1 385 33 417 52824645 98 61215301 16 17⟩,
  ⟨2, -4, -1, 8, -2, [(-2, -8, 15), (1, -4, 2)], -2, -8, 15, 16, 1, -4, 2, 16, 10, 20, 2, 1,
    tileAt (-6) (-2) 128 1442223 192 0 1711127 32 1844247 15 16 [[.s 4 1, .s 4 1, .s 114 3, .s 114 3], [.f ⟨32, 40, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨32, 40, 0, 0, 0, 1, 0, 1, 0⟩, .s 130 2, .s 130 2]] ++
    tileAt (-5) (-2) 192 0 256 32 1844247 64 1966127 15 1 ++
    tileAt (-4) (-2) 256 32 320 64 1966127 128 383444976026 15 1 ++
    tileAt (-3) (-3) 288 320 384 96 128 160 192 25 1 ++
    tileAt (-3) (-2) 320 64 96 128 383444976026 192 459 15 1 ++
    tileAt (-2) (-3) 384 96 416 160 192 224 256 25 1 ++
    tileAt (-2) (-2) 96 128 160 192 459 256 2507 15 1 ++
    tileAt (-1) (-3) 416 160 448 224 256 288 320 25 1 ++
    tileAt (-1) (-2) 160 192 224 256 2507 320 4555 15 1 ++
    tileAt 0 (-3) 448 224 480 288 320 384 6603 25 1 ++
    tileAt 0 (-2) 224 256 288 320 4555 6603 8651 15 1 ++
    tileAt 1 (-4) 64 480 128 352 384 0 416 35 1 ++
    tileAt 1 (-3) 480 288 352 384 6603 416 10699 25 1 ++
    tileAt 2 (-3) 352 384 0 416 10699 448 14795 25 1 ++
    tileAt 3 (-3) 0 416 32 448 14795 480 18891 25 1 ++
    tileAt 4 (-3) 32 448 64 480 18891 1462734 1595854 25 1⟩,
  ⟨0, 0, 0, 0, 0, [(0, -5, 1), (2, 8, 1), (0, 5, -5), (-2, -8, -2)], 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    tileAt 5 (-1) 18883 67 22979 4 8323 579 163 8 10⟩,
  ⟨1, 8, -2, 0, 0, [(0, -5, 6), (2, 8, 1), (-2, -8, -2)], 0, -5, 6, 10, 0, 0, 0, 0, 20, 0, 0, 0,
    tileAt 9 (-2) 4551 98 8647 1 69605957 610 77996613 18 10 ++
    tileAt 13 (-3) 18887 2146 22983 33 6754 8802 10850 28 10⟩,
  ⟨1, 5, 0, 0, 0, [(2, 8, 3), (0, -5, 1), (0, 5, -5)], 2, 8, 3, 10, 0, 0, 0, 0, 5, 0, 0, 0,
    tileAt 6 (-1) 2513352 524817 10904008 1 162 33 2210 9 11 [[.s 2 2, .s 40 4], [.f ⟨16, 5, 0, 0, 0, 0, 0, 0, 3⟩, .s 42 4]] ++
    tileAt 7 (-1) 10904008 1 19294664 33 2210 65 4258 10 2 ++
    tileAt 8 (-1) 19294664 33 27656296 65 4258 97 6306 11 2 ++
    tileAt 9 (-1) 27656296 65 44433960 97 6306 129 8354 12 2 ++
    tileAt 10 (-1) 44433960 97 614 129 8354 1 167 13 2⟩,
  ⟨2, 8, -2, 5, 0, [(0, -5, 6), (2, 8, 3)], 0, -5, 6, 10, 2, 8, 3, 10, 20, 5, 1, 4,
    tileAt 10 (-2) 8660 655919 12756 0 1188430 32 524877 19 11 [[.s 2 2, .s 2 2, .s 50 4, .s 50 4], [.f ⟨17, 5, 0, 0, 0, 0, 0, 0, 3⟩, .f ⟨17, 5, 1, 0, 1, 0, 0, 0, 3⟩, .s 52 4, .s 52 4]] ++
    tileAt 11 (-2) 12756 0 934345 32 524877 64 789069 20 2 ++
    tileAt 12 (-2) 934345 32 1050735 64 789069 96 922189 21 2 ++
    tileAt 13 (-2) 1050735 64 1182255 96 922189 160 1055309 22 2 ++
    tileAt 14 (-3) 22985 1182255 156105 128 160 192 0 29 11 [[.s 42 2, .s 42 2, .s 90 4, .s 90 4], [.f ⟨17, 15, 0, 0, 0, 0, 0, 0, 3⟩, .f ⟨17, 15, 1, 0, 1, 0, 0, 0, 3⟩, .s 92 4, .s 92 4]] ++
    tileAt 14 (-2) 1182255 96 128 160 1055309 0 1188429 23 2 ++
    tileAt 15 (-3) 156105 128 289225 192 0 224 32 30 2 ++
    tileAt 16 (-3) 289225 192 393321 224 32 256 64 31 2 ++
    tileAt 17 (-3) 393321 224 655913 256 64 288 96 32 2 ++
    tileAt 18 (-3) 655913 256 0 288 96 128 160 33 2⟩,
  ⟨0, 0, 0, 0, 0, [(2, -8, 1), (0, 5, 1), (-2, 8, -2), (0, -5, -5)], 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    tileAt 5 1 6275 195 8323 4 21283 675 25379 8 12⟩,
  ⟨1, 5, 0, 0, 0, [(2, -8, 3), (0, 5, 1), (0, -5, -5)], 2, -8, 3, 10, 0, 0, 0, 0, 5, 0, 0, 0,
    tileAt 6 1 663692 524945 162 1 11428645 33 19819301 9 13 [[.s 3 2, .s 41 4], [.f ⟨20, 6, 0, 0, 0, 0, 0, 0, 3⟩, .s 43 4], [.s 1 3, .s 44 4]] ++
    tileAt 7 1 162 1 2210 33 19819301 65 28180709 10 3 ++
    tileAt 8 1 2210 33 4258 65 28180709 97 36569797 11 3 ++
    tileAt 9 1 4258 65 6306 97 36569797 129 738 12 3 ++
    tileAt 10 1 6306 97 8354 129 738 1 2786 13 3⟩,
  ⟨1, 8, 2, 0, 0, [(0, 5, 6), (2, -8, 1), (-2, 8, -2)], 0, 5, 6, 10, 0, 0, 0, 0, 20, 0, 0, 0,
    tileAt 9 2 61739688 226 70130344 1 6951 742 11047 18 12 ++
    tileAt 13 3 4838 2274 6886 33 21287 10982 25383 28 12⟩,
  ⟨2, 5, 0, 8, 2, [(2, -8, 3), (0, 5, 6)], 2, -8, 3, 10, 0, 5, 6, 10, 5, 20, 4, 1,
    tileAt 10 2 1055407 525006 1188527 0 797485 32 15152 19 13 [[.s 3 2, .s 41 4, .s 3 2, .s 41 4], [.f ⟨22, 6, 0, 0, 0, 0, 0, 0, 3⟩, .s 43 4, .f ⟨22, 6, 0, 1, 1, 0, 0, 0, 3⟩, .s 43 4], [.s 1 3, .s 44 4, .s 1 3, .s 44 4]] ++
    tileAt 11 2 1188527 0 656041 32 15152 64 1050862 20 3 ++
    tileAt 12 2 656041 32 789161 64 1050862 96 1182414 21 3 ++
    tileAt 13 2 789161 64 922281 96 1182414 128 160 22 3 ++
    tileAt 14 2 922281 96 1055401 128 160 0 192 23 3 ++
    tileAt 14 3 96 1182414 128 160 156461 192 289581 29 13 [[.s 53 2, .s 91 4, .s 53 2, .s 91 4], [.f ⟨22, 16, 0, 0, 0, 0, 0, 0, 3⟩, .s 93 4, .f ⟨22, 16, 0, 1, 1, 0, 0, 0, 3⟩, .s 93 4], [.s 51 3, .s 94 4, .s 51 3, .s 94 4]] ++
    tileAt 15 3 128 160 0 192 289581 224 393453 30 3 ++
    tileAt 16 3 0 192 32 224 393453 256 525005 31 3 ++
    tileAt 17 3 32 224 64 256 525005 288 0 32 3 ++
    tileAt 18 3 64 256 96 288 0 160 32 33 3⟩,
  ⟨0, 0, 0, 0, 0, [(1, 4, 1), (-2, 8, 1), (-1, -4, -1), (2, -8, -14)], 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    tileAt (-3) 1 2371 259 4419 4 7011 803 11107 7 18⟩,
  ⟨1, 8, 2, 0, 0, [(1, 4, 2), (-2, 8, 1), (2, -8, -14)], 1, 4, 2, 16, 0, 0, 0, 0, 20, 0, 0, 0,
    tileAt (-2) 1 1315153 1442577 1579345 1 11106 33 15202 6 19 [[.f ⟨10, 34, 0, 0, 0, 0, 0, 0, 2⟩, .s 104 5]] ++
    tileAt (-1) 1 1579345 1 1712465 33 15202 65 19298 6 0 ++
    tileAt 0 1 1712465 33 917516 65 19298 97 129 6 0 ++
    tileAt 1 1 917516 65 2883724 97 129 161 193 6 0 ++
    tileAt 1 2 65 19298 97 129 23394 193 27490 16 0 ++
    tileAt 2 1 2883724 97 3016840 161 193 225 257 6 0 ++
    tileAt 2 2 97 129 161 193 27490 257 29538 16 0 ++
    tileAt 3 1 3016840 161 11407496 225 257 9306309 289 6 0 ++
    tileAt 3 2 161 193 225 257 29538 289 31586 16 0 ++
    tileAt 4 2 225 257 9306309 289 31586 321 353 16 0 ++
    tileAt 5 2 9306309 289 11272837 321 353 385 1 16 0 ++
    tileAt 5 3 289 31586 321 353 7015 1 11111 26 0 ++
    tileAt 6 2 11272837 321 44958376 385 1 417 33 16 0 ++
    tileAt 7 2 44958376 385 53349032 417 33 226 65 16 0⟩,
  ⟨1, -4, 1, 0, 0, [(-2, 8, 15), (1, 4, 1), (-1, -4, -1)], -2, 8, 15, 16, 0, 0, 0, 0, 10, 0, 0, 0,
    tileAt (-7) 2 4068300 290 4070348 1 7026 870 11122 17 18⟩,
  ⟨2, 8, 2, -4, 1, [(1, 4, 2), (-2, 8, 15)], 1, 4, 2, 16, -2, 8, 15, 16, 20, 10, 1, 2,
    tileAt (-6) 2 261495763 1573710 261759955 0 160 32 224 16 19 [[.f ⟨30, 44, 0, 0, 0, 0, 0, 0, 2⟩, .s 114 5, .f ⟨31, 44, 0, 1, 0, 0, 0, 0, 2⟩, .s 114 5]] ++
    tileAt (-5) 2 261759955 0 245105555 32 224 64 288 16 0 ++
    tileAt (-4) 2 245105555 32 77463827 64 288 96 128 16 0 ++
    tileAt (-3) 2 77463827 64 426371056411 96 128 160 192 16 0 ++
    tileAt (-3) 3 64 288 96 128 352 192 416 26 0 ++
    tileAt (-2) 2 426371056411 96 810 160 192 224 256 16 0 ++
    tileAt (-2) 3 96 128 160 192 416 256 448 26 0 ++
    tileAt (-1) 2 810 160 2858 224 256 288 320 16 0 ++
    tileAt (-1) 3 160 192 224 256 448 320 480 26 0 ++
    tileAt 0 2 2858 224 4906 288 320 9002 352 16 0 ++
    tileAt 0 3 224 256 288 320 480 352 384 26 0 ++
    tileAt 1 3 288 320 9002 352 384 416 0 26 0 ++
    tileAt 1 4 320 480 352 384 96 0 160 36 0 ++
    tileAt 2 3 9002 352 13098 416 0 448 32 26 0 ++
    tileAt 3 3 13098 416 17194 448 32 480 64 26 0 ++
    tileAt 4 3 17194 448 1329967 480 64 1596207 96 26 0⟩,
  ⟨0, 0, 0, 0, 0, [(0, 5, 1), (-1, -4, 1), (0, -5, -5), (1, 4, -1)], 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    tileAt (-5) 1 8547 9155 323 4 2915 259 4963 9 20⟩,
  ⟨1, -4, 1, 0, 0, [(0, 5, 6), (-1, -4, 1), (1, 4, -1)], 0, 5, 6, 5, 0, 0, 0, 0, 10, 0, 0, 0,
    tileAt (-9) 2 4064204 9186 4066252 1 2930 290 4978 19 20⟩,
  ⟨1, -5, 0, 0, 0, [(-1, -4, 2), (0, 5, 1), (0, -5, -5)], -1, -4, 2, 5, 0, 0, 0, 0, 5, 0, 0, 0,
    tileAt (-10) 1 8551 129 354 1 9190 33 4064181 14 4 ++
    tileAt (-9) 1 354 1 2402 33 4064181 65 12452136 13 4 ++
    tileAt (-8) 1 2402 33 4450 65 12452136 97 20841288 12 4 ++
    tileAt (-7) 1 4450 65 6498 97 20841288 129 29229928 11 4 ++
    tileAt (-6) 1 6498 97 8546 129 29229928 918 37620584 10 4⟩,
  ⟨2, -4, 1, -5, 0, [(0, 5, 6), (-1, -4, 2)], 0, 5, 6, 5, -1, -4, 2, 5, 10, 5, 1, 2,
    tileAt (-14) 2 976 128 3024 0 128 32 948 24 4 ++
    tileAt (-13) 2 3024 0 5072 32 948 64 131369 23 4 ++
    tileAt (-12) 2 5072 32 7120 64 131369 96 262985 22 4 ++
    tileAt (-11) 2 7120 64 9168 96 262985 128 394104 21 4 ++
    tileAt (-10) 2 9168 96 971 128 394104 938 527224 20 4⟩,
  ⟨2, -5, 0, -4, -1, [(-1, 4, 1), (0, -5, 1)], -1, 4, 1, 5, 0, -5, 1, 5, 5, 10, 2, 1,
    tileAt (-9) (-1) 96 128 128 0 2410 32 4458 12 7 ++
    tileAt (-8) (-1) 128 0 48 32 4458 64 6506 11 7 ++
    tileAt (-7) (-1) 48 32 131502 64 6506 96 8554 10 7 ++
    tileAt (-6) (-1) 131502 64 262638 96 8554 128 1442137 9 7 ++
    tileAt (-5) (-1) 262638 96 395758 128 1442137 43 1444185 8 26 [[.f ⟨1, 7, 0, 0, 0, 0, 0, 0, 0⟩, .s 5 0, .f ⟨1, 7, 0, 1, 1, 0, 0, 0, 0⟩, .s 5 0]]⟩]

/- A separating combination takes one or two inequalities from the first region
and one from the second. The indices come first and missing weights are one. -/
def gap (i j : ℕ) (u : ℕ := 1) (v : ℕ := 1) : List (Bool × ℕ × ℕ) :=
  [(false, i, u), (true, j, v)]

def wedge (i j k : ℕ) (u : ℕ := 1) (v : ℕ := 1) (w : ℕ := 1) : List (Bool × ℕ × ℕ) :=
  [(false, i, u), (false, j, v), (true, k, w)]

/- Row i contains only the certificates separating i from regions j < i.
   For the reverse ordering, swap the hypotheses in no_two_zones. -/
set_option maxRecDepth 100000 in
def certsData : List (List (List (Bool × ℕ × ℕ))) :=
  -- Each pair of regions selects one of these separating inequalities.
  -- Row r holds r indices of 7 bits each, starting with column 0 at the low end.
  let choices : List (List (Bool × ℕ × ℕ)) := [gap 1 0, gap 0 0, gap 1 1, gap 0 2, gap 0 1, gap 0 0 1 2, gap 0 1 1 2, gap 1 1 1 2, gap 0 0 1 5, gap 0 1 1 5, gap 1 0 1 2, gap 0 0 2, gap 1 0 1 5, gap 1 1 1 5, wedge 0 1 1 8 5 5, gap 2 2, wedge 0 2 1 4, wedge 0 1 0 1 2 16, wedge 0 1 1 1 2 16, wedge 0 1 0 2 1 16, wedge 0 1 1 2 1 16, wedge 0 1 0 16 5 10, wedge 0 1 0 5 16 10, wedge 0 1 1 5 8 5, gap 0 3, wedge 0 1 1 5 16 10, gap 0 1 2, wedge 0 1 0 5 8 5, wedge 0 2 2 8 15 17, wedge 0 2 2 1 4, wedge 0 1 0 8 5 5, gap 2 3, gap 1 2, wedge 0 1 1 16 5 10, gap 2 1, wedge 0 2 1 15 8 17, wedge 0 2 1 4 1 17, wedge 0 2 2 1 4 17, gap 2 0, wedge 0 2 0 4, gap 1 3 1 5, wedge 0 1 0 5 16 5, gap 0 3 1 5, wedge 0 1 0 10 5 16, gap 2 0 2, wedge 0 1 0 16 10 5, wedge 0 1 2 1 2 16, gap 0 2 1 5, wedge 0 1 3 2 1 16, wedge 0 1 0 10 16 5, wedge 0 1 1 10 16 5, wedge 0 2 1 1 4 17, wedge 0 2 3 4 1 17, wedge 0 2 0 1 4 17, wedge 1 2 0 15 8 17, wedge 1 2 0 4, gap 1 2 1 5, gap 2 0 1 2, gap 2 1 1 2, gap 0 3 1 2, gap 0 2 1 2, wedge 0 1 1 5 16 5, wedge 0 1 0 16 5 5, gap 2 1 2, gap 0 3 2, gap 0 2 2, wedge 0 1 1 10 5 16, wedge 0 1 0 5 10 16, gap 3 0 2, wedge 0 1 1 16 10 5, wedge 0 2 2 4 1 17, wedge 0 1 2 2 1 16, wedge 0 1 3 1 2 16]
  let rows : List ℕ := [0, 70, 3635, 511539, 33820322, 8355319458, 1246688233396, 137586130077620, 15887025272249141, 2249672440448015157, 148743327705786342310, 36747083569945536748454, 2741389515884203092295982, 60769828857386403478192430, 7894913741894325595850048071, 1030026882514293775119549546798, 633826670873952564556840685743, 15577524402275356838156045828346031, 2118498953249219994332859834889768120, 276495000647664776920830024584140017839, 170143554386310274897124991827945341736, 4181559867590591263281044629564334369293096, 568680232552816554069562567640304340127204266, 74221061580577504406294151456003311426272117544, 45672615947750590090613807406304529181793387824, 1122478929870186760505372773571982616227567053636912, 152653937543554698385975896620525481329367196620587720, 19923564510186425345419016725727591369659836155440465200, 12260064584896046880821396229185143897180950622067756842, 301313143395999001267745953677249637913279697001868376936234, 40977729334614717975260869270930830286098027305472833232063912, 5348191124437315636004917589263849371979183385657883095235301162, 3291030442153536534691523644157151255327819287909615727796469944]
  rows.zipIdx.map fun p => (List.range p.2).map fun k =>
    choices.getD ((p.1 >>> (7 * k)) % 128) []

def cfg : GalCert.Cfg 10 := ⟨adj, (0, 0, 9), 20, regsData, certsData, 0, 9⟩

set_option maxRecDepth 100000 in
theorem hh : cfg.head = true := by decide +kernel

/- Each region satisfies the local conditions and is separated from every other region. -/
noncomputable def rowOK (r : ℕ) : Bool := cfg.regOk r && cfg.certRow r

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem part0 : (List.range' 0 5).all rowOK = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem part5 : (List.range' 5 2).all rowOK = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem part7 : (List.range' 7 4).all rowOK = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem part11 : (List.range' 11 3).all rowOK = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem zone14at0 : (List.range' 0 20).all (cfg.okBase 14) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem zone14at20 : (List.range' 20 20).all (cfg.okBase 14) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem zone14at40 : (List.range' 40 20).all (cfg.okBase 14) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem zone14at60 : (List.range' 60 20).all (cfg.okBase 14) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem zone14at80 : (List.range' 80 20).all (cfg.okBase 14) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem zone14at100 : (List.range' 100 20).all (cfg.okBase 14) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem zone14at120 : (List.range' 120 20).all (cfg.okBase 14) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem part14 : (List.range' 14 1).all rowOK = true := by
  change (rowOK 14 && true) = true
  rw [Bool.and_true, rowOK, Bool.and_eq_true, GalCert.Cfg.regOk, Bool.and_eq_true]
  refine ⟨⟨by decide +kernel, ?_⟩, by decide +kernel⟩
  have h : List.range (cfg.reg 14).bases.length =
      (List.range' 0 20) ++ (List.range' 20 20) ++ (List.range' 40 20) ++ (List.range' 60 20) ++ (List.range' 80 20) ++ (List.range' 100 20) ++ (List.range' 120 20) := by decide +kernel
  rw [h]
  simp only [List.all_append, zone14at0, zone14at20, zone14at40, zone14at60, zone14at80, zone14at100, zone14at120, Bool.and_true]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem zone15at0 : (List.range' 0 20).all (cfg.okBase 15) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem zone15at20 : (List.range' 20 20).all (cfg.okBase 15) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem zone15at40 : (List.range' 40 20).all (cfg.okBase 15) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem zone15at60 : (List.range' 60 20).all (cfg.okBase 15) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem zone15at80 : (List.range' 80 20).all (cfg.okBase 15) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem zone15at100 : (List.range' 100 20).all (cfg.okBase 15) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem zone15at120 : (List.range' 120 20).all (cfg.okBase 15) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem zone15at140 : (List.range' 140 20).all (cfg.okBase 15) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem part15 : (List.range' 15 1).all rowOK = true := by
  change (rowOK 15 && true) = true
  rw [Bool.and_true, rowOK, Bool.and_eq_true, GalCert.Cfg.regOk, Bool.and_eq_true]
  refine ⟨⟨by decide +kernel, ?_⟩, by decide +kernel⟩
  have h : List.range (cfg.reg 15).bases.length =
      (List.range' 0 20) ++ (List.range' 20 20) ++ (List.range' 40 20) ++ (List.range' 60 20) ++ (List.range' 80 20) ++ (List.range' 100 20) ++ (List.range' 120 20) ++ (List.range' 140 20) := by decide +kernel
  rw [h]
  simp only [List.all_append, zone15at0, zone15at20, zone15at40, zone15at60, zone15at80, zone15at100, zone15at120, zone15at140, Bool.and_true]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem part16 : (List.range' 16 2).all rowOK = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem zone18at0 : (List.range' 0 20).all (cfg.okBase 18) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem zone18at20 : (List.range' 20 20).all (cfg.okBase 18) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem zone18at40 : (List.range' 40 10).all (cfg.okBase 18) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem part18 : (List.range' 18 1).all rowOK = true := by
  change (rowOK 18 && true) = true
  rw [Bool.and_true, rowOK, Bool.and_eq_true, GalCert.Cfg.regOk, Bool.and_eq_true]
  refine ⟨⟨by decide +kernel, ?_⟩, by decide +kernel⟩
  have h : List.range (cfg.reg 18).bases.length =
      (List.range' 0 20) ++ (List.range' 20 20) ++ (List.range' 40 10) := by decide +kernel
  rw [h]
  simp only [List.all_append, zone18at0, zone18at20, zone18at40, Bool.and_true]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem zone19at0 : (List.range' 0 20).all (cfg.okBase 19) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem zone19at20 : (List.range' 20 20).all (cfg.okBase 19) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem zone19at40 : (List.range' 40 20).all (cfg.okBase 19) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem zone19at60 : (List.range' 60 20).all (cfg.okBase 19) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem zone19at80 : (List.range' 80 20).all (cfg.okBase 19) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem part19 : (List.range' 19 1).all rowOK = true := by
  change (rowOK 19 && true) = true
  rw [Bool.and_true, rowOK, Bool.and_eq_true, GalCert.Cfg.regOk, Bool.and_eq_true]
  refine ⟨⟨by decide +kernel, ?_⟩, by decide +kernel⟩
  have h : List.range (cfg.reg 19).bases.length =
      (List.range' 0 20) ++ (List.range' 20 20) ++ (List.range' 40 20) ++ (List.range' 60 20) ++ (List.range' 80 20) := by decide +kernel
  rw [h]
  simp only [List.all_append, zone19at0, zone19at20, zone19at40, zone19at60, zone19at80, Bool.and_true]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem part20 : (List.range' 20 2).all rowOK = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem part22 : (List.range' 22 1).all rowOK = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem zone23at0 : (List.range' 0 20).all (cfg.okBase 23) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem zone23at20 : (List.range' 20 20).all (cfg.okBase 23) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem zone23at40 : (List.range' 40 20).all (cfg.okBase 23) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem zone23at60 : (List.range' 60 20).all (cfg.okBase 23) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem zone23at80 : (List.range' 80 20).all (cfg.okBase 23) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem part23 : (List.range' 23 1).all rowOK = true := by
  change (rowOK 23 && true) = true
  rw [Bool.and_true, rowOK, Bool.and_eq_true, GalCert.Cfg.regOk, Bool.and_eq_true]
  refine ⟨⟨by decide +kernel, ?_⟩, by decide +kernel⟩
  have h : List.range (cfg.reg 23).bases.length =
      (List.range' 0 20) ++ (List.range' 20 20) ++ (List.range' 40 20) ++ (List.range' 60 20) ++ (List.range' 80 20) := by decide +kernel
  rw [h]
  simp only [List.all_append, zone23at0, zone23at20, zone23at40, zone23at60, zone23at80, Bool.and_true]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem part24 : (List.range' 24 1).all rowOK = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem zone25at0 : (List.range' 0 20).all (cfg.okBase 25) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem zone25at20 : (List.range' 20 20).all (cfg.okBase 25) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem zone25at40 : (List.range' 40 20).all (cfg.okBase 25) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem zone25at60 : (List.range' 60 20).all (cfg.okBase 25) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem zone25at80 : (List.range' 80 20).all (cfg.okBase 25) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem zone25at100 : (List.range' 100 20).all (cfg.okBase 25) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem zone25at120 : (List.range' 120 20).all (cfg.okBase 25) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem part25 : (List.range' 25 1).all rowOK = true := by
  change (rowOK 25 && true) = true
  rw [Bool.and_true, rowOK, Bool.and_eq_true, GalCert.Cfg.regOk, Bool.and_eq_true]
  refine ⟨⟨by decide +kernel, ?_⟩, by decide +kernel⟩
  have h : List.range (cfg.reg 25).bases.length =
      (List.range' 0 20) ++ (List.range' 20 20) ++ (List.range' 40 20) ++ (List.range' 60 20) ++ (List.range' 80 20) ++ (List.range' 100 20) ++ (List.range' 120 20) := by decide +kernel
  rw [h]
  simp only [List.all_append, zone25at0, zone25at20, zone25at40, zone25at60, zone25at80, zone25at100, zone25at120, Bool.and_true]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem part26 : (List.range' 26 1).all rowOK = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem zone27at0 : (List.range' 0 20).all (cfg.okBase 27) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem zone27at20 : (List.range' 20 20).all (cfg.okBase 27) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem zone27at40 : (List.range' 40 20).all (cfg.okBase 27) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem zone27at60 : (List.range' 60 20).all (cfg.okBase 27) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem zone27at80 : (List.range' 80 20).all (cfg.okBase 27) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem zone27at100 : (List.range' 100 20).all (cfg.okBase 27) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem zone27at120 : (List.range' 120 20).all (cfg.okBase 27) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem zone27at140 : (List.range' 140 20).all (cfg.okBase 27) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem part27 : (List.range' 27 1).all rowOK = true := by
  change (rowOK 27 && true) = true
  rw [Bool.and_true, rowOK, Bool.and_eq_true, GalCert.Cfg.regOk, Bool.and_eq_true]
  refine ⟨⟨by decide +kernel, ?_⟩, by decide +kernel⟩
  have h : List.range (cfg.reg 27).bases.length =
      (List.range' 0 20) ++ (List.range' 20 20) ++ (List.range' 40 20) ++ (List.range' 60 20) ++ (List.range' 80 20) ++ (List.range' 100 20) ++ (List.range' 120 20) ++ (List.range' 140 20) := by decide +kernel
  rw [h]
  simp only [List.all_append, zone27at0, zone27at20, zone27at40, zone27at60, zone27at80, zone27at100, zone27at120, zone27at140, Bool.and_true]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem part28 : (List.range' 28 3).all rowOK = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem zone31at0 : (List.range' 0 20).all (cfg.okBase 31) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem zone31at20 : (List.range' 20 20).all (cfg.okBase 31) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem zone31at40 : (List.range' 40 10).all (cfg.okBase 31) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem part31 : (List.range' 31 1).all rowOK = true := by
  change (rowOK 31 && true) = true
  rw [Bool.and_true, rowOK, Bool.and_eq_true, GalCert.Cfg.regOk, Bool.and_eq_true]
  refine ⟨⟨by decide +kernel, ?_⟩, by decide +kernel⟩
  have h : List.range (cfg.reg 31).bases.length =
      (List.range' 0 20) ++ (List.range' 20 20) ++ (List.range' 40 10) := by decide +kernel
  rw [h]
  simp only [List.all_append, zone31at0, zone31at20, zone31at40, Bool.and_true]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem zone32at0 : (List.range' 0 20).all (cfg.okBase 32) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem zone32at20 : (List.range' 20 20).all (cfg.okBase 32) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem zone32at40 : (List.range' 40 10).all (cfg.okBase 32) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem part32 : (List.range' 32 1).all rowOK = true := by
  change (rowOK 32 && true) = true
  rw [Bool.and_true, rowOK, Bool.and_eq_true, GalCert.Cfg.regOk, Bool.and_eq_true]
  refine ⟨⟨by decide +kernel, ?_⟩, by decide +kernel⟩
  have h : List.range (cfg.reg 32).bases.length =
      (List.range' 0 20) ++ (List.range' 20 20) ++ (List.range' 40 10) := by decide +kernel
  rw [h]
  simp only [List.all_append, zone32at0, zone32at20, zone32at40, Bool.and_true]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem hc : cfg.check = true := by
  have hs : List.range cfg.regs.length =
      (List.range' 0 5) ++ (List.range' 5 2) ++ (List.range' 7 4) ++ (List.range' 11 3) ++ (List.range' 14 1) ++ (List.range' 15 1) ++ (List.range' 16 2) ++ (List.range' 18 1) ++ (List.range' 19 1) ++ (List.range' 20 2) ++ (List.range' 22 1) ++ (List.range' 23 1) ++ (List.range' 24 1) ++ (List.range' 25 1) ++ (List.range' 26 1) ++ (List.range' 27 1) ++ (List.range' 28 3) ++ (List.range' 31 1) ++ (List.range' 32 1) := by decide +kernel
  have h : (List.range cfg.regs.length).all rowOK = true := by
    rw [hs]
    simp only [List.all_append, part0, part5, part7, part11, part14, part15, part16, part18, part19, part20, part22, part23, part24, part25, part26, part27, part28, part31, part32, Bool.and_true]
  have both (r : ℕ) (hr : r < cfg.regs.length) : cfg.regOk r = true ∧ cfg.certRow r = true :=
    by simpa only [rowOK, Bool.and_eq_true] using List.all_eq_true.1 h r (List.mem_range.mpr hr)
  exact GalCert.Cfg.check_of_parts cfg hh (fun r hr => (both r hr).1) (fun r hr => (both r hr).2)

set_option maxHeartbeats 0 in
theorem hV : cfg.vbound 55 = true := by decide +kernel

theorem hball : ∀ n, ball n = GalCert.ball cfg.adj cfg.x0 n
  | 0 => rfl
  | n + 1 => by rw [ball, GalCert.ball, hball n]; rfl

theorem ha (n : ℕ) (hn : 1 ≤ n) : a n = (cfg.A n : ℤ) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [a, hball, hball]
  exact GalCert.Cfg.card_step hc k

set_option maxRecDepth 100000 in
def Avals : List ℕ := [1,6,12,18,22,28,34,38,44,50,56,62,68,74,78,84,90,94,100,106,112,118,124,130,134,140,146,150,156,162,168,174,180,186,190,196,202,206,212,218,224,230,236,242,246,252,258,262,268,274,280,286,292,298,302,308,314,318,324,330,336,342,348,354,358,364,370,374,380,386,392,398,404,410,414,420,426,430,436,442,448,454,460,466,470,476,482,486,492,498,504,510,516,522,526,532,538,542,548,554,560,566,572,578,582,588,594]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem hA0 : (List.range' 0 2).map cfg.Af = [1, 6] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem hA2 : (List.range' 2 2).map cfg.Af = [12, 18] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem hA4 : (List.range' 4 2).map cfg.Af = [22, 28] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem hA6 : (List.range' 6 2).map cfg.Af = [34, 38] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem hA8 : (List.range' 8 2).map cfg.Af = [44, 50] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem hA10 : (List.range' 10 2).map cfg.Af = [56, 62] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem hA12 : (List.range' 12 2).map cfg.Af = [68, 74] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem hA14 : (List.range' 14 2).map cfg.Af = [78, 84] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem hA16 : (List.range' 16 2).map cfg.Af = [90, 94] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem hA18 : (List.range' 18 2).map cfg.Af = [100, 106] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem hA20 : (List.range' 20 2).map cfg.Af = [112, 118] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem hA22 : (List.range' 22 2).map cfg.Af = [124, 130] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem hA24 : (List.range' 24 2).map cfg.Af = [134, 140] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem hA26 : (List.range' 26 2).map cfg.Af = [146, 150] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem hA28 : (List.range' 28 2).map cfg.Af = [156, 162] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem hA30 : (List.range' 30 2).map cfg.Af = [168, 174] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem hA32 : (List.range' 32 2).map cfg.Af = [180, 186] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem hA34 : (List.range' 34 2).map cfg.Af = [190, 196] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem hA36 : (List.range' 36 2).map cfg.Af = [202, 206] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem hA38 : (List.range' 38 2).map cfg.Af = [212, 218] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem hA40 : (List.range' 40 2).map cfg.Af = [224, 230] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem hA42 : (List.range' 42 2).map cfg.Af = [236, 242] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem hA44 : (List.range' 44 2).map cfg.Af = [246, 252] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem hA46 : (List.range' 46 2).map cfg.Af = [258, 262] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem hA48 : (List.range' 48 2).map cfg.Af = [268, 274] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem hA50 : (List.range' 50 2).map cfg.Af = [280, 286] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem hA52 : (List.range' 52 2).map cfg.Af = [292, 298] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem hA54 : (List.range' 54 2).map cfg.Af = [302, 308] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem hA56 : (List.range' 56 2).map cfg.Af = [314, 318] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem hA58 : (List.range' 58 2).map cfg.Af = [324, 330] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem hA60 : (List.range' 60 2).map cfg.Af = [336, 342] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem hA62 : (List.range' 62 2).map cfg.Af = [348, 354] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem hA64 : (List.range' 64 2).map cfg.Af = [358, 364] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem hA66 : (List.range' 66 2).map cfg.Af = [370, 374] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem hA68 : (List.range' 68 2).map cfg.Af = [380, 386] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem hA70 : (List.range' 70 2).map cfg.Af = [392, 398] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem hA72 : (List.range' 72 2).map cfg.Af = [404, 410] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem hA74 : (List.range' 74 2).map cfg.Af = [414, 420] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem hA76 : (List.range' 76 2).map cfg.Af = [426, 430] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem hA78 : (List.range' 78 2).map cfg.Af = [436, 442] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem hA80 : (List.range' 80 2).map cfg.Af = [448, 454] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem hA82 : (List.range' 82 2).map cfg.Af = [460, 466] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem hA84 : (List.range' 84 2).map cfg.Af = [470, 476] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem hA86 : (List.range' 86 2).map cfg.Af = [482, 486] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem hA88 : (List.range' 88 2).map cfg.Af = [492, 498] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem hA90 : (List.range' 90 2).map cfg.Af = [504, 510] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem hA92 : (List.range' 92 2).map cfg.Af = [516, 522] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem hA94 : (List.range' 94 2).map cfg.Af = [526, 532] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem hA96 : (List.range' 96 2).map cfg.Af = [538, 542] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem hA98 : (List.range' 98 2).map cfg.Af = [548, 554] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem hA100 : (List.range' 100 2).map cfg.Af = [560, 566] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem hA102 : (List.range' 102 2).map cfg.Af = [572, 578] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem hA104 : (List.range' 104 2).map cfg.Af = [582, 588] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem hA106 : (List.range' 106 1).map cfg.Af = [594] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem hAv : (List.range 107).map cfg.Af = Avals := by
  rw [List.range_eq_range']
  exact GalCert.Cfg.rmap_app cfg.Af 0 2 105 hA0 (GalCert.Cfg.rmap_app cfg.Af 2 2 103 hA2 (GalCert.Cfg.rmap_app cfg.Af 4 2 101 hA4 (GalCert.Cfg.rmap_app cfg.Af 6 2 99 hA6 (GalCert.Cfg.rmap_app cfg.Af 8 2 97 hA8 (GalCert.Cfg.rmap_app cfg.Af 10 2 95 hA10 (GalCert.Cfg.rmap_app cfg.Af 12 2 93 hA12 (GalCert.Cfg.rmap_app cfg.Af 14 2 91 hA14 (GalCert.Cfg.rmap_app cfg.Af 16 2 89 hA16 (GalCert.Cfg.rmap_app cfg.Af 18 2 87 hA18 (GalCert.Cfg.rmap_app cfg.Af 20 2 85 hA20 (GalCert.Cfg.rmap_app cfg.Af 22 2 83 hA22 (GalCert.Cfg.rmap_app cfg.Af 24 2 81 hA24 (GalCert.Cfg.rmap_app cfg.Af 26 2 79 hA26 (GalCert.Cfg.rmap_app cfg.Af 28 2 77 hA28 (GalCert.Cfg.rmap_app cfg.Af 30 2 75 hA30 (GalCert.Cfg.rmap_app cfg.Af 32 2 73 hA32 (GalCert.Cfg.rmap_app cfg.Af 34 2 71 hA34 (GalCert.Cfg.rmap_app cfg.Af 36 2 69 hA36 (GalCert.Cfg.rmap_app cfg.Af 38 2 67 hA38 (GalCert.Cfg.rmap_app cfg.Af 40 2 65 hA40 (GalCert.Cfg.rmap_app cfg.Af 42 2 63 hA42 (GalCert.Cfg.rmap_app cfg.Af 44 2 61 hA44 (GalCert.Cfg.rmap_app cfg.Af 46 2 59 hA46 (GalCert.Cfg.rmap_app cfg.Af 48 2 57 hA48 (GalCert.Cfg.rmap_app cfg.Af 50 2 55 hA50 (GalCert.Cfg.rmap_app cfg.Af 52 2 53 hA52 (GalCert.Cfg.rmap_app cfg.Af 54 2 51 hA54 (GalCert.Cfg.rmap_app cfg.Af 56 2 49 hA56 (GalCert.Cfg.rmap_app cfg.Af 58 2 47 hA58 (GalCert.Cfg.rmap_app cfg.Af 60 2 45 hA60 (GalCert.Cfg.rmap_app cfg.Af 62 2 43 hA62 (GalCert.Cfg.rmap_app cfg.Af 64 2 41 hA64 (GalCert.Cfg.rmap_app cfg.Af 66 2 39 hA66 (GalCert.Cfg.rmap_app cfg.Af 68 2 37 hA68 (GalCert.Cfg.rmap_app cfg.Af 70 2 35 hA70 (GalCert.Cfg.rmap_app cfg.Af 72 2 33 hA72 (GalCert.Cfg.rmap_app cfg.Af 74 2 31 hA74 (GalCert.Cfg.rmap_app cfg.Af 76 2 29 hA76 (GalCert.Cfg.rmap_app cfg.Af 78 2 27 hA78 (GalCert.Cfg.rmap_app cfg.Af 80 2 25 hA80 (GalCert.Cfg.rmap_app cfg.Af 82 2 23 hA82 (GalCert.Cfg.rmap_app cfg.Af 84 2 21 hA84 (GalCert.Cfg.rmap_app cfg.Af 86 2 19 hA86 (GalCert.Cfg.rmap_app cfg.Af 88 2 17 hA88 (GalCert.Cfg.rmap_app cfg.Af 90 2 15 hA90 (GalCert.Cfg.rmap_app cfg.Af 92 2 13 hA92 (GalCert.Cfg.rmap_app cfg.Af 94 2 11 hA94 (GalCert.Cfg.rmap_app cfg.Af 96 2 9 hA96 (GalCert.Cfg.rmap_app cfg.Af 98 2 7 hA98 (GalCert.Cfg.rmap_app cfg.Af 100 2 5 hA100 (GalCert.Cfg.rmap_app cfg.Af 102 2 3 hA102 (GalCert.Cfg.rmap_app cfg.Af 104 2 1 hA104 (hA106)))))))))))))))))))))))))))))))))))))))))))))))))))))

set_option maxHeartbeats 0 in
theorem hrec : ∀ k, (([(1, 11), (-2, 10), (2, 9), (-2, 8), (2, 7), (-2, 6), (2, 5), (-2, 4), (2, 3), (-2, 2), (1, 1)] : List (ℤ × ℕ)).map fun p => p.1 * (cfg.A (k + p.2) : ℤ)).sum = 0 :=
  GalCert.Cfg.lin_zero hc hV _ (by decide)
    (GalCert.Cfg.window_of_list hAv _ _ (by decide +kernel) (by decide +kernel))

set_option maxHeartbeats 0 in
theorem hgfw : ∀ n < 55 + 2 * cfg.L, ((GalCert.csOf [1, -2, 2, -2, 2, -2, 2, -2, 2, -2, 1] 11).map fun p => p.1 * (cfg.A (n + p.2) : ℤ)).sum = 0 :=
  GalCert.Cfg.window_of_list hAv _ _ (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem hsmall : ∀ n < 11, GalCert.conv a [1, -2, 2, -2, 2, -2, 2, -2, 2, -2, 1] n = ([1, 4, 2, 4, 0, 6, 0, 4, 2, 4, 1] : List ℤ).getD n 0 := by
  have e : a = fun n => if n = 0 then 1 else if n < 107 then (Avals.getD n 0 : ℤ) else (cfg.A n : ℤ) := by
    funext n
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; rfl
    · have h0 : n ≠ 0 := by omega
      rw [if_neg h0]
      split_ifs with h2
      · rw [ha n h, GalCert.Cfg.A_of_list hAv h2]
      · exact ha n h
  rw [e]
  decide +kernel

end P315732

open PowerSeries OMA.S_oeis_a315732 in
theorem OMA.solution : type_of% @OMA.S_oeis_a315732.main := by
  refine ⟨?_, ?_⟩
  · intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 11 := ⟨n - 11, by omega⟩
    have h := P315732.hrec k
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
    simp (disch := omega) only [Nat.add_sub_assoc, Nat.reduceSub, P315732.ha]
    linarith
  · have hD : ((X - 1)^2*(X^4 - X^3 + X^2 - X + 1)*(X^4 + X^3 + X^2 + X + 1) : PowerSeries ℤ) = GalCert.polyOf [1, -2, 2, -2, 2, -2, 2, -2, 2, -2, 1] := by
      simp only [GalCert.polyOf, map_neg, map_one, map_zero, map_ofNat, map_intCast]; ring
    have hP : (X^10 + 4*X^9 + 2*X^8 + 4*X^7 + 6*X^5 + 4*X^3 + 2*X^2 + 4*X + 1 : PowerSeries ℤ) = GalCert.polyOf [1, 4, 2, 4, 0, 6, 0, 4, 2, 4, 1] := by
      simp only [GalCert.polyOf, map_neg, map_one, map_zero, map_ofNat, map_intCast]; ring
    rw [hD, hP]
    exact GalCert.Cfg.gf_from P315732.hc P315732.hV a P315732.ha _ _ 11 (by decide) (by decide) P315732.hgfw P315732.hsmall
