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

def tst (f : ℤ × ℤ × ℤ) (x y : ℤ) : Prop := f.2.2 ≤ f.1 * x + f.2.1 * y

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

/-- The same rule in both boundary cases or in all four cone cases. -/
def pair (b : ℕ) (e : ℕ := 0) : List GalCert.Rule := [.s b e, .s b e]
def quad (b : ℕ) (e : ℕ := 0) : List GalCert.Rule := [.s b e, .s b e, .s b e, .s b e]

/-- The destination region, base and edge, followed by the two affine coordinate maps.
All omitted coefficients are zero. -/
def hop (r b : ℕ) (e : ℕ := 0) (ka : ℕ := 0) (kb : ℕ := 0) (kc : ℕ := 0)
    (ja : ℕ := 0) (jb : ℕ := 0) (jc : ℕ := 0) : GalCert.Rule :=
  .f ⟨r, b, ka, kb, kc, ja, jb, jc, e⟩

/- For a row of same-region edges, only the destination bases vary. -/
def ray (bs : List ℕ) : List (List GalCert.Rule) := bs.map fun b => pair b
def cone (bs : List ℕ) : List (List GalCert.Rule) := bs.map fun b => quad b
def tip (bs : List ℕ) : List (List GalCert.Rule) := bs.map fun b => [.s b 0]

/- Common affine targets for the nonzero coordinate cases. -/
def keepK (r b : ℕ) (e : ℕ := 0) := hop r b e 1 0 1
def unitK (r b : ℕ) (e : ℕ := 0) := hop r b e 0 0 1
def jToK (r b : ℕ) (e : ℕ := 0) := hop r b e 0 1 1
def kToJ (r b : ℕ) (e : ℕ := 0) := hop r b e 0 0 0 1 0 1
def nextK (r b : ℕ) (e : ℕ := 0) := hop r b e 1 0 2
def nextJToK (r b : ℕ) (e : ℕ := 0) := hop r b e 0 1 2
def downKToJ (r b : ℕ) (e : ℕ := 0) := hop r b e 0 0 0 1
def downK (r b : ℕ) (e : ℕ := 0) := hop r b e 1

def across (r b : ℕ) (e : ℕ := 0) : List GalCert.Rule :=
  [hop r b e, keepK r b e]

/- Rule lists at boundaries between regions. -/
def goTo (r b : ℕ) (e : ℕ := 0) : List GalCert.Rule :=
  [hop r b e]
def turnK (r b : ℕ) (e : ℕ := 0) : List GalCert.Rule :=
  [hop r b e, kToJ r b e]
def advanceK (r b : ℕ) (e : ℕ := 0) : List GalCert.Rule :=
  [unitK r b e, nextK r b e]
def joinK (r b c : ℕ) (e : ℕ := 0) (f : ℕ := 0) : List GalCert.Rule :=
  [hop r b e, keepK r b e, .s c f, .s c f]
def joinJ (r b c : ℕ) (e : ℕ := 0) (f : ℕ := 0) : List GalCert.Rule :=
  [hop r b e, .s c f, jToK r b e, .s c f]
def startK (r b c : ℕ) (e : ℕ := 0) (f : ℕ := 0) : List GalCert.Rule :=
  [unitK r b e, nextK r b e, .s c f, .s c f]
def startJ (r b c : ℕ) (e : ℕ := 0) (f : ℕ := 0) : List GalCert.Rule :=
  [unitK r b e, .s c f, nextJToK r b e, .s c f]

/- Outgoing edge lists grouped by vertex. Parameters are the entries that change across regions. -/
def out0A (r0 r1 r2 r3 r4 r5 : ℕ) : List (List GalCert.Rule) :=
  [across r0 r1,pair r2,across r0 r3,pair r4,pair r5]
def out1A (r0 r1 r2 r3 : ℕ) : List (List GalCert.Rule) :=
  [goTo r0 r1,goTo r0 r2,[.s 3 0],[.s 4 0],goTo r3 1]
def out2A (r0 r1 r2 r3 : ℕ) : List (List GalCert.Rule) :=
  [goTo r0 r1,goTo r0 r2,[.s 0 0],[.s 5 0],goTo r3 2]
def out3A (r0 r1 r2 r3 : ℕ) : List (List GalCert.Rule) :=
  [goTo r0 r1,goTo r0 r2,[.s 1 0],[.s 6 0],goTo r3 3]
def out5A (r0 r1 r2 : ℕ) : List (List GalCert.Rule) :=
  [goTo r0 r1,[.s 2 0],[.s 7 0],goTo r2 2,goTo r2 5,goTo r2 7]
def out6A (r0 r1 r2 : ℕ) : List (List GalCert.Rule) :=
  [goTo r0 r1,[.s 3 0],[.s 8 0],goTo r2 3,goTo r2 6,goTo r2 8]
def out7A (r0 r1 r2 r3 r4 : ℕ) : List (List GalCert.Rule) :=
  [goTo r0 r1,goTo r0 r2,goTo r0 r3,[.s 5 0],[.s 9 0],goTo r4 7]
def out8A (r0 r1 r2 r3 r4 : ℕ) : List (List GalCert.Rule) :=
  [goTo r0 r1,goTo r0 r2,goTo r0 r3,[.s 6 0],[.s 9 0],goTo r4 8]
def out9A (r0 r1 r2 : ℕ) : List (List GalCert.Rule) :=
  [goTo r0 r1,[.s 7 0],[.s 8 0],goTo r2 7,goTo r2 8,goTo r2 9]
def out1B (r0 r1 r2 r3 r4 : ℕ) : List (List GalCert.Rule) :=
  [[hop r0 r1,.s r2 0],[hop r0 r3,.s r4 0],pair 3,pair 4,pair 11]
def out2B (r0 r1 r2 r3 r4 : ℕ) : List (List GalCert.Rule) :=
  [[hop r0 r1,.s r2 0],[hop r0 r3,.s r4 0],pair 0,pair 5,pair 12]
def out3B (r0 r1 r2 r3 r4 : ℕ) : List (List GalCert.Rule) :=
  [[hop r0 r1,.s r2 0],[hop r0 r3,.s r4 0],pair 1,pair 6,pair 13]
def out5B (r0 r1 r2 : ℕ) : List (List GalCert.Rule) :=
  [[hop r0 r1,.s r2 0],pair 2,pair 7,pair 12,pair 15,pair 17]
def out6B (r0 r1 r2 : ℕ) : List (List GalCert.Rule) :=
  [[hop r0 r1,.s r2 0],pair 3,pair 8,pair 13,pair 16,pair 18]
def out9B (r0 r1 r2 : ℕ) : List (List GalCert.Rule) :=
  [[hop r0 r1,.s r2 0],pair 7,pair 8,pair 17,pair 18,pair 19]

set_option maxRecDepth 100000 in
def regsData : List (GalCert.Region 10) := [
⟨0,0,0,0,0,[(1,0,0),(-1,0,0),(0,1,0),(0,-1,0)],0,0,0,0,0,0,0,0,0,0,0,0,
[⟨0,0,0,4,[goTo 14 14,goTo 10 40,goTo 14 24,[.s 2 0],goTo 4 0],[.s 2 2]⟩,
⟨0,0,1,4,out1A 10 41 44 4,[.s 3 2]⟩,
⟨0,0,2,3,out2A 10 42 45 4,goTo 10 45 3⟩,
⟨0,0,3,3,out3A 10 43 46 4,goTo 10 46 3⟩,
⟨0,0,4,5,[goTo 10 44,[.s 1 0],goTo 25 20,goTo 4 1,goTo 4 4,goTo 25 30],[.s 1 3]⟩,
⟨0,0,5,2,out5A 10 45 4,[.s 7 3]⟩,
⟨0,0,6,2,out6A 10 46 4,[.s 8 3]⟩,
⟨0,0,7,1,out7A 10 45 47 49 4,[.s 9 1]⟩,
⟨0,0,8,1,out8A 10 46 48 49 4,[.s 9 2]⟩,
⟨0,0,9,0,out9A 10 49 4,goTo 0 0⟩]⟩,
⟨1,-4,-1,0,0,[(1,-4,0),(-1,4,0),(-4,-1,17)],-4,-1,17,17,0,0,0,0,10,0,0,0,
[⟨-4,-1,0,14,[across 15 14,turnK 32 40,across 15 24,pair 2,[hop 12 0,downK 13 0]],pair 2 2⟩,
⟨-4,-1,1,8,[turnK 32 41,turnK 32 44,pair 3,pair 4,[hop 12 1,downK 13 1]],pair 4 1⟩,
⟨-4,-1,2,13,[turnK 32 42,turnK 32 45,pair 0,pair 5,[hop 12 2,downK 13 2]],turnK 32 45 3⟩,
⟨-4,-1,3,9,[turnK 32 43,turnK 32 46,pair 1,pair 6,[hop 12 3,downK 13 3]],pair 1 2⟩,
⟨-4,-1,4,7,[turnK 32 44,pair 1,[hop 10 10,downKToJ 32 10],[hop 12 1,downK 13 1],[hop 12 4,downK 13 4],[hop 10 20,downKToJ 32 20]],[hop 12 4,downK 13 4]⟩,
⟨-4,-1,5,12,[turnK 32 45,pair 2,pair 7,[hop 12 2,downK 13 2],[hop 12 5,downK 13 5],[hop 12 7,downK 13 7]],pair 7 3⟩,
⟨-4,-1,6,9,[turnK 32 46,pair 3,pair 8,[hop 12 3,downK 13 3],[hop 12 6,downK 13 6],[hop 12 8,downK 13 8]],[hop 12 3 1,downK 13 3 1]⟩,
⟨-4,-1,7,11,[turnK 32 45,turnK 32 47,turnK 32 49,pair 5,pair 9,[hop 12 7,downK 13 7]],pair 9 1⟩,
⟨-4,-1,8,10,[turnK 32 46,turnK 32 48,turnK 32 49,pair 6,pair 9,[hop 12 8,downK 13 8]],pair 6 2⟩,
⟨-4,-1,9,10,[turnK 32 49,pair 7,pair 8,[hop 12 7,downK 13 7],[hop 12 8,downK 13 8],[hop 12 9,downK 13 9]],[hop 12 8 2,downK 13 8 2]⟩]⟩,
⟨0,0,0,0,0,[(1,4,0),(-1,-4,0),(4,-1,1),(-4,1,-17)],0,0,0,0,0,0,0,0,0,0,0,0,
[⟨4,-1,0,14,[goTo 14 74,goTo 14 80,goTo 14 94,[.s 2 0],goTo 16 0],[.s 2 2]⟩,
⟨4,-1,1,7,out1A 14 81 84 16,goTo 14 81 4⟩,
⟨4,-1,2,13,out2A 14 82 85 16,goTo 14 85 3⟩,
⟨4,-1,3,8,out3A 14 83 86 16,goTo 14 83 4⟩,
⟨4,-1,4,7,[goTo 14 84,[.s 1 0],goTo 4 30,goTo 16 1,goTo 16 4,goTo 4 40],goTo 14 84 4⟩,
⟨4,-1,5,12,out5A 14 85 16,[.s 7 3]⟩,
⟨4,-1,6,9,out6A 14 86 16,goTo 14 86 4⟩,
⟨4,-1,7,11,out7A 14 85 87 89 16,goTo 14 89 3⟩,
⟨4,-1,8,9,out8A 14 86 88 89 16,goTo 14 86 5⟩,
⟨4,-1,9,10,out9A 14 89 16,[.s 8 4]⟩]⟩,
⟨1,8,-2,0,0,[(1,4,0),(-1,-4,0),(4,-1,34)],4,-1,34,34,0,0,0,0,20,0,0,0,
[⟨8,-2,0,24,[advanceK 14 14,across 14 130,advanceK 14 24,pair 2,across 17 0],pair 2 2⟩,
⟨8,-2,1,17,[across 14 131,across 14 134,pair 3,pair 4,across 17 1],across 14 131 4⟩,
⟨8,-2,2,23,[across 14 132,across 14 135,pair 0,pair 5,across 17 2],across 14 135 3⟩,
⟨8,-2,3,18,[across 14 133,across 14 136,pair 1,pair 6,across 17 3],across 14 133 4⟩,
⟨8,-2,4,17,[across 14 134,pair 1,[hop 18 20,downK 19 70],across 17 1,across 17 4,[hop 18 30,downK 19 80]],across 14 134 4⟩,
⟨8,-2,5,22,[across 14 135,pair 2,pair 7,across 17 2,across 17 5,across 17 7],pair 7 3⟩,
⟨8,-2,6,19,[across 14 136,pair 3,pair 8,across 17 3,across 17 6,across 17 8],across 14 136 4⟩,
⟨8,-2,7,21,[across 14 135,across 14 137,across 14 139,pair 5,pair 9,across 17 7],across 14 139 3⟩,
⟨8,-2,8,19,[across 14 136,across 14 138,across 14 139,pair 6,pair 9,across 17 8],across 14 136 5⟩,
⟨8,-2,9,20,[across 14 139,pair 7,pair 8,across 17 7,across 17 8,across 17 9],pair 8 4⟩,
⟨12,-3,0,34,[advanceK 14 74,advanceK 14 80,advanceK 14 94,pair 12,across 17 10],pair 12 2⟩,
⟨12,-3,1,27,[advanceK 14 81,advanceK 14 84,pair 13,pair 14,across 17 11],advanceK 14 81 4⟩,
⟨12,-3,2,33,[advanceK 14 82,advanceK 14 85,pair 10,pair 15,across 17 12],advanceK 14 85 3⟩,
⟨12,-3,3,28,[advanceK 14 83,advanceK 14 86,pair 11,pair 16,across 17 13],advanceK 14 83 4⟩,
⟨12,-3,4,27,[advanceK 14 84,pair 11,across 19 20,across 17 11,across 17 14,across 19 30],advanceK 14 84 4⟩,
⟨12,-3,5,32,[advanceK 14 85,pair 12,pair 17,across 17 12,across 17 15,across 17 17],pair 17 3⟩,
⟨12,-3,6,29,[advanceK 14 86,pair 13,pair 18,across 17 13,across 17 16,across 17 18],advanceK 14 86 4⟩,
⟨12,-3,7,31,[advanceK 14 85,advanceK 14 87,advanceK 14 89,pair 15,pair 19,across 17 17],advanceK 14 89 3⟩,
⟨12,-3,8,29,[advanceK 14 86,advanceK 14 88,advanceK 14 89,pair 16,pair 19,across 17 18],advanceK 14 86 5⟩,
⟨12,-3,9,30,[advanceK 14 89,pair 17,pair 18,across 17 17,across 17 18,across 17 19],pair 18 4⟩]⟩,
⟨0,0,0,0,0,[(0,1,0),(0,-1,0),(1,0,1),(-1,0,-5)],0,0,0,0,0,0,0,0,0,0,0,0,
[⟨1,0,0,4,[goTo 14 24,goTo 0 0,goTo 14 44,[.s 2 0],[.s 10 0]],[.s 2 2]⟩,
⟨1,0,1,4,[goTo 0 1,goTo 0 4,[.s 3 0],[.s 4 0],[.s 11 0]],[.s 3 2]⟩,
⟨1,0,2,3,[goTo 0 2,goTo 0 5,[.s 0 0],[.s 5 0],[.s 12 0]],goTo 0 5 3⟩,
⟨1,0,3,3,[goTo 0 3,goTo 0 6,[.s 1 0],[.s 6 0],[.s 13 0]],goTo 0 6 3⟩,
⟨1,0,4,5,[goTo 0 4,[.s 1 0],goTo 25 30,[.s 11 0],[.s 14 0],goTo 25 50],[.s 1 3]⟩,
⟨1,0,5,2,[goTo 0 5,[.s 2 0],[.s 7 0],[.s 12 0],[.s 15 0],[.s 17 0]],[.s 7 3]⟩,
⟨1,0,6,2,[goTo 0 6,[.s 3 0],[.s 8 0],[.s 13 0],[.s 16 0],[.s 18 0]],[.s 8 3]⟩,
⟨1,0,7,1,[goTo 0 5,goTo 0 7,goTo 0 9,[.s 5 0],[.s 9 0],[.s 17 0]],goTo 0 9 3⟩,
⟨1,0,8,1,[goTo 0 6,goTo 0 8,goTo 0 9,[.s 6 0],[.s 9 0],[.s 18 0]],goTo 0 9 4⟩,
⟨1,0,9,1,[goTo 0 9,[.s 7 0],[.s 8 0],[.s 17 0],[.s 18 0],[.s 19 0]],goTo 0 9 5⟩,
⟨2,0,0,4,[goTo 14 44,[.s 0 0],goTo 14 64,[.s 12 0],[.s 20 0]],[.s 12 2]⟩,
⟨2,0,1,4,tip [1, 4, 13, 14, 21],[.s 13 2]⟩,
⟨2,0,2,3,tip [2, 5, 10, 15, 22],[.s 5 3]⟩,
⟨2,0,3,3,tip [3, 6, 11, 16, 23],[.s 6 3]⟩,
⟨2,0,4,5,[[.s 4 0],[.s 11 0],goTo 25 50,[.s 21 0],[.s 24 0],goTo 25 70],[.s 11 3]⟩,
⟨2,0,5,3,tip [5, 12, 17, 22, 25, 27],[.s 5 4]⟩,
⟨2,0,6,3,tip [6, 13, 18, 23, 26, 28],[.s 6 4]⟩,
⟨2,0,7,2,tip [5, 7, 9, 15, 19, 27],[.s 7 5]⟩,
⟨2,0,8,2,tip [6, 8, 9, 16, 19, 28],[.s 8 5]⟩,
⟨2,0,9,2,tip [9, 17, 18, 27, 28, 29],[.s 9 5]⟩,
⟨3,0,0,5,[goTo 14 64,[.s 10 0],goTo 14 84,[.s 22 0],[.s 30 0]],[.s 10 4]⟩,
⟨3,0,1,5,tip [11, 14, 23, 24, 31],[.s 11 4]⟩,
⟨3,0,2,4,tip [12, 15, 20, 25, 32],[.s 12 4]⟩,
⟨3,0,3,4,tip [13, 16, 21, 26, 33],[.s 13 4]⟩,
⟨3,0,4,6,[[.s 14 0],[.s 21 0],goTo 25 70,[.s 31 0],[.s 34 0],goTo 6 0],[.s 14 4]⟩,
⟨3,0,5,4,tip [15, 22, 27, 32, 35, 37],[.s 15 4]⟩,
⟨3,0,6,4,tip [16, 23, 28, 33, 36, 38],[.s 16 4]⟩,
⟨3,0,7,3,tip [15, 17, 19, 25, 29, 37],[.s 17 5]⟩,
⟨3,0,8,3,tip [16, 18, 19, 26, 29, 38],[.s 18 5]⟩,
⟨3,0,9,3,tip [19, 27, 28, 37, 38, 39],[.s 19 5]⟩,
⟨4,0,0,6,[goTo 14 84,[.s 20 0],goTo 2 4,[.s 32 0],[.s 40 0]],[.s 20 4]⟩,
⟨4,0,1,6,tip [21, 24, 33, 34, 41],[.s 21 4]⟩,
⟨4,0,2,5,tip [22, 25, 30, 35, 42],[.s 22 4]⟩,
⟨4,0,3,5,tip [23, 26, 31, 36, 43],[.s 23 4]⟩,
⟨4,0,4,7,[[.s 24 0],[.s 31 0],goTo 6 0,[.s 41 0],[.s 44 0],goTo 20 0],[.s 24 4]⟩,
⟨4,0,5,5,tip [25, 32, 37, 42, 45, 47],[.s 25 4]⟩,
⟨4,0,6,5,tip [26, 33, 38, 43, 46, 48],[.s 26 4]⟩,
⟨4,0,7,4,tip [25, 27, 29, 35, 39, 47],[.s 27 5]⟩,
⟨4,0,8,4,tip [26, 28, 29, 36, 39, 48],[.s 28 5]⟩,
⟨4,0,9,4,tip [29, 37, 38, 47, 48, 49],[.s 29 5]⟩,
⟨5,0,0,7,[goTo 2 4,[.s 30 0],goTo 16 4,[.s 42 0],goTo 5 0],[.s 30 4]⟩,
⟨5,0,1,7,[[.s 31 0],[.s 34 0],[.s 43 0],[.s 44 0],goTo 5 1],[.s 31 4]⟩,
⟨5,0,2,6,[[.s 32 0],[.s 35 0],[.s 40 0],[.s 45 0],goTo 5 2],[.s 32 4]⟩,
⟨5,0,3,6,[[.s 33 0],[.s 36 0],[.s 41 0],[.s 46 0],goTo 5 3],[.s 33 4]⟩,
⟨5,0,4,8,[[.s 34 0],[.s 41 0],goTo 20 0,goTo 5 1,goTo 5 4,goTo 21 0],[.s 34 4]⟩,
⟨5,0,5,6,[[.s 35 0],[.s 42 0],[.s 47 0],goTo 5 2,goTo 5 5,goTo 5 7],[.s 35 4]⟩,
⟨5,0,6,6,[[.s 36 0],[.s 43 0],[.s 48 0],goTo 5 3,goTo 5 6,goTo 5 8],[.s 36 4]⟩,
⟨5,0,7,5,[[.s 35 0],[.s 37 0],[.s 39 0],[.s 45 0],[.s 49 0],goTo 5 7],[.s 37 5]⟩,
⟨5,0,8,5,[[.s 36 0],[.s 38 0],[.s 39 0],[.s 46 0],[.s 49 0],goTo 5 8],[.s 38 5]⟩,
⟨5,0,9,5,[[.s 39 0],[.s 47 0],[.s 48 0],goTo 5 7,goTo 5 8,goTo 5 9],[.s 39 5]⟩]⟩,
⟨1,5,0,0,0,[(0,1,0),(0,-1,0),(1,0,6)],1,0,6,5,0,0,0,0,5,0,0,0,
[⟨6,0,0,8,[[hop 16 4,downK 18 44],[hop 4 40,.s 40 0],across 18 4,pair 2,pair 10],[hop 4 40 4,.s 40 4]⟩,
⟨6,0,1,8,out1B 4 41 41 44 44,[hop 4 41 4,.s 41 4]⟩,
⟨6,0,2,7,out2B 4 42 42 45 45,[hop 4 42 4,.s 42 4]⟩,
⟨6,0,3,7,out3B 4 43 43 46 46,[hop 4 43 4,.s 43 4]⟩,
⟨6,0,4,9,[[hop 4 44,.s 44 0],pair 1,across 21 0,pair 11,pair 14,across 21 10],[hop 4 44 4,.s 44 4]⟩,
⟨6,0,5,7,out5B 4 45 45,[hop 4 45 4,.s 45 4]⟩,
⟨6,0,6,7,out6B 4 46 46,[hop 4 46 4,.s 46 4]⟩,
⟨6,0,7,6,[[hop 4 45,.s 45 0],[hop 4 47,.s 47 0],[hop 4 49,.s 49 0],pair 5,pair 9,pair 17],[hop 4 47 5,.s 47 5]⟩,
⟨6,0,8,6,[[hop 4 46,.s 46 0],[hop 4 48,.s 48 0],[hop 4 49,.s 49 0],pair 6,pair 9,pair 18],[hop 4 48 5,.s 48 5]⟩,
⟨6,0,9,6,out9B 4 49 49,[hop 4 49 5,.s 49 5]⟩,
⟨7,0,0,9,out0A 18 4 0 14 12 20,pair 0 4⟩,
⟨7,0,1,9,ray [1, 4, 13, 14, 21],pair 1 4⟩,
⟨7,0,2,8,ray [2, 5, 10, 15, 22],pair 2 4⟩,
⟨7,0,3,8,ray [3, 6, 11, 16, 23],pair 3 4⟩,
⟨7,0,4,10,[pair 4,pair 11,across 21 10,pair 21,pair 24,across 21 20],pair 4 4⟩,
⟨7,0,5,8,ray [5, 12, 17, 22, 25, 27],pair 5 4⟩,
⟨7,0,6,8,ray [6, 13, 18, 23, 26, 28],pair 6 4⟩,
⟨7,0,7,7,ray [5, 7, 9, 15, 19, 27],pair 7 5⟩,
⟨7,0,8,7,ray [6, 8, 9, 16, 19, 28],pair 8 5⟩,
⟨7,0,9,7,ray [9, 17, 18, 27, 28, 29],pair 9 5⟩,
⟨8,0,0,10,out0A 18 14 10 24 22 30,pair 10 4⟩,
⟨8,0,1,10,ray [11, 14, 23, 24, 31],pair 11 4⟩,
⟨8,0,2,9,ray [12, 15, 20, 25, 32],pair 12 4⟩,
⟨8,0,3,9,ray [13, 16, 21, 26, 33],pair 13 4⟩,
⟨8,0,4,11,[pair 14,pair 21,across 21 20,pair 31,pair 34,across 21 30],pair 14 4⟩,
⟨8,0,5,9,ray [15, 22, 27, 32, 35, 37],pair 15 4⟩,
⟨8,0,6,9,ray [16, 23, 28, 33, 36, 38],pair 16 4⟩,
⟨8,0,7,8,ray [15, 17, 19, 25, 29, 37],pair 17 5⟩,
⟨8,0,8,8,ray [16, 18, 19, 26, 29, 38],pair 18 5⟩,
⟨8,0,9,8,ray [19, 27, 28, 37, 38, 39],pair 19 5⟩,
⟨9,0,0,11,out0A 18 24 20 34 32 40,pair 20 4⟩,
⟨9,0,1,11,ray [21, 24, 33, 34, 41],pair 21 4⟩,
⟨9,0,2,10,ray [22, 25, 30, 35, 42],pair 22 4⟩,
⟨9,0,3,10,ray [23, 26, 31, 36, 43],pair 23 4⟩,
⟨9,0,4,12,[pair 24,pair 31,across 21 30,pair 41,pair 44,across 21 40],pair 24 4⟩,
⟨9,0,5,10,ray [25, 32, 37, 42, 45, 47],pair 25 4⟩,
⟨9,0,6,10,ray [26, 33, 38, 43, 46, 48],pair 26 4⟩,
⟨9,0,7,9,ray [25, 27, 29, 35, 39, 47],pair 27 5⟩,
⟨9,0,8,9,ray [26, 28, 29, 36, 39, 48],pair 28 5⟩,
⟨9,0,9,9,ray [29, 37, 38, 47, 48, 49],pair 29 5⟩,
⟨10,0,0,12,out0A 18 34 30 44 42 0,pair 30 4⟩,
⟨10,0,1,12,ray [31, 34, 43, 44, 1],pair 31 4⟩,
⟨10,0,2,11,ray [32, 35, 40, 45, 2],pair 32 4⟩,
⟨10,0,3,11,ray [33, 36, 41, 46, 3],pair 33 4⟩,
⟨10,0,4,13,[pair 34,pair 41,across 21 40,pair 1,pair 4,advanceK 21 0],pair 34 4⟩,
⟨10,0,5,11,ray [35, 42, 47, 2, 5, 7],pair 35 4⟩,
⟨10,0,6,11,ray [36, 43, 48, 3, 6, 8],pair 36 4⟩,
⟨10,0,7,10,ray [35, 37, 39, 45, 49, 7],pair 37 5⟩,
⟨10,0,8,10,ray [36, 38, 39, 46, 49, 8],pair 38 5⟩,
⟨10,0,9,10,ray [39, 47, 48, 7, 8, 9],pair 39 5⟩]⟩,
⟨0,0,0,0,0,[(-1,4,0),(1,-4,0),(4,1,1),(-4,-1,-17)],0,0,0,0,0,0,0,0,0,0,0,0,
[⟨4,1,0,7,[goTo 4 24,goTo 25 70,goTo 4 34,[.s 2 0],goTo 20 0],goTo 4 24 5⟩,
⟨4,1,1,14,out1A 25 71 74 20,[.s 3 2]⟩,
⟨4,1,2,8,out2A 25 72 75 20,goTo 25 72 4⟩,
⟨4,1,3,13,out3A 25 73 76 20,goTo 25 76 3⟩,
⟨4,1,4,15,[goTo 25 74,[.s 1 0],goTo 25 90,goTo 20 1,goTo 20 4,goTo 25 100],[.s 1 3]⟩,
⟨4,1,5,9,out5A 25 75 20,goTo 25 75 4⟩,
⟨4,1,6,12,out6A 25 76 20,[.s 8 3]⟩,
⟨4,1,7,9,out7A 25 75 77 79 20,goTo 25 75 5⟩,
⟨4,1,8,11,out8A 25 76 78 79 20,goTo 25 79 4⟩,
⟨4,1,9,10,out9A 25 79 20,[.s 7 4]⟩]⟩,
⟨1,8,2,0,0,[(-1,4,0),(1,-4,0),(4,1,34)],4,1,34,34,0,0,0,0,20,0,0,0,
[⟨8,2,0,17,[[hop 21 14,downKToJ 23 64],across 25 130,[hop 21 24,downKToJ 23 74],pair 2,across 22 0],[hop 21 14 5,downKToJ 23 64 5]⟩,
⟨8,2,1,24,[across 25 131,across 25 134,pair 3,pair 4,across 22 1],pair 3 2⟩,
⟨8,2,2,18,[across 25 132,across 25 135,pair 0,pair 5,across 22 2],across 25 132 4⟩,
⟨8,2,3,23,[across 25 133,across 25 136,pair 1,pair 6,across 22 3],across 25 136 3⟩,
⟨8,2,4,25,[across 25 134,pair 1,advanceK 25 20,across 22 1,across 22 4,advanceK 25 30],pair 1 3⟩,
⟨8,2,5,19,[across 25 135,pair 2,pair 7,across 22 2,across 22 5,across 22 7],across 25 135 4⟩,
⟨8,2,6,22,[across 25 136,pair 3,pair 8,across 22 3,across 22 6,across 22 8],pair 8 3⟩,
⟨8,2,7,19,[across 25 135,across 25 137,across 25 139,pair 5,pair 9,across 22 7],across 25 135 5⟩,
⟨8,2,8,21,[across 25 136,across 25 138,across 25 139,pair 6,pair 9,across 22 8],across 25 139 4⟩,
⟨8,2,9,20,[across 25 139,pair 7,pair 8,across 22 7,across 22 8,across 22 9],pair 7 4⟩,
⟨12,3,0,27,[turnK 23 14,advanceK 25 70,turnK 23 24,pair 12,across 22 10],turnK 23 14 5⟩,
⟨12,3,1,34,[advanceK 25 71,advanceK 25 74,pair 13,pair 14,across 22 11],pair 13 2⟩,
⟨12,3,2,28,[advanceK 25 72,advanceK 25 75,pair 10,pair 15,across 22 12],advanceK 25 72 4⟩,
⟨12,3,3,33,[advanceK 25 73,advanceK 25 76,pair 11,pair 16,across 22 13],advanceK 25 76 3⟩,
⟨12,3,4,35,[advanceK 25 74,pair 11,advanceK 25 90,across 22 11,across 22 14,advanceK 25 100],pair 11 3⟩,
⟨12,3,5,29,[advanceK 25 75,pair 12,pair 17,across 22 12,across 22 15,across 22 17],advanceK 25 75 4⟩,
⟨12,3,6,32,[advanceK 25 76,pair 13,pair 18,across 22 13,across 22 16,across 22 18],pair 18 3⟩,
⟨12,3,7,29,[advanceK 25 75,advanceK 25 77,advanceK 25 79,pair 15,pair 19,across 22 17],advanceK 25 75 5⟩,
⟨12,3,8,31,[advanceK 25 76,advanceK 25 78,advanceK 25 79,pair 16,pair 19,across 22 18],advanceK 25 79 4⟩,
⟨12,3,9,30,[advanceK 25 79,pair 17,pair 18,across 22 17,across 22 18,across 22 19],pair 17 4⟩]⟩,
⟨0,0,0,0,0,[(-1,-4,0),(1,4,0),(-4,1,1),(4,-1,-17)],0,0,0,0,0,0,0,0,0,0,0,0,
[⟨-4,1,0,8,[goTo 10 4,goTo 28 0,goTo 10 14,[.s 2 0],goTo 24 0],goTo 10 14 2⟩,
⟨-4,1,1,14,out1A 28 1 4 24,[.s 3 2]⟩,
⟨-4,1,2,9,out2A 28 2 5 24,[.s 0 3]⟩,
⟨-4,1,3,13,out3A 28 3 6 24,goTo 28 6 3⟩,
⟨-4,1,4,15,[goTo 28 4,[.s 1 0],goTo 27 20,goTo 24 1,goTo 24 4,goTo 27 30],[.s 1 3]⟩,
⟨-4,1,5,9,out5A 28 5 24,goTo 24 2 1⟩,
⟨-4,1,6,12,out6A 28 6 24,[.s 8 3]⟩,
⟨-4,1,7,10,out7A 28 5 7 9 24,[.s 5 2]⟩,
⟨-4,1,8,11,out8A 28 6 8 9 24,[.s 9 2]⟩,
⟨-4,1,9,10,out9A 28 9 24,goTo 24 7 2⟩]⟩,
⟨1,-4,1,0,0,[(-1,-4,0),(1,4,0),(-4,1,34)],-4,1,34,17,0,0,0,0,10,0,0,0,
[⟨-8,2,0,18,[[hop 30 14,downK 31 14],across 29 0,[hop 30 24,downK 31 24],pair 2,across 26 0],[hop 30 24 2,downK 31 24 2]⟩,
⟨-8,2,1,24,[across 29 1,across 29 4,pair 3,pair 4,across 26 1],pair 3 2⟩,
⟨-8,2,2,19,[across 29 2,across 29 5,pair 0,pair 5,across 26 2],pair 0 3⟩,
⟨-8,2,3,23,[across 29 3,across 29 6,pair 1,pair 6,across 26 3],across 29 6 3⟩,
⟨-8,2,4,25,[across 29 4,pair 1,[hop 27 20 0 0 0 0 0 0 1,hop 27 20 0 0 0 0 1 0 2],across 26 1,across 26 4,[hop 27 30 0 0 0 0 0 0 1,hop 27 30 0 0 0 0 1 0 2]],pair 1 3⟩,
⟨-8,2,5,19,[across 29 5,pair 2,pair 7,across 26 2,across 26 5,across 26 7],across 26 2 1⟩,
⟨-8,2,6,22,[across 29 6,pair 3,pair 8,across 26 3,across 26 6,across 26 8],pair 8 3⟩,
⟨-8,2,7,20,[across 29 5,across 29 7,across 29 9,pair 5,pair 9,across 26 7],pair 5 2⟩,
⟨-8,2,8,21,[across 29 6,across 29 8,across 29 9,pair 6,pair 9,across 26 8],pair 9 2⟩,
⟨-8,2,9,20,[across 29 9,pair 7,pair 8,across 26 7,across 26 8,across 26 9],across 26 7 2⟩]⟩,
⟨0,0,0,0,0,[(0,-1,0),(0,1,0),(-1,0,1),(1,0,-5)],0,0,0,0,0,0,0,0,0,0,0,0,
[⟨-5,0,0,8,[goTo 32 34,goTo 11 40,goTo 32 44,[.s 2 0],[.s 10 0]],[.s 2 2]⟩,
⟨-5,0,1,8,[goTo 11 41,goTo 11 44,[.s 3 0],[.s 4 0],[.s 11 0]],[.s 3 2]⟩,
⟨-5,0,2,7,[goTo 11 42,goTo 11 45,[.s 0 0],[.s 5 0],[.s 12 0]],[.s 5 1]⟩,
⟨-5,0,3,7,[goTo 11 43,goTo 11 46,[.s 1 0],[.s 6 0],[.s 13 0]],[.s 6 1]⟩,
⟨-5,0,4,8,[goTo 11 44,[.s 1 0],goTo 28 0,[.s 11 0],[.s 14 0],goTo 8 0],[.s 11 1]⟩,
⟨-5,0,5,6,[goTo 11 45,[.s 2 0],[.s 7 0],[.s 12 0],[.s 15 0],[.s 17 0]],[.s 15 0]⟩,
⟨-5,0,6,6,[goTo 11 46,[.s 3 0],[.s 8 0],[.s 13 0],[.s 16 0],[.s 18 0]],[.s 16 0]⟩,
⟨-5,0,7,6,[goTo 11 45,goTo 11 47,goTo 11 49,[.s 5 0],[.s 9 0],[.s 17 0]],[.s 9 1]⟩,
⟨-5,0,8,6,[goTo 11 46,goTo 11 48,goTo 11 49,[.s 6 0],[.s 9 0],[.s 18 0]],[.s 9 2]⟩,
⟨-5,0,9,5,[goTo 11 49,[.s 7 0],[.s 8 0],[.s 17 0],[.s 18 0],[.s 19 0]],[.s 19 0]⟩,
⟨-4,0,0,7,[goTo 32 44,[.s 0 0],goTo 1 4,[.s 12 0],[.s 20 0]],[.s 12 2]⟩,
⟨-4,0,1,7,tip [1, 4, 13, 14, 21],[.s 13 2]⟩,
⟨-4,0,2,6,tip [2, 5, 10, 15, 22],[.s 15 1]⟩,
⟨-4,0,3,6,tip [3, 6, 11, 16, 23],[.s 16 1]⟩,
⟨-4,0,4,7,[[.s 4 0],[.s 11 0],goTo 8 0,[.s 21 0],[.s 24 0],goTo 24 0],[.s 21 1]⟩,
⟨-4,0,5,5,tip [5, 12, 17, 22, 25, 27],[.s 25 0]⟩,
⟨-4,0,6,5,tip [6, 13, 18, 23, 26, 28],[.s 26 0]⟩,
⟨-4,0,7,5,tip [5, 7, 9, 15, 19, 27],[.s 19 1]⟩,
⟨-4,0,8,5,tip [6, 8, 9, 16, 19, 28],[.s 19 2]⟩,
⟨-4,0,9,4,tip [9, 17, 18, 27, 28, 29],[.s 29 0]⟩,
⟨-3,0,0,6,[goTo 1 4,[.s 10 0],goTo 12 4,[.s 22 0],[.s 30 0]],[.s 22 2]⟩,
⟨-3,0,1,6,tip [11, 14, 23, 24, 31],[.s 23 2]⟩,
⟨-3,0,2,5,tip [12, 15, 20, 25, 32],[.s 25 1]⟩,
⟨-3,0,3,5,tip [13, 16, 21, 26, 33],[.s 26 1]⟩,
⟨-3,0,4,6,[[.s 14 0],[.s 21 0],goTo 24 0,[.s 31 0],[.s 34 0],goTo 25 0],[.s 31 1]⟩,
⟨-3,0,5,4,tip [15, 22, 27, 32, 35, 37],[.s 35 0]⟩,
⟨-3,0,6,4,tip [16, 23, 28, 33, 36, 38],[.s 36 0]⟩,
⟨-3,0,7,4,tip [15, 17, 19, 25, 29, 37],[.s 29 1]⟩,
⟨-3,0,8,4,tip [16, 18, 19, 26, 29, 38],[.s 29 2]⟩,
⟨-3,0,9,3,tip [19, 27, 28, 37, 38, 39],[.s 39 0]⟩,
⟨-2,0,0,5,[goTo 12 4,[.s 20 0],goTo 14 4,[.s 32 0],[.s 40 0]],[.s 32 2]⟩,
⟨-2,0,1,5,tip [21, 24, 33, 34, 41],[.s 33 2]⟩,
⟨-2,0,2,4,tip [22, 25, 30, 35, 42],[.s 35 1]⟩,
⟨-2,0,3,4,tip [23, 26, 31, 36, 43],[.s 36 1]⟩,
⟨-2,0,4,5,[[.s 24 0],[.s 31 0],goTo 25 0,[.s 41 0],[.s 44 0],goTo 25 10],[.s 41 1]⟩,
⟨-2,0,5,3,tip [25, 32, 37, 42, 45, 47],[.s 45 0]⟩,
⟨-2,0,6,3,tip [26, 33, 38, 43, 46, 48],[.s 46 0]⟩,
⟨-2,0,7,3,tip [25, 27, 29, 35, 39, 47],[.s 39 1]⟩,
⟨-2,0,8,3,tip [26, 28, 29, 36, 39, 48],[.s 39 2]⟩,
⟨-2,0,9,2,tip [29, 37, 38, 47, 48, 49],[.s 49 0]⟩,
⟨-1,0,0,4,[goTo 14 4,[.s 30 0],goTo 14 14,[.s 42 0],goTo 0 0],[.s 42 2]⟩,
⟨-1,0,1,4,[[.s 31 0],[.s 34 0],[.s 43 0],[.s 44 0],goTo 0 1],[.s 43 2]⟩,
⟨-1,0,2,3,[[.s 32 0],[.s 35 0],[.s 40 0],[.s 45 0],goTo 0 2],[.s 45 1]⟩,
⟨-1,0,3,3,[[.s 33 0],[.s 36 0],[.s 41 0],[.s 46 0],goTo 0 3],[.s 46 1]⟩,
⟨-1,0,4,5,[[.s 34 0],[.s 41 0],goTo 25 10,goTo 0 1,goTo 0 4,goTo 25 20],[.s 41 3]⟩,
⟨-1,0,5,2,[[.s 35 0],[.s 42 0],[.s 47 0],goTo 0 2,goTo 0 5,goTo 0 7],goTo 0 7⟩,
⟨-1,0,6,2,[[.s 36 0],[.s 43 0],[.s 48 0],goTo 0 3,goTo 0 6,goTo 0 8],goTo 0 8⟩,
⟨-1,0,7,2,[[.s 35 0],[.s 37 0],[.s 39 0],[.s 45 0],[.s 49 0],goTo 0 7],[.s 49 1]⟩,
⟨-1,0,8,2,[[.s 36 0],[.s 38 0],[.s 39 0],[.s 46 0],[.s 49 0],goTo 0 8],[.s 49 2]⟩,
⟨-1,0,9,1,[[.s 39 0],[.s 47 0],[.s 48 0],goTo 0 7,goTo 0 8,goTo 0 9],goTo 0 9⟩]⟩,
⟨1,-5,0,0,0,[(0,-1,0),(0,1,0),(-1,0,6)],-1,0,6,5,0,0,0,0,5,0,0,0,
[⟨-10,0,0,13,[advanceK 32 34,pair 40,advanceK 32 44,pair 2,pair 10],pair 2 2⟩,
⟨-10,0,1,13,ray [41, 44, 3, 4, 11],pair 3 2⟩,
⟨-10,0,2,12,ray [42, 45, 0, 5, 12],pair 5 1⟩,
⟨-10,0,3,12,ray [43, 46, 1, 6, 13],pair 6 1⟩,
⟨-10,0,4,13,[pair 44,pair 1,across 30 0,pair 11,pair 14,across 30 10],pair 11 1⟩,
⟨-10,0,5,11,ray [45, 2, 7, 12, 15, 17],pair 15⟩,
⟨-10,0,6,11,ray [46, 3, 8, 13, 16, 18],pair 16⟩,
⟨-10,0,7,11,ray [45, 47, 49, 5, 9, 17],pair 9 1⟩,
⟨-10,0,8,11,ray [46, 48, 49, 6, 9, 18],pair 9 2⟩,
⟨-10,0,9,10,ray [49, 7, 8, 17, 18, 19],pair 19⟩,
⟨-9,0,0,12,[advanceK 32 44,pair 0,across 32 4,pair 12,pair 20],pair 12 2⟩,
⟨-9,0,1,12,ray [1, 4, 13, 14, 21],pair 13 2⟩,
⟨-9,0,2,11,ray [2, 5, 10, 15, 22],pair 15 1⟩,
⟨-9,0,3,11,ray [3, 6, 11, 16, 23],pair 16 1⟩,
⟨-9,0,4,12,[pair 4,pair 11,across 30 10,pair 21,pair 24,across 30 20],pair 21 1⟩,
⟨-9,0,5,10,ray [5, 12, 17, 22, 25, 27],pair 25⟩,
⟨-9,0,6,10,ray [6, 13, 18, 23, 26, 28],pair 26⟩,
⟨-9,0,7,10,ray [5, 7, 9, 15, 19, 27],pair 19 1⟩,
⟨-9,0,8,10,ray [6, 8, 9, 16, 19, 28],pair 19 2⟩,
⟨-9,0,9,9,ray [9, 17, 18, 27, 28, 29],pair 29⟩,
⟨-8,0,0,11,out0A 32 4 10 14 22 30,pair 22 2⟩,
⟨-8,0,1,11,ray [11, 14, 23, 24, 31],pair 23 2⟩,
⟨-8,0,2,10,ray [12, 15, 20, 25, 32],pair 25 1⟩,
⟨-8,0,3,10,ray [13, 16, 21, 26, 33],pair 26 1⟩,
⟨-8,0,4,11,[pair 14,pair 21,across 30 20,pair 31,pair 34,across 30 30],pair 31 1⟩,
⟨-8,0,5,9,ray [15, 22, 27, 32, 35, 37],pair 35⟩,
⟨-8,0,6,9,ray [16, 23, 28, 33, 36, 38],pair 36⟩,
⟨-8,0,7,9,ray [15, 17, 19, 25, 29, 37],pair 29 1⟩,
⟨-8,0,8,9,ray [16, 18, 19, 26, 29, 38],pair 29 2⟩,
⟨-8,0,9,8,ray [19, 27, 28, 37, 38, 39],pair 39⟩,
⟨-7,0,0,10,out0A 32 14 20 24 32 40,pair 32 2⟩,
⟨-7,0,1,10,ray [21, 24, 33, 34, 41],pair 33 2⟩,
⟨-7,0,2,9,ray [22, 25, 30, 35, 42],pair 35 1⟩,
⟨-7,0,3,9,ray [23, 26, 31, 36, 43],pair 36 1⟩,
⟨-7,0,4,10,[pair 24,pair 31,across 30 30,pair 41,pair 44,across 30 40],pair 41 1⟩,
⟨-7,0,5,8,ray [25, 32, 37, 42, 45, 47],pair 45⟩,
⟨-7,0,6,8,ray [26, 33, 38, 43, 46, 48],pair 46⟩,
⟨-7,0,7,8,ray [25, 27, 29, 35, 39, 47],pair 39 1⟩,
⟨-7,0,8,8,ray [26, 28, 29, 36, 39, 48],pair 39 2⟩,
⟨-7,0,9,7,ray [29, 37, 38, 47, 48, 49],pair 49⟩,
⟨-6,0,0,9,[across 32 24,pair 30,across 32 34,pair 42,[hop 10 0,.s 0 0]],pair 42 2⟩,
⟨-6,0,1,9,[pair 31,pair 34,pair 43,pair 44,[hop 10 1,.s 1 0]],pair 43 2⟩,
⟨-6,0,2,8,[pair 32,pair 35,pair 40,pair 45,[hop 10 2,.s 2 0]],pair 45 1⟩,
⟨-6,0,3,8,[pair 33,pair 36,pair 41,pair 46,[hop 10 3,.s 3 0]],pair 46 1⟩,
⟨-6,0,4,9,[pair 34,pair 41,across 30 40,[hop 10 1,.s 1 0],[hop 10 4,.s 4 0],[hop 28 0,downK 30 0]],[hop 10 1 1,.s 1 1]⟩,
⟨-6,0,5,7,[pair 35,pair 42,pair 47,[hop 10 2,.s 2 0],[hop 10 5,.s 5 0],[hop 10 7,.s 7 0]],[hop 10 5,.s 5 0]⟩,
⟨-6,0,6,7,[pair 36,pair 43,pair 48,[hop 10 3,.s 3 0],[hop 10 6,.s 6 0],[hop 10 8,.s 8 0]],[hop 10 6,.s 6 0]⟩,
⟨-6,0,7,7,[pair 35,pair 37,pair 39,pair 45,pair 49,[hop 10 7,.s 7 0]],pair 49 1⟩,
⟨-6,0,8,7,[pair 36,pair 38,pair 39,pair 46,pair 49,[hop 10 8,.s 8 0]],pair 49 2⟩,
⟨-6,0,9,6,[pair 39,pair 47,pair 48,[hop 10 7,.s 7 0],[hop 10 8,.s 8 0],[hop 10 9,.s 9 0]],[hop 10 9,.s 9 0]⟩]⟩,
⟨0,0,0,0,0,[(-2,-8,1),(1,-4,1),(2,8,-14),(-1,4,-1)],0,0,0,0,0,0,0,0,0,0,0,0,
[⟨-3,-1,0,14,[goTo 15 24,goTo 1 0,goTo 15 44,[.s 2 0],goTo 14 0],[.s 2 2]⟩,
⟨-3,-1,1,7,out1A 1 1 4 14,[.s 4 1]⟩,
⟨-3,-1,2,13,out2A 1 2 5 14,goTo 1 5 3⟩,
⟨-3,-1,3,8,out3A 1 3 6 14,[.s 1 2]⟩,
⟨-3,-1,4,6,[goTo 1 4,[.s 1 0],goTo 10 20,goTo 14 1,goTo 14 4,goTo 10 30],goTo 14 4⟩,
⟨-3,-1,5,12,out5A 1 5 14,[.s 7 3]⟩,
⟨-3,-1,6,8,out6A 1 6 14,goTo 14 3 1⟩,
⟨-3,-1,7,11,out7A 1 5 7 9 14,goTo 1 9 3⟩,
⟨-3,-1,8,9,out8A 1 6 8 9 14,[.s 6 2]⟩,
⟨-3,-1,9,10,out9A 1 9 14,[.s 8 4]⟩]⟩,
⟨1,-4,-1,0,0,[(-2,-8,15),(1,-4,1),(-1,4,-1)],-2,-8,15,16,0,0,0,0,10,0,0,0,
[⟨-7,-2,0,24,[advanceK 15 24,advanceK 1 0,advanceK 15 44,pair 2,across 15 0],pair 2 2⟩,
⟨-7,-2,1,17,[advanceK 1 1,advanceK 1 4,pair 3,pair 4,across 15 1],pair 4 1⟩,
⟨-7,-2,2,23,[advanceK 1 2,advanceK 1 5,pair 0,pair 5,across 15 2],advanceK 1 5 3⟩,
⟨-7,-2,3,18,[advanceK 1 3,advanceK 1 6,pair 1,pair 6,across 15 3],pair 1 2⟩,
⟨-7,-2,4,16,[advanceK 1 4,pair 1,turnK 32 20,across 15 1,across 15 4,turnK 32 30],across 15 4⟩,
⟨-7,-2,5,22,[advanceK 1 5,pair 2,pair 7,across 15 2,across 15 5,across 15 7],pair 7 3⟩,
⟨-7,-2,6,18,[advanceK 1 6,pair 3,pair 8,across 15 3,across 15 6,across 15 8],across 15 3 1⟩,
⟨-7,-2,7,21,[advanceK 1 5,advanceK 1 7,advanceK 1 9,pair 5,pair 9,across 15 7],advanceK 1 9 3⟩,
⟨-7,-2,8,19,[advanceK 1 6,advanceK 1 8,advanceK 1 9,pair 6,pair 9,across 15 8],pair 6 2⟩,
⟨-7,-2,9,20,[advanceK 1 9,pair 7,pair 8,across 15 7,across 15 8,across 15 9],pair 8 4⟩]⟩,
⟨1,8,-2,0,0,[(1,-4,2),(-2,-8,1),(2,8,-14)],1,-4,2,16,0,0,0,0,20,0,0,0,
[⟨-2,-1,0,14,[turnK 15 44,[hop 12 0,.s 100 0],turnK 15 64,pair 2,pair 10],pair 2 2⟩,
⟨-2,-1,1,6,out1B 12 1 101 4 104,[.s 4 1,.s 104 3]⟩,
⟨-2,-1,2,13,out2B 12 2 102 5 105,[hop 12 5 3,.s 105 3]⟩,
⟨-2,-1,3,7,out3B 12 3 103 6 106,pair 1 2⟩,
⟨-2,-1,4,5,[[hop 12 4,.s 104 0],pair 1,[hop 10 30,.s 120 0],pair 11,pair 14,[hop 10 40,.s 130 0]],[hop 10 40,.s 120 2]⟩,
⟨-2,-1,5,12,out5B 12 5 105,pair 7 3⟩,
⟨-2,-1,6,8,out6B 12 6 106,pair 3 3⟩,
⟨-2,-1,7,11,[[hop 12 5,.s 105 0],[hop 12 7,.s 107 0],[hop 12 9,.s 109 0],pair 5,pair 9,pair 17],[hop 12 9 3,.s 109 3]⟩,
⟨-2,-1,8,9,[[hop 12 6,.s 106 0],[hop 12 8,.s 108 0],[hop 12 9,.s 109 0],pair 6,pair 9,pair 18],[hop 12 6 5,.s 106 5]⟩,
⟨-2,-1,9,10,out9B 12 9 109,pair 8 4⟩,
⟨-1,-1,0,14,[turnK 15 64,pair 0,turnK 15 84,pair 12,pair 20],pair 12 2⟩,
⟨-1,-1,1,6,ray [1, 4, 13, 14, 21],pair 4 3⟩,
⟨-1,-1,2,13,ray [2, 5, 10, 15, 22],pair 5 3⟩,
⟨-1,-1,3,7,ray [3, 6, 11, 16, 23],pair 11 2⟩,
⟨-1,-1,4,5,[pair 4,pair 11,[hop 10 40,.s 130 0],pair 21,pair 24,[hop 0 0,downK 3 0]],[hop 10 40 2,.s 130 2]⟩,
⟨-1,-1,5,12,ray [5, 12, 17, 22, 25, 27],pair 17 3⟩,
⟨-1,-1,6,8,ray [6, 13, 18, 23, 26, 28],pair 13 3⟩,
⟨-1,-1,7,11,ray [5, 7, 9, 15, 19, 27],pair 9 3⟩,
⟨-1,-1,8,9,ray [6, 8, 9, 16, 19, 28],pair 6 5⟩,
⟨-1,-1,9,10,ray [9, 17, 18, 27, 28, 29],pair 18 4⟩,
⟨0,-1,0,14,[turnK 15 84,pair 10,turnK 15 104,pair 22,pair 40],pair 22 2⟩,
⟨0,-1,1,6,ray [11, 14, 23, 24, 41],pair 14 3⟩,
⟨0,-1,2,13,ray [12, 15, 20, 25, 42],pair 15 3⟩,
⟨0,-1,3,7,ray [13, 16, 21, 26, 43],pair 21 2⟩,
⟨0,-1,4,5,[pair 14,pair 21,[hop 0 0,downK 3 0],pair 41,pair 44,[hop 4 0,downK 17 0]],[hop 0 0 2,downK 3 0 2]⟩,
⟨0,-1,5,12,ray [15, 22, 27, 42, 45, 47],pair 27 3⟩,
⟨0,-1,6,8,ray [16, 23, 28, 43, 46, 48],pair 23 3⟩,
⟨0,-1,7,11,ray [15, 17, 19, 25, 29, 47],pair 19 3⟩,
⟨0,-1,8,9,ray [16, 18, 19, 26, 29, 48],pair 16 5⟩,
⟨0,-1,9,10,ray [19, 27, 28, 47, 48, 49],pair 28 4⟩,
⟨1,-2,0,24,[turnK 15 94,turnK 15 100,turnK 15 124,pair 32,pair 50],pair 32 2⟩,
⟨1,-2,1,16,[turnK 15 101,turnK 15 104,pair 33,pair 34,pair 51],turnK 15 104 3⟩,
⟨1,-2,2,23,[turnK 15 102,turnK 15 105,pair 30,pair 35,pair 52],turnK 15 105 3⟩,
⟨1,-2,3,17,[turnK 15 103,turnK 15 106,pair 31,pair 36,pair 53],pair 31 2⟩,
⟨1,-2,4,15,[turnK 15 104,pair 31,pair 40,pair 51,pair 54,pair 60],pair 40 2⟩,
⟨1,-2,5,22,[turnK 15 105,pair 32,pair 37,pair 52,pair 55,pair 57],pair 37 3⟩,
⟨1,-2,6,18,[turnK 15 106,pair 33,pair 38,pair 53,pair 56,pair 58],pair 33 3⟩,
⟨1,-2,7,21,[turnK 15 105,turnK 15 107,turnK 15 109,pair 35,pair 39,pair 57],turnK 15 109 3⟩,
⟨1,-2,8,19,[turnK 15 106,turnK 15 108,turnK 15 109,pair 36,pair 39,pair 58],turnK 15 106 5⟩,
⟨1,-2,9,20,[turnK 15 109,pair 37,pair 38,pair 57,pair 58,pair 59],pair 38 4⟩,
⟨1,-1,0,14,[turnK 15 104,pair 20,pair 34,pair 42,pair 60],pair 42 2⟩,
⟨1,-1,1,6,ray [21, 24, 43, 44, 61],pair 24 3⟩,
⟨1,-1,2,13,ray [22, 25, 40, 45, 62],pair 25 3⟩,
⟨1,-1,3,7,ray [23, 26, 41, 46, 63],pair 41 2⟩,
⟨1,-1,4,5,[pair 24,pair 41,[hop 4 0,downK 17 0],pair 61,pair 64,[hop 4 10,downK 19 0]],[hop 4 0 2,downK 17 0 2]⟩,
⟨1,-1,5,12,ray [25, 42, 47, 62, 65, 67],pair 47 3⟩,
⟨1,-1,6,8,ray [26, 43, 48, 63, 66, 68],pair 43 3⟩,
⟨1,-1,7,11,ray [25, 27, 29, 45, 49, 67],pair 29 3⟩,
⟨1,-1,8,9,ray [26, 28, 29, 46, 49, 68],pair 26 5⟩,
⟨1,-1,9,10,ray [29, 47, 48, 67, 68, 69],pair 48 4⟩,
⟨2,-2,0,24,[turnK 15 124,pair 30,turnK 15 134,pair 52,pair 70],pair 52 2⟩,
⟨2,-2,1,16,ray [31, 34, 53, 54, 71],pair 34 3⟩,
⟨2,-2,2,23,ray [32, 35, 50, 55, 72],pair 35 3⟩,
⟨2,-2,3,17,ray [33, 36, 51, 56, 73],pair 51 2⟩,
⟨2,-2,4,15,ray [34, 51, 60, 71, 74, 80],pair 60 2⟩,
⟨2,-2,5,22,ray [35, 52, 57, 72, 75, 77],pair 57 3⟩,
⟨2,-2,6,18,ray [36, 53, 58, 73, 76, 78],pair 53 3⟩,
⟨2,-2,7,21,ray [35, 37, 39, 55, 59, 77],pair 39 3⟩,
⟨2,-2,8,19,ray [36, 38, 39, 56, 59, 78],pair 36 5⟩,
⟨2,-2,9,20,ray [39, 57, 58, 77, 78, 79],pair 58 4⟩,
⟨2,-1,0,14,ray [34, 40, 54, 62, 80],pair 62 2⟩,
⟨2,-1,1,6,ray [41, 44, 63, 64, 81],pair 44 3⟩,
⟨2,-1,2,13,ray [42, 45, 60, 65, 82],pair 45 3⟩,
⟨2,-1,3,7,ray [43, 46, 61, 66, 83],pair 61 2⟩,
⟨2,-1,4,5,[pair 44,pair 61,[hop 4 10,downK 19 0],pair 81,pair 84,[hop 4 20,downK 19 10]],[hop 4 10 2,downK 19 0 2]⟩,
⟨2,-1,5,12,ray [45, 62, 67, 82, 85, 87],pair 67 3⟩,
⟨2,-1,6,8,ray [46, 63, 68, 83, 86, 88],pair 63 3⟩,
⟨2,-1,7,11,ray [45, 47, 49, 65, 69, 87],pair 49 3⟩,
⟨2,-1,8,9,ray [46, 48, 49, 66, 69, 88],pair 46 5⟩,
⟨2,-1,9,10,ray [49, 67, 68, 87, 88, 89],pair 68 4⟩,
⟨3,-2,0,24,[turnK 15 134,pair 50,turnK 15 144,pair 72,pair 90],pair 72 2⟩,
⟨3,-2,1,16,ray [51, 54, 73, 74, 91],pair 54 3⟩,
⟨3,-2,2,23,ray [52, 55, 70, 75, 92],pair 55 3⟩,
⟨3,-2,3,17,ray [53, 56, 71, 76, 93],pair 71 2⟩,
⟨3,-2,4,15,[pair 54,pair 71,pair 80,pair 91,pair 94,[hop 2 0,downK 3 10]],pair 80 2⟩,
⟨3,-2,5,22,ray [55, 72, 77, 92, 95, 97],pair 77 3⟩,
⟨3,-2,6,18,ray [56, 73, 78, 93, 96, 98],pair 73 3⟩,
⟨3,-2,7,21,ray [55, 57, 59, 75, 79, 97],pair 59 3⟩,
⟨3,-2,8,19,ray [56, 58, 59, 76, 79, 98],pair 56 5⟩,
⟨3,-2,9,20,ray [59, 77, 78, 97, 98, 99],pair 78 4⟩,
⟨3,-1,0,14,[pair 54,pair 60,pair 74,pair 82,[hop 2 0,downK 3 10]],pair 82 2⟩,
⟨3,-1,1,6,[pair 61,pair 64,pair 83,pair 84,[hop 2 1,downK 3 11]],pair 64 3⟩,
⟨3,-1,2,13,[pair 62,pair 65,pair 80,pair 85,[hop 2 2,downK 3 12]],pair 65 3⟩,
⟨3,-1,3,7,[pair 63,pair 66,pair 81,pair 86,[hop 2 3,downK 3 13]],pair 81 2⟩,
⟨3,-1,4,6,[pair 64,pair 81,[hop 4 20,downK 19 10],[hop 2 1,downK 3 11],[hop 2 4,downK 3 14],[hop 4 30,downK 19 20]],pair 64 4⟩,
⟨3,-1,5,12,[pair 65,pair 82,pair 87,[hop 2 2,downK 3 12],[hop 2 5,downK 3 15],[hop 2 7,downK 3 17]],pair 87 3⟩,
⟨3,-1,6,8,[pair 66,pair 83,pair 88,[hop 2 3,downK 3 13],[hop 2 6,downK 3 16],[hop 2 8,downK 3 18]],pair 83 3⟩,
⟨3,-1,7,11,[pair 65,pair 67,pair 69,pair 85,pair 89,[hop 2 7,downK 3 17]],pair 69 3⟩,
⟨3,-1,8,9,[pair 66,pair 68,pair 69,pair 86,pair 89,[hop 2 8,downK 3 18]],pair 66 5⟩,
⟨3,-1,9,10,[pair 69,pair 87,pair 88,[hop 2 7,downK 3 17],[hop 2 8,downK 3 18],[hop 2 9,downK 3 19]],pair 88 4⟩,
⟨4,-2,0,24,[turnK 15 144,pair 70,turnK 15 154,pair 92,pair 110],pair 92 2⟩,
⟨4,-2,1,16,ray [71, 74, 93, 94, 111],pair 74 3⟩,
⟨4,-2,2,23,ray [72, 75, 90, 95, 112],pair 75 3⟩,
⟨4,-2,3,17,ray [73, 76, 91, 96, 113],pair 91 2⟩,
⟨4,-2,4,15,[pair 74,pair 91,[hop 2 0,downK 3 10],pair 111,pair 114,[hop 16 0,downK 17 10]],[hop 2 0 2,downK 3 10 2]⟩,
⟨4,-2,5,22,ray [75, 92, 97, 112, 115, 117],pair 97 3⟩,
⟨4,-2,6,18,ray [76, 93, 98, 113, 116, 118],pair 93 3⟩,
⟨4,-2,7,21,ray [75, 77, 79, 95, 99, 117],pair 79 3⟩,
⟨4,-2,8,19,ray [76, 78, 79, 96, 99, 118],pair 76 5⟩,
⟨4,-2,9,20,ray [79, 97, 98, 117, 118, 119],pair 98 4⟩,
⟨5,-3,0,34,[[hop 15 24 0 0 0 0 0 0 1,hop 15 24 0 0 0 0 1 0 2],turnK 15 150,[hop 15 44 0 0 0 0 0 0 1,hop 15 44 0 0 0 0 1 0 2],pair 102,pair 0],pair 102 2⟩,
⟨5,-3,1,26,[turnK 15 151,turnK 15 154,pair 103,pair 104,pair 1],turnK 15 154 3⟩,
⟨5,-3,2,33,[turnK 15 152,turnK 15 155,pair 100,pair 105,pair 2],turnK 15 155 3⟩,
⟨5,-3,3,27,[turnK 15 153,turnK 15 156,pair 101,pair 106,pair 3],pair 101 2⟩,
⟨5,-3,4,25,[turnK 15 154,pair 101,pair 110,pair 1,pair 4,pair 120],pair 110 2⟩,
⟨5,-3,5,32,[turnK 15 155,pair 102,pair 107,pair 2,pair 5,pair 7],pair 107 3⟩,
⟨5,-3,6,28,[turnK 15 156,pair 103,pair 108,pair 3,pair 6,pair 8],pair 103 3⟩,
⟨5,-3,7,31,[turnK 15 155,turnK 15 157,turnK 15 159,pair 105,pair 109,pair 7],turnK 15 159 3⟩,
⟨5,-3,8,29,[turnK 15 156,turnK 15 158,turnK 15 159,pair 106,pair 109,pair 8],turnK 15 156 5⟩,
⟨5,-3,9,30,[turnK 15 159,pair 107,pair 108,pair 7,pair 8,pair 9],pair 108 4⟩,
⟨5,-2,0,24,[turnK 15 154,pair 90,pair 104,pair 112,pair 120],pair 112 2⟩,
⟨5,-2,1,16,ray [91, 94, 113, 114, 121],pair 94 3⟩,
⟨5,-2,2,23,ray [92, 95, 110, 115, 122],pair 95 3⟩,
⟨5,-2,3,17,ray [93, 96, 111, 116, 123],pair 111 2⟩,
⟨5,-2,4,15,[pair 94,pair 111,[hop 16 0,downK 17 10],pair 121,pair 124,[hop 18 0,downK 19 40]],[hop 16 0 2,downK 17 10 2]⟩,
⟨5,-2,5,22,ray [95, 112, 117, 122, 125, 127],pair 117 3⟩,
⟨5,-2,6,18,ray [96, 113, 118, 123, 126, 128],pair 113 3⟩,
⟨5,-2,7,21,ray [95, 97, 99, 115, 119, 127],pair 99 3⟩,
⟨5,-2,8,19,ray [96, 98, 99, 116, 119, 128],pair 96 5⟩,
⟨5,-2,9,20,ray [99, 117, 118, 127, 128, 129],pair 118 4⟩,
⟨6,-2,0,24,ray [104, 110, 4, 122, 130],pair 122 2⟩,
⟨6,-2,1,16,ray [111, 114, 123, 124, 131],pair 114 3⟩,
⟨6,-2,2,23,ray [112, 115, 120, 125, 132],pair 115 3⟩,
⟨6,-2,3,17,ray [113, 116, 121, 126, 133],pair 121 2⟩,
⟨6,-2,4,15,[pair 114,pair 121,[hop 18 0,downK 19 40],pair 131,pair 134,[hop 18 10,downK 19 60]],[hop 18 0 2,downK 19 40 2]⟩,
⟨6,-2,5,22,ray [115, 122, 127, 132, 135, 137],pair 127 3⟩,
⟨6,-2,6,18,ray [116, 123, 128, 133, 136, 138],pair 123 3⟩,
⟨6,-2,7,21,ray [115, 117, 119, 125, 129, 137],pair 119 3⟩,
⟨6,-2,8,19,ray [116, 118, 119, 126, 129, 138],pair 116 5⟩,
⟨6,-2,9,20,ray [119, 127, 128, 137, 138, 139],pair 128 4⟩,
⟨7,-2,0,24,[pair 4,pair 120,pair 14,pair 132,across 3 0],pair 132 2⟩,
⟨7,-2,1,16,[pair 121,pair 124,pair 133,pair 134,across 3 1],pair 124 3⟩,
⟨7,-2,2,23,[pair 122,pair 125,pair 130,pair 135,across 3 2],pair 125 3⟩,
⟨7,-2,3,17,[pair 123,pair 126,pair 131,pair 136,across 3 3],pair 131 2⟩,
⟨7,-2,4,16,[pair 124,pair 131,[hop 18 10,downK 19 60],across 3 1,across 3 4,[hop 18 20,downK 19 70]],pair 124 4⟩,
⟨7,-2,5,22,[pair 125,pair 132,pair 137,across 3 2,across 3 5,across 3 7],pair 137 3⟩,
⟨7,-2,6,18,[pair 126,pair 133,pair 138,across 3 3,across 3 6,across 3 8],pair 133 3⟩,
⟨7,-2,7,21,[pair 125,pair 127,pair 129,pair 135,pair 139,across 3 7],pair 129 3⟩,
⟨7,-2,8,19,[pair 126,pair 128,pair 129,pair 136,pair 139,across 3 8],pair 126 5⟩,
⟨7,-2,9,20,[pair 129,pair 137,pair 138,across 3 7,across 3 8,across 3 9],pair 138 4⟩]⟩,
⟨2,-4,-1,8,-2,[(-2,-8,15),(1,-4,2)],-2,-8,15,16,1,-4,2,16,10,20,2,1,
[⟨-6,-2,0,24,[quad 44,joinK 13 0 110,quad 64,quad 2,quad 10],quad 2 2⟩,
⟨-6,-2,1,16,[joinK 13 1 111,joinK 13 4 114,quad 3,quad 4,quad 11],[.s 4 1,.s 4 1,.s 114 3,.s 114 3]⟩,
⟨-6,-2,2,23,[joinK 13 2 112,joinK 13 5 115,quad 0,quad 5,quad 12],joinK 13 5 115 3 3⟩,
⟨-6,-2,3,17,[joinK 13 3 113,joinK 13 6 116,quad 1,quad 6,quad 13],quad 1 2⟩,
⟨-6,-2,4,15,[joinK 13 4 114,quad 1,[hop 32 30,kToJ 32 30,.s 130 0,.s 130 0],quad 11,quad 14,[hop 32 40,kToJ 32 40,.s 140 0,.s 140 0]],[hop 32 40,kToJ 32 40,.s 130 2,.s 130 2]⟩,
⟨-6,-2,5,22,[joinK 13 5 115,quad 2,quad 7,quad 12,quad 15,quad 17],quad 7 3⟩,
⟨-6,-2,6,18,[joinK 13 6 116,quad 3,quad 8,quad 13,quad 16,quad 18],quad 3 3⟩,
⟨-6,-2,7,21,[joinK 13 5 115,joinK 13 7 117,joinK 13 9 119,quad 5,quad 9,quad 17],joinK 13 9 119 3 3⟩,
⟨-6,-2,8,19,[joinK 13 6 116,joinK 13 8 118,joinK 13 9 119,quad 6,quad 9,quad 18],joinK 13 6 116 5 5⟩,
⟨-6,-2,9,20,[joinK 13 9 119,quad 7,quad 8,quad 17,quad 18,quad 19],quad 8 4⟩,
⟨-5,-2,0,24,cone [64, 0, 84, 12, 20],quad 12 2⟩,
⟨-5,-2,1,16,cone [1, 4, 13, 14, 21],quad 4 3⟩,
⟨-5,-2,2,23,cone [2, 5, 10, 15, 22],quad 5 3⟩,
⟨-5,-2,3,17,cone [3, 6, 11, 16, 23],quad 11 2⟩,
⟨-5,-2,4,15,[quad 4,quad 11,[hop 32 40,kToJ 32 40,.s 140 0,.s 140 0],quad 21,quad 24,joinK 1 0 150],[hop 32 40 2,kToJ 32 40 2,.s 140 2,.s 140 2]⟩,
⟨-5,-2,5,22,cone [5, 12, 17, 22, 25, 27],quad 17 3⟩,
⟨-5,-2,6,18,cone [6, 13, 18, 23, 26, 28],quad 13 3⟩,
⟨-5,-2,7,21,cone [5, 7, 9, 15, 19, 27],quad 9 3⟩,
⟨-5,-2,8,19,cone [6, 8, 9, 16, 19, 28],quad 6 5⟩,
⟨-5,-2,9,20,cone [9, 17, 18, 27, 28, 29],quad 18 4⟩,
⟨-4,-2,0,24,cone [84, 10, 104, 22, 40],quad 22 2⟩,
⟨-4,-2,1,16,cone [11, 14, 23, 24, 41],quad 14 3⟩,
⟨-4,-2,2,23,cone [12, 15, 20, 25, 42],quad 15 3⟩,
⟨-4,-2,3,17,cone [13, 16, 21, 26, 43],quad 21 2⟩,
⟨-4,-2,4,15,[quad 14,quad 21,joinK 1 0 150,quad 41,quad 44,[hop 12 0,downK 13 0,hop 14 100 0 0 1,.s 110 0]],joinK 1 0 150 2 2⟩,
⟨-4,-2,5,22,cone [15, 22, 27, 42, 45, 47],quad 27 3⟩,
⟨-4,-2,6,18,cone [16, 23, 28, 43, 46, 48],quad 23 3⟩,
⟨-4,-2,7,21,cone [15, 17, 19, 25, 29, 47],quad 19 3⟩,
⟨-4,-2,8,19,cone [16, 18, 19, 26, 29, 48],quad 16 5⟩,
⟨-4,-2,9,20,cone [19, 27, 28, 47, 48, 49],quad 28 4⟩,
⟨-3,-3,0,34,cone [94, 100, 124, 32, 50],quad 32 2⟩,
⟨-3,-3,1,26,cone [101, 104, 33, 34, 51],quad 104 3⟩,
⟨-3,-3,2,33,cone [102, 105, 30, 35, 52],quad 105 3⟩,
⟨-3,-3,3,27,cone [103, 106, 31, 36, 53],quad 31 2⟩,
⟨-3,-3,4,25,cone [104, 31, 40, 51, 54, 60],quad 40 2⟩,
⟨-3,-3,5,32,cone [105, 32, 37, 52, 55, 57],quad 37 3⟩,
⟨-3,-3,6,28,cone [106, 33, 38, 53, 56, 58],quad 33 3⟩,
⟨-3,-3,7,31,cone [105, 107, 109, 35, 39, 57],quad 109 3⟩,
⟨-3,-3,8,29,cone [106, 108, 109, 36, 39, 58],quad 106 5⟩,
⟨-3,-3,9,30,cone [109, 37, 38, 57, 58, 59],quad 38 4⟩,
⟨-3,-2,0,24,cone [104, 20, 34, 42, 60],quad 42 2⟩,
⟨-3,-2,1,16,cone [21, 24, 43, 44, 61],quad 24 3⟩,
⟨-3,-2,2,23,cone [22, 25, 40, 45, 62],quad 25 3⟩,
⟨-3,-2,3,17,cone [23, 26, 41, 46, 63],quad 41 2⟩,
⟨-3,-2,4,15,[quad 24,quad 41,[hop 12 0,downK 13 0,hop 14 100 0 0 1,.s 110 0],quad 61,quad 64,joinJ 14 0 0],[hop 12 0 2,downK 13 0 2,hop 14 100 2 0 1,.s 110 2]⟩,
⟨-3,-2,5,22,cone [25, 42, 47, 62, 65, 67],quad 47 3⟩,
⟨-3,-2,6,18,cone [26, 43, 48, 63, 66, 68],quad 43 3⟩,
⟨-3,-2,7,21,cone [25, 27, 29, 45, 49, 67],quad 29 3⟩,
⟨-3,-2,8,19,cone [26, 28, 29, 46, 49, 68],quad 26 5⟩,
⟨-3,-2,9,20,cone [29, 47, 48, 67, 68, 69],quad 48 4⟩,
⟨-2,-3,0,34,cone [124, 30, 134, 52, 70],quad 52 2⟩,
⟨-2,-3,1,26,cone [31, 34, 53, 54, 71],quad 34 3⟩,
⟨-2,-3,2,33,cone [32, 35, 50, 55, 72],quad 35 3⟩,
⟨-2,-3,3,27,cone [33, 36, 51, 56, 73],quad 51 2⟩,
⟨-2,-3,4,25,cone [34, 51, 60, 71, 74, 80],quad 60 2⟩,
⟨-2,-3,5,32,cone [35, 52, 57, 72, 75, 77],quad 57 3⟩,
⟨-2,-3,6,28,cone [36, 53, 58, 73, 76, 78],quad 53 3⟩,
⟨-2,-3,7,31,cone [35, 37, 39, 55, 59, 77],quad 39 3⟩,
⟨-2,-3,8,29,cone [36, 38, 39, 56, 59, 78],quad 36 5⟩,
⟨-2,-3,9,30,cone [39, 57, 58, 77, 78, 79],quad 58 4⟩,
⟨-2,-2,0,24,cone [34, 40, 54, 62, 80],quad 62 2⟩,
⟨-2,-2,1,16,cone [41, 44, 63, 64, 81],quad 44 3⟩,
⟨-2,-2,2,23,cone [42, 45, 60, 65, 82],quad 45 3⟩,
⟨-2,-2,3,17,cone [43, 46, 61, 66, 83],quad 61 2⟩,
⟨-2,-2,4,15,[quad 44,quad 61,joinJ 14 0 0,quad 81,quad 84,joinJ 14 10 10],joinJ 14 0 0 2 2⟩,
⟨-2,-2,5,22,cone [45, 62, 67, 82, 85, 87],quad 67 3⟩,
⟨-2,-2,6,18,cone [46, 63, 68, 83, 86, 88],quad 63 3⟩,
⟨-2,-2,7,21,cone [45, 47, 49, 65, 69, 87],quad 49 3⟩,
⟨-2,-2,8,19,cone [46, 48, 49, 66, 69, 88],quad 46 5⟩,
⟨-2,-2,9,20,cone [49, 67, 68, 87, 88, 89],quad 68 4⟩,
⟨-1,-3,0,34,cone [134, 50, 144, 72, 90],quad 72 2⟩,
⟨-1,-3,1,26,cone [51, 54, 73, 74, 91],quad 54 3⟩,
⟨-1,-3,2,33,cone [52, 55, 70, 75, 92],quad 55 3⟩,
⟨-1,-3,3,27,cone [53, 56, 71, 76, 93],quad 71 2⟩,
⟨-1,-3,4,25,cone [54, 71, 80, 91, 94, 100],quad 80 2⟩,
⟨-1,-3,5,32,cone [55, 72, 77, 92, 95, 97],quad 77 3⟩,
⟨-1,-3,6,28,cone [56, 73, 78, 93, 96, 98],quad 73 3⟩,
⟨-1,-3,7,31,cone [55, 57, 59, 75, 79, 97],quad 59 3⟩,
⟨-1,-3,8,29,cone [56, 58, 59, 76, 79, 98],quad 56 5⟩,
⟨-1,-3,9,30,cone [59, 77, 78, 97, 98, 99],quad 78 4⟩,
⟨-1,-2,0,24,cone [54, 60, 74, 82, 100],quad 82 2⟩,
⟨-1,-2,1,16,cone [61, 64, 83, 84, 101],quad 64 3⟩,
⟨-1,-2,2,23,cone [62, 65, 80, 85, 102],quad 65 3⟩,
⟨-1,-2,3,17,cone [63, 66, 81, 86, 103],quad 81 2⟩,
⟨-1,-2,4,15,[quad 64,quad 81,joinJ 14 10 10,quad 101,quad 104,joinJ 14 20 20],joinJ 14 10 10 2 2⟩,
⟨-1,-2,5,22,cone [65, 82, 87, 102, 105, 107],quad 87 3⟩,
⟨-1,-2,6,18,cone [66, 83, 88, 103, 106, 108],quad 83 3⟩,
⟨-1,-2,7,21,cone [65, 67, 69, 85, 89, 107],quad 69 3⟩,
⟨-1,-2,8,19,cone [66, 68, 69, 86, 89, 108],quad 66 5⟩,
⟨-1,-2,9,20,cone [69, 87, 88, 107, 108, 109],quad 88 4⟩,
⟨0,-3,0,34,cone [144, 70, 154, 92, 120],quad 92 2⟩,
⟨0,-3,1,26,cone [71, 74, 93, 94, 121],quad 74 3⟩,
⟨0,-3,2,33,cone [72, 75, 90, 95, 122],quad 75 3⟩,
⟨0,-3,3,27,cone [73, 76, 91, 96, 123],quad 91 2⟩,
⟨0,-3,4,25,[quad 74,quad 91,quad 100,quad 121,quad 124,joinJ 14 30 30],quad 100 2⟩,
⟨0,-3,5,32,cone [75, 92, 97, 122, 125, 127],quad 97 3⟩,
⟨0,-3,6,28,cone [76, 93, 98, 123, 126, 128],quad 93 3⟩,
⟨0,-3,7,31,cone [75, 77, 79, 95, 99, 127],quad 79 3⟩,
⟨0,-3,8,29,cone [76, 78, 79, 96, 99, 128],quad 76 5⟩,
⟨0,-3,9,30,cone [79, 97, 98, 127, 128, 129],quad 98 4⟩,
⟨0,-2,0,24,[quad 74,quad 80,quad 94,quad 102,joinJ 14 30 30],quad 102 2⟩,
⟨0,-2,1,16,[quad 81,quad 84,quad 103,quad 104,joinJ 14 31 31],quad 84 3⟩,
⟨0,-2,2,23,[quad 82,quad 85,quad 100,quad 105,joinJ 14 32 32],quad 85 3⟩,
⟨0,-2,3,17,[quad 83,quad 86,quad 101,quad 106,joinJ 14 33 33],quad 101 2⟩,
⟨0,-2,4,15,[quad 84,quad 101,joinJ 14 20 20,joinJ 14 31 31,joinJ 14 34 34,joinJ 14 40 40],joinJ 14 20 20 2 2⟩,
⟨0,-2,5,22,[quad 85,quad 102,quad 107,joinJ 14 32 32,joinJ 14 35 35,joinJ 14 37 37],quad 107 3⟩,
⟨0,-2,6,18,[quad 86,quad 103,quad 108,joinJ 14 33 33,joinJ 14 36 36,joinJ 14 38 38],quad 103 3⟩,
⟨0,-2,7,21,[quad 85,quad 87,quad 89,quad 105,quad 109,joinJ 14 37 37],quad 89 3⟩,
⟨0,-2,8,19,[quad 86,quad 88,quad 89,quad 106,quad 109,joinJ 14 38 38],quad 86 5⟩,
⟨0,-2,9,20,[quad 89,quad 107,quad 108,joinJ 14 37 37,joinJ 14 38 38,joinJ 14 39 39],quad 108 4⟩,
⟨1,-4,0,44,cone [24, 150, 44, 112, 0],quad 112 2⟩,
⟨1,-4,1,36,cone [151, 154, 113, 114, 1],quad 154 3⟩,
⟨1,-4,2,43,cone [152, 155, 110, 115, 2],quad 155 3⟩,
⟨1,-4,3,37,cone [153, 156, 111, 116, 3],quad 111 2⟩,
⟨1,-4,4,35,cone [154, 111, 120, 1, 4, 130],quad 120 2⟩,
⟨1,-4,5,42,cone [155, 112, 117, 2, 5, 7],quad 117 3⟩,
⟨1,-4,6,38,cone [156, 113, 118, 3, 6, 8],quad 113 3⟩,
⟨1,-4,7,41,cone [155, 157, 159, 115, 119, 7],quad 159 3⟩,
⟨1,-4,8,39,cone [156, 158, 159, 116, 119, 8],quad 156 5⟩,
⟨1,-4,9,40,cone [159, 117, 118, 7, 8, 9],quad 118 4⟩,
⟨1,-3,0,34,cone [154, 90, 114, 122, 130],quad 122 2⟩,
⟨1,-3,1,26,cone [91, 94, 123, 124, 131],quad 94 3⟩,
⟨1,-3,2,33,cone [92, 95, 120, 125, 132],quad 95 3⟩,
⟨1,-3,3,27,cone [93, 96, 121, 126, 133],quad 121 2⟩,
⟨1,-3,4,25,[quad 94,quad 121,joinJ 14 30 30,quad 131,quad 134,joinJ 14 50 50],joinJ 14 30 30 2 2⟩,
⟨1,-3,5,32,cone [95, 122, 127, 132, 135, 137],quad 127 3⟩,
⟨1,-3,6,28,cone [96, 123, 128, 133, 136, 138],quad 123 3⟩,
⟨1,-3,7,31,cone [95, 97, 99, 125, 129, 137],quad 99 3⟩,
⟨1,-3,8,29,cone [96, 98, 99, 126, 129, 138],quad 96 5⟩,
⟨1,-3,9,30,cone [99, 127, 128, 137, 138, 139],quad 128 4⟩,
⟨2,-3,0,34,cone [114, 120, 4, 132, 140],quad 132 2⟩,
⟨2,-3,1,26,cone [121, 124, 133, 134, 141],quad 124 3⟩,
⟨2,-3,2,33,cone [122, 125, 130, 135, 142],quad 125 3⟩,
⟨2,-3,3,27,cone [123, 126, 131, 136, 143],quad 131 2⟩,
⟨2,-3,4,25,[quad 124,quad 131,joinJ 14 50 50,quad 141,quad 144,joinJ 14 70 70],joinJ 14 50 50 2 2⟩,
⟨2,-3,5,32,cone [125, 132, 137, 142, 145, 147],quad 137 3⟩,
⟨2,-3,6,28,cone [126, 133, 138, 143, 146, 148],quad 133 3⟩,
⟨2,-3,7,31,cone [125, 127, 129, 135, 139, 147],quad 129 3⟩,
⟨2,-3,8,29,cone [126, 128, 129, 136, 139, 148],quad 126 5⟩,
⟨2,-3,9,30,cone [129, 137, 138, 147, 148, 149],quad 138 4⟩,
⟨3,-3,0,34,cone [4, 130, 14, 142, 150],quad 142 2⟩,
⟨3,-3,1,26,cone [131, 134, 143, 144, 151],quad 134 3⟩,
⟨3,-3,2,33,cone [132, 135, 140, 145, 152],quad 135 3⟩,
⟨3,-3,3,27,cone [133, 136, 141, 146, 153],quad 141 2⟩,
⟨3,-3,4,25,[quad 134,quad 141,joinJ 14 70 70,quad 151,quad 154,joinJ 14 90 90],joinJ 14 70 70 2 2⟩,
⟨3,-3,5,32,cone [135, 142, 147, 152, 155, 157],quad 147 3⟩,
⟨3,-3,6,28,cone [136, 143, 148, 153, 156, 158],quad 143 3⟩,
⟨3,-3,7,31,cone [135, 137, 139, 145, 149, 157],quad 139 3⟩,
⟨3,-3,8,29,cone [136, 138, 139, 146, 149, 158],quad 136 5⟩,
⟨3,-3,9,30,cone [139, 147, 148, 157, 158, 159],quad 148 4⟩,
⟨4,-3,0,34,[quad 14,quad 140,quad 24,quad 152,joinJ 14 100 110],quad 152 2⟩,
⟨4,-3,1,26,[quad 141,quad 144,quad 153,quad 154,joinJ 14 101 111],quad 144 3⟩,
⟨4,-3,2,33,[quad 142,quad 145,quad 150,quad 155,joinJ 14 102 112],quad 145 3⟩,
⟨4,-3,3,27,[quad 143,quad 146,quad 151,quad 156,joinJ 14 103 113],quad 151 2⟩,
⟨4,-3,4,25,[quad 144,quad 151,joinJ 14 90 90,joinJ 14 101 111,joinJ 14 104 114,joinJ 14 110 120],joinJ 14 90 90 2 2⟩,
⟨4,-3,5,32,[quad 145,quad 152,quad 157,joinJ 14 102 112,joinJ 14 105 115,joinJ 14 107 117],quad 157 3⟩,
⟨4,-3,6,28,[quad 146,quad 153,quad 158,joinJ 14 103 113,joinJ 14 106 116,joinJ 14 108 118],quad 153 3⟩,
⟨4,-3,7,31,[quad 145,quad 147,quad 149,quad 155,quad 159,joinJ 14 107 117],quad 149 3⟩,
⟨4,-3,8,29,[quad 146,quad 148,quad 149,quad 156,quad 159,joinJ 14 108 118],quad 146 5⟩,
⟨4,-3,9,30,[quad 149,quad 157,quad 158,joinJ 14 107 117,joinJ 14 108 118,joinJ 14 109 119],quad 158 4⟩]⟩,
⟨0,0,0,0,0,[(0,-5,1),(2,8,1),(0,5,-5),(-2,-8,-2)],0,0,0,0,0,0,0,0,0,0,0,0,
[⟨5,-1,0,14,[goTo 14 94,goTo 2 0,goTo 14 114,[.s 2 0],goTo 18 0],[.s 2 2]⟩,
⟨5,-1,1,8,out1A 2 1 4 18,goTo 2 1 4⟩,
⟨5,-1,2,13,out2A 2 2 5 18,goTo 2 5 3⟩,
⟨5,-1,3,9,out3A 2 3 6 18,goTo 2 3 4⟩,
⟨5,-1,4,8,[goTo 2 4,[.s 1 0],goTo 4 40,goTo 18 1,goTo 18 4,goTo 5 0],goTo 2 4 4⟩,
⟨5,-1,5,12,out5A 2 5 18,[.s 7 3]⟩,
⟨5,-1,6,10,out6A 2 6 18,goTo 2 6 4⟩,
⟨5,-1,7,11,out7A 2 5 7 9 18,goTo 2 9 3⟩,
⟨5,-1,8,10,out8A 2 6 8 9 18,goTo 2 6 5⟩,
⟨5,-1,9,11,out9A 2 9 18,goTo 2 9 5⟩]⟩,
⟨1,8,-2,0,0,[(0,-5,6),(2,8,1),(-2,-8,-2)],0,-5,6,10,0,0,0,0,20,0,0,0,
[⟨9,-2,0,24,[advanceK 14 24,across 3 0,advanceK 14 44,pair 2,across 19 0],pair 2 2⟩,
⟨9,-2,1,18,[across 3 1,across 3 4,pair 3,pair 4,across 19 1],across 3 1 4⟩,
⟨9,-2,2,23,[across 3 2,across 3 5,pair 0,pair 5,across 19 2],across 3 5 3⟩,
⟨9,-2,3,19,[across 3 3,across 3 6,pair 1,pair 6,across 19 3],across 3 3 4⟩,
⟨9,-2,4,18,[across 3 4,pair 1,[hop 18 30,downK 19 80],across 19 1,across 19 4,[hop 18 40,downK 19 90]],across 3 4 4⟩,
⟨9,-2,5,22,[across 3 5,pair 2,pair 7,across 19 2,across 19 5,across 19 7],pair 7 3⟩,
⟨9,-2,6,20,[across 3 6,pair 3,pair 8,across 19 3,across 19 6,across 19 8],across 3 6 4⟩,
⟨9,-2,7,21,[across 3 5,across 3 7,across 3 9,pair 5,pair 9,across 19 7],across 3 9 3⟩,
⟨9,-2,8,20,[across 3 6,across 3 8,across 3 9,pair 6,pair 9,across 19 8],across 3 6 5⟩,
⟨9,-2,9,21,[across 3 9,pair 7,pair 8,across 19 7,across 19 8,across 19 9],across 3 9 5⟩,
⟨13,-3,0,34,[advanceK 14 94,across 3 10,advanceK 14 114,pair 12,across 19 40],pair 12 2⟩,
⟨13,-3,1,28,[across 3 11,across 3 14,pair 13,pair 14,across 19 41],across 3 11 4⟩,
⟨13,-3,2,33,[across 3 12,across 3 15,pair 10,pair 15,across 19 42],across 3 15 3⟩,
⟨13,-3,3,29,[across 3 13,across 3 16,pair 11,pair 16,across 19 43],across 3 13 4⟩,
⟨13,-3,4,28,[across 3 14,pair 11,across 19 30,across 19 41,across 19 44,across 19 50],across 3 14 4⟩,
⟨13,-3,5,32,[across 3 15,pair 12,pair 17,across 19 42,across 19 45,across 19 47],pair 17 3⟩,
⟨13,-3,6,30,[across 3 16,pair 13,pair 18,across 19 43,across 19 46,across 19 48],across 3 16 4⟩,
⟨13,-3,7,31,[across 3 15,across 3 17,across 3 19,pair 15,pair 19,across 19 47],across 3 19 3⟩,
⟨13,-3,8,30,[across 3 16,across 3 18,across 3 19,pair 16,pair 19,across 19 48],across 3 16 5⟩,
⟨13,-3,9,31,[across 3 19,pair 17,pair 18,across 19 47,across 19 48,across 19 49],across 3 19 5⟩]⟩,
⟨1,5,0,0,0,[(2,8,3),(0,-5,1),(0,5,-5)],2,8,3,10,0,0,0,0,5,0,0,0,
[⟨6,-1,0,14,[[hop 14 114,downKToJ 19 4],[hop 16 0,.s 40 0],[hop 14 124,downKToJ 19 14],pair 2,pair 10],[.s 2 2,.s 40 4]⟩,
⟨6,-1,1,9,out1B 16 1 41 4 44,[hop 16 1 4,.s 41 4]⟩,
⟨6,-1,2,13,out2B 16 2 42 5 45,[hop 16 5 3,.s 42 4]⟩,
⟨6,-1,3,10,out3B 16 3 43 6 46,[hop 16 3 4,.s 43 4]⟩,
⟨6,-1,4,9,[[hop 16 4,.s 44 0],pair 1,across 5 0,pair 11,pair 14,across 5 10],[hop 16 4 4,.s 44 4]⟩,
⟨6,-1,5,13,out5B 16 5 45,[hop 16 5 4,.s 45 4]⟩,
⟨6,-1,6,11,out6B 16 6 46,[hop 16 6 4,.s 46 4]⟩,
⟨6,-1,7,12,[[hop 16 5,.s 45 0],[hop 16 7,.s 47 0],[hop 16 9,.s 49 0],pair 5,pair 9,pair 17],[hop 16 7 5,.s 47 5]⟩,
⟨6,-1,8,11,[[hop 16 6,.s 46 0],[hop 16 8,.s 48 0],[hop 16 9,.s 49 0],pair 6,pair 9,pair 18],[hop 16 6 5,.s 46 5]⟩,
⟨6,-1,9,12,out9B 16 9 49,[hop 16 9 5,.s 49 5]⟩,
⟨7,-1,0,15,[[hop 14 124,downKToJ 19 14],pair 0,[hop 14 134,downKToJ 19 24],pair 12,pair 20],pair 0 4⟩,
⟨7,-1,1,10,ray [1, 4, 13, 14, 21],pair 1 4⟩,
⟨7,-1,2,14,ray [2, 5, 10, 15, 22],pair 2 4⟩,
⟨7,-1,3,11,ray [3, 6, 11, 16, 23],pair 3 4⟩,
⟨7,-1,4,10,[pair 4,pair 11,across 5 10,pair 21,pair 24,across 5 20],pair 4 4⟩,
⟨7,-1,5,14,ray [5, 12, 17, 22, 25, 27],pair 5 4⟩,
⟨7,-1,6,12,ray [6, 13, 18, 23, 26, 28],pair 6 4⟩,
⟨7,-1,7,13,ray [5, 7, 9, 15, 19, 27],pair 7 5⟩,
⟨7,-1,8,12,ray [6, 8, 9, 16, 19, 28],pair 6 5⟩,
⟨7,-1,9,13,ray [9, 17, 18, 27, 28, 29],pair 9 5⟩,
⟨8,-1,0,16,[[hop 14 134,downKToJ 19 24],pair 10,[hop 3 4,downKToJ 19 34],pair 22,pair 30],pair 10 4⟩,
⟨8,-1,1,11,ray [11, 14, 23, 24, 31],pair 11 4⟩,
⟨8,-1,2,15,ray [12, 15, 20, 25, 32],pair 12 4⟩,
⟨8,-1,3,12,ray [13, 16, 21, 26, 33],pair 13 4⟩,
⟨8,-1,4,11,[pair 14,pair 21,across 5 20,pair 31,pair 34,across 5 30],pair 14 4⟩,
⟨8,-1,5,15,ray [15, 22, 27, 32, 35, 37],pair 15 4⟩,
⟨8,-1,6,13,ray [16, 23, 28, 33, 36, 38],pair 16 4⟩,
⟨8,-1,7,14,ray [15, 17, 19, 25, 29, 37],pair 17 5⟩,
⟨8,-1,8,13,ray [16, 18, 19, 26, 29, 38],pair 16 5⟩,
⟨8,-1,9,14,ray [19, 27, 28, 37, 38, 39],pair 19 5⟩,
⟨9,-1,0,17,[[hop 3 4,downKToJ 19 34],pair 20,[hop 17 4,downKToJ 19 54],pair 32,pair 40],pair 20 4⟩,
⟨9,-1,1,12,ray [21, 24, 33, 34, 41],pair 21 4⟩,
⟨9,-1,2,16,ray [22, 25, 30, 35, 42],pair 22 4⟩,
⟨9,-1,3,13,ray [23, 26, 31, 36, 43],pair 23 4⟩,
⟨9,-1,4,12,[pair 24,pair 31,across 5 30,pair 41,pair 44,across 5 40],pair 24 4⟩,
⟨9,-1,5,16,ray [25, 32, 37, 42, 45, 47],pair 25 4⟩,
⟨9,-1,6,14,ray [26, 33, 38, 43, 46, 48],pair 26 4⟩,
⟨9,-1,7,15,ray [25, 27, 29, 35, 39, 47],pair 27 5⟩,
⟨9,-1,8,14,ray [26, 28, 29, 36, 39, 48],pair 26 5⟩,
⟨9,-1,9,15,ray [29, 37, 38, 47, 48, 49],pair 29 5⟩,
⟨10,-1,0,18,[[hop 17 4,downKToJ 19 54],pair 30,turnK 19 4,pair 42,pair 0],pair 30 4⟩,
⟨10,-1,1,13,ray [31, 34, 43, 44, 1],pair 31 4⟩,
⟨10,-1,2,17,ray [32, 35, 40, 45, 2],pair 32 4⟩,
⟨10,-1,3,14,ray [33, 36, 41, 46, 3],pair 33 4⟩,
⟨10,-1,4,13,[pair 34,pair 41,across 5 40,pair 1,pair 4,advanceK 5 0],pair 34 4⟩,
⟨10,-1,5,17,ray [35, 42, 47, 2, 5, 7],pair 35 4⟩,
⟨10,-1,6,15,ray [36, 43, 48, 3, 6, 8],pair 36 4⟩,
⟨10,-1,7,16,ray [35, 37, 39, 45, 49, 7],pair 37 5⟩,
⟨10,-1,8,15,ray [36, 38, 39, 46, 49, 8],pair 36 5⟩,
⟨10,-1,9,16,ray [39, 47, 48, 7, 8, 9],pair 39 5⟩]⟩,
⟨2,8,-2,5,0,[(0,-5,6),(2,8,3)],0,-5,6,10,2,8,3,10,20,5,1,4,
[⟨10,-2,0,24,[startK 14 44 44,joinK 17 0 50,startK 14 64 64,quad 2,quad 10],[.s 2 2,.s 2 2,.s 50 4,.s 50 4]⟩,
⟨10,-2,1,19,[joinK 17 1 51,joinK 17 4 54,quad 3,quad 4,quad 11],joinK 17 1 51 4 4⟩,
⟨10,-2,2,23,[joinK 17 2 52,joinK 17 5 55,quad 0,quad 5,quad 12],joinK 17 5 52 3 4⟩,
⟨10,-2,3,20,[joinK 17 3 53,joinK 17 6 56,quad 1,quad 6,quad 13],joinK 17 3 53 4 4⟩,
⟨10,-2,4,19,[joinK 17 4 54,quad 1,joinJ 18 40 90,quad 11,quad 14,startJ 18 0 40],joinK 17 4 54 4 4⟩,
⟨10,-2,5,23,[joinK 17 5 55,quad 2,quad 7,quad 12,quad 15,quad 17],joinK 17 5 55 4 4⟩,
⟨10,-2,6,21,[joinK 17 6 56,quad 3,quad 8,quad 13,quad 16,quad 18],joinK 17 6 56 4 4⟩,
⟨10,-2,7,22,[joinK 17 5 55,joinK 17 7 57,joinK 17 9 59,quad 5,quad 9,quad 17],joinK 17 7 57 5 5⟩,
⟨10,-2,8,21,[joinK 17 6 56,joinK 17 8 58,joinK 17 9 59,quad 6,quad 9,quad 18],joinK 17 6 56 5 5⟩,
⟨10,-2,9,22,[joinK 17 9 59,quad 7,quad 8,quad 17,quad 18,quad 19],joinK 17 9 59 5 5⟩,
⟨11,-2,0,25,[startK 14 64 64,quad 0,startK 14 84 74,quad 12,quad 20],quad 0 4⟩,
⟨11,-2,1,20,cone [1, 4, 13, 14, 21],quad 1 4⟩,
⟨11,-2,2,24,cone [2, 5, 10, 15, 22],quad 2 4⟩,
⟨11,-2,3,21,cone [3, 6, 11, 16, 23],quad 3 4⟩,
⟨11,-2,4,20,[quad 4,quad 11,startJ 18 0 40,quad 21,quad 24,startJ 18 10 60],quad 4 4⟩,
⟨11,-2,5,24,cone [5, 12, 17, 22, 25, 27],quad 5 4⟩,
⟨11,-2,6,22,cone [6, 13, 18, 23, 26, 28],quad 6 4⟩,
⟨11,-2,7,23,cone [5, 7, 9, 15, 19, 27],quad 7 5⟩,
⟨11,-2,8,22,cone [6, 8, 9, 16, 19, 28],quad 6 5⟩,
⟨11,-2,9,23,cone [9, 17, 18, 27, 28, 29],quad 9 5⟩,
⟨12,-2,0,26,[startK 14 84 74,quad 10,joinK 3 14 84,quad 22,quad 30],quad 10 4⟩,
⟨12,-2,1,21,cone [11, 14, 23, 24, 31],quad 11 4⟩,
⟨12,-2,2,25,cone [12, 15, 20, 25, 32],quad 12 4⟩,
⟨12,-2,3,22,cone [13, 16, 21, 26, 33],quad 13 4⟩,
⟨12,-2,4,21,[quad 14,quad 21,startJ 18 10 60,quad 31,quad 34,startJ 18 20 70],quad 14 4⟩,
⟨12,-2,5,25,cone [15, 22, 27, 32, 35, 37],quad 15 4⟩,
⟨12,-2,6,23,cone [16, 23, 28, 33, 36, 38],quad 16 4⟩,
⟨12,-2,7,24,cone [15, 17, 19, 25, 29, 37],quad 17 5⟩,
⟨12,-2,8,23,cone [16, 18, 19, 26, 29, 38],quad 16 5⟩,
⟨12,-2,9,24,cone [19, 27, 28, 37, 38, 39],quad 19 5⟩,
⟨13,-2,0,27,[joinK 3 14 84,quad 20,joinK 17 14 94,quad 32,quad 50],quad 20 4⟩,
⟨13,-2,1,22,cone [21, 24, 33, 34, 51],quad 21 4⟩,
⟨13,-2,2,26,cone [22, 25, 30, 35, 52],quad 22 4⟩,
⟨13,-2,3,23,cone [23, 26, 31, 36, 53],quad 23 4⟩,
⟨13,-2,4,22,[quad 24,quad 31,startJ 18 20 70,quad 51,quad 54,startJ 18 30 80],quad 24 4⟩,
⟨13,-2,5,26,cone [25, 32, 37, 52, 55, 57],quad 25 4⟩,
⟨13,-2,6,24,cone [26, 33, 38, 53, 56, 58],quad 26 4⟩,
⟨13,-2,7,25,cone [25, 27, 29, 35, 39, 57],quad 27 5⟩,
⟨13,-2,8,24,cone [26, 28, 29, 36, 39, 58],quad 26 5⟩,
⟨13,-2,9,25,cone [29, 37, 38, 57, 58, 59],quad 29 5⟩,
⟨14,-3,0,34,[startK 14 114 4,joinK 17 10 90,startK 14 124 14,quad 42,quad 60],[.s 42 2,.s 42 2,.s 90 4,.s 90 4]⟩,
⟨14,-3,1,29,[joinK 17 11 91,joinK 17 14 94,quad 43,quad 44,quad 61],joinK 17 11 91 4 4⟩,
⟨14,-3,2,33,[joinK 17 12 92,joinK 17 15 95,quad 40,quad 45,quad 62],joinK 17 15 92 3 4⟩,
⟨14,-3,3,30,[joinK 17 13 93,joinK 17 16 96,quad 41,quad 46,quad 63],joinK 17 13 93 4 4⟩,
⟨14,-3,4,29,[joinK 17 14 94,quad 41,quad 50,quad 61,quad 64,quad 0],joinK 17 14 94 4 4⟩,
⟨14,-3,5,33,[joinK 17 15 95,quad 42,quad 47,quad 62,quad 65,quad 67],joinK 17 15 95 4 4⟩,
⟨14,-3,6,31,[joinK 17 16 96,quad 43,quad 48,quad 63,quad 66,quad 68],joinK 17 16 96 4 4⟩,
⟨14,-3,7,32,[joinK 17 15 95,joinK 17 17 97,joinK 17 19 99,quad 45,quad 49,quad 67],joinK 17 17 97 5 5⟩,
⟨14,-3,8,31,[joinK 17 16 96,joinK 17 18 98,joinK 17 19 99,quad 46,quad 49,quad 68],joinK 17 16 96 5 5⟩,
⟨14,-3,9,32,[joinK 17 19 99,quad 47,quad 48,quad 67,quad 68,quad 69],joinK 17 19 99 5 5⟩,
⟨14,-2,0,28,[joinK 17 14 94,quad 30,quad 44,quad 52,quad 0],quad 30 4⟩,
⟨14,-2,1,23,cone [31, 34, 53, 54, 1],quad 31 4⟩,
⟨14,-2,2,27,cone [32, 35, 50, 55, 2],quad 32 4⟩,
⟨14,-2,3,24,cone [33, 36, 51, 56, 3],quad 33 4⟩,
⟨14,-2,4,23,[quad 34,quad 51,startJ 18 30 80,quad 1,quad 4,startJ 18 40 90],quad 34 4⟩,
⟨14,-2,5,27,cone [35, 52, 57, 2, 5, 7],quad 35 4⟩,
⟨14,-2,6,25,cone [36, 53, 58, 3, 6, 8],quad 36 4⟩,
⟨14,-2,7,26,cone [35, 37, 39, 55, 59, 7],quad 37 5⟩,
⟨14,-2,8,25,cone [36, 38, 39, 56, 59, 8],quad 36 5⟩,
⟨14,-2,9,26,cone [39, 57, 58, 7, 8, 9],quad 39 5⟩,
⟨15,-3,0,35,[startK 14 124 14,quad 40,startK 14 134 24,quad 62,quad 70],quad 40 4⟩,
⟨15,-3,1,30,cone [41, 44, 63, 64, 71],quad 41 4⟩,
⟨15,-3,2,34,cone [42, 45, 60, 65, 72],quad 42 4⟩,
⟨15,-3,3,31,cone [43, 46, 61, 66, 73],quad 43 4⟩,
⟨15,-3,4,30,cone [44, 61, 0, 71, 74, 10],quad 44 4⟩,
⟨15,-3,5,34,cone [45, 62, 67, 72, 75, 77],quad 45 4⟩,
⟨15,-3,6,32,cone [46, 63, 68, 73, 76, 78],quad 46 4⟩,
⟨15,-3,7,33,cone [45, 47, 49, 65, 69, 77],quad 47 5⟩,
⟨15,-3,8,32,cone [46, 48, 49, 66, 69, 78],quad 46 5⟩,
⟨15,-3,9,33,cone [49, 67, 68, 77, 78, 79],quad 49 5⟩,
⟨16,-3,0,36,[startK 14 134 24,quad 60,startK 3 4 34,quad 72,quad 80],quad 60 4⟩,
⟨16,-3,1,31,cone [61, 64, 73, 74, 81],quad 61 4⟩,
⟨16,-3,2,35,cone [62, 65, 70, 75, 82],quad 62 4⟩,
⟨16,-3,3,32,cone [63, 66, 71, 76, 83],quad 63 4⟩,
⟨16,-3,4,31,cone [64, 71, 10, 81, 84, 20],quad 64 4⟩,
⟨16,-3,5,35,cone [65, 72, 77, 82, 85, 87],quad 65 4⟩,
⟨16,-3,6,33,cone [66, 73, 78, 83, 86, 88],quad 66 4⟩,
⟨16,-3,7,34,cone [65, 67, 69, 75, 79, 87],quad 67 5⟩,
⟨16,-3,8,33,cone [66, 68, 69, 76, 79, 88],quad 66 5⟩,
⟨16,-3,9,34,cone [69, 77, 78, 87, 88, 89],quad 69 5⟩,
⟨17,-3,0,37,[startK 3 4 34,quad 70,startK 17 4 54,quad 82,quad 90],quad 70 4⟩,
⟨17,-3,1,32,cone [71, 74, 83, 84, 91],quad 71 4⟩,
⟨17,-3,2,36,cone [72, 75, 80, 85, 92],quad 72 4⟩,
⟨17,-3,3,33,cone [73, 76, 81, 86, 93],quad 73 4⟩,
⟨17,-3,4,32,cone [74, 81, 20, 91, 94, 30],quad 74 4⟩,
⟨17,-3,5,36,cone [75, 82, 87, 92, 95, 97],quad 75 4⟩,
⟨17,-3,6,34,cone [76, 83, 88, 93, 96, 98],quad 76 4⟩,
⟨17,-3,7,35,cone [75, 77, 79, 85, 89, 97],quad 77 5⟩,
⟨17,-3,8,34,cone [76, 78, 79, 86, 89, 98],quad 76 5⟩,
⟨17,-3,9,35,cone [79, 87, 88, 97, 98, 99],quad 79 5⟩,
⟨18,-3,0,38,[startK 17 4 54,quad 80,quad 4,quad 92,quad 40],quad 80 4⟩,
⟨18,-3,1,33,cone [81, 84, 93, 94, 41],quad 81 4⟩,
⟨18,-3,2,37,cone [82, 85, 90, 95, 42],quad 82 4⟩,
⟨18,-3,3,34,cone [83, 86, 91, 96, 43],quad 83 4⟩,
⟨18,-3,4,33,cone [84, 91, 30, 41, 44, 50],quad 84 4⟩,
⟨18,-3,5,37,cone [85, 92, 97, 42, 45, 47],quad 85 4⟩,
⟨18,-3,6,35,cone [86, 93, 98, 43, 46, 48],quad 86 4⟩,
⟨18,-3,7,36,cone [85, 87, 89, 95, 99, 47],quad 87 5⟩,
⟨18,-3,8,35,cone [86, 88, 89, 96, 99, 48],quad 86 5⟩,
⟨18,-3,9,36,cone [89, 97, 98, 47, 48, 49],quad 89 5⟩]⟩,
⟨0,0,0,0,0,[(2,-8,1),(0,5,1),(-2,8,-2),(0,-5,-5)],0,0,0,0,0,0,0,0,0,0,0,0,
[⟨5,1,0,8,[goTo 4 34,goTo 6 0,goTo 4 44,[.s 2 0],goTo 21 0],goTo 4 34 5⟩,
⟨5,1,1,14,out1A 6 1 4 21,[.s 3 2]⟩,
⟨5,1,2,9,out2A 6 2 5 21,goTo 6 2 4⟩,
⟨5,1,3,13,out3A 6 3 6 21,goTo 6 6 3⟩,
⟨5,1,4,15,[goTo 6 4,[.s 1 0],goTo 25 100,goTo 21 1,goTo 21 4,goTo 25 120],[.s 1 3]⟩,
⟨5,1,5,10,out5A 6 5 21,goTo 6 5 4⟩,
⟨5,1,6,12,out6A 6 6 21,[.s 8 3]⟩,
⟨5,1,7,10,out7A 6 5 7 9 21,goTo 6 5 5⟩,
⟨5,1,8,11,out8A 6 6 8 9 21,goTo 6 9 4⟩,
⟨5,1,9,11,out9A 6 9 21,goTo 6 9 5⟩]⟩,
⟨1,5,0,0,0,[(2,-8,3),(0,5,1),(0,-5,-5)],2,-8,3,10,0,0,0,0,5,0,0,0,
[⟨6,1,0,9,[[hop 4 44,downK 5 44],[hop 20 0,.s 40 0],across 5 4,pair 2,pair 10],[hop 4 44 5,downK 5 44 5]⟩,
⟨6,1,1,14,out1B 20 1 41 4 44,[.s 3 2,.s 41 4]⟩,
⟨6,1,2,10,out2B 20 2 42 5 45,[hop 20 2 4,.s 42 4]⟩,
⟨6,1,3,13,out3B 20 3 43 6 46,[hop 20 6 3,.s 43 4]⟩,
⟨6,1,4,15,[[hop 20 4,.s 44 0],pair 1,[hop 25 120,downK 23 10],pair 11,pair 14,[hop 25 130,downK 23 20]],[.s 1 3,.s 44 4]⟩,
⟨6,1,5,11,out5B 20 5 45,[hop 20 5 4,.s 45 4]⟩,
⟨6,1,6,13,out6B 20 6 46,[hop 20 6 4,.s 46 4]⟩,
⟨6,1,7,11,[[hop 20 5,.s 45 0],[hop 20 7,.s 47 0],[hop 20 9,.s 49 0],pair 5,pair 9,pair 17],[hop 20 5 5,.s 45 5]⟩,
⟨6,1,8,12,[[hop 20 6,.s 46 0],[hop 20 8,.s 48 0],[hop 20 9,.s 49 0],pair 6,pair 9,pair 18],[hop 20 8 5,.s 48 5]⟩,
⟨6,1,9,12,out9B 20 9 49,[hop 20 9 5,.s 49 5]⟩,
⟨7,1,0,10,out0A 5 4 0 14 12 20,across 5 4 5⟩,
⟨7,1,1,15,ray [1, 4, 13, 14, 21],pair 1 4⟩,
⟨7,1,2,11,ray [2, 5, 10, 15, 22],pair 2 4⟩,
⟨7,1,3,14,ray [3, 6, 11, 16, 23],pair 3 4⟩,
⟨7,1,4,16,[pair 4,pair 11,[hop 25 130,downK 23 20],pair 21,pair 24,[hop 7 0,downK 23 30]],pair 4 4⟩,
⟨7,1,5,12,ray [5, 12, 17, 22, 25, 27],pair 5 4⟩,
⟨7,1,6,14,ray [6, 13, 18, 23, 26, 28],pair 6 4⟩,
⟨7,1,7,12,ray [5, 7, 9, 15, 19, 27],pair 5 5⟩,
⟨7,1,8,13,ray [6, 8, 9, 16, 19, 28],pair 8 5⟩,
⟨7,1,9,13,ray [9, 17, 18, 27, 28, 29],pair 9 5⟩,
⟨8,1,0,11,out0A 5 14 10 24 22 30,across 5 14 5⟩,
⟨8,1,1,16,ray [11, 14, 23, 24, 31],pair 11 4⟩,
⟨8,1,2,12,ray [12, 15, 20, 25, 32],pair 12 4⟩,
⟨8,1,3,15,ray [13, 16, 21, 26, 33],pair 13 4⟩,
⟨8,1,4,17,[pair 14,pair 21,[hop 7 0,downK 23 30],pair 31,pair 34,[hop 22 0,downK 23 40]],pair 14 4⟩,
⟨8,1,5,13,ray [15, 22, 27, 32, 35, 37],pair 15 4⟩,
⟨8,1,6,15,ray [16, 23, 28, 33, 36, 38],pair 16 4⟩,
⟨8,1,7,13,ray [15, 17, 19, 25, 29, 37],pair 15 5⟩,
⟨8,1,8,14,ray [16, 18, 19, 26, 29, 38],pair 18 5⟩,
⟨8,1,9,14,ray [19, 27, 28, 37, 38, 39],pair 19 5⟩,
⟨9,1,0,12,out0A 5 24 20 34 32 40,across 5 24 5⟩,
⟨9,1,1,17,ray [21, 24, 33, 34, 41],pair 21 4⟩,
⟨9,1,2,13,ray [22, 25, 30, 35, 42],pair 22 4⟩,
⟨9,1,3,16,ray [23, 26, 31, 36, 43],pair 23 4⟩,
⟨9,1,4,18,[pair 24,pair 31,[hop 22 0,downK 23 40],pair 41,pair 44,across 23 0],pair 24 4⟩,
⟨9,1,5,14,ray [25, 32, 37, 42, 45, 47],pair 25 4⟩,
⟨9,1,6,16,ray [26, 33, 38, 43, 46, 48],pair 26 4⟩,
⟨9,1,7,14,ray [25, 27, 29, 35, 39, 47],pair 25 5⟩,
⟨9,1,8,15,ray [26, 28, 29, 36, 39, 48],pair 28 5⟩,
⟨9,1,9,15,ray [29, 37, 38, 47, 48, 49],pair 29 5⟩,
⟨10,1,0,13,out0A 5 34 30 44 42 0,across 5 34 5⟩,
⟨10,1,1,18,ray [31, 34, 43, 44, 1],pair 31 4⟩,
⟨10,1,2,14,ray [32, 35, 40, 45, 2],pair 32 4⟩,
⟨10,1,3,17,ray [33, 36, 41, 46, 3],pair 33 4⟩,
⟨10,1,4,19,[pair 34,pair 41,across 23 0,pair 1,pair 4,across 23 10],pair 34 4⟩,
⟨10,1,5,15,ray [35, 42, 47, 2, 5, 7],pair 35 4⟩,
⟨10,1,6,17,ray [36, 43, 48, 3, 6, 8],pair 36 4⟩,
⟨10,1,7,15,ray [35, 37, 39, 45, 49, 7],pair 35 5⟩,
⟨10,1,8,16,ray [36, 38, 39, 46, 49, 8],pair 38 5⟩,
⟨10,1,9,16,ray [39, 47, 48, 7, 8, 9],pair 39 5⟩]⟩,
⟨1,8,2,0,0,[(0,5,6),(2,-8,1),(-2,8,-2)],0,5,6,10,0,0,0,0,20,0,0,0,
[⟨9,2,0,18,[[hop 21 24,downKToJ 23 74],across 7 0,[hop 21 34,downKToJ 23 84],pair 2,turnK 23 0],[hop 21 24 5,downKToJ 23 74 5]⟩,
⟨9,2,1,24,[across 7 1,across 7 4,pair 3,pair 4,turnK 23 1],pair 3 2⟩,
⟨9,2,2,19,[across 7 2,across 7 5,pair 0,pair 5,turnK 23 2],across 7 2 4⟩,
⟨9,2,3,23,[across 7 3,across 7 6,pair 1,pair 6,turnK 23 3],across 7 6 3⟩,
⟨9,2,4,25,[across 7 4,pair 1,advanceK 25 30,turnK 23 1,turnK 23 4,advanceK 25 50],pair 1 3⟩,
⟨9,2,5,20,[across 7 5,pair 2,pair 7,turnK 23 2,turnK 23 5,turnK 23 7],across 7 5 4⟩,
⟨9,2,6,22,[across 7 6,pair 3,pair 8,turnK 23 3,turnK 23 6,turnK 23 8],pair 8 3⟩,
⟨9,2,7,20,[across 7 5,across 7 7,across 7 9,pair 5,pair 9,turnK 23 7],across 7 5 5⟩,
⟨9,2,8,21,[across 7 6,across 7 8,across 7 9,pair 6,pair 9,turnK 23 8],across 7 9 4⟩,
⟨9,2,9,21,[across 7 9,pair 7,pair 8,turnK 23 7,turnK 23 8,turnK 23 9],across 7 9 5⟩,
⟨13,3,0,28,[turnK 23 24,across 7 10,turnK 23 34,pair 12,turnK 23 50],turnK 23 24 5⟩,
⟨13,3,1,34,[across 7 11,across 7 14,pair 13,pair 14,turnK 23 51],pair 13 2⟩,
⟨13,3,2,29,[across 7 12,across 7 15,pair 10,pair 15,turnK 23 52],across 7 12 4⟩,
⟨13,3,3,33,[across 7 13,across 7 16,pair 11,pair 16,turnK 23 53],across 7 16 3⟩,
⟨13,3,4,35,[across 7 14,pair 11,advanceK 25 100,turnK 23 51,turnK 23 54,advanceK 25 120],pair 11 3⟩,
⟨13,3,5,30,[across 7 15,pair 12,pair 17,turnK 23 52,turnK 23 55,turnK 23 57],across 7 15 4⟩,
⟨13,3,6,32,[across 7 16,pair 13,pair 18,turnK 23 53,turnK 23 56,turnK 23 58],pair 18 3⟩,
⟨13,3,7,30,[across 7 15,across 7 17,across 7 19,pair 15,pair 19,turnK 23 57],across 7 15 5⟩,
⟨13,3,8,31,[across 7 16,across 7 18,across 7 19,pair 16,pair 19,turnK 23 58],across 7 19 4⟩,
⟨13,3,9,31,[across 7 19,pair 17,pair 18,turnK 23 57,turnK 23 58,turnK 23 59],across 7 19 5⟩]⟩,
⟨2,5,0,8,2,[(2,-8,3),(0,5,6)],2,-8,3,10,0,5,6,10,5,20,4,1,
[⟨10,2,0,19,[joinK 21 34 84,joinJ 22 0 40,joinK 21 44 94,quad 2,quad 10],joinK 21 34 84 5 5⟩,
⟨10,2,1,24,[joinJ 22 1 41,joinJ 22 4 44,quad 3,quad 4,quad 11],[.s 3 2,.s 41 4,.s 3 2,.s 41 4]⟩,
⟨10,2,2,20,[joinJ 22 2 42,joinJ 22 5 45,quad 0,quad 5,quad 12],joinJ 22 2 42 4 4⟩,
⟨10,2,3,23,[joinJ 22 3 43,joinJ 22 6 46,quad 1,quad 6,quad 13],joinJ 22 6 43 3 4⟩,
⟨10,2,4,25,[joinJ 22 4 44,quad 1,startJ 25 50 60,quad 11,quad 14,startJ 25 70 70],[.s 1 3,.s 44 4,.s 1 3,.s 44 4]⟩,
⟨10,2,5,21,[joinJ 22 5 45,quad 2,quad 7,quad 12,quad 15,quad 17],joinJ 22 5 45 4 4⟩,
⟨10,2,6,23,[joinJ 22 6 46,quad 3,quad 8,quad 13,quad 16,quad 18],joinJ 22 6 46 4 4⟩,
⟨10,2,7,21,[joinJ 22 5 45,joinJ 22 7 47,joinJ 22 9 49,quad 5,quad 9,quad 17],joinJ 22 5 45 5 5⟩,
⟨10,2,8,22,[joinJ 22 6 46,joinJ 22 8 48,joinJ 22 9 49,quad 6,quad 9,quad 18],joinJ 22 8 48 5 5⟩,
⟨10,2,9,22,[joinJ 22 9 49,quad 7,quad 8,quad 17,quad 18,quad 19],joinJ 22 9 49 5 5⟩,
⟨11,2,0,20,[joinK 21 44 94,quad 0,startK 21 4 54,quad 12,quad 20],joinK 21 44 94 5 5⟩,
⟨11,2,1,25,cone [1, 4, 13, 14, 21],quad 1 4⟩,
⟨11,2,2,21,cone [2, 5, 10, 15, 22],quad 2 4⟩,
⟨11,2,3,24,cone [3, 6, 11, 16, 23],quad 3 4⟩,
⟨11,2,4,26,[quad 4,quad 11,startJ 25 70 70,quad 21,quad 24,joinJ 7 10 80],quad 4 4⟩,
⟨11,2,5,22,cone [5, 12, 17, 22, 25, 27],quad 5 4⟩,
⟨11,2,6,24,cone [6, 13, 18, 23, 26, 28],quad 6 4⟩,
⟨11,2,7,22,cone [5, 7, 9, 15, 19, 27],quad 5 5⟩,
⟨11,2,8,23,cone [6, 8, 9, 16, 19, 28],quad 8 5⟩,
⟨11,2,9,23,cone [9, 17, 18, 27, 28, 29],quad 9 5⟩,
⟨12,2,0,21,[startK 21 4 54,quad 10,startK 21 14 64,quad 22,quad 30],startK 21 4 54 5 5⟩,
⟨12,2,1,26,cone [11, 14, 23, 24, 31],quad 11 4⟩,
⟨12,2,2,22,cone [12, 15, 20, 25, 32],quad 12 4⟩,
⟨12,2,3,25,cone [13, 16, 21, 26, 33],quad 13 4⟩,
⟨12,2,4,27,[quad 14,quad 21,joinJ 7 10 80,quad 31,quad 34,joinJ 22 10 90],quad 14 4⟩,
⟨12,2,5,23,cone [15, 22, 27, 32, 35, 37],quad 15 4⟩,
⟨12,2,6,25,cone [16, 23, 28, 33, 36, 38],quad 16 4⟩,
⟨12,2,7,23,cone [15, 17, 19, 25, 29, 37],quad 15 5⟩,
⟨12,2,8,24,cone [16, 18, 19, 26, 29, 38],quad 18 5⟩,
⟨12,2,9,24,cone [19, 27, 28, 37, 38, 39],quad 19 5⟩,
⟨13,2,0,22,[startK 21 14 64,quad 20,startK 21 24 74,quad 32,quad 40],startK 21 14 64 5 5⟩,
⟨13,2,1,27,cone [21, 24, 33, 34, 41],quad 21 4⟩,
⟨13,2,2,23,cone [22, 25, 30, 35, 42],quad 22 4⟩,
⟨13,2,3,26,cone [23, 26, 31, 36, 43],quad 23 4⟩,
⟨13,2,4,28,[quad 24,quad 31,joinJ 22 10 90,quad 41,quad 44,quad 50],quad 24 4⟩,
⟨13,2,5,24,cone [25, 32, 37, 42, 45, 47],quad 25 4⟩,
⟨13,2,6,26,cone [26, 33, 38, 43, 46, 48],quad 26 4⟩,
⟨13,2,7,24,cone [25, 27, 29, 35, 39, 47],quad 25 5⟩,
⟨13,2,8,25,cone [26, 28, 29, 36, 39, 48],quad 28 5⟩,
⟨13,2,9,25,cone [29, 37, 38, 47, 48, 49],quad 29 5⟩,
⟨14,2,0,23,[startK 21 24 74,quad 30,startK 21 34 84,quad 42,quad 0],startK 21 24 74 5 5⟩,
⟨14,2,1,28,cone [31, 34, 43, 44, 1],quad 31 4⟩,
⟨14,2,2,24,cone [32, 35, 40, 45, 2],quad 32 4⟩,
⟨14,2,3,27,cone [33, 36, 41, 46, 3],quad 33 4⟩,
⟨14,2,4,29,cone [34, 41, 50, 1, 4, 60],quad 34 4⟩,
⟨14,2,5,25,cone [35, 42, 47, 2, 5, 7],quad 35 4⟩,
⟨14,2,6,27,cone [36, 43, 48, 3, 6, 8],quad 36 4⟩,
⟨14,2,7,25,cone [35, 37, 39, 45, 49, 7],quad 35 5⟩,
⟨14,2,8,26,cone [36, 38, 39, 46, 49, 8],quad 38 5⟩,
⟨14,2,9,26,cone [39, 47, 48, 7, 8, 9],quad 39 5⟩,
⟨14,3,0,29,[quad 34,joinJ 22 10 90,quad 44,quad 52,quad 60],quad 34 5⟩,
⟨14,3,1,34,[joinJ 22 11 91,joinJ 22 14 94,quad 53,quad 54,quad 61],[.s 53 2,.s 91 4,.s 53 2,.s 91 4]⟩,
⟨14,3,2,30,[joinJ 22 12 92,joinJ 22 15 95,quad 50,quad 55,quad 62],joinJ 22 12 92 4 4⟩,
⟨14,3,3,33,[joinJ 22 13 93,joinJ 22 16 96,quad 51,quad 56,quad 63],joinJ 22 16 93 3 4⟩,
⟨14,3,4,35,[joinJ 22 14 94,quad 51,startJ 25 120 10,quad 61,quad 64,startJ 25 130 20],[.s 51 3,.s 94 4,.s 51 3,.s 94 4]⟩,
⟨14,3,5,31,[joinJ 22 15 95,quad 52,quad 57,quad 62,quad 65,quad 67],joinJ 22 15 95 4 4⟩,
⟨14,3,6,33,[joinJ 22 16 96,quad 53,quad 58,quad 63,quad 66,quad 68],joinJ 22 16 96 4 4⟩,
⟨14,3,7,31,[joinJ 22 15 95,joinJ 22 17 97,joinJ 22 19 99,quad 55,quad 59,quad 67],joinJ 22 15 95 5 5⟩,
⟨14,3,8,32,[joinJ 22 16 96,joinJ 22 18 98,joinJ 22 19 99,quad 56,quad 59,quad 68],joinJ 22 18 98 5 5⟩,
⟨14,3,9,32,[joinJ 22 19 99,quad 57,quad 58,quad 67,quad 68,quad 69],joinJ 22 19 99 5 5⟩,
⟨15,3,0,30,cone [44, 50, 4, 62, 70],quad 44 5⟩,
⟨15,3,1,35,cone [51, 54, 63, 64, 71],quad 51 4⟩,
⟨15,3,2,31,cone [52, 55, 60, 65, 72],quad 52 4⟩,
⟨15,3,3,34,cone [53, 56, 61, 66, 73],quad 53 4⟩,
⟨15,3,4,36,[quad 54,quad 61,startJ 25 130 20,quad 71,quad 74,startJ 7 0 30],quad 54 4⟩,
⟨15,3,5,32,cone [55, 62, 67, 72, 75, 77],quad 55 4⟩,
⟨15,3,6,34,cone [56, 63, 68, 73, 76, 78],quad 56 4⟩,
⟨15,3,7,32,cone [55, 57, 59, 65, 69, 77],quad 55 5⟩,
⟨15,3,8,33,cone [56, 58, 59, 66, 69, 78],quad 58 5⟩,
⟨15,3,9,33,cone [59, 67, 68, 77, 78, 79],quad 59 5⟩,
⟨16,3,0,31,cone [4, 60, 14, 72, 80],quad 4 5⟩,
⟨16,3,1,36,cone [61, 64, 73, 74, 81],quad 61 4⟩,
⟨16,3,2,32,cone [62, 65, 70, 75, 82],quad 62 4⟩,
⟨16,3,3,35,cone [63, 66, 71, 76, 83],quad 63 4⟩,
⟨16,3,4,37,[quad 64,quad 71,startJ 7 0 30,quad 81,quad 84,startJ 22 0 40],quad 64 4⟩,
⟨16,3,5,33,cone [65, 72, 77, 82, 85, 87],quad 65 4⟩,
⟨16,3,6,35,cone [66, 73, 78, 83, 86, 88],quad 66 4⟩,
⟨16,3,7,33,cone [65, 67, 69, 75, 79, 87],quad 65 5⟩,
⟨16,3,8,34,cone [66, 68, 69, 76, 79, 88],quad 68 5⟩,
⟨16,3,9,34,cone [69, 77, 78, 87, 88, 89],quad 69 5⟩,
⟨17,3,0,32,cone [14, 70, 24, 82, 90],quad 14 5⟩,
⟨17,3,1,37,cone [71, 74, 83, 84, 91],quad 71 4⟩,
⟨17,3,2,33,cone [72, 75, 80, 85, 92],quad 72 4⟩,
⟨17,3,3,36,cone [73, 76, 81, 86, 93],quad 73 4⟩,
⟨17,3,4,38,[quad 74,quad 81,startJ 22 0 40,quad 91,quad 94,quad 0],quad 74 4⟩,
⟨17,3,5,34,cone [75, 82, 87, 92, 95, 97],quad 75 4⟩,
⟨17,3,6,36,cone [76, 83, 88, 93, 96, 98],quad 76 4⟩,
⟨17,3,7,34,cone [75, 77, 79, 85, 89, 97],quad 75 5⟩,
⟨17,3,8,35,cone [76, 78, 79, 86, 89, 98],quad 78 5⟩,
⟨17,3,9,35,cone [79, 87, 88, 97, 98, 99],quad 79 5⟩,
⟨18,3,0,33,cone [24, 80, 34, 92, 50],quad 24 5⟩,
⟨18,3,1,38,cone [81, 84, 93, 94, 51],quad 81 4⟩,
⟨18,3,2,34,cone [82, 85, 90, 95, 52],quad 82 4⟩,
⟨18,3,3,37,cone [83, 86, 91, 96, 53],quad 83 4⟩,
⟨18,3,4,39,cone [84, 91, 0, 51, 54, 10],quad 84 4⟩,
⟨18,3,5,35,cone [85, 92, 97, 52, 55, 57],quad 85 4⟩,
⟨18,3,6,37,cone [86, 93, 98, 53, 56, 58],quad 86 4⟩,
⟨18,3,7,35,cone [85, 87, 89, 95, 99, 57],quad 85 5⟩,
⟨18,3,8,36,cone [86, 88, 89, 96, 99, 58],quad 88 5⟩,
⟨18,3,9,36,cone [89, 97, 98, 57, 58, 59],quad 89 5⟩]⟩,
⟨0,0,0,0,0,[(1,4,1),(-2,8,1),(-1,-4,-1),(2,-8,-14)],0,0,0,0,0,0,0,0,0,0,0,0,
[⟨-3,1,0,7,[goTo 10 14,goTo 8 0,goTo 10 24,[.s 2 0],goTo 25 0],goTo 10 24 2⟩,
⟨-3,1,1,14,out1A 8 1 4 25,[.s 3 2]⟩,
⟨-3,1,2,8,out2A 8 2 5 25,[.s 0 3]⟩,
⟨-3,1,3,13,out3A 8 3 6 25,goTo 8 6 3⟩,
⟨-3,1,4,15,[goTo 8 4,[.s 1 0],goTo 27 30,goTo 25 1,goTo 25 4,goTo 27 50],[.s 1 3]⟩,
⟨-3,1,5,8,out5A 8 5 25,goTo 25 2 1⟩,
⟨-3,1,6,12,out6A 8 6 25,[.s 8 3]⟩,
⟨-3,1,7,9,out7A 8 5 7 9 25,[.s 5 2]⟩,
⟨-3,1,8,11,out8A 8 6 8 9 25,goTo 8 9 4⟩,
⟨-3,1,9,10,out9A 8 9 25,[.s 7 4]⟩]⟩,
⟨1,8,2,0,0,[(1,4,2),(-2,8,1),(2,-8,-14)],1,4,2,16,0,0,0,0,20,0,0,0,
[⟨-2,1,0,6,[[hop 10 24,.s 104 0],[hop 24 0,.s 110 0],[hop 10 34,.s 124 0],pair 2,pair 10],[hop 10 34 2,.s 104 5]⟩,
⟨-2,1,1,14,out1B 24 1 111 4 114,pair 3 2⟩,
⟨-2,1,2,7,out2B 24 2 112 5 115,pair 0 3⟩,
⟨-2,1,3,13,out3B 24 3 113 6 116,[hop 24 6 3,.s 116 3]⟩,
⟨-2,1,4,15,[[hop 24 4,.s 114 0],pair 1,across 27 50,pair 11,pair 14,across 27 70],pair 1 3⟩,
⟨-2,1,5,8,out5B 24 5 115,pair 2 3⟩,
⟨-2,1,6,12,out6B 24 6 116,pair 8 3⟩,
⟨-2,1,7,9,[[hop 24 5,.s 115 0],[hop 24 7,.s 117 0],[hop 24 9,.s 119 0],pair 5,pair 9,pair 17],[hop 24 5 5,.s 115 5]⟩,
⟨-2,1,8,11,[[hop 24 6,.s 116 0],[hop 24 8,.s 118 0],[hop 24 9,.s 119 0],pair 6,pair 9,pair 18],[hop 24 9 4,.s 119 4]⟩,
⟨-2,1,9,10,out9B 24 9 119,pair 7 4⟩,
⟨-1,1,0,6,[[hop 10 34,.s 124 0],pair 0,[hop 10 44,.s 134 0],pair 12,pair 20],[hop 10 34 5,.s 124 5]⟩,
⟨-1,1,1,14,ray [1, 4, 13, 14, 21],pair 13 2⟩,
⟨-1,1,2,7,ray [2, 5, 10, 15, 22],pair 10 3⟩,
⟨-1,1,3,13,ray [3, 6, 11, 16, 23],pair 6 3⟩,
⟨-1,1,4,15,[pair 4,pair 11,across 27 70,pair 21,pair 24,across 27 90],pair 11 3⟩,
⟨-1,1,5,8,ray [5, 12, 17, 22, 25, 27],pair 12 3⟩,
⟨-1,1,6,12,ray [6, 13, 18, 23, 26, 28],pair 18 3⟩,
⟨-1,1,7,9,ray [5, 7, 9, 15, 19, 27],pair 5 5⟩,
⟨-1,1,8,11,ray [6, 8, 9, 16, 19, 28],pair 9 4⟩,
⟨-1,1,9,10,ray [9, 17, 18, 27, 28, 29],pair 17 4⟩,
⟨0,1,0,6,[[hop 10 44,.s 134 0],pair 10,[hop 0 4,downK 7 4],pair 22,pair 30],[hop 10 44 5,.s 134 5]⟩,
⟨0,1,1,14,ray [11, 14, 23, 24, 31],pair 23 2⟩,
⟨0,1,2,7,ray [12, 15, 20, 25, 32],pair 20 3⟩,
⟨0,1,3,13,ray [13, 16, 21, 26, 33],pair 16 3⟩,
⟨0,1,4,15,[pair 14,pair 21,across 27 90,pair 31,pair 34,pair 40],pair 21 3⟩,
⟨0,1,5,8,ray [15, 22, 27, 32, 35, 37],pair 22 3⟩,
⟨0,1,6,12,ray [16, 23, 28, 33, 36, 38],pair 28 3⟩,
⟨0,1,7,9,ray [15, 17, 19, 25, 29, 37],pair 15 5⟩,
⟨0,1,8,11,ray [16, 18, 19, 26, 29, 38],pair 19 4⟩,
⟨0,1,9,10,ray [19, 27, 28, 37, 38, 39],pair 27 4⟩,
⟨1,1,0,6,[[hop 0 4,downK 7 4],pair 20,[hop 4 4,downK 22 4],pair 32,pair 50],[hop 0 4 5,downK 7 4 5]⟩,
⟨1,1,1,14,ray [21, 24, 33, 34, 51],pair 33 2⟩,
⟨1,1,2,7,ray [22, 25, 30, 35, 52],pair 30 3⟩,
⟨1,1,3,13,ray [23, 26, 31, 36, 53],pair 26 3⟩,
⟨1,1,4,15,ray [24, 31, 40, 51, 54, 60],pair 31 3⟩,
⟨1,1,5,8,ray [25, 32, 37, 52, 55, 57],pair 32 3⟩,
⟨1,1,6,12,ray [26, 33, 38, 53, 56, 58],pair 38 3⟩,
⟨1,1,7,9,ray [25, 27, 29, 35, 39, 57],pair 25 5⟩,
⟨1,1,8,11,ray [26, 28, 29, 36, 39, 58],pair 29 4⟩,
⟨1,1,9,10,ray [29, 37, 38, 57, 58, 59],pair 37 4⟩,
⟨1,2,0,16,[pair 24,across 27 90,pair 34,pair 42,pair 60],pair 24 5⟩,
⟨1,2,1,24,[across 27 91,across 27 94,pair 43,pair 44,pair 61],pair 43 2⟩,
⟨1,2,2,17,[across 27 92,across 27 95,pair 40,pair 45,pair 62],pair 40 3⟩,
⟨1,2,3,23,[across 27 93,across 27 96,pair 41,pair 46,pair 63],across 27 96 3⟩,
⟨1,2,4,25,[across 27 94,pair 41,across 27 110,pair 61,pair 64,across 27 130],pair 41 3⟩,
⟨1,2,5,18,[across 27 95,pair 42,pair 47,pair 62,pair 65,pair 67],pair 42 3⟩,
⟨1,2,6,22,[across 27 96,pair 43,pair 48,pair 63,pair 66,pair 68],pair 48 3⟩,
⟨1,2,7,19,[across 27 95,across 27 97,across 27 99,pair 45,pair 49,pair 67],across 27 95 5⟩,
⟨1,2,8,21,[across 27 96,across 27 98,across 27 99,pair 46,pair 49,pair 68],across 27 99 4⟩,
⟨1,2,9,20,[across 27 99,pair 47,pair 48,pair 67,pair 68,pair 69],pair 47 4⟩,
⟨2,1,0,6,[[hop 4 4,downK 22 4],pair 30,[hop 4 14,downKToJ 23 4],pair 52,pair 70],[hop 4 4 5,downK 22 4 5]⟩,
⟨2,1,1,14,ray [31, 34, 53, 54, 71],pair 53 2⟩,
⟨2,1,2,7,ray [32, 35, 50, 55, 72],pair 50 3⟩,
⟨2,1,3,13,ray [33, 36, 51, 56, 73],pair 36 3⟩,
⟨2,1,4,15,ray [34, 51, 60, 71, 74, 80],pair 51 3⟩,
⟨2,1,5,8,ray [35, 52, 57, 72, 75, 77],pair 52 3⟩,
⟨2,1,6,12,ray [36, 53, 58, 73, 76, 78],pair 58 3⟩,
⟨2,1,7,9,ray [35, 37, 39, 55, 59, 77],pair 35 5⟩,
⟨2,1,8,11,ray [36, 38, 39, 56, 59, 78],pair 39 4⟩,
⟨2,1,9,10,ray [39, 57, 58, 77, 78, 79],pair 57 4⟩,
⟨2,2,0,16,ray [34, 40, 54, 62, 80],pair 34 5⟩,
⟨2,2,1,24,ray [41, 44, 63, 64, 81],pair 63 2⟩,
⟨2,2,2,17,ray [42, 45, 60, 65, 82],pair 60 3⟩,
⟨2,2,3,23,ray [43, 46, 61, 66, 83],pair 46 3⟩,
⟨2,2,4,25,[pair 44,pair 61,across 27 130,pair 81,pair 84,across 27 140],pair 61 3⟩,
⟨2,2,5,18,ray [45, 62, 67, 82, 85, 87],pair 62 3⟩,
⟨2,2,6,22,ray [46, 63, 68, 83, 86, 88],pair 68 3⟩,
⟨2,2,7,19,ray [45, 47, 49, 65, 69, 87],pair 45 5⟩,
⟨2,2,8,21,ray [46, 48, 49, 66, 69, 88],pair 49 4⟩,
⟨2,2,9,20,ray [49, 67, 68, 87, 88, 89],pair 67 4⟩,
⟨3,1,0,6,[[hop 4 14,downKToJ 23 4],pair 50,[hop 4 24,downKToJ 23 14],pair 72,[hop 6 0,downK 7 10]],[hop 4 14 5,downKToJ 23 4 5]⟩,
⟨3,1,1,14,[pair 51,pair 54,pair 73,pair 74,[hop 6 1,downK 7 11]],pair 73 2⟩,
⟨3,1,2,7,[pair 52,pair 55,pair 70,pair 75,[hop 6 2,downK 7 12]],pair 70 3⟩,
⟨3,1,3,13,[pair 53,pair 56,pair 71,pair 76,[hop 6 3,downK 7 13]],pair 56 3⟩,
⟨3,1,4,15,[pair 54,pair 71,pair 80,[hop 6 1,downK 7 11],[hop 6 4,downK 7 14],pair 90],pair 71 3⟩,
⟨3,1,5,8,[pair 55,pair 72,pair 77,[hop 6 2,downK 7 12],[hop 6 5,downK 7 15],[hop 6 7,downK 7 17]],pair 72 3⟩,
⟨3,1,6,12,[pair 56,pair 73,pair 78,[hop 6 3,downK 7 13],[hop 6 6,downK 7 16],[hop 6 8,downK 7 18]],pair 78 3⟩,
⟨3,1,7,9,[pair 55,pair 57,pair 59,pair 75,pair 79,[hop 6 7,downK 7 17]],pair 55 5⟩,
⟨3,1,8,11,[pair 56,pair 58,pair 59,pair 76,pair 79,[hop 6 8,downK 7 18]],pair 59 4⟩,
⟨3,1,9,10,[pair 59,pair 77,pair 78,[hop 6 7,downK 7 17],[hop 6 8,downK 7 18],[hop 6 9,downK 7 19]],pair 77 4⟩,
⟨3,2,0,16,ray [54, 60, 74, 82, 90],pair 54 5⟩,
⟨3,2,1,24,ray [61, 64, 83, 84, 91],pair 83 2⟩,
⟨3,2,2,17,ray [62, 65, 80, 85, 92],pair 80 3⟩,
⟨3,2,3,23,ray [63, 66, 81, 86, 93],pair 66 3⟩,
⟨3,2,4,25,[pair 64,pair 81,across 27 140,pair 91,pair 94,across 27 150],pair 81 3⟩,
⟨3,2,5,18,ray [65, 82, 87, 92, 95, 97],pair 82 3⟩,
⟨3,2,6,22,ray [66, 83, 88, 93, 96, 98],pair 88 3⟩,
⟨3,2,7,19,ray [65, 67, 69, 85, 89, 97],pair 65 5⟩,
⟨3,2,8,21,ray [66, 68, 69, 86, 89, 98],pair 69 4⟩,
⟨3,2,9,20,ray [69, 87, 88, 97, 98, 99],pair 87 4⟩,
⟨4,2,0,16,[pair 74,pair 80,[hop 6 4,downK 7 14],pair 92,pair 100],pair 74 5⟩,
⟨4,2,1,24,ray [81, 84, 93, 94, 101],pair 93 2⟩,
⟨4,2,2,17,ray [82, 85, 90, 95, 102],pair 90 3⟩,
⟨4,2,3,23,ray [83, 86, 91, 96, 103],pair 86 3⟩,
⟨4,2,4,25,[pair 84,pair 91,across 27 150,pair 101,pair 104,pair 110],pair 91 3⟩,
⟨4,2,5,18,ray [85, 92, 97, 102, 105, 107],pair 92 3⟩,
⟨4,2,6,22,ray [86, 93, 98, 103, 106, 108],pair 98 3⟩,
⟨4,2,7,19,ray [85, 87, 89, 95, 99, 107],pair 85 5⟩,
⟨4,2,8,21,ray [86, 88, 89, 96, 99, 108],pair 89 4⟩,
⟨4,2,9,20,ray [89, 97, 98, 107, 108, 109],pair 97 4⟩,
⟨5,2,0,16,[[hop 6 4,downK 7 14],pair 90,[hop 20 4,downK 22 14],pair 102,pair 120],[hop 6 4 5,downK 7 14 5]⟩,
⟨5,2,1,24,ray [91, 94, 103, 104, 121],pair 103 2⟩,
⟨5,2,2,17,ray [92, 95, 100, 105, 122],pair 100 3⟩,
⟨5,2,3,23,ray [93, 96, 101, 106, 123],pair 96 3⟩,
⟨5,2,4,25,ray [94, 101, 110, 121, 124, 0],pair 101 3⟩,
⟨5,2,5,18,ray [95, 102, 107, 122, 125, 127],pair 102 3⟩,
⟨5,2,6,22,ray [96, 103, 108, 123, 126, 128],pair 108 3⟩,
⟨5,2,7,19,ray [95, 97, 99, 105, 109, 127],pair 95 5⟩,
⟨5,2,8,21,ray [96, 98, 99, 106, 109, 128],pair 99 4⟩,
⟨5,2,9,20,ray [99, 107, 108, 127, 128, 129],pair 107 4⟩,
⟨5,3,0,26,[pair 94,across 27 150,pair 104,pair 112,pair 0],pair 94 5⟩,
⟨5,3,1,34,[across 27 151,across 27 154,pair 113,pair 114,pair 1],pair 113 2⟩,
⟨5,3,2,27,[across 27 152,across 27 155,pair 110,pair 115,pair 2],pair 110 3⟩,
⟨5,3,3,33,[across 27 153,across 27 156,pair 111,pair 116,pair 3],across 27 156 3⟩,
⟨5,3,4,35,[across 27 154,pair 111,advanceK 27 30,pair 1,pair 4,advanceK 27 50],pair 111 3⟩,
⟨5,3,5,28,[across 27 155,pair 112,pair 117,pair 2,pair 5,pair 7],pair 112 3⟩,
⟨5,3,6,32,[across 27 156,pair 113,pair 118,pair 3,pair 6,pair 8],pair 118 3⟩,
⟨5,3,7,29,[across 27 155,across 27 157,across 27 159,pair 115,pair 119,pair 7],across 27 155 5⟩,
⟨5,3,8,31,[across 27 156,across 27 158,across 27 159,pair 116,pair 119,pair 8],across 27 159 4⟩,
⟨5,3,9,30,[across 27 159,pair 117,pair 118,pair 7,pair 8,pair 9],pair 117 4⟩,
⟨6,2,0,16,[[hop 20 4,downK 22 14],pair 100,[hop 21 4,downKToJ 23 54],pair 122,pair 130],[hop 20 4 5,downK 22 14 5]⟩,
⟨6,2,1,24,ray [101, 104, 123, 124, 131],pair 123 2⟩,
⟨6,2,2,17,ray [102, 105, 120, 125, 132],pair 120 3⟩,
⟨6,2,3,23,ray [103, 106, 121, 126, 133],pair 106 3⟩,
⟨6,2,4,25,ray [104, 121, 0, 131, 134, 10],pair 121 3⟩,
⟨6,2,5,18,ray [105, 122, 127, 132, 135, 137],pair 122 3⟩,
⟨6,2,6,22,ray [106, 123, 128, 133, 136, 138],pair 128 3⟩,
⟨6,2,7,19,ray [105, 107, 109, 125, 129, 137],pair 105 5⟩,
⟨6,2,8,21,ray [106, 108, 109, 126, 129, 138],pair 109 4⟩,
⟨6,2,9,20,ray [109, 127, 128, 137, 138, 139],pair 127 4⟩,
⟨7,2,0,16,[[hop 21 4,downKToJ 23 54],pair 120,[hop 21 14,downKToJ 23 64],pair 132,across 7 0],[hop 21 4 5,downKToJ 23 54 5]⟩,
⟨7,2,1,24,[pair 121,pair 124,pair 133,pair 134,across 7 1],pair 133 2⟩,
⟨7,2,2,17,[pair 122,pair 125,pair 130,pair 135,across 7 2],pair 130 3⟩,
⟨7,2,3,23,[pair 123,pair 126,pair 131,pair 136,across 7 3],pair 126 3⟩,
⟨7,2,4,25,[pair 124,pair 131,pair 10,across 7 1,across 7 4,pair 20],pair 131 3⟩,
⟨7,2,5,18,[pair 125,pair 132,pair 137,across 7 2,across 7 5,across 7 7],pair 132 3⟩,
⟨7,2,6,22,[pair 126,pair 133,pair 138,across 7 3,across 7 6,across 7 8],pair 138 3⟩,
⟨7,2,7,19,[pair 125,pair 127,pair 129,pair 135,pair 139,across 7 7],pair 125 5⟩,
⟨7,2,8,21,[pair 126,pair 128,pair 129,pair 136,pair 139,across 7 8],pair 129 4⟩,
⟨7,2,9,20,[pair 129,pair 137,pair 138,across 7 7,across 7 8,across 7 9],pair 137 4⟩]⟩,
⟨1,-4,1,0,0,[(-2,8,15),(1,4,1),(-1,-4,-1)],-2,8,15,16,0,0,0,0,10,0,0,0,
[⟨-7,2,0,17,[[hop 30 24,downK 31 24],across 9 0,[hop 30 34,downK 31 34],pair 2,turnK 27 0],[hop 30 34 2,downK 31 34 2]⟩,
⟨-7,2,1,24,[across 9 1,across 9 4,pair 3,pair 4,turnK 27 1],pair 3 2⟩,
⟨-7,2,2,18,[across 9 2,across 9 5,pair 0,pair 5,turnK 27 2],pair 0 3⟩,
⟨-7,2,3,23,[across 9 3,across 9 6,pair 1,pair 6,turnK 27 3],across 9 6 3⟩,
⟨-7,2,4,25,[across 9 4,pair 1,[hop 27 30 0 0 0 0 0 0 1,hop 27 30 0 0 0 0 1 0 2],turnK 27 1,turnK 27 4,[hop 27 50 0 0 0 0 0 0 1,hop 27 50 0 0 0 0 1 0 2]],pair 1 3⟩,
⟨-7,2,5,18,[across 9 5,pair 2,pair 7,turnK 27 2,turnK 27 5,turnK 27 7],turnK 27 2 1⟩,
⟨-7,2,6,22,[across 9 6,pair 3,pair 8,turnK 27 3,turnK 27 6,turnK 27 8],pair 8 3⟩,
⟨-7,2,7,19,[across 9 5,across 9 7,across 9 9,pair 5,pair 9,turnK 27 7],pair 5 2⟩,
⟨-7,2,8,21,[across 9 6,across 9 8,across 9 9,pair 6,pair 9,turnK 27 8],across 9 9 4⟩,
⟨-7,2,9,20,[across 9 9,pair 7,pair 8,turnK 27 7,turnK 27 8,turnK 27 9],pair 7 4⟩]⟩,
⟨2,8,2,-4,1,[(1,4,2),(-2,8,15)],1,4,2,16,-2,8,15,16,20,10,1,2,
[⟨-6,2,0,16,[[hop 30 34,.s 114 0,hop 31 34 0 0 1,.s 114 0],joinJ 26 0 120,[hop 30 44,.s 134 0,hop 31 44 0 0 1,.s 134 0],quad 2,quad 10],[hop 30 44 2,.s 114 5,hop 31 44 2 0 1,.s 114 5]⟩,
⟨-6,2,1,24,[joinJ 26 1 121,joinJ 26 4 124,quad 3,quad 4,quad 11],quad 3 2⟩,
⟨-6,2,2,17,[joinJ 26 2 122,joinJ 26 5 125,quad 0,quad 5,quad 12],quad 0 3⟩,
⟨-6,2,3,23,[joinJ 26 3 123,joinJ 26 6 126,quad 1,quad 6,quad 13],joinJ 26 6 126 3 3⟩,
⟨-6,2,4,25,[joinJ 26 4 124,quad 1,quad 50,quad 11,quad 14,quad 70],quad 1 3⟩,
⟨-6,2,5,18,[joinJ 26 5 125,quad 2,quad 7,quad 12,quad 15,quad 17],quad 2 3⟩,
⟨-6,2,6,22,[joinJ 26 6 126,quad 3,quad 8,quad 13,quad 16,quad 18],quad 8 3⟩,
⟨-6,2,7,19,[joinJ 26 5 125,joinJ 26 7 127,joinJ 26 9 129,quad 5,quad 9,quad 17],joinJ 26 5 125 5 5⟩,
⟨-6,2,8,21,[joinJ 26 6 126,joinJ 26 8 128,joinJ 26 9 129,quad 6,quad 9,quad 18],joinJ 26 9 129 4 4⟩,
⟨-6,2,9,20,[joinJ 26 9 129,quad 7,quad 8,quad 17,quad 18,quad 19],quad 7 4⟩,
⟨-5,2,0,16,[[hop 30 44,.s 134 0,hop 31 44 0 0 1,.s 134 0],quad 0,[hop 28 4,.s 144 0,hop 29 4 0 0 1,.s 144 0],quad 12,quad 20],[hop 30 44 5,.s 134 5,hop 31 44 5 0 1,.s 134 5]⟩,
⟨-5,2,1,24,cone [1, 4, 13, 14, 21],quad 13 2⟩,
⟨-5,2,2,17,cone [2, 5, 10, 15, 22],quad 10 3⟩,
⟨-5,2,3,23,cone [3, 6, 11, 16, 23],quad 6 3⟩,
⟨-5,2,4,25,cone [4, 11, 70, 21, 24, 90],quad 11 3⟩,
⟨-5,2,5,18,cone [5, 12, 17, 22, 25, 27],quad 12 3⟩,
⟨-5,2,6,22,cone [6, 13, 18, 23, 26, 28],quad 18 3⟩,
⟨-5,2,7,19,cone [5, 7, 9, 15, 19, 27],quad 5 5⟩,
⟨-5,2,8,21,cone [6, 8, 9, 16, 19, 28],quad 9 4⟩,
⟨-5,2,9,20,cone [9, 17, 18, 27, 28, 29],quad 17 4⟩,
⟨-4,2,0,16,[[hop 28 4,.s 144 0,hop 29 4 0 0 1,.s 144 0],quad 10,[hop 8 4,.s 154 0,hop 9 4 0 0 1,.s 154 0],quad 22,quad 30],[hop 28 4 5,.s 144 5,hop 29 4 5 0 1,.s 144 5]⟩,
⟨-4,2,1,24,cone [11, 14, 23, 24, 31],quad 23 2⟩,
⟨-4,2,2,17,cone [12, 15, 20, 25, 32],quad 20 3⟩,
⟨-4,2,3,23,cone [13, 16, 21, 26, 33],quad 16 3⟩,
⟨-4,2,4,25,cone [14, 21, 90, 31, 34, 40],quad 21 3⟩,
⟨-4,2,5,18,cone [15, 22, 27, 32, 35, 37],quad 22 3⟩,
⟨-4,2,6,22,cone [16, 23, 28, 33, 36, 38],quad 28 3⟩,
⟨-4,2,7,19,cone [15, 17, 19, 25, 29, 37],quad 15 5⟩,
⟨-4,2,8,21,cone [16, 18, 19, 26, 29, 38],quad 19 4⟩,
⟨-4,2,9,20,cone [19, 27, 28, 37, 38, 39],quad 27 4⟩,
⟨-3,2,0,16,[[hop 8 4,.s 154 0,hop 9 4 0 0 1,.s 154 0],quad 20,[hop 24 4,downK 25 114,hop 26 4 0 0 1,.s 124 0],quad 32,quad 50],[hop 8 4 5,.s 154 5,hop 9 4 5 0 1,.s 154 5]⟩,
⟨-3,2,1,24,cone [21, 24, 33, 34, 51],quad 33 2⟩,
⟨-3,2,2,17,cone [22, 25, 30, 35, 52],quad 30 3⟩,
⟨-3,2,3,23,cone [23, 26, 31, 36, 53],quad 26 3⟩,
⟨-3,2,4,25,cone [24, 31, 40, 51, 54, 60],quad 31 3⟩,
⟨-3,2,5,18,cone [25, 32, 37, 52, 55, 57],quad 32 3⟩,
⟨-3,2,6,22,cone [26, 33, 38, 53, 56, 58],quad 38 3⟩,
⟨-3,2,7,19,cone [25, 27, 29, 35, 39, 57],quad 25 5⟩,
⟨-3,2,8,21,cone [26, 28, 29, 36, 39, 58],quad 29 4⟩,
⟨-3,2,9,20,cone [29, 37, 38, 57, 58, 59],quad 37 4⟩,
⟨-3,3,0,26,cone [24, 90, 34, 42, 60],quad 24 5⟩,
⟨-3,3,1,34,cone [91, 94, 43, 44, 61],quad 43 2⟩,
⟨-3,3,2,27,cone [92, 95, 40, 45, 62],quad 40 3⟩,
⟨-3,3,3,33,cone [93, 96, 41, 46, 63],quad 96 3⟩,
⟨-3,3,4,35,cone [94, 41, 110, 61, 64, 130],quad 41 3⟩,
⟨-3,3,5,28,cone [95, 42, 47, 62, 65, 67],quad 42 3⟩,
⟨-3,3,6,32,cone [96, 43, 48, 63, 66, 68],quad 48 3⟩,
⟨-3,3,7,29,cone [95, 97, 99, 45, 49, 67],quad 95 5⟩,
⟨-3,3,8,31,cone [96, 98, 99, 46, 49, 68],quad 99 4⟩,
⟨-3,3,9,30,cone [99, 47, 48, 67, 68, 69],quad 47 4⟩,
⟨-2,2,0,16,[[hop 24 4,downK 25 114,hop 26 4 0 0 1,.s 124 0],quad 30,joinK 25 4 4,quad 52,quad 70],[hop 24 4 5,downK 25 114 5,hop 26 4 5 0 1,.s 124 5]⟩,
⟨-2,2,1,24,cone [31, 34, 53, 54, 71],quad 53 2⟩,
⟨-2,2,2,17,cone [32, 35, 50, 55, 72],quad 50 3⟩,
⟨-2,2,3,23,cone [33, 36, 51, 56, 73],quad 36 3⟩,
⟨-2,2,4,25,cone [34, 51, 60, 71, 74, 80],quad 51 3⟩,
⟨-2,2,5,18,cone [35, 52, 57, 72, 75, 77],quad 52 3⟩,
⟨-2,2,6,22,cone [36, 53, 58, 73, 76, 78],quad 58 3⟩,
⟨-2,2,7,19,cone [35, 37, 39, 55, 59, 77],quad 35 5⟩,
⟨-2,2,8,21,cone [36, 38, 39, 56, 59, 78],quad 39 4⟩,
⟨-2,2,9,20,cone [39, 57, 58, 77, 78, 79],quad 57 4⟩,
⟨-2,3,0,26,cone [34, 40, 54, 62, 80],quad 34 5⟩,
⟨-2,3,1,34,cone [41, 44, 63, 64, 81],quad 63 2⟩,
⟨-2,3,2,27,cone [42, 45, 60, 65, 82],quad 60 3⟩,
⟨-2,3,3,33,cone [43, 46, 61, 66, 83],quad 46 3⟩,
⟨-2,3,4,35,cone [44, 61, 130, 81, 84, 140],quad 61 3⟩,
⟨-2,3,5,28,cone [45, 62, 67, 82, 85, 87],quad 62 3⟩,
⟨-2,3,6,32,cone [46, 63, 68, 83, 86, 88],quad 68 3⟩,
⟨-2,3,7,29,cone [45, 47, 49, 65, 69, 87],quad 45 5⟩,
⟨-2,3,8,31,cone [46, 48, 49, 66, 69, 88],quad 49 4⟩,
⟨-2,3,9,30,cone [49, 67, 68, 87, 88, 89],quad 67 4⟩,
⟨-1,2,0,16,[joinK 25 4 4,quad 50,joinK 25 14 14,quad 72,quad 90],joinK 25 4 4 5 5⟩,
⟨-1,2,1,24,cone [51, 54, 73, 74, 91],quad 73 2⟩,
⟨-1,2,2,17,cone [52, 55, 70, 75, 92],quad 70 3⟩,
⟨-1,2,3,23,cone [53, 56, 71, 76, 93],quad 56 3⟩,
⟨-1,2,4,25,cone [54, 71, 80, 91, 94, 100],quad 71 3⟩,
⟨-1,2,5,18,cone [55, 72, 77, 92, 95, 97],quad 72 3⟩,
⟨-1,2,6,22,cone [56, 73, 78, 93, 96, 98],quad 78 3⟩,
⟨-1,2,7,19,cone [55, 57, 59, 75, 79, 97],quad 55 5⟩,
⟨-1,2,8,21,cone [56, 58, 59, 76, 79, 98],quad 59 4⟩,
⟨-1,2,9,20,cone [59, 77, 78, 97, 98, 99],quad 77 4⟩,
⟨-1,3,0,26,cone [54, 60, 74, 82, 100],quad 54 5⟩,
⟨-1,3,1,34,cone [61, 64, 83, 84, 101],quad 83 2⟩,
⟨-1,3,2,27,cone [62, 65, 80, 85, 102],quad 80 3⟩,
⟨-1,3,3,33,cone [63, 66, 81, 86, 103],quad 66 3⟩,
⟨-1,3,4,35,cone [64, 81, 140, 101, 104, 150],quad 81 3⟩,
⟨-1,3,5,28,cone [65, 82, 87, 102, 105, 107],quad 82 3⟩,
⟨-1,3,6,32,cone [66, 83, 88, 103, 106, 108],quad 88 3⟩,
⟨-1,3,7,29,cone [65, 67, 69, 85, 89, 107],quad 65 5⟩,
⟨-1,3,8,31,cone [66, 68, 69, 86, 89, 108],quad 69 4⟩,
⟨-1,3,9,30,cone [69, 87, 88, 107, 108, 109],quad 87 4⟩,
⟨0,2,0,16,[joinK 25 14 14,quad 70,joinK 25 24 24,quad 92,joinK 25 40 40],joinK 25 14 14 5 5⟩,
⟨0,2,1,24,[quad 71,quad 74,quad 93,quad 94,joinK 25 41 41],quad 93 2⟩,
⟨0,2,2,17,[quad 72,quad 75,quad 90,quad 95,joinK 25 42 42],quad 90 3⟩,
⟨0,2,3,23,[quad 73,quad 76,quad 91,quad 96,joinK 25 43 43],quad 76 3⟩,
⟨0,2,4,25,[quad 74,quad 91,quad 100,joinK 25 41 41,joinK 25 44 44,quad 110],quad 91 3⟩,
⟨0,2,5,18,[quad 75,quad 92,quad 97,joinK 25 42 42,joinK 25 45 45,joinK 25 47 47],quad 92 3⟩,
⟨0,2,6,22,[quad 76,quad 93,quad 98,joinK 25 43 43,joinK 25 46 46,joinK 25 48 48],quad 98 3⟩,
⟨0,2,7,19,[quad 75,quad 77,quad 79,quad 95,quad 99,joinK 25 47 47],quad 75 5⟩,
⟨0,2,8,21,[quad 76,quad 78,quad 79,quad 96,quad 99,joinK 25 48 48],quad 79 4⟩,
⟨0,2,9,20,[quad 79,quad 97,quad 98,joinK 25 47 47,joinK 25 48 48,joinK 25 49 49],quad 97 4⟩,
⟨0,3,0,26,cone [74, 80, 94, 102, 110],quad 74 5⟩,
⟨0,3,1,34,cone [81, 84, 103, 104, 111],quad 103 2⟩,
⟨0,3,2,27,cone [82, 85, 100, 105, 112],quad 100 3⟩,
⟨0,3,3,33,cone [83, 86, 101, 106, 113],quad 86 3⟩,
⟨0,3,4,35,cone [84, 101, 150, 111, 114, 120],quad 101 3⟩,
⟨0,3,5,28,cone [85, 102, 107, 112, 115, 117],quad 102 3⟩,
⟨0,3,6,32,cone [86, 103, 108, 113, 116, 118],quad 108 3⟩,
⟨0,3,7,29,cone [85, 87, 89, 105, 109, 117],quad 85 5⟩,
⟨0,3,8,31,cone [86, 88, 89, 106, 109, 118],quad 89 4⟩,
⟨0,3,9,30,cone [89, 107, 108, 117, 118, 119],quad 107 4⟩,
⟨1,3,0,26,[quad 94,quad 100,joinK 25 44 44,quad 112,quad 130],quad 94 5⟩,
⟨1,3,1,34,cone [101, 104, 113, 114, 131],quad 113 2⟩,
⟨1,3,2,27,cone [102, 105, 110, 115, 132],quad 110 3⟩,
⟨1,3,3,33,cone [103, 106, 111, 116, 133],quad 106 3⟩,
⟨1,3,4,35,cone [104, 111, 120, 131, 134, 0],quad 111 3⟩,
⟨1,3,5,28,cone [105, 112, 117, 132, 135, 137],quad 112 3⟩,
⟨1,3,6,32,cone [106, 113, 118, 133, 136, 138],quad 118 3⟩,
⟨1,3,7,29,cone [105, 107, 109, 115, 119, 137],quad 105 5⟩,
⟨1,3,8,31,cone [106, 108, 109, 116, 119, 138],quad 109 4⟩,
⟨1,3,9,30,cone [109, 117, 118, 137, 138, 139],quad 117 4⟩,
⟨1,4,0,36,cone [104, 150, 114, 122, 0],quad 104 5⟩,
⟨1,4,1,44,cone [151, 154, 123, 124, 1],quad 123 2⟩,
⟨1,4,2,37,cone [152, 155, 120, 125, 2],quad 120 3⟩,
⟨1,4,3,43,cone [153, 156, 121, 126, 3],quad 156 3⟩,
⟨1,4,4,45,cone [154, 121, 30, 1, 4, 50],quad 121 3⟩,
⟨1,4,5,38,cone [155, 122, 127, 2, 5, 7],quad 122 3⟩,
⟨1,4,6,42,cone [156, 123, 128, 3, 6, 8],quad 128 3⟩,
⟨1,4,7,39,cone [155, 157, 159, 125, 129, 7],quad 155 5⟩,
⟨1,4,8,41,cone [156, 158, 159, 126, 129, 8],quad 159 4⟩,
⟨1,4,9,40,cone [159, 127, 128, 7, 8, 9],quad 127 4⟩,
⟨2,3,0,26,[joinK 25 44 44,quad 110,joinK 25 64 64,quad 132,quad 140],joinK 25 44 44 5 5⟩,
⟨2,3,1,34,cone [111, 114, 133, 134, 141],quad 133 2⟩,
⟨2,3,2,27,cone [112, 115, 130, 135, 142],quad 130 3⟩,
⟨2,3,3,33,cone [113, 116, 131, 136, 143],quad 116 3⟩,
⟨2,3,4,35,cone [114, 131, 0, 141, 144, 10],quad 131 3⟩,
⟨2,3,5,28,cone [115, 132, 137, 142, 145, 147],quad 132 3⟩,
⟨2,3,6,32,cone [116, 133, 138, 143, 146, 148],quad 138 3⟩,
⟨2,3,7,29,cone [115, 117, 119, 135, 139, 147],quad 115 5⟩,
⟨2,3,8,31,cone [116, 118, 119, 136, 139, 148],quad 119 4⟩,
⟨2,3,9,30,cone [119, 137, 138, 147, 148, 149],quad 137 4⟩,
⟨3,3,0,26,[joinK 25 64 64,quad 130,joinK 25 84 84,quad 142,quad 150],joinK 25 64 64 5 5⟩,
⟨3,3,1,34,cone [131, 134, 143, 144, 151],quad 143 2⟩,
⟨3,3,2,27,cone [132, 135, 140, 145, 152],quad 140 3⟩,
⟨3,3,3,33,cone [133, 136, 141, 146, 153],quad 136 3⟩,
⟨3,3,4,35,cone [134, 141, 10, 151, 154, 20],quad 141 3⟩,
⟨3,3,5,28,cone [135, 142, 147, 152, 155, 157],quad 142 3⟩,
⟨3,3,6,32,cone [136, 143, 148, 153, 156, 158],quad 148 3⟩,
⟨3,3,7,29,cone [135, 137, 139, 145, 149, 157],quad 135 5⟩,
⟨3,3,8,31,cone [136, 138, 139, 146, 149, 158],quad 139 4⟩,
⟨3,3,9,30,cone [139, 147, 148, 157, 158, 159],quad 147 4⟩,
⟨4,3,0,26,[joinK 25 84 84,quad 140,joinK 25 94 104,quad 152,joinK 25 110 120],joinK 25 84 84 5 5⟩,
⟨4,3,1,34,[quad 141,quad 144,quad 153,quad 154,joinK 25 111 121],quad 153 2⟩,
⟨4,3,2,27,[quad 142,quad 145,quad 150,quad 155,joinK 25 112 122],quad 150 3⟩,
⟨4,3,3,33,[quad 143,quad 146,quad 151,quad 156,joinK 25 113 123],quad 146 3⟩,
⟨4,3,4,35,[quad 144,quad 151,quad 20,joinK 25 111 121,joinK 25 114 124,quad 30],quad 151 3⟩,
⟨4,3,5,28,[quad 145,quad 152,quad 157,joinK 25 112 122,joinK 25 115 125,joinK 25 117 127],quad 152 3⟩,
⟨4,3,6,32,[quad 146,quad 153,quad 158,joinK 25 113 123,joinK 25 116 126,joinK 25 118 128],quad 158 3⟩,
⟨4,3,7,29,[quad 145,quad 147,quad 149,quad 155,quad 159,joinK 25 117 127],quad 145 5⟩,
⟨4,3,8,31,[quad 146,quad 148,quad 149,quad 156,quad 159,joinK 25 118 128],quad 149 4⟩,
⟨4,3,9,30,[quad 149,quad 157,quad 158,joinK 25 117 127,joinK 25 118 128,joinK 25 119 129],quad 157 4⟩]⟩,
⟨0,0,0,0,0,[(0,5,1),(-1,-4,1),(0,-5,-5),(1,4,-1)],0,0,0,0,0,0,0,0,0,0,0,0,
[⟨-5,1,0,9,[goTo 11 44,goTo 30 40,goTo 10 4,[.s 2 0],goTo 8 0],goTo 10 4 2⟩,
⟨-5,1,1,14,out1A 30 41 44 8,[.s 3 2]⟩,
⟨-5,1,2,10,out2A 30 42 45 8,[.s 0 3]⟩,
⟨-5,1,3,13,out3A 30 43 46 8,[.s 6 1]⟩,
⟨-5,1,4,15,[goTo 30 44,[.s 1 0],goTo 27 10,goTo 8 1,goTo 8 4,goTo 27 20],[.s 1 3]⟩,
⟨-5,1,5,10,out5A 30 45 8,goTo 8 2 1⟩,
⟨-5,1,6,12,out6A 30 46 8,goTo 8 8⟩,
⟨-5,1,7,11,out7A 30 45 47 49 8,[.s 5 2]⟩,
⟨-5,1,8,12,out8A 30 46 48 49 8,[.s 9 2]⟩,
⟨-5,1,9,11,out9A 30 49 8,goTo 8 7 2⟩]⟩,
⟨1,-4,1,0,0,[(0,5,6),(-1,-4,1),(1,4,-1)],0,5,6,5,0,0,0,0,10,0,0,0,
[⟨-9,2,0,19,[[hop 30 4,downK 31 4],across 31 40,[hop 30 14,downK 31 14],pair 2,across 9 0],[hop 30 14 2,downK 31 14 2]⟩,
⟨-9,2,1,24,[across 31 41,across 31 44,pair 3,pair 4,across 9 1],pair 3 2⟩,
⟨-9,2,2,20,[across 31 42,across 31 45,pair 0,pair 5,across 9 2],pair 0 3⟩,
⟨-9,2,3,23,[across 31 43,across 31 46,pair 1,pair 6,across 9 3],pair 6 1⟩,
⟨-9,2,4,25,[across 31 44,pair 1,[hop 27 10 0 0 0 0 0 0 1,hop 27 10 0 0 0 0 1 0 2],across 9 1,across 9 4,[hop 27 20 0 0 0 0 0 0 1,hop 27 20 0 0 0 0 1 0 2]],pair 1 3⟩,
⟨-9,2,5,20,[across 31 45,pair 2,pair 7,across 9 2,across 9 5,across 9 7],across 9 2 1⟩,
⟨-9,2,6,22,[across 31 46,pair 3,pair 8,across 9 3,across 9 6,across 9 8],across 9 8⟩,
⟨-9,2,7,21,[across 31 45,across 31 47,across 31 49,pair 5,pair 9,across 9 7],pair 5 2⟩,
⟨-9,2,8,22,[across 31 46,across 31 48,across 31 49,pair 6,pair 9,across 9 8],pair 9 2⟩,
⟨-9,2,9,21,[across 31 49,pair 7,pair 8,across 9 7,across 9 8,across 9 9],across 9 7 2⟩]⟩,
⟨1,-5,0,0,0,[(-1,-4,2),(0,5,1),(0,-5,-5)],-1,-4,2,5,0,0,0,0,5,0,0,0,
[⟨-10,1,0,14,[advanceK 11 44,pair 40,across 11 4,pair 2,pair 10],across 11 4 2⟩,
⟨-10,1,1,19,ray [41, 44, 3, 4, 11],pair 3 2⟩,
⟨-10,1,2,15,ray [42, 45, 0, 5, 12],pair 0 3⟩,
⟨-10,1,3,18,ray [43, 46, 1, 6, 13],pair 6 1⟩,
⟨-10,1,4,19,[pair 44,pair 1,turnK 31 40,pair 11,pair 14,[hop 29 0,downKToJ 31 0]],pair 11 1⟩,
⟨-10,1,5,15,ray [45, 2, 7, 12, 15, 17],pair 12 1⟩,
⟨-10,1,6,17,ray [46, 3, 8, 13, 16, 18],pair 16⟩,
⟨-10,1,7,16,ray [45, 47, 49, 5, 9, 17],pair 5 2⟩,
⟨-10,1,8,17,ray [46, 48, 49, 6, 9, 18],pair 9 2⟩,
⟨-10,1,9,16,ray [49, 7, 8, 17, 18, 19],pair 17 2⟩,
⟨-9,1,0,13,out0A 11 4 0 14 12 20,across 11 14 2⟩,
⟨-9,1,1,18,ray [1, 4, 13, 14, 21],pair 13 2⟩,
⟨-9,1,2,14,ray [2, 5, 10, 15, 22],pair 10 3⟩,
⟨-9,1,3,17,ray [3, 6, 11, 16, 23],pair 16 1⟩,
⟨-9,1,4,18,[pair 4,pair 11,[hop 29 0,downKToJ 31 0],pair 21,pair 24,[hop 9 0,downKToJ 31 10]],pair 21 1⟩,
⟨-9,1,5,14,ray [5, 12, 17, 22, 25, 27],pair 22 1⟩,
⟨-9,1,6,16,ray [6, 13, 18, 23, 26, 28],pair 26⟩,
⟨-9,1,7,15,ray [5, 7, 9, 15, 19, 27],pair 15 2⟩,
⟨-9,1,8,16,ray [6, 8, 9, 16, 19, 28],pair 19 2⟩,
⟨-9,1,9,15,ray [9, 17, 18, 27, 28, 29],pair 27 2⟩,
⟨-8,1,0,12,out0A 11 14 10 24 22 30,across 11 24 2⟩,
⟨-8,1,1,17,ray [11, 14, 23, 24, 31],pair 23 2⟩,
⟨-8,1,2,13,ray [12, 15, 20, 25, 32],pair 20 3⟩,
⟨-8,1,3,16,ray [13, 16, 21, 26, 33],pair 26 1⟩,
⟨-8,1,4,17,[pair 14,pair 21,[hop 9 0,downKToJ 31 10],pair 31,pair 34,[hop 26 0,downKToJ 31 20]],pair 31 1⟩,
⟨-8,1,5,13,ray [15, 22, 27, 32, 35, 37],pair 32 1⟩,
⟨-8,1,6,15,ray [16, 23, 28, 33, 36, 38],pair 36⟩,
⟨-8,1,7,14,ray [15, 17, 19, 25, 29, 37],pair 25 2⟩,
⟨-8,1,8,15,ray [16, 18, 19, 26, 29, 38],pair 29 2⟩,
⟨-8,1,9,14,ray [19, 27, 28, 37, 38, 39],pair 37 2⟩,
⟨-7,1,0,11,out0A 11 24 20 34 32 40,across 11 34 2⟩,
⟨-7,1,1,16,ray [21, 24, 33, 34, 41],pair 33 2⟩,
⟨-7,1,2,12,ray [22, 25, 30, 35, 42],pair 30 3⟩,
⟨-7,1,3,15,ray [23, 26, 31, 36, 43],pair 36 1⟩,
⟨-7,1,4,16,[pair 24,pair 31,[hop 26 0,downKToJ 31 20],pair 41,pair 44,[hop 27 0,downKToJ 31 30]],pair 41 1⟩,
⟨-7,1,5,12,ray [25, 32, 37, 42, 45, 47],pair 42 1⟩,
⟨-7,1,6,14,ray [26, 33, 38, 43, 46, 48],pair 46⟩,
⟨-7,1,7,13,ray [25, 27, 29, 35, 39, 47],pair 35 2⟩,
⟨-7,1,8,14,ray [26, 28, 29, 36, 39, 48],pair 39 2⟩,
⟨-7,1,9,13,ray [29, 37, 38, 47, 48, 49],pair 47 2⟩,
⟨-6,1,0,10,[across 11 34,pair 30,across 11 44,pair 42,[hop 28 0,.s 0 0]],across 11 44 2⟩,
⟨-6,1,1,15,[pair 31,pair 34,pair 43,pair 44,[hop 28 1,.s 1 0]],pair 43 2⟩,
⟨-6,1,2,11,[pair 32,pair 35,pair 40,pair 45,[hop 28 2,.s 2 0]],pair 40 3⟩,
⟨-6,1,3,14,[pair 33,pair 36,pair 41,pair 46,[hop 28 3,.s 3 0]],pair 46 1⟩,
⟨-6,1,4,15,[pair 34,pair 41,[hop 27 0,downKToJ 31 30],[hop 28 1,.s 1 0],[hop 28 4,.s 4 0],[hop 27 10,downKToJ 31 40]],[hop 28 1 1,.s 1 1]⟩,
⟨-6,1,5,11,[pair 35,pair 42,pair 47,[hop 28 2,.s 2 0],[hop 28 5,.s 5 0],[hop 28 7,.s 7 0]],[hop 28 2 1,.s 2 1]⟩,
⟨-6,1,6,13,[pair 36,pair 43,pair 48,[hop 28 3,.s 3 0],[hop 28 6,.s 6 0],[hop 28 8,.s 8 0]],[hop 28 6,.s 6 0]⟩,
⟨-6,1,7,12,[pair 35,pair 37,pair 39,pair 45,pair 49,[hop 28 7,.s 7 0]],pair 45 2⟩,
⟨-6,1,8,13,[pair 36,pair 38,pair 39,pair 46,pair 49,[hop 28 8,.s 8 0]],pair 49 2⟩,
⟨-6,1,9,12,[pair 39,pair 47,pair 48,[hop 28 7,.s 7 0],[hop 28 8,.s 8 0],[hop 28 9,.s 9 0]],[hop 28 7 2,.s 7 2]⟩]⟩,
⟨2,-4,1,-5,0,[(0,5,6),(-1,-4,2)],0,5,6,5,-1,-4,2,5,10,5,1,2,
[⟨-14,2,0,24,[startJ 30 4 4,quad 40,startJ 30 14 14,quad 2,quad 10],startJ 30 14 14 2 2⟩,
⟨-14,2,1,29,cone [41, 44, 3, 4, 11],quad 3 2⟩,
⟨-14,2,2,25,cone [42, 45, 0, 5, 12],quad 0 3⟩,
⟨-14,2,3,28,cone [43, 46, 1, 6, 13],quad 6 1⟩,
⟨-14,2,4,29,[quad 44,quad 1,quad 40,quad 11,quad 14,startK 29 0 0],quad 11 1⟩,
⟨-14,2,5,25,cone [45, 2, 7, 12, 15, 17],quad 12 1⟩,
⟨-14,2,6,27,cone [46, 3, 8, 13, 16, 18],quad 16⟩,
⟨-14,2,7,26,cone [45, 47, 49, 5, 9, 17],quad 5 2⟩,
⟨-14,2,8,27,cone [46, 48, 49, 6, 9, 18],quad 9 2⟩,
⟨-14,2,9,26,cone [49, 7, 8, 17, 18, 19],quad 17 2⟩,
⟨-13,2,0,23,[startJ 30 14 14,quad 0,startJ 30 24 24,quad 12,quad 20],startJ 30 24 24 2 2⟩,
⟨-13,2,1,28,cone [1, 4, 13, 14, 21],quad 13 2⟩,
⟨-13,2,2,24,cone [2, 5, 10, 15, 22],quad 10 3⟩,
⟨-13,2,3,27,cone [3, 6, 11, 16, 23],quad 16 1⟩,
⟨-13,2,4,28,[quad 4,quad 11,startK 29 0 0,quad 21,quad 24,startK 9 0 10],quad 21 1⟩,
⟨-13,2,5,24,cone [5, 12, 17, 22, 25, 27],quad 22 1⟩,
⟨-13,2,6,26,cone [6, 13, 18, 23, 26, 28],quad 26⟩,
⟨-13,2,7,25,cone [5, 7, 9, 15, 19, 27],quad 15 2⟩,
⟨-13,2,8,26,cone [6, 8, 9, 16, 19, 28],quad 19 2⟩,
⟨-13,2,9,25,cone [9, 17, 18, 27, 28, 29],quad 27 2⟩,
⟨-12,2,0,22,[startJ 30 24 24,quad 10,startJ 30 34 34,quad 22,quad 30],startJ 30 34 34 2 2⟩,
⟨-12,2,1,27,cone [11, 14, 23, 24, 31],quad 23 2⟩,
⟨-12,2,2,23,cone [12, 15, 20, 25, 32],quad 20 3⟩,
⟨-12,2,3,26,cone [13, 16, 21, 26, 33],quad 26 1⟩,
⟨-12,2,4,27,[quad 14,quad 21,startK 9 0 10,quad 31,quad 34,startK 26 0 20],quad 31 1⟩,
⟨-12,2,5,23,cone [15, 22, 27, 32, 35, 37],quad 32 1⟩,
⟨-12,2,6,25,cone [16, 23, 28, 33, 36, 38],quad 36⟩,
⟨-12,2,7,24,cone [15, 17, 19, 25, 29, 37],quad 25 2⟩,
⟨-12,2,8,25,cone [16, 18, 19, 26, 29, 38],quad 29 2⟩,
⟨-12,2,9,24,cone [19, 27, 28, 37, 38, 39],quad 37 2⟩,
⟨-11,2,0,21,[startJ 30 34 34,quad 20,startJ 30 44 44,quad 32,quad 40],startJ 30 44 44 2 2⟩,
⟨-11,2,1,26,cone [21, 24, 33, 34, 41],quad 33 2⟩,
⟨-11,2,2,22,cone [22, 25, 30, 35, 42],quad 30 3⟩,
⟨-11,2,3,25,cone [23, 26, 31, 36, 43],quad 36 1⟩,
⟨-11,2,4,26,[quad 24,quad 31,startK 26 0 20,quad 41,quad 44,[hop 27 0 0 0 0 0 0 0 1,hop 27 0 0 0 0 0 1 0 2,.s 30 0,.s 30 0]],quad 41 1⟩,
⟨-11,2,5,22,cone [25, 32, 37, 42, 45, 47],quad 42 1⟩,
⟨-11,2,6,24,cone [26, 33, 38, 43, 46, 48],quad 46⟩,
⟨-11,2,7,23,cone [25, 27, 29, 35, 39, 47],quad 35 2⟩,
⟨-11,2,8,24,cone [26, 28, 29, 36, 39, 48],quad 39 2⟩,
⟨-11,2,9,23,cone [29, 37, 38, 47, 48, 49],quad 47 2⟩,
⟨-10,2,0,20,[startJ 30 44 44,quad 30,joinJ 30 4 4,quad 42,joinK 29 0 0],joinJ 30 4 4 2 2⟩,
⟨-10,2,1,25,[quad 31,quad 34,quad 43,quad 44,joinK 29 1 1],quad 43 2⟩,
⟨-10,2,2,21,[quad 32,quad 35,quad 40,quad 45,joinK 29 2 2],quad 40 3⟩,
⟨-10,2,3,24,[quad 33,quad 36,quad 41,quad 46,joinK 29 3 3],quad 46 1⟩,
⟨-10,2,4,25,[quad 34,quad 41,[hop 27 0 0 0 0 0 0 0 1,hop 27 0 0 0 0 0 1 0 2,.s 30 0,.s 30 0],joinK 29 1 1,joinK 29 4 4,[hop 27 10 0 0 0 0 0 0 1,hop 27 10 0 0 0 0 1 0 2,.s 40 0,.s 40 0]],joinK 29 1 1 1 1⟩,
⟨-10,2,5,21,[quad 35,quad 42,quad 47,joinK 29 2 2,joinK 29 5 5,joinK 29 7 7],joinK 29 2 2 1 1⟩,
⟨-10,2,6,23,[quad 36,quad 43,quad 48,joinK 29 3 3,joinK 29 6 6,joinK 29 8 8],joinK 29 6 6⟩,
⟨-10,2,7,22,[quad 35,quad 37,quad 39,quad 45,quad 49,joinK 29 7 7],quad 45 2⟩,
⟨-10,2,8,23,[quad 36,quad 38,quad 39,quad 46,quad 49,joinK 29 8 8],quad 49 2⟩,
⟨-10,2,9,22,[quad 39,quad 47,quad 48,joinK 29 7 7,joinK 29 8 8,joinK 29 9 9],joinK 29 7 7 2 2⟩]⟩,
⟨2,-5,0,-4,-1,[(-1,4,1),(0,-5,1)],-1,4,1,5,0,-5,1,5,5,10,2,1,
[⟨-9,-1,0,18,cone [34, 40, 44, 2, 10],quad 2 2⟩,
⟨-9,-1,1,13,cone [41, 44, 3, 4, 11],quad 4 1⟩,
⟨-9,-1,2,17,cone [42, 45, 0, 5, 12],quad 5 1⟩,
⟨-9,-1,3,14,cone [43, 46, 1, 6, 13],quad 1 2⟩,
⟨-9,-1,4,12,[quad 44,quad 1,joinK 11 10 10,quad 11,quad 14,joinK 11 20 20],quad 14⟩,
⟨-9,-1,5,16,cone [45, 2, 7, 12, 15, 17],quad 15⟩,
⟨-9,-1,6,14,cone [46, 3, 8, 13, 16, 18],quad 13 1⟩,
⟨-9,-1,7,16,cone [45, 47, 49, 5, 9, 17],quad 9 1⟩,
⟨-9,-1,8,15,cone [46, 48, 49, 6, 9, 18],quad 6 2⟩,
⟨-9,-1,9,15,cone [49, 7, 8, 17, 18, 19],quad 18 2⟩,
⟨-8,-1,0,17,[quad 44,quad 0,startJ 1 4 4,quad 12,quad 20],quad 12 2⟩,
⟨-8,-1,1,12,cone [1, 4, 13, 14, 21],quad 14 1⟩,
⟨-8,-1,2,16,cone [2, 5, 10, 15, 22],quad 15 1⟩,
⟨-8,-1,3,13,cone [3, 6, 11, 16, 23],quad 11 2⟩,
⟨-8,-1,4,11,[quad 4,quad 11,joinK 11 20 20,quad 21,quad 24,joinK 11 30 30],quad 24⟩,
⟨-8,-1,5,15,cone [5, 12, 17, 22, 25, 27],quad 25⟩,
⟨-8,-1,6,13,cone [6, 13, 18, 23, 26, 28],quad 23 1⟩,
⟨-8,-1,7,15,cone [5, 7, 9, 15, 19, 27],quad 19 1⟩,
⟨-8,-1,8,14,cone [6, 8, 9, 16, 19, 28],quad 16 2⟩,
⟨-8,-1,9,14,cone [9, 17, 18, 27, 28, 29],quad 28 2⟩,
⟨-7,-1,0,16,[startJ 1 4 4,quad 10,joinJ 13 4 14,quad 22,quad 30],quad 22 2⟩,
⟨-7,-1,1,11,cone [11, 14, 23, 24, 31],quad 24 1⟩,
⟨-7,-1,2,15,cone [12, 15, 20, 25, 32],quad 25 1⟩,
⟨-7,-1,3,12,cone [13, 16, 21, 26, 33],quad 21 2⟩,
⟨-7,-1,4,10,[quad 14,quad 21,joinK 11 30 30,quad 31,quad 34,joinK 11 40 40],quad 34⟩,
⟨-7,-1,5,14,cone [15, 22, 27, 32, 35, 37],quad 35⟩,
⟨-7,-1,6,12,cone [16, 23, 28, 33, 36, 38],quad 33 1⟩,
⟨-7,-1,7,14,cone [15, 17, 19, 25, 29, 37],quad 29 1⟩,
⟨-7,-1,8,13,cone [16, 18, 19, 26, 29, 38],quad 26 2⟩,
⟨-7,-1,9,13,cone [19, 27, 28, 37, 38, 39],quad 38 2⟩,
⟨-6,-1,0,15,[joinJ 13 4 14,quad 20,joinJ 15 4 24,quad 32,quad 40],quad 32 2⟩,
⟨-6,-1,1,10,cone [21, 24, 33, 34, 41],quad 34 1⟩,
⟨-6,-1,2,14,cone [22, 25, 30, 35, 42],quad 35 1⟩,
⟨-6,-1,3,11,cone [23, 26, 31, 36, 43],quad 31 2⟩,
⟨-6,-1,4,9,[quad 24,quad 31,joinK 11 40 40,quad 41,quad 44,[hop 10 0,downK 11 0,.s 0 0,.s 0 0]],quad 44⟩,
⟨-6,-1,5,13,cone [25, 32, 37, 42, 45, 47],quad 45⟩,
⟨-6,-1,6,11,cone [26, 33, 38, 43, 46, 48],quad 43 1⟩,
⟨-6,-1,7,13,cone [25, 27, 29, 35, 39, 47],quad 39 1⟩,
⟨-6,-1,8,12,cone [26, 28, 29, 36, 39, 48],quad 36 2⟩,
⟨-6,-1,9,12,cone [29, 37, 38, 47, 48, 49],quad 48 2⟩,
⟨-5,-1,0,14,[joinJ 15 4 24,quad 30,joinJ 15 14 34,quad 42,joinJ 1 0 0],quad 42 2⟩,
⟨-5,-1,1,9,[quad 31,quad 34,quad 43,quad 44,joinJ 1 1 1],quad 44 1⟩,
⟨-5,-1,2,13,[quad 32,quad 35,quad 40,quad 45,joinJ 1 2 2],quad 45 1⟩,
⟨-5,-1,3,10,[quad 33,quad 36,quad 41,quad 46,joinJ 1 3 3],quad 41 2⟩,
⟨-5,-1,4,8,[quad 34,quad 41,[hop 10 0,downK 11 0,.s 0 0,.s 0 0],joinJ 1 1 1,joinJ 1 4 4,[hop 10 10,downK 11 10,.s 10 0,.s 10 0]],joinJ 1 4 4⟩,
⟨-5,-1,5,12,[quad 35,quad 42,quad 47,joinJ 1 2 2,joinJ 1 5 5,joinJ 1 7 7],joinJ 1 7 5⟩,
⟨-5,-1,6,10,[quad 36,quad 43,quad 48,joinJ 1 3 3,joinJ 1 6 6,joinJ 1 8 8],joinJ 1 3 3 1 1⟩,
⟨-5,-1,7,12,[quad 35,quad 37,quad 39,quad 45,quad 49,joinJ 1 7 7],quad 49 1⟩,
⟨-5,-1,8,11,[quad 36,quad 38,quad 39,quad 46,quad 49,joinJ 1 8 8],quad 46 2⟩,
⟨-5,-1,9,11,[quad 39,quad 47,quad 48,joinJ 1 7 7,joinJ 1 8 8,joinJ 1 9 9],joinJ 1 8 8 2 2⟩]⟩]

/- A separating combination takes one or two inequalities from the first region
and one from the second. The indices come first and missing weights are one. -/
def gap (i j : ℕ) (u : ℕ := 1) (v : ℕ := 1) : List (Bool × ℕ × ℕ) :=
  [(false, i, u), (true, j, v)]

def wedge (i j k : ℕ) (u : ℕ := 1) (v : ℕ := 1) (w : ℕ := 1) : List (Bool × ℕ × ℕ) :=
  [(false, i, u), (false, j, v), (true, k, w)]

/- Row i contains only the certificates separating i from regions j < i.
   For the reverse ordering, swap the hypotheses in no_two_zones. -/
set_option maxRecDepth 100000 in
def certsData : List (List (List (Bool × ℕ × ℕ))) := [
  [],
  [wedge 0 2 2 4 1 17],
  [wedge 0 2 1 1 4 17,wedge 0 2 2 8 15 17],
  [wedge 0 2 1 1 4 17,wedge 0 2 2 8 15 17,gap 2 3],
  [gap 2 1,wedge 0 2 2 1 4,wedge 0 2 1 4,wedge 0 2 1 4],
  [gap 2 1,wedge 0 2 2 1 4,wedge 0 2 1 4,wedge 0 2 1 4,gap 2 3],
  [wedge 0 2 3 4 1 17,gap 2 2,wedge 0 2 1 15 8 17,wedge 0 2 1 15 8 17,wedge 0 2 1 4 1 17,wedge 0 2 1 4 1 17],
  [wedge 0 2 3 4 1 17,gap 2 2,wedge 0 2 1 15 8 17,wedge 0 2 1 15 8 17,wedge 0 2 1 4 1 17,wedge 0 2 1 4 1 17,gap 2 3],
  [wedge 0 2 0 1 4 17,wedge 1 2 0 15 8 17,gap 2 2,gap 2 2,wedge 0 2 2 1 4 17,wedge 0 2 2 1 4 17,wedge 0 2 2 8 15 17,wedge 0 2 2 8 15 17],
  [wedge 0 2 0 1 4 17,wedge 1 2 0 15 8 17,gap 2 2,gap 2 2,wedge 0 2 2 1 4 17,wedge 0 2 2 1 4 17,wedge 0 2 2 8 15 17,wedge 0 2 2 8 15 17,gap 2 3],
  [gap 2 0,wedge 1 2 0 4,wedge 0 2 0 4,wedge 0 2 0 4,gap 2 2,gap 2 2,wedge 0 2 2 1 4,wedge 0 2 2 1 4,wedge 0 2 1 4,wedge 0 2 1 4],
  [gap 2 0,wedge 1 2 0 4,wedge 0 2 0 4,wedge 0 2 0 4,gap 2 2,gap 2 2,wedge 0 2 2 1 4,wedge 0 2 2 1 4,wedge 0 2 1 4,wedge 0 2 1 4,gap 2 3],
  [wedge 0 1 2 1 2 16,gap 1 1,gap 0 0 1 2,gap 0 0 1 2,wedge 0 1 0 1 2 16,wedge 0 1 0 1 2 16,gap 1 0,gap 1 0,gap 0 1 1 2,gap 0 1 1 2,wedge 0 1 1 1 2 16,wedge 0 1 1 1 2 16],
  [wedge 0 1 2 1 2 16,gap 1 1,gap 0 0 1 2,gap 0 0 1 2,wedge 0 1 0 1 2 16,wedge 0 1 0 1 2 16,gap 1 0,gap 1 0,gap 0 1 1 2,gap 0 1 1 2,wedge 0 1 1 1 2 16,wedge 0 1 1 1 2 16,gap 0 2],
  [wedge 0 1 2 2 1 16,gap 0 1,gap 1 0 1 2,gap 1 0 1 2,wedge 0 1 0 2 1 16,wedge 0 1 0 2 1 16,gap 0 0,gap 0 0,gap 1 1 1 2,gap 1 1 1 2,wedge 0 1 1 2 1 16,wedge 0 1 1 2 1 16,gap 0 3,gap 0 2],
  [wedge 0 1 2 1 2 16,gap 1 1,gap 0 0 1 2,gap 0 0 1 2,wedge 0 1 0 1 2 16,wedge 0 1 0 1 2 16,gap 1 0,gap 1 0,gap 0 1 1 2,gap 0 1 1 2,wedge 0 1 1 1 2 16,wedge 0 1 1 1 2 16,gap 0 2,gap 1 2,gap 0 2],
  [gap 0 2 1 5,wedge 0 1 1 16 5 10,gap 1 1 1 2,gap 1 1 1 2,gap 0 0 1 5,gap 0 0 1 5,wedge 0 1 0 16 5 10,wedge 0 1 0 16 5 10,gap 1 0 1 2,gap 1 0 1 2,gap 0 1 1 5,gap 0 1 1 5,gap 1 0,gap 1 0,gap 1 1,gap 1 0],
  [gap 0 2 1 5,wedge 0 1 1 16 5 10,gap 1 1 1 2,gap 1 1 1 2,gap 0 0 1 5,gap 0 0 1 5,wedge 0 1 0 16 5 10,wedge 0 1 0 16 5 10,gap 1 0 1 2,gap 1 0 1 2,gap 0 1 1 5,gap 0 1 1 5,gap 1 0,gap 1 0,gap 1 1,gap 1 0,gap 0 2],
  [gap 1 2 1 5,wedge 0 1 1 5 16 10,gap 0 1 1 2,gap 0 1 1 2,gap 1 0 1 5,gap 1 0 1 5,wedge 0 1 0 5 16 10,wedge 0 1 0 5 16 10,gap 0 0 1 2,gap 0 0 1 2,gap 1 1 1 5,gap 1 1 1 5,gap 0 0,gap 0 0,gap 0 1,gap 0 0,gap 0 3,gap 0 2],
  [gap 0 2 1 5,wedge 0 1 1 16 5 10,gap 1 1 1 2,gap 1 1 1 2,gap 0 0 1 5,gap 0 0 1 5,wedge 0 1 0 16 5 10,wedge 0 1 0 16 5 10,gap 1 0 1 2,gap 1 0 1 2,gap 0 1 1 5,gap 0 1 1 5,gap 1 0,gap 1 0,gap 1 1,gap 1 0,gap 0 2,gap 1 2,gap 0 2],
  [gap 1 3 1 5,gap 0 1 1 2,wedge 0 1 1 5 16 10,wedge 0 1 1 5 16 10,gap 1 1 1 5,gap 1 1 1 5,gap 0 0 1 2,gap 0 0 1 2,wedge 0 1 0 5 16 10,wedge 0 1 0 5 16 10,gap 1 0 1 5,gap 1 0 1 5,wedge 0 1 0 5 16 5,wedge 0 1 0 5 16 5,gap 2 0 1 2,gap 2 1 1 2,gap 1 0,gap 1 0,gap 1 1,gap 1 0],
  [gap 1 3 1 5,gap 0 1 1 2,wedge 0 1 1 5 16 10,wedge 0 1 1 5 16 10,gap 1 1 1 5,gap 1 1 1 5,gap 0 0 1 2,gap 0 0 1 2,wedge 0 1 0 5 16 10,wedge 0 1 0 5 16 10,gap 1 0 1 5,gap 1 0 1 5,gap 0 3 1 2,gap 0 2 1 2,wedge 0 1 1 5 16 5,wedge 0 1 0 5 16 5,gap 1 0,gap 1 0,gap 1 1,gap 1 0,gap 0 2],
  [gap 0 3 1 5,gap 1 1 1 2,wedge 0 1 1 16 5 10,wedge 0 1 1 16 5 10,gap 0 1 1 5,gap 0 1 1 5,gap 1 0 1 2,gap 1 0 1 2,wedge 0 1 0 16 5 10,wedge 0 1 0 16 5 10,gap 0 0 1 5,gap 0 0 1 5,wedge 0 1 0 16 5 5,wedge 0 1 0 16 5 5,gap 2 0 1 2,gap 2 1 1 2,gap 0 0,gap 0 0,gap 0 1,gap 0 0,gap 0 3,gap 0 2],
  [gap 1 3 1 5,gap 0 1 1 2,wedge 0 1 1 5 16 10,wedge 0 1 1 5 16 10,gap 1 1 1 5,gap 1 1 1 5,gap 0 0 1 2,gap 0 0 1 2,wedge 0 1 0 5 16 10,wedge 0 1 0 5 16 10,gap 1 0 1 5,gap 1 0 1 5,gap 0 3 1 2,gap 0 2 1 2,wedge 0 1 1 5 16 5,wedge 0 1 0 5 16 5,gap 1 0,gap 1 0,gap 1 1,gap 1 0,gap 0 2,gap 1 2,gap 0 2],
  [wedge 0 1 3 2 1 16,gap 1 0 1 2,gap 0 1,gap 0 1,wedge 0 1 1 2 1 16,wedge 0 1 1 2 1 16,gap 1 1 1 2,gap 1 1 1 2,gap 0 0,gap 0 0,wedge 0 1 0 2 1 16,wedge 0 1 0 2 1 16,gap 0 0 2,gap 0 0 2,gap 0 1 2,gap 0 0 2,wedge 0 1 0 10 5 16,wedge 0 1 0 10 5 16,gap 2 0 2,gap 2 1 2,gap 1 0,gap 1 0,gap 1 1,gap 1 0],
  [wedge 0 1 3 2 1 16,gap 1 0 1 2,gap 0 1,gap 0 1,wedge 0 1 1 2 1 16,wedge 0 1 1 2 1 16,gap 1 1 1 2,gap 1 1 1 2,gap 0 0,gap 0 0,wedge 0 1 0 2 1 16,wedge 0 1 0 2 1 16,gap 0 0 2,gap 0 0 2,gap 0 1 2,gap 0 0 2,gap 0 3 2,gap 0 2 2,wedge 0 1 1 10 5 16,wedge 0 1 0 10 5 16,gap 1 0,gap 1 0,gap 1 1,gap 1 0,gap 0 2],
  [wedge 0 1 3 1 2 16,gap 0 0 1 2,gap 1 1,gap 1 1,wedge 0 1 1 1 2 16,wedge 0 1 1 1 2 16,gap 0 1 1 2,gap 0 1 1 2,gap 1 0,gap 1 0,wedge 0 1 0 1 2 16,wedge 0 1 0 1 2 16,gap 0 1 1 2,gap 0 1 1 2,gap 0 0 1 2,gap 0 1 1 2,wedge 0 1 0 5 10 16,wedge 0 1 0 5 10 16,gap 2 0 2,gap 2 1 2,gap 0 0,gap 0 0,gap 0 1,gap 0 0,gap 0 3,gap 0 2],
  [wedge 0 1 3 2 1 16,gap 1 0 1 2,gap 0 1,gap 0 1,wedge 0 1 1 2 1 16,wedge 0 1 1 2 1 16,gap 1 1 1 2,gap 1 1 1 2,gap 0 0,gap 0 0,wedge 0 1 0 2 1 16,wedge 0 1 0 2 1 16,gap 0 0 2,gap 0 0 2,gap 0 1 2,gap 0 0 2,gap 0 3 2,gap 0 2 2,wedge 0 1 1 10 5 16,wedge 0 1 0 10 5 16,gap 1 0,gap 1 0,gap 1 1,gap 1 0,gap 0 2,gap 1 2,gap 0 2],
  [gap 0 3 1 5,wedge 0 1 0 8 5 5,gap 1 0,gap 1 0,gap 0 1 1 5,gap 0 1 1 5,wedge 0 1 1 8 5 5,wedge 0 1 1 8 5 5,gap 1 1,gap 1 1,gap 0 0 1 5,gap 0 0 1 5,wedge 0 1 1 8 5 5,gap 3 0 2,wedge 0 1 0 8 5 5,gap 3 0 2,gap 0 0,gap 0 0,gap 0 1,gap 0 0,wedge 0 1 0 16 10 5,wedge 0 1 0 16 10 5,gap 2 0,gap 2 1,gap 1 0,gap 1 0,gap 1 1,gap 1 0],
  [gap 0 3 1 5,wedge 0 1 0 8 5 5,gap 1 0,gap 1 0,gap 0 1 1 5,gap 0 1 1 5,wedge 0 1 1 8 5 5,wedge 0 1 1 8 5 5,gap 1 1,gap 1 1,gap 0 0 1 5,gap 0 0 1 5,wedge 0 1 1 8 5 5,gap 2 0 2,wedge 0 1 0 8 5 5,gap 2 0 2,gap 0 0,gap 0 0,gap 0 1,gap 0 0,gap 0 3,gap 0 2,wedge 0 1 1 16 10 5,wedge 0 1 0 16 10 5,gap 1 0,gap 1 0,gap 1 1,gap 1 0,gap 0 2],
  [gap 1 3 1 5,wedge 0 1 0 5 8 5,gap 0 0,gap 0 0,gap 1 1 1 5,gap 1 1 1 5,wedge 0 1 1 5 8 5,wedge 0 1 1 5 8 5,gap 0 1,gap 0 1,gap 1 0 1 5,gap 1 0 1 5,wedge 0 1 1 5 8 5,wedge 0 1 1 5 8 5,wedge 0 1 0 5 8 5,wedge 0 1 1 5 8 5,gap 0 1 2,gap 0 1 2,gap 0 0 2,gap 0 1 2,wedge 0 1 0 10 16 5,wedge 0 1 0 10 16 5,gap 2 0,gap 2 1,gap 0 0,gap 0 0,gap 0 1,gap 0 0,gap 0 3,gap 0 2],
  [gap 0 3 1 5,wedge 0 1 0 8 5 5,gap 1 0,gap 1 0,gap 0 1 1 5,gap 0 1 1 5,wedge 0 1 1 8 5 5,wedge 0 1 1 8 5 5,gap 1 1,gap 1 1,gap 0 0 1 5,gap 0 0 1 5,wedge 0 1 1 8 5 5,wedge 0 1 1 8 5 5,wedge 0 1 0 8 5 5,wedge 0 1 1 8 5 5,gap 0 0,gap 0 0,gap 0 1,gap 0 0,gap 0 3,gap 0 2,wedge 0 1 1 16 10 5,wedge 0 1 0 16 10 5,gap 1 0,gap 1 0,gap 1 1,gap 1 0,gap 0 2,gap 1 2,gap 0 2],
  [gap 1 2 1 5,gap 0 0,wedge 0 1 0 5 8 5,wedge 0 1 0 5 8 5,gap 1 0 1 5,gap 1 0 1 5,gap 0 1,gap 0 1,wedge 0 1 1 5 8 5,wedge 0 1 1 5 8 5,gap 1 1 1 5,gap 1 1 1 5,gap 0 1,gap 0 1,gap 0 0,gap 0 1,wedge 0 1 1 10 16 5,wedge 0 1 1 10 16 5,wedge 0 1 0 10 16 5,wedge 0 1 1 10 16 5,gap 0 0 2,gap 0 0 2,gap 0 1 2,gap 0 0 2,wedge 0 1 0 5 8 5,wedge 0 1 0 5 8 5,wedge 0 1 1 5 8 5,wedge 0 1 0 5 8 5,gap 1 0,gap 1 0,gap 1 1,gap 1 0]]

def cfg : GalCert.Cfg 10 := ⟨adj, (0, 0, 9), 20, regsData, certsData, 0, 9⟩

set_option maxRecDepth 100000 in
theorem hh : cfg.head = true := by decide +kernel

/- Each region satisfies the local conditions and is separated from every other region. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem ok0 : cfg.regOk 0 = true ∧ cfg.certRow 0 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem ok1 : cfg.regOk 1 = true ∧ cfg.certRow 1 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem ok2 : cfg.regOk 2 = true ∧ cfg.certRow 2 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem ok3 : cfg.regOk 3 = true ∧ cfg.certRow 3 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem ok4 : cfg.regOk 4 = true ∧ cfg.certRow 4 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem ok5 : cfg.regOk 5 = true ∧ cfg.certRow 5 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem ok6 : cfg.regOk 6 = true ∧ cfg.certRow 6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem ok7 : cfg.regOk 7 = true ∧ cfg.certRow 7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem ok8 : cfg.regOk 8 = true ∧ cfg.certRow 8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem ok9 : cfg.regOk 9 = true ∧ cfg.certRow 9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem ok10 : cfg.regOk 10 = true ∧ cfg.certRow 10 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem ok11 : cfg.regOk 11 = true ∧ cfg.certRow 11 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem ok12 : cfg.regOk 12 = true ∧ cfg.certRow 12 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem ok13 : cfg.regOk 13 = true ∧ cfg.certRow 13 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem ok14 : cfg.regOk 14 = true ∧ cfg.certRow 14 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem ok15 : cfg.regOk 15 = true ∧ cfg.certRow 15 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem ok16 : cfg.regOk 16 = true ∧ cfg.certRow 16 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem ok17 : cfg.regOk 17 = true ∧ cfg.certRow 17 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem ok18 : cfg.regOk 18 = true ∧ cfg.certRow 18 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem ok19 : cfg.regOk 19 = true ∧ cfg.certRow 19 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem ok20 : cfg.regOk 20 = true ∧ cfg.certRow 20 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem ok21 : cfg.regOk 21 = true ∧ cfg.certRow 21 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem ok22 : cfg.regOk 22 = true ∧ cfg.certRow 22 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem ok23 : cfg.regOk 23 = true ∧ cfg.certRow 23 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem ok24 : cfg.regOk 24 = true ∧ cfg.certRow 24 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem ok25 : cfg.regOk 25 = true ∧ cfg.certRow 25 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem ok26 : cfg.regOk 26 = true ∧ cfg.certRow 26 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem ok27 : cfg.regOk 27 = true ∧ cfg.certRow 27 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem ok28 : cfg.regOk 28 = true ∧ cfg.certRow 28 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem ok29 : cfg.regOk 29 = true ∧ cfg.certRow 29 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem ok30 : cfg.regOk 30 = true ∧ cfg.certRow 30 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem ok31 : cfg.regOk 31 = true ∧ cfg.certRow 31 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem ok32 : cfg.regOk 32 = true ∧ cfg.certRow 32 = true := by decide +kernel

theorem hc : cfg.check = true := by
  have e : cfg.regs.length = 33 := by decide +kernel
  refine GalCert.Cfg.check_of_parts cfg hh (fun r hr => ?_) (fun r hr => ?_) <;> rw [e] at hr <;> interval_cases r
  exacts [ok0.1, ok1.1, ok2.1, ok3.1, ok4.1, ok5.1, ok6.1, ok7.1, ok8.1, ok9.1, ok10.1, ok11.1, ok12.1, ok13.1, ok14.1, ok15.1, ok16.1, ok17.1, ok18.1, ok19.1, ok20.1, ok21.1, ok22.1, ok23.1, ok24.1, ok25.1, ok26.1, ok27.1, ok28.1, ok29.1, ok30.1, ok31.1, ok32.1, ok0.2, ok1.2, ok2.2, ok3.2, ok4.2, ok5.2, ok6.2, ok7.2, ok8.2, ok9.2, ok10.2, ok11.2, ok12.2, ok13.2, ok14.2, ok15.2, ok16.2, ok17.2, ok18.2, ok19.2, ok20.2, ok21.2, ok22.2, ok23.2, ok24.2, ok25.2, ok26.2, ok27.2, ok28.2, ok29.2, ok30.2, ok31.2, ok32.2]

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
set_option maxHeartbeats 0 in
theorem hA0 : (List.range' 0 4).map cfg.Af = [1,6,12,18] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA1 : (List.range' 4 4).map cfg.Af = [22,28,34,38] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA2 : (List.range' 8 4).map cfg.Af = [44,50,56,62] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA3 : (List.range' 12 4).map cfg.Af = [68,74,78,84] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA4 : (List.range' 16 4).map cfg.Af = [90,94,100,106] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA5 : (List.range' 20 4).map cfg.Af = [112,118,124,130] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA6 : (List.range' 24 4).map cfg.Af = [134,140,146,150] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA7 : (List.range' 28 4).map cfg.Af = [156,162,168,174] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA8 : (List.range' 32 4).map cfg.Af = [180,186,190,196] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA9 : (List.range' 36 4).map cfg.Af = [202,206,212,218] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA10 : (List.range' 40 4).map cfg.Af = [224,230,236,242] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA11 : (List.range' 44 4).map cfg.Af = [246,252,258,262] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA12 : (List.range' 48 4).map cfg.Af = [268,274,280,286] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA13 : (List.range' 52 4).map cfg.Af = [292,298,302,308] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA14 : (List.range' 56 4).map cfg.Af = [314,318,324,330] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA15 : (List.range' 60 4).map cfg.Af = [336,342,348,354] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA16 : (List.range' 64 4).map cfg.Af = [358,364,370,374] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA17 : (List.range' 68 4).map cfg.Af = [380,386,392,398] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA18 : (List.range' 72 4).map cfg.Af = [404,410,414,420] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA19 : (List.range' 76 4).map cfg.Af = [426,430,436,442] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA20 : (List.range' 80 4).map cfg.Af = [448,454,460,466] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA21 : (List.range' 84 4).map cfg.Af = [470,476,482,486] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA22 : (List.range' 88 4).map cfg.Af = [492,498,504,510] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA23 : (List.range' 92 4).map cfg.Af = [516,522,526,532] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA24 : (List.range' 96 4).map cfg.Af = [538,542,548,554] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA25 : (List.range' 100 4).map cfg.Af = [560,566,572,578] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA26 : (List.range' 104 3).map cfg.Af = [582,588,594] := by decide +kernel

set_option maxRecDepth 100000 in
theorem hAv : (List.range 107).map cfg.Af = Avals := by
  rw [List.range_eq_range']
  exact GalCert.Cfg.rmap_app cfg.Af 0 4 103 hA0 (GalCert.Cfg.rmap_app cfg.Af 4 4 99 hA1 (GalCert.Cfg.rmap_app cfg.Af 8 4 95 hA2 (GalCert.Cfg.rmap_app cfg.Af 12 4 91 hA3 (GalCert.Cfg.rmap_app cfg.Af 16 4 87 hA4 (GalCert.Cfg.rmap_app cfg.Af 20 4 83 hA5 (GalCert.Cfg.rmap_app cfg.Af 24 4 79 hA6 (GalCert.Cfg.rmap_app cfg.Af 28 4 75 hA7 (GalCert.Cfg.rmap_app cfg.Af 32 4 71 hA8 (GalCert.Cfg.rmap_app cfg.Af 36 4 67 hA9 (GalCert.Cfg.rmap_app cfg.Af 40 4 63 hA10 (GalCert.Cfg.rmap_app cfg.Af 44 4 59 hA11 (GalCert.Cfg.rmap_app cfg.Af 48 4 55 hA12 (GalCert.Cfg.rmap_app cfg.Af 52 4 51 hA13 (GalCert.Cfg.rmap_app cfg.Af 56 4 47 hA14 (GalCert.Cfg.rmap_app cfg.Af 60 4 43 hA15 (GalCert.Cfg.rmap_app cfg.Af 64 4 39 hA16 (GalCert.Cfg.rmap_app cfg.Af 68 4 35 hA17 (GalCert.Cfg.rmap_app cfg.Af 72 4 31 hA18 (GalCert.Cfg.rmap_app cfg.Af 76 4 27 hA19 (GalCert.Cfg.rmap_app cfg.Af 80 4 23 hA20 (GalCert.Cfg.rmap_app cfg.Af 84 4 19 hA21 (GalCert.Cfg.rmap_app cfg.Af 88 4 15 hA22 (GalCert.Cfg.rmap_app cfg.Af 92 4 11 hA23 (GalCert.Cfg.rmap_app cfg.Af 96 4 7 hA24 (GalCert.Cfg.rmap_app cfg.Af 100 4 3 hA25 (hA26))))))))))))))))))))))))))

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
    rw [show k + 11 - 1 = k + 10 by omega,
      show k + 11 - 2 = k + 9 by omega,
      show k + 11 - 3 = k + 8 by omega,
      show k + 11 - 4 = k + 7 by omega,
      show k + 11 - 5 = k + 6 by omega,
      show k + 11 - 6 = k + 5 by omega,
      show k + 11 - 7 = k + 4 by omega,
      show k + 11 - 8 = k + 3 by omega,
      show k + 11 - 9 = k + 2 by omega,
      show k + 11 - 10 = k + 1 by omega,
      P315732.ha (k + 11) (by omega),
      P315732.ha (k + 10) (by omega),
      P315732.ha (k + 9) (by omega),
      P315732.ha (k + 8) (by omega),
      P315732.ha (k + 7) (by omega),
      P315732.ha (k + 6) (by omega),
      P315732.ha (k + 5) (by omega),
      P315732.ha (k + 4) (by omega),
      P315732.ha (k + 3) (by omega),
      P315732.ha (k + 2) (by omega),
      P315732.ha (k + 1) (by omega)]
    linarith
  · have hD : ((X - 1)^2*(X^4 - X^3 + X^2 - X + 1)*(X^4 + X^3 + X^2 + X + 1) : PowerSeries ℤ) = GalCert.polyOf [1, -2, 2, -2, 2, -2, 2, -2, 2, -2, 1] := by
      simp only [GalCert.polyOf, map_neg, map_one, map_zero, map_ofNat, map_intCast]; ring
    have hP : (X^10 + 4*X^9 + 2*X^8 + 4*X^7 + 6*X^5 + 4*X^3 + 2*X^2 + 4*X + 1 : PowerSeries ℤ) = GalCert.polyOf [1, 4, 2, 4, 0, 6, 0, 4, 2, 4, 1] := by
      simp only [GalCert.polyOf, map_neg, map_one, map_zero, map_ofNat, map_intCast]; ring
    rw [hD, hP]
    exact GalCert.Cfg.gf_from P315732.hc P315732.hV a P315732.ha _ _ 11 (by decide) (by decide) P315732.hgfw P315732.hsmall
