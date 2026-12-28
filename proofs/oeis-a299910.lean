import OMAStatements.S_oeis_a299910
import Mathlib

/-!
Proof of the conjectured recurrence and generating function for A299910.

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


namespace P299910
open OMA.S_oeis_a299910

/- Vertices with the same displacement use the same rule after translating
the target vertex index. These maps take the block offsets first and the index last. -/
/-- The six affine coefficients of a transition, in 2-bit fields. -/
def stepTo (r b coef : ℕ) : GalCert.Rule :=
  .f ⟨r, b, coef % 4, (coef >>> 2) % 4, (coef >>> 4) % 4, (coef >>> 6) % 4, (coef >>> 8) % 4, (coef >>> 10) % 4, 0⟩

set_option maxHeartbeats 4000000 in
/-- The low 5 bits select a transition pattern. The remaining 6-bit slots
give region numbers and tile indices. Each tile contains 13 vertices. -/
def moveAt (code i : ℕ) : List GalCert.Rule :=
  let p0 := (code >>> 5) % 64
  let v0 := p0 * 13 + i
  let p1 := (code >>> 11) % 64
  let v1 := p1 * 13 + i
  let p2 := (code >>> 17) % 64
  let v2 := p2 * 13 + i
  let p3 := (code >>> 23) % 64
  let v3 := p3 * 13 + i
  match code % 32 with
  | 0 => [stepTo p0 v1 0]
  | 1 => [stepTo p0 v1 0, stepTo p0 v1 17]
  | 2 => [.s v0 0, .s v0 0]
  | 3 => [.s v0 0, .s v0 0, .s v0 0, .s v0 0]
  | 4 => [.s v0 0]
  | 5 => [stepTo p0 v1 0, stepTo p2 v1 1]
  | 6 => [stepTo p0 v1 16, .s v1 0, stepTo p0 v1 36, .s v1 0]
  | 7 => [stepTo p0 v1 16, stepTo p0 v1 33]
  | 8 => [stepTo p0 v1 0, stepTo p0 v1 17, .s v1 0, .s v1 0]
  | 9 => [stepTo p0 v1 0, stepTo p0 v1 1088]
  | 10 => [stepTo p0 v1 0, stepTo p2 v1 64]
  | 11 => [stepTo p0 v1 16, stepTo p0 v1 33, .s v1 0, .s v1 0]
  | 12 => [stepTo p0 v1 0, .s v1 0, stepTo p0 v1 20, .s v1 0]
  | 13 => [stepTo p0 v1 0, .s v1 0]
  | 14 => [stepTo p0 v1 0, stepTo p2 v3 64]
  | 15 => [stepTo p0 v1 16, stepTo p0 v1 33, .s v2 0, .s v2 0]
  | 16 => [stepTo p0 v1 1024, stepTo p0 v1 2112]
  | 17 => [stepTo p0 v1 0, stepTo p2 v3 1]
  | 18 => [stepTo p0 v1 0, .s v2 0, stepTo p0 v1 20, .s v2 0]
  | 19 => [stepTo p0 v1 0, stepTo p2 v1 1, .s v1 0, .s v1 0]
  | 20 => [stepTo p0 v1 0, .s v2 0, stepTo p3 v1 4, .s v2 0]
  | 21 => [stepTo p0 v1 0, .s v1 0, stepTo p2 v1 4, .s v1 0]
  | 22 => [stepTo p0 v1 0, .s v2 0]
  | 23 => [stepTo p0 v1 0, stepTo p0 v1 17, .s v2 0, .s v2 0]
  | 24 => [stepTo p0 v1 16, .s v2 0, stepTo p0 v1 36, .s v2 0]
  | _ => []

def changeEdge (e : ℕ) : GalCert.Rule → GalCert.Rule
  | .s b _ => .s b e
  | .f t => .f { t with e := e }

/-- Subtracting a common distance offset leaves just 27 distinct tile profiles.
Each 9-bit entry gives a relative distance in 3 bits, the outgoing edge
leading back in 3 bits and its reverse edge in 3 bits. Index 7 selects an explicit predecessor for a boundary case. -/
def tileAt (x y : ℤ) (d0 d1 d2 d3 d4 d5 d6 : ℕ) (offset profile : ℕ)
    (other : List (List GalCert.Rule) := []) : List (GalCert.Base 13) :=
  let patterns : List ℕ := [41955692060047861720929808413103129, 44947358753456055680546376980109844, 42326479865676793807361813265068064, 70908207983230428986117106309274132, 70908267404352314686022248968325196, 41955692060047861720929807473579033, 42651692906119842881270449386631233, 89086999739505022241499418091159617, 89381729743778466268512828606722113, 94278662770327270583383829283963458, 44551216623150785217774520218949146, 42326479865676793807361813265039392, 89056576125099544736185104499572801, 94278672673318679820344696905500235, 70908843046508361318096339798596116, 44551216623150859004750815063447571, 42087527725115911684563990862938136, 96544598080123150605508405174568523, 41955692060274536325135922905792536, 89382364981103937693135682484383809, 94279296598045310124290130957402690, 94273602032232140675070576367863371, 44551939524523140173641469731280410, 42087527724889237512703439664584210, 89057211362425016160807958377234497, 94279306501036719361250998578939467, 44551939524523213960617764575778835]
  let word := patterns.getD profile 0
  (List.finRange 13).map fun i =>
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
    let bits := word >>> (9 * i.val)
    let k := (bits >>> 3) % 8
    let e := (bits >>> 6) % 8
    let pred := if k = 7 then other.getD e [] else (edges.getD k []).map (changeEdge e)
    ⟨x, y, i, offset + bits % 8, edges, pred⟩

set_option maxRecDepth 100000 in
def regsData : List (GalCert.Region 13) := [
  ⟨0, 0, 0, 0, 0, [(1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0)], 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    tileAt 0 0 2144 2784 2272 4 608 352 480 0 23 [[.f ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩]]⟩,
  ⟨0, 0, 0, 0, 0, [(1, -2, 0), (-1, 2, 0), (-2, -1, 1), (2, 1, -5)], 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    tileAt (-2) (-1) 800 1824 96 4 736 2144 2784 7 0⟩,
  ⟨1, -2, -1, 0, 0, [(1, -2, 0), (-1, 2, 0), (-2, -1, 10)], -2, -1, 10, 5, 0, 0, 0, 0, 7, 0, 0, 0,
    tileAt (-4) (-2) 833 1889 3672933 2 7868234 3408677 7735077 14 0⟩,
  ⟨0, 0, 0, 0, 0, [(1, -1, 0), (-1, 1, 0), (-1, -1, 1), (1, 1, -4)], 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    tileAt (-2) (-2) 2176 800 2976 4 32 160 36 8 5 ++
    tileAt (-1) (-1) 4 32 160 36 2784 2272 0 4 5⟩,
  ⟨1, -2, -2, 0, 0, [(1, -1, 0), (-1, 1, 0), (-1, -1, 6)], -1, -1, 6, 4, 0, 0, 0, 0, 8, 0, 0, 0,
    tileAt (-4) (-4) 34 865 2983 2 2913 929 34 16 5 ++
    tileAt (-3) (-3) 2 2913 929 34 3539749 2977 109 12 5⟩,
  ⟨0, 0, 0, 0, 0, [(2, -1, 0), (-2, 1, 0), (-1, -2, 1), (1, 2, -5)], 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    tileAt (-1) (-2) 2976 96 960 4 2144 224 2272 7 16⟩,
  ⟨1, -1, -2, 0, 0, [(2, -1, 0), (-2, 1, 0), (-1, -2, 10)], -1, -2, 10, 5, 0, 0, 0, 0, 7, 0, 0, 0,
    tileAt (-2) (-4) 2992 937 993 2 2985 4328453 4064197 14 16⟩,
  ⟨0, 0, 0, 0, 0, [(1, 0, 0), (-1, 0, 0), (0, -1, 1), (0, 1, -2)], 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    tileAt 0 (-2) 960 160 2304 4 36 3136 288 7 2 ++
    tileAt 0 (-1) 160 2144 4 36 0 288 352 3 11⟩,
  ⟨1, 0, -2, 0, 0, [(1, 0, 0), (-1, 0, 0), (0, -1, 3)], 0, -1, 3, 2, 0, 0, 0, 0, 8, 0, 0, 0,
    tileAt 0 (-4) 1025 3073 34 2 34 3143 1089 15 2 ++
    tileAt 0 (-3) 3073 4195269 2 34 237 1089 3137 11 2⟩,
  ⟨0, 0, 0, 0, 0, [(1, 1, 0), (-1, -1, 0), (1, -1, 1), (-1, 1, -2)], 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    tileAt 1 (-1) 224 2272 3136 4 352 1120 2400 5 6⟩,
  ⟨1, 1, -1, 0, 0, [(1, 1, 0), (-1, -1, 0), (1, -1, 4)], 1, -1, 4, 2, 0, 0, 0, 0, 7, 0, 0, 0,
    tileAt 2 (-2) 1097 3145 3152 2 4719717 1153 4981925 12 6⟩,
  ⟨0, 0, 0, 0, 0, [(0, 1, 0), (0, -1, 0), (1, 0, 1), (-1, 0, -2)], 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    tileAt 1 0 2272 0 288 4 480 36 416 2 24 ++
    tileAt 2 0 288 4 1120 36 416 384 1248 6 12⟩,
  ⟨1, 2, 0, 0, 0, [(0, 1, 0), (0, -1, 0), (1, 0, 3)], 1, 0, 3, 2, 0, 0, 0, 0, 8, 0, 0, 0,
    tileAt 3 0 13239409 2413 1185 2 1249 34 3297 10 12 ++
    tileAt 4 0 1185 2 3233 34 3297 2 1255 14 12⟩,
  ⟨0, 0, 0, 0, 0, [(-1, 2, 0), (1, -2, 0), (2, 1, 1), (-2, -1, -5)], 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    tileAt 2 1 352 480 2400 4 2528 1248 1280 5 7⟩,
  ⟨1, 2, 1, 0, 0, [(-1, 2, 0), (1, -2, 0), (2, 1, 10)], 2, 1, 10, 5, 0, 0, 0, 0, 7, 0, 0, 0,
    tileAt 4 2 1257 5375237 3305 2 5637445 1264 1313 12 7⟩,
  ⟨0, 0, 0, 0, 0, [(-1, 1, 0), (1, -1, 0), (1, 1, 1), (-1, -1, -4)], 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    tileAt 1 1 0 608 352 4 544 416 36 1 25 ++
    tileAt 2 2 4 544 416 36 1408 1280 512 5 13⟩,
  ⟨1, 2, 2, 0, 0, [(-1, 1, 0), (1, -1, 0), (1, 1, 6)], 1, 1, 6, 4, 0, 0, 0, 0, 8, 0, 0, 0,
    tileAt 3 3 2541 1409 13894929 2 3457 1345 34 9 13 ++
    tileAt 4 4 2 3457 1345 34 1415 3393 2 13 13⟩,
  ⟨0, 0, 0, 0, 0, [(-2, 1, 0), (2, -1, 0), (1, 2, 1), (-1, -2, -5)], 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    tileAt 1 2 608 2656 480 4 1440 2528 1408 5 17⟩,
  ⟨1, 1, 2, 0, 0, [(-2, 1, 0), (2, -1, 0), (1, 2, 10)], 1, 2, 10, 5, 0, 0, 0, 0, 7, 0, 0, 0,
    tileAt 2 4 6030757 6292965 1417 2 1473 3465 1424 12 17⟩,
  ⟨0, 0, 0, 0, 0, [(-1, 0, 0), (1, 0, 0), (0, 1, 1), (0, -1, -2)], 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    tileAt 0 1 2784 672 0 4 36 480 544 1 14 ++
    tileAt 0 2 672 1568 4 36 640 544 1440 5 3⟩,
  ⟨1, 0, 2, 0, 0, [(-1, 0, 0), (1, 0, 0), (0, 1, 3)], 0, 1, 3, 2, 0, 0, 0, 0, 8, 0, 0, 0,
    tileAt 0 3 14943793 1601 2669 2 34 14550449 1505 9 3 ++
    tileAt 0 4 1601 3649 2 34 2 1505 3553 13 3⟩,
  ⟨0, 0, 0, 0, 0, [(-1, -1, 0), (1, 1, 0), (-1, 1, 1), (1, -1, -2)], 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    tileAt (-1) 1 736 1696 2784 4 1568 608 2656 5 1⟩,
  ⟨1, -1, 1, 0, 0, [(-1, -1, 0), (1, 1, 0), (-1, 1, 4)], -1, 1, 4, 2, 0, 0, 0, 0, 7, 0, 0, 0,
    tileAt (-2) 2 7343845 1729 7079589 2 1633 6686245 6817354 12 1⟩,
  ⟨0, 0, 0, 0, 0, [(0, -1, 0), (0, 1, 0), (-1, 0, 1), (1, 0, -2)], 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    tileAt (-2) 0 1824 2816 32 4 1696 36 672 7 15 ++
    tileAt (-1) 0 32 4 2144 36 672 0 608 3 26⟩,
  ⟨1, -2, 0, 0, 0, [(0, -1, 0), (0, 1, 0), (-1, 0, 3)], -1, 0, 3, 2, 0, 0, 0, 0, 8, 0, 0, 0,
    tileAt (-4) 0 1857 34 3905 2 1761 34 3809 15 15 ++
    tileAt (-3) 0 3905 2 7604005 34 3809 749 7210661 11 15⟩,
  ⟨0, 0, 0, 0, 0, [(-2, 2, 1), (1, -2, 1), (2, -2, -2), (-1, 2, -1)], 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    tileAt (-3) (-2) 2912 64 2176 4 1824 96 32 11 0⟩,
  ⟨1, -2, -1, 0, 0, [(-2, 2, 3), (1, -2, 1), (-1, 2, -1)], -2, 2, 3, 2, 0, 0, 0, 0, 7, 0, 0, 0,
    tileAt (-5) (-3) 2945 71 3670885 2 1889 3672933 65 18 0⟩,
  ⟨1, -2, -2, 0, 0, [(1, -2, 2), (-2, 2, 1), (2, -2, -2)], 1, -2, 2, 2, 0, 0, 0, 0, 8, 0, 0, 0,
    tileAt (-5) (-4) 34 2953 2183 2 3670858 129 34 19 0 ++
    tileAt (-4) (-3) 2 3670858 129 34 12058702 2177 813 15 0⟩,
  ⟨2, -2, -1, -2, -2, [(-2, 2, 3), (1, -2, 2)], -2, 2, 3, 2, 1, -2, 2, 2, 7, 8, 8, 7,
    tileAt (-7) (-5) 35 35 870 3 843 2918 35 26 0 ++
    tileAt (-6) (-4) 3 843 2918 35 131151 876 840 22 0⟩,
  ⟨2, -2, -2, -1, -2, [(-2, 1, 1), (2, -2, 1)], -2, 1, 1, 2, 2, -2, 1, 2, 8, 7, 7, 8,
    tileAt (-3) (-4) 35 136 35 3 2184 204 35 15 18 ++
    tileAt (-2) (-3) 3 2184 204 35 524403 260178900 786613 11 18⟩,
  ⟨0, 0, 0, 0, 0, [(-2, 0, 1), (2, -1, 1), (2, 0, -2), (-2, 1, -1)], 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    tileAt (-1) (-3) 192 2976 3072 4 160 2304 224 10 11⟩,
  ⟨1, -1, -2, 0, 0, [(-2, 0, 3), (2, -1, 1), (-2, 1, -1)], -2, 0, 3, 2, 0, 0, 0, 0, 7, 0, 0, 0,
    tileAt (-2) (-5) 199 2992 3105 2 193 4326405 4328453 17 11⟩,
  ⟨1, 0, -2, 0, 0, [(2, -1, 2), (-2, 0, 1), (2, 0, -2)], 2, -1, 2, 2, 0, 0, 0, 0, 8, 0, 0, 0,
    tileAt (-1) (-5) 3113 4326378 34 2 34 2311 257 18 2 ++
    tileAt (-1) (-4) 4326378 12714190 2 34 973 257 2305 14 2⟩,
  ⟨2, -1, -2, 0, -2, [(-2, 0, 3), (2, -1, 2)], -2, 0, 3, 2, 2, -1, 2, 2, 7, 8, 8, 7,
    tileAt (-2) (-7) 35 1003 35 3 35 1030 3078 25 2 ++
    tileAt (-2) (-6) 1003 131279 3 35 1000 3078 1036 21 2⟩,
  ⟨2, 0, -2, 1, -1, [(-1, -1, 1), (2, 0, 1)], -1, -1, 1, 2, 2, 0, 1, 2, 8, 7, 7, 8,
    tileAt 1 (-3) 264 2312 35 3 35 35 332 13 6 ++
    tileAt 1 (-2) 2312 1048819 3 35 1311029 332 302122100 9 6⟩,
  ⟨0, 0, 0, 0, 0, [(0, -2, 1), (1, 1, 1), (0, 2, -2), (-1, -1, -1)], 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    tileAt 2 (-1) 3136 288 320 4 2400 1184 384 8 19⟩,
  ⟨1, 1, -1, 0, 0, [(0, -2, 3), (1, 1, 1), (-1, -1, -1)], 0, -2, 3, 2, 0, 0, 0, 0, 7, 0, 0, 0,
    tileAt 3 (-2) 3152 321 327 2 4981925 1217 4983973 15 19⟩,
  ⟨1, 2, 0, 0, 0, [(1, 1, 2), (0, -2, 1), (0, 2, -2)], 1, 1, 2, 2, 0, 0, 0, 0, 8, 0, 0, 0,
    tileAt 3 (-1) 4981066 132214 13370510 2 385 34 2433 12 8 ++
    tileAt 4 (-1) 13370510 2 1225 34 2433 2 391 16 8⟩,
  ⟨2, 1, -1, 2, 0, [(0, -2, 3), (1, 1, 2)], 0, -2, 3, 2, 1, 1, 2, 2, 7, 8, 8, 7,
    tileAt 4 (-2) 331 132247 132239 3 3244 35 1190 19 8 ++
    tileAt 5 (-2) 132239 3 3 35 1190 3 3238 23 8⟩,
  ⟨2, 2, 0, 2, 1, [(1, -2, 1), (0, 2, 1)], 1, -2, 1, 2, 0, 2, 1, 2, 8, 7, 7, 8,
    tileAt 3 1 1575283 117572020 392 3 5375253 35 131538 9 7 ++
    tileAt 4 1 392 3 2440 35 131538 3 3 13 7⟩,
  ⟨0, 0, 0, 0, 0, [(2, -2, 1), (-1, 2, 1), (-2, 2, -2), (1, -2, -1)], 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    tileAt 3 2 416 2528 1248 4 512 448 1344 8 20⟩,
  ⟨1, 2, 1, 0, 0, [(2, -2, 3), (-1, 2, 1), (1, -2, -1)], 2, -2, 3, 2, 0, 0, 0, 0, 7, 0, 0, 0,
    tileAt 5 3 449 5637445 1264 2 5639493 455 1377 15 20⟩,
  ⟨1, 2, 2, 0, 0, [(-1, 2, 2), (2, -2, 1), (-2, 2, -2)], -1, 2, 2, 2, 0, 0, 0, 0, 8, 0, 0, 0,
    tileAt 4 3 132374 513 5636554 2 2561 14026030 34 12 9 ++
    tileAt 5 4 2 2561 14026030 34 519 1385 2 16 9⟩,
  ⟨2, 2, 1, 2, 2, [(2, -2, 3), (-1, 2, 2)], 2, -2, 3, 2, -1, 2, 2, 2, 7, 8, 8, 7,
    tileAt 6 4 132407 3404 459 3 1350 132399 35 19 9 ++
    tileAt 7 5 3 1350 132399 35 3398 3 3 23 9⟩,
  ⟨2, 2, 2, 1, 2, [(2, -1, 1), (-2, 2, 1)], 2, -1, 1, 2, -2, 2, 1, 2, 8, 7, 7, 8,
    tileAt 2 3 151126580 6030773 2099699 3 131666 520 35 8 21 ++
    tileAt 3 4 3 131666 520 35 3 2568 3 12 21⟩,
  ⟨0, 0, 0, 0, 0, [(2, 0, 1), (-2, 1, 1), (-2, 0, -2), (2, -1, -1)], 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    tileAt 1 3 2656 640 544 4 1504 1408 576 8 4⟩,
  ⟨1, 1, 2, 0, 0, [(2, 0, 3), (-2, 1, 1), (2, -1, -1)], 2, 0, 3, 2, 0, 0, 0, 0, 7, 0, 0, 0,
    tileAt 2 5 6292965 6295013 577 2 1537 1424 583 15 4⟩,
  ⟨1, 0, 2, 0, 0, [(-2, 1, 2), (2, 0, 1), (-2, 0, -2)], -2, 1, 2, 2, 0, 0, 0, 0, 8, 0, 0, 0,
    tileAt 1 4 641 2689 132534 2 34 6292042 14681550 12 4 ++
    tileAt 1 5 2689 647 2 34 2 14681550 1545 16 4⟩,
  ⟨2, 1, 2, 0, 2, [(2, 0, 3), (-2, 1, 2)], 2, 0, 3, 2, -2, 1, 2, 2, 7, 8, 8, 7,
    tileAt 2 6 3564 1510 132567 3 35 587 132559 19 4 ++
    tileAt 2 7 1510 3558 3 35 3 132559 3 23 4⟩,
  ⟨0, 0, 0, 0, 0, [(1, 1, 1), (-2, 0, 1), (-1, -1, -1), (2, 0, -2)], 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    tileAt (-1) 2 1696 704 672 4 1600 2656 640 8 14⟩,
  ⟨1, 0, 2, 0, 0, [(1, 1, 2), (-2, 0, 1), (2, 0, -2)], 1, 1, 2, 2, 0, 0, 0, 0, 8, 0, 0, 0,
    tileAt (-1) 3 6816453 15206001 132662 2 34 641 2689 12 3 ++
    tileAt (-1) 4 15206001 1665 2 34 2 2689 647 16 3⟩,
  ⟨1, -1, 1, 0, 0, [(-2, 0, 3), (1, 1, 1), (-1, -1, -1)], -2, 0, 3, 2, 0, 0, 0, 0, 7, 0, 0, 0,
    tileAt (-2) 3 1729 711 705 2 1673 6817354 6819402 15 14⟩,
  ⟨2, 0, 2, -1, 1, [(1, 1, 2), (-2, 0, 3)], 1, 1, 2, 2, -2, 0, 3, 2, 8, 7, 7, 8,
    tileAt (-2) 4 710 132728 132722 3 35 3656 1611 19 3 ++
    tileAt (-2) 5 132728 3 3 35 3 1611 3659 23 3⟩,
  ⟨0, 0, 0, 0, 0, [(0, 2, 1), (-1, -1, 1), (0, -2, -2), (1, 1, -1)], 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    tileAt (-2) 1 2816 3808 736 4 704 672 1568 9 1⟩,
  ⟨1, -1, 1, 0, 0, [(0, 2, 3), (-1, -1, 1), (1, 1, -1)], 0, 2, 3, 2, 0, 0, 0, 0, 7, 0, 0, 0,
    tileAt (-3) 2 7341797 3841 7343845 2 711 705 1633 16 1⟩,
  ⟨1, -2, 0, 0, 0, [(-1, -1, 2), (0, 2, 1), (0, -2, -2)], -1, -1, 2, 2, 0, 0, 0, 0, 8, 0, 0, 0,
    tileAt (-4) 1 2823 34 769 2 3849 34 7341770 17 1 ++
    tileAt (-3) 1 769 2 2817 34 7341770 1709 15729358 13 1⟩,
  ⟨2, -1, 1, -2, 0, [(0, 2, 3), (-1, -1, 2)], 0, 2, 3, 2, -1, -1, 2, 2, 7, 8, 8, 7,
    tileAt (-5) 2 1766 35 3814 3 35 35 1739 24 1 ++
    tileAt (-4) 2 3814 3 1772 35 1739 1736 131791 20 1⟩,
  ⟨0, 0, 0, 0, 0, [(-1, 2, 1), (0, -2, 1), (1, -2, -1), (0, 2, -2)], 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    tileAt (-3) (-1) 64 3904 800 4 2816 32 736 10 22⟩,
  ⟨1, -2, 0, 0, 0, [(-1, 2, 2), (0, -2, 1), (0, 2, -2)], -1, 2, 2, 2, 0, 0, 0, 0, 8, 0, 0, 0,
    tileAt (-5) (-1) 3969 34 7866213 2 2823 34 769 18 10 ++
    tileAt (-4) (-1) 7866213 2 16253009 34 769 1837 2817 14 10⟩,
  ⟨1, -2, -1, 0, 0, [(0, -2, 3), (-1, 2, 1), (1, -2, -1)], 0, -2, 3, 2, 0, 0, 0, 0, 7, 0, 0, 0,
    tileAt (-5) (-2) 71 3977 833 2 7866186 65 7868234 17 22⟩,
  ⟨2, -2, 0, -2, -1, [(-1, 2, 2), (0, -2, 3)], -1, 2, 2, 2, 0, -2, 3, 2, 8, 7, 7, 8,
    tileAt (-7) (-2) 35 35 1894 3 1867 35 3915 25 10 ++
    tileAt (-6) (-2) 1894 3 131160 35 3915 1900 1864 21 10⟩]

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
  let choices : List (List (Bool × ℕ × ℕ)) := [gap 1 0, gap 0 0, wedge 0 1 0 2 2, gap 0 2, gap 0 1, wedge 0 1 1 3 4 2, gap 1 1, wedge 0 1 0 3 2 2, wedge 0 1 0 2 3 2, wedge 0 1 1 3 2 2, wedge 0 1 1 4 3 2, wedge 0 1 0 3 4 2, wedge 0 1 1 2 3 2, wedge 0 1 0 1 2, wedge 0 1 0 4 3 2, wedge 0 1 0, gap 0 0 1 2, gap 0 2 1 2, wedge 0 1 1, gap 0 1 1 2, wedge 0 1 1 2 2, wedge 0 1 1 1 2 2, gap 1 0 1 2, gap 1 2 1 2, gap 1 2, gap 1 1 1 2, gap 2 2, wedge 0 1 0 2, wedge 0 1 0 1 2 2, wedge 0 1 0 2 1 2, wedge 0 1 1 2 1 2, wedge 0 1 1 1 2, wedge 0 2 1, wedge 0 1 1 2, gap 2 3, wedge 0 2 1 1 1 2, gap 2 2 1 2, wedge 0 2 2, gap 0 3, wedge 0 2 2 1 1 2, gap 2 0, wedge 0 2 1 3 1 2, wedge 0 2 1 4 3 5, wedge 0 2 1 3 1 5, wedge 0 2 1 1 2, wedge 0 2 1 2, wedge 0 2 2 3 1 2, wedge 0 2 1 1 3 2, wedge 0 2 2 1 2, wedge 0 2 2 2, wedge 0 2 0, wedge 0 2 2 2 1 5, wedge 0 2 2 1 2 5, gap 2 1, wedge 0 2 0 1 1 2, wedge 0 2 2 1 3 5, wedge 0 2 2 3 4 5, wedge 0 2 1 1 3 5, wedge 0 2 1 2 1 5, wedge 0 2 0 3 1 2, wedge 0 2 2 1 3 2, wedge 0 2 0 4 3 5, wedge 0 2 0 3 1 5, wedge 0 2 2 3 1 5, wedge 0 2 1 1 2 5, wedge 0 2 0 1 2, wedge 0 2 0 2, wedge 1 2 0 1 3 2, wedge 0 2 0 1 3 2, wedge 1 2 0, wedge 1 2 0 1 2, gap 3 0, wedge 1 2 0 2, gap 0 3 1 2, wedge 0 2 3 2 1 5, wedge 0 2 3 1 1 2, wedge 0 2 3 1 2 5, gap 3 2, gap 1 3 1 2, gap 3 2 1 2, wedge 0 2 3 1 2]
  let rows : List ℕ := [0, 51, 4403, 677031, 71980199, 11633595700, 1179864700212, 199466938996250, 19339765355320858, 2541927363603306275, 316136576616665683747, 38074297846966405306421, 5176009031209140397807669, 1130715695953064901998972234, 85310638367358923595139419466, 13095612026642474999653281488331, 1392299465074956063828066368937419, 225026467708863736027153986623594188, 22821902396052433575391874011389451980, 3858251723392559921073523997915462262946, 374085466933373608169225096883679276327074, 49168025943119688839563866895855105170530742, 6114970719943449183337279237056209434797203894, 736464027694325959419466513977942738556284970024, 100118575366195724397270035138685188075159697893416, 7919238883044751292913316813601486624647968893010703, 151589987924366249607907345699102125639317115755397903, 20221097791745866492647923293057005181736639966572773903, 2501184312681054983090430255655003689791421564519394149135, 4707833089282986966533692513649739348493744345128710112797, 1330041256051511794421635726680932722220383865849652405420688, 4937843713212935038714508382751649867961271348612014705293214352, 694418516461713450843227180325099834598391334546721710933079655702, 85939767845255877280539825098257824422086359118196686798223050883728, 161759783063511045632161247090473725823623927916678599483335611942169, 45699869253590082382064848471168027017666512243635176438091280818521233, 169663018087978485722378624919791345546191313472517778945976367381550875793, 23860038543518890838140581562207139385049685361121903014731998866577771660823, 2952867938569650961786782496346461441603930743172041456902010454733706735273105, 5558023824526676940124260663708613768792622363940353217768494774859304569733710, 1570235551005162675211243695449011261530657512595805445307855635611057563637907474, 5829576912228192375433596964166005731188751174669014369200745048253983670939512995858, 819824681805704871264062397428139305895594905929839312254481646603388262170184514551954, 101459769804508703192073412218915617386224243513833603372223852031252791374227748121739282, 190972244453847361099128397543492098346764829685887624594175423165815912331432985945572382, 53952882708669708937537292507553750988238393971069142074882267902917416982958367474752603539, 200302737500293989933470822245903064494991787364907266324610033001235668538281960918925132875155, 28168961574472869186456305416457702681136397714557123000992807959110658015898945806328775288522521, 3486131145360425548458608895290954954096108772273422227819896513998863828142543659598393051013367187, 6561756354983934381462605593488692438315552616960797292779704771983534964182688128213385677346408214, 53760435568622284987756987833228989098493867423836094146543831673516961565780773087710212939513615058710, 7561522616754459585873723679257546257617421428742691023045495702479226185520465392625226785292504510154128, 935801195759517799022202682271084700737898041997410300441109291987034935276705449613290894950797800011695894, 1761408790887308990199474868084627573165309564611665017439597586040218450692236473997854179643489809103700937, 14431207037353318661143168261541771323769358890057328950643035326679911561806222890655769310519781793384710128585, 2029780771685630243764137491860678537201892982576259800114146421009139802632816337958264369911482954010998060745806, 251202220709052158296940023806677079778707107208107279837121013487393156204856523870656603144201856991935635195544521, 472824378511489854208000377927247293111000530799689811874291707531269538481870069011187335080010505400818723022979223, 3873847641508874374338086758276290440695209797488381824932854629099188866050507758500090650485963215831968753602546122903, 544865127026705417647989700305531244070208852516964059174578323128019525755480730626235891912196589528525911496725417164817, 67431582664246865967469699506100922352937969566782819872013199359799604569457247460156212540108714326003724084991586243461271]
  rows.zipIdx.map fun p => (List.range p.2).map fun k =>
    choices.getD ((p.1 >>> (7 * k)) % 128) []

def cfg : GalCert.Cfg 13 := ⟨adj, (0, 0, 6), 56, regsData, certsData, 0, 6⟩

set_option maxRecDepth 100000 in
theorem hh : cfg.head = true := by decide +kernel

/- Each region satisfies the local conditions and is separated from every other region. -/
noncomputable def rowOK (r : ℕ) : Bool := cfg.regOk r && cfg.certRow r

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem part0 : (List.range' 0 8).all rowOK = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem part8 : (List.range' 8 7).all rowOK = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem part15 : (List.range' 15 7).all rowOK = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem part22 : (List.range' 22 6).all rowOK = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem part28 : (List.range' 28 2).all rowOK = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem part30 : (List.range' 30 4).all rowOK = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem part34 : (List.range' 34 4).all rowOK = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem part38 : (List.range' 38 2).all rowOK = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem part40 : (List.range' 40 4).all rowOK = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem part44 : (List.range' 44 4).all rowOK = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem part48 : (List.range' 48 4).all rowOK = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem part52 : (List.range' 52 4).all rowOK = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem part56 : (List.range' 56 4).all rowOK = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem part60 : (List.range' 60 1).all rowOK = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem hc : cfg.check = true := by
  have hs : List.range cfg.regs.length =
      (List.range' 0 8) ++ (List.range' 8 7) ++ (List.range' 15 7) ++ (List.range' 22 6) ++ (List.range' 28 2) ++ (List.range' 30 4) ++ (List.range' 34 4) ++ (List.range' 38 2) ++ (List.range' 40 4) ++ (List.range' 44 4) ++ (List.range' 48 4) ++ (List.range' 52 4) ++ (List.range' 56 4) ++ (List.range' 60 1) := by decide +kernel
  have h : (List.range cfg.regs.length).all rowOK = true := by
    rw [hs]
    simp only [List.all_append, part0, part8, part15, part22, part28, part30, part34, part38, part40, part44, part48, part52, part56, part60, Bool.and_true]
  have both (r : ℕ) (hr : r < cfg.regs.length) : cfg.regOk r = true ∧ cfg.certRow r = true :=
    by simpa only [rowOK, Bool.and_eq_true] using List.all_eq_true.1 h r (List.mem_range.mpr hr)
  exact GalCert.Cfg.check_of_parts cfg hh (fun r hr => (both r hr).1) (fun r hr => (both r hr).2)

set_option maxHeartbeats 0 in
theorem hV : cfg.vbound 126 = true := by decide +kernel

theorem hball : ∀ n, ball n = GalCert.ball cfg.adj cfg.x0 n
  | 0 => rfl
  | n + 1 => by rw [ball, GalCert.ball, hball n]; rfl

theorem ha (n : ℕ) (hn : 1 ≤ n) : a n = (cfg.A n : ℤ) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [a, hball, hball]
  exact GalCert.Cfg.card_step hc k

set_option maxRecDepth 100000 in
def Avals : List ℕ := [1,5,10,17,23,28,33,40,45,48,55,63,68,71,78,85,88,93,101,108,111,116,123,128,133,139,146,151,156,161,166,173,179,184,189,196,201,204,211,219,224,227,234,241,244,249,257,264,267,272,279,284,289,295,302,307,312,317,322,329,335,340,345,352,357,360,367,375,380,383,390,397,400,405,413,420,423,428,435,440,445,451,458,463,468,473,478,485,491,496,501,508,513,516,523,531,536,539,546,553,556,561,569,576,579,584,591,596,601,607,614,619,624,629,634,641,647,652,657,664,669,672,679,687,692,695,702,709,712,717,725,732,735,740,747,752,757,763,770,775,780,785,790,797,803,808,813,820,825,828,835,843,848,851,858,865,868,873,881,888,891,896,903,908,913,919,926,931,936,941,946,953,959,964,969,976,981,984,991,999,1004,1007,1014,1021,1024,1029,1037,1044,1047,1052,1059,1064,1069,1075,1082,1087,1092,1097,1102,1109,1115,1120,1125,1132,1137,1140,1147,1155,1160,1163,1170,1177,1180,1185,1193,1200,1203,1208,1215,1220,1225,1231,1238,1243,1248,1253,1258,1265,1271,1276,1281,1288,1293,1296,1303,1311,1316,1319,1326,1333,1336,1341,1349,1356,1359,1364,1371,1376,1381,1387]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem hA0 : (List.range' 0 4).map cfg.Af = [1, 5, 10, 17] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem hA4 : (List.range' 4 4).map cfg.Af = [23, 28, 33, 40] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem hA8 : (List.range' 8 4).map cfg.Af = [45, 48, 55, 63] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem hA12 : (List.range' 12 4).map cfg.Af = [68, 71, 78, 85] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem hA16 : (List.range' 16 4).map cfg.Af = [88, 93, 101, 108] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem hA20 : (List.range' 20 4).map cfg.Af = [111, 116, 123, 128] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem hA24 : (List.range' 24 4).map cfg.Af = [133, 139, 146, 151] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem hA28 : (List.range' 28 4).map cfg.Af = [156, 161, 166, 173] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem hA32 : (List.range' 32 4).map cfg.Af = [179, 184, 189, 196] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem hA36 : (List.range' 36 4).map cfg.Af = [201, 204, 211, 219] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem hA40 : (List.range' 40 4).map cfg.Af = [224, 227, 234, 241] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem hA44 : (List.range' 44 4).map cfg.Af = [244, 249, 257, 264] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem hA48 : (List.range' 48 4).map cfg.Af = [267, 272, 279, 284] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem hA52 : (List.range' 52 4).map cfg.Af = [289, 295, 302, 307] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem hA56 : (List.range' 56 4).map cfg.Af = [312, 317, 322, 329] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem hA60 : (List.range' 60 4).map cfg.Af = [335, 340, 345, 352] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem hA64 : (List.range' 64 4).map cfg.Af = [357, 360, 367, 375] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem hA68 : (List.range' 68 4).map cfg.Af = [380, 383, 390, 397] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem hA72 : (List.range' 72 4).map cfg.Af = [400, 405, 413, 420] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem hA76 : (List.range' 76 4).map cfg.Af = [423, 428, 435, 440] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem hA80 : (List.range' 80 4).map cfg.Af = [445, 451, 458, 463] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem hA84 : (List.range' 84 4).map cfg.Af = [468, 473, 478, 485] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem hA88 : (List.range' 88 4).map cfg.Af = [491, 496, 501, 508] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem hA92 : (List.range' 92 4).map cfg.Af = [513, 516, 523, 531] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem hA96 : (List.range' 96 4).map cfg.Af = [536, 539, 546, 553] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem hA100 : (List.range' 100 4).map cfg.Af = [556, 561, 569, 576] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem hA104 : (List.range' 104 4).map cfg.Af = [579, 584, 591, 596] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem hA108 : (List.range' 108 4).map cfg.Af = [601, 607, 614, 619] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem hA112 : (List.range' 112 4).map cfg.Af = [624, 629, 634, 641] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem hA116 : (List.range' 116 4).map cfg.Af = [647, 652, 657, 664] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem hA120 : (List.range' 120 4).map cfg.Af = [669, 672, 679, 687] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem hA124 : (List.range' 124 4).map cfg.Af = [692, 695, 702, 709] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem hA128 : (List.range' 128 4).map cfg.Af = [712, 717, 725, 732] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem hA132 : (List.range' 132 4).map cfg.Af = [735, 740, 747, 752] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem hA136 : (List.range' 136 4).map cfg.Af = [757, 763, 770, 775] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem hA140 : (List.range' 140 4).map cfg.Af = [780, 785, 790, 797] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem hA144 : (List.range' 144 4).map cfg.Af = [803, 808, 813, 820] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem hA148 : (List.range' 148 4).map cfg.Af = [825, 828, 835, 843] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem hA152 : (List.range' 152 4).map cfg.Af = [848, 851, 858, 865] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem hA156 : (List.range' 156 4).map cfg.Af = [868, 873, 881, 888] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem hA160 : (List.range' 160 4).map cfg.Af = [891, 896, 903, 908] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem hA164 : (List.range' 164 4).map cfg.Af = [913, 919, 926, 931] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem hA168 : (List.range' 168 4).map cfg.Af = [936, 941, 946, 953] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem hA172 : (List.range' 172 4).map cfg.Af = [959, 964, 969, 976] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem hA176 : (List.range' 176 4).map cfg.Af = [981, 984, 991, 999] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem hA180 : (List.range' 180 4).map cfg.Af = [1004, 1007, 1014, 1021] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem hA184 : (List.range' 184 4).map cfg.Af = [1024, 1029, 1037, 1044] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem hA188 : (List.range' 188 4).map cfg.Af = [1047, 1052, 1059, 1064] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem hA192 : (List.range' 192 4).map cfg.Af = [1069, 1075, 1082, 1087] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem hA196 : (List.range' 196 4).map cfg.Af = [1092, 1097, 1102, 1109] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem hA200 : (List.range' 200 4).map cfg.Af = [1115, 1120, 1125, 1132] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem hA204 : (List.range' 204 4).map cfg.Af = [1137, 1140, 1147, 1155] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem hA208 : (List.range' 208 4).map cfg.Af = [1160, 1163, 1170, 1177] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem hA212 : (List.range' 212 4).map cfg.Af = [1180, 1185, 1193, 1200] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem hA216 : (List.range' 216 4).map cfg.Af = [1203, 1208, 1215, 1220] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem hA220 : (List.range' 220 4).map cfg.Af = [1225, 1231, 1238, 1243] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem hA224 : (List.range' 224 4).map cfg.Af = [1248, 1253, 1258, 1265] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem hA228 : (List.range' 228 4).map cfg.Af = [1271, 1276, 1281, 1288] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem hA232 : (List.range' 232 4).map cfg.Af = [1293, 1296, 1303, 1311] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem hA236 : (List.range' 236 4).map cfg.Af = [1316, 1319, 1326, 1333] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem hA240 : (List.range' 240 4).map cfg.Af = [1336, 1341, 1349, 1356] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem hA244 : (List.range' 244 4).map cfg.Af = [1359, 1364, 1371, 1376] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem hA248 : (List.range' 248 2).map cfg.Af = [1381, 1387] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem hAv : (List.range 250).map cfg.Af = Avals := by
  rw [List.range_eq_range']
  exact GalCert.Cfg.rmap_app cfg.Af 0 4 246 hA0 (GalCert.Cfg.rmap_app cfg.Af 4 4 242 hA4 (GalCert.Cfg.rmap_app cfg.Af 8 4 238 hA8 (GalCert.Cfg.rmap_app cfg.Af 12 4 234 hA12 (GalCert.Cfg.rmap_app cfg.Af 16 4 230 hA16 (GalCert.Cfg.rmap_app cfg.Af 20 4 226 hA20 (GalCert.Cfg.rmap_app cfg.Af 24 4 222 hA24 (GalCert.Cfg.rmap_app cfg.Af 28 4 218 hA28 (GalCert.Cfg.rmap_app cfg.Af 32 4 214 hA32 (GalCert.Cfg.rmap_app cfg.Af 36 4 210 hA36 (GalCert.Cfg.rmap_app cfg.Af 40 4 206 hA40 (GalCert.Cfg.rmap_app cfg.Af 44 4 202 hA44 (GalCert.Cfg.rmap_app cfg.Af 48 4 198 hA48 (GalCert.Cfg.rmap_app cfg.Af 52 4 194 hA52 (GalCert.Cfg.rmap_app cfg.Af 56 4 190 hA56 (GalCert.Cfg.rmap_app cfg.Af 60 4 186 hA60 (GalCert.Cfg.rmap_app cfg.Af 64 4 182 hA64 (GalCert.Cfg.rmap_app cfg.Af 68 4 178 hA68 (GalCert.Cfg.rmap_app cfg.Af 72 4 174 hA72 (GalCert.Cfg.rmap_app cfg.Af 76 4 170 hA76 (GalCert.Cfg.rmap_app cfg.Af 80 4 166 hA80 (GalCert.Cfg.rmap_app cfg.Af 84 4 162 hA84 (GalCert.Cfg.rmap_app cfg.Af 88 4 158 hA88 (GalCert.Cfg.rmap_app cfg.Af 92 4 154 hA92 (GalCert.Cfg.rmap_app cfg.Af 96 4 150 hA96 (GalCert.Cfg.rmap_app cfg.Af 100 4 146 hA100 (GalCert.Cfg.rmap_app cfg.Af 104 4 142 hA104 (GalCert.Cfg.rmap_app cfg.Af 108 4 138 hA108 (GalCert.Cfg.rmap_app cfg.Af 112 4 134 hA112 (GalCert.Cfg.rmap_app cfg.Af 116 4 130 hA116 (GalCert.Cfg.rmap_app cfg.Af 120 4 126 hA120 (GalCert.Cfg.rmap_app cfg.Af 124 4 122 hA124 (GalCert.Cfg.rmap_app cfg.Af 128 4 118 hA128 (GalCert.Cfg.rmap_app cfg.Af 132 4 114 hA132 (GalCert.Cfg.rmap_app cfg.Af 136 4 110 hA136 (GalCert.Cfg.rmap_app cfg.Af 140 4 106 hA140 (GalCert.Cfg.rmap_app cfg.Af 144 4 102 hA144 (GalCert.Cfg.rmap_app cfg.Af 148 4 98 hA148 (GalCert.Cfg.rmap_app cfg.Af 152 4 94 hA152 (GalCert.Cfg.rmap_app cfg.Af 156 4 90 hA156 (GalCert.Cfg.rmap_app cfg.Af 160 4 86 hA160 (GalCert.Cfg.rmap_app cfg.Af 164 4 82 hA164 (GalCert.Cfg.rmap_app cfg.Af 168 4 78 hA168 (GalCert.Cfg.rmap_app cfg.Af 172 4 74 hA172 (GalCert.Cfg.rmap_app cfg.Af 176 4 70 hA176 (GalCert.Cfg.rmap_app cfg.Af 180 4 66 hA180 (GalCert.Cfg.rmap_app cfg.Af 184 4 62 hA184 (GalCert.Cfg.rmap_app cfg.Af 188 4 58 hA188 (GalCert.Cfg.rmap_app cfg.Af 192 4 54 hA192 (GalCert.Cfg.rmap_app cfg.Af 196 4 50 hA196 (GalCert.Cfg.rmap_app cfg.Af 200 4 46 hA200 (GalCert.Cfg.rmap_app cfg.Af 204 4 42 hA204 (GalCert.Cfg.rmap_app cfg.Af 208 4 38 hA208 (GalCert.Cfg.rmap_app cfg.Af 212 4 34 hA212 (GalCert.Cfg.rmap_app cfg.Af 216 4 30 hA216 (GalCert.Cfg.rmap_app cfg.Af 220 4 26 hA220 (GalCert.Cfg.rmap_app cfg.Af 224 4 22 hA224 (GalCert.Cfg.rmap_app cfg.Af 228 4 18 hA228 (GalCert.Cfg.rmap_app cfg.Af 232 4 14 hA232 (GalCert.Cfg.rmap_app cfg.Af 236 4 10 hA236 (GalCert.Cfg.rmap_app cfg.Af 240 4 6 hA240 (GalCert.Cfg.rmap_app cfg.Af 244 4 2 hA244 (hA248))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

set_option maxHeartbeats 0 in
theorem hrec : ∀ k, (([(1, 11), (-1, 10), (1, 9), (-1, 8), (-1, 4), (1, 3), (-1, 2), (1, 1)] : List (ℤ × ℕ)).map fun p => p.1 * (cfg.A (k + p.2) : ℤ)).sum = 0 :=
  GalCert.Cfg.lin_zero hc hV _ (by decide)
    (GalCert.Cfg.window_of_list hAv _ _ (by decide +kernel) (by decide +kernel))

set_option maxHeartbeats 0 in
theorem hgfw : ∀ n < 126 + 2 * cfg.L, ((GalCert.csOf [1, -1, 1, -1, 0, 0, 0, -1, 1, -1, 1] 11).map fun p => p.1 * (cfg.A (n + p.2) : ℤ)).sum = 0 :=
  GalCert.Cfg.window_of_list hAv _ _ (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem hsmall : ∀ n < 11, GalCert.conv a [1, -1, 1, -1, 0, 0, 0, -1, 1, -1, 1] n = ([1, 4, 6, 11, 11, 12, 11, 11, 6, 4, 1] : List ℤ).getD n 0 := by
  have e : a = fun n => if n = 0 then 1 else if n < 250 then (Avals.getD n 0 : ℤ) else (cfg.A n : ℤ) := by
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

end P299910

open PowerSeries OMA.S_oeis_a299910 in
theorem OMA.solution : type_of% @OMA.S_oeis_a299910.main := by
  refine ⟨?_, ?_⟩
  · intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 11 := ⟨n - 11, by omega⟩
    have h := P299910.hrec k
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
    simp (disch := omega) only [Nat.add_sub_assoc, Nat.reduceSub, P299910.ha]
    linarith
  · have hD : (X^10 - X^9 + X^8 - X^7 - X^3 + X^2 - X + 1 : PowerSeries ℤ) = GalCert.polyOf [1, -1, 1, -1, 0, 0, 0, -1, 1, -1, 1] := by
      simp only [GalCert.polyOf, map_neg, map_one, map_zero, map_ofNat, map_intCast]; ring
    have hP : (X^10 + 4*X^9 + 6*X^8 + 11*X^7 + 11*X^6 + 12*X^5 + 11*X^4 + 11*X^3 + 6*X^2 + 4*X + 1 : PowerSeries ℤ) = GalCert.polyOf [1, 4, 6, 11, 11, 12, 11, 11, 6, 4, 1] := by
      simp only [GalCert.polyOf, map_neg, map_one, map_zero, map_ofNat, map_intCast]; ring
    rw [hD, hP]
    exact GalCert.Cfg.gf_from P299910.hc P299910.hV a P299910.ha _ _ 11 (by decide) (by decide) P299910.hgfw P299910.hsmall
