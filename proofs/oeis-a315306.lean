import OMAStatements.S_oeis_a315306
import Mathlib

/-!
Proof of the conjectured recurrence and generating function for A315306.

Method: an explicit distance certificate. Every vertex outside the origin cell lies on one of the
rays through the vertices of the growth polygon or in one of the cones between them (split into a
finite corner, two boundary strips and an interior), and is written as base + k T + j U with a base
from a finite list. The certificate gives the distance of each code as v + L (k + j). A Boolean
checker, evaluated by the kernel, verifies that every neighbour of a coded vertex has a code of
value at most one more, that every coded vertex other than the base vertex has a neighbour of value
exactly one less, and that codes are injective. So the ball of radius n is the image of the codes
of value at most n, and the coordination sequence is a sum of explicit quasi-linear counts, which
satisfies both conjectures. The certificate data was produced by a script written with the help of
an AI agent (Claude Code).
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
  | s (b : ℕ) (e : ℕ := 0)
  | f (t : Tgt)
  | g (r b : ℕ)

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
def Region.dflt : Region m := ⟨0, 0, 0, 0, 0, [], 0, 0, 0, 0, 0, 0, 0, 0, []⟩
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

def val (r b k j : ℕ) : ℕ := (C.bas r b).v + C.L * (k + j)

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
  decide (C.L * (t.ka + t.ja) ≤ C.L * kk) && decide (C.L * (t.kb + t.jb) ≤ C.L * jj) &&
  decide (B'.v + C.L * (t.kc + t.jc) ≤ B.v + C.L * (kk + jj) + 1)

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
  decide (C.L * (t.ka + t.ja) = C.L * kk) && decide (C.L * (t.kb + t.jb) = C.L * jj) &&
  decide (B'.v + C.L * (t.kc + t.jc) + 1 = B.v + C.L * (kk + jj))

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

/-- Offsets `(kc, jc)` with `kc T + jc U = (dx, dy)` in region `R`, read off by the coordinate functionals. -/
def offs (R : Region m) (dx dy : ℤ) : ℕ × ℕ :=
  (if R.kind = 0 then 0 else ((R.px * dx + R.py * dy) / R.pM).toNat,
   if R.kind ≤ 1 then 0 else ((R.qx * dx + R.qy * dy) / R.qM).toNat)

def expOut (r : ℕ) (R : Region m) (B : Base m) (d : ℤ × ℤ × Fin m) (kk jj : ℕ) : Rule → Tgt
  | .f t => t
  | .g r b => ⟨r, b, 0, 0, 0, 0, 0, 0, 0⟩
  | .s b e =>
    let B' := R.bases.getD b Base.dflt
    let o := offs R (B.x + d.1 + (kk : ℤ) * R.Tx + (jj : ℤ) * R.Ux - B'.x)
      (B.y + d.2.1 + (kk : ℤ) * R.Ty + (jj : ℤ) * R.Uy - B'.y)
    ⟨r, b, kk, 0, o.1, 0, jj, o.2, e⟩

def expPred (r : ℕ) (R : Region m) (B : Base m) (kk jj : ℕ) : Rule → Tgt
  | .f t => t
  | .g r b => ⟨r, b, 0, 0, 0, 0, 0, 0, 0⟩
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
      C.okPred R B (kkOf c) (jjOf c) (C.expPred r R B (kkOf c) (jjOf c) (B.pred.getD c (.f Tgt.dflt)))) &&
  (List.range R.bases.length).all (fun b2 =>
    decide (b2 = b) || !(decide ((C.bas r b2).x = B.x ∧ (C.bas r b2).y = B.y ∧ (C.bas r b2).i = B.i)))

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
  (List.range C.regs.length).all (fun r => okRegCoord (C.reg r) &&
    (List.range (C.reg r).bases.length).all (fun b => C.okBase r b)) &&
  (List.range C.regs.length).all (fun r1 => (List.range C.regs.length).all (fun r2 =>
    decide (r1 = r2) || C.hasCert r1 r2))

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

theorem aff_le {vB vB' L ka kb kc ja jb jc kk jj K1 J1 : ℕ} (h1 : L * (ka + ja) ≤ L * kk)
    (h2 : L * (kb + jb) ≤ L * jj) (h3 : vB' + L * (kc + jc) ≤ vB + L * (kk + jj) + 1) :
    vB' + L * ((ka * K1 + kb * J1 + kc) + (ja * K1 + jb * J1 + jc)) ≤
      vB + L * ((kk * K1 + kk) + (jj * J1 + jj)) + 1 := by
  have e1 : vB' + L * ((ka * K1 + kb * J1 + kc) + (ja * K1 + jb * J1 + jc)) =
      (vB' + L * (kc + jc)) + K1 * (L * (ka + ja)) + J1 * (L * (kb + jb)) := by ring
  have e2 : vB + L * ((kk * K1 + kk) + (jj * J1 + jj)) + 1 =
      (vB + L * (kk + jj) + 1) + K1 * (L * kk) + J1 * (L * jj) := by ring
  rw [e1, e2]
  exact Nat.add_le_add (Nat.add_le_add h3 (Nat.mul_le_mul_left _ h1)) (Nat.mul_le_mul_left _ h2)

theorem aff_eq {vB vB' L ka kb kc ja jb jc kk jj K1 J1 : ℕ} (h1 : L * (ka + ja) = L * kk)
    (h2 : L * (kb + jb) = L * jj) (h3 : vB' + L * (kc + jc) + 1 = vB + L * (kk + jj)) :
    vB' + L * ((ka * K1 + kb * J1 + kc) + (ja * K1 + jb * J1 + jc)) + 1 =
      vB + L * ((kk * K1 + kk) + (jj * J1 + jj)) := by
  have e1 : vB' + L * ((ka * K1 + kb * J1 + kc) + (ja * K1 + jb * J1 + jc)) + 1 =
      (vB' + L * (kc + jc) + 1) + K1 * (L * (ka + ja)) + J1 * (L * (kb + jb)) := by ring
  have e2 : vB + L * ((kk * K1 + kk) + (jj * J1 + jj)) =
      (vB + L * (kk + jj)) + K1 * (L * kk) + J1 * (L * jj) := by ring
  rw [e1, e2, h1, h2, h3]

structure Facts (C : Cfg m) : Prop where
  Lpos : 0 < C.L
  r0 : C.r0 < C.regs.length
  b0 : C.b0 < (C.reg C.r0).bases.length
  v0 : (C.bas C.r0 C.b0).v = 0
  d0 : C.dec C.r0 C.b0 0 0 = C.x0
  reg : ∀ r < C.regs.length, okRegCoord (C.reg r) = true
  base : ∀ r < C.regs.length, ∀ b < (C.reg r).bases.length, C.okBase r b = true
  cert : ∀ r1 < C.regs.length, ∀ r2 < C.regs.length, r1 ≠ r2 → C.hasCert r1 r2 = true

theorem facts (hc : C.check = true) : Facts C := by
  unfold check at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := hc
  refine ⟨h1, h2, h3, h4, h5, ?_, ?_, ?_⟩
  · intro r hr
    have := all_range h6 hr
    simp only [Bool.and_eq_true] at this
    exact this.1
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
    (∀ b2 < (C.reg r).bases.length, (C.bas r b2).x = (C.bas r b).x → (C.bas r b2).y = (C.bas r b).y →
      (C.bas r b2).i = (C.bas r b).i → b2 = b) := by
  unfold okBase at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not] at h
  obtain ⟨⟨⟨⟨⟨⟨hz, hco⟩, hk⟩, h0⟩, ho⟩, hp⟩, hd⟩ := h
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
  · intro b2 hb2 hx hy hi
    have := all_range hd hb2
    simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not] at this
    rcases this with h | h
    · exact h
    · exact absurd ⟨hx, hy, hi⟩ h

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

theorem no_two_zones (hc : C.check = true) {r1 r2 : ℕ} (h1 : r1 < C.regs.length)
    (h2 : r2 < C.regs.length) (hne : r1 ≠ r2) (x y : ℤ)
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

theorem coord_unique {a a' c M : ℤ} {k k' : ℕ} (hM : 0 < M) (ha : c ≤ a) (ha' : a < c + M)
    (hb : c ≤ a') (hb' : a' < c + M) (h : a + k * M = a' + k' * M) : k = k' := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hl | hl
  · have : (k : ℤ) + 1 ≤ k' := by exact_mod_cast hl
    nlinarith
  · have : (k' : ℤ) + 1 ≤ k := by exact_mod_cast hl
    nlinarith

theorem dec_inj (hc : C.check = true) {r b k j r' b' k' j' : ℕ} (hv : C.Valid r b k j)
    (hv' : C.Valid r' b' k' j') (h : C.dec r b k j = C.dec r' b' k' j') :
    r = r' ∧ b = b' ∧ k = k' ∧ j = j' := by
  have F := facts C hc
  by_cases hr : r = r'
  · subst hr
    refine ⟨rfl, ?_⟩
    obtain ⟨hr, hb, hk1, hj1⟩ := hv
    obtain ⟨-, hb', hk1', hj1'⟩ := hv'
    obtain ⟨-, hco, hK, -, -, -, hd⟩ := okBase_parts (F.base r hr b hb)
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
    exact (hd b' hb' (by linarith) (by linarith) hi.symm).symm
  · exfalso
    have z1 := zone_sound hc hv
    have z2 := zone_sound hc hv'
    rw [← h] at z2
    exact no_two_zones hc hv.1 hv'.1 hr _ _ z1 z2

theorem val_zero (hc : C.check = true) {r b k j : ℕ} (hv : C.Valid r b k j)
    (h0 : C.val r b k j = 0) : C.dec r b k j = C.x0 := by
  have F := facts C hc
  obtain ⟨hr, hb, -, -⟩ := hv
  obtain ⟨-, -, -, hz, -, -, -⟩ := okBase_parts (F.base r hr b hb)
  unfold val at h0
  have hv0 : (C.bas r b).v = 0 := by omega
  have hkj : C.L * (k + j) = 0 := by omega
  rcases Nat.mul_eq_zero.mp hkj with h | h
  · exact absurd h (Nat.pos_iff_ne_zero.mp F.Lpos)
  · have hk : k = 0 := by omega
    have hj : j = 0 := by omega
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

def pcard (C : Cfg m) (r b n : ℕ) : ℕ :=
  if (C.reg r).kind = 0 then (if (C.bas r b).v = n then 1 else 0)
  else if (C.bas r b).v ≤ n ∧ C.L ∣ (n - (C.bas r b).v) then
    (if (C.reg r).kind = 1 then 1 else (n - (C.bas r b).v) / C.L + 1) else 0

def A (C : Cfg m) (n : ℕ) : ℕ :=
  ((List.range C.regs.length).map (fun r =>
    ((List.range (C.reg r).bases.length).map (fun b => C.pcard r b n)).sum)).sum

theorem emb_inj (r b : ℕ) : Function.Injective (fun p : ℕ × ℕ => (r, b, p.1, p.2)) := by
  intro p q h
  simp only [Prod.mk.injEq] at h
  exact Prod.ext h.2.2.1 h.2.2.2

def piece (C : Cfg m) (r b n : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  if (C.reg r).kind = 0 then (if (C.bas r b).v = n then {(r, b, 0, 0)} else ∅)
  else if (C.bas r b).v ≤ n ∧ C.L ∣ (n - (C.bas r b).v) then
    (if (C.reg r).kind = 1 then {(r, b, (n - (C.bas r b).v) / C.L, 0)}
     else (Finset.HasAntidiagonal.antidiagonal ((n - (C.bas r b).v) / C.L) : Finset (ℕ × ℕ)).map ⟨_, emb_inj r b⟩)
  else ∅

def Sph (C : Cfg m) (n : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  (Finset.range C.regs.length).biUnion fun r =>
    (Finset.range (C.reg r).bases.length).biUnion fun b => C.piece r b n

variable {C : Cfg m}

theorem val_iff {v L s n : ℕ} (hL : 0 < L) :
    v + L * s = n ↔ v ≤ n ∧ L ∣ (n - v) ∧ s = (n - v) / L := by
  constructor
  · rintro rfl
    refine ⟨by omega, ⟨s, by omega⟩, ?_⟩
    rw [show v + L * s - v = L * s by omega, Nat.mul_div_cancel_left _ hL]
  · rintro ⟨h1, h2, rfl⟩
    rw [Nat.mul_div_cancel' h2]; omega

theorem mem_piece (hL : 0 < C.L) {r b n r' b' k j : ℕ} :
    (r', b', k, j) ∈ C.piece r b n ↔ r' = r ∧ b' = b ∧ (1 ≤ (C.reg r).kind ∨ k = 0) ∧
      (2 ≤ (C.reg r).kind ∨ j = 0) ∧ C.val r b k j = n := by
  unfold piece val
  by_cases h0 : (C.reg r).kind = 0
  · simp only [h0, if_true]
    by_cases h1 : (C.bas r b).v = n
    · simp only [h1, if_true, Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨rfl, rfl, rfl, rfl⟩
        exact ⟨rfl, rfl, Or.inr rfl, Or.inr rfl, by simp⟩
      · rintro ⟨rfl, rfl, hk, hj, hv⟩
        have hk' : k = 0 := by omega
        have hj' : j = 0 := by omega
        exact ⟨rfl, rfl, hk', hj'⟩
    · simp only [h1, if_false, Finset.notMem_empty, false_iff]
      rintro ⟨rfl, rfl, hk, hj, hv⟩
      have hk' : k = 0 := by omega
      have hj' : j = 0 := by omega
      subst hk' hj'
      simp at hv
      exact h1 hv
  · simp only [h0, if_false]
    by_cases h1 : (C.bas r b).v ≤ n ∧ C.L ∣ (n - (C.bas r b).v)
    · simp only [h1, and_self, if_true]
      by_cases h2 : (C.reg r).kind = 1
      · simp only [h2, if_true, Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨rfl, rfl, rfl, rfl⟩
          refine ⟨rfl, rfl, Or.inl (by omega), Or.inr rfl, ?_⟩
          rw [add_zero]
          exact (val_iff hL).mpr ⟨h1.1, h1.2, rfl⟩
        · rintro ⟨rfl, rfl, hk, hj, hv⟩
          have hj' : j = 0 := by omega
          subst hj'
          rw [add_zero] at hv
          exact ⟨rfl, rfl, ((val_iff hL).mp hv).2.2, rfl⟩
      · simp only [h2, if_false]
        rw [Finset.mem_map]
        constructor
        · rintro ⟨⟨p1, p2⟩, hp, he⟩
          rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
          simp only [Function.Embedding.coeFn_mk, Prod.mk.injEq] at he
          obtain ⟨rfl, rfl, rfl, rfl⟩ := he
          refine ⟨rfl, rfl, Or.inl (by omega), Or.inl (by omega), ?_⟩
          exact (val_iff hL).mpr ⟨h1.1, h1.2, hp⟩
        · rintro ⟨rfl, rfl, -, -, hv⟩
          exact ⟨(k, j), Finset.HasAntidiagonal.mem_antidiagonal.mpr ((val_iff hL).mp hv).2.2, rfl⟩
    · simp only [h1, if_false, Finset.notMem_empty, false_iff]
      rintro ⟨rfl, rfl, -, -, hv⟩
      have := (val_iff hL).mp hv
      exact h1 ⟨this.1, this.2.1⟩

theorem mem_Sph (hL : 0 < C.L) {n r b k j : ℕ} :
    (r, b, k, j) ∈ C.Sph n ↔ C.Valid r b k j ∧ C.val r b k j = n := by
  unfold Sph Valid
  simp only [Finset.mem_biUnion, Finset.mem_range]
  constructor
  · rintro ⟨r', hr', b', hb', h⟩
    obtain ⟨rfl, rfl, hk, hj, hv⟩ := (mem_piece hL).mp h
    exact ⟨⟨hr', hb', hk, hj⟩, hv⟩
  · rintro ⟨⟨hr, hb, hk, hj⟩, hv⟩
    exact ⟨r, hr, b, hb, (mem_piece hL).mpr ⟨rfl, rfl, hk, hj, hv⟩⟩

theorem piece_fst (hL : 0 < C.L) {r b n : ℕ} {c : ℕ × ℕ × ℕ × ℕ} (h : c ∈ C.piece r b n) :
    c.1 = r ∧ c.2.1 = b := by
  obtain ⟨r', b', k, j⟩ := c
  have := (mem_piece hL).mp h
  exact ⟨this.1, this.2.1⟩

theorem card_piece (r b n : ℕ) : (C.piece r b n).card = C.pcard r b n := by
  unfold piece pcard
  split_ifs <;> simp

theorem lsum_range (f : ℕ → ℕ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, Finset.sum_range_succ, ih]; simp

theorem card_Sph (hL : 0 < C.L) (n : ℕ) : (C.Sph n).card = C.A n := by
  unfold Sph A
  rw [Finset.card_biUnion, lsum_range]
  · apply Finset.sum_congr rfl
    intro r _
    rw [Finset.card_biUnion, lsum_range]
    · apply Finset.sum_congr rfl
      intro b _
      exact card_piece r b n
    · intro b1 _ b2 _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro c h1 h2
      exact hne ((piece_fst hL h1).2.symm.trans (piece_fst hL h2).2)
  · intro r1 _ r2 _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro c h1 h2
    simp only [Finset.mem_biUnion] at h1 h2
    obtain ⟨b1, -, h1⟩ := h1
    obtain ⟨b2, -, h2⟩ := h2
    exact hne ((piece_fst hL h1).1.symm.trans (piece_fst hL h2).1)

theorem ball_mono (n : ℕ) : ball C.adj C.x0 n ⊆ ball C.adj C.x0 (n + 1) := by
  intro x hx
  simp only [ball, Finset.mem_union]
  exact Or.inl hx

theorem sphere_eq (hc : C.check = true) (n : ℕ) :
    ball C.adj C.x0 (n + 1) \ ball C.adj C.x0 n =
      (C.Sph (n + 1)).image (fun c => C.dec c.1 c.2.1 c.2.2.1 c.2.2.2) := by
  have F := facts C hc
  ext x
  rw [Finset.mem_sdiff, Finset.mem_image, ball_iff hc, ball_iff hc]
  constructor
  · rintro ⟨⟨r, b, k, j, hv, hle, rfl⟩, hn⟩
    refine ⟨(r, b, k, j), (mem_Sph F.Lpos).mpr ⟨hv, ?_⟩, rfl⟩
    by_contra hne
    exact hn ⟨r, b, k, j, hv, by omega, rfl⟩
  · rintro ⟨⟨r, b, k, j⟩, hc', rfl⟩
    obtain ⟨hv, hval⟩ := (mem_Sph F.Lpos).mp hc'
    refine ⟨⟨r, b, k, j, hv, hval.le, rfl⟩, ?_⟩
    rintro ⟨r', b', k', j', hv', hle, hd⟩
    obtain ⟨rfl, rfl, rfl, rfl⟩ := dec_inj hc hv' hv hd
    omega

theorem card_step (hc : C.check = true) (n : ℕ) :
    ((ball C.adj C.x0 (n + 1)).card : ℤ) - (ball C.adj C.x0 n).card = C.A (n + 1) := by
  have F := facts C hc
  have h1 := Finset.card_sdiff_add_card_eq_card (ball_mono (C := C) n)
  have h2 : (ball C.adj C.x0 (n + 1) \ ball C.adj C.x0 n).card = C.A (n + 1) := by
    rw [sphere_eq hc, Finset.card_image_of_injOn, card_Sph F.Lpos]
    rintro ⟨r, b, k, j⟩ h1 ⟨r', b', k', j'⟩ h2 hd
    obtain ⟨hv, -⟩ := (mem_Sph F.Lpos).mp h1
    obtain ⟨hv', -⟩ := (mem_Sph F.Lpos).mp h2
    obtain ⟨rfl, rfl, rfl, rfl⟩ := dec_inj hc hv hv' hd
    rfl
  omega

theorem pcard_rec (hL : 0 < C.L) {r b n : ℕ} (hv : (C.bas r b).v < n) :
    C.pcard r b (n + 2 * C.L) + C.pcard r b n = 2 * C.pcard r b (n + C.L) := by
  unfold pcard
  set v := (C.bas r b).v
  have e2 : n + 2 * C.L - v = (n - v) + C.L * 2 := by omega
  have e1 : n + C.L - v = (n - v) + C.L * 1 := by omega
  rw [e2, e1]
  have d2 : C.L ∣ (n - v) + C.L * 2 ↔ C.L ∣ (n - v) :=
    (Nat.dvd_add_left (Dvd.intro 2 rfl))
  have d1 : C.L ∣ (n - v) + C.L * 1 ↔ C.L ∣ (n - v) :=
    (Nat.dvd_add_left (Dvd.intro 1 rfl))
  have q2 : ((n - v) + C.L * 2) / C.L = (n - v) / C.L + 2 := by
    rw [Nat.add_mul_div_left _ _ hL]
  have q1 : ((n - v) + C.L * 1) / C.L = (n - v) / C.L + 1 := by
    rw [Nat.add_mul_div_left _ _ hL]
  simp only [d2, d1, q2, q1]
  split_ifs <;> omega

theorem A_rec (hc : C.check = true) {V : ℕ}
    (hV : ∀ r < C.regs.length, ∀ b < (C.reg r).bases.length, (C.bas r b).v ≤ V) {n : ℕ}
    (hn : V < n) : C.A (n + 2 * C.L) + C.A n = 2 * C.A (n + C.L) := by
  have F := facts C hc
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
  exact pcard_rec F.Lpos (lt_of_le_of_lt (hV r hr b hb) hn)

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
    (List.range (C.reg r).bases.length).all (fun b => decide ((C.bas r b).v ≤ V)))

theorem vbound_spec {V : ℕ} (h : C.vbound V = true) :
    ∀ r < C.regs.length, ∀ b < (C.reg r).bases.length, (C.bas r b).v ≤ V := by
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

namespace P315306
open OMA.S_oeis_a315306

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

set_option maxRecDepth 100000 in
def regsData : List (GalCert.Region 8) := [
  ⟨0, 0, 0, 0, 0, [(1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0)], 0, 0, 0, 0, 0, 0, 0, 0,
   [⟨0, 0, 0, 4, [[.g 6 0], [.g 7 18], [.s 1], [.g 3 0]], [.s 1 2]⟩,
    ⟨0, 0, 1, 3, [[.g 6 1], [.g 6 3], [.s 0], [.s 3], [.g 3 1]], [hop 6 3 3]⟩,
    ⟨0, 0, 2, 3, [[.g 6 2], [.g 6 4], [.s 4], [.g 10 8], [.g 3 2]], [hop 6 4 3]⟩,
    ⟨0, 0, 3, 2, [[.g 6 3], [.s 1], [.s 5], [.g 3 1], [.g 3 3]], [.s 5 1]⟩,
    ⟨0, 0, 4, 2, [[.g 6 4], [.s 2], [.s 6], [.g 3 2], [.g 3 4]], [.s 6 1]⟩,
    ⟨0, 0, 5, 1, [[.g 6 5], [.s 3], [.s 7], [.g 3 5], [.g 3 7]], [.s 7 3]⟩,
    ⟨0, 0, 6, 1, [[.g 6 6], [.s 4], [.s 7], [.g 3 6], [.g 3 7]], [.s 7 4]⟩,
    ⟨0, 0, 7, 0, [[.g 6 5], [.g 6 6], [.g 6 7], [.s 5], [.s 6], [.g 3 7]], [.g 0 0]⟩]⟩,
  ⟨1, -2, -1, 0, 0, [(1, -2, 0), (-1, 2, 0), (-2, -1, 5)], -2, -1, 5, 5, 0, 0, 0, 0,
   [⟨-2, -1, 0, 12, [[.g 12 56, hop 12 56 0 0 0 0 1 0 1], [hop 7 18 0 0 0 1, hop 7 18 0 1 0 2], pair 1, [.g 7 0, hop 7 0 0 1 0 1]], pair 1 2⟩,
    ⟨-2, -1, 1, 11, [[.g 12 57, hop 12 57 0 0 0 0 1 0 1], [.g 12 59, hop 12 59 0 0 0 0 1 0 1], pair 0, pair 3, [.g 7 1, hop 7 1 0 1 0 1]], [hop 12 59 3, hop 12 59 3 0 0 0 1 0 1]⟩,
    ⟨-2, -1, 2, 6, [[.g 12 58, hop 12 58 0 0 0 0 1 0 1], [.g 12 60, hop 12 60 0 0 0 0 1 0 1], pair 4, [.g 6 8, hop 12 48 0 0 0 0 1], [.g 7 2, hop 7 2 0 1 0 1]], [hop 6 8 1, hop 12 48 1 0 0 0 1]⟩,
    ⟨-2, -1, 3, 10, [[.g 12 59, hop 12 59 0 0 0 0 1 0 1], pair 1, pair 5, [.g 7 1, hop 7 1 0 1 0 1], [.g 7 3, hop 7 3 0 1 0 1]], pair 5 1⟩,
    ⟨-2, -1, 4, 6, [[.g 12 60, hop 12 60 0 0 0 0 1 0 1], pair 2, pair 6, [.g 7 2, hop 7 2 0 1 0 1], [.g 7 4, hop 7 4 0 1 0 1]], [hop 7 2 1, hop 7 2 1 1 0 1]⟩,
    ⟨-2, -1, 5, 9, [[.g 12 61, hop 12 61 0 0 0 0 1 0 1], pair 3, pair 7, [.g 7 5, hop 7 5 0 1 0 1], [.g 7 7, hop 7 7 0 1 0 1]], pair 7 3⟩,
    ⟨-2, -1, 6, 7, [[.g 12 62, hop 12 62 0 0 0 0 1 0 1], pair 4, pair 7, [.g 7 6, hop 7 6 0 1 0 1], [.g 7 7, hop 7 7 0 1 0 1]], pair 4 2⟩,
    ⟨-2, -1, 7, 8, [[.g 12 61, hop 12 61 0 0 0 0 1 0 1], [.g 12 62, hop 12 62 0 0 0 0 1 0 1], [.g 12 63, hop 12 63 0 0 0 0 1 0 1], pair 5, pair 6, [.g 7 7, hop 7 7 0 1 0 1]], pair 6 2⟩]⟩,
  ⟨1, 2, -1, 0, 0, [(1, 2, 0), (-1, -2, 0), (2, -1, 5)], 2, -1, 5, 5, 0, 0, 0, 0,
   [⟨2, -1, 0, 12, [[.g 7 24, hop 7 24 0 0 0 0 1 0 1], [hop 7 18 0 0 0 0 0 0 1, hop 7 18 0 0 0 0 1 0 2], pair 1, [.g 8 0, hop 8 0 0 1 0 1]], pair 1 2⟩,
    ⟨2, -1, 1, 11, [[.g 7 25, hop 7 25 0 0 0 0 1 0 1], [.g 7 27, hop 7 27 0 0 0 0 1 0 1], pair 0, pair 3, [.g 8 1, hop 8 1 0 1 0 1]], [hop 7 27 3, hop 7 27 3 0 0 0 1 0 1]⟩,
    ⟨2, -1, 2, 6, [[.g 7 26, hop 7 26 0 0 0 0 1 0 1], [.g 7 28, hop 7 28 0 0 0 0 1 0 1], pair 4, [.g 3 8, hop 8 8 0 1], [.g 8 2, hop 8 2 0 1 0 1]], [hop 7 26 4, hop 7 26 4 0 0 0 1 0 1]⟩,
    ⟨2, -1, 3, 10, [[.g 7 27, hop 7 27 0 0 0 0 1 0 1], pair 1, pair 5, [.g 8 1, hop 8 1 0 1 0 1], [.g 8 3, hop 8 3 0 1 0 1]], pair 5 1⟩,
    ⟨2, -1, 4, 7, [[.g 7 28, hop 7 28 0 0 0 0 1 0 1], pair 2, pair 6, [.g 8 2, hop 8 2 0 1 0 1], [.g 8 4, hop 8 4 0 1 0 1]], [hop 7 28 4, hop 7 28 4 0 0 0 1 0 1]⟩,
    ⟨2, -1, 5, 9, [[.g 7 29, hop 7 29 0 0 0 0 1 0 1], pair 3, pair 7, [.g 8 5, hop 8 5 0 1 0 1], [.g 8 7, hop 8 7 0 1 0 1]], pair 7 3⟩,
    ⟨2, -1, 6, 8, [[.g 7 30, hop 7 30 0 0 0 0 1 0 1], pair 4, pair 7, [.g 8 6, hop 8 6 0 1 0 1], [.g 8 7, hop 8 7 0 1 0 1]], [hop 7 30 3, hop 7 30 3 0 0 0 1 0 1]⟩,
    ⟨2, -1, 7, 8, [[.g 7 29, hop 7 29 0 0 0 0 1 0 1], [.g 7 30, hop 7 30 0 0 0 0 1 0 1], [.g 7 31, hop 7 31 0 0 0 0 1 0 1], pair 5, pair 6, [.g 8 7, hop 8 7 0 1 0 1]], [hop 7 30 4, hop 7 30 4 0 0 0 1 0 1]⟩]⟩,
  ⟨1, 8, 0, 0, 0, [(0, 1, 0), (0, -1, 0), (1, 0, 1)], 1, 0, 1, 8, 0, 0, 0, 0,
   [⟨1, 0, 0, 4, [[.g 0 0, .s 56], [.g 7 26, hop 8 50 0 0 0 0 1], pair 1, pair 8], [.s 1 2, .s 56 3]⟩,
    ⟨1, 0, 1, 3, [[.g 0 1, .s 57], [.g 0 3, .s 59], pair 0, pair 3, pair 9], [hop 0 3 3, .s 57 4]⟩,
    ⟨1, 0, 2, 3, [[.g 0 2, .s 58], [.g 0 4, .s 60], pair 4, [.g 10 24, hop 9 48 0 1], pair 10], [hop 0 4 3, .s 58 4]⟩,
    ⟨1, 0, 3, 3, [[.g 0 3, .s 59], pair 1, pair 5, pair 9, pair 11], [hop 0 3 4, .s 59 4]⟩,
    ⟨1, 0, 4, 3, [[.g 0 4, .s 60], pair 2, pair 6, pair 10, pair 12], [hop 0 4 4, .s 60 4]⟩,
    ⟨1, 0, 5, 2, [[.g 0 5, .s 61], pair 3, pair 7, pair 13, pair 15], [hop 0 5 3, .s 61 3]⟩,
    ⟨1, 0, 6, 2, [[.g 0 6, .s 62], pair 4, pair 7, pair 14, pair 15], [hop 0 6 3, .s 62 3]⟩,
    ⟨1, 0, 7, 1, [[.g 0 5, .s 61], [.g 0 6, .s 62], [.g 0 7, .s 63], pair 5, pair 6, pair 15], [hop 0 7 5, .s 63 5]⟩,
    ⟨2, 0, 0, 5, [pair 0, [.g 2 2, hop 8 58 0 0 0 0 1], pair 9, pair 16], pair 0 3⟩,
    ⟨2, 0, 1, 4, ray [1, 3, 8, 11, 17], pair 1 4⟩,
    ⟨2, 0, 2, 4, [pair 2, pair 4, pair 12, [.g 4 0, hop 9 56 0 1], pair 18], pair 2 4⟩,
    ⟨2, 0, 3, 4, ray [3, 9, 13, 17, 19], pair 3 4⟩,
    ⟨2, 0, 4, 4, ray [4, 10, 14, 18, 20], pair 4 4⟩,
    ⟨2, 0, 5, 3, ray [5, 11, 15, 21, 23], pair 5 3⟩,
    ⟨2, 0, 6, 3, ray [6, 12, 15, 22, 23], pair 6 3⟩,
    ⟨2, 0, 7, 2, ray [5, 6, 7, 13, 14, 23], pair 7 5⟩,
    ⟨3, 0, 0, 6, [pair 8, [.g 8 2, hop 8 2 0 0 0 0 1 0 1], pair 17, pair 24], pair 8 3⟩,
    ⟨3, 0, 1, 5, ray [9, 11, 16, 19, 25], pair 9 4⟩,
    ⟨3, 0, 2, 5, [pair 10, pair 12, pair 20, [.g 9 0, hop 9 0 0 1 0 1], pair 26], pair 10 4⟩,
    ⟨3, 0, 3, 5, ray [11, 17, 21, 25, 27], pair 11 4⟩,
    ⟨3, 0, 4, 5, ray [12, 18, 22, 26, 28], pair 12 4⟩,
    ⟨3, 0, 5, 4, ray [13, 19, 23, 29, 31], pair 13 3⟩,
    ⟨3, 0, 6, 4, ray [14, 20, 23, 30, 31], pair 14 3⟩,
    ⟨3, 0, 7, 3, ray [13, 14, 15, 21, 22, 31], pair 15 5⟩,
    ⟨4, 0, 0, 7, [pair 16, [.g 8 10, hop 8 10 0 0 0 0 1 0 1], pair 25, pair 32], pair 16 3⟩,
    ⟨4, 0, 1, 6, ray [17, 19, 24, 27, 33], pair 17 4⟩,
    ⟨4, 0, 2, 6, [pair 18, pair 20, pair 28, [.g 9 8, hop 9 8 0 1 0 1], pair 34], pair 18 4⟩,
    ⟨4, 0, 3, 6, ray [19, 25, 29, 33, 35], pair 19 4⟩,
    ⟨4, 0, 4, 6, ray [20, 26, 30, 34, 36], pair 20 4⟩,
    ⟨4, 0, 5, 5, ray [21, 27, 31, 37, 39], pair 21 3⟩,
    ⟨4, 0, 6, 5, ray [22, 28, 31, 38, 39], pair 22 3⟩,
    ⟨4, 0, 7, 4, ray [21, 22, 23, 29, 30, 39], pair 23 5⟩,
    ⟨5, 0, 0, 8, [pair 24, [.g 8 18, hop 8 18 0 0 0 0 1 0 1], pair 33, pair 40], pair 24 3⟩,
    ⟨5, 0, 1, 7, ray [25, 27, 32, 35, 41], pair 25 4⟩,
    ⟨5, 0, 2, 7, [pair 26, pair 28, pair 36, [.g 9 16, hop 9 16 0 1 0 1], pair 42], pair 26 4⟩,
    ⟨5, 0, 3, 7, ray [27, 33, 37, 41, 43], pair 27 4⟩,
    ⟨5, 0, 4, 7, ray [28, 34, 38, 42, 44], pair 28 4⟩,
    ⟨5, 0, 5, 6, ray [29, 35, 39, 45, 47], pair 29 3⟩,
    ⟨5, 0, 6, 6, ray [30, 36, 39, 46, 47], pair 30 3⟩,
    ⟨5, 0, 7, 5, ray [29, 30, 31, 37, 38, 47], pair 31 5⟩,
    ⟨6, 0, 0, 9, [pair 32, [.g 8 26, hop 8 26 0 0 0 0 1 0 1], pair 41, pair 48], pair 32 3⟩,
    ⟨6, 0, 1, 8, ray [33, 35, 40, 43, 49], pair 33 4⟩,
    ⟨6, 0, 2, 8, [pair 34, pair 36, pair 44, [.g 9 24, hop 9 24 0 1 0 1], pair 50], pair 34 4⟩,
    ⟨6, 0, 3, 8, ray [35, 41, 45, 49, 51], pair 35 4⟩,
    ⟨6, 0, 4, 8, ray [36, 42, 46, 50, 52], pair 36 4⟩,
    ⟨6, 0, 5, 7, ray [37, 43, 47, 53, 55], pair 37 3⟩,
    ⟨6, 0, 6, 7, ray [38, 44, 47, 54, 55], pair 38 3⟩,
    ⟨6, 0, 7, 6, ray [37, 38, 39, 45, 46, 55], pair 39 5⟩,
    ⟨7, 0, 0, 10, [pair 40, [.g 8 34, hop 8 34 0 0 0 0 1 0 1], pair 49, pair 56], pair 40 3⟩,
    ⟨7, 0, 1, 9, ray [41, 43, 48, 51, 57], pair 41 4⟩,
    ⟨7, 0, 2, 9, [pair 42, pair 44, pair 52, [.g 9 32, hop 9 32 0 1 0 1], pair 58], pair 42 4⟩,
    ⟨7, 0, 3, 9, ray [43, 49, 53, 57, 59], pair 43 4⟩,
    ⟨7, 0, 4, 9, ray [44, 50, 54, 58, 60], pair 44 4⟩,
    ⟨7, 0, 5, 8, ray [45, 51, 55, 61, 63], pair 45 3⟩,
    ⟨7, 0, 6, 8, ray [46, 52, 55, 62, 63], pair 46 3⟩,
    ⟨7, 0, 7, 7, ray [45, 46, 47, 53, 54, 63], pair 47 5⟩,
    ⟨8, 0, 0, 11, [pair 48, [.g 8 42, hop 8 42 0 0 0 0 1 0 1], pair 57, pair 0], pair 48 3⟩,
    ⟨8, 0, 1, 10, ray [49, 51, 56, 59, 1], pair 49 4⟩,
    ⟨8, 0, 2, 10, [pair 50, pair 52, pair 60, [.g 9 40, hop 9 40 0 1 0 1], pair 2], pair 50 4⟩,
    ⟨8, 0, 3, 10, ray [51, 57, 61, 1, 3], pair 51 4⟩,
    ⟨8, 0, 4, 10, ray [52, 58, 62, 2, 4], pair 52 4⟩,
    ⟨8, 0, 5, 9, ray [53, 59, 63, 5, 7], pair 53 3⟩,
    ⟨8, 0, 6, 9, ray [54, 60, 63, 6, 7], pair 54 3⟩,
    ⟨8, 0, 7, 8, ray [53, 54, 55, 61, 62, 7], pair 55 5⟩]⟩,
  ⟨1, 2, 1, 0, 0, [(-1, 2, 0), (1, -2, 0), (2, 1, 5)], 2, 1, 5, 5, 0, 0, 0, 0,
   [⟨2, 1, 0, 5, [[.g 10 24, hop 10 24 0 1 0 1], [.g 3 10, hop 9 10 0 0 0 0 1], pair 1, [.g 9 0, hop 9 0 0 0 0 0 1 0 1]], [hop 10 24 3, hop 10 24 3 1 0 1]⟩,
    ⟨2, 1, 1, 6, [[.g 10 25, hop 10 25 0 1 0 1], [.g 10 27, hop 10 27 0 1 0 1], pair 0, pair 3, [.g 9 1, hop 9 1 0 0 0 0 1 0 1]], [hop 10 25 4, hop 10 25 4 1 0 1]⟩,
    ⟨2, 1, 2, 11, [[.g 10 26, hop 10 26 0 1 0 1], [.g 10 28, hop 10 28 0 1 0 1], pair 4, [hop 10 8 0 0 0 1, hop 10 8 0 1 0 2], [.g 9 2, hop 9 2 0 0 0 0 1 0 1]], [hop 10 28 3, hop 10 28 3 1 0 1]⟩,
    ⟨2, 1, 3, 7, [[.g 10 27, hop 10 27 0 1 0 1], pair 1, pair 5, [.g 9 1, hop 9 1 0 0 0 0 1 0 1], [.g 9 3, hop 9 3 0 0 0 0 1 0 1]], [hop 10 27 4, hop 10 27 4 1 0 1]⟩,
    ⟨2, 1, 4, 10, [[.g 10 28, hop 10 28 0 1 0 1], pair 2, pair 6, [.g 9 2, hop 9 2 0 0 0 0 1 0 1], [.g 9 4, hop 9 4 0 0 0 0 1 0 1]], pair 6 1⟩,
    ⟨2, 1, 5, 8, [[.g 10 29, hop 10 29 0 1 0 1], pair 3, pair 7, [.g 9 5, hop 9 5 0 0 0 0 1 0 1], [.g 9 7, hop 9 7 0 0 0 0 1 0 1]], [hop 10 29 3, hop 10 29 3 1 0 1]⟩,
    ⟨2, 1, 6, 9, [[.g 10 30, hop 10 30 0 1 0 1], pair 4, pair 7, [.g 9 6, hop 9 6 0 0 0 0 1 0 1], [.g 9 7, hop 9 7 0 0 0 0 1 0 1]], pair 7 4⟩,
    ⟨2, 1, 7, 8, [[.g 10 29, hop 10 29 0 1 0 1], [.g 10 30, hop 10 30 0 1 0 1], [.g 10 31, hop 10 31 0 1 0 1], pair 5, pair 6, [.g 9 7, hop 9 7 0 0 0 0 1 0 1]], [hop 10 29 4, hop 10 29 4 1 0 1]⟩]⟩,
  ⟨1, -2, 1, 0, 0, [(-1, -2, 0), (1, 2, 0), (-2, 1, 5)], -2, 1, 5, 5, 0, 0, 0, 0,
   [⟨-2, 1, 0, 5, [[.g 11 56, hop 11 56 0 1 0 1], [.g 6 10, hop 11 50 0 1], pair 1, [.g 10 0, hop 10 0 0 0 0 0 1 0 1]], [hop 6 10 3, hop 11 50 3 1]⟩,
    ⟨-2, 1, 1, 6, [[.g 11 57, hop 11 57 0 1 0 1], [.g 11 59, hop 11 59 0 1 0 1], pair 0, pair 3, [.g 10 1, hop 10 1 0 0 0 0 1 0 1]], pair 0 2⟩,
    ⟨-2, 1, 2, 11, [[.g 11 58, hop 11 58 0 1 0 1], [.g 11 60, hop 11 60 0 1 0 1], pair 4, [hop 10 8 0 0 0 0 0 0 1, hop 10 8 0 0 0 0 1 0 2], [.g 10 2, hop 10 2 0 0 0 0 1 0 1]], [hop 11 60 3, hop 11 60 3 1 0 1]⟩,
    ⟨-2, 1, 3, 6, [[.g 11 59, hop 11 59 0 1 0 1], pair 1, pair 5, [.g 10 1, hop 10 1 0 0 0 0 1 0 1], [.g 10 3, hop 10 3 0 0 0 0 1 0 1]], [hop 10 1 1, hop 10 1 1 0 0 0 1 0 1]⟩,
    ⟨-2, 1, 4, 10, [[.g 11 60, hop 11 60 0 1 0 1], pair 2, pair 6, [.g 10 2, hop 10 2 0 0 0 0 1 0 1], [.g 10 4, hop 10 4 0 0 0 0 1 0 1]], pair 6 1⟩,
    ⟨-2, 1, 5, 7, [[.g 11 61, hop 11 61 0 1 0 1], pair 3, pair 7, [.g 10 5, hop 10 5 0 0 0 0 1 0 1], [.g 10 7, hop 10 7 0 0 0 0 1 0 1]], pair 3 2⟩,
    ⟨-2, 1, 6, 9, [[.g 11 62, hop 11 62 0 1 0 1], pair 4, pair 7, [.g 10 6, hop 10 6 0 0 0 0 1 0 1], [.g 10 7, hop 10 7 0 0 0 0 1 0 1]], pair 7 4⟩,
    ⟨-2, 1, 7, 8, [[.g 11 61, hop 11 61 0 1 0 1], [.g 11 62, hop 11 62 0 1 0 1], [.g 11 63, hop 11 63 0 1 0 1], pair 5, pair 6, [.g 10 7, hop 10 7 0 0 0 0 1 0 1]], pair 5 2⟩]⟩,
  ⟨1, -8, 0, 0, 0, [(0, -1, 0), (0, 1, 0), (-1, 0, 1)], -1, 0, 1, 8, 0, 0, 0, 0,
   [⟨-1, 0, 0, 4, [pair 8, [.g 7 2, hop 12 10 0 1], pair 1, [.g 0 0, .s 56]], pair 1 2⟩,
    ⟨-1, 0, 1, 3, [pair 9, pair 11, pair 0, pair 3, [.g 0 1, .s 57]], pair 3 1⟩,
    ⟨-1, 0, 2, 3, [pair 10, pair 12, pair 4, [.g 10 0, hop 11 8 0 0 0 0 1], [.g 0 2, .s 58]], pair 4 1⟩,
    ⟨-1, 0, 3, 2, [pair 11, pair 1, pair 5, [.g 0 1, .s 57], [.g 0 3, .s 59]], pair 5 1⟩,
    ⟨-1, 0, 4, 2, [pair 12, pair 2, pair 6, [.g 0 2, .s 58], [.g 0 4, .s 60]], pair 6 1⟩,
    ⟨-1, 0, 5, 1, [pair 13, pair 3, pair 7, [.g 0 5, .s 61], [.g 0 7, .s 63]], [.g 0 7, .s 61]⟩,
    ⟨-1, 0, 6, 1, [pair 14, pair 4, pair 7, [.g 0 6, .s 62], [.g 0 7, .s 63]], [hop 0 7 1, .s 62]⟩,
    ⟨-1, 0, 7, 1, [pair 13, pair 14, pair 15, pair 5, pair 6, [.g 0 7, .s 63]], [hop 0 7 2, .s 63 2]⟩,
    ⟨-2, 0, 0, 5, [pair 16, [.g 1 2, hop 12 2 0 1], pair 9, pair 0], pair 9 2⟩,
    ⟨-2, 0, 1, 4, ray [17, 19, 8, 11, 1], pair 11 1⟩,
    ⟨-2, 0, 2, 4, [pair 18, pair 20, pair 12, [.g 5 0, hop 11 0 0 0 0 0 1], pair 2], pair 12 1⟩,
    ⟨-2, 0, 3, 3, ray [19, 9, 13, 1, 3], pair 13 1⟩,
    ⟨-2, 0, 4, 3, ray [20, 10, 14, 2, 4], pair 14 1⟩,
    ⟨-2, 0, 5, 2, ray [21, 11, 15, 5, 7], pair 5⟩,
    ⟨-2, 0, 6, 2, ray [22, 12, 15, 6, 7], pair 6⟩,
    ⟨-2, 0, 7, 2, ray [21, 22, 23, 13, 14, 7], pair 7 2⟩,
    ⟨-3, 0, 0, 6, [pair 24, [.g 12 58, hop 12 58 0 1 0 1], pair 17, pair 8], pair 17 2⟩,
    ⟨-3, 0, 1, 5, ray [25, 27, 16, 19, 9], pair 19 1⟩,
    ⟨-3, 0, 2, 5, [pair 26, pair 28, pair 20, [.g 11 56, hop 11 56 0 0 0 0 1 0 1], pair 10], pair 20 1⟩,
    ⟨-3, 0, 3, 4, ray [27, 17, 21, 9, 11], pair 21 1⟩,
    ⟨-3, 0, 4, 4, ray [28, 18, 22, 10, 12], pair 22 1⟩,
    ⟨-3, 0, 5, 3, ray [29, 19, 23, 13, 15], pair 13⟩,
    ⟨-3, 0, 6, 3, ray [30, 20, 23, 14, 15], pair 14⟩,
    ⟨-3, 0, 7, 3, ray [29, 30, 31, 21, 22, 15], pair 15 2⟩,
    ⟨-4, 0, 0, 7, [pair 32, [.g 12 50, hop 12 50 0 1 0 1], pair 25, pair 16], pair 25 2⟩,
    ⟨-4, 0, 1, 6, ray [33, 35, 24, 27, 17], pair 27 1⟩,
    ⟨-4, 0, 2, 6, [pair 34, pair 36, pair 28, [.g 11 48, hop 11 48 0 0 0 0 1 0 1], pair 18], pair 28 1⟩,
    ⟨-4, 0, 3, 5, ray [35, 25, 29, 17, 19], pair 29 1⟩,
    ⟨-4, 0, 4, 5, ray [36, 26, 30, 18, 20], pair 30 1⟩,
    ⟨-4, 0, 5, 4, ray [37, 27, 31, 21, 23], pair 21⟩,
    ⟨-4, 0, 6, 4, ray [38, 28, 31, 22, 23], pair 22⟩,
    ⟨-4, 0, 7, 4, ray [37, 38, 39, 29, 30, 23], pair 23 2⟩,
    ⟨-5, 0, 0, 8, [pair 40, [.g 12 42, hop 12 42 0 1 0 1], pair 33, pair 24], pair 33 2⟩,
    ⟨-5, 0, 1, 7, ray [41, 43, 32, 35, 25], pair 35 1⟩,
    ⟨-5, 0, 2, 7, [pair 42, pair 44, pair 36, [.g 11 40, hop 11 40 0 0 0 0 1 0 1], pair 26], pair 36 1⟩,
    ⟨-5, 0, 3, 6, ray [43, 33, 37, 25, 27], pair 37 1⟩,
    ⟨-5, 0, 4, 6, ray [44, 34, 38, 26, 28], pair 38 1⟩,
    ⟨-5, 0, 5, 5, ray [45, 35, 39, 29, 31], pair 29⟩,
    ⟨-5, 0, 6, 5, ray [46, 36, 39, 30, 31], pair 30⟩,
    ⟨-5, 0, 7, 5, ray [45, 46, 47, 37, 38, 31], pair 31 2⟩,
    ⟨-6, 0, 0, 9, [pair 48, [.g 12 34, hop 12 34 0 1 0 1], pair 41, pair 32], pair 41 2⟩,
    ⟨-6, 0, 1, 8, ray [49, 51, 40, 43, 33], pair 43 1⟩,
    ⟨-6, 0, 2, 8, [pair 50, pair 52, pair 44, [.g 11 32, hop 11 32 0 0 0 0 1 0 1], pair 34], pair 44 1⟩,
    ⟨-6, 0, 3, 7, ray [51, 41, 45, 33, 35], pair 45 1⟩,
    ⟨-6, 0, 4, 7, ray [52, 42, 46, 34, 36], pair 46 1⟩,
    ⟨-6, 0, 5, 6, ray [53, 43, 47, 37, 39], pair 37⟩,
    ⟨-6, 0, 6, 6, ray [54, 44, 47, 38, 39], pair 38⟩,
    ⟨-6, 0, 7, 6, ray [53, 54, 55, 45, 46, 39], pair 39 2⟩,
    ⟨-7, 0, 0, 10, [pair 56, [.g 12 26, hop 12 26 0 1 0 1], pair 49, pair 40], pair 49 2⟩,
    ⟨-7, 0, 1, 9, ray [57, 59, 48, 51, 41], pair 51 1⟩,
    ⟨-7, 0, 2, 9, [pair 58, pair 60, pair 52, [.g 11 24, hop 11 24 0 0 0 0 1 0 1], pair 42], pair 52 1⟩,
    ⟨-7, 0, 3, 8, ray [59, 49, 53, 41, 43], pair 53 1⟩,
    ⟨-7, 0, 4, 8, ray [60, 50, 54, 42, 44], pair 54 1⟩,
    ⟨-7, 0, 5, 7, ray [61, 51, 55, 45, 47], pair 45⟩,
    ⟨-7, 0, 6, 7, ray [62, 52, 55, 46, 47], pair 46⟩,
    ⟨-7, 0, 7, 7, ray [61, 62, 63, 53, 54, 47], pair 47 2⟩,
    ⟨-8, 0, 0, 11, [pair 0, [.g 12 18, hop 12 18 0 1 0 1], pair 57, pair 48], pair 57 2⟩,
    ⟨-8, 0, 1, 10, ray [1, 3, 56, 59, 49], pair 59 1⟩,
    ⟨-8, 0, 2, 10, [pair 2, pair 4, pair 60, [.g 11 16, hop 11 16 0 0 0 0 1 0 1], pair 50], pair 60 1⟩,
    ⟨-8, 0, 3, 9, ray [3, 57, 61, 49, 51], pair 61 1⟩,
    ⟨-8, 0, 4, 9, ray [4, 58, 62, 50, 52], pair 62 1⟩,
    ⟨-8, 0, 5, 8, ray [5, 59, 63, 53, 55], pair 53⟩,
    ⟨-8, 0, 6, 8, ray [6, 60, 63, 54, 55], pair 54⟩,
    ⟨-8, 0, 7, 8, ray [5, 6, 7, 61, 62, 55], pair 55 2⟩]⟩,
  ⟨2, -2, -1, 2, -1, [(-1, -2, 1), (1, -2, 1)], -1, -2, 1, 4, 1, -2, 1, 4,
   [⟨-1, -1, 0, 12, [[.g 1 0, hop 1 0 0 1 0 1, .s 8, .s 8], quad 26, quad 1, quad 16], quad 1 2⟩,
    ⟨-1, -1, 1, 11, [[.g 1 1, hop 1 1 0 1 0 1, .s 9, .s 9], [.g 1 3, hop 1 3 0 1 0 1, .s 11, .s 11], quad 0, quad 3, quad 17], [hop 1 3 3, hop 1 3 3 1 0 1, .s 11 3, .s 11 3]⟩,
    ⟨-1, -1, 2, 5, [[.g 1 2, hop 1 2 0 1 0 1, .s 10, .s 10], [.g 1 4, hop 1 4 0 1 0 1, .s 12, .s 12], quad 4, [.g 6 0, hop 12 56 0 0 0 0 1, .s 24, .s 24], quad 18], [hop 6 0 1, hop 12 56 1 0 0 0 1, .s 24 1, .s 24 1]⟩,
    ⟨-1, -1, 3, 10, [[.g 1 3, hop 1 3 0 1 0 1, .s 11, .s 11], quad 1, quad 5, quad 17, quad 19], quad 5 1⟩,
    ⟨-1, -1, 4, 6, [[.g 1 4, hop 1 4 0 1 0 1, .s 12, .s 12], quad 2, quad 6, quad 18, quad 20], quad 2 2⟩,
    ⟨-1, -1, 5, 9, [[.g 1 5, hop 1 5 0 1 0 1, .s 13, .s 13], quad 3, quad 7, quad 21, quad 23], quad 7 3⟩,
    ⟨-1, -1, 6, 7, [[.g 1 6, hop 1 6 0 1 0 1, .s 14, .s 14], quad 4, quad 7, quad 22, quad 23], quad 4 2⟩,
    ⟨-1, -1, 7, 8, [[.g 1 5, hop 1 5 0 1 0 1, .s 13, .s 13], [.g 1 6, hop 1 6 0 1 0 1, .s 14, .s 14], [.g 1 7, hop 1 7 0 1 0 1, .s 15, .s 15], quad 5, quad 6, quad 23], [hop 1 6 4, hop 1 6 4 1 0 1, .s 14 4, .s 14 4]⟩,
    ⟨0, -2, 0, 20, cone [24, 18, 9, 0], quad 9 2⟩,
    ⟨0, -2, 1, 19, cone [25, 27, 8, 11, 1], quad 27 3⟩,
    ⟨0, -2, 2, 13, cone [26, 28, 12, 16, 2], quad 16 1⟩,
    ⟨0, -2, 3, 18, cone [27, 9, 13, 1, 3], quad 13 1⟩,
    ⟨0, -2, 4, 14, cone [28, 10, 14, 2, 4], quad 10 2⟩,
    ⟨0, -2, 5, 17, cone [29, 11, 15, 5, 7], quad 15 3⟩,
    ⟨0, -2, 6, 15, cone [30, 12, 15, 6, 7], quad 12 2⟩,
    ⟨0, -2, 7, 16, cone [29, 30, 31, 13, 14, 7], quad 30 4⟩,
    ⟨0, -1, 0, 12, cone [0, 10, 17, 24], quad 17 2⟩,
    ⟨0, -1, 1, 11, cone [1, 3, 16, 19, 25], quad 3 3⟩,
    ⟨0, -1, 2, 5, [quad 2, quad 4, quad 20, [.g 0 0, hop 1 0 0 1, hop 2 0 0 0 1, .s 8], quad 26], [hop 0 0 1, hop 1 0 1 1, hop 2 0 1 0 1, .s 8 1]⟩,
    ⟨0, -1, 3, 10, cone [3, 17, 21, 25, 27], quad 21 1⟩,
    ⟨0, -1, 4, 6, cone [4, 18, 22, 26, 28], quad 18 2⟩,
    ⟨0, -1, 5, 9, cone [5, 19, 23, 29, 31], quad 23 3⟩,
    ⟨0, -1, 6, 7, cone [6, 20, 23, 30, 31], quad 20 2⟩,
    ⟨0, -1, 7, 8, cone [5, 6, 7, 21, 22, 31], quad 6 4⟩,
    ⟨1, -1, 0, 12, [quad 16, quad 2, quad 25, [.g 2 0, .s 8, hop 2 0 0 0 1 1, .s 8]], quad 25 2⟩,
    ⟨1, -1, 1, 11, [quad 17, quad 19, quad 24, quad 27, [.g 2 1, .s 9, hop 2 1 0 0 1 1, .s 9]], quad 19 3⟩,
    ⟨1, -1, 2, 5, [quad 18, quad 20, quad 28, [.g 3 0, .s 0, hop 8 0 0 0 1, .s 0], [.g 2 2, .s 10, hop 2 2 0 0 1 1, .s 10]], [hop 3 0 1, .s 0 1, hop 8 0 1 0 1, .s 0 1]⟩,
    ⟨1, -1, 3, 10, [quad 19, quad 25, quad 29, [.g 2 1, .s 9, hop 2 1 0 0 1 1, .s 9], [.g 2 3, .s 11, hop 2 3 0 0 1 1, .s 11]], quad 29 1⟩,
    ⟨1, -1, 4, 6, [quad 20, quad 26, quad 30, [.g 2 2, .s 10, hop 2 2 0 0 1 1, .s 10], [.g 2 4, .s 12, hop 2 4 0 0 1 1, .s 12]], quad 26 2⟩,
    ⟨1, -1, 5, 9, [quad 21, quad 27, quad 31, [.g 2 5, .s 13, hop 2 5 0 0 1 1, .s 13], [.g 2 7, .s 15, hop 2 7 0 0 1 1, .s 15]], quad 31 3⟩,
    ⟨1, -1, 6, 7, [quad 22, quad 28, quad 31, [.g 2 6, .s 14, hop 2 6 0 0 1 1, .s 14], [.g 2 7, .s 15, hop 2 7 0 0 1 1, .s 15]], quad 28 2⟩,
    ⟨1, -1, 7, 8, [quad 21, quad 22, quad 23, quad 29, quad 30, [.g 2 7, .s 15, hop 2 7 0 0 1 1, .s 15]], quad 22 4⟩]⟩,
  ⟨2, 2, -1, 8, 0, [(0, -8, 1), (1, 2, 1)], 0, -8, 1, 8, 1, 2, 1, 8,
   [⟨3, -1, 0, 12, [[.g 2 0, hop 2 0 0 1 0 1, .s 56, .s 56], [hop 7 26 0 0 0 0 0 0 1, hop 7 26 0 0 0 0 1 0 2, .s 50, .s 50], quad 1, quad 8], [.s 1 2, .s 1 2, .s 56 3, .s 56 3]⟩,
    ⟨3, -1, 1, 11, [[.g 2 1, hop 2 1 0 1 0 1, .s 57, .s 57], [.g 2 3, hop 2 3 0 1 0 1, .s 59, .s 59], quad 0, quad 3, quad 9], [hop 2 3 3, hop 2 3 3 1 0 1, .s 57 4, .s 57 4]⟩,
    ⟨3, -1, 2, 7, [[.g 2 2, hop 2 2 0 1 0 1, .s 58, .s 58], [.g 2 4, hop 2 4 0 1 0 1, .s 60, .s 60], quad 4, [.g 3 16, .s 16, hop 3 16 0 0 1 1, .s 16], quad 10], [hop 2 2 4, hop 2 2 4 1 0 1, .s 58 4, .s 58 4]⟩,
    ⟨3, -1, 3, 11, [[.g 2 3, hop 2 3 0 1 0 1, .s 59, .s 59], quad 1, quad 5, quad 9, quad 11], [hop 2 3 4, hop 2 3 4 1 0 1, .s 59 4, .s 59 4]⟩,
    ⟨3, -1, 4, 8, [[.g 2 4, hop 2 4 0 1 0 1, .s 60, .s 60], quad 2, quad 6, quad 10, quad 12], [hop 2 4 4, hop 2 4 4 1 0 1, .s 60 4, .s 60 4]⟩,
    ⟨3, -1, 5, 10, [[.g 2 5, hop 2 5 0 1 0 1, .s 61, .s 61], quad 3, quad 7, quad 13, quad 15], [hop 2 5 3, hop 2 5 3 1 0 1, .s 61 3, .s 61 3]⟩,
    ⟨3, -1, 6, 9, [[.g 2 6, hop 2 6 0 1 0 1, .s 62, .s 62], quad 4, quad 7, quad 14, quad 15], [hop 2 6 3, hop 2 6 3 1 0 1, .s 62 3, .s 62 3]⟩,
    ⟨3, -1, 7, 9, [[.g 2 5, hop 2 5 0 1 0 1, .s 61, .s 61], [.g 2 6, hop 2 6 0 1 0 1, .s 62, .s 62], [.g 2 7, hop 2 7 0 1 0 1, .s 63, .s 63], quad 5, quad 6, quad 15], [hop 2 6 4, hop 2 6 4 1 0 1, .s 62 4, .s 62 4]⟩,
    ⟨4, -1, 0, 13, [quad 0, [hop 2 2 0 0 0 1, hop 2 2 0 1 0 2, .s 58, .s 58], quad 9, quad 16], quad 0 3⟩,
    ⟨4, -1, 1, 12, cone [1, 3, 8, 11, 17], quad 1 4⟩,
    ⟨4, -1, 2, 8, [quad 2, quad 4, quad 12, [.g 3 24, .s 24, hop 3 24 0 0 1 1, .s 24], quad 18], quad 2 4⟩,
    ⟨4, -1, 3, 12, cone [3, 9, 13, 17, 19], quad 3 4⟩,
    ⟨4, -1, 4, 9, cone [4, 10, 14, 18, 20], quad 4 4⟩,
    ⟨4, -1, 5, 11, cone [5, 11, 15, 21, 23], quad 5 3⟩,
    ⟨4, -1, 6, 10, cone [6, 12, 15, 22, 23], quad 6 3⟩,
    ⟨4, -1, 7, 10, cone [5, 6, 7, 13, 14, 23], quad 6 4⟩,
    ⟨5, -1, 0, 14, cone [8, 2, 17, 24], quad 8 3⟩,
    ⟨5, -1, 1, 13, cone [9, 11, 16, 19, 25], quad 9 4⟩,
    ⟨5, -1, 2, 9, [quad 10, quad 12, quad 20, [.g 3 32, .s 32, hop 3 32 0 0 1 1, .s 32], quad 26], quad 10 4⟩,
    ⟨5, -1, 3, 13, cone [11, 17, 21, 25, 27], quad 11 4⟩,
    ⟨5, -1, 4, 10, cone [12, 18, 22, 26, 28], quad 12 4⟩,
    ⟨5, -1, 5, 12, cone [13, 19, 23, 29, 31], quad 13 3⟩,
    ⟨5, -1, 6, 11, cone [14, 20, 23, 30, 31], quad 14 3⟩,
    ⟨5, -1, 7, 11, cone [13, 14, 15, 21, 22, 31], quad 14 4⟩,
    ⟨6, -1, 0, 15, cone [16, 10, 25, 32], quad 16 3⟩,
    ⟨6, -1, 1, 14, cone [17, 19, 24, 27, 33], quad 17 4⟩,
    ⟨6, -1, 2, 10, [quad 18, quad 20, quad 28, [.g 3 40, .s 40, hop 3 40 0 0 1 1, .s 40], quad 34], quad 18 4⟩,
    ⟨6, -1, 3, 14, cone [19, 25, 29, 33, 35], quad 19 4⟩,
    ⟨6, -1, 4, 11, cone [20, 26, 30, 34, 36], quad 20 4⟩,
    ⟨6, -1, 5, 13, cone [21, 27, 31, 37, 39], quad 21 3⟩,
    ⟨6, -1, 6, 12, cone [22, 28, 31, 38, 39], quad 22 3⟩,
    ⟨6, -1, 7, 12, cone [21, 22, 23, 29, 30, 39], quad 22 4⟩,
    ⟨7, -1, 0, 16, cone [24, 18, 33, 40], quad 24 3⟩,
    ⟨7, -1, 1, 15, cone [25, 27, 32, 35, 41], quad 25 4⟩,
    ⟨7, -1, 2, 11, [quad 26, quad 28, quad 36, [.g 3 48, .s 48, hop 3 48 0 0 1 1, .s 48], quad 42], quad 26 4⟩,
    ⟨7, -1, 3, 15, cone [27, 33, 37, 41, 43], quad 27 4⟩,
    ⟨7, -1, 4, 12, cone [28, 34, 38, 42, 44], quad 28 4⟩,
    ⟨7, -1, 5, 14, cone [29, 35, 39, 45, 47], quad 29 3⟩,
    ⟨7, -1, 6, 13, cone [30, 36, 39, 46, 47], quad 30 3⟩,
    ⟨7, -1, 7, 13, cone [29, 30, 31, 37, 38, 47], quad 30 4⟩,
    ⟨8, -1, 0, 17, cone [32, 26, 41, 48], quad 32 3⟩,
    ⟨8, -1, 1, 16, cone [33, 35, 40, 43, 49], quad 33 4⟩,
    ⟨8, -1, 2, 12, [quad 34, quad 36, quad 44, [.g 3 56, .s 56, hop 3 56 0 0 1 1, .s 56], quad 50], quad 34 4⟩,
    ⟨8, -1, 3, 16, cone [35, 41, 45, 49, 51], quad 35 4⟩,
    ⟨8, -1, 4, 13, cone [36, 42, 46, 50, 52], quad 36 4⟩,
    ⟨8, -1, 5, 15, cone [37, 43, 47, 53, 55], quad 37 3⟩,
    ⟨8, -1, 6, 14, cone [38, 44, 47, 54, 55], quad 38 3⟩,
    ⟨8, -1, 7, 14, cone [37, 38, 39, 45, 46, 55], quad 38 4⟩,
    ⟨9, -1, 0, 18, cone [40, 34, 49, 56], quad 40 3⟩,
    ⟨9, -1, 1, 17, cone [41, 43, 48, 51, 57], quad 41 4⟩,
    ⟨9, -1, 2, 13, [quad 42, quad 44, quad 52, [hop 3 0 0 0 0 1, .s 0, hop 3 0 0 0 1 2, .s 0], quad 58], quad 42 4⟩,
    ⟨9, -1, 3, 17, cone [43, 49, 53, 57, 59], quad 43 4⟩,
    ⟨9, -1, 4, 14, cone [44, 50, 54, 58, 60], quad 44 4⟩,
    ⟨9, -1, 5, 16, cone [45, 51, 55, 61, 63], quad 45 3⟩,
    ⟨9, -1, 6, 15, cone [46, 52, 55, 62, 63], quad 46 3⟩,
    ⟨9, -1, 7, 15, cone [45, 46, 47, 53, 54, 63], quad 46 4⟩,
    ⟨10, -1, 0, 19, cone [48, 42, 57, 0], quad 48 3⟩,
    ⟨10, -1, 1, 18, cone [49, 51, 56, 59, 1], quad 49 4⟩,
    ⟨10, -1, 2, 14, [quad 50, quad 52, quad 60, [hop 3 8 0 0 0 1, .s 8, hop 3 8 0 0 1 2, .s 8], quad 2], quad 50 4⟩,
    ⟨10, -1, 3, 18, cone [51, 57, 61, 1, 3], quad 51 4⟩,
    ⟨10, -1, 4, 15, cone [52, 58, 62, 2, 4], quad 52 4⟩,
    ⟨10, -1, 5, 17, cone [53, 59, 63, 5, 7], quad 53 3⟩,
    ⟨10, -1, 6, 16, cone [54, 60, 63, 6, 7], quad 54 3⟩,
    ⟨10, -1, 7, 16, cone [53, 54, 55, 61, 62, 7], quad 54 4⟩]⟩,
  ⟨2, 8, 0, 2, 1, [(1, -2, 1), (0, 8, 1)], 1, -2, 1, 8, 0, 8, 1, 8,
   [⟨3, 1, 0, 6, [[.g 4 0, .s 56, hop 4 0 0 0 1 1, .s 56], [.g 3 18, hop 3 18 0 1 0 1, .s 18, .s 18], quad 1, quad 8], [hop 4 0 3, .s 56 3, hop 4 0 3 0 1 1, .s 56 3]⟩,
    ⟨3, 1, 1, 7, [[.g 4 1, .s 57, hop 4 1 0 0 1 1, .s 57], [.g 4 3, .s 59, hop 4 3 0 0 1 1, .s 59], quad 0, quad 3, quad 9], [hop 4 1 4, .s 57 4, hop 4 1 4 0 1 1, .s 57 4]⟩,
    ⟨3, 1, 2, 11, [[.g 4 2, .s 58, hop 4 2 0 0 1 1, .s 58], [.g 4 4, .s 60, hop 4 4 0 0 1 1, .s 60], quad 4, [hop 10 24 0 0 0 1, .s 48, hop 10 24 0 0 1 2, .s 48], quad 10], [hop 4 4 3, .s 58 4, hop 4 4 3 0 1 1, .s 58 4]⟩,
    ⟨3, 1, 3, 8, [[.g 4 3, .s 59, hop 4 3 0 0 1 1, .s 59], quad 1, quad 5, quad 9, quad 11], [hop 4 3 4, .s 59 4, hop 4 3 4 0 1 1, .s 59 4]⟩,
    ⟨3, 1, 4, 11, [[.g 4 4, .s 60, hop 4 4 0 0 1 1, .s 60], quad 2, quad 6, quad 10, quad 12], [hop 4 4 4, .s 60 4, hop 4 4 4 0 1 1, .s 60 4]⟩,
    ⟨3, 1, 5, 9, [[.g 4 5, .s 61, hop 4 5 0 0 1 1, .s 61], quad 3, quad 7, quad 13, quad 15], [hop 4 5 3, .s 61 3, hop 4 5 3 0 1 1, .s 61 3]⟩,
    ⟨3, 1, 6, 10, [[.g 4 6, .s 62, hop 4 6 0 0 1 1, .s 62], quad 4, quad 7, quad 14, quad 15], [hop 4 6 3, .s 62 3, hop 4 6 3 0 1 1, .s 62 3]⟩,
    ⟨3, 1, 7, 9, [[.g 4 5, .s 61, hop 4 5 0 0 1 1, .s 61], [.g 4 6, .s 62, hop 4 6 0 0 1 1, .s 62], [.g 4 7, .s 63, hop 4 7 0 0 1 1, .s 63], quad 5, quad 6, quad 15], [hop 4 5 4, .s 61 4, hop 4 5 4 0 1 1, .s 61 4]⟩,
    ⟨4, 1, 0, 7, [quad 0, [.g 3 26, hop 3 26 0 1 0 1, .s 26, .s 26], quad 9, quad 16], quad 0 3⟩,
    ⟨4, 1, 1, 8, cone [1, 3, 8, 11, 17], quad 1 4⟩,
    ⟨4, 1, 2, 12, [quad 2, quad 4, quad 12, [hop 4 0 0 0 0 1, .s 56, hop 4 0 0 0 1 2, .s 56], quad 18], quad 2 4⟩,
    ⟨4, 1, 3, 9, cone [3, 9, 13, 17, 19], quad 3 4⟩,
    ⟨4, 1, 4, 12, cone [4, 10, 14, 18, 20], quad 4 4⟩,
    ⟨4, 1, 5, 10, cone [5, 11, 15, 21, 23], quad 5 3⟩,
    ⟨4, 1, 6, 11, cone [6, 12, 15, 22, 23], quad 6 3⟩,
    ⟨4, 1, 7, 10, cone [5, 6, 7, 13, 14, 23], quad 5 4⟩,
    ⟨5, 1, 0, 8, [quad 8, [.g 3 34, hop 3 34 0 1 0 1, .s 34, .s 34], quad 17, quad 24], quad 8 3⟩,
    ⟨5, 1, 1, 9, cone [9, 11, 16, 19, 25], quad 9 4⟩,
    ⟨5, 1, 2, 13, cone [10, 12, 20, 0, 26], quad 10 4⟩,
    ⟨5, 1, 3, 10, cone [11, 17, 21, 25, 27], quad 11 4⟩,
    ⟨5, 1, 4, 13, cone [12, 18, 22, 26, 28], quad 12 4⟩,
    ⟨5, 1, 5, 11, cone [13, 19, 23, 29, 31], quad 13 3⟩,
    ⟨5, 1, 6, 12, cone [14, 20, 23, 30, 31], quad 14 3⟩,
    ⟨5, 1, 7, 11, cone [13, 14, 15, 21, 22, 31], quad 13 4⟩,
    ⟨6, 1, 0, 9, [quad 16, [.g 3 42, hop 3 42 0 1 0 1, .s 42, .s 42], quad 25, quad 32], quad 16 3⟩,
    ⟨6, 1, 1, 10, cone [17, 19, 24, 27, 33], quad 17 4⟩,
    ⟨6, 1, 2, 14, cone [18, 20, 28, 8, 34], quad 18 4⟩,
    ⟨6, 1, 3, 11, cone [19, 25, 29, 33, 35], quad 19 4⟩,
    ⟨6, 1, 4, 14, cone [20, 26, 30, 34, 36], quad 20 4⟩,
    ⟨6, 1, 5, 12, cone [21, 27, 31, 37, 39], quad 21 3⟩,
    ⟨6, 1, 6, 13, cone [22, 28, 31, 38, 39], quad 22 3⟩,
    ⟨6, 1, 7, 12, cone [21, 22, 23, 29, 30, 39], quad 21 4⟩,
    ⟨7, 1, 0, 10, [quad 24, [.g 3 50, hop 3 50 0 1 0 1, .s 50, .s 50], quad 33, quad 40], quad 24 3⟩,
    ⟨7, 1, 1, 11, cone [25, 27, 32, 35, 41], quad 25 4⟩,
    ⟨7, 1, 2, 15, cone [26, 28, 36, 16, 42], quad 26 4⟩,
    ⟨7, 1, 3, 12, cone [27, 33, 37, 41, 43], quad 27 4⟩,
    ⟨7, 1, 4, 15, cone [28, 34, 38, 42, 44], quad 28 4⟩,
    ⟨7, 1, 5, 13, cone [29, 35, 39, 45, 47], quad 29 3⟩,
    ⟨7, 1, 6, 14, cone [30, 36, 39, 46, 47], quad 30 3⟩,
    ⟨7, 1, 7, 13, cone [29, 30, 31, 37, 38, 47], quad 29 4⟩,
    ⟨8, 1, 0, 11, [quad 32, [.g 3 58, hop 3 58 0 1 0 1, .s 58, .s 58], quad 41, quad 48], quad 32 3⟩,
    ⟨8, 1, 1, 12, cone [33, 35, 40, 43, 49], quad 33 4⟩,
    ⟨8, 1, 2, 16, cone [34, 36, 44, 24, 50], quad 34 4⟩,
    ⟨8, 1, 3, 13, cone [35, 41, 45, 49, 51], quad 35 4⟩,
    ⟨8, 1, 4, 16, cone [36, 42, 46, 50, 52], quad 36 4⟩,
    ⟨8, 1, 5, 14, cone [37, 43, 47, 53, 55], quad 37 3⟩,
    ⟨8, 1, 6, 15, cone [38, 44, 47, 54, 55], quad 38 3⟩,
    ⟨8, 1, 7, 14, cone [37, 38, 39, 45, 46, 55], quad 37 4⟩,
    ⟨9, 1, 0, 12, [quad 40, [hop 3 2 0 0 0 1, hop 3 2 0 1 0 2, .s 2, .s 2], quad 49, quad 56], quad 40 3⟩,
    ⟨9, 1, 1, 13, cone [41, 43, 48, 51, 57], quad 41 4⟩,
    ⟨9, 1, 2, 17, cone [42, 44, 52, 32, 58], quad 42 4⟩,
    ⟨9, 1, 3, 14, cone [43, 49, 53, 57, 59], quad 43 4⟩,
    ⟨9, 1, 4, 17, cone [44, 50, 54, 58, 60], quad 44 4⟩,
    ⟨9, 1, 5, 15, cone [45, 51, 55, 61, 63], quad 45 3⟩,
    ⟨9, 1, 6, 16, cone [46, 52, 55, 62, 63], quad 46 3⟩,
    ⟨9, 1, 7, 15, cone [45, 46, 47, 53, 54, 63], quad 45 4⟩,
    ⟨10, 1, 0, 13, [quad 48, [hop 3 10 0 0 0 1, hop 3 10 0 1 0 2, .s 10, .s 10], quad 57, quad 0], quad 48 3⟩,
    ⟨10, 1, 1, 14, cone [49, 51, 56, 59, 1], quad 49 4⟩,
    ⟨10, 1, 2, 18, cone [50, 52, 60, 40, 2], quad 50 4⟩,
    ⟨10, 1, 3, 15, cone [51, 57, 61, 1, 3], quad 51 4⟩,
    ⟨10, 1, 4, 18, cone [52, 58, 62, 2, 4], quad 52 4⟩,
    ⟨10, 1, 5, 16, cone [53, 59, 63, 5, 7], quad 53 3⟩,
    ⟨10, 1, 6, 17, cone [54, 60, 63, 6, 7], quad 54 3⟩,
    ⟨10, 1, 7, 16, cone [53, 54, 55, 61, 62, 7], quad 53 4⟩]⟩,
  ⟨2, 2, 1, -2, 1, [(1, 2, 1), (-1, 2, 1)], 1, 2, 1, 4, -1, 2, 1, 4,
   [⟨-1, 1, 0, 4, [[.g 5 0, .s 16, hop 5 0 0 0 1 1, .s 16], [.g 6 2, .s 26, hop 11 58 0 0 1, .s 26], quad 1, quad 8], [hop 6 2 3, .s 26 3, hop 11 58 3 0 1, .s 26 3]⟩,
    ⟨-1, 1, 1, 5, [[.g 5 1, .s 17, hop 5 1 0 0 1 1, .s 17], [.g 5 3, .s 19, hop 5 3 0 0 1 1, .s 19], quad 0, quad 3, quad 9], quad 0 2⟩,
    ⟨-1, 1, 2, 11, [[.g 5 2, .s 18, hop 5 2 0 0 1 1, .s 18], [.g 5 4, .s 20, hop 5 4 0 0 1 1, .s 20], quad 4, quad 24, quad 10], [hop 5 4 3, .s 20 3, hop 5 4 3 0 1 1, .s 20 3]⟩,
    ⟨-1, 1, 3, 6, [[.g 5 3, .s 19, hop 5 3 0 0 1 1, .s 19], quad 1, quad 5, quad 9, quad 11], quad 1 3⟩,
    ⟨-1, 1, 4, 10, [[.g 5 4, .s 20, hop 5 4 0 0 1 1, .s 20], quad 2, quad 6, quad 10, quad 12], quad 6 1⟩,
    ⟨-1, 1, 5, 7, [[.g 5 5, .s 21, hop 5 5 0 0 1 1, .s 21], quad 3, quad 7, quad 13, quad 15], quad 3 2⟩,
    ⟨-1, 1, 6, 9, [[.g 5 6, .s 22, hop 5 6 0 0 1 1, .s 22], quad 4, quad 7, quad 14, quad 15], quad 7 4⟩,
    ⟨-1, 1, 7, 8, [[.g 5 5, .s 21, hop 5 5 0 0 1 1, .s 21], [.g 5 6, .s 22, hop 5 6 0 0 1 1, .s 22], [.g 5 7, .s 23, hop 5 7 0 0 1 1, .s 23], quad 5, quad 6, quad 15], [hop 5 5 4, .s 21 4, hop 5 5 4 0 1 1, .s 21 4]⟩,
    ⟨0, 1, 0, 4, [quad 0, [.g 0 2, hop 4 2 0 1, hop 5 2 0 0 1, .s 18], quad 9, quad 24], [hop 0 2 3, hop 4 2 3 1, hop 5 2 3 0 1, .s 18 3]⟩,
    ⟨0, 1, 1, 5, cone [1, 3, 8, 11, 25], quad 8 2⟩,
    ⟨0, 1, 2, 11, cone [2, 4, 12, 16, 26], quad 4 3⟩,
    ⟨0, 1, 3, 6, cone [3, 9, 13, 25, 27], quad 9 3⟩,
    ⟨0, 1, 4, 10, cone [4, 10, 14, 26, 28], quad 14 1⟩,
    ⟨0, 1, 5, 7, cone [5, 11, 15, 29, 31], quad 11 2⟩,
    ⟨0, 1, 6, 9, cone [6, 12, 15, 30, 31], quad 15 4⟩,
    ⟨0, 1, 7, 8, cone [5, 6, 7, 13, 14, 31], quad 5 4⟩,
    ⟨0, 2, 0, 12, cone [24, 10, 17, 0], quad 10 3⟩,
    ⟨0, 2, 1, 13, cone [25, 27, 16, 19, 1], quad 16 2⟩,
    ⟨0, 2, 2, 19, cone [26, 28, 20, 8, 2], quad 28 3⟩,
    ⟨0, 2, 3, 14, cone [27, 17, 21, 1, 3], quad 17 3⟩,
    ⟨0, 2, 4, 18, cone [28, 18, 22, 2, 4], quad 22 1⟩,
    ⟨0, 2, 5, 15, cone [29, 19, 23, 5, 7], quad 19 2⟩,
    ⟨0, 2, 6, 17, cone [30, 20, 23, 6, 7], quad 23 4⟩,
    ⟨0, 2, 7, 16, cone [29, 30, 31, 21, 22, 7], quad 29 4⟩,
    ⟨1, 1, 0, 4, [quad 8, [.g 3 2, hop 9 2 0 0 0 0 1, .s 2, .s 2], quad 25, [.g 4 0, hop 4 0 0 1 0 1, .s 16, .s 16]], [hop 3 2 3, hop 9 2 3 0 0 0 1, .s 2 3, .s 2 3]⟩,
    ⟨1, 1, 1, 5, [quad 9, quad 11, quad 24, quad 27, [.g 4 1, hop 4 1 0 1 0 1, .s 17, .s 17]], quad 24 2⟩,
    ⟨1, 1, 2, 11, [quad 10, quad 12, quad 28, quad 0, [.g 4 2, hop 4 2 0 1 0 1, .s 18, .s 18]], quad 12 3⟩,
    ⟨1, 1, 3, 6, [quad 11, quad 25, quad 29, [.g 4 1, hop 4 1 0 1 0 1, .s 17, .s 17], [.g 4 3, hop 4 3 0 1 0 1, .s 19, .s 19]], quad 25 3⟩,
    ⟨1, 1, 4, 10, [quad 12, quad 26, quad 30, [.g 4 2, hop 4 2 0 1 0 1, .s 18, .s 18], [.g 4 4, hop 4 4 0 1 0 1, .s 20, .s 20]], quad 30 1⟩,
    ⟨1, 1, 5, 7, [quad 13, quad 27, quad 31, [.g 4 5, hop 4 5 0 1 0 1, .s 21, .s 21], [.g 4 7, hop 4 7 0 1 0 1, .s 23, .s 23]], quad 27 2⟩,
    ⟨1, 1, 6, 9, [quad 14, quad 28, quad 31, [.g 4 6, hop 4 6 0 1 0 1, .s 22, .s 22], [.g 4 7, hop 4 7 0 1 0 1, .s 23, .s 23]], quad 31 4⟩,
    ⟨1, 1, 7, 8, [quad 13, quad 14, quad 15, quad 29, quad 30, [.g 4 7, hop 4 7 0 1 0 1, .s 23, .s 23]], quad 13 4⟩]⟩,
  ⟨2, -2, 1, -8, 0, [(0, 8, 1), (-1, -2, 1)], 0, 8, 1, 8, -1, -2, 1, 8,
   [⟨-10, 1, 0, 13, [quad 56, [hop 6 10 0 0 0 1, .s 50, hop 6 10 0 0 1 2, .s 50], quad 1, quad 8], [hop 6 10 3 0 0 1, .s 50 3, hop 6 10 3 0 1 2, .s 50 3]⟩,
    ⟨-10, 1, 1, 14, cone [57, 59, 0, 3, 9], quad 0 2⟩,
    ⟨-10, 1, 2, 18, cone [58, 60, 4, 16, 10], quad 4 1⟩,
    ⟨-10, 1, 3, 14, cone [59, 1, 5, 9, 11], quad 9 1⟩,
    ⟨-10, 1, 4, 17, cone [60, 2, 6, 10, 12], quad 6 1⟩,
    ⟨-10, 1, 5, 15, cone [61, 3, 7, 13, 15], quad 3 2⟩,
    ⟨-10, 1, 6, 16, cone [62, 4, 7, 14, 15], quad 14⟩,
    ⟨-10, 1, 7, 16, cone [61, 62, 63, 5, 6, 15], quad 5 2⟩,
    ⟨-9, 1, 0, 12, [quad 0, [hop 6 2 0 0 0 1, .s 58, hop 6 2 0 0 1 2, .s 58], quad 9, quad 16], [hop 6 2 3 0 0 1, .s 58 3, hop 6 2 3 0 1 2, .s 58 3]⟩,
    ⟨-9, 1, 1, 13, cone [1, 3, 8, 11, 17], quad 8 2⟩,
    ⟨-9, 1, 2, 17, cone [2, 4, 12, 24, 18], quad 12 1⟩,
    ⟨-9, 1, 3, 13, cone [3, 9, 13, 17, 19], quad 17 1⟩,
    ⟨-9, 1, 4, 16, cone [4, 10, 14, 18, 20], quad 14 1⟩,
    ⟨-9, 1, 5, 14, cone [5, 11, 15, 21, 23], quad 11 2⟩,
    ⟨-9, 1, 6, 15, cone [6, 12, 15, 22, 23], quad 22⟩,
    ⟨-9, 1, 7, 15, cone [5, 6, 7, 13, 14, 23], quad 13 2⟩,
    ⟨-8, 1, 0, 11, [quad 8, [.g 6 58, .s 2, hop 6 58 0 0 1 1, .s 2], quad 17, quad 24], [hop 6 58 3, .s 2 3, hop 6 58 3 0 1 1, .s 2 3]⟩,
    ⟨-8, 1, 1, 12, cone [9, 11, 16, 19, 25], quad 16 2⟩,
    ⟨-8, 1, 2, 16, cone [10, 12, 20, 32, 26], quad 20 1⟩,
    ⟨-8, 1, 3, 12, cone [11, 17, 21, 25, 27], quad 25 1⟩,
    ⟨-8, 1, 4, 15, cone [12, 18, 22, 26, 28], quad 22 1⟩,
    ⟨-8, 1, 5, 13, cone [13, 19, 23, 29, 31], quad 19 2⟩,
    ⟨-8, 1, 6, 14, cone [14, 20, 23, 30, 31], quad 30⟩,
    ⟨-8, 1, 7, 14, cone [13, 14, 15, 21, 22, 31], quad 21 2⟩,
    ⟨-7, 1, 0, 10, [quad 16, [.g 6 50, .s 10, hop 6 50 0 0 1 1, .s 10], quad 25, quad 32], [hop 6 50 3, .s 10 3, hop 6 50 3 0 1 1, .s 10 3]⟩,
    ⟨-7, 1, 1, 11, cone [17, 19, 24, 27, 33], quad 24 2⟩,
    ⟨-7, 1, 2, 15, cone [18, 20, 28, 40, 34], quad 28 1⟩,
    ⟨-7, 1, 3, 11, cone [19, 25, 29, 33, 35], quad 33 1⟩,
    ⟨-7, 1, 4, 14, cone [20, 26, 30, 34, 36], quad 30 1⟩,
    ⟨-7, 1, 5, 12, cone [21, 27, 31, 37, 39], quad 27 2⟩,
    ⟨-7, 1, 6, 13, cone [22, 28, 31, 38, 39], quad 38⟩,
    ⟨-7, 1, 7, 13, cone [21, 22, 23, 29, 30, 39], quad 29 2⟩,
    ⟨-6, 1, 0, 9, [quad 24, [.g 6 42, .s 18, hop 6 42 0 0 1 1, .s 18], quad 33, quad 40], [hop 6 42 3, .s 18 3, hop 6 42 3 0 1 1, .s 18 3]⟩,
    ⟨-6, 1, 1, 10, cone [25, 27, 32, 35, 41], quad 32 2⟩,
    ⟨-6, 1, 2, 14, cone [26, 28, 36, 48, 42], quad 36 1⟩,
    ⟨-6, 1, 3, 10, cone [27, 33, 37, 41, 43], quad 41 1⟩,
    ⟨-6, 1, 4, 13, cone [28, 34, 38, 42, 44], quad 38 1⟩,
    ⟨-6, 1, 5, 11, cone [29, 35, 39, 45, 47], quad 35 2⟩,
    ⟨-6, 1, 6, 12, cone [30, 36, 39, 46, 47], quad 46⟩,
    ⟨-6, 1, 7, 12, cone [29, 30, 31, 37, 38, 47], quad 37 2⟩,
    ⟨-5, 1, 0, 8, [quad 32, [.g 6 34, .s 26, hop 6 34 0 0 1 1, .s 26], quad 41, quad 48], [hop 6 34 3, .s 26 3, hop 6 34 3 0 1 1, .s 26 3]⟩,
    ⟨-5, 1, 1, 9, cone [33, 35, 40, 43, 49], quad 40 2⟩,
    ⟨-5, 1, 2, 13, cone [34, 36, 44, 56, 50], quad 44 1⟩,
    ⟨-5, 1, 3, 9, cone [35, 41, 45, 49, 51], quad 49 1⟩,
    ⟨-5, 1, 4, 12, cone [36, 42, 46, 50, 52], quad 46 1⟩,
    ⟨-5, 1, 5, 10, cone [37, 43, 47, 53, 55], quad 43 2⟩,
    ⟨-5, 1, 6, 11, cone [38, 44, 47, 54, 55], quad 54⟩,
    ⟨-5, 1, 7, 11, cone [37, 38, 39, 45, 46, 55], quad 45 2⟩,
    ⟨-4, 1, 0, 7, [quad 40, [.g 6 26, .s 34, hop 6 26 0 0 1 1, .s 34], quad 49, quad 56], [hop 6 26 3, .s 34 3, hop 6 26 3 0 1 1, .s 34 3]⟩,
    ⟨-4, 1, 1, 8, cone [41, 43, 48, 51, 57], quad 48 2⟩,
    ⟨-4, 1, 2, 12, [quad 42, quad 44, quad 52, [hop 5 0 0 0 0 1, hop 5 0 0 1 0 2, .s 0, .s 0], quad 58], quad 52 1⟩,
    ⟨-4, 1, 3, 8, cone [43, 49, 53, 57, 59], quad 57 1⟩,
    ⟨-4, 1, 4, 11, cone [44, 50, 54, 58, 60], quad 54 1⟩,
    ⟨-4, 1, 5, 9, cone [45, 51, 55, 61, 63], quad 51 2⟩,
    ⟨-4, 1, 6, 10, cone [46, 52, 55, 62, 63], quad 62⟩,
    ⟨-4, 1, 7, 10, cone [45, 46, 47, 53, 54, 63], quad 53 2⟩,
    ⟨-3, 1, 0, 6, [quad 48, [.g 6 18, .s 42, hop 6 18 0 0 1 1, .s 42], quad 57, [.g 5 0, hop 5 0 0 1 0 1, .s 0, .s 0]], [hop 6 18 3, .s 42 3, hop 6 18 3 0 1 1, .s 42 3]⟩,
    ⟨-3, 1, 1, 7, [quad 49, quad 51, quad 56, quad 59, [.g 5 1, hop 5 1 0 1 0 1, .s 1, .s 1]], quad 56 2⟩,
    ⟨-3, 1, 2, 11, [quad 50, quad 52, quad 60, [hop 10 0 0 0 0 0 0 0 1, hop 10 0 0 0 0 0 1 0 2, .s 8, .s 8], [.g 5 2, hop 5 2 0 1 0 1, .s 2, .s 2]], quad 60 1⟩,
    ⟨-3, 1, 3, 7, [quad 51, quad 57, quad 61, [.g 5 1, hop 5 1 0 1 0 1, .s 1, .s 1], [.g 5 3, hop 5 3 0 1 0 1, .s 3, .s 3]], [hop 5 1 1, hop 5 1 1 1 0 1, .s 1 1, .s 1 1]⟩,
    ⟨-3, 1, 4, 10, [quad 52, quad 58, quad 62, [.g 5 2, hop 5 2 0 1 0 1, .s 2, .s 2], [.g 5 4, hop 5 4 0 1 0 1, .s 4, .s 4]], quad 62 1⟩,
    ⟨-3, 1, 5, 8, [quad 53, quad 59, quad 63, [.g 5 5, hop 5 5 0 1 0 1, .s 5, .s 5], [.g 5 7, hop 5 7 0 1 0 1, .s 7, .s 7]], quad 59 2⟩,
    ⟨-3, 1, 6, 9, [quad 54, quad 60, quad 63, [.g 5 6, hop 5 6 0 1 0 1, .s 6, .s 6], [.g 5 7, hop 5 7 0 1 0 1, .s 7, .s 7]], [hop 5 7 1, hop 5 7 1 1 0 1, .s 6, .s 6]⟩,
    ⟨-3, 1, 7, 9, [quad 53, quad 54, quad 55, quad 61, quad 62, [.g 5 7, hop 5 7 0 1 0 1, .s 7, .s 7]], quad 61 2⟩]⟩,
  ⟨2, -8, 0, -2, -1, [(-1, 2, 1), (0, -8, 1)], -1, 2, 1, 8, 0, -8, 1, 8,
   [⟨-10, -1, 0, 19, cone [56, 18, 1, 8], quad 1 2⟩,
    ⟨-10, -1, 1, 18, cone [57, 59, 0, 3, 9], quad 3 1⟩,
    ⟨-10, -1, 2, 14, [quad 58, quad 60, quad 4, [hop 6 8 0 0 0 1, hop 6 8 0 1 0 2, .s 48, .s 48], quad 10], [hop 6 8 1 0 0 1, hop 6 8 1 1 0 2, .s 48 1, .s 48 1]⟩,
    ⟨-10, -1, 3, 17, cone [59, 1, 5, 9, 11], quad 5 1⟩,
    ⟨-10, -1, 4, 14, cone [60, 2, 6, 10, 12], quad 10 1⟩,
    ⟨-10, -1, 5, 16, cone [61, 3, 7, 13, 15], quad 13⟩,
    ⟨-10, -1, 6, 15, cone [62, 4, 7, 14, 15], quad 4 2⟩,
    ⟨-10, -1, 7, 16, cone [61, 62, 63, 5, 6, 15], quad 6 2⟩,
    ⟨-9, -1, 0, 18, cone [0, 26, 9, 16], quad 9 2⟩,
    ⟨-9, -1, 1, 17, cone [1, 3, 8, 11, 17], quad 11 1⟩,
    ⟨-9, -1, 2, 13, [quad 2, quad 4, quad 12, [hop 6 0 0 0 0 1, hop 6 0 0 1 0 2, .s 56, .s 56], quad 18], [hop 6 0 1 0 0 1, hop 6 0 1 1 0 2, .s 56 1, .s 56 1]⟩,
    ⟨-9, -1, 3, 16, cone [3, 9, 13, 17, 19], quad 13 1⟩,
    ⟨-9, -1, 4, 13, cone [4, 10, 14, 18, 20], quad 18 1⟩,
    ⟨-9, -1, 5, 15, cone [5, 11, 15, 21, 23], quad 21⟩,
    ⟨-9, -1, 6, 14, cone [6, 12, 15, 22, 23], quad 12 2⟩,
    ⟨-9, -1, 7, 15, cone [5, 6, 7, 13, 14, 23], quad 14 2⟩,
    ⟨-8, -1, 0, 17, cone [8, 34, 17, 24], quad 17 2⟩,
    ⟨-8, -1, 1, 16, cone [9, 11, 16, 19, 25], quad 19 1⟩,
    ⟨-8, -1, 2, 12, [quad 10, quad 12, quad 20, [.g 6 56, hop 6 56 0 1 0 1, .s 0, .s 0], quad 26], [hop 6 56 1, hop 6 56 1 1 0 1, .s 0 1, .s 0 1]⟩,
    ⟨-8, -1, 3, 15, cone [11, 17, 21, 25, 27], quad 21 1⟩,
    ⟨-8, -1, 4, 12, cone [12, 18, 22, 26, 28], quad 26 1⟩,
    ⟨-8, -1, 5, 14, cone [13, 19, 23, 29, 31], quad 29⟩,
    ⟨-8, -1, 6, 13, cone [14, 20, 23, 30, 31], quad 20 2⟩,
    ⟨-8, -1, 7, 14, cone [13, 14, 15, 21, 22, 31], quad 22 2⟩,
    ⟨-7, -1, 0, 16, cone [16, 42, 25, 32], quad 25 2⟩,
    ⟨-7, -1, 1, 15, cone [17, 19, 24, 27, 33], quad 27 1⟩,
    ⟨-7, -1, 2, 11, [quad 18, quad 20, quad 28, [.g 6 48, hop 6 48 0 1 0 1, .s 8, .s 8], quad 34], [hop 6 48 1, hop 6 48 1 1 0 1, .s 8 1, .s 8 1]⟩,
    ⟨-7, -1, 3, 14, cone [19, 25, 29, 33, 35], quad 29 1⟩,
    ⟨-7, -1, 4, 11, cone [20, 26, 30, 34, 36], quad 34 1⟩,
    ⟨-7, -1, 5, 13, cone [21, 27, 31, 37, 39], quad 37⟩,
    ⟨-7, -1, 6, 12, cone [22, 28, 31, 38, 39], quad 28 2⟩,
    ⟨-7, -1, 7, 13, cone [21, 22, 23, 29, 30, 39], quad 30 2⟩,
    ⟨-6, -1, 0, 15, cone [24, 50, 33, 40], quad 33 2⟩,
    ⟨-6, -1, 1, 14, cone [25, 27, 32, 35, 41], quad 35 1⟩,
    ⟨-6, -1, 2, 10, [quad 26, quad 28, quad 36, [.g 6 40, hop 6 40 0 1 0 1, .s 16, .s 16], quad 42], [hop 6 40 1, hop 6 40 1 1 0 1, .s 16 1, .s 16 1]⟩,
    ⟨-6, -1, 3, 13, cone [27, 33, 37, 41, 43], quad 37 1⟩,
    ⟨-6, -1, 4, 10, cone [28, 34, 38, 42, 44], quad 42 1⟩,
    ⟨-6, -1, 5, 12, cone [29, 35, 39, 45, 47], quad 45⟩,
    ⟨-6, -1, 6, 11, cone [30, 36, 39, 46, 47], quad 36 2⟩,
    ⟨-6, -1, 7, 12, cone [29, 30, 31, 37, 38, 47], quad 38 2⟩,
    ⟨-5, -1, 0, 14, cone [32, 58, 41, 48], quad 41 2⟩,
    ⟨-5, -1, 1, 13, cone [33, 35, 40, 43, 49], quad 43 1⟩,
    ⟨-5, -1, 2, 9, [quad 34, quad 36, quad 44, [.g 6 32, hop 6 32 0 1 0 1, .s 24, .s 24], quad 50], [hop 6 32 1, hop 6 32 1 1 0 1, .s 24 1, .s 24 1]⟩,
    ⟨-5, -1, 3, 12, cone [35, 41, 45, 49, 51], quad 45 1⟩,
    ⟨-5, -1, 4, 9, cone [36, 42, 46, 50, 52], quad 50 1⟩,
    ⟨-5, -1, 5, 11, cone [37, 43, 47, 53, 55], quad 53⟩,
    ⟨-5, -1, 6, 10, cone [38, 44, 47, 54, 55], quad 44 2⟩,
    ⟨-5, -1, 7, 11, cone [37, 38, 39, 45, 46, 55], quad 46 2⟩,
    ⟨-4, -1, 0, 13, [quad 40, [hop 1 2 0 0 0 1, .s 2, hop 1 2 0 0 1 2, .s 2], quad 49, quad 56], quad 49 2⟩,
    ⟨-4, -1, 1, 12, cone [41, 43, 48, 51, 57], quad 51 1⟩,
    ⟨-4, -1, 2, 8, [quad 42, quad 44, quad 52, [.g 6 24, hop 6 24 0 1 0 1, .s 32, .s 32], quad 58], [hop 6 24 1, hop 6 24 1 1 0 1, .s 32 1, .s 32 1]⟩,
    ⟨-4, -1, 3, 11, cone [43, 49, 53, 57, 59], quad 53 1⟩,
    ⟨-4, -1, 4, 8, cone [44, 50, 54, 58, 60], quad 58 1⟩,
    ⟨-4, -1, 5, 10, cone [45, 51, 55, 61, 63], quad 61⟩,
    ⟨-4, -1, 6, 9, cone [46, 52, 55, 62, 63], quad 52 2⟩,
    ⟨-4, -1, 7, 10, cone [45, 46, 47, 53, 54, 63], quad 54 2⟩,
    ⟨-3, -1, 0, 12, [quad 48, [hop 7 2 0 0 0 1, .s 10, hop 7 2 0 0 1 2, .s 10], quad 57, [.g 1 0, .s 0, hop 1 0 0 0 1 1, .s 0]], quad 57 2⟩,
    ⟨-3, -1, 1, 11, [quad 49, quad 51, quad 56, quad 59, [.g 1 1, .s 1, hop 1 1 0 0 1 1, .s 1]], quad 59 1⟩,
    ⟨-3, -1, 2, 7, [quad 50, quad 52, quad 60, [.g 6 16, hop 6 16 0 1 0 1, .s 40, .s 40], [.g 1 2, .s 2, hop 1 2 0 0 1 1, .s 2]], [hop 6 16 1, hop 6 16 1 1 0 1, .s 40 1, .s 40 1]⟩,
    ⟨-3, -1, 3, 10, [quad 51, quad 57, quad 61, [.g 1 1, .s 1, hop 1 1 0 0 1 1, .s 1], [.g 1 3, .s 3, hop 1 3 0 0 1 1, .s 3]], quad 61 1⟩,
    ⟨-3, -1, 4, 7, [quad 52, quad 58, quad 62, [.g 1 2, .s 2, hop 1 2 0 0 1 1, .s 2], [.g 1 4, .s 4, hop 1 4 0 0 1 1, .s 4]], [hop 1 2 1, .s 2 1, hop 1 2 1 0 1 1, .s 2 1]⟩,
    ⟨-3, -1, 5, 9, [quad 53, quad 59, quad 63, [.g 1 5, .s 5, hop 1 5 0 0 1 1, .s 5], [.g 1 7, .s 7, hop 1 7 0 0 1 1, .s 7]], [.g 1 7, .s 5, hop 1 7 0 0 1 1, .s 5]⟩,
    ⟨-3, -1, 6, 8, [quad 54, quad 60, quad 63, [.g 1 6, .s 6, hop 1 6 0 0 1 1, .s 6], [.g 1 7, .s 7, hop 1 7 0 0 1 1, .s 7]], quad 60 2⟩,
    ⟨-3, -1, 7, 9, [quad 53, quad 54, quad 55, quad 61, quad 62, [.g 1 7, .s 7, hop 1 7 0 0 1 1, .s 7]], quad 62 2⟩]⟩]

set_option maxRecDepth 100000 in
def F := false
def T := true
/- A separating combination takes one or two inequalities from the first region
and one from the second. The indices come first and missing weights are one. -/
def gap (i j : ℕ) (u : ℕ := 1) (v : ℕ := 1) : List (Bool × ℕ × ℕ) :=
  [(false, i, u), (true, j, v)]

def wedge (i j k : ℕ) (u : ℕ := 1) (v : ℕ := 1) (w : ℕ := 1) : List (Bool × ℕ × ℕ) :=
  [(false, i, u), (false, j, v), (true, k, w)]

def certsData : List (List (List (Bool × ℕ × ℕ))) := [
  [[], wedge 0 2 2 2, wedge 1 2 2 2, gap 1 2, wedge 1 3 2 2, wedge 0 3 2 2, gap 0 2, wedge 0 2 0 1 2, gap 2 0 8, gap 3 1 8, wedge 0 3 1 1 2, gap 3 0 8, gap 2 1 8],
  [wedge 0 2 2 2 1 5, [], wedge 0 2 0 3 4 5, wedge 0 2 0 2 1 5, gap 2 2, wedge 0 2 1 3 4 5, wedge 0 2 1 2 1 5, gap 1 1, wedge 0 2 1 3 4 5, gap 1 0, gap 0 1, wedge 0 2 0 16 8 5, gap 0 0],
  [wedge 0 2 1 1 2 5, wedge 0 2 2 4 3 5, [], wedge 1 2 0 2 1 5, wedge 1 2 0 3 4 5, gap 2 2, wedge 0 2 2 1 2 5, gap 0 0, gap 1 1, wedge 1 2 1 16 8 5, gap 1 0, gap 0 1, [(F, 0, 2), (T, 0, 2), (T, 1, 1)]],
  [gap 2 1, wedge 0 2 2 1 2, wedge 0 2 1 2, [], wedge 1 2 0 2, wedge 0 2 0 2, gap 2 2, wedge 0 2 0 2, gap 0 0 8, gap 1 1 8, wedge 1 2 1 2, gap 1 0 8, gap 0 1 8],
  [wedge 0 2 3 2 1 5, gap 2 2, wedge 0 2 1 3 4 5, wedge 0 2 1 2 1 5, [], wedge 0 2 0 3 4 5, wedge 0 2 0 2 1 5, gap 0 1, wedge 0 2 0 16 8 5, gap 0 0, gap 1 1, wedge 0 2 1 3 4 5, gap 1 0],
  [wedge 0 2 0 1 2 5, wedge 1 2 0 3 4 5, gap 2 2, wedge 0 2 2 1 2 5, wedge 0 2 2 4 3 5, [], wedge 1 2 0 2 1 5, gap 1 0, gap 0 1, [(F, 0, 2), (T, 0, 2), (T, 1, 1)], gap 0 0, gap 1 1, wedge 1 2 1 16 8 5],
  [gap 2 0, wedge 1 2 0 2, wedge 0 2 0 2, gap 2 2, wedge 0 2 2 1 2, wedge 0 2 1 2, [], wedge 1 2 1 2, gap 1 0 8, gap 0 1 8, wedge 0 2 0 2, gap 0 0 8, gap 1 1 8],
  [wedge 0 1 2 1 1 4, gap 1 1, gap 0 0, wedge 0 1 0 1 1 4, gap 1 0, gap 0 1, wedge 0 1 1 1 1 4, [], gap 0 1, wedge 0 1 1 2 2, gap 0 0, wedge 0 1 0 2 2, gap 1 0],
  [gap 0 2 1 8, wedge 0 1 1 1 2 2, gap 1 1, gap 0 0 1 8, wedge 0 1 0 1 2 2, gap 1 0, gap 0 1 1 8, gap 1 0, [], gap 0 1, wedge 0 1 1 1 2 2, gap 0 0, wedge 0 1 0 1 2 2],
  [gap 1 3 1 8, gap 0 1, wedge 0 1 1 2 1 2, gap 1 1 1 8, gap 0 0, wedge 0 1 0 2 1 2, gap 1 0 1 8, wedge 0 1 0 2 1 2, gap 1 0, [], gap 0 1, wedge 0 1 1 2 1 2, gap 0 0],
  [wedge 0 1 3 1 1 4, gap 1 0, gap 0 1, wedge 0 1 1 1 1 4, gap 1 1, gap 0 0, wedge 0 1 0 1 1 4, gap 0 0, wedge 0 1 0 2 2, gap 1 0, [], gap 0 1, wedge 0 1 1 2 2],
  [gap 0 3 1 8, wedge 0 1 0 1 2 2, gap 1 0, gap 0 1 1 8, wedge 0 1 1 1 2 2, gap 1 1, gap 0 0 1 8, wedge 0 1 1 1 2 2, gap 0 0, wedge 0 1 0 1 2 2, gap 1 0, [], gap 0 1],
  [gap 1 2 1 8, gap 0 0, wedge 0 1 0 2 1 2, gap 1 0 1 8, gap 0 1, wedge 0 1 1 2 1 2, gap 1 1 1 8, gap 0 1, wedge 0 1 1 2 1 2, gap 0 0, wedge 0 1 0 2 1 2, gap 1 0, []]]

def cfg : GalCert.Cfg 8 := ⟨adj, (0, 0, 7), 8, regsData, certsData, 0, 7⟩

set_option maxRecDepth 100000 in
/-- Verify the distance and adjacency conditions one region at a time. -/
def valid (r : ℕ) : Bool :=
  GalCert.Cfg.okRegCoord (cfg.reg r) &&
  (List.range (cfg.reg r).bases.length).all (fun b => cfg.okBase r b)

set_option maxRecDepth 100000 in
theorem valid0 : valid 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem valid1 : valid 1 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem valid2 : valid 2 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem valid3 : valid 3 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem valid4 : valid 4 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem valid5 : valid 5 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem valid6 : valid 6 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem valid7 : valid 7 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem valid8 : valid 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem valid9 : valid 9 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem valid10 : valid 10 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem valid11 : valid 11 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem valid12 : valid 12 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem hc : cfg.check = true := by
  rw [GalCert.Cfg.check, Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨by decide +kernel, ?_⟩, by decide +kernel⟩
  rw [List.all_eq_true]
  intro r hr
  rw [List.mem_range] at hr
  change r < 13 at hr
  interval_cases r
  exacts [valid0, valid1, valid2, valid3, valid4, valid5, valid6, valid7, valid8, valid9, valid10, valid11, valid12]

theorem hV : cfg.vbound 20 = true := by decide +kernel

theorem hball : ∀ n, ball n = GalCert.ball cfg.adj cfg.x0 n
  | 0 => rfl
  | n + 1 => by rw [ball, GalCert.ball, hball n]; rfl

theorem ha (n : ℕ) (hn : 1 ≤ n) : a n = (cfg.A n : ℤ) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [a, hball, hball]
  exact GalCert.Cfg.card_step hc k

/-- The first values of the sphere counts, checked in small blocks. -/
def tab : List ℕ := [1, 6, 10, 16, 20, 24, 30, 34, 40, 46, 50, 56, 60, 64, 70, 74, 80, 86, 90, 96, 100, 104, 110, 114, 120, 126, 130, 136, 140, 144, 150, 154, 160, 166, 170, 176, 180, 184, 190, 194, 200, 206, 210]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem tab0 : (List.range' 0 5).map cfg.A = [1, 6, 10, 16, 20] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem tab5 : (List.range' 5 5).map cfg.A = [24, 30, 34, 40, 46] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem tab10 : (List.range' 10 5).map cfg.A = [50, 56, 60, 64, 70] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem tab15 : (List.range' 15 5).map cfg.A = [74, 80, 86, 90, 96] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem tab20 : (List.range' 20 5).map cfg.A = [100, 104, 110, 114, 120] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem tab25 : (List.range' 25 5).map cfg.A = [126, 130, 136, 140, 144] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem tab30 : (List.range' 30 5).map cfg.A = [150, 154, 160, 166, 170] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem tab35 : (List.range' 35 5).map cfg.A = [176, 180, 184, 190, 194] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem tab40 : (List.range' 40 3).map cfg.A = [200, 206, 210] := by decide +kernel

set_option maxRecDepth 10000 in
theorem tab_eq {n : ℕ} (hn : n < 43) : cfg.A n = tab.getD n 0 := by
  have h : (List.range 43).map cfg.A = tab := by
    rw [show List.range 43 = List.range' 0 5 ++ List.range' 5 5 ++ List.range' 10 5 ++ List.range' 15 5 ++ List.range' 20 5 ++ List.range' 25 5 ++ List.range' 30 5 ++ List.range' 35 5 ++ List.range' 40 3 by decide +kernel]
    simp only [List.map_append, tab0, tab5, tab10, tab15, tab20, tab25, tab30, tab35, tab40]
    rfl
  have h' : n < ((List.range 43).map cfg.A).length := by simpa using hn
  rw [← h, List.getD_eq_getElem _ _ h']
  simp

set_option maxHeartbeats 4000000 in
theorem cert (cs : List (ℤ × ℕ)) (h : ∀ p ∈ cs, 36 + p.2 ≤ 43)
    (hw : ∀ n < 36, (cs.map fun p => p.1 * (tab.getD (n + p.2) 0 : ℤ)).sum = 0) :
    ∀ n < 36, (cs.map fun p => p.1 * (cfg.A (n + p.2) : ℤ)).sum = 0 := by
  intro n hn
  refine Eq.trans (congrArg List.sum ?_) (hw n hn)
  apply List.map_congr_left
  intro p hp
  rw [tab_eq (n := n + p.2) (by have := h p hp; omega)]

set_option maxHeartbeats 4000000 in
theorem hrec : ∀ k, (([(1, 7), (-2, 6), (1, 5), (1, 3), (-2, 2), (1, 1)] : List (ℤ × ℕ)).map fun p => p.1 * (cfg.A (k + p.2) : ℤ)).sum = 0 :=
  GalCert.Cfg.lin_zero hc hV _ (by decide) (cert _ (by decide +kernel) (by decide +kernel))

set_option maxHeartbeats 4000000 in
theorem hgfw : ∀ n < 20 + 2 * cfg.L, ((GalCert.csOf [1, -2, 1, 0, 1, -2, 1] 7).map fun p => p.1 * (cfg.A (n + p.2) : ℤ)).sum = 0 :=
  cert _ (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem hsmall : ∀ n < 7, GalCert.conv a [1, -2, 1, 0, 1, -2, 1] n = ([1, 4, -1, 2, -1, 4, 1] : List ℤ).getD n 0 := by
  have e : a = fun n => if n < 43 then (tab.getD n 0 : ℤ) else (cfg.A n : ℤ) := by
    funext n
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; rfl
    · rw [ha n h]
      split
      · rw [tab_eq (by assumption)]
      · rfl
  rw [e]
  decide +kernel

end P315306

open PowerSeries OMA.S_oeis_a315306 in
theorem OMA.solution : type_of% @OMA.S_oeis_a315306.main := by
  refine ⟨?_, ?_⟩
  · intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 7 := ⟨n - 7, by omega⟩
    have h := P315306.hrec k
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
    simp (disch := omega) only [Nat.reduceSubDiff, P315306.ha]
    linarith
  · have hD : ((X - 1)^2*(X^4 + 1) : PowerSeries ℤ) = GalCert.polyOf [1, -2, 1, 0, 1, -2, 1] := by
      simp only [GalCert.polyOf, map_neg, map_one, map_zero, map_ofNat, map_intCast]; ring
    have hP : (X^6 + 4*X^5 - X^4 + 2*X^3 - X^2 + 4*X + 1 : PowerSeries ℤ) = GalCert.polyOf [1, 4, -1, 2, -1, 4, 1] := by
      simp only [GalCert.polyOf, map_neg, map_one, map_zero, map_ofNat, map_intCast]; ring
    rw [hD, hP]
    exact GalCert.Cfg.gf_from P315306.hc P315306.hV a P315306.ha _ _ 7 (by decide) (by decide) P315306.hgfw P315306.hsmall
