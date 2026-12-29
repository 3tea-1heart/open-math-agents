-- corrects: mo-444014
import Mathlib

/-!
# Skein tree depth on a minimal knot or link diagram

Source: https://mathoverflow.net/questions/444014
Credit: @qadmium (original statement and definitions; corrected version)

Question: "Is the skein tree depth td(L) of every oriented knot or link L always realized by a skein
resolving tree that starts from a minimal crossing diagram of L?" An answer is "a proof that some
minimal diagram always realizes td(L), or a link L and a non-minimal diagram with a resolving tree
of depth smaller than every tree from minimal diagrams".

What changed.
1. The first version was the conjunction of this question with a positive answer to the separate
   sub-question on the knot 9n4 (a non-minimal diagram with a tree of depth 4). A refutation
   of the conjunction would not have said which of the two fails. Only the question itself is kept;
   the definitions used for 9n4 alone are removed.
2. As in the first version, every child may be redrawn as any other diagram of the same link
   (`SameLink`) before the next crossing is chosen; only the root must be the given diagram. This is
   the standard resolving tree: Kaplan, Krcatovich and O'Brien (arXiv:1412.1466, §1) repeat the step
   "at each node (possibly after an isotopy of the diagram)", and Jabłonowski (arXiv:2506.00937,
   §7), whose Question 8.1 this is, starts only from reduced diagrams and prunes a branch with the
   known value of td of the child link, which only makes sense if children may be redrawn. A
   second-reading draft that forbade redrawing (`SameCurve`) asked a different question and is
   withdrawn.

Conventions: oriented polygonal links up to ambient isotopy. On each directed edge a subarc must be
carried forward, so orientations are respected. Subdividing edges isolates a crossing in a small
convex quadrilateral without changing the crossing number. Switch the heights there, or join
incoming to opposite outgoing ends by the two noncrossing sides. A leaf is a diagram of a trivial
link: one that is isotopic to a link with a crossingless diagram.
See Jabłonowski, arXiv:2506.00937, §2.1 and Question 8.1.
-/

namespace OMA.S_mo_444014_c2
open Set

abbrev Plane := ℝ × ℝ
abbrev Space := Plane × ℝ
abbrev Edge := Space × Space
abbrev Drawing := Set Edge
abbrev Shadow := Plane × Plane

noncomputable def along (e : Edge) (t : ℝ) : Space := (1 - t) • e.1 + t • e.2

def shadow (e : Edge) : Shadow := (e.1.1, e.2.1)

noncomputable def turn (e f : Edge) : ℝ :=
  let u := e.2.1 - e.1.1
  let v := f.2.1 - f.1.1
  u.1 * v.2 - u.2 * v.1

def interior (e : Edge) (x : Plane) : Prop :=
  ∃ t ∈ Ioo (0 : ℝ) 1, (along e t).1 = x

def below (e f : Edge) : Prop :=
  ∃ s ∈ Ioo (0 : ℝ) 1, ∃ t ∈ Ioo (0 : ℝ) 1,
    (along e s).1 = (along f t).1 ∧ (along e s).2 < (along f t).2

def Diagram (D : Drawing) : Prop :=
  D.Finite ∧ D.Nonempty ∧
  Prod.fst '' D = Prod.snd '' D ∧ InjOn Prod.fst D ∧ InjOn Prod.snd D ∧
  InjOn Prod.fst (Prod.fst '' D) ∧
  (∀ e ∈ D, e.1.1 ≠ e.2.1 ∧ ∀ f ∈ D, ¬ interior e f.1.1) ∧
  ∀ e ∈ D, ∀ f ∈ D, e ≠ f → ∀ x, interior e x → interior f x →
    turn e f ≠ 0 ∧ (below e f ∨ below f e) ∧
      ∀ h ∈ D, interior h x → h = e ∨ h = f

noncomputable def crossings (D : Drawing) : ℕ :=
  {z : Edge × Edge | z.1 ∈ D ∧ z.2 ∈ D ∧ below z.1 z.2}.ncard

def traceOf (D : Drawing) : Set Space :=
  {x | ∃ e ∈ D, ∃ t ∈ Icc (0 : ℝ) 1, along e t = x}

def SameLink (D E : Drawing) : Prop :=
  ∃ H : unitInterval → Space ≃ₜ Space,
    H 0 = Homeomorph.refl Space ∧
    Continuous (fun z : unitInterval × Space => H z.1 z.2) ∧
    Continuous (fun z : unitInterval × Space => (H z.1).symm z.2) ∧
    H 1 '' traceOf D = traceOf E ∧
    ∀ e ∈ D, ∃ f ∈ E, ∃ a b c d : ℝ,
      0 < a ∧ a < b ∧ b < 1 ∧ 0 < c ∧ c < d ∧ d < 1 ∧
      H 1 (along e a) = along f c ∧ H 1 (along e b) = along f d ∧
      ∀ t ∈ Icc a b, ∃ s ∈ Icc c d, H 1 (along e t) = along f s

def Under (D : Drawing) (u v : Shadow) : Prop :=
  ∃ e ∈ D, ∃ f ∈ D, shadow e = u ∧ shadow f = v ∧ below e f

def Resolution (D E F : Drawing) : Prop :=
  Diagram D ∧ Diagram E ∧ Diagram F ∧
  ∃ e ∈ D, ∃ f ∈ D, below e f ∧
    (∀ h ∈ D, h ≠ e → h ≠ f → ∀ t ∈ Ioo (0 : ℝ) 1,
      (along h t).1 ∉ convexHull ℝ {e.1.1, e.2.1, f.1.1, f.2.1}) ∧
    shadow '' E = shadow '' D ∧
    (∀ u v, Under E u v ↔
      (u = shadow f ∧ v = shadow e) ∨
      (Under D u v ∧ (u, v) ≠ (shadow e, shadow f))) ∧
    F = (D \ {e, f}) ∪ {(e.1, f.2), (f.1, e.2)}

inductive Tree : Drawing → ℕ → Prop where
  | leaf {D E} : Diagram D → Diagram E → SameLink D E → crossings E = 0 → Tree D 0
  | branch {D E F A B : Drawing} {i j : ℕ} :
      Resolution D E F → SameLink E A → SameLink F B →
      Tree A i → Tree B j → Tree D (max i j + 1)

def Minimal (D : Drawing) : Prop :=
  ∀ E, Diagram E → SameLink D E → crossings D ≤ crossings E

/-- Every oriented link has a minimal diagram with a skein resolving tree whose depth is at most the
depth of every skein resolving tree of every diagram of the link. -/
theorem main :
    ∀ L, Diagram L → ∃ D h, SameLink L D ∧ Minimal D ∧ Tree D h ∧
      ∀ E k, SameLink L E → Tree E k → h ≤ k := by
  sorry

end OMA.S_mo_444014_c2