import OMAReductions.R_wpc_new_digraph_reconstruction_conjecture_R2_H1_R1
import Mathlib

-- Reduction wpc-new-digraph-reconstruction-conjecture.R2.H1.R1.H2.R1
-- Credit: @TheBeems
-- A single deleted vertex covering every close unequal degree pair suffices.
-- Equal degree pairs are harmless even at high multiplicity.

namespace OMA.R_wpc_new_digraph_reconstruction_conjecture_R2_H1_R1_H2_R1
open OMA.S_wpc_new_digraph_reconstruction_conjecture Finset Classical

private theorem extendCard {V W : Type} (v : V) (w : W)
    (e : {x : V // x ≠ v} ≃ {y : W // y ≠ w}) :
    ∃ F : V ≃ W, F v = w ∧ ∀ x : {x : V // x ≠ v}, F x = (e x).val := by
  classical
  let F : V ≃ W :=
    { toFun := fun x => if hx : x = v then w else (e ⟨x, hx⟩).val
      invFun := fun y => if hy : y = w then v else (e.symm ⟨y, hy⟩).val
      left_inv := by
        intro x
        by_cases hx : x = v
        · subst x
          simp
        · simp only [dif_neg hx, dif_neg (e ⟨x, hx⟩).property]
          exact congrArg Subtype.val (e.symm_apply_apply ⟨x, hx⟩)
      right_inv := by
        intro y
        by_cases hy : y = w
        · subst y
          simp
        · simp only [dif_neg hy, dif_neg (e.symm ⟨y, hy⟩).property]
          exact congrArg Subtype.val (e.apply_symm_apply ⟨y, hy⟩) }
  refine ⟨F, ?_, ?_⟩
  · simp [F]
  · intro x
    simp [F, x.property]

private theorem compareAt {V W : Type} [Fintype V] [Fintype W] (F : V ≃ W)
    (v : V) (p : V → Prop) (q : W → Prop) [DecidablePred p] [DecidablePred q]
    (away : ∀ x, x ≠ v → (p x ↔ q (F x))) :
    (univ.filter p).card + (if q (F v) then 1 else 0) =
      (univ.filter q).card + (if p v then 1 else 0) := by
  classical
  let a := fun x => if p x then 1 else (0 : ℕ)
  let b := fun y => if q y then 1 else (0 : ℕ)
  have ea : ∑ x, a x = (univ.filter p).card := by simp [a, ← sum_filter]
  have eb : ∑ y, b y = (univ.filter q).card := by simp [b, ← sum_filter]
  have same : ∑ x ∈ univ.erase v, a x = ∑ x ∈ univ.erase v, b (F x) := by
    apply sum_congr rfl
    intro x hx
    simp [a, b, away x (mem_erase.mp hx).1]
  have h := sum_erase_add _ a (mem_univ v)
  have k := sum_erase_add _ (fun x => b (F x)) (mem_univ v)
  rw [ea, same] at h
  rw [F.sum_comp b, eb] at k
  change (univ.filter p).card + b (F v) = (univ.filter q).card + a v
  omega

def H1 : Prop :=
  ∀ (V W : Type) [Fintype V] [Fintype W] (D : Digraph V) (E : Digraph W),
    (∀ v, ¬ D.Adj v v) → (∀ w, ¬ E.Adj w w) → 4 ≤ Fintype.card V →
    (∃ u v, D.Adj u v ∧ ¬ D.Adj v u) →
    (∀ v, (∃ a, D.Adj a v ∧ D.Adj v a) ∧ (∃ b, b ≠ v ∧ ¬ D.Adj b v ∧ ¬ D.Adj v b)) →
    ∀ f : V ≃ W,
      (∀ v, CardsIso D E v (f v) ∧ outDeg D v = outDeg E (f v) ∧ inDeg D v = inDeg E (f v)) →
      let close := fun x y : V =>
        outDeg D x ≤ outDeg D y + 1 ∧ outDeg D y ≤ outDeg D x + 1 ∧
        inDeg D x ≤ inDeg D y + 1 ∧ inDeg D y ≤ inDeg D x + 1 ∧
        (outDeg D x ≠ outDeg D y ∨ inDeg D x ≠ inDeg D y)
      (∀ v, ∃ x y, x ≠ v ∧ y ≠ v ∧ close x y ∧ outDeg D x ≠ outDeg D y) →
      Nonempty (D.Adj ≃r E.Adj)

def H2 : Prop :=
  ∀ (V W : Type) [Fintype V] [Fintype W] (D : Digraph V) (E : Digraph W),
    (∀ v, ¬ D.Adj v v) → (∀ w, ¬ E.Adj w w) → 4 ≤ Fintype.card V →
    (∃ u v, D.Adj u v ∧ ¬ D.Adj v u) →
    (∀ v, (∃ a, D.Adj a v ∧ D.Adj v a) ∧ (∃ b, b ≠ v ∧ ¬ D.Adj b v ∧ ¬ D.Adj v b)) →
    ∀ f : V ≃ W,
      (∀ v, CardsIso D E v (f v) ∧ outDeg D v = outDeg E (f v) ∧ inDeg D v = inDeg E (f v)) →
      let close := fun x y : V =>
        outDeg D x ≤ outDeg D y + 1 ∧ outDeg D y ≤ outDeg D x + 1 ∧
        inDeg D x ≤ inDeg D y + 1 ∧ inDeg D y ≤ inDeg D x + 1 ∧
        (outDeg D x ≠ outDeg D y ∨ inDeg D x ≠ inDeg D y)
      (∀ v, ∃ x y, x ≠ v ∧ y ≠ v ∧ close x y) →
      (∃ v, ∀ x y, x ≠ v → y ≠ v → close x y → outDeg D x = outDeg D y) →
      Nonempty (D.Adj ≃r E.Adj)

theorem main : H1 → H2 → OMA.R_wpc_new_digraph_reconstruction_conjecture_R2_H1_R1.H2 := by
  classical
  intro one two V W _ _ D E dl el size asymm both f cards
  let close := fun x y : V =>
        outDeg D x ≤ outDeg D y + 1 ∧ outDeg D y ≤ outDeg D x + 1 ∧
        inDeg D x ≤ inDeg D y + 1 ∧ inDeg D y ≤ inDeg D x + 1 ∧
        (outDeg D x ≠ outDeg D y ∨ inDeg D x ≠ inDeg D y)
  by_cases crowded : ∀ v, ∃ x y, x ≠ v ∧ y ≠ v ∧ close x y
  · by_cases out : ∀ v, ∃ x y, x ≠ v ∧ y ≠ v ∧ close x y ∧ outDeg D x ≠ outDeg D y
    · exact one V W D E dl el size asymm both f cards out
    push Not at out
    exact two V W D E dl el size asymm both f cards crowded out
  push Not at crowded
  obtain ⟨v, safe⟩ := crowded
  obtain ⟨e⟩ := (cards v).1
  obtain ⟨F, fv, fe⟩ := extendCard v (f v) e.toEquiv
  have away (x y : V) (hx : x ≠ v) (hy : y ≠ v) :
      E.Adj (F x) (F y) ↔ D.Adj x y := by
    rw [show F x = _ from fe ⟨x, hx⟩, show F y = _ from fe ⟨y, hy⟩]
    exact e.map_rel_iff
  have incident (x : V) (hx : x ≠ v) :
      (E.Adj (F x) (F v) ↔ D.Adj x v) ∧ (E.Adj (F v) (F x) ↔ D.Adj v x) := by
    let y := f.symm (F x)
    have fy : f y = F x := f.apply_symm_apply _
    have hy : y ≠ v := by
      intro eq
      exact hx (F.injective (fy.symm.trans ((congrArg f eq).trans fv.symm)))
    have ho : outDeg D x + (if E.Adj (F x) (F v) then 1 else 0) =
        outDeg E (F x) + (if D.Adj x v then 1 else 0) :=
      compareAt F v (D.Adj x) (E.Adj (F x)) (fun z hz => (away x z hx hz).symm)
    have hi : inDeg D x + (if E.Adj (F v) (F x) then 1 else 0) =
        inDeg E (F x) + (if D.Adj v x then 1 else 0) :=
      compareAt F v (fun z => D.Adj z x) (fun z => E.Adj z (F x))
        (fun z hz => (away z x hz hx).symm)
    obtain ⟨oy, iy⟩ := (cards y).2
    rw [fy] at oy iy
    rw [← oy] at ho
    rw [← iy] at hi
    have no := safe x y hx hy
    dsimp only [close] at no
    have bo : outDeg D x ≤ outDeg D y + 1 ∧ outDeg D y ≤ outDeg D x + 1 := by
      split_ifs at ho <;> omega
    have bi : inDeg D x ≤ inDeg D y + 1 ∧ inDeg D y ≤ inDeg D x + 1 := by
      split_ifs at hi <;> omega
    have same : outDeg D x = outDeg D y ∧ inDeg D x = inDeg D y := by
      by_contra! diff
      exact no ⟨bo.1, bo.2, bi.1, bi.2, by omega⟩
    constructor
    · constructor <;> intro h <;> by_contra hn <;> simp [h, hn] at ho <;> omega
    · constructor <;> intro h <;> by_contra hn <;> simp [h, hn] at hi <;> omega
  refine ⟨{ toEquiv := F, map_rel_iff' := ?_ }⟩
  intro x y
  change E.Adj (F x) (F y) ↔ D.Adj x y
  by_cases hx : x = v
  · subst x
    by_cases hy : y = v
    · subst y
      simp [dl, el]
    · exact (incident y hy).2
  · by_cases hy : y = v
    · subst y
      exact (incident x hx).1
    · exact away x y hx hy

end OMA.R_wpc_new_digraph_reconstruction_conjecture_R2_H1_R1_H2_R1
