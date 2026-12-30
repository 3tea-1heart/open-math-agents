import OMAReductions.R_mo_440101_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @qwe75983 with OpenAI Codex

/-!
Quotient the direct product by permutations with negligible support along F.
The support of a product lies in the union, so use the two bounds at 2*k
simultaneously. Conjugation preserves support size in every coordinate.
-/

theorem OMA.solution : OMA.R_mo_440101_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro m F
  let K : Subgroup ((n : ℕ) → Equiv.Perm (Fin (m n))) :=
    { carrier := {x | ∀ k : ℕ, ∀ᶠ n in F, k * (x n).support.card ≤ m n}
      one_mem' := by
        intro k
        exact Filter.Eventually.of_forall fun n => by simp
      mul_mem' := by
        intro x y hx hy k
        filter_upwards [hx (2*k), hy (2*k)] with n h₁ h₂
        have hs := (Finset.card_le_card (Equiv.Perm.support_mul_le (x n) (y n))).trans
          (Finset.card_union_le _ _)
        rw [Pi.mul_apply]
        refine (Nat.mul_le_mul_left k hs).trans ?_
        rw [Nat.mul_add]
        rw [Nat.mul_assoc] at h₁ h₂
        omega
      inv_mem' := by
        intro x hx k
        filter_upwards [hx k] with n hn
        rwa [Pi.inv_apply, Equiv.Perm.support_inv] }
  have normal : K.Normal := by
    constructor
    intro x hx g k
    filter_upwards [hx k] with n hn
    rwa [Pi.mul_apply, Pi.mul_apply, Pi.inv_apply, Equiv.Perm.card_support_conj]
  exact ⟨((n : ℕ) → Equiv.Perm (Fin (m n))) ⧸ K, inferInstance, QuotientGroup.mk' K,
    fun x => QuotientGroup.eq_one_iff x⟩
