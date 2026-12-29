import OMAReductions.R_mo_178643_R1_H2_R1

open Equiv OMA.S_mo_178643

private lemma top_isTransitive (d : ℕ) :
    IsTransitive (⊤ : Subgroup (Perm (Fin (d + 1)))) := by
  intro x y
  exact ⟨Equiv.swap x y, Subgroup.mem_top _, Equiv.swap_apply_left x y⟩

private lemma one_le_T (d : ℕ) : 1 ≤ T d := by
  classical
  unfold T
  have hfin_conj : Finite (ConjClass (d + 1)) :=
    Finite.of_surjective (Quotient.mk'' : Subgroup (Perm (Fin (d + 1))) → ConjClass (d + 1))
      Quotient.mk''_surjective
  let Sub := {c : ConjClass (d + 1) //
    ∃ G : Subgroup (Perm (Fin (d + 1))), Quotient.mk'' G = c ∧ IsTransitive G}
  have hfin : Finite Sub := @Subtype.finite (ConjClass (d + 1)) hfin_conj _
  have hne : Nonempty Sub := ⟨⟨Quotient.mk'' ⊤, ⊤, rfl, top_isTransitive d⟩⟩
  exact @Nat.card_pos Sub hne hfin

theorem OMA.solution : OMA.R_mo_178643_R1_H2_R1.H1 := by
  refine ⟨one_le_T, fun k => ?_⟩
  calc ((2 : ℝ) ^ k)
      = ∑ _d ∈ Finset.range (2 ^ k), (1 : ℝ) := by simp
    _ ≤ ∑ d ∈ Finset.range (2 ^ k), (T d : ℝ) :=
        Finset.sum_le_sum fun d _ => by exact_mod_cast one_le_T d
