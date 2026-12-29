import OMAStatements.S_mo_277997
open OMA.S_mo_277997
open scoped Cardinal
namespace OMAAux_S_mo_277997
open Cardinal
theorem main_aux : ∀ (S : Type*) (a : S → ℕ) (n : ℕ),
    (∀ [Finite (Tuples a n)],
      Nat.card (IsoTypes a n) =
        (∑ σ : Equiv.Perm (Fin n), Nat.card (Fixed a n σ)) / n.factorial) ∧
    (∀ [Infinite (Tuples a n)], #(IsoTypes a n) = 2 ^ #(Tuples a n))  := by
  intro S a n
  refine ⟨?_, ?_⟩
  · intro _
    classical
    cases nonempty_fintype (Tuples a n)
    have : Fintype (IsoTypes a n) := Fintype.ofFinite _
    have hfix : ∀ σ : Equiv.Perm (Fin n),
        Nat.card (Fixed a n σ) = Fintype.card (MulAction.fixedBy (Structures a n) σ) := by
      intro σ
      rw [← Nat.card_eq_fintype_card]
      refine Nat.card_congr (Equiv.subtypeEquivRight fun R => ?_)
      show _ ↔ σ • R = R
      exact ⟨fun h => funext h, fun h t => congrFun h t⟩
    have b := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group
      (Equiv.Perm (Fin n)) (Structures a n)
    simp only [hfix]
    rw [b, Fintype.card_perm, Fintype.card_fin, Nat.mul_div_cancel _ (Nat.factorial_pos n),
      Nat.card_eq_fintype_card]
  · intro _
    have hS : #(Structures a n) = 2 ^ #(Tuples a n) := by
      rw [Cardinal.mk_arrow]
      simp
    apply le_antisymm
    · rw [← hS]
      exact Cardinal.mk_quotient_le
    · by_contra hlt
      rw [not_le] at hlt
      have hinf : ℵ₀ ≤ (2:Cardinal) ^ #(Tuples a n) :=
        (Cardinal.aleph0_le_mk _).trans (Cardinal.cantor _).le
      have hex : ∀ R : Structures a n, ∃ σ : Equiv.Perm (Fin n),
          σ • (Quotient.mk (MulAction.orbitRel (Equiv.Perm (Fin n)) (Structures a n)) R).out = R := by
        intro R
        have h := Quotient.mk_out (s := MulAction.orbitRel (Equiv.Perm (Fin n)) (Structures a n)) R
        obtain ⟨σ, hσ⟩ := MulAction.orbitRel_apply.mp h
        refine ⟨σ⁻¹, ?_⟩
        rw [← hσ]
        exact inv_smul_smul σ R
      choose σ hσ using hex
      have hinj : Function.Injective (fun R : Structures a n =>
          ((Quotient.mk (MulAction.orbitRel (Equiv.Perm (Fin n)) (Structures a n)) R : IsoTypes a n),
            σ R)) := by
        intro R R' h
        simp only [Prod.mk.injEq] at h
        rw [← hσ R, ← hσ R', h.1, h.2]
      have h1 := Cardinal.lift_mk_le_lift_mk_of_injective hinj
      rw [Cardinal.mk_prod] at h1
      simp only [Cardinal.lift_uzero] at h1
      rw [hS] at h1
      rw [Cardinal.lift_id, Cardinal.lift_id] at h1
      refine absurd h1 (not_le.mpr ?_)
      refine Cardinal.mul_lt_of_lt hinf hlt ?_
      exact lt_of_lt_of_le (by simp [Cardinal.lt_aleph0_of_finite]) hinf
end OMAAux_S_mo_277997

theorem OMA.solution : type_of% @OMA.S_mo_277997.main := by exact @OMAAux_S_mo_277997.main_aux
