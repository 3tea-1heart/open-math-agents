import OMAStatements.S_mo_315892
import Mathlib
-- Credit: @pankajarm

namespace OMA.X209w1A

open OMA.S_mo_315892

theorem sw {g ℓ : ℕ} (P : Fin (2 * g) → ZMod ℓ) (k : Fin g) :
    stdWeil g ℓ P (Pi.single ⟨2 * k.1 + 1, by omega⟩ 1) = P ⟨2 * k.1, by omega⟩ ∧
    stdWeil g ℓ P (Pi.single ⟨2 * k.1, by omega⟩ 1) = -P ⟨2 * k.1 + 1, by omega⟩ := by
  simp [stdWeil, Pi.single_apply, Fin.val_inj, show ∀ a b, 2 * a ≠ 2 * b + 1 by omega,
    show ∀ a b, 2 * a + 1 ≠ 2 * b by omega]

theorem nondeg {g ℓ : ℕ} (P : Fin (2 * g) → ZMod ℓ) (hP : P ≠ 0) : ∃ Q, stdWeil g ℓ P Q ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hP
  have ⟨h1, h2⟩ := sw P ⟨i.1 / 2, by omega⟩
  obtain h | h : 2 * (i.1 / 2) = i.1 ∨ 2 * (i.1 / 2) + 1 = i.1 := by omega
  · exact ⟨_, h1.trans_ne (by simpa [h] using hi)⟩
  · exact ⟨_, h2.trans_ne (by simpa [h] using hi)⟩

theorem isW (ℓ g : ℕ) (φ : (Fin (2 * g) → ZMod ℓ) ≃ₗ[ZMod ℓ] (Fin (2 * g) → ZMod ℓ)) :
    IsWeilPairing g ℓ fun u v => stdWeil g ℓ (φ u) (φ v) := by
  have ha : ∀ u v, φ (vAdd u v) = vAdd (φ u) (φ v) := map_add φ
  have hs : ∀ c u, φ (vSmul c u) = vSmul c (φ u) := map_smul φ
  refine ⟨?_, ?_, ?_, ?_, fun u => Finset.sum_eq_zero fun k _ => by ring,
    fun u hu => φ.surjective.exists.1 (nondeg _ (φ.map_ne_zero_iff.2 hu))⟩
  all_goals
    intros
    simp only [stdWeil, ha, hs]
    simp only [vAdd, vSmul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring

theorem li {n ℓ : ℕ} {i j : Fin n} (h : i ≠ j) :
    LinIndep2 (Pi.single i 1 : Fin n → ZMod ℓ) (Pi.single j 1) := fun a b e =>
  ⟨by simpa [vAdd, vSmul, h] using congrFun e i, by simpa [vAdd, vSmul, h.symm] using congrFun e j⟩

end OMA.X209w1A

open OMA.X209w1A OMA.S_mo_315892 in
theorem OMA.solution : type_of% @OMA.S_mo_315892.main := by
  refine ⟨fun ℓ _ g => ⟨isW ℓ g (.refl _ _), fun P hP => ?_⟩,
    fun ℓ _ g ω hω P Q hPQ => ⟨fun a b c d h => ?_, ?_, fun h => ?_⟩,
    fun ℓ _ ω hω P Q hPQ h0 => ?_, fun ℓ _ g hg => ?_, fun ℓ _ g hg P Q hPQ => ?_⟩
  · obtain ⟨Q, hQ⟩ := nondeg P hP
    exact ⟨vSmul (stdWeil g ℓ P Q)⁻¹ Q,
      ((isW ℓ g (.refl _ _)).2.2.2.1 _ _ _).trans (inv_mul_cancel₀ hQ)⟩
  · exact (hPQ (a - c) (b - d) (show (a - c) • P + (b - d) • Q = 0 by
      rw [sub_smul, sub_smul, sub_add_sub_comm, sub_eq_zero]; exact h)).imp sub_eq_zero.1 sub_eq_zero.1
  · rintro ⟨u, ⟨a, b, rfl⟩, v, ⟨c, d, rfl⟩, h⟩ h0
    obtain ⟨h1, h2, h3, h4, h5, -⟩ := hω
    have e := h5 (vAdd P Q)
    rw [h1, h3, h3, h5, h5] at e
    apply h
    simp only [h1, h2, h3, h4, h5, h0]
    linear_combination b * c * e - b * c * h0
  · exact ⟨P, ⟨1, 0, by funext; simp [vAdd, vSmul]⟩, Q, ⟨0, 1, by funext; simp [vAdd, vSmul]⟩, h⟩
  · obtain ⟨-, -, h3, h4, h5, h6⟩ := hω
    have hs := LinearIndependent.pair_iff.2 hPQ
    obtain ⟨v, hv⟩ := h6 P (hs.ne_zero 0)
    obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.1 (show v ∈ Submodule.span (ZMod ℓ) {P, Q} by
      rw [← Matrix.range_cons_cons_empty P Q ![], hs.span_eq_top_of_card_eq_finrank (by simp)]; trivial)
    exact hv ((h3 P (vSmul a P) (vSmul b Q)).trans (by rw [h4, h4, h5, h0]; ring))
  · refine ⟨Pi.single ⟨0, by omega⟩ 1, Pi.single ⟨2, by omega⟩ 1, li (by simp), ?_⟩
    rintro m u ⟨a, b, rfl⟩ v ⟨c, d, rfl⟩
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun k _ => ?_)
    simp [vAdd, vSmul, Pi.single_apply]
  · have hs := LinearIndependent.pair_iff.2 hPQ
    obtain ⟨φ, hφ⟩ := Submodule.exists_linearEquiv_restrict_eq ((Module.Basis.span hs).equiv
      (Module.Basis.span ((Pi.basisFun (ZMod ℓ) (Fin (2 * g))).linearIndependent.comp
        (Fin.castLE (show 2 ≤ 2 * g by omega)) (Fin.castLE_injective _))) (.refl _))
    have h i : φ (![P, Q] i) = Pi.single (Fin.castLE (show 2 ≤ 2 * g by omega) i) 1 := by
      have e := (hφ (Module.Basis.span hs i)).symm
      rw [Module.Basis.equiv_apply, Module.Basis.span_apply] at e
      simpa [Module.Basis.span_apply] using e
    exact ⟨_, isW ℓ g φ, (congrArg₂ (stdWeil g ℓ) (h 0) (h 1)).trans
      ((sw _ ⟨0, by omega⟩).1.trans (Pi.single_eq_same _ _))⟩
