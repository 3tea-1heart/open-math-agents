import OMAReductions.R_mo_107817_R1

-- Reduction mo-107817.R1.H1.R1
-- Credit: @qixingyiguan

namespace OMA.R_mo_107817_R1_H1_R1
open OMA.S_mo_107817

/-- Jordan index bound, independent of the ramification data. -/
def H1 : Prop :=
  ∀ d : ℕ, ∃ J : ℕ, ∀ (G : Type) [Group G] [Finite G]
    (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V], Module.finrank ℝ V ≤ d →
    ∀ ρ : G →* (V ≃ₗᵢ[ℝ] V), Function.Injective ρ →
      ∃ A : Subgroup G, A.index ≤ J ∧ ∀ a b : A, a*b = b*a

/-- Only the abelian representation rank, with no bound on the orders. -/
def H2 : Prop :=
  ∀ d : ℕ, ∀ (A : Type) [CommGroup A] [Finite A]
    (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V], Module.finrank ℝ V ≤ d →
    ∀ ρ : A →* (V ≃ₗᵢ[ℝ] V), Function.Injective ρ →
      ∃ g : Fin d → A, Subgroup.closure (Set.range g) = ⊤

/-- Uniform annihilator for abelian subgroups of bounded index.
There is no representation in this arithmetic input. -/
def H3 : Prop :=
  ∀ (S : Finset ℕ), (∀ p ∈ S, Nat.Prime p) → ∀ J : ℕ, ∃ E : ℕ, 0 < E ∧
    ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K],
      IsUnramifiedOutside S K → IsTamelyRamifiedAt S K →
      ∀ A : Subgroup Gal(K/ℚ), A.index ≤ J → (∀ a b : A, a*b = b*a) →
        ∀ x : A, x ^ E = 1

lemma box_bound {A : Type} [CommGroup A] {d E : ℕ}
    (g : Fin d → A) (gen : Subgroup.closure (Set.range g) = ⊤)
    (pos : 0 < E) (kill : ∀ a : A, a ^ E = 1) :
    Nat.card A ≤ E ^ d := by
  have span (a : A) : ∃ z : Fin d → ℤ, (∏ i, g i ^ z i) = a := by
    have ha : a ∈ Subgroup.closure (Set.range g) := by rw [gen]; exact Subgroup.mem_top _
    induction ha using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨j,rfl⟩ := hx
      refine ⟨fun i => if i = j then 1 else 0, ?_⟩
      rw [Finset.prod_eq_single j]
      · simp
      · intro i _ ne
        simp [ne]
      · simp
    | one => exact ⟨fun _ => 0, by simp⟩
    | mul x y _ _ hx hy =>
      obtain ⟨z,hz⟩ := hx
      obtain ⟨w,hw⟩ := hy
      refine ⟨fun i => z i + w i, ?_⟩
      simp only [zpow_add, Finset.prod_mul_distrib, hz, hw]
    | inv x _ hx =>
      obtain ⟨z,hz⟩ := hx
      refine ⟨fun i => -z i, ?_⟩
      simp only [zpow_neg, Finset.prod_inv_distrib, hz]
  let f := fun v : Fin d → Fin E => ∏ i, g i ^ ((v i).val : ℤ)
  have onto : Function.Surjective f := by
    intro x
    obtain ⟨z,hz⟩ := span x
    have lo (i : Fin d) : 0 ≤ z i % (E : ℤ) :=
      Int.emod_nonneg _ (by omega)
    have hi (i : Fin d) : z i % (E : ℤ) < E :=
      Int.emod_lt_of_pos _ (by omega)
    let v : Fin d → Fin E := fun i =>
      ⟨(z i % (E : ℤ)).toNat, by have := hi i; omega⟩
    refine ⟨v, Eq.trans ?_ hz⟩
    unfold f
    apply Finset.prod_congr rfl
    intro i _
    change g i ^ (((z i % (E : ℤ)).toNat : ℕ) : ℤ) = g i ^ z i
    rw [Int.toNat_of_nonneg (lo i)]
    exact (zpow_eq_zpow_emod' (z i) (kill (g i))).symm
  simpa [Nat.card_fun] using Nat.card_le_card_of_surjective f onto

theorem main : H1 → H2 → H3 → OMA.R_mo_107817_R1.H1 := by
  intro jordan rank exponent S hS d
  obtain ⟨J,hJ⟩ := jordan d
  obtain ⟨E,pos,hE⟩ := exponent S hS J
  refine ⟨J * E ^ d, ?_⟩
  intro K _ _ _ hu ht V _ _ _ hd ρ faithful
  obtain ⟨A,idx,comm⟩ := hJ Gal(K/ℚ) V hd ρ faithful
  have kill := hE K hu ht A idx comm
  letI : CommGroup A := { (inferInstance : Group A) with mul_comm := comm }
  have inj : Function.Injective (ρ.comp A.subtype) := faithful.comp Subtype.val_injective
  obtain ⟨g,gen⟩ := rank d A V hd (ρ.comp A.subtype) inj
  rw [← A.index_mul_card]
  exact Nat.mul_le_mul idx (box_bound g gen pos kill)

end OMA.R_mo_107817_R1_H1_R1
