import OMAReductions.R_finance_matroid_buyer_pricing_R1

/-!
# Proof of `finance-matroid-buyer-pricing.R1.H2` (Tight-Set Decomposition Theorem)

Credit: @zebramaster

Proves `OMA.R_finance_matroid_buyer_pricing_R1.H2`: if `T ⊆ S` is a tight set for `(M₁, M₂)`
(i.e. `B₁ ∩ T` is a basis of `M₁.restrict T` and `B₂ ∩ T` is a basis of `M₂.restrict T` for a
basis partition `S = B₁ ⊔ B₂`), then Dütting–Végh prices `pT` on `T` and `pC` on `S \ T` combine
via `p x := if x ∈ T then pT x - K else pC x` (for sufficiently large `K > 0`) into a
Dütting–Végh price on `S`.
-/

open scoped Classical

namespace FinanceDV_H2

open OMA.S_finance_matroid_buyer_pricing

variable {α : Type} [Fintype α]

private lemma abs_price_le_sum_abs (p : α → ℝ) (X : Set α) :
    |price p X| ≤ ∑ x : α, |p x| := by
  unfold price
  calc |∑ x ∈ Finset.univ.filter (fun x => x ∈ X), p x|
      ≤ ∑ x ∈ Finset.univ.filter (fun x => x ∈ X), |p x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x ∈ Finset.univ, |p x| :=
        Finset.sum_le_univ_sum_of_nonneg (fun _ => abs_nonneg _)

private lemma price_eq_inter_add_sdiff (p : α → ℝ) (X T : Set α) :
    price p X = price p (X ∩ T) + price p (X \ T) := by
  unfold price
  have hdisj : Disjoint (Finset.univ.filter (fun x => x ∈ X ∩ T))
      (Finset.univ.filter (fun x => x ∈ X \ T)) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_inter_iff, Set.mem_sdiff] at h1 h2
    exact h2.2 h1.2
  have hunion : Finset.univ.filter (fun x => x ∈ X ∩ T) ∪
      Finset.univ.filter (fun x => x ∈ X \ T) = Finset.univ.filter (fun x => x ∈ X) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Set.mem_inter_iff, Set.mem_sdiff]
    constructor
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    · intro hx; by_cases ht : x ∈ T; exact Or.inl ⟨hx, ht⟩; exact Or.inr ⟨hx, ht⟩
  have hsum := Finset.sum_union hdisj (f := p)
  rw [hunion] at hsum
  convert hsum using 2 <;> (congr 1; ext x; simp)

private lemma price_ite_of_subset (pT pC : α → ℝ) (K : ℝ) {X T : Set α} (hXT : X ⊆ T) :
    price (fun x => if x ∈ T then pT x - K else pC x) X =
      price pT X - K * ((Finset.univ.filter (fun x => x ∈ X)).card : ℝ) := by
  unfold price
  have h1 : ∑ x ∈ Finset.univ.filter (fun x => x ∈ X),
      (if x ∈ T then pT x - K else pC x) =
      ∑ x ∈ Finset.univ.filter (fun x => x ∈ X), (pT x - K) := by
    apply Finset.sum_congr rfl
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    exact if_pos (hXT hx)
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_comm] at h1
  convert h1 using 1

private lemma price_ite_of_disjoint (pT pC : α → ℝ) (K : ℝ) {X T : Set α} (hdj : Disjoint X T) :
    price (fun x => if x ∈ T then pT x - K else pC x) X = price pC X := by
  unfold price
  apply Finset.sum_congr rfl
  intro x hx
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
  exact if_neg (Set.disjoint_left.mp hdj hx)

private lemma card_filter_eq_of_isBase {M : Matroid α} {A B : Set α}
    (hA : M.IsBase A) (hB : M.IsBase B) :
    (Finset.univ.filter (fun x => x ∈ A)).card = (Finset.univ.filter (fun x => x ∈ B)).card := by
  have henc : A.encard = B.encard := hA.encard_eq_encard_of_isBase hB
  have hAf : ((Finset.univ.filter (fun x => x ∈ A) : Finset α) : Set α) = A := by ext x; simp
  have hBf : ((Finset.univ.filter (fun x => x ∈ B) : Finset α) : Set α) = B := by ext x; simp
  rw [← hAf, ← hBf, Set.encard_coe_eq_coe_finsetCard, Set.encard_coe_eq_coe_finsetCard] at henc
  exact Nat.cast_injective henc

omit [Fintype α] in
private lemma isBase_contract_sdiff_of_isBase_restrict {M : Matroid α} {B T : Set α}
    (hT : T ⊆ M.E) (hB : M.IsBase B) (hBT : (M.restrict T).IsBase (B ∩ T)) :
    (M.contract T).IsBase (B \ T) := by
  have hBT_basis : M.IsBasis (B ∩ T) T := (Matroid.isBase_restrict_iff hT).mp hBT
  have hind : M.Indep (B \ T ∪ (B ∩ T)) := by
    rw [Set.sdiff_union_inter]
    exact hB.indep
  have hcb : (M.contract T).IsBasis (B \ T) (M.E \ T) :=
    hB.isBasis_ground.contract_isBasis hBT_basis hind
  rwa [← Matroid.contract_ground M T, Matroid.isBasis_ground_iff] at hcb

omit [Fintype α] in
private lemma isBase_union_of_restrict_contract {M : Matroid α} {T X_T X_C : Set α}
    (hT : T ⊆ M.E) (hXT : (M.restrict T).IsBase X_T) (hXC : (M.contract T).IsBase X_C) :
    M.IsBase (X_T ∪ X_C) := by
  have hXT_basis : M.IsBasis X_T T := (Matroid.isBase_restrict_iff hT).mp hXT
  have hXC_ind : M.Indep (X_C ∪ X_T) ∧ Disjoint T X_C :=
    hXT_basis.contract_indep_iff.mp hXC.indep
  have hind : M.Indep (X_T ∪ X_C) := by rw [Set.union_comm]; exact hXC_ind.1
  have hspan : M.E ⊆ M.closure (X_T ∪ X_C) := by
    intro e heE
    by_cases heT : e ∈ T
    · exact M.closure_subset_closure Set.subset_union_left (hXT_basis.subset_closure heT)
    · by_contra hnotcl
      have he_not_mem : e ∉ X_T ∪ X_C := fun h =>
        hnotcl (M.subset_closure (X_T ∪ X_C) hind.subset_ground h)
      have hind_ins : M.Indep (insert e (X_T ∪ X_C)) :=
        (hind.insert_indep_iff_of_notMem he_not_mem).mpr ⟨heE, hnotcl⟩
      have hind_con : (M.contract T).Indep (insert e X_C) := by
        rw [hXT_basis.contract_indep_iff]
        refine ⟨?_, ?_⟩
        · have heq : insert e X_C ∪ X_T = insert e (X_T ∪ X_C) := by
            ext x; simp only [Set.mem_union, Set.mem_insert_iff]; tauto
          rwa [heq]
        · exact Set.disjoint_insert_right.mpr ⟨heT, hXC_ind.2⟩
      have heq_xc := hXC.eq_of_subset_indep hind_con (Set.subset_insert e X_C)
      have heXC : e ∈ X_C := heq_xc ▸ Set.mem_insert e X_C
      exact he_not_mem (Or.inr heXC)
  have hbasis := hind.isBasis_of_subset_of_subset_closure hind.subset_ground hspan
  rwa [Matroid.isBasis_ground_iff] at hbasis

private lemma card_inter_le_and_isBase_of_eq {M : Matroid α} {T B X : Set α}
    (hBT : (M.restrict T).IsBase (B ∩ T)) (hX : M.IsBase X) :
    (Finset.univ.filter (fun x => x ∈ X ∩ T)).card ≤
      (Finset.univ.filter (fun x => x ∈ B ∩ T)).card ∧
    ((Finset.univ.filter (fun x => x ∈ X ∩ T)).card =
      (Finset.univ.filter (fun x => x ∈ B ∩ T)).card → (M.restrict T).IsBase (X ∩ T)) := by
  have hXT_ind : (M.restrict T).Indep (X ∩ T) := by
    rw [Matroid.restrict_indep_iff]
    exact ⟨hX.indep.subset Set.inter_subset_left, Set.inter_subset_right⟩
  obtain ⟨J, hJ, hXTJ⟩ := hXT_ind.exists_isBase_superset
  have hJ_card : (Finset.univ.filter (fun x => x ∈ J)).card =
      (Finset.univ.filter (fun x => x ∈ B ∩ T)).card := by
    convert card_filter_eq_of_isBase hJ hBT using 2
    ext x; simp
  have hsub_fin : Finset.univ.filter (fun x => x ∈ X ∩ T) ⊆ Finset.univ.filter (fun x => x ∈ J) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact hXTJ hx
  refine ⟨hJ_card ▸ Finset.card_le_card hsub_fin, ?_⟩
  intro heq_card
  have heq_fin : Finset.univ.filter (fun x => x ∈ X ∩ T) = Finset.univ.filter (fun x => x ∈ J) :=
    Finset.eq_of_subset_of_card_le hsub_fin (by omega)
  have heq_set : X ∩ T = J := by
    ext x
    have hx := Finset.ext_iff.mp heq_fin x
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hx
  rwa [heq_set]

private lemma cheapest_side {S T : Set α} {M₁ M₂ : Matroid α}
    (hE₁ : M₁.E = S) (hE₂ : M₂.E = S) (hTS : T ⊆ S)
    {B₁ : Set α} (hB₁ : M₁.IsBase B₁) (hBT₁ : (M₁.restrict T).IsBase (B₁ ∩ T))
    {pT pC : α → ℝ}
    (hpT : ∀ X, IsCheapestBase (M₁.restrict T) pT X → (M₂.restrict T).IsBase (T \ X))
    (hpC : ∀ X, IsCheapestBase (M₁.contract T) pC X → (M₂.contract T).IsBase ((S \ T) \ X))
    {K : ℝ} (hK : 2 * (∑ x : α, |pT x| + ∑ x : α, |pC x|) + 1 ≤ K) :
    ∀ X, IsCheapestBase M₁ (fun x => if x ∈ T then pT x - K else pC x) X →
      M₂.IsBase (S \ X) := by
  let p : α → ℝ := fun x => if x ∈ T then pT x - K else pC x
  intro X ⟨hX, hmin⟩
  have hcard_le_and := card_inter_le_and_isBase_of_eq hBT₁ hX
  have hpx : price p X =
      price pT (X ∩ T) - K * ((Finset.univ.filter (fun x => x ∈ X ∩ T)).card : ℝ) +
      price pC (X \ T) := by
    rw [price_eq_inter_add_sdiff p X T,
      price_ite_of_subset pT pC K Set.inter_subset_right,
      price_ite_of_disjoint pT pC K Set.disjoint_sdiff_left]
    simp only [add_left_inj, sub_right_inj, mul_eq_mul_left_iff, Nat.cast_inj]
    left; congr 1; ext x; simp
  have hcard_eq : (Finset.univ.filter (fun x => x ∈ X ∩ T)).card =
      (Finset.univ.filter (fun x => x ∈ B₁ ∩ T)).card := by
    by_contra hne
    have hlt : (Finset.univ.filter (fun x => x ∈ X ∩ T)).card <
        (Finset.univ.filter (fun x => x ∈ B₁ ∩ T)).card := Nat.lt_of_le_of_ne hcard_le_and.1 hne
    have hle_p := hmin B₁ hB₁
    have hpb : price p B₁ =
        price pT (B₁ ∩ T) - K * ((Finset.univ.filter (fun x => x ∈ B₁ ∩ T)).card : ℝ) +
        price pC (B₁ \ T) := by
      rw [price_eq_inter_add_sdiff p B₁ T,
        price_ite_of_subset pT pC K Set.inter_subset_right,
        price_ite_of_disjoint pT pC K Set.disjoint_sdiff_left]
      simp only [add_left_inj, sub_right_inj, mul_eq_mul_left_iff, Nat.cast_inj]
      left; congr 1; ext x; simp
    have h1 := abs_price_le_sum_abs pT (X ∩ T)
    have h2 := abs_price_le_sum_abs pT (B₁ ∩ T)
    have h3 := abs_price_le_sum_abs pC (X \ T)
    have h4 := abs_price_le_sum_abs pC (B₁ \ T)
    have hdiff_nat : ((Finset.univ.filter (fun x => x ∈ X ∩ T)).card : ℝ) + 1 ≤
        ((Finset.univ.filter (fun x => x ∈ B₁ ∩ T)).card : ℝ) := by exact_mod_cast hlt
    have hK_pos : 0 ≤ K := by
      have : 0 ≤ ∑ x : α, |pT x| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
      have : 0 ≤ ∑ x : α, |pC x| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
      linarith
    have hmul : K * ((Finset.univ.filter (fun x => x ∈ X ∩ T)).card : ℝ) + K ≤
        K * ((Finset.univ.filter (fun x => x ∈ B₁ ∩ T)).card : ℝ) := by nlinarith
    have h1' : -(∑ x : α, |pT x|) ≤ price pT (X ∩ T) := neg_le_of_abs_le h1
    have h2' : price pT (B₁ ∩ T) ≤ ∑ x : α, |pT x| := (le_abs_self _).trans h2
    have h3' : -(∑ x : α, |pC x|) ≤ price pC (X \ T) := neg_le_of_abs_le h3
    have h4' : price pC (B₁ \ T) ≤ ∑ x : α, |pC x| := (le_abs_self _).trans h4
    linarith
  have hXT_base : (M₁.restrict T).IsBase (X ∩ T) := hcard_le_and.2 hcard_eq
  have hXC_base : (M₁.contract T).IsBase (X \ T) :=
    isBase_contract_sdiff_of_isBase_restrict (hE₁ ▸ hTS) hX hXT_base
  have hXT_cheap : IsCheapestBase (M₁.restrict T) pT (X ∩ T) := by
    refine ⟨hXT_base, ?_⟩
    intro X' hX'
    have hU : M₁.IsBase (X' ∪ (X \ T)) :=
      isBase_union_of_restrict_contract (hE₁ ▸ hTS) hX' hXC_base
    have hX'T : X' ⊆ T := by simpa [Matroid.restrict_ground_eq] using hX'.subset_ground
    have hU_inter : (X' ∪ (X \ T)) ∩ T = X' := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_sdiff]
      constructor
      · rintro ⟨hx' | ⟨_, hnT⟩, hT⟩; exact hx'; exact absurd hT hnT
      · intro hx'; exact ⟨Or.inl hx', hX'T hx'⟩
    have hU_sdiff : (X' ∪ (X \ T)) \ T = X \ T := by
      ext x; simp only [Set.mem_sdiff, Set.mem_union]
      constructor
      · rintro ⟨hx' | hx, hnT⟩; exact absurd (hX'T hx') hnT; exact hx
      · intro hx; exact ⟨Or.inr hx, hx.2⟩
    have hle := hmin (X' ∪ (X \ T)) hU
    have hpu : price p (X' ∪ (X \ T)) =
        price pT X' - K * ((Finset.univ.filter (fun x => x ∈ X')).card : ℝ) +
        price pC (X \ T) := by
      rw [price_eq_inter_add_sdiff p (X' ∪ (X \ T)) T, hU_inter, hU_sdiff,
        price_ite_of_subset pT pC K hX'T,
        price_ite_of_disjoint pT pC K Set.disjoint_sdiff_left]
    have hcard_x' : (Finset.univ.filter (fun x => x ∈ X')).card =
        (Finset.univ.filter (fun x => x ∈ X ∩ T)).card := by
      convert card_filter_eq_of_isBase hX' hXT_base using 2
      ext x; simp
    rw [hcard_x'] at hpu
    linarith
  have hXC_cheap : IsCheapestBase (M₁.contract T) pC (X \ T) := by
    refine ⟨hXC_base, ?_⟩
    intro Y' hY'
    have hU : M₁.IsBase ((X ∩ T) ∪ Y') :=
      isBase_union_of_restrict_contract (hE₁ ▸ hTS) hXT_base hY'
    have hY'disj : Disjoint Y' T := by
      have hsub := hY'.subset_ground
      rw [Matroid.contract_ground, hE₁] at hsub
      exact Set.disjoint_left.mpr (fun x hx => (hsub hx).2)
    have hU_inter : ((X ∩ T) ∪ Y') ∩ T = X ∩ T := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_union]
      constructor
      · rintro ⟨hx | hy, hT⟩; exact hx; exact absurd hT (Set.disjoint_left.mp hY'disj hy)
      · intro hx; exact ⟨Or.inl hx, hx.2⟩
    have hU_sdiff : ((X ∩ T) ∪ Y') \ T = Y' := by
      ext x; simp only [Set.mem_sdiff, Set.mem_union, Set.mem_inter_iff]
      constructor
      · rintro ⟨⟨_, hT⟩ | hy, hnT⟩; exact absurd hT hnT; exact hy
      · intro hy; exact ⟨Or.inr hy, Set.disjoint_left.mp hY'disj hy⟩
    have hle := hmin ((X ∩ T) ∪ Y') hU
    have hpu : price p ((X ∩ T) ∪ Y') =
        price pT (X ∩ T) - K * ((Finset.univ.filter (fun x => x ∈ X ∩ T)).card : ℝ) +
        price pC Y' := by
      rw [price_eq_inter_add_sdiff p ((X ∩ T) ∪ Y') T, hU_inter, hU_sdiff,
        price_ite_of_subset pT pC K Set.inter_subset_right,
        price_ite_of_disjoint pT pC K hY'disj]
      simp only [add_left_inj, sub_right_inj, mul_eq_mul_left_iff, Nat.cast_inj]
      left; congr 1; ext x; simp
    linarith
  have hM2_T : (M₂.restrict T).IsBase (T \ (X ∩ T)) := hpT (X ∩ T) hXT_cheap
  have hM2_C : (M₂.contract T).IsBase ((S \ T) \ (X \ T)) := hpC (X \ T) hXC_cheap
  have hM2_U : M₂.IsBase ((T \ (X ∩ T)) ∪ ((S \ T) \ (X \ T))) :=
    isBase_union_of_restrict_contract (hE₂ ▸ hTS) hM2_T hM2_C
  have heq_compl : (T \ (X ∩ T)) ∪ ((S \ T) \ (X \ T)) = S \ X := by
    ext x
    simp only [Set.mem_union, Set.mem_sdiff, Set.mem_inter_iff]
    constructor
    · rintro (⟨hxT, hnot⟩ | ⟨⟨hxS, hnT⟩, hnot⟩)
      · exact ⟨hTS hxT, fun hxX => hnot ⟨hxX, hxT⟩⟩
      · exact ⟨hxS, fun hxX => hnot ⟨hxX, hnT⟩⟩
    · rintro ⟨hxS, hnX⟩
      by_cases hxT : x ∈ T
      · exact Or.inl ⟨hxT, fun h => hnX h.1⟩
      · exact Or.inr ⟨⟨hxS, hxT⟩, fun h => hnX h.1⟩
  rwa [heq_compl] at hM2_U

end FinanceDV_H2

theorem OMA.solution : OMA.R_finance_matroid_buyer_pricing_R1.H2 := by
  intro α _ S T M₁ M₂ hE₁ hE₂ hTS ⟨B₁, B₂, hB₁, hB₂, _, _, hBT₁, hBT₂⟩ ⟨pT, hpT₁, hpT₂⟩ ⟨pC, hpC₁, hpC₂⟩
  let K : ℝ := 2 * (∑ x : α, |pT x| + ∑ x : α, |pC x|) + 1
  refine ⟨fun x => if x ∈ T then pT x - K else pC x,
    FinanceDV_H2.cheapest_side hE₁ hE₂ hTS hB₁ hBT₁ hpT₁ hpC₁ le_rfl,
    FinanceDV_H2.cheapest_side hE₂ hE₁ hTS hB₂ hBT₂ hpT₂ hpC₂ le_rfl⟩
