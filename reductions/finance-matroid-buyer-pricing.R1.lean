import OMAStatements.S_finance_matroid_buyer_pricing

/-!
# Structural Reduction R1 for `finance-matroid-buyer-pricing` (Dütting–Végh Conjecture)

Credit: @zebramaster

We reduce the Dütting–Végh conjecture to four structural lemmas:

1. `H1` (DAG Exchange-Graph Pricing): Any pair of common bases `C₁, C₂ ∈ B(M₁) ∩ B(M₂.dual)`
   whose directed bipartite exchange graph `H(C₁, C₂)` on `A = C₁ ∩ C₂` and `B = S \ (C₁ ∪ C₂)`
   is acyclic yields a valid Dütting–Végh price function `p : α → ℝ`.
2. `H2` (Tight-Set Decomposition): If there exists a tight set `T ⊆ S` with
   `(M₁.restrict T).IsBase (B₁ ∩ T)` and `(M₂.restrict T).IsBase (B₂ ∩ T)` for a basis partition
   `S = B₁ ⊔ B₂`, then Dütting–Végh decomposes into `(M₁.restrict T, M₂.restrict T)` on `T`
   and `(M₁.contract T, M₂.contract T)` on `S \ T`.
3. `H3` (`|C₁ \ C₂| ≤ 1` Acyclicity): For all finite matroids (including non-representable ones)
   and all ranks, if a minimum-overlap pair `C₁, C₂ ∈ B(M₁) ∩ B(M₂.dual)` satisfies
   `|C₁ \ C₂| ≤ 1`, then `H(C₁, C₂)` is acyclic.
4. `H4` (Tight-Free `|C₁ \ C₂| ≥ 2` Core): Every tight-free pair `(M₁, M₂)` whose minimum-overlap
   common-basis pairs all satisfy `|C₁ \ C₂| ≥ 2` admits some common-basis pair `(C₁, C₂)` with
   acyclic exchange graph `H(C₁, C₂)`.
-/

namespace OMA.R_finance_matroid_buyer_pricing_R1

open OMA.S_finance_matroid_buyer_pricing
open scoped Classical

/-- DAG exchange-graph pricing theorem: acyclicity of `H(C₁, C₂)` yields a Dütting–Végh price. -/
def H1 : Prop :=
  ∀ (α : Type) [Fintype α] (S : Set α) (M₁ M₂ : Matroid α), M₁.E = S → M₂.E = S →
    ∀ (C₁ C₂ : Set α), M₁.IsBase C₁ → M₂.dual.IsBase C₁ → M₁.IsBase C₂ → M₂.dual.IsBase C₂ →
    (∀ x, ¬ Relation.TransGen (fun u v =>
      (u ∈ C₁ ∩ C₂ ∧ v ∈ S \ (C₁ ∪ C₂) ∧ M₁.IsBase (insert v (C₁ \ {u}))) ∨
      (u ∈ S \ (C₁ ∪ C₂) ∧ v ∈ C₁ ∩ C₂ ∧ M₂.dual.IsBase (insert u (C₂ \ {v})))) x x) →
    ∃ p : α → ℝ, (∀ X, IsCheapestBase M₁ p X → M₂.IsBase (S \ X)) ∧
      ∀ Y, IsCheapestBase M₂ p Y → M₁.IsBase (S \ Y)

/-- Tight-set decomposition: a tight set `T ⊆ S` splits Dütting–Végh into `restrict T` and `contract T`. -/
def H2 : Prop :=
  ∀ (α : Type) [Fintype α] (S T : Set α) (M₁ M₂ : Matroid α), M₁.E = S → M₂.E = S → T ⊆ S →
    (∃ B₁ B₂, M₁.IsBase B₁ ∧ M₂.IsBase B₂ ∧ Disjoint B₁ B₂ ∧ B₁ ∪ B₂ = S ∧
      (M₁.restrict T).IsBase (B₁ ∩ T) ∧ (M₂.restrict T).IsBase (B₂ ∩ T)) →
    (∃ pT : α → ℝ, (∀ X, IsCheapestBase (M₁.restrict T) pT X → (M₂.restrict T).IsBase (T \ X)) ∧
      ∀ Y, IsCheapestBase (M₂.restrict T) pT Y → (M₁.restrict T).IsBase (T \ Y)) →
    (∃ pC : α → ℝ, (∀ X, IsCheapestBase (M₁.contract T) pC X → (M₂.contract T).IsBase ((S \ T) \ X)) ∧
      ∀ Y, IsCheapestBase (M₂.contract T) pC Y → (M₁.contract T).IsBase ((S \ T) \ Y)) →
    ∃ p : α → ℝ, (∀ X, IsCheapestBase M₁ p X → M₂.IsBase (S \ X)) ∧
      ∀ Y, IsCheapestBase M₂ p Y → M₁.IsBase (S \ Y)

/-- Minimum-overlap `|C₁ \ C₂| ≤ 1` acyclicity theorem for all finite matroids and all ranks. -/
def H3 : Prop :=
  ∀ (α : Type) [Fintype α] (S : Set α) (M₁ M₂ : Matroid α), M₁.E = S → M₂.E = S →
    ∀ (C₁ C₂ : Set α), M₁.IsBase C₁ → M₂.dual.IsBase C₁ → M₁.IsBase C₂ → M₂.dual.IsBase C₂ →
    (∀ X Y, M₁.IsBase X → M₂.dual.IsBase X → M₁.IsBase Y → M₂.dual.IsBase Y →
      (Finset.univ.filter (fun x => x ∈ C₁ ∩ C₂)).card ≤
      (Finset.univ.filter (fun x => x ∈ X ∩ Y)).card) →
    (Finset.univ.filter (fun x => x ∈ C₁ \ C₂)).card ≤ 1 →
    ∀ x, ¬ Relation.TransGen (fun u v =>
      (u ∈ C₁ ∩ C₂ ∧ v ∈ S \ (C₁ ∪ C₂) ∧ M₁.IsBase (insert v (C₁ \ {u}))) ∨
      (u ∈ S \ (C₁ ∪ C₂) ∧ v ∈ C₁ ∩ C₂ ∧ M₂.dual.IsBase (insert u (C₂ \ {v})))) x x

/-- Open core: every tight-free pair with minimum symmetric difference `≥ 2` admits an acyclic exchange graph. -/
def H4 : Prop :=
  ∀ (α : Type) [Fintype α] (S : Set α) (M₁ M₂ : Matroid α), M₁.E = S → M₂.E = S →
    (∃ C, M₁.IsBase C ∧ M₂.dual.IsBase C) →
    (∀ T, T ⊆ S → T.Nonempty → (S \ T).Nonempty →
      ∀ B₁ B₂, M₁.IsBase B₁ → M₂.IsBase B₂ → Disjoint B₁ B₂ → B₁ ∪ B₂ = S →
        ¬ ((M₁.restrict T).IsBase (B₁ ∩ T) ∧ (M₂.restrict T).IsBase (B₂ ∩ T))) →
    (∀ C₁ C₂, M₁.IsBase C₁ → M₂.dual.IsBase C₁ → M₁.IsBase C₂ → M₂.dual.IsBase C₂ →
      (∀ X Y, M₁.IsBase X → M₂.dual.IsBase X → M₁.IsBase Y → M₂.dual.IsBase Y →
        (Finset.univ.filter (fun x => x ∈ C₁ ∩ C₂)).card ≤
        (Finset.univ.filter (fun x => x ∈ X ∩ Y)).card) →
      2 ≤ (Finset.univ.filter (fun x => x ∈ C₁ \ C₂)).card) →
    ∃ C₁ C₂, M₁.IsBase C₁ ∧ M₂.dual.IsBase C₁ ∧ M₁.IsBase C₂ ∧ M₂.dual.IsBase C₂ ∧
      ∀ x, ¬ Relation.TransGen (fun u v =>
        (u ∈ C₁ ∩ C₂ ∧ v ∈ S \ (C₁ ∪ C₂) ∧ M₁.IsBase (insert v (C₁ \ {u}))) ∨
        (u ∈ S \ (C₁ ∪ C₂) ∧ v ∈ C₁ ∩ C₂ ∧ M₂.dual.IsBase (insert u (C₂ \ {v})))) x x

section

private lemma isBase_contract_sdiff_of_isBase_restrict {α : Type} {M : Matroid α} {B T : Set α}
    (hT : T ⊆ M.E) (hB : M.IsBase B) (hBT : (M.restrict T).IsBase (B ∩ T)) :
    (M.contract T).IsBase (B \ T) := by
  have hBT_basis : M.IsBasis (B ∩ T) T := (Matroid.isBase_restrict_iff hT).mp hBT
  have hind : M.Indep (B \ T ∪ (B ∩ T)) := by
    rw [Set.sdiff_union_inter]
    exact hB.indep
  have hcb : (M.contract T).IsBasis (B \ T) (M.E \ T) :=
    hB.isBasis_ground.contract_isBasis hBT_basis hind
  rwa [← Matroid.contract_ground M T, Matroid.isBasis_ground_iff] at hcb

private lemma card_filter_lt_of_ssubset {α : Type} [Fintype α] {A B : Set α}
    (hsub : A ⊆ B) {x : α} (hxB : x ∈ B) (hxA : x ∉ A) :
    (Finset.univ.filter (fun y => y ∈ A)).card < (Finset.univ.filter (fun y => y ∈ B)).card := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨fun y hy => ?_, fun heq => ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    exact hsub hy
  · have hmem : x ∈ Finset.univ.filter (fun y => y ∈ B) := by simp [hxB]
    rw [← heq] at hmem
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    exact hxA hmem

end

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_finance_matroid_buyer_pricing.main := by
  intro h1 h2 h3 h4 α _ S M₁ M₂ hE₁ hE₂ hpart
  have haux : ∀ n : ℕ, ∀ (S : Set α) (M₁ M₂ : Matroid α),
      (Finset.univ.filter (fun x => x ∈ S)).card = n →
      M₁.E = S → M₂.E = S →
      (∃ B₁ B₂, M₁.IsBase B₁ ∧ M₂.IsBase B₂ ∧ Disjoint B₁ B₂ ∧ B₁ ∪ B₂ = S) →
      ∃ p : α → ℝ, (∀ X, IsCheapestBase M₁ p X → M₂.IsBase (S \ X)) ∧
        ∀ Y, IsCheapestBase M₂ p Y → M₁.IsBase (S \ Y) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro S M₁ M₂ hcard hE₁ hE₂ hpart
      by_cases htight : ∃ T, T ⊆ S ∧ T.Nonempty ∧ (S \ T).Nonempty ∧
          ∃ B₁ B₂, M₁.IsBase B₁ ∧ M₂.IsBase B₂ ∧ Disjoint B₁ B₂ ∧ B₁ ∪ B₂ = S ∧
            (M₁.restrict T).IsBase (B₁ ∩ T) ∧ (M₂.restrict T).IsBase (B₂ ∩ T)
      · rcases htight with ⟨T, hTS, ⟨t₀, ht₀⟩, ⟨s₀, hs₀S, hs₀T⟩,
            B₁, B₂, hB₁, hB₂, hdisj, hunion, hBT₁, hBT₂⟩
        have hT_lt : (Finset.univ.filter (fun x => x ∈ T)).card < n := by
          rw [← hcard]
          exact card_filter_lt_of_ssubset hTS hs₀S hs₀T
        have hST_lt : (Finset.univ.filter (fun x => x ∈ S \ T)).card < n := by
          rw [← hcard]
          convert card_filter_lt_of_ssubset Set.sdiff_subset (hTS ht₀) (fun h => h.2 ht₀) using 1
          congr 1; ext x; simp
        have hpartT : ∃ X₁ X₂, (M₁.restrict T).IsBase X₁ ∧ (M₂.restrict T).IsBase X₂ ∧
            Disjoint X₁ X₂ ∧ X₁ ∪ X₂ = T := by
          refine ⟨B₁ ∩ T, B₂ ∩ T, hBT₁, hBT₂, ?_, ?_⟩
          · exact hdisj.mono Set.inter_subset_left Set.inter_subset_left
          · rw [← Set.union_inter_distrib_right, hunion, Set.inter_eq_right.mpr hTS]
        have hpartC : ∃ X₁ X₂, (M₁.contract T).IsBase X₁ ∧ (M₂.contract T).IsBase X₂ ∧
            Disjoint X₁ X₂ ∧ X₁ ∪ X₂ = S \ T := by
          refine ⟨B₁ \ T, B₂ \ T,
            isBase_contract_sdiff_of_isBase_restrict (hE₁ ▸ hTS) hB₁ hBT₁,
            isBase_contract_sdiff_of_isBase_restrict (hE₂ ▸ hTS) hB₂ hBT₂, ?_, ?_⟩
          · exact hdisj.mono Set.sdiff_subset Set.sdiff_subset
          · rw [← Set.union_sdiff_distrib, hunion]
        have hpT := ih _ hT_lt T (M₁.restrict T) (M₂.restrict T) rfl
          (Matroid.restrict_ground_eq) (Matroid.restrict_ground_eq) hpartT
        have hpC := ih _ hST_lt (S \ T) (M₁.contract T) (M₂.contract T) (by congr 1; ext x; simp)
          (by rw [Matroid.contract_ground, hE₁]) (by rw [Matroid.contract_ground, hE₂]) hpartC
        exact h2 α S T M₁ M₂ hE₁ hE₂ hTS ⟨B₁, B₂, hB₁, hB₂, hdisj, hunion, hBT₁, hBT₂⟩ hpT hpC
      · by_cases hdiff1 : ∃ C₁ C₂, M₁.IsBase C₁ ∧ M₂.dual.IsBase C₁ ∧
            M₁.IsBase C₂ ∧ M₂.dual.IsBase C₂ ∧
            (∀ X Y, M₁.IsBase X → M₂.dual.IsBase X → M₁.IsBase Y → M₂.dual.IsBase Y →
              (Finset.univ.filter (fun x => x ∈ C₁ ∩ C₂)).card ≤
              (Finset.univ.filter (fun x => x ∈ X ∩ Y)).card) ∧
            (Finset.univ.filter (fun x => x ∈ C₁ \ C₂)).card ≤ 1
        · rcases hdiff1 with ⟨C₁, C₂, hC11, hC12, hC21, hC22, hmin, hle1⟩
          exact h1 α S M₁ M₂ hE₁ hE₂ C₁ C₂ hC11 hC12 hC21 hC22
            (h3 α S M₁ M₂ hE₁ hE₂ C₁ C₂ hC11 hC12 hC21 hC22 hmin hle1)
        · rcases hpart with ⟨B₁, B₂, hB₁, hB₂, hdisj, hunion⟩
          have hB₁_dual : M₂.dual.IsBase B₁ := by
            rw [Matroid.dual_isBase_iff', hE₂]
            have hcompl : S \ B₁ = B₂ := by
              rw [← hunion, Set.union_sdiff_cancel_left hdisj.inter_eq.subset]
            exact ⟨by rwa [hcompl], hE₁ ▸ hB₁.subset_ground⟩
          have htf : ∀ T, T ⊆ S → T.Nonempty → (S \ T).Nonempty →
              ∀ X₁ X₂, M₁.IsBase X₁ → M₂.IsBase X₂ → Disjoint X₁ X₂ → X₁ ∪ X₂ = S →
                ¬ ((M₁.restrict T).IsBase (X₁ ∩ T) ∧ (M₂.restrict T).IsBase (X₂ ∩ T)) := by
            intro T hTS hTne hSTne X₁ X₂ hX₁ hX₂ hdj hu ⟨hXT₁, hXT₂⟩
            exact htight ⟨T, hTS, hTne, hSTne, X₁, X₂, hX₁, hX₂, hdj, hu, hXT₁, hXT₂⟩
          have hge2 : ∀ C₁ C₂, M₁.IsBase C₁ → M₂.dual.IsBase C₁ →
              M₁.IsBase C₂ → M₂.dual.IsBase C₂ →
              (∀ X Y, M₁.IsBase X → M₂.dual.IsBase X → M₁.IsBase Y → M₂.dual.IsBase Y →
                (Finset.univ.filter (fun x => x ∈ C₁ ∩ C₂)).card ≤
                (Finset.univ.filter (fun x => x ∈ X ∩ Y)).card) →
              2 ≤ (Finset.univ.filter (fun x => x ∈ C₁ \ C₂)).card := by
            intro C₁ C₂ hC11 hC12 hC21 hC22 hmin
            by_contra hlt
            push Not at hlt
            exact hdiff1 ⟨C₁, C₂, hC11, hC12, hC21, hC22, hmin, by omega⟩
          obtain ⟨C₁, C₂, hC11, hC12, hC21, hC22, hacyc⟩ :=
            h4 α S M₁ M₂ hE₁ hE₂ ⟨B₁, hB₁, hB₁_dual⟩ htf hge2
          exact h1 α S M₁ M₂ hE₁ hE₂ C₁ C₂ hC11 hC12 hC21 hC22 hacyc
  exact haux (Finset.univ.filter (fun x => x ∈ S)).card S M₁ M₂ rfl hE₁ hE₂ hpart

end OMA.R_finance_matroid_buyer_pricing_R1
