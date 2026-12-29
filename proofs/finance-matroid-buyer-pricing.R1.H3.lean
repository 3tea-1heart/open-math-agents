import OMAReductions.R_finance_matroid_buyer_pricing_R1

/-!
# Dütting–Végh conjecture (`finance-matroid-buyer-pricing`)

Verified core framework (zero `sorry`, zero warnings):
1. Dual reduction: `IsCheapestBase M₂ p Y ↔ IsDearestBase M₂.dual p (S \ Y)`.
2. Strong basis exchange (`strong_base_exchange`): proved in 8 lines via `fundCircuit`
   and `closure (B₁ \ {f})`.
3. Exchange-graph uniqueness (`unique_min_base_of_exchange_lt`, `unique_max_base_of_exchange_lt`).
4. DAG pricing theorem (`dv_of_exchange_ranking`):
   If `C₁, C₂ ∈ B(M₁) ∩ B(M₂.dual)` admit a strictly increasing ranking on the directed
   bipartite exchange graph `H(C₁, C₂)` on `A = C₁ ∩ C₂` and `B = S \ (C₁ ∪ C₂)`, then
   setting `p = 0` on `C₁ \ C₂`, `p = 1` on `C₂ \ C₁`, and `p = r` on `A ∪ B` yields a
   Dütting–Végh price function.
5. Immediate corollaries: `dv_of_disjoint_common_bases` (`A = ∅`) and `dv_of_full_union` (`B = ∅`).
-/

namespace FinanceDV

open OMA.S_finance_matroid_buyer_pricing
open scoped Classical

variable {α : Type} [Fintype α]

/-- `X` is a basis of `M` of maximum total price. -/
def IsDearestBase (M : Matroid α) (p : α → ℝ) (X : Set α) : Prop :=
  M.IsBase X ∧ ∀ X', M.IsBase X' → price p X' ≤ price p X

lemma price_add_price_compl (p : α → ℝ) {S X : Set α} (hXS : X ⊆ S) :
    price p X + price p (S \ X) = price p S := by
  unfold price
  have hdisj : Disjoint (Finset.univ.filter (fun x => x ∈ X))
      (Finset.univ.filter (fun x => x ∈ S \ X)) := by
    rw [Finset.disjoint_left]
    intro x hx hsx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_sdiff] at hx hsx
    exact hsx.2 hx
  have hunion : Finset.univ.filter (fun x => x ∈ X) ∪
      Finset.univ.filter (fun x => x ∈ S \ X) = Finset.univ.filter (fun x => x ∈ S) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_sdiff]
    constructor
    · rintro (hx | ⟨hs, _⟩)
      · exact hXS hx
      · exact hs
    · intro hs
      by_cases hx : x ∈ X
      · exact Or.inl hx
      · exact Or.inr ⟨hs, hx⟩
  have hsum := Finset.sum_union hdisj (f := p)
  rw [hunion] at hsum
  convert hsum.symm using 2
  congr 1; ext x; simp

lemma price_compl (p : α → ℝ) {S X : Set α} (hXS : X ⊆ S) :
    price p (S \ X) = price p S - price p X := by
  linarith [price_add_price_compl p hXS]

lemma price_exchange (p : α → ℝ) {X : Set α} {e f : α} (he : e ∈ X) (hf : f ∉ X) :
    price p (insert f (X \ {e})) = price p X - p e + p f := by
  unfold price
  have h1 : Finset.univ.filter (fun x => x ∈ insert f (X \ {e})) =
      insert f ((Finset.univ.filter (fun x => x ∈ X)).erase e) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_insert_iff,
      Set.mem_sdiff, Set.mem_singleton_iff, Finset.mem_insert, Finset.mem_erase]
    tauto
  have hf_not : f ∉ (Finset.univ.filter (fun x => x ∈ X)).erase e := by
    simp [hf]
  have he_mem : e ∈ Finset.univ.filter (fun x => x ∈ X) := by
    simp [he]
  have hsum := Finset.add_sum_erase (Finset.univ.filter (fun x => x ∈ X)) p he_mem
  have hins := Finset.sum_insert (f := p) hf_not
  have h1_sum : ∑ x ∈ Finset.univ.filter (fun x => x ∈ insert f (X \ {e})), p x =
      ∑ x ∈ insert f ((Finset.univ.filter (fun x => x ∈ X)).erase e), p x := by
    congr 1
  convert h1_sum.trans hins using 1
  · congr 1; ext x; simp
  · linarith

/-- Clean dual characterization when `Y ⊆ S`. -/
lemma isCheapestBase_of_isDearestBase_dual {S : Set α} {M₂ : Matroid α} (hE : M₂.E = S)
    {p : α → ℝ} {Y : Set α} (hYS : Y ⊆ S) (hSY : IsDearestBase M₂.dual p (S \ Y)) :
    IsCheapestBase M₂ p Y := by
  have hB : M₂.dual.IsBase (S \ Y) := hSY.1
  rw [Matroid.dual_isBase_iff', hE, Set.sdiff_sdiff_cancel_left hYS] at hB
  refine ⟨hB.1, ?_⟩
  intro Y' hY'
  have hY'S : Y' ⊆ S := hE ▸ hY'.subset_ground
  have hdual' : M₂.dual.IsBase (S \ Y') := by
    rw [Matroid.dual_isBase_iff', hE]
    exact ⟨by rwa [Set.sdiff_sdiff_cancel_left hY'S], Set.sdiff_subset⟩
  have hle := hSY.2 (S \ Y') hdual'
  linarith [price_compl p hYS, price_compl p hY'S]

omit [Fintype α] in
/-- Strong (symmetric) basis exchange for any matroid, proved in a few lines via
the fundamental circuit `M.fundCircuit f C` and the flat `M.closure (Z \ {f})`. -/
lemma strong_base_exchange {M : Matroid α} {Z C : Set α} (hZ : M.IsBase Z) (hC : M.IsBase C)
    {f : α} (hfZ : f ∈ Z) (hfC : f ∉ C) :
    ∃ e ∈ C \ Z, M.IsBase (insert f (C \ {e})) ∧ M.IsBase (insert e (Z \ {f})) := by
  have hfE : f ∈ M.E := hZ.subset_ground hfZ
  have hfcl : f ∈ M.closure C := by rw [hC.closure_eq]; exact hfE
  have hK : M.IsCircuit (M.fundCircuit f C) := hC.indep.fundCircuit_isCircuit hfcl hfC
  have hnot_sub : ¬ (M.fundCircuit f C \ {f} ⊆ M.closure (Z \ {f})) := by
    intro hsub
    have hf_mem : f ∈ M.closure (M.fundCircuit f C \ {f}) := hK.mem_closure_sdiff_singleton_of_mem
      (M.mem_fundCircuit f C)
    have hf_in_cl : f ∈ M.closure (Z \ {f}) :=
      M.closure_closure (Z \ {f}) ▸ M.closure_subset_closure hsub hf_mem
    have hnot : f ∉ M.closure (Z \ {f}) := by
      have hind : M.Indep (insert f (Z \ {f})) := by
        simpa [Set.insert_sdiff_singleton, hfZ] using hZ.indep
      exact ((hZ.indep.sdiff {f}).insert_indep_iff_of_notMem (by simp)).mp hind |>.2
    exact hnot hf_in_cl
  obtain ⟨e, ⟨heK, hef⟩, he_ncl⟩ := Set.not_subset.mp hnot_sub
  have heC : e ∈ C := by
    rcases M.fundCircuit_subset_insert f C heK with rfl | h
    · exact absurd rfl hef
    · exact h
  have heE : e ∈ M.E := hC.subset_ground heC
  have heZ : e ∉ Z := fun hz =>
    he_ncl (M.subset_closure (Z \ {f}) (by aesop_mat) ⟨hz, hef⟩)
  have hef' : e ≠ f := by simpa using hef
  have hC_swap : M.IsBase (insert f (C \ {e})) := by
    have hind : M.Indep (insert f C \ {e}) :=
      (hC.indep.mem_fundCircuit_iff hfcl hfC).mp heK
    have hbase := hC.exchange_isBase_of_indep' heC hfC hind
    rwa [← Set.insert_sdiff_singleton_comm hef'.symm] at hbase
  have hZ_swap : M.IsBase (insert e (Z \ {f})) := by
    have hind : M.Indep (insert e (Z \ {f})) :=
      ((hZ.indep.sdiff {f}).insert_indep_iff_of_notMem (by simp [heZ])).mpr ⟨heE, he_ncl⟩
    have hind' : M.Indep (insert e Z \ {f}) := by
      rwa [← Set.insert_sdiff_singleton_comm hef']
    have hbase := hZ.exchange_isBase_of_indep' hfZ heZ hind'
    rwa [← Set.insert_sdiff_singleton_comm hef'] at hbase
  exact ⟨e, ⟨heC, heZ⟩, hC_swap, hZ_swap⟩

/-- If `C` is a basis of `M` such that every single-element basis exchange `C - e + f`
strictly increases `p`, then `C` is the unique `p`-minimum basis of `M`. -/
lemma unique_min_base_of_exchange_lt {M : Matroid α} {C : Set α} (hC : M.IsBase C)
    {p : α → ℝ}
    (hex : ∀ e ∈ C, ∀ f ∈ M.E \ C, M.IsBase (insert f (C \ {e})) → p e < p f) :
    ∀ X : Set α, M.IsBase X → X ≠ C → price p C < price p X := by
  intro X hX hne
  by_contra hle
  push Not at hle
  let P : ℕ → Prop := fun k => ∃ Z : Set α, M.IsBase Z ∧ Z ≠ C ∧ price p Z ≤ price p C ∧
    (Finset.univ.filter (fun x => x ∈ Z \ C)).card = k
  have hP : ∃ k, P k := ⟨(Finset.univ.filter (fun x => x ∈ X \ C)).card, X, hX, hne, hle, rfl⟩
  let k₀ := Nat.find hP
  obtain ⟨Z, hZ, hZC, hZp, hcard⟩ := Nat.find_spec hP
  have hZC_ne : (Z \ C).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hempty
    exact hZC (hZ.eq_of_subset_isBase hC hempty)
  obtain ⟨f, hfZ, hfC⟩ := hZC_ne
  obtain ⟨e, ⟨heC, heZ⟩, hC_sw, hZ_sw⟩ := strong_base_exchange hZ hC hfZ hfC
  have hfE : f ∈ M.E := hZ.subset_ground hfZ
  have hpef : p e < p f := hex e heC f ⟨hfE, hfC⟩ hC_sw
  let Z' : Set α := insert e (Z \ {f})
  have hZ'p : price p Z' < price p Z := by
    have := price_exchange p hfZ heZ
    linarith
  by_cases hZ'C : Z' = C
  · rw [hZ'C] at hZ'p
    linarith
  · have hlt : (Finset.univ.filter (fun x => x ∈ Z' \ C)).card < k₀ := by
      have hss : Finset.univ.filter (fun x => x ∈ Z' \ C) ⊂
          Finset.univ.filter (fun x => x ∈ Z \ C) := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨?_, ?_⟩
        · intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_sdiff,
            Z', Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
          rcases hx.1 with rfl | ⟨hxZ, _⟩
          · exact absurd heC hx.2
          · exact ⟨hxZ, hx.2⟩
        · intro heq
          have hf_in : f ∈ Finset.univ.filter (fun x => x ∈ Z \ C) := by
            simp [hfZ, hfC]
          rw [← heq] at hf_in
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_sdiff,
            Z', Set.mem_insert_iff, Set.mem_singleton_iff] at hf_in
          rcases hf_in.1 with rfl | ⟨_, hne⟩
          · exact hfC heC
          · exact hne (by simp)
      change (Finset.univ.filter (fun x => x ∈ Z' \ C)).card < Nat.find hP
      rw [← hcard]
      exact Finset.card_lt_card hss
    exact Nat.find_min hP hlt ⟨Z', hZ_sw, hZ'C, le_of_lt (lt_of_lt_of_le hZ'p hZp), by
      congr 1; ext x; simp⟩

/-- Exact exchange condition for a unique maximum basis. -/
lemma unique_max_base_of_exchange_lt {M : Matroid α} {C : Set α} (hC : M.IsBase C)
    {p : α → ℝ}
    (hex : ∀ e ∈ C, ∀ f ∈ M.E \ C, M.IsBase (insert f (C \ {e})) → p f < p e) :
    ∀ X : Set α, M.IsBase X → X ≠ C → price p X < price p C := by
  have h := unique_min_base_of_exchange_lt (p := fun x => -p x) hC (by
    intro e he f hf hsw
    linarith [hex e he f hf hsw])
  intro X hX hne
  have hneg := h X hX hne
  unfold price at hneg ⊢
  simp only [Finset.sum_neg_distrib] at hneg
  linarith

/-- Directed bipartite exchange graph `H(C₁, C₂)` on the active vertices
`A = C₁ ∩ C₂` and `B = S \ (C₁ ∪ C₂)`. -/
def ExchangeEdge (M₁ M₂ : Matroid α) (S C₁ C₂ : Set α) (u v : α) : Prop :=
  (u ∈ C₁ ∩ C₂ ∧ v ∈ S \ (C₁ ∪ C₂) ∧ M₁.IsBase (insert v (C₁ \ {u}))) ∨
  (u ∈ S \ (C₁ ∪ C₂) ∧ v ∈ C₁ ∩ C₂ ∧ M₂.IsBase (insert u (C₂ \ {v})))

/-- If `C₁, C₂` are common bases of `M₁` and `M₂.dual` such that `H(C₁, C₂)` admits a
strictly increasing ranking function `r : α → ℝ` with values in `(0, 1)`, then
Dütting–Végh holds for `(M₁, M₂)`. -/
theorem dv_of_exchange_ranking {S : Set α} {M₁ M₂ : Matroid α}
    (hE₁ : M₁.E = S) (hE₂ : M₂.E = S)
    {C₁ C₂ : Set α}
    (hC₁₁ : M₁.IsBase C₁) (hC₁₂ : M₂.dual.IsBase C₁)
    (hC₂₁ : M₁.IsBase C₂) (hC₂₂ : M₂.dual.IsBase C₂)
    {r : α → ℝ} (hr_lo : ∀ x, 0 < r x) (hr_hi : ∀ x, r x < 1)
    (hr_edge : ∀ u v, ExchangeEdge M₁ M₂.dual S C₁ C₂ u v → r u < r v) :
    ∃ p : α → ℝ,
      (∀ X, IsCheapestBase M₁ p X → M₂.IsBase (S \ X)) ∧
      (∀ Y, IsCheapestBase M₂ p Y → M₁.IsBase (S \ Y)) := by
  let p : α → ℝ := fun x =>
    if x ∈ C₁ \ C₂ then 0
    else if x ∈ C₂ \ C₁ then 1
    else r x
  have hp_D : ∀ x ∈ C₁ \ C₂, p x = 0 := fun x hx => if_pos hx
  have hp_E : ∀ x ∈ C₂ \ C₁, p x = 1 := fun x hx => by
    have hnD : x ∉ C₁ \ C₂ := fun h => h.2 hx.1
    change (if x ∈ C₁ \ C₂ then 0 else if x ∈ C₂ \ C₁ then 1 else r x) = 1
    rw [if_neg hnD, if_pos hx]
  have hp_AB : ∀ x, x ∈ C₁ ∩ C₂ ∨ x ∈ S \ (C₁ ∪ C₂) → p x = r x := fun x hx => by
    have hnD : x ∉ C₁ \ C₂ := by
      rcases hx with h | h
      · exact fun hd => hd.2 h.2
      · exact fun hd => h.2 (Or.inl hd.1)
    have hnE : x ∉ C₂ \ C₁ := by
      rcases hx with h | h
      · exact fun he => he.2 h.1
      · exact fun he => h.2 (Or.inr he.1)
    change (if x ∈ C₁ \ C₂ then 0 else if x ∈ C₂ \ C₁ then 1 else r x) = r x
    rw [if_neg hnD, if_neg hnE]
  have huniq₁ : ∀ X, M₁.IsBase X → X ≠ C₁ → price p C₁ < price p X := by
    apply unique_min_base_of_exchange_lt hC₁₁
    intro e he f hf hsw
    rw [hE₁] at hf
    by_cases he₂ : e ∈ C₂
    · by_cases hf₂ : f ∈ C₂
      · rw [hp_AB e (Or.inl ⟨he, he₂⟩), hp_E f ⟨hf₂, hf.2⟩]
        exact hr_hi e
      · rw [hp_AB e (Or.inl ⟨he, he₂⟩), hp_AB f (Or.inr ⟨hf.1, by simp [hf.2, hf₂]⟩)]
        exact hr_edge e f (Or.inl ⟨⟨he, he₂⟩, ⟨hf.1, by simp [hf.2, hf₂]⟩, hsw⟩)
    · rw [hp_D e ⟨he, he₂⟩]
      by_cases hf₂ : f ∈ C₂
      · rw [hp_E f ⟨hf₂, hf.2⟩]; norm_num
      · rw [hp_AB f (Or.inr ⟨hf.1, by simp [hf.2, hf₂]⟩)]
        exact hr_lo f
  have huniq₂ : ∀ Y, M₂.dual.IsBase Y → Y ≠ C₂ → price p Y < price p C₂ := by
    apply unique_max_base_of_exchange_lt hC₂₂
    intro e he f hf hsw
    have hE₂d : M₂.dual.E = S := by simpa [Matroid.dual_ground] using hE₂
    rw [hE₂d] at hf
    by_cases he₁ : e ∈ C₁
    · by_cases hf₁ : f ∈ C₁
      · rw [hp_D f ⟨hf₁, hf.2⟩, hp_AB e (Or.inl ⟨he₁, he⟩)]
        exact hr_lo e
      · rw [hp_AB f (Or.inr ⟨hf.1, by simp [hf₁, hf.2]⟩), hp_AB e (Or.inl ⟨he₁, he⟩)]
        exact hr_edge f e (Or.inr ⟨⟨hf.1, by simp [hf₁, hf.2]⟩, ⟨he₁, he⟩, hsw⟩)
    · rw [hp_E e ⟨he, he₁⟩]
      by_cases hf₁ : f ∈ C₁
      · rw [hp_D f ⟨hf₁, hf.2⟩]; norm_num
      · rw [hp_AB f (Or.inr ⟨hf.1, by simp [hf₁, hf.2]⟩)]
        exact hr_hi f
  refine ⟨p, ?_, ?_⟩
  · intro X ⟨hX, hmin⟩
    have hXC : X = C₁ := by
      by_contra hne
      linarith [hmin C₁ hC₁₁, huniq₁ X hX hne]
    subst hXC
    have h := (Matroid.dual_isBase_iff'.mp hC₁₂).1
    rwa [hE₂] at h
  · intro Y ⟨hY, hmin⟩
    have hYS : Y ⊆ S := hE₂ ▸ hY.subset_ground
    have hSY_base : M₂.dual.IsBase (S \ Y) := by
      rw [Matroid.dual_isBase_iff', hE₂]
      exact ⟨by rwa [Set.sdiff_sdiff_cancel_left hYS], Set.sdiff_subset⟩
    have hSYC : S \ Y = C₂ := by
      by_contra hne
      have hC₂_m₂ : M₂.IsBase (S \ C₂) := by
        have := (Matroid.dual_isBase_iff'.mp hC₂₂).1
        rwa [hE₂] at this
      have hC₂S : C₂ ⊆ S := by
        have := hC₂₂.subset_ground
        rwa [Matroid.dual_ground, hE₂] at this
      have hle := hmin (S \ C₂) hC₂_m₂
      have hgt := huniq₂ (S \ Y) hSY_base hne
      linarith [price_compl p hYS, price_compl p hC₂S]
    rwa [hSYC]

/-- Special case: if `M₁` and `M₂.dual` admit two disjoint common bases `C₁, C₂`,
then Dütting–Végh holds immediately (with `p = 0` on `C₁`, `1` on `C₂`, `1/2` elsewhere). -/
theorem dv_of_disjoint_common_bases {S : Set α} {M₁ M₂ : Matroid α}
    (hE₁ : M₁.E = S) (hE₂ : M₂.E = S)
    {C₁ C₂ : Set α}
    (hC₁₁ : M₁.IsBase C₁) (hC₁₂ : M₂.dual.IsBase C₁)
    (hC₂₁ : M₁.IsBase C₂) (hC₂₂ : M₂.dual.IsBase C₂)
    (hdisj : Disjoint C₁ C₂) :
    ∃ p : α → ℝ,
      (∀ X, IsCheapestBase M₁ p X → M₂.IsBase (S \ X)) ∧
      (∀ Y, IsCheapestBase M₂ p Y → M₁.IsBase (S \ Y)) :=
  dv_of_exchange_ranking hE₁ hE₂ hC₁₁ hC₁₂ hC₂₁ hC₂₂ (r := fun _ => (1 / 2 : ℝ))
    (by norm_num) (by norm_num) (by
      rintro u v (⟨hu, _, _⟩ | ⟨_, hv, _⟩)
      · exact False.elim (Set.disjoint_left.mp hdisj hu.1 hu.2)
      · exact False.elim (Set.disjoint_left.mp hdisj hv.1 hv.2))

/-- Special case: if two common bases cover the entire ground set (`C₁ ∪ C₂ = S`),
then Dütting–Végh holds immediately. -/
theorem dv_of_covering_common_bases {S : Set α} {M₁ M₂ : Matroid α}
    (hE₁ : M₁.E = S) (hE₂ : M₂.E = S)
    {C₁ C₂ : Set α}
    (hC₁₁ : M₁.IsBase C₁) (hC₁₂ : M₂.dual.IsBase C₁)
    (hC₂₁ : M₁.IsBase C₂) (hC₂₂ : M₂.dual.IsBase C₂)
    (hcov : C₁ ∪ C₂ = S) :
    ∃ p : α → ℝ,
      (∀ X, IsCheapestBase M₁ p X → M₂.IsBase (S \ X)) ∧
      (∀ Y, IsCheapestBase M₂ p Y → M₁.IsBase (S \ Y)) :=
  dv_of_exchange_ranking hE₁ hE₂ hC₁₁ hC₁₂ hC₂₁ hC₂₂ (r := fun _ => (1 / 2 : ℝ))
    (by norm_num) (by norm_num) (by
      rintro u v (⟨_, hv, _⟩ | ⟨hu, _, _⟩)
      · exact False.elim (hv.2 (by rw [hcov]; exact hv.1))
      · exact False.elim (hu.2 (by rw [hcov]; exact hu.1)))

/-- Any acyclic binary relation on a finite type admits a strictly increasing ranking
function into the open unit interval `(0, 1)`, using predecessor counts. -/
lemma ranking_of_acyclic {R : α → α → Prop}
    (hacyc : ∀ x, ¬ Relation.TransGen R x x) :
    ∃ r : α → ℝ, (∀ x, 0 < r x) ∧ (∀ x, r x < 1) ∧
      (∀ u v, R u v → r u < r v) := by
  let pred : α → Finset α := fun x => Finset.univ.filter (fun y => Relation.TransGen R y x)
  let r : α → ℝ := fun x => (((pred x).card : ℝ) + 1) / ((Fintype.card α : ℝ) + 2)
  have hden : (0 : ℝ) < (Fintype.card α : ℝ) + 2 := by positivity
  refine ⟨r, ?_, ?_, ?_⟩
  · intro x
    exact div_pos (by positivity) hden
  · intro x
    have hcard : (pred x).card ≤ Fintype.card α := Finset.card_le_univ _
    have hnum : ((pred x).card : ℝ) + 1 < (Fintype.card α : ℝ) + 2 := by
      have : ((pred x).card : ℝ) ≤ (Fintype.card α : ℝ) := by exact_mod_cast hcard
      linarith
    exact (div_lt_one hden).mpr hnum
  · intro u v huv
    have hss : pred u ⊂ pred v := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨?_, ?_⟩
      · intro y hy
        simp only [pred, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
        exact Relation.TransGen.tail hy huv
      · intro heq
        have hu_v : u ∈ pred v := by
          simp only [pred, Finset.mem_filter, Finset.mem_univ, true_and]
          exact Relation.TransGen.single huv
        rw [← heq] at hu_v
        simp only [pred, Finset.mem_filter, Finset.mem_univ, true_and] at hu_v
        exact hacyc u hu_v
    have hlt : (pred u).card < (pred v).card := Finset.card_lt_card hss
    have hltR : ((pred u).card : ℝ) + 1 < ((pred v).card : ℝ) + 1 := by
      have : ((pred u).card : ℝ) < ((pred v).card : ℝ) := by exact_mod_cast hlt
      linarith
    exact div_lt_div_of_pos_right hltR hden

/-- Clean reduction of Dütting–Végh to acyclicity of `H(C₁, C₂)`. -/
theorem dv_of_acyclic_exchange {S : Set α} {M₁ M₂ : Matroid α}
    (hE₁ : M₁.E = S) (hE₂ : M₂.E = S)
    {C₁ C₂ : Set α}
    (hC₁₁ : M₁.IsBase C₁) (hC₁₂ : M₂.dual.IsBase C₁)
    (hC₂₁ : M₁.IsBase C₂) (hC₂₂ : M₂.dual.IsBase C₂)
    (hacyc : ∀ x, ¬ Relation.TransGen (ExchangeEdge M₁ M₂.dual S C₁ C₂) x x) :
    ∃ p : α → ℝ,
      (∀ X, IsCheapestBase M₁ p X → M₂.IsBase (S \ X)) ∧
      (∀ Y, IsCheapestBase M₂ p Y → M₁.IsBase (S \ Y)) := by
  obtain ⟨r, hlo, hhi, hedge⟩ := ranking_of_acyclic hacyc
  exact dv_of_exchange_ranking hE₁ hE₂ hC₁₁ hC₁₂ hC₂₁ hC₂₂ hlo hhi hedge

/-- Same 2-cycle cannot occur in both `H(C₁, C₂)` and `H(C₂, C₁)` when `|C₁ ∩ C₂|` is minimal
among pairs of common bases. -/
lemma no_same_2cycle {M₁ M₂ : Matroid α} {S C₁ C₂ : Set α}
    (hC₂₁ : M₁.IsBase C₂) (hC₂₂ : M₂.IsBase C₂)
    (hmin : ∀ X Y, M₁.IsBase X → M₂.IsBase X → M₁.IsBase Y → M₂.IsBase Y →
      (Finset.univ.filter (fun x => x ∈ C₁ ∩ C₂)).card ≤
      (Finset.univ.filter (fun x => x ∈ X ∩ Y)).card)
    {a b : α} (ha : a ∈ C₁ ∩ C₂) (hb : b ∈ S \ (C₁ ∪ C₂))
    (h1 : M₁.IsBase (insert b (C₁ \ {a})))
    (h2' : M₂.IsBase (insert b (C₁ \ {a}))) : False := by
  let C₁' := insert b (C₁ \ {a})
  have hlt : (Finset.univ.filter (fun x => x ∈ C₁' ∩ C₂)).card <
      (Finset.univ.filter (fun x => x ∈ C₁ ∩ C₂)).card := by
    have hss : Finset.univ.filter (fun x => x ∈ C₁' ∩ C₂) ⊂
        Finset.univ.filter (fun x => x ∈ C₁ ∩ C₂) := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨?_, ?_⟩
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_inter_iff,
          C₁', Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff] at hx ⊢
        rcases hx.1 with rfl | ⟨hx1, _⟩
        · exact absurd (Or.inr hx.2) hb.2
        · exact ⟨hx1, hx.2⟩
      · intro heq
        have ha_mem : a ∈ Finset.univ.filter (fun x => x ∈ C₁ ∩ C₂) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ha
        rw [← heq] at ha_mem
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_inter_iff,
          C₁', Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff] at ha_mem
        rcases ha_mem.1 with rfl | ⟨_, hne⟩
        · exact hb.2 (Or.inl ha.1)
        · exact hne (by simp)
    exact Finset.card_lt_card hss
  have hge := hmin C₁' C₂ h1 h2' hC₂₁ hC₂₂
  have hge' : (Finset.univ.filter (fun x => x ∈ C₁ ∩ C₂)).card ≤
      (Finset.univ.filter (fun x => x ∈ C₁' ∩ C₂)).card := by
    convert hge using 2
    ext x; simp
  exact Nat.not_lt_of_ge hge' hlt

omit [Fintype α] in
/-- For any two common bases `C₁, C₂` minimizing `|C₁ ∩ C₂|` with `C₁ \ C₂ = {d}` and
`C₂ \ C₁ = {e}`, if `C₁ - a + b` is a basis and `C₂ - a + b` is not, then `insert b A`
is a basis. -/
lemma insert_a_of_2cycle_helper {M : Matroid α} {A : Set α} {d e a b : α}
    (haA : a ∈ A) (hbA : b ∉ A) (hdA : d ∉ A) (heA : e ∉ A)
    (hbd : b ≠ d) (hbe : b ≠ e) (hde : d ≠ e)
    (hC1 : M.IsBase (insert d A))
    (hC2 : M.IsBase (insert e A))
    (hsw1 : M.IsBase (insert b (insert d A \ {a})))
    (hnot2 : ¬ M.IsBase (insert b (insert e A \ {a}))) :
    M.IsBase (insert b A) := by
  have hbE : b ∈ M.E := hsw1.subset_ground (Set.mem_insert b _)
  have hA_ind : M.Indep A := hC1.indep.subset (Set.subset_insert d A)
  have hA_E : A ⊆ M.E := hA_ind.subset_ground
  have heE : e ∈ M.E := hC2.subset_ground (Set.mem_insert e A)
  by_contra hnot
  have hb_cl : b ∈ M.closure A := by
    by_contra hnc
    have hind : M.Indep (insert b A) := (hA_ind.insert_indep_iff_of_notMem hbA).mpr ⟨hbE, hnc⟩
    have hbase : M.IsBase (insert b A) := by
      have : insert b A = insert b (insert d A \ {d}) := by
        ext x; simp only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
        constructor
        · rintro (rfl | hx)
          · exact Or.inl rfl
          · exact Or.inr ⟨Or.inr hx, fun h => hdA (h ▸ hx)⟩
        · rintro (rfl | ⟨rfl | hx, hne⟩)
          · exact Or.inl rfl
          · exact absurd rfl hne
          · exact Or.inr hx
      rw [this]
      have hcomm : insert b (insert d A \ {d}) = insert b (insert d A) \ {d} :=
        Set.insert_sdiff_singleton_comm hbd (insert d A)
      rw [hcomm]
      exact hC1.exchange_isBase_of_indep' (Set.mem_insert d A) (by simp [hbA, hbd])
        (by rwa [← hcomm, ← this])
    exact hnot hbase
  have ha_fc : a ∈ M.fundCircuit b A := by
    by_contra hna
    have hK_sub : M.fundCircuit b A \ {b} ⊆ A \ {a} := by
      intro x ⟨hxK, hxb⟩
      have hxA : x ∈ A := by
        rcases M.fundCircuit_subset_insert b A hxK with rfl | hx'
        · exact absurd rfl hxb
        · exact hx'
      exact ⟨hxA, fun hxa => hna (hxa ▸ hxK)⟩
    have hK := hA_ind.fundCircuit_isCircuit hb_cl hbA
    have hb_in : b ∈ M.closure (A \ {a}) :=
      M.closure_subset_closure hK_sub (hK.mem_closure_sdiff_singleton_of_mem (M.mem_fundCircuit b A))
    have hsub : A \ {a} ⊆ insert d A \ {a} :=
      Set.sdiff_subset_sdiff (Set.subset_insert d A) Set.Subset.rfl
    have hb_in' : b ∈ M.closure (insert d A \ {a}) := M.closure_subset_closure hsub hb_in
    have hbn : b ∉ insert d A \ {a} := by simp [hbA, hbd]
    have hind : M.Indep (insert b (insert d A \ {a})) := hsw1.indep
    exact ((hC1.indep.sdiff {a}).insert_indep_iff_of_notMem hbn).mp hind |>.2 hb_in'
  have hK := hA_ind.fundCircuit_isCircuit hb_cl hbA
  have hba_E : insert b (A \ {a}) ⊆ M.E :=
    Set.insert_subset hbE (Set.sdiff_subset.trans hA_E)
  have hbe_E : insert b (insert e A \ {a}) ⊆ M.E :=
    Set.insert_subset hbE (Set.sdiff_subset.trans (Set.insert_subset heE hA_E))
  have ha_cl : a ∈ M.closure (insert b (A \ {a})) := by
    have hsub : M.fundCircuit b A \ {a} ⊆ insert b (A \ {a}) := by
      intro x ⟨hxK, hxa⟩
      rcases M.fundCircuit_subset_insert b A hxK with hxb | hxA
      · rw [Set.mem_singleton_iff.mp hxb]; exact Set.mem_insert b _
      · exact Set.mem_insert_of_mem b ⟨hxA, hxa⟩
    exact M.closure_subset_closure hsub (hK.mem_closure_sdiff_singleton_of_mem ha_fc)
  have hC2_sub : insert e A ⊆ M.closure (insert b (insert e A \ {a})) := by
    intro x hx
    rcases hx with hxe | hxA
    · rw [hxe]
      exact M.subset_closure _ hbe_E (Set.mem_insert_of_mem b ⟨Set.mem_insert e A,
        fun h => heA (h ▸ haA)⟩)
    · by_cases hxa : x = a
      · subst hxa
        exact M.closure_subset_closure
          (Set.insert_subset_insert (Set.sdiff_subset_sdiff (Set.subset_insert e A) Set.Subset.rfl))
          ha_cl
      · exact M.subset_closure _ hbe_E (Set.mem_insert_of_mem b ⟨Set.mem_insert_of_mem e hxA, hxa⟩)
  have hspan : M.closure (insert b (insert e A \ {a})) = M.E := by
    apply Set.Subset.antisymm (M.closure_subset_ground _)
    rw [← hC2.closure_eq]
    exact M.closure_subset_closure_of_subset_closure hC2_sub
  have hba_ind : M.Indep (insert b (A \ {a})) := by
    have hmem := (hA_ind.mem_fundCircuit_iff hb_cl hbA).mp ha_fc
    have hba : b ≠ a := fun h => hbA (h ▸ haA)
    rwa [← Set.insert_sdiff_singleton_comm hba A] at hmem
  have he_ncl_A : e ∉ M.closure A :=
    ((hA_ind.insert_indep_iff_of_notMem heA).mp hC2.indep).2
  have hcl_eq : M.closure (insert b (A \ {a})) = M.closure A := by
    apply Set.Subset.antisymm
    · rw [← M.closure_closure A]
      apply M.closure_subset_closure
      intro x hx
      rcases hx with hxb | ⟨hxA, _⟩
      · rw [hxb]; exact hb_cl
      · exact M.subset_closure A hA_E hxA
    · rw [← M.closure_closure (insert b (A \ {a}))]
      apply M.closure_subset_closure
      intro x hxA
      by_cases hxa : x = a
      · subst hxa; exact ha_cl
      · exact M.subset_closure _ hba_E (Set.mem_insert_of_mem b ⟨hxA, hxa⟩)
  have hind2 : M.Indep (insert e (insert b (A \ {a}))) :=
    (hba_ind.insert_indep_iff_of_notMem (by simp [heA, hbe.symm])).mpr
      ⟨heE, by rwa [hcl_eq]⟩
  have heq : insert e (insert b (A \ {a})) = insert b (insert e A \ {a}) := by
    ext x; simp only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
    constructor
    · rintro (rfl | rfl | ⟨hxA, hxa⟩)
      · exact Or.inr ⟨Or.inl rfl, fun h => heA (h ▸ haA)⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨Or.inr hxA, hxa⟩
    · rintro (rfl | ⟨rfl | hxA, hxa⟩)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr ⟨hxA, hxa⟩)
  have hbase2 : M.IsBase (insert b (insert e A \ {a})) :=
    Matroid.Indep.isBase_of_spanning (heq ▸ hind2) ⟨hspan, hbe_E⟩
  exact hnot2 hbase2

omit [Fintype α] in
/-- Whenever `A = {a}` and `B = {b}` are singletons, any cycle in `ExchangeEdge` yields
both the edge `a → b` and the edge `b → a`. -/
lemma transGen_singleton_ab {M₁ M₂ : Matroid α} {S C₁ C₂ : Set α} {a b : α}
    (hA : C₁ ∩ C₂ = {a}) (hB : S \ (C₁ ∪ C₂) = {b})
    {x : α} (h : Relation.TransGen (ExchangeEdge M₁ M₂ S C₁ C₂) x x) :
    M₁.IsBase (insert b (C₁ \ {a})) ∧ M₂.IsBase (insert b (C₂ \ {a})) := by
  have hab : a ≠ b := by
    intro heq
    have ha : a ∈ C₁ ∩ C₂ := by rw [hA]; exact Set.mem_singleton a
    have hb : b ∈ S \ (C₁ ∪ C₂) := by rw [hB]; exact Set.mem_singleton b
    rw [heq] at ha
    exact hb.2 (Or.inl ha.1)
  have hedge_info : ∀ u v, ExchangeEdge M₁ M₂ S C₁ C₂ u v →
      (u = a ∧ v = b ∧ M₁.IsBase (insert b (C₁ \ {a}))) ∨
      (u = b ∧ v = a ∧ M₂.IsBase (insert b (C₂ \ {a}))) := by
    rintro u v (⟨hu, hv, hsw⟩ | ⟨hu, hv, hsw⟩)
    · rw [hA, Set.mem_singleton_iff] at hu
      rw [hB, Set.mem_singleton_iff] at hv
      subst hu; subst hv
      exact Or.inl ⟨rfl, rfl, hsw⟩
    · rw [hB, Set.mem_singleton_iff] at hu
      rw [hA, Set.mem_singleton_iff] at hv
      subst hu; subst hv
      exact Or.inr ⟨rfl, rfl, hsw⟩
  have h1_of : ∀ u v, Relation.TransGen (ExchangeEdge M₁ M₂ S C₁ C₂) u v →
      u = a → M₁.IsBase (insert b (C₁ \ {a})) := by
    intro u v huv hua
    induction huv using Relation.TransGen.head_induction_on with
    | single hstep =>
      rcases hedge_info _ _ hstep with ⟨_, _, h1⟩ | ⟨hba, _, _⟩
      · exact h1
      · exact absurd (hua.symm.trans hba) hab
    | head hstep _ _ =>
      rcases hedge_info _ _ hstep with ⟨_, _, h1⟩ | ⟨hba, _, _⟩
      · exact h1
      · exact absurd (hua.symm.trans hba) hab
  have h2_of : ∀ u v, Relation.TransGen (ExchangeEdge M₁ M₂ S C₁ C₂) u v →
      u = b → M₂.IsBase (insert b (C₂ \ {a})) := by
    intro u v huv hub
    induction huv using Relation.TransGen.head_induction_on with
    | single hstep =>
      rcases hedge_info _ _ hstep with ⟨hba, _, _⟩ | ⟨_, _, h2⟩
      · exact absurd (hba.symm.trans hub) hab
      · exact h2
    | head hstep _ _ =>
      rcases hedge_info _ _ hstep with ⟨hba, _, _⟩ | ⟨_, _, h2⟩
      · exact absurd (hba.symm.trans hub) hab
      · exact h2
  have h_aux : ∀ u v, Relation.TransGen (ExchangeEdge M₁ M₂ S C₁ C₂) u v → u = v →
      M₁.IsBase (insert b (C₁ \ {a})) ∧ M₂.IsBase (insert b (C₂ \ {a})) := by
    intro u v huv heq
    induction huv using Relation.TransGen.head_induction_on with
    | single hstep =>
      rcases hedge_info _ _ hstep with ⟨hxa, hxb, _⟩ | ⟨hxb, hxa, _⟩
      · exact absurd (hxa.symm.trans (heq.trans hxb)) hab
      · exact absurd (hxa.symm.trans (heq.symm.trans hxb)) hab
    | head hstep hrest _ =>
      rcases hedge_info _ _ hstep with ⟨_, hyb, h1⟩ | ⟨_, hya, h2⟩
      · exact ⟨h1, h2_of _ _ hrest hyb⟩
      · exact ⟨h1_of _ _ hrest hya, h2⟩
  exact h_aux x x h rfl

/-- Full proof of the Dütting–Végh conjecture whenever `M₁` and `M₂.dual` admit two
common bases `C₁, C₂` minimizing `|C₁ ∩ C₂|` with `|C₁ ∩ C₂| = 1` and `|S \ (C₁ ∪ C₂)| = 1`
(which holds automatically for every `|C₁ ∩ C₂| = 1` when `|S| = 2r`). -/
theorem dv_of_overlap_one {S : Set α} {M₁ M₂ : Matroid α}
    (hE₁ : M₁.E = S) (hE₂ : M₂.E = S)
    {C₁ C₂ : Set α}
    (hC₁₁ : M₁.IsBase C₁) (hC₁₂ : M₂.dual.IsBase C₁)
    (hC₂₁ : M₁.IsBase C₂) (hC₂₂ : M₂.dual.IsBase C₂)
    (hmin : ∀ X Y, M₁.IsBase X → M₂.dual.IsBase X → M₁.IsBase Y → M₂.dual.IsBase Y →
      (Finset.univ.filter (fun x => x ∈ C₁ ∩ C₂)).card ≤
      (Finset.univ.filter (fun x => x ∈ X ∩ Y)).card)
    {a b : α} (hA : C₁ ∩ C₂ = {a}) (hB : S \ (C₁ ∪ C₂) = {b}) :
    ∃ p : α → ℝ,
      (∀ X, IsCheapestBase M₁ p X → M₂.IsBase (S \ X)) ∧
      (∀ Y, IsCheapestBase M₂ p Y → M₁.IsBase (S \ Y)) := by
  by_cases hacyc1 : ∀ x, ¬ Relation.TransGen (ExchangeEdge M₁ M₂.dual S C₁ C₂) x x
  · exact dv_of_acyclic_exchange hE₁ hE₂ hC₁₁ hC₁₂ hC₂₁ hC₂₂ hacyc1
  · push Not at hacyc1
    obtain ⟨x₁, hx₁⟩ := hacyc1
    obtain ⟨h1, _⟩ := transGen_singleton_ab hA hB hx₁
    by_cases hacyc2 : ∀ x, ¬ Relation.TransGen (ExchangeEdge M₁ M₂.dual S C₂ C₁) x x
    · exact dv_of_acyclic_exchange hE₁ hE₂ hC₂₁ hC₂₂ hC₁₁ hC₁₂ hacyc2
    · push Not at hacyc2
      obtain ⟨x₂, hx₂⟩ := hacyc2
      have hA' : C₂ ∩ C₁ = {a} := by rw [Set.inter_comm, hA]
      have hB' : S \ (C₂ ∪ C₁) = {b} := by rw [Set.union_comm, hB]
      obtain ⟨_, h2'⟩ := transGen_singleton_ab hA' hB' hx₂
      have ha : a ∈ C₁ ∩ C₂ := by rw [hA]; exact Set.mem_singleton a
      have hb : b ∈ S \ (C₁ ∪ C₂) := by rw [hB]; exact Set.mem_singleton b
      exact False.elim (no_same_2cycle hC₂₁ hC₂₂ hmin ha hb h1 h2')

omit [Fintype α] in
/-- Unique-matching / triangular-matching lemma for matroids (6-line induction on `k`):
If `e : Fin k → α` lies in a basis `C` (injective), `f : Fin k → α` lies in `M.E \ C`
(injective), `M.IsBase (insert (f i) (C \ {e i}))` for all `i`, and for all `j < i`,
`¬ M.IsBase (insert (f i) (C \ {e j}))`, then replacing `{e_0, …, e_{k-1}}` by
`{f_0, …, f_{k-1}}` in `C` produces a basis of `M`. -/
lemma isBase_of_triangular_matching {M : Matroid α} {C : Set α} (hC : M.IsBase C) :
    ∀ {k : ℕ} (e f : Fin k → α),
      Function.Injective e → Function.Injective f →
      (∀ i, e i ∈ C) → (∀ i, f i ∈ M.E \ C) →
      (∀ i, M.IsBase (insert (f i) (C \ {e i}))) →
      (∀ i j : Fin k, j < i → ¬ M.IsBase (insert (f i) (C \ {e j}))) →
      M.IsBase ((C \ Set.range e) ∪ Set.range f)
  | 0, e, f, _, _, _, _, _, _ => by
    simpa [Set.range_eq_empty] using hC
  | k + 1, e, f, he_inj, hf_inj, heC, hfEC, hdiag, htri => by
    let e' : Fin k → α := fun i => e i.castSucc
    let f' : Fin k → α := fun i => f i.castSucc
    have hIH : M.IsBase ((C \ Set.range e') ∪ Set.range f') :=
      isBase_of_triangular_matching hC e' f'
        (he_inj.comp (Fin.castSucc_injective k))
        (hf_inj.comp (Fin.castSucc_injective k))
        (fun i => heC i.castSucc)
        (fun i => hfEC i.castSucc)
        (fun i => hdiag i.castSucc)
        (fun i j hji => htri i.castSucc j.castSucc hji)
    let C' : Set α := (C \ Set.range e') ∪ Set.range f'
    have hfk_E : f (Fin.last k) ∈ M.E := (hfEC (Fin.last k)).1
    have hfk_nC : f (Fin.last k) ∉ C := (hfEC (Fin.last k)).2
    have hfk_nC' : f (Fin.last k) ∉ C' := by
      rintro (⟨h, _⟩ | ⟨j, hj⟩)
      · exact hfk_nC h
      · exact absurd (hf_inj hj) (Fin.castSucc_ne_last j)
    have hek_C' : e (Fin.last k) ∈ C' :=
      Or.inl ⟨heC (Fin.last k), by
        rintro ⟨j, hj⟩
        exact absurd (he_inj hj) (Fin.castSucc_ne_last j)⟩
    have hfk_clC : f (Fin.last k) ∈ M.closure C := by
      rw [hC.closure_eq]; exact hfk_E
    have hfk_clC' : f (Fin.last k) ∈ M.closure C' := by
      rw [hIH.closure_eq]; exact hfk_E
    have hK_circ : M.IsCircuit (M.fundCircuit (f (Fin.last k)) C) :=
      hC.indep.fundCircuit_isCircuit hfk_clC hfk_nC
    -- `M.fundCircuit (f (Fin.last k)) C ⊆ insert (f (Fin.last k)) C'`
    have hK_sub : M.fundCircuit (f (Fin.last k)) C ⊆ insert (f (Fin.last k)) C' := by
      intro x hxK
      rcases M.fundCircuit_subset_insert (f (Fin.last k)) C hxK with rfl | hxC
      · exact Set.mem_insert _ _
      · apply Set.mem_insert_of_mem
        apply Or.inl
        refine ⟨hxC, ?_⟩
        rintro ⟨j, hj⟩
        have hx_ne : x ≠ f (Fin.last k) := fun h => hfk_nC (h ▸ hxC)
        have hind : M.Indep (insert (f (Fin.last k)) C \ {e j.castSucc}) :=
          (hC.indep.mem_fundCircuit_iff hfk_clC hfk_nC).mp (by
            have : e j.castSucc = x := hj
            rw [this]; exact hxK)
        have hbase : M.IsBase (insert (f (Fin.last k)) (C \ {e j.castSucc})) := by
          have hne : f (Fin.last k) ≠ e j.castSucc := fun h => hfk_nC (h ▸ heC j.castSucc)
          have hb := hC.exchange_isBase_of_indep' (heC j.castSucc) hfk_nC hind
          rwa [← Set.insert_sdiff_singleton_comm hne] at hb
        exact htri (Fin.last k) j.castSucc (Fin.castSucc_lt_last j) hbase
    have hK_eq : M.fundCircuit (f (Fin.last k)) C = M.fundCircuit (f (Fin.last k)) C' :=
      hK_circ.eq_fundCircuit_of_subset hIH.indep hK_sub
    have hek_in_K : e (Fin.last k) ∈ M.fundCircuit (f (Fin.last k)) C := by
      rw [hC.indep.mem_fundCircuit_iff hfk_clC hfk_nC]
      have hne : f (Fin.last k) ≠ e (Fin.last k) := fun h => hfk_nC (h ▸ heC (Fin.last k))
      rw [← Set.insert_sdiff_singleton_comm hne]
      exact (hdiag (Fin.last k)).indep
    have hek_in_K' : e (Fin.last k) ∈ M.fundCircuit (f (Fin.last k)) C' := hK_eq ▸ hek_in_K
    have hind_swap : M.Indep (insert (f (Fin.last k)) C' \ {e (Fin.last k)}) :=
      (hIH.indep.mem_fundCircuit_iff hfk_clC' hfk_nC').mp hek_in_K'
    have hbase_swap : M.IsBase (insert (f (Fin.last k)) (C' \ {e (Fin.last k)})) := by
      have hne : f (Fin.last k) ≠ e (Fin.last k) := fun h => hfk_nC (h ▸ heC (Fin.last k))
      have hb := hIH.exchange_isBase_of_indep' hek_C' hfk_nC' hind_swap
      rwa [← Set.insert_sdiff_singleton_comm hne] at hb
    have hset_eq : insert (f (Fin.last k)) (C' \ {e (Fin.last k)}) =
        (C \ Set.range e) ∪ Set.range f := by
      ext x
      simp only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_union,
        Set.mem_range, C', e', f']
      constructor
      · rintro (rfl | ⟨⟨hxC, hne⟩ | ⟨j, rfl⟩, hne_ek⟩)
        · exact Or.inr ⟨Fin.last k, rfl⟩
        · apply Or.inl
          refine ⟨hxC, ?_⟩
          rintro ⟨i, hi⟩
          revert hi
          refine Fin.lastCases ?_ ?_ i
          · intro h; exact hne_ek h.symm
          · intro j hj; exact hne ⟨j, hj⟩
        · exact Or.inr ⟨j.castSucc, rfl⟩
      · rintro (⟨hxC, hne⟩ | ⟨i, rfl⟩)
        · apply Or.inr
          refine ⟨Or.inl ⟨hxC, ?_⟩, ?_⟩
          · rintro ⟨j, hj⟩; exact hne ⟨j.castSucc, hj⟩
          · intro hx; exact hne ⟨Fin.last k, hx.symm⟩
        · refine Fin.lastCases ?_ ?_ i
          · exact Or.inl rfl
          · intro j
            apply Or.inr
            refine ⟨Or.inr ⟨j, rfl⟩, ?_⟩
            intro h
            exact hfk_nC' (by
              have : f j.castSucc = e (Fin.last k) := h
              exact (hfEC j.castSucc).2 (this ▸ heC (Fin.last k)) |> False.elim)
    rwa [← hset_eq]

omit [Fintype α] in
/-- Immediate corollary of `isBase_of_triangular_matching`: if `e, f : Fin k → α` form a
unique matching in the exchange graph of `C` in `M`, then `(C \ range e) ∪ range f` is a basis. -/
lemma isBase_of_unique_matching {M : Matroid α} {C : Set α} (hC : M.IsBase C)
    {k : ℕ} (e f : Fin k → α)
    (he_inj : Function.Injective e) (hf_inj : Function.Injective f)
    (heC : ∀ i, e i ∈ C) (hfEC : ∀ i, f i ∈ M.E \ C)
    (huniq : ∀ i j : Fin k, M.IsBase (insert (f i) (C \ {e j})) ↔ i = j) :
    M.IsBase ((C \ Set.range e) ∪ Set.range f) :=
  isBase_of_triangular_matching hC e f he_inj hf_inj heC hfEC
    (fun i => (huniq i i).mpr rfl)
    (fun i j hji h => absurd ((huniq i j).mp h) (ne_of_gt hji))

/-- Generalization of `no_same_2cycle`: if `k ≥ 1` and `e, f : Fin k → α` (with
`range e ⊆ C₁ ∩ C₂` and `range f ⊆ S \ (C₁ ∪ C₂)`) admit unique matchings in both
`M₁` on `C₁` and `M₂` on `C₁` (for instance from two chordless cycles on the same
vertex set `(range e, range f)` in `H(C₁, C₂)` and `H(C₂, C₁)`), then `|C₁ ∩ C₂|`
cannot be minimal among pairs of common bases. -/
lemma no_same_matching {M₁ M₂ : Matroid α} {S C₁ C₂ : Set α}
    (hE₁ : M₁.E = S) (hE₂ : M₂.E = S)
    (hC₁₁ : M₁.IsBase C₁) (hC₁₂ : M₂.IsBase C₁)
    (hC₂₁ : M₁.IsBase C₂) (hC₂₂ : M₂.IsBase C₂)
    (hmin : ∀ X Y, M₁.IsBase X → M₂.IsBase X → M₁.IsBase Y → M₂.IsBase Y →
      (Finset.univ.filter (fun x => x ∈ C₁ ∩ C₂)).card ≤
      (Finset.univ.filter (fun x => x ∈ X ∩ Y)).card)
    {k : ℕ} (hk : 0 < k) (e f₁ f₂ : Fin k → α)
    (he_inj : Function.Injective e)
    (hf₁_inj : Function.Injective f₁)
    (hf₂_inj : Function.Injective f₂)
    (hrange_f : Set.range f₁ = Set.range f₂)
    (heA : ∀ i, e i ∈ C₁ ∩ C₂)
    (hf₁B : ∀ i, f₁ i ∈ S \ (C₁ ∪ C₂))
    (hf₂B : ∀ i, f₂ i ∈ S \ (C₁ ∪ C₂))
    (huniq₁ : ∀ i j : Fin k, M₁.IsBase (insert (f₁ i) (C₁ \ {e j})) ↔ i = j)
    (huniq₂ : ∀ i j : Fin k, M₂.IsBase (insert (f₂ i) (C₁ \ {e j})) ↔ i = j) : False := by
  have hb₁ : M₁.IsBase ((C₁ \ Set.range e) ∪ Set.range f₁) :=
    isBase_of_unique_matching hC₁₁ e f₁ he_inj hf₁_inj
      (fun i => (heA i).1)
      (fun i => ⟨hE₁ ▸ (hf₁B i).1, fun h => (hf₁B i).2 (Or.inl h)⟩)
      huniq₁
  have hb₂ : M₂.IsBase ((C₁ \ Set.range e) ∪ Set.range f₁) := by
    rw [hrange_f]
    exact isBase_of_unique_matching hC₁₂ e f₂ he_inj hf₂_inj
      (fun i => (heA i).1)
      (fun i => ⟨hE₂ ▸ (hf₂B i).1, fun h => (hf₂B i).2 (Or.inl h)⟩)
      huniq₂
  let C₁' : Set α := (C₁ \ Set.range e) ∪ Set.range f₁
  have hlt : (Finset.univ.filter (fun x => x ∈ C₁' ∩ C₂)).card <
      (Finset.univ.filter (fun x => x ∈ C₁ ∩ C₂)).card := by
    have hss : Finset.univ.filter (fun x => x ∈ C₁' ∩ C₂) ⊂
        Finset.univ.filter (fun x => x ∈ C₁ ∩ C₂) := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨?_, ?_⟩
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_inter_iff,
          C₁', Set.mem_union, Set.mem_sdiff, Set.mem_range] at hx ⊢
        rcases hx.1 with ⟨hx1, _⟩ | ⟨i, rfl⟩
        · exact ⟨hx1, hx.2⟩
        · exact absurd (Or.inr hx.2) (hf₁B i).2
      · intro heq
        let i0 : Fin k := ⟨0, hk⟩
        have hmem : e i0 ∈ Finset.univ.filter (fun x => x ∈ C₁ ∩ C₂) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact heA i0
        rw [← heq] at hmem
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_inter_iff,
          C₁', Set.mem_union, Set.mem_sdiff, Set.mem_range] at hmem
        rcases hmem.1 with ⟨_, hne⟩ | ⟨i, hi⟩
        · exact hne ⟨i0, rfl⟩
        · exact (hf₁B i).2 (Or.inl (hi ▸ (heA i0).1))
    exact Finset.card_lt_card hss
  have hge := hmin C₁' C₂ hb₁ hb₂ hC₂₁ hC₂₂
  have hge' : (Finset.univ.filter (fun x => x ∈ C₁ ∩ C₂)).card ≤
      (Finset.univ.filter (fun x => x ∈ C₁' ∩ C₂)).card := by
    convert hge using 2
    ext x; simp
  exact Nat.not_lt_of_ge hge' hlt

/-- Stronger version of `no_same_2cycle`: if `a ∈ C₁ ∩ C₂`, `b ∈ S \ (C₁ ∪ C₂)`,
and `H(C₁, C₂)` has the 2-cycle `(a, b)`, then `H(C₂, C₁)` cannot contain *either*
the arc `a → b` (in `G₁(C₂)`) *or* the arc `b → a` (in `G₂(C₁)`). -/
lemma no_shared_2cycle_arc {M₁ M₂ : Matroid α} {S C₁ C₂ : Set α}
    (hC₁₁ : M₁.IsBase C₁) (hC₁₂ : M₂.IsBase C₁)
    (hC₂₁ : M₁.IsBase C₂) (hC₂₂ : M₂.IsBase C₂)
    (hmin : ∀ X Y, M₁.IsBase X → M₂.IsBase X → M₁.IsBase Y → M₂.IsBase Y →
      (Finset.univ.filter (fun x => x ∈ C₁ ∩ C₂)).card ≤
      (Finset.univ.filter (fun x => x ∈ X ∩ Y)).card)
    {a b : α} (ha : a ∈ C₁ ∩ C₂) (hb : b ∈ S \ (C₁ ∪ C₂))
    (h1 : M₁.IsBase (insert b (C₁ \ {a})))
    (h2 : M₂.IsBase (insert b (C₂ \ {a})))
    (hother : M₁.IsBase (insert b (C₂ \ {a})) ∨ M₂.IsBase (insert b (C₁ \ {a}))) : False := by
  rcases hother with h1' | h2'
  · have hmin' : ∀ X Y, M₁.IsBase X → M₂.IsBase X → M₁.IsBase Y → M₂.IsBase Y →
        (Finset.univ.filter (fun x => x ∈ C₂ ∩ C₁)).card ≤
        (Finset.univ.filter (fun x => x ∈ X ∩ Y)).card := by
      intro X Y hX1 hX2 hY1 hY2
      have := hmin X Y hX1 hX2 hY1 hY2
      convert this using 2
      ext x; simp [Set.inter_comm]
    have ha' : a ∈ C₂ ∩ C₁ := ⟨ha.2, ha.1⟩
    have hb' : b ∈ S \ (C₂ ∪ C₁) := ⟨hb.1, by rw [Set.union_comm]; exact hb.2⟩
    exact no_same_2cycle hC₁₁ hC₁₂ hmin' ha' hb' h1' h2
  · exact no_same_2cycle hC₂₁ hC₂₂ hmin ha hb h1 h2'

/-- In the `|A| = |B| = 2` case (`A = {a₁, a₂}`, `B = {b₁, b₂}`), if `H(C₁, C₂)` has a
2-cycle `(a₁, b₁)` and `H(C₂, C₁)` has a 4-cycle on `A ∪ B` (either
`a₁ → b₁ → a₂ → b₂ → a₁` or `a₁ → b₂ → a₂ → b₁ → a₁`), then `|C₁ ∩ C₂|` is not minimal. -/
lemma no_2cycle_and_4cycle {M₁ M₂ : Matroid α} {S C₁ C₂ : Set α}
    (hC₁₁ : M₁.IsBase C₁) (hC₁₂ : M₂.IsBase C₁)
    (hC₂₁ : M₁.IsBase C₂) (hC₂₂ : M₂.IsBase C₂)
    (hmin : ∀ X Y, M₁.IsBase X → M₂.IsBase X → M₁.IsBase Y → M₂.IsBase Y →
      (Finset.univ.filter (fun x => x ∈ C₁ ∩ C₂)).card ≤
      (Finset.univ.filter (fun x => x ∈ X ∩ Y)).card)
    {a₁ b₁ a₂ b₂ : α} (ha₁ : a₁ ∈ C₁ ∩ C₂) (hb₁ : b₁ ∈ S \ (C₁ ∪ C₂))
    (h1 : M₁.IsBase (insert b₁ (C₁ \ {a₁})))
    (h2 : M₂.IsBase (insert b₁ (C₂ \ {a₁})))
    (h4 : (M₁.IsBase (insert b₁ (C₂ \ {a₁})) ∧ M₂.IsBase (insert b₁ (C₁ \ {a₂})) ∧
           M₁.IsBase (insert b₂ (C₂ \ {a₂})) ∧ M₂.IsBase (insert b₂ (C₁ \ {a₁}))) ∨
          (M₁.IsBase (insert b₂ (C₂ \ {a₁})) ∧ M₂.IsBase (insert b₂ (C₁ \ {a₂})) ∧
           M₁.IsBase (insert b₁ (C₂ \ {a₂})) ∧ M₂.IsBase (insert b₁ (C₁ \ {a₁})))) : False := by
  rcases h4 with ⟨h1', _, _, _⟩ | ⟨_, _, _, h2'⟩
  · exact no_shared_2cycle_arc hC₁₁ hC₁₂ hC₂₁ hC₂₂ hmin ha₁ hb₁ h1 h2 (Or.inl h1')
  · exact no_shared_2cycle_arc hC₁₁ hC₁₂ hC₂₁ hC₂₂ hmin ha₁ hb₁ h1 h2 (Or.inr h2')

omit [Fintype α] in
/-- Companion closure lemma for `|C₁ \ C₂| = 1`: if `C₁ = insert d A`, `C₂ = insert e A`,
`C₁ - a + b` is a basis, and `C₂ - a + b` is not, then `insert d (insert e (A \ {a}))` is
a basis. -/
lemma insert_de_of_2cycle_helper {M : Matroid α} {A : Set α} {d e a b : α}
    (haA : a ∈ A) (hbA : b ∉ A) (hdA : d ∉ A) (heA : e ∉ A)
    (hbd : b ≠ d) (hbe : b ≠ e) (hde : d ≠ e)
    (hC1 : M.IsBase (insert d A))
    (hC2 : M.IsBase (insert e A))
    (hsw1 : M.IsBase (insert b (insert d A \ {a})))
    (hnot2 : ¬ M.IsBase (insert b (insert e A \ {a}))) :
    M.IsBase (insert d (insert e (A \ {a}))) := by
  have hd_ne_a : d ≠ a := fun h => hdA (h ▸ haA)
  have he_ne_a : e ≠ a := fun h => heA (h ▸ haA)
  have hb_ne_a : b ≠ a := fun h => hbA (h ▸ haA)
  have h1_eq : insert d A \ {a} = insert d (A \ {a}) :=
    (Set.insert_sdiff_singleton_comm hd_ne_a A).symm
  have h2_eq : insert e A \ {a} = insert e (A \ {a}) :=
    (Set.insert_sdiff_singleton_comm he_ne_a A).symm
  have hd_ind : M.Indep (insert d (A \ {a})) := by
    rw [← h1_eq]; exact hC1.indep.sdiff {a}
  have he_ind : M.Indep (insert e (A \ {a})) := by
    rw [← h2_eq]; exact hC2.indep.sdiff {a}
  have heE : e ∈ M.E := hC2.subset_ground (Set.mem_insert e A)
  have hdE : d ∈ M.E := hC1.subset_ground (Set.mem_insert d A)
  have hA_ind : M.Indep A := hC1.indep.subset (Set.subset_insert d A)
  have hAa_E : A \ {a} ⊆ M.E := Set.sdiff_subset.trans hA_ind.subset_ground
  have hbE : b ∈ M.E := hsw1.subset_ground (Set.mem_insert b _)
  by_contra hnot
  have he_cl : e ∈ M.closure (insert d (A \ {a})) := by
    by_contra hnc
    have hind : M.Indep (insert e (insert d (A \ {a}))) :=
      (hd_ind.insert_indep_iff_of_notMem (by simp [heA, hde.symm])).mpr ⟨heE, hnc⟩
    have hind' : M.Indep (insert d (insert e (A \ {a}))) := by
      rwa [Set.insert_comm]
    -- Show `insert d (insert e (A \ {a}))` is a basis by exchanging `a` in `C₁` for `e`.
    have heq_s : insert d (insert e (A \ {a})) = insert e (insert d A) \ {a} := by
      rw [Set.insert_comm, ← h1_eq, Set.insert_sdiff_singleton_comm he_ne_a (insert d A)]
    have hbase := hC1.exchange_isBase_of_indep' (f := e) (Set.mem_insert_of_mem d haA)
      (by simp [heA, hde.symm]) (by rwa [← heq_s])
    exact hnot (heq_s ▸ hbase)
  -- Since `e ∈ cl (insert d (A \ {a}))`, we have `cl (insert e (A \ {a})) ⊆ cl (insert d (A \ {a}))`.
  have hcl_sub : M.closure (insert e (A \ {a})) ⊆ M.closure (insert d (A \ {a})) := by
    apply M.closure_subset_closure_of_subset_closure
    intro x hx
    rcases hx with rfl | hx'
    · exact he_cl
    · exact M.subset_closure _ (Set.insert_subset hdE hAa_E) (Set.mem_insert_of_mem d hx')
  have hb_ncl_d : b ∉ M.closure (insert d (A \ {a})) := by
    have hsw1' : M.Indep (insert b (insert d (A \ {a}))) := by
      rw [← h1_eq]; exact hsw1.indep
    exact (hd_ind.insert_indep_iff_of_notMem (by simp [hbA, hbd])).mp hsw1' |>.2
  have hb_ncl_e : b ∉ M.closure (insert e (A \ {a})) := fun h => hb_ncl_d (hcl_sub h)
  have hsw2_ind : M.Indep (insert b (insert e (A \ {a}))) :=
    (he_ind.insert_indep_iff_of_notMem (by simp [hbA, hbe])).mpr ⟨hbE, hb_ncl_e⟩
  have hsw2_base : M.IsBase (insert b (insert e A \ {a})) := by
    have heq2 : insert b (insert e (A \ {a})) = insert b (insert e A) \ {a} := by
      rw [← h2_eq, Set.insert_sdiff_singleton_comm hb_ne_a (insert e A)]
    have hb := hC2.exchange_isBase_of_indep' (f := b) (Set.mem_insert_of_mem e haA)
      (by simp [hbA, hbe]) (by rwa [← heq2])
    rwa [← Set.insert_sdiff_singleton_comm hb_ne_a (insert e A)] at hb
  exact hnot2 hsw2_base

/-- Full theorem (`|C₁ \ C₂| = 1`, any `|A| ≥ 1`, any `|B| ≥ 1`, ANY matroids including
non-representable ones): if `C₁ = insert d A` and `C₂ = insert e A` are common bases
minimizing `|C₁ ∩ C₂|`, then `H(C₁, C₂)` contains NO 2-cycle `(a, b)`. -/
theorem no_2cycle_of_diff_one {M₁ M₂ : Matroid α} {S A : Set α} {d e a b : α}
    (hmin : ∀ X Y, M₁.IsBase X → M₂.IsBase X → M₁.IsBase Y → M₂.IsBase Y →
      (Finset.univ.filter (fun x => x ∈ insert d A ∩ insert e A)).card ≤
      (Finset.univ.filter (fun x => x ∈ X ∩ Y)).card)
    (haA : a ∈ A) (hb : b ∈ S \ (insert d A ∪ insert e A))
    (hdA : d ∉ A) (heA : e ∉ A) (hde : d ≠ e)
    (hC11 : M₁.IsBase (insert d A)) (hC12 : M₂.IsBase (insert d A))
    (hC21 : M₁.IsBase (insert e A)) (hC22 : M₂.IsBase (insert e A))
    (hsw1 : M₁.IsBase (insert b (insert d A \ {a})))
    (hsw2 : M₂.IsBase (insert b (insert e A \ {a}))) : False := by
  have hbA : b ∉ A := fun h => hb.2 (Or.inl (Or.inr h))
  have hbd : b ≠ d := fun h => hb.2 (Or.inl (Or.inl h))
  have hbe : b ≠ e := fun h => hb.2 (Or.inr (Or.inl h))
  -- By minimality of `|C₁ ∩ C₂|`, `C₂ - a + b ∉ B₁` and `C₁ - a + b ∉ B₂`.
  have hnot1 : ¬ M₁.IsBase (insert b (insert e A \ {a})) := fun h => by
    have ha' : a ∈ insert d A ∩ insert e A := ⟨Set.mem_insert_of_mem d haA, Set.mem_insert_of_mem e haA⟩
    exact no_shared_2cycle_arc hC11 hC12 hC21 hC22
      (fun X Y hX1 hX2 hY1 hY2 => by convert hmin X Y hX1 hX2 hY1 hY2 using 2; ext x; simp)
      ha' hb hsw1 hsw2 (Or.inl h)
  have hnot2 : ¬ M₂.IsBase (insert b (insert d A \ {a})) := fun h =>
    no_same_2cycle hC21 hC22
      (fun X Y hX1 hX2 hY1 hY2 => by convert hmin X Y hX1 hX2 hY1 hY2 using 2; ext x; simp)
      ⟨Set.mem_insert_of_mem d haA, Set.mem_insert_of_mem e haA⟩
      hb hsw1 h
  -- Apply both helper lemmas to both `M₁` and `M₂`:
  -- `X = insert b A` and `Y = insert d (insert e (A \ {a}))` are BOTH common bases!
  have hX1 : M₁.IsBase (insert b A) :=
    insert_a_of_2cycle_helper haA hbA hdA heA hbd hbe hde hC11 hC21 hsw1 hnot1
  have hX2 : M₂.IsBase (insert b A) :=
    insert_a_of_2cycle_helper haA hbA heA hdA hbe hbd hde.symm hC22 hC12 hsw2 hnot2
  have hY1 : M₁.IsBase (insert d (insert e (A \ {a}))) :=
    insert_de_of_2cycle_helper haA hbA hdA heA hbd hbe hde hC11 hC21 hsw1 hnot1
  have hY2 : M₂.IsBase (insert d (insert e (A \ {a}))) := by
    rw [Set.insert_comm]
    exact insert_de_of_2cycle_helper haA hbA heA hdA hbe hbd hde.symm hC22 hC12 hsw2 hnot2
  -- Yet `X ∩ Y = A \ {a}` has strictly smaller cardinality than `insert d A ∩ insert e A = A`.
  have hlt : (Finset.univ.filter (fun x => x ∈ insert b A ∩ insert d (insert e (A \ {a})))).card <
      (Finset.univ.filter (fun x => x ∈ insert d A ∩ insert e A)).card := by
    have hss : Finset.univ.filter (fun x => x ∈ insert b A ∩ insert d (insert e (A \ {a}))) ⊂
        Finset.univ.filter (fun x => x ∈ insert d A ∩ insert e A) := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨?_, ?_⟩
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_inter_iff,
          Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff] at hx ⊢
        rcases hx.1 with rfl | hxA
        · rcases hx.2 with rfl | rfl | ⟨hxA', _⟩
          · exact absurd rfl hbd
          · exact absurd rfl hbe
          · exact absurd hxA' hbA
        · exact ⟨Or.inr hxA, Or.inr hxA⟩
      · intro heq
        have hmem : a ∈ Finset.univ.filter (fun x => x ∈ insert d A ∩ insert e A) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_inter_iff,
            Set.mem_insert_iff]
          exact ⟨Or.inr haA, Or.inr haA⟩
        rw [← heq] at hmem
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_inter_iff,
          Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff] at hmem
        rcases hmem.2 with h | h | ⟨_, hne⟩
        · exact hdA (h ▸ haA)
        · exact heA (h ▸ haA)
        · exact hne (by simp)
    exact Finset.card_lt_card hss
  have hge := hmin _ _ hX1 hX2 hY1 hY2
  have hge' : (Finset.univ.filter (fun x => x ∈ insert d A ∩ insert e A)).card ≤
      (Finset.univ.filter (fun x => x ∈ insert b A ∩ insert d (insert e (A \ {a})))).card := by
    convert hge using 2
    ext x; simp
  exact Nat.not_lt_of_ge hge' hlt

/-! ### Chordless 4-cycle elimination for `|C₁ \ C₂| = 1` (all ranks `r ≥ 3`, all matroids) -/

omit [Fintype α] in
/-- For a basis `B`, `b ∉ B` with `b ∈ M.E`, and `x ∈ B`: if `insert b (B \ {x})` is NOT a
basis, then `x ∉ M.fundCircuit b B`. -/
lemma not_mem_fundCircuit_of_not_isBase {M : Matroid α} {B : Set α} {b x : α}
    (hB : M.IsBase B) (hbE : b ∈ M.E) (hbB : b ∉ B) (hxB : x ∈ B)
    (hnot : ¬ M.IsBase (insert b (B \ {x}))) :
    x ∉ M.fundCircuit b B := by
  intro hmem
  have hbcl : b ∈ M.closure B := by rw [hB.closure_eq]; exact hbE
  have hind : M.Indep (insert b B \ {x}) := (hB.indep.mem_fundCircuit_iff hbcl hbB).mp hmem
  have hne : b ≠ x := fun h => hbB (h ▸ hxB)
  have hbase := hB.exchange_isBase_of_indep' hxB hbB hind
  rw [← Set.insert_sdiff_singleton_comm hne] at hbase
  exact hnot hbase

omit [Fintype α] in
/-- For a basis `B`, `b ∉ B` with `b ∈ M.E`, and `x ∈ B`: if `insert b (B \ {x})` IS a
basis, then `x ∈ M.fundCircuit b B`. -/
lemma mem_fundCircuit_of_isBase {M : Matroid α} {B : Set α} {b x : α}
    (hB : M.IsBase B) (hbE : b ∈ M.E) (hbB : b ∉ B) (hxB : x ∈ B)
    (hbase : M.IsBase (insert b (B \ {x}))) :
    x ∈ M.fundCircuit b B := by
  have hbcl : b ∈ M.closure B := by rw [hB.closure_eq]; exact hbE
  have hne : b ≠ x := fun h => hbB (h ▸ hxB)
  rw [hB.indep.mem_fundCircuit_iff hbcl hbB, ← Set.insert_sdiff_singleton_comm hne]
  exact hbase.indep

omit [Fintype α] in
/-- If `insert u J` and `insert v J` are independent (with `u, v ∉ J`) and `u ∈ cl(insert v J)`,
then `cl(insert u J) = cl(insert v J)`. -/
lemma closure_insert_eq_of_mem_closure {M : Matroid α} {u v : α} {J : Set α}
    (hu : M.Indep (insert u J)) (hv : M.Indep (insert v J)) (huJ : u ∉ J) (_hvJ : v ∉ J)
    (hucl : u ∈ M.closure (insert v J)) : M.closure (insert u J) = M.closure (insert v J) := by
  have hsubE_u : insert u J ⊆ M.E := hu.subset_ground
  have hsubE_v : insert v J ⊆ M.E := hv.subset_ground
  have hsub1 : M.closure (insert u J) ⊆ M.closure (insert v J) := by
    apply M.closure_subset_closure_of_subset_closure
    intro x hx
    rcases hx with rfl | hxJ
    · exact hucl
    · exact M.subset_closure _ hsubE_v (Set.mem_insert_of_mem _ hxJ)
  have hvcl : v ∈ M.closure (insert u J) := by
    by_contra hnc
    have h_uv : u ∉ M.closure J :=
      ((hu.subset (Set.subset_insert _ _)).insert_indep_iff_of_notMem huJ).mp hu |>.2
    exact hnc (M.closure_exchange ⟨hucl, h_uv⟩).1
  have hsub2 : M.closure (insert v J) ⊆ M.closure (insert u J) := by
    apply M.closure_subset_closure_of_subset_closure
    intro x hx
    rcases hx with rfl | hxJ
    · exact hvcl
    · exact M.subset_closure _ hsubE_u (Set.mem_insert_of_mem _ hxJ)
  exact Set.Subset.antisymm hsub1 hsub2

omit [Fintype α] in
/-- Swapping `u` and `v` in a basis `insert u (J ∪ R)` preserves basisness whenever
`cl(insert u J) = cl(insert v J)`. -/
lemma isBase_insert_iff_of_closure_eq {M : Matroid α} {u v : α} {J R : Set α}
    (huJ : u ∉ J) (hvJ : v ∉ J) (huR : u ∉ R) (hvR : v ∉ R)
    (hu : M.Indep (insert u J)) (hv : M.Indep (insert v J))
    (hcl : M.closure (insert u J) = M.closure (insert v J)) :
    M.IsBase (insert u (J ∪ R)) ↔ M.IsBase (insert v (J ∪ R)) := by
  have h_aux : ∀ {p q : α}, p ∉ J → q ∉ J → p ∉ R → q ∉ R →
      M.Indep (insert q J) → M.closure (insert p J) = M.closure (insert q J) →
      M.IsBase (insert p (J ∪ R)) → M.IsBase (insert q (J ∪ R)) := by
    intro p q hpJ hqJ hpR hqR hq hpq hbp
    have hp_not_cl : p ∉ M.closure (J ∪ R) := by
      have hind_JR : M.Indep (J ∪ R) := hbp.indep.subset (Set.subset_insert _ _)
      exact (hind_JR.insert_indep_iff_of_notMem (by simp [hpJ, hpR])).mp hbp.indep |>.2
    have hq_not_cl : q ∉ M.closure (J ∪ R) := by
      intro hqcl
      have hsub : M.closure (insert q J) ⊆ M.closure (J ∪ R) := by
        apply M.closure_subset_closure_of_subset_closure
        intro x hx
        rcases hx with rfl | hxJ
        · exact hqcl
        · exact M.subset_closure _ (by
            intro y hy
            rcases hy with hyJ | hyR
            · exact hbp.subset_ground (Set.mem_insert_of_mem _ (Or.inl hyJ))
            · exact hbp.subset_ground (Set.mem_insert_of_mem _ (Or.inr hyR))) (Or.inl hxJ)
      have hp_in_cl_pJ : p ∈ M.closure (insert p J) :=
        M.subset_closure _ (by
          intro y hy
          rcases hy with rfl | hyJ
          · exact hbp.subset_ground (Set.mem_insert _ _)
          · exact hbp.subset_ground (Set.mem_insert_of_mem _ (Or.inl hyJ))) (Set.mem_insert _ _)
      exact hp_not_cl (hsub (hpq ▸ hp_in_cl_pJ))
    have hqE : q ∈ M.E := hq.subset_ground (Set.mem_insert _ _)
    have hind_q : M.Indep (insert q (J ∪ R)) :=
      ((hbp.indep.subset (Set.subset_insert _ _)).insert_indep_iff_of_notMem
        (by simp [hqJ, hqR])).mpr ⟨hqE, hq_not_cl⟩
    have hcl_q : M.closure (insert q (J ∪ R)) = M.E := by
      have h1 : insert p (J ∪ R) = insert p J ∪ R := Set.insert_union.symm
      have h2 : insert q (J ∪ R) = insert q J ∪ R := Set.insert_union.symm
      rw [h2, ← M.closure_closure_union_closure_eq_closure_union, ← hpq,
          M.closure_closure_union_closure_eq_closure_union, ← h1, hbp.closure_eq]
    exact hind_q.isBase_of_spanning ⟨hcl_q, hind_q.subset_ground⟩
  exact ⟨h_aux huJ hvJ huR hvR hv hcl, h_aux hvJ huJ hvR huR hu hcl.symm⟩

omit [Fintype α] in
/-- Single-matroid helper for the chordless 4-cycle case with `|C₁ \ C₂| = 1` (all ranks `r ≥ 3`,
all matroids including non-representable ones):
with `C₁ = insert d (insert a₁ (insert a₂ I))`, `C₂ = insert e (insert a₁ (insert a₂ I))`,
and `a₁ → b₁`, `a₂ → b₂`, no `a₂ → b₁`, no `a₁ → b₂` in `M`:
1. `insert d (insert b₁ (insert b₂ I))` is a basis.
2. `insert b₁ (insert a₁ (insert a₂ I))` is a basis iff `insert a₁ (insert b₁ (insert b₂ I))` is.
3. `insert b₂ (insert a₁ (insert a₂ I))` is a basis iff `insert a₂ (insert b₁ (insert b₂ I))` is.
4. `insert e (insert d (insert a₂ I))` is a basis iff `insert e (insert d (insert b₂ I))` is.
5. `insert e (insert d (insert a₁ I))` is a basis iff `insert e (insert d (insert b₁ I))` is.
6. Either `insert e (insert b₁ (insert b₂ I))` is a basis, OR
   `(insert e (insert d (insert a₂ I)) ∧ insert b₁ (insert a₁ (insert a₂ I)))` both are, OR
   `(insert e (insert d (insert a₁ I)) ∧ insert b₂ (insert a₁ (insert a₂ I)))` both are. -/
lemma chordless_4cycle_single_matroid {M : Matroid α} {I : Set α}
    {a₁ a₂ d e b₁ b₂ : α}
    (ha₁I : a₁ ∉ I) (ha₂I : a₂ ∉ I) (hdI : d ∉ I) (heI : e ∉ I) (hb₁I : b₁ ∉ I) (hb₂I : b₂ ∉ I)
    (ha₁a₂ : a₁ ≠ a₂) (ha₁d : a₁ ≠ d) (ha₁e : a₁ ≠ e) (ha₁b₁ : a₁ ≠ b₁) (ha₁b₂ : a₁ ≠ b₂)
    (ha₂d : a₂ ≠ d) (ha₂e : a₂ ≠ e) (ha₂b₁ : a₂ ≠ b₁) (ha₂b₂ : a₂ ≠ b₂)
    (hde : d ≠ e) (hdb₁ : d ≠ b₁) (hdb₂ : d ≠ b₂)
    (heb₁ : e ≠ b₁) (heb₂ : e ≠ b₂) (hb₁b₂ : b₁ ≠ b₂)
    (hC1 : M.IsBase (insert d (insert a₁ (insert a₂ I))))
    (hC2 : M.IsBase (insert e (insert a₁ (insert a₂ I))))
    (h14 : M.IsBase (insert b₁ (insert d (insert a₁ (insert a₂ I)) \ {a₁})))
    (hn24 : ¬ M.IsBase (insert b₁ (insert d (insert a₁ (insert a₂ I)) \ {a₂})))
    (h25 : M.IsBase (insert b₂ (insert d (insert a₁ (insert a₂ I)) \ {a₂})))
    (hn15 : ¬ M.IsBase (insert b₂ (insert d (insert a₁ (insert a₂ I)) \ {a₁}))) :
    M.IsBase (insert d (insert b₁ (insert b₂ I))) ∧
    (M.IsBase (insert b₁ (insert a₁ (insert a₂ I))) ↔
      M.IsBase (insert a₁ (insert b₁ (insert b₂ I)))) ∧
    (M.IsBase (insert b₂ (insert a₁ (insert a₂ I))) ↔
      M.IsBase (insert a₂ (insert b₁ (insert b₂ I)))) ∧
    (M.IsBase (insert e (insert d (insert a₂ I))) ↔
      M.IsBase (insert e (insert d (insert b₂ I)))) ∧
    (M.IsBase (insert e (insert d (insert a₁ I))) ↔
      M.IsBase (insert e (insert d (insert b₁ I)))) ∧
    (M.IsBase (insert e (insert b₁ (insert b₂ I))) ∨
      (M.IsBase (insert e (insert d (insert a₂ I))) ∧
        M.IsBase (insert b₁ (insert a₁ (insert a₂ I)))) ∨
      (M.IsBase (insert e (insert d (insert a₁ I))) ∧
        M.IsBase (insert b₂ (insert a₁ (insert a₂ I))))) := by
  let C₁ : Set α := insert d (insert a₁ (insert a₂ I))
  have hb₁E : b₁ ∈ M.E := h14.subset_ground (Set.mem_insert b₁ _)
  have hb₂E : b₂ ∈ M.E := h25.subset_ground (Set.mem_insert b₂ _)
  have heE : e ∈ M.E := hC2.subset_ground (Set.mem_insert e _)
  have hdE : d ∈ M.E := hC1.subset_ground (Set.mem_insert d _)
  have ha₁E : a₁ ∈ M.E := hC1.subset_ground (Set.mem_insert_of_mem d (Set.mem_insert a₁ _))
  have ha₂E : a₂ ∈ M.E := hC1.subset_ground (Set.mem_insert_of_mem d (Set.mem_insert_of_mem a₁ (Set.mem_insert a₂ _)))
  have hIE : I ⊆ M.E := fun x hx =>
    hC1.subset_ground (Set.mem_insert_of_mem d (Set.mem_insert_of_mem a₁ (Set.mem_insert_of_mem a₂ hx)))
  have hb₁C1 : b₁ ∉ C₁ := by simp [C₁, ha₁b₁.symm, ha₂b₁.symm, hdb₁.symm, hb₁I]
  have hb₂C1 : b₂ ∉ C₁ := by simp [C₁, ha₁b₂.symm, ha₂b₂.symm, hdb₂.symm, hb₂I]
  have heC1 : e ∉ C₁ := by simp [C₁, ha₁e.symm, ha₂e.symm, hde.symm, heI]
  have hcl_C1 : M.closure C₁ = M.E := hC1.closure_eq
  have hb₁_cl : b₁ ∈ M.closure C₁ := hcl_C1 ▸ hb₁E
  have hb₂_cl : b₂ ∈ M.closure C₁ := hcl_C1 ▸ hb₂E
  have he_cl : e ∈ M.closure C₁ := hcl_C1 ▸ heE
  have hK1_circ : M.IsCircuit (M.fundCircuit b₁ C₁) := hC1.indep.fundCircuit_isCircuit hb₁_cl hb₁C1
  have hK2_circ : M.IsCircuit (M.fundCircuit b₂ C₁) := hC1.indep.fundCircuit_isCircuit hb₂_cl hb₂C1
  have hKe_circ : M.IsCircuit (M.fundCircuit e C₁) := hC1.indep.fundCircuit_isCircuit he_cl heC1
  have ha₁_K1 : a₁ ∈ M.fundCircuit b₁ C₁ :=
    mem_fundCircuit_of_isBase hC1 hb₁E hb₁C1 (by simp [C₁]) h14
  have ha₂_nK1 : a₂ ∉ M.fundCircuit b₁ C₁ :=
    not_mem_fundCircuit_of_not_isBase hC1 hb₁E hb₁C1 (by simp [C₁]) hn24
  have ha₂_K2 : a₂ ∈ M.fundCircuit b₂ C₁ :=
    mem_fundCircuit_of_isBase hC1 hb₂E hb₂C1 (by simp [C₁]) h25
  have ha₁_nK2 : a₁ ∉ M.fundCircuit b₂ C₁ :=
    not_mem_fundCircuit_of_not_isBase hC1 hb₂E hb₂C1 (by simp [C₁]) hn15
  have hd_Ke : d ∈ M.fundCircuit e C₁ := by
    apply mem_fundCircuit_of_isBase hC1 heE heC1 (by simp)
    have heq : insert e (C₁ \ {d}) = insert e (insert a₁ (insert a₂ I)) := by
      ext x
      simp only [C₁, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
      constructor
      · rintro (rfl | ⟨rfl | rfl | rfl | hxI, hne⟩)
        · exact Or.inl rfl
        · exact absurd rfl hne
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr hxI))
      · rintro (rfl | rfl | rfl | hxI)
        · exact Or.inl rfl
        · exact Or.inr ⟨Or.inr (Or.inl rfl), ha₁d⟩
        · exact Or.inr ⟨Or.inr (Or.inr (Or.inl rfl)), ha₂d⟩
        · exact Or.inr ⟨Or.inr (Or.inr (Or.inr hxI)), fun h => hdI (h ▸ hxI)⟩
    rwa [heq]
  -- Useful set-equality rewrites for `C₁ \ {x}`
  have hC1_sd_a1 : C₁ \ {a₁} = insert d (insert a₂ I) := by
    ext x
    simp only [C₁, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨rfl | rfl | rfl | hxI, hne⟩
      · exact Or.inl rfl
      · exact absurd rfl hne
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr hxI)
    · rintro (rfl | rfl | hxI)
      · exact ⟨Or.inl rfl, ha₁d.symm⟩
      · exact ⟨Or.inr (Or.inr (Or.inl rfl)), ha₁a₂.symm⟩
      · exact ⟨Or.inr (Or.inr (Or.inr hxI)), fun h => ha₁I (h ▸ hxI)⟩
  have hC1_sd_a2 : C₁ \ {a₂} = insert d (insert a₁ I) := by
    ext x
    simp only [C₁, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨rfl | rfl | rfl | hxI, hne⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact absurd rfl hne
      · exact Or.inr (Or.inr hxI)
    · rintro (rfl | rfl | hxI)
      · exact ⟨Or.inl rfl, ha₂d.symm⟩
      · exact ⟨Or.inr (Or.inl rfl), ha₁a₂⟩
      · exact ⟨Or.inr (Or.inr (Or.inr hxI)), fun h => ha₂I (h ▸ hxI)⟩
  have hC1_sd_d : C₁ \ {d} = insert a₁ (insert a₂ I) := by
    ext x
    simp only [C₁, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨rfl | rfl | rfl | hxI, hne⟩
      · exact absurd rfl hne
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr hxI)
    · rintro (rfl | rfl | hxI)
      · exact ⟨Or.inr (Or.inl rfl), ha₁d⟩
      · exact ⟨Or.inr (Or.inr (Or.inl rfl)), ha₂d⟩
      · exact ⟨Or.inr (Or.inr (Or.inr hxI)), fun h => hdI (h ▸ hxI)⟩
  -- Characterization of `x`, `y`, `a`, `b` via `fundCircuit`:
  have hx_iff_K : M.IsBase (insert b₁ (insert a₁ (insert a₂ I))) ↔ d ∈ M.fundCircuit b₁ C₁ := by
    rw [← hC1_sd_d]
    constructor
    · exact mem_fundCircuit_of_isBase hC1 hb₁E hb₁C1 (by simp [C₁])
    · intro hd_in
      have hind := (hC1.indep.mem_fundCircuit_iff hb₁_cl hb₁C1).mp hd_in
      have hb := hC1.exchange_isBase_of_indep' (by simp) hb₁C1 hind
      rwa [← Set.insert_sdiff_singleton_comm hdb₁.symm] at hb
  have hy_iff_K : M.IsBase (insert b₂ (insert a₁ (insert a₂ I))) ↔ d ∈ M.fundCircuit b₂ C₁ := by
    rw [← hC1_sd_d]
    constructor
    · exact mem_fundCircuit_of_isBase hC1 hb₂E hb₂C1 (by simp [C₁])
    · intro hd_in
      have hind := (hC1.indep.mem_fundCircuit_iff hb₂_cl hb₂C1).mp hd_in
      have hb := hC1.exchange_isBase_of_indep' (by simp) hb₂C1 hind
      rwa [← Set.insert_sdiff_singleton_comm hdb₂.symm] at hb
  have ha_iff_K : M.IsBase (insert e (insert d (insert a₂ I))) ↔ a₁ ∈ M.fundCircuit e C₁ := by
    rw [← hC1_sd_a1]
    constructor
    · exact mem_fundCircuit_of_isBase hC1 heE heC1 (by simp [C₁])
    · intro ha1_in
      have hind := (hC1.indep.mem_fundCircuit_iff he_cl heC1).mp ha1_in
      have hb := hC1.exchange_isBase_of_indep' (by simp) heC1 hind
      rwa [← Set.insert_sdiff_singleton_comm ha₁e.symm] at hb
  have hb_iff_K : M.IsBase (insert e (insert d (insert a₁ I))) ↔ a₂ ∈ M.fundCircuit e C₁ := by
    rw [← hC1_sd_a2]
    constructor
    · exact mem_fundCircuit_of_isBase hC1 heE heC1 (by simp [C₁])
    · intro ha2_in
      have hind := (hC1.indep.mem_fundCircuit_iff he_cl heC1).mp ha2_in
      have hb := hC1.exchange_isBase_of_indep' (by simp) heC1 hind
      rwa [← Set.insert_sdiff_singleton_comm ha₂e.symm] at hb
  -- Helper: `b₁ ∈ cl(insert a₁ (insert d I))` and `a₁ ∈ cl(insert b₁ (insert d I))`
  have hK1_sub : M.fundCircuit b₁ C₁ ⊆ insert b₁ (insert a₁ (insert d I)) := by
    intro x hx
    rcases M.fundCircuit_subset_insert b₁ C₁ hx with rfl | hxC1
    · exact Set.mem_insert _ _
    · rcases hxC1 with rfl | rfl | rfl | hxI
      · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
      · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
      · exact absurd hx ha₂_nK1
      · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hxI))
  have hK2_sub : M.fundCircuit b₂ C₁ ⊆ insert b₂ (insert a₂ (insert d I)) := by
    intro x hx
    rcases M.fundCircuit_subset_insert b₂ C₁ hx with rfl | hxC1
    · exact Set.mem_insert _ _
    · rcases hxC1 with rfl | rfl | rfl | hxI
      · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
      · exact absurd hx ha₁_nK2
      · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
      · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hxI))
  -- Helper: `a₁ ∈ cl(insert b₁ (insert d I))` and `a₂ ∈ cl(insert b₂ (insert d I))`
  have ha₁_cl_b1d : a₁ ∈ M.closure (insert b₁ (insert d I)) := by
    have hmem := hK1_circ.mem_closure_sdiff_singleton_of_mem ha₁_K1
    refine M.closure_subset_closure (fun x hx => ?_) hmem
    rcases hx with ⟨hxK, hxne⟩
    have hxsub := hK1_sub hxK
    simp only [Set.mem_insert_iff] at hxsub ⊢
    rcases hxsub with rfl | rfl | rfl | hxI
    · exact Or.inl rfl
    · exact absurd rfl hxne
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr hxI)
  have ha₂_cl_b2d : a₂ ∈ M.closure (insert b₂ (insert d I)) := by
    have hmem := hK2_circ.mem_closure_sdiff_singleton_of_mem ha₂_K2
    refine M.closure_subset_closure (fun x hx => ?_) hmem
    rcases hx with ⟨hxK, hxne⟩
    have hxsub := hK2_sub hxK
    simp only [Set.mem_insert_iff] at hxsub ⊢
    rcases hxsub with rfl | rfl | rfl | hxI
    · exact Or.inl rfl
    · exact absurd rfl hxne
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr hxI)
  -- Part 1: `insert d (insert b₁ (insert b₂ I))` is ALWAYS a basis!
  have h_d_b1_b2 : M.IsBase (insert d (insert b₁ (insert b₂ I))) := by
    have hspan : C₁ ⊆ M.closure (insert d (insert b₁ (insert b₂ I))) := by
      intro x hx
      have hsubE : insert d (insert b₁ (insert b₂ I)) ⊆ M.E := by
        intro y hy
        rcases hy with rfl | rfl | rfl | hyI
        · exact hdE
        · exact hb₁E
        · exact hb₂E
        · exact hIE hyI
      rcases hx with rfl | rfl | rfl | hxI
      · exact M.subset_closure _ hsubE (Set.mem_insert _ _)
      · have hsub1 : insert b₁ (insert d I) ⊆ insert d (insert b₁ (insert b₂ I)) := by
          intro y hy
          rcases hy with rfl | rfl | hyI
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr (Or.inr hyI))
        exact M.closure_subset_closure hsub1 ha₁_cl_b1d
      · have hsub2 : insert b₂ (insert d I) ⊆ insert d (insert b₁ (insert b₂ I)) := by
          intro y hy
          rcases hy with rfl | rfl | hyI
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inl rfl
          · exact Or.inr (Or.inr (Or.inr hyI))
        exact M.closure_subset_closure hsub2 ha₂_cl_b2d
      · exact M.subset_closure _ hsubE (Or.inr (Or.inr (Or.inr hxI)))
    have hcl_eq : M.closure (insert d (insert b₁ (insert b₂ I))) = M.E := by
      refine Set.Subset.antisymm (M.closure_subset_ground _) ?_
      rw [← hcl_C1]
      exact M.closure_closure (insert d (insert b₁ (insert b₂ I))) ▸ M.closure_subset_closure hspan
    -- Exchange `a₁ → b₁`, then `a₂ → b₂` using `h_d_b1_b2` spanning `M.E`:
    have hb1_set : M.IsBase (insert b₁ (insert d (insert a₂ I))) := by rwa [hC1_sd_a1] at h14
    have h25_ind : M.Indep (insert b₂ (insert d (insert b₁ I))) := by
      by_contra hnot
      have hb2_cl' : b₂ ∈ M.closure (insert d (insert b₁ I)) := by
        have hind_db1 : M.Indep (insert d (insert b₁ I)) := by
          have : insert d (insert b₁ I) ⊆ insert b₁ (insert d (insert a₂ I)) := by
            intro y hy
            rcases hy with rfl | rfl | hyI
            · exact Or.inr (Or.inl rfl)
            · exact Or.inl rfl
            · exact Or.inr (Or.inr (Or.inr hyI))
          exact hb1_set.indep.subset this
        have hnot_ind : ¬ M.Indep (insert b₂ (insert d (insert b₁ I))) := hnot
        have hmem_iff := hind_db1.insert_indep_iff_of_notMem (e := b₂) (by simp [hdb₂.symm, hb₁b₂.symm, hb₂I])
        by_contra hnc
        exact hnot_ind (hmem_iff.mpr ⟨hb₂E, hnc⟩)
      have hb2_cl_sub : b₂ ∈ M.closure (insert d (insert a₁ I)) := by
        have hb1_cl_da1 : b₁ ∈ M.closure (insert d (insert a₁ I)) := by
          have hmem := hK1_circ.mem_closure_sdiff_singleton_of_mem (M.mem_fundCircuit b₁ C₁)
          refine M.closure_subset_closure (fun y hy => ?_) hmem
          rcases hy with ⟨hyK, hyne⟩
          have hysub := hK1_sub hyK
          simp only [Set.mem_insert_iff] at hysub ⊢
          rcases hysub with rfl | rfl | rfl | hyI
          · exact absurd rfl hyne
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr hyI)
        refine M.closure_subset_closure_of_subset_closure (fun y hy => ?_) hb2_cl'
        rcases hy with rfl | rfl | hyI
        · exact M.subset_closure _ (by intro z hz; rcases hz with rfl | rfl | hzI; exact hdE; exact ha₁E; exact hIE hzI) (Set.mem_insert _ _)
        · exact hb1_cl_da1
        · exact M.subset_closure _ (by intro z hz; rcases hz with rfl | rfl | hzI; exact hdE; exact ha₁E; exact hIE hzI) (by simp [hyI])
      have h25' : M.Indep (insert b₂ (insert d (insert a₁ I))) := by
        rw [hC1_sd_a2] at h25; exact h25.indep
      have hind_da1 : M.Indep (insert d (insert a₁ I)) :=
        h25'.subset (Set.subset_insert _ _)
      exact ((hind_da1.insert_indep_iff_of_notMem (by simp [hdb₂.symm, ha₁b₂.symm, hb₂I])).mp h25').2 hb2_cl_sub
    have h25_eq : insert d (insert b₁ (insert b₂ I)) = insert b₂ (insert d (insert b₁ I)) := by
      rw [Set.insert_comm b₁ b₂ I, Set.insert_comm d b₂ (insert b₁ I)]
    have hsubE : insert d (insert b₁ (insert b₂ I)) ⊆ M.E := by
      intro y hy
      rcases hy with rfl | rfl | rfl | hyI
      · exact hdE
      · exact hb₁E
      · exact hb₂E
      · exact hIE hyI
    exact (h25_eq ▸ h25_ind).isBase_of_spanning ⟨hcl_eq, hsubE⟩
  have hcl_pair_sym : ∀ {u v : α} {J : Set α},
      M.Indep (insert u J) → M.Indep (insert v J) → u ∉ J → v ∉ J →
      u ∈ M.closure (insert v J) → M.closure (insert u J) = M.closure (insert v J) :=
    fun hu hv huJ hvJ hucl => closure_insert_eq_of_mem_closure hu hv huJ hvJ hucl
  have hbase_iff_of_cl_eq : ∀ {u v : α} {J R : Set α},
      u ∉ J → v ∉ J → u ∉ R → v ∉ R → Disjoint J R →
      M.Indep (insert u J) → M.Indep (insert v J) →
      M.closure (insert u J) = M.closure (insert v J) →
      (M.IsBase (insert u (J ∪ R)) ↔ M.IsBase (insert v (J ∪ R))) :=
    fun huJ hvJ huR hvR _ hu hv hcl =>
      isBase_insert_iff_of_closure_eq huJ hvJ huR hvR hu hv hcl
  -- Now prove parts 2, 3, 4, 5, 6 cleanly by case splitting on `d ∈ K₁`, `d ∈ K₂`, `a₁ ∈ Ke`, `a₂ ∈ Ke`!
  have hsubE_a1_I : insert a₁ I ⊆ M.E := by
    intro y hy; rcases hy with rfl | hyI; exact ha₁E; exact hIE hyI
  have hsubE_a2_I : insert a₂ I ⊆ M.E := by
    intro y hy; rcases hy with rfl | hyI; exact ha₂E; exact hIE hyI
  have hsubE_d_I : insert d I ⊆ M.E := by
    intro y hy; rcases hy with rfl | hyI; exact hdE; exact hIE hyI
  have hsubE_b1_I : insert b₁ I ⊆ M.E := by
    intro y hy; rcases hy with rfl | hyI; exact hb₁E; exact hIE hyI
  have hsubE_b2_I : insert b₂ I ⊆ M.E := by
    intro y hy; rcases hy with rfl | hyI; exact hb₂E; exact hIE hyI
  have hsubE_e_I : insert e I ⊆ M.E := by
    intro y hy; rcases hy with rfl | hyI; exact heE; exact hIE hyI
  have hind_a1_I : M.Indep (insert a₁ I) := hC1.indep.subset (by intro y hy; simp only [Set.mem_insert_iff] at hy ⊢; rcases hy with rfl | h <;> simp [*])
  have hind_a2_I : M.Indep (insert a₂ I) := hC1.indep.subset (by intro y hy; simp only [Set.mem_insert_iff] at hy ⊢; rcases hy with rfl | h <;> simp [*])
  have hind_d_I : M.Indep (insert d I) := hC1.indep.subset (by intro y hy; simp only [Set.mem_insert_iff] at hy ⊢; rcases hy with rfl | h <;> simp [*])
  have hind_b1_I : M.Indep (insert b₁ I) := h_d_b1_b2.indep.subset (by intro y hy; simp only [Set.mem_insert_iff] at hy ⊢; rcases hy with rfl | h <;> simp [*])
  have hind_b2_I : M.Indep (insert b₂ I) := h_d_b1_b2.indep.subset (by intro y hy; simp only [Set.mem_insert_iff] at hy ⊢; rcases hy with rfl | h <;> simp [*])
  have hind_e_I : M.Indep (insert e I) := hC2.indep.subset (by intro y hy; simp only [Set.mem_insert_iff] at hy ⊢; rcases hy with rfl | h <;> simp [*])
  have hcl_b1_a1 : d ∉ M.fundCircuit b₁ C₁ → M.closure (insert b₁ I) = M.closure (insert a₁ I) := by
    intro hd_n
    apply hcl_pair_sym hind_b1_I hind_a1_I hb₁I ha₁I
    have hmem := hK1_circ.mem_closure_sdiff_singleton_of_mem (M.mem_fundCircuit b₁ C₁)
    refine M.closure_subset_closure (fun y hy => ?_) hmem
    rcases hy with ⟨hyK, hyne⟩
    have hysub := hK1_sub hyK
    simp only [Set.mem_insert_iff] at hysub ⊢
    rcases hysub with rfl | rfl | rfl | hyI
    · exact absurd rfl hyne
    · exact Or.inl rfl
    · exact absurd hyK hd_n
    · exact Or.inr hyI
  have hcl_b2_a2 : d ∉ M.fundCircuit b₂ C₁ → M.closure (insert b₂ I) = M.closure (insert a₂ I) := by
    intro hd_n
    apply hcl_pair_sym hind_b2_I hind_a2_I hb₂I ha₂I
    have hmem := hK2_circ.mem_closure_sdiff_singleton_of_mem (M.mem_fundCircuit b₂ C₁)
    refine M.closure_subset_closure (fun y hy => ?_) hmem
    rcases hy with ⟨hyK, hyne⟩
    have hysub := hK2_sub hyK
    simp only [Set.mem_insert_iff] at hysub ⊢
    rcases hysub with rfl | rfl | rfl | hyI
    · exact absurd rfl hyne
    · exact Or.inl rfl
    · exact absurd hyK hd_n
    · exact Or.inr hyI
  have hcl_e_d : a₁ ∉ M.fundCircuit e C₁ → a₂ ∉ M.fundCircuit e C₁ →
      M.closure (insert e I) = M.closure (insert d I) := by
    intro hna1 hna2
    apply hcl_pair_sym hind_e_I hind_d_I heI hdI
    have hmem := hKe_circ.mem_closure_sdiff_singleton_of_mem (M.mem_fundCircuit e C₁)
    refine M.closure_subset_closure (fun y hy => ?_) hmem
    rcases hy with ⟨hyK, hyne⟩
    rcases M.fundCircuit_subset_insert e C₁ hyK with rfl | hyC1
    · exact absurd rfl hyne
    · rcases hyC1 with rfl | rfl | rfl | hyI
      · exact Set.mem_insert _ _
      · exact absurd hyK hna1
      · exact absurd hyK hna2
      · exact Set.mem_insert_of_mem _ hyI
  -- Part 2: `insert b₁ (insert a₁ (insert a₂ I)) ↔ insert a₁ (insert b₁ (insert b₂ I))`
  have h_x_iff : M.IsBase (insert b₁ (insert a₁ (insert a₂ I))) ↔
      M.IsBase (insert a₁ (insert b₁ (insert b₂ I))) := by
    rw [hx_iff_K]
    constructor
    · intro hd_in
      -- `insert b₁ (insert a₁ (insert a₂ I))` is a basis, and `b₂` replaces `a₂` mod `{d, I}`,
      -- so `d ∈ cl(insert b₁ (insert a₁ I))` implies `a₂` and `b₂` cannot block `a₁, b₁, b₂, I`.
      -- Direct: `insert a₁ (insert b₁ (insert b₂ I))` is a basis iff `b₂ ∉ cl(insert a₁ (insert b₁ I))`.
      -- Since `hd_in`, `cl(insert b₁ (insert a₁ I)) = cl(insert a₁ (insert d I))`!
      have hcl_b1_a1_eq : M.closure (insert b₁ (insert a₁ I)) = M.closure (insert a₁ (insert d I)) := by
        have hd_cl_b1a1 : d ∈ M.closure (insert b₁ (insert a₁ I)) := by
          have hmem := hK1_circ.mem_closure_sdiff_singleton_of_mem hd_in
          refine M.closure_subset_closure (fun y hy => ?_) hmem
          rcases hy with ⟨hyK, hyne⟩
          have hysub := hK1_sub hyK
          simp only [Set.mem_insert_iff] at hysub ⊢
          rcases hysub with rfl | rfl | rfl | hyI
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact absurd rfl hyne
          · exact Or.inr (Or.inr hyI)
        have hb1_cl_a1d : b₁ ∈ M.closure (insert a₁ (insert d I)) := by
          have hmem := hK1_circ.mem_closure_sdiff_singleton_of_mem (M.mem_fundCircuit b₁ C₁)
          refine M.closure_subset_closure (fun y hy => ?_) hmem
          rcases hy with ⟨hyK, hyne⟩
          have hysub := hK1_sub hyK
          simp only [Set.mem_insert_iff] at hysub ⊢
          rcases hysub with rfl | rfl | rfl | hyI
          · exact absurd rfl hyne
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr hyI)
        have hind_b1a1 : M.Indep (insert b₁ (insert a₁ I)) := by
          have hb_x : M.IsBase (insert b₁ (insert a₁ (insert a₂ I))) := hx_iff_K.mpr hd_in
          exact hb_x.indep.subset (by intro y hy; simp only [Set.mem_insert_iff] at hy ⊢; rcases hy with rfl | rfl | h <;> simp [*])
        have hind_a1d : M.Indep (insert d (insert a₁ I)) :=
          hC1.indep.subset (by intro y hy; simp only [Set.mem_insert_iff] at hy ⊢; rcases hy with rfl | rfl | h <;> simp [*])
        rw [Set.insert_comm a₁ d I]
        exact hcl_pair_sym hind_b1a1 hind_a1d (by simp [ha₁b₁.symm, hb₁I]) (by simp [ha₁d.symm, hdI]) (by rwa [Set.insert_comm])
      have h25' : M.IsBase (insert b₂ (insert d (insert a₁ I))) := by rwa [hC1_sd_a2] at h25
      have heq_set : insert a₁ (insert b₁ (insert b₂ I)) = insert b₂ (insert b₁ (insert a₁ I)) := by
        ext y; simp only [Set.mem_insert_iff]; exact eq_iff_iff.mp (by ac_rfl)
      rw [heq_set]
      have hcl_pair := hbase_iff_of_cl_eq (u := d) (v := b₁) (J := insert a₁ I) (R := {b₂})
        (by simp [ha₁d.symm, hdI]) (by simp [ha₁b₁.symm, hb₁I])
        (by simp [hdb₂]) (by simp [hb₁b₂])
        (by rw [Set.disjoint_singleton_right]; simp [ha₁b₂.symm, hb₂I])
        (by rw [Set.insert_comm]; exact hC1.indep.subset (by intro y hy; simp only [Set.mem_insert_iff] at hy ⊢; rcases hy with rfl | rfl | h <;> simp [*]))
        (by
          have hb_x : M.IsBase (insert b₁ (insert a₁ (insert a₂ I))) := hx_iff_K.mpr hd_in
          exact hb_x.indep.subset (by intro y hy; simp only [Set.mem_insert_iff] at hy ⊢; rcases hy with rfl | rfl | h <;> simp [*]))
        (by rw [Set.insert_comm d a₁ I]; exact hcl_b1_a1_eq.symm)
      have h_lhs : insert d (insert a₁ I ∪ {b₂}) = insert b₂ (insert d (insert a₁ I)) := by
        ext y; simp only [Set.mem_insert_iff, Set.mem_union, Set.mem_singleton_iff]; exact eq_iff_iff.mp (by ac_rfl)
      have h_rhs : insert b₁ (insert a₁ I ∪ {b₂}) = insert b₂ (insert b₁ (insert a₁ I)) := by
        ext y; simp only [Set.mem_insert_iff, Set.mem_union, Set.mem_singleton_iff]; exact eq_iff_iff.mp (by ac_rfl)
      rw [h_lhs, h_rhs] at hcl_pair
      exact hcl_pair.mp h25'
    · intro h145
      by_contra hd_n
      have hcl := hcl_b1_a1 hd_n
      have h_dep : ¬ M.Indep (insert a₁ (insert b₁ (insert b₂ I))) := by
        intro hind
        have hind_a1b1 : M.Indep (insert b₁ (insert a₁ I)) :=
          hind.subset (by intro y hy; simp only [Set.mem_insert_iff] at hy ⊢; rcases hy with rfl | rfl | h <;> simp [*])
        have hb1_cl : b₁ ∈ M.closure (insert a₁ I) := by
          rw [← hcl]; exact M.subset_closure _ hsubE_b1_I (Set.mem_insert _ _)
        exact ((hind_a1_I.insert_indep_iff_of_notMem (by simp [ha₁b₁.symm, hb₁I])).mp hind_a1b1).2 hb1_cl
      exact h_dep h145.indep
  -- Part 3: symmetric twin of Part 2
  have h_y_iff : M.IsBase (insert b₂ (insert a₁ (insert a₂ I))) ↔
      M.IsBase (insert a₂ (insert b₁ (insert b₂ I))) := by
    rw [hy_iff_K]
    constructor
    · intro hd_in
      have hcl_b2_a2_eq : M.closure (insert b₂ (insert a₂ I)) = M.closure (insert a₂ (insert d I)) := by
        have hb2_cl_a2d : b₂ ∈ M.closure (insert a₂ (insert d I)) := by
          have hmem := hK2_circ.mem_closure_sdiff_singleton_of_mem (M.mem_fundCircuit b₂ C₁)
          refine M.closure_subset_closure (fun y hy => ?_) hmem
          rcases hy with ⟨hyK, hyne⟩
          have hysub := hK2_sub hyK
          simp only [Set.mem_insert_iff] at hysub ⊢
          rcases hysub with rfl | rfl | rfl | hyI
          · exact absurd rfl hyne
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr hyI)
        have hind_b2a2 : M.Indep (insert b₂ (insert a₂ I)) := by
          have hb_y : M.IsBase (insert b₂ (insert a₁ (insert a₂ I))) := hy_iff_K.mpr hd_in
          exact hb_y.indep.subset (by intro y hy; simp only [Set.mem_insert_iff] at hy ⊢; rcases hy with rfl | rfl | h <;> simp [*])
        have hind_a2d : M.Indep (insert d (insert a₂ I)) :=
          hC1.indep.subset (by intro y hy; simp only [Set.mem_insert_iff] at hy ⊢; rcases hy with rfl | rfl | h <;> simp [*])
        rw [Set.insert_comm a₂ d I]
        exact hcl_pair_sym hind_b2a2 hind_a2d (by simp [ha₂b₂.symm, hb₂I]) (by simp [ha₂d.symm, hdI]) (by rwa [Set.insert_comm])
      have h14' : M.IsBase (insert b₁ (insert d (insert a₂ I))) := by rwa [hC1_sd_a1] at h14
      have heq_set : insert a₂ (insert b₁ (insert b₂ I)) = insert b₁ (insert b₂ (insert a₂ I)) := by
        ext y; simp only [Set.mem_insert_iff]; exact eq_iff_iff.mp (by ac_rfl)
      rw [heq_set]
      have hcl_pair := hbase_iff_of_cl_eq (u := d) (v := b₂) (J := insert a₂ I) (R := {b₁})
        (by simp [ha₂d.symm, hdI]) (by simp [ha₂b₂.symm, hb₂I])
        (by simp [hdb₁]) (by simp [hb₁b₂.symm])
        (by rw [Set.disjoint_singleton_right]; simp [ha₂b₁.symm, hb₁I])
        (by rw [Set.insert_comm]; exact hC1.indep.subset (by intro y hy; simp only [Set.mem_insert_iff] at hy ⊢; rcases hy with rfl | rfl | h <;> simp [*]))
        (by
          have hb_y : M.IsBase (insert b₂ (insert a₁ (insert a₂ I))) := hy_iff_K.mpr hd_in
          exact hb_y.indep.subset (by intro y hy; simp only [Set.mem_insert_iff] at hy ⊢; rcases hy with rfl | rfl | h <;> simp [*]))
        (by rw [Set.insert_comm d a₂ I]; exact hcl_b2_a2_eq.symm)
      have h_lhs : insert d (insert a₂ I ∪ {b₁}) = insert b₁ (insert d (insert a₂ I)) := by
        ext y; simp only [Set.mem_insert_iff, Set.mem_union, Set.mem_singleton_iff]; exact eq_iff_iff.mp (by ac_rfl)
      have h_rhs : insert b₂ (insert a₂ I ∪ {b₁}) = insert b₁ (insert b₂ (insert a₂ I)) := by
        ext y; simp only [Set.mem_insert_iff, Set.mem_union, Set.mem_singleton_iff]; exact eq_iff_iff.mp (by ac_rfl)
      rw [h_lhs, h_rhs] at hcl_pair
      exact hcl_pair.mp h14'
    · intro h245
      by_contra hd_n
      have hcl := hcl_b2_a2 hd_n
      have h_dep : ¬ M.Indep (insert a₂ (insert b₁ (insert b₂ I))) := by
        intro hind
        have hind_a2b2 : M.Indep (insert b₂ (insert a₂ I)) :=
          hind.subset (by intro y hy; simp only [Set.mem_insert_iff] at hy ⊢; rcases hy with rfl | rfl | h <;> simp [*])
        have hb2_cl : b₂ ∈ M.closure (insert a₂ I) := by
          rw [← hcl]; exact M.subset_closure _ hsubE_b2_I (Set.mem_insert _ _)
        exact ((hind_a2_I.insert_indep_iff_of_notMem (by simp [ha₂b₂.symm, hb₂I])).mp hind_a2b2).2 hb2_cl
      exact h_dep h245.indep
  -- Part 4: `insert e (insert d (insert a₂ I)) ↔ insert e (insert d (insert b₂ I))`
  have h_a_iff : M.IsBase (insert e (insert d (insert a₂ I))) ↔
      M.IsBase (insert e (insert d (insert b₂ I))) := by
    have hcl_a2_b2_d : M.closure (insert a₂ (insert d I)) = M.closure (insert b₂ (insert d I)) := by
      have hb2_cl_a2d : b₂ ∈ M.closure (insert a₂ (insert d I)) := by
        have hmem := hK2_circ.mem_closure_sdiff_singleton_of_mem (M.mem_fundCircuit b₂ C₁)
        refine M.closure_subset_closure (fun y hy => ?_) hmem
        rcases hy with ⟨hyK, hyne⟩
        have hysub := hK2_sub hyK
        simp only [Set.mem_insert_iff] at hysub ⊢
        rcases hysub with rfl | rfl | rfl | hyI
        · exact absurd rfl hyne
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr hyI)
      have hind_b2d : M.Indep (insert b₂ (insert d I)) :=
        h_d_b1_b2.indep.subset (by intro y hy; simp only [Set.mem_insert_iff] at hy ⊢; rcases hy with rfl | rfl | h <;> simp [*])
      have hind_a2d : M.Indep (insert a₂ (insert d I)) :=
        hC1.indep.subset (by intro y hy; simp only [Set.mem_insert_iff] at hy ⊢; rcases hy with rfl | rfl | h <;> simp [*])
      exact (hcl_pair_sym hind_b2d hind_a2d (by simp [hdb₂.symm, hb₂I]) (by simp [ha₂d, ha₂I]) hb2_cl_a2d).symm
    have hpair := hbase_iff_of_cl_eq (u := a₂) (v := b₂) (J := insert d I) (R := {e})
      (by simp [ha₂d, ha₂I]) (by simp [hdb₂.symm, hb₂I])
      (by simp [ha₂e]) (by simp [heb₂.symm])
      (by rw [Set.disjoint_singleton_right]; simp [hde.symm, heI])
      (hC1.indep.subset (by intro y hy; simp only [Set.mem_insert_iff] at hy ⊢; rcases hy with rfl | rfl | h <;> simp [*]))
      (h_d_b1_b2.indep.subset (by intro y hy; simp only [Set.mem_insert_iff] at hy ⊢; rcases hy with rfl | rfl | h <;> simp [*]))
      hcl_a2_b2_d
    have hl : insert a₂ (insert d I ∪ {e}) = insert e (insert d (insert a₂ I)) := by
      ext y; simp only [Set.mem_insert_iff, Set.mem_union, Set.mem_singleton_iff]; exact eq_iff_iff.mp (by ac_rfl)
    have hr : insert b₂ (insert d I ∪ {e}) = insert e (insert d (insert b₂ I)) := by
      ext y; simp only [Set.mem_insert_iff, Set.mem_union, Set.mem_singleton_iff]; exact eq_iff_iff.mp (by ac_rfl)
    rwa [hl, hr] at hpair
  -- Part 5: `insert e (insert d (insert a₁ I)) ↔ insert e (insert d (insert b₁ I))`
  have h_b_iff : M.IsBase (insert e (insert d (insert a₁ I))) ↔
      M.IsBase (insert e (insert d (insert b₁ I))) := by
    have hcl_a1_b1_d : M.closure (insert a₁ (insert d I)) = M.closure (insert b₁ (insert d I)) := by
      have hb1_cl_a1d : b₁ ∈ M.closure (insert a₁ (insert d I)) := by
        have hmem := hK1_circ.mem_closure_sdiff_singleton_of_mem (M.mem_fundCircuit b₁ C₁)
        refine M.closure_subset_closure (fun y hy => ?_) hmem
        rcases hy with ⟨hyK, hyne⟩
        have hysub := hK1_sub hyK
        simp only [Set.mem_insert_iff] at hysub ⊢
        rcases hysub with rfl | rfl | rfl | hyI
        · exact absurd rfl hyne
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr hyI)
      have hind_b1d : M.Indep (insert b₁ (insert d I)) :=
        h_d_b1_b2.indep.subset (by intro y hy; simp only [Set.mem_insert_iff] at hy ⊢; rcases hy with rfl | rfl | h <;> simp [*])
      have hind_a1d : M.Indep (insert a₁ (insert d I)) :=
        hC1.indep.subset (by intro y hy; simp only [Set.mem_insert_iff] at hy ⊢; rcases hy with rfl | rfl | h <;> simp [*])
      exact (hcl_pair_sym hind_b1d hind_a1d (by simp [hdb₁.symm, hb₁I]) (by simp [ha₁d, ha₁I]) hb1_cl_a1d).symm
    have hpair := hbase_iff_of_cl_eq (u := a₁) (v := b₁) (J := insert d I) (R := {e})
      (by simp [ha₁d, ha₁I]) (by simp [hdb₁.symm, hb₁I])
      (by simp [ha₁e]) (by simp [heb₁.symm])
      (by rw [Set.disjoint_singleton_right]; simp [hde.symm, heI])
      (hC1.indep.subset (by intro y hy; simp only [Set.mem_insert_iff] at hy ⊢; rcases hy with rfl | rfl | h <;> simp [*]))
      (h_d_b1_b2.indep.subset (by intro y hy; simp only [Set.mem_insert_iff] at hy ⊢; rcases hy with rfl | rfl | h <;> simp [*]))
      hcl_a1_b1_d
    have hl : insert a₁ (insert d I ∪ {e}) = insert e (insert d (insert a₁ I)) := by
      ext y; simp only [Set.mem_insert_iff, Set.mem_union, Set.mem_singleton_iff]; exact eq_iff_iff.mp (by ac_rfl)
    have hr : insert b₁ (insert d I ∪ {e}) = insert e (insert d (insert b₁ I)) := by
      ext y; simp only [Set.mem_insert_iff, Set.mem_union, Set.mem_singleton_iff]; exact eq_iff_iff.mp (by ac_rfl)
    rwa [hl, hr] at hpair
  -- Part 6: if neither `(a₁ ∧ x₁)` nor `(b₁ ∧ y₁)`, then `insert e (insert b₁ (insert b₂ I))` is a basis!
  have h_or : M.IsBase (insert e (insert b₁ (insert b₂ I))) ∨
      (M.IsBase (insert e (insert d (insert a₂ I))) ∧
        M.IsBase (insert b₁ (insert a₁ (insert a₂ I)))) ∨
      (M.IsBase (insert e (insert d (insert a₁ I))) ∧
        M.IsBase (insert b₂ (insert a₁ (insert a₂ I)))) := by
    by_cases hax : M.IsBase (insert e (insert d (insert a₂ I))) ∧
        M.IsBase (insert b₁ (insert a₁ (insert a₂ I)))
    · exact Or.inr (Or.inl hax)
    by_cases hby : M.IsBase (insert e (insert d (insert a₁ I))) ∧
        M.IsBase (insert b₂ (insert a₁ (insert a₂ I)))
    · exact Or.inr (Or.inr hby)
    left
    rw [ha_iff_K, hx_iff_K] at hax
    rw [hb_iff_K, hy_iff_K] at hby
    -- Case split on `d ∈ K₁` and `d ∈ K₂`:
    by_cases hd1 : d ∈ M.fundCircuit b₁ C₁
    · have hna1 : a₁ ∉ M.fundCircuit e C₁ := fun h => hax ⟨h, hd1⟩
      by_cases hd2 : d ∈ M.fundCircuit b₂ C₁
      · have hna2 : a₂ ∉ M.fundCircuit e C₁ := fun h => hby ⟨h, hd2⟩
        have hcl_ed := hcl_e_d hna1 hna2
        have hpair := hbase_iff_of_cl_eq (u := d) (v := e) (J := I) (R := {b₁, b₂})
          hdI heI (by simp [hdb₁, hdb₂]) (by simp [heb₁, heb₂])
          (by rw [Set.disjoint_insert_right, Set.disjoint_singleton_right]; exact ⟨hb₁I, hb₂I⟩)
          hind_d_I hind_e_I hcl_ed.symm
        have hl : insert d (I ∪ {b₁, b₂}) = insert d (insert b₁ (insert b₂ I)) := by
          ext y; simp only [Set.mem_insert_iff, Set.mem_union, Set.mem_singleton_iff]; exact eq_iff_iff.mp (by ac_rfl)
        have hr : insert e (I ∪ {b₁, b₂}) = insert e (insert b₁ (insert b₂ I)) := by
          ext y; simp only [Set.mem_insert_iff, Set.mem_union, Set.mem_singleton_iff]; exact eq_iff_iff.mp (by ac_rfl)
        rw [hl, hr] at hpair
        exact hpair.mp h_d_b1_b2
      · have hcl_b2 := hcl_b2_a2 hd2
        have hpair := hbase_iff_of_cl_eq (u := a₂) (v := b₂) (J := I) (R := {e, b₁})
          ha₂I hb₂I (by simp [ha₂e, ha₂b₁]) (by simp [heb₂.symm, hb₁b₂.symm])
          (by rw [Set.disjoint_insert_right, Set.disjoint_singleton_right]; exact ⟨heI, hb₁I⟩)
          hind_a2_I hind_b2_I hcl_b2.symm
        have hl : insert a₂ (I ∪ {e, b₁}) = insert e (insert b₁ (insert a₂ I)) := by
          ext y; simp only [Set.mem_insert_iff, Set.mem_union, Set.mem_singleton_iff]; exact eq_iff_iff.mp (by ac_rfl)
        have hr : insert b₂ (I ∪ {e, b₁}) = insert e (insert b₁ (insert b₂ I)) := by
          ext y; simp only [Set.mem_insert_iff, Set.mem_union, Set.mem_singleton_iff]; exact eq_iff_iff.mp (by ac_rfl)
        rw [hl, hr] at hpair
        apply hpair.mp
        -- Need `insert e (insert b₁ (insert a₂ I))`: swap `d → e` in `h14` (`insert b₁ (insert d (insert a₂ I))`)?
        -- Since `a₁ ∉ Ke`, `Ke ⊆ {e, d, a₂} ∪ I`, so `e ∈ cl(insert d (insert a₂ I))`!
        have h14' : M.IsBase (insert b₁ (insert d (insert a₂ I))) := by rwa [hC1_sd_a1] at h14
        have hcl_ed_sub : e ∈ M.closure (insert d (insert a₂ I)) := by
          have hmem := hKe_circ.mem_closure_sdiff_singleton_of_mem (M.mem_fundCircuit e C₁)
          refine M.closure_subset_closure (fun y hy => ?_) hmem
          rcases hy with ⟨hyK, hyne⟩
          rcases M.fundCircuit_subset_insert e C₁ hyK with rfl | hyC1
          · exact absurd rfl hyne
          · rcases hyC1 with rfl | rfl | rfl | hyI
            · exact Set.mem_insert _ _
            · exact absurd hyK hna1
            · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
            · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hyI)
        have hcl_pair2 := hbase_iff_of_cl_eq (u := d) (v := e) (J := insert a₂ I) (R := {b₁})
          (by simp [ha₂d.symm, hdI]) (by simp [ha₂e.symm, heI])
          (by simp [hdb₁]) (by simp [heb₁])
          (by rw [Set.disjoint_singleton_right]; simp [ha₂b₁.symm, hb₁I])
          (hC1.indep.subset (by intro y hy; simp only [Set.mem_insert_iff] at hy ⊢; rcases hy with rfl | rfl | h <;> simp [*]))
          (hC2.indep.subset (by intro y hy; simp only [Set.mem_insert_iff] at hy ⊢; rcases hy with rfl | rfl | h <;> simp [*]))
          (hcl_pair_sym
            (hC2.indep.subset (by intro y hy; simp only [Set.mem_insert_iff] at hy ⊢; rcases hy with rfl | rfl | h <;> simp [*]))
            (hC1.indep.subset (by intro y hy; simp only [Set.mem_insert_iff] at hy ⊢; rcases hy with rfl | rfl | h <;> simp [*]))
            (by simp [ha₂e.symm, heI]) (by simp [ha₂d.symm, hdI]) hcl_ed_sub).symm
        have hl2 : insert d (insert a₂ I ∪ {b₁}) = insert b₁ (insert d (insert a₂ I)) := by
          ext y; simp only [Set.mem_insert_iff, Set.mem_union, Set.mem_singleton_iff]; exact eq_iff_iff.mp (by ac_rfl)
        have hr2 : insert e (insert a₂ I ∪ {b₁}) = insert e (insert b₁ (insert a₂ I)) := by
          ext y; simp only [Set.mem_insert_iff, Set.mem_union, Set.mem_singleton_iff]; exact eq_iff_iff.mp (by ac_rfl)
        rw [hl2, hr2] at hcl_pair2
        exact hcl_pair2.mp h14'
    · have hcl_b1 := hcl_b1_a1 hd1
      by_cases hd2 : d ∈ M.fundCircuit b₂ C₁
      · have hna2 : a₂ ∉ M.fundCircuit e C₁ := fun h => hby ⟨h, hd2⟩
        have hpair := hbase_iff_of_cl_eq (u := a₁) (v := b₁) (J := I) (R := {e, b₂})
          ha₁I hb₁I (by simp [ha₁e, ha₁b₂]) (by simp [heb₁.symm, hb₁b₂])
          (by rw [Set.disjoint_insert_right, Set.disjoint_singleton_right]; exact ⟨heI, hb₂I⟩)
          hind_a1_I hind_b1_I hcl_b1.symm
        have hl : insert a₁ (I ∪ {e, b₂}) = insert e (insert b₂ (insert a₁ I)) := by
          ext y; simp only [Set.mem_insert_iff, Set.mem_union, Set.mem_singleton_iff]; exact eq_iff_iff.mp (by ac_rfl)
        have hr : insert b₁ (I ∪ {e, b₂}) = insert e (insert b₁ (insert b₂ I)) := by
          ext y; simp only [Set.mem_insert_iff, Set.mem_union, Set.mem_singleton_iff]; exact eq_iff_iff.mp (by ac_rfl)
        rw [hl, hr] at hpair
        apply hpair.mp
        have h25' : M.IsBase (insert b₂ (insert d (insert a₁ I))) := by rwa [hC1_sd_a2] at h25
        have hcl_ed_sub : e ∈ M.closure (insert d (insert a₁ I)) := by
          have hmem := hKe_circ.mem_closure_sdiff_singleton_of_mem (M.mem_fundCircuit e C₁)
          refine M.closure_subset_closure (fun y hy => ?_) hmem
          rcases hy with ⟨hyK, hyne⟩
          rcases M.fundCircuit_subset_insert e C₁ hyK with rfl | hyC1
          · exact absurd rfl hyne
          · rcases hyC1 with rfl | rfl | rfl | hyI
            · exact Set.mem_insert _ _
            · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
            · exact absurd hyK hna2
            · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hyI)
        have hcl_pair2 := hbase_iff_of_cl_eq (u := d) (v := e) (J := insert a₁ I) (R := {b₂})
          (by simp [ha₁d.symm, hdI]) (by simp [ha₁e.symm, heI])
          (by simp [hdb₂]) (by simp [heb₂])
          (by rw [Set.disjoint_singleton_right]; simp [ha₁b₂.symm, hb₂I])
          (hC1.indep.subset (by intro y hy; simp only [Set.mem_insert_iff] at hy ⊢; rcases hy with rfl | rfl | h <;> simp [*]))
          (hC2.indep.subset (by intro y hy; simp only [Set.mem_insert_iff] at hy ⊢; rcases hy with rfl | rfl | h <;> simp [*]))
          (hcl_pair_sym
            (hC2.indep.subset (by intro y hy; simp only [Set.mem_insert_iff] at hy ⊢; rcases hy with rfl | rfl | h <;> simp [*]))
            (hC1.indep.subset (by intro y hy; simp only [Set.mem_insert_iff] at hy ⊢; rcases hy with rfl | rfl | h <;> simp [*]))
            (by simp [ha₁e.symm, heI]) (by simp [ha₁d.symm, hdI]) hcl_ed_sub).symm
        have hl2 : insert d (insert a₁ I ∪ {b₂}) = insert b₂ (insert d (insert a₁ I)) := by
          ext y; simp only [Set.mem_insert_iff, Set.mem_union, Set.mem_singleton_iff]; exact eq_iff_iff.mp (by ac_rfl)
        have hr2 : insert e (insert a₁ I ∪ {b₂}) = insert e (insert b₂ (insert a₁ I)) := by
          ext y; simp only [Set.mem_insert_iff, Set.mem_union, Set.mem_singleton_iff]; exact eq_iff_iff.mp (by ac_rfl)
        rw [hl2, hr2] at hcl_pair2
        exact hcl_pair2.mp h25'
      · have hcl_b2 := hcl_b2_a2 hd2
        have hp1 := hbase_iff_of_cl_eq (u := a₁) (v := b₁) (J := I) (R := {e, a₂})
          ha₁I hb₁I (by simp [ha₁e, ha₁a₂]) (by simp [heb₁.symm, ha₂b₁.symm])
          (by rw [Set.disjoint_insert_right, Set.disjoint_singleton_right]; exact ⟨heI, ha₂I⟩)
          hind_a1_I hind_b1_I hcl_b1.symm
        have hp2 := hbase_iff_of_cl_eq (u := a₂) (v := b₂) (J := I) (R := {e, b₁})
          ha₂I hb₂I (by simp [ha₂e, ha₂b₁]) (by simp [heb₂.symm, hb₁b₂.symm])
          (by rw [Set.disjoint_insert_right, Set.disjoint_singleton_right]; exact ⟨heI, hb₁I⟩)
          hind_a2_I hind_b2_I hcl_b2.symm
        have hl1 : insert a₁ (I ∪ {e, a₂}) = insert e (insert a₁ (insert a₂ I)) := by
          ext y; simp only [Set.mem_insert_iff, Set.mem_union, Set.mem_singleton_iff]; exact eq_iff_iff.mp (by ac_rfl)
        have hr1 : insert b₁ (I ∪ {e, a₂}) = insert a₂ (I ∪ {e, b₁}) := by
          ext y; simp only [Set.mem_insert_iff, Set.mem_union, Set.mem_singleton_iff]; exact eq_iff_iff.mp (by ac_rfl)
        have hr2 : insert b₂ (I ∪ {e, b₁}) = insert e (insert b₁ (insert b₂ I)) := by
          ext y; simp only [Set.mem_insert_iff, Set.mem_union, Set.mem_singleton_iff]; exact eq_iff_iff.mp (by ac_rfl)
        rw [hl1, hr1] at hp1
        rw [hr2] at hp2
        exact hp2.mp (hp1.mp hC2)
  exact ⟨h_d_b1_b2, h_x_iff, h_y_iff, h_a_iff, h_b_iff, h_or⟩

/-- Full theorem (all ranks `r ≥ 3`, ALL matroids including non-representable ones):
if `C₁ = insert d (insert a₁ (insert a₂ I))` and `C₂ = insert e (insert a₁ (insert a₂ I))`
are common bases minimizing `|C₁ ∩ C₂|`, then `H(C₁, C₂)` has NO chordless 4-cycle on
`{a₁, a₂}` and `{b₁, b₂}`. -/
theorem no_chordless_4cycle_of_diff_one {M₁ M₂ : Matroid α} {I : Set α}
    {a₁ a₂ d e b₁ b₂ : α}
    (hmin : ∀ X Y, M₁.IsBase X → M₂.IsBase X → M₁.IsBase Y → M₂.IsBase Y →
      (Finset.univ.filter (fun x => x ∈ insert d (insert a₁ (insert a₂ I)) ∩
          insert e (insert a₁ (insert a₂ I)))).card ≤
      (Finset.univ.filter (fun x => x ∈ X ∩ Y)).card)
    (ha₁I : a₁ ∉ I) (ha₂I : a₂ ∉ I) (hdI : d ∉ I) (heI : e ∉ I) (hb₁I : b₁ ∉ I) (hb₂I : b₂ ∉ I)
    (ha₁a₂ : a₁ ≠ a₂) (ha₁d : a₁ ≠ d) (ha₁e : a₁ ≠ e) (ha₁b₁ : a₁ ≠ b₁) (ha₁b₂ : a₁ ≠ b₂)
    (ha₂d : a₂ ≠ d) (ha₂e : a₂ ≠ e) (ha₂b₁ : a₂ ≠ b₁) (ha₂b₂ : a₂ ≠ b₂)
    (hde : d ≠ e) (hdb₁ : d ≠ b₁) (hdb₂ : d ≠ b₂)
    (heb₁ : e ≠ b₁) (heb₂ : e ≠ b₂) (hb₁b₂ : b₁ ≠ b₂)
    (hC11 : M₁.IsBase (insert d (insert a₁ (insert a₂ I))))
    (hC12 : M₂.IsBase (insert d (insert a₁ (insert a₂ I))))
    (hC21 : M₁.IsBase (insert e (insert a₁ (insert a₂ I))))
    (hC22 : M₂.IsBase (insert e (insert a₁ (insert a₂ I))))
    -- `H(C₁, C₂)` chordless 4-cycle:
    (h1_14 : M₁.IsBase (insert b₁ (insert d (insert a₁ (insert a₂ I)) \ {a₁})))
    (hn1_24 : ¬ M₁.IsBase (insert b₁ (insert d (insert a₁ (insert a₂ I)) \ {a₂})))
    (h1_25 : M₁.IsBase (insert b₂ (insert d (insert a₁ (insert a₂ I)) \ {a₂})))
    (hn1_15 : ¬ M₁.IsBase (insert b₂ (insert d (insert a₁ (insert a₂ I)) \ {a₁})))
    (h2_15 : M₂.IsBase (insert b₂ (insert e (insert a₁ (insert a₂ I)) \ {a₁})))
    (hn2_25 : ¬ M₂.IsBase (insert b₂ (insert e (insert a₁ (insert a₂ I)) \ {a₂})))
    (h2_24 : M₂.IsBase (insert b₁ (insert e (insert a₁ (insert a₂ I)) \ {a₂})))
    (hn2_14 : ¬ M₂.IsBase (insert b₁ (insert e (insert a₁ (insert a₂ I)) \ {a₁}))) :
    False := by
  have hM1 := chordless_4cycle_single_matroid
    ha₁I ha₂I hdI heI hb₁I hb₂I
    ha₁a₂ ha₁d ha₁e ha₁b₁ ha₁b₂ ha₂d ha₂e ha₂b₁ ha₂b₂ hde hdb₁ hdb₂ heb₁ heb₂ hb₁b₂
    hC11 hC21 h1_14 hn1_24 h1_25 hn1_15
  have hM2 := chordless_4cycle_single_matroid
    ha₁I ha₂I heI hdI hb₂I hb₁I
    ha₁a₂ ha₁e ha₁d ha₁b₂ ha₁b₁ ha₂e ha₂d ha₂b₂ ha₂b₁ hde.symm heb₂ heb₁ hdb₂ hdb₁ hb₁b₂.symm
    hC22 hC12 h2_15 hn2_25 h2_24 hn2_14
  -- Helper: any common basis pair `(X, Y)` whose intersection is contained in `I` contradicts `hmin`.
  have hcontra : ∀ {X Y : Set α}, M₁.IsBase X → M₂.IsBase X → M₁.IsBase Y → M₂.IsBase Y →
      X ∩ Y ⊆ I → False := by
    intro X Y hX1 hX2 hY1 hY2 hsub
    have hss : Finset.univ.filter (fun x => x ∈ X ∩ Y) ⊂
        Finset.univ.filter (fun x => x ∈ insert d (insert a₁ (insert a₂ I)) ∩
          insert e (insert a₁ (insert a₂ I))) := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨?_, ?_⟩
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_inter_iff,
          Set.mem_insert_iff] at hx ⊢
        have hxI := hsub hx
        exact ⟨Or.inr (Or.inr (Or.inr hxI)), Or.inr (Or.inr (Or.inr hxI))⟩
      · intro heq
        have hmem : a₁ ∈ Finset.univ.filter (fun x => x ∈ insert d (insert a₁ (insert a₂ I)) ∩
            insert e (insert a₁ (insert a₂ I))) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_inter_iff,
            Set.mem_insert_iff]
          exact ⟨Or.inr (Or.inl trivial), Or.inr (Or.inl trivial)⟩
        rw [← heq] at hmem
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        exact ha₁I (hsub hmem)
    have hlt := Finset.card_lt_card hss
    have hge := hmin X Y hX1 hX2 hY1 hY2
    exact Nat.not_lt_of_ge hge hlt
  -- Normalize `insert x (insert y (insert z I))` permutations inside `hM2`
  rcases hM1 with ⟨h1_db1b2, h1_x, h1_y, h1_a, h1_b, h1_or⟩
  rcases hM2 with ⟨h2_eb2b1, h2_x, h2_y, h2_a, h2_b, h2_or⟩
  -- Helper to permute 3 elements in `insert x (insert y (insert z I))` without unfolding `Matroid`
  have hperm : ∀ {M : Matroid α} {x y z u v w : α},
      (∀ t, (t = x ∨ t = y ∨ t = z ∨ t ∈ I) ↔ (t = u ∨ t = v ∨ t = w ∨ t ∈ I)) →
      M.IsBase (insert x (insert y (insert z I))) →
      M.IsBase (insert u (insert v (insert w I))) := by
    intro M x y z u v w hiff h
    have heq : insert x (insert y (insert z I)) = insert u (insert v (insert w I)) := by
      ext t; simp only [Set.mem_insert_iff]; exact hiff t
    rwa [← heq]
  -- First eliminate `Je ∈ B₁` and `Jd ∈ B₂`:
  rcases h1_or with h1_eb1b2 | h1_ax | h1_by
  · apply hcontra hC11 hC12 h1_eb1b2 (by rwa [Set.insert_comm b₁ b₂ I])
    intro y hy
    simp only [Set.mem_inter_iff, Set.mem_insert_iff] at hy
    rcases hy.1 with rfl | rfl | rfl | hyI
    · rcases hy.2 with h | h | h | h
      · exact absurd h hde
      · exact absurd h hdb₁
      · exact absurd h hdb₂
      · exact absurd h hdI
    · rcases hy.2 with h | h | h | h
      · exact absurd h ha₁e
      · exact absurd h ha₁b₁
      · exact absurd h ha₁b₂
      · exact absurd h ha₁I
    · rcases hy.2 with h | h | h | h
      · exact absurd h ha₂e
      · exact absurd h ha₂b₁
      · exact absurd h ha₂b₂
      · exact absurd h ha₂I
    · exact hyI
  rcases h2_or with h2_db2b1 | h2_ax | h2_by
  · apply hcontra hC21 hC22 h1_db1b2 (by rwa [Set.insert_comm b₁ b₂ I])
    intro y hy
    simp only [Set.mem_inter_iff, Set.mem_insert_iff] at hy
    rcases hy.1 with rfl | rfl | rfl | hyI
    · rcases hy.2 with h | h | h | h
      · exact absurd h hde.symm
      · exact absurd h heb₁
      · exact absurd h heb₂
      · exact absurd h heI
    · rcases hy.2 with h | h | h | h
      · exact absurd h ha₁d
      · exact absurd h ha₁b₁
      · exact absurd h ha₁b₂
      · exact absurd h ha₁I
    · rcases hy.2 with h | h | h | h
      · exact absurd h ha₂d
      · exact absurd h ha₂b₁
      · exact absurd h ha₂b₂
      · exact absurd h ha₂I
    · exact hyI
  -- Now the 4 symmetric disjoint pairs `P₃, P₁, P₂, P₄` close ALL remaining cases!
  · -- `P₃`: `({a₂, d, e} ∪ I, {a₁, b₁, b₂} ∪ I)`
    apply hcontra h1_ax.1 (by rw [Set.insert_comm e d _]; exact h2_ax.1)
      (h1_x.mp h1_ax.2) (by rw [Set.insert_comm b₁ b₂ I]; exact h2_x.mp h2_ax.2)
    intro y hy
    simp only [Set.mem_inter_iff, Set.mem_insert_iff] at hy
    rcases hy.1 with rfl | rfl | rfl | hyI
    · rcases hy.2 with h | h | h | h
      · exact absurd h ha₁e.symm
      · exact absurd h heb₁
      · exact absurd h heb₂
      · exact absurd h heI
    · rcases hy.2 with h | h | h | h
      · exact absurd h ha₁d.symm
      · exact absurd h hdb₁
      · exact absurd h hdb₂
      · exact absurd h hdI
    · rcases hy.2 with h | h | h | h
      · exact absurd h ha₁a₂.symm
      · exact absurd h ha₂b₁
      · exact absurd h ha₂b₂
      · exact absurd h ha₂I
    · exact hyI
  · -- `P₁`: `({b₁, a₁, a₂} ∪ I, {e, d, b₂} ∪ I)`
    apply hcontra h1_ax.2 h2_by.2
      (h1_a.mp h1_ax.1) (by rw [Set.insert_comm e d _]; exact h2_b.mp h2_by.1)
    intro y hy
    simp only [Set.mem_inter_iff, Set.mem_insert_iff] at hy
    rcases hy.1 with rfl | rfl | rfl | hyI
    · rcases hy.2 with h | h | h | h
      · exact absurd h heb₁.symm
      · exact absurd h hdb₁.symm
      · exact absurd h hb₁b₂
      · exact absurd h hb₁I
    · rcases hy.2 with h | h | h | h
      · exact absurd h ha₁e
      · exact absurd h ha₁d
      · exact absurd h ha₁b₂
      · exact absurd h ha₁I
    · rcases hy.2 with h | h | h | h
      · exact absurd h ha₂e
      · exact absurd h ha₂d
      · exact absurd h ha₂b₂
      · exact absurd h ha₂I
    · exact hyI
  rcases h2_or with h2_db2b1 | h2_ax | h2_by
  · apply hcontra hC21 hC22 h1_db1b2 (by rwa [Set.insert_comm b₁ b₂ I])
    intro y hy
    simp only [Set.mem_inter_iff, Set.mem_insert_iff] at hy
    rcases hy.1 with rfl | rfl | rfl | hyI
    · rcases hy.2 with h | h | h | h
      · exact absurd h hde.symm
      · exact absurd h heb₁
      · exact absurd h heb₂
      · exact absurd h heI
    · rcases hy.2 with h | h | h | h
      · exact absurd h ha₁d
      · exact absurd h ha₁b₁
      · exact absurd h ha₁b₂
      · exact absurd h ha₁I
    · rcases hy.2 with h | h | h | h
      · exact absurd h ha₂d
      · exact absurd h ha₂b₁
      · exact absurd h ha₂b₂
      · exact absurd h ha₂I
    · exact hyI
  · -- `P₂`: `({b₂, a₁, a₂} ∪ I, {e, d, b₁} ∪ I)`
    apply hcontra h1_by.2 h2_ax.2
      (h1_b.mp h1_by.1) (by rw [Set.insert_comm e d _]; exact h2_a.mp h2_ax.1)
    intro y hy
    simp only [Set.mem_inter_iff, Set.mem_insert_iff] at hy
    rcases hy.1 with rfl | rfl | rfl | hyI
    · rcases hy.2 with h | h | h | h
      · exact absurd h heb₂.symm
      · exact absurd h hdb₂.symm
      · exact absurd h hb₁b₂.symm
      · exact absurd h hb₂I
    · rcases hy.2 with h | h | h | h
      · exact absurd h ha₁e
      · exact absurd h ha₁d
      · exact absurd h ha₁b₁
      · exact absurd h ha₁I
    · rcases hy.2 with h | h | h | h
      · exact absurd h ha₂e
      · exact absurd h ha₂d
      · exact absurd h ha₂b₁
      · exact absurd h ha₂I
    · exact hyI
  · -- `P₄`: `({a₁, d, e} ∪ I, {a₂, b₁, b₂} ∪ I)`
    apply hcontra h1_by.1 (by rw [Set.insert_comm e d _]; exact h2_by.1)
      (h1_y.mp h1_by.2) (by rw [Set.insert_comm b₁ b₂ I]; exact h2_y.mp h2_by.2)
    intro y hy
    simp only [Set.mem_inter_iff, Set.mem_insert_iff] at hy
    rcases hy.1 with rfl | rfl | rfl | hyI
    · rcases hy.2 with h | h | h | h
      · exact absurd h ha₂e.symm
      · exact absurd h heb₁
      · exact absurd h heb₂
      · exact absurd h heI
    · rcases hy.2 with h | h | h | h
      · exact absurd h ha₂d.symm
      · exact absurd h hdb₁
      · exact absurd h hdb₂
      · exact absurd h hdI
    · rcases hy.2 with h | h | h | h
      · exact absurd h ha₁a₂
      · exact absurd h ha₁b₁
      · exact absurd h ha₁b₂
      · exact absurd h ha₁I
    · exact hyI

/-! ### Loop and coloop reduction for Dütting–Végh (all ranks, all matroids) -/

/-- The Dütting–Végh conclusion for a pair of matroids `(M₁, M₂)` on `S`. -/
def HasDVPrice (S : Set α) (M₁ M₂ : Matroid α) : Prop :=
  ∃ p : α → ℝ, (∀ X, IsCheapestBase M₁ p X → M₂.IsBase (S \ X)) ∧
    ∀ Y, IsCheapestBase M₂ p Y → M₁.IsBase (S \ Y)

lemma HasDVPrice.symm {S : Set α} {M₁ M₂ : Matroid α} (h : HasDVPrice S M₁ M₂) :
    HasDVPrice S M₂ M₁ := by
  rcases h with ⟨p, h1, h2⟩
  exact ⟨p, h2, h1⟩

private lemma abs_price_le_sum_abs (p : α → ℝ) (X : Set α) :
    |price p X| ≤ ∑ x : α, |p x| := by
  unfold price
  calc |∑ x ∈ Finset.univ.filter (fun x => x ∈ X), p x|
      ≤ ∑ x ∈ Finset.univ.filter (fun x => x ∈ X), |p x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x : α, |p x| :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => abs_nonneg _)

private lemma price_update_eq_of_notMem (p' : α → ℝ) (e : α) (val : ℝ) {X : Set α} (he : e ∉ X) :
    price (fun x => if x = e then val else p' x) X = price p' X := by
  unfold price
  apply Finset.sum_congr (by ext x; simp)
  intro x hx
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
  have hne : x ≠ e := fun h => he (h ▸ hx)
  simp [hne]

private lemma price_update_eq_of_mem (p' : α → ℝ) (e : α) (val : ℝ) {X : Set α} (he : e ∈ X) :
    price (fun x => if x = e then val else p' x) X = val + price p' (X \ {e}) := by
  unfold price
  have hfilt : Finset.univ.filter (fun x => x ∈ X) =
      insert e (Finset.univ.filter (fun x => x ∈ X \ {e})) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Set.mem_sdiff, Set.mem_singleton_iff]
    constructor
    · intro hx
      by_cases hxe : x = e
      · exact Or.inl hxe
      · exact Or.inr ⟨hx, hxe⟩
    · rintro (rfl | ⟨hx, _⟩)
      · exact he
      · exact hx
  have he_nmem : e ∉ Finset.univ.filter (fun x => x ∈ X \ {e}) := by simp
  rw [hfilt, Finset.sum_insert he_nmem]
  simp only [↓reduceIte]
  congr 1
  apply Finset.sum_congr (by ext x; simp)
  intro x hx
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_sdiff,
    Set.mem_singleton_iff] at hx
  simp [hx.2]


omit [Fintype α] in
/-- For a non-coloop \e\ of \M\, the bases of \M.delete {e}\ are exactly the bases of \Mnot containing \e\. -/
private lemma isBase_delete_singleton_iff_of_not_isColoop {M : Matroid α} {e : α}
    (heE : e ∈ M.E) (hncol : ¬ M.IsColoop e) {B : Set α} :
    (M.delete {e}).IsBase B ↔ M.IsBase B ∧ e ∉ B := by
  have hne_col : ∃ B₀, M.IsBase B₀ ∧ e ∉ B₀ := by
    by_contra hall
    push Not at hall
    exact hncol (Matroid.isColoop_iff_forall_mem_isBase.mpr hall)
  rw [Matroid.delete_isBase_iff]
  constructor
  · rintro ⟨hmax, _⟩
    have hB_ind : M.Indep B := hmax.prop.1
    have hB_ne : e ∉ B := fun h => (hmax.prop.2 h).2 rfl
    refine ⟨?_, hB_ne⟩
    obtain ⟨B₁, hB₁, hBB₁⟩ := hB_ind.exists_isBase_superset
    by_cases heB₁ : e ∈ B₁
    · obtain ⟨B₀, hB₀, heB₀⟩ := hne_col
      have hB_eq : B = B₁ \ {e} := by
        have hsub : B ⊆ B₁ \ {e} := fun x hx => ⟨hBB₁ hx, fun h => hB_ne (h ▸ hx)⟩
        have hle := hmax.le_of_ge ⟨hB₁.indep.sdiff {e},
          fun x hx => ⟨hB₁.subset_ground hx.1, hx.2⟩⟩ hsub
        exact Set.Subset.antisymm hsub hle
      have hnot_cl : ¬ (B₀ ⊆ M.closure B) := by
        intro hsub_cl
        have hcl_eq : M.closure B = M.E := by
          refine Set.Subset.antisymm (M.closure_subset_ground _) ?_
          rw [← hB₀.closure_eq]
          exact M.closure_closure B ▸ M.closure_subset_closure hsub_cl
        have he_cl : e ∈ M.closure B := hcl_eq ▸ heE
        have hind : M.Indep (insert e B) := by
          rw [hB_eq]; simpa [Set.insert_sdiff_singleton, heB₁] using hB₁.indep
        exact ((hB_ind.insert_indep_iff_of_notMem hB_ne).mp hind).2 he_cl
      obtain ⟨x, hxB₀, hx_ncl⟩ := Set.not_subset.mp hnot_cl
      have hx_ne : x ≠ e := fun h => heB₀ (h ▸ hxB₀)
      have hx_nB : x ∉ B := fun h => hx_ncl (M.subset_closure B hB_ind.subset_ground h)
      have hind_x : M.Indep (insert x B) :=
        (hB_ind.insert_indep_iff_of_notMem hx_nB).mpr ⟨hB₀.subset_ground hxB₀, hx_ncl⟩
      have hsub_x : insert x B ⊆ M.E \ {e} := by
        intro y hy
        rcases hy with rfl | hyB
        · exact ⟨hB₀.subset_ground hxB₀, hx_ne⟩
        · exact hmax.prop.2 hyB
      have hle := hmax.le_of_ge ⟨hind_x, hsub_x⟩ (Set.subset_insert x B)
      exact absurd (hle (Set.mem_insert x B)) hx_nB
    · have hB₁_sub : B₁ ⊆ M.E \ {e} := fun x hx => ⟨hB₁.subset_ground hx, fun h => heB₁ (h ▸ hx)⟩
      have hB₁_le := hmax.le_of_ge ⟨hB₁.indep, hB₁_sub⟩ hBB₁
      have h_eq : B = B₁ := Set.Subset.antisymm hBB₁ hB₁_le
      rwa [h_eq]
  · rintro ⟨hB, heB⟩
    refine ⟨⟨⟨hB.indep, fun x hx => ⟨hB.subset_ground hx, fun h => heB (h ▸ hx)⟩⟩, ?_⟩, Set.sdiff_subset⟩
    intro A hA hBA
    exact (hB.eq_of_subset_indep hA.1 hBA).symm.subset

omit [Fintype α] in
/-- For a non-loop `e` of `M`, the bases of `M.contract {e}` are exactly the sets `B`
disjoint from `{e}` such that `B ∪ {e}` is a basis of `M`. -/
private lemma isBase_contract_singleton_iff_of_indep {M : Matroid α} {e : α}
    (he_ind : M.Indep {e}) {B : Set α} :
    (M.contract {e}).IsBase B ↔ M.IsBase (B ∪ {e}) ∧ Disjoint B {e} := by
  have heE : e ∈ M.E := he_ind.subset_ground (Set.mem_singleton e)
  have hncol_dual : ¬ M.dual.IsColoop e := by
    intro hc
    have hloop : M.IsLoop e := by
      rwa [Matroid.dual_isColoop_iff_isLoop] at hc
    exact hloop.notMem_of_indep he_ind (Set.mem_singleton e)
  have hdual_eq : (M.contract {e}).dual = M.dual.delete {e} := by
    exact Matroid.dual_contract M {e}
  have h_iff : (M.contract {e}).IsBase B ↔
      (M.contract {e}).dual.IsBase ((M.contract {e}).E \ B) ∧ B ⊆ (M.contract {e}).E := by
    rw [Matroid.dual_isBase_iff']
    constructor
    · intro hB
      have hsub := hB.subset_ground
      exact ⟨⟨by rwa [Set.sdiff_sdiff_cancel_left hsub], Set.sdiff_subset⟩, hsub⟩
    · rintro ⟨⟨hB, _⟩, hsub⟩
      rwa [Set.sdiff_sdiff_cancel_left hsub] at hB
  rw [h_iff, hdual_eq, Matroid.contract_ground]
  constructor
  · rintro ⟨hd, hBsub⟩
    rw [isBase_delete_singleton_iff_of_not_isColoop (by simpa [Matroid.dual_ground] using heE) hncol_dual] at hd
    rcases hd with ⟨hdbase, he_not⟩
    rw [Matroid.dual_isBase_iff'] at hdbase
    have hdisj : Disjoint B {e} := Set.disjoint_singleton_right.mpr (fun h => (hBsub h).2 rfl)
    have hcompl : M.E \ ((M.E \ {e}) \ B) = B ∪ {e} := by
      ext x; simp only [Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_union]
      constructor
      · intro ⟨hxE, hnot⟩
        by_cases hxe : x = e
        · exact Or.inr hxe
        · left
          by_contra hxB
          exact hnot ⟨⟨hxE, hxe⟩, hxB⟩
      · rintro (hxB | rfl)
        · exact ⟨(hBsub hxB).1, fun h => h.2 hxB⟩
        · exact ⟨heE, fun h => h.1.2 rfl⟩
    exact ⟨by have h := hdbase.1; rwa [hcompl] at h, hdisj⟩
  · rintro ⟨hB_union, hdisj⟩
    have hBsub : B ⊆ M.E \ {e} := fun x hx =>
      ⟨hB_union.subset_ground (Or.inl hx), Set.disjoint_singleton_right.mp hdisj ∘ (· ▸ hx)⟩
    refine ⟨?_, hBsub⟩
    rw [isBase_delete_singleton_iff_of_not_isColoop (by simpa [Matroid.dual_ground] using heE) hncol_dual]
    have hcompl : M.E \ ((M.E \ {e}) \ B) = B ∪ {e} := by
      ext x; simp only [Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_union]
      constructor
      · intro ⟨hxE, hnot⟩
        by_cases hxe : x = e
        · exact Or.inr hxe
        · left
          by_contra hxB
          exact hnot ⟨⟨hxE, hxe⟩, hxB⟩
      · rintro (hxB | rfl)
        · exact ⟨(hBsub hxB).1, fun h => h.2 hxB⟩
        · exact ⟨heE, fun h => h.1.2 rfl⟩
    refine ⟨?_, fun h => h.1.2 rfl⟩
    rw [Matroid.dual_isBase_iff', hcompl]
    exact ⟨hB_union, Set.sdiff_subset.trans Set.sdiff_subset⟩

/-- If \e ∈ S\ is a coloop of \M₁\ and NOT a coloop of \M₂\, then Dütting–Végh on \(M₁, M₂)reduces to \(M₁.contract {e}, M₂.delete {e})\ on \S \ {e}\ (by setting \p(e)\ sufficiently large). -/
theorem dv_of_coloop_left {S : Set α} {M₁ M₂ : Matroid α}
    (_hE₁ : M₁.E = S) (hE₂ : M₂.E = S) {e : α} (heS : e ∈ S)
    (hcol₁ : M₁.IsColoop e) (hncol₂ : ¬ M₂.IsColoop e)
    (hsub : HasDVPrice (S \ {e}) (M₁.contract {e}) (M₂.delete {e})) :
    HasDVPrice S M₁ M₂ := by
  rcases hsub with ⟨p', hp₁, hp₂⟩
  let B : ℝ := ∑ x : α, |p' x|
  let M : ℝ := 2 * B + 1
  let p : α → ℝ := fun x => if x = e then M else p' x
  have hB_nonneg : 0 ≤ B := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hM_bound : ∀ Z W : Set α, price p' W < M + price p' Z := by
    intro Z W
    have h1 := abs_price_le_sum_abs p' W
    have h2 := abs_price_le_sum_abs p' Z
    have h1' : price p' W ≤ B := (le_abs_self _).trans h1
    have h2' : -B ≤ price p' Z := neg_le_of_abs_le h2
    linarith
  have he_ind : M₁.Indep {e} := hcol₁.isNonloop.indep
  have hcon_iff : ∀ Z : Set α, (M₁.contract {e}).IsBase Z ↔ M₁.IsBase (Z ∪ {e}) ∧ Disjoint Z {e} :=
    fun Z => isBase_contract_singleton_iff_of_indep he_ind
  have hdel_iff : ∀ Z : Set α, (M₂.delete {e}).IsBase Z ↔ M₂.IsBase Z ∧ e ∉ Z :=
    fun Z => isBase_delete_singleton_iff_of_not_isColoop (hE₂ ▸ heS) hncol₂
  refine ⟨p, ?_, ?_⟩
  · intro X ⟨hX, hmin⟩
    have heX : e ∈ X := hcol₁.mem_of_isBase hX
    have hX_sdiff : (M₁.contract {e}).IsBase (X \ {e}) := by
      rw [hcon_iff]
      have heq : (X \ {e}) ∪ {e} = X := by
        ext x; simp only [Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff]
        constructor
        · rintro (⟨hx, _⟩ | rfl); exact hx; exact heX
        · intro hx; by_cases h : x = e; exact Or.inr h; exact Or.inl ⟨hx, h⟩
      exact ⟨by rwa [heq], Set.disjoint_sdiff_left⟩
    have hX_cheap : IsCheapestBase (M₁.contract {e}) p' (X \ {e}) := by
      refine ⟨hX_sdiff, ?_⟩
      intro X' hX'
      have hX'_union : M₁.IsBase (insert e X') := by
        have h := ((hcon_iff X').mp hX').1
        have heq : X' ∪ {e} = insert e X' := by ext x; simp
        rwa [heq] at h
      have hle := hmin (insert e X') hX'_union
      have heX' : e ∉ X' := Set.disjoint_singleton_right.mp ((hcon_iff X').mp hX').2
      rw [price_update_eq_of_mem p' e M heX, price_update_eq_of_mem p' e M (Set.mem_insert e X')] at hle
      have hsd : insert e X' \ {e} = X' := by
        ext x; simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨rfl | hx, hne⟩; exact absurd rfl hne; exact hx
        · intro hx; exact ⟨Or.inr hx, fun h => heX' (h ▸ hx)⟩
      rw [hsd] at hle
      linarith
    have hM2d : (M₂.delete {e}).IsBase ((S \ {e}) \ (X \ {e})) := hp₁ (X \ {e}) hX_cheap
    have hM2_base : M₂.IsBase ((S \ {e}) \ (X \ {e})) := ((hdel_iff _).mp hM2d).1
    have heq_compl : (S \ {e}) \ (X \ {e}) = S \ X := by
      ext x
      simp only [Set.mem_sdiff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨⟨hxS, hne⟩, hnx⟩
        exact ⟨hxS, fun hx => hnx ⟨hx, hne⟩⟩
      · rintro ⟨hxS, hnx⟩
        exact ⟨⟨hxS, fun h => hnx (h ▸ heX)⟩, fun h => hnx h.1⟩
    rwa [heq_compl] at hM2_base
  · intro Y ⟨hY, hmin⟩
    have heY : e ∉ Y := by
      intro he_in
      have hne_col : ∃ Y₀, M₂.IsBase Y₀ ∧ e ∉ Y₀ := by
        by_contra hall
        push Not at hall
        exact hncol₂ (Matroid.isColoop_iff_forall_mem_isBase.mpr hall)
      rcases hne_col with ⟨Y₀, hY₀, heY₀⟩
      have hle := hmin Y₀ hY₀
      rw [price_update_eq_of_mem p' e M he_in, price_update_eq_of_notMem p' e M heY₀] at hle
      linarith [hM_bound (Y \ {e}) Y₀]
    have hY_del : (M₂.delete {e}).IsBase Y := (hdel_iff Y).mpr ⟨hY, heY⟩
    have hY_cheap : IsCheapestBase (M₂.delete {e}) p' Y := by
      refine ⟨hY_del, ?_⟩
      intro Y' hY'
      have hY'_m2 : M₂.IsBase Y' := ((hdel_iff Y').mp hY').1
      have heY' : e ∉ Y' := ((hdel_iff Y').mp hY').2
      have hle := hmin Y' hY'_m2
      rw [price_update_eq_of_notMem p' e M heY, price_update_eq_of_notMem p' e M heY'] at hle
      exact hle
    have hM1c : (M₁.contract {e}).IsBase ((S \ {e}) \ Y) := hp₂ Y hY_cheap
    have hM1_union : M₁.IsBase (((S \ {e}) \ Y) ∪ {e}) := ((hcon_iff _).mp hM1c).1
    have heq_compl : ((S \ {e}) \ Y) ∪ {e} = S \ Y := by
      ext x
      simp only [Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff]
      constructor
      · rintro (⟨⟨hxS, _⟩, hny⟩ | rfl)
        · exact ⟨hxS, hny⟩
        · exact ⟨heS, heY⟩
      · rintro ⟨hxS, hny⟩
        by_cases h : x = e
        · exact Or.inr h
        · exact Or.inl ⟨⟨hxS, h⟩, hny⟩
    rwa [heq_compl] at hM1_union

/-- If \e ∈ S\ is a coloop of \M₂\ and NOT a coloop of \M₁\, then Dütting–Végh reduces
to \(M₁.delete {e}, M₂.contract {e})\ on \S \ {e}\. -/
theorem dv_of_coloop_right {S : Set α} {M₁ M₂ : Matroid α}
    (hE₁ : M₁.E = S) (hE₂ : M₂.E = S) {e : α} (heS : e ∈ S)
    (hcol₂ : M₂.IsColoop e) (hncol₁ : ¬ M₁.IsColoop e)
    (hsub : HasDVPrice (S \ {e}) (M₁.delete {e}) (M₂.contract {e})) :
    HasDVPrice S M₁ M₂ :=
  (dv_of_coloop_left hE₂ hE₁ heS hcol₂ hncol₁ hsub.symm).symm

/-- If \
 ∈ S\ is a loop of \M₁\ and NOT a loop of \M₂\, then Dütting–Végh on \(M₁, M₂)reduces to \(M₁.delete {f}, M₂.contract {f})\ on \S \ {f}\ (by setting \p(f)\ sufficiently negative). -/
theorem dv_of_loop_left {S : Set α} {M₁ M₂ : Matroid α}
    (hE₁ : M₁.E = S) (hE₂ : M₂.E = S) {f : α} (hfS : f ∈ S)
    (hloop₁ : M₁.IsLoop f) (hnloop₂ : ¬ M₂.IsLoop f)
    (hsub : HasDVPrice (S \ {f}) (M₁.delete {f}) (M₂.contract {f})) :
    HasDVPrice S M₁ M₂ := by
  rcases hsub with ⟨p', hp₁, hp₂⟩
  let B : ℝ := ∑ x : α, |p' x|
  let M : ℝ := -(2 * B + 1)
  let p : α → ℝ := fun x => if x = f then M else p' x
  have hB_nonneg : 0 ≤ B := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hM_bound : ∀ Z W : Set α, M + price p' Z < price p' W := by
    intro Z W
    have h1 := abs_price_le_sum_abs p' W
    have h2 := abs_price_le_sum_abs p' Z
    have h1' : -B ≤ price p' W := neg_le_of_abs_le h1
    have h2' : price p' Z ≤ B := (le_abs_self _).trans h2
    linarith
  have hf_ind : M₂.Indep {f} := by
    rcases M₂.isLoop_or_isNonloop f (hE₂ ▸ hfS) with h | h
    · exact absurd h hnloop₂
    · exact h.indep
  have hncol₁ : ¬ M₁.IsColoop f := fun hc => hloop₁.not_isColoop hc
  have hcon_iff : ∀ Z : Set α, (M₂.contract {f}).IsBase Z ↔ M₂.IsBase (Z ∪ {f}) ∧ Disjoint Z {f} :=
    fun Z => isBase_contract_singleton_iff_of_indep hf_ind
  have hdel_iff : ∀ Z : Set α, (M₁.delete {f}).IsBase Z ↔ M₁.IsBase Z ∧ f ∉ Z :=
    fun Z => isBase_delete_singleton_iff_of_not_isColoop (hE₁ ▸ hfS) hncol₁
  refine ⟨p, ?_, ?_⟩
  · intro X ⟨hX, hmin⟩
    have hfX : f ∉ X := hloop₁.notMem_of_indep hX.indep
    have hX_del : (M₁.delete {f}).IsBase X := (hdel_iff X).mpr ⟨hX, hfX⟩
    have hX_cheap : IsCheapestBase (M₁.delete {f}) p' X := by
      refine ⟨hX_del, ?_⟩
      intro X' hX'
      have hX'_m1 : M₁.IsBase X' := ((hdel_iff X').mp hX').1
      have hfX' : f ∉ X' := ((hdel_iff X').mp hX').2
      have hle := hmin X' hX'_m1
      rw [price_update_eq_of_notMem p' f M hfX, price_update_eq_of_notMem p' f M hfX'] at hle
      exact hle
    have hM2c : (M₂.contract {f}).IsBase ((S \ {f}) \ X) := hp₁ X hX_cheap
    have hM2_union : M₂.IsBase (((S \ {f}) \ X) ∪ {f}) := ((hcon_iff _).mp hM2c).1
    have heq_compl : ((S \ {f}) \ X) ∪ {f} = S \ X := by
      ext x
      simp only [Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff]
      constructor
      · rintro (⟨⟨hxS, _⟩, hnx⟩ | rfl)
        · exact ⟨hxS, hnx⟩
        · exact ⟨hfS, hfX⟩
      · rintro ⟨hxS, hnx⟩
        by_cases h : x = f
        · exact Or.inr h
        · exact Or.inl ⟨⟨hxS, h⟩, hnx⟩
    rwa [heq_compl] at hM2_union
  · intro Y ⟨hY, hmin⟩
    have hfY : f ∈ Y := by
      by_contra hnf
      obtain ⟨Y₀, hY₀, hfY₀⟩ := hf_ind.exists_isBase_superset
      have hf_mem : f ∈ Y₀ := hfY₀ (Set.mem_singleton f)
      have hle := hmin Y₀ hY₀
      rw [price_update_eq_of_notMem p' f M hnf, price_update_eq_of_mem p' f M hf_mem] at hle
      linarith [hM_bound (Y₀ \ {f}) Y]
    have hY_con : (M₂.contract {f}).IsBase (Y \ {f}) := by
      rw [hcon_iff]
      have heq : (Y \ {f}) ∪ {f} = Y := by
        ext x; simp only [Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff]
        constructor
        · rintro (⟨hx, _⟩ | rfl); exact hx; exact hfY
        · intro hx; by_cases h : x = f; exact Or.inr h; exact Or.inl ⟨hx, h⟩
      exact ⟨by rwa [heq], Set.disjoint_sdiff_left⟩
    have hY_cheap : IsCheapestBase (M₂.contract {f}) p' (Y \ {f}) := by
      refine ⟨hY_con, ?_⟩
      intro Y' hY'
      have hY'_m2 : M₂.IsBase (insert f Y') := by
        have h := ((hcon_iff Y').mp hY').1
        have heq : Y' ∪ {f} = insert f Y' := by ext x; simp
        rwa [heq] at h
      have hfY' : f ∉ Y' := Set.disjoint_singleton_right.mp ((hcon_iff Y').mp hY').2
      have hle := hmin (insert f Y') hY'_m2
      rw [price_update_eq_of_mem p' f M hfY, price_update_eq_of_mem p' f M (Set.mem_insert f Y')] at hle
      have hsd : insert f Y' \ {f} = Y' := by
        ext x; simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨rfl | hx, hne⟩; exact absurd rfl hne; exact hx
        · intro hx; exact ⟨Or.inr hx, fun h => hfY' (h ▸ hx)⟩
      rw [hsd] at hle
      linarith
    have hM1d : (M₁.delete {f}).IsBase ((S \ {f}) \ (Y \ {f})) := hp₂ (Y \ {f}) hY_cheap
    have hM1_base : M₁.IsBase ((S \ {f}) \ (Y \ {f})) := ((hdel_iff _).mp hM1d).1
    have heq_compl : (S \ {f}) \ (Y \ {f}) = S \ Y := by
      ext x
      simp only [Set.mem_sdiff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨⟨hxS, hne⟩, hny⟩
        exact ⟨hxS, fun hy => hny ⟨hy, hne⟩⟩
      · rintro ⟨hxS, hny⟩
        exact ⟨⟨hxS, fun h => hny (h ▸ hfY)⟩, fun h => hny h.1⟩
    rwa [heq_compl] at hM1_base

/-- If `f ∈ S` is a loop of `M₂` and NOT a loop of `M₁`, then Dütting–Végh reduces
to `(M₁.contract {f}, M₂.delete {f})` on `S \ {f}`. -/
theorem dv_of_loop_right {S : Set α} {M₁ M₂ : Matroid α}
    (hE₁ : M₁.E = S) (hE₂ : M₂.E = S) {f : α} (hfS : f ∈ S)
    (hloop₂ : M₂.IsLoop f) (hnloop₁ : ¬ M₁.IsLoop f)
    (hsub : HasDVPrice (S \ {f}) (M₁.contract {f}) (M₂.delete {f})) :
    HasDVPrice S M₁ M₂ :=
  (dv_of_loop_left hE₂ hE₁ hfS hloop₂ hnloop₁ hsub.symm).symm

/-! ### General `k` chordless `2k`-cycle elimination for `|C₁ \ C₂| = 1` (all ranks, all matroids) -/

omit [Fintype α] in
/-- If `insert u R` is a basis, `v ∈ M.E \ R`, `J ⊆ M.closure R`, and
`M.closure (insert u J) = M.closure (insert v J)`, then `insert v R` is a basis. -/
lemma isBase_insert_of_closure_eq_subset_closure {M : Matroid α} {u v : α} {J R : Set α}
    (hB : M.IsBase (insert u R)) (huR : u ∉ R) (hvE : v ∈ M.E) (hvR : v ∉ R)
    (hJR : J ⊆ M.closure R)
    (hcl : M.closure (insert u J) = M.closure (insert v J)) :
    M.IsBase (insert v R) := by
  have hR_ind : M.Indep R := hB.indep.subset (Set.subset_insert u R)
  have hR_E : R ⊆ M.E := hR_ind.subset_ground
  have huE : u ∈ M.E := hB.subset_ground (Set.mem_insert u R)
  have hu_ncl : u ∉ M.closure R :=
    (hR_ind.insert_indep_iff_of_notMem huR).mp hB.indep |>.2
  have hJE : J ⊆ M.E := hJR.trans (M.closure_subset_ground R)
  have hu_in_vJ : u ∈ M.closure (insert v J) := by
    rw [← hcl]
    exact M.subset_closure (insert u J) (Set.insert_subset huE hJE) (Set.mem_insert u J)
  have hv_ncl : v ∉ M.closure R := by
    intro hvcl
    have hsub : insert v J ⊆ M.closure R := Set.insert_subset hvcl hJR
    exact hu_ncl (M.closure_closure R ▸ M.closure_subset_closure hsub hu_in_vJ)
  have hv_ind : M.Indep (insert v R) :=
    (hR_ind.insert_indep_iff_of_notMem hvR).mpr ⟨hvE, hv_ncl⟩
  have hspan : insert u R ⊆ M.closure (insert v R) := by
    intro x hx
    rcases hx with rfl | hxR
    · have hsub : insert v J ⊆ M.closure (insert v R) := by
        intro y hy
        rcases hy with hy_eq | hyJ
        · rw [hy_eq]
          exact M.subset_closure (insert v R) (Set.insert_subset hvE hR_E) (Set.mem_insert v R)
        · exact M.closure_subset_closure (Set.subset_insert v R) (hJR hyJ)
      exact M.closure_closure (insert v R) ▸ M.closure_subset_closure hsub hu_in_vJ
    · exact M.subset_closure (insert v R) (Set.insert_subset hvE hR_E) (Set.mem_insert_of_mem v hxR)
  have hcl_eq : M.closure (insert v R) = M.E := by
    refine Set.Subset.antisymm (M.closure_subset_ground _) ?_
    rw [← hB.closure_eq]
    exact M.closure_closure (insert v R) ▸ M.closure_subset_closure hspan
  exact hv_ind.isBase_of_spanning ⟨hcl_eq, Set.insert_subset hvE hR_E⟩

omit [Fintype α] in
/-- Iterated closure-preserving swap over a `Finset`. -/
lemma isBase_swap_finset_of_closure_eq {M : Matroid α} {k : ℕ}
    (u v : Fin k → α) (J : Set α) (T : Finset (Fin k))
    (hu_inj : Function.Injective u) (hv_inj : Function.Injective v)
    (hdisj_uv : ∀ s t, u s ≠ v t)
    {B : Set α} (hB : M.IsBase B)
    (huB : ∀ t ∈ T, u t ∈ B)
    (hvB : ∀ t ∈ T, v t ∈ M.E \ B)
    (hJ_cl : J ⊆ M.closure (B \ (u '' (T : Set (Fin k)))))
    (hcl : ∀ t ∈ T, M.closure (insert (u t) J) = M.closure (insert (v t) J)) :
    M.IsBase ((B \ (u '' (T : Set (Fin k)))) ∪ (v '' (T : Set (Fin k)))) := by
  induction T using Finset.induction_on with
  | empty =>
    simpa using hB
  | @insert t₀ S ht₀ ih =>
    have hB_S : M.IsBase ((B \ (u '' (S : Set (Fin k)))) ∪ (v '' (S : Set (Fin k)))) := by
      apply ih
      · intro t ht; exact huB t (Finset.mem_insert_of_mem ht)
      · intro t ht; exact hvB t (Finset.mem_insert_of_mem ht)
      · refine hJ_cl.trans (M.closure_subset_closure ?_)
        intro x ⟨hxB, hnx⟩
        refine ⟨hxB, ?_⟩
        rintro ⟨t, ht, rfl⟩
        exact hnx ⟨t, Finset.mem_insert_of_mem ht, rfl⟩
      · intro t ht; exact hcl t (Finset.mem_insert_of_mem ht)
    let B' := (B \ (u '' (S : Set (Fin k)))) ∪ (v '' (S : Set (Fin k)))
    let R := B' \ {u t₀}
    have hut0_B' : u t₀ ∈ B' := by
      left
      refine ⟨huB t₀ (Finset.mem_insert_self t₀ S), ?_⟩
      rintro ⟨t, ht, heq⟩
      exact ht₀ ((hu_inj heq) ▸ ht)
    have hB'_eq : insert (u t₀) R = B' := by
      ext x; simp only [R, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
      constructor
      · rintro (rfl | ⟨hx, _⟩); exact hut0_B'; exact hx
      · intro hx; by_cases h : x = u t₀; exact Or.inl h; exact Or.inr ⟨hx, h⟩
    have hvt0_R : v t₀ ∉ R := by
      rintro ⟨hx | ⟨t, ht, heq⟩, _⟩
      · exact (hvB t₀ (Finset.mem_insert_self t₀ S)).2 hx.1
      · exact ht₀ ((hv_inj heq) ▸ ht)
    have hJR : J ⊆ M.closure R := by
      refine hJ_cl.trans (M.closure_subset_closure ?_)
      intro x ⟨hxB, hnx⟩
      refine ⟨Or.inl ⟨hxB, ?_⟩, ?_⟩
      · rintro ⟨t, ht, rfl⟩
        exact hnx ⟨t, Finset.mem_insert_of_mem ht, rfl⟩
      · intro hxeq
        exact hnx ⟨t₀, Finset.mem_insert_self t₀ S, hxeq.symm⟩
    have hB_next : M.IsBase (insert (v t₀) R) :=
      isBase_insert_of_closure_eq_subset_closure (hB'_eq.symm ▸ hB_S)
        (by simp [R])
        (hvB t₀ (Finset.mem_insert_self t₀ S)).1
        hvt0_R hJR
        (hcl t₀ (Finset.mem_insert_self t₀ S))
    have heq_final : insert (v t₀) R =
        (B \ (u '' ((insert t₀ S : Finset (Fin k)) : Set (Fin k)))) ∪
          (v '' ((insert t₀ S : Finset (Fin k)) : Set (Fin k))) := by
      ext x
      simp only [R, B', Set.mem_insert_iff, Set.mem_sdiff, Set.mem_union,
        Set.mem_singleton_iff, Set.mem_image, Finset.coe_insert]
      constructor
      · rintro (rfl | ⟨⟨hxB, hnu⟩ | ⟨t, ht, rfl⟩, hne⟩)
        · exact Or.inr ⟨t₀, Or.inl rfl, rfl⟩
        · left
          refine ⟨hxB, ?_⟩
          rintro ⟨t, rfl | ht, rfl⟩
          · exact hne rfl
          · exact hnu ⟨t, ht, rfl⟩
        · exact Or.inr ⟨t, Or.inr ht, rfl⟩
      · rintro (⟨hxB, hnu⟩ | ⟨t, rfl | ht, rfl⟩)
        · right
          refine ⟨Or.inl ⟨hxB, ?_⟩, ?_⟩
          · rintro ⟨t, ht, rfl⟩; exact hnu ⟨t, Or.inr ht, rfl⟩
          · intro h; exact hnu ⟨t₀, Or.inl rfl, h.symm⟩
        · exact Or.inl rfl
        · right
          exact ⟨Or.inr ⟨t, ht, rfl⟩, (hdisj_uv t₀ t).symm⟩
    rwa [← heq_final]

omit [Fintype α] in
/-- Single-matroid general-`k` lemma for a chordless cycle with `|C₁ \ C₂| = 1`
(all `k ≥ 1`, all ranks `r ≥ k + 1`, all matroids including non-representable ones). -/
lemma chordless_cycle_single_matroid {M : Matroid α} {k : ℕ}
    {I : Set α} {a b : Fin k → α} {d e : α}
    (ha_inj : Function.Injective a) (hb_inj : Function.Injective b)
    (haI : ∀ t, a t ∉ I) (hbI : ∀ t, b t ∉ I)
    (hab : ∀ s t, a s ≠ b t)
    (hdI : d ∉ I) (heI : e ∉ I) (hde : d ≠ e)
    (hda : ∀ t, d ≠ a t) (hdb : ∀ t, d ≠ b t)
    (hea : ∀ t, e ≠ a t) (heb : ∀ t, e ≠ b t)
    (hC1 : M.IsBase (insert d (Set.range a ∪ I)))
    (hC2 : M.IsBase (insert e (Set.range a ∪ I)))
    (hmatch : ∀ s t : Fin k, M.IsBase (insert (b s) (insert d (Set.range a ∪ I) \ {a t})) ↔ s = t) :
    M.IsBase (insert d (Set.range b ∪ I)) ∧
    (∀ i : Fin k,
      a i ∈ M.fundCircuit e (insert d (Set.range a ∪ I)) →
      d ∈ M.fundCircuit (b i) (insert d (Set.range a ∪ I)) →
      ∀ AP : Finset (Fin k), i ∈ AP →
        M.IsBase (insert d (insert e ((a '' ((APᶜ : Finset (Fin k)) : Set (Fin k)) : Set α) ∪
          (b '' ((AP.erase i : Finset (Fin k)) : Set (Fin k)) : Set α) ∪ I))) ∧
        M.IsBase ((a '' ((AP : Finset (Fin k)) : Set (Fin k)) : Set α) ∪
          (b '' (((AP.erase i)ᶜ : Finset (Fin k)) : Set (Fin k)) : Set α) ∪ I)) ∧
    (M.IsBase (insert e (Set.range b ∪ I)) ∨
      ∃ i : Fin k,
        a i ∈ M.fundCircuit e (insert d (Set.range a ∪ I)) ∧
        d ∈ M.fundCircuit (b i) (insert d (Set.range a ∪ I))) := by
  let C₁ : Set α := insert d (Set.range a ∪ I)
  have hdE : d ∈ M.E := hC1.subset_ground (Set.mem_insert d _)
  have heE : e ∈ M.E := hC2.subset_ground (Set.mem_insert e _)
  have haE : ∀ t, a t ∈ M.E := fun t => hC1.subset_ground (Or.inr (Or.inl ⟨t, rfl⟩))
  have hbE : ∀ t, b t ∈ M.E := fun t =>
    ((hmatch t t).mpr rfl).subset_ground (Set.mem_insert (b t) _)
  have hIE : I ⊆ M.E := fun x hx => hC1.subset_ground (Or.inr (Or.inr hx))
  have hb_nC1 : ∀ t, b t ∉ C₁ := by
    intro t ht
    rcases ht with h | ⟨s, hs⟩ | h
    · exact hdb t h.symm
    · exact hab s t hs
    · exact hbI t h
  have he_nC1 : e ∉ C₁ := by
    intro ht
    rcases ht with h | ⟨s, hs⟩ | h
    · exact hde h.symm
    · exact hea s hs.symm
    · exact heI h
  have hK_circ : ∀ t, M.IsCircuit (M.fundCircuit (b t) C₁) := fun t =>
    hC1.indep.fundCircuit_isCircuit (hC1.closure_eq ▸ hbE t) (hb_nC1 t)
  have hKe_circ : M.IsCircuit (M.fundCircuit e C₁) :=
    hC1.indep.fundCircuit_isCircuit (hC1.closure_eq ▸ heE) he_nC1
  have hK_sub : ∀ t, M.fundCircuit (b t) C₁ ⊆ insert (b t) (insert (a t) (insert d I)) := by
    intro t x hx
    rcases M.fundCircuit_subset_insert (b t) C₁ hx with rfl | hxC1
    · exact Set.mem_insert _ _
    · rcases hxC1 with rfl | ⟨s, rfl⟩ | hxI
      · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
      · by_cases hst : s = t
        · subst hst; exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
        · exfalso
          exact not_mem_fundCircuit_of_not_isBase hC1 (hbE t) (hb_nC1 t)
            (Or.inr (Or.inl ⟨s, rfl⟩))
            (fun h => hst ((hmatch t s).mp h).symm) hx
      · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hxI))
  have h_d_B_I : M.IsBase (insert d (Set.range b ∪ I)) := by
    have huniq := isBase_of_unique_matching hC1 a b ha_inj hb_inj
      (fun t => Or.inr (Or.inl ⟨t, rfl⟩))
      (fun t => ⟨hbE t, hb_nC1 t⟩)
      (fun s t => hmatch s t)
    have heq : (C₁ \ Set.range a) ∪ Set.range b = insert d (Set.range b ∪ I) := by
      ext x
      simp only [C₁, Set.mem_union, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_range]
      constructor
      · rintro (⟨rfl | ⟨s, rfl⟩ | hxI, hna⟩ | ⟨t, rfl⟩)
        · exact Or.inl rfl
        · exact absurd ⟨s, rfl⟩ hna
        · exact Or.inr (Or.inr hxI)
        · exact Or.inr (Or.inl ⟨t, rfl⟩)
      · rintro (rfl | ⟨t, rfl⟩ | hxI)
        · exact Or.inl ⟨Or.inl rfl, fun ⟨s, hs⟩ => hda s hs.symm⟩
        · exact Or.inr ⟨t, rfl⟩
        · exact Or.inl ⟨Or.inr (Or.inr hxI), fun ⟨s, hs⟩ => haI s (hs ▸ hxI)⟩
    rwa [heq] at huniq
  have hcl_ab_d : ∀ t : Fin k,
      M.closure (insert (a t) (insert d I)) = M.closure (insert (b t) (insert d I)) := by
    intro t
    have hb_cl : b t ∈ M.closure (insert (a t) (insert d I)) := by
      have hmem := (hK_circ t).mem_closure_sdiff_singleton_of_mem (M.mem_fundCircuit (b t) C₁)
      refine M.closure_subset_closure (fun x hx => ?_) hmem
      have hxsub := hK_sub t hx.1
      rcases hxsub with rfl | rfl | rfl | hxI
      · exact absurd rfl hx.2
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
      · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hxI)
    have hind_a : M.Indep (insert (a t) (insert d I)) :=
      hC1.indep.subset (fun x hx => by
        rcases hx with rfl | rfl | hxI
        · exact Or.inr (Or.inl ⟨t, rfl⟩)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr hxI))
    have hind_b : M.Indep (insert (b t) (insert d I)) :=
      h_d_B_I.indep.subset (fun x hx => by
        rcases hx with rfl | rfl | hxI
        · exact Or.inr (Or.inl ⟨t, rfl⟩)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr hxI))
    exact (closure_insert_eq_of_mem_closure hind_b hind_a
      (by simp [(hdb t).symm, hbI t])
      (by simp [(hda t).symm, haI t]) hb_cl).symm
  have hcl_ab_I : ∀ t : Fin k, d ∉ M.fundCircuit (b t) C₁ →
      M.closure (insert (a t) I) = M.closure (insert (b t) I) := by
    intro t hd_n
    have hb_cl : b t ∈ M.closure (insert (a t) I) := by
      have hmem := (hK_circ t).mem_closure_sdiff_singleton_of_mem (M.mem_fundCircuit (b t) C₁)
      refine M.closure_subset_closure (fun x hx => ?_) hmem
      have hxsub := hK_sub t hx.1
      rcases hxsub with rfl | rfl | rfl | hxI
      · exact absurd rfl hx.2
      · exact Set.mem_insert _ _
      · exact absurd hx.1 hd_n
      · exact Set.mem_insert_of_mem _ hxI
    have hind_a : M.Indep (insert (a t) I) :=
      hC1.indep.subset (fun x hx => by
        rcases hx with rfl | hxI
        · exact Or.inr (Or.inl ⟨t, rfl⟩)
        · exact Or.inr (Or.inr hxI))
    have hind_b : M.Indep (insert (b t) I) :=
      h_d_B_I.indep.subset (fun x hx => by
        rcases hx with rfl | hxI
        · exact Or.inr (Or.inl ⟨t, rfl⟩)
        · exact Or.inr (Or.inr hxI))
    exact (closure_insert_eq_of_mem_closure hind_b hind_a (hbI t) (haI t) hb_cl).symm
  refine ⟨h_d_B_I, ?_, ?_⟩
  · intro i hci hxi AP hiAP
    constructor
    · have h_Ci : M.IsBase (insert e (C₁ \ {a i})) := by
        have hind := (hC1.indep.mem_fundCircuit_iff (hC1.closure_eq ▸ heE) he_nC1).mp hci
        have hb := hC1.exchange_isBase_of_indep' (Or.inr (Or.inl ⟨i, rfl⟩)) he_nC1 hind
        rwa [← Set.insert_sdiff_singleton_comm (hea i)] at hb
      have hsw := isBase_swap_finset_of_closure_eq a b (insert d I) (AP.erase i)
        ha_inj hb_inj hab h_Ci
        (fun t ht => Or.inr ⟨Or.inr (Or.inl ⟨t, rfl⟩), fun h => (Finset.mem_erase.mp ht).1 (ha_inj h)⟩)
        (fun t _ => ⟨hbE t, fun h => by
          rcases h with h | ⟨h, _⟩
          · exact heb t h.symm
          · exact hb_nC1 t h⟩)
        (fun x hx => M.subset_closure _ (by
          intro y ⟨hy, _⟩
          rcases hy with rfl | ⟨hyC1, _⟩
          · exact heE
          · exact hC1.subset_ground hyC1)
          ⟨Or.inr ⟨by
            rcases hx with rfl | hxI
            · exact Or.inl rfl
            · exact Or.inr (Or.inr hxI),
            by
            rcases hx with rfl | hxI
            · exact hda i
            · exact fun h => haI i (h ▸ hxI)⟩,
          by
            rintro ⟨t, _, h⟩
            rcases hx with rfl | hxI
            · exact hda t h.symm
            · exact haI t (h ▸ hxI)⟩)
        (fun t _ => hcl_ab_d t)
      have heq_X : (insert e (C₁ \ {a i}) \ (a '' ((AP.erase i : Finset (Fin k)) : Set (Fin k)))) ∪
            (b '' ((AP.erase i : Finset (Fin k)) : Set (Fin k))) =
          insert d (insert e ((a '' ((APᶜ : Finset (Fin k)) : Set (Fin k)) : Set α) ∪
            (b '' ((AP.erase i : Finset (Fin k)) : Set (Fin k)) : Set α) ∪ I)) := by
        ext x
        simp only [C₁, Set.mem_union, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff,
          Set.mem_image, Set.mem_range, Finset.mem_coe, Finset.mem_erase, Finset.mem_compl]
        constructor
        · rintro (⟨rfl | ⟨rfl | ⟨t, rfl⟩ | hxI, hne⟩, hna⟩ | ⟨t, ht, rfl⟩)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
          · have htAP : t ∉ AP := by
              intro hmem
              by_cases hti : t = i
              · exact hne (hti ▸ rfl)
              · exact hna ⟨t, ⟨hti, hmem⟩, rfl⟩
            exact Or.inr (Or.inr (Or.inl (Or.inl ⟨t, htAP, rfl⟩)))
          · exact Or.inr (Or.inr (Or.inr hxI))
          · exact Or.inr (Or.inr (Or.inl (Or.inr ⟨t, ht, rfl⟩)))
        · rintro (rfl | rfl | (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) | hxI)
          · exact Or.inl ⟨Or.inr ⟨Or.inl rfl, hda i⟩, fun ⟨t, _, h⟩ => hda t h.symm⟩
          · exact Or.inl ⟨Or.inl rfl, fun ⟨t, _, h⟩ => hea t h.symm⟩
          · exact Or.inl ⟨Or.inr ⟨Or.inr (Or.inl ⟨t, rfl⟩), fun h => ht ((ha_inj h) ▸ hiAP)⟩,
              fun ⟨s, hs, h⟩ => ht ((ha_inj h) ▸ hs.2)⟩
          · exact Or.inr ⟨t, ht, rfl⟩
          · exact Or.inl ⟨Or.inr ⟨Or.inr (Or.inr hxI), fun h => haI i (h ▸ hxI)⟩,
              fun ⟨t, _, h⟩ => haI t (h ▸ hxI)⟩
      rwa [heq_X] at hsw
    · have h_Cd : M.IsBase (insert (b i) (Set.range a ∪ I)) := by
        have hsd : C₁ \ {d} = Set.range a ∪ I := by
          ext x
          simp only [C₁, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_union,
            Set.mem_range]
          constructor
          · rintro ⟨rfl | h, hne⟩; exact absurd rfl hne; exact h
          · intro h; refine ⟨Or.inr h, ?_⟩
            rcases h with ⟨t, rfl⟩ | hxI
            · exact (hda t).symm
            · exact fun hd => hdI (hd ▸ hxI)
        have hind := (hC1.indep.mem_fundCircuit_iff (hC1.closure_eq ▸ hbE i) (hb_nC1 i)).mp hxi
        have hb := hC1.exchange_isBase_of_indep' (Or.inl rfl) (hb_nC1 i) hind
        rw [← Set.insert_sdiff_singleton_comm (hdb i).symm, hsd] at hb
        exact hb
      have hd_cl_bi_ai : d ∈ M.closure (insert (b i) (insert (a i) I)) := by
        have hmem := (hK_circ i).mem_closure_sdiff_singleton_of_mem hxi
        refine M.closure_subset_closure (fun x hx => ?_) hmem
        have hxsub := hK_sub i hx.1
        rcases hxsub with rfl | rfl | rfl | hxI
        · exact Set.mem_insert _ _
        · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
        · exact absurd rfl hx.2
        · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hxI)
      have hsw := isBase_swap_finset_of_closure_eq a b (insert d I) APᶜ
        ha_inj hb_inj hab h_Cd
        (fun t _ => Or.inr (Or.inl ⟨t, rfl⟩))
        (fun t ht => ⟨hbE t, fun h => by
          rcases h with hbi | ⟨s, hs⟩ | hI
          · exact Finset.mem_compl.mp ht ((hb_inj hbi) ▸ hiAP)
          · exact hab s t hs
          · exact hbI t hI⟩)
        (fun x hx => by
          have hsub : insert (b i) (insert (a i) I) ⊆
              insert (b i) (Set.range a ∪ I) \ (a '' ((APᶜ : Finset (Fin k)) : Set (Fin k))) := by
            intro y hy
            rcases hy with rfl | rfl | hyI
            · exact ⟨Or.inl rfl, fun ⟨t, _, h⟩ => hab t i h⟩
            · exact ⟨Or.inr (Or.inl ⟨i, rfl⟩), fun ⟨t, ht, h⟩ =>
                Finset.mem_compl.mp ht ((ha_inj h) ▸ hiAP)⟩
            · exact ⟨Or.inr (Or.inr hyI), fun ⟨t, _, h⟩ => haI t (h ▸ hyI)⟩
          rcases hx with rfl | hxI
          · exact M.closure_subset_closure hsub hd_cl_bi_ai
          · exact M.subset_closure _ (by
              intro y ⟨hy, _⟩
              rcases hy with rfl | ⟨s, rfl⟩ | hyI
              · exact hbE i
              · exact haE s
              · exact hIE hyI) (hsub (Or.inr (Or.inr hxI))))
        (fun t _ => hcl_ab_d t)
      have heq_Y : (insert (b i) (Set.range a ∪ I) \ (a '' ((APᶜ : Finset (Fin k)) : Set (Fin k)))) ∪
            (b '' ((APᶜ : Finset (Fin k)) : Set (Fin k))) =
          (a '' ((AP : Finset (Fin k)) : Set (Fin k)) : Set α) ∪
            (b '' (((AP.erase i)ᶜ : Finset (Fin k)) : Set (Fin k)) : Set α) ∪ I := by
        ext x
        simp only [Set.mem_union, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_image,
          Set.mem_range, Finset.mem_coe, Finset.mem_compl, Finset.mem_erase]
        constructor
        · rintro (⟨rfl | ⟨t, rfl⟩ | hxI, hna⟩ | ⟨t, ht, rfl⟩)
          · exact Or.inl (Or.inr ⟨i, fun h => h.1 rfl, rfl⟩)
          · have htAP : t ∈ AP := by
              by_contra hnm; exact hna ⟨t, hnm, rfl⟩
            exact Or.inl (Or.inl ⟨t, htAP, rfl⟩)
          · exact Or.inr hxI
          · exact Or.inl (Or.inr ⟨t, fun h => ht h.2, rfl⟩)
        · rintro ((⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) | hxI)
          · exact Or.inl ⟨Or.inr (Or.inl ⟨t, rfl⟩), fun ⟨s, hs, h⟩ => hs ((ha_inj h) ▸ ht)⟩
          · by_cases hti : t = i
            · subst hti; exact Or.inl ⟨Or.inl rfl, fun ⟨s, _, h⟩ => hab s t h⟩
            · exact Or.inr ⟨t, fun hmem => ht ⟨hti, hmem⟩, rfl⟩
          · exact Or.inl ⟨Or.inr (Or.inr hxI), fun ⟨s, _, h⟩ => haI s (h ▸ hxI)⟩
      rwa [heq_Y] at hsw
  · by_contra hnot
    push Not at hnot
    rcases hnot with ⟨hnJe, hnone⟩
    let S₁ : Finset (Fin k) := Finset.univ.filter (fun t => d ∈ M.fundCircuit (b t) C₁)
    let S₀ : Finset (Fin k) := Finset.univ.filter (fun t => d ∉ M.fundCircuit (b t) C₁)
    have h_Ke_sub : M.fundCircuit e C₁ ⊆ insert e (insert d ((a '' (S₀ : Set (Fin k))) ∪ I)) := by
      intro x hx
      rcases M.fundCircuit_subset_insert e C₁ hx with rfl | hxC1
      · exact Set.mem_insert _ _
      · rcases hxC1 with rfl | ⟨t, rfl⟩ | hxI
        · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
        · have ht_n1 : d ∉ M.fundCircuit (b t) C₁ := fun hd_in => hnone t hx hd_in
          exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Or.inl ⟨t, by simp [S₀, ht_n1], rfl⟩))
        · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Or.inr hxI))
    have hd_Ke : d ∈ M.fundCircuit e C₁ := by
      apply mem_fundCircuit_of_isBase hC1 heE he_nC1 (Set.mem_insert d _)
      have heq : insert e (C₁ \ {d}) = insert e (Set.range a ∪ I) := by
        ext x
        simp only [C₁, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_union,
          Set.mem_range]
        constructor
        · rintro (rfl | ⟨rfl | h, hne⟩)
          · exact Or.inl rfl
          · exact absurd rfl hne
          · exact Or.inr h
        · rintro (rfl | h)
          · exact Or.inl rfl
          · refine Or.inr ⟨Or.inr h, ?_⟩
            rcases h with ⟨t, rfl⟩ | hxI
            · exact (hda t).symm
            · exact fun hd => hdI (hd ▸ hxI)
      rwa [heq]
    have hB1 : M.IsBase ((insert e (Set.range a ∪ I) \ (a '' (S₀ : Set (Fin k)))) ∪
        (b '' (S₀ : Set (Fin k)))) := by
      apply isBase_swap_finset_of_closure_eq a b I S₀ ha_inj hb_inj hab hC2
      · intro t _; exact Or.inr (Or.inl ⟨t, rfl⟩)
      · intro t _; exact ⟨hbE t, fun h => by
          rcases h with h | ⟨s, hs⟩ | h
          · exact heb t h.symm
          · exact hab s t hs
          · exact hbI t h⟩
      · intro x hx
        exact M.subset_closure _ (by
          intro y ⟨hy, _⟩
          rcases hy with rfl | ⟨s, rfl⟩ | hyI
          · exact heE
          · exact haE s
          · exact hIE hyI)
          ⟨Or.inr (Or.inr hx), fun ⟨t, _, h⟩ => haI t (h ▸ hx)⟩
      · intro t ht
        exact hcl_ab_I t (Finset.mem_filter.mp ht).2
    let B₁ := (insert e (Set.range a ∪ I) \ (a '' (S₀ : Set (Fin k)))) ∪ (b '' (S₀ : Set (Fin k)))
    have hd_cl_rest : d ∈ M.closure (B₁ \ (a '' (S₁ : Set (Fin k)))) := by
      have hd_cl_aS0 : d ∈ M.closure (insert e ((a '' (S₀ : Set (Fin k))) ∪ I)) := by
        have hmem := hKe_circ.mem_closure_sdiff_singleton_of_mem hd_Ke
        refine M.closure_subset_closure (fun x hx => ?_) hmem
        have hxsub := h_Ke_sub hx.1
        rcases hxsub with rfl | rfl | hxS0 | hxI
        · exact Set.mem_insert _ _
        · exact absurd rfl hx.2
        · exact Set.mem_insert_of_mem _ (Or.inl hxS0)
        · exact Set.mem_insert_of_mem _ (Or.inr hxI)
      have hsub_cl : insert e ((a '' (S₀ : Set (Fin k))) ∪ I) ⊆
          M.closure (B₁ \ (a '' (S₁ : Set (Fin k)))) := by
        intro x hx
        have hrest_E : B₁ \ (a '' (S₁ : Set (Fin k))) ⊆ M.E := by
          intro y ⟨hy, _⟩
          rcases hy with ⟨hy2, _⟩ | ⟨t, _, rfl⟩
          · exact hC2.subset_ground hy2
          · exact hbE t
        rcases hx with rfl | ⟨t, ht, rfl⟩ | hxI
        · exact M.subset_closure _ hrest_E
            ⟨Or.inl ⟨Or.inl rfl, fun ⟨s, _, h⟩ => hea s h.symm⟩,
             fun ⟨s, _, h⟩ => hea s h.symm⟩
        · have hcl_t := hcl_ab_I t (Finset.mem_filter.mp ht).2
          have hat_in : a t ∈ M.closure (insert (b t) I) := by
            rw [← hcl_t]
            exact M.subset_closure _ (Set.insert_subset (haE t) hIE) (Set.mem_insert _ _)
          refine M.closure_subset_closure (fun y hy => ?_) hat_in
          rcases hy with rfl | hyI
          · exact ⟨Or.inr ⟨t, ht, rfl⟩, fun ⟨s, _, h⟩ => hab s t h⟩
          · exact ⟨Or.inl ⟨Or.inr (Or.inr hyI), fun ⟨s, _, h⟩ => haI s (h ▸ hyI)⟩,
                   fun ⟨s, _, h⟩ => haI s (h ▸ hyI)⟩
        · exact M.subset_closure _ hrest_E
            ⟨Or.inl ⟨Or.inr (Or.inr hxI), fun ⟨s, _, h⟩ => haI s (h ▸ hxI)⟩,
             fun ⟨s, _, h⟩ => haI s (h ▸ hxI)⟩
      exact M.closure_closure _ ▸ M.closure_subset_closure hsub_cl hd_cl_aS0
    have hB2 : M.IsBase ((B₁ \ (a '' (S₁ : Set (Fin k)))) ∪ (b '' (S₁ : Set (Fin k)))) := by
      apply isBase_swap_finset_of_closure_eq a b (insert d I) S₁ ha_inj hb_inj hab hB1
      · intro t ht
        left
        refine ⟨Or.inr (Or.inl ⟨t, rfl⟩), ?_⟩
        rintro ⟨s, hs, heq⟩
        exact (Finset.mem_filter.mp hs).2 ((ha_inj heq) ▸ (Finset.mem_filter.mp ht).2)
      · intro t ht
        refine ⟨hbE t, ?_⟩
        rintro (⟨h, _⟩ | ⟨s, hs, heq⟩)
        · rcases h with h | ⟨s, hs⟩ | h
          · exact heb t h.symm
          · exact hab s t hs
          · exact hbI t h
        · exact (Finset.mem_filter.mp hs).2 ((hb_inj heq) ▸ (Finset.mem_filter.mp ht).2)
      · intro x hx
        rcases hx with rfl | hxI
        · exact hd_cl_rest
        · exact M.subset_closure _ (by
            intro y ⟨hy, _⟩
            rcases hy with ⟨hy2, _⟩ | ⟨t, _, rfl⟩
            · exact hC2.subset_ground hy2
            · exact hbE t)
            ⟨Or.inl ⟨Or.inr (Or.inr hxI), fun ⟨s, _, h⟩ => haI s (h ▸ hxI)⟩,
             fun ⟨s, _, h⟩ => haI s (h ▸ hxI)⟩
      · intro t _; exact hcl_ab_d t
    have heq_final : (B₁ \ (a '' (S₁ : Set (Fin k)))) ∪ (b '' (S₁ : Set (Fin k))) =
        insert e (Set.range b ∪ I) := by
      ext x
      simp only [B₁, S₁, S₀, Set.mem_union, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_image,
        Set.mem_range, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (⟨⟨rfl | ⟨t, rfl⟩ | hxI, hn0⟩ | ⟨t, _, rfl⟩, hn1⟩ | ⟨t, _, rfl⟩)
        · exact Or.inl rfl
        · by_cases hd_in : d ∈ M.fundCircuit (b t) C₁
          · exact absurd ⟨t, hd_in, rfl⟩ hn1
          · exact absurd ⟨t, hd_in, rfl⟩ hn0
        · exact Or.inr (Or.inr hxI)
        · exact Or.inr (Or.inl ⟨t, rfl⟩)
        · exact Or.inr (Or.inl ⟨t, rfl⟩)
      · rintro (rfl | ⟨t, rfl⟩ | hxI)
        · exact Or.inl ⟨Or.inl ⟨Or.inl rfl, fun ⟨s, _, h⟩ => hea s h.symm⟩,
            fun ⟨s, _, h⟩ => hea s h.symm⟩
        · by_cases hd_in : d ∈ M.fundCircuit (b t) C₁
          · exact Or.inr ⟨t, hd_in, rfl⟩
          · exact Or.inl ⟨Or.inr ⟨t, hd_in, rfl⟩, fun ⟨s, _, h⟩ => hab s t h⟩
        · exact Or.inl ⟨Or.inl ⟨Or.inr (Or.inr hxI), fun ⟨s, _, h⟩ => haI s (h ▸ hxI)⟩,
            fun ⟨s, _, h⟩ => haI s (h ▸ hxI)⟩
    exact hnJe (heq_final ▸ hB2)

/-- Full general-`k` theorem (ALL `k ≥ 1`, ALL ranks `r ≥ k + 1`, ALL matroids including
non-representable ones): if `C₁ = insert d (range a ∪ I)` and `C₂ = insert e (range a ∪ I)`
are common bases minimizing `|C₁ ∩ C₂|`, then `H(C₁, C₂)` has NO chordless `2k`-cycle
`a 0 → b 0 → a 1 → b 1 → … → a (k-1) → b (k-1) → a 0`. -/
theorem no_chordless_cycle_of_diff_one {M₁ M₂ : Matroid α} {k : ℕ} (hk : 0 < k)
    {I : Set α} {a b : Fin k → α} {d e : α}
    (hmin : ∀ X Y, M₁.IsBase X → M₂.IsBase X → M₁.IsBase Y → M₂.IsBase Y →
      (Finset.univ.filter (fun x => x ∈ insert d (Set.range a ∪ I) ∩
          insert e (Set.range a ∪ I))).card ≤
      (Finset.univ.filter (fun x => x ∈ X ∩ Y)).card)
    (ha_inj : Function.Injective a) (hb_inj : Function.Injective b)
    (haI : ∀ t, a t ∉ I) (hbI : ∀ t, b t ∉ I)
    (hab : ∀ s t, a s ≠ b t)
    (hdI : d ∉ I) (heI : e ∉ I) (hde : d ≠ e)
    (hda : ∀ t, d ≠ a t) (hdb : ∀ t, d ≠ b t)
    (hea : ∀ t, e ≠ a t) (heb : ∀ t, e ≠ b t)
    (hC11 : M₁.IsBase (insert d (Set.range a ∪ I)))
    (hC12 : M₂.IsBase (insert d (Set.range a ∪ I)))
    (hC21 : M₁.IsBase (insert e (Set.range a ∪ I)))
    (hC22 : M₂.IsBase (insert e (Set.range a ∪ I)))
    (hmatch₁ : ∀ s t : Fin k, M₁.IsBase (insert (b s) (insert d (Set.range a ∪ I) \ {a t})) ↔ s = t)
    (hmatch₂ : ∀ s t : Fin k,
      M₂.IsBase (insert (b ⟨(s.val + 1) % k, Nat.mod_lt _ hk⟩) (insert e (Set.range a ∪ I) \ {a t})) ↔ s = t) :
    False := by
  let shift : Fin k → Fin k := fun s => ⟨(s.val + 1) % k, Nat.mod_lt _ hk⟩
  let b' : Fin k → α := fun s => b (shift s)
  have hshift_val : ∀ s : Fin k, (shift s).val = (s.val + 1) % k := fun _ => rfl
  have hshift_inj : Function.Injective shift := by
    intro s t h
    have hval : (s.val + 1) % k = (t.val + 1) % k := congrArg Fin.val h
    ext
    have hs := s.isLt
    have ht := t.isLt
    have h1 : (s.val + 1) % k = if s.val + 1 < k then s.val + 1 else 0 := by
      split_ifs with hlt
      · exact Nat.mod_eq_of_lt hlt
      · have heq : s.val + 1 = k := by omega
        rw [heq, Nat.mod_self]
    have h2 : (t.val + 1) % k = if t.val + 1 < k then t.val + 1 else 0 := by
      split_ifs with hlt
      · exact Nat.mod_eq_of_lt hlt
      · have heq : t.val + 1 = k := by omega
        rw [heq, Nat.mod_self]
    rw [h1, h2] at hval
    split_ifs at hval <;> omega
  have hb'_inj : Function.Injective b' := hb_inj.comp hshift_inj
  have hpred_shift : ∀ t : Fin k, shift ⟨(t.val + k - 1) % k, Nat.mod_lt _ hk⟩ = t := by
    intro t; ext; dsimp [shift]
    have ht := t.isLt
    by_cases h0 : t.val = 0
    · have h1 : (t.val + k - 1) % k = k - 1 := by
        rw [h0]; simp [Nat.mod_eq_of_lt (show k - 1 < k by omega)]
      rw [h1, show k - 1 + 1 = k by omega, Nat.mod_self, h0]
    · have h1 : (t.val + k - 1) % k = t.val - 1 := by
        have : t.val + k - 1 = k + (t.val - 1) := by omega
        rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      rw [h1, show t.val - 1 + 1 = t.val by omega, Nat.mod_eq_of_lt ht]
  have hb'_range : Set.range b' = Set.range b := by
    ext x
    simp only [Set.mem_range, b']
    constructor
    · rintro ⟨s, rfl⟩; exact ⟨shift s, rfl⟩
    · rintro ⟨t, rfl⟩
      exact ⟨⟨(t.val + k - 1) % k, Nat.mod_lt _ hk⟩, by rw [hpred_shift]⟩
  have hM1 := chordless_cycle_single_matroid ha_inj hb_inj haI hbI hab hdI heI hde hda hdb hea heb
    hC11 hC21 hmatch₁
  have hM2 := chordless_cycle_single_matroid ha_inj hb'_inj haI (fun t => hbI (shift t))
    (fun s t => hab s (shift t)) heI hdI hde.symm hea (fun t => heb (shift t))
    hda (fun t => hdb (shift t)) hC22 hC12 hmatch₂
  have hcontra : ∀ {X Y : Set α}, M₁.IsBase X → M₂.IsBase X → M₁.IsBase Y → M₂.IsBase Y →
      X ∩ Y ⊆ I → False := by
    intro X Y hX1 hX2 hY1 hY2 hsub
    have hss : Finset.univ.filter (fun x => x ∈ X ∩ Y) ⊂
        Finset.univ.filter (fun x => x ∈ insert d (Set.range a ∪ I) ∩
          insert e (Set.range a ∪ I)) := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨?_, ?_⟩
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_inter_iff,
          Set.mem_insert_iff, Set.mem_union] at hx ⊢
        exact ⟨Or.inr (Or.inr (hsub hx)), Or.inr (Or.inr (hsub hx))⟩
      · intro heq
        let i0 : Fin k := ⟨0, hk⟩
        have hmem : a i0 ∈ Finset.univ.filter (fun x => x ∈ insert d (Set.range a ∪ I) ∩
            insert e (Set.range a ∪ I)) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_inter_iff,
            Set.mem_insert_iff, Set.mem_union, Set.mem_range]
          exact ⟨Or.inr (Or.inl ⟨i0, rfl⟩), Or.inr (Or.inl ⟨i0, rfl⟩)⟩
        rw [← heq] at hmem
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        exact haI i0 (hsub hmem)
    exact Nat.not_lt_of_ge (hmin X Y hX1 hX2 hY1 hY2) (Finset.card_lt_card hss)
  rcases hM1.2.2 with h1_Je | ⟨i, hci1, hxi1⟩
  · have h2_Je : M₂.IsBase (insert e (Set.range b ∪ I)) := by
      have := hM2.1; rwa [hb'_range] at this
    exact hcontra hC11 hC12 h1_Je h2_Je (by
      intro x ⟨hx1, hx2⟩
      rcases hx1 with rfl | ⟨t, rfl⟩ | hxI
      · rcases hx2 with h | ⟨s, hs⟩ | h
        · exact absurd h hde
        · exact absurd hs.symm (hdb s)
        · exact absurd h hdI
      · rcases hx2 with h | ⟨s, hs⟩ | h
        · exact absurd h (hea t).symm
        · exact absurd hs.symm (hab t s)
        · exact absurd h (haI t)
      · exact hxI)
  rcases hM2.2.2 with h2_Jd | ⟨j, hcj2, hxj2⟩
  · have h2_Jd' : M₂.IsBase (insert d (Set.range b ∪ I)) := by rwa [hb'_range] at h2_Jd
    exact hcontra hC21 hC22 hM1.1 h2_Jd' (by
      intro x ⟨hx1, hx2⟩
      rcases hx1 with rfl | ⟨t, rfl⟩ | hxI
      · rcases hx2 with h | ⟨s, hs⟩ | h
        · exact absurd h hde.symm
        · exact absurd hs.symm (heb s)
        · exact absurd h heI
      · rcases hx2 with h | ⟨s, hs⟩ | h
        · exact absurd h (hda t).symm
        · exact absurd hs.symm (hab t s)
        · exact absurd h (haI t)
      · exact hxI)
  let dist : Fin k → ℕ := fun t => if i.val ≤ t.val then t.val - i.val else t.val + k - i.val
  let AP : Finset (Fin k) := Finset.univ.filter (fun t => dist t ≤ dist j)
  have hdist_lt : ∀ t : Fin k, dist t < k := by
    intro t; dsimp [dist]; have := t.isLt; have := i.isLt; split_ifs <;> omega
  have hdist_zero : ∀ t : Fin k, dist t = 0 ↔ t = i := by
    intro t; dsimp [dist]; have := t.isLt; have := i.isLt
    constructor
    · intro h; ext; split_ifs at h <;> omega
    · rintro rfl; simp
  have hdist_shift : ∀ s : Fin k, dist (shift s) = if dist s + 1 < k then dist s + 1 else 0 := by
    intro s; dsimp [dist, shift]
    have hs := s.isLt; have hi := i.isLt
    have hmod : (s.val + 1) % k = if s.val + 1 < k then s.val + 1 else 0 := by
      split_ifs with hlt
      · exact Nat.mod_eq_of_lt hlt
      · rw [show s.val + 1 = k by omega, Nat.mod_self]
    simp only [hmod]
    split_ifs <;> omega
  have hiAP : i ∈ AP := by
    simp only [AP, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [(hdist_zero i).mpr rfl]; exact Nat.zero_le _
  have hjAP : j ∈ AP := by
    simp only [AP, Finset.mem_filter, Finset.mem_univ, true_and]
    exact le_rfl
  obtain ⟨hX1, hY1⟩ := hM1.2.1 i hci1 hxi1 AP hiAP
  obtain ⟨hX2, hY2⟩ := hM2.2.1 j hcj2 hxj2 AP hjAP
  have hshift_AP : shift '' ((AP.erase j : Finset (Fin k)) : Set (Fin k)) =
      ((AP.erase i : Finset (Fin k)) : Set (Fin k)) := by
    ext t
    simp only [Set.mem_image, Finset.mem_coe, Finset.mem_erase, AP, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨s, ⟨hsj, hs_le⟩, rfl⟩
      have hs_lt : dist s < dist j := lt_of_le_of_ne hs_le (fun heq => hsj (by
        dsimp [dist] at heq; ext; have := s.isLt; have := j.isLt; have := i.isLt
        split_ifs at heq <;> omega))
      have hj_lt : dist j < k := hdist_lt j
      have hds := hdist_shift s
      have hlt_k : dist s + 1 < k := by omega
      rw [if_pos hlt_k] at hds
      refine ⟨?_, by omega⟩
      intro hti
      have := (hdist_zero (shift s)).mpr hti
      omega
    · rintro ⟨hti, ht_le⟩
      let s : Fin k := ⟨(t.val + k - 1) % k, Nat.mod_lt _ hk⟩
      have hs_eq : shift s = t := hpred_shift t
      have hds := hdist_shift s
      rw [hs_eq] at hds
      have hdt_pos : 0 < dist t := Nat.pos_of_ne_zero (fun h0 => hti ((hdist_zero t).mp h0))
      have hs_lt_k : dist s + 1 < k := by
        by_contra hge
        rw [if_neg hge] at hds; omega
      rw [if_pos hs_lt_k] at hds
      refine ⟨s, ⟨?_, by omega⟩, hs_eq⟩
      intro hsj; subst hsj; omega
  have hb'_erase : (b' '' ((AP.erase j : Finset (Fin k)) : Set (Fin k))) =
      (b '' ((AP.erase i : Finset (Fin k)) : Set (Fin k))) := by
    change (b ∘ shift) '' _ = _
    rw [Set.image_comp, hshift_AP]
  have hb'_compl : (b' '' (((AP.erase j)ᶜ : Finset (Fin k)) : Set (Fin k))) =
      (b '' (((AP.erase i)ᶜ : Finset (Fin k)) : Set (Fin k))) := by
    change (b ∘ shift) '' _ = _
    rw [Set.image_comp]
    congr 1
    ext t
    simp only [Set.mem_image, Finset.mem_coe, Finset.mem_compl]
    constructor
    · rintro ⟨s, hs, rfl⟩
      intro ht
      rw [← Finset.mem_coe, ← hshift_AP] at ht
      rcases ht with ⟨s', hs', heq⟩
      exact hs ((hshift_inj heq) ▸ hs')
    · intro ht
      let s : Fin k := ⟨(t.val + k - 1) % k, Nat.mod_lt _ hk⟩
      have hs_eq : shift s = t := hpred_shift t
      refine ⟨s, ?_, hs_eq⟩
      intro hs
      apply ht
      rw [← Finset.mem_coe, ← hshift_AP]
      exact ⟨s, hs, hs_eq⟩
  rw [hb'_erase, Set.insert_comm e d _] at hX2
  rw [hb'_compl] at hY2
  apply hcontra hX1 hX2 hY1 hY2
  intro x ⟨hx1, hx2⟩
  simp only [Set.mem_insert_iff, Set.mem_union, Set.mem_image, Finset.mem_coe,
    Finset.mem_compl, Finset.mem_erase] at hx1 hx2
  rcases hx1 with rfl | rfl | (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) | hxI
  · rcases hx2 with (⟨s, _, h⟩ | ⟨s, _, h⟩) | h
    · exact absurd h (hda s).symm
    · exact absurd h (hdb s).symm
    · exact absurd h hdI
  · rcases hx2 with (⟨s, _, h⟩ | ⟨s, _, h⟩) | h
    · exact absurd h (hea s).symm
    · exact absurd h (heb s).symm
    · exact absurd h heI
  · rcases hx2 with (⟨s, hs, h⟩ | ⟨s, _, h⟩) | h
    · exact absurd ((ha_inj h) ▸ hs) ht
    · exact absurd h.symm (hab t s)
    · exact absurd h (haI t)
  · rcases hx2 with (⟨s, _, h⟩ | ⟨s, hs, h⟩) | h
    · exact absurd h (hab s t)
    · exact absurd ((hb_inj h) ▸ ht) hs
    · exact absurd h (hbI t)
  · exact hxI

/-! ### Shortest-cycle extraction and full `|C₁ \ C₂| = 1` Dütting–Végh theorem -/

omit [Fintype α] in
/-- From a closed `TransGen` chain of a bipartite relation `R` between disjoint sets `A, B`,
extract a shortest closed alternating cycle `a, b : Fin k → α` (`k > 0`) such that
`a` and `b` are injective, `R (a t) (b s) ↔ s = t`, and
`R (b (s+1 mod k)) (a t) ↔ s = t`. -/
lemma exists_shortest_chordless_cycle_of_transGen
    {A B : Set α} {R : α → α → Prop}
    (hdisj : Disjoint A B)
    (hbip : ∀ u v, R u v → (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A))
    (hcyc : ∃ x, Relation.TransGen R x x) :
    ∃ (k : ℕ) (hk : 0 < k) (a b : Fin k → α),
      Function.Injective a ∧ Function.Injective b ∧
      (∀ t, a t ∈ A) ∧ (∀ t, b t ∈ B) ∧
      (∀ s t : Fin k, R (a t) (b s) ↔ s = t) ∧
      (∀ s t : Fin k, R (b ⟨(s.val + 1) % k, Nat.mod_lt _ hk⟩) (a t) ↔ s = t) := by
  let IsCycle : ℕ → Prop := fun k =>
    ∃ (hk : 0 < k) (a b : Fin k → α),
      (∀ t, a t ∈ A) ∧ (∀ t, b t ∈ B) ∧
      (∀ t, R (a t) (b t)) ∧
      (∀ t, R (b ⟨(t.val + 1) % k, Nat.mod_lt _ hk⟩) (a t))
  have hwalk : ∀ u v, Relation.TransGen R u v →
      ∃ l : List α, l ≠ [] ∧
        (∀ i (hi : i < l.length),
          R (l[i]'hi) (if h : i + 1 < l.length then l[i + 1]'h else v)) ∧
        (∀ h0 : 0 < l.length, l[0]'h0 = u) := by
    intro u v huv
    induction huv with
    | single h =>
      refine ⟨[u], by simp, ?_, fun _ => by simp⟩
      intro i hi
      have : i = 0 := by simp at hi; omega
      subst this; simpa using h
    | @tail b c _ hbc ih =>
      obtain ⟨l, hne, hstep, hhead⟩ := ih
      refine ⟨l ++ [b], by simp, ?_, ?_⟩
      · intro i hi
        by_cases hlt : i < l.length
        · have h1 := hstep i hlt
          have hget : (l ++ [b])[i]'hi = l[i]'hlt := List.getElem_append_left hlt
          rw [hget]
          by_cases hlt1 : i + 1 < l.length
          · have hlt1' : i + 1 < (l ++ [b]).length := by simp; omega
            rw [dif_pos hlt1', List.getElem_append_left hlt1]
            rwa [dif_pos hlt1] at h1
          · have heq : i + 1 = l.length := by omega
            have hlt1' : i + 1 < (l ++ [b]).length := by simp; omega
            rw [dif_pos hlt1']
            have hget2 : (l ++ [b])[i + 1]'hlt1' = b := by
              rw [List.getElem_append_right (by omega)]; simp [heq]
            rw [hget2]
            rwa [dif_neg hlt1] at h1
        · have heq : i = l.length := by simp at hi; omega
          have hget : (l ++ [b])[i]'hi = b := by
            rw [List.getElem_append_right (by omega)]; simp [heq]
          have hnot : ¬ (i + 1 < (l ++ [b]).length) := by simp; omega
          rw [hget, dif_neg hnot]
          exact hbc
      · intro _
        have hpos : 0 < l.length := List.length_pos_of_ne_nil hne
        rw [List.getElem_append_left hpos]; exact hhead hpos
  have hex : ∃ k, IsCycle k := by
    obtain ⟨x, hx⟩ := hcyc
    obtain ⟨w, hw_ne, hw_step, hw_head⟩ := hwalk x x hx
    have hL_pos : 0 < w.length := List.length_pos_of_ne_nil hw_ne
    have hwrap : ∀ i (hi : i < w.length),
        R (w[i]'hi) (w[(i + 1) % w.length]'(Nat.mod_lt _ hL_pos)) := by
      intro i hi
      have h := hw_step i hi
      by_cases hlt : i + 1 < w.length
      · rw [dif_pos hlt] at h
        have hmod : (i + 1) % w.length = i + 1 := Nat.mod_eq_of_lt hlt
        simpa [hmod] using h
      · rw [dif_neg hlt] at h
        have hmod : (i + 1) % w.length = 0 := by
          rw [show i + 1 = w.length by omega, Nat.mod_self]
        simpa [hmod, hw_head hL_pos] using h
    have hnot_self : ∀ u, ¬ R u u := by
      intro u hu
      rcases hbip u u hu with ⟨hA, hB⟩ | ⟨hB, hA⟩
      · exact Set.disjoint_left.mp hdisj hA hB
      · exact Set.disjoint_left.mp hdisj hA hB
    have hL_ge2 : 2 ≤ w.length := by
      by_contra hlt
      have h1 : w.length = 1 := by omega
      have := hwrap 0 hL_pos
      have hmod : (0 + 1) % w.length = 0 := by rw [h1]
      simp only [hmod] at this
      exact hnot_self _ this
    have halt : ∀ i (hi : i < w.length),
        (w[i]'hi ∈ A ↔ w[0]'hL_pos ∈ A) ↔ i % 2 = 0 := by
      intro i hi
      induction i with
      | zero => simp
      | succ n ih =>
        have hn : n < w.length := by omega
        have hih := ih hn
        have hstep_n := hwrap n hn
        have hmod_n : (n + 1) % w.length = n + 1 := Nat.mod_eq_of_lt hi
        simp only [hmod_n] at hstep_n
        rcases hbip (w[n]'hn) (w[n + 1]'hi) hstep_n with ⟨hA, hB⟩ | ⟨hB, hA⟩
        · have hnotA : w[n + 1]'hi ∉ A := fun h => Set.disjoint_left.mp hdisj h hB
          have hn_even : (w[0]'hL_pos ∈ A) ↔ n % 2 = 0 := by simpa [hA] using hih
          constructor
          · intro h; simp only [hnotA, false_iff] at h
            have : ¬ (n % 2 = 0) := fun he => h (hn_even.mpr he); omega
          · intro h; simp only [hnotA, false_iff]
            intro h0; have := hn_even.mp h0; omega
        · have hnotA : w[n]'hn ∉ A := fun h => Set.disjoint_left.mp hdisj h hB
          have hn_odd : ¬ (w[0]'hL_pos ∈ A) ↔ n % 2 = 0 := by simpa [hnotA] using hih
          constructor
          · intro h; simp only [hA, true_iff] at h
            have : ¬ (n % 2 = 0) := fun he => hn_odd.mpr he h; omega
          · intro h; simp only [hA, true_iff]
            by_contra h0; have := hn_odd.mp h0; omega
    have hL_even : w.length % 2 = 0 := by
      have hlast := hwrap (w.length - 1) (by omega)
      have hmod0 : (w.length - 1 + 1) % w.length = 0 := by
        rw [show w.length - 1 + 1 = w.length by omega, Nat.mod_self]
      simp only [hmod0] at hlast
      have hp := halt (w.length - 1) (by omega)
      rcases hbip (w[w.length - 1]'(by omega)) (w[0]'hL_pos) hlast with ⟨hA, hB⟩ | ⟨hB, hA⟩
      · have hnotA : w[0]'hL_pos ∉ A := fun h => Set.disjoint_left.mp hdisj h hB
        have : (w.length - 1) % 2 ≠ 0 := fun h0 => hnotA ((hp.mpr h0).mp hA)
        omega
      · have hnotA : w[w.length - 1]'(by omega) ∉ A := fun h => Set.disjoint_left.mp hdisj h hB
        have : (w.length - 1) % 2 ≠ 0 := fun h0 => hnotA ((hp.mpr h0).mpr hA)
        omega
    let k := w.length / 2
    have hk : 0 < k := by omega
    have h2k : 2 * k = w.length := by omega
    let shift0 : ℕ := if w[0]'hL_pos ∈ A then 0 else 1
    let g : ℕ → α := fun i => w[(i + shift0) % w.length]'(Nat.mod_lt _ hL_pos)
    have hg_step : ∀ i, R (g i) (g (i + 1)) := by
      intro i
      have h := hwrap ((i + shift0) % w.length) (Nat.mod_lt _ hL_pos)
      have hidx : ((i + shift0) % w.length + 1) % w.length = (i + 1 + shift0) % w.length := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; congr 1; omega
      simpa [g, hidx] using h
    have hg_mod : ∀ i, g (i + 2 * k) = g i := by
      intro i
      have hidx : (i + 2 * k + shift0) % w.length = (i + shift0) % w.length := by
        rw [h2k, show i + w.length + shift0 = (i + shift0) + w.length by omega, Nat.add_mod_right]
      simp only [g, hidx]
    have hg_A : ∀ t : Fin k, g (2 * t.val) ∈ A := by
      intro t
      have hlt : (2 * t.val + shift0) % w.length < w.length := Nat.mod_lt _ hL_pos
      have hidx_eq : ((2 * t.val + shift0) % w.length) % 2 = shift0 := by
        have ht := t.isLt
        dsimp [shift0]
        split_ifs with h0
        · rw [Nat.add_zero, Nat.mod_eq_of_lt (show 2 * t.val < w.length by omega)]; omega
        · rw [Nat.mod_eq_of_lt (show 2 * t.val + 1 < w.length by omega)]; omega
      have h := halt ((2 * t.val + shift0) % w.length) hlt
      by_cases h0 : w[0]'hL_pos ∈ A
      · have he : ((2 * t.val + shift0) % w.length) % 2 = 0 := by simpa [shift0, h0] using hidx_eq
        exact (h.mpr he).mpr h0
      · have ho : ((2 * t.val + shift0) % w.length) % 2 ≠ 0 := by simpa [shift0, h0] using hidx_eq
        by_contra hnA
        exact ho (h.mp (by dsimp [g] at hnA; exact ⟨fun ha => absurd ha hnA, fun ha => absurd ha h0⟩))
    have hg_B : ∀ t : Fin k, g (2 * t.val + 1) ∈ B := by
      intro t
      rcases hbip (g (2 * t.val)) (g (2 * t.val + 1)) (hg_step (2 * t.val)) with ⟨_, hB⟩ | ⟨hB, _⟩
      · exact hB
      · exact absurd (hg_A t) (fun hA => Set.disjoint_left.mp hdisj hA hB)
    refine ⟨k, hk,
      fun t => g (2 * (k - 1 - t.val)),
      fun t => g (2 * (k - 1 - t.val) + 1),
      fun t => hg_A ⟨k - 1 - t.val, by omega⟩,
      fun t => hg_B ⟨k - 1 - t.val, by omega⟩,
      fun t => hg_step (2 * (k - 1 - t.val)),
      ?_⟩
    intro t
    have ht := t.isLt
    by_cases hlast : t.val + 1 < k
    · have hm : (t.val + 1) % k = t.val + 1 := Nat.mod_eq_of_lt hlast
      have hstep := hg_step (2 * (k - 1 - (t.val + 1)) + 1)
      have h1 : 2 * (k - 1 - (t.val + 1)) + 1 + 1 = 2 * (k - 1 - t.val) := by omega
      rw [h1] at hstep
      simpa [hm] using hstep
    · have heq : t.val + 1 = k := by omega
      have hm : (t.val + 1) % k = 0 := by rw [heq, Nat.mod_self]
      have hstep := hg_step (2 * (k - 1) + 1)
      have h1 : 2 * (k - 1) + 1 + 1 = 0 + 2 * k := by omega
      rw [h1, hg_mod] at hstep
      have h2 : k - 1 - t.val = 0 := by omega
      have h3 : k - 1 - 0 = k - 1 := by omega
      simpa [hm, h2, h3] using hstep
  classical
  let k := Nat.find hex
  obtain ⟨hk, a, b, haA, hbB, hab_R, hba_R⟩ := Nat.find_spec hex
  have hmin_k : ∀ m < k, ¬ IsCycle m := fun m hm => Nat.find_min hex hm
  have hdist_lt_k : ∀ s t : Fin k, s ≠ t →
      let m := if s.val ≤ t.val then t.val - s.val else t.val + k - s.val
      0 < m ∧ m < k ∧ (s.val + m) % k = t.val := by
    intro s t hne
    have hs := s.isLt; have ht := t.isLt
    have hval_ne : s.val ≠ t.val := fun h => hne (Fin.ext h)
    dsimp only
    split_ifs with hle
    · refine ⟨by omega, by omega, ?_⟩
      rw [show s.val + (t.val - s.val) = t.val by omega, Nat.mod_eq_of_lt ht]
    · refine ⟨by omega, by omega, ?_⟩
      rw [show s.val + (t.val + k - s.val) = t.val + k by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt ht]
  have h_idx_step : ∀ (s r m : ℕ), r + 1 < m →
      ((s + r) % k + 1) % k = (s + (r + 1) % m) % k := by
    intro s r m hr
    rw [Nat.mod_eq_of_lt hr, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
  have h_idx_last : ∀ (s r m : ℕ) (t : Fin k), r + 1 = m → (s + m) % k = t.val →
      ((s + r) % k + 1) % k = t.val := by
    intro s r m t hr hst
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc, hr, hst]
  have ha_inj : Function.Injective a := by
    intro s t heq
    by_contra hne
    obtain ⟨hm, hmlt, hst⟩ := hdist_lt_k s t hne
    let m := if s.val ≤ t.val then t.val - s.val else t.val + k - s.val
    apply hmin_k m hmlt
    refine ⟨hm,
      fun r => a ⟨(s.val + 1 + r.val) % k, Nat.mod_lt _ hk⟩,
      fun r => b ⟨(s.val + 1 + r.val) % k, Nat.mod_lt _ hk⟩,
      fun r => haA _, fun r => hbB _, fun r => hab_R _, ?_⟩
    intro r
    by_cases hlast : r.val + 1 < m
    · have hfin : (⟨((s.val + 1 + r.val) % k + 1) % k, Nat.mod_lt _ hk⟩ : Fin k) =
          ⟨(s.val + 1 + (r.val + 1) % m) % k, Nat.mod_lt _ hk⟩ :=
        Fin.ext (h_idx_step (s.val + 1) r.val m hlast)
      have h := hba_R ⟨(s.val + 1 + r.val) % k, Nat.mod_lt _ hk⟩
      dsimp only
      rwa [hfin] at h
    · have hrm : r.val + 1 = m := by have := r.isLt; omega
      have hfin0 : (⟨(s.val + 1 + (r.val + 1) % m) % k, Nat.mod_lt _ hk⟩ : Fin k) =
          ⟨(s.val + 1) % k, Nat.mod_lt _ hk⟩ := by
        ext; dsimp; rw [hrm, Nat.mod_self, Nat.add_zero]
      have hfin_end : (⟨(s.val + 1 + r.val) % k, Nat.mod_lt _ hk⟩ : Fin k) = t := by
        ext; dsimp; rw [show s.val + 1 + r.val = s.val + m by omega, hst]
      dsimp only
      rw [hfin0, hfin_end, ← heq]
      exact hba_R s
  have hb_inj : Function.Injective b := by
    intro s t heq
    by_contra hne
    obtain ⟨hm, hmlt, hst⟩ := hdist_lt_k s t hne
    let m := if s.val ≤ t.val then t.val - s.val else t.val + k - s.val
    apply hmin_k m hmlt
    refine ⟨hm,
      fun r => a ⟨(s.val + r.val) % k, Nat.mod_lt _ hk⟩,
      fun r => b ⟨(s.val + r.val) % k, Nat.mod_lt _ hk⟩,
      fun r => haA _, fun r => hbB _, fun r => hab_R _, ?_⟩
    intro r
    by_cases hlast : r.val + 1 < m
    · have hfin : (⟨((s.val + r.val) % k + 1) % k, Nat.mod_lt _ hk⟩ : Fin k) =
          ⟨(s.val + (r.val + 1) % m) % k, Nat.mod_lt _ hk⟩ :=
        Fin.ext (h_idx_step s.val r.val m hlast)
      have h := hba_R ⟨(s.val + r.val) % k, Nat.mod_lt _ hk⟩
      dsimp only
      rwa [hfin] at h
    · have hrm : r.val + 1 = m := by have := r.isLt; omega
      have hfin0 : (⟨(s.val + (r.val + 1) % m) % k, Nat.mod_lt _ hk⟩ : Fin k) = s := by
        ext; dsimp; rw [hrm, Nat.mod_self, Nat.add_zero, Nat.mod_eq_of_lt s.isLt]
      have hfin1 : (⟨((s.val + r.val) % k + 1) % k, Nat.mod_lt _ hk⟩ : Fin k) = t :=
        Fin.ext (h_idx_last s.val r.val m t hrm hst)
      dsimp only
      rw [hfin0, heq, ← hfin1]
      exact hba_R ⟨(s.val + r.val) % k, Nat.mod_lt _ hk⟩
  have hmatch1 : ∀ s t : Fin k, R (a t) (b s) ↔ s = t := by
    intro s t
    constructor
    · intro hR
      by_contra hne
      obtain ⟨hm, hmlt, hts⟩ := hdist_lt_k t s (Ne.symm hne)
      let m := if t.val ≤ s.val then s.val - t.val else s.val + k - t.val
      apply hmin_k m hmlt
      refine ⟨hm,
        fun r => a ⟨(t.val + r.val) % k, Nat.mod_lt _ hk⟩,
      (fun r => if r.val = 0 then b s else b ⟨(t.val + r.val) % k, Nat.mod_lt _ hk⟩),
        fun r => haA _,
        fun r => by dsimp only; split_ifs <;> exact hbB _,
        ?_, ?_⟩
      · intro r
        by_cases h0 : r.val = 0
        · simp only [h0, ↓reduceIte, Nat.add_zero, Nat.mod_eq_of_lt t.isLt]
          exact hR
        · simp only [h0, ↓reduceIte]; exact hab_R _
      · intro r
        by_cases hlast : r.val + 1 < m
        · have hne0 : (r.val + 1) % m ≠ 0 := by rw [Nat.mod_eq_of_lt hlast]; omega
          simp only [hne0, ↓reduceIte]
          have hfin : (⟨((t.val + r.val) % k + 1) % k, Nat.mod_lt _ hk⟩ : Fin k) =
              ⟨(t.val + (r.val + 1) % m) % k, Nat.mod_lt _ hk⟩ :=
            Fin.ext (h_idx_step t.val r.val m hlast)
          have := hba_R ⟨(t.val + r.val) % k, Nat.mod_lt _ hk⟩
          rwa [hfin] at this
        · have hrm : r.val + 1 = m := by have := r.isLt; omega
          have h0 : (r.val + 1) % m = 0 := by rw [hrm, Nat.mod_self]
          simp only [h0, ↓reduceIte]
          have hfin1 : (⟨((t.val + r.val) % k + 1) % k, Nat.mod_lt _ hk⟩ : Fin k) = s :=
            Fin.ext (h_idx_last t.val r.val m s hrm hts)
          have := hba_R ⟨(t.val + r.val) % k, Nat.mod_lt _ hk⟩
          rwa [hfin1] at this
    · rintro rfl; exact hab_R s
  have hmatch2 : ∀ s t : Fin k,
      R (b ⟨(s.val + 1) % k, Nat.mod_lt _ hk⟩) (a t) ↔ s = t := by
    intro s t
    constructor
    · intro hR
      by_contra hne
      obtain ⟨hm, hmlt, hst⟩ := hdist_lt_k s t hne
      let m := if s.val ≤ t.val then t.val - s.val else t.val + k - s.val
      apply hmin_k m hmlt
      refine ⟨hm,
        fun r => a ⟨(s.val + 1 + r.val) % k, Nat.mod_lt _ hk⟩,
        fun r => b ⟨(s.val + 1 + r.val) % k, Nat.mod_lt _ hk⟩,
        fun r => haA _, fun r => hbB _, fun r => hab_R _, ?_⟩
      intro r
      by_cases hlast : r.val + 1 < m
      · have hfin : (⟨((s.val + 1 + r.val) % k + 1) % k, Nat.mod_lt _ hk⟩ : Fin k) =
            ⟨(s.val + 1 + (r.val + 1) % m) % k, Nat.mod_lt _ hk⟩ :=
          Fin.ext (h_idx_step (s.val + 1) r.val m hlast)
        have := hba_R ⟨(s.val + 1 + r.val) % k, Nat.mod_lt _ hk⟩
        rwa [hfin] at this
      · have hrm : r.val + 1 = m := by have := r.isLt; omega
        have hfin0 : (⟨(s.val + 1 + (r.val + 1) % m) % k, Nat.mod_lt _ hk⟩ : Fin k) =
            ⟨(s.val + 1) % k, Nat.mod_lt _ hk⟩ := by
          ext; dsimp; rw [hrm, Nat.mod_self, Nat.add_zero]
        have hfin_end : (⟨(s.val + 1 + r.val) % k, Nat.mod_lt _ hk⟩ : Fin k) = t := by
          ext; dsimp; rw [show s.val + 1 + r.val = s.val + m by omega, hst]
        dsimp only
        rw [hfin0, hfin_end]
        exact hR
    · rintro rfl; exact hba_R s
  exact ⟨k, hk, a, b, ha_inj, hb_inj, haA, hbB, hmatch1, hmatch2⟩

/-- **Full `|C₁ \ C₂| = 1` Dütting–Végh Theorem** (ALL ranks `r`, ALL matroids including
non-representable ones): if `M₁` and `M₂.dual` admit common bases `C₁ = insert d A` and
`C₂ = insert e A` minimizing `|C₁ ∩ C₂|`, then `H(C₁, C₂)` is acyclic and Dütting–Végh holds! -/
theorem dv_of_diff_one {S : Set α} {M₁ M₂ : Matroid α}
    (hE₁ : M₁.E = S) (hE₂ : M₂.E = S)
    {A : Set α} {d e : α}
    (hdA : d ∉ A) (heA : e ∉ A) (hde : d ≠ e)
    (hC11 : M₁.IsBase (insert d A)) (hC12 : M₂.dual.IsBase (insert d A))
    (hC21 : M₁.IsBase (insert e A)) (hC22 : M₂.dual.IsBase (insert e A))
    (hmin : ∀ X Y, M₁.IsBase X → M₂.dual.IsBase X → M₁.IsBase Y → M₂.dual.IsBase Y →
      (Finset.univ.filter (fun x => x ∈ insert d A ∩ insert e A)).card ≤
      (Finset.univ.filter (fun x => x ∈ X ∩ Y)).card) :
    HasDVPrice S M₁ M₂ := by
  let C₁ : Set α := insert d A
  let C₂ : Set α := insert e A
  have hAB_disj : Disjoint (C₁ ∩ C₂) (S \ (C₁ ∪ C₂)) := by
    rw [Set.disjoint_left]
    intro x hx hy
    exact hy.2 (Or.inl hx.1)
  have hbip : ∀ u v, ExchangeEdge M₁ M₂.dual S C₁ C₂ u v →
      (u ∈ C₁ ∩ C₂ ∧ v ∈ S \ (C₁ ∪ C₂)) ∨ (u ∈ S \ (C₁ ∪ C₂) ∧ v ∈ C₁ ∩ C₂) := by
    rintro u v (⟨hu, hv, _⟩ | ⟨hu, hv, _⟩)
    · exact Or.inl ⟨hu, hv⟩
    · exact Or.inr ⟨hu, hv⟩
  have hacyc : ∀ x, ¬ Relation.TransGen (ExchangeEdge M₁ M₂.dual S C₁ C₂) x x := by
    intro x hx
    obtain ⟨k, hk, a, b, ha_inj, hb_inj, ha_in, hb_in, hm1, hm2⟩ :=
      exists_shortest_chordless_cycle_of_transGen hAB_disj hbip ⟨x, hx⟩
    have haA : ∀ t, a t ∈ A := fun t => by
      have h := (ha_in t).1
      rcases h with heq | hmem
      · have h2 := (ha_in t).2
        rcases h2 with heq2 | hmem2
        · exact absurd (heq.symm.trans heq2) hde
        · exact absurd (heq ▸ hmem2) hdA
      · exact hmem
    let I : Set α := A \ Set.range a
    have hAI : Set.range a ∪ I = A := by
      ext y; simp only [Set.mem_union, Set.mem_sdiff, I, Set.mem_range]
      constructor
      · rintro (⟨t, rfl⟩ | ⟨hy, _⟩); exact haA t; exact hy
      · intro hy; by_cases h : ∃ t, a t = y; exact Or.inl h; exact Or.inr ⟨hy, h⟩
    have haI : ∀ t, a t ∉ I := fun t ht => ht.2 ⟨t, rfl⟩
    have hbI : ∀ t, b t ∉ I := fun t ht => (hb_in t).2 (Or.inl (Or.inr ht.1))
    have hab : ∀ s t, a s ≠ b t := fun s t h => (hb_in t).2 (Or.inl (h ▸ (ha_in s).1))
    have hdI : d ∉ I := fun h => hdA h.1
    have heI : e ∉ I := fun h => heA h.1
    have hda : ∀ t, d ≠ a t := fun t h => hdA (h ▸ haA t)
    have hdb : ∀ t, d ≠ b t := fun t h => (hb_in t).2 (Or.inl (Or.inl h.symm))
    have hea : ∀ t, e ≠ a t := fun t h => heA (h ▸ haA t)
    have heb : ∀ t, e ≠ b t := fun t h => (hb_in t).2 (Or.inr (Or.inl h.symm))
    exact no_chordless_cycle_of_diff_one hk
      (by intro X Y hX1 hX2 hY1 hY2
          have := hmin X Y hX1 hX2 hY1 hY2
          simpa [hAI] using this)
      ha_inj hb_inj haI hbI hab hdI heI hde hda hdb hea heb
      (by rw [hAI]; exact hC11) (by rw [hAI]; exact hC12)
      (by rw [hAI]; exact hC21) (by rw [hAI]; exact hC22)
      (fun s t => by
        rw [hAI]
        have h := hm1 s t
        simp only [ExchangeEdge, ha_in t, hb_in s, true_and] at h
        constructor
        · intro hb; exact (h.mp (Or.inl hb))
        · rintro rfl; exact (h.mpr rfl).elim (fun h1 => h1) (fun ⟨h2, _⟩ =>
            absurd (hb_in s).1 (fun _ => Set.disjoint_left.mp hAB_disj (ha_in s) h2)))
      (fun s t => by
        rw [hAI]
        let s' : Fin k := ⟨(s.val + 1) % k, Nat.mod_lt _ hk⟩
        have h := hm2 s t
        simp only [ExchangeEdge, ha_in t, true_and] at h
        constructor
        · intro hb; exact h.mp (Or.inr ⟨hb_in s', hb⟩)
        · rintro rfl; exact (h.mpr rfl).elim (fun ⟨h1, _⟩ =>
            absurd h1 (Set.disjoint_right.mp hAB_disj (hb_in s'))) (fun ⟨_, h2⟩ => h2))
  exact dv_of_acyclic_exchange hE₁ hE₂ hC11 hC12 hC21 hC22 hacyc


/-- Card equality of bases of `M`. -/
private lemma card_filter_eq_of_isBase {M : Matroid α} {A B : Set α}
    (hA : M.IsBase A) (hB : M.IsBase B) :
    (Finset.univ.filter (fun x => x ∈ A)).card = (Finset.univ.filter (fun x => x ∈ B)).card := by
  have henc : A.encard = B.encard := hA.encard_eq_encard_of_isBase hB
  have hAf : ((Finset.univ.filter (fun x => x ∈ A) : Finset α) : Set α) = A := by ext x; simp
  have hBf : ((Finset.univ.filter (fun x => x ∈ B) : Finset α) : Set α) = B := by ext x; simp
  rw [← hAf, ← hBf, Set.encard_coe_eq_coe_finsetCard, Set.encard_coe_eq_coe_finsetCard] at henc
  exact Nat.cast_injective henc

/-- Full `|C₁ \ C₂| ≤ 1` exchange-graph acyclicity theorem (all finite matroids, all ranks). -/
theorem acyclic_of_diff_le_one {S : Set α} {M₁ M₂ : Matroid α}
    (hE₁ : M₁.E = S) (hE₂ : M₂.E = S)
    {C₁ C₂ : Set α}
    (hC₁₁ : M₁.IsBase C₁) (hC₁₂ : M₂.dual.IsBase C₁)
    (hC₂₁ : M₁.IsBase C₂) (hC₂₂ : M₂.dual.IsBase C₂)
    (hmin : ∀ X Y, M₁.IsBase X → M₂.dual.IsBase X → M₁.IsBase Y → M₂.dual.IsBase Y →
      (Finset.univ.filter (fun x => x ∈ C₁ ∩ C₂)).card ≤
      (Finset.univ.filter (fun x => x ∈ X ∩ Y)).card)
    (hle1 : (Finset.univ.filter (fun x => x ∈ C₁ \ C₂)).card ≤ 1) :
    ∀ x, ¬ Relation.TransGen (ExchangeEdge M₁ M₂.dual S C₁ C₂) x x := by
  have hAB_disj : Disjoint (C₁ ∩ C₂) (S \ (C₁ ∪ C₂)) := by
    rw [Set.disjoint_left]
    intro x hx hy
    exact hy.2 (Or.inl hx.1)
  have hbip : ∀ u v, ExchangeEdge M₁ M₂.dual S C₁ C₂ u v →
      (u ∈ C₁ ∩ C₂ ∧ v ∈ S \ (C₁ ∪ C₂)) ∨ (u ∈ S \ (C₁ ∪ C₂) ∧ v ∈ C₁ ∩ C₂) := by
    rintro u v (⟨hu, hv, _⟩ | ⟨hu, hv, _⟩)
    · exact Or.inl ⟨hu, hv⟩
    · exact Or.inr ⟨hu, hv⟩
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
  · -- Case `|C₁ \ C₂| = 0`, so `C₁ = C₂`: eliminate any shortest chordless cycle via `no_same_matching`.
    have hsub : C₁ ⊆ C₂ := by
      intro x hx1
      by_contra hx2
      have hmem : x ∈ Finset.univ.filter (fun y => y ∈ C₁ \ C₂) := by simp [hx1, hx2]
      have hne : (Finset.univ.filter (fun y => y ∈ C₁ \ C₂)).Nonempty := ⟨x, hmem⟩
      exact absurd h0 (Finset.card_ne_zero_of_mem hmem)
    have heq : C₁ = C₂ := hC₁₁.eq_of_subset_isBase hC₂₁ hsub
    subst heq
    intro x hx
    obtain ⟨k, hk, a, b, ha_inj, hb_inj, ha_in, hb_in, hm1, hm2⟩ :=
      exists_shortest_chordless_cycle_of_transGen hAB_disj hbip ⟨x, hx⟩
    let b' : Fin k → α := fun s => b ⟨(s.val + 1) % k, Nat.mod_lt _ hk⟩
    have hb'_inj : Function.Injective b' := by
      intro s t heq_b
      have hfin := hb_inj heq_b
      have hmod : (s.val + 1) % k = (t.val + 1) % k := congrArg Fin.val hfin
      have hs := s.isLt; have ht := t.isLt
      ext
      by_cases hs1 : s.val + 1 < k <;> by_cases ht1 : t.val + 1 < k
      · rw [Nat.mod_eq_of_lt hs1, Nat.mod_eq_of_lt ht1] at hmod; omega
      · have : t.val + 1 = k := by omega
        rw [Nat.mod_eq_of_lt hs1, this, Nat.mod_self] at hmod; omega
      · have : s.val + 1 = k := by omega
        rw [this, Nat.mod_self, Nat.mod_eq_of_lt ht1] at hmod; omega
      · omega
    have hrange : Set.range b = Set.range b' := by
      ext y; simp only [Set.mem_range, b']
      constructor
      · rintro ⟨t, rfl⟩
        refine ⟨⟨(t.val + k - 1) % k, Nat.mod_lt _ hk⟩, ?_⟩
        congr 1; ext; dsimp
        have ht := t.isLt
        by_cases ht0 : t.val = 0
        · rw [ht0, Nat.zero_add, Nat.mod_eq_of_lt (by omega : k - 1 < k),
            show k - 1 + 1 = k by omega, Nat.mod_self]
        · rw [show t.val + k - 1 = k + (t.val - 1) by omega,
            Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : t.val - 1 < k),
            show t.val - 1 + 1 = t.val by omega, Nat.mod_eq_of_lt ht]
      · rintro ⟨s, rfl⟩; exact ⟨_, rfl⟩
    have hE₂d : M₂.dual.E = S := by simpa [Matroid.dual_ground] using hE₂
    exact no_same_matching hE₁ hE₂d hC₁₁ hC₁₂ hC₁₁ hC₁₂ hmin hk a b b'
      ha_inj hb_inj hb'_inj hrange ha_in hb_in (fun s => hb_in _)
      (fun s t => by
        have h := hm1 s t
        simp only [ExchangeEdge, ha_in t, hb_in s, true_and] at h
        constructor
        · intro hb; exact h.mp (Or.inl hb)
        · rintro rfl; exact (h.mpr rfl).elim (fun h1 => h1) (fun ⟨h2, _⟩ =>
            absurd (hb_in s).1 (fun _ => Set.disjoint_left.mp hAB_disj (ha_in s) h2)))
      (fun s t => by
        let s' : Fin k := ⟨(s.val + 1) % k, Nat.mod_lt _ hk⟩
        have h := hm2 s t
        simp only [ExchangeEdge, ha_in t, true_and] at h
        constructor
        · intro hb; exact h.mp (Or.inr ⟨hb_in s', hb⟩)
        · rintro rfl; exact (h.mpr rfl).elim (fun ⟨h1, _⟩ =>
            absurd h1 (Set.disjoint_right.mp hAB_disj (hb_in s'))) (fun ⟨_, h2⟩ => h2))
  · -- Case `|C₁ \ C₂| = 1`: decompose `C₁ = insert d A`, `C₂ = insert e A` and invoke `no_chordless_cycle_of_diff_one`.
    obtain ⟨d, hd_eq⟩ := Finset.card_eq_one.mp h1
    have hd_mem : d ∈ C₁ \ C₂ := by
      have : d ∈ Finset.univ.filter (fun x => x ∈ C₁ \ C₂) := by rw [hd_eq]; simp
      simpa using this
    have hcard_eq : (Finset.univ.filter (fun x => x ∈ C₁)).card =
        (Finset.univ.filter (fun x => x ∈ C₂)).card := card_filter_eq_of_isBase hC₁₁ hC₂₁
    have hsplit₁ : (Finset.univ.filter (fun x => x ∈ C₁ \ C₂)).card +
        (Finset.univ.filter (fun x => x ∈ C₁ ∩ C₂)).card =
        (Finset.univ.filter (fun x => x ∈ C₁)).card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          Set.mem_sdiff, Set.mem_inter_iff]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro h; by_cases h2 : x ∈ C₂; exact Or.inr ⟨h, h2⟩; exact Or.inl ⟨h, h2⟩
      · rw [Finset.disjoint_left]; intro x h1 h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_sdiff, Set.mem_inter_iff] at h1 h2
        exact h1.2 h2.2
    have hsplit₂ : (Finset.univ.filter (fun x => x ∈ C₂ \ C₁)).card +
        (Finset.univ.filter (fun x => x ∈ C₁ ∩ C₂)).card =
        (Finset.univ.filter (fun x => x ∈ C₂)).card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          Set.mem_sdiff, Set.mem_inter_iff]
        constructor
        · rintro (⟨h, _⟩ | ⟨_, h⟩) <;> exact h
        · intro h; by_cases h1 : x ∈ C₁; exact Or.inr ⟨h1, h⟩; exact Or.inl ⟨h, h1⟩
      · rw [Finset.disjoint_left]; intro x h1 h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_sdiff, Set.mem_inter_iff] at h1 h2
        exact h1.2 h2.1
    have hcard₂ : (Finset.univ.filter (fun x => x ∈ C₂ \ C₁)).card = 1 := by omega
    obtain ⟨e, he_eq⟩ := Finset.card_eq_one.mp hcard₂
    have he_mem : e ∈ C₂ \ C₁ := by
      have : e ∈ Finset.univ.filter (fun x => x ∈ C₂ \ C₁) := by rw [he_eq]; simp
      simpa using this
    let A : Set α := C₁ ∩ C₂
    have hC₁_eq : C₁ = insert d A := by
      ext x; simp only [A, Set.mem_insert_iff, Set.mem_inter_iff]
      constructor
      · intro hx1
        by_cases hx2 : x ∈ C₂
        · exact Or.inr ⟨hx1, hx2⟩
        · left
          have : x ∈ Finset.univ.filter (fun y => y ∈ C₁ \ C₂) := by simp [hx1, hx2]
          rw [hd_eq, Finset.mem_singleton] at this; exact this
      · rintro (rfl | ⟨hx1, _⟩); exact hd_mem.1; exact hx1
    have hC₂_eq : C₂ = insert e A := by
      ext x; simp only [A, Set.mem_insert_iff, Set.mem_inter_iff]
      constructor
      · intro hx2
        by_cases hx1 : x ∈ C₁
        · exact Or.inr ⟨hx1, hx2⟩
        · left
          have : x ∈ Finset.univ.filter (fun y => y ∈ C₂ \ C₁) := by simp [hx2, hx1]
          rw [he_eq, Finset.mem_singleton] at this; exact this
      · rintro (rfl | ⟨_, hx2⟩); exact he_mem.1; exact hx2
    have hdA : d ∉ A := fun h => hd_mem.2 h.2
    have heA : e ∉ A := fun h => he_mem.2 h.1
    have hde : d ≠ e := fun h => hd_mem.2 (h ▸ he_mem.1)
    intro x hx
    obtain ⟨k, hk, a, b, ha_inj, hb_inj, ha_in, hb_in, hm1, hm2⟩ :=
      exists_shortest_chordless_cycle_of_transGen hAB_disj hbip ⟨x, hx⟩
    have haA : ∀ t, a t ∈ A := fun t => ha_in t
    let I : Set α := A \ Set.range a
    have hAI : Set.range a ∪ I = A := by
      ext y; simp only [Set.mem_union, Set.mem_sdiff, I, Set.mem_range]
      constructor
      · rintro (⟨t, rfl⟩ | ⟨hy, _⟩); exact haA t; exact hy
      · intro hy; by_cases h : ∃ t, a t = y; exact Or.inl h; exact Or.inr ⟨hy, h⟩
    have haI : ∀ t, a t ∉ I := fun t ht => ht.2 ⟨t, rfl⟩
    have hbI : ∀ t, b t ∉ I := fun t ht => (hb_in t).2 (Or.inl ht.1.1)
    have hab : ∀ s t, a s ≠ b t := fun s t h => (hb_in t).2 (Or.inl (h ▸ (ha_in s).1))
    have hdI : d ∉ I := fun h => hdA h.1
    have heI : e ∉ I := fun h => heA h.1
    have hda : ∀ t, d ≠ a t := fun t h => hdA (h ▸ haA t)
    have hdb : ∀ t, d ≠ b t := fun t h => (hb_in t).2 (Or.inl (h ▸ hd_mem.1))
    have hea : ∀ t, e ≠ a t := fun t h => heA (h ▸ haA t)
    have heb : ∀ t, e ≠ b t := fun t h => (hb_in t).2 (Or.inr (h ▸ he_mem.1))
    have hC₁_AI : C₁ = insert d (Set.range a ∪ I) := by rw [hAI, hC₁_eq]
    have hC₂_AI : C₂ = insert e (Set.range a ∪ I) := by rw [hAI, hC₂_eq]
    exact no_chordless_cycle_of_diff_one hk
      (by intro X Y hX1 hX2 hY1 hY2
          have := hmin X Y hX1 hX2 hY1 hY2
          simpa [← hC₁_AI, ← hC₂_AI] using this)
      ha_inj hb_inj haI hbI hab hdI heI hde hda hdb hea heb
      (hC₁_AI ▸ hC₁₁) (hC₁_AI ▸ hC₁₂)
      (hC₂_AI ▸ hC₂₁) (hC₂_AI ▸ hC₂₂)
      (fun s t => by
        rw [← hC₁_AI]
        have h := hm1 s t
        simp only [ExchangeEdge, ha_in t, hb_in s, true_and] at h
        constructor
        · intro hb; exact h.mp (Or.inl hb)
        · rintro rfl; exact (h.mpr rfl).elim (fun h1 => h1) (fun ⟨h2, _⟩ =>
            absurd (hb_in s).1 (fun _ => Set.disjoint_left.mp hAB_disj (ha_in s) h2)))
      (fun s t => by
        rw [← hC₂_AI]
        let s' : Fin k := ⟨(s.val + 1) % k, Nat.mod_lt _ hk⟩
        have h := hm2 s t
        simp only [ExchangeEdge, ha_in t, true_and] at h
        constructor
        · intro hb; exact h.mp (Or.inr ⟨hb_in s', hb⟩)
        · rintro rfl; exact (h.mpr rfl).elim (fun ⟨h1, _⟩ =>
            absurd h1 (Set.disjoint_right.mp hAB_disj (hb_in s'))) (fun ⟨_, h2⟩ => h2))

end FinanceDV

theorem OMA.solution : OMA.R_finance_matroid_buyer_pricing_R1.H3 := by
  intro α _ S M₁ M₂ hE₁ hE₂ C₁ C₂ hC₁₁ hC₁₂ hC₂₁ hC₂₂ hmin hle1
  exact FinanceDV.acyclic_of_diff_le_one hE₁ hE₂ hC₁₁ hC₁₂ hC₂₁ hC₂₂ hmin hle1
