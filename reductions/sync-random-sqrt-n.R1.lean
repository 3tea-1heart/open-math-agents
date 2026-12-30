import OMAStatements.S_sync_random_sqrt_n
import Mathlib
/- 
改编自 Linh V. H. Le 的 SzykulaAvgReset (Apache-2.0)。
https://github.com/linh-math-proofs/szykula-avg-reset-o-sqrt-n-whp-expectation-and-lower-tail
https://doi.org/10.5281/zenodo.25415274
版本 21c6feb5f3778885afca0c205751e0096bae4bc7。仅保留高概率上界所需部分，
按 OMA 的接口分解证明，并适配 Lean 4.33.1。
-/
noncomputable section

/- 将重置词拆成首次收缩、分批收缩、逐对合并三段，并估计三段的总失败概率。 -/
/- 把有限概率分布表示为非负且总和为一的权函数。后续的揭示过程、乘积律和熵估计都在这个模型中计算。 -/
namespace SzykulaAvgReset
open Finset BigOperators
lemma law_cases :
    let rec FinProb (Ω : Type) [Fintype Ω] :=
      {p : Ω → ℝ // (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1}
    ∀ {Ω : Type} [Fintype Ω] {P : FinProb Ω → Prop},
      (∀ w : FinProb Ω, P w) ↔ ¬ ∃ w : FinProb Ω, ¬ P w := by
  intro Ω i P
  simp
namespace law_cases.FinProb
open law_cases
variable {Ω Ω₁ Ω₂ : Type} [Fintype Ω] [Fintype Ω₁] [Fintype Ω₂]
lemma nonneg (P : FinProb Ω) (x : Ω) : 0 ≤ P.val x := P.property.1 x
lemma sum_one (P : FinProb Ω) : ∑ x, P.val x = 1 := P.property.2
lemma weight_pos_some (P : FinProb Ω) : ∃ x, 0 < P.val x := by
  by_contra h
  have he : ∑ x, P.val x ≤ 0 := Finset.sum_nonpos fun x _ => le_of_not_gt fun hx => h ⟨x,hx⟩
  rw [P.sum_one] at he
  exact one_pos.not_ge he
lemma supportBounds :
    let rec mass {Ω : Type} [Fintype Ω] (P : FinProb Ω) (E : Ω → Prop) : ℝ :=
      open Classical in ∑ ω ∈ Finset.univ.filter E, P.val ω
    let rec mean {Ω : Type} [Fintype Ω] (P : FinProb Ω) (f : Ω → ℝ) : ℝ :=
      ∑ ω, P.val ω * f ω
    let rec conditional {Ω β : Type} [Fintype Ω] (P : FinProb Ω) (π : Ω → β) (f : Ω → ℝ) (ω : Ω) : ℝ :=
      open Classical in
      let denom := ∑ ω' ∈ Finset.univ.filter (fun ω' => π ω' = π ω), P.val ω'
      if denom = 0 then 0
      else (∑ ω' ∈ Finset.univ.filter (fun ω' => π ω' = π ω), P.val ω' * f ω') / denom
    ∀ {Ω β : Type} [Fintype Ω] (P : FinProb Ω) (E : Ω → Prop) (f : Ω → ℝ) (π : Ω → β),
      let a := mean P f
      let b := conditional P π f
      let c := mass P E
      (∀ ω, a ≤ b ω ∧ b ω ≤ c) → a ≤ c := by
  intro Ω β i P E f π a b c h
  obtain ⟨x, _⟩ := P.weight_pos_some
  exact le_trans (h x).1 (h x).2
namespace supportBounds
end supportBounds
open supportBounds
lemma modelSupport :
    let rec unif {Ω : Type} [Fintype Ω] [Nonempty Ω] : FinProb Ω :=
      ⟨fun _ => (Fintype.card Ω : ℝ)⁻¹, fun _ => by positivity, by
        have hcard : (Fintype.card Ω : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
        simp [hcard]⟩
    let rec coin (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : FinProb Bool :=
      ⟨fun b => if b then p else 1 - p, fun b => by cases b <;> simp <;> linarith, by simp⟩
    let rec independent {Ω₁ Ω₂ : Type} [Fintype Ω₁] [Fintype Ω₂] (P : FinProb Ω₁) (Q : FinProb Ω₂) : FinProb (Ω₁ × Ω₂) :=
      ⟨fun x => P.val x.1 * Q.val x.2, fun x => mul_nonneg (P.nonneg x.1) (Q.nonneg x.2), by
        rw [Fintype.sum_prod_type]
        simp_rw [← Finset.mul_sum, Q.sum_one, mul_one]
        exact P.sum_one⟩
    let rec productLaw {ι : Type} [Fintype ι] [DecidableEq ι] {α : ι → Type} [∀ i, Fintype (α i)]
        (P : ∀ i, FinProb (α i)) : FinProb (∀ i, α i) :=
      ⟨fun x => ∏ i, (P i).val (x i), fun x => Finset.prod_nonneg (fun i _ => (P i).nonneg (x i)), by
        rw [← Fintype.prod_sum]
        simp [FinProb.sum_one]⟩
    let rec mapLaw {Ω₁ Ω₂ : Type} [Fintype Ω₁] [Fintype Ω₂] (P : FinProb Ω₁) (e : Ω₁ ≃ Ω₂) : FinProb Ω₂ :=
      ⟨fun y => P.val (e.symm y), fun y => P.nonneg (e.symm y), by
        rw [Equiv.sum_comp e.symm (fun x => P.val x)]
        exact P.sum_one⟩
    let rec bits (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1) (L : ℕ) : FinProb (Fin L → Bool) :=
      productLaw (fun _ : Fin L => coin α h0 h1)
    ∀ (Ω : Type) [Fintype Ω] [Nonempty Ω] (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1) (L : ℕ)
        (e : (Ω × (Fin L → Bool)) ≃ ((Fin L → Bool) × Ω)),
      let μ := mapLaw (independent (unif (Ω := Ω)) (bits α h0 h1 L)) e
      ∀ E : ((Fin L → Bool) × Ω) → Prop, (∀ z, 0 < μ.val z → E z) ↔
        ¬ ∃ z, 0 < μ.val z ∧ ¬ E z := by
  intro Ω i hn α h0 h1 L e μ E
  simp only [not_exists, not_and, not_not]
namespace modelSupport
end modelSupport
open modelSupport
lemma prob_nonneg (P : FinProb Ω) (E : Ω → Prop) : 0 ≤ mass P E := by
  classical
  exact Finset.sum_nonneg (fun ω _ => P.nonneg ω)
lemma prob_le_one (P : FinProb Ω) (E : Ω → Prop) : mass P E ≤ 1 := by
  classical
  calc mass P E = ∑ ω ∈ Finset.univ.filter E, P.val ω := rfl
    _ ≤ ∑ ω ∈ Finset.univ, P.val ω :=
        Finset.sum_le_univ_sum_of_nonneg (fun ω => P.nonneg ω)
    _ = 1 := P.sum_one
lemma prob_mono (P : FinProb Ω) {E₁ E₂ : Ω → Prop} (h : ∀ ω, E₁ ω → E₂ ω) :
    mass P E₁ ≤ mass P E₂ := by
  classical
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun ω _ _ => P.nonneg ω)
  intro ω hω
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
  exact h ω hω
lemma prob_not (P : FinProb Ω) (E : Ω → Prop) :
    mass P (fun ω => ¬ E ω) = 1 - mass P E := by
  classical
  simp only [mass]
  have h := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset Ω)) (p := E) P.val
  rw [P.sum_one] at h
  have h1 : ∑ ω ∈ Finset.univ.filter (fun ω => ¬ E ω), P.val ω =
      1 - ∑ ω ∈ Finset.univ.filter E, P.val ω := by linarith
  convert h1 using 1 <;> first | rfl | skip
  congr 1; ext ω; simp
lemma prob_or_le (P : FinProb Ω) (E₁ E₂ : Ω → Prop) :
    mass P (fun ω => E₁ ω ∨ E₂ ω) ≤ mass P E₁ + mass P E₂ := by
  classical
  simp only [mass]
  have hunion : (Finset.univ.filter (fun ω => E₁ ω ∨ E₂ ω)) =
      Finset.univ.filter E₁ ∪ Finset.univ.filter E₂ := by
    ext ω; simp
  have h := Finset.sum_union_inter (s₁ := Finset.univ.filter E₁) (s₂ := Finset.univ.filter E₂)
    (f := P.val)
  have hinter : 0 ≤ ∑ ω ∈ Finset.univ.filter E₁ ∩ Finset.univ.filter E₂, P.val ω :=
    Finset.sum_nonneg (fun ω _ => P.nonneg ω)
  have hle : ∑ ω ∈ Finset.univ.filter (fun ω => E₁ ω ∨ E₂ ω), P.val ω ≤
      ∑ ω ∈ Finset.univ.filter E₁, P.val ω + ∑ ω ∈ Finset.univ.filter E₂, P.val ω := by
    rw [hunion]; linarith
  convert hle using 1 <;> first | rfl | skip
  congr 1; ext ω; simp
lemma prob_exists_finset_le {ι : Type} (P : FinProb Ω) (s : Finset ι)
    (E : ι → Ω → Prop) :
    mass P (fun ω => ∃ i ∈ s, E i ω) ≤ ∑ i ∈ s, mass P (E i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp [mass]
  | @insert a s ha ih =>
      have hsub : mass P (fun ω => ∃ i ∈ insert a s, E i ω) ≤
          mass P (E a) + mass P (fun ω => ∃ i ∈ s, E i ω) := by
        calc mass P (fun ω => ∃ i ∈ insert a s, E i ω)
            ≤ mass P (fun ω => E a ω ∨ ∃ i ∈ s, E i ω) := by
                refine P.prob_mono (fun ω hω => ?_)
                rcases hω with ⟨i, hi, hEi⟩
                rcases Finset.mem_insert.mp hi with rfl | his
                · exact Or.inl hEi
                · exact Or.inr ⟨i, his, hEi⟩
          _ ≤ mass P (E a) + mass P (fun ω => ∃ i ∈ s, E i ω) := P.prob_or_le _ _
      rw [Finset.sum_insert ha]
      linarith
lemma prob_eq_expect_indicator (P : FinProb Ω) (E : Ω → Prop) :
    mass P E = open Classical in mean P (fun ω => if E ω then (1 : ℝ) else 0) := by
  classical
  simp [mass, mean, Finset.sum_filter]
lemma expect_const (P : FinProb Ω) (c : ℝ) : mean P (fun _ => c) = c := by
  simp [mean, ← Finset.sum_mul, P.sum_one]
lemma expect_add (P : FinProb Ω) (f g : Ω → ℝ) :
    mean P (fun ω => f ω + g ω) = mean P f + mean P g := by
  simp [mean, mul_add, Finset.sum_add_distrib]
lemma expect_sub (P : FinProb Ω) (f g : Ω → ℝ) :
    mean P (fun ω => f ω - g ω) = mean P f - mean P g := by
  simp [mean, mul_sub, Finset.sum_sub_distrib]
lemma expect_const_mul (P : FinProb Ω) (c : ℝ) (f : Ω → ℝ) :
    mean P (fun ω => c * f ω) = c * mean P f := by
  simp [mean, Finset.mul_sum, mul_left_comm]
lemma expect_mono (P : FinProb Ω) {f g : Ω → ℝ} (h : ∀ ω, f ω ≤ g ω) :
    mean P f ≤ mean P g :=
  Finset.sum_le_sum (fun ω _ => mul_le_mul_of_nonneg_left (h ω) (P.nonneg ω))
lemma expect_sum {ι : Type} (P : FinProb Ω) (s : Finset ι) (f : ι → Ω → ℝ) :
    mean P (fun ω => ∑ i ∈ s, f i ω) = ∑ i ∈ s, mean P (f i) := by
  simp only [mean, Finset.mul_sum]
  exact Finset.sum_comm
lemma expect_prod_eq_mul (P : FinProb Ω₁) (Q : FinProb Ω₂) (f : Ω₁ → ℝ) (g : Ω₂ → ℝ) :
    mean (independent P Q) (fun x => f x.1 * g x.2) = mean P f * mean Q g := by
  simp only [mean, independent, Fintype.sum_prod_type]
  calc ∑ x : Ω₁, ∑ y : Ω₂, P.val x * Q.val y * (f x * g y)
      = ∑ x : Ω₁, (P.val x * f x) * ∑ y : Ω₂, Q.val y * g y := by
          refine Finset.sum_congr rfl (fun x _ => ?_)
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun y _ => by ring)
    _ = (∑ x : Ω₁, P.val x * f x) * ∑ y : Ω₂, Q.val y * g y := by
          rw [← Finset.sum_mul]
lemma expect_pi_prod {ι : Type} [Fintype ι] [DecidableEq ι] {α : ι → Type} [∀ i, Fintype (α i)]
    (P : ∀ i, FinProb (α i)) (f : ∀ i, α i → ℝ) :
    mean (productLaw P) (fun x => ∏ i, f i (x i)) = ∏ i, mean (P i) (f i) := by
  simp only [mean, productLaw]
  calc ∑ x : ∀ i, α i, (∏ i, (P i).val (x i)) * ∏ i, f i (x i)
      = ∑ x : ∀ i, α i, ∏ i, ((P i).val (x i) * f i (x i)) := by
          refine Finset.sum_congr rfl (fun x _ => (Finset.prod_mul_distrib).symm)
    _ = ∏ i, ∑ y : α i, (P i).val y * f i y :=
          (Fintype.prod_sum (fun i y => (P i).val y * f i y)).symm
lemma expect_condExpect {β : Type} (P : FinProb Ω) (π : Ω → β) (f : Ω → ℝ) :
    mean P (conditional P π f) = mean P f := by
  classical
  simp only [mean]
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ.image π)
    (g := π) (fun ω _ => Finset.mem_image_of_mem π (Finset.mem_univ ω))]
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ.image π)
    (g := π) (fun ω _ => Finset.mem_image_of_mem π (Finset.mem_univ ω))]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  set F := Finset.univ.filter (fun ω => π ω = b)
  set W := ∑ ω' ∈ F, P.val ω'
  have hcond : ∀ ω ∈ F, conditional P π f ω =
      if W = 0 then 0 else (∑ ω' ∈ F, P.val ω' * f ω') / W := by
    intro ω hω
    have hπ : π ω = b := (Finset.mem_filter.mp hω).2
    simp only [conditional, hπ, F, W]
  calc ∑ ω ∈ F, P.val ω * conditional P π f ω
      = ∑ ω ∈ F, P.val ω * (if W = 0 then 0 else (∑ ω' ∈ F, P.val ω' * f ω') / W) :=
          Finset.sum_congr rfl (fun ω hω => by rw [hcond ω hω])
    _ = W * (if W = 0 then 0 else (∑ ω' ∈ F, P.val ω' * f ω') / W) := by
          rw [← Finset.sum_mul]
    _ = ∑ ω' ∈ F, P.val ω' * f ω' := by
          by_cases hW : W = 0
          · simp only [hW, ↓reduceIte, zero_mul]
            symm
            refine Finset.sum_eq_zero (fun ω' hω' => ?_)
            have h0 : P.val ω' = 0 :=
              (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => P.nonneg x)).mp hW ω' hω'
            simp [h0]
          · simp only [hW, ↓reduceIte, mul_div_cancel₀ _ hW]
lemma condExpect_mono {β : Type} (P : FinProb Ω) (π : Ω → β) {f g : Ω → ℝ}
    (h : ∀ ω, f ω ≤ g ω) (ω : Ω) :
    conditional P π f ω ≤ conditional P π g ω := by
  classical
  simp only [conditional]
  split_ifs with hW
  · exact le_rfl
  · refine div_le_div_of_nonneg_right ?_ (Finset.sum_nonneg (fun ω' _ => P.nonneg ω'))
    exact Finset.sum_le_sum (fun ω' _ => mul_le_mul_of_nonneg_left (h ω') (P.nonneg ω'))
lemma condExpect_mul_of_measurable {β : Type} (P : FinProb Ω) (π : Ω → β)
    (g : β → ℝ) (f : Ω → ℝ) (ω : Ω) :
    conditional P π (fun ω' => g (π ω') * f ω') ω = g (π ω) * conditional P π f ω := by
  classical
  simp only [conditional]
  split_ifs with hW
  · ring
  · rw [← mul_div_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl (fun ω' hω' => ?_)
    have hπ : π ω' = π ω := (Finset.mem_filter.mp hω').2
    rw [hπ]; ring
lemma expect_mul_condExpect_eq {β : Type} (P : FinProb Ω) (π : Ω → β)
    (g : β → ℝ) (f : Ω → ℝ) :
    mean P (fun ω => g (π ω) * conditional P π f ω) =
      mean P (fun ω => g (π ω) * f ω) := by
  have h : (fun ω => g (π ω) * conditional P π f ω) =
      conditional P π (fun ω' => g (π ω') * f ω') := by
    ext ω
    exact (P.condExpect_mul_of_measurable π g f ω).symm
  rw [h]
  exact P.expect_condExpect π _
lemma markov (P : FinProb Ω) {f : Ω → ℝ} (hf : ∀ ω, 0 ≤ f ω) {t : ℝ} (ht : 0 < t) :
    mass P (fun ω => t ≤ f ω) ≤ mean P f / t := by
  classical
  rw [le_div_iff₀ ht]
  calc mass P (fun ω => t ≤ f ω) * t
      = ∑ ω ∈ Finset.univ.filter (fun ω => t ≤ f ω), P.val ω * t := by
          rw [mass, Finset.sum_mul]
    _ ≤ ∑ ω ∈ Finset.univ.filter (fun ω => t ≤ f ω), P.val ω * f ω := by
          refine Finset.sum_le_sum (fun ω hω => ?_)
          exact mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hω).2 (P.nonneg ω)
    _ ≤ ∑ ω ∈ Finset.univ, P.val ω * f ω :=
          Finset.sum_le_univ_sum_of_nonneg (fun ω => mul_nonneg (P.nonneg ω) (hf ω))
lemma expect_mul_sq_le (P : FinProb Ω) (f g : Ω → ℝ) :
    (mean P (fun ω => f ω * g ω)) ^ 2 ≤
      mean P (fun ω => f ω ^ 2) * mean P (fun ω => g ω ^ 2) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (s := (Finset.univ : Finset Ω))
    (fun ω => Real.sqrt (P.val ω) * f ω) (fun ω => Real.sqrt (P.val ω) * g ω)
  have h1 : (∑ ω : Ω, (Real.sqrt (P.val ω) * f ω) * (Real.sqrt (P.val ω) * g ω)) =
      mean P (fun ω => f ω * g ω) := by
    refine Finset.sum_congr rfl (fun ω _ => ?_)
    have hsq : Real.sqrt (P.val ω) * Real.sqrt (P.val ω) = P.val ω :=
      Real.mul_self_sqrt (P.nonneg ω)
    calc (Real.sqrt (P.val ω) * f ω) * (Real.sqrt (P.val ω) * g ω)
        = (Real.sqrt (P.val ω) * Real.sqrt (P.val ω)) * (f ω * g ω) := by ring
      _ = P.val ω * (f ω * g ω) := by rw [hsq]
  have h2 : (∑ ω : Ω, (Real.sqrt (P.val ω) * f ω) ^ 2) = mean P (fun ω => f ω ^ 2) := by
    refine Finset.sum_congr rfl (fun ω _ => ?_)
    rw [mul_pow, Real.sq_sqrt (P.nonneg ω)]
  have h3 : (∑ ω : Ω, (Real.sqrt (P.val ω) * g ω) ^ 2) = mean P (fun ω => g ω ^ 2) := by
    refine Finset.sum_congr rfl (fun ω _ => ?_)
    rw [mul_pow, Real.sq_sqrt (P.nonneg ω)]
  rw [h1, h2, h3] at h
  exact h
lemma paley_zygmund (P : FinProb Ω) {f : Ω → ℝ} (hf : ∀ ω, 0 ≤ f ω)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    (1 - θ) ^ 2 * (mean P f) ^ 2 ≤
      mean P (fun ω => f ω ^ 2) * mass P (fun ω => θ * mean P f < f ω) := by
  classical
  set μ := mean P f
  have hμ : 0 ≤ μ := Finset.sum_nonneg (fun ω _ => mul_nonneg (P.nonneg ω) (hf ω))
  set ind : Ω → ℝ := fun ω => if θ * μ < f ω then 1 else 0
  have hsplit : ∀ ω, f ω ≤ θ * μ + f ω * ind ω := by
    intro ω
    by_cases h : θ * μ < f ω
    · simp only [ind, h, ↓reduceIte, mul_one]
      have : 0 ≤ θ * μ := mul_nonneg hθ0 hμ
      linarith
    · simp only [ind, h, ↓reduceIte, mul_zero, add_zero]
      exact le_of_not_gt h
  have hE : μ ≤ θ * μ + mean P (fun ω => f ω * ind ω) := by
    calc μ = mean P f := rfl
      _ ≤ mean P (fun ω => θ * μ + f ω * ind ω) := P.expect_mono hsplit
      _ = θ * μ + mean P (fun ω => f ω * ind ω) := by
            rw [P.expect_add, P.expect_const]
  have hlin : (1 - θ) * μ ≤ mean P (fun ω => f ω * ind ω) := by linarith
  have hnonneg : 0 ≤ (1 - θ) * μ := mul_nonneg (by linarith) hμ
  have hcs := P.expect_mul_sq_le f ind
  have hind_sq : mean P (fun ω => ind ω ^ 2) = mass P (fun ω => θ * μ < f ω) := by
    rw [P.prob_eq_expect_indicator]
    congr 1; ext ω
    by_cases h : θ * μ < f ω <;> simp [ind, h]
  rw [hind_sq] at hcs
  calc (1 - θ) ^ 2 * μ ^ 2
      = ((1 - θ) * μ) ^ 2 := by ring
    _ ≤ (mean P (fun ω => f ω * ind ω)) ^ 2 :=
          pow_le_pow_left₀ hnonneg hlin 2
    _ ≤ mean P (fun ω => f ω ^ 2) * mass P (fun ω => θ * μ < f ω) := hcs
private lemma hoeffding_analytic (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (u : ℝ) :
    (1 - p) + p * Real.exp u ≤ Real.exp (p * u + u ^ 2 / 8) := by
  have hpos : ∀ x : ℝ, 0 < (1 - p) + p * Real.exp x := by
    intro x
    rcases eq_or_lt_of_le hp0 with rfl | hp0'
    · simp
    · have : 0 < p * Real.exp x := mul_pos hp0' (Real.exp_pos x)
      linarith
  set φ : ℝ → ℝ := fun x => Real.log ((1 - p) + p * Real.exp x) - p * x - x ^ 2 / 8
  set ψ : ℝ → ℝ := fun x => (p * Real.exp x) / ((1 - p) + p * Real.exp x) - p - x / 4
  have hφ_deriv : ∀ x : ℝ, HasDerivAt φ (ψ x) x := by
    intro x
    have h1 : HasDerivAt (fun t => (1 - p) + p * Real.exp t) (p * Real.exp x) x := by
      simpa using ((Real.hasDerivAt_exp x).const_mul p).const_add (1 - p)
    have h2 : HasDerivAt (fun t => Real.log ((1 - p) + p * Real.exp t))
        ((p * Real.exp x) / ((1 - p) + p * Real.exp x)) x :=
      h1.log (ne_of_gt (hpos x))
    have h3 : HasDerivAt (fun t => p * t) p x := by
      simpa using (hasDerivAt_id x).const_mul p
    have h4 : HasDerivAt (fun t => t ^ 2 / 8) (x / 4) x := by
      have hp2 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
        simpa using hasDerivAt_pow 2 x
      convert hp2.div_const (8 : ℝ) using 1 <;> first | rfl | skip
      ring
    exact (h2.sub h3).sub h4
  have hψ_deriv : ∀ x : ℝ,
      HasDerivAt ψ
        (((p * Real.exp x) / ((1 - p) + p * Real.exp x)) *
          (1 - (p * Real.exp x) / ((1 - p) + p * Real.exp x)) - 1 / 4) x := by
    intro x
    have hden_ne : (1 - p) + p * Real.exp x ≠ 0 := ne_of_gt (hpos x)
    have hnum : HasDerivAt (fun t => p * Real.exp t) (p * Real.exp x) x := by
      simpa using (Real.hasDerivAt_exp x).const_mul p
    have hden : HasDerivAt (fun t => (1 - p) + p * Real.exp t) (p * Real.exp x) x := by
      simpa using hnum.const_add (1 - p)
    have hq := hnum.div hden hden_ne
    have hlin : HasDerivAt (fun t => t / 4) (1 / 4) x := by
      simpa using (hasDerivAt_id x).div_const (4 : ℝ)
    convert (hq.sub_const p).sub hlin using 1 <;> first | rfl | skip
    field_simp [hden_ne]
  have hψ_anti : Antitone ψ := by
    refine antitone_of_deriv_nonpos (fun x => (hψ_deriv x).differentiableAt) (fun x => ?_)
    rw [(hψ_deriv x).deriv]
    set q := (p * Real.exp x) / ((1 - p) + p * Real.exp x)
    have : q * (1 - q) - 1 / 4 = -((q - 1 / 2) ^ 2) := by ring
    rw [this]
    nlinarith
  have hψ0 : ψ 0 = 0 := by simp [ψ]
  have hφ0 : φ 0 = 0 := by simp [φ]
  have hφ_le : φ u ≤ 0 := by
    rcases le_total 0 u with hu | hu
    · have hanti : AntitoneOn φ (Set.Ici 0) := by
        refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
          (fun x _ => (hφ_deriv x).continuousAt.continuousWithinAt)
          (fun x _ => (hφ_deriv x).differentiableAt.differentiableWithinAt)
          (fun x hx => ?_)
        rw [(hφ_deriv x).deriv]
        have hx0 : 0 ≤ x := le_of_lt (by simpa [interior_Ici] using hx)
        linarith [hψ_anti hx0, hψ0]
      simpa [hφ0] using hanti (Set.mem_Ici.mpr le_rfl) hu hu
    · have hmono : MonotoneOn φ (Set.Iic 0) := by
        refine monotoneOn_of_deriv_nonneg (convex_Iic 0)
          (fun x _ => (hφ_deriv x).continuousAt.continuousWithinAt)
          (fun x _ => (hφ_deriv x).differentiableAt.differentiableWithinAt)
          (fun x hx => ?_)
        rw [(hφ_deriv x).deriv]
        have hx0 : x ≤ 0 := le_of_lt (by simpa [interior_Iic] using hx)
        linarith [hψ_anti hx0, hψ0]
      simpa [hφ0] using hmono hu (Set.mem_Iic.mpr le_rfl) hu
  have hlog : Real.log ((1 - p) + p * Real.exp u) ≤ p * u + u ^ 2 / 8 := by
    dsimp only [φ] at hφ_le
    linarith
  calc (1 - p) + p * Real.exp u
      = Real.exp (Real.log ((1 - p) + p * Real.exp u)) := (Real.exp_log (hpos u)).symm
    _ ≤ Real.exp (p * u + u ^ 2 / 8) := Real.exp_le_exp.mpr hlog
lemma hoeffding_mgf (P : FinProb Ω) {f : Ω → ℝ} {a b : ℝ}
    (hfab : ∀ ω, a ≤ f ω ∧ f ω ≤ b) (s : ℝ) :
    mean P (fun ω => Real.exp (s * (f ω - mean P f))) ≤
      Real.exp (s ^ 2 * (b - a) ^ 2 / 8) := by
  have hne : Nonempty Ω := by
    by_contra h
    have : IsEmpty Ω := not_nonempty_iff.mp h
    have := P.sum_one
    simp at this
  obtain ⟨ω₀⟩ := hne
  have hab : a ≤ b := le_trans (hfab ω₀).1 (hfab ω₀).2
  rcases eq_or_lt_of_le hab with rfl | hlt
  · have hf_eq : ∀ ω, f ω = a := fun ω => le_antisymm (hfab ω).2 (hfab ω).1
    have hE : mean P f = a := by
      calc mean P f = mean P (fun _ => a) := by congr 1; ext ω; exact hf_eq ω
        _ = a := P.expect_const a
    simp [hf_eq, hE, P.expect_const]
  · have hba : 0 < b - a := sub_pos.mpr hlt
    set μ := mean P f
    have haμ : a ≤ μ := by
      calc a = mean P (fun _ => a) := (P.expect_const a).symm
        _ ≤ mean P f := P.expect_mono (fun ω => (hfab ω).1)
    have hμb : μ ≤ b := by
      calc mean P f ≤ mean P (fun _ => b) := P.expect_mono (fun ω => (hfab ω).2)
        _ = b := P.expect_const b
    have hconv : ∀ ω, Real.exp (s * f ω) ≤
        ((b - f ω) / (b - a)) * Real.exp (s * a) + ((f ω - a) / (b - a)) * Real.exp (s * b) := by
      intro ω
      have h1 : 0 ≤ (b - f ω) / (b - a) := div_nonneg (sub_nonneg.mpr (hfab ω).2) hba.le
      have h2 : 0 ≤ (f ω - a) / (b - a) := div_nonneg (sub_nonneg.mpr (hfab ω).1) hba.le
      have hsum : (b - f ω) / (b - a) + (f ω - a) / (b - a) = 1 := by
        field_simp [hba.ne']; ring
      have hcomb : ((b - f ω) / (b - a)) * (s * a) + ((f ω - a) / (b - a)) * (s * b) = s * f ω := by
        field_simp [hba.ne']; ring
      have hc := convexOn_exp.2 (Set.mem_univ (s * a)) (Set.mem_univ (s * b)) h1 h2 hsum
      simpa [smul_eq_mul, hcomb] using hc
    have hEexp : mean P (fun ω => Real.exp (s * f ω)) ≤
        ((b - μ) / (b - a)) * Real.exp (s * a) + ((μ - a) / (b - a)) * Real.exp (s * b) := by
      calc mean P (fun ω => Real.exp (s * f ω))
          ≤ mean P (fun ω =>
              ((b - f ω) / (b - a)) * Real.exp (s * a) +
                ((f ω - a) / (b - a)) * Real.exp (s * b)) := P.expect_mono hconv
        _ = ((b - μ) / (b - a)) * Real.exp (s * a) + ((μ - a) / (b - a)) * Real.exp (s * b) := by
              simp only [mean, mul_add, Finset.sum_add_distrib]
              have hA : ∑ ω, P.val ω * ((b - f ω) / (b - a) * Real.exp (s * a)) =
                  (b - μ) / (b - a) * Real.exp (s * a) := by
                have : ∑ ω, P.val ω * ((b - f ω) / (b - a) * Real.exp (s * a)) =
                    (∑ ω, P.val ω * (b - f ω)) / (b - a) * Real.exp (s * a) := by
                  rw [Finset.sum_div, Finset.sum_mul]
                  refine Finset.sum_congr rfl (fun ω _ => by ring)
                rw [this]
                have hsub : ∑ ω, P.val ω * (b - f ω) = b - μ := by
                  change mean P (fun ω => b - f ω) = b - mean P f
                  rw [P.expect_sub, P.expect_const]
                rw [hsub]
              have hB : ∑ ω, P.val ω * ((f ω - a) / (b - a) * Real.exp (s * b)) =
                  (μ - a) / (b - a) * Real.exp (s * b) := by
                have : ∑ ω, P.val ω * ((f ω - a) / (b - a) * Real.exp (s * b)) =
                    (∑ ω, P.val ω * (f ω - a)) / (b - a) * Real.exp (s * b) := by
                  rw [Finset.sum_div, Finset.sum_mul]
                  refine Finset.sum_congr rfl (fun ω _ => by ring)
                rw [this]
                have hsub : ∑ ω, P.val ω * (f ω - a) = μ - a := by
                  change mean P (fun ω => f ω - a) = mean P f - a
                  rw [P.expect_sub, P.expect_const]
                rw [hsub]
              rw [hA, hB]
    set p := (μ - a) / (b - a)
    have hp0 : 0 ≤ p := div_nonneg (sub_nonneg.mpr haμ) hba.le
    have hp1 : p ≤ 1 := (div_le_one hba).mpr (by linarith)
    have h1p : 1 - p = (b - μ) / (b - a) := by
      dsimp only [p]; field_simp [hba.ne']; ring
    set u := s * (b - a)
    have hshift : mean P (fun ω => Real.exp (s * (f ω - μ))) =
        Real.exp (-s * μ) * mean P (fun ω => Real.exp (s * f ω)) := by
      rw [← P.expect_const_mul]
      congr 1; ext ω
      rw [← Real.exp_add]
      congr 1; ring
    rw [hshift]
    have hstep1 : Real.exp (-s * μ) * mean P (fun ω => Real.exp (s * f ω)) ≤
        Real.exp (-p * u) * ((1 - p) + p * Real.exp u) := by
      have heq : Real.exp (-s * μ) *
          (((b - μ) / (b - a)) * Real.exp (s * a) + ((μ - a) / (b - a)) * Real.exp (s * b)) =
          Real.exp (-p * u) * ((1 - p) + p * Real.exp u) := by
        rw [← h1p]
        have hpu : -p * u = s * a - s * μ := by
          dsimp only [p, u]; field_simp [hba.ne']; ring
        have hsb : -s * μ + s * b = -p * u + u := by
          rw [hpu]; dsimp only [u]; ring
        have hsa : -s * μ + s * a = -p * u := by rw [hpu]; ring
        calc Real.exp (-s * μ) * ((1 - p) * Real.exp (s * a) + p * Real.exp (s * b))
            = (1 - p) * (Real.exp (-s * μ) * Real.exp (s * a)) +
                p * (Real.exp (-s * μ) * Real.exp (s * b)) := by ring
          _ = (1 - p) * Real.exp (-s * μ + s * a) + p * Real.exp (-s * μ + s * b) := by
                rw [← Real.exp_add, ← Real.exp_add]
          _ = (1 - p) * Real.exp (-p * u) + p * Real.exp (-p * u + u) := by
                rw [hsa, hsb]
          _ = Real.exp (-p * u) * ((1 - p) + p * Real.exp u) := by
                rw [Real.exp_add]; ring
      rw [← heq]
      exact mul_le_mul_of_nonneg_left hEexp (Real.exp_pos _).le
    calc Real.exp (-s * μ) * mean P (fun ω => Real.exp (s * f ω))
        ≤ Real.exp (-p * u) * ((1 - p) + p * Real.exp u) := hstep1
      _ ≤ Real.exp (-p * u) * Real.exp (p * u + u ^ 2 / 8) :=
            mul_le_mul_of_nonneg_left (hoeffding_analytic p hp0 hp1 u) (Real.exp_pos _).le
      _ = Real.exp (s ^ 2 * (b - a) ^ 2 / 8) := by
            rw [← Real.exp_add]
            congr 1; dsimp only [u]; ring
lemma hoeffding_pi_upper {ι : Type} [Fintype ι] [DecidableEq ι] {α : ι → Type} [∀ i, Fintype (α i)]
    (P : ∀ i, FinProb (α i)) (f : ∀ i, α i → ℝ) (a b : ι → ℝ)
    (hfab : ∀ i x, a i ≤ f i x ∧ f i x ≤ b i) {t : ℝ} (ht : 0 ≤ t)
    (hden : 0 < ∑ i, (b i - a i) ^ 2) :
    mass (productLaw P)
      (fun x => t ≤ (∑ i, f i (x i)) - ∑ i, mean (P i) (f i)) ≤
      Real.exp (-2 * t ^ 2 / ∑ i, (b i - a i) ^ 2) := by
  set D := ∑ i, (b i - a i) ^ 2
  set s := 4 * t / D
  have hs : 0 ≤ s := div_nonneg (by linarith) hden.le
  have hmono : mass (productLaw P) (fun x => t ≤ (∑ i, f i (x i)) - ∑ i, mean (P i) (f i)) ≤
      mass (productLaw P) (fun x =>
        Real.exp (s * t) ≤ Real.exp (s * ((∑ i, f i (x i)) - ∑ i, mean (P i) (f i)))) := by
    refine (productLaw P).prob_mono (fun x hx => ?_)
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx hs)
  have hmarkov := (productLaw P).markov
    (f := fun x => Real.exp (s * ((∑ i, f i (x i)) - ∑ i, mean (P i) (f i))))
    (fun _ => (Real.exp_pos _).le) (Real.exp_pos (s * t))
  have hprod : mean (productLaw P)
      (fun x => Real.exp (s * ((∑ i, f i (x i)) - ∑ i, mean (P i) (f i)))) =
      ∏ i, mean (P i) (fun y => Real.exp (s * (f i y - mean (P i) (f i)))) := by
    rw [← expect_pi_prod]
    congr 1; ext x
    rw [← Real.exp_sum]
    congr 1
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  have hmgf : ∏ i, mean (P i) (fun y => Real.exp (s * (f i y - mean (P i) (f i)))) ≤
      ∏ i, Real.exp (s ^ 2 * (b i - a i) ^ 2 / 8) := by
    gcongr with i _
    · intro i _
      exact Finset.sum_nonneg (fun y _ => mul_nonneg ((P i).nonneg y) (Real.exp_pos _).le)
    · exact (P i).hoeffding_mgf (hfab i) s
  have hprod_exp : ∏ i, Real.exp (s ^ 2 * (b i - a i) ^ 2 / 8) = Real.exp (s ^ 2 * D / 8) := by
    rw [← Real.exp_sum]
    congr 1
    rw [← Finset.sum_div, ← Finset.mul_sum]
  calc mass (productLaw P) (fun x => t ≤ (∑ i, f i (x i)) - ∑ i, mean (P i) (f i))
      ≤ mean (productLaw P)
          (fun x => Real.exp (s * ((∑ i, f i (x i)) - ∑ i, mean (P i) (f i)))) /
          Real.exp (s * t) := le_trans hmono hmarkov
    _ ≤ Real.exp (s ^ 2 * D / 8) / Real.exp (s * t) := by
          rw [hprod]
          exact div_le_div_of_nonneg_right (le_trans hmgf hprod_exp.le) (Real.exp_pos _).le
    _ = Real.exp (-2 * t ^ 2 / D) := by
          rw [← Real.exp_sub]
          congr 1
          dsimp only [s]
          field_simp [hden.ne']
          ring
private lemma expect_pi_update {ι : Type} [Fintype ι] [DecidableEq ι]
    {α : ι → Type} [∀ i, Fintype (α i)]
    (P : ∀ i, FinProb (α i)) (i₀ : ι) (F : (∀ i, α i) → ℝ) :
    mean (productLaw P) F =
      mean (productLaw P) (fun x => mean (P i₀) (fun y => F (Function.update x i₀ y))) := by
  classical
  set e := Equiv.piSplitAt i₀ α
  have hweight : ∀ x : ∀ i, α i,
      (productLaw P).val x =
        (P i₀).val (x i₀) * ∏ j : {j : ι // j ≠ i₀}, (P j.1).val (x j.1) := by
    intro x
    simp only [productLaw]
    rw [← Finset.mul_prod_erase Finset.univ (fun i => (P i).val (x i)) (Finset.mem_univ i₀)]
    congr 1
    refine Finset.prod_subtype (Finset.univ.erase i₀) (p := fun j => j ≠ i₀)
      (by simp) (fun i => (P i).val (x i))
  have hLHS : mean (productLaw P) F =
      ∑ p : α i₀ × (∀ j : {j // j ≠ i₀}, α j.1),
        ((P i₀).val p.1 * ∏ j, (P j.1).val (p.2 j)) * F (e.symm p) := by
    simp only [mean]
    rw [← Equiv.sum_comp e.symm]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [hweight (e.symm p)]
    have h1 : e.symm p i₀ = p.1 := by
      have := e.apply_symm_apply p
      exact congrArg Prod.fst this
    have h2 : ∀ j : {j // j ≠ i₀}, e.symm p j.1 = p.2 j := by
      intro j
      have := e.apply_symm_apply p
      exact congrFun (congrArg Prod.snd this) j
    simp [h1, h2]
  have hRHS : mean (productLaw P) (fun x => mean (P i₀) (fun y => F (Function.update x i₀ y))) =
      ∑ p : α i₀ × (∀ j : {j // j ≠ i₀}, α j.1),
        ((P i₀).val p.1 * ∏ j, (P j.1).val (p.2 j)) *
          ∑ y : α i₀, (P i₀).val y * F (e.symm (y, p.2)) := by
    simp only [mean]
    rw [← Equiv.sum_comp e.symm]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [hweight (e.symm p)]
    have h1 : e.symm p i₀ = p.1 := congrArg Prod.fst (e.apply_symm_apply p)
    have h2 : ∀ j : {j // j ≠ i₀}, e.symm p j.1 = p.2 j :=
      fun j => congrFun (congrArg Prod.snd (e.apply_symm_apply p)) j
    have hupd : ∀ y : α i₀, Function.update (e.symm p) i₀ y = e.symm (y, p.2) := by
      intro y
      apply e.injective
      rw [e.apply_symm_apply]
      refine Prod.ext ?_ (funext fun j => ?_)
      · simp [e]
      · simp only [e, Equiv.piSplitAt_apply]
        rw [Function.update_of_ne j.2]
        exact h2 j
    simp [h1, h2, hupd]
  rw [hLHS, hRHS, Fintype.sum_prod_type, Fintype.sum_prod_type]
  calc ∑ a : α i₀, ∑ b : ∀ j : {j // j ≠ i₀}, α j.1,
        ((P i₀).val a * ∏ j, (P j.1).val (b j)) * F (e.symm (a, b))
      = ∑ b : ∀ j : {j // j ≠ i₀}, α j.1,
          (∏ j, (P j.1).val (b j)) * ∑ y : α i₀, (P i₀).val y * F (e.symm (y, b)) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun b _ => ?_)
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun y _ => by ring)
    _ = ∑ a : α i₀, (P i₀).val a *
          ∑ b : ∀ j : {j // j ≠ i₀}, α j.1,
            (∏ j, (P j.1).val (b j)) * ∑ y : α i₀, (P i₀).val y * F (e.symm (y, b)) := by
            rw [← Finset.sum_mul, (P i₀).sum_one, one_mul]
    _ = ∑ a : α i₀, ∑ b : ∀ j : {j // j ≠ i₀}, α j.1,
          ((P i₀).val a * ∏ j, (P j.1).val (b j)) *
            ∑ y : α i₀, (P i₀).val y * F (e.symm (y, b)) := by
            refine Finset.sum_congr rfl (fun a _ => ?_)
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun b _ => by ring)
lemma mcdiarmid_upper {ι : Type} [Fintype ι] [DecidableEq ι]
    {α : ι → Type} [∀ i, Fintype (α i)]
    (P : ∀ i, FinProb (α i)) (f : (∀ i, α i) → ℝ) (c : ι → ℝ)
    (hc : ∀ i, 0 ≤ c i)
    (hdiff : ∀ (x : ∀ i, α i) (i : ι) (y : α i),
      |f x - f (Function.update x i y)| ≤ c i)
    {t : ℝ} (ht : 0 ≤ t) (hden : 0 < ∑ i, c i ^ 2) :
    mass (productLaw P) (fun x => t ≤ f x - mean (productLaw P) f) ≤
      Real.exp (-2 * t ^ 2 / ∑ i, c i ^ 2) := by
  classical
  set T := Fintype.card ι
  set e : ι ≃ Fin T := Fintype.equivFin ι
  let M : (k : ℕ) → (∀ i, α i) → ℝ := fun k x =>
    mean (productLaw P) (fun z => f (fun i => if (e i).1 < k then x i else z i))
  have hM0 : ∀ x, M 0 x = mean (productLaw P) f := by
    intro x
    simp [M]
  have hMT : ∀ x, M T x = f x := by
    intro x
    simp [M, expect_const]
  have hmgf_step : ∀ (k : Fin T) (s : ℝ),
      mean (productLaw P) (fun x => Real.exp (s * (M (k.1 + 1) x - M 0 x))) ≤
        Real.exp (s ^ 2 * c (e.symm k) ^ 2 / 8) *
          mean (productLaw P) (fun x => Real.exp (s * (M k.1 x - M 0 x))) := by
    intro k s
    set i₀ := e.symm k
    have hi₀ : (e i₀).1 = k.1 := by simp [i₀]
    rw [expect_pi_update P i₀]
    have hM_indep : ∀ (x : ∀ i, α i) (y : α i₀), M k.1 (Function.update x i₀ y) = M k.1 x := by
      intro x y
      simp only [M]
      congr 1; ext z; congr 1; ext i
      by_cases hi : i = i₀
      · subst hi; simp [hi₀]
      · simp [Function.update_of_ne hi]
    have hM_avg : ∀ (x : ∀ i, α i),
        mean (P i₀) (fun y => M (k.1 + 1) (Function.update x i₀ y)) = M k.1 x := by
      intro x
      simp only [M]
      have h1 : mean (productLaw P) (fun z => f (fun i => if (e i).1 < k.1 then x i else z i)) =
          mean (productLaw P) (fun z => mean (P i₀) (fun y =>
            f (fun i => if (e i).1 < k.1 then x i else Function.update z i₀ y i))) :=
        expect_pi_update P i₀ _
      rw [h1]
      simp only [mean, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun z _ => Finset.sum_congr rfl (fun y _ => ?_))
      have harg : (fun i => if (e i).1 < k.1 + 1 then Function.update x i₀ y i else z i) =
          (fun i => if (e i).1 < k.1 then x i else Function.update z i₀ y i) := by
        ext i
        by_cases hi : i = i₀
        · subst hi; simp [hi₀]
        · have hne : (e i).1 ≠ k.1 := by
            intro heq
            apply hi
            apply e.injective
            exact Fin.ext (heq.trans hi₀.symm)
          have hiff : (e i).1 < k.1 + 1 ↔ (e i).1 < k.1 := by omega
          simp [hiff, Function.update_of_ne hi]
      rw [harg]; ring
    have hD_osc : ∀ (x : ∀ i, α i) (y₁ y₂ : α i₀),
        M (k.1 + 1) (Function.update x i₀ y₁) - M (k.1 + 1) (Function.update x i₀ y₂) ≤ c i₀ := by
      intro x y₁ y₂
      simp only [M, ← expect_sub]
      calc mean (productLaw P) (fun z =>
              f (fun i => if (e i).1 < k.1 + 1 then Function.update x i₀ y₁ i else z i) -
              f (fun i => if (e i).1 < k.1 + 1 then Function.update x i₀ y₂ i else z i))
          ≤ mean (productLaw P) (fun _ => c i₀) := by
              refine (productLaw P).expect_mono (fun z => ?_)
              set u₁ : ∀ i, α i := fun i =>
                if (e i).1 < k.1 + 1 then Function.update x i₀ y₁ i else z i
              have hu₂ : (fun i => if (e i).1 < k.1 + 1 then Function.update x i₀ y₂ i else z i) =
                  Function.update u₁ i₀ y₂ := by
                ext i
                by_cases hi : i = i₀
                · subst hi; simp [hi₀]
                · simp [u₁, Function.update_of_ne hi]
              rw [hu₂]
              exact le_trans (le_abs_self _) (hdiff u₁ i₀ y₂)
        _ = c i₀ := (productLaw P).expect_const (c i₀)
    have hinner : ∀ x : ∀ i, α i,
        mean (P i₀) (fun y =>
          Real.exp (s * (M (k.1 + 1) (Function.update x i₀ y) - M 0 (Function.update x i₀ y)))) ≤
        Real.exp (s ^ 2 * c i₀ ^ 2 / 8) * Real.exp (s * (M k.1 x - M 0 x)) := by
      intro x
      have hne : Nonempty (α i₀) := by
        by_contra h
        have : IsEmpty (α i₀) := not_nonempty_iff.mp h
        have := (P i₀).sum_one
        simp at this
      have hne_u : (Finset.univ : Finset (α i₀)).Nonempty := Finset.univ_nonempty
      set g : α i₀ → ℝ := fun y => M (k.1 + 1) (Function.update x i₀ y)
      obtain ⟨y_min, _, hy_min⟩ := Finset.exists_min_image Finset.univ g hne_u
      have hgab : ∀ y : α i₀, g y_min ≤ g y ∧ g y ≤ g y_min + c i₀ := fun y =>
        ⟨hy_min y (Finset.mem_univ y), by linarith [hD_osc x y y_min]⟩
      have hhoeff := (P i₀).hoeffding_mgf hgab s
      have hsub_len : g y_min + c i₀ - g y_min = c i₀ := by ring
      rw [hsub_len] at hhoeff
      have hEg : mean (P i₀) g = M k.1 x := hM_avg x
      rw [hEg] at hhoeff
      calc mean (P i₀) (fun y =>
              Real.exp (s * (M (k.1 + 1) (Function.update x i₀ y) - M 0 (Function.update x i₀ y))))
          = Real.exp (s * (M k.1 x - M 0 x)) *
              mean (P i₀) (fun y => Real.exp (s * (g y - M k.1 x))) := by
              rw [← (P i₀).expect_const_mul]
              congr 1; ext y
              rw [← Real.exp_add, hM0, hM0]
              congr 1; ring
        _ ≤ Real.exp (s * (M k.1 x - M 0 x)) * Real.exp (s ^ 2 * c i₀ ^ 2 / 8) :=
              mul_le_mul_of_nonneg_left hhoeff (Real.exp_pos _).le
        _ = Real.exp (s ^ 2 * c i₀ ^ 2 / 8) * Real.exp (s * (M k.1 x - M 0 x)) := mul_comm _ _
    calc mean (productLaw P) (fun x =>
            mean (P i₀) (fun y =>
              Real.exp (s * (M (k.1 + 1) (Function.update x i₀ y) -
                M 0 (Function.update x i₀ y)))))
        ≤ mean (productLaw P) (fun x =>
            Real.exp (s ^ 2 * c i₀ ^ 2 / 8) * Real.exp (s * (M k.1 x - M 0 x))) :=
            (productLaw P).expect_mono hinner
      _ = Real.exp (s ^ 2 * c i₀ ^ 2 / 8) *
            mean (productLaw P) (fun x => Real.exp (s * (M k.1 x - M 0 x))) :=
            (productLaw P).expect_const_mul _ _
  have hmgf_all : ∀ (m : ℕ) (hm : m ≤ T) (s : ℝ),
      mean (productLaw P) (fun x => Real.exp (s * (M m x - M 0 x))) ≤
        Real.exp (s ^ 2 / 8 * ∑ k : Fin m, c (e.symm ⟨k.1, lt_of_lt_of_le k.2 hm⟩) ^ 2) := by
    intro m hm s
    induction m with
    | zero =>
        simp [expect_const]
    | succ m ih =>
        have hm' : m ≤ T := Nat.le_of_succ_le hm
        have hstep := hmgf_step ⟨m, hm⟩ s
        have hih := ih hm'
        calc mean (productLaw P) (fun x => Real.exp (s * (M (m + 1) x - M 0 x)))
            ≤ Real.exp (s ^ 2 * c (e.symm ⟨m, hm⟩) ^ 2 / 8) *
                mean (productLaw P) (fun x => Real.exp (s * (M m x - M 0 x))) := hstep
          _ ≤ Real.exp (s ^ 2 * c (e.symm ⟨m, hm⟩) ^ 2 / 8) *
                Real.exp (s ^ 2 / 8 * ∑ k : Fin m, c (e.symm ⟨k.1, lt_of_lt_of_le k.2 hm'⟩) ^ 2) :=
                mul_le_mul_of_nonneg_left hih (Real.exp_pos _).le
          _ = Real.exp (s ^ 2 / 8 *
                ∑ k : Fin (m + 1), c (e.symm ⟨k.1, lt_of_lt_of_le k.2 hm⟩) ^ 2) := by
                rw [← Real.exp_add, Fin.sum_univ_castSucc]
                congr 1
                simp only [Fin.val_castSucc, Fin.val_last]
                ring
  have hsum_c : (∑ k : Fin T, c (e.symm k) ^ 2) = ∑ i : ι, c i ^ 2 :=
    Equiv.sum_comp e.symm (fun i => c i ^ 2)
  set D := ∑ i, c i ^ 2
  set s := 4 * t / D
  have hs : 0 ≤ s := div_nonneg (by linarith) hden.le
  have hmono : mass (productLaw P) (fun x => t ≤ f x - mean (productLaw P) f) ≤
      mass (productLaw P) (fun x =>
        Real.exp (s * t) ≤ Real.exp (s * (f x - mean (productLaw P) f))) :=
    (productLaw P).prob_mono (fun x hx => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx hs))
  have hmarkov := (productLaw P).markov
    (f := fun x => Real.exp (s * (f x - mean (productLaw P) f)))
    (fun _ => (Real.exp_pos _).le) (Real.exp_pos (s * t))
  have hmgfT := hmgf_all T le_rfl s
  simp only [hMT, hM0] at hmgfT
  rw [show (∑ k : Fin T, c (e.symm ⟨k.1, lt_of_lt_of_le k.2 le_rfl⟩) ^ 2) = D by
    simpa [D] using hsum_c] at hmgfT
  calc mass (productLaw P) (fun x => t ≤ f x - mean (productLaw P) f)
      ≤ mean (productLaw P) (fun x => Real.exp (s * (f x - mean (productLaw P) f))) /
          Real.exp (s * t) := le_trans hmono hmarkov
    _ ≤ Real.exp (s ^ 2 / 8 * D) / Real.exp (s * t) :=
          div_le_div_of_nonneg_right hmgfT (Real.exp_pos _).le
    _ = Real.exp (-2 * t ^ 2 / D) := by
          rw [← Real.exp_sub]
          congr 1
          dsimp only [s]
          field_simp [hden.ne']
          ring
lemma mcdiarmid_lower {ι : Type} [Fintype ι] [DecidableEq ι]
    {α : ι → Type} [∀ i, Fintype (α i)]
    (P : ∀ i, FinProb (α i)) (f : (∀ i, α i) → ℝ) (c : ι → ℝ)
    (hc : ∀ i, 0 ≤ c i)
    (hdiff : ∀ (x : ∀ i, α i) (i : ι) (y : α i),
      |f x - f (Function.update x i y)| ≤ c i)
    {t : ℝ} (ht : 0 ≤ t) (hden : 0 < ∑ i, c i ^ 2) :
    mass (productLaw P) (fun x => t ≤ mean (productLaw P) f - f x) ≤
      Real.exp (-2 * t ^ 2 / ∑ i, c i ^ 2) := by
  have hdiff' : ∀ (x : ∀ i, α i) (i : ι) (y : α i),
      |(-f x) - (-f (Function.update x i y))| ≤ c i := by
    intro x i y
    have : (-f x) - (-f (Function.update x i y)) = -(f x - f (Function.update x i y)) := by ring
    rw [this, abs_neg]
    exact hdiff x i y
  have hEneg : mean (productLaw P) (fun x => -f x) = -mean (productLaw P) f := by
    have := (productLaw P).expect_const_mul (-1) f
    simpa using this
  have h := mcdiarmid_upper P (fun x => -f x) c hc hdiff' ht hden
  have heq : (fun x => t ≤ mean (productLaw P) f - f x) =
      (fun x => t ≤ -f x - mean (productLaw P) (fun x => -f x)) := by
    ext x; rw [hEneg]; ring_nf
  rw [heq]
  exact h
private lemma bernstein_exp_ineq {u : ℝ} (hu0 : 0 ≤ u) (hu3 : u < 3) :
    Real.exp u - 1 - u ≤ u ^ 2 / (2 * (1 - u / 3)) := by
  have h1u : 0 < 1 - u / 3 := by linarith
  rw [le_div_iff₀ (by linarith)]
  set g : ℝ → ℝ := fun x => (1 - x / 3) * (Real.exp x - 1 - x) - x ^ 2 / 2
  set g' : ℝ → ℝ := fun x => (2 / 3 - x / 3) * Real.exp x - 2 / 3 - x / 3
  have hg_deriv : ∀ x : ℝ, HasDerivAt g (g' x) x := by
    intro x
    have h1 : HasDerivAt (fun t => 1 - t / 3) (-(1 / 3)) x := by
      simpa using ((hasDerivAt_id x).div_const (3 : ℝ)).const_sub 1
    have h2 : HasDerivAt (fun t => Real.exp t - 1 - t) (Real.exp x - 1) x := by
      have ha := (Real.hasDerivAt_exp x).sub_const (1 : ℝ)
      exact ha.sub (hasDerivAt_id x)
    have h3 : HasDerivAt (fun t => t ^ 2 / 2) x x := by
      have hp2 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
        simpa using hasDerivAt_pow 2 x
      convert hp2.div_const (2 : ℝ) using 1 <;> first | rfl | skip
      ring
    convert (h1.mul h2).sub h3 using 1 <;> first | rfl | skip
    dsimp only [g']; ring
  have hg'_deriv : ∀ x : ℝ, HasDerivAt g' ((1 - x) / 3 * Real.exp x - 1 / 3) x := by
    intro x
    have h1 : HasDerivAt (fun t => 2 / 3 - t / 3) (-(1 / 3)) x := by
      simpa using ((hasDerivAt_id x).div_const (3 : ℝ)).const_sub (2 / 3)
    have h2 := Real.hasDerivAt_exp x
    have h3 : HasDerivAt (fun t => t / 3) (1 / 3) x := by
      simpa using (hasDerivAt_id x).div_const (3 : ℝ)
    convert ((h1.mul h2).sub_const (2 / 3)).sub h3 using 1 <;> first | rfl | skip
    ring
  have hg'_anti : AntitoneOn g' (Set.Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun x _ => (hg'_deriv x).continuousAt.continuousWithinAt)
      (fun x _ => (hg'_deriv x).differentiableAt.differentiableWithinAt)
      (fun x hx => ?_)
    rw [(hg'_deriv x).deriv]
    have hx0 : 0 ≤ x := le_of_lt (by simpa [interior_Ici] using hx)
    have hprod_le : (1 - x) * Real.exp x ≤ 1 := by
      have h := Real.add_one_le_exp (-x)
      have hmul := mul_le_mul_of_nonneg_right h (Real.exp_pos x).le
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
      linarith
    linarith
  have hg'0 : g' 0 = 0 := by simp [g']
  have hg_anti : AntitoneOn g (Set.Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun x _ => (hg_deriv x).continuousAt.continuousWithinAt)
      (fun x _ => (hg_deriv x).differentiableAt.differentiableWithinAt)
      (fun x hx => ?_)
    rw [(hg_deriv x).deriv]
    have hx0 : 0 ≤ x := le_of_lt (by simpa [interior_Ici] using hx)
    linarith [hg'_anti (Set.mem_Ici.mpr le_rfl) hx0 hx0, hg'0]
  have hg0 : g 0 = 0 := by simp [g]
  have hgu : g u ≤ 0 := by simpa [hg0] using hg_anti (Set.mem_Ici.mpr le_rfl) hu0 hu0
  dsimp only [g] at hgu
  linarith
lemma bernstein_pi_upper {ι : Type} [Fintype ι] [DecidableEq ι] {α : ι → Type} [∀ i, Fintype (α i)]
    (P : ∀ i, FinProb (α i)) (f : ∀ i, α i → ℝ) {M v t : ℝ}
    (hM : 0 < M) (hv : 0 ≤ v) (ht : 0 ≤ t)
    (hbound : ∀ i x, 0 ≤ f i x ∧ f i x ≤ M)
    (hvar : ∑ i, mean (P i) (fun x => f i x ^ 2) ≤ v) :
    mass (productLaw P)
      (fun x => t ≤ (∑ i, f i (x i)) - ∑ i, mean (P i) (f i)) ≤
      Real.exp (-t ^ 2 / (2 * (v + M * t / 3))) := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp [prob_le_one]
  rcases eq_or_lt_of_le hv with rfl | hv_pos
  ·
    have hzero_i : ∀ i, mean (P i) (fun x => f i x ^ 2) = 0 := by
      intro i
      have hnn : ∀ j ∈ (Finset.univ : Finset ι), 0 ≤ mean (P j) (fun x => f j x ^ 2) :=
        fun j _ => Finset.sum_nonneg (fun x _ => mul_nonneg ((P j).nonneg x) (sq_nonneg _))
      have hsum0 : ∑ j, mean (P j) (fun x => f j x ^ 2) = 0 :=
        le_antisymm hvar (Finset.sum_nonneg hnn)
      exact (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum0 i (Finset.mem_univ i)
    have hzero_pt : ∀ i x, (P i).val x ≠ 0 → f i x = 0 := by
      intro i x hwx
      have hnn : ∀ y ∈ (Finset.univ : Finset (α i)), 0 ≤ (P i).val y * f i y ^ 2 :=
        fun y _ => mul_nonneg ((P i).nonneg y) (sq_nonneg _)
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp (hzero_i i) x (Finset.mem_univ x)
      rcases mul_eq_zero.mp h0 with hw0 | hf2
      · exact absurd hw0 hwx
      · exact sq_eq_zero_iff.mp hf2
    have hE0 : ∀ i, mean (P i) (f i) = 0 := by
      intro i
      refine Finset.sum_eq_zero (fun x _ => ?_)
      by_cases hwx : (P i).val x = 0
      · simp [hwx]
      · simp [hzero_pt i x hwx]
    have hprob0 : mass (productLaw P)
        (fun x => t ≤ (∑ i, f i (x i)) - ∑ i, mean (P i) (f i)) = 0 := by
      classical
      simp only [mass]
      refine Finset.sum_eq_zero (fun x hx => ?_)
      by_contra hwx
      have hwx_i : ∀ i, (P i).val (x i) ≠ 0 := by
        intro i hi
        apply hwx
        simp only [productLaw]
        exact Finset.prod_eq_zero (Finset.mem_univ i) hi
      have hfx : ∀ i, f i (x i) = 0 := fun i => hzero_pt i (x i) (hwx_i i)
      have ht_le := (Finset.mem_filter.mp hx).2
      simp [hfx, hE0] at ht_le
      linarith
    rw [hprob0]
    exact (Real.exp_pos _).le
  ·
    set denom := v + M * t / 3
    have hdenom : 0 < denom := by positivity
    set s := t / denom
    have hs : 0 < s := div_pos ht_pos hdenom
    have hsM : s * M < 3 := by
      dsimp only [s]
      rw [div_mul_eq_mul_div, div_lt_iff₀ hdenom]
      dsimp only [denom]
      linarith
    have h1sM : 0 < 1 - s * M / 3 := by linarith
    have hmgf_i : ∀ i, mean (P i) (fun y => Real.exp (s * (f i y - mean (P i) (f i)))) ≤
        Real.exp (s ^ 2 * mean (P i) (fun y => f i y ^ 2) / (2 * (1 - s * M / 3))) := by
      intro i
      have hpt : ∀ y : α i, Real.exp (s * f i y) ≤
          1 + s * f i y + s ^ 2 * f i y ^ 2 / (2 * (1 - s * M / 3)) := by
        intro y
        have hsy0 : 0 ≤ s * f i y := mul_nonneg hs.le (hbound i y).1
        have hsyM : s * f i y ≤ s * M := mul_le_mul_of_nonneg_left (hbound i y).2 hs.le
        have hsy3 : s * f i y < 3 := lt_of_le_of_lt hsyM hsM
        have hineq := bernstein_exp_ineq hsy0 hsy3
        have hden_le : 2 * (1 - s * M / 3) ≤ 2 * (1 - s * f i y / 3) := by linarith
        have hdiv_le : (s * f i y) ^ 2 / (2 * (1 - s * f i y / 3)) ≤
            (s * f i y) ^ 2 / (2 * (1 - s * M / 3)) :=
          div_le_div_of_nonneg_left (sq_nonneg _) (by linarith) hden_le
        have hsq : (s * f i y) ^ 2 = s ^ 2 * f i y ^ 2 := by ring
        rw [hsq] at hineq hdiv_le
        linarith
      have hE : mean (P i) (fun y => Real.exp (s * f i y)) ≤
          1 + s * mean (P i) (f i) +
            s ^ 2 * mean (P i) (fun y => f i y ^ 2) / (2 * (1 - s * M / 3)) := by
        calc mean (P i) (fun y => Real.exp (s * f i y))
            ≤ mean (P i) (fun y =>
                1 + s * f i y + s ^ 2 * f i y ^ 2 / (2 * (1 - s * M / 3))) :=
                (P i).expect_mono hpt
          _ = 1 + s * mean (P i) (f i) +
                s ^ 2 * mean (P i) (fun y => f i y ^ 2) / (2 * (1 - s * M / 3)) := by
                rw [(P i).expect_add, (P i).expect_add, (P i).expect_const,
                  (P i).expect_const_mul]
                have : (fun y => s ^ 2 * f i y ^ 2 / (2 * (1 - s * M / 3))) =
                    (fun y => (s ^ 2 / (2 * (1 - s * M / 3))) * f i y ^ 2) := by
                  ext y; ring
                rw [this, (P i).expect_const_mul]
                ring
      have hE_exp : mean (P i) (fun y => Real.exp (s * f i y)) ≤
          Real.exp (s * mean (P i) (f i) +
            s ^ 2 * mean (P i) (fun y => f i y ^ 2) / (2 * (1 - s * M / 3))) := by
        have h1 := Real.add_one_le_exp (s * mean (P i) (f i) +
          s ^ 2 * mean (P i) (fun y => f i y ^ 2) / (2 * (1 - s * M / 3)))
        linarith
      have hshift : mean (P i) (fun y => Real.exp (s * (f i y - mean (P i) (f i)))) =
          Real.exp (-s * mean (P i) (f i)) * mean (P i) (fun y => Real.exp (s * f i y)) := by
        rw [← (P i).expect_const_mul]
        congr 1; ext y; rw [← Real.exp_add]; congr 1; ring
      rw [hshift]
      calc Real.exp (-s * mean (P i) (f i)) * mean (P i) (fun y => Real.exp (s * f i y))
          ≤ Real.exp (-s * mean (P i) (f i)) *
              Real.exp (s * mean (P i) (f i) +
                s ^ 2 * mean (P i) (fun y => f i y ^ 2) / (2 * (1 - s * M / 3))) :=
              mul_le_mul_of_nonneg_left hE_exp (Real.exp_pos _).le
        _ = Real.exp (s ^ 2 * mean (P i) (fun y => f i y ^ 2) / (2 * (1 - s * M / 3))) := by
              rw [← Real.exp_add]; congr 1; ring
    have hmono : mass (productLaw P) (fun x => t ≤ (∑ i, f i (x i)) - ∑ i, mean (P i) (f i)) ≤
        mass (productLaw P) (fun x =>
          Real.exp (s * t) ≤ Real.exp (s * ((∑ i, f i (x i)) - ∑ i, mean (P i) (f i)))) :=
      (productLaw P).prob_mono (fun x hx => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx hs.le))
    have hmarkov := (productLaw P).markov
      (f := fun x => Real.exp (s * ((∑ i, f i (x i)) - ∑ i, mean (P i) (f i))))
      (fun _ => (Real.exp_pos _).le) (Real.exp_pos (s * t))
    have hprod : mean (productLaw P)
        (fun x => Real.exp (s * ((∑ i, f i (x i)) - ∑ i, mean (P i) (f i)))) =
        ∏ i, mean (P i) (fun y => Real.exp (s * (f i y - mean (P i) (f i)))) := by
      rw [← expect_pi_prod]
      congr 1; ext x; rw [← Real.exp_sum]; congr 1
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    have hmgf_prod : ∏ i, mean (P i) (fun y => Real.exp (s * (f i y - mean (P i) (f i)))) ≤
        Real.exp (s ^ 2 * v / (2 * (1 - s * M / 3))) := by
      calc ∏ i, mean (P i) (fun y => Real.exp (s * (f i y - mean (P i) (f i))))
          ≤ ∏ i, Real.exp (s ^ 2 * mean (P i) (fun y => f i y ^ 2) / (2 * (1 - s * M / 3))) := by
              gcongr with i _
              · intro i _
                exact Finset.sum_nonneg (fun y _ => mul_nonneg ((P i).nonneg y) (Real.exp_pos _).le)
              · exact hmgf_i i
        _ = Real.exp (s ^ 2 * (∑ i, mean (P i) (fun y => f i y ^ 2)) / (2 * (1 - s * M / 3))) := by
              rw [← Real.exp_sum]; congr 1
              rw [← Finset.sum_div, ← Finset.mul_sum]
        _ ≤ Real.exp (s ^ 2 * v / (2 * (1 - s * M / 3))) := by
              refine Real.exp_le_exp.mpr ?_
              exact div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left hvar (sq_nonneg s)) (by linarith)
    calc mass (productLaw P) (fun x => t ≤ (∑ i, f i (x i)) - ∑ i, mean (P i) (f i))
        ≤ mean (productLaw P)
            (fun x => Real.exp (s * ((∑ i, f i (x i)) - ∑ i, mean (P i) (f i)))) /
            Real.exp (s * t) := le_trans hmono hmarkov
      _ ≤ Real.exp (s ^ 2 * v / (2 * (1 - s * M / 3))) / Real.exp (s * t) := by
            rw [hprod]
            exact div_le_div_of_nonneg_right hmgf_prod (Real.exp_pos _).le
      _ = Real.exp (-t ^ 2 / (2 * denom)) := by
            rw [← Real.exp_sub]
            congr 1
            have h1sM_eq : 1 - s * M / 3 = v / denom := by
              dsimp only [s, denom]; field_simp [hdenom.ne']; ring
            rw [h1sM_eq]
            dsimp only [s]
            field_simp [hdenom.ne', hv_pos.ne']
            ring
omit [Fintype Ω] in
private lemma filtration_refine_le {T : ℕ} {β : Fin (T + 1) → Type}
    (π : ∀ k : Fin (T + 1), Ω → β k)
    (href : ∀ (k : Fin T) (ω₁ ω₂ : Ω),
      π k.succ ω₁ = π k.succ ω₂ → π k.castSucc ω₁ = π k.castSucc ω₂)
    {j k : Fin (T + 1)} (hjk : j ≤ k) {ω₁ ω₂ : Ω}
    (h : π k ω₁ = π k ω₂) : π j ω₁ = π j ω₂ := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Fin.le_def.mp hjk)
  induction d generalizing k with
  | zero =>
      have : j = k := Fin.ext (by omega)
      subst this; exact h
  | succ d ih =>
      have hk_pos : 0 < k.1 := by omega
      let k' : Fin T := ⟨k.1 - 1, by omega⟩
      have hk'_succ : k'.succ = k := Fin.ext (by simp [k']; omega)
      have hprev : π k'.castSucc ω₁ = π k'.castSucc ω₂ :=
        href k' ω₁ ω₂ (hk'_succ.symm ▸ h)
      exact ih (k := k'.castSucc) (Fin.le_def.mpr (by simp [k']; omega)) hprev (by simp [k']; omega)
private lemma exists_factor_of_fiber_const {β : Type} (π : Ω → β) (h : Ω → ℝ)
    (hconst : ∀ ω₁ ω₂, π ω₁ = π ω₂ → h ω₁ = h ω₂) :
    ∃ g : β → ℝ, ∀ ω, h ω = g (π ω) := by
  classical
  refine ⟨fun b => if hb : ∃ ω, π ω = b then h hb.choose else 0, fun ω => ?_⟩
  have hb : ∃ ω', π ω' = π ω := ⟨ω, rfl⟩
  simp only [hb, ↓reduceDIte]
  exact hconst ω hb.choose hb.choose_spec.symm
private lemma condExpect_exp_le_hoeffding {β : Type} (P : FinProb Ω) (π : Ω → β)
    {D : Ω → ℝ} {a b s : ℝ} (hD : ∀ ω, a ≤ D ω ∧ D ω ≤ b)
    (hsuper : ∀ ω, conditional P π D ω ≤ 0) (hs : 0 ≤ s) (ω : Ω) :
    conditional P π (fun ω' => Real.exp (s * D ω')) ω ≤ Real.exp (s ^ 2 * (b - a) ^ 2 / 8) := by
  classical
  set F := Finset.univ.filter (fun ω' => π ω' = π ω)
  set W := ∑ ω' ∈ F, P.val ω'
  by_cases hW : W = 0
  · simp only [conditional, F, W, hW, ↓reduceIte]
    exact (Real.exp_pos _).le
  · have hW_pos : 0 < W := lt_of_le_of_ne (Finset.sum_nonneg (fun ω' _ => P.nonneg ω')) (Ne.symm hW)
    let Q : FinProb Ω :=
      ⟨fun ω' => if ω' ∈ F then P.val ω' / W else 0, fun ω' => by
          dsimp only
          split_ifs
          · exact div_nonneg (P.nonneg ω') hW_pos.le
          · exact le_rfl, by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.filter_mem_eq_inter,
            Finset.univ_inter, ← Finset.sum_div, div_self hW]⟩
    have hQ_expect : ∀ g : Ω → ℝ, mean Q g = conditional P π g ω := by
      intro g
      simp only [mean, Q, conditional, F, W, hW, ↓reduceIte]
      calc ∑ ω', (if ω' ∈ F then P.val ω' / W else 0) * g ω'
          = ∑ ω' ∈ F, P.val ω' / W * g ω' := by
              simp_rw [ite_mul, zero_mul]
              rw [Finset.sum_ite_mem, Finset.univ_inter]
        _ = (∑ ω' ∈ F, P.val ω' * g ω') / W := by
              rw [Finset.sum_div]
              refine Finset.sum_congr rfl (fun ω' _ => by ring)
    have hhoeff := Q.hoeffding_mgf hD s
    have hQD : mean Q D ≤ 0 := by rw [hQ_expect]; exact hsuper ω
    have hshift : mean Q (fun ω' => Real.exp (s * D ω')) =
        Real.exp (s * mean Q D) * mean Q (fun ω' => Real.exp (s * (D ω' - mean Q D))) := by
      rw [← Q.expect_const_mul]
      congr 1; ext ω'; rw [← Real.exp_add]; congr 1; ring
    rw [← hQ_expect, hshift]
    calc Real.exp (s * mean Q D) * mean Q (fun ω' => Real.exp (s * (D ω' - mean Q D)))
        ≤ 1 * Real.exp (s ^ 2 * (b - a) ^ 2 / 8) := by
            refine mul_le_mul ?_ hhoeff
              (Finset.sum_nonneg (fun ω' _ => mul_nonneg (Q.nonneg ω') (Real.exp_pos _).le))
              zero_le_one
            rw [← Real.exp_zero]
            exact Real.exp_le_exp.mpr (mul_nonpos_of_nonneg_of_nonpos hs hQD)
      _ = Real.exp (s ^ 2 * (b - a) ^ 2 / 8) := one_mul _
lemma azuma_hoeffding_upper {T : ℕ} {β : Fin (T + 1) → Type}
    (P : FinProb Ω) (π : ∀ k : Fin (T + 1), Ω → β k)
    (href : ∀ (k : Fin T) (ω₁ ω₂ : Ω),
      π k.succ ω₁ = π k.succ ω₂ → π k.castSucc ω₁ = π k.castSucc ω₂)
    (D : Fin T → Ω → ℝ) (a b : Fin T → ℝ)
    (hadapt : ∀ (k : Fin T) (ω₁ ω₂ : Ω), π k.succ ω₁ = π k.succ ω₂ → D k ω₁ = D k ω₂)
    (hbound : ∀ (k : Fin T) (ω : Ω), a k ≤ D k ω ∧ D k ω ≤ b k)
    (hsuper : ∀ (k : Fin T) (ω : Ω), conditional P (π k.castSucc) (D k) ω ≤ 0)
    {t : ℝ} (ht : 0 ≤ t) (hden : 0 < ∑ k : Fin T, (b k - a k) ^ 2) :
    mass P (fun ω => t ≤ ∑ k : Fin T, D k ω) ≤
      Real.exp (-2 * t ^ 2 / ∑ k : Fin T, (b k - a k) ^ 2) := by
  have hmgf : ∀ (m : ℕ) (hm : m ≤ T) {s : ℝ} (hs : 0 ≤ s),
      mean P (fun ω => Real.exp (s * ∑ k : Fin m, D ⟨k.1, lt_of_lt_of_le k.2 hm⟩ ω)) ≤
        Real.exp (s ^ 2 / 8 * ∑ k : Fin m, (b ⟨k.1, lt_of_lt_of_le k.2 hm⟩ -
          a ⟨k.1, lt_of_lt_of_le k.2 hm⟩) ^ 2) := by
    intro m hm s hs
    induction m with
    | zero =>
        simp [expect_const]
    | succ m ih =>
        have hm' : m ≤ T := Nat.le_of_succ_le hm
        let km : Fin T := ⟨m, hm⟩
        set S : Ω → ℝ := fun ω =>
          Real.exp (s * ∑ k : Fin m, D ⟨k.1, lt_of_lt_of_le k.2 hm'⟩ ω)
        have hS_const : ∀ ω₁ ω₂, π km.castSucc ω₁ = π km.castSucc ω₂ → S ω₁ = S ω₂ := by
          intro ω₁ ω₂ hπ
          dsimp only [S]
          congr 2
          refine Finset.sum_congr rfl (fun k _ => ?_)
          let kj : Fin T := ⟨k.1, lt_of_lt_of_le k.2 hm'⟩
          have hle : kj.succ ≤ km.castSucc := Fin.le_def.mpr (by simp [kj, km])
          exact hadapt kj ω₁ ω₂ (filtration_refine_le π href hle hπ)
        obtain ⟨g, hg⟩ := exists_factor_of_fiber_const (π km.castSucc) S hS_const
        have hsplit : mean P (fun ω =>
              Real.exp (s * ∑ k : Fin (m + 1), D ⟨k.1, lt_of_lt_of_le k.2 hm⟩ ω)) =
            mean P (fun ω => g (π km.castSucc ω) * Real.exp (s * D km ω)) := by
          congr 1; ext ω
          rw [← hg ω, Fin.sum_univ_castSucc, mul_add, Real.exp_add]
          simp only [Fin.val_castSucc, Fin.val_last, S, km]
        rw [hsplit, ← P.expect_mul_condExpect_eq (π km.castSucc) g]
        have hstep : mean P (fun ω =>
              g (π km.castSucc ω) * conditional P (π km.castSucc) (fun ω' => Real.exp (s * D km ω')) ω) ≤
            Real.exp (s ^ 2 * (b km - a km) ^ 2 / 8) * mean P S := by
          calc mean P (fun ω =>
                  g (π km.castSucc ω) *
                    conditional P (π km.castSucc) (fun ω' => Real.exp (s * D km ω')) ω)
              ≤ mean P (fun ω =>
                  Real.exp (s ^ 2 * (b km - a km) ^ 2 / 8) * S ω) := by
                  refine P.expect_mono (fun ω => ?_)
                  rw [← hg ω, mul_comm (Real.exp _) (S ω)]
                  exact mul_le_mul_of_nonneg_left
                    (P.condExpect_exp_le_hoeffding (π km.castSucc) (hbound km) (hsuper km) hs ω)
                    (Real.exp_pos _).le
            _ = Real.exp (s ^ 2 * (b km - a km) ^ 2 / 8) * mean P S :=
                  P.expect_const_mul _ _
        calc mean P (fun ω =>
                g (π km.castSucc ω) *
                  conditional P (π km.castSucc) (fun ω' => Real.exp (s * D km ω')) ω)
            ≤ Real.exp (s ^ 2 * (b km - a km) ^ 2 / 8) * mean P S := hstep
          _ ≤ Real.exp (s ^ 2 * (b km - a km) ^ 2 / 8) *
                Real.exp (s ^ 2 / 8 * ∑ k : Fin m, (b ⟨k.1, lt_of_lt_of_le k.2 hm'⟩ -
                  a ⟨k.1, lt_of_lt_of_le k.2 hm'⟩) ^ 2) :=
                mul_le_mul_of_nonneg_left (ih hm') (Real.exp_pos _).le
          _ = Real.exp (s ^ 2 / 8 * ∑ k : Fin (m + 1), (b ⟨k.1, lt_of_lt_of_le k.2 hm⟩ -
                a ⟨k.1, lt_of_lt_of_le k.2 hm⟩) ^ 2) := by
                rw [← Real.exp_add, Fin.sum_univ_castSucc]
                congr 1
                simp only [Fin.val_castSucc, Fin.val_last]
                ring
  set V := ∑ k : Fin T, (b k - a k) ^ 2
  set s := 4 * t / V
  have hs : 0 ≤ s := div_nonneg (by linarith) hden.le
  have hmono : mass P (fun ω => t ≤ ∑ k : Fin T, D k ω) ≤
      mass P (fun ω => Real.exp (s * t) ≤ Real.exp (s * ∑ k : Fin T, D k ω)) :=
    P.prob_mono (fun ω hω => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hω hs))
  have hmarkov := P.markov (f := fun ω => Real.exp (s * ∑ k : Fin T, D k ω))
    (fun _ => (Real.exp_pos _).le) (Real.exp_pos (s * t))
  have hmgfT := hmgf T le_rfl hs
  calc mass P (fun ω => t ≤ ∑ k : Fin T, D k ω)
      ≤ mean P (fun ω => Real.exp (s * ∑ k : Fin T, D k ω)) / Real.exp (s * t) :=
          le_trans hmono hmarkov
    _ ≤ Real.exp (s ^ 2 / 8 * V) / Real.exp (s * t) :=
          div_le_div_of_nonneg_right hmgfT (Real.exp_pos _).le
    _ = Real.exp (-2 * t ^ 2 / V) := by
          rw [← Real.exp_sub]
          congr 1
          dsimp only [s]
          field_simp [hden.ne']
          ring
lemma doob_maximal_condExpect {T : ℕ} {β : Fin (T + 1) → Type}
    (P : FinProb Ω) (π : ∀ k : Fin (T + 1), Ω → β k)
    (href : ∀ (k : Fin T) (ω₁ ω₂ : Ω),
      π k.succ ω₁ = π k.succ ω₂ → π k.castSucc ω₁ = π k.castSucc ω₂)
    {X : Ω → ℝ} (hX : ∀ ω, 0 ≤ X ω) {lam : ℝ} (hlam : 0 < lam) :
    mass P (fun ω => ∃ k : Fin (T + 1), lam ≤ conditional P (π k) X ω) ≤
      mean P X / lam := by
  classical
  let A : Fin (T + 1) → Ω → Prop := fun k ω =>
    lam ≤ conditional P (π k) X ω ∧ ∀ j : Fin (T + 1), j < k → conditional P (π j) X ω < lam
  have hA_disj : ∀ k₁ k₂ ω, A k₁ ω → A k₂ ω → k₁ = k₂ := by
    intro k₁ k₂ ω h1 h2
    rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
    · linarith [h1.1, h2.2 k₁ hlt]
    · rfl
    · linarith [h2.1, h1.2 k₂ hgt]
  have hA_cover : ∀ ω, (∃ k : Fin (T + 1), lam ≤ conditional P (π k) X ω) ↔
      ∃ k : Fin (T + 1), A k ω := by
    intro ω
    constructor
    · rintro ⟨k, hk⟩
      let S : Finset (Fin (T + 1)) := Finset.univ.filter (fun j => lam ≤ conditional P (π j) X ω)
      have hS : S.Nonempty := ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
      let k₀ := S.min' hS
      have hk₀_mem : k₀ ∈ S := Finset.min'_mem S hS
      refine ⟨k₀, (Finset.mem_filter.mp hk₀_mem).2, fun j hj => ?_⟩
      by_contra hnot
      have hj_mem : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, not_lt.mp hnot⟩
      exact not_le_of_gt hj (Finset.min'_le S j hj_mem)
    · rintro ⟨k, hk⟩
      exact ⟨k, hk.1⟩
  have hA_meas : ∀ k : Fin (T + 1),
      ∃ g : β k → ℝ, ∀ ω, (if A k ω then (1 : ℝ) else 0) = g (π k ω) := by
    intro k
    refine exists_factor_of_fiber_const (π k) (fun ω => if A k ω then (1 : ℝ) else 0) ?_
    intro ω₁ ω₂ hπ
    have hce_eq : ∀ j : Fin (T + 1), j ≤ k → conditional P (π j) X ω₁ = conditional P (π j) X ω₂ := by
      intro j hjk
      have hπj := filtration_refine_le π href hjk hπ
      simp only [conditional, hπj]
    have hiff : A k ω₁ ↔ A k ω₂ := by
      simp only [A, hce_eq k le_rfl]
      constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨h1, fun j hj => ?_⟩
      · rw [← hce_eq j hj.le]; exact h2 j hj
      · rw [hce_eq j hj.le]; exact h2 j hj
    simp [hiff]
  have hstep : ∀ k : Fin (T + 1),
      lam * mass P (A k) ≤ mean P (fun ω => (if A k ω then (1 : ℝ) else 0) * X ω) := by
    intro k
    obtain ⟨g, hg⟩ := hA_meas k
    have hprob_eq : lam * mass P (A k) = mean P (fun ω => lam * (if A k ω then (1 : ℝ) else 0)) := by
      rw [P.prob_eq_expect_indicator, ← P.expect_const_mul]
      congr 1; ext ω; by_cases h : A k ω <;> simp [h]
    rw [hprob_eq]
    calc mean P (fun ω => lam * (if A k ω then (1 : ℝ) else 0))
        ≤ mean P (fun ω => (if A k ω then (1 : ℝ) else 0) * conditional P (π k) X ω) := by
            refine P.expect_mono (fun ω => ?_)
            by_cases h : A k ω
            · simp only [h, ↓reduceIte, mul_one, one_mul]
              exact h.1
            · simp [h]
      _ = mean P (fun ω => g (π k ω) * conditional P (π k) X ω) := by
            congr 1; ext ω; rw [hg ω]
      _ = mean P (fun ω => g (π k ω) * X ω) := P.expect_mul_condExpect_eq (π k) g X
      _ = mean P (fun ω => (if A k ω then (1 : ℝ) else 0) * X ω) := by
            congr 1; ext ω; rw [hg ω]
  rw [le_div_iff₀ hlam, mul_comm]
  calc lam * mass P (fun ω => ∃ k : Fin (T + 1), lam ≤ conditional P (π k) X ω)
      ≤ lam * ∑ k : Fin (T + 1), mass P (A k) := by
          refine mul_le_mul_of_nonneg_left ?_ hlam.le
          calc mass P (fun ω => ∃ k : Fin (T + 1), lam ≤ conditional P (π k) X ω)
              ≤ mass P (fun ω => ∃ k ∈ (Finset.univ : Finset (Fin (T + 1))), A k ω) := by
                  refine P.prob_mono (fun ω hω => ?_)
                  obtain ⟨k, hk⟩ := (hA_cover ω).mp hω
                  exact ⟨k, Finset.mem_univ k, hk⟩
            _ ≤ ∑ k : Fin (T + 1), mass P (A k) := P.prob_exists_finset_le Finset.univ A
    _ = ∑ k : Fin (T + 1), lam * mass P (A k) := Finset.mul_sum _ _ _
    _ ≤ ∑ k : Fin (T + 1), mean P (fun ω => (if A k ω then (1 : ℝ) else 0) * X ω) :=
          Finset.sum_le_sum (fun k _ => hstep k)
    _ = mean P (fun ω => ∑ k : Fin (T + 1), (if A k ω then (1 : ℝ) else 0) * X ω) :=
          (P.expect_sum Finset.univ _).symm
    _ ≤ mean P X := by
          refine P.expect_mono (fun ω => ?_)
          rw [← Finset.sum_mul]
          have hsum_le : (∑ k : Fin (T + 1), if A k ω then (1 : ℝ) else 0) ≤ 1 := by
            by_cases h : ∃ k : Fin (T + 1), A k ω
            · obtain ⟨k₀, hk₀⟩ := h
              have : (∑ k : Fin (T + 1), if A k ω then (1 : ℝ) else 0) = 1 := by
                rw [Finset.sum_eq_single k₀]
                · simp [hk₀]
                · intro k _ hne
                  have : ¬ A k ω := fun hk => hne (hA_disj k k₀ ω hk hk₀)
                  simp [this]
                · intro hmem; exact absurd (Finset.mem_univ k₀) hmem
              linarith
            · push Not at h
              simp [h]
          calc (∑ k : Fin (T + 1), if A k ω then (1 : ℝ) else 0) * X ω
              ≤ 1 * X ω := mul_le_mul_of_nonneg_right hsum_le (hX ω)
            _ = X ω := one_mul _
private lemma exp_neg_le_quadratic {y : ℝ} (hy : 0 ≤ y) :
    Real.exp (-y) ≤ 1 - y + y ^ 2 / 2 := by
  set h : ℝ → ℝ := fun x => 1 - x + x ^ 2 / 2 - Real.exp (-x)
  have hh_deriv : ∀ x : ℝ, HasDerivAt h (-1 + x + Real.exp (-x)) x := by
    intro x
    have h1 : HasDerivAt (fun t => 1 - t) (-1) x := by
      simpa using (hasDerivAt_id x).const_sub 1
    have h2 : HasDerivAt (fun t => t ^ 2 / 2) x x := by
      have hp2 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
        simpa using hasDerivAt_pow 2 x
      convert hp2.div_const (2 : ℝ) using 1 <;> first | rfl | skip
      ring
    have h3 : HasDerivAt (fun t => Real.exp (-t)) (-Real.exp (-x)) x := by
      convert (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x) using 1 <;> first | rfl | skip
      ring
    convert (h1.add h2).sub h3 using 1 <;> first | rfl | skip
    ring
  have hh_mono : MonotoneOn h (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x _ => (hh_deriv x).continuousAt.continuousWithinAt)
      (fun x _ => (hh_deriv x).differentiableAt.differentiableWithinAt)
      (fun x _ => ?_)
    rw [(hh_deriv x).deriv]
    linarith [Real.add_one_le_exp (-x)]
  have hh0 : h 0 = 0 := by simp [h]
  have hhy : 0 ≤ h y := by simpa [hh0] using hh_mono (Set.mem_Ici.mpr le_rfl) hy hy
  dsimp only [h] at hhy
  linarith
lemma chernoff_pi_lower {ι : Type} [Fintype ι] [DecidableEq ι] {α : ι → Type} [∀ i, Fintype (α i)]
    (P : ∀ i, FinProb (α i)) (f : ∀ i, α i → ℝ)
    (h01 : ∀ i x, 0 ≤ f i x ∧ f i x ≤ 1)
    {μ δ : ℝ} (hμ : μ ≤ ∑ i, mean (P i) (f i)) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    mass (productLaw P) (fun x => ∑ i, f i (x i) ≤ (1 - δ) * μ) ≤
      Real.exp (-δ ^ 2 * μ / 2) := by
  rcases le_or_gt μ 0 with hμ0 | hμ_pos
  · have hexp : 0 ≤ -δ ^ 2 * μ / 2 := by nlinarith
    exact le_trans ((productLaw P).prob_le_one _) (Real.one_le_exp hexp)
  · have hmgf_i : ∀ i, mean (P i) (fun y => Real.exp (-δ * f i y)) ≤
        Real.exp ((-δ + δ ^ 2 / 2) * mean (P i) (f i)) := by
      intro i
      have hpt : ∀ y : α i, Real.exp (-δ * f i y) ≤ 1 + (-δ + δ ^ 2 / 2) * f i y := by
        intro y
        have hdy : 0 ≤ δ * f i y := mul_nonneg hδ0 (h01 i y).1
        have hq := exp_neg_le_quadratic hdy
        have hsq : f i y ^ 2 ≤ f i y := by nlinarith [(h01 i y).1, (h01 i y).2]
        have hsq' : (δ * f i y) ^ 2 / 2 ≤ δ ^ 2 / 2 * f i y := by
          have : (δ * f i y) ^ 2 = δ ^ 2 * f i y ^ 2 := by ring
          rw [this]
          nlinarith
        have hneg : -(δ * f i y) = -δ * f i y := by ring
        rw [hneg] at hq
        linarith
      have hE : mean (P i) (fun y => Real.exp (-δ * f i y)) ≤
          1 + (-δ + δ ^ 2 / 2) * mean (P i) (f i) := by
        calc mean (P i) (fun y => Real.exp (-δ * f i y))
            ≤ mean (P i) (fun y => 1 + (-δ + δ ^ 2 / 2) * f i y) := (P i).expect_mono hpt
          _ = 1 + (-δ + δ ^ 2 / 2) * mean (P i) (f i) := by
                rw [(P i).expect_add, (P i).expect_const, (P i).expect_const_mul]
      linarith [Real.add_one_le_exp ((-δ + δ ^ 2 / 2) * mean (P i) (f i))]
    have hmono : mass (productLaw P) (fun x => ∑ i, f i (x i) ≤ (1 - δ) * μ) ≤
        mass (productLaw P) (fun x =>
          Real.exp (-δ * ((1 - δ) * μ)) ≤ Real.exp (-δ * ∑ i, f i (x i))) := by
      refine (productLaw P).prob_mono (fun x hx => Real.exp_le_exp.mpr ?_)
      nlinarith
    have hmarkov := (productLaw P).markov
      (f := fun x => Real.exp (-δ * ∑ i, f i (x i)))
      (fun _ => (Real.exp_pos _).le) (Real.exp_pos (-δ * ((1 - δ) * μ)))
    have hprod : mean (productLaw P) (fun x => Real.exp (-δ * ∑ i, f i (x i))) =
        ∏ i, mean (P i) (fun y => Real.exp (-δ * f i y)) := by
      rw [← expect_pi_prod]
      congr 1; ext x; rw [← Real.exp_sum, Finset.mul_sum]
    have hmgf_prod : ∏ i, mean (P i) (fun y => Real.exp (-δ * f i y)) ≤
        Real.exp ((-δ + δ ^ 2 / 2) * μ) := by
      calc ∏ i, mean (P i) (fun y => Real.exp (-δ * f i y))
          ≤ ∏ i, Real.exp ((-δ + δ ^ 2 / 2) * mean (P i) (f i)) := by
              gcongr with i _
              · intro i _
                exact Finset.sum_nonneg (fun y _ => mul_nonneg ((P i).nonneg y) (Real.exp_pos _).le)
              · exact hmgf_i i
        _ = Real.exp ((-δ + δ ^ 2 / 2) * ∑ i, mean (P i) (f i)) := by
              rw [← Real.exp_sum, ← Finset.mul_sum]
        _ ≤ Real.exp ((-δ + δ ^ 2 / 2) * μ) := by
              refine Real.exp_le_exp.mpr ?_
              have hneg : -δ + δ ^ 2 / 2 ≤ 0 := by nlinarith
              exact mul_le_mul_of_nonpos_left hμ hneg
    calc mass (productLaw P) (fun x => ∑ i, f i (x i) ≤ (1 - δ) * μ)
        ≤ mean (productLaw P) (fun x => Real.exp (-δ * ∑ i, f i (x i))) /
            Real.exp (-δ * ((1 - δ) * μ)) := le_trans hmono hmarkov
      _ ≤ Real.exp ((-δ + δ ^ 2 / 2) * μ) / Real.exp (-δ * ((1 - δ) * μ)) := by
            rw [hprod]
            exact div_le_div_of_nonneg_right hmgf_prod (Real.exp_pos _).le
      _ = Real.exp (-δ ^ 2 * μ / 2) := by
            rw [← Real.exp_sub]; congr 1; ring
lemma entropy_budget :
    let rec entropyVal {Ω : Type} [Fintype Ω] (P : FinProb Ω) (g : Ω → ℝ) : ℝ :=
      mean P (fun ω => g ω * Real.log (g ω)) - mean P g * Real.log (mean P g)
    let rec coordEnt {ι : Type} [Fintype ι] [DecidableEq ι]
        {α : ι → Type} [∀ i, Fintype (α i)] (P : ∀ i, FinProb (α i))
        (i : ι) (g : (∀ j, α j) → ℝ) (x : ∀ j, α j) : ℝ :=
      entropyVal (P i) (fun y => g (Function.update x i y))
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {α : ι → Type} [∀ i, Fintype (α i)]
        (P : ∀ i, FinProb (α i)) (g : (∀ i, α i) → ℝ) (b : ι → ℝ),
      let F := fun i => mean (productLaw P) (coordEnt P i g)
      let h := entropyVal (productLaw P) g
      h ≤ ∑ i, F i → (∀ i, F i ≤ b i) → h ≤ ∑ i, b i := by
  intro ι j d α f P g b F h hs hi
  exact hs.trans (Finset.sum_le_sum fun i _ => hi i)
namespace entropy_budget
end entropy_budget
open entropy_budget
private lemma expect_pos_of_pos (P : FinProb Ω) {g : Ω → ℝ} (hg : ∀ ω, 0 < g ω) :
    0 < mean P g := by
  have hex : ∃ ω : Ω, 0 < P.val ω := by
    by_contra h
    push Not at h
    have h0 : ∀ ω, P.val ω = 0 := fun ω => le_antisymm (h ω) (P.nonneg ω)
    have hsum : ∑ ω, P.val ω = 0 := Finset.sum_eq_zero (fun ω _ => h0 ω)
    linarith [P.sum_one]
  obtain ⟨ω₀, hω₀⟩ := hex
  have hterm : 0 < P.val ω₀ * g ω₀ := mul_pos hω₀ (hg ω₀)
  have hle : P.val ω₀ * g ω₀ ≤ ∑ ω, P.val ω * g ω :=
    Finset.single_le_sum (fun ω _ => mul_nonneg (P.nonneg ω) (hg ω).le) (Finset.mem_univ ω₀)
  exact lt_of_lt_of_le hterm hle
private lemma kl_duality_aux (P : FinProb Ω) {g : Ω → ℝ} (hg : ∀ ω, 0 < g ω) (h : Ω → ℝ) :
    mean P (fun ω => g ω * h ω) ≤
      entropyVal P g + mean P g * Real.log (mean P (fun ω => Real.exp (h ω))) := by
  have hEg : 0 < mean P g := P.expect_pos_of_pos hg
  have hEexp : 0 < mean P (fun ω => Real.exp (h ω)) :=
    P.expect_pos_of_pos (fun ω => Real.exp_pos (h ω))
  have hpt : ∀ ω,
      g ω * (h ω - Real.log (mean P (fun ω' => Real.exp (h ω'))) -
        (Real.log (g ω) - Real.log (mean P g))) ≤
      mean P g * (Real.exp (h ω) / mean P (fun ω' => Real.exp (h ω'))) - g ω := by
    intro ω
    set a := g ω / mean P g
    set b := Real.exp (h ω) / mean P (fun ω' => Real.exp (h ω'))
    have ha : 0 < a := div_pos (hg ω) hEg
    have hb : 0 < b := div_pos (Real.exp_pos (h ω)) hEexp
    have hlog : Real.log (b / a) ≤ b / a - 1 := Real.log_le_sub_one_of_pos (div_pos hb ha)
    have hmul : a * Real.log (b / a) ≤ b - a := by
      have := mul_le_mul_of_nonneg_left hlog ha.le
      rwa [mul_sub, mul_one, mul_div_cancel₀ _ ha.ne'] at this
    have hmul2 : mean P g * (a * Real.log (b / a)) ≤ mean P g * (b - a) :=
      mul_le_mul_of_nonneg_left hmul hEg.le
    have hlog_eq : Real.log (b / a) =
        h ω - Real.log (mean P (fun ω' => Real.exp (h ω'))) -
          (Real.log (g ω) - Real.log (mean P g)) := by
      rw [Real.log_div hb.ne' ha.ne']
      dsimp only [a, b]
      rw [Real.log_div (Real.exp_pos _).ne' hEexp.ne', Real.log_exp,
        Real.log_div (hg ω).ne' hEg.ne']
    have hga : mean P g * a = g ω := mul_div_cancel₀ _ hEg.ne'
    have hlhs : mean P g * (a * Real.log (b / a)) =
        g ω * (h ω - Real.log (mean P (fun ω' => Real.exp (h ω'))) -
          (Real.log (g ω) - Real.log (mean P g))) := by
      rw [← mul_assoc, hga, hlog_eq]
    have hrhs : mean P g * (b - a) =
        mean P g * (Real.exp (h ω) / mean P (fun ω' => Real.exp (h ω'))) - g ω := by
      rw [mul_sub, hga]
    linarith
  have hE := P.expect_mono hpt
  have hRHS_eq : mean P (fun ω =>
      mean P g * (Real.exp (h ω) / mean P (fun ω' => Real.exp (h ω'))) - g ω) = 0 := by
    rw [P.expect_sub, P.expect_const_mul]
    have hdiv : mean P (fun ω => Real.exp (h ω) / mean P (fun ω' => Real.exp (h ω'))) = 1 := by
      have : (fun ω => Real.exp (h ω) / mean P (fun ω' => Real.exp (h ω'))) =
          (fun ω => (mean P (fun ω' => Real.exp (h ω')))⁻¹ * Real.exp (h ω)) := by
        ext ω; rw [div_eq_inv_mul]
      rw [this, P.expect_const_mul, inv_mul_cancel₀ hEexp.ne']
    rw [hdiv, mul_one, sub_self]
  have hLHS_eq : mean P (fun ω =>
      g ω * (h ω - Real.log (mean P (fun ω' => Real.exp (h ω'))) -
        (Real.log (g ω) - Real.log (mean P g)))) =
      mean P (fun ω => g ω * h ω) -
        mean P g * Real.log (mean P (fun ω' => Real.exp (h ω'))) - entropyVal P g := by
    have h1 : (fun ω => g ω * (h ω - Real.log (mean P (fun ω' => Real.exp (h ω'))) -
        (Real.log (g ω) - Real.log (mean P g)))) =
        (fun ω => g ω * h ω - Real.log (mean P (fun ω' => Real.exp (h ω'))) * g ω -
          g ω * Real.log (g ω) + Real.log (mean P g) * g ω) := by
      ext ω; ring
    rw [h1, P.expect_add, P.expect_sub, P.expect_sub, P.expect_const_mul, P.expect_const_mul, entropyVal]
    ring
  linarith
private lemma entropy_prod (P : FinProb Ω₁) (Q : FinProb Ω₂)
    {g : Ω₁ × Ω₂ → ℝ} (hg : ∀ p, 0 < g p) :
    entropyVal (independent P Q) g ≤
      mean P (fun x => entropyVal Q (fun y => g (x, y))) +
      mean Q (fun y => entropyVal P (fun x => g (x, y))) := by
  set g₁ : Ω₁ → ℝ := fun x => mean Q (fun y => g (x, y))
  have hg₁ : ∀ x, 0 < g₁ x := fun x => Q.expect_pos_of_pos (fun y => hg (x, y))
  have hEg₁ : mean P g₁ = mean (independent P Q) g := by
    simp only [g₁, mean, independent, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun y _ => by ring)
  have hchain : entropyVal (independent P Q) g =
      mean P (fun x => entropyVal Q (fun y => g (x, y))) + entropyVal P g₁ := by
    simp only [entropyVal, hEg₁]
    have h1 : mean (independent P Q) (fun p => g p * Real.log (g p)) =
        mean P (fun x => mean Q (fun y => g (x, y) * Real.log (g (x, y)))) := by
      simp only [mean, independent, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun y _ => by ring)
    rw [h1]
    have h2 : mean P (fun x => mean Q (fun y => g (x, y) * Real.log (g (x, y))) -
        g₁ x * Real.log (g₁ x)) =
        mean P (fun x => mean Q (fun y => g (x, y) * Real.log (g (x, y)))) -
        mean P (fun x => g₁ x * Real.log (g₁ x)) := P.expect_sub _ _
    linarith
  have hEg₁_pos : 0 < mean P g₁ := P.expect_pos_of_pos hg₁
  set h : Ω₁ → ℝ := fun x => Real.log (g₁ x / mean P g₁)
  have hEexp_one : mean P (fun x => Real.exp (h x)) = 1 := by
    have hpt : (fun x => Real.exp (h x)) = (fun x => (mean P g₁)⁻¹ * g₁ x) := by
      ext x
      dsimp only [h]
      rw [Real.exp_log (div_pos (hg₁ x) hEg₁_pos), div_eq_inv_mul]
    rw [hpt, P.expect_const_mul, inv_mul_cancel₀ hEg₁_pos.ne']
  have hEnt_eq : entropyVal P g₁ = mean P (fun x => g₁ x * h x) := by
    simp only [entropyVal, h]
    have hpt : ∀ x, g₁ x * Real.log (g₁ x / mean P g₁) =
        g₁ x * Real.log (g₁ x) - Real.log (mean P g₁) * g₁ x := by
      intro x
      rw [Real.log_div (hg₁ x).ne' hEg₁_pos.ne']
      ring
    simp_rw [hpt]
    rw [P.expect_sub, P.expect_const_mul]
    ring
  have hfub : mean P (fun x => g₁ x * h x) = mean Q (fun y => mean P (fun x => g (x, y) * h x)) := by
    simp only [g₁, mean, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun y _ => Finset.sum_congr rfl (fun x _ => by ring))
  have hconv : entropyVal P g₁ ≤ mean Q (fun y => entropyVal P (fun x => g (x, y))) := by
    rw [hEnt_eq, hfub]
    refine Q.expect_mono (fun y => ?_)
    have hd := P.kl_duality_aux (fun x => hg (x, y)) h
    rw [hEexp_one, Real.log_one, mul_zero, add_zero] at hd
    exact hd
  linarith
private lemma entropy_tensorization_fin :
    ∀ (n : ℕ) {α : Fin n → Type} [∀ i, Fintype (α i)]
      (P : ∀ i, FinProb (α i)) {g : (∀ j, α j) → ℝ} (_hg : ∀ x, 0 < g x),
      entropyVal (productLaw P) g ≤ ∑ i, mean (productLaw P) (coordEnt P i g)
  | 0, α, _, P, g, _ => by
      let x₀ : ∀ j : Fin 0, α j := fun j => Fin.elim0 j
      have huniq : ∀ x : ∀ j : Fin 0, α j, x = x₀ := fun x => by
        ext j; exact Fin.elim0 j
      have hEg : mean (productLaw P) g = g x₀ := by
        calc mean (productLaw P) g = mean (productLaw P) (fun _ => g x₀) := by
                congr 1; ext x; rw [huniq x]
          _ = g x₀ := (productLaw P).expect_const _
      have hEglog : mean (productLaw P) (fun x => g x * Real.log (g x)) =
          g x₀ * Real.log (g x₀) := by
        calc mean (productLaw P) (fun x => g x * Real.log (g x))
            = mean (productLaw P) (fun _ => g x₀ * Real.log (g x₀)) := by
                congr 1; ext x; rw [huniq x]
          _ = g x₀ * Real.log (g x₀) := (productLaw P).expect_const _
      simp [entropyVal, hEg, hEglog]
  | n + 1, α, _, P, g, hg => by
      let P' : ∀ j : Fin n, FinProb (α j.succ) := fun j => P j.succ
      let e : (∀ i : Fin (n + 1), α i) ≃ α 0 × (∀ j : Fin n, α j.succ) :=
        { toFun := fun x => (x 0, fun j => x j.succ)
          invFun := fun p => Fin.cons p.1 p.2
          left_inv := fun x => by
            ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
          right_inv := fun p => by
            ext
            · simp
            · simp }
      have hw : ∀ p : α 0 × (∀ j : Fin n, α j.succ),
          (productLaw P).val (e.symm p) = (independent (P 0) (productLaw P')).val p := by
        intro p
        simp only [productLaw, independent, Fin.prod_univ_succ, e, P',
          Equiv.coe_fn_symm_mk, Fin.cons_zero, Fin.cons_succ]
      have hE_eq : ∀ F : (∀ i : Fin (n + 1), α i) → ℝ,
          mean (productLaw P) F = mean (independent (P 0) (productLaw P')) (fun p => F (e.symm p)) := by
        intro F
        simp only [mean]
        rw [← Equiv.sum_comp e.symm]
        refine Finset.sum_congr rfl (fun p _ => by rw [hw p])
      have hEnt_eq : entropyVal (productLaw P) g =
          entropyVal (independent (P 0) (productLaw P')) (fun p => g (e.symm p)) := by
        simp only [entropyVal, hE_eq]
      rw [hEnt_eq]
      have hprod := entropy_prod (P 0) (productLaw P') (g := fun p => g (e.symm p))
        (fun p => hg (e.symm p))
      have hih_y : ∀ y : α 0,
          entropyVal (productLaw P') (fun z => g (e.symm (y, z))) ≤
            ∑ j : Fin n, mean (productLaw P') (coordEnt P' j (fun z => g (e.symm (y, z)))) :=
        fun y => entropy_tensorization_fin n P' (fun z => hg (e.symm (y, z)))
      have hfirst : mean (productLaw P') (fun z => entropyVal (P 0) (fun y => g (e.symm (y, z)))) =
          mean (productLaw P) (coordEnt P 0 g) := by
        rw [hE_eq]
        simp only [mean, independent, Fintype.sum_prod_type]
        calc ∑ z : ∀ j : Fin n, α j.succ,
              (productLaw P').val z * entropyVal (P 0) (fun y => g (e.symm (y, z)))
            = ∑ y : α 0, (P 0).val y *
                ∑ z : ∀ j : Fin n, α j.succ,
                  (productLaw P').val z * entropyVal (P 0) (fun y' => g (e.symm (y', z))) := by
                rw [← Finset.sum_mul, (P 0).sum_one, one_mul]
          _ = ∑ y : α 0, ∑ z : ∀ j : Fin n, α j.succ,
                (P 0).val y * (productLaw P').val z * coordEnt P 0 g (e.symm (y, z)) := by
                refine Finset.sum_congr rfl (fun y _ => ?_)
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl (fun z _ => ?_)
                have hce : coordEnt P 0 g (e.symm (y, z)) =
                    entropyVal (P 0) (fun y' => g (e.symm (y', z))) := by
                  simp only [coordEnt]
                  congr 1; ext y'
                  congr 1; ext i
                  refine Fin.cases ?_ (fun j => ?_) i
                  · simp [e]
                  · simp [e]
                rw [hce]; ring
      have hsecond : mean (P 0) (fun y =>
            ∑ j : Fin n, mean (productLaw P') (coordEnt P' j (fun z => g (e.symm (y, z))))) =
          ∑ j : Fin n, mean (productLaw P) (coordEnt P j.succ g) := by
        rw [(P 0).expect_sum]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [hE_eq]
        simp only [mean, independent, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl (fun y _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun z _ => ?_)
        have hce : coordEnt P' j (fun z => g (e.symm (y, z))) z =
            coordEnt P j.succ g (e.symm (y, z)) := by
          simp only [coordEnt, P']
          congr 1; ext w
          congr 1; ext i
          refine Fin.cases ?_ (fun k => ?_) i
          · simp [e, Function.update_of_ne (Fin.succ_ne_zero j).symm]
          · by_cases hkj : k = j
            · subst hkj; simp [e]
            · have hne : k.succ ≠ j.succ := fun h => hkj (Fin.succ_injective _ h)
              simp [e, Function.update_of_ne hkj, Function.update_of_ne hne]
        rw [hce]; ring
      rw [Fin.sum_univ_succ]
      have hterm1 : mean (P 0) (fun y => entropyVal (productLaw P') (fun z => g (e.symm (y, z)))) ≤
          ∑ j : Fin n, mean (productLaw P) (coordEnt P j.succ g) := by
        rw [← hsecond]
        exact (P 0).expect_mono hih_y
      linarith
lemma entropy_tensorization {ι : Type} [Fintype ι] [DecidableEq ι]
    {α : ι → Type} [∀ i, Fintype (α i)]
    (P : ∀ i, FinProb (α i)) {g : (∀ j, α j) → ℝ} (hg : ∀ x, 0 < g x) :
    entropyVal (productLaw P) g ≤ ∑ i, mean (productLaw P) (coordEnt P i g) := by
  classical
  set n := Fintype.card ι
  set e : ι ≃ Fin n := Fintype.equivFin ι
  let α' : Fin n → Type _ := fun k => α (e.symm k)
  let P' : ∀ k : Fin n, FinProb (α' k) := fun k => P (e.symm k)
  let eqv : (∀ i : ι, α i) ≃ (∀ k : Fin n, α' k) :=
    { toFun := fun x k => x (e.symm k)
      invFun := fun y i => cast (by simp [α']) (y (e i))
      left_inv := fun x => by
        ext i
        simp only [α']
        exact cast_eq_iff_heq.mpr (by rw [e.symm_apply_apply])
      right_inv := fun y => by
        ext k
        simp only [α']
        exact cast_eq_iff_heq.mpr (by rw [e.apply_symm_apply]) }
  have hw : ∀ y : ∀ k : Fin n, α' k,
      (productLaw P).val (eqv.symm y) = (productLaw P').val y := by
    intro y
    simp only [productLaw, P']
    rw [← Equiv.prod_comp e.symm]
    refine Finset.prod_congr rfl (fun k _ => ?_)
    have hval : eqv.symm y (e.symm k) = y k := congrFun (eqv.apply_symm_apply y) k
    rw [hval]
  have hE_eq : ∀ F : (∀ i : ι, α i) → ℝ,
      mean (productLaw P) F = mean (productLaw P') (fun y => F (eqv.symm y)) := by
    intro F
    simp only [mean]
    rw [← Equiv.sum_comp eqv.symm]
    refine Finset.sum_congr rfl (fun y _ => by rw [hw y])
  have hEnt_eq : entropyVal (productLaw P) g = entropyVal (productLaw P') (fun y => g (eqv.symm y)) := by
    simp only [entropyVal, hE_eq]
  rw [hEnt_eq]
  have hfin := entropy_tensorization_fin n P' (g := fun y => g (eqv.symm y)) (fun y => hg (eqv.symm y))
  have hsum_eq : ∑ k : Fin n, mean (productLaw P') (coordEnt P' k (fun y => g (eqv.symm y))) =
      ∑ i : ι, mean (productLaw P) (coordEnt P i g) := by
    rw [← Equiv.sum_comp e.symm]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [hE_eq]
    congr 1; ext y
    simp only [coordEnt, P']
    congr 1; ext w
    congr 1
    apply eqv.injective
    rw [eqv.apply_symm_apply]
    ext j
    symm
    change Function.update (eqv.symm y) (e.symm k) w (e.symm j) = Function.update y k w j
    by_cases hjk : j = k
    · subst hjk; simp
    · have hne : e.symm j ≠ e.symm k := fun h => hjk (e.symm.injective h)
      rw [Function.update_of_ne hne, Function.update_of_ne hjk]
      exact congrFun (eqv.apply_symm_apply y) j
  rw [← hsum_eq]
  exact hfin
lemma kl_duality (P : FinProb Ω) {g : Ω → ℝ} (hg : ∀ ω, 0 < g ω) (h : Ω → ℝ) :
    mean P (fun ω => g ω * h ω) ≤
      entropyVal P g + mean P g * Real.log (mean P (fun ω => Real.exp (h ω))) :=
  P.kl_duality_aux hg h
lemma entropy_exp_symm_le (P : FinProb Ω) (Y : Ω → ℝ) {s : ℝ} (hs : 0 ≤ s) :
    entropyVal P (fun ω => Real.exp (s * Y ω)) ≤
      s ^ 2 * mean (independent P P)
        (fun p => Real.exp (s * Y p.1) * (max (Y p.1 - Y p.2) 0) ^ 2) := by
  set g : Ω → ℝ := fun ω => Real.exp (s * Y ω)
  have hg : ∀ ω, 0 < g ω := fun ω => Real.exp_pos (s * Y ω)
  have hEg : 0 < mean P g := P.expect_pos_of_pos hg
  have hfixed : ∀ ω' : Ω,
      entropyVal P g ≤ mean P (fun ω => g ω * (s * (Y ω - Y ω') - 1) + g ω') := by
    intro ω'
    have hlog_le : Real.log (g ω' / mean P g) ≤ g ω' / mean P g - 1 :=
      Real.log_le_sub_one_of_pos (div_pos (hg ω') hEg)
    have hmul : mean P g * Real.log (g ω' / mean P g) ≤ g ω' - mean P g := by
      have := mul_le_mul_of_nonneg_left hlog_le hEg.le
      rwa [mul_sub, mul_one, mul_div_cancel₀ _ hEg.ne'] at this
    have hlog_g : ∀ ω, Real.log (g ω) = s * Y ω := fun ω => Real.log_exp (s * Y ω)
    have hRHS : mean P (fun ω => g ω * (s * (Y ω - Y ω') - 1) + g ω') =
        mean P (fun ω => g ω * Real.log (g ω)) - (s * Y ω' + 1) * mean P g + g ω' := by
      have hpt : (fun ω => g ω * (s * (Y ω - Y ω') - 1) + g ω') =
          (fun ω => g ω * Real.log (g ω) - (s * Y ω' + 1) * g ω + g ω') := by
        ext ω; rw [hlog_g ω]; ring
      rw [hpt, P.expect_add, P.expect_sub, P.expect_const_mul, P.expect_const]
    rw [hRHS, entropyVal]
    rw [Real.log_div (hg ω').ne' hEg.ne', hlog_g ω'] at hmul
    linarith
  set F : Ω → Ω → ℝ := fun ω ω' => g ω * (s * (Y ω - Y ω') - 1) + g ω'
  have havg : entropyVal P g ≤ mean (independent P P) (fun p => F p.1 p.2) := by
    have h1 : entropyVal P g ≤ mean P (fun ω' => mean P (fun ω => F ω ω')) := by
      calc entropyVal P g = mean P (fun _ => entropyVal P g) := (P.expect_const _).symm
        _ ≤ mean P (fun ω' => mean P (fun ω => F ω ω')) := P.expect_mono hfixed
    have h2 : mean P (fun ω' => mean P (fun ω => F ω ω')) =
        mean (independent P P) (fun p => F p.1 p.2) := by
      simp only [mean, independent, Fintype.sum_prod_type, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun ω _ => Finset.sum_congr rfl (fun ω' _ => by ring))
    linarith
  have hswap : ∀ H : Ω → Ω → ℝ,
      mean (independent P P) (fun p => H p.1 p.2) = mean (independent P P) (fun p => H p.2 p.1) := by
    intro H
    simp only [mean, independent, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun ω _ => Finset.sum_congr rfl (fun ω' _ => by ring))
  have hpt_symm : ∀ ω ω' : Ω,
      F ω ω' + F ω' ω ≤
        s ^ 2 * (g ω * (max (Y ω - Y ω') 0) ^ 2 + g ω' * (max (Y ω' - Y ω) 0) ^ 2) := by
    intro ω ω'
    have hsum : F ω ω' + F ω' ω = s * (Y ω - Y ω') * (g ω - g ω') := by
      dsimp only [F]; ring
    rw [hsum]
    have hcase : ∀ a b : Ω, Y b ≤ Y a →
        s * (Y a - Y b) * (g a - g b) ≤ s ^ 2 * (g a * (Y a - Y b) ^ 2) := by
      intro a b hab
      set u := s * (Y a - Y b)
      have hu : 0 ≤ u := mul_nonneg hs (sub_nonneg.mpr hab)
      have hexp : 1 - Real.exp (-u) ≤ u := by linarith [Real.add_one_le_exp (-u)]
      have hdiff_eq : g a - g b = g a * (1 - Real.exp (-u)) := by
        dsimp only [g, u]
        rw [mul_sub, mul_one, ← Real.exp_add]
        congr 2; ring
      rw [hdiff_eq]
      have hle : u * (g a * (1 - Real.exp (-u))) ≤ u * (g a * u) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp (hg a).le) hu
      calc u * (g a * (1 - Real.exp (-u))) ≤ u * (g a * u) := hle
        _ = s ^ 2 * (g a * (Y a - Y b) ^ 2) := by dsimp only [u]; ring
    rcases le_total (Y ω') (Y ω) with hle | hle
    · have h1 := hcase ω ω' hle
      have hmax1 : max (Y ω - Y ω') 0 = Y ω - Y ω' := max_eq_left (sub_nonneg.mpr hle)
      have hnonneg : 0 ≤ s ^ 2 * (g ω' * (max (Y ω' - Y ω) 0) ^ 2) := by positivity
      rw [hmax1]
      linarith
    · have h1 := hcase ω' ω hle
      have hsym : s * (Y ω - Y ω') * (g ω - g ω') = s * (Y ω' - Y ω) * (g ω' - g ω) := by ring
      have hmax2 : max (Y ω' - Y ω) 0 = Y ω' - Y ω := max_eq_left (sub_nonneg.mpr hle)
      have hnonneg : 0 ≤ s ^ 2 * (g ω * (max (Y ω - Y ω') 0) ^ 2) := by positivity
      rw [hsym, hmax2]
      linarith
  have h2 : 2 * entropyVal P g ≤
      2 * (s ^ 2 * mean (independent P P) (fun p => g p.1 * (max (Y p.1 - Y p.2) 0) ^ 2)) := by
    calc 2 * entropyVal P g
        = entropyVal P g + entropyVal P g := by ring
      _ ≤ mean (independent P P) (fun p => F p.1 p.2) + mean (independent P P) (fun p => F p.2 p.1) := by
            rw [← hswap F]; linarith
      _ = mean (independent P P) (fun p => F p.1 p.2 + F p.2 p.1) := ((independent P P).expect_add _ _).symm
      _ ≤ mean (independent P P) (fun p =>
            s ^ 2 * (g p.1 * (max (Y p.1 - Y p.2) 0) ^ 2 + g p.2 * (max (Y p.2 - Y p.1) 0) ^ 2)) :=
            (independent P P).expect_mono (fun p => hpt_symm p.1 p.2)
      _ = s ^ 2 * (mean (independent P P) (fun p => g p.1 * (max (Y p.1 - Y p.2) 0) ^ 2) +
            mean (independent P P) (fun p => g p.2 * (max (Y p.2 - Y p.1) 0) ^ 2)) := by
            rw [(independent P P).expect_const_mul, (independent P P).expect_add]
      _ = 2 * (s ^ 2 * mean (independent P P) (fun p => g p.1 * (max (Y p.1 - Y p.2) 0) ^ 2)) := by
            rw [← hswap (fun ω ω' => g ω * (max (Y ω - Y ω') 0) ^ 2)]; ring
  linarith
end law_cases.FinProb
end SzykulaAvgReset

/- 固定一次收缩所需的尺度和各阶段的长度预算。这里只需处理 n ≥ 2^500 的尾部。 -/
namespace SzykulaAvgReset
lemma resetScale :
    let rec N0 : ℕ := 2 ^ 500
    let rec C2_asym : ℝ := 250000
    let rec pRed : ℝ := 1 / 4
    let rec thetaBlue : ℝ := 3 / 4
    let rec betaStar : ℝ := 25 / 16
    let rec alphaTilt : ℝ := 9 / 25
    let rec gammaAlpha : ℝ := 337 / 625
    let rec D_nu : ℕ := 110
    let rec s1Param : ℕ := 26
    let rec C0Param : ℝ := 3 / 50
    ∀ (A : ℕ → Prop),
    let F := fun n => N0 ≤ n → A n
    (∀ x, F x) ↔ ¬ ∃ x, ¬ F x := by
  intro A F
  simp only [not_exists, not_not]
namespace resetScale
end resetScale
open resetScale
lemma rates :
    let rec crParam : ℝ := 1 / 100
    let rec epsRev : ℝ := 74 / 10000000
    let rec delta0Base : ℝ := 241 / 10000000
    let rec C1Base : ℕ := 248963
    let rec M_ub : ℝ := 33 / 640
    let rec LambdaRN : ℝ := (10001 / 10000 : ℝ) / (1 - M_ub)
    let rec Lambda2 : ℝ := 1 / (1 - M_ub) ^ 2
    let rec K_len : ℝ := 100000
    ∀ (b : ℝ),
    let F := fun δ : ℝ => 0 < δ → δ ≤ delta0Base → K_len * δ * Real.log (Real.exp 1 / δ) ≤ b
    (∀ x, F x) ↔ ¬ ∃ x, ¬ F x := by
  intro b F
  simp only [not_exists, not_not]
namespace rates
end rates
open rates
lemma depths :
    let rec log2Real (n : ℕ) : ℝ := Real.log (n : ℝ) / Real.log 2
    let rec logBetaStar (x : ℝ) : ℝ := Real.log x / Real.log betaStar
    let rec log43Real (n : ℕ) : ℝ := Real.log (n : ℝ) / Real.log (4 / 3 : ℝ)
    let rec L_max (n : ℕ) : ℕ :=
      Nat.ceil (175 * log2Real n * (Real.log (max 2 (log2Real n)) / Real.log 2))
    let rec D_pair (n : ℕ) : ℕ := Nat.ceil (9 * log2Real n)
    let rec K_pre (n : ℕ) : ℕ :=
      Nat.ceil (2 * ((L_max n : ℝ) + 1) ^ 2 * (((L_max n : ℝ) + 2) * Real.log 2 + 11 * Real.log n))
    let rec K_pair (n : ℕ) : ℕ :=
      Nat.ceil (2 * ((D_pair n : ℝ) + 1) ^ 2 * (((D_pair n : ℝ) + 2) * Real.log 2 + 13 * Real.log n))
    let rec c_cyc (n : ℕ) : ℕ := Nat.ceil ((n : ℝ) ^ ((1 : ℝ) / 4))
    ∀ (n : ℕ),
    let F := fun d : ℕ => d ≤ D_pair n → d ≤ L_max n
    (∀ x, F x) ↔ ¬ ∃ x, ¬ F x := by
  intro n F
  simp only [not_exists, not_not]
namespace depths
end depths
open depths
lemma times :
    let rec s2Param (n : ℕ) : ℕ :=
      Nat.ceil ((9 / 4 : ℝ) * Real.log (Real.log (n : ℝ))) + 41
    let rec R0Param (n : ℕ) : ℕ := s1Param + s2Param n
    let rec K0Param (n : ℕ) : ℕ :=
      Nat.ceil (2 * ((R0Param n : ℝ) + 1) ^ 2 * (((R0Param n : ℝ) + 2) * Real.log 2 + 13 * Real.log n))
    let rec h2Param (n : ℕ) : ℕ := Nat.ceil ((113 / 100 : ℝ) * log2Real n) + 8
    let rec t0Param (n : ℕ) : ℕ := s2Param n + 1 + h2Param n
    let rec tStar (n : ℕ) : ℕ := R0Param n + 1 + h2Param n
    let rec tEarly (n : ℕ) : ℕ := (tStar n + 1) * 70
    let rec kMix (n : ℕ) : ℕ :=
      Nat.ceil ((4 / 5 : ℝ) * Real.log (Real.log (n : ℝ))) + 19
    let rec t1Param (n : ℕ) : ℕ := kMix n * tStar n
    ∀ (n : ℕ),
    let F := fun t : ℕ => t ≤ tStar n → t ≤ tEarly n
    (∀ x, F x) ↔ ¬ ∃ x, ¬ F x := by
  intro n F
  simp only [not_exists, not_not]
namespace times
end times
open times
lemma windows :
    let rec tauParam (n : ℕ) : ℝ := 1000 / (n : ℝ)
    let rec M_ben (n : ℕ) : ℝ := 1 / (110000 * (n : ℝ) * Real.log (n : ℝ))
    let rec K_Z (n : ℕ) : ℕ := 6 * 2 ^ (2 * R0Param n + 2) * K0Param n
    let rec B_macro (n : ℕ) : ℕ := Nat.ceil (4 * log2Real n)
    let rec tLate (n : ℕ) : ℕ := 8 * tEarly n
    let rec tPad (n : ℕ) : ℕ := 9 * tEarly n
    let rec L_macro (n : ℕ) : ℕ := D_nu + tPad n
    let rec M_epochs (n : ℕ) : ℕ :=
      Nat.ceil (Real.log (log2Real n) / Real.log 2)
    ∀ (n : ℕ),
    let F := fun q : ℕ => q ≤ M_epochs n → q * L_macro n ≤ M_epochs n * L_max n
    (∀ x, F x) ↔ ¬ ∃ x, ¬ F x := by
  intro n F
  simp only [not_exists, not_not]
namespace windows
end windows
open windows
lemma epochs :
    let rec D_max (n : ℕ) (δ₀ : ℝ) : ℕ :=
      Nat.ceil (2 * logBetaStar (log2Real n / δ₀)) + 35
    let rec sEpoch (n : ℕ) (δ₀ : ℝ) (m : ℕ) : ℝ :=
      (2 : ℝ) ^ (-(m : ℤ)) * δ₀ * Real.sqrt (n : ℝ)
    let rec rEpoch (n : ℕ) (δ₀ : ℝ) (m : ℕ) : ℕ :=
      Nat.ceil (sEpoch n δ₀ m / 400)
    let rec dEpoch (n : ℕ) (δ₀ : ℝ) (m : ℕ) : ℕ :=
      Nat.ceil (logBetaStar (C0Param * (n : ℝ) / (rEpoch n δ₀ m : ℝ) ^ 2))
    let rec QEpoch (n : ℕ) (δ₀ : ℝ) (m : ℕ) : ℕ :=
      Nat.ceil (390 * sEpoch n δ₀ m / (B_macro n : ℝ))
    let rec J0Param (n : ℕ) : ℕ := Nat.ceil ((7 / 20 : ℝ) * log43Real n)
    let rec mPhase1 (n : ℕ) : ℕ := Nat.floor ((n : ℝ) ^ ((9 : ℝ) / 28))
    let rec d1Pair (n : ℕ) : ℕ := Nat.floor ((23 / 20 : ℝ) * log2Real n)
    let rec p0Pair (n : ℕ) : ℝ := (n : ℝ) ^ (-(3 : ℝ) / 20)
    ∀ (n : ℕ) (δ : ℝ),
    let F := fun m : ℕ => m ≤ M_epochs n → dEpoch n δ m ≤ D_max n δ
    (∀ x, F x) ↔ ¬ ∃ x, ¬ F x := by
  intro n δ F
  simp only [not_exists, not_not]
namespace epochs
end epochs
open epochs
lemma scaleBounds :
    let rec Phase2Admissible (n : ℕ) (δ₀ : ℝ) : Prop :=
      N0 ≤ n ∧
      0 < δ₀ ∧ δ₀ ≤ delta0Base ∧
      (D_max n δ₀ : ℝ) ≤ (3 / 10 : ℝ) * log2Real n ∧
      L_macro n + B_macro n * (1 + D_max n δ₀) ≤ L_max n - 1 ∧
      max (40000000 : ℝ)
        (max (1000 * ((L_max n : ℝ) + 1) * (K_Z n : ℝ))
          (100000 * (B_macro n : ℝ) * ((L_max n : ℝ) ^ 3))) ≤
        sEpoch n δ₀ (M_epochs n)
    ∀ (n : ℕ),
    let F := fun δ : ℝ => Phase2Admissible n δ →
      K_len * δ * Real.log (Real.exp 1 / δ) * Real.sqrt n +
        (M_epochs n : ℝ) * (L_max n : ℝ) ≤ C2_asym * Real.sqrt n
    (∀ x, F x) ↔ ¬ ∃ x, ¬ F x := by
  intro n F
  simp only [not_exists, not_not]
namespace scaleBounds
end scaleBounds
open scaleBounds
lemma C2_asym_pos : 0 < C2_asym := by norm_num [C2_asym]
private lemma log_two_pos : 0 < Real.log 2 :=
  Real.log_pos (by norm_num)
private lemma log_two_gt : (693 / 1000 : ℝ) < Real.log 2 := by
  have h := Real.log_two_gt_d9
  linarith only [h]
private lemma log_two_lt : Real.log 2 < (694 / 1000 : ℝ) := by
  have h := Real.log_two_lt_d9
  linarith only [h]
private lemma log_log_two_le : Real.log (Real.log 2) ≤ -(1 / 2 : ℝ) * Real.log 2 := by
  have hlog2_pos : 0 < Real.log 2 := log_two_pos
  have hlog2_lt : Real.log 2 < 694 / 1000 := log_two_lt
  have hsq : (Real.log 2) ^ 2 ≤ (2 : ℝ)⁻¹ := by
    have h1 : (Real.log 2) ^ 2 ≤ (694 / 1000 : ℝ) ^ 2 := by nlinarith only [hlog2_pos, hlog2_lt]
    have h2 : (694 / 1000 : ℝ) ^ 2 ≤ (2 : ℝ)⁻¹ := by norm_num
    exact le_trans h1 h2
  have hlog := Real.log_le_log (sq_pos_of_pos hlog2_pos) hsq
  rw [Real.log_pow, Real.log_inv] at hlog
  push_cast at hlog
  linarith only [hlog]
private lemma nat_ge_N0_pos {n : ℕ} (hn : N0 ≤ n) : (0 : ℝ) < (n : ℝ) := by
  have h1 : (1 : ℕ) ≤ N0 := by
    change 1 ≤ 2 ^ 500
    exact Nat.one_le_two_pow
  have h2 : (1 : ℕ) ≤ n := le_trans h1 hn
  exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one h2)
private lemma nat_ge_N0_ge_one {n : ℕ} (hn : N0 ≤ n) : (1 : ℝ) ≤ (n : ℝ) := by
  have h1 : (1 : ℕ) ≤ N0 := by
    change 1 ≤ 2 ^ 500
    exact Nat.one_le_two_pow
  exact_mod_cast le_trans h1 hn
lemma log2Real_ge_500 {n : ℕ} (hn : N0 ≤ n) : 500 ≤ log2Real n := by
  unfold log2Real
  rw [le_div_iff₀ log_two_pos]
  have hle : (2 : ℝ) ^ (500 : ℕ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog := Real.log_le_log (by positivity) hle
  rw [Real.log_pow] at hlog
  simpa using hlog
lemma log_ge_346 {n : ℕ} (hn : N0 ≤ n) : 346 ≤ Real.log (n : ℝ) := by
  have h500 := log2Real_ge_500 hn
  unfold log2Real at h500
  rw [le_div_iff₀ log_two_pos] at h500
  have hgt := log_two_gt
  linarith only [h500, hgt]
private lemma log_n_eq_log2Real_mul {n : ℕ} :
    Real.log (n : ℝ) = log2Real n * Real.log 2 := by
  unfold log2Real
  rw [div_mul_cancel₀ _ (ne_of_gt log_two_pos)]
private lemma log_log_n_le_log2 {n : ℕ} (hn : N0 ≤ n) :
    Real.log (Real.log (n : ℝ)) ≤
      (Real.log (log2Real n) / Real.log 2 - 1 / 2) * Real.log 2 := by
  have hL : (500 : ℝ) ≤ log2Real n := log2Real_ge_500 hn
  have hL_pos : 0 < log2Real n := by linarith only [hL]
  have hlog2_pos : 0 < Real.log 2 := log_two_pos
  rw [log_n_eq_log2Real_mul, Real.log_mul (ne_of_gt hL_pos) (ne_of_gt hlog2_pos)]
  have h1 : Real.log (log2Real n) = (Real.log (log2Real n) / Real.log 2) * Real.log 2 := by
    rw [div_mul_cancel₀ _ (ne_of_gt hlog2_pos)]
  have h2 := log_log_two_le
  linarith only [h1, h2]
private lemma log2_log2Real_ge {n : ℕ} (hn : N0 ≤ n) :
    (35 / 4 : ℝ) ≤ Real.log (log2Real n) / Real.log 2 := by
  have hL : (500 : ℝ) ≤ log2Real n := log2Real_ge_500 hn
  rw [le_div_iff₀ log_two_pos]
  have h1 : (2 : ℝ) ^ (35 : ℕ) ≤ (500 : ℝ) ^ (4 : ℕ) := by norm_num
  have h2 : (500 : ℝ) ^ (4 : ℕ) ≤ (log2Real n) ^ (4 : ℕ) :=
    pow_le_pow_left₀ (by norm_num) hL 4
  have hlog := Real.log_le_log (by positivity) (le_trans h1 h2)
  rw [Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog
  linarith only [hlog]
private lemma log2_log2Real_le {n : ℕ} (hn : N0 ≤ n) :
    Real.log (log2Real n) / Real.log 2 ≤
      9 + (log2Real n / 500 - 1) / (693 / 1000 : ℝ) := by
  have hL : (500 : ℝ) ≤ log2Real n := log2Real_ge_500 hn
  have hL_pos : 0 < log2Real n := by linarith only [hL]
  have hlog2_pos : 0 < Real.log 2 := log_two_pos
  have hlog2_gt : (693 / 1000 : ℝ) < Real.log 2 := log_two_gt
  have hsplit : Real.log (log2Real n) = Real.log 500 + Real.log (log2Real n / 500) := by
    rw [← Real.log_mul (by norm_num) (by positivity)]
    congr 1; ring
  have h500 : Real.log 500 ≤ 9 * Real.log 2 := by
    have hpow : (500 : ℝ) ≤ (2 : ℝ) ^ (9 : ℕ) := by norm_num
    have h := Real.log_le_log (by norm_num) hpow
    rw [Real.log_pow] at h
    simpa using h
  have hsub : Real.log (log2Real n / 500) ≤ log2Real n / 500 - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have hnonneg : 0 ≤ log2Real n / 500 - 1 := by linarith only [hL]
  have hdiv1 : Real.log 500 / Real.log 2 ≤ 9 := by
    rw [div_le_iff₀ hlog2_pos]; exact h500
  have hdiv2 : Real.log (log2Real n / 500) / Real.log 2 ≤
      (log2Real n / 500 - 1) / (693 / 1000 : ℝ) := by
    calc Real.log (log2Real n / 500) / Real.log 2
        ≤ (log2Real n / 500 - 1) / Real.log 2 := div_le_div_of_nonneg_right hsub (le_of_lt hlog2_pos)
      _ ≤ (log2Real n / 500 - 1) / (693 / 1000 : ℝ) :=
          div_le_div_of_nonneg_left hnonneg (by norm_num) (le_of_lt hlog2_gt)
  rw [hsplit, add_div]
  linarith only [hdiv1, hdiv2]
private lemma log2_M_real_le {M : ℝ} (hM : (35 / 4 : ℝ) ≤ M) :
    Real.log M / Real.log 2 ≤ 16 / 5 + (M / (35 / 4) - 1) / (693 / 1000 : ℝ) := by
  have hM_pos : 0 < M := by linarith only [hM]
  have hlog2_pos : 0 < Real.log 2 := log_two_pos
  have hlog2_gt : (693 / 1000 : ℝ) < Real.log 2 := log_two_gt
  have hsplit : Real.log M = Real.log (35 / 4 : ℝ) + Real.log (M / (35 / 4 : ℝ)) := by
    rw [← Real.log_mul (by norm_num) (by positivity)]
    congr 1; ring
  have h35 : Real.log (35 / 4 : ℝ) / Real.log 2 ≤ 16 / 5 := by
    rw [div_le_iff₀ hlog2_pos]
    have hpow : (35 / 4 : ℝ) ^ (5 : ℕ) ≤ (2 : ℝ) ^ (16 : ℕ) := by norm_num
    have h := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at h
    push_cast at h
    linarith only [h]
  have hsub : Real.log (M / (35 / 4 : ℝ)) ≤ M / (35 / 4 : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have hnonneg : 0 ≤ M / (35 / 4 : ℝ) - 1 := by linarith only [hM]
  have hdiv2 : Real.log (M / (35 / 4 : ℝ)) / Real.log 2 ≤
      (M / (35 / 4 : ℝ) - 1) / (693 / 1000 : ℝ) := by
    calc Real.log (M / (35 / 4 : ℝ)) / Real.log 2
        ≤ (M / (35 / 4 : ℝ) - 1) / Real.log 2 :=
          div_le_div_of_nonneg_right hsub (le_of_lt hlog2_pos)
      _ ≤ (M / (35 / 4 : ℝ) - 1) / (693 / 1000 : ℝ) :=
          div_le_div_of_nonneg_left hnonneg (by norm_num) (le_of_lt hlog2_gt)
  rw [hsplit, add_div]
  linarith only [h35, hdiv2]
private lemma log2_div_log_betaStar_le : Real.log 2 / Real.log betaStar ≤ 11 / 7 := by
  have hb_gt : (1 : ℝ) < betaStar := by unfold betaStar; norm_num
  have hb_pos : 0 < Real.log betaStar := Real.log_pos hb_gt
  rw [div_le_iff₀ hb_pos]
  have hpow : (2 : ℝ) ^ (7 : ℕ) ≤ betaStar ^ (11 : ℕ) := by unfold betaStar; norm_num
  have h := Real.log_le_log (by positivity) hpow
  rw [Real.log_pow, Real.log_pow] at h
  push_cast at h
  linarith only [h]
private lemma log2_inv_delta0Base_le : Real.log (1 / delta0Base) / Real.log 2 ≤ 31 / 2 := by
  rw [div_le_iff₀ log_two_pos]
  have hpow : (1 / delta0Base) ^ (2 : ℕ) ≤ (2 : ℝ) ^ (31 : ℕ) := by
    unfold delta0Base; norm_num
  have h := Real.log_le_log (by unfold delta0Base; positivity) hpow
  rw [Real.log_pow, Real.log_pow] at h
  push_cast at h
  linarith only [h]
private lemma D_max_le_linear {n : ℕ} {δ₀ : ℝ} (hn : N0 ≤ n) (hδ0 : 0 < δ₀) (hδ1 : δ₀ ≤ 1) :
    (D_max n δ₀ : ℝ) ≤
      (22 / 7 : ℝ) * (Real.log (log2Real n) / Real.log 2 + Real.log (1 / δ₀) / Real.log 2) + 36 := by
  have hL : (500 : ℝ) ≤ log2Real n := log2Real_ge_500 hn
  have hL_pos : 0 < log2Real n := by linarith only [hL]
  have hb_pos : 0 < Real.log betaStar := Real.log_pos (by unfold betaStar; norm_num)
  have hlog2_pos : 0 < Real.log 2 := log_two_pos
  have hinv_ge : (1 : ℝ) ≤ 1 / δ₀ := (one_le_div hδ0).mpr hδ1
  have hlog_inv_nonneg : 0 ≤ Real.log (1 / δ₀) / Real.log 2 :=
    div_nonneg (Real.log_nonneg hinv_ge) (le_of_lt hlog2_pos)
  have hM : (35 / 4 : ℝ) ≤ Real.log (log2Real n) / Real.log 2 := log2_log2Real_ge hn
  have hsum : 0 ≤ Real.log (log2Real n) / Real.log 2 + Real.log (1 / δ₀) / Real.log 2 := by
    linarith only [hM, hlog_inv_nonneg]
  have hlog_eq : Real.log (log2Real n / δ₀) =
      (Real.log (log2Real n) / Real.log 2 + Real.log (1 / δ₀) / Real.log 2) * Real.log 2 := by
    rw [one_div, Real.log_inv, Real.log_div (ne_of_gt hL_pos) (ne_of_gt hδ0)]
    field_simp [ne_of_gt hlog2_pos]
    ring
  have hterm_eq : 2 * (Real.log (log2Real n / δ₀) / Real.log betaStar) =
      2 * (Real.log 2 / Real.log betaStar) *
        (Real.log (log2Real n) / Real.log 2 + Real.log (1 / δ₀) / Real.log 2) := by
    rw [hlog_eq]; ring
  have hterm_nonneg : 0 ≤ 2 * (Real.log (log2Real n / δ₀) / Real.log betaStar) := by
    rw [hterm_eq]
    have hpos : 0 ≤ 2 * (Real.log 2 / Real.log betaStar) := by positivity
    exact mul_nonneg hpos hsum
  unfold D_max logBetaStar
  push_cast
  have hceil : (Nat.ceil (2 * (Real.log (log2Real n / δ₀) / Real.log betaStar)) : ℝ) ≤
      2 * (Real.log (log2Real n / δ₀) / Real.log betaStar) + 1 :=
    le_of_lt (Nat.ceil_lt_add_one hterm_nonneg)
  have hratio := log2_div_log_betaStar_le
  have hbound : 2 * (Real.log (log2Real n / δ₀) / Real.log betaStar) ≤
      (22 / 7 : ℝ) * (Real.log (log2Real n) / Real.log 2 + Real.log (1 / δ₀) / Real.log 2) := by
    rw [hterm_eq]
    nlinarith only [hratio, hsum]
  linarith only [hceil, hbound]
lemma tStar_add_one_le {n : ℕ} (hn : N0 ≤ n) :
    (tStar n : ℝ) + 1 ≤ (7 / 5 : ℝ) * log2Real n := by
  have hL : (500 : ℝ) ≤ log2Real n := log2Real_ge_500 hn
  have hln : (346 : ℝ) ≤ Real.log (n : ℝ) := log_ge_346 hn
  have hll_pos : 0 ≤ Real.log (Real.log (n : ℝ)) :=
    Real.log_nonneg (by linarith only [hln])
  have hM_le := log2_log2Real_le hn
  have hll_le := log_log_n_le_log2 hn
  have hlog2_lt := log_two_lt
  have hlog2_pos := log_two_pos
  have hM_ge := log2_log2Real_ge hn
  have hll_lin : Real.log (Real.log (n : ℝ)) ≤
      (9 + (log2Real n / 500 - 1) / (693 / 1000 : ℝ)) * (694 / 1000 : ℝ) := by
    have h1 : Real.log (log2Real n) / Real.log 2 - 1 / 2 ≤
        9 + (log2Real n / 500 - 1) / (693 / 1000 : ℝ) := by linarith only [hM_le]
    have h2 : 0 ≤ Real.log (log2Real n) / Real.log 2 - 1 / 2 := by linarith only [hM_ge]
    nlinarith only [hll_le, h1, h2, hlog2_lt, hlog2_pos]
  unfold tStar R0Param s1Param s2Param h2Param
  push_cast
  have hc1 : (Nat.ceil ((9 / 4 : ℝ) * Real.log (Real.log (n : ℝ))) : ℝ) ≤
      (9 / 4 : ℝ) * Real.log (Real.log (n : ℝ)) + 1 :=
    le_of_lt (Nat.ceil_lt_add_one (by positivity))
  have hc2 : (Nat.ceil ((113 / 100 : ℝ) * log2Real n) : ℝ) ≤
      (113 / 100 : ℝ) * log2Real n + 1 :=
    le_of_lt (Nat.ceil_lt_add_one (by linarith only [hL]))
  linarith only [hc1, hc2, hll_lin, hL]
lemma D_max_base_le {n : ℕ} (hn : N0 ≤ n) :
    (D_max n delta0Base : ℝ) ≤ 13 * (Real.log (log2Real n) / Real.log 2) := by
  have hM := log2_log2Real_ge hn
  have hd := log2_inv_delta0Base_le
  have hδ0 : 0 < delta0Base := by unfold delta0Base; norm_num
  have hδ1 : delta0Base ≤ 1 := by unfold delta0Base; norm_num
  have hlin := D_max_le_linear hn hδ0 hδ1
  linarith only [hM, hd, hlin]
private lemma L_max_ge {n : ℕ} (hn : N0 ≤ n) :
    175 * log2Real n * (Real.log (log2Real n) / Real.log 2) ≤ (L_max n : ℝ) := by
  have hL : (500 : ℝ) ≤ log2Real n := log2Real_ge_500 hn
  have hmax : max (2 : ℝ) (log2Real n) = log2Real n := max_eq_right (by linarith only [hL])
  unfold L_max
  rw [hmax]
  exact Nat.le_ceil _
private lemma L_max_add_one_le {n : ℕ} (hn : N0 ≤ n) :
    (L_max n : ℝ) + 1 ≤ 176 * log2Real n * (Real.log (log2Real n) / Real.log 2) := by
  have hL : (500 : ℝ) ≤ log2Real n := log2Real_ge_500 hn
  have hM : (35 / 4 : ℝ) ≤ Real.log (log2Real n) / Real.log 2 := log2_log2Real_ge hn
  have hmax : max (2 : ℝ) (log2Real n) = log2Real n := max_eq_right (by linarith only [hL])
  unfold L_max
  rw [hmax]
  have hnonneg : 0 ≤ 175 * log2Real n * (Real.log (log2Real n) / Real.log 2) := by positivity
  have hc : (Nat.ceil (175 * log2Real n * (Real.log (log2Real n) / Real.log 2)) : ℝ) ≤
      175 * log2Real n * (Real.log (log2Real n) / Real.log 2) + 1 :=
    le_of_lt (Nat.ceil_lt_add_one hnonneg)
  have hLM : 2 ≤ log2Real n * (Real.log (log2Real n) / Real.log 2) := by nlinarith only [hL, hM]
  linarith only [hc, hLM]
private lemma B_macro_le {n : ℕ} (hn : N0 ≤ n) :
    (B_macro n : ℝ) ≤ (4002 / 1000 : ℝ) * log2Real n := by
  have hL : (500 : ℝ) ≤ log2Real n := log2Real_ge_500 hn
  unfold B_macro
  have hc : (Nat.ceil (4 * log2Real n) : ℝ) ≤ 4 * log2Real n + 1 :=
    le_of_lt (Nat.ceil_lt_add_one (by linarith only [hL]))
  linarith only [hc, hL]
private lemma L_macro_plus_B_macro_le_L_max {n : ℕ} {δ₀ : ℝ} (hn : N0 ≤ n)
    (hD : (D_max n δ₀ : ℝ) ≤ 14 * (Real.log (log2Real n) / Real.log 2)) :
    L_macro n + B_macro n * (1 + D_max n δ₀) ≤ L_max n - 1 := by
  have hL : (500 : ℝ) ≤ log2Real n := log2Real_ge_500 hn
  have hM : (35 / 4 : ℝ) ≤ Real.log (log2Real n) / Real.log 2 := log2_log2Real_ge hn
  have ht := tStar_add_one_le hn
  have hB := B_macro_le hn
  have hLmax := L_max_ge hn
  have hLmacro : (L_macro n : ℝ) + 1 ≤
      101 * log2Real n * (Real.log (log2Real n) / Real.log 2) := by
    unfold L_macro tPad tEarly D_nu
    push_cast
    have h1 : (9 * (70 * ((tStar n : ℝ) + 1)) + 110) + 1 ≤ 883 * log2Real n := by
      linarith only [ht, hL]
    nlinarith only [h1, hL, hM]
  have hD1 : (1 : ℝ) + (D_max n δ₀ : ℝ) ≤ (1412 / 100 : ℝ) * (Real.log (log2Real n) / Real.log 2) := by
    linarith only [hD, hM]
  have hB_nonneg : (0 : ℝ) ≤ (B_macro n : ℝ) := Nat.cast_nonneg _
  have hD1_nonneg : (0 : ℝ) ≤ (1 : ℝ) + (D_max n δ₀ : ℝ) := by positivity
  have hprod : (B_macro n : ℝ) * (1 + (D_max n δ₀ : ℝ)) ≤
      (4002 / 1000 : ℝ) * (1412 / 100 : ℝ) *
        (log2Real n * (Real.log (log2Real n) / Real.log 2)) := by
    calc (B_macro n : ℝ) * (1 + (D_max n δ₀ : ℝ))
        ≤ ((4002 / 1000 : ℝ) * log2Real n) *
            ((1412 / 100 : ℝ) * (Real.log (log2Real n) / Real.log 2)) :=
          mul_le_mul hB hD1 hD1_nonneg (by positivity)
      _ = (4002 / 1000 : ℝ) * (1412 / 100 : ℝ) *
            (log2Real n * (Real.log (log2Real n) / Real.log 2)) := by ring
  have hsum_real : ((L_macro n + B_macro n * (1 + D_max n δ₀) + 1 : ℕ) : ℝ) ≤ (L_max n : ℝ) := by
    push_cast
    have hLM_pos : 0 ≤ log2Real n * (Real.log (log2Real n) / Real.log 2) := by positivity
    nlinarith only [hLmacro, hprod, hLmax, hLM_pos]
  have hsum_nat : L_macro n + B_macro n * (1 + D_max n δ₀) + 1 ≤ L_max n :=
    Nat.cast_le.mp hsum_real
  omega
private lemma R0Param_le {n : ℕ} (hn : N0 ≤ n) :
    (R0Param n : ℝ) ≤
      68 + (9 / 4 : ℝ) * (694 / 1000 : ℝ) * (Real.log (log2Real n) / Real.log 2 - 1 / 2) := by
  have hln : (346 : ℝ) ≤ Real.log (n : ℝ) := log_ge_346 hn
  have hll_pos : 0 ≤ Real.log (Real.log (n : ℝ)) := Real.log_nonneg (by linarith only [hln])
  have hll_le := log_log_n_le_log2 hn
  have hM_ge := log2_log2Real_ge hn
  have hlog2_lt := log_two_lt
  have hlog2_pos := log_two_pos
  have hll_bound : Real.log (Real.log (n : ℝ)) ≤
      (694 / 1000 : ℝ) * (Real.log (log2Real n) / Real.log 2 - 1 / 2) := by
    have hsub : 0 ≤ Real.log (log2Real n) / Real.log 2 - 1 / 2 := by linarith only [hM_ge]
    nlinarith only [hll_le, hsub, hlog2_lt, hlog2_pos]
  unfold R0Param s1Param s2Param
  push_cast
  have hc : (Nat.ceil ((9 / 4 : ℝ) * Real.log (Real.log (n : ℝ))) : ℝ) ≤
      (9 / 4 : ℝ) * Real.log (Real.log (n : ℝ)) + 1 :=
    le_of_lt (Nat.ceil_lt_add_one (by positivity))
  linarith only [hc, hll_bound]
private lemma K0Param_le {n : ℕ} (hn : N0 ≤ n) :
    (K0Param n : ℝ) ≤ 1662 * (Real.log (log2Real n) / Real.log 2) ^ 2 * log2Real n := by
  have hL : (500 : ℝ) ≤ log2Real n := log2Real_ge_500 hn
  have hM_ge := log2_log2Real_ge hn
  have hM_le := log2_log2Real_le hn
  have hR0 := R0Param_le hn
  have hlog2_lt := log_two_lt
  have hlog2_pos := log_two_pos
  have hM_le_L : Real.log (log2Real n) / Real.log 2 ≤ (1 / 40 : ℝ) * log2Real n := by
    linarith only [hM_le, hL]
  have hR0_1 : (R0Param n : ℝ) + 1 ≤ (19 / 2 : ℝ) * (Real.log (log2Real n) / Real.log 2) := by
    linarith only [hR0, hM_ge]
  have hR0_2 : (R0Param n : ℝ) + 2 ≤ 10 * (Real.log (log2Real n) / Real.log 2) := by
    linarith only [hR0, hM_ge]
  have hinner : ((R0Param n : ℝ) + 2) * Real.log 2 + 13 * Real.log (n : ℝ) ≤
      (92 / 10 : ℝ) * log2Real n := by
    rw [log_n_eq_log2Real_mul]
    have hR0_2_nonneg : 0 ≤ (R0Param n : ℝ) + 2 := by positivity
    have h1 : ((R0Param n : ℝ) + 2) * Real.log 2 ≤
        (694 / 100 : ℝ) * (Real.log (log2Real n) / Real.log 2) := by
      nlinarith only [hR0_2, hR0_2_nonneg, hlog2_lt, hlog2_pos]
    have h2 : 13 * (log2Real n * Real.log 2) ≤ (9022 / 1000 : ℝ) * log2Real n := by
      nlinarith only [hL, hlog2_lt]
    linarith only [h1, h2, hM_le_L, hL]
  have hinner_nonneg : 0 ≤ ((R0Param n : ℝ) + 2) * Real.log 2 + 13 * Real.log (n : ℝ) := by
    rw [log_n_eq_log2Real_mul]
    have hL_pos : 0 < log2Real n := by linarith only [hL]
    positivity
  have hsq : ((R0Param n : ℝ) + 1) ^ 2 ≤
      ((19 / 2 : ℝ) * (Real.log (log2Real n) / Real.log 2)) ^ 2 := by
    have hpos : 0 ≤ (R0Param n : ℝ) + 1 := by positivity
    nlinarith only [hR0_1, hpos]
  have hprod : 2 * ((R0Param n : ℝ) + 1) ^ 2 *
        (((R0Param n : ℝ) + 2) * Real.log 2 + 13 * Real.log (n : ℝ)) ≤
      (16606 / 10 : ℝ) * (Real.log (log2Real n) / Real.log 2) ^ 2 * log2Real n := by
    calc 2 * ((R0Param n : ℝ) + 1) ^ 2 *
            (((R0Param n : ℝ) + 2) * Real.log 2 + 13 * Real.log (n : ℝ))
        ≤ 2 * (((19 / 2 : ℝ) * (Real.log (log2Real n) / Real.log 2)) ^ 2) *
            ((92 / 10 : ℝ) * log2Real n) := by
          gcongr
      _ = (16606 / 10 : ℝ) * (Real.log (log2Real n) / Real.log 2) ^ 2 * log2Real n := by ring
  unfold K0Param
  have hceil : (Nat.ceil (2 * ((R0Param n : ℝ) + 1) ^ 2 *
        (((R0Param n : ℝ) + 2) * Real.log 2 + 13 * Real.log (n : ℝ))) : ℝ) ≤
      2 * ((R0Param n : ℝ) + 1) ^ 2 *
        (((R0Param n : ℝ) + 2) * Real.log 2 + 13 * Real.log (n : ℝ)) + 1 :=
    le_of_lt (Nat.ceil_lt_add_one (by positivity))
  have hM2L : 1 ≤ (Real.log (log2Real n) / Real.log 2) ^ 2 * log2Real n := by
    have hM2 : 1 ≤ (Real.log (log2Real n) / Real.log 2) ^ 2 := by nlinarith only [hM_ge]
    nlinarith only [hM2, hL]
  linarith only [hceil, hprod, hM2L]
private lemma max_terms_le_sEpoch_of_log_bound {n : ℕ} {δ₀ : ℝ}
    (hn : N0 ≤ n) (hδ0 : 0 < δ₀)
    (hbound : (22372 / 100 : ℝ) + (1 / 50 : ℝ) * log2Real n +
      Real.log (1 / δ₀) / Real.log 2 ≤ log2Real n / 2) :
    max (40000000 : ℝ)
      (max (1000 * ((L_max n : ℝ) + 1) * (K_Z n : ℝ))
        (100000 * (B_macro n : ℝ) * ((L_max n : ℝ) ^ 3))) ≤
      sEpoch n δ₀ (M_epochs n) := by
  have hL : (500 : ℝ) ≤ log2Real n := log2Real_ge_500 hn
  have hL_pos : 0 < log2Real n := by linarith only [hL]
  have hM_ge : (35 / 4 : ℝ) ≤ Real.log (log2Real n) / Real.log 2 := log2_log2Real_ge hn
  have hM_pos : 0 < Real.log (log2Real n) / Real.log 2 := by linarith only [hM_ge]
  have hM_le := log2_log2Real_le hn
  have hlM_le := log2_M_real_le hM_ge
  have hlog2_pos : 0 < Real.log 2 := log_two_pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := nat_ge_N0_pos hn
  have hsEpoch_pos : 0 < sEpoch n δ₀ (M_epochs n) := by
    unfold sEpoch; positivity
  have hsEpoch_log2 :
      log2Real n / 2 - (Real.log (log2Real n) / Real.log 2 + 1) -
        Real.log (1 / δ₀) / Real.log 2 ≤
      Real.log (sEpoch n δ₀ (M_epochs n)) / Real.log 2 := by
    have hlog_s : Real.log (sEpoch n δ₀ (M_epochs n)) =
        -(M_epochs n : ℝ) * Real.log 2 + Real.log δ₀ + Real.log (n : ℝ) / 2 := by
      unfold sEpoch
      rw [Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) (ne_of_gt hδ0),
          Real.log_zpow, Real.log_sqrt (le_of_lt hn_pos)]
      push_cast; ring
    have hM_ceil : (M_epochs n : ℝ) ≤ Real.log (log2Real n) / Real.log 2 + 1 := by
      unfold M_epochs
      exact le_of_lt (Nat.ceil_lt_add_one (le_of_lt hM_pos))
    have hlog_inv : Real.log (1 / δ₀) = -Real.log δ₀ := by rw [one_div, Real.log_inv]
    rw [hlog_s, log_n_eq_log2Real_mul]
    rw [le_div_iff₀ hlog2_pos]
    have hrew : (log2Real n / 2 - (Real.log (log2Real n) / Real.log 2 + 1) -
        Real.log (1 / δ₀) / Real.log 2) * Real.log 2 =
        log2Real n * Real.log 2 / 2 - (Real.log (log2Real n) / Real.log 2 + 1) * Real.log 2 +
          Real.log δ₀ := by
      rw [hlog_inv]
      field_simp [ne_of_gt hlog2_pos]
      ring
    rw [hrew]
    nlinarith only [hM_ceil, hlog2_pos]
  set M_real := Real.log (log2Real n) / Real.log 2
  set B : ℝ := (31 + 138 - (9 / 4 : ℝ) * (694 / 1000 : ℝ)) +
      (2 + (9 / 2 : ℝ) * (694 / 1000 : ℝ)) * M_real +
      3 * (Real.log M_real / Real.log 2)
  have hB_le_sEpoch : B ≤ Real.log (sEpoch n δ₀ (M_epochs n)) / Real.log 2 := by
    have hM_le' : M_real ≤ 5237 / 693 + (2 / 693 : ℝ) * log2Real n := by
      linarith only [hM_le]
    have hlM_le' : Real.log M_real / Real.log 2 ≤ 6088 / 3465 + (800 / 4851 : ℝ) * M_real := by
      linarith only [hlM_le]
    have hB_lin : B + (M_real + 1) ≤ (22372 / 100 : ℝ) + (1 / 50 : ℝ) * log2Real n := by
      have hB_eq : B + (M_real + 1) =
          (1684385 / 10000 : ℝ) + (6123 / 1000 : ℝ) * M_real +
            3 * (Real.log M_real / Real.log 2) := by
        dsimp [B]; ring
      rw [hB_eq]
      linarith only [hM_le', hlM_le', hL]
    linarith only [hB_lin, hbound, hsEpoch_log2]
  have of_log2 : ∀ X : ℝ, 0 < X → Real.log X / Real.log 2 ≤ B →
      X ≤ sEpoch n δ₀ (M_epochs n) := by
    intro X hX hXlog
    have hle : Real.log X ≤ Real.log (sEpoch n δ₀ (M_epochs n)) := by
      have h1 : Real.log X / Real.log 2 ≤ Real.log (sEpoch n δ₀ (M_epochs n)) / Real.log 2 :=
        le_trans hXlog hB_le_sEpoch
      exact (div_le_div_iff_of_pos_right hlog2_pos).mp h1
    exact (Real.log_le_log_iff hX hsEpoch_pos).mp hle
  have hTerm1 : (40000000 : ℝ) ≤ sEpoch n δ₀ (M_epochs n) := by
    apply of_log2 _ (by norm_num)
    have h1 : Real.log (40000000 : ℝ) / Real.log 2 ≤ 26 := by
      rw [div_le_iff₀ hlog2_pos]
      have hpow : (40000000 : ℝ) ≤ (2 : ℝ) ^ (26 : ℕ) := by norm_num
      have h := Real.log_le_log (by norm_num) hpow
      rw [Real.log_pow] at h
      simpa using h
    have hlM_pos : 0 ≤ Real.log M_real / Real.log 2 :=
      div_nonneg (Real.log_nonneg (by linarith only [hM_ge])) (le_of_lt hlog2_pos)
    dsimp [B]
    linarith only [h1, hM_ge, hlM_pos]
  have hTerm2 : 1000 * ((L_max n : ℝ) + 1) * (K_Z n : ℝ) ≤ sEpoch n δ₀ (M_epochs n) := by
    have hLmax_le := L_max_add_one_le hn
    have hK0_le := K0Param_le hn
    have hR0_le := R0Param_le hn
    have hLmax_pos : 0 < (L_max n : ℝ) + 1 := by positivity
    have hK0_ge : 1 ≤ K0Param n := by
      unfold K0Param
      exact Nat.one_le_iff_ne_zero.mpr (by
        intro h0
        have hle := Nat.ceil_eq_zero.mp h0
        have hpos : 0 < 2 * ((R0Param n : ℝ) + 1) ^ 2 *
            (((R0Param n : ℝ) + 2) * Real.log 2 + 13 * Real.log (n : ℝ)) := by
          have hln := log_ge_346 hn
          positivity
        linarith only [hle, hpos])
    have hK0_pos : (0 : ℝ) < (K0Param n : ℝ) := Nat.cast_pos.mpr hK0_ge
    have hKZ_pos : (0 : ℝ) < (K_Z n : ℝ) := by unfold K_Z; push_cast; positivity
    apply of_log2 _ (by positivity)
    have hpoly : 6000 * ((L_max n : ℝ) + 1) * (K0Param n : ℝ) ≤
        (2 : ℝ) ^ (31 : ℕ) * (log2Real n) ^ 2 * M_real ^ 3 := by
      calc 6000 * ((L_max n : ℝ) + 1) * (K0Param n : ℝ)
          ≤ 6000 * (176 * log2Real n * M_real) * (1662 * M_real ^ 2 * log2Real n) := by
            gcongr
        _ = 1755072000 * (log2Real n) ^ 2 * M_real ^ 3 := by ring
        _ ≤ (2 : ℝ) ^ (31 : ℕ) * (log2Real n) ^ 2 * M_real ^ 3 := by
            have hnum : (1755072000 : ℝ) ≤ (2 : ℝ) ^ (31 : ℕ) := by norm_num
            gcongr
    have hlog_poly : Real.log (6000 * ((L_max n : ℝ) + 1) * (K0Param n : ℝ)) / Real.log 2 ≤
        31 + 2 * M_real + 3 * (Real.log M_real / Real.log 2) := by
      have hlog := Real.log_le_log (by positivity) hpoly
      have hrhs : Real.log ((2 : ℝ) ^ (31 : ℕ) * (log2Real n) ^ 2 * M_real ^ 3) =
          (31 : ℕ) * Real.log 2 + (2 : ℕ) * Real.log (log2Real n) + (3 : ℕ) * Real.log M_real := by
        rw [Real.log_mul (by positivity) (by positivity),
            Real.log_mul (by positivity) (by positivity),
            Real.log_pow, Real.log_pow, Real.log_pow]
      rw [hrhs] at hlog
      rw [div_le_iff₀ hlog2_pos]
      have hrew : (31 + 2 * M_real + 3 * (Real.log M_real / Real.log 2)) * Real.log 2 =
          (31 : ℕ) * Real.log 2 + (2 : ℕ) * Real.log (log2Real n) + (3 : ℕ) * Real.log M_real := by
        dsimp [M_real]
        field_simp [ne_of_gt hlog2_pos]
      rw [hrew]
      exact hlog
    have hsplit : 1000 * ((L_max n : ℝ) + 1) * (K_Z n : ℝ) =
        (6000 * ((L_max n : ℝ) + 1) * (K0Param n : ℝ)) * (2 : ℝ) ^ (2 * R0Param n + 2) := by
      unfold K_Z; push_cast; ring
    rw [hsplit, Real.log_mul (by positivity) (by positivity), Real.log_pow, add_div]
    have hpow_div : ((2 * R0Param n + 2 : ℕ) : ℝ) * Real.log 2 / Real.log 2 =
        2 * (R0Param n : ℝ) + 2 := by
      push_cast; rw [mul_div_cancel_right₀ _ (ne_of_gt hlog2_pos)]
    rw [hpow_div]
    dsimp [B]
    linarith only [hlog_poly, hR0_le]
  have hTerm3 : 100000 * (B_macro n : ℝ) * ((L_max n : ℝ) ^ 3) ≤ sEpoch n δ₀ (M_epochs n) := by
    have hB_le := B_macro_le hn
    have hLmax_le := L_max_add_one_le hn
    have hB_pos : (0 : ℝ) < (B_macro n : ℝ) := by
      unfold B_macro
      have h1 : (1 : ℝ) ≤ (Nat.ceil (4 * log2Real n) : ℝ) :=
        le_trans (by linarith only [hL]) (Nat.le_ceil _)
      linarith only [h1]
    have hLmax_pos : (0 : ℝ) < (L_max n : ℝ) := by
      have h1 := L_max_ge hn
      have hpos : 0 < 175 * log2Real n * M_real := by positivity
      linarith only [h1, hpos]
    apply of_log2 _ (by positivity)
    have hpoly : 100000 * (B_macro n : ℝ) * ((L_max n : ℝ) ^ 3) ≤
        (2 : ℝ) ^ (42 : ℕ) * (log2Real n) ^ 4 * M_real ^ 3 := by
      have hLmax_le' : (L_max n : ℝ) ≤ 176 * log2Real n * M_real := by linarith only [hLmax_le]
      calc 100000 * (B_macro n : ℝ) * ((L_max n : ℝ) ^ 3)
          ≤ 100000 * ((4002 / 1000 : ℝ) * log2Real n) * ((176 * log2Real n * M_real) ^ 3) := by
            gcongr
        _ = (400200 * 176 ^ 3 : ℝ) * (log2Real n) ^ 4 * M_real ^ 3 := by ring
        _ ≤ (2 : ℝ) ^ (42 : ℕ) * (log2Real n) ^ 4 * M_real ^ 3 := by
            have hnum : (400200 * 176 ^ 3 : ℝ) ≤ (2 : ℝ) ^ (42 : ℕ) := by norm_num
            gcongr
    have hlog := Real.log_le_log (by positivity) hpoly
    have hrhs : Real.log ((2 : ℝ) ^ (42 : ℕ) * (log2Real n) ^ 4 * M_real ^ 3) =
        (42 : ℕ) * Real.log 2 + (4 : ℕ) * Real.log (log2Real n) + (3 : ℕ) * Real.log M_real := by
      rw [Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity),
          Real.log_pow, Real.log_pow, Real.log_pow]
    rw [hrhs] at hlog
    have hlog_div : Real.log (100000 * (B_macro n : ℝ) * ((L_max n : ℝ) ^ 3)) / Real.log 2 ≤
        42 + 4 * M_real + 3 * (Real.log M_real / Real.log 2) := by
      rw [div_le_iff₀ hlog2_pos]
      have hrew : (42 + 4 * M_real + 3 * (Real.log M_real / Real.log 2)) * Real.log 2 =
          (42 : ℕ) * Real.log 2 + (4 : ℕ) * Real.log (log2Real n) + (3 : ℕ) * Real.log M_real := by
        dsimp [M_real]
        field_simp [ne_of_gt hlog2_pos]
      rw [hrew]
      exact hlog
    dsimp [B]
    linarith only [hlog_div, hM_ge]
  exact max_le hTerm1 (max_le hTerm2 hTerm3)
lemma phase2Admissible_base {n : ℕ} (hn : N0 ≤ n) :
    Phase2Admissible n delta0Base := by
  have hL : (500 : ℝ) ≤ log2Real n := log2Real_ge_500 hn
  have hM_le := log2_log2Real_le hn
  have hD := D_max_base_le hn
  have hd := log2_inv_delta0Base_le
  have hδ0 : 0 < delta0Base := by unfold delta0Base; norm_num
  refine ⟨hn, hδ0, le_rfl, ?_, ?_, ?_⟩
  · linarith only [hD, hM_le, hL]
  · exact L_macro_plus_B_macro_le_L_max hn (by
      have hM_ge := log2_log2Real_ge hn
      linarith only [hD, hM_ge])
  · exact max_terms_le_sEpoch_of_log_bound hn hδ0 (by linarith only [hL, hd])
private lemma M_epochs_mul_L_max_add_six_le {n : ℕ} (hn : N0 ≤ n) :
    (M_epochs n : ℝ) * (L_max n : ℝ) + 6 ≤
      100000 * (B_macro n : ℝ) * ((L_max n : ℝ) ^ 3) := by
  have hL : (500 : ℝ) ≤ log2Real n := log2Real_ge_500 hn
  have hM_ge := log2_log2Real_ge hn
  have hM_le := log2_log2Real_le hn
  have hMe_le : (M_epochs n : ℝ) ≤ (B_macro n : ℝ) := by
    unfold M_epochs B_macro
    have h1 : (Nat.ceil (Real.log (log2Real n) / Real.log 2) : ℝ) ≤
        Real.log (log2Real n) / Real.log 2 + 1 :=
      le_of_lt (Nat.ceil_lt_add_one (by linarith only [hM_ge]))
    have h2 : 4 * log2Real n ≤ (Nat.ceil (4 * log2Real n) : ℝ) := Nat.le_ceil _
    linarith only [h1, h2, hM_le, hL]
  have hB_ge : (1 : ℝ) ≤ (B_macro n : ℝ) := by
    unfold B_macro
    exact le_trans (by linarith only [hL]) (Nat.le_ceil _)
  have hLmax_ge : (1 : ℝ) ≤ (L_max n : ℝ) := by
    have h1 := L_max_ge hn
    nlinarith only [h1, hL, hM_ge]
  have hLmax_le_cube : (L_max n : ℝ) ≤ (L_max n : ℝ) ^ 3 := by
    have hsq : (L_max n : ℝ) ≤ (L_max n : ℝ) ^ 2 := by nlinarith only [hLmax_ge]
    nlinarith only [hLmax_ge, hsq]
  have h1 : (M_epochs n : ℝ) * (L_max n : ℝ) ≤ (B_macro n : ℝ) * (L_max n : ℝ) :=
    mul_le_mul_of_nonneg_right hMe_le (by linarith only [hLmax_ge])
  have h2 : (6 : ℝ) ≤ 6 * ((B_macro n : ℝ) * (L_max n : ℝ)) := by nlinarith only [hB_ge, hLmax_ge]
  have h3 : 7 * ((B_macro n : ℝ) * (L_max n : ℝ)) ≤
      100000 * (B_macro n : ℝ) * ((L_max n : ℝ) ^ 3) := by
    have hB_pos : 0 ≤ (B_macro n : ℝ) := by linarith only [hB_ge]
    nlinarith only [hLmax_le_cube, hB_pos, hLmax_ge]
  linarith only [h1, h2, h3]
private lemma sEpoch_le_delta_mul_sqrt {n : ℕ} {δ₀ : ℝ} (hδ0 : 0 ≤ δ₀) (m : ℕ) :
    sEpoch n δ₀ m ≤ δ₀ * Real.sqrt (n : ℝ) := by
  unfold sEpoch
  have hpow : (2 : ℝ) ^ (-(m : ℤ)) ≤ 1 := by
    rw [zpow_neg, zpow_natCast]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have hsqrt : 0 ≤ Real.sqrt (n : ℝ) := Real.sqrt_nonneg _
  have h1 : (2 : ℝ) ^ (-(m : ℤ)) * δ₀ ≤ 1 * δ₀ :=
    mul_le_mul_of_nonneg_right hpow hδ0
  calc (2 : ℝ) ^ (-(m : ℤ)) * δ₀ * Real.sqrt (n : ℝ)
      ≤ 1 * δ₀ * Real.sqrt (n : ℝ) := mul_le_mul_of_nonneg_right h1 hsqrt
    _ = δ₀ * Real.sqrt (n : ℝ) := by ring
lemma phase1_2_3_length_base {n : ℕ} (hn : N0 ≤ n) :
    (C1Base : ℝ) * Real.sqrt n + 3 * (n : ℝ) ^ ((9 : ℝ) / 28) +
      K_len * delta0Base * Real.log (Real.exp 1 / delta0Base) * Real.sqrt n +
      (M_epochs n : ℝ) * (L_max n : ℝ) +
      18 * delta0Base * Real.sqrt n + 6 ≤
    C2_asym * Real.sqrt n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := nat_ge_N0_pos hn
  have hn_ge_one : (1 : ℝ) ≤ (n : ℝ) := nat_ge_N0_ge_one hn
  have hsqrt_nonneg : 0 ≤ Real.sqrt (n : ℝ) := Real.sqrt_nonneg _
  have hpow_le : (n : ℝ) ^ ((9 : ℝ) / 28) ≤ Real.sqrt (n : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hn_ge_one (by norm_num)
  have hlog_ed : Real.log (Real.exp 1 / delta0Base) ≤ 12 := by
    have hδ0 : 0 < delta0Base := by unfold delta0Base; norm_num
    rw [Real.log_div (ne_of_gt (Real.exp_pos 1)) (ne_of_gt hδ0), Real.log_exp]
    have hd := log2_inv_delta0Base_le
    rw [one_div, Real.log_inv, div_le_iff₀ log_two_pos] at hd
    have hlt := log_two_lt
    linarith only [hd, hlt]
  have hML6 : (M_epochs n : ℝ) * (L_max n : ℝ) + 6 ≤ Real.sqrt (n : ℝ) := by
    have h1 := M_epochs_mul_L_max_add_six_le hn
    have hadm := phase2Admissible_base hn
    have h2 : 100000 * (B_macro n : ℝ) * ((L_max n : ℝ) ^ 3) ≤
        sEpoch n delta0Base (M_epochs n) :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hadm.2.2.2.2.2
    have h3 : sEpoch n delta0Base (M_epochs n) ≤ delta0Base * Real.sqrt (n : ℝ) :=
      sEpoch_le_delta_mul_sqrt (by unfold delta0Base; norm_num) _
    have h4 : delta0Base * Real.sqrt (n : ℝ) ≤ Real.sqrt (n : ℝ) := by
      have hd1 : delta0Base ≤ 1 := by unfold delta0Base; norm_num
      nlinarith only [hd1, hsqrt_nonneg]
    linarith only [h1, h2, h3, h4]
  have hK : K_len * delta0Base * Real.log (Real.exp 1 / delta0Base) * Real.sqrt (n : ℝ) ≤
      30 * Real.sqrt (n : ℝ) := by
    have hcoeff : K_len * delta0Base * Real.log (Real.exp 1 / delta0Base) ≤ 30 := by
      have hKd : K_len * delta0Base = (241 / 100 : ℝ) := by unfold K_len delta0Base; norm_num
      rw [hKd]
      linarith only [hlog_ed]
    exact mul_le_mul_of_nonneg_right hcoeff hsqrt_nonneg
  have h18 : 18 * delta0Base * Real.sqrt (n : ℝ) ≤ Real.sqrt (n : ℝ) := by
    have hcoeff : 18 * delta0Base ≤ 1 := by unfold delta0Base; norm_num
    nlinarith only [hcoeff, hsqrt_nonneg]
  unfold C1Base C2_asym
  push_cast
  linarith only [hpow_le, hML6, hK, h18, hsqrt_nonneg]
end SzykulaAvgReset

/- 单词按从左到右的顺序作用。任意一对可合并时，每次合并至少使像集减少一个状态。 -/
namespace SzykulaAvgReset
open Finset BigOperators
open law_cases law_cases.FinProb.supportBounds law_cases.FinProb.modelSupport
open law_cases.FinProb.entropy_budget resetScale rates depths times windows epochs scaleBounds
lemma wordFailure :
    let rec applyWord {n : ℕ} (A : (Bool → Fin n → Fin n)) (w : List Bool) (q : Fin n) : Fin n :=
      w.foldl (fun s c => A c s) q
    let rec imageSet {n : ℕ} (A : (Bool → Fin n → Fin n)) (w : List Bool) (S : Finset (Fin n)) : Finset (Fin n) :=
      S.image (applyWord A w)
    let rec preimageSet {n : ℕ} (A : (Bool → Fin n → Fin n)) (w : List Bool) (z : Fin n) : Finset (Fin n) :=
      Finset.univ.filter (fun x => applyWord A w x = z)
    let rec IsClosedSet {n : ℕ} (A : (Bool → Fin n → Fin n)) (T : Finset (Fin n)) : Prop :=
      ∀ c : Bool, ∀ x ∈ T, A c x ∈ T
    ∀ (n : ℕ) (w : List Bool) (z : Fin n),
    let F := fun (A : (Bool → Fin n → Fin n)) =>
      IsClosedSet A (preimageSet A w z) → imageSet A w (preimageSet A w z) ⊆ {z}
    (∀ x, F x) ↔ ¬ ∃ x, ¬ F x := by
  intro n w z F
  simp only [not_exists, not_not]
namespace wordFailure
end wordFailure
open wordFailure
lemma colorBounds :
    let rec dfaProb (n : ℕ) [NeZero n] : FinProb ((Bool → Fin n → Fin n)) :=
      unif
    let rec dfaEquivPi (n : ℕ) : (Bool → Fin n → Fin n) ≃ ((Bool × Fin n) → Fin n) :=
      ⟨fun A p => A p.1 p.2, fun f c q => f (c, q), fun _ => rfl, fun _ => rfl⟩
    let rec dfaColorProb (n : ℕ) [NeZero n] (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
        FinProb ((Bool → Fin n → Fin n) × (Fin n → Bool)) :=
      independent (dfaProb n) (productLaw (fun _ : Fin n => coin θ h0 h1))
    ∀ (n : ℕ) [NeZero n] (E : (Bool → Fin n → Fin n) → Prop),
    let F := fun θ : ℝ => ∀ (h : 0 ≤ θ) (g : θ ≤ 1),
      mass (dfaColorProb n θ h g) (fun p => E ((dfaEquivPi n).symm (dfaEquivPi n p.1))) = mass (dfaProb n) E
    (∀ x, F x) ↔ ¬ ∃ x, ¬ F x := by
  intro n i E F
  simp only [not_exists, not_not]
namespace colorBounds
end colorBounds
open colorBounds
@[simp] lemma applyWord_nil {n : ℕ} (A : (Bool → Fin n → Fin n)) (q : Fin n) :
    applyWord A [] q = q := rfl
@[simp] lemma applyWord_cons {n : ℕ} (A : (Bool → Fin n → Fin n)) (c : Bool) (w : List Bool) (q : Fin n) :
    applyWord A (c :: w) q = applyWord A w (A c q) := rfl
lemma applyWord_append {n : ℕ} (A : (Bool → Fin n → Fin n)) (w₁ w₂ : List Bool) (q : Fin n) :
    applyWord A (w₁ ++ w₂) q = applyWord A w₂ (applyWord A w₁ q) := by
  simp [applyWord, List.foldl_append]
lemma imageSet_append {n : ℕ} (A : (Bool → Fin n → Fin n)) (w₁ w₂ : List Bool) (S : Finset (Fin n)) :
    imageSet A (w₁ ++ w₂) S = imageSet A w₂ (imageSet A w₁ S) := by
  ext y
  simp [imageSet, applyWord_append]
lemma card_imageSet_le {n : ℕ} (A : (Bool → Fin n → Fin n)) (w : List Bool) (S : Finset (Fin n)) :
    (imageSet A w S).card ≤ S.card :=
  Finset.card_image_le
private lemma applyWord_mem_of_isClosedSet {n : ℕ} {A : (Bool → Fin n → Fin n)} {T : Finset (Fin n)}
    (hT : IsClosedSet A T) : ∀ (w : List Bool) {x : Fin n}, x ∈ T → applyWord A w x ∈ T
  | [], _, hx => hx
  | c :: w, _, hx => applyWord_mem_of_isClosedSet hT w (hT c _ hx)
private lemma imageSet_subset_of_isClosedSet {n : ℕ} {A : (Bool → Fin n → Fin n)} {T : Finset (Fin n)}
    (hT : IsClosedSet A T) (w : List Bool) {S : Finset (Fin n)} (hS : S ⊆ T) :
    imageSet A w S ⊆ T := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
  exact applyWord_mem_of_isClosedSet hT w (hS hx)
private lemma imageSet_nil {n : ℕ} (A : (Bool → Fin n → Fin n)) (S : Finset (Fin n)) :
    imageSet A [] S = S := by
  ext x
  simp [imageSet]
private lemma collapse_of_all_pairs_merge_closed {n : ℕ} (A : (Bool → Fin n → Fin n)) (D : ℕ)
    (T : Finset (Fin n)) (hT : IsClosedSet A T)
    (hpair : ∀ x ∈ T, ∀ y ∈ T, ∃ w : List Bool, w.length ≤ D ∧ applyWord A w x = applyWord A w y) :
    ∀ (k : ℕ) (S : Finset (Fin n)), S.card = k → S ⊆ T → S.Nonempty →
      ∃ w : List Bool, w.length ≤ (k - 1) * D ∧ (imageSet A w S).card = 1 := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro S hcard hST hSne
    by_cases hk : k ≤ 1
    · have hS1 : S.card = 1 := le_antisymm (hcard ▸ hk) (Finset.one_le_card.mpr hSne)
      refine ⟨[], by simp, ?_⟩
      simpa [imageSet_nil] using hS1
    · have h1lt : 1 < S.card := by omega
      obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp h1lt
      obtain ⟨w₁, hw₁len, hw₁eq⟩ := hpair x (hST hx) y (hST hy)
      let S' := imageSet A w₁ S
      have hS'ne : S'.Nonempty := hSne.image _
      have hS'T : S' ⊆ T := imageSet_subset_of_isClosedSet hT w₁ hST
      have hS'eq : S' = (S.erase y).image (applyWord A w₁) := by
        ext z
        simp only [S', imageSet, Finset.mem_image, Finset.mem_erase]
        constructor
        · rintro ⟨q, hq, rfl⟩
          by_cases hqy : q = y
          · exact ⟨x, ⟨hxy, hx⟩, hqy ▸ hw₁eq⟩
          · exact ⟨q, ⟨hqy, hq⟩, rfl⟩
        · rintro ⟨q, ⟨_, hq⟩, rfl⟩
          exact ⟨q, hq, rfl⟩
      have hS'card_le : S'.card ≤ k - 1 := by
        calc S'.card = ((S.erase y).image (applyWord A w₁)).card := by rw [hS'eq]
          _ ≤ (S.erase y).card := Finset.card_image_le
          _ = S.card - 1 := Finset.card_erase_of_mem hy
          _ = k - 1 := by rw [hcard]
      have hS'lt : S'.card < k := by omega
      obtain ⟨w₂, hw₂len, hw₂card⟩ := ih S'.card hS'lt S' rfl hS'T hS'ne
      refine ⟨w₁ ++ w₂, ?_, ?_⟩
      · have hS'pos : 1 ≤ S'.card := Finset.one_le_card.mpr hS'ne
        calc (w₁ ++ w₂).length = w₁.length + w₂.length := List.length_append
          _ ≤ D + (S'.card - 1) * D := Nat.add_le_add hw₁len hw₂len
          _ = (1 + (S'.card - 1)) * D := by rw [Nat.add_mul, one_mul]
          _ = S'.card * D := by rw [Nat.add_sub_of_le hS'pos]
          _ ≤ (k - 1) * D := Nat.mul_le_mul_right D hS'card_le
      · rw [imageSet_append]
        exact hw₂card
theorem collapse_of_all_pairs_merge {n : ℕ} (A : (Bool → Fin n → Fin n)) (D : ℕ)
    (hpair : ∀ x y : Fin n, ∃ w : List Bool, w.length ≤ D ∧ applyWord A w x = applyWord A w y)
    (S : Finset (Fin n)) (hS : S.Nonempty) :
    ∃ w : List Bool, w.length ≤ (S.card - 1) * D ∧ (imageSet A w S).card = 1 :=
  collapse_of_all_pairs_merge_closed A D Finset.univ (fun _ _ _ => Finset.mem_univ _)
    (fun x _ y _ => hpair x y) S.card S rfl (Finset.subset_univ S) hS
lemma dfaProb_eq_mapEquiv_pi (n : ℕ) [NeZero n] :
    dfaProb n =
      mapLaw (productLaw (fun _ : Bool × Fin n => unif (Ω := Fin n)))
        (dfaEquivPi n).symm := by
  have hweight : (dfaProb n).val =
      (mapLaw (productLaw (fun _ : Bool × Fin n => unif (Ω := Fin n)))
        (dfaEquivPi n).symm).val := by
    funext A
    simp only [dfaProb, unif, mapLaw, productLaw]
    rw [Finset.prod_const, Finset.card_univ, inv_pow]
    congr 1
    have hcard : Fintype.card ((Bool → Fin n → Fin n)) =
        Fintype.card (Fin n) ^ Fintype.card (Bool × Fin n) := by
      rw [Fintype.card_congr (dfaEquivPi n), Fintype.card_fun]
    rw [hcard, Nat.cast_pow]
  cases hL : dfaProb n
  cases hR : mapLaw (productLaw (fun _ : Bool × Fin n => unif (Ω := Fin n)))
      (dfaEquivPi n).symm
  rw [hL, hR] at hweight
  simp only at hweight
  subst hweight
  rfl
lemma firstImage :
    let rec iterImage {V : Type} [Fintype V] [DecidableEq V] (f : V → V) (k : ℕ) : Finset V :=
      Finset.univ.image (f^[k])
    let rec L1Prime (n C1 : ℕ) : ℕ :=
      Nat.ceil ((C1 : ℝ) * Real.sqrt (n : ℝ) / (mPhase1 n : ℝ))
    let rec phase1Word (n C1 : ℕ) : List Bool :=
      let m := mPhase1 n
      let block : List Bool := true :: List.replicate m false
      List.replicate m false ++ (List.replicate (L1Prime n C1) block).flatten
    let rec phase1VPrime {n : ℕ} (A : (Bool → Fin n → Fin n)) : Finset (Fin n) :=
      iterImage (A false) (mPhase1 n)
    ∀ (n : ℕ) (C : ℕ),
    let F := fun (A : Bool → Fin n → Fin n) => (imageSet A (phase1Word n C) univ).card ≤ (phase1VPrime A).card
    (∀ x, F x) ↔ ¬ ∃ x, ¬ F x := by
  intro n C F
  simp only [not_exists, not_not]
namespace firstImage
end firstImage
open firstImage
lemma pairFailure :
    let rec hasClosedSetOfCard {n : ℕ} (k : ℕ) (A : (Bool → Fin n → Fin n)) : Prop :=
      ∃ T : Finset (Fin n), T.card = k ∧ IsClosedSet A T
    let rec hasSmallClosedSet {n : ℕ} (K : ℕ) (A : (Bool → Fin n → Fin n)) : Prop :=
      ∃ k, 1 ≤ k ∧ k ≤ K ∧ hasClosedSetOfCard k A
    let rec pairSyncEvent (n : ℕ) (A : (Bool → Fin n → Fin n)) : Prop :=
      ∀ x y : Fin n, ∃ w : List Bool,
        (w.length : ℝ) ≤ 18 * log2Real n ∧ applyWord A w x = applyWord A w y
    ∀ (n : ℕ),
    let F := fun A => ¬ hasSmallClosedSet 3 A → pairSyncEvent n A
    (∀ x, F x) ↔ ¬ ∃ x, ¬ F x := by
  intro n F
  simp only [not_exists, not_not]
namespace pairFailure
end pairFailure
open pairFailure
end SzykulaAvgReset

/- 固定颜色后，先观察所有第一字母的边及蓝色状态的第二字母边。 -/
namespace SzykulaAvgReset
open Finset BigOperators
open law_cases law_cases.FinProb.supportBounds law_cases.FinProb.modelSupport
open law_cases.FinProb.entropy_budget resetScale rates depths times windows epochs scaleBounds
open wordFailure colorBounds firstImage pairFailure
lemma safeWalks :
    let rec goodPreimageEvent (n D K : ℕ) (A : (Bool → Fin n → Fin n)) : Prop :=
      ∀ z : Fin n, ∀ w : List Bool, 1 ≤ w.length → w.length ≤ D →
        (preimageSet A w z).card ≤ K
    let rec isBlueSafe {n : ℕ} (A : (Bool → Fin n → Fin n)) (χ : Fin n → Bool) : List Bool → Fin n → Prop
      | [], _ => True
      | c :: ws, x => (c = true → χ x = true) ∧ isBlueSafe A χ ws (A c x)
    let rec bluePreimageSet {n : ℕ} (A : (Bool → Fin n → Fin n)) (χ : Fin n → Bool)
        (w : List Bool) (z : Fin n) : Finset (Fin n) :=
      open Classical in
      Finset.univ.filter (fun v => isBlueSafe A χ w v ∧ applyWord A w v = z)
    let rec isSimpleBlueMerge {n : ℕ} (A : (Bool → Fin n → Fin n)) (χ : Fin n → Bool)
        (x y : Fin n) (u : List Bool) : Prop :=
      x ≠ y ∧
      isBlueSafe A χ u x ∧ isBlueSafe A χ u y ∧
      applyWord A u x = applyWord A u y ∧
      (∀ i j : ℕ, i < u.length → j < u.length → i ≠ j →
        applyWord A (u.take i) x ≠ applyWord A (u.take j) x) ∧
      (∀ i j : ℕ, i < u.length → j < u.length → i ≠ j →
        applyWord A (u.take i) y ≠ applyWord A (u.take j) y) ∧
      (∀ i j : ℕ, i < u.length → j < u.length →
        applyWord A (u.take i) x ≠ applyWord A (u.take j) y) ∧
      (∀ i : ℕ, i < u.length → applyWord A (u.take i) x ≠ applyWord A u x) ∧
      (∀ i : ℕ, i < u.length → applyWord A (u.take i) y ≠ applyWord A u x)
    let rec wordProbAlpha (α : ℝ) (u : List Bool) : ℝ :=
      (1 - α) ^ (u.count false) * α ^ (u.count true)
    let rec blueMergePairsForWord {n : ℕ} (A : (Bool → Fin n → Fin n)) (χ : Fin n → Bool)
        (u : List Bool) : Finset (Fin n × Fin n) :=
      open Classical in
      Finset.univ.filter (fun p => p.1 < p.2 ∧ isSimpleBlueMerge A χ p.1 p.2 u)
    let rec denseBlueSyncSet {n : ℕ} (A : (Bool → Fin n → Fin n)) (χ : Fin n → Bool) (d₁ : ℕ) :
        Finset (Fin n × Fin n) :=
      open Classical in
      Finset.univ.filter (fun p =>
        p.1 = p.2 ∨ ∃ u : Fin d₁ → Bool,
          isBlueSafe A χ (List.ofFn u) p.1 ∧
          isBlueSafe A χ (List.ofFn u) p.2 ∧
          applyWord A (List.ofFn u) p.1 = applyWord A (List.ofFn u) p.2)
    ∀ (n d K : ℕ) (A : Bool → Fin n → Fin n) (χ : Fin n → Bool),
    let F := fun w : List Bool => goodPreimageEvent n d K A → w.length ≤ d →
      ∀ p ∈ blueMergePairsForWord A χ w, p ∈ denseBlueSyncSet A χ w.length
    (∀ x, F x) ↔ ¬ ∃ x, ¬ F x := by
  intro n d K A χ F
  simp only [not_exists, not_not]
namespace safeWalks
end safeWalks
open safeWalks
lemma mergeGraphs :
    let rec blueGraphEdges {n : ℕ} (A : (Bool → Fin n → Fin n)) (χ : Fin n → Bool) (d : ℕ) :
        Finset (Fin n × Fin n) :=
      open Classical in
      Finset.univ.filter (fun p =>
        p.1 < p.2 ∧ ∃ u : Fin d → Bool, isSimpleBlueMerge A χ p.1 p.2 (List.ofFn u))
    let rec blueGraphDeg {n : ℕ} (A : (Bool → Fin n → Fin n)) (χ : Fin n → Bool) (d : ℕ)
        (v : Fin n) : ℕ :=
      open Classical in
      (Finset.univ.filter (fun y =>
        (v < y ∧ (v, y) ∈ blueGraphEdges A χ d) ∨
        (y < v ∧ (y, v) ∈ blueGraphEdges A χ d))).card
    let rec blueGraphQ {n : ℕ} (A : (Bool → Fin n → Fin n)) (χ : Fin n → Bool) (d : ℕ) : ℝ :=
      ∑ x : Fin n, ((blueGraphDeg A χ d x : ℝ) ^ 2)
    let rec prunedBlueEdges {n : ℕ} (A : (Bool → Fin n → Fin n)) (χ : Fin n → Bool) (d : ℕ) :
        Finset (Fin n × Fin n) :=
      open Classical in
      (blueGraphEdges A χ d).filter (fun p =>
        (blueGraphDeg A χ d p.1 : ℝ) ≤ 500 * betaStar ^ d ∧
        (blueGraphDeg A χ d p.2 : ℝ) ≤ 500 * betaStar ^ d)
    let rec prunedBlueDeg {n : ℕ} (A : (Bool → Fin n → Fin n)) (χ : Fin n → Bool) (d : ℕ)
        (v : Fin n) : ℕ :=
      open Classical in
      (Finset.univ.filter (fun y =>
        (v < y ∧ (v, y) ∈ prunedBlueEdges A χ d) ∨
        (y < v ∧ (y, v) ∈ prunedBlueEdges A χ d))).card
    let rec wordLexLe {d : ℕ} (u v : Fin d → Bool) : Prop :=
      List.ofFn u ≤ List.ofFn v
    let rec minLexCell {n d : ℕ} (A : (Bool → Fin n → Fin n)) (χ : Fin n → Bool)
        (u : Fin d → Bool) : Finset (Fin n × Fin n) :=
      open Classical in
      (prunedBlueEdges A χ d).filter (fun p =>
        isSimpleBlueMerge A χ p.1 p.2 (List.ofFn u) ∧
        ∀ w : Fin d → Bool, isSimpleBlueMerge A χ p.1 p.2 (List.ofFn w) → wordLexLe u w)
    let rec isPrefixCappedBlueSafe {n : ℕ} (A : (Bool → Fin n → Fin n)) (χ : Fin n → Bool) (K : ℕ)
        (w : List Bool) (x : Fin n) : Prop :=
      isBlueSafe A χ w x ∧
      ∀ j : ℕ, 1 ≤ j → j ≤ w.length →
        (bluePreimageSet A χ (w.take j) (applyWord A (w.take j) x)).card ≤ K
    let rec goodBlueEvent (n D : ℕ) (A : (Bool → Fin n → Fin n)) (χ : Fin n → Bool) : Prop :=
      ∀ d : ℕ, 1 ≤ d → d ≤ D →
        ((9 / 20 : ℝ) * (n : ℝ) * betaStar ^ d ≤ ((blueGraphEdges A χ d).card : ℝ)) ∧
        (blueGraphQ A χ d ≤ 8 * (n : ℝ) * betaStar ^ (2 * d)) ∧
        (∀ u : Fin d → Bool,
          ((blueMergePairsForWord A χ (List.ofFn u)).card : ℝ) ≤
            (11 / 20 : ℝ) * (n : ℝ) * betaStar ^ d * wordProbAlpha alphaTilt (List.ofFn u))
    ∀ (n D : ℕ) (A : Bool → Fin n → Fin n) (χ : Fin n → Bool),
    let F := fun d : ℕ => goodBlueEvent n D A χ → 1 ≤ d → d ≤ D →
      ∀ u : Fin d → Bool, minLexCell A χ u ⊆ prunedBlueEdges A χ d
    (∀ x, F x) ↔ ¬ ∃ x, ¬ F x := by
  intro n D A χ F
  simp only [not_exists, not_not]
namespace mergeGraphs
end mergeGraphs
open mergeGraphs
lemma isBlueSafe_append {n : ℕ} (A : (Bool → Fin n → Fin n)) (χ : Fin n → Bool)
    (w₁ w₂ : List Bool) (x : Fin n) :
    isBlueSafe A χ (w₁ ++ w₂) x ↔
      isBlueSafe A χ w₁ x ∧ isBlueSafe A χ w₂ (applyWord A w₁ x) := by
  induction w₁ generalizing x with
  | nil => simp [isBlueSafe]
  | cons c ws ih =>
    simp only [List.cons_append, isBlueSafe, applyWord_cons, ih, and_assoc]
lemma isBlueSafe_take {n : ℕ} {A : (Bool → Fin n → Fin n)} {χ : Fin n → Bool}
    {w : List Bool} {x : Fin n} (h : isBlueSafe A χ w x) (j : ℕ) :
    isBlueSafe A χ (w.take j) x := by
  have h1 : isBlueSafe A χ (w.take j ++ w.drop j) x := by simpa [List.take_append_drop] using h
  exact ((isBlueSafe_append A χ (w.take j) (w.drop j) x).mp h1).1
lemma applyWord_take_succ {n : ℕ} (A : (Bool → Fin n → Fin n)) (w : List Bool) (x : Fin n)
    {r : ℕ} (hr : r < w.length) :
    applyWord A (w.take (r + 1)) x = A w[r] (applyWord A (w.take r) x) := by
  rw [List.take_succ_eq_append_getElem hr, applyWord_append]
  rfl
lemma isBlueSafe_take_succ_iff {n : ℕ} (A : (Bool → Fin n → Fin n)) (χ : Fin n → Bool)
    (w : List Bool) (x : Fin n) {r : ℕ} (hr : r < w.length) :
    isBlueSafe A χ (w.take (r + 1)) x ↔
      isBlueSafe A χ (w.take r) x ∧ (w[r] = true → χ (applyWord A (w.take r) x) = true) := by
  rw [List.take_succ_eq_append_getElem hr, isBlueSafe_append]
  simp [isBlueSafe]
lemma avoid_slot_eq {n : ℕ} (A A' : (Bool → Fin n → Fin n)) (χ χ' : Fin n → Bool)
    (v : Fin n) (c : Bool)
    (hA : ∀ c' u, (c', u) ≠ (c, v) → A c' u = A' c' u)
    (hχ : ∀ u, (c = false ∨ u ≠ v) → χ u = χ' u)
    (w : List Bool) (x : Fin n)
    (havoid : ∀ (r : ℕ) (hr : r < w.length), w[r] = c → applyWord A (w.take r) x ≠ v) :
    (∀ j ≤ w.length, applyWord A (w.take j) x = applyWord A' (w.take j) x) ∧
    (isBlueSafe A χ w x → isBlueSafe A' χ' w x) := by
  have hwalk : ∀ j ≤ w.length, applyWord A (w.take j) x = applyWord A' (w.take j) x := by
    intro j hj
    induction j with
    | zero => simp
    | succ r ih =>
      have hr : r < w.length := by omega
      rw [applyWord_take_succ A w x hr, applyWord_take_succ A' w x hr, ← ih (by omega)]
      apply hA
      intro heq
      have hc : w[r] = c := congrArg Prod.fst heq
      have hv : applyWord A (w.take r) x = v := congrArg Prod.snd heq
      exact havoid r hr hc hv
  refine ⟨hwalk, ?_⟩
  intro hsafe
  suffices h : ∀ j ≤ w.length, isBlueSafe A' χ' (w.take j) x by
    simpa [List.take_length] using h w.length le_rfl
  intro j hj
  induction j with
  | zero => simp [isBlueSafe]
  | succ r ih =>
    have hr : r < w.length := by omega
    rw [isBlueSafe_take_succ_iff A' χ' w x hr]
    refine ⟨ih (by omega), ?_⟩
    intro htrue
    have hsafe_r := (isBlueSafe_take_succ_iff A χ w x hr).mp (isBlueSafe_take hsafe (r + 1))
    have hχ_eq : χ (applyWord A (w.take r) x) = χ' (applyWord A (w.take r) x) := by
      apply hχ
      cases hc : c with
      | false => left; rfl
      | true =>
        right
        exact havoid r hr (by rw [htrue, hc])
    rw [← hwalk r (by omega), ← hχ_eq]
    exact hsafe_r.2 htrue
lemma master_trajectory_perturbation_one_side {n : ℕ} (A A' : (Bool → Fin n → Fin n))
    (χ χ' : Fin n → Bool) (K : ℕ) (v : Fin n) (c : Bool)
    (hA : ∀ c' u, (c', u) ≠ (c, v) → A c' u = A' c' u)
    (hχ : ∀ u, (c = false ∨ u ≠ v) → χ u = χ' u)
    (w : List Bool) (hw : 1 ≤ w.length) :
    open Classical in
    (Finset.univ.filter (fun x =>
        isPrefixCappedBlueSafe A χ K w x ∧
          (¬ isPrefixCappedBlueSafe A' χ' K w x ∨
            ∃ j ≤ w.length, applyWord A (w.take j) x ≠ applyWord A' (w.take j) x))).card ≤
      2 * w.length ^ 2 * K := by
  classical
  set S := Finset.univ.filter (fun x =>
      isPrefixCappedBlueSafe A χ K w x ∧
        (¬ isPrefixCappedBlueSafe A' χ' K w x ∨
          ∃ j ≤ w.length, applyWord A (w.take j) x ≠ applyWord A' (w.take j) x))
  by_cases hS : S.Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.card_empty]
    exact Nat.zero_le _
  have hK : 1 ≤ K := by
    obtain ⟨x₀, hx₀⟩ := hS
    have hcap := (Finset.mem_filter.mp hx₀).2.1
    have hmem : x₀ ∈ bluePreimageSet A χ (w.take 1) (applyWord A (w.take 1) x₀) := by
      simp only [bluePreimageSet, Finset.mem_filter, Finset.mem_univ, true_and, and_true]
      exact isBlueSafe_take hcap.1 1
    have hpos : 1 ≤ (bluePreimageSet A χ (w.take 1) (applyWord A (w.take 1) x₀)).card :=
      Finset.one_le_card.mpr ⟨x₀, hmem⟩
    exact le_trans hpos (hcap.2 1 le_rfl hw)
  let C1 : Fin w.length → Finset (Fin n) := fun r =>
    S.filter (fun x => applyWord A (w.take r.1) x = v)
  let C2 : Fin w.length × Fin w.length → Finset (Fin n) := fun p =>
    S.filter (fun x =>
      applyWord A (w.take (p.1.1 + 1)) x =
        applyWord A' ((w.take (p.1.1 + 1)).drop p.2.1) v)
  have hsub : S ⊆ (Finset.univ.biUnion C1) ∪ (Finset.univ.biUnion C2) := by
    intro x hx
    have hx' := (Finset.mem_filter.mp hx).2
    have hcap := hx'.1
    by_cases hvis : ∃ (r : ℕ) (hr : r < w.length), w[r] = c ∧ applyWord A (w.take r) x = v
    · obtain ⟨r, hr, _, hrv⟩ := hvis
      apply Finset.mem_union_left
      exact Finset.mem_biUnion.mpr ⟨⟨r, hr⟩, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hx, hrv⟩⟩
    · push Not at hvis
      have havoid := avoid_slot_eq A A' χ χ' v c hA hχ w x hvis
      have hnotcap' : ¬ isPrefixCappedBlueSafe A' χ' K w x := by
        rcases hx'.2 with h1 | ⟨j, hj, hne⟩
        · exact h1
        · exact absurd (havoid.1 j hj) hne
      have hsafe' : isBlueSafe A' χ' w x := havoid.2 hcap.1
      have hexj : ∃ j, 1 ≤ j ∧ j ≤ w.length ∧
          K < (bluePreimageSet A' χ' (w.take j) (applyWord A' (w.take j) x)).card := by
        by_contra hall
        push Not at hall
        exact hnotcap' ⟨hsafe', hall⟩
      obtain ⟨j, hj1, hjw, hcard'⟩ := hexj
      have hzj : applyWord A (w.take j) x = applyWord A' (w.take j) x := havoid.1 j hjw
      have hcard : (bluePreimageSet A χ (w.take j) (applyWord A (w.take j) x)).card ≤ K :=
        hcap.2 j hj1 hjw
      have hnot_sub : ¬ (bluePreimageSet A' χ' (w.take j) (applyWord A' (w.take j) x) ⊆
          bluePreimageSet A χ (w.take j) (applyWord A (w.take j) x)) := by
        intro hss
        have hle := Finset.card_le_card hss
        omega
      obtain ⟨y, hy', hy⟩ := Finset.not_subset.mp hnot_sub
      simp only [bluePreimageSet, Finset.mem_filter, Finset.mem_univ, true_and] at hy' hy
      have hA' : ∀ c' u, (c', u) ≠ (c, v) → A' c' u = A c' u := fun c' u hne => (hA c' u hne).symm
      have hχ' : ∀ u, (c = false ∨ u ≠ v) → χ' u = χ u := fun u h => (hχ u h).symm
      have hyvis : ∃ (r : ℕ) (hr : r < (w.take j).length),
          (w.take j)[r] = c ∧ applyWord A' ((w.take j).take r) y = v := by
        by_contra hno
        push Not at hno
        have hyav := avoid_slot_eq A' A χ' χ v c hA' hχ' (w.take j) y hno
        have hyeq : applyWord A (w.take j) y = applyWord A (w.take j) x := by
          have := hyav.1 (w.take j).length le_rfl
          rw [List.take_length] at this
          rw [← this, hy'.2, ← hzj]
        exact hy ⟨hyav.2 hy'.1, hyeq⟩
      obtain ⟨r, hr, _, hry⟩ := hyvis
      have hlen_take : (w.take j).length = j := List.length_take_of_le hjw
      have hrj : r < j := by omega
      have hrt : r < w.length := by omega
      have htarget : applyWord A (w.take j) x = applyWord A' ((w.take j).drop r) v := by
        rw [hzj, ← hy'.2]
        have hsplit : w.take j = (w.take j).take r ++ (w.take j).drop r :=
          (List.take_append_drop r (w.take j)).symm
        conv_lhs => rw [hsplit]
        rw [applyWord_append, hry]
      apply Finset.mem_union_right
      refine Finset.mem_biUnion.mpr ⟨(⟨j - 1, by omega⟩, ⟨r, hrt⟩), Finset.mem_univ _, ?_⟩
      refine Finset.mem_filter.mpr ⟨hx, ?_⟩
      have hj_eq : j - 1 + 1 = j := by omega
      simpa [hj_eq] using htarget
  have hC1 : ∀ r : Fin w.length, (C1 r).card ≤ K := by
    intro r
    by_cases hr0 : r.1 = 0
    · have hsub1 : C1 r ⊆ {v} := by
        intro x hx
        have hrv := (Finset.mem_filter.mp hx).2
        simp [hr0] at hrv
        exact Finset.mem_singleton.mpr hrv
      exact le_trans (Finset.card_le_card hsub1) (by simpa using hK)
    · by_cases hne : (C1 r).Nonempty
      swap
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; exact Nat.zero_le _
      obtain ⟨x₀, hx₀⟩ := hne
      have hx₀S := (Finset.mem_filter.mp hx₀).1
      have hx₀v := (Finset.mem_filter.mp hx₀).2
      have hcap₀ := (Finset.mem_filter.mp hx₀S).2.1
      have hsub1 : C1 r ⊆ bluePreimageSet A χ (w.take r.1) v := by
        intro x hx
        have hxS := (Finset.mem_filter.mp hx).1
        have hxv := (Finset.mem_filter.mp hx).2
        have hcap := (Finset.mem_filter.mp hxS).2.1
        simp only [bluePreimageSet, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨isBlueSafe_take hcap.1 r.1, hxv⟩
      have hcapv : (bluePreimageSet A χ (w.take r.1) v).card ≤ K := by
        rw [← hx₀v]
        exact hcap₀.2 r.1 (by omega) (by omega)
      exact le_trans (Finset.card_le_card hsub1) hcapv
  have hC2 : ∀ p : Fin w.length × Fin w.length, (C2 p).card ≤ K := by
    intro p
    by_cases hne : (C2 p).Nonempty
    swap
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; exact Nat.zero_le _
    obtain ⟨x₀, hx₀⟩ := hne
    have hx₀S := (Finset.mem_filter.mp hx₀).1
    have hx₀z := (Finset.mem_filter.mp hx₀).2
    have hcap₀ := (Finset.mem_filter.mp hx₀S).2.1
    set z := applyWord A' ((w.take (p.1.1 + 1)).drop p.2.1) v
    have hsub2 : C2 p ⊆ bluePreimageSet A χ (w.take (p.1.1 + 1)) z := by
      intro x hx
      have hxS := (Finset.mem_filter.mp hx).1
      have hxz := (Finset.mem_filter.mp hx).2
      have hcap := (Finset.mem_filter.mp hxS).2.1
      simp only [bluePreimageSet, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨isBlueSafe_take hcap.1 (p.1.1 + 1), hxz⟩
    have hcapz : (bluePreimageSet A χ (w.take (p.1.1 + 1)) z).card ≤ K := by
      rw [← hx₀z]
      exact hcap₀.2 (p.1.1 + 1) (by omega) (by omega)
    exact le_trans (Finset.card_le_card hsub2) hcapz
  calc S.card
      ≤ ((Finset.univ.biUnion C1) ∪ (Finset.univ.biUnion C2)).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ.biUnion C1).card + (Finset.univ.biUnion C2).card := Finset.card_union_le _ _
    _ ≤ (∑ r : Fin w.length, (C1 r).card) + (∑ p : Fin w.length × Fin w.length, (C2 p).card) :=
        add_le_add Finset.card_biUnion_le Finset.card_biUnion_le
    _ ≤ (∑ _r : Fin w.length, K) + (∑ _p : Fin w.length × Fin w.length, K) :=
        add_le_add (Finset.sum_le_sum (fun r _ => hC1 r)) (Finset.sum_le_sum (fun p _ => hC2 p))
    _ = w.length * K + w.length * w.length * K := by simp [mul_assoc]
    _ ≤ 2 * w.length ^ 2 * K := by
        have hlen : w.length ≤ w.length * w.length := Nat.le_mul_self w.length
        nlinarith
theorem master_trajectory_perturbation {n : ℕ} (A A' : (Bool → Fin n → Fin n)) (χ χ' : Fin n → Bool)
    (K : ℕ) (v : Fin n) (c : Bool)
    (hA : ∀ c' u, (c', u) ≠ (c, v) → A c' u = A' c' u)
    (hχ : ∀ u, (c = false ∨ u ≠ v) → χ u = χ' u)
    (w : List Bool) (hw : 1 ≤ w.length) :
    open Classical in
    ((Finset.univ.filter (fun x =>
        (isPrefixCappedBlueSafe A χ K w x ∧
          (¬ isPrefixCappedBlueSafe A' χ' K w x ∨
            ∃ j ≤ w.length, applyWord A (w.take j) x ≠ applyWord A' (w.take j) x)) ∨
        (isPrefixCappedBlueSafe A' χ' K w x ∧
          (¬ isPrefixCappedBlueSafe A χ K w x ∨
            ∃ j ≤ w.length, applyWord A (w.take j) x ≠ applyWord A' (w.take j) x)))).card : ℝ) ≤
      4 * (w.length : ℝ) ^ 2 * (K : ℝ) := by
  classical
  have h1 := master_trajectory_perturbation_one_side A A' χ χ' K v c hA hχ w hw
  have hA' : ∀ c' u, (c', u) ≠ (c, v) → A' c' u = A c' u := fun c' u hne => (hA c' u hne).symm
  have hχ' : ∀ u, (c = false ∨ u ≠ v) → χ' u = χ u := fun u h => (hχ u h).symm
  have h2 := master_trajectory_perturbation_one_side A' A χ' χ K v c hA' hχ' w hw
  have hsub :
      Finset.univ.filter (fun x =>
        (isPrefixCappedBlueSafe A χ K w x ∧
          (¬ isPrefixCappedBlueSafe A' χ' K w x ∨
            ∃ j ≤ w.length, applyWord A (w.take j) x ≠ applyWord A' (w.take j) x)) ∨
        (isPrefixCappedBlueSafe A' χ' K w x ∧
          (¬ isPrefixCappedBlueSafe A χ K w x ∨
            ∃ j ≤ w.length, applyWord A (w.take j) x ≠ applyWord A' (w.take j) x))) ⊆
      Finset.univ.filter (fun x =>
        isPrefixCappedBlueSafe A χ K w x ∧
          (¬ isPrefixCappedBlueSafe A' χ' K w x ∨
            ∃ j ≤ w.length, applyWord A (w.take j) x ≠ applyWord A' (w.take j) x)) ∪
      Finset.univ.filter (fun x =>
        isPrefixCappedBlueSafe A' χ' K w x ∧
          (¬ isPrefixCappedBlueSafe A χ K w x ∨
            ∃ j ≤ w.length, applyWord A' (w.take j) x ≠ applyWord A (w.take j) x)) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hx ⊢
    rcases hx with hL | hR
    · exact Or.inl hL
    · right
      refine ⟨hR.1, hR.2.imp id (fun ⟨j, hj, hne⟩ => ⟨j, hj, hne.symm⟩)⟩
  have hnat :
      (Finset.univ.filter (fun x =>
        (isPrefixCappedBlueSafe A χ K w x ∧
          (¬ isPrefixCappedBlueSafe A' χ' K w x ∨
            ∃ j ≤ w.length, applyWord A (w.take j) x ≠ applyWord A' (w.take j) x)) ∨
        (isPrefixCappedBlueSafe A' χ' K w x ∧
          (¬ isPrefixCappedBlueSafe A χ K w x ∨
            ∃ j ≤ w.length, applyWord A (w.take j) x ≠ applyWord A' (w.take j) x)))).card ≤
      4 * w.length ^ 2 * K := by
    calc _ ≤ _ := Finset.card_le_card hsub
      _ ≤ _ + _ := Finset.card_union_le _ _
      _ ≤ 2 * w.length ^ 2 * K + 2 * w.length ^ 2 * K := add_le_add h1 h2
      _ = 4 * w.length ^ 2 * K := by ring
  exact_mod_cast hnat
theorem prunedBlue_props_of_goodBlueEvent {n D : ℕ} {A : (Bool → Fin n → Fin n)} {χ : Fin n → Bool}
    (hblue : goodBlueEvent n D A χ) {d : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ D) :
    ((43 / 100 : ℝ) * (n : ℝ) * betaStar ^ d ≤ ((prunedBlueEdges A χ d).card : ℝ)) ∧
    (∀ v : Fin n, (prunedBlueDeg A χ d v : ℝ) ≤ 500 * betaStar ^ d) ∧
    (∑ v : Fin n, ((prunedBlueDeg A χ d v : ℝ) ^ 2) ≤ 8 * (n : ℝ) * betaStar ^ (2 * d)) ∧
    (∀ p ∈ prunedBlueEdges A χ d, ∃! u : Fin d → Bool, p ∈ minLexCell A χ u) ∧
    (∀ u : Fin d → Bool,
      ((minLexCell A χ u).card : ℝ) ≤
        (11 / 20 : ℝ) * (n : ℝ) * betaStar ^ d * wordProbAlpha alphaTilt (List.ofFn u)) := by
  classical
  obtain ⟨hE, hQ, hU⟩ := hblue d hd1 hd2
  have hbeta_pos : (0 : ℝ) < betaStar ^ d := by unfold betaStar; positivity
  have hdeg_le : ∀ v : Fin n, prunedBlueDeg A χ d v ≤ blueGraphDeg A χ d v := by
    intro v
    apply Finset.card_le_card
    intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    rcases hy with ⟨hlt, hp⟩ | ⟨hlt, hp⟩
    · exact Or.inl ⟨hlt, (Finset.mem_filter.mp hp).1⟩
    · exact Or.inr ⟨hlt, (Finset.mem_filter.mp hp).1⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  ·
    set highV : Finset (Fin n) :=
      Finset.univ.filter (fun v => 500 * betaStar ^ d < (blueGraphDeg A χ d v : ℝ))
    let incEdges : Fin n → Finset (Fin n × Fin n) := fun v =>
      (blueGraphEdges A χ d).filter (fun p => p.1 = v ∨ p.2 = v)
    have hdiff_sub : blueGraphEdges A χ d \ prunedBlueEdges A χ d ⊆ highV.biUnion incEdges := by
      intro p hp
      rw [Finset.mem_sdiff] at hp
      have hnot : ¬ ((blueGraphDeg A χ d p.1 : ℝ) ≤ 500 * betaStar ^ d ∧
          (blueGraphDeg A χ d p.2 : ℝ) ≤ 500 * betaStar ^ d) := by
        intro hboth
        exact hp.2 (Finset.mem_filter.mpr ⟨hp.1, hboth⟩)
      rw [not_and_or] at hnot
      rcases hnot with h1 | h2
      · refine Finset.mem_biUnion.mpr ⟨p.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_le.mp h1⟩,
          Finset.mem_filter.mpr ⟨hp.1, Or.inl rfl⟩⟩
      · refine Finset.mem_biUnion.mpr ⟨p.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_le.mp h2⟩,
          Finset.mem_filter.mpr ⟨hp.1, Or.inr rfl⟩⟩
    have hinc_card : ∀ v : Fin n, (incEdges v).card ≤ blueGraphDeg A χ d v := by
      intro v
      let f : Fin n × Fin n → Fin n := fun p => if p.1 = v then p.2 else p.1
      have hinj : Set.InjOn f (incEdges v : Set (Fin n × Fin n)) := by
        intro p₁ hp₁ p₂ hp₂ hf
        have hp₁' := Finset.mem_filter.mp hp₁
        have hp₂' := Finset.mem_filter.mp hp₂
        have hlt₁ : p₁.1 < p₁.2 := (Finset.mem_filter.mp hp₁'.1).2.1
        have hlt₂ : p₂.1 < p₂.2 := (Finset.mem_filter.mp hp₂'.1).2.1
        dsimp [f] at hf
        rcases hp₁'.2 with h1a | h1b <;> rcases hp₂'.2 with h2a | h2b
        · rw [if_pos h1a, if_pos h2a] at hf; exact Prod.ext (h1a.trans h2a.symm) hf
        · rw [if_pos h1a, if_neg (by omega)] at hf; omega
        · rw [if_neg (by omega), if_pos h2a] at hf; omega
        · rw [if_neg (by omega), if_neg (by omega)] at hf
          exact Prod.ext hf (h1b.trans h2b.symm)
      have himg : (incEdges v).image f ⊆ Finset.univ.filter (fun y =>
          (v < y ∧ (v, y) ∈ blueGraphEdges A χ d) ∨
          (y < v ∧ (y, v) ∈ blueGraphEdges A χ d)) := by
        intro y hy
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hy
        have hp' := Finset.mem_filter.mp hp
        have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp'.1).2.1
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, f]
        rcases hp'.2 with h1 | h2
        · rw [if_pos h1]; left; subst h1; exact ⟨hlt, hp'.1⟩
        · rw [if_neg (by omega)]; right; subst h2; exact ⟨hlt, hp'.1⟩
      calc (incEdges v).card = ((incEdges v).image f).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ blueGraphDeg A χ d v := Finset.card_le_card himg
    have hremoved :
        ((blueGraphEdges A χ d \ prunedBlueEdges A χ d).card : ℝ) * (500 * betaStar ^ d) ≤
          blueGraphQ A χ d := by
      have h1 : (blueGraphEdges A χ d \ prunedBlueEdges A χ d).card ≤
          ∑ v ∈ highV, blueGraphDeg A χ d v :=
        calc _ ≤ (highV.biUnion incEdges).card := Finset.card_le_card hdiff_sub
          _ ≤ ∑ v ∈ highV, (incEdges v).card := Finset.card_biUnion_le
          _ ≤ ∑ v ∈ highV, blueGraphDeg A χ d v := Finset.sum_le_sum (fun v _ => hinc_card v)
      have h1' : ((blueGraphEdges A χ d \ prunedBlueEdges A χ d).card : ℝ) ≤
          ∑ v ∈ highV, (blueGraphDeg A χ d v : ℝ) := by exact_mod_cast h1
      calc ((blueGraphEdges A χ d \ prunedBlueEdges A χ d).card : ℝ) * (500 * betaStar ^ d)
          ≤ (∑ v ∈ highV, (blueGraphDeg A χ d v : ℝ)) * (500 * betaStar ^ d) :=
            mul_le_mul_of_nonneg_right h1' (by positivity)
        _ = ∑ v ∈ highV, (blueGraphDeg A χ d v : ℝ) * (500 * betaStar ^ d) := Finset.sum_mul _ _ _
        _ ≤ ∑ v ∈ highV, ((blueGraphDeg A χ d v : ℝ) ^ 2) := by
            apply Finset.sum_le_sum
            intro v hv
            have hgt : 500 * betaStar ^ d < (blueGraphDeg A χ d v : ℝ) :=
              (Finset.mem_filter.mp hv).2
            nlinarith
        _ ≤ ∑ v : Fin n, ((blueGraphDeg A χ d v : ℝ) ^ 2) :=
            Finset.sum_le_univ_sum_of_nonneg (fun v => sq_nonneg _)
    have hrem_bound :
        ((blueGraphEdges A χ d \ prunedBlueEdges A χ d).card : ℝ) ≤
          (4 / 250 : ℝ) * (n : ℝ) * betaStar ^ d := by
      have h2 : ((blueGraphEdges A χ d \ prunedBlueEdges A χ d).card : ℝ) * (500 * betaStar ^ d) ≤
          8 * (n : ℝ) * (betaStar ^ d) ^ 2 := by
        have hpow : betaStar ^ (2 * d) = (betaStar ^ d) ^ 2 := by rw [mul_comm, pow_mul]
        have hQ' : blueGraphQ A χ d ≤ 8 * (n : ℝ) * (betaStar ^ d) ^ 2 := by rwa [← hpow]
        linarith [hremoved, hQ']
      have h3 : ((blueGraphEdges A χ d \ prunedBlueEdges A χ d).card : ℝ) * (500 * betaStar ^ d) ≤
          ((4 / 250 : ℝ) * (n : ℝ) * betaStar ^ d) * (500 * betaStar ^ d) := by
        linarith
      exact le_of_mul_le_mul_right h3 (by positivity)
    have hcard_eq : (prunedBlueEdges A χ d).card +
        (blueGraphEdges A χ d \ prunedBlueEdges A χ d).card = (blueGraphEdges A χ d).card := by
      have hsub_pruned : prunedBlueEdges A χ d ⊆ blueGraphEdges A χ d := Finset.filter_subset _ _
      have hdisj : Disjoint (prunedBlueEdges A χ d) (blueGraphEdges A χ d \ prunedBlueEdges A χ d) :=
        Finset.disjoint_sdiff
      rw [← Finset.card_union_of_disjoint hdisj, Finset.union_sdiff_of_subset hsub_pruned]
    have hcard_eq' : ((prunedBlueEdges A χ d).card : ℝ) +
        ((blueGraphEdges A χ d \ prunedBlueEdges A χ d).card : ℝ) =
        ((blueGraphEdges A χ d).card : ℝ) := by exact_mod_cast hcard_eq
    have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) * betaStar ^ d := by positivity
    linarith
  ·
    intro v
    by_cases hv : (blueGraphDeg A χ d v : ℝ) ≤ 500 * betaStar ^ d
    · exact le_trans (by exact_mod_cast hdeg_le v) hv
    · have hzero : prunedBlueDeg A χ d v = 0 := by
        rw [prunedBlueDeg, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro y _ hmem
        rcases hmem with ⟨_, hp⟩ | ⟨_, hp⟩
        · exact hv (Finset.mem_filter.mp hp).2.1
        · exact hv (Finset.mem_filter.mp hp).2.2
      rw [hzero, Nat.cast_zero]
      positivity
  ·
    calc ∑ v : Fin n, ((prunedBlueDeg A χ d v : ℝ) ^ 2)
        ≤ ∑ v : Fin n, ((blueGraphDeg A χ d v : ℝ) ^ 2) := by
          apply Finset.sum_le_sum
          intro v _
          have hle : (prunedBlueDeg A χ d v : ℝ) ≤ (blueGraphDeg A χ d v : ℝ) := by
            exact_mod_cast hdeg_le v
          nlinarith
      _ ≤ 8 * (n : ℝ) * betaStar ^ (2 * d) := hQ
  ·
    intro p hp
    have hp_edge : p ∈ blueGraphEdges A χ d := (Finset.mem_filter.mp hp).1
    obtain ⟨_, u₀, hu₀⟩ := (Finset.mem_filter.mp hp_edge).2
    let W : Finset (Fin d → Bool) :=
      Finset.univ.filter (fun w => isSimpleBlueMerge A χ p.1 p.2 (List.ofFn w))
    have hWne : W.Nonempty := ⟨u₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu₀⟩⟩
    let L : Finset (List Bool) := W.image List.ofFn
    have hLne : L.Nonempty := hWne.image _
    obtain ⟨u, huW, hu_eq⟩ := Finset.mem_image.mp (Finset.min'_mem L hLne)
    refine ⟨u, ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨hp, (Finset.mem_filter.mp huW).2, ?_⟩
      intro w hw
      have hwL : List.ofFn w ∈ L :=
        Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩, rfl⟩
      rw [wordLexLe, hu_eq]
      exact Finset.min'_le L _ hwL
    · intro w hw
      have hw' := (Finset.mem_filter.mp hw).2
      have h1 : List.ofFn u ≤ List.ofFn w := by
        rw [hu_eq]
        exact Finset.min'_le L _
          (Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw'.1⟩, rfl⟩)
      have h2 : List.ofFn w ≤ List.ofFn u := hw'.2 u (Finset.mem_filter.mp huW).2
      exact List.ofFn_injective (le_antisymm h2 h1)
  ·
    intro u
    have hsub : minLexCell A χ u ⊆ blueMergePairsForWord A χ (List.ofFn u) := by
      intro p hp
      have hp' := Finset.mem_filter.mp hp
      have hp_edge := (Finset.mem_filter.mp hp'.1).1
      have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp_edge).2.1
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hp'.2.1⟩
    exact le_trans (by exact_mod_cast Finset.card_le_card hsub) (hU u)
end SzykulaAvgReset

/- 控制短词的原像大小。后续估计只会调用两个指定长度尺度上的界。 -/
namespace SzykulaAvgReset
open Finset BigOperators
open law_cases law_cases.FinProb.supportBounds law_cases.FinProb.modelSupport
open law_cases.FinProb.entropy_budget resetScale rates depths times windows epochs scaleBounds
open wordFailure colorBounds firstImage pairFailure
open safeWalks mergeGraphs
lemma preimageProfiles :
    let rec updateSlot {n : ℕ} (A : (Bool → Fin n → Fin n)) (c : Bool) (v w : Fin n) : (Bool → Fin n → Fin n) :=
      fun c' v' => if c' = c ∧ v' = v then w else A c' v'
    let rec trajProfile {n q : ℕ} (u : List Bool) (x : Fin q → Fin n) (A : (Bool → Fin n → Fin n)) :
        Fin q → Fin (u.length + 1) → Fin n :=
      fun i t => applyWord A (u.take t.1) (x i)
    let rec trajVertices {n q : ℕ} {u : List Bool} (z : Fin n)
        (τ : Fin q → Fin (u.length + 1) → Fin n) : Finset (Fin n) :=
      insert z (Finset.univ.biUnion (fun i : Fin q => Finset.univ.image (fun t : Fin (u.length + 1) => τ i t)))
    let rec nonemptyWordsLe (D : ℕ) : Finset (List Bool) :=
      (Finset.Icc 1 D).biUnion (fun len => (Finset.univ : Finset (Fin len → Bool)).image List.ofFn)
    ∀ (n q D : ℕ) (x : Fin q → Fin n) (A : Bool → Fin n → Fin n) (c : Bool) (v w z : Fin n),
    let F := fun u => u ∈ nonemptyWordsLe D → (trajVertices z (trajProfile u x (updateSlot A c v w))).card ≤ 1 + q * (u.length + 1)
    (∀ x, F x) ↔ ¬ ∃ x, ¬ F x := by
  intro n q D x A c v w z F
  simp only [not_exists, not_not]
namespace preimageProfiles
end preimageProfiles
open preimageProfiles
private lemma applyWord_take_succ_pre {n : ℕ} (A : (Bool → Fin n → Fin n)) (u : List Bool)
    (t : ℕ) (ht : t < u.length) (x : Fin n) :
    applyWord A (u.take (t + 1)) x = A (u[t]) (applyWord A (u.take t) x) := by
  have htake : u.take (t + 1) = u.take t ++ [u[t]] := by
    rw [List.take_add_one, List.getElem?_eq_getElem ht, Option.toList_some]
  rw [htake, applyWord_append, applyWord_cons, applyWord_nil]
private lemma applyWord_take_updateSlot {n : ℕ} (A : (Bool → Fin n → Fin n)) (u : List Bool)
    (c : Bool) (v w x : Fin n) (t : ℕ) (ht : t ≤ u.length)
    (havoid : ∀ (j : ℕ) (hj : j < t),
      u[j]'(lt_of_lt_of_le hj ht) ≠ c ∨ applyWord A (u.take j) x ≠ v) :
    applyWord (updateSlot A c v w) (u.take t) x = applyWord A (u.take t) x := by
  induction t with
  | zero => simp
  | succ t ih =>
    have ht' : t < u.length := Nat.lt_of_succ_le ht
    have hprev : applyWord (updateSlot A c v w) (u.take t) x = applyWord A (u.take t) x :=
      ih (Nat.le_of_lt ht') (fun j hj => havoid j (Nat.lt_succ_of_lt hj))
    rw [applyWord_take_succ_pre _ u t ht', applyWord_take_succ_pre _ u t ht', hprev]
    unfold updateSlot
    have hne := havoid t (Nat.lt_succ_self t)
    split_ifs with h
    · exfalso; rcases hne with h1 | h2
      · exact h1 h.1
      · exact h2 h.2
    · rfl
private lemma first_hit_of_not_mem {n : ℕ} (A : (Bool → Fin n → Fin n)) (u : List Bool)
    (V : Finset (Fin n)) (y : Fin n) (hy : y ∉ V) (hz : applyWord A u y ∈ V) :
    ∃ (t : Fin u.length),
      (∀ j ≤ t.1, applyWord A (u.take j) y ∉ V) ∧
      applyWord A (u.take (t.1 + 1)) y ∈ V := by
  classical
  have hex : ∃ k : ℕ, k ≤ u.length ∧ applyWord A (u.take k) y ∈ V :=
    ⟨u.length, le_rfl, by simpa using hz⟩
  let m := Nat.find hex
  have hm : m ≤ u.length ∧ applyWord A (u.take m) y ∈ V := Nat.find_spec hex
  have hm_pos : 0 < m := by
    by_contra h0
    have hm0 : m = 0 := Nat.eq_zero_of_not_pos h0
    rw [hm0] at hm
    simp at hm
    exact hy hm
  refine ⟨⟨m - 1, by omega⟩, ?_, ?_⟩
  · intro j hj hmem
    have hlt : j < m := by dsimp at hj; omega
    exact Nat.find_min hex hlt ⟨le_trans (le_of_lt hlt) hm.1, hmem⟩
  · have : m - 1 + 1 = m := by omega
    rw [this]
    exact hm.2
private lemma card_trajVertices_le {n q : ℕ} {u : List Bool} (z : Fin n)
    (τ : Fin q → Fin (u.length + 1) → Fin n)
    (hend : ∀ i : Fin q, τ i ⟨u.length, Nat.lt_succ_self _⟩ = z) :
    (trajVertices z τ).card ≤ 1 + q * u.length := by
  classical
  have hsub : trajVertices z τ ⊆
      insert z (Finset.univ.biUnion (fun i : Fin q =>
        Finset.univ.image (fun t : Fin u.length => τ i ⟨t.1, Nat.lt_succ_of_lt t.2⟩))) := by
    intro v hv
    simp only [trajVertices, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ,
      Finset.mem_image, true_and] at hv ⊢
    rcases hv with rfl | ⟨i, t, rfl⟩
    · left; rfl
    · by_cases ht : t.1 < u.length
      · right; exact ⟨i, ⟨t.1, ht⟩, rfl⟩
      · have hteq : t = ⟨u.length, Nat.lt_succ_self _⟩ := by
          ext; dsimp; omega
        left; rw [hteq, hend i]
  calc (trajVertices z τ).card
      ≤ (insert z (Finset.univ.biUnion (fun i : Fin q =>
          Finset.univ.image (fun t : Fin u.length => τ i ⟨t.1, Nat.lt_succ_of_lt t.2⟩)))).card :=
        Finset.card_le_card hsub
    _ ≤ 1 + (Finset.univ.biUnion (fun i : Fin q =>
          Finset.univ.image (fun t : Fin u.length => τ i ⟨t.1, Nat.lt_succ_of_lt t.2⟩))).card := by
        have := Finset.card_insert_le z (Finset.univ.biUnion (fun i : Fin q =>
          Finset.univ.image (fun t : Fin u.length => τ i ⟨t.1, Nat.lt_succ_of_lt t.2⟩)))
        omega
    _ ≤ 1 + ∑ i : Fin q, (Finset.univ.image (fun t : Fin u.length => τ i ⟨t.1, Nat.lt_succ_of_lt t.2⟩)).card := by
        gcongr; exact Finset.card_biUnion_le
    _ ≤ 1 + ∑ _i : Fin q, u.length := by
        gcongr with i _
        exact le_trans Finset.card_image_le (by simp)
    _ = 1 + q * u.length := by simp
private lemma sum_preimage_on_fiber_le {n q : ℕ} [NeZero n] (u : List Bool) (z : Fin n)
    (x : Fin q → Fin n) (τ : Fin q → Fin (u.length + 1) → Fin n) :
    let F := Finset.univ.filter (fun A : (Bool → Fin n → Fin n) => trajProfile u x A = τ)
    let V := trajVertices z τ
    ∑ A ∈ F, (preimageSet A u z).card ≤ (u.length + 1) * V.card * F.card := by
  classical
  intro F V
  have hswap : ∑ A ∈ F, (preimageSet A u z).card =
      ∑ y : Fin n, (F.filter (fun A => applyWord A u y = z)).card := by
    simp only [preimageSet, Finset.card_filter]
    rw [Finset.sum_comm]
  rw [hswap]
  have hsplit : ∑ y : Fin n, (F.filter (fun A => applyWord A u y = z)).card =
      (∑ y ∈ V, (F.filter (fun A => applyWord A u y = z)).card) +
      (∑ y ∈ Finset.univ \ V, (F.filter (fun A => applyWord A u y = z)).card) := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff)]
    congr 1
    ext y; simp
  rw [hsplit]
  have hInV : ∑ y ∈ V, (F.filter (fun A => applyWord A u y = z)).card ≤ V.card * F.card := by
    calc ∑ y ∈ V, (F.filter (fun A => applyWord A u y = z)).card
        ≤ ∑ _y ∈ V, F.card := Finset.sum_le_sum (fun y _ => Finset.card_filter_le _ _)
      _ = V.card * F.card := by simp
  have hOutV_each : ∀ y ∈ Finset.univ \ V,
      (F.filter (fun A => applyWord A u y = z)).card * n ≤ u.length * V.card * F.card := by
    intro y hy
    have hyV : y ∉ V := (Finset.mem_sdiff.mp hy).2
    let Et : Fin u.length → Finset ((Bool → Fin n → Fin n)) := fun t =>
      F.filter (fun A =>
        (∀ j ≤ t.1, applyWord A (u.take j) y ∉ V) ∧
        applyWord A (u.take (t.1 + 1)) y ∈ V)
    have hcov : F.filter (fun A => applyWord A u y = z) ⊆ Finset.univ.biUnion Et := by
      intro A hA
      simp only [Finset.mem_filter] at hA
      have hzV : applyWord A u y ∈ V := by
        rw [hA.2]; exact Finset.mem_insert_self z _
      obtain ⟨t, ht1, ht2⟩ := first_hit_of_not_mem A u V y hyV hzV
      exact Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ t, Finset.mem_filter.mpr ⟨hA.1, ht1, ht2⟩⟩
    have hstep : ∀ t : Fin u.length, (Et t).card * n ≤ V.card * F.card := by
      intro t
      let φ : (Bool → Fin n → Fin n) × Fin n → (Bool → Fin n → Fin n) × Fin n := fun p =>
        let v := applyWord p.1 (u.take t.1) y
        (updateSlot p.1 (u[t.1]) v p.2, p.1 (u[t.1]) v)
      have hmaps : ∀ p ∈ Et t ×ˢ (Finset.univ : Finset (Fin n)), φ p ∈ F ×ˢ V := by
        intro p hp
        rcases Finset.mem_product.mp hp with ⟨hA, _⟩
        simp only [Et, Finset.mem_filter] at hA
        rcases hA with ⟨hAF, hnotV, hhitV⟩
        have hAF' : trajProfile u x p.1 = τ := (Finset.mem_filter.mp hAF).2
        let v := applyWord p.1 (u.take t.1) y
        have hvV : v ∉ V := hnotV t.1 le_rfl
        have hupdF : updateSlot p.1 (u[t.1]) v p.2 ∈ F := by
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          funext i s
          change applyWord (updateSlot p.1 (u[t.1]) v p.2) (u.take s.1) (x i) = τ i s
          have htr := applyWord_take_updateSlot p.1 u (u[t.1]) v p.2 (x i) s.1 (Nat.le_of_lt_succ s.2)
            (fun j hj => by
              right
              intro heq
              apply hvV
              rw [← heq]
              have hτ : applyWord p.1 (u.take j) (x i) = τ i ⟨j, by omega⟩ := by
                have := congr_fun (congr_fun hAF' i) ⟨j, by omega⟩
                exact this
              rw [hτ]
              exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
                ⟨i, Finset.mem_univ _, Finset.mem_image.mpr ⟨⟨j, by omega⟩, Finset.mem_univ _, rfl⟩⟩))
          rw [htr]
          exact congr_fun (congr_fun hAF' i) s
        have hhitV' : p.1 (u[t.1]) v ∈ V := by
          rwa [← applyWord_take_succ_pre p.1 u t.1 t.2 y]
        exact Finset.mem_product.mpr ⟨hupdF, hhitV'⟩
      have hinj : Set.InjOn φ (Et t ×ˢ (Finset.univ : Finset (Fin n)) : Finset ((Bool → Fin n → Fin n) × Fin n)) := by
        intro p₁ hp₁ p₂ hp₂ hφ
        rcases Finset.mem_product.mp hp₁ with ⟨hA₁, _⟩
        rcases Finset.mem_product.mp hp₂ with ⟨hA₂, _⟩
        simp only [Et, Finset.mem_filter] at hA₁ hA₂
        have hB : updateSlot p₁.1 (u[t.1]) (applyWord p₁.1 (u.take t.1) y) p₁.2 =
                  updateSlot p₂.1 (u[t.1]) (applyWord p₂.1 (u.take t.1) y) p₂.2 :=
          congr_arg Prod.fst hφ
        have hval : p₁.1 (u[t.1]) (applyWord p₁.1 (u.take t.1) y) =
                    p₂.1 (u[t.1]) (applyWord p₂.1 (u.take t.1) y) :=
          congr_arg Prod.snd hφ
        have havoid₁ : ∀ (j : ℕ) (hj : j < t.1),
            u[j]'(lt_trans hj t.2) ≠ u[t.1] ∨
            applyWord p₁.1 (u.take j) y ≠ applyWord p₁.1 (u.take t.1) y := by
          intro j hj
          by_contra hcon
          push Not at hcon
          have hhit : applyWord p₁.1 (u.take (j + 1)) y ∈ V := by
            rw [applyWord_take_succ_pre p₁.1 u j (lt_trans hj t.2) y, hcon.1, hcon.2,
                ← applyWord_take_succ_pre p₁.1 u t.1 t.2 y]
            exact hA₁.2.2
          exact hA₁.2.1 (j + 1) (Nat.succ_le_of_lt hj) hhit
        have havoid₂ : ∀ (j : ℕ) (hj : j < t.1),
            u[j]'(lt_trans hj t.2) ≠ u[t.1] ∨
            applyWord p₂.1 (u.take j) y ≠ applyWord p₂.1 (u.take t.1) y := by
          intro j hj
          by_contra hcon
          push Not at hcon
          have hhit : applyWord p₂.1 (u.take (j + 1)) y ∈ V := by
            rw [applyWord_take_succ_pre p₂.1 u j (lt_trans hj t.2) y, hcon.1, hcon.2,
                ← applyWord_take_succ_pre p₂.1 u t.1 t.2 y]
            exact hA₂.2.2
          exact hA₂.2.1 (j + 1) (Nat.succ_le_of_lt hj) hhit
        have hv1 : applyWord (updateSlot p₁.1 (u[t.1]) (applyWord p₁.1 (u.take t.1) y) p₁.2) (u.take t.1) y =
                   applyWord p₁.1 (u.take t.1) y :=
          applyWord_take_updateSlot p₁.1 u (u[t.1]) (applyWord p₁.1 (u.take t.1) y) p₁.2 y t.1
            (le_of_lt t.2) havoid₁
        have hv2 : applyWord (updateSlot p₂.1 (u[t.1]) (applyWord p₂.1 (u.take t.1) y) p₂.2) (u.take t.1) y =
                   applyWord p₂.1 (u.take t.1) y :=
          applyWord_take_updateSlot p₂.1 u (u[t.1]) (applyWord p₂.1 (u.take t.1) y) p₂.2 y t.1
            (le_of_lt t.2) havoid₂
        have hv_eq : applyWord p₁.1 (u.take t.1) y = applyWord p₂.1 (u.take t.1) y := by
          rw [← hv1, hB, hv2]
        have hp2 : p₁.2 = p₂.2 := by
          have := congr_fun (congr_fun hB (u[t.1])) (applyWord p₁.1 (u.take t.1) y)
          simpa [updateSlot, hv_eq] using this
        have hp1 : p₁.1 = p₂.1 := by
          funext c' v'
          by_cases hcv : c' = u[t.1] ∧ v' = applyWord p₁.1 (u.take t.1) y
          · rw [hcv.1, hcv.2, hval, hv_eq]
          · have := congr_fun (congr_fun hB c') v'
            simp only [updateSlot, hv_eq] at this
            rw [hv_eq] at hcv
            simpa [hcv] using this
        exact Prod.ext hp1 hp2
      have hcard := Finset.card_le_card_of_injOn φ hmaps hinj
      simp only [Finset.card_product, Finset.card_univ, Fintype.card_fin] at hcard
      linarith
    calc (F.filter (fun A => applyWord A u y = z)).card * n
        ≤ (Finset.univ.biUnion Et).card * n :=
          Nat.mul_le_mul_right n (Finset.card_le_card hcov)
      _ ≤ (∑ t : Fin u.length, (Et t).card) * n :=
          Nat.mul_le_mul_right n Finset.card_biUnion_le
      _ = ∑ t : Fin u.length, (Et t).card * n := Finset.sum_mul _ _ _
      _ ≤ ∑ _t : Fin u.length, V.card * F.card := Finset.sum_le_sum (fun t _ => hstep t)
      _ = u.length * V.card * F.card := by simp [mul_assoc]
  have hOutV : ∑ y ∈ Finset.univ \ V, (F.filter (fun A => applyWord A u y = z)).card ≤
      u.length * V.card * F.card := by
    have hn_pos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
    have hmul : (∑ y ∈ Finset.univ \ V, (F.filter (fun A => applyWord A u y = z)).card) * n ≤
        (u.length * V.card * F.card) * n := by
      calc (∑ y ∈ Finset.univ \ V, (F.filter (fun A => applyWord A u y = z)).card) * n
          = ∑ y ∈ Finset.univ \ V, (F.filter (fun A => applyWord A u y = z)).card * n :=
            Finset.sum_mul _ _ _
        _ ≤ ∑ _y ∈ Finset.univ \ V, u.length * V.card * F.card :=
            Finset.sum_le_sum hOutV_each
        _ = (Finset.univ \ V).card * (u.length * V.card * F.card) := by simp
        _ ≤ n * (u.length * V.card * F.card) := by
            gcongr
            calc (Finset.univ \ V).card ≤ (Finset.univ : Finset (Fin n)).card :=
                  Finset.card_le_card Finset.sdiff_subset
              _ = n := by simp
        _ = (u.length * V.card * F.card) * n := mul_comm _ _
    exact Nat.le_of_mul_le_mul_right hmul hn_pos
  have : V.card * F.card + u.length * V.card * F.card = (u.length + 1) * V.card * F.card := by
    ring
  omega
private lemma sum_preimage_pow_le (n : ℕ) [NeZero n] (u : List Bool) (z : Fin n) (q : ℕ) :
    ∑ A : (Bool → Fin n → Fin n), (preimageSet A u z).card ^ q ≤
      q.factorial * (u.length + 1) ^ (2 * q) * Fintype.card ((Bool → Fin n → Fin n)) := by
  classical
  induction q with
  | zero =>
    simp
  | succ q ih =>
    have hpow : ∀ A : (Bool → Fin n → Fin n), (preimageSet A u z).card ^ (q + 1) =
        ∑ x : Fin q → Fin n,
          if ∀ i : Fin q, applyWord A u (x i) = z then (preimageSet A u z).card else 0 := by
      intro A
      rw [pow_succ']
      have hcard : (preimageSet A u z).card ^ q =
          (Finset.univ.filter (fun x : Fin q → Fin n => ∀ i : Fin q, applyWord A u (x i) = z)).card := by
        have hpi : Finset.univ.filter (fun x : Fin q → Fin n => ∀ i : Fin q, applyWord A u (x i) = z) =
            Fintype.piFinset (fun _ : Fin q => preimageSet A u z) := by
          ext x
          simp [Fintype.mem_piFinset, preimageSet]
        rw [hpi, Fintype.card_piFinset]
        simp
      rw [hcard, Finset.card_filter, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      split_ifs <;> ring
    have hstep_x : ∀ x : Fin q → Fin n,
        ∑ A : (Bool → Fin n → Fin n), (if ∀ i : Fin q, applyWord A u (x i) = z then (preimageSet A u z).card else 0) ≤
        (q + 1) * (u.length + 1) ^ 2 *
          (Finset.univ.filter (fun A : (Bool → Fin n → Fin n) => ∀ i : Fin q, applyWord A u (x i) = z)).card := by
      intro x
      let Sx := Finset.univ.filter (fun A : (Bool → Fin n → Fin n) => ∀ i : Fin q, applyWord A u (x i) = z)
      have hlhs : ∑ A : (Bool → Fin n → Fin n), (if ∀ i : Fin q, applyWord A u (x i) = z then (preimageSet A u z).card else 0) =
          ∑ A ∈ Sx, (preimageSet A u z).card := by
        rw [← Finset.sum_filter]
      rw [hlhs]
      let Tgood := Finset.univ.filter (fun τ : Fin q → Fin (u.length + 1) → Fin n =>
        ∀ i : Fin q, τ i ⟨u.length, Nat.lt_succ_self _⟩ = z)
      have hpart : ∑ A ∈ Sx, (preimageSet A u z).card =
          ∑ τ ∈ Tgood, ∑ A ∈ Finset.univ.filter (fun A => trajProfile u x A = τ),
            (preimageSet A u z).card := by
        rw [← Finset.sum_fiberwise_of_maps_to (s := Sx) (t := Tgood) (g := trajProfile u x)
          (f := fun A => (preimageSet A u z).card) (by
            intro A hA
            simp only [Sx, Tgood, Finset.mem_filter, Finset.mem_univ, true_and] at hA ⊢
            intro i
            simpa [trajProfile] using hA i)]
        refine Finset.sum_congr rfl (fun τ hτ => ?_)
        congr 1
        ext A
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sx, Tgood] at hτ ⊢
        constructor
        · rintro ⟨_, h⟩; exact h
        · intro h
          refine ⟨fun i => ?_, h⟩
          have := congr_fun (congr_fun h i) ⟨u.length, Nat.lt_succ_self _⟩
          simpa [trajProfile] using this.trans (hτ i)
      have hpart_card : Sx.card =
          ∑ τ ∈ Tgood, (Finset.univ.filter (fun A : (Bool → Fin n → Fin n) => trajProfile u x A = τ)).card := by
        have := Finset.sum_fiberwise_of_maps_to (s := Sx) (t := Tgood) (g := trajProfile u x)
          (f := fun _ => (1 : ℕ)) (by
            intro A hA
            simp only [Sx, Tgood, Finset.mem_filter, Finset.mem_univ, true_and] at hA ⊢
            intro i; simpa [trajProfile] using hA i)
        simp only [Finset.sum_const, smul_eq_mul, mul_one] at this
        rw [← this]
        refine Finset.sum_congr rfl (fun τ hτ => ?_)
        congr 1
        ext A
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sx, Tgood] at hτ ⊢
        constructor
        · rintro ⟨_, h⟩; exact h
        · intro h
          refine ⟨fun i => ?_, h⟩
          have := congr_fun (congr_fun h i) ⟨u.length, Nat.lt_succ_self _⟩
          simpa [trajProfile] using this.trans (hτ i)
      rw [hpart, hpart_card, Finset.mul_sum]
      refine Finset.sum_le_sum (fun τ hτ => ?_)
      have hend : ∀ i : Fin q, τ i ⟨u.length, Nat.lt_succ_self _⟩ = z :=
        (Finset.mem_filter.mp hτ).2
      have hV : (trajVertices z τ).card ≤ (q + 1) * (u.length + 1) := by
        have h1 := card_trajVertices_le z τ hend
        nlinarith
      calc ∑ A ∈ Finset.univ.filter (fun A => trajProfile u x A = τ), (preimageSet A u z).card
          ≤ (u.length + 1) * (trajVertices z τ).card *
              (Finset.univ.filter (fun A => trajProfile u x A = τ)).card :=
            sum_preimage_on_fiber_le u z x τ
        _ ≤ (u.length + 1) * ((q + 1) * (u.length + 1)) *
              (Finset.univ.filter (fun A => trajProfile u x A = τ)).card := by gcongr
        _ = (q + 1) * (u.length + 1) ^ 2 *
              (Finset.univ.filter (fun A => trajProfile u x A = τ)).card := by ring
    have hsum_q : ∑ x : Fin q → Fin n,
        (Finset.univ.filter (fun A : (Bool → Fin n → Fin n) => ∀ i : Fin q, applyWord A u (x i) = z)).card =
        ∑ A : (Bool → Fin n → Fin n), (preimageSet A u z).card ^ q := by
      simp_rw [Finset.card_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun A _ => ?_)
      rw [← Finset.card_filter]
      have hpi : Finset.univ.filter (fun x : Fin q → Fin n => ∀ i : Fin q, applyWord A u (x i) = z) =
          Fintype.piFinset (fun _ : Fin q => preimageSet A u z) := by
        ext x; simp [Fintype.mem_piFinset, preimageSet]
      rw [hpi, Fintype.card_piFinset]
      simp
    calc ∑ A : (Bool → Fin n → Fin n), (preimageSet A u z).card ^ (q + 1)
        = ∑ A : (Bool → Fin n → Fin n), ∑ x : Fin q → Fin n,
            if ∀ i : Fin q, applyWord A u (x i) = z then (preimageSet A u z).card else 0 :=
          Finset.sum_congr rfl (fun A _ => hpow A)
      _ = ∑ x : Fin q → Fin n, ∑ A : (Bool → Fin n → Fin n),
            if ∀ i : Fin q, applyWord A u (x i) = z then (preimageSet A u z).card else 0 :=
          Finset.sum_comm
      _ ≤ ∑ x : Fin q → Fin n, (q + 1) * (u.length + 1) ^ 2 *
            (Finset.univ.filter (fun A : (Bool → Fin n → Fin n) => ∀ i : Fin q, applyWord A u (x i) = z)).card :=
          Finset.sum_le_sum (fun x _ => hstep_x x)
      _ = (q + 1) * (u.length + 1) ^ 2 *
            ∑ x : Fin q → Fin n,
              (Finset.univ.filter (fun A : (Bool → Fin n → Fin n) => ∀ i : Fin q, applyWord A u (x i) = z)).card := by
          rw [← Finset.mul_sum]
      _ = (q + 1) * (u.length + 1) ^ 2 * ∑ A : (Bool → Fin n → Fin n), (preimageSet A u z).card ^ q := by
          rw [hsum_q]
      _ ≤ (q + 1) * (u.length + 1) ^ 2 *
            (q.factorial * (u.length + 1) ^ (2 * q) * Fintype.card ((Bool → Fin n → Fin n))) := by
          gcongr
      _ = (q + 1).factorial * (u.length + 1) ^ (2 * (q + 1)) * Fintype.card ((Bool → Fin n → Fin n)) := by
          rw [Nat.factorial_succ, show 2 * (q + 1) = 2 * q + 2 by omega, pow_add]
          ring
theorem preimage_moment_bound (n : ℕ) [NeZero n] (u : List Bool) (z : Fin n) (q : ℕ) :
    mean (dfaProb n) (fun A => ((preimageSet A u z).card : ℝ) ^ q) ≤
      (q.factorial : ℝ) * ((u.length + 1 : ℝ) ^ (2 * q)) := by
  have hcard_pos : (0 : ℝ) < (Fintype.card ((Bool → Fin n → Fin n)) : ℝ) := by
    exact Nat.cast_pos.mpr Fintype.card_pos
  have hsum : ∑ A : (Bool → Fin n → Fin n), ((preimageSet A u z).card : ℝ) ^ q ≤
      (q.factorial : ℝ) * ((u.length + 1 : ℝ) ^ (2 * q)) * (Fintype.card ((Bool → Fin n → Fin n)) : ℝ) := by
    have hnat := sum_preimage_pow_le n u z q
    exact_mod_cast hnat
  show ∑ A : (Bool → Fin n → Fin n), (Fintype.card ((Bool → Fin n → Fin n)) : ℝ)⁻¹ * ((preimageSet A u z).card : ℝ) ^ q ≤ _
  rw [← Finset.mul_sum]
  rw [inv_mul_le_iff₀ hcard_pos]
  linarith
theorem preimage_exp_tail (n : ℕ) [NeZero n] (u : List Bool) (z : Fin n) {T : ℝ} (hT : 0 < T) :
    mass (dfaProb n) (fun A => T ≤ ((preimageSet A u z).card : ℝ)) ≤
      2 * Real.exp (-T / (2 * ((u.length + 1 : ℝ) ^ 2))) := by
  set lam : ℝ := 1 / (2 * ((u.length + 1 : ℝ) ^ 2))
  have hlam_pos : 0 < lam := by positivity
  have hmgf : mean (dfaProb n) (fun A => Real.exp (lam * ((preimageSet A u z).card : ℝ))) ≤ 2 := by
    have hexp_eq : ∀ A : (Bool → Fin n → Fin n),
        Real.exp (lam * ((preimageSet A u z).card : ℝ)) =
          ∑' q : ℕ, (lam * ((preimageSet A u z).card : ℝ)) ^ q / (q.factorial : ℝ) := fun A => by
      rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    have hsumm : ∀ A : (Bool → Fin n → Fin n),
        Summable (fun q : ℕ => (dfaProb n).val A *
          ((lam * ((preimageSet A u z).card : ℝ)) ^ q / (q.factorial : ℝ))) := fun A =>
      (Real.summable_pow_div_factorial _).mul_left _
    have hLHS : mean (dfaProb n) (fun A => Real.exp (lam * ((preimageSet A u z).card : ℝ))) =
        ∑' q : ℕ, (lam ^ q / (q.factorial : ℝ)) *
          mean (dfaProb n) (fun A => ((preimageSet A u z).card : ℝ) ^ q) := by
      unfold mean
      simp_rw [hexp_eq, ← tsum_mul_left]
      rw [← Summable.tsum_finsetSum (fun A _ => hsumm A)]
      congr 1
      ext q
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun A _ => ?_)
      rw [mul_pow]
      ring
    rw [hLHS]
    have hbound : ∀ q : ℕ,
        (lam ^ q / (q.factorial : ℝ)) *
          mean (dfaProb n) (fun A => ((preimageSet A u z).card : ℝ) ^ q) ≤ (1 / 2 : ℝ) ^ q := by
      intro q
      have hm := preimage_moment_bound n u z q
      have hfac_pos : (0 : ℝ) < (q.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos q)
      have hcoef : 0 ≤ lam ^ q / (q.factorial : ℝ) := by positivity
      calc (lam ^ q / (q.factorial : ℝ)) *
              mean (dfaProb n) (fun A => ((preimageSet A u z).card : ℝ) ^ q)
          ≤ (lam ^ q / (q.factorial : ℝ)) *
              ((q.factorial : ℝ) * ((u.length + 1 : ℝ) ^ (2 * q))) :=
            mul_le_mul_of_nonneg_left hm hcoef
        _ = (lam * ((u.length + 1 : ℝ) ^ 2)) ^ q := by
            rw [mul_pow, pow_mul]
            field_simp
        _ = (1 / 2 : ℝ) ^ q := by
            have hne : ((u.length + 1 : ℝ) ^ 2) ≠ 0 := by positivity
            congr 1
            dsimp [lam]
            field_simp
    have hsumm_lhs : Summable (fun q : ℕ =>
        (lam ^ q / (q.factorial : ℝ)) *
          mean (dfaProb n) (fun A => ((preimageSet A u z).card : ℝ) ^ q)) := by
      refine Summable.of_nonneg_of_le (fun q => ?_) hbound (summable_geometric_two)
      have hexp_nn : 0 ≤ mean (dfaProb n) (fun A => ((preimageSet A u z).card : ℝ) ^ q) :=
        Finset.sum_nonneg (fun A _ => mul_nonneg ((dfaProb n).nonneg A) (by positivity))
      exact mul_nonneg (by positivity) hexp_nn
    calc ∑' q : ℕ, (lam ^ q / (q.factorial : ℝ)) *
            mean (dfaProb n) (fun A => ((preimageSet A u z).card : ℝ) ^ q)
        ≤ ∑' q : ℕ, (1 / 2 : ℝ) ^ q := hsumm_lhs.tsum_le_tsum hbound summable_geometric_two
      _ = 2 := tsum_geometric_two
  have hmono : mass (dfaProb n) (fun A => T ≤ ((preimageSet A u z).card : ℝ)) ≤
      mass (dfaProb n) (fun A => Real.exp (lam * T) ≤
        Real.exp (lam * ((preimageSet A u z).card : ℝ))) :=
    FinProb.prob_mono _ (fun A hA => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hA hlam_pos.le))
  have hmarkov := FinProb.markov (dfaProb n)
    (f := fun A => Real.exp (lam * ((preimageSet A u z).card : ℝ)))
    (fun A => (Real.exp_pos _).le) (Real.exp_pos (lam * T))
  calc mass (dfaProb n) (fun A => T ≤ ((preimageSet A u z).card : ℝ))
      ≤ mean (dfaProb n) (fun A => Real.exp (lam * ((preimageSet A u z).card : ℝ))) /
          Real.exp (lam * T) := le_trans hmono hmarkov
    _ ≤ 2 / Real.exp (lam * T) := by gcongr
    _ = 2 * Real.exp (-T / (2 * ((u.length + 1 : ℝ) ^ 2))) := by
        rw [div_eq_mul_inv, ← Real.exp_neg]
        congr 2
        dsimp [lam]
        ring
private lemma mem_nonemptyWordsLe {D : ℕ} {w : List Bool} :
    w ∈ nonemptyWordsLe D ↔ 1 ≤ w.length ∧ w.length ≤ D := by
  simp only [nonemptyWordsLe, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨len, ⟨h1, h2⟩, f, rfl⟩
    simp [h1, h2]
  · rintro ⟨h1, h2⟩
    refine ⟨w.length, ⟨h1, h2⟩, fun i => w[i.1], ?_⟩
    exact List.ofFn_getElem
private lemma card_nonemptyWordsLe (D : ℕ) : (nonemptyWordsLe D).card ≤ 2 * 2 ^ D := by
  calc (nonemptyWordsLe D).card
      ≤ ∑ len ∈ Finset.Icc 1 D, ((Finset.univ : Finset (Fin len → Bool)).image List.ofFn).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ len ∈ Finset.Icc 1 D, 2 ^ len := by
        gcongr with len _
        exact le_trans Finset.card_image_le (by simp)
    _ ≤ ∑ len ∈ Finset.range (D + 1), 2 ^ len := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun len hlen => ?_) (fun _ _ _ => Nat.zero_le _)
        simp only [Finset.mem_Icc] at hlen
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le hlen.2)
    _ ≤ 2 * 2 ^ D := by
        induction D with
        | zero => simp
        | succ d ih =>
          rw [Finset.sum_range_succ, pow_succ]
          omega
theorem prob_not_goodPreimageEvent (n D K : ℕ) [NeZero n] (hD : 1 ≤ D) (hK : 1 ≤ K) :
    mass (dfaProb n) (fun A => ¬ goodPreimageEvent n D K A) ≤
      4 * (n : ℝ) * (2 : ℝ) ^ D * Real.exp (-(K : ℝ) / (2 * ((D + 1 : ℝ) ^ 2))) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmono : mass (dfaProb n) (fun A => ¬ goodPreimageEvent n D K A) ≤
      mass (dfaProb n) (fun A =>
        ∃ p ∈ (Finset.univ : Finset (Fin n)) ×ˢ nonemptyWordsLe D,
          (K : ℝ) ≤ ((preimageSet A p.2 p.1).card : ℝ)) := by
    refine FinProb.prob_mono _ (fun A hA => ?_)
    unfold goodPreimageEvent at hA
    push Not at hA
    rcases hA with ⟨z, w, h1, h2, hgt⟩
    refine ⟨(z, w), Finset.mem_product.mpr ⟨Finset.mem_univ z, mem_nonemptyWordsLe.mpr ⟨h1, h2⟩⟩, ?_⟩
    exact_mod_cast Nat.le_of_lt hgt
  calc mass (dfaProb n) (fun A => ¬ goodPreimageEvent n D K A)
      ≤ ∑ p ∈ (Finset.univ : Finset (Fin n)) ×ˢ nonemptyWordsLe D,
          mass (dfaProb n) (fun A => (K : ℝ) ≤ ((preimageSet A p.2 p.1).card : ℝ)) :=
        le_trans hmono (FinProb.prob_exists_finset_le _ _ _)
    _ ≤ ∑ _p ∈ (Finset.univ : Finset (Fin n)) ×ˢ nonemptyWordsLe D,
          2 * Real.exp (-(K : ℝ) / (2 * ((D + 1 : ℝ) ^ 2))) := by
        refine Finset.sum_le_sum (fun p hp => ?_)
        have hwD : p.2.length ≤ D := (mem_nonemptyWordsLe.mp (Finset.mem_product.mp hp).2).2
        have htail := preimage_exp_tail n p.2 p.1 hK_pos
        refine le_trans htail ?_
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
        have hden : (2 * ((p.2.length + 1 : ℝ) ^ 2)) ≤ 2 * ((D + 1 : ℝ) ^ 2) := by
          gcongr
        have hdiv : (K : ℝ) / (2 * ((D + 1 : ℝ) ^ 2)) ≤
            (K : ℝ) / (2 * ((p.2.length + 1 : ℝ) ^ 2)) :=
          div_le_div_of_nonneg_left hK_pos.le (by positivity) hden
        linarith [show -(K : ℝ) / (2 * ((p.2.length + 1 : ℝ) ^ 2)) =
                    -((K : ℝ) / (2 * ((p.2.length + 1 : ℝ) ^ 2))) by ring,
                  show -(K : ℝ) / (2 * ((D + 1 : ℝ) ^ 2)) =
                    -((K : ℝ) / (2 * ((D + 1 : ℝ) ^ 2))) by ring]
    _ = (((Finset.univ : Finset (Fin n)) ×ˢ nonemptyWordsLe D).card : ℝ) *
          (2 * Real.exp (-(K : ℝ) / (2 * ((D + 1 : ℝ) ^ 2)))) := by
        simp
    _ ≤ ((n : ℝ) * (2 * (2 : ℝ) ^ D)) *
          (2 * Real.exp (-(K : ℝ) / (2 * ((D + 1 : ℝ) ^ 2)))) := by
        gcongr
        rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, Nat.cast_mul]
        gcongr
        exact_mod_cast card_nonemptyWordsLe D
    _ = 4 * (n : ℝ) * (2 : ℝ) ^ D * Real.exp (-(K : ℝ) / (2 * ((D + 1 : ℝ) ^ 2))) := by ring
private lemma prob_not_goodPreimageEvent_le_zpow {n D K a : ℕ} [NeZero n] (hn : 2 ≤ n)
    (hD : 1 ≤ D)
    (hK : 2 * ((D : ℝ) + 1) ^ 2 * (((D : ℝ) + 2) * Real.log 2 + ((a : ℝ) + 1) * Real.log n) ≤ (K : ℝ)) :
    mass (dfaProb n) (fun A => ¬ goodPreimageEvent n D K A) ≤ (n : ℝ) ^ (-(a : ℤ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
  have hK1 : 1 ≤ K := by
    by_contra h0
    have hK0 : K = 0 := by omega
    rw [hK0, Nat.cast_zero] at hK
    have hpos : 0 < 2 * ((D : ℝ) + 1) ^ 2 * (((D : ℝ) + 2) * Real.log 2 + ((a : ℝ) + 1) * Real.log n) := by
      positivity
    linarith
  have hden_pos : 0 < 2 * ((D + 1 : ℝ) ^ 2) := by positivity
  have hexp_arg : -(K : ℝ) / (2 * ((D + 1 : ℝ) ^ 2)) ≤
      -(((D : ℝ) + 2) * Real.log 2 + ((a : ℝ) + 1) * Real.log n) := by
    rw [div_le_iff₀ hden_pos]
    nlinarith
  calc mass (dfaProb n) (fun A => ¬ goodPreimageEvent n D K A)
      ≤ 4 * (n : ℝ) * (2 : ℝ) ^ D * Real.exp (-(K : ℝ) / (2 * ((D + 1 : ℝ) ^ 2))) :=
        prob_not_goodPreimageEvent n D K hD hK1
    _ ≤ 4 * (n : ℝ) * (2 : ℝ) ^ D *
          Real.exp (-(((D : ℝ) + 2) * Real.log 2 + ((a : ℝ) + 1) * Real.log n)) := by
        gcongr
    _ = (n : ℝ) ^ (-(a : ℤ)) := by
        rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_neg]
        have h2 : Real.exp (((D : ℝ) + 2) * Real.log 2) = (2 : ℝ) ^ (D + 2) := by
          rw [mul_comm, Real.exp_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2),
              ← Real.rpow_natCast]
          congr 1; push_cast; ring
        have hn_exp : Real.exp (((a : ℝ) + 1) * Real.log n) = (n : ℝ) ^ (a + 1) := by
          rw [mul_comm, Real.exp_mul, Real.exp_log hn_pos, ← Real.rpow_natCast]
          congr 1; push_cast; ring
        rw [h2, hn_exp, zpow_neg, zpow_natCast, pow_add, pow_succ]
        have h2ne : (2 : ℝ) ^ D ≠ 0 := by positivity
        have hnne : (n : ℝ) ≠ 0 := hn_pos.ne'
        have hna : (n : ℝ) ^ a ≠ 0 := by positivity
        field_simp
        ring
lemma prob_not_G_pre_Lmax (n : ℕ) [NeZero n] (hn : 2 ≤ n) :
    mass (dfaProb n) (fun A => ¬ goodPreimageEvent n (L_max n) (K_pre n) A) ≤
      (n : ℝ) ^ (-(10 : ℤ)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_ge : 1 ≤ log2Real n := by
    unfold log2Real
    rw [one_le_div hlog2]
    exact Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  have hL1 : 1 ≤ L_max n := by
    unfold L_max
    refine Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr ?_).ne'
    have hmax : (2 : ℝ) ≤ max 2 (log2Real n) := le_max_left _ _
    have hlogmax : 0 < Real.log (max 2 (log2Real n)) := Real.log_pos (by linarith)
    positivity
  refine prob_not_goodPreimageEvent_le_zpow hn hL1 ?_
  have hceil := Nat.le_ceil
    (2 * ((L_max n : ℝ) + 1) ^ 2 * (((L_max n : ℝ) + 2) * Real.log 2 + 11 * Real.log n))
  unfold K_pre
  push_cast
  linarith
lemma prob_not_G_pre_Dpair (n : ℕ) [NeZero n] (hn : 2 ≤ n) :
    mass (dfaProb n) (fun A => ¬ goodPreimageEvent n (D_pair n) (K_pair n) A) ≤
      (n : ℝ) ^ (-(12 : ℤ)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_ge : 1 ≤ log2Real n := by
    unfold log2Real
    rw [one_le_div hlog2]
    exact Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  have hD1 : 1 ≤ D_pair n := by
    unfold D_pair
    refine Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr ?_).ne'
    linarith
  refine prob_not_goodPreimageEvent_le_zpow hn hD1 ?_
  have hceil := Nat.le_ceil
    (2 * ((D_pair n : ℝ) + 1) ^ 2 * (((D_pair n : ℝ) + 2) * Real.log 2 + 13 * Real.log n))
  unfold K_pair
  push_cast
  linarith
lemma prob_not_G_pre_R0 (n : ℕ) [NeZero n] (hn : 2 ≤ n) :
    mass (dfaProb n) (fun A => ¬ goodPreimageEvent n (R0Param n) (K0Param n) A) ≤
      (n : ℝ) ^ (-(12 : ℤ)) := by
  have hR1 : 1 ≤ R0Param n := by
    unfold R0Param s1Param
    omega
  refine prob_not_goodPreimageEvent_le_zpow hn hR1 ?_
  have hceil := Nat.le_ceil
    (2 * ((R0Param n : ℝ) + 1) ^ 2 * (((R0Param n : ℝ) + 2) * Real.log 2 + 13 * Real.log n))
  unfold K0Param
  push_cast
  linarith
end SzykulaAvgReset

/- 将三段单词串联，并通过 A ↦ (A false, A true) 把概率传回原题的有序映射对。 -/
namespace OMA.R_sync_random_sqrt_n_R1
open SzykulaAvgReset Finset BigOperators
open law_cases law_cases.FinProb.supportBounds law_cases.FinProb.modelSupport
open law_cases.FinProb.entropy_budget resetScale rates depths times windows epochs scaleBounds
open wordFailure colorBounds firstImage pairFailure
open safeWalks mergeGraphs
open preimageProfiles
open Filter

def H1 : Prop :=
  (∀ {n C1 : ℕ} (A A' : (Bool → Fin n → Fin n))
      (ha : A false = A' false)
      (hb : ∀ v ∈ phase1VPrime A, A true v = A' true v),
      imageSet A (phase1Word n C1) Finset.univ = imageSet A' (phase1Word n C1) Finset.univ) ∧
  (∀ (n : ℕ) [NeZero n] (hn : N0 ≤ n),
      ((phase1Word n C1Base).length : ℝ) ≤
        (C1Base : ℝ) * Real.sqrt n + 3 * (n : ℝ) ^ ((9 : ℝ) / 28) ∧
      mass (dfaProb n) (fun A =>
        ¬ (((phase1VPrime A).card : ℝ) ≤ 3 * (n : ℝ) ^ ((19 : ℝ) / 28) ∧
           ((imageSet A (phase1Word n C1Base) Finset.univ).card : ℝ) ≤
             delta0Base * Real.sqrt n)) ≤
        2 / ((n : ℝ) ^ 5))

def H2 : Prop :=
  (∀ (n : ℕ) [NeZero n] (hn : N0 ≤ n)
      (h0 : 0 ≤ 1 - p0Pair n) (h1 : 1 - p0Pair n ≤ 1),
      mass (dfaColorProb n (1 - p0Pair n) h0 h1) (fun p =>
        goodPreimageEvent n (d1Pair n) (K_pair n) p.1 ∧
        2 * (n : ℝ) ^ ((47 : ℝ) / 25) <
          ((Finset.univ \ denseBlueSyncSet p.1 p.2 (d1Pair n)).card : ℝ)) ≤
        (n : ℝ) ^ (-(10 : ℤ))) ∧
  (∀ (n D : ℕ) [NeZero n] (hn : N0 ≤ n)
      (hD1 : 1 ≤ D) (hD2 : (D : ℝ) ≤ (3 / 10 : ℝ) * log2Real n),
      mass (dfaColorProb n thetaBlue (by norm_num [thetaBlue]) (by norm_num [thetaBlue]))
        (fun p => goodPreimageEvent n D (K_pair n) p.1 ∧ ¬ goodBlueEvent n D p.1 p.2) ≤
        (n : ℝ) ^ (-(10 : ℤ)))

def H3 : Prop :=
  (∀ (n : ℕ) [NeZero n] (hn : N0 ≤ n)
      (h0 : 0 ≤ 1 - p0Pair n) (h1 : 1 - p0Pair n ≤ 1),
      mass (dfaColorProb n (1 - p0Pair n) h0 h1) (fun p =>
        goodPreimageEvent n (d1Pair n) (K_pair n) p.1 ∧
        2 * (n : ℝ) ^ ((47 : ℝ) / 25) <
          ((Finset.univ \ denseBlueSyncSet p.1 p.2 (d1Pair n)).card : ℝ)) ≤
        (n : ℝ) ^ (-(10 : ℤ))) →
  ((∀ (n : ℕ) [NeZero n] (hn : 15 ≤ n),
      mass (dfaProb n) (hasSmallClosedSet 3) ≤ 2 / (n : ℝ)) ∧
  (∀ (n : ℕ) [NeZero n] (hn : N0 ≤ n),
      mass (dfaProb n) (fun A => ¬ pairSyncEvent n A ∧ ¬ hasSmallClosedSet 3 A) ≤
        600000 / ((n : ℝ) ^ 4)))

def H4 : Prop :=
  (∀ (n D : ℕ) [NeZero n] (hn : N0 ≤ n)
      (hD1 : 1 ≤ D) (hD2 : (D : ℝ) ≤ (3 / 10 : ℝ) * log2Real n),
      mass (dfaColorProb n thetaBlue (by norm_num [thetaBlue]) (by norm_num [thetaBlue]))
        (fun p => goodPreimageEvent n D (K_pair n) p.1 ∧ ¬ goodBlueEvent n D p.1 p.2) ≤
        (n : ℝ) ^ (-(10 : ℤ))) →
  (∀ {n : ℕ} [NeZero n] {δ₀ : ℝ}
      (hadm : Phase2Admissible n δ₀)
      (V_used : (Fin n → Fin n) → Finset (Fin n))
      (S₀ : (Bool → Fin n → Fin n) → Finset (Fin n))
      (hS₀_local : ∀ A A' : (Bool → Fin n → Fin n),
        A false = A' false →
        (∀ v ∈ V_used (A false), A true v = A' true v) →
        S₀ A = S₀ A')
      (E_init : (Bool → Fin n → Fin n) → Prop)
      (hE_local : ∀ A A' : (Bool → Fin n → Fin n),
        A false = A' false →
        (∀ v ∈ V_used (A false), A true v = A' true v) →
        (E_init A ↔ E_init A'))
      (hE_V : ∀ A, E_init A → ((V_used (A false)).card : ℝ) ≤ (1 / 100 : ℝ) * epsRev * (n : ℝ))
      (hE_S : ∀ A, E_init A → ((S₀ A).card : ℝ) ≤ δ₀ * Real.sqrt n),
      mass (dfaProb n) (fun A =>
        E_init A ∧
        ¬ ∃ w₂ : List Bool,
            (w₂.length : ℝ) ≤
              K_len * δ₀ * Real.log (Real.exp 1 / δ₀) * Real.sqrt n +
                (M_epochs n : ℝ) * (L_max n : ℝ) ∧
            ((imageSet A w₂ (S₀ A)).card : ℝ) ≤ sEpoch n δ₀ (M_epochs n)) ≤
        4 * (n : ℝ) ^ (-(9 : ℝ) / 2))

open Finset
private lemma nat_ge_million_of_ge_N0 {n : ℕ} (hn : N0 ≤ n) : 1000000 ≤ n := by
  have h1 : 1000000 ≤ 2 ^ 20 := by norm_num
  have h2 : 2 ^ 20 ≤ 2 ^ 500 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
  exact le_trans (le_trans h1 h2) hn
private lemma real_ge_billion_of_ge_N0 {n : ℕ} (hn : N0 ≤ n) : (1000000000 : ℝ) ≤ (n : ℝ) := by
  have h1 : (1000000000 : ℝ) ≤ (2 : ℝ) ^ (30 : ℕ) := by norm_num
  have h2 : (2 : ℝ) ^ (30 : ℕ) ≤ (2 : ℝ) ^ (500 : ℕ) :=
    pow_le_pow_right₀ (by norm_num) (by norm_num)
  have h3 : (2 : ℝ) ^ (500 : ℕ) ≤ (n : ℝ) := by exact_mod_cast hn
  exact le_trans (le_trans h1 h2) h3
private lemma three_pow_19_28_le_eps {x : ℝ} (hx : (2 : ℝ) ^ (500 : ℕ) ≤ x) :
    3 * x ^ ((19 : ℝ) / 28) ≤ (1 / 100 : ℝ) * epsRev * x := by
  have hx_pos : 0 < x := lt_of_lt_of_le (by positivity) hx
  have hpow : (3 : ℝ) / ((1 / 100 : ℝ) * epsRev) ≤ x ^ ((9 : ℝ) / 28) := by
    have h0 : (3 : ℝ) / ((1 / 100 : ℝ) * epsRev) ≤ (2 : ℝ) ^ (30 : ℕ) := by norm_num [epsRev]
    have h1 : (2 : ℝ) ^ (30 : ℕ) ≤ (2 : ℝ) ^ (160 : ℕ) :=
      pow_le_pow_right₀ (by norm_num) (by norm_num)
    have h2 : (2 : ℝ) ^ (160 : ℕ) ≤ x ^ ((9 : ℝ) / 28) := by
      have ha : ((2 : ℝ) ^ (160 : ℕ)) = (2 : ℝ) ^ (160 : ℝ) := (Real.rpow_natCast 2 160).symm
      have hb : (2 : ℝ) ^ (160 : ℝ) ≤ (2 : ℝ) ^ ((500 : ℝ) * ((9 : ℝ) / 28)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      have hc : (2 : ℝ) ^ ((500 : ℝ) * ((9 : ℝ) / 28)) =
          ((2 : ℝ) ^ (500 : ℕ)) ^ ((9 : ℝ) / 28) := by
        rw [Real.rpow_mul (by norm_num)]
        congr 1
        exact Real.rpow_natCast 2 500
      have hd : ((2 : ℝ) ^ (500 : ℕ)) ^ ((9 : ℝ) / 28) ≤ x ^ ((9 : ℝ) / 28) :=
        Real.rpow_le_rpow (by positivity) hx (by norm_num)
      linarith
    exact le_trans (le_trans h0 h1) h2
  have hsplit : x ^ ((19 : ℝ) / 28) * x ^ ((9 : ℝ) / 28) = x := by
    rw [← Real.rpow_add hx_pos]; norm_num
  have hcoef_pos : 0 < (1 / 100 : ℝ) * epsRev := by norm_num [epsRev]
  have h3 : 3 ≤ (1 / 100 : ℝ) * epsRev * x ^ ((9 : ℝ) / 28) := by
    rwa [div_le_iff₀ hcoef_pos, mul_comm] at hpow
  calc 3 * x ^ ((19 : ℝ) / 28)
      ≤ ((1 / 100 : ℝ) * epsRev * x ^ ((9 : ℝ) / 28)) * x ^ ((19 : ℝ) / 28) :=
        mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hx_pos.le _)
    _ = (1 / 100 : ℝ) * epsRev * (x ^ ((19 : ℝ) / 28) * x ^ ((9 : ℝ) / 28)) := by ring
    _ = (1 / 100 : ℝ) * epsRev * x := by rw [hsplit]
private lemma tail_budget_A_aux {x : ℝ} (hx : (1000000000 : ℝ) ≤ x) :
    2 / x ^ 5 + 4 * x ^ (-(9 : ℝ) / 2) + 600000 / x ^ 4 + 1 / x ^ 4 ≤ 1000000 / x ^ 4 := by
  have hx_pos : 0 < x := by linarith
  have hx4 : 0 < x ^ 4 := by positivity
  have hx5 : 0 < x ^ 5 := by positivity
  have h1 : 2 / x ^ 5 ≤ 100000 / x ^ 4 := by
    rw [div_le_div_iff₀ hx5 hx4]
    have hx5eq : x ^ 5 = x * x ^ 4 := by ring
    nlinarith
  have h2 : 4 * x ^ (-(9 : ℝ) / 2) ≤ 100000 / x ^ 4 := by
    have hneg : x ^ (-(9 : ℝ) / 2) = (x ^ ((9 : ℝ) / 2))⁻¹ := by
      rw [show (-(9 : ℝ) / 2) = -((9 : ℝ) / 2) by ring, Real.rpow_neg hx_pos.le]
    have hle : x ^ (4 : ℕ) ≤ x ^ ((9 : ℝ) / 2) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have hinv : (x ^ ((9 : ℝ) / 2))⁻¹ ≤ (x ^ (4 : ℕ))⁻¹ := inv_anti₀ hx4 hle
    have hnonneg : 0 ≤ (x ^ (4 : ℕ))⁻¹ := by positivity
    rw [hneg]
    calc 4 * (x ^ ((9 : ℝ) / 2))⁻¹ ≤ 4 * (x ^ (4 : ℕ))⁻¹ := by linarith
      _ ≤ 100000 * (x ^ (4 : ℕ))⁻¹ := by linarith
      _ = 100000 / x ^ 4 := (div_eq_mul_inv _ _).symm
  have hsum : 100000 / x ^ 4 + 100000 / x ^ 4 + 600000 / x ^ 4 + 1 / x ^ 4 ≤ 1000000 / x ^ 4 := by
    rw [← add_div, ← add_div, ← add_div]
    exact div_le_div_of_nonneg_right (by norm_num) hx4.le
  linarith
private lemma tail_budget_compl_aux {x : ℝ} (hx : (1000000000 : ℝ) ≤ x) :
    600000 / x ^ 4 + 1000000 / x ^ 4 ≤ 1 / x := by
  have hx_pos : 0 < x := by linarith
  have hx4 : 0 < x ^ 4 := by positivity
  rw [← add_div, div_le_div_iff₀ hx4 hx_pos]
  have hsq : x ≤ x ^ 2 := by nlinarith
  have hcube : x ≤ x ^ 3 := by nlinarith
  have h4 : (1600000 : ℝ) * x ≤ x ^ 4 := by
    have h1 : (1600000 : ℝ) ≤ x ^ 3 := by linarith
    nlinarith
  linarith
private lemma sEpoch_M_mul_log2_le {n : ℕ} (hn : N0 ≤ n) {δ₀ : ℝ} (hδ0 : 0 ≤ δ₀) :
    sEpoch n δ₀ (M_epochs n) * log2Real n ≤ δ₀ * Real.sqrt n := by
  unfold sEpoch M_epochs
  have hlog500 : 500 ≤ log2Real n := log2Real_ge_500 hn
  have hlog_pos : 0 < log2Real n := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set M := Nat.ceil (Real.log (log2Real n) / Real.log 2)
  have hceil : Real.log (log2Real n) / Real.log 2 ≤ (M : ℝ) := Nat.le_ceil _
  have hpow : log2Real n ≤ (2 : ℝ) ^ M := by
    have h1 : Real.log (log2Real n) ≤ Real.log 2 * (M : ℝ) := by
      have h' := (div_le_iff₀ hlog2_pos).mp hceil
      linarith
    have h2 : Real.exp (Real.log (log2Real n)) ≤ Real.exp (Real.log 2 * (M : ℝ)) :=
      Real.exp_le_exp.mpr h1
    rw [Real.exp_log hlog_pos, ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
      Real.rpow_natCast] at h2
    exact h2
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ M := by positivity
  have hzpow : (2 : ℝ) ^ (-(M : ℤ)) = ((2 : ℝ) ^ M)⁻¹ := by
    rw [zpow_neg, zpow_natCast]
  rw [hzpow]
  have hmul : ((2 : ℝ) ^ M)⁻¹ * log2Real n ≤ 1 := by
    rw [inv_mul_le_iff₀ hpow_pos, mul_one]
    exact hpow
  have hfac : 0 ≤ δ₀ * Real.sqrt n := mul_nonneg hδ0 (Real.sqrt_nonneg _)
  calc ((2 : ℝ) ^ M)⁻¹ * δ₀ * Real.sqrt n * log2Real n
      = (((2 : ℝ) ^ M)⁻¹ * log2Real n) * (δ₀ * Real.sqrt n) := by ring
    _ ≤ 1 * (δ₀ * Real.sqrt n) := mul_le_mul_of_nonneg_right hmul hfac
    _ = δ₀ * Real.sqrt n := one_mul _
private lemma automaton_prob (n : ℕ) [NeZero n] (C : ℝ) :
    OMA.S_sync_random_sqrt_n.prob n C =
      mass (dfaProb n) (fun A => OMA.S_sync_random_sqrt_n.HasShortReset
        (A false) (A true) (C * Real.sqrt n)) := by
  classical
  let e : (Bool → Fin n → Fin n) ≃ ((Fin n → Fin n) × (Fin n → Fin n)) :=
    ⟨fun A => (A false, A true), fun p c => if c then p.2 else p.1,
      fun A => by funext c; cases c <;> rfl, fun p => by rfl⟩
  let E := fun p : (Fin n → Fin n) × (Fin n → Fin n) =>
    OMA.S_sync_random_sqrt_n.HasShortReset p.1 p.2 (C * Real.sqrt n)
  have hc : (univ.filter E).card = (univ.filter (fun A => E (e A))).card := by
    apply Eq.symm
    apply Finset.card_bij (fun A _ => e A)
    · intro A h
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩
    · exact fun _ _ _ _ h => e.injective h
    · intro p hp
      exact ⟨e.symm p, mem_filter.mpr ⟨mem_univ _, by rw [e.apply_symm_apply]; exact (mem_filter.mp hp).2⟩, e.apply_symm_apply p⟩
  change ((univ.filter E).card : ℝ) / (Fintype.card ((Fin n → Fin n) × (Fin n → Fin n)) : ℝ) =
    mass (dfaProb n) (fun A => E (e A))
  rw [hc, ← Fintype.card_congr e]
  simp only [mass, dfaProb, unif, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
private lemma assemble (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) (n : ℕ) [NeZero n] (hn : N0 ≤ n) :
    1 - 3 / (n : ℝ) ≤ OMA.S_sync_random_sqrt_n.prob n C2_asym ∧
      OMA.S_sync_random_sqrt_n.prob n C2_asym ≤ 1 := by
  have hn_big : (1000000000 : ℝ) ≤ (n : ℝ) := real_ge_billion_of_ge_N0 hn
  have hn1 : 1 ≤ n := NeZero.pos n
  have hn_ge_2_500 : (2 : ℝ) ^ (500 : ℕ) ≤ (n : ℝ) := by exact_mod_cast hn
  let w₁ := phase1Word n C1Base
  let S₀ : (Bool → Fin n → Fin n) → Finset (Fin n) := fun A => imageSet A w₁ Finset.univ
  let V_used : (Fin n → Fin n) → Finset (Fin n) := fun fa => iterImage fa (mPhase1 n)
  let E_init : (Bool → Fin n → Fin n) → Prop := fun A =>
    ((phase1VPrime A).card : ℝ) ≤ 3 * (n : ℝ) ^ ((19 : ℝ) / 28) ∧
    ((S₀ A).card : ℝ) ≤ delta0Base * Real.sqrt n
  have hP1 := h1.2 n hn
  have hV_le_eps : ∀ A, E_init A →
      ((V_used (A false)).card : ℝ) ≤ (1 / 100 : ℝ) * epsRev * (n : ℝ) :=
    fun A hA => le_trans hA.1 (three_pow_19_28_le_eps hn_ge_2_500)
  have hP2 := h4 h2.2 (phase2Admissible_base hn) V_used S₀
    (fun A A' ha hb => h1.1 A A' ha hb)
    E_init
    (fun A A' ha hb => by
      have hS := h1.1 (C1 := C1Base) A A' ha hb
      simp only [E_init, S₀, w₁, phase1VPrime, ha, hS])
    hV_le_eps
    (fun A hA => hA.2)
  have hb₃ := (h3 h2.1).2 n hn
  have hb₄ := (h3 h2.1).1 n (show 15 ≤ n from le_trans (by norm_num) (nat_ge_million_of_ge_N0 hn))
  let Bad1 : (Bool → Fin n → Fin n) → Prop := fun A => ¬ E_init A
  let Bad2 : (Bool → Fin n → Fin n) → Prop := fun A =>
    E_init A ∧
    ¬ ∃ w₂ : List Bool,
        (w₂.length : ℝ) ≤
          K_len * delta0Base * Real.log (Real.exp 1 / delta0Base) * Real.sqrt n +
            (M_epochs n : ℝ) * (L_max n : ℝ) ∧
        ((imageSet A w₂ (S₀ A)).card : ℝ) ≤ sEpoch n delta0Base (M_epochs n)
  let Bad3 := fun A => ¬ pairSyncEvent n A ∧ ¬ hasSmallClosedSet 3 A
  let E := fun A : Bool → Fin n → Fin n =>
    OMA.S_sync_random_sqrt_n.HasShortReset (A false) (A true) (C2_asym * Real.sqrt n)
  have hsub : ∀ A, ¬ E A → (Bad1 A ∨ Bad2 A) ∨ (Bad3 A ∨ hasSmallClosedSet 3 A) := by
    intro A hA
    by_contra hnone
    obtain ⟨⟨hh₁, hh₂⟩, hh₃, hh₄⟩ := (show (¬ Bad1 A ∧ ¬ Bad2 A) ∧
      (¬ Bad3 A ∧ ¬ hasSmallClosedSet 3 A) by simpa only [not_or] using hnone)
    have hE1 : E_init A := not_not.mp hh₁
    have hpair : pairSyncEvent n A := Classical.byContradiction fun h => hh₃ ⟨h,hh₄⟩
    have hE2 : ∃ w₂ : List Bool,
        (w₂.length : ℝ) ≤
          K_len * delta0Base * Real.log (Real.exp 1 / delta0Base) * Real.sqrt n +
            (M_epochs n : ℝ) * (L_max n : ℝ) ∧
        ((imageSet A w₂ (S₀ A)).card : ℝ) ≤ sEpoch n delta0Base (M_epochs n) := by
      by_contra hno; exact hh₂ ⟨hE1, hno⟩
    obtain ⟨w₂, hw₂len, hw₂card⟩ := hE2
    have hSne : (imageSet A w₂ (S₀ A)).Nonempty :=
      (Finset.univ_nonempty.image _).image _
    let D := Nat.floor (18 * log2Real n)
    have hpairD : ∀ x y : Fin n, ∃ w : List Bool, w.length ≤ D ∧ applyWord A w x = applyWord A w y := by
      intro x y
      obtain ⟨w, hwlen, hweq⟩ := hpair x y
      exact ⟨w, Nat.le_floor hwlen, hweq⟩
    obtain ⟨w₃, hw₃, hc₃⟩ := collapse_of_all_pairs_merge A D hpairD _ hSne
    have hlog : 0 ≤ 18 * log2Real n := by linarith [log2Real_ge_500 hn]
    have hw₃len : (w₃.length : ℝ) ≤ sEpoch n delta0Base (M_epochs n) * (18 * log2Real n) := by
      refine le_trans (Nat.cast_le.mpr hw₃) ?_
      rw [Nat.cast_mul]
      exact mul_le_mul ((Nat.cast_le.mpr (Nat.sub_le _ _)).trans hw₂card)
        (Nat.floor_le hlog) (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans hw₂card)
    let w := w₁ ++ w₂ ++ w₃
    have himg : imageSet A w Finset.univ = imageSet A w₃ (imageSet A w₂ (S₀ A)) := by
      simp [w, S₀, imageSet_append]
    have hlen_sum : (w.length : ℝ) = (w₁.length : ℝ) + (w₂.length : ℝ) + (w₃.length : ℝ) := by
      simp only [w, List.length_append, Nat.cast_add]
    have hsM : sEpoch n delta0Base (M_epochs n) * (18 * log2Real n) ≤
        18 * delta0Base * Real.sqrt n := by
      have h := sEpoch_M_mul_log2_le hn (δ₀ := delta0Base) (by norm_num [delta0Base])
      linarith only [h]
    have htot := phase1_2_3_length_base hn
    have hw1len := hP1.1
    apply hA
    refine ⟨w, by linarith only [hlen_sum,hw1len,hw₂len,hw₃len,hsM,htot], ?_⟩
    intro p q
    have he : OMA.S_sync_random_sqrt_n.run (A false) (A true) w = applyWord A w := by
      have hf : (fun (s : Fin n) (c : Bool) => if c then A true s else A false s) =
          (fun s c => A c s) := by funext s c; cases c <;> rfl
      unfold OMA.S_sync_random_sqrt_n.run applyWord
      rw [hf]
    rw [he]
    have hle : (imageSet A w univ).card ≤ 1 := by rw [himg,hc₃]
    exact Finset.card_le_one.mp hle _ (mem_image_of_mem _ (mem_univ p)) _ (mem_image_of_mem _ (mem_univ q))
  have hU := (dfaProb n).prob_mono hsub
  have hV := (dfaProb n).prob_or_le (fun A => Bad1 A ∨ Bad2 A) (fun A => Bad3 A ∨ hasSmallClosedSet 3 A)
  have hW := (dfaProb n).prob_or_le Bad1 Bad2
  have hZ := (dfaProb n).prob_or_le Bad3 (hasSmallClosedSet 3)
  have hB1 : mass (dfaProb n) Bad1 ≤ 2 / (n : ℝ)^5 := hP1.2
  have hB2 : mass (dfaProb n) Bad2 ≤ 4 * (n : ℝ) ^ (-(9 : ℝ) / 2) := hP2
  have hB3 : mass (dfaProb n) Bad3 ≤ 600000 / (n : ℝ)^4 := hb₃
  rw [FinProb.prob_not] at hU
  rw [automaton_prob]
  refine ⟨?_, FinProb.prob_le_one _ _⟩
  change 1 - 3 / (n : ℝ) ≤ mass (dfaProb n) E
  have ha := tail_budget_A_aux hn_big
  have hb := tail_budget_compl_aux hn_big
  have hc : 0 ≤ 1 / (n : ℝ) ^ 4 := by positivity
  have hd : 0 ≤ 600000 / (n : ℝ)^4 := by positivity
  rw [show (3:ℝ) / n = 1/n + 2/n by ring]
  linarith only [hU,hV,hW,hZ,hB1,hB2,hB3,hb₄,ha,hb,hc,hd]

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_sync_random_sqrt_n.main := by
  intro h1 h2 h3 h4
  refine ⟨C2_asym,C2_asym_pos,?_⟩
  have ht : Filter.Tendsto (fun n : ℕ => (1 : ℝ) - 3 / (n : ℝ)) Filter.atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_const_nhds.div_atTop (a := (3 : ℝ)) tendsto_natCast_atTop_atTop)
  have he : ∀ᶠ n : ℕ in Filter.atTop, 1 - 3 / (n : ℝ) ≤ OMA.S_sync_random_sqrt_n.prob n C2_asym ∧
      OMA.S_sync_random_sqrt_n.prob n C2_asym ≤ 1 := by
    filter_upwards [Filter.eventually_ge_atTop N0, Filter.eventually_gt_atTop 0] with n hn hpos
    letI : NeZero n := ⟨hpos.ne'⟩
    exact assemble h1 h2 h3 h4 n hn
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' ht tendsto_const_nhds
    (he.mono fun _ h => h.1) (he.mono fun _ h => h.2)
end OMA.R_sync_random_sqrt_n_R1

/-

                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.

-/
