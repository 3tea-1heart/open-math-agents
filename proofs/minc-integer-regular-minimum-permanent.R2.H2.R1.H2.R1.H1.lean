import OMAReductions.R_minc_integer_regular_minimum_permanent_R2_H2_R1_H2_R1

-- Step minc-integer-regular-minimum-permanent.R2.H2.R1.H2.R1.H1: hypothesis H1 of reduction minc-integer-regular-minimum-permanent.R2.H2.R1.H2.R1
-- Credit: @ordinarybob

/-!
# Uphill 2x2 repair permanent identity

We prove `OMA.R_minc_integer_regular_minimum_permanent_R2_H2_R1_H2_R1.H1` by partitioning
`Equiv.Perm (Fin n)` according to `|{σ x, σ y} ∩ {i, j}|`:

- `S₀` (`|{σ x, σ y} ∩ {i, j}| = 0`): every term is unchanged, so the difference sum is `0`.
- `S₂` (`|{σ x, σ y} ∩ {i, j}| = 2`): pairing `σ` with `σ * Equiv.swap x y` gives
  `((2 : ℤ) - X i x + X j x - X j y) * ∏_{c ∉ {x, y}} X (σ c) c ≤ 0`.
- `S₁` (`|{σ x, σ y} ∩ {i, j}| = 1`): grouping the four permutations
  `p`, `p * swap x y`, `swap i j * p`, `swap i j * p * swap x y` for each `p` with
  `p x = i` and `p y ≠ j` gives the exact factored contribution
  `((X u y : ℤ) - X u x) * ((X i z : ℤ) - X j z) * ∏_{c ∉ {x, y, z}} X (p c) c`
  where `u = p y` and `z = p.symm j`.

Hence `X.permanent < Y.permanent` forces at least one such `p` to have strictly positive residual
product and opposite comparisons at `(u, z)`.
-/

namespace MincH1

open Finset

private theorem main_H1 :
    OMA.R_minc_integer_regular_minimum_permanent_R2_H2_R1_H2_R1.H1 := by
  classical
  intro n X i x y j hix hiy hjxy Y hperm
  have hxy : x ≠ y := by
    intro h; subst h; omega
  have hij : i ≠ j := by
    intro h; subst h; omega
  -- Exact integer formulas for entries of `Y`
  have hY_ix : (Y i x : ℤ) = (X i x : ℤ) - 1 := by
    have : Y i x = X i x - 1 := by simp [Y]
    rw [this, Nat.cast_sub (by omega), Nat.cast_one]
  have hY_iy : (Y i y : ℤ) = 1 := by
    have : Y i y = X i y + 1 := by simp [Y, hxy.symm]
    rw [this, hiy]; rfl
  have hY_jx : (Y j x : ℤ) = (X j x : ℤ) + 1 := by
    have : Y j x = X j x + 1 := by simp [Y, hij.symm]
    rw [this, Nat.cast_add, Nat.cast_one]
  have hY_jy : (Y j y : ℤ) = (X j y : ℤ) - 1 := by
    have : Y j y = X j y - 1 := by simp [Y, hij.symm, hxy.symm]
    rw [this, Nat.cast_sub (by omega), Nat.cast_one]
  have hY_other : ∀ r c : Fin n, (r ≠ i ∧ r ≠ j) ∨ (c ≠ x ∧ c ≠ y) →
      (Y r c : ℤ) = (X r c : ℤ) := by
    intro r c h
    rcases h with ⟨hri, hrj⟩ | ⟨hcx, hcy⟩
    · simp [Y, hri, hrj]
    · by_cases hri : r = i
      · simp [Y, hri, hcx, hcy]
      · by_cases hrj : r = j
        · simp [Y, hrj, hcx, hcy]
        · simp [Y, hri, hrj]
  -- Signed per-permutation contribution `Δ σ`
  let Δ : Equiv.Perm (Fin n) → ℤ := fun σ =>
    (∏ c : Fin n, (Y (σ c) c : ℤ)) - (∏ c : Fin n, (X (σ c) c : ℤ))
  have hsum_pos : 0 < ∑ σ : Equiv.Perm (Fin n), Δ σ := by
    have hlt : (X.permanent : ℤ) < (Y.permanent : ℤ) := by exact_mod_cast hperm
    have hYeq : (Y.permanent : ℤ) = ∑ σ : Equiv.Perm (Fin n), ∏ c : Fin n, (Y (σ c) c : ℤ) := by
      change ((∑ σ : Equiv.Perm (Fin n), ∏ c : Fin n, Y (σ c) c : ℕ) : ℤ) = _
      push_cast; rfl
    have hXeq : (X.permanent : ℤ) = ∑ σ : Equiv.Perm (Fin n), ∏ c : Fin n, (X (σ c) c : ℤ) := by
      change ((∑ σ : Equiv.Perm (Fin n), ∏ c : Fin n, X (σ c) c : ℕ) : ℤ) = _
      push_cast; rfl
    have hsub : ∑ σ : Equiv.Perm (Fin n), Δ σ = (Y.permanent : ℤ) - (X.permanent : ℤ) := by
      dsimp only [Δ]; rw [Finset.sum_sub_distrib, ← hYeq, ← hXeq]
    linarith
  -- Partition `Equiv.Perm (Fin n)` into `S₀`, `S₂`, `S₁`
  let inIJ : Fin n → Prop := fun r => r = i ∨ r = j
  let S₀ : Finset (Equiv.Perm (Fin n)) :=
    Finset.univ.filter fun σ => ¬ inIJ (σ x) ∧ ¬ inIJ (σ y)
  let S₂ : Finset (Equiv.Perm (Fin n)) :=
    Finset.univ.filter fun σ => inIJ (σ x) ∧ inIJ (σ y)
  let S₁ : Finset (Equiv.Perm (Fin n)) :=
    Finset.univ.filter fun σ =>
      (inIJ (σ x) ∧ ¬ inIJ (σ y)) ∨ (¬ inIJ (σ x) ∧ inIJ (σ y))
  have hdisj02 : Disjoint S₀ S₂ := by
    rw [Finset.disjoint_left]
    intro σ h0 h2
    exact (Finset.mem_filter.mp h0).2.1 (Finset.mem_filter.mp h2).2.1
  have hdisj02_1 : Disjoint (S₀ ∪ S₂) S₁ := by
    rw [Finset.disjoint_left]
    intro σ h02 h1
    rcases Finset.mem_union.mp h02 with h0 | h2
    · have ha := (Finset.mem_filter.mp h0).2
      rcases (Finset.mem_filter.mp h1).2 with ⟨hx, _⟩ | ⟨_, hy⟩
      · exact ha.1 hx
      · exact ha.2 hy
    · have ha := (Finset.mem_filter.mp h2).2
      rcases (Finset.mem_filter.mp h1).2 with ⟨_, hy⟩ | ⟨hx, _⟩
      · exact hy ha.2
      · exact hx ha.1
  have hunion : S₀ ∪ S₂ ∪ S₁ = Finset.univ := by
    ext σ
    simp only [S₀, S₂, S₁, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    by_cases hx : inIJ (σ x) <;> by_cases hy : inIJ (σ y)
    · exact Or.inl (Or.inr ⟨hx, hy⟩)
    · exact Or.inr (Or.inl ⟨hx, hy⟩)
    · exact Or.inr (Or.inr ⟨hx, hy⟩)
    · exact Or.inl (Or.inl ⟨hx, hy⟩)
  have hpart : ∑ σ : Equiv.Perm (Fin n), Δ σ =
      (∑ σ ∈ S₀, Δ σ) + (∑ σ ∈ S₂, Δ σ) + (∑ σ ∈ S₁, Δ σ) := by
    rw [← hunion, Finset.sum_union hdisj02_1, Finset.sum_union hdisj02]
  -- Part 1: `∑ σ ∈ S₀, Δ σ = 0`
  have hsum0 : ∑ σ ∈ S₀, Δ σ = 0 := by
    apply Finset.sum_eq_zero
    intro σ hσ
    have ⟨hnx, hny⟩ := (Finset.mem_filter.mp hσ).2
    have hprod : (∏ c : Fin n, (Y (σ c) c : ℤ)) = ∏ c : Fin n, (X (σ c) c : ℤ) := by
      refine Finset.prod_congr rfl fun c _ => ?_
      by_cases hcx : c = x
      · subst hcx; exact hY_other _ _ (Or.inl ⟨fun h => hnx (Or.inl h), fun h => hnx (Or.inr h)⟩)
      · by_cases hcy : c = y
        · subst hcy; exact hY_other _ _ (Or.inl ⟨fun h => hny (Or.inl h), fun h => hny (Or.inr h)⟩)
        · exact hY_other _ _ (Or.inr ⟨hcx, hcy⟩)
    dsimp only [Δ]; linarith
  -- Part 2: `∑ σ ∈ S₂, Δ σ ≤ 0`
  have hsum2 : ∑ σ ∈ S₂, Δ σ ≤ 0 := by
    let T₂ : Finset (Equiv.Perm (Fin n)) :=
      Finset.univ.filter fun σ => σ x = i ∧ σ y = j
    let swapXY : Equiv.Perm (Fin n) := Equiv.swap x y
    let T₂' : Finset (Equiv.Perm (Fin n)) := T₂.image (· * swapXY)
    have hdisj2 : Disjoint T₂ T₂' := by
      rw [Finset.disjoint_left]
      intro τ h1 h2
      rcases Finset.mem_image.mp h2 with ⟨σ, hσ, rfl⟩
      have hτx : (σ * swapXY) x = i := (Finset.mem_filter.mp h1).2.1
      have hσy : σ y = j := (Finset.mem_filter.mp hσ).2.2
      have hcalc : (σ * swapXY) x = σ y := by simp [swapXY]
      exact hij (hτx.symm.trans (hcalc.trans hσy))
    have hunion2 : T₂ ∪ T₂' = S₂ := by
      ext σ
      simp only [Finset.mem_union, T₂, T₂', S₂, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and, inIJ]
      constructor
      · rintro (⟨hx, hy⟩ | ⟨τ, ⟨hτx, hτy⟩, rfl⟩)
        · exact ⟨Or.inl hx, Or.inr hy⟩
        · exact ⟨Or.inr (by simp [swapXY, hτy]), Or.inl (by simp [swapXY, hτx])⟩
      · rintro ⟨hx | hx, hy | hy⟩
        · exact absurd (σ.injective (hx.trans hy.symm)) hxy
        · exact Or.inl ⟨hx, hy⟩
        · refine Or.inr ⟨σ * swapXY, ⟨by simp [swapXY, hy], by simp [swapXY, hx]⟩, ?_⟩
          ext c; simp [swapXY]
        · exact absurd (σ.injective (hx.trans hy.symm)) hxy
    have hinjXY : Function.Injective (fun σ : Equiv.Perm (Fin n) => σ * swapXY) :=
      mul_left_injective swapXY
    rw [← hunion2, Finset.sum_union hdisj2, Finset.sum_image (fun _ _ _ _ h => hinjXY h),
      ← Finset.sum_add_distrib]
    apply Finset.sum_nonpos
    intro σ hσ
    have ⟨hσx, hσy⟩ := (Finset.mem_filter.mp hσ).2
    let s₂ : Finset (Fin n) := {x, y}
    let R₂ : ℤ := ∏ c ∈ s₂ᶜ, (X (σ c) c : ℤ)
    have hR₂_nn : 0 ≤ R₂ := Finset.prod_nonneg fun c _ => Nat.cast_nonneg _
    have hcompl_Y : ∏ c ∈ s₂ᶜ, (Y (σ c) c : ℤ) = R₂ := by
      refine Finset.prod_congr rfl fun c hc => ?_
      have hc' : c ≠ x ∧ c ≠ y := by simpa [s₂] using hc
      exact hY_other _ _ (Or.inr hc')
    have hcompl_swap_Y : ∏ c ∈ s₂ᶜ, (Y ((σ * swapXY) c) c : ℤ) = R₂ := by
      refine Finset.prod_congr rfl fun c hc => ?_
      have hc' : c ≠ x ∧ c ≠ y := by simpa [s₂] using hc
      have hsc : (σ * swapXY) c = σ c := by simp [swapXY, Equiv.swap_apply_of_ne_of_ne hc'.1 hc'.2]
      rw [hsc]; exact hY_other _ _ (Or.inr hc')
    have hcompl_swap_X : ∏ c ∈ s₂ᶜ, (X ((σ * swapXY) c) c : ℤ) = R₂ := by
      refine Finset.prod_congr rfl fun c hc => ?_
      have hc' : c ≠ x ∧ c ≠ y := by simpa [s₂] using hc
      have hsc : (σ * swapXY) c = σ c := by simp [swapXY, Equiv.swap_apply_of_ne_of_ne hc'.1 hc'.2]
      rw [hsc]
    have hΔ1 : Δ σ = ((Y i x : ℤ) * (Y j y : ℤ) - (X i x : ℤ) * (X j y : ℤ)) * R₂ := by
      dsimp only [Δ]
      rw [← Finset.prod_mul_prod_compl s₂ (fun c => (Y (σ c) c : ℤ)),
          ← Finset.prod_mul_prod_compl s₂ (fun c => (X (σ c) c : ℤ)),
          hcompl_Y]
      simp only [s₂, Finset.prod_pair hxy, hσx, hσy]
      ring
    have hΔ2 : Δ (σ * swapXY) = ((Y j x : ℤ) * (Y i y : ℤ) - (X j x : ℤ) * (X i y : ℤ)) * R₂ := by
      dsimp only [Δ]
      rw [← Finset.prod_mul_prod_compl s₂ (fun c => (Y ((σ * swapXY) c) c : ℤ)),
          ← Finset.prod_mul_prod_compl s₂ (fun c => (X ((σ * swapXY) c) c : ℤ)),
          hcompl_swap_Y, hcompl_swap_X]
      simp only [s₂, Finset.prod_pair hxy, Equiv.Perm.mul_apply, swapXY, Equiv.swap_apply_left,
        Equiv.swap_apply_right, hσx, hσy]
      ring
    rw [hΔ1, hΔ2, hY_ix, hY_iy, hY_jx, hY_jy, hiy]
    have hfac : (((X i x : ℤ) - 1) * ((X j y : ℤ) - 1) - (X i x : ℤ) * (X j y : ℤ)) * R₂ +
        (((X j x : ℤ) + 1) * 1 - (X j x : ℤ) * ((0 : ℕ) : ℤ)) * R₂ =
        ((2 : ℤ) - (X i x : ℤ) + (X j x : ℤ) - (X j y : ℤ)) * R₂ := by
      push_cast; ring
    rw [hfac]
    have hcoef : (2 : ℤ) - (X i x : ℤ) + (X j x : ℤ) - (X j y : ℤ) ≤ 0 := by omega
    exact mul_nonpos_of_nonpos_of_nonneg hcoef hR₂_nn
  -- Part 3: Group `S₁` into 4-orbits over `T₁ = {p | p x = i ∧ p y ≠ j}`
  have hsum1_pos : 0 < ∑ σ ∈ S₁, Δ σ := by linarith
  let T₁ : Finset (Equiv.Perm (Fin n)) :=
    Finset.univ.filter fun p => p x = i ∧ p y ≠ j
  let swapXY : Equiv.Perm (Fin n) := Equiv.swap x y
  let swapIJ : Equiv.Perm (Fin n) := Equiv.swap i j
  let φ₂ : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) := fun p => p * swapXY
  let φ₃ : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) := fun p => swapIJ * p
  let φ₄ : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) := fun p => swapIJ * p * swapXY
  have hφ₂_inj : Function.Injective φ₂ := mul_left_injective swapXY
  have hφ₃_inj : Function.Injective φ₃ := mul_right_injective swapIJ
  have hφ₄_inj : Function.Injective φ₄ := (mul_left_injective swapXY).comp (mul_right_injective swapIJ)
  let A₁ := T₁
  let A₂ := T₁.image φ₂
  let A₃ := T₁.image φ₃
  let A₄ := T₁.image φ₄
  -- Characterize each `Aₖ` by `(σ x, σ y)`
  have hA₁_mem : ∀ σ, σ ∈ A₁ ↔ σ x = i ∧ ¬ inIJ (σ y) := by
    intro σ
    simp only [A₁, T₁, Finset.mem_filter, Finset.mem_univ, true_and, inIJ, not_or]
    constructor
    · rintro ⟨hx, hyj⟩
      exact ⟨hx, fun hyi => hxy (σ.injective (hx.trans hyi.symm)), hyj⟩
    · rintro ⟨hx, _, hyj⟩; exact ⟨hx, hyj⟩
  have hA₂_mem : ∀ σ, σ ∈ A₂ ↔ ¬ inIJ (σ x) ∧ σ y = i := by
    intro σ
    simp only [A₂, T₁, φ₂, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      inIJ, not_or]
    constructor
    · rintro ⟨p, ⟨hpx, hpyj⟩, rfl⟩
      have hpyi : p y ≠ i := fun h => hxy (p.injective (hpx.trans h.symm))
      exact ⟨⟨by simpa [swapXY] using hpyi, by simpa [swapXY] using hpyj⟩, by simp [swapXY, hpx]⟩
    · rintro ⟨⟨_, hxnj⟩, hyi⟩
      refine ⟨σ * swapXY, ⟨by simp [swapXY, hyi], by simpa [swapXY] using hxnj⟩, ?_⟩
      ext c; simp [swapXY]
  have hA₃_mem : ∀ σ, σ ∈ A₃ ↔ σ x = j ∧ ¬ inIJ (σ y) := by
    intro σ
    simp only [A₃, T₁, φ₃, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      inIJ, not_or]
    constructor
    · rintro ⟨p, ⟨hpx, hpyj⟩, rfl⟩
      have hpyi : p y ≠ i := fun h => hxy (p.injective (hpx.trans h.symm))
      have hsw : swapIJ (p y) = p y := Equiv.swap_apply_of_ne_of_ne hpyi hpyj
      exact ⟨by simp [swapIJ, hpx], ⟨by simpa [hsw] using hpyi, by simpa [hsw] using hpyj⟩⟩
    · rintro ⟨hxj, ⟨hyni, hynj⟩⟩
      have hsw : swapIJ (σ y) = σ y := Equiv.swap_apply_of_ne_of_ne hyni hynj
      refine ⟨swapIJ * σ, ⟨by simp [swapIJ, hxj], by simpa [hsw] using hynj⟩, ?_⟩
      ext c; simp [swapIJ]
  have hA₄_mem : ∀ σ, σ ∈ A₄ ↔ ¬ inIJ (σ x) ∧ σ y = j := by
    intro σ
    simp only [A₄, T₁, φ₄, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      inIJ, not_or]
    constructor
    · rintro ⟨p, ⟨hpx, hpyj⟩, rfl⟩
      have hpyi : p y ≠ i := fun h => hxy (p.injective (hpx.trans h.symm))
      have hsw : swapIJ (p y) = p y := Equiv.swap_apply_of_ne_of_ne hpyi hpyj
      exact ⟨⟨by simpa [swapXY, hsw] using hpyi, by simpa [swapXY, hsw] using hpyj⟩,
        by simp [swapXY, swapIJ, hpx]⟩
    · rintro ⟨⟨hxni, hxnj⟩, hyj⟩
      have hsw : swapIJ (σ x) = σ x := Equiv.swap_apply_of_ne_of_ne hxni hxnj
      refine ⟨swapIJ * σ * swapXY, ⟨by simp [swapXY, swapIJ, hyj], by simpa [swapXY, hsw] using hxnj⟩, ?_⟩
      ext c; simp [swapXY, swapIJ]
  have hdisj12 : Disjoint A₁ A₂ := by
    rw [Finset.disjoint_left]; intro σ h1 h2
    exact (hA₂_mem σ).mp h2 |>.1 (Or.inl ((hA₁_mem σ).mp h1).1)
  have hdisj12_3 : Disjoint (A₁ ∪ A₂) A₃ := by
    rw [Finset.disjoint_left]; intro σ h12 h3
    rcases Finset.mem_union.mp h12 with h1 | h2
    · exact hij (((hA₁_mem σ).mp h1).1.symm.trans ((hA₃_mem σ).mp h3).1)
    · exact ((hA₂_mem σ).mp h2).1 (Or.inr ((hA₃_mem σ).mp h3).1)
  have hdisj123_4 : Disjoint (A₁ ∪ A₂ ∪ A₃) A₄ := by
    rw [Finset.disjoint_left]; intro σ h123 h4
    rcases Finset.mem_union.mp h123 with h12 | h3
    · rcases Finset.mem_union.mp h12 with h1 | h2
      · exact ((hA₁_mem σ).mp h1).2 (Or.inr ((hA₄_mem σ).mp h4).2)
      · exact hij (((hA₂_mem σ).mp h2).2.symm.trans ((hA₄_mem σ).mp h4).2)
    · exact ((hA₃_mem σ).mp h3).2 (Or.inr ((hA₄_mem σ).mp h4).2)
  have hunion1 : A₁ ∪ A₂ ∪ A₃ ∪ A₄ = S₁ := by
    ext σ
    simp only [Finset.mem_union, hA₁_mem, hA₂_mem, hA₃_mem, hA₄_mem, S₁,
      Finset.mem_filter, Finset.mem_univ, true_and, inIJ]
    tauto
  have hsum1_eq : ∑ σ ∈ S₁, Δ σ =
      ∑ p ∈ T₁, (Δ p + Δ (φ₂ p) + Δ (φ₃ p) + Δ (φ₄ p)) := by
    rw [← hunion1, Finset.sum_union hdisj123_4, Finset.sum_union hdisj12_3, Finset.sum_union hdisj12]
    dsimp only [A₁, A₂, A₃, A₄]
    rw [Finset.sum_image (fun _ _ _ _ h => hφ₂_inj h),
        Finset.sum_image (fun _ _ _ _ h => hφ₃_inj h),
        Finset.sum_image (fun _ _ _ _ h => hφ₄_inj h)]
    simp only [Finset.sum_add_distrib]
  rw [hsum1_eq] at hsum1_pos
  -- Extract a witness `p ∈ T₁` with strictly positive 4-orbit sum
  have hex_pos : ∃ p ∈ T₁, 0 < Δ p + Δ (φ₂ p) + Δ (φ₃ p) + Δ (φ₄ p) := by
    by_contra hno
    push Not at hno
    have hle : ∑ p ∈ T₁, (Δ p + Δ (φ₂ p) + Δ (φ₃ p) + Δ (φ₄ p)) ≤ 0 :=
      Finset.sum_nonpos hno
    linarith
  obtain ⟨p, hpT, hp_pos⟩ := hex_pos
  have hpx : p x = i := (Finset.mem_filter.mp hpT).2.1
  have hpyj : p y ≠ j := (Finset.mem_filter.mp hpT).2.2
  let u : Fin n := p y
  let z : Fin n := p.symm j
  have hui : u ≠ i := fun h => hxy (p.injective (hpx.trans h.symm))
  have huj : u ≠ j := hpyj
  have hpz : p z = j := p.apply_symm_apply j
  have hzx : z ≠ x := fun h => hij (hpx.symm.trans (h ▸ hpz))
  have hzy : z ≠ y := fun h => huj (by dsimp only [u]; rw [← h, hpz])
  -- Factor the 4-orbit sum on `{x, y, z}` vs `{x, y, z}ᶜ`
  let s₃ : Finset (Fin n) := {x, y, z}
  let R : ℤ := ∏ c ∈ s₃ᶜ, (X (p c) c : ℤ)
  have hR_nn : 0 ≤ R := Finset.prod_nonneg fun c _ => Nat.cast_nonneg _
  have hnot_s3 : ∀ c ∈ s₃ᶜ, c ≠ x ∧ c ≠ y ∧ c ≠ z := by
    intro c hc
    have : c ∉ s₃ := Finset.mem_compl.mp hc
    simp only [s₃, Finset.mem_insert, Finset.mem_singleton, not_or] at this
    exact this
  have hp_not_ij : ∀ c ∈ s₃ᶜ, p c ≠ i ∧ p c ≠ j := by
    intro c hc
    obtain ⟨hcx, _, hcz⟩ := hnot_s3 c hc
    exact ⟨fun h => hcx (p.injective (h.trans hpx.symm)),
           fun h => hcz (p.injective (h.trans hpz.symm))⟩
  have hprod_s3 : ∀ f : Fin n → ℤ, ∏ c ∈ s₃, f c = f x * (f y * f z) := by
    intro f
    have hx_not : x ∉ ({y, z} : Finset (Fin n)) := by simp [hxy, hzx.symm]
    have hy_not : y ∉ ({z} : Finset (Fin n)) := by simp [hzy.symm]
    simp only [s₃, Finset.prod_insert hx_not, Finset.prod_insert hy_not, Finset.prod_singleton]
  have hR_φ : ∀ q : Equiv.Perm (Fin n),
      (∀ c ∈ s₃ᶜ, q c = p c) →
      (∏ c ∈ s₃ᶜ, (Y (q c) c : ℤ)) = R ∧ (∏ c ∈ s₃ᶜ, (X (q c) c : ℤ)) = R := by
    intro q hq
    constructor
    · refine Finset.prod_congr rfl fun c hc => ?_
      rw [hq c hc]
      obtain ⟨hcx, hcy, _⟩ := hnot_s3 c hc
      exact hY_other _ _ (Or.inr ⟨hcx, hcy⟩)
    · refine Finset.prod_congr rfl fun c hc => ?_
      rw [hq c hc]
  have hR1 := hR_φ p (fun _ _ => rfl)
  have hR2 := hR_φ (φ₂ p) (fun c hc => by
    obtain ⟨hcx, hcy, _⟩ := hnot_s3 c hc
    simp [φ₂, swapXY, Equiv.swap_apply_of_ne_of_ne hcx hcy])
  have hR3 := hR_φ (φ₃ p) (fun c hc => by
    obtain ⟨hci, hcj⟩ := hp_not_ij c hc
    simp [φ₃, swapIJ, Equiv.swap_apply_of_ne_of_ne hci hcj])
  have hR4 := hR_φ (φ₄ p) (fun c hc => by
    obtain ⟨hcx, hcy, _⟩ := hnot_s3 c hc
    obtain ⟨hci, hcj⟩ := hp_not_ij c hc
    simp [φ₄, swapXY, swapIJ, Equiv.swap_apply_of_ne_of_ne hcx hcy,
      Equiv.swap_apply_of_ne_of_ne hci hcj])
  have hsw_u : swapIJ u = u := Equiv.swap_apply_of_ne_of_ne hui huj
  have hsw_z : swapXY z = z := Equiv.swap_apply_of_ne_of_ne hzx hzy
  have hY_ux : (Y u x : ℤ) = (X u x : ℤ) := hY_other _ _ (Or.inl ⟨hui, huj⟩)
  have hY_uy : (Y u y : ℤ) = (X u y : ℤ) := hY_other _ _ (Or.inl ⟨hui, huj⟩)
  have hY_iz : (Y i z : ℤ) = (X i z : ℤ) := hY_other _ _ (Or.inr ⟨hzx, hzy⟩)
  have hY_jz : (Y j z : ℤ) = (X j z : ℤ) := hY_other _ _ (Or.inr ⟨hzx, hzy⟩)
  have hΔp1 : Δ p = ((Y i x : ℤ) * ((Y u y : ℤ) * (Y j z : ℤ)) -
      (X i x : ℤ) * ((X u y : ℤ) * (X j z : ℤ))) * R := by
    dsimp only [Δ]
    rw [← Finset.prod_mul_prod_compl s₃ (fun c => (Y (p c) c : ℤ)),
        ← Finset.prod_mul_prod_compl s₃ (fun c => (X (p c) c : ℤ)),
        hR1.1, hR1.2, hprod_s3, hprod_s3, hpx, hpz]
    ring
  have hΔp2 : Δ (φ₂ p) = ((Y u x : ℤ) * ((Y i y : ℤ) * (Y j z : ℤ)) -
      (X u x : ℤ) * ((X i y : ℤ) * (X j z : ℤ))) * R := by
    dsimp only [Δ]
    rw [← Finset.prod_mul_prod_compl s₃ (fun c => (Y (φ₂ p c) c : ℤ)),
        ← Finset.prod_mul_prod_compl s₃ (fun c => (X (φ₂ p c) c : ℤ)),
        hR2.1, hR2.2, hprod_s3, hprod_s3]
    simp only [φ₂, Equiv.Perm.mul_apply, swapXY, Equiv.swap_apply_left, Equiv.swap_apply_right,
      hsw_z, hpx, hpz]
    ring
  have hΔp3 : Δ (φ₃ p) = ((Y j x : ℤ) * ((Y u y : ℤ) * (Y i z : ℤ)) -
      (X j x : ℤ) * ((X u y : ℤ) * (X i z : ℤ))) * R := by
    dsimp only [Δ]
    rw [← Finset.prod_mul_prod_compl s₃ (fun c => (Y (φ₃ p c) c : ℤ)),
        ← Finset.prod_mul_prod_compl s₃ (fun c => (X (φ₃ p c) c : ℤ)),
        hR3.1, hR3.2, hprod_s3, hprod_s3]
    simp only [φ₃, Equiv.Perm.mul_apply, swapIJ, hpx, hpz, Equiv.swap_apply_left,
      Equiv.swap_apply_right]
    change ((Y j x : ℤ) * ((Y (swapIJ u) y : ℤ) * (Y i z : ℤ)) * R) -
      ((X j x : ℤ) * ((X (swapIJ u) y : ℤ) * (X i z : ℤ)) * R) = _
    rw [hsw_u]; ring
  have hΔp4 : Δ (φ₄ p) = ((Y u x : ℤ) * ((Y j y : ℤ) * (Y i z : ℤ)) -
      (X u x : ℤ) * ((X j y : ℤ) * (X i z : ℤ))) * R := by
    dsimp only [Δ]
    rw [← Finset.prod_mul_prod_compl s₃ (fun c => (Y (φ₄ p c) c : ℤ)),
        ← Finset.prod_mul_prod_compl s₃ (fun c => (X (φ₄ p c) c : ℤ)),
        hR4.1, hR4.2, hprod_s3, hprod_s3]
    simp only [φ₄, Equiv.Perm.mul_apply, swapXY, swapIJ, Equiv.swap_apply_left,
      Equiv.swap_apply_right, hsw_z, hpx, hpz]
    change ((Y (swapIJ u) x : ℤ) * ((Y j y : ℤ) * (Y i z : ℤ)) * R) -
      ((X (swapIJ u) x : ℤ) * ((X j y : ℤ) * (X i z : ℤ)) * R) = _
    rw [hsw_u]; ring
  have hfour : Δ p + Δ (φ₂ p) + Δ (φ₃ p) + Δ (φ₄ p) =
      ((X u y : ℤ) - (X u x : ℤ)) * ((X i z : ℤ) - (X j z : ℤ)) * R := by
    rw [hΔp1, hΔp2, hΔp3, hΔp4, hY_ix, hY_iy, hY_jx, hY_jy, hY_ux, hY_uy, hY_iz, hY_jz, hiy]
    push_cast; ring
  rw [hfour] at hp_pos
  have hR_pos : 0 < R := by
    rcases lt_or_eq_of_le hR_nn with h | h
    · exact h
    · rw [← h, mul_zero] at hp_pos; exact absurd hp_pos (lt_irrefl 0)
  have hfac_pos : 0 < ((X u y : ℤ) - (X u x : ℤ)) * ((X i z : ℤ) - (X j z : ℤ)) :=
    pos_of_mul_pos_left hp_pos hR_nn
  refine ⟨u, z, p, hui, huj, hzx, hzy, hpx, rfl, hpz, ?_, ?_⟩
  · intro c hcx hcy hcz
    have hc : c ∈ s₃ᶜ := by
      simp [s₃, hcx, hcy, hcz]
    have hne : (X (p c) c : ℤ) ≠ 0 := by
      intro h0
      have hR0 : R = 0 := Finset.prod_eq_zero hc h0
      linarith
    exact Nat.pos_of_ne_zero (by exact_mod_cast hne)
  · rcases mul_pos_iff.mp hfac_pos with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨by omega, by omega⟩
    · exact Or.inr ⟨by omega, by omega⟩

end MincH1

theorem OMA.solution : OMA.R_minc_integer_regular_minimum_permanent_R2_H2_R1_H2_R1.H1 :=
  MincH1.main_H1
