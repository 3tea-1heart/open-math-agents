import OMAReductions.R_aist_complex_grothendieck_constant_R2

/-!
# Reduction of `aist-complex-grothendieck-constant.R2.H2`

Proves unconditionally:
1. `d = 0` is vacuous for `3 ≤ m` (`∑ k : Fin 0, ‖x 0 k‖ ^ 2 = 0 ≠ 1`).
2. `d = 1` satisfies the complex Grothendieck inequality with exact constant `K = 1` by taking
   `s i = starRingEnd ℂ (x i 0)` and `t j = y j 0`.
3. Conjugate-transpose duality reduces arbitrary `(m, n)` with `3 ≤ m, n` to `3 ≤ m ≤ n`.

Splits the remaining `2 ≤ d`, `3 ≤ m ≤ n` problem into:
- `H1`: two-dimensional complex Hilbert space (`d = 2`, `3 ≤ m ≤ n`), and
- `H2`: higher-dimensional complex Hilbert space (`3 ≤ d`, `3 ≤ m ≤ n`).
-/

namespace OMA.R_aist_complex_grothendieck_constant_R2_H2_R1

open scoped BigOperators

private lemma works_dim_zero {m n : ℕ} (hm : 3 ≤ m) (K : ℝ)
    (a : Fin m → Fin n → ℂ) (x : Fin m → Fin 0 → ℂ) (y : Fin n → Fin 0 → ℂ)
    (hx : ∀ i, ∑ k, ‖x i k‖ ^ 2 = 1) :
    ∃ s : Fin m → ℂ, ∃ t : Fin n → ℂ, (∀ i, ‖s i‖ = 1) ∧ (∀ j, ‖t j‖ = 1) ∧
      ‖∑ i, ∑ j, a i j * ∑ k, starRingEnd ℂ (x i k) * y j k‖ ≤
        K * ‖∑ i, ∑ j, a i j * s i * t j‖ := by
  have h0 := hx ⟨0, by omega⟩
  simp at h0

private lemma works_dim_one {m n : ℕ} {K : ℝ} (hK1 : 1 ≤ K)
    (a : Fin m → Fin n → ℂ) (x : Fin m → Fin 1 → ℂ) (y : Fin n → Fin 1 → ℂ)
    (hx : ∀ i, ∑ k, ‖x i k‖ ^ 2 = 1) (hy : ∀ j, ∑ k, ‖y j k‖ ^ 2 = 1) :
    ∃ s : Fin m → ℂ, ∃ t : Fin n → ℂ, (∀ i, ‖s i‖ = 1) ∧ (∀ j, ‖t j‖ = 1) ∧
      ‖∑ i, ∑ j, a i j * ∑ k, starRingEnd ℂ (x i k) * y j k‖ ≤
        K * ‖∑ i, ∑ j, a i j * s i * t j‖ := by
  refine ⟨fun i => starRingEnd ℂ (x i 0), fun j => y j 0, ?_, ?_, ?_⟩
  · intro i
    have hi : ‖x i 0‖ ^ 2 = 1 := by simpa using hx i
    have hnn : 0 ≤ ‖x i 0‖ := norm_nonneg _
    rw [Complex.norm_conj]
    nlinarith
  · intro j
    have hj : ‖y j 0‖ ^ 2 = 1 := by simpa using hy j
    have hnn : 0 ≤ ‖y j 0‖ := norm_nonneg _
    nlinarith
  · have hEq :
        (∑ i, ∑ j, a i j * ∑ k : Fin 1, starRingEnd ℂ (x i k) * y j k) =
        (∑ i, ∑ j, a i j * starRingEnd ℂ (x i 0) * y j 0) := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      simp [mul_assoc]
    rw [hEq]
    have hnn : 0 ≤ ‖∑ i, ∑ j, a i j * starRingEnd ℂ (x i 0) * y j 0‖ := norm_nonneg _
    nlinarith

private lemma works_transpose_local {m n d : ℕ} {K : ℝ}
    (h : ∀ (a' : Fin n → Fin m → ℂ) (x' : Fin n → Fin d → ℂ) (y' : Fin m → Fin d → ℂ),
      (∀ j, ∑ k, ‖x' j k‖ ^ 2 = 1) → (∀ i, ∑ k, ‖y' i k‖ ^ 2 = 1) →
        ∃ s : Fin n → ℂ, ∃ t : Fin m → ℂ, (∀ j, ‖s j‖ = 1) ∧ (∀ i, ‖t i‖ = 1) ∧
          ‖∑ j, ∑ i, a' j i * ∑ k, starRingEnd ℂ (x' j k) * y' i k‖ ≤
            K * ‖∑ j, ∑ i, a' j i * s j * t i‖)
    (a : Fin m → Fin n → ℂ) (x : Fin m → Fin d → ℂ) (y : Fin n → Fin d → ℂ)
    (hx : ∀ i, ∑ k, ‖x i k‖ ^ 2 = 1) (hy : ∀ j, ∑ k, ‖y j k‖ ^ 2 = 1) :
    ∃ s : Fin m → ℂ, ∃ t : Fin n → ℂ, (∀ i, ‖s i‖ = 1) ∧ (∀ j, ‖t j‖ = 1) ∧
      ‖∑ i, ∑ j, a i j * ∑ k, starRingEnd ℂ (x i k) * y j k‖ ≤
        K * ‖∑ i, ∑ j, a i j * s i * t j‖ := by
  obtain ⟨s', t', hs', ht', hle⟩ :=
    h (fun j i => starRingEnd ℂ (a i j)) y x hy hx
  refine ⟨fun i => starRingEnd ℂ (t' i), fun j => starRingEnd ℂ (s' j), ?_, ?_, ?_⟩
  · intro i
    rw [Complex.norm_conj]
    exact ht' i
  · intro j
    rw [Complex.norm_conj]
    exact hs' j
  · have hL :
        ‖∑ i, ∑ j, a i j * ∑ k, starRingEnd ℂ (x i k) * y j k‖ =
        ‖∑ j, ∑ i, starRingEnd ℂ (a i j) * ∑ k, starRingEnd ℂ (y j k) * x i k‖ := by
      rw [← Complex.norm_conj, map_sum, Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm]
    have hR :
        ‖∑ i, ∑ j, a i j * starRingEnd ℂ (t' i) * starRingEnd ℂ (s' j)‖ =
        ‖∑ j, ∑ i, starRingEnd ℂ (a i j) * s' j * t' i‖ := by
      rw [← Complex.norm_conj, map_sum, Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply,
        RingHomCompTriple.comp_apply, RingHom.id_apply]
      ring
    rw [hL, hR]
    exact hle

/-- Complex Grothendieck upper bound in Hilbert dimension `d = 2` for `3 ≤ m ≤ n`. -/
def H1 : Prop :=
  ∃ K : ℝ, K < 1404898554746 / 10 ^ 12 ∧
    ∀ m n : ℕ, 3 ≤ m → m ≤ n →
      ∀ a : Fin m → Fin n → ℂ, ∀ x : Fin m → Fin 2 → ℂ, ∀ y : Fin n → Fin 2 → ℂ,
        (∀ i, ∑ k, ‖x i k‖ ^ 2 = 1) → (∀ j, ∑ k, ‖y j k‖ ^ 2 = 1) →
          ∃ s : Fin m → ℂ, ∃ t : Fin n → ℂ, (∀ i, ‖s i‖ = 1) ∧ (∀ j, ‖t j‖ = 1) ∧
            ‖∑ i, ∑ j, a i j * ∑ k, starRingEnd ℂ (x i k) * y j k‖ ≤
              K * ‖∑ i, ∑ j, a i j * s i * t j‖

/-- Complex Grothendieck upper bound in Hilbert dimension `3 ≤ d` for `3 ≤ m ≤ n`. -/
def H2 : Prop :=
  ∃ K : ℝ, K < 1404898554746 / 10 ^ 12 ∧
    ∀ m n d : ℕ, 3 ≤ m → m ≤ n → 3 ≤ d →
      ∀ a : Fin m → Fin n → ℂ, ∀ x : Fin m → Fin d → ℂ, ∀ y : Fin n → Fin d → ℂ,
        (∀ i, ∑ k, ‖x i k‖ ^ 2 = 1) → (∀ j, ∑ k, ‖y j k‖ ^ 2 = 1) →
          ∃ s : Fin m → ℂ, ∃ t : Fin n → ℂ, (∀ i, ‖s i‖ = 1) ∧ (∀ j, ‖t j‖ = 1) ∧
            ‖∑ i, ∑ j, a i j * ∑ k, starRingEnd ℂ (x i k) * y j k‖ ≤
              K * ‖∑ i, ∑ j, a i j * s i * t j‖

theorem main : H1 → H2 → OMA.R_aist_complex_grothendieck_constant_R2.H2 := by
  rintro ⟨K₁, hK₁_lt, hK₁⟩ ⟨K₂, hK₂_lt, hK₂⟩
  let K : ℝ := max 1 (max K₁ K₂)
  have hK_lt : K < 1404898554746 / 10 ^ 12 :=
    max_lt (by norm_num) (max_lt hK₁_lt hK₂_lt)
  have h1K : (1 : ℝ) ≤ K := le_max_left _ _
  have hK1K : K₁ ≤ K := le_trans (le_max_left _ _) (le_max_right _ _)
  have hK2K : K₂ ≤ K := le_trans (le_max_right _ _) (le_max_right _ _)
  have hord : ∀ m n d : ℕ, 3 ≤ m → m ≤ n →
      ∀ a : Fin m → Fin n → ℂ, ∀ x : Fin m → Fin d → ℂ, ∀ y : Fin n → Fin d → ℂ,
        (∀ i, ∑ k, ‖x i k‖ ^ 2 = 1) → (∀ j, ∑ k, ‖y j k‖ ^ 2 = 1) →
          ∃ s : Fin m → ℂ, ∃ t : Fin n → ℂ, (∀ i, ‖s i‖ = 1) ∧ (∀ j, ‖t j‖ = 1) ∧
            ‖∑ i, ∑ j, a i j * ∑ k, starRingEnd ℂ (x i k) * y j k‖ ≤
              K * ‖∑ i, ∑ j, a i j * s i * t j‖ := by
    intro m n d hm hmn a x y hx hy
    match d with
    | 0 => exact works_dim_zero hm K a x y hx
    | 1 => exact works_dim_one h1K a x y hx hy
    | 2 =>
      obtain ⟨s, t, hs, ht, hle⟩ := hK₁ m n hm hmn a x y hx hy
      exact ⟨s, t, hs, ht, hle.trans (mul_le_mul_of_nonneg_right hK1K (norm_nonneg _))⟩
    | d' + 3 =>
      obtain ⟨s, t, hs, ht, hle⟩ := hK₂ m n (d' + 3) hm hmn (by omega) a x y hx hy
      exact ⟨s, t, hs, ht, hle.trans (mul_le_mul_of_nonneg_right hK2K (norm_nonneg _))⟩
  refine ⟨K, hK_lt, ?_⟩
  intro m n d hm hn a x y hx hy
  by_cases hmn : m ≤ n
  · exact hord m n d hm hmn a x y hx hy
  · exact works_transpose_local (hord n m d hn (by omega)) a x y hx hy

end OMA.R_aist_complex_grothendieck_constant_R2_H2_R1
