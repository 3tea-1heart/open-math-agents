import OMAReductions.R_wp_quantum_unique_ergodicity_conjecture_R3

/-!
# A logarithmic trace moment criterion for quantum limits

In the spectral window [L,2L], damp each entry of the multiplication
matrix by a Gaussian in its energy difference. Every vector in a single
eigenspace retains its quadratic form, including all cross terms in a
multiple eigenspace. Iterated squaring bounds its moment by a trace.
Choosing the moment order comparable to log of the window dimension
absorbs the cost of passing from a normalized trace to one state.

H1 is finite spectral expansion on compact manifolds. H2 is the remaining
high energy estimate, with the damping scale free in each window.
-/

namespace OMA.R_wp_quantum_unique_ergodicity_conjecture_R3_H2_R1

open scoped BigOperators ContDiff Manifold Matrix
open Filter Manifold MeasureTheory Matrix
open OMA.S_wp_quantum_unique_ergodicity_conjecture
  (Coordinates Ambient NegativelyCurved IsInducedVolume IsLaplaceEigenfunction)

noncomputable section

section Moments

variable {N : ℕ}

private lemma square_bound (B : Matrix (Fin N) (Fin N) ℝ) (hs : Bᵀ = B)
    (c : Fin N → ℝ) (hc : ∑ i, c i ^ 2 = 1) :
    (c ⬝ᵥ B *ᵥ c) ^ 2 ≤ c ⬝ᵥ (B * B) *ᵥ c := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ c (B *ᵥ c)
  rw [hc, one_mul] at h
  have hv : c ᵥ* B = B *ᵥ c := by
    simpa only [hs] using vecMul_transpose B c
  rw [← mulVec_mulVec, dotProduct_mulVec c B (B *ᵥ c), hv]
  simpa only [dotProduct, pow_two] using h

private lemma trace_bound (B : Matrix (Fin N) (Fin N) ℝ) (hs : Bᵀ = B)
    (c : Fin N → ℝ) (hc : ∑ i, c i ^ 2 = 1) :
    c ⬝ᵥ (B * B) *ᵥ c ≤ (B * B).trace := by
  have hv : c ᵥ* B = B *ᵥ c := by
    simpa only [hs] using vecMul_transpose B c
  rw [← mulVec_mulVec, dotProduct_mulVec, hv]
  change ∑ i, (B *ᵥ c) i * (B *ᵥ c) i ≤ ∑ i, (B * B) i i
  apply Finset.sum_le_sum
  intro i _
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (B i) c
  rw [hc, mul_one] at h
  rw [← pow_two, Matrix.mul_apply]
  refine h.trans_eq (Finset.sum_congr rfl fun j _ => ?_)
  have hij : B j i = B i j := congrArg (fun A : Matrix (Fin N) (Fin N) ℝ => A i j) hs
  rw [hij, pow_two]

private lemma double_moment (A : Matrix (Fin N) (Fin N) ℝ) (hs : Aᵀ = A)
    (c : Fin N → ℝ) (hc : ∑ i, c i ^ 2 = 1) (k : ℕ) :
    |c ⬝ᵥ A *ᵥ c| ^ (2 ^ (k+1)) ≤ c ⬝ᵥ (A ^ (2 ^ (k+1))) *ᵥ c := by
  induction k with
  | zero =>
    rw [zero_add, pow_one, sq_abs, pow_two A]
    exact square_bound A hs c hc
  | succ k ih =>
    rw [pow_succ 2 (k+1), pow_mul, pow_mul, pow_two (A ^ _)]
    exact (pow_le_pow_left₀ (by positivity) ih 2).trans
      (square_bound _ (by rw [transpose_pow, hs]) c hc)

/-- The least dyadic order at least twice the binary ceiling logarithm,
with order two also covering a one-dimensional window. -/
lemma window_moment_bound (A : Matrix (Fin N) (Fin N) ℝ) (hs : Aᵀ = A)
    (c : Fin N → ℝ) (hc : ∑ i, c i ^ 2 = 1) :
    |c ⬝ᵥ A *ᵥ c| ^ (2 ^ (Nat.clog 2 (Nat.clog 2 N) + 1) : ℕ) ≤ (A ^ (2 ^ (Nat.clog 2 (Nat.clog 2 N) + 1) : ℕ)).trace := by
  refine (double_moment A hs c hc (Nat.clog 2 (Nat.clog 2 N))).trans ?_
  rw [pow_succ 2, pow_mul, pow_two]
  exact trace_bound _ (by rw [transpose_pow, hs]) c hc

lemma individual_bound (A : Matrix (Fin N) (Fin N) ℝ) (hs : Aᵀ = A)
    (c : Fin N → ℝ) (hc : ∑ i, c i ^ 2 = 1) {δ : ℝ} (hd : 0 < δ)
    (ht : (A ^ (2 ^ (Nat.clog 2 (Nat.clog 2 N) + 1) : ℕ)).trace ≤ (N : ℝ) * δ ^ (2 ^ (Nat.clog 2 (Nat.clog 2 N) + 1) : ℕ)) :
    |c ⬝ᵥ A *ᵥ c| ≤ 2 * δ := by
  have hN : N ≤ 2 ^ (2 ^ (Nat.clog 2 (Nat.clog 2 N) + 1) : ℕ) := by
    refine (Nat.le_pow_clog (by decide : 1 < 2) N).trans (Nat.pow_le_pow_right (by decide) ?_)
    exact (Nat.le_pow_clog (by decide : 1 < 2) _).trans
      (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
  have hR : (N : ℝ) ≤ 2 ^ (2 ^ (Nat.clog 2 (Nat.clog 2 N) + 1) : ℕ) := by exact_mod_cast hN
  have h := ((window_moment_bound A hs c hc).trans ht).trans
    (mul_le_mul_of_nonneg_right hR (pow_nonneg hd.le ((2 ^ (Nat.clog 2 (Nat.clog 2 N) + 1) : ℕ))))
  rw [← mul_pow] at h
  by_contra! hbad
  exact h.not_gt (pow_lt_pow_left₀ hbad (by positivity) (by positivity))

end Moments

section Windows

variable {M : Type} [MeasurableSpace M] {N : ℕ}

/-- Multiplication by the test function, averaged with a Gaussian in time.
We use its real spectral multiplier directly. -/
lemma damped_symm (ν : Measure M) (ψ : M → ℝ) (g : Fin N → M → ℝ)
    (s : Fin N → ℝ) (T : ℝ) :
    let A : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j =>
      Real.exp (-(T * (s i - s j)) ^ 2) * ∫ x, ψ x * g i x * g j x ∂ν
    Aᵀ = A := by
  dsimp only
  ext i j
  simp only [transpose_apply, of_apply]
  rw [show (T * (s j - s i)) ^ 2 = (T * (s i - s j)) ^ 2 by ring]
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  ring

variable [TopologicalSpace M] [CompactSpace M] [BorelSpace M]

private lemma expand_pairing (ν : Measure M) [IsFiniteMeasure ν]
    (ψ f : M → ℝ) (hψ : Continuous ψ) (g : Fin N → M → ℝ)
    (hg : ∀ i, Continuous (g i)) (c : Fin N → ℝ)
    (hf : ∀ x, f x = ∑ i, c i * g i x) :
    (∫ x, ψ x * f x ^ 2 ∂ν) =
      ∑ i, ∑ j, c i * c j * ∫ x, ψ x * g i x * g j x ∂ν := by
  let u (i j : Fin N) (x : M) := c i * c j * (ψ x * g i x * g j x)
  have hi (i j : Fin N) : Integrable (u i j) ν :=
    (continuous_const.mul ((hψ.mul (hg i)).mul (hg j))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  calc
    _ = ∫ x, ∑ i, ∑ j, u i j x ∂ν := by
      apply integral_congr_ae
      filter_upwards with x
      rw [hf, pow_two]
      simp only [Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      dsimp [u]
      ring
    _ = _ := by
      rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
      apply Finset.sum_congr rfl
      intro i _
      rw [integral_finsetSum _ (fun j _ => hi i j)]
      exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _

lemma coefficient_norm (ν : Measure M) [IsFiniteMeasure ν] (f : M → ℝ)
    (g : Fin N → M → ℝ) (hg : ∀ i, Continuous (g i)) (c : Fin N → ℝ)
    (hf : ∀ x, f x = ∑ i, c i * g i x)
    (ho : ∀ i j, (∫ x, g i x * g j x ∂ν) = if i = j then 1 else 0)
    (hn : (∫ x, f x ^ 2 ∂ν) = 1) : ∑ i, c i ^ 2 = 1 := by
  have h := expand_pairing ν (fun _ => 1) f continuous_const g hg c hf
  simp only [one_mul, hn, ho] at h
  simpa [pow_two] using h.symm

lemma same_energy (ν : Measure M) [IsFiniteMeasure ν] (ψ f : M → ℝ)
    (hψ : Continuous ψ) (g : Fin N → M → ℝ) (hg : ∀ i, Continuous (g i))
    (s c : Fin N → ℝ) (E T : ℝ) (hf : ∀ x, f x = ∑ i, c i * g i x)
    (hs : ∀ i, c i ≠ 0 → s i = E) :
    let A : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j =>
      Real.exp (-(T * (s i - s j)) ^ 2) * ∫ x, ψ x * g i x * g j x ∂ν
    (∫ x, ψ x * f x ^ 2 ∂ν) = c ⬝ᵥ A *ᵥ c := by
  dsimp only
  rw [expand_pairing ν ψ f hψ g hg c hf]
  simp only [dotProduct, mulVec, of_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases hi : c i = 0
  · simp [hi]
  by_cases hj : c j = 0
  · simp [hj]
  simp [hs i hi, hs j hj]
  ring

end Windows

/-- Finite spectral expansion on compact embedded manifolds, without
a curvature restriction. -/
def H1 : Prop :=
  ∀ (d e : ℕ), 2 ≤ d →
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [CompactSpace M] [ConnectedSpace M] [ChartedSpace (Coordinates d) M]
    [IsManifold (𝓘(ℝ, Coordinates d)) ∞ M] [MeasurableSpace M] [BorelSpace M],
  ∀ embed : M → Ambient e,
    IsSmoothEmbedding (𝓘(ℝ, Coordinates d)) (𝓘(ℝ, Ambient e)) ∞ embed →
  ∀ μ : Measure M, IsInducedVolume (d := d) embed μ →
    0 < μ Set.univ → μ Set.univ < ⊤ →
  ∀ L : ℝ, 0 < L →
    ∃ (N : ℕ) (g : Fin N → M → ℝ) (s : Fin N → ℝ),
      (∀ i, s i ∈ Set.Icc L (2 * L) ∧ IsLaplaceEigenfunction (d := d) embed (g i) (s i)) ∧
        (∀ i j, (∫ x, g i x * g j x ∂((μ Set.univ)⁻¹ • μ)) = if i = j then 1 else 0) ∧
        ∀ E ∈ Set.Icc L (2 * L), ∀ f : M → ℝ, IsLaplaceEigenfunction (d := d) embed f E →
          ∃ c : Fin N → ℝ, (∀ x, f x = ∑ i, c i * g i x) ∧ ∀ i, c i ≠ 0 → s i = E

/-- For a fixed positive-energy observable, a Gaussian time average
has small normalized trace moment in every sufficiently high window.
The moment order depends only on the number of states in the window. -/
def H2 : Prop :=
  ∀ (d e : ℕ), 2 ≤ d →
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [CompactSpace M] [ConnectedSpace M] [ChartedSpace (Coordinates d) M]
    [IsManifold (𝓘(ℝ, Coordinates d)) ∞ M] [MeasurableSpace M] [BorelSpace M],
  ∀ embed : M → Ambient e,
    IsSmoothEmbedding (𝓘(ℝ, Coordinates d)) (𝓘(ℝ, Ambient e)) ∞ embed →
    NegativelyCurved (d := d) embed →
  ∀ μ : Measure M, IsInducedVolume (d := d) embed μ →
    0 < μ Set.univ → μ Set.univ < ⊤ →
  ∀ (ψ : M → ℝ) (lam : ℝ), 0 < lam → IsLaplaceEigenfunction (d := d) embed ψ lam →
  ∀ δ : ℝ, 0 < δ → ∃ L₀ : ℝ, ∀ L ≥ L₀, 0 < L →
  ∀ (N : ℕ) (g : Fin N → M → ℝ) (s : Fin N → ℝ),
    ((∀ i, s i ∈ Set.Icc L (2 * L) ∧ IsLaplaceEigenfunction (d := d) embed (g i) (s i)) ∧
        (∀ i j, (∫ x, g i x * g j x ∂((μ Set.univ)⁻¹ • μ)) = if i = j then 1 else 0) ∧
        ∀ E ∈ Set.Icc L (2 * L), ∀ f : M → ℝ, IsLaplaceEigenfunction (d := d) embed f E →
          ∃ c : Fin N → ℝ, (∀ x, f x = ∑ i, c i * g i x) ∧ ∀ i, c i ≠ 0 → s i = E) →
    ∃ T : ℝ, 0 < T ∧
      let p := (2 ^ (Nat.clog 2 (Nat.clog 2 N) + 1) : ℕ)
      let A : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j =>
        Real.exp (-(T * (s i - s j)) ^ 2) * ∫ x, ψ x * g i x * g j x ∂((μ Set.univ)⁻¹ • μ)
      (A ^ p).trace ≤ (N : ℝ) * δ ^ p

theorem main : H1 → H2 → OMA.R_wp_quantum_unique_ergodicity_conjecture_R3.H2 := by
  intro hspec hmom d e hd M _ _ _ _ _ _ _ _ _ embed hemb hneg μ hvol hpos hfin
    f energy heig henergy hnorm m _ φ hφ hlim ψ lam hlam hψ
  let ν : Measure M := (μ Set.univ)⁻¹ • μ
  have : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    simp only [ν, Measure.smul_apply, smul_eq_mul]
    exact ENNReal.inv_mul_cancel hpos.ne' hfin.ne
  apply tendsto_nhds_unique (hlim ψ hψ.1.continuous)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨L₀, bound⟩ := hmom d e hd M embed hemb hneg μ hvol hpos hfin ψ lam hlam hψ
    (ε / 4) (by positivity)
  obtain ⟨K, hK⟩ := eventually_atTop.mp
    ((henergy.comp hφ.tendsto_atTop).eventually (eventually_ge_atTop (max L₀ 1)))
  refine ⟨K, fun k hk => ?_⟩
  let L := energy (φ k)
  have hL : max L₀ 1 ≤ L := hK k hk
  have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans hL)
  obtain ⟨N, g, s, hw⟩ := hspec d e hd M embed hemb μ hvol hpos hfin L hLpos
  obtain ⟨T, _, ht⟩ := bound L ((le_max_left _ _).trans hL) hLpos N g s hw
  obtain ⟨c, hc, hs⟩ := hw.2.2 L ⟨le_rfl, by linarith⟩ (f (φ k)) (heig (φ k))
  have hg (i) : Continuous (g i) := (hw.1 i).2.1.continuous
  have hn := coefficient_norm ν (f (φ k)) g hg c hc hw.2.1 (hnorm (φ k))
  rw [Real.dist_eq, sub_zero, same_energy ν ψ (f (φ k)) hψ.1.continuous g hg s c L T hc hs]
  exact lt_of_le_of_lt (individual_bound _ (damped_symm ν ψ g s T) c hn
    (show 0 < ε / 4 by positivity) ht) (by linarith)

end

end OMA.R_wp_quantum_unique_ergodicity_conjecture_R3_H2_R1
