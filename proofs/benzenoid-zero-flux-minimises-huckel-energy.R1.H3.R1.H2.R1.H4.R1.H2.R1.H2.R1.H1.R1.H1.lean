import OMAReductions.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1
import Mathlib
/-!
# Exact single physical six-cell shape
Credit: @nlhoahiep (problem), merged reduction authors, @yhay81
(earlier four-cell analytic and sparse determinant method, actual public
proof fd23e019309a3c76add4d9cdb9d6c917a3dc7569), @damred (this proof).

The literal registered physical shape is reindexed by its bipartite graph,
with an explicit spanning
tree gauge and six independent chord phases. The adaptive factored sparse Laurent
determinant and exact integer cosine-gap compensation prove zero-flux
dominance, followed by the Coulson integral comparison of true energies.
-/

section

/-! Coulson integral theorem adapted from @yhay81's public four-cell proof
fd23e019309a3c76add4d9cdb9d6c917a3dc7569. -/
namespace Astra2.BenzenoidFive

open scoped BigOperators
open MeasureTheory Filter Topology

lemma coulson_integrable_and_eq (r : ℝ) :
    IntegrableOn (fun t : ℝ => Real.log (1 + t ^ 2 * r ^ 2) / t ^ 2) (Set.Ioi 0) ∧
    ∫ t in Set.Ioi (0 : ℝ), Real.log (1 + t ^ 2 * r ^ 2) / t ^ 2 = Real.pi * |r| := by
  by_cases hr : r = 0
  · subst hr; simp
  set a : ℝ := |r|
  have ha : 0 < a := abs_pos.mpr hr
  have hsq_eq : r ^ 2 = a ^ 2 := (sq_abs r).symm
  simp_rw [hsq_eq]
  let g : ℝ → ℝ := fun t => if t = 0 then 0 else -Real.log (1 + t ^ 2 * a ^ 2) / t + 2 * a * Real.arctan (a * t)
  let g' : ℝ → ℝ := fun t => Real.log (1 + t ^ 2 * a ^ 2) / t ^ 2
  have hderiv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt g (g' t) t := by
    intro t ht
    have ht0 : t ≠ 0 := ne_of_gt ht
    have hpos : 0 < 1 + t ^ 2 * a ^ 2 := by positivity
    have hd_inner : HasDerivAt (fun x : ℝ => 1 + x ^ 2 * a ^ 2) (2 * t * a ^ 2) t := by
      have h := ((hasDerivAt_pow 2 t).mul_const (a ^ 2)).const_add 1
      simpa [mul_assoc] using h
    have hd_log : HasDerivAt (fun x : ℝ => -Real.log (1 + x ^ 2 * a ^ 2)) (-(2 * t * a ^ 2 / (1 + t ^ 2 * a ^ 2))) t :=
      (hd_inner.log hpos.ne').neg
    have hd_q : HasDerivAt (fun x : ℝ => -Real.log (1 + x ^ 2 * a ^ 2) / x)
        ((-(2 * t * a ^ 2 / (1 + t ^ 2 * a ^ 2)) * t - (-Real.log (1 + t ^ 2 * a ^ 2)) * 1) / t ^ 2) t :=
      hd_log.div (hasDerivAt_id t) ht0
    have hd_at : HasDerivAt (fun x : ℝ => 2 * a * Real.arctan (a * x))
        (2 * a * (1 / (1 + (a * t) ^ 2) * a)) t := by
      have h := ((Real.hasDerivAt_arctan (a * t)).comp t ((hasDerivAt_id t).const_mul a)).const_mul (2 * a)
      simpa [mul_assoc] using h
    have hsum := hd_q.add hd_at
    have hval : (-(2 * t * a ^ 2 / (1 + t ^ 2 * a ^ 2)) * t - (-Real.log (1 + t ^ 2 * a ^ 2)) * 1) / t ^ 2 +
        2 * a * (1 / (1 + (a * t) ^ 2) * a) = g' t := by
      dsimp only [g']
      have hden : 1 + t ^ 2 * a ^ 2 ≠ 0 := hpos.ne'
      have hden' : 1 + (a * t) ^ 2 ≠ 0 := by nlinarith
      field_simp; ring
    rw [hval] at hsum
    exact hsum.congr_of_eventuallyEq (by
      filter_upwards [isOpen_Ioi.mem_nhds ht] with x hx
      simp [g, ne_of_gt (show 0 < x from hx)])
  have hg'_nonneg : ∀ t ∈ Set.Ioi (0 : ℝ), 0 ≤ g' t := by
    intro t ht
    dsimp only [g']
    apply div_nonneg
    · exact Real.log_nonneg (by nlinarith)
    · positivity
  have hcont : ContinuousWithinAt g (Set.Ici 0) 0 := by
    rw [ContinuousWithinAt, show g 0 = 0 by simp [g]]
    have h1 : Tendsto (fun t : ℝ => -Real.log (1 + t ^ 2 * a ^ 2) / t) (𝓝[>] 0) (𝓝 0) := by
      have hb : Tendsto (fun x : ℝ => a ^ 2 * x) (𝓝[>] 0) (𝓝 0) := by
        simpa using (tendsto_id.const_mul (a ^ 2)).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0) (a := 0))
      refine squeeze_zero_norm' ?_ hb
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht_pos : 0 < t := ht
      have hl1 : 0 ≤ Real.log (1 + t ^ 2 * a ^ 2) := Real.log_nonneg (by nlinarith)
      have hl2 : Real.log (1 + t ^ 2 * a ^ 2) ≤ t ^ 2 * a ^ 2 := by
        linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + t ^ 2 * a ^ 2)]
      rw [Real.norm_eq_abs, abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) ht_pos.le)]
      rw [neg_div, neg_neg, div_le_iff₀ ht_pos]
      nlinarith
    have h2 : Tendsto (fun t : ℝ => 2 * a * Real.arctan (a * t)) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous (fun t : ℝ => 2 * a * Real.arctan (a * t)) :=
        continuous_const.mul (Real.continuous_arctan.comp (continuous_const.mul continuous_id))
      simpa using hc.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0) (a := 0))
    have hsum : Tendsto g (𝓝[>] 0) (𝓝 0) := by
      have h0 := h1.add h2
      rw [zero_add] at h0
      exact h0.congr' (by
        filter_upwards [self_mem_nhdsWithin] with t ht
        simp [g, ne_of_gt (show 0 < t from ht)])
    rw [show Set.Ici (0 : ℝ) = {0} ∪ Set.Ioi 0 by ext x; simp [le_iff_lt_or_eq, eq_comm],
      nhdsWithin_union, tendsto_sup]
    refine ⟨?_, hsum⟩; rw [nhdsWithin_singleton]; simpa [g] using tendsto_pure_nhds g 0
  have htop : Tendsto g atTop (𝓝 (Real.pi * a)) := by
    have h1 : Tendsto (fun t : ℝ => -Real.log (1 + t ^ 2 * a ^ 2) / t) atTop (𝓝 0) := by
      have hlo : Tendsto (fun u : ℝ => Real.log u / u ^ (1 / 2 : ℝ)) atTop (𝓝 0) :=
        (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
      refine squeeze_zero_norm' ?_ (by
        have hcomp : Tendsto (fun t : ℝ => Real.log (1 + t ^ 2 * a ^ 2) / (1 + t ^ 2 * a ^ 2) ^ (1 / 2 : ℝ)) atTop (𝓝 0) :=
          hlo.comp (by
            have : Tendsto (fun t : ℝ => t ^ 2 * a ^ 2) atTop atTop :=
              (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_mul_const (by positivity)
            exact Filter.tendsto_atTop_add_const_left _ 1 this)
        simpa using hcomp.const_mul (a + 1))
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
      have ht_pos : 0 < t := by linarith
      have h1pos : 0 < 1 + t ^ 2 * a ^ 2 := by positivity
      have hl : 0 ≤ Real.log (1 + t ^ 2 * a ^ 2) := Real.log_nonneg (by nlinarith)
      rw [Real.norm_eq_abs, abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) ht_pos.le),
        neg_div, neg_neg]
      have hsq : (1 + t ^ 2 * a ^ 2) ^ (2⁻¹ : ℝ) = Real.sqrt (1 + t ^ 2 * a ^ 2) := by
        rw [← one_div, ← Real.sqrt_eq_rpow]
      rw [hsq, mul_div_assoc', div_le_div_iff₀ ht_pos (Real.sqrt_pos.mpr h1pos)]
      have hrt : Real.sqrt (1 + t ^ 2 * a ^ 2) ≤ (a + 1) * t := by
        rw [Real.sqrt_le_iff]
        exact ⟨by positivity, by nlinarith⟩
      exact (mul_le_mul_of_nonneg_left hrt hl).trans_eq (by ring)
    have h2 : Tendsto (fun t : ℝ => 2 * a * Real.arctan (a * t)) atTop (𝓝 (Real.pi * a)) := by
      have ht : Tendsto (fun t : ℝ => Real.arctan (a * t)) atTop (𝓝 (Real.pi / 2)) :=
        (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp (tendsto_id.const_mul_atTop ha)
      have := ht.const_mul (2 * a)
      convert this using 1; ring
    have hsum := h1.add h2
    rw [zero_add] at hsum
    exact hsum.congr' (by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      simp [g, ne_of_gt ht])
  constructor
  · exact integrableOn_Ioi_deriv_of_nonneg hcont hderiv hg'_nonneg htop
  · have := integral_Ioi_of_hasDerivAt_of_nonneg hcont hderiv hg'_nonneg htop
    simpa [g] using this

end Astra2.BenzenoidFive
end

section

/-! Generic Gram determinant energy comparison adapted from @yhay81's actual
public four-cell proof fd23e019309a3c76add4d9cdb9d6c917a3dc7569. -/
namespace Astra2.BenzenoidFive

open scoped BigOperators Matrix ComplexConjugate
open MeasureTheory Filter Topology

noncomputable def spectralAbs {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) : ℝ :=
  (A.charpoly.roots.map fun z => ‖z‖).sum

lemma spectralAbs_reindex_eq {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (e : ι ≃ κ) {A : Matrix ι ι ℂ} {B : Matrix κ κ ℂ}
    (h : Matrix.reindex e.symm e.symm B = A) : spectralAbs B = spectralAbs A := by
  unfold spectralAbs
  rw [← h, Matrix.charpoly_reindex]

lemma spectralAbs_eq_sum_abs_eigenvalues {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    spectralAbs A = ∑ i : ι, |hA.eigenvalues i| := by
  unfold spectralAbs
  rw [hA.roots_charpoly_eq_eigenvalues]
  simp [Multiset.map_map, Complex.norm_real, Real.norm_eq_abs]

lemma det_one_add_sq_hermitian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (t : ℝ) :
    (1 + ((t ^ 2 : ℝ) : ℂ) • (A * A)).det = ∏ i : ι, ((1 + t ^ 2 * (hA.eigenvalues i) ^ 2 : ℝ) : ℂ) := by
  let U : Matrix ι ι ℂ := hA.eigenvectorUnitary
  let V : Matrix ι ι ℂ := star U
  let ev : ι → ℝ := hA.eigenvalues
  have hUV : U * V = 1 := Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have hVU : V * U = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hspec : A = U * Matrix.diagonal (fun i => (ev i : ℂ)) * V := hA.spectral_theorem
  have hsq : A * A = U * Matrix.diagonal (fun i => ((ev i) ^ 2 : ℂ)) * V := by
    calc A * A
        = (U * Matrix.diagonal (fun i => (ev i : ℂ)) * V) * (U * Matrix.diagonal (fun i => (ev i : ℂ)) * V) := by
            nth_rw 1 [hspec]; nth_rw 1 [hspec]
      _ = U * Matrix.diagonal (fun i => (ev i : ℂ)) * (V * U) * Matrix.diagonal (fun i => (ev i : ℂ)) * V := by
            simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun i => (ev i : ℂ)) * Matrix.diagonal (fun i => (ev i : ℂ))) * V := by
            rw [hVU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun i => ((ev i) ^ 2 : ℂ)) * V := by
            rw [Matrix.diagonal_mul_diagonal]; congr 2; ext i; ring
  have hM : (1 : Matrix ι ι ℂ) + ((t ^ 2 : ℝ) : ℂ) • (A * A) =
      U * Matrix.diagonal (fun i => ((1 + t ^ 2 * (ev i) ^ 2 : ℝ) : ℂ)) * V := by
    have h1 : (1 : Matrix ι ι ℂ) = U * (1 : Matrix ι ι ℂ) * V := by rw [Matrix.mul_one, hUV]
    rw [hsq]
    calc (1 : Matrix ι ι ℂ) + ((t ^ 2 : ℝ) : ℂ) • (U * Matrix.diagonal (fun i => ((ev i) ^ 2 : ℂ)) * V)
        = U * (1 : Matrix ι ι ℂ) * V + U * (((t ^ 2 : ℝ) : ℂ) • Matrix.diagonal (fun i => ((ev i) ^ 2 : ℂ))) * V := by
            rw [← h1, Matrix.mul_smul, Matrix.smul_mul]
      _ = U * ((1 : Matrix ι ι ℂ) + ((t ^ 2 : ℝ) : ℂ) • Matrix.diagonal (fun i => ((ev i) ^ 2 : ℂ))) * V := by
            rw [← Matrix.add_mul, ← Matrix.mul_add]
      _ = U * Matrix.diagonal (fun i => ((1 + t ^ 2 * (ev i) ^ 2 : ℝ) : ℂ)) * V := by
            congr 2; ext i j
            by_cases hij : i = j
            · subst hij; simp [Matrix.diagonal_apply]
            · simp [Matrix.diagonal_apply, hij]
  rw [hM, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, hUV, Matrix.det_one, one_mul,
    Matrix.det_diagonal]

lemma det_one_add_mul_conj_re_ge_one {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℂ) (t : ℝ) :
    1 ≤ ((1 : Matrix (Fin m) (Fin m) ℂ) + ((t ^ 2 : ℝ) : ℂ) • (B * Bᴴ)).det.re ∧
    ((1 : Matrix (Fin m) (Fin m) ℂ) + ((t ^ 2 : ℝ) : ℂ) • (B * Bᴴ)).det.im = 0 := by
  have hH : (B * Bᴴ).IsHermitian := Matrix.isHermitian_mul_conjTranspose_self B
  let U : Matrix (Fin m) (Fin m) ℂ := hH.eigenvectorUnitary
  let V : Matrix (Fin m) (Fin m) ℂ := star U
  let ev : Fin m → ℝ := hH.eigenvalues
  have hUV : U * V = 1 := Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hspec : B * Bᴴ = U * Matrix.diagonal (fun i => (ev i : ℂ)) * V := hH.spectral_theorem
  have hM : (1 : Matrix (Fin m) (Fin m) ℂ) + ((t ^ 2 : ℝ) : ℂ) • (B * Bᴴ) =
      U * Matrix.diagonal (fun i => ((1 + t ^ 2 * ev i : ℝ) : ℂ)) * V := by
    have h1 : (1 : Matrix (Fin m) (Fin m) ℂ) = U * (1 : Matrix (Fin m) (Fin m) ℂ) * V := by rw [Matrix.mul_one, hUV]
    calc (1 : Matrix (Fin m) (Fin m) ℂ) + ((t ^ 2 : ℝ) : ℂ) • (B * Bᴴ)
        = U * (1 : Matrix (Fin m) (Fin m) ℂ) * V + U * (((t ^ 2 : ℝ) : ℂ) • Matrix.diagonal (fun i => (ev i : ℂ))) * V := by
            rw [← h1, hspec, Matrix.mul_smul, Matrix.smul_mul]
      _ = U * ((1 : Matrix (Fin m) (Fin m) ℂ) + ((t ^ 2 : ℝ) : ℂ) • Matrix.diagonal (fun i => (ev i : ℂ))) * V := by
            rw [← Matrix.add_mul, ← Matrix.mul_add]
      _ = U * Matrix.diagonal (fun i => ((1 + t ^ 2 * ev i : ℝ) : ℂ)) * V := by
            congr 2; ext i j
            by_cases hij : i = j
            · subst hij; simp [Matrix.diagonal_apply]
            · simp [Matrix.diagonal_apply, hij]
  have hdet : ((1 : Matrix (Fin m) (Fin m) ℂ) + ((t ^ 2 : ℝ) : ℂ) • (B * Bᴴ)).det =
      ((∏ i : Fin m, (1 + t ^ 2 * ev i) : ℝ) : ℂ) := by
    rw [hM, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, hUV, Matrix.det_one, one_mul,
      Matrix.det_diagonal]
    push_cast; rfl
  rw [hdet, Complex.ofReal_re, Complex.ofReal_im]
  refine ⟨?_, rfl⟩
  exact Finset.one_le_prod fun i _ => by
    have := Matrix.eigenvalues_self_mul_conjTranspose_nonneg B i
    nlinarith [sq_nonneg t]

lemma spectralAbs_bipartite_le_of_det_le {m n : ℕ}
    (B₁ B₂ : Matrix (Fin m) (Fin n) ℂ)
    (hdet : ∀ t : ℝ, 0 < t →
      ((1 : Matrix (Fin m) (Fin m) ℂ) + ((t ^ 2 : ℝ) : ℂ) • (B₁ * B₁ᴴ)).det.re ≤
      ((1 : Matrix (Fin m) (Fin m) ℂ) + ((t ^ 2 : ℝ) : ℂ) • (B₂ * B₂ᴴ)).det.re) :
    spectralAbs (Matrix.fromBlocks (0 : Matrix (Fin m) (Fin m) ℂ) B₁ B₁ᴴ (0 : Matrix (Fin n) (Fin n) ℂ)) ≤
    spectralAbs (Matrix.fromBlocks (0 : Matrix (Fin m) (Fin m) ℂ) B₂ B₂ᴴ (0 : Matrix (Fin n) (Fin n) ℂ)) := by
  let H₁ := Matrix.fromBlocks (0 : Matrix (Fin m) (Fin m) ℂ) B₁ B₁ᴴ (0 : Matrix (Fin n) (Fin n) ℂ)
  let H₂ := Matrix.fromBlocks (0 : Matrix (Fin m) (Fin m) ℂ) B₂ B₂ᴴ (0 : Matrix (Fin n) (Fin n) ℂ)
  have hh₁ : H₁.IsHermitian := by
    ext x y; rcases x with i | j <;> rcases y with k | l <;>
      simp [H₁, Matrix.conjTranspose_apply, Matrix.fromBlocks]
  have hh₂ : H₂.IsHermitian := by
    ext x y; rcases x with i | j <;> rcases y with k | l <;>
      simp [H₂, Matrix.conjTranspose_apply, Matrix.fromBlocks]
  have hlog_eq : ∀ (B : Matrix (Fin m) (Fin n) ℂ) (hh : (Matrix.fromBlocks 0 B Bᴴ 0).IsHermitian) (t : ℝ),
      2 * Real.log ((1 : Matrix (Fin m) (Fin m) ℂ) + ((t ^ 2 : ℝ) : ℂ) • (B * Bᴴ)).det.re =
      ∑ i : Fin m ⊕ Fin n, Real.log (1 + t ^ 2 * (hh.eigenvalues i) ^ 2) := by
    intro B hh t
    set H := Matrix.fromBlocks (0 : Matrix (Fin m) (Fin m) ℂ) B Bᴴ (0 : Matrix (Fin n) (Fin n) ℂ)
    have hsq : H * H = Matrix.fromBlocks (B * Bᴴ) 0 0 (Bᴴ * B) := by
      simp [H, Matrix.fromBlocks_multiply]
    have h1 := det_one_add_sq_hermitian hh t
    have h2 : (1 + ((t ^ 2 : ℝ) : ℂ) • (H * H)).det =
        ((1 : Matrix (Fin m) (Fin m) ℂ) + ((t ^ 2 : ℝ) : ℂ) • (B * Bᴴ)).det ^ 2 := by
      rw [hsq]
      have hblk : (1 : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℂ) +
          ((t ^ 2 : ℝ) : ℂ) • Matrix.fromBlocks (B * Bᴴ) 0 0 (Bᴴ * B) =
          Matrix.fromBlocks (1 + ((t ^ 2 : ℝ) : ℂ) • (B * Bᴴ)) 0 0 (1 + ((t ^ 2 : ℝ) : ℂ) • (Bᴴ * B)) := by
        ext x y; rcases x with i | j <;> rcases y with k | l <;> simp [Matrix.fromBlocks, Matrix.one_apply]
      rw [hblk, Matrix.det_fromBlocks_zero₁₂]
      have hcomm := Matrix.det_one_add_mul_comm (((t ^ 2 : ℝ) : ℂ) • Bᴴ) B
      rw [Matrix.smul_mul, Matrix.mul_smul] at hcomm
      rw [hcomm]; exact (sq _).symm
    have hre := det_one_add_mul_conj_re_ge_one B t
    have hd_eq : ((1 : Matrix (Fin m) (Fin m) ℂ) + ((t ^ 2 : ℝ) : ℂ) • (B * Bᴴ)).det.re ^ 2 =
        ∏ i : Fin m ⊕ Fin n, (1 + t ^ 2 * (hh.eigenvalues i) ^ 2) := by
      have hc : (((1 : Matrix (Fin m) (Fin m) ℂ) + ((t ^ 2 : ℝ) : ℂ) • (B * Bᴴ)).det ^ 2).re =
          (∏ i : Fin m ⊕ Fin n, ((1 + t ^ 2 * (hh.eigenvalues i) ^ 2 : ℝ) : ℂ)).re := by
        rw [← h2, h1]
      have hcast : ∏ i : Fin m ⊕ Fin n, ((1 + t ^ 2 * (hh.eigenvalues i) ^ 2 : ℝ) : ℂ) =
          ((∏ i : Fin m ⊕ Fin n, (1 + t ^ 2 * (hh.eigenvalues i) ^ 2) : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast, Complex.ofReal_re] at hc
      rw [sq, Complex.mul_re, hre.2, mul_zero, sub_zero] at hc
      rwa [sq]
    rw [show (2 : ℝ) * Real.log ((1 : Matrix (Fin m) (Fin m) ℂ) + ((t ^ 2 : ℝ) : ℂ) • (B * Bᴴ)).det.re = Real.log (((1 : Matrix (Fin m) (Fin m) ℂ) + ((t ^ 2 : ℝ) : ℂ) • (B * Bᴴ)).det.re ^ 2) by rw [Real.log_pow]; norm_num, hd_eq, Real.log_prod]
    intro i _; positivity
  have hint_eq' : ∀ (B : Matrix (Fin m) (Fin n) ℂ) (hh : (Matrix.fromBlocks 0 B Bᴴ 0).IsHermitian),
      IntegrableOn (fun t : ℝ => (∑ i : Fin m ⊕ Fin n, Real.log (1 + t ^ 2 * (hh.eigenvalues i) ^ 2)) / t ^ 2) (Set.Ioi 0) ∧
      ∫ t in Set.Ioi (0 : ℝ), (∑ i : Fin m ⊕ Fin n, Real.log (1 + t ^ 2 * (hh.eigenvalues i) ^ 2)) / t ^ 2 =
      Real.pi * spectralAbs (Matrix.fromBlocks 0 B Bᴴ 0) := by
    intro B hh
    have heq : (fun t : ℝ => (∑ i : Fin m ⊕ Fin n, Real.log (1 + t ^ 2 * (hh.eigenvalues i) ^ 2)) / t ^ 2) =
        fun t : ℝ => ∑ i : Fin m ⊕ Fin n, Real.log (1 + t ^ 2 * (hh.eigenvalues i) ^ 2) / t ^ 2 := by
      funext t; exact Finset.sum_div _ _ _
    rw [heq]
    refine ⟨integrable_finsetSum _ fun i _ => (coulson_integrable_and_eq (hh.eigenvalues i)).1, ?_⟩
    rw [spectralAbs_eq_sum_abs_eigenvalues hh, Finset.mul_sum, integral_finset_sum]
    · refine Finset.sum_congr rfl fun i _ => (coulson_integrable_and_eq (hh.eigenvalues i)).2
    · intro i _; exact (coulson_integrable_and_eq (hh.eigenvalues i)).1
  have h1 := hint_eq' B₁ hh₁
  have h2 := hint_eq' B₂ hh₂
  have hle : Real.pi * spectralAbs H₁ ≤ Real.pi * spectralAbs H₂ := by
    rw [← h1.2, ← h2.2]
    refine setIntegral_mono_on h1.1 h2.1 measurableSet_Ioi fun t ht => ?_
    rw [← hlog_eq B₁ hh₁ t, ← hlog_eq B₂ hh₂ t]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact Real.log_le_log (by linarith [(det_one_add_mul_conj_re_ge_one B₁ t).1]) (hdet t ht)
  exact le_of_mul_le_mul_left hle Real.pi_pos

end Astra2.BenzenoidFive
end

section

/-! Adapted analytic and symmetry proof from @yhay81's actual public four-cell
proof fd23e019309a3c76add4d9cdb9d6c917a3dc7569, with original credit. -/
namespace Astra2.BenzenoidFive

open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped BigOperators Matrix ComplexConjugate
open MeasureTheory Filter Topology

local instance instDecIsEdge (H : Finset (ℤ × ℤ)) (u v : ℤ × ℤ × Bool) : Decidable (IsEdge H u v) := by
  unfold IsEdge; infer_instance


lemma traceAbs_reindex_eq {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (e : ι ≃ κ) {A : Matrix ι ι ℂ} {B : Matrix κ κ ℂ}
    (h : Matrix.reindex e.symm e.symm B = A) : traceAbs B = traceAbs A :=
  spectralAbs_reindex_eq e h

lemma traceAbs_bipartite_le_of_det_le {m n : ℕ}
    (B₁ B₂ : Matrix (Fin m) (Fin n) ℂ)
    (hdet : ∀ t : ℝ, 0 < t →
      ((1 : Matrix (Fin m) (Fin m) ℂ) + ((t ^ 2 : ℝ) : ℂ) • (B₁ * B₁ᴴ)).det.re ≤
      ((1 : Matrix (Fin m) (Fin m) ℂ) + ((t ^ 2 : ℝ) : ℂ) • (B₂ * B₂ᴴ)).det.re) :
    traceAbs (Matrix.fromBlocks (0 : Matrix (Fin m) (Fin m) ℂ) B₁ B₁ᴴ (0 : Matrix (Fin n) (Fin n) ℂ)) ≤
    traceAbs (Matrix.fromBlocks (0 : Matrix (Fin m) (Fin m) ℂ) B₂ B₂ᴴ (0 : Matrix (Fin n) (Fin n) ℂ)) :=
  spectralAbs_bipartite_le_of_det_le B₁ B₂ hdet

def transCell (dx dy : ℤ) : Equiv.Perm (ℤ × ℤ) where
  toFun c := (c.1 + dx, c.2 + dy)
  invFun c := (c.1 - dx, c.2 - dy)
  left_inv c := by ext <;> simp
  right_inv c := by ext <;> simp

def transVert (dx dy : ℤ) : Equiv.Perm (ℤ × ℤ × Bool) where
  toFun v := (v.1 + dx, v.2.1 + dy, v.2.2)
  invFun v := (v.1 - dx, v.2.1 - dy, v.2.2)
  left_inv v := by rcases v with ⟨a, b, s⟩; simp
  right_inv v := by rcases v with ⟨a, b, s⟩; simp

def swapCell : Equiv.Perm (ℤ × ℤ) where
  toFun c := (c.2, c.1)
  invFun c := (c.2, c.1)
  left_inv c := by rcases c with ⟨a, b⟩; rfl
  right_inv c := by rcases c with ⟨a, b⟩; rfl

def swapVert : Equiv.Perm (ℤ × ℤ × Bool) where
  toFun v := (v.2.1, v.1, v.2.2)
  invFun v := (v.2.1, v.1, v.2.2)
  left_inv v := by rcases v with ⟨a, b, s⟩; rfl
  right_inv v := by rcases v with ⟨a, b, s⟩; rfl

def shearCell : Equiv.Perm (ℤ × ℤ) where
  toFun c := (1 - c.1 - c.2, c.2)
  invFun c := (1 - c.1 - c.2, c.2)
  left_inv c := by rcases c with ⟨a, b⟩; simp; ring
  right_inv c := by rcases c with ⟨a, b⟩; simp; ring

def shearVert : Equiv.Perm (ℤ × ℤ × Bool) where
  toFun v := if v.2.2 then (-v.1 - v.2.1, v.2.1, true) else (-1 - v.1 - v.2.1, v.2.1, false)
  invFun v := if v.2.2 then (-v.1 - v.2.1, v.2.1, true) else (-1 - v.1 - v.2.1, v.2.1, false)
  left_inv v := by rcases v with ⟨a, b, s⟩; cases s <;> simp <;> ring
  right_inv v := by rcases v with ⟨a, b, s⟩; cases s <;> simp <;> ring

def flipCell : Equiv.Perm (ℤ × ℤ) where
  toFun c := (1 - c.1, 1 - c.2)
  invFun c := (1 - c.1, 1 - c.2)
  left_inv c := by rcases c with ⟨a, b⟩; simp
  right_inv c := by rcases c with ⟨a, b⟩; simp

def flipVert : Equiv.Perm (ℤ × ℤ × Bool) where
  toFun v := (-v.1, -v.2.1, !v.2.2)
  invFun v := (-v.1, -v.2.1, !v.2.2)
  left_inv v := by rcases v with ⟨a, b, s⟩; cases s <;> simp
  right_inv v := by rcases v with ⟨a, b, s⟩; cases s <;> simp

lemma cellsOf_trans (dx dy : ℤ) (u : ℤ × ℤ × Bool) :
    cellsOf (transVert dx dy u) = (cellsOf u).image (transCell dx dy) := by
  rcases u with ⟨a, b, s⟩; cases s <;> ext ⟨x, y⟩ <;> simp [cellsOf, transVert, transCell] <;> omega

lemma cellsOf_swap (u : ℤ × ℤ × Bool) :
    cellsOf (swapVert u) = (cellsOf u).image swapCell := by
  rcases u with ⟨a, b, s⟩; cases s <;> ext ⟨x, y⟩ <;> simp [cellsOf, swapVert, swapCell] <;> tauto

lemma cellsOf_shear (u : ℤ × ℤ × Bool) :
    cellsOf (shearVert u) = (cellsOf u).image shearCell := by
  rcases u with ⟨a, b, s⟩; cases s <;> ext ⟨x, y⟩ <;> simp [cellsOf, shearVert, shearCell] <;> omega

lemma cellsOf_flip (u : ℤ × ℤ × Bool) :
    cellsOf (flipVert u) = (cellsOf u).image flipCell := by
  rcases u with ⟨a, b, s⟩; cases s <;> ext ⟨x, y⟩ <;> simp [cellsOf, flipVert, flipCell] <;> omega

lemma mem_corners_iff (c : ℤ × ℤ) (u : ℤ × ℤ × Bool) :
    u ∈ corners c ↔ c ∈ cellsOf u := by
  rcases c with ⟨a, b⟩; rcases u with ⟨x, y, s⟩
  cases s <;> simp [corners, cellsOf] <;> omega

lemma traceAbs_perm_eq (fC : Equiv.Perm (ℤ × ℤ)) (fV : Equiv.Perm (ℤ × ℤ × Bool))
    (hcells : ∀ u, cellsOf (fV u) = (cellsOf u).image fC)
    (H : Finset (ℤ × ℤ)) (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ) :
    traceAbs (hamiltonian (H.image fC) (fun x y => θ (fV.symm x) (fV.symm y))) =
    traceAbs (hamiltonian H θ) := by
  have hmem : ∀ u, u ∈ verts H ↔ fV u ∈ verts (H.image fC) := by
    intro u
    simp only [verts, Finset.mem_biUnion, Finset.mem_image, mem_corners_iff]
    constructor
    · rintro ⟨c, hc, hcu⟩
      exact ⟨fC c, ⟨c, hc, rfl⟩, by rw [hcells u]; exact Finset.mem_image_of_mem fC hcu⟩
    · rintro ⟨_, ⟨c, hc, rfl⟩, hcu⟩
      rw [hcells u] at hcu
      rcases Finset.mem_image.mp hcu with ⟨c', hc', heq⟩
      exact ⟨c, hc, by rwa [fC.injective heq] at hc'⟩
  let e : verts H ≃ verts (H.image fC) := {
    toFun u := ⟨fV u.1, (hmem u.1).mp u.2⟩
    invFun v := ⟨fV.symm v.1, (hmem (fV.symm v.1)).mpr (by simp [v.2])⟩
    left_inv u := Subtype.ext (by simp)
    right_inv v := Subtype.ext (by simp)
  }
  have hedge : ∀ u v, IsEdge (H.image fC) (fV u) (fV v) ↔ IsEdge H u v := by
    intro u v
    have hinter : (cellsOf u).image fC ∩ (cellsOf v).image fC = (cellsOf u ∩ cellsOf v).image fC := by
      ext d; simp only [Finset.mem_inter, Finset.mem_image]
      constructor
      · rintro ⟨⟨a, ha, rfl⟩, ⟨b, hb, hab⟩⟩; exact ⟨a, ⟨ha, by rwa [fC.injective hab] at hb⟩, rfl⟩
      · rintro ⟨a, ⟨ha, hb⟩, rfl⟩; exact ⟨⟨a, ha, rfl⟩, ⟨a, hb, rfl⟩⟩
    simp only [IsEdge, fV.injective.ne_iff, hcells u, hcells v, hinter,
      Finset.card_image_of_injective _ fC.injective]
    constructor
    · rintro ⟨hne, hcard, d, hd, hH⟩
      rcases Finset.mem_image.mp hd with ⟨c, hc, rfl⟩
      rcases Finset.mem_image.mp hH with ⟨c', hc', heq⟩
      exact ⟨hne, hcard, c, hc, by rwa [fC.injective heq] at hc'⟩
    · rintro ⟨hne, hcard, c, hc, hH⟩
      exact ⟨hne, hcard, fC c, Finset.mem_image_of_mem fC hc, Finset.mem_image_of_mem fC hH⟩
  apply traceAbs_reindex_eq e
  ext u v
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, e, Equiv.coe_fn_symm_mk, hamiltonian]
  have h1 : IsEdge (H.image fC) (fV u.1) (fV v.1) ↔ IsEdge H u.1 v.1 := hedge u.1 v.1
  by_cases he : IsEdge H u.1 v.1
  · simp [h1.mpr he, he]
  · simp [mt h1.mp he, he]

lemma cellAdj_of_perm (fC : Equiv.Perm (ℤ × ℤ))
    (hadj : ∀ c d, cellAdj (fC c) (fC d) ↔ cellAdj c d)
    (H : Finset (ℤ × ℤ)) (hconn : (cellGraph.induce (H : Set (ℤ × ℤ))).Connected) :
    (cellGraph.induce ((H.image fC : Finset (ℤ × ℤ)) : Set (ℤ × ℤ))).Connected := by
  have heq : ∀ x y : ℤ × ℤ, cellGraph.Adj (fC x) (fC y) ↔ cellGraph.Adj x y := by
    intro x y
    simp only [cellGraph, SimpleGraph.fromRel_adj, fC.injective.ne_iff, hadj]
  let e : ((H : Set (ℤ × ℤ))) ≃ ((H.image fC : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) := {
    toFun x := ⟨fC x.1, by simp [x.2]⟩
    invFun y := ⟨fC.symm y.1, by
      have hy := y.2
      simp only [Finset.mem_coe, Finset.mem_image] at hy
      rcases hy with ⟨c, hc, heq'⟩
      have : fC.symm y.1 = c := by rw [← heq', Equiv.symm_apply_apply]
      simpa [this] using hc⟩
    left_inv x := Subtype.ext (by simp)
    right_inv y := Subtype.ext (by simp)
  }
  let gIso : cellGraph.induce (H : Set (ℤ × ℤ)) ≃g cellGraph.induce ((H.image fC : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) := {
    toEquiv := e
    map_rel_iff' := by intro x y; exact heq x.1 y.1
  }
  exact hconn.map gIso.toHom gIso.surjective

lemma bound_of_perm (fC : Equiv.Perm (ℤ × ℤ)) (fV : Equiv.Perm (ℤ × ℤ × Bool))
    (hcells : ∀ u, cellsOf (fV u) = (cellsOf u).image fC)
    (H : Finset (ℤ × ℤ))
    (hbound : ∀ θ' : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ, (∀ u v, θ' v u = -θ' u v) →
      traceAbs (hamiltonian (H.image fC) θ') ≤ traceAbs (hamiltonian (H.image fC) fun _ _ => 0))
    (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ) (hskew : ∀ u v, θ v u = -θ u v) :
    traceAbs (hamiltonian H θ) ≤ traceAbs (hamiltonian H fun _ _ => 0) := by
  rw [← traceAbs_perm_eq fC fV hcells H θ, ← traceAbs_perm_eq fC fV hcells H (fun _ _ => 0)]
  exact hbound (fun x y => θ (fV.symm x) (fV.symm y)) (fun x y => hskew _ _)

lemma cellAdj_trans (dx dy : ℤ) (c d : ℤ × ℤ) : cellAdj (transCell dx dy c) (transCell dx dy d) ↔ cellAdj c d := by
  rcases c with ⟨a, b⟩; rcases d with ⟨x, y⟩
  have hsub : (x + dx - (a + dx), y + dy - (b + dy)) = (x - a, y - b) := by ext <;> ring
  simp only [cellAdj, transCell, Equiv.coe_fn_mk, Prod.mk_sub_mk, hsub]

lemma cellAdj_swap (c d : ℤ × ℤ) : cellAdj (swapCell c) (swapCell d) ↔ cellAdj c d := by
  rcases c with ⟨a, b⟩; rcases d with ⟨x, y⟩
  simp only [cellAdj, swapCell, Equiv.coe_fn_mk, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk_sub_mk, Prod.mk.injEq]
  omega

lemma cellAdj_shear (c d : ℤ × ℤ) : cellAdj (shearCell c) (shearCell d) ↔ cellAdj c d := by
  rcases c with ⟨a, b⟩; rcases d with ⟨x, y⟩
  simp only [cellAdj, shearCell, Equiv.coe_fn_mk, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk_sub_mk, Prod.mk.injEq]
  omega

lemma cellAdj_flip (c d : ℤ × ℤ) : cellAdj (flipCell c) (flipCell d) ↔ cellAdj c d := by
  rcases c with ⟨a, b⟩; rcases d with ⟨x, y⟩
  simp only [cellAdj, flipCell, Equiv.coe_fn_mk, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk_sub_mk, Prod.mk.injEq]
  omega



end Astra2.BenzenoidFive
end

section

/- Exact computational Laurent kernel, separated from its real/complex
analytical evaluation proof solely to verify actual integer certificates
under narrow genuine imports. -/
namespace Astra2.BenzenoidSix

abbrev Exp6 := ℤ × ℤ × ℤ × ℤ × ℤ × ℤ
abbrev LPoly := List (ℤ × Exp6)
abbrev UPoly := List (ℕ × LPoly)

inductive Entry
  | zero
  | diag (d : ℤ)
  | off (e : Exp6)
  deriving DecidableEq

def addVec (a b : Exp6) : Exp6 :=
  (a.1 + b.1, a.2.1 + b.2.1, a.2.2.1 + b.2.2.1, a.2.2.2.1 + b.2.2.2.1, a.2.2.2.2.1 + b.2.2.2.2.1, a.2.2.2.2.2 + b.2.2.2.2.2)

def negVec (a : Exp6) : Exp6 :=
  (-a.1, -a.2.1, -a.2.2.1, -a.2.2.2.1, -a.2.2.2.2.1, -a.2.2.2.2.2)

def ltVec (a b : Exp6) : Bool :=
  if a.1 != b.1 then a.1 < b.1
  else if a.2.1 != b.2.1 then a.2.1 < b.2.1
  else if a.2.2.1 != b.2.2.1 then a.2.2.1 < b.2.2.1
  else if a.2.2.2.1 != b.2.2.2.1 then a.2.2.2.1 < b.2.2.2.1
  else if a.2.2.2.2.1 != b.2.2.2.2.1 then a.2.2.2.2.1 < b.2.2.2.2.1
  else a.2.2.2.2.2 < b.2.2.2.2.2

def insertLP (c : ℤ) (v : Exp6) : LPoly → LPoly
  | [] => if c == 0 then [] else [(c, v)]
  | (c', v') :: rest =>
    if v == v' then
      let s := c + c'
      if s == 0 then rest else (s, v') :: rest
    else if ltVec v v' then
      if c == 0 then (c', v') :: rest else (c, v) :: (c', v') :: rest
    else
      (c', v') :: insertLP c v rest

/-- Linear merge of two sorted sparse exact rows. Fuel also makes the
operation structurally recursive on raw integer data. Even for unsorted
inputs the fallback is an exact sum, so semantic correctness is general. -/
def mergeLPFuel : ℕ → LPoly → LPoly → LPoly
  | 0,p,q => p++q
  | _+1,[],q => q
  | _+1,p,[] => p
  | n+1,(c,v)::p,(d,w)::q =>
    if v == w then
      let t := mergeLPFuel n p q
      if c+d == 0 then t else (c+d,v)::t
    else if ltVec v w then (c,v)::mergeLPFuel n p ((d,w)::q)
    else (d,w)::mergeLPFuel n ((c,v)::p) q

def addLP (p q : LPoly) : LPoly := mergeLPFuel (p.length+q.length) p q

def insertUP (k : ℕ) (lp : LPoly) : UPoly → UPoly
  | [] => if lp.isEmpty then [] else [(k, lp)]
  | (k', lp') :: rest =>
    if k == k' then
      let s := addLP lp lp'
      if s.isEmpty then rest else (k', s) :: rest
    else if k < k' then
      if lp.isEmpty then (k', lp') :: rest else (k, lp) :: (k', lp') :: rest
    else
      (k', lp') :: insertUP k lp rest

/-- Linear degree merge, with linear sparse-row merge on equal degrees. -/
def mergeUPFuel : ℕ → UPoly → UPoly → UPoly
  | 0,p,q => p++q
  | _+1,[],q => q
  | _+1,p,[] => p
  | n+1,(k,p)::ps,(l,q)::qs =>
    if k == l then
      let s := addLP p q
      let t := mergeUPFuel n ps qs
      if s.isEmpty then t else (k,s)::t
    else if k<l then (k,p)::mergeUPFuel n ps ((l,q)::qs)
    else (l,q)::mergeUPFuel n ((k,p)::ps) qs

def addUP (p q : UPoly) : UPoly := mergeUPFuel (p.length+q.length) p q

def negUP (p : UPoly) : UPoly :=
  p.map fun (k, lp) => (k, lp.map fun (c, v) => (-c, v))

def shiftScaleUP (sh : ℕ) (sc : ℤ) (e : Exp6) (p : UPoly) : UPoly :=
  if sc == 0 then [] else
  p.map fun (k, lp) => (k + sh, lp.map fun (c, v) => (c * sc, addVec v e))

def mulEntry (e : Entry) (p : UPoly) : UPoly :=
  match e with
  | Entry.zero => []
  | Entry.diag d => addUP p (shiftScaleUP 1 d (0,0,0,0,0,0) p)
  | Entry.off v => shiftScaleUP 1 1 v p

def detAuxGo {m : ℕ} (detRec : List (Fin m) → ℕ → UPoly) (M : Fin m → Fin m → Entry)
    (j : ℕ) (pre : List (Fin m)) : List (Fin m) → UPoly
  | [] => []
  | r :: rest =>
    let tail := detAuxGo detRec M j (pre ++ [r]) rest
    let ent := if hj : j < m then M r ⟨j, hj⟩ else Entry.zero
    match ent with
    | Entry.zero => tail
    | _ =>
      let term := mulEntry ent (detRec (pre ++ rest) (j + 1))
      let signed := if pre.length % 2 == 0 then term else negUP term
      addUP signed tail

def detFuel {m : ℕ} : ℕ → (Fin m → Fin m → Entry) → List (Fin m) → ℕ → UPoly
  | 0, _, _, _ => [(0, [(1, (0,0,0,0,0,0))])]
  | k + 1, M, rows, j => detAuxGo (detFuel k M) M j [] rows


end Astra2.BenzenoidSix
end

section

/-! Sparse determinant engine adapted to six phase coordinates from @yhay81,
actual public blob fd23e019309a3c76add4d9cdb9d6c917a3dc7569. -/
namespace Astra2.BenzenoidSix
open scoped BigOperators Matrix ComplexConjugate

-- ===== Part 3: Sparse determinant & cosine-polynomial engine =====

def dotVec (v : Exp6) (φ : Fin 6 → ℝ) : ℝ :=
  (v.1 : ℝ) * φ 0 + (v.2.1 : ℝ) * φ 1 + (v.2.2.1 : ℝ) * φ 2 + (v.2.2.2.1 : ℝ) * φ 3 + (v.2.2.2.2.1 : ℝ) * φ 4 + (v.2.2.2.2.2 : ℝ) * φ 5

noncomputable def evalLP (φ : Fin 6 → ℝ) : LPoly → ℂ
  | [] => 0
  | (c, v) :: rest => (c : ℂ) * Complex.exp (Complex.I * (dotVec v φ : ℝ)) + evalLP φ rest

noncomputable def evalUP (φ : Fin 6 → ℝ) (u : ℂ) : UPoly → ℂ
  | [] => 0
  | (k, lp) :: rest => u ^ k * evalLP φ lp + evalUP φ u rest

noncomputable def evalEntryOff (φ : Fin 6 → ℝ) : Entry → ℂ
  | Entry.zero => 0
  | Entry.diag d => (d : ℂ)
  | Entry.off e => Complex.exp (Complex.I * (dotVec e φ : ℝ))

noncomputable def evalEntry (φ : Fin 6 → ℝ) (u : ℂ) (e : Entry) : ℂ :=
  match e with
  | Entry.zero => 0
  | Entry.diag d => 1 + u * (d : ℂ)
  | Entry.off v => u * Complex.exp (Complex.I * (dotVec v φ : ℝ))

lemma dotVec_add (a b : Exp6) (φ : Fin 6 → ℝ) :
    dotVec (addVec a b) φ = dotVec a φ + dotVec b φ := by
  simp only [dotVec, addVec]; push_cast; ring

lemma dotVec_neg (a : Exp6) (φ : Fin 6 → ℝ) :
    dotVec (negVec a) φ = -dotVec a φ := by
  simp only [dotVec, negVec]; push_cast; ring

lemma dotVec_zero (φ : Fin 6 → ℝ) : dotVec (0,0,0,0,0,0) φ = 0 := by
  simp [dotVec]

lemma evalLP_insertLP (φ : Fin 6 → ℝ) (c : ℤ) (v : Exp6) (p : LPoly) :
    evalLP φ (insertLP c v p) = (c : ℂ) * Complex.exp (Complex.I * (dotVec v φ : ℝ)) + evalLP φ p := by
  induction p with
  | nil =>
    unfold insertLP
    by_cases hc : c = 0
    · simp [hc, evalLP]
    · simp [hc, evalLP]
  | cons hd tl ih =>
    rcases hd with ⟨c', v'⟩
    unfold insertLP
    by_cases hv : v = v'
    · subst hv
      by_cases hs : c + c' = 0
      · simp [hs, evalLP]
        have : (c : ℂ) + (c' : ℂ) = 0 := by exact_mod_cast hs
        linear_combination -this * Complex.exp (Complex.I * (dotVec v φ : ℝ))
      · simp [hs, evalLP]; push_cast; ring
    · by_cases hlt : ltVec v v' = true
      · by_cases hc : c = 0
        · simp [hv, hlt, hc, evalLP]
        · simp [hv, hlt, hc, evalLP]
      · simp [hv, hlt, evalLP, ih]; ring

lemma evalLP_append_fast (φ : Fin 6 → ℝ) (p q : LPoly) :
    evalLP φ (p++q) = evalLP φ p+evalLP φ q := by
  induction p with
  | nil => simp [evalLP]
  | cons a p ih => rcases a with ⟨c,v⟩; simp [evalLP,ih]; ring

lemma evalLP_mergeLPFuel (φ : Fin 6 → ℝ) (n : ℕ) (p q : LPoly) :
    evalLP φ (mergeLPFuel n p q)=evalLP φ p+evalLP φ q := by
  induction n generalizing p q with
  | zero => exact evalLP_append_fast φ p q
  | succ n ih =>
    cases p with
    | nil => simp [mergeLPFuel,evalLP]
    | cons a p =>
      cases q with
      | nil => simp [mergeLPFuel,evalLP]
      | cons b q =>
        rcases a with ⟨c,v⟩;rcases b with ⟨d,w⟩
        by_cases hv : v=w
        · subst w
          by_cases h : c+d=0
          · simp [mergeLPFuel,h,evalLP,ih]
            have hz : (c:ℂ)+(d:ℂ)=0 := by exact_mod_cast h
            linear_combination -hz*Complex.exp (Complex.I*(dotVec v φ:ℝ))
          · simp [mergeLPFuel,h,evalLP,ih];push_cast;ring
        · by_cases hlt : ltVec v w=true
          · simp [mergeLPFuel,hv,hlt,ih,evalLP];ring
          · simp [mergeLPFuel,hv,hlt,ih,evalLP];ring

lemma evalLP_addLP (φ : Fin 6 → ℝ) (p q : LPoly) :
    evalLP φ (addLP p q) = evalLP φ p + evalLP φ q :=
  evalLP_mergeLPFuel φ _ p q

lemma evalUP_insertUP (φ : Fin 6 → ℝ) (u : ℂ) (k : ℕ) (lp : LPoly) (p : UPoly) :
    evalUP φ u (insertUP k lp p) = u ^ k * evalLP φ lp + evalUP φ u p := by
  induction p with
  | nil =>
    unfold insertUP
    cases lp with
    | nil => simp [evalUP, evalLP]
    | cons hd tl => simp [evalUP]
  | cons hd tl ih =>
    rcases hd with ⟨k', lp'⟩
    unfold insertUP
    by_cases hk : k = k'
    · subst hk
      cases hs : addLP lp lp' with
      | nil =>
        have h0 : evalLP φ lp + evalLP φ lp' = 0 := by
          rw [← evalLP_addLP, hs]; rfl
        simp [hs, evalUP]
        linear_combination -u ^ k * h0
      | cons hd' tl' =>
        have h0 : evalLP φ (hd' :: tl') = evalLP φ lp + evalLP φ lp' := by
          rw [← hs, evalLP_addLP]
        simp [hs, evalUP, h0]; ring
    · by_cases hlt : k < k'
      · cases lp with
        | nil => simp [hk, hlt, evalUP, evalLP]
        | cons hd' tl' => simp [hk, hlt, evalUP]
      · simp [hk, hlt, evalUP, ih]; ring

lemma evalUP_append_fast (φ : Fin 6 → ℝ) (u : ℂ) (p q : UPoly) :
    evalUP φ u (p++q)=evalUP φ u p+evalUP φ u q := by
  induction p with
  | nil => simp [evalUP]
  | cons a p ih => rcases a with ⟨k,lp⟩; simp [evalUP,ih];ring

lemma evalUP_mergeUPFuel (φ : Fin 6 → ℝ) (u : ℂ) (n : ℕ) (p q : UPoly) :
    evalUP φ u (mergeUPFuel n p q)=evalUP φ u p+evalUP φ u q := by
  induction n generalizing p q with
  | zero => exact evalUP_append_fast φ u p q
  | succ n ih =>
    cases p with
    | nil => simp [mergeUPFuel,evalUP]
    | cons a p =>
      cases q with
      | nil => simp [mergeUPFuel,evalUP]
      | cons b q =>
        rcases a with ⟨k,lp⟩;rcases b with ⟨l,lq⟩
        by_cases hk : k=l
        · subst l
          cases hs : addLP lp lq with
          | nil =>
            have h0 : evalLP φ lp+evalLP φ lq=0 := by rw [←evalLP_addLP,hs];rfl
            simp [mergeUPFuel,hs,evalUP,ih]
            linear_combination -u^k*h0
          | cons a t =>
            have h0 : evalLP φ (a::t)=evalLP φ lp+evalLP φ lq := by rw [←hs,evalLP_addLP]
            simp [mergeUPFuel,hs,evalUP,ih,h0];ring
        · by_cases hlt : k<l
          · simp [mergeUPFuel,hk,hlt,evalUP,ih];ring
          · simp [mergeUPFuel,hk,hlt,evalUP,ih];ring

lemma evalUP_addUP (φ : Fin 6 → ℝ) (u : ℂ) (p q : UPoly) :
    evalUP φ u (addUP p q) = evalUP φ u p + evalUP φ u q :=
  evalUP_mergeUPFuel φ u _ p q

lemma evalLP_neg (φ : Fin 6 → ℝ) (p : LPoly) :
    evalLP φ (p.map fun (c, v) => (-c, v)) = -evalLP φ p := by
  induction p with
  | nil => simp [evalLP]
  | cons hd tl ih => rcases hd with ⟨c, v⟩; simp [evalLP, ih]; ring

lemma evalUP_negUP (φ : Fin 6 → ℝ) (u : ℂ) (p : UPoly) :
    evalUP φ u (negUP p) = -evalUP φ u p := by
  unfold negUP
  induction p with
  | nil => simp [evalUP]
  | cons hd tl ih => rcases hd with ⟨k, lp⟩; simp [evalUP, evalLP_neg, ih]; ring

lemma evalLP_shiftScale (φ : Fin 6 → ℝ) (sc : ℤ) (e : Exp6) (p : LPoly) :
    evalLP φ (p.map fun (c, v) => (c * sc, addVec v e)) =
    (sc : ℂ) * Complex.exp (Complex.I * (dotVec e φ : ℝ)) * evalLP φ p := by
  induction p with
  | nil => simp [evalLP]
  | cons hd tl ih =>
    rcases hd with ⟨c, v⟩
    simp only [List.map_cons, evalLP, ih, dotVec_add, Complex.ofReal_add, mul_add, Complex.exp_add]
    push_cast; ring

lemma evalUP_shiftScaleUP (φ : Fin 6 → ℝ) (u : ℂ) (sh : ℕ) (sc : ℤ) (e : Exp6) (p : UPoly) :
    evalUP φ u (shiftScaleUP sh sc e p) =
    u ^ sh * ((sc : ℂ) * Complex.exp (Complex.I * (dotVec e φ : ℝ))) * evalUP φ u p := by
  unfold shiftScaleUP
  by_cases hsc : sc = 0
  · simp [hsc, evalUP]
  · simp only [beq_iff_eq, hsc, ↓reduceIte]
    induction p with
    | nil => simp [evalUP]
    | cons hd tl ih =>
      rcases hd with ⟨k, lp⟩
      simp only [List.map_cons, evalUP, evalLP_shiftScale, ih, pow_add]
      ring

lemma evalUP_mulEntry (φ : Fin 6 → ℝ) (u : ℂ) (e : Entry) (p : UPoly) :
    evalUP φ u (mulEntry e p) = evalEntry φ u e * evalUP φ u p := by
  cases e with
  | zero => simp [mulEntry, evalUP, evalEntry]
  | diag d =>
    simp [mulEntry, evalUP_addUP, evalUP_shiftScaleUP, evalEntry, dotVec_zero]
    ring
  | off v =>
    simp [mulEntry, evalUP_shiftScaleUP, evalEntry]


lemma detAuxGo_eval {m : ℕ} (detRec : List (Fin m) → ℕ → UPoly) (M : Fin m → Fin m → Entry)
    (φ : Fin 6 → ℝ) (u : ℂ) (j : ℕ) (pre cur : List (Fin m)) :
    evalUP φ u (detAuxGo detRec M j pre cur) =
    ∑ a : Fin cur.length,
      (-1 : ℂ) ^ (pre.length + a.val) *
      (if hj : j < m then evalEntry φ u (M (cur.get a) ⟨j, hj⟩) else 0) *
      evalUP φ u (detRec (pre ++ cur.eraseIdx a.val) (j + 1)) := by
  induction cur generalizing pre with
  | nil => simp [detAuxGo, evalUP]
  | cons r rs ih =>
    simp only [detAuxGo]
    have hsum := Fin.sum_univ_succ (n := rs.length) (fun a : Fin (rs.length + 1) =>
      (-1 : ℂ) ^ (pre.length + a.val) *
      (if hj : j < m then evalEntry φ u (M ((r :: rs).get a) ⟨j, hj⟩) else 0) *
      evalUP φ u (detRec (pre ++ (r :: rs).eraseIdx a.val) (j + 1)))
    change _ = ∑ a : Fin (rs.length + 1), _
    rw [hsum]
    have hih := ih (pre ++ [r])
    have htail :
        (∑ a : Fin rs.length,
          (-1 : ℂ) ^ ((pre ++ [r]).length + a.val) *
          (if hj : j < m then evalEntry φ u (M (rs.get a) ⟨j, hj⟩) else 0) *
          evalUP φ u (detRec ((pre ++ [r]) ++ rs.eraseIdx a.val) (j + 1))) =
        (∑ a : Fin rs.length,
          (-1 : ℂ) ^ (pre.length + a.succ.val) *
          (if hj : j < m then evalEntry φ u (M ((r :: rs).get a.succ) ⟨j, hj⟩) else 0) *
          evalUP φ u (detRec (pre ++ (r :: rs).eraseIdx a.succ.val) (j + 1))) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      simp [List.length_append, List.eraseIdx_cons_succ, List.append_assoc, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
    rw [htail] at hih
    have hhead :
        (-1 : ℂ) ^ (pre.length + (0 : Fin (rs.length + 1)).val) *
        (if hj : j < m then evalEntry φ u (M ((r :: rs).get 0) ⟨j, hj⟩) else 0) *
        evalUP φ u (detRec (pre ++ (r :: rs).eraseIdx (0 : Fin (rs.length + 1)).val) (j + 1)) =
        (if pre.length % 2 == 0 then 1 else -1) *
        (if hj : j < m then evalEntry φ u (M r ⟨j, hj⟩) else 0) *
        evalUP φ u (detRec (pre ++ rs) (j + 1)) := by
      simp only [Fin.val_zero, add_zero, List.get_eq_getElem, List.getElem_cons_zero, List.eraseIdx_zero, List.tail_cons]
      rcases Nat.mod_two_eq_zero_or_one pre.length with h | h
      · simp [h, (Nat.even_iff.mpr h).neg_one_pow]
      · simp [h, (Nat.odd_iff.mpr h).neg_one_pow]
    rw [hhead]
    set ent := if hj : j < m then M r ⟨j, hj⟩ else Entry.zero
    have hent : (if hj : j < m then evalEntry φ u (M r ⟨j, hj⟩) else 0) = evalEntry φ u ent := by
      dsimp only [ent]; split_ifs <;> simp [evalEntry]
    rw [hent]
    cases ent with
    | zero => simp [evalEntry, hih]
    | diag d =>
      simp only [evalUP_addUP, hih]
      by_cases hp : pre.length % 2 == 0
      · simp [hp, evalUP_mulEntry]
      · simp [hp, evalUP_negUP, evalUP_mulEntry]
    | off v =>
      simp only [evalUP_addUP, hih]
      by_cases hp : pre.length % 2 == 0
      · simp [hp, evalUP_mulEntry]
      · simp [hp, evalUP_negUP, evalUP_mulEntry]

lemma detFuel_eval {m : ℕ} (k : ℕ) (M : Fin m → Fin m → Entry) (φ : Fin 6 → ℝ) (u : ℂ) :
    ∀ (rows : List (Fin m)) (j : ℕ) (hlen : rows.length = k) (hj : j + k = m),
      evalUP φ u (detFuel k M rows j) =
      (Matrix.of fun (a b : Fin k) =>
        evalEntry φ u (M (rows.get (a.cast hlen.symm)) ⟨j + b.val, by omega⟩)).det := by
  induction k with
  | zero =>
    intro rows j hlen hj
    have hr : rows = [] := List.eq_nil_of_length_eq_zero hlen
    subst hr
    simp [detFuel, evalUP, evalLP, dotVec_zero, Matrix.det_isEmpty]
  | succ k ih =>
    intro rows j hlen hj
    rw [detFuel, detAuxGo_eval]
    simp only [List.nil_append, List.length_nil, zero_add]
    have hdet := Matrix.det_succ_column_zero (Matrix.of fun (a b : Fin (k + 1)) =>
      evalEntry φ u (M (rows.get (a.cast hlen.symm)) ⟨j + b.val, by omega⟩))
    rw [hdet]
    refine Fintype.sum_equiv (finCongr hlen) _ _ fun a => ?_
    have hlen' : rows.length = k + 1 := hlen
    have ha_lt : a.val < rows.length := a.isLt
    have hsub_len : (rows.eraseIdx a.val).length = k := by
      rw [List.length_eraseIdx_of_lt ha_lt]; omega
    have hih := ih (rows.eraseIdx a.val) (j + 1) hsub_len (by omega)
    rw [hih]
    have hjlt : j < m := by omega
    simp only [hjlt, ↓reduceDIte, finCongr_apply, Fin.val_cast, Matrix.of_apply]
    have hrow : rows.get a = rows.get ((finCongr hlen' a).cast hlen'.symm) := by
      congr 1
    rw [hrow]
    congr 1
    congr 1
    ext r c
    simp only [Matrix.submatrix_apply, Matrix.of_apply, Fin.val_succ, add_assoc, Nat.add_comm 1 c.val]
    have hget : (rows.eraseIdx a.val).get (r.cast hsub_len.symm) =
        rows.get (((finCongr hlen' a).succAbove r).cast hlen'.symm) := by
      simp only [List.get_eq_getElem, Fin.val_cast, finCongr_apply]
      rw [List.getElem_eraseIdx]
      simp only [Fin.succAbove]
      by_cases hlt : r.val < a.val
      · have hlt' : r.castSucc < a.cast hlen' := by simp [Fin.lt_def, hlt]
        simp [hlt, hlt']
      · have hlt' : ¬ r.castSucc < a.cast hlen' := by simp [Fin.lt_def, hlt]
        simp [hlt, hlt']
    rw [hget]; rfl

lemma detFuel_eq_det {m : ℕ} (M : Fin m → Fin m → Entry) (φ : Fin 6 → ℝ) (u : ℂ)
    (A : Matrix (Fin m) (Fin m) ℂ)
    (hdiag : ∀ i : Fin m, ∃ d, M i i = Entry.diag d)
    (hno_diag : ∀ i k : Fin m, ∀ d, M i k = Entry.diag d → i = k)
    (hA : ∀ i k : Fin m, A i k = evalEntryOff φ (M i k)) :
    evalUP φ u (detFuel m M (List.finRange m) 0) =
    ((1 : Matrix (Fin m) (Fin m) ℂ) + u • A).det := by
  have hlen : (List.finRange m).length = m := List.length_finRange
  rw [detFuel_eval m M φ u (List.finRange m) 0 hlen (by omega)]
  congr 1
  ext i k
  simp only [Matrix.of_apply, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
    zero_add, List.get_eq_getElem, List.getElem_finRange, Fin.val_cast, Fin.cast_mk, hA i k]
  by_cases hik : i = k
  · subst hik
    have hdi : ∃ d, M i i = Entry.diag d := hdiag i
    obtain ⟨d, hd⟩ := hdi
    simp [hd, evalEntry, evalEntryOff]
  · cases hM : M i k with
    | zero => simp [evalEntry, evalEntryOff, hik]
    | diag d => exact (hik (hno_diag i k d hM)).elim
    | off v => simp [evalEntry, evalEntryOff, hik]

noncomputable def evalLPR (φ : Fin 6 → ℝ) : LPoly → ℝ
  | [] => 0
  | (c, v) :: rest => (c : ℝ) * Real.cos (dotVec v φ) + evalLPR φ rest

noncomputable def evalUPR (φ : Fin 6 → ℝ) (p : UPoly) (x : ℝ) : ℝ :=
  match p with
  | [] => 0
  | (k, lp) :: rest => x ^ k * evalLPR φ lp + evalUPR φ rest x

lemma evalLP_re (φ : Fin 6 → ℝ) (lp : LPoly) :
    (evalLP φ lp).re = evalLPR φ lp := by
  induction lp with
  | nil => simp [evalLP, evalLPR]
  | cons hd tl ih =>
    rcases hd with ⟨c, v⟩
    simp only [evalLP, evalLPR, Complex.add_re, ih]
    have h1 : Complex.exp (Complex.I * (dotVec v φ : ℂ)) =
        Complex.cos (dotVec v φ : ℂ) + Complex.sin (dotVec v φ : ℂ) * Complex.I := by
      rw [mul_comm, Complex.exp_mul_I]
    rw [show (c : ℂ) * Complex.exp (Complex.I * (dotVec v φ : ℂ)) =
        ((c : ℝ) : ℂ) * Complex.exp (Complex.I * (dotVec v φ : ℂ)) by push_cast; rfl]
    rw [Complex.re_ofReal_mul, h1, Complex.add_re, Complex.mul_I_re]
    simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]

lemma evalUP_re (φ : Fin 6 → ℝ) (p : UPoly) (x : ℝ) :
    (evalUP φ (x : ℂ) p).re = evalUPR φ p x := by
  induction p with
  | nil => simp [evalUP, evalUPR]
  | cons hd tl ih =>
    rcases hd with ⟨k, lp⟩
    simp only [evalUP, evalUPR, Complex.add_re, ih]
    rw [show (x : ℂ) ^ k = ((x ^ k : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul, evalLP_re]

lemma evalUPR_le_of_rows (φ : Fin 6 → ℝ) (p : UPoly) (x : ℝ) (hx : 0 ≤ x)
    (h : ∀ q ∈ p, evalLPR φ q.2 ≤ evalLPR (fun _ => 0) q.2) :
    evalUPR φ p x ≤ evalUPR (fun _ => 0) p x := by
  induction p with
  | nil => simp [evalUPR]
  | cons hd tl ih =>
    simp only [evalUPR]
    apply add_le_add
    · exact mul_le_mul_of_nonneg_left (h hd (List.mem_cons_self ..)) (pow_nonneg hx _)
    · exact ih fun q hq => h q (List.mem_cons_of_mem _ hq)


end Astra2.BenzenoidSix
end

section

namespace Astra2.BenzenoidSix

def zeroVec : Exp6 := (0,0,0,0,0,0)

def gapCanon (v : Exp6) : Exp6 :=
  if ltVec v zeroVec then negVec v else v

def normGapSlow : LPoly → LPoly
  | [] => []
  | (c,v)::tl =>
    if v=zeroVec then normGapSlow tl else insertLP c (gapCanon v) (normGapSlow tl)

/-- Balanced normalization of the actual cosine gap rows, with a
semantically exact structural fallback. Each leaf canonicalizes its true
phase, and linear merge combines distinct coefficient supports. -/
def normGapFuel : ℕ → LPoly → LPoly
  | 0,p => normGapSlow p
  | _+1,[] => []
  | _+1,[(c,v)] => if v=zeroVec ∨ c=0 then [] else [(c,gapCanon v)]
  | n+1,a::b::tl =>
    let p := a::b::tl
    let k := p.length/2
    addLP (normGapFuel n (p.take k)) (normGapFuel n (p.drop k))

def normGapLP (p : LPoly) : LPoly := normGapFuel p.length p

abbrev CompList := List (ℕ × Exp6 × Exp6)
abbrev Residual := List (ℕ × Exp6)
abbrev CertRow := CompList × Residual

def compLP : CompList → Residual → LPoly
  | [], R => R.map fun (c,v) => ((c:ℤ),v)
  | (c,a,b)::cs, R =>
    (2*(c:ℤ),a)::(2*(c:ℤ),b)::(-(c:ℤ),addVec a b)::compLP cs R

def normUP (p : UPoly) : List LPoly := p.map fun r => normGapLP r.2

def normCert (C : List CertRow) : List LPoly :=
  C.map fun r => normGapLP (compLP r.1 r.2)


/-- A concrete decidable equality on the actual finite integer Laurent rows.
This explicit structural decision avoids polymorphic instance-search failure. -/
def lpDecEq : (a b : LPoly) → Decidable (a=b)
  | [], [] => isTrue rfl
  | a::as, [] => isFalse (by simp)
  | [], b::bs => isFalse (by simp)
  | a::as, b::bs =>
    if hab : a=b then
      match lpDecEq as bs with
      | isTrue h => isTrue (by rw [hab,h])
      | isFalse h => isFalse (fun e => h (List.cons.inj e).2)
    else isFalse (fun e => hab (List.cons.inj e).1)
/-- Concrete structural decision for the outer polynomial table. -/
def upDecEq : (a b : UPoly) → Decidable (a=b)
  | [], [] => isTrue rfl
  | a::as, [] => isFalse (by simp)
  | [], b::bs => isFalse (by simp)
  | a::as, b::bs =>
    letI : DecidableEq LPoly := lpDecEq
    if hab : a=b then
      match upDecEq as bs with
      | isTrue h => isTrue (by rw [hab,h])
      | isFalse h => isFalse (fun e => h (List.cons.inj e).2)
    else isFalse (fun e => hab (List.cons.inj e).1)

end Astra2.BenzenoidSix
end

section

namespace Astra2.BenzenoidSix

lemma one_sub_cos_add_le_narrow (a b : ℝ) :
    1 - Real.cos (a + b) ≤ 2 * (1 - Real.cos a) + 2 * (1 - Real.cos b) := by
  have h1 : 1 - Real.cos (a + b) = 2 * Real.sin ((a + b) / 2) ^ 2 := by
    have := Real.cos_two_mul ((a + b) / 2)
    have hsq := Real.sin_sq_add_cos_sq ((a + b) / 2)
    rw [show 2 * ((a + b) / 2) = a + b by ring] at this
    linarith
  have h2 : 1 - Real.cos a = 2 * Real.sin (a / 2) ^ 2 := by
    have := Real.cos_two_mul (a / 2)
    have hsq := Real.sin_sq_add_cos_sq (a / 2)
    rw [show 2 * (a / 2) = a by ring] at this
    linarith
  have h3 : 1 - Real.cos b = 2 * Real.sin (b / 2) ^ 2 := by
    have := Real.cos_two_mul (b / 2)
    have hsq := Real.sin_sq_add_cos_sq (b / 2)
    rw [show 2 * (b / 2) = b by ring] at this
    linarith
  rw [h1, h2, h3, show (a + b) / 2 = a / 2 + b / 2 by ring, Real.sin_add]
  nlinarith [sq_nonneg (Real.sin (a / 2) * Real.cos (b / 2) - Real.cos (a / 2) * Real.sin (b / 2)),
    sq_nonneg (Real.sin (a / 2)), sq_nonneg (Real.sin (b / 2)),
    Real.cos_sq_le_one (a / 2), Real.cos_sq_le_one (b / 2)]



noncomputable def gap (φ : Fin 6 → ℝ) (v : Exp6) : ℝ :=
  1 - Real.cos (dotVec v φ)

lemma gap_nonneg (φ : Fin 6 → ℝ) (v : Exp6) : 0 ≤ gap φ v :=
  sub_nonneg.mpr (Real.cos_le_one _)

lemma gap_zero (φ : Fin 6 → ℝ) : gap φ zeroVec = 0 := by
  simp [gap,zeroVec,dotVec_zero]

lemma gap_neg (φ : Fin 6 → ℝ) (v : Exp6) : gap φ (negVec v) = gap φ v := by
  simp [gap,dotVec_neg,Real.cos_neg]

lemma gap_add (φ : Fin 6 → ℝ) (a b : Exp6) :
    gap φ (addVec a b) ≤ 2*gap φ a + 2*gap φ b := by
  simpa [gap,dotVec_add] using one_sub_cos_add_le_narrow (dotVec a φ) (dotVec b φ)

noncomputable def evalGap (φ : Fin 6 → ℝ) : LPoly → ℝ
  | [] => 0
  | (c,v)::tl => (c:ℝ)*gap φ v + evalGap φ tl

lemma evalGap_insertLP (φ : Fin 6 → ℝ) (c : ℤ) (v : Exp6) (p : LPoly) :
    evalGap φ (insertLP c v p) = (c:ℝ)*gap φ v + evalGap φ p := by
  induction p with
  | nil =>
    unfold insertLP
    by_cases hc : c=0
    · simp [hc,evalGap]
    · simp [hc,evalGap]
  | cons hd tl ih =>
    rcases hd with ⟨c',v'⟩
    unfold insertLP
    by_cases hv : v=v'
    · subst hv
      by_cases hs : c+c'=0
      · simp [hs,evalGap]
        have H : (c:ℝ)+(c':ℝ)=0 := by exact_mod_cast hs
        linear_combination -H * gap φ v
      · simp [hs,evalGap];push_cast;ring
    · by_cases hlt : ltVec v v'=true
      · by_cases hc : c=0
        · simp [hv,hlt,hc,evalGap]
        · simp [hv,hlt,hc,evalGap]
      · simp [hv,hlt,evalGap,ih];ring

lemma gapCanon_eq (φ : Fin 6 → ℝ) (v : Exp6) :
    gap φ (gapCanon v)=gap φ v := by
  unfold gapCanon
  split_ifs
  · exact gap_neg _ _
  · rfl

lemma evalGap_normSlow (φ : Fin 6 → ℝ) (p : LPoly) :
    evalGap φ (normGapSlow p)=evalGap φ p := by
  induction p with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨c,v⟩
    by_cases hv : v=zeroVec
    · simp [normGapSlow,hv,evalGap,gap_zero,ih]
    · simp [normGapSlow,hv,evalGap_insertLP,gapCanon_eq,evalGap,ih]

lemma evalGap_append_fast (φ : Fin 6 → ℝ) (p q : LPoly) :
    evalGap φ (p++q)=evalGap φ p+evalGap φ q := by
  induction p with
  | nil => simp [evalGap]
  | cons a p ih => rcases a with ⟨c,v⟩;simp [evalGap,ih];ring

lemma evalGap_mergeLPFuel (φ : Fin 6 → ℝ) (n : ℕ) (p q : LPoly) :
    evalGap φ (mergeLPFuel n p q)=evalGap φ p+evalGap φ q := by
  induction n generalizing p q with
  | zero => exact evalGap_append_fast φ p q
  | succ n ih =>
    cases p with
    | nil => simp [mergeLPFuel,evalGap]
    | cons a p =>
      cases q with
      | nil => simp [mergeLPFuel,evalGap]
      | cons b q =>
        rcases a with ⟨c,v⟩;rcases b with ⟨d,w⟩
        by_cases hv : v=w
        · subst w
          by_cases h : c+d=0
          · simp [mergeLPFuel,h,evalGap,ih]
            have hz : (c:ℝ)+(d:ℝ)=0 := by exact_mod_cast h
            linear_combination -hz*gap φ v
          · simp [mergeLPFuel,h,evalGap,ih];push_cast;ring
        · by_cases hlt : ltVec v w=true
          · simp [mergeLPFuel,hv,hlt,ih,evalGap];ring
          · simp [mergeLPFuel,hv,hlt,ih,evalGap];ring

lemma evalGap_addLP_fast (φ : Fin 6 → ℝ) (p q : LPoly) :
    evalGap φ (addLP p q)=evalGap φ p+evalGap φ q :=
  evalGap_mergeLPFuel φ _ p q

lemma evalGap_normFuel (φ : Fin 6 → ℝ) (n : ℕ) (p : LPoly) :
    evalGap φ (normGapFuel n p)=evalGap φ p := by
  induction n generalizing p with
  | zero => exact evalGap_normSlow φ p
  | succ n ih =>
    cases p with
    | nil => rfl
    | cons a p =>
      cases p with
      | nil =>
        rcases a with ⟨c,v⟩
        by_cases hv : v=zeroVec
        · simp [normGapFuel,hv,evalGap,gap_zero]
        · by_cases hc : c=0 <;> simp [normGapFuel,hv,hc,evalGap,gapCanon_eq]
      | cons b tl =>
        change evalGap φ (addLP (normGapFuel n ((a::b::tl).take ((a::b::tl).length/2)))
          (normGapFuel n ((a::b::tl).drop ((a::b::tl).length/2))))=evalGap φ (a::b::tl)
        rw [evalGap_addLP_fast,ih,ih,←evalGap_append_fast,List.take_append_drop]

lemma evalGap_norm (φ : Fin 6 → ℝ) (p : LPoly) :
    evalGap φ (normGapLP p)=evalGap φ p := evalGap_normFuel φ _ p

lemma evalGap_eq (φ : Fin 6 → ℝ) (p : LPoly) :
    evalGap φ p=evalLPR (fun _ => 0) p-evalLPR φ p := by
  induction p with
  | nil => simp [evalGap,evalLPR]
  | cons hd tl ih =>
    rcases hd with ⟨c,v⟩
    simp [evalGap,evalLPR,gap,dotVec,ih]
    ring

lemma evalGap_residual (φ : Fin 6 → ℝ) (R : Residual) :
    0 ≤ evalGap φ (R.map fun (c,v) => ((c:ℤ),v)) := by
  induction R with
  | nil => simp [evalGap]
  | cons hd tl ih =>
    rcases hd with ⟨c,v⟩
    simp only [List.map_cons,evalGap,Int.cast_natCast]
    exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (gap_nonneg _ _)) ih

lemma compLP_nonneg (φ : Fin 6 → ℝ) (C : CompList) (R : Residual) :
    0 ≤ evalGap φ (compLP C R) := by
  induction C with
  | nil => exact evalGap_residual φ R
  | cons hd tl ih =>
    rcases hd with ⟨c,a,b⟩
    simp only [compLP,evalGap,Int.cast_mul,Int.cast_ofNat,Int.cast_neg,Int.cast_natCast]
    have H := mul_le_mul_of_nonneg_left (gap_add φ a b) (Nat.cast_nonneg c : (0:ℝ)≤c)
    nlinarith [ih]

lemma evalLPR_le_cert (φ : Fin 6 → ℝ) (p : LPoly) (C : CertRow)
    (h : normGapLP p=normGapLP (compLP C.1 C.2)) :
    evalLPR φ p ≤ evalLPR (fun _=>0) p := by
  have H := congrArg (evalGap φ) h
  rw [evalGap_norm,evalGap_norm] at H
  have G := compLP_nonneg φ C.1 C.2
  rw [← H,evalGap_eq] at G
  linarith

lemma evalUPR_le_cert (φ : Fin 6 → ℝ) (p : UPoly) (C : List CertRow) (x : ℝ) (hx : 0≤x)
    (h : normUP p=normCert C) :
    evalUPR φ p x ≤ evalUPR (fun _=>0) p x := by
  induction p generalizing C with
  | nil => simp [evalUPR]
  | cons hd tl ih =>
    cases C with
    | nil => simp [normUP,normCert] at h
    | cons cd ct =>
      have H : normGapLP hd.2::normUP tl = normGapLP (compLP cd.1 cd.2)::normCert ct := h
      obtain ⟨hp, ht⟩ := List.cons.inj H
      simp only [evalUPR]
      exact add_le_add
        (mul_le_mul_of_nonneg_left (evalLPR_le_cert φ hd.2 cd hp) (pow_nonneg hx _))
        (ih ct ht)

end Astra2.BenzenoidSix


namespace Astra2.BenzenoidSix

open Finset
open scoped BigOperators Matrix ComplexConjugate

noncomputable def phaseEntry (φ : Fin 6 → ℝ) (v : Exp6) : ℂ :=
  Complex.exp (Complex.I * (dotVec v φ : ℝ))

lemma phaseEntry_mul_star (φ : Fin 6 → ℝ) (v w : Exp6) :
    phaseEntry φ v * star (phaseEntry φ w) = phaseEntry φ (addVec v (negVec w)) := by
  simp only [phaseEntry,Complex.star_def,← Complex.exp_conj,← Complex.exp_add]
  congr 1
  simp [dotVec_add,dotVec_neg]
  ring

def common {m n : ℕ} (adj : Fin m → Fin n → Bool) (i k : Fin m) : Finset (Fin n) :=
  Finset.univ.filter fun j => adj i j = true ∧ adj k j = true

noncomputable def codedB {m n : ℕ} (adj : Fin m → Fin n → Bool)
    (vec : Fin m → Fin n → Exp6) (φ : Fin 6 → ℝ) : Matrix (Fin m) (Fin n) ℂ :=
  fun i j => if adj i j=true then phaseEntry φ (vec i j) else 0

lemma BBH_sum {m n : ℕ} (adj : Fin m → Fin n → Bool)
    (vec : Fin m → Fin n → Exp6) (φ : Fin 6 → ℝ) (i k : Fin m) :
    (codedB adj vec φ * (codedB adj vec φ)ᴴ) i k =
      ∑ j ∈ common adj i k, phaseEntry φ (addVec (vec i j) (negVec (vec k j))) := by
  classical
  rw [Matrix.mul_apply,common,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro j hj
  simp only [codedB,Matrix.conjTranspose_apply]
  by_cases hi : adj i j=true <;> by_cases hk : adj k j=true <;> simp [hi,hk]
  exact phaseEntry_mul_star φ (vec i j) (vec k j)

lemma BBH_eq {m n : ℕ} (adj : Fin m → Fin n → Bool)
    (vec : Fin m → Fin n → Exp6) (M : Fin m → Fin m → Entry)
    (hd : ∀ i, M i i=Entry.diag ((common adj i i).card : ℤ))
    (hoff : ∀ i k, i≠k →
      (common adj i k=∅ ∧ M i k=Entry.zero) ∨
      ∃ j : Fin n, common adj i k={j} ∧ M i k=Entry.off (addVec (vec i j) (negVec (vec k j))))
    (φ : Fin 6 → ℝ) (i k : Fin m) :
    (codedB adj vec φ * (codedB adj vec φ)ᴴ) i k = evalEntryOff φ (M i k) := by
  rw [BBH_sum]
  by_cases h : i=k
  · subst k
    rw [hd]
    simp only [evalEntryOff]
    have E (j : Fin n) : phaseEntry φ (addVec (vec i j) (negVec (vec i j)))=1 := by
      simp only [phaseEntry,dotVec_add,dotVec_neg,add_neg_cancel,Complex.ofReal_zero,mul_zero,Complex.exp_zero]
    simp only [E,Finset.sum_const, nsmul_eq_mul, mul_one]
    norm_cast
  · rcases hoff i k h with ⟨he,hM⟩|⟨j,hj,hM⟩
    · simp [he,hM,evalEntryOff]
    · simp [hj,hM,evalEntryOff,phaseEntry]

end Astra2.BenzenoidSix
end

section

namespace Astra2.BenzenoidSix
local instance BenzenoidSixGap13PartitionedV1LPDec : DecidableEq LPoly := lpDecEq

def SixGap13Row0 : LPoly := [(1,(0,0,0,0,0,0))]
def SixGap13CertRow0 : CertRow := ([],[])
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixGap13CompRow0 :
    normGapLP SixGap13Row0 = normGapLP (compLP SixGap13CertRow0.1 SixGap13CertRow0.2) := by decide +kernel

def SixGap13Row1 : LPoly := [(27,(0,0,0,0,0,0))]
def SixGap13CertRow1 : CertRow := ([],[])
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixGap13CompRow1 :
    normGapLP SixGap13Row1 = normGapLP (compLP SixGap13CertRow1.1 SixGap13CertRow1.2) := by decide +kernel

def SixGap13Row2 : LPoly := [(309,(0,0,0,0,0,0))]
def SixGap13CertRow2 : CertRow := ([],[])
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixGap13CompRow2 :
    normGapLP SixGap13Row2 = normGapLP (compLP SixGap13CertRow2.1 SixGap13CertRow2.2) := by decide +kernel

def SixGap13Row3 : LPoly := [(1,(-1,0,0,0,0,0)),(1,(-1,0,0,0,1,0)),(1,(0,-1,0,0,0,0)),(1,(0,-1,0,0,0,1)),(1,(0,0,-1,0,0,0)),(1,(0,0,0,-1,0,0)),(1961,(0,0,0,0,0,0)),(1,(0,0,0,1,0,0)),(1,(0,0,1,0,0,0)),(1,(0,1,0,0,0,-1)),(1,(0,1,0,0,0,0)),(1,(1,0,0,0,-1,0)),(1,(1,0,0,0,0,0))]
def SixGap13CertRow3 : CertRow := ([],[(2,(0,1,0,0,0,-1)),(2,(1,0,0,0,-1,0)),(2,(0,0,0,-1,0,0)),(2,(0,0,-1,0,0,0)),(2,(0,-1,0,0,0,0)),(2,(-1,0,0,0,0,0))])
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixGap13CompRow3 :
    normGapLP SixGap13Row3 = normGapLP (compLP SixGap13CertRow3.1 SixGap13CertRow3.2) := by decide +kernel

def SixGap13Row4 : LPoly := [(17,(-1,0,0,0,0,0)),(16,(-1,0,0,0,1,0)),(16,(0,-1,0,0,0,0)),(17,(0,-1,0,0,0,1)),(18,(0,0,-1,0,0,0)),(18,(0,0,0,-1,0,0)),(7579,(0,0,0,0,0,0)),(18,(0,0,0,1,0,0)),(18,(0,0,1,0,0,0)),(17,(0,1,0,0,0,-1)),(16,(0,1,0,0,0,0)),(16,(1,0,0,0,-1,0)),(17,(1,0,0,0,0,0))]
def SixGap13CertRow4 : CertRow := ([],[(34,(0,1,0,0,0,-1)),(32,(1,0,0,0,-1,0)),(36,(0,0,0,-1,0,0)),(36,(0,0,-1,0,0,0)),(32,(0,-1,0,0,0,0)),(34,(-1,0,0,0,0,0))])
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixGap13CompRow4 :
    normGapLP SixGap13Row4 = normGapLP (compLP SixGap13CertRow4.1 SixGap13CertRow4.2) := by decide +kernel

def typedRow0 : LPoly := [(1,(-1,-1,0,0,0,0)),(1,(-1,-1,0,0,1,1)),(1,(-1,0,0,-1,0,0)),(114,(-1,0,0,0,0,0)),(102,(-1,0,0,0,1,0)),(1,(-1,0,0,1,1,0)),(1,(-1,1,0,0,1,0)),(1,(0,-1,-1,0,0,0)),(102,(0,-1,0,0,0,0)),(114,(0,-1,0,0,0,1)),(1,(0,-1,1,0,0,1)),(127,(0,0,-1,0,0,0)),(127,(0,0,0,-1,0,0)),(1,(0,0,0,0,-1,0)),(1,(0,0,0,0,0,-1)),(18441,(0,0,0,0,0,0)),(1,(0,0,0,0,0,1)),(1,(0,0,0,0,1,0)),(127,(0,0,0,1,0,0)),(127,(0,0,1,0,0,0))]
def typedRow1 : LPoly := [(1,(0,1,-1,0,0,-1)),(114,(0,1,0,0,0,-1)),(102,(0,1,0,0,0,0)),(1,(0,1,1,0,0,0)),(1,(1,-1,0,0,-1,0)),(1,(1,0,0,-1,-1,0)),(102,(1,0,0,0,-1,0)),(114,(1,0,0,0,0,0)),(1,(1,0,0,1,0,0)),(1,(1,1,0,0,-1,-1)),(1,(1,1,0,0,0,0))]
def SixGap13Row5 : LPoly := (typedRow0++typedRow1)
def SixGap13CertRow5 : CertRow := ([],[(228,(0,1,0,0,0,-1)),(204,(1,0,0,0,-1,0)),(2,(1,1,0,0,-1,-1)),(254,(0,0,0,-1,0,0)),(2,(1,0,0,-1,-1,0)),(254,(0,0,-1,0,0,0)),(2,(0,1,-1,0,0,-1)),(204,(0,-1,0,0,0,0)),(2,(0,0,0,0,0,-1)),(2,(1,-1,0,0,-1,0)),(2,(0,-1,-1,0,0,0)),(228,(-1,0,0,0,0,0)),(2,(0,0,0,0,-1,0)),(2,(-1,0,0,-1,0,0)),(2,(-1,-1,0,0,0,0))])
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixGap13CompRow5 :
    normGapLP SixGap13Row5 = normGapLP (compLP SixGap13CertRow5.1 SixGap13CertRow5.2) := by decide +kernel

def typedRow2 : LPoly := [(11,(-1,-1,0,0,0,0)),(1,(-1,-1,0,0,0,1)),(11,(-1,-1,0,0,1,1)),(1,(-1,0,-1,0,0,0)),(1,(-1,0,-1,0,1,0)),(13,(-1,0,0,-1,0,0)),(386,(-1,0,0,0,0,0)),(332,(-1,0,0,0,1,0)),(-1,(-1,0,0,0,1,1)),(12,(-1,0,0,1,1,0)),(1,(-1,0,1,0,0,0)),(1,(-1,0,1,0,1,0)),(1,(-1,1,0,0,0,-1)),(10,(-1,1,0,0,1,0)),(12,(0,-1,-1,0,0,0)),(1,(0,-1,0,-1,0,0)),(1,(0,-1,0,-1,0,1)),(-1,(0,-1,0,0,-1,0)),(332,(0,-1,0,0,0,0)),(386,(0,-1,0,0,0,1))]
def typedRow3 : LPoly := [(1,(0,-1,0,1,0,0)),(1,(0,-1,0,1,0,1)),(13,(0,-1,1,0,0,1)),(1,(0,0,-1,-1,0,0)),(-1,(0,0,-1,0,0,-1)),(449,(0,0,-1,0,0,0)),(1,(0,0,-1,1,0,0)),(-1,(0,0,0,-1,-1,0)),(449,(0,0,0,-1,0,0)),(11,(0,0,0,0,-1,0)),(11,(0,0,0,0,0,-1)),(28218,(0,0,0,0,0,0)),(11,(0,0,0,0,0,1)),(11,(0,0,0,0,1,0)),(449,(0,0,0,1,0,0)),(-1,(0,0,0,1,1,0)),(1,(0,0,1,-1,0,0)),(449,(0,0,1,0,0,0)),(-1,(0,0,1,0,0,1)),(1,(0,0,1,1,0,0))]
def typedRow4 : LPoly := [(13,(0,1,-1,0,0,-1)),(1,(0,1,0,-1,0,-1)),(1,(0,1,0,-1,0,0)),(386,(0,1,0,0,0,-1)),(332,(0,1,0,0,0,0)),(-1,(0,1,0,0,1,0)),(1,(0,1,0,1,0,-1)),(1,(0,1,0,1,0,0)),(12,(0,1,1,0,0,0)),(10,(1,-1,0,0,-1,0)),(1,(1,-1,0,0,0,1)),(1,(1,0,-1,0,-1,0)),(1,(1,0,-1,0,0,0)),(12,(1,0,0,-1,-1,0)),(-1,(1,0,0,0,-1,-1)),(332,(1,0,0,0,-1,0)),(386,(1,0,0,0,0,0)),(13,(1,0,0,1,0,0)),(1,(1,0,1,0,-1,0)),(1,(1,0,1,0,0,0))]
def typedRow5 : LPoly := [(11,(1,1,0,0,-1,-1)),(1,(1,1,0,0,0,-1)),(11,(1,1,0,0,0,0))]
def SixGap13Row6 : LPoly := ((typedRow2++typedRow3)++(typedRow4++typedRow5))
def typedRow6 : Residual := [(772,(0,1,0,0,0,-1)),(656,(1,0,0,0,-1,0)),(18,(1,1,0,0,-1,-1)),(2,(0,-1,0,-1,0,1)),(898,(0,0,0,-1,0,0)),(2,(0,1,0,-1,0,-1)),(24,(1,0,0,-1,-1,0)),(2,(0,0,-1,1,0,0)),(2,(-1,0,-1,0,1,0)),(898,(0,0,-1,0,0,0)),(22,(0,1,-1,0,0,-1)),(2,(1,0,-1,0,-1,0)),(2,(0,0,-1,-1,0,0)),(2,(0,-1,0,1,0,0)),(656,(0,-1,0,0,0,0)),(22,(0,0,0,0,0,-1)),(20,(1,-1,0,0,-1,0)),(2,(0,-1,0,-1,0,0)),(24,(0,-1,-1,0,0,0)),(2,(-1,0,1,0,0,0))]
def typedRow7 : Residual := [(2,(-1,-1,0,0,0,1)),(772,(-1,0,0,0,0,0)),(2,(-1,1,0,0,0,-1)),(22,(0,0,0,0,-1,0)),(22,(-1,0,0,-1,0,0)),(2,(-1,0,-1,0,0,0)),(18,(-1,-1,0,0,0,0))]
def SixGap13CertRow6 : CertRow := ([(2,(1,1,0,0,-1,-1),(0,-1,0,0,0,0)),(2,(0,1,-1,0,0,-1),(0,-1,0,0,0,0)),(2,(1,0,0,0,-1,0),(-1,0,0,-1,0,0)),(2,(1,0,0,0,-1,0),(-1,-1,0,0,0,0))],(typedRow6++typedRow7))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixGap13CompRow6 :
    normGapLP SixGap13Row6 = normGapLP (compLP SixGap13CertRow6.1 SixGap13CertRow6.2) := by decide +kernel

def typedRow8 : LPoly := [(1,(-1,-1,-1,0,0,0)),(1,(-1,-1,0,-1,0,0)),(45,(-1,-1,0,0,0,0)),(8,(-1,-1,0,0,0,1)),(45,(-1,-1,0,0,1,1)),(1,(-1,-1,0,1,1,1)),(1,(-1,-1,1,0,1,1)),(8,(-1,0,-1,0,0,0)),(8,(-1,0,-1,0,1,0)),(60,(-1,0,0,-1,0,0)),(1,(-1,0,0,0,0,-1)),(700,(-1,0,0,0,0,0)),(587,(-1,0,0,0,1,0)),(-7,(-1,0,0,0,1,1)),(52,(-1,0,0,1,1,0)),(8,(-1,0,1,0,0,0)),(8,(-1,0,1,0,1,0)),(1,(-1,0,1,0,1,1)),(8,(-1,1,0,0,0,-1)),(37,(-1,1,0,0,1,0))]
def typedRow9 : LPoly := [(1,(-1,1,0,1,1,0)),(1,(-1,1,1,0,1,0)),(52,(0,-1,-1,0,0,0)),(1,(0,-1,0,-1,-1,0)),(8,(0,-1,0,-1,0,0)),(8,(0,-1,0,-1,0,1)),(-7,(0,-1,0,0,-1,0)),(587,(0,-1,0,0,0,0)),(700,(0,-1,0,0,0,1)),(1,(0,-1,0,0,1,1)),(8,(0,-1,0,1,0,0)),(8,(0,-1,0,1,0,1)),(60,(0,-1,1,0,0,1)),(9,(0,0,-1,-1,0,0)),(-9,(0,0,-1,0,0,-1)),(843,(0,0,-1,0,0,0)),(9,(0,0,-1,1,0,0)),(-9,(0,0,0,-1,-1,0)),(843,(0,0,0,-1,0,0)),(1,(0,0,0,0,-1,-1))]
def typedRow10 : LPoly := [(43,(0,0,0,0,-1,0)),(43,(0,0,0,0,0,-1)),(26354,(0,0,0,0,0,0)),(43,(0,0,0,0,0,1)),(43,(0,0,0,0,1,0)),(1,(0,0,0,0,1,1)),(843,(0,0,0,1,0,0)),(-9,(0,0,0,1,1,0)),(9,(0,0,1,-1,0,0)),(843,(0,0,1,0,0,0)),(-9,(0,0,1,0,0,1)),(9,(0,0,1,1,0,0)),(60,(0,1,-1,0,0,-1)),(8,(0,1,0,-1,0,-1)),(8,(0,1,0,-1,0,0)),(1,(0,1,0,0,-1,-1)),(700,(0,1,0,0,0,-1)),(587,(0,1,0,0,0,0)),(-7,(0,1,0,0,1,0)),(8,(0,1,0,1,0,-1))]
def typedRow11 : LPoly := [(8,(0,1,0,1,0,0)),(1,(0,1,0,1,1,0)),(52,(0,1,1,0,0,0)),(1,(1,-1,-1,0,-1,0)),(1,(1,-1,0,-1,-1,0)),(37,(1,-1,0,0,-1,0)),(8,(1,-1,0,0,0,1)),(1,(1,0,-1,0,-1,-1)),(8,(1,0,-1,0,-1,0)),(8,(1,0,-1,0,0,0)),(52,(1,0,0,-1,-1,0)),(-7,(1,0,0,0,-1,-1)),(587,(1,0,0,0,-1,0)),(700,(1,0,0,0,0,0)),(1,(1,0,0,0,0,1)),(60,(1,0,0,1,0,0)),(8,(1,0,1,0,-1,0)),(8,(1,0,1,0,0,0)),(1,(1,1,-1,0,-1,-1)),(1,(1,1,0,-1,-1,-1))]
def typedRow12 : LPoly := [(45,(1,1,0,0,-1,-1)),(8,(1,1,0,0,0,-1)),(45,(1,1,0,0,0,0)),(1,(1,1,0,1,0,0)),(1,(1,1,1,0,0,0))]
def SixGap13Row7 : LPoly := ((typedRow8++typedRow9)++(typedRow10++(typedRow11++typedRow12)))
def typedRow13 : Residual := [(1400,(0,1,0,0,0,-1)),(1110,(1,0,0,0,-1,0)),(62,(1,1,0,0,-1,-1)),(16,(0,-1,0,-1,0,1)),(1686,(0,0,0,-1,0,0)),(16,(0,1,0,-1,0,-1)),(104,(1,0,0,-1,-1,0)),(2,(1,1,0,-1,-1,-1)),(18,(0,0,-1,1,0,0)),(16,(-1,0,-1,0,1,0)),(1686,(0,0,-1,0,0,0)),(84,(0,1,-1,0,0,-1)),(16,(1,0,-1,0,-1,0)),(2,(1,1,-1,0,-1,-1)),(18,(0,0,-1,-1,0,0)),(16,(0,-1,0,1,0,0)),(1110,(0,-1,0,0,0,0)),(86,(0,0,0,0,0,-1)),(74,(1,-1,0,0,-1,0)),(16,(0,-1,0,-1,0,0))]
def typedRow14 : Residual := [(2,(1,-1,0,-1,-1,0)),(104,(0,-1,-1,0,0,0)),(2,(1,-1,-1,0,-1,0)),(2,(1,0,-1,0,-1,-1)),(16,(-1,0,1,0,0,0)),(16,(-1,-1,0,0,0,1)),(1400,(-1,0,0,0,0,0)),(16,(-1,1,0,0,0,-1)),(86,(0,0,0,0,-1,0)),(2,(0,1,0,0,-1,-1)),(84,(-1,0,0,-1,0,0)),(16,(-1,0,-1,0,0,0)),(62,(-1,-1,0,0,0,0)),(2,(-1,0,0,0,0,-1)),(2,(0,0,0,0,-1,-1)),(2,(-1,-1,0,-1,0,0)),(2,(0,-1,0,-1,-1,0)),(2,(-1,-1,-1,0,0,0))]
def SixGap13CertRow7 : CertRow := ([(14,(1,1,0,0,-1,-1),(0,-1,0,0,0,0)),(18,(0,1,-1,0,0,-1),(0,-1,0,0,0,0)),(18,(1,0,0,0,-1,0),(-1,0,0,-1,0,0)),(14,(1,0,0,0,-1,0),(-1,-1,0,0,0,0))],(typedRow13++typedRow14))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixGap13CompRow7 :
    normGapLP SixGap13Row7 = normGapLP (compLP SixGap13CertRow7.1 SixGap13CertRow7.2) := by decide +kernel

def typedRow15 : LPoly := [(7,(-1,-1,-1,0,0,0)),(7,(-1,-1,0,-1,0,0)),(1,(-1,-1,0,-1,0,1)),(84,(-1,-1,0,0,0,0)),(22,(-1,-1,0,0,0,1)),(84,(-1,-1,0,0,1,1)),(7,(-1,-1,0,1,1,1)),(1,(-1,-1,1,0,0,1)),(7,(-1,-1,1,0,1,1)),(1,(-1,0,-1,-1,0,0)),(-1,(-1,0,-1,0,0,-1)),(20,(-1,0,-1,0,0,0)),(22,(-1,0,-1,0,1,0)),(1,(-1,0,-1,1,1,0)),(119,(-1,0,0,-1,0,0)),(6,(-1,0,0,0,0,-1)),(664,(-1,0,0,0,0,0)),(554,(-1,0,0,0,1,0)),(-16,(-1,0,0,0,1,1)),(100,(-1,0,0,1,1,0))]
def typedRow16 : LPoly := [(-1,(-1,0,0,1,1,1)),(1,(-1,0,1,-1,0,0)),(20,(-1,0,1,0,0,0)),(22,(-1,0,1,0,1,0)),(6,(-1,0,1,0,1,1)),(1,(-1,0,1,1,1,0)),(1,(-1,1,-1,0,0,-1)),(1,(-1,1,0,-1,0,-1)),(22,(-1,1,0,0,0,-1)),(62,(-1,1,0,0,1,0)),(6,(-1,1,0,1,1,0)),(6,(-1,1,1,0,1,0)),(1,(0,-1,-1,-1,0,0)),(-1,(0,-1,-1,0,-1,0)),(100,(0,-1,-1,0,0,0)),(1,(0,-1,-1,1,0,0)),(6,(0,-1,0,-1,-1,0)),(22,(0,-1,0,-1,0,0)),(20,(0,-1,0,-1,0,1)),(-16,(0,-1,0,0,-1,0))]
def typedRow17 : LPoly := [(554,(0,-1,0,0,0,0)),(664,(0,-1,0,0,0,1)),(6,(0,-1,0,0,1,1)),(22,(0,-1,0,1,0,0)),(20,(0,-1,0,1,0,1)),(-1,(0,-1,0,1,1,1)),(1,(0,-1,1,-1,0,1)),(119,(0,-1,1,0,0,1)),(1,(0,-1,1,1,0,1)),(26,(0,0,-1,-1,0,0)),(-1,(0,0,-1,0,-1,-1)),(1,(0,0,-1,0,-1,0)),(-25,(0,0,-1,0,0,-1)),(823,(0,0,-1,0,0,0)),(1,(0,0,-1,0,1,0)),(26,(0,0,-1,1,0,0)),(-1,(0,0,0,-1,-1,-1)),(-25,(0,0,0,-1,-1,0)),(1,(0,0,0,-1,0,-1)),(823,(0,0,0,-1,0,0))]
def typedRow18 : LPoly := [(1,(0,0,0,-1,0,1)),(5,(0,0,0,0,-1,-1)),(73,(0,0,0,0,-1,0)),(73,(0,0,0,0,0,-1)),(14086,(0,0,0,0,0,0)),(73,(0,0,0,0,0,1)),(73,(0,0,0,0,1,0)),(5,(0,0,0,0,1,1)),(1,(0,0,0,1,0,-1)),(823,(0,0,0,1,0,0)),(1,(0,0,0,1,0,1)),(-25,(0,0,0,1,1,0)),(-1,(0,0,0,1,1,1)),(26,(0,0,1,-1,0,0)),(1,(0,0,1,0,-1,0)),(823,(0,0,1,0,0,0)),(-25,(0,0,1,0,0,1)),(1,(0,0,1,0,1,0)),(-1,(0,0,1,0,1,1)),(26,(0,0,1,1,0,0))]
def typedRow19 : LPoly := [(1,(0,1,-1,-1,0,-1)),(119,(0,1,-1,0,0,-1)),(1,(0,1,-1,1,0,-1)),(-1,(0,1,0,-1,-1,-1)),(20,(0,1,0,-1,0,-1)),(22,(0,1,0,-1,0,0)),(6,(0,1,0,0,-1,-1)),(664,(0,1,0,0,0,-1)),(554,(0,1,0,0,0,0)),(-16,(0,1,0,0,1,0)),(20,(0,1,0,1,0,-1)),(22,(0,1,0,1,0,0)),(6,(0,1,0,1,1,0)),(1,(0,1,1,-1,0,0)),(100,(0,1,1,0,0,0)),(-1,(0,1,1,0,1,0)),(1,(0,1,1,1,0,0)),(6,(1,-1,-1,0,-1,0)),(6,(1,-1,0,-1,-1,0)),(62,(1,-1,0,0,-1,0))]
def typedRow20 : LPoly := [(22,(1,-1,0,0,0,1)),(1,(1,-1,0,1,0,1)),(1,(1,-1,1,0,0,1)),(1,(1,0,-1,-1,-1,0)),(6,(1,0,-1,0,-1,-1)),(22,(1,0,-1,0,-1,0)),(20,(1,0,-1,0,0,0)),(1,(1,0,-1,1,0,0)),(-1,(1,0,0,-1,-1,-1)),(100,(1,0,0,-1,-1,0)),(-16,(1,0,0,0,-1,-1)),(554,(1,0,0,0,-1,0)),(664,(1,0,0,0,0,0)),(6,(1,0,0,0,0,1)),(119,(1,0,0,1,0,0)),(1,(1,0,1,-1,-1,0)),(22,(1,0,1,0,-1,0)),(20,(1,0,1,0,0,0)),(-1,(1,0,1,0,0,1)),(1,(1,0,1,1,0,0))]
def typedRow21 : LPoly := [(7,(1,1,-1,0,-1,-1)),(1,(1,1,-1,0,0,-1)),(7,(1,1,0,-1,-1,-1)),(84,(1,1,0,0,-1,-1)),(22,(1,1,0,0,0,-1)),(84,(1,1,0,0,0,0)),(1,(1,1,0,1,0,-1)),(7,(1,1,0,1,0,0)),(7,(1,1,1,0,0,0))]
def SixGap13Row8 : LPoly := ((typedRow15++(typedRow16++typedRow17))++((typedRow18++typedRow19)++(typedRow20++typedRow21)))
def typedRow22 : Residual := [(1328,(0,1,0,0,0,-1)),(944,(1,0,0,0,-1,0)),(96,(1,1,0,0,-1,-1)),(40,(0,-1,0,-1,0,1)),(1646,(0,0,0,-1,0,0)),(40,(0,1,0,-1,0,-1)),(196,(1,0,0,-1,-1,0)),(14,(1,1,0,-1,-1,-1)),(2,(-1,0,-1,1,1,0)),(52,(0,0,-1,1,0,0)),(2,(0,1,-1,1,0,-1)),(44,(-1,0,-1,0,1,0)),(1646,(0,0,-1,0,0,0)),(138,(0,1,-1,0,0,-1)),(40,(1,0,-1,0,-1,0)),(10,(1,1,-1,0,-1,-1)),(52,(0,0,-1,-1,0,0)),(2,(0,1,-1,-1,0,-1)),(2,(1,0,-1,-1,-1,0)),(44,(0,-1,0,1,0,0))]
def typedRow23 : Residual := [(2,(0,0,0,1,0,-1)),(944,(0,-1,0,0,0,0)),(146,(0,0,0,0,0,-1)),(124,(1,-1,0,0,-1,0)),(40,(0,-1,0,-1,0,0)),(2,(0,0,0,-1,0,-1)),(12,(1,-1,0,-1,-1,0)),(2,(0,-1,-1,1,0,0)),(196,(0,-1,-1,0,0,0)),(12,(1,-1,-1,0,-1,0)),(12,(1,0,-1,0,-1,-1)),(2,(0,-1,-1,-1,0,0)),(2,(-1,-1,1,0,0,1)),(40,(-1,0,1,0,0,0)),(2,(0,0,1,0,-1,0)),(2,(-1,0,1,-1,0,0)),(44,(-1,-1,0,0,0,1)),(1328,(-1,0,0,0,0,0)),(36,(-1,1,0,0,0,-1)),(146,(0,0,0,0,-1,0))]
def typedRow24 : Residual := [(12,(0,1,0,0,-1,-1)),(2,(-1,-1,0,-1,0,1)),(138,(-1,0,0,-1,0,0)),(2,(-1,1,0,-1,0,-1)),(40,(-1,0,-1,0,0,0)),(2,(-1,1,-1,0,0,-1)),(2,(0,0,-1,0,-1,0)),(2,(-1,0,-1,-1,0,0)),(96,(-1,-1,0,0,0,0)),(12,(-1,0,0,0,0,-1)),(10,(0,0,0,0,-1,-1)),(10,(-1,-1,0,-1,0,0)),(12,(0,-1,0,-1,-1,0)),(14,(-1,-1,-1,0,0,0))]
def SixGap13CertRow8 : CertRow := ([(32,(1,1,0,0,-1,-1),(0,-1,0,0,0,0)),(2,(1,1,0,0,-1,-1),(0,-1,0,-1,0,0)),(50,(0,1,-1,0,0,-1),(0,-1,0,0,0,0)),(50,(1,0,0,0,-1,0),(-1,0,0,-1,0,0)),(2,(1,0,0,-1,-1,0),(-1,1,0,0,0,-1)),(32,(1,0,0,0,-1,0),(-1,-1,0,0,0,0)),(2,(1,1,0,0,-1,-1),(-1,-1,0,-1,0,0)),(2,(0,-1,-1,0,0,0),(-1,1,0,0,0,-1)),(2,(1,0,-1,0,-1,0),(-1,-1,0,0,0,0)),(2,(1,1,-1,0,-1,-1),(-1,-1,0,0,0,0))],(typedRow22++(typedRow23++typedRow24)))
def typedRow25 : LPoly := [(7,(-1,-1,-1,0,0,0)),(7,(-1,-1,0,-1,0,0)),(1,(-1,-1,0,-1,0,1)),(84,(-1,-1,0,0,0,0)),(22,(-1,-1,0,0,0,1)),(84,(-1,-1,0,0,1,1)),(7,(-1,-1,0,1,1,1)),(1,(-1,-1,1,0,0,1)),(7,(-1,-1,1,0,1,1)),(1,(-1,0,-1,-1,0,0)),(-1,(-1,0,-1,0,0,-1)),(20,(-1,0,-1,0,0,0)),(22,(-1,0,-1,0,1,0)),(1,(-1,0,-1,1,1,0)),(119,(-1,0,0,-1,0,0)),(6,(-1,0,0,0,0,-1)),(664,(-1,0,0,0,0,0)),(554,(-1,0,0,0,1,0)),(-16,(-1,0,0,0,1,1)),(100,(-1,0,0,1,1,0))]
def typedRow26 : LPoly := [(-1,(-1,0,0,1,1,1)),(1,(-1,0,1,-1,0,0)),(20,(-1,0,1,0,0,0)),(22,(-1,0,1,0,1,0)),(6,(-1,0,1,0,1,1)),(1,(-1,0,1,1,1,0)),(1,(-1,1,-1,0,0,-1)),(1,(-1,1,0,-1,0,-1)),(22,(-1,1,0,0,0,-1)),(62,(-1,1,0,0,1,0)),(6,(-1,1,0,1,1,0)),(6,(-1,1,1,0,1,0))]
def SixPartition13R8PLLRaw : LPoly := (typedRow25++typedRow26)
def typedRow27 : LPoly := [(6,(1,-1,-1,0,-1,0)),(6,(1,-1,0,-1,-1,0)),(62,(1,-1,0,0,-1,0)),(22,(1,-1,0,0,0,1)),(1,(1,-1,0,1,0,1)),(1,(1,-1,1,0,0,1)),(1,(1,0,-1,-1,-1,0)),(6,(1,0,-1,0,-1,-1)),(22,(1,0,-1,0,-1,0)),(20,(1,0,-1,0,0,0)),(1,(1,0,-1,1,0,0)),(-1,(1,0,0,-1,-1,-1)),(100,(1,0,0,-1,-1,0)),(-16,(1,0,0,0,-1,-1)),(554,(1,0,0,0,-1,0)),(664,(1,0,0,0,0,0)),(6,(1,0,0,0,0,1)),(119,(1,0,0,1,0,0)),(1,(1,0,1,-1,-1,0)),(22,(1,0,1,0,-1,0))]
def typedRow28 : LPoly := [(20,(1,0,1,0,0,0)),(-1,(1,0,1,0,0,1)),(1,(1,0,1,1,0,0)),(7,(1,1,-1,0,-1,-1)),(1,(1,1,-1,0,0,-1)),(7,(1,1,0,-1,-1,-1)),(84,(1,1,0,0,-1,-1)),(22,(1,1,0,0,0,-1)),(84,(1,1,0,0,0,0)),(1,(1,1,0,1,0,-1)),(7,(1,1,0,1,0,0)),(7,(1,1,1,0,0,0))]
def SixPartition13R8PLLVal : LPoly := (typedRow27++typedRow28)

def typedRow29 : LPoly := [(1,(0,-1,-1,-1,0,0)),(-1,(0,-1,-1,0,-1,0)),(100,(0,-1,-1,0,0,0)),(1,(0,-1,-1,1,0,0)),(6,(0,-1,0,-1,-1,0)),(22,(0,-1,0,-1,0,0)),(20,(0,-1,0,-1,0,1)),(-16,(0,-1,0,0,-1,0)),(554,(0,-1,0,0,0,0)),(664,(0,-1,0,0,0,1)),(6,(0,-1,0,0,1,1)),(22,(0,-1,0,1,0,0)),(20,(0,-1,0,1,0,1)),(-1,(0,-1,0,1,1,1)),(1,(0,-1,1,-1,0,1)),(119,(0,-1,1,0,0,1)),(1,(0,-1,1,1,0,1)),(26,(0,0,-1,-1,0,0)),(-1,(0,0,-1,0,-1,-1)),(1,(0,0,-1,0,-1,0))]
def typedRow30 : LPoly := [(-25,(0,0,-1,0,0,-1)),(823,(0,0,-1,0,0,0)),(1,(0,0,-1,0,1,0)),(26,(0,0,-1,1,0,0)),(-1,(0,0,0,-1,-1,-1)),(-25,(0,0,0,-1,-1,0)),(1,(0,0,0,-1,0,-1)),(823,(0,0,0,-1,0,0)),(1,(0,0,0,-1,0,1)),(5,(0,0,0,0,-1,-1)),(73,(0,0,0,0,-1,0)),(73,(0,0,0,0,0,-1))]
def SixPartition13R8PLRRaw : LPoly := (typedRow29++typedRow30)
def typedRow31 : LPoly := [(73,(0,0,0,0,0,1)),(73,(0,0,0,0,1,0)),(5,(0,0,0,0,1,1)),(1,(0,0,0,1,0,-1)),(823,(0,0,0,1,0,0)),(1,(0,0,0,1,0,1)),(-25,(0,0,0,1,1,0)),(-1,(0,0,0,1,1,1)),(26,(0,0,1,-1,0,0)),(1,(0,0,1,0,-1,0)),(823,(0,0,1,0,0,0)),(-25,(0,0,1,0,0,1)),(1,(0,0,1,0,1,0)),(-1,(0,0,1,0,1,1)),(26,(0,0,1,1,0,0)),(1,(0,1,-1,-1,0,-1)),(119,(0,1,-1,0,0,-1)),(1,(0,1,-1,1,0,-1)),(-1,(0,1,0,-1,-1,-1)),(20,(0,1,0,-1,0,-1))]
def typedRow32 : LPoly := [(22,(0,1,0,-1,0,0)),(6,(0,1,0,0,-1,-1)),(664,(0,1,0,0,0,-1)),(554,(0,1,0,0,0,0)),(-16,(0,1,0,0,1,0)),(20,(0,1,0,1,0,-1)),(22,(0,1,0,1,0,0)),(6,(0,1,0,1,1,0)),(1,(0,1,1,-1,0,0)),(100,(0,1,1,0,0,0)),(-1,(0,1,1,0,1,0)),(1,(0,1,1,1,0,0))]
def SixPartition13R8PLRVal : LPoly := (typedRow31++typedRow32)

def SixPartition13R8PLRaw : LPoly := SixPartition13R8PLLRaw++SixPartition13R8PLRRaw
def typedRow33 : LPoly := [(73,(0,0,0,0,0,1)),(73,(0,0,0,0,1,0)),(5,(0,0,0,0,1,1)),(1,(0,0,0,1,0,-1)),(823,(0,0,0,1,0,0)),(1,(0,0,0,1,0,1)),(-25,(0,0,0,1,1,0)),(-1,(0,0,0,1,1,1)),(26,(0,0,1,-1,0,0)),(1,(0,0,1,0,-1,0)),(823,(0,0,1,0,0,0)),(-25,(0,0,1,0,0,1)),(1,(0,0,1,0,1,0)),(-1,(0,0,1,0,1,1)),(26,(0,0,1,1,0,0)),(1,(0,1,-1,-1,0,-1)),(119,(0,1,-1,0,0,-1)),(1,(0,1,-1,1,0,-1)),(-1,(0,1,0,-1,-1,-1)),(20,(0,1,0,-1,0,-1))]
def typedRow34 : LPoly := [(22,(0,1,0,-1,0,0)),(6,(0,1,0,0,-1,-1)),(664,(0,1,0,0,0,-1)),(554,(0,1,0,0,0,0)),(-16,(0,1,0,0,1,0)),(20,(0,1,0,1,0,-1)),(22,(0,1,0,1,0,0)),(6,(0,1,0,1,1,0)),(1,(0,1,1,-1,0,0)),(100,(0,1,1,0,0,0)),(-1,(0,1,1,0,1,0)),(1,(0,1,1,1,0,0)),(6,(1,-1,-1,0,-1,0)),(6,(1,-1,0,-1,-1,0)),(62,(1,-1,0,0,-1,0)),(22,(1,-1,0,0,0,1)),(1,(1,-1,0,1,0,1)),(1,(1,-1,1,0,0,1)),(1,(1,0,-1,-1,-1,0)),(6,(1,0,-1,0,-1,-1))]
def typedRow35 : LPoly := [(22,(1,0,-1,0,-1,0)),(20,(1,0,-1,0,0,0)),(1,(1,0,-1,1,0,0)),(-1,(1,0,0,-1,-1,-1)),(100,(1,0,0,-1,-1,0)),(-16,(1,0,0,0,-1,-1)),(554,(1,0,0,0,-1,0)),(664,(1,0,0,0,0,0)),(6,(1,0,0,0,0,1)),(119,(1,0,0,1,0,0)),(1,(1,0,1,-1,-1,0)),(22,(1,0,1,0,-1,0)),(20,(1,0,1,0,0,0)),(-1,(1,0,1,0,0,1)),(1,(1,0,1,1,0,0)),(7,(1,1,-1,0,-1,-1)),(1,(1,1,-1,0,0,-1)),(7,(1,1,0,-1,-1,-1)),(84,(1,1,0,0,-1,-1)),(22,(1,1,0,0,0,-1))]
def typedRow36 : LPoly := [(84,(1,1,0,0,0,0)),(1,(1,1,0,1,0,-1)),(7,(1,1,0,1,0,0)),(7,(1,1,1,0,0,0))]
def SixPartition13R8PLVal : LPoly := ((typedRow33++typedRow34)++(typedRow35++typedRow36))

def typedRow37 : LPoly := [(14086,(0,0,0,0,0,0)),(73,(0,0,0,0,0,1)),(73,(0,0,0,0,1,0)),(5,(0,0,0,0,1,1)),(1,(0,0,0,1,0,-1)),(823,(0,0,0,1,0,0)),(1,(0,0,0,1,0,1)),(-25,(0,0,0,1,1,0)),(-1,(0,0,0,1,1,1)),(26,(0,0,1,-1,0,0)),(1,(0,0,1,0,-1,0)),(823,(0,0,1,0,0,0)),(-25,(0,0,1,0,0,1)),(1,(0,0,1,0,1,0)),(-1,(0,0,1,0,1,1)),(26,(0,0,1,1,0,0)),(1,(0,1,-1,-1,0,-1)),(119,(0,1,-1,0,0,-1)),(1,(0,1,-1,1,0,-1)),(-1,(0,1,0,-1,-1,-1))]
def typedRow38 : LPoly := [(20,(0,1,0,-1,0,-1)),(22,(0,1,0,-1,0,0)),(6,(0,1,0,0,-1,-1)),(664,(0,1,0,0,0,-1)),(554,(0,1,0,0,0,0)),(-16,(0,1,0,0,1,0)),(20,(0,1,0,1,0,-1)),(22,(0,1,0,1,0,0)),(6,(0,1,0,1,1,0)),(1,(0,1,1,-1,0,0)),(100,(0,1,1,0,0,0)),(-1,(0,1,1,0,1,0))]
def SixPartition13R8PRLRaw : LPoly := (typedRow37++typedRow38)
def typedRow39 : LPoly := [(73,(0,0,0,0,0,1)),(73,(0,0,0,0,1,0)),(5,(0,0,0,0,1,1)),(1,(0,0,0,1,0,-1)),(823,(0,0,0,1,0,0)),(1,(0,0,0,1,0,1)),(-25,(0,0,0,1,1,0)),(-1,(0,0,0,1,1,1)),(26,(0,0,1,-1,0,0)),(1,(0,0,1,0,-1,0)),(823,(0,0,1,0,0,0)),(-25,(0,0,1,0,0,1)),(1,(0,0,1,0,1,0)),(-1,(0,0,1,0,1,1)),(26,(0,0,1,1,0,0)),(1,(0,1,-1,-1,0,-1)),(119,(0,1,-1,0,0,-1)),(1,(0,1,-1,1,0,-1)),(-1,(0,1,0,-1,-1,-1)),(20,(0,1,0,-1,0,-1))]
def typedRow40 : LPoly := [(22,(0,1,0,-1,0,0)),(6,(0,1,0,0,-1,-1)),(664,(0,1,0,0,0,-1)),(554,(0,1,0,0,0,0)),(-16,(0,1,0,0,1,0)),(20,(0,1,0,1,0,-1)),(22,(0,1,0,1,0,0)),(6,(0,1,0,1,1,0)),(1,(0,1,1,-1,0,0)),(100,(0,1,1,0,0,0)),(-1,(0,1,1,0,1,0))]
def SixPartition13R8PRLVal : LPoly := (typedRow39++typedRow40)

def SixPartition13R8PRRLRaw : LPoly := [(1,(0,1,1,1,0,0)),(6,(1,-1,-1,0,-1,0)),(6,(1,-1,0,-1,-1,0)),(62,(1,-1,0,0,-1,0)),(22,(1,-1,0,0,0,1)),(1,(1,-1,0,1,0,1)),(1,(1,-1,1,0,0,1)),(1,(1,0,-1,-1,-1,0)),(6,(1,0,-1,0,-1,-1)),(22,(1,0,-1,0,-1,0)),(20,(1,0,-1,0,0,0)),(1,(1,0,-1,1,0,0)),(-1,(1,0,0,-1,-1,-1)),(100,(1,0,0,-1,-1,0)),(-16,(1,0,0,0,-1,-1)),(554,(1,0,0,0,-1,0))]
def SixPartition13R8PRRLVal : LPoly := [(1,(0,1,1,1,0,0)),(6,(1,-1,-1,0,-1,0)),(6,(1,-1,0,-1,-1,0)),(62,(1,-1,0,0,-1,0)),(22,(1,-1,0,0,0,1)),(1,(1,-1,0,1,0,1)),(1,(1,-1,1,0,0,1)),(1,(1,0,-1,-1,-1,0)),(6,(1,0,-1,0,-1,-1)),(22,(1,0,-1,0,-1,0)),(20,(1,0,-1,0,0,0)),(1,(1,0,-1,1,0,0)),(-1,(1,0,0,-1,-1,-1)),(100,(1,0,0,-1,-1,0)),(-16,(1,0,0,0,-1,-1)),(554,(1,0,0,0,-1,0))]

def SixPartition13R8PRRRRaw : LPoly := [(664,(1,0,0,0,0,0)),(6,(1,0,0,0,0,1)),(119,(1,0,0,1,0,0)),(1,(1,0,1,-1,-1,0)),(22,(1,0,1,0,-1,0)),(20,(1,0,1,0,0,0)),(-1,(1,0,1,0,0,1)),(1,(1,0,1,1,0,0)),(7,(1,1,-1,0,-1,-1)),(1,(1,1,-1,0,0,-1)),(7,(1,1,0,-1,-1,-1)),(84,(1,1,0,0,-1,-1)),(22,(1,1,0,0,0,-1)),(84,(1,1,0,0,0,0)),(1,(1,1,0,1,0,-1)),(7,(1,1,0,1,0,0)),(7,(1,1,1,0,0,0))]
def SixPartition13R8PRRRVal : LPoly := [(664,(1,0,0,0,0,0)),(6,(1,0,0,0,0,1)),(119,(1,0,0,1,0,0)),(1,(1,0,1,-1,-1,0)),(22,(1,0,1,0,-1,0)),(20,(1,0,1,0,0,0)),(-1,(1,0,1,0,0,1)),(1,(1,0,1,1,0,0)),(7,(1,1,-1,0,-1,-1)),(1,(1,1,-1,0,0,-1)),(7,(1,1,0,-1,-1,-1)),(84,(1,1,0,0,-1,-1)),(22,(1,1,0,0,0,-1)),(84,(1,1,0,0,0,0)),(1,(1,1,0,1,0,-1)),(7,(1,1,0,1,0,0)),(7,(1,1,1,0,0,0))]

def SixPartition13R8PRRRaw : LPoly := SixPartition13R8PRRLRaw++SixPartition13R8PRRRRaw
def typedRow41 : LPoly := [(1,(0,1,1,1,0,0)),(6,(1,-1,-1,0,-1,0)),(6,(1,-1,0,-1,-1,0)),(62,(1,-1,0,0,-1,0)),(22,(1,-1,0,0,0,1)),(1,(1,-1,0,1,0,1)),(1,(1,-1,1,0,0,1)),(1,(1,0,-1,-1,-1,0)),(6,(1,0,-1,0,-1,-1)),(22,(1,0,-1,0,-1,0)),(20,(1,0,-1,0,0,0)),(1,(1,0,-1,1,0,0)),(-1,(1,0,0,-1,-1,-1)),(100,(1,0,0,-1,-1,0)),(-16,(1,0,0,0,-1,-1)),(554,(1,0,0,0,-1,0)),(664,(1,0,0,0,0,0)),(6,(1,0,0,0,0,1)),(119,(1,0,0,1,0,0)),(1,(1,0,1,-1,-1,0))]
def typedRow42 : LPoly := [(22,(1,0,1,0,-1,0)),(20,(1,0,1,0,0,0)),(-1,(1,0,1,0,0,1)),(1,(1,0,1,1,0,0)),(7,(1,1,-1,0,-1,-1)),(1,(1,1,-1,0,0,-1)),(7,(1,1,0,-1,-1,-1)),(84,(1,1,0,0,-1,-1)),(22,(1,1,0,0,0,-1)),(84,(1,1,0,0,0,0)),(1,(1,1,0,1,0,-1)),(7,(1,1,0,1,0,0)),(7,(1,1,1,0,0,0))]
def SixPartition13R8PRRVal : LPoly := (typedRow41++typedRow42)

def SixPartition13R8PRRaw : LPoly := SixPartition13R8PRLRaw++SixPartition13R8PRRRaw
def typedRow43 : LPoly := [(73,(0,0,0,0,0,1)),(73,(0,0,0,0,1,0)),(5,(0,0,0,0,1,1)),(1,(0,0,0,1,0,-1)),(823,(0,0,0,1,0,0)),(1,(0,0,0,1,0,1)),(-25,(0,0,0,1,1,0)),(-1,(0,0,0,1,1,1)),(26,(0,0,1,-1,0,0)),(1,(0,0,1,0,-1,0)),(823,(0,0,1,0,0,0)),(-25,(0,0,1,0,0,1)),(1,(0,0,1,0,1,0)),(-1,(0,0,1,0,1,1)),(26,(0,0,1,1,0,0)),(1,(0,1,-1,-1,0,-1)),(119,(0,1,-1,0,0,-1)),(1,(0,1,-1,1,0,-1)),(-1,(0,1,0,-1,-1,-1)),(20,(0,1,0,-1,0,-1))]
def typedRow44 : LPoly := [(22,(0,1,0,-1,0,0)),(6,(0,1,0,0,-1,-1)),(664,(0,1,0,0,0,-1)),(554,(0,1,0,0,0,0)),(-16,(0,1,0,0,1,0)),(20,(0,1,0,1,0,-1)),(22,(0,1,0,1,0,0)),(6,(0,1,0,1,1,0)),(1,(0,1,1,-1,0,0)),(100,(0,1,1,0,0,0)),(-1,(0,1,1,0,1,0)),(1,(0,1,1,1,0,0)),(6,(1,-1,-1,0,-1,0)),(6,(1,-1,0,-1,-1,0)),(62,(1,-1,0,0,-1,0)),(22,(1,-1,0,0,0,1)),(1,(1,-1,0,1,0,1)),(1,(1,-1,1,0,0,1)),(1,(1,0,-1,-1,-1,0)),(6,(1,0,-1,0,-1,-1))]
def typedRow45 : LPoly := [(22,(1,0,-1,0,-1,0)),(20,(1,0,-1,0,0,0)),(1,(1,0,-1,1,0,0)),(-1,(1,0,0,-1,-1,-1)),(100,(1,0,0,-1,-1,0)),(-16,(1,0,0,0,-1,-1)),(554,(1,0,0,0,-1,0)),(664,(1,0,0,0,0,0)),(6,(1,0,0,0,0,1)),(119,(1,0,0,1,0,0)),(1,(1,0,1,-1,-1,0)),(22,(1,0,1,0,-1,0)),(20,(1,0,1,0,0,0)),(-1,(1,0,1,0,0,1)),(1,(1,0,1,1,0,0)),(7,(1,1,-1,0,-1,-1)),(1,(1,1,-1,0,0,-1)),(7,(1,1,0,-1,-1,-1)),(84,(1,1,0,0,-1,-1)),(22,(1,1,0,0,0,-1))]
def typedRow46 : LPoly := [(84,(1,1,0,0,0,0)),(1,(1,1,0,1,0,-1)),(7,(1,1,0,1,0,0)),(7,(1,1,1,0,0,0))]
def SixPartition13R8PRVal : LPoly := ((typedRow43++typedRow44)++(typedRow45++typedRow46))

def SixPartition13R8PRaw : LPoly := SixPartition13R8PLRaw++SixPartition13R8PRRaw
def typedRow47 : LPoly := [(146,(0,0,0,0,0,1)),(146,(0,0,0,0,1,0)),(10,(0,0,0,0,1,1)),(2,(0,0,0,1,0,-1)),(1646,(0,0,0,1,0,0)),(2,(0,0,0,1,0,1)),(-50,(0,0,0,1,1,0)),(-2,(0,0,0,1,1,1)),(52,(0,0,1,-1,0,0)),(2,(0,0,1,0,-1,0)),(1646,(0,0,1,0,0,0)),(-50,(0,0,1,0,0,1)),(2,(0,0,1,0,1,0)),(-2,(0,0,1,0,1,1)),(52,(0,0,1,1,0,0)),(2,(0,1,-1,-1,0,-1)),(238,(0,1,-1,0,0,-1)),(2,(0,1,-1,1,0,-1)),(-2,(0,1,0,-1,-1,-1)),(40,(0,1,0,-1,0,-1))]
def typedRow48 : LPoly := [(44,(0,1,0,-1,0,0)),(12,(0,1,0,0,-1,-1)),(1328,(0,1,0,0,0,-1)),(1108,(0,1,0,0,0,0)),(-32,(0,1,0,0,1,0)),(40,(0,1,0,1,0,-1)),(44,(0,1,0,1,0,0)),(12,(0,1,0,1,1,0)),(2,(0,1,1,-1,0,0)),(200,(0,1,1,0,0,0)),(-2,(0,1,1,0,1,0)),(2,(0,1,1,1,0,0)),(12,(1,-1,-1,0,-1,0)),(12,(1,-1,0,-1,-1,0)),(124,(1,-1,0,0,-1,0)),(44,(1,-1,0,0,0,1)),(2,(1,-1,0,1,0,1)),(2,(1,-1,1,0,0,1)),(2,(1,0,-1,-1,-1,0)),(12,(1,0,-1,0,-1,-1))]
def typedRow49 : LPoly := [(44,(1,0,-1,0,-1,0)),(40,(1,0,-1,0,0,0)),(2,(1,0,-1,1,0,0)),(-2,(1,0,0,-1,-1,-1)),(200,(1,0,0,-1,-1,0)),(-32,(1,0,0,0,-1,-1)),(1108,(1,0,0,0,-1,0)),(1328,(1,0,0,0,0,0)),(12,(1,0,0,0,0,1)),(238,(1,0,0,1,0,0)),(2,(1,0,1,-1,-1,0)),(44,(1,0,1,0,-1,0)),(40,(1,0,1,0,0,0)),(-2,(1,0,1,0,0,1)),(2,(1,0,1,1,0,0)),(14,(1,1,-1,0,-1,-1)),(2,(1,1,-1,0,0,-1)),(14,(1,1,0,-1,-1,-1)),(168,(1,1,0,0,-1,-1)),(44,(1,1,0,0,0,-1))]
def typedRow50 : LPoly := [(168,(1,1,0,0,0,0)),(2,(1,1,0,1,0,-1)),(14,(1,1,0,1,0,0)),(14,(1,1,1,0,0,0))]
def SixPartition13R8PVal : LPoly := ((typedRow47++typedRow48)++(typedRow49++typedRow50))

def typedRow51 : LPoly := [(64,(1,1,0,0,-1,-1)),(64,(0,-1,0,0,0,0)),(-32,(1,0,0,0,-1,-1)),(4,(1,1,0,0,-1,-1)),(4,(0,-1,0,-1,0,0)),(-2,(1,0,0,-1,-1,-1)),(100,(0,1,-1,0,0,-1)),(100,(0,-1,0,0,0,0)),(-50,(0,0,-1,0,0,-1)),(100,(1,0,0,0,-1,0)),(100,(-1,0,0,-1,0,0)),(-50,(0,0,0,-1,-1,0)),(4,(1,0,0,-1,-1,0)),(4,(-1,1,0,0,0,-1)),(-2,(0,1,0,-1,-1,-1)),(64,(1,0,0,0,-1,0)),(64,(-1,-1,0,0,0,0)),(-32,(0,-1,0,0,-1,0)),(4,(1,1,0,0,-1,-1)),(4,(-1,-1,0,-1,0,0))]
def typedRow52 : LPoly := [(-2,(0,0,0,-1,-1,-1))]
def SixPartition13R8QLLRaw : LPoly := (typedRow51++typedRow52)
def SixPartition13R8QLLVal : LPoly := [(-50,(0,0,0,1,1,0)),(-2,(0,0,0,1,1,1)),(-50,(0,0,1,0,0,1)),(100,(0,1,-1,0,0,-1)),(-2,(0,1,0,-1,-1,-1)),(164,(0,1,0,0,0,0)),(-32,(0,1,0,0,1,0)),(4,(0,1,0,1,0,0)),(4,(1,-1,0,0,0,1)),(-2,(1,0,0,-1,-1,-1)),(4,(1,0,0,-1,-1,0)),(-32,(1,0,0,0,-1,-1)),(164,(1,0,0,0,-1,0)),(100,(1,0,0,1,0,0)),(72,(1,1,0,0,-1,-1)),(64,(1,1,0,0,0,0)),(4,(1,1,0,1,0,0))]

def typedRow53 : LPoly := [(4,(0,-1,-1,0,0,0)),(4,(-1,1,0,0,0,-1)),(-2,(-1,0,-1,0,0,-1)),(4,(1,0,-1,0,-1,0)),(4,(-1,-1,0,0,0,0)),(-2,(0,-1,-1,0,-1,0)),(4,(1,1,-1,0,-1,-1)),(4,(-1,-1,0,0,0,0)),(-2,(0,0,-1,0,-1,-1)),(1328,(0,1,0,0,0,-1)),(944,(1,0,0,0,-1,0)),(96,(1,1,0,0,-1,-1)),(40,(0,-1,0,-1,0,1)),(1646,(0,0,0,-1,0,0)),(40,(0,1,0,-1,0,-1)),(196,(1,0,0,-1,-1,0)),(14,(1,1,0,-1,-1,-1)),(2,(-1,0,-1,1,1,0)),(52,(0,0,-1,1,0,0)),(2,(0,1,-1,1,0,-1))]
def typedRow54 : LPoly := [(44,(-1,0,-1,0,1,0))]
def SixPartition13R8QLRRaw : LPoly := (typedRow53++typedRow54)
def SixPartition13R8QLRVal : LPoly := [(1646,(0,0,0,1,0,0)),(52,(0,0,1,-1,0,0)),(-2,(0,0,1,0,1,1)),(2,(0,1,-1,1,0,-1)),(40,(0,1,0,-1,0,-1)),(1328,(0,1,0,0,0,-1)),(40,(0,1,0,1,0,-1)),(4,(0,1,1,0,0,0)),(-2,(0,1,1,0,1,0)),(4,(1,-1,0,0,0,1)),(4,(1,0,-1,0,-1,0)),(196,(1,0,0,-1,-1,0)),(944,(1,0,0,0,-1,0)),(2,(1,0,1,-1,-1,0)),(44,(1,0,1,0,-1,0)),(-2,(1,0,1,0,0,1)),(4,(1,1,-1,0,-1,-1)),(14,(1,1,0,-1,-1,-1)),(96,(1,1,0,0,-1,-1)),(8,(1,1,0,0,0,0))]

def SixPartition13R8QLRaw : LPoly := SixPartition13R8QLLRaw++SixPartition13R8QLRRaw
def typedRow55 : LPoly := [(1646,(0,0,0,1,0,0)),(-50,(0,0,0,1,1,0)),(-2,(0,0,0,1,1,1)),(52,(0,0,1,-1,0,0)),(-50,(0,0,1,0,0,1)),(-2,(0,0,1,0,1,1)),(100,(0,1,-1,0,0,-1)),(2,(0,1,-1,1,0,-1)),(-2,(0,1,0,-1,-1,-1)),(40,(0,1,0,-1,0,-1)),(1328,(0,1,0,0,0,-1)),(164,(0,1,0,0,0,0)),(-32,(0,1,0,0,1,0)),(40,(0,1,0,1,0,-1)),(4,(0,1,0,1,0,0)),(4,(0,1,1,0,0,0)),(-2,(0,1,1,0,1,0)),(8,(1,-1,0,0,0,1)),(4,(1,0,-1,0,-1,0)),(-2,(1,0,0,-1,-1,-1))]
def typedRow56 : LPoly := [(200,(1,0,0,-1,-1,0)),(-32,(1,0,0,0,-1,-1)),(1108,(1,0,0,0,-1,0)),(100,(1,0,0,1,0,0)),(2,(1,0,1,-1,-1,0)),(44,(1,0,1,0,-1,0)),(-2,(1,0,1,0,0,1)),(4,(1,1,-1,0,-1,-1)),(14,(1,1,0,-1,-1,-1)),(168,(1,1,0,0,-1,-1)),(72,(1,1,0,0,0,0)),(4,(1,1,0,1,0,0))]
def SixPartition13R8QLVal : LPoly := (typedRow55++typedRow56)

def typedRow57 : LPoly := [(1646,(0,0,-1,0,0,0)),(138,(0,1,-1,0,0,-1)),(40,(1,0,-1,0,-1,0)),(10,(1,1,-1,0,-1,-1)),(52,(0,0,-1,-1,0,0)),(2,(0,1,-1,-1,0,-1)),(2,(1,0,-1,-1,-1,0)),(44,(0,-1,0,1,0,0)),(2,(0,0,0,1,0,-1)),(944,(0,-1,0,0,0,0)),(146,(0,0,0,0,0,-1)),(124,(1,-1,0,0,-1,0)),(40,(0,-1,0,-1,0,0)),(2,(0,0,0,-1,0,-1)),(12,(1,-1,0,-1,-1,0)),(2,(0,-1,-1,1,0,0)),(196,(0,-1,-1,0,0,0)),(12,(1,-1,-1,0,-1,0)),(12,(1,0,-1,0,-1,-1)),(2,(0,-1,-1,-1,0,0))]
def typedRow58 : LPoly := [(2,(-1,-1,1,0,0,1))]
def SixPartition13R8QRLRaw : LPoly := (typedRow57++typedRow58)
def typedRow59 : LPoly := [(146,(0,0,0,0,0,1)),(2,(0,0,0,1,0,-1)),(2,(0,0,0,1,0,1)),(1646,(0,0,1,0,0,0)),(52,(0,0,1,1,0,0)),(2,(0,1,-1,-1,0,-1)),(138,(0,1,-1,0,0,-1)),(44,(0,1,0,-1,0,0)),(944,(0,1,0,0,0,0)),(40,(0,1,0,1,0,0)),(2,(0,1,1,-1,0,0)),(196,(0,1,1,0,0,0)),(2,(0,1,1,1,0,0)),(12,(1,-1,-1,0,-1,0)),(12,(1,-1,0,-1,-1,0)),(124,(1,-1,0,0,-1,0)),(2,(1,0,-1,-1,-1,0)),(12,(1,0,-1,0,-1,-1)),(40,(1,0,-1,0,-1,0)),(10,(1,1,-1,0,-1,-1))]
def typedRow60 : LPoly := [(2,(1,1,-1,0,0,-1))]
def SixPartition13R8QRLVal : LPoly := (typedRow59++typedRow60)

def typedRow61 : LPoly := [(40,(-1,0,1,0,0,0)),(2,(0,0,1,0,-1,0)),(2,(-1,0,1,-1,0,0)),(44,(-1,-1,0,0,0,1)),(1328,(-1,0,0,0,0,0)),(36,(-1,1,0,0,0,-1)),(146,(0,0,0,0,-1,0)),(12,(0,1,0,0,-1,-1)),(2,(-1,-1,0,-1,0,1)),(138,(-1,0,0,-1,0,0)),(2,(-1,1,0,-1,0,-1)),(40,(-1,0,-1,0,0,0)),(2,(-1,1,-1,0,0,-1)),(2,(0,0,-1,0,-1,0)),(2,(-1,0,-1,-1,0,0)),(96,(-1,-1,0,0,0,0)),(12,(-1,0,0,0,0,-1)),(10,(0,0,0,0,-1,-1)),(10,(-1,-1,0,-1,0,0)),(12,(0,-1,0,-1,-1,0))]
def typedRow62 : LPoly := [(14,(-1,-1,-1,0,0,0))]
def SixPartition13R8QRRRaw : LPoly := (typedRow61++typedRow62)
def typedRow63 : LPoly := [(146,(0,0,0,0,1,0)),(10,(0,0,0,0,1,1)),(2,(0,0,1,0,-1,0)),(2,(0,0,1,0,1,0)),(12,(0,1,0,0,-1,-1)),(12,(0,1,0,1,1,0)),(36,(1,-1,0,0,0,1)),(2,(1,-1,0,1,0,1)),(2,(1,-1,1,0,0,1)),(40,(1,0,-1,0,0,0)),(2,(1,0,-1,1,0,0)),(1328,(1,0,0,0,0,0)),(12,(1,0,0,0,0,1)),(138,(1,0,0,1,0,0)),(40,(1,0,1,0,0,0)),(2,(1,0,1,1,0,0)),(44,(1,1,0,0,0,-1)),(96,(1,1,0,0,0,0)),(2,(1,1,0,1,0,-1)),(10,(1,1,0,1,0,0))]
def typedRow64 : LPoly := [(14,(1,1,1,0,0,0))]
def SixPartition13R8QRRVal : LPoly := (typedRow63++typedRow64)

def SixPartition13R8QRRaw : LPoly := SixPartition13R8QRLRaw++SixPartition13R8QRRRaw
def typedRow65 : LPoly := [(146,(0,0,0,0,0,1)),(146,(0,0,0,0,1,0)),(10,(0,0,0,0,1,1)),(2,(0,0,0,1,0,-1)),(2,(0,0,0,1,0,1)),(2,(0,0,1,0,-1,0)),(1646,(0,0,1,0,0,0)),(2,(0,0,1,0,1,0)),(52,(0,0,1,1,0,0)),(2,(0,1,-1,-1,0,-1)),(138,(0,1,-1,0,0,-1)),(44,(0,1,0,-1,0,0)),(12,(0,1,0,0,-1,-1)),(944,(0,1,0,0,0,0)),(40,(0,1,0,1,0,0)),(12,(0,1,0,1,1,0)),(2,(0,1,1,-1,0,0)),(196,(0,1,1,0,0,0)),(2,(0,1,1,1,0,0)),(12,(1,-1,-1,0,-1,0))]
def typedRow66 : LPoly := [(12,(1,-1,0,-1,-1,0)),(124,(1,-1,0,0,-1,0)),(36,(1,-1,0,0,0,1)),(2,(1,-1,0,1,0,1)),(2,(1,-1,1,0,0,1)),(2,(1,0,-1,-1,-1,0)),(12,(1,0,-1,0,-1,-1)),(40,(1,0,-1,0,-1,0)),(40,(1,0,-1,0,0,0)),(2,(1,0,-1,1,0,0)),(1328,(1,0,0,0,0,0)),(12,(1,0,0,0,0,1)),(138,(1,0,0,1,0,0)),(40,(1,0,1,0,0,0)),(2,(1,0,1,1,0,0)),(10,(1,1,-1,0,-1,-1)),(2,(1,1,-1,0,0,-1)),(44,(1,1,0,0,0,-1)),(96,(1,1,0,0,0,0)),(2,(1,1,0,1,0,-1))]
def typedRow67 : LPoly := [(10,(1,1,0,1,0,0)),(14,(1,1,1,0,0,0))]
def SixPartition13R8QRVal : LPoly := (typedRow65++(typedRow66++typedRow67))

def SixPartition13R8QRaw : LPoly := SixPartition13R8QLRaw++SixPartition13R8QRRaw
def typedRow68 : LPoly := [(146,(0,0,0,0,0,1)),(146,(0,0,0,0,1,0)),(10,(0,0,0,0,1,1)),(2,(0,0,0,1,0,-1)),(1646,(0,0,0,1,0,0)),(2,(0,0,0,1,0,1)),(-50,(0,0,0,1,1,0)),(-2,(0,0,0,1,1,1)),(52,(0,0,1,-1,0,0)),(2,(0,0,1,0,-1,0)),(1646,(0,0,1,0,0,0)),(-50,(0,0,1,0,0,1)),(2,(0,0,1,0,1,0)),(-2,(0,0,1,0,1,1)),(52,(0,0,1,1,0,0)),(2,(0,1,-1,-1,0,-1)),(238,(0,1,-1,0,0,-1)),(2,(0,1,-1,1,0,-1)),(-2,(0,1,0,-1,-1,-1)),(40,(0,1,0,-1,0,-1))]
def typedRow69 : LPoly := [(44,(0,1,0,-1,0,0)),(12,(0,1,0,0,-1,-1)),(1328,(0,1,0,0,0,-1)),(1108,(0,1,0,0,0,0)),(-32,(0,1,0,0,1,0)),(40,(0,1,0,1,0,-1)),(44,(0,1,0,1,0,0)),(12,(0,1,0,1,1,0)),(2,(0,1,1,-1,0,0)),(200,(0,1,1,0,0,0)),(-2,(0,1,1,0,1,0)),(2,(0,1,1,1,0,0)),(12,(1,-1,-1,0,-1,0)),(12,(1,-1,0,-1,-1,0)),(124,(1,-1,0,0,-1,0)),(44,(1,-1,0,0,0,1)),(2,(1,-1,0,1,0,1)),(2,(1,-1,1,0,0,1)),(2,(1,0,-1,-1,-1,0)),(12,(1,0,-1,0,-1,-1))]
def typedRow70 : LPoly := [(44,(1,0,-1,0,-1,0)),(40,(1,0,-1,0,0,0)),(2,(1,0,-1,1,0,0)),(-2,(1,0,0,-1,-1,-1)),(200,(1,0,0,-1,-1,0)),(-32,(1,0,0,0,-1,-1)),(1108,(1,0,0,0,-1,0)),(1328,(1,0,0,0,0,0)),(12,(1,0,0,0,0,1)),(238,(1,0,0,1,0,0)),(2,(1,0,1,-1,-1,0)),(44,(1,0,1,0,-1,0)),(40,(1,0,1,0,0,0)),(-2,(1,0,1,0,0,1)),(2,(1,0,1,1,0,0)),(14,(1,1,-1,0,-1,-1)),(2,(1,1,-1,0,0,-1)),(14,(1,1,0,-1,-1,-1)),(168,(1,1,0,0,-1,-1)),(44,(1,1,0,0,0,-1))]
def typedRow71 : LPoly := [(168,(1,1,0,0,0,0)),(2,(1,1,0,1,0,-1)),(14,(1,1,0,1,0,0)),(14,(1,1,1,0,0,0))]
def SixPartition13R8QVal : LPoly := ((typedRow68++typedRow69)++(typedRow70++typedRow71))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition13R8PLLEq : normGapFuel 127 SixPartition13R8PLLRaw = SixPartition13R8PLLVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition13R8PLREq : normGapFuel 127 SixPartition13R8PLRRaw = SixPartition13R8PLRVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition13R8PLEq : normGapFuel 128 SixPartition13R8PLRaw = SixPartition13R8PLVal := by
  change addLP (normGapFuel 127 SixPartition13R8PLLRaw) (normGapFuel 127 SixPartition13R8PLRRaw) = SixPartition13R8PLVal
  rw [SixPartition13R8PLLEq,SixPartition13R8PLREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition13R8PRLEq : normGapFuel 127 SixPartition13R8PRLRaw = SixPartition13R8PRLVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition13R8PRRLEq : normGapFuel 126 SixPartition13R8PRRLRaw = SixPartition13R8PRRLVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition13R8PRRREq : normGapFuel 126 SixPartition13R8PRRRRaw = SixPartition13R8PRRRVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition13R8PRREq : normGapFuel 127 SixPartition13R8PRRRaw = SixPartition13R8PRRVal := by
  change addLP (normGapFuel 126 SixPartition13R8PRRLRaw) (normGapFuel 126 SixPartition13R8PRRRRaw) = SixPartition13R8PRRVal
  rw [SixPartition13R8PRRLEq,SixPartition13R8PRRREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition13R8PREq : normGapFuel 128 SixPartition13R8PRRaw = SixPartition13R8PRVal := by
  change addLP (normGapFuel 127 SixPartition13R8PRLRaw) (normGapFuel 127 SixPartition13R8PRRRaw) = SixPartition13R8PRVal
  rw [SixPartition13R8PRLEq,SixPartition13R8PRREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition13R8PEq : normGapFuel 129 SixPartition13R8PRaw = SixPartition13R8PVal := by
  change addLP (normGapFuel 128 SixPartition13R8PLRaw) (normGapFuel 128 SixPartition13R8PRRaw) = SixPartition13R8PVal
  rw [SixPartition13R8PLEq,SixPartition13R8PREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition13R8QLLEq : normGapFuel 82 SixPartition13R8QLLRaw = SixPartition13R8QLLVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition13R8QLREq : normGapFuel 82 SixPartition13R8QLRRaw = SixPartition13R8QLRVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition13R8QLEq : normGapFuel 83 SixPartition13R8QLRaw = SixPartition13R8QLVal := by
  change addLP (normGapFuel 82 SixPartition13R8QLLRaw) (normGapFuel 82 SixPartition13R8QLRRaw) = SixPartition13R8QLVal
  rw [SixPartition13R8QLLEq,SixPartition13R8QLREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition13R8QRLEq : normGapFuel 82 SixPartition13R8QRLRaw = SixPartition13R8QRLVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition13R8QRREq : normGapFuel 82 SixPartition13R8QRRRaw = SixPartition13R8QRRVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition13R8QREq : normGapFuel 83 SixPartition13R8QRRaw = SixPartition13R8QRVal := by
  change addLP (normGapFuel 82 SixPartition13R8QRLRaw) (normGapFuel 82 SixPartition13R8QRRRaw) = SixPartition13R8QRVal
  rw [SixPartition13R8QRLEq,SixPartition13R8QRREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition13R8QEq : normGapFuel 84 SixPartition13R8QRaw = SixPartition13R8QVal := by
  change addLP (normGapFuel 83 SixPartition13R8QLRaw) (normGapFuel 83 SixPartition13R8QRRaw) = SixPartition13R8QVal
  rw [SixPartition13R8QLEq,SixPartition13R8QREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixGap13CompRow8 : normGapLP SixGap13Row8=normGapLP (compLP SixGap13CertRow8.1 SixGap13CertRow8.2) := by
  change normGapFuel 129 SixPartition13R8PRaw=normGapFuel 84 SixPartition13R8QRaw
  rw [SixPartition13R8PEq,SixPartition13R8QEq]
  rfl

def typedRow72 : LPoly := [(1,(-1,-1,-1,-1,0,0)),(15,(-1,-1,-1,0,0,0)),(15,(-1,-1,0,-1,0,0)),(4,(-1,-1,0,-1,0,1)),(70,(-1,-1,0,0,0,0)),(24,(-1,-1,0,0,0,1)),(70,(-1,-1,0,0,1,1)),(15,(-1,-1,0,1,1,1)),(4,(-1,-1,1,0,0,1)),(15,(-1,-1,1,0,1,1)),(1,(-1,-1,1,1,1,1)),(4,(-1,0,-1,-1,0,0)),(-4,(-1,0,-1,0,0,-1)),(17,(-1,0,-1,0,0,0)),(25,(-1,0,-1,0,1,0)),(4,(-1,0,-1,1,1,0)),(1,(-1,0,0,-1,0,-1)),(96,(-1,0,0,-1,0,0)),(11,(-1,0,0,0,0,-1)),(298,(-1,0,0,0,0,0))]
def typedRow73 : LPoly := [(255,(-1,0,0,0,1,0)),(-13,(-1,0,0,0,1,1)),(84,(-1,0,0,1,1,0)),(-3,(-1,0,0,1,1,1)),(4,(-1,0,1,-1,0,0)),(17,(-1,0,1,0,0,0)),(25,(-1,0,1,0,1,0)),(11,(-1,0,1,0,1,1)),(4,(-1,0,1,1,1,0)),(1,(-1,0,1,1,1,1)),(4,(-1,1,-1,0,0,-1)),(4,(-1,1,0,-1,0,-1)),(24,(-1,1,0,0,0,-1)),(46,(-1,1,0,0,1,0)),(11,(-1,1,0,1,1,0)),(11,(-1,1,1,0,1,0)),(1,(-1,1,1,1,1,0)),(1,(0,-1,-1,-1,-1,0)),(4,(0,-1,-1,-1,0,0)),(-3,(0,-1,-1,0,-1,0))]
def typedRow74 : LPoly := [(84,(0,-1,-1,0,0,0)),(4,(0,-1,-1,1,0,0)),(11,(0,-1,0,-1,-1,0)),(25,(0,-1,0,-1,0,0)),(17,(0,-1,0,-1,0,1)),(-13,(0,-1,0,0,-1,0)),(255,(0,-1,0,0,0,0)),(298,(0,-1,0,0,0,1)),(11,(0,-1,0,0,1,1)),(25,(0,-1,0,1,0,0)),(17,(0,-1,0,1,0,1)),(-4,(0,-1,0,1,1,1)),(4,(0,-1,1,-1,0,1)),(96,(0,-1,1,0,0,1)),(1,(0,-1,1,0,1,1)),(4,(0,-1,1,1,0,1)),(1,(0,0,-1,-1,-1,-1)),(-1,(0,0,-1,-1,-1,0)),(-1,(0,0,-1,-1,0,-1)),(27,(0,0,-1,-1,0,0))]
def typedRow75 : LPoly := [(-4,(0,0,-1,0,-1,-1)),(3,(0,0,-1,0,-1,0)),(-23,(0,0,-1,0,0,-1)),(384,(0,0,-1,0,0,0)),(3,(0,0,-1,0,1,0)),(-1,(0,0,-1,1,0,-1)),(27,(0,0,-1,1,0,0)),(-1,(0,0,-1,1,1,0)),(-4,(0,0,0,-1,-1,-1)),(-23,(0,0,0,-1,-1,0)),(3,(0,0,0,-1,0,-1)),(384,(0,0,0,-1,0,0)),(3,(0,0,0,-1,0,1)),(8,(0,0,0,0,-1,-1)),(51,(0,0,0,0,-1,0)),(51,(0,0,0,0,0,-1)),(3817,(0,0,0,0,0,0)),(51,(0,0,0,0,0,1)),(51,(0,0,0,0,1,0)),(8,(0,0,0,0,1,1))]
def typedRow76 : LPoly := [(3,(0,0,0,1,0,-1)),(384,(0,0,0,1,0,0)),(3,(0,0,0,1,0,1)),(-23,(0,0,0,1,1,0)),(-4,(0,0,0,1,1,1)),(-1,(0,0,1,-1,-1,0)),(27,(0,0,1,-1,0,0)),(-1,(0,0,1,-1,0,1)),(3,(0,0,1,0,-1,0)),(384,(0,0,1,0,0,0)),(-23,(0,0,1,0,0,1)),(3,(0,0,1,0,1,0)),(-4,(0,0,1,0,1,1)),(27,(0,0,1,1,0,0)),(-1,(0,0,1,1,0,1)),(-1,(0,0,1,1,1,0)),(1,(0,0,1,1,1,1)),(4,(0,1,-1,-1,0,-1)),(1,(0,1,-1,0,-1,-1)),(96,(0,1,-1,0,0,-1))]
def typedRow77 : LPoly := [(4,(0,1,-1,1,0,-1)),(-4,(0,1,0,-1,-1,-1)),(17,(0,1,0,-1,0,-1)),(25,(0,1,0,-1,0,0)),(11,(0,1,0,0,-1,-1)),(298,(0,1,0,0,0,-1)),(255,(0,1,0,0,0,0)),(-13,(0,1,0,0,1,0)),(17,(0,1,0,1,0,-1)),(25,(0,1,0,1,0,0)),(11,(0,1,0,1,1,0)),(4,(0,1,1,-1,0,0)),(84,(0,1,1,0,0,0)),(-3,(0,1,1,0,1,0)),(4,(0,1,1,1,0,0)),(1,(0,1,1,1,1,0)),(1,(1,-1,-1,-1,-1,0)),(11,(1,-1,-1,0,-1,0)),(11,(1,-1,0,-1,-1,0)),(46,(1,-1,0,0,-1,0))]
def typedRow78 : LPoly := [(24,(1,-1,0,0,0,1)),(4,(1,-1,0,1,0,1)),(4,(1,-1,1,0,0,1)),(1,(1,0,-1,-1,-1,-1)),(4,(1,0,-1,-1,-1,0)),(11,(1,0,-1,0,-1,-1)),(25,(1,0,-1,0,-1,0)),(17,(1,0,-1,0,0,0)),(4,(1,0,-1,1,0,0)),(-3,(1,0,0,-1,-1,-1)),(84,(1,0,0,-1,-1,0)),(-13,(1,0,0,0,-1,-1)),(255,(1,0,0,0,-1,0)),(298,(1,0,0,0,0,0)),(11,(1,0,0,0,0,1)),(96,(1,0,0,1,0,0)),(1,(1,0,0,1,0,1)),(4,(1,0,1,-1,-1,0)),(25,(1,0,1,0,-1,0)),(17,(1,0,1,0,0,0))]
def typedRow79 : LPoly := [(-4,(1,0,1,0,0,1)),(4,(1,0,1,1,0,0)),(1,(1,1,-1,-1,-1,-1)),(15,(1,1,-1,0,-1,-1)),(4,(1,1,-1,0,0,-1)),(15,(1,1,0,-1,-1,-1)),(70,(1,1,0,0,-1,-1)),(24,(1,1,0,0,0,-1)),(70,(1,1,0,0,0,0)),(4,(1,1,0,1,0,-1)),(15,(1,1,0,1,0,0)),(15,(1,1,1,0,0,0)),(1,(1,1,1,1,0,0))]
def SixGap13Row9 : LPoly := (((typedRow72++typedRow73)++(typedRow74++typedRow75))++((typedRow76++typedRow77)++(typedRow78++typedRow79)))
def typedRow80 : Residual := [(596,(0,1,0,0,0,-1)),(366,(1,0,0,0,-1,0)),(72,(1,1,0,0,-1,-1)),(34,(0,-1,0,-1,0,1)),(768,(0,0,0,-1,0,0)),(34,(0,1,0,-1,0,-1)),(140,(1,0,0,-1,-1,0)),(30,(1,1,0,-1,-1,-1)),(8,(-1,0,-1,1,1,0)),(54,(0,0,-1,1,0,0)),(8,(0,1,-1,1,0,-1)),(46,(-1,0,-1,0,1,0)),(768,(0,0,-1,0,0,0)),(76,(0,1,-1,0,0,-1)),(46,(1,0,-1,0,-1,0)),(14,(1,1,-1,0,-1,-1)),(54,(0,0,-1,-1,0,0)),(8,(0,1,-1,-1,0,-1)),(8,(1,0,-1,-1,-1,0)),(2,(1,1,-1,-1,-1,-1))]
def typedRow81 : Residual := [(46,(0,-1,0,1,0,0)),(6,(0,0,0,1,0,-1)),(366,(0,-1,0,0,0,0)),(90,(0,0,0,0,0,-1)),(92,(1,-1,0,0,-1,0)),(46,(0,-1,0,-1,0,0)),(6,(0,0,0,-1,0,-1)),(22,(1,-1,0,-1,-1,0)),(8,(0,-1,-1,1,0,0)),(156,(0,-1,-1,0,0,0)),(22,(1,-1,-1,0,-1,0)),(22,(1,0,-1,0,-1,-1)),(8,(0,-1,-1,-1,0,0)),(2,(1,-1,-1,-1,-1,0)),(2,(1,0,-1,-1,-1,-1)),(8,(-1,-1,1,0,0,1)),(34,(-1,0,1,0,0,0)),(6,(0,0,1,0,-1,0)),(8,(-1,0,1,-1,0,0)),(48,(-1,-1,0,0,0,1))]
def typedRow82 : Residual := [(596,(-1,0,0,0,0,0)),(32,(-1,1,0,0,0,-1)),(90,(0,0,0,0,-1,0)),(22,(0,1,0,0,-1,-1)),(8,(-1,-1,0,-1,0,1)),(92,(-1,0,0,-1,0,0)),(8,(-1,1,0,-1,0,-1)),(34,(-1,0,-1,0,0,0)),(8,(-1,1,-1,0,0,-1)),(6,(0,0,-1,0,-1,0)),(2,(0,1,-1,0,-1,-1)),(8,(-1,0,-1,-1,0,0)),(56,(-1,-1,0,0,0,0)),(22,(-1,0,0,0,0,-1)),(16,(0,0,0,0,-1,-1)),(14,(-1,-1,0,-1,0,0)),(2,(-1,0,0,-1,0,-1)),(22,(0,-1,0,-1,-1,0)),(30,(-1,-1,-1,0,0,0)),(2,(-1,-1,-1,-1,0,0))]
def typedRow83 : Residual := [(2,(0,-1,-1,-1,-1,0)),(2,(0,0,-1,-1,-1,-1))]
def SixGap13CertRow9 : CertRow := ([(26,(1,1,0,0,-1,-1),(0,-1,0,0,0,0)),(6,(1,0,0,-1,-1,0),(0,0,0,0,0,-1)),(2,(0,1,-1,0,0,-1),(0,-1,0,1,0,0)),(46,(0,1,-1,0,0,-1),(0,-1,0,0,0,0)),(2,(0,1,-1,0,0,-1),(0,-1,0,-1,0,0)),(2,(1,0,1,0,-1,0),(-1,0,0,-1,0,0)),(46,(1,0,0,0,-1,0),(-1,0,0,-1,0,0)),(8,(1,0,0,-1,-1,0),(-1,1,0,0,0,-1)),(2,(1,0,-1,0,-1,0),(-1,0,0,-1,0,0)),(26,(1,0,0,0,-1,0),(-1,-1,0,0,0,0)),(8,(1,1,0,0,-1,-1),(-1,-1,0,-1,0,0)),(8,(0,1,-1,0,0,-1),(-1,-1,0,0,0,0)),(6,(0,-1,-1,0,0,0),(0,0,0,0,-1,0)),(8,(1,1,-1,0,-1,-1),(-1,-1,0,0,0,0))],((typedRow80++typedRow81)++(typedRow82++typedRow83)))
def SixPartition13R9PLLLRaw : LPoly := [(1,(-1,-1,-1,-1,0,0)),(15,(-1,-1,-1,0,0,0)),(15,(-1,-1,0,-1,0,0)),(4,(-1,-1,0,-1,0,1)),(70,(-1,-1,0,0,0,0)),(24,(-1,-1,0,0,0,1)),(70,(-1,-1,0,0,1,1)),(15,(-1,-1,0,1,1,1)),(4,(-1,-1,1,0,0,1)),(15,(-1,-1,1,0,1,1)),(1,(-1,-1,1,1,1,1)),(4,(-1,0,-1,-1,0,0)),(-4,(-1,0,-1,0,0,-1)),(17,(-1,0,-1,0,0,0)),(25,(-1,0,-1,0,1,0)),(4,(-1,0,-1,1,1,0)),(1,(-1,0,0,-1,0,-1)),(96,(-1,0,0,-1,0,0)),(11,(-1,0,0,0,0,-1))]
def SixPartition13R9PLLLVal : LPoly := [(11,(1,0,0,0,0,1)),(96,(1,0,0,1,0,0)),(1,(1,0,0,1,0,1)),(4,(1,0,1,-1,-1,0)),(25,(1,0,1,0,-1,0)),(17,(1,0,1,0,0,0)),(-4,(1,0,1,0,0,1)),(4,(1,0,1,1,0,0)),(1,(1,1,-1,-1,-1,-1)),(15,(1,1,-1,0,-1,-1)),(4,(1,1,-1,0,0,-1)),(15,(1,1,0,-1,-1,-1)),(70,(1,1,0,0,-1,-1)),(24,(1,1,0,0,0,-1)),(70,(1,1,0,0,0,0)),(4,(1,1,0,1,0,-1)),(15,(1,1,0,1,0,0)),(15,(1,1,1,0,0,0)),(1,(1,1,1,1,0,0))]

def SixPartition13R9PLLRRaw : LPoly := [(298,(-1,0,0,0,0,0)),(255,(-1,0,0,0,1,0)),(-13,(-1,0,0,0,1,1)),(84,(-1,0,0,1,1,0)),(-3,(-1,0,0,1,1,1)),(4,(-1,0,1,-1,0,0)),(17,(-1,0,1,0,0,0)),(25,(-1,0,1,0,1,0)),(11,(-1,0,1,0,1,1)),(4,(-1,0,1,1,1,0)),(1,(-1,0,1,1,1,1)),(4,(-1,1,-1,0,0,-1)),(4,(-1,1,0,-1,0,-1)),(24,(-1,1,0,0,0,-1)),(46,(-1,1,0,0,1,0)),(11,(-1,1,0,1,1,0)),(11,(-1,1,1,0,1,0)),(1,(-1,1,1,1,1,0)),(1,(0,-1,-1,-1,-1,0))]
def SixPartition13R9PLLRVal : LPoly := [(1,(0,1,1,1,1,0)),(1,(1,-1,-1,-1,-1,0)),(11,(1,-1,-1,0,-1,0)),(11,(1,-1,0,-1,-1,0)),(46,(1,-1,0,0,-1,0)),(24,(1,-1,0,0,0,1)),(4,(1,-1,0,1,0,1)),(4,(1,-1,1,0,0,1)),(1,(1,0,-1,-1,-1,-1)),(4,(1,0,-1,-1,-1,0)),(11,(1,0,-1,0,-1,-1)),(25,(1,0,-1,0,-1,0)),(17,(1,0,-1,0,0,0)),(4,(1,0,-1,1,0,0)),(-3,(1,0,0,-1,-1,-1)),(84,(1,0,0,-1,-1,0)),(-13,(1,0,0,0,-1,-1)),(255,(1,0,0,0,-1,0)),(298,(1,0,0,0,0,0))]

def SixPartition13R9PLLRaw : LPoly := SixPartition13R9PLLLRaw++SixPartition13R9PLLRRaw
def typedRow84 : LPoly := [(1,(0,1,1,1,1,0)),(1,(1,-1,-1,-1,-1,0)),(11,(1,-1,-1,0,-1,0)),(11,(1,-1,0,-1,-1,0)),(46,(1,-1,0,0,-1,0)),(24,(1,-1,0,0,0,1)),(4,(1,-1,0,1,0,1)),(4,(1,-1,1,0,0,1)),(1,(1,0,-1,-1,-1,-1)),(4,(1,0,-1,-1,-1,0)),(11,(1,0,-1,0,-1,-1)),(25,(1,0,-1,0,-1,0)),(17,(1,0,-1,0,0,0)),(4,(1,0,-1,1,0,0)),(-3,(1,0,0,-1,-1,-1)),(84,(1,0,0,-1,-1,0)),(-13,(1,0,0,0,-1,-1)),(255,(1,0,0,0,-1,0)),(298,(1,0,0,0,0,0)),(11,(1,0,0,0,0,1))]
def typedRow85 : LPoly := [(96,(1,0,0,1,0,0)),(1,(1,0,0,1,0,1)),(4,(1,0,1,-1,-1,0)),(25,(1,0,1,0,-1,0)),(17,(1,0,1,0,0,0)),(-4,(1,0,1,0,0,1)),(4,(1,0,1,1,0,0)),(1,(1,1,-1,-1,-1,-1)),(15,(1,1,-1,0,-1,-1)),(4,(1,1,-1,0,0,-1)),(15,(1,1,0,-1,-1,-1)),(70,(1,1,0,0,-1,-1)),(24,(1,1,0,0,0,-1)),(70,(1,1,0,0,0,0)),(4,(1,1,0,1,0,-1)),(15,(1,1,0,1,0,0)),(15,(1,1,1,0,0,0)),(1,(1,1,1,1,0,0))]
def SixPartition13R9PLLVal : LPoly := (typedRow84++typedRow85)

def SixPartition13R9PLRLRaw : LPoly := [(4,(0,-1,-1,-1,0,0)),(-3,(0,-1,-1,0,-1,0)),(84,(0,-1,-1,0,0,0)),(4,(0,-1,-1,1,0,0)),(11,(0,-1,0,-1,-1,0)),(25,(0,-1,0,-1,0,0)),(17,(0,-1,0,-1,0,1)),(-13,(0,-1,0,0,-1,0)),(255,(0,-1,0,0,0,0)),(298,(0,-1,0,0,0,1)),(11,(0,-1,0,0,1,1)),(25,(0,-1,0,1,0,0)),(17,(0,-1,0,1,0,1)),(-4,(0,-1,0,1,1,1)),(4,(0,-1,1,-1,0,1)),(96,(0,-1,1,0,0,1)),(1,(0,-1,1,0,1,1)),(4,(0,-1,1,1,0,1)),(1,(0,0,-1,-1,-1,-1))]
def SixPartition13R9PLRLVal : LPoly := [(1,(0,0,1,1,1,1)),(4,(0,1,-1,-1,0,-1)),(1,(0,1,-1,0,-1,-1)),(96,(0,1,-1,0,0,-1)),(4,(0,1,-1,1,0,-1)),(-4,(0,1,0,-1,-1,-1)),(17,(0,1,0,-1,0,-1)),(25,(0,1,0,-1,0,0)),(11,(0,1,0,0,-1,-1)),(298,(0,1,0,0,0,-1)),(255,(0,1,0,0,0,0)),(-13,(0,1,0,0,1,0)),(17,(0,1,0,1,0,-1)),(25,(0,1,0,1,0,0)),(11,(0,1,0,1,1,0)),(4,(0,1,1,-1,0,0)),(84,(0,1,1,0,0,0)),(-3,(0,1,1,0,1,0)),(4,(0,1,1,1,0,0))]

def SixPartition13R9PLRRRaw : LPoly := [(-1,(0,0,-1,-1,-1,0)),(-1,(0,0,-1,-1,0,-1)),(27,(0,0,-1,-1,0,0)),(-4,(0,0,-1,0,-1,-1)),(3,(0,0,-1,0,-1,0)),(-23,(0,0,-1,0,0,-1)),(384,(0,0,-1,0,0,0)),(3,(0,0,-1,0,1,0)),(-1,(0,0,-1,1,0,-1)),(27,(0,0,-1,1,0,0)),(-1,(0,0,-1,1,1,0)),(-4,(0,0,0,-1,-1,-1)),(-23,(0,0,0,-1,-1,0)),(3,(0,0,0,-1,0,-1)),(384,(0,0,0,-1,0,0)),(3,(0,0,0,-1,0,1)),(8,(0,0,0,0,-1,-1)),(51,(0,0,0,0,-1,0)),(51,(0,0,0,0,0,-1))]
def SixPartition13R9PLRRVal : LPoly := [(51,(0,0,0,0,0,1)),(51,(0,0,0,0,1,0)),(8,(0,0,0,0,1,1)),(3,(0,0,0,1,0,-1)),(384,(0,0,0,1,0,0)),(3,(0,0,0,1,0,1)),(-23,(0,0,0,1,1,0)),(-4,(0,0,0,1,1,1)),(-1,(0,0,1,-1,-1,0)),(27,(0,0,1,-1,0,0)),(-1,(0,0,1,-1,0,1)),(3,(0,0,1,0,-1,0)),(384,(0,0,1,0,0,0)),(-23,(0,0,1,0,0,1)),(3,(0,0,1,0,1,0)),(-4,(0,0,1,0,1,1)),(27,(0,0,1,1,0,0)),(-1,(0,0,1,1,0,1)),(-1,(0,0,1,1,1,0))]

def SixPartition13R9PLRRaw : LPoly := SixPartition13R9PLRLRaw++SixPartition13R9PLRRRaw
def typedRow86 : LPoly := [(51,(0,0,0,0,0,1)),(51,(0,0,0,0,1,0)),(8,(0,0,0,0,1,1)),(3,(0,0,0,1,0,-1)),(384,(0,0,0,1,0,0)),(3,(0,0,0,1,0,1)),(-23,(0,0,0,1,1,0)),(-4,(0,0,0,1,1,1)),(-1,(0,0,1,-1,-1,0)),(27,(0,0,1,-1,0,0)),(-1,(0,0,1,-1,0,1)),(3,(0,0,1,0,-1,0)),(384,(0,0,1,0,0,0)),(-23,(0,0,1,0,0,1)),(3,(0,0,1,0,1,0)),(-4,(0,0,1,0,1,1)),(27,(0,0,1,1,0,0)),(-1,(0,0,1,1,0,1)),(-1,(0,0,1,1,1,0)),(1,(0,0,1,1,1,1))]
def typedRow87 : LPoly := [(4,(0,1,-1,-1,0,-1)),(1,(0,1,-1,0,-1,-1)),(96,(0,1,-1,0,0,-1)),(4,(0,1,-1,1,0,-1)),(-4,(0,1,0,-1,-1,-1)),(17,(0,1,0,-1,0,-1)),(25,(0,1,0,-1,0,0)),(11,(0,1,0,0,-1,-1)),(298,(0,1,0,0,0,-1)),(255,(0,1,0,0,0,0)),(-13,(0,1,0,0,1,0)),(17,(0,1,0,1,0,-1)),(25,(0,1,0,1,0,0)),(11,(0,1,0,1,1,0)),(4,(0,1,1,-1,0,0)),(84,(0,1,1,0,0,0)),(-3,(0,1,1,0,1,0)),(4,(0,1,1,1,0,0))]
def SixPartition13R9PLRVal : LPoly := (typedRow86++typedRow87)

def SixPartition13R9PLRaw : LPoly := SixPartition13R9PLLRaw++SixPartition13R9PLRRaw
def typedRow88 : LPoly := [(51,(0,0,0,0,0,1)),(51,(0,0,0,0,1,0)),(8,(0,0,0,0,1,1)),(3,(0,0,0,1,0,-1)),(384,(0,0,0,1,0,0)),(3,(0,0,0,1,0,1)),(-23,(0,0,0,1,1,0)),(-4,(0,0,0,1,1,1)),(-1,(0,0,1,-1,-1,0)),(27,(0,0,1,-1,0,0)),(-1,(0,0,1,-1,0,1)),(3,(0,0,1,0,-1,0)),(384,(0,0,1,0,0,0)),(-23,(0,0,1,0,0,1)),(3,(0,0,1,0,1,0)),(-4,(0,0,1,0,1,1)),(27,(0,0,1,1,0,0)),(-1,(0,0,1,1,0,1)),(-1,(0,0,1,1,1,0)),(1,(0,0,1,1,1,1))]
def typedRow89 : LPoly := [(4,(0,1,-1,-1,0,-1)),(1,(0,1,-1,0,-1,-1)),(96,(0,1,-1,0,0,-1)),(4,(0,1,-1,1,0,-1)),(-4,(0,1,0,-1,-1,-1)),(17,(0,1,0,-1,0,-1)),(25,(0,1,0,-1,0,0)),(11,(0,1,0,0,-1,-1)),(298,(0,1,0,0,0,-1)),(255,(0,1,0,0,0,0)),(-13,(0,1,0,0,1,0)),(17,(0,1,0,1,0,-1)),(25,(0,1,0,1,0,0)),(11,(0,1,0,1,1,0)),(4,(0,1,1,-1,0,0)),(84,(0,1,1,0,0,0)),(-3,(0,1,1,0,1,0)),(4,(0,1,1,1,0,0)),(1,(0,1,1,1,1,0)),(1,(1,-1,-1,-1,-1,0))]
def typedRow90 : LPoly := [(11,(1,-1,-1,0,-1,0)),(11,(1,-1,0,-1,-1,0)),(46,(1,-1,0,0,-1,0)),(24,(1,-1,0,0,0,1)),(4,(1,-1,0,1,0,1)),(4,(1,-1,1,0,0,1)),(1,(1,0,-1,-1,-1,-1)),(4,(1,0,-1,-1,-1,0)),(11,(1,0,-1,0,-1,-1)),(25,(1,0,-1,0,-1,0)),(17,(1,0,-1,0,0,0)),(4,(1,0,-1,1,0,0)),(-3,(1,0,0,-1,-1,-1)),(84,(1,0,0,-1,-1,0)),(-13,(1,0,0,0,-1,-1)),(255,(1,0,0,0,-1,0)),(298,(1,0,0,0,0,0)),(11,(1,0,0,0,0,1)),(96,(1,0,0,1,0,0)),(1,(1,0,0,1,0,1))]
def typedRow91 : LPoly := [(4,(1,0,1,-1,-1,0)),(25,(1,0,1,0,-1,0)),(17,(1,0,1,0,0,0)),(-4,(1,0,1,0,0,1)),(4,(1,0,1,1,0,0)),(1,(1,1,-1,-1,-1,-1)),(15,(1,1,-1,0,-1,-1)),(4,(1,1,-1,0,0,-1)),(15,(1,1,0,-1,-1,-1)),(70,(1,1,0,0,-1,-1)),(24,(1,1,0,0,0,-1)),(70,(1,1,0,0,0,0)),(4,(1,1,0,1,0,-1)),(15,(1,1,0,1,0,0)),(15,(1,1,1,0,0,0)),(1,(1,1,1,1,0,0))]
def SixPartition13R9PLVal : LPoly := ((typedRow88++typedRow89)++(typedRow90++typedRow91))

def SixPartition13R9PRLLRaw : LPoly := [(3817,(0,0,0,0,0,0)),(51,(0,0,0,0,0,1)),(51,(0,0,0,0,1,0)),(8,(0,0,0,0,1,1)),(3,(0,0,0,1,0,-1)),(384,(0,0,0,1,0,0)),(3,(0,0,0,1,0,1)),(-23,(0,0,0,1,1,0)),(-4,(0,0,0,1,1,1)),(-1,(0,0,1,-1,-1,0)),(27,(0,0,1,-1,0,0)),(-1,(0,0,1,-1,0,1)),(3,(0,0,1,0,-1,0)),(384,(0,0,1,0,0,0)),(-23,(0,0,1,0,0,1)),(3,(0,0,1,0,1,0)),(-4,(0,0,1,0,1,1)),(27,(0,0,1,1,0,0)),(-1,(0,0,1,1,0,1))]
def SixPartition13R9PRLLVal : LPoly := [(51,(0,0,0,0,0,1)),(51,(0,0,0,0,1,0)),(8,(0,0,0,0,1,1)),(3,(0,0,0,1,0,-1)),(384,(0,0,0,1,0,0)),(3,(0,0,0,1,0,1)),(-23,(0,0,0,1,1,0)),(-4,(0,0,0,1,1,1)),(-1,(0,0,1,-1,-1,0)),(27,(0,0,1,-1,0,0)),(-1,(0,0,1,-1,0,1)),(3,(0,0,1,0,-1,0)),(384,(0,0,1,0,0,0)),(-23,(0,0,1,0,0,1)),(3,(0,0,1,0,1,0)),(-4,(0,0,1,0,1,1)),(27,(0,0,1,1,0,0)),(-1,(0,0,1,1,0,1))]

def SixPartition13R9PRLRRaw : LPoly := [(-1,(0,0,1,1,1,0)),(1,(0,0,1,1,1,1)),(4,(0,1,-1,-1,0,-1)),(1,(0,1,-1,0,-1,-1)),(96,(0,1,-1,0,0,-1)),(4,(0,1,-1,1,0,-1)),(-4,(0,1,0,-1,-1,-1)),(17,(0,1,0,-1,0,-1)),(25,(0,1,0,-1,0,0)),(11,(0,1,0,0,-1,-1)),(298,(0,1,0,0,0,-1)),(255,(0,1,0,0,0,0)),(-13,(0,1,0,0,1,0)),(17,(0,1,0,1,0,-1)),(25,(0,1,0,1,0,0)),(11,(0,1,0,1,1,0)),(4,(0,1,1,-1,0,0)),(84,(0,1,1,0,0,0)),(-3,(0,1,1,0,1,0))]
def SixPartition13R9PRLRVal : LPoly := [(-1,(0,0,1,1,1,0)),(1,(0,0,1,1,1,1)),(4,(0,1,-1,-1,0,-1)),(1,(0,1,-1,0,-1,-1)),(96,(0,1,-1,0,0,-1)),(4,(0,1,-1,1,0,-1)),(-4,(0,1,0,-1,-1,-1)),(17,(0,1,0,-1,0,-1)),(25,(0,1,0,-1,0,0)),(11,(0,1,0,0,-1,-1)),(298,(0,1,0,0,0,-1)),(255,(0,1,0,0,0,0)),(-13,(0,1,0,0,1,0)),(17,(0,1,0,1,0,-1)),(25,(0,1,0,1,0,0)),(11,(0,1,0,1,1,0)),(4,(0,1,1,-1,0,0)),(84,(0,1,1,0,0,0)),(-3,(0,1,1,0,1,0))]

def SixPartition13R9PRLRaw : LPoly := SixPartition13R9PRLLRaw++SixPartition13R9PRLRRaw
def typedRow92 : LPoly := [(51,(0,0,0,0,0,1)),(51,(0,0,0,0,1,0)),(8,(0,0,0,0,1,1)),(3,(0,0,0,1,0,-1)),(384,(0,0,0,1,0,0)),(3,(0,0,0,1,0,1)),(-23,(0,0,0,1,1,0)),(-4,(0,0,0,1,1,1)),(-1,(0,0,1,-1,-1,0)),(27,(0,0,1,-1,0,0)),(-1,(0,0,1,-1,0,1)),(3,(0,0,1,0,-1,0)),(384,(0,0,1,0,0,0)),(-23,(0,0,1,0,0,1)),(3,(0,0,1,0,1,0)),(-4,(0,0,1,0,1,1)),(27,(0,0,1,1,0,0)),(-1,(0,0,1,1,0,1)),(-1,(0,0,1,1,1,0)),(1,(0,0,1,1,1,1))]
def typedRow93 : LPoly := [(4,(0,1,-1,-1,0,-1)),(1,(0,1,-1,0,-1,-1)),(96,(0,1,-1,0,0,-1)),(4,(0,1,-1,1,0,-1)),(-4,(0,1,0,-1,-1,-1)),(17,(0,1,0,-1,0,-1)),(25,(0,1,0,-1,0,0)),(11,(0,1,0,0,-1,-1)),(298,(0,1,0,0,0,-1)),(255,(0,1,0,0,0,0)),(-13,(0,1,0,0,1,0)),(17,(0,1,0,1,0,-1)),(25,(0,1,0,1,0,0)),(11,(0,1,0,1,1,0)),(4,(0,1,1,-1,0,0)),(84,(0,1,1,0,0,0)),(-3,(0,1,1,0,1,0))]
def SixPartition13R9PRLVal : LPoly := (typedRow92++typedRow93)

def SixPartition13R9PRRLRaw : LPoly := [(4,(0,1,1,1,0,0)),(1,(0,1,1,1,1,0)),(1,(1,-1,-1,-1,-1,0)),(11,(1,-1,-1,0,-1,0)),(11,(1,-1,0,-1,-1,0)),(46,(1,-1,0,0,-1,0)),(24,(1,-1,0,0,0,1)),(4,(1,-1,0,1,0,1)),(4,(1,-1,1,0,0,1)),(1,(1,0,-1,-1,-1,-1)),(4,(1,0,-1,-1,-1,0)),(11,(1,0,-1,0,-1,-1)),(25,(1,0,-1,0,-1,0)),(17,(1,0,-1,0,0,0)),(4,(1,0,-1,1,0,0)),(-3,(1,0,0,-1,-1,-1)),(84,(1,0,0,-1,-1,0)),(-13,(1,0,0,0,-1,-1)),(255,(1,0,0,0,-1,0))]
def SixPartition13R9PRRLVal : LPoly := [(4,(0,1,1,1,0,0)),(1,(0,1,1,1,1,0)),(1,(1,-1,-1,-1,-1,0)),(11,(1,-1,-1,0,-1,0)),(11,(1,-1,0,-1,-1,0)),(46,(1,-1,0,0,-1,0)),(24,(1,-1,0,0,0,1)),(4,(1,-1,0,1,0,1)),(4,(1,-1,1,0,0,1)),(1,(1,0,-1,-1,-1,-1)),(4,(1,0,-1,-1,-1,0)),(11,(1,0,-1,0,-1,-1)),(25,(1,0,-1,0,-1,0)),(17,(1,0,-1,0,0,0)),(4,(1,0,-1,1,0,0)),(-3,(1,0,0,-1,-1,-1)),(84,(1,0,0,-1,-1,0)),(-13,(1,0,0,0,-1,-1)),(255,(1,0,0,0,-1,0))]

def SixPartition13R9PRRRRaw : LPoly := [(298,(1,0,0,0,0,0)),(11,(1,0,0,0,0,1)),(96,(1,0,0,1,0,0)),(1,(1,0,0,1,0,1)),(4,(1,0,1,-1,-1,0)),(25,(1,0,1,0,-1,0)),(17,(1,0,1,0,0,0)),(-4,(1,0,1,0,0,1)),(4,(1,0,1,1,0,0)),(1,(1,1,-1,-1,-1,-1)),(15,(1,1,-1,0,-1,-1)),(4,(1,1,-1,0,0,-1)),(15,(1,1,0,-1,-1,-1)),(70,(1,1,0,0,-1,-1)),(24,(1,1,0,0,0,-1)),(70,(1,1,0,0,0,0)),(4,(1,1,0,1,0,-1)),(15,(1,1,0,1,0,0)),(15,(1,1,1,0,0,0)),(1,(1,1,1,1,0,0))]
def SixPartition13R9PRRRVal : LPoly := [(298,(1,0,0,0,0,0)),(11,(1,0,0,0,0,1)),(96,(1,0,0,1,0,0)),(1,(1,0,0,1,0,1)),(4,(1,0,1,-1,-1,0)),(25,(1,0,1,0,-1,0)),(17,(1,0,1,0,0,0)),(-4,(1,0,1,0,0,1)),(4,(1,0,1,1,0,0)),(1,(1,1,-1,-1,-1,-1)),(15,(1,1,-1,0,-1,-1)),(4,(1,1,-1,0,0,-1)),(15,(1,1,0,-1,-1,-1)),(70,(1,1,0,0,-1,-1)),(24,(1,1,0,0,0,-1)),(70,(1,1,0,0,0,0)),(4,(1,1,0,1,0,-1)),(15,(1,1,0,1,0,0)),(15,(1,1,1,0,0,0)),(1,(1,1,1,1,0,0))]

def SixPartition13R9PRRRaw : LPoly := SixPartition13R9PRRLRaw++SixPartition13R9PRRRRaw
def typedRow94 : LPoly := [(4,(0,1,1,1,0,0)),(1,(0,1,1,1,1,0)),(1,(1,-1,-1,-1,-1,0)),(11,(1,-1,-1,0,-1,0)),(11,(1,-1,0,-1,-1,0)),(46,(1,-1,0,0,-1,0)),(24,(1,-1,0,0,0,1)),(4,(1,-1,0,1,0,1)),(4,(1,-1,1,0,0,1)),(1,(1,0,-1,-1,-1,-1)),(4,(1,0,-1,-1,-1,0)),(11,(1,0,-1,0,-1,-1)),(25,(1,0,-1,0,-1,0)),(17,(1,0,-1,0,0,0)),(4,(1,0,-1,1,0,0)),(-3,(1,0,0,-1,-1,-1)),(84,(1,0,0,-1,-1,0)),(-13,(1,0,0,0,-1,-1)),(255,(1,0,0,0,-1,0)),(298,(1,0,0,0,0,0))]
def typedRow95 : LPoly := [(11,(1,0,0,0,0,1)),(96,(1,0,0,1,0,0)),(1,(1,0,0,1,0,1)),(4,(1,0,1,-1,-1,0)),(25,(1,0,1,0,-1,0)),(17,(1,0,1,0,0,0)),(-4,(1,0,1,0,0,1)),(4,(1,0,1,1,0,0)),(1,(1,1,-1,-1,-1,-1)),(15,(1,1,-1,0,-1,-1)),(4,(1,1,-1,0,0,-1)),(15,(1,1,0,-1,-1,-1)),(70,(1,1,0,0,-1,-1)),(24,(1,1,0,0,0,-1)),(70,(1,1,0,0,0,0)),(4,(1,1,0,1,0,-1)),(15,(1,1,0,1,0,0)),(15,(1,1,1,0,0,0)),(1,(1,1,1,1,0,0))]
def SixPartition13R9PRRVal : LPoly := (typedRow94++typedRow95)

def SixPartition13R9PRRaw : LPoly := SixPartition13R9PRLRaw++SixPartition13R9PRRRaw
def typedRow96 : LPoly := [(51,(0,0,0,0,0,1)),(51,(0,0,0,0,1,0)),(8,(0,0,0,0,1,1)),(3,(0,0,0,1,0,-1)),(384,(0,0,0,1,0,0)),(3,(0,0,0,1,0,1)),(-23,(0,0,0,1,1,0)),(-4,(0,0,0,1,1,1)),(-1,(0,0,1,-1,-1,0)),(27,(0,0,1,-1,0,0)),(-1,(0,0,1,-1,0,1)),(3,(0,0,1,0,-1,0)),(384,(0,0,1,0,0,0)),(-23,(0,0,1,0,0,1)),(3,(0,0,1,0,1,0)),(-4,(0,0,1,0,1,1)),(27,(0,0,1,1,0,0)),(-1,(0,0,1,1,0,1)),(-1,(0,0,1,1,1,0)),(1,(0,0,1,1,1,1))]
def typedRow97 : LPoly := [(4,(0,1,-1,-1,0,-1)),(1,(0,1,-1,0,-1,-1)),(96,(0,1,-1,0,0,-1)),(4,(0,1,-1,1,0,-1)),(-4,(0,1,0,-1,-1,-1)),(17,(0,1,0,-1,0,-1)),(25,(0,1,0,-1,0,0)),(11,(0,1,0,0,-1,-1)),(298,(0,1,0,0,0,-1)),(255,(0,1,0,0,0,0)),(-13,(0,1,0,0,1,0)),(17,(0,1,0,1,0,-1)),(25,(0,1,0,1,0,0)),(11,(0,1,0,1,1,0)),(4,(0,1,1,-1,0,0)),(84,(0,1,1,0,0,0)),(-3,(0,1,1,0,1,0)),(4,(0,1,1,1,0,0)),(1,(0,1,1,1,1,0)),(1,(1,-1,-1,-1,-1,0))]
def typedRow98 : LPoly := [(11,(1,-1,-1,0,-1,0)),(11,(1,-1,0,-1,-1,0)),(46,(1,-1,0,0,-1,0)),(24,(1,-1,0,0,0,1)),(4,(1,-1,0,1,0,1)),(4,(1,-1,1,0,0,1)),(1,(1,0,-1,-1,-1,-1)),(4,(1,0,-1,-1,-1,0)),(11,(1,0,-1,0,-1,-1)),(25,(1,0,-1,0,-1,0)),(17,(1,0,-1,0,0,0)),(4,(1,0,-1,1,0,0)),(-3,(1,0,0,-1,-1,-1)),(84,(1,0,0,-1,-1,0)),(-13,(1,0,0,0,-1,-1)),(255,(1,0,0,0,-1,0)),(298,(1,0,0,0,0,0)),(11,(1,0,0,0,0,1)),(96,(1,0,0,1,0,0)),(1,(1,0,0,1,0,1))]
def typedRow99 : LPoly := [(4,(1,0,1,-1,-1,0)),(25,(1,0,1,0,-1,0)),(17,(1,0,1,0,0,0)),(-4,(1,0,1,0,0,1)),(4,(1,0,1,1,0,0)),(1,(1,1,-1,-1,-1,-1)),(15,(1,1,-1,0,-1,-1)),(4,(1,1,-1,0,0,-1)),(15,(1,1,0,-1,-1,-1)),(70,(1,1,0,0,-1,-1)),(24,(1,1,0,0,0,-1)),(70,(1,1,0,0,0,0)),(4,(1,1,0,1,0,-1)),(15,(1,1,0,1,0,0)),(15,(1,1,1,0,0,0)),(1,(1,1,1,1,0,0))]
def SixPartition13R9PRVal : LPoly := ((typedRow96++typedRow97)++(typedRow98++typedRow99))

def SixPartition13R9PRaw : LPoly := SixPartition13R9PLRaw++SixPartition13R9PRRaw
def typedRow100 : LPoly := [(102,(0,0,0,0,0,1)),(102,(0,0,0,0,1,0)),(16,(0,0,0,0,1,1)),(6,(0,0,0,1,0,-1)),(768,(0,0,0,1,0,0)),(6,(0,0,0,1,0,1)),(-46,(0,0,0,1,1,0)),(-8,(0,0,0,1,1,1)),(-2,(0,0,1,-1,-1,0)),(54,(0,0,1,-1,0,0)),(-2,(0,0,1,-1,0,1)),(6,(0,0,1,0,-1,0)),(768,(0,0,1,0,0,0)),(-46,(0,0,1,0,0,1)),(6,(0,0,1,0,1,0)),(-8,(0,0,1,0,1,1)),(54,(0,0,1,1,0,0)),(-2,(0,0,1,1,0,1)),(-2,(0,0,1,1,1,0)),(2,(0,0,1,1,1,1))]
def typedRow101 : LPoly := [(8,(0,1,-1,-1,0,-1)),(2,(0,1,-1,0,-1,-1)),(192,(0,1,-1,0,0,-1)),(8,(0,1,-1,1,0,-1)),(-8,(0,1,0,-1,-1,-1)),(34,(0,1,0,-1,0,-1)),(50,(0,1,0,-1,0,0)),(22,(0,1,0,0,-1,-1)),(596,(0,1,0,0,0,-1)),(510,(0,1,0,0,0,0)),(-26,(0,1,0,0,1,0)),(34,(0,1,0,1,0,-1)),(50,(0,1,0,1,0,0)),(22,(0,1,0,1,1,0)),(8,(0,1,1,-1,0,0)),(168,(0,1,1,0,0,0)),(-6,(0,1,1,0,1,0)),(8,(0,1,1,1,0,0)),(2,(0,1,1,1,1,0)),(2,(1,-1,-1,-1,-1,0))]
def typedRow102 : LPoly := [(22,(1,-1,-1,0,-1,0)),(22,(1,-1,0,-1,-1,0)),(92,(1,-1,0,0,-1,0)),(48,(1,-1,0,0,0,1)),(8,(1,-1,0,1,0,1)),(8,(1,-1,1,0,0,1)),(2,(1,0,-1,-1,-1,-1)),(8,(1,0,-1,-1,-1,0)),(22,(1,0,-1,0,-1,-1)),(50,(1,0,-1,0,-1,0)),(34,(1,0,-1,0,0,0)),(8,(1,0,-1,1,0,0)),(-6,(1,0,0,-1,-1,-1)),(168,(1,0,0,-1,-1,0)),(-26,(1,0,0,0,-1,-1)),(510,(1,0,0,0,-1,0)),(596,(1,0,0,0,0,0)),(22,(1,0,0,0,0,1)),(192,(1,0,0,1,0,0)),(2,(1,0,0,1,0,1))]
def typedRow103 : LPoly := [(8,(1,0,1,-1,-1,0)),(50,(1,0,1,0,-1,0)),(34,(1,0,1,0,0,0)),(-8,(1,0,1,0,0,1)),(8,(1,0,1,1,0,0)),(2,(1,1,-1,-1,-1,-1)),(30,(1,1,-1,0,-1,-1)),(8,(1,1,-1,0,0,-1)),(30,(1,1,0,-1,-1,-1)),(140,(1,1,0,0,-1,-1)),(48,(1,1,0,0,0,-1)),(140,(1,1,0,0,0,0)),(8,(1,1,0,1,0,-1)),(30,(1,1,0,1,0,0)),(30,(1,1,1,0,0,0)),(2,(1,1,1,1,0,0))]
def SixPartition13R9PVal : LPoly := ((typedRow100++typedRow101)++(typedRow102++typedRow103))

def typedRow104 : LPoly := [(52,(1,1,0,0,-1,-1)),(52,(0,-1,0,0,0,0)),(-26,(1,0,0,0,-1,-1)),(12,(1,0,0,-1,-1,0)),(12,(0,0,0,0,0,-1)),(-6,(1,0,0,-1,-1,-1)),(4,(0,1,-1,0,0,-1)),(4,(0,-1,0,1,0,0)),(-2,(0,0,-1,1,0,-1)),(92,(0,1,-1,0,0,-1)),(92,(0,-1,0,0,0,0)),(-46,(0,0,-1,0,0,-1)),(4,(0,1,-1,0,0,-1)),(4,(0,-1,0,-1,0,0)),(-2,(0,0,-1,-1,0,-1)),(4,(1,0,1,0,-1,0)),(4,(-1,0,0,-1,0,0)),(-2,(0,0,1,-1,-1,0)),(92,(1,0,0,0,-1,0)),(92,(-1,0,0,-1,0,0))]
def typedRow105 : LPoly := [(-46,(0,0,0,-1,-1,0)),(16,(1,0,0,-1,-1,0)),(16,(-1,1,0,0,0,-1)),(-8,(0,1,0,-1,-1,-1)),(4,(1,0,-1,0,-1,0)),(4,(-1,0,0,-1,0,0))]
def SixPartition13R9QLLRaw : LPoly := (typedRow104++typedRow105)
def SixPartition13R9QLLVal : LPoly := [(12,(0,0,0,0,0,1)),(-46,(0,0,0,1,1,0)),(-2,(0,0,1,-1,-1,0)),(-2,(0,0,1,-1,0,1)),(-46,(0,0,1,0,0,1)),(-2,(0,0,1,1,0,1)),(100,(0,1,-1,0,0,-1)),(-8,(0,1,0,-1,-1,-1)),(4,(0,1,0,-1,0,0)),(144,(0,1,0,0,0,0)),(4,(0,1,0,1,0,0)),(16,(1,-1,0,0,0,1)),(4,(1,0,-1,0,-1,0)),(-6,(1,0,0,-1,-1,-1)),(28,(1,0,0,-1,-1,0)),(-26,(1,0,0,0,-1,-1)),(92,(1,0,0,0,-1,0)),(100,(1,0,0,1,0,0)),(4,(1,0,1,0,-1,0)),(52,(1,1,0,0,-1,-1))]

def typedRow106 : LPoly := [(-2,(0,0,-1,-1,-1,0)),(52,(1,0,0,0,-1,0)),(52,(-1,-1,0,0,0,0)),(-26,(0,-1,0,0,-1,0)),(16,(1,1,0,0,-1,-1)),(16,(-1,-1,0,-1,0,0)),(-8,(0,0,0,-1,-1,-1)),(16,(0,1,-1,0,0,-1)),(16,(-1,-1,0,0,0,0)),(-8,(-1,0,-1,0,0,-1)),(12,(0,-1,-1,0,0,0)),(12,(0,0,0,0,-1,0)),(-6,(0,-1,-1,0,-1,0)),(16,(1,1,-1,0,-1,-1)),(16,(-1,-1,0,0,0,0)),(-8,(0,0,-1,0,-1,-1)),(596,(0,1,0,0,0,-1)),(366,(1,0,0,0,-1,0)),(72,(1,1,0,0,-1,-1)),(34,(0,-1,0,-1,0,1))]
def typedRow107 : LPoly := [(768,(0,0,0,-1,0,0)),(34,(0,1,0,-1,0,-1)),(140,(1,0,0,-1,-1,0)),(30,(1,1,0,-1,-1,-1)),(8,(-1,0,-1,1,1,0)),(54,(0,0,-1,1,0,0))]
def SixPartition13R9QLRRaw : LPoly := (typedRow106++typedRow107)
def typedRow108 : LPoly := [(12,(0,0,0,0,1,0)),(768,(0,0,0,1,0,0)),(-8,(0,0,0,1,1,1)),(54,(0,0,1,-1,0,0)),(-8,(0,0,1,0,1,1)),(-2,(0,0,1,1,1,0)),(16,(0,1,-1,0,0,-1)),(34,(0,1,0,-1,0,-1)),(596,(0,1,0,0,0,-1)),(-26,(0,1,0,0,1,0)),(34,(0,1,0,1,0,-1)),(12,(0,1,1,0,0,0)),(-6,(0,1,1,0,1,0)),(140,(1,0,0,-1,-1,0)),(418,(1,0,0,0,-1,0)),(8,(1,0,1,-1,-1,0)),(-8,(1,0,1,0,0,1)),(16,(1,1,-1,0,-1,-1)),(30,(1,1,0,-1,-1,-1)),(88,(1,1,0,0,-1,-1))]
def typedRow109 : LPoly := [(84,(1,1,0,0,0,0)),(16,(1,1,0,1,0,0))]
def SixPartition13R9QLRVal : LPoly := (typedRow108++typedRow109)

def SixPartition13R9QLRaw : LPoly := SixPartition13R9QLLRaw++SixPartition13R9QLRRaw
def typedRow110 : LPoly := [(12,(0,0,0,0,0,1)),(12,(0,0,0,0,1,0)),(768,(0,0,0,1,0,0)),(-46,(0,0,0,1,1,0)),(-8,(0,0,0,1,1,1)),(-2,(0,0,1,-1,-1,0)),(54,(0,0,1,-1,0,0)),(-2,(0,0,1,-1,0,1)),(-46,(0,0,1,0,0,1)),(-8,(0,0,1,0,1,1)),(-2,(0,0,1,1,0,1)),(-2,(0,0,1,1,1,0)),(116,(0,1,-1,0,0,-1)),(-8,(0,1,0,-1,-1,-1)),(34,(0,1,0,-1,0,-1)),(4,(0,1,0,-1,0,0)),(596,(0,1,0,0,0,-1)),(144,(0,1,0,0,0,0)),(-26,(0,1,0,0,1,0)),(34,(0,1,0,1,0,-1))]
def typedRow111 : LPoly := [(4,(0,1,0,1,0,0)),(12,(0,1,1,0,0,0)),(-6,(0,1,1,0,1,0)),(16,(1,-1,0,0,0,1)),(4,(1,0,-1,0,-1,0)),(-6,(1,0,0,-1,-1,-1)),(168,(1,0,0,-1,-1,0)),(-26,(1,0,0,0,-1,-1)),(510,(1,0,0,0,-1,0)),(100,(1,0,0,1,0,0)),(8,(1,0,1,-1,-1,0)),(4,(1,0,1,0,-1,0)),(-8,(1,0,1,0,0,1)),(16,(1,1,-1,0,-1,-1)),(30,(1,1,0,-1,-1,-1)),(140,(1,1,0,0,-1,-1)),(84,(1,1,0,0,0,0)),(16,(1,1,0,1,0,0))]
def SixPartition13R9QLVal : LPoly := (typedRow110++typedRow111)

def typedRow112 : LPoly := [(8,(0,1,-1,1,0,-1)),(46,(-1,0,-1,0,1,0)),(768,(0,0,-1,0,0,0)),(76,(0,1,-1,0,0,-1)),(46,(1,0,-1,0,-1,0)),(14,(1,1,-1,0,-1,-1)),(54,(0,0,-1,-1,0,0)),(8,(0,1,-1,-1,0,-1)),(8,(1,0,-1,-1,-1,0)),(2,(1,1,-1,-1,-1,-1)),(46,(0,-1,0,1,0,0)),(6,(0,0,0,1,0,-1)),(366,(0,-1,0,0,0,0)),(90,(0,0,0,0,0,-1)),(92,(1,-1,0,0,-1,0)),(46,(0,-1,0,-1,0,0)),(6,(0,0,0,-1,0,-1)),(22,(1,-1,0,-1,-1,0)),(8,(0,-1,-1,1,0,0)),(156,(0,-1,-1,0,0,0))]
def typedRow113 : LPoly := [(22,(1,-1,-1,0,-1,0)),(22,(1,0,-1,0,-1,-1)),(8,(0,-1,-1,-1,0,0)),(2,(1,-1,-1,-1,-1,0)),(2,(1,0,-1,-1,-1,-1)),(8,(-1,-1,1,0,0,1))]
def SixPartition13R9QRLRaw : LPoly := (typedRow112++typedRow113)
def typedRow114 : LPoly := [(90,(0,0,0,0,0,1)),(6,(0,0,0,1,0,-1)),(6,(0,0,0,1,0,1)),(768,(0,0,1,0,0,0)),(54,(0,0,1,1,0,0)),(8,(0,1,-1,-1,0,-1)),(76,(0,1,-1,0,0,-1)),(8,(0,1,-1,1,0,-1)),(46,(0,1,0,-1,0,0)),(366,(0,1,0,0,0,0)),(46,(0,1,0,1,0,0)),(8,(0,1,1,-1,0,0)),(156,(0,1,1,0,0,0)),(8,(0,1,1,1,0,0)),(2,(1,-1,-1,-1,-1,0)),(22,(1,-1,-1,0,-1,0)),(22,(1,-1,0,-1,-1,0)),(92,(1,-1,0,0,-1,0)),(2,(1,0,-1,-1,-1,-1)),(8,(1,0,-1,-1,-1,0))]
def typedRow115 : LPoly := [(22,(1,0,-1,0,-1,-1)),(46,(1,0,-1,0,-1,0)),(46,(1,0,1,0,-1,0)),(2,(1,1,-1,-1,-1,-1)),(14,(1,1,-1,0,-1,-1)),(8,(1,1,-1,0,0,-1))]
def SixPartition13R9QRLVal : LPoly := (typedRow114++typedRow115)

def typedRow116 : LPoly := [(34,(-1,0,1,0,0,0)),(6,(0,0,1,0,-1,0)),(8,(-1,0,1,-1,0,0)),(48,(-1,-1,0,0,0,1)),(596,(-1,0,0,0,0,0)),(32,(-1,1,0,0,0,-1)),(90,(0,0,0,0,-1,0)),(22,(0,1,0,0,-1,-1)),(8,(-1,-1,0,-1,0,1)),(92,(-1,0,0,-1,0,0)),(8,(-1,1,0,-1,0,-1)),(34,(-1,0,-1,0,0,0)),(8,(-1,1,-1,0,0,-1)),(6,(0,0,-1,0,-1,0)),(2,(0,1,-1,0,-1,-1)),(8,(-1,0,-1,-1,0,0)),(56,(-1,-1,0,0,0,0)),(22,(-1,0,0,0,0,-1)),(16,(0,0,0,0,-1,-1)),(14,(-1,-1,0,-1,0,0))]
def typedRow117 : LPoly := [(2,(-1,0,0,-1,0,-1)),(22,(0,-1,0,-1,-1,0)),(30,(-1,-1,-1,0,0,0)),(2,(-1,-1,-1,-1,0,0)),(2,(0,-1,-1,-1,-1,0)),(2,(0,0,-1,-1,-1,-1))]
def SixPartition13R9QRRRaw : LPoly := (typedRow116++typedRow117)
def typedRow118 : LPoly := [(90,(0,0,0,0,1,0)),(16,(0,0,0,0,1,1)),(6,(0,0,1,0,-1,0)),(6,(0,0,1,0,1,0)),(2,(0,0,1,1,1,1)),(2,(0,1,-1,0,-1,-1)),(22,(0,1,0,0,-1,-1)),(22,(0,1,0,1,1,0)),(2,(0,1,1,1,1,0)),(32,(1,-1,0,0,0,1)),(8,(1,-1,0,1,0,1)),(8,(1,-1,1,0,0,1)),(34,(1,0,-1,0,0,0)),(8,(1,0,-1,1,0,0)),(596,(1,0,0,0,0,0)),(22,(1,0,0,0,0,1)),(92,(1,0,0,1,0,0)),(2,(1,0,0,1,0,1)),(34,(1,0,1,0,0,0)),(8,(1,0,1,1,0,0))]
def typedRow119 : LPoly := [(48,(1,1,0,0,0,-1)),(56,(1,1,0,0,0,0)),(8,(1,1,0,1,0,-1)),(14,(1,1,0,1,0,0)),(30,(1,1,1,0,0,0)),(2,(1,1,1,1,0,0))]
def SixPartition13R9QRRVal : LPoly := (typedRow118++typedRow119)

def SixPartition13R9QRRaw : LPoly := SixPartition13R9QRLRaw++SixPartition13R9QRRRaw
def typedRow120 : LPoly := [(90,(0,0,0,0,0,1)),(90,(0,0,0,0,1,0)),(16,(0,0,0,0,1,1)),(6,(0,0,0,1,0,-1)),(6,(0,0,0,1,0,1)),(6,(0,0,1,0,-1,0)),(768,(0,0,1,0,0,0)),(6,(0,0,1,0,1,0)),(54,(0,0,1,1,0,0)),(2,(0,0,1,1,1,1)),(8,(0,1,-1,-1,0,-1)),(2,(0,1,-1,0,-1,-1)),(76,(0,1,-1,0,0,-1)),(8,(0,1,-1,1,0,-1)),(46,(0,1,0,-1,0,0)),(22,(0,1,0,0,-1,-1)),(366,(0,1,0,0,0,0)),(46,(0,1,0,1,0,0)),(22,(0,1,0,1,1,0)),(8,(0,1,1,-1,0,0))]
def typedRow121 : LPoly := [(156,(0,1,1,0,0,0)),(8,(0,1,1,1,0,0)),(2,(0,1,1,1,1,0)),(2,(1,-1,-1,-1,-1,0)),(22,(1,-1,-1,0,-1,0)),(22,(1,-1,0,-1,-1,0)),(92,(1,-1,0,0,-1,0)),(32,(1,-1,0,0,0,1)),(8,(1,-1,0,1,0,1)),(8,(1,-1,1,0,0,1)),(2,(1,0,-1,-1,-1,-1)),(8,(1,0,-1,-1,-1,0)),(22,(1,0,-1,0,-1,-1)),(46,(1,0,-1,0,-1,0)),(34,(1,0,-1,0,0,0)),(8,(1,0,-1,1,0,0)),(596,(1,0,0,0,0,0)),(22,(1,0,0,0,0,1)),(92,(1,0,0,1,0,0)),(2,(1,0,0,1,0,1))]
def typedRow122 : LPoly := [(46,(1,0,1,0,-1,0)),(34,(1,0,1,0,0,0)),(8,(1,0,1,1,0,0)),(2,(1,1,-1,-1,-1,-1)),(14,(1,1,-1,0,-1,-1)),(8,(1,1,-1,0,0,-1)),(48,(1,1,0,0,0,-1)),(56,(1,1,0,0,0,0)),(8,(1,1,0,1,0,-1)),(14,(1,1,0,1,0,0)),(30,(1,1,1,0,0,0)),(2,(1,1,1,1,0,0))]
def SixPartition13R9QRVal : LPoly := (typedRow120++(typedRow121++typedRow122))

def SixPartition13R9QRaw : LPoly := SixPartition13R9QLRaw++SixPartition13R9QRRaw
def typedRow123 : LPoly := [(102,(0,0,0,0,0,1)),(102,(0,0,0,0,1,0)),(16,(0,0,0,0,1,1)),(6,(0,0,0,1,0,-1)),(768,(0,0,0,1,0,0)),(6,(0,0,0,1,0,1)),(-46,(0,0,0,1,1,0)),(-8,(0,0,0,1,1,1)),(-2,(0,0,1,-1,-1,0)),(54,(0,0,1,-1,0,0)),(-2,(0,0,1,-1,0,1)),(6,(0,0,1,0,-1,0)),(768,(0,0,1,0,0,0)),(-46,(0,0,1,0,0,1)),(6,(0,0,1,0,1,0)),(-8,(0,0,1,0,1,1)),(54,(0,0,1,1,0,0)),(-2,(0,0,1,1,0,1)),(-2,(0,0,1,1,1,0)),(2,(0,0,1,1,1,1))]
def typedRow124 : LPoly := [(8,(0,1,-1,-1,0,-1)),(2,(0,1,-1,0,-1,-1)),(192,(0,1,-1,0,0,-1)),(8,(0,1,-1,1,0,-1)),(-8,(0,1,0,-1,-1,-1)),(34,(0,1,0,-1,0,-1)),(50,(0,1,0,-1,0,0)),(22,(0,1,0,0,-1,-1)),(596,(0,1,0,0,0,-1)),(510,(0,1,0,0,0,0)),(-26,(0,1,0,0,1,0)),(34,(0,1,0,1,0,-1)),(50,(0,1,0,1,0,0)),(22,(0,1,0,1,1,0)),(8,(0,1,1,-1,0,0)),(168,(0,1,1,0,0,0)),(-6,(0,1,1,0,1,0)),(8,(0,1,1,1,0,0)),(2,(0,1,1,1,1,0)),(2,(1,-1,-1,-1,-1,0))]
def typedRow125 : LPoly := [(22,(1,-1,-1,0,-1,0)),(22,(1,-1,0,-1,-1,0)),(92,(1,-1,0,0,-1,0)),(48,(1,-1,0,0,0,1)),(8,(1,-1,0,1,0,1)),(8,(1,-1,1,0,0,1)),(2,(1,0,-1,-1,-1,-1)),(8,(1,0,-1,-1,-1,0)),(22,(1,0,-1,0,-1,-1)),(50,(1,0,-1,0,-1,0)),(34,(1,0,-1,0,0,0)),(8,(1,0,-1,1,0,0)),(-6,(1,0,0,-1,-1,-1)),(168,(1,0,0,-1,-1,0)),(-26,(1,0,0,0,-1,-1)),(510,(1,0,0,0,-1,0)),(596,(1,0,0,0,0,0)),(22,(1,0,0,0,0,1)),(192,(1,0,0,1,0,0)),(2,(1,0,0,1,0,1))]
def typedRow126 : LPoly := [(8,(1,0,1,-1,-1,0)),(50,(1,0,1,0,-1,0)),(34,(1,0,1,0,0,0)),(-8,(1,0,1,0,0,1)),(8,(1,0,1,1,0,0)),(2,(1,1,-1,-1,-1,-1)),(30,(1,1,-1,0,-1,-1)),(8,(1,1,-1,0,0,-1)),(30,(1,1,0,-1,-1,-1)),(140,(1,1,0,0,-1,-1)),(48,(1,1,0,0,0,-1)),(140,(1,1,0,0,0,0)),(8,(1,1,0,1,0,-1)),(30,(1,1,0,1,0,0)),(30,(1,1,1,0,0,0)),(2,(1,1,1,1,0,0))]
def SixPartition13R9QVal : LPoly := ((typedRow123++typedRow124)++(typedRow125++typedRow126))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition13R9PLLLEq : normGapFuel 150 SixPartition13R9PLLLRaw = SixPartition13R9PLLLVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition13R9PLLREq : normGapFuel 150 SixPartition13R9PLLRRaw = SixPartition13R9PLLRVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition13R9PLLEq : normGapFuel 151 SixPartition13R9PLLRaw = SixPartition13R9PLLVal := by
  change addLP (normGapFuel 150 SixPartition13R9PLLLRaw) (normGapFuel 150 SixPartition13R9PLLRRaw) = SixPartition13R9PLLVal
  rw [SixPartition13R9PLLLEq,SixPartition13R9PLLREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition13R9PLRLEq : normGapFuel 150 SixPartition13R9PLRLRaw = SixPartition13R9PLRLVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition13R9PLRREq : normGapFuel 150 SixPartition13R9PLRRRaw = SixPartition13R9PLRRVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition13R9PLREq : normGapFuel 151 SixPartition13R9PLRRaw = SixPartition13R9PLRVal := by
  change addLP (normGapFuel 150 SixPartition13R9PLRLRaw) (normGapFuel 150 SixPartition13R9PLRRRaw) = SixPartition13R9PLRVal
  rw [SixPartition13R9PLRLEq,SixPartition13R9PLRREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition13R9PLEq : normGapFuel 152 SixPartition13R9PLRaw = SixPartition13R9PLVal := by
  change addLP (normGapFuel 151 SixPartition13R9PLLRaw) (normGapFuel 151 SixPartition13R9PLRRaw) = SixPartition13R9PLVal
  rw [SixPartition13R9PLLEq,SixPartition13R9PLREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition13R9PRLLEq : normGapFuel 150 SixPartition13R9PRLLRaw = SixPartition13R9PRLLVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition13R9PRLREq : normGapFuel 150 SixPartition13R9PRLRRaw = SixPartition13R9PRLRVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition13R9PRLEq : normGapFuel 151 SixPartition13R9PRLRaw = SixPartition13R9PRLVal := by
  change addLP (normGapFuel 150 SixPartition13R9PRLLRaw) (normGapFuel 150 SixPartition13R9PRLRRaw) = SixPartition13R9PRLVal
  rw [SixPartition13R9PRLLEq,SixPartition13R9PRLREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition13R9PRRLEq : normGapFuel 150 SixPartition13R9PRRLRaw = SixPartition13R9PRRLVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition13R9PRRREq : normGapFuel 150 SixPartition13R9PRRRRaw = SixPartition13R9PRRRVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition13R9PRREq : normGapFuel 151 SixPartition13R9PRRRaw = SixPartition13R9PRRVal := by
  change addLP (normGapFuel 150 SixPartition13R9PRRLRaw) (normGapFuel 150 SixPartition13R9PRRRRaw) = SixPartition13R9PRRVal
  rw [SixPartition13R9PRRLEq,SixPartition13R9PRRREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition13R9PREq : normGapFuel 152 SixPartition13R9PRRaw = SixPartition13R9PRVal := by
  change addLP (normGapFuel 151 SixPartition13R9PRLRaw) (normGapFuel 151 SixPartition13R9PRRRaw) = SixPartition13R9PRVal
  rw [SixPartition13R9PRLEq,SixPartition13R9PRREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition13R9PEq : normGapFuel 153 SixPartition13R9PRaw = SixPartition13R9PVal := by
  change addLP (normGapFuel 152 SixPartition13R9PLRaw) (normGapFuel 152 SixPartition13R9PRRaw) = SixPartition13R9PVal
  rw [SixPartition13R9PLEq,SixPartition13R9PREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition13R9QLLEq : normGapFuel 102 SixPartition13R9QLLRaw = SixPartition13R9QLLVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition13R9QLREq : normGapFuel 102 SixPartition13R9QLRRaw = SixPartition13R9QLRVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition13R9QLEq : normGapFuel 103 SixPartition13R9QLRaw = SixPartition13R9QLVal := by
  change addLP (normGapFuel 102 SixPartition13R9QLLRaw) (normGapFuel 102 SixPartition13R9QLRRaw) = SixPartition13R9QLVal
  rw [SixPartition13R9QLLEq,SixPartition13R9QLREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition13R9QRLEq : normGapFuel 102 SixPartition13R9QRLRaw = SixPartition13R9QRLVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition13R9QRREq : normGapFuel 102 SixPartition13R9QRRRaw = SixPartition13R9QRRVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition13R9QREq : normGapFuel 103 SixPartition13R9QRRaw = SixPartition13R9QRVal := by
  change addLP (normGapFuel 102 SixPartition13R9QRLRaw) (normGapFuel 102 SixPartition13R9QRRRaw) = SixPartition13R9QRVal
  rw [SixPartition13R9QRLEq,SixPartition13R9QRREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition13R9QEq : normGapFuel 104 SixPartition13R9QRaw = SixPartition13R9QVal := by
  change addLP (normGapFuel 103 SixPartition13R9QLRaw) (normGapFuel 103 SixPartition13R9QRRaw) = SixPartition13R9QVal
  rw [SixPartition13R9QLEq,SixPartition13R9QREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixGap13CompRow9 : normGapLP SixGap13Row9=normGapLP (compLP SixGap13CertRow9.1 SixGap13CertRow9.2) := by
  change normGapFuel 153 SixPartition13R9PRaw=normGapFuel 104 SixPartition13R9QRaw
  rw [SixPartition13R9PEq,SixPartition13R9QEq]
  rfl

def typedRow127 : LPoly := [(3,(-1,-1,-1,-1,0,0)),(10,(-1,-1,-1,0,0,0)),(10,(-1,-1,0,-1,0,0)),(3,(-1,-1,0,-1,0,1)),(21,(-1,-1,0,0,0,0)),(9,(-1,-1,0,0,0,1)),(21,(-1,-1,0,0,1,1)),(10,(-1,-1,0,1,1,1)),(1,(-1,-1,1,-1,0,1)),(3,(-1,-1,1,0,0,1)),(10,(-1,-1,1,0,1,1)),(3,(-1,-1,1,1,1,1)),(-1,(-1,0,-1,-1,0,-1)),(2,(-1,0,-1,-1,0,0)),(-3,(-1,0,-1,0,0,-1)),(4,(-1,0,-1,0,0,0)),(11,(-1,0,-1,0,1,0)),(4,(-1,0,-1,1,1,0)),(2,(-1,0,0,-1,0,-1)),(25,(-1,0,0,-1,0,0))]
def typedRow128 : LPoly := [(6,(-1,0,0,0,0,-1)),(48,(-1,0,0,0,0,0)),(46,(-1,0,0,0,1,0)),(-2,(-1,0,0,0,1,1)),(26,(-1,0,0,1,1,0)),(-2,(-1,0,0,1,1,1)),(2,(-1,0,1,-1,0,0)),(4,(-1,0,1,0,0,0)),(11,(-1,0,1,0,1,0)),(7,(-1,0,1,0,1,1)),(4,(-1,0,1,1,1,0)),(2,(-1,0,1,1,1,1)),(1,(-1,1,-1,-1,0,-1)),(3,(-1,1,-1,0,0,-1)),(3,(-1,1,0,-1,0,-1)),(9,(-1,1,0,0,0,-1)),(12,(-1,1,0,0,1,0)),(7,(-1,1,0,1,1,0)),(7,(-1,1,1,0,1,0)),(2,(-1,1,1,1,1,0))]
def typedRow129 : LPoly := [(2,(0,-1,-1,-1,-1,0)),(4,(0,-1,-1,-1,0,0)),(-2,(0,-1,-1,0,-1,0)),(26,(0,-1,-1,0,0,0)),(4,(0,-1,-1,1,0,0)),(7,(0,-1,0,-1,-1,0)),(11,(0,-1,0,-1,0,0)),(4,(0,-1,0,-1,0,1)),(-2,(0,-1,0,0,-1,0)),(46,(0,-1,0,0,0,0)),(48,(0,-1,0,0,0,1)),(6,(0,-1,0,0,1,1)),(11,(0,-1,0,1,0,0)),(4,(0,-1,0,1,0,1)),(-3,(0,-1,0,1,1,1)),(2,(0,-1,1,-1,0,1)),(25,(0,-1,1,0,0,1)),(2,(0,-1,1,0,1,1)),(2,(0,-1,1,1,0,1)),(-1,(0,-1,1,1,1,1))]
def typedRow130 : LPoly := [(3,(0,0,-1,-1,-1,-1)),(-1,(0,0,-1,-1,-1,0)),(-1,(0,0,-1,-1,0,-1)),(10,(0,0,-1,-1,0,0)),(-4,(0,0,-1,0,-1,-1)),(2,(0,0,-1,0,-1,0)),(-5,(0,0,-1,0,0,-1)),(70,(0,0,-1,0,0,0)),(2,(0,0,-1,0,1,0)),(-1,(0,0,-1,1,0,-1)),(10,(0,0,-1,1,0,0)),(-1,(0,0,-1,1,1,0)),(-4,(0,0,0,-1,-1,-1)),(-5,(0,0,0,-1,-1,0)),(2,(0,0,0,-1,0,-1)),(70,(0,0,0,-1,0,0)),(2,(0,0,0,-1,0,1)),(4,(0,0,0,0,-1,-1)),(10,(0,0,0,0,-1,0)),(10,(0,0,0,0,0,-1))]
def typedRow131 : LPoly := [(414,(0,0,0,0,0,0)),(10,(0,0,0,0,0,1)),(10,(0,0,0,0,1,0)),(4,(0,0,0,0,1,1)),(2,(0,0,0,1,0,-1)),(70,(0,0,0,1,0,0)),(2,(0,0,0,1,0,1)),(-5,(0,0,0,1,1,0)),(-4,(0,0,0,1,1,1)),(-1,(0,0,1,-1,-1,0)),(10,(0,0,1,-1,0,0)),(-1,(0,0,1,-1,0,1)),(2,(0,0,1,0,-1,0)),(70,(0,0,1,0,0,0)),(-5,(0,0,1,0,0,1)),(2,(0,0,1,0,1,0)),(-4,(0,0,1,0,1,1)),(10,(0,0,1,1,0,0)),(-1,(0,0,1,1,0,1)),(-1,(0,0,1,1,1,0))]
def typedRow132 : LPoly := [(3,(0,0,1,1,1,1)),(-1,(0,1,-1,-1,-1,-1)),(2,(0,1,-1,-1,0,-1)),(2,(0,1,-1,0,-1,-1)),(25,(0,1,-1,0,0,-1)),(2,(0,1,-1,1,0,-1)),(-3,(0,1,0,-1,-1,-1)),(4,(0,1,0,-1,0,-1)),(11,(0,1,0,-1,0,0)),(6,(0,1,0,0,-1,-1)),(48,(0,1,0,0,0,-1)),(46,(0,1,0,0,0,0)),(-2,(0,1,0,0,1,0)),(4,(0,1,0,1,0,-1)),(11,(0,1,0,1,0,0)),(7,(0,1,0,1,1,0)),(4,(0,1,1,-1,0,0)),(26,(0,1,1,0,0,0)),(-2,(0,1,1,0,1,0)),(4,(0,1,1,1,0,0))]
def typedRow133 : LPoly := [(2,(0,1,1,1,1,0)),(2,(1,-1,-1,-1,-1,0)),(7,(1,-1,-1,0,-1,0)),(7,(1,-1,0,-1,-1,0)),(12,(1,-1,0,0,-1,0)),(9,(1,-1,0,0,0,1)),(3,(1,-1,0,1,0,1)),(3,(1,-1,1,0,0,1)),(1,(1,-1,1,1,0,1)),(2,(1,0,-1,-1,-1,-1)),(4,(1,0,-1,-1,-1,0)),(7,(1,0,-1,0,-1,-1)),(11,(1,0,-1,0,-1,0)),(4,(1,0,-1,0,0,0)),(2,(1,0,-1,1,0,0)),(-2,(1,0,0,-1,-1,-1)),(26,(1,0,0,-1,-1,0)),(-2,(1,0,0,0,-1,-1)),(46,(1,0,0,0,-1,0)),(48,(1,0,0,0,0,0))]
def typedRow134 : LPoly := [(6,(1,0,0,0,0,1)),(25,(1,0,0,1,0,0)),(2,(1,0,0,1,0,1)),(4,(1,0,1,-1,-1,0)),(11,(1,0,1,0,-1,0)),(4,(1,0,1,0,0,0)),(-3,(1,0,1,0,0,1)),(2,(1,0,1,1,0,0)),(-1,(1,0,1,1,0,1)),(3,(1,1,-1,-1,-1,-1)),(10,(1,1,-1,0,-1,-1)),(3,(1,1,-1,0,0,-1)),(1,(1,1,-1,1,0,-1)),(10,(1,1,0,-1,-1,-1)),(21,(1,1,0,0,-1,-1)),(9,(1,1,0,0,0,-1)),(21,(1,1,0,0,0,0)),(3,(1,1,0,1,0,-1)),(10,(1,1,0,1,0,0)),(10,(1,1,1,0,0,0))]
def typedRow135 : LPoly := [(3,(1,1,1,1,0,0))]
def SixGap13Row10 : LPoly := (((typedRow127++typedRow128)++(typedRow129++typedRow130))++((typedRow131++typedRow132)++(typedRow133++(typedRow134++typedRow135))))
def typedRow136 : CompList := [(4,(1,1,0,0,-1,-1),(0,-1,0,0,0,0)),(4,(0,1,0,0,0,-1),(1,-1,0,-1,-1,0)),(2,(0,1,-1,0,0,-1),(0,-1,0,1,0,0)),(10,(0,1,-1,0,0,-1),(0,-1,0,0,0,0)),(2,(0,1,-1,0,0,-1),(0,-1,0,-1,0,0)),(2,(1,0,1,0,-1,0),(-1,0,0,-1,0,0)),(10,(1,0,0,0,-1,0),(-1,0,0,-1,0,0)),(6,(1,1,0,-1,-1,-1),(-1,0,0,0,0,0)),(2,(1,0,-1,0,-1,0),(-1,0,0,-1,0,0)),(2,(1,1,-1,0,-1,-1),(-1,0,0,-1,0,0)),(4,(1,0,0,0,-1,0),(-1,-1,0,0,0,0)),(8,(1,1,0,0,-1,-1),(-1,-1,0,-1,0,0)),(6,(0,1,0,0,0,-1),(-1,-1,-1,0,0,0)),(4,(1,-1,-1,0,-1,0),(-1,0,0,0,0,0))]
def typedRow137 : CompList := [(8,(1,1,-1,0,-1,-1),(-1,-1,0,0,0,0)),(2,(0,1,-1,0,0,-1),(-1,-1,0,-1,0,0))]
def typedRow138 : Residual := [(76,(0,1,0,0,0,-1)),(64,(1,0,0,0,-1,0)),(18,(1,1,0,0,-1,-1)),(8,(0,-1,0,-1,0,1)),(140,(0,0,0,-1,0,0)),(8,(0,1,0,-1,0,-1)),(52,(1,0,0,-1,-1,0)),(8,(1,1,0,-1,-1,-1)),(8,(-1,0,-1,1,1,0)),(20,(0,0,-1,1,0,0)),(4,(0,1,-1,1,0,-1)),(18,(-1,0,-1,0,1,0)),(140,(0,0,-1,0,0,0)),(18,(0,1,-1,0,0,-1)),(18,(1,0,-1,0,-1,0)),(20,(0,0,-1,-1,0,0)),(4,(0,1,-1,-1,0,-1)),(8,(1,0,-1,-1,-1,0)),(6,(1,1,-1,-1,-1,-1)),(18,(0,-1,0,1,0,0))]
def typedRow139 : Residual := [(4,(0,0,0,1,0,-1)),(64,(0,-1,0,0,0,0)),(20,(0,0,0,0,0,-1)),(24,(1,-1,0,0,-1,0)),(18,(0,-1,0,-1,0,0)),(4,(0,0,0,-1,0,-1)),(6,(1,-1,0,-1,-1,0)),(8,(0,-1,-1,1,0,0)),(52,(0,-1,-1,0,0,0)),(6,(1,-1,-1,0,-1,0)),(14,(1,0,-1,0,-1,-1)),(8,(0,-1,-1,-1,0,0)),(4,(1,-1,-1,-1,-1,0)),(4,(1,0,-1,-1,-1,-1)),(6,(-1,-1,1,0,0,1)),(8,(-1,0,1,0,0,0)),(4,(0,0,1,0,-1,0)),(2,(-1,-1,1,-1,0,1)),(4,(-1,0,1,-1,0,0)),(18,(-1,-1,0,0,0,1))]
def typedRow140 : Residual := [(76,(-1,0,0,0,0,0)),(18,(-1,1,0,0,0,-1)),(20,(0,0,0,0,-1,0)),(12,(0,1,0,0,-1,-1)),(6,(-1,-1,0,-1,0,1)),(18,(-1,0,0,-1,0,0)),(6,(-1,1,0,-1,0,-1)),(8,(-1,0,-1,0,0,0)),(6,(-1,1,-1,0,0,-1)),(4,(0,0,-1,0,-1,0)),(4,(0,1,-1,0,-1,-1)),(4,(-1,0,-1,-1,0,0)),(2,(-1,1,-1,-1,0,-1)),(18,(-1,-1,0,0,0,0)),(12,(-1,0,0,0,0,-1)),(8,(0,0,0,0,-1,-1)),(4,(-1,0,0,-1,0,-1)),(14,(0,-1,0,-1,-1,0)),(8,(-1,-1,-1,0,0,0)),(6,(-1,-1,-1,-1,0,0))]
def typedRow141 : Residual := [(4,(0,-1,-1,-1,-1,0)),(6,(0,0,-1,-1,-1,-1))]
def SixGap13CertRow10 : CertRow := ((typedRow136++typedRow137),((typedRow138++typedRow139)++(typedRow140++typedRow141)))
def SixPartition13R10PLLLRaw : LPoly := [(3,(-1,-1,-1,-1,0,0)),(10,(-1,-1,-1,0,0,0)),(10,(-1,-1,0,-1,0,0)),(3,(-1,-1,0,-1,0,1)),(21,(-1,-1,0,0,0,0)),(9,(-1,-1,0,0,0,1)),(21,(-1,-1,0,0,1,1)),(10,(-1,-1,0,1,1,1)),(1,(-1,-1,1,-1,0,1)),(3,(-1,-1,1,0,0,1)),(10,(-1,-1,1,0,1,1)),(3,(-1,-1,1,1,1,1)),(-1,(-1,0,-1,-1,0,-1)),(2,(-1,0,-1,-1,0,0)),(-3,(-1,0,-1,0,0,-1)),(4,(-1,0,-1,0,0,0)),(11,(-1,0,-1,0,1,0)),(4,(-1,0,-1,1,1,0)),(2,(-1,0,0,-1,0,-1)),(25,(-1,0,0,-1,0,0))]
def SixPartition13R10PLLLVal : LPoly := [(25,(1,0,0,1,0,0)),(2,(1,0,0,1,0,1)),(4,(1,0,1,-1,-1,0)),(11,(1,0,1,0,-1,0)),(4,(1,0,1,0,0,0)),(-3,(1,0,1,0,0,1)),(2,(1,0,1,1,0,0)),(-1,(1,0,1,1,0,1)),(3,(1,1,-1,-1,-1,-1)),(10,(1,1,-1,0,-1,-1)),(3,(1,1,-1,0,0,-1)),(1,(1,1,-1,1,0,-1)),(10,(1,1,0,-1,-1,-1)),(21,(1,1,0,0,-1,-1)),(9,(1,1,0,0,0,-1)),(21,(1,1,0,0,0,0)),(3,(1,1,0,1,0,-1)),(10,(1,1,0,1,0,0)),(10,(1,1,1,0,0,0)),(3,(1,1,1,1,0,0))]

def SixPartition13R10PLLRRaw : LPoly := [(6,(-1,0,0,0,0,-1)),(48,(-1,0,0,0,0,0)),(46,(-1,0,0,0,1,0)),(-2,(-1,0,0,0,1,1)),(26,(-1,0,0,1,1,0)),(-2,(-1,0,0,1,1,1)),(2,(-1,0,1,-1,0,0)),(4,(-1,0,1,0,0,0)),(11,(-1,0,1,0,1,0)),(7,(-1,0,1,0,1,1)),(4,(-1,0,1,1,1,0)),(2,(-1,0,1,1,1,1)),(1,(-1,1,-1,-1,0,-1)),(3,(-1,1,-1,0,0,-1)),(3,(-1,1,0,-1,0,-1)),(9,(-1,1,0,0,0,-1)),(12,(-1,1,0,0,1,0)),(7,(-1,1,0,1,1,0)),(7,(-1,1,1,0,1,0)),(2,(-1,1,1,1,1,0))]
def SixPartition13R10PLLRVal : LPoly := [(2,(1,-1,-1,-1,-1,0)),(7,(1,-1,-1,0,-1,0)),(7,(1,-1,0,-1,-1,0)),(12,(1,-1,0,0,-1,0)),(9,(1,-1,0,0,0,1)),(3,(1,-1,0,1,0,1)),(3,(1,-1,1,0,0,1)),(1,(1,-1,1,1,0,1)),(2,(1,0,-1,-1,-1,-1)),(4,(1,0,-1,-1,-1,0)),(7,(1,0,-1,0,-1,-1)),(11,(1,0,-1,0,-1,0)),(4,(1,0,-1,0,0,0)),(2,(1,0,-1,1,0,0)),(-2,(1,0,0,-1,-1,-1)),(26,(1,0,0,-1,-1,0)),(-2,(1,0,0,0,-1,-1)),(46,(1,0,0,0,-1,0)),(48,(1,0,0,0,0,0)),(6,(1,0,0,0,0,1))]

def SixPartition13R10PLLRaw : LPoly := SixPartition13R10PLLLRaw++SixPartition13R10PLLRRaw
def typedRow142 : LPoly := [(2,(1,-1,-1,-1,-1,0)),(7,(1,-1,-1,0,-1,0)),(7,(1,-1,0,-1,-1,0)),(12,(1,-1,0,0,-1,0)),(9,(1,-1,0,0,0,1)),(3,(1,-1,0,1,0,1)),(3,(1,-1,1,0,0,1)),(1,(1,-1,1,1,0,1)),(2,(1,0,-1,-1,-1,-1)),(4,(1,0,-1,-1,-1,0)),(7,(1,0,-1,0,-1,-1)),(11,(1,0,-1,0,-1,0)),(4,(1,0,-1,0,0,0)),(2,(1,0,-1,1,0,0)),(-2,(1,0,0,-1,-1,-1)),(26,(1,0,0,-1,-1,0)),(-2,(1,0,0,0,-1,-1)),(46,(1,0,0,0,-1,0)),(48,(1,0,0,0,0,0)),(6,(1,0,0,0,0,1))]
def typedRow143 : LPoly := [(25,(1,0,0,1,0,0)),(2,(1,0,0,1,0,1)),(4,(1,0,1,-1,-1,0)),(11,(1,0,1,0,-1,0)),(4,(1,0,1,0,0,0)),(-3,(1,0,1,0,0,1)),(2,(1,0,1,1,0,0)),(-1,(1,0,1,1,0,1)),(3,(1,1,-1,-1,-1,-1)),(10,(1,1,-1,0,-1,-1)),(3,(1,1,-1,0,0,-1)),(1,(1,1,-1,1,0,-1)),(10,(1,1,0,-1,-1,-1)),(21,(1,1,0,0,-1,-1)),(9,(1,1,0,0,0,-1)),(21,(1,1,0,0,0,0)),(3,(1,1,0,1,0,-1)),(10,(1,1,0,1,0,0)),(10,(1,1,1,0,0,0)),(3,(1,1,1,1,0,0))]
def SixPartition13R10PLLVal : LPoly := (typedRow142++typedRow143)

def SixPartition13R10PLRLRaw : LPoly := [(2,(0,-1,-1,-1,-1,0)),(4,(0,-1,-1,-1,0,0)),(-2,(0,-1,-1,0,-1,0)),(26,(0,-1,-1,0,0,0)),(4,(0,-1,-1,1,0,0)),(7,(0,-1,0,-1,-1,0)),(11,(0,-1,0,-1,0,0)),(4,(0,-1,0,-1,0,1)),(-2,(0,-1,0,0,-1,0)),(46,(0,-1,0,0,0,0)),(48,(0,-1,0,0,0,1)),(6,(0,-1,0,0,1,1)),(11,(0,-1,0,1,0,0)),(4,(0,-1,0,1,0,1)),(-3,(0,-1,0,1,1,1)),(2,(0,-1,1,-1,0,1)),(25,(0,-1,1,0,0,1)),(2,(0,-1,1,0,1,1)),(2,(0,-1,1,1,0,1)),(-1,(0,-1,1,1,1,1))]
def SixPartition13R10PLRLVal : LPoly := [(-1,(0,1,-1,-1,-1,-1)),(2,(0,1,-1,-1,0,-1)),(2,(0,1,-1,0,-1,-1)),(25,(0,1,-1,0,0,-1)),(2,(0,1,-1,1,0,-1)),(-3,(0,1,0,-1,-1,-1)),(4,(0,1,0,-1,0,-1)),(11,(0,1,0,-1,0,0)),(6,(0,1,0,0,-1,-1)),(48,(0,1,0,0,0,-1)),(46,(0,1,0,0,0,0)),(-2,(0,1,0,0,1,0)),(4,(0,1,0,1,0,-1)),(11,(0,1,0,1,0,0)),(7,(0,1,0,1,1,0)),(4,(0,1,1,-1,0,0)),(26,(0,1,1,0,0,0)),(-2,(0,1,1,0,1,0)),(4,(0,1,1,1,0,0)),(2,(0,1,1,1,1,0))]

def SixPartition13R10PLRRRaw : LPoly := [(3,(0,0,-1,-1,-1,-1)),(-1,(0,0,-1,-1,-1,0)),(-1,(0,0,-1,-1,0,-1)),(10,(0,0,-1,-1,0,0)),(-4,(0,0,-1,0,-1,-1)),(2,(0,0,-1,0,-1,0)),(-5,(0,0,-1,0,0,-1)),(70,(0,0,-1,0,0,0)),(2,(0,0,-1,0,1,0)),(-1,(0,0,-1,1,0,-1)),(10,(0,0,-1,1,0,0)),(-1,(0,0,-1,1,1,0)),(-4,(0,0,0,-1,-1,-1)),(-5,(0,0,0,-1,-1,0)),(2,(0,0,0,-1,0,-1)),(70,(0,0,0,-1,0,0)),(2,(0,0,0,-1,0,1)),(4,(0,0,0,0,-1,-1)),(10,(0,0,0,0,-1,0)),(10,(0,0,0,0,0,-1))]
def SixPartition13R10PLRRVal : LPoly := [(10,(0,0,0,0,0,1)),(10,(0,0,0,0,1,0)),(4,(0,0,0,0,1,1)),(2,(0,0,0,1,0,-1)),(70,(0,0,0,1,0,0)),(2,(0,0,0,1,0,1)),(-5,(0,0,0,1,1,0)),(-4,(0,0,0,1,1,1)),(-1,(0,0,1,-1,-1,0)),(10,(0,0,1,-1,0,0)),(-1,(0,0,1,-1,0,1)),(2,(0,0,1,0,-1,0)),(70,(0,0,1,0,0,0)),(-5,(0,0,1,0,0,1)),(2,(0,0,1,0,1,0)),(-4,(0,0,1,0,1,1)),(10,(0,0,1,1,0,0)),(-1,(0,0,1,1,0,1)),(-1,(0,0,1,1,1,0)),(3,(0,0,1,1,1,1))]

def SixPartition13R10PLRRaw : LPoly := SixPartition13R10PLRLRaw++SixPartition13R10PLRRRaw
def typedRow144 : LPoly := [(10,(0,0,0,0,0,1)),(10,(0,0,0,0,1,0)),(4,(0,0,0,0,1,1)),(2,(0,0,0,1,0,-1)),(70,(0,0,0,1,0,0)),(2,(0,0,0,1,0,1)),(-5,(0,0,0,1,1,0)),(-4,(0,0,0,1,1,1)),(-1,(0,0,1,-1,-1,0)),(10,(0,0,1,-1,0,0)),(-1,(0,0,1,-1,0,1)),(2,(0,0,1,0,-1,0)),(70,(0,0,1,0,0,0)),(-5,(0,0,1,0,0,1)),(2,(0,0,1,0,1,0)),(-4,(0,0,1,0,1,1)),(10,(0,0,1,1,0,0)),(-1,(0,0,1,1,0,1)),(-1,(0,0,1,1,1,0)),(3,(0,0,1,1,1,1))]
def typedRow145 : LPoly := [(-1,(0,1,-1,-1,-1,-1)),(2,(0,1,-1,-1,0,-1)),(2,(0,1,-1,0,-1,-1)),(25,(0,1,-1,0,0,-1)),(2,(0,1,-1,1,0,-1)),(-3,(0,1,0,-1,-1,-1)),(4,(0,1,0,-1,0,-1)),(11,(0,1,0,-1,0,0)),(6,(0,1,0,0,-1,-1)),(48,(0,1,0,0,0,-1)),(46,(0,1,0,0,0,0)),(-2,(0,1,0,0,1,0)),(4,(0,1,0,1,0,-1)),(11,(0,1,0,1,0,0)),(7,(0,1,0,1,1,0)),(4,(0,1,1,-1,0,0)),(26,(0,1,1,0,0,0)),(-2,(0,1,1,0,1,0)),(4,(0,1,1,1,0,0)),(2,(0,1,1,1,1,0))]
def SixPartition13R10PLRVal : LPoly := (typedRow144++typedRow145)

def SixPartition13R10PLRaw : LPoly := SixPartition13R10PLLRaw++SixPartition13R10PLRRaw
def typedRow146 : LPoly := [(10,(0,0,0,0,0,1)),(10,(0,0,0,0,1,0)),(4,(0,0,0,0,1,1)),(2,(0,0,0,1,0,-1)),(70,(0,0,0,1,0,0)),(2,(0,0,0,1,0,1)),(-5,(0,0,0,1,1,0)),(-4,(0,0,0,1,1,1)),(-1,(0,0,1,-1,-1,0)),(10,(0,0,1,-1,0,0)),(-1,(0,0,1,-1,0,1)),(2,(0,0,1,0,-1,0)),(70,(0,0,1,0,0,0)),(-5,(0,0,1,0,0,1)),(2,(0,0,1,0,1,0)),(-4,(0,0,1,0,1,1)),(10,(0,0,1,1,0,0)),(-1,(0,0,1,1,0,1)),(-1,(0,0,1,1,1,0)),(3,(0,0,1,1,1,1))]
def typedRow147 : LPoly := [(-1,(0,1,-1,-1,-1,-1)),(2,(0,1,-1,-1,0,-1)),(2,(0,1,-1,0,-1,-1)),(25,(0,1,-1,0,0,-1)),(2,(0,1,-1,1,0,-1)),(-3,(0,1,0,-1,-1,-1)),(4,(0,1,0,-1,0,-1)),(11,(0,1,0,-1,0,0)),(6,(0,1,0,0,-1,-1)),(48,(0,1,0,0,0,-1)),(46,(0,1,0,0,0,0)),(-2,(0,1,0,0,1,0)),(4,(0,1,0,1,0,-1)),(11,(0,1,0,1,0,0)),(7,(0,1,0,1,1,0)),(4,(0,1,1,-1,0,0)),(26,(0,1,1,0,0,0)),(-2,(0,1,1,0,1,0)),(4,(0,1,1,1,0,0)),(2,(0,1,1,1,1,0))]
def typedRow148 : LPoly := [(2,(1,-1,-1,-1,-1,0)),(7,(1,-1,-1,0,-1,0)),(7,(1,-1,0,-1,-1,0)),(12,(1,-1,0,0,-1,0)),(9,(1,-1,0,0,0,1)),(3,(1,-1,0,1,0,1)),(3,(1,-1,1,0,0,1)),(1,(1,-1,1,1,0,1)),(2,(1,0,-1,-1,-1,-1)),(4,(1,0,-1,-1,-1,0)),(7,(1,0,-1,0,-1,-1)),(11,(1,0,-1,0,-1,0)),(4,(1,0,-1,0,0,0)),(2,(1,0,-1,1,0,0)),(-2,(1,0,0,-1,-1,-1)),(26,(1,0,0,-1,-1,0)),(-2,(1,0,0,0,-1,-1)),(46,(1,0,0,0,-1,0)),(48,(1,0,0,0,0,0)),(6,(1,0,0,0,0,1))]
def typedRow149 : LPoly := [(25,(1,0,0,1,0,0)),(2,(1,0,0,1,0,1)),(4,(1,0,1,-1,-1,0)),(11,(1,0,1,0,-1,0)),(4,(1,0,1,0,0,0)),(-3,(1,0,1,0,0,1)),(2,(1,0,1,1,0,0)),(-1,(1,0,1,1,0,1)),(3,(1,1,-1,-1,-1,-1)),(10,(1,1,-1,0,-1,-1)),(3,(1,1,-1,0,0,-1)),(1,(1,1,-1,1,0,-1)),(10,(1,1,0,-1,-1,-1)),(21,(1,1,0,0,-1,-1)),(9,(1,1,0,0,0,-1)),(21,(1,1,0,0,0,0)),(3,(1,1,0,1,0,-1)),(10,(1,1,0,1,0,0)),(10,(1,1,1,0,0,0)),(3,(1,1,1,1,0,0))]
def SixPartition13R10PLVal : LPoly := ((typedRow146++typedRow147)++(typedRow148++typedRow149))

def SixPartition13R10PRLLRaw : LPoly := [(414,(0,0,0,0,0,0)),(10,(0,0,0,0,0,1)),(10,(0,0,0,0,1,0)),(4,(0,0,0,0,1,1)),(2,(0,0,0,1,0,-1)),(70,(0,0,0,1,0,0)),(2,(0,0,0,1,0,1)),(-5,(0,0,0,1,1,0)),(-4,(0,0,0,1,1,1)),(-1,(0,0,1,-1,-1,0)),(10,(0,0,1,-1,0,0)),(-1,(0,0,1,-1,0,1)),(2,(0,0,1,0,-1,0)),(70,(0,0,1,0,0,0)),(-5,(0,0,1,0,0,1)),(2,(0,0,1,0,1,0)),(-4,(0,0,1,0,1,1)),(10,(0,0,1,1,0,0)),(-1,(0,0,1,1,0,1)),(-1,(0,0,1,1,1,0))]
def SixPartition13R10PRLLVal : LPoly := [(10,(0,0,0,0,0,1)),(10,(0,0,0,0,1,0)),(4,(0,0,0,0,1,1)),(2,(0,0,0,1,0,-1)),(70,(0,0,0,1,0,0)),(2,(0,0,0,1,0,1)),(-5,(0,0,0,1,1,0)),(-4,(0,0,0,1,1,1)),(-1,(0,0,1,-1,-1,0)),(10,(0,0,1,-1,0,0)),(-1,(0,0,1,-1,0,1)),(2,(0,0,1,0,-1,0)),(70,(0,0,1,0,0,0)),(-5,(0,0,1,0,0,1)),(2,(0,0,1,0,1,0)),(-4,(0,0,1,0,1,1)),(10,(0,0,1,1,0,0)),(-1,(0,0,1,1,0,1)),(-1,(0,0,1,1,1,0))]

def SixPartition13R10PRLRRaw : LPoly := [(3,(0,0,1,1,1,1)),(-1,(0,1,-1,-1,-1,-1)),(2,(0,1,-1,-1,0,-1)),(2,(0,1,-1,0,-1,-1)),(25,(0,1,-1,0,0,-1)),(2,(0,1,-1,1,0,-1)),(-3,(0,1,0,-1,-1,-1)),(4,(0,1,0,-1,0,-1)),(11,(0,1,0,-1,0,0)),(6,(0,1,0,0,-1,-1)),(48,(0,1,0,0,0,-1)),(46,(0,1,0,0,0,0)),(-2,(0,1,0,0,1,0)),(4,(0,1,0,1,0,-1)),(11,(0,1,0,1,0,0)),(7,(0,1,0,1,1,0)),(4,(0,1,1,-1,0,0)),(26,(0,1,1,0,0,0)),(-2,(0,1,1,0,1,0)),(4,(0,1,1,1,0,0))]
def SixPartition13R10PRLRVal : LPoly := [(3,(0,0,1,1,1,1)),(-1,(0,1,-1,-1,-1,-1)),(2,(0,1,-1,-1,0,-1)),(2,(0,1,-1,0,-1,-1)),(25,(0,1,-1,0,0,-1)),(2,(0,1,-1,1,0,-1)),(-3,(0,1,0,-1,-1,-1)),(4,(0,1,0,-1,0,-1)),(11,(0,1,0,-1,0,0)),(6,(0,1,0,0,-1,-1)),(48,(0,1,0,0,0,-1)),(46,(0,1,0,0,0,0)),(-2,(0,1,0,0,1,0)),(4,(0,1,0,1,0,-1)),(11,(0,1,0,1,0,0)),(7,(0,1,0,1,1,0)),(4,(0,1,1,-1,0,0)),(26,(0,1,1,0,0,0)),(-2,(0,1,1,0,1,0)),(4,(0,1,1,1,0,0))]

def SixPartition13R10PRLRaw : LPoly := SixPartition13R10PRLLRaw++SixPartition13R10PRLRRaw
def typedRow150 : LPoly := [(10,(0,0,0,0,0,1)),(10,(0,0,0,0,1,0)),(4,(0,0,0,0,1,1)),(2,(0,0,0,1,0,-1)),(70,(0,0,0,1,0,0)),(2,(0,0,0,1,0,1)),(-5,(0,0,0,1,1,0)),(-4,(0,0,0,1,1,1)),(-1,(0,0,1,-1,-1,0)),(10,(0,0,1,-1,0,0)),(-1,(0,0,1,-1,0,1)),(2,(0,0,1,0,-1,0)),(70,(0,0,1,0,0,0)),(-5,(0,0,1,0,0,1)),(2,(0,0,1,0,1,0)),(-4,(0,0,1,0,1,1)),(10,(0,0,1,1,0,0)),(-1,(0,0,1,1,0,1)),(-1,(0,0,1,1,1,0)),(3,(0,0,1,1,1,1))]
def typedRow151 : LPoly := [(-1,(0,1,-1,-1,-1,-1)),(2,(0,1,-1,-1,0,-1)),(2,(0,1,-1,0,-1,-1)),(25,(0,1,-1,0,0,-1)),(2,(0,1,-1,1,0,-1)),(-3,(0,1,0,-1,-1,-1)),(4,(0,1,0,-1,0,-1)),(11,(0,1,0,-1,0,0)),(6,(0,1,0,0,-1,-1)),(48,(0,1,0,0,0,-1)),(46,(0,1,0,0,0,0)),(-2,(0,1,0,0,1,0)),(4,(0,1,0,1,0,-1)),(11,(0,1,0,1,0,0)),(7,(0,1,0,1,1,0)),(4,(0,1,1,-1,0,0)),(26,(0,1,1,0,0,0)),(-2,(0,1,1,0,1,0)),(4,(0,1,1,1,0,0))]
def SixPartition13R10PRLVal : LPoly := (typedRow150++typedRow151)

def SixPartition13R10PRRLRaw : LPoly := [(2,(0,1,1,1,1,0)),(2,(1,-1,-1,-1,-1,0)),(7,(1,-1,-1,0,-1,0)),(7,(1,-1,0,-1,-1,0)),(12,(1,-1,0,0,-1,0)),(9,(1,-1,0,0,0,1)),(3,(1,-1,0,1,0,1)),(3,(1,-1,1,0,0,1)),(1,(1,-1,1,1,0,1)),(2,(1,0,-1,-1,-1,-1)),(4,(1,0,-1,-1,-1,0)),(7,(1,0,-1,0,-1,-1)),(11,(1,0,-1,0,-1,0)),(4,(1,0,-1,0,0,0)),(2,(1,0,-1,1,0,0)),(-2,(1,0,0,-1,-1,-1)),(26,(1,0,0,-1,-1,0)),(-2,(1,0,0,0,-1,-1)),(46,(1,0,0,0,-1,0)),(48,(1,0,0,0,0,0))]
def SixPartition13R10PRRLVal : LPoly := [(2,(0,1,1,1,1,0)),(2,(1,-1,-1,-1,-1,0)),(7,(1,-1,-1,0,-1,0)),(7,(1,-1,0,-1,-1,0)),(12,(1,-1,0,0,-1,0)),(9,(1,-1,0,0,0,1)),(3,(1,-1,0,1,0,1)),(3,(1,-1,1,0,0,1)),(1,(1,-1,1,1,0,1)),(2,(1,0,-1,-1,-1,-1)),(4,(1,0,-1,-1,-1,0)),(7,(1,0,-1,0,-1,-1)),(11,(1,0,-1,0,-1,0)),(4,(1,0,-1,0,0,0)),(2,(1,0,-1,1,0,0)),(-2,(1,0,0,-1,-1,-1)),(26,(1,0,0,-1,-1,0)),(-2,(1,0,0,0,-1,-1)),(46,(1,0,0,0,-1,0)),(48,(1,0,0,0,0,0))]

def typedRow152 : LPoly := [(6,(1,0,0,0,0,1)),(25,(1,0,0,1,0,0)),(2,(1,0,0,1,0,1)),(4,(1,0,1,-1,-1,0)),(11,(1,0,1,0,-1,0)),(4,(1,0,1,0,0,0)),(-3,(1,0,1,0,0,1)),(2,(1,0,1,1,0,0)),(-1,(1,0,1,1,0,1)),(3,(1,1,-1,-1,-1,-1)),(10,(1,1,-1,0,-1,-1)),(3,(1,1,-1,0,0,-1)),(1,(1,1,-1,1,0,-1)),(10,(1,1,0,-1,-1,-1)),(21,(1,1,0,0,-1,-1)),(9,(1,1,0,0,0,-1)),(21,(1,1,0,0,0,0)),(3,(1,1,0,1,0,-1)),(10,(1,1,0,1,0,0)),(10,(1,1,1,0,0,0))]
def typedRow153 : LPoly := [(3,(1,1,1,1,0,0))]
def SixPartition13R10PRRRRaw : LPoly := (typedRow152++typedRow153)
def typedRow154 : LPoly := [(6,(1,0,0,0,0,1)),(25,(1,0,0,1,0,0)),(2,(1,0,0,1,0,1)),(4,(1,0,1,-1,-1,0)),(11,(1,0,1,0,-1,0)),(4,(1,0,1,0,0,0)),(-3,(1,0,1,0,0,1)),(2,(1,0,1,1,0,0)),(-1,(1,0,1,1,0,1)),(3,(1,1,-1,-1,-1,-1)),(10,(1,1,-1,0,-1,-1)),(3,(1,1,-1,0,0,-1)),(1,(1,1,-1,1,0,-1)),(10,(1,1,0,-1,-1,-1)),(21,(1,1,0,0,-1,-1)),(9,(1,1,0,0,0,-1)),(21,(1,1,0,0,0,0)),(3,(1,1,0,1,0,-1)),(10,(1,1,0,1,0,0)),(10,(1,1,1,0,0,0))]
def typedRow155 : LPoly := [(3,(1,1,1,1,0,0))]
def SixPartition13R10PRRRVal : LPoly := (typedRow154++typedRow155)

def SixPartition13R10PRRRaw : LPoly := SixPartition13R10PRRLRaw++SixPartition13R10PRRRRaw
def typedRow156 : LPoly := [(2,(0,1,1,1,1,0)),(2,(1,-1,-1,-1,-1,0)),(7,(1,-1,-1,0,-1,0)),(7,(1,-1,0,-1,-1,0)),(12,(1,-1,0,0,-1,0)),(9,(1,-1,0,0,0,1)),(3,(1,-1,0,1,0,1)),(3,(1,-1,1,0,0,1)),(1,(1,-1,1,1,0,1)),(2,(1,0,-1,-1,-1,-1)),(4,(1,0,-1,-1,-1,0)),(7,(1,0,-1,0,-1,-1)),(11,(1,0,-1,0,-1,0)),(4,(1,0,-1,0,0,0)),(2,(1,0,-1,1,0,0)),(-2,(1,0,0,-1,-1,-1)),(26,(1,0,0,-1,-1,0)),(-2,(1,0,0,0,-1,-1)),(46,(1,0,0,0,-1,0)),(48,(1,0,0,0,0,0))]
def typedRow157 : LPoly := [(6,(1,0,0,0,0,1)),(25,(1,0,0,1,0,0)),(2,(1,0,0,1,0,1)),(4,(1,0,1,-1,-1,0)),(11,(1,0,1,0,-1,0)),(4,(1,0,1,0,0,0)),(-3,(1,0,1,0,0,1)),(2,(1,0,1,1,0,0)),(-1,(1,0,1,1,0,1)),(3,(1,1,-1,-1,-1,-1)),(10,(1,1,-1,0,-1,-1)),(3,(1,1,-1,0,0,-1)),(1,(1,1,-1,1,0,-1)),(10,(1,1,0,-1,-1,-1)),(21,(1,1,0,0,-1,-1)),(9,(1,1,0,0,0,-1)),(21,(1,1,0,0,0,0)),(3,(1,1,0,1,0,-1)),(10,(1,1,0,1,0,0)),(10,(1,1,1,0,0,0))]
def typedRow158 : LPoly := [(3,(1,1,1,1,0,0))]
def SixPartition13R10PRRVal : LPoly := (typedRow156++(typedRow157++typedRow158))

def SixPartition13R10PRRaw : LPoly := SixPartition13R10PRLRaw++SixPartition13R10PRRRaw
def typedRow159 : LPoly := [(10,(0,0,0,0,0,1)),(10,(0,0,0,0,1,0)),(4,(0,0,0,0,1,1)),(2,(0,0,0,1,0,-1)),(70,(0,0,0,1,0,0)),(2,(0,0,0,1,0,1)),(-5,(0,0,0,1,1,0)),(-4,(0,0,0,1,1,1)),(-1,(0,0,1,-1,-1,0)),(10,(0,0,1,-1,0,0)),(-1,(0,0,1,-1,0,1)),(2,(0,0,1,0,-1,0)),(70,(0,0,1,0,0,0)),(-5,(0,0,1,0,0,1)),(2,(0,0,1,0,1,0)),(-4,(0,0,1,0,1,1)),(10,(0,0,1,1,0,0)),(-1,(0,0,1,1,0,1)),(-1,(0,0,1,1,1,0)),(3,(0,0,1,1,1,1))]
def typedRow160 : LPoly := [(-1,(0,1,-1,-1,-1,-1)),(2,(0,1,-1,-1,0,-1)),(2,(0,1,-1,0,-1,-1)),(25,(0,1,-1,0,0,-1)),(2,(0,1,-1,1,0,-1)),(-3,(0,1,0,-1,-1,-1)),(4,(0,1,0,-1,0,-1)),(11,(0,1,0,-1,0,0)),(6,(0,1,0,0,-1,-1)),(48,(0,1,0,0,0,-1)),(46,(0,1,0,0,0,0)),(-2,(0,1,0,0,1,0)),(4,(0,1,0,1,0,-1)),(11,(0,1,0,1,0,0)),(7,(0,1,0,1,1,0)),(4,(0,1,1,-1,0,0)),(26,(0,1,1,0,0,0)),(-2,(0,1,1,0,1,0)),(4,(0,1,1,1,0,0)),(2,(0,1,1,1,1,0))]
def typedRow161 : LPoly := [(2,(1,-1,-1,-1,-1,0)),(7,(1,-1,-1,0,-1,0)),(7,(1,-1,0,-1,-1,0)),(12,(1,-1,0,0,-1,0)),(9,(1,-1,0,0,0,1)),(3,(1,-1,0,1,0,1)),(3,(1,-1,1,0,0,1)),(1,(1,-1,1,1,0,1)),(2,(1,0,-1,-1,-1,-1)),(4,(1,0,-1,-1,-1,0)),(7,(1,0,-1,0,-1,-1)),(11,(1,0,-1,0,-1,0)),(4,(1,0,-1,0,0,0)),(2,(1,0,-1,1,0,0)),(-2,(1,0,0,-1,-1,-1)),(26,(1,0,0,-1,-1,0)),(-2,(1,0,0,0,-1,-1)),(46,(1,0,0,0,-1,0)),(48,(1,0,0,0,0,0)),(6,(1,0,0,0,0,1))]
def typedRow162 : LPoly := [(25,(1,0,0,1,0,0)),(2,(1,0,0,1,0,1)),(4,(1,0,1,-1,-1,0)),(11,(1,0,1,0,-1,0)),(4,(1,0,1,0,0,0)),(-3,(1,0,1,0,0,1)),(2,(1,0,1,1,0,0)),(-1,(1,0,1,1,0,1)),(3,(1,1,-1,-1,-1,-1)),(10,(1,1,-1,0,-1,-1)),(3,(1,1,-1,0,0,-1)),(1,(1,1,-1,1,0,-1)),(10,(1,1,0,-1,-1,-1)),(21,(1,1,0,0,-1,-1)),(9,(1,1,0,0,0,-1)),(21,(1,1,0,0,0,0)),(3,(1,1,0,1,0,-1)),(10,(1,1,0,1,0,0)),(10,(1,1,1,0,0,0)),(3,(1,1,1,1,0,0))]
def SixPartition13R10PRVal : LPoly := ((typedRow159++typedRow160)++(typedRow161++typedRow162))

def SixPartition13R10PRaw : LPoly := SixPartition13R10PLRaw++SixPartition13R10PRRaw
def typedRow163 : LPoly := [(20,(0,0,0,0,0,1)),(20,(0,0,0,0,1,0)),(8,(0,0,0,0,1,1)),(4,(0,0,0,1,0,-1)),(140,(0,0,0,1,0,0)),(4,(0,0,0,1,0,1)),(-10,(0,0,0,1,1,0)),(-8,(0,0,0,1,1,1)),(-2,(0,0,1,-1,-1,0)),(20,(0,0,1,-1,0,0)),(-2,(0,0,1,-1,0,1)),(4,(0,0,1,0,-1,0)),(140,(0,0,1,0,0,0)),(-10,(0,0,1,0,0,1)),(4,(0,0,1,0,1,0)),(-8,(0,0,1,0,1,1)),(20,(0,0,1,1,0,0)),(-2,(0,0,1,1,0,1)),(-2,(0,0,1,1,1,0)),(6,(0,0,1,1,1,1))]
def typedRow164 : LPoly := [(-2,(0,1,-1,-1,-1,-1)),(4,(0,1,-1,-1,0,-1)),(4,(0,1,-1,0,-1,-1)),(50,(0,1,-1,0,0,-1)),(4,(0,1,-1,1,0,-1)),(-6,(0,1,0,-1,-1,-1)),(8,(0,1,0,-1,0,-1)),(22,(0,1,0,-1,0,0)),(12,(0,1,0,0,-1,-1)),(96,(0,1,0,0,0,-1)),(92,(0,1,0,0,0,0)),(-4,(0,1,0,0,1,0)),(8,(0,1,0,1,0,-1)),(22,(0,1,0,1,0,0)),(14,(0,1,0,1,1,0)),(8,(0,1,1,-1,0,0)),(52,(0,1,1,0,0,0)),(-4,(0,1,1,0,1,0)),(8,(0,1,1,1,0,0)),(4,(0,1,1,1,1,0))]
def typedRow165 : LPoly := [(4,(1,-1,-1,-1,-1,0)),(14,(1,-1,-1,0,-1,0)),(14,(1,-1,0,-1,-1,0)),(24,(1,-1,0,0,-1,0)),(18,(1,-1,0,0,0,1)),(6,(1,-1,0,1,0,1)),(6,(1,-1,1,0,0,1)),(2,(1,-1,1,1,0,1)),(4,(1,0,-1,-1,-1,-1)),(8,(1,0,-1,-1,-1,0)),(14,(1,0,-1,0,-1,-1)),(22,(1,0,-1,0,-1,0)),(8,(1,0,-1,0,0,0)),(4,(1,0,-1,1,0,0)),(-4,(1,0,0,-1,-1,-1)),(52,(1,0,0,-1,-1,0)),(-4,(1,0,0,0,-1,-1)),(92,(1,0,0,0,-1,0)),(96,(1,0,0,0,0,0)),(12,(1,0,0,0,0,1))]
def typedRow166 : LPoly := [(50,(1,0,0,1,0,0)),(4,(1,0,0,1,0,1)),(8,(1,0,1,-1,-1,0)),(22,(1,0,1,0,-1,0)),(8,(1,0,1,0,0,0)),(-6,(1,0,1,0,0,1)),(4,(1,0,1,1,0,0)),(-2,(1,0,1,1,0,1)),(6,(1,1,-1,-1,-1,-1)),(20,(1,1,-1,0,-1,-1)),(6,(1,1,-1,0,0,-1)),(2,(1,1,-1,1,0,-1)),(20,(1,1,0,-1,-1,-1)),(42,(1,1,0,0,-1,-1)),(18,(1,1,0,0,0,-1)),(42,(1,1,0,0,0,0)),(6,(1,1,0,1,0,-1)),(20,(1,1,0,1,0,0)),(20,(1,1,1,0,0,0)),(6,(1,1,1,1,0,0))]
def SixPartition13R10PVal : LPoly := ((typedRow163++typedRow164)++(typedRow165++typedRow166))

def typedRow167 : LPoly := [(8,(1,1,0,0,-1,-1)),(8,(0,-1,0,0,0,0)),(-4,(1,0,0,0,-1,-1)),(8,(0,1,0,0,0,-1)),(8,(1,-1,0,-1,-1,0)),(-4,(1,0,0,-1,-1,-1)),(4,(0,1,-1,0,0,-1)),(4,(0,-1,0,1,0,0)),(-2,(0,0,-1,1,0,-1)),(20,(0,1,-1,0,0,-1)),(20,(0,-1,0,0,0,0)),(-10,(0,0,-1,0,0,-1)),(4,(0,1,-1,0,0,-1)),(4,(0,-1,0,-1,0,0)),(-2,(0,0,-1,-1,0,-1)),(4,(1,0,1,0,-1,0)),(4,(-1,0,0,-1,0,0)),(-2,(0,0,1,-1,-1,0)),(20,(1,0,0,0,-1,0)),(20,(-1,0,0,-1,0,0))]
def typedRow168 : LPoly := [(-10,(0,0,0,-1,-1,0)),(12,(1,1,0,-1,-1,-1)),(12,(-1,0,0,0,0,0)),(-6,(0,1,0,-1,-1,-1)),(4,(1,0,-1,0,-1,0)),(4,(-1,0,0,-1,0,0)),(-2,(0,0,-1,-1,-1,0))]
def SixPartition13R10QLLRaw : LPoly := (typedRow167++typedRow168)
def typedRow169 : LPoly := [(-10,(0,0,0,1,1,0)),(-2,(0,0,1,-1,-1,0)),(-2,(0,0,1,-1,0,1)),(-10,(0,0,1,0,0,1)),(-2,(0,0,1,1,0,1)),(-2,(0,0,1,1,1,0)),(28,(0,1,-1,0,0,-1)),(-6,(0,1,0,-1,-1,-1)),(4,(0,1,0,-1,0,0)),(8,(0,1,0,0,0,-1)),(28,(0,1,0,0,0,0)),(4,(0,1,0,1,0,0)),(8,(1,-1,0,-1,-1,0)),(4,(1,0,-1,0,-1,0)),(-4,(1,0,0,-1,-1,-1)),(-4,(1,0,0,0,-1,-1)),(20,(1,0,0,0,-1,0)),(12,(1,0,0,0,0,0)),(28,(1,0,0,1,0,0)),(4,(1,0,1,0,-1,0))]
def typedRow170 : LPoly := [(12,(1,1,0,-1,-1,-1)),(8,(1,1,0,0,-1,-1))]
def SixPartition13R10QLLVal : LPoly := (typedRow169++typedRow170)

def typedRow171 : LPoly := [(4,(1,1,-1,0,-1,-1)),(4,(-1,0,0,-1,0,0)),(-2,(0,1,-1,-1,-1,-1)),(8,(1,0,0,0,-1,0)),(8,(-1,-1,0,0,0,0)),(-4,(0,-1,0,0,-1,0)),(16,(1,1,0,0,-1,-1)),(16,(-1,-1,0,-1,0,0)),(-8,(0,0,0,-1,-1,-1)),(12,(0,1,0,0,0,-1)),(12,(-1,-1,-1,0,0,0)),(-6,(-1,0,-1,0,0,-1)),(8,(1,-1,-1,0,-1,0)),(8,(-1,0,0,0,0,0)),(-4,(0,-1,-1,0,-1,0)),(16,(1,1,-1,0,-1,-1)),(16,(-1,-1,0,0,0,0)),(-8,(0,0,-1,0,-1,-1)),(4,(0,1,-1,0,0,-1)),(4,(-1,-1,0,-1,0,0))]
def typedRow172 : LPoly := [(-2,(-1,0,-1,-1,0,-1)),(76,(0,1,0,0,0,-1)),(64,(1,0,0,0,-1,0)),(18,(1,1,0,0,-1,-1)),(8,(0,-1,0,-1,0,1)),(140,(0,0,0,-1,0,0)),(8,(0,1,0,-1,0,-1)),(52,(1,0,0,-1,-1,0))]
def SixPartition13R10QLRRaw : LPoly := (typedRow171++typedRow172)
def typedRow173 : LPoly := [(140,(0,0,0,1,0,0)),(-8,(0,0,0,1,1,1)),(-8,(0,0,1,0,1,1)),(-2,(0,1,-1,-1,-1,-1)),(4,(0,1,-1,0,0,-1)),(8,(0,1,0,-1,0,-1)),(88,(0,1,0,0,0,-1)),(-4,(0,1,0,0,1,0)),(8,(0,1,0,1,0,-1)),(-4,(0,1,1,0,1,0)),(8,(1,-1,-1,0,-1,0)),(52,(1,0,0,-1,-1,0)),(72,(1,0,0,0,-1,0)),(8,(1,0,0,0,0,0)),(4,(1,0,0,1,0,0)),(-6,(1,0,1,0,0,1)),(-2,(1,0,1,1,0,1)),(20,(1,1,-1,0,-1,-1)),(34,(1,1,0,0,-1,-1)),(24,(1,1,0,0,0,0))]
def typedRow174 : LPoly := [(20,(1,1,0,1,0,0)),(12,(1,1,1,0,0,0))]
def SixPartition13R10QLRVal : LPoly := (typedRow173++typedRow174)

def SixPartition13R10QLRaw : LPoly := SixPartition13R10QLLRaw++SixPartition13R10QLRRaw
def typedRow175 : LPoly := [(140,(0,0,0,1,0,0)),(-10,(0,0,0,1,1,0)),(-8,(0,0,0,1,1,1)),(-2,(0,0,1,-1,-1,0)),(-2,(0,0,1,-1,0,1)),(-10,(0,0,1,0,0,1)),(-8,(0,0,1,0,1,1)),(-2,(0,0,1,1,0,1)),(-2,(0,0,1,1,1,0)),(-2,(0,1,-1,-1,-1,-1)),(32,(0,1,-1,0,0,-1)),(-6,(0,1,0,-1,-1,-1)),(8,(0,1,0,-1,0,-1)),(4,(0,1,0,-1,0,0)),(96,(0,1,0,0,0,-1)),(28,(0,1,0,0,0,0)),(-4,(0,1,0,0,1,0)),(8,(0,1,0,1,0,-1)),(4,(0,1,0,1,0,0)),(-4,(0,1,1,0,1,0))]
def typedRow176 : LPoly := [(8,(1,-1,-1,0,-1,0)),(8,(1,-1,0,-1,-1,0)),(4,(1,0,-1,0,-1,0)),(-4,(1,0,0,-1,-1,-1)),(52,(1,0,0,-1,-1,0)),(-4,(1,0,0,0,-1,-1)),(92,(1,0,0,0,-1,0)),(20,(1,0,0,0,0,0)),(32,(1,0,0,1,0,0)),(4,(1,0,1,0,-1,0)),(-6,(1,0,1,0,0,1)),(-2,(1,0,1,1,0,1)),(20,(1,1,-1,0,-1,-1)),(12,(1,1,0,-1,-1,-1)),(42,(1,1,0,0,-1,-1)),(24,(1,1,0,0,0,0)),(20,(1,1,0,1,0,0)),(12,(1,1,1,0,0,0))]
def SixPartition13R10QLVal : LPoly := (typedRow175++typedRow176)

def typedRow177 : LPoly := [(8,(1,1,0,-1,-1,-1)),(8,(-1,0,-1,1,1,0)),(20,(0,0,-1,1,0,0)),(4,(0,1,-1,1,0,-1)),(18,(-1,0,-1,0,1,0)),(140,(0,0,-1,0,0,0)),(18,(0,1,-1,0,0,-1)),(18,(1,0,-1,0,-1,0)),(20,(0,0,-1,-1,0,0)),(4,(0,1,-1,-1,0,-1)),(8,(1,0,-1,-1,-1,0)),(6,(1,1,-1,-1,-1,-1)),(18,(0,-1,0,1,0,0)),(4,(0,0,0,1,0,-1)),(64,(0,-1,0,0,0,0)),(20,(0,0,0,0,0,-1)),(24,(1,-1,0,0,-1,0)),(18,(0,-1,0,-1,0,0)),(4,(0,0,0,-1,0,-1)),(6,(1,-1,0,-1,-1,0))]
def typedRow178 : LPoly := [(8,(0,-1,-1,1,0,0)),(52,(0,-1,-1,0,0,0)),(6,(1,-1,-1,0,-1,0)),(14,(1,0,-1,0,-1,-1)),(8,(0,-1,-1,-1,0,0)),(4,(1,-1,-1,-1,-1,0)),(4,(1,0,-1,-1,-1,-1))]
def SixPartition13R10QRLRaw : LPoly := (typedRow177++typedRow178)
def typedRow179 : LPoly := [(20,(0,0,0,0,0,1)),(4,(0,0,0,1,0,-1)),(4,(0,0,0,1,0,1)),(20,(0,0,1,-1,0,0)),(140,(0,0,1,0,0,0)),(20,(0,0,1,1,0,0)),(4,(0,1,-1,-1,0,-1)),(18,(0,1,-1,0,0,-1)),(4,(0,1,-1,1,0,-1)),(18,(0,1,0,-1,0,0)),(64,(0,1,0,0,0,0)),(18,(0,1,0,1,0,0)),(8,(0,1,1,-1,0,0)),(52,(0,1,1,0,0,0)),(8,(0,1,1,1,0,0)),(4,(1,-1,-1,-1,-1,0)),(6,(1,-1,-1,0,-1,0)),(6,(1,-1,0,-1,-1,0)),(24,(1,-1,0,0,-1,0)),(4,(1,0,-1,-1,-1,-1))]
def typedRow180 : LPoly := [(8,(1,0,-1,-1,-1,0)),(14,(1,0,-1,0,-1,-1)),(18,(1,0,-1,0,-1,0)),(8,(1,0,1,-1,-1,0)),(18,(1,0,1,0,-1,0)),(6,(1,1,-1,-1,-1,-1)),(8,(1,1,0,-1,-1,-1))]
def SixPartition13R10QRLVal : LPoly := (typedRow179++typedRow180)

def typedRow181 : LPoly := [(6,(-1,-1,1,0,0,1)),(8,(-1,0,1,0,0,0)),(4,(0,0,1,0,-1,0)),(2,(-1,-1,1,-1,0,1)),(4,(-1,0,1,-1,0,0)),(18,(-1,-1,0,0,0,1)),(76,(-1,0,0,0,0,0)),(18,(-1,1,0,0,0,-1)),(20,(0,0,0,0,-1,0)),(12,(0,1,0,0,-1,-1)),(6,(-1,-1,0,-1,0,1)),(18,(-1,0,0,-1,0,0)),(6,(-1,1,0,-1,0,-1)),(8,(-1,0,-1,0,0,0)),(6,(-1,1,-1,0,0,-1)),(4,(0,0,-1,0,-1,0)),(4,(0,1,-1,0,-1,-1)),(4,(-1,0,-1,-1,0,0)),(2,(-1,1,-1,-1,0,-1)),(18,(-1,-1,0,0,0,0))]
def typedRow182 : LPoly := [(12,(-1,0,0,0,0,-1)),(8,(0,0,0,0,-1,-1)),(4,(-1,0,0,-1,0,-1)),(14,(0,-1,0,-1,-1,0)),(8,(-1,-1,-1,0,0,0)),(6,(-1,-1,-1,-1,0,0)),(4,(0,-1,-1,-1,-1,0)),(6,(0,0,-1,-1,-1,-1))]
def SixPartition13R10QRRRaw : LPoly := (typedRow181++typedRow182)
def typedRow183 : LPoly := [(20,(0,0,0,0,1,0)),(8,(0,0,0,0,1,1)),(4,(0,0,1,0,-1,0)),(4,(0,0,1,0,1,0)),(6,(0,0,1,1,1,1)),(4,(0,1,-1,0,-1,-1)),(12,(0,1,0,0,-1,-1)),(14,(0,1,0,1,1,0)),(4,(0,1,1,1,1,0)),(18,(1,-1,0,0,0,1)),(6,(1,-1,0,1,0,1)),(6,(1,-1,1,0,0,1)),(2,(1,-1,1,1,0,1)),(8,(1,0,-1,0,0,0)),(4,(1,0,-1,1,0,0)),(76,(1,0,0,0,0,0)),(12,(1,0,0,0,0,1)),(18,(1,0,0,1,0,0)),(4,(1,0,0,1,0,1)),(8,(1,0,1,0,0,0))]
def typedRow184 : LPoly := [(4,(1,0,1,1,0,0)),(6,(1,1,-1,0,0,-1)),(2,(1,1,-1,1,0,-1)),(18,(1,1,0,0,0,-1)),(18,(1,1,0,0,0,0)),(6,(1,1,0,1,0,-1)),(8,(1,1,1,0,0,0)),(6,(1,1,1,1,0,0))]
def SixPartition13R10QRRVal : LPoly := (typedRow183++typedRow184)

def SixPartition13R10QRRaw : LPoly := SixPartition13R10QRLRaw++SixPartition13R10QRRRaw
def typedRow185 : LPoly := [(20,(0,0,0,0,0,1)),(20,(0,0,0,0,1,0)),(8,(0,0,0,0,1,1)),(4,(0,0,0,1,0,-1)),(4,(0,0,0,1,0,1)),(20,(0,0,1,-1,0,0)),(4,(0,0,1,0,-1,0)),(140,(0,0,1,0,0,0)),(4,(0,0,1,0,1,0)),(20,(0,0,1,1,0,0)),(6,(0,0,1,1,1,1)),(4,(0,1,-1,-1,0,-1)),(4,(0,1,-1,0,-1,-1)),(18,(0,1,-1,0,0,-1)),(4,(0,1,-1,1,0,-1)),(18,(0,1,0,-1,0,0)),(12,(0,1,0,0,-1,-1)),(64,(0,1,0,0,0,0)),(18,(0,1,0,1,0,0)),(14,(0,1,0,1,1,0))]
def typedRow186 : LPoly := [(8,(0,1,1,-1,0,0)),(52,(0,1,1,0,0,0)),(8,(0,1,1,1,0,0)),(4,(0,1,1,1,1,0)),(4,(1,-1,-1,-1,-1,0)),(6,(1,-1,-1,0,-1,0)),(6,(1,-1,0,-1,-1,0)),(24,(1,-1,0,0,-1,0)),(18,(1,-1,0,0,0,1)),(6,(1,-1,0,1,0,1)),(6,(1,-1,1,0,0,1)),(2,(1,-1,1,1,0,1)),(4,(1,0,-1,-1,-1,-1)),(8,(1,0,-1,-1,-1,0)),(14,(1,0,-1,0,-1,-1)),(18,(1,0,-1,0,-1,0)),(8,(1,0,-1,0,0,0)),(4,(1,0,-1,1,0,0)),(76,(1,0,0,0,0,0)),(12,(1,0,0,0,0,1))]
def typedRow187 : LPoly := [(18,(1,0,0,1,0,0)),(4,(1,0,0,1,0,1)),(8,(1,0,1,-1,-1,0)),(18,(1,0,1,0,-1,0)),(8,(1,0,1,0,0,0)),(4,(1,0,1,1,0,0)),(6,(1,1,-1,-1,-1,-1)),(6,(1,1,-1,0,0,-1)),(2,(1,1,-1,1,0,-1)),(8,(1,1,0,-1,-1,-1)),(18,(1,1,0,0,0,-1)),(18,(1,1,0,0,0,0)),(6,(1,1,0,1,0,-1)),(8,(1,1,1,0,0,0)),(6,(1,1,1,1,0,0))]
def SixPartition13R10QRVal : LPoly := (typedRow185++(typedRow186++typedRow187))

def SixPartition13R10QRaw : LPoly := SixPartition13R10QLRaw++SixPartition13R10QRRaw
def typedRow188 : LPoly := [(20,(0,0,0,0,0,1)),(20,(0,0,0,0,1,0)),(8,(0,0,0,0,1,1)),(4,(0,0,0,1,0,-1)),(140,(0,0,0,1,0,0)),(4,(0,0,0,1,0,1)),(-10,(0,0,0,1,1,0)),(-8,(0,0,0,1,1,1)),(-2,(0,0,1,-1,-1,0)),(20,(0,0,1,-1,0,0)),(-2,(0,0,1,-1,0,1)),(4,(0,0,1,0,-1,0)),(140,(0,0,1,0,0,0)),(-10,(0,0,1,0,0,1)),(4,(0,0,1,0,1,0)),(-8,(0,0,1,0,1,1)),(20,(0,0,1,1,0,0)),(-2,(0,0,1,1,0,1)),(-2,(0,0,1,1,1,0)),(6,(0,0,1,1,1,1))]
def typedRow189 : LPoly := [(-2,(0,1,-1,-1,-1,-1)),(4,(0,1,-1,-1,0,-1)),(4,(0,1,-1,0,-1,-1)),(50,(0,1,-1,0,0,-1)),(4,(0,1,-1,1,0,-1)),(-6,(0,1,0,-1,-1,-1)),(8,(0,1,0,-1,0,-1)),(22,(0,1,0,-1,0,0)),(12,(0,1,0,0,-1,-1)),(96,(0,1,0,0,0,-1)),(92,(0,1,0,0,0,0)),(-4,(0,1,0,0,1,0)),(8,(0,1,0,1,0,-1)),(22,(0,1,0,1,0,0)),(14,(0,1,0,1,1,0)),(8,(0,1,1,-1,0,0)),(52,(0,1,1,0,0,0)),(-4,(0,1,1,0,1,0)),(8,(0,1,1,1,0,0)),(4,(0,1,1,1,1,0))]
def typedRow190 : LPoly := [(4,(1,-1,-1,-1,-1,0)),(14,(1,-1,-1,0,-1,0)),(14,(1,-1,0,-1,-1,0)),(24,(1,-1,0,0,-1,0)),(18,(1,-1,0,0,0,1)),(6,(1,-1,0,1,0,1)),(6,(1,-1,1,0,0,1)),(2,(1,-1,1,1,0,1)),(4,(1,0,-1,-1,-1,-1)),(8,(1,0,-1,-1,-1,0)),(14,(1,0,-1,0,-1,-1)),(22,(1,0,-1,0,-1,0)),(8,(1,0,-1,0,0,0)),(4,(1,0,-1,1,0,0)),(-4,(1,0,0,-1,-1,-1)),(52,(1,0,0,-1,-1,0)),(-4,(1,0,0,0,-1,-1)),(92,(1,0,0,0,-1,0)),(96,(1,0,0,0,0,0)),(12,(1,0,0,0,0,1))]
def typedRow191 : LPoly := [(50,(1,0,0,1,0,0)),(4,(1,0,0,1,0,1)),(8,(1,0,1,-1,-1,0)),(22,(1,0,1,0,-1,0)),(8,(1,0,1,0,0,0)),(-6,(1,0,1,0,0,1)),(4,(1,0,1,1,0,0)),(-2,(1,0,1,1,0,1)),(6,(1,1,-1,-1,-1,-1)),(20,(1,1,-1,0,-1,-1)),(6,(1,1,-1,0,0,-1)),(2,(1,1,-1,1,0,-1)),(20,(1,1,0,-1,-1,-1)),(42,(1,1,0,0,-1,-1)),(18,(1,1,0,0,0,-1)),(42,(1,1,0,0,0,0)),(6,(1,1,0,1,0,-1)),(20,(1,1,0,1,0,0)),(20,(1,1,1,0,0,0)),(6,(1,1,1,1,0,0))]
def SixPartition13R10QVal : LPoly := ((typedRow188++typedRow189)++(typedRow190++typedRow191))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition13R10PLLLEq : normGapFuel 158 SixPartition13R10PLLLRaw = SixPartition13R10PLLLVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition13R10PLLREq : normGapFuel 158 SixPartition13R10PLLRRaw = SixPartition13R10PLLRVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition13R10PLLEq : normGapFuel 159 SixPartition13R10PLLRaw = SixPartition13R10PLLVal := by
  change addLP (normGapFuel 158 SixPartition13R10PLLLRaw) (normGapFuel 158 SixPartition13R10PLLRRaw) = SixPartition13R10PLLVal
  rw [SixPartition13R10PLLLEq,SixPartition13R10PLLREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition13R10PLRLEq : normGapFuel 158 SixPartition13R10PLRLRaw = SixPartition13R10PLRLVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition13R10PLRREq : normGapFuel 158 SixPartition13R10PLRRRaw = SixPartition13R10PLRRVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition13R10PLREq : normGapFuel 159 SixPartition13R10PLRRaw = SixPartition13R10PLRVal := by
  change addLP (normGapFuel 158 SixPartition13R10PLRLRaw) (normGapFuel 158 SixPartition13R10PLRRRaw) = SixPartition13R10PLRVal
  rw [SixPartition13R10PLRLEq,SixPartition13R10PLRREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition13R10PLEq : normGapFuel 160 SixPartition13R10PLRaw = SixPartition13R10PLVal := by
  change addLP (normGapFuel 159 SixPartition13R10PLLRaw) (normGapFuel 159 SixPartition13R10PLRRaw) = SixPartition13R10PLVal
  rw [SixPartition13R10PLLEq,SixPartition13R10PLREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition13R10PRLLEq : normGapFuel 158 SixPartition13R10PRLLRaw = SixPartition13R10PRLLVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition13R10PRLREq : normGapFuel 158 SixPartition13R10PRLRRaw = SixPartition13R10PRLRVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition13R10PRLEq : normGapFuel 159 SixPartition13R10PRLRaw = SixPartition13R10PRLVal := by
  change addLP (normGapFuel 158 SixPartition13R10PRLLRaw) (normGapFuel 158 SixPartition13R10PRLRRaw) = SixPartition13R10PRLVal
  rw [SixPartition13R10PRLLEq,SixPartition13R10PRLREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition13R10PRRLEq : normGapFuel 158 SixPartition13R10PRRLRaw = SixPartition13R10PRRLVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition13R10PRRREq : normGapFuel 158 SixPartition13R10PRRRRaw = SixPartition13R10PRRRVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition13R10PRREq : normGapFuel 159 SixPartition13R10PRRRaw = SixPartition13R10PRRVal := by
  change addLP (normGapFuel 158 SixPartition13R10PRRLRaw) (normGapFuel 158 SixPartition13R10PRRRRaw) = SixPartition13R10PRRVal
  rw [SixPartition13R10PRRLEq,SixPartition13R10PRRREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition13R10PREq : normGapFuel 160 SixPartition13R10PRRaw = SixPartition13R10PRVal := by
  change addLP (normGapFuel 159 SixPartition13R10PRLRaw) (normGapFuel 159 SixPartition13R10PRRRaw) = SixPartition13R10PRVal
  rw [SixPartition13R10PRLEq,SixPartition13R10PRREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition13R10PEq : normGapFuel 161 SixPartition13R10PRaw = SixPartition13R10PVal := by
  change addLP (normGapFuel 160 SixPartition13R10PLRaw) (normGapFuel 160 SixPartition13R10PRRaw) = SixPartition13R10PVal
  rw [SixPartition13R10PLEq,SixPartition13R10PREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition13R10QLLEq : normGapFuel 108 SixPartition13R10QLLRaw = SixPartition13R10QLLVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition13R10QLREq : normGapFuel 108 SixPartition13R10QLRRaw = SixPartition13R10QLRVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition13R10QLEq : normGapFuel 109 SixPartition13R10QLRaw = SixPartition13R10QLVal := by
  change addLP (normGapFuel 108 SixPartition13R10QLLRaw) (normGapFuel 108 SixPartition13R10QLRRaw) = SixPartition13R10QLVal
  rw [SixPartition13R10QLLEq,SixPartition13R10QLREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition13R10QRLEq : normGapFuel 108 SixPartition13R10QRLRaw = SixPartition13R10QRLVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition13R10QRREq : normGapFuel 108 SixPartition13R10QRRRaw = SixPartition13R10QRRVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition13R10QREq : normGapFuel 109 SixPartition13R10QRRaw = SixPartition13R10QRVal := by
  change addLP (normGapFuel 108 SixPartition13R10QRLRaw) (normGapFuel 108 SixPartition13R10QRRRaw) = SixPartition13R10QRVal
  rw [SixPartition13R10QRLEq,SixPartition13R10QRREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition13R10QEq : normGapFuel 110 SixPartition13R10QRaw = SixPartition13R10QVal := by
  change addLP (normGapFuel 109 SixPartition13R10QLRaw) (normGapFuel 109 SixPartition13R10QRRaw) = SixPartition13R10QVal
  rw [SixPartition13R10QLEq,SixPartition13R10QREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixGap13CompRow10 : normGapLP SixGap13Row10=normGapLP (compLP SixGap13CertRow10.1 SixGap13CertRow10.2) := by
  change normGapFuel 161 SixPartition13R10PRaw=normGapFuel 110 SixPartition13R10QRaw
  rw [SixPartition13R10PEq,SixPartition13R10QEq]
  rfl

def typedRow192 : LPoly := [(1,(-1,-1,-1,-1,0,0)),(1,(-1,-1,-1,0,0,0)),(1,(-1,-1,0,-1,0,0)),(1,(-1,-1,0,0,0,0)),(1,(-1,-1,0,0,1,1)),(1,(-1,-1,0,1,1,1)),(1,(-1,-1,1,0,1,1)),(1,(-1,-1,1,1,1,1)),(1,(-1,0,-1,0,1,0)),(1,(-1,0,-1,1,1,0)),(1,(-1,0,0,-1,0,0)),(1,(-1,0,0,0,0,0)),(2,(-1,0,0,0,1,0)),(2,(-1,0,0,1,1,0)),(1,(-1,0,1,0,1,0)),(1,(-1,0,1,0,1,1)),(1,(-1,0,1,1,1,0)),(1,(-1,0,1,1,1,1)),(1,(-1,1,0,0,1,0)),(1,(-1,1,0,1,1,0))]
def typedRow193 : LPoly := [(1,(-1,1,1,0,1,0)),(1,(-1,1,1,1,1,0)),(1,(0,-1,-1,-1,-1,0)),(1,(0,-1,-1,-1,0,0)),(2,(0,-1,-1,0,0,0)),(1,(0,-1,-1,1,0,0)),(1,(0,-1,0,-1,-1,0)),(1,(0,-1,0,-1,0,0)),(2,(0,-1,0,0,0,0)),(1,(0,-1,0,0,0,1)),(1,(0,-1,0,1,0,0)),(1,(0,-1,1,0,0,1)),(1,(0,0,-1,-1,-1,-1)),(1,(0,0,-1,-1,0,0)),(3,(0,0,-1,0,0,0)),(1,(0,0,-1,1,0,0)),(3,(0,0,0,-1,0,0)),(10,(0,0,0,0,0,0)),(3,(0,0,0,1,0,0)),(1,(0,0,1,-1,0,0))]
def typedRow194 : LPoly := [(3,(0,0,1,0,0,0)),(1,(0,0,1,1,0,0)),(1,(0,0,1,1,1,1)),(1,(0,1,-1,0,0,-1)),(1,(0,1,0,-1,0,0)),(1,(0,1,0,0,0,-1)),(2,(0,1,0,0,0,0)),(1,(0,1,0,1,0,0)),(1,(0,1,0,1,1,0)),(1,(0,1,1,-1,0,0)),(2,(0,1,1,0,0,0)),(1,(0,1,1,1,0,0)),(1,(0,1,1,1,1,0)),(1,(1,-1,-1,-1,-1,0)),(1,(1,-1,-1,0,-1,0)),(1,(1,-1,0,-1,-1,0)),(1,(1,-1,0,0,-1,0)),(1,(1,0,-1,-1,-1,-1)),(1,(1,0,-1,-1,-1,0)),(1,(1,0,-1,0,-1,-1))]
def typedRow195 : LPoly := [(1,(1,0,-1,0,-1,0)),(2,(1,0,0,-1,-1,0)),(2,(1,0,0,0,-1,0)),(1,(1,0,0,0,0,0)),(1,(1,0,0,1,0,0)),(1,(1,0,1,-1,-1,0)),(1,(1,0,1,0,-1,0)),(1,(1,1,-1,-1,-1,-1)),(1,(1,1,-1,0,-1,-1)),(1,(1,1,0,-1,-1,-1)),(1,(1,1,0,0,-1,-1)),(1,(1,1,0,0,0,0)),(1,(1,1,0,1,0,0)),(1,(1,1,1,0,0,0)),(1,(1,1,1,1,0,0))]
def SixGap13Row11 : LPoly := ((typedRow192++typedRow193)++(typedRow194++typedRow195))
def typedRow196 : Residual := [(2,(0,1,0,0,0,-1)),(4,(1,0,0,0,-1,0)),(2,(1,1,0,0,-1,-1)),(6,(0,0,0,-1,0,0)),(4,(1,0,0,-1,-1,0)),(2,(1,1,0,-1,-1,-1)),(2,(-1,0,-1,1,1,0)),(2,(0,0,-1,1,0,0)),(2,(-1,0,-1,0,1,0)),(6,(0,0,-1,0,0,0)),(2,(0,1,-1,0,0,-1)),(2,(1,0,-1,0,-1,0)),(2,(1,1,-1,0,-1,-1)),(2,(0,0,-1,-1,0,0)),(2,(1,0,-1,-1,-1,0)),(2,(1,1,-1,-1,-1,-1)),(2,(0,-1,0,1,0,0)),(4,(0,-1,0,0,0,0)),(2,(1,-1,0,0,-1,0)),(2,(0,-1,0,-1,0,0))]
def typedRow197 : Residual := [(2,(1,-1,0,-1,-1,0)),(2,(0,-1,-1,1,0,0)),(4,(0,-1,-1,0,0,0)),(2,(1,-1,-1,0,-1,0)),(2,(1,0,-1,0,-1,-1)),(2,(0,-1,-1,-1,0,0)),(2,(1,-1,-1,-1,-1,0)),(2,(1,0,-1,-1,-1,-1)),(2,(-1,0,0,0,0,0)),(2,(-1,0,0,-1,0,0)),(2,(-1,-1,0,0,0,0)),(2,(-1,-1,0,-1,0,0)),(2,(0,-1,0,-1,-1,0)),(2,(-1,-1,-1,0,0,0)),(2,(-1,-1,-1,-1,0,0)),(2,(0,-1,-1,-1,-1,0)),(2,(0,0,-1,-1,-1,-1))]
def SixGap13CertRow11 : CertRow := ([],(typedRow196++typedRow197))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixGap13CompRow11 :
    normGapLP SixGap13Row11 = normGapLP (compLP SixGap13CertRow11.1 SixGap13CertRow11.2) := by decide +kernel

def SixGap13UP : UPoly := [(0, SixGap13Row0),(1, SixGap13Row1),(2, SixGap13Row2),(3, SixGap13Row3),(4, SixGap13Row4),(5, SixGap13Row5),(6, SixGap13Row6),(7, SixGap13Row7),(8, SixGap13Row8),(9, SixGap13Row9),(10, SixGap13Row10),(11, SixGap13Row11)]
def SixGap13Cert : List CertRow := [SixGap13CertRow0, SixGap13CertRow1, SixGap13CertRow2, SixGap13CertRow3, SixGap13CertRow4, SixGap13CertRow5, SixGap13CertRow6, SixGap13CertRow7, SixGap13CertRow8, SixGap13CertRow9, SixGap13CertRow10, SixGap13CertRow11]
set_option maxRecDepth 8192 in
lemma SixGap13CompEq : normUP SixGap13UP = normCert SixGap13Cert := by
  change [normGapLP SixGap13Row0, normGapLP SixGap13Row1, normGapLP SixGap13Row2, normGapLP SixGap13Row3, normGapLP SixGap13Row4, normGapLP SixGap13Row5, normGapLP SixGap13Row6, normGapLP SixGap13Row7, normGapLP SixGap13Row8, normGapLP SixGap13Row9, normGapLP SixGap13Row10, normGapLP SixGap13Row11] =
    [normGapLP (compLP SixGap13CertRow0.1 SixGap13CertRow0.2), normGapLP (compLP SixGap13CertRow1.1 SixGap13CertRow1.2), normGapLP (compLP SixGap13CertRow2.1 SixGap13CertRow2.2), normGapLP (compLP SixGap13CertRow3.1 SixGap13CertRow3.2), normGapLP (compLP SixGap13CertRow4.1 SixGap13CertRow4.2), normGapLP (compLP SixGap13CertRow5.1 SixGap13CertRow5.2), normGapLP (compLP SixGap13CertRow6.1 SixGap13CertRow6.2), normGapLP (compLP SixGap13CertRow7.1 SixGap13CertRow7.2), normGapLP (compLP SixGap13CertRow8.1 SixGap13CertRow8.2), normGapLP (compLP SixGap13CertRow9.1 SixGap13CertRow9.2), normGapLP (compLP SixGap13CertRow10.1 SixGap13CertRow10.2), normGapLP (compLP SixGap13CertRow11.1 SixGap13CertRow11.2)]
  rw [SixGap13CompRow0, SixGap13CompRow1, SixGap13CompRow2, SixGap13CompRow3, SixGap13CompRow4, SixGap13CompRow5, SixGap13CompRow6, SixGap13CompRow7, SixGap13CompRow8, SixGap13CompRow9, SixGap13CompRow10, SixGap13CompRow11]
end Astra2.BenzenoidSix
end

section

namespace Astra2.BenzenoidSix
local instance BenzenoidSixDet13RootFactoredV1UPDec : DecidableEq UPoly := upDecEq
def SixDet13M (i k : Fin 11) : Entry :=
  match i.val, k.val with
  | 0, 0 => Entry.diag 2
  | 0, 1 => Entry.off (0, 0, 0, 0, 0, 0)
  | 0, 3 => Entry.off (0, 0, 0, 0, 0, 0)
  | 0, 4 => Entry.off (0, 0, 0, 0, 0, 0)
  | 1, 0 => Entry.off (0, 0, 0, 0, 0, 0)
  | 1, 1 => Entry.diag 2
  | 1, 2 => Entry.off (0, 0, 0, 0, 0, 0)
  | 1, 3 => Entry.off (0, 0, 0, 0, 0, 0)
  | 2, 1 => Entry.off (0, 0, 0, 0, 0, 0)
  | 2, 2 => Entry.diag 2
  | 2, 3 => Entry.off (0, 0, 0, 1, 0, 0)
  | 2, 5 => Entry.off (0, 0, 0, 1, 0, 0)
  | 3, 0 => Entry.off (0, 0, 0, 0, 0, 0)
  | 3, 1 => Entry.off (0, 0, 0, 0, 0, 0)
  | 3, 2 => Entry.off (0, 0, 0, -1, 0, 0)
  | 3, 3 => Entry.diag 3
  | 3, 4 => Entry.off (1, 0, 0, 0, 0, 0)
  | 3, 5 => Entry.off (0, 0, 0, 0, 0, 0)
  | 3, 6 => Entry.off (1, 0, 0, 0, 0, 0)
  | 4, 0 => Entry.off (0, 0, 0, 0, 0, 0)
  | 4, 3 => Entry.off (-1, 0, 0, 0, 0, 0)
  | 4, 4 => Entry.diag 3
  | 4, 6 => Entry.off (0, 0, 0, 0, 0, 0)
  | 4, 8 => Entry.off (0, 0, 0, 0, 0, 0)
  | 5, 2 => Entry.off (0, 0, 0, -1, 0, 0)
  | 5, 3 => Entry.off (0, 0, 0, 0, 0, 0)
  | 5, 5 => Entry.diag 2
  | 5, 6 => Entry.off (0, 0, 0, 0, 1, 0)
  | 5, 7 => Entry.off (0, 0, 0, 0, 1, 0)
  | 6, 3 => Entry.off (-1, 0, 0, 0, 0, 0)
  | 6, 4 => Entry.off (0, 0, 0, 0, 0, 0)
  | 6, 5 => Entry.off (0, 0, 0, 0, -1, 0)
  | 6, 6 => Entry.diag 3
  | 6, 7 => Entry.off (0, 0, 0, 0, 0, 0)
  | 6, 8 => Entry.off (0, 1, 0, 0, 0, 0)
  | 6, 10 => Entry.off (0, 1, 0, 0, 0, 0)
  | 7, 5 => Entry.off (0, 0, 0, 0, -1, 0)
  | 7, 6 => Entry.off (0, 0, 0, 0, 0, 0)
  | 7, 7 => Entry.diag 2
  | 7, 10 => Entry.off (0, 0, 0, 0, 0, 1)
  | 8, 4 => Entry.off (0, 0, 0, 0, 0, 0)
  | 8, 6 => Entry.off (0, -1, 0, 0, 0, 0)
  | 8, 8 => Entry.diag 3
  | 8, 9 => Entry.off (0, 0, 0, 0, 0, 0)
  | 8, 10 => Entry.off (0, 0, 0, 0, 0, 0)
  | 9, 8 => Entry.off (0, 0, 0, 0, 0, 0)
  | 9, 9 => Entry.diag 2
  | 9, 10 => Entry.off (0, 0, -1, 0, 0, 0)
  | 10, 6 => Entry.off (0, -1, 0, 0, 0, 0)
  | 10, 7 => Entry.off (0, 0, 0, 0, 0, -1)
  | 10, 8 => Entry.off (0, 0, 0, 0, 0, 0)
  | 10, 9 => Entry.off (0, 0, 1, 0, 0, 0)
  | 10, 10 => Entry.diag 3
  | _, _ => Entry.zero
def SixDet13UP : UPoly := SixGap13UP
def SixDet13S7_6_7_8_9Val : UPoly := [(1,[(-1,(0,1,0,0,0,0))]),(2,[(1,(0,0,0,0,0,1)),(-6,(0,1,0,0,0,0))]),(3,[(5,(0,0,0,0,0,1)),(-1,(0,1,-1,0,0,0)),(-11,(0,1,0,0,0,0))]),(4,[(5,(0,0,0,0,0,1)),(-2,(0,1,-1,0,0,0)),(-6,(0,1,0,0,0,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet13S7_6_7_8_9 : detFuel 4 SixDet13M [6, 7, 8, 9] 7 = SixDet13S7_6_7_8_9Val := by
  all_goals decide +kernel

def SixDet13S7_6_7_9_10Val : UPoly := [(1,[(-1,(0,1,0,0,0,0))]),(2,[(-6,(0,1,0,0,0,0))]),(3,[(-1,(0,0,0,0,0,1)),(-10,(0,1,0,0,0,0)),(-1,(0,1,1,0,0,0))]),(4,[(-2,(0,0,0,0,0,1)),(1,(0,0,1,0,0,1)),(-4,(0,1,0,0,0,0)),(-2,(0,1,1,0,0,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet13S7_6_7_9_10 : detFuel 4 SixDet13M [6, 7, 9, 10] 7 = SixDet13S7_6_7_9_10Val := by
  all_goals decide +kernel

def SixDet13S7_6_8_9_10Val : UPoly := [(1,[(1,(0,0,0,0,0,0))]),(2,[(8,(0,0,0,0,0,0)),(-1,(0,1,0,0,0,-1))]),(3,[(18,(0,0,0,0,0,0)),(-4,(0,1,0,0,0,-1))]),(4,[(1,(0,0,-1,0,0,0)),(10,(0,0,0,0,0,0)),(1,(0,0,1,0,0,0)),(-1,(0,1,-1,0,0,-1)),(-3,(0,1,0,0,0,-1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet13S7_6_8_9_10 : detFuel 4 SixDet13M [6, 8, 9, 10] 7 = SixDet13S7_6_8_9_10Val := by
  all_goals decide +kernel

def SixDet13S7_7_8_9_10Val : UPoly := [(0,[(1,(0,0,0,0,0,0))]),(1,[(10,(0,0,0,0,0,0))]),(2,[(33,(0,0,0,0,0,0))]),(3,[(1,(0,0,-1,0,0,0)),(41,(0,0,0,0,0,0)),(1,(0,0,1,0,0,0))]),(4,[(2,(0,0,-1,0,0,0)),(15,(0,0,0,0,0,0)),(2,(0,0,1,0,0,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet13S7_7_8_9_10 : detFuel 4 SixDet13M [7, 8, 9, 10] 7 = SixDet13S7_7_8_9_10Val := by
  all_goals decide +kernel

def SixDet13S6_2_3_6_9_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet13S6_2_3_6_9_10 : detFuel 5 SixDet13M [2, 3, 6, 9, 10] 6 = SixDet13S6_2_3_6_9_10Val := by
  all_goals decide +kernel

def SixDet13S6_2_3_7_9_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet13S6_2_3_7_9_10 : detFuel 5 SixDet13M [2, 3, 7, 9, 10] 6 = SixDet13S6_2_3_7_9_10Val := by
  all_goals decide +kernel

def SixDet13S6_2_4_6_9_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet13S6_2_4_6_9_10 : detFuel 5 SixDet13M [2, 4, 6, 9, 10] 6 = SixDet13S6_2_4_6_9_10Val := by
  all_goals decide +kernel

def SixDet13S6_2_4_7_9_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet13S6_2_4_7_9_10 : detFuel 5 SixDet13M [2, 4, 7, 9, 10] 6 = SixDet13S6_2_4_7_9_10Val := by
  all_goals decide +kernel

def SixDet13S6_2_5_6_9_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet13S6_2_5_6_9_10 : detFuel 5 SixDet13M [2, 5, 6, 9, 10] 6 = SixDet13S6_2_5_6_9_10Val := by
  all_goals decide +kernel

def SixDet13S6_2_5_7_9_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet13S6_2_5_7_9_10 : detFuel 5 SixDet13M [2, 5, 7, 9, 10] 6 = SixDet13S6_2_5_7_9_10Val := by
  all_goals decide +kernel

def SixDet13S6_2_5_8_9_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet13S6_2_5_8_9_10 : detFuel 5 SixDet13M [2, 5, 8, 9, 10] 6 = SixDet13S6_2_5_8_9_10Val := by
  all_goals decide +kernel

def SixDet13S6_2_6_7_9_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet13S6_2_6_7_9_10 : detFuel 5 SixDet13M [2, 6, 7, 9, 10] 6 = SixDet13S6_2_6_7_9_10Val := by
  all_goals decide +kernel

def SixDet13S6_2_6_8_9_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet13S6_2_6_8_9_10 : detFuel 5 SixDet13M [2, 6, 8, 9, 10] 6 = SixDet13S6_2_6_8_9_10Val := by
  all_goals decide +kernel

def SixDet13S6_2_7_8_9_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet13S6_2_7_8_9_10 : detFuel 5 SixDet13M [2, 7, 8, 9, 10] 6 = SixDet13S6_2_7_8_9_10Val := by
  all_goals decide +kernel

def SixDet13S6_3_4_5_9_10Val : UPoly := [(3,[(-1,(1,0,0,0,1,0))]),(4,[(-5,(1,0,0,0,1,0))]),(5,[(-5,(1,0,0,0,1,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet13S6_3_4_5_9_10 : detFuel 5 SixDet13M [3, 4, 5, 9, 10] 6 = SixDet13S6_3_4_5_9_10Val := by
  all_goals decide +kernel

def SixDet13S6_3_4_6_9_10Val : UPoly := [(3,[(-1,(1,0,0,0,0,0))]),(4,[(-5,(1,0,0,0,0,0)),(1,(1,1,0,0,0,-1))]),(5,[(-5,(1,0,0,0,0,0)),(2,(1,1,0,0,0,-1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet13S6_3_4_6_9_10 : detFuel 5 SixDet13M [3, 4, 6, 9, 10] 6 = SixDet13S6_3_4_6_9_10Val := by
  all_goals decide +kernel

def SixDet13S6_3_4_7_9_10Val : UPoly := [(2,[(-1,(1,0,0,0,0,0))]),(3,[(-7,(1,0,0,0,0,0))]),(4,[(-14,(1,0,0,0,0,0))]),(5,[(-8,(1,0,0,0,0,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet13S6_3_4_7_9_10 : detFuel 5 SixDet13M [3, 4, 7, 9, 10] 6 = SixDet13S6_3_4_7_9_10Val := by
  all_goals decide +kernel

def SixDet13S6_3_5_6_9_10Val : UPoly := [(3,[(1,(1,1,0,0,1,0))]),(4,[(4,(1,1,0,0,1,0))]),(5,[(3,(1,1,0,0,1,0)),(1,(1,1,1,0,1,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet13S6_3_5_6_9_10 : detFuel 5 SixDet13M [3, 5, 6, 9, 10] 6 = SixDet13S6_3_5_6_9_10Val := by
  all_goals decide +kernel

def SixDet13S6_3_5_7_9_10Val : UPoly := [(4,[(-1,(1,0,0,0,1,1))]),(5,[(-2,(1,0,0,0,1,1)),(1,(1,0,1,0,1,1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet13S6_3_5_7_9_10 : detFuel 5 SixDet13M [3, 5, 7, 9, 10] 6 = SixDet13S6_3_5_7_9_10Val := by
  all_goals decide +kernel

def SixDet13S6_3_5_8_9_10Val : UPoly := [(2,[(1,(1,0,0,0,1,0))]),(3,[(8,(1,0,0,0,1,0))]),(4,[(18,(1,0,0,0,1,0))]),(5,[(1,(1,0,-1,0,1,0)),(10,(1,0,0,0,1,0)),(1,(1,0,1,0,1,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet13S6_3_5_8_9_10 : detFuel 5 SixDet13M [3, 5, 8, 9, 10] 6 = SixDet13S6_3_5_8_9_10Val := by
  all_goals decide +kernel

def SixDet13S6_3_6_7_9_10Val : UPoly := [(2,[(-1,(1,1,0,0,0,0))]),(3,[(-6,(1,1,0,0,0,0))]),(4,[(-1,(1,0,0,0,0,1)),(-10,(1,1,0,0,0,0)),(-1,(1,1,1,0,0,0))]),(5,[(-2,(1,0,0,0,0,1)),(1,(1,0,1,0,0,1)),(-4,(1,1,0,0,0,0)),(-2,(1,1,1,0,0,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet13S6_3_6_7_9_10 : detFuel 5 SixDet13M [3, 6, 7, 9, 10] 6 = SixDet13S6_3_6_7_9_10Val := by
  all_goals decide +kernel

def SixDet13S6_3_6_8_9_10Val : UPoly := [(2,[(1,(1,0,0,0,0,0))]),(3,[(8,(1,0,0,0,0,0)),(-1,(1,1,0,0,0,-1))]),(4,[(18,(1,0,0,0,0,0)),(-4,(1,1,0,0,0,-1))]),(5,[(1,(1,0,-1,0,0,0)),(10,(1,0,0,0,0,0)),(1,(1,0,1,0,0,0)),(-1,(1,1,-1,0,0,-1)),(-3,(1,1,0,0,0,-1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet13S6_3_6_8_9_10 : detFuel 5 SixDet13M [3, 6, 8, 9, 10] 6 = SixDet13S6_3_6_8_9_10Val := by
  all_goals decide +kernel

def SixDet13S6_3_7_8_9_10Val : UPoly := [(1,[(1,(1,0,0,0,0,0))]),(2,[(10,(1,0,0,0,0,0))]),(3,[(33,(1,0,0,0,0,0))]),(4,[(1,(1,0,-1,0,0,0)),(41,(1,0,0,0,0,0)),(1,(1,0,1,0,0,0))]),(5,[(2,(1,0,-1,0,0,0)),(15,(1,0,0,0,0,0)),(2,(1,0,1,0,0,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet13S6_3_7_8_9_10 : detFuel 5 SixDet13M [3, 7, 8, 9, 10] 6 = SixDet13S6_3_7_8_9_10Val := by
  all_goals decide +kernel

def SixDet13S6_4_5_6_9_10Val : UPoly := [(2,[(-1,(0,0,0,0,1,0))]),(3,[(-7,(0,0,0,0,1,0)),(1,(0,1,0,0,1,0))]),(4,[(-14,(0,0,0,0,1,0)),(-1,(0,1,0,0,1,-1)),(4,(0,1,0,0,1,0))]),(5,[(-8,(0,0,0,0,1,0)),(-2,(0,1,0,0,1,-1)),(3,(0,1,0,0,1,0)),(1,(0,1,1,0,1,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet13S6_4_5_6_9_10 : detFuel 5 SixDet13M [4, 5, 6, 9, 10] 6 = SixDet13S6_4_5_6_9_10Val := by
  all_goals decide +kernel

def SixDet13S6_4_5_7_9_10Val : UPoly := [(2,[(1,(0,0,0,0,1,0))]),(3,[(6,(0,0,0,0,1,0))]),(4,[(1,(0,-1,0,0,1,1)),(9,(0,0,0,0,1,0)),(-1,(0,0,0,0,1,1))]),(5,[(2,(0,-1,0,0,1,1)),(3,(0,0,0,0,1,0)),(-2,(0,0,0,0,1,1)),(1,(0,0,1,0,1,1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet13S6_4_5_7_9_10 : detFuel 5 SixDet13M [4, 5, 7, 9, 10] 6 = SixDet13S6_4_5_7_9_10Val := by
  all_goals decide +kernel

def SixDet13S6_4_5_8_9_10Val : UPoly := [(2,[(1,(0,0,0,0,1,0))]),(3,[(-1,(0,-1,0,0,1,0)),(8,(0,0,0,0,1,0))]),(4,[(-4,(0,-1,0,0,1,0)),(-1,(0,0,0,0,1,-1)),(18,(0,0,0,0,1,0))]),(5,[(-1,(0,-1,-1,0,1,0)),(-3,(0,-1,0,0,1,0)),(1,(0,0,-1,0,1,-1)),(1,(0,0,-1,0,1,0)),(-2,(0,0,0,0,1,-1)),(10,(0,0,0,0,1,0)),(1,(0,0,1,0,1,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet13S6_4_5_8_9_10 : detFuel 5 SixDet13M [4, 5, 8, 9, 10] 6 = SixDet13S6_4_5_8_9_10Val := by
  all_goals decide +kernel

def SixDet13S6_4_6_7_9_10Val : UPoly := [(1,[(1,(0,0,0,0,0,0))]),(2,[(10,(0,0,0,0,0,0)),(-1,(0,1,0,0,0,0))]),(3,[(33,(0,0,0,0,0,0)),(-6,(0,1,0,0,0,0))]),(4,[(1,(0,-1,0,0,0,1)),(41,(0,0,0,0,0,0)),(-1,(0,0,0,0,0,1)),(1,(0,1,0,0,0,-1)),(-10,(0,1,0,0,0,0)),(-1,(0,1,1,0,0,0))]),(5,[(2,(0,-1,0,0,0,1)),(15,(0,0,0,0,0,0)),(-2,(0,0,0,0,0,1)),(1,(0,0,1,0,0,1)),(2,(0,1,0,0,0,-1)),(-4,(0,1,0,0,0,0)),(-2,(0,1,1,0,0,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet13S6_4_6_7_9_10 : detFuel 5 SixDet13M [4, 6, 7, 9, 10] 6 = SixDet13S6_4_6_7_9_10Val := by
  all_goals decide +kernel

def SixDet13S6_4_6_8_9_10Val : UPoly := [(2,[(1,(0,0,0,0,0,0))]),(3,[(-1,(0,-1,0,0,0,0)),(-1,(0,0,0,0,0,-1)),(8,(0,0,0,0,0,0)),(-1,(0,1,0,0,0,-1))]),(4,[(-4,(0,-1,0,0,0,0)),(1,(0,0,-1,0,0,-1)),(-4,(0,0,0,0,0,-1)),(18,(0,0,0,0,0,0)),(-4,(0,1,0,0,0,-1))]),(5,[(-1,(0,-1,-1,0,0,0)),(-3,(0,-1,0,0,0,0)),(3,(0,0,-1,0,0,-1)),(1,(0,0,-1,0,0,0)),(-4,(0,0,0,0,0,-1)),(10,(0,0,0,0,0,0)),(1,(0,0,1,0,0,0)),(-1,(0,1,-1,0,0,-1)),(-3,(0,1,0,0,0,-1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet13S6_4_6_8_9_10 : detFuel 5 SixDet13M [4, 6, 8, 9, 10] 6 = SixDet13S6_4_6_8_9_10Val := by
  all_goals decide +kernel

def SixDet13S6_4_7_8_9_10Val : UPoly := [(1,[(1,(0,0,0,0,0,0))]),(2,[(-1,(0,-1,0,0,0,0)),(10,(0,0,0,0,0,0))]),(3,[(-6,(0,-1,0,0,0,0)),(33,(0,0,0,0,0,0))]),(4,[(-1,(0,-1,-1,0,0,0)),(-10,(0,-1,0,0,0,0)),(1,(0,0,-1,0,0,0)),(-1,(0,0,0,0,0,-1)),(41,(0,0,0,0,0,0)),(1,(0,0,1,0,0,0))]),(5,[(-2,(0,-1,-1,0,0,0)),(-4,(0,-1,0,0,0,0)),(1,(0,0,-1,0,0,-1)),(2,(0,0,-1,0,0,0)),(-2,(0,0,0,0,0,-1)),(15,(0,0,0,0,0,0)),(2,(0,0,1,0,0,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet13S6_4_7_8_9_10 : detFuel 5 SixDet13M [4, 7, 8, 9, 10] 6 = SixDet13S6_4_7_8_9_10Val := by
  all_goals decide +kernel

def SixDet13S6_5_6_7_9_10Val : UPoly := [(2,[(-1,(0,1,0,0,1,0))]),(3,[(1,(0,0,0,0,1,1)),(-5,(0,1,0,0,1,0))]),(4,[(3,(0,0,0,0,1,1)),(-1,(0,0,1,0,1,1)),(-6,(0,1,0,0,1,0)),(-1,(0,1,1,0,1,0))]),(5,[(2,(0,0,0,0,1,1)),(-2,(0,0,1,0,1,1)),(-1,(0,1,0,0,1,0)),(-1,(0,1,1,0,1,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet13S6_5_6_7_9_10 : detFuel 5 SixDet13M [5, 6, 7, 9, 10] 6 = SixDet13S6_5_6_7_9_10Val := by
  all_goals decide +kernel

def SixDet13S6_5_6_8_9_10Val : UPoly := [(1,[(-1,(0,0,0,0,1,0))]),(2,[(-10,(0,0,0,0,1,0))]),(3,[(-32,(0,0,0,0,1,0)),(-1,(0,1,0,0,1,-1))]),(4,[(-1,(0,0,-1,0,1,0)),(-38,(0,0,0,0,1,0)),(-1,(0,0,1,0,1,0)),(-4,(0,1,0,0,1,-1))]),(5,[(-1,(0,0,-1,0,1,0)),(-14,(0,0,0,0,1,0)),(-1,(0,0,1,0,1,0)),(-1,(0,1,-1,0,1,-1)),(-3,(0,1,0,0,1,-1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet13S6_5_6_8_9_10 : detFuel 5 SixDet13M [5, 6, 8, 9, 10] 6 = SixDet13S6_5_6_8_9_10Val := by
  all_goals decide +kernel

def SixDet13S6_5_7_8_9_10Val : UPoly := [(1,[(1,(0,0,0,0,1,0))]),(2,[(9,(0,0,0,0,1,0))]),(3,[(1,(0,-1,0,0,1,1)),(25,(0,0,0,0,1,0))]),(4,[(4,(0,-1,0,0,1,1)),(1,(0,0,-1,0,1,0)),(23,(0,0,0,0,1,0)),(1,(0,0,1,0,1,0))]),(5,[(3,(0,-1,0,0,1,1)),(1,(0,-1,1,0,1,1)),(1,(0,0,-1,0,1,0)),(5,(0,0,0,0,1,0)),(1,(0,0,1,0,1,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet13S6_5_7_8_9_10 : detFuel 5 SixDet13M [5, 7, 8, 9, 10] 6 = SixDet13S6_5_7_8_9_10Val := by
  all_goals decide +kernel

def SixDet13S6_6_7_8_9_10Val : UPoly := [(0,[(1,(0,0,0,0,0,0))]),(1,[(13,(0,0,0,0,0,0))]),(2,[(60,(0,0,0,0,0,0))]),(3,[(1,(0,-1,0,0,0,1)),(1,(0,0,-1,0,0,0)),(120,(0,0,0,0,0,0)),(1,(0,0,1,0,0,0)),(1,(0,1,0,0,0,-1))]),(4,[(4,(0,-1,0,0,0,1)),(4,(0,0,-1,0,0,0)),(99,(0,0,0,0,0,0)),(4,(0,0,1,0,0,0)),(4,(0,1,0,0,0,-1))]),(5,[(3,(0,-1,0,0,0,1)),(1,(0,-1,1,0,0,1)),(3,(0,0,-1,0,0,0)),(25,(0,0,0,0,0,0)),(3,(0,0,1,0,0,0)),(1,(0,1,-1,0,0,-1)),(3,(0,1,0,0,0,-1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet13S6_6_7_8_9_10 : detFuel 5 SixDet13M [6, 7, 8, 9, 10] 6 = SixDet13S6_6_7_8_9_10Val := by
  change addUP (mulEntry (Entry.diag 3) (detFuel 4 SixDet13M [7, 8, 9, 10] 7)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 4 SixDet13M [6, 8, 9, 10] 7))) (addUP (mulEntry (Entry.off (0, -1, 0, 0, 0, 0)) (detFuel 4 SixDet13M [6, 7, 9, 10] 7)) (addUP (mulEntry (Entry.off (0, -1, 0, 0, 0, 0)) (detFuel 4 SixDet13M [6, 7, 8, 9] 7)) ([])))) = SixDet13S6_6_7_8_9_10Val
  rw [SixDet13S7_7_8_9_10, SixDet13S7_6_8_9_10, SixDet13S7_6_7_9_10, SixDet13S7_6_7_8_9]
  all_goals decide +kernel

def SixDet13S5_0_2_3_7_9_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet13S5_0_2_3_7_9_10 : detFuel 6 SixDet13M [0, 2, 3, 7, 9, 10] 5 = SixDet13S5_0_2_3_7_9_10Val := by
  all_goals decide +kernel

def SixDet13S5_0_2_4_7_9_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet13S5_0_2_4_7_9_10 : detFuel 6 SixDet13M [0, 2, 4, 7, 9, 10] 5 = SixDet13S5_0_2_4_7_9_10Val := by
  all_goals decide +kernel

def SixDet13S5_0_2_5_7_9_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet13S5_0_2_5_7_9_10 : detFuel 6 SixDet13M [0, 2, 5, 7, 9, 10] 5 = SixDet13S5_0_2_5_7_9_10Val := by
  all_goals decide +kernel

def SixDet13S5_0_2_6_7_9_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet13S5_0_2_6_7_9_10 : detFuel 6 SixDet13M [0, 2, 6, 7, 9, 10] 5 = SixDet13S5_0_2_6_7_9_10Val := by
  all_goals decide +kernel

def SixDet13S5_0_2_7_8_9_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet13S5_0_2_7_8_9_10 : detFuel 6 SixDet13M [0, 2, 7, 8, 9, 10] 5 = SixDet13S5_0_2_7_8_9_10Val := by
  all_goals decide +kernel

def SixDet13S5_0_3_4_7_9_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet13S5_0_3_4_7_9_10 : detFuel 6 SixDet13M [0, 3, 4, 7, 9, 10] 5 = SixDet13S5_0_3_4_7_9_10Val := by
  all_goals decide +kernel

def SixDet13S5_0_3_5_7_9_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet13S5_0_3_5_7_9_10 : detFuel 6 SixDet13M [0, 3, 5, 7, 9, 10] 5 = SixDet13S5_0_3_5_7_9_10Val := by
  all_goals decide +kernel

def SixDet13S5_0_3_6_7_9_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet13S5_0_3_6_7_9_10 : detFuel 6 SixDet13M [0, 3, 6, 7, 9, 10] 5 = SixDet13S5_0_3_6_7_9_10Val := by
  all_goals decide +kernel

def SixDet13S5_0_3_7_8_9_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet13S5_0_3_7_8_9_10 : detFuel 6 SixDet13M [0, 3, 7, 8, 9, 10] 5 = SixDet13S5_0_3_7_8_9_10Val := by
  all_goals decide +kernel

def SixDet13S5_0_4_5_7_9_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet13S5_0_4_5_7_9_10 : detFuel 6 SixDet13M [0, 4, 5, 7, 9, 10] 5 = SixDet13S5_0_4_5_7_9_10Val := by
  all_goals decide +kernel

def SixDet13S5_0_4_6_7_9_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet13S5_0_4_6_7_9_10 : detFuel 6 SixDet13M [0, 4, 6, 7, 9, 10] 5 = SixDet13S5_0_4_6_7_9_10Val := by
  all_goals decide +kernel

def SixDet13S5_0_4_7_8_9_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet13S5_0_4_7_8_9_10 : detFuel 6 SixDet13M [0, 4, 7, 8, 9, 10] 5 = SixDet13S5_0_4_7_8_9_10Val := by
  all_goals decide +kernel

def SixDet13S5_0_5_6_7_9_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet13S5_0_5_6_7_9_10 : detFuel 6 SixDet13M [0, 5, 6, 7, 9, 10] 5 = SixDet13S5_0_5_6_7_9_10Val := by
  all_goals decide +kernel

def SixDet13S5_0_5_7_8_9_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet13S5_0_5_7_8_9_10 : detFuel 6 SixDet13M [0, 5, 7, 8, 9, 10] 5 = SixDet13S5_0_5_7_8_9_10Val := by
  all_goals decide +kernel

def SixDet13S5_0_6_7_8_9_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet13S5_0_6_7_8_9_10 : detFuel 6 SixDet13M [0, 6, 7, 8, 9, 10] 5 = SixDet13S5_0_6_7_8_9_10Val := by
  all_goals decide +kernel

def SixDet13S5_1_3_5_7_9_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet13S5_1_3_5_7_9_10 : detFuel 6 SixDet13M [1, 3, 5, 7, 9, 10] 5 = SixDet13S5_1_3_5_7_9_10Val := by
  all_goals decide +kernel

def SixDet13S5_1_3_6_7_9_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet13S5_1_3_6_7_9_10 : detFuel 6 SixDet13M [1, 3, 6, 7, 9, 10] 5 = SixDet13S5_1_3_6_7_9_10Val := by
  all_goals decide +kernel

def SixDet13S5_1_3_7_8_9_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet13S5_1_3_7_8_9_10 : detFuel 6 SixDet13M [1, 3, 7, 8, 9, 10] 5 = SixDet13S5_1_3_7_8_9_10Val := by
  all_goals decide +kernel

def SixDet13S5_1_4_6_7_9_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet13S5_1_4_6_7_9_10 : detFuel 6 SixDet13M [1, 4, 6, 7, 9, 10] 5 = SixDet13S5_1_4_6_7_9_10Val := by
  all_goals decide +kernel

def SixDet13S5_1_4_7_8_9_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet13S5_1_4_7_8_9_10 : detFuel 6 SixDet13M [1, 4, 7, 8, 9, 10] 5 = SixDet13S5_1_4_7_8_9_10Val := by
  all_goals decide +kernel

def SixDet13S5_1_5_6_7_9_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet13S5_1_5_6_7_9_10 : detFuel 6 SixDet13M [1, 5, 6, 7, 9, 10] 5 = SixDet13S5_1_5_6_7_9_10Val := by
  all_goals decide +kernel

def SixDet13S5_1_5_7_8_9_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet13S5_1_5_7_8_9_10 : detFuel 6 SixDet13M [1, 5, 7, 8, 9, 10] 5 = SixDet13S5_1_5_7_8_9_10Val := by
  all_goals decide +kernel

def SixDet13S5_1_6_7_8_9_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet13S5_1_6_7_8_9_10 : detFuel 6 SixDet13M [1, 6, 7, 8, 9, 10] 5 = SixDet13S5_1_6_7_8_9_10Val := by
  all_goals decide +kernel

def SixDet13S5_2_3_4_7_9_10Val : UPoly := [(3,[(-1,(1,0,0,1,0,0))]),(4,[(-7,(1,0,0,1,0,0))]),(5,[(-14,(1,0,0,1,0,0))]),(6,[(-8,(1,0,0,1,0,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet13S5_2_3_4_7_9_10 : detFuel 6 SixDet13M [2, 3, 4, 7, 9, 10] 5 = SixDet13S5_2_3_4_7_9_10Val := by
  all_goals decide +kernel

def SixDet13S5_2_3_5_7_9_10Val : UPoly := [(5,[(-1,(1,0,0,1,1,1))]),(6,[(-2,(1,0,0,1,1,1)),(1,(1,0,1,1,1,1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet13S5_2_3_5_7_9_10 : detFuel 6 SixDet13M [2, 3, 5, 7, 9, 10] 5 = SixDet13S5_2_3_5_7_9_10Val := by
  all_goals decide +kernel

def SixDet13S5_2_3_6_7_9_10Val : UPoly := [(3,[(-1,(1,1,0,1,0,0))]),(4,[(-6,(1,1,0,1,0,0))]),(5,[(-1,(1,0,0,1,0,1)),(-10,(1,1,0,1,0,0)),(-1,(1,1,1,1,0,0))]),(6,[(-2,(1,0,0,1,0,1)),(1,(1,0,1,1,0,1)),(-4,(1,1,0,1,0,0)),(-2,(1,1,1,1,0,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet13S5_2_3_6_7_9_10 : detFuel 6 SixDet13M [2, 3, 6, 7, 9, 10] 5 = SixDet13S5_2_3_6_7_9_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 1, 0, 0)) (detFuel 5 SixDet13M [3, 6, 7, 9, 10] 6)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 5 SixDet13M [2, 6, 7, 9, 10] 6))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, -1, 0)) (detFuel 5 SixDet13M [2, 3, 7, 9, 10] 6)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, -1, 0)) (detFuel 5 SixDet13M [2, 3, 6, 9, 10] 6))) ([])))) = SixDet13S5_2_3_6_7_9_10Val
  rw [SixDet13S6_3_6_7_9_10, SixDet13S6_2_6_7_9_10, SixDet13S6_2_3_7_9_10, SixDet13S6_2_3_6_9_10]
  all_goals decide +kernel

def SixDet13S5_2_3_7_8_9_10Val : UPoly := [(2,[(1,(1,0,0,1,0,0))]),(3,[(10,(1,0,0,1,0,0))]),(4,[(33,(1,0,0,1,0,0))]),(5,[(1,(1,0,-1,1,0,0)),(41,(1,0,0,1,0,0)),(1,(1,0,1,1,0,0))]),(6,[(2,(1,0,-1,1,0,0)),(15,(1,0,0,1,0,0)),(2,(1,0,1,1,0,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet13S5_2_3_7_8_9_10 : detFuel 6 SixDet13M [2, 3, 7, 8, 9, 10] 5 = SixDet13S5_2_3_7_8_9_10Val := by
  all_goals decide +kernel

def SixDet13S5_2_4_5_7_9_10Val : UPoly := [(3,[(1,(0,0,0,1,1,0))]),(4,[(6,(0,0,0,1,1,0))]),(5,[(1,(0,-1,0,1,1,1)),(9,(0,0,0,1,1,0)),(-1,(0,0,0,1,1,1))]),(6,[(2,(0,-1,0,1,1,1)),(3,(0,0,0,1,1,0)),(-2,(0,0,0,1,1,1)),(1,(0,0,1,1,1,1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet13S5_2_4_5_7_9_10 : detFuel 6 SixDet13M [2, 4, 5, 7, 9, 10] 5 = SixDet13S5_2_4_5_7_9_10Val := by
  all_goals decide +kernel

def SixDet13S5_2_4_6_7_9_10Val : UPoly := [(2,[(1,(0,0,0,1,0,0))]),(3,[(10,(0,0,0,1,0,0)),(-1,(0,1,0,1,0,0))]),(4,[(33,(0,0,0,1,0,0)),(-6,(0,1,0,1,0,0))]),(5,[(1,(0,-1,0,1,0,1)),(41,(0,0,0,1,0,0)),(-1,(0,0,0,1,0,1)),(1,(0,1,0,1,0,-1)),(-10,(0,1,0,1,0,0)),(-1,(0,1,1,1,0,0))]),(6,[(2,(0,-1,0,1,0,1)),(15,(0,0,0,1,0,0)),(-2,(0,0,0,1,0,1)),(1,(0,0,1,1,0,1)),(2,(0,1,0,1,0,-1)),(-4,(0,1,0,1,0,0)),(-2,(0,1,1,1,0,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet13S5_2_4_6_7_9_10 : detFuel 6 SixDet13M [2, 4, 6, 7, 9, 10] 5 = SixDet13S5_2_4_6_7_9_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 1, 0, 0)) (detFuel 5 SixDet13M [4, 6, 7, 9, 10] 6)) (addUP (mulEntry (Entry.off (0, 0, 0, 0, -1, 0)) (detFuel 5 SixDet13M [2, 4, 7, 9, 10] 6)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, -1, 0)) (detFuel 5 SixDet13M [2, 4, 6, 9, 10] 6))) ([]))) = SixDet13S5_2_4_6_7_9_10Val
  rw [SixDet13S6_4_6_7_9_10, SixDet13S6_2_4_7_9_10, SixDet13S6_2_4_6_9_10]
  all_goals decide +kernel

def SixDet13S5_2_4_7_8_9_10Val : UPoly := [(2,[(1,(0,0,0,1,0,0))]),(3,[(-1,(0,-1,0,1,0,0)),(10,(0,0,0,1,0,0))]),(4,[(-6,(0,-1,0,1,0,0)),(33,(0,0,0,1,0,0))]),(5,[(-1,(0,-1,-1,1,0,0)),(-10,(0,-1,0,1,0,0)),(1,(0,0,-1,1,0,0)),(-1,(0,0,0,1,0,-1)),(41,(0,0,0,1,0,0)),(1,(0,0,1,1,0,0))]),(6,[(-2,(0,-1,-1,1,0,0)),(-4,(0,-1,0,1,0,0)),(1,(0,0,-1,1,0,-1)),(2,(0,0,-1,1,0,0)),(-2,(0,0,0,1,0,-1)),(15,(0,0,0,1,0,0)),(2,(0,0,1,1,0,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet13S5_2_4_7_8_9_10 : detFuel 6 SixDet13M [2, 4, 7, 8, 9, 10] 5 = SixDet13S5_2_4_7_8_9_10Val := by
  all_goals decide +kernel

def SixDet13S5_2_5_6_7_9_10Val : UPoly := [(3,[(-1,(0,1,0,1,1,0))]),(4,[(1,(0,0,0,1,1,1)),(-5,(0,1,0,1,1,0))]),(5,[(3,(0,0,0,1,1,1)),(-1,(0,0,1,1,1,1)),(-6,(0,1,0,1,1,0)),(-1,(0,1,1,1,1,0))]),(6,[(2,(0,0,0,1,1,1)),(-2,(0,0,1,1,1,1)),(-1,(0,1,0,1,1,0)),(-1,(0,1,1,1,1,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet13S5_2_5_6_7_9_10 : detFuel 6 SixDet13M [2, 5, 6, 7, 9, 10] 5 = SixDet13S5_2_5_6_7_9_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 1, 0, 0)) (detFuel 5 SixDet13M [5, 6, 7, 9, 10] 6)) (addUP (negUP (mulEntry (Entry.diag 2) (detFuel 5 SixDet13M [2, 6, 7, 9, 10] 6))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, -1, 0)) (detFuel 5 SixDet13M [2, 5, 7, 9, 10] 6)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, -1, 0)) (detFuel 5 SixDet13M [2, 5, 6, 9, 10] 6))) ([])))) = SixDet13S5_2_5_6_7_9_10Val
  rw [SixDet13S6_5_6_7_9_10, SixDet13S6_2_6_7_9_10, SixDet13S6_2_5_7_9_10, SixDet13S6_2_5_6_9_10]
  all_goals decide +kernel

def SixDet13S5_2_5_7_8_9_10Val : UPoly := [(2,[(1,(0,0,0,1,1,0))]),(3,[(9,(0,0,0,1,1,0))]),(4,[(1,(0,-1,0,1,1,1)),(25,(0,0,0,1,1,0))]),(5,[(4,(0,-1,0,1,1,1)),(1,(0,0,-1,1,1,0)),(23,(0,0,0,1,1,0)),(1,(0,0,1,1,1,0))]),(6,[(3,(0,-1,0,1,1,1)),(1,(0,-1,1,1,1,1)),(1,(0,0,-1,1,1,0)),(5,(0,0,0,1,1,0)),(1,(0,0,1,1,1,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet13S5_2_5_7_8_9_10 : detFuel 6 SixDet13M [2, 5, 7, 8, 9, 10] 5 = SixDet13S5_2_5_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 1, 0, 0)) (detFuel 5 SixDet13M [5, 7, 8, 9, 10] 6)) (addUP (negUP (mulEntry (Entry.diag 2) (detFuel 5 SixDet13M [2, 7, 8, 9, 10] 6))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, -1, 0)) (detFuel 5 SixDet13M [2, 5, 8, 9, 10] 6)) ([]))) = SixDet13S5_2_5_7_8_9_10Val
  rw [SixDet13S6_5_7_8_9_10, SixDet13S6_2_7_8_9_10, SixDet13S6_2_5_8_9_10]
  all_goals decide +kernel

def SixDet13S5_2_6_7_8_9_10Val : UPoly := [(1,[(1,(0,0,0,1,0,0))]),(2,[(13,(0,0,0,1,0,0))]),(3,[(60,(0,0,0,1,0,0))]),(4,[(1,(0,-1,0,1,0,1)),(1,(0,0,-1,1,0,0)),(120,(0,0,0,1,0,0)),(1,(0,0,1,1,0,0)),(1,(0,1,0,1,0,-1))]),(5,[(4,(0,-1,0,1,0,1)),(4,(0,0,-1,1,0,0)),(99,(0,0,0,1,0,0)),(4,(0,0,1,1,0,0)),(4,(0,1,0,1,0,-1))]),(6,[(3,(0,-1,0,1,0,1)),(1,(0,-1,1,1,0,1)),(3,(0,0,-1,1,0,0)),(25,(0,0,0,1,0,0)),(3,(0,0,1,1,0,0)),(1,(0,1,-1,1,0,-1)),(3,(0,1,0,1,0,-1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet13S5_2_6_7_8_9_10 : detFuel 6 SixDet13M [2, 6, 7, 8, 9, 10] 5 = SixDet13S5_2_6_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 1, 0, 0)) (detFuel 5 SixDet13M [6, 7, 8, 9, 10] 6)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, -1, 0)) (detFuel 5 SixDet13M [2, 7, 8, 9, 10] 6))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, -1, 0)) (detFuel 5 SixDet13M [2, 6, 8, 9, 10] 6)) ([]))) = SixDet13S5_2_6_7_8_9_10Val
  rw [SixDet13S6_6_7_8_9_10, SixDet13S6_2_7_8_9_10, SixDet13S6_2_6_8_9_10]
  all_goals decide +kernel

def SixDet13S5_3_4_5_7_9_10Val : UPoly := [(2,[(-1,(1,0,0,0,0,0))]),(3,[(1,(0,0,0,0,1,0)),(-9,(1,0,0,0,0,0))]),(4,[(6,(0,0,0,0,1,0)),(-27,(1,0,0,0,0,0))]),(5,[(1,(0,-1,0,0,1,1)),(9,(0,0,0,0,1,0)),(-1,(0,0,0,0,1,1)),(-31,(1,0,0,0,0,0))]),(6,[(2,(0,-1,0,0,1,1)),(3,(0,0,0,0,1,0)),(-2,(0,0,0,0,1,1)),(1,(0,0,1,0,1,1)),(-11,(1,0,0,0,0,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet13S5_3_4_5_7_9_10 : detFuel 6 SixDet13M [3, 4, 5, 7, 9, 10] 5 = SixDet13S5_3_4_5_7_9_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 5 SixDet13M [4, 5, 7, 9, 10] 6)) (addUP (mulEntry (Entry.diag 2) (detFuel 5 SixDet13M [3, 4, 7, 9, 10] 6)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, -1, 0)) (detFuel 5 SixDet13M [3, 4, 5, 9, 10] 6))) ([]))) = SixDet13S5_3_4_5_7_9_10Val
  rw [SixDet13S6_4_5_7_9_10, SixDet13S6_3_4_7_9_10, SixDet13S6_3_4_5_9_10]
  all_goals decide +kernel

def SixDet13S5_3_4_6_7_9_10Val : UPoly := [(2,[(1,(0,0,0,0,0,0))]),(3,[(10,(0,0,0,0,0,0)),(-1,(0,1,0,0,0,0)),(-1,(1,0,0,0,-1,0))]),(4,[(33,(0,0,0,0,0,0)),(-6,(0,1,0,0,0,0)),(-6,(1,0,0,0,-1,0))]),(5,[(1,(0,-1,0,0,0,1)),(41,(0,0,0,0,0,0)),(-1,(0,0,0,0,0,1)),(1,(0,1,0,0,0,-1)),(-10,(0,1,0,0,0,0)),(-1,(0,1,1,0,0,0)),(-9,(1,0,0,0,-1,0)),(-1,(1,1,0,0,-1,-1))]),(6,[(2,(0,-1,0,0,0,1)),(15,(0,0,0,0,0,0)),(-2,(0,0,0,0,0,1)),(1,(0,0,1,0,0,1)),(2,(0,1,0,0,0,-1)),(-4,(0,1,0,0,0,0)),(-2,(0,1,1,0,0,0)),(-3,(1,0,0,0,-1,0)),(-2,(1,1,0,0,-1,-1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet13S5_3_4_6_7_9_10 : detFuel 6 SixDet13M [3, 4, 6, 7, 9, 10] 5 = SixDet13S5_3_4_6_7_9_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 5 SixDet13M [4, 6, 7, 9, 10] 6)) (addUP (mulEntry (Entry.off (0, 0, 0, 0, -1, 0)) (detFuel 5 SixDet13M [3, 4, 7, 9, 10] 6)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, -1, 0)) (detFuel 5 SixDet13M [3, 4, 6, 9, 10] 6))) ([]))) = SixDet13S5_3_4_6_7_9_10Val
  rw [SixDet13S6_4_6_7_9_10, SixDet13S6_3_4_7_9_10, SixDet13S6_3_4_6_9_10]
  all_goals decide +kernel

def SixDet13S5_3_4_7_8_9_10Val : UPoly := [(2,[(1,(0,0,0,0,0,0))]),(3,[(-1,(0,-1,0,0,0,0)),(10,(0,0,0,0,0,0))]),(4,[(-6,(0,-1,0,0,0,0)),(33,(0,0,0,0,0,0))]),(5,[(-1,(0,-1,-1,0,0,0)),(-10,(0,-1,0,0,0,0)),(1,(0,0,-1,0,0,0)),(-1,(0,0,0,0,0,-1)),(41,(0,0,0,0,0,0)),(1,(0,0,1,0,0,0)),(1,(1,0,0,0,-1,-1))]),(6,[(-2,(0,-1,-1,0,0,0)),(-4,(0,-1,0,0,0,0)),(1,(0,0,-1,0,0,-1)),(2,(0,0,-1,0,0,0)),(-2,(0,0,0,0,0,-1)),(15,(0,0,0,0,0,0)),(2,(0,0,1,0,0,0)),(-1,(1,0,-1,0,-1,-1)),(2,(1,0,0,0,-1,-1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet13S5_3_4_7_8_9_10 : detFuel 6 SixDet13M [3, 4, 7, 8, 9, 10] 5 = SixDet13S5_3_4_7_8_9_10Val := by
  all_goals decide +kernel

def SixDet13S5_3_5_6_7_9_10Val : UPoly := [(2,[(1,(1,1,0,0,0,0))]),(3,[(-1,(0,1,0,0,1,0)),(8,(1,1,0,0,0,0))]),(4,[(1,(0,0,0,0,1,1)),(-5,(0,1,0,0,1,0)),(1,(1,0,0,0,0,1)),(21,(1,1,0,0,0,0)),(1,(1,1,1,0,0,0))]),(5,[(3,(0,0,0,0,1,1)),(-1,(0,0,1,0,1,1)),(-6,(0,1,0,0,1,0)),(-1,(0,1,1,0,1,0)),(3,(1,0,0,0,0,1)),(-1,(1,0,1,0,0,1)),(20,(1,1,0,0,0,0)),(4,(1,1,1,0,0,0))]),(6,[(2,(0,0,0,0,1,1)),(-2,(0,0,1,0,1,1)),(-1,(0,1,0,0,1,0)),(-1,(0,1,1,0,1,0)),(2,(1,0,0,0,0,1)),(-1,(1,0,1,0,0,1)),(5,(1,1,0,0,0,0)),(3,(1,1,1,0,0,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet13S5_3_5_6_7_9_10 : detFuel 6 SixDet13M [3, 5, 6, 7, 9, 10] 5 = SixDet13S5_3_5_6_7_9_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 5 SixDet13M [5, 6, 7, 9, 10] 6)) (addUP (negUP (mulEntry (Entry.diag 2) (detFuel 5 SixDet13M [3, 6, 7, 9, 10] 6))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, -1, 0)) (detFuel 5 SixDet13M [3, 5, 7, 9, 10] 6)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, -1, 0)) (detFuel 5 SixDet13M [3, 5, 6, 9, 10] 6))) ([])))) = SixDet13S5_3_5_6_7_9_10Val
  rw [SixDet13S6_5_6_7_9_10, SixDet13S6_3_6_7_9_10, SixDet13S6_3_5_7_9_10, SixDet13S6_3_5_6_9_10]
  all_goals decide +kernel

def SixDet13S5_3_5_7_8_9_10Val : UPoly := [(1,[(-1,(1,0,0,0,0,0))]),(2,[(1,(0,0,0,0,1,0)),(-12,(1,0,0,0,0,0))]),(3,[(9,(0,0,0,0,1,0)),(-52,(1,0,0,0,0,0))]),(4,[(1,(0,-1,0,0,1,1)),(25,(0,0,0,0,1,0)),(-1,(1,0,-1,0,0,0)),(-99,(1,0,0,0,0,0)),(-1,(1,0,1,0,0,0))]),(5,[(4,(0,-1,0,0,1,1)),(1,(0,0,-1,0,1,0)),(23,(0,0,0,0,1,0)),(1,(0,0,1,0,1,0)),(-4,(1,0,-1,0,0,0)),(-79,(1,0,0,0,0,0)),(-4,(1,0,1,0,0,0))]),(6,[(3,(0,-1,0,0,1,1)),(1,(0,-1,1,0,1,1)),(1,(0,0,-1,0,1,0)),(5,(0,0,0,0,1,0)),(1,(0,0,1,0,1,0)),(-3,(1,0,-1,0,0,0)),(-20,(1,0,0,0,0,0)),(-3,(1,0,1,0,0,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet13S5_3_5_7_8_9_10 : detFuel 6 SixDet13M [3, 5, 7, 8, 9, 10] 5 = SixDet13S5_3_5_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 5 SixDet13M [5, 7, 8, 9, 10] 6)) (addUP (negUP (mulEntry (Entry.diag 2) (detFuel 5 SixDet13M [3, 7, 8, 9, 10] 6))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, -1, 0)) (detFuel 5 SixDet13M [3, 5, 8, 9, 10] 6)) ([]))) = SixDet13S5_3_5_7_8_9_10Val
  rw [SixDet13S6_5_7_8_9_10, SixDet13S6_3_7_8_9_10, SixDet13S6_3_5_8_9_10]
  all_goals decide +kernel

def typedRow198 : LPoly := [(1,(0,0,0,0,0,0))]
def typedRow199 : LPoly := [(13,(0,0,0,0,0,0)),(-1,(1,0,0,0,-1,0))]
def typedRow200 : LPoly := [(60,(0,0,0,0,0,0)),(-9,(1,0,0,0,-1,0))]
def typedRow201 : LPoly := [(1,(0,-1,0,0,0,1)),(1,(0,0,-1,0,0,0)),(120,(0,0,0,0,0,0)),(1,(0,0,1,0,0,0)),(1,(0,1,0,0,0,-1)),(-25,(1,0,0,0,-1,0)),(-1,(1,1,0,0,-1,-1))]
def typedRow202 : LPoly := [(4,(0,-1,0,0,0,1)),(4,(0,0,-1,0,0,0)),(99,(0,0,0,0,0,0)),(4,(0,0,1,0,0,0)),(4,(0,1,0,0,0,-1)),(-1,(1,0,-1,0,-1,0)),(-23,(1,0,0,0,-1,0)),(-1,(1,0,1,0,-1,0)),(-4,(1,1,0,0,-1,-1))]
def typedRow203 : LPoly := [(3,(0,-1,0,0,0,1)),(1,(0,-1,1,0,0,1)),(3,(0,0,-1,0,0,0)),(25,(0,0,0,0,0,0)),(3,(0,0,1,0,0,0)),(1,(0,1,-1,0,0,-1)),(3,(0,1,0,0,0,-1)),(-1,(1,0,-1,0,-1,0)),(-5,(1,0,0,0,-1,0)),(-1,(1,0,1,0,-1,0)),(-1,(1,1,-1,0,-1,-1)),(-3,(1,1,0,0,-1,-1))]
def SixDet13S5_3_6_7_8_9_10Val : UPoly := [(1,typedRow198),(2,typedRow199),(3,typedRow200),(4,typedRow201),(5,typedRow202),(6,typedRow203)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet13S5_3_6_7_8_9_10 : detFuel 6 SixDet13M [3, 6, 7, 8, 9, 10] 5 = SixDet13S5_3_6_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 5 SixDet13M [6, 7, 8, 9, 10] 6)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, -1, 0)) (detFuel 5 SixDet13M [3, 7, 8, 9, 10] 6))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, -1, 0)) (detFuel 5 SixDet13M [3, 6, 8, 9, 10] 6)) ([]))) = SixDet13S5_3_6_7_8_9_10Val
  rw [SixDet13S6_6_7_8_9_10, SixDet13S6_3_7_8_9_10, SixDet13S6_3_6_8_9_10]
  all_goals decide +kernel

def SixDet13S5_4_5_6_7_9_10Val : UPoly := [(1,[(-1,(0,0,0,0,0,0))]),(2,[(-12,(0,0,0,0,0,0)),(1,(0,1,0,0,0,0))]),(3,[(-51,(0,0,0,0,0,0)),(8,(0,1,0,0,0,0))]),(4,[(-1,(0,-1,0,0,0,1)),(-94,(0,0,0,0,0,0)),(1,(0,0,0,0,0,1)),(-1,(0,1,0,0,0,-1)),(21,(0,1,0,0,0,0)),(1,(0,1,1,0,0,0))]),(5,[(-3,(0,-1,0,0,0,1)),(-74,(0,0,0,0,0,0)),(3,(0,0,0,0,0,1)),(-1,(0,0,1,0,0,1)),(-3,(0,1,0,0,0,-1)),(20,(0,1,0,0,0,0)),(4,(0,1,1,0,0,0))]),(6,[(-2,(0,-1,0,0,0,1)),(-19,(0,0,0,0,0,0)),(2,(0,0,0,0,0,1)),(-1,(0,0,1,0,0,1)),(-2,(0,1,0,0,0,-1)),(5,(0,1,0,0,0,0)),(3,(0,1,1,0,0,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet13S5_4_5_6_7_9_10 : detFuel 6 SixDet13M [4, 5, 6, 7, 9, 10] 5 = SixDet13S5_4_5_6_7_9_10Val := by
  change addUP (negUP (mulEntry (Entry.diag 2) (detFuel 5 SixDet13M [4, 6, 7, 9, 10] 6))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, -1, 0)) (detFuel 5 SixDet13M [4, 5, 7, 9, 10] 6)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, -1, 0)) (detFuel 5 SixDet13M [4, 5, 6, 9, 10] 6))) ([]))) = SixDet13S5_4_5_6_7_9_10Val
  rw [SixDet13S6_4_6_7_9_10, SixDet13S6_4_5_7_9_10, SixDet13S6_4_5_6_9_10]
  all_goals decide +kernel

def SixDet13S5_4_5_7_8_9_10Val : UPoly := [(1,[(-1,(0,0,0,0,0,0))]),(2,[(1,(0,-1,0,0,0,0)),(-12,(0,0,0,0,0,0))]),(3,[(8,(0,-1,0,0,0,0)),(-52,(0,0,0,0,0,0))]),(4,[(1,(0,-1,-1,0,0,0)),(21,(0,-1,0,0,0,0)),(-1,(0,0,-1,0,0,0)),(1,(0,0,0,0,0,-1)),(-99,(0,0,0,0,0,0)),(-1,(0,0,1,0,0,0))]),(5,[(4,(0,-1,-1,0,0,0)),(20,(0,-1,0,0,0,0)),(-1,(0,0,-1,0,0,-1)),(-4,(0,0,-1,0,0,0)),(3,(0,0,0,0,0,-1)),(-79,(0,0,0,0,0,0)),(-4,(0,0,1,0,0,0))]),(6,[(3,(0,-1,-1,0,0,0)),(5,(0,-1,0,0,0,0)),(-1,(0,0,-1,0,0,-1)),(-3,(0,0,-1,0,0,0)),(2,(0,0,0,0,0,-1)),(-20,(0,0,0,0,0,0)),(-3,(0,0,1,0,0,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet13S5_4_5_7_8_9_10 : detFuel 6 SixDet13M [4, 5, 7, 8, 9, 10] 5 = SixDet13S5_4_5_7_8_9_10Val := by
  change addUP (negUP (mulEntry (Entry.diag 2) (detFuel 5 SixDet13M [4, 7, 8, 9, 10] 6))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, -1, 0)) (detFuel 5 SixDet13M [4, 5, 8, 9, 10] 6)) ([])) = SixDet13S5_4_5_7_8_9_10Val
  rw [SixDet13S6_4_7_8_9_10, SixDet13S6_4_5_8_9_10]
  all_goals decide +kernel

def SixDet13S5_4_6_7_8_9_10Val : UPoly := [(2,[(-1,(0,0,0,0,-1,0))]),(3,[(1,(0,-1,0,0,-1,0)),(-9,(0,0,0,0,-1,0))]),(4,[(5,(0,-1,0,0,-1,0)),(-1,(0,0,0,0,-1,-1)),(-25,(0,0,0,0,-1,0)),(-1,(0,1,0,0,-1,-1))]),(5,[(1,(0,-1,-1,0,-1,0)),(6,(0,-1,0,0,-1,0)),(1,(0,0,-1,0,-1,-1)),(-1,(0,0,-1,0,-1,0)),(-3,(0,0,0,0,-1,-1)),(-23,(0,0,0,0,-1,0)),(-1,(0,0,1,0,-1,0)),(-4,(0,1,0,0,-1,-1))]),(6,[(1,(0,-1,-1,0,-1,0)),(1,(0,-1,0,0,-1,0)),(2,(0,0,-1,0,-1,-1)),(-1,(0,0,-1,0,-1,0)),(-2,(0,0,0,0,-1,-1)),(-5,(0,0,0,0,-1,0)),(-1,(0,0,1,0,-1,0)),(-1,(0,1,-1,0,-1,-1)),(-3,(0,1,0,0,-1,-1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet13S5_4_6_7_8_9_10 : detFuel 6 SixDet13M [4, 6, 7, 8, 9, 10] 5 = SixDet13S5_4_6_7_8_9_10Val := by
  change addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, -1, 0)) (detFuel 5 SixDet13M [4, 7, 8, 9, 10] 6))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, -1, 0)) (detFuel 5 SixDet13M [4, 6, 8, 9, 10] 6)) ([])) = SixDet13S5_4_6_7_8_9_10Val
  rw [SixDet13S6_4_7_8_9_10, SixDet13S6_4_6_8_9_10]
  all_goals decide +kernel

def SixDet13S5_5_6_7_8_9_10Val : UPoly := [(0,[(1,(0,0,0,0,0,0))]),(1,[(15,(0,0,0,0,0,0))]),(2,[(84,(0,0,0,0,0,0))]),(3,[(1,(0,-1,0,0,0,1)),(1,(0,0,-1,0,0,0)),(221,(0,0,0,0,0,0)),(1,(0,0,1,0,0,0)),(1,(0,1,0,0,0,-1))]),(4,[(5,(0,-1,0,0,0,1)),(6,(0,0,-1,0,0,0)),(282,(0,0,0,0,0,0)),(6,(0,0,1,0,0,0)),(5,(0,1,0,0,0,-1))]),(5,[(7,(0,-1,0,0,0,1)),(1,(0,-1,1,0,0,1)),(9,(0,0,-1,0,0,0)),(162,(0,0,0,0,0,0)),(9,(0,0,1,0,0,0)),(1,(0,1,-1,0,0,-1)),(7,(0,1,0,0,0,-1))]),(6,[(3,(0,-1,0,0,0,1)),(1,(0,-1,1,0,0,1)),(4,(0,0,-1,0,0,0)),(31,(0,0,0,0,0,0)),(4,(0,0,1,0,0,0)),(1,(0,1,-1,0,0,-1)),(3,(0,1,0,0,0,-1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet13S5_5_6_7_8_9_10 : detFuel 6 SixDet13M [5, 6, 7, 8, 9, 10] 5 = SixDet13S5_5_6_7_8_9_10Val := by
  change addUP (mulEntry (Entry.diag 2) (detFuel 5 SixDet13M [6, 7, 8, 9, 10] 6)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, -1, 0)) (detFuel 5 SixDet13M [5, 7, 8, 9, 10] 6))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, -1, 0)) (detFuel 5 SixDet13M [5, 6, 8, 9, 10] 6)) ([]))) = SixDet13S5_5_6_7_8_9_10Val
  rw [SixDet13S6_6_7_8_9_10, SixDet13S6_5_7_8_9_10, SixDet13S6_5_6_8_9_10]
  all_goals decide +kernel

def SixDet13S4_0_1_2_7_8_9_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet13S4_0_1_2_7_8_9_10 : detFuel 7 SixDet13M [0, 1, 2, 7, 8, 9, 10] 4 = SixDet13S4_0_1_2_7_8_9_10Val := by
  all_goals decide +kernel

def SixDet13S4_0_1_3_7_8_9_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet13S4_0_1_3_7_8_9_10 : detFuel 7 SixDet13M [0, 1, 3, 7, 8, 9, 10] 4 = SixDet13S4_0_1_3_7_8_9_10Val := by
  all_goals decide +kernel

def SixDet13S4_0_1_4_7_8_9_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet13S4_0_1_4_7_8_9_10 : detFuel 7 SixDet13M [0, 1, 4, 7, 8, 9, 10] 4 = SixDet13S4_0_1_4_7_8_9_10Val := by
  all_goals decide +kernel

def SixDet13S4_0_1_5_7_8_9_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet13S4_0_1_5_7_8_9_10 : detFuel 7 SixDet13M [0, 1, 5, 7, 8, 9, 10] 4 = SixDet13S4_0_1_5_7_8_9_10Val := by
  all_goals decide +kernel

def SixDet13S4_0_1_6_7_8_9_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet13S4_0_1_6_7_8_9_10 : detFuel 7 SixDet13M [0, 1, 6, 7, 8, 9, 10] 4 = SixDet13S4_0_1_6_7_8_9_10Val := by
  all_goals decide +kernel

def SixDet13S4_0_2_3_7_8_9_10Val : UPoly := [(3,[(1,(1,0,0,1,0,0))]),(4,[(10,(1,0,0,1,0,0))]),(5,[(33,(1,0,0,1,0,0))]),(6,[(1,(1,0,-1,1,0,0)),(41,(1,0,0,1,0,0)),(1,(1,0,1,1,0,0))]),(7,[(2,(1,0,-1,1,0,0)),(15,(1,0,0,1,0,0)),(2,(1,0,1,1,0,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet13S4_0_2_3_7_8_9_10 : detFuel 7 SixDet13M [0, 2, 3, 7, 8, 9, 10] 4 = SixDet13S4_0_2_3_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet13M [2, 3, 7, 8, 9, 10] 5)) (addUP (mulEntry (Entry.off (1, 0, 0, 0, 0, 0)) (detFuel 6 SixDet13M [0, 2, 7, 8, 9, 10] 5)) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet13M [0, 2, 3, 7, 9, 10] 5)) ([]))) = SixDet13S4_0_2_3_7_8_9_10Val
  rw [SixDet13S5_2_3_7_8_9_10, SixDet13S5_0_2_7_8_9_10, SixDet13S5_0_2_3_7_9_10]
  all_goals decide +kernel

def SixDet13S4_0_2_4_7_8_9_10Val : UPoly := [(3,[(1,(0,0,0,1,0,0))]),(4,[(-1,(0,-1,0,1,0,0)),(10,(0,0,0,1,0,0))]),(5,[(-6,(0,-1,0,1,0,0)),(33,(0,0,0,1,0,0))]),(6,[(-1,(0,-1,-1,1,0,0)),(-10,(0,-1,0,1,0,0)),(1,(0,0,-1,1,0,0)),(-1,(0,0,0,1,0,-1)),(41,(0,0,0,1,0,0)),(1,(0,0,1,1,0,0))]),(7,[(-2,(0,-1,-1,1,0,0)),(-4,(0,-1,0,1,0,0)),(1,(0,0,-1,1,0,-1)),(2,(0,0,-1,1,0,0)),(-2,(0,0,0,1,0,-1)),(15,(0,0,0,1,0,0)),(2,(0,0,1,1,0,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet13S4_0_2_4_7_8_9_10 : detFuel 7 SixDet13M [0, 2, 4, 7, 8, 9, 10] 4 = SixDet13S4_0_2_4_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet13M [2, 4, 7, 8, 9, 10] 5)) (addUP (mulEntry (Entry.diag 3) (detFuel 6 SixDet13M [0, 2, 7, 8, 9, 10] 5)) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet13M [0, 2, 4, 7, 9, 10] 5)) ([]))) = SixDet13S4_0_2_4_7_8_9_10Val
  rw [SixDet13S5_2_4_7_8_9_10, SixDet13S5_0_2_7_8_9_10, SixDet13S5_0_2_4_7_9_10]
  all_goals decide +kernel

def SixDet13S4_0_2_5_7_8_9_10Val : UPoly := [(3,[(1,(0,0,0,1,1,0))]),(4,[(9,(0,0,0,1,1,0))]),(5,[(1,(0,-1,0,1,1,1)),(25,(0,0,0,1,1,0))]),(6,[(4,(0,-1,0,1,1,1)),(1,(0,0,-1,1,1,0)),(23,(0,0,0,1,1,0)),(1,(0,0,1,1,1,0))]),(7,[(3,(0,-1,0,1,1,1)),(1,(0,-1,1,1,1,1)),(1,(0,0,-1,1,1,0)),(5,(0,0,0,1,1,0)),(1,(0,0,1,1,1,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet13S4_0_2_5_7_8_9_10 : detFuel 7 SixDet13M [0, 2, 5, 7, 8, 9, 10] 4 = SixDet13S4_0_2_5_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet13M [2, 5, 7, 8, 9, 10] 5)) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet13M [0, 2, 5, 7, 9, 10] 5)) ([])) = SixDet13S4_0_2_5_7_8_9_10Val
  rw [SixDet13S5_2_5_7_8_9_10, SixDet13S5_0_2_5_7_9_10]
  all_goals decide +kernel

def SixDet13S4_0_2_6_7_8_9_10Val : UPoly := [(2,[(1,(0,0,0,1,0,0))]),(3,[(13,(0,0,0,1,0,0))]),(4,[(60,(0,0,0,1,0,0))]),(5,[(1,(0,-1,0,1,0,1)),(1,(0,0,-1,1,0,0)),(120,(0,0,0,1,0,0)),(1,(0,0,1,1,0,0)),(1,(0,1,0,1,0,-1))]),(6,[(4,(0,-1,0,1,0,1)),(4,(0,0,-1,1,0,0)),(99,(0,0,0,1,0,0)),(4,(0,0,1,1,0,0)),(4,(0,1,0,1,0,-1))]),(7,[(3,(0,-1,0,1,0,1)),(1,(0,-1,1,1,0,1)),(3,(0,0,-1,1,0,0)),(25,(0,0,0,1,0,0)),(3,(0,0,1,1,0,0)),(1,(0,1,-1,1,0,-1)),(3,(0,1,0,1,0,-1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet13S4_0_2_6_7_8_9_10 : detFuel 7 SixDet13M [0, 2, 6, 7, 8, 9, 10] 4 = SixDet13S4_0_2_6_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet13M [2, 6, 7, 8, 9, 10] 5)) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet13M [0, 2, 7, 8, 9, 10] 5)) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet13M [0, 2, 6, 7, 9, 10] 5)) ([]))) = SixDet13S4_0_2_6_7_8_9_10Val
  rw [SixDet13S5_2_6_7_8_9_10, SixDet13S5_0_2_7_8_9_10, SixDet13S5_0_2_6_7_9_10]
  all_goals decide +kernel

def SixDet13S4_0_3_4_7_8_9_10Val : UPoly := [(3,[(1,(0,0,0,0,0,0))]),(4,[(-1,(0,-1,0,0,0,0)),(10,(0,0,0,0,0,0))]),(5,[(-6,(0,-1,0,0,0,0)),(33,(0,0,0,0,0,0))]),(6,[(-1,(0,-1,-1,0,0,0)),(-10,(0,-1,0,0,0,0)),(1,(0,0,-1,0,0,0)),(-1,(0,0,0,0,0,-1)),(41,(0,0,0,0,0,0)),(1,(0,0,1,0,0,0)),(1,(1,0,0,0,-1,-1))]),(7,[(-2,(0,-1,-1,0,0,0)),(-4,(0,-1,0,0,0,0)),(1,(0,0,-1,0,0,-1)),(2,(0,0,-1,0,0,0)),(-2,(0,0,0,0,0,-1)),(15,(0,0,0,0,0,0)),(2,(0,0,1,0,0,0)),(-1,(1,0,-1,0,-1,-1)),(2,(1,0,0,0,-1,-1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet13S4_0_3_4_7_8_9_10 : detFuel 7 SixDet13M [0, 3, 4, 7, 8, 9, 10] 4 = SixDet13S4_0_3_4_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet13M [3, 4, 7, 8, 9, 10] 5)) (addUP (negUP (mulEntry (Entry.off (1, 0, 0, 0, 0, 0)) (detFuel 6 SixDet13M [0, 4, 7, 8, 9, 10] 5))) (addUP (mulEntry (Entry.diag 3) (detFuel 6 SixDet13M [0, 3, 7, 8, 9, 10] 5)) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet13M [0, 3, 4, 7, 9, 10] 5)) ([])))) = SixDet13S4_0_3_4_7_8_9_10Val
  rw [SixDet13S5_3_4_7_8_9_10, SixDet13S5_0_4_7_8_9_10, SixDet13S5_0_3_7_8_9_10, SixDet13S5_0_3_4_7_9_10]
  all_goals decide +kernel

def SixDet13S4_0_3_5_7_8_9_10Val : UPoly := [(2,[(-1,(1,0,0,0,0,0))]),(3,[(1,(0,0,0,0,1,0)),(-12,(1,0,0,0,0,0))]),(4,[(9,(0,0,0,0,1,0)),(-52,(1,0,0,0,0,0))]),(5,[(1,(0,-1,0,0,1,1)),(25,(0,0,0,0,1,0)),(-1,(1,0,-1,0,0,0)),(-99,(1,0,0,0,0,0)),(-1,(1,0,1,0,0,0))]),(6,[(4,(0,-1,0,0,1,1)),(1,(0,0,-1,0,1,0)),(23,(0,0,0,0,1,0)),(1,(0,0,1,0,1,0)),(-4,(1,0,-1,0,0,0)),(-79,(1,0,0,0,0,0)),(-4,(1,0,1,0,0,0))]),(7,[(3,(0,-1,0,0,1,1)),(1,(0,-1,1,0,1,1)),(1,(0,0,-1,0,1,0)),(5,(0,0,0,0,1,0)),(1,(0,0,1,0,1,0)),(-3,(1,0,-1,0,0,0)),(-20,(1,0,0,0,0,0)),(-3,(1,0,1,0,0,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet13S4_0_3_5_7_8_9_10 : detFuel 7 SixDet13M [0, 3, 5, 7, 8, 9, 10] 4 = SixDet13S4_0_3_5_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet13M [3, 5, 7, 8, 9, 10] 5)) (addUP (negUP (mulEntry (Entry.off (1, 0, 0, 0, 0, 0)) (detFuel 6 SixDet13M [0, 5, 7, 8, 9, 10] 5))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet13M [0, 3, 5, 7, 9, 10] 5)) ([]))) = SixDet13S4_0_3_5_7_8_9_10Val
  rw [SixDet13S5_3_5_7_8_9_10, SixDet13S5_0_5_7_8_9_10, SixDet13S5_0_3_5_7_9_10]
  all_goals decide +kernel

def typedRow204 : LPoly := [(1,(0,0,0,0,0,0))]
def typedRow205 : LPoly := [(13,(0,0,0,0,0,0)),(-1,(1,0,0,0,-1,0))]
def typedRow206 : LPoly := [(60,(0,0,0,0,0,0)),(-9,(1,0,0,0,-1,0))]
def typedRow207 : LPoly := [(1,(0,-1,0,0,0,1)),(1,(0,0,-1,0,0,0)),(120,(0,0,0,0,0,0)),(1,(0,0,1,0,0,0)),(1,(0,1,0,0,0,-1)),(-25,(1,0,0,0,-1,0)),(-1,(1,1,0,0,-1,-1))]
def typedRow208 : LPoly := [(4,(0,-1,0,0,0,1)),(4,(0,0,-1,0,0,0)),(99,(0,0,0,0,0,0)),(4,(0,0,1,0,0,0)),(4,(0,1,0,0,0,-1)),(-1,(1,0,-1,0,-1,0)),(-23,(1,0,0,0,-1,0)),(-1,(1,0,1,0,-1,0)),(-4,(1,1,0,0,-1,-1))]
def typedRow209 : LPoly := [(3,(0,-1,0,0,0,1)),(1,(0,-1,1,0,0,1)),(3,(0,0,-1,0,0,0)),(25,(0,0,0,0,0,0)),(3,(0,0,1,0,0,0)),(1,(0,1,-1,0,0,-1)),(3,(0,1,0,0,0,-1)),(-1,(1,0,-1,0,-1,0)),(-5,(1,0,0,0,-1,0)),(-1,(1,0,1,0,-1,0)),(-1,(1,1,-1,0,-1,-1)),(-3,(1,1,0,0,-1,-1))]
def SixDet13S4_0_3_6_7_8_9_10Val : UPoly := [(2,typedRow204),(3,typedRow205),(4,typedRow206),(5,typedRow207),(6,typedRow208),(7,typedRow209)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet13S4_0_3_6_7_8_9_10 : detFuel 7 SixDet13M [0, 3, 6, 7, 8, 9, 10] 4 = SixDet13S4_0_3_6_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet13M [3, 6, 7, 8, 9, 10] 5)) (addUP (negUP (mulEntry (Entry.off (1, 0, 0, 0, 0, 0)) (detFuel 6 SixDet13M [0, 6, 7, 8, 9, 10] 5))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet13M [0, 3, 7, 8, 9, 10] 5)) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet13M [0, 3, 6, 7, 9, 10] 5)) ([])))) = SixDet13S4_0_3_6_7_8_9_10Val
  rw [SixDet13S5_3_6_7_8_9_10, SixDet13S5_0_6_7_8_9_10, SixDet13S5_0_3_7_8_9_10, SixDet13S5_0_3_6_7_9_10]
  all_goals decide +kernel

def SixDet13S4_0_4_5_7_8_9_10Val : UPoly := [(2,[(-1,(0,0,0,0,0,0))]),(3,[(1,(0,-1,0,0,0,0)),(-12,(0,0,0,0,0,0))]),(4,[(8,(0,-1,0,0,0,0)),(-52,(0,0,0,0,0,0))]),(5,[(1,(0,-1,-1,0,0,0)),(21,(0,-1,0,0,0,0)),(-1,(0,0,-1,0,0,0)),(1,(0,0,0,0,0,-1)),(-99,(0,0,0,0,0,0)),(-1,(0,0,1,0,0,0))]),(6,[(4,(0,-1,-1,0,0,0)),(20,(0,-1,0,0,0,0)),(-1,(0,0,-1,0,0,-1)),(-4,(0,0,-1,0,0,0)),(3,(0,0,0,0,0,-1)),(-79,(0,0,0,0,0,0)),(-4,(0,0,1,0,0,0))]),(7,[(3,(0,-1,-1,0,0,0)),(5,(0,-1,0,0,0,0)),(-1,(0,0,-1,0,0,-1)),(-3,(0,0,-1,0,0,0)),(2,(0,0,0,0,0,-1)),(-20,(0,0,0,0,0,0)),(-3,(0,0,1,0,0,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet13S4_0_4_5_7_8_9_10 : detFuel 7 SixDet13M [0, 4, 5, 7, 8, 9, 10] 4 = SixDet13S4_0_4_5_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet13M [4, 5, 7, 8, 9, 10] 5)) (addUP (negUP (mulEntry (Entry.diag 3) (detFuel 6 SixDet13M [0, 5, 7, 8, 9, 10] 5))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet13M [0, 4, 5, 7, 9, 10] 5)) ([]))) = SixDet13S4_0_4_5_7_8_9_10Val
  rw [SixDet13S5_4_5_7_8_9_10, SixDet13S5_0_5_7_8_9_10, SixDet13S5_0_4_5_7_9_10]
  all_goals decide +kernel

def SixDet13S4_0_4_6_7_8_9_10Val : UPoly := [(3,[(-1,(0,0,0,0,-1,0))]),(4,[(1,(0,-1,0,0,-1,0)),(-9,(0,0,0,0,-1,0))]),(5,[(5,(0,-1,0,0,-1,0)),(-1,(0,0,0,0,-1,-1)),(-25,(0,0,0,0,-1,0)),(-1,(0,1,0,0,-1,-1))]),(6,[(1,(0,-1,-1,0,-1,0)),(6,(0,-1,0,0,-1,0)),(1,(0,0,-1,0,-1,-1)),(-1,(0,0,-1,0,-1,0)),(-3,(0,0,0,0,-1,-1)),(-23,(0,0,0,0,-1,0)),(-1,(0,0,1,0,-1,0)),(-4,(0,1,0,0,-1,-1))]),(7,[(1,(0,-1,-1,0,-1,0)),(1,(0,-1,0,0,-1,0)),(2,(0,0,-1,0,-1,-1)),(-1,(0,0,-1,0,-1,0)),(-2,(0,0,0,0,-1,-1)),(-5,(0,0,0,0,-1,0)),(-1,(0,0,1,0,-1,0)),(-1,(0,1,-1,0,-1,-1)),(-3,(0,1,0,0,-1,-1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet13S4_0_4_6_7_8_9_10 : detFuel 7 SixDet13M [0, 4, 6, 7, 8, 9, 10] 4 = SixDet13S4_0_4_6_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet13M [4, 6, 7, 8, 9, 10] 5)) (addUP (negUP (mulEntry (Entry.diag 3) (detFuel 6 SixDet13M [0, 6, 7, 8, 9, 10] 5))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet13M [0, 4, 7, 8, 9, 10] 5)) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet13M [0, 4, 6, 7, 9, 10] 5)) ([])))) = SixDet13S4_0_4_6_7_8_9_10Val
  rw [SixDet13S5_4_6_7_8_9_10, SixDet13S5_0_6_7_8_9_10, SixDet13S5_0_4_7_8_9_10, SixDet13S5_0_4_6_7_9_10]
  all_goals decide +kernel

def SixDet13S4_0_5_6_7_8_9_10Val : UPoly := [(1,[(1,(0,0,0,0,0,0))]),(2,[(15,(0,0,0,0,0,0))]),(3,[(84,(0,0,0,0,0,0))]),(4,[(1,(0,-1,0,0,0,1)),(1,(0,0,-1,0,0,0)),(221,(0,0,0,0,0,0)),(1,(0,0,1,0,0,0)),(1,(0,1,0,0,0,-1))]),(5,[(5,(0,-1,0,0,0,1)),(6,(0,0,-1,0,0,0)),(282,(0,0,0,0,0,0)),(6,(0,0,1,0,0,0)),(5,(0,1,0,0,0,-1))]),(6,[(7,(0,-1,0,0,0,1)),(1,(0,-1,1,0,0,1)),(9,(0,0,-1,0,0,0)),(162,(0,0,0,0,0,0)),(9,(0,0,1,0,0,0)),(1,(0,1,-1,0,0,-1)),(7,(0,1,0,0,0,-1))]),(7,[(3,(0,-1,0,0,0,1)),(1,(0,-1,1,0,0,1)),(4,(0,0,-1,0,0,0)),(31,(0,0,0,0,0,0)),(4,(0,0,1,0,0,0)),(1,(0,1,-1,0,0,-1)),(3,(0,1,0,0,0,-1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet13S4_0_5_6_7_8_9_10 : detFuel 7 SixDet13M [0, 5, 6, 7, 8, 9, 10] 4 = SixDet13S4_0_5_6_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet13M [5, 6, 7, 8, 9, 10] 5)) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet13M [0, 5, 7, 8, 9, 10] 5)) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet13M [0, 5, 6, 7, 9, 10] 5)) ([]))) = SixDet13S4_0_5_6_7_8_9_10Val
  rw [SixDet13S5_5_6_7_8_9_10, SixDet13S5_0_5_7_8_9_10, SixDet13S5_0_5_6_7_9_10]
  all_goals decide +kernel

def SixDet13S4_1_2_3_7_8_9_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet13S4_1_2_3_7_8_9_10 : detFuel 7 SixDet13M [1, 2, 3, 7, 8, 9, 10] 4 = SixDet13S4_1_2_3_7_8_9_10Val := by
  all_goals decide +kernel

def SixDet13S4_1_2_4_7_8_9_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet13S4_1_2_4_7_8_9_10 : detFuel 7 SixDet13M [1, 2, 4, 7, 8, 9, 10] 4 = SixDet13S4_1_2_4_7_8_9_10Val := by
  all_goals decide +kernel

def SixDet13S4_1_2_5_7_8_9_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet13S4_1_2_5_7_8_9_10 : detFuel 7 SixDet13M [1, 2, 5, 7, 8, 9, 10] 4 = SixDet13S4_1_2_5_7_8_9_10Val := by
  all_goals decide +kernel

def SixDet13S4_1_2_6_7_8_9_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet13S4_1_2_6_7_8_9_10 : detFuel 7 SixDet13M [1, 2, 6, 7, 8, 9, 10] 4 = SixDet13S4_1_2_6_7_8_9_10Val := by
  all_goals decide +kernel

def SixDet13S4_1_3_4_7_8_9_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet13S4_1_3_4_7_8_9_10 : detFuel 7 SixDet13M [1, 3, 4, 7, 8, 9, 10] 4 = SixDet13S4_1_3_4_7_8_9_10Val := by
  all_goals decide +kernel

def SixDet13S4_1_3_5_7_8_9_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet13S4_1_3_5_7_8_9_10 : detFuel 7 SixDet13M [1, 3, 5, 7, 8, 9, 10] 4 = SixDet13S4_1_3_5_7_8_9_10Val := by
  change addUP (negUP (mulEntry (Entry.off (1, 0, 0, 0, 0, 0)) (detFuel 6 SixDet13M [1, 5, 7, 8, 9, 10] 5))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet13M [1, 3, 5, 7, 9, 10] 5)) ([])) = SixDet13S4_1_3_5_7_8_9_10Val
  rw [SixDet13S5_1_5_7_8_9_10, SixDet13S5_1_3_5_7_9_10]
  all_goals decide +kernel

def SixDet13S4_1_3_6_7_8_9_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet13S4_1_3_6_7_8_9_10 : detFuel 7 SixDet13M [1, 3, 6, 7, 8, 9, 10] 4 = SixDet13S4_1_3_6_7_8_9_10Val := by
  change addUP (negUP (mulEntry (Entry.off (1, 0, 0, 0, 0, 0)) (detFuel 6 SixDet13M [1, 6, 7, 8, 9, 10] 5))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet13M [1, 3, 7, 8, 9, 10] 5)) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet13M [1, 3, 6, 7, 9, 10] 5)) ([]))) = SixDet13S4_1_3_6_7_8_9_10Val
  rw [SixDet13S5_1_6_7_8_9_10, SixDet13S5_1_3_7_8_9_10, SixDet13S5_1_3_6_7_9_10]
  all_goals decide +kernel

def SixDet13S4_1_4_5_7_8_9_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet13S4_1_4_5_7_8_9_10 : detFuel 7 SixDet13M [1, 4, 5, 7, 8, 9, 10] 4 = SixDet13S4_1_4_5_7_8_9_10Val := by
  all_goals decide +kernel

def SixDet13S4_1_4_6_7_8_9_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet13S4_1_4_6_7_8_9_10 : detFuel 7 SixDet13M [1, 4, 6, 7, 8, 9, 10] 4 = SixDet13S4_1_4_6_7_8_9_10Val := by
  change addUP (negUP (mulEntry (Entry.diag 3) (detFuel 6 SixDet13M [1, 6, 7, 8, 9, 10] 5))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet13M [1, 4, 7, 8, 9, 10] 5)) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet13M [1, 4, 6, 7, 9, 10] 5)) ([]))) = SixDet13S4_1_4_6_7_8_9_10Val
  rw [SixDet13S5_1_6_7_8_9_10, SixDet13S5_1_4_7_8_9_10, SixDet13S5_1_4_6_7_9_10]
  all_goals decide +kernel

def SixDet13S4_1_5_6_7_8_9_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet13S4_1_5_6_7_8_9_10 : detFuel 7 SixDet13M [1, 5, 6, 7, 8, 9, 10] 4 = SixDet13S4_1_5_6_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet13M [1, 5, 7, 8, 9, 10] 5)) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet13M [1, 5, 6, 7, 9, 10] 5)) ([])) = SixDet13S4_1_5_6_7_8_9_10Val
  rw [SixDet13S5_1_5_7_8_9_10, SixDet13S5_1_5_6_7_9_10]
  all_goals decide +kernel

def SixDet13S4_2_3_4_7_8_9_10Val : UPoly := [(2,[(1,(1,0,0,1,0,0))]),(3,[(12,(1,0,0,1,0,0))]),(4,[(1,(1,-1,0,1,0,0)),(52,(1,0,0,1,0,0))]),(5,[(6,(1,-1,0,1,0,0)),(1,(1,0,-1,1,0,0)),(100,(1,0,0,1,0,0)),(1,(1,0,1,1,0,0))]),(6,[(1,(1,-1,-1,1,0,0)),(10,(1,-1,0,1,0,0)),(4,(1,0,-1,1,0,0)),(1,(1,0,0,1,0,-1)),(83,(1,0,0,1,0,0)),(4,(1,0,1,1,0,0))]),(7,[(2,(1,-1,-1,1,0,0)),(4,(1,-1,0,1,0,0)),(-1,(1,0,-1,1,0,-1)),(4,(1,0,-1,1,0,0)),(2,(1,0,0,1,0,-1)),(22,(1,0,0,1,0,0)),(4,(1,0,1,1,0,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet13S4_2_3_4_7_8_9_10 : detFuel 7 SixDet13M [2, 3, 4, 7, 8, 9, 10] 4 = SixDet13S4_2_3_4_7_8_9_10Val := by
  change addUP (negUP (mulEntry (Entry.off (1, 0, 0, 0, 0, 0)) (detFuel 6 SixDet13M [2, 4, 7, 8, 9, 10] 5))) (addUP (mulEntry (Entry.diag 3) (detFuel 6 SixDet13M [2, 3, 7, 8, 9, 10] 5)) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet13M [2, 3, 4, 7, 9, 10] 5)) ([]))) = SixDet13S4_2_3_4_7_8_9_10Val
  rw [SixDet13S5_2_4_7_8_9_10, SixDet13S5_2_3_7_8_9_10, SixDet13S5_2_3_4_7_9_10]
  all_goals decide +kernel

def SixDet13S4_2_3_5_7_8_9_10Val : UPoly := [(3,[(-1,(1,0,0,1,1,0))]),(4,[(-9,(1,0,0,1,1,0))]),(5,[(-1,(1,-1,0,1,1,1)),(-25,(1,0,0,1,1,0))]),(6,[(-4,(1,-1,0,1,1,1)),(-1,(1,0,-1,1,1,0)),(-23,(1,0,0,1,1,0)),(-1,(1,0,0,1,1,1)),(-1,(1,0,1,1,1,0))]),(7,[(-3,(1,-1,0,1,1,1)),(-1,(1,-1,1,1,1,1)),(-1,(1,0,-1,1,1,0)),(-5,(1,0,0,1,1,0)),(-2,(1,0,0,1,1,1)),(-1,(1,0,1,1,1,0)),(1,(1,0,1,1,1,1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet13S4_2_3_5_7_8_9_10 : detFuel 7 SixDet13M [2, 3, 5, 7, 8, 9, 10] 4 = SixDet13S4_2_3_5_7_8_9_10Val := by
  change addUP (negUP (mulEntry (Entry.off (1, 0, 0, 0, 0, 0)) (detFuel 6 SixDet13M [2, 5, 7, 8, 9, 10] 5))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet13M [2, 3, 5, 7, 9, 10] 5)) ([])) = SixDet13S4_2_3_5_7_8_9_10Val
  rw [SixDet13S5_2_5_7_8_9_10, SixDet13S5_2_3_5_7_9_10]
  all_goals decide +kernel

def SixDet13S4_2_3_6_7_8_9_10Val : UPoly := [(2,[(-1,(1,0,0,1,0,0))]),(3,[(-12,(1,0,0,1,0,0))]),(4,[(-50,(1,0,0,1,0,0)),(-1,(1,1,0,1,0,0))]),(5,[(-1,(1,-1,0,1,0,1)),(-1,(1,0,-1,1,0,0)),(-87,(1,0,0,1,0,0)),(-1,(1,0,1,1,0,0)),(-1,(1,1,0,1,0,-1)),(-6,(1,1,0,1,0,0))]),(6,[(-4,(1,-1,0,1,0,1)),(-3,(1,0,-1,1,0,0)),(-58,(1,0,0,1,0,0)),(-1,(1,0,0,1,0,1)),(-3,(1,0,1,1,0,0)),(-4,(1,1,0,1,0,-1)),(-10,(1,1,0,1,0,0)),(-1,(1,1,1,1,0,0))]),(7,[(-3,(1,-1,0,1,0,1)),(-1,(1,-1,1,1,0,1)),(-1,(1,0,-1,1,0,0)),(-10,(1,0,0,1,0,0)),(-2,(1,0,0,1,0,1)),(-1,(1,0,1,1,0,0)),(1,(1,0,1,1,0,1)),(-1,(1,1,-1,1,0,-1)),(-3,(1,1,0,1,0,-1)),(-4,(1,1,0,1,0,0)),(-2,(1,1,1,1,0,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet13S4_2_3_6_7_8_9_10 : detFuel 7 SixDet13M [2, 3, 6, 7, 8, 9, 10] 4 = SixDet13S4_2_3_6_7_8_9_10Val := by
  change addUP (negUP (mulEntry (Entry.off (1, 0, 0, 0, 0, 0)) (detFuel 6 SixDet13M [2, 6, 7, 8, 9, 10] 5))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet13M [2, 3, 7, 8, 9, 10] 5)) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet13M [2, 3, 6, 7, 9, 10] 5)) ([]))) = SixDet13S4_2_3_6_7_8_9_10Val
  rw [SixDet13S5_2_6_7_8_9_10, SixDet13S5_2_3_7_8_9_10, SixDet13S5_2_3_6_7_9_10]
  all_goals decide +kernel

def SixDet13S4_2_4_5_7_8_9_10Val : UPoly := [(2,[(-1,(0,0,0,1,1,0))]),(3,[(-12,(0,0,0,1,1,0))]),(4,[(-1,(0,-1,0,1,1,1)),(-51,(0,0,0,1,1,0))]),(5,[(-7,(0,-1,0,1,1,1)),(-1,(0,0,-1,1,1,0)),(-92,(0,0,0,1,1,0)),(-1,(0,0,1,1,1,0))]),(6,[(-14,(0,-1,0,1,1,1)),(-1,(0,-1,1,1,1,1)),(-4,(0,0,-1,1,1,0)),(-65,(0,0,0,1,1,0)),(-1,(0,0,0,1,1,1)),(-4,(0,0,1,1,1,0))]),(7,[(-7,(0,-1,0,1,1,1)),(-3,(0,-1,1,1,1,1)),(-3,(0,0,-1,1,1,0)),(-12,(0,0,0,1,1,0)),(-2,(0,0,0,1,1,1)),(-3,(0,0,1,1,1,0)),(1,(0,0,1,1,1,1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet13S4_2_4_5_7_8_9_10 : detFuel 7 SixDet13M [2, 4, 5, 7, 8, 9, 10] 4 = SixDet13S4_2_4_5_7_8_9_10Val := by
  change addUP (negUP (mulEntry (Entry.diag 3) (detFuel 6 SixDet13M [2, 5, 7, 8, 9, 10] 5))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet13M [2, 4, 5, 7, 9, 10] 5)) ([])) = SixDet13S4_2_4_5_7_8_9_10Val
  rw [SixDet13S5_2_5_7_8_9_10, SixDet13S5_2_4_5_7_9_10]
  all_goals decide +kernel

def typedRow210 : LPoly := [(-1,(0,0,0,1,0,0))]
def typedRow211 : LPoly := [(-16,(0,0,0,1,0,0))]
def typedRow212 : LPoly := [(-97,(0,0,0,1,0,0))]
def typedRow213 : LPoly := [(-1,(0,-1,0,1,0,0)),(-1,(0,-1,0,1,0,1)),(-1,(0,0,-1,1,0,0)),(-280,(0,0,0,1,0,0)),(-1,(0,0,1,1,0,0)),(-1,(0,1,0,1,0,-1)),(-1,(0,1,0,1,0,0))]
def typedRow214 : LPoly := [(-6,(0,-1,0,1,0,0)),(-7,(0,-1,0,1,0,1)),(-7,(0,0,-1,1,0,0)),(-393,(0,0,0,1,0,0)),(-7,(0,0,1,1,0,0)),(-7,(0,1,0,1,0,-1)),(-6,(0,1,0,1,0,0))]
def typedRow215 : LPoly := [(-1,(0,-1,-1,1,0,0)),(-10,(0,-1,0,1,0,0)),(-14,(0,-1,0,1,0,1)),(-1,(0,-1,1,1,0,1)),(-14,(0,0,-1,1,0,0)),(-1,(0,0,0,1,0,-1)),(-240,(0,0,0,1,0,0)),(-1,(0,0,0,1,0,1)),(-14,(0,0,1,1,0,0)),(-1,(0,1,-1,1,0,-1)),(-14,(0,1,0,1,0,-1)),(-10,(0,1,0,1,0,0)),(-1,(0,1,1,1,0,0))]
def typedRow216 : LPoly := [(-2,(0,-1,-1,1,0,0)),(-4,(0,-1,0,1,0,0)),(-7,(0,-1,0,1,0,1)),(-3,(0,-1,1,1,0,1)),(1,(0,0,-1,1,0,-1)),(-7,(0,0,-1,1,0,0)),(-2,(0,0,0,1,0,-1)),(-45,(0,0,0,1,0,0)),(-2,(0,0,0,1,0,1)),(-7,(0,0,1,1,0,0)),(1,(0,0,1,1,0,1)),(-3,(0,1,-1,1,0,-1)),(-7,(0,1,0,1,0,-1)),(-4,(0,1,0,1,0,0)),(-2,(0,1,1,1,0,0))]
def SixDet13S4_2_4_6_7_8_9_10Val : UPoly := [(1,typedRow210),(2,typedRow211),(3,typedRow212),(4,typedRow213),(5,typedRow214),(6,typedRow215),(7,typedRow216)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet13S4_2_4_6_7_8_9_10 : detFuel 7 SixDet13M [2, 4, 6, 7, 8, 9, 10] 4 = SixDet13S4_2_4_6_7_8_9_10Val := by
  change addUP (negUP (mulEntry (Entry.diag 3) (detFuel 6 SixDet13M [2, 6, 7, 8, 9, 10] 5))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet13M [2, 4, 7, 8, 9, 10] 5)) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet13M [2, 4, 6, 7, 9, 10] 5)) ([]))) = SixDet13S4_2_4_6_7_8_9_10Val
  rw [SixDet13S5_2_6_7_8_9_10, SixDet13S5_2_4_7_8_9_10, SixDet13S5_2_4_6_7_9_10]
  all_goals decide +kernel

def SixDet13S4_2_5_6_7_8_9_10Val : UPoly := [(3,[(1,(0,0,0,1,1,0))]),(4,[(9,(0,0,0,1,1,0)),(-1,(0,1,0,1,1,0))]),(5,[(1,(0,-1,0,1,1,1)),(25,(0,0,0,1,1,0)),(1,(0,0,0,1,1,1)),(-5,(0,1,0,1,1,0))]),(6,[(4,(0,-1,0,1,1,1)),(1,(0,0,-1,1,1,0)),(23,(0,0,0,1,1,0)),(3,(0,0,0,1,1,1)),(1,(0,0,1,1,1,0)),(-1,(0,0,1,1,1,1)),(-6,(0,1,0,1,1,0)),(-1,(0,1,1,1,1,0))]),(7,[(3,(0,-1,0,1,1,1)),(1,(0,-1,1,1,1,1)),(1,(0,0,-1,1,1,0)),(5,(0,0,0,1,1,0)),(2,(0,0,0,1,1,1)),(1,(0,0,1,1,1,0)),(-2,(0,0,1,1,1,1)),(-1,(0,1,0,1,1,0)),(-1,(0,1,1,1,1,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet13S4_2_5_6_7_8_9_10 : detFuel 7 SixDet13M [2, 5, 6, 7, 8, 9, 10] 4 = SixDet13S4_2_5_6_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet13M [2, 5, 7, 8, 9, 10] 5)) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet13M [2, 5, 6, 7, 9, 10] 5)) ([])) = SixDet13S4_2_5_6_7_8_9_10Val
  rw [SixDet13S5_2_5_7_8_9_10, SixDet13S5_2_5_6_7_9_10]
  all_goals decide +kernel

def typedRow217 : LPoly := [(1,(1,0,0,0,0,0))]
def typedRow218 : LPoly := [(-1,(0,0,0,0,1,0)),(14,(1,0,0,0,0,0))]
def typedRow219 : LPoly := [(-12,(0,0,0,0,1,0)),(1,(1,-1,0,0,0,0)),(75,(1,0,0,0,0,0))]
def typedRow220 : LPoly := [(-1,(0,-1,0,0,1,1)),(-51,(0,0,0,0,1,0)),(8,(1,-1,0,0,0,0)),(1,(1,0,-1,0,0,0)),(194,(1,0,0,0,0,0)),(1,(1,0,1,0,0,0))]
def typedRow221 : LPoly := [(-7,(0,-1,0,0,1,1)),(-1,(0,0,-1,0,1,0)),(-92,(0,0,0,0,1,0)),(-1,(0,0,1,0,1,0)),(1,(1,-1,-1,0,0,0)),(21,(1,-1,0,0,0,0)),(6,(1,0,-1,0,0,0)),(1,(1,0,0,0,0,-1)),(250,(1,0,0,0,0,0)),(6,(1,0,1,0,0,0))]
def typedRow222 : LPoly := [(-14,(0,-1,0,0,1,1)),(-1,(0,-1,1,0,1,1)),(-4,(0,0,-1,0,1,0)),(-65,(0,0,0,0,1,0)),(-1,(0,0,0,0,1,1)),(-4,(0,0,1,0,1,0)),(4,(1,-1,-1,0,0,0)),(20,(1,-1,0,0,0,0)),(-1,(1,0,-1,0,0,-1)),(11,(1,0,-1,0,0,0)),(3,(1,0,0,0,0,-1)),(147,(1,0,0,0,0,0)),(11,(1,0,1,0,0,0))]
def typedRow223 : LPoly := [(-7,(0,-1,0,0,1,1)),(-3,(0,-1,1,0,1,1)),(-3,(0,0,-1,0,1,0)),(-12,(0,0,0,0,1,0)),(-2,(0,0,0,0,1,1)),(-3,(0,0,1,0,1,0)),(1,(0,0,1,0,1,1)),(3,(1,-1,-1,0,0,0)),(5,(1,-1,0,0,0,0)),(-1,(1,0,-1,0,0,-1)),(6,(1,0,-1,0,0,0)),(2,(1,0,0,0,0,-1)),(29,(1,0,0,0,0,0)),(6,(1,0,1,0,0,0))]
def SixDet13S4_3_4_5_7_8_9_10Val : UPoly := [(1,typedRow217),(2,typedRow218),(3,typedRow219),(4,typedRow220),(5,typedRow221),(6,typedRow222),(7,typedRow223)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet13S4_3_4_5_7_8_9_10 : detFuel 7 SixDet13M [3, 4, 5, 7, 8, 9, 10] 4 = SixDet13S4_3_4_5_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (1, 0, 0, 0, 0, 0)) (detFuel 6 SixDet13M [4, 5, 7, 8, 9, 10] 5)) (addUP (negUP (mulEntry (Entry.diag 3) (detFuel 6 SixDet13M [3, 5, 7, 8, 9, 10] 5))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet13M [3, 4, 5, 7, 9, 10] 5)) ([]))) = SixDet13S4_3_4_5_7_8_9_10Val
  rw [SixDet13S5_4_5_7_8_9_10, SixDet13S5_3_5_7_8_9_10, SixDet13S5_3_4_5_7_9_10]
  all_goals decide +kernel

def typedRow224 : LPoly := [(-1,(0,0,0,0,0,0))]
def typedRow225 : LPoly := [(-16,(0,0,0,0,0,0)),(1,(1,0,0,0,-1,0))]
def typedRow226 : LPoly := [(-97,(0,0,0,0,0,0)),(11,(1,0,0,0,-1,0))]
def typedRow227 : LPoly := [(-1,(0,-1,0,0,0,0)),(-1,(0,-1,0,0,0,1)),(-1,(0,0,-1,0,0,0)),(-280,(0,0,0,0,0,0)),(-1,(0,0,1,0,0,0)),(-1,(0,1,0,0,0,-1)),(-1,(0,1,0,0,0,0)),(1,(1,-1,0,0,-1,0)),(42,(1,0,0,0,-1,0)),(1,(1,1,0,0,-1,-1))]
def typedRow228 : LPoly := [(-6,(0,-1,0,0,0,0)),(-7,(0,-1,0,0,0,1)),(-7,(0,0,-1,0,0,0)),(-393,(0,0,0,0,0,0)),(-7,(0,0,1,0,0,0)),(-7,(0,1,0,0,0,-1)),(-6,(0,1,0,0,0,0)),(5,(1,-1,0,0,-1,0)),(1,(1,0,-1,0,-1,0)),(-1,(1,0,0,0,-1,-1)),(67,(1,0,0,0,-1,0)),(1,(1,0,1,0,-1,0)),(6,(1,1,0,0,-1,-1))]
def typedRow229 : LPoly := [(-1,(0,-1,-1,0,0,0)),(-10,(0,-1,0,0,0,0)),(-14,(0,-1,0,0,0,1)),(-1,(0,-1,1,0,0,1)),(-14,(0,0,-1,0,0,0)),(-1,(0,0,0,0,0,-1)),(-240,(0,0,0,0,0,0)),(-1,(0,0,0,0,0,1)),(-14,(0,0,1,0,0,0)),(-1,(0,1,-1,0,0,-1)),(-14,(0,1,0,0,0,-1)),(-10,(0,1,0,0,0,0)),(-1,(0,1,1,0,0,0)),(1,(1,-1,-1,0,-1,0)),(6,(1,-1,0,0,-1,0)),(1,(1,0,-1,0,-1,-1)),(3,(1,0,-1,0,-1,0)),(-2,(1,0,0,0,-1,-1)),(42,(1,0,0,0,-1,0)),(3,(1,0,1,0,-1,0))]
def typedRow230 : LPoly := [(1,(1,1,-1,0,-1,-1)),(10,(1,1,0,0,-1,-1))]
def typedRow231 : LPoly := (typedRow229++typedRow230)
def typedRow232 : LPoly := [(-2,(0,-1,-1,0,0,0)),(-4,(0,-1,0,0,0,0)),(-7,(0,-1,0,0,0,1)),(-3,(0,-1,1,0,0,1)),(1,(0,0,-1,0,0,-1)),(-7,(0,0,-1,0,0,0)),(-2,(0,0,0,0,0,-1)),(-45,(0,0,0,0,0,0)),(-2,(0,0,0,0,0,1)),(-7,(0,0,1,0,0,0)),(1,(0,0,1,0,0,1)),(-3,(0,1,-1,0,0,-1)),(-7,(0,1,0,0,0,-1)),(-4,(0,1,0,0,0,0)),(-2,(0,1,1,0,0,0)),(1,(1,-1,-1,0,-1,0)),(1,(1,-1,0,0,-1,0)),(1,(1,0,-1,0,-1,-1)),(2,(1,0,-1,0,-1,0)),(7,(1,0,0,0,-1,0))]
def typedRow233 : LPoly := [(2,(1,0,1,0,-1,0)),(2,(1,1,-1,0,-1,-1)),(4,(1,1,0,0,-1,-1))]
def typedRow234 : LPoly := (typedRow232++typedRow233)
def SixDet13S4_3_4_6_7_8_9_10Val : UPoly := [(1,typedRow224),(2,typedRow225),(3,typedRow226),(4,typedRow227),(5,typedRow228),(6,typedRow231),(7,typedRow234)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet13S4_3_4_6_7_8_9_10 : detFuel 7 SixDet13M [3, 4, 6, 7, 8, 9, 10] 4 = SixDet13S4_3_4_6_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (1, 0, 0, 0, 0, 0)) (detFuel 6 SixDet13M [4, 6, 7, 8, 9, 10] 5)) (addUP (negUP (mulEntry (Entry.diag 3) (detFuel 6 SixDet13M [3, 6, 7, 8, 9, 10] 5))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet13M [3, 4, 7, 8, 9, 10] 5)) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet13M [3, 4, 6, 7, 9, 10] 5)) ([])))) = SixDet13S4_3_4_6_7_8_9_10Val
  rw [SixDet13S5_4_6_7_8_9_10, SixDet13S5_3_6_7_8_9_10, SixDet13S5_3_4_7_8_9_10, SixDet13S5_3_4_6_7_9_10]
  all_goals decide +kernel

def typedRow235 : LPoly := [(1,(1,0,0,0,0,0))]
def typedRow236 : LPoly := [(14,(1,0,0,0,0,0))]
def typedRow237 : LPoly := [(1,(0,0,0,0,1,0)),(72,(1,0,0,0,0,0)),(1,(1,1,0,0,0,0))]
def typedRow238 : LPoly := [(9,(0,0,0,0,1,0)),(-1,(0,1,0,0,1,0)),(1,(1,-1,0,0,0,1)),(1,(1,0,-1,0,0,0)),(169,(1,0,0,0,0,0)),(1,(1,0,1,0,0,0)),(1,(1,1,0,0,0,-1)),(8,(1,1,0,0,0,0))]
def typedRow239 : LPoly := [(1,(0,-1,0,0,1,1)),(25,(0,0,0,0,1,0)),(1,(0,0,0,0,1,1)),(-5,(0,1,0,0,1,0)),(5,(1,-1,0,0,0,1)),(5,(1,0,-1,0,0,0)),(183,(1,0,0,0,0,0)),(1,(1,0,0,0,0,1)),(5,(1,0,1,0,0,0)),(5,(1,1,0,0,0,-1)),(21,(1,1,0,0,0,0)),(1,(1,1,1,0,0,0))]
def typedRow240 : LPoly := [(4,(0,-1,0,0,1,1)),(1,(0,0,-1,0,1,0)),(23,(0,0,0,0,1,0)),(3,(0,0,0,0,1,1)),(1,(0,0,1,0,1,0)),(-1,(0,0,1,0,1,1)),(-6,(0,1,0,0,1,0)),(-1,(0,1,1,0,1,0)),(7,(1,-1,0,0,0,1)),(1,(1,-1,1,0,0,1)),(5,(1,0,-1,0,0,0)),(83,(1,0,0,0,0,0)),(3,(1,0,0,0,0,1)),(5,(1,0,1,0,0,0)),(-1,(1,0,1,0,0,1)),(1,(1,1,-1,0,0,-1)),(7,(1,1,0,0,0,-1)),(20,(1,1,0,0,0,0)),(4,(1,1,1,0,0,0))]
def typedRow241 : LPoly := [(3,(0,-1,0,0,1,1)),(1,(0,-1,1,0,1,1)),(1,(0,0,-1,0,1,0)),(5,(0,0,0,0,1,0)),(2,(0,0,0,0,1,1)),(1,(0,0,1,0,1,0)),(-2,(0,0,1,0,1,1)),(-1,(0,1,0,0,1,0)),(-1,(0,1,1,0,1,0)),(3,(1,-1,0,0,0,1)),(1,(1,-1,1,0,0,1)),(1,(1,0,-1,0,0,0)),(11,(1,0,0,0,0,0)),(2,(1,0,0,0,0,1)),(1,(1,0,1,0,0,0)),(-1,(1,0,1,0,0,1)),(1,(1,1,-1,0,0,-1)),(3,(1,1,0,0,0,-1)),(5,(1,1,0,0,0,0)),(3,(1,1,1,0,0,0))]
def SixDet13S4_3_5_6_7_8_9_10Val : UPoly := [(1,typedRow235),(2,typedRow236),(3,typedRow237),(4,typedRow238),(5,typedRow239),(6,typedRow240),(7,typedRow241)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet13S4_3_5_6_7_8_9_10 : detFuel 7 SixDet13M [3, 5, 6, 7, 8, 9, 10] 4 = SixDet13S4_3_5_6_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (1, 0, 0, 0, 0, 0)) (detFuel 6 SixDet13M [5, 6, 7, 8, 9, 10] 5)) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet13M [3, 5, 7, 8, 9, 10] 5)) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet13M [3, 5, 6, 7, 9, 10] 5)) ([]))) = SixDet13S4_3_5_6_7_8_9_10Val
  rw [SixDet13S5_5_6_7_8_9_10, SixDet13S5_3_5_7_8_9_10, SixDet13S5_3_5_6_7_9_10]
  all_goals decide +kernel

def typedRow242 : LPoly := [(1,(0,0,0,0,0,0))]
def typedRow243 : LPoly := [(18,(0,0,0,0,0,0))]
def typedRow244 : LPoly := [(127,(0,0,0,0,0,0))]
def typedRow245 : LPoly := [(1,(0,-1,0,0,0,0)),(1,(0,-1,0,0,0,1)),(1,(0,0,-1,0,0,0)),(449,(0,0,0,0,0,0)),(1,(0,0,1,0,0,0)),(1,(0,1,0,0,0,-1)),(1,(0,1,0,0,0,0))]
def typedRow246 : LPoly := [(8,(0,-1,0,0,0,0)),(8,(0,-1,0,0,0,1)),(9,(0,0,-1,0,0,0)),(842,(0,0,0,0,0,0)),(9,(0,0,1,0,0,0)),(8,(0,1,0,0,0,-1)),(8,(0,1,0,0,0,0))]
def typedRow247 : LPoly := [(1,(0,-1,-1,0,0,0)),(21,(0,-1,0,0,0,0)),(21,(0,-1,0,0,0,1)),(1,(0,-1,1,0,0,1)),(26,(0,0,-1,0,0,0)),(1,(0,0,0,0,0,-1)),(815,(0,0,0,0,0,0)),(1,(0,0,0,0,0,1)),(26,(0,0,1,0,0,0)),(1,(0,1,-1,0,0,-1)),(21,(0,1,0,0,0,-1)),(21,(0,1,0,0,0,0)),(1,(0,1,1,0,0,0))]
def typedRow248 : LPoly := [(4,(0,-1,-1,0,0,0)),(20,(0,-1,0,0,0,0)),(21,(0,-1,0,0,0,1)),(4,(0,-1,1,0,0,1)),(-1,(0,0,-1,0,0,-1)),(27,(0,0,-1,0,0,0)),(3,(0,0,0,0,0,-1)),(364,(0,0,0,0,0,0)),(3,(0,0,0,0,0,1)),(27,(0,0,1,0,0,0)),(-1,(0,0,1,0,0,1)),(4,(0,1,-1,0,0,-1)),(21,(0,1,0,0,0,-1)),(20,(0,1,0,0,0,0)),(4,(0,1,1,0,0,0))]
def typedRow249 : LPoly := [(3,(0,-1,-1,0,0,0)),(5,(0,-1,0,0,0,0)),(7,(0,-1,0,0,0,1)),(3,(0,-1,1,0,0,1)),(-1,(0,0,-1,0,0,-1)),(9,(0,0,-1,0,0,0)),(2,(0,0,0,0,0,-1)),(54,(0,0,0,0,0,0)),(2,(0,0,0,0,0,1)),(9,(0,0,1,0,0,0)),(-1,(0,0,1,0,0,1)),(3,(0,1,-1,0,0,-1)),(7,(0,1,0,0,0,-1)),(5,(0,1,0,0,0,0)),(3,(0,1,1,0,0,0))]
def SixDet13S4_4_5_6_7_8_9_10Val : UPoly := [(0,typedRow242),(1,typedRow243),(2,typedRow244),(3,typedRow245),(4,typedRow246),(5,typedRow247),(6,typedRow248),(7,typedRow249)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet13S4_4_5_6_7_8_9_10 : detFuel 7 SixDet13M [4, 5, 6, 7, 8, 9, 10] 4 = SixDet13S4_4_5_6_7_8_9_10Val := by
  change addUP (mulEntry (Entry.diag 3) (detFuel 6 SixDet13M [5, 6, 7, 8, 9, 10] 5)) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet13M [4, 5, 7, 8, 9, 10] 5)) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet13M [4, 5, 6, 7, 9, 10] 5)) ([]))) = SixDet13S4_4_5_6_7_8_9_10Val
  rw [SixDet13S5_5_6_7_8_9_10, SixDet13S5_4_5_7_8_9_10, SixDet13S5_4_5_6_7_9_10]
  all_goals decide +kernel

def SixDet13S3_0_1_2_6_7_8_9_10Val : UPoly := [(3,[(-1,(0,0,0,1,0,0))]),(4,[(-13,(0,0,0,1,0,0))]),(5,[(-60,(0,0,0,1,0,0))]),(6,[(-1,(0,-1,0,1,0,1)),(-1,(0,0,-1,1,0,0)),(-120,(0,0,0,1,0,0)),(-1,(0,0,1,1,0,0)),(-1,(0,1,0,1,0,-1))]),(7,[(-4,(0,-1,0,1,0,1)),(-4,(0,0,-1,1,0,0)),(-99,(0,0,0,1,0,0)),(-4,(0,0,1,1,0,0)),(-4,(0,1,0,1,0,-1))]),(8,[(-3,(0,-1,0,1,0,1)),(-1,(0,-1,1,1,0,1)),(-3,(0,0,-1,1,0,0)),(-25,(0,0,0,1,0,0)),(-3,(0,0,1,1,0,0)),(-1,(0,1,-1,1,0,-1)),(-3,(0,1,0,1,0,-1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet13S3_0_1_2_6_7_8_9_10 : detFuel 8 SixDet13M [0, 1, 2, 6, 7, 8, 9, 10] 3 = SixDet13S3_0_1_2_6_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 7 SixDet13M [1, 2, 6, 7, 8, 9, 10] 4)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 7 SixDet13M [0, 2, 6, 7, 8, 9, 10] 4))) (addUP (mulEntry (Entry.off (0, 0, 0, 1, 0, 0)) (detFuel 7 SixDet13M [0, 1, 6, 7, 8, 9, 10] 4)) (addUP (negUP (mulEntry (Entry.off (-1, 0, 0, 0, 0, 0)) (detFuel 7 SixDet13M [0, 1, 2, 7, 8, 9, 10] 4))) ([])))) = SixDet13S3_0_1_2_6_7_8_9_10Val
  rw [SixDet13S4_1_2_6_7_8_9_10, SixDet13S4_0_2_6_7_8_9_10, SixDet13S4_0_1_6_7_8_9_10, SixDet13S4_0_1_2_7_8_9_10]
  all_goals decide +kernel

def typedRow250 : LPoly := [(-1,(0,0,0,0,0,0))]
def typedRow251 : LPoly := [(-13,(0,0,0,0,0,0)),(1,(1,0,0,0,-1,0))]
def typedRow252 : LPoly := [(-60,(0,0,0,0,0,0)),(9,(1,0,0,0,-1,0))]
def typedRow253 : LPoly := [(-1,(0,-1,0,0,0,1)),(-1,(0,0,-1,0,0,0)),(-120,(0,0,0,0,0,0)),(-1,(0,0,1,0,0,0)),(-1,(0,1,0,0,0,-1)),(25,(1,0,0,0,-1,0)),(1,(1,1,0,0,-1,-1))]
def typedRow254 : LPoly := [(-4,(0,-1,0,0,0,1)),(-4,(0,0,-1,0,0,0)),(-99,(0,0,0,0,0,0)),(-4,(0,0,1,0,0,0)),(-4,(0,1,0,0,0,-1)),(1,(1,0,-1,0,-1,0)),(23,(1,0,0,0,-1,0)),(1,(1,0,1,0,-1,0)),(4,(1,1,0,0,-1,-1))]
def typedRow255 : LPoly := [(-3,(0,-1,0,0,0,1)),(-1,(0,-1,1,0,0,1)),(-3,(0,0,-1,0,0,0)),(-25,(0,0,0,0,0,0)),(-3,(0,0,1,0,0,0)),(-1,(0,1,-1,0,0,-1)),(-3,(0,1,0,0,0,-1)),(1,(1,0,-1,0,-1,0)),(5,(1,0,0,0,-1,0)),(1,(1,0,1,0,-1,0)),(1,(1,1,-1,0,-1,-1)),(3,(1,1,0,0,-1,-1))]
def SixDet13S3_0_1_3_6_7_8_9_10Val : UPoly := [(3,typedRow250),(4,typedRow251),(5,typedRow252),(6,typedRow253),(7,typedRow254),(8,typedRow255)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet13S3_0_1_3_6_7_8_9_10 : detFuel 8 SixDet13M [0, 1, 3, 6, 7, 8, 9, 10] 3 = SixDet13S3_0_1_3_6_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 7 SixDet13M [1, 3, 6, 7, 8, 9, 10] 4)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 7 SixDet13M [0, 3, 6, 7, 8, 9, 10] 4))) (addUP (mulEntry (Entry.diag 3) (detFuel 7 SixDet13M [0, 1, 6, 7, 8, 9, 10] 4)) (addUP (negUP (mulEntry (Entry.off (-1, 0, 0, 0, 0, 0)) (detFuel 7 SixDet13M [0, 1, 3, 7, 8, 9, 10] 4))) ([])))) = SixDet13S3_0_1_3_6_7_8_9_10Val
  rw [SixDet13S4_1_3_6_7_8_9_10, SixDet13S4_0_3_6_7_8_9_10, SixDet13S4_0_1_6_7_8_9_10, SixDet13S4_0_1_3_7_8_9_10]
  all_goals decide +kernel

def SixDet13S3_0_1_4_6_7_8_9_10Val : UPoly := [(4,[(1,(0,0,0,0,-1,0))]),(5,[(-1,(0,-1,0,0,-1,0)),(9,(0,0,0,0,-1,0))]),(6,[(-5,(0,-1,0,0,-1,0)),(1,(0,0,0,0,-1,-1)),(25,(0,0,0,0,-1,0)),(1,(0,1,0,0,-1,-1))]),(7,[(-1,(0,-1,-1,0,-1,0)),(-6,(0,-1,0,0,-1,0)),(-1,(0,0,-1,0,-1,-1)),(1,(0,0,-1,0,-1,0)),(3,(0,0,0,0,-1,-1)),(23,(0,0,0,0,-1,0)),(1,(0,0,1,0,-1,0)),(4,(0,1,0,0,-1,-1))]),(8,[(-1,(0,-1,-1,0,-1,0)),(-1,(0,-1,0,0,-1,0)),(-2,(0,0,-1,0,-1,-1)),(1,(0,0,-1,0,-1,0)),(2,(0,0,0,0,-1,-1)),(5,(0,0,0,0,-1,0)),(1,(0,0,1,0,-1,0)),(1,(0,1,-1,0,-1,-1)),(3,(0,1,0,0,-1,-1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet13S3_0_1_4_6_7_8_9_10 : detFuel 8 SixDet13M [0, 1, 4, 6, 7, 8, 9, 10] 3 = SixDet13S3_0_1_4_6_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 7 SixDet13M [1, 4, 6, 7, 8, 9, 10] 4)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 7 SixDet13M [0, 4, 6, 7, 8, 9, 10] 4))) (addUP (mulEntry (Entry.off (-1, 0, 0, 0, 0, 0)) (detFuel 7 SixDet13M [0, 1, 6, 7, 8, 9, 10] 4)) (addUP (negUP (mulEntry (Entry.off (-1, 0, 0, 0, 0, 0)) (detFuel 7 SixDet13M [0, 1, 4, 7, 8, 9, 10] 4))) ([])))) = SixDet13S3_0_1_4_6_7_8_9_10Val
  rw [SixDet13S4_1_4_6_7_8_9_10, SixDet13S4_0_4_6_7_8_9_10, SixDet13S4_0_1_6_7_8_9_10, SixDet13S4_0_1_4_7_8_9_10]
  all_goals decide +kernel

def SixDet13S3_0_1_5_6_7_8_9_10Val : UPoly := [(2,[(-1,(0,0,0,0,0,0))]),(3,[(-15,(0,0,0,0,0,0))]),(4,[(-84,(0,0,0,0,0,0))]),(5,[(-1,(0,-1,0,0,0,1)),(-1,(0,0,-1,0,0,0)),(-221,(0,0,0,0,0,0)),(-1,(0,0,1,0,0,0)),(-1,(0,1,0,0,0,-1))]),(6,[(-5,(0,-1,0,0,0,1)),(-6,(0,0,-1,0,0,0)),(-282,(0,0,0,0,0,0)),(-6,(0,0,1,0,0,0)),(-5,(0,1,0,0,0,-1))]),(7,[(-7,(0,-1,0,0,0,1)),(-1,(0,-1,1,0,0,1)),(-9,(0,0,-1,0,0,0)),(-162,(0,0,0,0,0,0)),(-9,(0,0,1,0,0,0)),(-1,(0,1,-1,0,0,-1)),(-7,(0,1,0,0,0,-1))]),(8,[(-3,(0,-1,0,0,0,1)),(-1,(0,-1,1,0,0,1)),(-4,(0,0,-1,0,0,0)),(-31,(0,0,0,0,0,0)),(-4,(0,0,1,0,0,0)),(-1,(0,1,-1,0,0,-1)),(-3,(0,1,0,0,0,-1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet13S3_0_1_5_6_7_8_9_10 : detFuel 8 SixDet13M [0, 1, 5, 6, 7, 8, 9, 10] 3 = SixDet13S3_0_1_5_6_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 7 SixDet13M [1, 5, 6, 7, 8, 9, 10] 4)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 7 SixDet13M [0, 5, 6, 7, 8, 9, 10] 4))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 7 SixDet13M [0, 1, 6, 7, 8, 9, 10] 4)) (addUP (negUP (mulEntry (Entry.off (-1, 0, 0, 0, 0, 0)) (detFuel 7 SixDet13M [0, 1, 5, 7, 8, 9, 10] 4))) ([])))) = SixDet13S3_0_1_5_6_7_8_9_10Val
  rw [SixDet13S4_1_5_6_7_8_9_10, SixDet13S4_0_5_6_7_8_9_10, SixDet13S4_0_1_6_7_8_9_10, SixDet13S4_0_1_5_7_8_9_10]
  all_goals decide +kernel

def typedRow256 : LPoly := [(1,(0,0,0,1,0,0))]
def typedRow257 : LPoly := [(15,(0,0,0,1,0,0)),(-1,(1,0,0,1,0,0))]
def typedRow258 : LPoly := [(85,(0,0,0,1,0,0)),(1,(1,0,0,1,-1,0)),(-12,(1,0,0,1,0,0))]
def typedRow259 : LPoly := [(1,(0,-1,0,1,0,1)),(1,(0,0,-1,1,0,0)),(230,(0,0,0,1,0,0)),(1,(0,0,1,1,0,0)),(1,(0,1,0,1,0,-1)),(9,(1,0,0,1,-1,0)),(-50,(1,0,0,1,0,0)),(-1,(1,1,0,1,0,0))]
def typedRow260 : LPoly := [(6,(0,-1,0,1,0,1)),(6,(0,0,-1,1,0,0)),(306,(0,0,0,1,0,0)),(6,(0,0,1,1,0,0)),(6,(0,1,0,1,0,-1)),(-1,(1,-1,0,1,0,1)),(-1,(1,0,-1,1,0,0)),(25,(1,0,0,1,-1,0)),(-87,(1,0,0,1,0,0)),(-1,(1,0,1,1,0,0)),(1,(1,1,0,1,-1,-1)),(-1,(1,1,0,1,0,-1)),(-6,(1,1,0,1,0,0))]
def typedRow261 : LPoly := [(11,(0,-1,0,1,0,1)),(1,(0,-1,1,1,0,1)),(10,(0,0,-1,1,0,0)),(182,(0,0,0,1,0,0)),(10,(0,0,1,1,0,0)),(1,(0,1,-1,1,0,-1)),(11,(0,1,0,1,0,-1)),(-4,(1,-1,0,1,0,1)),(1,(1,0,-1,1,-1,0)),(-3,(1,0,-1,1,0,0)),(23,(1,0,0,1,-1,0)),(-58,(1,0,0,1,0,0)),(-1,(1,0,0,1,0,1)),(1,(1,0,1,1,-1,0)),(-3,(1,0,1,1,0,0)),(4,(1,1,0,1,-1,-1)),(-4,(1,1,0,1,0,-1)),(-10,(1,1,0,1,0,0)),(-1,(1,1,1,1,0,0))]
def typedRow262 : LPoly := [(6,(0,-1,0,1,0,1)),(2,(0,-1,1,1,0,1)),(4,(0,0,-1,1,0,0)),(35,(0,0,0,1,0,0)),(4,(0,0,1,1,0,0)),(2,(0,1,-1,1,0,-1)),(6,(0,1,0,1,0,-1)),(-3,(1,-1,0,1,0,1)),(-1,(1,-1,1,1,0,1)),(1,(1,0,-1,1,-1,0)),(-1,(1,0,-1,1,0,0)),(5,(1,0,0,1,-1,0)),(-10,(1,0,0,1,0,0)),(-2,(1,0,0,1,0,1)),(1,(1,0,1,1,-1,0)),(-1,(1,0,1,1,0,0)),(1,(1,0,1,1,0,1)),(1,(1,1,-1,1,-1,-1)),(-1,(1,1,-1,1,0,-1)),(3,(1,1,0,1,-1,-1))]
def typedRow263 : LPoly := [(-3,(1,1,0,1,0,-1)),(-4,(1,1,0,1,0,0)),(-2,(1,1,1,1,0,0))]
def typedRow264 : LPoly := (typedRow262++typedRow263)
def SixDet13S3_0_2_3_6_7_8_9_10Val : UPoly := [(2,typedRow256),(3,typedRow257),(4,typedRow258),(5,typedRow259),(6,typedRow260),(7,typedRow261),(8,typedRow264)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet13S3_0_2_3_6_7_8_9_10 : detFuel 8 SixDet13M [0, 2, 3, 6, 7, 8, 9, 10] 3 = SixDet13S3_0_2_3_6_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 7 SixDet13M [2, 3, 6, 7, 8, 9, 10] 4)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 1, 0, 0)) (detFuel 7 SixDet13M [0, 3, 6, 7, 8, 9, 10] 4))) (addUP (mulEntry (Entry.diag 3) (detFuel 7 SixDet13M [0, 2, 6, 7, 8, 9, 10] 4)) (addUP (negUP (mulEntry (Entry.off (-1, 0, 0, 0, 0, 0)) (detFuel 7 SixDet13M [0, 2, 3, 7, 8, 9, 10] 4))) ([])))) = SixDet13S3_0_2_3_6_7_8_9_10Val
  rw [SixDet13S4_2_3_6_7_8_9_10, SixDet13S4_0_3_6_7_8_9_10, SixDet13S4_0_2_6_7_8_9_10, SixDet13S4_0_2_3_7_8_9_10]
  all_goals decide +kernel

def typedRow265 : LPoly := [(-1,(0,0,0,1,0,0))]
def typedRow266 : LPoly := [(1,(-1,0,0,1,0,0)),(-16,(0,0,0,1,0,0))]
def typedRow267 : LPoly := [(12,(-1,0,0,1,0,0)),(1,(0,0,0,1,-1,0)),(-97,(0,0,0,1,0,0))]
def typedRow268 : LPoly := [(1,(-1,-1,0,1,0,0)),(50,(-1,0,0,1,0,0)),(-1,(0,-1,0,1,-1,0)),(-1,(0,-1,0,1,0,0)),(-1,(0,-1,0,1,0,1)),(-1,(0,0,-1,1,0,0)),(9,(0,0,0,1,-1,0)),(-280,(0,0,0,1,0,0)),(-1,(0,0,1,1,0,0)),(-1,(0,1,0,1,0,-1)),(-1,(0,1,0,1,0,0))]
def typedRow269 : LPoly := [(6,(-1,-1,0,1,0,0)),(1,(-1,-1,0,1,0,1)),(1,(-1,0,-1,1,0,0)),(87,(-1,0,0,1,0,0)),(1,(-1,0,1,1,0,0)),(1,(-1,1,0,1,0,-1)),(-5,(0,-1,0,1,-1,0)),(-6,(0,-1,0,1,0,0)),(-7,(0,-1,0,1,0,1)),(-7,(0,0,-1,1,0,0)),(1,(0,0,0,1,-1,-1)),(25,(0,0,0,1,-1,0)),(-393,(0,0,0,1,0,0)),(-7,(0,0,1,1,0,0)),(1,(0,1,0,1,-1,-1)),(-7,(0,1,0,1,0,-1)),(-6,(0,1,0,1,0,0))]
def typedRow270 : LPoly := [(1,(-1,-1,-1,1,0,0)),(10,(-1,-1,0,1,0,0)),(4,(-1,-1,0,1,0,1)),(3,(-1,0,-1,1,0,0)),(1,(-1,0,0,1,0,-1)),(58,(-1,0,0,1,0,0)),(3,(-1,0,1,1,0,0)),(4,(-1,1,0,1,0,-1)),(-1,(0,-1,-1,1,-1,0)),(-1,(0,-1,-1,1,0,0)),(-6,(0,-1,0,1,-1,0)),(-10,(0,-1,0,1,0,0)),(-14,(0,-1,0,1,0,1)),(-1,(0,-1,1,1,0,1)),(-1,(0,0,-1,1,-1,-1)),(1,(0,0,-1,1,-1,0)),(-14,(0,0,-1,1,0,0)),(3,(0,0,0,1,-1,-1)),(23,(0,0,0,1,-1,0)),(-1,(0,0,0,1,0,-1))]
def typedRow271 : LPoly := [(-240,(0,0,0,1,0,0)),(-1,(0,0,0,1,0,1)),(1,(0,0,1,1,-1,0)),(-14,(0,0,1,1,0,0)),(-1,(0,1,-1,1,0,-1)),(4,(0,1,0,1,-1,-1)),(-14,(0,1,0,1,0,-1)),(-10,(0,1,0,1,0,0)),(-1,(0,1,1,1,0,0))]
def typedRow272 : LPoly := (typedRow270++typedRow271)
def typedRow273 : LPoly := [(2,(-1,-1,-1,1,0,0)),(4,(-1,-1,0,1,0,0)),(3,(-1,-1,0,1,0,1)),(1,(-1,-1,1,1,0,1)),(-1,(-1,0,-1,1,0,-1)),(1,(-1,0,-1,1,0,0)),(2,(-1,0,0,1,0,-1)),(10,(-1,0,0,1,0,0)),(1,(-1,0,1,1,0,0)),(1,(-1,1,-1,1,0,-1)),(3,(-1,1,0,1,0,-1)),(-1,(0,-1,-1,1,-1,0)),(-2,(0,-1,-1,1,0,0)),(-1,(0,-1,0,1,-1,0)),(-4,(0,-1,0,1,0,0)),(-7,(0,-1,0,1,0,1)),(-3,(0,-1,1,1,0,1)),(-2,(0,0,-1,1,-1,-1)),(1,(0,0,-1,1,-1,0)),(1,(0,0,-1,1,0,-1))]
def typedRow274 : LPoly := [(-7,(0,0,-1,1,0,0)),(2,(0,0,0,1,-1,-1)),(5,(0,0,0,1,-1,0)),(-2,(0,0,0,1,0,-1)),(-45,(0,0,0,1,0,0)),(-2,(0,0,0,1,0,1)),(1,(0,0,1,1,-1,0)),(-7,(0,0,1,1,0,0)),(1,(0,0,1,1,0,1)),(1,(0,1,-1,1,-1,-1)),(-3,(0,1,-1,1,0,-1)),(3,(0,1,0,1,-1,-1)),(-7,(0,1,0,1,0,-1)),(-4,(0,1,0,1,0,0)),(-2,(0,1,1,1,0,0))]
def typedRow275 : LPoly := (typedRow273++typedRow274)
def SixDet13S3_0_2_4_6_7_8_9_10Val : UPoly := [(2,typedRow265),(3,typedRow266),(4,typedRow267),(5,typedRow268),(6,typedRow269),(7,typedRow272),(8,typedRow275)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet13S3_0_2_4_6_7_8_9_10 : detFuel 8 SixDet13M [0, 2, 4, 6, 7, 8, 9, 10] 3 = SixDet13S3_0_2_4_6_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 7 SixDet13M [2, 4, 6, 7, 8, 9, 10] 4)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 1, 0, 0)) (detFuel 7 SixDet13M [0, 4, 6, 7, 8, 9, 10] 4))) (addUP (mulEntry (Entry.off (-1, 0, 0, 0, 0, 0)) (detFuel 7 SixDet13M [0, 2, 6, 7, 8, 9, 10] 4)) (addUP (negUP (mulEntry (Entry.off (-1, 0, 0, 0, 0, 0)) (detFuel 7 SixDet13M [0, 2, 4, 7, 8, 9, 10] 4))) ([])))) = SixDet13S3_0_2_4_6_7_8_9_10Val
  rw [SixDet13S4_2_4_6_7_8_9_10, SixDet13S4_0_4_6_7_8_9_10, SixDet13S4_0_2_6_7_8_9_10, SixDet13S4_0_2_4_7_8_9_10]
  all_goals decide +kernel

def typedRow276 : LPoly := [(-1,(0,0,0,1,0,0))]
def typedRow277 : LPoly := [(-14,(0,0,0,1,0,0))]
def typedRow278 : LPoly := [(-1,(-1,0,0,1,1,0)),(-71,(0,0,0,1,0,0)),(1,(0,0,0,1,1,0))]
def typedRow279 : LPoly := [(-9,(-1,0,0,1,1,0)),(-1,(0,-1,0,1,0,1)),(-1,(0,0,-1,1,0,0)),(-161,(0,0,0,1,0,0)),(9,(0,0,0,1,1,0)),(-1,(0,0,1,1,0,0)),(-1,(0,1,0,1,0,-1)),(-1,(0,1,0,1,1,0))]
def typedRow280 : LPoly := [(-1,(-1,-1,0,1,1,1)),(-25,(-1,0,0,1,1,0)),(-4,(0,-1,0,1,0,1)),(1,(0,-1,0,1,1,1)),(-5,(0,0,-1,1,0,0)),(-162,(0,0,0,1,0,0)),(25,(0,0,0,1,1,0)),(1,(0,0,0,1,1,1)),(-5,(0,0,1,1,0,0)),(-4,(0,1,0,1,0,-1)),(-5,(0,1,0,1,1,0))]
def typedRow281 : LPoly := [(-4,(-1,-1,0,1,1,1)),(-1,(-1,0,-1,1,1,0)),(-23,(-1,0,0,1,1,0)),(-1,(-1,0,1,1,1,0)),(-3,(0,-1,0,1,0,1)),(4,(0,-1,0,1,1,1)),(-1,(0,-1,1,1,0,1)),(-5,(0,0,-1,1,0,0)),(1,(0,0,-1,1,1,0)),(-63,(0,0,0,1,0,0)),(23,(0,0,0,1,1,0)),(3,(0,0,0,1,1,1)),(-5,(0,0,1,1,0,0)),(1,(0,0,1,1,1,0)),(-1,(0,0,1,1,1,1)),(-1,(0,1,-1,1,0,-1)),(-3,(0,1,0,1,0,-1)),(-6,(0,1,0,1,1,0)),(-1,(0,1,1,1,1,0))]
def typedRow282 : LPoly := [(-3,(-1,-1,0,1,1,1)),(-1,(-1,-1,1,1,1,1)),(-1,(-1,0,-1,1,1,0)),(-5,(-1,0,0,1,1,0)),(-1,(-1,0,1,1,1,0)),(3,(0,-1,0,1,1,1)),(1,(0,-1,1,1,1,1)),(-1,(0,0,-1,1,0,0)),(1,(0,0,-1,1,1,0)),(-6,(0,0,0,1,0,0)),(5,(0,0,0,1,1,0)),(2,(0,0,0,1,1,1)),(-1,(0,0,1,1,0,0)),(1,(0,0,1,1,1,0)),(-2,(0,0,1,1,1,1)),(-1,(0,1,0,1,1,0)),(-1,(0,1,1,1,1,0))]
def SixDet13S3_0_2_5_6_7_8_9_10Val : UPoly := [(2,typedRow276),(3,typedRow277),(4,typedRow278),(5,typedRow279),(6,typedRow280),(7,typedRow281),(8,typedRow282)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet13S3_0_2_5_6_7_8_9_10 : detFuel 8 SixDet13M [0, 2, 5, 6, 7, 8, 9, 10] 3 = SixDet13S3_0_2_5_6_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 7 SixDet13M [2, 5, 6, 7, 8, 9, 10] 4)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 1, 0, 0)) (detFuel 7 SixDet13M [0, 5, 6, 7, 8, 9, 10] 4))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 7 SixDet13M [0, 2, 6, 7, 8, 9, 10] 4)) (addUP (negUP (mulEntry (Entry.off (-1, 0, 0, 0, 0, 0)) (detFuel 7 SixDet13M [0, 2, 5, 7, 8, 9, 10] 4))) ([])))) = SixDet13S3_0_2_5_6_7_8_9_10Val
  rw [SixDet13S4_2_5_6_7_8_9_10, SixDet13S4_0_5_6_7_8_9_10, SixDet13S4_0_2_6_7_8_9_10, SixDet13S4_0_2_5_7_8_9_10]
  all_goals decide +kernel

def typedRow283 : LPoly := [(-1,(0,0,0,0,0,0))]
def typedRow284 : LPoly := [(1,(-1,0,0,0,0,0)),(1,(0,0,0,0,-1,0)),(-16,(0,0,0,0,0,0)),(1,(1,0,0,0,-1,0))]
def typedRow285 : LPoly := [(12,(-1,0,0,0,0,0)),(-1,(0,-1,0,0,-1,0)),(11,(0,0,0,0,-1,0)),(-97,(0,0,0,0,0,0)),(11,(1,0,0,0,-1,0))]
def typedRow286 : LPoly := [(1,(-1,-1,0,0,0,0)),(50,(-1,0,0,0,0,0)),(-8,(0,-1,0,0,-1,0)),(-1,(0,-1,0,0,0,0)),(-1,(0,-1,0,0,0,1)),(-1,(0,0,-1,0,0,0)),(1,(0,0,0,0,-1,-1)),(43,(0,0,0,0,-1,0)),(-280,(0,0,0,0,0,0)),(-1,(0,0,1,0,0,0)),(1,(0,1,0,0,-1,-1)),(-1,(0,1,0,0,0,-1)),(-1,(0,1,0,0,0,0)),(1,(1,-1,0,0,-1,0)),(42,(1,0,0,0,-1,0)),(1,(1,1,0,0,-1,-1))]
def typedRow287 : LPoly := [(6,(-1,-1,0,0,0,0)),(1,(-1,-1,0,0,0,1)),(1,(-1,0,-1,0,0,0)),(87,(-1,0,0,0,0,0)),(1,(-1,0,1,0,0,0)),(1,(-1,1,0,0,0,-1)),(-1,(0,-1,-1,0,-1,0)),(-21,(0,-1,0,0,-1,0)),(-6,(0,-1,0,0,0,0)),(-7,(0,-1,0,0,0,1)),(-1,(0,0,-1,0,-1,-1)),(1,(0,0,-1,0,-1,0)),(-7,(0,0,-1,0,0,0)),(6,(0,0,0,0,-1,-1)),(73,(0,0,0,0,-1,0)),(-393,(0,0,0,0,0,0)),(1,(0,0,1,0,-1,0)),(-7,(0,0,1,0,0,0)),(6,(0,1,0,0,-1,-1)),(-7,(0,1,0,0,0,-1))]
def typedRow288 : LPoly := [(-6,(0,1,0,0,0,0)),(5,(1,-1,0,0,-1,0)),(1,(1,0,-1,0,-1,0)),(-1,(1,0,0,0,-1,-1)),(67,(1,0,0,0,-1,0)),(1,(1,0,1,0,-1,0)),(6,(1,1,0,0,-1,-1))]
def typedRow289 : LPoly := (typedRow287++typedRow288)
def typedRow290 : LPoly := [(1,(-1,-1,-1,0,0,0)),(10,(-1,-1,0,0,0,0)),(4,(-1,-1,0,0,0,1)),(3,(-1,0,-1,0,0,0)),(1,(-1,0,0,0,0,-1)),(58,(-1,0,0,0,0,0)),(3,(-1,0,1,0,0,0)),(4,(-1,1,0,0,0,-1)),(-4,(0,-1,-1,0,-1,0)),(-1,(0,-1,-1,0,0,0)),(-19,(0,-1,0,0,-1,0)),(-10,(0,-1,0,0,0,0)),(-14,(0,-1,0,0,0,1)),(-1,(0,-1,1,0,0,1)),(-5,(0,0,-1,0,-1,-1)),(3,(0,0,-1,0,-1,0)),(-14,(0,0,-1,0,0,0)),(10,(0,0,0,0,-1,-1)),(51,(0,0,0,0,-1,0)),(-1,(0,0,0,0,0,-1))]
def typedRow291 : LPoly := [(-240,(0,0,0,0,0,0)),(-1,(0,0,0,0,0,1)),(3,(0,0,1,0,-1,0)),(-14,(0,0,1,0,0,0)),(1,(0,1,-1,0,-1,-1)),(-1,(0,1,-1,0,0,-1)),(11,(0,1,0,0,-1,-1)),(-14,(0,1,0,0,0,-1)),(-10,(0,1,0,0,0,0)),(-1,(0,1,1,0,0,0)),(1,(1,-1,-1,0,-1,0)),(6,(1,-1,0,0,-1,0)),(1,(1,0,-1,0,-1,-1)),(3,(1,0,-1,0,-1,0)),(-2,(1,0,0,0,-1,-1)),(42,(1,0,0,0,-1,0)),(3,(1,0,1,0,-1,0)),(1,(1,1,-1,0,-1,-1)),(10,(1,1,0,0,-1,-1))]
def typedRow292 : LPoly := (typedRow290++typedRow291)
def typedRow293 : LPoly := [(2,(-1,-1,-1,0,0,0)),(4,(-1,-1,0,0,0,0)),(3,(-1,-1,0,0,0,1)),(1,(-1,-1,1,0,0,1)),(-1,(-1,0,-1,0,0,-1)),(1,(-1,0,-1,0,0,0)),(2,(-1,0,0,0,0,-1)),(10,(-1,0,0,0,0,0)),(1,(-1,0,1,0,0,0)),(1,(-1,1,-1,0,0,-1)),(3,(-1,1,0,0,0,-1)),(-3,(0,-1,-1,0,-1,0)),(-2,(0,-1,-1,0,0,0)),(-3,(0,-1,0,0,-1,0)),(-4,(0,-1,0,0,0,0)),(-7,(0,-1,0,0,0,1)),(-3,(0,-1,1,0,0,1)),(-5,(0,0,-1,0,-1,-1)),(2,(0,0,-1,0,-1,0)),(1,(0,0,-1,0,0,-1))]
def typedRow294 : LPoly := [(-7,(0,0,-1,0,0,0)),(4,(0,0,0,0,-1,-1)),(10,(0,0,0,0,-1,0)),(-2,(0,0,0,0,0,-1)),(-45,(0,0,0,0,0,0)),(-2,(0,0,0,0,0,1)),(2,(0,0,1,0,-1,0)),(-7,(0,0,1,0,0,0)),(1,(0,0,1,0,0,1)),(2,(0,1,-1,0,-1,-1)),(-3,(0,1,-1,0,0,-1)),(6,(0,1,0,0,-1,-1)),(-7,(0,1,0,0,0,-1)),(-4,(0,1,0,0,0,0)),(-2,(0,1,1,0,0,0)),(1,(1,-1,-1,0,-1,0)),(1,(1,-1,0,0,-1,0)),(1,(1,0,-1,0,-1,-1)),(2,(1,0,-1,0,-1,0)),(7,(1,0,0,0,-1,0))]
def typedRow295 : LPoly := [(2,(1,0,1,0,-1,0)),(2,(1,1,-1,0,-1,-1)),(4,(1,1,0,0,-1,-1))]
def typedRow296 : LPoly := (typedRow293++(typedRow294++typedRow295))
def SixDet13S3_0_3_4_6_7_8_9_10Val : UPoly := [(2,typedRow283),(3,typedRow284),(4,typedRow285),(5,typedRow286),(6,typedRow289),(7,typedRow292),(8,typedRow296)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet13S3_0_3_4_6_7_8_9_10 : detFuel 8 SixDet13M [0, 3, 4, 6, 7, 8, 9, 10] 3 = SixDet13S3_0_3_4_6_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 7 SixDet13M [3, 4, 6, 7, 8, 9, 10] 4)) (addUP (negUP (mulEntry (Entry.diag 3) (detFuel 7 SixDet13M [0, 4, 6, 7, 8, 9, 10] 4))) (addUP (mulEntry (Entry.off (-1, 0, 0, 0, 0, 0)) (detFuel 7 SixDet13M [0, 3, 6, 7, 8, 9, 10] 4)) (addUP (negUP (mulEntry (Entry.off (-1, 0, 0, 0, 0, 0)) (detFuel 7 SixDet13M [0, 3, 4, 7, 8, 9, 10] 4))) ([])))) = SixDet13S3_0_3_4_6_7_8_9_10Val
  rw [SixDet13S4_3_4_6_7_8_9_10, SixDet13S4_0_4_6_7_8_9_10, SixDet13S4_0_3_6_7_8_9_10, SixDet13S4_0_3_4_7_8_9_10]
  all_goals decide +kernel

def typedRow297 : LPoly := [(-1,(0,0,0,0,0,0))]
def typedRow298 : LPoly := [(-18,(0,0,0,0,0,0)),(1,(1,0,0,0,0,0))]
def typedRow299 : LPoly := [(-127,(0,0,0,0,0,0)),(14,(1,0,0,0,0,0))]
def typedRow300 : LPoly := [(-1,(-1,0,0,0,1,0)),(-1,(0,-1,0,0,0,1)),(-1,(0,0,-1,0,0,0)),(-448,(0,0,0,0,0,0)),(1,(0,0,0,0,1,0)),(-1,(0,0,1,0,0,0)),(-1,(0,1,0,0,0,-1)),(-1,(1,0,0,0,-1,0)),(72,(1,0,0,0,0,0)),(1,(1,1,0,0,0,0))]
def typedRow301 : LPoly := [(-9,(-1,0,0,0,1,0)),(-8,(0,-1,0,0,0,1)),(-9,(0,0,-1,0,0,0)),(-833,(0,0,0,0,0,0)),(9,(0,0,0,0,1,0)),(-9,(0,0,1,0,0,0)),(-8,(0,1,0,0,0,-1)),(-1,(0,1,0,0,1,0)),(1,(1,-1,0,0,0,1)),(1,(1,0,-1,0,0,0)),(-9,(1,0,0,0,-1,0)),(169,(1,0,0,0,0,0)),(1,(1,0,1,0,0,0)),(1,(1,1,0,0,0,-1)),(8,(1,1,0,0,0,0))]
def typedRow302 : LPoly := [(-1,(-1,-1,0,0,1,1)),(-25,(-1,0,0,0,1,0)),(-21,(0,-1,0,0,0,1)),(1,(0,-1,0,0,1,1)),(-1,(0,-1,1,0,0,1)),(-25,(0,0,-1,0,0,0)),(-789,(0,0,0,0,0,0)),(25,(0,0,0,0,1,0)),(1,(0,0,0,0,1,1)),(-25,(0,0,1,0,0,0)),(-1,(0,1,-1,0,0,-1)),(-21,(0,1,0,0,0,-1)),(-5,(0,1,0,0,1,0)),(5,(1,-1,0,0,0,1)),(5,(1,0,-1,0,0,0)),(-25,(1,0,0,0,-1,0)),(183,(1,0,0,0,0,0)),(1,(1,0,0,0,0,1)),(5,(1,0,1,0,0,0)),(-1,(1,1,0,0,-1,-1))]
def typedRow303 : LPoly := [(5,(1,1,0,0,0,-1)),(21,(1,1,0,0,0,0)),(1,(1,1,1,0,0,0))]
def typedRow304 : LPoly := (typedRow302++typedRow303)
def typedRow305 : LPoly := [(-4,(-1,-1,0,0,1,1)),(-1,(-1,0,-1,0,1,0)),(-23,(-1,0,0,0,1,0)),(-1,(-1,0,1,0,1,0)),(-20,(0,-1,0,0,0,1)),(4,(0,-1,0,0,1,1)),(-4,(0,-1,1,0,0,1)),(-23,(0,0,-1,0,0,0)),(1,(0,0,-1,0,1,0)),(-339,(0,0,0,0,0,0)),(23,(0,0,0,0,1,0)),(3,(0,0,0,0,1,1)),(-23,(0,0,1,0,0,0)),(1,(0,0,1,0,1,0)),(-1,(0,0,1,0,1,1)),(-4,(0,1,-1,0,0,-1)),(-20,(0,1,0,0,0,-1)),(-6,(0,1,0,0,1,0)),(-1,(0,1,1,0,1,0)),(7,(1,-1,0,0,0,1))]
def typedRow306 : LPoly := [(1,(1,-1,1,0,0,1)),(-1,(1,0,-1,0,-1,0)),(5,(1,0,-1,0,0,0)),(-23,(1,0,0,0,-1,0)),(83,(1,0,0,0,0,0)),(3,(1,0,0,0,0,1)),(-1,(1,0,1,0,-1,0)),(5,(1,0,1,0,0,0)),(-1,(1,0,1,0,0,1)),(1,(1,1,-1,0,0,-1)),(-4,(1,1,0,0,-1,-1)),(7,(1,1,0,0,0,-1)),(20,(1,1,0,0,0,0)),(4,(1,1,1,0,0,0))]
def typedRow307 : LPoly := (typedRow305++typedRow306)
def typedRow308 : LPoly := [(-3,(-1,-1,0,0,1,1)),(-1,(-1,-1,1,0,1,1)),(-1,(-1,0,-1,0,1,0)),(-5,(-1,0,0,0,1,0)),(-1,(-1,0,1,0,1,0)),(-6,(0,-1,0,0,0,1)),(3,(0,-1,0,0,1,1)),(-2,(0,-1,1,0,0,1)),(1,(0,-1,1,0,1,1)),(-6,(0,0,-1,0,0,0)),(1,(0,0,-1,0,1,0)),(-48,(0,0,0,0,0,0)),(5,(0,0,0,0,1,0)),(2,(0,0,0,0,1,1)),(-6,(0,0,1,0,0,0)),(1,(0,0,1,0,1,0)),(-2,(0,0,1,0,1,1)),(-2,(0,1,-1,0,0,-1)),(-6,(0,1,0,0,0,-1)),(-1,(0,1,0,0,1,0))]
def typedRow309 : LPoly := [(-1,(0,1,1,0,1,0)),(3,(1,-1,0,0,0,1)),(1,(1,-1,1,0,0,1)),(-1,(1,0,-1,0,-1,0)),(1,(1,0,-1,0,0,0)),(-5,(1,0,0,0,-1,0)),(11,(1,0,0,0,0,0)),(2,(1,0,0,0,0,1)),(-1,(1,0,1,0,-1,0)),(1,(1,0,1,0,0,0)),(-1,(1,0,1,0,0,1)),(-1,(1,1,-1,0,-1,-1)),(1,(1,1,-1,0,0,-1)),(-3,(1,1,0,0,-1,-1)),(3,(1,1,0,0,0,-1)),(5,(1,1,0,0,0,0)),(3,(1,1,1,0,0,0))]
def typedRow310 : LPoly := (typedRow308++typedRow309)
def SixDet13S3_0_3_5_6_7_8_9_10Val : UPoly := [(1,typedRow297),(2,typedRow298),(3,typedRow299),(4,typedRow300),(5,typedRow301),(6,typedRow304),(7,typedRow307),(8,typedRow310)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet13S3_0_3_5_6_7_8_9_10 : detFuel 8 SixDet13M [0, 3, 5, 6, 7, 8, 9, 10] 3 = SixDet13S3_0_3_5_6_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 7 SixDet13M [3, 5, 6, 7, 8, 9, 10] 4)) (addUP (negUP (mulEntry (Entry.diag 3) (detFuel 7 SixDet13M [0, 5, 6, 7, 8, 9, 10] 4))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 7 SixDet13M [0, 3, 6, 7, 8, 9, 10] 4)) (addUP (negUP (mulEntry (Entry.off (-1, 0, 0, 0, 0, 0)) (detFuel 7 SixDet13M [0, 3, 5, 7, 8, 9, 10] 4))) ([])))) = SixDet13S3_0_3_5_6_7_8_9_10Val
  rw [SixDet13S4_3_5_6_7_8_9_10, SixDet13S4_0_5_6_7_8_9_10, SixDet13S4_0_3_6_7_8_9_10, SixDet13S4_0_3_5_7_8_9_10]
  all_goals decide +kernel

def typedRow311 : LPoly := [(1,(0,0,0,0,0,0))]
def typedRow312 : LPoly := [(-1,(-1,0,0,0,0,0)),(18,(0,0,0,0,0,0))]
def typedRow313 : LPoly := [(-14,(-1,0,0,0,0,0)),(127,(0,0,0,0,0,0))]
def typedRow314 : LPoly := [(-1,(-1,-1,0,0,0,0)),(-72,(-1,0,0,0,0,0)),(1,(0,-1,0,0,0,0)),(1,(0,-1,0,0,0,1)),(1,(0,0,-1,0,0,0)),(-1,(0,0,0,0,-1,0)),(449,(0,0,0,0,0,0)),(1,(0,0,1,0,0,0)),(1,(0,1,0,0,0,-1)),(1,(0,1,0,0,0,0))]
def typedRow315 : LPoly := [(-8,(-1,-1,0,0,0,0)),(-1,(-1,-1,0,0,0,1)),(-1,(-1,0,-1,0,0,0)),(-169,(-1,0,0,0,0,0)),(-1,(-1,0,1,0,0,0)),(-1,(-1,1,0,0,0,-1)),(1,(0,-1,0,0,-1,0)),(8,(0,-1,0,0,0,0)),(8,(0,-1,0,0,0,1)),(9,(0,0,-1,0,0,0)),(-9,(0,0,0,0,-1,0)),(842,(0,0,0,0,0,0)),(9,(0,0,1,0,0,0)),(8,(0,1,0,0,0,-1)),(8,(0,1,0,0,0,0))]
def typedRow316 : LPoly := [(-1,(-1,-1,-1,0,0,0)),(-21,(-1,-1,0,0,0,0)),(-5,(-1,-1,0,0,0,1)),(-5,(-1,0,-1,0,0,0)),(-1,(-1,0,0,0,0,-1)),(-183,(-1,0,0,0,0,0)),(-5,(-1,0,1,0,0,0)),(-5,(-1,1,0,0,0,-1)),(1,(0,-1,-1,0,0,0)),(5,(0,-1,0,0,-1,0)),(21,(0,-1,0,0,0,0)),(21,(0,-1,0,0,0,1)),(1,(0,-1,1,0,0,1)),(26,(0,0,-1,0,0,0)),(-1,(0,0,0,0,-1,-1)),(-25,(0,0,0,0,-1,0)),(1,(0,0,0,0,0,-1)),(815,(0,0,0,0,0,0)),(1,(0,0,0,0,0,1)),(26,(0,0,1,0,0,0))]
def typedRow317 : LPoly := [(1,(0,1,-1,0,0,-1)),(-1,(0,1,0,0,-1,-1)),(21,(0,1,0,0,0,-1)),(21,(0,1,0,0,0,0)),(1,(0,1,1,0,0,0))]
def typedRow318 : LPoly := (typedRow316++typedRow317)
def typedRow319 : LPoly := [(-4,(-1,-1,-1,0,0,0)),(-20,(-1,-1,0,0,0,0)),(-7,(-1,-1,0,0,0,1)),(-1,(-1,-1,1,0,0,1)),(1,(-1,0,-1,0,0,-1)),(-5,(-1,0,-1,0,0,0)),(-3,(-1,0,0,0,0,-1)),(-83,(-1,0,0,0,0,0)),(-5,(-1,0,1,0,0,0)),(-1,(-1,1,-1,0,0,-1)),(-7,(-1,1,0,0,0,-1)),(1,(0,-1,-1,0,-1,0)),(4,(0,-1,-1,0,0,0)),(6,(0,-1,0,0,-1,0)),(20,(0,-1,0,0,0,0)),(21,(0,-1,0,0,0,1)),(4,(0,-1,1,0,0,1)),(1,(0,0,-1,0,-1,-1)),(-1,(0,0,-1,0,-1,0)),(-1,(0,0,-1,0,0,-1))]
def typedRow320 : LPoly := [(27,(0,0,-1,0,0,0)),(-3,(0,0,0,0,-1,-1)),(-23,(0,0,0,0,-1,0)),(3,(0,0,0,0,0,-1)),(364,(0,0,0,0,0,0)),(3,(0,0,0,0,0,1)),(-1,(0,0,1,0,-1,0)),(27,(0,0,1,0,0,0)),(-1,(0,0,1,0,0,1)),(4,(0,1,-1,0,0,-1)),(-4,(0,1,0,0,-1,-1)),(21,(0,1,0,0,0,-1)),(20,(0,1,0,0,0,0)),(4,(0,1,1,0,0,0))]
def typedRow321 : LPoly := (typedRow319++typedRow320)
def typedRow322 : LPoly := [(-3,(-1,-1,-1,0,0,0)),(-5,(-1,-1,0,0,0,0)),(-3,(-1,-1,0,0,0,1)),(-1,(-1,-1,1,0,0,1)),(1,(-1,0,-1,0,0,-1)),(-1,(-1,0,-1,0,0,0)),(-2,(-1,0,0,0,0,-1)),(-11,(-1,0,0,0,0,0)),(-1,(-1,0,1,0,0,0)),(-1,(-1,1,-1,0,0,-1)),(-3,(-1,1,0,0,0,-1)),(1,(0,-1,-1,0,-1,0)),(3,(0,-1,-1,0,0,0)),(1,(0,-1,0,0,-1,0)),(5,(0,-1,0,0,0,0)),(7,(0,-1,0,0,0,1)),(3,(0,-1,1,0,0,1)),(2,(0,0,-1,0,-1,-1)),(-1,(0,0,-1,0,-1,0)),(-1,(0,0,-1,0,0,-1))]
def typedRow323 : LPoly := [(9,(0,0,-1,0,0,0)),(-2,(0,0,0,0,-1,-1)),(-5,(0,0,0,0,-1,0)),(2,(0,0,0,0,0,-1)),(54,(0,0,0,0,0,0)),(2,(0,0,0,0,0,1)),(-1,(0,0,1,0,-1,0)),(9,(0,0,1,0,0,0)),(-1,(0,0,1,0,0,1)),(-1,(0,1,-1,0,-1,-1)),(3,(0,1,-1,0,0,-1)),(-3,(0,1,0,0,-1,-1)),(7,(0,1,0,0,0,-1)),(5,(0,1,0,0,0,0)),(3,(0,1,1,0,0,0))]
def typedRow324 : LPoly := (typedRow322++typedRow323)
def SixDet13S3_0_4_5_6_7_8_9_10Val : UPoly := [(1,typedRow311),(2,typedRow312),(3,typedRow313),(4,typedRow314),(5,typedRow315),(6,typedRow318),(7,typedRow321),(8,typedRow324)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet13S3_0_4_5_6_7_8_9_10 : detFuel 8 SixDet13M [0, 4, 5, 6, 7, 8, 9, 10] 3 = SixDet13S3_0_4_5_6_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 7 SixDet13M [4, 5, 6, 7, 8, 9, 10] 4)) (addUP (negUP (mulEntry (Entry.off (-1, 0, 0, 0, 0, 0)) (detFuel 7 SixDet13M [0, 5, 6, 7, 8, 9, 10] 4))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 7 SixDet13M [0, 4, 6, 7, 8, 9, 10] 4)) (addUP (negUP (mulEntry (Entry.off (-1, 0, 0, 0, 0, 0)) (detFuel 7 SixDet13M [0, 4, 5, 7, 8, 9, 10] 4))) ([])))) = SixDet13S3_0_4_5_6_7_8_9_10Val
  rw [SixDet13S4_4_5_6_7_8_9_10, SixDet13S4_0_5_6_7_8_9_10, SixDet13S4_0_4_6_7_8_9_10, SixDet13S4_0_4_5_7_8_9_10]
  all_goals decide +kernel

def SixDet13S3_1_2_3_6_7_8_9_10Val : UPoly := [(3,[(-1,(1,0,0,1,0,0))]),(4,[(-12,(1,0,0,1,0,0))]),(5,[(-50,(1,0,0,1,0,0)),(-1,(1,1,0,1,0,0))]),(6,[(-1,(1,-1,0,1,0,1)),(-1,(1,0,-1,1,0,0)),(-87,(1,0,0,1,0,0)),(-1,(1,0,1,1,0,0)),(-1,(1,1,0,1,0,-1)),(-6,(1,1,0,1,0,0))]),(7,[(-4,(1,-1,0,1,0,1)),(-3,(1,0,-1,1,0,0)),(-58,(1,0,0,1,0,0)),(-1,(1,0,0,1,0,1)),(-3,(1,0,1,1,0,0)),(-4,(1,1,0,1,0,-1)),(-10,(1,1,0,1,0,0)),(-1,(1,1,1,1,0,0))]),(8,[(-3,(1,-1,0,1,0,1)),(-1,(1,-1,1,1,0,1)),(-1,(1,0,-1,1,0,0)),(-10,(1,0,0,1,0,0)),(-2,(1,0,0,1,0,1)),(-1,(1,0,1,1,0,0)),(1,(1,0,1,1,0,1)),(-1,(1,1,-1,1,0,-1)),(-3,(1,1,0,1,0,-1)),(-4,(1,1,0,1,0,0)),(-2,(1,1,1,1,0,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet13S3_1_2_3_6_7_8_9_10 : detFuel 8 SixDet13M [1, 2, 3, 6, 7, 8, 9, 10] 3 = SixDet13S3_1_2_3_6_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 7 SixDet13M [2, 3, 6, 7, 8, 9, 10] 4)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 1, 0, 0)) (detFuel 7 SixDet13M [1, 3, 6, 7, 8, 9, 10] 4))) (addUP (mulEntry (Entry.diag 3) (detFuel 7 SixDet13M [1, 2, 6, 7, 8, 9, 10] 4)) (addUP (negUP (mulEntry (Entry.off (-1, 0, 0, 0, 0, 0)) (detFuel 7 SixDet13M [1, 2, 3, 7, 8, 9, 10] 4))) ([])))) = SixDet13S3_1_2_3_6_7_8_9_10Val
  rw [SixDet13S4_2_3_6_7_8_9_10, SixDet13S4_1_3_6_7_8_9_10, SixDet13S4_1_2_6_7_8_9_10, SixDet13S4_1_2_3_7_8_9_10]
  all_goals decide +kernel

def typedRow325 : LPoly := [(-1,(0,0,0,1,0,0))]
def typedRow326 : LPoly := [(-16,(0,0,0,1,0,0))]
def typedRow327 : LPoly := [(-97,(0,0,0,1,0,0))]
def typedRow328 : LPoly := [(-1,(0,-1,0,1,0,0)),(-1,(0,-1,0,1,0,1)),(-1,(0,0,-1,1,0,0)),(-280,(0,0,0,1,0,0)),(-1,(0,0,1,1,0,0)),(-1,(0,1,0,1,0,-1)),(-1,(0,1,0,1,0,0))]
def typedRow329 : LPoly := [(-6,(0,-1,0,1,0,0)),(-7,(0,-1,0,1,0,1)),(-7,(0,0,-1,1,0,0)),(-393,(0,0,0,1,0,0)),(-7,(0,0,1,1,0,0)),(-7,(0,1,0,1,0,-1)),(-6,(0,1,0,1,0,0))]
def typedRow330 : LPoly := [(-1,(0,-1,-1,1,0,0)),(-10,(0,-1,0,1,0,0)),(-14,(0,-1,0,1,0,1)),(-1,(0,-1,1,1,0,1)),(-14,(0,0,-1,1,0,0)),(-1,(0,0,0,1,0,-1)),(-240,(0,0,0,1,0,0)),(-1,(0,0,0,1,0,1)),(-14,(0,0,1,1,0,0)),(-1,(0,1,-1,1,0,-1)),(-14,(0,1,0,1,0,-1)),(-10,(0,1,0,1,0,0)),(-1,(0,1,1,1,0,0))]
def typedRow331 : LPoly := [(-2,(0,-1,-1,1,0,0)),(-4,(0,-1,0,1,0,0)),(-7,(0,-1,0,1,0,1)),(-3,(0,-1,1,1,0,1)),(1,(0,0,-1,1,0,-1)),(-7,(0,0,-1,1,0,0)),(-2,(0,0,0,1,0,-1)),(-45,(0,0,0,1,0,0)),(-2,(0,0,0,1,0,1)),(-7,(0,0,1,1,0,0)),(1,(0,0,1,1,0,1)),(-3,(0,1,-1,1,0,-1)),(-7,(0,1,0,1,0,-1)),(-4,(0,1,0,1,0,0)),(-2,(0,1,1,1,0,0))]
def SixDet13S3_1_2_4_6_7_8_9_10Val : UPoly := [(2,typedRow325),(3,typedRow326),(4,typedRow327),(5,typedRow328),(6,typedRow329),(7,typedRow330),(8,typedRow331)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet13S3_1_2_4_6_7_8_9_10 : detFuel 8 SixDet13M [1, 2, 4, 6, 7, 8, 9, 10] 3 = SixDet13S3_1_2_4_6_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 7 SixDet13M [2, 4, 6, 7, 8, 9, 10] 4)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 1, 0, 0)) (detFuel 7 SixDet13M [1, 4, 6, 7, 8, 9, 10] 4))) (addUP (mulEntry (Entry.off (-1, 0, 0, 0, 0, 0)) (detFuel 7 SixDet13M [1, 2, 6, 7, 8, 9, 10] 4)) (addUP (negUP (mulEntry (Entry.off (-1, 0, 0, 0, 0, 0)) (detFuel 7 SixDet13M [1, 2, 4, 7, 8, 9, 10] 4))) ([])))) = SixDet13S3_1_2_4_6_7_8_9_10Val
  rw [SixDet13S4_2_4_6_7_8_9_10, SixDet13S4_1_4_6_7_8_9_10, SixDet13S4_1_2_6_7_8_9_10, SixDet13S4_1_2_4_7_8_9_10]
  all_goals decide +kernel

def SixDet13S3_1_2_5_6_7_8_9_10Val : UPoly := [(4,[(1,(0,0,0,1,1,0))]),(5,[(9,(0,0,0,1,1,0)),(-1,(0,1,0,1,1,0))]),(6,[(1,(0,-1,0,1,1,1)),(25,(0,0,0,1,1,0)),(1,(0,0,0,1,1,1)),(-5,(0,1,0,1,1,0))]),(7,[(4,(0,-1,0,1,1,1)),(1,(0,0,-1,1,1,0)),(23,(0,0,0,1,1,0)),(3,(0,0,0,1,1,1)),(1,(0,0,1,1,1,0)),(-1,(0,0,1,1,1,1)),(-6,(0,1,0,1,1,0)),(-1,(0,1,1,1,1,0))]),(8,[(3,(0,-1,0,1,1,1)),(1,(0,-1,1,1,1,1)),(1,(0,0,-1,1,1,0)),(5,(0,0,0,1,1,0)),(2,(0,0,0,1,1,1)),(1,(0,0,1,1,1,0)),(-2,(0,0,1,1,1,1)),(-1,(0,1,0,1,1,0)),(-1,(0,1,1,1,1,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet13S3_1_2_5_6_7_8_9_10 : detFuel 8 SixDet13M [1, 2, 5, 6, 7, 8, 9, 10] 3 = SixDet13S3_1_2_5_6_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 7 SixDet13M [2, 5, 6, 7, 8, 9, 10] 4)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 1, 0, 0)) (detFuel 7 SixDet13M [1, 5, 6, 7, 8, 9, 10] 4))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 7 SixDet13M [1, 2, 6, 7, 8, 9, 10] 4)) (addUP (negUP (mulEntry (Entry.off (-1, 0, 0, 0, 0, 0)) (detFuel 7 SixDet13M [1, 2, 5, 7, 8, 9, 10] 4))) ([])))) = SixDet13S3_1_2_5_6_7_8_9_10Val
  rw [SixDet13S4_2_5_6_7_8_9_10, SixDet13S4_1_5_6_7_8_9_10, SixDet13S4_1_2_6_7_8_9_10, SixDet13S4_1_2_5_7_8_9_10]
  all_goals decide +kernel

def typedRow332 : LPoly := [(-1,(0,0,0,0,0,0))]
def typedRow333 : LPoly := [(-16,(0,0,0,0,0,0)),(1,(1,0,0,0,-1,0))]
def typedRow334 : LPoly := [(-97,(0,0,0,0,0,0)),(11,(1,0,0,0,-1,0))]
def typedRow335 : LPoly := [(-1,(0,-1,0,0,0,0)),(-1,(0,-1,0,0,0,1)),(-1,(0,0,-1,0,0,0)),(-280,(0,0,0,0,0,0)),(-1,(0,0,1,0,0,0)),(-1,(0,1,0,0,0,-1)),(-1,(0,1,0,0,0,0)),(1,(1,-1,0,0,-1,0)),(42,(1,0,0,0,-1,0)),(1,(1,1,0,0,-1,-1))]
def typedRow336 : LPoly := [(-6,(0,-1,0,0,0,0)),(-7,(0,-1,0,0,0,1)),(-7,(0,0,-1,0,0,0)),(-393,(0,0,0,0,0,0)),(-7,(0,0,1,0,0,0)),(-7,(0,1,0,0,0,-1)),(-6,(0,1,0,0,0,0)),(5,(1,-1,0,0,-1,0)),(1,(1,0,-1,0,-1,0)),(-1,(1,0,0,0,-1,-1)),(67,(1,0,0,0,-1,0)),(1,(1,0,1,0,-1,0)),(6,(1,1,0,0,-1,-1))]
def typedRow337 : LPoly := [(-1,(0,-1,-1,0,0,0)),(-10,(0,-1,0,0,0,0)),(-14,(0,-1,0,0,0,1)),(-1,(0,-1,1,0,0,1)),(-14,(0,0,-1,0,0,0)),(-1,(0,0,0,0,0,-1)),(-240,(0,0,0,0,0,0)),(-1,(0,0,0,0,0,1)),(-14,(0,0,1,0,0,0)),(-1,(0,1,-1,0,0,-1)),(-14,(0,1,0,0,0,-1)),(-10,(0,1,0,0,0,0)),(-1,(0,1,1,0,0,0)),(1,(1,-1,-1,0,-1,0)),(6,(1,-1,0,0,-1,0)),(1,(1,0,-1,0,-1,-1)),(3,(1,0,-1,0,-1,0)),(-2,(1,0,0,0,-1,-1)),(42,(1,0,0,0,-1,0)),(3,(1,0,1,0,-1,0))]
def typedRow338 : LPoly := [(1,(1,1,-1,0,-1,-1)),(10,(1,1,0,0,-1,-1))]
def typedRow339 : LPoly := (typedRow337++typedRow338)
def typedRow340 : LPoly := [(-2,(0,-1,-1,0,0,0)),(-4,(0,-1,0,0,0,0)),(-7,(0,-1,0,0,0,1)),(-3,(0,-1,1,0,0,1)),(1,(0,0,-1,0,0,-1)),(-7,(0,0,-1,0,0,0)),(-2,(0,0,0,0,0,-1)),(-45,(0,0,0,0,0,0)),(-2,(0,0,0,0,0,1)),(-7,(0,0,1,0,0,0)),(1,(0,0,1,0,0,1)),(-3,(0,1,-1,0,0,-1)),(-7,(0,1,0,0,0,-1)),(-4,(0,1,0,0,0,0)),(-2,(0,1,1,0,0,0)),(1,(1,-1,-1,0,-1,0)),(1,(1,-1,0,0,-1,0)),(1,(1,0,-1,0,-1,-1)),(2,(1,0,-1,0,-1,0)),(7,(1,0,0,0,-1,0))]
def typedRow341 : LPoly := [(2,(1,0,1,0,-1,0)),(2,(1,1,-1,0,-1,-1)),(4,(1,1,0,0,-1,-1))]
def typedRow342 : LPoly := (typedRow340++typedRow341)
def SixDet13S3_1_3_4_6_7_8_9_10Val : UPoly := [(2,typedRow332),(3,typedRow333),(4,typedRow334),(5,typedRow335),(6,typedRow336),(7,typedRow339),(8,typedRow342)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet13S3_1_3_4_6_7_8_9_10 : detFuel 8 SixDet13M [1, 3, 4, 6, 7, 8, 9, 10] 3 = SixDet13S3_1_3_4_6_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 7 SixDet13M [3, 4, 6, 7, 8, 9, 10] 4)) (addUP (negUP (mulEntry (Entry.diag 3) (detFuel 7 SixDet13M [1, 4, 6, 7, 8, 9, 10] 4))) (addUP (mulEntry (Entry.off (-1, 0, 0, 0, 0, 0)) (detFuel 7 SixDet13M [1, 3, 6, 7, 8, 9, 10] 4)) (addUP (negUP (mulEntry (Entry.off (-1, 0, 0, 0, 0, 0)) (detFuel 7 SixDet13M [1, 3, 4, 7, 8, 9, 10] 4))) ([])))) = SixDet13S3_1_3_4_6_7_8_9_10Val
  rw [SixDet13S4_3_4_6_7_8_9_10, SixDet13S4_1_4_6_7_8_9_10, SixDet13S4_1_3_6_7_8_9_10, SixDet13S4_1_3_4_7_8_9_10]
  all_goals decide +kernel

def typedRow343 : LPoly := [(1,(1,0,0,0,0,0))]
def typedRow344 : LPoly := [(14,(1,0,0,0,0,0))]
def typedRow345 : LPoly := [(1,(0,0,0,0,1,0)),(72,(1,0,0,0,0,0)),(1,(1,1,0,0,0,0))]
def typedRow346 : LPoly := [(9,(0,0,0,0,1,0)),(-1,(0,1,0,0,1,0)),(1,(1,-1,0,0,0,1)),(1,(1,0,-1,0,0,0)),(169,(1,0,0,0,0,0)),(1,(1,0,1,0,0,0)),(1,(1,1,0,0,0,-1)),(8,(1,1,0,0,0,0))]
def typedRow347 : LPoly := [(1,(0,-1,0,0,1,1)),(25,(0,0,0,0,1,0)),(1,(0,0,0,0,1,1)),(-5,(0,1,0,0,1,0)),(5,(1,-1,0,0,0,1)),(5,(1,0,-1,0,0,0)),(183,(1,0,0,0,0,0)),(1,(1,0,0,0,0,1)),(5,(1,0,1,0,0,0)),(5,(1,1,0,0,0,-1)),(21,(1,1,0,0,0,0)),(1,(1,1,1,0,0,0))]
def typedRow348 : LPoly := [(4,(0,-1,0,0,1,1)),(1,(0,0,-1,0,1,0)),(23,(0,0,0,0,1,0)),(3,(0,0,0,0,1,1)),(1,(0,0,1,0,1,0)),(-1,(0,0,1,0,1,1)),(-6,(0,1,0,0,1,0)),(-1,(0,1,1,0,1,0)),(7,(1,-1,0,0,0,1)),(1,(1,-1,1,0,0,1)),(5,(1,0,-1,0,0,0)),(83,(1,0,0,0,0,0)),(3,(1,0,0,0,0,1)),(5,(1,0,1,0,0,0)),(-1,(1,0,1,0,0,1)),(1,(1,1,-1,0,0,-1)),(7,(1,1,0,0,0,-1)),(20,(1,1,0,0,0,0)),(4,(1,1,1,0,0,0))]
def typedRow349 : LPoly := [(3,(0,-1,0,0,1,1)),(1,(0,-1,1,0,1,1)),(1,(0,0,-1,0,1,0)),(5,(0,0,0,0,1,0)),(2,(0,0,0,0,1,1)),(1,(0,0,1,0,1,0)),(-2,(0,0,1,0,1,1)),(-1,(0,1,0,0,1,0)),(-1,(0,1,1,0,1,0)),(3,(1,-1,0,0,0,1)),(1,(1,-1,1,0,0,1)),(1,(1,0,-1,0,0,0)),(11,(1,0,0,0,0,0)),(2,(1,0,0,0,0,1)),(1,(1,0,1,0,0,0)),(-1,(1,0,1,0,0,1)),(1,(1,1,-1,0,0,-1)),(3,(1,1,0,0,0,-1)),(5,(1,1,0,0,0,0)),(3,(1,1,1,0,0,0))]
def SixDet13S3_1_3_5_6_7_8_9_10Val : UPoly := [(2,typedRow343),(3,typedRow344),(4,typedRow345),(5,typedRow346),(6,typedRow347),(7,typedRow348),(8,typedRow349)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet13S3_1_3_5_6_7_8_9_10 : detFuel 8 SixDet13M [1, 3, 5, 6, 7, 8, 9, 10] 3 = SixDet13S3_1_3_5_6_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 7 SixDet13M [3, 5, 6, 7, 8, 9, 10] 4)) (addUP (negUP (mulEntry (Entry.diag 3) (detFuel 7 SixDet13M [1, 5, 6, 7, 8, 9, 10] 4))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 7 SixDet13M [1, 3, 6, 7, 8, 9, 10] 4)) (addUP (negUP (mulEntry (Entry.off (-1, 0, 0, 0, 0, 0)) (detFuel 7 SixDet13M [1, 3, 5, 7, 8, 9, 10] 4))) ([])))) = SixDet13S3_1_3_5_6_7_8_9_10Val
  rw [SixDet13S4_3_5_6_7_8_9_10, SixDet13S4_1_5_6_7_8_9_10, SixDet13S4_1_3_6_7_8_9_10, SixDet13S4_1_3_5_7_8_9_10]
  all_goals decide +kernel

def typedRow350 : LPoly := [(1,(0,0,0,0,0,0))]
def typedRow351 : LPoly := [(18,(0,0,0,0,0,0))]
def typedRow352 : LPoly := [(127,(0,0,0,0,0,0))]
def typedRow353 : LPoly := [(1,(0,-1,0,0,0,0)),(1,(0,-1,0,0,0,1)),(1,(0,0,-1,0,0,0)),(449,(0,0,0,0,0,0)),(1,(0,0,1,0,0,0)),(1,(0,1,0,0,0,-1)),(1,(0,1,0,0,0,0))]
def typedRow354 : LPoly := [(8,(0,-1,0,0,0,0)),(8,(0,-1,0,0,0,1)),(9,(0,0,-1,0,0,0)),(842,(0,0,0,0,0,0)),(9,(0,0,1,0,0,0)),(8,(0,1,0,0,0,-1)),(8,(0,1,0,0,0,0))]
def typedRow355 : LPoly := [(1,(0,-1,-1,0,0,0)),(21,(0,-1,0,0,0,0)),(21,(0,-1,0,0,0,1)),(1,(0,-1,1,0,0,1)),(26,(0,0,-1,0,0,0)),(1,(0,0,0,0,0,-1)),(815,(0,0,0,0,0,0)),(1,(0,0,0,0,0,1)),(26,(0,0,1,0,0,0)),(1,(0,1,-1,0,0,-1)),(21,(0,1,0,0,0,-1)),(21,(0,1,0,0,0,0)),(1,(0,1,1,0,0,0))]
def typedRow356 : LPoly := [(4,(0,-1,-1,0,0,0)),(20,(0,-1,0,0,0,0)),(21,(0,-1,0,0,0,1)),(4,(0,-1,1,0,0,1)),(-1,(0,0,-1,0,0,-1)),(27,(0,0,-1,0,0,0)),(3,(0,0,0,0,0,-1)),(364,(0,0,0,0,0,0)),(3,(0,0,0,0,0,1)),(27,(0,0,1,0,0,0)),(-1,(0,0,1,0,0,1)),(4,(0,1,-1,0,0,-1)),(21,(0,1,0,0,0,-1)),(20,(0,1,0,0,0,0)),(4,(0,1,1,0,0,0))]
def typedRow357 : LPoly := [(3,(0,-1,-1,0,0,0)),(5,(0,-1,0,0,0,0)),(7,(0,-1,0,0,0,1)),(3,(0,-1,1,0,0,1)),(-1,(0,0,-1,0,0,-1)),(9,(0,0,-1,0,0,0)),(2,(0,0,0,0,0,-1)),(54,(0,0,0,0,0,0)),(2,(0,0,0,0,0,1)),(9,(0,0,1,0,0,0)),(-1,(0,0,1,0,0,1)),(3,(0,1,-1,0,0,-1)),(7,(0,1,0,0,0,-1)),(5,(0,1,0,0,0,0)),(3,(0,1,1,0,0,0))]
def SixDet13S3_1_4_5_6_7_8_9_10Val : UPoly := [(1,typedRow350),(2,typedRow351),(3,typedRow352),(4,typedRow353),(5,typedRow354),(6,typedRow355),(7,typedRow356),(8,typedRow357)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet13S3_1_4_5_6_7_8_9_10 : detFuel 8 SixDet13M [1, 4, 5, 6, 7, 8, 9, 10] 3 = SixDet13S3_1_4_5_6_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 7 SixDet13M [4, 5, 6, 7, 8, 9, 10] 4)) (addUP (negUP (mulEntry (Entry.off (-1, 0, 0, 0, 0, 0)) (detFuel 7 SixDet13M [1, 5, 6, 7, 8, 9, 10] 4))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 7 SixDet13M [1, 4, 6, 7, 8, 9, 10] 4)) (addUP (negUP (mulEntry (Entry.off (-1, 0, 0, 0, 0, 0)) (detFuel 7 SixDet13M [1, 4, 5, 7, 8, 9, 10] 4))) ([])))) = SixDet13S3_1_4_5_6_7_8_9_10Val
  rw [SixDet13S4_4_5_6_7_8_9_10, SixDet13S4_1_5_6_7_8_9_10, SixDet13S4_1_4_6_7_8_9_10, SixDet13S4_1_4_5_7_8_9_10]
  all_goals decide +kernel

def typedRow358 : LPoly := [(1,(0,0,0,1,0,0))]
def typedRow359 : LPoly := [(18,(0,0,0,1,0,0))]
def typedRow360 : LPoly := [(127,(0,0,0,1,0,0)),(1,(1,0,0,1,-1,0))]
def typedRow361 : LPoly := [(1,(0,-1,0,1,0,0)),(1,(0,-1,0,1,0,1)),(1,(0,0,-1,1,0,0)),(450,(0,0,0,1,0,0)),(1,(0,0,1,1,0,0)),(1,(0,1,0,1,0,-1)),(1,(0,1,0,1,0,0)),(11,(1,0,0,1,-1,0))]
def typedRow362 : LPoly := [(7,(0,-1,0,1,0,0)),(9,(0,-1,0,1,0,1)),(9,(0,0,-1,1,0,0)),(851,(0,0,0,1,0,0)),(9,(0,0,1,1,0,0)),(9,(0,1,0,1,0,-1)),(7,(0,1,0,1,0,0)),(1,(1,-1,0,1,-1,0)),(42,(1,0,0,1,-1,0)),(1,(1,1,0,1,-1,-1))]
def typedRow363 : LPoly := [(1,(0,-1,-1,1,0,0)),(16,(0,-1,0,1,0,0)),(27,(0,-1,0,1,0,1)),(1,(0,-1,1,1,0,1)),(26,(0,0,-1,1,0,0)),(1,(0,0,0,1,0,-1)),(839,(0,0,0,1,0,0)),(1,(0,0,0,1,0,1)),(26,(0,0,1,1,0,0)),(1,(0,1,-1,1,0,-1)),(27,(0,1,0,1,0,-1)),(16,(0,1,0,1,0,0)),(1,(0,1,1,1,0,0)),(5,(1,-1,0,1,-1,0)),(1,(1,0,-1,1,-1,0)),(-1,(1,0,0,1,-1,-1)),(67,(1,0,0,1,-1,0)),(1,(1,0,1,1,-1,0)),(6,(1,1,0,1,-1,-1))]
def typedRow364 : LPoly := [(3,(0,-1,-1,1,0,0)),(14,(0,-1,0,1,0,0)),(31,(0,-1,0,1,0,1)),(5,(0,-1,1,1,0,1)),(-1,(0,0,-1,1,0,-1)),(28,(0,0,-1,1,0,0)),(3,(0,0,0,1,0,-1)),(384,(0,0,0,1,0,0)),(3,(0,0,0,1,0,1)),(28,(0,0,1,1,0,0)),(-1,(0,0,1,1,0,1)),(5,(0,1,-1,1,0,-1)),(31,(0,1,0,1,0,-1)),(14,(0,1,0,1,0,0)),(3,(0,1,1,1,0,0)),(1,(1,-1,-1,1,-1,0)),(6,(1,-1,0,1,-1,0)),(1,(1,0,-1,1,-1,-1)),(3,(1,0,-1,1,-1,0)),(-2,(1,0,0,1,-1,-1))]
def typedRow365 : LPoly := [(42,(1,0,0,1,-1,0)),(3,(1,0,1,1,-1,0)),(1,(1,1,-1,1,-1,-1)),(10,(1,1,0,1,-1,-1))]
def typedRow366 : LPoly := (typedRow364++typedRow365)
def typedRow367 : LPoly := [(2,(0,-1,-1,1,0,0)),(4,(0,-1,0,1,0,0)),(11,(0,-1,0,1,0,1)),(5,(0,-1,1,1,0,1)),(-1,(0,0,-1,1,0,-1)),(9,(0,0,-1,1,0,0)),(2,(0,0,0,1,0,-1)),(58,(0,0,0,1,0,0)),(2,(0,0,0,1,0,1)),(9,(0,0,1,1,0,0)),(-1,(0,0,1,1,0,1)),(5,(0,1,-1,1,0,-1)),(11,(0,1,0,1,0,-1)),(4,(0,1,0,1,0,0)),(2,(0,1,1,1,0,0)),(1,(1,-1,-1,1,-1,0)),(1,(1,-1,0,1,-1,0)),(1,(1,0,-1,1,-1,-1)),(2,(1,0,-1,1,-1,0)),(7,(1,0,0,1,-1,0))]
def typedRow368 : LPoly := [(2,(1,0,1,1,-1,0)),(2,(1,1,-1,1,-1,-1)),(4,(1,1,0,1,-1,-1))]
def typedRow369 : LPoly := (typedRow367++typedRow368)
def SixDet13S3_2_3_4_6_7_8_9_10Val : UPoly := [(1,typedRow358),(2,typedRow359),(3,typedRow360),(4,typedRow361),(5,typedRow362),(6,typedRow363),(7,typedRow366),(8,typedRow369)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet13S3_2_3_4_6_7_8_9_10 : detFuel 8 SixDet13M [2, 3, 4, 6, 7, 8, 9, 10] 3 = SixDet13S3_2_3_4_6_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 1, 0, 0)) (detFuel 7 SixDet13M [3, 4, 6, 7, 8, 9, 10] 4)) (addUP (negUP (mulEntry (Entry.diag 3) (detFuel 7 SixDet13M [2, 4, 6, 7, 8, 9, 10] 4))) (addUP (mulEntry (Entry.off (-1, 0, 0, 0, 0, 0)) (detFuel 7 SixDet13M [2, 3, 6, 7, 8, 9, 10] 4)) (addUP (negUP (mulEntry (Entry.off (-1, 0, 0, 0, 0, 0)) (detFuel 7 SixDet13M [2, 3, 4, 7, 8, 9, 10] 4))) ([])))) = SixDet13S3_2_3_4_6_7_8_9_10Val
  rw [SixDet13S4_3_4_6_7_8_9_10, SixDet13S4_2_4_6_7_8_9_10, SixDet13S4_2_3_6_7_8_9_10, SixDet13S4_2_3_4_7_8_9_10]
  all_goals decide +kernel

def typedRow370 : LPoly := [(1,(1,0,0,1,0,0))]
def typedRow371 : LPoly := [(-1,(0,0,0,1,1,0)),(13,(1,0,0,1,0,0))]
def typedRow372 : LPoly := [(-10,(0,0,0,1,1,0)),(1,(0,1,0,1,1,0)),(60,(1,0,0,1,0,0)),(1,(1,1,0,1,0,0))]
def typedRow373 : LPoly := [(-1,(0,-1,0,1,1,1)),(-34,(0,0,0,1,1,0)),(-1,(0,0,0,1,1,1)),(7,(0,1,0,1,1,0)),(1,(1,-1,0,1,0,1)),(1,(1,0,-1,1,0,0)),(119,(1,0,0,1,0,0)),(1,(1,0,1,1,0,0)),(1,(1,1,0,1,0,-1)),(7,(1,1,0,1,0,0))]
def typedRow374 : LPoly := [(-5,(0,-1,0,1,1,1)),(-1,(0,0,-1,1,1,0)),(-48,(0,0,0,1,1,0)),(-5,(0,0,0,1,1,1)),(-1,(0,0,1,1,1,0)),(1,(0,0,1,1,1,1)),(16,(0,1,0,1,1,0)),(1,(0,1,1,1,1,0)),(4,(1,-1,0,1,0,1)),(4,(1,0,-1,1,0,0)),(96,(1,0,0,1,0,0)),(1,(1,0,0,1,0,1)),(4,(1,0,1,1,0,0)),(4,(1,1,0,1,0,-1)),(15,(1,1,0,1,0,0)),(1,(1,1,1,1,0,0))]
def typedRow375 : LPoly := [(-7,(0,-1,0,1,1,1)),(-1,(0,-1,1,1,1,1)),(-2,(0,0,-1,1,1,0)),(-28,(0,0,0,1,1,0)),(-7,(0,0,0,1,1,1)),(-2,(0,0,1,1,1,0)),(4,(0,0,1,1,1,1)),(13,(0,1,0,1,1,0)),(3,(0,1,1,1,1,0)),(3,(1,-1,0,1,0,1)),(1,(1,-1,1,1,0,1)),(2,(1,0,-1,1,0,0)),(25,(1,0,0,1,0,0)),(2,(1,0,0,1,0,1)),(2,(1,0,1,1,0,0)),(-1,(1,0,1,1,0,1)),(1,(1,1,-1,1,0,-1)),(3,(1,1,0,1,0,-1)),(10,(1,1,0,1,0,0)),(3,(1,1,1,1,0,0))]
def typedRow376 : LPoly := [(-3,(0,-1,0,1,1,1)),(-1,(0,-1,1,1,1,1)),(-1,(0,0,-1,1,1,0)),(-5,(0,0,0,1,1,0)),(-2,(0,0,0,1,1,1)),(-1,(0,0,1,1,1,0)),(3,(0,0,1,1,1,1)),(2,(0,1,0,1,1,0)),(2,(0,1,1,1,1,0)),(1,(1,0,0,1,0,0)),(1,(1,1,0,1,0,0)),(1,(1,1,1,1,0,0))]
def SixDet13S3_2_3_5_6_7_8_9_10Val : UPoly := [(2,typedRow370),(3,typedRow371),(4,typedRow372),(5,typedRow373),(6,typedRow374),(7,typedRow375),(8,typedRow376)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet13S3_2_3_5_6_7_8_9_10 : detFuel 8 SixDet13M [2, 3, 5, 6, 7, 8, 9, 10] 3 = SixDet13S3_2_3_5_6_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 1, 0, 0)) (detFuel 7 SixDet13M [3, 5, 6, 7, 8, 9, 10] 4)) (addUP (negUP (mulEntry (Entry.diag 3) (detFuel 7 SixDet13M [2, 5, 6, 7, 8, 9, 10] 4))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 7 SixDet13M [2, 3, 6, 7, 8, 9, 10] 4)) (addUP (negUP (mulEntry (Entry.off (-1, 0, 0, 0, 0, 0)) (detFuel 7 SixDet13M [2, 3, 5, 7, 8, 9, 10] 4))) ([])))) = SixDet13S3_2_3_5_6_7_8_9_10Val
  rw [SixDet13S4_3_5_6_7_8_9_10, SixDet13S4_2_5_6_7_8_9_10, SixDet13S4_2_3_6_7_8_9_10, SixDet13S4_2_3_5_7_8_9_10]
  all_goals decide +kernel

def typedRow377 : LPoly := [(1,(0,0,0,1,0,0))]
def typedRow378 : LPoly := [(17,(0,0,0,1,0,0))]
def typedRow379 : LPoly := [(1,(-1,0,0,1,1,0)),(111,(0,0,0,1,0,0))]
def typedRow380 : LPoly := [(11,(-1,0,0,1,1,0)),(1,(0,-1,0,1,0,0)),(1,(0,-1,0,1,0,1)),(1,(0,0,-1,1,0,0)),(352,(0,0,0,1,0,0)),(1,(0,0,1,1,0,0)),(1,(0,1,0,1,0,-1)),(1,(0,1,0,1,0,0))]
def typedRow381 : LPoly := [(1,(-1,-1,0,1,1,1)),(42,(-1,0,0,1,1,0)),(1,(-1,1,0,1,1,0)),(7,(0,-1,0,1,0,0)),(7,(0,-1,0,1,0,1)),(8,(0,0,-1,1,0,0)),(562,(0,0,0,1,0,0)),(8,(0,0,1,1,0,0)),(7,(0,1,0,1,0,-1)),(7,(0,1,0,1,0,0))]
def typedRow382 : LPoly := [(6,(-1,-1,0,1,1,1)),(1,(-1,0,-1,1,1,0)),(67,(-1,0,0,1,1,0)),(-1,(-1,0,0,1,1,1)),(1,(-1,0,1,1,1,0)),(5,(-1,1,0,1,1,0)),(1,(0,-1,-1,1,0,0)),(15,(0,-1,0,1,0,0)),(14,(0,-1,0,1,0,1)),(1,(0,-1,1,1,0,1)),(19,(0,0,-1,1,0,0)),(1,(0,0,0,1,0,-1)),(422,(0,0,0,1,0,0)),(1,(0,0,0,1,0,1)),(19,(0,0,1,1,0,0)),(1,(0,1,-1,1,0,-1)),(14,(0,1,0,1,0,-1)),(15,(0,1,0,1,0,0)),(1,(0,1,1,1,0,0))]
def typedRow383 : LPoly := [(10,(-1,-1,0,1,1,1)),(1,(-1,-1,1,1,1,1)),(3,(-1,0,-1,1,1,0)),(42,(-1,0,0,1,1,0)),(-2,(-1,0,0,1,1,1)),(3,(-1,0,1,1,1,0)),(1,(-1,0,1,1,1,1)),(6,(-1,1,0,1,1,0)),(1,(-1,1,1,1,1,0)),(3,(0,-1,-1,1,0,0)),(10,(0,-1,0,1,0,0)),(7,(0,-1,0,1,0,1)),(3,(0,-1,1,1,0,1)),(-1,(0,0,-1,1,0,-1)),(13,(0,0,-1,1,0,0)),(2,(0,0,0,1,0,-1)),(124,(0,0,0,1,0,0)),(2,(0,0,0,1,0,1)),(13,(0,0,1,1,0,0)),(-1,(0,0,1,1,0,1))]
def typedRow384 : LPoly := [(3,(0,1,-1,1,0,-1)),(7,(0,1,0,1,0,-1)),(10,(0,1,0,1,0,0)),(3,(0,1,1,1,0,0))]
def typedRow385 : LPoly := (typedRow383++typedRow384)
def typedRow386 : LPoly := [(4,(-1,-1,0,1,1,1)),(2,(-1,-1,1,1,1,1)),(2,(-1,0,-1,1,1,0)),(7,(-1,0,0,1,1,0)),(2,(-1,0,1,1,1,0)),(1,(-1,0,1,1,1,1)),(1,(-1,1,0,1,1,0)),(1,(-1,1,1,1,1,0)),(1,(0,-1,-1,1,0,0)),(1,(0,-1,0,1,0,0)),(2,(0,0,-1,1,0,0)),(9,(0,0,0,1,0,0)),(2,(0,0,1,1,0,0)),(1,(0,1,0,1,0,0)),(1,(0,1,1,1,0,0))]
def SixDet13S3_2_4_5_6_7_8_9_10Val : UPoly := [(1,typedRow377),(2,typedRow378),(3,typedRow379),(4,typedRow380),(5,typedRow381),(6,typedRow382),(7,typedRow385),(8,typedRow386)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet13S3_2_4_5_6_7_8_9_10 : detFuel 8 SixDet13M [2, 4, 5, 6, 7, 8, 9, 10] 3 = SixDet13S3_2_4_5_6_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 1, 0, 0)) (detFuel 7 SixDet13M [4, 5, 6, 7, 8, 9, 10] 4)) (addUP (negUP (mulEntry (Entry.off (-1, 0, 0, 0, 0, 0)) (detFuel 7 SixDet13M [2, 5, 6, 7, 8, 9, 10] 4))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 7 SixDet13M [2, 4, 6, 7, 8, 9, 10] 4)) (addUP (negUP (mulEntry (Entry.off (-1, 0, 0, 0, 0, 0)) (detFuel 7 SixDet13M [2, 4, 5, 7, 8, 9, 10] 4))) ([])))) = SixDet13S3_2_4_5_6_7_8_9_10Val
  rw [SixDet13S4_4_5_6_7_8_9_10, SixDet13S4_2_5_6_7_8_9_10, SixDet13S4_2_4_6_7_8_9_10, SixDet13S4_2_4_5_7_8_9_10]
  all_goals decide +kernel

def typedRow387 : LPoly := [(1,(0,0,0,0,0,0))]
def typedRow388 : LPoly := [(21,(0,0,0,0,0,0))]
def typedRow389 : LPoly := [(178,(0,0,0,0,0,0))]
def typedRow390 : LPoly := [(1,(-1,0,0,0,1,0)),(1,(0,-1,0,0,0,0)),(1,(0,-1,0,0,0,1)),(1,(0,0,-1,0,0,0)),(786,(0,0,0,0,0,0)),(1,(0,0,1,0,0,0)),(1,(0,1,0,0,0,-1)),(1,(0,1,0,0,0,0)),(1,(1,0,0,0,-1,0))]
def typedRow391 : LPoly := [(11,(-1,0,0,0,1,0)),(10,(0,-1,0,0,0,0)),(11,(0,-1,0,0,0,1)),(12,(0,0,-1,0,0,0)),(1945,(0,0,0,0,0,0)),(12,(0,0,1,0,0,0)),(11,(0,1,0,0,0,-1)),(10,(0,1,0,0,0,0)),(11,(1,0,0,0,-1,0))]
def typedRow392 : LPoly := [(1,(-1,-1,0,0,1,1)),(42,(-1,0,0,0,1,0)),(1,(-1,1,0,0,1,0)),(1,(0,-1,-1,0,0,0)),(36,(0,-1,0,0,0,0)),(43,(0,-1,0,0,0,1)),(1,(0,-1,1,0,0,1)),(50,(0,0,-1,0,0,0)),(1,(0,0,0,0,0,-1)),(2698,(0,0,0,0,0,0)),(1,(0,0,0,0,0,1)),(50,(0,0,1,0,0,0)),(1,(0,1,-1,0,0,-1)),(43,(0,1,0,0,0,-1)),(36,(0,1,0,0,0,0)),(1,(0,1,1,0,0,0)),(1,(1,-1,0,0,-1,0)),(42,(1,0,0,0,-1,0)),(1,(1,1,0,0,-1,-1))]
def typedRow393 : LPoly := [(6,(-1,-1,0,0,1,1)),(1,(-1,0,-1,0,1,0)),(67,(-1,0,0,0,1,0)),(-1,(-1,0,0,0,1,1)),(1,(-1,0,1,0,1,0)),(5,(-1,1,0,0,1,0)),(6,(0,-1,-1,0,0,0)),(56,(0,-1,0,0,0,0)),(72,(0,-1,0,0,0,1)),(7,(0,-1,1,0,0,1)),(-1,(0,0,-1,0,0,-1)),(87,(0,0,-1,0,0,0)),(5,(0,0,0,0,0,-1)),(1983,(0,0,0,0,0,0)),(5,(0,0,0,0,0,1)),(87,(0,0,1,0,0,0)),(-1,(0,0,1,0,0,1)),(7,(0,1,-1,0,0,-1)),(72,(0,1,0,0,0,-1)),(56,(0,1,0,0,0,0))]
def typedRow394 : LPoly := [(6,(0,1,1,0,0,0)),(5,(1,-1,0,0,-1,0)),(1,(1,0,-1,0,-1,0)),(-1,(1,0,0,0,-1,-1)),(67,(1,0,0,0,-1,0)),(1,(1,0,1,0,-1,0)),(6,(1,1,0,0,-1,-1))]
def typedRow395 : LPoly := (typedRow393++typedRow394)
def typedRow396 : LPoly := [(10,(-1,-1,0,0,1,1)),(1,(-1,-1,1,0,1,1)),(3,(-1,0,-1,0,1,0)),(42,(-1,0,0,0,1,0)),(-2,(-1,0,0,0,1,1)),(3,(-1,0,1,0,1,0)),(1,(-1,0,1,0,1,1)),(6,(-1,1,0,0,1,0)),(1,(-1,1,1,0,1,0)),(10,(0,-1,-1,0,0,0)),(35,(0,-1,0,0,0,0)),(49,(0,-1,0,0,0,1)),(13,(0,-1,1,0,0,1)),(-3,(0,0,-1,0,0,-1)),(60,(0,0,-1,0,0,0)),(7,(0,0,0,0,0,-1)),(676,(0,0,0,0,0,0)),(7,(0,0,0,0,0,1)),(60,(0,0,1,0,0,0)),(-3,(0,0,1,0,0,1))]
def typedRow397 : LPoly := [(13,(0,1,-1,0,0,-1)),(49,(0,1,0,0,0,-1)),(35,(0,1,0,0,0,0)),(10,(0,1,1,0,0,0)),(1,(1,-1,-1,0,-1,0)),(6,(1,-1,0,0,-1,0)),(1,(1,0,-1,0,-1,-1)),(3,(1,0,-1,0,-1,0)),(-2,(1,0,0,0,-1,-1)),(42,(1,0,0,0,-1,0)),(3,(1,0,1,0,-1,0)),(1,(1,1,-1,0,-1,-1)),(10,(1,1,0,0,-1,-1))]
def typedRow398 : LPoly := (typedRow396++typedRow397)
def typedRow399 : LPoly := [(4,(-1,-1,0,0,1,1)),(2,(-1,-1,1,0,1,1)),(2,(-1,0,-1,0,1,0)),(7,(-1,0,0,0,1,0)),(2,(-1,0,1,0,1,0)),(1,(-1,0,1,0,1,1)),(1,(-1,1,0,0,1,0)),(1,(-1,1,1,0,1,0)),(4,(0,-1,-1,0,0,0)),(6,(0,-1,0,0,0,0)),(11,(0,-1,0,0,0,1)),(5,(0,-1,1,0,0,1)),(-1,(0,0,-1,0,0,-1)),(13,(0,0,-1,0,0,0)),(2,(0,0,0,0,0,-1)),(77,(0,0,0,0,0,0)),(2,(0,0,0,0,0,1)),(13,(0,0,1,0,0,0)),(-1,(0,0,1,0,0,1)),(5,(0,1,-1,0,0,-1))]
def typedRow400 : LPoly := [(11,(0,1,0,0,0,-1)),(6,(0,1,0,0,0,0)),(4,(0,1,1,0,0,0)),(1,(1,-1,-1,0,-1,0)),(1,(1,-1,0,0,-1,0)),(1,(1,0,-1,0,-1,-1)),(2,(1,0,-1,0,-1,0)),(7,(1,0,0,0,-1,0)),(2,(1,0,1,0,-1,0)),(2,(1,1,-1,0,-1,-1)),(4,(1,1,0,0,-1,-1))]
def typedRow401 : LPoly := (typedRow399++typedRow400)
def SixDet13S3_3_4_5_6_7_8_9_10Val : UPoly := [(0,typedRow387),(1,typedRow388),(2,typedRow389),(3,typedRow390),(4,typedRow391),(5,typedRow392),(6,typedRow395),(7,typedRow398),(8,typedRow401)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet13S3_3_4_5_6_7_8_9_10 : detFuel 8 SixDet13M [3, 4, 5, 6, 7, 8, 9, 10] 3 = SixDet13S3_3_4_5_6_7_8_9_10Val := by
  change addUP (mulEntry (Entry.diag 3) (detFuel 7 SixDet13M [4, 5, 6, 7, 8, 9, 10] 4)) (addUP (negUP (mulEntry (Entry.off (-1, 0, 0, 0, 0, 0)) (detFuel 7 SixDet13M [3, 5, 6, 7, 8, 9, 10] 4))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 7 SixDet13M [3, 4, 6, 7, 8, 9, 10] 4)) (addUP (negUP (mulEntry (Entry.off (-1, 0, 0, 0, 0, 0)) (detFuel 7 SixDet13M [3, 4, 5, 7, 8, 9, 10] 4))) ([])))) = SixDet13S3_3_4_5_6_7_8_9_10Val
  rw [SixDet13S4_4_5_6_7_8_9_10, SixDet13S4_3_5_6_7_8_9_10, SixDet13S4_3_4_6_7_8_9_10, SixDet13S4_3_4_5_7_8_9_10]
  all_goals decide +kernel

def typedRow402 : LPoly := [(-1,(0,0,0,0,0,0))]
def typedRow403 : LPoly := [(-17,(0,0,0,0,0,0)),(1,(0,0,0,1,0,0))]
def typedRow404 : LPoly := [(-113,(0,0,0,0,0,0)),(14,(0,0,0,1,0,0))]
def typedRow405 : LPoly := [(1,(-1,0,0,1,1,0)),(-1,(0,-1,0,0,0,1)),(-1,(0,0,-1,0,0,0)),(-376,(0,0,0,0,0,0)),(71,(0,0,0,1,0,0)),(-1,(0,0,0,1,1,0)),(-1,(0,0,1,0,0,0)),(-1,(0,1,0,0,0,-1))]
def typedRow406 : LPoly := [(9,(-1,0,0,1,1,0)),(-7,(0,-1,0,0,0,1)),(1,(0,-1,0,1,0,1)),(-8,(0,0,-1,0,0,0)),(1,(0,0,-1,1,0,0)),(-664,(0,0,0,0,0,0)),(161,(0,0,0,1,0,0)),(-9,(0,0,0,1,1,0)),(-8,(0,0,1,0,0,0)),(1,(0,0,1,1,0,0)),(-7,(0,1,0,0,0,-1)),(1,(0,1,0,1,0,-1)),(1,(0,1,0,1,1,0))]
def typedRow407 : LPoly := [(1,(-1,-1,0,1,1,1)),(25,(-1,0,0,1,1,0)),(-16,(0,-1,0,0,0,1)),(4,(0,-1,0,1,0,1)),(-1,(0,-1,0,1,1,1)),(-1,(0,-1,1,0,0,1)),(-20,(0,0,-1,0,0,0)),(5,(0,0,-1,1,0,0)),(-606,(0,0,0,0,0,0)),(162,(0,0,0,1,0,0)),(-25,(0,0,0,1,1,0)),(-1,(0,0,0,1,1,1)),(-20,(0,0,1,0,0,0)),(5,(0,0,1,1,0,0)),(-1,(0,1,-1,0,0,-1)),(-16,(0,1,0,0,0,-1)),(4,(0,1,0,1,0,-1)),(5,(0,1,0,1,1,0))]
def typedRow408 : LPoly := [(4,(-1,-1,0,1,1,1)),(1,(-1,0,-1,1,1,0)),(23,(-1,0,0,1,1,0)),(1,(-1,0,1,1,1,0)),(-13,(0,-1,0,0,0,1)),(3,(0,-1,0,1,0,1)),(-4,(0,-1,0,1,1,1)),(-3,(0,-1,1,0,0,1)),(1,(0,-1,1,1,0,1)),(-18,(0,0,-1,0,0,0)),(5,(0,0,-1,1,0,0)),(-1,(0,0,-1,1,1,0)),(-256,(0,0,0,0,0,0)),(63,(0,0,0,1,0,0)),(-23,(0,0,0,1,1,0)),(-3,(0,0,0,1,1,1)),(-18,(0,0,1,0,0,0)),(5,(0,0,1,1,0,0)),(-1,(0,0,1,1,1,0)),(1,(0,0,1,1,1,1))]
def typedRow409 : LPoly := [(-3,(0,1,-1,0,0,-1)),(1,(0,1,-1,1,0,-1)),(-13,(0,1,0,0,0,-1)),(3,(0,1,0,1,0,-1)),(6,(0,1,0,1,1,0)),(1,(0,1,1,1,1,0))]
def typedRow410 : LPoly := (typedRow408++typedRow409)
def typedRow411 : LPoly := [(3,(-1,-1,0,1,1,1)),(1,(-1,-1,1,1,1,1)),(1,(-1,0,-1,1,1,0)),(5,(-1,0,0,1,1,0)),(1,(-1,0,1,1,1,0)),(-3,(0,-1,0,0,0,1)),(-3,(0,-1,0,1,1,1)),(-1,(0,-1,1,0,0,1)),(-1,(0,-1,1,1,1,1)),(-5,(0,0,-1,0,0,0)),(1,(0,0,-1,1,0,0)),(-1,(0,0,-1,1,1,0)),(-37,(0,0,0,0,0,0)),(6,(0,0,0,1,0,0)),(-5,(0,0,0,1,1,0)),(-2,(0,0,0,1,1,1)),(-5,(0,0,1,0,0,0)),(1,(0,0,1,1,0,0)),(-1,(0,0,1,1,1,0)),(2,(0,0,1,1,1,1))]
def typedRow412 : LPoly := [(-1,(0,1,-1,0,0,-1)),(-3,(0,1,0,0,0,-1)),(1,(0,1,0,1,1,0)),(1,(0,1,1,1,1,0))]
def typedRow413 : LPoly := (typedRow411++typedRow412)
def SixDet13S2_0_1_2_5_6_7_8_9_10Val : UPoly := [(2,typedRow402),(3,typedRow403),(4,typedRow404),(5,typedRow405),(6,typedRow406),(7,typedRow407),(8,typedRow410),(9,typedRow413)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet13S2_0_1_2_5_6_7_8_9_10 : detFuel 9 SixDet13M [0, 1, 2, 5, 6, 7, 8, 9, 10] 2 = SixDet13S2_0_1_2_5_6_7_8_9_10Val := by
  change addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 8 SixDet13M [0, 2, 5, 6, 7, 8, 9, 10] 3))) (addUP (mulEntry (Entry.diag 2) (detFuel 8 SixDet13M [0, 1, 5, 6, 7, 8, 9, 10] 3)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, -1, 0, 0)) (detFuel 8 SixDet13M [0, 1, 2, 6, 7, 8, 9, 10] 3))) ([]))) = SixDet13S2_0_1_2_5_6_7_8_9_10Val
  rw [SixDet13S3_0_2_5_6_7_8_9_10, SixDet13S3_0_1_5_6_7_8_9_10, SixDet13S3_0_1_2_6_7_8_9_10]
  all_goals decide +kernel

def typedRow414 : LPoly := [(1,(0,0,0,0,0,0))]
def typedRow415 : LPoly := [(-1,(0,0,0,-1,0,0)),(18,(0,0,0,0,0,0)),(-1,(1,0,0,0,0,0))]
def typedRow416 : LPoly := [(-14,(0,0,0,-1,0,0)),(127,(0,0,0,0,0,0)),(-14,(1,0,0,0,0,0))]
def typedRow417 : LPoly := [(1,(-1,0,0,0,1,0)),(1,(0,-1,0,0,0,1)),(1,(0,0,-1,0,0,0)),(-71,(0,0,0,-1,0,0)),(448,(0,0,0,0,0,0)),(-1,(0,0,0,0,1,0)),(1,(0,0,1,0,0,0)),(1,(0,1,0,0,0,-1)),(-1,(1,0,0,-1,-1,0)),(1,(1,0,0,0,-1,0)),(-72,(1,0,0,0,0,0)),(-1,(1,1,0,0,0,0))]
def typedRow418 : LPoly := [(9,(-1,0,0,0,1,0)),(-1,(0,-1,0,-1,0,1)),(8,(0,-1,0,0,0,1)),(-1,(0,0,-1,-1,0,0)),(9,(0,0,-1,0,0,0)),(-161,(0,0,0,-1,0,0)),(833,(0,0,0,0,0,0)),(-9,(0,0,0,0,1,0)),(-1,(0,0,1,-1,0,0)),(9,(0,0,1,0,0,0)),(-1,(0,1,0,-1,0,-1)),(8,(0,1,0,0,0,-1)),(1,(0,1,0,0,1,0)),(-1,(1,-1,0,0,0,1)),(-1,(1,0,-1,0,0,0)),(-9,(1,0,0,-1,-1,0)),(9,(1,0,0,0,-1,0)),(-169,(1,0,0,0,0,0)),(-1,(1,0,1,0,0,0)),(-1,(1,1,0,0,0,-1))]
def typedRow419 : LPoly := [(-8,(1,1,0,0,0,0))]
def typedRow420 : LPoly := (typedRow418++typedRow419)
def typedRow421 : LPoly := [(1,(-1,-1,0,0,1,1)),(25,(-1,0,0,0,1,0)),(-4,(0,-1,0,-1,0,1)),(21,(0,-1,0,0,0,1)),(-1,(0,-1,0,0,1,1)),(1,(0,-1,1,0,0,1)),(-5,(0,0,-1,-1,0,0)),(25,(0,0,-1,0,0,0)),(-162,(0,0,0,-1,0,0)),(789,(0,0,0,0,0,0)),(-25,(0,0,0,0,1,0)),(-1,(0,0,0,0,1,1)),(-5,(0,0,1,-1,0,0)),(25,(0,0,1,0,0,0)),(1,(0,1,-1,0,0,-1)),(-4,(0,1,0,-1,0,-1)),(21,(0,1,0,0,0,-1)),(5,(0,1,0,0,1,0)),(-5,(1,-1,0,0,0,1)),(-5,(1,0,-1,0,0,0))]
def typedRow422 : LPoly := [(-25,(1,0,0,-1,-1,0)),(25,(1,0,0,0,-1,0)),(-183,(1,0,0,0,0,0)),(-1,(1,0,0,0,0,1)),(-5,(1,0,1,0,0,0)),(-1,(1,1,0,-1,-1,-1)),(1,(1,1,0,0,-1,-1)),(-5,(1,1,0,0,0,-1)),(-21,(1,1,0,0,0,0)),(-1,(1,1,1,0,0,0))]
def typedRow423 : LPoly := (typedRow421++typedRow422)
def typedRow424 : LPoly := [(4,(-1,-1,0,0,1,1)),(1,(-1,0,-1,0,1,0)),(23,(-1,0,0,0,1,0)),(1,(-1,0,1,0,1,0)),(-3,(0,-1,0,-1,0,1)),(20,(0,-1,0,0,0,1)),(-4,(0,-1,0,0,1,1)),(-1,(0,-1,1,-1,0,1)),(4,(0,-1,1,0,0,1)),(-5,(0,0,-1,-1,0,0)),(23,(0,0,-1,0,0,0)),(-1,(0,0,-1,0,1,0)),(-63,(0,0,0,-1,0,0)),(339,(0,0,0,0,0,0)),(-23,(0,0,0,0,1,0)),(-3,(0,0,0,0,1,1)),(-5,(0,0,1,-1,0,0)),(23,(0,0,1,0,0,0)),(-1,(0,0,1,0,1,0)),(1,(0,0,1,0,1,1))]
def typedRow425 : LPoly := [(-1,(0,1,-1,-1,0,-1)),(4,(0,1,-1,0,0,-1)),(-3,(0,1,0,-1,0,-1)),(20,(0,1,0,0,0,-1)),(6,(0,1,0,0,1,0)),(1,(0,1,1,0,1,0)),(-7,(1,-1,0,0,0,1)),(-1,(1,-1,1,0,0,1)),(-1,(1,0,-1,-1,-1,0)),(1,(1,0,-1,0,-1,0)),(-5,(1,0,-1,0,0,0)),(-23,(1,0,0,-1,-1,0)),(23,(1,0,0,0,-1,0)),(-83,(1,0,0,0,0,0)),(-3,(1,0,0,0,0,1)),(-1,(1,0,1,-1,-1,0)),(1,(1,0,1,0,-1,0)),(-5,(1,0,1,0,0,0)),(1,(1,0,1,0,0,1)),(-1,(1,1,-1,0,0,-1))]
def typedRow426 : LPoly := [(-4,(1,1,0,-1,-1,-1)),(4,(1,1,0,0,-1,-1)),(-7,(1,1,0,0,0,-1)),(-20,(1,1,0,0,0,0)),(-4,(1,1,1,0,0,0))]
def typedRow427 : LPoly := (typedRow424++(typedRow425++typedRow426))
def typedRow428 : LPoly := [(3,(-1,-1,0,0,1,1)),(1,(-1,-1,1,0,1,1)),(1,(-1,0,-1,0,1,0)),(5,(-1,0,0,0,1,0)),(1,(-1,0,1,0,1,0)),(6,(0,-1,0,0,0,1)),(-3,(0,-1,0,0,1,1)),(2,(0,-1,1,0,0,1)),(-1,(0,-1,1,0,1,1)),(-1,(0,0,-1,-1,0,0)),(6,(0,0,-1,0,0,0)),(-1,(0,0,-1,0,1,0)),(-6,(0,0,0,-1,0,0)),(48,(0,0,0,0,0,0)),(-5,(0,0,0,0,1,0)),(-2,(0,0,0,0,1,1)),(-1,(0,0,1,-1,0,0)),(6,(0,0,1,0,0,0)),(-1,(0,0,1,0,1,0)),(2,(0,0,1,0,1,1))]
def typedRow429 : LPoly := [(2,(0,1,-1,0,0,-1)),(6,(0,1,0,0,0,-1)),(1,(0,1,0,0,1,0)),(1,(0,1,1,0,1,0)),(-3,(1,-1,0,0,0,1)),(-1,(1,-1,1,0,0,1)),(-1,(1,0,-1,-1,-1,0)),(1,(1,0,-1,0,-1,0)),(-1,(1,0,-1,0,0,0)),(-5,(1,0,0,-1,-1,0)),(5,(1,0,0,0,-1,0)),(-11,(1,0,0,0,0,0)),(-2,(1,0,0,0,0,1)),(-1,(1,0,1,-1,-1,0)),(1,(1,0,1,0,-1,0)),(-1,(1,0,1,0,0,0)),(1,(1,0,1,0,0,1)),(-1,(1,1,-1,-1,-1,-1)),(1,(1,1,-1,0,-1,-1)),(-1,(1,1,-1,0,0,-1))]
def typedRow430 : LPoly := [(-3,(1,1,0,-1,-1,-1)),(3,(1,1,0,0,-1,-1)),(-3,(1,1,0,0,0,-1)),(-5,(1,1,0,0,0,0)),(-3,(1,1,1,0,0,0))]
def typedRow431 : LPoly := (typedRow428++(typedRow429++typedRow430))
def SixDet13S2_0_1_3_5_6_7_8_9_10Val : UPoly := [(2,typedRow414),(3,typedRow415),(4,typedRow416),(5,typedRow417),(6,typedRow420),(7,typedRow423),(8,typedRow427),(9,typedRow431)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet13S2_0_1_3_5_6_7_8_9_10 : detFuel 9 SixDet13M [0, 1, 3, 5, 6, 7, 8, 9, 10] 2 = SixDet13S2_0_1_3_5_6_7_8_9_10Val := by
  change addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 8 SixDet13M [0, 3, 5, 6, 7, 8, 9, 10] 3))) (addUP (mulEntry (Entry.off (0, 0, 0, -1, 0, 0)) (detFuel 8 SixDet13M [0, 1, 5, 6, 7, 8, 9, 10] 3)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, -1, 0, 0)) (detFuel 8 SixDet13M [0, 1, 3, 6, 7, 8, 9, 10] 3))) ([]))) = SixDet13S2_0_1_3_5_6_7_8_9_10Val
  rw [SixDet13S3_0_3_5_6_7_8_9_10, SixDet13S3_0_1_5_6_7_8_9_10, SixDet13S3_0_1_3_6_7_8_9_10]
  all_goals decide +kernel

def typedRow432 : LPoly := [(-1,(0,0,0,0,0,0))]
def typedRow433 : LPoly := [(1,(-1,0,0,0,0,0)),(-18,(0,0,0,0,0,0))]
def typedRow434 : LPoly := [(14,(-1,0,0,0,0,0)),(-127,(0,0,0,0,0,0))]
def typedRow435 : LPoly := [(1,(-1,-1,0,0,0,0)),(72,(-1,0,0,0,0,0)),(-1,(0,-1,0,0,0,0)),(-1,(0,-1,0,0,0,1)),(-1,(0,0,-1,0,0,0)),(-1,(0,0,0,-1,-1,0)),(1,(0,0,0,0,-1,0)),(-449,(0,0,0,0,0,0)),(-1,(0,0,1,0,0,0)),(-1,(0,1,0,0,0,-1)),(-1,(0,1,0,0,0,0))]
def typedRow436 : LPoly := [(8,(-1,-1,0,0,0,0)),(1,(-1,-1,0,0,0,1)),(1,(-1,0,-1,0,0,0)),(169,(-1,0,0,0,0,0)),(1,(-1,0,1,0,0,0)),(1,(-1,1,0,0,0,-1)),(1,(0,-1,0,-1,-1,0)),(-1,(0,-1,0,0,-1,0)),(-8,(0,-1,0,0,0,0)),(-8,(0,-1,0,0,0,1)),(-9,(0,0,-1,0,0,0)),(-9,(0,0,0,-1,-1,0)),(9,(0,0,0,0,-1,0)),(-842,(0,0,0,0,0,0)),(-9,(0,0,1,0,0,0)),(-8,(0,1,0,0,0,-1)),(-8,(0,1,0,0,0,0))]
def typedRow437 : LPoly := [(1,(-1,-1,-1,0,0,0)),(21,(-1,-1,0,0,0,0)),(5,(-1,-1,0,0,0,1)),(5,(-1,0,-1,0,0,0)),(1,(-1,0,0,0,0,-1)),(183,(-1,0,0,0,0,0)),(5,(-1,0,1,0,0,0)),(5,(-1,1,0,0,0,-1)),(-1,(0,-1,-1,0,0,0)),(5,(0,-1,0,-1,-1,0)),(-5,(0,-1,0,0,-1,0)),(-21,(0,-1,0,0,0,0)),(-21,(0,-1,0,0,0,1)),(-1,(0,-1,1,0,0,1)),(-26,(0,0,-1,0,0,0)),(-1,(0,0,0,-1,-1,-1)),(-25,(0,0,0,-1,-1,0)),(1,(0,0,0,0,-1,-1)),(25,(0,0,0,0,-1,0)),(-1,(0,0,0,0,0,-1))]
def typedRow438 : LPoly := [(-815,(0,0,0,0,0,0)),(-1,(0,0,0,0,0,1)),(-26,(0,0,1,0,0,0)),(-1,(0,1,-1,0,0,-1)),(-1,(0,1,0,-1,-1,-1)),(1,(0,1,0,0,-1,-1)),(-21,(0,1,0,0,0,-1)),(-21,(0,1,0,0,0,0)),(-1,(0,1,1,0,0,0))]
def typedRow439 : LPoly := (typedRow437++typedRow438)
def typedRow440 : LPoly := [(4,(-1,-1,-1,0,0,0)),(20,(-1,-1,0,0,0,0)),(7,(-1,-1,0,0,0,1)),(1,(-1,-1,1,0,0,1)),(-1,(-1,0,-1,0,0,-1)),(5,(-1,0,-1,0,0,0)),(3,(-1,0,0,0,0,-1)),(83,(-1,0,0,0,0,0)),(5,(-1,0,1,0,0,0)),(1,(-1,1,-1,0,0,-1)),(7,(-1,1,0,0,0,-1)),(1,(0,-1,-1,-1,-1,0)),(-1,(0,-1,-1,0,-1,0)),(-4,(0,-1,-1,0,0,0)),(6,(0,-1,0,-1,-1,0)),(-6,(0,-1,0,0,-1,0)),(-20,(0,-1,0,0,0,0)),(-21,(0,-1,0,0,0,1)),(-4,(0,-1,1,0,0,1)),(1,(0,0,-1,-1,-1,-1))]
def typedRow441 : LPoly := [(-1,(0,0,-1,-1,-1,0)),(-1,(0,0,-1,0,-1,-1)),(1,(0,0,-1,0,-1,0)),(1,(0,0,-1,0,0,-1)),(-27,(0,0,-1,0,0,0)),(-3,(0,0,0,-1,-1,-1)),(-23,(0,0,0,-1,-1,0)),(3,(0,0,0,0,-1,-1)),(23,(0,0,0,0,-1,0)),(-3,(0,0,0,0,0,-1)),(-364,(0,0,0,0,0,0)),(-3,(0,0,0,0,0,1)),(-1,(0,0,1,-1,-1,0)),(1,(0,0,1,0,-1,0)),(-27,(0,0,1,0,0,0)),(1,(0,0,1,0,0,1)),(-4,(0,1,-1,0,0,-1)),(-4,(0,1,0,-1,-1,-1)),(4,(0,1,0,0,-1,-1)),(-21,(0,1,0,0,0,-1))]
def typedRow442 : LPoly := [(-20,(0,1,0,0,0,0)),(-4,(0,1,1,0,0,0))]
def typedRow443 : LPoly := (typedRow440++(typedRow441++typedRow442))
def typedRow444 : LPoly := [(3,(-1,-1,-1,0,0,0)),(5,(-1,-1,0,0,0,0)),(3,(-1,-1,0,0,0,1)),(1,(-1,-1,1,0,0,1)),(-1,(-1,0,-1,0,0,-1)),(1,(-1,0,-1,0,0,0)),(2,(-1,0,0,0,0,-1)),(11,(-1,0,0,0,0,0)),(1,(-1,0,1,0,0,0)),(1,(-1,1,-1,0,0,-1)),(3,(-1,1,0,0,0,-1)),(1,(0,-1,-1,-1,-1,0)),(-1,(0,-1,-1,0,-1,0)),(-3,(0,-1,-1,0,0,0)),(1,(0,-1,0,-1,-1,0)),(-1,(0,-1,0,0,-1,0)),(-5,(0,-1,0,0,0,0)),(-7,(0,-1,0,0,0,1)),(-3,(0,-1,1,0,0,1)),(2,(0,0,-1,-1,-1,-1))]
def typedRow445 : LPoly := [(-1,(0,0,-1,-1,-1,0)),(-2,(0,0,-1,0,-1,-1)),(1,(0,0,-1,0,-1,0)),(1,(0,0,-1,0,0,-1)),(-9,(0,0,-1,0,0,0)),(-2,(0,0,0,-1,-1,-1)),(-5,(0,0,0,-1,-1,0)),(2,(0,0,0,0,-1,-1)),(5,(0,0,0,0,-1,0)),(-2,(0,0,0,0,0,-1)),(-54,(0,0,0,0,0,0)),(-2,(0,0,0,0,0,1)),(-1,(0,0,1,-1,-1,0)),(1,(0,0,1,0,-1,0)),(-9,(0,0,1,0,0,0)),(1,(0,0,1,0,0,1)),(-1,(0,1,-1,-1,-1,-1)),(1,(0,1,-1,0,-1,-1)),(-3,(0,1,-1,0,0,-1)),(-3,(0,1,0,-1,-1,-1))]
def typedRow446 : LPoly := [(3,(0,1,0,0,-1,-1)),(-7,(0,1,0,0,0,-1)),(-5,(0,1,0,0,0,0)),(-3,(0,1,1,0,0,0))]
def typedRow447 : LPoly := (typedRow444++(typedRow445++typedRow446))
def SixDet13S2_0_1_4_5_6_7_8_9_10Val : UPoly := [(2,typedRow432),(3,typedRow433),(4,typedRow434),(5,typedRow435),(6,typedRow436),(7,typedRow439),(8,typedRow443),(9,typedRow447)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet13S2_0_1_4_5_6_7_8_9_10 : detFuel 9 SixDet13M [0, 1, 4, 5, 6, 7, 8, 9, 10] 2 = SixDet13S2_0_1_4_5_6_7_8_9_10Val := by
  change addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 8 SixDet13M [0, 4, 5, 6, 7, 8, 9, 10] 3))) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, -1, 0, 0)) (detFuel 8 SixDet13M [0, 1, 4, 6, 7, 8, 9, 10] 3))) ([])) = SixDet13S2_0_1_4_5_6_7_8_9_10Val
  rw [SixDet13S3_0_4_5_6_7_8_9_10, SixDet13S3_0_1_4_6_7_8_9_10]
  all_goals decide +kernel

def typedRow448 : LPoly := [(1,(0,0,0,0,0,0))]
def typedRow449 : LPoly := [(20,(0,0,0,0,0,0)),(-1,(1,0,0,0,0,0))]
def typedRow450 : LPoly := [(161,(0,0,0,0,0,0)),(-16,(1,0,0,0,0,0))]
def typedRow451 : LPoly := [(1,(-1,0,0,0,1,0)),(1,(0,-1,0,0,0,1)),(1,(0,0,-1,0,0,0)),(673,(0,0,0,0,0,0)),(-1,(0,0,0,0,1,0)),(1,(0,0,1,0,0,0)),(1,(0,1,0,0,0,-1)),(1,(1,0,0,0,-1,0)),(-99,(1,0,0,0,0,0)),(-1,(1,1,0,0,0,0))]
def typedRow452 : LPoly := [(10,(-1,0,0,0,1,0)),(10,(0,-1,0,0,0,1)),(11,(0,0,-1,0,0,0)),(1573,(0,0,0,0,0,0)),(-10,(0,0,0,0,1,0)),(11,(0,0,1,0,0,0)),(10,(0,1,0,0,0,-1)),(1,(0,1,0,0,1,0)),(-1,(1,-1,0,0,0,1)),(-1,(1,0,-1,0,0,0)),(10,(1,0,0,0,-1,0)),(-301,(1,0,0,0,0,0)),(-1,(1,0,1,0,0,0)),(-1,(1,1,0,0,0,-1)),(-10,(1,1,0,0,0,0))]
def typedRow453 : LPoly := [(1,(-1,-1,0,0,1,1)),(34,(-1,0,0,0,1,0)),(35,(0,-1,0,0,0,1)),(-1,(0,-1,0,0,1,1)),(1,(0,-1,1,0,0,1)),(41,(0,0,-1,0,0,0)),(2064,(0,0,0,0,0,0)),(-34,(0,0,0,0,1,0)),(-1,(0,0,0,0,1,1)),(41,(0,0,1,0,0,0)),(1,(0,1,-1,0,0,-1)),(35,(0,1,0,0,0,-1)),(6,(0,1,0,0,1,0)),(-7,(1,-1,0,0,0,1)),(-7,(1,0,-1,0,0,0)),(34,(1,0,0,0,-1,0)),(-471,(1,0,0,0,0,0)),(-1,(1,0,0,0,0,1)),(-7,(1,0,1,0,0,0)),(1,(1,1,0,0,-1,-1))]
def typedRow454 : LPoly := [(-7,(1,1,0,0,0,-1)),(-36,(1,1,0,0,0,0)),(-1,(1,1,1,0,0,0))]
def typedRow455 : LPoly := (typedRow453++typedRow454)
def typedRow456 : LPoly := [(5,(-1,-1,0,0,1,1)),(1,(-1,0,-1,0,1,0)),(48,(-1,0,0,0,1,0)),(1,(-1,0,1,0,1,0)),(52,(0,-1,0,0,0,1)),(-5,(0,-1,0,0,1,1)),(6,(0,-1,1,0,0,1)),(62,(0,0,-1,0,0,0)),(-1,(0,0,-1,0,1,0)),(1449,(0,0,0,0,0,0)),(-48,(0,0,0,0,1,0)),(-4,(0,0,0,0,1,1)),(62,(0,0,1,0,0,0)),(-1,(0,0,1,0,1,0)),(1,(0,0,1,0,1,1)),(6,(0,1,-1,0,0,-1)),(52,(0,1,0,0,0,-1)),(11,(0,1,0,0,1,0)),(1,(0,1,1,0,1,0)),(-16,(1,-1,0,0,0,1))]
def typedRow457 : LPoly := [(-1,(1,-1,1,0,0,1)),(1,(1,0,-1,0,-1,0)),(-14,(1,0,-1,0,0,0)),(48,(1,0,0,0,-1,0)),(-362,(1,0,0,0,0,0)),(-5,(1,0,0,0,0,1)),(1,(1,0,1,0,-1,0)),(-14,(1,0,1,0,0,0)),(1,(1,0,1,0,0,1)),(-1,(1,1,-1,0,0,-1)),(5,(1,1,0,0,-1,-1)),(-16,(1,1,0,0,0,-1)),(-56,(1,1,0,0,0,0)),(-6,(1,1,1,0,0,0))]
def typedRow458 : LPoly := (typedRow456++typedRow457)
def typedRow459 : LPoly := [(7,(-1,-1,0,0,1,1)),(1,(-1,-1,1,0,1,1)),(2,(-1,0,-1,0,1,0)),(28,(-1,0,0,0,1,0)),(2,(-1,0,1,0,1,0)),(32,(0,-1,0,0,0,1)),(-7,(0,-1,0,0,1,1)),(8,(0,-1,1,0,0,1)),(-1,(0,-1,1,0,1,1)),(37,(0,0,-1,0,0,0)),(-2,(0,0,-1,0,1,0)),(481,(0,0,0,0,0,0)),(-28,(0,0,0,0,1,0)),(-5,(0,0,0,0,1,1)),(37,(0,0,1,0,0,0)),(-2,(0,0,1,0,1,0)),(3,(0,0,1,0,1,1)),(8,(0,1,-1,0,0,-1)),(32,(0,1,0,0,0,-1)),(7,(0,1,0,0,1,0))]
def typedRow460 : LPoly := [(2,(0,1,1,0,1,0)),(-13,(1,-1,0,0,0,1)),(-3,(1,-1,1,0,0,1)),(2,(1,0,-1,0,-1,0)),(-8,(1,0,-1,0,0,0)),(28,(1,0,0,0,-1,0)),(-119,(1,0,0,0,0,0)),(-7,(1,0,0,0,0,1)),(2,(1,0,1,0,-1,0)),(-8,(1,0,1,0,0,0)),(3,(1,0,1,0,0,1)),(1,(1,1,-1,0,-1,-1)),(-3,(1,1,-1,0,0,-1)),(7,(1,1,0,0,-1,-1)),(-13,(1,1,0,0,0,-1)),(-35,(1,1,0,0,0,0)),(-10,(1,1,1,0,0,0))]
def typedRow461 : LPoly := (typedRow459++typedRow460)
def typedRow462 : LPoly := [(3,(-1,-1,0,0,1,1)),(1,(-1,-1,1,0,1,1)),(1,(-1,0,-1,0,1,0)),(5,(-1,0,0,0,1,0)),(1,(-1,0,1,0,1,0)),(6,(0,-1,0,0,0,1)),(-3,(0,-1,0,0,1,1)),(2,(0,-1,1,0,0,1)),(-1,(0,-1,1,0,1,1)),(7,(0,0,-1,0,0,0)),(-1,(0,0,-1,0,1,0)),(55,(0,0,0,0,0,0)),(-5,(0,0,0,0,1,0)),(-2,(0,0,0,0,1,1)),(7,(0,0,1,0,0,0)),(-1,(0,0,1,0,1,0)),(2,(0,0,1,0,1,1)),(2,(0,1,-1,0,0,-1)),(6,(0,1,0,0,0,-1)),(1,(0,1,0,0,1,0))]
def typedRow463 : LPoly := [(1,(0,1,1,0,1,0)),(-3,(1,-1,0,0,0,1)),(-1,(1,-1,1,0,0,1)),(1,(1,0,-1,0,-1,0)),(-1,(1,0,-1,0,0,0)),(5,(1,0,0,0,-1,0)),(-12,(1,0,0,0,0,0)),(-2,(1,0,0,0,0,1)),(1,(1,0,1,0,-1,0)),(-1,(1,0,1,0,0,0)),(1,(1,0,1,0,0,1)),(1,(1,1,-1,0,-1,-1)),(-1,(1,1,-1,0,0,-1)),(3,(1,1,0,0,-1,-1)),(-3,(1,1,0,0,0,-1)),(-6,(1,1,0,0,0,0)),(-4,(1,1,1,0,0,0))]
def typedRow464 : LPoly := (typedRow462++typedRow463)
def SixDet13S2_0_2_3_5_6_7_8_9_10Val : UPoly := [(1,typedRow448),(2,typedRow449),(3,typedRow450),(4,typedRow451),(5,typedRow452),(6,typedRow455),(7,typedRow458),(8,typedRow461),(9,typedRow464)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet13S2_0_2_3_5_6_7_8_9_10 : detFuel 9 SixDet13M [0, 2, 3, 5, 6, 7, 8, 9, 10] 2 = SixDet13S2_0_2_3_5_6_7_8_9_10Val := by
  change addUP (negUP (mulEntry (Entry.diag 2) (detFuel 8 SixDet13M [0, 3, 5, 6, 7, 8, 9, 10] 3))) (addUP (mulEntry (Entry.off (0, 0, 0, -1, 0, 0)) (detFuel 8 SixDet13M [0, 2, 5, 6, 7, 8, 9, 10] 3)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, -1, 0, 0)) (detFuel 8 SixDet13M [0, 2, 3, 6, 7, 8, 9, 10] 3))) ([]))) = SixDet13S2_0_2_3_5_6_7_8_9_10Val
  rw [SixDet13S3_0_3_5_6_7_8_9_10, SixDet13S3_0_2_5_6_7_8_9_10, SixDet13S3_0_2_3_6_7_8_9_10]
  all_goals decide +kernel

def typedRow465 : LPoly := [(-1,(0,0,0,0,0,0))]
def typedRow466 : LPoly := [(1,(-1,0,0,0,0,0)),(-20,(0,0,0,0,0,0))]
def typedRow467 : LPoly := [(16,(-1,0,0,0,0,0)),(-162,(0,0,0,0,0,0))]
def typedRow468 : LPoly := [(1,(-1,-1,0,0,0,0)),(99,(-1,0,0,0,0,0)),(-1,(0,-1,0,0,0,0)),(-1,(0,-1,0,0,0,1)),(-1,(0,0,-1,0,0,0)),(1,(0,0,0,0,-1,0)),(-687,(0,0,0,0,0,0)),(-1,(0,0,1,0,0,0)),(-1,(0,1,0,0,0,-1)),(-1,(0,1,0,0,0,0))]
def typedRow469 : LPoly := [(10,(-1,-1,0,0,0,0)),(1,(-1,-1,0,0,0,1)),(1,(-1,0,-1,0,0,0)),(301,(-1,0,0,0,0,0)),(1,(-1,0,1,0,0,0)),(1,(-1,1,0,0,0,-1)),(-1,(0,-1,0,0,-1,0)),(-10,(0,-1,0,0,0,0)),(-10,(0,-1,0,0,0,1)),(-11,(0,0,-1,0,0,0)),(10,(0,0,0,0,-1,0)),(-1643,(0,0,0,0,0,0)),(-11,(0,0,1,0,0,0)),(-10,(0,1,0,0,0,-1)),(-10,(0,1,0,0,0,0))]
def typedRow470 : LPoly := [(1,(-1,-1,-1,0,0,0)),(36,(-1,-1,0,0,0,0)),(7,(-1,-1,0,0,0,1)),(7,(-1,0,-1,0,0,0)),(1,(-1,0,0,0,0,-1)),(471,(-1,0,0,0,0,0)),(7,(-1,0,1,0,0,0)),(7,(-1,1,0,0,0,-1)),(-1,(0,-1,-1,0,0,0)),(-6,(0,-1,0,0,-1,0)),(-36,(0,-1,0,0,0,0)),(-36,(0,-1,0,0,0,1)),(-1,(0,-1,1,0,0,1)),(-43,(0,0,-1,0,0,0)),(1,(0,0,0,0,-1,-1)),(34,(0,0,0,0,-1,0)),(-1,(0,0,0,0,0,-1)),(-2219,(0,0,0,0,0,0)),(-1,(0,0,0,0,0,1)),(-43,(0,0,1,0,0,0))]
def typedRow471 : LPoly := [(-1,(0,1,-1,0,0,-1)),(1,(0,1,0,0,-1,-1)),(-36,(0,1,0,0,0,-1)),(-36,(0,1,0,0,0,0)),(-1,(0,1,1,0,0,0))]
def typedRow472 : LPoly := (typedRow470++typedRow471)
def typedRow473 : LPoly := [(6,(-1,-1,-1,0,0,0)),(56,(-1,-1,0,0,0,0)),(16,(-1,-1,0,0,0,1)),(1,(-1,-1,1,0,0,1)),(-1,(-1,0,-1,0,0,-1)),(14,(-1,0,-1,0,0,0)),(5,(-1,0,0,0,0,-1)),(362,(-1,0,0,0,0,0)),(14,(-1,0,1,0,0,0)),(1,(-1,1,-1,0,0,-1)),(16,(-1,1,0,0,0,-1)),(-1,(0,-1,-1,0,-1,0)),(-6,(0,-1,-1,0,0,0)),(-11,(0,-1,0,0,-1,0)),(-56,(0,-1,0,0,0,0)),(-56,(0,-1,0,0,0,1)),(-6,(0,-1,1,0,0,1)),(-1,(0,0,-1,0,-1,-1)),(1,(0,0,-1,0,-1,0)),(1,(0,0,-1,0,0,-1))]
def typedRow474 : LPoly := [(-72,(0,0,-1,0,0,0)),(4,(0,0,0,0,-1,-1)),(48,(0,0,0,0,-1,0)),(-5,(0,0,0,0,0,-1)),(-1601,(0,0,0,0,0,0)),(-5,(0,0,0,0,0,1)),(1,(0,0,1,0,-1,0)),(-72,(0,0,1,0,0,0)),(1,(0,0,1,0,0,1)),(-6,(0,1,-1,0,0,-1)),(5,(0,1,0,0,-1,-1)),(-56,(0,1,0,0,0,-1)),(-56,(0,1,0,0,0,0)),(-6,(0,1,1,0,0,0))]
def typedRow475 : LPoly := (typedRow473++typedRow474)
def typedRow476 : LPoly := [(10,(-1,-1,-1,0,0,0)),(35,(-1,-1,0,0,0,0)),(13,(-1,-1,0,0,0,1)),(3,(-1,-1,1,0,0,1)),(-3,(-1,0,-1,0,0,-1)),(8,(-1,0,-1,0,0,0)),(7,(-1,0,0,0,0,-1)),(119,(-1,0,0,0,0,0)),(8,(-1,0,1,0,0,0)),(3,(-1,1,-1,0,0,-1)),(13,(-1,1,0,0,0,-1)),(-2,(0,-1,-1,0,-1,0)),(-10,(0,-1,-1,0,0,0)),(-7,(0,-1,0,0,-1,0)),(-35,(0,-1,0,0,0,0)),(-35,(0,-1,0,0,0,1)),(-10,(0,-1,1,0,0,1)),(-3,(0,0,-1,0,-1,-1)),(2,(0,0,-1,0,-1,0)),(3,(0,0,-1,0,0,-1))]
def typedRow477 : LPoly := [(-49,(0,0,-1,0,0,0)),(5,(0,0,0,0,-1,-1)),(28,(0,0,0,0,-1,0)),(-7,(0,0,0,0,0,-1)),(-542,(0,0,0,0,0,0)),(-7,(0,0,0,0,0,1)),(2,(0,0,1,0,-1,0)),(-49,(0,0,1,0,0,0)),(3,(0,0,1,0,0,1)),(1,(0,1,-1,0,-1,-1)),(-10,(0,1,-1,0,0,-1)),(7,(0,1,0,0,-1,-1)),(-35,(0,1,0,0,0,-1)),(-35,(0,1,0,0,0,0)),(-10,(0,1,1,0,0,0))]
def typedRow478 : LPoly := (typedRow476++typedRow477)
def typedRow479 : LPoly := [(4,(-1,-1,-1,0,0,0)),(6,(-1,-1,0,0,0,0)),(3,(-1,-1,0,0,0,1)),(1,(-1,-1,1,0,0,1)),(-1,(-1,0,-1,0,0,-1)),(1,(-1,0,-1,0,0,0)),(2,(-1,0,0,0,0,-1)),(12,(-1,0,0,0,0,0)),(1,(-1,0,1,0,0,0)),(1,(-1,1,-1,0,0,-1)),(3,(-1,1,0,0,0,-1)),(-1,(0,-1,-1,0,-1,0)),(-4,(0,-1,-1,0,0,0)),(-1,(0,-1,0,0,-1,0)),(-6,(0,-1,0,0,0,0)),(-7,(0,-1,0,0,0,1)),(-3,(0,-1,1,0,0,1)),(-2,(0,0,-1,0,-1,-1)),(1,(0,0,-1,0,-1,0)),(1,(0,0,-1,0,0,-1))]
def typedRow480 : LPoly := [(-11,(0,0,-1,0,0,0)),(2,(0,0,0,0,-1,-1)),(5,(0,0,0,0,-1,0)),(-2,(0,0,0,0,0,-1)),(-63,(0,0,0,0,0,0)),(-2,(0,0,0,0,0,1)),(1,(0,0,1,0,-1,0)),(-11,(0,0,1,0,0,0)),(1,(0,0,1,0,0,1)),(1,(0,1,-1,0,-1,-1)),(-3,(0,1,-1,0,0,-1)),(3,(0,1,0,0,-1,-1)),(-7,(0,1,0,0,0,-1)),(-6,(0,1,0,0,0,0)),(-4,(0,1,1,0,0,0))]
def typedRow481 : LPoly := (typedRow479++typedRow480)
def SixDet13S2_0_2_4_5_6_7_8_9_10Val : UPoly := [(1,typedRow465),(2,typedRow466),(3,typedRow467),(4,typedRow468),(5,typedRow469),(6,typedRow472),(7,typedRow475),(8,typedRow478),(9,typedRow481)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet13S2_0_2_4_5_6_7_8_9_10 : detFuel 9 SixDet13M [0, 2, 4, 5, 6, 7, 8, 9, 10] 2 = SixDet13S2_0_2_4_5_6_7_8_9_10Val := by
  change addUP (negUP (mulEntry (Entry.diag 2) (detFuel 8 SixDet13M [0, 4, 5, 6, 7, 8, 9, 10] 3))) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, -1, 0, 0)) (detFuel 8 SixDet13M [0, 2, 4, 6, 7, 8, 9, 10] 3))) ([])) = SixDet13S2_0_2_4_5_6_7_8_9_10Val
  rw [SixDet13S3_0_4_5_6_7_8_9_10, SixDet13S3_0_2_4_6_7_8_9_10]
  all_goals decide +kernel

def typedRow482 : LPoly := [(-1,(0,0,0,-1,0,0))]
def typedRow483 : LPoly := [(1,(-1,0,0,-1,0,0)),(-17,(0,0,0,-1,0,0))]
def typedRow484 : LPoly := [(13,(-1,0,0,-1,0,0)),(-1,(0,0,0,-1,-1,0)),(-111,(0,0,0,-1,0,0)),(-1,(1,0,0,-1,-1,0))]
def typedRow485 : LPoly := [(1,(-1,-1,0,-1,0,0)),(60,(-1,0,0,-1,0,0)),(1,(0,-1,0,-1,-1,0)),(-1,(0,-1,0,-1,0,0)),(-1,(0,-1,0,-1,0,1)),(-1,(0,0,-1,-1,0,0)),(-10,(0,0,0,-1,-1,0)),(-352,(0,0,0,-1,0,0)),(-1,(0,0,1,-1,0,0)),(-1,(0,1,0,-1,0,-1)),(-1,(0,1,0,-1,0,0)),(-11,(1,0,0,-1,-1,0))]
def typedRow486 : LPoly := [(7,(-1,-1,0,-1,0,0)),(1,(-1,-1,0,-1,0,1)),(1,(-1,0,-1,-1,0,0)),(119,(-1,0,0,-1,0,0)),(1,(-1,0,1,-1,0,0)),(1,(-1,1,0,-1,0,-1)),(7,(0,-1,0,-1,-1,0)),(-7,(0,-1,0,-1,0,0)),(-7,(0,-1,0,-1,0,1)),(-8,(0,0,-1,-1,0,0)),(-1,(0,0,0,-1,-1,-1)),(-34,(0,0,0,-1,-1,0)),(-562,(0,0,0,-1,0,0)),(-8,(0,0,1,-1,0,0)),(-1,(0,1,0,-1,-1,-1)),(-7,(0,1,0,-1,0,-1)),(-7,(0,1,0,-1,0,0)),(-1,(1,-1,0,-1,-1,0)),(-42,(1,0,0,-1,-1,0)),(-1,(1,1,0,-1,-1,-1))]
def typedRow487 : LPoly := [(1,(-1,-1,-1,-1,0,0)),(15,(-1,-1,0,-1,0,0)),(4,(-1,-1,0,-1,0,1)),(4,(-1,0,-1,-1,0,0)),(1,(-1,0,0,-1,0,-1)),(96,(-1,0,0,-1,0,0)),(4,(-1,0,1,-1,0,0)),(4,(-1,1,0,-1,0,-1)),(1,(0,-1,-1,-1,-1,0)),(-1,(0,-1,-1,-1,0,0)),(16,(0,-1,0,-1,-1,0)),(-15,(0,-1,0,-1,0,0)),(-14,(0,-1,0,-1,0,1)),(-1,(0,-1,1,-1,0,1)),(1,(0,0,-1,-1,-1,-1)),(-1,(0,0,-1,-1,-1,0)),(-19,(0,0,-1,-1,0,0)),(-5,(0,0,0,-1,-1,-1)),(-48,(0,0,0,-1,-1,0)),(-1,(0,0,0,-1,0,-1))]
def typedRow488 : LPoly := [(-422,(0,0,0,-1,0,0)),(-1,(0,0,0,-1,0,1)),(-1,(0,0,1,-1,-1,0)),(-19,(0,0,1,-1,0,0)),(-1,(0,1,-1,-1,0,-1)),(-5,(0,1,0,-1,-1,-1)),(-14,(0,1,0,-1,0,-1)),(-15,(0,1,0,-1,0,0)),(-1,(0,1,1,-1,0,0)),(-5,(1,-1,0,-1,-1,0)),(-1,(1,0,-1,-1,-1,0)),(1,(1,0,0,-1,-1,-1)),(-67,(1,0,0,-1,-1,0)),(-1,(1,0,1,-1,-1,0)),(-6,(1,1,0,-1,-1,-1))]
def typedRow489 : LPoly := (typedRow487++typedRow488)
def typedRow490 : LPoly := [(3,(-1,-1,-1,-1,0,0)),(10,(-1,-1,0,-1,0,0)),(3,(-1,-1,0,-1,0,1)),(1,(-1,-1,1,-1,0,1)),(-1,(-1,0,-1,-1,0,-1)),(2,(-1,0,-1,-1,0,0)),(2,(-1,0,0,-1,0,-1)),(25,(-1,0,0,-1,0,0)),(2,(-1,0,1,-1,0,0)),(1,(-1,1,-1,-1,0,-1)),(3,(-1,1,0,-1,0,-1)),(3,(0,-1,-1,-1,-1,0)),(-3,(0,-1,-1,-1,0,0)),(13,(0,-1,0,-1,-1,0)),(-10,(0,-1,0,-1,0,0)),(-7,(0,-1,0,-1,0,1)),(-3,(0,-1,1,-1,0,1)),(4,(0,0,-1,-1,-1,-1)),(-2,(0,0,-1,-1,-1,0)),(1,(0,0,-1,-1,0,-1))]
def typedRow491 : LPoly := [(-13,(0,0,-1,-1,0,0)),(-7,(0,0,0,-1,-1,-1)),(-28,(0,0,0,-1,-1,0)),(-2,(0,0,0,-1,0,-1)),(-124,(0,0,0,-1,0,0)),(-2,(0,0,0,-1,0,1)),(-2,(0,0,1,-1,-1,0)),(-13,(0,0,1,-1,0,0)),(1,(0,0,1,-1,0,1)),(-1,(0,1,-1,-1,-1,-1)),(-3,(0,1,-1,-1,0,-1)),(-7,(0,1,0,-1,-1,-1)),(-7,(0,1,0,-1,0,-1)),(-10,(0,1,0,-1,0,0)),(-3,(0,1,1,-1,0,0)),(-1,(1,-1,-1,-1,-1,0)),(-6,(1,-1,0,-1,-1,0)),(-1,(1,0,-1,-1,-1,-1)),(-3,(1,0,-1,-1,-1,0)),(2,(1,0,0,-1,-1,-1))]
def typedRow492 : LPoly := [(-42,(1,0,0,-1,-1,0)),(-3,(1,0,1,-1,-1,0)),(-1,(1,1,-1,-1,-1,-1)),(-10,(1,1,0,-1,-1,-1))]
def typedRow493 : LPoly := (typedRow490++(typedRow491++typedRow492))
def typedRow494 : LPoly := [(1,(-1,-1,-1,-1,0,0)),(1,(-1,-1,0,-1,0,0)),(1,(-1,0,0,-1,0,0)),(2,(0,-1,-1,-1,-1,0)),(-1,(0,-1,-1,-1,0,0)),(2,(0,-1,0,-1,-1,0)),(-1,(0,-1,0,-1,0,0)),(3,(0,0,-1,-1,-1,-1)),(-1,(0,0,-1,-1,-1,0)),(-2,(0,0,-1,-1,0,0)),(-2,(0,0,0,-1,-1,-1)),(-5,(0,0,0,-1,-1,0)),(-9,(0,0,0,-1,0,0)),(-1,(0,0,1,-1,-1,0)),(-2,(0,0,1,-1,0,0)),(-1,(0,1,-1,-1,-1,-1)),(-3,(0,1,0,-1,-1,-1)),(-1,(0,1,0,-1,0,0)),(-1,(0,1,1,-1,0,0)),(-1,(1,-1,-1,-1,-1,0))]
def typedRow495 : LPoly := [(-1,(1,-1,0,-1,-1,0)),(-1,(1,0,-1,-1,-1,-1)),(-2,(1,0,-1,-1,-1,0)),(-7,(1,0,0,-1,-1,0)),(-2,(1,0,1,-1,-1,0)),(-2,(1,1,-1,-1,-1,-1)),(-4,(1,1,0,-1,-1,-1))]
def typedRow496 : LPoly := (typedRow494++typedRow495)
def SixDet13S2_0_3_4_5_6_7_8_9_10Val : UPoly := [(2,typedRow482),(3,typedRow483),(4,typedRow484),(5,typedRow485),(6,typedRow486),(7,typedRow489),(8,typedRow493),(9,typedRow496)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet13S2_0_3_4_5_6_7_8_9_10 : detFuel 9 SixDet13M [0, 3, 4, 5, 6, 7, 8, 9, 10] 2 = SixDet13S2_0_3_4_5_6_7_8_9_10Val := by
  change addUP (negUP (mulEntry (Entry.off (0, 0, 0, -1, 0, 0)) (detFuel 8 SixDet13M [0, 4, 5, 6, 7, 8, 9, 10] 3))) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, -1, 0, 0)) (detFuel 8 SixDet13M [0, 3, 4, 6, 7, 8, 9, 10] 3))) ([])) = SixDet13S2_0_3_4_5_6_7_8_9_10Val
  rw [SixDet13S3_0_4_5_6_7_8_9_10, SixDet13S3_0_3_4_6_7_8_9_10]
  all_goals decide +kernel

def typedRow497 : LPoly := [(-1,(1,0,0,0,0,0))]
def typedRow498 : LPoly := [(-16,(1,0,0,0,0,0)),(1,(1,0,0,1,0,0))]
def typedRow499 : LPoly := [(-1,(0,0,0,0,1,0)),(-1,(0,0,0,1,1,0)),(-99,(1,0,0,0,0,0)),(13,(1,0,0,1,0,0)),(-1,(1,1,0,0,0,0))]
def typedRow500 : LPoly := [(-10,(0,0,0,0,1,0)),(-10,(0,0,0,1,1,0)),(1,(0,1,0,0,1,0)),(1,(0,1,0,1,1,0)),(-1,(1,-1,0,0,0,1)),(-1,(1,0,-1,0,0,0)),(-301,(1,0,0,0,0,0)),(60,(1,0,0,1,0,0)),(-1,(1,0,1,0,0,0)),(-1,(1,1,0,0,0,-1)),(-10,(1,1,0,0,0,0)),(1,(1,1,0,1,0,0))]
def typedRow501 : LPoly := [(-1,(0,-1,0,0,1,1)),(-1,(0,-1,0,1,1,1)),(-34,(0,0,0,0,1,0)),(-1,(0,0,0,0,1,1)),(-34,(0,0,0,1,1,0)),(-1,(0,0,0,1,1,1)),(6,(0,1,0,0,1,0)),(7,(0,1,0,1,1,0)),(-7,(1,-1,0,0,0,1)),(1,(1,-1,0,1,0,1)),(-7,(1,0,-1,0,0,0)),(1,(1,0,-1,1,0,0)),(-471,(1,0,0,0,0,0)),(-1,(1,0,0,0,0,1)),(119,(1,0,0,1,0,0)),(-7,(1,0,1,0,0,0)),(1,(1,0,1,1,0,0)),(-7,(1,1,0,0,0,-1)),(-36,(1,1,0,0,0,0)),(1,(1,1,0,1,0,-1))]
def typedRow502 : LPoly := [(7,(1,1,0,1,0,0)),(-1,(1,1,1,0,0,0))]
def typedRow503 : LPoly := (typedRow501++typedRow502)
def typedRow504 : LPoly := [(-5,(0,-1,0,0,1,1)),(-5,(0,-1,0,1,1,1)),(-1,(0,0,-1,0,1,0)),(-1,(0,0,-1,1,1,0)),(-48,(0,0,0,0,1,0)),(-4,(0,0,0,0,1,1)),(-48,(0,0,0,1,1,0)),(-5,(0,0,0,1,1,1)),(-1,(0,0,1,0,1,0)),(1,(0,0,1,0,1,1)),(-1,(0,0,1,1,1,0)),(1,(0,0,1,1,1,1)),(11,(0,1,0,0,1,0)),(16,(0,1,0,1,1,0)),(1,(0,1,1,0,1,0)),(1,(0,1,1,1,1,0)),(-16,(1,-1,0,0,0,1)),(4,(1,-1,0,1,0,1)),(-1,(1,-1,1,0,0,1)),(-14,(1,0,-1,0,0,0))]
def typedRow505 : LPoly := [(4,(1,0,-1,1,0,0)),(-362,(1,0,0,0,0,0)),(-5,(1,0,0,0,0,1)),(96,(1,0,0,1,0,0)),(1,(1,0,0,1,0,1)),(-14,(1,0,1,0,0,0)),(1,(1,0,1,0,0,1)),(4,(1,0,1,1,0,0)),(-1,(1,1,-1,0,0,-1)),(-16,(1,1,0,0,0,-1)),(-56,(1,1,0,0,0,0)),(4,(1,1,0,1,0,-1)),(15,(1,1,0,1,0,0)),(-6,(1,1,1,0,0,0)),(1,(1,1,1,1,0,0))]
def typedRow506 : LPoly := (typedRow504++typedRow505)
def typedRow507 : LPoly := [(-7,(0,-1,0,0,1,1)),(-7,(0,-1,0,1,1,1)),(-1,(0,-1,1,0,1,1)),(-1,(0,-1,1,1,1,1)),(-2,(0,0,-1,0,1,0)),(-2,(0,0,-1,1,1,0)),(-28,(0,0,0,0,1,0)),(-5,(0,0,0,0,1,1)),(-28,(0,0,0,1,1,0)),(-7,(0,0,0,1,1,1)),(-2,(0,0,1,0,1,0)),(3,(0,0,1,0,1,1)),(-2,(0,0,1,1,1,0)),(4,(0,0,1,1,1,1)),(7,(0,1,0,0,1,0)),(13,(0,1,0,1,1,0)),(2,(0,1,1,0,1,0)),(3,(0,1,1,1,1,0)),(-13,(1,-1,0,0,0,1)),(3,(1,-1,0,1,0,1))]
def typedRow508 : LPoly := [(-3,(1,-1,1,0,0,1)),(1,(1,-1,1,1,0,1)),(-8,(1,0,-1,0,0,0)),(2,(1,0,-1,1,0,0)),(-119,(1,0,0,0,0,0)),(-7,(1,0,0,0,0,1)),(25,(1,0,0,1,0,0)),(2,(1,0,0,1,0,1)),(-8,(1,0,1,0,0,0)),(3,(1,0,1,0,0,1)),(2,(1,0,1,1,0,0)),(-1,(1,0,1,1,0,1)),(-3,(1,1,-1,0,0,-1)),(1,(1,1,-1,1,0,-1)),(-13,(1,1,0,0,0,-1)),(-35,(1,1,0,0,0,0)),(3,(1,1,0,1,0,-1)),(10,(1,1,0,1,0,0)),(-10,(1,1,1,0,0,0)),(3,(1,1,1,1,0,0))]
def typedRow509 : LPoly := (typedRow507++typedRow508)
def typedRow510 : LPoly := [(-3,(0,-1,0,0,1,1)),(-3,(0,-1,0,1,1,1)),(-1,(0,-1,1,0,1,1)),(-1,(0,-1,1,1,1,1)),(-1,(0,0,-1,0,1,0)),(-1,(0,0,-1,1,1,0)),(-5,(0,0,0,0,1,0)),(-2,(0,0,0,0,1,1)),(-5,(0,0,0,1,1,0)),(-2,(0,0,0,1,1,1)),(-1,(0,0,1,0,1,0)),(2,(0,0,1,0,1,1)),(-1,(0,0,1,1,1,0)),(3,(0,0,1,1,1,1)),(1,(0,1,0,0,1,0)),(2,(0,1,0,1,1,0)),(1,(0,1,1,0,1,0)),(2,(0,1,1,1,1,0)),(-3,(1,-1,0,0,0,1)),(-1,(1,-1,1,0,0,1))]
def typedRow511 : LPoly := [(-1,(1,0,-1,0,0,0)),(-12,(1,0,0,0,0,0)),(-2,(1,0,0,0,0,1)),(1,(1,0,0,1,0,0)),(-1,(1,0,1,0,0,0)),(1,(1,0,1,0,0,1)),(-1,(1,1,-1,0,0,-1)),(-3,(1,1,0,0,0,-1)),(-6,(1,1,0,0,0,0)),(1,(1,1,0,1,0,0)),(-4,(1,1,1,0,0,0)),(1,(1,1,1,1,0,0))]
def typedRow512 : LPoly := (typedRow510++typedRow511)
def SixDet13S2_1_2_3_5_6_7_8_9_10Val : UPoly := [(2,typedRow497),(3,typedRow498),(4,typedRow499),(5,typedRow500),(6,typedRow503),(7,typedRow506),(8,typedRow509),(9,typedRow512)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet13S2_1_2_3_5_6_7_8_9_10 : detFuel 9 SixDet13M [1, 2, 3, 5, 6, 7, 8, 9, 10] 2 = SixDet13S2_1_2_3_5_6_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 8 SixDet13M [2, 3, 5, 6, 7, 8, 9, 10] 3)) (addUP (negUP (mulEntry (Entry.diag 2) (detFuel 8 SixDet13M [1, 3, 5, 6, 7, 8, 9, 10] 3))) (addUP (mulEntry (Entry.off (0, 0, 0, -1, 0, 0)) (detFuel 8 SixDet13M [1, 2, 5, 6, 7, 8, 9, 10] 3)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, -1, 0, 0)) (detFuel 8 SixDet13M [1, 2, 3, 6, 7, 8, 9, 10] 3))) ([])))) = SixDet13S2_1_2_3_5_6_7_8_9_10Val
  rw [SixDet13S3_2_3_5_6_7_8_9_10, SixDet13S3_1_3_5_6_7_8_9_10, SixDet13S3_1_2_5_6_7_8_9_10, SixDet13S3_1_2_3_6_7_8_9_10]
  all_goals decide +kernel

def typedRow513 : LPoly := [(-1,(0,0,0,0,0,0))]
def typedRow514 : LPoly := [(-20,(0,0,0,0,0,0)),(1,(0,0,0,1,0,0))]
def typedRow515 : LPoly := [(-162,(0,0,0,0,0,0)),(17,(0,0,0,1,0,0))]
def typedRow516 : LPoly := [(1,(-1,0,0,1,1,0)),(-1,(0,-1,0,0,0,0)),(-1,(0,-1,0,0,0,1)),(-1,(0,0,-1,0,0,0)),(-687,(0,0,0,0,0,0)),(111,(0,0,0,1,0,0)),(-1,(0,0,1,0,0,0)),(-1,(0,1,0,0,0,-1)),(-1,(0,1,0,0,0,0))]
def typedRow517 : LPoly := [(11,(-1,0,0,1,1,0)),(-10,(0,-1,0,0,0,0)),(-10,(0,-1,0,0,0,1)),(1,(0,-1,0,1,0,0)),(1,(0,-1,0,1,0,1)),(-11,(0,0,-1,0,0,0)),(1,(0,0,-1,1,0,0)),(-1643,(0,0,0,0,0,0)),(352,(0,0,0,1,0,0)),(-11,(0,0,1,0,0,0)),(1,(0,0,1,1,0,0)),(-10,(0,1,0,0,0,-1)),(-10,(0,1,0,0,0,0)),(1,(0,1,0,1,0,-1)),(1,(0,1,0,1,0,0))]
def typedRow518 : LPoly := [(1,(-1,-1,0,1,1,1)),(42,(-1,0,0,1,1,0)),(1,(-1,1,0,1,1,0)),(-1,(0,-1,-1,0,0,0)),(-36,(0,-1,0,0,0,0)),(-36,(0,-1,0,0,0,1)),(7,(0,-1,0,1,0,0)),(7,(0,-1,0,1,0,1)),(-1,(0,-1,1,0,0,1)),(-43,(0,0,-1,0,0,0)),(8,(0,0,-1,1,0,0)),(-1,(0,0,0,0,0,-1)),(-2219,(0,0,0,0,0,0)),(-1,(0,0,0,0,0,1)),(562,(0,0,0,1,0,0)),(-43,(0,0,1,0,0,0)),(8,(0,0,1,1,0,0)),(-1,(0,1,-1,0,0,-1)),(-36,(0,1,0,0,0,-1)),(-36,(0,1,0,0,0,0))]
def typedRow519 : LPoly := [(7,(0,1,0,1,0,-1)),(7,(0,1,0,1,0,0)),(-1,(0,1,1,0,0,0))]
def typedRow520 : LPoly := (typedRow518++typedRow519)
def typedRow521 : LPoly := [(6,(-1,-1,0,1,1,1)),(1,(-1,0,-1,1,1,0)),(67,(-1,0,0,1,1,0)),(-1,(-1,0,0,1,1,1)),(1,(-1,0,1,1,1,0)),(5,(-1,1,0,1,1,0)),(-6,(0,-1,-1,0,0,0)),(1,(0,-1,-1,1,0,0)),(-56,(0,-1,0,0,0,0)),(-56,(0,-1,0,0,0,1)),(15,(0,-1,0,1,0,0)),(14,(0,-1,0,1,0,1)),(-6,(0,-1,1,0,0,1)),(1,(0,-1,1,1,0,1)),(1,(0,0,-1,0,0,-1)),(-72,(0,0,-1,0,0,0)),(19,(0,0,-1,1,0,0)),(-5,(0,0,0,0,0,-1)),(-1601,(0,0,0,0,0,0)),(-5,(0,0,0,0,0,1))]
def typedRow522 : LPoly := [(1,(0,0,0,1,0,-1)),(422,(0,0,0,1,0,0)),(1,(0,0,0,1,0,1)),(-72,(0,0,1,0,0,0)),(1,(0,0,1,0,0,1)),(19,(0,0,1,1,0,0)),(-6,(0,1,-1,0,0,-1)),(1,(0,1,-1,1,0,-1)),(-56,(0,1,0,0,0,-1)),(-56,(0,1,0,0,0,0)),(14,(0,1,0,1,0,-1)),(15,(0,1,0,1,0,0)),(-6,(0,1,1,0,0,0)),(1,(0,1,1,1,0,0))]
def typedRow523 : LPoly := (typedRow521++typedRow522)
def typedRow524 : LPoly := [(10,(-1,-1,0,1,1,1)),(1,(-1,-1,1,1,1,1)),(3,(-1,0,-1,1,1,0)),(42,(-1,0,0,1,1,0)),(-2,(-1,0,0,1,1,1)),(3,(-1,0,1,1,1,0)),(1,(-1,0,1,1,1,1)),(6,(-1,1,0,1,1,0)),(1,(-1,1,1,1,1,0)),(-10,(0,-1,-1,0,0,0)),(3,(0,-1,-1,1,0,0)),(-35,(0,-1,0,0,0,0)),(-35,(0,-1,0,0,0,1)),(10,(0,-1,0,1,0,0)),(7,(0,-1,0,1,0,1)),(-10,(0,-1,1,0,0,1)),(3,(0,-1,1,1,0,1)),(3,(0,0,-1,0,0,-1)),(-49,(0,0,-1,0,0,0)),(-1,(0,0,-1,1,0,-1))]
def typedRow525 : LPoly := [(13,(0,0,-1,1,0,0)),(-7,(0,0,0,0,0,-1)),(-542,(0,0,0,0,0,0)),(-7,(0,0,0,0,0,1)),(2,(0,0,0,1,0,-1)),(124,(0,0,0,1,0,0)),(2,(0,0,0,1,0,1)),(-49,(0,0,1,0,0,0)),(3,(0,0,1,0,0,1)),(13,(0,0,1,1,0,0)),(-1,(0,0,1,1,0,1)),(-10,(0,1,-1,0,0,-1)),(3,(0,1,-1,1,0,-1)),(-35,(0,1,0,0,0,-1)),(-35,(0,1,0,0,0,0)),(7,(0,1,0,1,0,-1)),(10,(0,1,0,1,0,0)),(-10,(0,1,1,0,0,0)),(3,(0,1,1,1,0,0))]
def typedRow526 : LPoly := (typedRow524++typedRow525)
def typedRow527 : LPoly := [(4,(-1,-1,0,1,1,1)),(2,(-1,-1,1,1,1,1)),(2,(-1,0,-1,1,1,0)),(7,(-1,0,0,1,1,0)),(2,(-1,0,1,1,1,0)),(1,(-1,0,1,1,1,1)),(1,(-1,1,0,1,1,0)),(1,(-1,1,1,1,1,0)),(-4,(0,-1,-1,0,0,0)),(1,(0,-1,-1,1,0,0)),(-6,(0,-1,0,0,0,0)),(-7,(0,-1,0,0,0,1)),(1,(0,-1,0,1,0,0)),(-3,(0,-1,1,0,0,1)),(1,(0,0,-1,0,0,-1)),(-11,(0,0,-1,0,0,0)),(2,(0,0,-1,1,0,0)),(-2,(0,0,0,0,0,-1)),(-63,(0,0,0,0,0,0)),(-2,(0,0,0,0,0,1))]
def typedRow528 : LPoly := [(9,(0,0,0,1,0,0)),(-11,(0,0,1,0,0,0)),(1,(0,0,1,0,0,1)),(2,(0,0,1,1,0,0)),(-3,(0,1,-1,0,0,-1)),(-7,(0,1,0,0,0,-1)),(-6,(0,1,0,0,0,0)),(1,(0,1,0,1,0,0)),(-4,(0,1,1,0,0,0)),(1,(0,1,1,1,0,0))]
def typedRow529 : LPoly := (typedRow527++typedRow528)
def SixDet13S2_1_2_4_5_6_7_8_9_10Val : UPoly := [(1,typedRow513),(2,typedRow514),(3,typedRow515),(4,typedRow516),(5,typedRow517),(6,typedRow520),(7,typedRow523),(8,typedRow526),(9,typedRow529)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet13S2_1_2_4_5_6_7_8_9_10 : detFuel 9 SixDet13M [1, 2, 4, 5, 6, 7, 8, 9, 10] 2 = SixDet13S2_1_2_4_5_6_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 8 SixDet13M [2, 4, 5, 6, 7, 8, 9, 10] 3)) (addUP (negUP (mulEntry (Entry.diag 2) (detFuel 8 SixDet13M [1, 4, 5, 6, 7, 8, 9, 10] 3))) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, -1, 0, 0)) (detFuel 8 SixDet13M [1, 2, 4, 6, 7, 8, 9, 10] 3))) ([]))) = SixDet13S2_1_2_4_5_6_7_8_9_10Val
  rw [SixDet13S3_2_4_5_6_7_8_9_10, SixDet13S3_1_4_5_6_7_8_9_10, SixDet13S3_1_2_4_6_7_8_9_10]
  all_goals decide +kernel

def typedRow530 : LPoly := [(1,(0,0,0,0,0,0))]
def typedRow531 : LPoly := [(-1,(0,0,0,-1,0,0)),(21,(0,0,0,0,0,0))]
def typedRow532 : LPoly := [(-17,(0,0,0,-1,0,0)),(178,(0,0,0,0,0,0))]
def typedRow533 : LPoly := [(1,(-1,0,0,0,1,0)),(1,(0,-1,0,0,0,0)),(1,(0,-1,0,0,0,1)),(1,(0,0,-1,0,0,0)),(-111,(0,0,0,-1,0,0)),(786,(0,0,0,0,0,0)),(1,(0,0,1,0,0,0)),(1,(0,1,0,0,0,-1)),(1,(0,1,0,0,0,0)),(-1,(1,0,0,-1,-1,0)),(1,(1,0,0,0,-1,0))]
def typedRow534 : LPoly := [(11,(-1,0,0,0,1,0)),(-1,(0,-1,0,-1,0,0)),(-1,(0,-1,0,-1,0,1)),(10,(0,-1,0,0,0,0)),(11,(0,-1,0,0,0,1)),(-1,(0,0,-1,-1,0,0)),(12,(0,0,-1,0,0,0)),(-352,(0,0,0,-1,0,0)),(1945,(0,0,0,0,0,0)),(-1,(0,0,1,-1,0,0)),(12,(0,0,1,0,0,0)),(-1,(0,1,0,-1,0,-1)),(-1,(0,1,0,-1,0,0)),(11,(0,1,0,0,0,-1)),(10,(0,1,0,0,0,0)),(-11,(1,0,0,-1,-1,0)),(11,(1,0,0,0,-1,0))]
def typedRow535 : LPoly := [(1,(-1,-1,0,0,1,1)),(42,(-1,0,0,0,1,0)),(1,(-1,1,0,0,1,0)),(1,(0,-1,-1,0,0,0)),(-7,(0,-1,0,-1,0,0)),(-7,(0,-1,0,-1,0,1)),(36,(0,-1,0,0,0,0)),(43,(0,-1,0,0,0,1)),(1,(0,-1,1,0,0,1)),(-8,(0,0,-1,-1,0,0)),(50,(0,0,-1,0,0,0)),(-562,(0,0,0,-1,0,0)),(1,(0,0,0,0,0,-1)),(2698,(0,0,0,0,0,0)),(1,(0,0,0,0,0,1)),(-8,(0,0,1,-1,0,0)),(50,(0,0,1,0,0,0)),(1,(0,1,-1,0,0,-1)),(-7,(0,1,0,-1,0,-1)),(-7,(0,1,0,-1,0,0))]
def typedRow536 : LPoly := [(43,(0,1,0,0,0,-1)),(36,(0,1,0,0,0,0)),(1,(0,1,1,0,0,0)),(-1,(1,-1,0,-1,-1,0)),(1,(1,-1,0,0,-1,0)),(-42,(1,0,0,-1,-1,0)),(42,(1,0,0,0,-1,0)),(-1,(1,1,0,-1,-1,-1)),(1,(1,1,0,0,-1,-1))]
def typedRow537 : LPoly := (typedRow535++typedRow536)
def typedRow538 : LPoly := [(6,(-1,-1,0,0,1,1)),(1,(-1,0,-1,0,1,0)),(67,(-1,0,0,0,1,0)),(-1,(-1,0,0,0,1,1)),(1,(-1,0,1,0,1,0)),(5,(-1,1,0,0,1,0)),(-1,(0,-1,-1,-1,0,0)),(6,(0,-1,-1,0,0,0)),(-15,(0,-1,0,-1,0,0)),(-14,(0,-1,0,-1,0,1)),(56,(0,-1,0,0,0,0)),(72,(0,-1,0,0,0,1)),(-1,(0,-1,1,-1,0,1)),(7,(0,-1,1,0,0,1)),(-19,(0,0,-1,-1,0,0)),(-1,(0,0,-1,0,0,-1)),(87,(0,0,-1,0,0,0)),(-1,(0,0,0,-1,0,-1)),(-422,(0,0,0,-1,0,0)),(-1,(0,0,0,-1,0,1))]
def typedRow539 : LPoly := [(5,(0,0,0,0,0,-1)),(1983,(0,0,0,0,0,0)),(5,(0,0,0,0,0,1)),(-19,(0,0,1,-1,0,0)),(87,(0,0,1,0,0,0)),(-1,(0,0,1,0,0,1)),(-1,(0,1,-1,-1,0,-1)),(7,(0,1,-1,0,0,-1)),(-14,(0,1,0,-1,0,-1)),(-15,(0,1,0,-1,0,0)),(72,(0,1,0,0,0,-1)),(56,(0,1,0,0,0,0)),(-1,(0,1,1,-1,0,0)),(6,(0,1,1,0,0,0)),(-5,(1,-1,0,-1,-1,0)),(5,(1,-1,0,0,-1,0)),(-1,(1,0,-1,-1,-1,0)),(1,(1,0,-1,0,-1,0)),(1,(1,0,0,-1,-1,-1)),(-67,(1,0,0,-1,-1,0))]
def typedRow540 : LPoly := [(-1,(1,0,0,0,-1,-1)),(67,(1,0,0,0,-1,0)),(-1,(1,0,1,-1,-1,0)),(1,(1,0,1,0,-1,0)),(-6,(1,1,0,-1,-1,-1)),(6,(1,1,0,0,-1,-1))]
def typedRow541 : LPoly := (typedRow538++(typedRow539++typedRow540))
def typedRow542 : LPoly := [(10,(-1,-1,0,0,1,1)),(1,(-1,-1,1,0,1,1)),(3,(-1,0,-1,0,1,0)),(42,(-1,0,0,0,1,0)),(-2,(-1,0,0,0,1,1)),(3,(-1,0,1,0,1,0)),(1,(-1,0,1,0,1,1)),(6,(-1,1,0,0,1,0)),(1,(-1,1,1,0,1,0)),(-3,(0,-1,-1,-1,0,0)),(10,(0,-1,-1,0,0,0)),(-10,(0,-1,0,-1,0,0)),(-7,(0,-1,0,-1,0,1)),(35,(0,-1,0,0,0,0)),(49,(0,-1,0,0,0,1)),(-3,(0,-1,1,-1,0,1)),(13,(0,-1,1,0,0,1)),(1,(0,0,-1,-1,0,-1)),(-13,(0,0,-1,-1,0,0)),(-3,(0,0,-1,0,0,-1))]
def typedRow543 : LPoly := [(60,(0,0,-1,0,0,0)),(-2,(0,0,0,-1,0,-1)),(-124,(0,0,0,-1,0,0)),(-2,(0,0,0,-1,0,1)),(7,(0,0,0,0,0,-1)),(676,(0,0,0,0,0,0)),(7,(0,0,0,0,0,1)),(-13,(0,0,1,-1,0,0)),(1,(0,0,1,-1,0,1)),(60,(0,0,1,0,0,0)),(-3,(0,0,1,0,0,1)),(-3,(0,1,-1,-1,0,-1)),(13,(0,1,-1,0,0,-1)),(-7,(0,1,0,-1,0,-1)),(-10,(0,1,0,-1,0,0)),(49,(0,1,0,0,0,-1)),(35,(0,1,0,0,0,0)),(-3,(0,1,1,-1,0,0)),(10,(0,1,1,0,0,0)),(-1,(1,-1,-1,-1,-1,0))]
def typedRow544 : LPoly := [(1,(1,-1,-1,0,-1,0)),(-6,(1,-1,0,-1,-1,0)),(6,(1,-1,0,0,-1,0)),(-1,(1,0,-1,-1,-1,-1)),(-3,(1,0,-1,-1,-1,0)),(1,(1,0,-1,0,-1,-1)),(3,(1,0,-1,0,-1,0)),(2,(1,0,0,-1,-1,-1)),(-42,(1,0,0,-1,-1,0)),(-2,(1,0,0,0,-1,-1)),(42,(1,0,0,0,-1,0)),(-3,(1,0,1,-1,-1,0)),(3,(1,0,1,0,-1,0)),(-1,(1,1,-1,-1,-1,-1)),(1,(1,1,-1,0,-1,-1)),(-10,(1,1,0,-1,-1,-1)),(10,(1,1,0,0,-1,-1))]
def typedRow545 : LPoly := (typedRow542++(typedRow543++typedRow544))
def typedRow546 : LPoly := [(4,(-1,-1,0,0,1,1)),(2,(-1,-1,1,0,1,1)),(2,(-1,0,-1,0,1,0)),(7,(-1,0,0,0,1,0)),(2,(-1,0,1,0,1,0)),(1,(-1,0,1,0,1,1)),(1,(-1,1,0,0,1,0)),(1,(-1,1,1,0,1,0)),(-1,(0,-1,-1,-1,0,0)),(4,(0,-1,-1,0,0,0)),(-1,(0,-1,0,-1,0,0)),(6,(0,-1,0,0,0,0)),(11,(0,-1,0,0,0,1)),(5,(0,-1,1,0,0,1)),(-2,(0,0,-1,-1,0,0)),(-1,(0,0,-1,0,0,-1)),(13,(0,0,-1,0,0,0)),(-9,(0,0,0,-1,0,0)),(2,(0,0,0,0,0,-1)),(77,(0,0,0,0,0,0))]
def typedRow547 : LPoly := [(2,(0,0,0,0,0,1)),(-2,(0,0,1,-1,0,0)),(13,(0,0,1,0,0,0)),(-1,(0,0,1,0,0,1)),(5,(0,1,-1,0,0,-1)),(-1,(0,1,0,-1,0,0)),(11,(0,1,0,0,0,-1)),(6,(0,1,0,0,0,0)),(-1,(0,1,1,-1,0,0)),(4,(0,1,1,0,0,0)),(-1,(1,-1,-1,-1,-1,0)),(1,(1,-1,-1,0,-1,0)),(-1,(1,-1,0,-1,-1,0)),(1,(1,-1,0,0,-1,0)),(-1,(1,0,-1,-1,-1,-1)),(-2,(1,0,-1,-1,-1,0)),(1,(1,0,-1,0,-1,-1)),(2,(1,0,-1,0,-1,0)),(-7,(1,0,0,-1,-1,0)),(7,(1,0,0,0,-1,0))]
def typedRow548 : LPoly := [(-2,(1,0,1,-1,-1,0)),(2,(1,0,1,0,-1,0)),(-2,(1,1,-1,-1,-1,-1)),(2,(1,1,-1,0,-1,-1)),(-4,(1,1,0,-1,-1,-1)),(4,(1,1,0,0,-1,-1))]
def typedRow549 : LPoly := (typedRow546++(typedRow547++typedRow548))
def SixDet13S2_1_3_4_5_6_7_8_9_10Val : UPoly := [(1,typedRow530),(2,typedRow531),(3,typedRow532),(4,typedRow533),(5,typedRow534),(6,typedRow537),(7,typedRow541),(8,typedRow545),(9,typedRow549)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet13S2_1_3_4_5_6_7_8_9_10 : detFuel 9 SixDet13M [1, 3, 4, 5, 6, 7, 8, 9, 10] 2 = SixDet13S2_1_3_4_5_6_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 8 SixDet13M [3, 4, 5, 6, 7, 8, 9, 10] 3)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, -1, 0, 0)) (detFuel 8 SixDet13M [1, 4, 5, 6, 7, 8, 9, 10] 3))) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, -1, 0, 0)) (detFuel 8 SixDet13M [1, 3, 4, 6, 7, 8, 9, 10] 3))) ([]))) = SixDet13S2_1_3_4_5_6_7_8_9_10Val
  rw [SixDet13S3_3_4_5_6_7_8_9_10, SixDet13S3_1_4_5_6_7_8_9_10, SixDet13S3_1_3_4_6_7_8_9_10]
  all_goals decide +kernel

def typedRow550 : LPoly := [(1,(0,0,0,0,0,0))]
def typedRow551 : LPoly := [(23,(0,0,0,0,0,0))]
def typedRow552 : LPoly := [(218,(0,0,0,0,0,0))]
def typedRow553 : LPoly := [(1,(-1,0,0,0,1,0)),(1,(0,-1,0,0,0,0)),(1,(0,-1,0,0,0,1)),(1,(0,0,-1,0,0,0)),(1107,(0,0,0,0,0,0)),(1,(0,0,1,0,0,0)),(1,(0,1,0,0,0,-1)),(1,(0,1,0,0,0,0)),(1,(1,0,0,0,-1,0))]
def typedRow554 : LPoly := [(12,(-1,0,0,0,1,0)),(12,(0,-1,0,0,0,0)),(13,(0,-1,0,0,0,1)),(14,(0,0,-1,0,0,0)),(3279,(0,0,0,0,0,0)),(14,(0,0,1,0,0,0)),(13,(0,1,0,0,0,-1)),(12,(0,1,0,0,0,0)),(12,(1,0,0,0,-1,0))]
def typedRow555 : LPoly := [(1,(-1,-1,0,0,1,1)),(53,(-1,0,0,0,1,0)),(1,(-1,1,0,0,1,0)),(1,(0,-1,-1,0,0,0)),(54,(0,-1,0,0,0,0)),(63,(0,-1,0,0,0,1)),(1,(0,-1,1,0,0,1)),(72,(0,0,-1,0,0,0)),(1,(0,0,0,0,0,-1)),(5786,(0,0,0,0,0,0)),(1,(0,0,0,0,0,1)),(72,(0,0,1,0,0,0)),(1,(0,1,-1,0,0,-1)),(63,(0,1,0,0,0,-1)),(54,(0,1,0,0,0,0)),(1,(0,1,1,0,0,0)),(1,(1,-1,0,0,-1,0)),(53,(1,0,0,0,-1,0)),(1,(1,1,0,0,-1,-1))]
def typedRow556 : LPoly := [(7,(-1,-1,0,0,1,1)),(1,(-1,0,-1,0,1,0)),(109,(-1,0,0,0,1,0)),(-1,(-1,0,0,0,1,1)),(1,(-1,0,1,0,1,0)),(6,(-1,1,0,0,1,0)),(8,(0,-1,-1,0,0,0)),(114,(0,-1,0,0,0,0)),(142,(0,-1,0,0,0,1)),(9,(0,-1,1,0,0,1)),(-1,(0,0,-1,0,0,-1)),(170,(0,0,-1,0,0,0)),(7,(0,0,0,0,0,-1)),(5966,(0,0,0,0,0,0)),(7,(0,0,0,0,0,1)),(170,(0,0,1,0,0,0)),(-1,(0,0,1,0,0,1)),(9,(0,1,-1,0,0,-1)),(142,(0,1,0,0,0,-1)),(114,(0,1,0,0,0,0))]
def typedRow557 : LPoly := [(8,(0,1,1,0,0,0)),(6,(1,-1,0,0,-1,0)),(1,(1,0,-1,0,-1,0)),(-1,(1,0,0,0,-1,-1)),(109,(1,0,0,0,-1,0)),(1,(1,0,1,0,-1,0)),(7,(1,1,0,0,-1,-1))]
def typedRow558 : LPoly := (typedRow556++typedRow557)
def typedRow559 : LPoly := [(16,(-1,-1,0,0,1,1)),(1,(-1,-1,1,0,1,1)),(4,(-1,0,-1,0,1,0)),(109,(-1,0,0,0,1,0)),(-3,(-1,0,0,0,1,1)),(4,(-1,0,1,0,1,0)),(1,(-1,0,1,0,1,1)),(11,(-1,1,0,0,1,0)),(1,(-1,1,1,0,1,0)),(20,(0,-1,-1,0,0,0)),(116,(0,-1,0,0,0,0)),(152,(0,-1,0,0,0,1)),(25,(0,-1,1,0,0,1)),(-5,(0,0,-1,0,0,-1)),(189,(0,0,-1,0,0,0)),(15,(0,0,0,0,0,-1)),(3381,(0,0,0,0,0,0)),(15,(0,0,0,0,0,1)),(189,(0,0,1,0,0,0)),(-5,(0,0,1,0,0,1))]
def typedRow560 : LPoly := [(25,(0,1,-1,0,0,-1)),(152,(0,1,0,0,0,-1)),(116,(0,1,0,0,0,0)),(20,(0,1,1,0,0,0)),(1,(1,-1,-1,0,-1,0)),(11,(1,-1,0,0,-1,0)),(1,(1,0,-1,0,-1,-1)),(4,(1,0,-1,0,-1,0)),(-3,(1,0,0,0,-1,-1)),(109,(1,0,0,0,-1,0)),(4,(1,0,1,0,-1,0)),(1,(1,1,-1,0,-1,-1)),(16,(1,1,0,0,-1,-1))]
def typedRow561 : LPoly := (typedRow559++typedRow560)
def typedRow562 : LPoly := [(14,(-1,-1,0,0,1,1)),(3,(-1,-1,1,0,1,1)),(5,(-1,0,-1,0,1,0)),(49,(-1,0,0,0,1,0)),(-2,(-1,0,0,0,1,1)),(5,(-1,0,1,0,1,0)),(2,(-1,0,1,0,1,1)),(7,(-1,1,0,0,1,0)),(2,(-1,1,1,0,1,0)),(18,(0,-1,-1,0,0,0)),(52,(0,-1,0,0,0,0)),(71,(0,-1,0,0,0,1)),(23,(0,-1,1,0,0,1)),(-5,(0,0,-1,0,0,-1)),(92,(0,0,-1,0,0,0)),(11,(0,0,0,0,0,-1)),(921,(0,0,0,0,0,0)),(11,(0,0,0,0,0,1)),(92,(0,0,1,0,0,0)),(-5,(0,0,1,0,0,1))]
def typedRow563 : LPoly := [(23,(0,1,-1,0,0,-1)),(71,(0,1,0,0,0,-1)),(52,(0,1,0,0,0,0)),(18,(0,1,1,0,0,0)),(2,(1,-1,-1,0,-1,0)),(7,(1,-1,0,0,-1,0)),(2,(1,0,-1,0,-1,-1)),(5,(1,0,-1,0,-1,0)),(-2,(1,0,0,0,-1,-1)),(49,(1,0,0,0,-1,0)),(5,(1,0,1,0,-1,0)),(3,(1,1,-1,0,-1,-1)),(14,(1,1,0,0,-1,-1))]
def typedRow564 : LPoly := (typedRow562++typedRow563)
def typedRow565 : LPoly := [(4,(-1,-1,0,0,1,1)),(2,(-1,-1,1,0,1,1)),(2,(-1,0,-1,0,1,0)),(7,(-1,0,0,0,1,0)),(2,(-1,0,1,0,1,0)),(1,(-1,0,1,0,1,1)),(1,(-1,1,0,0,1,0)),(1,(-1,1,1,0,1,0)),(5,(0,-1,-1,0,0,0)),(7,(0,-1,0,0,0,0)),(11,(0,-1,0,0,0,1)),(5,(0,-1,1,0,0,1)),(-1,(0,0,-1,0,0,-1)),(15,(0,0,-1,0,0,0)),(2,(0,0,0,0,0,-1)),(87,(0,0,0,0,0,0)),(2,(0,0,0,0,0,1)),(15,(0,0,1,0,0,0)),(-1,(0,0,1,0,0,1)),(5,(0,1,-1,0,0,-1))]
def typedRow566 : LPoly := [(11,(0,1,0,0,0,-1)),(7,(0,1,0,0,0,0)),(5,(0,1,1,0,0,0)),(1,(1,-1,-1,0,-1,0)),(1,(1,-1,0,0,-1,0)),(1,(1,0,-1,0,-1,-1)),(2,(1,0,-1,0,-1,0)),(7,(1,0,0,0,-1,0)),(2,(1,0,1,0,-1,0)),(2,(1,1,-1,0,-1,-1)),(4,(1,1,0,0,-1,-1))]
def typedRow567 : LPoly := (typedRow565++typedRow566)
def SixDet13S2_2_3_4_5_6_7_8_9_10Val : UPoly := [(0,typedRow550),(1,typedRow551),(2,typedRow552),(3,typedRow553),(4,typedRow554),(5,typedRow555),(6,typedRow558),(7,typedRow561),(8,typedRow564),(9,typedRow567)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet13S2_2_3_4_5_6_7_8_9_10 : detFuel 9 SixDet13M [2, 3, 4, 5, 6, 7, 8, 9, 10] 2 = SixDet13S2_2_3_4_5_6_7_8_9_10Val := by
  change addUP (mulEntry (Entry.diag 2) (detFuel 8 SixDet13M [3, 4, 5, 6, 7, 8, 9, 10] 3)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, -1, 0, 0)) (detFuel 8 SixDet13M [2, 4, 5, 6, 7, 8, 9, 10] 3))) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, -1, 0, 0)) (detFuel 8 SixDet13M [2, 3, 4, 6, 7, 8, 9, 10] 3))) ([]))) = SixDet13S2_2_3_4_5_6_7_8_9_10Val
  rw [SixDet13S3_3_4_5_6_7_8_9_10, SixDet13S3_2_4_5_6_7_8_9_10, SixDet13S3_2_3_4_6_7_8_9_10]
  all_goals decide +kernel

def typedRow568 : LPoly := [(-1,(0,0,0,0,0,0))]
def typedRow569 : LPoly := [(-22,(0,0,0,0,0,0)),(1,(1,0,0,0,0,0))]
def typedRow570 : LPoly := [(-199,(0,0,0,0,0,0)),(17,(1,0,0,0,0,0))]
def typedRow571 : LPoly := [(-1,(-1,0,0,0,1,0)),(-1,(0,-1,0,0,0,1)),(-1,(0,0,-1,0,0,0)),(-1,(0,0,0,-1,0,0)),(-960,(0,0,0,0,0,0)),(1,(0,0,0,0,1,0)),(-1,(0,0,0,1,0,0)),(-1,(0,0,1,0,0,0)),(-1,(0,1,0,0,0,-1)),(-1,(1,0,0,0,-1,0)),(114,(1,0,0,0,0,0)),(1,(1,0,0,1,0,0)),(1,(1,1,0,0,0,0))]
def typedRow572 : LPoly := [(-12,(-1,0,0,0,1,0)),(-12,(0,-1,0,0,0,1)),(-13,(0,0,-1,0,0,0)),(-14,(0,0,0,-1,0,0)),(-2679,(0,0,0,0,0,0)),(11,(0,0,0,0,1,0)),(-14,(0,0,0,1,0,0)),(-1,(0,0,0,1,1,0)),(-13,(0,0,1,0,0,0)),(-12,(0,1,0,0,0,-1)),(-1,(0,1,0,0,1,0)),(1,(1,-1,0,0,0,1)),(1,(1,0,-1,0,0,0)),(-12,(1,0,0,0,-1,0)),(386,(1,0,0,0,0,0)),(13,(1,0,0,1,0,0)),(1,(1,0,1,0,0,0)),(1,(1,1,0,0,0,-1)),(11,(1,1,0,0,0,0))]
def typedRow573 : LPoly := [(-1,(-1,-1,0,0,1,1)),(-53,(-1,0,0,0,1,0)),(-1,(-1,0,0,1,1,0)),(-53,(0,-1,0,0,0,1)),(1,(0,-1,0,0,1,1)),(-1,(0,-1,1,0,0,1)),(-61,(0,0,-1,0,0,0)),(-71,(0,0,0,-1,0,0)),(-4386,(0,0,0,0,0,0)),(43,(0,0,0,0,1,0)),(1,(0,0,0,0,1,1)),(-71,(0,0,0,1,0,0)),(-9,(0,0,0,1,1,0)),(-61,(0,0,1,0,0,0)),(-1,(0,1,-1,0,0,-1)),(-53,(0,1,0,0,0,-1)),(-7,(0,1,0,0,1,0)),(1,(0,1,0,1,1,0)),(8,(1,-1,0,0,0,1)),(8,(1,0,-1,0,0,0))]
def typedRow574 : LPoly := [(-1,(1,0,0,-1,-1,0)),(-53,(1,0,0,0,-1,0)),(700,(1,0,0,0,0,0)),(1,(1,0,0,0,0,1)),(60,(1,0,0,1,0,0)),(8,(1,0,1,0,0,0)),(-1,(1,1,0,0,-1,-1)),(8,(1,1,0,0,0,-1)),(45,(1,1,0,0,0,0)),(1,(1,1,0,1,0,0)),(1,(1,1,1,0,0,0))]
def typedRow575 : LPoly := (typedRow573++typedRow574)
def typedRow576 : LPoly := [(-7,(-1,-1,0,0,1,1)),(-1,(-1,0,-1,0,1,0)),(-107,(-1,0,0,0,1,0)),(-9,(-1,0,0,1,1,0)),(-1,(-1,0,1,0,1,0)),(-1,(0,-1,0,-1,0,1)),(-107,(0,-1,0,0,0,1)),(6,(0,-1,0,0,1,1)),(-1,(0,-1,0,1,0,1)),(-1,(0,-1,0,1,1,1)),(-8,(0,-1,1,0,0,1)),(-1,(0,0,-1,-1,0,0)),(-127,(0,0,-1,0,0,0)),(1,(0,0,-1,0,1,0)),(-1,(0,0,-1,1,0,0)),(-161,(0,0,0,-1,0,0)),(-4080,(0,0,0,0,0,0)),(73,(0,0,0,0,1,0)),(5,(0,0,0,0,1,1)),(-161,(0,0,0,1,0,0))]
def typedRow577 : LPoly := [(-25,(0,0,0,1,1,0)),(-1,(0,0,0,1,1,1)),(-1,(0,0,1,-1,0,0)),(-127,(0,0,1,0,0,0)),(1,(0,0,1,0,1,0)),(-1,(0,0,1,0,1,1)),(-1,(0,0,1,1,0,0)),(-8,(0,1,-1,0,0,-1)),(-1,(0,1,0,-1,0,-1)),(-107,(0,1,0,0,0,-1)),(-16,(0,1,0,0,1,0)),(-1,(0,1,0,1,0,-1)),(6,(0,1,0,1,1,0)),(-1,(0,1,1,0,1,0)),(22,(1,-1,0,0,0,1)),(1,(1,-1,0,1,0,1)),(1,(1,-1,1,0,0,1)),(-1,(1,0,-1,0,-1,0)),(20,(1,0,-1,0,0,0)),(1,(1,0,-1,1,0,0))]
def typedRow578 : LPoly := [(-9,(1,0,0,-1,-1,0)),(-107,(1,0,0,0,-1,0)),(664,(1,0,0,0,0,0)),(6,(1,0,0,0,0,1)),(119,(1,0,0,1,0,0)),(-1,(1,0,1,0,-1,0)),(20,(1,0,1,0,0,0)),(-1,(1,0,1,0,0,1)),(1,(1,0,1,1,0,0)),(1,(1,1,-1,0,0,-1)),(-7,(1,1,0,0,-1,-1)),(22,(1,1,0,0,0,-1)),(84,(1,1,0,0,0,0)),(1,(1,1,0,1,0,-1)),(7,(1,1,0,1,0,0)),(7,(1,1,1,0,0,0))]
def typedRow579 : LPoly := (typedRow576++(typedRow577++typedRow578))
def typedRow580 : LPoly := [(-16,(-1,-1,0,0,1,1)),(-1,(-1,-1,0,1,1,1)),(-1,(-1,-1,1,0,1,1)),(-4,(-1,0,-1,0,1,0)),(-99,(-1,0,0,0,1,0)),(-25,(-1,0,0,1,1,0)),(-4,(-1,0,1,0,1,0)),(-4,(0,-1,0,-1,0,1)),(-99,(0,-1,0,0,0,1)),(11,(0,-1,0,0,1,1)),(-4,(0,-1,0,1,0,1)),(-4,(0,-1,0,1,1,1)),(-18,(0,-1,1,0,0,1)),(1,(0,-1,1,0,1,1)),(-5,(0,0,-1,-1,0,0)),(-116,(0,0,-1,0,0,0)),(3,(0,0,-1,0,1,0)),(-5,(0,0,-1,1,0,0)),(-1,(0,0,-1,1,1,0)),(-162,(0,0,0,-1,0,0))]
def typedRow581 : LPoly := [(-1984,(0,0,0,0,0,0)),(51,(0,0,0,0,1,0)),(8,(0,0,0,0,1,1)),(-162,(0,0,0,1,0,0)),(-23,(0,0,0,1,1,0)),(-4,(0,0,0,1,1,1)),(-5,(0,0,1,-1,0,0)),(-116,(0,0,1,0,0,0)),(3,(0,0,1,0,1,0)),(-4,(0,0,1,0,1,1)),(-5,(0,0,1,1,0,0)),(-1,(0,0,1,1,1,0)),(1,(0,0,1,1,1,1)),(-18,(0,1,-1,0,0,-1)),(-4,(0,1,0,-1,0,-1)),(-99,(0,1,0,0,0,-1)),(-13,(0,1,0,0,1,0)),(-4,(0,1,0,1,0,-1)),(11,(0,1,0,1,1,0)),(-3,(0,1,1,0,1,0))]
def typedRow582 : LPoly := [(1,(0,1,1,1,1,0)),(24,(1,-1,0,0,0,1)),(4,(1,-1,0,1,0,1)),(4,(1,-1,1,0,0,1)),(-4,(1,0,-1,0,-1,0)),(17,(1,0,-1,0,0,0)),(4,(1,0,-1,1,0,0)),(-25,(1,0,0,-1,-1,0)),(-99,(1,0,0,0,-1,0)),(298,(1,0,0,0,0,0)),(11,(1,0,0,0,0,1)),(96,(1,0,0,1,0,0)),(1,(1,0,0,1,0,1)),(-4,(1,0,1,0,-1,0)),(17,(1,0,1,0,0,0)),(-4,(1,0,1,0,0,1)),(4,(1,0,1,1,0,0)),(-1,(1,1,-1,0,-1,-1)),(4,(1,1,-1,0,0,-1)),(-1,(1,1,0,-1,-1,-1))]
def typedRow583 : LPoly := [(-16,(1,1,0,0,-1,-1)),(24,(1,1,0,0,0,-1)),(70,(1,1,0,0,0,0)),(4,(1,1,0,1,0,-1)),(15,(1,1,0,1,0,0)),(15,(1,1,1,0,0,0)),(1,(1,1,1,1,0,0))]
def typedRow584 : LPoly := ((typedRow580++typedRow581)++(typedRow582++typedRow583))
def typedRow585 : LPoly := [(-13,(-1,-1,0,0,1,1)),(-4,(-1,-1,0,1,1,1)),(-3,(-1,-1,1,0,1,1)),(-4,(-1,0,-1,0,1,0)),(-1,(-1,0,-1,1,1,0)),(-38,(-1,0,0,0,1,0)),(-23,(-1,0,0,1,1,0)),(-4,(-1,0,1,0,1,0)),(-1,(-1,0,1,1,1,0)),(-3,(0,-1,0,-1,0,1)),(-37,(0,-1,0,0,0,1)),(6,(0,-1,0,0,1,1)),(-3,(0,-1,0,1,0,1)),(-3,(0,-1,0,1,1,1)),(-1,(0,-1,1,-1,0,1)),(-11,(0,-1,1,0,0,1)),(2,(0,-1,1,0,1,1)),(-1,(0,-1,1,1,0,1)),(-1,(0,-1,1,1,1,1)),(-5,(0,0,-1,-1,0,0))]
def typedRow586 : LPoly := [(-40,(0,0,-1,0,0,0)),(2,(0,0,-1,0,1,0)),(-5,(0,0,-1,1,0,0)),(-1,(0,0,-1,1,1,0)),(-63,(0,0,0,-1,0,0)),(-422,(0,0,0,0,0,0)),(10,(0,0,0,0,1,0)),(4,(0,0,0,0,1,1)),(-63,(0,0,0,1,0,0)),(-5,(0,0,0,1,1,0)),(-4,(0,0,0,1,1,1)),(-5,(0,0,1,-1,0,0)),(-40,(0,0,1,0,0,0)),(2,(0,0,1,0,1,0)),(-4,(0,0,1,0,1,1)),(-5,(0,0,1,1,0,0)),(-1,(0,0,1,1,1,0)),(3,(0,0,1,1,1,1)),(-1,(0,1,-1,-1,0,-1)),(-11,(0,1,-1,0,0,-1))]
def typedRow587 : LPoly := [(-1,(0,1,-1,1,0,-1)),(-3,(0,1,0,-1,0,-1)),(-37,(0,1,0,0,0,-1)),(-2,(0,1,0,0,1,0)),(-3,(0,1,0,1,0,-1)),(7,(0,1,0,1,1,0)),(-2,(0,1,1,0,1,0)),(2,(0,1,1,1,1,0)),(9,(1,-1,0,0,0,1)),(3,(1,-1,0,1,0,1)),(3,(1,-1,1,0,0,1)),(1,(1,-1,1,1,0,1)),(-1,(1,0,-1,-1,-1,0)),(-4,(1,0,-1,0,-1,0)),(4,(1,0,-1,0,0,0)),(2,(1,0,-1,1,0,0)),(-23,(1,0,0,-1,-1,0)),(-38,(1,0,0,0,-1,0)),(48,(1,0,0,0,0,0)),(6,(1,0,0,0,0,1))]
def typedRow588 : LPoly := [(25,(1,0,0,1,0,0)),(2,(1,0,0,1,0,1)),(-1,(1,0,1,-1,-1,0)),(-4,(1,0,1,0,-1,0)),(4,(1,0,1,0,0,0)),(-3,(1,0,1,0,0,1)),(2,(1,0,1,1,0,0)),(-1,(1,0,1,1,0,1)),(-3,(1,1,-1,0,-1,-1)),(3,(1,1,-1,0,0,-1)),(1,(1,1,-1,1,0,-1)),(-4,(1,1,0,-1,-1,-1)),(-13,(1,1,0,0,-1,-1)),(9,(1,1,0,0,0,-1)),(21,(1,1,0,0,0,0)),(3,(1,1,0,1,0,-1)),(10,(1,1,0,1,0,0)),(10,(1,1,1,0,0,0)),(3,(1,1,1,1,0,0))]
def typedRow589 : LPoly := ((typedRow585++typedRow586)++(typedRow587++typedRow588))
def typedRow590 : LPoly := [(-3,(-1,-1,0,0,1,1)),(-3,(-1,-1,0,1,1,1)),(-1,(-1,-1,1,0,1,1)),(-1,(-1,-1,1,1,1,1)),(-1,(-1,0,-1,0,1,0)),(-1,(-1,0,-1,1,1,0)),(-5,(-1,0,0,0,1,0)),(-5,(-1,0,0,1,1,0)),(-1,(-1,0,1,0,1,0)),(-1,(-1,0,1,1,1,0)),(-3,(0,-1,0,0,0,1)),(-1,(0,-1,1,0,0,1)),(-1,(0,0,-1,-1,0,0)),(-3,(0,0,-1,0,0,0)),(-1,(0,0,-1,1,0,0)),(-6,(0,0,0,-1,0,0)),(-25,(0,0,0,0,0,0)),(-6,(0,0,0,1,0,0)),(-1,(0,0,1,-1,0,0)),(-3,(0,0,1,0,0,0))]
def typedRow591 : LPoly := [(-1,(0,0,1,1,0,0)),(1,(0,0,1,1,1,1)),(-1,(0,1,-1,0,0,-1)),(-3,(0,1,0,0,0,-1)),(1,(0,1,0,1,1,0)),(1,(0,1,1,1,1,0)),(-1,(1,0,-1,-1,-1,0)),(-1,(1,0,-1,0,-1,0)),(-5,(1,0,0,-1,-1,0)),(-5,(1,0,0,0,-1,0)),(1,(1,0,0,0,0,0)),(1,(1,0,0,1,0,0)),(-1,(1,0,1,-1,-1,0)),(-1,(1,0,1,0,-1,0)),(-1,(1,1,-1,-1,-1,-1)),(-1,(1,1,-1,0,-1,-1)),(-3,(1,1,0,-1,-1,-1)),(-3,(1,1,0,0,-1,-1)),(1,(1,1,0,0,0,0)),(1,(1,1,0,1,0,0))]
def typedRow592 : LPoly := [(1,(1,1,1,0,0,0)),(1,(1,1,1,1,0,0))]
def typedRow593 : LPoly := (typedRow590++(typedRow591++typedRow592))
def SixDet13S1_0_1_2_3_5_6_7_8_9_10Val : UPoly := [(1,typedRow568),(2,typedRow569),(3,typedRow570),(4,typedRow571),(5,typedRow572),(6,typedRow575),(7,typedRow579),(8,typedRow584),(9,typedRow589),(10,typedRow593)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet13S1_0_1_2_3_5_6_7_8_9_10 : detFuel 10 SixDet13M [0, 1, 2, 3, 5, 6, 7, 8, 9, 10] 1 = SixDet13S1_0_1_2_3_5_6_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 9 SixDet13M [1, 2, 3, 5, 6, 7, 8, 9, 10] 2)) (addUP (negUP (mulEntry (Entry.diag 2) (detFuel 9 SixDet13M [0, 2, 3, 5, 6, 7, 8, 9, 10] 2))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 9 SixDet13M [0, 1, 3, 5, 6, 7, 8, 9, 10] 2)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 9 SixDet13M [0, 1, 2, 5, 6, 7, 8, 9, 10] 2))) ([])))) = SixDet13S1_0_1_2_3_5_6_7_8_9_10Val
  rw [SixDet13S2_1_2_3_5_6_7_8_9_10, SixDet13S2_0_2_3_5_6_7_8_9_10, SixDet13S2_0_1_3_5_6_7_8_9_10, SixDet13S2_0_1_2_5_6_7_8_9_10]
  all_goals decide +kernel

def typedRow594 : LPoly := [(1,(0,0,0,0,0,0))]
def typedRow595 : LPoly := [(-1,(-1,0,0,0,0,0)),(21,(0,0,0,0,0,0))]
def typedRow596 : LPoly := [(-18,(-1,0,0,0,0,0)),(181,(0,0,0,0,0,0)),(1,(0,0,0,1,0,0))]
def typedRow597 : LPoly := [(-1,(-1,-1,0,0,0,0)),(-130,(-1,0,0,0,0,0)),(1,(0,-1,0,0,0,0)),(1,(0,-1,0,0,0,1)),(1,(0,0,-1,0,0,0)),(-1,(0,0,0,0,-1,0)),(831,(0,0,0,0,0,0)),(17,(0,0,0,1,0,0)),(1,(0,0,1,0,0,0)),(1,(0,1,0,0,0,-1)),(1,(0,1,0,0,0,0))]
def typedRow598 : LPoly := [(-12,(-1,-1,0,0,0,0)),(-1,(-1,-1,0,0,0,1)),(-1,(-1,0,-1,0,0,0)),(-485,(-1,0,0,0,0,0)),(1,(-1,0,0,1,1,0)),(-1,(-1,0,1,0,0,0)),(-1,(-1,1,0,0,0,-1)),(1,(0,-1,0,0,-1,0)),(11,(0,-1,0,0,0,0)),(11,(0,-1,0,0,0,1)),(12,(0,0,-1,0,0,0)),(-12,(0,0,0,0,-1,0)),(2203,(0,0,0,0,0,0)),(111,(0,0,0,1,0,0)),(12,(0,0,1,0,0,0)),(11,(0,1,0,0,0,-1)),(11,(0,1,0,0,0,0))]
def typedRow599 : LPoly := [(-1,(-1,-1,-1,0,0,0)),(-55,(-1,-1,0,0,0,0)),(-9,(-1,-1,0,0,0,1)),(-9,(-1,0,-1,0,0,0)),(-1,(-1,0,0,0,0,-1)),(-1001,(-1,0,0,0,0,0)),(11,(-1,0,0,1,1,0)),(-9,(-1,0,1,0,0,0)),(-9,(-1,1,0,0,0,-1)),(1,(0,-1,-1,0,0,0)),(8,(0,-1,0,0,-1,0)),(45,(0,-1,0,0,0,0)),(45,(0,-1,0,0,0,1)),(1,(0,-1,0,1,0,0)),(1,(0,-1,0,1,0,1)),(1,(0,-1,1,0,0,1)),(53,(0,0,-1,0,0,0)),(1,(0,0,-1,1,0,0)),(-1,(0,0,0,-1,-1,0)),(-1,(0,0,0,0,-1,-1))]
def typedRow600 : LPoly := [(-53,(0,0,0,0,-1,0)),(1,(0,0,0,0,0,-1)),(3413,(0,0,0,0,0,0)),(1,(0,0,0,0,0,1)),(352,(0,0,0,1,0,0)),(53,(0,0,1,0,0,0)),(1,(0,0,1,1,0,0)),(1,(0,1,-1,0,0,-1)),(-1,(0,1,0,0,-1,-1)),(45,(0,1,0,0,0,-1)),(45,(0,1,0,0,0,0)),(1,(0,1,0,1,0,-1)),(1,(0,1,0,1,0,0)),(1,(0,1,1,0,0,0))]
def typedRow601 : LPoly := (typedRow599++typedRow600)
def typedRow602 : LPoly := [(-8,(-1,-1,-1,0,0,0)),(-120,(-1,-1,0,0,0,0)),(-29,(-1,-1,0,0,0,1)),(1,(-1,-1,0,1,1,1)),(-1,(-1,-1,1,0,0,1)),(1,(-1,0,-1,0,0,-1)),(-27,(-1,0,-1,0,0,0)),(-7,(-1,0,0,0,0,-1)),(-1135,(-1,0,0,0,0,0)),(42,(-1,0,0,1,1,0)),(-27,(-1,0,1,0,0,0)),(-1,(-1,1,-1,0,0,-1)),(-29,(-1,1,0,0,0,-1)),(1,(-1,1,0,1,1,0)),(1,(0,-1,-1,0,-1,0)),(7,(0,-1,-1,0,0,0)),(1,(0,-1,0,-1,-1,0)),(22,(0,-1,0,0,-1,0)),(84,(0,-1,0,0,0,0)),(84,(0,-1,0,0,0,1))]
def typedRow603 : LPoly := [(7,(0,-1,0,1,0,0)),(7,(0,-1,0,1,0,1)),(7,(0,-1,1,0,0,1)),(1,(0,0,-1,0,-1,-1)),(-1,(0,0,-1,0,-1,0)),(-1,(0,0,-1,0,0,-1)),(106,(0,0,-1,0,0,0)),(8,(0,0,-1,1,0,0)),(-9,(0,0,0,-1,-1,0)),(-6,(0,0,0,0,-1,-1)),(-107,(0,0,0,0,-1,0)),(6,(0,0,0,0,0,-1)),(2978,(0,0,0,0,0,0)),(6,(0,0,0,0,0,1)),(562,(0,0,0,1,0,0)),(-1,(0,0,1,0,-1,0)),(106,(0,0,1,0,0,0)),(-1,(0,0,1,0,0,1)),(8,(0,0,1,1,0,0)),(7,(0,1,-1,0,0,-1))]
def typedRow604 : LPoly := [(-7,(0,1,0,0,-1,-1)),(84,(0,1,0,0,0,-1)),(84,(0,1,0,0,0,0)),(7,(0,1,0,1,0,-1)),(7,(0,1,0,1,0,0)),(7,(0,1,1,0,0,0))]
def typedRow605 : LPoly := (typedRow602++(typedRow603++typedRow604))
def typedRow606 : LPoly := [(-21,(-1,-1,-1,0,0,0)),(-126,(-1,-1,0,0,0,0)),(-40,(-1,-1,0,0,0,1)),(6,(-1,-1,0,1,1,1)),(-5,(-1,-1,1,0,0,1)),(5,(-1,0,-1,0,0,-1)),(-31,(-1,0,-1,0,0,0)),(1,(-1,0,-1,1,1,0)),(-16,(-1,0,0,0,0,-1)),(-660,(-1,0,0,0,0,0)),(67,(-1,0,0,1,1,0)),(-1,(-1,0,0,1,1,1)),(-31,(-1,0,1,0,0,0)),(1,(-1,0,1,1,1,0)),(-5,(-1,1,-1,0,0,-1)),(-40,(-1,1,0,0,0,-1)),(5,(-1,1,0,1,1,0)),(4,(0,-1,-1,0,-1,0)),(15,(0,-1,-1,0,0,0)),(1,(0,-1,-1,1,0,0))]
def typedRow607 : LPoly := [(5,(0,-1,0,-1,-1,0)),(24,(0,-1,0,0,-1,0)),(70,(0,-1,0,0,0,0)),(70,(0,-1,0,0,0,1)),(15,(0,-1,0,1,0,0)),(14,(0,-1,0,1,0,1)),(15,(0,-1,1,0,0,1)),(1,(0,-1,1,1,0,1)),(5,(0,0,-1,0,-1,-1)),(-4,(0,0,-1,0,-1,0)),(-4,(0,0,-1,0,0,-1)),(95,(0,0,-1,0,0,0)),(19,(0,0,-1,1,0,0)),(-1,(0,0,0,-1,-1,-1)),(-25,(0,0,0,-1,-1,0)),(-12,(0,0,0,0,-1,-1)),(-99,(0,0,0,0,-1,0)),(11,(0,0,0,0,0,-1)),(1328,(0,0,0,0,0,0)),(11,(0,0,0,0,0,1))]
def typedRow608 : LPoly := [(1,(0,0,0,1,0,-1)),(422,(0,0,0,1,0,0)),(1,(0,0,0,1,0,1)),(-4,(0,0,1,0,-1,0)),(95,(0,0,1,0,0,0)),(-4,(0,0,1,0,0,1)),(19,(0,0,1,1,0,0)),(-1,(0,1,-1,0,-1,-1)),(15,(0,1,-1,0,0,-1)),(1,(0,1,-1,1,0,-1)),(-1,(0,1,0,-1,-1,-1)),(-16,(0,1,0,0,-1,-1)),(70,(0,1,0,0,0,-1)),(70,(0,1,0,0,0,0)),(14,(0,1,0,1,0,-1)),(15,(0,1,0,1,0,0)),(15,(0,1,1,0,0,0)),(1,(0,1,1,1,0,0))]
def typedRow609 : LPoly := (typedRow606++(typedRow607++typedRow608))
def typedRow610 : LPoly := [(-20,(-1,-1,-1,0,0,0)),(-56,(-1,-1,0,0,0,0)),(-22,(-1,-1,0,0,0,1)),(10,(-1,-1,0,1,1,1)),(-6,(-1,-1,1,0,0,1)),(1,(-1,-1,1,1,1,1)),(6,(-1,0,-1,0,0,-1)),(-12,(-1,0,-1,0,0,0)),(3,(-1,0,-1,1,1,0)),(-13,(-1,0,0,0,0,-1)),(-167,(-1,0,0,0,0,0)),(42,(-1,0,0,1,1,0)),(-2,(-1,0,0,1,1,1)),(-12,(-1,0,1,0,0,0)),(3,(-1,0,1,1,1,0)),(1,(-1,0,1,1,1,1)),(-6,(-1,1,-1,0,0,-1)),(-22,(-1,1,0,0,0,-1)),(6,(-1,1,0,1,1,0)),(1,(-1,1,1,1,1,0))]
def typedRow611 : LPoly := [(1,(0,-1,-1,-1,-1,0)),(4,(0,-1,-1,0,-1,0)),(10,(0,-1,-1,0,0,0)),(3,(0,-1,-1,1,0,0)),(6,(0,-1,0,-1,-1,0)),(9,(0,-1,0,0,-1,0)),(21,(0,-1,0,0,0,0)),(21,(0,-1,0,0,0,1)),(10,(0,-1,0,1,0,0)),(7,(0,-1,0,1,0,1)),(9,(0,-1,1,0,0,1)),(3,(0,-1,1,1,0,1)),(1,(0,0,-1,-1,-1,-1)),(-1,(0,0,-1,-1,-1,0)),(7,(0,0,-1,0,-1,-1)),(-4,(0,0,-1,0,-1,0)),(-3,(0,0,-1,0,0,-1)),(33,(0,0,-1,0,0,0)),(-1,(0,0,-1,1,0,-1)),(13,(0,0,-1,1,0,0))]
def typedRow612 : LPoly := [(-3,(0,0,0,-1,-1,-1)),(-23,(0,0,0,-1,-1,0)),(-9,(0,0,0,0,-1,-1)),(-38,(0,0,0,0,-1,0)),(6,(0,0,0,0,0,-1)),(241,(0,0,0,0,0,0)),(6,(0,0,0,0,0,1)),(2,(0,0,0,1,0,-1)),(124,(0,0,0,1,0,0)),(2,(0,0,0,1,0,1)),(-1,(0,0,1,-1,-1,0)),(-4,(0,0,1,0,-1,0)),(33,(0,0,1,0,0,0)),(-3,(0,0,1,0,0,1)),(13,(0,0,1,1,0,0)),(-1,(0,0,1,1,0,1)),(-3,(0,1,-1,0,-1,-1)),(9,(0,1,-1,0,0,-1)),(3,(0,1,-1,1,0,-1)),(-4,(0,1,0,-1,-1,-1))]
def typedRow613 : LPoly := [(-13,(0,1,0,0,-1,-1)),(21,(0,1,0,0,0,-1)),(21,(0,1,0,0,0,0)),(7,(0,1,0,1,0,-1)),(10,(0,1,0,1,0,0)),(10,(0,1,1,0,0,0)),(3,(0,1,1,1,0,0))]
def typedRow614 : LPoly := ((typedRow610++typedRow611)++(typedRow612++typedRow613))
def typedRow615 : LPoly := [(-5,(-1,-1,-1,0,0,0)),(-7,(-1,-1,0,0,0,0)),(-3,(-1,-1,0,0,0,1)),(4,(-1,-1,0,1,1,1)),(-1,(-1,-1,1,0,0,1)),(2,(-1,-1,1,1,1,1)),(1,(-1,0,-1,0,0,-1)),(-1,(-1,0,-1,0,0,0)),(2,(-1,0,-1,1,1,0)),(-2,(-1,0,0,0,0,-1)),(-13,(-1,0,0,0,0,0)),(7,(-1,0,0,1,1,0)),(-1,(-1,0,1,0,0,0)),(2,(-1,0,1,1,1,0)),(1,(-1,0,1,1,1,1)),(-1,(-1,1,-1,0,0,-1)),(-3,(-1,1,0,0,0,-1)),(1,(-1,1,0,1,1,0)),(1,(-1,1,1,1,1,0)),(1,(0,-1,-1,-1,-1,0))]
def typedRow616 : LPoly := [(1,(0,-1,-1,0,-1,0)),(1,(0,-1,-1,0,0,0)),(1,(0,-1,-1,1,0,0)),(1,(0,-1,0,-1,-1,0)),(1,(0,-1,0,0,-1,0)),(1,(0,-1,0,0,0,0)),(1,(0,-1,0,1,0,0)),(2,(0,0,-1,-1,-1,-1)),(-1,(0,0,-1,-1,-1,0)),(2,(0,0,-1,0,-1,-1)),(-1,(0,0,-1,0,-1,0)),(2,(0,0,-1,0,0,0)),(2,(0,0,-1,1,0,0)),(-2,(0,0,0,-1,-1,-1)),(-5,(0,0,0,-1,-1,0)),(-2,(0,0,0,0,-1,-1)),(-5,(0,0,0,0,-1,0)),(9,(0,0,0,0,0,0)),(9,(0,0,0,1,0,0)),(-1,(0,0,1,-1,-1,0))]
def typedRow617 : LPoly := [(-1,(0,0,1,0,-1,0)),(2,(0,0,1,0,0,0)),(2,(0,0,1,1,0,0)),(-1,(0,1,-1,-1,-1,-1)),(-1,(0,1,-1,0,-1,-1)),(-3,(0,1,0,-1,-1,-1)),(-3,(0,1,0,0,-1,-1)),(1,(0,1,0,0,0,0)),(1,(0,1,0,1,0,0)),(1,(0,1,1,0,0,0)),(1,(0,1,1,1,0,0))]
def typedRow618 : LPoly := (typedRow615++(typedRow616++typedRow617))
def SixDet13S1_0_1_2_4_5_6_7_8_9_10Val : UPoly := [(1,typedRow594),(2,typedRow595),(3,typedRow596),(4,typedRow597),(5,typedRow598),(6,typedRow601),(7,typedRow605),(8,typedRow609),(9,typedRow614),(10,typedRow618)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet13S1_0_1_2_4_5_6_7_8_9_10 : detFuel 10 SixDet13M [0, 1, 2, 4, 5, 6, 7, 8, 9, 10] 1 = SixDet13S1_0_1_2_4_5_6_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 9 SixDet13M [1, 2, 4, 5, 6, 7, 8, 9, 10] 2)) (addUP (negUP (mulEntry (Entry.diag 2) (detFuel 9 SixDet13M [0, 2, 4, 5, 6, 7, 8, 9, 10] 2))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 9 SixDet13M [0, 1, 4, 5, 6, 7, 8, 9, 10] 2)) ([]))) = SixDet13S1_0_1_2_4_5_6_7_8_9_10Val
  rw [SixDet13S2_1_2_4_5_6_7_8_9_10, SixDet13S2_0_2_4_5_6_7_8_9_10, SixDet13S2_0_1_4_5_6_7_8_9_10]
  all_goals decide +kernel

def typedRow619 : LPoly := [(1,(0,0,0,0,0,0))]
def typedRow620 : LPoly := [(22,(0,0,0,0,0,0))]
def typedRow621 : LPoly := [(1,(-1,0,0,0,0,0)),(1,(0,0,0,-1,0,0)),(198,(0,0,0,0,0,0))]
def typedRow622 : LPoly := [(-1,(-1,0,0,-1,0,0)),(16,(-1,0,0,0,0,0)),(1,(-1,0,0,0,1,0)),(1,(0,-1,0,0,0,0)),(1,(0,-1,0,0,0,1)),(1,(0,0,-1,0,0,0)),(17,(0,0,0,-1,0,0)),(945,(0,0,0,0,0,0)),(1,(0,0,1,0,0,0)),(1,(0,1,0,0,0,-1)),(1,(0,1,0,0,0,0)),(1,(1,0,0,0,-1,0))]
def typedRow623 : LPoly := [(1,(-1,-1,0,0,0,0)),(-13,(-1,0,0,-1,0,0)),(99,(-1,0,0,0,0,0)),(12,(-1,0,0,0,1,0)),(11,(0,-1,0,0,0,0)),(12,(0,-1,0,0,0,1)),(13,(0,0,-1,0,0,0)),(1,(0,0,0,-1,-1,0)),(111,(0,0,0,-1,0,0)),(1,(0,0,0,0,-1,0)),(2592,(0,0,0,0,0,0)),(13,(0,0,1,0,0,0)),(12,(0,1,0,0,0,-1)),(11,(0,1,0,0,0,0)),(1,(1,0,0,-1,-1,0)),(12,(1,0,0,0,-1,0))]
def typedRow624 : LPoly := [(-1,(-1,-1,0,-1,0,0)),(10,(-1,-1,0,0,0,0)),(1,(-1,-1,0,0,0,1)),(1,(-1,-1,0,0,1,1)),(1,(-1,0,-1,0,0,0)),(-60,(-1,0,0,-1,0,0)),(301,(-1,0,0,0,0,0)),(53,(-1,0,0,0,1,0)),(1,(-1,0,1,0,0,0)),(1,(-1,1,0,0,0,-1)),(1,(-1,1,0,0,1,0)),(1,(0,-1,-1,0,0,0)),(-1,(0,-1,0,-1,-1,0)),(1,(0,-1,0,-1,0,0)),(1,(0,-1,0,-1,0,1)),(-1,(0,-1,0,0,-1,0)),(44,(0,-1,0,0,0,0)),(53,(0,-1,0,0,0,1)),(1,(0,-1,1,0,0,1)),(1,(0,0,-1,-1,0,0))]
def typedRow625 : LPoly := [(61,(0,0,-1,0,0,0)),(10,(0,0,0,-1,-1,0)),(352,(0,0,0,-1,0,0)),(10,(0,0,0,0,-1,0)),(1,(0,0,0,0,0,-1)),(4143,(0,0,0,0,0,0)),(1,(0,0,0,0,0,1)),(1,(0,0,1,-1,0,0)),(61,(0,0,1,0,0,0)),(1,(0,1,-1,0,0,-1)),(1,(0,1,0,-1,0,-1)),(1,(0,1,0,-1,0,0)),(53,(0,1,0,0,0,-1)),(44,(0,1,0,0,0,0)),(1,(0,1,1,0,0,0)),(1,(1,-1,0,0,-1,0)),(11,(1,0,0,-1,-1,0)),(53,(1,0,0,0,-1,0)),(1,(1,1,0,0,-1,-1))]
def typedRow626 : LPoly := (typedRow624++typedRow625)
def typedRow627 : LPoly := [(1,(-1,-1,-1,0,0,0)),(-7,(-1,-1,0,-1,0,0)),(-1,(-1,-1,0,-1,0,1)),(36,(-1,-1,0,0,0,0)),(7,(-1,-1,0,0,0,1)),(7,(-1,-1,0,0,1,1)),(-1,(-1,0,-1,-1,0,0)),(7,(-1,0,-1,0,0,0)),(1,(-1,0,-1,0,1,0)),(-119,(-1,0,0,-1,0,0)),(1,(-1,0,0,0,0,-1)),(471,(-1,0,0,0,0,0)),(109,(-1,0,0,0,1,0)),(-1,(-1,0,0,0,1,1)),(-1,(-1,0,1,-1,0,0)),(7,(-1,0,1,0,0,0)),(1,(-1,0,1,0,1,0)),(-1,(-1,1,0,-1,0,-1)),(7,(-1,1,0,0,0,-1)),(6,(-1,1,0,0,1,0))]
def typedRow628 : LPoly := [(7,(0,-1,-1,0,0,0)),(-7,(0,-1,0,-1,-1,0)),(7,(0,-1,0,-1,0,0)),(7,(0,-1,0,-1,0,1)),(-6,(0,-1,0,0,-1,0)),(78,(0,-1,0,0,0,0)),(106,(0,-1,0,0,0,1)),(8,(0,-1,1,0,0,1)),(8,(0,0,-1,-1,0,0)),(-1,(0,0,-1,0,0,-1)),(127,(0,0,-1,0,0,0)),(1,(0,0,0,-1,-1,-1)),(34,(0,0,0,-1,-1,0)),(562,(0,0,0,-1,0,0)),(1,(0,0,0,0,-1,-1)),(34,(0,0,0,0,-1,0)),(6,(0,0,0,0,0,-1)),(3747,(0,0,0,0,0,0)),(6,(0,0,0,0,0,1)),(8,(0,0,1,-1,0,0))]
def typedRow629 : LPoly := [(127,(0,0,1,0,0,0)),(-1,(0,0,1,0,0,1)),(8,(0,1,-1,0,0,-1)),(1,(0,1,0,-1,-1,-1)),(7,(0,1,0,-1,0,-1)),(7,(0,1,0,-1,0,0)),(1,(0,1,0,0,-1,-1)),(106,(0,1,0,0,0,-1)),(78,(0,1,0,0,0,0)),(7,(0,1,1,0,0,0)),(1,(1,-1,0,-1,-1,0)),(6,(1,-1,0,0,-1,0)),(1,(1,0,-1,0,-1,0)),(42,(1,0,0,-1,-1,0)),(-1,(1,0,0,0,-1,-1)),(109,(1,0,0,0,-1,0)),(1,(1,0,1,0,-1,0)),(1,(1,1,0,-1,-1,-1)),(7,(1,1,0,0,-1,-1))]
def typedRow630 : LPoly := (typedRow627++(typedRow628++typedRow629))
def typedRow631 : LPoly := [(-1,(-1,-1,-1,-1,0,0)),(6,(-1,-1,-1,0,0,0)),(-15,(-1,-1,0,-1,0,0)),(-4,(-1,-1,0,-1,0,1)),(56,(-1,-1,0,0,0,0)),(16,(-1,-1,0,0,0,1)),(16,(-1,-1,0,0,1,1)),(1,(-1,-1,1,0,0,1)),(1,(-1,-1,1,0,1,1)),(-4,(-1,0,-1,-1,0,0)),(-1,(-1,0,-1,0,0,-1)),(14,(-1,0,-1,0,0,0)),(4,(-1,0,-1,0,1,0)),(-1,(-1,0,0,-1,0,-1)),(-96,(-1,0,0,-1,0,0)),(5,(-1,0,0,0,0,-1)),(362,(-1,0,0,0,0,0)),(109,(-1,0,0,0,1,0)),(-3,(-1,0,0,0,1,1)),(-4,(-1,0,1,-1,0,0))]
def typedRow632 : LPoly := [(14,(-1,0,1,0,0,0)),(4,(-1,0,1,0,1,0)),(1,(-1,0,1,0,1,1)),(1,(-1,1,-1,0,0,-1)),(-4,(-1,1,0,-1,0,-1)),(16,(-1,1,0,0,0,-1)),(11,(-1,1,0,0,1,0)),(1,(-1,1,1,0,1,0)),(-1,(0,-1,-1,-1,-1,0)),(1,(0,-1,-1,-1,0,0)),(-1,(0,-1,-1,0,-1,0)),(14,(0,-1,-1,0,0,0)),(-16,(0,-1,0,-1,-1,0)),(15,(0,-1,0,-1,0,0)),(14,(0,-1,0,-1,0,1)),(-11,(0,-1,0,0,-1,0)),(60,(0,-1,0,0,0,0)),(96,(0,-1,0,0,0,1)),(1,(0,-1,1,-1,0,1)),(19,(0,-1,1,0,0,1))]
def typedRow633 : LPoly := [(-1,(0,0,-1,-1,-1,-1)),(1,(0,0,-1,-1,-1,0)),(19,(0,0,-1,-1,0,0)),(-1,(0,0,-1,0,-1,-1)),(1,(0,0,-1,0,-1,0)),(-4,(0,0,-1,0,0,-1)),(117,(0,0,-1,0,0,0)),(5,(0,0,0,-1,-1,-1)),(48,(0,0,0,-1,-1,0)),(1,(0,0,0,-1,0,-1)),(422,(0,0,0,-1,0,0)),(1,(0,0,0,-1,0,1)),(4,(0,0,0,0,-1,-1)),(48,(0,0,0,0,-1,0)),(10,(0,0,0,0,0,-1)),(1780,(0,0,0,0,0,0)),(10,(0,0,0,0,0,1)),(1,(0,0,1,-1,-1,0)),(19,(0,0,1,-1,0,0)),(1,(0,0,1,0,-1,0))]
def typedRow634 : LPoly := [(117,(0,0,1,0,0,0)),(-4,(0,0,1,0,0,1)),(1,(0,1,-1,-1,0,-1)),(19,(0,1,-1,0,0,-1)),(5,(0,1,0,-1,-1,-1)),(14,(0,1,0,-1,0,-1)),(15,(0,1,0,-1,0,0)),(5,(0,1,0,0,-1,-1)),(96,(0,1,0,0,0,-1)),(60,(0,1,0,0,0,0)),(1,(0,1,1,-1,0,0)),(14,(0,1,1,0,0,0)),(1,(1,-1,-1,0,-1,0)),(5,(1,-1,0,-1,-1,0)),(11,(1,-1,0,0,-1,0)),(1,(1,0,-1,-1,-1,0)),(1,(1,0,-1,0,-1,-1)),(4,(1,0,-1,0,-1,0)),(-1,(1,0,0,-1,-1,-1)),(67,(1,0,0,-1,-1,0))]
def typedRow635 : LPoly := [(-3,(1,0,0,0,-1,-1)),(109,(1,0,0,0,-1,0)),(1,(1,0,1,-1,-1,0)),(4,(1,0,1,0,-1,0)),(1,(1,1,-1,0,-1,-1)),(6,(1,1,0,-1,-1,-1)),(16,(1,1,0,0,-1,-1))]
def typedRow636 : LPoly := ((typedRow631++typedRow632)++(typedRow633++(typedRow634++typedRow635)))
def typedRow637 : LPoly := [(-3,(-1,-1,-1,-1,0,0)),(10,(-1,-1,-1,0,0,0)),(-10,(-1,-1,0,-1,0,0)),(-3,(-1,-1,0,-1,0,1)),(35,(-1,-1,0,0,0,0)),(13,(-1,-1,0,0,0,1)),(14,(-1,-1,0,0,1,1)),(-1,(-1,-1,1,-1,0,1)),(3,(-1,-1,1,0,0,1)),(3,(-1,-1,1,0,1,1)),(1,(-1,0,-1,-1,0,-1)),(-2,(-1,0,-1,-1,0,0)),(-3,(-1,0,-1,0,0,-1)),(8,(-1,0,-1,0,0,0)),(5,(-1,0,-1,0,1,0)),(-2,(-1,0,0,-1,0,-1)),(-25,(-1,0,0,-1,0,0)),(7,(-1,0,0,0,0,-1)),(119,(-1,0,0,0,0,0)),(49,(-1,0,0,0,1,0))]
def typedRow638 : LPoly := [(-2,(-1,0,0,0,1,1)),(-2,(-1,0,1,-1,0,0)),(8,(-1,0,1,0,0,0)),(5,(-1,0,1,0,1,0)),(2,(-1,0,1,0,1,1)),(-1,(-1,1,-1,-1,0,-1)),(3,(-1,1,-1,0,0,-1)),(-3,(-1,1,0,-1,0,-1)),(13,(-1,1,0,0,0,-1)),(7,(-1,1,0,0,1,0)),(2,(-1,1,1,0,1,0)),(-3,(0,-1,-1,-1,-1,0)),(3,(0,-1,-1,-1,0,0)),(-2,(0,-1,-1,0,-1,0)),(8,(0,-1,-1,0,0,0)),(-13,(0,-1,0,-1,-1,0)),(10,(0,-1,0,-1,0,0)),(7,(0,-1,0,-1,0,1)),(-7,(0,-1,0,0,-1,0)),(17,(0,-1,0,0,0,0))]
def typedRow639 : LPoly := [(36,(0,-1,0,0,0,1)),(3,(0,-1,1,-1,0,1)),(13,(0,-1,1,0,0,1)),(-4,(0,0,-1,-1,-1,-1)),(2,(0,0,-1,-1,-1,0)),(-1,(0,0,-1,-1,0,-1)),(13,(0,0,-1,-1,0,0)),(-3,(0,0,-1,0,-1,-1)),(2,(0,0,-1,0,-1,0)),(-2,(0,0,-1,0,0,-1)),(43,(0,0,-1,0,0,0)),(7,(0,0,0,-1,-1,-1)),(28,(0,0,0,-1,-1,0)),(2,(0,0,0,-1,0,-1)),(124,(0,0,0,-1,0,0)),(2,(0,0,0,-1,0,1)),(5,(0,0,0,0,-1,-1)),(28,(0,0,0,0,-1,0)),(4,(0,0,0,0,0,-1)),(379,(0,0,0,0,0,0))]
def typedRow640 : LPoly := [(4,(0,0,0,0,0,1)),(2,(0,0,1,-1,-1,0)),(13,(0,0,1,-1,0,0)),(-1,(0,0,1,-1,0,1)),(2,(0,0,1,0,-1,0)),(43,(0,0,1,0,0,0)),(-2,(0,0,1,0,0,1)),(1,(0,1,-1,-1,-1,-1)),(3,(0,1,-1,-1,0,-1)),(1,(0,1,-1,0,-1,-1)),(13,(0,1,-1,0,0,-1)),(7,(0,1,0,-1,-1,-1)),(7,(0,1,0,-1,0,-1)),(10,(0,1,0,-1,0,0)),(7,(0,1,0,0,-1,-1)),(36,(0,1,0,0,0,-1)),(17,(0,1,0,0,0,0)),(3,(0,1,1,-1,0,0)),(8,(0,1,1,0,0,0)),(1,(1,-1,-1,-1,-1,0))]
def typedRow641 : LPoly := [(2,(1,-1,-1,0,-1,0)),(6,(1,-1,0,-1,-1,0)),(7,(1,-1,0,0,-1,0)),(1,(1,0,-1,-1,-1,-1)),(3,(1,0,-1,-1,-1,0)),(2,(1,0,-1,0,-1,-1)),(5,(1,0,-1,0,-1,0)),(-2,(1,0,0,-1,-1,-1)),(42,(1,0,0,-1,-1,0)),(-2,(1,0,0,0,-1,-1)),(49,(1,0,0,0,-1,0)),(3,(1,0,1,-1,-1,0)),(5,(1,0,1,0,-1,0)),(1,(1,1,-1,-1,-1,-1)),(3,(1,1,-1,0,-1,-1)),(10,(1,1,0,-1,-1,-1)),(14,(1,1,0,0,-1,-1))]
def typedRow642 : LPoly := ((typedRow637++typedRow638)++(typedRow639++(typedRow640++typedRow641)))
def typedRow643 : LPoly := [(-1,(-1,-1,-1,-1,0,0)),(4,(-1,-1,-1,0,0,0)),(-1,(-1,-1,0,-1,0,0)),(6,(-1,-1,0,0,0,0)),(3,(-1,-1,0,0,0,1)),(4,(-1,-1,0,0,1,1)),(1,(-1,-1,1,0,0,1)),(2,(-1,-1,1,0,1,1)),(-1,(-1,0,-1,0,0,-1)),(1,(-1,0,-1,0,0,0)),(2,(-1,0,-1,0,1,0)),(-1,(-1,0,0,-1,0,0)),(2,(-1,0,0,0,0,-1)),(12,(-1,0,0,0,0,0)),(7,(-1,0,0,0,1,0)),(1,(-1,0,1,0,0,0)),(2,(-1,0,1,0,1,0)),(1,(-1,0,1,0,1,1)),(1,(-1,1,-1,0,0,-1)),(3,(-1,1,0,0,0,-1))]
def typedRow644 : LPoly := [(1,(-1,1,0,0,1,0)),(1,(-1,1,1,0,1,0)),(-2,(0,-1,-1,-1,-1,0)),(1,(0,-1,-1,-1,0,0)),(-1,(0,-1,-1,0,-1,0)),(1,(0,-1,-1,0,0,0)),(-2,(0,-1,0,-1,-1,0)),(1,(0,-1,0,-1,0,0)),(-1,(0,-1,0,0,-1,0)),(1,(0,-1,0,0,0,0)),(4,(0,-1,0,0,0,1)),(2,(0,-1,1,0,0,1)),(-3,(0,0,-1,-1,-1,-1)),(1,(0,0,-1,-1,-1,0)),(2,(0,0,-1,-1,0,0)),(-2,(0,0,-1,0,-1,-1)),(1,(0,0,-1,0,-1,0)),(4,(0,0,-1,0,0,0)),(2,(0,0,0,-1,-1,-1)),(5,(0,0,0,-1,-1,0))]
def typedRow645 : LPoly := [(9,(0,0,0,-1,0,0)),(2,(0,0,0,0,-1,-1)),(5,(0,0,0,0,-1,0)),(24,(0,0,0,0,0,0)),(1,(0,0,1,-1,-1,0)),(2,(0,0,1,-1,0,0)),(1,(0,0,1,0,-1,0)),(4,(0,0,1,0,0,0)),(1,(0,1,-1,-1,-1,-1)),(1,(0,1,-1,0,-1,-1)),(2,(0,1,-1,0,0,-1)),(3,(0,1,0,-1,-1,-1)),(1,(0,1,0,-1,0,0)),(3,(0,1,0,0,-1,-1)),(4,(0,1,0,0,0,-1)),(1,(0,1,0,0,0,0)),(1,(0,1,1,-1,0,0)),(1,(0,1,1,0,0,0)),(1,(1,-1,-1,-1,-1,0)),(1,(1,-1,-1,0,-1,0))]
def typedRow646 : LPoly := [(1,(1,-1,0,-1,-1,0)),(1,(1,-1,0,0,-1,0)),(1,(1,0,-1,-1,-1,-1)),(2,(1,0,-1,-1,-1,0)),(1,(1,0,-1,0,-1,-1)),(2,(1,0,-1,0,-1,0)),(7,(1,0,0,-1,-1,0)),(7,(1,0,0,0,-1,0)),(2,(1,0,1,-1,-1,0)),(2,(1,0,1,0,-1,0)),(2,(1,1,-1,-1,-1,-1)),(2,(1,1,-1,0,-1,-1)),(4,(1,1,0,-1,-1,-1)),(4,(1,1,0,0,-1,-1))]
def typedRow647 : LPoly := ((typedRow643++typedRow644)++(typedRow645++typedRow646))
def SixDet13S1_0_2_3_4_5_6_7_8_9_10Val : UPoly := [(1,typedRow619),(2,typedRow620),(3,typedRow621),(4,typedRow622),(5,typedRow623),(6,typedRow626),(7,typedRow630),(8,typedRow636),(9,typedRow642),(10,typedRow647)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet13S1_0_2_3_4_5_6_7_8_9_10 : detFuel 10 SixDet13M [0, 2, 3, 4, 5, 6, 7, 8, 9, 10] 1 = SixDet13S1_0_2_3_4_5_6_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 9 SixDet13M [2, 3, 4, 5, 6, 7, 8, 9, 10] 2)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 9 SixDet13M [0, 3, 4, 5, 6, 7, 8, 9, 10] 2))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 9 SixDet13M [0, 2, 4, 5, 6, 7, 8, 9, 10] 2)) ([]))) = SixDet13S1_0_2_3_4_5_6_7_8_9_10Val
  rw [SixDet13S2_2_3_4_5_6_7_8_9_10, SixDet13S2_0_3_4_5_6_7_8_9_10, SixDet13S2_0_2_4_5_6_7_8_9_10]
  all_goals decide +kernel

def typedRow648 : LPoly := [(1,(0,0,0,0,0,0))]
def typedRow649 : LPoly := [(25,(0,0,0,0,0,0))]
def typedRow650 : LPoly := [(262,(0,0,0,0,0,0))]
def typedRow651 : LPoly := [(1,(-1,0,0,0,1,0)),(1,(0,-1,0,0,0,0)),(1,(0,-1,0,0,0,1)),(1,(0,0,-1,0,0,0)),(1,(0,0,0,-1,0,0)),(1502,(0,0,0,0,0,0)),(1,(0,0,0,1,0,0)),(1,(0,0,1,0,0,0)),(1,(0,1,0,0,0,-1)),(1,(0,1,0,0,0,0)),(1,(1,0,0,0,-1,0))]
def typedRow652 : LPoly := [(14,(-1,0,0,0,1,0)),(14,(0,-1,0,0,0,0)),(15,(0,-1,0,0,0,1)),(16,(0,0,-1,0,0,0)),(17,(0,0,0,-1,0,0)),(5153,(0,0,0,0,0,0)),(17,(0,0,0,1,0,0)),(16,(0,0,1,0,0,0)),(15,(0,1,0,0,0,-1)),(14,(0,1,0,0,0,0)),(14,(1,0,0,0,-1,0))]
def typedRow653 : LPoly := [(1,(-1,-1,0,0,1,1)),(76,(-1,0,0,0,1,0)),(1,(-1,0,0,1,1,0)),(1,(-1,1,0,0,1,0)),(1,(0,-1,-1,0,0,0)),(76,(0,-1,0,0,0,0)),(87,(0,-1,0,0,0,1)),(1,(0,-1,1,0,0,1)),(98,(0,0,-1,0,0,0)),(111,(0,0,0,-1,0,0)),(1,(0,0,0,0,0,-1)),(10871,(0,0,0,0,0,0)),(1,(0,0,0,0,0,1)),(111,(0,0,0,1,0,0)),(98,(0,0,1,0,0,0)),(1,(0,1,-1,0,0,-1)),(87,(0,1,0,0,0,-1)),(76,(0,1,0,0,0,0)),(1,(0,1,1,0,0,0)),(1,(1,-1,0,0,-1,0))]
def typedRow654 : LPoly := [(1,(1,0,0,-1,-1,0)),(76,(1,0,0,0,-1,0)),(1,(1,1,0,0,-1,-1))]
def typedRow655 : LPoly := (typedRow653++typedRow654)
def typedRow656 : LPoly := [(9,(-1,-1,0,0,1,1)),(1,(-1,0,-1,0,1,0)),(204,(-1,0,0,0,1,0)),(-1,(-1,0,0,0,1,1)),(11,(-1,0,0,1,1,0)),(1,(-1,0,1,0,1,0)),(8,(-1,1,0,0,1,0)),(10,(0,-1,-1,0,0,0)),(1,(0,-1,0,-1,0,0)),(1,(0,-1,0,-1,0,1)),(202,(0,-1,0,0,0,0)),(247,(0,-1,0,0,0,1)),(1,(0,-1,0,1,0,0)),(1,(0,-1,0,1,0,1)),(11,(0,-1,1,0,0,1)),(1,(0,0,-1,-1,0,0)),(-1,(0,0,-1,0,0,-1)),(291,(0,0,-1,0,0,0)),(1,(0,0,-1,1,0,0)),(352,(0,0,0,-1,0,0))]
def typedRow657 : LPoly := [(9,(0,0,0,0,0,-1)),(13950,(0,0,0,0,0,0)),(9,(0,0,0,0,0,1)),(352,(0,0,0,1,0,0)),(1,(0,0,1,-1,0,0)),(291,(0,0,1,0,0,0)),(-1,(0,0,1,0,0,1)),(1,(0,0,1,1,0,0)),(11,(0,1,-1,0,0,-1)),(1,(0,1,0,-1,0,-1)),(1,(0,1,0,-1,0,0)),(247,(0,1,0,0,0,-1)),(202,(0,1,0,0,0,0)),(1,(0,1,0,1,0,-1)),(1,(0,1,0,1,0,0)),(10,(0,1,1,0,0,0)),(8,(1,-1,0,0,-1,0)),(1,(1,0,-1,0,-1,0)),(11,(1,0,0,-1,-1,0)),(-1,(1,0,0,0,-1,-1))]
def typedRow658 : LPoly := [(204,(1,0,0,0,-1,0)),(1,(1,0,1,0,-1,0)),(9,(1,1,0,0,-1,-1))]
def typedRow659 : LPoly := (typedRow656++(typedRow657++typedRow658))
def typedRow660 : LPoly := [(29,(-1,-1,0,0,1,1)),(1,(-1,-1,0,1,1,1)),(1,(-1,-1,1,0,1,1)),(6,(-1,0,-1,0,1,0)),(285,(-1,0,0,0,1,0)),(-5,(-1,0,0,0,1,1)),(42,(-1,0,0,1,1,0)),(6,(-1,0,1,0,1,0)),(1,(-1,0,1,0,1,1)),(22,(-1,1,0,0,1,0)),(1,(-1,1,0,1,1,0)),(1,(-1,1,1,0,1,0)),(34,(0,-1,-1,0,0,0)),(7,(0,-1,0,-1,0,0)),(7,(0,-1,0,-1,0,1)),(272,(0,-1,0,0,0,0)),(357,(0,-1,0,0,0,1)),(7,(0,-1,0,1,0,0)),(7,(0,-1,0,1,0,1)),(41,(0,-1,1,0,0,1))]
def typedRow661 : LPoly := [(8,(0,0,-1,-1,0,0)),(-7,(0,0,-1,0,0,-1)),(436,(0,0,-1,0,0,0)),(8,(0,0,-1,1,0,0)),(562,(0,0,0,-1,0,0)),(27,(0,0,0,0,0,-1)),(10396,(0,0,0,0,0,0)),(27,(0,0,0,0,0,1)),(562,(0,0,0,1,0,0)),(8,(0,0,1,-1,0,0)),(436,(0,0,1,0,0,0)),(-7,(0,0,1,0,0,1)),(8,(0,0,1,1,0,0)),(41,(0,1,-1,0,0,-1)),(7,(0,1,0,-1,0,-1)),(7,(0,1,0,-1,0,0)),(357,(0,1,0,0,0,-1)),(272,(0,1,0,0,0,0)),(7,(0,1,0,1,0,-1)),(7,(0,1,0,1,0,0))]
def typedRow662 : LPoly := [(34,(0,1,1,0,0,0)),(1,(1,-1,-1,0,-1,0)),(1,(1,-1,0,-1,-1,0)),(22,(1,-1,0,0,-1,0)),(1,(1,0,-1,0,-1,-1)),(6,(1,0,-1,0,-1,0)),(42,(1,0,0,-1,-1,0)),(-5,(1,0,0,0,-1,-1)),(285,(1,0,0,0,-1,0)),(6,(1,0,1,0,-1,0)),(1,(1,1,-1,0,-1,-1)),(1,(1,1,0,-1,-1,-1)),(29,(1,1,0,0,-1,-1))]
def typedRow663 : LPoly := (typedRow660++(typedRow661++typedRow662))
def typedRow664 : LPoly := [(40,(-1,-1,0,0,1,1)),(6,(-1,-1,0,1,1,1)),(5,(-1,-1,1,0,1,1)),(12,(-1,0,-1,0,1,0)),(1,(-1,0,-1,1,1,0)),(200,(-1,0,0,0,1,0)),(-7,(-1,0,0,0,1,1)),(67,(-1,0,0,1,1,0)),(-1,(-1,0,0,1,1,1)),(12,(-1,0,1,0,1,0)),(4,(-1,0,1,0,1,1)),(1,(-1,0,1,1,1,0)),(24,(-1,1,0,0,1,0)),(5,(-1,1,0,1,1,0)),(4,(-1,1,1,0,1,0)),(1,(0,-1,-1,-1,0,0)),(46,(0,-1,-1,0,0,0)),(1,(0,-1,-1,1,0,0)),(15,(0,-1,0,-1,0,0)),(14,(0,-1,0,-1,0,1))]
def typedRow665 : LPoly := [(172,(0,-1,0,0,0,0)),(247,(0,-1,0,0,0,1)),(15,(0,-1,0,1,0,0)),(14,(0,-1,0,1,0,1)),(1,(0,-1,1,-1,0,1)),(60,(0,-1,1,0,0,1)),(1,(0,-1,1,1,0,1)),(19,(0,0,-1,-1,0,0)),(-13,(0,0,-1,0,0,-1)),(311,(0,0,-1,0,0,0)),(19,(0,0,-1,1,0,0)),(1,(0,0,0,-1,0,-1)),(422,(0,0,0,-1,0,0)),(1,(0,0,0,-1,0,1)),(31,(0,0,0,0,0,-1)),(4099,(0,0,0,0,0,0)),(31,(0,0,0,0,0,1)),(1,(0,0,0,1,0,-1)),(422,(0,0,0,1,0,0)),(1,(0,0,0,1,0,1))]
def typedRow666 : LPoly := [(19,(0,0,1,-1,0,0)),(311,(0,0,1,0,0,0)),(-13,(0,0,1,0,0,1)),(19,(0,0,1,1,0,0)),(1,(0,1,-1,-1,0,-1)),(60,(0,1,-1,0,0,-1)),(1,(0,1,-1,1,0,-1)),(14,(0,1,0,-1,0,-1)),(15,(0,1,0,-1,0,0)),(247,(0,1,0,0,0,-1)),(172,(0,1,0,0,0,0)),(14,(0,1,0,1,0,-1)),(15,(0,1,0,1,0,0)),(1,(0,1,1,-1,0,0)),(46,(0,1,1,0,0,0)),(1,(0,1,1,1,0,0)),(4,(1,-1,-1,0,-1,0)),(5,(1,-1,0,-1,-1,0)),(24,(1,-1,0,0,-1,0)),(1,(1,0,-1,-1,-1,0))]
def typedRow667 : LPoly := [(4,(1,0,-1,0,-1,-1)),(12,(1,0,-1,0,-1,0)),(-1,(1,0,0,-1,-1,-1)),(67,(1,0,0,-1,-1,0)),(-7,(1,0,0,0,-1,-1)),(200,(1,0,0,0,-1,0)),(1,(1,0,1,-1,-1,0)),(12,(1,0,1,0,-1,0)),(5,(1,1,-1,0,-1,-1)),(6,(1,1,0,-1,-1,-1)),(40,(1,1,0,0,-1,-1))]
def typedRow668 : LPoly := ((typedRow664++typedRow665)++(typedRow666++typedRow667))
def typedRow669 : LPoly := [(22,(-1,-1,0,0,1,1)),(10,(-1,-1,0,1,1,1)),(7,(-1,-1,1,0,1,1)),(1,(-1,-1,1,1,1,1)),(9,(-1,0,-1,0,1,0)),(3,(-1,0,-1,1,1,0)),(63,(-1,0,0,0,1,0)),(-2,(-1,0,0,0,1,1)),(42,(-1,0,0,1,1,0)),(-2,(-1,0,0,1,1,1)),(9,(-1,0,1,0,1,0)),(4,(-1,0,1,0,1,1)),(3,(-1,0,1,1,1,0)),(1,(-1,0,1,1,1,1)),(9,(-1,1,0,0,1,0)),(6,(-1,1,0,1,1,0)),(4,(-1,1,1,0,1,0)),(1,(-1,1,1,1,1,0)),(3,(0,-1,-1,-1,0,0)),(21,(0,-1,-1,0,0,0))]
def typedRow670 : LPoly := [(3,(0,-1,-1,1,0,0)),(10,(0,-1,0,-1,0,0)),(7,(0,-1,0,-1,0,1)),(41,(0,-1,0,0,0,0)),(69,(0,-1,0,0,0,1)),(10,(0,-1,0,1,0,0)),(7,(0,-1,0,1,0,1)),(3,(0,-1,1,-1,0,1)),(28,(0,-1,1,0,0,1)),(3,(0,-1,1,1,0,1)),(-1,(0,0,-1,-1,0,-1)),(13,(0,0,-1,-1,0,0)),(-5,(0,0,-1,0,0,-1)),(90,(0,0,-1,0,0,0)),(-1,(0,0,-1,1,0,-1)),(13,(0,0,-1,1,0,0)),(2,(0,0,0,-1,0,-1)),(124,(0,0,0,-1,0,0)),(2,(0,0,0,-1,0,1)),(10,(0,0,0,0,0,-1))]
def typedRow671 : LPoly := [(711,(0,0,0,0,0,0)),(10,(0,0,0,0,0,1)),(2,(0,0,0,1,0,-1)),(124,(0,0,0,1,0,0)),(2,(0,0,0,1,0,1)),(13,(0,0,1,-1,0,0)),(-1,(0,0,1,-1,0,1)),(90,(0,0,1,0,0,0)),(-5,(0,0,1,0,0,1)),(13,(0,0,1,1,0,0)),(-1,(0,0,1,1,0,1)),(3,(0,1,-1,-1,0,-1)),(28,(0,1,-1,0,0,-1)),(3,(0,1,-1,1,0,-1)),(7,(0,1,0,-1,0,-1)),(10,(0,1,0,-1,0,0)),(69,(0,1,0,0,0,-1)),(41,(0,1,0,0,0,0)),(7,(0,1,0,1,0,-1)),(10,(0,1,0,1,0,0))]
def typedRow672 : LPoly := [(3,(0,1,1,-1,0,0)),(21,(0,1,1,0,0,0)),(3,(0,1,1,1,0,0)),(1,(1,-1,-1,-1,-1,0)),(4,(1,-1,-1,0,-1,0)),(6,(1,-1,0,-1,-1,0)),(9,(1,-1,0,0,-1,0)),(1,(1,0,-1,-1,-1,-1)),(3,(1,0,-1,-1,-1,0)),(4,(1,0,-1,0,-1,-1)),(9,(1,0,-1,0,-1,0)),(-2,(1,0,0,-1,-1,-1)),(42,(1,0,0,-1,-1,0)),(-2,(1,0,0,0,-1,-1)),(63,(1,0,0,0,-1,0)),(3,(1,0,1,-1,-1,0)),(9,(1,0,1,0,-1,0)),(1,(1,1,-1,-1,-1,-1)),(7,(1,1,-1,0,-1,-1)),(10,(1,1,0,-1,-1,-1))]
def typedRow673 : LPoly := [(22,(1,1,0,0,-1,-1))]
def typedRow674 : LPoly := ((typedRow669++typedRow670)++(typedRow671++(typedRow672++typedRow673)))
def typedRow675 : LPoly := [(4,(-1,-1,0,0,1,1)),(4,(-1,-1,0,1,1,1)),(2,(-1,-1,1,0,1,1)),(2,(-1,-1,1,1,1,1)),(2,(-1,0,-1,0,1,0)),(2,(-1,0,-1,1,1,0)),(7,(-1,0,0,0,1,0)),(7,(-1,0,0,1,1,0)),(2,(-1,0,1,0,1,0)),(1,(-1,0,1,0,1,1)),(2,(-1,0,1,1,1,0)),(1,(-1,0,1,1,1,1)),(1,(-1,1,0,0,1,0)),(1,(-1,1,0,1,1,0)),(1,(-1,1,1,0,1,0)),(1,(-1,1,1,1,1,0)),(1,(0,-1,-1,-1,0,0)),(2,(0,-1,-1,0,0,0)),(1,(0,-1,-1,1,0,0)),(1,(0,-1,0,-1,0,0))]
def typedRow676 : LPoly := [(2,(0,-1,0,0,0,0)),(4,(0,-1,0,0,0,1)),(1,(0,-1,0,1,0,0)),(2,(0,-1,1,0,0,1)),(2,(0,0,-1,-1,0,0)),(6,(0,0,-1,0,0,0)),(2,(0,0,-1,1,0,0)),(9,(0,0,0,-1,0,0)),(34,(0,0,0,0,0,0)),(9,(0,0,0,1,0,0)),(2,(0,0,1,-1,0,0)),(6,(0,0,1,0,0,0)),(2,(0,0,1,1,0,0)),(2,(0,1,-1,0,0,-1)),(1,(0,1,0,-1,0,0)),(4,(0,1,0,0,0,-1)),(2,(0,1,0,0,0,0)),(1,(0,1,0,1,0,0)),(1,(0,1,1,-1,0,0)),(2,(0,1,1,0,0,0))]
def typedRow677 : LPoly := [(1,(0,1,1,1,0,0)),(1,(1,-1,-1,-1,-1,0)),(1,(1,-1,-1,0,-1,0)),(1,(1,-1,0,-1,-1,0)),(1,(1,-1,0,0,-1,0)),(1,(1,0,-1,-1,-1,-1)),(2,(1,0,-1,-1,-1,0)),(1,(1,0,-1,0,-1,-1)),(2,(1,0,-1,0,-1,0)),(7,(1,0,0,-1,-1,0)),(7,(1,0,0,0,-1,0)),(2,(1,0,1,-1,-1,0)),(2,(1,0,1,0,-1,0)),(2,(1,1,-1,-1,-1,-1)),(2,(1,1,-1,0,-1,-1)),(4,(1,1,0,-1,-1,-1)),(4,(1,1,0,0,-1,-1))]
def typedRow678 : LPoly := (typedRow675++(typedRow676++typedRow677))
def SixDet13S1_1_2_3_4_5_6_7_8_9_10Val : UPoly := [(0,typedRow648),(1,typedRow649),(2,typedRow650),(3,typedRow651),(4,typedRow652),(5,typedRow655),(6,typedRow659),(7,typedRow663),(8,typedRow668),(9,typedRow674),(10,typedRow678)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet13S1_1_2_3_4_5_6_7_8_9_10 : detFuel 10 SixDet13M [1, 2, 3, 4, 5, 6, 7, 8, 9, 10] 1 = SixDet13S1_1_2_3_4_5_6_7_8_9_10Val := by
  change addUP (mulEntry (Entry.diag 2) (detFuel 9 SixDet13M [2, 3, 4, 5, 6, 7, 8, 9, 10] 2)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 9 SixDet13M [1, 3, 4, 5, 6, 7, 8, 9, 10] 2))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 9 SixDet13M [1, 2, 4, 5, 6, 7, 8, 9, 10] 2)) ([]))) = SixDet13S1_1_2_3_4_5_6_7_8_9_10Val
  rw [SixDet13S2_2_3_4_5_6_7_8_9_10, SixDet13S2_1_3_4_5_6_7_8_9_10, SixDet13S2_1_2_4_5_6_7_8_9_10]
  all_goals decide +kernel

def typedRow679 : LPoly := [(1,(0,0,0,0,0,0))]
def typedRow680 : LPoly := [(27,(0,0,0,0,0,0))]
def typedRow681 : LPoly := [(312,(0,0,0,0,0,0))]
def typedRow682 : LPoly := [(1,(-1,0,0,0,1,0)),(1,(0,-1,0,0,0,0)),(1,(0,-1,0,0,0,1)),(1,(0,0,-1,0,0,0)),(1,(0,0,0,-1,0,0)),(2026,(0,0,0,0,0,0)),(1,(0,0,0,1,0,0)),(1,(0,0,1,0,0,0)),(1,(0,1,0,0,0,-1)),(1,(0,1,0,0,0,0)),(1,(1,0,0,0,-1,0))]
def typedRow683 : LPoly := [(16,(-1,0,0,0,1,0)),(16,(0,-1,0,0,0,0)),(17,(0,-1,0,0,0,1)),(18,(0,0,-1,0,0,0)),(19,(0,0,0,-1,0,0)),(8157,(0,0,0,0,0,0)),(19,(0,0,0,1,0,0)),(18,(0,0,1,0,0,0)),(17,(0,1,0,0,0,-1)),(16,(0,1,0,0,0,0)),(16,(1,0,0,0,-1,0))]
def typedRow684 : LPoly := [(1,(-1,-1,0,0,1,1)),(104,(-1,0,0,0,1,0)),(1,(-1,0,0,1,1,0)),(1,(-1,1,0,0,1,0)),(1,(0,-1,-1,0,0,0)),(104,(0,-1,0,0,0,0)),(117,(0,-1,0,0,0,1)),(1,(0,-1,1,0,0,1)),(130,(0,0,-1,0,0,0)),(145,(0,0,0,-1,0,0)),(1,(0,0,0,0,0,-1)),(21177,(0,0,0,0,0,0)),(1,(0,0,0,0,0,1)),(145,(0,0,0,1,0,0)),(130,(0,0,1,0,0,0)),(1,(0,1,-1,0,0,-1)),(117,(0,1,0,0,0,-1)),(104,(0,1,0,0,0,0)),(1,(0,1,1,0,0,0)),(1,(1,-1,0,0,-1,0))]
def typedRow685 : LPoly := [(1,(1,0,0,-1,-1,0)),(104,(1,0,0,0,-1,0)),(1,(1,1,0,0,-1,-1))]
def typedRow686 : LPoly := (typedRow684++typedRow685)
def typedRow687 : LPoly := [(11,(-1,-1,0,0,1,1)),(1,(-1,0,-1,0,1,0)),(356,(-1,0,0,0,1,0)),(-1,(-1,0,0,0,1,1)),(13,(-1,0,0,1,1,0)),(1,(-1,0,1,0,1,0)),(10,(-1,1,0,0,1,0)),(12,(0,-1,-1,0,0,0)),(1,(0,-1,0,-1,0,0)),(1,(0,-1,0,-1,0,1)),(354,(0,-1,0,0,0,0)),(421,(0,-1,0,0,0,1)),(1,(0,-1,0,1,0,0)),(1,(0,-1,0,1,0,1)),(13,(0,-1,1,0,0,1)),(1,(0,0,-1,-1,0,0)),(-1,(0,0,-1,0,0,-1)),(487,(0,0,-1,0,0,0)),(1,(0,0,-1,1,0,0)),(574,(0,0,0,-1,0,0))]
def typedRow688 : LPoly := [(11,(0,0,0,0,0,-1)),(35692,(0,0,0,0,0,0)),(11,(0,0,0,0,0,1)),(574,(0,0,0,1,0,0)),(1,(0,0,1,-1,0,0)),(487,(0,0,1,0,0,0)),(-1,(0,0,1,0,0,1)),(1,(0,0,1,1,0,0)),(13,(0,1,-1,0,0,-1)),(1,(0,1,0,-1,0,-1)),(1,(0,1,0,-1,0,0)),(421,(0,1,0,0,0,-1)),(354,(0,1,0,0,0,0)),(1,(0,1,0,1,0,-1)),(1,(0,1,0,1,0,0)),(12,(0,1,1,0,0,0)),(10,(1,-1,0,0,-1,0)),(1,(1,0,-1,0,-1,0)),(13,(1,0,0,-1,-1,0)),(-1,(1,0,0,0,-1,-1))]
def typedRow689 : LPoly := [(356,(1,0,0,0,-1,0)),(1,(1,0,1,0,-1,0)),(11,(1,1,0,0,-1,-1))]
def typedRow690 : LPoly := (typedRow687++(typedRow688++typedRow689))
def typedRow691 : LPoly := [(47,(-1,-1,0,0,1,1)),(1,(-1,-1,0,1,1,1)),(1,(-1,-1,1,0,1,1)),(8,(-1,0,-1,0,1,0)),(693,(-1,0,0,0,1,0)),(-7,(-1,0,0,0,1,1)),(64,(-1,0,0,1,1,0)),(8,(-1,0,1,0,1,0)),(1,(-1,0,1,0,1,1)),(38,(-1,1,0,0,1,0)),(1,(-1,1,0,1,1,0)),(1,(-1,1,1,0,1,0)),(54,(0,-1,-1,0,0,0)),(9,(0,-1,0,-1,0,0)),(9,(0,-1,0,-1,0,1)),(676,(0,-1,0,0,0,0)),(851,(0,-1,0,0,0,1)),(9,(0,-1,0,1,0,0)),(9,(0,-1,0,1,0,1)),(63,(0,-1,1,0,0,1))]
def typedRow692 : LPoly := [(10,(0,0,-1,-1,0,0)),(-9,(0,0,-1,0,0,-1)),(1018,(0,0,-1,0,0,0)),(10,(0,0,-1,1,0,0)),(1266,(0,0,0,-1,0,0)),(45,(0,0,0,0,0,-1)),(38296,(0,0,0,0,0,0)),(45,(0,0,0,0,0,1)),(1266,(0,0,0,1,0,0)),(10,(0,0,1,-1,0,0)),(1018,(0,0,1,0,0,0)),(-9,(0,0,1,0,0,1)),(10,(0,0,1,1,0,0)),(63,(0,1,-1,0,0,-1)),(9,(0,1,0,-1,0,-1)),(9,(0,1,0,-1,0,0)),(851,(0,1,0,0,0,-1)),(676,(0,1,0,0,0,0)),(9,(0,1,0,1,0,-1)),(9,(0,1,0,1,0,0))]
def typedRow693 : LPoly := [(54,(0,1,1,0,0,0)),(1,(1,-1,-1,0,-1,0)),(1,(1,-1,0,-1,-1,0)),(38,(1,-1,0,0,-1,0)),(1,(1,0,-1,0,-1,-1)),(8,(1,0,-1,0,-1,0)),(64,(1,0,0,-1,-1,0)),(-7,(1,0,0,0,-1,-1)),(693,(1,0,0,0,-1,0)),(8,(1,0,1,0,-1,0)),(1,(1,1,-1,0,-1,-1)),(1,(1,1,0,-1,-1,-1)),(47,(1,1,0,0,-1,-1))]
def typedRow694 : LPoly := (typedRow691++(typedRow692++typedRow693))
def typedRow695 : LPoly := [(98,(-1,-1,0,0,1,1)),(8,(-1,-1,0,1,1,1)),(7,(-1,-1,1,0,1,1)),(24,(-1,0,-1,0,1,0)),(1,(-1,0,-1,1,1,0)),(770,(-1,0,0,0,1,0)),(-17,(-1,0,0,0,1,1)),(151,(-1,0,0,1,1,0)),(-1,(-1,0,0,1,1,1)),(24,(-1,0,1,0,1,0)),(6,(-1,0,1,0,1,1)),(1,(-1,0,1,1,1,0)),(68,(-1,1,0,0,1,0)),(7,(-1,1,0,1,1,0)),(6,(-1,1,1,0,1,0)),(1,(0,-1,-1,-1,0,0)),(114,(0,-1,-1,0,0,0)),(1,(0,-1,-1,1,0,0)),(29,(0,-1,0,-1,0,0)),(28,(0,-1,0,-1,0,1))]
def typedRow696 : LPoly := [(716,(0,-1,0,0,0,0)),(961,(0,-1,0,0,0,1)),(29,(0,-1,0,1,0,0)),(28,(0,-1,0,1,0,1)),(1,(0,-1,1,-1,0,1)),(142,(0,-1,1,0,0,1)),(1,(0,-1,1,1,0,1)),(35,(0,0,-1,-1,0,0)),(-27,(0,0,-1,0,0,-1)),(1183,(0,0,-1,0,0,0)),(35,(0,0,-1,1,0,0)),(1,(0,0,0,-1,0,-1)),(1546,(0,0,0,-1,0,0)),(1,(0,0,0,-1,0,1)),(85,(0,0,0,0,0,-1)),(24891,(0,0,0,0,0,0)),(85,(0,0,0,0,0,1)),(1,(0,0,0,1,0,-1)),(1546,(0,0,0,1,0,0)),(1,(0,0,0,1,0,1))]
def typedRow697 : LPoly := [(35,(0,0,1,-1,0,0)),(1183,(0,0,1,0,0,0)),(-27,(0,0,1,0,0,1)),(35,(0,0,1,1,0,0)),(1,(0,1,-1,-1,0,-1)),(142,(0,1,-1,0,0,-1)),(1,(0,1,-1,1,0,-1)),(28,(0,1,0,-1,0,-1)),(29,(0,1,0,-1,0,0)),(961,(0,1,0,0,0,-1)),(716,(0,1,0,0,0,0)),(28,(0,1,0,1,0,-1)),(29,(0,1,0,1,0,0)),(1,(0,1,1,-1,0,0)),(114,(0,1,1,0,0,0)),(1,(0,1,1,1,0,0)),(6,(1,-1,-1,0,-1,0)),(7,(1,-1,0,-1,-1,0)),(68,(1,-1,0,0,-1,0)),(1,(1,0,-1,-1,-1,0))]
def typedRow698 : LPoly := [(6,(1,0,-1,0,-1,-1)),(24,(1,0,-1,0,-1,0)),(-1,(1,0,0,-1,-1,-1)),(151,(1,0,0,-1,-1,0)),(-17,(1,0,0,0,-1,-1)),(770,(1,0,0,0,-1,0)),(1,(1,0,1,-1,-1,0)),(24,(1,0,1,0,-1,0)),(7,(1,1,-1,0,-1,-1)),(8,(1,1,0,-1,-1,-1)),(98,(1,1,0,0,-1,-1))]
def typedRow699 : LPoly := ((typedRow695++typedRow696)++(typedRow697++typedRow698))
def typedRow700 : LPoly := [(102,(-1,-1,0,0,1,1)),(22,(-1,-1,0,1,1,1)),(17,(-1,-1,1,0,1,1)),(1,(-1,-1,1,1,1,1)),(33,(-1,0,-1,0,1,0)),(5,(-1,0,-1,1,1,0)),(463,(-1,0,0,0,1,0)),(-16,(-1,0,0,0,1,1)),(176,(-1,0,0,1,1,0)),(-4,(-1,0,0,1,1,1)),(33,(-1,0,1,0,1,0)),(12,(-1,0,1,0,1,1)),(5,(-1,0,1,1,1,0)),(1,(-1,0,1,1,1,1)),(57,(-1,1,0,0,1,0)),(16,(-1,1,0,1,1,0)),(12,(-1,1,1,0,1,0)),(1,(-1,1,1,1,1,0)),(5,(0,-1,-1,-1,0,0)),(113,(0,-1,-1,0,0,0))]
def typedRow701 : LPoly := [(5,(0,-1,-1,1,0,0)),(40,(0,-1,0,-1,0,0)),(35,(0,-1,0,-1,0,1)),(385,(0,-1,0,0,0,0)),(563,(0,-1,0,0,0,1)),(40,(0,-1,0,1,0,0)),(35,(0,-1,0,1,0,1)),(5,(0,-1,1,-1,0,1)),(148,(0,-1,1,0,0,1)),(5,(0,-1,1,1,0,1)),(-1,(0,0,-1,-1,0,-1)),(51,(0,0,-1,-1,0,0)),(-31,(0,0,-1,0,0,-1)),(712,(0,0,-1,0,0,0)),(-1,(0,0,-1,1,0,-1)),(51,(0,0,-1,1,0,0)),(4,(0,0,0,-1,0,-1)),(968,(0,0,0,-1,0,0)),(4,(0,0,0,-1,0,1)),(72,(0,0,0,0,0,-1))]
def typedRow702 : LPoly := [(8909,(0,0,0,0,0,0)),(72,(0,0,0,0,0,1)),(4,(0,0,0,1,0,-1)),(968,(0,0,0,1,0,0)),(4,(0,0,0,1,0,1)),(51,(0,0,1,-1,0,0)),(-1,(0,0,1,-1,0,1)),(712,(0,0,1,0,0,0)),(-31,(0,0,1,0,0,1)),(51,(0,0,1,1,0,0)),(-1,(0,0,1,1,0,1)),(5,(0,1,-1,-1,0,-1)),(148,(0,1,-1,0,0,-1)),(5,(0,1,-1,1,0,-1)),(35,(0,1,0,-1,0,-1)),(40,(0,1,0,-1,0,0)),(563,(0,1,0,0,0,-1)),(385,(0,1,0,0,0,0)),(35,(0,1,0,1,0,-1)),(40,(0,1,0,1,0,0))]
def typedRow703 : LPoly := [(5,(0,1,1,-1,0,0)),(113,(0,1,1,0,0,0)),(5,(0,1,1,1,0,0)),(1,(1,-1,-1,-1,-1,0)),(12,(1,-1,-1,0,-1,0)),(16,(1,-1,0,-1,-1,0)),(57,(1,-1,0,0,-1,0)),(1,(1,0,-1,-1,-1,-1)),(5,(1,0,-1,-1,-1,0)),(12,(1,0,-1,0,-1,-1)),(33,(1,0,-1,0,-1,0)),(-4,(1,0,0,-1,-1,-1)),(176,(1,0,0,-1,-1,0)),(-16,(1,0,0,0,-1,-1)),(463,(1,0,0,0,-1,0)),(5,(1,0,1,-1,-1,0)),(33,(1,0,1,0,-1,0)),(1,(1,1,-1,-1,-1,-1)),(17,(1,1,-1,0,-1,-1)),(22,(1,1,0,-1,-1,-1))]
def typedRow704 : LPoly := [(102,(1,1,0,0,-1,-1))]
def typedRow705 : LPoly := ((typedRow700++typedRow701)++(typedRow702++(typedRow703++typedRow704)))
def typedRow706 : LPoly := [(48,(-1,-1,0,0,1,1)),(24,(-1,-1,0,1,1,1)),(16,(-1,-1,1,0,1,1)),(4,(-1,-1,1,1,1,1)),(20,(-1,0,-1,0,1,0)),(8,(-1,0,-1,1,1,0)),(133,(-1,0,0,0,1,0)),(-4,(-1,0,0,0,1,1)),(91,(-1,0,0,1,1,0)),(-4,(-1,0,0,1,1,1)),(20,(-1,0,1,0,1,0)),(9,(-1,0,1,0,1,1)),(8,(-1,0,1,1,1,0)),(3,(-1,0,1,1,1,1)),(19,(-1,1,0,0,1,0)),(13,(-1,1,0,1,1,0)),(9,(-1,1,1,0,1,0)),(3,(-1,1,1,1,1,0)),(7,(0,-1,-1,-1,0,0)),(44,(0,-1,-1,0,0,0))]
def typedRow707 : LPoly := [(7,(0,-1,-1,1,0,0)),(21,(0,-1,0,-1,0,0)),(14,(0,-1,0,-1,0,1)),(84,(0,-1,0,0,0,0)),(142,(0,-1,0,0,0,1)),(21,(0,-1,0,1,0,0)),(14,(0,-1,0,1,0,1)),(6,(0,-1,1,-1,0,1)),(58,(0,-1,1,0,0,1)),(6,(0,-1,1,1,0,1)),(-2,(0,0,-1,-1,0,-1)),(28,(0,0,-1,-1,0,0)),(-10,(0,0,-1,0,0,-1)),(186,(0,0,-1,0,0,0)),(-2,(0,0,-1,1,0,-1)),(28,(0,0,-1,1,0,0)),(4,(0,0,0,-1,0,-1)),(257,(0,0,0,-1,0,0)),(4,(0,0,0,-1,0,1)),(20,(0,0,0,0,0,-1))]
def typedRow708 : LPoly := [(1456,(0,0,0,0,0,0)),(20,(0,0,0,0,0,1)),(4,(0,0,0,1,0,-1)),(257,(0,0,0,1,0,0)),(4,(0,0,0,1,0,1)),(28,(0,0,1,-1,0,0)),(-2,(0,0,1,-1,0,1)),(186,(0,0,1,0,0,0)),(-10,(0,0,1,0,0,1)),(28,(0,0,1,1,0,0)),(-2,(0,0,1,1,0,1)),(6,(0,1,-1,-1,0,-1)),(58,(0,1,-1,0,0,-1)),(6,(0,1,-1,1,0,-1)),(14,(0,1,0,-1,0,-1)),(21,(0,1,0,-1,0,0)),(142,(0,1,0,0,0,-1)),(84,(0,1,0,0,0,0)),(14,(0,1,0,1,0,-1)),(21,(0,1,0,1,0,0))]
def typedRow709 : LPoly := [(7,(0,1,1,-1,0,0)),(44,(0,1,1,0,0,0)),(7,(0,1,1,1,0,0)),(3,(1,-1,-1,-1,-1,0)),(9,(1,-1,-1,0,-1,0)),(13,(1,-1,0,-1,-1,0)),(19,(1,-1,0,0,-1,0)),(3,(1,0,-1,-1,-1,-1)),(8,(1,0,-1,-1,-1,0)),(9,(1,0,-1,0,-1,-1)),(20,(1,0,-1,0,-1,0)),(-4,(1,0,0,-1,-1,-1)),(91,(1,0,0,-1,-1,0)),(-4,(1,0,0,0,-1,-1)),(133,(1,0,0,0,-1,0)),(8,(1,0,1,-1,-1,0)),(20,(1,0,1,0,-1,0)),(4,(1,1,-1,-1,-1,-1)),(16,(1,1,-1,0,-1,-1)),(24,(1,1,0,-1,-1,-1))]
def typedRow710 : LPoly := [(48,(1,1,0,0,-1,-1))]
def typedRow711 : LPoly := ((typedRow706++typedRow707)++(typedRow708++(typedRow709++typedRow710)))
def typedRow712 : LPoly := [(8,(-1,-1,0,0,1,1)),(8,(-1,-1,0,1,1,1)),(4,(-1,-1,1,0,1,1)),(4,(-1,-1,1,1,1,1)),(4,(-1,0,-1,0,1,0)),(4,(-1,0,-1,1,1,0)),(14,(-1,0,0,0,1,0)),(14,(-1,0,0,1,1,0)),(4,(-1,0,1,0,1,0)),(2,(-1,0,1,0,1,1)),(4,(-1,0,1,1,1,0)),(2,(-1,0,1,1,1,1)),(2,(-1,1,0,0,1,0)),(2,(-1,1,0,1,1,0)),(2,(-1,1,1,0,1,0)),(2,(-1,1,1,1,1,0)),(2,(0,-1,-1,-1,0,0)),(4,(0,-1,-1,0,0,0)),(2,(0,-1,-1,1,0,0)),(2,(0,-1,0,-1,0,0))]
def typedRow713 : LPoly := [(4,(0,-1,0,0,0,0)),(8,(0,-1,0,0,0,1)),(2,(0,-1,0,1,0,0)),(4,(0,-1,1,0,0,1)),(4,(0,0,-1,-1,0,0)),(12,(0,0,-1,0,0,0)),(4,(0,0,-1,1,0,0)),(18,(0,0,0,-1,0,0)),(68,(0,0,0,0,0,0)),(18,(0,0,0,1,0,0)),(4,(0,0,1,-1,0,0)),(12,(0,0,1,0,0,0)),(4,(0,0,1,1,0,0)),(4,(0,1,-1,0,0,-1)),(2,(0,1,0,-1,0,0)),(8,(0,1,0,0,0,-1)),(4,(0,1,0,0,0,0)),(2,(0,1,0,1,0,0)),(2,(0,1,1,-1,0,0)),(4,(0,1,1,0,0,0))]
def typedRow714 : LPoly := [(2,(0,1,1,1,0,0)),(2,(1,-1,-1,-1,-1,0)),(2,(1,-1,-1,0,-1,0)),(2,(1,-1,0,-1,-1,0)),(2,(1,-1,0,0,-1,0)),(2,(1,0,-1,-1,-1,-1)),(4,(1,0,-1,-1,-1,0)),(2,(1,0,-1,0,-1,-1)),(4,(1,0,-1,0,-1,0)),(14,(1,0,0,-1,-1,0)),(14,(1,0,0,0,-1,0)),(4,(1,0,1,-1,-1,0)),(4,(1,0,1,0,-1,0)),(4,(1,1,-1,-1,-1,-1)),(4,(1,1,-1,0,-1,-1)),(8,(1,1,0,-1,-1,-1)),(8,(1,1,0,0,-1,-1))]
def typedRow715 : LPoly := (typedRow712++(typedRow713++typedRow714))
def SixDet13RootTerm0Val : UPoly := [(0,typedRow679),(1,typedRow680),(2,typedRow681),(3,typedRow682),(4,typedRow683),(5,typedRow686),(6,typedRow690),(7,typedRow694),(8,typedRow699),(9,typedRow705),(10,typedRow711),(11,typedRow715)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet13RootTerm0Eq : mulEntry (Entry.diag 2) SixDet13S1_1_2_3_4_5_6_7_8_9_10Val = SixDet13RootTerm0Val := by decide +kernel

def typedRow716 : LPoly := [(-1,(0,0,0,0,0,0))]
def typedRow717 : LPoly := [(-22,(0,0,0,0,0,0))]
def typedRow718 : LPoly := [(-1,(-1,0,0,0,0,0)),(-1,(0,0,0,-1,0,0)),(-198,(0,0,0,0,0,0))]
def typedRow719 : LPoly := [(1,(-1,0,0,-1,0,0)),(-16,(-1,0,0,0,0,0)),(-1,(-1,0,0,0,1,0)),(-1,(0,-1,0,0,0,0)),(-1,(0,-1,0,0,0,1)),(-1,(0,0,-1,0,0,0)),(-17,(0,0,0,-1,0,0)),(-945,(0,0,0,0,0,0)),(-1,(0,0,1,0,0,0)),(-1,(0,1,0,0,0,-1)),(-1,(0,1,0,0,0,0)),(-1,(1,0,0,0,-1,0))]
def typedRow720 : LPoly := [(-1,(-1,-1,0,0,0,0)),(13,(-1,0,0,-1,0,0)),(-99,(-1,0,0,0,0,0)),(-12,(-1,0,0,0,1,0)),(-11,(0,-1,0,0,0,0)),(-12,(0,-1,0,0,0,1)),(-13,(0,0,-1,0,0,0)),(-1,(0,0,0,-1,-1,0)),(-111,(0,0,0,-1,0,0)),(-1,(0,0,0,0,-1,0)),(-2592,(0,0,0,0,0,0)),(-13,(0,0,1,0,0,0)),(-12,(0,1,0,0,0,-1)),(-11,(0,1,0,0,0,0)),(-1,(1,0,0,-1,-1,0)),(-12,(1,0,0,0,-1,0))]
def typedRow721 : LPoly := [(1,(-1,-1,0,-1,0,0)),(-10,(-1,-1,0,0,0,0)),(-1,(-1,-1,0,0,0,1)),(-1,(-1,-1,0,0,1,1)),(-1,(-1,0,-1,0,0,0)),(60,(-1,0,0,-1,0,0)),(-301,(-1,0,0,0,0,0)),(-53,(-1,0,0,0,1,0)),(-1,(-1,0,1,0,0,0)),(-1,(-1,1,0,0,0,-1)),(-1,(-1,1,0,0,1,0)),(-1,(0,-1,-1,0,0,0)),(1,(0,-1,0,-1,-1,0)),(-1,(0,-1,0,-1,0,0)),(-1,(0,-1,0,-1,0,1)),(1,(0,-1,0,0,-1,0)),(-44,(0,-1,0,0,0,0)),(-53,(0,-1,0,0,0,1)),(-1,(0,-1,1,0,0,1)),(-1,(0,0,-1,-1,0,0))]
def typedRow722 : LPoly := [(-61,(0,0,-1,0,0,0)),(-10,(0,0,0,-1,-1,0)),(-352,(0,0,0,-1,0,0)),(-10,(0,0,0,0,-1,0)),(-1,(0,0,0,0,0,-1)),(-4143,(0,0,0,0,0,0)),(-1,(0,0,0,0,0,1)),(-1,(0,0,1,-1,0,0)),(-61,(0,0,1,0,0,0)),(-1,(0,1,-1,0,0,-1)),(-1,(0,1,0,-1,0,-1)),(-1,(0,1,0,-1,0,0)),(-53,(0,1,0,0,0,-1)),(-44,(0,1,0,0,0,0)),(-1,(0,1,1,0,0,0)),(-1,(1,-1,0,0,-1,0)),(-11,(1,0,0,-1,-1,0)),(-53,(1,0,0,0,-1,0)),(-1,(1,1,0,0,-1,-1))]
def typedRow723 : LPoly := (typedRow721++typedRow722)
def typedRow724 : LPoly := [(-1,(-1,-1,-1,0,0,0)),(7,(-1,-1,0,-1,0,0)),(1,(-1,-1,0,-1,0,1)),(-36,(-1,-1,0,0,0,0)),(-7,(-1,-1,0,0,0,1)),(-7,(-1,-1,0,0,1,1)),(1,(-1,0,-1,-1,0,0)),(-7,(-1,0,-1,0,0,0)),(-1,(-1,0,-1,0,1,0)),(119,(-1,0,0,-1,0,0)),(-1,(-1,0,0,0,0,-1)),(-471,(-1,0,0,0,0,0)),(-109,(-1,0,0,0,1,0)),(1,(-1,0,0,0,1,1)),(1,(-1,0,1,-1,0,0)),(-7,(-1,0,1,0,0,0)),(-1,(-1,0,1,0,1,0)),(1,(-1,1,0,-1,0,-1)),(-7,(-1,1,0,0,0,-1)),(-6,(-1,1,0,0,1,0))]
def typedRow725 : LPoly := [(-7,(0,-1,-1,0,0,0)),(7,(0,-1,0,-1,-1,0)),(-7,(0,-1,0,-1,0,0)),(-7,(0,-1,0,-1,0,1)),(6,(0,-1,0,0,-1,0)),(-78,(0,-1,0,0,0,0)),(-106,(0,-1,0,0,0,1)),(-8,(0,-1,1,0,0,1)),(-8,(0,0,-1,-1,0,0)),(1,(0,0,-1,0,0,-1)),(-127,(0,0,-1,0,0,0)),(-1,(0,0,0,-1,-1,-1)),(-34,(0,0,0,-1,-1,0)),(-562,(0,0,0,-1,0,0)),(-1,(0,0,0,0,-1,-1)),(-34,(0,0,0,0,-1,0)),(-6,(0,0,0,0,0,-1)),(-3747,(0,0,0,0,0,0)),(-6,(0,0,0,0,0,1)),(-8,(0,0,1,-1,0,0))]
def typedRow726 : LPoly := [(-127,(0,0,1,0,0,0)),(1,(0,0,1,0,0,1)),(-8,(0,1,-1,0,0,-1)),(-1,(0,1,0,-1,-1,-1)),(-7,(0,1,0,-1,0,-1)),(-7,(0,1,0,-1,0,0)),(-1,(0,1,0,0,-1,-1)),(-106,(0,1,0,0,0,-1)),(-78,(0,1,0,0,0,0)),(-7,(0,1,1,0,0,0)),(-1,(1,-1,0,-1,-1,0)),(-6,(1,-1,0,0,-1,0)),(-1,(1,0,-1,0,-1,0)),(-42,(1,0,0,-1,-1,0)),(1,(1,0,0,0,-1,-1)),(-109,(1,0,0,0,-1,0)),(-1,(1,0,1,0,-1,0)),(-1,(1,1,0,-1,-1,-1)),(-7,(1,1,0,0,-1,-1))]
def typedRow727 : LPoly := (typedRow724++(typedRow725++typedRow726))
def typedRow728 : LPoly := [(1,(-1,-1,-1,-1,0,0)),(-6,(-1,-1,-1,0,0,0)),(15,(-1,-1,0,-1,0,0)),(4,(-1,-1,0,-1,0,1)),(-56,(-1,-1,0,0,0,0)),(-16,(-1,-1,0,0,0,1)),(-16,(-1,-1,0,0,1,1)),(-1,(-1,-1,1,0,0,1)),(-1,(-1,-1,1,0,1,1)),(4,(-1,0,-1,-1,0,0)),(1,(-1,0,-1,0,0,-1)),(-14,(-1,0,-1,0,0,0)),(-4,(-1,0,-1,0,1,0)),(1,(-1,0,0,-1,0,-1)),(96,(-1,0,0,-1,0,0)),(-5,(-1,0,0,0,0,-1)),(-362,(-1,0,0,0,0,0)),(-109,(-1,0,0,0,1,0)),(3,(-1,0,0,0,1,1)),(4,(-1,0,1,-1,0,0))]
def typedRow729 : LPoly := [(-14,(-1,0,1,0,0,0)),(-4,(-1,0,1,0,1,0)),(-1,(-1,0,1,0,1,1)),(-1,(-1,1,-1,0,0,-1)),(4,(-1,1,0,-1,0,-1)),(-16,(-1,1,0,0,0,-1)),(-11,(-1,1,0,0,1,0)),(-1,(-1,1,1,0,1,0)),(1,(0,-1,-1,-1,-1,0)),(-1,(0,-1,-1,-1,0,0)),(1,(0,-1,-1,0,-1,0)),(-14,(0,-1,-1,0,0,0)),(16,(0,-1,0,-1,-1,0)),(-15,(0,-1,0,-1,0,0)),(-14,(0,-1,0,-1,0,1)),(11,(0,-1,0,0,-1,0)),(-60,(0,-1,0,0,0,0)),(-96,(0,-1,0,0,0,1)),(-1,(0,-1,1,-1,0,1)),(-19,(0,-1,1,0,0,1))]
def typedRow730 : LPoly := [(1,(0,0,-1,-1,-1,-1)),(-1,(0,0,-1,-1,-1,0)),(-19,(0,0,-1,-1,0,0)),(1,(0,0,-1,0,-1,-1)),(-1,(0,0,-1,0,-1,0)),(4,(0,0,-1,0,0,-1)),(-117,(0,0,-1,0,0,0)),(-5,(0,0,0,-1,-1,-1)),(-48,(0,0,0,-1,-1,0)),(-1,(0,0,0,-1,0,-1)),(-422,(0,0,0,-1,0,0)),(-1,(0,0,0,-1,0,1)),(-4,(0,0,0,0,-1,-1)),(-48,(0,0,0,0,-1,0)),(-10,(0,0,0,0,0,-1)),(-1780,(0,0,0,0,0,0)),(-10,(0,0,0,0,0,1)),(-1,(0,0,1,-1,-1,0)),(-19,(0,0,1,-1,0,0)),(-1,(0,0,1,0,-1,0))]
def typedRow731 : LPoly := [(-117,(0,0,1,0,0,0)),(4,(0,0,1,0,0,1)),(-1,(0,1,-1,-1,0,-1)),(-19,(0,1,-1,0,0,-1)),(-5,(0,1,0,-1,-1,-1)),(-14,(0,1,0,-1,0,-1)),(-15,(0,1,0,-1,0,0)),(-5,(0,1,0,0,-1,-1)),(-96,(0,1,0,0,0,-1)),(-60,(0,1,0,0,0,0)),(-1,(0,1,1,-1,0,0)),(-14,(0,1,1,0,0,0)),(-1,(1,-1,-1,0,-1,0)),(-5,(1,-1,0,-1,-1,0)),(-11,(1,-1,0,0,-1,0)),(-1,(1,0,-1,-1,-1,0)),(-1,(1,0,-1,0,-1,-1)),(-4,(1,0,-1,0,-1,0)),(1,(1,0,0,-1,-1,-1)),(-67,(1,0,0,-1,-1,0))]
def typedRow732 : LPoly := [(3,(1,0,0,0,-1,-1)),(-109,(1,0,0,0,-1,0)),(-1,(1,0,1,-1,-1,0)),(-4,(1,0,1,0,-1,0)),(-1,(1,1,-1,0,-1,-1)),(-6,(1,1,0,-1,-1,-1)),(-16,(1,1,0,0,-1,-1))]
def typedRow733 : LPoly := ((typedRow728++typedRow729)++(typedRow730++(typedRow731++typedRow732)))
def typedRow734 : LPoly := [(3,(-1,-1,-1,-1,0,0)),(-10,(-1,-1,-1,0,0,0)),(10,(-1,-1,0,-1,0,0)),(3,(-1,-1,0,-1,0,1)),(-35,(-1,-1,0,0,0,0)),(-13,(-1,-1,0,0,0,1)),(-14,(-1,-1,0,0,1,1)),(1,(-1,-1,1,-1,0,1)),(-3,(-1,-1,1,0,0,1)),(-3,(-1,-1,1,0,1,1)),(-1,(-1,0,-1,-1,0,-1)),(2,(-1,0,-1,-1,0,0)),(3,(-1,0,-1,0,0,-1)),(-8,(-1,0,-1,0,0,0)),(-5,(-1,0,-1,0,1,0)),(2,(-1,0,0,-1,0,-1)),(25,(-1,0,0,-1,0,0)),(-7,(-1,0,0,0,0,-1)),(-119,(-1,0,0,0,0,0)),(-49,(-1,0,0,0,1,0))]
def typedRow735 : LPoly := [(2,(-1,0,0,0,1,1)),(2,(-1,0,1,-1,0,0)),(-8,(-1,0,1,0,0,0)),(-5,(-1,0,1,0,1,0)),(-2,(-1,0,1,0,1,1)),(1,(-1,1,-1,-1,0,-1)),(-3,(-1,1,-1,0,0,-1)),(3,(-1,1,0,-1,0,-1)),(-13,(-1,1,0,0,0,-1)),(-7,(-1,1,0,0,1,0)),(-2,(-1,1,1,0,1,0)),(3,(0,-1,-1,-1,-1,0)),(-3,(0,-1,-1,-1,0,0)),(2,(0,-1,-1,0,-1,0)),(-8,(0,-1,-1,0,0,0)),(13,(0,-1,0,-1,-1,0)),(-10,(0,-1,0,-1,0,0)),(-7,(0,-1,0,-1,0,1)),(7,(0,-1,0,0,-1,0)),(-17,(0,-1,0,0,0,0))]
def typedRow736 : LPoly := [(-36,(0,-1,0,0,0,1)),(-3,(0,-1,1,-1,0,1)),(-13,(0,-1,1,0,0,1)),(4,(0,0,-1,-1,-1,-1)),(-2,(0,0,-1,-1,-1,0)),(1,(0,0,-1,-1,0,-1)),(-13,(0,0,-1,-1,0,0)),(3,(0,0,-1,0,-1,-1)),(-2,(0,0,-1,0,-1,0)),(2,(0,0,-1,0,0,-1)),(-43,(0,0,-1,0,0,0)),(-7,(0,0,0,-1,-1,-1)),(-28,(0,0,0,-1,-1,0)),(-2,(0,0,0,-1,0,-1)),(-124,(0,0,0,-1,0,0)),(-2,(0,0,0,-1,0,1)),(-5,(0,0,0,0,-1,-1)),(-28,(0,0,0,0,-1,0)),(-4,(0,0,0,0,0,-1)),(-379,(0,0,0,0,0,0))]
def typedRow737 : LPoly := [(-4,(0,0,0,0,0,1)),(-2,(0,0,1,-1,-1,0)),(-13,(0,0,1,-1,0,0)),(1,(0,0,1,-1,0,1)),(-2,(0,0,1,0,-1,0)),(-43,(0,0,1,0,0,0)),(2,(0,0,1,0,0,1)),(-1,(0,1,-1,-1,-1,-1)),(-3,(0,1,-1,-1,0,-1)),(-1,(0,1,-1,0,-1,-1)),(-13,(0,1,-1,0,0,-1)),(-7,(0,1,0,-1,-1,-1)),(-7,(0,1,0,-1,0,-1)),(-10,(0,1,0,-1,0,0)),(-7,(0,1,0,0,-1,-1)),(-36,(0,1,0,0,0,-1)),(-17,(0,1,0,0,0,0)),(-3,(0,1,1,-1,0,0)),(-8,(0,1,1,0,0,0)),(-1,(1,-1,-1,-1,-1,0))]
def typedRow738 : LPoly := [(-2,(1,-1,-1,0,-1,0)),(-6,(1,-1,0,-1,-1,0)),(-7,(1,-1,0,0,-1,0)),(-1,(1,0,-1,-1,-1,-1)),(-3,(1,0,-1,-1,-1,0)),(-2,(1,0,-1,0,-1,-1)),(-5,(1,0,-1,0,-1,0)),(2,(1,0,0,-1,-1,-1)),(-42,(1,0,0,-1,-1,0)),(2,(1,0,0,0,-1,-1)),(-49,(1,0,0,0,-1,0)),(-3,(1,0,1,-1,-1,0)),(-5,(1,0,1,0,-1,0)),(-1,(1,1,-1,-1,-1,-1)),(-3,(1,1,-1,0,-1,-1)),(-10,(1,1,0,-1,-1,-1)),(-14,(1,1,0,0,-1,-1))]
def typedRow739 : LPoly := ((typedRow734++typedRow735)++(typedRow736++(typedRow737++typedRow738)))
def typedRow740 : LPoly := [(1,(-1,-1,-1,-1,0,0)),(-4,(-1,-1,-1,0,0,0)),(1,(-1,-1,0,-1,0,0)),(-6,(-1,-1,0,0,0,0)),(-3,(-1,-1,0,0,0,1)),(-4,(-1,-1,0,0,1,1)),(-1,(-1,-1,1,0,0,1)),(-2,(-1,-1,1,0,1,1)),(1,(-1,0,-1,0,0,-1)),(-1,(-1,0,-1,0,0,0)),(-2,(-1,0,-1,0,1,0)),(1,(-1,0,0,-1,0,0)),(-2,(-1,0,0,0,0,-1)),(-12,(-1,0,0,0,0,0)),(-7,(-1,0,0,0,1,0)),(-1,(-1,0,1,0,0,0)),(-2,(-1,0,1,0,1,0)),(-1,(-1,0,1,0,1,1)),(-1,(-1,1,-1,0,0,-1)),(-3,(-1,1,0,0,0,-1))]
def typedRow741 : LPoly := [(-1,(-1,1,0,0,1,0)),(-1,(-1,1,1,0,1,0)),(2,(0,-1,-1,-1,-1,0)),(-1,(0,-1,-1,-1,0,0)),(1,(0,-1,-1,0,-1,0)),(-1,(0,-1,-1,0,0,0)),(2,(0,-1,0,-1,-1,0)),(-1,(0,-1,0,-1,0,0)),(1,(0,-1,0,0,-1,0)),(-1,(0,-1,0,0,0,0)),(-4,(0,-1,0,0,0,1)),(-2,(0,-1,1,0,0,1)),(3,(0,0,-1,-1,-1,-1)),(-1,(0,0,-1,-1,-1,0)),(-2,(0,0,-1,-1,0,0)),(2,(0,0,-1,0,-1,-1)),(-1,(0,0,-1,0,-1,0)),(-4,(0,0,-1,0,0,0)),(-2,(0,0,0,-1,-1,-1)),(-5,(0,0,0,-1,-1,0))]
def typedRow742 : LPoly := [(-9,(0,0,0,-1,0,0)),(-2,(0,0,0,0,-1,-1)),(-5,(0,0,0,0,-1,0)),(-24,(0,0,0,0,0,0)),(-1,(0,0,1,-1,-1,0)),(-2,(0,0,1,-1,0,0)),(-1,(0,0,1,0,-1,0)),(-4,(0,0,1,0,0,0)),(-1,(0,1,-1,-1,-1,-1)),(-1,(0,1,-1,0,-1,-1)),(-2,(0,1,-1,0,0,-1)),(-3,(0,1,0,-1,-1,-1)),(-1,(0,1,0,-1,0,0)),(-3,(0,1,0,0,-1,-1)),(-4,(0,1,0,0,0,-1)),(-1,(0,1,0,0,0,0)),(-1,(0,1,1,-1,0,0)),(-1,(0,1,1,0,0,0)),(-1,(1,-1,-1,-1,-1,0)),(-1,(1,-1,-1,0,-1,0))]
def typedRow743 : LPoly := [(-1,(1,-1,0,-1,-1,0)),(-1,(1,-1,0,0,-1,0)),(-1,(1,0,-1,-1,-1,-1)),(-2,(1,0,-1,-1,-1,0)),(-1,(1,0,-1,0,-1,-1)),(-2,(1,0,-1,0,-1,0)),(-7,(1,0,0,-1,-1,0)),(-7,(1,0,0,0,-1,0)),(-2,(1,0,1,-1,-1,0)),(-2,(1,0,1,0,-1,0)),(-2,(1,1,-1,-1,-1,-1)),(-2,(1,1,-1,0,-1,-1)),(-4,(1,1,0,-1,-1,-1)),(-4,(1,1,0,0,-1,-1))]
def typedRow744 : LPoly := ((typedRow740++typedRow741)++(typedRow742++typedRow743))
def SixDet13RootTerm1Val : UPoly := [(2,typedRow716),(3,typedRow717),(4,typedRow718),(5,typedRow719),(6,typedRow720),(7,typedRow723),(8,typedRow727),(9,typedRow733),(10,typedRow739),(11,typedRow744)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet13RootTerm1Eq : negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) SixDet13S1_0_2_3_4_5_6_7_8_9_10Val) = SixDet13RootTerm1Val := by decide +kernel

def typedRow745 : LPoly := [(-1,(0,0,0,0,0,0))]
def typedRow746 : LPoly := [(1,(-1,0,0,0,0,0)),(-21,(0,0,0,0,0,0))]
def typedRow747 : LPoly := [(18,(-1,0,0,0,0,0)),(-181,(0,0,0,0,0,0)),(-1,(0,0,0,1,0,0))]
def typedRow748 : LPoly := [(1,(-1,-1,0,0,0,0)),(130,(-1,0,0,0,0,0)),(-1,(0,-1,0,0,0,0)),(-1,(0,-1,0,0,0,1)),(-1,(0,0,-1,0,0,0)),(1,(0,0,0,0,-1,0)),(-831,(0,0,0,0,0,0)),(-17,(0,0,0,1,0,0)),(-1,(0,0,1,0,0,0)),(-1,(0,1,0,0,0,-1)),(-1,(0,1,0,0,0,0))]
def typedRow749 : LPoly := [(12,(-1,-1,0,0,0,0)),(1,(-1,-1,0,0,0,1)),(1,(-1,0,-1,0,0,0)),(485,(-1,0,0,0,0,0)),(-1,(-1,0,0,1,1,0)),(1,(-1,0,1,0,0,0)),(1,(-1,1,0,0,0,-1)),(-1,(0,-1,0,0,-1,0)),(-11,(0,-1,0,0,0,0)),(-11,(0,-1,0,0,0,1)),(-12,(0,0,-1,0,0,0)),(12,(0,0,0,0,-1,0)),(-2203,(0,0,0,0,0,0)),(-111,(0,0,0,1,0,0)),(-12,(0,0,1,0,0,0)),(-11,(0,1,0,0,0,-1)),(-11,(0,1,0,0,0,0))]
def typedRow750 : LPoly := [(1,(-1,-1,-1,0,0,0)),(55,(-1,-1,0,0,0,0)),(9,(-1,-1,0,0,0,1)),(9,(-1,0,-1,0,0,0)),(1,(-1,0,0,0,0,-1)),(1001,(-1,0,0,0,0,0)),(-11,(-1,0,0,1,1,0)),(9,(-1,0,1,0,0,0)),(9,(-1,1,0,0,0,-1)),(-1,(0,-1,-1,0,0,0)),(-8,(0,-1,0,0,-1,0)),(-45,(0,-1,0,0,0,0)),(-45,(0,-1,0,0,0,1)),(-1,(0,-1,0,1,0,0)),(-1,(0,-1,0,1,0,1)),(-1,(0,-1,1,0,0,1)),(-53,(0,0,-1,0,0,0)),(-1,(0,0,-1,1,0,0)),(1,(0,0,0,-1,-1,0)),(1,(0,0,0,0,-1,-1))]
def typedRow751 : LPoly := [(53,(0,0,0,0,-1,0)),(-1,(0,0,0,0,0,-1)),(-3413,(0,0,0,0,0,0)),(-1,(0,0,0,0,0,1)),(-352,(0,0,0,1,0,0)),(-53,(0,0,1,0,0,0)),(-1,(0,0,1,1,0,0)),(-1,(0,1,-1,0,0,-1)),(1,(0,1,0,0,-1,-1)),(-45,(0,1,0,0,0,-1)),(-45,(0,1,0,0,0,0)),(-1,(0,1,0,1,0,-1)),(-1,(0,1,0,1,0,0)),(-1,(0,1,1,0,0,0))]
def typedRow752 : LPoly := (typedRow750++typedRow751)
def typedRow753 : LPoly := [(8,(-1,-1,-1,0,0,0)),(120,(-1,-1,0,0,0,0)),(29,(-1,-1,0,0,0,1)),(-1,(-1,-1,0,1,1,1)),(1,(-1,-1,1,0,0,1)),(-1,(-1,0,-1,0,0,-1)),(27,(-1,0,-1,0,0,0)),(7,(-1,0,0,0,0,-1)),(1135,(-1,0,0,0,0,0)),(-42,(-1,0,0,1,1,0)),(27,(-1,0,1,0,0,0)),(1,(-1,1,-1,0,0,-1)),(29,(-1,1,0,0,0,-1)),(-1,(-1,1,0,1,1,0)),(-1,(0,-1,-1,0,-1,0)),(-7,(0,-1,-1,0,0,0)),(-1,(0,-1,0,-1,-1,0)),(-22,(0,-1,0,0,-1,0)),(-84,(0,-1,0,0,0,0)),(-84,(0,-1,0,0,0,1))]
def typedRow754 : LPoly := [(-7,(0,-1,0,1,0,0)),(-7,(0,-1,0,1,0,1)),(-7,(0,-1,1,0,0,1)),(-1,(0,0,-1,0,-1,-1)),(1,(0,0,-1,0,-1,0)),(1,(0,0,-1,0,0,-1)),(-106,(0,0,-1,0,0,0)),(-8,(0,0,-1,1,0,0)),(9,(0,0,0,-1,-1,0)),(6,(0,0,0,0,-1,-1)),(107,(0,0,0,0,-1,0)),(-6,(0,0,0,0,0,-1)),(-2978,(0,0,0,0,0,0)),(-6,(0,0,0,0,0,1)),(-562,(0,0,0,1,0,0)),(1,(0,0,1,0,-1,0)),(-106,(0,0,1,0,0,0)),(1,(0,0,1,0,0,1)),(-8,(0,0,1,1,0,0)),(-7,(0,1,-1,0,0,-1))]
def typedRow755 : LPoly := [(7,(0,1,0,0,-1,-1)),(-84,(0,1,0,0,0,-1)),(-84,(0,1,0,0,0,0)),(-7,(0,1,0,1,0,-1)),(-7,(0,1,0,1,0,0)),(-7,(0,1,1,0,0,0))]
def typedRow756 : LPoly := (typedRow753++(typedRow754++typedRow755))
def typedRow757 : LPoly := [(21,(-1,-1,-1,0,0,0)),(126,(-1,-1,0,0,0,0)),(40,(-1,-1,0,0,0,1)),(-6,(-1,-1,0,1,1,1)),(5,(-1,-1,1,0,0,1)),(-5,(-1,0,-1,0,0,-1)),(31,(-1,0,-1,0,0,0)),(-1,(-1,0,-1,1,1,0)),(16,(-1,0,0,0,0,-1)),(660,(-1,0,0,0,0,0)),(-67,(-1,0,0,1,1,0)),(1,(-1,0,0,1,1,1)),(31,(-1,0,1,0,0,0)),(-1,(-1,0,1,1,1,0)),(5,(-1,1,-1,0,0,-1)),(40,(-1,1,0,0,0,-1)),(-5,(-1,1,0,1,1,0)),(-4,(0,-1,-1,0,-1,0)),(-15,(0,-1,-1,0,0,0)),(-1,(0,-1,-1,1,0,0))]
def typedRow758 : LPoly := [(-5,(0,-1,0,-1,-1,0)),(-24,(0,-1,0,0,-1,0)),(-70,(0,-1,0,0,0,0)),(-70,(0,-1,0,0,0,1)),(-15,(0,-1,0,1,0,0)),(-14,(0,-1,0,1,0,1)),(-15,(0,-1,1,0,0,1)),(-1,(0,-1,1,1,0,1)),(-5,(0,0,-1,0,-1,-1)),(4,(0,0,-1,0,-1,0)),(4,(0,0,-1,0,0,-1)),(-95,(0,0,-1,0,0,0)),(-19,(0,0,-1,1,0,0)),(1,(0,0,0,-1,-1,-1)),(25,(0,0,0,-1,-1,0)),(12,(0,0,0,0,-1,-1)),(99,(0,0,0,0,-1,0)),(-11,(0,0,0,0,0,-1)),(-1328,(0,0,0,0,0,0)),(-11,(0,0,0,0,0,1))]
def typedRow759 : LPoly := [(-1,(0,0,0,1,0,-1)),(-422,(0,0,0,1,0,0)),(-1,(0,0,0,1,0,1)),(4,(0,0,1,0,-1,0)),(-95,(0,0,1,0,0,0)),(4,(0,0,1,0,0,1)),(-19,(0,0,1,1,0,0)),(1,(0,1,-1,0,-1,-1)),(-15,(0,1,-1,0,0,-1)),(-1,(0,1,-1,1,0,-1)),(1,(0,1,0,-1,-1,-1)),(16,(0,1,0,0,-1,-1)),(-70,(0,1,0,0,0,-1)),(-70,(0,1,0,0,0,0)),(-14,(0,1,0,1,0,-1)),(-15,(0,1,0,1,0,0)),(-15,(0,1,1,0,0,0)),(-1,(0,1,1,1,0,0))]
def typedRow760 : LPoly := (typedRow757++(typedRow758++typedRow759))
def typedRow761 : LPoly := [(20,(-1,-1,-1,0,0,0)),(56,(-1,-1,0,0,0,0)),(22,(-1,-1,0,0,0,1)),(-10,(-1,-1,0,1,1,1)),(6,(-1,-1,1,0,0,1)),(-1,(-1,-1,1,1,1,1)),(-6,(-1,0,-1,0,0,-1)),(12,(-1,0,-1,0,0,0)),(-3,(-1,0,-1,1,1,0)),(13,(-1,0,0,0,0,-1)),(167,(-1,0,0,0,0,0)),(-42,(-1,0,0,1,1,0)),(2,(-1,0,0,1,1,1)),(12,(-1,0,1,0,0,0)),(-3,(-1,0,1,1,1,0)),(-1,(-1,0,1,1,1,1)),(6,(-1,1,-1,0,0,-1)),(22,(-1,1,0,0,0,-1)),(-6,(-1,1,0,1,1,0)),(-1,(-1,1,1,1,1,0))]
def typedRow762 : LPoly := [(-1,(0,-1,-1,-1,-1,0)),(-4,(0,-1,-1,0,-1,0)),(-10,(0,-1,-1,0,0,0)),(-3,(0,-1,-1,1,0,0)),(-6,(0,-1,0,-1,-1,0)),(-9,(0,-1,0,0,-1,0)),(-21,(0,-1,0,0,0,0)),(-21,(0,-1,0,0,0,1)),(-10,(0,-1,0,1,0,0)),(-7,(0,-1,0,1,0,1)),(-9,(0,-1,1,0,0,1)),(-3,(0,-1,1,1,0,1)),(-1,(0,0,-1,-1,-1,-1)),(1,(0,0,-1,-1,-1,0)),(-7,(0,0,-1,0,-1,-1)),(4,(0,0,-1,0,-1,0)),(3,(0,0,-1,0,0,-1)),(-33,(0,0,-1,0,0,0)),(1,(0,0,-1,1,0,-1)),(-13,(0,0,-1,1,0,0))]
def typedRow763 : LPoly := [(3,(0,0,0,-1,-1,-1)),(23,(0,0,0,-1,-1,0)),(9,(0,0,0,0,-1,-1)),(38,(0,0,0,0,-1,0)),(-6,(0,0,0,0,0,-1)),(-241,(0,0,0,0,0,0)),(-6,(0,0,0,0,0,1)),(-2,(0,0,0,1,0,-1)),(-124,(0,0,0,1,0,0)),(-2,(0,0,0,1,0,1)),(1,(0,0,1,-1,-1,0)),(4,(0,0,1,0,-1,0)),(-33,(0,0,1,0,0,0)),(3,(0,0,1,0,0,1)),(-13,(0,0,1,1,0,0)),(1,(0,0,1,1,0,1)),(3,(0,1,-1,0,-1,-1)),(-9,(0,1,-1,0,0,-1)),(-3,(0,1,-1,1,0,-1)),(4,(0,1,0,-1,-1,-1))]
def typedRow764 : LPoly := [(13,(0,1,0,0,-1,-1)),(-21,(0,1,0,0,0,-1)),(-21,(0,1,0,0,0,0)),(-7,(0,1,0,1,0,-1)),(-10,(0,1,0,1,0,0)),(-10,(0,1,1,0,0,0)),(-3,(0,1,1,1,0,0))]
def typedRow765 : LPoly := ((typedRow761++typedRow762)++(typedRow763++typedRow764))
def typedRow766 : LPoly := [(5,(-1,-1,-1,0,0,0)),(7,(-1,-1,0,0,0,0)),(3,(-1,-1,0,0,0,1)),(-4,(-1,-1,0,1,1,1)),(1,(-1,-1,1,0,0,1)),(-2,(-1,-1,1,1,1,1)),(-1,(-1,0,-1,0,0,-1)),(1,(-1,0,-1,0,0,0)),(-2,(-1,0,-1,1,1,0)),(2,(-1,0,0,0,0,-1)),(13,(-1,0,0,0,0,0)),(-7,(-1,0,0,1,1,0)),(1,(-1,0,1,0,0,0)),(-2,(-1,0,1,1,1,0)),(-1,(-1,0,1,1,1,1)),(1,(-1,1,-1,0,0,-1)),(3,(-1,1,0,0,0,-1)),(-1,(-1,1,0,1,1,0)),(-1,(-1,1,1,1,1,0)),(-1,(0,-1,-1,-1,-1,0))]
def typedRow767 : LPoly := [(-1,(0,-1,-1,0,-1,0)),(-1,(0,-1,-1,0,0,0)),(-1,(0,-1,-1,1,0,0)),(-1,(0,-1,0,-1,-1,0)),(-1,(0,-1,0,0,-1,0)),(-1,(0,-1,0,0,0,0)),(-1,(0,-1,0,1,0,0)),(-2,(0,0,-1,-1,-1,-1)),(1,(0,0,-1,-1,-1,0)),(-2,(0,0,-1,0,-1,-1)),(1,(0,0,-1,0,-1,0)),(-2,(0,0,-1,0,0,0)),(-2,(0,0,-1,1,0,0)),(2,(0,0,0,-1,-1,-1)),(5,(0,0,0,-1,-1,0)),(2,(0,0,0,0,-1,-1)),(5,(0,0,0,0,-1,0)),(-9,(0,0,0,0,0,0)),(-9,(0,0,0,1,0,0)),(1,(0,0,1,-1,-1,0))]
def typedRow768 : LPoly := [(1,(0,0,1,0,-1,0)),(-2,(0,0,1,0,0,0)),(-2,(0,0,1,1,0,0)),(1,(0,1,-1,-1,-1,-1)),(1,(0,1,-1,0,-1,-1)),(3,(0,1,0,-1,-1,-1)),(3,(0,1,0,0,-1,-1)),(-1,(0,1,0,0,0,0)),(-1,(0,1,0,1,0,0)),(-1,(0,1,1,0,0,0)),(-1,(0,1,1,1,0,0))]
def typedRow769 : LPoly := (typedRow766++(typedRow767++typedRow768))
def SixDet13RootTerm2Val : UPoly := [(2,typedRow745),(3,typedRow746),(4,typedRow747),(5,typedRow748),(6,typedRow749),(7,typedRow752),(8,typedRow756),(9,typedRow760),(10,typedRow765),(11,typedRow769)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet13RootTerm2Eq : negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) SixDet13S1_0_1_2_4_5_6_7_8_9_10Val) = SixDet13RootTerm2Val := by decide +kernel

def typedRow770 : LPoly := [(-1,(0,0,0,0,0,0))]
def typedRow771 : LPoly := [(-22,(0,0,0,0,0,0)),(1,(1,0,0,0,0,0))]
def typedRow772 : LPoly := [(-199,(0,0,0,0,0,0)),(17,(1,0,0,0,0,0))]
def typedRow773 : LPoly := [(-1,(-1,0,0,0,1,0)),(-1,(0,-1,0,0,0,1)),(-1,(0,0,-1,0,0,0)),(-1,(0,0,0,-1,0,0)),(-960,(0,0,0,0,0,0)),(1,(0,0,0,0,1,0)),(-1,(0,0,0,1,0,0)),(-1,(0,0,1,0,0,0)),(-1,(0,1,0,0,0,-1)),(-1,(1,0,0,0,-1,0)),(114,(1,0,0,0,0,0)),(1,(1,0,0,1,0,0)),(1,(1,1,0,0,0,0))]
def typedRow774 : LPoly := [(-12,(-1,0,0,0,1,0)),(-12,(0,-1,0,0,0,1)),(-13,(0,0,-1,0,0,0)),(-14,(0,0,0,-1,0,0)),(-2679,(0,0,0,0,0,0)),(11,(0,0,0,0,1,0)),(-14,(0,0,0,1,0,0)),(-1,(0,0,0,1,1,0)),(-13,(0,0,1,0,0,0)),(-12,(0,1,0,0,0,-1)),(-1,(0,1,0,0,1,0)),(1,(1,-1,0,0,0,1)),(1,(1,0,-1,0,0,0)),(-12,(1,0,0,0,-1,0)),(386,(1,0,0,0,0,0)),(13,(1,0,0,1,0,0)),(1,(1,0,1,0,0,0)),(1,(1,1,0,0,0,-1)),(11,(1,1,0,0,0,0))]
def typedRow775 : LPoly := [(-1,(-1,-1,0,0,1,1)),(-53,(-1,0,0,0,1,0)),(-1,(-1,0,0,1,1,0)),(-53,(0,-1,0,0,0,1)),(1,(0,-1,0,0,1,1)),(-1,(0,-1,1,0,0,1)),(-61,(0,0,-1,0,0,0)),(-71,(0,0,0,-1,0,0)),(-4386,(0,0,0,0,0,0)),(43,(0,0,0,0,1,0)),(1,(0,0,0,0,1,1)),(-71,(0,0,0,1,0,0)),(-9,(0,0,0,1,1,0)),(-61,(0,0,1,0,0,0)),(-1,(0,1,-1,0,0,-1)),(-53,(0,1,0,0,0,-1)),(-7,(0,1,0,0,1,0)),(1,(0,1,0,1,1,0)),(8,(1,-1,0,0,0,1)),(8,(1,0,-1,0,0,0))]
def typedRow776 : LPoly := [(-1,(1,0,0,-1,-1,0)),(-53,(1,0,0,0,-1,0)),(700,(1,0,0,0,0,0)),(1,(1,0,0,0,0,1)),(60,(1,0,0,1,0,0)),(8,(1,0,1,0,0,0)),(-1,(1,1,0,0,-1,-1)),(8,(1,1,0,0,0,-1)),(45,(1,1,0,0,0,0)),(1,(1,1,0,1,0,0)),(1,(1,1,1,0,0,0))]
def typedRow777 : LPoly := (typedRow775++typedRow776)
def typedRow778 : LPoly := [(-7,(-1,-1,0,0,1,1)),(-1,(-1,0,-1,0,1,0)),(-107,(-1,0,0,0,1,0)),(-9,(-1,0,0,1,1,0)),(-1,(-1,0,1,0,1,0)),(-1,(0,-1,0,-1,0,1)),(-107,(0,-1,0,0,0,1)),(6,(0,-1,0,0,1,1)),(-1,(0,-1,0,1,0,1)),(-1,(0,-1,0,1,1,1)),(-8,(0,-1,1,0,0,1)),(-1,(0,0,-1,-1,0,0)),(-127,(0,0,-1,0,0,0)),(1,(0,0,-1,0,1,0)),(-1,(0,0,-1,1,0,0)),(-161,(0,0,0,-1,0,0)),(-4080,(0,0,0,0,0,0)),(73,(0,0,0,0,1,0)),(5,(0,0,0,0,1,1)),(-161,(0,0,0,1,0,0))]
def typedRow779 : LPoly := [(-25,(0,0,0,1,1,0)),(-1,(0,0,0,1,1,1)),(-1,(0,0,1,-1,0,0)),(-127,(0,0,1,0,0,0)),(1,(0,0,1,0,1,0)),(-1,(0,0,1,0,1,1)),(-1,(0,0,1,1,0,0)),(-8,(0,1,-1,0,0,-1)),(-1,(0,1,0,-1,0,-1)),(-107,(0,1,0,0,0,-1)),(-16,(0,1,0,0,1,0)),(-1,(0,1,0,1,0,-1)),(6,(0,1,0,1,1,0)),(-1,(0,1,1,0,1,0)),(22,(1,-1,0,0,0,1)),(1,(1,-1,0,1,0,1)),(1,(1,-1,1,0,0,1)),(-1,(1,0,-1,0,-1,0)),(20,(1,0,-1,0,0,0)),(1,(1,0,-1,1,0,0))]
def typedRow780 : LPoly := [(-9,(1,0,0,-1,-1,0)),(-107,(1,0,0,0,-1,0)),(664,(1,0,0,0,0,0)),(6,(1,0,0,0,0,1)),(119,(1,0,0,1,0,0)),(-1,(1,0,1,0,-1,0)),(20,(1,0,1,0,0,0)),(-1,(1,0,1,0,0,1)),(1,(1,0,1,1,0,0)),(1,(1,1,-1,0,0,-1)),(-7,(1,1,0,0,-1,-1)),(22,(1,1,0,0,0,-1)),(84,(1,1,0,0,0,0)),(1,(1,1,0,1,0,-1)),(7,(1,1,0,1,0,0)),(7,(1,1,1,0,0,0))]
def typedRow781 : LPoly := (typedRow778++(typedRow779++typedRow780))
def typedRow782 : LPoly := [(-16,(-1,-1,0,0,1,1)),(-1,(-1,-1,0,1,1,1)),(-1,(-1,-1,1,0,1,1)),(-4,(-1,0,-1,0,1,0)),(-99,(-1,0,0,0,1,0)),(-25,(-1,0,0,1,1,0)),(-4,(-1,0,1,0,1,0)),(-4,(0,-1,0,-1,0,1)),(-99,(0,-1,0,0,0,1)),(11,(0,-1,0,0,1,1)),(-4,(0,-1,0,1,0,1)),(-4,(0,-1,0,1,1,1)),(-18,(0,-1,1,0,0,1)),(1,(0,-1,1,0,1,1)),(-5,(0,0,-1,-1,0,0)),(-116,(0,0,-1,0,0,0)),(3,(0,0,-1,0,1,0)),(-5,(0,0,-1,1,0,0)),(-1,(0,0,-1,1,1,0)),(-162,(0,0,0,-1,0,0))]
def typedRow783 : LPoly := [(-1984,(0,0,0,0,0,0)),(51,(0,0,0,0,1,0)),(8,(0,0,0,0,1,1)),(-162,(0,0,0,1,0,0)),(-23,(0,0,0,1,1,0)),(-4,(0,0,0,1,1,1)),(-5,(0,0,1,-1,0,0)),(-116,(0,0,1,0,0,0)),(3,(0,0,1,0,1,0)),(-4,(0,0,1,0,1,1)),(-5,(0,0,1,1,0,0)),(-1,(0,0,1,1,1,0)),(1,(0,0,1,1,1,1)),(-18,(0,1,-1,0,0,-1)),(-4,(0,1,0,-1,0,-1)),(-99,(0,1,0,0,0,-1)),(-13,(0,1,0,0,1,0)),(-4,(0,1,0,1,0,-1)),(11,(0,1,0,1,1,0)),(-3,(0,1,1,0,1,0))]
def typedRow784 : LPoly := [(1,(0,1,1,1,1,0)),(24,(1,-1,0,0,0,1)),(4,(1,-1,0,1,0,1)),(4,(1,-1,1,0,0,1)),(-4,(1,0,-1,0,-1,0)),(17,(1,0,-1,0,0,0)),(4,(1,0,-1,1,0,0)),(-25,(1,0,0,-1,-1,0)),(-99,(1,0,0,0,-1,0)),(298,(1,0,0,0,0,0)),(11,(1,0,0,0,0,1)),(96,(1,0,0,1,0,0)),(1,(1,0,0,1,0,1)),(-4,(1,0,1,0,-1,0)),(17,(1,0,1,0,0,0)),(-4,(1,0,1,0,0,1)),(4,(1,0,1,1,0,0)),(-1,(1,1,-1,0,-1,-1)),(4,(1,1,-1,0,0,-1)),(-1,(1,1,0,-1,-1,-1))]
def typedRow785 : LPoly := [(-16,(1,1,0,0,-1,-1)),(24,(1,1,0,0,0,-1)),(70,(1,1,0,0,0,0)),(4,(1,1,0,1,0,-1)),(15,(1,1,0,1,0,0)),(15,(1,1,1,0,0,0)),(1,(1,1,1,1,0,0))]
def typedRow786 : LPoly := ((typedRow782++typedRow783)++(typedRow784++typedRow785))
def typedRow787 : LPoly := [(-13,(-1,-1,0,0,1,1)),(-4,(-1,-1,0,1,1,1)),(-3,(-1,-1,1,0,1,1)),(-4,(-1,0,-1,0,1,0)),(-1,(-1,0,-1,1,1,0)),(-38,(-1,0,0,0,1,0)),(-23,(-1,0,0,1,1,0)),(-4,(-1,0,1,0,1,0)),(-1,(-1,0,1,1,1,0)),(-3,(0,-1,0,-1,0,1)),(-37,(0,-1,0,0,0,1)),(6,(0,-1,0,0,1,1)),(-3,(0,-1,0,1,0,1)),(-3,(0,-1,0,1,1,1)),(-1,(0,-1,1,-1,0,1)),(-11,(0,-1,1,0,0,1)),(2,(0,-1,1,0,1,1)),(-1,(0,-1,1,1,0,1)),(-1,(0,-1,1,1,1,1)),(-5,(0,0,-1,-1,0,0))]
def typedRow788 : LPoly := [(-40,(0,0,-1,0,0,0)),(2,(0,0,-1,0,1,0)),(-5,(0,0,-1,1,0,0)),(-1,(0,0,-1,1,1,0)),(-63,(0,0,0,-1,0,0)),(-422,(0,0,0,0,0,0)),(10,(0,0,0,0,1,0)),(4,(0,0,0,0,1,1)),(-63,(0,0,0,1,0,0)),(-5,(0,0,0,1,1,0)),(-4,(0,0,0,1,1,1)),(-5,(0,0,1,-1,0,0)),(-40,(0,0,1,0,0,0)),(2,(0,0,1,0,1,0)),(-4,(0,0,1,0,1,1)),(-5,(0,0,1,1,0,0)),(-1,(0,0,1,1,1,0)),(3,(0,0,1,1,1,1)),(-1,(0,1,-1,-1,0,-1)),(-11,(0,1,-1,0,0,-1))]
def typedRow789 : LPoly := [(-1,(0,1,-1,1,0,-1)),(-3,(0,1,0,-1,0,-1)),(-37,(0,1,0,0,0,-1)),(-2,(0,1,0,0,1,0)),(-3,(0,1,0,1,0,-1)),(7,(0,1,0,1,1,0)),(-2,(0,1,1,0,1,0)),(2,(0,1,1,1,1,0)),(9,(1,-1,0,0,0,1)),(3,(1,-1,0,1,0,1)),(3,(1,-1,1,0,0,1)),(1,(1,-1,1,1,0,1)),(-1,(1,0,-1,-1,-1,0)),(-4,(1,0,-1,0,-1,0)),(4,(1,0,-1,0,0,0)),(2,(1,0,-1,1,0,0)),(-23,(1,0,0,-1,-1,0)),(-38,(1,0,0,0,-1,0)),(48,(1,0,0,0,0,0)),(6,(1,0,0,0,0,1))]
def typedRow790 : LPoly := [(25,(1,0,0,1,0,0)),(2,(1,0,0,1,0,1)),(-1,(1,0,1,-1,-1,0)),(-4,(1,0,1,0,-1,0)),(4,(1,0,1,0,0,0)),(-3,(1,0,1,0,0,1)),(2,(1,0,1,1,0,0)),(-1,(1,0,1,1,0,1)),(-3,(1,1,-1,0,-1,-1)),(3,(1,1,-1,0,0,-1)),(1,(1,1,-1,1,0,-1)),(-4,(1,1,0,-1,-1,-1)),(-13,(1,1,0,0,-1,-1)),(9,(1,1,0,0,0,-1)),(21,(1,1,0,0,0,0)),(3,(1,1,0,1,0,-1)),(10,(1,1,0,1,0,0)),(10,(1,1,1,0,0,0)),(3,(1,1,1,1,0,0))]
def typedRow791 : LPoly := ((typedRow787++typedRow788)++(typedRow789++typedRow790))
def typedRow792 : LPoly := [(-3,(-1,-1,0,0,1,1)),(-3,(-1,-1,0,1,1,1)),(-1,(-1,-1,1,0,1,1)),(-1,(-1,-1,1,1,1,1)),(-1,(-1,0,-1,0,1,0)),(-1,(-1,0,-1,1,1,0)),(-5,(-1,0,0,0,1,0)),(-5,(-1,0,0,1,1,0)),(-1,(-1,0,1,0,1,0)),(-1,(-1,0,1,1,1,0)),(-3,(0,-1,0,0,0,1)),(-1,(0,-1,1,0,0,1)),(-1,(0,0,-1,-1,0,0)),(-3,(0,0,-1,0,0,0)),(-1,(0,0,-1,1,0,0)),(-6,(0,0,0,-1,0,0)),(-25,(0,0,0,0,0,0)),(-6,(0,0,0,1,0,0)),(-1,(0,0,1,-1,0,0)),(-3,(0,0,1,0,0,0))]
def typedRow793 : LPoly := [(-1,(0,0,1,1,0,0)),(1,(0,0,1,1,1,1)),(-1,(0,1,-1,0,0,-1)),(-3,(0,1,0,0,0,-1)),(1,(0,1,0,1,1,0)),(1,(0,1,1,1,1,0)),(-1,(1,0,-1,-1,-1,0)),(-1,(1,0,-1,0,-1,0)),(-5,(1,0,0,-1,-1,0)),(-5,(1,0,0,0,-1,0)),(1,(1,0,0,0,0,0)),(1,(1,0,0,1,0,0)),(-1,(1,0,1,-1,-1,0)),(-1,(1,0,1,0,-1,0)),(-1,(1,1,-1,-1,-1,-1)),(-1,(1,1,-1,0,-1,-1)),(-3,(1,1,0,-1,-1,-1)),(-3,(1,1,0,0,-1,-1)),(1,(1,1,0,0,0,0)),(1,(1,1,0,1,0,0))]
def typedRow794 : LPoly := [(1,(1,1,1,0,0,0)),(1,(1,1,1,1,0,0))]
def typedRow795 : LPoly := (typedRow792++(typedRow793++typedRow794))
def SixDet13RootTerm3Val : UPoly := [(2,typedRow770),(3,typedRow771),(4,typedRow772),(5,typedRow773),(6,typedRow774),(7,typedRow777),(8,typedRow781),(9,typedRow786),(10,typedRow791),(11,typedRow795)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet13RootTerm3Eq : mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) SixDet13S1_0_1_2_3_5_6_7_8_9_10Val = SixDet13RootTerm3Val := by decide +kernel

def typedRow796 : LPoly := [(-1,(0,0,0,0,0,0))]
def typedRow797 : LPoly := [(-22,(0,0,0,0,0,0)),(1,(1,0,0,0,0,0))]
def typedRow798 : LPoly := [(-199,(0,0,0,0,0,0)),(17,(1,0,0,0,0,0))]
def typedRow799 : LPoly := [(-1,(-1,0,0,0,1,0)),(-1,(0,-1,0,0,0,1)),(-1,(0,0,-1,0,0,0)),(-1,(0,0,0,-1,0,0)),(-960,(0,0,0,0,0,0)),(1,(0,0,0,0,1,0)),(-1,(0,0,0,1,0,0)),(-1,(0,0,1,0,0,0)),(-1,(0,1,0,0,0,-1)),(-1,(1,0,0,0,-1,0)),(114,(1,0,0,0,0,0)),(1,(1,0,0,1,0,0)),(1,(1,1,0,0,0,0))]
def typedRow800 : LPoly := [(-12,(-1,0,0,0,1,0)),(-12,(0,-1,0,0,0,1)),(-13,(0,0,-1,0,0,0)),(-14,(0,0,0,-1,0,0)),(-2679,(0,0,0,0,0,0)),(11,(0,0,0,0,1,0)),(-14,(0,0,0,1,0,0)),(-1,(0,0,0,1,1,0)),(-13,(0,0,1,0,0,0)),(-12,(0,1,0,0,0,-1)),(-1,(0,1,0,0,1,0)),(1,(1,-1,0,0,0,1)),(1,(1,0,-1,0,0,0)),(-12,(1,0,0,0,-1,0)),(386,(1,0,0,0,0,0)),(13,(1,0,0,1,0,0)),(1,(1,0,1,0,0,0)),(1,(1,1,0,0,0,-1)),(11,(1,1,0,0,0,0))]
def typedRow801 : LPoly := [(-1,(-1,-1,0,0,1,1)),(-53,(-1,0,0,0,1,0)),(-1,(-1,0,0,1,1,0)),(-53,(0,-1,0,0,0,1)),(1,(0,-1,0,0,1,1)),(-1,(0,-1,1,0,0,1)),(-61,(0,0,-1,0,0,0)),(-71,(0,0,0,-1,0,0)),(-4386,(0,0,0,0,0,0)),(43,(0,0,0,0,1,0)),(1,(0,0,0,0,1,1)),(-71,(0,0,0,1,0,0)),(-9,(0,0,0,1,1,0)),(-61,(0,0,1,0,0,0)),(-1,(0,1,-1,0,0,-1)),(-53,(0,1,0,0,0,-1)),(-7,(0,1,0,0,1,0)),(1,(0,1,0,1,1,0)),(8,(1,-1,0,0,0,1)),(8,(1,0,-1,0,0,0))]
def typedRow802 : LPoly := [(-1,(1,0,0,-1,-1,0)),(-53,(1,0,0,0,-1,0)),(700,(1,0,0,0,0,0)),(1,(1,0,0,0,0,1)),(60,(1,0,0,1,0,0)),(8,(1,0,1,0,0,0)),(-1,(1,1,0,0,-1,-1)),(8,(1,1,0,0,0,-1)),(45,(1,1,0,0,0,0)),(1,(1,1,0,1,0,0)),(1,(1,1,1,0,0,0))]
def typedRow803 : LPoly := (typedRow801++typedRow802)
def typedRow804 : LPoly := [(-7,(-1,-1,0,0,1,1)),(-1,(-1,0,-1,0,1,0)),(-107,(-1,0,0,0,1,0)),(-9,(-1,0,0,1,1,0)),(-1,(-1,0,1,0,1,0)),(-1,(0,-1,0,-1,0,1)),(-107,(0,-1,0,0,0,1)),(6,(0,-1,0,0,1,1)),(-1,(0,-1,0,1,0,1)),(-1,(0,-1,0,1,1,1)),(-8,(0,-1,1,0,0,1)),(-1,(0,0,-1,-1,0,0)),(-127,(0,0,-1,0,0,0)),(1,(0,0,-1,0,1,0)),(-1,(0,0,-1,1,0,0)),(-161,(0,0,0,-1,0,0)),(-4080,(0,0,0,0,0,0)),(73,(0,0,0,0,1,0)),(5,(0,0,0,0,1,1)),(-161,(0,0,0,1,0,0))]
def typedRow805 : LPoly := [(-25,(0,0,0,1,1,0)),(-1,(0,0,0,1,1,1)),(-1,(0,0,1,-1,0,0)),(-127,(0,0,1,0,0,0)),(1,(0,0,1,0,1,0)),(-1,(0,0,1,0,1,1)),(-1,(0,0,1,1,0,0)),(-8,(0,1,-1,0,0,-1)),(-1,(0,1,0,-1,0,-1)),(-107,(0,1,0,0,0,-1)),(-16,(0,1,0,0,1,0)),(-1,(0,1,0,1,0,-1)),(6,(0,1,0,1,1,0)),(-1,(0,1,1,0,1,0)),(22,(1,-1,0,0,0,1)),(1,(1,-1,0,1,0,1)),(1,(1,-1,1,0,0,1)),(-1,(1,0,-1,0,-1,0)),(20,(1,0,-1,0,0,0)),(1,(1,0,-1,1,0,0))]
def typedRow806 : LPoly := [(-9,(1,0,0,-1,-1,0)),(-107,(1,0,0,0,-1,0)),(664,(1,0,0,0,0,0)),(6,(1,0,0,0,0,1)),(119,(1,0,0,1,0,0)),(-1,(1,0,1,0,-1,0)),(20,(1,0,1,0,0,0)),(-1,(1,0,1,0,0,1)),(1,(1,0,1,1,0,0)),(1,(1,1,-1,0,0,-1)),(-7,(1,1,0,0,-1,-1)),(22,(1,1,0,0,0,-1)),(84,(1,1,0,0,0,0)),(1,(1,1,0,1,0,-1)),(7,(1,1,0,1,0,0)),(7,(1,1,1,0,0,0))]
def typedRow807 : LPoly := (typedRow804++(typedRow805++typedRow806))
def typedRow808 : LPoly := [(-16,(-1,-1,0,0,1,1)),(-1,(-1,-1,0,1,1,1)),(-1,(-1,-1,1,0,1,1)),(-4,(-1,0,-1,0,1,0)),(-99,(-1,0,0,0,1,0)),(-25,(-1,0,0,1,1,0)),(-4,(-1,0,1,0,1,0)),(-4,(0,-1,0,-1,0,1)),(-99,(0,-1,0,0,0,1)),(11,(0,-1,0,0,1,1)),(-4,(0,-1,0,1,0,1)),(-4,(0,-1,0,1,1,1)),(-18,(0,-1,1,0,0,1)),(1,(0,-1,1,0,1,1)),(-5,(0,0,-1,-1,0,0)),(-116,(0,0,-1,0,0,0)),(3,(0,0,-1,0,1,0)),(-5,(0,0,-1,1,0,0)),(-1,(0,0,-1,1,1,0)),(-162,(0,0,0,-1,0,0))]
def typedRow809 : LPoly := [(-1984,(0,0,0,0,0,0)),(51,(0,0,0,0,1,0)),(8,(0,0,0,0,1,1)),(-162,(0,0,0,1,0,0)),(-23,(0,0,0,1,1,0)),(-4,(0,0,0,1,1,1)),(-5,(0,0,1,-1,0,0)),(-116,(0,0,1,0,0,0)),(3,(0,0,1,0,1,0)),(-4,(0,0,1,0,1,1)),(-5,(0,0,1,1,0,0)),(-1,(0,0,1,1,1,0)),(1,(0,0,1,1,1,1)),(-18,(0,1,-1,0,0,-1)),(-4,(0,1,0,-1,0,-1)),(-99,(0,1,0,0,0,-1)),(-13,(0,1,0,0,1,0)),(-4,(0,1,0,1,0,-1)),(11,(0,1,0,1,1,0)),(-3,(0,1,1,0,1,0))]
def typedRow810 : LPoly := [(1,(0,1,1,1,1,0)),(24,(1,-1,0,0,0,1)),(4,(1,-1,0,1,0,1)),(4,(1,-1,1,0,0,1)),(-4,(1,0,-1,0,-1,0)),(17,(1,0,-1,0,0,0)),(4,(1,0,-1,1,0,0)),(-25,(1,0,0,-1,-1,0)),(-99,(1,0,0,0,-1,0)),(298,(1,0,0,0,0,0)),(11,(1,0,0,0,0,1)),(96,(1,0,0,1,0,0)),(1,(1,0,0,1,0,1)),(-4,(1,0,1,0,-1,0)),(17,(1,0,1,0,0,0)),(-4,(1,0,1,0,0,1)),(4,(1,0,1,1,0,0)),(-1,(1,1,-1,0,-1,-1)),(4,(1,1,-1,0,0,-1)),(-1,(1,1,0,-1,-1,-1))]
def typedRow811 : LPoly := [(-16,(1,1,0,0,-1,-1)),(24,(1,1,0,0,0,-1)),(70,(1,1,0,0,0,0)),(4,(1,1,0,1,0,-1)),(15,(1,1,0,1,0,0)),(15,(1,1,1,0,0,0)),(1,(1,1,1,1,0,0))]
def typedRow812 : LPoly := ((typedRow808++typedRow809)++(typedRow810++typedRow811))
def typedRow813 : LPoly := [(-13,(-1,-1,0,0,1,1)),(-4,(-1,-1,0,1,1,1)),(-3,(-1,-1,1,0,1,1)),(-4,(-1,0,-1,0,1,0)),(-1,(-1,0,-1,1,1,0)),(-38,(-1,0,0,0,1,0)),(-23,(-1,0,0,1,1,0)),(-4,(-1,0,1,0,1,0)),(-1,(-1,0,1,1,1,0)),(-3,(0,-1,0,-1,0,1)),(-37,(0,-1,0,0,0,1)),(6,(0,-1,0,0,1,1)),(-3,(0,-1,0,1,0,1)),(-3,(0,-1,0,1,1,1)),(-1,(0,-1,1,-1,0,1)),(-11,(0,-1,1,0,0,1)),(2,(0,-1,1,0,1,1)),(-1,(0,-1,1,1,0,1)),(-1,(0,-1,1,1,1,1)),(-5,(0,0,-1,-1,0,0))]
def typedRow814 : LPoly := [(-40,(0,0,-1,0,0,0)),(2,(0,0,-1,0,1,0)),(-5,(0,0,-1,1,0,0)),(-1,(0,0,-1,1,1,0)),(-63,(0,0,0,-1,0,0)),(-422,(0,0,0,0,0,0)),(10,(0,0,0,0,1,0)),(4,(0,0,0,0,1,1)),(-63,(0,0,0,1,0,0)),(-5,(0,0,0,1,1,0)),(-4,(0,0,0,1,1,1)),(-5,(0,0,1,-1,0,0)),(-40,(0,0,1,0,0,0)),(2,(0,0,1,0,1,0)),(-4,(0,0,1,0,1,1)),(-5,(0,0,1,1,0,0)),(-1,(0,0,1,1,1,0)),(3,(0,0,1,1,1,1)),(-1,(0,1,-1,-1,0,-1)),(-11,(0,1,-1,0,0,-1))]
def typedRow815 : LPoly := [(-1,(0,1,-1,1,0,-1)),(-3,(0,1,0,-1,0,-1)),(-37,(0,1,0,0,0,-1)),(-2,(0,1,0,0,1,0)),(-3,(0,1,0,1,0,-1)),(7,(0,1,0,1,1,0)),(-2,(0,1,1,0,1,0)),(2,(0,1,1,1,1,0)),(9,(1,-1,0,0,0,1)),(3,(1,-1,0,1,0,1)),(3,(1,-1,1,0,0,1)),(1,(1,-1,1,1,0,1)),(-1,(1,0,-1,-1,-1,0)),(-4,(1,0,-1,0,-1,0)),(4,(1,0,-1,0,0,0)),(2,(1,0,-1,1,0,0)),(-23,(1,0,0,-1,-1,0)),(-38,(1,0,0,0,-1,0)),(48,(1,0,0,0,0,0)),(6,(1,0,0,0,0,1))]
def typedRow816 : LPoly := [(25,(1,0,0,1,0,0)),(2,(1,0,0,1,0,1)),(-1,(1,0,1,-1,-1,0)),(-4,(1,0,1,0,-1,0)),(4,(1,0,1,0,0,0)),(-3,(1,0,1,0,0,1)),(2,(1,0,1,1,0,0)),(-1,(1,0,1,1,0,1)),(-3,(1,1,-1,0,-1,-1)),(3,(1,1,-1,0,0,-1)),(1,(1,1,-1,1,0,-1)),(-4,(1,1,0,-1,-1,-1)),(-13,(1,1,0,0,-1,-1)),(9,(1,1,0,0,0,-1)),(21,(1,1,0,0,0,0)),(3,(1,1,0,1,0,-1)),(10,(1,1,0,1,0,0)),(10,(1,1,1,0,0,0)),(3,(1,1,1,1,0,0))]
def typedRow817 : LPoly := ((typedRow813++typedRow814)++(typedRow815++typedRow816))
def typedRow818 : LPoly := [(-3,(-1,-1,0,0,1,1)),(-3,(-1,-1,0,1,1,1)),(-1,(-1,-1,1,0,1,1)),(-1,(-1,-1,1,1,1,1)),(-1,(-1,0,-1,0,1,0)),(-1,(-1,0,-1,1,1,0)),(-5,(-1,0,0,0,1,0)),(-5,(-1,0,0,1,1,0)),(-1,(-1,0,1,0,1,0)),(-1,(-1,0,1,1,1,0)),(-3,(0,-1,0,0,0,1)),(-1,(0,-1,1,0,0,1)),(-1,(0,0,-1,-1,0,0)),(-3,(0,0,-1,0,0,0)),(-1,(0,0,-1,1,0,0)),(-6,(0,0,0,-1,0,0)),(-25,(0,0,0,0,0,0)),(-6,(0,0,0,1,0,0)),(-1,(0,0,1,-1,0,0)),(-3,(0,0,1,0,0,0))]
def typedRow819 : LPoly := [(-1,(0,0,1,1,0,0)),(1,(0,0,1,1,1,1)),(-1,(0,1,-1,0,0,-1)),(-3,(0,1,0,0,0,-1)),(1,(0,1,0,1,1,0)),(1,(0,1,1,1,1,0)),(-1,(1,0,-1,-1,-1,0)),(-1,(1,0,-1,0,-1,0)),(-5,(1,0,0,-1,-1,0)),(-5,(1,0,0,0,-1,0)),(1,(1,0,0,0,0,0)),(1,(1,0,0,1,0,0)),(-1,(1,0,1,-1,-1,0)),(-1,(1,0,1,0,-1,0)),(-1,(1,1,-1,-1,-1,-1)),(-1,(1,1,-1,0,-1,-1)),(-3,(1,1,0,-1,-1,-1)),(-3,(1,1,0,0,-1,-1)),(1,(1,1,0,0,0,0)),(1,(1,1,0,1,0,0))]
def typedRow820 : LPoly := [(1,(1,1,1,0,0,0)),(1,(1,1,1,1,0,0))]
def typedRow821 : LPoly := (typedRow818++(typedRow819++typedRow820))
def SixDet13RootSum3Val : UPoly := [(2,typedRow796),(3,typedRow797),(4,typedRow798),(5,typedRow799),(6,typedRow800),(7,typedRow803),(8,typedRow807),(9,typedRow812),(10,typedRow817),(11,typedRow821)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet13RootSum3Eq : addUP SixDet13RootTerm3Val [] = SixDet13RootSum3Val := by decide +kernel

def typedRow822 : LPoly := [(-2,(0,0,0,0,0,0))]
def typedRow823 : LPoly := [(1,(-1,0,0,0,0,0)),(-43,(0,0,0,0,0,0)),(1,(1,0,0,0,0,0))]
def typedRow824 : LPoly := [(18,(-1,0,0,0,0,0)),(-380,(0,0,0,0,0,0)),(-1,(0,0,0,1,0,0)),(17,(1,0,0,0,0,0))]
def typedRow825 : LPoly := [(1,(-1,-1,0,0,0,0)),(130,(-1,0,0,0,0,0)),(-1,(-1,0,0,0,1,0)),(-1,(0,-1,0,0,0,0)),(-2,(0,-1,0,0,0,1)),(-2,(0,0,-1,0,0,0)),(-1,(0,0,0,-1,0,0)),(1,(0,0,0,0,-1,0)),(-1791,(0,0,0,0,0,0)),(1,(0,0,0,0,1,0)),(-18,(0,0,0,1,0,0)),(-2,(0,0,1,0,0,0)),(-2,(0,1,0,0,0,-1)),(-1,(0,1,0,0,0,0)),(-1,(1,0,0,0,-1,0)),(114,(1,0,0,0,0,0)),(1,(1,0,0,1,0,0)),(1,(1,1,0,0,0,0))]
def typedRow826 : LPoly := [(12,(-1,-1,0,0,0,0)),(1,(-1,-1,0,0,0,1)),(1,(-1,0,-1,0,0,0)),(485,(-1,0,0,0,0,0)),(-12,(-1,0,0,0,1,0)),(-1,(-1,0,0,1,1,0)),(1,(-1,0,1,0,0,0)),(1,(-1,1,0,0,0,-1)),(-1,(0,-1,0,0,-1,0)),(-11,(0,-1,0,0,0,0)),(-23,(0,-1,0,0,0,1)),(-25,(0,0,-1,0,0,0)),(-14,(0,0,0,-1,0,0)),(12,(0,0,0,0,-1,0)),(-4882,(0,0,0,0,0,0)),(11,(0,0,0,0,1,0)),(-125,(0,0,0,1,0,0)),(-1,(0,0,0,1,1,0)),(-25,(0,0,1,0,0,0)),(-23,(0,1,0,0,0,-1))]
def typedRow827 : LPoly := [(-11,(0,1,0,0,0,0)),(-1,(0,1,0,0,1,0)),(1,(1,-1,0,0,0,1)),(1,(1,0,-1,0,0,0)),(-12,(1,0,0,0,-1,0)),(386,(1,0,0,0,0,0)),(13,(1,0,0,1,0,0)),(1,(1,0,1,0,0,0)),(1,(1,1,0,0,0,-1)),(11,(1,1,0,0,0,0))]
def typedRow828 : LPoly := (typedRow826++typedRow827)
def typedRow829 : LPoly := [(1,(-1,-1,-1,0,0,0)),(55,(-1,-1,0,0,0,0)),(9,(-1,-1,0,0,0,1)),(-1,(-1,-1,0,0,1,1)),(9,(-1,0,-1,0,0,0)),(1,(-1,0,0,0,0,-1)),(1001,(-1,0,0,0,0,0)),(-53,(-1,0,0,0,1,0)),(-12,(-1,0,0,1,1,0)),(9,(-1,0,1,0,0,0)),(9,(-1,1,0,0,0,-1)),(-1,(0,-1,-1,0,0,0)),(-8,(0,-1,0,0,-1,0)),(-45,(0,-1,0,0,0,0)),(-98,(0,-1,0,0,0,1)),(1,(0,-1,0,0,1,1)),(-1,(0,-1,0,1,0,0)),(-1,(0,-1,0,1,0,1)),(-2,(0,-1,1,0,0,1)),(-114,(0,0,-1,0,0,0))]
def typedRow830 : LPoly := [(-1,(0,0,-1,1,0,0)),(1,(0,0,0,-1,-1,0)),(-71,(0,0,0,-1,0,0)),(1,(0,0,0,0,-1,-1)),(53,(0,0,0,0,-1,0)),(-1,(0,0,0,0,0,-1)),(-7799,(0,0,0,0,0,0)),(-1,(0,0,0,0,0,1)),(43,(0,0,0,0,1,0)),(1,(0,0,0,0,1,1)),(-423,(0,0,0,1,0,0)),(-9,(0,0,0,1,1,0)),(-114,(0,0,1,0,0,0)),(-1,(0,0,1,1,0,0)),(-2,(0,1,-1,0,0,-1)),(1,(0,1,0,0,-1,-1)),(-98,(0,1,0,0,0,-1)),(-45,(0,1,0,0,0,0)),(-7,(0,1,0,0,1,0)),(-1,(0,1,0,1,0,-1))]
def typedRow831 : LPoly := [(-1,(0,1,0,1,0,0)),(1,(0,1,0,1,1,0)),(-1,(0,1,1,0,0,0)),(8,(1,-1,0,0,0,1)),(8,(1,0,-1,0,0,0)),(-1,(1,0,0,-1,-1,0)),(-53,(1,0,0,0,-1,0)),(700,(1,0,0,0,0,0)),(1,(1,0,0,0,0,1)),(60,(1,0,0,1,0,0)),(8,(1,0,1,0,0,0)),(-1,(1,1,0,0,-1,-1)),(8,(1,1,0,0,0,-1)),(45,(1,1,0,0,0,0)),(1,(1,1,0,1,0,0)),(1,(1,1,1,0,0,0))]
def typedRow832 : LPoly := (typedRow829++(typedRow830++typedRow831))
def typedRow833 : LPoly := [(8,(-1,-1,-1,0,0,0)),(120,(-1,-1,0,0,0,0)),(29,(-1,-1,0,0,0,1)),(-7,(-1,-1,0,0,1,1)),(-1,(-1,-1,0,1,1,1)),(1,(-1,-1,1,0,0,1)),(-1,(-1,0,-1,0,0,-1)),(27,(-1,0,-1,0,0,0)),(-1,(-1,0,-1,0,1,0)),(7,(-1,0,0,0,0,-1)),(1135,(-1,0,0,0,0,0)),(-107,(-1,0,0,0,1,0)),(-51,(-1,0,0,1,1,0)),(27,(-1,0,1,0,0,0)),(-1,(-1,0,1,0,1,0)),(1,(-1,1,-1,0,0,-1)),(29,(-1,1,0,0,0,-1)),(-1,(-1,1,0,1,1,0)),(-1,(0,-1,-1,0,-1,0)),(-7,(0,-1,-1,0,0,0))]
def typedRow834 : LPoly := [(-1,(0,-1,0,-1,-1,0)),(-1,(0,-1,0,-1,0,1)),(-22,(0,-1,0,0,-1,0)),(-84,(0,-1,0,0,0,0)),(-191,(0,-1,0,0,0,1)),(6,(0,-1,0,0,1,1)),(-7,(0,-1,0,1,0,0)),(-8,(0,-1,0,1,0,1)),(-1,(0,-1,0,1,1,1)),(-15,(0,-1,1,0,0,1)),(-1,(0,0,-1,-1,0,0)),(-1,(0,0,-1,0,-1,-1)),(1,(0,0,-1,0,-1,0)),(1,(0,0,-1,0,0,-1)),(-233,(0,0,-1,0,0,0)),(1,(0,0,-1,0,1,0)),(-9,(0,0,-1,1,0,0)),(9,(0,0,0,-1,-1,0)),(-161,(0,0,0,-1,0,0)),(6,(0,0,0,0,-1,-1))]
def typedRow835 : LPoly := [(107,(0,0,0,0,-1,0)),(-6,(0,0,0,0,0,-1)),(-7058,(0,0,0,0,0,0)),(-6,(0,0,0,0,0,1)),(73,(0,0,0,0,1,0)),(5,(0,0,0,0,1,1)),(-723,(0,0,0,1,0,0)),(-25,(0,0,0,1,1,0)),(-1,(0,0,0,1,1,1)),(-1,(0,0,1,-1,0,0)),(1,(0,0,1,0,-1,0)),(-233,(0,0,1,0,0,0)),(1,(0,0,1,0,0,1)),(1,(0,0,1,0,1,0)),(-1,(0,0,1,0,1,1)),(-9,(0,0,1,1,0,0)),(-15,(0,1,-1,0,0,-1)),(-1,(0,1,0,-1,0,-1)),(7,(0,1,0,0,-1,-1)),(-191,(0,1,0,0,0,-1))]
def typedRow836 : LPoly := [(-84,(0,1,0,0,0,0)),(-16,(0,1,0,0,1,0)),(-8,(0,1,0,1,0,-1)),(-7,(0,1,0,1,0,0)),(6,(0,1,0,1,1,0)),(-7,(0,1,1,0,0,0)),(-1,(0,1,1,0,1,0)),(22,(1,-1,0,0,0,1)),(1,(1,-1,0,1,0,1)),(1,(1,-1,1,0,0,1)),(-1,(1,0,-1,0,-1,0)),(20,(1,0,-1,0,0,0)),(1,(1,0,-1,1,0,0)),(-9,(1,0,0,-1,-1,0)),(-107,(1,0,0,0,-1,0)),(664,(1,0,0,0,0,0)),(6,(1,0,0,0,0,1)),(119,(1,0,0,1,0,0)),(-1,(1,0,1,0,-1,0)),(20,(1,0,1,0,0,0))]
def typedRow837 : LPoly := [(-1,(1,0,1,0,0,1)),(1,(1,0,1,1,0,0)),(1,(1,1,-1,0,0,-1)),(-7,(1,1,0,0,-1,-1)),(22,(1,1,0,0,0,-1)),(84,(1,1,0,0,0,0)),(1,(1,1,0,1,0,-1)),(7,(1,1,0,1,0,0)),(7,(1,1,1,0,0,0))]
def typedRow838 : LPoly := ((typedRow833++typedRow834)++(typedRow835++(typedRow836++typedRow837)))
def typedRow839 : LPoly := [(21,(-1,-1,-1,0,0,0)),(126,(-1,-1,0,0,0,0)),(40,(-1,-1,0,0,0,1)),(-16,(-1,-1,0,0,1,1)),(-7,(-1,-1,0,1,1,1)),(5,(-1,-1,1,0,0,1)),(-1,(-1,-1,1,0,1,1)),(-5,(-1,0,-1,0,0,-1)),(31,(-1,0,-1,0,0,0)),(-4,(-1,0,-1,0,1,0)),(-1,(-1,0,-1,1,1,0)),(16,(-1,0,0,0,0,-1)),(660,(-1,0,0,0,0,0)),(-99,(-1,0,0,0,1,0)),(-92,(-1,0,0,1,1,0)),(1,(-1,0,0,1,1,1)),(31,(-1,0,1,0,0,0)),(-4,(-1,0,1,0,1,0)),(-1,(-1,0,1,1,1,0)),(5,(-1,1,-1,0,0,-1))]
def typedRow840 : LPoly := [(40,(-1,1,0,0,0,-1)),(-5,(-1,1,0,1,1,0)),(-4,(0,-1,-1,0,-1,0)),(-15,(0,-1,-1,0,0,0)),(-1,(0,-1,-1,1,0,0)),(-5,(0,-1,0,-1,-1,0)),(-4,(0,-1,0,-1,0,1)),(-24,(0,-1,0,0,-1,0)),(-70,(0,-1,0,0,0,0)),(-169,(0,-1,0,0,0,1)),(11,(0,-1,0,0,1,1)),(-15,(0,-1,0,1,0,0)),(-18,(0,-1,0,1,0,1)),(-4,(0,-1,0,1,1,1)),(-33,(0,-1,1,0,0,1)),(1,(0,-1,1,0,1,1)),(-1,(0,-1,1,1,0,1)),(-5,(0,0,-1,-1,0,0)),(-5,(0,0,-1,0,-1,-1)),(4,(0,0,-1,0,-1,0))]
def typedRow841 : LPoly := [(4,(0,0,-1,0,0,-1)),(-211,(0,0,-1,0,0,0)),(3,(0,0,-1,0,1,0)),(-24,(0,0,-1,1,0,0)),(-1,(0,0,-1,1,1,0)),(1,(0,0,0,-1,-1,-1)),(25,(0,0,0,-1,-1,0)),(-162,(0,0,0,-1,0,0)),(12,(0,0,0,0,-1,-1)),(99,(0,0,0,0,-1,0)),(-11,(0,0,0,0,0,-1)),(-3312,(0,0,0,0,0,0)),(-11,(0,0,0,0,0,1)),(51,(0,0,0,0,1,0)),(8,(0,0,0,0,1,1)),(-1,(0,0,0,1,0,-1)),(-584,(0,0,0,1,0,0)),(-1,(0,0,0,1,0,1)),(-23,(0,0,0,1,1,0)),(-4,(0,0,0,1,1,1))]
def typedRow842 : LPoly := [(-5,(0,0,1,-1,0,0)),(4,(0,0,1,0,-1,0)),(-211,(0,0,1,0,0,0)),(4,(0,0,1,0,0,1)),(3,(0,0,1,0,1,0)),(-4,(0,0,1,0,1,1)),(-24,(0,0,1,1,0,0)),(-1,(0,0,1,1,1,0)),(1,(0,0,1,1,1,1)),(1,(0,1,-1,0,-1,-1)),(-33,(0,1,-1,0,0,-1)),(-1,(0,1,-1,1,0,-1)),(1,(0,1,0,-1,-1,-1)),(-4,(0,1,0,-1,0,-1)),(16,(0,1,0,0,-1,-1)),(-169,(0,1,0,0,0,-1)),(-70,(0,1,0,0,0,0)),(-13,(0,1,0,0,1,0)),(-18,(0,1,0,1,0,-1)),(-15,(0,1,0,1,0,0))]
def typedRow843 : LPoly := [(11,(0,1,0,1,1,0)),(-15,(0,1,1,0,0,0)),(-3,(0,1,1,0,1,0)),(-1,(0,1,1,1,0,0)),(1,(0,1,1,1,1,0)),(24,(1,-1,0,0,0,1)),(4,(1,-1,0,1,0,1)),(4,(1,-1,1,0,0,1)),(-4,(1,0,-1,0,-1,0)),(17,(1,0,-1,0,0,0)),(4,(1,0,-1,1,0,0)),(-25,(1,0,0,-1,-1,0)),(-99,(1,0,0,0,-1,0)),(298,(1,0,0,0,0,0)),(11,(1,0,0,0,0,1)),(96,(1,0,0,1,0,0)),(1,(1,0,0,1,0,1)),(-4,(1,0,1,0,-1,0)),(17,(1,0,1,0,0,0)),(-4,(1,0,1,0,0,1))]
def typedRow844 : LPoly := [(4,(1,0,1,1,0,0)),(-1,(1,1,-1,0,-1,-1)),(4,(1,1,-1,0,0,-1)),(-1,(1,1,0,-1,-1,-1)),(-16,(1,1,0,0,-1,-1)),(24,(1,1,0,0,0,-1)),(70,(1,1,0,0,0,0)),(4,(1,1,0,1,0,-1)),(15,(1,1,0,1,0,0)),(15,(1,1,1,0,0,0)),(1,(1,1,1,1,0,0))]
def typedRow845 : LPoly := ((typedRow839++(typedRow840++typedRow841))++(typedRow842++(typedRow843++typedRow844)))
def typedRow846 : LPoly := [(20,(-1,-1,-1,0,0,0)),(56,(-1,-1,0,0,0,0)),(22,(-1,-1,0,0,0,1)),(-13,(-1,-1,0,0,1,1)),(-14,(-1,-1,0,1,1,1)),(6,(-1,-1,1,0,0,1)),(-3,(-1,-1,1,0,1,1)),(-1,(-1,-1,1,1,1,1)),(-6,(-1,0,-1,0,0,-1)),(12,(-1,0,-1,0,0,0)),(-4,(-1,0,-1,0,1,0)),(-4,(-1,0,-1,1,1,0)),(13,(-1,0,0,0,0,-1)),(167,(-1,0,0,0,0,0)),(-38,(-1,0,0,0,1,0)),(-65,(-1,0,0,1,1,0)),(2,(-1,0,0,1,1,1)),(12,(-1,0,1,0,0,0)),(-4,(-1,0,1,0,1,0)),(-4,(-1,0,1,1,1,0))]
def typedRow847 : LPoly := [(-1,(-1,0,1,1,1,1)),(6,(-1,1,-1,0,0,-1)),(22,(-1,1,0,0,0,-1)),(-6,(-1,1,0,1,1,0)),(-1,(-1,1,1,1,1,0)),(-1,(0,-1,-1,-1,-1,0)),(-4,(0,-1,-1,0,-1,0)),(-10,(0,-1,-1,0,0,0)),(-3,(0,-1,-1,1,0,0)),(-6,(0,-1,0,-1,-1,0)),(-3,(0,-1,0,-1,0,1)),(-9,(0,-1,0,0,-1,0)),(-21,(0,-1,0,0,0,0)),(-58,(0,-1,0,0,0,1)),(6,(0,-1,0,0,1,1)),(-10,(0,-1,0,1,0,0)),(-10,(0,-1,0,1,0,1)),(-3,(0,-1,0,1,1,1)),(-1,(0,-1,1,-1,0,1)),(-20,(0,-1,1,0,0,1))]
def typedRow848 : LPoly := [(2,(0,-1,1,0,1,1)),(-4,(0,-1,1,1,0,1)),(-1,(0,-1,1,1,1,1)),(-1,(0,0,-1,-1,-1,-1)),(1,(0,0,-1,-1,-1,0)),(-5,(0,0,-1,-1,0,0)),(-7,(0,0,-1,0,-1,-1)),(4,(0,0,-1,0,-1,0)),(3,(0,0,-1,0,0,-1)),(-73,(0,0,-1,0,0,0)),(2,(0,0,-1,0,1,0)),(1,(0,0,-1,1,0,-1)),(-18,(0,0,-1,1,0,0)),(-1,(0,0,-1,1,1,0)),(3,(0,0,0,-1,-1,-1)),(23,(0,0,0,-1,-1,0)),(-63,(0,0,0,-1,0,0)),(9,(0,0,0,0,-1,-1)),(38,(0,0,0,0,-1,0)),(-6,(0,0,0,0,0,-1))]
def typedRow849 : LPoly := [(-663,(0,0,0,0,0,0)),(-6,(0,0,0,0,0,1)),(10,(0,0,0,0,1,0)),(4,(0,0,0,0,1,1)),(-2,(0,0,0,1,0,-1)),(-187,(0,0,0,1,0,0)),(-2,(0,0,0,1,0,1)),(-5,(0,0,0,1,1,0)),(-4,(0,0,0,1,1,1)),(1,(0,0,1,-1,-1,0)),(-5,(0,0,1,-1,0,0)),(4,(0,0,1,0,-1,0)),(-73,(0,0,1,0,0,0)),(3,(0,0,1,0,0,1)),(2,(0,0,1,0,1,0)),(-4,(0,0,1,0,1,1)),(-18,(0,0,1,1,0,0)),(1,(0,0,1,1,0,1)),(-1,(0,0,1,1,1,0)),(3,(0,0,1,1,1,1))]
def typedRow850 : LPoly := [(-1,(0,1,-1,-1,0,-1)),(3,(0,1,-1,0,-1,-1)),(-20,(0,1,-1,0,0,-1)),(-4,(0,1,-1,1,0,-1)),(4,(0,1,0,-1,-1,-1)),(-3,(0,1,0,-1,0,-1)),(13,(0,1,0,0,-1,-1)),(-58,(0,1,0,0,0,-1)),(-21,(0,1,0,0,0,0)),(-2,(0,1,0,0,1,0)),(-10,(0,1,0,1,0,-1)),(-10,(0,1,0,1,0,0)),(7,(0,1,0,1,1,0)),(-10,(0,1,1,0,0,0)),(-2,(0,1,1,0,1,0)),(-3,(0,1,1,1,0,0)),(2,(0,1,1,1,1,0)),(9,(1,-1,0,0,0,1)),(3,(1,-1,0,1,0,1)),(3,(1,-1,1,0,0,1))]
def typedRow851 : LPoly := [(1,(1,-1,1,1,0,1)),(-1,(1,0,-1,-1,-1,0)),(-4,(1,0,-1,0,-1,0)),(4,(1,0,-1,0,0,0)),(2,(1,0,-1,1,0,0)),(-23,(1,0,0,-1,-1,0)),(-38,(1,0,0,0,-1,0)),(48,(1,0,0,0,0,0)),(6,(1,0,0,0,0,1)),(25,(1,0,0,1,0,0)),(2,(1,0,0,1,0,1)),(-1,(1,0,1,-1,-1,0)),(-4,(1,0,1,0,-1,0)),(4,(1,0,1,0,0,0)),(-3,(1,0,1,0,0,1)),(2,(1,0,1,1,0,0)),(-1,(1,0,1,1,0,1)),(-3,(1,1,-1,0,-1,-1)),(3,(1,1,-1,0,0,-1)),(1,(1,1,-1,1,0,-1))]
def typedRow852 : LPoly := [(-4,(1,1,0,-1,-1,-1)),(-13,(1,1,0,0,-1,-1)),(9,(1,1,0,0,0,-1)),(21,(1,1,0,0,0,0)),(3,(1,1,0,1,0,-1)),(10,(1,1,0,1,0,0)),(10,(1,1,1,0,0,0)),(3,(1,1,1,1,0,0))]
def typedRow853 : LPoly := ((typedRow846++(typedRow847++typedRow848))++((typedRow849++typedRow850)++(typedRow851++typedRow852)))
def typedRow854 : LPoly := [(5,(-1,-1,-1,0,0,0)),(7,(-1,-1,0,0,0,0)),(3,(-1,-1,0,0,0,1)),(-3,(-1,-1,0,0,1,1)),(-7,(-1,-1,0,1,1,1)),(1,(-1,-1,1,0,0,1)),(-1,(-1,-1,1,0,1,1)),(-3,(-1,-1,1,1,1,1)),(-1,(-1,0,-1,0,0,-1)),(1,(-1,0,-1,0,0,0)),(-1,(-1,0,-1,0,1,0)),(-3,(-1,0,-1,1,1,0)),(2,(-1,0,0,0,0,-1)),(13,(-1,0,0,0,0,0)),(-5,(-1,0,0,0,1,0)),(-12,(-1,0,0,1,1,0)),(1,(-1,0,1,0,0,0)),(-1,(-1,0,1,0,1,0)),(-3,(-1,0,1,1,1,0)),(-1,(-1,0,1,1,1,1))]
def typedRow855 : LPoly := [(1,(-1,1,-1,0,0,-1)),(3,(-1,1,0,0,0,-1)),(-1,(-1,1,0,1,1,0)),(-1,(-1,1,1,1,1,0)),(-1,(0,-1,-1,-1,-1,0)),(-1,(0,-1,-1,0,-1,0)),(-1,(0,-1,-1,0,0,0)),(-1,(0,-1,-1,1,0,0)),(-1,(0,-1,0,-1,-1,0)),(-1,(0,-1,0,0,-1,0)),(-1,(0,-1,0,0,0,0)),(-3,(0,-1,0,0,0,1)),(-1,(0,-1,0,1,0,0)),(-1,(0,-1,1,0,0,1)),(-2,(0,0,-1,-1,-1,-1)),(1,(0,0,-1,-1,-1,0)),(-1,(0,0,-1,-1,0,0)),(-2,(0,0,-1,0,-1,-1)),(1,(0,0,-1,0,-1,0)),(-5,(0,0,-1,0,0,0))]
def typedRow856 : LPoly := [(-3,(0,0,-1,1,0,0)),(2,(0,0,0,-1,-1,-1)),(5,(0,0,0,-1,-1,0)),(-6,(0,0,0,-1,0,0)),(2,(0,0,0,0,-1,-1)),(5,(0,0,0,0,-1,0)),(-34,(0,0,0,0,0,0)),(-15,(0,0,0,1,0,0)),(1,(0,0,1,-1,-1,0)),(-1,(0,0,1,-1,0,0)),(1,(0,0,1,0,-1,0)),(-5,(0,0,1,0,0,0)),(-3,(0,0,1,1,0,0)),(1,(0,0,1,1,1,1)),(1,(0,1,-1,-1,-1,-1)),(1,(0,1,-1,0,-1,-1)),(-1,(0,1,-1,0,0,-1)),(3,(0,1,0,-1,-1,-1)),(3,(0,1,0,0,-1,-1)),(-3,(0,1,0,0,0,-1))]
def typedRow857 : LPoly := [(-1,(0,1,0,0,0,0)),(-1,(0,1,0,1,0,0)),(1,(0,1,0,1,1,0)),(-1,(0,1,1,0,0,0)),(-1,(0,1,1,1,0,0)),(1,(0,1,1,1,1,0)),(-1,(1,0,-1,-1,-1,0)),(-1,(1,0,-1,0,-1,0)),(-5,(1,0,0,-1,-1,0)),(-5,(1,0,0,0,-1,0)),(1,(1,0,0,0,0,0)),(1,(1,0,0,1,0,0)),(-1,(1,0,1,-1,-1,0)),(-1,(1,0,1,0,-1,0)),(-1,(1,1,-1,-1,-1,-1)),(-1,(1,1,-1,0,-1,-1)),(-3,(1,1,0,-1,-1,-1)),(-3,(1,1,0,0,-1,-1)),(1,(1,1,0,0,0,0)),(1,(1,1,0,1,0,0))]
def typedRow858 : LPoly := [(1,(1,1,1,0,0,0)),(1,(1,1,1,1,0,0))]
def typedRow859 : LPoly := ((typedRow854++typedRow855)++(typedRow856++(typedRow857++typedRow858)))
def SixDet13RootSum2Val : UPoly := [(2,typedRow822),(3,typedRow823),(4,typedRow824),(5,typedRow825),(6,typedRow828),(7,typedRow832),(8,typedRow838),(9,typedRow845),(10,typedRow853),(11,typedRow859)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet13RootSum2Eq : addUP SixDet13RootTerm2Val SixDet13RootSum3Val = SixDet13RootSum2Val := by decide +kernel

def typedRow860 : LPoly := [(-3,(0,0,0,0,0,0))]
def typedRow861 : LPoly := [(1,(-1,0,0,0,0,0)),(-65,(0,0,0,0,0,0)),(1,(1,0,0,0,0,0))]
def typedRow862 : LPoly := [(17,(-1,0,0,0,0,0)),(-1,(0,0,0,-1,0,0)),(-578,(0,0,0,0,0,0)),(-1,(0,0,0,1,0,0)),(17,(1,0,0,0,0,0))]
def typedRow863 : LPoly := [(1,(-1,-1,0,0,0,0)),(1,(-1,0,0,-1,0,0)),(114,(-1,0,0,0,0,0)),(-2,(-1,0,0,0,1,0)),(-2,(0,-1,0,0,0,0)),(-3,(0,-1,0,0,0,1)),(-3,(0,0,-1,0,0,0)),(-18,(0,0,0,-1,0,0)),(1,(0,0,0,0,-1,0)),(-2736,(0,0,0,0,0,0)),(1,(0,0,0,0,1,0)),(-18,(0,0,0,1,0,0)),(-3,(0,0,1,0,0,0)),(-3,(0,1,0,0,0,-1)),(-2,(0,1,0,0,0,0)),(-2,(1,0,0,0,-1,0)),(114,(1,0,0,0,0,0)),(1,(1,0,0,1,0,0)),(1,(1,1,0,0,0,0))]
def typedRow864 : LPoly := [(11,(-1,-1,0,0,0,0)),(1,(-1,-1,0,0,0,1)),(1,(-1,0,-1,0,0,0)),(13,(-1,0,0,-1,0,0)),(386,(-1,0,0,0,0,0)),(-24,(-1,0,0,0,1,0)),(-1,(-1,0,0,1,1,0)),(1,(-1,0,1,0,0,0)),(1,(-1,1,0,0,0,-1)),(-1,(0,-1,0,0,-1,0)),(-22,(0,-1,0,0,0,0)),(-35,(0,-1,0,0,0,1)),(-38,(0,0,-1,0,0,0)),(-1,(0,0,0,-1,-1,0)),(-125,(0,0,0,-1,0,0)),(11,(0,0,0,0,-1,0)),(-7474,(0,0,0,0,0,0)),(11,(0,0,0,0,1,0)),(-125,(0,0,0,1,0,0)),(-1,(0,0,0,1,1,0))]
def typedRow865 : LPoly := [(-38,(0,0,1,0,0,0)),(-35,(0,1,0,0,0,-1)),(-22,(0,1,0,0,0,0)),(-1,(0,1,0,0,1,0)),(1,(1,-1,0,0,0,1)),(1,(1,0,-1,0,0,0)),(-1,(1,0,0,-1,-1,0)),(-24,(1,0,0,0,-1,0)),(386,(1,0,0,0,0,0)),(13,(1,0,0,1,0,0)),(1,(1,0,1,0,0,0)),(1,(1,1,0,0,0,-1)),(11,(1,1,0,0,0,0))]
def typedRow866 : LPoly := (typedRow864++typedRow865)
def typedRow867 : LPoly := [(1,(-1,-1,-1,0,0,0)),(1,(-1,-1,0,-1,0,0)),(45,(-1,-1,0,0,0,0)),(8,(-1,-1,0,0,0,1)),(-2,(-1,-1,0,0,1,1)),(8,(-1,0,-1,0,0,0)),(60,(-1,0,0,-1,0,0)),(1,(-1,0,0,0,0,-1)),(700,(-1,0,0,0,0,0)),(-106,(-1,0,0,0,1,0)),(-12,(-1,0,0,1,1,0)),(8,(-1,0,1,0,0,0)),(8,(-1,1,0,0,0,-1)),(-1,(-1,1,0,0,1,0)),(-2,(0,-1,-1,0,0,0)),(1,(0,-1,0,-1,-1,0)),(-1,(0,-1,0,-1,0,0)),(-1,(0,-1,0,-1,0,1)),(-7,(0,-1,0,0,-1,0)),(-89,(0,-1,0,0,0,0))]
def typedRow868 : LPoly := [(-151,(0,-1,0,0,0,1)),(1,(0,-1,0,0,1,1)),(-1,(0,-1,0,1,0,0)),(-1,(0,-1,0,1,0,1)),(-3,(0,-1,1,0,0,1)),(-1,(0,0,-1,-1,0,0)),(-175,(0,0,-1,0,0,0)),(-1,(0,0,-1,1,0,0)),(-9,(0,0,0,-1,-1,0)),(-423,(0,0,0,-1,0,0)),(1,(0,0,0,0,-1,-1)),(43,(0,0,0,0,-1,0)),(-2,(0,0,0,0,0,-1)),(-11942,(0,0,0,0,0,0)),(-2,(0,0,0,0,0,1)),(43,(0,0,0,0,1,0)),(1,(0,0,0,0,1,1)),(-423,(0,0,0,1,0,0)),(-9,(0,0,0,1,1,0)),(-1,(0,0,1,-1,0,0))]
def typedRow869 : LPoly := [(-175,(0,0,1,0,0,0)),(-1,(0,0,1,1,0,0)),(-3,(0,1,-1,0,0,-1)),(-1,(0,1,0,-1,0,-1)),(-1,(0,1,0,-1,0,0)),(1,(0,1,0,0,-1,-1)),(-151,(0,1,0,0,0,-1)),(-89,(0,1,0,0,0,0)),(-7,(0,1,0,0,1,0)),(-1,(0,1,0,1,0,-1)),(-1,(0,1,0,1,0,0)),(1,(0,1,0,1,1,0)),(-2,(0,1,1,0,0,0)),(-1,(1,-1,0,0,-1,0)),(8,(1,-1,0,0,0,1)),(8,(1,0,-1,0,0,0)),(-12,(1,0,0,-1,-1,0)),(-106,(1,0,0,0,-1,0)),(700,(1,0,0,0,0,0)),(1,(1,0,0,0,0,1))]
def typedRow870 : LPoly := [(60,(1,0,0,1,0,0)),(8,(1,0,1,0,0,0)),(-2,(1,1,0,0,-1,-1)),(8,(1,1,0,0,0,-1)),(45,(1,1,0,0,0,0)),(1,(1,1,0,1,0,0)),(1,(1,1,1,0,0,0))]
def typedRow871 : LPoly := ((typedRow867++typedRow868)++(typedRow869++typedRow870))
def typedRow872 : LPoly := [(7,(-1,-1,-1,0,0,0)),(7,(-1,-1,0,-1,0,0)),(1,(-1,-1,0,-1,0,1)),(84,(-1,-1,0,0,0,0)),(22,(-1,-1,0,0,0,1)),(-14,(-1,-1,0,0,1,1)),(-1,(-1,-1,0,1,1,1)),(1,(-1,-1,1,0,0,1)),(1,(-1,0,-1,-1,0,0)),(-1,(-1,0,-1,0,0,-1)),(20,(-1,0,-1,0,0,0)),(-2,(-1,0,-1,0,1,0)),(119,(-1,0,0,-1,0,0)),(6,(-1,0,0,0,0,-1)),(664,(-1,0,0,0,0,0)),(-216,(-1,0,0,0,1,0)),(1,(-1,0,0,0,1,1)),(-51,(-1,0,0,1,1,0)),(1,(-1,0,1,-1,0,0)),(20,(-1,0,1,0,0,0))]
def typedRow873 : LPoly := [(-2,(-1,0,1,0,1,0)),(1,(-1,1,-1,0,0,-1)),(1,(-1,1,0,-1,0,-1)),(22,(-1,1,0,0,0,-1)),(-6,(-1,1,0,0,1,0)),(-1,(-1,1,0,1,1,0)),(-1,(0,-1,-1,0,-1,0)),(-14,(0,-1,-1,0,0,0)),(6,(0,-1,0,-1,-1,0)),(-7,(0,-1,0,-1,0,0)),(-8,(0,-1,0,-1,0,1)),(-16,(0,-1,0,0,-1,0)),(-162,(0,-1,0,0,0,0)),(-297,(0,-1,0,0,0,1)),(6,(0,-1,0,0,1,1)),(-7,(0,-1,0,1,0,0)),(-8,(0,-1,0,1,0,1)),(-1,(0,-1,0,1,1,1)),(-23,(0,-1,1,0,0,1)),(-9,(0,0,-1,-1,0,0))]
def typedRow874 : LPoly := [(-1,(0,0,-1,0,-1,-1)),(1,(0,0,-1,0,-1,0)),(2,(0,0,-1,0,0,-1)),(-360,(0,0,-1,0,0,0)),(1,(0,0,-1,0,1,0)),(-9,(0,0,-1,1,0,0)),(-1,(0,0,0,-1,-1,-1)),(-25,(0,0,0,-1,-1,0)),(-723,(0,0,0,-1,0,0)),(5,(0,0,0,0,-1,-1)),(73,(0,0,0,0,-1,0)),(-12,(0,0,0,0,0,-1)),(-10805,(0,0,0,0,0,0)),(-12,(0,0,0,0,0,1)),(73,(0,0,0,0,1,0)),(5,(0,0,0,0,1,1)),(-723,(0,0,0,1,0,0)),(-25,(0,0,0,1,1,0)),(-1,(0,0,0,1,1,1)),(-9,(0,0,1,-1,0,0))]
def typedRow875 : LPoly := [(1,(0,0,1,0,-1,0)),(-360,(0,0,1,0,0,0)),(2,(0,0,1,0,0,1)),(1,(0,0,1,0,1,0)),(-1,(0,0,1,0,1,1)),(-9,(0,0,1,1,0,0)),(-23,(0,1,-1,0,0,-1)),(-1,(0,1,0,-1,-1,-1)),(-8,(0,1,0,-1,0,-1)),(-7,(0,1,0,-1,0,0)),(6,(0,1,0,0,-1,-1)),(-297,(0,1,0,0,0,-1)),(-162,(0,1,0,0,0,0)),(-16,(0,1,0,0,1,0)),(-8,(0,1,0,1,0,-1)),(-7,(0,1,0,1,0,0)),(6,(0,1,0,1,1,0)),(-14,(0,1,1,0,0,0)),(-1,(0,1,1,0,1,0)),(-1,(1,-1,0,-1,-1,0))]
def typedRow876 : LPoly := [(-6,(1,-1,0,0,-1,0)),(22,(1,-1,0,0,0,1)),(1,(1,-1,0,1,0,1)),(1,(1,-1,1,0,0,1)),(-2,(1,0,-1,0,-1,0)),(20,(1,0,-1,0,0,0)),(1,(1,0,-1,1,0,0)),(-51,(1,0,0,-1,-1,0)),(1,(1,0,0,0,-1,-1)),(-216,(1,0,0,0,-1,0)),(664,(1,0,0,0,0,0)),(6,(1,0,0,0,0,1)),(119,(1,0,0,1,0,0)),(-2,(1,0,1,0,-1,0)),(20,(1,0,1,0,0,0)),(-1,(1,0,1,0,0,1)),(1,(1,0,1,1,0,0)),(1,(1,1,-1,0,0,-1)),(-1,(1,1,0,-1,-1,-1)),(-14,(1,1,0,0,-1,-1))]
def typedRow877 : LPoly := [(22,(1,1,0,0,0,-1)),(84,(1,1,0,0,0,0)),(1,(1,1,0,1,0,-1)),(7,(1,1,0,1,0,0)),(7,(1,1,1,0,0,0))]
def typedRow878 : LPoly := ((typedRow872++(typedRow873++typedRow874))++(typedRow875++(typedRow876++typedRow877)))
def typedRow879 : LPoly := [(1,(-1,-1,-1,-1,0,0)),(15,(-1,-1,-1,0,0,0)),(15,(-1,-1,0,-1,0,0)),(4,(-1,-1,0,-1,0,1)),(70,(-1,-1,0,0,0,0)),(24,(-1,-1,0,0,0,1)),(-32,(-1,-1,0,0,1,1)),(-7,(-1,-1,0,1,1,1)),(4,(-1,-1,1,0,0,1)),(-2,(-1,-1,1,0,1,1)),(4,(-1,0,-1,-1,0,0)),(-4,(-1,0,-1,0,0,-1)),(17,(-1,0,-1,0,0,0)),(-8,(-1,0,-1,0,1,0)),(-1,(-1,0,-1,1,1,0)),(1,(-1,0,0,-1,0,-1)),(96,(-1,0,0,-1,0,0)),(11,(-1,0,0,0,0,-1)),(298,(-1,0,0,0,0,0)),(-208,(-1,0,0,0,1,0))]
def typedRow880 : LPoly := [(3,(-1,0,0,0,1,1)),(-92,(-1,0,0,1,1,0)),(1,(-1,0,0,1,1,1)),(4,(-1,0,1,-1,0,0)),(17,(-1,0,1,0,0,0)),(-8,(-1,0,1,0,1,0)),(-1,(-1,0,1,0,1,1)),(-1,(-1,0,1,1,1,0)),(4,(-1,1,-1,0,0,-1)),(4,(-1,1,0,-1,0,-1)),(24,(-1,1,0,0,0,-1)),(-11,(-1,1,0,0,1,0)),(-5,(-1,1,0,1,1,0)),(-1,(-1,1,1,0,1,0)),(1,(0,-1,-1,-1,-1,0)),(-1,(0,-1,-1,-1,0,0)),(-3,(0,-1,-1,0,-1,0)),(-29,(0,-1,-1,0,0,0)),(-1,(0,-1,-1,1,0,0)),(11,(0,-1,0,-1,-1,0))]
def typedRow881 : LPoly := [(-15,(0,-1,0,-1,0,0)),(-18,(0,-1,0,-1,0,1)),(-13,(0,-1,0,0,-1,0)),(-130,(0,-1,0,0,0,0)),(-265,(0,-1,0,0,0,1)),(11,(0,-1,0,0,1,1)),(-15,(0,-1,0,1,0,0)),(-18,(0,-1,0,1,0,1)),(-4,(0,-1,0,1,1,1)),(-1,(0,-1,1,-1,0,1)),(-52,(0,-1,1,0,0,1)),(1,(0,-1,1,0,1,1)),(-1,(0,-1,1,1,0,1)),(1,(0,0,-1,-1,-1,-1)),(-1,(0,0,-1,-1,-1,0)),(-24,(0,0,-1,-1,0,0)),(-4,(0,0,-1,0,-1,-1)),(3,(0,0,-1,0,-1,0)),(8,(0,0,-1,0,0,-1)),(-328,(0,0,-1,0,0,0))]
def typedRow882 : LPoly := [(3,(0,0,-1,0,1,0)),(-24,(0,0,-1,1,0,0)),(-1,(0,0,-1,1,1,0)),(-4,(0,0,0,-1,-1,-1)),(-23,(0,0,0,-1,-1,0)),(-1,(0,0,0,-1,0,-1)),(-584,(0,0,0,-1,0,0)),(-1,(0,0,0,-1,0,1)),(8,(0,0,0,0,-1,-1)),(51,(0,0,0,0,-1,0)),(-21,(0,0,0,0,0,-1)),(-5092,(0,0,0,0,0,0)),(-21,(0,0,0,0,0,1)),(51,(0,0,0,0,1,0)),(8,(0,0,0,0,1,1)),(-1,(0,0,0,1,0,-1)),(-584,(0,0,0,1,0,0)),(-1,(0,0,0,1,0,1)),(-23,(0,0,0,1,1,0)),(-4,(0,0,0,1,1,1))]
def typedRow883 : LPoly := [(-1,(0,0,1,-1,-1,0)),(-24,(0,0,1,-1,0,0)),(3,(0,0,1,0,-1,0)),(-328,(0,0,1,0,0,0)),(8,(0,0,1,0,0,1)),(3,(0,0,1,0,1,0)),(-4,(0,0,1,0,1,1)),(-24,(0,0,1,1,0,0)),(-1,(0,0,1,1,1,0)),(1,(0,0,1,1,1,1)),(-1,(0,1,-1,-1,0,-1)),(1,(0,1,-1,0,-1,-1)),(-52,(0,1,-1,0,0,-1)),(-1,(0,1,-1,1,0,-1)),(-4,(0,1,0,-1,-1,-1)),(-18,(0,1,0,-1,0,-1)),(-15,(0,1,0,-1,0,0)),(11,(0,1,0,0,-1,-1)),(-265,(0,1,0,0,0,-1)),(-130,(0,1,0,0,0,0))]
def typedRow884 : LPoly := [(-13,(0,1,0,0,1,0)),(-18,(0,1,0,1,0,-1)),(-15,(0,1,0,1,0,0)),(11,(0,1,0,1,1,0)),(-1,(0,1,1,-1,0,0)),(-29,(0,1,1,0,0,0)),(-3,(0,1,1,0,1,0)),(-1,(0,1,1,1,0,0)),(1,(0,1,1,1,1,0)),(-1,(1,-1,-1,0,-1,0)),(-5,(1,-1,0,-1,-1,0)),(-11,(1,-1,0,0,-1,0)),(24,(1,-1,0,0,0,1)),(4,(1,-1,0,1,0,1)),(4,(1,-1,1,0,0,1)),(-1,(1,0,-1,-1,-1,0)),(-1,(1,0,-1,0,-1,-1)),(-8,(1,0,-1,0,-1,0)),(17,(1,0,-1,0,0,0)),(4,(1,0,-1,1,0,0))]
def typedRow885 : LPoly := [(1,(1,0,0,-1,-1,-1)),(-92,(1,0,0,-1,-1,0)),(3,(1,0,0,0,-1,-1)),(-208,(1,0,0,0,-1,0)),(298,(1,0,0,0,0,0)),(11,(1,0,0,0,0,1)),(96,(1,0,0,1,0,0)),(1,(1,0,0,1,0,1)),(-1,(1,0,1,-1,-1,0)),(-8,(1,0,1,0,-1,0)),(17,(1,0,1,0,0,0)),(-4,(1,0,1,0,0,1)),(4,(1,0,1,1,0,0)),(-2,(1,1,-1,0,-1,-1)),(4,(1,1,-1,0,0,-1)),(-7,(1,1,0,-1,-1,-1)),(-32,(1,1,0,0,-1,-1)),(24,(1,1,0,0,0,-1)),(70,(1,1,0,0,0,0)),(4,(1,1,0,1,0,-1))]
def typedRow886 : LPoly := [(15,(1,1,0,1,0,0)),(15,(1,1,1,0,0,0)),(1,(1,1,1,1,0,0))]
def typedRow887 : LPoly := (((typedRow879++typedRow880)++(typedRow881++typedRow882))++((typedRow883++typedRow884)++(typedRow885++typedRow886)))
def typedRow888 : LPoly := [(3,(-1,-1,-1,-1,0,0)),(10,(-1,-1,-1,0,0,0)),(10,(-1,-1,0,-1,0,0)),(3,(-1,-1,0,-1,0,1)),(21,(-1,-1,0,0,0,0)),(9,(-1,-1,0,0,0,1)),(-27,(-1,-1,0,0,1,1)),(-14,(-1,-1,0,1,1,1)),(1,(-1,-1,1,-1,0,1)),(3,(-1,-1,1,0,0,1)),(-6,(-1,-1,1,0,1,1)),(-1,(-1,-1,1,1,1,1)),(-1,(-1,0,-1,-1,0,-1)),(2,(-1,0,-1,-1,0,0)),(-3,(-1,0,-1,0,0,-1)),(4,(-1,0,-1,0,0,0)),(-9,(-1,0,-1,0,1,0)),(-4,(-1,0,-1,1,1,0)),(2,(-1,0,0,-1,0,-1)),(25,(-1,0,0,-1,0,0))]
def typedRow889 : LPoly := [(6,(-1,0,0,0,0,-1)),(48,(-1,0,0,0,0,0)),(-87,(-1,0,0,0,1,0)),(2,(-1,0,0,0,1,1)),(-65,(-1,0,0,1,1,0)),(2,(-1,0,0,1,1,1)),(2,(-1,0,1,-1,0,0)),(4,(-1,0,1,0,0,0)),(-9,(-1,0,1,0,1,0)),(-2,(-1,0,1,0,1,1)),(-4,(-1,0,1,1,1,0)),(-1,(-1,0,1,1,1,1)),(1,(-1,1,-1,-1,0,-1)),(3,(-1,1,-1,0,0,-1)),(3,(-1,1,0,-1,0,-1)),(9,(-1,1,0,0,0,-1)),(-7,(-1,1,0,0,1,0)),(-6,(-1,1,0,1,1,0)),(-2,(-1,1,1,0,1,0)),(-1,(-1,1,1,1,1,0))]
def typedRow890 : LPoly := [(2,(0,-1,-1,-1,-1,0)),(-3,(0,-1,-1,-1,0,0)),(-2,(0,-1,-1,0,-1,0)),(-18,(0,-1,-1,0,0,0)),(-3,(0,-1,-1,1,0,0)),(7,(0,-1,0,-1,-1,0)),(-10,(0,-1,0,-1,0,0)),(-10,(0,-1,0,-1,0,1)),(-2,(0,-1,0,0,-1,0)),(-38,(0,-1,0,0,0,0)),(-94,(0,-1,0,0,0,1)),(6,(0,-1,0,0,1,1)),(-10,(0,-1,0,1,0,0)),(-10,(0,-1,0,1,0,1)),(-3,(0,-1,0,1,1,1)),(-4,(0,-1,1,-1,0,1)),(-33,(0,-1,1,0,0,1)),(2,(0,-1,1,0,1,1)),(-4,(0,-1,1,1,0,1)),(-1,(0,-1,1,1,1,1))]
def typedRow891 : LPoly := [(3,(0,0,-1,-1,-1,-1)),(-1,(0,0,-1,-1,-1,0)),(1,(0,0,-1,-1,0,-1)),(-18,(0,0,-1,-1,0,0)),(-4,(0,0,-1,0,-1,-1)),(2,(0,0,-1,0,-1,0)),(5,(0,0,-1,0,0,-1)),(-116,(0,0,-1,0,0,0)),(2,(0,0,-1,0,1,0)),(1,(0,0,-1,1,0,-1)),(-18,(0,0,-1,1,0,0)),(-1,(0,0,-1,1,1,0)),(-4,(0,0,0,-1,-1,-1)),(-5,(0,0,0,-1,-1,0)),(-2,(0,0,0,-1,0,-1)),(-187,(0,0,0,-1,0,0)),(-2,(0,0,0,-1,0,1)),(4,(0,0,0,0,-1,-1)),(10,(0,0,0,0,-1,0)),(-10,(0,0,0,0,0,-1))]
def typedRow892 : LPoly := [(-1042,(0,0,0,0,0,0)),(-10,(0,0,0,0,0,1)),(10,(0,0,0,0,1,0)),(4,(0,0,0,0,1,1)),(-2,(0,0,0,1,0,-1)),(-187,(0,0,0,1,0,0)),(-2,(0,0,0,1,0,1)),(-5,(0,0,0,1,1,0)),(-4,(0,0,0,1,1,1)),(-1,(0,0,1,-1,-1,0)),(-18,(0,0,1,-1,0,0)),(1,(0,0,1,-1,0,1)),(2,(0,0,1,0,-1,0)),(-116,(0,0,1,0,0,0)),(5,(0,0,1,0,0,1)),(2,(0,0,1,0,1,0)),(-4,(0,0,1,0,1,1)),(-18,(0,0,1,1,0,0)),(1,(0,0,1,1,0,1)),(-1,(0,0,1,1,1,0))]
def typedRow893 : LPoly := [(3,(0,0,1,1,1,1)),(-1,(0,1,-1,-1,-1,-1)),(-4,(0,1,-1,-1,0,-1)),(2,(0,1,-1,0,-1,-1)),(-33,(0,1,-1,0,0,-1)),(-4,(0,1,-1,1,0,-1)),(-3,(0,1,0,-1,-1,-1)),(-10,(0,1,0,-1,0,-1)),(-10,(0,1,0,-1,0,0)),(6,(0,1,0,0,-1,-1)),(-94,(0,1,0,0,0,-1)),(-38,(0,1,0,0,0,0)),(-2,(0,1,0,0,1,0)),(-10,(0,1,0,1,0,-1)),(-10,(0,1,0,1,0,0)),(7,(0,1,0,1,1,0)),(-3,(0,1,1,-1,0,0)),(-18,(0,1,1,0,0,0)),(-2,(0,1,1,0,1,0)),(-3,(0,1,1,1,0,0))]
def typedRow894 : LPoly := [(2,(0,1,1,1,1,0)),(-1,(1,-1,-1,-1,-1,0)),(-2,(1,-1,-1,0,-1,0)),(-6,(1,-1,0,-1,-1,0)),(-7,(1,-1,0,0,-1,0)),(9,(1,-1,0,0,0,1)),(3,(1,-1,0,1,0,1)),(3,(1,-1,1,0,0,1)),(1,(1,-1,1,1,0,1)),(-1,(1,0,-1,-1,-1,-1)),(-4,(1,0,-1,-1,-1,0)),(-2,(1,0,-1,0,-1,-1)),(-9,(1,0,-1,0,-1,0)),(4,(1,0,-1,0,0,0)),(2,(1,0,-1,1,0,0)),(2,(1,0,0,-1,-1,-1)),(-65,(1,0,0,-1,-1,0)),(2,(1,0,0,0,-1,-1)),(-87,(1,0,0,0,-1,0)),(48,(1,0,0,0,0,0))]
def typedRow895 : LPoly := [(6,(1,0,0,0,0,1)),(25,(1,0,0,1,0,0)),(2,(1,0,0,1,0,1)),(-4,(1,0,1,-1,-1,0)),(-9,(1,0,1,0,-1,0)),(4,(1,0,1,0,0,0)),(-3,(1,0,1,0,0,1)),(2,(1,0,1,1,0,0)),(-1,(1,0,1,1,0,1)),(-1,(1,1,-1,-1,-1,-1)),(-6,(1,1,-1,0,-1,-1)),(3,(1,1,-1,0,0,-1)),(1,(1,1,-1,1,0,-1)),(-14,(1,1,0,-1,-1,-1)),(-27,(1,1,0,0,-1,-1)),(9,(1,1,0,0,0,-1)),(21,(1,1,0,0,0,0)),(3,(1,1,0,1,0,-1)),(10,(1,1,0,1,0,0)),(10,(1,1,1,0,0,0))]
def typedRow896 : LPoly := [(3,(1,1,1,1,0,0))]
def typedRow897 : LPoly := (((typedRow888++typedRow889)++(typedRow890++typedRow891))++((typedRow892++typedRow893)++(typedRow894++(typedRow895++typedRow896))))
def typedRow898 : LPoly := [(1,(-1,-1,-1,-1,0,0)),(1,(-1,-1,-1,0,0,0)),(1,(-1,-1,0,-1,0,0)),(1,(-1,-1,0,0,0,0)),(-7,(-1,-1,0,0,1,1)),(-7,(-1,-1,0,1,1,1)),(-3,(-1,-1,1,0,1,1)),(-3,(-1,-1,1,1,1,1)),(-3,(-1,0,-1,0,1,0)),(-3,(-1,0,-1,1,1,0)),(1,(-1,0,0,-1,0,0)),(1,(-1,0,0,0,0,0)),(-12,(-1,0,0,0,1,0)),(-12,(-1,0,0,1,1,0)),(-3,(-1,0,1,0,1,0)),(-1,(-1,0,1,0,1,1)),(-3,(-1,0,1,1,1,0)),(-1,(-1,0,1,1,1,1)),(-1,(-1,1,0,0,1,0)),(-1,(-1,1,0,1,1,0))]
def typedRow899 : LPoly := [(-1,(-1,1,1,0,1,0)),(-1,(-1,1,1,1,1,0)),(1,(0,-1,-1,-1,-1,0)),(-1,(0,-1,-1,-1,0,0)),(-2,(0,-1,-1,0,0,0)),(-1,(0,-1,-1,1,0,0)),(1,(0,-1,0,-1,-1,0)),(-1,(0,-1,0,-1,0,0)),(-2,(0,-1,0,0,0,0)),(-7,(0,-1,0,0,0,1)),(-1,(0,-1,0,1,0,0)),(-3,(0,-1,1,0,0,1)),(1,(0,0,-1,-1,-1,-1)),(-3,(0,0,-1,-1,0,0)),(-9,(0,0,-1,0,0,0)),(-3,(0,0,-1,1,0,0)),(-15,(0,0,0,-1,0,0)),(-58,(0,0,0,0,0,0)),(-15,(0,0,0,1,0,0)),(-3,(0,0,1,-1,0,0))]
def typedRow900 : LPoly := [(-9,(0,0,1,0,0,0)),(-3,(0,0,1,1,0,0)),(1,(0,0,1,1,1,1)),(-3,(0,1,-1,0,0,-1)),(-1,(0,1,0,-1,0,0)),(-7,(0,1,0,0,0,-1)),(-2,(0,1,0,0,0,0)),(-1,(0,1,0,1,0,0)),(1,(0,1,0,1,1,0)),(-1,(0,1,1,-1,0,0)),(-2,(0,1,1,0,0,0)),(-1,(0,1,1,1,0,0)),(1,(0,1,1,1,1,0)),(-1,(1,-1,-1,-1,-1,0)),(-1,(1,-1,-1,0,-1,0)),(-1,(1,-1,0,-1,-1,0)),(-1,(1,-1,0,0,-1,0)),(-1,(1,0,-1,-1,-1,-1)),(-3,(1,0,-1,-1,-1,0)),(-1,(1,0,-1,0,-1,-1))]
def typedRow901 : LPoly := [(-3,(1,0,-1,0,-1,0)),(-12,(1,0,0,-1,-1,0)),(-12,(1,0,0,0,-1,0)),(1,(1,0,0,0,0,0)),(1,(1,0,0,1,0,0)),(-3,(1,0,1,-1,-1,0)),(-3,(1,0,1,0,-1,0)),(-3,(1,1,-1,-1,-1,-1)),(-3,(1,1,-1,0,-1,-1)),(-7,(1,1,0,-1,-1,-1)),(-7,(1,1,0,0,-1,-1)),(1,(1,1,0,0,0,0)),(1,(1,1,0,1,0,0)),(1,(1,1,1,0,0,0)),(1,(1,1,1,1,0,0))]
def typedRow902 : LPoly := ((typedRow898++typedRow899)++(typedRow900++typedRow901))
def SixDet13RootSum1Val : UPoly := [(2,typedRow860),(3,typedRow861),(4,typedRow862),(5,typedRow863),(6,typedRow866),(7,typedRow871),(8,typedRow878),(9,typedRow887),(10,typedRow897),(11,typedRow902)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet13RootSum1Eq : addUP SixDet13RootTerm1Val SixDet13RootSum2Val = SixDet13RootSum1Val := by decide +kernel

def typedRow903 : LPoly := [(1,(0,0,0,0,0,0))]
def typedRow904 : LPoly := [(27,(0,0,0,0,0,0))]
def typedRow905 : LPoly := [(309,(0,0,0,0,0,0))]
def typedRow906 : LPoly := [(1,(-1,0,0,0,0,0)),(1,(-1,0,0,0,1,0)),(1,(0,-1,0,0,0,0)),(1,(0,-1,0,0,0,1)),(1,(0,0,-1,0,0,0)),(1,(0,0,0,-1,0,0)),(1961,(0,0,0,0,0,0)),(1,(0,0,0,1,0,0)),(1,(0,0,1,0,0,0)),(1,(0,1,0,0,0,-1)),(1,(0,1,0,0,0,0)),(1,(1,0,0,0,-1,0)),(1,(1,0,0,0,0,0))]
def typedRow907 : LPoly := [(17,(-1,0,0,0,0,0)),(16,(-1,0,0,0,1,0)),(16,(0,-1,0,0,0,0)),(17,(0,-1,0,0,0,1)),(18,(0,0,-1,0,0,0)),(18,(0,0,0,-1,0,0)),(7579,(0,0,0,0,0,0)),(18,(0,0,0,1,0,0)),(18,(0,0,1,0,0,0)),(17,(0,1,0,0,0,-1)),(16,(0,1,0,0,0,0)),(16,(1,0,0,0,-1,0)),(17,(1,0,0,0,0,0))]
def typedRow908 : LPoly := [(1,(-1,-1,0,0,0,0)),(1,(-1,-1,0,0,1,1)),(1,(-1,0,0,-1,0,0)),(114,(-1,0,0,0,0,0)),(102,(-1,0,0,0,1,0)),(1,(-1,0,0,1,1,0)),(1,(-1,1,0,0,1,0)),(1,(0,-1,-1,0,0,0)),(102,(0,-1,0,0,0,0)),(114,(0,-1,0,0,0,1)),(1,(0,-1,1,0,0,1)),(127,(0,0,-1,0,0,0)),(127,(0,0,0,-1,0,0)),(1,(0,0,0,0,-1,0)),(1,(0,0,0,0,0,-1)),(18441,(0,0,0,0,0,0)),(1,(0,0,0,0,0,1)),(1,(0,0,0,0,1,0)),(127,(0,0,0,1,0,0)),(127,(0,0,1,0,0,0))]
def typedRow909 : LPoly := [(1,(0,1,-1,0,0,-1)),(114,(0,1,0,0,0,-1)),(102,(0,1,0,0,0,0)),(1,(0,1,1,0,0,0)),(1,(1,-1,0,0,-1,0)),(1,(1,0,0,-1,-1,0)),(102,(1,0,0,0,-1,0)),(114,(1,0,0,0,0,0)),(1,(1,0,0,1,0,0)),(1,(1,1,0,0,-1,-1)),(1,(1,1,0,0,0,0))]
def typedRow910 : LPoly := (typedRow908++typedRow909)
def typedRow911 : LPoly := [(11,(-1,-1,0,0,0,0)),(1,(-1,-1,0,0,0,1)),(11,(-1,-1,0,0,1,1)),(1,(-1,0,-1,0,0,0)),(1,(-1,0,-1,0,1,0)),(13,(-1,0,0,-1,0,0)),(386,(-1,0,0,0,0,0)),(332,(-1,0,0,0,1,0)),(-1,(-1,0,0,0,1,1)),(12,(-1,0,0,1,1,0)),(1,(-1,0,1,0,0,0)),(1,(-1,0,1,0,1,0)),(1,(-1,1,0,0,0,-1)),(10,(-1,1,0,0,1,0)),(12,(0,-1,-1,0,0,0)),(1,(0,-1,0,-1,0,0)),(1,(0,-1,0,-1,0,1)),(-1,(0,-1,0,0,-1,0)),(332,(0,-1,0,0,0,0)),(386,(0,-1,0,0,0,1))]
def typedRow912 : LPoly := [(1,(0,-1,0,1,0,0)),(1,(0,-1,0,1,0,1)),(13,(0,-1,1,0,0,1)),(1,(0,0,-1,-1,0,0)),(-1,(0,0,-1,0,0,-1)),(449,(0,0,-1,0,0,0)),(1,(0,0,-1,1,0,0)),(-1,(0,0,0,-1,-1,0)),(449,(0,0,0,-1,0,0)),(11,(0,0,0,0,-1,0)),(11,(0,0,0,0,0,-1)),(28218,(0,0,0,0,0,0)),(11,(0,0,0,0,0,1)),(11,(0,0,0,0,1,0)),(449,(0,0,0,1,0,0)),(-1,(0,0,0,1,1,0)),(1,(0,0,1,-1,0,0)),(449,(0,0,1,0,0,0)),(-1,(0,0,1,0,0,1)),(1,(0,0,1,1,0,0))]
def typedRow913 : LPoly := [(13,(0,1,-1,0,0,-1)),(1,(0,1,0,-1,0,-1)),(1,(0,1,0,-1,0,0)),(386,(0,1,0,0,0,-1)),(332,(0,1,0,0,0,0)),(-1,(0,1,0,0,1,0)),(1,(0,1,0,1,0,-1)),(1,(0,1,0,1,0,0)),(12,(0,1,1,0,0,0)),(10,(1,-1,0,0,-1,0)),(1,(1,-1,0,0,0,1)),(1,(1,0,-1,0,-1,0)),(1,(1,0,-1,0,0,0)),(12,(1,0,0,-1,-1,0)),(-1,(1,0,0,0,-1,-1)),(332,(1,0,0,0,-1,0)),(386,(1,0,0,0,0,0)),(13,(1,0,0,1,0,0)),(1,(1,0,1,0,-1,0)),(1,(1,0,1,0,0,0))]
def typedRow914 : LPoly := [(11,(1,1,0,0,-1,-1)),(1,(1,1,0,0,0,-1)),(11,(1,1,0,0,0,0))]
def typedRow915 : LPoly := ((typedRow911++typedRow912)++(typedRow913++typedRow914))
def typedRow916 : LPoly := [(1,(-1,-1,-1,0,0,0)),(1,(-1,-1,0,-1,0,0)),(45,(-1,-1,0,0,0,0)),(8,(-1,-1,0,0,0,1)),(45,(-1,-1,0,0,1,1)),(1,(-1,-1,0,1,1,1)),(1,(-1,-1,1,0,1,1)),(8,(-1,0,-1,0,0,0)),(8,(-1,0,-1,0,1,0)),(60,(-1,0,0,-1,0,0)),(1,(-1,0,0,0,0,-1)),(700,(-1,0,0,0,0,0)),(587,(-1,0,0,0,1,0)),(-7,(-1,0,0,0,1,1)),(52,(-1,0,0,1,1,0)),(8,(-1,0,1,0,0,0)),(8,(-1,0,1,0,1,0)),(1,(-1,0,1,0,1,1)),(8,(-1,1,0,0,0,-1)),(37,(-1,1,0,0,1,0))]
def typedRow917 : LPoly := [(1,(-1,1,0,1,1,0)),(1,(-1,1,1,0,1,0)),(52,(0,-1,-1,0,0,0)),(1,(0,-1,0,-1,-1,0)),(8,(0,-1,0,-1,0,0)),(8,(0,-1,0,-1,0,1)),(-7,(0,-1,0,0,-1,0)),(587,(0,-1,0,0,0,0)),(700,(0,-1,0,0,0,1)),(1,(0,-1,0,0,1,1)),(8,(0,-1,0,1,0,0)),(8,(0,-1,0,1,0,1)),(60,(0,-1,1,0,0,1)),(9,(0,0,-1,-1,0,0)),(-9,(0,0,-1,0,0,-1)),(843,(0,0,-1,0,0,0)),(9,(0,0,-1,1,0,0)),(-9,(0,0,0,-1,-1,0)),(843,(0,0,0,-1,0,0)),(1,(0,0,0,0,-1,-1))]
def typedRow918 : LPoly := [(43,(0,0,0,0,-1,0)),(43,(0,0,0,0,0,-1)),(26354,(0,0,0,0,0,0)),(43,(0,0,0,0,0,1)),(43,(0,0,0,0,1,0)),(1,(0,0,0,0,1,1)),(843,(0,0,0,1,0,0)),(-9,(0,0,0,1,1,0)),(9,(0,0,1,-1,0,0)),(843,(0,0,1,0,0,0)),(-9,(0,0,1,0,0,1)),(9,(0,0,1,1,0,0)),(60,(0,1,-1,0,0,-1)),(8,(0,1,0,-1,0,-1)),(8,(0,1,0,-1,0,0)),(1,(0,1,0,0,-1,-1)),(700,(0,1,0,0,0,-1)),(587,(0,1,0,0,0,0)),(-7,(0,1,0,0,1,0)),(8,(0,1,0,1,0,-1))]
def typedRow919 : LPoly := [(8,(0,1,0,1,0,0)),(1,(0,1,0,1,1,0)),(52,(0,1,1,0,0,0)),(1,(1,-1,-1,0,-1,0)),(1,(1,-1,0,-1,-1,0)),(37,(1,-1,0,0,-1,0)),(8,(1,-1,0,0,0,1)),(1,(1,0,-1,0,-1,-1)),(8,(1,0,-1,0,-1,0)),(8,(1,0,-1,0,0,0)),(52,(1,0,0,-1,-1,0)),(-7,(1,0,0,0,-1,-1)),(587,(1,0,0,0,-1,0)),(700,(1,0,0,0,0,0)),(1,(1,0,0,0,0,1)),(60,(1,0,0,1,0,0)),(8,(1,0,1,0,-1,0)),(8,(1,0,1,0,0,0)),(1,(1,1,-1,0,-1,-1)),(1,(1,1,0,-1,-1,-1))]
def typedRow920 : LPoly := [(45,(1,1,0,0,-1,-1)),(8,(1,1,0,0,0,-1)),(45,(1,1,0,0,0,0)),(1,(1,1,0,1,0,0)),(1,(1,1,1,0,0,0))]
def typedRow921 : LPoly := ((typedRow916++typedRow917)++(typedRow918++(typedRow919++typedRow920)))
def typedRow922 : LPoly := [(7,(-1,-1,-1,0,0,0)),(7,(-1,-1,0,-1,0,0)),(1,(-1,-1,0,-1,0,1)),(84,(-1,-1,0,0,0,0)),(22,(-1,-1,0,0,0,1)),(84,(-1,-1,0,0,1,1)),(7,(-1,-1,0,1,1,1)),(1,(-1,-1,1,0,0,1)),(7,(-1,-1,1,0,1,1)),(1,(-1,0,-1,-1,0,0)),(-1,(-1,0,-1,0,0,-1)),(20,(-1,0,-1,0,0,0)),(22,(-1,0,-1,0,1,0)),(1,(-1,0,-1,1,1,0)),(119,(-1,0,0,-1,0,0)),(6,(-1,0,0,0,0,-1)),(664,(-1,0,0,0,0,0)),(554,(-1,0,0,0,1,0)),(-16,(-1,0,0,0,1,1)),(100,(-1,0,0,1,1,0))]
def typedRow923 : LPoly := [(-1,(-1,0,0,1,1,1)),(1,(-1,0,1,-1,0,0)),(20,(-1,0,1,0,0,0)),(22,(-1,0,1,0,1,0)),(6,(-1,0,1,0,1,1)),(1,(-1,0,1,1,1,0)),(1,(-1,1,-1,0,0,-1)),(1,(-1,1,0,-1,0,-1)),(22,(-1,1,0,0,0,-1)),(62,(-1,1,0,0,1,0)),(6,(-1,1,0,1,1,0)),(6,(-1,1,1,0,1,0)),(1,(0,-1,-1,-1,0,0)),(-1,(0,-1,-1,0,-1,0)),(100,(0,-1,-1,0,0,0)),(1,(0,-1,-1,1,0,0)),(6,(0,-1,0,-1,-1,0)),(22,(0,-1,0,-1,0,0)),(20,(0,-1,0,-1,0,1)),(-16,(0,-1,0,0,-1,0))]
def typedRow924 : LPoly := [(554,(0,-1,0,0,0,0)),(664,(0,-1,0,0,0,1)),(6,(0,-1,0,0,1,1)),(22,(0,-1,0,1,0,0)),(20,(0,-1,0,1,0,1)),(-1,(0,-1,0,1,1,1)),(1,(0,-1,1,-1,0,1)),(119,(0,-1,1,0,0,1)),(1,(0,-1,1,1,0,1)),(26,(0,0,-1,-1,0,0)),(-1,(0,0,-1,0,-1,-1)),(1,(0,0,-1,0,-1,0)),(-25,(0,0,-1,0,0,-1)),(823,(0,0,-1,0,0,0)),(1,(0,0,-1,0,1,0)),(26,(0,0,-1,1,0,0)),(-1,(0,0,0,-1,-1,-1)),(-25,(0,0,0,-1,-1,0)),(1,(0,0,0,-1,0,-1)),(823,(0,0,0,-1,0,0))]
def typedRow925 : LPoly := [(1,(0,0,0,-1,0,1)),(5,(0,0,0,0,-1,-1)),(73,(0,0,0,0,-1,0)),(73,(0,0,0,0,0,-1)),(14086,(0,0,0,0,0,0)),(73,(0,0,0,0,0,1)),(73,(0,0,0,0,1,0)),(5,(0,0,0,0,1,1)),(1,(0,0,0,1,0,-1)),(823,(0,0,0,1,0,0)),(1,(0,0,0,1,0,1)),(-25,(0,0,0,1,1,0)),(-1,(0,0,0,1,1,1)),(26,(0,0,1,-1,0,0)),(1,(0,0,1,0,-1,0)),(823,(0,0,1,0,0,0)),(-25,(0,0,1,0,0,1)),(1,(0,0,1,0,1,0)),(-1,(0,0,1,0,1,1)),(26,(0,0,1,1,0,0))]
def typedRow926 : LPoly := [(1,(0,1,-1,-1,0,-1)),(119,(0,1,-1,0,0,-1)),(1,(0,1,-1,1,0,-1)),(-1,(0,1,0,-1,-1,-1)),(20,(0,1,0,-1,0,-1)),(22,(0,1,0,-1,0,0)),(6,(0,1,0,0,-1,-1)),(664,(0,1,0,0,0,-1)),(554,(0,1,0,0,0,0)),(-16,(0,1,0,0,1,0)),(20,(0,1,0,1,0,-1)),(22,(0,1,0,1,0,0)),(6,(0,1,0,1,1,0)),(1,(0,1,1,-1,0,0)),(100,(0,1,1,0,0,0)),(-1,(0,1,1,0,1,0)),(1,(0,1,1,1,0,0)),(6,(1,-1,-1,0,-1,0)),(6,(1,-1,0,-1,-1,0)),(62,(1,-1,0,0,-1,0))]
def typedRow927 : LPoly := [(22,(1,-1,0,0,0,1)),(1,(1,-1,0,1,0,1)),(1,(1,-1,1,0,0,1)),(1,(1,0,-1,-1,-1,0)),(6,(1,0,-1,0,-1,-1)),(22,(1,0,-1,0,-1,0)),(20,(1,0,-1,0,0,0)),(1,(1,0,-1,1,0,0)),(-1,(1,0,0,-1,-1,-1)),(100,(1,0,0,-1,-1,0)),(-16,(1,0,0,0,-1,-1)),(554,(1,0,0,0,-1,0)),(664,(1,0,0,0,0,0)),(6,(1,0,0,0,0,1)),(119,(1,0,0,1,0,0)),(1,(1,0,1,-1,-1,0)),(22,(1,0,1,0,-1,0)),(20,(1,0,1,0,0,0)),(-1,(1,0,1,0,0,1)),(1,(1,0,1,1,0,0))]
def typedRow928 : LPoly := [(7,(1,1,-1,0,-1,-1)),(1,(1,1,-1,0,0,-1)),(7,(1,1,0,-1,-1,-1)),(84,(1,1,0,0,-1,-1)),(22,(1,1,0,0,0,-1)),(84,(1,1,0,0,0,0)),(1,(1,1,0,1,0,-1)),(7,(1,1,0,1,0,0)),(7,(1,1,1,0,0,0))]
def typedRow929 : LPoly := ((typedRow922++(typedRow923++typedRow924))++((typedRow925++typedRow926)++(typedRow927++typedRow928)))
def typedRow930 : LPoly := [(1,(-1,-1,-1,-1,0,0)),(15,(-1,-1,-1,0,0,0)),(15,(-1,-1,0,-1,0,0)),(4,(-1,-1,0,-1,0,1)),(70,(-1,-1,0,0,0,0)),(24,(-1,-1,0,0,0,1)),(70,(-1,-1,0,0,1,1)),(15,(-1,-1,0,1,1,1)),(4,(-1,-1,1,0,0,1)),(15,(-1,-1,1,0,1,1)),(1,(-1,-1,1,1,1,1)),(4,(-1,0,-1,-1,0,0)),(-4,(-1,0,-1,0,0,-1)),(17,(-1,0,-1,0,0,0)),(25,(-1,0,-1,0,1,0)),(4,(-1,0,-1,1,1,0)),(1,(-1,0,0,-1,0,-1)),(96,(-1,0,0,-1,0,0)),(11,(-1,0,0,0,0,-1)),(298,(-1,0,0,0,0,0))]
def typedRow931 : LPoly := [(255,(-1,0,0,0,1,0)),(-13,(-1,0,0,0,1,1)),(84,(-1,0,0,1,1,0)),(-3,(-1,0,0,1,1,1)),(4,(-1,0,1,-1,0,0)),(17,(-1,0,1,0,0,0)),(25,(-1,0,1,0,1,0)),(11,(-1,0,1,0,1,1)),(4,(-1,0,1,1,1,0)),(1,(-1,0,1,1,1,1)),(4,(-1,1,-1,0,0,-1)),(4,(-1,1,0,-1,0,-1)),(24,(-1,1,0,0,0,-1)),(46,(-1,1,0,0,1,0)),(11,(-1,1,0,1,1,0)),(11,(-1,1,1,0,1,0)),(1,(-1,1,1,1,1,0)),(1,(0,-1,-1,-1,-1,0)),(4,(0,-1,-1,-1,0,0)),(-3,(0,-1,-1,0,-1,0))]
def typedRow932 : LPoly := [(84,(0,-1,-1,0,0,0)),(4,(0,-1,-1,1,0,0)),(11,(0,-1,0,-1,-1,0)),(25,(0,-1,0,-1,0,0)),(17,(0,-1,0,-1,0,1)),(-13,(0,-1,0,0,-1,0)),(255,(0,-1,0,0,0,0)),(298,(0,-1,0,0,0,1)),(11,(0,-1,0,0,1,1)),(25,(0,-1,0,1,0,0)),(17,(0,-1,0,1,0,1)),(-4,(0,-1,0,1,1,1)),(4,(0,-1,1,-1,0,1)),(96,(0,-1,1,0,0,1)),(1,(0,-1,1,0,1,1)),(4,(0,-1,1,1,0,1)),(1,(0,0,-1,-1,-1,-1)),(-1,(0,0,-1,-1,-1,0)),(-1,(0,0,-1,-1,0,-1)),(27,(0,0,-1,-1,0,0))]
def typedRow933 : LPoly := [(-4,(0,0,-1,0,-1,-1)),(3,(0,0,-1,0,-1,0)),(-23,(0,0,-1,0,0,-1)),(384,(0,0,-1,0,0,0)),(3,(0,0,-1,0,1,0)),(-1,(0,0,-1,1,0,-1)),(27,(0,0,-1,1,0,0)),(-1,(0,0,-1,1,1,0)),(-4,(0,0,0,-1,-1,-1)),(-23,(0,0,0,-1,-1,0)),(3,(0,0,0,-1,0,-1)),(384,(0,0,0,-1,0,0)),(3,(0,0,0,-1,0,1)),(8,(0,0,0,0,-1,-1)),(51,(0,0,0,0,-1,0)),(51,(0,0,0,0,0,-1)),(3817,(0,0,0,0,0,0)),(51,(0,0,0,0,0,1)),(51,(0,0,0,0,1,0)),(8,(0,0,0,0,1,1))]
def typedRow934 : LPoly := [(3,(0,0,0,1,0,-1)),(384,(0,0,0,1,0,0)),(3,(0,0,0,1,0,1)),(-23,(0,0,0,1,1,0)),(-4,(0,0,0,1,1,1)),(-1,(0,0,1,-1,-1,0)),(27,(0,0,1,-1,0,0)),(-1,(0,0,1,-1,0,1)),(3,(0,0,1,0,-1,0)),(384,(0,0,1,0,0,0)),(-23,(0,0,1,0,0,1)),(3,(0,0,1,0,1,0)),(-4,(0,0,1,0,1,1)),(27,(0,0,1,1,0,0)),(-1,(0,0,1,1,0,1)),(-1,(0,0,1,1,1,0)),(1,(0,0,1,1,1,1)),(4,(0,1,-1,-1,0,-1)),(1,(0,1,-1,0,-1,-1)),(96,(0,1,-1,0,0,-1))]
def typedRow935 : LPoly := [(4,(0,1,-1,1,0,-1)),(-4,(0,1,0,-1,-1,-1)),(17,(0,1,0,-1,0,-1)),(25,(0,1,0,-1,0,0)),(11,(0,1,0,0,-1,-1)),(298,(0,1,0,0,0,-1)),(255,(0,1,0,0,0,0)),(-13,(0,1,0,0,1,0)),(17,(0,1,0,1,0,-1)),(25,(0,1,0,1,0,0)),(11,(0,1,0,1,1,0)),(4,(0,1,1,-1,0,0)),(84,(0,1,1,0,0,0)),(-3,(0,1,1,0,1,0)),(4,(0,1,1,1,0,0)),(1,(0,1,1,1,1,0)),(1,(1,-1,-1,-1,-1,0)),(11,(1,-1,-1,0,-1,0)),(11,(1,-1,0,-1,-1,0)),(46,(1,-1,0,0,-1,0))]
def typedRow936 : LPoly := [(24,(1,-1,0,0,0,1)),(4,(1,-1,0,1,0,1)),(4,(1,-1,1,0,0,1)),(1,(1,0,-1,-1,-1,-1)),(4,(1,0,-1,-1,-1,0)),(11,(1,0,-1,0,-1,-1)),(25,(1,0,-1,0,-1,0)),(17,(1,0,-1,0,0,0)),(4,(1,0,-1,1,0,0)),(-3,(1,0,0,-1,-1,-1)),(84,(1,0,0,-1,-1,0)),(-13,(1,0,0,0,-1,-1)),(255,(1,0,0,0,-1,0)),(298,(1,0,0,0,0,0)),(11,(1,0,0,0,0,1)),(96,(1,0,0,1,0,0)),(1,(1,0,0,1,0,1)),(4,(1,0,1,-1,-1,0)),(25,(1,0,1,0,-1,0)),(17,(1,0,1,0,0,0))]
def typedRow937 : LPoly := [(-4,(1,0,1,0,0,1)),(4,(1,0,1,1,0,0)),(1,(1,1,-1,-1,-1,-1)),(15,(1,1,-1,0,-1,-1)),(4,(1,1,-1,0,0,-1)),(15,(1,1,0,-1,-1,-1)),(70,(1,1,0,0,-1,-1)),(24,(1,1,0,0,0,-1)),(70,(1,1,0,0,0,0)),(4,(1,1,0,1,0,-1)),(15,(1,1,0,1,0,0)),(15,(1,1,1,0,0,0)),(1,(1,1,1,1,0,0))]
def typedRow938 : LPoly := (((typedRow930++typedRow931)++(typedRow932++typedRow933))++((typedRow934++typedRow935)++(typedRow936++typedRow937)))
def typedRow939 : LPoly := [(3,(-1,-1,-1,-1,0,0)),(10,(-1,-1,-1,0,0,0)),(10,(-1,-1,0,-1,0,0)),(3,(-1,-1,0,-1,0,1)),(21,(-1,-1,0,0,0,0)),(9,(-1,-1,0,0,0,1)),(21,(-1,-1,0,0,1,1)),(10,(-1,-1,0,1,1,1)),(1,(-1,-1,1,-1,0,1)),(3,(-1,-1,1,0,0,1)),(10,(-1,-1,1,0,1,1)),(3,(-1,-1,1,1,1,1)),(-1,(-1,0,-1,-1,0,-1)),(2,(-1,0,-1,-1,0,0)),(-3,(-1,0,-1,0,0,-1)),(4,(-1,0,-1,0,0,0)),(11,(-1,0,-1,0,1,0)),(4,(-1,0,-1,1,1,0)),(2,(-1,0,0,-1,0,-1)),(25,(-1,0,0,-1,0,0))]
def typedRow940 : LPoly := [(6,(-1,0,0,0,0,-1)),(48,(-1,0,0,0,0,0)),(46,(-1,0,0,0,1,0)),(-2,(-1,0,0,0,1,1)),(26,(-1,0,0,1,1,0)),(-2,(-1,0,0,1,1,1)),(2,(-1,0,1,-1,0,0)),(4,(-1,0,1,0,0,0)),(11,(-1,0,1,0,1,0)),(7,(-1,0,1,0,1,1)),(4,(-1,0,1,1,1,0)),(2,(-1,0,1,1,1,1)),(1,(-1,1,-1,-1,0,-1)),(3,(-1,1,-1,0,0,-1)),(3,(-1,1,0,-1,0,-1)),(9,(-1,1,0,0,0,-1)),(12,(-1,1,0,0,1,0)),(7,(-1,1,0,1,1,0)),(7,(-1,1,1,0,1,0)),(2,(-1,1,1,1,1,0))]
def typedRow941 : LPoly := [(2,(0,-1,-1,-1,-1,0)),(4,(0,-1,-1,-1,0,0)),(-2,(0,-1,-1,0,-1,0)),(26,(0,-1,-1,0,0,0)),(4,(0,-1,-1,1,0,0)),(7,(0,-1,0,-1,-1,0)),(11,(0,-1,0,-1,0,0)),(4,(0,-1,0,-1,0,1)),(-2,(0,-1,0,0,-1,0)),(46,(0,-1,0,0,0,0)),(48,(0,-1,0,0,0,1)),(6,(0,-1,0,0,1,1)),(11,(0,-1,0,1,0,0)),(4,(0,-1,0,1,0,1)),(-3,(0,-1,0,1,1,1)),(2,(0,-1,1,-1,0,1)),(25,(0,-1,1,0,0,1)),(2,(0,-1,1,0,1,1)),(2,(0,-1,1,1,0,1)),(-1,(0,-1,1,1,1,1))]
def typedRow942 : LPoly := [(3,(0,0,-1,-1,-1,-1)),(-1,(0,0,-1,-1,-1,0)),(-1,(0,0,-1,-1,0,-1)),(10,(0,0,-1,-1,0,0)),(-4,(0,0,-1,0,-1,-1)),(2,(0,0,-1,0,-1,0)),(-5,(0,0,-1,0,0,-1)),(70,(0,0,-1,0,0,0)),(2,(0,0,-1,0,1,0)),(-1,(0,0,-1,1,0,-1)),(10,(0,0,-1,1,0,0)),(-1,(0,0,-1,1,1,0)),(-4,(0,0,0,-1,-1,-1)),(-5,(0,0,0,-1,-1,0)),(2,(0,0,0,-1,0,-1)),(70,(0,0,0,-1,0,0)),(2,(0,0,0,-1,0,1)),(4,(0,0,0,0,-1,-1)),(10,(0,0,0,0,-1,0)),(10,(0,0,0,0,0,-1))]
def typedRow943 : LPoly := [(414,(0,0,0,0,0,0)),(10,(0,0,0,0,0,1)),(10,(0,0,0,0,1,0)),(4,(0,0,0,0,1,1)),(2,(0,0,0,1,0,-1)),(70,(0,0,0,1,0,0)),(2,(0,0,0,1,0,1)),(-5,(0,0,0,1,1,0)),(-4,(0,0,0,1,1,1)),(-1,(0,0,1,-1,-1,0)),(10,(0,0,1,-1,0,0)),(-1,(0,0,1,-1,0,1)),(2,(0,0,1,0,-1,0)),(70,(0,0,1,0,0,0)),(-5,(0,0,1,0,0,1)),(2,(0,0,1,0,1,0)),(-4,(0,0,1,0,1,1)),(10,(0,0,1,1,0,0)),(-1,(0,0,1,1,0,1)),(-1,(0,0,1,1,1,0))]
def typedRow944 : LPoly := [(3,(0,0,1,1,1,1)),(-1,(0,1,-1,-1,-1,-1)),(2,(0,1,-1,-1,0,-1)),(2,(0,1,-1,0,-1,-1)),(25,(0,1,-1,0,0,-1)),(2,(0,1,-1,1,0,-1)),(-3,(0,1,0,-1,-1,-1)),(4,(0,1,0,-1,0,-1)),(11,(0,1,0,-1,0,0)),(6,(0,1,0,0,-1,-1)),(48,(0,1,0,0,0,-1)),(46,(0,1,0,0,0,0)),(-2,(0,1,0,0,1,0)),(4,(0,1,0,1,0,-1)),(11,(0,1,0,1,0,0)),(7,(0,1,0,1,1,0)),(4,(0,1,1,-1,0,0)),(26,(0,1,1,0,0,0)),(-2,(0,1,1,0,1,0)),(4,(0,1,1,1,0,0))]
def typedRow945 : LPoly := [(2,(0,1,1,1,1,0)),(2,(1,-1,-1,-1,-1,0)),(7,(1,-1,-1,0,-1,0)),(7,(1,-1,0,-1,-1,0)),(12,(1,-1,0,0,-1,0)),(9,(1,-1,0,0,0,1)),(3,(1,-1,0,1,0,1)),(3,(1,-1,1,0,0,1)),(1,(1,-1,1,1,0,1)),(2,(1,0,-1,-1,-1,-1)),(4,(1,0,-1,-1,-1,0)),(7,(1,0,-1,0,-1,-1)),(11,(1,0,-1,0,-1,0)),(4,(1,0,-1,0,0,0)),(2,(1,0,-1,1,0,0)),(-2,(1,0,0,-1,-1,-1)),(26,(1,0,0,-1,-1,0)),(-2,(1,0,0,0,-1,-1)),(46,(1,0,0,0,-1,0)),(48,(1,0,0,0,0,0))]
def typedRow946 : LPoly := [(6,(1,0,0,0,0,1)),(25,(1,0,0,1,0,0)),(2,(1,0,0,1,0,1)),(4,(1,0,1,-1,-1,0)),(11,(1,0,1,0,-1,0)),(4,(1,0,1,0,0,0)),(-3,(1,0,1,0,0,1)),(2,(1,0,1,1,0,0)),(-1,(1,0,1,1,0,1)),(3,(1,1,-1,-1,-1,-1)),(10,(1,1,-1,0,-1,-1)),(3,(1,1,-1,0,0,-1)),(1,(1,1,-1,1,0,-1)),(10,(1,1,0,-1,-1,-1)),(21,(1,1,0,0,-1,-1)),(9,(1,1,0,0,0,-1)),(21,(1,1,0,0,0,0)),(3,(1,1,0,1,0,-1)),(10,(1,1,0,1,0,0)),(10,(1,1,1,0,0,0))]
def typedRow947 : LPoly := [(3,(1,1,1,1,0,0))]
def typedRow948 : LPoly := (((typedRow939++typedRow940)++(typedRow941++typedRow942))++((typedRow943++typedRow944)++(typedRow945++(typedRow946++typedRow947))))
def typedRow949 : LPoly := [(1,(-1,-1,-1,-1,0,0)),(1,(-1,-1,-1,0,0,0)),(1,(-1,-1,0,-1,0,0)),(1,(-1,-1,0,0,0,0)),(1,(-1,-1,0,0,1,1)),(1,(-1,-1,0,1,1,1)),(1,(-1,-1,1,0,1,1)),(1,(-1,-1,1,1,1,1)),(1,(-1,0,-1,0,1,0)),(1,(-1,0,-1,1,1,0)),(1,(-1,0,0,-1,0,0)),(1,(-1,0,0,0,0,0)),(2,(-1,0,0,0,1,0)),(2,(-1,0,0,1,1,0)),(1,(-1,0,1,0,1,0)),(1,(-1,0,1,0,1,1)),(1,(-1,0,1,1,1,0)),(1,(-1,0,1,1,1,1)),(1,(-1,1,0,0,1,0)),(1,(-1,1,0,1,1,0))]
def typedRow950 : LPoly := [(1,(-1,1,1,0,1,0)),(1,(-1,1,1,1,1,0)),(1,(0,-1,-1,-1,-1,0)),(1,(0,-1,-1,-1,0,0)),(2,(0,-1,-1,0,0,0)),(1,(0,-1,-1,1,0,0)),(1,(0,-1,0,-1,-1,0)),(1,(0,-1,0,-1,0,0)),(2,(0,-1,0,0,0,0)),(1,(0,-1,0,0,0,1)),(1,(0,-1,0,1,0,0)),(1,(0,-1,1,0,0,1)),(1,(0,0,-1,-1,-1,-1)),(1,(0,0,-1,-1,0,0)),(3,(0,0,-1,0,0,0)),(1,(0,0,-1,1,0,0)),(3,(0,0,0,-1,0,0)),(10,(0,0,0,0,0,0)),(3,(0,0,0,1,0,0)),(1,(0,0,1,-1,0,0))]
def typedRow951 : LPoly := [(3,(0,0,1,0,0,0)),(1,(0,0,1,1,0,0)),(1,(0,0,1,1,1,1)),(1,(0,1,-1,0,0,-1)),(1,(0,1,0,-1,0,0)),(1,(0,1,0,0,0,-1)),(2,(0,1,0,0,0,0)),(1,(0,1,0,1,0,0)),(1,(0,1,0,1,1,0)),(1,(0,1,1,-1,0,0)),(2,(0,1,1,0,0,0)),(1,(0,1,1,1,0,0)),(1,(0,1,1,1,1,0)),(1,(1,-1,-1,-1,-1,0)),(1,(1,-1,-1,0,-1,0)),(1,(1,-1,0,-1,-1,0)),(1,(1,-1,0,0,-1,0)),(1,(1,0,-1,-1,-1,-1)),(1,(1,0,-1,-1,-1,0)),(1,(1,0,-1,0,-1,-1))]
def typedRow952 : LPoly := [(1,(1,0,-1,0,-1,0)),(2,(1,0,0,-1,-1,0)),(2,(1,0,0,0,-1,0)),(1,(1,0,0,0,0,0)),(1,(1,0,0,1,0,0)),(1,(1,0,1,-1,-1,0)),(1,(1,0,1,0,-1,0)),(1,(1,1,-1,-1,-1,-1)),(1,(1,1,-1,0,-1,-1)),(1,(1,1,0,-1,-1,-1)),(1,(1,1,0,0,-1,-1)),(1,(1,1,0,0,0,0)),(1,(1,1,0,1,0,0)),(1,(1,1,1,0,0,0)),(1,(1,1,1,1,0,0))]
def typedRow953 : LPoly := ((typedRow949++typedRow950)++(typedRow951++typedRow952))
def SixDet13RootSum0Val : UPoly := [(0,typedRow903),(1,typedRow904),(2,typedRow905),(3,typedRow906),(4,typedRow907),(5,typedRow910),(6,typedRow915),(7,typedRow921),(8,typedRow929),(9,typedRow938),(10,typedRow948),(11,typedRow953)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet13RootSum0Eq : addUP SixDet13RootTerm0Val SixDet13RootSum1Val = SixDet13RootSum0Val := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet13S0_0_1_2_3_4_5_6_7_8_9_10 : detFuel 11 SixDet13M [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] 0 = SixDet13UP := by
  change addUP (mulEntry (Entry.diag 2) (detFuel 10 SixDet13M [1, 2, 3, 4, 5, 6, 7, 8, 9, 10] 1)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 10 SixDet13M [0, 2, 3, 4, 5, 6, 7, 8, 9, 10] 1))) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 10 SixDet13M [0, 1, 2, 4, 5, 6, 7, 8, 9, 10] 1))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 10 SixDet13M [0, 1, 2, 3, 5, 6, 7, 8, 9, 10] 1)) ([])))) = SixDet13UP
  rw [SixDet13S1_1_2_3_4_5_6_7_8_9_10, SixDet13S1_0_2_3_4_5_6_7_8_9_10, SixDet13S1_0_1_2_4_5_6_7_8_9_10, SixDet13S1_0_1_2_3_5_6_7_8_9_10]
  rw [SixDet13RootTerm0Eq, SixDet13RootTerm1Eq, SixDet13RootTerm2Eq, SixDet13RootTerm3Eq]
  rw [SixDet13RootSum3Eq, SixDet13RootSum2Eq, SixDet13RootSum1Eq, SixDet13RootSum0Eq]
  rfl

lemma SixDet13Eq : detFuel 11 SixDet13M (List.finRange 11) 0 = SixDet13UP :=
  SixDet13S0_0_1_2_3_4_5_6_7_8_9_10
end Astra2.BenzenoidSix
end

section
namespace Astra2.BenzenoidSix
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open Astra2.BenzenoidFive (traceAbs_reindex_eq traceAbs_bipartite_le_of_det_le)
open scoped BigOperators Matrix ComplexConjugate
local instance instDecEdgeSixCase13 (H : Finset (ℤ × ℤ)) (u v : ℤ × ℤ × Bool) : Decidable (IsEdge H u v) := by
  unfold IsEdge; infer_instance

def SixCase13H : Finset (ℤ × ℤ) := {(0, 0), (0, 1), (0, 2), (1, -1), (1, 0), (1, 1)}
def SixCase13L : Fin 11 → ℤ × ℤ × Bool
  | ⟨0, _⟩ => (-1, -1, false)
  | ⟨1, _⟩ => (0, -2, false)
  | ⟨2, _⟩ => (1, -2, false)
  | ⟨3, _⟩ => (0, -1, false)
  | ⟨4, _⟩ => (-1, 0, false)
  | ⟨5, _⟩ => (1, -1, false)
  | ⟨6, _⟩ => (0, 0, false)
  | ⟨7, _⟩ => (1, 0, false)
  | ⟨8, _⟩ => (-1, 1, false)
  | ⟨9, _⟩ => (-1, 2, false)
  | ⟨10, _⟩ => (0, 1, false)
def SixCase13R : Fin 11 → ℤ × ℤ × Bool
  | ⟨0, _⟩ => (-1, 0, true)
  | ⟨1, _⟩ => (-1, 1, true)
  | ⟨2, _⟩ => (-1, 2, true)
  | ⟨3, _⟩ => (0, -1, true)
  | ⟨4, _⟩ => (0, 0, true)
  | ⟨5, _⟩ => (0, 1, true)
  | ⟨6, _⟩ => (0, 2, true)
  | ⟨7, _⟩ => (1, -2, true)
  | ⟨8, _⟩ => (1, -1, true)
  | ⟨9, _⟩ => (1, 0, true)
  | ⟨10, _⟩ => (1, 1, true)
def SixCase13V : Fin 11 ⊕ Fin 11 → ℤ × ℤ × Bool
  | Sum.inl i => SixCase13L i
  | Sum.inr j => SixCase13R j
def SixCase13Code (v : ℤ × ℤ × Bool) : Fin 11 ⊕ Fin 11 :=
  if v = (-1, -1, false) then Sum.inl 0 else
  if v = (0, -2, false) then Sum.inl 1 else
  if v = (1, -2, false) then Sum.inl 2 else
  if v = (0, -1, false) then Sum.inl 3 else
  if v = (-1, 0, false) then Sum.inl 4 else
  if v = (1, -1, false) then Sum.inl 5 else
  if v = (0, 0, false) then Sum.inl 6 else
  if v = (1, 0, false) then Sum.inl 7 else
  if v = (-1, 1, false) then Sum.inl 8 else
  if v = (-1, 2, false) then Sum.inl 9 else
  if v = (0, 1, false) then Sum.inl 10 else
  if v = (-1, 0, true) then Sum.inr 0 else
  if v = (-1, 1, true) then Sum.inr 1 else
  if v = (-1, 2, true) then Sum.inr 2 else
  if v = (0, -1, true) then Sum.inr 3 else
  if v = (0, 0, true) then Sum.inr 4 else
  if v = (0, 1, true) then Sum.inr 5 else
  if v = (0, 2, true) then Sum.inr 6 else
  if v = (1, -2, true) then Sum.inr 7 else
  if v = (1, -1, true) then Sum.inr 8 else
  if v = (1, 0, true) then Sum.inr 9 else
  if v = (1, 1, true) then Sum.inr 10 else
  Sum.inl 0
def SixCase13Adj (i : Fin 11) (j : Fin 11) : Bool :=
  match i.val, j.val with
  | 0, 0 => true
  | 0, 3 => true
  | 1, 3 => true
  | 1, 7 => true
  | 2, 7 => true
  | 2, 8 => true
  | 3, 3 => true
  | 3, 4 => true
  | 3, 8 => true
  | 4, 0 => true
  | 4, 1 => true
  | 4, 4 => true
  | 5, 8 => true
  | 5, 9 => true
  | 6, 4 => true
  | 6, 5 => true
  | 6, 9 => true
  | 7, 9 => true
  | 7, 10 => true
  | 8, 1 => true
  | 8, 2 => true
  | 8, 5 => true
  | 9, 2 => true
  | 9, 6 => true
  | 10, 5 => true
  | 10, 6 => true
  | 10, 10 => true
  | _, _ => false
def SixCase13Vec (i : Fin 11) (j : Fin 11) : Exp6 :=
  match i.val, j.val with
  | 3, 4 => (1, 0, 0, 0, 0, 0)
  | 6, 5 => (0, 1, 0, 0, 0, 0)
  | 10, 6 => (0, 0, 1, 0, 0, 0)
  | 2, 8 => (0, 0, 0, 1, 0, 0)
  | 5, 9 => (0, 0, 0, 0, 1, 0)
  | 7, 10 => (0, 0, 0, 0, 0, 1)
  | _, _ => zeroVec
def SixCase13M (i k : Fin 11) : Entry :=
  match i.val, k.val with
  | 0, 0 => Entry.diag 2
  | 0, 1 => Entry.off (0, 0, 0, 0, 0, 0)
  | 0, 3 => Entry.off (0, 0, 0, 0, 0, 0)
  | 0, 4 => Entry.off (0, 0, 0, 0, 0, 0)
  | 1, 0 => Entry.off (0, 0, 0, 0, 0, 0)
  | 1, 1 => Entry.diag 2
  | 1, 2 => Entry.off (0, 0, 0, 0, 0, 0)
  | 1, 3 => Entry.off (0, 0, 0, 0, 0, 0)
  | 2, 1 => Entry.off (0, 0, 0, 0, 0, 0)
  | 2, 2 => Entry.diag 2
  | 2, 3 => Entry.off (0, 0, 0, 1, 0, 0)
  | 2, 5 => Entry.off (0, 0, 0, 1, 0, 0)
  | 3, 0 => Entry.off (0, 0, 0, 0, 0, 0)
  | 3, 1 => Entry.off (0, 0, 0, 0, 0, 0)
  | 3, 2 => Entry.off (0, 0, 0, -1, 0, 0)
  | 3, 3 => Entry.diag 3
  | 3, 4 => Entry.off (1, 0, 0, 0, 0, 0)
  | 3, 5 => Entry.off (0, 0, 0, 0, 0, 0)
  | 3, 6 => Entry.off (1, 0, 0, 0, 0, 0)
  | 4, 0 => Entry.off (0, 0, 0, 0, 0, 0)
  | 4, 3 => Entry.off (-1, 0, 0, 0, 0, 0)
  | 4, 4 => Entry.diag 3
  | 4, 6 => Entry.off (0, 0, 0, 0, 0, 0)
  | 4, 8 => Entry.off (0, 0, 0, 0, 0, 0)
  | 5, 2 => Entry.off (0, 0, 0, -1, 0, 0)
  | 5, 3 => Entry.off (0, 0, 0, 0, 0, 0)
  | 5, 5 => Entry.diag 2
  | 5, 6 => Entry.off (0, 0, 0, 0, 1, 0)
  | 5, 7 => Entry.off (0, 0, 0, 0, 1, 0)
  | 6, 3 => Entry.off (-1, 0, 0, 0, 0, 0)
  | 6, 4 => Entry.off (0, 0, 0, 0, 0, 0)
  | 6, 5 => Entry.off (0, 0, 0, 0, -1, 0)
  | 6, 6 => Entry.diag 3
  | 6, 7 => Entry.off (0, 0, 0, 0, 0, 0)
  | 6, 8 => Entry.off (0, 1, 0, 0, 0, 0)
  | 6, 10 => Entry.off (0, 1, 0, 0, 0, 0)
  | 7, 5 => Entry.off (0, 0, 0, 0, -1, 0)
  | 7, 6 => Entry.off (0, 0, 0, 0, 0, 0)
  | 7, 7 => Entry.diag 2
  | 7, 10 => Entry.off (0, 0, 0, 0, 0, 1)
  | 8, 4 => Entry.off (0, 0, 0, 0, 0, 0)
  | 8, 6 => Entry.off (0, -1, 0, 0, 0, 0)
  | 8, 8 => Entry.diag 3
  | 8, 9 => Entry.off (0, 0, 0, 0, 0, 0)
  | 8, 10 => Entry.off (0, 0, 0, 0, 0, 0)
  | 9, 8 => Entry.off (0, 0, 0, 0, 0, 0)
  | 9, 9 => Entry.diag 2
  | 9, 10 => Entry.off (0, 0, -1, 0, 0, 0)
  | 10, 6 => Entry.off (0, -1, 0, 0, 0, 0)
  | 10, 7 => Entry.off (0, 0, 0, 0, 0, -1)
  | 10, 8 => Entry.off (0, 0, 0, 0, 0, 0)
  | 10, 9 => Entry.off (0, 0, 1, 0, 0, 0)
  | 10, 10 => Entry.diag 3
  | _, _ => Entry.zero
def SixCase13Gauge (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ) : ℤ × ℤ × Bool → ℝ := fun v =>
  if v = (-1, -1, false) then 0 else
  if v = (0, -2, false) then θ (-1, -1, false) (0, -1, true) + (-θ (0, -2, false) (0, -1, true)) else
  if v = (1, -2, false) then θ (-1, -1, false) (0, -1, true) + (-θ (0, -2, false) (0, -1, true)) + θ (0, -2, false) (1, -2, true) + (-θ (1, -2, false) (1, -2, true)) else
  if v = (0, -1, false) then θ (-1, -1, false) (0, -1, true) + (-θ (0, -1, false) (0, -1, true)) else
  if v = (-1, 0, false) then θ (-1, -1, false) (-1, 0, true) + (-θ (-1, 0, false) (-1, 0, true)) else
  if v = (1, -1, false) then θ (-1, -1, false) (0, -1, true) + (-θ (0, -1, false) (0, -1, true)) + θ (0, -1, false) (1, -1, true) + (-θ (1, -1, false) (1, -1, true)) else
  if v = (0, 0, false) then θ (-1, -1, false) (-1, 0, true) + (-θ (-1, 0, false) (-1, 0, true)) + θ (-1, 0, false) (0, 0, true) + (-θ (0, 0, false) (0, 0, true)) else
  if v = (1, 0, false) then θ (-1, -1, false) (-1, 0, true) + (-θ (-1, 0, false) (-1, 0, true)) + θ (-1, 0, false) (0, 0, true) + (-θ (0, 0, false) (0, 0, true)) + θ (0, 0, false) (1, 0, true) + (-θ (1, 0, false) (1, 0, true)) else
  if v = (-1, 1, false) then θ (-1, -1, false) (-1, 0, true) + (-θ (-1, 0, false) (-1, 0, true)) + θ (-1, 0, false) (-1, 1, true) + (-θ (-1, 1, false) (-1, 1, true)) else
  if v = (-1, 2, false) then θ (-1, -1, false) (-1, 0, true) + (-θ (-1, 0, false) (-1, 0, true)) + θ (-1, 0, false) (-1, 1, true) + (-θ (-1, 1, false) (-1, 1, true)) + θ (-1, 1, false) (-1, 2, true) + (-θ (-1, 2, false) (-1, 2, true)) else
  if v = (0, 1, false) then θ (-1, -1, false) (-1, 0, true) + (-θ (-1, 0, false) (-1, 0, true)) + θ (-1, 0, false) (-1, 1, true) + (-θ (-1, 1, false) (-1, 1, true)) + θ (-1, 1, false) (0, 1, true) + (-θ (0, 1, false) (0, 1, true)) else
  if v = (-1, 0, true) then θ (-1, -1, false) (-1, 0, true) else
  if v = (-1, 1, true) then θ (-1, -1, false) (-1, 0, true) + (-θ (-1, 0, false) (-1, 0, true)) + θ (-1, 0, false) (-1, 1, true) else
  if v = (-1, 2, true) then θ (-1, -1, false) (-1, 0, true) + (-θ (-1, 0, false) (-1, 0, true)) + θ (-1, 0, false) (-1, 1, true) + (-θ (-1, 1, false) (-1, 1, true)) + θ (-1, 1, false) (-1, 2, true) else
  if v = (0, -1, true) then θ (-1, -1, false) (0, -1, true) else
  if v = (0, 0, true) then θ (-1, -1, false) (-1, 0, true) + (-θ (-1, 0, false) (-1, 0, true)) + θ (-1, 0, false) (0, 0, true) else
  if v = (0, 1, true) then θ (-1, -1, false) (-1, 0, true) + (-θ (-1, 0, false) (-1, 0, true)) + θ (-1, 0, false) (-1, 1, true) + (-θ (-1, 1, false) (-1, 1, true)) + θ (-1, 1, false) (0, 1, true) else
  if v = (0, 2, true) then θ (-1, -1, false) (-1, 0, true) + (-θ (-1, 0, false) (-1, 0, true)) + θ (-1, 0, false) (-1, 1, true) + (-θ (-1, 1, false) (-1, 1, true)) + θ (-1, 1, false) (-1, 2, true) + (-θ (-1, 2, false) (-1, 2, true)) + θ (-1, 2, false) (0, 2, true) else
  if v = (1, -2, true) then θ (-1, -1, false) (0, -1, true) + (-θ (0, -2, false) (0, -1, true)) + θ (0, -2, false) (1, -2, true) else
  if v = (1, -1, true) then θ (-1, -1, false) (0, -1, true) + (-θ (0, -1, false) (0, -1, true)) + θ (0, -1, false) (1, -1, true) else
  if v = (1, 0, true) then θ (-1, -1, false) (-1, 0, true) + (-θ (-1, 0, false) (-1, 0, true)) + θ (-1, 0, false) (0, 0, true) + (-θ (0, 0, false) (0, 0, true)) + θ (0, 0, false) (1, 0, true) else
  if v = (1, 1, true) then θ (-1, -1, false) (-1, 0, true) + (-θ (-1, 0, false) (-1, 0, true)) + θ (-1, 0, false) (-1, 1, true) + (-θ (-1, 1, false) (-1, 1, true)) + θ (-1, 1, false) (0, 1, true) + (-θ (0, 1, false) (0, 1, true)) + θ (0, 1, false) (1, 1, true) else
  0
def SixCase13Flux (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ) : Fin 6 → ℝ
  | ⟨0, _⟩ => θ (0, -1, false) (0, 0, true) + SixCase13Gauge θ (0, -1, false) - SixCase13Gauge θ (0, 0, true)
  | ⟨1, _⟩ => θ (0, 0, false) (0, 1, true) + SixCase13Gauge θ (0, 0, false) - SixCase13Gauge θ (0, 1, true)
  | ⟨2, _⟩ => θ (0, 1, false) (0, 2, true) + SixCase13Gauge θ (0, 1, false) - SixCase13Gauge θ (0, 2, true)
  | ⟨3, _⟩ => θ (1, -2, false) (1, -1, true) + SixCase13Gauge θ (1, -2, false) - SixCase13Gauge θ (1, -1, true)
  | ⟨4, _⟩ => θ (1, -1, false) (1, 0, true) + SixCase13Gauge θ (1, -1, false) - SixCase13Gauge θ (1, 0, true)
  | ⟨5, _⟩ => θ (1, 0, false) (1, 1, true) + SixCase13Gauge θ (1, 0, false) - SixCase13Gauge θ (1, 1, true)
lemma SixCase13Code_left : Function.LeftInverse SixCase13Code SixCase13V := by
  have h : ∀ x : Fin 11 ⊕ Fin 11, SixCase13Code (SixCase13V x) = x := by decide
  exact h

lemma SixCase13V_mem (x : Fin 11 ⊕ Fin 11) : SixCase13V x ∈ verts SixCase13H := by
  have h : ∀ x : Fin 11 ⊕ Fin 11, SixCase13V x ∈ verts SixCase13H := by decide
  exact h x

lemma SixCase13V_card : Fintype.card (Fin 11 ⊕ Fin 11) = (verts SixCase13H).card := by decide

noncomputable def SixCase13Equiv : Fin 11 ⊕ Fin 11 ≃ verts SixCase13H :=
  Equiv.ofBijective (fun x => ⟨SixCase13V x, SixCase13V_mem x⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun _ _ h => SixCase13Code_left.injective (congrArg Subtype.val h), by rw [Fintype.card_coe]; exact SixCase13V_card⟩)

lemma SixCase13Edge_LL (i j : Fin 11) : ¬ IsEdge SixCase13H (SixCase13L i) (SixCase13L j) := by
  have h : ∀ i j : Fin 11, ¬ IsEdge SixCase13H (SixCase13L i) (SixCase13L j) := by decide
  exact h i j
lemma SixCase13Edge_RR (i j : Fin 11) : ¬ IsEdge SixCase13H (SixCase13R i) (SixCase13R j) := by
  have h : ∀ i j : Fin 11, ¬ IsEdge SixCase13H (SixCase13R i) (SixCase13R j) := by decide
  exact h i j
lemma SixCase13Edge_LR (i : Fin 11) (j : Fin 11) : IsEdge SixCase13H (SixCase13L i) (SixCase13R j) ↔ SixCase13Adj i j=true := by
  have h : ∀ (i : Fin 11) (j : Fin 11), IsEdge SixCase13H (SixCase13L i) (SixCase13R j) ↔ SixCase13Adj i j=true := by decide
  exact h i j
lemma SixCase13Edge_RL (j : Fin 11) (i : Fin 11) : IsEdge SixCase13H (SixCase13R j) (SixCase13L i) ↔ SixCase13Adj i j=true := by
  have h : ∀ (i : Fin 11) (j : Fin 11), IsEdge SixCase13H (SixCase13R j) (SixCase13L i) ↔ SixCase13Adj i j=true := by decide
  exact h i j

lemma SixCase13EdgePhaseRow0 (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ)
    (k : Fin 11) (h : SixCase13Adj 0 k=true) :
    θ (SixCase13L 0) (SixCase13R k) + SixCase13Gauge θ (SixCase13L 0) - SixCase13Gauge θ (SixCase13R k) =
      dotVec (SixCase13Vec 0 k) (SixCase13Flux θ) := by
  fin_cases k <;> simp [SixCase13Adj] at h <;>
    simp [SixCase13L,SixCase13R,SixCase13Gauge,SixCase13Vec,SixCase13Flux,dotVec,zeroVec] <;> try ring

lemma SixCase13EdgePhaseRow1 (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ)
    (k : Fin 11) (h : SixCase13Adj 1 k=true) :
    θ (SixCase13L 1) (SixCase13R k) + SixCase13Gauge θ (SixCase13L 1) - SixCase13Gauge θ (SixCase13R k) =
      dotVec (SixCase13Vec 1 k) (SixCase13Flux θ) := by
  fin_cases k <;> simp [SixCase13Adj] at h <;>
    simp [SixCase13L,SixCase13R,SixCase13Gauge,SixCase13Vec,SixCase13Flux,dotVec,zeroVec] <;> try ring

lemma SixCase13EdgePhaseRow2 (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ)
    (k : Fin 11) (h : SixCase13Adj 2 k=true) :
    θ (SixCase13L 2) (SixCase13R k) + SixCase13Gauge θ (SixCase13L 2) - SixCase13Gauge θ (SixCase13R k) =
      dotVec (SixCase13Vec 2 k) (SixCase13Flux θ) := by
  fin_cases k <;> simp [SixCase13Adj] at h <;>
    simp [SixCase13L,SixCase13R,SixCase13Gauge,SixCase13Vec,SixCase13Flux,dotVec,zeroVec] <;> try ring

lemma SixCase13EdgePhaseRow3 (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ)
    (k : Fin 11) (h : SixCase13Adj 3 k=true) :
    θ (SixCase13L 3) (SixCase13R k) + SixCase13Gauge θ (SixCase13L 3) - SixCase13Gauge θ (SixCase13R k) =
      dotVec (SixCase13Vec 3 k) (SixCase13Flux θ) := by
  fin_cases k <;> simp [SixCase13Adj] at h <;>
    simp [SixCase13L,SixCase13R,SixCase13Gauge,SixCase13Vec,SixCase13Flux,dotVec,zeroVec] <;> try ring

lemma SixCase13EdgePhaseRow4 (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ)
    (k : Fin 11) (h : SixCase13Adj 4 k=true) :
    θ (SixCase13L 4) (SixCase13R k) + SixCase13Gauge θ (SixCase13L 4) - SixCase13Gauge θ (SixCase13R k) =
      dotVec (SixCase13Vec 4 k) (SixCase13Flux θ) := by
  fin_cases k <;> simp [SixCase13Adj] at h <;>
    simp [SixCase13L,SixCase13R,SixCase13Gauge,SixCase13Vec,SixCase13Flux,dotVec,zeroVec] <;> try ring

lemma SixCase13EdgePhaseRow5 (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ)
    (k : Fin 11) (h : SixCase13Adj 5 k=true) :
    θ (SixCase13L 5) (SixCase13R k) + SixCase13Gauge θ (SixCase13L 5) - SixCase13Gauge θ (SixCase13R k) =
      dotVec (SixCase13Vec 5 k) (SixCase13Flux θ) := by
  fin_cases k <;> simp [SixCase13Adj] at h <;>
    simp [SixCase13L,SixCase13R,SixCase13Gauge,SixCase13Vec,SixCase13Flux,dotVec,zeroVec] <;> try ring

lemma SixCase13EdgePhaseRow6 (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ)
    (k : Fin 11) (h : SixCase13Adj 6 k=true) :
    θ (SixCase13L 6) (SixCase13R k) + SixCase13Gauge θ (SixCase13L 6) - SixCase13Gauge θ (SixCase13R k) =
      dotVec (SixCase13Vec 6 k) (SixCase13Flux θ) := by
  fin_cases k <;> simp [SixCase13Adj] at h <;>
    simp [SixCase13L,SixCase13R,SixCase13Gauge,SixCase13Vec,SixCase13Flux,dotVec,zeroVec] <;> try ring

lemma SixCase13EdgePhaseRow7 (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ)
    (k : Fin 11) (h : SixCase13Adj 7 k=true) :
    θ (SixCase13L 7) (SixCase13R k) + SixCase13Gauge θ (SixCase13L 7) - SixCase13Gauge θ (SixCase13R k) =
      dotVec (SixCase13Vec 7 k) (SixCase13Flux θ) := by
  fin_cases k <;> simp [SixCase13Adj] at h <;>
    simp [SixCase13L,SixCase13R,SixCase13Gauge,SixCase13Vec,SixCase13Flux,dotVec,zeroVec] <;> try ring

lemma SixCase13EdgePhaseRow8 (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ)
    (k : Fin 11) (h : SixCase13Adj 8 k=true) :
    θ (SixCase13L 8) (SixCase13R k) + SixCase13Gauge θ (SixCase13L 8) - SixCase13Gauge θ (SixCase13R k) =
      dotVec (SixCase13Vec 8 k) (SixCase13Flux θ) := by
  fin_cases k <;> simp [SixCase13Adj] at h <;>
    simp [SixCase13L,SixCase13R,SixCase13Gauge,SixCase13Vec,SixCase13Flux,dotVec,zeroVec] <;> try ring

lemma SixCase13EdgePhaseRow9 (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ)
    (k : Fin 11) (h : SixCase13Adj 9 k=true) :
    θ (SixCase13L 9) (SixCase13R k) + SixCase13Gauge θ (SixCase13L 9) - SixCase13Gauge θ (SixCase13R k) =
      dotVec (SixCase13Vec 9 k) (SixCase13Flux θ) := by
  fin_cases k <;> simp [SixCase13Adj] at h <;>
    simp [SixCase13L,SixCase13R,SixCase13Gauge,SixCase13Vec,SixCase13Flux,dotVec,zeroVec] <;> try ring

lemma SixCase13EdgePhaseRow10 (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ)
    (k : Fin 11) (h : SixCase13Adj 10 k=true) :
    θ (SixCase13L 10) (SixCase13R k) + SixCase13Gauge θ (SixCase13L 10) - SixCase13Gauge θ (SixCase13R k) =
      dotVec (SixCase13Vec 10 k) (SixCase13Flux θ) := by
  fin_cases k <;> simp [SixCase13Adj] at h <;>
    simp [SixCase13L,SixCase13R,SixCase13Gauge,SixCase13Vec,SixCase13Flux,dotVec,zeroVec] <;> try ring

lemma SixCase13Edge_phase (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ) (i : Fin 11) (j : Fin 11) (h : SixCase13Adj i j=true) :
    θ (SixCase13L i) (SixCase13R j) + SixCase13Gauge θ (SixCase13L i) - SixCase13Gauge θ (SixCase13R j) =
      dotVec (SixCase13Vec i j) (SixCase13Flux θ) := by
  fin_cases i
  · exact SixCase13EdgePhaseRow0 θ j h
  · exact SixCase13EdgePhaseRow1 θ j h
  · exact SixCase13EdgePhaseRow2 θ j h
  · exact SixCase13EdgePhaseRow3 θ j h
  · exact SixCase13EdgePhaseRow4 θ j h
  · exact SixCase13EdgePhaseRow5 θ j h
  · exact SixCase13EdgePhaseRow6 θ j h
  · exact SixCase13EdgePhaseRow7 θ j h
  · exact SixCase13EdgePhaseRow8 θ j h
  · exact SixCase13EdgePhaseRow9 θ j h
  · exact SixCase13EdgePhaseRow10 θ j h

lemma SixCase13Diag : ∀ i, SixCase13M i i = Entry.diag ((common SixCase13Adj i i).card : ℤ) := by
  intro i;fin_cases i <;> decide +kernel

lemma SixCase13OffRow0 : ∀ k, (0:Fin 11)≠k →
    (common SixCase13Adj (0:Fin 11) k=∅ ∧ SixCase13M (0:Fin 11) k=Entry.zero) ∨
    ∃ j : Fin 11, common SixCase13Adj (0:Fin 11) k={j} ∧ SixCase13M (0:Fin 11) k=Entry.off (addVec (SixCase13Vec (0:Fin 11) j) (negVec (SixCase13Vec k j))) := by decide +kernel

lemma SixCase13OffRow1 : ∀ k, (1:Fin 11)≠k →
    (common SixCase13Adj (1:Fin 11) k=∅ ∧ SixCase13M (1:Fin 11) k=Entry.zero) ∨
    ∃ j : Fin 11, common SixCase13Adj (1:Fin 11) k={j} ∧ SixCase13M (1:Fin 11) k=Entry.off (addVec (SixCase13Vec (1:Fin 11) j) (negVec (SixCase13Vec k j))) := by decide +kernel

lemma SixCase13OffRow2 : ∀ k, (2:Fin 11)≠k →
    (common SixCase13Adj (2:Fin 11) k=∅ ∧ SixCase13M (2:Fin 11) k=Entry.zero) ∨
    ∃ j : Fin 11, common SixCase13Adj (2:Fin 11) k={j} ∧ SixCase13M (2:Fin 11) k=Entry.off (addVec (SixCase13Vec (2:Fin 11) j) (negVec (SixCase13Vec k j))) := by decide +kernel

lemma SixCase13OffRow3 : ∀ k, (3:Fin 11)≠k →
    (common SixCase13Adj (3:Fin 11) k=∅ ∧ SixCase13M (3:Fin 11) k=Entry.zero) ∨
    ∃ j : Fin 11, common SixCase13Adj (3:Fin 11) k={j} ∧ SixCase13M (3:Fin 11) k=Entry.off (addVec (SixCase13Vec (3:Fin 11) j) (negVec (SixCase13Vec k j))) := by decide +kernel

lemma SixCase13OffRow4 : ∀ k, (4:Fin 11)≠k →
    (common SixCase13Adj (4:Fin 11) k=∅ ∧ SixCase13M (4:Fin 11) k=Entry.zero) ∨
    ∃ j : Fin 11, common SixCase13Adj (4:Fin 11) k={j} ∧ SixCase13M (4:Fin 11) k=Entry.off (addVec (SixCase13Vec (4:Fin 11) j) (negVec (SixCase13Vec k j))) := by decide +kernel

lemma SixCase13OffRow5 : ∀ k, (5:Fin 11)≠k →
    (common SixCase13Adj (5:Fin 11) k=∅ ∧ SixCase13M (5:Fin 11) k=Entry.zero) ∨
    ∃ j : Fin 11, common SixCase13Adj (5:Fin 11) k={j} ∧ SixCase13M (5:Fin 11) k=Entry.off (addVec (SixCase13Vec (5:Fin 11) j) (negVec (SixCase13Vec k j))) := by decide +kernel

lemma SixCase13OffRow6 : ∀ k, (6:Fin 11)≠k →
    (common SixCase13Adj (6:Fin 11) k=∅ ∧ SixCase13M (6:Fin 11) k=Entry.zero) ∨
    ∃ j : Fin 11, common SixCase13Adj (6:Fin 11) k={j} ∧ SixCase13M (6:Fin 11) k=Entry.off (addVec (SixCase13Vec (6:Fin 11) j) (negVec (SixCase13Vec k j))) := by decide +kernel

lemma SixCase13OffRow7 : ∀ k, (7:Fin 11)≠k →
    (common SixCase13Adj (7:Fin 11) k=∅ ∧ SixCase13M (7:Fin 11) k=Entry.zero) ∨
    ∃ j : Fin 11, common SixCase13Adj (7:Fin 11) k={j} ∧ SixCase13M (7:Fin 11) k=Entry.off (addVec (SixCase13Vec (7:Fin 11) j) (negVec (SixCase13Vec k j))) := by decide +kernel

lemma SixCase13OffRow8 : ∀ k, (8:Fin 11)≠k →
    (common SixCase13Adj (8:Fin 11) k=∅ ∧ SixCase13M (8:Fin 11) k=Entry.zero) ∨
    ∃ j : Fin 11, common SixCase13Adj (8:Fin 11) k={j} ∧ SixCase13M (8:Fin 11) k=Entry.off (addVec (SixCase13Vec (8:Fin 11) j) (negVec (SixCase13Vec k j))) := by decide +kernel

lemma SixCase13OffRow9 : ∀ k, (9:Fin 11)≠k →
    (common SixCase13Adj (9:Fin 11) k=∅ ∧ SixCase13M (9:Fin 11) k=Entry.zero) ∨
    ∃ j : Fin 11, common SixCase13Adj (9:Fin 11) k={j} ∧ SixCase13M (9:Fin 11) k=Entry.off (addVec (SixCase13Vec (9:Fin 11) j) (negVec (SixCase13Vec k j))) := by decide +kernel

lemma SixCase13OffRow10 : ∀ k, (10:Fin 11)≠k →
    (common SixCase13Adj (10:Fin 11) k=∅ ∧ SixCase13M (10:Fin 11) k=Entry.zero) ∨
    ∃ j : Fin 11, common SixCase13Adj (10:Fin 11) k={j} ∧ SixCase13M (10:Fin 11) k=Entry.off (addVec (SixCase13Vec (10:Fin 11) j) (negVec (SixCase13Vec k j))) := by decide +kernel

lemma SixCase13Off : ∀ i k, i≠k →
    (common SixCase13Adj i k=∅ ∧ SixCase13M i k=Entry.zero) ∨
    ∃ j : Fin 11, common SixCase13Adj i k={j} ∧ SixCase13M i k=Entry.off (addVec (SixCase13Vec i j) (negVec (SixCase13Vec k j))) := by
  intro i
  fin_cases i
  · exact SixCase13OffRow0
  · exact SixCase13OffRow1
  · exact SixCase13OffRow2
  · exact SixCase13OffRow3
  · exact SixCase13OffRow4
  · exact SixCase13OffRow5
  · exact SixCase13OffRow6
  · exact SixCase13OffRow7
  · exact SixCase13OffRow8
  · exact SixCase13OffRow9
  · exact SixCase13OffRow10

lemma SixCase13NoDiag (i k : Fin 11) (d : ℤ) (h : SixCase13M i k=Entry.diag d) : i=k := by
  by_contra hn
  rcases SixCase13Off i k hn with ⟨_, hz⟩ | ⟨j,_,ho⟩
  · rw [hz] at h; contradiction
  · rw [ho] at h; contradiction

theorem SixCase13BoundFromPolys
    (up : UPoly) (cert : List CertRow)
    (detEq : detFuel 11 SixCase13M (List.finRange 11) 0 = up)
    (compEq : normUP up = normCert cert)
    (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ) (hskew : ∀ u v, θ v u = -θ u v) :
    traceAbs (hamiltonian SixCase13H θ) ≤ traceAbs (hamiltonian SixCase13H fun _ _ => 0) := by
  rw [← OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1.traceAbs_gauge SixCase13H θ (SixCase13Gauge θ)]
  let B := codedB SixCase13Adj SixCase13Vec
  have hrew : ∀ φ : Fin 6 → ℝ, ∀ θ' : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ,
      (∀ u v, θ' v u = -θ' u v) →
      (∀ i j, SixCase13Adj i j = true → θ' (SixCase13L i) (SixCase13R j) = dotVec (SixCase13Vec i j) φ) →
      traceAbs (hamiltonian SixCase13H θ') = traceAbs (Matrix.fromBlocks (0 : Matrix (Fin 11) (Fin 11) ℂ) (B φ) (B φ)ᴴ (0 : Matrix (Fin 11) (Fin 11) ℂ)) := by
    intro φ θ' hsk' hph'
    apply traceAbs_reindex_eq SixCase13Equiv
    ext x y
    rcases x with i | j <;> rcases y with k | l
    · simp [Matrix.reindex_apply, Matrix.submatrix_apply, SixCase13Equiv, SixCase13V, hamiltonian, SixCase13Edge_LL]
    · change hamiltonian SixCase13H θ' ⟨SixCase13L i, SixCase13V_mem (Sum.inl i)⟩ ⟨SixCase13R l, SixCase13V_mem (Sum.inr l)⟩ = B φ i l
      simp only [hamiltonian, SixCase13Edge_LR, B,codedB,phaseEntry]
      split_ifs with h
      · rw [hph' i l h]
      · rfl
    · change hamiltonian SixCase13H θ' ⟨SixCase13R j, SixCase13V_mem (Sum.inr j)⟩ ⟨SixCase13L k, SixCase13V_mem (Sum.inl k)⟩ = star (B φ k j)
      simp only [hamiltonian, SixCase13Edge_RL, B,codedB,phaseEntry]
      split_ifs with h
      · rw [hsk' (SixCase13L k) (SixCase13R j), hph' k j h, Complex.star_def, ← Complex.exp_conj]; congr 1; simp
      · simp
    · simp [Matrix.reindex_apply, Matrix.submatrix_apply, SixCase13Equiv, SixCase13V, hamiltonian, SixCase13Edge_RR]
  rw [hrew (SixCase13Flux θ) (fun u v => θ u v + SixCase13Gauge θ u - SixCase13Gauge θ v) (fun u v => by rw [hskew v u]; ring) (fun i j h => SixCase13Edge_phase θ i j h)]
  rw [hrew (fun _ => 0) (fun _ _ => 0) (fun _ _ => by ring) (fun i j _ => by simp [dotVec])]
  apply traceAbs_bipartite_le_of_det_le
  intro t ht
  have hd : ∀ φ : Fin 6 → ℝ, (Matrix.det ((1 : Matrix (Fin 11) (Fin 11) ℂ) + ((t ^ 2 : ℝ) : ℂ) • (B φ * (B φ)ᴴ))).re = evalUPR φ up (t ^ 2) := by
    intro φ
    have H := detFuel_eq_det (M := SixCase13M) (φ := φ) (u := ((t ^ 2 : ℝ) : ℂ)) (A := B φ * (B φ)ᴴ)
      (fun i => ⟨_, SixCase13Diag i⟩) SixCase13NoDiag
      (fun i k => BBH_eq SixCase13Adj SixCase13Vec SixCase13M SixCase13Diag SixCase13Off φ i k)
    rw [← H, detEq,evalUP_re]
  rw [hd (SixCase13Flux θ), hd (fun _ => 0)]
  exact evalUPR_le_cert (SixCase13Flux θ) up cert (t^2) (sq_nonneg t) compEq

end Astra2.BenzenoidSix
end
namespace Astra2.BenzenoidSix
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
theorem SixCase13ActualBound
    (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ)
    (hskew : ∀ u v, θ v u = -θ u v) :
    traceAbs (hamiltonian SixCase13H θ) ≤ traceAbs (hamiltonian SixCase13H fun _ _=>0) := by
  apply SixCase13BoundFromPolys SixGap13UP SixGap13Cert _ SixGap13CompEq θ hskew
  have hm : SixCase13M=SixDet13M := rfl
  have hu : SixDet13UP=SixGap13UP := rfl
  rw [hm,←hu]
  exact SixDet13Eq

end Astra2.BenzenoidSix

open OMA.S_benzenoid_zero_flux_minimises_huckel_energy Astra2.BenzenoidSix in
theorem OMA.solution : OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro θ hθ
  exact SixCase13ActualBound θ hθ
