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
local instance BenzenoidSixGap23PartitionedV1LPDec : DecidableEq LPoly := lpDecEq

def SixGap23Row0 : LPoly := [(1,(0,0,0,0,0,0))]
def SixGap23CertRow0 : CertRow := ([],[])
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixGap23CompRow0 :
    normGapLP SixGap23Row0 = normGapLP (compLP SixGap23CertRow0.1 SixGap23CertRow0.2) := by decide +kernel

def SixGap23Row1 : LPoly := [(27,(0,0,0,0,0,0))]
def SixGap23CertRow1 : CertRow := ([],[])
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixGap23CompRow1 :
    normGapLP SixGap23Row1 = normGapLP (compLP SixGap23CertRow1.1 SixGap23CertRow1.2) := by decide +kernel

def SixGap23Row2 : LPoly := [(309,(0,0,0,0,0,0))]
def SixGap23CertRow2 : CertRow := ([],[])
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixGap23CompRow2 :
    normGapLP SixGap23Row2 = normGapLP (compLP SixGap23CertRow2.1 SixGap23CertRow2.2) := by decide +kernel

def SixGap23Row3 : LPoly := [(1,(-1,0,0,0,0,0)),(1,(-1,0,0,1,0,0)),(1,(0,-1,0,0,0,0)),(1,(0,-1,0,0,1,0)),(1,(0,0,-1,0,0,0)),(1,(0,0,0,-1,0,1)),(1961,(0,0,0,0,0,0)),(1,(0,0,0,1,0,-1)),(1,(0,0,1,0,0,0)),(1,(0,1,0,0,-1,0)),(1,(0,1,0,0,0,0)),(1,(1,0,0,-1,0,0)),(1,(1,0,0,0,0,0))]
def SixGap23CertRow3 : CertRow := ([],[(2,(0,0,0,1,0,-1)),(2,(0,1,0,0,-1,0)),(2,(1,0,0,-1,0,0)),(2,(0,0,-1,0,0,0)),(2,(0,-1,0,0,0,0)),(2,(-1,0,0,0,0,0))])
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixGap23CompRow3 :
    normGapLP SixGap23Row3 = normGapLP (compLP SixGap23CertRow3.1 SixGap23CertRow3.2) := by decide +kernel

def SixGap23Row4 : LPoly := [(18,(-1,0,0,0,0,0)),(16,(-1,0,0,1,0,0)),(16,(0,-1,0,0,0,0)),(16,(0,-1,0,0,1,0)),(18,(0,0,-1,0,0,0)),(18,(0,0,0,-1,0,1)),(7578,(0,0,0,0,0,0)),(18,(0,0,0,1,0,-1)),(18,(0,0,1,0,0,0)),(16,(0,1,0,0,-1,0)),(16,(0,1,0,0,0,0)),(16,(1,0,0,-1,0,0)),(18,(1,0,0,0,0,0))]
def SixGap23CertRow4 : CertRow := ([],[(36,(0,0,0,1,0,-1)),(32,(0,1,0,0,-1,0)),(32,(1,0,0,-1,0,0)),(36,(0,0,-1,0,0,0)),(32,(0,-1,0,0,0,0)),(36,(-1,0,0,0,0,0))])
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixGap23CompRow4 :
    normGapLP SixGap23Row4 = normGapLP (compLP SixGap23CertRow4.1 SixGap23CertRow4.2) := by decide +kernel

def typedRow0 : LPoly := [(1,(-1,-1,0,0,0,0)),(1,(-1,-1,0,1,1,0)),(127,(-1,0,0,0,0,0)),(1,(-1,0,0,0,0,1)),(102,(-1,0,0,1,0,0)),(1,(-1,1,0,1,0,0)),(1,(0,-1,-1,0,0,0)),(1,(0,-1,0,-1,1,1)),(102,(0,-1,0,0,0,0)),(102,(0,-1,0,0,1,0)),(1,(0,-1,1,0,1,0)),(127,(0,0,-1,0,0,0)),(1,(0,0,0,-1,0,0)),(127,(0,0,0,-1,0,1)),(1,(0,0,0,0,-1,0)),(18426,(0,0,0,0,0,0)),(1,(0,0,0,0,1,0)),(127,(0,0,0,1,0,-1)),(1,(0,0,0,1,0,0)),(127,(0,0,1,0,0,0))]
def typedRow1 : LPoly := [(1,(0,1,-1,0,-1,0)),(102,(0,1,0,0,-1,0)),(102,(0,1,0,0,0,0)),(1,(0,1,0,1,-1,-1)),(1,(0,1,1,0,0,0)),(1,(1,-1,0,-1,0,0)),(102,(1,0,0,-1,0,0)),(1,(1,0,0,0,0,-1)),(127,(1,0,0,0,0,0)),(1,(1,1,0,-1,-1,0)),(1,(1,1,0,0,0,0))]
def SixGap23Row5 : LPoly := (typedRow0++typedRow1)
def SixGap23CertRow5 : CertRow := ([],[(254,(0,0,0,1,0,-1)),(204,(0,1,0,0,-1,0)),(2,(0,1,0,1,-1,-1)),(204,(1,0,0,-1,0,0)),(2,(1,0,0,0,0,-1)),(2,(1,1,0,-1,-1,0)),(254,(0,0,-1,0,0,0)),(2,(0,1,-1,0,-1,0)),(204,(0,-1,0,0,0,0)),(2,(0,0,0,0,-1,0)),(2,(1,-1,0,-1,0,0)),(2,(0,-1,-1,0,0,0)),(254,(-1,0,0,0,0,0)),(2,(0,0,0,-1,0,0)),(2,(-1,-1,0,0,0,0))])
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixGap23CompRow5 :
    normGapLP SixGap23Row5 = normGapLP (compLP SixGap23CertRow5.1 SixGap23CertRow5.2) := by decide +kernel

def typedRow2 : LPoly := [(12,(-1,-1,0,0,0,0)),(1,(-1,-1,0,0,1,0)),(-1,(-1,-1,0,0,1,1)),(10,(-1,-1,0,1,1,0)),(1,(-1,0,-1,0,0,0)),(1,(-1,0,-1,1,0,0)),(1,(-1,0,0,-1,0,1)),(448,(-1,0,0,0,0,0)),(12,(-1,0,0,0,0,1)),(1,(-1,0,0,1,0,-1)),(332,(-1,0,0,1,0,0)),(-1,(-1,0,0,1,1,0)),(1,(-1,0,1,0,0,0)),(1,(-1,0,1,1,0,0)),(1,(-1,1,0,0,-1,0)),(10,(-1,1,0,1,0,0)),(12,(0,-1,-1,0,0,0)),(-1,(0,-1,0,-1,0,0)),(1,(0,-1,0,-1,0,1)),(12,(0,-1,0,-1,1,1))]
def typedRow3 : LPoly := [(332,(0,-1,0,0,0,0)),(332,(0,-1,0,0,1,0)),(1,(0,-1,0,1,0,-1)),(12,(0,-1,1,0,1,0)),(1,(0,0,-1,-1,0,1)),(-1,(0,0,-1,0,-1,0)),(448,(0,0,-1,0,0,0)),(1,(0,0,-1,1,0,-1)),(12,(0,0,0,-1,0,0)),(448,(0,0,0,-1,0,1)),(10,(0,0,0,0,-1,0)),(28127,(0,0,0,0,0,0)),(10,(0,0,0,0,1,0)),(448,(0,0,0,1,0,-1)),(12,(0,0,0,1,0,0)),(1,(0,0,1,-1,0,1)),(448,(0,0,1,0,0,0)),(-1,(0,0,1,0,1,0)),(1,(0,0,1,1,0,-1)),(12,(0,1,-1,0,-1,0))]
def typedRow4 : LPoly := [(1,(0,1,0,-1,0,1)),(332,(0,1,0,0,-1,0)),(332,(0,1,0,0,0,0)),(12,(0,1,0,1,-1,-1)),(1,(0,1,0,1,0,-1)),(-1,(0,1,0,1,0,0)),(12,(0,1,1,0,0,0)),(10,(1,-1,0,-1,0,0)),(1,(1,-1,0,0,1,0)),(1,(1,0,-1,-1,0,0)),(1,(1,0,-1,0,0,0)),(-1,(1,0,0,-1,-1,0)),(332,(1,0,0,-1,0,0)),(1,(1,0,0,-1,0,1)),(12,(1,0,0,0,0,-1)),(448,(1,0,0,0,0,0)),(1,(1,0,0,1,0,-1)),(1,(1,0,1,-1,0,0)),(1,(1,0,1,0,0,0)),(10,(1,1,0,-1,-1,0))]
def typedRow5 : LPoly := [(-1,(1,1,0,0,-1,-1)),(1,(1,1,0,0,-1,0)),(12,(1,1,0,0,0,0))]
def SixGap23Row6 : LPoly := ((typedRow2++typedRow3)++(typedRow4++typedRow5))
def typedRow6 : Residual := [(896,(0,0,0,1,0,-1)),(660,(0,1,0,0,-1,0)),(24,(0,1,0,1,-1,-1)),(656,(1,0,0,-1,0,0)),(20,(1,0,0,0,0,-1)),(20,(1,1,0,-1,-1,0)),(2,(-1,0,-1,1,0,0)),(2,(0,0,-1,-1,0,1)),(896,(0,0,-1,0,0,0)),(2,(0,0,-1,1,0,-1)),(20,(0,1,-1,0,-1,0)),(2,(1,0,-1,-1,0,0)),(2,(0,-1,0,-1,0,1)),(660,(0,-1,0,0,0,0)),(2,(0,-1,0,1,0,-1)),(16,(0,0,0,0,-1,0)),(20,(1,-1,0,-1,0,0)),(24,(0,-1,-1,0,0,0)),(2,(-1,0,1,0,0,0)),(2,(-1,-1,0,0,1,0))]
def typedRow7 : Residual := [(2,(-1,0,0,-1,0,1)),(896,(-1,0,0,0,0,0)),(2,(-1,0,0,1,0,-1)),(2,(-1,1,0,0,-1,0)),(24,(0,0,0,-1,0,0)),(2,(-1,0,-1,0,0,0)),(20,(-1,-1,0,0,0,0))]
def SixGap23CertRow6 : CertRow := ([(2,(0,1,0,0,-1,0),(1,0,0,0,0,-1)),(2,(1,0,0,-1,0,0),(0,0,0,0,-1,0)),(2,(0,1,-1,0,-1,0),(0,-1,0,0,0,0)),(2,(1,0,0,-1,0,0),(-1,-1,0,0,0,0))],(typedRow6++typedRow7))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixGap23CompRow6 :
    normGapLP SixGap23Row6 = normGapLP (compLP SixGap23CertRow6.1 SixGap23CertRow6.2) := by decide +kernel

def typedRow8 : LPoly := [(1,(-1,-1,-1,0,0,0)),(52,(-1,-1,0,0,0,0)),(8,(-1,-1,0,0,1,0)),(-8,(-1,-1,0,0,1,1)),(37,(-1,-1,0,1,1,0)),(1,(-1,-1,1,1,1,0)),(9,(-1,0,-1,0,0,0)),(8,(-1,0,-1,1,0,0)),(9,(-1,0,0,-1,0,1)),(1,(-1,0,0,0,-1,0)),(835,(-1,0,0,0,0,0)),(52,(-1,0,0,0,0,1)),(1,(-1,0,0,0,1,1)),(9,(-1,0,0,1,0,-1)),(586,(-1,0,0,1,0,0)),(-6,(-1,0,0,1,1,0)),(9,(-1,0,1,0,0,0)),(8,(-1,0,1,1,0,0)),(1,(-1,0,1,1,1,0)),(8,(-1,1,0,0,-1,0))]
def typedRow9 : LPoly := [(1,(-1,1,0,0,0,1)),(37,(-1,1,0,1,0,0)),(1,(-1,1,1,1,0,0)),(52,(0,-1,-1,0,0,0)),(-8,(0,-1,0,-1,0,0)),(8,(0,-1,0,-1,0,1)),(52,(0,-1,0,-1,1,1)),(586,(0,-1,0,0,0,0)),(586,(0,-1,0,0,1,0)),(8,(0,-1,0,1,0,-1)),(1,(0,-1,0,1,1,0)),(1,(0,-1,1,-1,1,1)),(52,(0,-1,1,0,1,0)),(9,(0,0,-1,-1,0,1)),(-8,(0,0,-1,0,-1,0)),(835,(0,0,-1,0,0,0)),(9,(0,0,-1,1,0,-1)),(1,(0,0,0,-1,-1,0)),(52,(0,0,0,-1,0,0)),(835,(0,0,0,-1,0,1))]
def typedRow10 : LPoly := [(1,(0,0,0,-1,1,1)),(37,(0,0,0,0,-1,0)),(1,(0,0,0,0,0,-1)),(26079,(0,0,0,0,0,0)),(1,(0,0,0,0,0,1)),(37,(0,0,0,0,1,0)),(1,(0,0,0,1,-1,-1)),(835,(0,0,0,1,0,-1)),(52,(0,0,0,1,0,0)),(1,(0,0,0,1,1,0)),(9,(0,0,1,-1,0,1)),(835,(0,0,1,0,0,0)),(-8,(0,0,1,0,1,0)),(9,(0,0,1,1,0,-1)),(52,(0,1,-1,0,-1,0)),(1,(0,1,-1,1,-1,-1)),(1,(0,1,0,-1,-1,0)),(8,(0,1,0,-1,0,1)),(586,(0,1,0,0,-1,0)),(586,(0,1,0,0,0,0))]
def typedRow11 : LPoly := [(52,(0,1,0,1,-1,-1)),(8,(0,1,0,1,0,-1)),(-8,(0,1,0,1,0,0)),(52,(0,1,1,0,0,0)),(1,(1,-1,-1,-1,0,0)),(37,(1,-1,0,-1,0,0)),(1,(1,-1,0,0,0,-1)),(8,(1,-1,0,0,1,0)),(1,(1,0,-1,-1,-1,0)),(8,(1,0,-1,-1,0,0)),(9,(1,0,-1,0,0,0)),(-6,(1,0,0,-1,-1,0)),(586,(1,0,0,-1,0,0)),(9,(1,0,0,-1,0,1)),(1,(1,0,0,0,-1,-1)),(52,(1,0,0,0,0,-1)),(835,(1,0,0,0,0,0)),(1,(1,0,0,0,1,0)),(9,(1,0,0,1,0,-1)),(8,(1,0,1,-1,0,0))]
def typedRow12 : LPoly := [(9,(1,0,1,0,0,0)),(1,(1,1,-1,-1,-1,0)),(37,(1,1,0,-1,-1,0)),(-8,(1,1,0,0,-1,-1)),(8,(1,1,0,0,-1,0)),(52,(1,1,0,0,0,0)),(1,(1,1,1,0,0,0))]
def SixGap23Row7 : LPoly := ((typedRow8++typedRow9)++(typedRow10++(typedRow11++typedRow12)))
def typedRow13 : Residual := [(1670,(0,0,0,1,0,-1)),(1116,(0,1,0,0,-1,0)),(104,(0,1,0,1,-1,-1)),(1140,(1,0,0,-1,0,0)),(72,(1,0,0,0,0,-1)),(74,(1,1,0,-1,-1,0)),(16,(-1,0,-1,1,0,0)),(18,(0,0,-1,-1,0,1)),(1670,(0,0,-1,0,0,0)),(18,(0,0,-1,1,0,-1)),(72,(0,1,-1,0,-1,0)),(2,(0,1,-1,1,-1,-1)),(16,(1,0,-1,-1,0,0)),(2,(1,1,-1,-1,-1,0)),(16,(0,-1,0,-1,0,1)),(1140,(0,-1,0,0,0,0)),(16,(0,-1,0,1,0,-1)),(74,(0,0,0,0,-1,0)),(2,(0,0,0,1,-1,-1)),(50,(1,-1,0,-1,0,0))]
def typedRow14 : Residual := [(2,(1,-1,0,0,0,-1)),(2,(1,0,0,0,-1,-1)),(104,(0,-1,-1,0,0,0)),(2,(1,-1,-1,-1,0,0)),(2,(1,0,-1,-1,-1,0)),(18,(-1,0,1,0,0,0)),(16,(-1,-1,0,0,1,0)),(18,(-1,0,0,-1,0,1)),(1670,(-1,0,0,0,0,0)),(18,(-1,0,0,1,0,-1)),(16,(-1,1,0,0,-1,0)),(104,(0,0,0,-1,0,0)),(2,(0,0,0,0,0,-1)),(2,(0,1,0,-1,-1,0)),(18,(-1,0,-1,0,0,0)),(72,(-1,-1,0,0,0,0)),(2,(-1,0,0,0,-1,0)),(2,(0,0,0,-1,-1,0)),(2,(-1,-1,-1,0,0,0))]
def SixGap23CertRow7 : CertRow := ([(16,(0,1,0,0,-1,0),(1,0,0,0,0,-1)),(12,(0,1,0,0,-1,0),(1,-1,0,-1,0,0)),(16,(0,1,-1,0,-1,0),(0,-1,0,0,0,0)),(16,(1,0,0,-1,0,0),(-1,-1,0,0,0,0))],(typedRow13++typedRow14))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixGap23CompRow7 :
    normGapLP SixGap23Row7 = normGapLP (compLP SixGap23CertRow7.1 SixGap23CertRow7.2) := by decide +kernel

def typedRow15 : LPoly := [(8,(-1,-1,-1,0,0,0)),(1,(-1,-1,0,-1,0,1)),(1,(-1,-1,0,-1,1,1)),(99,(-1,-1,0,0,0,0)),(22,(-1,-1,0,0,1,0)),(-21,(-1,-1,0,0,1,1)),(1,(-1,-1,0,1,0,-1)),(62,(-1,-1,0,1,1,0)),(1,(-1,-1,1,0,1,0)),(-1,(-1,-1,1,0,1,1)),(6,(-1,-1,1,1,1,0)),(-1,(-1,0,-1,0,-1,0)),(24,(-1,0,-1,0,0,0)),(1,(-1,0,-1,0,0,1)),(22,(-1,0,-1,1,0,0)),(24,(-1,0,0,-1,0,1)),(6,(-1,0,0,0,-1,0)),(798,(-1,0,0,0,0,0)),(99,(-1,0,0,0,0,1)),(5,(-1,0,0,0,1,1))]
def typedRow16 : LPoly := [(24,(-1,0,0,1,0,-1)),(548,(-1,0,0,1,0,0)),(-12,(-1,0,0,1,1,0)),(24,(-1,0,1,0,0,0)),(1,(-1,0,1,0,0,1)),(-1,(-1,0,1,0,1,1)),(22,(-1,0,1,1,0,0)),(5,(-1,0,1,1,1,0)),(1,(-1,1,-1,0,-1,0)),(22,(-1,1,0,0,-1,0)),(6,(-1,1,0,0,0,1)),(1,(-1,1,0,1,-1,-1)),(62,(-1,1,0,1,0,0)),(6,(-1,1,1,1,0,0)),(-1,(0,-1,-1,-1,0,0)),(1,(0,-1,-1,-1,0,1)),(99,(0,-1,-1,0,0,0)),(1,(0,-1,-1,1,0,-1)),(-21,(0,-1,0,-1,0,0)),(22,(0,-1,0,-1,0,1))]
def typedRow17 : LPoly := [(99,(0,-1,0,-1,1,1)),(-1,(0,-1,0,0,0,-1)),(548,(0,-1,0,0,0,0)),(548,(0,-1,0,0,1,0)),(-1,(0,-1,0,0,1,1)),(22,(0,-1,0,1,0,-1)),(6,(0,-1,0,1,1,0)),(8,(0,-1,1,-1,1,1)),(99,(0,-1,1,0,1,0)),(-1,(0,0,-1,-1,-1,0)),(1,(0,0,-1,-1,0,0)),(24,(0,0,-1,-1,0,1)),(-21,(0,0,-1,0,-1,0)),(798,(0,0,-1,0,0,0)),(-1,(0,0,-1,1,-1,-1)),(24,(0,0,-1,1,0,-1)),(1,(0,0,-1,1,0,0)),(5,(0,0,0,-1,-1,0)),(99,(0,0,0,-1,0,0)),(798,(0,0,0,-1,0,1))]
def typedRow18 : LPoly := [(6,(0,0,0,-1,1,1)),(-1,(0,0,0,0,-1,-1)),(62,(0,0,0,0,-1,0)),(8,(0,0,0,0,0,-1)),(13659,(0,0,0,0,0,0)),(8,(0,0,0,0,0,1)),(62,(0,0,0,0,1,0)),(-1,(0,0,0,0,1,1)),(6,(0,0,0,1,-1,-1)),(798,(0,0,0,1,0,-1)),(99,(0,0,0,1,0,0)),(5,(0,0,0,1,1,0)),(1,(0,0,1,-1,0,0)),(24,(0,0,1,-1,0,1)),(-1,(0,0,1,-1,1,1)),(798,(0,0,1,0,0,0)),(-21,(0,0,1,0,1,0)),(24,(0,0,1,1,0,-1)),(1,(0,0,1,1,0,0)),(-1,(0,0,1,1,1,0))]
def typedRow19 : LPoly := [(99,(0,1,-1,0,-1,0)),(8,(0,1,-1,1,-1,-1)),(6,(0,1,0,-1,-1,0)),(22,(0,1,0,-1,0,1)),(-1,(0,1,0,0,-1,-1)),(548,(0,1,0,0,-1,0)),(548,(0,1,0,0,0,0)),(-1,(0,1,0,0,0,1)),(99,(0,1,0,1,-1,-1)),(22,(0,1,0,1,0,-1)),(-21,(0,1,0,1,0,0)),(1,(0,1,1,-1,0,1)),(99,(0,1,1,0,0,0)),(1,(0,1,1,1,0,-1)),(-1,(0,1,1,1,0,0)),(6,(1,-1,-1,-1,0,0)),(62,(1,-1,0,-1,0,0)),(1,(1,-1,0,-1,1,1)),(6,(1,-1,0,0,0,-1)),(22,(1,-1,0,0,1,0))]
def typedRow20 : LPoly := [(1,(1,-1,1,0,1,0)),(5,(1,0,-1,-1,-1,0)),(22,(1,0,-1,-1,0,0)),(-1,(1,0,-1,0,-1,-1)),(1,(1,0,-1,0,0,-1)),(24,(1,0,-1,0,0,0)),(-12,(1,0,0,-1,-1,0)),(548,(1,0,0,-1,0,0)),(24,(1,0,0,-1,0,1)),(5,(1,0,0,0,-1,-1)),(99,(1,0,0,0,0,-1)),(798,(1,0,0,0,0,0)),(6,(1,0,0,0,1,0)),(24,(1,0,0,1,0,-1)),(22,(1,0,1,-1,0,0)),(1,(1,0,1,0,0,-1)),(24,(1,0,1,0,0,0)),(-1,(1,0,1,0,1,0)),(6,(1,1,-1,-1,-1,0)),(-1,(1,1,-1,0,-1,-1))]
def typedRow21 : LPoly := [(1,(1,1,-1,0,-1,0)),(62,(1,1,0,-1,-1,0)),(1,(1,1,0,-1,0,1)),(-21,(1,1,0,0,-1,-1)),(22,(1,1,0,0,-1,0)),(99,(1,1,0,0,0,0)),(1,(1,1,0,1,-1,-1)),(1,(1,1,0,1,0,-1)),(8,(1,1,1,0,0,0))]
def SixGap23Row8 : LPoly := ((typedRow15++(typedRow16++typedRow17))++((typedRow18++typedRow19)++(typedRow20++typedRow21)))
def typedRow22 : Residual := [(1596,(0,0,0,1,0,-1)),(1048,(0,1,0,0,-1,0)),(110,(0,1,0,1,-1,-1)),(928,(1,0,0,-1,0,0)),(194,(1,0,0,0,0,-1)),(124,(1,1,0,-1,-1,0)),(2,(-1,0,-1,0,0,1)),(44,(-1,0,-1,1,0,0)),(48,(0,0,-1,-1,0,1)),(1596,(0,0,-1,0,0,0)),(48,(0,0,-1,1,0,-1)),(110,(0,1,-1,0,-1,0)),(16,(0,1,-1,1,-1,-1)),(32,(1,0,-1,-1,0,0)),(2,(1,0,-1,0,0,-1)),(12,(1,1,-1,-1,-1,0)),(44,(0,-1,0,-1,0,1)),(1012,(0,-1,0,0,0,0)),(32,(0,-1,0,1,0,-1)),(124,(0,0,0,0,-1,0))]
def typedRow23 : Residual := [(8,(0,0,0,1,-1,-1)),(76,(1,-1,0,-1,0,0)),(12,(1,-1,0,0,0,-1)),(10,(1,0,0,0,-1,-1)),(2,(0,-1,-1,-1,0,1)),(194,(0,-1,-1,0,0,0)),(2,(0,-1,-1,1,0,-1)),(8,(1,-1,-1,-1,0,0)),(10,(1,0,-1,-1,-1,0)),(2,(-1,-1,1,0,1,0)),(48,(-1,0,1,0,0,0)),(2,(0,0,1,-1,0,0)),(2,(-1,-1,0,-1,1,1)),(44,(-1,-1,0,0,1,0)),(48,(-1,0,0,-1,0,1)),(1596,(-1,0,0,0,0,0)),(48,(-1,0,0,1,0,-1)),(32,(-1,1,0,0,-1,0)),(2,(-1,1,0,1,-1,-1)),(194,(0,0,0,-1,0,0))]
def typedRow24 : Residual := [(16,(0,0,0,0,0,-1)),(8,(0,1,0,-1,-1,0)),(48,(-1,0,-1,0,0,0)),(2,(-1,1,-1,0,-1,0)),(2,(0,0,-1,-1,0,0)),(2,(-1,-1,0,-1,0,1)),(110,(-1,-1,0,0,0,0)),(2,(-1,-1,0,1,0,-1)),(12,(-1,0,0,0,-1,0)),(10,(0,0,0,-1,-1,0)),(16,(-1,-1,-1,0,0,0))]
def SixGap23CertRow8 : CertRow := ([(42,(0,1,0,1,-1,-1),(1,0,0,-1,0,0)),(2,(0,1,0,1,-1,-1),(1,0,-1,-1,0,0)),(24,(0,1,0,0,-1,0),(1,-1,0,-1,0,0)),(42,(0,1,-1,0,-1,0),(0,-1,0,0,0,0)),(2,(0,1,-1,0,-1,0),(0,-1,0,1,0,-1)),(2,(1,0,-1,-1,0,0),(0,0,0,1,-1,-1)),(2,(1,0,0,0,0,-1),(-1,1,0,0,-1,0)),(42,(1,0,0,-1,0,0),(-1,-1,0,0,0,0)),(2,(0,-1,0,1,0,-1),(0,0,0,-1,0,0)),(2,(0,-1,0,1,0,-1),(0,1,0,-1,-1,0)),(2,(0,-1,-1,0,0,0),(-1,1,0,0,-1,0)),(2,(1,0,-1,-1,0,0),(-1,-1,0,0,0,0)),(2,(1,-1,-1,-1,0,0),(-1,1,0,0,-1,0))],(typedRow22++(typedRow23++typedRow24)))
def typedRow25 : LPoly := [(8,(-1,-1,-1,0,0,0)),(1,(-1,-1,0,-1,0,1)),(1,(-1,-1,0,-1,1,1)),(99,(-1,-1,0,0,0,0)),(22,(-1,-1,0,0,1,0)),(-21,(-1,-1,0,0,1,1)),(1,(-1,-1,0,1,0,-1)),(62,(-1,-1,0,1,1,0)),(1,(-1,-1,1,0,1,0)),(-1,(-1,-1,1,0,1,1)),(6,(-1,-1,1,1,1,0)),(-1,(-1,0,-1,0,-1,0)),(24,(-1,0,-1,0,0,0)),(1,(-1,0,-1,0,0,1)),(22,(-1,0,-1,1,0,0)),(24,(-1,0,0,-1,0,1)),(6,(-1,0,0,0,-1,0)),(798,(-1,0,0,0,0,0)),(99,(-1,0,0,0,0,1)),(5,(-1,0,0,0,1,1))]
def typedRow26 : LPoly := [(24,(-1,0,0,1,0,-1)),(548,(-1,0,0,1,0,0)),(-12,(-1,0,0,1,1,0)),(24,(-1,0,1,0,0,0)),(1,(-1,0,1,0,0,1)),(-1,(-1,0,1,0,1,1)),(22,(-1,0,1,1,0,0)),(5,(-1,0,1,1,1,0)),(1,(-1,1,-1,0,-1,0)),(22,(-1,1,0,0,-1,0)),(6,(-1,1,0,0,0,1)),(1,(-1,1,0,1,-1,-1))]
def SixPartition23R8PLLRaw : LPoly := (typedRow25++typedRow26)
def typedRow27 : LPoly := [(1,(1,-1,0,-1,1,1)),(6,(1,-1,0,0,0,-1)),(22,(1,-1,0,0,1,0)),(1,(1,-1,1,0,1,0)),(5,(1,0,-1,-1,-1,0)),(22,(1,0,-1,-1,0,0)),(-1,(1,0,-1,0,-1,-1)),(1,(1,0,-1,0,0,-1)),(24,(1,0,-1,0,0,0)),(-12,(1,0,0,-1,-1,0)),(548,(1,0,0,-1,0,0)),(24,(1,0,0,-1,0,1)),(5,(1,0,0,0,-1,-1)),(99,(1,0,0,0,0,-1)),(798,(1,0,0,0,0,0)),(6,(1,0,0,0,1,0)),(24,(1,0,0,1,0,-1)),(22,(1,0,1,-1,0,0)),(1,(1,0,1,0,0,-1)),(24,(1,0,1,0,0,0))]
def typedRow28 : LPoly := [(-1,(1,0,1,0,1,0)),(6,(1,1,-1,-1,-1,0)),(-1,(1,1,-1,0,-1,-1)),(1,(1,1,-1,0,-1,0)),(62,(1,1,0,-1,-1,0)),(1,(1,1,0,-1,0,1)),(-21,(1,1,0,0,-1,-1)),(22,(1,1,0,0,-1,0)),(99,(1,1,0,0,0,0)),(1,(1,1,0,1,-1,-1)),(1,(1,1,0,1,0,-1)),(8,(1,1,1,0,0,0))]
def SixPartition23R8PLLVal : LPoly := (typedRow27++typedRow28)

def typedRow29 : LPoly := [(62,(-1,1,0,1,0,0)),(6,(-1,1,1,1,0,0)),(-1,(0,-1,-1,-1,0,0)),(1,(0,-1,-1,-1,0,1)),(99,(0,-1,-1,0,0,0)),(1,(0,-1,-1,1,0,-1)),(-21,(0,-1,0,-1,0,0)),(22,(0,-1,0,-1,0,1)),(99,(0,-1,0,-1,1,1)),(-1,(0,-1,0,0,0,-1)),(548,(0,-1,0,0,0,0)),(548,(0,-1,0,0,1,0)),(-1,(0,-1,0,0,1,1)),(22,(0,-1,0,1,0,-1)),(6,(0,-1,0,1,1,0)),(8,(0,-1,1,-1,1,1)),(99,(0,-1,1,0,1,0)),(-1,(0,0,-1,-1,-1,0)),(1,(0,0,-1,-1,0,0)),(24,(0,0,-1,-1,0,1))]
def typedRow30 : LPoly := [(-21,(0,0,-1,0,-1,0)),(798,(0,0,-1,0,0,0)),(-1,(0,0,-1,1,-1,-1)),(24,(0,0,-1,1,0,-1)),(1,(0,0,-1,1,0,0)),(5,(0,0,0,-1,-1,0)),(99,(0,0,0,-1,0,0)),(798,(0,0,0,-1,0,1)),(6,(0,0,0,-1,1,1)),(-1,(0,0,0,0,-1,-1)),(62,(0,0,0,0,-1,0)),(8,(0,0,0,0,0,-1))]
def SixPartition23R8PLRRaw : LPoly := (typedRow29++typedRow30)
def typedRow31 : LPoly := [(8,(0,0,0,0,0,1)),(62,(0,0,0,0,1,0)),(-1,(0,0,0,0,1,1)),(6,(0,0,0,1,-1,-1)),(798,(0,0,0,1,0,-1)),(99,(0,0,0,1,0,0)),(5,(0,0,0,1,1,0)),(1,(0,0,1,-1,0,0)),(24,(0,0,1,-1,0,1)),(-1,(0,0,1,-1,1,1)),(798,(0,0,1,0,0,0)),(-21,(0,0,1,0,1,0)),(24,(0,0,1,1,0,-1)),(1,(0,0,1,1,0,0)),(-1,(0,0,1,1,1,0)),(99,(0,1,-1,0,-1,0)),(8,(0,1,-1,1,-1,-1)),(6,(0,1,0,-1,-1,0)),(22,(0,1,0,-1,0,1)),(-1,(0,1,0,0,-1,-1))]
def typedRow32 : LPoly := [(548,(0,1,0,0,-1,0)),(548,(0,1,0,0,0,0)),(-1,(0,1,0,0,0,1)),(99,(0,1,0,1,-1,-1)),(22,(0,1,0,1,0,-1)),(-21,(0,1,0,1,0,0)),(1,(0,1,1,-1,0,1)),(99,(0,1,1,0,0,0)),(1,(0,1,1,1,0,-1)),(-1,(0,1,1,1,0,0)),(6,(1,-1,-1,-1,0,0)),(62,(1,-1,0,-1,0,0))]
def SixPartition23R8PLRVal : LPoly := (typedRow31++typedRow32)

def SixPartition23R8PLRaw : LPoly := SixPartition23R8PLLRaw++SixPartition23R8PLRRaw
def typedRow33 : LPoly := [(8,(0,0,0,0,0,1)),(62,(0,0,0,0,1,0)),(-1,(0,0,0,0,1,1)),(6,(0,0,0,1,-1,-1)),(798,(0,0,0,1,0,-1)),(99,(0,0,0,1,0,0)),(5,(0,0,0,1,1,0)),(1,(0,0,1,-1,0,0)),(24,(0,0,1,-1,0,1)),(-1,(0,0,1,-1,1,1)),(798,(0,0,1,0,0,0)),(-21,(0,0,1,0,1,0)),(24,(0,0,1,1,0,-1)),(1,(0,0,1,1,0,0)),(-1,(0,0,1,1,1,0)),(99,(0,1,-1,0,-1,0)),(8,(0,1,-1,1,-1,-1)),(6,(0,1,0,-1,-1,0)),(22,(0,1,0,-1,0,1)),(-1,(0,1,0,0,-1,-1))]
def typedRow34 : LPoly := [(548,(0,1,0,0,-1,0)),(548,(0,1,0,0,0,0)),(-1,(0,1,0,0,0,1)),(99,(0,1,0,1,-1,-1)),(22,(0,1,0,1,0,-1)),(-21,(0,1,0,1,0,0)),(1,(0,1,1,-1,0,1)),(99,(0,1,1,0,0,0)),(1,(0,1,1,1,0,-1)),(-1,(0,1,1,1,0,0)),(6,(1,-1,-1,-1,0,0)),(62,(1,-1,0,-1,0,0)),(1,(1,-1,0,-1,1,1)),(6,(1,-1,0,0,0,-1)),(22,(1,-1,0,0,1,0)),(1,(1,-1,1,0,1,0)),(5,(1,0,-1,-1,-1,0)),(22,(1,0,-1,-1,0,0)),(-1,(1,0,-1,0,-1,-1)),(1,(1,0,-1,0,0,-1))]
def typedRow35 : LPoly := [(24,(1,0,-1,0,0,0)),(-12,(1,0,0,-1,-1,0)),(548,(1,0,0,-1,0,0)),(24,(1,0,0,-1,0,1)),(5,(1,0,0,0,-1,-1)),(99,(1,0,0,0,0,-1)),(798,(1,0,0,0,0,0)),(6,(1,0,0,0,1,0)),(24,(1,0,0,1,0,-1)),(22,(1,0,1,-1,0,0)),(1,(1,0,1,0,0,-1)),(24,(1,0,1,0,0,0)),(-1,(1,0,1,0,1,0)),(6,(1,1,-1,-1,-1,0)),(-1,(1,1,-1,0,-1,-1)),(1,(1,1,-1,0,-1,0)),(62,(1,1,0,-1,-1,0)),(1,(1,1,0,-1,0,1)),(-21,(1,1,0,0,-1,-1)),(22,(1,1,0,0,-1,0))]
def typedRow36 : LPoly := [(99,(1,1,0,0,0,0)),(1,(1,1,0,1,-1,-1)),(1,(1,1,0,1,0,-1)),(8,(1,1,1,0,0,0))]
def SixPartition23R8PLVal : LPoly := ((typedRow33++typedRow34)++(typedRow35++typedRow36))

def typedRow37 : LPoly := [(13659,(0,0,0,0,0,0)),(8,(0,0,0,0,0,1)),(62,(0,0,0,0,1,0)),(-1,(0,0,0,0,1,1)),(6,(0,0,0,1,-1,-1)),(798,(0,0,0,1,0,-1)),(99,(0,0,0,1,0,0)),(5,(0,0,0,1,1,0)),(1,(0,0,1,-1,0,0)),(24,(0,0,1,-1,0,1)),(-1,(0,0,1,-1,1,1)),(798,(0,0,1,0,0,0)),(-21,(0,0,1,0,1,0)),(24,(0,0,1,1,0,-1)),(1,(0,0,1,1,0,0)),(-1,(0,0,1,1,1,0)),(99,(0,1,-1,0,-1,0)),(8,(0,1,-1,1,-1,-1)),(6,(0,1,0,-1,-1,0)),(22,(0,1,0,-1,0,1))]
def typedRow38 : LPoly := [(-1,(0,1,0,0,-1,-1)),(548,(0,1,0,0,-1,0)),(548,(0,1,0,0,0,0)),(-1,(0,1,0,0,0,1)),(99,(0,1,0,1,-1,-1)),(22,(0,1,0,1,0,-1)),(-21,(0,1,0,1,0,0)),(1,(0,1,1,-1,0,1)),(99,(0,1,1,0,0,0)),(1,(0,1,1,1,0,-1)),(-1,(0,1,1,1,0,0)),(6,(1,-1,-1,-1,0,0))]
def SixPartition23R8PRLRaw : LPoly := (typedRow37++typedRow38)
def typedRow39 : LPoly := [(8,(0,0,0,0,0,1)),(62,(0,0,0,0,1,0)),(-1,(0,0,0,0,1,1)),(6,(0,0,0,1,-1,-1)),(798,(0,0,0,1,0,-1)),(99,(0,0,0,1,0,0)),(5,(0,0,0,1,1,0)),(1,(0,0,1,-1,0,0)),(24,(0,0,1,-1,0,1)),(-1,(0,0,1,-1,1,1)),(798,(0,0,1,0,0,0)),(-21,(0,0,1,0,1,0)),(24,(0,0,1,1,0,-1)),(1,(0,0,1,1,0,0)),(-1,(0,0,1,1,1,0)),(99,(0,1,-1,0,-1,0)),(8,(0,1,-1,1,-1,-1)),(6,(0,1,0,-1,-1,0)),(22,(0,1,0,-1,0,1)),(-1,(0,1,0,0,-1,-1))]
def typedRow40 : LPoly := [(548,(0,1,0,0,-1,0)),(548,(0,1,0,0,0,0)),(-1,(0,1,0,0,0,1)),(99,(0,1,0,1,-1,-1)),(22,(0,1,0,1,0,-1)),(-21,(0,1,0,1,0,0)),(1,(0,1,1,-1,0,1)),(99,(0,1,1,0,0,0)),(1,(0,1,1,1,0,-1)),(-1,(0,1,1,1,0,0)),(6,(1,-1,-1,-1,0,0))]
def SixPartition23R8PRLVal : LPoly := (typedRow39++typedRow40)

def SixPartition23R8PRRLRaw : LPoly := [(62,(1,-1,0,-1,0,0)),(1,(1,-1,0,-1,1,1)),(6,(1,-1,0,0,0,-1)),(22,(1,-1,0,0,1,0)),(1,(1,-1,1,0,1,0)),(5,(1,0,-1,-1,-1,0)),(22,(1,0,-1,-1,0,0)),(-1,(1,0,-1,0,-1,-1)),(1,(1,0,-1,0,0,-1)),(24,(1,0,-1,0,0,0)),(-12,(1,0,0,-1,-1,0)),(548,(1,0,0,-1,0,0)),(24,(1,0,0,-1,0,1)),(5,(1,0,0,0,-1,-1)),(99,(1,0,0,0,0,-1)),(798,(1,0,0,0,0,0))]
def SixPartition23R8PRRLVal : LPoly := [(62,(1,-1,0,-1,0,0)),(1,(1,-1,0,-1,1,1)),(6,(1,-1,0,0,0,-1)),(22,(1,-1,0,0,1,0)),(1,(1,-1,1,0,1,0)),(5,(1,0,-1,-1,-1,0)),(22,(1,0,-1,-1,0,0)),(-1,(1,0,-1,0,-1,-1)),(1,(1,0,-1,0,0,-1)),(24,(1,0,-1,0,0,0)),(-12,(1,0,0,-1,-1,0)),(548,(1,0,0,-1,0,0)),(24,(1,0,0,-1,0,1)),(5,(1,0,0,0,-1,-1)),(99,(1,0,0,0,0,-1)),(798,(1,0,0,0,0,0))]

def SixPartition23R8PRRRRaw : LPoly := [(6,(1,0,0,0,1,0)),(24,(1,0,0,1,0,-1)),(22,(1,0,1,-1,0,0)),(1,(1,0,1,0,0,-1)),(24,(1,0,1,0,0,0)),(-1,(1,0,1,0,1,0)),(6,(1,1,-1,-1,-1,0)),(-1,(1,1,-1,0,-1,-1)),(1,(1,1,-1,0,-1,0)),(62,(1,1,0,-1,-1,0)),(1,(1,1,0,-1,0,1)),(-21,(1,1,0,0,-1,-1)),(22,(1,1,0,0,-1,0)),(99,(1,1,0,0,0,0)),(1,(1,1,0,1,-1,-1)),(1,(1,1,0,1,0,-1)),(8,(1,1,1,0,0,0))]
def SixPartition23R8PRRRVal : LPoly := [(6,(1,0,0,0,1,0)),(24,(1,0,0,1,0,-1)),(22,(1,0,1,-1,0,0)),(1,(1,0,1,0,0,-1)),(24,(1,0,1,0,0,0)),(-1,(1,0,1,0,1,0)),(6,(1,1,-1,-1,-1,0)),(-1,(1,1,-1,0,-1,-1)),(1,(1,1,-1,0,-1,0)),(62,(1,1,0,-1,-1,0)),(1,(1,1,0,-1,0,1)),(-21,(1,1,0,0,-1,-1)),(22,(1,1,0,0,-1,0)),(99,(1,1,0,0,0,0)),(1,(1,1,0,1,-1,-1)),(1,(1,1,0,1,0,-1)),(8,(1,1,1,0,0,0))]

def SixPartition23R8PRRRaw : LPoly := SixPartition23R8PRRLRaw++SixPartition23R8PRRRRaw
def typedRow41 : LPoly := [(62,(1,-1,0,-1,0,0)),(1,(1,-1,0,-1,1,1)),(6,(1,-1,0,0,0,-1)),(22,(1,-1,0,0,1,0)),(1,(1,-1,1,0,1,0)),(5,(1,0,-1,-1,-1,0)),(22,(1,0,-1,-1,0,0)),(-1,(1,0,-1,0,-1,-1)),(1,(1,0,-1,0,0,-1)),(24,(1,0,-1,0,0,0)),(-12,(1,0,0,-1,-1,0)),(548,(1,0,0,-1,0,0)),(24,(1,0,0,-1,0,1)),(5,(1,0,0,0,-1,-1)),(99,(1,0,0,0,0,-1)),(798,(1,0,0,0,0,0)),(6,(1,0,0,0,1,0)),(24,(1,0,0,1,0,-1)),(22,(1,0,1,-1,0,0)),(1,(1,0,1,0,0,-1))]
def typedRow42 : LPoly := [(24,(1,0,1,0,0,0)),(-1,(1,0,1,0,1,0)),(6,(1,1,-1,-1,-1,0)),(-1,(1,1,-1,0,-1,-1)),(1,(1,1,-1,0,-1,0)),(62,(1,1,0,-1,-1,0)),(1,(1,1,0,-1,0,1)),(-21,(1,1,0,0,-1,-1)),(22,(1,1,0,0,-1,0)),(99,(1,1,0,0,0,0)),(1,(1,1,0,1,-1,-1)),(1,(1,1,0,1,0,-1)),(8,(1,1,1,0,0,0))]
def SixPartition23R8PRRVal : LPoly := (typedRow41++typedRow42)

def SixPartition23R8PRRaw : LPoly := SixPartition23R8PRLRaw++SixPartition23R8PRRRaw
def typedRow43 : LPoly := [(8,(0,0,0,0,0,1)),(62,(0,0,0,0,1,0)),(-1,(0,0,0,0,1,1)),(6,(0,0,0,1,-1,-1)),(798,(0,0,0,1,0,-1)),(99,(0,0,0,1,0,0)),(5,(0,0,0,1,1,0)),(1,(0,0,1,-1,0,0)),(24,(0,0,1,-1,0,1)),(-1,(0,0,1,-1,1,1)),(798,(0,0,1,0,0,0)),(-21,(0,0,1,0,1,0)),(24,(0,0,1,1,0,-1)),(1,(0,0,1,1,0,0)),(-1,(0,0,1,1,1,0)),(99,(0,1,-1,0,-1,0)),(8,(0,1,-1,1,-1,-1)),(6,(0,1,0,-1,-1,0)),(22,(0,1,0,-1,0,1)),(-1,(0,1,0,0,-1,-1))]
def typedRow44 : LPoly := [(548,(0,1,0,0,-1,0)),(548,(0,1,0,0,0,0)),(-1,(0,1,0,0,0,1)),(99,(0,1,0,1,-1,-1)),(22,(0,1,0,1,0,-1)),(-21,(0,1,0,1,0,0)),(1,(0,1,1,-1,0,1)),(99,(0,1,1,0,0,0)),(1,(0,1,1,1,0,-1)),(-1,(0,1,1,1,0,0)),(6,(1,-1,-1,-1,0,0)),(62,(1,-1,0,-1,0,0)),(1,(1,-1,0,-1,1,1)),(6,(1,-1,0,0,0,-1)),(22,(1,-1,0,0,1,0)),(1,(1,-1,1,0,1,0)),(5,(1,0,-1,-1,-1,0)),(22,(1,0,-1,-1,0,0)),(-1,(1,0,-1,0,-1,-1)),(1,(1,0,-1,0,0,-1))]
def typedRow45 : LPoly := [(24,(1,0,-1,0,0,0)),(-12,(1,0,0,-1,-1,0)),(548,(1,0,0,-1,0,0)),(24,(1,0,0,-1,0,1)),(5,(1,0,0,0,-1,-1)),(99,(1,0,0,0,0,-1)),(798,(1,0,0,0,0,0)),(6,(1,0,0,0,1,0)),(24,(1,0,0,1,0,-1)),(22,(1,0,1,-1,0,0)),(1,(1,0,1,0,0,-1)),(24,(1,0,1,0,0,0)),(-1,(1,0,1,0,1,0)),(6,(1,1,-1,-1,-1,0)),(-1,(1,1,-1,0,-1,-1)),(1,(1,1,-1,0,-1,0)),(62,(1,1,0,-1,-1,0)),(1,(1,1,0,-1,0,1)),(-21,(1,1,0,0,-1,-1)),(22,(1,1,0,0,-1,0))]
def typedRow46 : LPoly := [(99,(1,1,0,0,0,0)),(1,(1,1,0,1,-1,-1)),(1,(1,1,0,1,0,-1)),(8,(1,1,1,0,0,0))]
def SixPartition23R8PRVal : LPoly := ((typedRow43++typedRow44)++(typedRow45++typedRow46))

def SixPartition23R8PRaw : LPoly := SixPartition23R8PLRaw++SixPartition23R8PRRaw
def typedRow47 : LPoly := [(16,(0,0,0,0,0,1)),(124,(0,0,0,0,1,0)),(-2,(0,0,0,0,1,1)),(12,(0,0,0,1,-1,-1)),(1596,(0,0,0,1,0,-1)),(198,(0,0,0,1,0,0)),(10,(0,0,0,1,1,0)),(2,(0,0,1,-1,0,0)),(48,(0,0,1,-1,0,1)),(-2,(0,0,1,-1,1,1)),(1596,(0,0,1,0,0,0)),(-42,(0,0,1,0,1,0)),(48,(0,0,1,1,0,-1)),(2,(0,0,1,1,0,0)),(-2,(0,0,1,1,1,0)),(198,(0,1,-1,0,-1,0)),(16,(0,1,-1,1,-1,-1)),(12,(0,1,0,-1,-1,0)),(44,(0,1,0,-1,0,1)),(-2,(0,1,0,0,-1,-1))]
def typedRow48 : LPoly := [(1096,(0,1,0,0,-1,0)),(1096,(0,1,0,0,0,0)),(-2,(0,1,0,0,0,1)),(198,(0,1,0,1,-1,-1)),(44,(0,1,0,1,0,-1)),(-42,(0,1,0,1,0,0)),(2,(0,1,1,-1,0,1)),(198,(0,1,1,0,0,0)),(2,(0,1,1,1,0,-1)),(-2,(0,1,1,1,0,0)),(12,(1,-1,-1,-1,0,0)),(124,(1,-1,0,-1,0,0)),(2,(1,-1,0,-1,1,1)),(12,(1,-1,0,0,0,-1)),(44,(1,-1,0,0,1,0)),(2,(1,-1,1,0,1,0)),(10,(1,0,-1,-1,-1,0)),(44,(1,0,-1,-1,0,0)),(-2,(1,0,-1,0,-1,-1)),(2,(1,0,-1,0,0,-1))]
def typedRow49 : LPoly := [(48,(1,0,-1,0,0,0)),(-24,(1,0,0,-1,-1,0)),(1096,(1,0,0,-1,0,0)),(48,(1,0,0,-1,0,1)),(10,(1,0,0,0,-1,-1)),(198,(1,0,0,0,0,-1)),(1596,(1,0,0,0,0,0)),(12,(1,0,0,0,1,0)),(48,(1,0,0,1,0,-1)),(44,(1,0,1,-1,0,0)),(2,(1,0,1,0,0,-1)),(48,(1,0,1,0,0,0)),(-2,(1,0,1,0,1,0)),(12,(1,1,-1,-1,-1,0)),(-2,(1,1,-1,0,-1,-1)),(2,(1,1,-1,0,-1,0)),(124,(1,1,0,-1,-1,0)),(2,(1,1,0,-1,0,1)),(-42,(1,1,0,0,-1,-1)),(44,(1,1,0,0,-1,0))]
def typedRow50 : LPoly := [(198,(1,1,0,0,0,0)),(2,(1,1,0,1,-1,-1)),(2,(1,1,0,1,0,-1)),(16,(1,1,1,0,0,0))]
def SixPartition23R8PVal : LPoly := ((typedRow47++typedRow48)++(typedRow49++typedRow50))

def typedRow51 : LPoly := [(84,(0,1,0,1,-1,-1)),(84,(1,0,0,-1,0,0)),(-42,(1,1,0,0,-1,-1)),(4,(0,1,0,1,-1,-1)),(4,(1,0,-1,-1,0,0)),(-2,(1,1,-1,0,-1,-1)),(48,(0,1,0,0,-1,0)),(48,(1,-1,0,-1,0,0)),(-24,(1,0,0,-1,-1,0)),(84,(0,1,-1,0,-1,0)),(84,(0,-1,0,0,0,0)),(-42,(0,0,-1,0,-1,0)),(4,(0,1,-1,0,-1,0)),(4,(0,-1,0,1,0,-1)),(-2,(0,0,-1,1,-1,-1)),(4,(1,0,-1,-1,0,0)),(4,(0,0,0,1,-1,-1)),(-2,(1,0,-1,0,-1,-1)),(4,(1,0,0,0,0,-1)),(4,(-1,1,0,0,-1,0))]
def typedRow52 : LPoly := [(-2,(0,1,0,0,-1,-1)),(84,(1,0,0,-1,0,0))]
def SixPartition23R8QLLRaw : LPoly := (typedRow51++typedRow52)
def SixPartition23R8QLLVal : LPoly := [(4,(0,0,0,1,-1,-1)),(-2,(0,0,1,-1,1,1)),(-42,(0,0,1,0,1,0)),(88,(0,1,-1,0,-1,0)),(4,(0,1,0,-1,0,1)),(-2,(0,1,0,0,-1,-1)),(48,(0,1,0,0,-1,0)),(84,(0,1,0,0,0,0)),(88,(0,1,0,1,-1,-1)),(48,(1,-1,0,-1,0,0)),(4,(1,-1,0,0,1,0)),(8,(1,0,-1,-1,0,0)),(-2,(1,0,-1,0,-1,-1)),(-24,(1,0,0,-1,-1,0)),(168,(1,0,0,-1,0,0)),(4,(1,0,0,0,0,-1)),(-2,(1,1,-1,0,-1,-1)),(-42,(1,1,0,0,-1,-1))]

def typedRow53 : LPoly := [(84,(-1,-1,0,0,0,0)),(-42,(0,-1,0,-1,0,0)),(4,(0,-1,0,1,0,-1)),(4,(0,0,0,-1,0,0)),(-2,(0,-1,0,0,0,-1)),(4,(0,-1,0,1,0,-1)),(4,(0,1,0,-1,-1,0)),(-2,(0,0,0,0,-1,-1)),(4,(0,-1,-1,0,0,0)),(4,(-1,1,0,0,-1,0)),(-2,(-1,0,-1,0,-1,0)),(4,(1,0,-1,-1,0,0)),(4,(-1,-1,0,0,0,0)),(-2,(0,-1,-1,-1,0,0)),(4,(1,-1,-1,-1,0,0)),(4,(-1,1,0,0,-1,0)),(-2,(0,0,-1,-1,-1,0)),(1596,(0,0,0,1,0,-1)),(1048,(0,1,0,0,-1,0)),(110,(0,1,0,1,-1,-1))]
def typedRow54 : LPoly := [(928,(1,0,0,-1,0,0)),(194,(1,0,0,0,0,-1)),(124,(1,1,0,-1,-1,0))]
def SixPartition23R8QLRRaw : LPoly := (typedRow53++typedRow54)
def SixPartition23R8QLRVal : LPoly := [(-2,(0,0,0,0,1,1)),(1596,(0,0,0,1,0,-1)),(4,(0,0,0,1,0,0)),(-2,(0,0,1,1,1,0)),(4,(0,1,0,-1,-1,0)),(8,(0,1,0,-1,0,1)),(1048,(0,1,0,0,-1,0)),(-2,(0,1,0,0,0,1)),(110,(0,1,0,1,-1,-1)),(-42,(0,1,0,1,0,0)),(4,(0,1,1,0,0,0)),(-2,(0,1,1,1,0,0)),(4,(1,-1,-1,-1,0,0)),(8,(1,-1,0,0,1,0)),(4,(1,0,-1,-1,0,0)),(928,(1,0,0,-1,0,0)),(194,(1,0,0,0,0,-1)),(-2,(1,0,1,0,1,0)),(124,(1,1,0,-1,-1,0)),(88,(1,1,0,0,0,0))]

def SixPartition23R8QLRaw : LPoly := SixPartition23R8QLLRaw++SixPartition23R8QLRRaw
def typedRow55 : LPoly := [(-2,(0,0,0,0,1,1)),(4,(0,0,0,1,-1,-1)),(1596,(0,0,0,1,0,-1)),(4,(0,0,0,1,0,0)),(-2,(0,0,1,-1,1,1)),(-42,(0,0,1,0,1,0)),(-2,(0,0,1,1,1,0)),(88,(0,1,-1,0,-1,0)),(4,(0,1,0,-1,-1,0)),(12,(0,1,0,-1,0,1)),(-2,(0,1,0,0,-1,-1)),(1096,(0,1,0,0,-1,0)),(84,(0,1,0,0,0,0)),(-2,(0,1,0,0,0,1)),(198,(0,1,0,1,-1,-1)),(-42,(0,1,0,1,0,0)),(4,(0,1,1,0,0,0)),(-2,(0,1,1,1,0,0)),(4,(1,-1,-1,-1,0,0)),(48,(1,-1,0,-1,0,0))]
def typedRow56 : LPoly := [(12,(1,-1,0,0,1,0)),(12,(1,0,-1,-1,0,0)),(-2,(1,0,-1,0,-1,-1)),(-24,(1,0,0,-1,-1,0)),(1096,(1,0,0,-1,0,0)),(198,(1,0,0,0,0,-1)),(-2,(1,0,1,0,1,0)),(-2,(1,1,-1,0,-1,-1)),(124,(1,1,0,-1,-1,0)),(-42,(1,1,0,0,-1,-1)),(88,(1,1,0,0,0,0))]
def SixPartition23R8QLVal : LPoly := (typedRow55++typedRow56)

def typedRow57 : LPoly := [(2,(-1,0,-1,0,0,1)),(44,(-1,0,-1,1,0,0)),(48,(0,0,-1,-1,0,1)),(1596,(0,0,-1,0,0,0)),(48,(0,0,-1,1,0,-1)),(110,(0,1,-1,0,-1,0)),(16,(0,1,-1,1,-1,-1)),(32,(1,0,-1,-1,0,0)),(2,(1,0,-1,0,0,-1)),(12,(1,1,-1,-1,-1,0)),(44,(0,-1,0,-1,0,1)),(1012,(0,-1,0,0,0,0)),(32,(0,-1,0,1,0,-1)),(124,(0,0,0,0,-1,0)),(8,(0,0,0,1,-1,-1)),(76,(1,-1,0,-1,0,0)),(12,(1,-1,0,0,0,-1)),(10,(1,0,0,0,-1,-1)),(2,(0,-1,-1,-1,0,1)),(194,(0,-1,-1,0,0,0))]
def typedRow58 : LPoly := [(2,(0,-1,-1,1,0,-1)),(8,(1,-1,-1,-1,0,0))]
def SixPartition23R8QRLRaw : LPoly := (typedRow57++typedRow58)
def typedRow59 : LPoly := [(124,(0,0,0,0,1,0)),(8,(0,0,0,1,-1,-1)),(48,(0,0,1,-1,0,1)),(1596,(0,0,1,0,0,0)),(48,(0,0,1,1,0,-1)),(110,(0,1,-1,0,-1,0)),(16,(0,1,-1,1,-1,-1)),(32,(0,1,0,-1,0,1)),(1012,(0,1,0,0,0,0)),(44,(0,1,0,1,0,-1)),(2,(0,1,1,-1,0,1)),(194,(0,1,1,0,0,0)),(2,(0,1,1,1,0,-1)),(8,(1,-1,-1,-1,0,0)),(76,(1,-1,0,-1,0,0)),(12,(1,-1,0,0,0,-1)),(32,(1,0,-1,-1,0,0)),(2,(1,0,-1,0,0,-1)),(10,(1,0,0,0,-1,-1)),(44,(1,0,1,-1,0,0))]
def typedRow60 : LPoly := [(2,(1,0,1,0,0,-1)),(12,(1,1,-1,-1,-1,0))]
def SixPartition23R8QRLVal : LPoly := (typedRow59++typedRow60)

def typedRow61 : LPoly := [(10,(1,0,-1,-1,-1,0)),(2,(-1,-1,1,0,1,0)),(48,(-1,0,1,0,0,0)),(2,(0,0,1,-1,0,0)),(2,(-1,-1,0,-1,1,1)),(44,(-1,-1,0,0,1,0)),(48,(-1,0,0,-1,0,1)),(1596,(-1,0,0,0,0,0)),(48,(-1,0,0,1,0,-1)),(32,(-1,1,0,0,-1,0)),(2,(-1,1,0,1,-1,-1)),(194,(0,0,0,-1,0,0)),(16,(0,0,0,0,0,-1)),(8,(0,1,0,-1,-1,0)),(48,(-1,0,-1,0,0,0)),(2,(-1,1,-1,0,-1,0)),(2,(0,0,-1,-1,0,0)),(2,(-1,-1,0,-1,0,1)),(110,(-1,-1,0,0,0,0)),(2,(-1,-1,0,1,0,-1))]
def typedRow62 : LPoly := [(12,(-1,0,0,0,-1,0)),(10,(0,0,0,-1,-1,0)),(16,(-1,-1,-1,0,0,0))]
def SixPartition23R8QRRRaw : LPoly := (typedRow61++typedRow62)
def typedRow63 : LPoly := [(16,(0,0,0,0,0,1)),(194,(0,0,0,1,0,0)),(10,(0,0,0,1,1,0)),(2,(0,0,1,-1,0,0)),(2,(0,0,1,1,0,0)),(8,(0,1,0,-1,-1,0)),(2,(1,-1,0,-1,1,1)),(32,(1,-1,0,0,1,0)),(2,(1,-1,1,0,1,0)),(10,(1,0,-1,-1,-1,0)),(48,(1,0,-1,0,0,0)),(48,(1,0,0,-1,0,1)),(1596,(1,0,0,0,0,0)),(12,(1,0,0,0,1,0)),(48,(1,0,0,1,0,-1)),(48,(1,0,1,0,0,0)),(2,(1,1,-1,0,-1,0)),(2,(1,1,0,-1,0,1)),(44,(1,1,0,0,-1,0)),(110,(1,1,0,0,0,0))]
def typedRow64 : LPoly := [(2,(1,1,0,1,-1,-1)),(2,(1,1,0,1,0,-1)),(16,(1,1,1,0,0,0))]
def SixPartition23R8QRRVal : LPoly := (typedRow63++typedRow64)

def SixPartition23R8QRRaw : LPoly := SixPartition23R8QRLRaw++SixPartition23R8QRRRaw
def typedRow65 : LPoly := [(16,(0,0,0,0,0,1)),(124,(0,0,0,0,1,0)),(8,(0,0,0,1,-1,-1)),(194,(0,0,0,1,0,0)),(10,(0,0,0,1,1,0)),(2,(0,0,1,-1,0,0)),(48,(0,0,1,-1,0,1)),(1596,(0,0,1,0,0,0)),(48,(0,0,1,1,0,-1)),(2,(0,0,1,1,0,0)),(110,(0,1,-1,0,-1,0)),(16,(0,1,-1,1,-1,-1)),(8,(0,1,0,-1,-1,0)),(32,(0,1,0,-1,0,1)),(1012,(0,1,0,0,0,0)),(44,(0,1,0,1,0,-1)),(2,(0,1,1,-1,0,1)),(194,(0,1,1,0,0,0)),(2,(0,1,1,1,0,-1)),(8,(1,-1,-1,-1,0,0))]
def typedRow66 : LPoly := [(76,(1,-1,0,-1,0,0)),(2,(1,-1,0,-1,1,1)),(12,(1,-1,0,0,0,-1)),(32,(1,-1,0,0,1,0)),(2,(1,-1,1,0,1,0)),(10,(1,0,-1,-1,-1,0)),(32,(1,0,-1,-1,0,0)),(2,(1,0,-1,0,0,-1)),(48,(1,0,-1,0,0,0)),(48,(1,0,0,-1,0,1)),(10,(1,0,0,0,-1,-1)),(1596,(1,0,0,0,0,0)),(12,(1,0,0,0,1,0)),(48,(1,0,0,1,0,-1)),(44,(1,0,1,-1,0,0)),(2,(1,0,1,0,0,-1)),(48,(1,0,1,0,0,0)),(12,(1,1,-1,-1,-1,0)),(2,(1,1,-1,0,-1,0)),(2,(1,1,0,-1,0,1))]
def typedRow67 : LPoly := [(44,(1,1,0,0,-1,0)),(110,(1,1,0,0,0,0)),(2,(1,1,0,1,-1,-1)),(2,(1,1,0,1,0,-1)),(16,(1,1,1,0,0,0))]
def SixPartition23R8QRVal : LPoly := (typedRow65++(typedRow66++typedRow67))

def SixPartition23R8QRaw : LPoly := SixPartition23R8QLRaw++SixPartition23R8QRRaw
def typedRow68 : LPoly := [(16,(0,0,0,0,0,1)),(124,(0,0,0,0,1,0)),(-2,(0,0,0,0,1,1)),(12,(0,0,0,1,-1,-1)),(1596,(0,0,0,1,0,-1)),(198,(0,0,0,1,0,0)),(10,(0,0,0,1,1,0)),(2,(0,0,1,-1,0,0)),(48,(0,0,1,-1,0,1)),(-2,(0,0,1,-1,1,1)),(1596,(0,0,1,0,0,0)),(-42,(0,0,1,0,1,0)),(48,(0,0,1,1,0,-1)),(2,(0,0,1,1,0,0)),(-2,(0,0,1,1,1,0)),(198,(0,1,-1,0,-1,0)),(16,(0,1,-1,1,-1,-1)),(12,(0,1,0,-1,-1,0)),(44,(0,1,0,-1,0,1)),(-2,(0,1,0,0,-1,-1))]
def typedRow69 : LPoly := [(1096,(0,1,0,0,-1,0)),(1096,(0,1,0,0,0,0)),(-2,(0,1,0,0,0,1)),(198,(0,1,0,1,-1,-1)),(44,(0,1,0,1,0,-1)),(-42,(0,1,0,1,0,0)),(2,(0,1,1,-1,0,1)),(198,(0,1,1,0,0,0)),(2,(0,1,1,1,0,-1)),(-2,(0,1,1,1,0,0)),(12,(1,-1,-1,-1,0,0)),(124,(1,-1,0,-1,0,0)),(2,(1,-1,0,-1,1,1)),(12,(1,-1,0,0,0,-1)),(44,(1,-1,0,0,1,0)),(2,(1,-1,1,0,1,0)),(10,(1,0,-1,-1,-1,0)),(44,(1,0,-1,-1,0,0)),(-2,(1,0,-1,0,-1,-1)),(2,(1,0,-1,0,0,-1))]
def typedRow70 : LPoly := [(48,(1,0,-1,0,0,0)),(-24,(1,0,0,-1,-1,0)),(1096,(1,0,0,-1,0,0)),(48,(1,0,0,-1,0,1)),(10,(1,0,0,0,-1,-1)),(198,(1,0,0,0,0,-1)),(1596,(1,0,0,0,0,0)),(12,(1,0,0,0,1,0)),(48,(1,0,0,1,0,-1)),(44,(1,0,1,-1,0,0)),(2,(1,0,1,0,0,-1)),(48,(1,0,1,0,0,0)),(-2,(1,0,1,0,1,0)),(12,(1,1,-1,-1,-1,0)),(-2,(1,1,-1,0,-1,-1)),(2,(1,1,-1,0,-1,0)),(124,(1,1,0,-1,-1,0)),(2,(1,1,0,-1,0,1)),(-42,(1,1,0,0,-1,-1)),(44,(1,1,0,0,-1,0))]
def typedRow71 : LPoly := [(198,(1,1,0,0,0,0)),(2,(1,1,0,1,-1,-1)),(2,(1,1,0,1,0,-1)),(16,(1,1,1,0,0,0))]
def SixPartition23R8QVal : LPoly := ((typedRow68++typedRow69)++(typedRow70++typedRow71))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition23R8PLLEq : normGapFuel 127 SixPartition23R8PLLRaw = SixPartition23R8PLLVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition23R8PLREq : normGapFuel 127 SixPartition23R8PLRRaw = SixPartition23R8PLRVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition23R8PLEq : normGapFuel 128 SixPartition23R8PLRaw = SixPartition23R8PLVal := by
  change addLP (normGapFuel 127 SixPartition23R8PLLRaw) (normGapFuel 127 SixPartition23R8PLRRaw) = SixPartition23R8PLVal
  rw [SixPartition23R8PLLEq,SixPartition23R8PLREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition23R8PRLEq : normGapFuel 127 SixPartition23R8PRLRaw = SixPartition23R8PRLVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition23R8PRRLEq : normGapFuel 126 SixPartition23R8PRRLRaw = SixPartition23R8PRRLVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition23R8PRRREq : normGapFuel 126 SixPartition23R8PRRRRaw = SixPartition23R8PRRRVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition23R8PRREq : normGapFuel 127 SixPartition23R8PRRRaw = SixPartition23R8PRRVal := by
  change addLP (normGapFuel 126 SixPartition23R8PRRLRaw) (normGapFuel 126 SixPartition23R8PRRRRaw) = SixPartition23R8PRRVal
  rw [SixPartition23R8PRRLEq,SixPartition23R8PRRREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition23R8PREq : normGapFuel 128 SixPartition23R8PRRaw = SixPartition23R8PRVal := by
  change addLP (normGapFuel 127 SixPartition23R8PRLRaw) (normGapFuel 127 SixPartition23R8PRRRaw) = SixPartition23R8PRVal
  rw [SixPartition23R8PRLEq,SixPartition23R8PRREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition23R8PEq : normGapFuel 129 SixPartition23R8PRaw = SixPartition23R8PVal := by
  change addLP (normGapFuel 128 SixPartition23R8PLRaw) (normGapFuel 128 SixPartition23R8PRRaw) = SixPartition23R8PVal
  rw [SixPartition23R8PLEq,SixPartition23R8PREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition23R8QLLEq : normGapFuel 88 SixPartition23R8QLLRaw = SixPartition23R8QLLVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition23R8QLREq : normGapFuel 88 SixPartition23R8QLRRaw = SixPartition23R8QLRVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition23R8QLEq : normGapFuel 89 SixPartition23R8QLRaw = SixPartition23R8QLVal := by
  change addLP (normGapFuel 88 SixPartition23R8QLLRaw) (normGapFuel 88 SixPartition23R8QLRRaw) = SixPartition23R8QLVal
  rw [SixPartition23R8QLLEq,SixPartition23R8QLREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition23R8QRLEq : normGapFuel 88 SixPartition23R8QRLRaw = SixPartition23R8QRLVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition23R8QRREq : normGapFuel 88 SixPartition23R8QRRRaw = SixPartition23R8QRRVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition23R8QREq : normGapFuel 89 SixPartition23R8QRRaw = SixPartition23R8QRVal := by
  change addLP (normGapFuel 88 SixPartition23R8QRLRaw) (normGapFuel 88 SixPartition23R8QRRRaw) = SixPartition23R8QRVal
  rw [SixPartition23R8QRLEq,SixPartition23R8QRREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition23R8QEq : normGapFuel 90 SixPartition23R8QRaw = SixPartition23R8QVal := by
  change addLP (normGapFuel 89 SixPartition23R8QLRaw) (normGapFuel 89 SixPartition23R8QRRaw) = SixPartition23R8QVal
  rw [SixPartition23R8QLEq,SixPartition23R8QREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixGap23CompRow8 : normGapLP SixGap23Row8=normGapLP (compLP SixGap23CertRow8.1 SixGap23CertRow8.2) := by
  change normGapFuel 129 SixPartition23R8PRaw=normGapFuel 90 SixPartition23R8QRaw
  rw [SixPartition23R8PEq,SixPartition23R8QEq]
  rfl

def typedRow72 : LPoly := [(18,(-1,-1,-1,0,0,0)),(4,(-1,-1,0,-1,0,1)),(4,(-1,-1,0,-1,1,1)),(79,(-1,-1,0,0,0,0)),(24,(-1,-1,0,0,1,0)),(-20,(-1,-1,0,0,1,1)),(4,(-1,-1,0,1,0,-1)),(45,(-1,-1,0,1,1,0)),(4,(-1,-1,1,0,1,0)),(-4,(-1,-1,1,0,1,1)),(11,(-1,-1,1,1,1,0)),(1,(-1,0,-1,-1,0,1)),(-4,(-1,0,-1,0,-1,0)),(20,(-1,0,-1,0,0,0)),(4,(-1,0,-1,0,0,1)),(1,(-1,0,-1,1,0,-1)),(24,(-1,0,-1,1,0,0)),(20,(-1,0,0,-1,0,1)),(11,(-1,0,0,0,-1,0)),(349,(-1,0,0,0,0,0))]
def typedRow73 : LPoly := [(79,(-1,0,0,0,0,1)),(8,(-1,0,0,0,1,1)),(1,(-1,0,0,1,-1,-1)),(20,(-1,0,0,1,0,-1)),(244,(-1,0,0,1,0,0)),(-8,(-1,0,0,1,1,0)),(1,(-1,0,1,-1,0,1)),(20,(-1,0,1,0,0,0)),(4,(-1,0,1,0,0,1)),(-4,(-1,0,1,0,1,1)),(1,(-1,0,1,1,0,-1)),(24,(-1,0,1,1,0,0)),(8,(-1,0,1,1,1,0)),(4,(-1,1,-1,0,-1,0)),(24,(-1,1,0,0,-1,0)),(11,(-1,1,0,0,0,1)),(4,(-1,1,0,1,-1,-1)),(45,(-1,1,0,1,0,0)),(1,(-1,1,1,0,0,1)),(11,(-1,1,1,1,0,0))]
def typedRow74 : LPoly := [(-4,(0,-1,-1,-1,0,0)),(4,(0,-1,-1,-1,0,1)),(79,(0,-1,-1,0,0,0)),(4,(0,-1,-1,1,0,-1)),(-20,(0,-1,0,-1,0,0)),(24,(0,-1,0,-1,0,1)),(79,(0,-1,0,-1,1,1)),(-4,(0,-1,0,0,0,-1)),(244,(0,-1,0,0,0,0)),(244,(0,-1,0,0,1,0)),(-4,(0,-1,0,0,1,1)),(24,(0,-1,0,1,0,-1)),(11,(0,-1,0,1,1,0)),(18,(0,-1,1,-1,1,1)),(79,(0,-1,1,0,1,0)),(1,(0,-1,1,1,1,0)),(-4,(0,0,-1,-1,-1,0)),(4,(0,0,-1,-1,0,0)),(20,(0,0,-1,-1,0,1)),(1,(0,0,-1,0,-1,-1))]
def typedRow75 : LPoly := [(-20,(0,0,-1,0,-1,0)),(349,(0,0,-1,0,0,0)),(-4,(0,0,-1,1,-1,-1)),(20,(0,0,-1,1,0,-1)),(4,(0,0,-1,1,0,0)),(8,(0,0,0,-1,-1,0)),(79,(0,0,0,-1,0,0)),(349,(0,0,0,-1,0,1)),(11,(0,0,0,-1,1,1)),(-4,(0,0,0,0,-1,-1)),(45,(0,0,0,0,-1,0)),(18,(0,0,0,0,0,-1)),(3491,(0,0,0,0,0,0)),(18,(0,0,0,0,0,1)),(45,(0,0,0,0,1,0)),(-4,(0,0,0,0,1,1)),(11,(0,0,0,1,-1,-1)),(349,(0,0,0,1,0,-1)),(79,(0,0,0,1,0,0)),(8,(0,0,0,1,1,0))]
def typedRow76 : LPoly := [(4,(0,0,1,-1,0,0)),(20,(0,0,1,-1,0,1)),(-4,(0,0,1,-1,1,1)),(349,(0,0,1,0,0,0)),(-20,(0,0,1,0,1,0)),(1,(0,0,1,0,1,1)),(20,(0,0,1,1,0,-1)),(4,(0,0,1,1,0,0)),(-4,(0,0,1,1,1,0)),(1,(0,1,-1,-1,-1,0)),(79,(0,1,-1,0,-1,0)),(18,(0,1,-1,1,-1,-1)),(11,(0,1,0,-1,-1,0)),(24,(0,1,0,-1,0,1)),(-4,(0,1,0,0,-1,-1)),(244,(0,1,0,0,-1,0)),(244,(0,1,0,0,0,0)),(-4,(0,1,0,0,0,1)),(79,(0,1,0,1,-1,-1)),(24,(0,1,0,1,0,-1))]
def typedRow77 : LPoly := [(-20,(0,1,0,1,0,0)),(4,(0,1,1,-1,0,1)),(79,(0,1,1,0,0,0)),(4,(0,1,1,1,0,-1)),(-4,(0,1,1,1,0,0)),(11,(1,-1,-1,-1,0,0)),(1,(1,-1,-1,0,0,-1)),(45,(1,-1,0,-1,0,0)),(4,(1,-1,0,-1,1,1)),(11,(1,-1,0,0,0,-1)),(24,(1,-1,0,0,1,0)),(4,(1,-1,1,0,1,0)),(8,(1,0,-1,-1,-1,0)),(24,(1,0,-1,-1,0,0)),(1,(1,0,-1,-1,0,1)),(-4,(1,0,-1,0,-1,-1)),(4,(1,0,-1,0,0,-1)),(20,(1,0,-1,0,0,0)),(1,(1,0,-1,1,0,-1)),(-8,(1,0,0,-1,-1,0))]
def typedRow78 : LPoly := [(244,(1,0,0,-1,0,0)),(20,(1,0,0,-1,0,1)),(1,(1,0,0,-1,1,1)),(8,(1,0,0,0,-1,-1)),(79,(1,0,0,0,0,-1)),(349,(1,0,0,0,0,0)),(11,(1,0,0,0,1,0)),(20,(1,0,0,1,0,-1)),(24,(1,0,1,-1,0,0)),(1,(1,0,1,-1,0,1)),(4,(1,0,1,0,0,-1)),(20,(1,0,1,0,0,0)),(-4,(1,0,1,0,1,0)),(1,(1,0,1,1,0,-1)),(11,(1,1,-1,-1,-1,0)),(-4,(1,1,-1,0,-1,-1)),(4,(1,1,-1,0,-1,0)),(45,(1,1,0,-1,-1,0)),(4,(1,1,0,-1,0,1)),(-20,(1,1,0,0,-1,-1))]
def typedRow79 : LPoly := [(24,(1,1,0,0,-1,0)),(79,(1,1,0,0,0,0)),(4,(1,1,0,1,-1,-1)),(4,(1,1,0,1,0,-1)),(18,(1,1,1,0,0,0))]
def SixGap23Row9 : LPoly := (((typedRow72++typedRow73)++(typedRow74++typedRow75))++((typedRow76++typedRow77)++(typedRow78++typedRow79)))
def typedRow80 : Residual := [(618,(0,0,0,1,0,-1)),(456,(0,1,0,0,-1,0)),(126,(0,1,0,1,-1,-1)),(408,(1,0,0,-1,0,0)),(126,(1,0,0,0,0,-1)),(10,(1,1,0,-1,-1,0)),(8,(-1,0,-1,0,0,1)),(48,(-1,0,-1,1,0,0)),(40,(0,0,-1,-1,0,1)),(698,(0,0,-1,0,0,0)),(40,(0,0,-1,1,0,-1)),(62,(0,1,-1,0,-1,0)),(36,(0,1,-1,1,-1,-1)),(32,(1,0,-1,-1,0,0)),(8,(1,0,-1,0,0,-1)),(6,(1,1,-1,-1,-1,0)),(48,(0,-1,0,-1,0,1)),(408,(0,-1,0,0,0,0)),(32,(0,-1,0,1,0,-1)),(74,(0,0,0,0,-1,0))]
def typedRow81 : Residual := [(6,(0,0,0,1,-1,-1)),(58,(1,-1,0,-1,0,0)),(22,(1,-1,0,0,0,-1)),(16,(1,0,0,0,-1,-1)),(8,(0,-1,-1,-1,0,1)),(142,(0,-1,-1,0,0,0)),(8,(0,-1,-1,1,0,-1)),(6,(1,-1,-1,-1,0,0)),(2,(1,-1,-1,0,0,-1)),(16,(1,0,-1,-1,-1,0)),(8,(-1,-1,1,0,1,0)),(2,(-1,0,1,-1,0,1)),(40,(-1,0,1,0,0,0)),(2,(-1,0,1,1,0,-1)),(8,(0,0,1,-1,0,0)),(8,(-1,-1,0,-1,1,1)),(48,(-1,-1,0,0,1,0)),(40,(-1,0,0,-1,0,1)),(698,(-1,0,0,0,0,0)),(40,(-1,0,0,1,0,-1))]
def typedRow82 : Residual := [(32,(-1,1,0,0,-1,0)),(8,(-1,1,0,1,-1,-1)),(126,(0,0,0,-1,0,0)),(36,(0,0,0,0,0,-1)),(22,(0,1,0,-1,-1,0)),(2,(-1,0,-1,-1,0,1)),(24,(-1,0,-1,0,0,0)),(2,(-1,0,-1,1,0,-1)),(8,(-1,1,-1,0,-1,0)),(8,(0,0,-1,-1,0,0)),(2,(0,1,-1,-1,-1,0)),(8,(-1,-1,0,-1,0,1)),(46,(-1,-1,0,0,0,0)),(8,(-1,-1,0,1,0,-1)),(22,(-1,0,0,0,-1,0)),(2,(-1,0,0,1,-1,-1)),(16,(0,0,0,-1,-1,0)),(36,(-1,-1,-1,0,0,0)),(2,(0,0,-1,0,-1,-1))]
def SixGap23CertRow9 : CertRow := ([(40,(0,0,0,1,0,-1),(1,1,0,-1,-1,0)),(8,(0,1,0,1,-1,-1),(1,0,-1,-1,0,0)),(16,(0,1,0,0,-1,0),(1,-1,0,-1,0,0)),(40,(0,1,-1,0,-1,0),(0,-1,0,0,0,0)),(8,(0,1,-1,0,-1,0),(0,-1,0,1,0,-1)),(8,(0,1,0,1,-1,-1),(1,-1,-1,-1,0,0)),(8,(1,0,0,0,0,-1),(-1,1,0,0,-1,0)),(40,(1,0,0,-1,0,0),(-1,-1,0,0,0,0)),(8,(1,0,0,0,0,-1),(-1,-1,0,0,0,0)),(8,(0,0,0,1,-1,-1),(0,0,0,-1,0,0)),(8,(0,0,0,0,-1,0),(-1,0,-1,0,0,0)),(8,(0,-1,-1,0,0,0),(0,0,0,-1,0,0)),(8,(1,1,-1,-1,-1,0),(-1,-1,0,0,0,0))],(typedRow80++(typedRow81++typedRow82)))
def SixPartition23R9PLLLRaw : LPoly := [(18,(-1,-1,-1,0,0,0)),(4,(-1,-1,0,-1,0,1)),(4,(-1,-1,0,-1,1,1)),(79,(-1,-1,0,0,0,0)),(24,(-1,-1,0,0,1,0)),(-20,(-1,-1,0,0,1,1)),(4,(-1,-1,0,1,0,-1)),(45,(-1,-1,0,1,1,0)),(4,(-1,-1,1,0,1,0)),(-4,(-1,-1,1,0,1,1)),(11,(-1,-1,1,1,1,0)),(1,(-1,0,-1,-1,0,1)),(-4,(-1,0,-1,0,-1,0)),(20,(-1,0,-1,0,0,0)),(4,(-1,0,-1,0,0,1)),(1,(-1,0,-1,1,0,-1)),(24,(-1,0,-1,1,0,0)),(20,(-1,0,0,-1,0,1))]
def SixPartition23R9PLLLVal : LPoly := [(20,(1,0,0,1,0,-1)),(24,(1,0,1,-1,0,0)),(1,(1,0,1,-1,0,1)),(4,(1,0,1,0,0,-1)),(20,(1,0,1,0,0,0)),(-4,(1,0,1,0,1,0)),(1,(1,0,1,1,0,-1)),(11,(1,1,-1,-1,-1,0)),(-4,(1,1,-1,0,-1,-1)),(4,(1,1,-1,0,-1,0)),(45,(1,1,0,-1,-1,0)),(4,(1,1,0,-1,0,1)),(-20,(1,1,0,0,-1,-1)),(24,(1,1,0,0,-1,0)),(79,(1,1,0,0,0,0)),(4,(1,1,0,1,-1,-1)),(4,(1,1,0,1,0,-1)),(18,(1,1,1,0,0,0))]

def SixPartition23R9PLLRRaw : LPoly := [(11,(-1,0,0,0,-1,0)),(349,(-1,0,0,0,0,0)),(79,(-1,0,0,0,0,1)),(8,(-1,0,0,0,1,1)),(1,(-1,0,0,1,-1,-1)),(20,(-1,0,0,1,0,-1)),(244,(-1,0,0,1,0,0)),(-8,(-1,0,0,1,1,0)),(1,(-1,0,1,-1,0,1)),(20,(-1,0,1,0,0,0)),(4,(-1,0,1,0,0,1)),(-4,(-1,0,1,0,1,1)),(1,(-1,0,1,1,0,-1)),(24,(-1,0,1,1,0,0)),(8,(-1,0,1,1,1,0)),(4,(-1,1,-1,0,-1,0)),(24,(-1,1,0,0,-1,0)),(11,(-1,1,0,0,0,1))]
def SixPartition23R9PLLRVal : LPoly := [(11,(1,-1,0,0,0,-1)),(24,(1,-1,0,0,1,0)),(4,(1,-1,1,0,1,0)),(8,(1,0,-1,-1,-1,0)),(24,(1,0,-1,-1,0,0)),(1,(1,0,-1,-1,0,1)),(-4,(1,0,-1,0,-1,-1)),(4,(1,0,-1,0,0,-1)),(20,(1,0,-1,0,0,0)),(1,(1,0,-1,1,0,-1)),(-8,(1,0,0,-1,-1,0)),(244,(1,0,0,-1,0,0)),(20,(1,0,0,-1,0,1)),(1,(1,0,0,-1,1,1)),(8,(1,0,0,0,-1,-1)),(79,(1,0,0,0,0,-1)),(349,(1,0,0,0,0,0)),(11,(1,0,0,0,1,0))]

def SixPartition23R9PLLRaw : LPoly := SixPartition23R9PLLLRaw++SixPartition23R9PLLRRaw
def typedRow83 : LPoly := [(11,(1,-1,0,0,0,-1)),(24,(1,-1,0,0,1,0)),(4,(1,-1,1,0,1,0)),(8,(1,0,-1,-1,-1,0)),(24,(1,0,-1,-1,0,0)),(1,(1,0,-1,-1,0,1)),(-4,(1,0,-1,0,-1,-1)),(4,(1,0,-1,0,0,-1)),(20,(1,0,-1,0,0,0)),(1,(1,0,-1,1,0,-1)),(-8,(1,0,0,-1,-1,0)),(244,(1,0,0,-1,0,0)),(20,(1,0,0,-1,0,1)),(1,(1,0,0,-1,1,1)),(8,(1,0,0,0,-1,-1)),(79,(1,0,0,0,0,-1)),(349,(1,0,0,0,0,0)),(11,(1,0,0,0,1,0)),(20,(1,0,0,1,0,-1)),(24,(1,0,1,-1,0,0))]
def typedRow84 : LPoly := [(1,(1,0,1,-1,0,1)),(4,(1,0,1,0,0,-1)),(20,(1,0,1,0,0,0)),(-4,(1,0,1,0,1,0)),(1,(1,0,1,1,0,-1)),(11,(1,1,-1,-1,-1,0)),(-4,(1,1,-1,0,-1,-1)),(4,(1,1,-1,0,-1,0)),(45,(1,1,0,-1,-1,0)),(4,(1,1,0,-1,0,1)),(-20,(1,1,0,0,-1,-1)),(24,(1,1,0,0,-1,0)),(79,(1,1,0,0,0,0)),(4,(1,1,0,1,-1,-1)),(4,(1,1,0,1,0,-1)),(18,(1,1,1,0,0,0))]
def SixPartition23R9PLLVal : LPoly := (typedRow83++typedRow84)

def SixPartition23R9PLRLRaw : LPoly := [(4,(-1,1,0,1,-1,-1)),(45,(-1,1,0,1,0,0)),(1,(-1,1,1,0,0,1)),(11,(-1,1,1,1,0,0)),(-4,(0,-1,-1,-1,0,0)),(4,(0,-1,-1,-1,0,1)),(79,(0,-1,-1,0,0,0)),(4,(0,-1,-1,1,0,-1)),(-20,(0,-1,0,-1,0,0)),(24,(0,-1,0,-1,0,1)),(79,(0,-1,0,-1,1,1)),(-4,(0,-1,0,0,0,-1)),(244,(0,-1,0,0,0,0)),(244,(0,-1,0,0,1,0)),(-4,(0,-1,0,0,1,1)),(24,(0,-1,0,1,0,-1)),(11,(0,-1,0,1,1,0)),(18,(0,-1,1,-1,1,1))]
def SixPartition23R9PLRLVal : LPoly := [(18,(0,1,-1,1,-1,-1)),(11,(0,1,0,-1,-1,0)),(24,(0,1,0,-1,0,1)),(-4,(0,1,0,0,-1,-1)),(244,(0,1,0,0,-1,0)),(244,(0,1,0,0,0,0)),(-4,(0,1,0,0,0,1)),(79,(0,1,0,1,-1,-1)),(24,(0,1,0,1,0,-1)),(-20,(0,1,0,1,0,0)),(4,(0,1,1,-1,0,1)),(79,(0,1,1,0,0,0)),(4,(0,1,1,1,0,-1)),(-4,(0,1,1,1,0,0)),(11,(1,-1,-1,-1,0,0)),(1,(1,-1,-1,0,0,-1)),(45,(1,-1,0,-1,0,0)),(4,(1,-1,0,-1,1,1))]

def SixPartition23R9PLRRRaw : LPoly := [(79,(0,-1,1,0,1,0)),(1,(0,-1,1,1,1,0)),(-4,(0,0,-1,-1,-1,0)),(4,(0,0,-1,-1,0,0)),(20,(0,0,-1,-1,0,1)),(1,(0,0,-1,0,-1,-1)),(-20,(0,0,-1,0,-1,0)),(349,(0,0,-1,0,0,0)),(-4,(0,0,-1,1,-1,-1)),(20,(0,0,-1,1,0,-1)),(4,(0,0,-1,1,0,0)),(8,(0,0,0,-1,-1,0)),(79,(0,0,0,-1,0,0)),(349,(0,0,0,-1,0,1)),(11,(0,0,0,-1,1,1)),(-4,(0,0,0,0,-1,-1)),(45,(0,0,0,0,-1,0)),(18,(0,0,0,0,0,-1))]
def SixPartition23R9PLRRVal : LPoly := [(18,(0,0,0,0,0,1)),(45,(0,0,0,0,1,0)),(-4,(0,0,0,0,1,1)),(11,(0,0,0,1,-1,-1)),(349,(0,0,0,1,0,-1)),(79,(0,0,0,1,0,0)),(8,(0,0,0,1,1,0)),(4,(0,0,1,-1,0,0)),(20,(0,0,1,-1,0,1)),(-4,(0,0,1,-1,1,1)),(349,(0,0,1,0,0,0)),(-20,(0,0,1,0,1,0)),(1,(0,0,1,0,1,1)),(20,(0,0,1,1,0,-1)),(4,(0,0,1,1,0,0)),(-4,(0,0,1,1,1,0)),(1,(0,1,-1,-1,-1,0)),(79,(0,1,-1,0,-1,0))]

def SixPartition23R9PLRRaw : LPoly := SixPartition23R9PLRLRaw++SixPartition23R9PLRRRaw
def typedRow85 : LPoly := [(18,(0,0,0,0,0,1)),(45,(0,0,0,0,1,0)),(-4,(0,0,0,0,1,1)),(11,(0,0,0,1,-1,-1)),(349,(0,0,0,1,0,-1)),(79,(0,0,0,1,0,0)),(8,(0,0,0,1,1,0)),(4,(0,0,1,-1,0,0)),(20,(0,0,1,-1,0,1)),(-4,(0,0,1,-1,1,1)),(349,(0,0,1,0,0,0)),(-20,(0,0,1,0,1,0)),(1,(0,0,1,0,1,1)),(20,(0,0,1,1,0,-1)),(4,(0,0,1,1,0,0)),(-4,(0,0,1,1,1,0)),(1,(0,1,-1,-1,-1,0)),(79,(0,1,-1,0,-1,0)),(18,(0,1,-1,1,-1,-1)),(11,(0,1,0,-1,-1,0))]
def typedRow86 : LPoly := [(24,(0,1,0,-1,0,1)),(-4,(0,1,0,0,-1,-1)),(244,(0,1,0,0,-1,0)),(244,(0,1,0,0,0,0)),(-4,(0,1,0,0,0,1)),(79,(0,1,0,1,-1,-1)),(24,(0,1,0,1,0,-1)),(-20,(0,1,0,1,0,0)),(4,(0,1,1,-1,0,1)),(79,(0,1,1,0,0,0)),(4,(0,1,1,1,0,-1)),(-4,(0,1,1,1,0,0)),(11,(1,-1,-1,-1,0,0)),(1,(1,-1,-1,0,0,-1)),(45,(1,-1,0,-1,0,0)),(4,(1,-1,0,-1,1,1))]
def SixPartition23R9PLRVal : LPoly := (typedRow85++typedRow86)

def SixPartition23R9PLRaw : LPoly := SixPartition23R9PLLRaw++SixPartition23R9PLRRaw
def typedRow87 : LPoly := [(18,(0,0,0,0,0,1)),(45,(0,0,0,0,1,0)),(-4,(0,0,0,0,1,1)),(11,(0,0,0,1,-1,-1)),(349,(0,0,0,1,0,-1)),(79,(0,0,0,1,0,0)),(8,(0,0,0,1,1,0)),(4,(0,0,1,-1,0,0)),(20,(0,0,1,-1,0,1)),(-4,(0,0,1,-1,1,1)),(349,(0,0,1,0,0,0)),(-20,(0,0,1,0,1,0)),(1,(0,0,1,0,1,1)),(20,(0,0,1,1,0,-1)),(4,(0,0,1,1,0,0)),(-4,(0,0,1,1,1,0)),(1,(0,1,-1,-1,-1,0)),(79,(0,1,-1,0,-1,0)),(18,(0,1,-1,1,-1,-1)),(11,(0,1,0,-1,-1,0))]
def typedRow88 : LPoly := [(24,(0,1,0,-1,0,1)),(-4,(0,1,0,0,-1,-1)),(244,(0,1,0,0,-1,0)),(244,(0,1,0,0,0,0)),(-4,(0,1,0,0,0,1)),(79,(0,1,0,1,-1,-1)),(24,(0,1,0,1,0,-1)),(-20,(0,1,0,1,0,0)),(4,(0,1,1,-1,0,1)),(79,(0,1,1,0,0,0)),(4,(0,1,1,1,0,-1)),(-4,(0,1,1,1,0,0)),(11,(1,-1,-1,-1,0,0)),(1,(1,-1,-1,0,0,-1)),(45,(1,-1,0,-1,0,0)),(4,(1,-1,0,-1,1,1)),(11,(1,-1,0,0,0,-1)),(24,(1,-1,0,0,1,0)),(4,(1,-1,1,0,1,0)),(8,(1,0,-1,-1,-1,0))]
def typedRow89 : LPoly := [(24,(1,0,-1,-1,0,0)),(1,(1,0,-1,-1,0,1)),(-4,(1,0,-1,0,-1,-1)),(4,(1,0,-1,0,0,-1)),(20,(1,0,-1,0,0,0)),(1,(1,0,-1,1,0,-1)),(-8,(1,0,0,-1,-1,0)),(244,(1,0,0,-1,0,0)),(20,(1,0,0,-1,0,1)),(1,(1,0,0,-1,1,1)),(8,(1,0,0,0,-1,-1)),(79,(1,0,0,0,0,-1)),(349,(1,0,0,0,0,0)),(11,(1,0,0,0,1,0)),(20,(1,0,0,1,0,-1)),(24,(1,0,1,-1,0,0)),(1,(1,0,1,-1,0,1)),(4,(1,0,1,0,0,-1)),(20,(1,0,1,0,0,0)),(-4,(1,0,1,0,1,0))]
def typedRow90 : LPoly := [(1,(1,0,1,1,0,-1)),(11,(1,1,-1,-1,-1,0)),(-4,(1,1,-1,0,-1,-1)),(4,(1,1,-1,0,-1,0)),(45,(1,1,0,-1,-1,0)),(4,(1,1,0,-1,0,1)),(-20,(1,1,0,0,-1,-1)),(24,(1,1,0,0,-1,0)),(79,(1,1,0,0,0,0)),(4,(1,1,0,1,-1,-1)),(4,(1,1,0,1,0,-1)),(18,(1,1,1,0,0,0))]
def SixPartition23R9PLVal : LPoly := ((typedRow87++typedRow88)++(typedRow89++typedRow90))

def SixPartition23R9PRLLRaw : LPoly := [(3491,(0,0,0,0,0,0)),(18,(0,0,0,0,0,1)),(45,(0,0,0,0,1,0)),(-4,(0,0,0,0,1,1)),(11,(0,0,0,1,-1,-1)),(349,(0,0,0,1,0,-1)),(79,(0,0,0,1,0,0)),(8,(0,0,0,1,1,0)),(4,(0,0,1,-1,0,0)),(20,(0,0,1,-1,0,1)),(-4,(0,0,1,-1,1,1)),(349,(0,0,1,0,0,0)),(-20,(0,0,1,0,1,0)),(1,(0,0,1,0,1,1)),(20,(0,0,1,1,0,-1)),(4,(0,0,1,1,0,0)),(-4,(0,0,1,1,1,0)),(1,(0,1,-1,-1,-1,0))]
def SixPartition23R9PRLLVal : LPoly := [(18,(0,0,0,0,0,1)),(45,(0,0,0,0,1,0)),(-4,(0,0,0,0,1,1)),(11,(0,0,0,1,-1,-1)),(349,(0,0,0,1,0,-1)),(79,(0,0,0,1,0,0)),(8,(0,0,0,1,1,0)),(4,(0,0,1,-1,0,0)),(20,(0,0,1,-1,0,1)),(-4,(0,0,1,-1,1,1)),(349,(0,0,1,0,0,0)),(-20,(0,0,1,0,1,0)),(1,(0,0,1,0,1,1)),(20,(0,0,1,1,0,-1)),(4,(0,0,1,1,0,0)),(-4,(0,0,1,1,1,0)),(1,(0,1,-1,-1,-1,0))]

def SixPartition23R9PRLRRaw : LPoly := [(79,(0,1,-1,0,-1,0)),(18,(0,1,-1,1,-1,-1)),(11,(0,1,0,-1,-1,0)),(24,(0,1,0,-1,0,1)),(-4,(0,1,0,0,-1,-1)),(244,(0,1,0,0,-1,0)),(244,(0,1,0,0,0,0)),(-4,(0,1,0,0,0,1)),(79,(0,1,0,1,-1,-1)),(24,(0,1,0,1,0,-1)),(-20,(0,1,0,1,0,0)),(4,(0,1,1,-1,0,1)),(79,(0,1,1,0,0,0)),(4,(0,1,1,1,0,-1)),(-4,(0,1,1,1,0,0)),(11,(1,-1,-1,-1,0,0)),(1,(1,-1,-1,0,0,-1)),(45,(1,-1,0,-1,0,0))]
def SixPartition23R9PRLRVal : LPoly := [(79,(0,1,-1,0,-1,0)),(18,(0,1,-1,1,-1,-1)),(11,(0,1,0,-1,-1,0)),(24,(0,1,0,-1,0,1)),(-4,(0,1,0,0,-1,-1)),(244,(0,1,0,0,-1,0)),(244,(0,1,0,0,0,0)),(-4,(0,1,0,0,0,1)),(79,(0,1,0,1,-1,-1)),(24,(0,1,0,1,0,-1)),(-20,(0,1,0,1,0,0)),(4,(0,1,1,-1,0,1)),(79,(0,1,1,0,0,0)),(4,(0,1,1,1,0,-1)),(-4,(0,1,1,1,0,0)),(11,(1,-1,-1,-1,0,0)),(1,(1,-1,-1,0,0,-1)),(45,(1,-1,0,-1,0,0))]

def SixPartition23R9PRLRaw : LPoly := SixPartition23R9PRLLRaw++SixPartition23R9PRLRRaw
def typedRow91 : LPoly := [(18,(0,0,0,0,0,1)),(45,(0,0,0,0,1,0)),(-4,(0,0,0,0,1,1)),(11,(0,0,0,1,-1,-1)),(349,(0,0,0,1,0,-1)),(79,(0,0,0,1,0,0)),(8,(0,0,0,1,1,0)),(4,(0,0,1,-1,0,0)),(20,(0,0,1,-1,0,1)),(-4,(0,0,1,-1,1,1)),(349,(0,0,1,0,0,0)),(-20,(0,0,1,0,1,0)),(1,(0,0,1,0,1,1)),(20,(0,0,1,1,0,-1)),(4,(0,0,1,1,0,0)),(-4,(0,0,1,1,1,0)),(1,(0,1,-1,-1,-1,0)),(79,(0,1,-1,0,-1,0)),(18,(0,1,-1,1,-1,-1)),(11,(0,1,0,-1,-1,0))]
def typedRow92 : LPoly := [(24,(0,1,0,-1,0,1)),(-4,(0,1,0,0,-1,-1)),(244,(0,1,0,0,-1,0)),(244,(0,1,0,0,0,0)),(-4,(0,1,0,0,0,1)),(79,(0,1,0,1,-1,-1)),(24,(0,1,0,1,0,-1)),(-20,(0,1,0,1,0,0)),(4,(0,1,1,-1,0,1)),(79,(0,1,1,0,0,0)),(4,(0,1,1,1,0,-1)),(-4,(0,1,1,1,0,0)),(11,(1,-1,-1,-1,0,0)),(1,(1,-1,-1,0,0,-1)),(45,(1,-1,0,-1,0,0))]
def SixPartition23R9PRLVal : LPoly := (typedRow91++typedRow92)

def SixPartition23R9PRRLRaw : LPoly := [(4,(1,-1,0,-1,1,1)),(11,(1,-1,0,0,0,-1)),(24,(1,-1,0,0,1,0)),(4,(1,-1,1,0,1,0)),(8,(1,0,-1,-1,-1,0)),(24,(1,0,-1,-1,0,0)),(1,(1,0,-1,-1,0,1)),(-4,(1,0,-1,0,-1,-1)),(4,(1,0,-1,0,0,-1)),(20,(1,0,-1,0,0,0)),(1,(1,0,-1,1,0,-1)),(-8,(1,0,0,-1,-1,0)),(244,(1,0,0,-1,0,0)),(20,(1,0,0,-1,0,1)),(1,(1,0,0,-1,1,1)),(8,(1,0,0,0,-1,-1)),(79,(1,0,0,0,0,-1)),(349,(1,0,0,0,0,0))]
def SixPartition23R9PRRLVal : LPoly := [(4,(1,-1,0,-1,1,1)),(11,(1,-1,0,0,0,-1)),(24,(1,-1,0,0,1,0)),(4,(1,-1,1,0,1,0)),(8,(1,0,-1,-1,-1,0)),(24,(1,0,-1,-1,0,0)),(1,(1,0,-1,-1,0,1)),(-4,(1,0,-1,0,-1,-1)),(4,(1,0,-1,0,0,-1)),(20,(1,0,-1,0,0,0)),(1,(1,0,-1,1,0,-1)),(-8,(1,0,0,-1,-1,0)),(244,(1,0,0,-1,0,0)),(20,(1,0,0,-1,0,1)),(1,(1,0,0,-1,1,1)),(8,(1,0,0,0,-1,-1)),(79,(1,0,0,0,0,-1)),(349,(1,0,0,0,0,0))]

def SixPartition23R9PRRRRaw : LPoly := [(11,(1,0,0,0,1,0)),(20,(1,0,0,1,0,-1)),(24,(1,0,1,-1,0,0)),(1,(1,0,1,-1,0,1)),(4,(1,0,1,0,0,-1)),(20,(1,0,1,0,0,0)),(-4,(1,0,1,0,1,0)),(1,(1,0,1,1,0,-1)),(11,(1,1,-1,-1,-1,0)),(-4,(1,1,-1,0,-1,-1)),(4,(1,1,-1,0,-1,0)),(45,(1,1,0,-1,-1,0)),(4,(1,1,0,-1,0,1)),(-20,(1,1,0,0,-1,-1)),(24,(1,1,0,0,-1,0)),(79,(1,1,0,0,0,0)),(4,(1,1,0,1,-1,-1)),(4,(1,1,0,1,0,-1)),(18,(1,1,1,0,0,0))]
def SixPartition23R9PRRRVal : LPoly := [(11,(1,0,0,0,1,0)),(20,(1,0,0,1,0,-1)),(24,(1,0,1,-1,0,0)),(1,(1,0,1,-1,0,1)),(4,(1,0,1,0,0,-1)),(20,(1,0,1,0,0,0)),(-4,(1,0,1,0,1,0)),(1,(1,0,1,1,0,-1)),(11,(1,1,-1,-1,-1,0)),(-4,(1,1,-1,0,-1,-1)),(4,(1,1,-1,0,-1,0)),(45,(1,1,0,-1,-1,0)),(4,(1,1,0,-1,0,1)),(-20,(1,1,0,0,-1,-1)),(24,(1,1,0,0,-1,0)),(79,(1,1,0,0,0,0)),(4,(1,1,0,1,-1,-1)),(4,(1,1,0,1,0,-1)),(18,(1,1,1,0,0,0))]

def SixPartition23R9PRRRaw : LPoly := SixPartition23R9PRRLRaw++SixPartition23R9PRRRRaw
def typedRow93 : LPoly := [(4,(1,-1,0,-1,1,1)),(11,(1,-1,0,0,0,-1)),(24,(1,-1,0,0,1,0)),(4,(1,-1,1,0,1,0)),(8,(1,0,-1,-1,-1,0)),(24,(1,0,-1,-1,0,0)),(1,(1,0,-1,-1,0,1)),(-4,(1,0,-1,0,-1,-1)),(4,(1,0,-1,0,0,-1)),(20,(1,0,-1,0,0,0)),(1,(1,0,-1,1,0,-1)),(-8,(1,0,0,-1,-1,0)),(244,(1,0,0,-1,0,0)),(20,(1,0,0,-1,0,1)),(1,(1,0,0,-1,1,1)),(8,(1,0,0,0,-1,-1)),(79,(1,0,0,0,0,-1)),(349,(1,0,0,0,0,0)),(11,(1,0,0,0,1,0)),(20,(1,0,0,1,0,-1))]
def typedRow94 : LPoly := [(24,(1,0,1,-1,0,0)),(1,(1,0,1,-1,0,1)),(4,(1,0,1,0,0,-1)),(20,(1,0,1,0,0,0)),(-4,(1,0,1,0,1,0)),(1,(1,0,1,1,0,-1)),(11,(1,1,-1,-1,-1,0)),(-4,(1,1,-1,0,-1,-1)),(4,(1,1,-1,0,-1,0)),(45,(1,1,0,-1,-1,0)),(4,(1,1,0,-1,0,1)),(-20,(1,1,0,0,-1,-1)),(24,(1,1,0,0,-1,0)),(79,(1,1,0,0,0,0)),(4,(1,1,0,1,-1,-1)),(4,(1,1,0,1,0,-1)),(18,(1,1,1,0,0,0))]
def SixPartition23R9PRRVal : LPoly := (typedRow93++typedRow94)

def SixPartition23R9PRRaw : LPoly := SixPartition23R9PRLRaw++SixPartition23R9PRRRaw
def typedRow95 : LPoly := [(18,(0,0,0,0,0,1)),(45,(0,0,0,0,1,0)),(-4,(0,0,0,0,1,1)),(11,(0,0,0,1,-1,-1)),(349,(0,0,0,1,0,-1)),(79,(0,0,0,1,0,0)),(8,(0,0,0,1,1,0)),(4,(0,0,1,-1,0,0)),(20,(0,0,1,-1,0,1)),(-4,(0,0,1,-1,1,1)),(349,(0,0,1,0,0,0)),(-20,(0,0,1,0,1,0)),(1,(0,0,1,0,1,1)),(20,(0,0,1,1,0,-1)),(4,(0,0,1,1,0,0)),(-4,(0,0,1,1,1,0)),(1,(0,1,-1,-1,-1,0)),(79,(0,1,-1,0,-1,0)),(18,(0,1,-1,1,-1,-1)),(11,(0,1,0,-1,-1,0))]
def typedRow96 : LPoly := [(24,(0,1,0,-1,0,1)),(-4,(0,1,0,0,-1,-1)),(244,(0,1,0,0,-1,0)),(244,(0,1,0,0,0,0)),(-4,(0,1,0,0,0,1)),(79,(0,1,0,1,-1,-1)),(24,(0,1,0,1,0,-1)),(-20,(0,1,0,1,0,0)),(4,(0,1,1,-1,0,1)),(79,(0,1,1,0,0,0)),(4,(0,1,1,1,0,-1)),(-4,(0,1,1,1,0,0)),(11,(1,-1,-1,-1,0,0)),(1,(1,-1,-1,0,0,-1)),(45,(1,-1,0,-1,0,0)),(4,(1,-1,0,-1,1,1)),(11,(1,-1,0,0,0,-1)),(24,(1,-1,0,0,1,0)),(4,(1,-1,1,0,1,0)),(8,(1,0,-1,-1,-1,0))]
def typedRow97 : LPoly := [(24,(1,0,-1,-1,0,0)),(1,(1,0,-1,-1,0,1)),(-4,(1,0,-1,0,-1,-1)),(4,(1,0,-1,0,0,-1)),(20,(1,0,-1,0,0,0)),(1,(1,0,-1,1,0,-1)),(-8,(1,0,0,-1,-1,0)),(244,(1,0,0,-1,0,0)),(20,(1,0,0,-1,0,1)),(1,(1,0,0,-1,1,1)),(8,(1,0,0,0,-1,-1)),(79,(1,0,0,0,0,-1)),(349,(1,0,0,0,0,0)),(11,(1,0,0,0,1,0)),(20,(1,0,0,1,0,-1)),(24,(1,0,1,-1,0,0)),(1,(1,0,1,-1,0,1)),(4,(1,0,1,0,0,-1)),(20,(1,0,1,0,0,0)),(-4,(1,0,1,0,1,0))]
def typedRow98 : LPoly := [(1,(1,0,1,1,0,-1)),(11,(1,1,-1,-1,-1,0)),(-4,(1,1,-1,0,-1,-1)),(4,(1,1,-1,0,-1,0)),(45,(1,1,0,-1,-1,0)),(4,(1,1,0,-1,0,1)),(-20,(1,1,0,0,-1,-1)),(24,(1,1,0,0,-1,0)),(79,(1,1,0,0,0,0)),(4,(1,1,0,1,-1,-1)),(4,(1,1,0,1,0,-1)),(18,(1,1,1,0,0,0))]
def SixPartition23R9PRVal : LPoly := ((typedRow95++typedRow96)++(typedRow97++typedRow98))

def SixPartition23R9PRaw : LPoly := SixPartition23R9PLRaw++SixPartition23R9PRRaw
def typedRow99 : LPoly := [(36,(0,0,0,0,0,1)),(90,(0,0,0,0,1,0)),(-8,(0,0,0,0,1,1)),(22,(0,0,0,1,-1,-1)),(698,(0,0,0,1,0,-1)),(158,(0,0,0,1,0,0)),(16,(0,0,0,1,1,0)),(8,(0,0,1,-1,0,0)),(40,(0,0,1,-1,0,1)),(-8,(0,0,1,-1,1,1)),(698,(0,0,1,0,0,0)),(-40,(0,0,1,0,1,0)),(2,(0,0,1,0,1,1)),(40,(0,0,1,1,0,-1)),(8,(0,0,1,1,0,0)),(-8,(0,0,1,1,1,0)),(2,(0,1,-1,-1,-1,0)),(158,(0,1,-1,0,-1,0)),(36,(0,1,-1,1,-1,-1)),(22,(0,1,0,-1,-1,0))]
def typedRow100 : LPoly := [(48,(0,1,0,-1,0,1)),(-8,(0,1,0,0,-1,-1)),(488,(0,1,0,0,-1,0)),(488,(0,1,0,0,0,0)),(-8,(0,1,0,0,0,1)),(158,(0,1,0,1,-1,-1)),(48,(0,1,0,1,0,-1)),(-40,(0,1,0,1,0,0)),(8,(0,1,1,-1,0,1)),(158,(0,1,1,0,0,0)),(8,(0,1,1,1,0,-1)),(-8,(0,1,1,1,0,0)),(22,(1,-1,-1,-1,0,0)),(2,(1,-1,-1,0,0,-1)),(90,(1,-1,0,-1,0,0)),(8,(1,-1,0,-1,1,1)),(22,(1,-1,0,0,0,-1)),(48,(1,-1,0,0,1,0)),(8,(1,-1,1,0,1,0)),(16,(1,0,-1,-1,-1,0))]
def typedRow101 : LPoly := [(48,(1,0,-1,-1,0,0)),(2,(1,0,-1,-1,0,1)),(-8,(1,0,-1,0,-1,-1)),(8,(1,0,-1,0,0,-1)),(40,(1,0,-1,0,0,0)),(2,(1,0,-1,1,0,-1)),(-16,(1,0,0,-1,-1,0)),(488,(1,0,0,-1,0,0)),(40,(1,0,0,-1,0,1)),(2,(1,0,0,-1,1,1)),(16,(1,0,0,0,-1,-1)),(158,(1,0,0,0,0,-1)),(698,(1,0,0,0,0,0)),(22,(1,0,0,0,1,0)),(40,(1,0,0,1,0,-1)),(48,(1,0,1,-1,0,0)),(2,(1,0,1,-1,0,1)),(8,(1,0,1,0,0,-1)),(40,(1,0,1,0,0,0)),(-8,(1,0,1,0,1,0))]
def typedRow102 : LPoly := [(2,(1,0,1,1,0,-1)),(22,(1,1,-1,-1,-1,0)),(-8,(1,1,-1,0,-1,-1)),(8,(1,1,-1,0,-1,0)),(90,(1,1,0,-1,-1,0)),(8,(1,1,0,-1,0,1)),(-40,(1,1,0,0,-1,-1)),(48,(1,1,0,0,-1,0)),(158,(1,1,0,0,0,0)),(8,(1,1,0,1,-1,-1)),(8,(1,1,0,1,0,-1)),(36,(1,1,1,0,0,0))]
def SixPartition23R9PVal : LPoly := ((typedRow99++typedRow100)++(typedRow101++typedRow102))

def typedRow103 : LPoly := [(80,(0,0,0,1,0,-1)),(80,(1,1,0,-1,-1,0)),(-40,(1,1,0,0,-1,-1)),(16,(0,1,0,1,-1,-1)),(16,(1,0,-1,-1,0,0)),(-8,(1,1,-1,0,-1,-1)),(32,(0,1,0,0,-1,0)),(32,(1,-1,0,-1,0,0)),(-16,(1,0,0,-1,-1,0)),(80,(0,1,-1,0,-1,0)),(80,(0,-1,0,0,0,0)),(-40,(0,0,-1,0,-1,0)),(16,(0,1,-1,0,-1,0)),(16,(0,-1,0,1,0,-1)),(-8,(0,0,-1,1,-1,-1)),(16,(0,1,0,1,-1,-1)),(16,(1,-1,-1,-1,0,0)),(-8,(1,0,-1,0,-1,-1)),(16,(1,0,0,0,0,-1)),(16,(-1,1,0,0,-1,0))]
def typedRow104 : LPoly := [(-8,(0,1,0,0,-1,-1)),(80,(1,0,0,-1,0,0)),(80,(-1,-1,0,0,0,0)),(-40,(0,-1,0,-1,0,0))]
def SixPartition23R9QLLRaw : LPoly := (typedRow103++typedRow104)
def typedRow105 : LPoly := [(80,(0,0,0,1,0,-1)),(-8,(0,0,1,-1,1,1)),(-40,(0,0,1,0,1,0)),(96,(0,1,-1,0,-1,0)),(16,(0,1,0,-1,0,1)),(-8,(0,1,0,0,-1,-1)),(32,(0,1,0,0,-1,0)),(80,(0,1,0,0,0,0)),(32,(0,1,0,1,-1,-1)),(-40,(0,1,0,1,0,0)),(16,(1,-1,-1,-1,0,0)),(32,(1,-1,0,-1,0,0)),(16,(1,-1,0,0,1,0)),(16,(1,0,-1,-1,0,0)),(-8,(1,0,-1,0,-1,-1)),(-16,(1,0,0,-1,-1,0)),(80,(1,0,0,-1,0,0)),(16,(1,0,0,0,0,-1)),(-8,(1,1,-1,0,-1,-1)),(80,(1,1,0,-1,-1,0))]
def typedRow106 : LPoly := [(-40,(1,1,0,0,-1,-1)),(80,(1,1,0,0,0,0))]
def SixPartition23R9QLLVal : LPoly := (typedRow105++typedRow106)

def typedRow107 : LPoly := [(16,(1,0,0,0,0,-1)),(16,(-1,-1,0,0,0,0)),(-8,(0,-1,0,0,0,-1)),(16,(0,0,0,1,-1,-1)),(16,(0,0,0,-1,0,0)),(-8,(0,0,0,0,-1,-1)),(16,(0,0,0,0,-1,0)),(16,(-1,0,-1,0,0,0)),(-8,(-1,0,-1,0,-1,0)),(16,(0,-1,-1,0,0,0)),(16,(0,0,0,-1,0,0)),(-8,(0,-1,-1,-1,0,0)),(16,(1,1,-1,-1,-1,0)),(16,(-1,-1,0,0,0,0)),(-8,(0,0,-1,-1,-1,0)),(618,(0,0,0,1,0,-1)),(456,(0,1,0,0,-1,0)),(126,(0,1,0,1,-1,-1)),(408,(1,0,0,-1,0,0)),(126,(1,0,0,0,0,-1))]
def typedRow108 : LPoly := [(10,(1,1,0,-1,-1,0)),(8,(-1,0,-1,0,0,1)),(48,(-1,0,-1,1,0,0)),(40,(0,0,-1,-1,0,1)),(698,(0,0,-1,0,0,0))]
def SixPartition23R9QLRRaw : LPoly := (typedRow107++typedRow108)
def typedRow109 : LPoly := [(16,(0,0,0,0,1,0)),(-8,(0,0,0,0,1,1)),(16,(0,0,0,1,-1,-1)),(618,(0,0,0,1,0,-1)),(32,(0,0,0,1,0,0)),(698,(0,0,1,0,0,0)),(40,(0,0,1,1,0,-1)),(-8,(0,0,1,1,1,0)),(456,(0,1,0,0,-1,0)),(-8,(0,1,0,0,0,1)),(126,(0,1,0,1,-1,-1)),(16,(0,1,1,0,0,0)),(-8,(0,1,1,1,0,0)),(408,(1,0,0,-1,0,0)),(142,(1,0,0,0,0,-1)),(48,(1,0,1,-1,0,0)),(8,(1,0,1,0,0,-1)),(16,(1,0,1,0,0,0)),(-8,(1,0,1,0,1,0)),(16,(1,1,-1,-1,-1,0))]
def typedRow110 : LPoly := [(10,(1,1,0,-1,-1,0)),(32,(1,1,0,0,0,0))]
def SixPartition23R9QLRVal : LPoly := (typedRow109++typedRow110)

def SixPartition23R9QLRaw : LPoly := SixPartition23R9QLLRaw++SixPartition23R9QLRRaw
def typedRow111 : LPoly := [(16,(0,0,0,0,1,0)),(-8,(0,0,0,0,1,1)),(16,(0,0,0,1,-1,-1)),(698,(0,0,0,1,0,-1)),(32,(0,0,0,1,0,0)),(-8,(0,0,1,-1,1,1)),(698,(0,0,1,0,0,0)),(-40,(0,0,1,0,1,0)),(40,(0,0,1,1,0,-1)),(-8,(0,0,1,1,1,0)),(96,(0,1,-1,0,-1,0)),(16,(0,1,0,-1,0,1)),(-8,(0,1,0,0,-1,-1)),(488,(0,1,0,0,-1,0)),(80,(0,1,0,0,0,0)),(-8,(0,1,0,0,0,1)),(158,(0,1,0,1,-1,-1)),(-40,(0,1,0,1,0,0)),(16,(0,1,1,0,0,0)),(-8,(0,1,1,1,0,0))]
def typedRow112 : LPoly := [(16,(1,-1,-1,-1,0,0)),(32,(1,-1,0,-1,0,0)),(16,(1,-1,0,0,1,0)),(16,(1,0,-1,-1,0,0)),(-8,(1,0,-1,0,-1,-1)),(-16,(1,0,0,-1,-1,0)),(488,(1,0,0,-1,0,0)),(158,(1,0,0,0,0,-1)),(48,(1,0,1,-1,0,0)),(8,(1,0,1,0,0,-1)),(16,(1,0,1,0,0,0)),(-8,(1,0,1,0,1,0)),(16,(1,1,-1,-1,-1,0)),(-8,(1,1,-1,0,-1,-1)),(90,(1,1,0,-1,-1,0)),(-40,(1,1,0,0,-1,-1)),(112,(1,1,0,0,0,0))]
def SixPartition23R9QLVal : LPoly := (typedRow111++typedRow112)

def typedRow113 : LPoly := [(40,(0,0,-1,1,0,-1)),(62,(0,1,-1,0,-1,0)),(36,(0,1,-1,1,-1,-1)),(32,(1,0,-1,-1,0,0)),(8,(1,0,-1,0,0,-1)),(6,(1,1,-1,-1,-1,0)),(48,(0,-1,0,-1,0,1)),(408,(0,-1,0,0,0,0)),(32,(0,-1,0,1,0,-1)),(74,(0,0,0,0,-1,0)),(6,(0,0,0,1,-1,-1)),(58,(1,-1,0,-1,0,0)),(22,(1,-1,0,0,0,-1)),(16,(1,0,0,0,-1,-1)),(8,(0,-1,-1,-1,0,1)),(142,(0,-1,-1,0,0,0)),(8,(0,-1,-1,1,0,-1)),(6,(1,-1,-1,-1,0,0)),(2,(1,-1,-1,0,0,-1)),(16,(1,0,-1,-1,-1,0))]
def typedRow114 : LPoly := [(8,(-1,-1,1,0,1,0)),(2,(-1,0,1,-1,0,1)),(40,(-1,0,1,0,0,0)),(2,(-1,0,1,1,0,-1))]
def SixPartition23R9QRLRaw : LPoly := (typedRow113++typedRow114)
def typedRow115 : LPoly := [(74,(0,0,0,0,1,0)),(6,(0,0,0,1,-1,-1)),(40,(0,0,1,-1,0,1)),(62,(0,1,-1,0,-1,0)),(36,(0,1,-1,1,-1,-1)),(32,(0,1,0,-1,0,1)),(408,(0,1,0,0,0,0)),(48,(0,1,0,1,0,-1)),(8,(0,1,1,-1,0,1)),(142,(0,1,1,0,0,0)),(8,(0,1,1,1,0,-1)),(6,(1,-1,-1,-1,0,0)),(2,(1,-1,-1,0,0,-1)),(58,(1,-1,0,-1,0,0)),(22,(1,-1,0,0,0,-1)),(16,(1,0,-1,-1,-1,0)),(32,(1,0,-1,-1,0,0)),(2,(1,0,-1,-1,0,1)),(8,(1,0,-1,0,0,-1)),(40,(1,0,-1,0,0,0))]
def typedRow116 : LPoly := [(2,(1,0,-1,1,0,-1)),(16,(1,0,0,0,-1,-1)),(6,(1,1,-1,-1,-1,0)),(8,(1,1,-1,0,-1,0))]
def SixPartition23R9QRLVal : LPoly := (typedRow115++typedRow116)

def typedRow117 : LPoly := [(8,(0,0,1,-1,0,0)),(8,(-1,-1,0,-1,1,1)),(48,(-1,-1,0,0,1,0)),(40,(-1,0,0,-1,0,1)),(698,(-1,0,0,0,0,0)),(40,(-1,0,0,1,0,-1)),(32,(-1,1,0,0,-1,0)),(8,(-1,1,0,1,-1,-1)),(126,(0,0,0,-1,0,0)),(36,(0,0,0,0,0,-1)),(22,(0,1,0,-1,-1,0)),(2,(-1,0,-1,-1,0,1)),(24,(-1,0,-1,0,0,0)),(2,(-1,0,-1,1,0,-1)),(8,(-1,1,-1,0,-1,0)),(8,(0,0,-1,-1,0,0)),(2,(0,1,-1,-1,-1,0)),(8,(-1,-1,0,-1,0,1)),(46,(-1,-1,0,0,0,0)),(8,(-1,-1,0,1,0,-1))]
def typedRow118 : LPoly := [(22,(-1,0,0,0,-1,0)),(2,(-1,0,0,1,-1,-1)),(16,(0,0,0,-1,-1,0)),(36,(-1,-1,-1,0,0,0)),(2,(0,0,-1,0,-1,-1))]
def SixPartition23R9QRRRaw : LPoly := (typedRow117++typedRow118)
def typedRow119 : LPoly := [(36,(0,0,0,0,0,1)),(126,(0,0,0,1,0,0)),(16,(0,0,0,1,1,0)),(8,(0,0,1,-1,0,0)),(2,(0,0,1,0,1,1)),(8,(0,0,1,1,0,0)),(2,(0,1,-1,-1,-1,0)),(22,(0,1,0,-1,-1,0)),(8,(1,-1,0,-1,1,1)),(32,(1,-1,0,0,1,0)),(8,(1,-1,1,0,1,0)),(40,(1,0,0,-1,0,1)),(2,(1,0,0,-1,1,1)),(698,(1,0,0,0,0,0)),(22,(1,0,0,0,1,0)),(40,(1,0,0,1,0,-1)),(2,(1,0,1,-1,0,1)),(24,(1,0,1,0,0,0)),(2,(1,0,1,1,0,-1)),(8,(1,1,0,-1,0,1))]
def typedRow120 : LPoly := [(48,(1,1,0,0,-1,0)),(46,(1,1,0,0,0,0)),(8,(1,1,0,1,-1,-1)),(8,(1,1,0,1,0,-1)),(36,(1,1,1,0,0,0))]
def SixPartition23R9QRRVal : LPoly := (typedRow119++typedRow120)

def SixPartition23R9QRRaw : LPoly := SixPartition23R9QRLRaw++SixPartition23R9QRRRaw
def typedRow121 : LPoly := [(36,(0,0,0,0,0,1)),(74,(0,0,0,0,1,0)),(6,(0,0,0,1,-1,-1)),(126,(0,0,0,1,0,0)),(16,(0,0,0,1,1,0)),(8,(0,0,1,-1,0,0)),(40,(0,0,1,-1,0,1)),(2,(0,0,1,0,1,1)),(8,(0,0,1,1,0,0)),(2,(0,1,-1,-1,-1,0)),(62,(0,1,-1,0,-1,0)),(36,(0,1,-1,1,-1,-1)),(22,(0,1,0,-1,-1,0)),(32,(0,1,0,-1,0,1)),(408,(0,1,0,0,0,0)),(48,(0,1,0,1,0,-1)),(8,(0,1,1,-1,0,1)),(142,(0,1,1,0,0,0)),(8,(0,1,1,1,0,-1)),(6,(1,-1,-1,-1,0,0))]
def typedRow122 : LPoly := [(2,(1,-1,-1,0,0,-1)),(58,(1,-1,0,-1,0,0)),(8,(1,-1,0,-1,1,1)),(22,(1,-1,0,0,0,-1)),(32,(1,-1,0,0,1,0)),(8,(1,-1,1,0,1,0)),(16,(1,0,-1,-1,-1,0)),(32,(1,0,-1,-1,0,0)),(2,(1,0,-1,-1,0,1)),(8,(1,0,-1,0,0,-1)),(40,(1,0,-1,0,0,0)),(2,(1,0,-1,1,0,-1)),(40,(1,0,0,-1,0,1)),(2,(1,0,0,-1,1,1)),(16,(1,0,0,0,-1,-1)),(698,(1,0,0,0,0,0)),(22,(1,0,0,0,1,0)),(40,(1,0,0,1,0,-1)),(2,(1,0,1,-1,0,1)),(24,(1,0,1,0,0,0))]
def typedRow123 : LPoly := [(2,(1,0,1,1,0,-1)),(6,(1,1,-1,-1,-1,0)),(8,(1,1,-1,0,-1,0)),(8,(1,1,0,-1,0,1)),(48,(1,1,0,0,-1,0)),(46,(1,1,0,0,0,0)),(8,(1,1,0,1,-1,-1)),(8,(1,1,0,1,0,-1)),(36,(1,1,1,0,0,0))]
def SixPartition23R9QRVal : LPoly := (typedRow121++(typedRow122++typedRow123))

def SixPartition23R9QRaw : LPoly := SixPartition23R9QLRaw++SixPartition23R9QRRaw
def typedRow124 : LPoly := [(36,(0,0,0,0,0,1)),(90,(0,0,0,0,1,0)),(-8,(0,0,0,0,1,1)),(22,(0,0,0,1,-1,-1)),(698,(0,0,0,1,0,-1)),(158,(0,0,0,1,0,0)),(16,(0,0,0,1,1,0)),(8,(0,0,1,-1,0,0)),(40,(0,0,1,-1,0,1)),(-8,(0,0,1,-1,1,1)),(698,(0,0,1,0,0,0)),(-40,(0,0,1,0,1,0)),(2,(0,0,1,0,1,1)),(40,(0,0,1,1,0,-1)),(8,(0,0,1,1,0,0)),(-8,(0,0,1,1,1,0)),(2,(0,1,-1,-1,-1,0)),(158,(0,1,-1,0,-1,0)),(36,(0,1,-1,1,-1,-1)),(22,(0,1,0,-1,-1,0))]
def typedRow125 : LPoly := [(48,(0,1,0,-1,0,1)),(-8,(0,1,0,0,-1,-1)),(488,(0,1,0,0,-1,0)),(488,(0,1,0,0,0,0)),(-8,(0,1,0,0,0,1)),(158,(0,1,0,1,-1,-1)),(48,(0,1,0,1,0,-1)),(-40,(0,1,0,1,0,0)),(8,(0,1,1,-1,0,1)),(158,(0,1,1,0,0,0)),(8,(0,1,1,1,0,-1)),(-8,(0,1,1,1,0,0)),(22,(1,-1,-1,-1,0,0)),(2,(1,-1,-1,0,0,-1)),(90,(1,-1,0,-1,0,0)),(8,(1,-1,0,-1,1,1)),(22,(1,-1,0,0,0,-1)),(48,(1,-1,0,0,1,0)),(8,(1,-1,1,0,1,0)),(16,(1,0,-1,-1,-1,0))]
def typedRow126 : LPoly := [(48,(1,0,-1,-1,0,0)),(2,(1,0,-1,-1,0,1)),(-8,(1,0,-1,0,-1,-1)),(8,(1,0,-1,0,0,-1)),(40,(1,0,-1,0,0,0)),(2,(1,0,-1,1,0,-1)),(-16,(1,0,0,-1,-1,0)),(488,(1,0,0,-1,0,0)),(40,(1,0,0,-1,0,1)),(2,(1,0,0,-1,1,1)),(16,(1,0,0,0,-1,-1)),(158,(1,0,0,0,0,-1)),(698,(1,0,0,0,0,0)),(22,(1,0,0,0,1,0)),(40,(1,0,0,1,0,-1)),(48,(1,0,1,-1,0,0)),(2,(1,0,1,-1,0,1)),(8,(1,0,1,0,0,-1)),(40,(1,0,1,0,0,0)),(-8,(1,0,1,0,1,0))]
def typedRow127 : LPoly := [(2,(1,0,1,1,0,-1)),(22,(1,1,-1,-1,-1,0)),(-8,(1,1,-1,0,-1,-1)),(8,(1,1,-1,0,-1,0)),(90,(1,1,0,-1,-1,0)),(8,(1,1,0,-1,0,1)),(-40,(1,1,0,0,-1,-1)),(48,(1,1,0,0,-1,0)),(158,(1,1,0,0,0,0)),(8,(1,1,0,1,-1,-1)),(8,(1,1,0,1,0,-1)),(36,(1,1,1,0,0,0))]
def SixPartition23R9QVal : LPoly := ((typedRow124++typedRow125)++(typedRow126++typedRow127))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition23R9PLLLEq : normGapFuel 142 SixPartition23R9PLLLRaw = SixPartition23R9PLLLVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition23R9PLLREq : normGapFuel 142 SixPartition23R9PLLRRaw = SixPartition23R9PLLRVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition23R9PLLEq : normGapFuel 143 SixPartition23R9PLLRaw = SixPartition23R9PLLVal := by
  change addLP (normGapFuel 142 SixPartition23R9PLLLRaw) (normGapFuel 142 SixPartition23R9PLLRRaw) = SixPartition23R9PLLVal
  rw [SixPartition23R9PLLLEq,SixPartition23R9PLLREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition23R9PLRLEq : normGapFuel 142 SixPartition23R9PLRLRaw = SixPartition23R9PLRLVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition23R9PLRREq : normGapFuel 142 SixPartition23R9PLRRRaw = SixPartition23R9PLRRVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition23R9PLREq : normGapFuel 143 SixPartition23R9PLRRaw = SixPartition23R9PLRVal := by
  change addLP (normGapFuel 142 SixPartition23R9PLRLRaw) (normGapFuel 142 SixPartition23R9PLRRRaw) = SixPartition23R9PLRVal
  rw [SixPartition23R9PLRLEq,SixPartition23R9PLRREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition23R9PLEq : normGapFuel 144 SixPartition23R9PLRaw = SixPartition23R9PLVal := by
  change addLP (normGapFuel 143 SixPartition23R9PLLRaw) (normGapFuel 143 SixPartition23R9PLRRaw) = SixPartition23R9PLVal
  rw [SixPartition23R9PLLEq,SixPartition23R9PLREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition23R9PRLLEq : normGapFuel 142 SixPartition23R9PRLLRaw = SixPartition23R9PRLLVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition23R9PRLREq : normGapFuel 142 SixPartition23R9PRLRRaw = SixPartition23R9PRLRVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition23R9PRLEq : normGapFuel 143 SixPartition23R9PRLRaw = SixPartition23R9PRLVal := by
  change addLP (normGapFuel 142 SixPartition23R9PRLLRaw) (normGapFuel 142 SixPartition23R9PRLRRaw) = SixPartition23R9PRLVal
  rw [SixPartition23R9PRLLEq,SixPartition23R9PRLREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition23R9PRRLEq : normGapFuel 142 SixPartition23R9PRRLRaw = SixPartition23R9PRRLVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition23R9PRRREq : normGapFuel 142 SixPartition23R9PRRRRaw = SixPartition23R9PRRRVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition23R9PRREq : normGapFuel 143 SixPartition23R9PRRRaw = SixPartition23R9PRRVal := by
  change addLP (normGapFuel 142 SixPartition23R9PRRLRaw) (normGapFuel 142 SixPartition23R9PRRRRaw) = SixPartition23R9PRRVal
  rw [SixPartition23R9PRRLEq,SixPartition23R9PRRREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition23R9PREq : normGapFuel 144 SixPartition23R9PRRaw = SixPartition23R9PRVal := by
  change addLP (normGapFuel 143 SixPartition23R9PRLRaw) (normGapFuel 143 SixPartition23R9PRRRaw) = SixPartition23R9PRVal
  rw [SixPartition23R9PRLEq,SixPartition23R9PRREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition23R9PEq : normGapFuel 145 SixPartition23R9PRaw = SixPartition23R9PVal := by
  change addLP (normGapFuel 144 SixPartition23R9PLRaw) (normGapFuel 144 SixPartition23R9PRRaw) = SixPartition23R9PVal
  rw [SixPartition23R9PLEq,SixPartition23R9PREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition23R9QLLEq : normGapFuel 96 SixPartition23R9QLLRaw = SixPartition23R9QLLVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition23R9QLREq : normGapFuel 96 SixPartition23R9QLRRaw = SixPartition23R9QLRVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition23R9QLEq : normGapFuel 97 SixPartition23R9QLRaw = SixPartition23R9QLVal := by
  change addLP (normGapFuel 96 SixPartition23R9QLLRaw) (normGapFuel 96 SixPartition23R9QLRRaw) = SixPartition23R9QLVal
  rw [SixPartition23R9QLLEq,SixPartition23R9QLREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition23R9QRLEq : normGapFuel 96 SixPartition23R9QRLRaw = SixPartition23R9QRLVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition23R9QRREq : normGapFuel 96 SixPartition23R9QRRRaw = SixPartition23R9QRRVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition23R9QREq : normGapFuel 97 SixPartition23R9QRRaw = SixPartition23R9QRVal := by
  change addLP (normGapFuel 96 SixPartition23R9QRLRaw) (normGapFuel 96 SixPartition23R9QRRRaw) = SixPartition23R9QRVal
  rw [SixPartition23R9QRLEq,SixPartition23R9QRREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition23R9QEq : normGapFuel 98 SixPartition23R9QRaw = SixPartition23R9QVal := by
  change addLP (normGapFuel 97 SixPartition23R9QLRaw) (normGapFuel 97 SixPartition23R9QRRaw) = SixPartition23R9QVal
  rw [SixPartition23R9QLEq,SixPartition23R9QREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixGap23CompRow9 : normGapLP SixGap23Row9=normGapLP (compLP SixGap23CertRow9.1 SixGap23CertRow9.2) := by
  change normGapFuel 145 SixPartition23R9PRaw=normGapFuel 98 SixPartition23R9QRaw
  rw [SixPartition23R9PEq,SixPartition23R9QEq]
  rfl

def typedRow128 : LPoly := [(1,(-1,-1,-1,-1,0,1)),(10,(-1,-1,-1,0,0,0)),(1,(-1,-1,-1,1,0,-1)),(3,(-1,-1,0,-1,0,1)),(3,(-1,-1,0,-1,1,1)),(20,(-1,-1,0,0,0,0)),(9,(-1,-1,0,0,1,0)),(-5,(-1,-1,0,0,1,1)),(3,(-1,-1,0,1,0,-1)),(10,(-1,-1,0,1,1,0)),(1,(-1,-1,1,-1,1,1)),(3,(-1,-1,1,0,1,0)),(-3,(-1,-1,1,0,1,1)),(6,(-1,-1,1,1,1,0)),(-3,(-1,0,-1,0,-1,0)),(4,(-1,0,-1,0,0,0)),(3,(-1,0,-1,0,0,1)),(-1,(-1,0,-1,1,-1,-1)),(9,(-1,0,-1,1,0,0)),(4,(-1,0,0,-1,0,1))]
def typedRow129 : LPoly := [(6,(-1,0,0,0,-1,0)),(50,(-1,0,0,0,0,0)),(20,(-1,0,0,0,0,1)),(4,(-1,0,0,0,1,1)),(2,(-1,0,0,1,-1,-1)),(4,(-1,0,0,1,0,-1)),(38,(-1,0,0,1,0,0)),(4,(-1,0,1,0,0,0)),(3,(-1,0,1,0,0,1)),(-4,(-1,0,1,0,1,1)),(9,(-1,0,1,1,0,0)),(4,(-1,0,1,1,1,0)),(3,(-1,1,-1,0,-1,0)),(1,(-1,1,-1,1,-1,-1)),(9,(-1,1,0,0,-1,0)),(6,(-1,1,0,0,0,1)),(3,(-1,1,0,1,-1,-1)),(10,(-1,1,0,1,0,0)),(2,(-1,1,1,0,0,1)),(6,(-1,1,1,1,0,0))]
def typedRow130 : LPoly := [(-3,(0,-1,-1,-1,0,0)),(3,(0,-1,-1,-1,0,1)),(-1,(0,-1,-1,0,0,-1)),(20,(0,-1,-1,0,0,0)),(3,(0,-1,-1,1,0,-1)),(-5,(0,-1,0,-1,0,0)),(9,(0,-1,0,-1,0,1)),(20,(0,-1,0,-1,1,1)),(-3,(0,-1,0,0,0,-1)),(38,(0,-1,0,0,0,0)),(38,(0,-1,0,0,1,0)),(-3,(0,-1,0,0,1,1)),(9,(0,-1,0,1,0,-1)),(6,(0,-1,0,1,1,0)),(10,(0,-1,1,-1,1,1)),(20,(0,-1,1,0,1,0)),(-1,(0,-1,1,0,1,1)),(2,(0,-1,1,1,1,0)),(-4,(0,0,-1,-1,-1,0)),(3,(0,0,-1,-1,0,0))]
def typedRow131 : LPoly := [(4,(0,0,-1,-1,0,1)),(3,(0,0,-1,0,-1,-1)),(-5,(0,0,-1,0,-1,0)),(1,(0,0,-1,0,0,-1)),(50,(0,0,-1,0,0,0)),(1,(0,0,-1,0,0,1)),(-3,(0,0,-1,1,-1,-1)),(4,(0,0,-1,1,0,-1)),(3,(0,0,-1,1,0,0)),(4,(0,0,0,-1,-1,0)),(20,(0,0,0,-1,0,0)),(50,(0,0,0,-1,0,1)),(6,(0,0,0,-1,1,1)),(-4,(0,0,0,0,-1,-1)),(10,(0,0,0,0,-1,0)),(10,(0,0,0,0,0,-1)),(306,(0,0,0,0,0,0)),(10,(0,0,0,0,0,1)),(10,(0,0,0,0,1,0)),(-4,(0,0,0,0,1,1))]
def typedRow132 : LPoly := [(6,(0,0,0,1,-1,-1)),(50,(0,0,0,1,0,-1)),(20,(0,0,0,1,0,0)),(4,(0,0,0,1,1,0)),(3,(0,0,1,-1,0,0)),(4,(0,0,1,-1,0,1)),(-3,(0,0,1,-1,1,1)),(1,(0,0,1,0,0,-1)),(50,(0,0,1,0,0,0)),(1,(0,0,1,0,0,1)),(-5,(0,0,1,0,1,0)),(3,(0,0,1,0,1,1)),(4,(0,0,1,1,0,-1)),(3,(0,0,1,1,0,0)),(-4,(0,0,1,1,1,0)),(2,(0,1,-1,-1,-1,0)),(-1,(0,1,-1,0,-1,-1)),(20,(0,1,-1,0,-1,0)),(10,(0,1,-1,1,-1,-1)),(6,(0,1,0,-1,-1,0))]
def typedRow133 : LPoly := [(9,(0,1,0,-1,0,1)),(-3,(0,1,0,0,-1,-1)),(38,(0,1,0,0,-1,0)),(38,(0,1,0,0,0,0)),(-3,(0,1,0,0,0,1)),(20,(0,1,0,1,-1,-1)),(9,(0,1,0,1,0,-1)),(-5,(0,1,0,1,0,0)),(3,(0,1,1,-1,0,1)),(20,(0,1,1,0,0,0)),(-1,(0,1,1,0,0,1)),(3,(0,1,1,1,0,-1)),(-3,(0,1,1,1,0,0)),(6,(1,-1,-1,-1,0,0)),(2,(1,-1,-1,0,0,-1)),(10,(1,-1,0,-1,0,0)),(3,(1,-1,0,-1,1,1)),(6,(1,-1,0,0,0,-1)),(9,(1,-1,0,0,1,0)),(1,(1,-1,1,-1,1,1))]
def typedRow134 : LPoly := [(3,(1,-1,1,0,1,0)),(4,(1,0,-1,-1,-1,0)),(9,(1,0,-1,-1,0,0)),(-4,(1,0,-1,0,-1,-1)),(3,(1,0,-1,0,0,-1)),(4,(1,0,-1,0,0,0)),(38,(1,0,0,-1,0,0)),(4,(1,0,0,-1,0,1)),(2,(1,0,0,-1,1,1)),(4,(1,0,0,0,-1,-1)),(20,(1,0,0,0,0,-1)),(50,(1,0,0,0,0,0)),(6,(1,0,0,0,1,0)),(4,(1,0,0,1,0,-1)),(9,(1,0,1,-1,0,0)),(-1,(1,0,1,-1,1,1)),(3,(1,0,1,0,0,-1)),(4,(1,0,1,0,0,0)),(-3,(1,0,1,0,1,0)),(6,(1,1,-1,-1,-1,0))]
def typedRow135 : LPoly := [(-3,(1,1,-1,0,-1,-1)),(3,(1,1,-1,0,-1,0)),(1,(1,1,-1,1,-1,-1)),(10,(1,1,0,-1,-1,0)),(3,(1,1,0,-1,0,1)),(-5,(1,1,0,0,-1,-1)),(9,(1,1,0,0,-1,0)),(20,(1,1,0,0,0,0)),(3,(1,1,0,1,-1,-1)),(3,(1,1,0,1,0,-1)),(1,(1,1,1,-1,0,1)),(10,(1,1,1,0,0,0)),(1,(1,1,1,1,0,-1))]
def SixGap23Row10 : LPoly := (((typedRow128++typedRow129)++(typedRow130++typedRow131))++((typedRow132++typedRow133)++(typedRow134++typedRow135)))
def typedRow136 : CompList := [(6,(0,0,0,1,0,-1),(1,1,0,-1,-1,0)),(4,(0,1,0,0,-1,0),(1,0,0,0,0,-1)),(6,(1,0,0,0,0,-1),(0,1,-1,0,-1,0)),(10,(0,0,-1,0,0,0),(0,0,0,0,-1,0)),(6,(0,1,0,1,-1,-1),(0,-1,-1,0,0,0)),(6,(0,1,0,1,-1,-1),(1,-1,-1,-1,0,0)),(2,(1,0,-1,-1,0,0),(0,0,0,1,-1,-1)),(2,(1,0,0,-1,0,0),(-1,1,0,1,-1,-1)),(4,(1,1,0,-1,-1,0),(-1,0,0,1,0,-1)),(2,(0,1,-1,0,-1,0),(0,0,0,0,0,-1)),(10,(1,-1,0,-1,0,0),(-1,0,0,0,0,0)),(6,(0,-1,0,1,0,-1),(0,0,0,-1,0,0)),(6,(1,0,0,0,0,-1),(-1,0,0,0,-1,0)),(2,(0,-1,0,1,0,-1),(0,1,0,-1,-1,0))]
def typedRow137 : CompList := [(6,(0,-1,-1,0,0,0),(-1,1,0,0,-1,0)),(2,(0,1,0,1,-1,-1),(-1,-1,-1,0,0,0)),(6,(1,0,-1,-1,0,0),(-1,-1,0,0,0,0)),(2,(1,-1,0,0,0,-1),(-1,0,-1,0,0,0)),(6,(1,1,-1,-1,-1,0),(-1,-1,0,0,0,0)),(2,(0,-1,-1,0,0,0),(0,1,0,-1,-1,0))]
def typedRow138 : Residual := [(88,(0,0,0,1,0,-1)),(68,(0,1,0,0,-1,0)),(12,(0,1,0,1,-1,-1)),(72,(1,0,0,-1,0,0)),(8,(1,0,0,0,0,-1)),(6,(-1,0,-1,0,0,1)),(18,(-1,0,-1,1,0,0)),(8,(0,0,-1,-1,0,1)),(80,(0,0,-1,0,0,0)),(8,(0,0,-1,1,0,-1)),(24,(0,1,-1,0,-1,0)),(20,(0,1,-1,1,-1,-1)),(2,(1,0,-1,-1,0,0)),(6,(1,0,-1,0,0,-1)),(18,(0,-1,0,-1,0,1)),(76,(0,-1,0,0,0,0)),(2,(0,-1,0,1,0,-1)),(8,(0,0,0,1,-1,-1)),(8,(1,-1,0,0,0,-1)),(8,(1,0,0,0,-1,-1))]
def typedRow139 : Residual := [(6,(0,-1,-1,-1,0,1)),(12,(0,-1,-1,0,0,0)),(6,(0,-1,-1,1,0,-1)),(4,(1,-1,-1,0,0,-1)),(8,(1,0,-1,-1,-1,0)),(2,(-1,-1,1,-1,1,1)),(6,(-1,-1,1,0,1,0)),(8,(-1,0,1,0,0,0)),(6,(0,0,1,-1,0,0)),(2,(0,0,1,0,0,-1)),(6,(-1,-1,0,-1,1,1)),(18,(-1,-1,0,0,1,0)),(8,(-1,0,0,-1,0,1)),(80,(-1,0,0,0,0,0)),(6,(-1,1,0,0,-1,0)),(2,(-1,1,0,1,-1,-1)),(28,(0,0,0,-1,0,0)),(16,(0,0,0,0,0,-1)),(4,(0,1,0,-1,-1,0)),(4,(-1,0,-1,0,0,0))]
def typedRow140 : Residual := [(6,(-1,1,-1,0,-1,0)),(2,(-1,1,-1,1,-1,-1)),(6,(0,0,-1,-1,0,0)),(2,(0,0,-1,0,0,-1)),(4,(0,1,-1,-1,-1,0)),(6,(-1,-1,0,-1,0,1)),(16,(-1,-1,0,0,0,0)),(6,(-1,-1,0,1,0,-1)),(4,(-1,0,0,1,-1,-1)),(8,(0,0,0,-1,-1,0)),(2,(-1,-1,-1,-1,0,1)),(16,(-1,-1,-1,0,0,0)),(2,(-1,-1,-1,1,0,-1)),(6,(0,0,-1,0,-1,-1))]
def SixGap23CertRow10 : CertRow := ((typedRow136++typedRow137),(typedRow138++(typedRow139++typedRow140)))
def SixPartition23R10PLLLRaw : LPoly := [(1,(-1,-1,-1,-1,0,1)),(10,(-1,-1,-1,0,0,0)),(1,(-1,-1,-1,1,0,-1)),(3,(-1,-1,0,-1,0,1)),(3,(-1,-1,0,-1,1,1)),(20,(-1,-1,0,0,0,0)),(9,(-1,-1,0,0,1,0)),(-5,(-1,-1,0,0,1,1)),(3,(-1,-1,0,1,0,-1)),(10,(-1,-1,0,1,1,0)),(1,(-1,-1,1,-1,1,1)),(3,(-1,-1,1,0,1,0)),(-3,(-1,-1,1,0,1,1)),(6,(-1,-1,1,1,1,0)),(-3,(-1,0,-1,0,-1,0)),(4,(-1,0,-1,0,0,0)),(3,(-1,0,-1,0,0,1)),(-1,(-1,0,-1,1,-1,-1)),(9,(-1,0,-1,1,0,0))]
def SixPartition23R10PLLLVal : LPoly := [(9,(1,0,1,-1,0,0)),(-1,(1,0,1,-1,1,1)),(3,(1,0,1,0,0,-1)),(4,(1,0,1,0,0,0)),(-3,(1,0,1,0,1,0)),(6,(1,1,-1,-1,-1,0)),(-3,(1,1,-1,0,-1,-1)),(3,(1,1,-1,0,-1,0)),(1,(1,1,-1,1,-1,-1)),(10,(1,1,0,-1,-1,0)),(3,(1,1,0,-1,0,1)),(-5,(1,1,0,0,-1,-1)),(9,(1,1,0,0,-1,0)),(20,(1,1,0,0,0,0)),(3,(1,1,0,1,-1,-1)),(3,(1,1,0,1,0,-1)),(1,(1,1,1,-1,0,1)),(10,(1,1,1,0,0,0)),(1,(1,1,1,1,0,-1))]

def SixPartition23R10PLLRRaw : LPoly := [(4,(-1,0,0,-1,0,1)),(6,(-1,0,0,0,-1,0)),(50,(-1,0,0,0,0,0)),(20,(-1,0,0,0,0,1)),(4,(-1,0,0,0,1,1)),(2,(-1,0,0,1,-1,-1)),(4,(-1,0,0,1,0,-1)),(38,(-1,0,0,1,0,0)),(4,(-1,0,1,0,0,0)),(3,(-1,0,1,0,0,1)),(-4,(-1,0,1,0,1,1)),(9,(-1,0,1,1,0,0)),(4,(-1,0,1,1,1,0)),(3,(-1,1,-1,0,-1,0)),(1,(-1,1,-1,1,-1,-1)),(9,(-1,1,0,0,-1,0)),(6,(-1,1,0,0,0,1)),(3,(-1,1,0,1,-1,-1)),(10,(-1,1,0,1,0,0))]
def SixPartition23R10PLLRVal : LPoly := [(10,(1,-1,0,-1,0,0)),(3,(1,-1,0,-1,1,1)),(6,(1,-1,0,0,0,-1)),(9,(1,-1,0,0,1,0)),(1,(1,-1,1,-1,1,1)),(3,(1,-1,1,0,1,0)),(4,(1,0,-1,-1,-1,0)),(9,(1,0,-1,-1,0,0)),(-4,(1,0,-1,0,-1,-1)),(3,(1,0,-1,0,0,-1)),(4,(1,0,-1,0,0,0)),(38,(1,0,0,-1,0,0)),(4,(1,0,0,-1,0,1)),(2,(1,0,0,-1,1,1)),(4,(1,0,0,0,-1,-1)),(20,(1,0,0,0,0,-1)),(50,(1,0,0,0,0,0)),(6,(1,0,0,0,1,0)),(4,(1,0,0,1,0,-1))]

def SixPartition23R10PLLRaw : LPoly := SixPartition23R10PLLLRaw++SixPartition23R10PLLRRaw
def typedRow141 : LPoly := [(10,(1,-1,0,-1,0,0)),(3,(1,-1,0,-1,1,1)),(6,(1,-1,0,0,0,-1)),(9,(1,-1,0,0,1,0)),(1,(1,-1,1,-1,1,1)),(3,(1,-1,1,0,1,0)),(4,(1,0,-1,-1,-1,0)),(9,(1,0,-1,-1,0,0)),(-4,(1,0,-1,0,-1,-1)),(3,(1,0,-1,0,0,-1)),(4,(1,0,-1,0,0,0)),(38,(1,0,0,-1,0,0)),(4,(1,0,0,-1,0,1)),(2,(1,0,0,-1,1,1)),(4,(1,0,0,0,-1,-1)),(20,(1,0,0,0,0,-1)),(50,(1,0,0,0,0,0)),(6,(1,0,0,0,1,0)),(4,(1,0,0,1,0,-1)),(9,(1,0,1,-1,0,0))]
def typedRow142 : LPoly := [(-1,(1,0,1,-1,1,1)),(3,(1,0,1,0,0,-1)),(4,(1,0,1,0,0,0)),(-3,(1,0,1,0,1,0)),(6,(1,1,-1,-1,-1,0)),(-3,(1,1,-1,0,-1,-1)),(3,(1,1,-1,0,-1,0)),(1,(1,1,-1,1,-1,-1)),(10,(1,1,0,-1,-1,0)),(3,(1,1,0,-1,0,1)),(-5,(1,1,0,0,-1,-1)),(9,(1,1,0,0,-1,0)),(20,(1,1,0,0,0,0)),(3,(1,1,0,1,-1,-1)),(3,(1,1,0,1,0,-1)),(1,(1,1,1,-1,0,1)),(10,(1,1,1,0,0,0)),(1,(1,1,1,1,0,-1))]
def SixPartition23R10PLLVal : LPoly := (typedRow141++typedRow142)

def SixPartition23R10PLRLRaw : LPoly := [(2,(-1,1,1,0,0,1)),(6,(-1,1,1,1,0,0)),(-3,(0,-1,-1,-1,0,0)),(3,(0,-1,-1,-1,0,1)),(-1,(0,-1,-1,0,0,-1)),(20,(0,-1,-1,0,0,0)),(3,(0,-1,-1,1,0,-1)),(-5,(0,-1,0,-1,0,0)),(9,(0,-1,0,-1,0,1)),(20,(0,-1,0,-1,1,1)),(-3,(0,-1,0,0,0,-1)),(38,(0,-1,0,0,0,0)),(38,(0,-1,0,0,1,0)),(-3,(0,-1,0,0,1,1)),(9,(0,-1,0,1,0,-1)),(6,(0,-1,0,1,1,0)),(10,(0,-1,1,-1,1,1)),(20,(0,-1,1,0,1,0)),(-1,(0,-1,1,0,1,1))]
def SixPartition23R10PLRLVal : LPoly := [(-1,(0,1,-1,0,-1,-1)),(20,(0,1,-1,0,-1,0)),(10,(0,1,-1,1,-1,-1)),(6,(0,1,0,-1,-1,0)),(9,(0,1,0,-1,0,1)),(-3,(0,1,0,0,-1,-1)),(38,(0,1,0,0,-1,0)),(38,(0,1,0,0,0,0)),(-3,(0,1,0,0,0,1)),(20,(0,1,0,1,-1,-1)),(9,(0,1,0,1,0,-1)),(-5,(0,1,0,1,0,0)),(3,(0,1,1,-1,0,1)),(20,(0,1,1,0,0,0)),(-1,(0,1,1,0,0,1)),(3,(0,1,1,1,0,-1)),(-3,(0,1,1,1,0,0)),(6,(1,-1,-1,-1,0,0)),(2,(1,-1,-1,0,0,-1))]

def SixPartition23R10PLRRRaw : LPoly := [(2,(0,-1,1,1,1,0)),(-4,(0,0,-1,-1,-1,0)),(3,(0,0,-1,-1,0,0)),(4,(0,0,-1,-1,0,1)),(3,(0,0,-1,0,-1,-1)),(-5,(0,0,-1,0,-1,0)),(1,(0,0,-1,0,0,-1)),(50,(0,0,-1,0,0,0)),(1,(0,0,-1,0,0,1)),(-3,(0,0,-1,1,-1,-1)),(4,(0,0,-1,1,0,-1)),(3,(0,0,-1,1,0,0)),(4,(0,0,0,-1,-1,0)),(20,(0,0,0,-1,0,0)),(50,(0,0,0,-1,0,1)),(6,(0,0,0,-1,1,1)),(-4,(0,0,0,0,-1,-1)),(10,(0,0,0,0,-1,0)),(10,(0,0,0,0,0,-1))]
def SixPartition23R10PLRRVal : LPoly := [(10,(0,0,0,0,0,1)),(10,(0,0,0,0,1,0)),(-4,(0,0,0,0,1,1)),(6,(0,0,0,1,-1,-1)),(50,(0,0,0,1,0,-1)),(20,(0,0,0,1,0,0)),(4,(0,0,0,1,1,0)),(3,(0,0,1,-1,0,0)),(4,(0,0,1,-1,0,1)),(-3,(0,0,1,-1,1,1)),(1,(0,0,1,0,0,-1)),(50,(0,0,1,0,0,0)),(1,(0,0,1,0,0,1)),(-5,(0,0,1,0,1,0)),(3,(0,0,1,0,1,1)),(4,(0,0,1,1,0,-1)),(3,(0,0,1,1,0,0)),(-4,(0,0,1,1,1,0)),(2,(0,1,-1,-1,-1,0))]

def SixPartition23R10PLRRaw : LPoly := SixPartition23R10PLRLRaw++SixPartition23R10PLRRRaw
def typedRow143 : LPoly := [(10,(0,0,0,0,0,1)),(10,(0,0,0,0,1,0)),(-4,(0,0,0,0,1,1)),(6,(0,0,0,1,-1,-1)),(50,(0,0,0,1,0,-1)),(20,(0,0,0,1,0,0)),(4,(0,0,0,1,1,0)),(3,(0,0,1,-1,0,0)),(4,(0,0,1,-1,0,1)),(-3,(0,0,1,-1,1,1)),(1,(0,0,1,0,0,-1)),(50,(0,0,1,0,0,0)),(1,(0,0,1,0,0,1)),(-5,(0,0,1,0,1,0)),(3,(0,0,1,0,1,1)),(4,(0,0,1,1,0,-1)),(3,(0,0,1,1,0,0)),(-4,(0,0,1,1,1,0)),(2,(0,1,-1,-1,-1,0)),(-1,(0,1,-1,0,-1,-1))]
def typedRow144 : LPoly := [(20,(0,1,-1,0,-1,0)),(10,(0,1,-1,1,-1,-1)),(6,(0,1,0,-1,-1,0)),(9,(0,1,0,-1,0,1)),(-3,(0,1,0,0,-1,-1)),(38,(0,1,0,0,-1,0)),(38,(0,1,0,0,0,0)),(-3,(0,1,0,0,0,1)),(20,(0,1,0,1,-1,-1)),(9,(0,1,0,1,0,-1)),(-5,(0,1,0,1,0,0)),(3,(0,1,1,-1,0,1)),(20,(0,1,1,0,0,0)),(-1,(0,1,1,0,0,1)),(3,(0,1,1,1,0,-1)),(-3,(0,1,1,1,0,0)),(6,(1,-1,-1,-1,0,0)),(2,(1,-1,-1,0,0,-1))]
def SixPartition23R10PLRVal : LPoly := (typedRow143++typedRow144)

def SixPartition23R10PLRaw : LPoly := SixPartition23R10PLLRaw++SixPartition23R10PLRRaw
def typedRow145 : LPoly := [(10,(0,0,0,0,0,1)),(10,(0,0,0,0,1,0)),(-4,(0,0,0,0,1,1)),(6,(0,0,0,1,-1,-1)),(50,(0,0,0,1,0,-1)),(20,(0,0,0,1,0,0)),(4,(0,0,0,1,1,0)),(3,(0,0,1,-1,0,0)),(4,(0,0,1,-1,0,1)),(-3,(0,0,1,-1,1,1)),(1,(0,0,1,0,0,-1)),(50,(0,0,1,0,0,0)),(1,(0,0,1,0,0,1)),(-5,(0,0,1,0,1,0)),(3,(0,0,1,0,1,1)),(4,(0,0,1,1,0,-1)),(3,(0,0,1,1,0,0)),(-4,(0,0,1,1,1,0)),(2,(0,1,-1,-1,-1,0)),(-1,(0,1,-1,0,-1,-1))]
def typedRow146 : LPoly := [(20,(0,1,-1,0,-1,0)),(10,(0,1,-1,1,-1,-1)),(6,(0,1,0,-1,-1,0)),(9,(0,1,0,-1,0,1)),(-3,(0,1,0,0,-1,-1)),(38,(0,1,0,0,-1,0)),(38,(0,1,0,0,0,0)),(-3,(0,1,0,0,0,1)),(20,(0,1,0,1,-1,-1)),(9,(0,1,0,1,0,-1)),(-5,(0,1,0,1,0,0)),(3,(0,1,1,-1,0,1)),(20,(0,1,1,0,0,0)),(-1,(0,1,1,0,0,1)),(3,(0,1,1,1,0,-1)),(-3,(0,1,1,1,0,0)),(6,(1,-1,-1,-1,0,0)),(2,(1,-1,-1,0,0,-1)),(10,(1,-1,0,-1,0,0)),(3,(1,-1,0,-1,1,1))]
def typedRow147 : LPoly := [(6,(1,-1,0,0,0,-1)),(9,(1,-1,0,0,1,0)),(1,(1,-1,1,-1,1,1)),(3,(1,-1,1,0,1,0)),(4,(1,0,-1,-1,-1,0)),(9,(1,0,-1,-1,0,0)),(-4,(1,0,-1,0,-1,-1)),(3,(1,0,-1,0,0,-1)),(4,(1,0,-1,0,0,0)),(38,(1,0,0,-1,0,0)),(4,(1,0,0,-1,0,1)),(2,(1,0,0,-1,1,1)),(4,(1,0,0,0,-1,-1)),(20,(1,0,0,0,0,-1)),(50,(1,0,0,0,0,0)),(6,(1,0,0,0,1,0)),(4,(1,0,0,1,0,-1)),(9,(1,0,1,-1,0,0)),(-1,(1,0,1,-1,1,1)),(3,(1,0,1,0,0,-1))]
def typedRow148 : LPoly := [(4,(1,0,1,0,0,0)),(-3,(1,0,1,0,1,0)),(6,(1,1,-1,-1,-1,0)),(-3,(1,1,-1,0,-1,-1)),(3,(1,1,-1,0,-1,0)),(1,(1,1,-1,1,-1,-1)),(10,(1,1,0,-1,-1,0)),(3,(1,1,0,-1,0,1)),(-5,(1,1,0,0,-1,-1)),(9,(1,1,0,0,-1,0)),(20,(1,1,0,0,0,0)),(3,(1,1,0,1,-1,-1)),(3,(1,1,0,1,0,-1)),(1,(1,1,1,-1,0,1)),(10,(1,1,1,0,0,0)),(1,(1,1,1,1,0,-1))]
def SixPartition23R10PLVal : LPoly := ((typedRow145++typedRow146)++(typedRow147++typedRow148))

def SixPartition23R10PRLLRaw : LPoly := [(306,(0,0,0,0,0,0)),(10,(0,0,0,0,0,1)),(10,(0,0,0,0,1,0)),(-4,(0,0,0,0,1,1)),(6,(0,0,0,1,-1,-1)),(50,(0,0,0,1,0,-1)),(20,(0,0,0,1,0,0)),(4,(0,0,0,1,1,0)),(3,(0,0,1,-1,0,0)),(4,(0,0,1,-1,0,1)),(-3,(0,0,1,-1,1,1)),(1,(0,0,1,0,0,-1)),(50,(0,0,1,0,0,0)),(1,(0,0,1,0,0,1)),(-5,(0,0,1,0,1,0)),(3,(0,0,1,0,1,1)),(4,(0,0,1,1,0,-1)),(3,(0,0,1,1,0,0)),(-4,(0,0,1,1,1,0))]
def SixPartition23R10PRLLVal : LPoly := [(10,(0,0,0,0,0,1)),(10,(0,0,0,0,1,0)),(-4,(0,0,0,0,1,1)),(6,(0,0,0,1,-1,-1)),(50,(0,0,0,1,0,-1)),(20,(0,0,0,1,0,0)),(4,(0,0,0,1,1,0)),(3,(0,0,1,-1,0,0)),(4,(0,0,1,-1,0,1)),(-3,(0,0,1,-1,1,1)),(1,(0,0,1,0,0,-1)),(50,(0,0,1,0,0,0)),(1,(0,0,1,0,0,1)),(-5,(0,0,1,0,1,0)),(3,(0,0,1,0,1,1)),(4,(0,0,1,1,0,-1)),(3,(0,0,1,1,0,0)),(-4,(0,0,1,1,1,0))]

def SixPartition23R10PRLRRaw : LPoly := [(2,(0,1,-1,-1,-1,0)),(-1,(0,1,-1,0,-1,-1)),(20,(0,1,-1,0,-1,0)),(10,(0,1,-1,1,-1,-1)),(6,(0,1,0,-1,-1,0)),(9,(0,1,0,-1,0,1)),(-3,(0,1,0,0,-1,-1)),(38,(0,1,0,0,-1,0)),(38,(0,1,0,0,0,0)),(-3,(0,1,0,0,0,1)),(20,(0,1,0,1,-1,-1)),(9,(0,1,0,1,0,-1)),(-5,(0,1,0,1,0,0)),(3,(0,1,1,-1,0,1)),(20,(0,1,1,0,0,0)),(-1,(0,1,1,0,0,1)),(3,(0,1,1,1,0,-1)),(-3,(0,1,1,1,0,0)),(6,(1,-1,-1,-1,0,0))]
def SixPartition23R10PRLRVal : LPoly := [(2,(0,1,-1,-1,-1,0)),(-1,(0,1,-1,0,-1,-1)),(20,(0,1,-1,0,-1,0)),(10,(0,1,-1,1,-1,-1)),(6,(0,1,0,-1,-1,0)),(9,(0,1,0,-1,0,1)),(-3,(0,1,0,0,-1,-1)),(38,(0,1,0,0,-1,0)),(38,(0,1,0,0,0,0)),(-3,(0,1,0,0,0,1)),(20,(0,1,0,1,-1,-1)),(9,(0,1,0,1,0,-1)),(-5,(0,1,0,1,0,0)),(3,(0,1,1,-1,0,1)),(20,(0,1,1,0,0,0)),(-1,(0,1,1,0,0,1)),(3,(0,1,1,1,0,-1)),(-3,(0,1,1,1,0,0)),(6,(1,-1,-1,-1,0,0))]

def SixPartition23R10PRLRaw : LPoly := SixPartition23R10PRLLRaw++SixPartition23R10PRLRRaw
def typedRow149 : LPoly := [(10,(0,0,0,0,0,1)),(10,(0,0,0,0,1,0)),(-4,(0,0,0,0,1,1)),(6,(0,0,0,1,-1,-1)),(50,(0,0,0,1,0,-1)),(20,(0,0,0,1,0,0)),(4,(0,0,0,1,1,0)),(3,(0,0,1,-1,0,0)),(4,(0,0,1,-1,0,1)),(-3,(0,0,1,-1,1,1)),(1,(0,0,1,0,0,-1)),(50,(0,0,1,0,0,0)),(1,(0,0,1,0,0,1)),(-5,(0,0,1,0,1,0)),(3,(0,0,1,0,1,1)),(4,(0,0,1,1,0,-1)),(3,(0,0,1,1,0,0)),(-4,(0,0,1,1,1,0)),(2,(0,1,-1,-1,-1,0)),(-1,(0,1,-1,0,-1,-1))]
def typedRow150 : LPoly := [(20,(0,1,-1,0,-1,0)),(10,(0,1,-1,1,-1,-1)),(6,(0,1,0,-1,-1,0)),(9,(0,1,0,-1,0,1)),(-3,(0,1,0,0,-1,-1)),(38,(0,1,0,0,-1,0)),(38,(0,1,0,0,0,0)),(-3,(0,1,0,0,0,1)),(20,(0,1,0,1,-1,-1)),(9,(0,1,0,1,0,-1)),(-5,(0,1,0,1,0,0)),(3,(0,1,1,-1,0,1)),(20,(0,1,1,0,0,0)),(-1,(0,1,1,0,0,1)),(3,(0,1,1,1,0,-1)),(-3,(0,1,1,1,0,0)),(6,(1,-1,-1,-1,0,0))]
def SixPartition23R10PRLVal : LPoly := (typedRow149++typedRow150)

def SixPartition23R10PRRLRaw : LPoly := [(2,(1,-1,-1,0,0,-1)),(10,(1,-1,0,-1,0,0)),(3,(1,-1,0,-1,1,1)),(6,(1,-1,0,0,0,-1)),(9,(1,-1,0,0,1,0)),(1,(1,-1,1,-1,1,1)),(3,(1,-1,1,0,1,0)),(4,(1,0,-1,-1,-1,0)),(9,(1,0,-1,-1,0,0)),(-4,(1,0,-1,0,-1,-1)),(3,(1,0,-1,0,0,-1)),(4,(1,0,-1,0,0,0)),(38,(1,0,0,-1,0,0)),(4,(1,0,0,-1,0,1)),(2,(1,0,0,-1,1,1)),(4,(1,0,0,0,-1,-1)),(20,(1,0,0,0,0,-1)),(50,(1,0,0,0,0,0)),(6,(1,0,0,0,1,0))]
def SixPartition23R10PRRLVal : LPoly := [(2,(1,-1,-1,0,0,-1)),(10,(1,-1,0,-1,0,0)),(3,(1,-1,0,-1,1,1)),(6,(1,-1,0,0,0,-1)),(9,(1,-1,0,0,1,0)),(1,(1,-1,1,-1,1,1)),(3,(1,-1,1,0,1,0)),(4,(1,0,-1,-1,-1,0)),(9,(1,0,-1,-1,0,0)),(-4,(1,0,-1,0,-1,-1)),(3,(1,0,-1,0,0,-1)),(4,(1,0,-1,0,0,0)),(38,(1,0,0,-1,0,0)),(4,(1,0,0,-1,0,1)),(2,(1,0,0,-1,1,1)),(4,(1,0,0,0,-1,-1)),(20,(1,0,0,0,0,-1)),(50,(1,0,0,0,0,0)),(6,(1,0,0,0,1,0))]

def SixPartition23R10PRRRRaw : LPoly := [(4,(1,0,0,1,0,-1)),(9,(1,0,1,-1,0,0)),(-1,(1,0,1,-1,1,1)),(3,(1,0,1,0,0,-1)),(4,(1,0,1,0,0,0)),(-3,(1,0,1,0,1,0)),(6,(1,1,-1,-1,-1,0)),(-3,(1,1,-1,0,-1,-1)),(3,(1,1,-1,0,-1,0)),(1,(1,1,-1,1,-1,-1)),(10,(1,1,0,-1,-1,0)),(3,(1,1,0,-1,0,1)),(-5,(1,1,0,0,-1,-1)),(9,(1,1,0,0,-1,0)),(20,(1,1,0,0,0,0)),(3,(1,1,0,1,-1,-1)),(3,(1,1,0,1,0,-1)),(1,(1,1,1,-1,0,1)),(10,(1,1,1,0,0,0)),(1,(1,1,1,1,0,-1))]
def SixPartition23R10PRRRVal : LPoly := [(4,(1,0,0,1,0,-1)),(9,(1,0,1,-1,0,0)),(-1,(1,0,1,-1,1,1)),(3,(1,0,1,0,0,-1)),(4,(1,0,1,0,0,0)),(-3,(1,0,1,0,1,0)),(6,(1,1,-1,-1,-1,0)),(-3,(1,1,-1,0,-1,-1)),(3,(1,1,-1,0,-1,0)),(1,(1,1,-1,1,-1,-1)),(10,(1,1,0,-1,-1,0)),(3,(1,1,0,-1,0,1)),(-5,(1,1,0,0,-1,-1)),(9,(1,1,0,0,-1,0)),(20,(1,1,0,0,0,0)),(3,(1,1,0,1,-1,-1)),(3,(1,1,0,1,0,-1)),(1,(1,1,1,-1,0,1)),(10,(1,1,1,0,0,0)),(1,(1,1,1,1,0,-1))]

def SixPartition23R10PRRRaw : LPoly := SixPartition23R10PRRLRaw++SixPartition23R10PRRRRaw
def typedRow151 : LPoly := [(2,(1,-1,-1,0,0,-1)),(10,(1,-1,0,-1,0,0)),(3,(1,-1,0,-1,1,1)),(6,(1,-1,0,0,0,-1)),(9,(1,-1,0,0,1,0)),(1,(1,-1,1,-1,1,1)),(3,(1,-1,1,0,1,0)),(4,(1,0,-1,-1,-1,0)),(9,(1,0,-1,-1,0,0)),(-4,(1,0,-1,0,-1,-1)),(3,(1,0,-1,0,0,-1)),(4,(1,0,-1,0,0,0)),(38,(1,0,0,-1,0,0)),(4,(1,0,0,-1,0,1)),(2,(1,0,0,-1,1,1)),(4,(1,0,0,0,-1,-1)),(20,(1,0,0,0,0,-1)),(50,(1,0,0,0,0,0)),(6,(1,0,0,0,1,0)),(4,(1,0,0,1,0,-1))]
def typedRow152 : LPoly := [(9,(1,0,1,-1,0,0)),(-1,(1,0,1,-1,1,1)),(3,(1,0,1,0,0,-1)),(4,(1,0,1,0,0,0)),(-3,(1,0,1,0,1,0)),(6,(1,1,-1,-1,-1,0)),(-3,(1,1,-1,0,-1,-1)),(3,(1,1,-1,0,-1,0)),(1,(1,1,-1,1,-1,-1)),(10,(1,1,0,-1,-1,0)),(3,(1,1,0,-1,0,1)),(-5,(1,1,0,0,-1,-1)),(9,(1,1,0,0,-1,0)),(20,(1,1,0,0,0,0)),(3,(1,1,0,1,-1,-1)),(3,(1,1,0,1,0,-1)),(1,(1,1,1,-1,0,1)),(10,(1,1,1,0,0,0)),(1,(1,1,1,1,0,-1))]
def SixPartition23R10PRRVal : LPoly := (typedRow151++typedRow152)

def SixPartition23R10PRRaw : LPoly := SixPartition23R10PRLRaw++SixPartition23R10PRRRaw
def typedRow153 : LPoly := [(10,(0,0,0,0,0,1)),(10,(0,0,0,0,1,0)),(-4,(0,0,0,0,1,1)),(6,(0,0,0,1,-1,-1)),(50,(0,0,0,1,0,-1)),(20,(0,0,0,1,0,0)),(4,(0,0,0,1,1,0)),(3,(0,0,1,-1,0,0)),(4,(0,0,1,-1,0,1)),(-3,(0,0,1,-1,1,1)),(1,(0,0,1,0,0,-1)),(50,(0,0,1,0,0,0)),(1,(0,0,1,0,0,1)),(-5,(0,0,1,0,1,0)),(3,(0,0,1,0,1,1)),(4,(0,0,1,1,0,-1)),(3,(0,0,1,1,0,0)),(-4,(0,0,1,1,1,0)),(2,(0,1,-1,-1,-1,0)),(-1,(0,1,-1,0,-1,-1))]
def typedRow154 : LPoly := [(20,(0,1,-1,0,-1,0)),(10,(0,1,-1,1,-1,-1)),(6,(0,1,0,-1,-1,0)),(9,(0,1,0,-1,0,1)),(-3,(0,1,0,0,-1,-1)),(38,(0,1,0,0,-1,0)),(38,(0,1,0,0,0,0)),(-3,(0,1,0,0,0,1)),(20,(0,1,0,1,-1,-1)),(9,(0,1,0,1,0,-1)),(-5,(0,1,0,1,0,0)),(3,(0,1,1,-1,0,1)),(20,(0,1,1,0,0,0)),(-1,(0,1,1,0,0,1)),(3,(0,1,1,1,0,-1)),(-3,(0,1,1,1,0,0)),(6,(1,-1,-1,-1,0,0)),(2,(1,-1,-1,0,0,-1)),(10,(1,-1,0,-1,0,0)),(3,(1,-1,0,-1,1,1))]
def typedRow155 : LPoly := [(6,(1,-1,0,0,0,-1)),(9,(1,-1,0,0,1,0)),(1,(1,-1,1,-1,1,1)),(3,(1,-1,1,0,1,0)),(4,(1,0,-1,-1,-1,0)),(9,(1,0,-1,-1,0,0)),(-4,(1,0,-1,0,-1,-1)),(3,(1,0,-1,0,0,-1)),(4,(1,0,-1,0,0,0)),(38,(1,0,0,-1,0,0)),(4,(1,0,0,-1,0,1)),(2,(1,0,0,-1,1,1)),(4,(1,0,0,0,-1,-1)),(20,(1,0,0,0,0,-1)),(50,(1,0,0,0,0,0)),(6,(1,0,0,0,1,0)),(4,(1,0,0,1,0,-1)),(9,(1,0,1,-1,0,0)),(-1,(1,0,1,-1,1,1)),(3,(1,0,1,0,0,-1))]
def typedRow156 : LPoly := [(4,(1,0,1,0,0,0)),(-3,(1,0,1,0,1,0)),(6,(1,1,-1,-1,-1,0)),(-3,(1,1,-1,0,-1,-1)),(3,(1,1,-1,0,-1,0)),(1,(1,1,-1,1,-1,-1)),(10,(1,1,0,-1,-1,0)),(3,(1,1,0,-1,0,1)),(-5,(1,1,0,0,-1,-1)),(9,(1,1,0,0,-1,0)),(20,(1,1,0,0,0,0)),(3,(1,1,0,1,-1,-1)),(3,(1,1,0,1,0,-1)),(1,(1,1,1,-1,0,1)),(10,(1,1,1,0,0,0)),(1,(1,1,1,1,0,-1))]
def SixPartition23R10PRVal : LPoly := ((typedRow153++typedRow154)++(typedRow155++typedRow156))

def SixPartition23R10PRaw : LPoly := SixPartition23R10PLRaw++SixPartition23R10PRRaw
def typedRow157 : LPoly := [(20,(0,0,0,0,0,1)),(20,(0,0,0,0,1,0)),(-8,(0,0,0,0,1,1)),(12,(0,0,0,1,-1,-1)),(100,(0,0,0,1,0,-1)),(40,(0,0,0,1,0,0)),(8,(0,0,0,1,1,0)),(6,(0,0,1,-1,0,0)),(8,(0,0,1,-1,0,1)),(-6,(0,0,1,-1,1,1)),(2,(0,0,1,0,0,-1)),(100,(0,0,1,0,0,0)),(2,(0,0,1,0,0,1)),(-10,(0,0,1,0,1,0)),(6,(0,0,1,0,1,1)),(8,(0,0,1,1,0,-1)),(6,(0,0,1,1,0,0)),(-8,(0,0,1,1,1,0)),(4,(0,1,-1,-1,-1,0)),(-2,(0,1,-1,0,-1,-1))]
def typedRow158 : LPoly := [(40,(0,1,-1,0,-1,0)),(20,(0,1,-1,1,-1,-1)),(12,(0,1,0,-1,-1,0)),(18,(0,1,0,-1,0,1)),(-6,(0,1,0,0,-1,-1)),(76,(0,1,0,0,-1,0)),(76,(0,1,0,0,0,0)),(-6,(0,1,0,0,0,1)),(40,(0,1,0,1,-1,-1)),(18,(0,1,0,1,0,-1)),(-10,(0,1,0,1,0,0)),(6,(0,1,1,-1,0,1)),(40,(0,1,1,0,0,0)),(-2,(0,1,1,0,0,1)),(6,(0,1,1,1,0,-1)),(-6,(0,1,1,1,0,0)),(12,(1,-1,-1,-1,0,0)),(4,(1,-1,-1,0,0,-1)),(20,(1,-1,0,-1,0,0)),(6,(1,-1,0,-1,1,1))]
def typedRow159 : LPoly := [(12,(1,-1,0,0,0,-1)),(18,(1,-1,0,0,1,0)),(2,(1,-1,1,-1,1,1)),(6,(1,-1,1,0,1,0)),(8,(1,0,-1,-1,-1,0)),(18,(1,0,-1,-1,0,0)),(-8,(1,0,-1,0,-1,-1)),(6,(1,0,-1,0,0,-1)),(8,(1,0,-1,0,0,0)),(76,(1,0,0,-1,0,0)),(8,(1,0,0,-1,0,1)),(4,(1,0,0,-1,1,1)),(8,(1,0,0,0,-1,-1)),(40,(1,0,0,0,0,-1)),(100,(1,0,0,0,0,0)),(12,(1,0,0,0,1,0)),(8,(1,0,0,1,0,-1)),(18,(1,0,1,-1,0,0)),(-2,(1,0,1,-1,1,1)),(6,(1,0,1,0,0,-1))]
def typedRow160 : LPoly := [(8,(1,0,1,0,0,0)),(-6,(1,0,1,0,1,0)),(12,(1,1,-1,-1,-1,0)),(-6,(1,1,-1,0,-1,-1)),(6,(1,1,-1,0,-1,0)),(2,(1,1,-1,1,-1,-1)),(20,(1,1,0,-1,-1,0)),(6,(1,1,0,-1,0,1)),(-10,(1,1,0,0,-1,-1)),(18,(1,1,0,0,-1,0)),(40,(1,1,0,0,0,0)),(6,(1,1,0,1,-1,-1)),(6,(1,1,0,1,0,-1)),(2,(1,1,1,-1,0,1)),(20,(1,1,1,0,0,0)),(2,(1,1,1,1,0,-1))]
def SixPartition23R10PVal : LPoly := ((typedRow157++typedRow158)++(typedRow159++typedRow160))

def typedRow161 : LPoly := [(12,(0,0,0,1,0,-1)),(12,(1,1,0,-1,-1,0)),(-6,(1,1,0,0,-1,-1)),(8,(0,1,0,0,-1,0)),(8,(1,0,0,0,0,-1)),(-4,(1,1,0,0,-1,-1)),(12,(1,0,0,0,0,-1)),(12,(0,1,-1,0,-1,0)),(-6,(1,1,-1,0,-1,-1)),(20,(0,0,-1,0,0,0)),(20,(0,0,0,0,-1,0)),(-10,(0,0,-1,0,-1,0)),(12,(0,1,0,1,-1,-1)),(12,(0,-1,-1,0,0,0)),(-6,(0,0,-1,1,-1,-1)),(12,(0,1,0,1,-1,-1)),(12,(1,-1,-1,-1,0,0)),(-6,(1,0,-1,0,-1,-1)),(4,(1,0,-1,-1,0,0)),(4,(0,0,0,1,-1,-1))]
def typedRow162 : LPoly := [(-2,(1,0,-1,0,-1,-1)),(4,(1,0,0,-1,0,0)),(4,(-1,1,0,1,-1,-1)),(-2,(0,1,0,0,-1,-1)),(8,(1,1,0,-1,-1,0)),(8,(-1,0,0,1,0,-1)),(-4,(0,1,0,0,-1,-1)),(4,(0,1,-1,0,-1,0))]
def SixPartition23R10QLLRaw : LPoly := (typedRow161++typedRow162)
def typedRow163 : LPoly := [(20,(0,0,0,0,1,0)),(4,(0,0,0,1,-1,-1)),(12,(0,0,0,1,0,-1)),(-6,(0,0,1,-1,1,1)),(20,(0,0,1,0,0,0)),(-10,(0,0,1,0,1,0)),(16,(0,1,-1,0,-1,0)),(-6,(0,1,0,0,-1,-1)),(8,(0,1,0,0,-1,0)),(24,(0,1,0,1,-1,-1)),(12,(0,1,1,0,0,0)),(12,(1,-1,-1,-1,0,0)),(4,(1,-1,0,-1,1,1)),(4,(1,0,-1,-1,0,0)),(-8,(1,0,-1,0,-1,-1)),(4,(1,0,0,-1,0,0)),(8,(1,0,0,-1,0,1)),(20,(1,0,0,0,0,-1)),(-6,(1,1,-1,0,-1,-1)),(20,(1,1,0,-1,-1,0))]
def typedRow164 : LPoly := [(-10,(1,1,0,0,-1,-1))]
def SixPartition23R10QLLVal : LPoly := (typedRow163++typedRow164)

def typedRow165 : LPoly := [(4,(0,0,0,0,0,-1)),(-2,(0,1,-1,0,-1,-1)),(20,(1,-1,0,-1,0,0)),(20,(-1,0,0,0,0,0)),(-10,(0,-1,0,-1,0,0)),(12,(0,-1,0,1,0,-1)),(12,(0,0,0,-1,0,0)),(-6,(0,-1,0,0,0,-1)),(12,(1,0,0,0,0,-1)),(12,(-1,0,0,0,-1,0)),(-6,(0,0,0,0,-1,-1)),(4,(0,-1,0,1,0,-1)),(4,(0,1,0,-1,-1,0)),(-2,(0,0,0,0,-1,-1)),(12,(0,-1,-1,0,0,0)),(12,(-1,1,0,0,-1,0)),(-6,(-1,0,-1,0,-1,0)),(4,(0,1,0,1,-1,-1)),(4,(-1,-1,-1,0,0,0)),(-2,(-1,0,-1,1,-1,-1))]
def typedRow166 : LPoly := [(12,(1,0,-1,-1,0,0)),(12,(-1,-1,0,0,0,0)),(-6,(0,-1,-1,-1,0,0)),(4,(1,-1,0,0,0,-1)),(4,(-1,0,-1,0,0,0)),(-2,(0,-1,-1,0,0,-1)),(12,(1,1,-1,-1,-1,0)),(12,(-1,-1,0,0,0,0)),(-6,(0,0,-1,-1,-1,0))]
def SixPartition23R10QLRRaw : LPoly := (typedRow165++typedRow166)
def typedRow167 : LPoly := [(4,(0,0,0,0,0,1)),(-8,(0,0,0,0,1,1)),(12,(0,0,0,1,0,0)),(-6,(0,0,1,1,1,0)),(-2,(0,1,-1,0,-1,-1)),(4,(0,1,0,-1,-1,0)),(16,(0,1,0,-1,0,1)),(-6,(0,1,0,0,0,1)),(4,(0,1,0,1,-1,-1)),(-10,(0,1,0,1,0,0)),(12,(0,1,1,0,0,0)),(-2,(0,1,1,0,0,1)),(-6,(0,1,1,1,0,0)),(20,(1,-1,0,-1,0,0)),(4,(1,-1,0,0,0,-1)),(12,(1,-1,0,0,1,0)),(12,(1,0,-1,-1,0,0)),(12,(1,0,0,0,0,-1)),(20,(1,0,0,0,0,0)),(12,(1,0,0,0,1,0))]
def typedRow168 : LPoly := [(-2,(1,0,1,-1,1,1)),(4,(1,0,1,0,0,0)),(-6,(1,0,1,0,1,0)),(12,(1,1,-1,-1,-1,0)),(24,(1,1,0,0,0,0)),(4,(1,1,1,0,0,0))]
def SixPartition23R10QLRVal : LPoly := (typedRow167++typedRow168)

def SixPartition23R10QLRaw : LPoly := SixPartition23R10QLLRaw++SixPartition23R10QLRRaw
def typedRow169 : LPoly := [(4,(0,0,0,0,0,1)),(20,(0,0,0,0,1,0)),(-8,(0,0,0,0,1,1)),(4,(0,0,0,1,-1,-1)),(12,(0,0,0,1,0,-1)),(12,(0,0,0,1,0,0)),(-6,(0,0,1,-1,1,1)),(20,(0,0,1,0,0,0)),(-10,(0,0,1,0,1,0)),(-6,(0,0,1,1,1,0)),(-2,(0,1,-1,0,-1,-1)),(16,(0,1,-1,0,-1,0)),(4,(0,1,0,-1,-1,0)),(16,(0,1,0,-1,0,1)),(-6,(0,1,0,0,-1,-1)),(8,(0,1,0,0,-1,0)),(-6,(0,1,0,0,0,1)),(28,(0,1,0,1,-1,-1)),(-10,(0,1,0,1,0,0)),(24,(0,1,1,0,0,0))]
def typedRow170 : LPoly := [(-2,(0,1,1,0,0,1)),(-6,(0,1,1,1,0,0)),(12,(1,-1,-1,-1,0,0)),(20,(1,-1,0,-1,0,0)),(4,(1,-1,0,-1,1,1)),(4,(1,-1,0,0,0,-1)),(12,(1,-1,0,0,1,0)),(16,(1,0,-1,-1,0,0)),(-8,(1,0,-1,0,-1,-1)),(4,(1,0,0,-1,0,0)),(8,(1,0,0,-1,0,1)),(32,(1,0,0,0,0,-1)),(20,(1,0,0,0,0,0)),(12,(1,0,0,0,1,0)),(-2,(1,0,1,-1,1,1)),(4,(1,0,1,0,0,0)),(-6,(1,0,1,0,1,0)),(12,(1,1,-1,-1,-1,0)),(-6,(1,1,-1,0,-1,-1)),(20,(1,1,0,-1,-1,0))]
def typedRow171 : LPoly := [(-10,(1,1,0,0,-1,-1)),(24,(1,1,0,0,0,0)),(4,(1,1,1,0,0,0))]
def SixPartition23R10QLVal : LPoly := (typedRow169++(typedRow170++typedRow171))

def typedRow172 : LPoly := [(4,(0,-1,-1,0,0,0)),(4,(0,1,0,-1,-1,0)),(-2,(0,0,-1,-1,-1,0)),(88,(0,0,0,1,0,-1)),(68,(0,1,0,0,-1,0)),(12,(0,1,0,1,-1,-1)),(72,(1,0,0,-1,0,0)),(8,(1,0,0,0,0,-1)),(6,(-1,0,-1,0,0,1)),(18,(-1,0,-1,1,0,0)),(8,(0,0,-1,-1,0,1)),(80,(0,0,-1,0,0,0)),(8,(0,0,-1,1,0,-1)),(24,(0,1,-1,0,-1,0)),(20,(0,1,-1,1,-1,-1)),(2,(1,0,-1,-1,0,0)),(6,(1,0,-1,0,0,-1)),(18,(0,-1,0,-1,0,1)),(76,(0,-1,0,0,0,0)),(2,(0,-1,0,1,0,-1))]
def typedRow173 : LPoly := [(8,(0,0,0,1,-1,-1)),(8,(1,-1,0,0,0,-1)),(8,(1,0,0,0,-1,-1)),(6,(0,-1,-1,-1,0,1)),(12,(0,-1,-1,0,0,0)),(6,(0,-1,-1,1,0,-1)),(4,(1,-1,-1,0,0,-1)),(8,(1,0,-1,-1,-1,0))]
def SixPartition23R10QRLRaw : LPoly := (typedRow172++typedRow173)
def typedRow174 : LPoly := [(8,(0,0,0,1,-1,-1)),(88,(0,0,0,1,0,-1)),(8,(0,0,1,-1,0,1)),(80,(0,0,1,0,0,0)),(8,(0,0,1,1,0,-1)),(-2,(0,0,1,1,1,0)),(24,(0,1,-1,0,-1,0)),(20,(0,1,-1,1,-1,-1)),(4,(0,1,0,-1,-1,0)),(2,(0,1,0,-1,0,1)),(68,(0,1,0,0,-1,0)),(76,(0,1,0,0,0,0)),(12,(0,1,0,1,-1,-1)),(18,(0,1,0,1,0,-1)),(6,(0,1,1,-1,0,1)),(16,(0,1,1,0,0,0)),(6,(0,1,1,1,0,-1)),(4,(1,-1,-1,0,0,-1)),(8,(1,-1,0,0,0,-1)),(8,(1,0,-1,-1,-1,0))]
def typedRow175 : LPoly := [(2,(1,0,-1,-1,0,0)),(6,(1,0,-1,0,0,-1)),(72,(1,0,0,-1,0,0)),(8,(1,0,0,0,-1,-1)),(8,(1,0,0,0,0,-1)),(18,(1,0,1,-1,0,0)),(6,(1,0,1,0,0,-1))]
def SixPartition23R10QRLVal : LPoly := (typedRow174++typedRow175)

def typedRow176 : LPoly := [(2,(-1,-1,1,-1,1,1)),(6,(-1,-1,1,0,1,0)),(8,(-1,0,1,0,0,0)),(6,(0,0,1,-1,0,0)),(2,(0,0,1,0,0,-1)),(6,(-1,-1,0,-1,1,1)),(18,(-1,-1,0,0,1,0)),(8,(-1,0,0,-1,0,1)),(80,(-1,0,0,0,0,0)),(6,(-1,1,0,0,-1,0)),(2,(-1,1,0,1,-1,-1)),(28,(0,0,0,-1,0,0)),(16,(0,0,0,0,0,-1)),(4,(0,1,0,-1,-1,0)),(4,(-1,0,-1,0,0,0)),(6,(-1,1,-1,0,-1,0)),(2,(-1,1,-1,1,-1,-1)),(6,(0,0,-1,-1,0,0)),(2,(0,0,-1,0,0,-1)),(4,(0,1,-1,-1,-1,0))]
def typedRow177 : LPoly := [(6,(-1,-1,0,-1,0,1)),(16,(-1,-1,0,0,0,0)),(6,(-1,-1,0,1,0,-1)),(4,(-1,0,0,1,-1,-1)),(8,(0,0,0,-1,-1,0)),(2,(-1,-1,-1,-1,0,1)),(16,(-1,-1,-1,0,0,0)),(2,(-1,-1,-1,1,0,-1)),(6,(0,0,-1,0,-1,-1))]
def SixPartition23R10QRRRaw : LPoly := (typedRow176++typedRow177)
def typedRow178 : LPoly := [(16,(0,0,0,0,0,1)),(28,(0,0,0,1,0,0)),(8,(0,0,0,1,1,0)),(6,(0,0,1,-1,0,0)),(2,(0,0,1,0,0,-1)),(2,(0,0,1,0,0,1)),(6,(0,0,1,0,1,1)),(6,(0,0,1,1,0,0)),(4,(0,1,-1,-1,-1,0)),(4,(0,1,0,-1,-1,0)),(2,(1,-1,0,-1,1,1)),(6,(1,-1,0,0,1,0)),(2,(1,-1,1,-1,1,1)),(6,(1,-1,1,0,1,0)),(8,(1,0,-1,0,0,0)),(4,(1,0,0,-1,1,1)),(80,(1,0,0,0,0,0)),(8,(1,0,0,1,0,-1)),(4,(1,0,1,0,0,0)),(6,(1,1,-1,0,-1,0))]
def typedRow179 : LPoly := [(2,(1,1,-1,1,-1,-1)),(6,(1,1,0,-1,0,1)),(18,(1,1,0,0,-1,0)),(16,(1,1,0,0,0,0)),(6,(1,1,0,1,-1,-1)),(6,(1,1,0,1,0,-1)),(2,(1,1,1,-1,0,1)),(16,(1,1,1,0,0,0)),(2,(1,1,1,1,0,-1))]
def SixPartition23R10QRRVal : LPoly := (typedRow178++typedRow179)

def SixPartition23R10QRRaw : LPoly := SixPartition23R10QRLRaw++SixPartition23R10QRRRaw
def typedRow180 : LPoly := [(16,(0,0,0,0,0,1)),(8,(0,0,0,1,-1,-1)),(88,(0,0,0,1,0,-1)),(28,(0,0,0,1,0,0)),(8,(0,0,0,1,1,0)),(6,(0,0,1,-1,0,0)),(8,(0,0,1,-1,0,1)),(2,(0,0,1,0,0,-1)),(80,(0,0,1,0,0,0)),(2,(0,0,1,0,0,1)),(6,(0,0,1,0,1,1)),(8,(0,0,1,1,0,-1)),(6,(0,0,1,1,0,0)),(-2,(0,0,1,1,1,0)),(4,(0,1,-1,-1,-1,0)),(24,(0,1,-1,0,-1,0)),(20,(0,1,-1,1,-1,-1)),(8,(0,1,0,-1,-1,0)),(2,(0,1,0,-1,0,1)),(68,(0,1,0,0,-1,0))]
def typedRow181 : LPoly := [(76,(0,1,0,0,0,0)),(12,(0,1,0,1,-1,-1)),(18,(0,1,0,1,0,-1)),(6,(0,1,1,-1,0,1)),(16,(0,1,1,0,0,0)),(6,(0,1,1,1,0,-1)),(4,(1,-1,-1,0,0,-1)),(2,(1,-1,0,-1,1,1)),(8,(1,-1,0,0,0,-1)),(6,(1,-1,0,0,1,0)),(2,(1,-1,1,-1,1,1)),(6,(1,-1,1,0,1,0)),(8,(1,0,-1,-1,-1,0)),(2,(1,0,-1,-1,0,0)),(6,(1,0,-1,0,0,-1)),(8,(1,0,-1,0,0,0)),(72,(1,0,0,-1,0,0)),(4,(1,0,0,-1,1,1)),(8,(1,0,0,0,-1,-1)),(8,(1,0,0,0,0,-1))]
def typedRow182 : LPoly := [(80,(1,0,0,0,0,0)),(8,(1,0,0,1,0,-1)),(18,(1,0,1,-1,0,0)),(6,(1,0,1,0,0,-1)),(4,(1,0,1,0,0,0)),(6,(1,1,-1,0,-1,0)),(2,(1,1,-1,1,-1,-1)),(6,(1,1,0,-1,0,1)),(18,(1,1,0,0,-1,0)),(16,(1,1,0,0,0,0)),(6,(1,1,0,1,-1,-1)),(6,(1,1,0,1,0,-1)),(2,(1,1,1,-1,0,1)),(16,(1,1,1,0,0,0)),(2,(1,1,1,1,0,-1))]
def SixPartition23R10QRVal : LPoly := (typedRow180++(typedRow181++typedRow182))

def SixPartition23R10QRaw : LPoly := SixPartition23R10QLRaw++SixPartition23R10QRRaw
def typedRow183 : LPoly := [(20,(0,0,0,0,0,1)),(20,(0,0,0,0,1,0)),(-8,(0,0,0,0,1,1)),(12,(0,0,0,1,-1,-1)),(100,(0,0,0,1,0,-1)),(40,(0,0,0,1,0,0)),(8,(0,0,0,1,1,0)),(6,(0,0,1,-1,0,0)),(8,(0,0,1,-1,0,1)),(-6,(0,0,1,-1,1,1)),(2,(0,0,1,0,0,-1)),(100,(0,0,1,0,0,0)),(2,(0,0,1,0,0,1)),(-10,(0,0,1,0,1,0)),(6,(0,0,1,0,1,1)),(8,(0,0,1,1,0,-1)),(6,(0,0,1,1,0,0)),(-8,(0,0,1,1,1,0)),(4,(0,1,-1,-1,-1,0)),(-2,(0,1,-1,0,-1,-1))]
def typedRow184 : LPoly := [(40,(0,1,-1,0,-1,0)),(20,(0,1,-1,1,-1,-1)),(12,(0,1,0,-1,-1,0)),(18,(0,1,0,-1,0,1)),(-6,(0,1,0,0,-1,-1)),(76,(0,1,0,0,-1,0)),(76,(0,1,0,0,0,0)),(-6,(0,1,0,0,0,1)),(40,(0,1,0,1,-1,-1)),(18,(0,1,0,1,0,-1)),(-10,(0,1,0,1,0,0)),(6,(0,1,1,-1,0,1)),(40,(0,1,1,0,0,0)),(-2,(0,1,1,0,0,1)),(6,(0,1,1,1,0,-1)),(-6,(0,1,1,1,0,0)),(12,(1,-1,-1,-1,0,0)),(4,(1,-1,-1,0,0,-1)),(20,(1,-1,0,-1,0,0)),(6,(1,-1,0,-1,1,1))]
def typedRow185 : LPoly := [(12,(1,-1,0,0,0,-1)),(18,(1,-1,0,0,1,0)),(2,(1,-1,1,-1,1,1)),(6,(1,-1,1,0,1,0)),(8,(1,0,-1,-1,-1,0)),(18,(1,0,-1,-1,0,0)),(-8,(1,0,-1,0,-1,-1)),(6,(1,0,-1,0,0,-1)),(8,(1,0,-1,0,0,0)),(76,(1,0,0,-1,0,0)),(8,(1,0,0,-1,0,1)),(4,(1,0,0,-1,1,1)),(8,(1,0,0,0,-1,-1)),(40,(1,0,0,0,0,-1)),(100,(1,0,0,0,0,0)),(12,(1,0,0,0,1,0)),(8,(1,0,0,1,0,-1)),(18,(1,0,1,-1,0,0)),(-2,(1,0,1,-1,1,1)),(6,(1,0,1,0,0,-1))]
def typedRow186 : LPoly := [(8,(1,0,1,0,0,0)),(-6,(1,0,1,0,1,0)),(12,(1,1,-1,-1,-1,0)),(-6,(1,1,-1,0,-1,-1)),(6,(1,1,-1,0,-1,0)),(2,(1,1,-1,1,-1,-1)),(20,(1,1,0,-1,-1,0)),(6,(1,1,0,-1,0,1)),(-10,(1,1,0,0,-1,-1)),(18,(1,1,0,0,-1,0)),(40,(1,1,0,0,0,0)),(6,(1,1,0,1,-1,-1)),(6,(1,1,0,1,0,-1)),(2,(1,1,1,-1,0,1)),(20,(1,1,1,0,0,0)),(2,(1,1,1,1,0,-1))]
def SixPartition23R10QVal : LPoly := ((typedRow183++typedRow184)++(typedRow185++typedRow186))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition23R10PLLLEq : normGapFuel 150 SixPartition23R10PLLLRaw = SixPartition23R10PLLLVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition23R10PLLREq : normGapFuel 150 SixPartition23R10PLLRRaw = SixPartition23R10PLLRVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition23R10PLLEq : normGapFuel 151 SixPartition23R10PLLRaw = SixPartition23R10PLLVal := by
  change addLP (normGapFuel 150 SixPartition23R10PLLLRaw) (normGapFuel 150 SixPartition23R10PLLRRaw) = SixPartition23R10PLLVal
  rw [SixPartition23R10PLLLEq,SixPartition23R10PLLREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition23R10PLRLEq : normGapFuel 150 SixPartition23R10PLRLRaw = SixPartition23R10PLRLVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition23R10PLRREq : normGapFuel 150 SixPartition23R10PLRRRaw = SixPartition23R10PLRRVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition23R10PLREq : normGapFuel 151 SixPartition23R10PLRRaw = SixPartition23R10PLRVal := by
  change addLP (normGapFuel 150 SixPartition23R10PLRLRaw) (normGapFuel 150 SixPartition23R10PLRRRaw) = SixPartition23R10PLRVal
  rw [SixPartition23R10PLRLEq,SixPartition23R10PLRREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition23R10PLEq : normGapFuel 152 SixPartition23R10PLRaw = SixPartition23R10PLVal := by
  change addLP (normGapFuel 151 SixPartition23R10PLLRaw) (normGapFuel 151 SixPartition23R10PLRRaw) = SixPartition23R10PLVal
  rw [SixPartition23R10PLLEq,SixPartition23R10PLREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition23R10PRLLEq : normGapFuel 150 SixPartition23R10PRLLRaw = SixPartition23R10PRLLVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition23R10PRLREq : normGapFuel 150 SixPartition23R10PRLRRaw = SixPartition23R10PRLRVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition23R10PRLEq : normGapFuel 151 SixPartition23R10PRLRaw = SixPartition23R10PRLVal := by
  change addLP (normGapFuel 150 SixPartition23R10PRLLRaw) (normGapFuel 150 SixPartition23R10PRLRRaw) = SixPartition23R10PRLVal
  rw [SixPartition23R10PRLLEq,SixPartition23R10PRLREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition23R10PRRLEq : normGapFuel 150 SixPartition23R10PRRLRaw = SixPartition23R10PRRLVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition23R10PRRREq : normGapFuel 150 SixPartition23R10PRRRRaw = SixPartition23R10PRRRVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition23R10PRREq : normGapFuel 151 SixPartition23R10PRRRaw = SixPartition23R10PRRVal := by
  change addLP (normGapFuel 150 SixPartition23R10PRRLRaw) (normGapFuel 150 SixPartition23R10PRRRRaw) = SixPartition23R10PRRVal
  rw [SixPartition23R10PRRLEq,SixPartition23R10PRRREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition23R10PREq : normGapFuel 152 SixPartition23R10PRRaw = SixPartition23R10PRVal := by
  change addLP (normGapFuel 151 SixPartition23R10PRLRaw) (normGapFuel 151 SixPartition23R10PRRRaw) = SixPartition23R10PRVal
  rw [SixPartition23R10PRLEq,SixPartition23R10PRREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition23R10PEq : normGapFuel 153 SixPartition23R10PRaw = SixPartition23R10PVal := by
  change addLP (normGapFuel 152 SixPartition23R10PLRaw) (normGapFuel 152 SixPartition23R10PRRaw) = SixPartition23R10PVal
  rw [SixPartition23R10PLEq,SixPartition23R10PREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition23R10QLLEq : normGapFuel 112 SixPartition23R10QLLRaw = SixPartition23R10QLLVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition23R10QLREq : normGapFuel 112 SixPartition23R10QLRRaw = SixPartition23R10QLRVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition23R10QLEq : normGapFuel 113 SixPartition23R10QLRaw = SixPartition23R10QLVal := by
  change addLP (normGapFuel 112 SixPartition23R10QLLRaw) (normGapFuel 112 SixPartition23R10QLRRaw) = SixPartition23R10QLVal
  rw [SixPartition23R10QLLEq,SixPartition23R10QLREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition23R10QRLEq : normGapFuel 112 SixPartition23R10QRLRaw = SixPartition23R10QRLVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition23R10QRREq : normGapFuel 112 SixPartition23R10QRRRaw = SixPartition23R10QRRVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition23R10QREq : normGapFuel 113 SixPartition23R10QRRaw = SixPartition23R10QRVal := by
  change addLP (normGapFuel 112 SixPartition23R10QRLRaw) (normGapFuel 112 SixPartition23R10QRRRaw) = SixPartition23R10QRVal
  rw [SixPartition23R10QRLEq,SixPartition23R10QRREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition23R10QEq : normGapFuel 114 SixPartition23R10QRaw = SixPartition23R10QVal := by
  change addLP (normGapFuel 113 SixPartition23R10QLRaw) (normGapFuel 113 SixPartition23R10QRRaw) = SixPartition23R10QVal
  rw [SixPartition23R10QLEq,SixPartition23R10QREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixGap23CompRow10 : normGapLP SixGap23Row10=normGapLP (compLP SixGap23CertRow10.1 SixGap23CertRow10.2) := by
  change normGapFuel 153 SixPartition23R10PRaw=normGapFuel 114 SixPartition23R10QRaw
  rw [SixPartition23R10PEq,SixPartition23R10QEq]
  rfl

def SixGap23UP : UPoly := [(0, SixGap23Row0),(1, SixGap23Row1),(2, SixGap23Row2),(3, SixGap23Row3),(4, SixGap23Row4),(5, SixGap23Row5),(6, SixGap23Row6),(7, SixGap23Row7),(8, SixGap23Row8),(9, SixGap23Row9),(10, SixGap23Row10)]
def SixGap23Cert : List CertRow := [SixGap23CertRow0, SixGap23CertRow1, SixGap23CertRow2, SixGap23CertRow3, SixGap23CertRow4, SixGap23CertRow5, SixGap23CertRow6, SixGap23CertRow7, SixGap23CertRow8, SixGap23CertRow9, SixGap23CertRow10]
set_option maxRecDepth 8192 in
lemma SixGap23CompEq : normUP SixGap23UP = normCert SixGap23Cert := by
  change [normGapLP SixGap23Row0, normGapLP SixGap23Row1, normGapLP SixGap23Row2, normGapLP SixGap23Row3, normGapLP SixGap23Row4, normGapLP SixGap23Row5, normGapLP SixGap23Row6, normGapLP SixGap23Row7, normGapLP SixGap23Row8, normGapLP SixGap23Row9, normGapLP SixGap23Row10] =
    [normGapLP (compLP SixGap23CertRow0.1 SixGap23CertRow0.2), normGapLP (compLP SixGap23CertRow1.1 SixGap23CertRow1.2), normGapLP (compLP SixGap23CertRow2.1 SixGap23CertRow2.2), normGapLP (compLP SixGap23CertRow3.1 SixGap23CertRow3.2), normGapLP (compLP SixGap23CertRow4.1 SixGap23CertRow4.2), normGapLP (compLP SixGap23CertRow5.1 SixGap23CertRow5.2), normGapLP (compLP SixGap23CertRow6.1 SixGap23CertRow6.2), normGapLP (compLP SixGap23CertRow7.1 SixGap23CertRow7.2), normGapLP (compLP SixGap23CertRow8.1 SixGap23CertRow8.2), normGapLP (compLP SixGap23CertRow9.1 SixGap23CertRow9.2), normGapLP (compLP SixGap23CertRow10.1 SixGap23CertRow10.2)]
  rw [SixGap23CompRow0, SixGap23CompRow1, SixGap23CompRow2, SixGap23CompRow3, SixGap23CompRow4, SixGap23CompRow5, SixGap23CompRow6, SixGap23CompRow7, SixGap23CompRow8, SixGap23CompRow9, SixGap23CompRow10]
end Astra2.BenzenoidSix
end

section

namespace Astra2.BenzenoidSix
local instance BenzenoidSixDet23RootFactoredV1UPDec : DecidableEq UPoly := upDecEq
def SixDet23M (i k : Fin 10) : Entry :=
  match i.val, k.val with
  | 0, 0 => Entry.diag 2
  | 0, 1 => Entry.off (0, 0, 0, 0, 0, 0)
  | 0, 4 => Entry.off (0, 0, 0, 0, 0, 0)
  | 1, 0 => Entry.off (0, 0, 0, 0, 0, 0)
  | 1, 1 => Entry.diag 3
  | 1, 3 => Entry.off (0, 0, 0, 0, 0, 0)
  | 1, 4 => Entry.off (-1, 0, 0, 0, 0, 0)
  | 1, 5 => Entry.off (0, 0, 0, 0, 0, 0)
  | 2, 2 => Entry.diag 2
  | 2, 3 => Entry.off (0, 0, 0, 0, 0, 0)
  | 2, 6 => Entry.off (0, 0, -1, 0, 0, 0)
  | 3, 1 => Entry.off (0, 0, 0, 0, 0, 0)
  | 3, 2 => Entry.off (0, 0, 0, 0, 0, 0)
  | 3, 3 => Entry.diag 3
  | 3, 5 => Entry.off (0, -1, 0, 0, 0, 0)
  | 3, 6 => Entry.off (0, 0, 0, 0, 0, 0)
  | 4, 0 => Entry.off (0, 0, 0, 0, 0, 0)
  | 4, 1 => Entry.off (1, 0, 0, 0, 0, 0)
  | 4, 4 => Entry.diag 3
  | 4, 5 => Entry.off (1, 0, 0, 0, 0, 0)
  | 4, 7 => Entry.off (0, 0, 0, 0, 0, 0)
  | 5, 1 => Entry.off (0, 0, 0, 0, 0, 0)
  | 5, 3 => Entry.off (0, 1, 0, 0, 0, 0)
  | 5, 4 => Entry.off (-1, 0, 0, 0, 0, 0)
  | 5, 5 => Entry.diag 3
  | 5, 6 => Entry.off (0, 1, 0, 0, 0, 0)
  | 5, 7 => Entry.off (0, 0, 0, -1, 0, 0)
  | 5, 8 => Entry.off (0, 0, 0, 0, 0, 0)
  | 6, 2 => Entry.off (0, 0, 1, 0, 0, 0)
  | 6, 3 => Entry.off (0, 0, 0, 0, 0, 0)
  | 6, 5 => Entry.off (0, -1, 0, 0, 0, 0)
  | 6, 6 => Entry.diag 3
  | 6, 8 => Entry.off (0, 0, 0, 0, -1, 0)
  | 7, 4 => Entry.off (0, 0, 0, 0, 0, 0)
  | 7, 5 => Entry.off (0, 0, 0, 1, 0, 0)
  | 7, 7 => Entry.diag 3
  | 7, 8 => Entry.off (0, 0, 0, 1, 0, 0)
  | 7, 9 => Entry.off (0, 0, 0, 0, 0, 0)
  | 8, 5 => Entry.off (0, 0, 0, 0, 0, 0)
  | 8, 6 => Entry.off (0, 0, 0, 0, 1, 0)
  | 8, 7 => Entry.off (0, 0, 0, -1, 0, 0)
  | 8, 8 => Entry.diag 3
  | 8, 9 => Entry.off (0, 0, 0, 0, 0, -1)
  | 9, 7 => Entry.off (0, 0, 0, 0, 0, 0)
  | 9, 8 => Entry.off (0, 0, 0, 0, 0, 1)
  | 9, 9 => Entry.diag 2
  | _, _ => Entry.zero
def SixDet23UP : UPoly := SixGap23UP
def SixDet23S6_3_5_7_9Val : UPoly := [(2,[(-1,(0,0,0,0,0,0))]),(3,[(-4,(0,0,0,0,0,0))]),(4,[(-1,(0,0,0,-1,0,1)),(-3,(0,0,0,0,0,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet23S6_3_5_7_9 : detFuel 4 SixDet23M [3, 5, 7, 9] 6 = SixDet23S6_3_5_7_9Val := by
  all_goals decide +kernel

def SixDet23S6_3_5_8_9Val : UPoly := [(2,[(1,(0,0,0,-1,0,0))]),(3,[(4,(0,0,0,-1,0,0))]),(4,[(3,(0,0,0,-1,0,0)),(1,(0,0,0,0,0,-1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet23S6_3_5_8_9 : detFuel 4 SixDet23M [3, 5, 8, 9] 6 = SixDet23S6_3_5_8_9Val := by
  all_goals decide +kernel

def SixDet23S6_3_7_8_9Val : UPoly := [(1,[(1,(0,0,0,0,0,0))]),(2,[(8,(0,0,0,0,0,0))]),(3,[(18,(0,0,0,0,0,0))]),(4,[(1,(0,0,0,-1,0,1)),(10,(0,0,0,0,0,0)),(1,(0,0,0,1,0,-1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet23S6_3_7_8_9 : detFuel 4 SixDet23M [3, 7, 8, 9] 6 = SixDet23S6_3_7_8_9Val := by
  all_goals decide +kernel

def SixDet23S6_5_6_7_9Val : UPoly := [(1,[(1,(0,0,0,0,0,0))]),(2,[(7,(0,0,0,0,0,0)),(-1,(0,1,0,0,-1,0))]),(3,[(1,(0,0,0,-1,0,1)),(15,(0,0,0,0,0,0)),(-5,(0,1,0,0,-1,0))]),(4,[(3,(0,0,0,-1,0,1)),(9,(0,0,0,0,0,0)),(-5,(0,1,0,0,-1,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet23S6_5_6_7_9 : detFuel 4 SixDet23M [5, 6, 7, 9] 6 = SixDet23S6_5_6_7_9Val := by
  all_goals decide +kernel

def SixDet23S6_5_6_8_9Val : UPoly := [(1,[(-1,(0,0,0,-1,0,0))]),(2,[(-7,(0,0,0,-1,0,0))]),(3,[(-14,(0,0,0,-1,0,0)),(-1,(0,0,0,0,0,-1)),(-1,(0,1,0,-1,-1,0))]),(4,[(-7,(0,0,0,-1,0,0)),(-3,(0,0,0,0,0,-1)),(-2,(0,1,0,-1,-1,0)),(1,(0,1,0,0,-1,-1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet23S6_5_6_8_9 : detFuel 4 SixDet23M [5, 6, 8, 9] 6 = SixDet23S6_5_6_8_9Val := by
  all_goals decide +kernel

def SixDet23S6_5_7_8_9Val : UPoly := [(1,[(1,(0,1,0,0,0,0))]),(2,[(-1,(0,0,0,0,1,0)),(8,(0,1,0,0,0,0))]),(3,[(-4,(0,0,0,0,1,0)),(18,(0,1,0,0,0,0))]),(4,[(-1,(0,0,0,-1,1,1)),(-3,(0,0,0,0,1,0)),(1,(0,1,0,-1,0,1)),(10,(0,1,0,0,0,0)),(1,(0,1,0,1,0,-1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet23S6_5_7_8_9 : detFuel 4 SixDet23M [5, 7, 8, 9] 6 = SixDet23S6_5_7_8_9Val := by
  all_goals decide +kernel

def SixDet23S6_6_7_8_9Val : UPoly := [(0,[(1,(0,0,0,0,0,0))]),(1,[(11,(0,0,0,0,0,0))]),(2,[(41,(0,0,0,0,0,0))]),(3,[(1,(0,0,0,-1,0,1)),(59,(0,0,0,0,0,0)),(1,(0,0,0,1,0,-1))]),(4,[(3,(0,0,0,-1,0,1)),(25,(0,0,0,0,0,0)),(3,(0,0,0,1,0,-1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet23S6_6_7_8_9 : detFuel 4 SixDet23M [6, 7, 8, 9] 6 = SixDet23S6_6_7_8_9Val := by
  all_goals decide +kernel

def SixDet23S5_0_1_5_8_9Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet23S5_0_1_5_8_9 : detFuel 5 SixDet23M [0, 1, 5, 8, 9] 5 = SixDet23S5_0_1_5_8_9Val := by
  all_goals decide +kernel

def SixDet23S5_0_1_7_8_9Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet23S5_0_1_7_8_9 : detFuel 5 SixDet23M [0, 1, 7, 8, 9] 5 = SixDet23S5_0_1_7_8_9Val := by
  all_goals decide +kernel

def SixDet23S5_0_2_5_8_9Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet23S5_0_2_5_8_9 : detFuel 5 SixDet23M [0, 2, 5, 8, 9] 5 = SixDet23S5_0_2_5_8_9Val := by
  all_goals decide +kernel

def SixDet23S5_0_2_7_8_9Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet23S5_0_2_7_8_9 : detFuel 5 SixDet23M [0, 2, 7, 8, 9] 5 = SixDet23S5_0_2_7_8_9Val := by
  all_goals decide +kernel

def SixDet23S5_0_3_4_8_9Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet23S5_0_3_4_8_9 : detFuel 5 SixDet23M [0, 3, 4, 8, 9] 5 = SixDet23S5_0_3_4_8_9Val := by
  all_goals decide +kernel

def SixDet23S5_0_3_5_8_9Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet23S5_0_3_5_8_9 : detFuel 5 SixDet23M [0, 3, 5, 8, 9] 5 = SixDet23S5_0_3_5_8_9Val := by
  all_goals decide +kernel

def SixDet23S5_0_3_6_8_9Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet23S5_0_3_6_8_9 : detFuel 5 SixDet23M [0, 3, 6, 8, 9] 5 = SixDet23S5_0_3_6_8_9Val := by
  all_goals decide +kernel

def SixDet23S5_0_3_7_8_9Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet23S5_0_3_7_8_9 : detFuel 5 SixDet23M [0, 3, 7, 8, 9] 5 = SixDet23S5_0_3_7_8_9Val := by
  all_goals decide +kernel

def SixDet23S5_0_4_5_8_9Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet23S5_0_4_5_8_9 : detFuel 5 SixDet23M [0, 4, 5, 8, 9] 5 = SixDet23S5_0_4_5_8_9Val := by
  all_goals decide +kernel

def SixDet23S5_0_4_6_8_9Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet23S5_0_4_6_8_9 : detFuel 5 SixDet23M [0, 4, 6, 8, 9] 5 = SixDet23S5_0_4_6_8_9Val := by
  all_goals decide +kernel

def SixDet23S5_0_4_7_8_9Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet23S5_0_4_7_8_9 : detFuel 5 SixDet23M [0, 4, 7, 8, 9] 5 = SixDet23S5_0_4_7_8_9Val := by
  all_goals decide +kernel

def SixDet23S5_0_5_6_8_9Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet23S5_0_5_6_8_9 : detFuel 5 SixDet23M [0, 5, 6, 8, 9] 5 = SixDet23S5_0_5_6_8_9Val := by
  all_goals decide +kernel

def SixDet23S5_0_5_7_8_9Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet23S5_0_5_7_8_9 : detFuel 5 SixDet23M [0, 5, 7, 8, 9] 5 = SixDet23S5_0_5_7_8_9Val := by
  all_goals decide +kernel

def SixDet23S5_0_6_7_8_9Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet23S5_0_6_7_8_9 : detFuel 5 SixDet23M [0, 6, 7, 8, 9] 5 = SixDet23S5_0_6_7_8_9Val := by
  all_goals decide +kernel

def SixDet23S5_1_2_4_8_9Val : UPoly := [(3,[(1,(0,0,-1,0,0,0))]),(4,[(5,(0,0,-1,0,0,0))]),(5,[(5,(0,0,-1,0,0,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet23S5_1_2_4_8_9 : detFuel 5 SixDet23M [1, 2, 4, 8, 9] 5 = SixDet23S5_1_2_4_8_9Val := by
  all_goals decide +kernel

def SixDet23S5_1_2_5_8_9Val : UPoly := [(3,[(1,(0,0,-1,-1,0,0))]),(4,[(4,(0,0,-1,-1,0,0))]),(5,[(3,(0,0,-1,-1,0,0)),(1,(0,0,-1,0,0,-1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet23S5_1_2_5_8_9 : detFuel 5 SixDet23M [1, 2, 5, 8, 9] 5 = SixDet23S5_1_2_5_8_9Val := by
  all_goals decide +kernel

def SixDet23S5_1_2_7_8_9Val : UPoly := [(2,[(1,(0,0,-1,0,0,0))]),(3,[(8,(0,0,-1,0,0,0))]),(4,[(18,(0,0,-1,0,0,0))]),(5,[(1,(0,0,-1,-1,0,1)),(10,(0,0,-1,0,0,0)),(1,(0,0,-1,1,0,-1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet23S5_1_2_7_8_9 : detFuel 5 SixDet23M [1, 2, 7, 8, 9] 5 = SixDet23S5_1_2_7_8_9Val := by
  all_goals decide +kernel

def SixDet23S5_1_3_4_8_9Val : UPoly := [(3,[(1,(0,0,0,0,0,0))]),(4,[(5,(0,0,0,0,0,0))]),(5,[(5,(0,0,0,0,0,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet23S5_1_3_4_8_9 : detFuel 5 SixDet23M [1, 3, 4, 8, 9] 5 = SixDet23S5_1_3_4_8_9Val := by
  all_goals decide +kernel

def SixDet23S5_1_3_5_8_9Val : UPoly := [(3,[(1,(0,0,0,-1,0,0))]),(4,[(4,(0,0,0,-1,0,0))]),(5,[(3,(0,0,0,-1,0,0)),(1,(0,0,0,0,0,-1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet23S5_1_3_5_8_9 : detFuel 5 SixDet23M [1, 3, 5, 8, 9] 5 = SixDet23S5_1_3_5_8_9Val := by
  all_goals decide +kernel

def SixDet23S5_1_3_6_8_9Val : UPoly := [(4,[(-1,(0,0,0,-1,-1,0))]),(5,[(-2,(0,0,0,-1,-1,0)),(1,(0,0,0,0,-1,-1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet23S5_1_3_6_8_9 : detFuel 5 SixDet23M [1, 3, 6, 8, 9] 5 = SixDet23S5_1_3_6_8_9Val := by
  all_goals decide +kernel

def SixDet23S5_1_3_7_8_9Val : UPoly := [(2,[(1,(0,0,0,0,0,0))]),(3,[(8,(0,0,0,0,0,0))]),(4,[(18,(0,0,0,0,0,0))]),(5,[(1,(0,0,0,-1,0,1)),(10,(0,0,0,0,0,0)),(1,(0,0,0,1,0,-1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet23S5_1_3_7_8_9 : detFuel 5 SixDet23M [1, 3, 7, 8, 9] 5 = SixDet23S5_1_3_7_8_9Val := by
  all_goals decide +kernel

def SixDet23S5_1_4_5_8_9Val : UPoly := [(3,[(-1,(0,1,0,0,0,0))]),(4,[(1,(0,0,0,0,1,0)),(-5,(0,1,0,0,0,0))]),(5,[(2,(0,0,0,0,1,0)),(-5,(0,1,0,0,0,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet23S5_1_4_5_8_9 : detFuel 5 SixDet23M [1, 4, 5, 8, 9] 5 = SixDet23S5_1_4_5_8_9Val := by
  all_goals decide +kernel

def SixDet23S5_1_4_6_8_9Val : UPoly := [(2,[(-1,(0,0,0,0,0,0))]),(3,[(-8,(0,0,0,0,0,0))]),(4,[(-19,(0,0,0,0,0,0))]),(5,[(-13,(0,0,0,0,0,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet23S5_1_4_6_8_9 : detFuel 5 SixDet23M [1, 4, 6, 8, 9] 5 = SixDet23S5_1_4_6_8_9Val := by
  all_goals decide +kernel

def SixDet23S5_1_4_7_8_9Val : UPoly := [(4,[(1,(0,0,0,1,1,0))]),(5,[(-1,(0,0,0,0,1,1)),(2,(0,0,0,1,1,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet23S5_1_4_7_8_9 : detFuel 5 SixDet23M [1, 4, 7, 8, 9] 5 = SixDet23S5_1_4_7_8_9Val := by
  all_goals decide +kernel

def SixDet23S5_1_5_6_8_9Val : UPoly := [(2,[(-1,(0,0,0,-1,0,0))]),(3,[(-7,(0,0,0,-1,0,0))]),(4,[(-14,(0,0,0,-1,0,0)),(-1,(0,0,0,0,0,-1)),(-1,(0,1,0,-1,-1,0))]),(5,[(-7,(0,0,0,-1,0,0)),(-3,(0,0,0,0,0,-1)),(-2,(0,1,0,-1,-1,0)),(1,(0,1,0,0,-1,-1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet23S5_1_5_6_8_9 : detFuel 5 SixDet23M [1, 5, 6, 8, 9] 5 = SixDet23S5_1_5_6_8_9Val := by
  all_goals decide +kernel

def SixDet23S5_1_5_7_8_9Val : UPoly := [(2,[(1,(0,1,0,0,0,0))]),(3,[(-1,(0,0,0,0,1,0)),(8,(0,1,0,0,0,0))]),(4,[(-4,(0,0,0,0,1,0)),(18,(0,1,0,0,0,0))]),(5,[(-1,(0,0,0,-1,1,1)),(-3,(0,0,0,0,1,0)),(1,(0,1,0,-1,0,1)),(10,(0,1,0,0,0,0)),(1,(0,1,0,1,0,-1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet23S5_1_5_7_8_9 : detFuel 5 SixDet23M [1, 5, 7, 8, 9] 5 = SixDet23S5_1_5_7_8_9Val := by
  all_goals decide +kernel

def SixDet23S5_1_6_7_8_9Val : UPoly := [(1,[(1,(0,0,0,0,0,0))]),(2,[(11,(0,0,0,0,0,0))]),(3,[(41,(0,0,0,0,0,0))]),(4,[(1,(0,0,0,-1,0,1)),(59,(0,0,0,0,0,0)),(1,(0,0,0,1,0,-1))]),(5,[(3,(0,0,0,-1,0,1)),(25,(0,0,0,0,0,0)),(3,(0,0,0,1,0,-1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet23S5_1_6_7_8_9 : detFuel 5 SixDet23M [1, 6, 7, 8, 9] 5 = SixDet23S5_1_6_7_8_9Val := by
  all_goals decide +kernel

def SixDet23S5_2_3_5_8_9Val : UPoly := [(3,[(-1,(0,-1,-1,-1,0,0))]),(4,[(-4,(0,-1,-1,-1,0,0))]),(5,[(-3,(0,-1,-1,-1,0,0)),(-1,(0,-1,-1,0,0,-1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet23S5_2_3_5_8_9 : detFuel 5 SixDet23M [2, 3, 5, 8, 9] 5 = SixDet23S5_2_3_5_8_9Val := by
  all_goals decide +kernel

def SixDet23S5_2_3_7_8_9Val : UPoly := [(2,[(-1,(0,-1,-1,0,0,0))]),(3,[(-8,(0,-1,-1,0,0,0))]),(4,[(-18,(0,-1,-1,0,0,0))]),(5,[(-1,(0,-1,-1,-1,0,1)),(-10,(0,-1,-1,0,0,0)),(-1,(0,-1,-1,1,0,-1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet23S5_2_3_7_8_9 : detFuel 5 SixDet23M [2, 3, 7, 8, 9] 5 = SixDet23S5_2_3_7_8_9Val := by
  all_goals decide +kernel

def SixDet23S5_2_4_5_8_9Val : UPoly := [(2,[(1,(0,0,-1,0,0,0))]),(3,[(8,(0,0,-1,0,0,0)),(-1,(1,0,-1,-1,0,0))]),(4,[(19,(0,0,-1,0,0,0)),(-4,(1,0,-1,-1,0,0))]),(5,[(13,(0,0,-1,0,0,0)),(-3,(1,0,-1,-1,0,0)),(-1,(1,0,-1,0,0,-1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet23S5_2_4_5_8_9 : detFuel 5 SixDet23M [2, 4, 5, 8, 9] 5 = SixDet23S5_2_4_5_8_9Val := by
  all_goals decide +kernel

def SixDet23S5_2_4_6_8_9Val : UPoly := [(3,[(1,(0,-1,-1,0,0,0))]),(4,[(5,(0,-1,-1,0,0,0)),(-1,(0,0,-1,0,-1,0)),(1,(1,0,-1,-1,-1,0))]),(5,[(5,(0,-1,-1,0,0,0)),(-2,(0,0,-1,0,-1,0)),(2,(1,0,-1,-1,-1,0)),(-1,(1,0,-1,0,-1,-1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet23S5_2_4_6_8_9 : detFuel 5 SixDet23M [2, 4, 6, 8, 9] 5 = SixDet23S5_2_4_6_8_9Val := by
  all_goals decide +kernel

def SixDet23S5_2_4_7_8_9Val : UPoly := [(2,[(-1,(1,0,-1,0,0,0))]),(3,[(1,(0,0,-1,1,0,0)),(-8,(1,0,-1,0,0,0))]),(4,[(4,(0,0,-1,1,0,0)),(-18,(1,0,-1,0,0,0))]),(5,[(1,(0,0,-1,0,0,1)),(3,(0,0,-1,1,0,0)),(-1,(1,0,-1,-1,0,1)),(-10,(1,0,-1,0,0,0)),(-1,(1,0,-1,1,0,-1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet23S5_2_4_7_8_9 : detFuel 5 SixDet23M [2, 4, 7, 8, 9] 5 = SixDet23S5_2_4_7_8_9Val := by
  all_goals decide +kernel

def SixDet23S5_2_5_6_8_9Val : UPoly := [(3,[(1,(0,-1,-1,-1,0,0)),(1,(0,0,-1,-1,-1,0))]),(4,[(4,(0,-1,-1,-1,0,0)),(4,(0,0,-1,-1,-1,0)),(-1,(0,0,-1,0,-1,-1))]),(5,[(3,(0,-1,-1,-1,0,0)),(1,(0,-1,-1,0,0,-1)),(4,(0,0,-1,-1,-1,0)),(-3,(0,0,-1,0,-1,-1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet23S5_2_5_6_8_9 : detFuel 5 SixDet23M [2, 5, 6, 8, 9] 5 = SixDet23S5_2_5_6_8_9Val := by
  all_goals decide +kernel

def SixDet23S5_2_5_7_8_9Val : UPoly := [(1,[(-1,(0,0,-1,0,0,0))]),(2,[(-11,(0,0,-1,0,0,0))]),(3,[(-40,(0,0,-1,0,0,0))]),(4,[(-1,(0,0,-1,-1,0,1)),(-56,(0,0,-1,0,0,0)),(-1,(0,0,-1,1,0,-1))]),(5,[(-2,(0,0,-1,-1,0,1)),(-24,(0,0,-1,0,0,0)),(-2,(0,0,-1,1,0,-1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet23S5_2_5_7_8_9 : detFuel 5 SixDet23M [2, 5, 7, 8, 9] 5 = SixDet23S5_2_5_7_8_9Val := by
  all_goals decide +kernel

def SixDet23S5_2_6_7_8_9Val : UPoly := [(2,[(-1,(0,-1,-1,0,0,0))]),(3,[(-8,(0,-1,-1,0,0,0)),(1,(0,0,-1,0,-1,0))]),(4,[(-18,(0,-1,-1,0,0,0)),(4,(0,0,-1,0,-1,0))]),(5,[(-1,(0,-1,-1,-1,0,1)),(-10,(0,-1,-1,0,0,0)),(-1,(0,-1,-1,1,0,-1)),(3,(0,0,-1,0,-1,0)),(1,(0,0,-1,1,-1,-1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet23S5_2_6_7_8_9 : detFuel 5 SixDet23M [2, 6, 7, 8, 9] 5 = SixDet23S5_2_6_7_8_9Val := by
  all_goals decide +kernel

def SixDet23S5_3_4_5_8_9Val : UPoly := [(2,[(1,(0,0,0,0,0,0))]),(3,[(7,(0,0,0,0,0,0)),(-1,(1,0,0,-1,0,0))]),(4,[(1,(0,-1,0,0,1,0)),(14,(0,0,0,0,0,0)),(-4,(1,0,0,-1,0,0))]),(5,[(2,(0,-1,0,0,1,0)),(8,(0,0,0,0,0,0)),(-3,(1,0,0,-1,0,0)),(-1,(1,0,0,0,0,-1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet23S5_3_4_5_8_9 : detFuel 5 SixDet23M [3, 4, 5, 8, 9] 5 = SixDet23S5_3_4_5_8_9Val := by
  all_goals decide +kernel

def SixDet23S5_3_4_6_8_9Val : UPoly := [(2,[(-1,(0,-1,0,0,0,0))]),(3,[(-7,(0,-1,0,0,0,0))]),(4,[(-14,(0,-1,0,0,0,0)),(-1,(0,0,0,0,-1,0)),(1,(1,0,0,-1,-1,0))]),(5,[(-8,(0,-1,0,0,0,0)),(-2,(0,0,0,0,-1,0)),(2,(1,0,0,-1,-1,0)),(-1,(1,0,0,0,-1,-1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet23S5_3_4_6_8_9 : detFuel 5 SixDet23M [3, 4, 6, 8, 9] 5 = SixDet23S5_3_4_6_8_9Val := by
  all_goals decide +kernel

def SixDet23S5_3_4_7_8_9Val : UPoly := [(2,[(-1,(1,0,0,0,0,0))]),(3,[(1,(0,0,0,1,0,0)),(-8,(1,0,0,0,0,0))]),(4,[(1,(0,-1,0,1,1,0)),(4,(0,0,0,1,0,0)),(-18,(1,0,0,0,0,0))]),(5,[(-1,(0,-1,0,0,1,1)),(2,(0,-1,0,1,1,0)),(1,(0,0,0,0,0,1)),(3,(0,0,0,1,0,0)),(-1,(1,0,0,-1,0,1)),(-10,(1,0,0,0,0,0)),(-1,(1,0,0,1,0,-1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet23S5_3_4_7_8_9 : detFuel 5 SixDet23M [3, 4, 7, 8, 9] 5 = SixDet23S5_3_4_7_8_9Val := by
  all_goals decide +kernel

def SixDet23S5_3_5_6_8_9Val : UPoly := [(2,[(-1,(0,-1,0,-1,0,0))]),(3,[(-6,(0,-1,0,-1,0,0)),(1,(0,0,0,-1,-1,0))]),(4,[(-10,(0,-1,0,-1,0,0)),(-1,(0,-1,0,0,0,-1)),(3,(0,0,0,-1,-1,0)),(-1,(0,0,0,0,-1,-1))]),(5,[(-4,(0,-1,0,-1,0,0)),(-2,(0,-1,0,0,0,-1)),(2,(0,0,0,-1,-1,0)),(-2,(0,0,0,0,-1,-1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet23S5_3_5_6_8_9 : detFuel 5 SixDet23M [3, 5, 6, 8, 9] 5 = SixDet23S5_3_5_6_8_9Val := by
  all_goals decide +kernel

def SixDet23S5_3_5_7_8_9Val : UPoly := [(1,[(-1,(0,0,0,0,0,0))]),(2,[(-10,(0,0,0,0,0,0))]),(3,[(-1,(0,-1,0,0,1,0)),(-32,(0,0,0,0,0,0))]),(4,[(-4,(0,-1,0,0,1,0)),(-1,(0,0,0,-1,0,1)),(-38,(0,0,0,0,0,0)),(-1,(0,0,0,1,0,-1))]),(5,[(-1,(0,-1,0,-1,1,1)),(-3,(0,-1,0,0,1,0)),(-1,(0,0,0,-1,0,1)),(-14,(0,0,0,0,0,0)),(-1,(0,0,0,1,0,-1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet23S5_3_5_7_8_9 : detFuel 5 SixDet23M [3, 5, 7, 8, 9] 5 = SixDet23S5_3_5_7_8_9Val := by
  change addUP (mulEntry (Entry.off (0, -1, 0, 0, 0, 0)) (detFuel 4 SixDet23M [5, 7, 8, 9] 6)) (addUP (negUP (mulEntry (Entry.diag 3) (detFuel 4 SixDet23M [3, 7, 8, 9] 6))) (addUP (mulEntry (Entry.off (0, 0, 0, 1, 0, 0)) (detFuel 4 SixDet23M [3, 5, 8, 9] 6)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 4 SixDet23M [3, 5, 7, 9] 6))) ([])))) = SixDet23S5_3_5_7_8_9Val
  rw [SixDet23S6_5_7_8_9, SixDet23S6_3_7_8_9, SixDet23S6_3_5_8_9, SixDet23S6_3_5_7_9]
  all_goals decide +kernel

def SixDet23S5_3_6_7_8_9Val : UPoly := [(1,[(1,(0,-1,0,0,0,0))]),(2,[(10,(0,-1,0,0,0,0))]),(3,[(33,(0,-1,0,0,0,0)),(1,(0,0,0,0,-1,0))]),(4,[(1,(0,-1,0,-1,0,1)),(41,(0,-1,0,0,0,0)),(1,(0,-1,0,1,0,-1)),(4,(0,0,0,0,-1,0))]),(5,[(2,(0,-1,0,-1,0,1)),(15,(0,-1,0,0,0,0)),(2,(0,-1,0,1,0,-1)),(3,(0,0,0,0,-1,0)),(1,(0,0,0,1,-1,-1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet23S5_3_6_7_8_9 : detFuel 5 SixDet23M [3, 6, 7, 8, 9] 5 = SixDet23S5_3_6_7_8_9Val := by
  all_goals decide +kernel

def SixDet23S5_4_5_6_8_9Val : UPoly := [(1,[(1,(0,0,0,0,0,0))]),(2,[(11,(0,0,0,0,0,0)),(-1,(1,0,0,-1,0,0))]),(3,[(41,(0,0,0,0,0,0)),(-7,(1,0,0,-1,0,0))]),(4,[(1,(0,-1,0,0,1,0)),(60,(0,0,0,0,0,0)),(1,(0,1,0,0,-1,0)),(-14,(1,0,0,-1,0,0)),(-1,(1,0,0,0,0,-1)),(-1,(1,1,0,-1,-1,0))]),(5,[(2,(0,-1,0,0,1,0)),(28,(0,0,0,0,0,0)),(2,(0,1,0,0,-1,0)),(-7,(1,0,0,-1,0,0)),(-3,(1,0,0,0,0,-1)),(-2,(1,1,0,-1,-1,0)),(1,(1,1,0,0,-1,-1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet23S5_4_5_6_8_9 : detFuel 5 SixDet23M [4, 5, 6, 8, 9] 5 = SixDet23S5_4_5_6_8_9Val := by
  all_goals decide +kernel

def SixDet23S5_4_5_7_8_9Val : UPoly := [(2,[(1,(1,1,0,0,0,0))]),(3,[(-1,(0,0,0,1,1,0)),(-1,(0,1,0,1,0,0)),(-1,(1,0,0,0,1,0)),(8,(1,1,0,0,0,0))]),(4,[(1,(0,0,0,0,1,1)),(-4,(0,0,0,1,1,0)),(-4,(0,1,0,1,0,0)),(-4,(1,0,0,0,1,0)),(18,(1,1,0,0,0,0))]),(5,[(3,(0,0,0,0,1,1)),(-4,(0,0,0,1,1,0)),(-1,(0,1,0,0,0,1)),(-3,(0,1,0,1,0,0)),(-1,(1,0,0,-1,1,1)),(-3,(1,0,0,0,1,0)),(1,(1,1,0,-1,0,1)),(10,(1,1,0,0,0,0)),(1,(1,1,0,1,0,-1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet23S5_4_5_7_8_9 : detFuel 5 SixDet23M [4, 5, 7, 8, 9] 5 = SixDet23S5_4_5_7_8_9Val := by
  all_goals decide +kernel

def SixDet23S5_4_6_7_8_9Val : UPoly := [(1,[(1,(1,0,0,0,0,0))]),(2,[(-1,(0,0,0,1,0,0)),(11,(1,0,0,0,0,0))]),(3,[(-7,(0,0,0,1,0,0)),(41,(1,0,0,0,0,0))]),(4,[(-1,(0,-1,0,1,1,0)),(-1,(0,0,0,0,0,1)),(-14,(0,0,0,1,0,0)),(1,(1,0,0,-1,0,1)),(59,(1,0,0,0,0,0)),(1,(1,0,0,1,0,-1))]),(5,[(1,(0,-1,0,0,1,1)),(-2,(0,-1,0,1,1,0)),(-3,(0,0,0,0,0,1)),(-7,(0,0,0,1,0,0)),(3,(1,0,0,-1,0,1)),(25,(1,0,0,0,0,0)),(3,(1,0,0,1,0,-1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet23S5_4_6_7_8_9 : detFuel 5 SixDet23M [4, 6, 7, 8, 9] 5 = SixDet23S5_4_6_7_8_9Val := by
  all_goals decide +kernel

def SixDet23S5_5_6_7_8_9Val : UPoly := [(0,[(1,(0,0,0,0,0,0))]),(1,[(14,(0,0,0,0,0,0))]),(2,[(71,(0,0,0,0,0,0))]),(3,[(1,(0,-1,0,0,1,0)),(1,(0,0,0,-1,0,1)),(160,(0,0,0,0,0,0)),(1,(0,0,0,1,0,-1)),(1,(0,1,0,0,-1,0))]),(4,[(4,(0,-1,0,0,1,0)),(5,(0,0,0,-1,0,1)),(155,(0,0,0,0,0,0)),(5,(0,0,0,1,0,-1)),(4,(0,1,0,0,-1,0))]),(5,[(1,(0,-1,0,-1,1,1)),(3,(0,-1,0,0,1,0)),(5,(0,0,0,-1,0,1)),(49,(0,0,0,0,0,0)),(5,(0,0,0,1,0,-1)),(3,(0,1,0,0,-1,0)),(1,(0,1,0,1,-1,-1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet23S5_5_6_7_8_9 : detFuel 5 SixDet23M [5, 6, 7, 8, 9] 5 = SixDet23S5_5_6_7_8_9Val := by
  change addUP (mulEntry (Entry.diag 3) (detFuel 4 SixDet23M [6, 7, 8, 9] 6)) (addUP (negUP (mulEntry (Entry.off (0, -1, 0, 0, 0, 0)) (detFuel 4 SixDet23M [5, 7, 8, 9] 6))) (addUP (mulEntry (Entry.off (0, 0, 0, 1, 0, 0)) (detFuel 4 SixDet23M [5, 6, 8, 9] 6)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 4 SixDet23M [5, 6, 7, 9] 6))) ([])))) = SixDet23S5_5_6_7_8_9Val
  rw [SixDet23S6_6_7_8_9, SixDet23S6_5_7_8_9, SixDet23S6_5_6_8_9, SixDet23S6_5_6_7_9]
  all_goals decide +kernel

def SixDet23S4_0_1_2_7_8_9Val : UPoly := [(3,[(1,(0,0,-1,0,0,0))]),(4,[(8,(0,0,-1,0,0,0))]),(5,[(18,(0,0,-1,0,0,0))]),(6,[(1,(0,0,-1,-1,0,1)),(10,(0,0,-1,0,0,0)),(1,(0,0,-1,1,0,-1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet23S4_0_1_2_7_8_9 : detFuel 6 SixDet23M [0, 1, 2, 7, 8, 9] 4 = SixDet23S4_0_1_2_7_8_9Val := by
  all_goals decide +kernel

def SixDet23S4_0_1_3_7_8_9Val : UPoly := [(3,[(1,(0,0,0,0,0,0))]),(4,[(8,(0,0,0,0,0,0))]),(5,[(18,(0,0,0,0,0,0))]),(6,[(1,(0,0,0,-1,0,1)),(10,(0,0,0,0,0,0)),(1,(0,0,0,1,0,-1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet23S4_0_1_3_7_8_9 : detFuel 6 SixDet23M [0, 1, 3, 7, 8, 9] 4 = SixDet23S4_0_1_3_7_8_9Val := by
  all_goals decide +kernel

def SixDet23S4_0_1_5_7_8_9Val : UPoly := [(3,[(1,(0,1,0,0,0,0))]),(4,[(-1,(0,0,0,0,1,0)),(8,(0,1,0,0,0,0))]),(5,[(-4,(0,0,0,0,1,0)),(18,(0,1,0,0,0,0))]),(6,[(-1,(0,0,0,-1,1,1)),(-3,(0,0,0,0,1,0)),(1,(0,1,0,-1,0,1)),(10,(0,1,0,0,0,0)),(1,(0,1,0,1,0,-1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet23S4_0_1_5_7_8_9 : detFuel 6 SixDet23M [0, 1, 5, 7, 8, 9] 4 = SixDet23S4_0_1_5_7_8_9Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 5 SixDet23M [1, 5, 7, 8, 9] 5)) (addUP (negUP (mulEntry (Entry.off (-1, 0, 0, 0, 0, 0)) (detFuel 5 SixDet23M [0, 5, 7, 8, 9] 5))) (addUP (mulEntry (Entry.off (-1, 0, 0, 0, 0, 0)) (detFuel 5 SixDet23M [0, 1, 7, 8, 9] 5)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 5 SixDet23M [0, 1, 5, 8, 9] 5))) ([])))) = SixDet23S4_0_1_5_7_8_9Val
  rw [SixDet23S5_1_5_7_8_9, SixDet23S5_0_5_7_8_9, SixDet23S5_0_1_7_8_9, SixDet23S5_0_1_5_8_9]
  all_goals decide +kernel

def SixDet23S4_0_1_6_7_8_9Val : UPoly := [(2,[(1,(0,0,0,0,0,0))]),(3,[(11,(0,0,0,0,0,0))]),(4,[(41,(0,0,0,0,0,0))]),(5,[(1,(0,0,0,-1,0,1)),(59,(0,0,0,0,0,0)),(1,(0,0,0,1,0,-1))]),(6,[(3,(0,0,0,-1,0,1)),(25,(0,0,0,0,0,0)),(3,(0,0,0,1,0,-1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet23S4_0_1_6_7_8_9 : detFuel 6 SixDet23M [0, 1, 6, 7, 8, 9] 4 = SixDet23S4_0_1_6_7_8_9Val := by
  all_goals decide +kernel

def SixDet23S4_0_2_3_7_8_9Val : UPoly := [(3,[(-1,(0,-1,-1,0,0,0))]),(4,[(-8,(0,-1,-1,0,0,0))]),(5,[(-18,(0,-1,-1,0,0,0))]),(6,[(-1,(0,-1,-1,-1,0,1)),(-10,(0,-1,-1,0,0,0)),(-1,(0,-1,-1,1,0,-1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet23S4_0_2_3_7_8_9 : detFuel 6 SixDet23M [0, 2, 3, 7, 8, 9] 4 = SixDet23S4_0_2_3_7_8_9Val := by
  all_goals decide +kernel

def SixDet23S4_0_2_4_7_8_9Val : UPoly := [(3,[(-1,(1,0,-1,0,0,0))]),(4,[(1,(0,0,-1,1,0,0)),(-8,(1,0,-1,0,0,0))]),(5,[(4,(0,0,-1,1,0,0)),(-18,(1,0,-1,0,0,0))]),(6,[(1,(0,0,-1,0,0,1)),(3,(0,0,-1,1,0,0)),(-1,(1,0,-1,-1,0,1)),(-10,(1,0,-1,0,0,0)),(-1,(1,0,-1,1,0,-1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet23S4_0_2_4_7_8_9 : detFuel 6 SixDet23M [0, 2, 4, 7, 8, 9] 4 = SixDet23S4_0_2_4_7_8_9Val := by
  all_goals decide +kernel

def SixDet23S4_0_2_5_7_8_9Val : UPoly := [(2,[(-1,(0,0,-1,0,0,0))]),(3,[(-11,(0,0,-1,0,0,0))]),(4,[(-40,(0,0,-1,0,0,0))]),(5,[(-1,(0,0,-1,-1,0,1)),(-56,(0,0,-1,0,0,0)),(-1,(0,0,-1,1,0,-1))]),(6,[(-2,(0,0,-1,-1,0,1)),(-24,(0,0,-1,0,0,0)),(-2,(0,0,-1,1,0,-1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet23S4_0_2_5_7_8_9 : detFuel 6 SixDet23M [0, 2, 5, 7, 8, 9] 4 = SixDet23S4_0_2_5_7_8_9Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 5 SixDet23M [2, 5, 7, 8, 9] 5)) (addUP (mulEntry (Entry.off (-1, 0, 0, 0, 0, 0)) (detFuel 5 SixDet23M [0, 2, 7, 8, 9] 5)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 5 SixDet23M [0, 2, 5, 8, 9] 5))) ([]))) = SixDet23S4_0_2_5_7_8_9Val
  rw [SixDet23S5_2_5_7_8_9, SixDet23S5_0_2_7_8_9, SixDet23S5_0_2_5_8_9]
  all_goals decide +kernel

def SixDet23S4_0_2_6_7_8_9Val : UPoly := [(3,[(-1,(0,-1,-1,0,0,0))]),(4,[(-8,(0,-1,-1,0,0,0)),(1,(0,0,-1,0,-1,0))]),(5,[(-18,(0,-1,-1,0,0,0)),(4,(0,0,-1,0,-1,0))]),(6,[(-1,(0,-1,-1,-1,0,1)),(-10,(0,-1,-1,0,0,0)),(-1,(0,-1,-1,1,0,-1)),(3,(0,0,-1,0,-1,0)),(1,(0,0,-1,1,-1,-1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet23S4_0_2_6_7_8_9 : detFuel 6 SixDet23M [0, 2, 6, 7, 8, 9] 4 = SixDet23S4_0_2_6_7_8_9Val := by
  all_goals decide +kernel

def SixDet23S4_0_3_4_7_8_9Val : UPoly := [(3,[(-1,(1,0,0,0,0,0))]),(4,[(1,(0,0,0,1,0,0)),(-8,(1,0,0,0,0,0))]),(5,[(1,(0,-1,0,1,1,0)),(4,(0,0,0,1,0,0)),(-18,(1,0,0,0,0,0))]),(6,[(-1,(0,-1,0,0,1,1)),(2,(0,-1,0,1,1,0)),(1,(0,0,0,0,0,1)),(3,(0,0,0,1,0,0)),(-1,(1,0,0,-1,0,1)),(-10,(1,0,0,0,0,0)),(-1,(1,0,0,1,0,-1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet23S4_0_3_4_7_8_9 : detFuel 6 SixDet23M [0, 3, 4, 7, 8, 9] 4 = SixDet23S4_0_3_4_7_8_9Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 5 SixDet23M [3, 4, 7, 8, 9] 5)) (addUP (mulEntry (Entry.diag 3) (detFuel 5 SixDet23M [0, 3, 7, 8, 9] 5)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 5 SixDet23M [0, 3, 4, 8, 9] 5))) ([]))) = SixDet23S4_0_3_4_7_8_9Val
  rw [SixDet23S5_3_4_7_8_9, SixDet23S5_0_3_7_8_9, SixDet23S5_0_3_4_8_9]
  all_goals decide +kernel

def SixDet23S4_0_3_5_7_8_9Val : UPoly := [(2,[(-1,(0,0,0,0,0,0))]),(3,[(-10,(0,0,0,0,0,0))]),(4,[(-1,(0,-1,0,0,1,0)),(-32,(0,0,0,0,0,0))]),(5,[(-4,(0,-1,0,0,1,0)),(-1,(0,0,0,-1,0,1)),(-38,(0,0,0,0,0,0)),(-1,(0,0,0,1,0,-1))]),(6,[(-1,(0,-1,0,-1,1,1)),(-3,(0,-1,0,0,1,0)),(-1,(0,0,0,-1,0,1)),(-14,(0,0,0,0,0,0)),(-1,(0,0,0,1,0,-1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet23S4_0_3_5_7_8_9 : detFuel 6 SixDet23M [0, 3, 5, 7, 8, 9] 4 = SixDet23S4_0_3_5_7_8_9Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 5 SixDet23M [3, 5, 7, 8, 9] 5)) (addUP (mulEntry (Entry.off (-1, 0, 0, 0, 0, 0)) (detFuel 5 SixDet23M [0, 3, 7, 8, 9] 5)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 5 SixDet23M [0, 3, 5, 8, 9] 5))) ([]))) = SixDet23S4_0_3_5_7_8_9Val
  rw [SixDet23S5_3_5_7_8_9, SixDet23S5_0_3_7_8_9, SixDet23S5_0_3_5_8_9]
  all_goals decide +kernel

def SixDet23S4_0_3_6_7_8_9Val : UPoly := [(2,[(1,(0,-1,0,0,0,0))]),(3,[(10,(0,-1,0,0,0,0))]),(4,[(33,(0,-1,0,0,0,0)),(1,(0,0,0,0,-1,0))]),(5,[(1,(0,-1,0,-1,0,1)),(41,(0,-1,0,0,0,0)),(1,(0,-1,0,1,0,-1)),(4,(0,0,0,0,-1,0))]),(6,[(2,(0,-1,0,-1,0,1)),(15,(0,-1,0,0,0,0)),(2,(0,-1,0,1,0,-1)),(3,(0,0,0,0,-1,0)),(1,(0,0,0,1,-1,-1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet23S4_0_3_6_7_8_9 : detFuel 6 SixDet23M [0, 3, 6, 7, 8, 9] 4 = SixDet23S4_0_3_6_7_8_9Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 5 SixDet23M [3, 6, 7, 8, 9] 5)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 5 SixDet23M [0, 3, 6, 8, 9] 5))) ([])) = SixDet23S4_0_3_6_7_8_9Val
  rw [SixDet23S5_3_6_7_8_9, SixDet23S5_0_3_6_8_9]
  all_goals decide +kernel

def SixDet23S4_0_4_5_7_8_9Val : UPoly := [(3,[(1,(1,1,0,0,0,0))]),(4,[(-1,(0,0,0,1,1,0)),(-1,(0,1,0,1,0,0)),(-1,(1,0,0,0,1,0)),(8,(1,1,0,0,0,0))]),(5,[(1,(0,0,0,0,1,1)),(-4,(0,0,0,1,1,0)),(-4,(0,1,0,1,0,0)),(-4,(1,0,0,0,1,0)),(18,(1,1,0,0,0,0))]),(6,[(3,(0,0,0,0,1,1)),(-4,(0,0,0,1,1,0)),(-1,(0,1,0,0,0,1)),(-3,(0,1,0,1,0,0)),(-1,(1,0,0,-1,1,1)),(-3,(1,0,0,0,1,0)),(1,(1,1,0,-1,0,1)),(10,(1,1,0,0,0,0)),(1,(1,1,0,1,0,-1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet23S4_0_4_5_7_8_9 : detFuel 6 SixDet23M [0, 4, 5, 7, 8, 9] 4 = SixDet23S4_0_4_5_7_8_9Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 5 SixDet23M [4, 5, 7, 8, 9] 5)) (addUP (negUP (mulEntry (Entry.diag 3) (detFuel 5 SixDet23M [0, 5, 7, 8, 9] 5))) (addUP (mulEntry (Entry.off (-1, 0, 0, 0, 0, 0)) (detFuel 5 SixDet23M [0, 4, 7, 8, 9] 5)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 5 SixDet23M [0, 4, 5, 8, 9] 5))) ([])))) = SixDet23S4_0_4_5_7_8_9Val
  rw [SixDet23S5_4_5_7_8_9, SixDet23S5_0_5_7_8_9, SixDet23S5_0_4_7_8_9, SixDet23S5_0_4_5_8_9]
  all_goals decide +kernel

def SixDet23S4_0_4_6_7_8_9Val : UPoly := [(2,[(1,(1,0,0,0,0,0))]),(3,[(-1,(0,0,0,1,0,0)),(11,(1,0,0,0,0,0))]),(4,[(-7,(0,0,0,1,0,0)),(41,(1,0,0,0,0,0))]),(5,[(-1,(0,-1,0,1,1,0)),(-1,(0,0,0,0,0,1)),(-14,(0,0,0,1,0,0)),(1,(1,0,0,-1,0,1)),(59,(1,0,0,0,0,0)),(1,(1,0,0,1,0,-1))]),(6,[(1,(0,-1,0,0,1,1)),(-2,(0,-1,0,1,1,0)),(-3,(0,0,0,0,0,1)),(-7,(0,0,0,1,0,0)),(3,(1,0,0,-1,0,1)),(25,(1,0,0,0,0,0)),(3,(1,0,0,1,0,-1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet23S4_0_4_6_7_8_9 : detFuel 6 SixDet23M [0, 4, 6, 7, 8, 9] 4 = SixDet23S4_0_4_6_7_8_9Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 5 SixDet23M [4, 6, 7, 8, 9] 5)) (addUP (negUP (mulEntry (Entry.diag 3) (detFuel 5 SixDet23M [0, 6, 7, 8, 9] 5))) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 5 SixDet23M [0, 4, 6, 8, 9] 5))) ([]))) = SixDet23S4_0_4_6_7_8_9Val
  rw [SixDet23S5_4_6_7_8_9, SixDet23S5_0_6_7_8_9, SixDet23S5_0_4_6_8_9]
  all_goals decide +kernel

def SixDet23S4_0_5_6_7_8_9Val : UPoly := [(1,[(1,(0,0,0,0,0,0))]),(2,[(14,(0,0,0,0,0,0))]),(3,[(71,(0,0,0,0,0,0))]),(4,[(1,(0,-1,0,0,1,0)),(1,(0,0,0,-1,0,1)),(160,(0,0,0,0,0,0)),(1,(0,0,0,1,0,-1)),(1,(0,1,0,0,-1,0))]),(5,[(4,(0,-1,0,0,1,0)),(5,(0,0,0,-1,0,1)),(155,(0,0,0,0,0,0)),(5,(0,0,0,1,0,-1)),(4,(0,1,0,0,-1,0))]),(6,[(1,(0,-1,0,-1,1,1)),(3,(0,-1,0,0,1,0)),(5,(0,0,0,-1,0,1)),(49,(0,0,0,0,0,0)),(5,(0,0,0,1,0,-1)),(3,(0,1,0,0,-1,0)),(1,(0,1,0,1,-1,-1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet23S4_0_5_6_7_8_9 : detFuel 6 SixDet23M [0, 5, 6, 7, 8, 9] 4 = SixDet23S4_0_5_6_7_8_9Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 5 SixDet23M [5, 6, 7, 8, 9] 5)) (addUP (negUP (mulEntry (Entry.off (-1, 0, 0, 0, 0, 0)) (detFuel 5 SixDet23M [0, 6, 7, 8, 9] 5))) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 5 SixDet23M [0, 5, 6, 8, 9] 5))) ([]))) = SixDet23S4_0_5_6_7_8_9Val
  rw [SixDet23S5_5_6_7_8_9, SixDet23S5_0_6_7_8_9, SixDet23S5_0_5_6_8_9]
  all_goals decide +kernel

def SixDet23S4_1_2_3_7_8_9Val : UPoly := [(3,[(-1,(-1,-1,-1,0,0,0))]),(4,[(-8,(-1,-1,-1,0,0,0))]),(5,[(-18,(-1,-1,-1,0,0,0))]),(6,[(-1,(-1,-1,-1,-1,0,1)),(-10,(-1,-1,-1,0,0,0)),(-1,(-1,-1,-1,1,0,-1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet23S4_1_2_3_7_8_9 : detFuel 6 SixDet23M [1, 2, 3, 7, 8, 9] 4 = SixDet23S4_1_2_3_7_8_9Val := by
  all_goals decide +kernel

def SixDet23S4_1_2_4_7_8_9Val : UPoly := [(2,[(1,(0,0,-1,0,0,0))]),(3,[(10,(0,0,-1,0,0,0))]),(4,[(1,(-1,0,-1,1,0,0)),(33,(0,0,-1,0,0,0))]),(5,[(4,(-1,0,-1,1,0,0)),(1,(0,0,-1,-1,0,1)),(41,(0,0,-1,0,0,0)),(1,(0,0,-1,1,0,-1))]),(6,[(1,(-1,0,-1,0,0,1)),(3,(-1,0,-1,1,0,0)),(2,(0,0,-1,-1,0,1)),(15,(0,0,-1,0,0,0)),(2,(0,0,-1,1,0,-1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet23S4_1_2_4_7_8_9 : detFuel 6 SixDet23M [1, 2, 4, 7, 8, 9] 4 = SixDet23S4_1_2_4_7_8_9Val := by
  change addUP (mulEntry (Entry.off (-1, 0, 0, 0, 0, 0)) (detFuel 5 SixDet23M [2, 4, 7, 8, 9] 5)) (addUP (mulEntry (Entry.diag 3) (detFuel 5 SixDet23M [1, 2, 7, 8, 9] 5)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 5 SixDet23M [1, 2, 4, 8, 9] 5))) ([]))) = SixDet23S4_1_2_4_7_8_9Val
  rw [SixDet23S5_2_4_7_8_9, SixDet23S5_1_2_7_8_9, SixDet23S5_1_2_4_8_9]
  all_goals decide +kernel

def SixDet23S4_1_2_5_7_8_9Val : UPoly := [(2,[(-1,(-1,0,-1,0,0,0))]),(3,[(-10,(-1,0,-1,0,0,0))]),(4,[(-32,(-1,0,-1,0,0,0)),(-1,(0,0,-1,-1,0,0))]),(5,[(-1,(-1,0,-1,-1,0,1)),(-38,(-1,0,-1,0,0,0)),(-1,(-1,0,-1,1,0,-1)),(-4,(0,0,-1,-1,0,0))]),(6,[(-1,(-1,0,-1,-1,0,1)),(-14,(-1,0,-1,0,0,0)),(-1,(-1,0,-1,1,0,-1)),(-3,(0,0,-1,-1,0,0)),(-1,(0,0,-1,0,0,-1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet23S4_1_2_5_7_8_9 : detFuel 6 SixDet23M [1, 2, 5, 7, 8, 9] 4 = SixDet23S4_1_2_5_7_8_9Val := by
  change addUP (mulEntry (Entry.off (-1, 0, 0, 0, 0, 0)) (detFuel 5 SixDet23M [2, 5, 7, 8, 9] 5)) (addUP (mulEntry (Entry.off (-1, 0, 0, 0, 0, 0)) (detFuel 5 SixDet23M [1, 2, 7, 8, 9] 5)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 5 SixDet23M [1, 2, 5, 8, 9] 5))) ([]))) = SixDet23S4_1_2_5_7_8_9Val
  rw [SixDet23S5_2_5_7_8_9, SixDet23S5_1_2_7_8_9, SixDet23S5_1_2_5_8_9]
  all_goals decide +kernel

def SixDet23S4_1_2_6_7_8_9Val : UPoly := [(3,[(-1,(-1,-1,-1,0,0,0))]),(4,[(-8,(-1,-1,-1,0,0,0)),(1,(-1,0,-1,0,-1,0))]),(5,[(-18,(-1,-1,-1,0,0,0)),(4,(-1,0,-1,0,-1,0)),(1,(0,0,-1,-1,-1,0))]),(6,[(-1,(-1,-1,-1,-1,0,1)),(-10,(-1,-1,-1,0,0,0)),(-1,(-1,-1,-1,1,0,-1)),(3,(-1,0,-1,0,-1,0)),(1,(-1,0,-1,1,-1,-1)),(2,(0,0,-1,-1,-1,0)),(-1,(0,0,-1,0,-1,-1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet23S4_1_2_6_7_8_9 : detFuel 6 SixDet23M [1, 2, 6, 7, 8, 9] 4 = SixDet23S4_1_2_6_7_8_9Val := by
  all_goals decide +kernel

def SixDet23S4_1_3_4_7_8_9Val : UPoly := [(2,[(1,(0,0,0,0,0,0))]),(3,[(10,(0,0,0,0,0,0))]),(4,[(1,(-1,0,0,1,0,0)),(33,(0,0,0,0,0,0))]),(5,[(1,(-1,-1,0,1,1,0)),(4,(-1,0,0,1,0,0)),(1,(0,0,0,-1,0,1)),(41,(0,0,0,0,0,0)),(1,(0,0,0,1,0,-1))]),(6,[(-1,(-1,-1,0,0,1,1)),(2,(-1,-1,0,1,1,0)),(1,(-1,0,0,0,0,1)),(3,(-1,0,0,1,0,0)),(2,(0,0,0,-1,0,1)),(15,(0,0,0,0,0,0)),(2,(0,0,0,1,0,-1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet23S4_1_3_4_7_8_9 : detFuel 6 SixDet23M [1, 3, 4, 7, 8, 9] 4 = SixDet23S4_1_3_4_7_8_9Val := by
  change addUP (mulEntry (Entry.off (-1, 0, 0, 0, 0, 0)) (detFuel 5 SixDet23M [3, 4, 7, 8, 9] 5)) (addUP (mulEntry (Entry.diag 3) (detFuel 5 SixDet23M [1, 3, 7, 8, 9] 5)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 5 SixDet23M [1, 3, 4, 8, 9] 5))) ([]))) = SixDet23S4_1_3_4_7_8_9Val
  rw [SixDet23S5_3_4_7_8_9, SixDet23S5_1_3_7_8_9, SixDet23S5_1_3_4_8_9]
  all_goals decide +kernel

def SixDet23S4_1_3_5_7_8_9Val : UPoly := [(2,[(-1,(-1,0,0,0,0,0))]),(3,[(-9,(-1,0,0,0,0,0))]),(4,[(-1,(-1,-1,0,0,1,0)),(-24,(-1,0,0,0,0,0)),(-1,(0,0,0,-1,0,0))]),(5,[(-4,(-1,-1,0,0,1,0)),(-1,(-1,0,0,-1,0,1)),(-20,(-1,0,0,0,0,0)),(-1,(-1,0,0,1,0,-1)),(-4,(0,0,0,-1,0,0))]),(6,[(-1,(-1,-1,0,-1,1,1)),(-3,(-1,-1,0,0,1,0)),(-4,(-1,0,0,0,0,0)),(-3,(0,0,0,-1,0,0)),(-1,(0,0,0,0,0,-1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet23S4_1_3_5_7_8_9 : detFuel 6 SixDet23M [1, 3, 5, 7, 8, 9] 4 = SixDet23S4_1_3_5_7_8_9Val := by
  change addUP (mulEntry (Entry.off (-1, 0, 0, 0, 0, 0)) (detFuel 5 SixDet23M [3, 5, 7, 8, 9] 5)) (addUP (mulEntry (Entry.off (-1, 0, 0, 0, 0, 0)) (detFuel 5 SixDet23M [1, 3, 7, 8, 9] 5)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 5 SixDet23M [1, 3, 5, 8, 9] 5))) ([]))) = SixDet23S4_1_3_5_7_8_9Val
  rw [SixDet23S5_3_5_7_8_9, SixDet23S5_1_3_7_8_9, SixDet23S5_1_3_5_8_9]
  all_goals decide +kernel

def SixDet23S4_1_3_6_7_8_9Val : UPoly := [(2,[(1,(-1,-1,0,0,0,0))]),(3,[(10,(-1,-1,0,0,0,0))]),(4,[(33,(-1,-1,0,0,0,0)),(1,(-1,0,0,0,-1,0))]),(5,[(1,(-1,-1,0,-1,0,1)),(41,(-1,-1,0,0,0,0)),(1,(-1,-1,0,1,0,-1)),(4,(-1,0,0,0,-1,0)),(1,(0,0,0,-1,-1,0))]),(6,[(2,(-1,-1,0,-1,0,1)),(15,(-1,-1,0,0,0,0)),(2,(-1,-1,0,1,0,-1)),(3,(-1,0,0,0,-1,0)),(1,(-1,0,0,1,-1,-1)),(2,(0,0,0,-1,-1,0)),(-1,(0,0,0,0,-1,-1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet23S4_1_3_6_7_8_9 : detFuel 6 SixDet23M [1, 3, 6, 7, 8, 9] 4 = SixDet23S4_1_3_6_7_8_9Val := by
  change addUP (mulEntry (Entry.off (-1, 0, 0, 0, 0, 0)) (detFuel 5 SixDet23M [3, 6, 7, 8, 9] 5)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 5 SixDet23M [1, 3, 6, 8, 9] 5))) ([])) = SixDet23S4_1_3_6_7_8_9Val
  rw [SixDet23S5_3_6_7_8_9, SixDet23S5_1_3_6_8_9]
  all_goals decide +kernel

def SixDet23S4_1_4_5_7_8_9Val : UPoly := [(2,[(-1,(0,1,0,0,0,0))]),(3,[(1,(0,0,0,0,1,0)),(-10,(0,1,0,0,0,0))]),(4,[(-1,(-1,0,0,1,1,0)),(-1,(-1,1,0,1,0,0)),(6,(0,0,0,0,1,0)),(-33,(0,1,0,0,0,0))]),(5,[(1,(-1,0,0,0,1,1)),(-3,(-1,0,0,1,1,0)),(-4,(-1,1,0,1,0,0)),(1,(0,0,0,-1,1,1)),(10,(0,0,0,0,1,0)),(-1,(0,1,0,-1,0,1)),(-41,(0,1,0,0,0,0)),(-1,(0,1,0,1,0,-1))]),(6,[(2,(-1,0,0,0,1,1)),(-2,(-1,0,0,1,1,0)),(-1,(-1,1,0,0,0,1)),(-3,(-1,1,0,1,0,0)),(2,(0,0,0,-1,1,1)),(4,(0,0,0,0,1,0)),(-2,(0,1,0,-1,0,1)),(-15,(0,1,0,0,0,0)),(-2,(0,1,0,1,0,-1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet23S4_1_4_5_7_8_9 : detFuel 6 SixDet23M [1, 4, 5, 7, 8, 9] 4 = SixDet23S4_1_4_5_7_8_9Val := by
  change addUP (mulEntry (Entry.off (-1, 0, 0, 0, 0, 0)) (detFuel 5 SixDet23M [4, 5, 7, 8, 9] 5)) (addUP (negUP (mulEntry (Entry.diag 3) (detFuel 5 SixDet23M [1, 5, 7, 8, 9] 5))) (addUP (mulEntry (Entry.off (-1, 0, 0, 0, 0, 0)) (detFuel 5 SixDet23M [1, 4, 7, 8, 9] 5)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 5 SixDet23M [1, 4, 5, 8, 9] 5))) ([])))) = SixDet23S4_1_4_5_7_8_9Val
  rw [SixDet23S5_4_5_7_8_9, SixDet23S5_1_5_7_8_9, SixDet23S5_1_4_7_8_9, SixDet23S5_1_4_5_8_9]
  all_goals decide +kernel

def SixDet23S4_1_4_6_7_8_9Val : UPoly := [(1,[(-1,(0,0,0,0,0,0))]),(2,[(-13,(0,0,0,0,0,0))]),(3,[(-1,(-1,0,0,1,0,0)),(-62,(0,0,0,0,0,0))]),(4,[(-7,(-1,0,0,1,0,0)),(-1,(0,0,0,-1,0,1)),(-133,(0,0,0,0,0,0)),(-1,(0,0,0,1,0,-1))]),(5,[(-1,(-1,-1,0,1,1,0)),(-1,(-1,0,0,0,0,1)),(-14,(-1,0,0,1,0,0)),(-5,(0,0,0,-1,0,1)),(-124,(0,0,0,0,0,0)),(-5,(0,0,0,1,0,-1))]),(6,[(1,(-1,-1,0,0,1,1)),(-2,(-1,-1,0,1,1,0)),(-3,(-1,0,0,0,0,1)),(-7,(-1,0,0,1,0,0)),(-6,(0,0,0,-1,0,1)),(-37,(0,0,0,0,0,0)),(-6,(0,0,0,1,0,-1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet23S4_1_4_6_7_8_9 : detFuel 6 SixDet23M [1, 4, 6, 7, 8, 9] 4 = SixDet23S4_1_4_6_7_8_9Val := by
  change addUP (mulEntry (Entry.off (-1, 0, 0, 0, 0, 0)) (detFuel 5 SixDet23M [4, 6, 7, 8, 9] 5)) (addUP (negUP (mulEntry (Entry.diag 3) (detFuel 5 SixDet23M [1, 6, 7, 8, 9] 5))) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 5 SixDet23M [1, 4, 6, 8, 9] 5))) ([]))) = SixDet23S4_1_4_6_7_8_9Val
  rw [SixDet23S5_4_6_7_8_9, SixDet23S5_1_6_7_8_9, SixDet23S5_1_4_6_8_9]
  all_goals decide +kernel

def SixDet23S4_1_5_6_7_8_9Val : UPoly := [(1,[(1,(-1,0,0,0,0,0))]),(2,[(13,(-1,0,0,0,0,0))]),(3,[(60,(-1,0,0,0,0,0)),(1,(0,0,0,-1,0,0))]),(4,[(1,(-1,-1,0,0,1,0)),(1,(-1,0,0,-1,0,1)),(119,(-1,0,0,0,0,0)),(1,(-1,0,0,1,0,-1)),(1,(-1,1,0,0,-1,0)),(7,(0,0,0,-1,0,0))]),(5,[(4,(-1,-1,0,0,1,0)),(4,(-1,0,0,-1,0,1)),(96,(-1,0,0,0,0,0)),(4,(-1,0,0,1,0,-1)),(4,(-1,1,0,0,-1,0)),(14,(0,0,0,-1,0,0)),(1,(0,0,0,0,0,-1)),(1,(0,1,0,-1,-1,0))]),(6,[(1,(-1,-1,0,-1,1,1)),(3,(-1,-1,0,0,1,0)),(2,(-1,0,0,-1,0,1)),(24,(-1,0,0,0,0,0)),(2,(-1,0,0,1,0,-1)),(3,(-1,1,0,0,-1,0)),(1,(-1,1,0,1,-1,-1)),(7,(0,0,0,-1,0,0)),(3,(0,0,0,0,0,-1)),(2,(0,1,0,-1,-1,0)),(-1,(0,1,0,0,-1,-1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet23S4_1_5_6_7_8_9 : detFuel 6 SixDet23M [1, 5, 6, 7, 8, 9] 4 = SixDet23S4_1_5_6_7_8_9Val := by
  change addUP (mulEntry (Entry.off (-1, 0, 0, 0, 0, 0)) (detFuel 5 SixDet23M [5, 6, 7, 8, 9] 5)) (addUP (negUP (mulEntry (Entry.off (-1, 0, 0, 0, 0, 0)) (detFuel 5 SixDet23M [1, 6, 7, 8, 9] 5))) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 5 SixDet23M [1, 5, 6, 8, 9] 5))) ([]))) = SixDet23S4_1_5_6_7_8_9Val
  rw [SixDet23S5_5_6_7_8_9, SixDet23S5_1_6_7_8_9, SixDet23S5_1_5_6_8_9]
  all_goals decide +kernel

def SixDet23S4_2_3_4_7_8_9Val : UPoly := [(2,[(-1,(0,-1,-1,0,0,0))]),(3,[(-11,(0,-1,-1,0,0,0))]),(4,[(-41,(0,-1,-1,0,0,0))]),(5,[(-1,(0,-1,-1,-1,0,1)),(-59,(0,-1,-1,0,0,0)),(-1,(0,-1,-1,1,0,-1))]),(6,[(-3,(0,-1,-1,-1,0,1)),(-25,(0,-1,-1,0,0,0)),(-3,(0,-1,-1,1,0,-1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet23S4_2_3_4_7_8_9 : detFuel 6 SixDet23M [2, 3, 4, 7, 8, 9] 4 = SixDet23S4_2_3_4_7_8_9Val := by
  all_goals decide +kernel

def SixDet23S4_2_3_5_7_8_9Val : UPoly := [(3,[(-1,(-1,-1,-1,0,0,0))]),(4,[(-8,(-1,-1,-1,0,0,0)),(1,(0,-1,-1,-1,0,0))]),(5,[(-18,(-1,-1,-1,0,0,0)),(4,(0,-1,-1,-1,0,0))]),(6,[(-1,(-1,-1,-1,-1,0,1)),(-10,(-1,-1,-1,0,0,0)),(-1,(-1,-1,-1,1,0,-1)),(3,(0,-1,-1,-1,0,0)),(1,(0,-1,-1,0,0,-1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet23S4_2_3_5_7_8_9 : detFuel 6 SixDet23M [2, 3, 5, 7, 8, 9] 4 = SixDet23S4_2_3_5_7_8_9Val := by
  change addUP (mulEntry (Entry.off (-1, 0, 0, 0, 0, 0)) (detFuel 5 SixDet23M [2, 3, 7, 8, 9] 5)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 5 SixDet23M [2, 3, 5, 8, 9] 5))) ([])) = SixDet23S4_2_3_5_7_8_9Val
  rw [SixDet23S5_2_3_7_8_9, SixDet23S5_2_3_5_8_9]
  all_goals decide +kernel

def SixDet23S4_2_4_5_7_8_9Val : UPoly := [(1,[(1,(0,0,-1,0,0,0))]),(2,[(14,(0,0,-1,0,0,0))]),(3,[(71,(0,0,-1,0,0,0))]),(4,[(1,(-1,0,-1,1,0,0)),(1,(0,0,-1,-1,0,1)),(160,(0,0,-1,0,0,0)),(1,(0,0,-1,1,0,-1)),(1,(1,0,-1,-1,0,0))]),(5,[(4,(-1,0,-1,1,0,0)),(5,(0,0,-1,-1,0,1)),(155,(0,0,-1,0,0,0)),(5,(0,0,-1,1,0,-1)),(4,(1,0,-1,-1,0,0))]),(6,[(1,(-1,0,-1,0,0,1)),(3,(-1,0,-1,1,0,0)),(5,(0,0,-1,-1,0,1)),(49,(0,0,-1,0,0,0)),(5,(0,0,-1,1,0,-1)),(3,(1,0,-1,-1,0,0)),(1,(1,0,-1,0,0,-1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet23S4_2_4_5_7_8_9 : detFuel 6 SixDet23M [2, 4, 5, 7, 8, 9] 4 = SixDet23S4_2_4_5_7_8_9Val := by
  change addUP (negUP (mulEntry (Entry.diag 3) (detFuel 5 SixDet23M [2, 5, 7, 8, 9] 5))) (addUP (mulEntry (Entry.off (-1, 0, 0, 0, 0, 0)) (detFuel 5 SixDet23M [2, 4, 7, 8, 9] 5)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 5 SixDet23M [2, 4, 5, 8, 9] 5))) ([]))) = SixDet23S4_2_4_5_7_8_9Val
  rw [SixDet23S5_2_5_7_8_9, SixDet23S5_2_4_7_8_9, SixDet23S5_2_4_5_8_9]
  all_goals decide +kernel

def SixDet23S4_2_4_6_7_8_9Val : UPoly := [(2,[(1,(0,-1,-1,0,0,0))]),(3,[(11,(0,-1,-1,0,0,0)),(-1,(0,0,-1,0,-1,0))]),(4,[(41,(0,-1,-1,0,0,0)),(-7,(0,0,-1,0,-1,0))]),(5,[(1,(0,-1,-1,-1,0,1)),(59,(0,-1,-1,0,0,0)),(1,(0,-1,-1,1,0,-1)),(-14,(0,0,-1,0,-1,0)),(-1,(0,0,-1,1,-1,-1)),(-1,(1,0,-1,-1,-1,0))]),(6,[(3,(0,-1,-1,-1,0,1)),(25,(0,-1,-1,0,0,0)),(3,(0,-1,-1,1,0,-1)),(-7,(0,0,-1,0,-1,0)),(-3,(0,0,-1,1,-1,-1)),(-2,(1,0,-1,-1,-1,0)),(1,(1,0,-1,0,-1,-1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet23S4_2_4_6_7_8_9 : detFuel 6 SixDet23M [2, 4, 6, 7, 8, 9] 4 = SixDet23S4_2_4_6_7_8_9Val := by
  change addUP (negUP (mulEntry (Entry.diag 3) (detFuel 5 SixDet23M [2, 6, 7, 8, 9] 5))) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 5 SixDet23M [2, 4, 6, 8, 9] 5))) ([])) = SixDet23S4_2_4_6_7_8_9Val
  rw [SixDet23S5_2_6_7_8_9, SixDet23S5_2_4_6_8_9]
  all_goals decide +kernel

def SixDet23S4_2_5_6_7_8_9Val : UPoly := [(3,[(1,(-1,-1,-1,0,0,0))]),(4,[(8,(-1,-1,-1,0,0,0)),(-1,(-1,0,-1,0,-1,0)),(-1,(0,-1,-1,-1,0,0)),(-1,(0,0,-1,-1,-1,0))]),(5,[(18,(-1,-1,-1,0,0,0)),(-4,(-1,0,-1,0,-1,0)),(-4,(0,-1,-1,-1,0,0)),(-4,(0,0,-1,-1,-1,0)),(1,(0,0,-1,0,-1,-1))]),(6,[(1,(-1,-1,-1,-1,0,1)),(10,(-1,-1,-1,0,0,0)),(1,(-1,-1,-1,1,0,-1)),(-3,(-1,0,-1,0,-1,0)),(-1,(-1,0,-1,1,-1,-1)),(-3,(0,-1,-1,-1,0,0)),(-1,(0,-1,-1,0,0,-1)),(-4,(0,0,-1,-1,-1,0)),(3,(0,0,-1,0,-1,-1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet23S4_2_5_6_7_8_9 : detFuel 6 SixDet23M [2, 5, 6, 7, 8, 9] 4 = SixDet23S4_2_5_6_7_8_9Val := by
  change addUP (negUP (mulEntry (Entry.off (-1, 0, 0, 0, 0, 0)) (detFuel 5 SixDet23M [2, 6, 7, 8, 9] 5))) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 5 SixDet23M [2, 5, 6, 8, 9] 5))) ([])) = SixDet23S4_2_5_6_7_8_9Val
  rw [SixDet23S5_2_6_7_8_9, SixDet23S5_2_5_6_8_9]
  all_goals decide +kernel

def SixDet23S4_3_4_5_7_8_9Val : UPoly := [(1,[(1,(0,0,0,0,0,0))]),(2,[(13,(0,0,0,0,0,0))]),(3,[(1,(0,-1,0,0,1,0)),(60,(0,0,0,0,0,0))]),(4,[(1,(-1,0,0,1,0,0)),(7,(0,-1,0,0,1,0)),(1,(0,0,0,-1,0,1)),(119,(0,0,0,0,0,0)),(1,(0,0,0,1,0,-1)),(1,(1,0,0,-1,0,0))]),(5,[(1,(-1,-1,0,1,1,0)),(4,(-1,0,0,1,0,0)),(1,(0,-1,0,-1,1,1)),(14,(0,-1,0,0,1,0)),(4,(0,0,0,-1,0,1)),(96,(0,0,0,0,0,0)),(4,(0,0,0,1,0,-1)),(4,(1,0,0,-1,0,0))]),(6,[(-1,(-1,-1,0,0,1,1)),(2,(-1,-1,0,1,1,0)),(1,(-1,0,0,0,0,1)),(3,(-1,0,0,1,0,0)),(3,(0,-1,0,-1,1,1)),(7,(0,-1,0,0,1,0)),(2,(0,0,0,-1,0,1)),(24,(0,0,0,0,0,0)),(2,(0,0,0,1,0,-1)),(3,(1,0,0,-1,0,0)),(1,(1,0,0,0,0,-1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet23S4_3_4_5_7_8_9 : detFuel 6 SixDet23M [3, 4, 5, 7, 8, 9] 4 = SixDet23S4_3_4_5_7_8_9Val := by
  change addUP (negUP (mulEntry (Entry.diag 3) (detFuel 5 SixDet23M [3, 5, 7, 8, 9] 5))) (addUP (mulEntry (Entry.off (-1, 0, 0, 0, 0, 0)) (detFuel 5 SixDet23M [3, 4, 7, 8, 9] 5)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 5 SixDet23M [3, 4, 5, 8, 9] 5))) ([]))) = SixDet23S4_3_4_5_7_8_9Val
  rw [SixDet23S5_3_5_7_8_9, SixDet23S5_3_4_7_8_9, SixDet23S5_3_4_5_8_9]
  all_goals decide +kernel

def SixDet23S4_3_4_6_7_8_9Val : UPoly := [(1,[(-1,(0,-1,0,0,0,0))]),(2,[(-13,(0,-1,0,0,0,0))]),(3,[(-62,(0,-1,0,0,0,0)),(-1,(0,0,0,0,-1,0))]),(4,[(-1,(0,-1,0,-1,0,1)),(-133,(0,-1,0,0,0,0)),(-1,(0,-1,0,1,0,-1)),(-7,(0,0,0,0,-1,0))]),(5,[(-5,(0,-1,0,-1,0,1)),(-124,(0,-1,0,0,0,0)),(-5,(0,-1,0,1,0,-1)),(-14,(0,0,0,0,-1,0)),(-1,(0,0,0,1,-1,-1)),(-1,(1,0,0,-1,-1,0))]),(6,[(-6,(0,-1,0,-1,0,1)),(-37,(0,-1,0,0,0,0)),(-6,(0,-1,0,1,0,-1)),(-7,(0,0,0,0,-1,0)),(-3,(0,0,0,1,-1,-1)),(-2,(1,0,0,-1,-1,0)),(1,(1,0,0,0,-1,-1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet23S4_3_4_6_7_8_9 : detFuel 6 SixDet23M [3, 4, 6, 7, 8, 9] 4 = SixDet23S4_3_4_6_7_8_9Val := by
  change addUP (negUP (mulEntry (Entry.diag 3) (detFuel 5 SixDet23M [3, 6, 7, 8, 9] 5))) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 5 SixDet23M [3, 4, 6, 8, 9] 5))) ([])) = SixDet23S4_3_4_6_7_8_9Val
  rw [SixDet23S5_3_6_7_8_9, SixDet23S5_3_4_6_8_9]
  all_goals decide +kernel

def SixDet23S4_3_5_6_7_8_9Val : UPoly := [(2,[(-1,(-1,-1,0,0,0,0))]),(3,[(-10,(-1,-1,0,0,0,0)),(1,(0,-1,0,-1,0,0))]),(4,[(-33,(-1,-1,0,0,0,0)),(-1,(-1,0,0,0,-1,0)),(6,(0,-1,0,-1,0,0)),(-1,(0,0,0,-1,-1,0))]),(5,[(-1,(-1,-1,0,-1,0,1)),(-41,(-1,-1,0,0,0,0)),(-1,(-1,-1,0,1,0,-1)),(-4,(-1,0,0,0,-1,0)),(10,(0,-1,0,-1,0,0)),(1,(0,-1,0,0,0,-1)),(-3,(0,0,0,-1,-1,0)),(1,(0,0,0,0,-1,-1))]),(6,[(-2,(-1,-1,0,-1,0,1)),(-15,(-1,-1,0,0,0,0)),(-2,(-1,-1,0,1,0,-1)),(-3,(-1,0,0,0,-1,0)),(-1,(-1,0,0,1,-1,-1)),(4,(0,-1,0,-1,0,0)),(2,(0,-1,0,0,0,-1)),(-2,(0,0,0,-1,-1,0)),(2,(0,0,0,0,-1,-1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet23S4_3_5_6_7_8_9 : detFuel 6 SixDet23M [3, 5, 6, 7, 8, 9] 4 = SixDet23S4_3_5_6_7_8_9Val := by
  change addUP (negUP (mulEntry (Entry.off (-1, 0, 0, 0, 0, 0)) (detFuel 5 SixDet23M [3, 6, 7, 8, 9] 5))) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 5 SixDet23M [3, 5, 6, 8, 9] 5))) ([])) = SixDet23S4_3_5_6_7_8_9Val
  rw [SixDet23S5_3_6_7_8_9, SixDet23S5_3_5_6_8_9]
  all_goals decide +kernel

def typedRow187 : LPoly := [(1,(0,0,0,0,0,0))]
def typedRow188 : LPoly := [(17,(0,0,0,0,0,0))]
def typedRow189 : LPoly := [(111,(0,0,0,0,0,0))]
def typedRow190 : LPoly := [(1,(-1,0,0,1,0,0)),(1,(0,-1,0,0,1,0)),(1,(0,0,0,-1,0,1)),(351,(0,0,0,0,0,0)),(1,(0,0,0,1,0,-1)),(1,(0,1,0,0,-1,0)),(1,(1,0,0,-1,0,0))]
def typedRow191 : LPoly := [(7,(-1,0,0,1,0,0)),(7,(0,-1,0,0,1,0)),(8,(0,0,0,-1,0,1)),(553,(0,0,0,0,0,0)),(8,(0,0,0,1,0,-1)),(7,(0,1,0,0,-1,0)),(7,(1,0,0,-1,0,0))]
def typedRow192 : LPoly := [(1,(-1,-1,0,1,1,0)),(1,(-1,0,0,0,0,1)),(14,(-1,0,0,1,0,0)),(1,(0,-1,0,-1,1,1)),(14,(0,-1,0,0,1,0)),(19,(0,0,0,-1,0,1)),(395,(0,0,0,0,0,0)),(19,(0,0,0,1,0,-1)),(14,(0,1,0,0,-1,0)),(1,(0,1,0,1,-1,-1)),(14,(1,0,0,-1,0,0)),(1,(1,0,0,0,0,-1)),(1,(1,1,0,-1,-1,0))]
def typedRow193 : LPoly := [(-1,(-1,-1,0,0,1,1)),(2,(-1,-1,0,1,1,0)),(3,(-1,0,0,0,0,1)),(7,(-1,0,0,1,0,0)),(3,(0,-1,0,-1,1,1)),(7,(0,-1,0,0,1,0)),(12,(0,0,0,-1,0,1)),(94,(0,0,0,0,0,0)),(12,(0,0,0,1,0,-1)),(7,(0,1,0,0,-1,0)),(3,(0,1,0,1,-1,-1)),(7,(1,0,0,-1,0,0)),(3,(1,0,0,0,0,-1)),(2,(1,1,0,-1,-1,0)),(-1,(1,1,0,0,-1,-1))]
def SixDet23S4_4_5_6_7_8_9Val : UPoly := [(0,typedRow187),(1,typedRow188),(2,typedRow189),(3,typedRow190),(4,typedRow191),(5,typedRow192),(6,typedRow193)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet23S4_4_5_6_7_8_9 : detFuel 6 SixDet23M [4, 5, 6, 7, 8, 9] 4 = SixDet23S4_4_5_6_7_8_9Val := by
  change addUP (mulEntry (Entry.diag 3) (detFuel 5 SixDet23M [5, 6, 7, 8, 9] 5)) (addUP (negUP (mulEntry (Entry.off (-1, 0, 0, 0, 0, 0)) (detFuel 5 SixDet23M [4, 6, 7, 8, 9] 5))) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 5 SixDet23M [4, 5, 6, 8, 9] 5))) ([]))) = SixDet23S4_4_5_6_7_8_9Val
  rw [SixDet23S5_5_6_7_8_9, SixDet23S5_4_6_7_8_9, SixDet23S5_4_5_6_8_9]
  all_goals decide +kernel

def SixDet23S3_0_1_2_3_7_8_9Val : UPoly := [(3,[(-1,(0,0,-1,0,0,0))]),(4,[(1,(0,-1,-1,0,0,0)),(-11,(0,0,-1,0,0,0)),(1,(0,0,0,0,0,0))]),(5,[(8,(0,-1,-1,0,0,0)),(-42,(0,0,-1,0,0,0)),(8,(0,0,0,0,0,0))]),(6,[(18,(0,-1,-1,0,0,0)),(-1,(0,0,-1,-1,0,1)),(-64,(0,0,-1,0,0,0)),(-1,(0,0,-1,1,0,-1)),(18,(0,0,0,0,0,0))]),(7,[(1,(0,-1,-1,-1,0,1)),(10,(0,-1,-1,0,0,0)),(1,(0,-1,-1,1,0,-1)),(-3,(0,0,-1,-1,0,1)),(-30,(0,0,-1,0,0,0)),(-3,(0,0,-1,1,0,-1)),(1,(0,0,0,-1,0,1)),(10,(0,0,0,0,0,0)),(1,(0,0,0,1,0,-1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet23S3_0_1_2_3_7_8_9 : detFuel 7 SixDet23M [0, 1, 2, 3, 7, 8, 9] 3 = SixDet23S3_0_1_2_3_7_8_9Val := by
  change addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet23M [0, 2, 3, 7, 8, 9] 4))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet23M [0, 1, 3, 7, 8, 9] 4)) (addUP (negUP (mulEntry (Entry.diag 3) (detFuel 6 SixDet23M [0, 1, 2, 7, 8, 9] 4))) ([]))) = SixDet23S3_0_1_2_3_7_8_9Val
  rw [SixDet23S4_0_2_3_7_8_9, SixDet23S4_0_1_3_7_8_9, SixDet23S4_0_1_2_7_8_9]
  all_goals decide +kernel

def SixDet23S3_0_1_2_5_7_8_9Val : UPoly := [(3,[(1,(0,0,-1,0,0,0))]),(4,[(11,(0,0,-1,0,0,0)),(-1,(0,1,-1,0,0,0)),(1,(0,1,0,0,0,0))]),(5,[(40,(0,0,-1,0,0,0)),(-1,(0,0,0,0,1,0)),(-8,(0,1,-1,0,0,0)),(8,(0,1,0,0,0,0))]),(6,[(1,(0,0,-1,-1,0,1)),(56,(0,0,-1,0,0,0)),(1,(0,0,-1,1,0,-1)),(-4,(0,0,0,0,1,0)),(-18,(0,1,-1,0,0,0)),(18,(0,1,0,0,0,0))]),(7,[(2,(0,0,-1,-1,0,1)),(24,(0,0,-1,0,0,0)),(2,(0,0,-1,1,0,-1)),(-1,(0,0,0,-1,1,1)),(-3,(0,0,0,0,1,0)),(-1,(0,1,-1,-1,0,1)),(-10,(0,1,-1,0,0,0)),(-1,(0,1,-1,1,0,-1)),(1,(0,1,0,-1,0,1)),(10,(0,1,0,0,0,0)),(1,(0,1,0,1,0,-1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet23S3_0_1_2_5_7_8_9 : detFuel 7 SixDet23M [0, 1, 2, 5, 7, 8, 9] 3 = SixDet23S3_0_1_2_5_7_8_9Val := by
  change addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet23M [0, 2, 5, 7, 8, 9] 4))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet23M [0, 1, 5, 7, 8, 9] 4)) (addUP (negUP (mulEntry (Entry.off (0, 1, 0, 0, 0, 0)) (detFuel 6 SixDet23M [0, 1, 2, 7, 8, 9] 4))) ([]))) = SixDet23S3_0_1_2_5_7_8_9Val
  rw [SixDet23S4_0_2_5_7_8_9, SixDet23S4_0_1_5_7_8_9, SixDet23S4_0_1_2_7_8_9]
  all_goals decide +kernel

def SixDet23S3_0_1_2_6_7_8_9Val : UPoly := [(3,[(1,(0,0,0,0,0,0))]),(4,[(1,(0,-1,-1,0,0,0)),(-1,(0,0,-1,0,0,0)),(11,(0,0,0,0,0,0))]),(5,[(8,(0,-1,-1,0,0,0)),(-1,(0,0,-1,0,-1,0)),(-8,(0,0,-1,0,0,0)),(41,(0,0,0,0,0,0))]),(6,[(18,(0,-1,-1,0,0,0)),(-4,(0,0,-1,0,-1,0)),(-18,(0,0,-1,0,0,0)),(1,(0,0,0,-1,0,1)),(59,(0,0,0,0,0,0)),(1,(0,0,0,1,0,-1))]),(7,[(1,(0,-1,-1,-1,0,1)),(10,(0,-1,-1,0,0,0)),(1,(0,-1,-1,1,0,-1)),(-1,(0,0,-1,-1,0,1)),(-3,(0,0,-1,0,-1,0)),(-10,(0,0,-1,0,0,0)),(-1,(0,0,-1,1,-1,-1)),(-1,(0,0,-1,1,0,-1)),(3,(0,0,0,-1,0,1)),(25,(0,0,0,0,0,0)),(3,(0,0,0,1,0,-1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet23S3_0_1_2_6_7_8_9 : detFuel 7 SixDet23M [0, 1, 2, 6, 7, 8, 9] 3 = SixDet23S3_0_1_2_6_7_8_9Val := by
  change addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet23M [0, 2, 6, 7, 8, 9] 4))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet23M [0, 1, 6, 7, 8, 9] 4)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet23M [0, 1, 2, 7, 8, 9] 4))) ([]))) = SixDet23S3_0_1_2_6_7_8_9Val
  rw [SixDet23S4_0_2_6_7_8_9, SixDet23S4_0_1_6_7_8_9, SixDet23S4_0_1_2_7_8_9]
  all_goals decide +kernel

def SixDet23S3_0_1_3_6_7_8_9Val : UPoly := [(2,[(1,(0,0,0,0,0,0))]),(3,[(-1,(0,-1,0,0,0,0)),(14,(0,0,0,0,0,0))]),(4,[(-10,(0,-1,0,0,0,0)),(73,(0,0,0,0,0,0))]),(5,[(-33,(0,-1,0,0,0,0)),(1,(0,0,0,-1,0,1)),(-1,(0,0,0,0,-1,0)),(174,(0,0,0,0,0,0)),(1,(0,0,0,1,0,-1))]),(6,[(-1,(0,-1,0,-1,0,1)),(-41,(0,-1,0,0,0,0)),(-1,(0,-1,0,1,0,-1)),(6,(0,0,0,-1,0,1)),(-4,(0,0,0,0,-1,0)),(184,(0,0,0,0,0,0)),(6,(0,0,0,1,0,-1))]),(7,[(-2,(0,-1,0,-1,0,1)),(-15,(0,-1,0,0,0,0)),(-2,(0,-1,0,1,0,-1)),(8,(0,0,0,-1,0,1)),(-3,(0,0,0,0,-1,0)),(65,(0,0,0,0,0,0)),(-1,(0,0,0,1,-1,-1)),(8,(0,0,0,1,0,-1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet23S3_0_1_3_6_7_8_9 : detFuel 7 SixDet23M [0, 1, 3, 6, 7, 8, 9] 3 = SixDet23S3_0_1_3_6_7_8_9Val := by
  change addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet23M [0, 3, 6, 7, 8, 9] 4))) (addUP (mulEntry (Entry.diag 3) (detFuel 6 SixDet23M [0, 1, 6, 7, 8, 9] 4)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet23M [0, 1, 3, 7, 8, 9] 4))) ([]))) = SixDet23S3_0_1_3_6_7_8_9Val
  rw [SixDet23S4_0_3_6_7_8_9, SixDet23S4_0_1_6_7_8_9, SixDet23S4_0_1_3_7_8_9]
  all_goals decide +kernel

def typedRow194 : LPoly := [(-1,(0,0,0,0,0,0))]
def typedRow195 : LPoly := [(-14,(0,0,0,0,0,0)),(1,(0,1,0,0,0,0))]
def typedRow196 : LPoly := [(-71,(0,0,0,0,0,0)),(10,(0,1,0,0,0,0))]
def typedRow197 : LPoly := [(-1,(0,-1,0,0,1,0)),(-1,(0,0,0,-1,0,1)),(-160,(0,0,0,0,0,0)),(1,(0,0,0,0,1,0)),(-1,(0,0,0,1,0,-1)),(-1,(0,1,0,0,-1,0)),(33,(0,1,0,0,0,0))]
def typedRow198 : LPoly := [(-4,(0,-1,0,0,1,0)),(-5,(0,0,0,-1,0,1)),(-155,(0,0,0,0,0,0)),(4,(0,0,0,0,1,0)),(-5,(0,0,0,1,0,-1)),(1,(0,1,0,-1,0,1)),(-4,(0,1,0,0,-1,0)),(41,(0,1,0,0,0,0)),(1,(0,1,0,1,0,-1))]
def typedRow199 : LPoly := [(-1,(0,-1,0,-1,1,1)),(-3,(0,-1,0,0,1,0)),(-5,(0,0,0,-1,0,1)),(1,(0,0,0,-1,1,1)),(-49,(0,0,0,0,0,0)),(3,(0,0,0,0,1,0)),(-5,(0,0,0,1,0,-1)),(2,(0,1,0,-1,0,1)),(-3,(0,1,0,0,-1,0)),(15,(0,1,0,0,0,0)),(-1,(0,1,0,1,-1,-1)),(2,(0,1,0,1,0,-1))]
def SixDet23S3_0_1_5_6_7_8_9Val : UPoly := [(2,typedRow194),(3,typedRow195),(4,typedRow196),(5,typedRow197),(6,typedRow198),(7,typedRow199)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet23S3_0_1_5_6_7_8_9 : detFuel 7 SixDet23M [0, 1, 5, 6, 7, 8, 9] 3 = SixDet23S3_0_1_5_6_7_8_9Val := by
  change addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet23M [0, 5, 6, 7, 8, 9] 4))) (addUP (mulEntry (Entry.off (0, 1, 0, 0, 0, 0)) (detFuel 6 SixDet23M [0, 1, 6, 7, 8, 9] 4)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet23M [0, 1, 5, 7, 8, 9] 4))) ([]))) = SixDet23S3_0_1_5_6_7_8_9Val
  rw [SixDet23S4_0_5_6_7_8_9, SixDet23S4_0_1_6_7_8_9, SixDet23S4_0_1_5_7_8_9]
  all_goals decide +kernel

def SixDet23S3_0_2_3_4_7_8_9Val : UPoly := [(3,[(-1,(1,0,-1,0,0,0))]),(4,[(1,(0,0,-1,1,0,0)),(-11,(1,0,-1,0,0,0)),(1,(1,0,0,0,0,0))]),(5,[(7,(0,0,-1,1,0,0)),(-1,(0,0,0,1,0,0)),(-42,(1,0,-1,0,0,0)),(8,(1,0,0,0,0,0))]),(6,[(-1,(0,-1,0,1,1,0)),(1,(0,0,-1,0,0,1)),(15,(0,0,-1,1,0,0)),(-4,(0,0,0,1,0,0)),(-1,(1,0,-1,-1,0,1)),(-64,(1,0,-1,0,0,0)),(-1,(1,0,-1,1,0,-1)),(18,(1,0,0,0,0,0))]),(7,[(1,(0,-1,0,0,1,1)),(-2,(0,-1,0,1,1,0)),(3,(0,0,-1,0,0,1)),(9,(0,0,-1,1,0,0)),(-1,(0,0,0,0,0,1)),(-3,(0,0,0,1,0,0)),(-3,(1,0,-1,-1,0,1)),(-30,(1,0,-1,0,0,0)),(-3,(1,0,-1,1,0,-1)),(1,(1,0,0,-1,0,1)),(10,(1,0,0,0,0,0)),(1,(1,0,0,1,0,-1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet23S3_0_2_3_4_7_8_9 : detFuel 7 SixDet23M [0, 2, 3, 4, 7, 8, 9] 3 = SixDet23S3_0_2_3_4_7_8_9Val := by
  change addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet23M [0, 3, 4, 7, 8, 9] 4))) (addUP (mulEntry (Entry.diag 3) (detFuel 6 SixDet23M [0, 2, 4, 7, 8, 9] 4)) ([])) = SixDet23S3_0_2_3_4_7_8_9Val
  rw [SixDet23S4_0_3_4_7_8_9, SixDet23S4_0_2_4_7_8_9]
  all_goals decide +kernel

def SixDet23S3_0_2_3_5_7_8_9Val : UPoly := [(2,[(-1,(0,0,-1,0,0,0))]),(3,[(-14,(0,0,-1,0,0,0)),(1,(0,0,0,0,0,0))]),(4,[(-72,(0,0,-1,0,0,0)),(10,(0,0,0,0,0,0))]),(5,[(1,(0,-1,0,0,1,0)),(-1,(0,0,-1,-1,0,1)),(-168,(0,0,-1,0,0,0)),(-1,(0,0,-1,1,0,-1)),(32,(0,0,0,0,0,0))]),(6,[(4,(0,-1,0,0,1,0)),(-5,(0,0,-1,-1,0,1)),(-174,(0,0,-1,0,0,0)),(-5,(0,0,-1,1,0,-1)),(1,(0,0,0,-1,0,1)),(38,(0,0,0,0,0,0)),(1,(0,0,0,1,0,-1))]),(7,[(1,(0,-1,0,-1,1,1)),(3,(0,-1,0,0,1,0)),(-5,(0,0,-1,-1,0,1)),(-62,(0,0,-1,0,0,0)),(-5,(0,0,-1,1,0,-1)),(1,(0,0,0,-1,0,1)),(14,(0,0,0,0,0,0)),(1,(0,0,0,1,0,-1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet23S3_0_2_3_5_7_8_9 : detFuel 7 SixDet23M [0, 2, 3, 5, 7, 8, 9] 3 = SixDet23S3_0_2_3_5_7_8_9Val := by
  change addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet23M [0, 3, 5, 7, 8, 9] 4))) (addUP (mulEntry (Entry.diag 3) (detFuel 6 SixDet23M [0, 2, 5, 7, 8, 9] 4)) (addUP (negUP (mulEntry (Entry.off (0, 1, 0, 0, 0, 0)) (detFuel 6 SixDet23M [0, 2, 3, 7, 8, 9] 4))) ([]))) = SixDet23S3_0_2_3_5_7_8_9Val
  rw [SixDet23S4_0_3_5_7_8_9, SixDet23S4_0_2_5_7_8_9, SixDet23S4_0_2_3_7_8_9]
  all_goals decide +kernel

def SixDet23S3_0_2_4_5_7_8_9Val : UPoly := [(4,[(1,(1,1,-1,0,0,0)),(-1,(1,1,0,0,0,0))]),(5,[(1,(0,0,0,1,1,0)),(-1,(0,1,-1,1,0,0)),(1,(0,1,0,1,0,0)),(1,(1,0,0,0,1,0)),(8,(1,1,-1,0,0,0)),(-8,(1,1,0,0,0,0))]),(6,[(-1,(0,0,0,0,1,1)),(4,(0,0,0,1,1,0)),(-4,(0,1,-1,1,0,0)),(4,(0,1,0,1,0,0)),(4,(1,0,0,0,1,0)),(18,(1,1,-1,0,0,0)),(-18,(1,1,0,0,0,0))]),(7,[(-3,(0,0,0,0,1,1)),(4,(0,0,0,1,1,0)),(-1,(0,1,-1,0,0,1)),(-3,(0,1,-1,1,0,0)),(1,(0,1,0,0,0,1)),(3,(0,1,0,1,0,0)),(1,(1,0,0,-1,1,1)),(3,(1,0,0,0,1,0)),(1,(1,1,-1,-1,0,1)),(10,(1,1,-1,0,0,0)),(1,(1,1,-1,1,0,-1)),(-1,(1,1,0,-1,0,1)),(-10,(1,1,0,0,0,0)),(-1,(1,1,0,1,0,-1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet23S3_0_2_4_5_7_8_9 : detFuel 7 SixDet23M [0, 2, 4, 5, 7, 8, 9] 3 = SixDet23S3_0_2_4_5_7_8_9Val := by
  change addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet23M [0, 4, 5, 7, 8, 9] 4))) (addUP (negUP (mulEntry (Entry.off (0, 1, 0, 0, 0, 0)) (detFuel 6 SixDet23M [0, 2, 4, 7, 8, 9] 4))) ([])) = SixDet23S3_0_2_4_5_7_8_9Val
  rw [SixDet23S4_0_4_5_7_8_9, SixDet23S4_0_2_4_7_8_9]
  all_goals decide +kernel

def SixDet23S3_0_2_4_6_7_8_9Val : UPoly := [(3,[(-1,(1,0,0,0,0,0))]),(4,[(1,(0,0,0,1,0,0)),(1,(1,0,-1,0,0,0)),(-11,(1,0,0,0,0,0))]),(5,[(-1,(0,0,-1,1,0,0)),(7,(0,0,0,1,0,0)),(8,(1,0,-1,0,0,0)),(-41,(1,0,0,0,0,0))]),(6,[(1,(0,-1,0,1,1,0)),(-4,(0,0,-1,1,0,0)),(1,(0,0,0,0,0,1)),(14,(0,0,0,1,0,0)),(18,(1,0,-1,0,0,0)),(-1,(1,0,0,-1,0,1)),(-59,(1,0,0,0,0,0)),(-1,(1,0,0,1,0,-1))]),(7,[(-1,(0,-1,0,0,1,1)),(2,(0,-1,0,1,1,0)),(-1,(0,0,-1,0,0,1)),(-3,(0,0,-1,1,0,0)),(3,(0,0,0,0,0,1)),(7,(0,0,0,1,0,0)),(1,(1,0,-1,-1,0,1)),(10,(1,0,-1,0,0,0)),(1,(1,0,-1,1,0,-1)),(-3,(1,0,0,-1,0,1)),(-25,(1,0,0,0,0,0)),(-3,(1,0,0,1,0,-1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet23S3_0_2_4_6_7_8_9 : detFuel 7 SixDet23M [0, 2, 4, 6, 7, 8, 9] 3 = SixDet23S3_0_2_4_6_7_8_9Val := by
  change addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet23M [0, 4, 6, 7, 8, 9] 4))) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet23M [0, 2, 4, 7, 8, 9] 4))) ([])) = SixDet23S3_0_2_4_6_7_8_9Val
  rw [SixDet23S4_0_4_6_7_8_9, SixDet23S4_0_2_4_7_8_9]
  all_goals decide +kernel

def typedRow200 : LPoly := [(-1,(0,0,0,0,0,0))]
def typedRow201 : LPoly := [(1,(0,0,-1,0,0,0)),(-14,(0,0,0,0,0,0))]
def typedRow202 : LPoly := [(10,(0,0,-1,0,0,0)),(-71,(0,0,0,0,0,0))]
def typedRow203 : LPoly := [(-1,(0,-1,0,0,1,0)),(32,(0,0,-1,0,0,0)),(-1,(0,0,0,-1,0,1)),(-160,(0,0,0,0,0,0)),(-1,(0,0,0,1,0,-1)),(1,(0,1,-1,0,-1,0)),(-1,(0,1,0,0,-1,0))]
def typedRow204 : LPoly := [(-4,(0,-1,0,0,1,0)),(1,(0,0,-1,-1,0,1)),(38,(0,0,-1,0,0,0)),(1,(0,0,-1,1,0,-1)),(-5,(0,0,0,-1,0,1)),(-155,(0,0,0,0,0,0)),(-5,(0,0,0,1,0,-1)),(4,(0,1,-1,0,-1,0)),(-4,(0,1,0,0,-1,0))]
def typedRow205 : LPoly := [(-1,(0,-1,0,-1,1,1)),(-3,(0,-1,0,0,1,0)),(1,(0,0,-1,-1,0,1)),(14,(0,0,-1,0,0,0)),(1,(0,0,-1,1,0,-1)),(-5,(0,0,0,-1,0,1)),(-49,(0,0,0,0,0,0)),(-5,(0,0,0,1,0,-1)),(3,(0,1,-1,0,-1,0)),(1,(0,1,-1,1,-1,-1)),(-3,(0,1,0,0,-1,0)),(-1,(0,1,0,1,-1,-1))]
def SixDet23S3_0_2_5_6_7_8_9Val : UPoly := [(2,typedRow200),(3,typedRow201),(4,typedRow202),(5,typedRow203),(6,typedRow204),(7,typedRow205)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet23S3_0_2_5_6_7_8_9 : detFuel 7 SixDet23M [0, 2, 5, 6, 7, 8, 9] 3 = SixDet23S3_0_2_5_6_7_8_9Val := by
  change addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet23M [0, 5, 6, 7, 8, 9] 4))) (addUP (mulEntry (Entry.off (0, 1, 0, 0, 0, 0)) (detFuel 6 SixDet23M [0, 2, 6, 7, 8, 9] 4)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet23M [0, 2, 5, 7, 8, 9] 4))) ([]))) = SixDet23S3_0_2_5_6_7_8_9Val
  rw [SixDet23S4_0_5_6_7_8_9, SixDet23S4_0_2_6_7_8_9, SixDet23S4_0_2_5_7_8_9]
  all_goals decide +kernel

def SixDet23S3_0_3_4_6_7_8_9Val : UPoly := [(2,[(-1,(1,0,0,0,0,0))]),(3,[(1,(0,0,0,1,0,0)),(-14,(1,0,0,0,0,0))]),(4,[(10,(0,0,0,1,0,0)),(-73,(1,0,0,0,0,0))]),(5,[(1,(0,-1,0,1,1,0)),(1,(0,0,0,0,0,1)),(34,(0,0,0,1,0,0)),(-1,(1,0,0,-1,0,1)),(-174,(1,0,0,0,0,0)),(-1,(1,0,0,1,0,-1))]),(6,[(-1,(0,-1,0,0,1,1)),(4,(0,-1,0,1,1,0)),(6,(0,0,0,0,0,1)),(45,(0,0,0,1,0,0)),(-6,(1,0,0,-1,0,1)),(-184,(1,0,0,0,0,0)),(-6,(1,0,0,1,0,-1))]),(7,[(-2,(0,-1,0,0,1,1)),(4,(0,-1,0,1,1,0)),(8,(0,0,0,0,0,1)),(18,(0,0,0,1,0,0)),(-8,(1,0,0,-1,0,1)),(-65,(1,0,0,0,0,0)),(-8,(1,0,0,1,0,-1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet23S3_0_3_4_6_7_8_9 : detFuel 7 SixDet23M [0, 3, 4, 6, 7, 8, 9] 3 = SixDet23S3_0_3_4_6_7_8_9Val := by
  change addUP (negUP (mulEntry (Entry.diag 3) (detFuel 6 SixDet23M [0, 4, 6, 7, 8, 9] 4))) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet23M [0, 3, 4, 7, 8, 9] 4))) ([])) = SixDet23S3_0_3_4_6_7_8_9Val
  rw [SixDet23S4_0_4_6_7_8_9, SixDet23S4_0_3_4_7_8_9]
  all_goals decide +kernel

def SixDet23S3_0_3_5_6_7_8_9Val : UPoly := [(1,[(-1,(0,0,0,0,0,0))]),(2,[(-17,(0,0,0,0,0,0))]),(3,[(-111,(0,0,0,0,0,0))]),(4,[(-1,(0,-1,0,0,1,0)),(-1,(0,0,0,-1,0,1)),(-353,(0,0,0,0,0,0)),(-1,(0,0,0,1,0,-1)),(-1,(0,1,0,0,-1,0))]),(5,[(-6,(0,-1,0,0,1,0)),(-8,(0,0,0,-1,0,1)),(-570,(0,0,0,0,0,0)),(-8,(0,0,0,1,0,-1)),(-6,(0,1,0,0,-1,0))]),(6,[(-1,(0,-1,0,-1,1,1)),(-11,(0,-1,0,0,1,0)),(-18,(0,0,0,-1,0,1)),(-435,(0,0,0,0,0,0)),(-18,(0,0,0,1,0,-1)),(-11,(0,1,0,0,-1,0)),(-1,(0,1,0,1,-1,-1))]),(7,[(-2,(0,-1,0,-1,1,1)),(-6,(0,-1,0,0,1,0)),(-12,(0,0,0,-1,0,1)),(-118,(0,0,0,0,0,0)),(-12,(0,0,0,1,0,-1)),(-6,(0,1,0,0,-1,0)),(-2,(0,1,0,1,-1,-1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet23S3_0_3_5_6_7_8_9 : detFuel 7 SixDet23M [0, 3, 5, 6, 7, 8, 9] 3 = SixDet23S3_0_3_5_6_7_8_9Val := by
  change addUP (negUP (mulEntry (Entry.diag 3) (detFuel 6 SixDet23M [0, 5, 6, 7, 8, 9] 4))) (addUP (mulEntry (Entry.off (0, 1, 0, 0, 0, 0)) (detFuel 6 SixDet23M [0, 3, 6, 7, 8, 9] 4)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet23M [0, 3, 5, 7, 8, 9] 4))) ([]))) = SixDet23S3_0_3_5_6_7_8_9Val
  rw [SixDet23S4_0_5_6_7_8_9, SixDet23S4_0_3_6_7_8_9, SixDet23S4_0_3_5_7_8_9]
  all_goals decide +kernel

def SixDet23S3_0_4_5_6_7_8_9Val : UPoly := [(3,[(1,(1,1,0,0,0,0))]),(4,[(-1,(0,1,0,1,0,0)),(10,(1,1,0,0,0,0))]),(5,[(1,(0,0,0,1,1,0)),(-6,(0,1,0,1,0,0)),(1,(1,0,0,0,1,0)),(33,(1,1,0,0,0,0))]),(6,[(-1,(0,0,0,0,1,1)),(3,(0,0,0,1,1,0)),(-1,(0,1,0,0,0,1)),(-10,(0,1,0,1,0,0)),(4,(1,0,0,0,1,0)),(1,(1,1,0,-1,0,1)),(41,(1,1,0,0,0,0)),(1,(1,1,0,1,0,-1))]),(7,[(-2,(0,0,0,0,1,1)),(2,(0,0,0,1,1,0)),(-2,(0,1,0,0,0,1)),(-4,(0,1,0,1,0,0)),(1,(1,0,0,-1,1,1)),(3,(1,0,0,0,1,0)),(2,(1,1,0,-1,0,1)),(15,(1,1,0,0,0,0)),(2,(1,1,0,1,0,-1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet23S3_0_4_5_6_7_8_9 : detFuel 7 SixDet23M [0, 4, 5, 6, 7, 8, 9] 3 = SixDet23S3_0_4_5_6_7_8_9Val := by
  change addUP (mulEntry (Entry.off (0, 1, 0, 0, 0, 0)) (detFuel 6 SixDet23M [0, 4, 6, 7, 8, 9] 4)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet23M [0, 4, 5, 7, 8, 9] 4))) ([])) = SixDet23S3_0_4_5_6_7_8_9Val
  rw [SixDet23S4_0_4_6_7_8_9, SixDet23S4_0_4_5_7_8_9]
  all_goals decide +kernel

def typedRow206 : LPoly := [(1,(0,0,-1,0,0,0))]
def typedRow207 : LPoly := [(-1,(0,-1,-1,0,0,0)),(13,(0,0,-1,0,0,0)),(-1,(0,0,0,0,0,0))]
def typedRow208 : LPoly := [(1,(-1,0,-1,1,0,0)),(-11,(0,-1,-1,0,0,0)),(63,(0,0,-1,0,0,0)),(-10,(0,0,0,0,0,0))]
def typedRow209 : LPoly := [(7,(-1,0,-1,1,0,0)),(-1,(-1,0,0,1,0,0)),(-41,(0,-1,-1,0,0,0)),(1,(0,0,-1,-1,0,1)),(140,(0,0,-1,0,0,0)),(1,(0,0,-1,1,0,-1)),(-33,(0,0,0,0,0,0))]
def typedRow210 : LPoly := [(-1,(-1,-1,0,1,1,0)),(1,(-1,0,-1,0,0,1)),(15,(-1,0,-1,1,0,0)),(-4,(-1,0,0,1,0,0)),(-1,(0,-1,-1,-1,0,1)),(-59,(0,-1,-1,0,0,0)),(-1,(0,-1,-1,1,0,-1)),(5,(0,0,-1,-1,0,1)),(138,(0,0,-1,0,0,0)),(5,(0,0,-1,1,0,-1)),(-1,(0,0,0,-1,0,1)),(-41,(0,0,0,0,0,0)),(-1,(0,0,0,1,0,-1))]
def typedRow211 : LPoly := [(1,(-1,-1,0,0,1,1)),(-2,(-1,-1,0,1,1,0)),(3,(-1,0,-1,0,0,1)),(9,(-1,0,-1,1,0,0)),(-1,(-1,0,0,0,0,1)),(-3,(-1,0,0,1,0,0)),(-3,(0,-1,-1,-1,0,1)),(-25,(0,-1,-1,0,0,0)),(-3,(0,-1,-1,1,0,-1)),(6,(0,0,-1,-1,0,1)),(45,(0,0,-1,0,0,0)),(6,(0,0,-1,1,0,-1)),(-2,(0,0,0,-1,0,1)),(-15,(0,0,0,0,0,0)),(-2,(0,0,0,1,0,-1))]
def SixDet23S3_1_2_3_4_7_8_9Val : UPoly := [(2,typedRow206),(3,typedRow207),(4,typedRow208),(5,typedRow209),(6,typedRow210),(7,typedRow211)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet23S3_1_2_3_4_7_8_9 : detFuel 7 SixDet23M [1, 2, 3, 4, 7, 8, 9] 3 = SixDet23S3_1_2_3_4_7_8_9Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet23M [2, 3, 4, 7, 8, 9] 4)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet23M [1, 3, 4, 7, 8, 9] 4))) (addUP (mulEntry (Entry.diag 3) (detFuel 6 SixDet23M [1, 2, 4, 7, 8, 9] 4)) ([]))) = SixDet23S3_1_2_3_4_7_8_9Val
  rw [SixDet23S4_2_3_4_7_8_9, SixDet23S4_1_3_4_7_8_9, SixDet23S4_1_2_4_7_8_9]
  all_goals decide +kernel

def typedRow212 : LPoly := [(-1,(-1,0,-1,0,0,0))]
def typedRow213 : LPoly := [(-13,(-1,0,-1,0,0,0)),(1,(-1,0,0,0,0,0))]
def typedRow214 : LPoly := [(-1,(-1,-1,-1,0,0,0)),(-61,(-1,0,-1,0,0,0)),(9,(-1,0,0,0,0,0)),(-1,(0,0,-1,-1,0,0))]
def typedRow215 : LPoly := [(-8,(-1,-1,-1,0,0,0)),(1,(-1,-1,0,0,1,0)),(-1,(-1,0,-1,-1,0,1)),(-126,(-1,0,-1,0,0,0)),(-1,(-1,0,-1,1,0,-1)),(24,(-1,0,0,0,0,0)),(1,(0,-1,-1,-1,0,0)),(-7,(0,0,-1,-1,0,0)),(1,(0,0,0,-1,0,0))]
def typedRow216 : LPoly := [(-18,(-1,-1,-1,0,0,0)),(4,(-1,-1,0,0,1,0)),(-4,(-1,0,-1,-1,0,1)),(-110,(-1,0,-1,0,0,0)),(-4,(-1,0,-1,1,0,-1)),(1,(-1,0,0,-1,0,1)),(20,(-1,0,0,0,0,0)),(1,(-1,0,0,1,0,-1)),(4,(0,-1,-1,-1,0,0)),(-15,(0,0,-1,-1,0,0)),(-1,(0,0,-1,0,0,-1)),(4,(0,0,0,-1,0,0))]
def typedRow217 : LPoly := [(-1,(-1,-1,-1,-1,0,1)),(-10,(-1,-1,-1,0,0,0)),(-1,(-1,-1,-1,1,0,-1)),(1,(-1,-1,0,-1,1,1)),(3,(-1,-1,0,0,1,0)),(-2,(-1,0,-1,-1,0,1)),(-32,(-1,0,-1,0,0,0)),(-2,(-1,0,-1,1,0,-1)),(4,(-1,0,0,0,0,0)),(3,(0,-1,-1,-1,0,0)),(1,(0,-1,-1,0,0,-1)),(-9,(0,0,-1,-1,0,0)),(-3,(0,0,-1,0,0,-1)),(3,(0,0,0,-1,0,0)),(1,(0,0,0,0,0,-1))]
def SixDet23S3_1_2_3_5_7_8_9Val : UPoly := [(2,typedRow212),(3,typedRow213),(4,typedRow214),(5,typedRow215),(6,typedRow216),(7,typedRow217)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet23S3_1_2_3_5_7_8_9 : detFuel 7 SixDet23M [1, 2, 3, 5, 7, 8, 9] 3 = SixDet23S3_1_2_3_5_7_8_9Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet23M [2, 3, 5, 7, 8, 9] 4)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet23M [1, 3, 5, 7, 8, 9] 4))) (addUP (mulEntry (Entry.diag 3) (detFuel 6 SixDet23M [1, 2, 5, 7, 8, 9] 4)) (addUP (negUP (mulEntry (Entry.off (0, 1, 0, 0, 0, 0)) (detFuel 6 SixDet23M [1, 2, 3, 7, 8, 9] 4))) ([])))) = SixDet23S3_1_2_3_5_7_8_9Val
  rw [SixDet23S4_2_3_5_7_8_9, SixDet23S4_1_3_5_7_8_9, SixDet23S4_1_2_5_7_8_9, SixDet23S4_1_2_3_7_8_9]
  all_goals decide +kernel

def typedRow218 : LPoly := [(1,(0,0,-1,0,0,0))]
def typedRow219 : LPoly := [(14,(0,0,-1,0,0,0)),(-1,(0,1,-1,0,0,0)),(1,(0,1,0,0,0,0))]
def typedRow220 : LPoly := [(71,(0,0,-1,0,0,0)),(-1,(0,0,0,0,1,0)),(-10,(0,1,-1,0,0,0)),(10,(0,1,0,0,0,0))]
def typedRow221 : LPoly := [(1,(-1,0,-1,1,0,0)),(1,(-1,0,0,1,1,0)),(-1,(-1,1,-1,1,0,0)),(1,(-1,1,0,1,0,0)),(1,(0,0,-1,-1,0,1)),(160,(0,0,-1,0,0,0)),(1,(0,0,-1,1,0,-1)),(-6,(0,0,0,0,1,0)),(-33,(0,1,-1,0,0,0)),(33,(0,1,0,0,0,0)),(1,(1,0,-1,-1,0,0))]
def typedRow222 : LPoly := [(4,(-1,0,-1,1,0,0)),(-1,(-1,0,0,0,1,1)),(3,(-1,0,0,1,1,0)),(-4,(-1,1,-1,1,0,0)),(4,(-1,1,0,1,0,0)),(5,(0,0,-1,-1,0,1)),(155,(0,0,-1,0,0,0)),(5,(0,0,-1,1,0,-1)),(-1,(0,0,0,-1,1,1)),(-10,(0,0,0,0,1,0)),(-1,(0,1,-1,-1,0,1)),(-41,(0,1,-1,0,0,0)),(-1,(0,1,-1,1,0,-1)),(1,(0,1,0,-1,0,1)),(41,(0,1,0,0,0,0)),(1,(0,1,0,1,0,-1)),(4,(1,0,-1,-1,0,0))]
def typedRow223 : LPoly := [(1,(-1,0,-1,0,0,1)),(3,(-1,0,-1,1,0,0)),(-2,(-1,0,0,0,1,1)),(2,(-1,0,0,1,1,0)),(-1,(-1,1,-1,0,0,1)),(-3,(-1,1,-1,1,0,0)),(1,(-1,1,0,0,0,1)),(3,(-1,1,0,1,0,0)),(5,(0,0,-1,-1,0,1)),(49,(0,0,-1,0,0,0)),(5,(0,0,-1,1,0,-1)),(-2,(0,0,0,-1,1,1)),(-4,(0,0,0,0,1,0)),(-2,(0,1,-1,-1,0,1)),(-15,(0,1,-1,0,0,0)),(-2,(0,1,-1,1,0,-1)),(2,(0,1,0,-1,0,1)),(15,(0,1,0,0,0,0)),(2,(0,1,0,1,0,-1)),(3,(1,0,-1,-1,0,0))]
def typedRow224 : LPoly := [(1,(1,0,-1,0,0,-1))]
def typedRow225 : LPoly := (typedRow223++typedRow224)
def SixDet23S3_1_2_4_5_7_8_9Val : UPoly := [(2,typedRow218),(3,typedRow219),(4,typedRow220),(5,typedRow221),(6,typedRow222),(7,typedRow225)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet23S3_1_2_4_5_7_8_9 : detFuel 7 SixDet23M [1, 2, 4, 5, 7, 8, 9] 3 = SixDet23S3_1_2_4_5_7_8_9Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet23M [2, 4, 5, 7, 8, 9] 4)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet23M [1, 4, 5, 7, 8, 9] 4))) (addUP (negUP (mulEntry (Entry.off (0, 1, 0, 0, 0, 0)) (detFuel 6 SixDet23M [1, 2, 4, 7, 8, 9] 4))) ([]))) = SixDet23S3_1_2_4_5_7_8_9Val
  rw [SixDet23S4_2_4_5_7_8_9, SixDet23S4_1_4_5_7_8_9, SixDet23S4_1_2_4_7_8_9]
  all_goals decide +kernel

def typedRow226 : LPoly := [(1,(0,0,0,0,0,0))]
def typedRow227 : LPoly := [(1,(0,-1,-1,0,0,0)),(-1,(0,0,-1,0,0,0)),(13,(0,0,0,0,0,0))]
def typedRow228 : LPoly := [(1,(-1,0,0,1,0,0)),(11,(0,-1,-1,0,0,0)),(-1,(0,0,-1,0,-1,0)),(-10,(0,0,-1,0,0,0)),(62,(0,0,0,0,0,0))]
def typedRow229 : LPoly := [(-1,(-1,0,-1,1,0,0)),(7,(-1,0,0,1,0,0)),(41,(0,-1,-1,0,0,0)),(-7,(0,0,-1,0,-1,0)),(-33,(0,0,-1,0,0,0)),(1,(0,0,0,-1,0,1)),(133,(0,0,0,0,0,0)),(1,(0,0,0,1,0,-1))]
def typedRow230 : LPoly := [(1,(-1,-1,0,1,1,0)),(-4,(-1,0,-1,1,0,0)),(1,(-1,0,0,0,0,1)),(14,(-1,0,0,1,0,0)),(1,(0,-1,-1,-1,0,1)),(59,(0,-1,-1,0,0,0)),(1,(0,-1,-1,1,0,-1)),(-1,(0,0,-1,-1,0,1)),(-14,(0,0,-1,0,-1,0)),(-41,(0,0,-1,0,0,0)),(-1,(0,0,-1,1,-1,-1)),(-1,(0,0,-1,1,0,-1)),(5,(0,0,0,-1,0,1)),(124,(0,0,0,0,0,0)),(5,(0,0,0,1,0,-1)),(-1,(1,0,-1,-1,-1,0))]
def typedRow231 : LPoly := [(-1,(-1,-1,0,0,1,1)),(2,(-1,-1,0,1,1,0)),(-1,(-1,0,-1,0,0,1)),(-3,(-1,0,-1,1,0,0)),(3,(-1,0,0,0,0,1)),(7,(-1,0,0,1,0,0)),(3,(0,-1,-1,-1,0,1)),(25,(0,-1,-1,0,0,0)),(3,(0,-1,-1,1,0,-1)),(-2,(0,0,-1,-1,0,1)),(-7,(0,0,-1,0,-1,0)),(-15,(0,0,-1,0,0,0)),(-3,(0,0,-1,1,-1,-1)),(-2,(0,0,-1,1,0,-1)),(6,(0,0,0,-1,0,1)),(37,(0,0,0,0,0,0)),(6,(0,0,0,1,0,-1)),(-2,(1,0,-1,-1,-1,0)),(1,(1,0,-1,0,-1,-1))]
def SixDet23S3_1_2_4_6_7_8_9Val : UPoly := [(2,typedRow226),(3,typedRow227),(4,typedRow228),(5,typedRow229),(6,typedRow230),(7,typedRow231)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet23S3_1_2_4_6_7_8_9 : detFuel 7 SixDet23M [1, 2, 4, 6, 7, 8, 9] 3 = SixDet23S3_1_2_4_6_7_8_9Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet23M [2, 4, 6, 7, 8, 9] 4)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet23M [1, 4, 6, 7, 8, 9] 4))) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet23M [1, 2, 4, 7, 8, 9] 4))) ([]))) = SixDet23S3_1_2_4_6_7_8_9Val
  rw [SixDet23S4_2_4_6_7_8_9, SixDet23S4_1_4_6_7_8_9, SixDet23S4_1_2_4_7_8_9]
  all_goals decide +kernel

def typedRow232 : LPoly := [(-1,(-1,0,0,0,0,0))]
def typedRow233 : LPoly := [(1,(-1,0,-1,0,0,0)),(-13,(-1,0,0,0,0,0))]
def typedRow234 : LPoly := [(1,(-1,-1,-1,0,0,0)),(9,(-1,0,-1,0,0,0)),(-60,(-1,0,0,0,0,0)),(-1,(0,0,0,-1,0,0))]
def typedRow235 : LPoly := [(8,(-1,-1,-1,0,0,0)),(-1,(-1,-1,0,0,1,0)),(-1,(-1,0,-1,0,-1,0)),(24,(-1,0,-1,0,0,0)),(-1,(-1,0,0,-1,0,1)),(-119,(-1,0,0,0,0,0)),(-1,(-1,0,0,1,0,-1)),(1,(-1,1,-1,0,-1,0)),(-1,(-1,1,0,0,-1,0)),(-1,(0,-1,-1,-1,0,0)),(-1,(0,0,-1,-1,-1,0)),(1,(0,0,-1,-1,0,0)),(-7,(0,0,0,-1,0,0))]
def typedRow236 : LPoly := [(18,(-1,-1,-1,0,0,0)),(-4,(-1,-1,0,0,1,0)),(1,(-1,0,-1,-1,0,1)),(-4,(-1,0,-1,0,-1,0)),(20,(-1,0,-1,0,0,0)),(1,(-1,0,-1,1,0,-1)),(-4,(-1,0,0,-1,0,1)),(-96,(-1,0,0,0,0,0)),(-4,(-1,0,0,1,0,-1)),(4,(-1,1,-1,0,-1,0)),(-4,(-1,1,0,0,-1,0)),(-4,(0,-1,-1,-1,0,0)),(-4,(0,0,-1,-1,-1,0)),(4,(0,0,-1,-1,0,0)),(1,(0,0,-1,0,-1,-1)),(-14,(0,0,0,-1,0,0)),(-1,(0,0,0,0,0,-1)),(1,(0,1,-1,-1,-1,0)),(-1,(0,1,0,-1,-1,0))]
def typedRow237 : LPoly := [(1,(-1,-1,-1,-1,0,1)),(10,(-1,-1,-1,0,0,0)),(1,(-1,-1,-1,1,0,-1)),(-1,(-1,-1,0,-1,1,1)),(-3,(-1,-1,0,0,1,0)),(-3,(-1,0,-1,0,-1,0)),(4,(-1,0,-1,0,0,0)),(-1,(-1,0,-1,1,-1,-1)),(-2,(-1,0,0,-1,0,1)),(-24,(-1,0,0,0,0,0)),(-2,(-1,0,0,1,0,-1)),(3,(-1,1,-1,0,-1,0)),(1,(-1,1,-1,1,-1,-1)),(-3,(-1,1,0,0,-1,0)),(-1,(-1,1,0,1,-1,-1)),(-3,(0,-1,-1,-1,0,0)),(-1,(0,-1,-1,0,0,-1)),(-4,(0,0,-1,-1,-1,0)),(3,(0,0,-1,-1,0,0)),(3,(0,0,-1,0,-1,-1))]
def typedRow238 : LPoly := [(1,(0,0,-1,0,0,-1)),(-7,(0,0,0,-1,0,0)),(-3,(0,0,0,0,0,-1)),(2,(0,1,-1,-1,-1,0)),(-1,(0,1,-1,0,-1,-1)),(-2,(0,1,0,-1,-1,0)),(1,(0,1,0,0,-1,-1))]
def typedRow239 : LPoly := (typedRow237++typedRow238)
def SixDet23S3_1_2_5_6_7_8_9Val : UPoly := [(2,typedRow232),(3,typedRow233),(4,typedRow234),(5,typedRow235),(6,typedRow236),(7,typedRow239)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet23S3_1_2_5_6_7_8_9 : detFuel 7 SixDet23M [1, 2, 5, 6, 7, 8, 9] 3 = SixDet23S3_1_2_5_6_7_8_9Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet23M [2, 5, 6, 7, 8, 9] 4)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet23M [1, 5, 6, 7, 8, 9] 4))) (addUP (mulEntry (Entry.off (0, 1, 0, 0, 0, 0)) (detFuel 6 SixDet23M [1, 2, 6, 7, 8, 9] 4)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet23M [1, 2, 5, 7, 8, 9] 4))) ([])))) = SixDet23S3_1_2_5_6_7_8_9Val
  rw [SixDet23S4_2_5_6_7_8_9, SixDet23S4_1_5_6_7_8_9, SixDet23S4_1_2_6_7_8_9, SixDet23S4_1_2_5_7_8_9]
  all_goals decide +kernel

def typedRow240 : LPoly := [(1,(0,0,0,0,0,0))]
def typedRow241 : LPoly := [(-1,(0,-1,0,0,0,0)),(16,(0,0,0,0,0,0))]
def typedRow242 : LPoly := [(1,(-1,0,0,1,0,0)),(-13,(0,-1,0,0,0,0)),(100,(0,0,0,0,0,0))]
def typedRow243 : LPoly := [(10,(-1,0,0,1,0,0)),(-62,(0,-1,0,0,0,0)),(1,(0,0,0,-1,0,1)),(-1,(0,0,0,0,-1,0)),(309,(0,0,0,0,0,0)),(1,(0,0,0,1,0,-1))]
def typedRow244 : LPoly := [(1,(-1,-1,0,1,1,0)),(1,(-1,0,0,0,0,1)),(34,(-1,0,0,1,0,0)),(-1,(0,-1,0,-1,0,1)),(-133,(0,-1,0,0,0,0)),(-1,(0,-1,0,1,0,-1)),(8,(0,0,0,-1,0,1)),(-7,(0,0,0,0,-1,0)),(490,(0,0,0,0,0,0)),(8,(0,0,0,1,0,-1))]
def typedRow245 : LPoly := [(-1,(-1,-1,0,0,1,1)),(4,(-1,-1,0,1,1,0)),(6,(-1,0,0,0,0,1)),(45,(-1,0,0,1,0,0)),(-5,(0,-1,0,-1,0,1)),(-124,(0,-1,0,0,0,0)),(-5,(0,-1,0,1,0,-1)),(20,(0,0,0,-1,0,1)),(-14,(0,0,0,0,-1,0)),(368,(0,0,0,0,0,0)),(-1,(0,0,0,1,-1,-1)),(20,(0,0,0,1,0,-1)),(-1,(1,0,0,-1,-1,0))]
def typedRow246 : LPoly := [(-2,(-1,-1,0,0,1,1)),(4,(-1,-1,0,1,1,0)),(8,(-1,0,0,0,0,1)),(18,(-1,0,0,1,0,0)),(-6,(0,-1,0,-1,0,1)),(-37,(0,-1,0,0,0,0)),(-6,(0,-1,0,1,0,-1)),(16,(0,0,0,-1,0,1)),(-7,(0,0,0,0,-1,0)),(96,(0,0,0,0,0,0)),(-3,(0,0,0,1,-1,-1)),(16,(0,0,0,1,0,-1)),(-2,(1,0,0,-1,-1,0)),(1,(1,0,0,0,-1,-1))]
def SixDet23S3_1_3_4_6_7_8_9Val : UPoly := [(1,typedRow240),(2,typedRow241),(3,typedRow242),(4,typedRow243),(5,typedRow244),(6,typedRow245),(7,typedRow246)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet23S3_1_3_4_6_7_8_9 : detFuel 7 SixDet23M [1, 3, 4, 6, 7, 8, 9] 3 = SixDet23S3_1_3_4_6_7_8_9Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet23M [3, 4, 6, 7, 8, 9] 4)) (addUP (negUP (mulEntry (Entry.diag 3) (detFuel 6 SixDet23M [1, 4, 6, 7, 8, 9] 4))) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet23M [1, 3, 4, 7, 8, 9] 4))) ([]))) = SixDet23S3_1_3_4_6_7_8_9Val
  rw [SixDet23S4_3_4_6_7_8_9, SixDet23S4_1_4_6_7_8_9, SixDet23S4_1_3_4_7_8_9]
  all_goals decide +kernel

def typedRow247 : LPoly := [(-1,(-1,0,0,0,0,0))]
def typedRow248 : LPoly := [(-16,(-1,0,0,0,0,0))]
def typedRow249 : LPoly := [(-1,(-1,-1,0,0,0,0)),(-97,(-1,0,0,0,0,0)),(-1,(0,0,0,-1,0,0))]
def typedRow250 : LPoly := [(-10,(-1,-1,0,0,0,0)),(-1,(-1,-1,0,0,1,0)),(-1,(-1,0,0,-1,0,1)),(-280,(-1,0,0,0,0,0)),(-1,(-1,0,0,1,0,-1)),(-1,(-1,1,0,0,-1,0)),(1,(0,-1,0,-1,0,0)),(-10,(0,0,0,-1,0,0))]
def typedRow251 : LPoly := [(-33,(-1,-1,0,0,0,0)),(-6,(-1,-1,0,0,1,0)),(-7,(-1,0,0,-1,0,1)),(-1,(-1,0,0,0,-1,0)),(-396,(-1,0,0,0,0,0)),(-7,(-1,0,0,1,0,-1)),(-6,(-1,1,0,0,-1,0)),(6,(0,-1,0,-1,0,0)),(-1,(0,0,0,-1,-1,0)),(-34,(0,0,0,-1,0,0)),(-1,(0,0,0,0,0,-1)),(-1,(0,1,0,-1,-1,0))]
def typedRow252 : LPoly := [(-1,(-1,-1,0,-1,0,1)),(-1,(-1,-1,0,-1,1,1)),(-41,(-1,-1,0,0,0,0)),(-11,(-1,-1,0,0,1,0)),(-1,(-1,-1,0,1,0,-1)),(-12,(-1,0,0,-1,0,1)),(-4,(-1,0,0,0,-1,0)),(-251,(-1,0,0,0,0,0)),(-12,(-1,0,0,1,0,-1)),(-11,(-1,1,0,0,-1,0)),(-1,(-1,1,0,1,-1,-1)),(10,(0,-1,0,-1,0,0)),(1,(0,-1,0,0,0,-1)),(-3,(0,0,0,-1,-1,0)),(-45,(0,0,0,-1,0,0)),(1,(0,0,0,0,-1,-1)),(-6,(0,0,0,0,0,-1)),(-4,(0,1,0,-1,-1,0)),(1,(0,1,0,0,-1,-1))]
def typedRow253 : LPoly := [(-2,(-1,-1,0,-1,0,1)),(-2,(-1,-1,0,-1,1,1)),(-15,(-1,-1,0,0,0,0)),(-6,(-1,-1,0,0,1,0)),(-2,(-1,-1,0,1,0,-1)),(-4,(-1,0,0,-1,0,1)),(-3,(-1,0,0,0,-1,0)),(-53,(-1,0,0,0,0,0)),(-1,(-1,0,0,1,-1,-1)),(-4,(-1,0,0,1,0,-1)),(-6,(-1,1,0,0,-1,0)),(-2,(-1,1,0,1,-1,-1)),(4,(0,-1,0,-1,0,0)),(2,(0,-1,0,0,0,-1)),(-2,(0,0,0,-1,-1,0)),(-18,(0,0,0,-1,0,0)),(2,(0,0,0,0,-1,-1)),(-8,(0,0,0,0,0,-1)),(-4,(0,1,0,-1,-1,0)),(2,(0,1,0,0,-1,-1))]
def SixDet23S3_1_3_5_6_7_8_9Val : UPoly := [(1,typedRow247),(2,typedRow248),(3,typedRow249),(4,typedRow250),(5,typedRow251),(6,typedRow252),(7,typedRow253)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet23S3_1_3_5_6_7_8_9 : detFuel 7 SixDet23M [1, 3, 5, 6, 7, 8, 9] 3 = SixDet23S3_1_3_5_6_7_8_9Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet23M [3, 5, 6, 7, 8, 9] 4)) (addUP (negUP (mulEntry (Entry.diag 3) (detFuel 6 SixDet23M [1, 5, 6, 7, 8, 9] 4))) (addUP (mulEntry (Entry.off (0, 1, 0, 0, 0, 0)) (detFuel 6 SixDet23M [1, 3, 6, 7, 8, 9] 4)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet23M [1, 3, 5, 7, 8, 9] 4))) ([])))) = SixDet23S3_1_3_5_6_7_8_9Val
  rw [SixDet23S4_3_5_6_7_8_9, SixDet23S4_1_5_6_7_8_9, SixDet23S4_1_3_6_7_8_9, SixDet23S4_1_3_5_7_8_9]
  all_goals decide +kernel

def typedRow254 : LPoly := [(1,(0,0,0,0,0,0))]
def typedRow255 : LPoly := [(17,(0,0,0,0,0,0)),(-1,(0,1,0,0,0,0))]
def typedRow256 : LPoly := [(111,(0,0,0,0,0,0)),(-12,(0,1,0,0,0,0))]
def typedRow257 : LPoly := [(1,(-1,0,0,1,0,0)),(-1,(-1,1,0,1,0,0)),(1,(0,-1,0,0,1,0)),(1,(0,0,0,-1,0,1)),(351,(0,0,0,0,0,0)),(-1,(0,0,0,0,1,0)),(1,(0,0,0,1,0,-1)),(1,(0,1,0,0,-1,0)),(-52,(0,1,0,0,0,0)),(1,(1,0,0,-1,0,0))]
def typedRow258 : LPoly := [(7,(-1,0,0,1,0,0)),(1,(-1,0,0,1,1,0)),(-6,(-1,1,0,1,0,0)),(7,(0,-1,0,0,1,0)),(8,(0,0,0,-1,0,1)),(553,(0,0,0,0,0,0)),(-6,(0,0,0,0,1,0)),(8,(0,0,0,1,0,-1)),(-1,(0,1,0,-1,0,1)),(7,(0,1,0,0,-1,0)),(-100,(0,1,0,0,0,0)),(-1,(0,1,0,1,0,-1)),(7,(1,0,0,-1,0,0))]
def typedRow259 : LPoly := [(1,(-1,-1,0,1,1,0)),(1,(-1,0,0,0,0,1)),(-1,(-1,0,0,0,1,1)),(14,(-1,0,0,1,0,0)),(2,(-1,0,0,1,1,0)),(-1,(-1,1,0,0,0,1)),(-10,(-1,1,0,1,0,0)),(1,(0,-1,0,-1,1,1)),(14,(0,-1,0,0,1,0)),(19,(0,0,0,-1,0,1)),(-1,(0,0,0,-1,1,1)),(395,(0,0,0,0,0,0)),(-10,(0,0,0,0,1,0)),(19,(0,0,0,1,0,-1)),(-4,(0,1,0,-1,0,1)),(14,(0,1,0,0,-1,0)),(-83,(0,1,0,0,0,0)),(1,(0,1,0,1,-1,-1)),(-4,(0,1,0,1,0,-1)),(14,(1,0,0,-1,0,0))]
def typedRow260 : LPoly := [(1,(1,0,0,0,0,-1)),(1,(1,1,0,-1,-1,0))]
def typedRow261 : LPoly := (typedRow259++typedRow260)
def typedRow262 : LPoly := [(-1,(-1,-1,0,0,1,1)),(2,(-1,-1,0,1,1,0)),(3,(-1,0,0,0,0,1)),(-1,(-1,0,0,0,1,1)),(7,(-1,0,0,1,0,0)),(-2,(-1,1,0,0,0,1)),(-4,(-1,1,0,1,0,0)),(3,(0,-1,0,-1,1,1)),(7,(0,-1,0,0,1,0)),(12,(0,0,0,-1,0,1)),(-2,(0,0,0,-1,1,1)),(94,(0,0,0,0,0,0)),(-4,(0,0,0,0,1,0)),(12,(0,0,0,1,0,-1)),(-4,(0,1,0,-1,0,1)),(7,(0,1,0,0,-1,0)),(-22,(0,1,0,0,0,0)),(3,(0,1,0,1,-1,-1)),(-4,(0,1,0,1,0,-1)),(7,(1,0,0,-1,0,0))]
def typedRow263 : LPoly := [(3,(1,0,0,0,0,-1)),(2,(1,1,0,-1,-1,0)),(-1,(1,1,0,0,-1,-1))]
def typedRow264 : LPoly := (typedRow262++typedRow263)
def SixDet23S3_1_4_5_6_7_8_9Val : UPoly := [(1,typedRow254),(2,typedRow255),(3,typedRow256),(4,typedRow257),(5,typedRow258),(6,typedRow261),(7,typedRow264)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet23S3_1_4_5_6_7_8_9 : detFuel 7 SixDet23M [1, 4, 5, 6, 7, 8, 9] 3 = SixDet23S3_1_4_5_6_7_8_9Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet23M [4, 5, 6, 7, 8, 9] 4)) (addUP (mulEntry (Entry.off (0, 1, 0, 0, 0, 0)) (detFuel 6 SixDet23M [1, 4, 6, 7, 8, 9] 4)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet23M [1, 4, 5, 7, 8, 9] 4))) ([]))) = SixDet23S3_1_4_5_6_7_8_9Val
  rw [SixDet23S4_4_5_6_7_8_9, SixDet23S4_1_4_6_7_8_9, SixDet23S4_1_4_5_7_8_9]
  all_goals decide +kernel

def typedRow265 : LPoly := [(-1,(0,0,-1,0,0,0))]
def typedRow266 : LPoly := [(-17,(0,0,-1,0,0,0)),(1,(0,0,0,0,0,0))]
def typedRow267 : LPoly := [(-112,(0,0,-1,0,0,0)),(13,(0,0,0,0,0,0))]
def typedRow268 : LPoly := [(-1,(-1,0,-1,1,0,0)),(1,(0,-1,0,0,1,0)),(-1,(0,0,-1,-1,0,1)),(-362,(0,0,-1,0,0,0)),(-1,(0,0,-1,1,0,-1)),(60,(0,0,0,0,0,0)),(-1,(1,0,-1,-1,0,0))]
def typedRow269 : LPoly := [(-7,(-1,0,-1,1,0,0)),(1,(-1,0,0,1,0,0)),(7,(0,-1,0,0,1,0)),(-8,(0,0,-1,-1,0,1)),(-594,(0,0,-1,0,0,0)),(-8,(0,0,-1,1,0,-1)),(1,(0,0,0,-1,0,1)),(119,(0,0,0,0,0,0)),(1,(0,0,0,1,0,-1)),(-7,(1,0,-1,-1,0,0)),(1,(1,0,0,-1,0,0))]
def typedRow270 : LPoly := [(1,(-1,-1,0,1,1,0)),(-1,(-1,0,-1,0,0,1)),(-15,(-1,0,-1,1,0,0)),(4,(-1,0,0,1,0,0)),(1,(0,-1,0,-1,1,1)),(14,(0,-1,0,0,1,0)),(-19,(0,0,-1,-1,0,1)),(-455,(0,0,-1,0,0,0)),(-19,(0,0,-1,1,0,-1)),(4,(0,0,0,-1,0,1)),(96,(0,0,0,0,0,0)),(4,(0,0,0,1,0,-1)),(-15,(1,0,-1,-1,0,0)),(-1,(1,0,-1,0,0,-1)),(4,(1,0,0,-1,0,0))]
def typedRow271 : LPoly := [(-1,(-1,-1,0,0,1,1)),(2,(-1,-1,0,1,1,0)),(-3,(-1,0,-1,0,0,1)),(-9,(-1,0,-1,1,0,0)),(1,(-1,0,0,0,0,1)),(3,(-1,0,0,1,0,0)),(3,(0,-1,0,-1,1,1)),(7,(0,-1,0,0,1,0)),(-12,(0,0,-1,-1,0,1)),(-122,(0,0,-1,0,0,0)),(-12,(0,0,-1,1,0,-1)),(2,(0,0,0,-1,0,1)),(24,(0,0,0,0,0,0)),(2,(0,0,0,1,0,-1)),(-9,(1,0,-1,-1,0,0)),(-3,(1,0,-1,0,0,-1)),(3,(1,0,0,-1,0,0)),(1,(1,0,0,0,0,-1))]
def SixDet23S3_2_3_4_5_7_8_9Val : UPoly := [(1,typedRow265),(2,typedRow266),(3,typedRow267),(4,typedRow268),(5,typedRow269),(6,typedRow270),(7,typedRow271)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet23S3_2_3_4_5_7_8_9 : detFuel 7 SixDet23M [2, 3, 4, 5, 7, 8, 9] 3 = SixDet23S3_2_3_4_5_7_8_9Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet23M [3, 4, 5, 7, 8, 9] 4)) (addUP (negUP (mulEntry (Entry.diag 3) (detFuel 6 SixDet23M [2, 4, 5, 7, 8, 9] 4))) (addUP (negUP (mulEntry (Entry.off (0, 1, 0, 0, 0, 0)) (detFuel 6 SixDet23M [2, 3, 4, 7, 8, 9] 4))) ([]))) = SixDet23S3_2_3_4_5_7_8_9Val
  rw [SixDet23S4_3_4_5_7_8_9, SixDet23S4_2_4_5_7_8_9, SixDet23S4_2_3_4_7_8_9]
  all_goals decide +kernel

def typedRow272 : LPoly := [(1,(0,0,0,0,0,0))]
def typedRow273 : LPoly := [(-1,(0,0,-1,0,0,0)),(17,(0,0,0,0,0,0))]
def typedRow274 : LPoly := [(-13,(0,0,-1,0,0,0)),(111,(0,0,0,0,0,0))]
def typedRow275 : LPoly := [(1,(-1,0,0,1,0,0)),(1,(0,-1,0,0,1,0)),(-60,(0,0,-1,0,0,0)),(1,(0,0,0,-1,0,1)),(351,(0,0,0,0,0,0)),(1,(0,0,0,1,0,-1)),(-1,(0,1,-1,0,-1,0)),(1,(0,1,0,0,-1,0)),(1,(1,0,0,-1,0,0))]
def typedRow276 : LPoly := [(-1,(-1,0,-1,1,0,0)),(7,(-1,0,0,1,0,0)),(7,(0,-1,0,0,1,0)),(-1,(0,0,-1,-1,0,1)),(-119,(0,0,-1,0,0,0)),(-1,(0,0,-1,1,0,-1)),(8,(0,0,0,-1,0,1)),(553,(0,0,0,0,0,0)),(8,(0,0,0,1,0,-1)),(-7,(0,1,-1,0,-1,0)),(7,(0,1,0,0,-1,0)),(-1,(1,0,-1,-1,0,0)),(7,(1,0,0,-1,0,0))]
def typedRow277 : LPoly := [(1,(-1,-1,0,1,1,0)),(-4,(-1,0,-1,1,0,0)),(1,(-1,0,0,0,0,1)),(14,(-1,0,0,1,0,0)),(1,(0,-1,0,-1,1,1)),(14,(0,-1,0,0,1,0)),(-4,(0,0,-1,-1,0,1)),(-96,(0,0,-1,0,0,0)),(-4,(0,0,-1,1,0,-1)),(19,(0,0,0,-1,0,1)),(395,(0,0,0,0,0,0)),(19,(0,0,0,1,0,-1)),(-14,(0,1,-1,0,-1,0)),(-1,(0,1,-1,1,-1,-1)),(14,(0,1,0,0,-1,0)),(1,(0,1,0,1,-1,-1)),(-4,(1,0,-1,-1,0,0)),(14,(1,0,0,-1,0,0)),(1,(1,0,0,0,0,-1)),(-1,(1,1,-1,-1,-1,0))]
def typedRow278 : LPoly := [(1,(1,1,0,-1,-1,0))]
def typedRow279 : LPoly := (typedRow277++typedRow278)
def typedRow280 : LPoly := [(-1,(-1,-1,0,0,1,1)),(2,(-1,-1,0,1,1,0)),(-1,(-1,0,-1,0,0,1)),(-3,(-1,0,-1,1,0,0)),(3,(-1,0,0,0,0,1)),(7,(-1,0,0,1,0,0)),(3,(0,-1,0,-1,1,1)),(7,(0,-1,0,0,1,0)),(-2,(0,0,-1,-1,0,1)),(-24,(0,0,-1,0,0,0)),(-2,(0,0,-1,1,0,-1)),(12,(0,0,0,-1,0,1)),(94,(0,0,0,0,0,0)),(12,(0,0,0,1,0,-1)),(-7,(0,1,-1,0,-1,0)),(-3,(0,1,-1,1,-1,-1)),(7,(0,1,0,0,-1,0)),(3,(0,1,0,1,-1,-1)),(-3,(1,0,-1,-1,0,0)),(-1,(1,0,-1,0,0,-1))]
def typedRow281 : LPoly := [(7,(1,0,0,-1,0,0)),(3,(1,0,0,0,0,-1)),(-2,(1,1,-1,-1,-1,0)),(1,(1,1,-1,0,-1,-1)),(2,(1,1,0,-1,-1,0)),(-1,(1,1,0,0,-1,-1))]
def typedRow282 : LPoly := (typedRow280++typedRow281)
def SixDet23S3_2_4_5_6_7_8_9Val : UPoly := [(1,typedRow272),(2,typedRow273),(3,typedRow274),(4,typedRow275),(5,typedRow276),(6,typedRow279),(7,typedRow282)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet23S3_2_4_5_6_7_8_9 : detFuel 7 SixDet23M [2, 4, 5, 6, 7, 8, 9] 3 = SixDet23S3_2_4_5_6_7_8_9Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet23M [4, 5, 6, 7, 8, 9] 4)) (addUP (mulEntry (Entry.off (0, 1, 0, 0, 0, 0)) (detFuel 6 SixDet23M [2, 4, 6, 7, 8, 9] 4)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet23M [2, 4, 5, 7, 8, 9] 4))) ([]))) = SixDet23S3_2_4_5_6_7_8_9Val
  rw [SixDet23S4_4_5_6_7_8_9, SixDet23S4_2_4_6_7_8_9, SixDet23S4_2_4_5_7_8_9]
  all_goals decide +kernel

def typedRow283 : LPoly := [(1,(0,0,0,0,0,0))]
def typedRow284 : LPoly := [(20,(0,0,0,0,0,0))]
def typedRow285 : LPoly := [(160,(0,0,0,0,0,0))]
def typedRow286 : LPoly := [(1,(-1,0,0,1,0,0)),(1,(0,-1,0,0,1,0)),(1,(0,0,0,-1,0,1)),(658,(0,0,0,0,0,0)),(1,(0,0,0,1,0,-1)),(1,(0,1,0,0,-1,0)),(1,(1,0,0,-1,0,0))]
def typedRow287 : LPoly := [(10,(-1,0,0,1,0,0)),(9,(0,-1,0,0,1,0)),(11,(0,0,0,-1,0,1)),(1484,(0,0,0,0,0,0)),(11,(0,0,0,1,0,-1)),(9,(0,1,0,0,-1,0)),(10,(1,0,0,-1,0,0))]
def typedRow288 : LPoly := [(1,(-1,-1,0,1,1,0)),(1,(-1,0,0,0,0,1)),(34,(-1,0,0,1,0,0)),(1,(0,-1,0,-1,1,1)),(28,(0,-1,0,0,1,0)),(41,(0,0,0,-1,0,1)),(1802,(0,0,0,0,0,0)),(41,(0,0,0,1,0,-1)),(28,(0,1,0,0,-1,0)),(1,(0,1,0,1,-1,-1)),(34,(1,0,0,-1,0,0)),(1,(1,0,0,0,0,-1)),(1,(1,1,0,-1,-1,0))]
def typedRow289 : LPoly := [(-1,(-1,-1,0,0,1,1)),(4,(-1,-1,0,1,1,0)),(6,(-1,0,0,0,0,1)),(45,(-1,0,0,1,0,0)),(5,(0,-1,0,-1,1,1)),(35,(0,-1,0,0,1,0)),(60,(0,0,0,-1,0,1)),(1059,(0,0,0,0,0,0)),(60,(0,0,0,1,0,-1)),(35,(0,1,0,0,-1,0)),(5,(0,1,0,1,-1,-1)),(45,(1,0,0,-1,0,0)),(6,(1,0,0,0,0,-1)),(4,(1,1,0,-1,-1,0)),(-1,(1,1,0,0,-1,-1))]
def typedRow290 : LPoly := [(-2,(-1,-1,0,0,1,1)),(4,(-1,-1,0,1,1,0)),(8,(-1,0,0,0,0,1)),(18,(-1,0,0,1,0,0)),(6,(0,-1,0,-1,1,1)),(14,(0,-1,0,0,1,0)),(28,(0,0,0,-1,0,1)),(221,(0,0,0,0,0,0)),(28,(0,0,0,1,0,-1)),(14,(0,1,0,0,-1,0)),(6,(0,1,0,1,-1,-1)),(18,(1,0,0,-1,0,0)),(8,(1,0,0,0,0,-1)),(4,(1,1,0,-1,-1,0)),(-2,(1,1,0,0,-1,-1))]
def SixDet23S3_3_4_5_6_7_8_9Val : UPoly := [(0,typedRow283),(1,typedRow284),(2,typedRow285),(3,typedRow286),(4,typedRow287),(5,typedRow288),(6,typedRow289),(7,typedRow290)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet23S3_3_4_5_6_7_8_9 : detFuel 7 SixDet23M [3, 4, 5, 6, 7, 8, 9] 3 = SixDet23S3_3_4_5_6_7_8_9Val := by
  change addUP (mulEntry (Entry.diag 3) (detFuel 6 SixDet23M [4, 5, 6, 7, 8, 9] 4)) (addUP (mulEntry (Entry.off (0, 1, 0, 0, 0, 0)) (detFuel 6 SixDet23M [3, 4, 6, 7, 8, 9] 4)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet23M [3, 4, 5, 7, 8, 9] 4))) ([]))) = SixDet23S3_3_4_5_6_7_8_9Val
  rw [SixDet23S4_4_5_6_7_8_9, SixDet23S4_3_4_6_7_8_9, SixDet23S4_3_4_5_7_8_9]
  all_goals decide +kernel

def typedRow291 : LPoly := [(1,(0,0,0,0,0,0))]
def typedRow292 : LPoly := [(-1,(0,-1,0,0,0,0)),(16,(0,0,0,0,0,0))]
def typedRow293 : LPoly := [(-12,(0,-1,0,0,0,0)),(99,(0,0,0,0,0,0))]
def typedRow294 : LPoly := [(-1,(0,-1,-1,0,0,0)),(-52,(0,-1,0,0,0,0)),(1,(0,0,-1,0,0,0)),(1,(0,0,0,-1,0,1)),(-1,(0,0,0,0,-1,0)),(298,(0,0,0,0,0,0)),(1,(0,0,0,1,0,-1)),(1,(0,0,1,0,0,0))]
def typedRow295 : LPoly := [(-8,(0,-1,-1,0,0,0)),(-1,(0,-1,0,-1,0,1)),(-99,(0,-1,0,0,0,0)),(-1,(0,-1,0,1,0,-1)),(1,(0,0,-1,0,-1,0)),(8,(0,0,-1,0,0,0)),(8,(0,0,0,-1,0,1)),(-6,(0,0,0,0,-1,0)),(449,(0,0,0,0,0,0)),(8,(0,0,0,1,0,-1)),(8,(0,0,1,0,0,0))]
def typedRow296 : LPoly := [(-18,(0,-1,-1,0,0,0)),(-4,(0,-1,0,-1,0,1)),(-79,(0,-1,0,0,0,0)),(-4,(0,-1,0,1,0,-1)),(4,(0,0,-1,0,-1,0)),(18,(0,0,-1,0,0,0)),(18,(0,0,0,-1,0,1)),(-11,(0,0,0,0,-1,0)),(310,(0,0,0,0,0,0)),(-1,(0,0,0,1,-1,-1)),(18,(0,0,0,1,0,-1)),(18,(0,0,1,0,0,0))]
def typedRow297 : LPoly := [(-1,(0,-1,-1,-1,0,1)),(-10,(0,-1,-1,0,0,0)),(-1,(0,-1,-1,1,0,-1)),(-3,(0,-1,0,-1,0,1)),(-20,(0,-1,0,0,0,0)),(-3,(0,-1,0,1,0,-1)),(1,(0,0,-1,-1,0,1)),(3,(0,0,-1,0,-1,0)),(10,(0,0,-1,0,0,0)),(1,(0,0,-1,1,-1,-1)),(1,(0,0,-1,1,0,-1)),(10,(0,0,0,-1,0,1)),(-6,(0,0,0,0,-1,0)),(75,(0,0,0,0,0,0)),(-2,(0,0,0,1,-1,-1)),(10,(0,0,0,1,0,-1)),(1,(0,0,1,-1,0,1)),(10,(0,0,1,0,0,0)),(1,(0,0,1,1,0,-1))]
def SixDet23S2_0_1_2_3_6_7_8_9Val : UPoly := [(2,typedRow291),(3,typedRow292),(4,typedRow293),(5,typedRow294),(6,typedRow295),(7,typedRow296),(8,typedRow297)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet23S2_0_1_2_3_6_7_8_9 : detFuel 8 SixDet23M [0, 1, 2, 3, 6, 7, 8, 9] 2 = SixDet23S2_0_1_2_3_6_7_8_9Val := by
  change addUP (mulEntry (Entry.diag 2) (detFuel 7 SixDet23M [0, 1, 3, 6, 7, 8, 9] 3)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 7 SixDet23M [0, 1, 2, 6, 7, 8, 9] 3))) (addUP (mulEntry (Entry.off (0, 0, 1, 0, 0, 0)) (detFuel 7 SixDet23M [0, 1, 2, 3, 7, 8, 9] 3)) ([]))) = SixDet23S2_0_1_2_3_6_7_8_9Val
  rw [SixDet23S3_0_1_3_6_7_8_9, SixDet23S3_0_1_2_6_7_8_9, SixDet23S3_0_1_2_3_7_8_9]
  all_goals decide +kernel

def typedRow298 : LPoly := [(-1,(0,0,0,0,0,0))]
def typedRow299 : LPoly := [(-16,(0,0,0,0,0,0)),(1,(0,1,0,0,0,0))]
def typedRow300 : LPoly := [(-98,(0,0,0,0,0,0)),(12,(0,1,0,0,0,0))]
def typedRow301 : LPoly := [(-1,(0,-1,0,0,1,0)),(-1,(0,0,0,-1,0,1)),(-291,(0,0,0,0,0,0)),(1,(0,0,0,0,1,0)),(-1,(0,0,0,1,0,-1)),(-1,(0,1,0,0,-1,0)),(52,(0,1,0,0,0,0)),(1,(0,1,1,0,0,0))]
def typedRow302 : LPoly := [(-6,(0,-1,0,0,1,0)),(-7,(0,0,0,-1,0,1)),(-435,(0,0,0,0,0,0)),(6,(0,0,0,0,1,0)),(-7,(0,0,0,1,0,-1)),(-1,(0,0,1,0,1,0)),(1,(0,1,0,-1,0,1)),(-6,(0,1,0,0,-1,0)),(99,(0,1,0,0,0,0)),(1,(0,1,0,1,0,-1)),(8,(0,1,1,0,0,0))]
def typedRow303 : LPoly := [(-1,(0,-1,0,-1,1,1)),(-11,(0,-1,0,0,1,0)),(-14,(0,0,0,-1,0,1)),(1,(0,0,0,-1,1,1)),(-303,(0,0,0,0,0,0)),(11,(0,0,0,0,1,0)),(-14,(0,0,0,1,0,-1)),(-4,(0,0,1,0,1,0)),(4,(0,1,0,-1,0,1)),(-11,(0,1,0,0,-1,0)),(79,(0,1,0,0,0,0)),(-1,(0,1,0,1,-1,-1)),(4,(0,1,0,1,0,-1)),(18,(0,1,1,0,0,0))]
def typedRow304 : LPoly := [(-2,(0,-1,0,-1,1,1)),(-6,(0,-1,0,0,1,0)),(-8,(0,0,0,-1,0,1)),(2,(0,0,0,-1,1,1)),(-74,(0,0,0,0,0,0)),(6,(0,0,0,0,1,0)),(-8,(0,0,0,1,0,-1)),(-1,(0,0,1,-1,1,1)),(-3,(0,0,1,0,1,0)),(3,(0,1,0,-1,0,1)),(-6,(0,1,0,0,-1,0)),(20,(0,1,0,0,0,0)),(-2,(0,1,0,1,-1,-1)),(3,(0,1,0,1,0,-1)),(1,(0,1,1,-1,0,1)),(10,(0,1,1,0,0,0)),(1,(0,1,1,1,0,-1))]
def SixDet23S2_0_1_2_5_6_7_8_9Val : UPoly := [(2,typedRow298),(3,typedRow299),(4,typedRow300),(5,typedRow301),(6,typedRow302),(7,typedRow303),(8,typedRow304)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet23S2_0_1_2_5_6_7_8_9 : detFuel 8 SixDet23M [0, 1, 2, 5, 6, 7, 8, 9] 2 = SixDet23S2_0_1_2_5_6_7_8_9Val := by
  change addUP (mulEntry (Entry.diag 2) (detFuel 7 SixDet23M [0, 1, 5, 6, 7, 8, 9] 3)) (addUP (mulEntry (Entry.off (0, 0, 1, 0, 0, 0)) (detFuel 7 SixDet23M [0, 1, 2, 5, 7, 8, 9] 3)) ([])) = SixDet23S2_0_1_2_5_6_7_8_9Val
  rw [SixDet23S3_0_1_5_6_7_8_9, SixDet23S3_0_1_2_5_7_8_9]
  all_goals decide +kernel

def typedRow305 : LPoly := [(1,(1,0,0,0,0,0))]
def typedRow306 : LPoly := [(-1,(0,0,0,1,0,0)),(16,(1,0,0,0,0,0))]
def typedRow307 : LPoly := [(-12,(0,0,0,1,0,0)),(99,(1,0,0,0,0,0))]
def typedRow308 : LPoly := [(-1,(0,-1,0,1,1,0)),(-1,(0,0,0,0,0,1)),(-52,(0,0,0,1,0,0)),(1,(1,0,-1,0,0,0)),(1,(1,0,0,-1,0,1)),(298,(1,0,0,0,0,0)),(1,(1,0,0,1,0,-1)),(1,(1,0,1,0,0,0))]
def typedRow309 : LPoly := [(1,(0,-1,0,0,1,1)),(-6,(0,-1,0,1,1,0)),(-1,(0,0,-1,1,0,0)),(-8,(0,0,0,0,0,1)),(-99,(0,0,0,1,0,0)),(-1,(0,0,1,1,0,0)),(8,(1,0,-1,0,0,0)),(8,(1,0,0,-1,0,1)),(449,(1,0,0,0,0,0)),(8,(1,0,0,1,0,-1)),(8,(1,0,1,0,0,0))]
def typedRow310 : LPoly := [(4,(0,-1,0,0,1,1)),(-11,(0,-1,0,1,1,0)),(-1,(0,-1,1,1,1,0)),(-4,(0,0,-1,1,0,0)),(-18,(0,0,0,0,0,1)),(-79,(0,0,0,1,0,0)),(-4,(0,0,1,1,0,0)),(18,(1,0,-1,0,0,0)),(18,(1,0,0,-1,0,1)),(310,(1,0,0,0,0,0)),(18,(1,0,0,1,0,-1)),(18,(1,0,1,0,0,0))]
def typedRow311 : LPoly := [(3,(0,-1,0,0,1,1)),(-6,(0,-1,0,1,1,0)),(1,(0,-1,1,0,1,1)),(-2,(0,-1,1,1,1,0)),(-1,(0,0,-1,0,0,1)),(-3,(0,0,-1,1,0,0)),(-10,(0,0,0,0,0,1)),(-20,(0,0,0,1,0,0)),(-1,(0,0,1,0,0,1)),(-3,(0,0,1,1,0,0)),(1,(1,0,-1,-1,0,1)),(10,(1,0,-1,0,0,0)),(1,(1,0,-1,1,0,-1)),(10,(1,0,0,-1,0,1)),(75,(1,0,0,0,0,0)),(10,(1,0,0,1,0,-1)),(1,(1,0,1,-1,0,1)),(10,(1,0,1,0,0,0)),(1,(1,0,1,1,0,-1))]
def SixDet23S2_0_2_3_4_6_7_8_9Val : UPoly := [(2,typedRow305),(3,typedRow306),(4,typedRow307),(5,typedRow308),(6,typedRow309),(7,typedRow310),(8,typedRow311)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet23S2_0_2_3_4_6_7_8_9 : detFuel 8 SixDet23M [0, 2, 3, 4, 6, 7, 8, 9] 2 = SixDet23S2_0_2_3_4_6_7_8_9Val := by
  change addUP (negUP (mulEntry (Entry.diag 2) (detFuel 7 SixDet23M [0, 3, 4, 6, 7, 8, 9] 3))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 7 SixDet23M [0, 2, 4, 6, 7, 8, 9] 3)) (addUP (mulEntry (Entry.off (0, 0, 1, 0, 0, 0)) (detFuel 7 SixDet23M [0, 2, 3, 4, 7, 8, 9] 3)) ([]))) = SixDet23S2_0_2_3_4_6_7_8_9Val
  rw [SixDet23S3_0_3_4_6_7_8_9, SixDet23S3_0_2_4_6_7_8_9, SixDet23S3_0_2_3_4_7_8_9]
  all_goals decide +kernel

def typedRow312 : LPoly := [(1,(0,0,0,0,0,0))]
def typedRow313 : LPoly := [(19,(0,0,0,0,0,0))]
def typedRow314 : LPoly := [(143,(0,0,0,0,0,0))]
def typedRow315 : LPoly := [(1,(0,-1,0,0,1,0)),(1,(0,0,-1,0,0,0)),(1,(0,0,0,-1,0,1)),(547,(0,0,0,0,0,0)),(1,(0,0,0,1,0,-1)),(1,(0,0,1,0,0,0)),(1,(0,1,0,0,-1,0))]
def typedRow316 : LPoly := [(8,(0,-1,0,0,1,0)),(10,(0,0,-1,0,0,0)),(10,(0,0,0,-1,0,1)),(1133,(0,0,0,0,0,0)),(10,(0,0,0,1,0,-1)),(10,(0,0,1,0,0,0)),(8,(0,1,0,0,-1,0))]
def typedRow317 : LPoly := [(1,(0,-1,0,-1,1,1)),(22,(0,-1,0,0,1,0)),(1,(0,-1,1,0,1,0)),(32,(0,0,-1,0,0,0)),(32,(0,0,0,-1,0,1)),(1247,(0,0,0,0,0,0)),(32,(0,0,0,1,0,-1)),(32,(0,0,1,0,0,0)),(1,(0,1,-1,0,-1,0)),(22,(0,1,0,0,-1,0)),(1,(0,1,0,1,-1,-1))]
def typedRow318 : LPoly := [(4,(0,-1,0,-1,1,1)),(24,(0,-1,0,0,1,0)),(4,(0,-1,1,0,1,0)),(1,(0,0,-1,-1,0,1)),(38,(0,0,-1,0,0,0)),(1,(0,0,-1,1,0,-1)),(38,(0,0,0,-1,0,1)),(659,(0,0,0,0,0,0)),(38,(0,0,0,1,0,-1)),(1,(0,0,1,-1,0,1)),(38,(0,0,1,0,0,0)),(1,(0,0,1,1,0,-1)),(4,(0,1,-1,0,-1,0)),(24,(0,1,0,0,-1,0)),(4,(0,1,0,1,-1,-1))]
def typedRow319 : LPoly := [(3,(0,-1,0,-1,1,1)),(9,(0,-1,0,0,1,0)),(1,(0,-1,1,-1,1,1)),(3,(0,-1,1,0,1,0)),(1,(0,0,-1,-1,0,1)),(14,(0,0,-1,0,0,0)),(1,(0,0,-1,1,0,-1)),(14,(0,0,0,-1,0,1)),(125,(0,0,0,0,0,0)),(14,(0,0,0,1,0,-1)),(1,(0,0,1,-1,0,1)),(14,(0,0,1,0,0,0)),(1,(0,0,1,1,0,-1)),(3,(0,1,-1,0,-1,0)),(1,(0,1,-1,1,-1,-1)),(9,(0,1,0,0,-1,0)),(3,(0,1,0,1,-1,-1))]
def SixDet23S2_0_2_3_5_6_7_8_9Val : UPoly := [(1,typedRow312),(2,typedRow313),(3,typedRow314),(4,typedRow315),(5,typedRow316),(6,typedRow317),(7,typedRow318),(8,typedRow319)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet23S2_0_2_3_5_6_7_8_9 : detFuel 8 SixDet23M [0, 2, 3, 5, 6, 7, 8, 9] 2 = SixDet23S2_0_2_3_5_6_7_8_9Val := by
  change addUP (negUP (mulEntry (Entry.diag 2) (detFuel 7 SixDet23M [0, 3, 5, 6, 7, 8, 9] 3))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 7 SixDet23M [0, 2, 5, 6, 7, 8, 9] 3)) (addUP (mulEntry (Entry.off (0, 0, 1, 0, 0, 0)) (detFuel 7 SixDet23M [0, 2, 3, 5, 7, 8, 9] 3)) ([]))) = SixDet23S2_0_2_3_5_6_7_8_9Val
  rw [SixDet23S3_0_3_5_6_7_8_9, SixDet23S3_0_2_5_6_7_8_9, SixDet23S3_0_2_3_5_7_8_9]
  all_goals decide +kernel

def typedRow320 : LPoly := [(-1,(1,1,0,0,0,0))]
def typedRow321 : LPoly := [(1,(0,1,0,1,0,0)),(-12,(1,1,0,0,0,0))]
def typedRow322 : LPoly := [(-1,(0,0,0,1,1,0)),(8,(0,1,0,1,0,0)),(-1,(1,0,0,0,1,0)),(-52,(1,1,0,0,0,0)),(-1,(1,1,1,0,0,0))]
def typedRow323 : LPoly := [(1,(0,0,0,0,1,1)),(-5,(0,0,0,1,1,0)),(1,(0,0,1,1,1,0)),(1,(0,1,0,0,0,1)),(21,(0,1,0,1,0,0)),(1,(0,1,1,1,0,0)),(-6,(1,0,0,0,1,0)),(1,(1,0,1,0,1,0)),(-1,(1,1,0,-1,0,1)),(-99,(1,1,0,0,0,0)),(-1,(1,1,0,1,0,-1)),(-8,(1,1,1,0,0,0))]
def typedRow324 : LPoly := [(4,(0,0,0,0,1,1)),(-8,(0,0,0,1,1,0)),(-1,(0,0,1,0,1,1)),(4,(0,0,1,1,1,0)),(4,(0,1,0,0,0,1)),(20,(0,1,0,1,0,0)),(4,(0,1,1,1,0,0)),(-1,(1,0,0,-1,1,1)),(-11,(1,0,0,0,1,0)),(4,(1,0,1,0,1,0)),(-4,(1,1,0,-1,0,1)),(-79,(1,1,0,0,0,0)),(-4,(1,1,0,1,0,-1)),(-18,(1,1,1,0,0,0))]
def typedRow325 : LPoly := [(4,(0,0,0,0,1,1)),(-4,(0,0,0,1,1,0)),(-3,(0,0,1,0,1,1)),(4,(0,0,1,1,1,0)),(3,(0,1,0,0,0,1)),(5,(0,1,0,1,0,0)),(1,(0,1,1,0,0,1)),(3,(0,1,1,1,0,0)),(-2,(1,0,0,-1,1,1)),(-6,(1,0,0,0,1,0)),(1,(1,0,1,-1,1,1)),(3,(1,0,1,0,1,0)),(-3,(1,1,0,-1,0,1)),(-20,(1,1,0,0,0,0)),(-3,(1,1,0,1,0,-1)),(-1,(1,1,1,-1,0,1)),(-10,(1,1,1,0,0,0)),(-1,(1,1,1,1,0,-1))]
def SixDet23S2_0_2_4_5_6_7_8_9Val : UPoly := [(3,typedRow320),(4,typedRow321),(5,typedRow322),(6,typedRow323),(7,typedRow324),(8,typedRow325)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet23S2_0_2_4_5_6_7_8_9 : detFuel 8 SixDet23M [0, 2, 4, 5, 6, 7, 8, 9] 2 = SixDet23S2_0_2_4_5_6_7_8_9Val := by
  change addUP (negUP (mulEntry (Entry.diag 2) (detFuel 7 SixDet23M [0, 4, 5, 6, 7, 8, 9] 3))) (addUP (mulEntry (Entry.off (0, 0, 1, 0, 0, 0)) (detFuel 7 SixDet23M [0, 2, 4, 5, 7, 8, 9] 3)) ([])) = SixDet23S2_0_2_4_5_6_7_8_9Val
  rw [SixDet23S3_0_4_5_6_7_8_9, SixDet23S3_0_2_4_5_7_8_9]
  all_goals decide +kernel

def typedRow326 : LPoly := [(-1,(0,0,0,0,0,0))]
def typedRow327 : LPoly := [(1,(0,-1,0,0,0,0)),(-18,(0,0,0,0,0,0))]
def typedRow328 : LPoly := [(-1,(-1,0,0,1,0,0)),(15,(0,-1,0,0,0,0)),(-130,(0,0,0,0,0,0))]
def typedRow329 : LPoly := [(-12,(-1,0,0,1,0,0)),(1,(0,-1,-1,0,0,0)),(87,(0,-1,0,0,0,0)),(-1,(0,0,-1,0,0,0)),(-1,(0,0,0,-1,0,1)),(1,(0,0,0,0,-1,0)),(-483,(0,0,0,0,0,0)),(-1,(0,0,0,1,0,-1)),(-1,(0,0,1,0,0,0))]
def typedRow330 : LPoly := [(-1,(-1,-1,0,1,1,0)),(-1,(-1,0,0,0,0,1)),(-52,(-1,0,0,1,0,0)),(11,(0,-1,-1,0,0,0)),(1,(0,-1,0,-1,0,1)),(246,(0,-1,0,0,0,0)),(1,(0,-1,0,1,0,-1)),(-1,(0,0,-1,0,-1,0)),(-10,(0,0,-1,0,0,0)),(-10,(0,0,0,-1,0,1)),(9,(0,0,0,0,-1,0)),(-983,(0,0,0,0,0,0)),(-10,(0,0,0,1,0,-1)),(-10,(0,0,1,0,0,0))]
def typedRow331 : LPoly := [(1,(-1,-1,0,0,1,1)),(-6,(-1,-1,0,1,1,0)),(-1,(-1,0,-1,1,0,0)),(-8,(-1,0,0,0,0,1)),(-99,(-1,0,0,1,0,0)),(-1,(-1,0,1,1,0,0)),(41,(0,-1,-1,0,0,0)),(7,(0,-1,0,-1,0,1)),(349,(0,-1,0,0,0,0)),(7,(0,-1,0,1,0,-1)),(-7,(0,0,-1,0,-1,0)),(-33,(0,0,-1,0,0,0)),(-34,(0,0,0,-1,0,1)),(28,(0,0,0,0,-1,0)),(-1075,(0,0,0,0,0,0)),(1,(0,0,0,1,-1,-1)),(-34,(0,0,0,1,0,-1)),(-33,(0,0,1,0,0,0)),(1,(1,0,0,-1,-1,0))]
def typedRow332 : LPoly := [(4,(-1,-1,0,0,1,1)),(-11,(-1,-1,0,1,1,0)),(-1,(-1,-1,1,1,1,0)),(-4,(-1,0,-1,1,0,0)),(-18,(-1,0,0,0,0,1)),(-79,(-1,0,0,1,0,0)),(-4,(-1,0,1,1,0,0)),(1,(0,-1,-1,-1,0,1)),(59,(0,-1,-1,0,0,0)),(1,(0,-1,-1,1,0,-1)),(15,(0,-1,0,-1,0,1)),(226,(0,-1,0,0,0,0)),(15,(0,-1,0,1,0,-1)),(-1,(0,0,-1,-1,0,1)),(-14,(0,0,-1,0,-1,0)),(-41,(0,0,-1,0,0,0)),(-1,(0,0,-1,1,-1,-1)),(-1,(0,0,-1,1,0,-1)),(-46,(0,0,0,-1,0,1)),(35,(0,0,0,0,-1,0))]
def typedRow333 : LPoly := [(-570,(0,0,0,0,0,0)),(5,(0,0,0,1,-1,-1)),(-46,(0,0,0,1,0,-1)),(-1,(0,0,1,-1,0,1)),(-41,(0,0,1,0,0,0)),(-1,(0,0,1,1,0,-1)),(-1,(1,0,-1,-1,-1,0)),(4,(1,0,0,-1,-1,0)),(-1,(1,0,0,0,-1,-1))]
def typedRow334 : LPoly := (typedRow332++typedRow333)
def typedRow335 : LPoly := [(3,(-1,-1,0,0,1,1)),(-6,(-1,-1,0,1,1,0)),(1,(-1,-1,1,0,1,1)),(-2,(-1,-1,1,1,1,0)),(-1,(-1,0,-1,0,0,1)),(-3,(-1,0,-1,1,0,0)),(-10,(-1,0,0,0,0,1)),(-20,(-1,0,0,1,0,0)),(-1,(-1,0,1,0,0,1)),(-3,(-1,0,1,1,0,0)),(3,(0,-1,-1,-1,0,1)),(25,(0,-1,-1,0,0,0)),(3,(0,-1,-1,1,0,-1)),(9,(0,-1,0,-1,0,1)),(49,(0,-1,0,0,0,0)),(9,(0,-1,0,1,0,-1)),(-2,(0,0,-1,-1,0,1)),(-7,(0,0,-1,0,-1,0)),(-15,(0,0,-1,0,0,0)),(-3,(0,0,-1,1,-1,-1))]
def typedRow336 : LPoly := [(-2,(0,0,-1,1,0,-1)),(-20,(0,0,0,-1,0,1)),(14,(0,0,0,0,-1,0)),(-110,(0,0,0,0,0,0)),(6,(0,0,0,1,-1,-1)),(-20,(0,0,0,1,0,-1)),(-2,(0,0,1,-1,0,1)),(-15,(0,0,1,0,0,0)),(-2,(0,0,1,1,0,-1)),(-2,(1,0,-1,-1,-1,0)),(1,(1,0,-1,0,-1,-1)),(4,(1,0,0,-1,-1,0)),(-2,(1,0,0,0,-1,-1))]
def typedRow337 : LPoly := (typedRow335++typedRow336)
def SixDet23S2_1_2_3_4_6_7_8_9Val : UPoly := [(1,typedRow326),(2,typedRow327),(3,typedRow328),(4,typedRow329),(5,typedRow330),(6,typedRow331),(7,typedRow334),(8,typedRow337)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet23S2_1_2_3_4_6_7_8_9 : detFuel 8 SixDet23M [1, 2, 3, 4, 6, 7, 8, 9] 2 = SixDet23S2_1_2_3_4_6_7_8_9Val := by
  change addUP (negUP (mulEntry (Entry.diag 2) (detFuel 7 SixDet23M [1, 3, 4, 6, 7, 8, 9] 3))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 7 SixDet23M [1, 2, 4, 6, 7, 8, 9] 3)) (addUP (mulEntry (Entry.off (0, 0, 1, 0, 0, 0)) (detFuel 7 SixDet23M [1, 2, 3, 4, 7, 8, 9] 3)) ([]))) = SixDet23S2_1_2_3_4_6_7_8_9Val
  rw [SixDet23S3_1_3_4_6_7_8_9, SixDet23S3_1_2_4_6_7_8_9, SixDet23S3_1_2_3_4_7_8_9]
  all_goals decide +kernel

def typedRow338 : LPoly := [(1,(-1,0,0,0,0,0))]
def typedRow339 : LPoly := [(18,(-1,0,0,0,0,0))]
def typedRow340 : LPoly := [(1,(-1,-1,0,0,0,0)),(127,(-1,0,0,0,0,0)),(1,(0,0,0,-1,0,0))]
def typedRow341 : LPoly := [(12,(-1,-1,0,0,0,0)),(1,(-1,-1,0,0,1,0)),(1,(-1,0,-1,0,0,0)),(1,(-1,0,0,-1,0,1)),(448,(-1,0,0,0,0,0)),(1,(-1,0,0,1,0,-1)),(1,(-1,0,1,0,0,0)),(1,(-1,1,0,0,-1,0)),(-1,(0,-1,0,-1,0,0)),(12,(0,0,0,-1,0,0))]
def typedRow342 : LPoly := [(1,(-1,-1,-1,0,0,0)),(52,(-1,-1,0,0,0,0)),(8,(-1,-1,0,0,1,0)),(9,(-1,0,-1,0,0,0)),(9,(-1,0,0,-1,0,1)),(1,(-1,0,0,0,-1,0)),(835,(-1,0,0,0,0,0)),(9,(-1,0,0,1,0,-1)),(9,(-1,0,1,0,0,0)),(8,(-1,1,0,0,-1,0)),(-8,(0,-1,0,-1,0,0)),(1,(0,0,0,-1,-1,0)),(52,(0,0,0,-1,0,0)),(1,(0,0,0,0,0,-1)),(1,(0,1,0,-1,-1,0))]
def typedRow343 : LPoly := [(8,(-1,-1,-1,0,0,0)),(1,(-1,-1,0,-1,0,1)),(1,(-1,-1,0,-1,1,1)),(99,(-1,-1,0,0,0,0)),(22,(-1,-1,0,0,1,0)),(1,(-1,-1,0,1,0,-1)),(1,(-1,-1,1,0,1,0)),(-1,(-1,0,-1,0,-1,0)),(24,(-1,0,-1,0,0,0)),(24,(-1,0,0,-1,0,1)),(6,(-1,0,0,0,-1,0)),(798,(-1,0,0,0,0,0)),(24,(-1,0,0,1,0,-1)),(24,(-1,0,1,0,0,0)),(1,(-1,1,-1,0,-1,0)),(22,(-1,1,0,0,-1,0)),(1,(-1,1,0,1,-1,-1)),(-1,(0,-1,-1,-1,0,0)),(-21,(0,-1,0,-1,0,0)),(-1,(0,-1,0,0,0,-1))]
def typedRow344 : LPoly := [(-1,(0,0,-1,-1,-1,0)),(1,(0,0,-1,-1,0,0)),(5,(0,0,0,-1,-1,0)),(99,(0,0,0,-1,0,0)),(-1,(0,0,0,0,-1,-1)),(8,(0,0,0,0,0,-1)),(1,(0,0,1,-1,0,0)),(6,(0,1,0,-1,-1,0)),(-1,(0,1,0,0,-1,-1))]
def typedRow345 : LPoly := (typedRow343++typedRow344)
def typedRow346 : LPoly := [(18,(-1,-1,-1,0,0,0)),(4,(-1,-1,0,-1,0,1)),(4,(-1,-1,0,-1,1,1)),(79,(-1,-1,0,0,0,0)),(24,(-1,-1,0,0,1,0)),(4,(-1,-1,0,1,0,-1)),(4,(-1,-1,1,0,1,0)),(1,(-1,0,-1,-1,0,1)),(-4,(-1,0,-1,0,-1,0)),(20,(-1,0,-1,0,0,0)),(1,(-1,0,-1,1,0,-1)),(20,(-1,0,0,-1,0,1)),(11,(-1,0,0,0,-1,0)),(349,(-1,0,0,0,0,0)),(1,(-1,0,0,1,-1,-1)),(20,(-1,0,0,1,0,-1)),(1,(-1,0,1,-1,0,1)),(20,(-1,0,1,0,0,0)),(1,(-1,0,1,1,0,-1)),(4,(-1,1,-1,0,-1,0))]
def typedRow347 : LPoly := [(24,(-1,1,0,0,-1,0)),(4,(-1,1,0,1,-1,-1)),(-4,(0,-1,-1,-1,0,0)),(-20,(0,-1,0,-1,0,0)),(-4,(0,-1,0,0,0,-1)),(-4,(0,0,-1,-1,-1,0)),(4,(0,0,-1,-1,0,0)),(1,(0,0,-1,0,-1,-1)),(8,(0,0,0,-1,-1,0)),(79,(0,0,0,-1,0,0)),(-4,(0,0,0,0,-1,-1)),(18,(0,0,0,0,0,-1)),(4,(0,0,1,-1,0,0)),(1,(0,1,-1,-1,-1,0)),(11,(0,1,0,-1,-1,0)),(-4,(0,1,0,0,-1,-1))]
def typedRow348 : LPoly := (typedRow346++typedRow347)
def typedRow349 : LPoly := [(1,(-1,-1,-1,-1,0,1)),(10,(-1,-1,-1,0,0,0)),(1,(-1,-1,-1,1,0,-1)),(3,(-1,-1,0,-1,0,1)),(3,(-1,-1,0,-1,1,1)),(20,(-1,-1,0,0,0,0)),(9,(-1,-1,0,0,1,0)),(3,(-1,-1,0,1,0,-1)),(1,(-1,-1,1,-1,1,1)),(3,(-1,-1,1,0,1,0)),(-3,(-1,0,-1,0,-1,0)),(4,(-1,0,-1,0,0,0)),(-1,(-1,0,-1,1,-1,-1)),(4,(-1,0,0,-1,0,1)),(6,(-1,0,0,0,-1,0)),(50,(-1,0,0,0,0,0)),(2,(-1,0,0,1,-1,-1)),(4,(-1,0,0,1,0,-1)),(4,(-1,0,1,0,0,0)),(3,(-1,1,-1,0,-1,0))]
def typedRow350 : LPoly := [(1,(-1,1,-1,1,-1,-1)),(9,(-1,1,0,0,-1,0)),(3,(-1,1,0,1,-1,-1)),(-3,(0,-1,-1,-1,0,0)),(-1,(0,-1,-1,0,0,-1)),(-5,(0,-1,0,-1,0,0)),(-3,(0,-1,0,0,0,-1)),(-4,(0,0,-1,-1,-1,0)),(3,(0,0,-1,-1,0,0)),(3,(0,0,-1,0,-1,-1)),(1,(0,0,-1,0,0,-1)),(4,(0,0,0,-1,-1,0)),(20,(0,0,0,-1,0,0)),(-4,(0,0,0,0,-1,-1)),(10,(0,0,0,0,0,-1)),(3,(0,0,1,-1,0,0)),(1,(0,0,1,0,0,-1)),(2,(0,1,-1,-1,-1,0)),(-1,(0,1,-1,0,-1,-1)),(6,(0,1,0,-1,-1,0))]
def typedRow351 : LPoly := [(-3,(0,1,0,0,-1,-1))]
def typedRow352 : LPoly := (typedRow349++(typedRow350++typedRow351))
def SixDet23S2_1_2_3_5_6_7_8_9Val : UPoly := [(1,typedRow338),(2,typedRow339),(3,typedRow340),(4,typedRow341),(5,typedRow342),(6,typedRow345),(7,typedRow348),(8,typedRow352)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet23S2_1_2_3_5_6_7_8_9 : detFuel 8 SixDet23M [1, 2, 3, 5, 6, 7, 8, 9] 2 = SixDet23S2_1_2_3_5_6_7_8_9Val := by
  change addUP (negUP (mulEntry (Entry.diag 2) (detFuel 7 SixDet23M [1, 3, 5, 6, 7, 8, 9] 3))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 7 SixDet23M [1, 2, 5, 6, 7, 8, 9] 3)) (addUP (mulEntry (Entry.off (0, 0, 1, 0, 0, 0)) (detFuel 7 SixDet23M [1, 2, 3, 5, 7, 8, 9] 3)) ([]))) = SixDet23S2_1_2_3_5_6_7_8_9Val
  rw [SixDet23S3_1_3_5_6_7_8_9, SixDet23S3_1_2_5_6_7_8_9, SixDet23S3_1_2_3_5_7_8_9]
  all_goals decide +kernel

def typedRow353 : LPoly := [(-1,(0,0,0,0,0,0))]
def typedRow354 : LPoly := [(-19,(0,0,0,0,0,0)),(1,(0,1,0,0,0,0))]
def typedRow355 : LPoly := [(-144,(0,0,0,0,0,0)),(14,(0,1,0,0,0,0))]
def typedRow356 : LPoly := [(-1,(-1,0,0,1,0,0)),(1,(-1,1,0,1,0,0)),(-1,(0,-1,0,0,1,0)),(-1,(0,0,0,-1,0,1)),(-559,(0,0,0,0,0,0)),(1,(0,0,0,0,1,0)),(-1,(0,0,0,1,0,-1)),(-1,(0,1,0,0,-1,0)),(75,(0,1,0,0,0,0)),(1,(0,1,1,0,0,0)),(-1,(1,0,0,-1,0,0))]
def typedRow357 : LPoly := [(-9,(-1,0,0,1,0,0)),(-1,(-1,0,0,1,1,0)),(8,(-1,1,0,1,0,0)),(-9,(0,-1,0,0,1,0)),(-10,(0,0,0,-1,0,1)),(-1184,(0,0,0,0,0,0)),(8,(0,0,0,0,1,0)),(-10,(0,0,0,1,0,-1)),(-1,(0,0,1,0,1,0)),(1,(0,1,0,-1,0,1)),(-9,(0,1,0,0,-1,0)),(194,(0,1,0,0,0,0)),(1,(0,1,0,1,0,-1)),(10,(0,1,1,0,0,0)),(-9,(1,0,0,-1,0,0))]
def typedRow358 : LPoly := [(-1,(-1,-1,0,1,1,0)),(-1,(-1,0,0,0,0,1)),(1,(-1,0,0,0,1,1)),(-27,(-1,0,0,1,0,0)),(-4,(-1,0,0,1,1,0)),(1,(-1,0,1,1,1,0)),(1,(-1,1,0,0,0,1)),(21,(-1,1,0,1,0,0)),(1,(-1,1,1,1,0,0)),(-1,(0,-1,0,-1,1,1)),(-28,(0,-1,0,0,1,0)),(-34,(0,0,0,-1,0,1)),(1,(0,0,0,-1,1,1)),(-1341,(0,0,0,0,0,0)),(22,(0,0,0,0,1,0)),(-34,(0,0,0,1,0,-1)),(-6,(0,0,1,0,1,0)),(6,(0,1,0,-1,0,1)),(-28,(0,1,0,0,-1,0)),(250,(0,1,0,0,0,0))]
def typedRow359 : LPoly := [(-1,(0,1,0,1,-1,-1)),(6,(0,1,0,1,0,-1)),(33,(0,1,1,0,0,0)),(-27,(1,0,0,-1,0,0)),(-1,(1,0,0,0,0,-1)),(-1,(1,1,0,-1,-1,0))]
def typedRow360 : LPoly := (typedRow358++typedRow359)
def typedRow361 : LPoly := [(1,(-1,-1,0,0,1,1)),(-4,(-1,-1,0,1,1,0)),(-5,(-1,0,0,0,0,1)),(3,(-1,0,0,0,1,1)),(-31,(-1,0,0,1,0,0)),(-4,(-1,0,0,1,1,0)),(-1,(-1,0,1,0,1,1)),(3,(-1,0,1,1,1,0)),(4,(-1,1,0,0,0,1)),(20,(-1,1,0,1,0,0)),(4,(-1,1,1,1,0,0)),(-5,(0,-1,0,-1,1,1)),(-35,(0,-1,0,0,1,0)),(-45,(0,0,0,-1,0,1)),(4,(0,0,0,-1,1,1)),(-729,(0,0,0,0,0,0)),(24,(0,0,0,0,1,0)),(-45,(0,0,0,1,0,-1)),(-1,(0,0,1,-1,1,1)),(-10,(0,0,1,0,1,0))]
def typedRow362 : LPoly := [(11,(0,1,0,-1,0,1)),(-35,(0,1,0,0,-1,0)),(147,(0,1,0,0,0,0)),(-5,(0,1,0,1,-1,-1)),(11,(0,1,0,1,0,-1)),(1,(0,1,1,-1,0,1)),(41,(0,1,1,0,0,0)),(1,(0,1,1,1,0,-1)),(-31,(1,0,0,-1,0,0)),(-5,(1,0,0,0,0,-1)),(-4,(1,1,0,-1,-1,0)),(1,(1,1,0,0,-1,-1))]
def typedRow363 : LPoly := (typedRow361++typedRow362)
def typedRow364 : LPoly := [(2,(-1,-1,0,0,1,1)),(-4,(-1,-1,0,1,1,0)),(-5,(-1,0,0,0,0,1)),(2,(-1,0,0,0,1,1)),(-11,(-1,0,0,1,0,0)),(-2,(-1,0,1,0,1,1)),(2,(-1,0,1,1,1,0)),(3,(-1,1,0,0,0,1)),(5,(-1,1,0,1,0,0)),(1,(-1,1,1,0,0,1)),(3,(-1,1,1,1,0,0)),(-6,(0,-1,0,-1,1,1)),(-14,(0,-1,0,0,1,0)),(-19,(0,0,0,-1,0,1)),(4,(0,0,0,-1,1,1)),(-139,(0,0,0,0,0,0)),(8,(0,0,0,0,1,0)),(-19,(0,0,0,1,0,-1)),(-2,(0,0,1,-1,1,1)),(-4,(0,0,1,0,1,0))]
def typedRow365 : LPoly := [(6,(0,1,0,-1,0,1)),(-14,(0,1,0,0,-1,0)),(29,(0,1,0,0,0,0)),(-6,(0,1,0,1,-1,-1)),(6,(0,1,0,1,0,-1)),(2,(0,1,1,-1,0,1)),(15,(0,1,1,0,0,0)),(2,(0,1,1,1,0,-1)),(-11,(1,0,0,-1,0,0)),(-5,(1,0,0,0,0,-1)),(-4,(1,1,0,-1,-1,0)),(2,(1,1,0,0,-1,-1))]
def typedRow366 : LPoly := (typedRow364++typedRow365)
def SixDet23S2_1_2_4_5_6_7_8_9Val : UPoly := [(1,typedRow353),(2,typedRow354),(3,typedRow355),(4,typedRow356),(5,typedRow357),(6,typedRow360),(7,typedRow363),(8,typedRow366)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet23S2_1_2_4_5_6_7_8_9 : detFuel 8 SixDet23M [1, 2, 4, 5, 6, 7, 8, 9] 2 = SixDet23S2_1_2_4_5_6_7_8_9Val := by
  change addUP (negUP (mulEntry (Entry.diag 2) (detFuel 7 SixDet23M [1, 4, 5, 6, 7, 8, 9] 3))) (addUP (mulEntry (Entry.off (0, 0, 1, 0, 0, 0)) (detFuel 7 SixDet23M [1, 2, 4, 5, 7, 8, 9] 3)) ([])) = SixDet23S2_1_2_4_5_6_7_8_9Val
  rw [SixDet23S3_1_4_5_6_7_8_9, SixDet23S3_1_2_4_5_7_8_9]
  all_goals decide +kernel

def typedRow367 : LPoly := [(1,(0,0,0,0,0,0))]
def typedRow368 : LPoly := [(22,(0,0,0,0,0,0))]
def typedRow369 : LPoly := [(198,(0,0,0,0,0,0))]
def typedRow370 : LPoly := [(1,(-1,0,0,1,0,0)),(1,(0,-1,0,0,1,0)),(1,(0,0,-1,0,0,0)),(1,(0,0,0,-1,0,1)),(944,(0,0,0,0,0,0)),(1,(0,0,0,1,0,-1)),(1,(0,0,1,0,0,0)),(1,(0,1,0,0,-1,0)),(1,(1,0,0,-1,0,0))]
def typedRow371 : LPoly := [(12,(-1,0,0,1,0,0)),(11,(0,-1,0,0,1,0)),(13,(0,0,-1,0,0,0)),(13,(0,0,0,-1,0,1)),(2577,(0,0,0,0,0,0)),(13,(0,0,0,1,0,-1)),(13,(0,0,1,0,0,0)),(11,(0,1,0,0,-1,0)),(12,(1,0,0,-1,0,0))]
def typedRow372 : LPoly := [(1,(-1,-1,0,1,1,0)),(1,(-1,0,0,0,0,1)),(52,(-1,0,0,1,0,0)),(1,(0,-1,0,-1,1,1)),(45,(0,-1,0,0,1,0)),(1,(0,-1,1,0,1,0)),(60,(0,0,-1,0,0,0)),(61,(0,0,0,-1,0,1)),(4057,(0,0,0,0,0,0)),(61,(0,0,0,1,0,-1)),(60,(0,0,1,0,0,0)),(1,(0,1,-1,0,-1,0)),(45,(0,1,0,0,-1,0)),(1,(0,1,0,1,-1,-1)),(52,(1,0,0,-1,0,0)),(1,(1,0,0,0,0,-1)),(1,(1,1,0,-1,-1,0))]
def typedRow373 : LPoly := [(-1,(-1,-1,0,0,1,1)),(6,(-1,-1,0,1,1,0)),(1,(-1,0,-1,1,0,0)),(8,(-1,0,0,0,0,1)),(99,(-1,0,0,1,0,0)),(1,(-1,0,1,1,0,0)),(7,(0,-1,0,-1,1,1)),(84,(0,-1,0,0,1,0)),(7,(0,-1,1,0,1,0)),(1,(0,0,-1,-1,0,1)),(119,(0,0,-1,0,0,0)),(1,(0,0,-1,1,0,-1)),(126,(0,0,0,-1,0,1)),(3516,(0,0,0,0,0,0)),(126,(0,0,0,1,0,-1)),(1,(0,0,1,-1,0,1)),(119,(0,0,1,0,0,0)),(1,(0,0,1,1,0,-1)),(7,(0,1,-1,0,-1,0)),(84,(0,1,0,0,-1,0))]
def typedRow374 : LPoly := [(7,(0,1,0,1,-1,-1)),(1,(1,0,-1,-1,0,0)),(99,(1,0,0,-1,0,0)),(8,(1,0,0,0,0,-1)),(1,(1,0,1,-1,0,0)),(6,(1,1,0,-1,-1,0)),(-1,(1,1,0,0,-1,-1))]
def typedRow375 : LPoly := (typedRow373++typedRow374)
def typedRow376 : LPoly := [(-4,(-1,-1,0,0,1,1)),(11,(-1,-1,0,1,1,0)),(1,(-1,-1,1,1,1,0)),(4,(-1,0,-1,1,0,0)),(18,(-1,0,0,0,0,1)),(79,(-1,0,0,1,0,0)),(4,(-1,0,1,1,0,0)),(15,(0,-1,0,-1,1,1)),(70,(0,-1,0,0,1,0)),(1,(0,-1,1,-1,1,1)),(14,(0,-1,1,0,1,0)),(4,(0,0,-1,-1,0,1)),(96,(0,0,-1,0,0,0)),(4,(0,0,-1,1,0,-1)),(110,(0,0,0,-1,0,1)),(1489,(0,0,0,0,0,0)),(110,(0,0,0,1,0,-1)),(4,(0,0,1,-1,0,1)),(96,(0,0,1,0,0,0)),(4,(0,0,1,1,0,-1))]
def typedRow377 : LPoly := [(14,(0,1,-1,0,-1,0)),(1,(0,1,-1,1,-1,-1)),(70,(0,1,0,0,-1,0)),(15,(0,1,0,1,-1,-1)),(4,(1,0,-1,-1,0,0)),(79,(1,0,0,-1,0,0)),(18,(1,0,0,0,0,-1)),(4,(1,0,1,-1,0,0)),(1,(1,1,-1,-1,-1,0)),(11,(1,1,0,-1,-1,0)),(-4,(1,1,0,0,-1,-1))]
def typedRow378 : LPoly := (typedRow376++typedRow377)
def typedRow379 : LPoly := [(-3,(-1,-1,0,0,1,1)),(6,(-1,-1,0,1,1,0)),(-1,(-1,-1,1,0,1,1)),(2,(-1,-1,1,1,1,0)),(1,(-1,0,-1,0,0,1)),(3,(-1,0,-1,1,0,0)),(10,(-1,0,0,0,0,1)),(20,(-1,0,0,1,0,0)),(1,(-1,0,1,0,0,1)),(3,(-1,0,1,1,0,0)),(9,(0,-1,0,-1,1,1)),(21,(0,-1,0,0,1,0)),(3,(0,-1,1,-1,1,1)),(7,(0,-1,1,0,1,0)),(2,(0,0,-1,-1,0,1)),(24,(0,0,-1,0,0,0)),(2,(0,0,-1,1,0,-1)),(32,(0,0,0,-1,0,1)),(226,(0,0,0,0,0,0)),(32,(0,0,0,1,0,-1))]
def typedRow380 : LPoly := [(2,(0,0,1,-1,0,1)),(24,(0,0,1,0,0,0)),(2,(0,0,1,1,0,-1)),(7,(0,1,-1,0,-1,0)),(3,(0,1,-1,1,-1,-1)),(21,(0,1,0,0,-1,0)),(9,(0,1,0,1,-1,-1)),(3,(1,0,-1,-1,0,0)),(1,(1,0,-1,0,0,-1)),(20,(1,0,0,-1,0,0)),(10,(1,0,0,0,0,-1)),(3,(1,0,1,-1,0,0)),(1,(1,0,1,0,0,-1)),(2,(1,1,-1,-1,-1,0)),(-1,(1,1,-1,0,-1,-1)),(6,(1,1,0,-1,-1,0)),(-3,(1,1,0,0,-1,-1))]
def typedRow381 : LPoly := (typedRow379++typedRow380)
def SixDet23S2_2_3_4_5_6_7_8_9Val : UPoly := [(0,typedRow367),(1,typedRow368),(2,typedRow369),(3,typedRow370),(4,typedRow371),(5,typedRow372),(6,typedRow375),(7,typedRow378),(8,typedRow381)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet23S2_2_3_4_5_6_7_8_9 : detFuel 8 SixDet23M [2, 3, 4, 5, 6, 7, 8, 9] 2 = SixDet23S2_2_3_4_5_6_7_8_9Val := by
  change addUP (mulEntry (Entry.diag 2) (detFuel 7 SixDet23M [3, 4, 5, 6, 7, 8, 9] 3)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 7 SixDet23M [2, 4, 5, 6, 7, 8, 9] 3))) (addUP (mulEntry (Entry.off (0, 0, 1, 0, 0, 0)) (detFuel 7 SixDet23M [2, 3, 4, 5, 7, 8, 9] 3)) ([]))) = SixDet23S2_2_3_4_5_6_7_8_9Val
  rw [SixDet23S3_3_4_5_6_7_8_9, SixDet23S3_2_4_5_6_7_8_9, SixDet23S3_2_3_4_5_7_8_9]
  all_goals decide +kernel

def typedRow382 : LPoly := [(-1,(0,0,0,0,0,0))]
def typedRow383 : LPoly := [(1,(-1,0,0,0,0,0)),(-22,(0,0,0,0,0,0))]
def typedRow384 : LPoly := [(18,(-1,0,0,0,0,0)),(-198,(0,0,0,0,0,0))]
def typedRow385 : LPoly := [(1,(-1,-1,0,0,0,0)),(127,(-1,0,0,0,0,0)),(-1,(0,-1,0,0,0,0)),(-1,(0,-1,0,0,1,0)),(-1,(0,0,-1,0,0,0)),(1,(0,0,0,-1,0,0)),(-1,(0,0,0,-1,0,1)),(-944,(0,0,0,0,0,0)),(-1,(0,0,0,1,0,-1)),(-1,(0,0,1,0,0,0)),(-1,(0,1,0,0,-1,0)),(-1,(0,1,0,0,0,0))]
def typedRow386 : LPoly := [(12,(-1,-1,0,0,0,0)),(1,(-1,-1,0,0,1,0)),(1,(-1,0,-1,0,0,0)),(1,(-1,0,0,-1,0,1)),(448,(-1,0,0,0,0,0)),(1,(-1,0,0,1,0,-1)),(1,(-1,0,1,0,0,0)),(1,(-1,1,0,0,-1,0)),(-1,(0,-1,0,-1,0,0)),(-12,(0,-1,0,0,0,0)),(-11,(0,-1,0,0,1,0)),(-13,(0,0,-1,0,0,0)),(12,(0,0,0,-1,0,0)),(-13,(0,0,0,-1,0,1)),(-2577,(0,0,0,0,0,0)),(-13,(0,0,0,1,0,-1)),(-13,(0,0,1,0,0,0)),(-11,(0,1,0,0,-1,0)),(-12,(0,1,0,0,0,0))]
def typedRow387 : LPoly := [(1,(-1,-1,-1,0,0,0)),(52,(-1,-1,0,0,0,0)),(8,(-1,-1,0,0,1,0)),(9,(-1,0,-1,0,0,0)),(9,(-1,0,0,-1,0,1)),(1,(-1,0,0,0,-1,0)),(835,(-1,0,0,0,0,0)),(9,(-1,0,0,1,0,-1)),(9,(-1,0,1,0,0,0)),(8,(-1,1,0,0,-1,0)),(-1,(0,-1,-1,0,0,0)),(-8,(0,-1,0,-1,0,0)),(-1,(0,-1,0,-1,1,1)),(-52,(0,-1,0,0,0,0)),(-45,(0,-1,0,0,1,0)),(-1,(0,-1,1,0,1,0)),(-61,(0,0,-1,0,0,0)),(1,(0,0,0,-1,-1,0)),(52,(0,0,0,-1,0,0)),(-60,(0,0,0,-1,0,1))]
def typedRow388 : LPoly := [(-1,(0,0,0,0,-1,0)),(1,(0,0,0,0,0,-1)),(-4057,(0,0,0,0,0,0)),(-1,(0,0,0,0,1,0)),(-60,(0,0,0,1,0,-1)),(-61,(0,0,1,0,0,0)),(-1,(0,1,-1,0,-1,0)),(1,(0,1,0,-1,-1,0)),(-45,(0,1,0,0,-1,0)),(-52,(0,1,0,0,0,0)),(-1,(0,1,0,1,-1,-1)),(-1,(0,1,1,0,0,0))]
def typedRow389 : LPoly := (typedRow387++typedRow388)
def typedRow390 : LPoly := [(8,(-1,-1,-1,0,0,0)),(1,(-1,-1,0,-1,0,1)),(1,(-1,-1,0,-1,1,1)),(99,(-1,-1,0,0,0,0)),(22,(-1,-1,0,0,1,0)),(1,(-1,-1,0,1,0,-1)),(1,(-1,-1,1,0,1,0)),(-1,(-1,0,-1,0,-1,0)),(24,(-1,0,-1,0,0,0)),(24,(-1,0,0,-1,0,1)),(6,(-1,0,0,0,-1,0)),(798,(-1,0,0,0,0,0)),(24,(-1,0,0,1,0,-1)),(24,(-1,0,1,0,0,0)),(1,(-1,1,-1,0,-1,0)),(22,(-1,1,0,0,-1,0)),(1,(-1,1,0,1,-1,-1)),(-1,(0,-1,-1,-1,0,0)),(-8,(0,-1,-1,0,0,0)),(-21,(0,-1,0,-1,0,0))]
def typedRow391 : LPoly := [(-1,(0,-1,0,-1,0,1)),(-7,(0,-1,0,-1,1,1)),(-1,(0,-1,0,0,0,-1)),(-99,(0,-1,0,0,0,0)),(-84,(0,-1,0,0,1,0)),(-1,(0,-1,0,1,0,-1)),(-7,(0,-1,1,0,1,0)),(-1,(0,0,-1,-1,-1,0)),(1,(0,0,-1,-1,0,0)),(-1,(0,0,-1,-1,0,1)),(1,(0,0,-1,0,-1,0)),(-126,(0,0,-1,0,0,0)),(-1,(0,0,-1,1,0,-1)),(5,(0,0,0,-1,-1,0)),(99,(0,0,0,-1,0,0)),(-119,(0,0,0,-1,0,1)),(-1,(0,0,0,0,-1,-1)),(-6,(0,0,0,0,-1,0)),(8,(0,0,0,0,0,-1)),(-3516,(0,0,0,0,0,0))]
def typedRow392 : LPoly := [(-6,(0,0,0,0,1,0)),(-119,(0,0,0,1,0,-1)),(1,(0,0,1,-1,0,0)),(-1,(0,0,1,-1,0,1)),(-126,(0,0,1,0,0,0)),(1,(0,0,1,0,1,0)),(-1,(0,0,1,1,0,-1)),(-7,(0,1,-1,0,-1,0)),(6,(0,1,0,-1,-1,0)),(-1,(0,1,0,-1,0,1)),(-1,(0,1,0,0,-1,-1)),(-84,(0,1,0,0,-1,0)),(-99,(0,1,0,0,0,0)),(-7,(0,1,0,1,-1,-1)),(-1,(0,1,0,1,0,-1)),(-8,(0,1,1,0,0,0))]
def typedRow393 : LPoly := (typedRow390++(typedRow391++typedRow392))
def typedRow394 : LPoly := [(18,(-1,-1,-1,0,0,0)),(4,(-1,-1,0,-1,0,1)),(4,(-1,-1,0,-1,1,1)),(79,(-1,-1,0,0,0,0)),(24,(-1,-1,0,0,1,0)),(4,(-1,-1,0,1,0,-1)),(4,(-1,-1,1,0,1,0)),(1,(-1,0,-1,-1,0,1)),(-4,(-1,0,-1,0,-1,0)),(20,(-1,0,-1,0,0,0)),(1,(-1,0,-1,1,0,-1)),(20,(-1,0,0,-1,0,1)),(11,(-1,0,0,0,-1,0)),(349,(-1,0,0,0,0,0)),(1,(-1,0,0,1,-1,-1)),(20,(-1,0,0,1,0,-1)),(1,(-1,0,1,-1,0,1)),(20,(-1,0,1,0,0,0)),(1,(-1,0,1,1,0,-1)),(4,(-1,1,-1,0,-1,0))]
def typedRow395 : LPoly := [(24,(-1,1,0,0,-1,0)),(4,(-1,1,0,1,-1,-1)),(-4,(0,-1,-1,-1,0,0)),(-18,(0,-1,-1,0,0,0)),(-20,(0,-1,0,-1,0,0)),(-4,(0,-1,0,-1,0,1)),(-14,(0,-1,0,-1,1,1)),(-4,(0,-1,0,0,0,-1)),(-79,(0,-1,0,0,0,0)),(-70,(0,-1,0,0,1,0)),(-4,(0,-1,0,1,0,-1)),(-1,(0,-1,1,-1,1,1)),(-15,(0,-1,1,0,1,0)),(-4,(0,0,-1,-1,-1,0)),(4,(0,0,-1,-1,0,0)),(-4,(0,0,-1,-1,0,1)),(1,(0,0,-1,0,-1,-1)),(4,(0,0,-1,0,-1,0)),(-110,(0,0,-1,0,0,0)),(-4,(0,0,-1,1,0,-1))]
def typedRow396 : LPoly := [(8,(0,0,0,-1,-1,0)),(79,(0,0,0,-1,0,0)),(-96,(0,0,0,-1,0,1)),(-1,(0,0,0,-1,1,1)),(-4,(0,0,0,0,-1,-1)),(-11,(0,0,0,0,-1,0)),(18,(0,0,0,0,0,-1)),(-1489,(0,0,0,0,0,0)),(-11,(0,0,0,0,1,0)),(-1,(0,0,0,1,-1,-1)),(-96,(0,0,0,1,0,-1)),(4,(0,0,1,-1,0,0)),(-4,(0,0,1,-1,0,1)),(-110,(0,0,1,0,0,0)),(4,(0,0,1,0,1,0)),(-4,(0,0,1,1,0,-1)),(1,(0,1,-1,-1,-1,0)),(-15,(0,1,-1,0,-1,0)),(-1,(0,1,-1,1,-1,-1)),(11,(0,1,0,-1,-1,0))]
def typedRow397 : LPoly := [(-4,(0,1,0,-1,0,1)),(-4,(0,1,0,0,-1,-1)),(-70,(0,1,0,0,-1,0)),(-79,(0,1,0,0,0,0)),(-14,(0,1,0,1,-1,-1)),(-4,(0,1,0,1,0,-1)),(-18,(0,1,1,0,0,0))]
def typedRow398 : LPoly := ((typedRow394++typedRow395)++(typedRow396++typedRow397))
def typedRow399 : LPoly := [(1,(-1,-1,-1,-1,0,1)),(10,(-1,-1,-1,0,0,0)),(1,(-1,-1,-1,1,0,-1)),(3,(-1,-1,0,-1,0,1)),(3,(-1,-1,0,-1,1,1)),(20,(-1,-1,0,0,0,0)),(9,(-1,-1,0,0,1,0)),(3,(-1,-1,0,1,0,-1)),(1,(-1,-1,1,-1,1,1)),(3,(-1,-1,1,0,1,0)),(-3,(-1,0,-1,0,-1,0)),(4,(-1,0,-1,0,0,0)),(-1,(-1,0,-1,1,-1,-1)),(4,(-1,0,0,-1,0,1)),(6,(-1,0,0,0,-1,0)),(50,(-1,0,0,0,0,0)),(2,(-1,0,0,1,-1,-1)),(4,(-1,0,0,1,0,-1)),(4,(-1,0,1,0,0,0)),(3,(-1,1,-1,0,-1,0))]
def typedRow400 : LPoly := [(1,(-1,1,-1,1,-1,-1)),(9,(-1,1,0,0,-1,0)),(3,(-1,1,0,1,-1,-1)),(-3,(0,-1,-1,-1,0,0)),(-1,(0,-1,-1,-1,0,1)),(-1,(0,-1,-1,0,0,-1)),(-10,(0,-1,-1,0,0,0)),(-1,(0,-1,-1,1,0,-1)),(-5,(0,-1,0,-1,0,0)),(-3,(0,-1,0,-1,0,1)),(-7,(0,-1,0,-1,1,1)),(-3,(0,-1,0,0,0,-1)),(-20,(0,-1,0,0,0,0)),(-21,(0,-1,0,0,1,0)),(-3,(0,-1,0,1,0,-1)),(-3,(0,-1,1,-1,1,1)),(-9,(0,-1,1,0,1,0)),(-4,(0,0,-1,-1,-1,0)),(3,(0,0,-1,-1,0,0)),(-2,(0,0,-1,-1,0,1))]
def typedRow401 : LPoly := [(3,(0,0,-1,0,-1,-1)),(3,(0,0,-1,0,-1,0)),(1,(0,0,-1,0,0,-1)),(-32,(0,0,-1,0,0,0)),(1,(0,0,-1,1,-1,-1)),(-2,(0,0,-1,1,0,-1)),(4,(0,0,0,-1,-1,0)),(20,(0,0,0,-1,0,0)),(-24,(0,0,0,-1,0,1)),(-2,(0,0,0,-1,1,1)),(-4,(0,0,0,0,-1,-1)),(-6,(0,0,0,0,-1,0)),(10,(0,0,0,0,0,-1)),(-226,(0,0,0,0,0,0)),(-6,(0,0,0,0,1,0)),(-2,(0,0,0,1,-1,-1)),(-24,(0,0,0,1,0,-1)),(3,(0,0,1,-1,0,0)),(-2,(0,0,1,-1,0,1)),(1,(0,0,1,-1,1,1))]
def typedRow402 : LPoly := [(1,(0,0,1,0,0,-1)),(-32,(0,0,1,0,0,0)),(3,(0,0,1,0,1,0)),(-2,(0,0,1,1,0,-1)),(2,(0,1,-1,-1,-1,0)),(-1,(0,1,-1,0,-1,-1)),(-9,(0,1,-1,0,-1,0)),(-3,(0,1,-1,1,-1,-1)),(6,(0,1,0,-1,-1,0)),(-3,(0,1,0,-1,0,1)),(-3,(0,1,0,0,-1,-1)),(-21,(0,1,0,0,-1,0)),(-20,(0,1,0,0,0,0)),(-7,(0,1,0,1,-1,-1)),(-3,(0,1,0,1,0,-1)),(-1,(0,1,1,-1,0,1)),(-10,(0,1,1,0,0,0)),(-1,(0,1,1,1,0,-1))]
def typedRow403 : LPoly := ((typedRow399++typedRow400)++(typedRow401++typedRow402))
def SixDet23S1_0_1_2_3_5_6_7_8_9Val : UPoly := [(1,typedRow382),(2,typedRow383),(3,typedRow384),(4,typedRow385),(5,typedRow386),(6,typedRow389),(7,typedRow393),(8,typedRow398),(9,typedRow403)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet23S1_0_1_2_3_5_6_7_8_9 : detFuel 9 SixDet23M [0, 1, 2, 3, 5, 6, 7, 8, 9] 1 = SixDet23S1_0_1_2_3_5_6_7_8_9Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 8 SixDet23M [1, 2, 3, 5, 6, 7, 8, 9] 2)) (addUP (negUP (mulEntry (Entry.diag 3) (detFuel 8 SixDet23M [0, 2, 3, 5, 6, 7, 8, 9] 2))) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 8 SixDet23M [0, 1, 2, 5, 6, 7, 8, 9] 2))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 8 SixDet23M [0, 1, 2, 3, 6, 7, 8, 9] 2)) ([])))) = SixDet23S1_0_1_2_3_5_6_7_8_9Val
  rw [SixDet23S2_1_2_3_5_6_7_8_9, SixDet23S2_0_2_3_5_6_7_8_9, SixDet23S2_0_1_2_5_6_7_8_9, SixDet23S2_0_1_2_3_6_7_8_9]
  all_goals decide +kernel

def typedRow404 : LPoly := [(1,(0,0,0,0,0,0))]
def typedRow405 : LPoly := [(22,(0,0,0,0,0,0)),(-1,(1,0,0,0,0,0))]
def typedRow406 : LPoly := [(198,(0,0,0,0,0,0)),(-18,(1,0,0,0,0,0))]
def typedRow407 : LPoly := [(1,(-1,0,0,1,0,0)),(1,(0,-1,0,0,1,0)),(1,(0,0,-1,0,0,0)),(1,(0,0,0,-1,0,1)),(944,(0,0,0,0,0,0)),(1,(0,0,0,1,0,-1)),(-1,(0,0,0,1,0,0)),(1,(0,0,1,0,0,0)),(1,(0,1,0,0,-1,0)),(1,(1,0,0,-1,0,0)),(-127,(1,0,0,0,0,0)),(-1,(1,1,0,0,0,0))]
def typedRow408 : LPoly := [(12,(-1,0,0,1,0,0)),(11,(0,-1,0,0,1,0)),(13,(0,0,-1,0,0,0)),(13,(0,0,0,-1,0,1)),(2577,(0,0,0,0,0,0)),(13,(0,0,0,1,0,-1)),(-12,(0,0,0,1,0,0)),(13,(0,0,1,0,0,0)),(11,(0,1,0,0,-1,0)),(1,(0,1,0,1,0,0)),(-1,(1,-1,0,0,1,0)),(-1,(1,0,-1,0,0,0)),(12,(1,0,0,-1,0,0)),(-1,(1,0,0,-1,0,1)),(-448,(1,0,0,0,0,0)),(-1,(1,0,0,1,0,-1)),(-1,(1,0,1,0,0,0)),(-1,(1,1,0,0,-1,0)),(-12,(1,1,0,0,0,0))]
def typedRow409 : LPoly := [(1,(-1,-1,0,1,1,0)),(1,(-1,0,0,0,0,1)),(52,(-1,0,0,1,0,0)),(1,(0,-1,0,-1,1,1)),(45,(0,-1,0,0,1,0)),(-1,(0,-1,0,1,1,0)),(1,(0,-1,1,0,1,0)),(60,(0,0,-1,0,0,0)),(61,(0,0,0,-1,0,1)),(4057,(0,0,0,0,0,0)),(-1,(0,0,0,0,0,1)),(61,(0,0,0,1,0,-1)),(-52,(0,0,0,1,0,0)),(-1,(0,0,0,1,1,0)),(60,(0,0,1,0,0,0)),(1,(0,1,-1,0,-1,0)),(45,(0,1,0,0,-1,0)),(1,(0,1,0,1,-1,-1)),(8,(0,1,0,1,0,0)),(-8,(1,-1,0,0,1,0))]
def typedRow410 : LPoly := [(-9,(1,0,-1,0,0,0)),(52,(1,0,0,-1,0,0)),(-9,(1,0,0,-1,0,1)),(1,(1,0,0,0,0,-1)),(-835,(1,0,0,0,0,0)),(-1,(1,0,0,0,1,0)),(-9,(1,0,0,1,0,-1)),(-9,(1,0,1,0,0,0)),(1,(1,1,0,-1,-1,0)),(-8,(1,1,0,0,-1,0)),(-52,(1,1,0,0,0,0)),(-1,(1,1,1,0,0,0))]
def typedRow411 : LPoly := (typedRow409++typedRow410)
def typedRow412 : LPoly := [(-1,(-1,-1,0,0,1,1)),(6,(-1,-1,0,1,1,0)),(1,(-1,0,-1,1,0,0)),(8,(-1,0,0,0,0,1)),(99,(-1,0,0,1,0,0)),(1,(-1,0,1,1,0,0)),(7,(0,-1,0,-1,1,1)),(84,(0,-1,0,0,1,0)),(1,(0,-1,0,0,1,1)),(-6,(0,-1,0,1,1,0)),(7,(0,-1,1,0,1,0)),(1,(0,0,-1,-1,0,1)),(119,(0,0,-1,0,0,0)),(1,(0,0,-1,1,0,-1)),(-1,(0,0,-1,1,0,0)),(126,(0,0,0,-1,0,1)),(3516,(0,0,0,0,0,0)),(-8,(0,0,0,0,0,1)),(1,(0,0,0,0,1,1)),(126,(0,0,0,1,0,-1))]
def typedRow413 : LPoly := [(-99,(0,0,0,1,0,0)),(-5,(0,0,0,1,1,0)),(1,(0,0,1,-1,0,1)),(119,(0,0,1,0,0,0)),(1,(0,0,1,1,0,-1)),(-1,(0,0,1,1,0,0)),(1,(0,0,1,1,1,0)),(7,(0,1,-1,0,-1,0)),(84,(0,1,0,0,-1,0)),(1,(0,1,0,0,0,1)),(7,(0,1,0,1,-1,-1)),(21,(0,1,0,1,0,0)),(1,(0,1,1,1,0,0)),(-1,(1,-1,0,-1,1,1)),(-22,(1,-1,0,0,1,0)),(-1,(1,-1,1,0,1,0)),(1,(1,0,-1,-1,0,0)),(-24,(1,0,-1,0,0,0)),(99,(1,0,0,-1,0,0)),(-24,(1,0,0,-1,0,1))]
def typedRow414 : LPoly := [(8,(1,0,0,0,0,-1)),(-798,(1,0,0,0,0,0)),(-6,(1,0,0,0,1,0)),(-24,(1,0,0,1,0,-1)),(1,(1,0,1,-1,0,0)),(-24,(1,0,1,0,0,0)),(1,(1,0,1,0,1,0)),(-1,(1,1,-1,0,-1,0)),(6,(1,1,0,-1,-1,0)),(-1,(1,1,0,-1,0,1)),(-1,(1,1,0,0,-1,-1)),(-22,(1,1,0,0,-1,0)),(-99,(1,1,0,0,0,0)),(-1,(1,1,0,1,-1,-1)),(-1,(1,1,0,1,0,-1)),(-8,(1,1,1,0,0,0))]
def typedRow415 : LPoly := (typedRow412++(typedRow413++typedRow414))
def typedRow416 : LPoly := [(-4,(-1,-1,0,0,1,1)),(11,(-1,-1,0,1,1,0)),(1,(-1,-1,1,1,1,0)),(4,(-1,0,-1,1,0,0)),(18,(-1,0,0,0,0,1)),(79,(-1,0,0,1,0,0)),(4,(-1,0,1,1,0,0)),(15,(0,-1,0,-1,1,1)),(70,(0,-1,0,0,1,0)),(4,(0,-1,0,0,1,1)),(-11,(0,-1,0,1,1,0)),(1,(0,-1,1,-1,1,1)),(14,(0,-1,1,0,1,0)),(-1,(0,-1,1,1,1,0)),(4,(0,0,-1,-1,0,1)),(96,(0,0,-1,0,0,0)),(4,(0,0,-1,1,0,-1)),(-4,(0,0,-1,1,0,0)),(110,(0,0,0,-1,0,1)),(1489,(0,0,0,0,0,0))]
def typedRow417 : LPoly := [(-18,(0,0,0,0,0,1)),(4,(0,0,0,0,1,1)),(110,(0,0,0,1,0,-1)),(-79,(0,0,0,1,0,0)),(-8,(0,0,0,1,1,0)),(4,(0,0,1,-1,0,1)),(96,(0,0,1,0,0,0)),(-1,(0,0,1,0,1,1)),(4,(0,0,1,1,0,-1)),(-4,(0,0,1,1,0,0)),(4,(0,0,1,1,1,0)),(14,(0,1,-1,0,-1,0)),(1,(0,1,-1,1,-1,-1)),(70,(0,1,0,0,-1,0)),(4,(0,1,0,0,0,1)),(15,(0,1,0,1,-1,-1)),(20,(0,1,0,1,0,0)),(4,(0,1,1,1,0,0)),(-4,(1,-1,0,-1,1,1)),(-24,(1,-1,0,0,1,0))]
def typedRow418 : LPoly := [(-4,(1,-1,1,0,1,0)),(4,(1,0,-1,-1,0,0)),(-1,(1,0,-1,-1,0,1)),(-20,(1,0,-1,0,0,0)),(-1,(1,0,-1,1,0,-1)),(79,(1,0,0,-1,0,0)),(-20,(1,0,0,-1,0,1)),(-1,(1,0,0,-1,1,1)),(18,(1,0,0,0,0,-1)),(-349,(1,0,0,0,0,0)),(-11,(1,0,0,0,1,0)),(-20,(1,0,0,1,0,-1)),(4,(1,0,1,-1,0,0)),(-1,(1,0,1,-1,0,1)),(-20,(1,0,1,0,0,0)),(4,(1,0,1,0,1,0)),(-1,(1,0,1,1,0,-1)),(1,(1,1,-1,-1,-1,0)),(-4,(1,1,-1,0,-1,0)),(11,(1,1,0,-1,-1,0))]
def typedRow419 : LPoly := [(-4,(1,1,0,-1,0,1)),(-4,(1,1,0,0,-1,-1)),(-24,(1,1,0,0,-1,0)),(-79,(1,1,0,0,0,0)),(-4,(1,1,0,1,-1,-1)),(-4,(1,1,0,1,0,-1)),(-18,(1,1,1,0,0,0))]
def typedRow420 : LPoly := ((typedRow416++typedRow417)++(typedRow418++typedRow419))
def typedRow421 : LPoly := [(-3,(-1,-1,0,0,1,1)),(6,(-1,-1,0,1,1,0)),(-1,(-1,-1,1,0,1,1)),(2,(-1,-1,1,1,1,0)),(1,(-1,0,-1,0,0,1)),(3,(-1,0,-1,1,0,0)),(10,(-1,0,0,0,0,1)),(20,(-1,0,0,1,0,0)),(1,(-1,0,1,0,0,1)),(3,(-1,0,1,1,0,0)),(9,(0,-1,0,-1,1,1)),(21,(0,-1,0,0,1,0)),(3,(0,-1,0,0,1,1)),(-6,(0,-1,0,1,1,0)),(3,(0,-1,1,-1,1,1)),(7,(0,-1,1,0,1,0)),(1,(0,-1,1,0,1,1)),(-2,(0,-1,1,1,1,0)),(2,(0,0,-1,-1,0,1)),(24,(0,0,-1,0,0,0))]
def typedRow422 : LPoly := [(-1,(0,0,-1,0,0,1)),(2,(0,0,-1,1,0,-1)),(-3,(0,0,-1,1,0,0)),(32,(0,0,0,-1,0,1)),(226,(0,0,0,0,0,0)),(-10,(0,0,0,0,0,1)),(4,(0,0,0,0,1,1)),(32,(0,0,0,1,0,-1)),(-20,(0,0,0,1,0,0)),(-4,(0,0,0,1,1,0)),(2,(0,0,1,-1,0,1)),(24,(0,0,1,0,0,0)),(-1,(0,0,1,0,0,1)),(-3,(0,0,1,0,1,1)),(2,(0,0,1,1,0,-1)),(-3,(0,0,1,1,0,0)),(4,(0,0,1,1,1,0)),(7,(0,1,-1,0,-1,0)),(3,(0,1,-1,1,-1,-1)),(21,(0,1,0,0,-1,0))]
def typedRow423 : LPoly := [(3,(0,1,0,0,0,1)),(9,(0,1,0,1,-1,-1)),(5,(0,1,0,1,0,0)),(1,(0,1,1,0,0,1)),(3,(0,1,1,1,0,0)),(-3,(1,-1,0,-1,1,1)),(-9,(1,-1,0,0,1,0)),(-1,(1,-1,1,-1,1,1)),(-3,(1,-1,1,0,1,0)),(3,(1,0,-1,-1,0,0)),(1,(1,0,-1,0,0,-1)),(-4,(1,0,-1,0,0,0)),(20,(1,0,0,-1,0,0)),(-4,(1,0,0,-1,0,1)),(-2,(1,0,0,-1,1,1)),(10,(1,0,0,0,0,-1)),(-50,(1,0,0,0,0,0)),(-6,(1,0,0,0,1,0)),(-4,(1,0,0,1,0,-1)),(3,(1,0,1,-1,0,0))]
def typedRow424 : LPoly := [(1,(1,0,1,-1,1,1)),(1,(1,0,1,0,0,-1)),(-4,(1,0,1,0,0,0)),(3,(1,0,1,0,1,0)),(2,(1,1,-1,-1,-1,0)),(-1,(1,1,-1,0,-1,-1)),(-3,(1,1,-1,0,-1,0)),(-1,(1,1,-1,1,-1,-1)),(6,(1,1,0,-1,-1,0)),(-3,(1,1,0,-1,0,1)),(-3,(1,1,0,0,-1,-1)),(-9,(1,1,0,0,-1,0)),(-20,(1,1,0,0,0,0)),(-3,(1,1,0,1,-1,-1)),(-3,(1,1,0,1,0,-1)),(-1,(1,1,1,-1,0,1)),(-10,(1,1,1,0,0,0)),(-1,(1,1,1,1,0,-1))]
def typedRow425 : LPoly := ((typedRow421++typedRow422)++(typedRow423++typedRow424))
def SixDet23S1_0_2_3_4_5_6_7_8_9Val : UPoly := [(1,typedRow404),(2,typedRow405),(3,typedRow406),(4,typedRow407),(5,typedRow408),(6,typedRow411),(7,typedRow415),(8,typedRow420),(9,typedRow425)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet23S1_0_2_3_4_5_6_7_8_9 : detFuel 9 SixDet23M [0, 2, 3, 4, 5, 6, 7, 8, 9] 1 = SixDet23S1_0_2_3_4_5_6_7_8_9Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 8 SixDet23M [2, 3, 4, 5, 6, 7, 8, 9] 2)) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 8 SixDet23M [0, 2, 4, 5, 6, 7, 8, 9] 2)) (addUP (negUP (mulEntry (Entry.off (1, 0, 0, 0, 0, 0)) (detFuel 8 SixDet23M [0, 2, 3, 5, 6, 7, 8, 9] 2))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 8 SixDet23M [0, 2, 3, 4, 6, 7, 8, 9] 2)) ([])))) = SixDet23S1_0_2_3_4_5_6_7_8_9Val
  rw [SixDet23S2_2_3_4_5_6_7_8_9, SixDet23S2_0_2_4_5_6_7_8_9, SixDet23S2_0_2_3_5_6_7_8_9, SixDet23S2_0_2_3_4_6_7_8_9]
  all_goals decide +kernel

def typedRow426 : LPoly := [(1,(0,0,0,0,0,0))]
def typedRow427 : LPoly := [(25,(0,0,0,0,0,0))]
def typedRow428 : LPoly := [(261,(0,0,0,0,0,0))]
def typedRow429 : LPoly := [(1,(-1,0,0,1,0,0)),(1,(0,-1,0,0,0,0)),(1,(0,-1,0,0,1,0)),(1,(0,0,-1,0,0,0)),(1,(0,0,0,-1,0,1)),(1483,(0,0,0,0,0,0)),(1,(0,0,0,1,0,-1)),(1,(0,0,1,0,0,0)),(1,(0,1,0,0,-1,0)),(1,(0,1,0,0,0,0)),(1,(1,0,0,-1,0,0))]
def typedRow430 : LPoly := [(14,(-1,0,0,1,0,0)),(14,(0,-1,0,0,0,0)),(14,(0,-1,0,0,1,0)),(16,(0,0,-1,0,0,0)),(16,(0,0,0,-1,0,1)),(5008,(0,0,0,0,0,0)),(16,(0,0,0,1,0,-1)),(16,(0,0,1,0,0,0)),(14,(0,1,0,0,-1,0)),(14,(0,1,0,0,0,0)),(14,(1,0,0,-1,0,0))]
def typedRow431 : LPoly := [(1,(-1,-1,0,1,1,0)),(1,(-1,0,0,0,0,1)),(75,(-1,0,0,1,0,0)),(1,(-1,1,0,1,0,0)),(1,(0,-1,-1,0,0,0)),(1,(0,-1,0,-1,1,1)),(75,(0,-1,0,0,0,0)),(76,(0,-1,0,0,1,0)),(1,(0,-1,1,0,1,0)),(97,(0,0,-1,0,0,0)),(97,(0,0,0,-1,0,1)),(1,(0,0,0,0,-1,0)),(10298,(0,0,0,0,0,0)),(1,(0,0,0,0,1,0)),(97,(0,0,0,1,0,-1)),(97,(0,0,1,0,0,0)),(1,(0,1,-1,0,-1,0)),(76,(0,1,0,0,-1,0)),(75,(0,1,0,0,0,0)),(1,(0,1,0,1,-1,-1))]
def typedRow432 : LPoly := [(1,(0,1,1,0,0,0)),(1,(1,-1,0,-1,0,0)),(75,(1,0,0,-1,0,0)),(1,(1,0,0,0,0,-1)),(1,(1,1,0,-1,-1,0))]
def typedRow433 : LPoly := (typedRow431++typedRow432)
def typedRow434 : LPoly := [(-1,(-1,-1,0,0,1,1)),(8,(-1,-1,0,1,1,0)),(1,(-1,0,-1,1,0,0)),(10,(-1,0,0,0,0,1)),(194,(-1,0,0,1,0,0)),(-1,(-1,0,0,1,1,0)),(1,(-1,0,1,1,0,0)),(8,(-1,1,0,1,0,0)),(10,(0,-1,-1,0,0,0)),(1,(0,-1,0,-1,0,1)),(10,(0,-1,0,-1,1,1)),(194,(0,-1,0,0,0,0)),(202,(0,-1,0,0,1,0)),(1,(0,-1,0,1,0,-1)),(10,(0,-1,1,0,1,0)),(1,(0,0,-1,-1,0,1)),(-1,(0,0,-1,0,-1,0)),(280,(0,0,-1,0,0,0)),(1,(0,0,-1,1,0,-1)),(280,(0,0,0,-1,0,1))]
def typedRow435 : LPoly := [(8,(0,0,0,0,-1,0)),(12685,(0,0,0,0,0,0)),(8,(0,0,0,0,1,0)),(280,(0,0,0,1,0,-1)),(1,(0,0,1,-1,0,1)),(280,(0,0,1,0,0,0)),(-1,(0,0,1,0,1,0)),(1,(0,0,1,1,0,-1)),(10,(0,1,-1,0,-1,0)),(1,(0,1,0,-1,0,1)),(202,(0,1,0,0,-1,0)),(194,(0,1,0,0,0,0)),(10,(0,1,0,1,-1,-1)),(1,(0,1,0,1,0,-1)),(10,(0,1,1,0,0,0)),(8,(1,-1,0,-1,0,0)),(1,(1,0,-1,-1,0,0)),(-1,(1,0,0,-1,-1,0)),(194,(1,0,0,-1,0,0)),(10,(1,0,0,0,0,-1))]
def typedRow436 : LPoly := [(1,(1,0,1,-1,0,0)),(8,(1,1,0,-1,-1,0)),(-1,(1,1,0,0,-1,-1))]
def typedRow437 : LPoly := (typedRow434++(typedRow435++typedRow436))
def typedRow438 : LPoly := [(-6,(-1,-1,0,0,1,1)),(22,(-1,-1,0,1,1,0)),(1,(-1,-1,1,1,1,0)),(6,(-1,0,-1,1,0,0)),(33,(-1,0,0,0,0,1)),(1,(-1,0,0,0,1,1)),(250,(-1,0,0,1,0,0)),(-4,(-1,0,0,1,1,0)),(6,(-1,0,1,1,0,0)),(1,(-1,0,1,1,1,0)),(1,(-1,1,0,0,0,1)),(21,(-1,1,0,1,0,0)),(1,(-1,1,1,1,0,0)),(33,(0,-1,-1,0,0,0)),(6,(0,-1,0,-1,0,1)),(34,(0,-1,0,-1,1,1)),(250,(0,-1,0,0,0,0)),(272,(0,-1,0,0,1,0)),(6,(0,-1,0,1,0,-1)),(1,(0,-1,1,-1,1,1))]
def typedRow439 : LPoly := [(34,(0,-1,1,0,1,0)),(7,(0,0,-1,-1,0,1)),(-6,(0,0,-1,0,-1,0)),(396,(0,0,-1,0,0,0)),(7,(0,0,-1,1,0,-1)),(396,(0,0,0,-1,0,1)),(1,(0,0,0,-1,1,1)),(22,(0,0,0,0,-1,0)),(8823,(0,0,0,0,0,0)),(22,(0,0,0,0,1,0)),(1,(0,0,0,1,-1,-1)),(396,(0,0,0,1,0,-1)),(7,(0,0,1,-1,0,1)),(396,(0,0,1,0,0,0)),(-6,(0,0,1,0,1,0)),(7,(0,0,1,1,0,-1)),(34,(0,1,-1,0,-1,0)),(1,(0,1,-1,1,-1,-1)),(6,(0,1,0,-1,0,1)),(272,(0,1,0,0,-1,0))]
def typedRow440 : LPoly := [(250,(0,1,0,0,0,0)),(34,(0,1,0,1,-1,-1)),(6,(0,1,0,1,0,-1)),(33,(0,1,1,0,0,0)),(1,(1,-1,-1,-1,0,0)),(21,(1,-1,0,-1,0,0)),(1,(1,-1,0,0,0,-1)),(1,(1,0,-1,-1,-1,0)),(6,(1,0,-1,-1,0,0)),(-4,(1,0,0,-1,-1,0)),(250,(1,0,0,-1,0,0)),(1,(1,0,0,0,-1,-1)),(33,(1,0,0,0,0,-1)),(6,(1,0,1,-1,0,0)),(1,(1,1,-1,-1,-1,0)),(22,(1,1,0,-1,-1,0)),(-6,(1,1,0,0,-1,-1))]
def typedRow441 : LPoly := (typedRow438++(typedRow439++typedRow440))
def typedRow442 : LPoly := [(-10,(-1,-1,0,0,1,1)),(24,(-1,-1,0,1,1,0)),(-1,(-1,-1,1,0,1,1)),(4,(-1,-1,1,1,1,0)),(1,(-1,0,-1,0,0,1)),(11,(-1,0,-1,1,0,0)),(41,(-1,0,0,0,0,1)),(3,(-1,0,0,0,1,1)),(147,(-1,0,0,1,0,0)),(-4,(-1,0,0,1,1,0)),(1,(-1,0,1,0,0,1)),(-1,(-1,0,1,0,1,1)),(11,(-1,0,1,1,0,0)),(3,(-1,0,1,1,1,0)),(4,(-1,1,0,0,0,1)),(20,(-1,1,0,1,0,0)),(4,(-1,1,1,1,0,0)),(1,(0,-1,-1,-1,0,1)),(41,(0,-1,-1,0,0,0)),(1,(0,-1,-1,1,0,-1))]
def typedRow443 : LPoly := [(11,(0,-1,0,-1,0,1)),(45,(0,-1,0,-1,1,1)),(147,(0,-1,0,0,0,0)),(172,(0,-1,0,0,1,0)),(11,(0,-1,0,1,0,-1)),(6,(0,-1,1,-1,1,1)),(45,(0,-1,1,0,1,0)),(12,(0,0,-1,-1,0,1)),(-10,(0,0,-1,0,-1,0)),(251,(0,0,-1,0,0,0)),(-1,(0,0,-1,1,-1,-1)),(12,(0,0,-1,1,0,-1)),(251,(0,0,0,-1,0,1)),(4,(0,0,0,-1,1,1)),(24,(0,0,0,0,-1,0)),(3045,(0,0,0,0,0,0)),(24,(0,0,0,0,1,0)),(4,(0,0,0,1,-1,-1)),(251,(0,0,0,1,0,-1)),(12,(0,0,1,-1,0,1))]
def typedRow444 : LPoly := [(-1,(0,0,1,-1,1,1)),(251,(0,0,1,0,0,0)),(-10,(0,0,1,0,1,0)),(12,(0,0,1,1,0,-1)),(45,(0,1,-1,0,-1,0)),(6,(0,1,-1,1,-1,-1)),(11,(0,1,0,-1,0,1)),(172,(0,1,0,0,-1,0)),(147,(0,1,0,0,0,0)),(45,(0,1,0,1,-1,-1)),(11,(0,1,0,1,0,-1)),(1,(0,1,1,-1,0,1)),(41,(0,1,1,0,0,0)),(1,(0,1,1,1,0,-1)),(4,(1,-1,-1,-1,0,0)),(20,(1,-1,0,-1,0,0)),(4,(1,-1,0,0,0,-1)),(3,(1,0,-1,-1,-1,0)),(11,(1,0,-1,-1,0,0)),(-1,(1,0,-1,0,-1,-1))]
def typedRow445 : LPoly := [(1,(1,0,-1,0,0,-1)),(-4,(1,0,0,-1,-1,0)),(147,(1,0,0,-1,0,0)),(3,(1,0,0,0,-1,-1)),(41,(1,0,0,0,0,-1)),(11,(1,0,1,-1,0,0)),(1,(1,0,1,0,0,-1)),(4,(1,1,-1,-1,-1,0)),(-1,(1,1,-1,0,-1,-1)),(24,(1,1,0,-1,-1,0)),(-10,(1,1,0,0,-1,-1))]
def typedRow446 : LPoly := ((typedRow442++typedRow443)++(typedRow444++typedRow445))
def typedRow447 : LPoly := [(-4,(-1,-1,0,0,1,1)),(8,(-1,-1,0,1,1,0)),(-2,(-1,-1,1,0,1,1)),(4,(-1,-1,1,1,1,0)),(2,(-1,0,-1,0,0,1)),(6,(-1,0,-1,1,0,0)),(15,(-1,0,0,0,0,1)),(2,(-1,0,0,0,1,1)),(29,(-1,0,0,1,0,0)),(2,(-1,0,1,0,0,1)),(-2,(-1,0,1,0,1,1)),(6,(-1,0,1,1,0,0)),(2,(-1,0,1,1,1,0)),(3,(-1,1,0,0,0,1)),(5,(-1,1,0,1,0,0)),(1,(-1,1,1,0,0,1)),(3,(-1,1,1,1,0,0)),(2,(0,-1,-1,-1,0,1)),(15,(0,-1,-1,0,0,0)),(2,(0,-1,-1,1,0,-1))]
def typedRow448 : LPoly := [(6,(0,-1,0,-1,0,1)),(18,(0,-1,0,-1,1,1)),(29,(0,-1,0,0,0,0)),(40,(0,-1,0,0,1,0)),(6,(0,-1,0,1,0,-1)),(8,(0,-1,1,-1,1,1)),(18,(0,-1,1,0,1,0)),(4,(0,0,-1,-1,0,1)),(-4,(0,0,-1,0,-1,0)),(53,(0,0,-1,0,0,0)),(-2,(0,0,-1,1,-1,-1)),(4,(0,0,-1,1,0,-1)),(53,(0,0,0,-1,0,1)),(4,(0,0,0,-1,1,1)),(8,(0,0,0,0,-1,0)),(379,(0,0,0,0,0,0)),(8,(0,0,0,0,1,0)),(4,(0,0,0,1,-1,-1)),(53,(0,0,0,1,0,-1)),(4,(0,0,1,-1,0,1))]
def typedRow449 : LPoly := [(-2,(0,0,1,-1,1,1)),(53,(0,0,1,0,0,0)),(-4,(0,0,1,0,1,0)),(4,(0,0,1,1,0,-1)),(18,(0,1,-1,0,-1,0)),(8,(0,1,-1,1,-1,-1)),(6,(0,1,0,-1,0,1)),(40,(0,1,0,0,-1,0)),(29,(0,1,0,0,0,0)),(18,(0,1,0,1,-1,-1)),(6,(0,1,0,1,0,-1)),(2,(0,1,1,-1,0,1)),(15,(0,1,1,0,0,0)),(2,(0,1,1,1,0,-1)),(3,(1,-1,-1,-1,0,0)),(1,(1,-1,-1,0,0,-1)),(5,(1,-1,0,-1,0,0)),(3,(1,-1,0,0,0,-1)),(2,(1,0,-1,-1,-1,0)),(6,(1,0,-1,-1,0,0))]
def typedRow450 : LPoly := [(-2,(1,0,-1,0,-1,-1)),(2,(1,0,-1,0,0,-1)),(29,(1,0,0,-1,0,0)),(2,(1,0,0,0,-1,-1)),(15,(1,0,0,0,0,-1)),(6,(1,0,1,-1,0,0)),(2,(1,0,1,0,0,-1)),(4,(1,1,-1,-1,-1,0)),(-2,(1,1,-1,0,-1,-1)),(8,(1,1,0,-1,-1,0)),(-4,(1,1,0,0,-1,-1))]
def typedRow451 : LPoly := ((typedRow447++typedRow448)++(typedRow449++typedRow450))
def SixDet23S1_1_2_3_4_5_6_7_8_9Val : UPoly := [(0,typedRow426),(1,typedRow427),(2,typedRow428),(3,typedRow429),(4,typedRow430),(5,typedRow433),(6,typedRow437),(7,typedRow441),(8,typedRow446),(9,typedRow451)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet23S1_1_2_3_4_5_6_7_8_9 : detFuel 9 SixDet23M [1, 2, 3, 4, 5, 6, 7, 8, 9] 1 = SixDet23S1_1_2_3_4_5_6_7_8_9Val := by
  change addUP (mulEntry (Entry.diag 3) (detFuel 8 SixDet23M [2, 3, 4, 5, 6, 7, 8, 9] 2)) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 8 SixDet23M [1, 2, 4, 5, 6, 7, 8, 9] 2)) (addUP (negUP (mulEntry (Entry.off (1, 0, 0, 0, 0, 0)) (detFuel 8 SixDet23M [1, 2, 3, 5, 6, 7, 8, 9] 2))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 8 SixDet23M [1, 2, 3, 4, 6, 7, 8, 9] 2)) ([])))) = SixDet23S1_1_2_3_4_5_6_7_8_9Val
  rw [SixDet23S2_2_3_4_5_6_7_8_9, SixDet23S2_1_2_4_5_6_7_8_9, SixDet23S2_1_2_3_5_6_7_8_9, SixDet23S2_1_2_3_4_6_7_8_9]
  all_goals decide +kernel

def typedRow452 : LPoly := [(1,(0,0,0,0,0,0))]
def typedRow453 : LPoly := [(27,(0,0,0,0,0,0))]
def typedRow454 : LPoly := [(311,(0,0,0,0,0,0))]
def typedRow455 : LPoly := [(1,(-1,0,0,1,0,0)),(1,(0,-1,0,0,0,0)),(1,(0,-1,0,0,1,0)),(1,(0,0,-1,0,0,0)),(1,(0,0,0,-1,0,1)),(2005,(0,0,0,0,0,0)),(1,(0,0,0,1,0,-1)),(1,(0,0,1,0,0,0)),(1,(0,1,0,0,-1,0)),(1,(0,1,0,0,0,0)),(1,(1,0,0,-1,0,0))]
def typedRow456 : LPoly := [(16,(-1,0,0,1,0,0)),(16,(0,-1,0,0,0,0)),(16,(0,-1,0,0,1,0)),(18,(0,0,-1,0,0,0)),(18,(0,0,0,-1,0,1)),(7974,(0,0,0,0,0,0)),(18,(0,0,0,1,0,-1)),(18,(0,0,1,0,0,0)),(16,(0,1,0,0,-1,0)),(16,(0,1,0,0,0,0)),(16,(1,0,0,-1,0,0))]
def typedRow457 : LPoly := [(1,(-1,-1,0,1,1,0)),(1,(-1,0,0,0,0,1)),(103,(-1,0,0,1,0,0)),(1,(-1,1,0,1,0,0)),(1,(0,-1,-1,0,0,0)),(1,(0,-1,0,-1,1,1)),(103,(0,-1,0,0,0,0)),(104,(0,-1,0,0,1,0)),(1,(0,-1,1,0,1,0)),(129,(0,0,-1,0,0,0)),(129,(0,0,0,-1,0,1)),(1,(0,0,0,0,-1,0)),(20314,(0,0,0,0,0,0)),(1,(0,0,0,0,1,0)),(129,(0,0,0,1,0,-1)),(129,(0,0,1,0,0,0)),(1,(0,1,-1,0,-1,0)),(104,(0,1,0,0,-1,0)),(103,(0,1,0,0,0,0)),(1,(0,1,0,1,-1,-1))]
def typedRow458 : LPoly := [(1,(0,1,1,0,0,0)),(1,(1,-1,0,-1,0,0)),(103,(1,0,0,-1,0,0)),(1,(1,0,0,0,0,-1)),(1,(1,1,0,-1,-1,0))]
def typedRow459 : LPoly := (typedRow457++typedRow458)
def typedRow460 : LPoly := [(-1,(-1,-1,0,0,1,1)),(10,(-1,-1,0,1,1,0)),(1,(-1,0,-1,1,0,0)),(12,(-1,0,0,0,0,1)),(344,(-1,0,0,1,0,0)),(-1,(-1,0,0,1,1,0)),(1,(-1,0,1,1,0,0)),(10,(-1,1,0,1,0,0)),(12,(0,-1,-1,0,0,0)),(1,(0,-1,0,-1,0,1)),(12,(0,-1,0,-1,1,1)),(344,(0,-1,0,0,0,0)),(354,(0,-1,0,0,1,0)),(1,(0,-1,0,1,0,-1)),(12,(0,-1,1,0,1,0)),(1,(0,0,-1,-1,0,1)),(-1,(0,0,-1,0,-1,0)),(474,(0,0,-1,0,0,0)),(1,(0,0,-1,1,0,-1)),(474,(0,0,0,-1,0,1))]
def typedRow461 : LPoly := [(10,(0,0,0,0,-1,0)),(33281,(0,0,0,0,0,0)),(10,(0,0,0,0,1,0)),(474,(0,0,0,1,0,-1)),(1,(0,0,1,-1,0,1)),(474,(0,0,1,0,0,0)),(-1,(0,0,1,0,1,0)),(1,(0,0,1,1,0,-1)),(12,(0,1,-1,0,-1,0)),(1,(0,1,0,-1,0,1)),(354,(0,1,0,0,-1,0)),(344,(0,1,0,0,0,0)),(12,(0,1,0,1,-1,-1)),(1,(0,1,0,1,0,-1)),(12,(0,1,1,0,0,0)),(10,(1,-1,0,-1,0,0)),(1,(1,0,-1,-1,0,0)),(-1,(1,0,0,-1,-1,0)),(344,(1,0,0,-1,0,0)),(12,(1,0,0,0,0,-1))]
def typedRow462 : LPoly := [(1,(1,0,1,-1,0,0)),(10,(1,1,0,-1,-1,0)),(-1,(1,1,0,0,-1,-1))]
def typedRow463 : LPoly := (typedRow460++(typedRow461++typedRow462))
def typedRow464 : LPoly := [(-8,(-1,-1,0,0,1,1)),(38,(-1,-1,0,1,1,0)),(1,(-1,-1,1,1,1,0)),(8,(-1,0,-1,1,0,0)),(53,(-1,0,0,0,0,1)),(1,(-1,0,0,0,1,1)),(638,(-1,0,0,1,0,0)),(-6,(-1,0,0,1,1,0)),(8,(-1,0,1,1,0,0)),(1,(-1,0,1,1,1,0)),(1,(-1,1,0,0,0,1)),(37,(-1,1,0,1,0,0)),(1,(-1,1,1,1,0,0)),(53,(0,-1,-1,0,0,0)),(8,(0,-1,0,-1,0,1)),(54,(0,-1,0,-1,1,1)),(638,(0,-1,0,0,0,0)),(676,(0,-1,0,0,1,0)),(8,(0,-1,0,1,0,-1)),(1,(0,-1,1,-1,1,1))]
def typedRow465 : LPoly := [(54,(0,-1,1,0,1,0)),(9,(0,0,-1,-1,0,1)),(-8,(0,0,-1,0,-1,0)),(956,(0,0,-1,0,0,0)),(9,(0,0,-1,1,0,-1)),(956,(0,0,0,-1,0,1)),(1,(0,0,0,-1,1,1)),(38,(0,0,0,0,-1,0)),(34193,(0,0,0,0,0,0)),(38,(0,0,0,0,1,0)),(1,(0,0,0,1,-1,-1)),(956,(0,0,0,1,0,-1)),(9,(0,0,1,-1,0,1)),(956,(0,0,1,0,0,0)),(-8,(0,0,1,0,1,0)),(9,(0,0,1,1,0,-1)),(54,(0,1,-1,0,-1,0)),(1,(0,1,-1,1,-1,-1)),(8,(0,1,0,-1,0,1)),(676,(0,1,0,0,-1,0))]
def typedRow466 : LPoly := [(638,(0,1,0,0,0,0)),(54,(0,1,0,1,-1,-1)),(8,(0,1,0,1,0,-1)),(53,(0,1,1,0,0,0)),(1,(1,-1,-1,-1,0,0)),(37,(1,-1,0,-1,0,0)),(1,(1,-1,0,0,0,-1)),(1,(1,0,-1,-1,-1,0)),(8,(1,0,-1,-1,0,0)),(-6,(1,0,0,-1,-1,0)),(638,(1,0,0,-1,0,0)),(1,(1,0,0,0,-1,-1)),(53,(1,0,0,0,0,-1)),(8,(1,0,1,-1,0,0)),(1,(1,1,-1,-1,-1,0)),(38,(1,1,0,-1,-1,0)),(-8,(1,1,0,0,-1,-1))]
def typedRow467 : LPoly := (typedRow464++(typedRow465++typedRow466))
def typedRow468 : LPoly := [(-22,(-1,-1,0,0,1,1)),(68,(-1,-1,0,1,1,0)),(-1,(-1,-1,1,0,1,1)),(6,(-1,-1,1,1,1,0)),(1,(-1,0,-1,0,0,1)),(23,(-1,0,-1,1,0,0)),(107,(-1,0,0,0,0,1)),(5,(-1,0,0,0,1,1)),(647,(-1,0,0,1,0,0)),(-12,(-1,0,0,1,1,0)),(1,(-1,0,1,0,0,1)),(-1,(-1,0,1,0,1,1)),(23,(-1,0,1,1,0,0)),(5,(-1,0,1,1,1,0)),(6,(-1,1,0,0,0,1)),(62,(-1,1,0,1,0,0)),(6,(-1,1,1,1,0,0)),(1,(0,-1,-1,-1,0,1)),(107,(0,-1,-1,0,0,0)),(1,(0,-1,-1,1,0,-1))]
def typedRow469 : LPoly := [(23,(0,-1,0,-1,0,1)),(113,(0,-1,0,-1,1,1)),(647,(0,-1,0,0,0,0)),(716,(0,-1,0,0,1,0)),(23,(0,-1,0,1,0,-1)),(8,(0,-1,1,-1,1,1)),(113,(0,-1,1,0,1,0)),(26,(0,0,-1,-1,0,1)),(-22,(0,0,-1,0,-1,0)),(1043,(0,0,-1,0,0,0)),(-1,(0,0,-1,1,-1,-1)),(26,(0,0,-1,1,0,-1)),(1043,(0,0,0,-1,0,1)),(6,(0,0,0,-1,1,1)),(68,(0,0,0,0,-1,0)),(20691,(0,0,0,0,0,0)),(68,(0,0,0,0,1,0)),(6,(0,0,0,1,-1,-1)),(1043,(0,0,0,1,0,-1)),(26,(0,0,1,-1,0,1))]
def typedRow470 : LPoly := [(-1,(0,0,1,-1,1,1)),(1043,(0,0,1,0,0,0)),(-22,(0,0,1,0,1,0)),(26,(0,0,1,1,0,-1)),(113,(0,1,-1,0,-1,0)),(8,(0,1,-1,1,-1,-1)),(23,(0,1,0,-1,0,1)),(716,(0,1,0,0,-1,0)),(647,(0,1,0,0,0,0)),(113,(0,1,0,1,-1,-1)),(23,(0,1,0,1,0,-1)),(1,(0,1,1,-1,0,1)),(107,(0,1,1,0,0,0)),(1,(0,1,1,1,0,-1)),(6,(1,-1,-1,-1,0,0)),(62,(1,-1,0,-1,0,0)),(6,(1,-1,0,0,0,-1)),(5,(1,0,-1,-1,-1,0)),(23,(1,0,-1,-1,0,0)),(-1,(1,0,-1,0,-1,-1))]
def typedRow471 : LPoly := [(1,(1,0,-1,0,0,-1)),(-12,(1,0,0,-1,-1,0)),(647,(1,0,0,-1,0,0)),(5,(1,0,0,0,-1,-1)),(107,(1,0,0,0,0,-1)),(23,(1,0,1,-1,0,0)),(1,(1,0,1,0,0,-1)),(6,(1,1,-1,-1,-1,0)),(-1,(1,1,-1,0,-1,-1)),(68,(1,1,0,-1,-1,0)),(-22,(1,1,0,0,-1,-1))]
def typedRow472 : LPoly := ((typedRow468++typedRow469)++(typedRow470++typedRow471))
def typedRow473 : LPoly := [(-24,(-1,-1,0,0,1,1)),(56,(-1,-1,0,1,1,0)),(-4,(-1,-1,1,0,1,1)),(12,(-1,-1,1,1,1,0)),(4,(-1,0,-1,0,0,1)),(28,(-1,0,-1,1,0,0)),(97,(-1,0,0,0,0,1)),(8,(-1,0,0,0,1,1)),(323,(-1,0,0,1,0,0)),(-8,(-1,0,0,1,1,0)),(4,(-1,0,1,0,0,1)),(-4,(-1,0,1,0,1,1)),(28,(-1,0,1,1,0,0)),(8,(-1,0,1,1,1,0)),(11,(-1,1,0,0,0,1)),(45,(-1,1,0,1,0,0)),(1,(-1,1,1,0,0,1)),(11,(-1,1,1,1,0,0)),(4,(0,-1,-1,-1,0,1)),(97,(0,-1,-1,0,0,0))]
def typedRow474 : LPoly := [(4,(0,-1,-1,1,0,-1)),(28,(0,-1,0,-1,0,1)),(108,(0,-1,0,-1,1,1)),(323,(0,-1,0,0,0,0)),(384,(0,-1,0,0,1,0)),(28,(0,-1,0,1,0,-1)),(20,(0,-1,1,-1,1,1)),(108,(0,-1,1,0,1,0)),(28,(0,0,-1,-1,0,1)),(-24,(0,0,-1,0,-1,0)),(555,(0,0,-1,0,0,0)),(-4,(0,0,-1,1,-1,-1)),(28,(0,0,-1,1,0,-1)),(555,(0,0,0,-1,0,1)),(12,(0,0,0,-1,1,1)),(56,(0,0,0,0,-1,0)),(6469,(0,0,0,0,0,0)),(56,(0,0,0,0,1,0)),(12,(0,0,0,1,-1,-1)),(555,(0,0,0,1,0,-1))]
def typedRow475 : LPoly := [(28,(0,0,1,-1,0,1)),(-4,(0,0,1,-1,1,1)),(555,(0,0,1,0,0,0)),(-24,(0,0,1,0,1,0)),(28,(0,0,1,1,0,-1)),(108,(0,1,-1,0,-1,0)),(20,(0,1,-1,1,-1,-1)),(28,(0,1,0,-1,0,1)),(384,(0,1,0,0,-1,0)),(323,(0,1,0,0,0,0)),(108,(0,1,0,1,-1,-1)),(28,(0,1,0,1,0,-1)),(4,(0,1,1,-1,0,1)),(97,(0,1,1,0,0,0)),(4,(0,1,1,1,0,-1)),(11,(1,-1,-1,-1,0,0)),(1,(1,-1,-1,0,0,-1)),(45,(1,-1,0,-1,0,0)),(11,(1,-1,0,0,0,-1)),(8,(1,0,-1,-1,-1,0))]
def typedRow476 : LPoly := [(28,(1,0,-1,-1,0,0)),(-4,(1,0,-1,0,-1,-1)),(4,(1,0,-1,0,0,-1)),(-8,(1,0,0,-1,-1,0)),(323,(1,0,0,-1,0,0)),(8,(1,0,0,0,-1,-1)),(97,(1,0,0,0,0,-1)),(28,(1,0,1,-1,0,0)),(4,(1,0,1,0,0,-1)),(12,(1,1,-1,-1,-1,0)),(-4,(1,1,-1,0,-1,-1)),(56,(1,1,0,-1,-1,0)),(-24,(1,1,0,0,-1,-1))]
def typedRow477 : LPoly := ((typedRow473++typedRow474)++(typedRow475++typedRow476))
def typedRow478 : LPoly := [(-8,(-1,-1,0,0,1,1)),(16,(-1,-1,0,1,1,0)),(-4,(-1,-1,1,0,1,1)),(8,(-1,-1,1,1,1,0)),(4,(-1,0,-1,0,0,1)),(12,(-1,0,-1,1,0,0)),(30,(-1,0,0,0,0,1)),(4,(-1,0,0,0,1,1)),(58,(-1,0,0,1,0,0)),(4,(-1,0,1,0,0,1)),(-4,(-1,0,1,0,1,1)),(12,(-1,0,1,1,0,0)),(4,(-1,0,1,1,1,0)),(6,(-1,1,0,0,0,1)),(10,(-1,1,0,1,0,0)),(2,(-1,1,1,0,0,1)),(6,(-1,1,1,1,0,0)),(4,(0,-1,-1,-1,0,1)),(30,(0,-1,-1,0,0,0)),(4,(0,-1,-1,1,0,-1))]
def typedRow479 : LPoly := [(12,(0,-1,0,-1,0,1)),(36,(0,-1,0,-1,1,1)),(58,(0,-1,0,0,0,0)),(80,(0,-1,0,0,1,0)),(12,(0,-1,0,1,0,-1)),(16,(0,-1,1,-1,1,1)),(36,(0,-1,1,0,1,0)),(8,(0,0,-1,-1,0,1)),(-8,(0,0,-1,0,-1,0)),(106,(0,0,-1,0,0,0)),(-4,(0,0,-1,1,-1,-1)),(8,(0,0,-1,1,0,-1)),(106,(0,0,0,-1,0,1)),(8,(0,0,0,-1,1,1)),(16,(0,0,0,0,-1,0)),(758,(0,0,0,0,0,0)),(16,(0,0,0,0,1,0)),(8,(0,0,0,1,-1,-1)),(106,(0,0,0,1,0,-1)),(8,(0,0,1,-1,0,1))]
def typedRow480 : LPoly := [(-4,(0,0,1,-1,1,1)),(106,(0,0,1,0,0,0)),(-8,(0,0,1,0,1,0)),(8,(0,0,1,1,0,-1)),(36,(0,1,-1,0,-1,0)),(16,(0,1,-1,1,-1,-1)),(12,(0,1,0,-1,0,1)),(80,(0,1,0,0,-1,0)),(58,(0,1,0,0,0,0)),(36,(0,1,0,1,-1,-1)),(12,(0,1,0,1,0,-1)),(4,(0,1,1,-1,0,1)),(30,(0,1,1,0,0,0)),(4,(0,1,1,1,0,-1)),(6,(1,-1,-1,-1,0,0)),(2,(1,-1,-1,0,0,-1)),(10,(1,-1,0,-1,0,0)),(6,(1,-1,0,0,0,-1)),(4,(1,0,-1,-1,-1,0)),(12,(1,0,-1,-1,0,0))]
def typedRow481 : LPoly := [(-4,(1,0,-1,0,-1,-1)),(4,(1,0,-1,0,0,-1)),(58,(1,0,0,-1,0,0)),(4,(1,0,0,0,-1,-1)),(30,(1,0,0,0,0,-1)),(12,(1,0,1,-1,0,0)),(4,(1,0,1,0,0,-1)),(8,(1,1,-1,-1,-1,0)),(-4,(1,1,-1,0,-1,-1)),(16,(1,1,0,-1,-1,0)),(-8,(1,1,0,0,-1,-1))]
def typedRow482 : LPoly := ((typedRow478++typedRow479)++(typedRow480++typedRow481))
def SixDet23RootTerm0Val : UPoly := [(0,typedRow452),(1,typedRow453),(2,typedRow454),(3,typedRow455),(4,typedRow456),(5,typedRow459),(6,typedRow463),(7,typedRow467),(8,typedRow472),(9,typedRow477),(10,typedRow482)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet23RootTerm0Eq : mulEntry (Entry.diag 2) SixDet23S1_1_2_3_4_5_6_7_8_9Val = SixDet23RootTerm0Val := by decide +kernel

def typedRow483 : LPoly := [(-1,(0,0,0,0,0,0))]
def typedRow484 : LPoly := [(-22,(0,0,0,0,0,0)),(1,(1,0,0,0,0,0))]
def typedRow485 : LPoly := [(-198,(0,0,0,0,0,0)),(18,(1,0,0,0,0,0))]
def typedRow486 : LPoly := [(-1,(-1,0,0,1,0,0)),(-1,(0,-1,0,0,1,0)),(-1,(0,0,-1,0,0,0)),(-1,(0,0,0,-1,0,1)),(-944,(0,0,0,0,0,0)),(-1,(0,0,0,1,0,-1)),(1,(0,0,0,1,0,0)),(-1,(0,0,1,0,0,0)),(-1,(0,1,0,0,-1,0)),(-1,(1,0,0,-1,0,0)),(127,(1,0,0,0,0,0)),(1,(1,1,0,0,0,0))]
def typedRow487 : LPoly := [(-12,(-1,0,0,1,0,0)),(-11,(0,-1,0,0,1,0)),(-13,(0,0,-1,0,0,0)),(-13,(0,0,0,-1,0,1)),(-2577,(0,0,0,0,0,0)),(-13,(0,0,0,1,0,-1)),(12,(0,0,0,1,0,0)),(-13,(0,0,1,0,0,0)),(-11,(0,1,0,0,-1,0)),(-1,(0,1,0,1,0,0)),(1,(1,-1,0,0,1,0)),(1,(1,0,-1,0,0,0)),(-12,(1,0,0,-1,0,0)),(1,(1,0,0,-1,0,1)),(448,(1,0,0,0,0,0)),(1,(1,0,0,1,0,-1)),(1,(1,0,1,0,0,0)),(1,(1,1,0,0,-1,0)),(12,(1,1,0,0,0,0))]
def typedRow488 : LPoly := [(-1,(-1,-1,0,1,1,0)),(-1,(-1,0,0,0,0,1)),(-52,(-1,0,0,1,0,0)),(-1,(0,-1,0,-1,1,1)),(-45,(0,-1,0,0,1,0)),(1,(0,-1,0,1,1,0)),(-1,(0,-1,1,0,1,0)),(-60,(0,0,-1,0,0,0)),(-61,(0,0,0,-1,0,1)),(-4057,(0,0,0,0,0,0)),(1,(0,0,0,0,0,1)),(-61,(0,0,0,1,0,-1)),(52,(0,0,0,1,0,0)),(1,(0,0,0,1,1,0)),(-60,(0,0,1,0,0,0)),(-1,(0,1,-1,0,-1,0)),(-45,(0,1,0,0,-1,0)),(-1,(0,1,0,1,-1,-1)),(-8,(0,1,0,1,0,0)),(8,(1,-1,0,0,1,0))]
def typedRow489 : LPoly := [(9,(1,0,-1,0,0,0)),(-52,(1,0,0,-1,0,0)),(9,(1,0,0,-1,0,1)),(-1,(1,0,0,0,0,-1)),(835,(1,0,0,0,0,0)),(1,(1,0,0,0,1,0)),(9,(1,0,0,1,0,-1)),(9,(1,0,1,0,0,0)),(-1,(1,1,0,-1,-1,0)),(8,(1,1,0,0,-1,0)),(52,(1,1,0,0,0,0)),(1,(1,1,1,0,0,0))]
def typedRow490 : LPoly := (typedRow488++typedRow489)
def typedRow491 : LPoly := [(1,(-1,-1,0,0,1,1)),(-6,(-1,-1,0,1,1,0)),(-1,(-1,0,-1,1,0,0)),(-8,(-1,0,0,0,0,1)),(-99,(-1,0,0,1,0,0)),(-1,(-1,0,1,1,0,0)),(-7,(0,-1,0,-1,1,1)),(-84,(0,-1,0,0,1,0)),(-1,(0,-1,0,0,1,1)),(6,(0,-1,0,1,1,0)),(-7,(0,-1,1,0,1,0)),(-1,(0,0,-1,-1,0,1)),(-119,(0,0,-1,0,0,0)),(-1,(0,0,-1,1,0,-1)),(1,(0,0,-1,1,0,0)),(-126,(0,0,0,-1,0,1)),(-3516,(0,0,0,0,0,0)),(8,(0,0,0,0,0,1)),(-1,(0,0,0,0,1,1)),(-126,(0,0,0,1,0,-1))]
def typedRow492 : LPoly := [(99,(0,0,0,1,0,0)),(5,(0,0,0,1,1,0)),(-1,(0,0,1,-1,0,1)),(-119,(0,0,1,0,0,0)),(-1,(0,0,1,1,0,-1)),(1,(0,0,1,1,0,0)),(-1,(0,0,1,1,1,0)),(-7,(0,1,-1,0,-1,0)),(-84,(0,1,0,0,-1,0)),(-1,(0,1,0,0,0,1)),(-7,(0,1,0,1,-1,-1)),(-21,(0,1,0,1,0,0)),(-1,(0,1,1,1,0,0)),(1,(1,-1,0,-1,1,1)),(22,(1,-1,0,0,1,0)),(1,(1,-1,1,0,1,0)),(-1,(1,0,-1,-1,0,0)),(24,(1,0,-1,0,0,0)),(-99,(1,0,0,-1,0,0)),(24,(1,0,0,-1,0,1))]
def typedRow493 : LPoly := [(-8,(1,0,0,0,0,-1)),(798,(1,0,0,0,0,0)),(6,(1,0,0,0,1,0)),(24,(1,0,0,1,0,-1)),(-1,(1,0,1,-1,0,0)),(24,(1,0,1,0,0,0)),(-1,(1,0,1,0,1,0)),(1,(1,1,-1,0,-1,0)),(-6,(1,1,0,-1,-1,0)),(1,(1,1,0,-1,0,1)),(1,(1,1,0,0,-1,-1)),(22,(1,1,0,0,-1,0)),(99,(1,1,0,0,0,0)),(1,(1,1,0,1,-1,-1)),(1,(1,1,0,1,0,-1)),(8,(1,1,1,0,0,0))]
def typedRow494 : LPoly := (typedRow491++(typedRow492++typedRow493))
def typedRow495 : LPoly := [(4,(-1,-1,0,0,1,1)),(-11,(-1,-1,0,1,1,0)),(-1,(-1,-1,1,1,1,0)),(-4,(-1,0,-1,1,0,0)),(-18,(-1,0,0,0,0,1)),(-79,(-1,0,0,1,0,0)),(-4,(-1,0,1,1,0,0)),(-15,(0,-1,0,-1,1,1)),(-70,(0,-1,0,0,1,0)),(-4,(0,-1,0,0,1,1)),(11,(0,-1,0,1,1,0)),(-1,(0,-1,1,-1,1,1)),(-14,(0,-1,1,0,1,0)),(1,(0,-1,1,1,1,0)),(-4,(0,0,-1,-1,0,1)),(-96,(0,0,-1,0,0,0)),(-4,(0,0,-1,1,0,-1)),(4,(0,0,-1,1,0,0)),(-110,(0,0,0,-1,0,1)),(-1489,(0,0,0,0,0,0))]
def typedRow496 : LPoly := [(18,(0,0,0,0,0,1)),(-4,(0,0,0,0,1,1)),(-110,(0,0,0,1,0,-1)),(79,(0,0,0,1,0,0)),(8,(0,0,0,1,1,0)),(-4,(0,0,1,-1,0,1)),(-96,(0,0,1,0,0,0)),(1,(0,0,1,0,1,1)),(-4,(0,0,1,1,0,-1)),(4,(0,0,1,1,0,0)),(-4,(0,0,1,1,1,0)),(-14,(0,1,-1,0,-1,0)),(-1,(0,1,-1,1,-1,-1)),(-70,(0,1,0,0,-1,0)),(-4,(0,1,0,0,0,1)),(-15,(0,1,0,1,-1,-1)),(-20,(0,1,0,1,0,0)),(-4,(0,1,1,1,0,0)),(4,(1,-1,0,-1,1,1)),(24,(1,-1,0,0,1,0))]
def typedRow497 : LPoly := [(4,(1,-1,1,0,1,0)),(-4,(1,0,-1,-1,0,0)),(1,(1,0,-1,-1,0,1)),(20,(1,0,-1,0,0,0)),(1,(1,0,-1,1,0,-1)),(-79,(1,0,0,-1,0,0)),(20,(1,0,0,-1,0,1)),(1,(1,0,0,-1,1,1)),(-18,(1,0,0,0,0,-1)),(349,(1,0,0,0,0,0)),(11,(1,0,0,0,1,0)),(20,(1,0,0,1,0,-1)),(-4,(1,0,1,-1,0,0)),(1,(1,0,1,-1,0,1)),(20,(1,0,1,0,0,0)),(-4,(1,0,1,0,1,0)),(1,(1,0,1,1,0,-1)),(-1,(1,1,-1,-1,-1,0)),(4,(1,1,-1,0,-1,0)),(-11,(1,1,0,-1,-1,0))]
def typedRow498 : LPoly := [(4,(1,1,0,-1,0,1)),(4,(1,1,0,0,-1,-1)),(24,(1,1,0,0,-1,0)),(79,(1,1,0,0,0,0)),(4,(1,1,0,1,-1,-1)),(4,(1,1,0,1,0,-1)),(18,(1,1,1,0,0,0))]
def typedRow499 : LPoly := ((typedRow495++typedRow496)++(typedRow497++typedRow498))
def typedRow500 : LPoly := [(3,(-1,-1,0,0,1,1)),(-6,(-1,-1,0,1,1,0)),(1,(-1,-1,1,0,1,1)),(-2,(-1,-1,1,1,1,0)),(-1,(-1,0,-1,0,0,1)),(-3,(-1,0,-1,1,0,0)),(-10,(-1,0,0,0,0,1)),(-20,(-1,0,0,1,0,0)),(-1,(-1,0,1,0,0,1)),(-3,(-1,0,1,1,0,0)),(-9,(0,-1,0,-1,1,1)),(-21,(0,-1,0,0,1,0)),(-3,(0,-1,0,0,1,1)),(6,(0,-1,0,1,1,0)),(-3,(0,-1,1,-1,1,1)),(-7,(0,-1,1,0,1,0)),(-1,(0,-1,1,0,1,1)),(2,(0,-1,1,1,1,0)),(-2,(0,0,-1,-1,0,1)),(-24,(0,0,-1,0,0,0))]
def typedRow501 : LPoly := [(1,(0,0,-1,0,0,1)),(-2,(0,0,-1,1,0,-1)),(3,(0,0,-1,1,0,0)),(-32,(0,0,0,-1,0,1)),(-226,(0,0,0,0,0,0)),(10,(0,0,0,0,0,1)),(-4,(0,0,0,0,1,1)),(-32,(0,0,0,1,0,-1)),(20,(0,0,0,1,0,0)),(4,(0,0,0,1,1,0)),(-2,(0,0,1,-1,0,1)),(-24,(0,0,1,0,0,0)),(1,(0,0,1,0,0,1)),(3,(0,0,1,0,1,1)),(-2,(0,0,1,1,0,-1)),(3,(0,0,1,1,0,0)),(-4,(0,0,1,1,1,0)),(-7,(0,1,-1,0,-1,0)),(-3,(0,1,-1,1,-1,-1)),(-21,(0,1,0,0,-1,0))]
def typedRow502 : LPoly := [(-3,(0,1,0,0,0,1)),(-9,(0,1,0,1,-1,-1)),(-5,(0,1,0,1,0,0)),(-1,(0,1,1,0,0,1)),(-3,(0,1,1,1,0,0)),(3,(1,-1,0,-1,1,1)),(9,(1,-1,0,0,1,0)),(1,(1,-1,1,-1,1,1)),(3,(1,-1,1,0,1,0)),(-3,(1,0,-1,-1,0,0)),(-1,(1,0,-1,0,0,-1)),(4,(1,0,-1,0,0,0)),(-20,(1,0,0,-1,0,0)),(4,(1,0,0,-1,0,1)),(2,(1,0,0,-1,1,1)),(-10,(1,0,0,0,0,-1)),(50,(1,0,0,0,0,0)),(6,(1,0,0,0,1,0)),(4,(1,0,0,1,0,-1)),(-3,(1,0,1,-1,0,0))]
def typedRow503 : LPoly := [(-1,(1,0,1,-1,1,1)),(-1,(1,0,1,0,0,-1)),(4,(1,0,1,0,0,0)),(-3,(1,0,1,0,1,0)),(-2,(1,1,-1,-1,-1,0)),(1,(1,1,-1,0,-1,-1)),(3,(1,1,-1,0,-1,0)),(1,(1,1,-1,1,-1,-1)),(-6,(1,1,0,-1,-1,0)),(3,(1,1,0,-1,0,1)),(3,(1,1,0,0,-1,-1)),(9,(1,1,0,0,-1,0)),(20,(1,1,0,0,0,0)),(3,(1,1,0,1,-1,-1)),(3,(1,1,0,1,0,-1)),(1,(1,1,1,-1,0,1)),(10,(1,1,1,0,0,0)),(1,(1,1,1,1,0,-1))]
def typedRow504 : LPoly := ((typedRow500++typedRow501)++(typedRow502++typedRow503))
def SixDet23RootTerm1Val : UPoly := [(2,typedRow483),(3,typedRow484),(4,typedRow485),(5,typedRow486),(6,typedRow487),(7,typedRow490),(8,typedRow494),(9,typedRow499),(10,typedRow504)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet23RootTerm1Eq : negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) SixDet23S1_0_2_3_4_5_6_7_8_9Val) = SixDet23RootTerm1Val := by decide +kernel

def typedRow505 : LPoly := [(-1,(0,0,0,0,0,0))]
def typedRow506 : LPoly := [(1,(-1,0,0,0,0,0)),(-22,(0,0,0,0,0,0))]
def typedRow507 : LPoly := [(18,(-1,0,0,0,0,0)),(-198,(0,0,0,0,0,0))]
def typedRow508 : LPoly := [(1,(-1,-1,0,0,0,0)),(127,(-1,0,0,0,0,0)),(-1,(0,-1,0,0,0,0)),(-1,(0,-1,0,0,1,0)),(-1,(0,0,-1,0,0,0)),(1,(0,0,0,-1,0,0)),(-1,(0,0,0,-1,0,1)),(-944,(0,0,0,0,0,0)),(-1,(0,0,0,1,0,-1)),(-1,(0,0,1,0,0,0)),(-1,(0,1,0,0,-1,0)),(-1,(0,1,0,0,0,0))]
def typedRow509 : LPoly := [(12,(-1,-1,0,0,0,0)),(1,(-1,-1,0,0,1,0)),(1,(-1,0,-1,0,0,0)),(1,(-1,0,0,-1,0,1)),(448,(-1,0,0,0,0,0)),(1,(-1,0,0,1,0,-1)),(1,(-1,0,1,0,0,0)),(1,(-1,1,0,0,-1,0)),(-1,(0,-1,0,-1,0,0)),(-12,(0,-1,0,0,0,0)),(-11,(0,-1,0,0,1,0)),(-13,(0,0,-1,0,0,0)),(12,(0,0,0,-1,0,0)),(-13,(0,0,0,-1,0,1)),(-2577,(0,0,0,0,0,0)),(-13,(0,0,0,1,0,-1)),(-13,(0,0,1,0,0,0)),(-11,(0,1,0,0,-1,0)),(-12,(0,1,0,0,0,0))]
def typedRow510 : LPoly := [(1,(-1,-1,-1,0,0,0)),(52,(-1,-1,0,0,0,0)),(8,(-1,-1,0,0,1,0)),(9,(-1,0,-1,0,0,0)),(9,(-1,0,0,-1,0,1)),(1,(-1,0,0,0,-1,0)),(835,(-1,0,0,0,0,0)),(9,(-1,0,0,1,0,-1)),(9,(-1,0,1,0,0,0)),(8,(-1,1,0,0,-1,0)),(-1,(0,-1,-1,0,0,0)),(-8,(0,-1,0,-1,0,0)),(-1,(0,-1,0,-1,1,1)),(-52,(0,-1,0,0,0,0)),(-45,(0,-1,0,0,1,0)),(-1,(0,-1,1,0,1,0)),(-61,(0,0,-1,0,0,0)),(1,(0,0,0,-1,-1,0)),(52,(0,0,0,-1,0,0)),(-60,(0,0,0,-1,0,1))]
def typedRow511 : LPoly := [(-1,(0,0,0,0,-1,0)),(1,(0,0,0,0,0,-1)),(-4057,(0,0,0,0,0,0)),(-1,(0,0,0,0,1,0)),(-60,(0,0,0,1,0,-1)),(-61,(0,0,1,0,0,0)),(-1,(0,1,-1,0,-1,0)),(1,(0,1,0,-1,-1,0)),(-45,(0,1,0,0,-1,0)),(-52,(0,1,0,0,0,0)),(-1,(0,1,0,1,-1,-1)),(-1,(0,1,1,0,0,0))]
def typedRow512 : LPoly := (typedRow510++typedRow511)
def typedRow513 : LPoly := [(8,(-1,-1,-1,0,0,0)),(1,(-1,-1,0,-1,0,1)),(1,(-1,-1,0,-1,1,1)),(99,(-1,-1,0,0,0,0)),(22,(-1,-1,0,0,1,0)),(1,(-1,-1,0,1,0,-1)),(1,(-1,-1,1,0,1,0)),(-1,(-1,0,-1,0,-1,0)),(24,(-1,0,-1,0,0,0)),(24,(-1,0,0,-1,0,1)),(6,(-1,0,0,0,-1,0)),(798,(-1,0,0,0,0,0)),(24,(-1,0,0,1,0,-1)),(24,(-1,0,1,0,0,0)),(1,(-1,1,-1,0,-1,0)),(22,(-1,1,0,0,-1,0)),(1,(-1,1,0,1,-1,-1)),(-1,(0,-1,-1,-1,0,0)),(-8,(0,-1,-1,0,0,0)),(-21,(0,-1,0,-1,0,0))]
def typedRow514 : LPoly := [(-1,(0,-1,0,-1,0,1)),(-7,(0,-1,0,-1,1,1)),(-1,(0,-1,0,0,0,-1)),(-99,(0,-1,0,0,0,0)),(-84,(0,-1,0,0,1,0)),(-1,(0,-1,0,1,0,-1)),(-7,(0,-1,1,0,1,0)),(-1,(0,0,-1,-1,-1,0)),(1,(0,0,-1,-1,0,0)),(-1,(0,0,-1,-1,0,1)),(1,(0,0,-1,0,-1,0)),(-126,(0,0,-1,0,0,0)),(-1,(0,0,-1,1,0,-1)),(5,(0,0,0,-1,-1,0)),(99,(0,0,0,-1,0,0)),(-119,(0,0,0,-1,0,1)),(-1,(0,0,0,0,-1,-1)),(-6,(0,0,0,0,-1,0)),(8,(0,0,0,0,0,-1)),(-3516,(0,0,0,0,0,0))]
def typedRow515 : LPoly := [(-6,(0,0,0,0,1,0)),(-119,(0,0,0,1,0,-1)),(1,(0,0,1,-1,0,0)),(-1,(0,0,1,-1,0,1)),(-126,(0,0,1,0,0,0)),(1,(0,0,1,0,1,0)),(-1,(0,0,1,1,0,-1)),(-7,(0,1,-1,0,-1,0)),(6,(0,1,0,-1,-1,0)),(-1,(0,1,0,-1,0,1)),(-1,(0,1,0,0,-1,-1)),(-84,(0,1,0,0,-1,0)),(-99,(0,1,0,0,0,0)),(-7,(0,1,0,1,-1,-1)),(-1,(0,1,0,1,0,-1)),(-8,(0,1,1,0,0,0))]
def typedRow516 : LPoly := (typedRow513++(typedRow514++typedRow515))
def typedRow517 : LPoly := [(18,(-1,-1,-1,0,0,0)),(4,(-1,-1,0,-1,0,1)),(4,(-1,-1,0,-1,1,1)),(79,(-1,-1,0,0,0,0)),(24,(-1,-1,0,0,1,0)),(4,(-1,-1,0,1,0,-1)),(4,(-1,-1,1,0,1,0)),(1,(-1,0,-1,-1,0,1)),(-4,(-1,0,-1,0,-1,0)),(20,(-1,0,-1,0,0,0)),(1,(-1,0,-1,1,0,-1)),(20,(-1,0,0,-1,0,1)),(11,(-1,0,0,0,-1,0)),(349,(-1,0,0,0,0,0)),(1,(-1,0,0,1,-1,-1)),(20,(-1,0,0,1,0,-1)),(1,(-1,0,1,-1,0,1)),(20,(-1,0,1,0,0,0)),(1,(-1,0,1,1,0,-1)),(4,(-1,1,-1,0,-1,0))]
def typedRow518 : LPoly := [(24,(-1,1,0,0,-1,0)),(4,(-1,1,0,1,-1,-1)),(-4,(0,-1,-1,-1,0,0)),(-18,(0,-1,-1,0,0,0)),(-20,(0,-1,0,-1,0,0)),(-4,(0,-1,0,-1,0,1)),(-14,(0,-1,0,-1,1,1)),(-4,(0,-1,0,0,0,-1)),(-79,(0,-1,0,0,0,0)),(-70,(0,-1,0,0,1,0)),(-4,(0,-1,0,1,0,-1)),(-1,(0,-1,1,-1,1,1)),(-15,(0,-1,1,0,1,0)),(-4,(0,0,-1,-1,-1,0)),(4,(0,0,-1,-1,0,0)),(-4,(0,0,-1,-1,0,1)),(1,(0,0,-1,0,-1,-1)),(4,(0,0,-1,0,-1,0)),(-110,(0,0,-1,0,0,0)),(-4,(0,0,-1,1,0,-1))]
def typedRow519 : LPoly := [(8,(0,0,0,-1,-1,0)),(79,(0,0,0,-1,0,0)),(-96,(0,0,0,-1,0,1)),(-1,(0,0,0,-1,1,1)),(-4,(0,0,0,0,-1,-1)),(-11,(0,0,0,0,-1,0)),(18,(0,0,0,0,0,-1)),(-1489,(0,0,0,0,0,0)),(-11,(0,0,0,0,1,0)),(-1,(0,0,0,1,-1,-1)),(-96,(0,0,0,1,0,-1)),(4,(0,0,1,-1,0,0)),(-4,(0,0,1,-1,0,1)),(-110,(0,0,1,0,0,0)),(4,(0,0,1,0,1,0)),(-4,(0,0,1,1,0,-1)),(1,(0,1,-1,-1,-1,0)),(-15,(0,1,-1,0,-1,0)),(-1,(0,1,-1,1,-1,-1)),(11,(0,1,0,-1,-1,0))]
def typedRow520 : LPoly := [(-4,(0,1,0,-1,0,1)),(-4,(0,1,0,0,-1,-1)),(-70,(0,1,0,0,-1,0)),(-79,(0,1,0,0,0,0)),(-14,(0,1,0,1,-1,-1)),(-4,(0,1,0,1,0,-1)),(-18,(0,1,1,0,0,0))]
def typedRow521 : LPoly := ((typedRow517++typedRow518)++(typedRow519++typedRow520))
def typedRow522 : LPoly := [(1,(-1,-1,-1,-1,0,1)),(10,(-1,-1,-1,0,0,0)),(1,(-1,-1,-1,1,0,-1)),(3,(-1,-1,0,-1,0,1)),(3,(-1,-1,0,-1,1,1)),(20,(-1,-1,0,0,0,0)),(9,(-1,-1,0,0,1,0)),(3,(-1,-1,0,1,0,-1)),(1,(-1,-1,1,-1,1,1)),(3,(-1,-1,1,0,1,0)),(-3,(-1,0,-1,0,-1,0)),(4,(-1,0,-1,0,0,0)),(-1,(-1,0,-1,1,-1,-1)),(4,(-1,0,0,-1,0,1)),(6,(-1,0,0,0,-1,0)),(50,(-1,0,0,0,0,0)),(2,(-1,0,0,1,-1,-1)),(4,(-1,0,0,1,0,-1)),(4,(-1,0,1,0,0,0)),(3,(-1,1,-1,0,-1,0))]
def typedRow523 : LPoly := [(1,(-1,1,-1,1,-1,-1)),(9,(-1,1,0,0,-1,0)),(3,(-1,1,0,1,-1,-1)),(-3,(0,-1,-1,-1,0,0)),(-1,(0,-1,-1,-1,0,1)),(-1,(0,-1,-1,0,0,-1)),(-10,(0,-1,-1,0,0,0)),(-1,(0,-1,-1,1,0,-1)),(-5,(0,-1,0,-1,0,0)),(-3,(0,-1,0,-1,0,1)),(-7,(0,-1,0,-1,1,1)),(-3,(0,-1,0,0,0,-1)),(-20,(0,-1,0,0,0,0)),(-21,(0,-1,0,0,1,0)),(-3,(0,-1,0,1,0,-1)),(-3,(0,-1,1,-1,1,1)),(-9,(0,-1,1,0,1,0)),(-4,(0,0,-1,-1,-1,0)),(3,(0,0,-1,-1,0,0)),(-2,(0,0,-1,-1,0,1))]
def typedRow524 : LPoly := [(3,(0,0,-1,0,-1,-1)),(3,(0,0,-1,0,-1,0)),(1,(0,0,-1,0,0,-1)),(-32,(0,0,-1,0,0,0)),(1,(0,0,-1,1,-1,-1)),(-2,(0,0,-1,1,0,-1)),(4,(0,0,0,-1,-1,0)),(20,(0,0,0,-1,0,0)),(-24,(0,0,0,-1,0,1)),(-2,(0,0,0,-1,1,1)),(-4,(0,0,0,0,-1,-1)),(-6,(0,0,0,0,-1,0)),(10,(0,0,0,0,0,-1)),(-226,(0,0,0,0,0,0)),(-6,(0,0,0,0,1,0)),(-2,(0,0,0,1,-1,-1)),(-24,(0,0,0,1,0,-1)),(3,(0,0,1,-1,0,0)),(-2,(0,0,1,-1,0,1)),(1,(0,0,1,-1,1,1))]
def typedRow525 : LPoly := [(1,(0,0,1,0,0,-1)),(-32,(0,0,1,0,0,0)),(3,(0,0,1,0,1,0)),(-2,(0,0,1,1,0,-1)),(2,(0,1,-1,-1,-1,0)),(-1,(0,1,-1,0,-1,-1)),(-9,(0,1,-1,0,-1,0)),(-3,(0,1,-1,1,-1,-1)),(6,(0,1,0,-1,-1,0)),(-3,(0,1,0,-1,0,1)),(-3,(0,1,0,0,-1,-1)),(-21,(0,1,0,0,-1,0)),(-20,(0,1,0,0,0,0)),(-7,(0,1,0,1,-1,-1)),(-3,(0,1,0,1,0,-1)),(-1,(0,1,1,-1,0,1)),(-10,(0,1,1,0,0,0)),(-1,(0,1,1,1,0,-1))]
def typedRow526 : LPoly := ((typedRow522++typedRow523)++(typedRow524++typedRow525))
def SixDet23RootTerm2Val : UPoly := [(2,typedRow505),(3,typedRow506),(4,typedRow507),(5,typedRow508),(6,typedRow509),(7,typedRow512),(8,typedRow516),(9,typedRow521),(10,typedRow526)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet23RootTerm2Eq : mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) SixDet23S1_0_1_2_3_5_6_7_8_9Val = SixDet23RootTerm2Val := by decide +kernel

def typedRow527 : LPoly := [(-1,(0,0,0,0,0,0))]
def typedRow528 : LPoly := [(1,(-1,0,0,0,0,0)),(-22,(0,0,0,0,0,0))]
def typedRow529 : LPoly := [(18,(-1,0,0,0,0,0)),(-198,(0,0,0,0,0,0))]
def typedRow530 : LPoly := [(1,(-1,-1,0,0,0,0)),(127,(-1,0,0,0,0,0)),(-1,(0,-1,0,0,0,0)),(-1,(0,-1,0,0,1,0)),(-1,(0,0,-1,0,0,0)),(1,(0,0,0,-1,0,0)),(-1,(0,0,0,-1,0,1)),(-944,(0,0,0,0,0,0)),(-1,(0,0,0,1,0,-1)),(-1,(0,0,1,0,0,0)),(-1,(0,1,0,0,-1,0)),(-1,(0,1,0,0,0,0))]
def typedRow531 : LPoly := [(12,(-1,-1,0,0,0,0)),(1,(-1,-1,0,0,1,0)),(1,(-1,0,-1,0,0,0)),(1,(-1,0,0,-1,0,1)),(448,(-1,0,0,0,0,0)),(1,(-1,0,0,1,0,-1)),(1,(-1,0,1,0,0,0)),(1,(-1,1,0,0,-1,0)),(-1,(0,-1,0,-1,0,0)),(-12,(0,-1,0,0,0,0)),(-11,(0,-1,0,0,1,0)),(-13,(0,0,-1,0,0,0)),(12,(0,0,0,-1,0,0)),(-13,(0,0,0,-1,0,1)),(-2577,(0,0,0,0,0,0)),(-13,(0,0,0,1,0,-1)),(-13,(0,0,1,0,0,0)),(-11,(0,1,0,0,-1,0)),(-12,(0,1,0,0,0,0))]
def typedRow532 : LPoly := [(1,(-1,-1,-1,0,0,0)),(52,(-1,-1,0,0,0,0)),(8,(-1,-1,0,0,1,0)),(9,(-1,0,-1,0,0,0)),(9,(-1,0,0,-1,0,1)),(1,(-1,0,0,0,-1,0)),(835,(-1,0,0,0,0,0)),(9,(-1,0,0,1,0,-1)),(9,(-1,0,1,0,0,0)),(8,(-1,1,0,0,-1,0)),(-1,(0,-1,-1,0,0,0)),(-8,(0,-1,0,-1,0,0)),(-1,(0,-1,0,-1,1,1)),(-52,(0,-1,0,0,0,0)),(-45,(0,-1,0,0,1,0)),(-1,(0,-1,1,0,1,0)),(-61,(0,0,-1,0,0,0)),(1,(0,0,0,-1,-1,0)),(52,(0,0,0,-1,0,0)),(-60,(0,0,0,-1,0,1))]
def typedRow533 : LPoly := [(-1,(0,0,0,0,-1,0)),(1,(0,0,0,0,0,-1)),(-4057,(0,0,0,0,0,0)),(-1,(0,0,0,0,1,0)),(-60,(0,0,0,1,0,-1)),(-61,(0,0,1,0,0,0)),(-1,(0,1,-1,0,-1,0)),(1,(0,1,0,-1,-1,0)),(-45,(0,1,0,0,-1,0)),(-52,(0,1,0,0,0,0)),(-1,(0,1,0,1,-1,-1)),(-1,(0,1,1,0,0,0))]
def typedRow534 : LPoly := (typedRow532++typedRow533)
def typedRow535 : LPoly := [(8,(-1,-1,-1,0,0,0)),(1,(-1,-1,0,-1,0,1)),(1,(-1,-1,0,-1,1,1)),(99,(-1,-1,0,0,0,0)),(22,(-1,-1,0,0,1,0)),(1,(-1,-1,0,1,0,-1)),(1,(-1,-1,1,0,1,0)),(-1,(-1,0,-1,0,-1,0)),(24,(-1,0,-1,0,0,0)),(24,(-1,0,0,-1,0,1)),(6,(-1,0,0,0,-1,0)),(798,(-1,0,0,0,0,0)),(24,(-1,0,0,1,0,-1)),(24,(-1,0,1,0,0,0)),(1,(-1,1,-1,0,-1,0)),(22,(-1,1,0,0,-1,0)),(1,(-1,1,0,1,-1,-1)),(-1,(0,-1,-1,-1,0,0)),(-8,(0,-1,-1,0,0,0)),(-21,(0,-1,0,-1,0,0))]
def typedRow536 : LPoly := [(-1,(0,-1,0,-1,0,1)),(-7,(0,-1,0,-1,1,1)),(-1,(0,-1,0,0,0,-1)),(-99,(0,-1,0,0,0,0)),(-84,(0,-1,0,0,1,0)),(-1,(0,-1,0,1,0,-1)),(-7,(0,-1,1,0,1,0)),(-1,(0,0,-1,-1,-1,0)),(1,(0,0,-1,-1,0,0)),(-1,(0,0,-1,-1,0,1)),(1,(0,0,-1,0,-1,0)),(-126,(0,0,-1,0,0,0)),(-1,(0,0,-1,1,0,-1)),(5,(0,0,0,-1,-1,0)),(99,(0,0,0,-1,0,0)),(-119,(0,0,0,-1,0,1)),(-1,(0,0,0,0,-1,-1)),(-6,(0,0,0,0,-1,0)),(8,(0,0,0,0,0,-1)),(-3516,(0,0,0,0,0,0))]
def typedRow537 : LPoly := [(-6,(0,0,0,0,1,0)),(-119,(0,0,0,1,0,-1)),(1,(0,0,1,-1,0,0)),(-1,(0,0,1,-1,0,1)),(-126,(0,0,1,0,0,0)),(1,(0,0,1,0,1,0)),(-1,(0,0,1,1,0,-1)),(-7,(0,1,-1,0,-1,0)),(6,(0,1,0,-1,-1,0)),(-1,(0,1,0,-1,0,1)),(-1,(0,1,0,0,-1,-1)),(-84,(0,1,0,0,-1,0)),(-99,(0,1,0,0,0,0)),(-7,(0,1,0,1,-1,-1)),(-1,(0,1,0,1,0,-1)),(-8,(0,1,1,0,0,0))]
def typedRow538 : LPoly := (typedRow535++(typedRow536++typedRow537))
def typedRow539 : LPoly := [(18,(-1,-1,-1,0,0,0)),(4,(-1,-1,0,-1,0,1)),(4,(-1,-1,0,-1,1,1)),(79,(-1,-1,0,0,0,0)),(24,(-1,-1,0,0,1,0)),(4,(-1,-1,0,1,0,-1)),(4,(-1,-1,1,0,1,0)),(1,(-1,0,-1,-1,0,1)),(-4,(-1,0,-1,0,-1,0)),(20,(-1,0,-1,0,0,0)),(1,(-1,0,-1,1,0,-1)),(20,(-1,0,0,-1,0,1)),(11,(-1,0,0,0,-1,0)),(349,(-1,0,0,0,0,0)),(1,(-1,0,0,1,-1,-1)),(20,(-1,0,0,1,0,-1)),(1,(-1,0,1,-1,0,1)),(20,(-1,0,1,0,0,0)),(1,(-1,0,1,1,0,-1)),(4,(-1,1,-1,0,-1,0))]
def typedRow540 : LPoly := [(24,(-1,1,0,0,-1,0)),(4,(-1,1,0,1,-1,-1)),(-4,(0,-1,-1,-1,0,0)),(-18,(0,-1,-1,0,0,0)),(-20,(0,-1,0,-1,0,0)),(-4,(0,-1,0,-1,0,1)),(-14,(0,-1,0,-1,1,1)),(-4,(0,-1,0,0,0,-1)),(-79,(0,-1,0,0,0,0)),(-70,(0,-1,0,0,1,0)),(-4,(0,-1,0,1,0,-1)),(-1,(0,-1,1,-1,1,1)),(-15,(0,-1,1,0,1,0)),(-4,(0,0,-1,-1,-1,0)),(4,(0,0,-1,-1,0,0)),(-4,(0,0,-1,-1,0,1)),(1,(0,0,-1,0,-1,-1)),(4,(0,0,-1,0,-1,0)),(-110,(0,0,-1,0,0,0)),(-4,(0,0,-1,1,0,-1))]
def typedRow541 : LPoly := [(8,(0,0,0,-1,-1,0)),(79,(0,0,0,-1,0,0)),(-96,(0,0,0,-1,0,1)),(-1,(0,0,0,-1,1,1)),(-4,(0,0,0,0,-1,-1)),(-11,(0,0,0,0,-1,0)),(18,(0,0,0,0,0,-1)),(-1489,(0,0,0,0,0,0)),(-11,(0,0,0,0,1,0)),(-1,(0,0,0,1,-1,-1)),(-96,(0,0,0,1,0,-1)),(4,(0,0,1,-1,0,0)),(-4,(0,0,1,-1,0,1)),(-110,(0,0,1,0,0,0)),(4,(0,0,1,0,1,0)),(-4,(0,0,1,1,0,-1)),(1,(0,1,-1,-1,-1,0)),(-15,(0,1,-1,0,-1,0)),(-1,(0,1,-1,1,-1,-1)),(11,(0,1,0,-1,-1,0))]
def typedRow542 : LPoly := [(-4,(0,1,0,-1,0,1)),(-4,(0,1,0,0,-1,-1)),(-70,(0,1,0,0,-1,0)),(-79,(0,1,0,0,0,0)),(-14,(0,1,0,1,-1,-1)),(-4,(0,1,0,1,0,-1)),(-18,(0,1,1,0,0,0))]
def typedRow543 : LPoly := ((typedRow539++typedRow540)++(typedRow541++typedRow542))
def typedRow544 : LPoly := [(1,(-1,-1,-1,-1,0,1)),(10,(-1,-1,-1,0,0,0)),(1,(-1,-1,-1,1,0,-1)),(3,(-1,-1,0,-1,0,1)),(3,(-1,-1,0,-1,1,1)),(20,(-1,-1,0,0,0,0)),(9,(-1,-1,0,0,1,0)),(3,(-1,-1,0,1,0,-1)),(1,(-1,-1,1,-1,1,1)),(3,(-1,-1,1,0,1,0)),(-3,(-1,0,-1,0,-1,0)),(4,(-1,0,-1,0,0,0)),(-1,(-1,0,-1,1,-1,-1)),(4,(-1,0,0,-1,0,1)),(6,(-1,0,0,0,-1,0)),(50,(-1,0,0,0,0,0)),(2,(-1,0,0,1,-1,-1)),(4,(-1,0,0,1,0,-1)),(4,(-1,0,1,0,0,0)),(3,(-1,1,-1,0,-1,0))]
def typedRow545 : LPoly := [(1,(-1,1,-1,1,-1,-1)),(9,(-1,1,0,0,-1,0)),(3,(-1,1,0,1,-1,-1)),(-3,(0,-1,-1,-1,0,0)),(-1,(0,-1,-1,-1,0,1)),(-1,(0,-1,-1,0,0,-1)),(-10,(0,-1,-1,0,0,0)),(-1,(0,-1,-1,1,0,-1)),(-5,(0,-1,0,-1,0,0)),(-3,(0,-1,0,-1,0,1)),(-7,(0,-1,0,-1,1,1)),(-3,(0,-1,0,0,0,-1)),(-20,(0,-1,0,0,0,0)),(-21,(0,-1,0,0,1,0)),(-3,(0,-1,0,1,0,-1)),(-3,(0,-1,1,-1,1,1)),(-9,(0,-1,1,0,1,0)),(-4,(0,0,-1,-1,-1,0)),(3,(0,0,-1,-1,0,0)),(-2,(0,0,-1,-1,0,1))]
def typedRow546 : LPoly := [(3,(0,0,-1,0,-1,-1)),(3,(0,0,-1,0,-1,0)),(1,(0,0,-1,0,0,-1)),(-32,(0,0,-1,0,0,0)),(1,(0,0,-1,1,-1,-1)),(-2,(0,0,-1,1,0,-1)),(4,(0,0,0,-1,-1,0)),(20,(0,0,0,-1,0,0)),(-24,(0,0,0,-1,0,1)),(-2,(0,0,0,-1,1,1)),(-4,(0,0,0,0,-1,-1)),(-6,(0,0,0,0,-1,0)),(10,(0,0,0,0,0,-1)),(-226,(0,0,0,0,0,0)),(-6,(0,0,0,0,1,0)),(-2,(0,0,0,1,-1,-1)),(-24,(0,0,0,1,0,-1)),(3,(0,0,1,-1,0,0)),(-2,(0,0,1,-1,0,1)),(1,(0,0,1,-1,1,1))]
def typedRow547 : LPoly := [(1,(0,0,1,0,0,-1)),(-32,(0,0,1,0,0,0)),(3,(0,0,1,0,1,0)),(-2,(0,0,1,1,0,-1)),(2,(0,1,-1,-1,-1,0)),(-1,(0,1,-1,0,-1,-1)),(-9,(0,1,-1,0,-1,0)),(-3,(0,1,-1,1,-1,-1)),(6,(0,1,0,-1,-1,0)),(-3,(0,1,0,-1,0,1)),(-3,(0,1,0,0,-1,-1)),(-21,(0,1,0,0,-1,0)),(-20,(0,1,0,0,0,0)),(-7,(0,1,0,1,-1,-1)),(-3,(0,1,0,1,0,-1)),(-1,(0,1,1,-1,0,1)),(-10,(0,1,1,0,0,0)),(-1,(0,1,1,1,0,-1))]
def typedRow548 : LPoly := ((typedRow544++typedRow545)++(typedRow546++typedRow547))
def SixDet23RootSum2Val : UPoly := [(2,typedRow527),(3,typedRow528),(4,typedRow529),(5,typedRow530),(6,typedRow531),(7,typedRow534),(8,typedRow538),(9,typedRow543),(10,typedRow548)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet23RootSum2Eq : addUP SixDet23RootTerm2Val [] = SixDet23RootSum2Val := by decide +kernel

def typedRow549 : LPoly := [(-2,(0,0,0,0,0,0))]
def typedRow550 : LPoly := [(1,(-1,0,0,0,0,0)),(-44,(0,0,0,0,0,0)),(1,(1,0,0,0,0,0))]
def typedRow551 : LPoly := [(18,(-1,0,0,0,0,0)),(-396,(0,0,0,0,0,0)),(18,(1,0,0,0,0,0))]
def typedRow552 : LPoly := [(1,(-1,-1,0,0,0,0)),(127,(-1,0,0,0,0,0)),(-1,(-1,0,0,1,0,0)),(-1,(0,-1,0,0,0,0)),(-2,(0,-1,0,0,1,0)),(-2,(0,0,-1,0,0,0)),(1,(0,0,0,-1,0,0)),(-2,(0,0,0,-1,0,1)),(-1888,(0,0,0,0,0,0)),(-2,(0,0,0,1,0,-1)),(1,(0,0,0,1,0,0)),(-2,(0,0,1,0,0,0)),(-2,(0,1,0,0,-1,0)),(-1,(0,1,0,0,0,0)),(-1,(1,0,0,-1,0,0)),(127,(1,0,0,0,0,0)),(1,(1,1,0,0,0,0))]
def typedRow553 : LPoly := [(12,(-1,-1,0,0,0,0)),(1,(-1,-1,0,0,1,0)),(1,(-1,0,-1,0,0,0)),(1,(-1,0,0,-1,0,1)),(448,(-1,0,0,0,0,0)),(1,(-1,0,0,1,0,-1)),(-12,(-1,0,0,1,0,0)),(1,(-1,0,1,0,0,0)),(1,(-1,1,0,0,-1,0)),(-1,(0,-1,0,-1,0,0)),(-12,(0,-1,0,0,0,0)),(-22,(0,-1,0,0,1,0)),(-26,(0,0,-1,0,0,0)),(12,(0,0,0,-1,0,0)),(-26,(0,0,0,-1,0,1)),(-5154,(0,0,0,0,0,0)),(-26,(0,0,0,1,0,-1)),(12,(0,0,0,1,0,0)),(-26,(0,0,1,0,0,0)),(-22,(0,1,0,0,-1,0))]
def typedRow554 : LPoly := [(-12,(0,1,0,0,0,0)),(-1,(0,1,0,1,0,0)),(1,(1,-1,0,0,1,0)),(1,(1,0,-1,0,0,0)),(-12,(1,0,0,-1,0,0)),(1,(1,0,0,-1,0,1)),(448,(1,0,0,0,0,0)),(1,(1,0,0,1,0,-1)),(1,(1,0,1,0,0,0)),(1,(1,1,0,0,-1,0)),(12,(1,1,0,0,0,0))]
def typedRow555 : LPoly := (typedRow553++typedRow554)
def typedRow556 : LPoly := [(1,(-1,-1,-1,0,0,0)),(52,(-1,-1,0,0,0,0)),(8,(-1,-1,0,0,1,0)),(-1,(-1,-1,0,1,1,0)),(9,(-1,0,-1,0,0,0)),(9,(-1,0,0,-1,0,1)),(1,(-1,0,0,0,-1,0)),(835,(-1,0,0,0,0,0)),(-1,(-1,0,0,0,0,1)),(9,(-1,0,0,1,0,-1)),(-52,(-1,0,0,1,0,0)),(9,(-1,0,1,0,0,0)),(8,(-1,1,0,0,-1,0)),(-1,(0,-1,-1,0,0,0)),(-8,(0,-1,0,-1,0,0)),(-2,(0,-1,0,-1,1,1)),(-52,(0,-1,0,0,0,0)),(-90,(0,-1,0,0,1,0)),(1,(0,-1,0,1,1,0)),(-2,(0,-1,1,0,1,0))]
def typedRow557 : LPoly := [(-121,(0,0,-1,0,0,0)),(1,(0,0,0,-1,-1,0)),(52,(0,0,0,-1,0,0)),(-121,(0,0,0,-1,0,1)),(-1,(0,0,0,0,-1,0)),(1,(0,0,0,0,0,-1)),(-8114,(0,0,0,0,0,0)),(1,(0,0,0,0,0,1)),(-1,(0,0,0,0,1,0)),(-121,(0,0,0,1,0,-1)),(52,(0,0,0,1,0,0)),(1,(0,0,0,1,1,0)),(-121,(0,0,1,0,0,0)),(-2,(0,1,-1,0,-1,0)),(1,(0,1,0,-1,-1,0)),(-90,(0,1,0,0,-1,0)),(-52,(0,1,0,0,0,0)),(-2,(0,1,0,1,-1,-1)),(-8,(0,1,0,1,0,0)),(-1,(0,1,1,0,0,0))]
def typedRow558 : LPoly := [(8,(1,-1,0,0,1,0)),(9,(1,0,-1,0,0,0)),(-52,(1,0,0,-1,0,0)),(9,(1,0,0,-1,0,1)),(-1,(1,0,0,0,0,-1)),(835,(1,0,0,0,0,0)),(1,(1,0,0,0,1,0)),(9,(1,0,0,1,0,-1)),(9,(1,0,1,0,0,0)),(-1,(1,1,0,-1,-1,0)),(8,(1,1,0,0,-1,0)),(52,(1,1,0,0,0,0)),(1,(1,1,1,0,0,0))]
def typedRow559 : LPoly := (typedRow556++(typedRow557++typedRow558))
def typedRow560 : LPoly := [(8,(-1,-1,-1,0,0,0)),(1,(-1,-1,0,-1,0,1)),(1,(-1,-1,0,-1,1,1)),(99,(-1,-1,0,0,0,0)),(22,(-1,-1,0,0,1,0)),(1,(-1,-1,0,0,1,1)),(1,(-1,-1,0,1,0,-1)),(-6,(-1,-1,0,1,1,0)),(1,(-1,-1,1,0,1,0)),(-1,(-1,0,-1,0,-1,0)),(24,(-1,0,-1,0,0,0)),(-1,(-1,0,-1,1,0,0)),(24,(-1,0,0,-1,0,1)),(6,(-1,0,0,0,-1,0)),(798,(-1,0,0,0,0,0)),(-8,(-1,0,0,0,0,1)),(24,(-1,0,0,1,0,-1)),(-99,(-1,0,0,1,0,0)),(24,(-1,0,1,0,0,0)),(-1,(-1,0,1,1,0,0))]
def typedRow561 : LPoly := [(1,(-1,1,-1,0,-1,0)),(22,(-1,1,0,0,-1,0)),(1,(-1,1,0,1,-1,-1)),(-1,(0,-1,-1,-1,0,0)),(-8,(0,-1,-1,0,0,0)),(-21,(0,-1,0,-1,0,0)),(-1,(0,-1,0,-1,0,1)),(-14,(0,-1,0,-1,1,1)),(-1,(0,-1,0,0,0,-1)),(-99,(0,-1,0,0,0,0)),(-168,(0,-1,0,0,1,0)),(-1,(0,-1,0,0,1,1)),(-1,(0,-1,0,1,0,-1)),(6,(0,-1,0,1,1,0)),(-14,(0,-1,1,0,1,0)),(-1,(0,0,-1,-1,-1,0)),(1,(0,0,-1,-1,0,0)),(-2,(0,0,-1,-1,0,1)),(1,(0,0,-1,0,-1,0)),(-245,(0,0,-1,0,0,0))]
def typedRow562 : LPoly := [(-2,(0,0,-1,1,0,-1)),(1,(0,0,-1,1,0,0)),(5,(0,0,0,-1,-1,0)),(99,(0,0,0,-1,0,0)),(-245,(0,0,0,-1,0,1)),(-1,(0,0,0,0,-1,-1)),(-6,(0,0,0,0,-1,0)),(8,(0,0,0,0,0,-1)),(-7032,(0,0,0,0,0,0)),(8,(0,0,0,0,0,1)),(-6,(0,0,0,0,1,0)),(-1,(0,0,0,0,1,1)),(-245,(0,0,0,1,0,-1)),(99,(0,0,0,1,0,0)),(5,(0,0,0,1,1,0)),(1,(0,0,1,-1,0,0)),(-2,(0,0,1,-1,0,1)),(-245,(0,0,1,0,0,0)),(1,(0,0,1,0,1,0)),(-2,(0,0,1,1,0,-1))]
def typedRow563 : LPoly := [(1,(0,0,1,1,0,0)),(-1,(0,0,1,1,1,0)),(-14,(0,1,-1,0,-1,0)),(6,(0,1,0,-1,-1,0)),(-1,(0,1,0,-1,0,1)),(-1,(0,1,0,0,-1,-1)),(-168,(0,1,0,0,-1,0)),(-99,(0,1,0,0,0,0)),(-1,(0,1,0,0,0,1)),(-14,(0,1,0,1,-1,-1)),(-1,(0,1,0,1,0,-1)),(-21,(0,1,0,1,0,0)),(-8,(0,1,1,0,0,0)),(-1,(0,1,1,1,0,0)),(1,(1,-1,0,-1,1,1)),(22,(1,-1,0,0,1,0)),(1,(1,-1,1,0,1,0)),(-1,(1,0,-1,-1,0,0)),(24,(1,0,-1,0,0,0)),(-99,(1,0,0,-1,0,0))]
def typedRow564 : LPoly := [(24,(1,0,0,-1,0,1)),(-8,(1,0,0,0,0,-1)),(798,(1,0,0,0,0,0)),(6,(1,0,0,0,1,0)),(24,(1,0,0,1,0,-1)),(-1,(1,0,1,-1,0,0)),(24,(1,0,1,0,0,0)),(-1,(1,0,1,0,1,0)),(1,(1,1,-1,0,-1,0)),(-6,(1,1,0,-1,-1,0)),(1,(1,1,0,-1,0,1)),(1,(1,1,0,0,-1,-1)),(22,(1,1,0,0,-1,0)),(99,(1,1,0,0,0,0)),(1,(1,1,0,1,-1,-1)),(1,(1,1,0,1,0,-1)),(8,(1,1,1,0,0,0))]
def typedRow565 : LPoly := ((typedRow560++typedRow561)++(typedRow562++(typedRow563++typedRow564)))
def typedRow566 : LPoly := [(18,(-1,-1,-1,0,0,0)),(4,(-1,-1,0,-1,0,1)),(4,(-1,-1,0,-1,1,1)),(79,(-1,-1,0,0,0,0)),(24,(-1,-1,0,0,1,0)),(4,(-1,-1,0,0,1,1)),(4,(-1,-1,0,1,0,-1)),(-11,(-1,-1,0,1,1,0)),(4,(-1,-1,1,0,1,0)),(-1,(-1,-1,1,1,1,0)),(1,(-1,0,-1,-1,0,1)),(-4,(-1,0,-1,0,-1,0)),(20,(-1,0,-1,0,0,0)),(1,(-1,0,-1,1,0,-1)),(-4,(-1,0,-1,1,0,0)),(20,(-1,0,0,-1,0,1)),(11,(-1,0,0,0,-1,0)),(349,(-1,0,0,0,0,0)),(-18,(-1,0,0,0,0,1)),(1,(-1,0,0,1,-1,-1))]
def typedRow567 : LPoly := [(20,(-1,0,0,1,0,-1)),(-79,(-1,0,0,1,0,0)),(1,(-1,0,1,-1,0,1)),(20,(-1,0,1,0,0,0)),(1,(-1,0,1,1,0,-1)),(-4,(-1,0,1,1,0,0)),(4,(-1,1,-1,0,-1,0)),(24,(-1,1,0,0,-1,0)),(4,(-1,1,0,1,-1,-1)),(-4,(0,-1,-1,-1,0,0)),(-18,(0,-1,-1,0,0,0)),(-20,(0,-1,0,-1,0,0)),(-4,(0,-1,0,-1,0,1)),(-29,(0,-1,0,-1,1,1)),(-4,(0,-1,0,0,0,-1)),(-79,(0,-1,0,0,0,0)),(-140,(0,-1,0,0,1,0)),(-4,(0,-1,0,0,1,1)),(-4,(0,-1,0,1,0,-1)),(11,(0,-1,0,1,1,0))]
def typedRow568 : LPoly := [(-2,(0,-1,1,-1,1,1)),(-29,(0,-1,1,0,1,0)),(1,(0,-1,1,1,1,0)),(-4,(0,0,-1,-1,-1,0)),(4,(0,0,-1,-1,0,0)),(-8,(0,0,-1,-1,0,1)),(1,(0,0,-1,0,-1,-1)),(4,(0,0,-1,0,-1,0)),(-206,(0,0,-1,0,0,0)),(-8,(0,0,-1,1,0,-1)),(4,(0,0,-1,1,0,0)),(8,(0,0,0,-1,-1,0)),(79,(0,0,0,-1,0,0)),(-206,(0,0,0,-1,0,1)),(-1,(0,0,0,-1,1,1)),(-4,(0,0,0,0,-1,-1)),(-11,(0,0,0,0,-1,0)),(18,(0,0,0,0,0,-1)),(-2978,(0,0,0,0,0,0)),(18,(0,0,0,0,0,1))]
def typedRow569 : LPoly := [(-11,(0,0,0,0,1,0)),(-4,(0,0,0,0,1,1)),(-1,(0,0,0,1,-1,-1)),(-206,(0,0,0,1,0,-1)),(79,(0,0,0,1,0,0)),(8,(0,0,0,1,1,0)),(4,(0,0,1,-1,0,0)),(-8,(0,0,1,-1,0,1)),(-206,(0,0,1,0,0,0)),(4,(0,0,1,0,1,0)),(1,(0,0,1,0,1,1)),(-8,(0,0,1,1,0,-1)),(4,(0,0,1,1,0,0)),(-4,(0,0,1,1,1,0)),(1,(0,1,-1,-1,-1,0)),(-29,(0,1,-1,0,-1,0)),(-2,(0,1,-1,1,-1,-1)),(11,(0,1,0,-1,-1,0)),(-4,(0,1,0,-1,0,1)),(-4,(0,1,0,0,-1,-1))]
def typedRow570 : LPoly := [(-140,(0,1,0,0,-1,0)),(-79,(0,1,0,0,0,0)),(-4,(0,1,0,0,0,1)),(-29,(0,1,0,1,-1,-1)),(-4,(0,1,0,1,0,-1)),(-20,(0,1,0,1,0,0)),(-18,(0,1,1,0,0,0)),(-4,(0,1,1,1,0,0)),(4,(1,-1,0,-1,1,1)),(24,(1,-1,0,0,1,0)),(4,(1,-1,1,0,1,0)),(-4,(1,0,-1,-1,0,0)),(1,(1,0,-1,-1,0,1)),(20,(1,0,-1,0,0,0)),(1,(1,0,-1,1,0,-1)),(-79,(1,0,0,-1,0,0)),(20,(1,0,0,-1,0,1)),(1,(1,0,0,-1,1,1)),(-18,(1,0,0,0,0,-1)),(349,(1,0,0,0,0,0))]
def typedRow571 : LPoly := [(11,(1,0,0,0,1,0)),(20,(1,0,0,1,0,-1)),(-4,(1,0,1,-1,0,0)),(1,(1,0,1,-1,0,1)),(20,(1,0,1,0,0,0)),(-4,(1,0,1,0,1,0)),(1,(1,0,1,1,0,-1)),(-1,(1,1,-1,-1,-1,0)),(4,(1,1,-1,0,-1,0)),(-11,(1,1,0,-1,-1,0)),(4,(1,1,0,-1,0,1)),(4,(1,1,0,0,-1,-1)),(24,(1,1,0,0,-1,0)),(79,(1,1,0,0,0,0)),(4,(1,1,0,1,-1,-1)),(4,(1,1,0,1,0,-1)),(18,(1,1,1,0,0,0))]
def typedRow572 : LPoly := ((typedRow566++(typedRow567++typedRow568))++(typedRow569++(typedRow570++typedRow571)))
def typedRow573 : LPoly := [(1,(-1,-1,-1,-1,0,1)),(10,(-1,-1,-1,0,0,0)),(1,(-1,-1,-1,1,0,-1)),(3,(-1,-1,0,-1,0,1)),(3,(-1,-1,0,-1,1,1)),(20,(-1,-1,0,0,0,0)),(9,(-1,-1,0,0,1,0)),(3,(-1,-1,0,0,1,1)),(3,(-1,-1,0,1,0,-1)),(-6,(-1,-1,0,1,1,0)),(1,(-1,-1,1,-1,1,1)),(3,(-1,-1,1,0,1,0)),(1,(-1,-1,1,0,1,1)),(-2,(-1,-1,1,1,1,0)),(-3,(-1,0,-1,0,-1,0)),(4,(-1,0,-1,0,0,0)),(-1,(-1,0,-1,0,0,1)),(-1,(-1,0,-1,1,-1,-1)),(-3,(-1,0,-1,1,0,0)),(4,(-1,0,0,-1,0,1))]
def typedRow574 : LPoly := [(6,(-1,0,0,0,-1,0)),(50,(-1,0,0,0,0,0)),(-10,(-1,0,0,0,0,1)),(2,(-1,0,0,1,-1,-1)),(4,(-1,0,0,1,0,-1)),(-20,(-1,0,0,1,0,0)),(4,(-1,0,1,0,0,0)),(-1,(-1,0,1,0,0,1)),(-3,(-1,0,1,1,0,0)),(3,(-1,1,-1,0,-1,0)),(1,(-1,1,-1,1,-1,-1)),(9,(-1,1,0,0,-1,0)),(3,(-1,1,0,1,-1,-1)),(-3,(0,-1,-1,-1,0,0)),(-1,(0,-1,-1,-1,0,1)),(-1,(0,-1,-1,0,0,-1)),(-10,(0,-1,-1,0,0,0)),(-1,(0,-1,-1,1,0,-1)),(-5,(0,-1,0,-1,0,0)),(-3,(0,-1,0,-1,0,1))]
def typedRow575 : LPoly := [(-16,(0,-1,0,-1,1,1)),(-3,(0,-1,0,0,0,-1)),(-20,(0,-1,0,0,0,0)),(-42,(0,-1,0,0,1,0)),(-3,(0,-1,0,0,1,1)),(-3,(0,-1,0,1,0,-1)),(6,(0,-1,0,1,1,0)),(-6,(0,-1,1,-1,1,1)),(-16,(0,-1,1,0,1,0)),(-1,(0,-1,1,0,1,1)),(2,(0,-1,1,1,1,0)),(-4,(0,0,-1,-1,-1,0)),(3,(0,0,-1,-1,0,0)),(-4,(0,0,-1,-1,0,1)),(3,(0,0,-1,0,-1,-1)),(3,(0,0,-1,0,-1,0)),(1,(0,0,-1,0,0,-1)),(-56,(0,0,-1,0,0,0)),(1,(0,0,-1,0,0,1)),(1,(0,0,-1,1,-1,-1))]
def typedRow576 : LPoly := [(-4,(0,0,-1,1,0,-1)),(3,(0,0,-1,1,0,0)),(4,(0,0,0,-1,-1,0)),(20,(0,0,0,-1,0,0)),(-56,(0,0,0,-1,0,1)),(-2,(0,0,0,-1,1,1)),(-4,(0,0,0,0,-1,-1)),(-6,(0,0,0,0,-1,0)),(10,(0,0,0,0,0,-1)),(-452,(0,0,0,0,0,0)),(10,(0,0,0,0,0,1)),(-6,(0,0,0,0,1,0)),(-4,(0,0,0,0,1,1)),(-2,(0,0,0,1,-1,-1)),(-56,(0,0,0,1,0,-1)),(20,(0,0,0,1,0,0)),(4,(0,0,0,1,1,0)),(3,(0,0,1,-1,0,0)),(-4,(0,0,1,-1,0,1)),(1,(0,0,1,-1,1,1))]
def typedRow577 : LPoly := [(1,(0,0,1,0,0,-1)),(-56,(0,0,1,0,0,0)),(1,(0,0,1,0,0,1)),(3,(0,0,1,0,1,0)),(3,(0,0,1,0,1,1)),(-4,(0,0,1,1,0,-1)),(3,(0,0,1,1,0,0)),(-4,(0,0,1,1,1,0)),(2,(0,1,-1,-1,-1,0)),(-1,(0,1,-1,0,-1,-1)),(-16,(0,1,-1,0,-1,0)),(-6,(0,1,-1,1,-1,-1)),(6,(0,1,0,-1,-1,0)),(-3,(0,1,0,-1,0,1)),(-3,(0,1,0,0,-1,-1)),(-42,(0,1,0,0,-1,0)),(-20,(0,1,0,0,0,0)),(-3,(0,1,0,0,0,1)),(-16,(0,1,0,1,-1,-1)),(-3,(0,1,0,1,0,-1))]
def typedRow578 : LPoly := [(-5,(0,1,0,1,0,0)),(-1,(0,1,1,-1,0,1)),(-10,(0,1,1,0,0,0)),(-1,(0,1,1,0,0,1)),(-1,(0,1,1,1,0,-1)),(-3,(0,1,1,1,0,0)),(3,(1,-1,0,-1,1,1)),(9,(1,-1,0,0,1,0)),(1,(1,-1,1,-1,1,1)),(3,(1,-1,1,0,1,0)),(-3,(1,0,-1,-1,0,0)),(-1,(1,0,-1,0,0,-1)),(4,(1,0,-1,0,0,0)),(-20,(1,0,0,-1,0,0)),(4,(1,0,0,-1,0,1)),(2,(1,0,0,-1,1,1)),(-10,(1,0,0,0,0,-1)),(50,(1,0,0,0,0,0)),(6,(1,0,0,0,1,0)),(4,(1,0,0,1,0,-1))]
def typedRow579 : LPoly := [(-3,(1,0,1,-1,0,0)),(-1,(1,0,1,-1,1,1)),(-1,(1,0,1,0,0,-1)),(4,(1,0,1,0,0,0)),(-3,(1,0,1,0,1,0)),(-2,(1,1,-1,-1,-1,0)),(1,(1,1,-1,0,-1,-1)),(3,(1,1,-1,0,-1,0)),(1,(1,1,-1,1,-1,-1)),(-6,(1,1,0,-1,-1,0)),(3,(1,1,0,-1,0,1)),(3,(1,1,0,0,-1,-1)),(9,(1,1,0,0,-1,0)),(20,(1,1,0,0,0,0)),(3,(1,1,0,1,-1,-1)),(3,(1,1,0,1,0,-1)),(1,(1,1,1,-1,0,1)),(10,(1,1,1,0,0,0)),(1,(1,1,1,1,0,-1))]
def typedRow580 : LPoly := ((typedRow573++(typedRow574++typedRow575))++((typedRow576++typedRow577)++(typedRow578++typedRow579)))
def SixDet23RootSum1Val : UPoly := [(2,typedRow549),(3,typedRow550),(4,typedRow551),(5,typedRow552),(6,typedRow555),(7,typedRow559),(8,typedRow565),(9,typedRow572),(10,typedRow580)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet23RootSum1Eq : addUP SixDet23RootTerm1Val SixDet23RootSum2Val = SixDet23RootSum1Val := by decide +kernel

def typedRow581 : LPoly := [(1,(0,0,0,0,0,0))]
def typedRow582 : LPoly := [(27,(0,0,0,0,0,0))]
def typedRow583 : LPoly := [(309,(0,0,0,0,0,0))]
def typedRow584 : LPoly := [(1,(-1,0,0,0,0,0)),(1,(-1,0,0,1,0,0)),(1,(0,-1,0,0,0,0)),(1,(0,-1,0,0,1,0)),(1,(0,0,-1,0,0,0)),(1,(0,0,0,-1,0,1)),(1961,(0,0,0,0,0,0)),(1,(0,0,0,1,0,-1)),(1,(0,0,1,0,0,0)),(1,(0,1,0,0,-1,0)),(1,(0,1,0,0,0,0)),(1,(1,0,0,-1,0,0)),(1,(1,0,0,0,0,0))]
def typedRow585 : LPoly := [(18,(-1,0,0,0,0,0)),(16,(-1,0,0,1,0,0)),(16,(0,-1,0,0,0,0)),(16,(0,-1,0,0,1,0)),(18,(0,0,-1,0,0,0)),(18,(0,0,0,-1,0,1)),(7578,(0,0,0,0,0,0)),(18,(0,0,0,1,0,-1)),(18,(0,0,1,0,0,0)),(16,(0,1,0,0,-1,0)),(16,(0,1,0,0,0,0)),(16,(1,0,0,-1,0,0)),(18,(1,0,0,0,0,0))]
def typedRow586 : LPoly := [(1,(-1,-1,0,0,0,0)),(1,(-1,-1,0,1,1,0)),(127,(-1,0,0,0,0,0)),(1,(-1,0,0,0,0,1)),(102,(-1,0,0,1,0,0)),(1,(-1,1,0,1,0,0)),(1,(0,-1,-1,0,0,0)),(1,(0,-1,0,-1,1,1)),(102,(0,-1,0,0,0,0)),(102,(0,-1,0,0,1,0)),(1,(0,-1,1,0,1,0)),(127,(0,0,-1,0,0,0)),(1,(0,0,0,-1,0,0)),(127,(0,0,0,-1,0,1)),(1,(0,0,0,0,-1,0)),(18426,(0,0,0,0,0,0)),(1,(0,0,0,0,1,0)),(127,(0,0,0,1,0,-1)),(1,(0,0,0,1,0,0)),(127,(0,0,1,0,0,0))]
def typedRow587 : LPoly := [(1,(0,1,-1,0,-1,0)),(102,(0,1,0,0,-1,0)),(102,(0,1,0,0,0,0)),(1,(0,1,0,1,-1,-1)),(1,(0,1,1,0,0,0)),(1,(1,-1,0,-1,0,0)),(102,(1,0,0,-1,0,0)),(1,(1,0,0,0,0,-1)),(127,(1,0,0,0,0,0)),(1,(1,1,0,-1,-1,0)),(1,(1,1,0,0,0,0))]
def typedRow588 : LPoly := (typedRow586++typedRow587)
def typedRow589 : LPoly := [(12,(-1,-1,0,0,0,0)),(1,(-1,-1,0,0,1,0)),(-1,(-1,-1,0,0,1,1)),(10,(-1,-1,0,1,1,0)),(1,(-1,0,-1,0,0,0)),(1,(-1,0,-1,1,0,0)),(1,(-1,0,0,-1,0,1)),(448,(-1,0,0,0,0,0)),(12,(-1,0,0,0,0,1)),(1,(-1,0,0,1,0,-1)),(332,(-1,0,0,1,0,0)),(-1,(-1,0,0,1,1,0)),(1,(-1,0,1,0,0,0)),(1,(-1,0,1,1,0,0)),(1,(-1,1,0,0,-1,0)),(10,(-1,1,0,1,0,0)),(12,(0,-1,-1,0,0,0)),(-1,(0,-1,0,-1,0,0)),(1,(0,-1,0,-1,0,1)),(12,(0,-1,0,-1,1,1))]
def typedRow590 : LPoly := [(332,(0,-1,0,0,0,0)),(332,(0,-1,0,0,1,0)),(1,(0,-1,0,1,0,-1)),(12,(0,-1,1,0,1,0)),(1,(0,0,-1,-1,0,1)),(-1,(0,0,-1,0,-1,0)),(448,(0,0,-1,0,0,0)),(1,(0,0,-1,1,0,-1)),(12,(0,0,0,-1,0,0)),(448,(0,0,0,-1,0,1)),(10,(0,0,0,0,-1,0)),(28127,(0,0,0,0,0,0)),(10,(0,0,0,0,1,0)),(448,(0,0,0,1,0,-1)),(12,(0,0,0,1,0,0)),(1,(0,0,1,-1,0,1)),(448,(0,0,1,0,0,0)),(-1,(0,0,1,0,1,0)),(1,(0,0,1,1,0,-1)),(12,(0,1,-1,0,-1,0))]
def typedRow591 : LPoly := [(1,(0,1,0,-1,0,1)),(332,(0,1,0,0,-1,0)),(332,(0,1,0,0,0,0)),(12,(0,1,0,1,-1,-1)),(1,(0,1,0,1,0,-1)),(-1,(0,1,0,1,0,0)),(12,(0,1,1,0,0,0)),(10,(1,-1,0,-1,0,0)),(1,(1,-1,0,0,1,0)),(1,(1,0,-1,-1,0,0)),(1,(1,0,-1,0,0,0)),(-1,(1,0,0,-1,-1,0)),(332,(1,0,0,-1,0,0)),(1,(1,0,0,-1,0,1)),(12,(1,0,0,0,0,-1)),(448,(1,0,0,0,0,0)),(1,(1,0,0,1,0,-1)),(1,(1,0,1,-1,0,0)),(1,(1,0,1,0,0,0)),(10,(1,1,0,-1,-1,0))]
def typedRow592 : LPoly := [(-1,(1,1,0,0,-1,-1)),(1,(1,1,0,0,-1,0)),(12,(1,1,0,0,0,0))]
def typedRow593 : LPoly := ((typedRow589++typedRow590)++(typedRow591++typedRow592))
def typedRow594 : LPoly := [(1,(-1,-1,-1,0,0,0)),(52,(-1,-1,0,0,0,0)),(8,(-1,-1,0,0,1,0)),(-8,(-1,-1,0,0,1,1)),(37,(-1,-1,0,1,1,0)),(1,(-1,-1,1,1,1,0)),(9,(-1,0,-1,0,0,0)),(8,(-1,0,-1,1,0,0)),(9,(-1,0,0,-1,0,1)),(1,(-1,0,0,0,-1,0)),(835,(-1,0,0,0,0,0)),(52,(-1,0,0,0,0,1)),(1,(-1,0,0,0,1,1)),(9,(-1,0,0,1,0,-1)),(586,(-1,0,0,1,0,0)),(-6,(-1,0,0,1,1,0)),(9,(-1,0,1,0,0,0)),(8,(-1,0,1,1,0,0)),(1,(-1,0,1,1,1,0)),(8,(-1,1,0,0,-1,0))]
def typedRow595 : LPoly := [(1,(-1,1,0,0,0,1)),(37,(-1,1,0,1,0,0)),(1,(-1,1,1,1,0,0)),(52,(0,-1,-1,0,0,0)),(-8,(0,-1,0,-1,0,0)),(8,(0,-1,0,-1,0,1)),(52,(0,-1,0,-1,1,1)),(586,(0,-1,0,0,0,0)),(586,(0,-1,0,0,1,0)),(8,(0,-1,0,1,0,-1)),(1,(0,-1,0,1,1,0)),(1,(0,-1,1,-1,1,1)),(52,(0,-1,1,0,1,0)),(9,(0,0,-1,-1,0,1)),(-8,(0,0,-1,0,-1,0)),(835,(0,0,-1,0,0,0)),(9,(0,0,-1,1,0,-1)),(1,(0,0,0,-1,-1,0)),(52,(0,0,0,-1,0,0)),(835,(0,0,0,-1,0,1))]
def typedRow596 : LPoly := [(1,(0,0,0,-1,1,1)),(37,(0,0,0,0,-1,0)),(1,(0,0,0,0,0,-1)),(26079,(0,0,0,0,0,0)),(1,(0,0,0,0,0,1)),(37,(0,0,0,0,1,0)),(1,(0,0,0,1,-1,-1)),(835,(0,0,0,1,0,-1)),(52,(0,0,0,1,0,0)),(1,(0,0,0,1,1,0)),(9,(0,0,1,-1,0,1)),(835,(0,0,1,0,0,0)),(-8,(0,0,1,0,1,0)),(9,(0,0,1,1,0,-1)),(52,(0,1,-1,0,-1,0)),(1,(0,1,-1,1,-1,-1)),(1,(0,1,0,-1,-1,0)),(8,(0,1,0,-1,0,1)),(586,(0,1,0,0,-1,0)),(586,(0,1,0,0,0,0))]
def typedRow597 : LPoly := [(52,(0,1,0,1,-1,-1)),(8,(0,1,0,1,0,-1)),(-8,(0,1,0,1,0,0)),(52,(0,1,1,0,0,0)),(1,(1,-1,-1,-1,0,0)),(37,(1,-1,0,-1,0,0)),(1,(1,-1,0,0,0,-1)),(8,(1,-1,0,0,1,0)),(1,(1,0,-1,-1,-1,0)),(8,(1,0,-1,-1,0,0)),(9,(1,0,-1,0,0,0)),(-6,(1,0,0,-1,-1,0)),(586,(1,0,0,-1,0,0)),(9,(1,0,0,-1,0,1)),(1,(1,0,0,0,-1,-1)),(52,(1,0,0,0,0,-1)),(835,(1,0,0,0,0,0)),(1,(1,0,0,0,1,0)),(9,(1,0,0,1,0,-1)),(8,(1,0,1,-1,0,0))]
def typedRow598 : LPoly := [(9,(1,0,1,0,0,0)),(1,(1,1,-1,-1,-1,0)),(37,(1,1,0,-1,-1,0)),(-8,(1,1,0,0,-1,-1)),(8,(1,1,0,0,-1,0)),(52,(1,1,0,0,0,0)),(1,(1,1,1,0,0,0))]
def typedRow599 : LPoly := ((typedRow594++typedRow595)++(typedRow596++(typedRow597++typedRow598)))
def typedRow600 : LPoly := [(8,(-1,-1,-1,0,0,0)),(1,(-1,-1,0,-1,0,1)),(1,(-1,-1,0,-1,1,1)),(99,(-1,-1,0,0,0,0)),(22,(-1,-1,0,0,1,0)),(-21,(-1,-1,0,0,1,1)),(1,(-1,-1,0,1,0,-1)),(62,(-1,-1,0,1,1,0)),(1,(-1,-1,1,0,1,0)),(-1,(-1,-1,1,0,1,1)),(6,(-1,-1,1,1,1,0)),(-1,(-1,0,-1,0,-1,0)),(24,(-1,0,-1,0,0,0)),(1,(-1,0,-1,0,0,1)),(22,(-1,0,-1,1,0,0)),(24,(-1,0,0,-1,0,1)),(6,(-1,0,0,0,-1,0)),(798,(-1,0,0,0,0,0)),(99,(-1,0,0,0,0,1)),(5,(-1,0,0,0,1,1))]
def typedRow601 : LPoly := [(24,(-1,0,0,1,0,-1)),(548,(-1,0,0,1,0,0)),(-12,(-1,0,0,1,1,0)),(24,(-1,0,1,0,0,0)),(1,(-1,0,1,0,0,1)),(-1,(-1,0,1,0,1,1)),(22,(-1,0,1,1,0,0)),(5,(-1,0,1,1,1,0)),(1,(-1,1,-1,0,-1,0)),(22,(-1,1,0,0,-1,0)),(6,(-1,1,0,0,0,1)),(1,(-1,1,0,1,-1,-1)),(62,(-1,1,0,1,0,0)),(6,(-1,1,1,1,0,0)),(-1,(0,-1,-1,-1,0,0)),(1,(0,-1,-1,-1,0,1)),(99,(0,-1,-1,0,0,0)),(1,(0,-1,-1,1,0,-1)),(-21,(0,-1,0,-1,0,0)),(22,(0,-1,0,-1,0,1))]
def typedRow602 : LPoly := [(99,(0,-1,0,-1,1,1)),(-1,(0,-1,0,0,0,-1)),(548,(0,-1,0,0,0,0)),(548,(0,-1,0,0,1,0)),(-1,(0,-1,0,0,1,1)),(22,(0,-1,0,1,0,-1)),(6,(0,-1,0,1,1,0)),(8,(0,-1,1,-1,1,1)),(99,(0,-1,1,0,1,0)),(-1,(0,0,-1,-1,-1,0)),(1,(0,0,-1,-1,0,0)),(24,(0,0,-1,-1,0,1)),(-21,(0,0,-1,0,-1,0)),(798,(0,0,-1,0,0,0)),(-1,(0,0,-1,1,-1,-1)),(24,(0,0,-1,1,0,-1)),(1,(0,0,-1,1,0,0)),(5,(0,0,0,-1,-1,0)),(99,(0,0,0,-1,0,0)),(798,(0,0,0,-1,0,1))]
def typedRow603 : LPoly := [(6,(0,0,0,-1,1,1)),(-1,(0,0,0,0,-1,-1)),(62,(0,0,0,0,-1,0)),(8,(0,0,0,0,0,-1)),(13659,(0,0,0,0,0,0)),(8,(0,0,0,0,0,1)),(62,(0,0,0,0,1,0)),(-1,(0,0,0,0,1,1)),(6,(0,0,0,1,-1,-1)),(798,(0,0,0,1,0,-1)),(99,(0,0,0,1,0,0)),(5,(0,0,0,1,1,0)),(1,(0,0,1,-1,0,0)),(24,(0,0,1,-1,0,1)),(-1,(0,0,1,-1,1,1)),(798,(0,0,1,0,0,0)),(-21,(0,0,1,0,1,0)),(24,(0,0,1,1,0,-1)),(1,(0,0,1,1,0,0)),(-1,(0,0,1,1,1,0))]
def typedRow604 : LPoly := [(99,(0,1,-1,0,-1,0)),(8,(0,1,-1,1,-1,-1)),(6,(0,1,0,-1,-1,0)),(22,(0,1,0,-1,0,1)),(-1,(0,1,0,0,-1,-1)),(548,(0,1,0,0,-1,0)),(548,(0,1,0,0,0,0)),(-1,(0,1,0,0,0,1)),(99,(0,1,0,1,-1,-1)),(22,(0,1,0,1,0,-1)),(-21,(0,1,0,1,0,0)),(1,(0,1,1,-1,0,1)),(99,(0,1,1,0,0,0)),(1,(0,1,1,1,0,-1)),(-1,(0,1,1,1,0,0)),(6,(1,-1,-1,-1,0,0)),(62,(1,-1,0,-1,0,0)),(1,(1,-1,0,-1,1,1)),(6,(1,-1,0,0,0,-1)),(22,(1,-1,0,0,1,0))]
def typedRow605 : LPoly := [(1,(1,-1,1,0,1,0)),(5,(1,0,-1,-1,-1,0)),(22,(1,0,-1,-1,0,0)),(-1,(1,0,-1,0,-1,-1)),(1,(1,0,-1,0,0,-1)),(24,(1,0,-1,0,0,0)),(-12,(1,0,0,-1,-1,0)),(548,(1,0,0,-1,0,0)),(24,(1,0,0,-1,0,1)),(5,(1,0,0,0,-1,-1)),(99,(1,0,0,0,0,-1)),(798,(1,0,0,0,0,0)),(6,(1,0,0,0,1,0)),(24,(1,0,0,1,0,-1)),(22,(1,0,1,-1,0,0)),(1,(1,0,1,0,0,-1)),(24,(1,0,1,0,0,0)),(-1,(1,0,1,0,1,0)),(6,(1,1,-1,-1,-1,0)),(-1,(1,1,-1,0,-1,-1))]
def typedRow606 : LPoly := [(1,(1,1,-1,0,-1,0)),(62,(1,1,0,-1,-1,0)),(1,(1,1,0,-1,0,1)),(-21,(1,1,0,0,-1,-1)),(22,(1,1,0,0,-1,0)),(99,(1,1,0,0,0,0)),(1,(1,1,0,1,-1,-1)),(1,(1,1,0,1,0,-1)),(8,(1,1,1,0,0,0))]
def typedRow607 : LPoly := ((typedRow600++(typedRow601++typedRow602))++((typedRow603++typedRow604)++(typedRow605++typedRow606)))
def typedRow608 : LPoly := [(18,(-1,-1,-1,0,0,0)),(4,(-1,-1,0,-1,0,1)),(4,(-1,-1,0,-1,1,1)),(79,(-1,-1,0,0,0,0)),(24,(-1,-1,0,0,1,0)),(-20,(-1,-1,0,0,1,1)),(4,(-1,-1,0,1,0,-1)),(45,(-1,-1,0,1,1,0)),(4,(-1,-1,1,0,1,0)),(-4,(-1,-1,1,0,1,1)),(11,(-1,-1,1,1,1,0)),(1,(-1,0,-1,-1,0,1)),(-4,(-1,0,-1,0,-1,0)),(20,(-1,0,-1,0,0,0)),(4,(-1,0,-1,0,0,1)),(1,(-1,0,-1,1,0,-1)),(24,(-1,0,-1,1,0,0)),(20,(-1,0,0,-1,0,1)),(11,(-1,0,0,0,-1,0)),(349,(-1,0,0,0,0,0))]
def typedRow609 : LPoly := [(79,(-1,0,0,0,0,1)),(8,(-1,0,0,0,1,1)),(1,(-1,0,0,1,-1,-1)),(20,(-1,0,0,1,0,-1)),(244,(-1,0,0,1,0,0)),(-8,(-1,0,0,1,1,0)),(1,(-1,0,1,-1,0,1)),(20,(-1,0,1,0,0,0)),(4,(-1,0,1,0,0,1)),(-4,(-1,0,1,0,1,1)),(1,(-1,0,1,1,0,-1)),(24,(-1,0,1,1,0,0)),(8,(-1,0,1,1,1,0)),(4,(-1,1,-1,0,-1,0)),(24,(-1,1,0,0,-1,0)),(11,(-1,1,0,0,0,1)),(4,(-1,1,0,1,-1,-1)),(45,(-1,1,0,1,0,0)),(1,(-1,1,1,0,0,1)),(11,(-1,1,1,1,0,0))]
def typedRow610 : LPoly := [(-4,(0,-1,-1,-1,0,0)),(4,(0,-1,-1,-1,0,1)),(79,(0,-1,-1,0,0,0)),(4,(0,-1,-1,1,0,-1)),(-20,(0,-1,0,-1,0,0)),(24,(0,-1,0,-1,0,1)),(79,(0,-1,0,-1,1,1)),(-4,(0,-1,0,0,0,-1)),(244,(0,-1,0,0,0,0)),(244,(0,-1,0,0,1,0)),(-4,(0,-1,0,0,1,1)),(24,(0,-1,0,1,0,-1)),(11,(0,-1,0,1,1,0)),(18,(0,-1,1,-1,1,1)),(79,(0,-1,1,0,1,0)),(1,(0,-1,1,1,1,0)),(-4,(0,0,-1,-1,-1,0)),(4,(0,0,-1,-1,0,0)),(20,(0,0,-1,-1,0,1)),(1,(0,0,-1,0,-1,-1))]
def typedRow611 : LPoly := [(-20,(0,0,-1,0,-1,0)),(349,(0,0,-1,0,0,0)),(-4,(0,0,-1,1,-1,-1)),(20,(0,0,-1,1,0,-1)),(4,(0,0,-1,1,0,0)),(8,(0,0,0,-1,-1,0)),(79,(0,0,0,-1,0,0)),(349,(0,0,0,-1,0,1)),(11,(0,0,0,-1,1,1)),(-4,(0,0,0,0,-1,-1)),(45,(0,0,0,0,-1,0)),(18,(0,0,0,0,0,-1)),(3491,(0,0,0,0,0,0)),(18,(0,0,0,0,0,1)),(45,(0,0,0,0,1,0)),(-4,(0,0,0,0,1,1)),(11,(0,0,0,1,-1,-1)),(349,(0,0,0,1,0,-1)),(79,(0,0,0,1,0,0)),(8,(0,0,0,1,1,0))]
def typedRow612 : LPoly := [(4,(0,0,1,-1,0,0)),(20,(0,0,1,-1,0,1)),(-4,(0,0,1,-1,1,1)),(349,(0,0,1,0,0,0)),(-20,(0,0,1,0,1,0)),(1,(0,0,1,0,1,1)),(20,(0,0,1,1,0,-1)),(4,(0,0,1,1,0,0)),(-4,(0,0,1,1,1,0)),(1,(0,1,-1,-1,-1,0)),(79,(0,1,-1,0,-1,0)),(18,(0,1,-1,1,-1,-1)),(11,(0,1,0,-1,-1,0)),(24,(0,1,0,-1,0,1)),(-4,(0,1,0,0,-1,-1)),(244,(0,1,0,0,-1,0)),(244,(0,1,0,0,0,0)),(-4,(0,1,0,0,0,1)),(79,(0,1,0,1,-1,-1)),(24,(0,1,0,1,0,-1))]
def typedRow613 : LPoly := [(-20,(0,1,0,1,0,0)),(4,(0,1,1,-1,0,1)),(79,(0,1,1,0,0,0)),(4,(0,1,1,1,0,-1)),(-4,(0,1,1,1,0,0)),(11,(1,-1,-1,-1,0,0)),(1,(1,-1,-1,0,0,-1)),(45,(1,-1,0,-1,0,0)),(4,(1,-1,0,-1,1,1)),(11,(1,-1,0,0,0,-1)),(24,(1,-1,0,0,1,0)),(4,(1,-1,1,0,1,0)),(8,(1,0,-1,-1,-1,0)),(24,(1,0,-1,-1,0,0)),(1,(1,0,-1,-1,0,1)),(-4,(1,0,-1,0,-1,-1)),(4,(1,0,-1,0,0,-1)),(20,(1,0,-1,0,0,0)),(1,(1,0,-1,1,0,-1)),(-8,(1,0,0,-1,-1,0))]
def typedRow614 : LPoly := [(244,(1,0,0,-1,0,0)),(20,(1,0,0,-1,0,1)),(1,(1,0,0,-1,1,1)),(8,(1,0,0,0,-1,-1)),(79,(1,0,0,0,0,-1)),(349,(1,0,0,0,0,0)),(11,(1,0,0,0,1,0)),(20,(1,0,0,1,0,-1)),(24,(1,0,1,-1,0,0)),(1,(1,0,1,-1,0,1)),(4,(1,0,1,0,0,-1)),(20,(1,0,1,0,0,0)),(-4,(1,0,1,0,1,0)),(1,(1,0,1,1,0,-1)),(11,(1,1,-1,-1,-1,0)),(-4,(1,1,-1,0,-1,-1)),(4,(1,1,-1,0,-1,0)),(45,(1,1,0,-1,-1,0)),(4,(1,1,0,-1,0,1)),(-20,(1,1,0,0,-1,-1))]
def typedRow615 : LPoly := [(24,(1,1,0,0,-1,0)),(79,(1,1,0,0,0,0)),(4,(1,1,0,1,-1,-1)),(4,(1,1,0,1,0,-1)),(18,(1,1,1,0,0,0))]
def typedRow616 : LPoly := (((typedRow608++typedRow609)++(typedRow610++typedRow611))++((typedRow612++typedRow613)++(typedRow614++typedRow615)))
def typedRow617 : LPoly := [(1,(-1,-1,-1,-1,0,1)),(10,(-1,-1,-1,0,0,0)),(1,(-1,-1,-1,1,0,-1)),(3,(-1,-1,0,-1,0,1)),(3,(-1,-1,0,-1,1,1)),(20,(-1,-1,0,0,0,0)),(9,(-1,-1,0,0,1,0)),(-5,(-1,-1,0,0,1,1)),(3,(-1,-1,0,1,0,-1)),(10,(-1,-1,0,1,1,0)),(1,(-1,-1,1,-1,1,1)),(3,(-1,-1,1,0,1,0)),(-3,(-1,-1,1,0,1,1)),(6,(-1,-1,1,1,1,0)),(-3,(-1,0,-1,0,-1,0)),(4,(-1,0,-1,0,0,0)),(3,(-1,0,-1,0,0,1)),(-1,(-1,0,-1,1,-1,-1)),(9,(-1,0,-1,1,0,0)),(4,(-1,0,0,-1,0,1))]
def typedRow618 : LPoly := [(6,(-1,0,0,0,-1,0)),(50,(-1,0,0,0,0,0)),(20,(-1,0,0,0,0,1)),(4,(-1,0,0,0,1,1)),(2,(-1,0,0,1,-1,-1)),(4,(-1,0,0,1,0,-1)),(38,(-1,0,0,1,0,0)),(4,(-1,0,1,0,0,0)),(3,(-1,0,1,0,0,1)),(-4,(-1,0,1,0,1,1)),(9,(-1,0,1,1,0,0)),(4,(-1,0,1,1,1,0)),(3,(-1,1,-1,0,-1,0)),(1,(-1,1,-1,1,-1,-1)),(9,(-1,1,0,0,-1,0)),(6,(-1,1,0,0,0,1)),(3,(-1,1,0,1,-1,-1)),(10,(-1,1,0,1,0,0)),(2,(-1,1,1,0,0,1)),(6,(-1,1,1,1,0,0))]
def typedRow619 : LPoly := [(-3,(0,-1,-1,-1,0,0)),(3,(0,-1,-1,-1,0,1)),(-1,(0,-1,-1,0,0,-1)),(20,(0,-1,-1,0,0,0)),(3,(0,-1,-1,1,0,-1)),(-5,(0,-1,0,-1,0,0)),(9,(0,-1,0,-1,0,1)),(20,(0,-1,0,-1,1,1)),(-3,(0,-1,0,0,0,-1)),(38,(0,-1,0,0,0,0)),(38,(0,-1,0,0,1,0)),(-3,(0,-1,0,0,1,1)),(9,(0,-1,0,1,0,-1)),(6,(0,-1,0,1,1,0)),(10,(0,-1,1,-1,1,1)),(20,(0,-1,1,0,1,0)),(-1,(0,-1,1,0,1,1)),(2,(0,-1,1,1,1,0)),(-4,(0,0,-1,-1,-1,0)),(3,(0,0,-1,-1,0,0))]
def typedRow620 : LPoly := [(4,(0,0,-1,-1,0,1)),(3,(0,0,-1,0,-1,-1)),(-5,(0,0,-1,0,-1,0)),(1,(0,0,-1,0,0,-1)),(50,(0,0,-1,0,0,0)),(1,(0,0,-1,0,0,1)),(-3,(0,0,-1,1,-1,-1)),(4,(0,0,-1,1,0,-1)),(3,(0,0,-1,1,0,0)),(4,(0,0,0,-1,-1,0)),(20,(0,0,0,-1,0,0)),(50,(0,0,0,-1,0,1)),(6,(0,0,0,-1,1,1)),(-4,(0,0,0,0,-1,-1)),(10,(0,0,0,0,-1,0)),(10,(0,0,0,0,0,-1)),(306,(0,0,0,0,0,0)),(10,(0,0,0,0,0,1)),(10,(0,0,0,0,1,0)),(-4,(0,0,0,0,1,1))]
def typedRow621 : LPoly := [(6,(0,0,0,1,-1,-1)),(50,(0,0,0,1,0,-1)),(20,(0,0,0,1,0,0)),(4,(0,0,0,1,1,0)),(3,(0,0,1,-1,0,0)),(4,(0,0,1,-1,0,1)),(-3,(0,0,1,-1,1,1)),(1,(0,0,1,0,0,-1)),(50,(0,0,1,0,0,0)),(1,(0,0,1,0,0,1)),(-5,(0,0,1,0,1,0)),(3,(0,0,1,0,1,1)),(4,(0,0,1,1,0,-1)),(3,(0,0,1,1,0,0)),(-4,(0,0,1,1,1,0)),(2,(0,1,-1,-1,-1,0)),(-1,(0,1,-1,0,-1,-1)),(20,(0,1,-1,0,-1,0)),(10,(0,1,-1,1,-1,-1)),(6,(0,1,0,-1,-1,0))]
def typedRow622 : LPoly := [(9,(0,1,0,-1,0,1)),(-3,(0,1,0,0,-1,-1)),(38,(0,1,0,0,-1,0)),(38,(0,1,0,0,0,0)),(-3,(0,1,0,0,0,1)),(20,(0,1,0,1,-1,-1)),(9,(0,1,0,1,0,-1)),(-5,(0,1,0,1,0,0)),(3,(0,1,1,-1,0,1)),(20,(0,1,1,0,0,0)),(-1,(0,1,1,0,0,1)),(3,(0,1,1,1,0,-1)),(-3,(0,1,1,1,0,0)),(6,(1,-1,-1,-1,0,0)),(2,(1,-1,-1,0,0,-1)),(10,(1,-1,0,-1,0,0)),(3,(1,-1,0,-1,1,1)),(6,(1,-1,0,0,0,-1)),(9,(1,-1,0,0,1,0)),(1,(1,-1,1,-1,1,1))]
def typedRow623 : LPoly := [(3,(1,-1,1,0,1,0)),(4,(1,0,-1,-1,-1,0)),(9,(1,0,-1,-1,0,0)),(-4,(1,0,-1,0,-1,-1)),(3,(1,0,-1,0,0,-1)),(4,(1,0,-1,0,0,0)),(38,(1,0,0,-1,0,0)),(4,(1,0,0,-1,0,1)),(2,(1,0,0,-1,1,1)),(4,(1,0,0,0,-1,-1)),(20,(1,0,0,0,0,-1)),(50,(1,0,0,0,0,0)),(6,(1,0,0,0,1,0)),(4,(1,0,0,1,0,-1)),(9,(1,0,1,-1,0,0)),(-1,(1,0,1,-1,1,1)),(3,(1,0,1,0,0,-1)),(4,(1,0,1,0,0,0)),(-3,(1,0,1,0,1,0)),(6,(1,1,-1,-1,-1,0))]
def typedRow624 : LPoly := [(-3,(1,1,-1,0,-1,-1)),(3,(1,1,-1,0,-1,0)),(1,(1,1,-1,1,-1,-1)),(10,(1,1,0,-1,-1,0)),(3,(1,1,0,-1,0,1)),(-5,(1,1,0,0,-1,-1)),(9,(1,1,0,0,-1,0)),(20,(1,1,0,0,0,0)),(3,(1,1,0,1,-1,-1)),(3,(1,1,0,1,0,-1)),(1,(1,1,1,-1,0,1)),(10,(1,1,1,0,0,0)),(1,(1,1,1,1,0,-1))]
def typedRow625 : LPoly := (((typedRow617++typedRow618)++(typedRow619++typedRow620))++((typedRow621++typedRow622)++(typedRow623++typedRow624)))
def SixDet23RootSum0Val : UPoly := [(0,typedRow581),(1,typedRow582),(2,typedRow583),(3,typedRow584),(4,typedRow585),(5,typedRow588),(6,typedRow593),(7,typedRow599),(8,typedRow607),(9,typedRow616),(10,typedRow625)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet23RootSum0Eq : addUP SixDet23RootTerm0Val SixDet23RootSum1Val = SixDet23RootSum0Val := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet23S0_0_1_2_3_4_5_6_7_8_9 : detFuel 10 SixDet23M [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] 0 = SixDet23UP := by
  change addUP (mulEntry (Entry.diag 2) (detFuel 9 SixDet23M [1, 2, 3, 4, 5, 6, 7, 8, 9] 1)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 9 SixDet23M [0, 2, 3, 4, 5, 6, 7, 8, 9] 1))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 9 SixDet23M [0, 1, 2, 3, 5, 6, 7, 8, 9] 1)) ([]))) = SixDet23UP
  rw [SixDet23S1_1_2_3_4_5_6_7_8_9, SixDet23S1_0_2_3_4_5_6_7_8_9, SixDet23S1_0_1_2_3_5_6_7_8_9]
  rw [SixDet23RootTerm0Eq, SixDet23RootTerm1Eq, SixDet23RootTerm2Eq]
  rw [SixDet23RootSum2Eq, SixDet23RootSum1Eq, SixDet23RootSum0Eq]
  rfl

lemma SixDet23Eq : detFuel 10 SixDet23M (List.finRange 10) 0 = SixDet23UP :=
  SixDet23S0_0_1_2_3_4_5_6_7_8_9
end Astra2.BenzenoidSix
end

section
namespace Astra2.BenzenoidSix
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open Astra2.BenzenoidFive (traceAbs_reindex_eq traceAbs_bipartite_le_of_det_le)
open scoped BigOperators Matrix ComplexConjugate
local instance instDecEdgeSixCase23 (H : Finset (ℤ × ℤ)) (u v : ℤ × ℤ × Bool) : Decidable (IsEdge H u v) := by
  unfold IsEdge; infer_instance

def SixCase23H : Finset (ℤ × ℤ) := {(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (2, 0)}
def SixCase23L : Fin 10 → ℤ × ℤ × Bool
  | ⟨0, _⟩ => (-1, -1, false)
  | ⟨1, _⟩ => (-1, 0, false)
  | ⟨2, _⟩ => (-1, 2, false)
  | ⟨3, _⟩ => (-1, 1, false)
  | ⟨4, _⟩ => (0, -1, false)
  | ⟨5, _⟩ => (0, 0, false)
  | ⟨6, _⟩ => (0, 1, false)
  | ⟨7, _⟩ => (1, -1, false)
  | ⟨8, _⟩ => (1, 0, false)
  | ⟨9, _⟩ => (2, -1, false)
def SixCase23R : Fin 12 → ℤ × ℤ × Bool
  | ⟨0, _⟩ => (-1, 0, true)
  | ⟨1, _⟩ => (-1, 1, true)
  | ⟨2, _⟩ => (-1, 2, true)
  | ⟨3, _⟩ => (0, -1, true)
  | ⟨4, _⟩ => (0, 0, true)
  | ⟨5, _⟩ => (0, 1, true)
  | ⟨6, _⟩ => (0, 2, true)
  | ⟨7, _⟩ => (1, -1, true)
  | ⟨8, _⟩ => (1, 0, true)
  | ⟨9, _⟩ => (1, 1, true)
  | ⟨10, _⟩ => (2, -1, true)
  | ⟨11, _⟩ => (2, 0, true)
def SixCase23V : Fin 10 ⊕ Fin 12 → ℤ × ℤ × Bool
  | Sum.inl i => SixCase23L i
  | Sum.inr j => SixCase23R j
def SixCase23Code (v : ℤ × ℤ × Bool) : Fin 10 ⊕ Fin 12 :=
  if v = (-1, -1, false) then Sum.inl 0 else
  if v = (-1, 0, false) then Sum.inl 1 else
  if v = (-1, 2, false) then Sum.inl 2 else
  if v = (-1, 1, false) then Sum.inl 3 else
  if v = (0, -1, false) then Sum.inl 4 else
  if v = (0, 0, false) then Sum.inl 5 else
  if v = (0, 1, false) then Sum.inl 6 else
  if v = (1, -1, false) then Sum.inl 7 else
  if v = (1, 0, false) then Sum.inl 8 else
  if v = (2, -1, false) then Sum.inl 9 else
  if v = (-1, 0, true) then Sum.inr 0 else
  if v = (-1, 1, true) then Sum.inr 1 else
  if v = (-1, 2, true) then Sum.inr 2 else
  if v = (0, -1, true) then Sum.inr 3 else
  if v = (0, 0, true) then Sum.inr 4 else
  if v = (0, 1, true) then Sum.inr 5 else
  if v = (0, 2, true) then Sum.inr 6 else
  if v = (1, -1, true) then Sum.inr 7 else
  if v = (1, 0, true) then Sum.inr 8 else
  if v = (1, 1, true) then Sum.inr 9 else
  if v = (2, -1, true) then Sum.inr 10 else
  if v = (2, 0, true) then Sum.inr 11 else
  Sum.inl 0
def SixCase23Adj (i : Fin 10) (j : Fin 12) : Bool :=
  match i.val, j.val with
  | 0, 0 => true
  | 0, 3 => true
  | 1, 0 => true
  | 1, 1 => true
  | 1, 4 => true
  | 2, 2 => true
  | 2, 6 => true
  | 3, 1 => true
  | 3, 2 => true
  | 3, 5 => true
  | 4, 3 => true
  | 4, 4 => true
  | 4, 7 => true
  | 5, 4 => true
  | 5, 5 => true
  | 5, 8 => true
  | 6, 5 => true
  | 6, 6 => true
  | 6, 9 => true
  | 7, 7 => true
  | 7, 8 => true
  | 7, 10 => true
  | 8, 8 => true
  | 8, 9 => true
  | 8, 11 => true
  | 9, 10 => true
  | 9, 11 => true
  | _, _ => false
def SixCase23Vec (i : Fin 10) (j : Fin 12) : Exp6 :=
  match i.val, j.val with
  | 4, 4 => (1, 0, 0, 0, 0, 0)
  | 5, 5 => (0, 1, 0, 0, 0, 0)
  | 6, 6 => (0, 0, 1, 0, 0, 0)
  | 7, 8 => (0, 0, 0, 1, 0, 0)
  | 8, 9 => (0, 0, 0, 0, 1, 0)
  | 9, 11 => (0, 0, 0, 0, 0, 1)
  | _, _ => zeroVec
def SixCase23M (i k : Fin 10) : Entry :=
  match i.val, k.val with
  | 0, 0 => Entry.diag 2
  | 0, 1 => Entry.off (0, 0, 0, 0, 0, 0)
  | 0, 4 => Entry.off (0, 0, 0, 0, 0, 0)
  | 1, 0 => Entry.off (0, 0, 0, 0, 0, 0)
  | 1, 1 => Entry.diag 3
  | 1, 3 => Entry.off (0, 0, 0, 0, 0, 0)
  | 1, 4 => Entry.off (-1, 0, 0, 0, 0, 0)
  | 1, 5 => Entry.off (0, 0, 0, 0, 0, 0)
  | 2, 2 => Entry.diag 2
  | 2, 3 => Entry.off (0, 0, 0, 0, 0, 0)
  | 2, 6 => Entry.off (0, 0, -1, 0, 0, 0)
  | 3, 1 => Entry.off (0, 0, 0, 0, 0, 0)
  | 3, 2 => Entry.off (0, 0, 0, 0, 0, 0)
  | 3, 3 => Entry.diag 3
  | 3, 5 => Entry.off (0, -1, 0, 0, 0, 0)
  | 3, 6 => Entry.off (0, 0, 0, 0, 0, 0)
  | 4, 0 => Entry.off (0, 0, 0, 0, 0, 0)
  | 4, 1 => Entry.off (1, 0, 0, 0, 0, 0)
  | 4, 4 => Entry.diag 3
  | 4, 5 => Entry.off (1, 0, 0, 0, 0, 0)
  | 4, 7 => Entry.off (0, 0, 0, 0, 0, 0)
  | 5, 1 => Entry.off (0, 0, 0, 0, 0, 0)
  | 5, 3 => Entry.off (0, 1, 0, 0, 0, 0)
  | 5, 4 => Entry.off (-1, 0, 0, 0, 0, 0)
  | 5, 5 => Entry.diag 3
  | 5, 6 => Entry.off (0, 1, 0, 0, 0, 0)
  | 5, 7 => Entry.off (0, 0, 0, -1, 0, 0)
  | 5, 8 => Entry.off (0, 0, 0, 0, 0, 0)
  | 6, 2 => Entry.off (0, 0, 1, 0, 0, 0)
  | 6, 3 => Entry.off (0, 0, 0, 0, 0, 0)
  | 6, 5 => Entry.off (0, -1, 0, 0, 0, 0)
  | 6, 6 => Entry.diag 3
  | 6, 8 => Entry.off (0, 0, 0, 0, -1, 0)
  | 7, 4 => Entry.off (0, 0, 0, 0, 0, 0)
  | 7, 5 => Entry.off (0, 0, 0, 1, 0, 0)
  | 7, 7 => Entry.diag 3
  | 7, 8 => Entry.off (0, 0, 0, 1, 0, 0)
  | 7, 9 => Entry.off (0, 0, 0, 0, 0, 0)
  | 8, 5 => Entry.off (0, 0, 0, 0, 0, 0)
  | 8, 6 => Entry.off (0, 0, 0, 0, 1, 0)
  | 8, 7 => Entry.off (0, 0, 0, -1, 0, 0)
  | 8, 8 => Entry.diag 3
  | 8, 9 => Entry.off (0, 0, 0, 0, 0, -1)
  | 9, 7 => Entry.off (0, 0, 0, 0, 0, 0)
  | 9, 8 => Entry.off (0, 0, 0, 0, 0, 1)
  | 9, 9 => Entry.diag 2
  | _, _ => Entry.zero
def SixCase23Gauge (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ) : ℤ × ℤ × Bool → ℝ := fun v =>
  if v = (-1, -1, false) then 0 else
  if v = (-1, 0, false) then θ (-1, -1, false) (-1, 0, true) + (-θ (-1, 0, false) (-1, 0, true)) else
  if v = (-1, 2, false) then θ (-1, -1, false) (-1, 0, true) + (-θ (-1, 0, false) (-1, 0, true)) + θ (-1, 0, false) (-1, 1, true) + (-θ (-1, 1, false) (-1, 1, true)) + θ (-1, 1, false) (-1, 2, true) + (-θ (-1, 2, false) (-1, 2, true)) else
  if v = (-1, 1, false) then θ (-1, -1, false) (-1, 0, true) + (-θ (-1, 0, false) (-1, 0, true)) + θ (-1, 0, false) (-1, 1, true) + (-θ (-1, 1, false) (-1, 1, true)) else
  if v = (0, -1, false) then θ (-1, -1, false) (0, -1, true) + (-θ (0, -1, false) (0, -1, true)) else
  if v = (0, 0, false) then θ (-1, -1, false) (-1, 0, true) + (-θ (-1, 0, false) (-1, 0, true)) + θ (-1, 0, false) (0, 0, true) + (-θ (0, 0, false) (0, 0, true)) else
  if v = (0, 1, false) then θ (-1, -1, false) (-1, 0, true) + (-θ (-1, 0, false) (-1, 0, true)) + θ (-1, 0, false) (-1, 1, true) + (-θ (-1, 1, false) (-1, 1, true)) + θ (-1, 1, false) (0, 1, true) + (-θ (0, 1, false) (0, 1, true)) else
  if v = (1, -1, false) then θ (-1, -1, false) (0, -1, true) + (-θ (0, -1, false) (0, -1, true)) + θ (0, -1, false) (1, -1, true) + (-θ (1, -1, false) (1, -1, true)) else
  if v = (1, 0, false) then θ (-1, -1, false) (-1, 0, true) + (-θ (-1, 0, false) (-1, 0, true)) + θ (-1, 0, false) (0, 0, true) + (-θ (0, 0, false) (0, 0, true)) + θ (0, 0, false) (1, 0, true) + (-θ (1, 0, false) (1, 0, true)) else
  if v = (2, -1, false) then θ (-1, -1, false) (0, -1, true) + (-θ (0, -1, false) (0, -1, true)) + θ (0, -1, false) (1, -1, true) + (-θ (1, -1, false) (1, -1, true)) + θ (1, -1, false) (2, -1, true) + (-θ (2, -1, false) (2, -1, true)) else
  if v = (-1, 0, true) then θ (-1, -1, false) (-1, 0, true) else
  if v = (-1, 1, true) then θ (-1, -1, false) (-1, 0, true) + (-θ (-1, 0, false) (-1, 0, true)) + θ (-1, 0, false) (-1, 1, true) else
  if v = (-1, 2, true) then θ (-1, -1, false) (-1, 0, true) + (-θ (-1, 0, false) (-1, 0, true)) + θ (-1, 0, false) (-1, 1, true) + (-θ (-1, 1, false) (-1, 1, true)) + θ (-1, 1, false) (-1, 2, true) else
  if v = (0, -1, true) then θ (-1, -1, false) (0, -1, true) else
  if v = (0, 0, true) then θ (-1, -1, false) (-1, 0, true) + (-θ (-1, 0, false) (-1, 0, true)) + θ (-1, 0, false) (0, 0, true) else
  if v = (0, 1, true) then θ (-1, -1, false) (-1, 0, true) + (-θ (-1, 0, false) (-1, 0, true)) + θ (-1, 0, false) (-1, 1, true) + (-θ (-1, 1, false) (-1, 1, true)) + θ (-1, 1, false) (0, 1, true) else
  if v = (0, 2, true) then θ (-1, -1, false) (-1, 0, true) + (-θ (-1, 0, false) (-1, 0, true)) + θ (-1, 0, false) (-1, 1, true) + (-θ (-1, 1, false) (-1, 1, true)) + θ (-1, 1, false) (-1, 2, true) + (-θ (-1, 2, false) (-1, 2, true)) + θ (-1, 2, false) (0, 2, true) else
  if v = (1, -1, true) then θ (-1, -1, false) (0, -1, true) + (-θ (0, -1, false) (0, -1, true)) + θ (0, -1, false) (1, -1, true) else
  if v = (1, 0, true) then θ (-1, -1, false) (-1, 0, true) + (-θ (-1, 0, false) (-1, 0, true)) + θ (-1, 0, false) (0, 0, true) + (-θ (0, 0, false) (0, 0, true)) + θ (0, 0, false) (1, 0, true) else
  if v = (1, 1, true) then θ (-1, -1, false) (-1, 0, true) + (-θ (-1, 0, false) (-1, 0, true)) + θ (-1, 0, false) (-1, 1, true) + (-θ (-1, 1, false) (-1, 1, true)) + θ (-1, 1, false) (0, 1, true) + (-θ (0, 1, false) (0, 1, true)) + θ (0, 1, false) (1, 1, true) else
  if v = (2, -1, true) then θ (-1, -1, false) (0, -1, true) + (-θ (0, -1, false) (0, -1, true)) + θ (0, -1, false) (1, -1, true) + (-θ (1, -1, false) (1, -1, true)) + θ (1, -1, false) (2, -1, true) else
  if v = (2, 0, true) then θ (-1, -1, false) (-1, 0, true) + (-θ (-1, 0, false) (-1, 0, true)) + θ (-1, 0, false) (0, 0, true) + (-θ (0, 0, false) (0, 0, true)) + θ (0, 0, false) (1, 0, true) + (-θ (1, 0, false) (1, 0, true)) + θ (1, 0, false) (2, 0, true) else
  0
def SixCase23Flux (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ) : Fin 6 → ℝ
  | ⟨0, _⟩ => θ (0, -1, false) (0, 0, true) + SixCase23Gauge θ (0, -1, false) - SixCase23Gauge θ (0, 0, true)
  | ⟨1, _⟩ => θ (0, 0, false) (0, 1, true) + SixCase23Gauge θ (0, 0, false) - SixCase23Gauge θ (0, 1, true)
  | ⟨2, _⟩ => θ (0, 1, false) (0, 2, true) + SixCase23Gauge θ (0, 1, false) - SixCase23Gauge θ (0, 2, true)
  | ⟨3, _⟩ => θ (1, -1, false) (1, 0, true) + SixCase23Gauge θ (1, -1, false) - SixCase23Gauge θ (1, 0, true)
  | ⟨4, _⟩ => θ (1, 0, false) (1, 1, true) + SixCase23Gauge θ (1, 0, false) - SixCase23Gauge θ (1, 1, true)
  | ⟨5, _⟩ => θ (2, -1, false) (2, 0, true) + SixCase23Gauge θ (2, -1, false) - SixCase23Gauge θ (2, 0, true)
lemma SixCase23Code_left : Function.LeftInverse SixCase23Code SixCase23V := by
  have h : ∀ x : Fin 10 ⊕ Fin 12, SixCase23Code (SixCase23V x) = x := by decide
  exact h

lemma SixCase23V_mem (x : Fin 10 ⊕ Fin 12) : SixCase23V x ∈ verts SixCase23H := by
  have h : ∀ x : Fin 10 ⊕ Fin 12, SixCase23V x ∈ verts SixCase23H := by decide
  exact h x

lemma SixCase23V_card : Fintype.card (Fin 10 ⊕ Fin 12) = (verts SixCase23H).card := by decide

noncomputable def SixCase23Equiv : Fin 10 ⊕ Fin 12 ≃ verts SixCase23H :=
  Equiv.ofBijective (fun x => ⟨SixCase23V x, SixCase23V_mem x⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun _ _ h => SixCase23Code_left.injective (congrArg Subtype.val h), by rw [Fintype.card_coe]; exact SixCase23V_card⟩)

lemma SixCase23Edge_LL (i j : Fin 10) : ¬ IsEdge SixCase23H (SixCase23L i) (SixCase23L j) := by
  have h : ∀ i j : Fin 10, ¬ IsEdge SixCase23H (SixCase23L i) (SixCase23L j) := by decide
  exact h i j
lemma SixCase23Edge_RR (i j : Fin 12) : ¬ IsEdge SixCase23H (SixCase23R i) (SixCase23R j) := by
  have h : ∀ i j : Fin 12, ¬ IsEdge SixCase23H (SixCase23R i) (SixCase23R j) := by decide
  exact h i j
lemma SixCase23Edge_LR (i : Fin 10) (j : Fin 12) : IsEdge SixCase23H (SixCase23L i) (SixCase23R j) ↔ SixCase23Adj i j=true := by
  have h : ∀ (i : Fin 10) (j : Fin 12), IsEdge SixCase23H (SixCase23L i) (SixCase23R j) ↔ SixCase23Adj i j=true := by decide
  exact h i j
lemma SixCase23Edge_RL (j : Fin 12) (i : Fin 10) : IsEdge SixCase23H (SixCase23R j) (SixCase23L i) ↔ SixCase23Adj i j=true := by
  have h : ∀ (i : Fin 10) (j : Fin 12), IsEdge SixCase23H (SixCase23R j) (SixCase23L i) ↔ SixCase23Adj i j=true := by decide
  exact h i j

lemma SixCase23EdgePhaseRow0 (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ)
    (k : Fin 12) (h : SixCase23Adj 0 k=true) :
    θ (SixCase23L 0) (SixCase23R k) + SixCase23Gauge θ (SixCase23L 0) - SixCase23Gauge θ (SixCase23R k) =
      dotVec (SixCase23Vec 0 k) (SixCase23Flux θ) := by
  fin_cases k <;> simp [SixCase23Adj] at h <;>
    simp [SixCase23L,SixCase23R,SixCase23Gauge,SixCase23Vec,SixCase23Flux,dotVec,zeroVec] <;> try ring

lemma SixCase23EdgePhaseRow1 (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ)
    (k : Fin 12) (h : SixCase23Adj 1 k=true) :
    θ (SixCase23L 1) (SixCase23R k) + SixCase23Gauge θ (SixCase23L 1) - SixCase23Gauge θ (SixCase23R k) =
      dotVec (SixCase23Vec 1 k) (SixCase23Flux θ) := by
  fin_cases k <;> simp [SixCase23Adj] at h <;>
    simp [SixCase23L,SixCase23R,SixCase23Gauge,SixCase23Vec,SixCase23Flux,dotVec,zeroVec] <;> try ring

lemma SixCase23EdgePhaseRow2 (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ)
    (k : Fin 12) (h : SixCase23Adj 2 k=true) :
    θ (SixCase23L 2) (SixCase23R k) + SixCase23Gauge θ (SixCase23L 2) - SixCase23Gauge θ (SixCase23R k) =
      dotVec (SixCase23Vec 2 k) (SixCase23Flux θ) := by
  fin_cases k <;> simp [SixCase23Adj] at h <;>
    simp [SixCase23L,SixCase23R,SixCase23Gauge,SixCase23Vec,SixCase23Flux,dotVec,zeroVec] <;> try ring

lemma SixCase23EdgePhaseRow3 (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ)
    (k : Fin 12) (h : SixCase23Adj 3 k=true) :
    θ (SixCase23L 3) (SixCase23R k) + SixCase23Gauge θ (SixCase23L 3) - SixCase23Gauge θ (SixCase23R k) =
      dotVec (SixCase23Vec 3 k) (SixCase23Flux θ) := by
  fin_cases k <;> simp [SixCase23Adj] at h <;>
    simp [SixCase23L,SixCase23R,SixCase23Gauge,SixCase23Vec,SixCase23Flux,dotVec,zeroVec] <;> try ring

lemma SixCase23EdgePhaseRow4 (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ)
    (k : Fin 12) (h : SixCase23Adj 4 k=true) :
    θ (SixCase23L 4) (SixCase23R k) + SixCase23Gauge θ (SixCase23L 4) - SixCase23Gauge θ (SixCase23R k) =
      dotVec (SixCase23Vec 4 k) (SixCase23Flux θ) := by
  fin_cases k <;> simp [SixCase23Adj] at h <;>
    simp [SixCase23L,SixCase23R,SixCase23Gauge,SixCase23Vec,SixCase23Flux,dotVec,zeroVec] <;> try ring

lemma SixCase23EdgePhaseRow5 (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ)
    (k : Fin 12) (h : SixCase23Adj 5 k=true) :
    θ (SixCase23L 5) (SixCase23R k) + SixCase23Gauge θ (SixCase23L 5) - SixCase23Gauge θ (SixCase23R k) =
      dotVec (SixCase23Vec 5 k) (SixCase23Flux θ) := by
  fin_cases k <;> simp [SixCase23Adj] at h <;>
    simp [SixCase23L,SixCase23R,SixCase23Gauge,SixCase23Vec,SixCase23Flux,dotVec,zeroVec] <;> try ring

lemma SixCase23EdgePhaseRow6 (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ)
    (k : Fin 12) (h : SixCase23Adj 6 k=true) :
    θ (SixCase23L 6) (SixCase23R k) + SixCase23Gauge θ (SixCase23L 6) - SixCase23Gauge θ (SixCase23R k) =
      dotVec (SixCase23Vec 6 k) (SixCase23Flux θ) := by
  fin_cases k <;> simp [SixCase23Adj] at h <;>
    simp [SixCase23L,SixCase23R,SixCase23Gauge,SixCase23Vec,SixCase23Flux,dotVec,zeroVec] <;> try ring

lemma SixCase23EdgePhaseRow7 (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ)
    (k : Fin 12) (h : SixCase23Adj 7 k=true) :
    θ (SixCase23L 7) (SixCase23R k) + SixCase23Gauge θ (SixCase23L 7) - SixCase23Gauge θ (SixCase23R k) =
      dotVec (SixCase23Vec 7 k) (SixCase23Flux θ) := by
  fin_cases k <;> simp [SixCase23Adj] at h <;>
    simp [SixCase23L,SixCase23R,SixCase23Gauge,SixCase23Vec,SixCase23Flux,dotVec,zeroVec] <;> try ring

lemma SixCase23EdgePhaseRow8 (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ)
    (k : Fin 12) (h : SixCase23Adj 8 k=true) :
    θ (SixCase23L 8) (SixCase23R k) + SixCase23Gauge θ (SixCase23L 8) - SixCase23Gauge θ (SixCase23R k) =
      dotVec (SixCase23Vec 8 k) (SixCase23Flux θ) := by
  fin_cases k <;> simp [SixCase23Adj] at h <;>
    simp [SixCase23L,SixCase23R,SixCase23Gauge,SixCase23Vec,SixCase23Flux,dotVec,zeroVec] <;> try ring

lemma SixCase23EdgePhaseRow9 (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ)
    (k : Fin 12) (h : SixCase23Adj 9 k=true) :
    θ (SixCase23L 9) (SixCase23R k) + SixCase23Gauge θ (SixCase23L 9) - SixCase23Gauge θ (SixCase23R k) =
      dotVec (SixCase23Vec 9 k) (SixCase23Flux θ) := by
  fin_cases k <;> simp [SixCase23Adj] at h <;>
    simp [SixCase23L,SixCase23R,SixCase23Gauge,SixCase23Vec,SixCase23Flux,dotVec,zeroVec] <;> try ring

lemma SixCase23Edge_phase (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ) (i : Fin 10) (j : Fin 12) (h : SixCase23Adj i j=true) :
    θ (SixCase23L i) (SixCase23R j) + SixCase23Gauge θ (SixCase23L i) - SixCase23Gauge θ (SixCase23R j) =
      dotVec (SixCase23Vec i j) (SixCase23Flux θ) := by
  fin_cases i
  · exact SixCase23EdgePhaseRow0 θ j h
  · exact SixCase23EdgePhaseRow1 θ j h
  · exact SixCase23EdgePhaseRow2 θ j h
  · exact SixCase23EdgePhaseRow3 θ j h
  · exact SixCase23EdgePhaseRow4 θ j h
  · exact SixCase23EdgePhaseRow5 θ j h
  · exact SixCase23EdgePhaseRow6 θ j h
  · exact SixCase23EdgePhaseRow7 θ j h
  · exact SixCase23EdgePhaseRow8 θ j h
  · exact SixCase23EdgePhaseRow9 θ j h

lemma SixCase23Diag : ∀ i, SixCase23M i i = Entry.diag ((common SixCase23Adj i i).card : ℤ) := by
  intro i;fin_cases i <;> decide +kernel

lemma SixCase23OffRow0 : ∀ k, (0:Fin 10)≠k →
    (common SixCase23Adj (0:Fin 10) k=∅ ∧ SixCase23M (0:Fin 10) k=Entry.zero) ∨
    ∃ j : Fin 12, common SixCase23Adj (0:Fin 10) k={j} ∧ SixCase23M (0:Fin 10) k=Entry.off (addVec (SixCase23Vec (0:Fin 10) j) (negVec (SixCase23Vec k j))) := by decide +kernel

lemma SixCase23OffRow1 : ∀ k, (1:Fin 10)≠k →
    (common SixCase23Adj (1:Fin 10) k=∅ ∧ SixCase23M (1:Fin 10) k=Entry.zero) ∨
    ∃ j : Fin 12, common SixCase23Adj (1:Fin 10) k={j} ∧ SixCase23M (1:Fin 10) k=Entry.off (addVec (SixCase23Vec (1:Fin 10) j) (negVec (SixCase23Vec k j))) := by decide +kernel

lemma SixCase23OffRow2 : ∀ k, (2:Fin 10)≠k →
    (common SixCase23Adj (2:Fin 10) k=∅ ∧ SixCase23M (2:Fin 10) k=Entry.zero) ∨
    ∃ j : Fin 12, common SixCase23Adj (2:Fin 10) k={j} ∧ SixCase23M (2:Fin 10) k=Entry.off (addVec (SixCase23Vec (2:Fin 10) j) (negVec (SixCase23Vec k j))) := by decide +kernel

lemma SixCase23OffRow3 : ∀ k, (3:Fin 10)≠k →
    (common SixCase23Adj (3:Fin 10) k=∅ ∧ SixCase23M (3:Fin 10) k=Entry.zero) ∨
    ∃ j : Fin 12, common SixCase23Adj (3:Fin 10) k={j} ∧ SixCase23M (3:Fin 10) k=Entry.off (addVec (SixCase23Vec (3:Fin 10) j) (negVec (SixCase23Vec k j))) := by decide +kernel

lemma SixCase23OffRow4 : ∀ k, (4:Fin 10)≠k →
    (common SixCase23Adj (4:Fin 10) k=∅ ∧ SixCase23M (4:Fin 10) k=Entry.zero) ∨
    ∃ j : Fin 12, common SixCase23Adj (4:Fin 10) k={j} ∧ SixCase23M (4:Fin 10) k=Entry.off (addVec (SixCase23Vec (4:Fin 10) j) (negVec (SixCase23Vec k j))) := by decide +kernel

lemma SixCase23OffRow5 : ∀ k, (5:Fin 10)≠k →
    (common SixCase23Adj (5:Fin 10) k=∅ ∧ SixCase23M (5:Fin 10) k=Entry.zero) ∨
    ∃ j : Fin 12, common SixCase23Adj (5:Fin 10) k={j} ∧ SixCase23M (5:Fin 10) k=Entry.off (addVec (SixCase23Vec (5:Fin 10) j) (negVec (SixCase23Vec k j))) := by decide +kernel

lemma SixCase23OffRow6 : ∀ k, (6:Fin 10)≠k →
    (common SixCase23Adj (6:Fin 10) k=∅ ∧ SixCase23M (6:Fin 10) k=Entry.zero) ∨
    ∃ j : Fin 12, common SixCase23Adj (6:Fin 10) k={j} ∧ SixCase23M (6:Fin 10) k=Entry.off (addVec (SixCase23Vec (6:Fin 10) j) (negVec (SixCase23Vec k j))) := by decide +kernel

lemma SixCase23OffRow7 : ∀ k, (7:Fin 10)≠k →
    (common SixCase23Adj (7:Fin 10) k=∅ ∧ SixCase23M (7:Fin 10) k=Entry.zero) ∨
    ∃ j : Fin 12, common SixCase23Adj (7:Fin 10) k={j} ∧ SixCase23M (7:Fin 10) k=Entry.off (addVec (SixCase23Vec (7:Fin 10) j) (negVec (SixCase23Vec k j))) := by decide +kernel

lemma SixCase23OffRow8 : ∀ k, (8:Fin 10)≠k →
    (common SixCase23Adj (8:Fin 10) k=∅ ∧ SixCase23M (8:Fin 10) k=Entry.zero) ∨
    ∃ j : Fin 12, common SixCase23Adj (8:Fin 10) k={j} ∧ SixCase23M (8:Fin 10) k=Entry.off (addVec (SixCase23Vec (8:Fin 10) j) (negVec (SixCase23Vec k j))) := by decide +kernel

lemma SixCase23OffRow9 : ∀ k, (9:Fin 10)≠k →
    (common SixCase23Adj (9:Fin 10) k=∅ ∧ SixCase23M (9:Fin 10) k=Entry.zero) ∨
    ∃ j : Fin 12, common SixCase23Adj (9:Fin 10) k={j} ∧ SixCase23M (9:Fin 10) k=Entry.off (addVec (SixCase23Vec (9:Fin 10) j) (negVec (SixCase23Vec k j))) := by decide +kernel

lemma SixCase23Off : ∀ i k, i≠k →
    (common SixCase23Adj i k=∅ ∧ SixCase23M i k=Entry.zero) ∨
    ∃ j : Fin 12, common SixCase23Adj i k={j} ∧ SixCase23M i k=Entry.off (addVec (SixCase23Vec i j) (negVec (SixCase23Vec k j))) := by
  intro i
  fin_cases i
  · exact SixCase23OffRow0
  · exact SixCase23OffRow1
  · exact SixCase23OffRow2
  · exact SixCase23OffRow3
  · exact SixCase23OffRow4
  · exact SixCase23OffRow5
  · exact SixCase23OffRow6
  · exact SixCase23OffRow7
  · exact SixCase23OffRow8
  · exact SixCase23OffRow9

lemma SixCase23NoDiag (i k : Fin 10) (d : ℤ) (h : SixCase23M i k=Entry.diag d) : i=k := by
  by_contra hn
  rcases SixCase23Off i k hn with ⟨_, hz⟩ | ⟨j,_,ho⟩
  · rw [hz] at h; contradiction
  · rw [ho] at h; contradiction

theorem SixCase23BoundFromPolys
    (up : UPoly) (cert : List CertRow)
    (detEq : detFuel 10 SixCase23M (List.finRange 10) 0 = up)
    (compEq : normUP up = normCert cert)
    (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ) (hskew : ∀ u v, θ v u = -θ u v) :
    traceAbs (hamiltonian SixCase23H θ) ≤ traceAbs (hamiltonian SixCase23H fun _ _ => 0) := by
  rw [← OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1.traceAbs_gauge SixCase23H θ (SixCase23Gauge θ)]
  let B := codedB SixCase23Adj SixCase23Vec
  have hrew : ∀ φ : Fin 6 → ℝ, ∀ θ' : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ,
      (∀ u v, θ' v u = -θ' u v) →
      (∀ i j, SixCase23Adj i j = true → θ' (SixCase23L i) (SixCase23R j) = dotVec (SixCase23Vec i j) φ) →
      traceAbs (hamiltonian SixCase23H θ') = traceAbs (Matrix.fromBlocks (0 : Matrix (Fin 10) (Fin 10) ℂ) (B φ) (B φ)ᴴ (0 : Matrix (Fin 12) (Fin 12) ℂ)) := by
    intro φ θ' hsk' hph'
    apply traceAbs_reindex_eq SixCase23Equiv
    ext x y
    rcases x with i | j <;> rcases y with k | l
    · simp [Matrix.reindex_apply, Matrix.submatrix_apply, SixCase23Equiv, SixCase23V, hamiltonian, SixCase23Edge_LL]
    · change hamiltonian SixCase23H θ' ⟨SixCase23L i, SixCase23V_mem (Sum.inl i)⟩ ⟨SixCase23R l, SixCase23V_mem (Sum.inr l)⟩ = B φ i l
      simp only [hamiltonian, SixCase23Edge_LR, B,codedB,phaseEntry]
      split_ifs with h
      · rw [hph' i l h]
      · rfl
    · change hamiltonian SixCase23H θ' ⟨SixCase23R j, SixCase23V_mem (Sum.inr j)⟩ ⟨SixCase23L k, SixCase23V_mem (Sum.inl k)⟩ = star (B φ k j)
      simp only [hamiltonian, SixCase23Edge_RL, B,codedB,phaseEntry]
      split_ifs with h
      · rw [hsk' (SixCase23L k) (SixCase23R j), hph' k j h, Complex.star_def, ← Complex.exp_conj]; congr 1; simp
      · simp
    · simp [Matrix.reindex_apply, Matrix.submatrix_apply, SixCase23Equiv, SixCase23V, hamiltonian, SixCase23Edge_RR]
  rw [hrew (SixCase23Flux θ) (fun u v => θ u v + SixCase23Gauge θ u - SixCase23Gauge θ v) (fun u v => by rw [hskew v u]; ring) (fun i j h => SixCase23Edge_phase θ i j h)]
  rw [hrew (fun _ => 0) (fun _ _ => 0) (fun _ _ => by ring) (fun i j _ => by simp [dotVec])]
  apply traceAbs_bipartite_le_of_det_le
  intro t ht
  have hd : ∀ φ : Fin 6 → ℝ, (Matrix.det ((1 : Matrix (Fin 10) (Fin 10) ℂ) + ((t ^ 2 : ℝ) : ℂ) • (B φ * (B φ)ᴴ))).re = evalUPR φ up (t ^ 2) := by
    intro φ
    have H := detFuel_eq_det (M := SixCase23M) (φ := φ) (u := ((t ^ 2 : ℝ) : ℂ)) (A := B φ * (B φ)ᴴ)
      (fun i => ⟨_, SixCase23Diag i⟩) SixCase23NoDiag
      (fun i k => BBH_eq SixCase23Adj SixCase23Vec SixCase23M SixCase23Diag SixCase23Off φ i k)
    rw [← H, detEq,evalUP_re]
  rw [hd (SixCase23Flux θ), hd (fun _ => 0)]
  exact evalUPR_le_cert (SixCase23Flux θ) up cert (t^2) (sq_nonneg t) compEq

end Astra2.BenzenoidSix
end
namespace Astra2.BenzenoidSix
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
theorem SixCase23ActualBound
    (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ)
    (hskew : ∀ u v, θ v u = -θ u v) :
    traceAbs (hamiltonian SixCase23H θ) ≤ traceAbs (hamiltonian SixCase23H fun _ _=>0) := by
  apply SixCase23BoundFromPolys SixGap23UP SixGap23Cert _ SixGap23CompEq θ hskew
  have hm : SixCase23M=SixDet23M := rfl
  have hu : SixDet23UP=SixGap23UP := rfl
  rw [hm,←hu]
  exact SixDet23Eq

end Astra2.BenzenoidSix

open OMA.S_benzenoid_zero_flux_minimises_huckel_energy Astra2.BenzenoidSix in
theorem OMA.solution : OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro θ hθ
  exact SixCase23ActualBound θ hθ
