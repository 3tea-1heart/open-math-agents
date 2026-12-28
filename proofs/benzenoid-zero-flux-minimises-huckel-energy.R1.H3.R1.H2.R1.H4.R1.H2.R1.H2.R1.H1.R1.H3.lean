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
local instance BenzenoidSixGap37PartitionedV1LPDec : DecidableEq LPoly := lpDecEq

def SixGap37Row0 : LPoly := [(1,(0,0,0,0,0,0))]
def SixGap37CertRow0 : CertRow := ([],[])
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixGap37CompRow0 :
    normGapLP SixGap37Row0 = normGapLP (compLP SixGap37CertRow0.1 SixGap37CertRow0.2) := by decide +kernel

def SixGap37Row1 : LPoly := [(27,(0,0,0,0,0,0))]
def SixGap37CertRow1 : CertRow := ([],[])
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixGap37CompRow1 :
    normGapLP SixGap37Row1 = normGapLP (compLP SixGap37CertRow1.1 SixGap37CertRow1.2) := by decide +kernel

def SixGap37Row2 : LPoly := [(309,(0,0,0,0,0,0))]
def SixGap37CertRow2 : CertRow := ([],[])
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixGap37CompRow2 :
    normGapLP SixGap37Row2 = normGapLP (compLP SixGap37CertRow2.1 SixGap37CertRow2.2) := by decide +kernel

def SixGap37Row3 : LPoly := [(1,(-1,0,0,0,0,0)),(1,(-1,0,0,1,0,0)),(1,(0,-1,0,0,0,0)),(1,(0,-1,0,0,1,0)),(1,(0,0,-1,0,0,0)),(1,(0,0,-1,0,0,1)),(1962,(0,0,0,0,0,0)),(1,(0,0,1,0,0,-1)),(1,(0,0,1,0,0,0)),(1,(0,1,0,0,-1,0)),(1,(0,1,0,0,0,0)),(1,(1,0,0,-1,0,0)),(1,(1,0,0,0,0,0))]
def SixGap37CertRow3 : CertRow := ([],[(2,(0,0,1,0,0,-1)),(2,(0,1,0,0,-1,0)),(2,(1,0,0,-1,0,0)),(2,(0,0,-1,0,0,0)),(2,(0,-1,0,0,0,0)),(2,(-1,0,0,0,0,0))])
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixGap37CompRow3 :
    normGapLP SixGap37Row3 = normGapLP (compLP SixGap37CertRow3.1 SixGap37CertRow3.2) := by decide +kernel

def SixGap37Row4 : LPoly := [(17,(-1,0,0,0,0,0)),(15,(-1,0,0,1,0,0)),(17,(0,-1,0,0,0,0)),(18,(0,-1,0,0,1,0)),(17,(0,0,-1,0,0,0)),(18,(0,0,-1,0,0,1)),(7596,(0,0,0,0,0,0)),(18,(0,0,1,0,0,-1)),(17,(0,0,1,0,0,0)),(18,(0,1,0,0,-1,0)),(17,(0,1,0,0,0,0)),(15,(1,0,0,-1,0,0)),(17,(1,0,0,0,0,0))]
def SixGap37CertRow4 : CertRow := ([],[(36,(0,0,1,0,0,-1)),(36,(0,1,0,0,-1,0)),(30,(1,0,0,-1,0,0)),(34,(0,0,-1,0,0,0)),(34,(0,-1,0,0,0,0)),(34,(-1,0,0,0,0,0))])
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixGap37CompRow4 :
    normGapLP SixGap37Row4 = normGapLP (compLP SixGap37CertRow4.1 SixGap37CertRow4.2) := by decide +kernel

def typedRow0 : LPoly := [(1,(-1,-1,0,0,0,0)),(1,(-1,-1,0,1,1,0)),(1,(-1,0,-1,0,0,0)),(1,(-1,0,-1,1,0,1)),(114,(-1,0,0,0,0,0)),(91,(-1,0,0,1,0,0)),(1,(-1,0,1,1,0,0)),(1,(-1,1,0,1,0,0)),(114,(0,-1,0,0,0,0)),(128,(0,-1,0,0,1,0)),(114,(0,0,-1,0,0,0)),(128,(0,0,-1,0,0,1)),(1,(0,0,0,-1,0,0)),(1,(0,0,0,0,-1,0)),(1,(0,0,0,0,0,-1)),(18557,(0,0,0,0,0,0)),(1,(0,0,0,0,0,1)),(1,(0,0,0,0,1,0)),(1,(0,0,0,1,0,0)),(128,(0,0,1,0,0,-1))]
def typedRow1 : LPoly := [(114,(0,0,1,0,0,0)),(128,(0,1,0,0,-1,0)),(114,(0,1,0,0,0,0)),(1,(1,-1,0,-1,0,0)),(1,(1,0,-1,-1,0,0)),(91,(1,0,0,-1,0,0)),(114,(1,0,0,0,0,0)),(1,(1,0,1,-1,0,-1)),(1,(1,0,1,0,0,0)),(1,(1,1,0,-1,-1,0)),(1,(1,1,0,0,0,0))]
def SixGap37Row5 : LPoly := (typedRow0++typedRow1)
def SixGap37CertRow5 : CertRow := ([],[(256,(0,0,1,0,0,-1)),(256,(0,1,0,0,-1,0)),(182,(1,0,0,-1,0,0)),(2,(1,0,1,-1,0,-1)),(2,(1,1,0,-1,-1,0)),(228,(0,0,-1,0,0,0)),(2,(0,0,0,0,0,-1)),(2,(1,0,-1,-1,0,0)),(228,(0,-1,0,0,0,0)),(2,(0,0,0,0,-1,0)),(2,(1,-1,0,-1,0,0)),(228,(-1,0,0,0,0,0)),(2,(0,0,0,-1,0,0)),(2,(-1,0,-1,0,0,0)),(2,(-1,-1,0,0,0,0))])
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixGap37CompRow5 :
    normGapLP SixGap37Row5 = normGapLP (compLP SixGap37CertRow5.1 SixGap37CertRow5.2) := by decide +kernel

def typedRow2 : LPoly := [(12,(-1,-1,0,0,0,0)),(1,(-1,-1,0,0,1,0)),(11,(-1,-1,0,1,1,0)),(12,(-1,0,-1,0,0,0)),(1,(-1,0,-1,0,0,1)),(11,(-1,0,-1,1,0,1)),(386,(-1,0,0,0,0,0)),(286,(-1,0,0,1,0,0)),(-1,(-1,0,0,1,0,1)),(-1,(-1,0,0,1,1,0)),(1,(-1,0,1,0,0,-1)),(10,(-1,0,1,1,0,0)),(1,(-1,1,0,0,-1,0)),(10,(-1,1,0,1,0,0)),(1,(0,-1,-1,0,0,0)),(1,(0,-1,-1,0,0,1)),(1,(0,-1,-1,0,1,0)),(1,(0,-1,-1,0,1,1)),(-1,(0,-1,0,-1,0,0)),(387,(0,-1,0,0,0,0))]
def typedRow3 : LPoly := [(461,(0,-1,0,0,1,0)),(1,(0,-1,1,0,0,-1)),(1,(0,-1,1,0,0,0)),(1,(0,-1,1,0,1,-1)),(1,(0,-1,1,0,1,0)),(-1,(0,0,-1,-1,0,0)),(387,(0,0,-1,0,0,0)),(461,(0,0,-1,0,0,1)),(10,(0,0,0,-1,0,0)),(13,(0,0,0,0,-1,0)),(13,(0,0,0,0,0,-1)),(28624,(0,0,0,0,0,0)),(13,(0,0,0,0,0,1)),(13,(0,0,0,0,1,0)),(10,(0,0,0,1,0,0)),(461,(0,0,1,0,0,-1)),(387,(0,0,1,0,0,0)),(-1,(0,0,1,1,0,0)),(1,(0,1,-1,0,-1,0)),(1,(0,1,-1,0,-1,1))]
def typedRow4 : LPoly := [(1,(0,1,-1,0,0,0)),(1,(0,1,-1,0,0,1)),(461,(0,1,0,0,-1,0)),(387,(0,1,0,0,0,0)),(-1,(0,1,0,1,0,0)),(1,(0,1,1,0,-1,-1)),(1,(0,1,1,0,-1,0)),(1,(0,1,1,0,0,-1)),(1,(0,1,1,0,0,0)),(10,(1,-1,0,-1,0,0)),(1,(1,-1,0,0,1,0)),(10,(1,0,-1,-1,0,0)),(1,(1,0,-1,0,0,1)),(-1,(1,0,0,-1,-1,0)),(-1,(1,0,0,-1,0,-1)),(286,(1,0,0,-1,0,0)),(386,(1,0,0,0,0,0)),(11,(1,0,1,-1,0,-1)),(1,(1,0,1,0,0,-1)),(12,(1,0,1,0,0,0))]
def typedRow5 : LPoly := [(11,(1,1,0,-1,-1,0)),(1,(1,1,0,0,-1,0)),(12,(1,1,0,0,0,0))]
def SixGap37Row6 : LPoly := ((typedRow2++typedRow3)++(typedRow4++typedRow5))
def typedRow6 : Residual := [(922,(0,0,1,0,0,-1)),(2,(0,1,-1,0,-1,1)),(922,(0,1,0,0,-1,0)),(2,(0,1,1,0,-1,-1)),(556,(1,0,0,-1,0,0)),(22,(1,0,1,-1,0,-1)),(22,(1,1,0,-1,-1,0)),(2,(0,-1,-1,0,1,0)),(774,(0,0,-1,0,0,0)),(22,(0,0,0,0,0,-1)),(2,(0,1,-1,0,-1,0)),(20,(1,0,-1,-1,0,0)),(2,(0,-1,1,0,0,0)),(2,(0,-1,-1,0,0,1)),(774,(0,-1,0,0,0,0)),(2,(0,-1,1,0,0,-1)),(22,(0,0,0,0,-1,0)),(20,(1,-1,0,-1,0,0)),(2,(0,-1,-1,0,0,0)),(2,(-1,-1,0,0,1,0))]
def typedRow7 : Residual := [(2,(-1,0,-1,0,0,1)),(772,(-1,0,0,0,0,0)),(2,(-1,0,1,0,0,-1)),(2,(-1,1,0,0,-1,0)),(20,(0,0,0,-1,0,0)),(20,(-1,0,-1,0,0,0)),(20,(-1,-1,0,0,0,0))]
def SixGap37CertRow6 : CertRow := ([(2,(1,0,0,-1,0,0),(0,0,0,0,0,-1)),(2,(1,0,0,-1,0,0),(0,0,0,0,-1,0)),(2,(1,0,0,-1,0,0),(-1,0,-1,0,0,0)),(2,(1,0,0,-1,0,0),(-1,-1,0,0,0,0))],(typedRow6++typedRow7))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixGap37CompRow6 :
    normGapLP SixGap37Row6 = normGapLP (compLP SixGap37CertRow6.1 SixGap37CertRow6.2) := by decide +kernel

def typedRow8 : LPoly := [(1,(-1,-1,-1,0,0,0)),(1,(-1,-1,-1,1,1,1)),(52,(-1,-1,0,0,0,0)),(9,(-1,-1,0,0,1,0)),(45,(-1,-1,0,1,1,0)),(1,(-1,-1,1,1,1,0)),(52,(-1,0,-1,0,0,0)),(9,(-1,0,-1,0,0,1)),(45,(-1,0,-1,1,0,1)),(1,(-1,0,0,0,-1,0)),(1,(-1,0,0,0,0,-1)),(703,(-1,0,0,0,0,0)),(495,(-1,0,0,1,0,0)),(-8,(-1,0,0,1,0,1)),(-8,(-1,0,0,1,1,0)),(9,(-1,0,1,0,0,-1)),(37,(-1,0,1,1,0,0)),(1,(-1,1,-1,1,0,1)),(9,(-1,1,0,0,-1,0)),(37,(-1,1,0,1,0,0))]
def typedRow9 : LPoly := [(1,(-1,1,1,1,0,0)),(1,(0,-1,-1,-1,0,0)),(8,(0,-1,-1,0,0,0)),(8,(0,-1,-1,0,0,1)),(8,(0,-1,-1,0,1,0)),(10,(0,-1,-1,0,1,1)),(-7,(0,-1,0,-1,0,0)),(709,(0,-1,0,0,0,0)),(896,(0,-1,0,0,1,0)),(1,(0,-1,0,1,1,0)),(8,(0,-1,1,0,0,-1)),(8,(0,-1,1,0,0,0)),(10,(0,-1,1,0,1,-1)),(8,(0,-1,1,0,1,0)),(-7,(0,0,-1,-1,0,0)),(709,(0,0,-1,0,0,0)),(896,(0,0,-1,0,0,1)),(1,(0,0,-1,1,0,1)),(1,(0,0,0,-1,-1,0)),(1,(0,0,0,-1,0,-1))]
def typedRow10 : LPoly := [(37,(0,0,0,-1,0,0)),(61,(0,0,0,0,-1,0)),(61,(0,0,0,0,0,-1)),(27126,(0,0,0,0,0,0)),(61,(0,0,0,0,0,1)),(61,(0,0,0,0,1,0)),(37,(0,0,0,1,0,0)),(1,(0,0,0,1,0,1)),(1,(0,0,0,1,1,0)),(1,(0,0,1,-1,0,-1)),(896,(0,0,1,0,0,-1)),(709,(0,0,1,0,0,0)),(-7,(0,0,1,1,0,0)),(8,(0,1,-1,0,-1,0)),(10,(0,1,-1,0,-1,1)),(8,(0,1,-1,0,0,0)),(8,(0,1,-1,0,0,1)),(1,(0,1,0,-1,-1,0)),(896,(0,1,0,0,-1,0)),(709,(0,1,0,0,0,0))]
def typedRow11 : LPoly := [(-7,(0,1,0,1,0,0)),(10,(0,1,1,0,-1,-1)),(8,(0,1,1,0,-1,0)),(8,(0,1,1,0,0,-1)),(8,(0,1,1,0,0,0)),(1,(0,1,1,1,0,0)),(1,(1,-1,-1,-1,0,0)),(37,(1,-1,0,-1,0,0)),(9,(1,-1,0,0,1,0)),(1,(1,-1,1,-1,0,-1)),(37,(1,0,-1,-1,0,0)),(9,(1,0,-1,0,0,1)),(-8,(1,0,0,-1,-1,0)),(-8,(1,0,0,-1,0,-1)),(495,(1,0,0,-1,0,0)),(703,(1,0,0,0,0,0)),(1,(1,0,0,0,0,1)),(1,(1,0,0,0,1,0)),(45,(1,0,1,-1,0,-1)),(9,(1,0,1,0,0,-1))]
def typedRow12 : LPoly := [(52,(1,0,1,0,0,0)),(1,(1,1,-1,-1,-1,0)),(45,(1,1,0,-1,-1,0)),(9,(1,1,0,0,-1,0)),(52,(1,1,0,0,0,0)),(1,(1,1,1,-1,-1,-1)),(1,(1,1,1,0,0,0))]
def SixGap37Row7 : LPoly := ((typedRow8++typedRow9)++(typedRow10++(typedRow11++typedRow12)))
def typedRow13 : Residual := [(1792,(0,0,1,0,0,-1)),(20,(0,1,-1,0,-1,1)),(1792,(0,1,0,0,-1,0)),(20,(0,1,1,0,-1,-1)),(870,(1,0,0,-1,0,0)),(90,(1,0,1,-1,0,-1)),(90,(1,1,0,-1,-1,0)),(2,(1,1,1,-1,-1,-1)),(16,(0,-1,-1,0,1,0)),(1418,(0,0,-1,0,0,0)),(90,(0,0,0,0,0,-1)),(16,(0,1,-1,0,-1,0)),(74,(1,0,-1,-1,0,0)),(2,(1,1,-1,-1,-1,0)),(16,(0,-1,1,0,0,0)),(16,(0,-1,-1,0,0,1)),(1418,(0,-1,0,0,0,0)),(16,(0,-1,1,0,0,-1)),(90,(0,0,0,0,-1,0)),(74,(1,-1,0,-1,0,0))]
def typedRow14 : Residual := [(2,(1,-1,1,-1,0,-1)),(16,(0,-1,-1,0,0,0)),(2,(1,-1,-1,-1,0,0)),(18,(-1,-1,0,0,1,0)),(18,(-1,0,-1,0,0,1)),(1406,(-1,0,0,0,0,0)),(18,(-1,0,1,0,0,-1)),(18,(-1,1,0,0,-1,0)),(74,(0,0,0,-1,0,0)),(2,(0,0,1,-1,0,-1)),(2,(0,1,0,-1,-1,0)),(76,(-1,0,-1,0,0,0)),(2,(-1,0,0,0,0,-1)),(2,(0,0,0,-1,0,-1)),(76,(-1,-1,0,0,0,0)),(2,(-1,0,0,0,-1,0)),(2,(0,0,0,-1,-1,0)),(2,(-1,-1,-1,0,0,0)),(2,(0,-1,-1,-1,0,0))]
def SixGap37CertRow7 : CertRow := ([(16,(1,0,0,-1,0,0),(0,0,0,0,0,-1)),(16,(1,0,0,-1,0,0),(0,0,0,0,-1,0)),(14,(1,0,0,-1,0,0),(-1,0,-1,0,0,0)),(14,(1,0,0,-1,0,0),(-1,-1,0,0,0,0))],(typedRow13++typedRow14))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixGap37CompRow7 :
    normGapLP SixGap37Row7 = normGapLP (compLP SixGap37CertRow7.1 SixGap37CertRow7.2) := by decide +kernel

def typedRow15 : LPoly := [(7,(-1,-1,-1,0,0,0)),(1,(-1,-1,-1,0,0,1)),(1,(-1,-1,-1,0,1,0)),(7,(-1,-1,-1,1,1,1)),(100,(-1,-1,0,0,0,0)),(27,(-1,-1,0,0,1,0)),(84,(-1,-1,0,1,1,0)),(-1,(-1,-1,0,1,1,1)),(1,(-1,-1,1,0,0,-1)),(6,(-1,-1,1,1,1,0)),(100,(-1,0,-1,0,0,0)),(27,(-1,0,-1,0,0,1)),(84,(-1,0,-1,1,0,1)),(-1,(-1,0,-1,1,1,1)),(8,(-1,0,0,0,-1,0)),(8,(-1,0,0,0,0,-1)),(681,(-1,0,0,0,0,0)),(462,(-1,0,0,1,0,0)),(-21,(-1,0,0,1,0,1)),(-21,(-1,0,0,1,1,0))]
def typedRow16 : LPoly := [(27,(-1,0,1,0,0,-1)),(62,(-1,0,1,1,0,0)),(-1,(-1,0,1,1,1,0)),(1,(-1,1,-1,0,-1,0)),(6,(-1,1,-1,1,0,1)),(27,(-1,1,0,0,-1,0)),(62,(-1,1,0,1,0,0)),(-1,(-1,1,0,1,0,1)),(5,(-1,1,1,1,0,0)),(5,(0,-1,-1,-1,0,0)),(22,(0,-1,-1,0,0,0)),(21,(0,-1,-1,0,0,1)),(21,(0,-1,-1,0,1,0)),(33,(0,-1,-1,0,1,1)),(-1,(0,-1,0,-1,0,-1)),(-16,(0,-1,0,-1,0,0)),(1,(0,-1,0,0,0,-1)),(692,(0,-1,0,0,0,0)),(1,(0,-1,0,0,0,1)),(1,(0,-1,0,0,1,-1))]
def typedRow17 : LPoly := [(928,(0,-1,0,0,1,0)),(1,(0,-1,0,0,1,1)),(6,(0,-1,0,1,1,0)),(-1,(0,-1,1,-1,0,-1)),(21,(0,-1,1,0,0,-1)),(22,(0,-1,1,0,0,0)),(33,(0,-1,1,0,1,-1)),(21,(0,-1,1,0,1,0)),(-1,(0,-1,1,1,1,0)),(-1,(0,0,-1,-1,-1,0)),(-16,(0,0,-1,-1,0,0)),(1,(0,0,-1,0,-1,0)),(1,(0,0,-1,0,-1,1)),(692,(0,0,-1,0,0,0)),(928,(0,0,-1,0,0,1)),(1,(0,0,-1,0,1,0)),(1,(0,0,-1,0,1,1)),(6,(0,0,-1,1,0,1)),(6,(0,0,0,-1,-1,0)),(6,(0,0,0,-1,0,-1))]
def typedRow18 : LPoly := [(62,(0,0,0,-1,0,0)),(127,(0,0,0,0,-1,0)),(127,(0,0,0,0,0,-1)),(14866,(0,0,0,0,0,0)),(127,(0,0,0,0,0,1)),(127,(0,0,0,0,1,0)),(62,(0,0,0,1,0,0)),(6,(0,0,0,1,0,1)),(6,(0,0,0,1,1,0)),(6,(0,0,1,-1,0,-1)),(1,(0,0,1,0,-1,-1)),(1,(0,0,1,0,-1,0)),(928,(0,0,1,0,0,-1)),(692,(0,0,1,0,0,0)),(1,(0,0,1,0,1,-1)),(1,(0,0,1,0,1,0)),(-16,(0,0,1,1,0,0)),(-1,(0,0,1,1,1,0)),(-1,(0,1,-1,-1,-1,0)),(21,(0,1,-1,0,-1,0))]
def typedRow19 : LPoly := [(33,(0,1,-1,0,-1,1)),(22,(0,1,-1,0,0,0)),(21,(0,1,-1,0,0,1)),(-1,(0,1,-1,1,0,1)),(6,(0,1,0,-1,-1,0)),(1,(0,1,0,0,-1,-1)),(928,(0,1,0,0,-1,0)),(1,(0,1,0,0,-1,1)),(1,(0,1,0,0,0,-1)),(692,(0,1,0,0,0,0)),(1,(0,1,0,0,0,1)),(-16,(0,1,0,1,0,0)),(-1,(0,1,0,1,0,1)),(33,(0,1,1,0,-1,-1)),(21,(0,1,1,0,-1,0)),(21,(0,1,1,0,0,-1)),(22,(0,1,1,0,0,0)),(5,(0,1,1,1,0,0)),(5,(1,-1,-1,-1,0,0)),(-1,(1,-1,0,-1,0,-1))]
def typedRow20 : LPoly := [(62,(1,-1,0,-1,0,0)),(27,(1,-1,0,0,1,0)),(6,(1,-1,1,-1,0,-1)),(1,(1,-1,1,0,1,0)),(-1,(1,0,-1,-1,-1,0)),(62,(1,0,-1,-1,0,0)),(27,(1,0,-1,0,0,1)),(-21,(1,0,0,-1,-1,0)),(-21,(1,0,0,-1,0,-1)),(462,(1,0,0,-1,0,0)),(681,(1,0,0,0,0,0)),(8,(1,0,0,0,0,1)),(8,(1,0,0,0,1,0)),(-1,(1,0,1,-1,-1,-1)),(84,(1,0,1,-1,0,-1)),(27,(1,0,1,0,0,-1)),(100,(1,0,1,0,0,0)),(6,(1,1,-1,-1,-1,0)),(1,(1,1,-1,0,0,1)),(-1,(1,1,0,-1,-1,-1))]
def typedRow21 : LPoly := [(84,(1,1,0,-1,-1,0)),(27,(1,1,0,0,-1,0)),(100,(1,1,0,0,0,0)),(7,(1,1,1,-1,-1,-1)),(1,(1,1,1,0,-1,0)),(1,(1,1,1,0,0,-1)),(7,(1,1,1,0,0,0))]
def SixGap37Row8 : LPoly := ((typedRow15++(typedRow16++typedRow17))++((typedRow18++typedRow19)++(typedRow20++typedRow21)))
def typedRow22 : Residual := [(1856,(0,0,1,0,0,-1)),(66,(0,1,-1,0,-1,1)),(1856,(0,1,0,0,-1,0)),(66,(0,1,1,0,-1,-1)),(628,(1,0,0,-1,0,0)),(152,(1,0,1,-1,0,-1)),(152,(1,1,0,-1,-1,0)),(14,(1,1,1,-1,-1,-1)),(42,(0,-1,-1,0,1,0)),(2,(0,-1,0,0,1,-1)),(1384,(0,0,-1,0,0,0)),(170,(0,0,0,0,0,-1)),(38,(0,1,-1,0,-1,0)),(2,(0,1,0,0,-1,-1)),(124,(1,0,-1,-1,0,0)),(12,(1,1,-1,-1,-1,0)),(2,(0,-1,0,0,0,1)),(44,(0,-1,1,0,0,0)),(2,(0,0,1,0,-1,0)),(42,(0,-1,-1,0,0,1))]
def typedRow23 : Residual := [(1384,(0,-1,0,0,0,0)),(38,(0,-1,1,0,0,-1)),(2,(0,0,-1,0,-1,1)),(170,(0,0,0,0,-1,0)),(2,(0,0,1,0,-1,-1)),(124,(1,-1,0,-1,0,0)),(12,(1,-1,1,-1,0,-1)),(36,(0,-1,-1,0,0,0)),(2,(0,-1,0,0,0,-1)),(2,(0,0,-1,0,-1,0)),(10,(1,-1,-1,-1,0,0)),(54,(-1,-1,0,0,1,0)),(54,(-1,0,-1,0,0,1)),(1362,(-1,0,0,0,0,0)),(54,(-1,0,1,0,0,-1)),(54,(-1,1,0,0,-1,0)),(124,(0,0,0,-1,0,0)),(12,(0,0,1,-1,0,-1)),(12,(0,1,0,-1,-1,0)),(2,(-1,-1,-1,0,1,0))]
def typedRow24 : Residual := [(132,(-1,0,-1,0,0,0)),(16,(-1,0,0,0,0,-1)),(2,(-1,1,-1,0,-1,0)),(12,(0,0,0,-1,0,-1)),(2,(-1,-1,-1,0,0,1)),(132,(-1,-1,0,0,0,0)),(2,(-1,-1,1,0,0,-1)),(16,(-1,0,0,0,-1,0)),(12,(0,0,0,-1,-1,0)),(6,(-1,-1,-1,0,0,0)),(10,(0,-1,-1,-1,0,0))]
def SixGap37CertRow8 : CertRow := ([(42,(1,0,0,-1,0,0),(0,0,0,0,0,-1)),(2,(1,0,1,-1,0,-1),(0,1,-1,0,-1,0)),(42,(1,0,0,-1,0,0),(0,0,0,0,-1,0)),(2,(1,1,0,-1,-1,0),(0,-1,1,0,0,-1)),(2,(1,0,1,-1,0,-1),(0,-1,-1,0,0,0)),(2,(1,1,0,-1,-1,0),(0,-1,-1,0,0,0)),(32,(1,0,0,-1,0,0),(-1,0,-1,0,0,0)),(2,(1,1,0,-1,-1,0),(-1,0,-1,0,0,0)),(32,(1,0,0,-1,0,0),(-1,-1,0,0,0,0)),(2,(1,0,1,-1,0,-1),(-1,-1,0,0,0,0)),(2,(1,0,1,-1,0,-1),(-1,-1,-1,0,0,0)),(2,(1,1,0,-1,-1,0),(-1,-1,-1,0,0,0))],(typedRow22++(typedRow23++typedRow24)))
def typedRow25 : LPoly := [(7,(-1,-1,-1,0,0,0)),(1,(-1,-1,-1,0,0,1)),(1,(-1,-1,-1,0,1,0)),(7,(-1,-1,-1,1,1,1)),(100,(-1,-1,0,0,0,0)),(27,(-1,-1,0,0,1,0)),(84,(-1,-1,0,1,1,0)),(-1,(-1,-1,0,1,1,1)),(1,(-1,-1,1,0,0,-1)),(6,(-1,-1,1,1,1,0)),(100,(-1,0,-1,0,0,0)),(27,(-1,0,-1,0,0,1)),(84,(-1,0,-1,1,0,1)),(-1,(-1,0,-1,1,1,1)),(8,(-1,0,0,0,-1,0)),(8,(-1,0,0,0,0,-1)),(681,(-1,0,0,0,0,0)),(462,(-1,0,0,1,0,0)),(-21,(-1,0,0,1,0,1)),(-21,(-1,0,0,1,1,0))]
def typedRow26 : LPoly := [(27,(-1,0,1,0,0,-1)),(62,(-1,0,1,1,0,0)),(-1,(-1,0,1,1,1,0)),(1,(-1,1,-1,0,-1,0)),(6,(-1,1,-1,1,0,1)),(27,(-1,1,0,0,-1,0)),(62,(-1,1,0,1,0,0)),(-1,(-1,1,0,1,0,1)),(5,(-1,1,1,1,0,0)),(5,(0,-1,-1,-1,0,0)),(22,(0,-1,-1,0,0,0))]
def SixPartition37R8PLLRaw : LPoly := (typedRow25++typedRow26)
def typedRow27 : LPoly := [(22,(0,1,1,0,0,0)),(5,(0,1,1,1,0,0)),(5,(1,-1,-1,-1,0,0)),(-1,(1,-1,0,-1,0,-1)),(62,(1,-1,0,-1,0,0)),(27,(1,-1,0,0,1,0)),(6,(1,-1,1,-1,0,-1)),(1,(1,-1,1,0,1,0)),(-1,(1,0,-1,-1,-1,0)),(62,(1,0,-1,-1,0,0)),(27,(1,0,-1,0,0,1)),(-21,(1,0,0,-1,-1,0)),(-21,(1,0,0,-1,0,-1)),(462,(1,0,0,-1,0,0)),(681,(1,0,0,0,0,0)),(8,(1,0,0,0,0,1)),(8,(1,0,0,0,1,0)),(-1,(1,0,1,-1,-1,-1)),(84,(1,0,1,-1,0,-1)),(27,(1,0,1,0,0,-1))]
def typedRow28 : LPoly := [(100,(1,0,1,0,0,0)),(6,(1,1,-1,-1,-1,0)),(1,(1,1,-1,0,0,1)),(-1,(1,1,0,-1,-1,-1)),(84,(1,1,0,-1,-1,0)),(27,(1,1,0,0,-1,0)),(100,(1,1,0,0,0,0)),(7,(1,1,1,-1,-1,-1)),(1,(1,1,1,0,-1,0)),(1,(1,1,1,0,0,-1)),(7,(1,1,1,0,0,0))]
def SixPartition37R8PLLVal : LPoly := (typedRow27++typedRow28)

def typedRow29 : LPoly := [(21,(0,-1,-1,0,0,1)),(21,(0,-1,-1,0,1,0)),(33,(0,-1,-1,0,1,1)),(-1,(0,-1,0,-1,0,-1)),(-16,(0,-1,0,-1,0,0)),(1,(0,-1,0,0,0,-1)),(692,(0,-1,0,0,0,0)),(1,(0,-1,0,0,0,1)),(1,(0,-1,0,0,1,-1)),(928,(0,-1,0,0,1,0)),(1,(0,-1,0,0,1,1)),(6,(0,-1,0,1,1,0)),(-1,(0,-1,1,-1,0,-1)),(21,(0,-1,1,0,0,-1)),(22,(0,-1,1,0,0,0)),(33,(0,-1,1,0,1,-1)),(21,(0,-1,1,0,1,0)),(-1,(0,-1,1,1,1,0)),(-1,(0,0,-1,-1,-1,0)),(-16,(0,0,-1,-1,0,0))]
def typedRow30 : LPoly := [(1,(0,0,-1,0,-1,0)),(1,(0,0,-1,0,-1,1)),(692,(0,0,-1,0,0,0)),(928,(0,0,-1,0,0,1)),(1,(0,0,-1,0,1,0)),(1,(0,0,-1,0,1,1)),(6,(0,0,-1,1,0,1)),(6,(0,0,0,-1,-1,0)),(6,(0,0,0,-1,0,-1)),(62,(0,0,0,-1,0,0)),(127,(0,0,0,0,-1,0)),(127,(0,0,0,0,0,-1))]
def SixPartition37R8PLRRaw : LPoly := (typedRow29++typedRow30)
def typedRow31 : LPoly := [(127,(0,0,0,0,0,1)),(127,(0,0,0,0,1,0)),(62,(0,0,0,1,0,0)),(6,(0,0,0,1,0,1)),(6,(0,0,0,1,1,0)),(6,(0,0,1,-1,0,-1)),(1,(0,0,1,0,-1,-1)),(1,(0,0,1,0,-1,0)),(928,(0,0,1,0,0,-1)),(692,(0,0,1,0,0,0)),(1,(0,0,1,0,1,-1)),(1,(0,0,1,0,1,0)),(-16,(0,0,1,1,0,0)),(-1,(0,0,1,1,1,0)),(-1,(0,1,-1,-1,-1,0)),(21,(0,1,-1,0,-1,0)),(33,(0,1,-1,0,-1,1)),(22,(0,1,-1,0,0,0)),(21,(0,1,-1,0,0,1)),(-1,(0,1,-1,1,0,1))]
def typedRow32 : LPoly := [(6,(0,1,0,-1,-1,0)),(1,(0,1,0,0,-1,-1)),(928,(0,1,0,0,-1,0)),(1,(0,1,0,0,-1,1)),(1,(0,1,0,0,0,-1)),(692,(0,1,0,0,0,0)),(1,(0,1,0,0,0,1)),(-16,(0,1,0,1,0,0)),(-1,(0,1,0,1,0,1)),(33,(0,1,1,0,-1,-1)),(21,(0,1,1,0,-1,0)),(21,(0,1,1,0,0,-1))]
def SixPartition37R8PLRVal : LPoly := (typedRow31++typedRow32)

def SixPartition37R8PLRaw : LPoly := SixPartition37R8PLLRaw++SixPartition37R8PLRRaw
def typedRow33 : LPoly := [(127,(0,0,0,0,0,1)),(127,(0,0,0,0,1,0)),(62,(0,0,0,1,0,0)),(6,(0,0,0,1,0,1)),(6,(0,0,0,1,1,0)),(6,(0,0,1,-1,0,-1)),(1,(0,0,1,0,-1,-1)),(1,(0,0,1,0,-1,0)),(928,(0,0,1,0,0,-1)),(692,(0,0,1,0,0,0)),(1,(0,0,1,0,1,-1)),(1,(0,0,1,0,1,0)),(-16,(0,0,1,1,0,0)),(-1,(0,0,1,1,1,0)),(-1,(0,1,-1,-1,-1,0)),(21,(0,1,-1,0,-1,0)),(33,(0,1,-1,0,-1,1)),(22,(0,1,-1,0,0,0)),(21,(0,1,-1,0,0,1)),(-1,(0,1,-1,1,0,1))]
def typedRow34 : LPoly := [(6,(0,1,0,-1,-1,0)),(1,(0,1,0,0,-1,-1)),(928,(0,1,0,0,-1,0)),(1,(0,1,0,0,-1,1)),(1,(0,1,0,0,0,-1)),(692,(0,1,0,0,0,0)),(1,(0,1,0,0,0,1)),(-16,(0,1,0,1,0,0)),(-1,(0,1,0,1,0,1)),(33,(0,1,1,0,-1,-1)),(21,(0,1,1,0,-1,0)),(21,(0,1,1,0,0,-1)),(22,(0,1,1,0,0,0)),(5,(0,1,1,1,0,0)),(5,(1,-1,-1,-1,0,0)),(-1,(1,-1,0,-1,0,-1)),(62,(1,-1,0,-1,0,0)),(27,(1,-1,0,0,1,0)),(6,(1,-1,1,-1,0,-1)),(1,(1,-1,1,0,1,0))]
def typedRow35 : LPoly := [(-1,(1,0,-1,-1,-1,0)),(62,(1,0,-1,-1,0,0)),(27,(1,0,-1,0,0,1)),(-21,(1,0,0,-1,-1,0)),(-21,(1,0,0,-1,0,-1)),(462,(1,0,0,-1,0,0)),(681,(1,0,0,0,0,0)),(8,(1,0,0,0,0,1)),(8,(1,0,0,0,1,0)),(-1,(1,0,1,-1,-1,-1)),(84,(1,0,1,-1,0,-1)),(27,(1,0,1,0,0,-1)),(100,(1,0,1,0,0,0)),(6,(1,1,-1,-1,-1,0)),(1,(1,1,-1,0,0,1)),(-1,(1,1,0,-1,-1,-1)),(84,(1,1,0,-1,-1,0)),(27,(1,1,0,0,-1,0)),(100,(1,1,0,0,0,0)),(7,(1,1,1,-1,-1,-1))]
def typedRow36 : LPoly := [(1,(1,1,1,0,-1,0)),(1,(1,1,1,0,0,-1)),(7,(1,1,1,0,0,0))]
def SixPartition37R8PLVal : LPoly := ((typedRow33++typedRow34)++(typedRow35++typedRow36))

def typedRow37 : LPoly := [(14866,(0,0,0,0,0,0)),(127,(0,0,0,0,0,1)),(127,(0,0,0,0,1,0)),(62,(0,0,0,1,0,0)),(6,(0,0,0,1,0,1)),(6,(0,0,0,1,1,0)),(6,(0,0,1,-1,0,-1)),(1,(0,0,1,0,-1,-1)),(1,(0,0,1,0,-1,0)),(928,(0,0,1,0,0,-1)),(692,(0,0,1,0,0,0)),(1,(0,0,1,0,1,-1)),(1,(0,0,1,0,1,0)),(-16,(0,0,1,1,0,0)),(-1,(0,0,1,1,1,0)),(-1,(0,1,-1,-1,-1,0)),(21,(0,1,-1,0,-1,0)),(33,(0,1,-1,0,-1,1)),(22,(0,1,-1,0,0,0)),(21,(0,1,-1,0,0,1))]
def typedRow38 : LPoly := [(-1,(0,1,-1,1,0,1)),(6,(0,1,0,-1,-1,0)),(1,(0,1,0,0,-1,-1)),(928,(0,1,0,0,-1,0)),(1,(0,1,0,0,-1,1)),(1,(0,1,0,0,0,-1)),(692,(0,1,0,0,0,0)),(1,(0,1,0,0,0,1)),(-16,(0,1,0,1,0,0)),(-1,(0,1,0,1,0,1)),(33,(0,1,1,0,-1,-1)),(21,(0,1,1,0,-1,0))]
def SixPartition37R8PRLRaw : LPoly := (typedRow37++typedRow38)
def typedRow39 : LPoly := [(127,(0,0,0,0,0,1)),(127,(0,0,0,0,1,0)),(62,(0,0,0,1,0,0)),(6,(0,0,0,1,0,1)),(6,(0,0,0,1,1,0)),(6,(0,0,1,-1,0,-1)),(1,(0,0,1,0,-1,-1)),(1,(0,0,1,0,-1,0)),(928,(0,0,1,0,0,-1)),(692,(0,0,1,0,0,0)),(1,(0,0,1,0,1,-1)),(1,(0,0,1,0,1,0)),(-16,(0,0,1,1,0,0)),(-1,(0,0,1,1,1,0)),(-1,(0,1,-1,-1,-1,0)),(21,(0,1,-1,0,-1,0)),(33,(0,1,-1,0,-1,1)),(22,(0,1,-1,0,0,0)),(21,(0,1,-1,0,0,1)),(-1,(0,1,-1,1,0,1))]
def typedRow40 : LPoly := [(6,(0,1,0,-1,-1,0)),(1,(0,1,0,0,-1,-1)),(928,(0,1,0,0,-1,0)),(1,(0,1,0,0,-1,1)),(1,(0,1,0,0,0,-1)),(692,(0,1,0,0,0,0)),(1,(0,1,0,0,0,1)),(-16,(0,1,0,1,0,0)),(-1,(0,1,0,1,0,1)),(33,(0,1,1,0,-1,-1)),(21,(0,1,1,0,-1,0))]
def SixPartition37R8PRLVal : LPoly := (typedRow39++typedRow40)

def typedRow41 : LPoly := [(21,(0,1,1,0,0,-1)),(22,(0,1,1,0,0,0)),(5,(0,1,1,1,0,0)),(5,(1,-1,-1,-1,0,0)),(-1,(1,-1,0,-1,0,-1)),(62,(1,-1,0,-1,0,0)),(27,(1,-1,0,0,1,0)),(6,(1,-1,1,-1,0,-1)),(1,(1,-1,1,0,1,0)),(-1,(1,0,-1,-1,-1,0)),(62,(1,0,-1,-1,0,0)),(27,(1,0,-1,0,0,1)),(-21,(1,0,0,-1,-1,0)),(-21,(1,0,0,-1,0,-1)),(462,(1,0,0,-1,0,0)),(681,(1,0,0,0,0,0)),(8,(1,0,0,0,0,1)),(8,(1,0,0,0,1,0)),(-1,(1,0,1,-1,-1,-1)),(84,(1,0,1,-1,0,-1))]
def typedRow42 : LPoly := [(27,(1,0,1,0,0,-1)),(100,(1,0,1,0,0,0)),(6,(1,1,-1,-1,-1,0)),(1,(1,1,-1,0,0,1)),(-1,(1,1,0,-1,-1,-1)),(84,(1,1,0,-1,-1,0)),(27,(1,1,0,0,-1,0)),(100,(1,1,0,0,0,0)),(7,(1,1,1,-1,-1,-1)),(1,(1,1,1,0,-1,0)),(1,(1,1,1,0,0,-1)),(7,(1,1,1,0,0,0))]
def SixPartition37R8PRRRaw : LPoly := (typedRow41++typedRow42)
def typedRow43 : LPoly := [(21,(0,1,1,0,0,-1)),(22,(0,1,1,0,0,0)),(5,(0,1,1,1,0,0)),(5,(1,-1,-1,-1,0,0)),(-1,(1,-1,0,-1,0,-1)),(62,(1,-1,0,-1,0,0)),(27,(1,-1,0,0,1,0)),(6,(1,-1,1,-1,0,-1)),(1,(1,-1,1,0,1,0)),(-1,(1,0,-1,-1,-1,0)),(62,(1,0,-1,-1,0,0)),(27,(1,0,-1,0,0,1)),(-21,(1,0,0,-1,-1,0)),(-21,(1,0,0,-1,0,-1)),(462,(1,0,0,-1,0,0)),(681,(1,0,0,0,0,0)),(8,(1,0,0,0,0,1)),(8,(1,0,0,0,1,0)),(-1,(1,0,1,-1,-1,-1)),(84,(1,0,1,-1,0,-1))]
def typedRow44 : LPoly := [(27,(1,0,1,0,0,-1)),(100,(1,0,1,0,0,0)),(6,(1,1,-1,-1,-1,0)),(1,(1,1,-1,0,0,1)),(-1,(1,1,0,-1,-1,-1)),(84,(1,1,0,-1,-1,0)),(27,(1,1,0,0,-1,0)),(100,(1,1,0,0,0,0)),(7,(1,1,1,-1,-1,-1)),(1,(1,1,1,0,-1,0)),(1,(1,1,1,0,0,-1)),(7,(1,1,1,0,0,0))]
def SixPartition37R8PRRVal : LPoly := (typedRow43++typedRow44)

def SixPartition37R8PRRaw : LPoly := SixPartition37R8PRLRaw++SixPartition37R8PRRRaw
def typedRow45 : LPoly := [(127,(0,0,0,0,0,1)),(127,(0,0,0,0,1,0)),(62,(0,0,0,1,0,0)),(6,(0,0,0,1,0,1)),(6,(0,0,0,1,1,0)),(6,(0,0,1,-1,0,-1)),(1,(0,0,1,0,-1,-1)),(1,(0,0,1,0,-1,0)),(928,(0,0,1,0,0,-1)),(692,(0,0,1,0,0,0)),(1,(0,0,1,0,1,-1)),(1,(0,0,1,0,1,0)),(-16,(0,0,1,1,0,0)),(-1,(0,0,1,1,1,0)),(-1,(0,1,-1,-1,-1,0)),(21,(0,1,-1,0,-1,0)),(33,(0,1,-1,0,-1,1)),(22,(0,1,-1,0,0,0)),(21,(0,1,-1,0,0,1)),(-1,(0,1,-1,1,0,1))]
def typedRow46 : LPoly := [(6,(0,1,0,-1,-1,0)),(1,(0,1,0,0,-1,-1)),(928,(0,1,0,0,-1,0)),(1,(0,1,0,0,-1,1)),(1,(0,1,0,0,0,-1)),(692,(0,1,0,0,0,0)),(1,(0,1,0,0,0,1)),(-16,(0,1,0,1,0,0)),(-1,(0,1,0,1,0,1)),(33,(0,1,1,0,-1,-1)),(21,(0,1,1,0,-1,0)),(21,(0,1,1,0,0,-1)),(22,(0,1,1,0,0,0)),(5,(0,1,1,1,0,0)),(5,(1,-1,-1,-1,0,0)),(-1,(1,-1,0,-1,0,-1)),(62,(1,-1,0,-1,0,0)),(27,(1,-1,0,0,1,0)),(6,(1,-1,1,-1,0,-1)),(1,(1,-1,1,0,1,0))]
def typedRow47 : LPoly := [(-1,(1,0,-1,-1,-1,0)),(62,(1,0,-1,-1,0,0)),(27,(1,0,-1,0,0,1)),(-21,(1,0,0,-1,-1,0)),(-21,(1,0,0,-1,0,-1)),(462,(1,0,0,-1,0,0)),(681,(1,0,0,0,0,0)),(8,(1,0,0,0,0,1)),(8,(1,0,0,0,1,0)),(-1,(1,0,1,-1,-1,-1)),(84,(1,0,1,-1,0,-1)),(27,(1,0,1,0,0,-1)),(100,(1,0,1,0,0,0)),(6,(1,1,-1,-1,-1,0)),(1,(1,1,-1,0,0,1)),(-1,(1,1,0,-1,-1,-1)),(84,(1,1,0,-1,-1,0)),(27,(1,1,0,0,-1,0)),(100,(1,1,0,0,0,0)),(7,(1,1,1,-1,-1,-1))]
def typedRow48 : LPoly := [(1,(1,1,1,0,-1,0)),(1,(1,1,1,0,0,-1)),(7,(1,1,1,0,0,0))]
def SixPartition37R8PRVal : LPoly := ((typedRow45++typedRow46)++(typedRow47++typedRow48))

def SixPartition37R8PRaw : LPoly := SixPartition37R8PLRaw++SixPartition37R8PRRaw
def typedRow49 : LPoly := [(254,(0,0,0,0,0,1)),(254,(0,0,0,0,1,0)),(124,(0,0,0,1,0,0)),(12,(0,0,0,1,0,1)),(12,(0,0,0,1,1,0)),(12,(0,0,1,-1,0,-1)),(2,(0,0,1,0,-1,-1)),(2,(0,0,1,0,-1,0)),(1856,(0,0,1,0,0,-1)),(1384,(0,0,1,0,0,0)),(2,(0,0,1,0,1,-1)),(2,(0,0,1,0,1,0)),(-32,(0,0,1,1,0,0)),(-2,(0,0,1,1,1,0)),(-2,(0,1,-1,-1,-1,0)),(42,(0,1,-1,0,-1,0)),(66,(0,1,-1,0,-1,1)),(44,(0,1,-1,0,0,0)),(42,(0,1,-1,0,0,1)),(-2,(0,1,-1,1,0,1))]
def typedRow50 : LPoly := [(12,(0,1,0,-1,-1,0)),(2,(0,1,0,0,-1,-1)),(1856,(0,1,0,0,-1,0)),(2,(0,1,0,0,-1,1)),(2,(0,1,0,0,0,-1)),(1384,(0,1,0,0,0,0)),(2,(0,1,0,0,0,1)),(-32,(0,1,0,1,0,0)),(-2,(0,1,0,1,0,1)),(66,(0,1,1,0,-1,-1)),(42,(0,1,1,0,-1,0)),(42,(0,1,1,0,0,-1)),(44,(0,1,1,0,0,0)),(10,(0,1,1,1,0,0)),(10,(1,-1,-1,-1,0,0)),(-2,(1,-1,0,-1,0,-1)),(124,(1,-1,0,-1,0,0)),(54,(1,-1,0,0,1,0)),(12,(1,-1,1,-1,0,-1)),(2,(1,-1,1,0,1,0))]
def typedRow51 : LPoly := [(-2,(1,0,-1,-1,-1,0)),(124,(1,0,-1,-1,0,0)),(54,(1,0,-1,0,0,1)),(-42,(1,0,0,-1,-1,0)),(-42,(1,0,0,-1,0,-1)),(924,(1,0,0,-1,0,0)),(1362,(1,0,0,0,0,0)),(16,(1,0,0,0,0,1)),(16,(1,0,0,0,1,0)),(-2,(1,0,1,-1,-1,-1)),(168,(1,0,1,-1,0,-1)),(54,(1,0,1,0,0,-1)),(200,(1,0,1,0,0,0)),(12,(1,1,-1,-1,-1,0)),(2,(1,1,-1,0,0,1)),(-2,(1,1,0,-1,-1,-1)),(168,(1,1,0,-1,-1,0)),(54,(1,1,0,0,-1,0)),(200,(1,1,0,0,0,0)),(14,(1,1,1,-1,-1,-1))]
def typedRow52 : LPoly := [(2,(1,1,1,0,-1,0)),(2,(1,1,1,0,0,-1)),(14,(1,1,1,0,0,0))]
def SixPartition37R8PVal : LPoly := ((typedRow49++typedRow50)++(typedRow51++typedRow52))

def typedRow53 : LPoly := [(84,(1,0,0,-1,0,0)),(84,(0,0,0,0,0,-1)),(-42,(1,0,0,-1,0,-1)),(4,(1,0,1,-1,0,-1)),(4,(0,1,-1,0,-1,0)),(-2,(1,1,0,-1,-1,-1)),(84,(1,0,0,-1,0,0)),(84,(0,0,0,0,-1,0)),(-42,(1,0,0,-1,-1,0)),(4,(1,1,0,-1,-1,0)),(4,(0,-1,1,0,0,-1)),(-2,(1,0,1,-1,-1,-1)),(4,(1,0,1,-1,0,-1)),(4,(0,-1,-1,0,0,0)),(-2,(1,-1,0,-1,0,-1)),(4,(1,1,0,-1,-1,0)),(4,(0,-1,-1,0,0,0)),(-2,(1,0,-1,-1,-1,0)),(64,(1,0,0,-1,0,0)),(64,(-1,0,-1,0,0,0))]
def typedRow54 : LPoly := [(-32,(0,0,-1,-1,0,0))]
def SixPartition37R8QLLRaw : LPoly := (typedRow53++typedRow54)
def SixPartition37R8QLLVal : LPoly := [(84,(0,0,0,0,0,1)),(84,(0,0,0,0,1,0)),(-32,(0,0,1,1,0,0)),(4,(0,1,-1,0,-1,0)),(4,(0,1,-1,0,0,1)),(8,(0,1,1,0,0,0)),(-2,(1,-1,0,-1,0,-1)),(-2,(1,0,-1,-1,-1,0)),(-42,(1,0,0,-1,-1,0)),(-42,(1,0,0,-1,0,-1)),(232,(1,0,0,-1,0,0)),(-2,(1,0,1,-1,-1,-1)),(8,(1,0,1,-1,0,-1)),(64,(1,0,1,0,0,0)),(-2,(1,1,0,-1,-1,-1)),(8,(1,1,0,-1,-1,0))]

def typedRow55 : LPoly := [(4,(1,1,0,-1,-1,0)),(4,(-1,0,-1,0,0,0)),(-2,(0,1,-1,-1,-1,0)),(64,(1,0,0,-1,0,0)),(64,(-1,-1,0,0,0,0)),(-32,(0,-1,0,-1,0,0)),(4,(1,0,1,-1,0,-1)),(4,(-1,-1,0,0,0,0)),(-2,(0,-1,1,-1,0,-1)),(4,(1,0,1,-1,0,-1)),(4,(-1,-1,-1,0,0,0)),(-2,(0,-1,0,-1,0,-1)),(4,(1,1,0,-1,-1,0)),(4,(-1,-1,-1,0,0,0)),(-2,(0,0,-1,-1,-1,0)),(1856,(0,0,1,0,0,-1)),(66,(0,1,-1,0,-1,1)),(1856,(0,1,0,0,-1,0)),(66,(0,1,1,0,-1,-1)),(628,(1,0,0,-1,0,0))]
def typedRow56 : LPoly := [(152,(1,0,1,-1,0,-1)),(152,(1,1,0,-1,-1,0))]
def SixPartition37R8QLRRaw : LPoly := (typedRow55++typedRow56)
def SixPartition37R8QLRVal : LPoly := [(1856,(0,0,1,0,0,-1)),(-2,(0,0,1,1,1,0)),(-2,(0,1,-1,-1,-1,0)),(66,(0,1,-1,0,-1,1)),(-2,(0,1,-1,1,0,1)),(1856,(0,1,0,0,-1,0)),(-32,(0,1,0,1,0,0)),(-2,(0,1,0,1,0,1)),(66,(0,1,1,0,-1,-1)),(692,(1,0,0,-1,0,0)),(160,(1,0,1,-1,0,-1)),(4,(1,0,1,0,0,0)),(160,(1,1,0,-1,-1,0)),(68,(1,1,0,0,0,0)),(8,(1,1,1,0,0,0))]

def SixPartition37R8QLRaw : LPoly := SixPartition37R8QLLRaw++SixPartition37R8QLRRaw
def typedRow57 : LPoly := [(84,(0,0,0,0,0,1)),(84,(0,0,0,0,1,0)),(1856,(0,0,1,0,0,-1)),(-32,(0,0,1,1,0,0)),(-2,(0,0,1,1,1,0)),(-2,(0,1,-1,-1,-1,0)),(4,(0,1,-1,0,-1,0)),(66,(0,1,-1,0,-1,1)),(4,(0,1,-1,0,0,1)),(-2,(0,1,-1,1,0,1)),(1856,(0,1,0,0,-1,0)),(-32,(0,1,0,1,0,0)),(-2,(0,1,0,1,0,1)),(66,(0,1,1,0,-1,-1)),(8,(0,1,1,0,0,0)),(-2,(1,-1,0,-1,0,-1)),(-2,(1,0,-1,-1,-1,0)),(-42,(1,0,0,-1,-1,0)),(-42,(1,0,0,-1,0,-1)),(924,(1,0,0,-1,0,0))]
def typedRow58 : LPoly := [(-2,(1,0,1,-1,-1,-1)),(168,(1,0,1,-1,0,-1)),(68,(1,0,1,0,0,0)),(-2,(1,1,0,-1,-1,-1)),(168,(1,1,0,-1,-1,0)),(68,(1,1,0,0,0,0)),(8,(1,1,1,0,0,0))]
def SixPartition37R8QLVal : LPoly := (typedRow57++typedRow58)

def typedRow59 : LPoly := [(14,(1,1,1,-1,-1,-1)),(42,(0,-1,-1,0,1,0)),(2,(0,-1,0,0,1,-1)),(1384,(0,0,-1,0,0,0)),(170,(0,0,0,0,0,-1)),(38,(0,1,-1,0,-1,0)),(2,(0,1,0,0,-1,-1)),(124,(1,0,-1,-1,0,0)),(12,(1,1,-1,-1,-1,0)),(2,(0,-1,0,0,0,1)),(44,(0,-1,1,0,0,0)),(2,(0,0,1,0,-1,0)),(42,(0,-1,-1,0,0,1)),(1384,(0,-1,0,0,0,0)),(38,(0,-1,1,0,0,-1)),(2,(0,0,-1,0,-1,1)),(170,(0,0,0,0,-1,0)),(2,(0,0,1,0,-1,-1)),(124,(1,-1,0,-1,0,0)),(12,(1,-1,1,-1,0,-1))]
def typedRow60 : LPoly := [(36,(0,-1,-1,0,0,0)),(2,(0,-1,0,0,0,-1))]
def SixPartition37R8QRLRaw : LPoly := (typedRow59++typedRow60)
def typedRow61 : LPoly := [(170,(0,0,0,0,0,1)),(170,(0,0,0,0,1,0)),(2,(0,0,1,0,-1,-1)),(2,(0,0,1,0,-1,0)),(1384,(0,0,1,0,0,0)),(2,(0,0,1,0,1,-1)),(38,(0,1,-1,0,-1,0)),(44,(0,1,-1,0,0,0)),(38,(0,1,-1,0,0,1)),(2,(0,1,0,0,-1,-1)),(2,(0,1,0,0,-1,1)),(2,(0,1,0,0,0,-1)),(1384,(0,1,0,0,0,0)),(2,(0,1,0,0,0,1)),(42,(0,1,1,0,-1,0)),(42,(0,1,1,0,0,-1)),(36,(0,1,1,0,0,0)),(124,(1,-1,0,-1,0,0)),(12,(1,-1,1,-1,0,-1)),(124,(1,0,-1,-1,0,0))]
def typedRow62 : LPoly := [(12,(1,1,-1,-1,-1,0)),(14,(1,1,1,-1,-1,-1))]
def SixPartition37R8QRLVal : LPoly := (typedRow61++typedRow62)

def typedRow63 : LPoly := [(2,(0,0,-1,0,-1,0)),(10,(1,-1,-1,-1,0,0)),(54,(-1,-1,0,0,1,0)),(54,(-1,0,-1,0,0,1)),(1362,(-1,0,0,0,0,0)),(54,(-1,0,1,0,0,-1)),(54,(-1,1,0,0,-1,0)),(124,(0,0,0,-1,0,0)),(12,(0,0,1,-1,0,-1)),(12,(0,1,0,-1,-1,0)),(2,(-1,-1,-1,0,1,0)),(132,(-1,0,-1,0,0,0)),(16,(-1,0,0,0,0,-1)),(2,(-1,1,-1,0,-1,0)),(12,(0,0,0,-1,0,-1)),(2,(-1,-1,-1,0,0,1)),(132,(-1,-1,0,0,0,0)),(2,(-1,-1,1,0,0,-1)),(16,(-1,0,0,0,-1,0)),(12,(0,0,0,-1,-1,0))]
def typedRow64 : LPoly := [(6,(-1,-1,-1,0,0,0)),(10,(0,-1,-1,-1,0,0))]
def SixPartition37R8QRRRaw : LPoly := (typedRow63++typedRow64)
def typedRow65 : LPoly := [(124,(0,0,0,1,0,0)),(12,(0,0,0,1,0,1)),(12,(0,0,0,1,1,0)),(12,(0,0,1,-1,0,-1)),(2,(0,0,1,0,1,0)),(12,(0,1,0,-1,-1,0)),(10,(0,1,1,1,0,0)),(10,(1,-1,-1,-1,0,0)),(54,(1,-1,0,0,1,0)),(2,(1,-1,1,0,1,0)),(54,(1,0,-1,0,0,1)),(1362,(1,0,0,0,0,0)),(16,(1,0,0,0,0,1)),(16,(1,0,0,0,1,0)),(54,(1,0,1,0,0,-1)),(132,(1,0,1,0,0,0)),(2,(1,1,-1,0,0,1)),(54,(1,1,0,0,-1,0)),(132,(1,1,0,0,0,0)),(2,(1,1,1,0,-1,0))]
def typedRow66 : LPoly := [(2,(1,1,1,0,0,-1)),(6,(1,1,1,0,0,0))]
def SixPartition37R8QRRVal : LPoly := (typedRow65++typedRow66)

def SixPartition37R8QRRaw : LPoly := SixPartition37R8QRLRaw++SixPartition37R8QRRRaw
def typedRow67 : LPoly := [(170,(0,0,0,0,0,1)),(170,(0,0,0,0,1,0)),(124,(0,0,0,1,0,0)),(12,(0,0,0,1,0,1)),(12,(0,0,0,1,1,0)),(12,(0,0,1,-1,0,-1)),(2,(0,0,1,0,-1,-1)),(2,(0,0,1,0,-1,0)),(1384,(0,0,1,0,0,0)),(2,(0,0,1,0,1,-1)),(2,(0,0,1,0,1,0)),(38,(0,1,-1,0,-1,0)),(44,(0,1,-1,0,0,0)),(38,(0,1,-1,0,0,1)),(12,(0,1,0,-1,-1,0)),(2,(0,1,0,0,-1,-1)),(2,(0,1,0,0,-1,1)),(2,(0,1,0,0,0,-1)),(1384,(0,1,0,0,0,0)),(2,(0,1,0,0,0,1))]
def typedRow68 : LPoly := [(42,(0,1,1,0,-1,0)),(42,(0,1,1,0,0,-1)),(36,(0,1,1,0,0,0)),(10,(0,1,1,1,0,0)),(10,(1,-1,-1,-1,0,0)),(124,(1,-1,0,-1,0,0)),(54,(1,-1,0,0,1,0)),(12,(1,-1,1,-1,0,-1)),(2,(1,-1,1,0,1,0)),(124,(1,0,-1,-1,0,0)),(54,(1,0,-1,0,0,1)),(1362,(1,0,0,0,0,0)),(16,(1,0,0,0,0,1)),(16,(1,0,0,0,1,0)),(54,(1,0,1,0,0,-1)),(132,(1,0,1,0,0,0)),(12,(1,1,-1,-1,-1,0)),(2,(1,1,-1,0,0,1)),(54,(1,1,0,0,-1,0)),(132,(1,1,0,0,0,0))]
def typedRow69 : LPoly := [(14,(1,1,1,-1,-1,-1)),(2,(1,1,1,0,-1,0)),(2,(1,1,1,0,0,-1)),(6,(1,1,1,0,0,0))]
def SixPartition37R8QRVal : LPoly := (typedRow67++(typedRow68++typedRow69))

def SixPartition37R8QRaw : LPoly := SixPartition37R8QLRaw++SixPartition37R8QRRaw
def typedRow70 : LPoly := [(254,(0,0,0,0,0,1)),(254,(0,0,0,0,1,0)),(124,(0,0,0,1,0,0)),(12,(0,0,0,1,0,1)),(12,(0,0,0,1,1,0)),(12,(0,0,1,-1,0,-1)),(2,(0,0,1,0,-1,-1)),(2,(0,0,1,0,-1,0)),(1856,(0,0,1,0,0,-1)),(1384,(0,0,1,0,0,0)),(2,(0,0,1,0,1,-1)),(2,(0,0,1,0,1,0)),(-32,(0,0,1,1,0,0)),(-2,(0,0,1,1,1,0)),(-2,(0,1,-1,-1,-1,0)),(42,(0,1,-1,0,-1,0)),(66,(0,1,-1,0,-1,1)),(44,(0,1,-1,0,0,0)),(42,(0,1,-1,0,0,1)),(-2,(0,1,-1,1,0,1))]
def typedRow71 : LPoly := [(12,(0,1,0,-1,-1,0)),(2,(0,1,0,0,-1,-1)),(1856,(0,1,0,0,-1,0)),(2,(0,1,0,0,-1,1)),(2,(0,1,0,0,0,-1)),(1384,(0,1,0,0,0,0)),(2,(0,1,0,0,0,1)),(-32,(0,1,0,1,0,0)),(-2,(0,1,0,1,0,1)),(66,(0,1,1,0,-1,-1)),(42,(0,1,1,0,-1,0)),(42,(0,1,1,0,0,-1)),(44,(0,1,1,0,0,0)),(10,(0,1,1,1,0,0)),(10,(1,-1,-1,-1,0,0)),(-2,(1,-1,0,-1,0,-1)),(124,(1,-1,0,-1,0,0)),(54,(1,-1,0,0,1,0)),(12,(1,-1,1,-1,0,-1)),(2,(1,-1,1,0,1,0))]
def typedRow72 : LPoly := [(-2,(1,0,-1,-1,-1,0)),(124,(1,0,-1,-1,0,0)),(54,(1,0,-1,0,0,1)),(-42,(1,0,0,-1,-1,0)),(-42,(1,0,0,-1,0,-1)),(924,(1,0,0,-1,0,0)),(1362,(1,0,0,0,0,0)),(16,(1,0,0,0,0,1)),(16,(1,0,0,0,1,0)),(-2,(1,0,1,-1,-1,-1)),(168,(1,0,1,-1,0,-1)),(54,(1,0,1,0,0,-1)),(200,(1,0,1,0,0,0)),(12,(1,1,-1,-1,-1,0)),(2,(1,1,-1,0,0,1)),(-2,(1,1,0,-1,-1,-1)),(168,(1,1,0,-1,-1,0)),(54,(1,1,0,0,-1,0)),(200,(1,1,0,0,0,0)),(14,(1,1,1,-1,-1,-1))]
def typedRow73 : LPoly := [(2,(1,1,1,0,-1,0)),(2,(1,1,1,0,0,-1)),(14,(1,1,1,0,0,0))]
def SixPartition37R8QVal : LPoly := ((typedRow70++typedRow71)++(typedRow72++typedRow73))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition37R8PLLEq : normGapFuel 125 SixPartition37R8PLLRaw = SixPartition37R8PLLVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition37R8PLREq : normGapFuel 125 SixPartition37R8PLRRaw = SixPartition37R8PLRVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition37R8PLEq : normGapFuel 126 SixPartition37R8PLRaw = SixPartition37R8PLVal := by
  change addLP (normGapFuel 125 SixPartition37R8PLLRaw) (normGapFuel 125 SixPartition37R8PLRRaw) = SixPartition37R8PLVal
  rw [SixPartition37R8PLLEq,SixPartition37R8PLREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition37R8PRLEq : normGapFuel 125 SixPartition37R8PRLRaw = SixPartition37R8PRLVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition37R8PRREq : normGapFuel 125 SixPartition37R8PRRRaw = SixPartition37R8PRRVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition37R8PREq : normGapFuel 126 SixPartition37R8PRRaw = SixPartition37R8PRVal := by
  change addLP (normGapFuel 125 SixPartition37R8PRLRaw) (normGapFuel 125 SixPartition37R8PRRRaw) = SixPartition37R8PRVal
  rw [SixPartition37R8PRLEq,SixPartition37R8PRREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition37R8PEq : normGapFuel 127 SixPartition37R8PRaw = SixPartition37R8PVal := by
  change addLP (normGapFuel 126 SixPartition37R8PLRaw) (normGapFuel 126 SixPartition37R8PRRaw) = SixPartition37R8PVal
  rw [SixPartition37R8PLEq,SixPartition37R8PREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition37R8QLLEq : normGapFuel 85 SixPartition37R8QLLRaw = SixPartition37R8QLLVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition37R8QLREq : normGapFuel 85 SixPartition37R8QLRRaw = SixPartition37R8QLRVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition37R8QLEq : normGapFuel 86 SixPartition37R8QLRaw = SixPartition37R8QLVal := by
  change addLP (normGapFuel 85 SixPartition37R8QLLRaw) (normGapFuel 85 SixPartition37R8QLRRaw) = SixPartition37R8QLVal
  rw [SixPartition37R8QLLEq,SixPartition37R8QLREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition37R8QRLEq : normGapFuel 85 SixPartition37R8QRLRaw = SixPartition37R8QRLVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition37R8QRREq : normGapFuel 85 SixPartition37R8QRRRaw = SixPartition37R8QRRVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition37R8QREq : normGapFuel 86 SixPartition37R8QRRaw = SixPartition37R8QRVal := by
  change addLP (normGapFuel 85 SixPartition37R8QRLRaw) (normGapFuel 85 SixPartition37R8QRRRaw) = SixPartition37R8QRVal
  rw [SixPartition37R8QRLEq,SixPartition37R8QRREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition37R8QEq : normGapFuel 87 SixPartition37R8QRaw = SixPartition37R8QVal := by
  change addLP (normGapFuel 86 SixPartition37R8QLRaw) (normGapFuel 86 SixPartition37R8QRRaw) = SixPartition37R8QVal
  rw [SixPartition37R8QLEq,SixPartition37R8QREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixGap37CompRow8 : normGapLP SixGap37Row8=normGapLP (compLP SixGap37CertRow8.1 SixGap37CertRow8.2) := by
  change normGapFuel 127 SixPartition37R8PRaw=normGapFuel 87 SixPartition37R8QRaw
  rw [SixPartition37R8PEq,SixPartition37R8QEq]
  rfl

def typedRow74 : LPoly := [(15,(-1,-1,-1,0,0,0)),(4,(-1,-1,-1,0,0,1)),(4,(-1,-1,-1,0,1,0)),(1,(-1,-1,-1,0,1,1)),(15,(-1,-1,-1,1,1,1)),(1,(-1,-1,0,0,0,-1)),(84,(-1,-1,0,0,0,0)),(33,(-1,-1,0,0,1,0)),(70,(-1,-1,0,1,1,0)),(-4,(-1,-1,0,1,1,1)),(4,(-1,-1,1,0,0,-1)),(1,(-1,-1,1,0,1,-1)),(11,(-1,-1,1,1,1,0)),(1,(-1,0,-1,0,-1,0)),(84,(-1,0,-1,0,0,0)),(33,(-1,0,-1,0,0,1)),(70,(-1,0,-1,1,0,1)),(-4,(-1,0,-1,1,1,1)),(19,(-1,0,0,0,-1,0)),(19,(-1,0,0,0,0,-1))]
def typedRow75 : LPoly := [(326,(-1,0,0,0,0,0)),(210,(-1,0,0,1,0,0)),(-20,(-1,0,0,1,0,1)),(-20,(-1,0,0,1,1,0)),(1,(-1,0,0,1,1,1)),(33,(-1,0,1,0,0,-1)),(45,(-1,0,1,1,0,0)),(-3,(-1,0,1,1,1,0)),(4,(-1,1,-1,0,-1,0)),(1,(-1,1,-1,0,-1,1)),(11,(-1,1,-1,1,0,1)),(33,(-1,1,0,0,-1,0)),(45,(-1,1,0,1,0,0)),(-3,(-1,1,0,1,0,1)),(1,(-1,1,1,0,-1,-1)),(8,(-1,1,1,1,0,0)),(8,(0,-1,-1,-1,0,0)),(25,(0,-1,-1,0,0,0)),(21,(0,-1,-1,0,0,1)),(21,(0,-1,-1,0,1,0))]
def typedRow76 : LPoly := [(42,(0,-1,-1,0,1,1)),(1,(0,-1,-1,1,1,1)),(-4,(0,-1,0,-1,0,-1)),(-13,(0,-1,0,-1,0,0)),(4,(0,-1,0,0,0,-1)),(333,(0,-1,0,0,0,0)),(4,(0,-1,0,0,0,1)),(5,(0,-1,0,0,1,-1)),(475,(0,-1,0,0,1,0)),(5,(0,-1,0,0,1,1)),(11,(0,-1,0,1,1,0)),(1,(0,-1,0,1,1,1)),(-3,(0,-1,1,-1,0,-1)),(21,(0,-1,1,0,0,-1)),(25,(0,-1,1,0,0,0)),(42,(0,-1,1,0,1,-1)),(21,(0,-1,1,0,1,0)),(-3,(0,-1,1,1,1,0)),(-4,(0,0,-1,-1,-1,0)),(-13,(0,0,-1,-1,0,0))]
def typedRow77 : LPoly := [(4,(0,0,-1,0,-1,0)),(5,(0,0,-1,0,-1,1)),(333,(0,0,-1,0,0,0)),(475,(0,0,-1,0,0,1)),(4,(0,0,-1,0,1,0)),(5,(0,0,-1,0,1,1)),(11,(0,0,-1,1,0,1)),(1,(0,0,-1,1,1,1)),(1,(0,0,0,-1,-1,-1)),(11,(0,0,0,-1,-1,0)),(11,(0,0,0,-1,0,-1)),(46,(0,0,0,-1,0,0)),(116,(0,0,0,0,-1,0)),(116,(0,0,0,0,0,-1)),(4202,(0,0,0,0,0,0)),(116,(0,0,0,0,0,1)),(116,(0,0,0,0,1,0)),(46,(0,0,0,1,0,0)),(11,(0,0,0,1,0,1)),(11,(0,0,0,1,1,0))]
def typedRow78 : LPoly := [(1,(0,0,0,1,1,1)),(1,(0,0,1,-1,-1,-1)),(11,(0,0,1,-1,0,-1)),(5,(0,0,1,0,-1,-1)),(4,(0,0,1,0,-1,0)),(475,(0,0,1,0,0,-1)),(333,(0,0,1,0,0,0)),(5,(0,0,1,0,1,-1)),(4,(0,0,1,0,1,0)),(-13,(0,0,1,1,0,0)),(-4,(0,0,1,1,1,0)),(-3,(0,1,-1,-1,-1,0)),(21,(0,1,-1,0,-1,0)),(42,(0,1,-1,0,-1,1)),(25,(0,1,-1,0,0,0)),(21,(0,1,-1,0,0,1)),(-3,(0,1,-1,1,0,1)),(1,(0,1,0,-1,-1,-1)),(11,(0,1,0,-1,-1,0)),(5,(0,1,0,0,-1,-1))]
def typedRow79 : LPoly := [(475,(0,1,0,0,-1,0)),(5,(0,1,0,0,-1,1)),(4,(0,1,0,0,0,-1)),(333,(0,1,0,0,0,0)),(4,(0,1,0,0,0,1)),(-13,(0,1,0,1,0,0)),(-4,(0,1,0,1,0,1)),(1,(0,1,1,-1,-1,-1)),(42,(0,1,1,0,-1,-1)),(21,(0,1,1,0,-1,0)),(21,(0,1,1,0,0,-1)),(25,(0,1,1,0,0,0)),(8,(0,1,1,1,0,0)),(8,(1,-1,-1,-1,0,0)),(1,(1,-1,-1,0,1,1)),(-3,(1,-1,0,-1,0,-1)),(45,(1,-1,0,-1,0,0)),(33,(1,-1,0,0,1,0)),(11,(1,-1,1,-1,0,-1)),(1,(1,-1,1,0,1,-1))]
def typedRow80 : LPoly := [(4,(1,-1,1,0,1,0)),(-3,(1,0,-1,-1,-1,0)),(45,(1,0,-1,-1,0,0)),(33,(1,0,-1,0,0,1)),(1,(1,0,0,-1,-1,-1)),(-20,(1,0,0,-1,-1,0)),(-20,(1,0,0,-1,0,-1)),(210,(1,0,0,-1,0,0)),(326,(1,0,0,0,0,0)),(19,(1,0,0,0,0,1)),(19,(1,0,0,0,1,0)),(-4,(1,0,1,-1,-1,-1)),(70,(1,0,1,-1,0,-1)),(33,(1,0,1,0,0,-1)),(84,(1,0,1,0,0,0)),(1,(1,0,1,0,1,0)),(11,(1,1,-1,-1,-1,0)),(1,(1,1,-1,0,-1,1)),(4,(1,1,-1,0,0,1)),(-4,(1,1,0,-1,-1,-1))]
def typedRow81 : LPoly := [(70,(1,1,0,-1,-1,0)),(33,(1,1,0,0,-1,0)),(84,(1,1,0,0,0,0)),(1,(1,1,0,0,0,1)),(15,(1,1,1,-1,-1,-1)),(1,(1,1,1,0,-1,-1)),(4,(1,1,1,0,-1,0)),(4,(1,1,1,0,0,-1)),(15,(1,1,1,0,0,0))]
def SixGap37Row9 : LPoly := (((typedRow74++typedRow75)++(typedRow76++typedRow77))++((typedRow78++typedRow79)++(typedRow80++typedRow81)))
def typedRow82 : Residual := [(950,(0,0,1,0,0,-1)),(84,(0,1,-1,0,-1,1)),(950,(0,1,0,0,-1,0)),(84,(0,1,1,0,-1,-1)),(140,(1,0,0,-1,0,0)),(92,(1,0,1,-1,0,-1)),(120,(1,1,0,-1,-1,0)),(30,(1,1,1,-1,-1,-1)),(42,(0,-1,-1,0,1,0)),(10,(0,-1,0,0,1,-1)),(666,(0,0,-1,0,0,0)),(144,(0,0,0,0,0,-1)),(30,(0,1,-1,0,-1,0)),(2,(0,1,0,0,-1,-1)),(74,(1,0,-1,-1,0,0)),(22,(1,1,-1,-1,-1,0)),(8,(0,-1,0,0,0,1)),(50,(0,-1,1,0,0,0)),(8,(0,0,1,0,-1,0)),(42,(0,-1,-1,0,0,1))]
def typedRow83 : Residual := [(666,(0,-1,0,0,0,0)),(42,(0,-1,1,0,0,-1)),(10,(0,0,-1,0,-1,1)),(144,(0,0,0,0,-1,0)),(2,(0,0,1,0,-1,-1)),(90,(1,-1,0,-1,0,0)),(22,(1,-1,1,-1,0,-1)),(26,(0,-1,-1,0,0,0)),(8,(0,-1,0,0,0,-1)),(8,(0,0,-1,0,-1,0)),(16,(1,-1,-1,-1,0,0)),(2,(1,0,0,-1,-1,-1)),(2,(-1,-1,-1,0,1,1)),(66,(-1,-1,0,0,1,0)),(2,(-1,-1,1,0,1,-1)),(66,(-1,0,-1,0,0,1)),(652,(-1,0,0,0,0,0)),(66,(-1,0,1,0,0,-1)),(2,(-1,1,-1,0,-1,1)),(66,(-1,1,0,0,-1,0))]
def typedRow84 : Residual := [(2,(-1,1,1,0,-1,-1)),(80,(0,0,0,-1,0,0)),(22,(0,0,1,-1,0,-1)),(22,(0,1,0,-1,-1,0)),(2,(0,1,1,-1,-1,-1)),(8,(-1,-1,-1,0,1,0)),(116,(-1,0,-1,0,0,0)),(38,(-1,0,0,0,0,-1)),(8,(-1,1,-1,0,-1,0)),(22,(0,0,0,-1,0,-1)),(2,(0,1,0,-1,-1,-1)),(8,(-1,-1,-1,0,0,1)),(104,(-1,-1,0,0,0,0)),(8,(-1,-1,1,0,0,-1)),(22,(-1,0,0,0,-1,0)),(22,(0,0,0,-1,-1,0)),(2,(0,0,1,-1,-1,-1)),(14,(-1,-1,-1,0,0,0)),(2,(-1,-1,0,0,0,-1)),(2,(-1,0,-1,0,-1,0))]
def typedRow85 : Residual := [(16,(0,-1,-1,-1,0,0)),(2,(0,0,0,-1,-1,-1))]
def SixGap37CertRow9 : CertRow := ([(40,(1,0,0,-1,0,0),(0,0,0,0,0,-1)),(4,(1,0,0,-1,0,0),(0,1,0,0,-1,-1)),(4,(1,1,0,-1,-1,0),(0,0,0,0,0,-1)),(40,(1,0,0,-1,0,0),(0,0,0,0,-1,0)),(4,(1,0,0,-1,0,0),(0,0,1,0,-1,-1)),(4,(1,0,1,-1,0,-1),(0,0,0,0,-1,0)),(6,(1,0,1,-1,0,-1),(0,-1,-1,0,0,0)),(6,(1,1,0,-1,-1,0),(0,-1,-1,0,0,0)),(26,(1,0,0,-1,0,0),(-1,0,-1,0,0,0)),(6,(0,1,-1,0,-1,0),(0,0,0,-1,0,0)),(26,(1,0,0,-1,0,0),(-1,-1,0,0,0,0)),(6,(1,0,1,-1,0,-1),(-1,-1,0,0,0,0)),(8,(1,0,1,-1,0,-1),(-1,-1,-1,0,0,0)),(8,(1,0,-1,-1,0,0),(-1,0,0,0,-1,0))],((typedRow82++typedRow83)++(typedRow84++typedRow85)))
def SixPartition37R9PLLLRaw : LPoly := [(15,(-1,-1,-1,0,0,0)),(4,(-1,-1,-1,0,0,1)),(4,(-1,-1,-1,0,1,0)),(1,(-1,-1,-1,0,1,1)),(15,(-1,-1,-1,1,1,1)),(1,(-1,-1,0,0,0,-1)),(84,(-1,-1,0,0,0,0)),(33,(-1,-1,0,0,1,0)),(70,(-1,-1,0,1,1,0)),(-4,(-1,-1,0,1,1,1)),(4,(-1,-1,1,0,0,-1)),(1,(-1,-1,1,0,1,-1)),(11,(-1,-1,1,1,1,0)),(1,(-1,0,-1,0,-1,0)),(84,(-1,0,-1,0,0,0)),(33,(-1,0,-1,0,0,1)),(70,(-1,0,-1,1,0,1)),(-4,(-1,0,-1,1,1,1))]
def SixPartition37R9PLLLVal : LPoly := [(-4,(1,0,1,-1,-1,-1)),(70,(1,0,1,-1,0,-1)),(33,(1,0,1,0,0,-1)),(84,(1,0,1,0,0,0)),(1,(1,0,1,0,1,0)),(11,(1,1,-1,-1,-1,0)),(1,(1,1,-1,0,-1,1)),(4,(1,1,-1,0,0,1)),(-4,(1,1,0,-1,-1,-1)),(70,(1,1,0,-1,-1,0)),(33,(1,1,0,0,-1,0)),(84,(1,1,0,0,0,0)),(1,(1,1,0,0,0,1)),(15,(1,1,1,-1,-1,-1)),(1,(1,1,1,0,-1,-1)),(4,(1,1,1,0,-1,0)),(4,(1,1,1,0,0,-1)),(15,(1,1,1,0,0,0))]

def SixPartition37R9PLLRRaw : LPoly := [(19,(-1,0,0,0,-1,0)),(19,(-1,0,0,0,0,-1)),(326,(-1,0,0,0,0,0)),(210,(-1,0,0,1,0,0)),(-20,(-1,0,0,1,0,1)),(-20,(-1,0,0,1,1,0)),(1,(-1,0,0,1,1,1)),(33,(-1,0,1,0,0,-1)),(45,(-1,0,1,1,0,0)),(-3,(-1,0,1,1,1,0)),(4,(-1,1,-1,0,-1,0)),(1,(-1,1,-1,0,-1,1)),(11,(-1,1,-1,1,0,1)),(33,(-1,1,0,0,-1,0)),(45,(-1,1,0,1,0,0)),(-3,(-1,1,0,1,0,1)),(1,(-1,1,1,0,-1,-1)),(8,(-1,1,1,1,0,0)),(8,(0,-1,-1,-1,0,0))]
def SixPartition37R9PLLRVal : LPoly := [(8,(0,1,1,1,0,0)),(8,(1,-1,-1,-1,0,0)),(1,(1,-1,-1,0,1,1)),(-3,(1,-1,0,-1,0,-1)),(45,(1,-1,0,-1,0,0)),(33,(1,-1,0,0,1,0)),(11,(1,-1,1,-1,0,-1)),(1,(1,-1,1,0,1,-1)),(4,(1,-1,1,0,1,0)),(-3,(1,0,-1,-1,-1,0)),(45,(1,0,-1,-1,0,0)),(33,(1,0,-1,0,0,1)),(1,(1,0,0,-1,-1,-1)),(-20,(1,0,0,-1,-1,0)),(-20,(1,0,0,-1,0,-1)),(210,(1,0,0,-1,0,0)),(326,(1,0,0,0,0,0)),(19,(1,0,0,0,0,1)),(19,(1,0,0,0,1,0))]

def SixPartition37R9PLLRaw : LPoly := SixPartition37R9PLLLRaw++SixPartition37R9PLLRRaw
def typedRow86 : LPoly := [(8,(0,1,1,1,0,0)),(8,(1,-1,-1,-1,0,0)),(1,(1,-1,-1,0,1,1)),(-3,(1,-1,0,-1,0,-1)),(45,(1,-1,0,-1,0,0)),(33,(1,-1,0,0,1,0)),(11,(1,-1,1,-1,0,-1)),(1,(1,-1,1,0,1,-1)),(4,(1,-1,1,0,1,0)),(-3,(1,0,-1,-1,-1,0)),(45,(1,0,-1,-1,0,0)),(33,(1,0,-1,0,0,1)),(1,(1,0,0,-1,-1,-1)),(-20,(1,0,0,-1,-1,0)),(-20,(1,0,0,-1,0,-1)),(210,(1,0,0,-1,0,0)),(326,(1,0,0,0,0,0)),(19,(1,0,0,0,0,1)),(19,(1,0,0,0,1,0)),(-4,(1,0,1,-1,-1,-1))]
def typedRow87 : LPoly := [(70,(1,0,1,-1,0,-1)),(33,(1,0,1,0,0,-1)),(84,(1,0,1,0,0,0)),(1,(1,0,1,0,1,0)),(11,(1,1,-1,-1,-1,0)),(1,(1,1,-1,0,-1,1)),(4,(1,1,-1,0,0,1)),(-4,(1,1,0,-1,-1,-1)),(70,(1,1,0,-1,-1,0)),(33,(1,1,0,0,-1,0)),(84,(1,1,0,0,0,0)),(1,(1,1,0,0,0,1)),(15,(1,1,1,-1,-1,-1)),(1,(1,1,1,0,-1,-1)),(4,(1,1,1,0,-1,0)),(4,(1,1,1,0,0,-1)),(15,(1,1,1,0,0,0))]
def SixPartition37R9PLLVal : LPoly := (typedRow86++typedRow87)

def SixPartition37R9PLRLRaw : LPoly := [(25,(0,-1,-1,0,0,0)),(21,(0,-1,-1,0,0,1)),(21,(0,-1,-1,0,1,0)),(42,(0,-1,-1,0,1,1)),(1,(0,-1,-1,1,1,1)),(-4,(0,-1,0,-1,0,-1)),(-13,(0,-1,0,-1,0,0)),(4,(0,-1,0,0,0,-1)),(333,(0,-1,0,0,0,0)),(4,(0,-1,0,0,0,1)),(5,(0,-1,0,0,1,-1)),(475,(0,-1,0,0,1,0)),(5,(0,-1,0,0,1,1)),(11,(0,-1,0,1,1,0)),(1,(0,-1,0,1,1,1)),(-3,(0,-1,1,-1,0,-1)),(21,(0,-1,1,0,0,-1)),(25,(0,-1,1,0,0,0))]
def SixPartition37R9PLRLVal : LPoly := [(25,(0,1,-1,0,0,0)),(21,(0,1,-1,0,0,1)),(-3,(0,1,-1,1,0,1)),(1,(0,1,0,-1,-1,-1)),(11,(0,1,0,-1,-1,0)),(5,(0,1,0,0,-1,-1)),(475,(0,1,0,0,-1,0)),(5,(0,1,0,0,-1,1)),(4,(0,1,0,0,0,-1)),(333,(0,1,0,0,0,0)),(4,(0,1,0,0,0,1)),(-13,(0,1,0,1,0,0)),(-4,(0,1,0,1,0,1)),(1,(0,1,1,-1,-1,-1)),(42,(0,1,1,0,-1,-1)),(21,(0,1,1,0,-1,0)),(21,(0,1,1,0,0,-1)),(25,(0,1,1,0,0,0))]

def SixPartition37R9PLRRRaw : LPoly := [(42,(0,-1,1,0,1,-1)),(21,(0,-1,1,0,1,0)),(-3,(0,-1,1,1,1,0)),(-4,(0,0,-1,-1,-1,0)),(-13,(0,0,-1,-1,0,0)),(4,(0,0,-1,0,-1,0)),(5,(0,0,-1,0,-1,1)),(333,(0,0,-1,0,0,0)),(475,(0,0,-1,0,0,1)),(4,(0,0,-1,0,1,0)),(5,(0,0,-1,0,1,1)),(11,(0,0,-1,1,0,1)),(1,(0,0,-1,1,1,1)),(1,(0,0,0,-1,-1,-1)),(11,(0,0,0,-1,-1,0)),(11,(0,0,0,-1,0,-1)),(46,(0,0,0,-1,0,0)),(116,(0,0,0,0,-1,0)),(116,(0,0,0,0,0,-1))]
def SixPartition37R9PLRRVal : LPoly := [(116,(0,0,0,0,0,1)),(116,(0,0,0,0,1,0)),(46,(0,0,0,1,0,0)),(11,(0,0,0,1,0,1)),(11,(0,0,0,1,1,0)),(1,(0,0,0,1,1,1)),(1,(0,0,1,-1,-1,-1)),(11,(0,0,1,-1,0,-1)),(5,(0,0,1,0,-1,-1)),(4,(0,0,1,0,-1,0)),(475,(0,0,1,0,0,-1)),(333,(0,0,1,0,0,0)),(5,(0,0,1,0,1,-1)),(4,(0,0,1,0,1,0)),(-13,(0,0,1,1,0,0)),(-4,(0,0,1,1,1,0)),(-3,(0,1,-1,-1,-1,0)),(21,(0,1,-1,0,-1,0)),(42,(0,1,-1,0,-1,1))]

def SixPartition37R9PLRRaw : LPoly := SixPartition37R9PLRLRaw++SixPartition37R9PLRRRaw
def typedRow88 : LPoly := [(116,(0,0,0,0,0,1)),(116,(0,0,0,0,1,0)),(46,(0,0,0,1,0,0)),(11,(0,0,0,1,0,1)),(11,(0,0,0,1,1,0)),(1,(0,0,0,1,1,1)),(1,(0,0,1,-1,-1,-1)),(11,(0,0,1,-1,0,-1)),(5,(0,0,1,0,-1,-1)),(4,(0,0,1,0,-1,0)),(475,(0,0,1,0,0,-1)),(333,(0,0,1,0,0,0)),(5,(0,0,1,0,1,-1)),(4,(0,0,1,0,1,0)),(-13,(0,0,1,1,0,0)),(-4,(0,0,1,1,1,0)),(-3,(0,1,-1,-1,-1,0)),(21,(0,1,-1,0,-1,0)),(42,(0,1,-1,0,-1,1)),(25,(0,1,-1,0,0,0))]
def typedRow89 : LPoly := [(21,(0,1,-1,0,0,1)),(-3,(0,1,-1,1,0,1)),(1,(0,1,0,-1,-1,-1)),(11,(0,1,0,-1,-1,0)),(5,(0,1,0,0,-1,-1)),(475,(0,1,0,0,-1,0)),(5,(0,1,0,0,-1,1)),(4,(0,1,0,0,0,-1)),(333,(0,1,0,0,0,0)),(4,(0,1,0,0,0,1)),(-13,(0,1,0,1,0,0)),(-4,(0,1,0,1,0,1)),(1,(0,1,1,-1,-1,-1)),(42,(0,1,1,0,-1,-1)),(21,(0,1,1,0,-1,0)),(21,(0,1,1,0,0,-1)),(25,(0,1,1,0,0,0))]
def SixPartition37R9PLRVal : LPoly := (typedRow88++typedRow89)

def SixPartition37R9PLRaw : LPoly := SixPartition37R9PLLRaw++SixPartition37R9PLRRaw
def typedRow90 : LPoly := [(116,(0,0,0,0,0,1)),(116,(0,0,0,0,1,0)),(46,(0,0,0,1,0,0)),(11,(0,0,0,1,0,1)),(11,(0,0,0,1,1,0)),(1,(0,0,0,1,1,1)),(1,(0,0,1,-1,-1,-1)),(11,(0,0,1,-1,0,-1)),(5,(0,0,1,0,-1,-1)),(4,(0,0,1,0,-1,0)),(475,(0,0,1,0,0,-1)),(333,(0,0,1,0,0,0)),(5,(0,0,1,0,1,-1)),(4,(0,0,1,0,1,0)),(-13,(0,0,1,1,0,0)),(-4,(0,0,1,1,1,0)),(-3,(0,1,-1,-1,-1,0)),(21,(0,1,-1,0,-1,0)),(42,(0,1,-1,0,-1,1)),(25,(0,1,-1,0,0,0))]
def typedRow91 : LPoly := [(21,(0,1,-1,0,0,1)),(-3,(0,1,-1,1,0,1)),(1,(0,1,0,-1,-1,-1)),(11,(0,1,0,-1,-1,0)),(5,(0,1,0,0,-1,-1)),(475,(0,1,0,0,-1,0)),(5,(0,1,0,0,-1,1)),(4,(0,1,0,0,0,-1)),(333,(0,1,0,0,0,0)),(4,(0,1,0,0,0,1)),(-13,(0,1,0,1,0,0)),(-4,(0,1,0,1,0,1)),(1,(0,1,1,-1,-1,-1)),(42,(0,1,1,0,-1,-1)),(21,(0,1,1,0,-1,0)),(21,(0,1,1,0,0,-1)),(25,(0,1,1,0,0,0)),(8,(0,1,1,1,0,0)),(8,(1,-1,-1,-1,0,0)),(1,(1,-1,-1,0,1,1))]
def typedRow92 : LPoly := [(-3,(1,-1,0,-1,0,-1)),(45,(1,-1,0,-1,0,0)),(33,(1,-1,0,0,1,0)),(11,(1,-1,1,-1,0,-1)),(1,(1,-1,1,0,1,-1)),(4,(1,-1,1,0,1,0)),(-3,(1,0,-1,-1,-1,0)),(45,(1,0,-1,-1,0,0)),(33,(1,0,-1,0,0,1)),(1,(1,0,0,-1,-1,-1)),(-20,(1,0,0,-1,-1,0)),(-20,(1,0,0,-1,0,-1)),(210,(1,0,0,-1,0,0)),(326,(1,0,0,0,0,0)),(19,(1,0,0,0,0,1)),(19,(1,0,0,0,1,0)),(-4,(1,0,1,-1,-1,-1)),(70,(1,0,1,-1,0,-1)),(33,(1,0,1,0,0,-1)),(84,(1,0,1,0,0,0))]
def typedRow93 : LPoly := [(1,(1,0,1,0,1,0)),(11,(1,1,-1,-1,-1,0)),(1,(1,1,-1,0,-1,1)),(4,(1,1,-1,0,0,1)),(-4,(1,1,0,-1,-1,-1)),(70,(1,1,0,-1,-1,0)),(33,(1,1,0,0,-1,0)),(84,(1,1,0,0,0,0)),(1,(1,1,0,0,0,1)),(15,(1,1,1,-1,-1,-1)),(1,(1,1,1,0,-1,-1)),(4,(1,1,1,0,-1,0)),(4,(1,1,1,0,0,-1)),(15,(1,1,1,0,0,0))]
def SixPartition37R9PLVal : LPoly := ((typedRow90++typedRow91)++(typedRow92++typedRow93))

def SixPartition37R9PRLLRaw : LPoly := [(4202,(0,0,0,0,0,0)),(116,(0,0,0,0,0,1)),(116,(0,0,0,0,1,0)),(46,(0,0,0,1,0,0)),(11,(0,0,0,1,0,1)),(11,(0,0,0,1,1,0)),(1,(0,0,0,1,1,1)),(1,(0,0,1,-1,-1,-1)),(11,(0,0,1,-1,0,-1)),(5,(0,0,1,0,-1,-1)),(4,(0,0,1,0,-1,0)),(475,(0,0,1,0,0,-1)),(333,(0,0,1,0,0,0)),(5,(0,0,1,0,1,-1)),(4,(0,0,1,0,1,0)),(-13,(0,0,1,1,0,0)),(-4,(0,0,1,1,1,0)),(-3,(0,1,-1,-1,-1,0))]
def SixPartition37R9PRLLVal : LPoly := [(116,(0,0,0,0,0,1)),(116,(0,0,0,0,1,0)),(46,(0,0,0,1,0,0)),(11,(0,0,0,1,0,1)),(11,(0,0,0,1,1,0)),(1,(0,0,0,1,1,1)),(1,(0,0,1,-1,-1,-1)),(11,(0,0,1,-1,0,-1)),(5,(0,0,1,0,-1,-1)),(4,(0,0,1,0,-1,0)),(475,(0,0,1,0,0,-1)),(333,(0,0,1,0,0,0)),(5,(0,0,1,0,1,-1)),(4,(0,0,1,0,1,0)),(-13,(0,0,1,1,0,0)),(-4,(0,0,1,1,1,0)),(-3,(0,1,-1,-1,-1,0))]

def SixPartition37R9PRLRRaw : LPoly := [(21,(0,1,-1,0,-1,0)),(42,(0,1,-1,0,-1,1)),(25,(0,1,-1,0,0,0)),(21,(0,1,-1,0,0,1)),(-3,(0,1,-1,1,0,1)),(1,(0,1,0,-1,-1,-1)),(11,(0,1,0,-1,-1,0)),(5,(0,1,0,0,-1,-1)),(475,(0,1,0,0,-1,0)),(5,(0,1,0,0,-1,1)),(4,(0,1,0,0,0,-1)),(333,(0,1,0,0,0,0)),(4,(0,1,0,0,0,1)),(-13,(0,1,0,1,0,0)),(-4,(0,1,0,1,0,1)),(1,(0,1,1,-1,-1,-1)),(42,(0,1,1,0,-1,-1)),(21,(0,1,1,0,-1,0)),(21,(0,1,1,0,0,-1))]
def SixPartition37R9PRLRVal : LPoly := [(21,(0,1,-1,0,-1,0)),(42,(0,1,-1,0,-1,1)),(25,(0,1,-1,0,0,0)),(21,(0,1,-1,0,0,1)),(-3,(0,1,-1,1,0,1)),(1,(0,1,0,-1,-1,-1)),(11,(0,1,0,-1,-1,0)),(5,(0,1,0,0,-1,-1)),(475,(0,1,0,0,-1,0)),(5,(0,1,0,0,-1,1)),(4,(0,1,0,0,0,-1)),(333,(0,1,0,0,0,0)),(4,(0,1,0,0,0,1)),(-13,(0,1,0,1,0,0)),(-4,(0,1,0,1,0,1)),(1,(0,1,1,-1,-1,-1)),(42,(0,1,1,0,-1,-1)),(21,(0,1,1,0,-1,0)),(21,(0,1,1,0,0,-1))]

def SixPartition37R9PRLRaw : LPoly := SixPartition37R9PRLLRaw++SixPartition37R9PRLRRaw
def typedRow94 : LPoly := [(116,(0,0,0,0,0,1)),(116,(0,0,0,0,1,0)),(46,(0,0,0,1,0,0)),(11,(0,0,0,1,0,1)),(11,(0,0,0,1,1,0)),(1,(0,0,0,1,1,1)),(1,(0,0,1,-1,-1,-1)),(11,(0,0,1,-1,0,-1)),(5,(0,0,1,0,-1,-1)),(4,(0,0,1,0,-1,0)),(475,(0,0,1,0,0,-1)),(333,(0,0,1,0,0,0)),(5,(0,0,1,0,1,-1)),(4,(0,0,1,0,1,0)),(-13,(0,0,1,1,0,0)),(-4,(0,0,1,1,1,0)),(-3,(0,1,-1,-1,-1,0)),(21,(0,1,-1,0,-1,0)),(42,(0,1,-1,0,-1,1)),(25,(0,1,-1,0,0,0))]
def typedRow95 : LPoly := [(21,(0,1,-1,0,0,1)),(-3,(0,1,-1,1,0,1)),(1,(0,1,0,-1,-1,-1)),(11,(0,1,0,-1,-1,0)),(5,(0,1,0,0,-1,-1)),(475,(0,1,0,0,-1,0)),(5,(0,1,0,0,-1,1)),(4,(0,1,0,0,0,-1)),(333,(0,1,0,0,0,0)),(4,(0,1,0,0,0,1)),(-13,(0,1,0,1,0,0)),(-4,(0,1,0,1,0,1)),(1,(0,1,1,-1,-1,-1)),(42,(0,1,1,0,-1,-1)),(21,(0,1,1,0,-1,0)),(21,(0,1,1,0,0,-1))]
def SixPartition37R9PRLVal : LPoly := (typedRow94++typedRow95)

def SixPartition37R9PRRLRaw : LPoly := [(25,(0,1,1,0,0,0)),(8,(0,1,1,1,0,0)),(8,(1,-1,-1,-1,0,0)),(1,(1,-1,-1,0,1,1)),(-3,(1,-1,0,-1,0,-1)),(45,(1,-1,0,-1,0,0)),(33,(1,-1,0,0,1,0)),(11,(1,-1,1,-1,0,-1)),(1,(1,-1,1,0,1,-1)),(4,(1,-1,1,0,1,0)),(-3,(1,0,-1,-1,-1,0)),(45,(1,0,-1,-1,0,0)),(33,(1,0,-1,0,0,1)),(1,(1,0,0,-1,-1,-1)),(-20,(1,0,0,-1,-1,0)),(-20,(1,0,0,-1,0,-1)),(210,(1,0,0,-1,0,0)),(326,(1,0,0,0,0,0)),(19,(1,0,0,0,0,1))]
def SixPartition37R9PRRLVal : LPoly := [(25,(0,1,1,0,0,0)),(8,(0,1,1,1,0,0)),(8,(1,-1,-1,-1,0,0)),(1,(1,-1,-1,0,1,1)),(-3,(1,-1,0,-1,0,-1)),(45,(1,-1,0,-1,0,0)),(33,(1,-1,0,0,1,0)),(11,(1,-1,1,-1,0,-1)),(1,(1,-1,1,0,1,-1)),(4,(1,-1,1,0,1,0)),(-3,(1,0,-1,-1,-1,0)),(45,(1,0,-1,-1,0,0)),(33,(1,0,-1,0,0,1)),(1,(1,0,0,-1,-1,-1)),(-20,(1,0,0,-1,-1,0)),(-20,(1,0,0,-1,0,-1)),(210,(1,0,0,-1,0,0)),(326,(1,0,0,0,0,0)),(19,(1,0,0,0,0,1))]

def SixPartition37R9PRRRRaw : LPoly := [(19,(1,0,0,0,1,0)),(-4,(1,0,1,-1,-1,-1)),(70,(1,0,1,-1,0,-1)),(33,(1,0,1,0,0,-1)),(84,(1,0,1,0,0,0)),(1,(1,0,1,0,1,0)),(11,(1,1,-1,-1,-1,0)),(1,(1,1,-1,0,-1,1)),(4,(1,1,-1,0,0,1)),(-4,(1,1,0,-1,-1,-1)),(70,(1,1,0,-1,-1,0)),(33,(1,1,0,0,-1,0)),(84,(1,1,0,0,0,0)),(1,(1,1,0,0,0,1)),(15,(1,1,1,-1,-1,-1)),(1,(1,1,1,0,-1,-1)),(4,(1,1,1,0,-1,0)),(4,(1,1,1,0,0,-1)),(15,(1,1,1,0,0,0))]
def SixPartition37R9PRRRVal : LPoly := [(19,(1,0,0,0,1,0)),(-4,(1,0,1,-1,-1,-1)),(70,(1,0,1,-1,0,-1)),(33,(1,0,1,0,0,-1)),(84,(1,0,1,0,0,0)),(1,(1,0,1,0,1,0)),(11,(1,1,-1,-1,-1,0)),(1,(1,1,-1,0,-1,1)),(4,(1,1,-1,0,0,1)),(-4,(1,1,0,-1,-1,-1)),(70,(1,1,0,-1,-1,0)),(33,(1,1,0,0,-1,0)),(84,(1,1,0,0,0,0)),(1,(1,1,0,0,0,1)),(15,(1,1,1,-1,-1,-1)),(1,(1,1,1,0,-1,-1)),(4,(1,1,1,0,-1,0)),(4,(1,1,1,0,0,-1)),(15,(1,1,1,0,0,0))]

def SixPartition37R9PRRRaw : LPoly := SixPartition37R9PRRLRaw++SixPartition37R9PRRRRaw
def typedRow96 : LPoly := [(25,(0,1,1,0,0,0)),(8,(0,1,1,1,0,0)),(8,(1,-1,-1,-1,0,0)),(1,(1,-1,-1,0,1,1)),(-3,(1,-1,0,-1,0,-1)),(45,(1,-1,0,-1,0,0)),(33,(1,-1,0,0,1,0)),(11,(1,-1,1,-1,0,-1)),(1,(1,-1,1,0,1,-1)),(4,(1,-1,1,0,1,0)),(-3,(1,0,-1,-1,-1,0)),(45,(1,0,-1,-1,0,0)),(33,(1,0,-1,0,0,1)),(1,(1,0,0,-1,-1,-1)),(-20,(1,0,0,-1,-1,0)),(-20,(1,0,0,-1,0,-1)),(210,(1,0,0,-1,0,0)),(326,(1,0,0,0,0,0)),(19,(1,0,0,0,0,1)),(19,(1,0,0,0,1,0))]
def typedRow97 : LPoly := [(-4,(1,0,1,-1,-1,-1)),(70,(1,0,1,-1,0,-1)),(33,(1,0,1,0,0,-1)),(84,(1,0,1,0,0,0)),(1,(1,0,1,0,1,0)),(11,(1,1,-1,-1,-1,0)),(1,(1,1,-1,0,-1,1)),(4,(1,1,-1,0,0,1)),(-4,(1,1,0,-1,-1,-1)),(70,(1,1,0,-1,-1,0)),(33,(1,1,0,0,-1,0)),(84,(1,1,0,0,0,0)),(1,(1,1,0,0,0,1)),(15,(1,1,1,-1,-1,-1)),(1,(1,1,1,0,-1,-1)),(4,(1,1,1,0,-1,0)),(4,(1,1,1,0,0,-1)),(15,(1,1,1,0,0,0))]
def SixPartition37R9PRRVal : LPoly := (typedRow96++typedRow97)

def SixPartition37R9PRRaw : LPoly := SixPartition37R9PRLRaw++SixPartition37R9PRRRaw
def typedRow98 : LPoly := [(116,(0,0,0,0,0,1)),(116,(0,0,0,0,1,0)),(46,(0,0,0,1,0,0)),(11,(0,0,0,1,0,1)),(11,(0,0,0,1,1,0)),(1,(0,0,0,1,1,1)),(1,(0,0,1,-1,-1,-1)),(11,(0,0,1,-1,0,-1)),(5,(0,0,1,0,-1,-1)),(4,(0,0,1,0,-1,0)),(475,(0,0,1,0,0,-1)),(333,(0,0,1,0,0,0)),(5,(0,0,1,0,1,-1)),(4,(0,0,1,0,1,0)),(-13,(0,0,1,1,0,0)),(-4,(0,0,1,1,1,0)),(-3,(0,1,-1,-1,-1,0)),(21,(0,1,-1,0,-1,0)),(42,(0,1,-1,0,-1,1)),(25,(0,1,-1,0,0,0))]
def typedRow99 : LPoly := [(21,(0,1,-1,0,0,1)),(-3,(0,1,-1,1,0,1)),(1,(0,1,0,-1,-1,-1)),(11,(0,1,0,-1,-1,0)),(5,(0,1,0,0,-1,-1)),(475,(0,1,0,0,-1,0)),(5,(0,1,0,0,-1,1)),(4,(0,1,0,0,0,-1)),(333,(0,1,0,0,0,0)),(4,(0,1,0,0,0,1)),(-13,(0,1,0,1,0,0)),(-4,(0,1,0,1,0,1)),(1,(0,1,1,-1,-1,-1)),(42,(0,1,1,0,-1,-1)),(21,(0,1,1,0,-1,0)),(21,(0,1,1,0,0,-1)),(25,(0,1,1,0,0,0)),(8,(0,1,1,1,0,0)),(8,(1,-1,-1,-1,0,0)),(1,(1,-1,-1,0,1,1))]
def typedRow100 : LPoly := [(-3,(1,-1,0,-1,0,-1)),(45,(1,-1,0,-1,0,0)),(33,(1,-1,0,0,1,0)),(11,(1,-1,1,-1,0,-1)),(1,(1,-1,1,0,1,-1)),(4,(1,-1,1,0,1,0)),(-3,(1,0,-1,-1,-1,0)),(45,(1,0,-1,-1,0,0)),(33,(1,0,-1,0,0,1)),(1,(1,0,0,-1,-1,-1)),(-20,(1,0,0,-1,-1,0)),(-20,(1,0,0,-1,0,-1)),(210,(1,0,0,-1,0,0)),(326,(1,0,0,0,0,0)),(19,(1,0,0,0,0,1)),(19,(1,0,0,0,1,0)),(-4,(1,0,1,-1,-1,-1)),(70,(1,0,1,-1,0,-1)),(33,(1,0,1,0,0,-1)),(84,(1,0,1,0,0,0))]
def typedRow101 : LPoly := [(1,(1,0,1,0,1,0)),(11,(1,1,-1,-1,-1,0)),(1,(1,1,-1,0,-1,1)),(4,(1,1,-1,0,0,1)),(-4,(1,1,0,-1,-1,-1)),(70,(1,1,0,-1,-1,0)),(33,(1,1,0,0,-1,0)),(84,(1,1,0,0,0,0)),(1,(1,1,0,0,0,1)),(15,(1,1,1,-1,-1,-1)),(1,(1,1,1,0,-1,-1)),(4,(1,1,1,0,-1,0)),(4,(1,1,1,0,0,-1)),(15,(1,1,1,0,0,0))]
def SixPartition37R9PRVal : LPoly := ((typedRow98++typedRow99)++(typedRow100++typedRow101))

def SixPartition37R9PRaw : LPoly := SixPartition37R9PLRaw++SixPartition37R9PRRaw
def typedRow102 : LPoly := [(232,(0,0,0,0,0,1)),(232,(0,0,0,0,1,0)),(92,(0,0,0,1,0,0)),(22,(0,0,0,1,0,1)),(22,(0,0,0,1,1,0)),(2,(0,0,0,1,1,1)),(2,(0,0,1,-1,-1,-1)),(22,(0,0,1,-1,0,-1)),(10,(0,0,1,0,-1,-1)),(8,(0,0,1,0,-1,0)),(950,(0,0,1,0,0,-1)),(666,(0,0,1,0,0,0)),(10,(0,0,1,0,1,-1)),(8,(0,0,1,0,1,0)),(-26,(0,0,1,1,0,0)),(-8,(0,0,1,1,1,0)),(-6,(0,1,-1,-1,-1,0)),(42,(0,1,-1,0,-1,0)),(84,(0,1,-1,0,-1,1)),(50,(0,1,-1,0,0,0))]
def typedRow103 : LPoly := [(42,(0,1,-1,0,0,1)),(-6,(0,1,-1,1,0,1)),(2,(0,1,0,-1,-1,-1)),(22,(0,1,0,-1,-1,0)),(10,(0,1,0,0,-1,-1)),(950,(0,1,0,0,-1,0)),(10,(0,1,0,0,-1,1)),(8,(0,1,0,0,0,-1)),(666,(0,1,0,0,0,0)),(8,(0,1,0,0,0,1)),(-26,(0,1,0,1,0,0)),(-8,(0,1,0,1,0,1)),(2,(0,1,1,-1,-1,-1)),(84,(0,1,1,0,-1,-1)),(42,(0,1,1,0,-1,0)),(42,(0,1,1,0,0,-1)),(50,(0,1,1,0,0,0)),(16,(0,1,1,1,0,0)),(16,(1,-1,-1,-1,0,0)),(2,(1,-1,-1,0,1,1))]
def typedRow104 : LPoly := [(-6,(1,-1,0,-1,0,-1)),(90,(1,-1,0,-1,0,0)),(66,(1,-1,0,0,1,0)),(22,(1,-1,1,-1,0,-1)),(2,(1,-1,1,0,1,-1)),(8,(1,-1,1,0,1,0)),(-6,(1,0,-1,-1,-1,0)),(90,(1,0,-1,-1,0,0)),(66,(1,0,-1,0,0,1)),(2,(1,0,0,-1,-1,-1)),(-40,(1,0,0,-1,-1,0)),(-40,(1,0,0,-1,0,-1)),(420,(1,0,0,-1,0,0)),(652,(1,0,0,0,0,0)),(38,(1,0,0,0,0,1)),(38,(1,0,0,0,1,0)),(-8,(1,0,1,-1,-1,-1)),(140,(1,0,1,-1,0,-1)),(66,(1,0,1,0,0,-1)),(168,(1,0,1,0,0,0))]
def typedRow105 : LPoly := [(2,(1,0,1,0,1,0)),(22,(1,1,-1,-1,-1,0)),(2,(1,1,-1,0,-1,1)),(8,(1,1,-1,0,0,1)),(-8,(1,1,0,-1,-1,-1)),(140,(1,1,0,-1,-1,0)),(66,(1,1,0,0,-1,0)),(168,(1,1,0,0,0,0)),(2,(1,1,0,0,0,1)),(30,(1,1,1,-1,-1,-1)),(2,(1,1,1,0,-1,-1)),(8,(1,1,1,0,-1,0)),(8,(1,1,1,0,0,-1)),(30,(1,1,1,0,0,0))]
def SixPartition37R9PVal : LPoly := ((typedRow102++typedRow103)++(typedRow104++typedRow105))

def typedRow106 : LPoly := [(80,(1,0,0,-1,0,0)),(80,(0,0,0,0,0,-1)),(-40,(1,0,0,-1,0,-1)),(8,(1,0,0,-1,0,0)),(8,(0,1,0,0,-1,-1)),(-4,(1,1,0,-1,-1,-1)),(8,(1,1,0,-1,-1,0)),(8,(0,0,0,0,0,-1)),(-4,(1,1,0,-1,-1,-1)),(80,(1,0,0,-1,0,0)),(80,(0,0,0,0,-1,0)),(-40,(1,0,0,-1,-1,0)),(8,(1,0,0,-1,0,0)),(8,(0,0,1,0,-1,-1)),(-4,(1,0,1,-1,-1,-1)),(8,(1,0,1,-1,0,-1)),(8,(0,0,0,0,-1,0)),(-4,(1,0,1,-1,-1,-1)),(12,(1,0,1,-1,0,-1)),(12,(0,-1,-1,0,0,0))]
def typedRow107 : LPoly := [(-6,(1,-1,0,-1,0,-1)),(12,(1,1,0,-1,-1,0)),(12,(0,-1,-1,0,0,0)),(-6,(1,0,-1,-1,-1,0)),(52,(1,0,0,-1,0,0)),(52,(-1,0,-1,0,0,0))]
def SixPartition37R9QLLRaw : LPoly := (typedRow106++typedRow107)
def SixPartition37R9QLLVal : LPoly := [(88,(0,0,0,0,0,1)),(88,(0,0,0,0,1,0)),(8,(0,0,1,0,-1,-1)),(8,(0,1,0,0,-1,-1)),(24,(0,1,1,0,0,0)),(-6,(1,-1,0,-1,0,-1)),(-6,(1,0,-1,-1,-1,0)),(-40,(1,0,0,-1,-1,0)),(-40,(1,0,0,-1,0,-1)),(228,(1,0,0,-1,0,0)),(-8,(1,0,1,-1,-1,-1)),(20,(1,0,1,-1,0,-1)),(52,(1,0,1,0,0,0)),(-8,(1,1,0,-1,-1,-1)),(20,(1,1,0,-1,-1,0))]

def typedRow108 : LPoly := [(-26,(0,0,-1,-1,0,0)),(12,(0,1,-1,0,-1,0)),(12,(0,0,0,-1,0,0)),(-6,(0,1,-1,-1,-1,0)),(52,(1,0,0,-1,0,0)),(52,(-1,-1,0,0,0,0)),(-26,(0,-1,0,-1,0,0)),(12,(1,0,1,-1,0,-1)),(12,(-1,-1,0,0,0,0)),(-6,(0,-1,1,-1,0,-1)),(16,(1,0,1,-1,0,-1)),(16,(-1,-1,-1,0,0,0)),(-8,(0,-1,0,-1,0,-1)),(16,(1,0,-1,-1,0,0)),(16,(-1,0,0,0,-1,0)),(-8,(0,0,-1,-1,-1,0)),(950,(0,0,1,0,0,-1)),(84,(0,1,-1,0,-1,1)),(950,(0,1,0,0,-1,0)),(84,(0,1,1,0,-1,-1))]
def typedRow109 : LPoly := [(140,(1,0,0,-1,0,0)),(92,(1,0,1,-1,0,-1)),(120,(1,1,0,-1,-1,0)),(30,(1,1,1,-1,-1,-1)),(42,(0,-1,-1,0,1,0)),(10,(0,-1,0,0,1,-1))]
def SixPartition37R9QLRRaw : LPoly := (typedRow108++typedRow109)
def typedRow110 : LPoly := [(12,(0,0,0,1,0,0)),(950,(0,0,1,0,0,-1)),(-26,(0,0,1,1,0,0)),(-8,(0,0,1,1,1,0)),(-6,(0,1,-1,-1,-1,0)),(12,(0,1,-1,0,-1,0)),(84,(0,1,-1,0,-1,1)),(-6,(0,1,-1,1,0,1)),(950,(0,1,0,0,-1,0)),(10,(0,1,0,0,-1,1)),(-26,(0,1,0,1,0,0)),(-8,(0,1,0,1,0,1)),(84,(0,1,1,0,-1,-1)),(42,(0,1,1,0,-1,0)),(16,(1,0,-1,-1,0,0)),(192,(1,0,0,-1,0,0)),(16,(1,0,0,0,1,0)),(120,(1,0,1,-1,0,-1)),(120,(1,1,0,-1,-1,0)),(64,(1,1,0,0,0,0))]
def typedRow111 : LPoly := [(30,(1,1,1,-1,-1,-1)),(16,(1,1,1,0,0,0))]
def SixPartition37R9QLRVal : LPoly := (typedRow110++typedRow111)

def SixPartition37R9QLRaw : LPoly := SixPartition37R9QLLRaw++SixPartition37R9QLRRaw
def typedRow112 : LPoly := [(88,(0,0,0,0,0,1)),(88,(0,0,0,0,1,0)),(12,(0,0,0,1,0,0)),(8,(0,0,1,0,-1,-1)),(950,(0,0,1,0,0,-1)),(-26,(0,0,1,1,0,0)),(-8,(0,0,1,1,1,0)),(-6,(0,1,-1,-1,-1,0)),(12,(0,1,-1,0,-1,0)),(84,(0,1,-1,0,-1,1)),(-6,(0,1,-1,1,0,1)),(8,(0,1,0,0,-1,-1)),(950,(0,1,0,0,-1,0)),(10,(0,1,0,0,-1,1)),(-26,(0,1,0,1,0,0)),(-8,(0,1,0,1,0,1)),(84,(0,1,1,0,-1,-1)),(42,(0,1,1,0,-1,0)),(24,(0,1,1,0,0,0)),(-6,(1,-1,0,-1,0,-1))]
def typedRow113 : LPoly := [(-6,(1,0,-1,-1,-1,0)),(16,(1,0,-1,-1,0,0)),(-40,(1,0,0,-1,-1,0)),(-40,(1,0,0,-1,0,-1)),(420,(1,0,0,-1,0,0)),(16,(1,0,0,0,1,0)),(-8,(1,0,1,-1,-1,-1)),(140,(1,0,1,-1,0,-1)),(52,(1,0,1,0,0,0)),(-8,(1,1,0,-1,-1,-1)),(140,(1,1,0,-1,-1,0)),(64,(1,1,0,0,0,0)),(30,(1,1,1,-1,-1,-1)),(16,(1,1,1,0,0,0))]
def SixPartition37R9QLVal : LPoly := (typedRow112++typedRow113)

def typedRow114 : LPoly := [(666,(0,0,-1,0,0,0)),(144,(0,0,0,0,0,-1)),(30,(0,1,-1,0,-1,0)),(2,(0,1,0,0,-1,-1)),(74,(1,0,-1,-1,0,0)),(22,(1,1,-1,-1,-1,0)),(8,(0,-1,0,0,0,1)),(50,(0,-1,1,0,0,0)),(8,(0,0,1,0,-1,0)),(42,(0,-1,-1,0,0,1)),(666,(0,-1,0,0,0,0)),(42,(0,-1,1,0,0,-1)),(10,(0,0,-1,0,-1,1)),(144,(0,0,0,0,-1,0)),(2,(0,0,1,0,-1,-1)),(90,(1,-1,0,-1,0,0)),(22,(1,-1,1,-1,0,-1)),(26,(0,-1,-1,0,0,0)),(8,(0,-1,0,0,0,-1)),(8,(0,0,-1,0,-1,0))]
def typedRow115 : LPoly := [(16,(1,-1,-1,-1,0,0)),(2,(1,0,0,-1,-1,-1)),(2,(-1,-1,-1,0,1,1)),(66,(-1,-1,0,0,1,0)),(2,(-1,-1,1,0,1,-1)),(66,(-1,0,-1,0,0,1))]
def SixPartition37R9QRLRaw : LPoly := (typedRow114++typedRow115)
def typedRow116 : LPoly := [(144,(0,0,0,0,0,1)),(144,(0,0,0,0,1,0)),(2,(0,0,1,0,-1,-1)),(8,(0,0,1,0,-1,0)),(666,(0,0,1,0,0,0)),(10,(0,0,1,0,1,-1)),(8,(0,0,1,0,1,0)),(30,(0,1,-1,0,-1,0)),(50,(0,1,-1,0,0,0)),(42,(0,1,-1,0,0,1)),(2,(0,1,0,0,-1,-1)),(8,(0,1,0,0,0,-1)),(666,(0,1,0,0,0,0)),(8,(0,1,0,0,0,1)),(42,(0,1,1,0,0,-1)),(26,(0,1,1,0,0,0)),(16,(1,-1,-1,-1,0,0)),(90,(1,-1,0,-1,0,0)),(22,(1,-1,1,-1,0,-1)),(74,(1,0,-1,-1,0,0))]
def typedRow117 : LPoly := [(2,(1,0,0,-1,-1,-1)),(66,(1,0,1,0,0,-1)),(22,(1,1,-1,-1,-1,0)),(2,(1,1,-1,0,-1,1)),(66,(1,1,0,0,-1,0)),(2,(1,1,1,0,-1,-1))]
def SixPartition37R9QRLVal : LPoly := (typedRow116++typedRow117)

def typedRow118 : LPoly := [(652,(-1,0,0,0,0,0)),(66,(-1,0,1,0,0,-1)),(2,(-1,1,-1,0,-1,1)),(66,(-1,1,0,0,-1,0)),(2,(-1,1,1,0,-1,-1)),(80,(0,0,0,-1,0,0)),(22,(0,0,1,-1,0,-1)),(22,(0,1,0,-1,-1,0)),(2,(0,1,1,-1,-1,-1)),(8,(-1,-1,-1,0,1,0)),(116,(-1,0,-1,0,0,0)),(38,(-1,0,0,0,0,-1)),(8,(-1,1,-1,0,-1,0)),(22,(0,0,0,-1,0,-1)),(2,(0,1,0,-1,-1,-1)),(8,(-1,-1,-1,0,0,1)),(104,(-1,-1,0,0,0,0)),(8,(-1,-1,1,0,0,-1)),(22,(-1,0,0,0,-1,0)),(22,(0,0,0,-1,-1,0))]
def typedRow119 : LPoly := [(2,(0,0,1,-1,-1,-1)),(14,(-1,-1,-1,0,0,0)),(2,(-1,-1,0,0,0,-1)),(2,(-1,0,-1,0,-1,0)),(16,(0,-1,-1,-1,0,0)),(2,(0,0,0,-1,-1,-1))]
def SixPartition37R9QRRRaw : LPoly := (typedRow118++typedRow119)
def typedRow120 : LPoly := [(80,(0,0,0,1,0,0)),(22,(0,0,0,1,0,1)),(22,(0,0,0,1,1,0)),(2,(0,0,0,1,1,1)),(2,(0,0,1,-1,-1,-1)),(22,(0,0,1,-1,0,-1)),(2,(0,1,0,-1,-1,-1)),(22,(0,1,0,-1,-1,0)),(2,(0,1,1,-1,-1,-1)),(16,(0,1,1,1,0,0)),(2,(1,-1,-1,0,1,1)),(66,(1,-1,0,0,1,0)),(2,(1,-1,1,0,1,-1)),(8,(1,-1,1,0,1,0)),(66,(1,0,-1,0,0,1)),(652,(1,0,0,0,0,0)),(38,(1,0,0,0,0,1)),(22,(1,0,0,0,1,0)),(116,(1,0,1,0,0,0)),(2,(1,0,1,0,1,0))]
def typedRow121 : LPoly := [(8,(1,1,-1,0,0,1)),(104,(1,1,0,0,0,0)),(2,(1,1,0,0,0,1)),(8,(1,1,1,0,-1,0)),(8,(1,1,1,0,0,-1)),(14,(1,1,1,0,0,0))]
def SixPartition37R9QRRVal : LPoly := (typedRow120++typedRow121)

def SixPartition37R9QRRaw : LPoly := SixPartition37R9QRLRaw++SixPartition37R9QRRRaw
def typedRow122 : LPoly := [(144,(0,0,0,0,0,1)),(144,(0,0,0,0,1,0)),(80,(0,0,0,1,0,0)),(22,(0,0,0,1,0,1)),(22,(0,0,0,1,1,0)),(2,(0,0,0,1,1,1)),(2,(0,0,1,-1,-1,-1)),(22,(0,0,1,-1,0,-1)),(2,(0,0,1,0,-1,-1)),(8,(0,0,1,0,-1,0)),(666,(0,0,1,0,0,0)),(10,(0,0,1,0,1,-1)),(8,(0,0,1,0,1,0)),(30,(0,1,-1,0,-1,0)),(50,(0,1,-1,0,0,0)),(42,(0,1,-1,0,0,1)),(2,(0,1,0,-1,-1,-1)),(22,(0,1,0,-1,-1,0)),(2,(0,1,0,0,-1,-1)),(8,(0,1,0,0,0,-1))]
def typedRow123 : LPoly := [(666,(0,1,0,0,0,0)),(8,(0,1,0,0,0,1)),(2,(0,1,1,-1,-1,-1)),(42,(0,1,1,0,0,-1)),(26,(0,1,1,0,0,0)),(16,(0,1,1,1,0,0)),(16,(1,-1,-1,-1,0,0)),(2,(1,-1,-1,0,1,1)),(90,(1,-1,0,-1,0,0)),(66,(1,-1,0,0,1,0)),(22,(1,-1,1,-1,0,-1)),(2,(1,-1,1,0,1,-1)),(8,(1,-1,1,0,1,0)),(74,(1,0,-1,-1,0,0)),(66,(1,0,-1,0,0,1)),(2,(1,0,0,-1,-1,-1)),(652,(1,0,0,0,0,0)),(38,(1,0,0,0,0,1)),(22,(1,0,0,0,1,0)),(66,(1,0,1,0,0,-1))]
def typedRow124 : LPoly := [(116,(1,0,1,0,0,0)),(2,(1,0,1,0,1,0)),(22,(1,1,-1,-1,-1,0)),(2,(1,1,-1,0,-1,1)),(8,(1,1,-1,0,0,1)),(66,(1,1,0,0,-1,0)),(104,(1,1,0,0,0,0)),(2,(1,1,0,0,0,1)),(2,(1,1,1,0,-1,-1)),(8,(1,1,1,0,-1,0)),(8,(1,1,1,0,0,-1)),(14,(1,1,1,0,0,0))]
def SixPartition37R9QRVal : LPoly := (typedRow122++(typedRow123++typedRow124))

def SixPartition37R9QRaw : LPoly := SixPartition37R9QLRaw++SixPartition37R9QRRaw
def typedRow125 : LPoly := [(232,(0,0,0,0,0,1)),(232,(0,0,0,0,1,0)),(92,(0,0,0,1,0,0)),(22,(0,0,0,1,0,1)),(22,(0,0,0,1,1,0)),(2,(0,0,0,1,1,1)),(2,(0,0,1,-1,-1,-1)),(22,(0,0,1,-1,0,-1)),(10,(0,0,1,0,-1,-1)),(8,(0,0,1,0,-1,0)),(950,(0,0,1,0,0,-1)),(666,(0,0,1,0,0,0)),(10,(0,0,1,0,1,-1)),(8,(0,0,1,0,1,0)),(-26,(0,0,1,1,0,0)),(-8,(0,0,1,1,1,0)),(-6,(0,1,-1,-1,-1,0)),(42,(0,1,-1,0,-1,0)),(84,(0,1,-1,0,-1,1)),(50,(0,1,-1,0,0,0))]
def typedRow126 : LPoly := [(42,(0,1,-1,0,0,1)),(-6,(0,1,-1,1,0,1)),(2,(0,1,0,-1,-1,-1)),(22,(0,1,0,-1,-1,0)),(10,(0,1,0,0,-1,-1)),(950,(0,1,0,0,-1,0)),(10,(0,1,0,0,-1,1)),(8,(0,1,0,0,0,-1)),(666,(0,1,0,0,0,0)),(8,(0,1,0,0,0,1)),(-26,(0,1,0,1,0,0)),(-8,(0,1,0,1,0,1)),(2,(0,1,1,-1,-1,-1)),(84,(0,1,1,0,-1,-1)),(42,(0,1,1,0,-1,0)),(42,(0,1,1,0,0,-1)),(50,(0,1,1,0,0,0)),(16,(0,1,1,1,0,0)),(16,(1,-1,-1,-1,0,0)),(2,(1,-1,-1,0,1,1))]
def typedRow127 : LPoly := [(-6,(1,-1,0,-1,0,-1)),(90,(1,-1,0,-1,0,0)),(66,(1,-1,0,0,1,0)),(22,(1,-1,1,-1,0,-1)),(2,(1,-1,1,0,1,-1)),(8,(1,-1,1,0,1,0)),(-6,(1,0,-1,-1,-1,0)),(90,(1,0,-1,-1,0,0)),(66,(1,0,-1,0,0,1)),(2,(1,0,0,-1,-1,-1)),(-40,(1,0,0,-1,-1,0)),(-40,(1,0,0,-1,0,-1)),(420,(1,0,0,-1,0,0)),(652,(1,0,0,0,0,0)),(38,(1,0,0,0,0,1)),(38,(1,0,0,0,1,0)),(-8,(1,0,1,-1,-1,-1)),(140,(1,0,1,-1,0,-1)),(66,(1,0,1,0,0,-1)),(168,(1,0,1,0,0,0))]
def typedRow128 : LPoly := [(2,(1,0,1,0,1,0)),(22,(1,1,-1,-1,-1,0)),(2,(1,1,-1,0,-1,1)),(8,(1,1,-1,0,0,1)),(-8,(1,1,0,-1,-1,-1)),(140,(1,1,0,-1,-1,0)),(66,(1,1,0,0,-1,0)),(168,(1,1,0,0,0,0)),(2,(1,1,0,0,0,1)),(30,(1,1,1,-1,-1,-1)),(2,(1,1,1,0,-1,-1)),(8,(1,1,1,0,-1,0)),(8,(1,1,1,0,0,-1)),(30,(1,1,1,0,0,0))]
def SixPartition37R9QVal : LPoly := ((typedRow125++typedRow126)++(typedRow127++typedRow128))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition37R9PLLLEq : normGapFuel 146 SixPartition37R9PLLLRaw = SixPartition37R9PLLLVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition37R9PLLREq : normGapFuel 146 SixPartition37R9PLLRRaw = SixPartition37R9PLLRVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition37R9PLLEq : normGapFuel 147 SixPartition37R9PLLRaw = SixPartition37R9PLLVal := by
  change addLP (normGapFuel 146 SixPartition37R9PLLLRaw) (normGapFuel 146 SixPartition37R9PLLRRaw) = SixPartition37R9PLLVal
  rw [SixPartition37R9PLLLEq,SixPartition37R9PLLREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition37R9PLRLEq : normGapFuel 146 SixPartition37R9PLRLRaw = SixPartition37R9PLRLVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition37R9PLRREq : normGapFuel 146 SixPartition37R9PLRRRaw = SixPartition37R9PLRRVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition37R9PLREq : normGapFuel 147 SixPartition37R9PLRRaw = SixPartition37R9PLRVal := by
  change addLP (normGapFuel 146 SixPartition37R9PLRLRaw) (normGapFuel 146 SixPartition37R9PLRRRaw) = SixPartition37R9PLRVal
  rw [SixPartition37R9PLRLEq,SixPartition37R9PLRREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition37R9PLEq : normGapFuel 148 SixPartition37R9PLRaw = SixPartition37R9PLVal := by
  change addLP (normGapFuel 147 SixPartition37R9PLLRaw) (normGapFuel 147 SixPartition37R9PLRRaw) = SixPartition37R9PLVal
  rw [SixPartition37R9PLLEq,SixPartition37R9PLREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition37R9PRLLEq : normGapFuel 146 SixPartition37R9PRLLRaw = SixPartition37R9PRLLVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition37R9PRLREq : normGapFuel 146 SixPartition37R9PRLRRaw = SixPartition37R9PRLRVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition37R9PRLEq : normGapFuel 147 SixPartition37R9PRLRaw = SixPartition37R9PRLVal := by
  change addLP (normGapFuel 146 SixPartition37R9PRLLRaw) (normGapFuel 146 SixPartition37R9PRLRRaw) = SixPartition37R9PRLVal
  rw [SixPartition37R9PRLLEq,SixPartition37R9PRLREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition37R9PRRLEq : normGapFuel 146 SixPartition37R9PRRLRaw = SixPartition37R9PRRLVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition37R9PRRREq : normGapFuel 146 SixPartition37R9PRRRRaw = SixPartition37R9PRRRVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition37R9PRREq : normGapFuel 147 SixPartition37R9PRRRaw = SixPartition37R9PRRVal := by
  change addLP (normGapFuel 146 SixPartition37R9PRRLRaw) (normGapFuel 146 SixPartition37R9PRRRRaw) = SixPartition37R9PRRVal
  rw [SixPartition37R9PRRLEq,SixPartition37R9PRRREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition37R9PREq : normGapFuel 148 SixPartition37R9PRRaw = SixPartition37R9PRVal := by
  change addLP (normGapFuel 147 SixPartition37R9PRLRaw) (normGapFuel 147 SixPartition37R9PRRRaw) = SixPartition37R9PRVal
  rw [SixPartition37R9PRLEq,SixPartition37R9PRREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition37R9PEq : normGapFuel 149 SixPartition37R9PRaw = SixPartition37R9PVal := by
  change addLP (normGapFuel 148 SixPartition37R9PLRaw) (normGapFuel 148 SixPartition37R9PRRaw) = SixPartition37R9PVal
  rw [SixPartition37R9PLEq,SixPartition37R9PREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition37R9QLLEq : normGapFuel 102 SixPartition37R9QLLRaw = SixPartition37R9QLLVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition37R9QLREq : normGapFuel 102 SixPartition37R9QLRRaw = SixPartition37R9QLRVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition37R9QLEq : normGapFuel 103 SixPartition37R9QLRaw = SixPartition37R9QLVal := by
  change addLP (normGapFuel 102 SixPartition37R9QLLRaw) (normGapFuel 102 SixPartition37R9QLRRaw) = SixPartition37R9QLVal
  rw [SixPartition37R9QLLEq,SixPartition37R9QLREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition37R9QRLEq : normGapFuel 102 SixPartition37R9QRLRaw = SixPartition37R9QRLVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition37R9QRREq : normGapFuel 102 SixPartition37R9QRRRaw = SixPartition37R9QRRVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition37R9QREq : normGapFuel 103 SixPartition37R9QRRaw = SixPartition37R9QRVal := by
  change addLP (normGapFuel 102 SixPartition37R9QRLRaw) (normGapFuel 102 SixPartition37R9QRRRaw) = SixPartition37R9QRVal
  rw [SixPartition37R9QRLEq,SixPartition37R9QRREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition37R9QEq : normGapFuel 104 SixPartition37R9QRaw = SixPartition37R9QVal := by
  change addLP (normGapFuel 103 SixPartition37R9QLRaw) (normGapFuel 103 SixPartition37R9QRRaw) = SixPartition37R9QVal
  rw [SixPartition37R9QLEq,SixPartition37R9QREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixGap37CompRow9 : normGapLP SixGap37Row9=normGapLP (compLP SixGap37CertRow9.1 SixGap37CertRow9.2) := by
  change normGapFuel 149 SixPartition37R9PRaw=normGapFuel 104 SixPartition37R9QRaw
  rw [SixPartition37R9PEq,SixPartition37R9QEq]
  rfl

def typedRow129 : LPoly := [(10,(-1,-1,-1,0,0,0)),(4,(-1,-1,-1,0,0,1)),(4,(-1,-1,-1,0,1,0)),(2,(-1,-1,-1,0,1,1)),(10,(-1,-1,-1,1,1,1)),(3,(-1,-1,0,0,0,-1)),(26,(-1,-1,0,0,0,0)),(1,(-1,-1,0,0,1,-1)),(16,(-1,-1,0,0,1,0)),(21,(-1,-1,0,1,1,0)),(-3,(-1,-1,0,1,1,1)),(4,(-1,-1,1,0,0,-1)),(2,(-1,-1,1,0,1,-1)),(6,(-1,-1,1,1,1,0)),(3,(-1,0,-1,0,-1,0)),(1,(-1,0,-1,0,-1,1)),(26,(-1,0,-1,0,0,0)),(16,(-1,0,-1,0,0,1)),(21,(-1,0,-1,1,0,1)),(-3,(-1,0,-1,1,1,1))]
def typedRow130 : LPoly := [(14,(-1,0,0,0,-1,0)),(14,(-1,0,0,0,0,-1)),(65,(-1,0,0,0,0,0)),(36,(-1,0,0,1,0,0)),(-5,(-1,0,0,1,0,1)),(-5,(-1,0,0,1,1,0)),(1,(-1,0,0,1,1,1)),(1,(-1,0,1,0,-1,-1)),(16,(-1,0,1,0,0,-1)),(10,(-1,0,1,1,0,0)),(-2,(-1,0,1,1,1,0)),(4,(-1,1,-1,0,-1,0)),(2,(-1,1,-1,0,-1,1)),(6,(-1,1,-1,1,0,1)),(1,(-1,1,0,0,-1,-1)),(16,(-1,1,0,0,-1,0)),(10,(-1,1,0,1,0,0)),(-2,(-1,1,0,1,0,1)),(2,(-1,1,1,0,-1,-1)),(4,(-1,1,1,1,0,0))]
def typedRow131 : LPoly := [(4,(0,-1,-1,-1,0,0)),(11,(0,-1,-1,0,0,0)),(8,(0,-1,-1,0,0,1)),(8,(0,-1,-1,0,1,0)),(20,(0,-1,-1,0,1,1)),(2,(0,-1,-1,1,1,1)),(-4,(0,-1,0,-1,0,-1)),(-2,(0,-1,0,-1,0,0)),(4,(0,-1,0,0,0,-1)),(65,(0,-1,0,0,0,0)),(4,(0,-1,0,0,0,1)),(5,(0,-1,0,0,1,-1)),(99,(0,-1,0,0,1,0)),(5,(0,-1,0,0,1,1)),(7,(0,-1,0,1,1,0)),(2,(0,-1,0,1,1,1)),(-2,(0,-1,1,-1,0,-1)),(8,(0,-1,1,0,0,-1)),(11,(0,-1,1,0,0,0)),(20,(0,-1,1,0,1,-1))]
def typedRow132 : LPoly := [(8,(0,-1,1,0,1,0)),(-2,(0,-1,1,1,1,0)),(-4,(0,0,-1,-1,-1,0)),(-2,(0,0,-1,-1,0,0)),(4,(0,0,-1,0,-1,0)),(5,(0,0,-1,0,-1,1)),(65,(0,0,-1,0,0,0)),(99,(0,0,-1,0,0,1)),(4,(0,0,-1,0,1,0)),(5,(0,0,-1,0,1,1)),(7,(0,0,-1,1,0,1)),(2,(0,0,-1,1,1,1)),(3,(0,0,0,-1,-1,-1)),(7,(0,0,0,-1,-1,0)),(7,(0,0,0,-1,0,-1)),(12,(0,0,0,-1,0,0)),(1,(0,0,0,0,-1,-1)),(40,(0,0,0,0,-1,0)),(1,(0,0,0,0,-1,1)),(40,(0,0,0,0,0,-1))]
def typedRow133 : LPoly := [(490,(0,0,0,0,0,0)),(40,(0,0,0,0,0,1)),(1,(0,0,0,0,1,-1)),(40,(0,0,0,0,1,0)),(1,(0,0,0,0,1,1)),(12,(0,0,0,1,0,0)),(7,(0,0,0,1,0,1)),(7,(0,0,0,1,1,0)),(3,(0,0,0,1,1,1)),(2,(0,0,1,-1,-1,-1)),(7,(0,0,1,-1,0,-1)),(5,(0,0,1,0,-1,-1)),(4,(0,0,1,0,-1,0)),(99,(0,0,1,0,0,-1)),(65,(0,0,1,0,0,0)),(5,(0,0,1,0,1,-1)),(4,(0,0,1,0,1,0)),(-2,(0,0,1,1,0,0)),(-4,(0,0,1,1,1,0)),(-2,(0,1,-1,-1,-1,0))]
def typedRow134 : LPoly := [(8,(0,1,-1,0,-1,0)),(20,(0,1,-1,0,-1,1)),(11,(0,1,-1,0,0,0)),(8,(0,1,-1,0,0,1)),(-2,(0,1,-1,1,0,1)),(2,(0,1,0,-1,-1,-1)),(7,(0,1,0,-1,-1,0)),(5,(0,1,0,0,-1,-1)),(99,(0,1,0,0,-1,0)),(5,(0,1,0,0,-1,1)),(4,(0,1,0,0,0,-1)),(65,(0,1,0,0,0,0)),(4,(0,1,0,0,0,1)),(-2,(0,1,0,1,0,0)),(-4,(0,1,0,1,0,1)),(2,(0,1,1,-1,-1,-1)),(20,(0,1,1,0,-1,-1)),(8,(0,1,1,0,-1,0)),(8,(0,1,1,0,0,-1)),(11,(0,1,1,0,0,0))]
def typedRow135 : LPoly := [(4,(0,1,1,1,0,0)),(4,(1,-1,-1,-1,0,0)),(2,(1,-1,-1,0,1,1)),(-2,(1,-1,0,-1,0,-1)),(10,(1,-1,0,-1,0,0)),(16,(1,-1,0,0,1,0)),(1,(1,-1,0,0,1,1)),(6,(1,-1,1,-1,0,-1)),(2,(1,-1,1,0,1,-1)),(4,(1,-1,1,0,1,0)),(-2,(1,0,-1,-1,-1,0)),(10,(1,0,-1,-1,0,0)),(16,(1,0,-1,0,0,1)),(1,(1,0,-1,0,1,1)),(1,(1,0,0,-1,-1,-1)),(-5,(1,0,0,-1,-1,0)),(-5,(1,0,0,-1,0,-1)),(36,(1,0,0,-1,0,0)),(65,(1,0,0,0,0,0)),(14,(1,0,0,0,0,1))]
def typedRow136 : LPoly := [(14,(1,0,0,0,1,0)),(-3,(1,0,1,-1,-1,-1)),(21,(1,0,1,-1,0,-1)),(16,(1,0,1,0,0,-1)),(26,(1,0,1,0,0,0)),(1,(1,0,1,0,1,-1)),(3,(1,0,1,0,1,0)),(6,(1,1,-1,-1,-1,0)),(2,(1,1,-1,0,-1,1)),(4,(1,1,-1,0,0,1)),(-3,(1,1,0,-1,-1,-1)),(21,(1,1,0,-1,-1,0)),(16,(1,1,0,0,-1,0)),(1,(1,1,0,0,-1,1)),(26,(1,1,0,0,0,0)),(3,(1,1,0,0,0,1)),(10,(1,1,1,-1,-1,-1)),(2,(1,1,1,0,-1,-1)),(4,(1,1,1,0,-1,0)),(4,(1,1,1,0,0,-1))]
def typedRow137 : LPoly := [(10,(1,1,1,0,0,0))]
def SixGap37Row10 : LPoly := (((typedRow129++typedRow130)++(typedRow131++typedRow132))++((typedRow133++typedRow134)++(typedRow135++(typedRow136++typedRow137))))
def typedRow138 : Residual := [(198,(0,0,1,0,0,-1)),(40,(0,1,-1,0,-1,1)),(198,(0,1,0,0,-1,0)),(40,(0,1,1,0,-1,-1)),(32,(1,0,0,-1,0,0)),(6,(1,0,1,-1,0,-1)),(10,(1,1,0,-1,-1,0)),(20,(1,1,1,-1,-1,-1)),(16,(0,-1,-1,0,1,0)),(10,(0,-1,0,0,1,-1)),(122,(0,0,-1,0,0,0)),(48,(0,0,0,0,0,-1)),(16,(0,1,-1,0,-1,0)),(10,(0,1,0,0,-1,-1)),(8,(1,0,-1,-1,0,0)),(12,(1,1,-1,-1,-1,0)),(8,(0,-1,0,0,0,1)),(22,(0,-1,1,0,0,0)),(2,(0,0,0,0,-1,1)),(8,(0,0,1,0,-1,0))]
def typedRow139 : Residual := [(16,(0,-1,-1,0,0,1)),(94,(0,-1,0,0,0,0)),(16,(0,-1,1,0,0,-1)),(10,(0,0,-1,0,-1,1)),(68,(0,0,0,0,-1,0)),(10,(0,0,1,0,-1,-1)),(20,(1,-1,0,-1,0,0)),(12,(1,-1,1,-1,0,-1)),(14,(0,-1,-1,0,0,0)),(8,(0,-1,0,0,0,-1)),(2,(0,0,0,0,-1,-1)),(8,(1,-1,-1,-1,0,0)),(2,(1,0,0,-1,-1,-1)),(4,(-1,-1,-1,0,1,1)),(32,(-1,-1,0,0,1,0)),(4,(-1,-1,1,0,1,-1)),(32,(-1,0,-1,0,0,1)),(130,(-1,0,0,0,0,0)),(32,(-1,0,1,0,0,-1)),(4,(-1,1,-1,0,-1,1))]
def typedRow140 : Residual := [(32,(-1,1,0,0,-1,0)),(4,(-1,1,1,0,-1,-1)),(16,(0,0,0,-1,0,0)),(6,(0,0,1,-1,0,-1)),(6,(0,1,0,-1,-1,0)),(4,(0,1,1,-1,-1,-1)),(8,(-1,-1,-1,0,1,0)),(2,(-1,-1,0,0,1,-1)),(44,(-1,0,-1,0,0,0)),(28,(-1,0,0,0,0,-1)),(8,(-1,1,-1,0,-1,0)),(2,(-1,1,0,0,-1,-1)),(14,(0,0,0,-1,0,-1)),(4,(0,1,0,-1,-1,-1)),(8,(-1,-1,-1,0,0,1)),(52,(-1,-1,0,0,0,0)),(8,(-1,-1,1,0,0,-1)),(2,(-1,0,-1,0,-1,1)),(16,(-1,0,0,0,-1,0)),(2,(-1,0,1,0,-1,-1))]
def typedRow141 : Residual := [(14,(0,0,0,-1,-1,0)),(4,(0,0,1,-1,-1,-1)),(4,(-1,-1,-1,0,0,0)),(6,(-1,-1,0,0,0,-1)),(2,(-1,0,-1,0,-1,0)),(8,(0,-1,-1,-1,0,0)),(6,(0,0,0,-1,-1,-1))]
def SixGap37CertRow10 : CertRow := ([(10,(1,0,0,-1,0,0),(0,0,0,0,0,-1)),(6,(1,1,0,-1,-1,0),(0,0,0,0,0,-1)),(10,(1,1,0,-1,-1,0),(0,-1,0,0,0,0)),(6,(1,0,1,-1,0,-1),(0,0,0,0,-1,0)),(4,(1,0,1,-1,0,-1),(0,-1,-1,0,0,0)),(4,(1,0,0,-1,0,0),(0,0,-1,0,-1,0)),(4,(1,0,0,-1,0,0),(-1,0,-1,0,0,0)),(4,(0,0,-1,0,0,0),(0,1,0,-1,-1,0)),(4,(0,-1,0,0,0,0),(0,0,0,-1,0,0)),(4,(0,-1,0,0,0,0),(0,0,1,-1,0,-1)),(8,(1,0,1,-1,0,-1),(-1,-1,-1,0,0,0)),(2,(1,0,0,-1,0,0),(-1,0,-1,0,-1,0)),(6,(1,0,-1,-1,0,0),(-1,0,0,0,-1,0))],((typedRow138++typedRow139)++(typedRow140++typedRow141)))
def SixPartition37R10PLLLRaw : LPoly := [(10,(-1,-1,-1,0,0,0)),(4,(-1,-1,-1,0,0,1)),(4,(-1,-1,-1,0,1,0)),(2,(-1,-1,-1,0,1,1)),(10,(-1,-1,-1,1,1,1)),(3,(-1,-1,0,0,0,-1)),(26,(-1,-1,0,0,0,0)),(1,(-1,-1,0,0,1,-1)),(16,(-1,-1,0,0,1,0)),(21,(-1,-1,0,1,1,0)),(-3,(-1,-1,0,1,1,1)),(4,(-1,-1,1,0,0,-1)),(2,(-1,-1,1,0,1,-1)),(6,(-1,-1,1,1,1,0)),(3,(-1,0,-1,0,-1,0)),(1,(-1,0,-1,0,-1,1)),(26,(-1,0,-1,0,0,0)),(16,(-1,0,-1,0,0,1)),(21,(-1,0,-1,1,0,1)),(-3,(-1,0,-1,1,1,1))]
def SixPartition37R10PLLLVal : LPoly := [(-3,(1,0,1,-1,-1,-1)),(21,(1,0,1,-1,0,-1)),(16,(1,0,1,0,0,-1)),(26,(1,0,1,0,0,0)),(1,(1,0,1,0,1,-1)),(3,(1,0,1,0,1,0)),(6,(1,1,-1,-1,-1,0)),(2,(1,1,-1,0,-1,1)),(4,(1,1,-1,0,0,1)),(-3,(1,1,0,-1,-1,-1)),(21,(1,1,0,-1,-1,0)),(16,(1,1,0,0,-1,0)),(1,(1,1,0,0,-1,1)),(26,(1,1,0,0,0,0)),(3,(1,1,0,0,0,1)),(10,(1,1,1,-1,-1,-1)),(2,(1,1,1,0,-1,-1)),(4,(1,1,1,0,-1,0)),(4,(1,1,1,0,0,-1)),(10,(1,1,1,0,0,0))]

def SixPartition37R10PLLRRaw : LPoly := [(14,(-1,0,0,0,-1,0)),(14,(-1,0,0,0,0,-1)),(65,(-1,0,0,0,0,0)),(36,(-1,0,0,1,0,0)),(-5,(-1,0,0,1,0,1)),(-5,(-1,0,0,1,1,0)),(1,(-1,0,0,1,1,1)),(1,(-1,0,1,0,-1,-1)),(16,(-1,0,1,0,0,-1)),(10,(-1,0,1,1,0,0)),(-2,(-1,0,1,1,1,0)),(4,(-1,1,-1,0,-1,0)),(2,(-1,1,-1,0,-1,1)),(6,(-1,1,-1,1,0,1)),(1,(-1,1,0,0,-1,-1)),(16,(-1,1,0,0,-1,0)),(10,(-1,1,0,1,0,0)),(-2,(-1,1,0,1,0,1)),(2,(-1,1,1,0,-1,-1)),(4,(-1,1,1,1,0,0))]
def SixPartition37R10PLLRVal : LPoly := [(4,(1,-1,-1,-1,0,0)),(2,(1,-1,-1,0,1,1)),(-2,(1,-1,0,-1,0,-1)),(10,(1,-1,0,-1,0,0)),(16,(1,-1,0,0,1,0)),(1,(1,-1,0,0,1,1)),(6,(1,-1,1,-1,0,-1)),(2,(1,-1,1,0,1,-1)),(4,(1,-1,1,0,1,0)),(-2,(1,0,-1,-1,-1,0)),(10,(1,0,-1,-1,0,0)),(16,(1,0,-1,0,0,1)),(1,(1,0,-1,0,1,1)),(1,(1,0,0,-1,-1,-1)),(-5,(1,0,0,-1,-1,0)),(-5,(1,0,0,-1,0,-1)),(36,(1,0,0,-1,0,0)),(65,(1,0,0,0,0,0)),(14,(1,0,0,0,0,1)),(14,(1,0,0,0,1,0))]

def SixPartition37R10PLLRaw : LPoly := SixPartition37R10PLLLRaw++SixPartition37R10PLLRRaw
def typedRow142 : LPoly := [(4,(1,-1,-1,-1,0,0)),(2,(1,-1,-1,0,1,1)),(-2,(1,-1,0,-1,0,-1)),(10,(1,-1,0,-1,0,0)),(16,(1,-1,0,0,1,0)),(1,(1,-1,0,0,1,1)),(6,(1,-1,1,-1,0,-1)),(2,(1,-1,1,0,1,-1)),(4,(1,-1,1,0,1,0)),(-2,(1,0,-1,-1,-1,0)),(10,(1,0,-1,-1,0,0)),(16,(1,0,-1,0,0,1)),(1,(1,0,-1,0,1,1)),(1,(1,0,0,-1,-1,-1)),(-5,(1,0,0,-1,-1,0)),(-5,(1,0,0,-1,0,-1)),(36,(1,0,0,-1,0,0)),(65,(1,0,0,0,0,0)),(14,(1,0,0,0,0,1)),(14,(1,0,0,0,1,0))]
def typedRow143 : LPoly := [(-3,(1,0,1,-1,-1,-1)),(21,(1,0,1,-1,0,-1)),(16,(1,0,1,0,0,-1)),(26,(1,0,1,0,0,0)),(1,(1,0,1,0,1,-1)),(3,(1,0,1,0,1,0)),(6,(1,1,-1,-1,-1,0)),(2,(1,1,-1,0,-1,1)),(4,(1,1,-1,0,0,1)),(-3,(1,1,0,-1,-1,-1)),(21,(1,1,0,-1,-1,0)),(16,(1,1,0,0,-1,0)),(1,(1,1,0,0,-1,1)),(26,(1,1,0,0,0,0)),(3,(1,1,0,0,0,1)),(10,(1,1,1,-1,-1,-1)),(2,(1,1,1,0,-1,-1)),(4,(1,1,1,0,-1,0)),(4,(1,1,1,0,0,-1)),(10,(1,1,1,0,0,0))]
def SixPartition37R10PLLVal : LPoly := (typedRow142++typedRow143)

def SixPartition37R10PLRLRaw : LPoly := [(4,(0,-1,-1,-1,0,0)),(11,(0,-1,-1,0,0,0)),(8,(0,-1,-1,0,0,1)),(8,(0,-1,-1,0,1,0)),(20,(0,-1,-1,0,1,1)),(2,(0,-1,-1,1,1,1)),(-4,(0,-1,0,-1,0,-1)),(-2,(0,-1,0,-1,0,0)),(4,(0,-1,0,0,0,-1)),(65,(0,-1,0,0,0,0)),(4,(0,-1,0,0,0,1)),(5,(0,-1,0,0,1,-1)),(99,(0,-1,0,0,1,0)),(5,(0,-1,0,0,1,1)),(7,(0,-1,0,1,1,0)),(2,(0,-1,0,1,1,1)),(-2,(0,-1,1,-1,0,-1)),(8,(0,-1,1,0,0,-1)),(11,(0,-1,1,0,0,0)),(20,(0,-1,1,0,1,-1))]
def SixPartition37R10PLRLVal : LPoly := [(20,(0,1,-1,0,-1,1)),(11,(0,1,-1,0,0,0)),(8,(0,1,-1,0,0,1)),(-2,(0,1,-1,1,0,1)),(2,(0,1,0,-1,-1,-1)),(7,(0,1,0,-1,-1,0)),(5,(0,1,0,0,-1,-1)),(99,(0,1,0,0,-1,0)),(5,(0,1,0,0,-1,1)),(4,(0,1,0,0,0,-1)),(65,(0,1,0,0,0,0)),(4,(0,1,0,0,0,1)),(-2,(0,1,0,1,0,0)),(-4,(0,1,0,1,0,1)),(2,(0,1,1,-1,-1,-1)),(20,(0,1,1,0,-1,-1)),(8,(0,1,1,0,-1,0)),(8,(0,1,1,0,0,-1)),(11,(0,1,1,0,0,0)),(4,(0,1,1,1,0,0))]

def SixPartition37R10PLRRRaw : LPoly := [(8,(0,-1,1,0,1,0)),(-2,(0,-1,1,1,1,0)),(-4,(0,0,-1,-1,-1,0)),(-2,(0,0,-1,-1,0,0)),(4,(0,0,-1,0,-1,0)),(5,(0,0,-1,0,-1,1)),(65,(0,0,-1,0,0,0)),(99,(0,0,-1,0,0,1)),(4,(0,0,-1,0,1,0)),(5,(0,0,-1,0,1,1)),(7,(0,0,-1,1,0,1)),(2,(0,0,-1,1,1,1)),(3,(0,0,0,-1,-1,-1)),(7,(0,0,0,-1,-1,0)),(7,(0,0,0,-1,0,-1)),(12,(0,0,0,-1,0,0)),(1,(0,0,0,0,-1,-1)),(40,(0,0,0,0,-1,0)),(1,(0,0,0,0,-1,1)),(40,(0,0,0,0,0,-1))]
def SixPartition37R10PLRRVal : LPoly := [(40,(0,0,0,0,0,1)),(1,(0,0,0,0,1,-1)),(40,(0,0,0,0,1,0)),(1,(0,0,0,0,1,1)),(12,(0,0,0,1,0,0)),(7,(0,0,0,1,0,1)),(7,(0,0,0,1,1,0)),(3,(0,0,0,1,1,1)),(2,(0,0,1,-1,-1,-1)),(7,(0,0,1,-1,0,-1)),(5,(0,0,1,0,-1,-1)),(4,(0,0,1,0,-1,0)),(99,(0,0,1,0,0,-1)),(65,(0,0,1,0,0,0)),(5,(0,0,1,0,1,-1)),(4,(0,0,1,0,1,0)),(-2,(0,0,1,1,0,0)),(-4,(0,0,1,1,1,0)),(-2,(0,1,-1,-1,-1,0)),(8,(0,1,-1,0,-1,0))]

def SixPartition37R10PLRRaw : LPoly := SixPartition37R10PLRLRaw++SixPartition37R10PLRRRaw
def typedRow144 : LPoly := [(40,(0,0,0,0,0,1)),(1,(0,0,0,0,1,-1)),(40,(0,0,0,0,1,0)),(1,(0,0,0,0,1,1)),(12,(0,0,0,1,0,0)),(7,(0,0,0,1,0,1)),(7,(0,0,0,1,1,0)),(3,(0,0,0,1,1,1)),(2,(0,0,1,-1,-1,-1)),(7,(0,0,1,-1,0,-1)),(5,(0,0,1,0,-1,-1)),(4,(0,0,1,0,-1,0)),(99,(0,0,1,0,0,-1)),(65,(0,0,1,0,0,0)),(5,(0,0,1,0,1,-1)),(4,(0,0,1,0,1,0)),(-2,(0,0,1,1,0,0)),(-4,(0,0,1,1,1,0)),(-2,(0,1,-1,-1,-1,0)),(8,(0,1,-1,0,-1,0))]
def typedRow145 : LPoly := [(20,(0,1,-1,0,-1,1)),(11,(0,1,-1,0,0,0)),(8,(0,1,-1,0,0,1)),(-2,(0,1,-1,1,0,1)),(2,(0,1,0,-1,-1,-1)),(7,(0,1,0,-1,-1,0)),(5,(0,1,0,0,-1,-1)),(99,(0,1,0,0,-1,0)),(5,(0,1,0,0,-1,1)),(4,(0,1,0,0,0,-1)),(65,(0,1,0,0,0,0)),(4,(0,1,0,0,0,1)),(-2,(0,1,0,1,0,0)),(-4,(0,1,0,1,0,1)),(2,(0,1,1,-1,-1,-1)),(20,(0,1,1,0,-1,-1)),(8,(0,1,1,0,-1,0)),(8,(0,1,1,0,0,-1)),(11,(0,1,1,0,0,0)),(4,(0,1,1,1,0,0))]
def SixPartition37R10PLRVal : LPoly := (typedRow144++typedRow145)

def SixPartition37R10PLRaw : LPoly := SixPartition37R10PLLRaw++SixPartition37R10PLRRaw
def typedRow146 : LPoly := [(40,(0,0,0,0,0,1)),(1,(0,0,0,0,1,-1)),(40,(0,0,0,0,1,0)),(1,(0,0,0,0,1,1)),(12,(0,0,0,1,0,0)),(7,(0,0,0,1,0,1)),(7,(0,0,0,1,1,0)),(3,(0,0,0,1,1,1)),(2,(0,0,1,-1,-1,-1)),(7,(0,0,1,-1,0,-1)),(5,(0,0,1,0,-1,-1)),(4,(0,0,1,0,-1,0)),(99,(0,0,1,0,0,-1)),(65,(0,0,1,0,0,0)),(5,(0,0,1,0,1,-1)),(4,(0,0,1,0,1,0)),(-2,(0,0,1,1,0,0)),(-4,(0,0,1,1,1,0)),(-2,(0,1,-1,-1,-1,0)),(8,(0,1,-1,0,-1,0))]
def typedRow147 : LPoly := [(20,(0,1,-1,0,-1,1)),(11,(0,1,-1,0,0,0)),(8,(0,1,-1,0,0,1)),(-2,(0,1,-1,1,0,1)),(2,(0,1,0,-1,-1,-1)),(7,(0,1,0,-1,-1,0)),(5,(0,1,0,0,-1,-1)),(99,(0,1,0,0,-1,0)),(5,(0,1,0,0,-1,1)),(4,(0,1,0,0,0,-1)),(65,(0,1,0,0,0,0)),(4,(0,1,0,0,0,1)),(-2,(0,1,0,1,0,0)),(-4,(0,1,0,1,0,1)),(2,(0,1,1,-1,-1,-1)),(20,(0,1,1,0,-1,-1)),(8,(0,1,1,0,-1,0)),(8,(0,1,1,0,0,-1)),(11,(0,1,1,0,0,0)),(4,(0,1,1,1,0,0))]
def typedRow148 : LPoly := [(4,(1,-1,-1,-1,0,0)),(2,(1,-1,-1,0,1,1)),(-2,(1,-1,0,-1,0,-1)),(10,(1,-1,0,-1,0,0)),(16,(1,-1,0,0,1,0)),(1,(1,-1,0,0,1,1)),(6,(1,-1,1,-1,0,-1)),(2,(1,-1,1,0,1,-1)),(4,(1,-1,1,0,1,0)),(-2,(1,0,-1,-1,-1,0)),(10,(1,0,-1,-1,0,0)),(16,(1,0,-1,0,0,1)),(1,(1,0,-1,0,1,1)),(1,(1,0,0,-1,-1,-1)),(-5,(1,0,0,-1,-1,0)),(-5,(1,0,0,-1,0,-1)),(36,(1,0,0,-1,0,0)),(65,(1,0,0,0,0,0)),(14,(1,0,0,0,0,1)),(14,(1,0,0,0,1,0))]
def typedRow149 : LPoly := [(-3,(1,0,1,-1,-1,-1)),(21,(1,0,1,-1,0,-1)),(16,(1,0,1,0,0,-1)),(26,(1,0,1,0,0,0)),(1,(1,0,1,0,1,-1)),(3,(1,0,1,0,1,0)),(6,(1,1,-1,-1,-1,0)),(2,(1,1,-1,0,-1,1)),(4,(1,1,-1,0,0,1)),(-3,(1,1,0,-1,-1,-1)),(21,(1,1,0,-1,-1,0)),(16,(1,1,0,0,-1,0)),(1,(1,1,0,0,-1,1)),(26,(1,1,0,0,0,0)),(3,(1,1,0,0,0,1)),(10,(1,1,1,-1,-1,-1)),(2,(1,1,1,0,-1,-1)),(4,(1,1,1,0,-1,0)),(4,(1,1,1,0,0,-1)),(10,(1,1,1,0,0,0))]
def SixPartition37R10PLVal : LPoly := ((typedRow146++typedRow147)++(typedRow148++typedRow149))

def SixPartition37R10PRLLRaw : LPoly := [(490,(0,0,0,0,0,0)),(40,(0,0,0,0,0,1)),(1,(0,0,0,0,1,-1)),(40,(0,0,0,0,1,0)),(1,(0,0,0,0,1,1)),(12,(0,0,0,1,0,0)),(7,(0,0,0,1,0,1)),(7,(0,0,0,1,1,0)),(3,(0,0,0,1,1,1)),(2,(0,0,1,-1,-1,-1)),(7,(0,0,1,-1,0,-1)),(5,(0,0,1,0,-1,-1)),(4,(0,0,1,0,-1,0)),(99,(0,0,1,0,0,-1)),(65,(0,0,1,0,0,0)),(5,(0,0,1,0,1,-1)),(4,(0,0,1,0,1,0)),(-2,(0,0,1,1,0,0)),(-4,(0,0,1,1,1,0)),(-2,(0,1,-1,-1,-1,0))]
def SixPartition37R10PRLLVal : LPoly := [(40,(0,0,0,0,0,1)),(1,(0,0,0,0,1,-1)),(40,(0,0,0,0,1,0)),(1,(0,0,0,0,1,1)),(12,(0,0,0,1,0,0)),(7,(0,0,0,1,0,1)),(7,(0,0,0,1,1,0)),(3,(0,0,0,1,1,1)),(2,(0,0,1,-1,-1,-1)),(7,(0,0,1,-1,0,-1)),(5,(0,0,1,0,-1,-1)),(4,(0,0,1,0,-1,0)),(99,(0,0,1,0,0,-1)),(65,(0,0,1,0,0,0)),(5,(0,0,1,0,1,-1)),(4,(0,0,1,0,1,0)),(-2,(0,0,1,1,0,0)),(-4,(0,0,1,1,1,0)),(-2,(0,1,-1,-1,-1,0))]

def SixPartition37R10PRLRRaw : LPoly := [(8,(0,1,-1,0,-1,0)),(20,(0,1,-1,0,-1,1)),(11,(0,1,-1,0,0,0)),(8,(0,1,-1,0,0,1)),(-2,(0,1,-1,1,0,1)),(2,(0,1,0,-1,-1,-1)),(7,(0,1,0,-1,-1,0)),(5,(0,1,0,0,-1,-1)),(99,(0,1,0,0,-1,0)),(5,(0,1,0,0,-1,1)),(4,(0,1,0,0,0,-1)),(65,(0,1,0,0,0,0)),(4,(0,1,0,0,0,1)),(-2,(0,1,0,1,0,0)),(-4,(0,1,0,1,0,1)),(2,(0,1,1,-1,-1,-1)),(20,(0,1,1,0,-1,-1)),(8,(0,1,1,0,-1,0)),(8,(0,1,1,0,0,-1)),(11,(0,1,1,0,0,0))]
def SixPartition37R10PRLRVal : LPoly := [(8,(0,1,-1,0,-1,0)),(20,(0,1,-1,0,-1,1)),(11,(0,1,-1,0,0,0)),(8,(0,1,-1,0,0,1)),(-2,(0,1,-1,1,0,1)),(2,(0,1,0,-1,-1,-1)),(7,(0,1,0,-1,-1,0)),(5,(0,1,0,0,-1,-1)),(99,(0,1,0,0,-1,0)),(5,(0,1,0,0,-1,1)),(4,(0,1,0,0,0,-1)),(65,(0,1,0,0,0,0)),(4,(0,1,0,0,0,1)),(-2,(0,1,0,1,0,0)),(-4,(0,1,0,1,0,1)),(2,(0,1,1,-1,-1,-1)),(20,(0,1,1,0,-1,-1)),(8,(0,1,1,0,-1,0)),(8,(0,1,1,0,0,-1)),(11,(0,1,1,0,0,0))]

def SixPartition37R10PRLRaw : LPoly := SixPartition37R10PRLLRaw++SixPartition37R10PRLRRaw
def typedRow150 : LPoly := [(40,(0,0,0,0,0,1)),(1,(0,0,0,0,1,-1)),(40,(0,0,0,0,1,0)),(1,(0,0,0,0,1,1)),(12,(0,0,0,1,0,0)),(7,(0,0,0,1,0,1)),(7,(0,0,0,1,1,0)),(3,(0,0,0,1,1,1)),(2,(0,0,1,-1,-1,-1)),(7,(0,0,1,-1,0,-1)),(5,(0,0,1,0,-1,-1)),(4,(0,0,1,0,-1,0)),(99,(0,0,1,0,0,-1)),(65,(0,0,1,0,0,0)),(5,(0,0,1,0,1,-1)),(4,(0,0,1,0,1,0)),(-2,(0,0,1,1,0,0)),(-4,(0,0,1,1,1,0)),(-2,(0,1,-1,-1,-1,0)),(8,(0,1,-1,0,-1,0))]
def typedRow151 : LPoly := [(20,(0,1,-1,0,-1,1)),(11,(0,1,-1,0,0,0)),(8,(0,1,-1,0,0,1)),(-2,(0,1,-1,1,0,1)),(2,(0,1,0,-1,-1,-1)),(7,(0,1,0,-1,-1,0)),(5,(0,1,0,0,-1,-1)),(99,(0,1,0,0,-1,0)),(5,(0,1,0,0,-1,1)),(4,(0,1,0,0,0,-1)),(65,(0,1,0,0,0,0)),(4,(0,1,0,0,0,1)),(-2,(0,1,0,1,0,0)),(-4,(0,1,0,1,0,1)),(2,(0,1,1,-1,-1,-1)),(20,(0,1,1,0,-1,-1)),(8,(0,1,1,0,-1,0)),(8,(0,1,1,0,0,-1)),(11,(0,1,1,0,0,0))]
def SixPartition37R10PRLVal : LPoly := (typedRow150++typedRow151)

def SixPartition37R10PRRLRaw : LPoly := [(4,(0,1,1,1,0,0)),(4,(1,-1,-1,-1,0,0)),(2,(1,-1,-1,0,1,1)),(-2,(1,-1,0,-1,0,-1)),(10,(1,-1,0,-1,0,0)),(16,(1,-1,0,0,1,0)),(1,(1,-1,0,0,1,1)),(6,(1,-1,1,-1,0,-1)),(2,(1,-1,1,0,1,-1)),(4,(1,-1,1,0,1,0)),(-2,(1,0,-1,-1,-1,0)),(10,(1,0,-1,-1,0,0)),(16,(1,0,-1,0,0,1)),(1,(1,0,-1,0,1,1)),(1,(1,0,0,-1,-1,-1)),(-5,(1,0,0,-1,-1,0)),(-5,(1,0,0,-1,0,-1)),(36,(1,0,0,-1,0,0)),(65,(1,0,0,0,0,0)),(14,(1,0,0,0,0,1))]
def SixPartition37R10PRRLVal : LPoly := [(4,(0,1,1,1,0,0)),(4,(1,-1,-1,-1,0,0)),(2,(1,-1,-1,0,1,1)),(-2,(1,-1,0,-1,0,-1)),(10,(1,-1,0,-1,0,0)),(16,(1,-1,0,0,1,0)),(1,(1,-1,0,0,1,1)),(6,(1,-1,1,-1,0,-1)),(2,(1,-1,1,0,1,-1)),(4,(1,-1,1,0,1,0)),(-2,(1,0,-1,-1,-1,0)),(10,(1,0,-1,-1,0,0)),(16,(1,0,-1,0,0,1)),(1,(1,0,-1,0,1,1)),(1,(1,0,0,-1,-1,-1)),(-5,(1,0,0,-1,-1,0)),(-5,(1,0,0,-1,0,-1)),(36,(1,0,0,-1,0,0)),(65,(1,0,0,0,0,0)),(14,(1,0,0,0,0,1))]

def typedRow152 : LPoly := [(14,(1,0,0,0,1,0)),(-3,(1,0,1,-1,-1,-1)),(21,(1,0,1,-1,0,-1)),(16,(1,0,1,0,0,-1)),(26,(1,0,1,0,0,0)),(1,(1,0,1,0,1,-1)),(3,(1,0,1,0,1,0)),(6,(1,1,-1,-1,-1,0)),(2,(1,1,-1,0,-1,1)),(4,(1,1,-1,0,0,1)),(-3,(1,1,0,-1,-1,-1)),(21,(1,1,0,-1,-1,0)),(16,(1,1,0,0,-1,0)),(1,(1,1,0,0,-1,1)),(26,(1,1,0,0,0,0)),(3,(1,1,0,0,0,1)),(10,(1,1,1,-1,-1,-1)),(2,(1,1,1,0,-1,-1)),(4,(1,1,1,0,-1,0)),(4,(1,1,1,0,0,-1))]
def typedRow153 : LPoly := [(10,(1,1,1,0,0,0))]
def SixPartition37R10PRRRRaw : LPoly := (typedRow152++typedRow153)
def typedRow154 : LPoly := [(14,(1,0,0,0,1,0)),(-3,(1,0,1,-1,-1,-1)),(21,(1,0,1,-1,0,-1)),(16,(1,0,1,0,0,-1)),(26,(1,0,1,0,0,0)),(1,(1,0,1,0,1,-1)),(3,(1,0,1,0,1,0)),(6,(1,1,-1,-1,-1,0)),(2,(1,1,-1,0,-1,1)),(4,(1,1,-1,0,0,1)),(-3,(1,1,0,-1,-1,-1)),(21,(1,1,0,-1,-1,0)),(16,(1,1,0,0,-1,0)),(1,(1,1,0,0,-1,1)),(26,(1,1,0,0,0,0)),(3,(1,1,0,0,0,1)),(10,(1,1,1,-1,-1,-1)),(2,(1,1,1,0,-1,-1)),(4,(1,1,1,0,-1,0)),(4,(1,1,1,0,0,-1))]
def typedRow155 : LPoly := [(10,(1,1,1,0,0,0))]
def SixPartition37R10PRRRVal : LPoly := (typedRow154++typedRow155)

def SixPartition37R10PRRRaw : LPoly := SixPartition37R10PRRLRaw++SixPartition37R10PRRRRaw
def typedRow156 : LPoly := [(4,(0,1,1,1,0,0)),(4,(1,-1,-1,-1,0,0)),(2,(1,-1,-1,0,1,1)),(-2,(1,-1,0,-1,0,-1)),(10,(1,-1,0,-1,0,0)),(16,(1,-1,0,0,1,0)),(1,(1,-1,0,0,1,1)),(6,(1,-1,1,-1,0,-1)),(2,(1,-1,1,0,1,-1)),(4,(1,-1,1,0,1,0)),(-2,(1,0,-1,-1,-1,0)),(10,(1,0,-1,-1,0,0)),(16,(1,0,-1,0,0,1)),(1,(1,0,-1,0,1,1)),(1,(1,0,0,-1,-1,-1)),(-5,(1,0,0,-1,-1,0)),(-5,(1,0,0,-1,0,-1)),(36,(1,0,0,-1,0,0)),(65,(1,0,0,0,0,0)),(14,(1,0,0,0,0,1))]
def typedRow157 : LPoly := [(14,(1,0,0,0,1,0)),(-3,(1,0,1,-1,-1,-1)),(21,(1,0,1,-1,0,-1)),(16,(1,0,1,0,0,-1)),(26,(1,0,1,0,0,0)),(1,(1,0,1,0,1,-1)),(3,(1,0,1,0,1,0)),(6,(1,1,-1,-1,-1,0)),(2,(1,1,-1,0,-1,1)),(4,(1,1,-1,0,0,1)),(-3,(1,1,0,-1,-1,-1)),(21,(1,1,0,-1,-1,0)),(16,(1,1,0,0,-1,0)),(1,(1,1,0,0,-1,1)),(26,(1,1,0,0,0,0)),(3,(1,1,0,0,0,1)),(10,(1,1,1,-1,-1,-1)),(2,(1,1,1,0,-1,-1)),(4,(1,1,1,0,-1,0)),(4,(1,1,1,0,0,-1))]
def typedRow158 : LPoly := [(10,(1,1,1,0,0,0))]
def SixPartition37R10PRRVal : LPoly := (typedRow156++(typedRow157++typedRow158))

def SixPartition37R10PRRaw : LPoly := SixPartition37R10PRLRaw++SixPartition37R10PRRRaw
def typedRow159 : LPoly := [(40,(0,0,0,0,0,1)),(1,(0,0,0,0,1,-1)),(40,(0,0,0,0,1,0)),(1,(0,0,0,0,1,1)),(12,(0,0,0,1,0,0)),(7,(0,0,0,1,0,1)),(7,(0,0,0,1,1,0)),(3,(0,0,0,1,1,1)),(2,(0,0,1,-1,-1,-1)),(7,(0,0,1,-1,0,-1)),(5,(0,0,1,0,-1,-1)),(4,(0,0,1,0,-1,0)),(99,(0,0,1,0,0,-1)),(65,(0,0,1,0,0,0)),(5,(0,0,1,0,1,-1)),(4,(0,0,1,0,1,0)),(-2,(0,0,1,1,0,0)),(-4,(0,0,1,1,1,0)),(-2,(0,1,-1,-1,-1,0)),(8,(0,1,-1,0,-1,0))]
def typedRow160 : LPoly := [(20,(0,1,-1,0,-1,1)),(11,(0,1,-1,0,0,0)),(8,(0,1,-1,0,0,1)),(-2,(0,1,-1,1,0,1)),(2,(0,1,0,-1,-1,-1)),(7,(0,1,0,-1,-1,0)),(5,(0,1,0,0,-1,-1)),(99,(0,1,0,0,-1,0)),(5,(0,1,0,0,-1,1)),(4,(0,1,0,0,0,-1)),(65,(0,1,0,0,0,0)),(4,(0,1,0,0,0,1)),(-2,(0,1,0,1,0,0)),(-4,(0,1,0,1,0,1)),(2,(0,1,1,-1,-1,-1)),(20,(0,1,1,0,-1,-1)),(8,(0,1,1,0,-1,0)),(8,(0,1,1,0,0,-1)),(11,(0,1,1,0,0,0)),(4,(0,1,1,1,0,0))]
def typedRow161 : LPoly := [(4,(1,-1,-1,-1,0,0)),(2,(1,-1,-1,0,1,1)),(-2,(1,-1,0,-1,0,-1)),(10,(1,-1,0,-1,0,0)),(16,(1,-1,0,0,1,0)),(1,(1,-1,0,0,1,1)),(6,(1,-1,1,-1,0,-1)),(2,(1,-1,1,0,1,-1)),(4,(1,-1,1,0,1,0)),(-2,(1,0,-1,-1,-1,0)),(10,(1,0,-1,-1,0,0)),(16,(1,0,-1,0,0,1)),(1,(1,0,-1,0,1,1)),(1,(1,0,0,-1,-1,-1)),(-5,(1,0,0,-1,-1,0)),(-5,(1,0,0,-1,0,-1)),(36,(1,0,0,-1,0,0)),(65,(1,0,0,0,0,0)),(14,(1,0,0,0,0,1)),(14,(1,0,0,0,1,0))]
def typedRow162 : LPoly := [(-3,(1,0,1,-1,-1,-1)),(21,(1,0,1,-1,0,-1)),(16,(1,0,1,0,0,-1)),(26,(1,0,1,0,0,0)),(1,(1,0,1,0,1,-1)),(3,(1,0,1,0,1,0)),(6,(1,1,-1,-1,-1,0)),(2,(1,1,-1,0,-1,1)),(4,(1,1,-1,0,0,1)),(-3,(1,1,0,-1,-1,-1)),(21,(1,1,0,-1,-1,0)),(16,(1,1,0,0,-1,0)),(1,(1,1,0,0,-1,1)),(26,(1,1,0,0,0,0)),(3,(1,1,0,0,0,1)),(10,(1,1,1,-1,-1,-1)),(2,(1,1,1,0,-1,-1)),(4,(1,1,1,0,-1,0)),(4,(1,1,1,0,0,-1)),(10,(1,1,1,0,0,0))]
def SixPartition37R10PRVal : LPoly := ((typedRow159++typedRow160)++(typedRow161++typedRow162))

def SixPartition37R10PRaw : LPoly := SixPartition37R10PLRaw++SixPartition37R10PRRaw
def typedRow163 : LPoly := [(80,(0,0,0,0,0,1)),(2,(0,0,0,0,1,-1)),(80,(0,0,0,0,1,0)),(2,(0,0,0,0,1,1)),(24,(0,0,0,1,0,0)),(14,(0,0,0,1,0,1)),(14,(0,0,0,1,1,0)),(6,(0,0,0,1,1,1)),(4,(0,0,1,-1,-1,-1)),(14,(0,0,1,-1,0,-1)),(10,(0,0,1,0,-1,-1)),(8,(0,0,1,0,-1,0)),(198,(0,0,1,0,0,-1)),(130,(0,0,1,0,0,0)),(10,(0,0,1,0,1,-1)),(8,(0,0,1,0,1,0)),(-4,(0,0,1,1,0,0)),(-8,(0,0,1,1,1,0)),(-4,(0,1,-1,-1,-1,0)),(16,(0,1,-1,0,-1,0))]
def typedRow164 : LPoly := [(40,(0,1,-1,0,-1,1)),(22,(0,1,-1,0,0,0)),(16,(0,1,-1,0,0,1)),(-4,(0,1,-1,1,0,1)),(4,(0,1,0,-1,-1,-1)),(14,(0,1,0,-1,-1,0)),(10,(0,1,0,0,-1,-1)),(198,(0,1,0,0,-1,0)),(10,(0,1,0,0,-1,1)),(8,(0,1,0,0,0,-1)),(130,(0,1,0,0,0,0)),(8,(0,1,0,0,0,1)),(-4,(0,1,0,1,0,0)),(-8,(0,1,0,1,0,1)),(4,(0,1,1,-1,-1,-1)),(40,(0,1,1,0,-1,-1)),(16,(0,1,1,0,-1,0)),(16,(0,1,1,0,0,-1)),(22,(0,1,1,0,0,0)),(8,(0,1,1,1,0,0))]
def typedRow165 : LPoly := [(8,(1,-1,-1,-1,0,0)),(4,(1,-1,-1,0,1,1)),(-4,(1,-1,0,-1,0,-1)),(20,(1,-1,0,-1,0,0)),(32,(1,-1,0,0,1,0)),(2,(1,-1,0,0,1,1)),(12,(1,-1,1,-1,0,-1)),(4,(1,-1,1,0,1,-1)),(8,(1,-1,1,0,1,0)),(-4,(1,0,-1,-1,-1,0)),(20,(1,0,-1,-1,0,0)),(32,(1,0,-1,0,0,1)),(2,(1,0,-1,0,1,1)),(2,(1,0,0,-1,-1,-1)),(-10,(1,0,0,-1,-1,0)),(-10,(1,0,0,-1,0,-1)),(72,(1,0,0,-1,0,0)),(130,(1,0,0,0,0,0)),(28,(1,0,0,0,0,1)),(28,(1,0,0,0,1,0))]
def typedRow166 : LPoly := [(-6,(1,0,1,-1,-1,-1)),(42,(1,0,1,-1,0,-1)),(32,(1,0,1,0,0,-1)),(52,(1,0,1,0,0,0)),(2,(1,0,1,0,1,-1)),(6,(1,0,1,0,1,0)),(12,(1,1,-1,-1,-1,0)),(4,(1,1,-1,0,-1,1)),(8,(1,1,-1,0,0,1)),(-6,(1,1,0,-1,-1,-1)),(42,(1,1,0,-1,-1,0)),(32,(1,1,0,0,-1,0)),(2,(1,1,0,0,-1,1)),(52,(1,1,0,0,0,0)),(6,(1,1,0,0,0,1)),(20,(1,1,1,-1,-1,-1)),(4,(1,1,1,0,-1,-1)),(8,(1,1,1,0,-1,0)),(8,(1,1,1,0,0,-1)),(20,(1,1,1,0,0,0))]
def SixPartition37R10PVal : LPoly := ((typedRow163++typedRow164)++(typedRow165++typedRow166))

def typedRow167 : LPoly := [(20,(1,0,0,-1,0,0)),(20,(0,0,0,0,0,-1)),(-10,(1,0,0,-1,0,-1)),(12,(1,1,0,-1,-1,0)),(12,(0,0,0,0,0,-1)),(-6,(1,1,0,-1,-1,-1)),(20,(1,1,0,-1,-1,0)),(20,(0,-1,0,0,0,0)),(-10,(1,0,0,-1,-1,0)),(12,(1,0,1,-1,0,-1)),(12,(0,0,0,0,-1,0)),(-6,(1,0,1,-1,-1,-1)),(8,(1,0,1,-1,0,-1)),(8,(0,-1,-1,0,0,0)),(-4,(1,-1,0,-1,0,-1)),(8,(1,0,0,-1,0,0)),(8,(0,0,-1,0,-1,0)),(-4,(1,0,-1,-1,-1,0)),(8,(1,0,0,-1,0,0)),(8,(-1,0,-1,0,0,0))]
def typedRow168 : LPoly := [(-4,(0,0,-1,-1,0,0)),(8,(0,0,-1,0,0,0)),(8,(0,1,0,-1,-1,0)),(-4,(0,1,-1,-1,-1,0)),(8,(0,-1,0,0,0,0)),(8,(0,0,0,-1,0,0))]
def SixPartition37R10QLLRaw : LPoly := (typedRow167++typedRow168)
def SixPartition37R10QLLVal : LPoly := [(32,(0,0,0,0,0,1)),(12,(0,0,0,0,1,0)),(8,(0,0,0,1,0,0)),(8,(0,0,1,0,0,0)),(8,(0,0,1,0,1,0)),(-4,(0,0,1,1,0,0)),(-4,(0,1,-1,-1,-1,0)),(8,(0,1,0,-1,-1,0)),(28,(0,1,0,0,0,0)),(8,(0,1,1,0,0,0)),(-4,(1,-1,0,-1,0,-1)),(-4,(1,0,-1,-1,-1,0)),(-10,(1,0,0,-1,-1,0)),(-10,(1,0,0,-1,0,-1)),(36,(1,0,0,-1,0,0)),(-6,(1,0,1,-1,-1,-1)),(20,(1,0,1,-1,0,-1)),(8,(1,0,1,0,0,0)),(-6,(1,1,0,-1,-1,-1)),(32,(1,1,0,-1,-1,0))]

def typedRow169 : LPoly := [(-4,(0,-1,0,-1,0,0)),(8,(0,-1,0,0,0,0)),(8,(0,0,1,-1,0,-1)),(-4,(0,-1,1,-1,0,-1)),(16,(1,0,1,-1,0,-1)),(16,(-1,-1,-1,0,0,0)),(-8,(0,-1,0,-1,0,-1)),(4,(1,0,0,-1,0,0)),(4,(-1,0,-1,0,-1,0)),(-2,(0,0,-1,-1,-1,0)),(12,(1,0,-1,-1,0,0)),(12,(-1,0,0,0,-1,0)),(-6,(0,0,-1,-1,-1,0)),(198,(0,0,1,0,0,-1)),(40,(0,1,-1,0,-1,1)),(198,(0,1,0,0,-1,0)),(40,(0,1,1,0,-1,-1)),(32,(1,0,0,-1,0,0)),(6,(1,0,1,-1,0,-1)),(10,(1,1,0,-1,-1,0))]
def typedRow170 : LPoly := [(20,(1,1,1,-1,-1,-1)),(16,(0,-1,-1,0,1,0)),(10,(0,-1,0,0,1,-1)),(122,(0,0,-1,0,0,0)),(48,(0,0,0,0,0,-1)),(16,(0,1,-1,0,-1,0)),(10,(0,1,0,0,-1,-1))]
def SixPartition37R10QLRRaw : LPoly := (typedRow169++typedRow170)
def typedRow171 : LPoly := [(48,(0,0,0,0,0,1)),(8,(0,0,1,-1,0,-1)),(198,(0,0,1,0,0,-1)),(122,(0,0,1,0,0,0)),(-8,(0,0,1,1,1,0)),(16,(0,1,-1,0,-1,0)),(40,(0,1,-1,0,-1,1)),(-4,(0,1,-1,1,0,1)),(10,(0,1,0,0,-1,-1)),(198,(0,1,0,0,-1,0)),(10,(0,1,0,0,-1,1)),(8,(0,1,0,0,0,0)),(-4,(0,1,0,1,0,0)),(-8,(0,1,0,1,0,1)),(40,(0,1,1,0,-1,-1)),(16,(0,1,1,0,-1,0)),(12,(1,0,-1,-1,0,0)),(36,(1,0,0,-1,0,0)),(12,(1,0,0,0,1,0)),(22,(1,0,1,-1,0,-1))]
def typedRow172 : LPoly := [(4,(1,0,1,0,1,0)),(10,(1,1,0,-1,-1,0)),(20,(1,1,1,-1,-1,-1)),(16,(1,1,1,0,0,0))]
def SixPartition37R10QLRVal : LPoly := (typedRow171++typedRow172)

def SixPartition37R10QLRaw : LPoly := SixPartition37R10QLLRaw++SixPartition37R10QLRRaw
def typedRow173 : LPoly := [(80,(0,0,0,0,0,1)),(12,(0,0,0,0,1,0)),(8,(0,0,0,1,0,0)),(8,(0,0,1,-1,0,-1)),(198,(0,0,1,0,0,-1)),(130,(0,0,1,0,0,0)),(8,(0,0,1,0,1,0)),(-4,(0,0,1,1,0,0)),(-8,(0,0,1,1,1,0)),(-4,(0,1,-1,-1,-1,0)),(16,(0,1,-1,0,-1,0)),(40,(0,1,-1,0,-1,1)),(-4,(0,1,-1,1,0,1)),(8,(0,1,0,-1,-1,0)),(10,(0,1,0,0,-1,-1)),(198,(0,1,0,0,-1,0)),(10,(0,1,0,0,-1,1)),(36,(0,1,0,0,0,0)),(-4,(0,1,0,1,0,0)),(-8,(0,1,0,1,0,1))]
def typedRow174 : LPoly := [(40,(0,1,1,0,-1,-1)),(16,(0,1,1,0,-1,0)),(8,(0,1,1,0,0,0)),(-4,(1,-1,0,-1,0,-1)),(-4,(1,0,-1,-1,-1,0)),(12,(1,0,-1,-1,0,0)),(-10,(1,0,0,-1,-1,0)),(-10,(1,0,0,-1,0,-1)),(72,(1,0,0,-1,0,0)),(12,(1,0,0,0,1,0)),(-6,(1,0,1,-1,-1,-1)),(42,(1,0,1,-1,0,-1)),(8,(1,0,1,0,0,0)),(4,(1,0,1,0,1,0)),(-6,(1,1,0,-1,-1,-1)),(42,(1,1,0,-1,-1,0)),(20,(1,1,1,-1,-1,-1)),(16,(1,1,1,0,0,0))]
def SixPartition37R10QLVal : LPoly := (typedRow173++typedRow174)

def typedRow175 : LPoly := [(8,(1,0,-1,-1,0,0)),(12,(1,1,-1,-1,-1,0)),(8,(0,-1,0,0,0,1)),(22,(0,-1,1,0,0,0)),(2,(0,0,0,0,-1,1)),(8,(0,0,1,0,-1,0)),(16,(0,-1,-1,0,0,1)),(94,(0,-1,0,0,0,0)),(16,(0,-1,1,0,0,-1)),(10,(0,0,-1,0,-1,1)),(68,(0,0,0,0,-1,0)),(10,(0,0,1,0,-1,-1)),(20,(1,-1,0,-1,0,0)),(12,(1,-1,1,-1,0,-1)),(14,(0,-1,-1,0,0,0)),(8,(0,-1,0,0,0,-1)),(2,(0,0,0,0,-1,-1)),(8,(1,-1,-1,-1,0,0)),(2,(1,0,0,-1,-1,-1)),(4,(-1,-1,-1,0,1,1))]
def typedRow176 : LPoly := [(32,(-1,-1,0,0,1,0)),(4,(-1,-1,1,0,1,-1)),(32,(-1,0,-1,0,0,1)),(130,(-1,0,0,0,0,0)),(32,(-1,0,1,0,0,-1)),(4,(-1,1,-1,0,-1,1))]
def SixPartition37R10QRLRaw : LPoly := (typedRow175++typedRow176)
def typedRow177 : LPoly := [(2,(0,0,0,0,1,-1)),(68,(0,0,0,0,1,0)),(2,(0,0,0,0,1,1)),(10,(0,0,1,0,-1,-1)),(8,(0,0,1,0,-1,0)),(10,(0,0,1,0,1,-1)),(22,(0,1,-1,0,0,0)),(16,(0,1,-1,0,0,1)),(8,(0,1,0,0,0,-1)),(94,(0,1,0,0,0,0)),(8,(0,1,0,0,0,1)),(16,(0,1,1,0,0,-1)),(14,(0,1,1,0,0,0)),(8,(1,-1,-1,-1,0,0)),(20,(1,-1,0,-1,0,0)),(12,(1,-1,1,-1,0,-1)),(4,(1,-1,1,0,1,-1)),(8,(1,0,-1,-1,0,0)),(32,(1,0,-1,0,0,1)),(2,(1,0,0,-1,-1,-1))]
def typedRow178 : LPoly := [(130,(1,0,0,0,0,0)),(32,(1,0,1,0,0,-1)),(12,(1,1,-1,-1,-1,0)),(4,(1,1,-1,0,-1,1)),(32,(1,1,0,0,-1,0)),(4,(1,1,1,0,-1,-1))]
def SixPartition37R10QRLVal : LPoly := (typedRow177++typedRow178)

def typedRow179 : LPoly := [(32,(-1,1,0,0,-1,0)),(4,(-1,1,1,0,-1,-1)),(16,(0,0,0,-1,0,0)),(6,(0,0,1,-1,0,-1)),(6,(0,1,0,-1,-1,0)),(4,(0,1,1,-1,-1,-1)),(8,(-1,-1,-1,0,1,0)),(2,(-1,-1,0,0,1,-1)),(44,(-1,0,-1,0,0,0)),(28,(-1,0,0,0,0,-1)),(8,(-1,1,-1,0,-1,0)),(2,(-1,1,0,0,-1,-1)),(14,(0,0,0,-1,0,-1)),(4,(0,1,0,-1,-1,-1)),(8,(-1,-1,-1,0,0,1)),(52,(-1,-1,0,0,0,0)),(8,(-1,-1,1,0,0,-1)),(2,(-1,0,-1,0,-1,1)),(16,(-1,0,0,0,-1,0)),(2,(-1,0,1,0,-1,-1))]
def typedRow180 : LPoly := [(14,(0,0,0,-1,-1,0)),(4,(0,0,1,-1,-1,-1)),(4,(-1,-1,-1,0,0,0)),(6,(-1,-1,0,0,0,-1)),(2,(-1,0,-1,0,-1,0)),(8,(0,-1,-1,-1,0,0)),(6,(0,0,0,-1,-1,-1))]
def SixPartition37R10QRRRaw : LPoly := (typedRow179++typedRow180)
def typedRow181 : LPoly := [(16,(0,0,0,1,0,0)),(14,(0,0,0,1,0,1)),(14,(0,0,0,1,1,0)),(6,(0,0,0,1,1,1)),(4,(0,0,1,-1,-1,-1)),(6,(0,0,1,-1,0,-1)),(4,(0,1,0,-1,-1,-1)),(6,(0,1,0,-1,-1,0)),(4,(0,1,1,-1,-1,-1)),(8,(0,1,1,1,0,0)),(4,(1,-1,-1,0,1,1)),(32,(1,-1,0,0,1,0)),(2,(1,-1,0,0,1,1)),(8,(1,-1,1,0,1,0)),(2,(1,0,-1,0,1,1)),(28,(1,0,0,0,0,1)),(16,(1,0,0,0,1,0)),(44,(1,0,1,0,0,0)),(2,(1,0,1,0,1,-1)),(2,(1,0,1,0,1,0))]
def typedRow182 : LPoly := [(8,(1,1,-1,0,0,1)),(2,(1,1,0,0,-1,1)),(52,(1,1,0,0,0,0)),(6,(1,1,0,0,0,1)),(8,(1,1,1,0,-1,0)),(8,(1,1,1,0,0,-1)),(4,(1,1,1,0,0,0))]
def SixPartition37R10QRRVal : LPoly := (typedRow181++typedRow182)

def SixPartition37R10QRRaw : LPoly := SixPartition37R10QRLRaw++SixPartition37R10QRRRaw
def typedRow183 : LPoly := [(2,(0,0,0,0,1,-1)),(68,(0,0,0,0,1,0)),(2,(0,0,0,0,1,1)),(16,(0,0,0,1,0,0)),(14,(0,0,0,1,0,1)),(14,(0,0,0,1,1,0)),(6,(0,0,0,1,1,1)),(4,(0,0,1,-1,-1,-1)),(6,(0,0,1,-1,0,-1)),(10,(0,0,1,0,-1,-1)),(8,(0,0,1,0,-1,0)),(10,(0,0,1,0,1,-1)),(22,(0,1,-1,0,0,0)),(16,(0,1,-1,0,0,1)),(4,(0,1,0,-1,-1,-1)),(6,(0,1,0,-1,-1,0)),(8,(0,1,0,0,0,-1)),(94,(0,1,0,0,0,0)),(8,(0,1,0,0,0,1)),(4,(0,1,1,-1,-1,-1))]
def typedRow184 : LPoly := [(16,(0,1,1,0,0,-1)),(14,(0,1,1,0,0,0)),(8,(0,1,1,1,0,0)),(8,(1,-1,-1,-1,0,0)),(4,(1,-1,-1,0,1,1)),(20,(1,-1,0,-1,0,0)),(32,(1,-1,0,0,1,0)),(2,(1,-1,0,0,1,1)),(12,(1,-1,1,-1,0,-1)),(4,(1,-1,1,0,1,-1)),(8,(1,-1,1,0,1,0)),(8,(1,0,-1,-1,0,0)),(32,(1,0,-1,0,0,1)),(2,(1,0,-1,0,1,1)),(2,(1,0,0,-1,-1,-1)),(130,(1,0,0,0,0,0)),(28,(1,0,0,0,0,1)),(16,(1,0,0,0,1,0)),(32,(1,0,1,0,0,-1)),(44,(1,0,1,0,0,0))]
def typedRow185 : LPoly := [(2,(1,0,1,0,1,-1)),(2,(1,0,1,0,1,0)),(12,(1,1,-1,-1,-1,0)),(4,(1,1,-1,0,-1,1)),(8,(1,1,-1,0,0,1)),(32,(1,1,0,0,-1,0)),(2,(1,1,0,0,-1,1)),(52,(1,1,0,0,0,0)),(6,(1,1,0,0,0,1)),(4,(1,1,1,0,-1,-1)),(8,(1,1,1,0,-1,0)),(8,(1,1,1,0,0,-1)),(4,(1,1,1,0,0,0))]
def SixPartition37R10QRVal : LPoly := (typedRow183++(typedRow184++typedRow185))

def SixPartition37R10QRaw : LPoly := SixPartition37R10QLRaw++SixPartition37R10QRRaw
def typedRow186 : LPoly := [(80,(0,0,0,0,0,1)),(2,(0,0,0,0,1,-1)),(80,(0,0,0,0,1,0)),(2,(0,0,0,0,1,1)),(24,(0,0,0,1,0,0)),(14,(0,0,0,1,0,1)),(14,(0,0,0,1,1,0)),(6,(0,0,0,1,1,1)),(4,(0,0,1,-1,-1,-1)),(14,(0,0,1,-1,0,-1)),(10,(0,0,1,0,-1,-1)),(8,(0,0,1,0,-1,0)),(198,(0,0,1,0,0,-1)),(130,(0,0,1,0,0,0)),(10,(0,0,1,0,1,-1)),(8,(0,0,1,0,1,0)),(-4,(0,0,1,1,0,0)),(-8,(0,0,1,1,1,0)),(-4,(0,1,-1,-1,-1,0)),(16,(0,1,-1,0,-1,0))]
def typedRow187 : LPoly := [(40,(0,1,-1,0,-1,1)),(22,(0,1,-1,0,0,0)),(16,(0,1,-1,0,0,1)),(-4,(0,1,-1,1,0,1)),(4,(0,1,0,-1,-1,-1)),(14,(0,1,0,-1,-1,0)),(10,(0,1,0,0,-1,-1)),(198,(0,1,0,0,-1,0)),(10,(0,1,0,0,-1,1)),(8,(0,1,0,0,0,-1)),(130,(0,1,0,0,0,0)),(8,(0,1,0,0,0,1)),(-4,(0,1,0,1,0,0)),(-8,(0,1,0,1,0,1)),(4,(0,1,1,-1,-1,-1)),(40,(0,1,1,0,-1,-1)),(16,(0,1,1,0,-1,0)),(16,(0,1,1,0,0,-1)),(22,(0,1,1,0,0,0)),(8,(0,1,1,1,0,0))]
def typedRow188 : LPoly := [(8,(1,-1,-1,-1,0,0)),(4,(1,-1,-1,0,1,1)),(-4,(1,-1,0,-1,0,-1)),(20,(1,-1,0,-1,0,0)),(32,(1,-1,0,0,1,0)),(2,(1,-1,0,0,1,1)),(12,(1,-1,1,-1,0,-1)),(4,(1,-1,1,0,1,-1)),(8,(1,-1,1,0,1,0)),(-4,(1,0,-1,-1,-1,0)),(20,(1,0,-1,-1,0,0)),(32,(1,0,-1,0,0,1)),(2,(1,0,-1,0,1,1)),(2,(1,0,0,-1,-1,-1)),(-10,(1,0,0,-1,-1,0)),(-10,(1,0,0,-1,0,-1)),(72,(1,0,0,-1,0,0)),(130,(1,0,0,0,0,0)),(28,(1,0,0,0,0,1)),(28,(1,0,0,0,1,0))]
def typedRow189 : LPoly := [(-6,(1,0,1,-1,-1,-1)),(42,(1,0,1,-1,0,-1)),(32,(1,0,1,0,0,-1)),(52,(1,0,1,0,0,0)),(2,(1,0,1,0,1,-1)),(6,(1,0,1,0,1,0)),(12,(1,1,-1,-1,-1,0)),(4,(1,1,-1,0,-1,1)),(8,(1,1,-1,0,0,1)),(-6,(1,1,0,-1,-1,-1)),(42,(1,1,0,-1,-1,0)),(32,(1,1,0,0,-1,0)),(2,(1,1,0,0,-1,1)),(52,(1,1,0,0,0,0)),(6,(1,1,0,0,0,1)),(20,(1,1,1,-1,-1,-1)),(4,(1,1,1,0,-1,-1)),(8,(1,1,1,0,-1,0)),(8,(1,1,1,0,0,-1)),(20,(1,1,1,0,0,0))]
def SixPartition37R10QVal : LPoly := ((typedRow186++typedRow187)++(typedRow188++typedRow189))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition37R10PLLLEq : normGapFuel 158 SixPartition37R10PLLLRaw = SixPartition37R10PLLLVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition37R10PLLREq : normGapFuel 158 SixPartition37R10PLLRRaw = SixPartition37R10PLLRVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition37R10PLLEq : normGapFuel 159 SixPartition37R10PLLRaw = SixPartition37R10PLLVal := by
  change addLP (normGapFuel 158 SixPartition37R10PLLLRaw) (normGapFuel 158 SixPartition37R10PLLRRaw) = SixPartition37R10PLLVal
  rw [SixPartition37R10PLLLEq,SixPartition37R10PLLREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition37R10PLRLEq : normGapFuel 158 SixPartition37R10PLRLRaw = SixPartition37R10PLRLVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition37R10PLRREq : normGapFuel 158 SixPartition37R10PLRRRaw = SixPartition37R10PLRRVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition37R10PLREq : normGapFuel 159 SixPartition37R10PLRRaw = SixPartition37R10PLRVal := by
  change addLP (normGapFuel 158 SixPartition37R10PLRLRaw) (normGapFuel 158 SixPartition37R10PLRRRaw) = SixPartition37R10PLRVal
  rw [SixPartition37R10PLRLEq,SixPartition37R10PLRREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition37R10PLEq : normGapFuel 160 SixPartition37R10PLRaw = SixPartition37R10PLVal := by
  change addLP (normGapFuel 159 SixPartition37R10PLLRaw) (normGapFuel 159 SixPartition37R10PLRRaw) = SixPartition37R10PLVal
  rw [SixPartition37R10PLLEq,SixPartition37R10PLREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition37R10PRLLEq : normGapFuel 158 SixPartition37R10PRLLRaw = SixPartition37R10PRLLVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition37R10PRLREq : normGapFuel 158 SixPartition37R10PRLRRaw = SixPartition37R10PRLRVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition37R10PRLEq : normGapFuel 159 SixPartition37R10PRLRaw = SixPartition37R10PRLVal := by
  change addLP (normGapFuel 158 SixPartition37R10PRLLRaw) (normGapFuel 158 SixPartition37R10PRLRRaw) = SixPartition37R10PRLVal
  rw [SixPartition37R10PRLLEq,SixPartition37R10PRLREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition37R10PRRLEq : normGapFuel 158 SixPartition37R10PRRLRaw = SixPartition37R10PRRLVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition37R10PRRREq : normGapFuel 158 SixPartition37R10PRRRRaw = SixPartition37R10PRRRVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition37R10PRREq : normGapFuel 159 SixPartition37R10PRRRaw = SixPartition37R10PRRVal := by
  change addLP (normGapFuel 158 SixPartition37R10PRRLRaw) (normGapFuel 158 SixPartition37R10PRRRRaw) = SixPartition37R10PRRVal
  rw [SixPartition37R10PRRLEq,SixPartition37R10PRRREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition37R10PREq : normGapFuel 160 SixPartition37R10PRRaw = SixPartition37R10PRVal := by
  change addLP (normGapFuel 159 SixPartition37R10PRLRaw) (normGapFuel 159 SixPartition37R10PRRRaw) = SixPartition37R10PRVal
  rw [SixPartition37R10PRLEq,SixPartition37R10PRREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition37R10PEq : normGapFuel 161 SixPartition37R10PRaw = SixPartition37R10PVal := by
  change addLP (normGapFuel 160 SixPartition37R10PLRaw) (normGapFuel 160 SixPartition37R10PRRaw) = SixPartition37R10PVal
  rw [SixPartition37R10PLEq,SixPartition37R10PREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition37R10QLLEq : normGapFuel 104 SixPartition37R10QLLRaw = SixPartition37R10QLLVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition37R10QLREq : normGapFuel 104 SixPartition37R10QLRRaw = SixPartition37R10QLRVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition37R10QLEq : normGapFuel 105 SixPartition37R10QLRaw = SixPartition37R10QLVal := by
  change addLP (normGapFuel 104 SixPartition37R10QLLRaw) (normGapFuel 104 SixPartition37R10QLRRaw) = SixPartition37R10QLVal
  rw [SixPartition37R10QLLEq,SixPartition37R10QLREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition37R10QRLEq : normGapFuel 104 SixPartition37R10QRLRaw = SixPartition37R10QRLVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition37R10QRREq : normGapFuel 104 SixPartition37R10QRRRaw = SixPartition37R10QRRVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition37R10QREq : normGapFuel 105 SixPartition37R10QRRaw = SixPartition37R10QRVal := by
  change addLP (normGapFuel 104 SixPartition37R10QRLRaw) (normGapFuel 104 SixPartition37R10QRRRaw) = SixPartition37R10QRVal
  rw [SixPartition37R10QRLEq,SixPartition37R10QRREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition37R10QEq : normGapFuel 106 SixPartition37R10QRaw = SixPartition37R10QVal := by
  change addLP (normGapFuel 105 SixPartition37R10QLRaw) (normGapFuel 105 SixPartition37R10QRRaw) = SixPartition37R10QVal
  rw [SixPartition37R10QLEq,SixPartition37R10QREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixGap37CompRow10 : normGapLP SixGap37Row10=normGapLP (compLP SixGap37CertRow10.1 SixGap37CertRow10.2) := by
  change normGapFuel 161 SixPartition37R10PRaw=normGapFuel 106 SixPartition37R10QRaw
  rw [SixPartition37R10PEq,SixPartition37R10QEq]
  rfl

def typedRow190 : LPoly := [(1,(-1,-1,-1,0,0,0)),(1,(-1,-1,-1,0,0,1)),(1,(-1,-1,-1,0,1,0)),(1,(-1,-1,-1,0,1,1)),(1,(-1,-1,-1,1,1,1)),(1,(-1,-1,0,0,0,-1)),(2,(-1,-1,0,0,0,0)),(1,(-1,-1,0,0,1,-1)),(2,(-1,-1,0,0,1,0)),(1,(-1,-1,0,1,1,0)),(1,(-1,-1,1,0,0,-1)),(1,(-1,-1,1,0,1,-1)),(1,(-1,0,-1,0,-1,0)),(1,(-1,0,-1,0,-1,1)),(2,(-1,0,-1,0,0,0)),(2,(-1,0,-1,0,0,1)),(1,(-1,0,-1,1,0,1)),(1,(-1,0,0,0,-1,-1)),(2,(-1,0,0,0,-1,0)),(2,(-1,0,0,0,0,-1))]
def typedRow191 : LPoly := [(4,(-1,0,0,0,0,0)),(1,(-1,0,0,1,0,0)),(1,(-1,0,1,0,-1,-1)),(2,(-1,0,1,0,0,-1)),(1,(-1,1,-1,0,-1,0)),(1,(-1,1,-1,0,-1,1)),(1,(-1,1,0,0,-1,-1)),(2,(-1,1,0,0,-1,0)),(1,(-1,1,1,0,-1,-1)),(1,(0,-1,-1,0,0,0)),(1,(0,-1,-1,0,0,1)),(1,(0,-1,-1,0,1,0)),(2,(0,-1,-1,0,1,1)),(1,(0,-1,-1,1,1,1)),(1,(0,-1,0,0,0,-1)),(3,(0,-1,0,0,0,0)),(1,(0,-1,0,0,0,1)),(1,(0,-1,0,0,1,-1)),(5,(0,-1,0,0,1,0)),(1,(0,-1,0,0,1,1))]
def typedRow192 : LPoly := [(1,(0,-1,0,1,1,0)),(1,(0,-1,0,1,1,1)),(1,(0,-1,1,0,0,-1)),(1,(0,-1,1,0,0,0)),(2,(0,-1,1,0,1,-1)),(1,(0,-1,1,0,1,0)),(1,(0,0,-1,0,-1,0)),(1,(0,0,-1,0,-1,1)),(3,(0,0,-1,0,0,0)),(5,(0,0,-1,0,0,1)),(1,(0,0,-1,0,1,0)),(1,(0,0,-1,0,1,1)),(1,(0,0,-1,1,0,1)),(1,(0,0,-1,1,1,1)),(1,(0,0,0,-1,-1,-1)),(1,(0,0,0,-1,-1,0)),(1,(0,0,0,-1,0,-1)),(1,(0,0,0,-1,0,0)),(1,(0,0,0,0,-1,-1)),(3,(0,0,0,0,-1,0))]
def typedRow193 : LPoly := [(1,(0,0,0,0,-1,1)),(3,(0,0,0,0,0,-1)),(14,(0,0,0,0,0,0)),(3,(0,0,0,0,0,1)),(1,(0,0,0,0,1,-1)),(3,(0,0,0,0,1,0)),(1,(0,0,0,0,1,1)),(1,(0,0,0,1,0,0)),(1,(0,0,0,1,0,1)),(1,(0,0,0,1,1,0)),(1,(0,0,0,1,1,1)),(1,(0,0,1,-1,-1,-1)),(1,(0,0,1,-1,0,-1)),(1,(0,0,1,0,-1,-1)),(1,(0,0,1,0,-1,0)),(5,(0,0,1,0,0,-1)),(3,(0,0,1,0,0,0)),(1,(0,0,1,0,1,-1)),(1,(0,0,1,0,1,0)),(1,(0,1,-1,0,-1,0))]
def typedRow194 : LPoly := [(2,(0,1,-1,0,-1,1)),(1,(0,1,-1,0,0,0)),(1,(0,1,-1,0,0,1)),(1,(0,1,0,-1,-1,-1)),(1,(0,1,0,-1,-1,0)),(1,(0,1,0,0,-1,-1)),(5,(0,1,0,0,-1,0)),(1,(0,1,0,0,-1,1)),(1,(0,1,0,0,0,-1)),(3,(0,1,0,0,0,0)),(1,(0,1,0,0,0,1)),(1,(0,1,1,-1,-1,-1)),(2,(0,1,1,0,-1,-1)),(1,(0,1,1,0,-1,0)),(1,(0,1,1,0,0,-1)),(1,(0,1,1,0,0,0)),(1,(1,-1,-1,0,1,1)),(2,(1,-1,0,0,1,0)),(1,(1,-1,0,0,1,1)),(1,(1,-1,1,0,1,-1))]
def typedRow195 : LPoly := [(1,(1,-1,1,0,1,0)),(2,(1,0,-1,0,0,1)),(1,(1,0,-1,0,1,1)),(1,(1,0,0,-1,0,0)),(4,(1,0,0,0,0,0)),(2,(1,0,0,0,0,1)),(2,(1,0,0,0,1,0)),(1,(1,0,0,0,1,1)),(1,(1,0,1,-1,0,-1)),(2,(1,0,1,0,0,-1)),(2,(1,0,1,0,0,0)),(1,(1,0,1,0,1,-1)),(1,(1,0,1,0,1,0)),(1,(1,1,-1,0,-1,1)),(1,(1,1,-1,0,0,1)),(1,(1,1,0,-1,-1,0)),(2,(1,1,0,0,-1,0)),(1,(1,1,0,0,-1,1)),(2,(1,1,0,0,0,0)),(1,(1,1,0,0,0,1))]
def typedRow196 : LPoly := [(1,(1,1,1,-1,-1,-1)),(1,(1,1,1,0,-1,-1)),(1,(1,1,1,0,-1,0)),(1,(1,1,1,0,0,-1)),(1,(1,1,1,0,0,0))]
def SixGap37Row11 : LPoly := ((typedRow190++(typedRow191++typedRow192))++((typedRow193++typedRow194)++(typedRow195++typedRow196)))
def typedRow197 : Residual := [(10,(0,0,1,0,0,-1)),(4,(0,1,-1,0,-1,1)),(10,(0,1,0,0,-1,0)),(4,(0,1,1,0,-1,-1)),(2,(1,0,0,-1,0,0)),(2,(1,0,1,-1,0,-1)),(2,(1,1,0,-1,-1,0)),(2,(1,1,1,-1,-1,-1)),(2,(0,-1,-1,0,1,0)),(2,(0,-1,0,0,1,-1)),(6,(0,0,-1,0,0,0)),(6,(0,0,0,0,0,-1)),(2,(0,1,-1,0,-1,0)),(2,(0,1,0,0,-1,-1)),(2,(0,-1,0,0,0,1)),(2,(0,-1,1,0,0,0)),(2,(0,0,0,0,-1,1)),(2,(0,0,1,0,-1,0)),(2,(0,-1,-1,0,0,1)),(6,(0,-1,0,0,0,0))]
def typedRow198 : Residual := [(2,(0,-1,1,0,0,-1)),(2,(0,0,-1,0,-1,1)),(6,(0,0,0,0,-1,0)),(2,(0,0,1,0,-1,-1)),(2,(0,-1,-1,0,0,0)),(2,(0,-1,0,0,0,-1)),(2,(0,0,-1,0,-1,0)),(2,(0,0,0,0,-1,-1)),(2,(-1,-1,-1,0,1,1)),(4,(-1,-1,0,0,1,0)),(2,(-1,-1,1,0,1,-1)),(4,(-1,0,-1,0,0,1)),(8,(-1,0,0,0,0,0)),(4,(-1,0,1,0,0,-1)),(2,(-1,1,-1,0,-1,1)),(4,(-1,1,0,0,-1,0)),(2,(-1,1,1,0,-1,-1)),(2,(0,0,0,-1,0,0)),(2,(0,0,1,-1,0,-1)),(2,(0,1,0,-1,-1,0))]
def typedRow199 : Residual := [(2,(0,1,1,-1,-1,-1)),(2,(-1,-1,-1,0,1,0)),(2,(-1,-1,0,0,1,-1)),(4,(-1,0,-1,0,0,0)),(4,(-1,0,0,0,0,-1)),(2,(-1,1,-1,0,-1,0)),(2,(-1,1,0,0,-1,-1)),(2,(0,0,0,-1,0,-1)),(2,(0,1,0,-1,-1,-1)),(2,(-1,-1,-1,0,0,1)),(4,(-1,-1,0,0,0,0)),(2,(-1,-1,1,0,0,-1)),(2,(-1,0,-1,0,-1,1)),(4,(-1,0,0,0,-1,0)),(2,(-1,0,1,0,-1,-1)),(2,(0,0,0,-1,-1,0)),(2,(0,0,1,-1,-1,-1)),(2,(-1,-1,-1,0,0,0)),(2,(-1,-1,0,0,0,-1)),(2,(-1,0,-1,0,-1,0))]
def typedRow200 : Residual := [(2,(-1,0,0,0,-1,-1)),(2,(0,0,0,-1,-1,-1))]
def SixGap37CertRow11 : CertRow := ([],((typedRow197++typedRow198)++(typedRow199++typedRow200)))
def typedRow201 : LPoly := [(1,(-1,-1,-1,0,0,0)),(1,(-1,-1,-1,0,0,1)),(1,(-1,-1,-1,0,1,0)),(1,(-1,-1,-1,0,1,1)),(1,(-1,-1,-1,1,1,1)),(1,(-1,-1,0,0,0,-1)),(2,(-1,-1,0,0,0,0)),(1,(-1,-1,0,0,1,-1)),(2,(-1,-1,0,0,1,0)),(1,(-1,-1,0,1,1,0)),(1,(-1,-1,1,0,0,-1)),(1,(-1,-1,1,0,1,-1)),(1,(-1,0,-1,0,-1,0)),(1,(-1,0,-1,0,-1,1)),(2,(-1,0,-1,0,0,0)),(2,(-1,0,-1,0,0,1)),(1,(-1,0,-1,1,0,1)),(1,(-1,0,0,0,-1,-1)),(2,(-1,0,0,0,-1,0)),(2,(-1,0,0,0,0,-1))]
def typedRow202 : LPoly := [(4,(-1,0,0,0,0,0)),(1,(-1,0,0,1,0,0)),(1,(-1,0,1,0,-1,-1)),(2,(-1,0,1,0,0,-1)),(1,(-1,1,-1,0,-1,0)),(1,(-1,1,-1,0,-1,1)),(1,(-1,1,0,0,-1,-1)),(2,(-1,1,0,0,-1,0)),(1,(-1,1,1,0,-1,-1)),(1,(0,-1,-1,0,0,0)),(1,(0,-1,-1,0,0,1))]
def SixPartition37R11PLLRaw : LPoly := (typedRow201++typedRow202)
def typedRow203 : LPoly := [(1,(0,1,1,0,0,-1)),(1,(0,1,1,0,0,0)),(1,(1,-1,-1,0,1,1)),(2,(1,-1,0,0,1,0)),(1,(1,-1,0,0,1,1)),(1,(1,-1,1,0,1,-1)),(1,(1,-1,1,0,1,0)),(2,(1,0,-1,0,0,1)),(1,(1,0,-1,0,1,1)),(1,(1,0,0,-1,0,0)),(4,(1,0,0,0,0,0)),(2,(1,0,0,0,0,1)),(2,(1,0,0,0,1,0)),(1,(1,0,0,0,1,1)),(1,(1,0,1,-1,0,-1)),(2,(1,0,1,0,0,-1)),(2,(1,0,1,0,0,0)),(1,(1,0,1,0,1,-1)),(1,(1,0,1,0,1,0)),(1,(1,1,-1,0,-1,1))]
def typedRow204 : LPoly := [(1,(1,1,-1,0,0,1)),(1,(1,1,0,-1,-1,0)),(2,(1,1,0,0,-1,0)),(1,(1,1,0,0,-1,1)),(2,(1,1,0,0,0,0)),(1,(1,1,0,0,0,1)),(1,(1,1,1,-1,-1,-1)),(1,(1,1,1,0,-1,-1)),(1,(1,1,1,0,-1,0)),(1,(1,1,1,0,0,-1)),(1,(1,1,1,0,0,0))]
def SixPartition37R11PLLVal : LPoly := (typedRow203++typedRow204)

def typedRow205 : LPoly := [(1,(0,-1,-1,0,1,0)),(2,(0,-1,-1,0,1,1)),(1,(0,-1,-1,1,1,1)),(1,(0,-1,0,0,0,-1)),(3,(0,-1,0,0,0,0)),(1,(0,-1,0,0,0,1)),(1,(0,-1,0,0,1,-1)),(5,(0,-1,0,0,1,0)),(1,(0,-1,0,0,1,1)),(1,(0,-1,0,1,1,0)),(1,(0,-1,0,1,1,1)),(1,(0,-1,1,0,0,-1)),(1,(0,-1,1,0,0,0)),(2,(0,-1,1,0,1,-1)),(1,(0,-1,1,0,1,0)),(1,(0,0,-1,0,-1,0)),(1,(0,0,-1,0,-1,1)),(3,(0,0,-1,0,0,0)),(5,(0,0,-1,0,0,1)),(1,(0,0,-1,0,1,0))]
def typedRow206 : LPoly := [(1,(0,0,-1,0,1,1)),(1,(0,0,-1,1,0,1)),(1,(0,0,-1,1,1,1)),(1,(0,0,0,-1,-1,-1)),(1,(0,0,0,-1,-1,0)),(1,(0,0,0,-1,0,-1)),(1,(0,0,0,-1,0,0)),(1,(0,0,0,0,-1,-1)),(3,(0,0,0,0,-1,0)),(1,(0,0,0,0,-1,1)),(3,(0,0,0,0,0,-1))]
def SixPartition37R11PLRRaw : LPoly := (typedRow205++typedRow206)
def typedRow207 : LPoly := [(3,(0,0,0,0,0,1)),(1,(0,0,0,0,1,-1)),(3,(0,0,0,0,1,0)),(1,(0,0,0,0,1,1)),(1,(0,0,0,1,0,0)),(1,(0,0,0,1,0,1)),(1,(0,0,0,1,1,0)),(1,(0,0,0,1,1,1)),(1,(0,0,1,-1,-1,-1)),(1,(0,0,1,-1,0,-1)),(1,(0,0,1,0,-1,-1)),(1,(0,0,1,0,-1,0)),(5,(0,0,1,0,0,-1)),(3,(0,0,1,0,0,0)),(1,(0,0,1,0,1,-1)),(1,(0,0,1,0,1,0)),(1,(0,1,-1,0,-1,0)),(2,(0,1,-1,0,-1,1)),(1,(0,1,-1,0,0,0)),(1,(0,1,-1,0,0,1))]
def typedRow208 : LPoly := [(1,(0,1,0,-1,-1,-1)),(1,(0,1,0,-1,-1,0)),(1,(0,1,0,0,-1,-1)),(5,(0,1,0,0,-1,0)),(1,(0,1,0,0,-1,1)),(1,(0,1,0,0,0,-1)),(3,(0,1,0,0,0,0)),(1,(0,1,0,0,0,1)),(1,(0,1,1,-1,-1,-1)),(2,(0,1,1,0,-1,-1)),(1,(0,1,1,0,-1,0))]
def SixPartition37R11PLRVal : LPoly := (typedRow207++typedRow208)

def SixPartition37R11PLRaw : LPoly := SixPartition37R11PLLRaw++SixPartition37R11PLRRaw
def typedRow209 : LPoly := [(3,(0,0,0,0,0,1)),(1,(0,0,0,0,1,-1)),(3,(0,0,0,0,1,0)),(1,(0,0,0,0,1,1)),(1,(0,0,0,1,0,0)),(1,(0,0,0,1,0,1)),(1,(0,0,0,1,1,0)),(1,(0,0,0,1,1,1)),(1,(0,0,1,-1,-1,-1)),(1,(0,0,1,-1,0,-1)),(1,(0,0,1,0,-1,-1)),(1,(0,0,1,0,-1,0)),(5,(0,0,1,0,0,-1)),(3,(0,0,1,0,0,0)),(1,(0,0,1,0,1,-1)),(1,(0,0,1,0,1,0)),(1,(0,1,-1,0,-1,0)),(2,(0,1,-1,0,-1,1)),(1,(0,1,-1,0,0,0)),(1,(0,1,-1,0,0,1))]
def typedRow210 : LPoly := [(1,(0,1,0,-1,-1,-1)),(1,(0,1,0,-1,-1,0)),(1,(0,1,0,0,-1,-1)),(5,(0,1,0,0,-1,0)),(1,(0,1,0,0,-1,1)),(1,(0,1,0,0,0,-1)),(3,(0,1,0,0,0,0)),(1,(0,1,0,0,0,1)),(1,(0,1,1,-1,-1,-1)),(2,(0,1,1,0,-1,-1)),(1,(0,1,1,0,-1,0)),(1,(0,1,1,0,0,-1)),(1,(0,1,1,0,0,0)),(1,(1,-1,-1,0,1,1)),(2,(1,-1,0,0,1,0)),(1,(1,-1,0,0,1,1)),(1,(1,-1,1,0,1,-1)),(1,(1,-1,1,0,1,0)),(2,(1,0,-1,0,0,1)),(1,(1,0,-1,0,1,1))]
def typedRow211 : LPoly := [(1,(1,0,0,-1,0,0)),(4,(1,0,0,0,0,0)),(2,(1,0,0,0,0,1)),(2,(1,0,0,0,1,0)),(1,(1,0,0,0,1,1)),(1,(1,0,1,-1,0,-1)),(2,(1,0,1,0,0,-1)),(2,(1,0,1,0,0,0)),(1,(1,0,1,0,1,-1)),(1,(1,0,1,0,1,0)),(1,(1,1,-1,0,-1,1)),(1,(1,1,-1,0,0,1)),(1,(1,1,0,-1,-1,0)),(2,(1,1,0,0,-1,0)),(1,(1,1,0,0,-1,1)),(2,(1,1,0,0,0,0)),(1,(1,1,0,0,0,1)),(1,(1,1,1,-1,-1,-1)),(1,(1,1,1,0,-1,-1)),(1,(1,1,1,0,-1,0))]
def typedRow212 : LPoly := [(1,(1,1,1,0,0,-1)),(1,(1,1,1,0,0,0))]
def SixPartition37R11PLVal : LPoly := ((typedRow209++typedRow210)++(typedRow211++typedRow212))

def typedRow213 : LPoly := [(14,(0,0,0,0,0,0)),(3,(0,0,0,0,0,1)),(1,(0,0,0,0,1,-1)),(3,(0,0,0,0,1,0)),(1,(0,0,0,0,1,1)),(1,(0,0,0,1,0,0)),(1,(0,0,0,1,0,1)),(1,(0,0,0,1,1,0)),(1,(0,0,0,1,1,1)),(1,(0,0,1,-1,-1,-1)),(1,(0,0,1,-1,0,-1)),(1,(0,0,1,0,-1,-1)),(1,(0,0,1,0,-1,0)),(5,(0,0,1,0,0,-1)),(3,(0,0,1,0,0,0)),(1,(0,0,1,0,1,-1)),(1,(0,0,1,0,1,0)),(1,(0,1,-1,0,-1,0)),(2,(0,1,-1,0,-1,1)),(1,(0,1,-1,0,0,0))]
def typedRow214 : LPoly := [(1,(0,1,-1,0,0,1)),(1,(0,1,0,-1,-1,-1)),(1,(0,1,0,-1,-1,0)),(1,(0,1,0,0,-1,-1)),(5,(0,1,0,0,-1,0)),(1,(0,1,0,0,-1,1)),(1,(0,1,0,0,0,-1)),(3,(0,1,0,0,0,0)),(1,(0,1,0,0,0,1)),(1,(0,1,1,-1,-1,-1)),(2,(0,1,1,0,-1,-1))]
def SixPartition37R11PRLRaw : LPoly := (typedRow213++typedRow214)
def typedRow215 : LPoly := [(3,(0,0,0,0,0,1)),(1,(0,0,0,0,1,-1)),(3,(0,0,0,0,1,0)),(1,(0,0,0,0,1,1)),(1,(0,0,0,1,0,0)),(1,(0,0,0,1,0,1)),(1,(0,0,0,1,1,0)),(1,(0,0,0,1,1,1)),(1,(0,0,1,-1,-1,-1)),(1,(0,0,1,-1,0,-1)),(1,(0,0,1,0,-1,-1)),(1,(0,0,1,0,-1,0)),(5,(0,0,1,0,0,-1)),(3,(0,0,1,0,0,0)),(1,(0,0,1,0,1,-1)),(1,(0,0,1,0,1,0)),(1,(0,1,-1,0,-1,0)),(2,(0,1,-1,0,-1,1)),(1,(0,1,-1,0,0,0)),(1,(0,1,-1,0,0,1))]
def typedRow216 : LPoly := [(1,(0,1,0,-1,-1,-1)),(1,(0,1,0,-1,-1,0)),(1,(0,1,0,0,-1,-1)),(5,(0,1,0,0,-1,0)),(1,(0,1,0,0,-1,1)),(1,(0,1,0,0,0,-1)),(3,(0,1,0,0,0,0)),(1,(0,1,0,0,0,1)),(1,(0,1,1,-1,-1,-1)),(2,(0,1,1,0,-1,-1))]
def SixPartition37R11PRLVal : LPoly := (typedRow215++typedRow216)

def typedRow217 : LPoly := [(1,(0,1,1,0,-1,0)),(1,(0,1,1,0,0,-1)),(1,(0,1,1,0,0,0)),(1,(1,-1,-1,0,1,1)),(2,(1,-1,0,0,1,0)),(1,(1,-1,0,0,1,1)),(1,(1,-1,1,0,1,-1)),(1,(1,-1,1,0,1,0)),(2,(1,0,-1,0,0,1)),(1,(1,0,-1,0,1,1)),(1,(1,0,0,-1,0,0)),(4,(1,0,0,0,0,0)),(2,(1,0,0,0,0,1)),(2,(1,0,0,0,1,0)),(1,(1,0,0,0,1,1)),(1,(1,0,1,-1,0,-1)),(2,(1,0,1,0,0,-1)),(2,(1,0,1,0,0,0)),(1,(1,0,1,0,1,-1)),(1,(1,0,1,0,1,0))]
def typedRow218 : LPoly := [(1,(1,1,-1,0,-1,1)),(1,(1,1,-1,0,0,1)),(1,(1,1,0,-1,-1,0)),(2,(1,1,0,0,-1,0)),(1,(1,1,0,0,-1,1)),(2,(1,1,0,0,0,0)),(1,(1,1,0,0,0,1)),(1,(1,1,1,-1,-1,-1)),(1,(1,1,1,0,-1,-1)),(1,(1,1,1,0,-1,0)),(1,(1,1,1,0,0,-1)),(1,(1,1,1,0,0,0))]
def SixPartition37R11PRRRaw : LPoly := (typedRow217++typedRow218)
def typedRow219 : LPoly := [(1,(0,1,1,0,-1,0)),(1,(0,1,1,0,0,-1)),(1,(0,1,1,0,0,0)),(1,(1,-1,-1,0,1,1)),(2,(1,-1,0,0,1,0)),(1,(1,-1,0,0,1,1)),(1,(1,-1,1,0,1,-1)),(1,(1,-1,1,0,1,0)),(2,(1,0,-1,0,0,1)),(1,(1,0,-1,0,1,1)),(1,(1,0,0,-1,0,0)),(4,(1,0,0,0,0,0)),(2,(1,0,0,0,0,1)),(2,(1,0,0,0,1,0)),(1,(1,0,0,0,1,1)),(1,(1,0,1,-1,0,-1)),(2,(1,0,1,0,0,-1)),(2,(1,0,1,0,0,0)),(1,(1,0,1,0,1,-1)),(1,(1,0,1,0,1,0))]
def typedRow220 : LPoly := [(1,(1,1,-1,0,-1,1)),(1,(1,1,-1,0,0,1)),(1,(1,1,0,-1,-1,0)),(2,(1,1,0,0,-1,0)),(1,(1,1,0,0,-1,1)),(2,(1,1,0,0,0,0)),(1,(1,1,0,0,0,1)),(1,(1,1,1,-1,-1,-1)),(1,(1,1,1,0,-1,-1)),(1,(1,1,1,0,-1,0)),(1,(1,1,1,0,0,-1)),(1,(1,1,1,0,0,0))]
def SixPartition37R11PRRVal : LPoly := (typedRow219++typedRow220)

def SixPartition37R11PRRaw : LPoly := SixPartition37R11PRLRaw++SixPartition37R11PRRRaw
def typedRow221 : LPoly := [(3,(0,0,0,0,0,1)),(1,(0,0,0,0,1,-1)),(3,(0,0,0,0,1,0)),(1,(0,0,0,0,1,1)),(1,(0,0,0,1,0,0)),(1,(0,0,0,1,0,1)),(1,(0,0,0,1,1,0)),(1,(0,0,0,1,1,1)),(1,(0,0,1,-1,-1,-1)),(1,(0,0,1,-1,0,-1)),(1,(0,0,1,0,-1,-1)),(1,(0,0,1,0,-1,0)),(5,(0,0,1,0,0,-1)),(3,(0,0,1,0,0,0)),(1,(0,0,1,0,1,-1)),(1,(0,0,1,0,1,0)),(1,(0,1,-1,0,-1,0)),(2,(0,1,-1,0,-1,1)),(1,(0,1,-1,0,0,0)),(1,(0,1,-1,0,0,1))]
def typedRow222 : LPoly := [(1,(0,1,0,-1,-1,-1)),(1,(0,1,0,-1,-1,0)),(1,(0,1,0,0,-1,-1)),(5,(0,1,0,0,-1,0)),(1,(0,1,0,0,-1,1)),(1,(0,1,0,0,0,-1)),(3,(0,1,0,0,0,0)),(1,(0,1,0,0,0,1)),(1,(0,1,1,-1,-1,-1)),(2,(0,1,1,0,-1,-1)),(1,(0,1,1,0,-1,0)),(1,(0,1,1,0,0,-1)),(1,(0,1,1,0,0,0)),(1,(1,-1,-1,0,1,1)),(2,(1,-1,0,0,1,0)),(1,(1,-1,0,0,1,1)),(1,(1,-1,1,0,1,-1)),(1,(1,-1,1,0,1,0)),(2,(1,0,-1,0,0,1)),(1,(1,0,-1,0,1,1))]
def typedRow223 : LPoly := [(1,(1,0,0,-1,0,0)),(4,(1,0,0,0,0,0)),(2,(1,0,0,0,0,1)),(2,(1,0,0,0,1,0)),(1,(1,0,0,0,1,1)),(1,(1,0,1,-1,0,-1)),(2,(1,0,1,0,0,-1)),(2,(1,0,1,0,0,0)),(1,(1,0,1,0,1,-1)),(1,(1,0,1,0,1,0)),(1,(1,1,-1,0,-1,1)),(1,(1,1,-1,0,0,1)),(1,(1,1,0,-1,-1,0)),(2,(1,1,0,0,-1,0)),(1,(1,1,0,0,-1,1)),(2,(1,1,0,0,0,0)),(1,(1,1,0,0,0,1)),(1,(1,1,1,-1,-1,-1)),(1,(1,1,1,0,-1,-1)),(1,(1,1,1,0,-1,0))]
def typedRow224 : LPoly := [(1,(1,1,1,0,0,-1)),(1,(1,1,1,0,0,0))]
def SixPartition37R11PRVal : LPoly := ((typedRow221++typedRow222)++(typedRow223++typedRow224))

def SixPartition37R11PRaw : LPoly := SixPartition37R11PLRaw++SixPartition37R11PRRaw
def typedRow225 : LPoly := [(6,(0,0,0,0,0,1)),(2,(0,0,0,0,1,-1)),(6,(0,0,0,0,1,0)),(2,(0,0,0,0,1,1)),(2,(0,0,0,1,0,0)),(2,(0,0,0,1,0,1)),(2,(0,0,0,1,1,0)),(2,(0,0,0,1,1,1)),(2,(0,0,1,-1,-1,-1)),(2,(0,0,1,-1,0,-1)),(2,(0,0,1,0,-1,-1)),(2,(0,0,1,0,-1,0)),(10,(0,0,1,0,0,-1)),(6,(0,0,1,0,0,0)),(2,(0,0,1,0,1,-1)),(2,(0,0,1,0,1,0)),(2,(0,1,-1,0,-1,0)),(4,(0,1,-1,0,-1,1)),(2,(0,1,-1,0,0,0)),(2,(0,1,-1,0,0,1))]
def typedRow226 : LPoly := [(2,(0,1,0,-1,-1,-1)),(2,(0,1,0,-1,-1,0)),(2,(0,1,0,0,-1,-1)),(10,(0,1,0,0,-1,0)),(2,(0,1,0,0,-1,1)),(2,(0,1,0,0,0,-1)),(6,(0,1,0,0,0,0)),(2,(0,1,0,0,0,1)),(2,(0,1,1,-1,-1,-1)),(4,(0,1,1,0,-1,-1)),(2,(0,1,1,0,-1,0)),(2,(0,1,1,0,0,-1)),(2,(0,1,1,0,0,0)),(2,(1,-1,-1,0,1,1)),(4,(1,-1,0,0,1,0)),(2,(1,-1,0,0,1,1)),(2,(1,-1,1,0,1,-1)),(2,(1,-1,1,0,1,0)),(4,(1,0,-1,0,0,1)),(2,(1,0,-1,0,1,1))]
def typedRow227 : LPoly := [(2,(1,0,0,-1,0,0)),(8,(1,0,0,0,0,0)),(4,(1,0,0,0,0,1)),(4,(1,0,0,0,1,0)),(2,(1,0,0,0,1,1)),(2,(1,0,1,-1,0,-1)),(4,(1,0,1,0,0,-1)),(4,(1,0,1,0,0,0)),(2,(1,0,1,0,1,-1)),(2,(1,0,1,0,1,0)),(2,(1,1,-1,0,-1,1)),(2,(1,1,-1,0,0,1)),(2,(1,1,0,-1,-1,0)),(4,(1,1,0,0,-1,0)),(2,(1,1,0,0,-1,1)),(4,(1,1,0,0,0,0)),(2,(1,1,0,0,0,1)),(2,(1,1,1,-1,-1,-1)),(2,(1,1,1,0,-1,-1)),(2,(1,1,1,0,-1,0))]
def typedRow228 : LPoly := [(2,(1,1,1,0,0,-1)),(2,(1,1,1,0,0,0))]
def SixPartition37R11PVal : LPoly := ((typedRow225++typedRow226)++(typedRow227++typedRow228))

def typedRow229 : LPoly := [(10,(0,0,1,0,0,-1)),(4,(0,1,-1,0,-1,1)),(10,(0,1,0,0,-1,0)),(4,(0,1,1,0,-1,-1)),(2,(1,0,0,-1,0,0)),(2,(1,0,1,-1,0,-1)),(2,(1,1,0,-1,-1,0)),(2,(1,1,1,-1,-1,-1)),(2,(0,-1,-1,0,1,0)),(2,(0,-1,0,0,1,-1)),(6,(0,0,-1,0,0,0)),(6,(0,0,0,0,0,-1)),(2,(0,1,-1,0,-1,0)),(2,(0,1,0,0,-1,-1)),(2,(0,-1,0,0,0,1)),(2,(0,-1,1,0,0,0)),(2,(0,0,0,0,-1,1)),(2,(0,0,1,0,-1,0)),(2,(0,-1,-1,0,0,1)),(6,(0,-1,0,0,0,0))]
def typedRow230 : LPoly := [(2,(0,-1,1,0,0,-1)),(2,(0,0,-1,0,-1,1)),(6,(0,0,0,0,-1,0)),(2,(0,0,1,0,-1,-1)),(2,(0,-1,-1,0,0,0)),(2,(0,-1,0,0,0,-1)),(2,(0,0,-1,0,-1,0)),(2,(0,0,0,0,-1,-1)),(2,(-1,-1,-1,0,1,1)),(4,(-1,-1,0,0,1,0)),(2,(-1,-1,1,0,1,-1))]
def SixPartition37R11QLRaw : LPoly := (typedRow229++typedRow230)
def typedRow231 : LPoly := [(6,(0,0,0,0,0,1)),(2,(0,0,0,0,1,-1)),(6,(0,0,0,0,1,0)),(2,(0,0,0,0,1,1)),(2,(0,0,1,0,-1,-1)),(2,(0,0,1,0,-1,0)),(10,(0,0,1,0,0,-1)),(6,(0,0,1,0,0,0)),(2,(0,0,1,0,1,-1)),(2,(0,0,1,0,1,0)),(2,(0,1,-1,0,-1,0)),(4,(0,1,-1,0,-1,1)),(2,(0,1,-1,0,0,0)),(2,(0,1,-1,0,0,1)),(2,(0,1,0,0,-1,-1)),(10,(0,1,0,0,-1,0)),(2,(0,1,0,0,-1,1)),(2,(0,1,0,0,0,-1)),(6,(0,1,0,0,0,0)),(2,(0,1,0,0,0,1))]
def typedRow232 : LPoly := [(4,(0,1,1,0,-1,-1)),(2,(0,1,1,0,-1,0)),(2,(0,1,1,0,0,-1)),(2,(0,1,1,0,0,0)),(2,(1,0,0,-1,0,0)),(2,(1,0,1,-1,0,-1)),(2,(1,1,-1,0,-1,1)),(2,(1,1,0,-1,-1,0)),(4,(1,1,0,0,-1,0)),(2,(1,1,1,-1,-1,-1)),(2,(1,1,1,0,-1,-1))]
def SixPartition37R11QLVal : LPoly := (typedRow231++typedRow232)

def typedRow233 : LPoly := [(4,(-1,0,-1,0,0,1)),(8,(-1,0,0,0,0,0)),(4,(-1,0,1,0,0,-1)),(2,(-1,1,-1,0,-1,1)),(4,(-1,1,0,0,-1,0)),(2,(-1,1,1,0,-1,-1)),(2,(0,0,0,-1,0,0)),(2,(0,0,1,-1,0,-1)),(2,(0,1,0,-1,-1,0)),(2,(0,1,1,-1,-1,-1)),(2,(-1,-1,-1,0,1,0)),(2,(-1,-1,0,0,1,-1)),(4,(-1,0,-1,0,0,0)),(4,(-1,0,0,0,0,-1)),(2,(-1,1,-1,0,-1,0)),(2,(-1,1,0,0,-1,-1)),(2,(0,0,0,-1,0,-1)),(2,(0,1,0,-1,-1,-1)),(2,(-1,-1,-1,0,0,1)),(4,(-1,-1,0,0,0,0))]
def typedRow234 : LPoly := [(2,(-1,-1,1,0,0,-1)),(2,(-1,0,-1,0,-1,1)),(4,(-1,0,0,0,-1,0)),(2,(-1,0,1,0,-1,-1)),(2,(0,0,0,-1,-1,0)),(2,(0,0,1,-1,-1,-1)),(2,(-1,-1,-1,0,0,0)),(2,(-1,-1,0,0,0,-1)),(2,(-1,0,-1,0,-1,0)),(2,(-1,0,0,0,-1,-1)),(2,(0,0,0,-1,-1,-1))]
def SixPartition37R11QRRaw : LPoly := (typedRow233++typedRow234)
def typedRow235 : LPoly := [(2,(0,0,0,1,0,0)),(2,(0,0,0,1,0,1)),(2,(0,0,0,1,1,0)),(2,(0,0,0,1,1,1)),(2,(0,0,1,-1,-1,-1)),(2,(0,0,1,-1,0,-1)),(2,(0,1,0,-1,-1,-1)),(2,(0,1,0,-1,-1,0)),(2,(0,1,1,-1,-1,-1)),(2,(1,-1,-1,0,1,1)),(4,(1,-1,0,0,1,0)),(2,(1,-1,0,0,1,1)),(2,(1,-1,1,0,1,-1)),(2,(1,-1,1,0,1,0)),(4,(1,0,-1,0,0,1)),(2,(1,0,-1,0,1,1)),(8,(1,0,0,0,0,0)),(4,(1,0,0,0,0,1)),(4,(1,0,0,0,1,0)),(2,(1,0,0,0,1,1))]
def typedRow236 : LPoly := [(4,(1,0,1,0,0,-1)),(4,(1,0,1,0,0,0)),(2,(1,0,1,0,1,-1)),(2,(1,0,1,0,1,0)),(2,(1,1,-1,0,0,1)),(2,(1,1,0,0,-1,1)),(4,(1,1,0,0,0,0)),(2,(1,1,0,0,0,1)),(2,(1,1,1,0,-1,0)),(2,(1,1,1,0,0,-1)),(2,(1,1,1,0,0,0))]
def SixPartition37R11QRVal : LPoly := (typedRow235++typedRow236)

def SixPartition37R11QRaw : LPoly := SixPartition37R11QLRaw++SixPartition37R11QRRaw
def typedRow237 : LPoly := [(6,(0,0,0,0,0,1)),(2,(0,0,0,0,1,-1)),(6,(0,0,0,0,1,0)),(2,(0,0,0,0,1,1)),(2,(0,0,0,1,0,0)),(2,(0,0,0,1,0,1)),(2,(0,0,0,1,1,0)),(2,(0,0,0,1,1,1)),(2,(0,0,1,-1,-1,-1)),(2,(0,0,1,-1,0,-1)),(2,(0,0,1,0,-1,-1)),(2,(0,0,1,0,-1,0)),(10,(0,0,1,0,0,-1)),(6,(0,0,1,0,0,0)),(2,(0,0,1,0,1,-1)),(2,(0,0,1,0,1,0)),(2,(0,1,-1,0,-1,0)),(4,(0,1,-1,0,-1,1)),(2,(0,1,-1,0,0,0)),(2,(0,1,-1,0,0,1))]
def typedRow238 : LPoly := [(2,(0,1,0,-1,-1,-1)),(2,(0,1,0,-1,-1,0)),(2,(0,1,0,0,-1,-1)),(10,(0,1,0,0,-1,0)),(2,(0,1,0,0,-1,1)),(2,(0,1,0,0,0,-1)),(6,(0,1,0,0,0,0)),(2,(0,1,0,0,0,1)),(2,(0,1,1,-1,-1,-1)),(4,(0,1,1,0,-1,-1)),(2,(0,1,1,0,-1,0)),(2,(0,1,1,0,0,-1)),(2,(0,1,1,0,0,0)),(2,(1,-1,-1,0,1,1)),(4,(1,-1,0,0,1,0)),(2,(1,-1,0,0,1,1)),(2,(1,-1,1,0,1,-1)),(2,(1,-1,1,0,1,0)),(4,(1,0,-1,0,0,1)),(2,(1,0,-1,0,1,1))]
def typedRow239 : LPoly := [(2,(1,0,0,-1,0,0)),(8,(1,0,0,0,0,0)),(4,(1,0,0,0,0,1)),(4,(1,0,0,0,1,0)),(2,(1,0,0,0,1,1)),(2,(1,0,1,-1,0,-1)),(4,(1,0,1,0,0,-1)),(4,(1,0,1,0,0,0)),(2,(1,0,1,0,1,-1)),(2,(1,0,1,0,1,0)),(2,(1,1,-1,0,-1,1)),(2,(1,1,-1,0,0,1)),(2,(1,1,0,-1,-1,0)),(4,(1,1,0,0,-1,0)),(2,(1,1,0,0,-1,1)),(4,(1,1,0,0,0,0)),(2,(1,1,0,0,0,1)),(2,(1,1,1,-1,-1,-1)),(2,(1,1,1,0,-1,-1)),(2,(1,1,1,0,-1,0))]
def typedRow240 : LPoly := [(2,(1,1,1,0,0,-1)),(2,(1,1,1,0,0,0))]
def SixPartition37R11QVal : LPoly := ((typedRow237++typedRow238)++(typedRow239++typedRow240))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition37R11PLLEq : normGapFuel 123 SixPartition37R11PLLRaw = SixPartition37R11PLLVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition37R11PLREq : normGapFuel 123 SixPartition37R11PLRRaw = SixPartition37R11PLRVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition37R11PLEq : normGapFuel 124 SixPartition37R11PLRaw = SixPartition37R11PLVal := by
  change addLP (normGapFuel 123 SixPartition37R11PLLRaw) (normGapFuel 123 SixPartition37R11PLRRaw) = SixPartition37R11PLVal
  rw [SixPartition37R11PLLEq,SixPartition37R11PLREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition37R11PRLEq : normGapFuel 123 SixPartition37R11PRLRaw = SixPartition37R11PRLVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition37R11PRREq : normGapFuel 123 SixPartition37R11PRRRaw = SixPartition37R11PRRVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition37R11PREq : normGapFuel 124 SixPartition37R11PRRaw = SixPartition37R11PRVal := by
  change addLP (normGapFuel 123 SixPartition37R11PRLRaw) (normGapFuel 123 SixPartition37R11PRRRaw) = SixPartition37R11PRVal
  rw [SixPartition37R11PRLEq,SixPartition37R11PRREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition37R11PEq : normGapFuel 125 SixPartition37R11PRaw = SixPartition37R11PVal := by
  change addLP (normGapFuel 124 SixPartition37R11PLRaw) (normGapFuel 124 SixPartition37R11PRRaw) = SixPartition37R11PVal
  rw [SixPartition37R11PLEq,SixPartition37R11PREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition37R11QLEq : normGapFuel 61 SixPartition37R11QLRaw = SixPartition37R11QLVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition37R11QREq : normGapFuel 61 SixPartition37R11QRRaw = SixPartition37R11QRVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition37R11QEq : normGapFuel 62 SixPartition37R11QRaw = SixPartition37R11QVal := by
  change addLP (normGapFuel 61 SixPartition37R11QLRaw) (normGapFuel 61 SixPartition37R11QRRaw) = SixPartition37R11QVal
  rw [SixPartition37R11QLEq,SixPartition37R11QREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixGap37CompRow11 : normGapLP SixGap37Row11=normGapLP (compLP SixGap37CertRow11.1 SixGap37CertRow11.2) := by
  change normGapFuel 125 SixPartition37R11PRaw=normGapFuel 62 SixPartition37R11QRaw
  rw [SixPartition37R11PEq,SixPartition37R11QEq]
  rfl

def SixGap37UP : UPoly := [(0, SixGap37Row0),(1, SixGap37Row1),(2, SixGap37Row2),(3, SixGap37Row3),(4, SixGap37Row4),(5, SixGap37Row5),(6, SixGap37Row6),(7, SixGap37Row7),(8, SixGap37Row8),(9, SixGap37Row9),(10, SixGap37Row10),(11, SixGap37Row11)]
def SixGap37Cert : List CertRow := [SixGap37CertRow0, SixGap37CertRow1, SixGap37CertRow2, SixGap37CertRow3, SixGap37CertRow4, SixGap37CertRow5, SixGap37CertRow6, SixGap37CertRow7, SixGap37CertRow8, SixGap37CertRow9, SixGap37CertRow10, SixGap37CertRow11]
set_option maxRecDepth 8192 in
lemma SixGap37CompEq : normUP SixGap37UP = normCert SixGap37Cert := by
  change [normGapLP SixGap37Row0, normGapLP SixGap37Row1, normGapLP SixGap37Row2, normGapLP SixGap37Row3, normGapLP SixGap37Row4, normGapLP SixGap37Row5, normGapLP SixGap37Row6, normGapLP SixGap37Row7, normGapLP SixGap37Row8, normGapLP SixGap37Row9, normGapLP SixGap37Row10, normGapLP SixGap37Row11] =
    [normGapLP (compLP SixGap37CertRow0.1 SixGap37CertRow0.2), normGapLP (compLP SixGap37CertRow1.1 SixGap37CertRow1.2), normGapLP (compLP SixGap37CertRow2.1 SixGap37CertRow2.2), normGapLP (compLP SixGap37CertRow3.1 SixGap37CertRow3.2), normGapLP (compLP SixGap37CertRow4.1 SixGap37CertRow4.2), normGapLP (compLP SixGap37CertRow5.1 SixGap37CertRow5.2), normGapLP (compLP SixGap37CertRow6.1 SixGap37CertRow6.2), normGapLP (compLP SixGap37CertRow7.1 SixGap37CertRow7.2), normGapLP (compLP SixGap37CertRow8.1 SixGap37CertRow8.2), normGapLP (compLP SixGap37CertRow9.1 SixGap37CertRow9.2), normGapLP (compLP SixGap37CertRow10.1 SixGap37CertRow10.2), normGapLP (compLP SixGap37CertRow11.1 SixGap37CertRow11.2)]
  rw [SixGap37CompRow0, SixGap37CompRow1, SixGap37CompRow2, SixGap37CompRow3, SixGap37CompRow4, SixGap37CompRow5, SixGap37CompRow6, SixGap37CompRow7, SixGap37CompRow8, SixGap37CompRow9, SixGap37CompRow10, SixGap37CompRow11]
end Astra2.BenzenoidSix
end

section

namespace Astra2.BenzenoidSix
local instance BenzenoidSixDet37RootFactoredV1UPDec : DecidableEq UPoly := upDecEq
def SixDet37M (i k : Fin 11) : Entry :=
  match i.val, k.val with
  | 0, 0 => Entry.diag 2
  | 0, 1 => Entry.off (0, 0, 0, 0, 0, 0)
  | 0, 3 => Entry.off (0, -1, 0, 0, 0, 0)
  | 0, 4 => Entry.off (0, 0, 0, 0, 0, 0)
  | 1, 0 => Entry.off (0, 0, 0, 0, 0, 0)
  | 1, 1 => Entry.diag 2
  | 1, 2 => Entry.off (0, 0, 0, 0, -1, 0)
  | 1, 3 => Entry.off (0, -1, 0, 0, 0, 0)
  | 2, 1 => Entry.off (0, 0, 0, 0, 1, 0)
  | 2, 2 => Entry.diag 2
  | 2, 3 => Entry.off (0, 0, 0, 0, 0, 0)
  | 2, 9 => Entry.off (0, 0, 0, -1, 0, 0)
  | 3, 0 => Entry.off (0, 1, 0, 0, 0, 0)
  | 3, 1 => Entry.off (0, 1, 0, 0, 0, 0)
  | 3, 2 => Entry.off (0, 0, 0, 0, 0, 0)
  | 3, 3 => Entry.diag 3
  | 3, 4 => Entry.off (0, 0, 0, 0, 0, 0)
  | 3, 7 => Entry.off (-1, 0, 0, 0, 0, 0)
  | 3, 9 => Entry.off (0, 0, 0, -1, 0, 0)
  | 4, 0 => Entry.off (0, 0, 0, 0, 0, 0)
  | 4, 3 => Entry.off (0, 0, 0, 0, 0, 0)
  | 4, 4 => Entry.diag 3
  | 4, 5 => Entry.off (0, 0, 0, 0, 0, 0)
  | 4, 7 => Entry.off (-1, 0, 0, 0, 0, 0)
  | 5, 4 => Entry.off (0, 0, 0, 0, 0, 0)
  | 5, 5 => Entry.diag 2
  | 5, 6 => Entry.off (0, 0, 0, 0, 0, 0)
  | 5, 7 => Entry.off (0, 0, 0, 0, 0, 0)
  | 6, 5 => Entry.off (0, 0, 0, 0, 0, 0)
  | 6, 6 => Entry.diag 2
  | 6, 7 => Entry.off (0, 0, 0, 0, 0, 0)
  | 6, 8 => Entry.off (0, 0, 0, 0, 0, 0)
  | 7, 3 => Entry.off (1, 0, 0, 0, 0, 0)
  | 7, 4 => Entry.off (1, 0, 0, 0, 0, 0)
  | 7, 5 => Entry.off (0, 0, 0, 0, 0, 0)
  | 7, 6 => Entry.off (0, 0, 0, 0, 0, 0)
  | 7, 7 => Entry.diag 3
  | 7, 8 => Entry.off (0, 0, -1, 0, 0, 0)
  | 7, 9 => Entry.off (0, 0, 0, 0, 0, 0)
  | 8, 6 => Entry.off (0, 0, 0, 0, 0, 0)
  | 8, 7 => Entry.off (0, 0, 1, 0, 0, 0)
  | 8, 8 => Entry.diag 3
  | 8, 9 => Entry.off (0, 0, 1, 0, 0, 0)
  | 8, 10 => Entry.off (0, 0, 0, 0, 0, 0)
  | 9, 2 => Entry.off (0, 0, 0, 1, 0, 0)
  | 9, 3 => Entry.off (0, 0, 0, 1, 0, 0)
  | 9, 7 => Entry.off (0, 0, 0, 0, 0, 0)
  | 9, 8 => Entry.off (0, 0, -1, 0, 0, 0)
  | 9, 9 => Entry.diag 3
  | 9, 10 => Entry.off (0, 0, 0, 0, 0, -1)
  | 10, 8 => Entry.off (0, 0, 0, 0, 0, 0)
  | 10, 9 => Entry.off (0, 0, 0, 0, 0, 1)
  | 10, 10 => Entry.diag 2
  | _, _ => Entry.zero
def SixDet37UP : UPoly := SixGap37UP
def SixDet37S7_5_6_7_10Val : UPoly := [(3,[(1,(0,0,0,0,0,0))]),(4,[(2,(0,0,0,0,0,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet37S7_5_6_7_10 : detFuel 4 SixDet37M [5, 6, 7, 10] 7 = SixDet37S7_5_6_7_10Val := by
  all_goals decide +kernel

def SixDet37S7_5_6_8_10Val : UPoly := [(3,[(1,(0,0,1,0,0,0))]),(4,[(-1,(0,0,0,0,0,1)),(2,(0,0,1,0,0,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet37S7_5_6_8_10 : detFuel 4 SixDet37M [5, 6, 8, 10] 7 = SixDet37S7_5_6_8_10Val := by
  all_goals decide +kernel

def SixDet37S7_5_7_8_10Val : UPoly := [(2,[(-1,(0,0,0,0,0,0))]),(3,[(-4,(0,0,0,0,0,0))]),(4,[(-1,(0,0,-1,0,0,1)),(-3,(0,0,0,0,0,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet37S7_5_7_8_10 : detFuel 4 SixDet37M [5, 7, 8, 10] 7 = SixDet37S7_5_7_8_10Val := by
  all_goals decide +kernel

def SixDet37S7_5_7_9_10Val : UPoly := [(2,[(1,(0,0,-1,0,0,0))]),(3,[(4,(0,0,-1,0,0,0))]),(4,[(3,(0,0,-1,0,0,0)),(1,(0,0,0,0,0,-1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet37S7_5_7_9_10 : detFuel 4 SixDet37M [5, 7, 9, 10] 7 = SixDet37S7_5_7_9_10Val := by
  all_goals decide +kernel

def SixDet37S7_5_8_9_10Val : UPoly := [(1,[(1,(0,0,0,0,0,0))]),(2,[(8,(0,0,0,0,0,0))]),(3,[(18,(0,0,0,0,0,0))]),(4,[(1,(0,0,-1,0,0,1)),(10,(0,0,0,0,0,0)),(1,(0,0,1,0,0,-1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet37S7_5_8_9_10 : detFuel 4 SixDet37M [5, 8, 9, 10] 7 = SixDet37S7_5_8_9_10Val := by
  all_goals decide +kernel

def SixDet37S7_6_7_8_10Val : UPoly := [(2,[(-1,(0,0,0,0,0,0)),(-1,(0,0,1,0,0,0))]),(3,[(-4,(0,0,0,0,0,0)),(1,(0,0,0,0,0,1)),(-4,(0,0,1,0,0,0))]),(4,[(-1,(0,0,-1,0,0,1)),(-3,(0,0,0,0,0,0)),(3,(0,0,0,0,0,1)),(-4,(0,0,1,0,0,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet37S7_6_7_8_10 : detFuel 4 SixDet37M [6, 7, 8, 10] 7 = SixDet37S7_6_7_8_10Val := by
  all_goals decide +kernel

def SixDet37S7_6_7_9_10Val : UPoly := [(1,[(-1,(0,0,0,0,0,0))]),(2,[(1,(0,0,-1,0,0,0)),(-8,(0,0,0,0,0,0))]),(3,[(4,(0,0,-1,0,0,0)),(-19,(0,0,0,0,0,0))]),(4,[(3,(0,0,-1,0,0,0)),(1,(0,0,0,0,0,-1)),(-13,(0,0,0,0,0,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet37S7_6_7_9_10 : detFuel 4 SixDet37M [6, 7, 9, 10] 7 = SixDet37S7_6_7_9_10Val := by
  all_goals decide +kernel

def SixDet37S7_6_8_9_10Val : UPoly := [(1,[(1,(0,0,0,0,0,0))]),(2,[(8,(0,0,0,0,0,0)),(-1,(0,0,1,0,0,0))]),(3,[(18,(0,0,0,0,0,0)),(-4,(0,0,1,0,0,0))]),(4,[(1,(0,0,-1,0,0,1)),(10,(0,0,0,0,0,0)),(-1,(0,0,0,0,0,1)),(1,(0,0,1,0,0,-1)),(-3,(0,0,1,0,0,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet37S7_6_8_9_10 : detFuel 4 SixDet37M [6, 8, 9, 10] 7 = SixDet37S7_6_8_9_10Val := by
  all_goals decide +kernel

def SixDet37S7_7_8_9_10Val : UPoly := [(0,[(1,(0,0,0,0,0,0))]),(1,[(11,(0,0,0,0,0,0))]),(2,[(40,(0,0,0,0,0,0))]),(3,[(1,(0,0,-1,0,0,1)),(56,(0,0,0,0,0,0)),(1,(0,0,1,0,0,-1))]),(4,[(2,(0,0,-1,0,0,1)),(24,(0,0,0,0,0,0)),(2,(0,0,1,0,0,-1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet37S7_7_8_9_10 : detFuel 4 SixDet37M [7, 8, 9, 10] 7 = SixDet37S7_7_8_9_10Val := by
  all_goals decide +kernel

def SixDet37S6_2_4_6_8_10Val : UPoly := [(2,[(1,(-1,0,0,-1,0,0))]),(3,[(7,(-1,0,0,-1,0,0))]),(4,[(14,(-1,0,0,-1,0,0))]),(5,[(8,(-1,0,0,-1,0,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet37S6_2_4_6_8_10 : detFuel 5 SixDet37M [2, 4, 6, 8, 10] 6 = SixDet37S6_2_4_6_8_10Val := by
  all_goals decide +kernel

def SixDet37S6_2_4_7_8_10Val : UPoly := [(3,[(1,(-1,0,0,-1,0,0))]),(4,[(-1,(-1,0,-1,-1,0,0)),(5,(-1,0,0,-1,0,0))]),(5,[(-2,(-1,0,-1,-1,0,0)),(5,(-1,0,0,-1,0,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet37S6_2_4_7_8_10 : detFuel 5 SixDet37M [2, 4, 7, 8, 10] 6 = SixDet37S6_2_4_7_8_10Val := by
  all_goals decide +kernel

def SixDet37S6_2_5_6_8_10Val : UPoly := [(2,[(1,(0,0,0,-1,0,0))]),(3,[(6,(0,0,0,-1,0,0))]),(4,[(9,(0,0,0,-1,0,0)),(1,(0,0,1,-1,0,0))]),(5,[(3,(0,0,0,-1,0,0)),(2,(0,0,1,-1,0,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet37S6_2_5_6_8_10 : detFuel 5 SixDet37M [2, 5, 6, 8, 10] 6 = SixDet37S6_2_5_6_8_10Val := by
  all_goals decide +kernel

def SixDet37S6_2_5_7_8_10Val : UPoly := [(2,[(-1,(0,0,0,-1,0,0))]),(3,[(-7,(0,0,0,-1,0,0))]),(4,[(-1,(0,0,-1,-1,0,0)),(-14,(0,0,0,-1,0,0))]),(5,[(-2,(0,0,-1,-1,0,0)),(-8,(0,0,0,-1,0,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet37S6_2_5_7_8_10 : detFuel 5 SixDet37M [2, 5, 7, 8, 10] 6 = SixDet37S6_2_5_7_8_10Val := by
  all_goals decide +kernel

def SixDet37S6_2_6_7_8_10Val : UPoly := [(1,[(-1,(0,0,0,-1,0,0))]),(2,[(-10,(0,0,0,-1,0,0))]),(3,[(-33,(0,0,0,-1,0,0))]),(4,[(-1,(0,0,-1,-1,0,0)),(-41,(0,0,0,-1,0,0)),(-1,(0,0,1,-1,0,0))]),(5,[(-2,(0,0,-1,-1,0,0)),(-15,(0,0,0,-1,0,0)),(-2,(0,0,1,-1,0,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet37S6_2_6_7_8_10 : detFuel 5 SixDet37M [2, 6, 7, 8, 10] 6 = SixDet37S6_2_6_7_8_10Val := by
  all_goals decide +kernel

def SixDet37S6_3_4_5_8_10Val : UPoly := [(3,[(1,(-1,0,0,-1,0,0))]),(4,[(5,(-1,0,0,-1,0,0))]),(5,[(5,(-1,0,0,-1,0,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet37S6_3_4_5_8_10 : detFuel 5 SixDet37M [3, 4, 5, 8, 10] 6 = SixDet37S6_3_4_5_8_10Val := by
  all_goals decide +kernel

def SixDet37S6_3_4_6_8_10Val : UPoly := [(2,[(1,(-1,0,0,-1,0,0))]),(3,[(7,(-1,0,0,-1,0,0))]),(4,[(14,(-1,0,0,-1,0,0))]),(5,[(8,(-1,0,0,-1,0,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet37S6_3_4_6_8_10 : detFuel 5 SixDet37M [3, 4, 6, 8, 10] 6 = SixDet37S6_3_4_6_8_10Val := by
  all_goals decide +kernel

def SixDet37S6_3_4_7_8_10Val : UPoly := [(3,[(1,(-1,0,0,-1,0,0))]),(4,[(-1,(-1,0,-1,-1,0,0)),(5,(-1,0,0,-1,0,0))]),(5,[(-2,(-1,0,-1,-1,0,0)),(5,(-1,0,0,-1,0,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet37S6_3_4_7_8_10 : detFuel 5 SixDet37M [3, 4, 7, 8, 10] 6 = SixDet37S6_3_4_7_8_10Val := by
  all_goals decide +kernel

def SixDet37S6_3_5_6_8_10Val : UPoly := [(2,[(1,(0,0,0,-1,0,0))]),(3,[(6,(0,0,0,-1,0,0))]),(4,[(-1,(-1,0,1,0,0,0)),(9,(0,0,0,-1,0,0)),(1,(0,0,1,-1,0,0))]),(5,[(1,(-1,0,0,0,0,1)),(-2,(-1,0,1,0,0,0)),(3,(0,0,0,-1,0,0)),(2,(0,0,1,-1,0,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet37S6_3_5_6_8_10 : detFuel 5 SixDet37M [3, 5, 6, 8, 10] 6 = SixDet37S6_3_5_6_8_10Val := by
  all_goals decide +kernel

def SixDet37S6_3_5_7_8_10Val : UPoly := [(2,[(-1,(0,0,0,-1,0,0))]),(3,[(1,(-1,0,0,0,0,0)),(-7,(0,0,0,-1,0,0))]),(4,[(4,(-1,0,0,0,0,0)),(-1,(0,0,-1,-1,0,0)),(-14,(0,0,0,-1,0,0))]),(5,[(1,(-1,0,-1,0,0,1)),(3,(-1,0,0,0,0,0)),(-2,(0,0,-1,-1,0,0)),(-8,(0,0,0,-1,0,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet37S6_3_5_7_8_10 : detFuel 5 SixDet37M [3, 5, 7, 8, 10] 6 = SixDet37S6_3_5_7_8_10Val := by
  all_goals decide +kernel

def SixDet37S6_3_5_8_9_10Val : UPoly := [(2,[(-1,(-1,0,0,0,0,0))]),(3,[(-8,(-1,0,0,0,0,0)),(1,(0,0,0,-1,0,0))]),(4,[(-18,(-1,0,0,0,0,0)),(1,(0,0,-1,-1,0,0)),(4,(0,0,0,-1,0,0))]),(5,[(-1,(-1,0,-1,0,0,1)),(-10,(-1,0,0,0,0,0)),(-1,(-1,0,1,0,0,-1)),(2,(0,0,-1,-1,0,0)),(-1,(0,0,0,-1,0,-1)),(3,(0,0,0,-1,0,0)),(1,(0,0,1,-1,0,-1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet37S6_3_5_8_9_10 : detFuel 5 SixDet37M [3, 5, 8, 9, 10] 6 = SixDet37S6_3_5_8_9_10Val := by
  all_goals decide +kernel

def SixDet37S6_3_6_7_8_10Val : UPoly := [(1,[(-1,(0,0,0,-1,0,0))]),(2,[(1,(-1,0,0,0,0,0)),(-10,(0,0,0,-1,0,0))]),(3,[(6,(-1,0,0,0,0,0)),(-33,(0,0,0,-1,0,0))]),(4,[(1,(-1,0,-1,0,0,1)),(10,(-1,0,0,0,0,0)),(1,(-1,0,1,0,0,0)),(-1,(0,0,-1,-1,0,0)),(-41,(0,0,0,-1,0,0)),(-1,(0,0,1,-1,0,0))]),(5,[(2,(-1,0,-1,0,0,1)),(4,(-1,0,0,0,0,0)),(-1,(-1,0,0,0,0,1)),(2,(-1,0,1,0,0,0)),(-2,(0,0,-1,-1,0,0)),(-15,(0,0,0,-1,0,0)),(-2,(0,0,1,-1,0,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet37S6_3_6_7_8_10 : detFuel 5 SixDet37M [3, 6, 7, 8, 10] 6 = SixDet37S6_3_6_7_8_10Val := by
  all_goals decide +kernel

def SixDet37S6_3_6_8_9_10Val : UPoly := [(1,[(-1,(-1,0,0,0,0,0))]),(2,[(-10,(-1,0,0,0,0,0)),(1,(0,0,0,-1,0,0))]),(3,[(-33,(-1,0,0,0,0,0)),(6,(0,0,0,-1,0,0))]),(4,[(-1,(-1,0,-1,0,0,1)),(-41,(-1,0,0,0,0,0)),(-1,(-1,0,1,0,0,-1)),(1,(0,0,-1,-1,0,0)),(10,(0,0,0,-1,0,0)),(1,(0,0,1,-1,0,-1))]),(5,[(-2,(-1,0,-1,0,0,1)),(-15,(-1,0,0,0,0,0)),(-2,(-1,0,1,0,0,-1)),(2,(0,0,-1,-1,0,0)),(-1,(0,0,0,-1,0,-1)),(4,(0,0,0,-1,0,0)),(2,(0,0,1,-1,0,-1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet37S6_3_6_8_9_10 : detFuel 5 SixDet37M [3, 6, 8, 9, 10] 6 = SixDet37S6_3_6_8_9_10Val := by
  all_goals decide +kernel

def SixDet37S6_3_7_8_9_10Val : UPoly := [(2,[(-1,(-1,0,0,0,0,0))]),(3,[(1,(-1,0,-1,0,0,0)),(-8,(-1,0,0,0,0,0)),(1,(0,0,-1,-1,0,0)),(1,(0,0,0,-1,0,0))]),(4,[(4,(-1,0,-1,0,0,0)),(-18,(-1,0,0,0,0,0)),(4,(0,0,-1,-1,0,0)),(-1,(0,0,0,-1,0,-1)),(4,(0,0,0,-1,0,0))]),(5,[(3,(-1,0,-1,0,0,0)),(-1,(-1,0,-1,0,0,1)),(1,(-1,0,0,0,0,-1)),(-10,(-1,0,0,0,0,0)),(-1,(-1,0,1,0,0,-1)),(4,(0,0,-1,-1,0,0)),(-3,(0,0,0,-1,0,-1)),(3,(0,0,0,-1,0,0)),(1,(0,0,1,-1,0,-1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet37S6_3_7_8_9_10 : detFuel 5 SixDet37M [3, 7, 8, 9, 10] 6 = SixDet37S6_3_7_8_9_10Val := by
  all_goals decide +kernel

def SixDet37S6_4_5_6_8_10Val : UPoly := [(4,[(-1,(-1,0,1,0,0,0))]),(5,[(1,(-1,0,0,0,0,1)),(-2,(-1,0,1,0,0,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet37S6_4_5_6_8_10 : detFuel 5 SixDet37M [4, 5, 6, 8, 10] 6 = SixDet37S6_4_5_6_8_10Val := by
  all_goals decide +kernel

def SixDet37S6_4_5_7_8_10Val : UPoly := [(3,[(1,(-1,0,0,0,0,0))]),(4,[(4,(-1,0,0,0,0,0))]),(5,[(1,(-1,0,-1,0,0,1)),(3,(-1,0,0,0,0,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet37S6_4_5_7_8_10 : detFuel 5 SixDet37M [4, 5, 7, 8, 10] 6 = SixDet37S6_4_5_7_8_10Val := by
  all_goals decide +kernel

def SixDet37S6_4_5_8_9_10Val : UPoly := [(2,[(-1,(-1,0,0,0,0,0))]),(3,[(-8,(-1,0,0,0,0,0))]),(4,[(-18,(-1,0,0,0,0,0))]),(5,[(-1,(-1,0,-1,0,0,1)),(-10,(-1,0,0,0,0,0)),(-1,(-1,0,1,0,0,-1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet37S6_4_5_8_9_10 : detFuel 5 SixDet37M [4, 5, 8, 9, 10] 6 = SixDet37S6_4_5_8_9_10Val := by
  all_goals decide +kernel

def SixDet37S6_4_6_7_8_10Val : UPoly := [(2,[(1,(-1,0,0,0,0,0))]),(3,[(6,(-1,0,0,0,0,0))]),(4,[(1,(-1,0,-1,0,0,1)),(10,(-1,0,0,0,0,0)),(1,(-1,0,1,0,0,0))]),(5,[(2,(-1,0,-1,0,0,1)),(4,(-1,0,0,0,0,0)),(-1,(-1,0,0,0,0,1)),(2,(-1,0,1,0,0,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet37S6_4_6_7_8_10 : detFuel 5 SixDet37M [4, 6, 7, 8, 10] 6 = SixDet37S6_4_6_7_8_10Val := by
  all_goals decide +kernel

def SixDet37S6_4_6_8_9_10Val : UPoly := [(1,[(-1,(-1,0,0,0,0,0))]),(2,[(-10,(-1,0,0,0,0,0))]),(3,[(-33,(-1,0,0,0,0,0))]),(4,[(-1,(-1,0,-1,0,0,1)),(-41,(-1,0,0,0,0,0)),(-1,(-1,0,1,0,0,-1))]),(5,[(-2,(-1,0,-1,0,0,1)),(-15,(-1,0,0,0,0,0)),(-2,(-1,0,1,0,0,-1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet37S6_4_6_8_9_10 : detFuel 5 SixDet37M [4, 6, 8, 9, 10] 6 = SixDet37S6_4_6_8_9_10Val := by
  all_goals decide +kernel

def SixDet37S6_4_7_8_9_10Val : UPoly := [(2,[(-1,(-1,0,0,0,0,0))]),(3,[(1,(-1,0,-1,0,0,0)),(-8,(-1,0,0,0,0,0))]),(4,[(4,(-1,0,-1,0,0,0)),(-18,(-1,0,0,0,0,0))]),(5,[(3,(-1,0,-1,0,0,0)),(-1,(-1,0,-1,0,0,1)),(1,(-1,0,0,0,0,-1)),(-10,(-1,0,0,0,0,0)),(-1,(-1,0,1,0,0,-1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet37S6_4_7_8_9_10 : detFuel 5 SixDet37M [4, 7, 8, 9, 10] 6 = SixDet37S6_4_7_8_9_10Val := by
  all_goals decide +kernel

def SixDet37S6_5_6_7_8_10Val : UPoly := [(2,[(1,(0,0,0,0,0,0))]),(3,[(5,(0,0,0,0,0,0)),(-1,(0,0,1,0,0,0))]),(4,[(1,(0,0,-1,0,0,1)),(6,(0,0,0,0,0,0)),(1,(0,0,0,0,0,1)),(-3,(0,0,1,0,0,0))]),(5,[(1,(0,0,-1,0,0,1)),(1,(0,0,0,0,0,0)),(2,(0,0,0,0,0,1)),(-2,(0,0,1,0,0,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet37S6_5_6_7_8_10 : detFuel 5 SixDet37M [5, 6, 7, 8, 10] 6 = SixDet37S6_5_6_7_8_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 4 SixDet37M [6, 7, 8, 10] 7)) (addUP (negUP (mulEntry (Entry.diag 2) (detFuel 4 SixDet37M [5, 7, 8, 10] 7))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 4 SixDet37M [5, 6, 8, 10] 7)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 4 SixDet37M [5, 6, 7, 10] 7))) ([])))) = SixDet37S6_5_6_7_8_10Val
  rw [SixDet37S7_6_7_8_10, SixDet37S7_5_7_8_10, SixDet37S7_5_6_8_10, SixDet37S7_5_6_7_10]
  all_goals decide +kernel

def SixDet37S6_5_6_8_9_10Val : UPoly := [(1,[(-1,(0,0,0,0,0,0))]),(2,[(-9,(0,0,0,0,0,0))]),(3,[(-25,(0,0,0,0,0,0)),(-1,(0,0,1,0,0,0))]),(4,[(-1,(0,0,-1,0,0,1)),(-23,(0,0,0,0,0,0)),(-1,(0,0,1,0,0,-1)),(-4,(0,0,1,0,0,0))]),(5,[(-1,(0,0,-1,0,0,1)),(-5,(0,0,0,0,0,0)),(-1,(0,0,0,0,0,1)),(-1,(0,0,1,0,0,-1)),(-3,(0,0,1,0,0,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet37S6_5_6_8_9_10 : detFuel 5 SixDet37M [5, 6, 8, 9, 10] 6 = SixDet37S6_5_6_8_9_10Val := by
  all_goals decide +kernel

def SixDet37S6_5_7_8_9_10Val : UPoly := [(1,[(1,(0,0,0,0,0,0))]),(2,[(10,(0,0,0,0,0,0))]),(3,[(1,(0,0,-1,0,0,0)),(32,(0,0,0,0,0,0))]),(4,[(4,(0,0,-1,0,0,0)),(1,(0,0,-1,0,0,1)),(38,(0,0,0,0,0,0)),(1,(0,0,1,0,0,-1))]),(5,[(3,(0,0,-1,0,0,0)),(1,(0,0,-1,0,0,1)),(1,(0,0,0,0,0,-1)),(14,(0,0,0,0,0,0)),(1,(0,0,1,0,0,-1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet37S6_5_7_8_9_10 : detFuel 5 SixDet37M [5, 7, 8, 9, 10] 6 = SixDet37S6_5_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 4 SixDet37M [7, 8, 9, 10] 7)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 4 SixDet37M [5, 8, 9, 10] 7))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 4 SixDet37M [5, 7, 9, 10] 7)) ([]))) = SixDet37S6_5_7_8_9_10Val
  rw [SixDet37S7_7_8_9_10, SixDet37S7_5_8_9_10, SixDet37S7_5_7_9_10]
  all_goals decide +kernel

def SixDet37S6_6_7_8_9_10Val : UPoly := [(0,[(1,(0,0,0,0,0,0))]),(1,[(13,(0,0,0,0,0,0))]),(2,[(60,(0,0,0,0,0,0))]),(3,[(1,(0,0,-1,0,0,0)),(1,(0,0,-1,0,0,1)),(120,(0,0,0,0,0,0)),(1,(0,0,1,0,0,-1)),(1,(0,0,1,0,0,0))]),(4,[(4,(0,0,-1,0,0,0)),(4,(0,0,-1,0,0,1)),(99,(0,0,0,0,0,0)),(4,(0,0,1,0,0,-1)),(4,(0,0,1,0,0,0))]),(5,[(3,(0,0,-1,0,0,0)),(3,(0,0,-1,0,0,1)),(1,(0,0,0,0,0,-1)),(25,(0,0,0,0,0,0)),(1,(0,0,0,0,0,1)),(3,(0,0,1,0,0,-1)),(3,(0,0,1,0,0,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet37S6_6_7_8_9_10 : detFuel 5 SixDet37M [6, 7, 8, 9, 10] 6 = SixDet37S6_6_7_8_9_10Val := by
  change addUP (mulEntry (Entry.diag 2) (detFuel 4 SixDet37M [7, 8, 9, 10] 7)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 4 SixDet37M [6, 8, 9, 10] 7))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 4 SixDet37M [6, 7, 9, 10] 7)) ([]))) = SixDet37S6_6_7_8_9_10Val
  rw [SixDet37S7_7_8_9_10, SixDet37S7_6_8_9_10, SixDet37S7_6_7_9_10]
  all_goals decide +kernel

def SixDet37S5_0_1_5_6_8_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet37S5_0_1_5_6_8_10 : detFuel 6 SixDet37M [0, 1, 5, 6, 8, 10] 5 = SixDet37S5_0_1_5_6_8_10Val := by
  all_goals decide +kernel

def SixDet37S5_0_1_6_7_8_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet37S5_0_1_6_7_8_10 : detFuel 6 SixDet37M [0, 1, 6, 7, 8, 10] 5 = SixDet37S5_0_1_6_7_8_10Val := by
  all_goals decide +kernel

def SixDet37S5_0_2_4_6_8_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet37S5_0_2_4_6_8_10 : detFuel 6 SixDet37M [0, 2, 4, 6, 8, 10] 5 = SixDet37S5_0_2_4_6_8_10Val := by
  all_goals decide +kernel

def SixDet37S5_0_2_5_6_8_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet37S5_0_2_5_6_8_10 : detFuel 6 SixDet37M [0, 2, 5, 6, 8, 10] 5 = SixDet37S5_0_2_5_6_8_10Val := by
  all_goals decide +kernel

def SixDet37S5_0_2_6_7_8_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet37S5_0_2_6_7_8_10 : detFuel 6 SixDet37M [0, 2, 6, 7, 8, 10] 5 = SixDet37S5_0_2_6_7_8_10Val := by
  all_goals decide +kernel

def SixDet37S5_0_3_4_6_8_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet37S5_0_3_4_6_8_10 : detFuel 6 SixDet37M [0, 3, 4, 6, 8, 10] 5 = SixDet37S5_0_3_4_6_8_10Val := by
  all_goals decide +kernel

def SixDet37S5_0_3_5_6_8_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet37S5_0_3_5_6_8_10 : detFuel 6 SixDet37M [0, 3, 5, 6, 8, 10] 5 = SixDet37S5_0_3_5_6_8_10Val := by
  all_goals decide +kernel

def SixDet37S5_0_3_6_7_8_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet37S5_0_3_6_7_8_10 : detFuel 6 SixDet37M [0, 3, 6, 7, 8, 10] 5 = SixDet37S5_0_3_6_7_8_10Val := by
  all_goals decide +kernel

def SixDet37S5_0_3_6_8_9_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet37S5_0_3_6_8_9_10 : detFuel 6 SixDet37M [0, 3, 6, 8, 9, 10] 5 = SixDet37S5_0_3_6_8_9_10Val := by
  all_goals decide +kernel

def SixDet37S5_0_4_5_6_8_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet37S5_0_4_5_6_8_10 : detFuel 6 SixDet37M [0, 4, 5, 6, 8, 10] 5 = SixDet37S5_0_4_5_6_8_10Val := by
  all_goals decide +kernel

def SixDet37S5_0_4_6_7_8_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet37S5_0_4_6_7_8_10 : detFuel 6 SixDet37M [0, 4, 6, 7, 8, 10] 5 = SixDet37S5_0_4_6_7_8_10Val := by
  all_goals decide +kernel

def SixDet37S5_0_4_6_8_9_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet37S5_0_4_6_8_9_10 : detFuel 6 SixDet37M [0, 4, 6, 8, 9, 10] 5 = SixDet37S5_0_4_6_8_9_10Val := by
  all_goals decide +kernel

def SixDet37S5_0_5_6_7_8_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet37S5_0_5_6_7_8_10 : detFuel 6 SixDet37M [0, 5, 6, 7, 8, 10] 5 = SixDet37S5_0_5_6_7_8_10Val := by
  all_goals decide +kernel

def SixDet37S5_0_5_6_8_9_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet37S5_0_5_6_8_9_10 : detFuel 6 SixDet37M [0, 5, 6, 8, 9, 10] 5 = SixDet37S5_0_5_6_8_9_10Val := by
  all_goals decide +kernel

def SixDet37S5_0_6_7_8_9_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet37S5_0_6_7_8_9_10 : detFuel 6 SixDet37M [0, 6, 7, 8, 9, 10] 5 = SixDet37S5_0_6_7_8_9_10Val := by
  all_goals decide +kernel

def SixDet37S5_1_3_4_6_8_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet37S5_1_3_4_6_8_10 : detFuel 6 SixDet37M [1, 3, 4, 6, 8, 10] 5 = SixDet37S5_1_3_4_6_8_10Val := by
  all_goals decide +kernel

def SixDet37S5_1_3_5_6_8_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet37S5_1_3_5_6_8_10 : detFuel 6 SixDet37M [1, 3, 5, 6, 8, 10] 5 = SixDet37S5_1_3_5_6_8_10Val := by
  all_goals decide +kernel

def SixDet37S5_1_3_6_7_8_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet37S5_1_3_6_7_8_10 : detFuel 6 SixDet37M [1, 3, 6, 7, 8, 10] 5 = SixDet37S5_1_3_6_7_8_10Val := by
  all_goals decide +kernel

def SixDet37S5_1_4_5_6_8_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet37S5_1_4_5_6_8_10 : detFuel 6 SixDet37M [1, 4, 5, 6, 8, 10] 5 = SixDet37S5_1_4_5_6_8_10Val := by
  all_goals decide +kernel

def SixDet37S5_1_4_6_7_8_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet37S5_1_4_6_7_8_10 : detFuel 6 SixDet37M [1, 4, 6, 7, 8, 10] 5 = SixDet37S5_1_4_6_7_8_10Val := by
  all_goals decide +kernel

def SixDet37S5_1_5_6_7_8_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet37S5_1_5_6_7_8_10 : detFuel 6 SixDet37M [1, 5, 6, 7, 8, 10] 5 = SixDet37S5_1_5_6_7_8_10Val := by
  all_goals decide +kernel

def SixDet37S5_2_3_4_6_8_10Val : UPoly := [(3,[(1,(-1,0,0,-1,0,0))]),(4,[(7,(-1,0,0,-1,0,0))]),(5,[(14,(-1,0,0,-1,0,0))]),(6,[(8,(-1,0,0,-1,0,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet37S5_2_3_4_6_8_10 : detFuel 6 SixDet37M [2, 3, 4, 6, 8, 10] 5 = SixDet37S5_2_3_4_6_8_10Val := by
  all_goals decide +kernel

def SixDet37S5_2_3_5_6_8_10Val : UPoly := [(2,[(1,(-1,0,0,-1,0,0))]),(3,[(9,(-1,0,0,-1,0,0))]),(4,[(27,(-1,0,0,-1,0,0))]),(5,[(31,(-1,0,0,-1,0,0))]),(6,[(11,(-1,0,0,-1,0,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet37S5_2_3_5_6_8_10 : detFuel 6 SixDet37M [2, 3, 5, 6, 8, 10] 5 = SixDet37S5_2_3_5_6_8_10Val := by
  all_goals decide +kernel

def SixDet37S5_2_3_6_7_8_10Val : UPoly := [(3,[(-1,(-1,0,0,-1,0,0))]),(4,[(-6,(-1,0,0,-1,0,0))]),(5,[(-1,(-1,0,-1,-1,0,0)),(-9,(-1,0,0,-1,0,0))]),(6,[(-2,(-1,0,-1,-1,0,0)),(-3,(-1,0,0,-1,0,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet37S5_2_3_6_7_8_10 : detFuel 6 SixDet37M [2, 3, 6, 7, 8, 10] 5 = SixDet37S5_2_3_6_7_8_10Val := by
  all_goals decide +kernel

def SixDet37S5_2_4_5_6_8_10Val : UPoly := [(2,[(1,(-1,0,0,-1,0,0))]),(3,[(9,(-1,0,0,-1,0,0)),(-1,(0,0,0,-1,0,0))]),(4,[(27,(-1,0,0,-1,0,0)),(-6,(0,0,0,-1,0,0))]),(5,[(31,(-1,0,0,-1,0,0)),(-9,(0,0,0,-1,0,0)),(-1,(0,0,1,-1,0,0))]),(6,[(11,(-1,0,0,-1,0,0)),(-3,(0,0,0,-1,0,0)),(-2,(0,0,1,-1,0,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet37S5_2_4_5_6_8_10 : detFuel 6 SixDet37M [2, 4, 5, 6, 8, 10] 5 = SixDet37S5_2_4_5_6_8_10Val := by
  all_goals decide +kernel

def SixDet37S5_2_4_6_7_8_10Val : UPoly := [(2,[(1,(0,0,0,-1,0,0))]),(3,[(-1,(-1,0,0,-1,0,0)),(10,(0,0,0,-1,0,0))]),(4,[(-6,(-1,0,0,-1,0,0)),(33,(0,0,0,-1,0,0))]),(5,[(-1,(-1,0,-1,-1,0,0)),(-9,(-1,0,0,-1,0,0)),(1,(0,0,-1,-1,0,0)),(41,(0,0,0,-1,0,0)),(1,(0,0,1,-1,0,0))]),(6,[(-2,(-1,0,-1,-1,0,0)),(-3,(-1,0,0,-1,0,0)),(2,(0,0,-1,-1,0,0)),(15,(0,0,0,-1,0,0)),(2,(0,0,1,-1,0,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet37S5_2_4_6_7_8_10 : detFuel 6 SixDet37M [2, 4, 6, 7, 8, 10] 5 = SixDet37S5_2_4_6_7_8_10Val := by
  change addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 5 SixDet37M [2, 6, 7, 8, 10] 6))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 5 SixDet37M [2, 4, 7, 8, 10] 6)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 5 SixDet37M [2, 4, 6, 8, 10] 6))) ([]))) = SixDet37S5_2_4_6_7_8_10Val
  rw [SixDet37S6_2_6_7_8_10, SixDet37S6_2_4_7_8_10, SixDet37S6_2_4_6_8_10]
  all_goals decide +kernel

def SixDet37S5_2_4_6_8_9_10Val : UPoly := [(3,[(-1,(0,0,0,-1,0,0))]),(4,[(-6,(0,0,0,-1,0,0))]),(5,[(1,(-1,0,-1,-1,0,0)),(-1,(0,0,-1,-1,0,0)),(-10,(0,0,0,-1,0,0)),(-1,(0,0,1,-1,0,-1))]),(6,[(2,(-1,0,-1,-1,0,0)),(-1,(-1,0,0,-1,0,-1)),(-2,(0,0,-1,-1,0,0)),(1,(0,0,0,-1,0,-1)),(-4,(0,0,0,-1,0,0)),(-2,(0,0,1,-1,0,-1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet37S5_2_4_6_8_9_10 : detFuel 6 SixDet37M [2, 4, 6, 8, 9, 10] 5 = SixDet37S5_2_4_6_8_9_10Val := by
  all_goals decide +kernel

def SixDet37S5_2_5_6_7_8_10Val : UPoly := [(1,[(1,(0,0,0,-1,0,0))]),(2,[(12,(0,0,0,-1,0,0))]),(3,[(51,(0,0,0,-1,0,0))]),(4,[(1,(0,0,-1,-1,0,0)),(94,(0,0,0,-1,0,0)),(1,(0,0,1,-1,0,0))]),(5,[(3,(0,0,-1,-1,0,0)),(74,(0,0,0,-1,0,0)),(3,(0,0,1,-1,0,0))]),(6,[(2,(0,0,-1,-1,0,0)),(19,(0,0,0,-1,0,0)),(2,(0,0,1,-1,0,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet37S5_2_5_6_7_8_10 : detFuel 6 SixDet37M [2, 5, 6, 7, 8, 10] 5 = SixDet37S5_2_5_6_7_8_10Val := by
  change addUP (negUP (mulEntry (Entry.diag 2) (detFuel 5 SixDet37M [2, 6, 7, 8, 10] 6))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 5 SixDet37M [2, 5, 7, 8, 10] 6)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 5 SixDet37M [2, 5, 6, 8, 10] 6))) ([]))) = SixDet37S5_2_5_6_7_8_10Val
  rw [SixDet37S6_2_6_7_8_10, SixDet37S6_2_5_7_8_10, SixDet37S6_2_5_6_8_10]
  all_goals decide +kernel

def SixDet37S5_2_5_6_8_9_10Val : UPoly := [(2,[(-1,(0,0,0,-1,0,0))]),(3,[(-8,(0,0,0,-1,0,0))]),(4,[(-1,(0,0,-1,-1,0,0)),(-21,(0,0,0,-1,0,0)),(-1,(0,0,1,-1,0,-1))]),(5,[(-3,(0,0,-1,-1,0,0)),(1,(0,0,0,-1,0,-1)),(-20,(0,0,0,-1,0,0)),(-4,(0,0,1,-1,0,-1))]),(6,[(-2,(0,0,-1,-1,0,0)),(1,(0,0,0,-1,0,-1)),(-5,(0,0,0,-1,0,0)),(-3,(0,0,1,-1,0,-1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet37S5_2_5_6_8_9_10 : detFuel 6 SixDet37M [2, 5, 6, 8, 9, 10] 5 = SixDet37S5_2_5_6_8_9_10Val := by
  all_goals decide +kernel

def SixDet37S5_2_6_7_8_9_10Val : UPoly := [(3,[(1,(0,0,0,-1,0,0))]),(4,[(-1,(0,0,-1,-1,0,0)),(5,(0,0,0,-1,0,0))]),(5,[(-3,(0,0,-1,-1,0,0)),(1,(0,0,0,-1,0,-1)),(6,(0,0,0,-1,0,0)),(1,(0,0,1,-1,0,-1))]),(6,[(-2,(0,0,-1,-1,0,0)),(2,(0,0,0,-1,0,-1)),(1,(0,0,0,-1,0,0)),(1,(0,0,1,-1,0,-1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet37S5_2_6_7_8_9_10 : detFuel 6 SixDet37M [2, 6, 7, 8, 9, 10] 5 = SixDet37S5_2_6_7_8_9_10Val := by
  all_goals decide +kernel

def SixDet37S5_3_4_5_6_8_10Val : UPoly := [(2,[(1,(-1,0,0,-1,0,0))]),(3,[(9,(-1,0,0,-1,0,0)),(-1,(0,0,0,-1,0,0))]),(4,[(27,(-1,0,0,-1,0,0)),(-6,(0,0,0,-1,0,0))]),(5,[(31,(-1,0,0,-1,0,0)),(1,(-1,0,1,0,0,0)),(-9,(0,0,0,-1,0,0)),(-1,(0,0,1,-1,0,0))]),(6,[(11,(-1,0,0,-1,0,0)),(-1,(-1,0,0,0,0,1)),(2,(-1,0,1,0,0,0)),(-3,(0,0,0,-1,0,0)),(-2,(0,0,1,-1,0,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet37S5_3_4_5_6_8_10 : detFuel 6 SixDet37M [3, 4, 5, 6, 8, 10] 5 = SixDet37S5_3_4_5_6_8_10Val := by
  change addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 5 SixDet37M [3, 5, 6, 8, 10] 6))) (addUP (mulEntry (Entry.diag 2) (detFuel 5 SixDet37M [3, 4, 6, 8, 10] 6)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 5 SixDet37M [3, 4, 5, 8, 10] 6))) ([]))) = SixDet37S5_3_4_5_6_8_10Val
  rw [SixDet37S6_3_5_6_8_10, SixDet37S6_3_4_6_8_10, SixDet37S6_3_4_5_8_10]
  all_goals decide +kernel

def SixDet37S5_3_4_6_7_8_10Val : UPoly := [(2,[(1,(0,0,0,-1,0,0))]),(3,[(-1,(-1,0,0,-1,0,0)),(-1,(-1,0,0,0,0,0)),(10,(0,0,0,-1,0,0))]),(4,[(-6,(-1,0,0,-1,0,0)),(-6,(-1,0,0,0,0,0)),(33,(0,0,0,-1,0,0))]),(5,[(-1,(-1,0,-1,-1,0,0)),(-1,(-1,0,-1,0,0,1)),(-9,(-1,0,0,-1,0,0)),(-10,(-1,0,0,0,0,0)),(-1,(-1,0,1,0,0,0)),(1,(0,0,-1,-1,0,0)),(41,(0,0,0,-1,0,0)),(1,(0,0,1,-1,0,0))]),(6,[(-2,(-1,0,-1,-1,0,0)),(-2,(-1,0,-1,0,0,1)),(-3,(-1,0,0,-1,0,0)),(-4,(-1,0,0,0,0,0)),(1,(-1,0,0,0,0,1)),(-2,(-1,0,1,0,0,0)),(2,(0,0,-1,-1,0,0)),(15,(0,0,0,-1,0,0)),(2,(0,0,1,-1,0,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet37S5_3_4_6_7_8_10 : detFuel 6 SixDet37M [3, 4, 6, 7, 8, 10] 5 = SixDet37S5_3_4_6_7_8_10Val := by
  change addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 5 SixDet37M [3, 6, 7, 8, 10] 6))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 5 SixDet37M [3, 4, 7, 8, 10] 6)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 5 SixDet37M [3, 4, 6, 8, 10] 6))) ([]))) = SixDet37S5_3_4_6_7_8_10Val
  rw [SixDet37S6_3_6_7_8_10, SixDet37S6_3_4_7_8_10, SixDet37S6_3_4_6_8_10]
  all_goals decide +kernel

def SixDet37S5_3_4_6_8_9_10Val : UPoly := [(2,[(1,(-1,0,0,0,0,0))]),(3,[(10,(-1,0,0,0,0,0)),(-1,(0,0,0,-1,0,0))]),(4,[(33,(-1,0,0,0,0,0)),(-6,(0,0,0,-1,0,0))]),(5,[(1,(-1,0,-1,-1,0,0)),(1,(-1,0,-1,0,0,1)),(41,(-1,0,0,0,0,0)),(1,(-1,0,1,0,0,-1)),(-1,(0,0,-1,-1,0,0)),(-10,(0,0,0,-1,0,0)),(-1,(0,0,1,-1,0,-1))]),(6,[(2,(-1,0,-1,-1,0,0)),(2,(-1,0,-1,0,0,1)),(-1,(-1,0,0,-1,0,-1)),(15,(-1,0,0,0,0,0)),(2,(-1,0,1,0,0,-1)),(-2,(0,0,-1,-1,0,0)),(1,(0,0,0,-1,0,-1)),(-4,(0,0,0,-1,0,0)),(-2,(0,0,1,-1,0,-1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet37S5_3_4_6_8_9_10 : detFuel 6 SixDet37M [3, 4, 6, 8, 9, 10] 5 = SixDet37S5_3_4_6_8_9_10Val := by
  all_goals decide +kernel

def SixDet37S5_3_5_6_7_8_10Val : UPoly := [(1,[(1,(0,0,0,-1,0,0))]),(2,[(-1,(-1,0,0,0,0,0)),(12,(0,0,0,-1,0,0))]),(3,[(-8,(-1,0,0,0,0,0)),(51,(0,0,0,-1,0,0))]),(4,[(-1,(-1,0,-1,0,0,1)),(-21,(-1,0,0,0,0,0)),(-1,(-1,0,1,0,0,0)),(1,(0,0,-1,-1,0,0)),(94,(0,0,0,-1,0,0)),(1,(0,0,1,-1,0,0))]),(5,[(-4,(-1,0,-1,0,0,1)),(-20,(-1,0,0,0,0,0)),(1,(-1,0,0,0,0,1)),(-3,(-1,0,1,0,0,0)),(3,(0,0,-1,-1,0,0)),(74,(0,0,0,-1,0,0)),(3,(0,0,1,-1,0,0))]),(6,[(-3,(-1,0,-1,0,0,1)),(-5,(-1,0,0,0,0,0)),(1,(-1,0,0,0,0,1)),(-2,(-1,0,1,0,0,0)),(2,(0,0,-1,-1,0,0)),(19,(0,0,0,-1,0,0)),(2,(0,0,1,-1,0,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet37S5_3_5_6_7_8_10 : detFuel 6 SixDet37M [3, 5, 6, 7, 8, 10] 5 = SixDet37S5_3_5_6_7_8_10Val := by
  change addUP (negUP (mulEntry (Entry.diag 2) (detFuel 5 SixDet37M [3, 6, 7, 8, 10] 6))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 5 SixDet37M [3, 5, 7, 8, 10] 6)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 5 SixDet37M [3, 5, 6, 8, 10] 6))) ([]))) = SixDet37S5_3_5_6_7_8_10Val
  rw [SixDet37S6_3_6_7_8_10, SixDet37S6_3_5_7_8_10, SixDet37S6_3_5_6_8_10]
  all_goals decide +kernel

def SixDet37S5_3_5_6_8_9_10Val : UPoly := [(1,[(1,(-1,0,0,0,0,0))]),(2,[(12,(-1,0,0,0,0,0)),(-1,(0,0,0,-1,0,0))]),(3,[(52,(-1,0,0,0,0,0)),(-8,(0,0,0,-1,0,0))]),(4,[(1,(-1,0,-1,0,0,1)),(99,(-1,0,0,0,0,0)),(1,(-1,0,1,0,0,-1)),(-1,(0,0,-1,-1,0,0)),(-21,(0,0,0,-1,0,0)),(-1,(0,0,1,-1,0,-1))]),(5,[(4,(-1,0,-1,0,0,1)),(79,(-1,0,0,0,0,0)),(4,(-1,0,1,0,0,-1)),(-3,(0,0,-1,-1,0,0)),(1,(0,0,0,-1,0,-1)),(-20,(0,0,0,-1,0,0)),(-4,(0,0,1,-1,0,-1))]),(6,[(3,(-1,0,-1,0,0,1)),(20,(-1,0,0,0,0,0)),(3,(-1,0,1,0,0,-1)),(-2,(0,0,-1,-1,0,0)),(1,(0,0,0,-1,0,-1)),(-5,(0,0,0,-1,0,0)),(-3,(0,0,1,-1,0,-1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet37S5_3_5_6_8_9_10 : detFuel 6 SixDet37M [3, 5, 6, 8, 9, 10] 5 = SixDet37S5_3_5_6_8_9_10Val := by
  change addUP (negUP (mulEntry (Entry.diag 2) (detFuel 5 SixDet37M [3, 6, 8, 9, 10] 6))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 5 SixDet37M [3, 5, 8, 9, 10] 6)) ([])) = SixDet37S5_3_5_6_8_9_10Val
  rw [SixDet37S6_3_6_8_9_10, SixDet37S6_3_5_8_9_10]
  all_goals decide +kernel

def SixDet37S5_3_6_7_8_9_10Val : UPoly := [(2,[(-1,(-1,0,0,0,0,0))]),(3,[(-9,(-1,0,0,0,0,0)),(1,(0,0,0,-1,0,0))]),(4,[(-1,(-1,0,-1,0,0,0)),(-25,(-1,0,0,0,0,0)),(-1,(0,0,-1,-1,0,0)),(5,(0,0,0,-1,0,0))]),(5,[(-4,(-1,0,-1,0,0,0)),(-1,(-1,0,-1,0,0,1)),(-23,(-1,0,0,0,0,0)),(-1,(-1,0,1,0,0,-1)),(-3,(0,0,-1,-1,0,0)),(1,(0,0,0,-1,0,-1)),(6,(0,0,0,-1,0,0)),(1,(0,0,1,-1,0,-1))]),(6,[(-3,(-1,0,-1,0,0,0)),(-1,(-1,0,-1,0,0,1)),(-1,(-1,0,0,0,0,-1)),(-5,(-1,0,0,0,0,0)),(-1,(-1,0,1,0,0,-1)),(-2,(0,0,-1,-1,0,0)),(2,(0,0,0,-1,0,-1)),(1,(0,0,0,-1,0,0)),(1,(0,0,1,-1,0,-1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet37S5_3_6_7_8_9_10 : detFuel 6 SixDet37M [3, 6, 7, 8, 9, 10] 5 = SixDet37S5_3_6_7_8_9_10Val := by
  change addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 5 SixDet37M [3, 7, 8, 9, 10] 6))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 5 SixDet37M [3, 6, 8, 9, 10] 6)) ([])) = SixDet37S5_3_6_7_8_9_10Val
  rw [SixDet37S6_3_7_8_9_10, SixDet37S6_3_6_8_9_10]
  all_goals decide +kernel

def SixDet37S5_4_5_6_7_8_10Val : UPoly := [(2,[(-1,(-1,0,0,0,0,0))]),(3,[(-8,(-1,0,0,0,0,0)),(1,(0,0,0,0,0,0))]),(4,[(-1,(-1,0,-1,0,0,1)),(-21,(-1,0,0,0,0,0)),(-1,(-1,0,1,0,0,0)),(5,(0,0,0,0,0,0)),(-1,(0,0,1,0,0,0))]),(5,[(-4,(-1,0,-1,0,0,1)),(-20,(-1,0,0,0,0,0)),(1,(-1,0,0,0,0,1)),(-3,(-1,0,1,0,0,0)),(1,(0,0,-1,0,0,1)),(6,(0,0,0,0,0,0)),(1,(0,0,0,0,0,1)),(-3,(0,0,1,0,0,0))]),(6,[(-3,(-1,0,-1,0,0,1)),(-5,(-1,0,0,0,0,0)),(1,(-1,0,0,0,0,1)),(-2,(-1,0,1,0,0,0)),(1,(0,0,-1,0,0,1)),(1,(0,0,0,0,0,0)),(2,(0,0,0,0,0,1)),(-2,(0,0,1,0,0,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet37S5_4_5_6_7_8_10 : detFuel 6 SixDet37M [4, 5, 6, 7, 8, 10] 5 = SixDet37S5_4_5_6_7_8_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 5 SixDet37M [5, 6, 7, 8, 10] 6)) (addUP (negUP (mulEntry (Entry.diag 2) (detFuel 5 SixDet37M [4, 6, 7, 8, 10] 6))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 5 SixDet37M [4, 5, 7, 8, 10] 6)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 5 SixDet37M [4, 5, 6, 8, 10] 6))) ([])))) = SixDet37S5_4_5_6_7_8_10Val
  rw [SixDet37S6_5_6_7_8_10, SixDet37S6_4_6_7_8_10, SixDet37S6_4_5_7_8_10, SixDet37S6_4_5_6_8_10]
  all_goals decide +kernel

def SixDet37S5_4_5_6_8_9_10Val : UPoly := [(1,[(1,(-1,0,0,0,0,0))]),(2,[(12,(-1,0,0,0,0,0)),(-1,(0,0,0,0,0,0))]),(3,[(52,(-1,0,0,0,0,0)),(-9,(0,0,0,0,0,0))]),(4,[(1,(-1,0,-1,0,0,1)),(99,(-1,0,0,0,0,0)),(1,(-1,0,1,0,0,-1)),(-25,(0,0,0,0,0,0)),(-1,(0,0,1,0,0,0))]),(5,[(4,(-1,0,-1,0,0,1)),(79,(-1,0,0,0,0,0)),(4,(-1,0,1,0,0,-1)),(-1,(0,0,-1,0,0,1)),(-23,(0,0,0,0,0,0)),(-1,(0,0,1,0,0,-1)),(-4,(0,0,1,0,0,0))]),(6,[(3,(-1,0,-1,0,0,1)),(20,(-1,0,0,0,0,0)),(3,(-1,0,1,0,0,-1)),(-1,(0,0,-1,0,0,1)),(-5,(0,0,0,0,0,0)),(-1,(0,0,0,0,0,1)),(-1,(0,0,1,0,0,-1)),(-3,(0,0,1,0,0,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet37S5_4_5_6_8_9_10 : detFuel 6 SixDet37M [4, 5, 6, 8, 9, 10] 5 = SixDet37S5_4_5_6_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 5 SixDet37M [5, 6, 8, 9, 10] 6)) (addUP (negUP (mulEntry (Entry.diag 2) (detFuel 5 SixDet37M [4, 6, 8, 9, 10] 6))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 5 SixDet37M [4, 5, 8, 9, 10] 6)) ([]))) = SixDet37S5_4_5_6_8_9_10Val
  rw [SixDet37S6_5_6_8_9_10, SixDet37S6_4_6_8_9_10, SixDet37S6_4_5_8_9_10]
  all_goals decide +kernel

def typedRow241 : LPoly := [(1,(0,0,0,0,0,0))]
def typedRow242 : LPoly := [(-1,(-1,0,0,0,0,0)),(13,(0,0,0,0,0,0))]
def typedRow243 : LPoly := [(-9,(-1,0,0,0,0,0)),(60,(0,0,0,0,0,0))]
def typedRow244 : LPoly := [(-1,(-1,0,-1,0,0,0)),(-25,(-1,0,0,0,0,0)),(1,(0,0,-1,0,0,0)),(1,(0,0,-1,0,0,1)),(120,(0,0,0,0,0,0)),(1,(0,0,1,0,0,-1)),(1,(0,0,1,0,0,0))]
def typedRow245 : LPoly := [(-4,(-1,0,-1,0,0,0)),(-1,(-1,0,-1,0,0,1)),(-23,(-1,0,0,0,0,0)),(-1,(-1,0,1,0,0,-1)),(4,(0,0,-1,0,0,0)),(4,(0,0,-1,0,0,1)),(99,(0,0,0,0,0,0)),(4,(0,0,1,0,0,-1)),(4,(0,0,1,0,0,0))]
def typedRow246 : LPoly := [(-3,(-1,0,-1,0,0,0)),(-1,(-1,0,-1,0,0,1)),(-1,(-1,0,0,0,0,-1)),(-5,(-1,0,0,0,0,0)),(-1,(-1,0,1,0,0,-1)),(3,(0,0,-1,0,0,0)),(3,(0,0,-1,0,0,1)),(1,(0,0,0,0,0,-1)),(25,(0,0,0,0,0,0)),(1,(0,0,0,0,0,1)),(3,(0,0,1,0,0,-1)),(3,(0,0,1,0,0,0))]
def SixDet37S5_4_6_7_8_9_10Val : UPoly := [(1,typedRow241),(2,typedRow242),(3,typedRow243),(4,typedRow244),(5,typedRow245),(6,typedRow246)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet37S5_4_6_7_8_9_10 : detFuel 6 SixDet37M [4, 6, 7, 8, 9, 10] 5 = SixDet37S5_4_6_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 5 SixDet37M [6, 7, 8, 9, 10] 6)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 5 SixDet37M [4, 7, 8, 9, 10] 6))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 5 SixDet37M [4, 6, 8, 9, 10] 6)) ([]))) = SixDet37S5_4_6_7_8_9_10Val
  rw [SixDet37S6_6_7_8_9_10, SixDet37S6_4_7_8_9_10, SixDet37S6_4_6_8_9_10]
  all_goals decide +kernel

def SixDet37S5_5_6_7_8_9_10Val : UPoly := [(0,[(1,(0,0,0,0,0,0))]),(1,[(15,(0,0,0,0,0,0))]),(2,[(84,(0,0,0,0,0,0))]),(3,[(1,(0,0,-1,0,0,0)),(1,(0,0,-1,0,0,1)),(221,(0,0,0,0,0,0)),(1,(0,0,1,0,0,-1)),(1,(0,0,1,0,0,0))]),(4,[(5,(0,0,-1,0,0,0)),(6,(0,0,-1,0,0,1)),(282,(0,0,0,0,0,0)),(6,(0,0,1,0,0,-1)),(5,(0,0,1,0,0,0))]),(5,[(7,(0,0,-1,0,0,0)),(9,(0,0,-1,0,0,1)),(1,(0,0,0,0,0,-1)),(162,(0,0,0,0,0,0)),(1,(0,0,0,0,0,1)),(9,(0,0,1,0,0,-1)),(7,(0,0,1,0,0,0))]),(6,[(3,(0,0,-1,0,0,0)),(4,(0,0,-1,0,0,1)),(1,(0,0,0,0,0,-1)),(31,(0,0,0,0,0,0)),(1,(0,0,0,0,0,1)),(4,(0,0,1,0,0,-1)),(3,(0,0,1,0,0,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet37S5_5_6_7_8_9_10 : detFuel 6 SixDet37M [5, 6, 7, 8, 9, 10] 5 = SixDet37S5_5_6_7_8_9_10Val := by
  change addUP (mulEntry (Entry.diag 2) (detFuel 5 SixDet37M [6, 7, 8, 9, 10] 6)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 5 SixDet37M [5, 7, 8, 9, 10] 6))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 5 SixDet37M [5, 6, 8, 9, 10] 6)) ([]))) = SixDet37S5_5_6_7_8_9_10Val
  rw [SixDet37S6_6_7_8_9_10, SixDet37S6_5_7_8_9_10, SixDet37S6_5_6_8_9_10]
  all_goals decide +kernel

def SixDet37S4_0_1_2_5_6_8_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet37S4_0_1_2_5_6_8_10 : detFuel 7 SixDet37M [0, 1, 2, 5, 6, 8, 10] 4 = SixDet37S4_0_1_2_5_6_8_10Val := by
  all_goals decide +kernel

def SixDet37S4_0_1_3_5_6_8_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet37S4_0_1_3_5_6_8_10 : detFuel 7 SixDet37M [0, 1, 3, 5, 6, 8, 10] 4 = SixDet37S4_0_1_3_5_6_8_10Val := by
  all_goals decide +kernel

def SixDet37S4_0_1_4_5_6_8_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet37S4_0_1_4_5_6_8_10 : detFuel 7 SixDet37M [0, 1, 4, 5, 6, 8, 10] 4 = SixDet37S4_0_1_4_5_6_8_10Val := by
  all_goals decide +kernel

def SixDet37S4_0_1_5_6_7_8_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet37S4_0_1_5_6_7_8_10 : detFuel 7 SixDet37M [0, 1, 5, 6, 7, 8, 10] 4 = SixDet37S4_0_1_5_6_7_8_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet37M [1, 5, 6, 7, 8, 10] 5)) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet37M [0, 1, 6, 7, 8, 10] 5)) (addUP (mulEntry (Entry.off (1, 0, 0, 0, 0, 0)) (detFuel 6 SixDet37M [0, 1, 5, 6, 8, 10] 5)) ([]))) = SixDet37S4_0_1_5_6_7_8_10Val
  rw [SixDet37S5_1_5_6_7_8_10, SixDet37S5_0_1_6_7_8_10, SixDet37S5_0_1_5_6_8_10]
  all_goals decide +kernel

def SixDet37S4_0_1_5_6_8_9_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet37S4_0_1_5_6_8_9_10 : detFuel 7 SixDet37M [0, 1, 5, 6, 8, 9, 10] 4 = SixDet37S4_0_1_5_6_8_9_10Val := by
  all_goals decide +kernel

def SixDet37S4_0_2_3_5_6_8_10Val : UPoly := [(3,[(1,(-1,0,0,-1,0,0))]),(4,[(9,(-1,0,0,-1,0,0))]),(5,[(27,(-1,0,0,-1,0,0))]),(6,[(31,(-1,0,0,-1,0,0))]),(7,[(11,(-1,0,0,-1,0,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet37S4_0_2_3_5_6_8_10 : detFuel 7 SixDet37M [0, 2, 3, 5, 6, 8, 10] 4 = SixDet37S4_0_2_3_5_6_8_10Val := by
  all_goals decide +kernel

def SixDet37S4_0_2_4_5_6_8_10Val : UPoly := [(3,[(1,(-1,0,0,-1,0,0))]),(4,[(9,(-1,0,0,-1,0,0)),(-1,(0,0,0,-1,0,0))]),(5,[(27,(-1,0,0,-1,0,0)),(-6,(0,0,0,-1,0,0))]),(6,[(31,(-1,0,0,-1,0,0)),(-9,(0,0,0,-1,0,0)),(-1,(0,0,1,-1,0,0))]),(7,[(11,(-1,0,0,-1,0,0)),(-3,(0,0,0,-1,0,0)),(-2,(0,0,1,-1,0,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet37S4_0_2_4_5_6_8_10 : detFuel 7 SixDet37M [0, 2, 4, 5, 6, 8, 10] 4 = SixDet37S4_0_2_4_5_6_8_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet37M [2, 4, 5, 6, 8, 10] 5)) (addUP (mulEntry (Entry.diag 3) (detFuel 6 SixDet37M [0, 2, 5, 6, 8, 10] 5)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet37M [0, 2, 4, 6, 8, 10] 5))) ([]))) = SixDet37S4_0_2_4_5_6_8_10Val
  rw [SixDet37S5_2_4_5_6_8_10, SixDet37S5_0_2_5_6_8_10, SixDet37S5_0_2_4_6_8_10]
  all_goals decide +kernel

def SixDet37S4_0_2_5_6_7_8_10Val : UPoly := [(2,[(1,(0,0,0,-1,0,0))]),(3,[(12,(0,0,0,-1,0,0))]),(4,[(51,(0,0,0,-1,0,0))]),(5,[(1,(0,0,-1,-1,0,0)),(94,(0,0,0,-1,0,0)),(1,(0,0,1,-1,0,0))]),(6,[(3,(0,0,-1,-1,0,0)),(74,(0,0,0,-1,0,0)),(3,(0,0,1,-1,0,0))]),(7,[(2,(0,0,-1,-1,0,0)),(19,(0,0,0,-1,0,0)),(2,(0,0,1,-1,0,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet37S4_0_2_5_6_7_8_10 : detFuel 7 SixDet37M [0, 2, 5, 6, 7, 8, 10] 4 = SixDet37S4_0_2_5_6_7_8_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet37M [2, 5, 6, 7, 8, 10] 5)) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet37M [0, 2, 6, 7, 8, 10] 5)) (addUP (mulEntry (Entry.off (1, 0, 0, 0, 0, 0)) (detFuel 6 SixDet37M [0, 2, 5, 6, 8, 10] 5)) ([]))) = SixDet37S4_0_2_5_6_7_8_10Val
  rw [SixDet37S5_2_5_6_7_8_10, SixDet37S5_0_2_6_7_8_10, SixDet37S5_0_2_5_6_8_10]
  all_goals decide +kernel

def SixDet37S4_0_2_5_6_8_9_10Val : UPoly := [(3,[(-1,(0,0,0,-1,0,0))]),(4,[(-8,(0,0,0,-1,0,0))]),(5,[(-1,(0,0,-1,-1,0,0)),(-21,(0,0,0,-1,0,0)),(-1,(0,0,1,-1,0,-1))]),(6,[(-3,(0,0,-1,-1,0,0)),(1,(0,0,0,-1,0,-1)),(-20,(0,0,0,-1,0,0)),(-4,(0,0,1,-1,0,-1))]),(7,[(-2,(0,0,-1,-1,0,0)),(1,(0,0,0,-1,0,-1)),(-5,(0,0,0,-1,0,0)),(-3,(0,0,1,-1,0,-1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet37S4_0_2_5_6_8_9_10 : detFuel 7 SixDet37M [0, 2, 5, 6, 8, 9, 10] 4 = SixDet37S4_0_2_5_6_8_9_10Val := by
  all_goals decide +kernel

def SixDet37S4_0_3_4_5_6_8_10Val : UPoly := [(3,[(1,(-1,0,0,-1,0,0))]),(4,[(9,(-1,0,0,-1,0,0)),(-1,(0,0,0,-1,0,0))]),(5,[(27,(-1,0,0,-1,0,0)),(-6,(0,0,0,-1,0,0))]),(6,[(31,(-1,0,0,-1,0,0)),(1,(-1,0,1,0,0,0)),(-9,(0,0,0,-1,0,0)),(-1,(0,0,1,-1,0,0))]),(7,[(11,(-1,0,0,-1,0,0)),(-1,(-1,0,0,0,0,1)),(2,(-1,0,1,0,0,0)),(-3,(0,0,0,-1,0,0)),(-2,(0,0,1,-1,0,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet37S4_0_3_4_5_6_8_10 : detFuel 7 SixDet37M [0, 3, 4, 5, 6, 8, 10] 4 = SixDet37S4_0_3_4_5_6_8_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet37M [3, 4, 5, 6, 8, 10] 5)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet37M [0, 4, 5, 6, 8, 10] 5))) (addUP (mulEntry (Entry.diag 3) (detFuel 6 SixDet37M [0, 3, 5, 6, 8, 10] 5)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet37M [0, 3, 4, 6, 8, 10] 5))) ([])))) = SixDet37S4_0_3_4_5_6_8_10Val
  rw [SixDet37S5_3_4_5_6_8_10, SixDet37S5_0_4_5_6_8_10, SixDet37S5_0_3_5_6_8_10, SixDet37S5_0_3_4_6_8_10]
  all_goals decide +kernel

def SixDet37S4_0_3_5_6_7_8_10Val : UPoly := [(2,[(1,(0,0,0,-1,0,0))]),(3,[(-1,(-1,0,0,0,0,0)),(12,(0,0,0,-1,0,0))]),(4,[(-8,(-1,0,0,0,0,0)),(51,(0,0,0,-1,0,0))]),(5,[(-1,(-1,0,-1,0,0,1)),(-21,(-1,0,0,0,0,0)),(-1,(-1,0,1,0,0,0)),(1,(0,0,-1,-1,0,0)),(94,(0,0,0,-1,0,0)),(1,(0,0,1,-1,0,0))]),(6,[(-4,(-1,0,-1,0,0,1)),(-20,(-1,0,0,0,0,0)),(1,(-1,0,0,0,0,1)),(-3,(-1,0,1,0,0,0)),(3,(0,0,-1,-1,0,0)),(74,(0,0,0,-1,0,0)),(3,(0,0,1,-1,0,0))]),(7,[(-3,(-1,0,-1,0,0,1)),(-5,(-1,0,0,0,0,0)),(1,(-1,0,0,0,0,1)),(-2,(-1,0,1,0,0,0)),(2,(0,0,-1,-1,0,0)),(19,(0,0,0,-1,0,0)),(2,(0,0,1,-1,0,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet37S4_0_3_5_6_7_8_10 : detFuel 7 SixDet37M [0, 3, 5, 6, 7, 8, 10] 4 = SixDet37S4_0_3_5_6_7_8_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet37M [3, 5, 6, 7, 8, 10] 5)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet37M [0, 5, 6, 7, 8, 10] 5))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet37M [0, 3, 6, 7, 8, 10] 5)) (addUP (mulEntry (Entry.off (1, 0, 0, 0, 0, 0)) (detFuel 6 SixDet37M [0, 3, 5, 6, 8, 10] 5)) ([])))) = SixDet37S4_0_3_5_6_7_8_10Val
  rw [SixDet37S5_3_5_6_7_8_10, SixDet37S5_0_5_6_7_8_10, SixDet37S5_0_3_6_7_8_10, SixDet37S5_0_3_5_6_8_10]
  all_goals decide +kernel

def SixDet37S4_0_3_5_6_8_9_10Val : UPoly := [(2,[(1,(-1,0,0,0,0,0))]),(3,[(12,(-1,0,0,0,0,0)),(-1,(0,0,0,-1,0,0))]),(4,[(52,(-1,0,0,0,0,0)),(-8,(0,0,0,-1,0,0))]),(5,[(1,(-1,0,-1,0,0,1)),(99,(-1,0,0,0,0,0)),(1,(-1,0,1,0,0,-1)),(-1,(0,0,-1,-1,0,0)),(-21,(0,0,0,-1,0,0)),(-1,(0,0,1,-1,0,-1))]),(6,[(4,(-1,0,-1,0,0,1)),(79,(-1,0,0,0,0,0)),(4,(-1,0,1,0,0,-1)),(-3,(0,0,-1,-1,0,0)),(1,(0,0,0,-1,0,-1)),(-20,(0,0,0,-1,0,0)),(-4,(0,0,1,-1,0,-1))]),(7,[(3,(-1,0,-1,0,0,1)),(20,(-1,0,0,0,0,0)),(3,(-1,0,1,0,0,-1)),(-2,(0,0,-1,-1,0,0)),(1,(0,0,0,-1,0,-1)),(-5,(0,0,0,-1,0,0)),(-3,(0,0,1,-1,0,-1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet37S4_0_3_5_6_8_9_10 : detFuel 7 SixDet37M [0, 3, 5, 6, 8, 9, 10] 4 = SixDet37S4_0_3_5_6_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet37M [3, 5, 6, 8, 9, 10] 5)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet37M [0, 5, 6, 8, 9, 10] 5))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet37M [0, 3, 6, 8, 9, 10] 5)) ([]))) = SixDet37S4_0_3_5_6_8_9_10Val
  rw [SixDet37S5_3_5_6_8_9_10, SixDet37S5_0_5_6_8_9_10, SixDet37S5_0_3_6_8_9_10]
  all_goals decide +kernel

def SixDet37S4_0_4_5_6_7_8_10Val : UPoly := [(3,[(-1,(-1,0,0,0,0,0))]),(4,[(-8,(-1,0,0,0,0,0)),(1,(0,0,0,0,0,0))]),(5,[(-1,(-1,0,-1,0,0,1)),(-21,(-1,0,0,0,0,0)),(-1,(-1,0,1,0,0,0)),(5,(0,0,0,0,0,0)),(-1,(0,0,1,0,0,0))]),(6,[(-4,(-1,0,-1,0,0,1)),(-20,(-1,0,0,0,0,0)),(1,(-1,0,0,0,0,1)),(-3,(-1,0,1,0,0,0)),(1,(0,0,-1,0,0,1)),(6,(0,0,0,0,0,0)),(1,(0,0,0,0,0,1)),(-3,(0,0,1,0,0,0))]),(7,[(-3,(-1,0,-1,0,0,1)),(-5,(-1,0,0,0,0,0)),(1,(-1,0,0,0,0,1)),(-2,(-1,0,1,0,0,0)),(1,(0,0,-1,0,0,1)),(1,(0,0,0,0,0,0)),(2,(0,0,0,0,0,1)),(-2,(0,0,1,0,0,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet37S4_0_4_5_6_7_8_10 : detFuel 7 SixDet37M [0, 4, 5, 6, 7, 8, 10] 4 = SixDet37S4_0_4_5_6_7_8_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet37M [4, 5, 6, 7, 8, 10] 5)) (addUP (negUP (mulEntry (Entry.diag 3) (detFuel 6 SixDet37M [0, 5, 6, 7, 8, 10] 5))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet37M [0, 4, 6, 7, 8, 10] 5)) (addUP (mulEntry (Entry.off (1, 0, 0, 0, 0, 0)) (detFuel 6 SixDet37M [0, 4, 5, 6, 8, 10] 5)) ([])))) = SixDet37S4_0_4_5_6_7_8_10Val
  rw [SixDet37S5_4_5_6_7_8_10, SixDet37S5_0_5_6_7_8_10, SixDet37S5_0_4_6_7_8_10, SixDet37S5_0_4_5_6_8_10]
  all_goals decide +kernel

def SixDet37S4_0_4_5_6_8_9_10Val : UPoly := [(2,[(1,(-1,0,0,0,0,0))]),(3,[(12,(-1,0,0,0,0,0)),(-1,(0,0,0,0,0,0))]),(4,[(52,(-1,0,0,0,0,0)),(-9,(0,0,0,0,0,0))]),(5,[(1,(-1,0,-1,0,0,1)),(99,(-1,0,0,0,0,0)),(1,(-1,0,1,0,0,-1)),(-25,(0,0,0,0,0,0)),(-1,(0,0,1,0,0,0))]),(6,[(4,(-1,0,-1,0,0,1)),(79,(-1,0,0,0,0,0)),(4,(-1,0,1,0,0,-1)),(-1,(0,0,-1,0,0,1)),(-23,(0,0,0,0,0,0)),(-1,(0,0,1,0,0,-1)),(-4,(0,0,1,0,0,0))]),(7,[(3,(-1,0,-1,0,0,1)),(20,(-1,0,0,0,0,0)),(3,(-1,0,1,0,0,-1)),(-1,(0,0,-1,0,0,1)),(-5,(0,0,0,0,0,0)),(-1,(0,0,0,0,0,1)),(-1,(0,0,1,0,0,-1)),(-3,(0,0,1,0,0,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet37S4_0_4_5_6_8_9_10 : detFuel 7 SixDet37M [0, 4, 5, 6, 8, 9, 10] 4 = SixDet37S4_0_4_5_6_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet37M [4, 5, 6, 8, 9, 10] 5)) (addUP (negUP (mulEntry (Entry.diag 3) (detFuel 6 SixDet37M [0, 5, 6, 8, 9, 10] 5))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet37M [0, 4, 6, 8, 9, 10] 5)) ([]))) = SixDet37S4_0_4_5_6_8_9_10Val
  rw [SixDet37S5_4_5_6_8_9_10, SixDet37S5_0_5_6_8_9_10, SixDet37S5_0_4_6_8_9_10]
  all_goals decide +kernel

def SixDet37S4_0_5_6_7_8_9_10Val : UPoly := [(1,[(1,(0,0,0,0,0,0))]),(2,[(15,(0,0,0,0,0,0))]),(3,[(84,(0,0,0,0,0,0))]),(4,[(1,(0,0,-1,0,0,0)),(1,(0,0,-1,0,0,1)),(221,(0,0,0,0,0,0)),(1,(0,0,1,0,0,-1)),(1,(0,0,1,0,0,0))]),(5,[(5,(0,0,-1,0,0,0)),(6,(0,0,-1,0,0,1)),(282,(0,0,0,0,0,0)),(6,(0,0,1,0,0,-1)),(5,(0,0,1,0,0,0))]),(6,[(7,(0,0,-1,0,0,0)),(9,(0,0,-1,0,0,1)),(1,(0,0,0,0,0,-1)),(162,(0,0,0,0,0,0)),(1,(0,0,0,0,0,1)),(9,(0,0,1,0,0,-1)),(7,(0,0,1,0,0,0))]),(7,[(3,(0,0,-1,0,0,0)),(4,(0,0,-1,0,0,1)),(1,(0,0,0,0,0,-1)),(31,(0,0,0,0,0,0)),(1,(0,0,0,0,0,1)),(4,(0,0,1,0,0,-1)),(3,(0,0,1,0,0,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet37S4_0_5_6_7_8_9_10 : detFuel 7 SixDet37M [0, 5, 6, 7, 8, 9, 10] 4 = SixDet37S4_0_5_6_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet37M [5, 6, 7, 8, 9, 10] 5)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet37M [0, 6, 7, 8, 9, 10] 5))) (addUP (negUP (mulEntry (Entry.off (1, 0, 0, 0, 0, 0)) (detFuel 6 SixDet37M [0, 5, 6, 8, 9, 10] 5))) ([]))) = SixDet37S4_0_5_6_7_8_9_10Val
  rw [SixDet37S5_5_6_7_8_9_10, SixDet37S5_0_6_7_8_9_10, SixDet37S5_0_5_6_8_9_10]
  all_goals decide +kernel

def SixDet37S4_1_2_3_5_6_8_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet37S4_1_2_3_5_6_8_10 : detFuel 7 SixDet37M [1, 2, 3, 5, 6, 8, 10] 4 = SixDet37S4_1_2_3_5_6_8_10Val := by
  all_goals decide +kernel

def SixDet37S4_1_2_4_5_6_8_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet37S4_1_2_4_5_6_8_10 : detFuel 7 SixDet37M [1, 2, 4, 5, 6, 8, 10] 4 = SixDet37S4_1_2_4_5_6_8_10Val := by
  all_goals decide +kernel

def SixDet37S4_1_2_5_6_7_8_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet37S4_1_2_5_6_7_8_10 : detFuel 7 SixDet37M [1, 2, 5, 6, 7, 8, 10] 4 = SixDet37S4_1_2_5_6_7_8_10Val := by
  all_goals decide +kernel

def SixDet37S4_1_2_5_6_8_9_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet37S4_1_2_5_6_8_9_10 : detFuel 7 SixDet37M [1, 2, 5, 6, 8, 9, 10] 4 = SixDet37S4_1_2_5_6_8_9_10Val := by
  all_goals decide +kernel

def SixDet37S4_1_3_4_5_6_8_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet37S4_1_3_4_5_6_8_10 : detFuel 7 SixDet37M [1, 3, 4, 5, 6, 8, 10] 4 = SixDet37S4_1_3_4_5_6_8_10Val := by
  change addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet37M [1, 4, 5, 6, 8, 10] 5))) (addUP (mulEntry (Entry.diag 3) (detFuel 6 SixDet37M [1, 3, 5, 6, 8, 10] 5)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet37M [1, 3, 4, 6, 8, 10] 5))) ([]))) = SixDet37S4_1_3_4_5_6_8_10Val
  rw [SixDet37S5_1_4_5_6_8_10, SixDet37S5_1_3_5_6_8_10, SixDet37S5_1_3_4_6_8_10]
  all_goals decide +kernel

def SixDet37S4_1_3_5_6_7_8_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet37S4_1_3_5_6_7_8_10 : detFuel 7 SixDet37M [1, 3, 5, 6, 7, 8, 10] 4 = SixDet37S4_1_3_5_6_7_8_10Val := by
  change addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet37M [1, 5, 6, 7, 8, 10] 5))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet37M [1, 3, 6, 7, 8, 10] 5)) (addUP (mulEntry (Entry.off (1, 0, 0, 0, 0, 0)) (detFuel 6 SixDet37M [1, 3, 5, 6, 8, 10] 5)) ([]))) = SixDet37S4_1_3_5_6_7_8_10Val
  rw [SixDet37S5_1_5_6_7_8_10, SixDet37S5_1_3_6_7_8_10, SixDet37S5_1_3_5_6_8_10]
  all_goals decide +kernel

def SixDet37S4_1_3_5_6_8_9_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet37S4_1_3_5_6_8_9_10 : detFuel 7 SixDet37M [1, 3, 5, 6, 8, 9, 10] 4 = SixDet37S4_1_3_5_6_8_9_10Val := by
  all_goals decide +kernel

def SixDet37S4_1_4_5_6_7_8_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet37S4_1_4_5_6_7_8_10 : detFuel 7 SixDet37M [1, 4, 5, 6, 7, 8, 10] 4 = SixDet37S4_1_4_5_6_7_8_10Val := by
  change addUP (negUP (mulEntry (Entry.diag 3) (detFuel 6 SixDet37M [1, 5, 6, 7, 8, 10] 5))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet37M [1, 4, 6, 7, 8, 10] 5)) (addUP (mulEntry (Entry.off (1, 0, 0, 0, 0, 0)) (detFuel 6 SixDet37M [1, 4, 5, 6, 8, 10] 5)) ([]))) = SixDet37S4_1_4_5_6_7_8_10Val
  rw [SixDet37S5_1_5_6_7_8_10, SixDet37S5_1_4_6_7_8_10, SixDet37S5_1_4_5_6_8_10]
  all_goals decide +kernel

def SixDet37S4_1_4_5_6_8_9_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet37S4_1_4_5_6_8_9_10 : detFuel 7 SixDet37M [1, 4, 5, 6, 8, 9, 10] 4 = SixDet37S4_1_4_5_6_8_9_10Val := by
  all_goals decide +kernel

def SixDet37S4_1_5_6_7_8_9_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet37S4_1_5_6_7_8_9_10 : detFuel 7 SixDet37M [1, 5, 6, 7, 8, 9, 10] 4 = SixDet37S4_1_5_6_7_8_9_10Val := by
  all_goals decide +kernel

def SixDet37S4_2_3_4_5_6_8_10Val : UPoly := [(2,[(1,(-1,0,0,-1,0,0))]),(3,[(11,(-1,0,0,-1,0,0))]),(4,[(44,(-1,0,0,-1,0,0)),(1,(0,0,0,-1,0,0))]),(5,[(78,(-1,0,0,-1,0,0)),(6,(0,0,0,-1,0,0))]),(6,[(59,(-1,0,0,-1,0,0)),(9,(0,0,0,-1,0,0)),(1,(0,0,1,-1,0,0))]),(7,[(14,(-1,0,0,-1,0,0)),(3,(0,0,0,-1,0,0)),(2,(0,0,1,-1,0,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet37S4_2_3_4_5_6_8_10 : detFuel 7 SixDet37M [2, 3, 4, 5, 6, 8, 10] 4 = SixDet37S4_2_3_4_5_6_8_10Val := by
  change addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet37M [2, 4, 5, 6, 8, 10] 5))) (addUP (mulEntry (Entry.diag 3) (detFuel 6 SixDet37M [2, 3, 5, 6, 8, 10] 5)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet37M [2, 3, 4, 6, 8, 10] 5))) ([]))) = SixDet37S4_2_3_4_5_6_8_10Val
  rw [SixDet37S5_2_4_5_6_8_10, SixDet37S5_2_3_5_6_8_10, SixDet37S5_2_3_4_6_8_10]
  all_goals decide +kernel

def SixDet37S4_2_3_5_6_7_8_10Val : UPoly := [(2,[(-1,(0,0,0,-1,0,0))]),(3,[(-11,(0,0,0,-1,0,0))]),(4,[(-1,(-1,0,0,-1,0,0)),(-42,(0,0,0,-1,0,0))]),(5,[(-6,(-1,0,0,-1,0,0)),(-1,(0,0,-1,-1,0,0)),(-67,(0,0,0,-1,0,0)),(-1,(0,0,1,-1,0,0))]),(6,[(-1,(-1,0,-1,-1,0,0)),(-9,(-1,0,0,-1,0,0)),(-3,(0,0,-1,-1,0,0)),(-43,(0,0,0,-1,0,0)),(-3,(0,0,1,-1,0,0))]),(7,[(-2,(-1,0,-1,-1,0,0)),(-3,(-1,0,0,-1,0,0)),(-2,(0,0,-1,-1,0,0)),(-8,(0,0,0,-1,0,0)),(-2,(0,0,1,-1,0,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet37S4_2_3_5_6_7_8_10 : detFuel 7 SixDet37M [2, 3, 5, 6, 7, 8, 10] 4 = SixDet37S4_2_3_5_6_7_8_10Val := by
  change addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet37M [2, 5, 6, 7, 8, 10] 5))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet37M [2, 3, 6, 7, 8, 10] 5)) (addUP (mulEntry (Entry.off (1, 0, 0, 0, 0, 0)) (detFuel 6 SixDet37M [2, 3, 5, 6, 8, 10] 5)) ([]))) = SixDet37S4_2_3_5_6_7_8_10Val
  rw [SixDet37S5_2_5_6_7_8_10, SixDet37S5_2_3_6_7_8_10, SixDet37S5_2_3_5_6_8_10]
  all_goals decide +kernel

def SixDet37S4_2_3_5_6_8_9_10Val : UPoly := [(3,[(1,(0,0,0,-1,0,0))]),(4,[(8,(0,0,0,-1,0,0))]),(5,[(1,(0,0,-1,-1,0,0)),(21,(0,0,0,-1,0,0)),(1,(0,0,1,-1,0,-1))]),(6,[(1,(-1,0,-1,-1,0,0)),(3,(0,0,-1,-1,0,0)),(-1,(0,0,0,-1,0,-1)),(20,(0,0,0,-1,0,0)),(4,(0,0,1,-1,0,-1))]),(7,[(2,(-1,0,-1,-1,0,0)),(-1,(-1,0,0,-1,0,-1)),(2,(0,0,-1,-1,0,0)),(-1,(0,0,0,-1,0,-1)),(5,(0,0,0,-1,0,0)),(3,(0,0,1,-1,0,-1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet37S4_2_3_5_6_8_9_10 : detFuel 7 SixDet37M [2, 3, 5, 6, 8, 9, 10] 4 = SixDet37S4_2_3_5_6_8_9_10Val := by
  all_goals decide +kernel

def SixDet37S4_2_4_5_6_7_8_10Val : UPoly := [(1,[(-1,(0,0,0,-1,0,0))]),(2,[(-15,(0,0,0,-1,0,0))]),(3,[(-85,(0,0,0,-1,0,0))]),(4,[(-1,(-1,0,0,-1,0,0)),(-1,(0,0,-1,-1,0,0)),(-228,(0,0,0,-1,0,0)),(-1,(0,0,1,-1,0,0)),(-1,(1,0,0,-1,0,0))]),(5,[(-6,(-1,0,0,-1,0,0)),(-6,(0,0,-1,-1,0,0)),(-296,(0,0,0,-1,0,0)),(-6,(0,0,1,-1,0,0)),(-6,(1,0,0,-1,0,0))]),(6,[(-1,(-1,0,-1,-1,0,0)),(-9,(-1,0,0,-1,0,0)),(-10,(0,0,-1,-1,0,0)),(-169,(0,0,0,-1,0,0)),(-10,(0,0,1,-1,0,0)),(-9,(1,0,0,-1,0,0)),(-1,(1,0,1,-1,0,0))]),(7,[(-2,(-1,0,-1,-1,0,0)),(-3,(-1,0,0,-1,0,0)),(-4,(0,0,-1,-1,0,0)),(-31,(0,0,0,-1,0,0)),(-4,(0,0,1,-1,0,0)),(-3,(1,0,0,-1,0,0)),(-2,(1,0,1,-1,0,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet37S4_2_4_5_6_7_8_10 : detFuel 7 SixDet37M [2, 4, 5, 6, 7, 8, 10] 4 = SixDet37S4_2_4_5_6_7_8_10Val := by
  change addUP (negUP (mulEntry (Entry.diag 3) (detFuel 6 SixDet37M [2, 5, 6, 7, 8, 10] 5))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet37M [2, 4, 6, 7, 8, 10] 5)) (addUP (mulEntry (Entry.off (1, 0, 0, 0, 0, 0)) (detFuel 6 SixDet37M [2, 4, 5, 6, 8, 10] 5)) ([]))) = SixDet37S4_2_4_5_6_7_8_10Val
  rw [SixDet37S5_2_5_6_7_8_10, SixDet37S5_2_4_6_7_8_10, SixDet37S5_2_4_5_6_8_10]
  all_goals decide +kernel

def SixDet37S4_2_4_5_6_8_9_10Val : UPoly := [(2,[(1,(0,0,0,-1,0,0))]),(3,[(11,(0,0,0,-1,0,0))]),(4,[(1,(0,0,-1,-1,0,0)),(44,(0,0,0,-1,0,0)),(1,(0,0,1,-1,0,-1))]),(5,[(6,(0,0,-1,-1,0,0)),(-1,(0,0,0,-1,0,-1)),(77,(0,0,0,-1,0,0)),(7,(0,0,1,-1,0,-1))]),(6,[(1,(-1,0,-1,-1,0,0)),(10,(0,0,-1,-1,0,0)),(-4,(0,0,0,-1,0,-1)),(55,(0,0,0,-1,0,0)),(14,(0,0,1,-1,0,-1))]),(7,[(2,(-1,0,-1,-1,0,0)),(-1,(-1,0,0,-1,0,-1)),(4,(0,0,-1,-1,0,0)),(-2,(0,0,0,-1,0,-1)),(11,(0,0,0,-1,0,0)),(7,(0,0,1,-1,0,-1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet37S4_2_4_5_6_8_9_10 : detFuel 7 SixDet37M [2, 4, 5, 6, 8, 9, 10] 4 = SixDet37S4_2_4_5_6_8_9_10Val := by
  change addUP (negUP (mulEntry (Entry.diag 3) (detFuel 6 SixDet37M [2, 5, 6, 8, 9, 10] 5))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet37M [2, 4, 6, 8, 9, 10] 5)) ([])) = SixDet37S4_2_4_5_6_8_9_10Val
  rw [SixDet37S5_2_5_6_8_9_10, SixDet37S5_2_4_6_8_9_10]
  all_goals decide +kernel

def SixDet37S4_2_5_6_7_8_9_10Val : UPoly := [(3,[(1,(1,0,0,-1,0,0))]),(4,[(-1,(0,0,0,-1,0,0)),(8,(1,0,0,-1,0,0))]),(5,[(1,(0,0,-1,-1,0,0)),(-5,(0,0,0,-1,0,0)),(1,(1,0,-1,-1,0,0)),(21,(1,0,0,-1,0,0)),(1,(1,0,1,-1,0,-1))]),(6,[(3,(0,0,-1,-1,0,0)),(-1,(0,0,0,-1,0,-1)),(-6,(0,0,0,-1,0,0)),(-1,(0,0,1,-1,0,-1)),(3,(1,0,-1,-1,0,0)),(-1,(1,0,0,-1,0,-1)),(20,(1,0,0,-1,0,0)),(4,(1,0,1,-1,0,-1))]),(7,[(2,(0,0,-1,-1,0,0)),(-2,(0,0,0,-1,0,-1)),(-1,(0,0,0,-1,0,0)),(-1,(0,0,1,-1,0,-1)),(2,(1,0,-1,-1,0,0)),(-1,(1,0,0,-1,0,-1)),(5,(1,0,0,-1,0,0)),(3,(1,0,1,-1,0,-1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet37S4_2_5_6_7_8_9_10 : detFuel 7 SixDet37M [2, 5, 6, 7, 8, 9, 10] 4 = SixDet37S4_2_5_6_7_8_9_10Val := by
  change addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet37M [2, 6, 7, 8, 9, 10] 5))) (addUP (negUP (mulEntry (Entry.off (1, 0, 0, 0, 0, 0)) (detFuel 6 SixDet37M [2, 5, 6, 8, 9, 10] 5))) ([])) = SixDet37S4_2_5_6_7_8_9_10Val
  rw [SixDet37S5_2_6_7_8_9_10, SixDet37S5_2_5_6_8_9_10]
  all_goals decide +kernel

def typedRow247 : LPoly := [(-1,(0,0,0,-1,0,0))]
def typedRow248 : LPoly := [(1,(-1,0,0,0,0,0)),(-15,(0,0,0,-1,0,0))]
def typedRow249 : LPoly := [(10,(-1,0,0,0,0,0)),(-85,(0,0,0,-1,0,0))]
def typedRow250 : LPoly := [(1,(-1,0,-1,0,0,1)),(-1,(-1,0,0,-1,0,0)),(36,(-1,0,0,0,0,0)),(1,(-1,0,1,0,0,0)),(-1,(0,0,-1,-1,0,0)),(-228,(0,0,0,-1,0,0)),(1,(0,0,0,0,0,0)),(-1,(0,0,1,-1,0,0)),(-1,(1,0,0,-1,0,0))]
def typedRow251 : LPoly := [(6,(-1,0,-1,0,0,1)),(-6,(-1,0,0,-1,0,0)),(56,(-1,0,0,0,0,0)),(-1,(-1,0,0,0,0,1)),(5,(-1,0,1,0,0,0)),(-6,(0,0,-1,-1,0,0)),(-296,(0,0,0,-1,0,0)),(5,(0,0,0,0,0,0)),(-6,(0,0,1,-1,0,0)),(-1,(0,0,1,0,0,0)),(-6,(1,0,0,-1,0,0))]
def typedRow252 : LPoly := [(-1,(-1,0,-1,-1,0,0)),(10,(-1,0,-1,0,0,1)),(-9,(-1,0,0,-1,0,0)),(35,(-1,0,0,0,0,0)),(-3,(-1,0,0,0,0,1)),(7,(-1,0,1,0,0,0)),(-10,(0,0,-1,-1,0,0)),(1,(0,0,-1,0,0,1)),(-169,(0,0,0,-1,0,0)),(6,(0,0,0,0,0,0)),(1,(0,0,0,0,0,1)),(-10,(0,0,1,-1,0,0)),(-2,(0,0,1,0,0,0)),(-9,(1,0,0,-1,0,0)),(-1,(1,0,1,-1,0,0))]
def typedRow253 : LPoly := [(-2,(-1,0,-1,-1,0,0)),(4,(-1,0,-1,0,0,1)),(-3,(-1,0,0,-1,0,0)),(6,(-1,0,0,0,0,0)),(-1,(-1,0,0,0,0,1)),(2,(-1,0,1,0,0,0)),(-4,(0,0,-1,-1,0,0)),(1,(0,0,-1,0,0,1)),(-31,(0,0,0,-1,0,0)),(1,(0,0,0,0,0,0)),(1,(0,0,0,0,0,1)),(-4,(0,0,1,-1,0,0)),(-3,(1,0,0,-1,0,0)),(-2,(1,0,1,-1,0,0))]
def SixDet37S4_3_4_5_6_7_8_10Val : UPoly := [(1,typedRow247),(2,typedRow248),(3,typedRow249),(4,typedRow250),(5,typedRow251),(6,typedRow252),(7,typedRow253)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet37S4_3_4_5_6_7_8_10 : detFuel 7 SixDet37M [3, 4, 5, 6, 7, 8, 10] 4 = SixDet37S4_3_4_5_6_7_8_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet37M [4, 5, 6, 7, 8, 10] 5)) (addUP (negUP (mulEntry (Entry.diag 3) (detFuel 6 SixDet37M [3, 5, 6, 7, 8, 10] 5))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet37M [3, 4, 6, 7, 8, 10] 5)) (addUP (mulEntry (Entry.off (1, 0, 0, 0, 0, 0)) (detFuel 6 SixDet37M [3, 4, 5, 6, 8, 10] 5)) ([])))) = SixDet37S4_3_4_5_6_7_8_10Val
  rw [SixDet37S5_4_5_6_7_8_10, SixDet37S5_3_5_6_7_8_10, SixDet37S5_3_4_6_7_8_10, SixDet37S5_3_4_5_6_8_10]
  all_goals decide +kernel

def typedRow254 : LPoly := [(-1,(-1,0,0,0,0,0))]
def typedRow255 : LPoly := [(-14,(-1,0,0,0,0,0)),(1,(0,0,0,-1,0,0))]
def typedRow256 : LPoly := [(-75,(-1,0,0,0,0,0)),(11,(0,0,0,-1,0,0)),(-1,(0,0,0,0,0,0))]
def typedRow257 : LPoly := [(-1,(-1,0,-1,0,0,1)),(-193,(-1,0,0,0,0,0)),(-1,(-1,0,1,0,0,-1)),(1,(0,0,-1,-1,0,0)),(44,(0,0,0,-1,0,0)),(-9,(0,0,0,0,0,0)),(1,(0,0,1,-1,0,-1))]
def typedRow258 : LPoly := [(-6,(-1,0,-1,0,0,1)),(-244,(-1,0,0,0,0,0)),(-6,(-1,0,1,0,0,-1)),(6,(0,0,-1,-1,0,0)),(-1,(0,0,0,-1,0,-1)),(77,(0,0,0,-1,0,0)),(-25,(0,0,0,0,0,0)),(7,(0,0,1,-1,0,-1)),(-1,(0,0,1,0,0,0))]
def typedRow259 : LPoly := [(1,(-1,0,-1,-1,0,0)),(-10,(-1,0,-1,0,0,1)),(-137,(-1,0,0,0,0,0)),(-10,(-1,0,1,0,0,-1)),(10,(0,0,-1,-1,0,0)),(-1,(0,0,-1,0,0,1)),(-4,(0,0,0,-1,0,-1)),(55,(0,0,0,-1,0,0)),(-23,(0,0,0,0,0,0)),(14,(0,0,1,-1,0,-1)),(-1,(0,0,1,0,0,-1)),(-4,(0,0,1,0,0,0))]
def typedRow260 : LPoly := [(2,(-1,0,-1,-1,0,0)),(-4,(-1,0,-1,0,0,1)),(-1,(-1,0,0,-1,0,-1)),(-25,(-1,0,0,0,0,0)),(-4,(-1,0,1,0,0,-1)),(4,(0,0,-1,-1,0,0)),(-1,(0,0,-1,0,0,1)),(-2,(0,0,0,-1,0,-1)),(11,(0,0,0,-1,0,0)),(-5,(0,0,0,0,0,0)),(-1,(0,0,0,0,0,1)),(7,(0,0,1,-1,0,-1)),(-1,(0,0,1,0,0,-1)),(-3,(0,0,1,0,0,0))]
def SixDet37S4_3_4_5_6_8_9_10Val : UPoly := [(1,typedRow254),(2,typedRow255),(3,typedRow256),(4,typedRow257),(5,typedRow258),(6,typedRow259),(7,typedRow260)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet37S4_3_4_5_6_8_9_10 : detFuel 7 SixDet37M [3, 4, 5, 6, 8, 9, 10] 4 = SixDet37S4_3_4_5_6_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet37M [4, 5, 6, 8, 9, 10] 5)) (addUP (negUP (mulEntry (Entry.diag 3) (detFuel 6 SixDet37M [3, 5, 6, 8, 9, 10] 5))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet37M [3, 4, 6, 8, 9, 10] 5)) ([]))) = SixDet37S4_3_4_5_6_8_9_10Val
  rw [SixDet37S5_4_5_6_8_9_10, SixDet37S5_3_5_6_8_9_10, SixDet37S5_3_4_6_8_9_10]
  all_goals decide +kernel

def typedRow261 : LPoly := [(1,(0,0,0,0,0,0))]
def typedRow262 : LPoly := [(14,(0,0,0,0,0,0))]
def typedRow263 : LPoly := [(1,(-1,0,0,0,0,0)),(72,(0,0,0,0,0,0)),(1,(1,0,0,-1,0,0))]
def typedRow264 : LPoly := [(9,(-1,0,0,0,0,0)),(1,(0,0,-1,0,0,0)),(1,(0,0,-1,0,0,1)),(-1,(0,0,0,-1,0,0)),(169,(0,0,0,0,0,0)),(1,(0,0,1,0,0,-1)),(1,(0,0,1,0,0,0)),(8,(1,0,0,-1,0,0))]
def typedRow265 : LPoly := [(1,(-1,0,-1,0,0,0)),(25,(-1,0,0,0,0,0)),(1,(0,0,-1,-1,0,0)),(5,(0,0,-1,0,0,0)),(5,(0,0,-1,0,0,1)),(-5,(0,0,0,-1,0,0)),(183,(0,0,0,0,0,0)),(5,(0,0,1,0,0,-1)),(5,(0,0,1,0,0,0)),(1,(1,0,-1,-1,0,0)),(21,(1,0,0,-1,0,0)),(1,(1,0,1,-1,0,-1))]
def typedRow266 : LPoly := [(4,(-1,0,-1,0,0,0)),(1,(-1,0,-1,0,0,1)),(23,(-1,0,0,0,0,0)),(1,(-1,0,1,0,0,-1)),(3,(0,0,-1,-1,0,0)),(7,(0,0,-1,0,0,0)),(5,(0,0,-1,0,0,1)),(-1,(0,0,0,-1,0,-1)),(-6,(0,0,0,-1,0,0)),(1,(0,0,0,0,0,-1)),(83,(0,0,0,0,0,0)),(1,(0,0,0,0,0,1)),(-1,(0,0,1,-1,0,-1)),(5,(0,0,1,0,0,-1)),(7,(0,0,1,0,0,0)),(3,(1,0,-1,-1,0,0)),(-1,(1,0,0,-1,0,-1)),(20,(1,0,0,-1,0,0)),(4,(1,0,1,-1,0,-1))]
def typedRow267 : LPoly := [(3,(-1,0,-1,0,0,0)),(1,(-1,0,-1,0,0,1)),(1,(-1,0,0,0,0,-1)),(5,(-1,0,0,0,0,0)),(1,(-1,0,1,0,0,-1)),(2,(0,0,-1,-1,0,0)),(3,(0,0,-1,0,0,0)),(1,(0,0,-1,0,0,1)),(-2,(0,0,0,-1,0,-1)),(-1,(0,0,0,-1,0,0)),(1,(0,0,0,0,0,-1)),(11,(0,0,0,0,0,0)),(1,(0,0,0,0,0,1)),(-1,(0,0,1,-1,0,-1)),(1,(0,0,1,0,0,-1)),(3,(0,0,1,0,0,0)),(2,(1,0,-1,-1,0,0)),(-1,(1,0,0,-1,0,-1)),(5,(1,0,0,-1,0,0)),(3,(1,0,1,-1,0,-1))]
def SixDet37S4_3_5_6_7_8_9_10Val : UPoly := [(1,typedRow261),(2,typedRow262),(3,typedRow263),(4,typedRow264),(5,typedRow265),(6,typedRow266),(7,typedRow267)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet37S4_3_5_6_7_8_9_10 : detFuel 7 SixDet37M [3, 5, 6, 7, 8, 9, 10] 4 = SixDet37S4_3_5_6_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet37M [5, 6, 7, 8, 9, 10] 5)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet37M [3, 6, 7, 8, 9, 10] 5))) (addUP (negUP (mulEntry (Entry.off (1, 0, 0, 0, 0, 0)) (detFuel 6 SixDet37M [3, 5, 6, 8, 9, 10] 5))) ([]))) = SixDet37S4_3_5_6_7_8_9_10Val
  rw [SixDet37S5_5_6_7_8_9_10, SixDet37S5_3_6_7_8_9_10, SixDet37S5_3_5_6_8_9_10]
  all_goals decide +kernel

def typedRow268 : LPoly := [(1,(0,0,0,0,0,0))]
def typedRow269 : LPoly := [(18,(0,0,0,0,0,0))]
def typedRow270 : LPoly := [(127,(0,0,0,0,0,0))]
def typedRow271 : LPoly := [(1,(-1,0,0,0,0,0)),(1,(0,0,-1,0,0,0)),(1,(0,0,-1,0,0,1)),(448,(0,0,0,0,0,0)),(1,(0,0,1,0,0,-1)),(1,(0,0,1,0,0,0)),(1,(1,0,0,0,0,0))]
def typedRow272 : LPoly := [(9,(-1,0,0,0,0,0)),(8,(0,0,-1,0,0,0)),(9,(0,0,-1,0,0,1)),(833,(0,0,0,0,0,0)),(9,(0,0,1,0,0,-1)),(8,(0,0,1,0,0,0)),(9,(1,0,0,0,0,0))]
def typedRow273 : LPoly := [(1,(-1,0,-1,0,0,0)),(25,(-1,0,0,0,0,0)),(21,(0,0,-1,0,0,0)),(25,(0,0,-1,0,0,1)),(1,(0,0,0,0,0,-1)),(789,(0,0,0,0,0,0)),(1,(0,0,0,0,0,1)),(25,(0,0,1,0,0,-1)),(21,(0,0,1,0,0,0)),(25,(1,0,0,0,0,0)),(1,(1,0,1,0,0,0))]
def typedRow274 : LPoly := [(4,(-1,0,-1,0,0,0)),(1,(-1,0,-1,0,0,1)),(23,(-1,0,0,0,0,0)),(1,(-1,0,1,0,0,-1)),(20,(0,0,-1,0,0,0)),(23,(0,0,-1,0,0,1)),(4,(0,0,0,0,0,-1)),(339,(0,0,0,0,0,0)),(4,(0,0,0,0,0,1)),(23,(0,0,1,0,0,-1)),(20,(0,0,1,0,0,0)),(1,(1,0,-1,0,0,1)),(23,(1,0,0,0,0,0)),(1,(1,0,1,0,0,-1)),(4,(1,0,1,0,0,0))]
def typedRow275 : LPoly := [(3,(-1,0,-1,0,0,0)),(1,(-1,0,-1,0,0,1)),(1,(-1,0,0,0,0,-1)),(5,(-1,0,0,0,0,0)),(1,(-1,0,1,0,0,-1)),(6,(0,0,-1,0,0,0)),(6,(0,0,-1,0,0,1)),(2,(0,0,0,0,0,-1)),(48,(0,0,0,0,0,0)),(2,(0,0,0,0,0,1)),(6,(0,0,1,0,0,-1)),(6,(0,0,1,0,0,0)),(1,(1,0,-1,0,0,1)),(5,(1,0,0,0,0,0)),(1,(1,0,0,0,0,1)),(1,(1,0,1,0,0,-1)),(3,(1,0,1,0,0,0))]
def SixDet37S4_4_5_6_7_8_9_10Val : UPoly := [(0,typedRow268),(1,typedRow269),(2,typedRow270),(3,typedRow271),(4,typedRow272),(5,typedRow273),(6,typedRow274),(7,typedRow275)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet37S4_4_5_6_7_8_9_10 : detFuel 7 SixDet37M [4, 5, 6, 7, 8, 9, 10] 4 = SixDet37S4_4_5_6_7_8_9_10Val := by
  change addUP (mulEntry (Entry.diag 3) (detFuel 6 SixDet37M [5, 6, 7, 8, 9, 10] 5)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet37M [4, 6, 7, 8, 9, 10] 5))) (addUP (negUP (mulEntry (Entry.off (1, 0, 0, 0, 0, 0)) (detFuel 6 SixDet37M [4, 5, 6, 8, 9, 10] 5))) ([]))) = SixDet37S4_4_5_6_7_8_9_10Val
  rw [SixDet37S5_5_6_7_8_9_10, SixDet37S5_4_6_7_8_9_10, SixDet37S5_4_5_6_8_9_10]
  all_goals decide +kernel

def SixDet37S3_0_1_2_5_6_7_8_10Val : UPoly := [(3,[(-1,(0,-1,0,-1,0,0))]),(4,[(-12,(0,-1,0,-1,0,0))]),(5,[(-51,(0,-1,0,-1,0,0))]),(6,[(-1,(0,-1,-1,-1,0,0)),(-94,(0,-1,0,-1,0,0)),(-1,(0,-1,1,-1,0,0))]),(7,[(-3,(0,-1,-1,-1,0,0)),(-74,(0,-1,0,-1,0,0)),(-3,(0,-1,1,-1,0,0))]),(8,[(-2,(0,-1,-1,-1,0,0)),(-19,(0,-1,0,-1,0,0)),(-2,(0,-1,1,-1,0,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet37S3_0_1_2_5_6_7_8_10 : detFuel 8 SixDet37M [0, 1, 2, 5, 6, 7, 8, 10] 3 = SixDet37S3_0_1_2_5_6_7_8_10Val := by
  change addUP (mulEntry (Entry.off (0, -1, 0, 0, 0, 0)) (detFuel 7 SixDet37M [1, 2, 5, 6, 7, 8, 10] 4)) (addUP (negUP (mulEntry (Entry.off (0, -1, 0, 0, 0, 0)) (detFuel 7 SixDet37M [0, 2, 5, 6, 7, 8, 10] 4))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 7 SixDet37M [0, 1, 5, 6, 7, 8, 10] 4)) (addUP (negUP (mulEntry (Entry.off (1, 0, 0, 0, 0, 0)) (detFuel 7 SixDet37M [0, 1, 2, 5, 6, 8, 10] 4))) ([])))) = SixDet37S3_0_1_2_5_6_7_8_10Val
  rw [SixDet37S4_1_2_5_6_7_8_10, SixDet37S4_0_2_5_6_7_8_10, SixDet37S4_0_1_5_6_7_8_10, SixDet37S4_0_1_2_5_6_8_10]
  all_goals decide +kernel

def SixDet37S3_0_1_3_5_6_7_8_10Val : UPoly := [(3,[(-1,(0,-1,0,-1,0,0))]),(4,[(1,(-1,-1,0,0,0,0)),(-12,(0,-1,0,-1,0,0))]),(5,[(8,(-1,-1,0,0,0,0)),(-51,(0,-1,0,-1,0,0))]),(6,[(1,(-1,-1,-1,0,0,1)),(21,(-1,-1,0,0,0,0)),(1,(-1,-1,1,0,0,0)),(-1,(0,-1,-1,-1,0,0)),(-94,(0,-1,0,-1,0,0)),(-1,(0,-1,1,-1,0,0))]),(7,[(4,(-1,-1,-1,0,0,1)),(20,(-1,-1,0,0,0,0)),(-1,(-1,-1,0,0,0,1)),(3,(-1,-1,1,0,0,0)),(-3,(0,-1,-1,-1,0,0)),(-74,(0,-1,0,-1,0,0)),(-3,(0,-1,1,-1,0,0))]),(8,[(3,(-1,-1,-1,0,0,1)),(5,(-1,-1,0,0,0,0)),(-1,(-1,-1,0,0,0,1)),(2,(-1,-1,1,0,0,0)),(-2,(0,-1,-1,-1,0,0)),(-19,(0,-1,0,-1,0,0)),(-2,(0,-1,1,-1,0,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet37S3_0_1_3_5_6_7_8_10 : detFuel 8 SixDet37M [0, 1, 3, 5, 6, 7, 8, 10] 3 = SixDet37S3_0_1_3_5_6_7_8_10Val := by
  change addUP (mulEntry (Entry.off (0, -1, 0, 0, 0, 0)) (detFuel 7 SixDet37M [1, 3, 5, 6, 7, 8, 10] 4)) (addUP (negUP (mulEntry (Entry.off (0, -1, 0, 0, 0, 0)) (detFuel 7 SixDet37M [0, 3, 5, 6, 7, 8, 10] 4))) (addUP (mulEntry (Entry.diag 3) (detFuel 7 SixDet37M [0, 1, 5, 6, 7, 8, 10] 4)) (addUP (negUP (mulEntry (Entry.off (1, 0, 0, 0, 0, 0)) (detFuel 7 SixDet37M [0, 1, 3, 5, 6, 8, 10] 4))) ([])))) = SixDet37S3_0_1_3_5_6_7_8_10Val
  rw [SixDet37S4_1_3_5_6_7_8_10, SixDet37S4_0_3_5_6_7_8_10, SixDet37S4_0_1_5_6_7_8_10, SixDet37S4_0_1_3_5_6_8_10]
  all_goals decide +kernel

def SixDet37S3_0_1_4_5_6_7_8_10Val : UPoly := [(4,[(1,(-1,-1,0,0,0,0))]),(5,[(8,(-1,-1,0,0,0,0)),(-1,(0,-1,0,0,0,0))]),(6,[(1,(-1,-1,-1,0,0,1)),(21,(-1,-1,0,0,0,0)),(1,(-1,-1,1,0,0,0)),(-5,(0,-1,0,0,0,0)),(1,(0,-1,1,0,0,0))]),(7,[(4,(-1,-1,-1,0,0,1)),(20,(-1,-1,0,0,0,0)),(-1,(-1,-1,0,0,0,1)),(3,(-1,-1,1,0,0,0)),(-1,(0,-1,-1,0,0,1)),(-6,(0,-1,0,0,0,0)),(-1,(0,-1,0,0,0,1)),(3,(0,-1,1,0,0,0))]),(8,[(3,(-1,-1,-1,0,0,1)),(5,(-1,-1,0,0,0,0)),(-1,(-1,-1,0,0,0,1)),(2,(-1,-1,1,0,0,0)),(-1,(0,-1,-1,0,0,1)),(-1,(0,-1,0,0,0,0)),(-2,(0,-1,0,0,0,1)),(2,(0,-1,1,0,0,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet37S3_0_1_4_5_6_7_8_10 : detFuel 8 SixDet37M [0, 1, 4, 5, 6, 7, 8, 10] 3 = SixDet37S3_0_1_4_5_6_7_8_10Val := by
  change addUP (mulEntry (Entry.off (0, -1, 0, 0, 0, 0)) (detFuel 7 SixDet37M [1, 4, 5, 6, 7, 8, 10] 4)) (addUP (negUP (mulEntry (Entry.off (0, -1, 0, 0, 0, 0)) (detFuel 7 SixDet37M [0, 4, 5, 6, 7, 8, 10] 4))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 7 SixDet37M [0, 1, 5, 6, 7, 8, 10] 4)) (addUP (negUP (mulEntry (Entry.off (1, 0, 0, 0, 0, 0)) (detFuel 7 SixDet37M [0, 1, 4, 5, 6, 8, 10] 4))) ([])))) = SixDet37S3_0_1_4_5_6_7_8_10Val
  rw [SixDet37S4_1_4_5_6_7_8_10, SixDet37S4_0_4_5_6_7_8_10, SixDet37S4_0_1_5_6_7_8_10, SixDet37S4_0_1_4_5_6_8_10]
  all_goals decide +kernel

def SixDet37S3_0_1_5_6_7_8_9_10Val : UPoly := [(2,[(-1,(0,-1,0,0,0,0))]),(3,[(-15,(0,-1,0,0,0,0))]),(4,[(-84,(0,-1,0,0,0,0))]),(5,[(-1,(0,-1,-1,0,0,0)),(-1,(0,-1,-1,0,0,1)),(-221,(0,-1,0,0,0,0)),(-1,(0,-1,1,0,0,-1)),(-1,(0,-1,1,0,0,0))]),(6,[(-5,(0,-1,-1,0,0,0)),(-6,(0,-1,-1,0,0,1)),(-282,(0,-1,0,0,0,0)),(-6,(0,-1,1,0,0,-1)),(-5,(0,-1,1,0,0,0))]),(7,[(-7,(0,-1,-1,0,0,0)),(-9,(0,-1,-1,0,0,1)),(-1,(0,-1,0,0,0,-1)),(-162,(0,-1,0,0,0,0)),(-1,(0,-1,0,0,0,1)),(-9,(0,-1,1,0,0,-1)),(-7,(0,-1,1,0,0,0))]),(8,[(-3,(0,-1,-1,0,0,0)),(-4,(0,-1,-1,0,0,1)),(-1,(0,-1,0,0,0,-1)),(-31,(0,-1,0,0,0,0)),(-1,(0,-1,0,0,0,1)),(-4,(0,-1,1,0,0,-1)),(-3,(0,-1,1,0,0,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet37S3_0_1_5_6_7_8_9_10 : detFuel 8 SixDet37M [0, 1, 5, 6, 7, 8, 9, 10] 3 = SixDet37S3_0_1_5_6_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, -1, 0, 0, 0, 0)) (detFuel 7 SixDet37M [1, 5, 6, 7, 8, 9, 10] 4)) (addUP (negUP (mulEntry (Entry.off (0, -1, 0, 0, 0, 0)) (detFuel 7 SixDet37M [0, 5, 6, 7, 8, 9, 10] 4))) (addUP (mulEntry (Entry.off (1, 0, 0, 0, 0, 0)) (detFuel 7 SixDet37M [0, 1, 5, 6, 8, 9, 10] 4)) (addUP (mulEntry (Entry.off (0, 0, 0, 1, 0, 0)) (detFuel 7 SixDet37M [0, 1, 5, 6, 7, 8, 10] 4)) ([])))) = SixDet37S3_0_1_5_6_7_8_9_10Val
  rw [SixDet37S4_1_5_6_7_8_9_10, SixDet37S4_0_5_6_7_8_9_10, SixDet37S4_0_1_5_6_8_9_10, SixDet37S4_0_1_5_6_7_8_10]
  all_goals decide +kernel

def typedRow276 : LPoly := [(1,(0,0,0,-1,0,0))]
def typedRow277 : LPoly := [(-1,(0,-1,0,-1,0,0)),(14,(0,0,0,-1,0,0))]
def typedRow278 : LPoly := [(1,(-1,0,0,0,0,0)),(-11,(0,-1,0,-1,0,0)),(74,(0,0,0,-1,0,0))]
def typedRow279 : LPoly := [(-1,(-1,-1,0,-1,0,0)),(8,(-1,0,0,0,0,0)),(-42,(0,-1,0,-1,0,0)),(1,(0,0,-1,-1,0,0)),(187,(0,0,0,-1,0,0)),(1,(0,0,1,-1,0,0))]
def typedRow280 : LPoly := [(-6,(-1,-1,0,-1,0,0)),(1,(-1,0,-1,0,0,1)),(21,(-1,0,0,0,0,0)),(1,(-1,0,1,0,0,0)),(-1,(0,-1,-1,-1,0,0)),(-67,(0,-1,0,-1,0,0)),(-1,(0,-1,1,-1,0,0)),(5,(0,0,-1,-1,0,0)),(235,(0,0,0,-1,0,0)),(5,(0,0,1,-1,0,0))]
def typedRow281 : LPoly := [(-1,(-1,-1,-1,-1,0,0)),(-9,(-1,-1,0,-1,0,0)),(4,(-1,0,-1,0,0,1)),(20,(-1,0,0,0,0,0)),(-1,(-1,0,0,0,0,1)),(3,(-1,0,1,0,0,0)),(-3,(0,-1,-1,-1,0,0)),(-43,(0,-1,0,-1,0,0)),(-3,(0,-1,1,-1,0,0)),(8,(0,0,-1,-1,0,0)),(136,(0,0,0,-1,0,0)),(8,(0,0,1,-1,0,0))]
def typedRow282 : LPoly := [(-2,(-1,-1,-1,-1,0,0)),(-3,(-1,-1,0,-1,0,0)),(3,(-1,0,-1,0,0,1)),(5,(-1,0,0,0,0,0)),(-1,(-1,0,0,0,0,1)),(2,(-1,0,1,0,0,0)),(-2,(0,-1,-1,-1,0,0)),(-8,(0,-1,0,-1,0,0)),(-2,(0,-1,1,-1,0,0)),(4,(0,0,-1,-1,0,0)),(27,(0,0,0,-1,0,0)),(4,(0,0,1,-1,0,0))]
def SixDet37S3_0_2_3_5_6_7_8_10Val : UPoly := [(2,typedRow276),(3,typedRow277),(4,typedRow278),(5,typedRow279),(6,typedRow280),(7,typedRow281),(8,typedRow282)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet37S3_0_2_3_5_6_7_8_10 : detFuel 8 SixDet37M [0, 2, 3, 5, 6, 7, 8, 10] 3 = SixDet37S3_0_2_3_5_6_7_8_10Val := by
  change addUP (mulEntry (Entry.off (0, -1, 0, 0, 0, 0)) (detFuel 7 SixDet37M [2, 3, 5, 6, 7, 8, 10] 4)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 7 SixDet37M [0, 3, 5, 6, 7, 8, 10] 4))) (addUP (mulEntry (Entry.diag 3) (detFuel 7 SixDet37M [0, 2, 5, 6, 7, 8, 10] 4)) (addUP (negUP (mulEntry (Entry.off (1, 0, 0, 0, 0, 0)) (detFuel 7 SixDet37M [0, 2, 3, 5, 6, 8, 10] 4))) ([])))) = SixDet37S3_0_2_3_5_6_7_8_10Val
  rw [SixDet37S4_2_3_5_6_7_8_10, SixDet37S4_0_3_5_6_7_8_10, SixDet37S4_0_2_5_6_7_8_10, SixDet37S4_0_2_3_5_6_8_10]
  all_goals decide +kernel

def typedRow283 : LPoly := [(-1,(0,-1,0,-1,0,0))]
def typedRow284 : LPoly := [(-15,(0,-1,0,-1,0,0)),(1,(0,0,0,-1,0,0))]
def typedRow285 : LPoly := [(1,(-1,0,0,0,0,0)),(-85,(0,-1,0,-1,0,0)),(11,(0,0,0,-1,0,0))]
def typedRow286 : LPoly := [(-1,(-1,-1,0,-1,0,0)),(8,(-1,0,0,0,0,0)),(-1,(0,-1,-1,-1,0,0)),(-228,(0,-1,0,-1,0,0)),(-1,(0,-1,1,-1,0,0)),(42,(0,0,0,-1,0,0)),(-1,(0,0,0,0,0,0)),(-1,(1,-1,0,-1,0,0)),(1,(1,0,0,-1,0,0))]
def typedRow287 : LPoly := [(-6,(-1,-1,0,-1,0,0)),(1,(-1,0,-1,0,0,1)),(21,(-1,0,0,0,0,0)),(1,(-1,0,1,0,0,0)),(-6,(0,-1,-1,-1,0,0)),(-296,(0,-1,0,-1,0,0)),(-6,(0,-1,1,-1,0,0)),(1,(0,0,-1,-1,0,0)),(67,(0,0,0,-1,0,0)),(-5,(0,0,0,0,0,0)),(1,(0,0,1,-1,0,0)),(1,(0,0,1,0,0,0)),(-6,(1,-1,0,-1,0,0)),(6,(1,0,0,-1,0,0))]
def typedRow288 : LPoly := [(-1,(-1,-1,-1,-1,0,0)),(-9,(-1,-1,0,-1,0,0)),(4,(-1,0,-1,0,0,1)),(20,(-1,0,0,0,0,0)),(-1,(-1,0,0,0,0,1)),(3,(-1,0,1,0,0,0)),(-10,(0,-1,-1,-1,0,0)),(-169,(0,-1,0,-1,0,0)),(-10,(0,-1,1,-1,0,0)),(3,(0,0,-1,-1,0,0)),(-1,(0,0,-1,0,0,1)),(43,(0,0,0,-1,0,0)),(-6,(0,0,0,0,0,0)),(-1,(0,0,0,0,0,1)),(3,(0,0,1,-1,0,0)),(3,(0,0,1,0,0,0)),(-9,(1,-1,0,-1,0,0)),(-1,(1,-1,1,-1,0,0)),(9,(1,0,0,-1,0,0)),(1,(1,0,1,-1,0,0))]
def typedRow289 : LPoly := [(-2,(-1,-1,-1,-1,0,0)),(-3,(-1,-1,0,-1,0,0)),(3,(-1,0,-1,0,0,1)),(5,(-1,0,0,0,0,0)),(-1,(-1,0,0,0,0,1)),(2,(-1,0,1,0,0,0)),(-4,(0,-1,-1,-1,0,0)),(-31,(0,-1,0,-1,0,0)),(-4,(0,-1,1,-1,0,0)),(2,(0,0,-1,-1,0,0)),(-1,(0,0,-1,0,0,1)),(8,(0,0,0,-1,0,0)),(-1,(0,0,0,0,0,0)),(-2,(0,0,0,0,0,1)),(2,(0,0,1,-1,0,0)),(2,(0,0,1,0,0,0)),(-3,(1,-1,0,-1,0,0)),(-2,(1,-1,1,-1,0,0)),(3,(1,0,0,-1,0,0)),(2,(1,0,1,-1,0,0))]
def SixDet37S3_0_2_4_5_6_7_8_10Val : UPoly := [(2,typedRow283),(3,typedRow284),(4,typedRow285),(5,typedRow286),(6,typedRow287),(7,typedRow288),(8,typedRow289)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet37S3_0_2_4_5_6_7_8_10 : detFuel 8 SixDet37M [0, 2, 4, 5, 6, 7, 8, 10] 3 = SixDet37S3_0_2_4_5_6_7_8_10Val := by
  change addUP (mulEntry (Entry.off (0, -1, 0, 0, 0, 0)) (detFuel 7 SixDet37M [2, 4, 5, 6, 7, 8, 10] 4)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 7 SixDet37M [0, 4, 5, 6, 7, 8, 10] 4))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 7 SixDet37M [0, 2, 5, 6, 7, 8, 10] 4)) (addUP (negUP (mulEntry (Entry.off (1, 0, 0, 0, 0, 0)) (detFuel 7 SixDet37M [0, 2, 4, 5, 6, 8, 10] 4))) ([])))) = SixDet37S3_0_2_4_5_6_7_8_10Val
  rw [SixDet37S4_2_4_5_6_7_8_10, SixDet37S4_0_4_5_6_7_8_10, SixDet37S4_0_2_5_6_7_8_10, SixDet37S4_0_2_4_5_6_8_10]
  all_goals decide +kernel

def typedRow290 : LPoly := [(-1,(0,0,0,0,0,0))]
def typedRow291 : LPoly := [(-14,(0,0,0,0,0,0))]
def typedRow292 : LPoly := [(-72,(0,0,0,0,0,0)),(1,(1,-1,0,-1,0,0)),(-1,(1,0,0,-1,0,0))]
def typedRow293 : LPoly := [(-1,(0,-1,0,-1,0,0)),(-1,(0,0,-1,0,0,0)),(-1,(0,0,-1,0,0,1)),(-170,(0,0,0,0,0,0)),(-1,(0,0,1,0,0,-1)),(-1,(0,0,1,0,0,0)),(8,(1,-1,0,-1,0,0)),(-8,(1,0,0,-1,0,0))]
def typedRow294 : LPoly := [(1,(0,-1,-1,-1,0,0)),(-5,(0,-1,0,-1,0,0)),(-4,(0,0,-1,0,0,0)),(-6,(0,0,-1,0,0,1)),(-188,(0,0,0,0,0,0)),(-6,(0,0,1,0,0,-1)),(-4,(0,0,1,0,0,0)),(1,(1,-1,-1,-1,0,0)),(21,(1,-1,0,-1,0,0)),(1,(1,-1,1,-1,0,-1)),(-1,(1,0,-1,-1,0,0)),(-21,(1,0,0,-1,0,0)),(-1,(1,0,1,-1,0,-1))]
def typedRow295 : LPoly := [(3,(0,-1,-1,-1,0,0)),(-1,(0,-1,0,-1,0,-1)),(-6,(0,-1,0,-1,0,0)),(-1,(0,-1,1,-1,0,-1)),(-4,(0,0,-1,0,0,0)),(-9,(0,0,-1,0,0,1)),(-1,(0,0,0,0,0,-1)),(-88,(0,0,0,0,0,0)),(-1,(0,0,0,0,0,1)),(-9,(0,0,1,0,0,-1)),(-4,(0,0,1,0,0,0)),(3,(1,-1,-1,-1,0,0)),(-1,(1,-1,0,-1,0,-1)),(20,(1,-1,0,-1,0,0)),(4,(1,-1,1,-1,0,-1)),(-3,(1,0,-1,-1,0,0)),(1,(1,0,0,-1,0,-1)),(-20,(1,0,0,-1,0,0)),(-4,(1,0,1,-1,0,-1))]
def typedRow296 : LPoly := [(2,(0,-1,-1,-1,0,0)),(-2,(0,-1,0,-1,0,-1)),(-1,(0,-1,0,-1,0,0)),(-1,(0,-1,1,-1,0,-1)),(-1,(0,0,-1,0,0,0)),(-4,(0,0,-1,0,0,1)),(-1,(0,0,0,0,0,-1)),(-12,(0,0,0,0,0,0)),(-1,(0,0,0,0,0,1)),(-4,(0,0,1,0,0,-1)),(-1,(0,0,1,0,0,0)),(2,(1,-1,-1,-1,0,0)),(-1,(1,-1,0,-1,0,-1)),(5,(1,-1,0,-1,0,0)),(3,(1,-1,1,-1,0,-1)),(-2,(1,0,-1,-1,0,0)),(1,(1,0,0,-1,0,-1)),(-5,(1,0,0,-1,0,0)),(-3,(1,0,1,-1,0,-1))]
def SixDet37S3_0_2_5_6_7_8_9_10Val : UPoly := [(2,typedRow290),(3,typedRow291),(4,typedRow292),(5,typedRow293),(6,typedRow294),(7,typedRow295),(8,typedRow296)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet37S3_0_2_5_6_7_8_9_10 : detFuel 8 SixDet37M [0, 2, 5, 6, 7, 8, 9, 10] 3 = SixDet37S3_0_2_5_6_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, -1, 0, 0, 0, 0)) (detFuel 7 SixDet37M [2, 5, 6, 7, 8, 9, 10] 4)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 7 SixDet37M [0, 5, 6, 7, 8, 9, 10] 4))) (addUP (mulEntry (Entry.off (1, 0, 0, 0, 0, 0)) (detFuel 7 SixDet37M [0, 2, 5, 6, 8, 9, 10] 4)) (addUP (mulEntry (Entry.off (0, 0, 0, 1, 0, 0)) (detFuel 7 SixDet37M [0, 2, 5, 6, 7, 8, 10] 4)) ([])))) = SixDet37S3_0_2_5_6_7_8_9_10Val
  rw [SixDet37S4_2_5_6_7_8_9_10, SixDet37S4_0_5_6_7_8_9_10, SixDet37S4_0_2_5_6_8_9_10, SixDet37S4_0_2_5_6_7_8_10]
  all_goals decide +kernel

def typedRow297 : LPoly := [(-1,(0,-1,0,-1,0,0))]
def typedRow298 : LPoly := [(1,(-1,-1,0,0,0,0)),(1,(-1,0,0,0,0,0)),(-15,(0,-1,0,-1,0,0)),(1,(0,0,0,-1,0,0))]
def typedRow299 : LPoly := [(10,(-1,-1,0,0,0,0)),(10,(-1,0,0,0,0,0)),(-85,(0,-1,0,-1,0,0)),(11,(0,0,0,-1,0,0)),(-1,(0,0,0,0,0,0))]
def typedRow300 : LPoly := [(1,(-1,-1,-1,0,0,1)),(-1,(-1,-1,0,-1,0,0)),(36,(-1,-1,0,0,0,0)),(1,(-1,-1,1,0,0,0)),(1,(-1,0,-1,0,0,1)),(37,(-1,0,0,0,0,0)),(1,(-1,0,1,0,0,0)),(-1,(0,-1,-1,-1,0,0)),(-228,(0,-1,0,-1,0,0)),(1,(0,-1,0,0,0,0)),(-1,(0,-1,1,-1,0,0)),(42,(0,0,0,-1,0,0)),(-8,(0,0,0,0,0,0)),(1,(0,0,1,0,0,0)),(-1,(1,-1,0,-1,0,0)),(1,(1,0,0,-1,0,0))]
def typedRow301 : LPoly := [(6,(-1,-1,-1,0,0,1)),(-6,(-1,-1,0,-1,0,0)),(56,(-1,-1,0,0,0,0)),(-1,(-1,-1,0,0,0,1)),(5,(-1,-1,1,0,0,0)),(6,(-1,0,-1,0,0,1)),(62,(-1,0,0,0,0,0)),(-1,(-1,0,0,0,0,1)),(5,(-1,0,1,0,0,0)),(-6,(0,-1,-1,-1,0,0)),(-296,(0,-1,0,-1,0,0)),(5,(0,-1,0,0,0,0)),(-6,(0,-1,1,-1,0,0)),(-1,(0,-1,1,0,0,0)),(1,(0,0,-1,-1,0,0)),(-1,(0,0,-1,0,0,1)),(67,(0,0,0,-1,0,0)),(-21,(0,0,0,0,0,0)),(-1,(0,0,0,0,0,1)),(1,(0,0,1,-1,0,0))]
def typedRow302 : LPoly := [(6,(0,0,1,0,0,0)),(-6,(1,-1,0,-1,0,0)),(6,(1,0,0,-1,0,0))]
def typedRow303 : LPoly := (typedRow301++typedRow302)
def typedRow304 : LPoly := [(-1,(-1,-1,-1,-1,0,0)),(10,(-1,-1,-1,0,0,1)),(-9,(-1,-1,0,-1,0,0)),(35,(-1,-1,0,0,0,0)),(-3,(-1,-1,0,0,0,1)),(7,(-1,-1,1,0,0,0)),(11,(-1,0,-1,0,0,1)),(45,(-1,0,0,0,0,0)),(-3,(-1,0,0,0,0,1)),(8,(-1,0,1,0,0,0)),(-10,(0,-1,-1,-1,0,0)),(1,(0,-1,-1,0,0,1)),(-169,(0,-1,0,-1,0,0)),(6,(0,-1,0,0,0,0)),(1,(0,-1,0,0,0,1)),(-10,(0,-1,1,-1,0,0)),(-2,(0,-1,1,0,0,0)),(3,(0,0,-1,-1,0,0)),(-4,(0,0,-1,0,0,1)),(43,(0,0,0,-1,0,0))]
def typedRow305 : LPoly := [(-19,(0,0,0,0,0,0)),(-5,(0,0,0,0,0,1)),(3,(0,0,1,-1,0,0)),(10,(0,0,1,0,0,0)),(-9,(1,-1,0,-1,0,0)),(-1,(1,-1,1,-1,0,0)),(9,(1,0,0,-1,0,0)),(1,(1,0,1,-1,0,0))]
def typedRow306 : LPoly := (typedRow304++typedRow305)
def typedRow307 : LPoly := [(-2,(-1,-1,-1,-1,0,0)),(4,(-1,-1,-1,0,0,1)),(-3,(-1,-1,0,-1,0,0)),(6,(-1,-1,0,0,0,0)),(-1,(-1,-1,0,0,0,1)),(2,(-1,-1,1,0,0,0)),(6,(-1,0,-1,0,0,1)),(10,(-1,0,0,0,0,0)),(-2,(-1,0,0,0,0,1)),(4,(-1,0,1,0,0,0)),(-4,(0,-1,-1,-1,0,0)),(1,(0,-1,-1,0,0,1)),(-31,(0,-1,0,-1,0,0)),(1,(0,-1,0,0,0,0)),(1,(0,-1,0,0,0,1)),(-4,(0,-1,1,-1,0,0)),(2,(0,0,-1,-1,0,0)),(-3,(0,0,-1,0,0,1)),(8,(0,0,0,-1,0,0)),(-3,(0,0,0,0,0,0))]
def typedRow308 : LPoly := [(-5,(0,0,0,0,0,1)),(2,(0,0,1,-1,0,0)),(4,(0,0,1,0,0,0)),(-3,(1,-1,0,-1,0,0)),(-2,(1,-1,1,-1,0,0)),(3,(1,0,0,-1,0,0)),(2,(1,0,1,-1,0,0))]
def typedRow309 : LPoly := (typedRow307++typedRow308)
def SixDet37S3_0_3_4_5_6_7_8_10Val : UPoly := [(2,typedRow297),(3,typedRow298),(4,typedRow299),(5,typedRow300),(6,typedRow303),(7,typedRow306),(8,typedRow309)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet37S3_0_3_4_5_6_7_8_10 : detFuel 8 SixDet37M [0, 3, 4, 5, 6, 7, 8, 10] 3 = SixDet37S3_0_3_4_5_6_7_8_10Val := by
  change addUP (mulEntry (Entry.off (0, -1, 0, 0, 0, 0)) (detFuel 7 SixDet37M [3, 4, 5, 6, 7, 8, 10] 4)) (addUP (negUP (mulEntry (Entry.diag 3) (detFuel 7 SixDet37M [0, 4, 5, 6, 7, 8, 10] 4))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 7 SixDet37M [0, 3, 5, 6, 7, 8, 10] 4)) (addUP (negUP (mulEntry (Entry.off (1, 0, 0, 0, 0, 0)) (detFuel 7 SixDet37M [0, 3, 4, 5, 6, 8, 10] 4))) ([])))) = SixDet37S3_0_3_4_5_6_7_8_10Val
  rw [SixDet37S4_3_4_5_6_7_8_10, SixDet37S4_0_4_5_6_7_8_10, SixDet37S4_0_3_5_6_7_8_10, SixDet37S4_0_3_4_5_6_8_10]
  all_goals decide +kernel

def typedRow310 : LPoly := [(-1,(0,0,0,0,0,0))]
def typedRow311 : LPoly := [(1,(0,-1,0,0,0,0)),(-18,(0,0,0,0,0,0))]
def typedRow312 : LPoly := [(14,(0,-1,0,0,0,0)),(-127,(0,0,0,0,0,0))]
def typedRow313 : LPoly := [(1,(-1,-1,0,0,0,0)),(-1,(-1,0,0,1,0,0)),(72,(0,-1,0,0,0,0)),(-1,(0,0,-1,0,0,0)),(-1,(0,0,-1,0,0,1)),(-449,(0,0,0,0,0,0)),(-1,(0,0,1,0,0,-1)),(-1,(0,0,1,0,0,0)),(1,(1,-1,0,-1,0,0)),(-1,(1,0,0,-1,0,0))]
def typedRow314 : LPoly := [(9,(-1,-1,0,0,0,0)),(-8,(-1,0,0,1,0,0)),(1,(0,-1,-1,0,0,0)),(1,(0,-1,-1,0,0,1)),(-1,(0,-1,0,-1,0,0)),(169,(0,-1,0,0,0,0)),(1,(0,-1,1,0,0,-1)),(1,(0,-1,1,0,0,0)),(-8,(0,0,-1,0,0,0)),(-9,(0,0,-1,0,0,1)),(-842,(0,0,0,0,0,0)),(-9,(0,0,1,0,0,-1)),(-8,(0,0,1,0,0,0)),(8,(1,-1,0,-1,0,0)),(-8,(1,0,0,-1,0,0))]
def typedRow315 : LPoly := [(1,(-1,-1,-1,0,0,0)),(25,(-1,-1,0,0,0,0)),(-1,(-1,0,-1,1,0,1)),(-21,(-1,0,0,1,0,0)),(-1,(-1,0,1,1,0,0)),(1,(0,-1,-1,-1,0,0)),(5,(0,-1,-1,0,0,0)),(5,(0,-1,-1,0,0,1)),(-5,(0,-1,0,-1,0,0)),(183,(0,-1,0,0,0,0)),(5,(0,-1,1,0,0,-1)),(5,(0,-1,1,0,0,0)),(-21,(0,0,-1,0,0,0)),(-26,(0,0,-1,0,0,1)),(-1,(0,0,0,0,0,-1)),(-815,(0,0,0,0,0,0)),(-1,(0,0,0,0,0,1)),(-26,(0,0,1,0,0,-1)),(-21,(0,0,1,0,0,0)),(1,(1,-1,-1,-1,0,0))]
def typedRow316 : LPoly := [(21,(1,-1,0,-1,0,0)),(1,(1,-1,1,-1,0,-1)),(-1,(1,0,-1,-1,0,0)),(-21,(1,0,0,-1,0,0)),(-1,(1,0,1,-1,0,-1))]
def typedRow317 : LPoly := (typedRow315++typedRow316)
def typedRow318 : LPoly := [(4,(-1,-1,-1,0,0,0)),(1,(-1,-1,-1,0,0,1)),(23,(-1,-1,0,0,0,0)),(1,(-1,-1,1,0,0,-1)),(-4,(-1,0,-1,1,0,1)),(-20,(-1,0,0,1,0,0)),(1,(-1,0,0,1,0,1)),(-3,(-1,0,1,1,0,0)),(3,(0,-1,-1,-1,0,0)),(7,(0,-1,-1,0,0,0)),(5,(0,-1,-1,0,0,1)),(-1,(0,-1,0,-1,0,-1)),(-6,(0,-1,0,-1,0,0)),(1,(0,-1,0,0,0,-1)),(83,(0,-1,0,0,0,0)),(1,(0,-1,0,0,0,1)),(-1,(0,-1,1,-1,0,-1)),(5,(0,-1,1,0,0,-1)),(7,(0,-1,1,0,0,0)),(-21,(0,0,-1,0,0,0))]
def typedRow319 : LPoly := [(-27,(0,0,-1,0,0,1)),(-4,(0,0,0,0,0,-1)),(-364,(0,0,0,0,0,0)),(-4,(0,0,0,0,0,1)),(-27,(0,0,1,0,0,-1)),(-21,(0,0,1,0,0,0)),(3,(1,-1,-1,-1,0,0)),(-1,(1,-1,0,-1,0,-1)),(20,(1,-1,0,-1,0,0)),(4,(1,-1,1,-1,0,-1)),(-3,(1,0,-1,-1,0,0)),(1,(1,0,0,-1,0,-1)),(-20,(1,0,0,-1,0,0)),(-4,(1,0,1,-1,0,-1))]
def typedRow320 : LPoly := (typedRow318++typedRow319)
def typedRow321 : LPoly := [(3,(-1,-1,-1,0,0,0)),(1,(-1,-1,-1,0,0,1)),(1,(-1,-1,0,0,0,-1)),(5,(-1,-1,0,0,0,0)),(1,(-1,-1,1,0,0,-1)),(-3,(-1,0,-1,1,0,1)),(-5,(-1,0,0,1,0,0)),(1,(-1,0,0,1,0,1)),(-2,(-1,0,1,1,0,0)),(2,(0,-1,-1,-1,0,0)),(3,(0,-1,-1,0,0,0)),(1,(0,-1,-1,0,0,1)),(-2,(0,-1,0,-1,0,-1)),(-1,(0,-1,0,-1,0,0)),(1,(0,-1,0,0,0,-1)),(11,(0,-1,0,0,0,0)),(1,(0,-1,0,0,0,1)),(-1,(0,-1,1,-1,0,-1)),(1,(0,-1,1,0,0,-1)),(3,(0,-1,1,0,0,0))]
def typedRow322 : LPoly := [(-7,(0,0,-1,0,0,0)),(-9,(0,0,-1,0,0,1)),(-3,(0,0,0,0,0,-1)),(-54,(0,0,0,0,0,0)),(-3,(0,0,0,0,0,1)),(-9,(0,0,1,0,0,-1)),(-7,(0,0,1,0,0,0)),(2,(1,-1,-1,-1,0,0)),(-1,(1,-1,0,-1,0,-1)),(5,(1,-1,0,-1,0,0)),(3,(1,-1,1,-1,0,-1)),(-2,(1,0,-1,-1,0,0)),(1,(1,0,0,-1,0,-1)),(-5,(1,0,0,-1,0,0)),(-3,(1,0,1,-1,0,-1))]
def typedRow323 : LPoly := (typedRow321++typedRow322)
def SixDet37S3_0_3_5_6_7_8_9_10Val : UPoly := [(1,typedRow310),(2,typedRow311),(3,typedRow312),(4,typedRow313),(5,typedRow314),(6,typedRow317),(7,typedRow320),(8,typedRow323)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet37S3_0_3_5_6_7_8_9_10 : detFuel 8 SixDet37M [0, 3, 5, 6, 7, 8, 9, 10] 3 = SixDet37S3_0_3_5_6_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, -1, 0, 0, 0, 0)) (detFuel 7 SixDet37M [3, 5, 6, 7, 8, 9, 10] 4)) (addUP (negUP (mulEntry (Entry.diag 3) (detFuel 7 SixDet37M [0, 5, 6, 7, 8, 9, 10] 4))) (addUP (mulEntry (Entry.off (1, 0, 0, 0, 0, 0)) (detFuel 7 SixDet37M [0, 3, 5, 6, 8, 9, 10] 4)) (addUP (mulEntry (Entry.off (0, 0, 0, 1, 0, 0)) (detFuel 7 SixDet37M [0, 3, 5, 6, 7, 8, 10] 4)) ([])))) = SixDet37S3_0_3_5_6_7_8_9_10Val
  rw [SixDet37S4_3_5_6_7_8_9_10, SixDet37S4_0_5_6_7_8_9_10, SixDet37S4_0_3_5_6_8_9_10, SixDet37S4_0_3_5_6_7_8_10]
  all_goals decide +kernel

def typedRow324 : LPoly := [(1,(0,-1,0,0,0,0))]
def typedRow325 : LPoly := [(18,(0,-1,0,0,0,0)),(-1,(0,0,0,0,0,0))]
def typedRow326 : LPoly := [(127,(0,-1,0,0,0,0)),(-14,(0,0,0,0,0,0))]
def typedRow327 : LPoly := [(1,(-1,-1,0,0,0,0)),(-1,(-1,0,0,1,0,0)),(1,(0,-1,-1,0,0,0)),(1,(0,-1,-1,0,0,1)),(448,(0,-1,0,0,0,0)),(1,(0,-1,1,0,0,-1)),(1,(0,-1,1,0,0,0)),(-72,(0,0,0,0,0,0)),(1,(1,-1,0,0,0,0)),(-1,(1,0,0,0,0,0))]
def typedRow328 : LPoly := [(9,(-1,-1,0,0,0,0)),(-8,(-1,0,0,1,0,0)),(8,(0,-1,-1,0,0,0)),(9,(0,-1,-1,0,0,1)),(833,(0,-1,0,0,0,0)),(9,(0,-1,1,0,0,-1)),(8,(0,-1,1,0,0,0)),(-1,(0,0,-1,0,0,0)),(-1,(0,0,-1,0,0,1)),(-169,(0,0,0,0,0,0)),(1,(0,0,0,1,0,0)),(-1,(0,0,1,0,0,-1)),(-1,(0,0,1,0,0,0)),(9,(1,-1,0,0,0,0)),(-9,(1,0,0,0,0,0))]
def typedRow329 : LPoly := [(1,(-1,-1,-1,0,0,0)),(25,(-1,-1,0,0,0,0)),(-1,(-1,0,-1,1,0,1)),(-21,(-1,0,0,1,0,0)),(-1,(-1,0,1,1,0,0)),(21,(0,-1,-1,0,0,0)),(25,(0,-1,-1,0,0,1)),(1,(0,-1,0,0,0,-1)),(789,(0,-1,0,0,0,0)),(1,(0,-1,0,0,0,1)),(25,(0,-1,1,0,0,-1)),(21,(0,-1,1,0,0,0)),(-5,(0,0,-1,0,0,0)),(-5,(0,0,-1,0,0,1)),(-183,(0,0,0,0,0,0)),(5,(0,0,0,1,0,0)),(-5,(0,0,1,0,0,-1)),(-5,(0,0,1,0,0,0)),(-1,(0,0,1,1,0,0)),(25,(1,-1,0,0,0,0))]
def typedRow330 : LPoly := [(1,(1,-1,1,0,0,0)),(-25,(1,0,0,0,0,0)),(-1,(1,0,1,0,0,0))]
def typedRow331 : LPoly := (typedRow329++typedRow330)
def typedRow332 : LPoly := [(4,(-1,-1,-1,0,0,0)),(1,(-1,-1,-1,0,0,1)),(23,(-1,-1,0,0,0,0)),(1,(-1,-1,1,0,0,-1)),(-4,(-1,0,-1,1,0,1)),(-20,(-1,0,0,1,0,0)),(1,(-1,0,0,1,0,1)),(-3,(-1,0,1,1,0,0)),(20,(0,-1,-1,0,0,0)),(23,(0,-1,-1,0,0,1)),(4,(0,-1,0,0,0,-1)),(339,(0,-1,0,0,0,0)),(4,(0,-1,0,0,0,1)),(23,(0,-1,1,0,0,-1)),(20,(0,-1,1,0,0,0)),(-7,(0,0,-1,0,0,0)),(-5,(0,0,-1,0,0,1)),(1,(0,0,-1,1,0,1)),(-1,(0,0,0,0,0,-1)),(-83,(0,0,0,0,0,0))]
def typedRow333 : LPoly := [(-1,(0,0,0,0,0,1)),(6,(0,0,0,1,0,0)),(1,(0,0,0,1,0,1)),(-5,(0,0,1,0,0,-1)),(-7,(0,0,1,0,0,0)),(-3,(0,0,1,1,0,0)),(1,(1,-1,-1,0,0,1)),(23,(1,-1,0,0,0,0)),(1,(1,-1,1,0,0,-1)),(4,(1,-1,1,0,0,0)),(-1,(1,0,-1,0,0,1)),(-23,(1,0,0,0,0,0)),(-1,(1,0,1,0,0,-1)),(-4,(1,0,1,0,0,0))]
def typedRow334 : LPoly := (typedRow332++typedRow333)
def typedRow335 : LPoly := [(3,(-1,-1,-1,0,0,0)),(1,(-1,-1,-1,0,0,1)),(1,(-1,-1,0,0,0,-1)),(5,(-1,-1,0,0,0,0)),(1,(-1,-1,1,0,0,-1)),(-3,(-1,0,-1,1,0,1)),(-5,(-1,0,0,1,0,0)),(1,(-1,0,0,1,0,1)),(-2,(-1,0,1,1,0,0)),(6,(0,-1,-1,0,0,0)),(6,(0,-1,-1,0,0,1)),(2,(0,-1,0,0,0,-1)),(48,(0,-1,0,0,0,0)),(2,(0,-1,0,0,0,1)),(6,(0,-1,1,0,0,-1)),(6,(0,-1,1,0,0,0)),(-3,(0,0,-1,0,0,0)),(-1,(0,0,-1,0,0,1)),(1,(0,0,-1,1,0,1)),(-1,(0,0,0,0,0,-1))]
def typedRow336 : LPoly := [(-11,(0,0,0,0,0,0)),(-1,(0,0,0,0,0,1)),(1,(0,0,0,1,0,0)),(2,(0,0,0,1,0,1)),(-1,(0,0,1,0,0,-1)),(-3,(0,0,1,0,0,0)),(-2,(0,0,1,1,0,0)),(1,(1,-1,-1,0,0,1)),(5,(1,-1,0,0,0,0)),(1,(1,-1,0,0,0,1)),(1,(1,-1,1,0,0,-1)),(3,(1,-1,1,0,0,0)),(-1,(1,0,-1,0,0,1)),(-5,(1,0,0,0,0,0)),(-1,(1,0,0,0,0,1)),(-1,(1,0,1,0,0,-1)),(-3,(1,0,1,0,0,0))]
def typedRow337 : LPoly := (typedRow335++typedRow336)
def SixDet37S3_0_4_5_6_7_8_9_10Val : UPoly := [(1,typedRow324),(2,typedRow325),(3,typedRow326),(4,typedRow327),(5,typedRow328),(6,typedRow331),(7,typedRow334),(8,typedRow337)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet37S3_0_4_5_6_7_8_9_10 : detFuel 8 SixDet37M [0, 4, 5, 6, 7, 8, 9, 10] 3 = SixDet37S3_0_4_5_6_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, -1, 0, 0, 0, 0)) (detFuel 7 SixDet37M [4, 5, 6, 7, 8, 9, 10] 4)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 7 SixDet37M [0, 5, 6, 7, 8, 9, 10] 4))) (addUP (mulEntry (Entry.off (1, 0, 0, 0, 0, 0)) (detFuel 7 SixDet37M [0, 4, 5, 6, 8, 9, 10] 4)) (addUP (mulEntry (Entry.off (0, 0, 0, 1, 0, 0)) (detFuel 7 SixDet37M [0, 4, 5, 6, 7, 8, 10] 4)) ([])))) = SixDet37S3_0_4_5_6_7_8_9_10Val
  rw [SixDet37S4_4_5_6_7_8_9_10, SixDet37S4_0_5_6_7_8_9_10, SixDet37S4_0_4_5_6_8_9_10, SixDet37S4_0_4_5_6_7_8_10]
  all_goals decide +kernel

def SixDet37S3_1_2_3_5_6_7_8_10Val : UPoly := [(3,[(-1,(0,-1,0,-1,0,0))]),(4,[(-11,(0,-1,0,-1,0,0))]),(5,[(-1,(-1,-1,0,-1,0,0)),(-42,(0,-1,0,-1,0,0))]),(6,[(-6,(-1,-1,0,-1,0,0)),(-1,(0,-1,-1,-1,0,0)),(-67,(0,-1,0,-1,0,0)),(-1,(0,-1,1,-1,0,0))]),(7,[(-1,(-1,-1,-1,-1,0,0)),(-9,(-1,-1,0,-1,0,0)),(-3,(0,-1,-1,-1,0,0)),(-43,(0,-1,0,-1,0,0)),(-3,(0,-1,1,-1,0,0))]),(8,[(-2,(-1,-1,-1,-1,0,0)),(-3,(-1,-1,0,-1,0,0)),(-2,(0,-1,-1,-1,0,0)),(-8,(0,-1,0,-1,0,0)),(-2,(0,-1,1,-1,0,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet37S3_1_2_3_5_6_7_8_10 : detFuel 8 SixDet37M [1, 2, 3, 5, 6, 7, 8, 10] 3 = SixDet37S3_1_2_3_5_6_7_8_10Val := by
  change addUP (mulEntry (Entry.off (0, -1, 0, 0, 0, 0)) (detFuel 7 SixDet37M [2, 3, 5, 6, 7, 8, 10] 4)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 7 SixDet37M [1, 3, 5, 6, 7, 8, 10] 4))) (addUP (mulEntry (Entry.diag 3) (detFuel 7 SixDet37M [1, 2, 5, 6, 7, 8, 10] 4)) (addUP (negUP (mulEntry (Entry.off (1, 0, 0, 0, 0, 0)) (detFuel 7 SixDet37M [1, 2, 3, 5, 6, 8, 10] 4))) ([])))) = SixDet37S3_1_2_3_5_6_7_8_10Val
  rw [SixDet37S4_2_3_5_6_7_8_10, SixDet37S4_1_3_5_6_7_8_10, SixDet37S4_1_2_5_6_7_8_10, SixDet37S4_1_2_3_5_6_8_10]
  all_goals decide +kernel

def SixDet37S3_1_2_4_5_6_7_8_10Val : UPoly := [(2,[(-1,(0,-1,0,-1,0,0))]),(3,[(-15,(0,-1,0,-1,0,0))]),(4,[(-85,(0,-1,0,-1,0,0))]),(5,[(-1,(-1,-1,0,-1,0,0)),(-1,(0,-1,-1,-1,0,0)),(-228,(0,-1,0,-1,0,0)),(-1,(0,-1,1,-1,0,0)),(-1,(1,-1,0,-1,0,0))]),(6,[(-6,(-1,-1,0,-1,0,0)),(-6,(0,-1,-1,-1,0,0)),(-296,(0,-1,0,-1,0,0)),(-6,(0,-1,1,-1,0,0)),(-6,(1,-1,0,-1,0,0))]),(7,[(-1,(-1,-1,-1,-1,0,0)),(-9,(-1,-1,0,-1,0,0)),(-10,(0,-1,-1,-1,0,0)),(-169,(0,-1,0,-1,0,0)),(-10,(0,-1,1,-1,0,0)),(-9,(1,-1,0,-1,0,0)),(-1,(1,-1,1,-1,0,0))]),(8,[(-2,(-1,-1,-1,-1,0,0)),(-3,(-1,-1,0,-1,0,0)),(-4,(0,-1,-1,-1,0,0)),(-31,(0,-1,0,-1,0,0)),(-4,(0,-1,1,-1,0,0)),(-3,(1,-1,0,-1,0,0)),(-2,(1,-1,1,-1,0,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet37S3_1_2_4_5_6_7_8_10 : detFuel 8 SixDet37M [1, 2, 4, 5, 6, 7, 8, 10] 3 = SixDet37S3_1_2_4_5_6_7_8_10Val := by
  change addUP (mulEntry (Entry.off (0, -1, 0, 0, 0, 0)) (detFuel 7 SixDet37M [2, 4, 5, 6, 7, 8, 10] 4)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 7 SixDet37M [1, 4, 5, 6, 7, 8, 10] 4))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 7 SixDet37M [1, 2, 5, 6, 7, 8, 10] 4)) (addUP (negUP (mulEntry (Entry.off (1, 0, 0, 0, 0, 0)) (detFuel 7 SixDet37M [1, 2, 4, 5, 6, 8, 10] 4))) ([])))) = SixDet37S3_1_2_4_5_6_7_8_10Val
  rw [SixDet37S4_2_4_5_6_7_8_10, SixDet37S4_1_4_5_6_7_8_10, SixDet37S4_1_2_5_6_7_8_10, SixDet37S4_1_2_4_5_6_8_10]
  all_goals decide +kernel

def SixDet37S3_1_2_5_6_7_8_9_10Val : UPoly := [(4,[(1,(1,-1,0,-1,0,0))]),(5,[(-1,(0,-1,0,-1,0,0)),(8,(1,-1,0,-1,0,0))]),(6,[(1,(0,-1,-1,-1,0,0)),(-5,(0,-1,0,-1,0,0)),(1,(1,-1,-1,-1,0,0)),(21,(1,-1,0,-1,0,0)),(1,(1,-1,1,-1,0,-1))]),(7,[(3,(0,-1,-1,-1,0,0)),(-1,(0,-1,0,-1,0,-1)),(-6,(0,-1,0,-1,0,0)),(-1,(0,-1,1,-1,0,-1)),(3,(1,-1,-1,-1,0,0)),(-1,(1,-1,0,-1,0,-1)),(20,(1,-1,0,-1,0,0)),(4,(1,-1,1,-1,0,-1))]),(8,[(2,(0,-1,-1,-1,0,0)),(-2,(0,-1,0,-1,0,-1)),(-1,(0,-1,0,-1,0,0)),(-1,(0,-1,1,-1,0,-1)),(2,(1,-1,-1,-1,0,0)),(-1,(1,-1,0,-1,0,-1)),(5,(1,-1,0,-1,0,0)),(3,(1,-1,1,-1,0,-1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet37S3_1_2_5_6_7_8_9_10 : detFuel 8 SixDet37M [1, 2, 5, 6, 7, 8, 9, 10] 3 = SixDet37S3_1_2_5_6_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, -1, 0, 0, 0, 0)) (detFuel 7 SixDet37M [2, 5, 6, 7, 8, 9, 10] 4)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 7 SixDet37M [1, 5, 6, 7, 8, 9, 10] 4))) (addUP (mulEntry (Entry.off (1, 0, 0, 0, 0, 0)) (detFuel 7 SixDet37M [1, 2, 5, 6, 8, 9, 10] 4)) (addUP (mulEntry (Entry.off (0, 0, 0, 1, 0, 0)) (detFuel 7 SixDet37M [1, 2, 5, 6, 7, 8, 10] 4)) ([])))) = SixDet37S3_1_2_5_6_7_8_9_10Val
  rw [SixDet37S4_2_5_6_7_8_9_10, SixDet37S4_1_5_6_7_8_9_10, SixDet37S4_1_2_5_6_8_9_10, SixDet37S4_1_2_5_6_7_8_10]
  all_goals decide +kernel

def typedRow338 : LPoly := [(-1,(0,-1,0,-1,0,0))]
def typedRow339 : LPoly := [(1,(-1,-1,0,0,0,0)),(-15,(0,-1,0,-1,0,0))]
def typedRow340 : LPoly := [(10,(-1,-1,0,0,0,0)),(-85,(0,-1,0,-1,0,0))]
def typedRow341 : LPoly := [(1,(-1,-1,-1,0,0,1)),(-1,(-1,-1,0,-1,0,0)),(36,(-1,-1,0,0,0,0)),(1,(-1,-1,1,0,0,0)),(-1,(0,-1,-1,-1,0,0)),(-228,(0,-1,0,-1,0,0)),(1,(0,-1,0,0,0,0)),(-1,(0,-1,1,-1,0,0)),(-1,(1,-1,0,-1,0,0))]
def typedRow342 : LPoly := [(6,(-1,-1,-1,0,0,1)),(-6,(-1,-1,0,-1,0,0)),(56,(-1,-1,0,0,0,0)),(-1,(-1,-1,0,0,0,1)),(5,(-1,-1,1,0,0,0)),(-6,(0,-1,-1,-1,0,0)),(-296,(0,-1,0,-1,0,0)),(5,(0,-1,0,0,0,0)),(-6,(0,-1,1,-1,0,0)),(-1,(0,-1,1,0,0,0)),(-6,(1,-1,0,-1,0,0))]
def typedRow343 : LPoly := [(-1,(-1,-1,-1,-1,0,0)),(10,(-1,-1,-1,0,0,1)),(-9,(-1,-1,0,-1,0,0)),(35,(-1,-1,0,0,0,0)),(-3,(-1,-1,0,0,0,1)),(7,(-1,-1,1,0,0,0)),(-10,(0,-1,-1,-1,0,0)),(1,(0,-1,-1,0,0,1)),(-169,(0,-1,0,-1,0,0)),(6,(0,-1,0,0,0,0)),(1,(0,-1,0,0,0,1)),(-10,(0,-1,1,-1,0,0)),(-2,(0,-1,1,0,0,0)),(-9,(1,-1,0,-1,0,0)),(-1,(1,-1,1,-1,0,0))]
def typedRow344 : LPoly := [(-2,(-1,-1,-1,-1,0,0)),(4,(-1,-1,-1,0,0,1)),(-3,(-1,-1,0,-1,0,0)),(6,(-1,-1,0,0,0,0)),(-1,(-1,-1,0,0,0,1)),(2,(-1,-1,1,0,0,0)),(-4,(0,-1,-1,-1,0,0)),(1,(0,-1,-1,0,0,1)),(-31,(0,-1,0,-1,0,0)),(1,(0,-1,0,0,0,0)),(1,(0,-1,0,0,0,1)),(-4,(0,-1,1,-1,0,0)),(-3,(1,-1,0,-1,0,0)),(-2,(1,-1,1,-1,0,0))]
def SixDet37S3_1_3_4_5_6_7_8_10Val : UPoly := [(2,typedRow338),(3,typedRow339),(4,typedRow340),(5,typedRow341),(6,typedRow342),(7,typedRow343),(8,typedRow344)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet37S3_1_3_4_5_6_7_8_10 : detFuel 8 SixDet37M [1, 3, 4, 5, 6, 7, 8, 10] 3 = SixDet37S3_1_3_4_5_6_7_8_10Val := by
  change addUP (mulEntry (Entry.off (0, -1, 0, 0, 0, 0)) (detFuel 7 SixDet37M [3, 4, 5, 6, 7, 8, 10] 4)) (addUP (negUP (mulEntry (Entry.diag 3) (detFuel 7 SixDet37M [1, 4, 5, 6, 7, 8, 10] 4))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 7 SixDet37M [1, 3, 5, 6, 7, 8, 10] 4)) (addUP (negUP (mulEntry (Entry.off (1, 0, 0, 0, 0, 0)) (detFuel 7 SixDet37M [1, 3, 4, 5, 6, 8, 10] 4))) ([])))) = SixDet37S3_1_3_4_5_6_7_8_10Val
  rw [SixDet37S4_3_4_5_6_7_8_10, SixDet37S4_1_4_5_6_7_8_10, SixDet37S4_1_3_5_6_7_8_10, SixDet37S4_1_3_4_5_6_8_10]
  all_goals decide +kernel

def typedRow345 : LPoly := [(1,(0,-1,0,0,0,0))]
def typedRow346 : LPoly := [(14,(0,-1,0,0,0,0))]
def typedRow347 : LPoly := [(1,(-1,-1,0,0,0,0)),(72,(0,-1,0,0,0,0)),(1,(1,-1,0,-1,0,0))]
def typedRow348 : LPoly := [(9,(-1,-1,0,0,0,0)),(1,(0,-1,-1,0,0,0)),(1,(0,-1,-1,0,0,1)),(-1,(0,-1,0,-1,0,0)),(169,(0,-1,0,0,0,0)),(1,(0,-1,1,0,0,-1)),(1,(0,-1,1,0,0,0)),(8,(1,-1,0,-1,0,0))]
def typedRow349 : LPoly := [(1,(-1,-1,-1,0,0,0)),(25,(-1,-1,0,0,0,0)),(1,(0,-1,-1,-1,0,0)),(5,(0,-1,-1,0,0,0)),(5,(0,-1,-1,0,0,1)),(-5,(0,-1,0,-1,0,0)),(183,(0,-1,0,0,0,0)),(5,(0,-1,1,0,0,-1)),(5,(0,-1,1,0,0,0)),(1,(1,-1,-1,-1,0,0)),(21,(1,-1,0,-1,0,0)),(1,(1,-1,1,-1,0,-1))]
def typedRow350 : LPoly := [(4,(-1,-1,-1,0,0,0)),(1,(-1,-1,-1,0,0,1)),(23,(-1,-1,0,0,0,0)),(1,(-1,-1,1,0,0,-1)),(3,(0,-1,-1,-1,0,0)),(7,(0,-1,-1,0,0,0)),(5,(0,-1,-1,0,0,1)),(-1,(0,-1,0,-1,0,-1)),(-6,(0,-1,0,-1,0,0)),(1,(0,-1,0,0,0,-1)),(83,(0,-1,0,0,0,0)),(1,(0,-1,0,0,0,1)),(-1,(0,-1,1,-1,0,-1)),(5,(0,-1,1,0,0,-1)),(7,(0,-1,1,0,0,0)),(3,(1,-1,-1,-1,0,0)),(-1,(1,-1,0,-1,0,-1)),(20,(1,-1,0,-1,0,0)),(4,(1,-1,1,-1,0,-1))]
def typedRow351 : LPoly := [(3,(-1,-1,-1,0,0,0)),(1,(-1,-1,-1,0,0,1)),(1,(-1,-1,0,0,0,-1)),(5,(-1,-1,0,0,0,0)),(1,(-1,-1,1,0,0,-1)),(2,(0,-1,-1,-1,0,0)),(3,(0,-1,-1,0,0,0)),(1,(0,-1,-1,0,0,1)),(-2,(0,-1,0,-1,0,-1)),(-1,(0,-1,0,-1,0,0)),(1,(0,-1,0,0,0,-1)),(11,(0,-1,0,0,0,0)),(1,(0,-1,0,0,0,1)),(-1,(0,-1,1,-1,0,-1)),(1,(0,-1,1,0,0,-1)),(3,(0,-1,1,0,0,0)),(2,(1,-1,-1,-1,0,0)),(-1,(1,-1,0,-1,0,-1)),(5,(1,-1,0,-1,0,0)),(3,(1,-1,1,-1,0,-1))]
def SixDet37S3_1_3_5_6_7_8_9_10Val : UPoly := [(2,typedRow345),(3,typedRow346),(4,typedRow347),(5,typedRow348),(6,typedRow349),(7,typedRow350),(8,typedRow351)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet37S3_1_3_5_6_7_8_9_10 : detFuel 8 SixDet37M [1, 3, 5, 6, 7, 8, 9, 10] 3 = SixDet37S3_1_3_5_6_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, -1, 0, 0, 0, 0)) (detFuel 7 SixDet37M [3, 5, 6, 7, 8, 9, 10] 4)) (addUP (negUP (mulEntry (Entry.diag 3) (detFuel 7 SixDet37M [1, 5, 6, 7, 8, 9, 10] 4))) (addUP (mulEntry (Entry.off (1, 0, 0, 0, 0, 0)) (detFuel 7 SixDet37M [1, 3, 5, 6, 8, 9, 10] 4)) (addUP (mulEntry (Entry.off (0, 0, 0, 1, 0, 0)) (detFuel 7 SixDet37M [1, 3, 5, 6, 7, 8, 10] 4)) ([])))) = SixDet37S3_1_3_5_6_7_8_9_10Val
  rw [SixDet37S4_3_5_6_7_8_9_10, SixDet37S4_1_5_6_7_8_9_10, SixDet37S4_1_3_5_6_8_9_10, SixDet37S4_1_3_5_6_7_8_10]
  all_goals decide +kernel

def typedRow352 : LPoly := [(1,(0,-1,0,0,0,0))]
def typedRow353 : LPoly := [(18,(0,-1,0,0,0,0))]
def typedRow354 : LPoly := [(127,(0,-1,0,0,0,0))]
def typedRow355 : LPoly := [(1,(-1,-1,0,0,0,0)),(1,(0,-1,-1,0,0,0)),(1,(0,-1,-1,0,0,1)),(448,(0,-1,0,0,0,0)),(1,(0,-1,1,0,0,-1)),(1,(0,-1,1,0,0,0)),(1,(1,-1,0,0,0,0))]
def typedRow356 : LPoly := [(9,(-1,-1,0,0,0,0)),(8,(0,-1,-1,0,0,0)),(9,(0,-1,-1,0,0,1)),(833,(0,-1,0,0,0,0)),(9,(0,-1,1,0,0,-1)),(8,(0,-1,1,0,0,0)),(9,(1,-1,0,0,0,0))]
def typedRow357 : LPoly := [(1,(-1,-1,-1,0,0,0)),(25,(-1,-1,0,0,0,0)),(21,(0,-1,-1,0,0,0)),(25,(0,-1,-1,0,0,1)),(1,(0,-1,0,0,0,-1)),(789,(0,-1,0,0,0,0)),(1,(0,-1,0,0,0,1)),(25,(0,-1,1,0,0,-1)),(21,(0,-1,1,0,0,0)),(25,(1,-1,0,0,0,0)),(1,(1,-1,1,0,0,0))]
def typedRow358 : LPoly := [(4,(-1,-1,-1,0,0,0)),(1,(-1,-1,-1,0,0,1)),(23,(-1,-1,0,0,0,0)),(1,(-1,-1,1,0,0,-1)),(20,(0,-1,-1,0,0,0)),(23,(0,-1,-1,0,0,1)),(4,(0,-1,0,0,0,-1)),(339,(0,-1,0,0,0,0)),(4,(0,-1,0,0,0,1)),(23,(0,-1,1,0,0,-1)),(20,(0,-1,1,0,0,0)),(1,(1,-1,-1,0,0,1)),(23,(1,-1,0,0,0,0)),(1,(1,-1,1,0,0,-1)),(4,(1,-1,1,0,0,0))]
def typedRow359 : LPoly := [(3,(-1,-1,-1,0,0,0)),(1,(-1,-1,-1,0,0,1)),(1,(-1,-1,0,0,0,-1)),(5,(-1,-1,0,0,0,0)),(1,(-1,-1,1,0,0,-1)),(6,(0,-1,-1,0,0,0)),(6,(0,-1,-1,0,0,1)),(2,(0,-1,0,0,0,-1)),(48,(0,-1,0,0,0,0)),(2,(0,-1,0,0,0,1)),(6,(0,-1,1,0,0,-1)),(6,(0,-1,1,0,0,0)),(1,(1,-1,-1,0,0,1)),(5,(1,-1,0,0,0,0)),(1,(1,-1,0,0,0,1)),(1,(1,-1,1,0,0,-1)),(3,(1,-1,1,0,0,0))]
def SixDet37S3_1_4_5_6_7_8_9_10Val : UPoly := [(1,typedRow352),(2,typedRow353),(3,typedRow354),(4,typedRow355),(5,typedRow356),(6,typedRow357),(7,typedRow358),(8,typedRow359)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet37S3_1_4_5_6_7_8_9_10 : detFuel 8 SixDet37M [1, 4, 5, 6, 7, 8, 9, 10] 3 = SixDet37S3_1_4_5_6_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, -1, 0, 0, 0, 0)) (detFuel 7 SixDet37M [4, 5, 6, 7, 8, 9, 10] 4)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 7 SixDet37M [1, 5, 6, 7, 8, 9, 10] 4))) (addUP (mulEntry (Entry.off (1, 0, 0, 0, 0, 0)) (detFuel 7 SixDet37M [1, 4, 5, 6, 8, 9, 10] 4)) (addUP (mulEntry (Entry.off (0, 0, 0, 1, 0, 0)) (detFuel 7 SixDet37M [1, 4, 5, 6, 7, 8, 10] 4)) ([])))) = SixDet37S3_1_4_5_6_7_8_9_10Val
  rw [SixDet37S4_4_5_6_7_8_9_10, SixDet37S4_1_5_6_7_8_9_10, SixDet37S4_1_4_5_6_8_9_10, SixDet37S4_1_4_5_6_7_8_10]
  all_goals decide +kernel

def typedRow360 : LPoly := [(1,(0,0,0,-1,0,0))]
def typedRow361 : LPoly := [(17,(0,0,0,-1,0,0))]
def typedRow362 : LPoly := [(1,(-1,0,0,0,0,0)),(113,(0,0,0,-1,0,0))]
def typedRow363 : LPoly := [(1,(-1,0,0,-1,0,0)),(10,(-1,0,0,0,0,0)),(1,(0,0,-1,-1,0,0)),(376,(0,0,0,-1,0,0)),(1,(0,0,1,-1,0,0)),(1,(1,0,0,-1,0,0))]
def typedRow364 : LPoly := [(1,(-1,0,-1,0,0,1)),(7,(-1,0,0,-1,0,0)),(36,(-1,0,0,0,0,0)),(1,(-1,0,1,0,0,0)),(8,(0,0,-1,-1,0,0)),(666,(0,0,0,-1,0,0)),(1,(0,0,0,0,0,0)),(8,(0,0,1,-1,0,0)),(7,(1,0,0,-1,0,0))]
def typedRow365 : LPoly := [(1,(-1,0,-1,-1,0,0)),(6,(-1,0,-1,0,0,1)),(15,(-1,0,0,-1,0,0)),(56,(-1,0,0,0,0,0)),(-1,(-1,0,0,0,0,1)),(5,(-1,0,1,0,0,0)),(21,(0,0,-1,-1,0,0)),(616,(0,0,0,-1,0,0)),(5,(0,0,0,0,0,0)),(21,(0,0,1,-1,0,0)),(-1,(0,0,1,0,0,0)),(15,(1,0,0,-1,0,0)),(1,(1,0,1,-1,0,0))]
def typedRow366 : LPoly := [(3,(-1,0,-1,-1,0,0)),(10,(-1,0,-1,0,0,1)),(12,(-1,0,0,-1,0,0)),(35,(-1,0,0,0,0,0)),(-3,(-1,0,0,0,0,1)),(7,(-1,0,1,0,0,0)),(21,(0,0,-1,-1,0,0)),(1,(0,0,-1,0,0,1)),(267,(0,0,0,-1,0,0)),(6,(0,0,0,0,0,0)),(1,(0,0,0,0,0,1)),(21,(0,0,1,-1,0,0)),(-2,(0,0,1,0,0,0)),(12,(1,0,0,-1,0,0)),(3,(1,0,1,-1,0,0))]
def typedRow367 : LPoly := [(2,(-1,0,-1,-1,0,0)),(4,(-1,0,-1,0,0,1)),(3,(-1,0,0,-1,0,0)),(6,(-1,0,0,0,0,0)),(-1,(-1,0,0,0,0,1)),(2,(-1,0,1,0,0,0)),(6,(0,0,-1,-1,0,0)),(1,(0,0,-1,0,0,1)),(40,(0,0,0,-1,0,0)),(1,(0,0,0,0,0,0)),(1,(0,0,0,0,0,1)),(6,(0,0,1,-1,0,0)),(3,(1,0,0,-1,0,0)),(2,(1,0,1,-1,0,0))]
def SixDet37S3_2_3_4_5_6_7_8_10Val : UPoly := [(1,typedRow360),(2,typedRow361),(3,typedRow362),(4,typedRow363),(5,typedRow364),(6,typedRow365),(7,typedRow366),(8,typedRow367)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet37S3_2_3_4_5_6_7_8_10 : detFuel 8 SixDet37M [2, 3, 4, 5, 6, 7, 8, 10] 3 = SixDet37S3_2_3_4_5_6_7_8_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 7 SixDet37M [3, 4, 5, 6, 7, 8, 10] 4)) (addUP (negUP (mulEntry (Entry.diag 3) (detFuel 7 SixDet37M [2, 4, 5, 6, 7, 8, 10] 4))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 7 SixDet37M [2, 3, 5, 6, 7, 8, 10] 4)) (addUP (negUP (mulEntry (Entry.off (1, 0, 0, 0, 0, 0)) (detFuel 7 SixDet37M [2, 3, 4, 5, 6, 8, 10] 4))) ([])))) = SixDet37S3_2_3_4_5_6_7_8_10Val
  rw [SixDet37S4_3_4_5_6_7_8_10, SixDet37S4_2_4_5_6_7_8_10, SixDet37S4_2_3_5_6_7_8_10, SixDet37S4_2_3_4_5_6_8_10]
  all_goals decide +kernel

def typedRow368 : LPoly := [(1,(0,0,0,0,0,0))]
def typedRow369 : LPoly := [(13,(0,0,0,0,0,0)),(-1,(1,0,0,-1,0,0))]
def typedRow370 : LPoly := [(1,(-1,0,0,0,0,0)),(1,(0,0,0,-1,0,0)),(61,(0,0,0,0,0,0)),(-9,(1,0,0,-1,0,0))]
def typedRow371 : LPoly := [(8,(-1,0,0,0,0,0)),(-1,(0,0,-1,-1,0,0)),(1,(0,0,-1,0,0,0)),(1,(0,0,-1,0,0,1)),(7,(0,0,0,-1,0,0)),(127,(0,0,0,0,0,0)),(1,(0,0,1,0,0,-1)),(1,(0,0,1,0,0,0)),(-1,(1,0,-1,-1,0,0)),(-29,(1,0,0,-1,0,0)),(-1,(1,0,1,-1,0,-1))]
def typedRow372 : LPoly := [(1,(-1,0,-1,0,0,0)),(19,(-1,0,0,0,0,0)),(-5,(0,0,-1,-1,0,0)),(4,(0,0,-1,0,0,0)),(5,(0,0,-1,0,0,1)),(1,(0,0,0,-1,0,-1)),(16,(0,0,0,-1,0,0)),(116,(0,0,0,0,0,0)),(1,(0,0,1,-1,0,-1)),(5,(0,0,1,0,0,-1)),(4,(0,0,1,0,0,0)),(-4,(1,0,-1,-1,0,0)),(1,(1,0,0,-1,0,-1)),(-41,(1,0,0,-1,0,0)),(-5,(1,0,1,-1,0,-1))]
def typedRow373 : LPoly := [(3,(-1,0,-1,0,0,0)),(1,(-1,0,-1,0,0,1)),(14,(-1,0,0,0,0,0)),(1,(-1,0,1,0,0,-1)),(-7,(0,0,-1,-1,0,0)),(4,(0,0,-1,0,0,0)),(5,(0,0,-1,0,0,1)),(4,(0,0,0,-1,0,-1)),(13,(0,0,0,-1,0,0)),(1,(0,0,0,0,0,-1)),(40,(0,0,0,0,0,0)),(1,(0,0,0,0,0,1)),(3,(0,0,1,-1,0,-1)),(5,(0,0,1,0,0,-1)),(4,(0,0,1,0,0,0)),(-5,(1,0,-1,-1,0,0)),(2,(1,0,0,-1,0,-1)),(-25,(1,0,0,-1,0,0)),(-7,(1,0,1,-1,0,-1))]
def typedRow374 : LPoly := [(1,(-1,0,-1,0,0,0)),(1,(-1,0,-1,0,0,1)),(1,(-1,0,0,0,0,-1)),(2,(-1,0,0,0,0,0)),(1,(-1,0,1,0,0,-1)),(-2,(0,0,-1,-1,0,0)),(1,(0,0,-1,0,0,0)),(1,(0,0,-1,0,0,1)),(3,(0,0,0,-1,0,-1)),(2,(0,0,0,-1,0,0)),(1,(0,0,0,0,0,-1)),(3,(0,0,0,0,0,0)),(1,(0,0,0,0,0,1)),(2,(0,0,1,-1,0,-1)),(1,(0,0,1,0,0,-1)),(1,(0,0,1,0,0,0)),(-2,(1,0,-1,-1,0,0)),(1,(1,0,0,-1,0,-1)),(-5,(1,0,0,-1,0,0)),(-3,(1,0,1,-1,0,-1))]
def SixDet37S3_2_3_5_6_7_8_9_10Val : UPoly := [(2,typedRow368),(3,typedRow369),(4,typedRow370),(5,typedRow371),(6,typedRow372),(7,typedRow373),(8,typedRow374)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet37S3_2_3_5_6_7_8_9_10 : detFuel 8 SixDet37M [2, 3, 5, 6, 7, 8, 9, 10] 3 = SixDet37S3_2_3_5_6_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 7 SixDet37M [3, 5, 6, 7, 8, 9, 10] 4)) (addUP (negUP (mulEntry (Entry.diag 3) (detFuel 7 SixDet37M [2, 5, 6, 7, 8, 9, 10] 4))) (addUP (mulEntry (Entry.off (1, 0, 0, 0, 0, 0)) (detFuel 7 SixDet37M [2, 3, 5, 6, 8, 9, 10] 4)) (addUP (mulEntry (Entry.off (0, 0, 0, 1, 0, 0)) (detFuel 7 SixDet37M [2, 3, 5, 6, 7, 8, 10] 4)) ([])))) = SixDet37S3_2_3_5_6_7_8_9_10Val
  rw [SixDet37S4_3_5_6_7_8_9_10, SixDet37S4_2_5_6_7_8_9_10, SixDet37S4_2_3_5_6_8_9_10, SixDet37S4_2_3_5_6_7_8_10]
  all_goals decide +kernel

def typedRow375 : LPoly := [(1,(0,0,0,0,0,0))]
def typedRow376 : LPoly := [(17,(0,0,0,0,0,0))]
def typedRow377 : LPoly := [(112,(0,0,0,0,0,0)),(1,(1,0,0,-1,0,0))]
def typedRow378 : LPoly := [(1,(-1,0,0,0,0,0)),(1,(0,0,-1,0,0,0)),(1,(0,0,-1,0,0,1)),(363,(0,0,0,0,0,0)),(1,(0,0,1,0,0,-1)),(1,(0,0,1,0,0,0)),(10,(1,0,0,-1,0,0)),(1,(1,0,0,0,0,0))]
def typedRow379 : LPoly := [(8,(-1,0,0,0,0,0)),(7,(0,0,-1,0,0,0)),(9,(0,0,-1,0,0,1)),(1,(0,0,0,-1,0,0)),(605,(0,0,0,0,0,0)),(9,(0,0,1,0,0,-1)),(7,(0,0,1,0,0,0)),(1,(1,0,-1,-1,0,0)),(36,(1,0,0,-1,0,0)),(8,(1,0,0,0,0,0)),(1,(1,0,1,-1,0,-1))]
def typedRow380 : LPoly := [(1,(-1,0,-1,0,0,0)),(19,(-1,0,0,0,0,0)),(-1,(0,0,-1,-1,0,0)),(15,(0,0,-1,0,0,0)),(25,(0,0,-1,0,0,1)),(5,(0,0,0,-1,0,0)),(1,(0,0,0,0,0,-1)),(493,(0,0,0,0,0,0)),(1,(0,0,0,0,0,1)),(25,(0,0,1,0,0,-1)),(15,(0,0,1,0,0,0)),(5,(1,0,-1,-1,0,0)),(-1,(1,0,0,-1,0,-1)),(56,(1,0,0,-1,0,0)),(19,(1,0,0,0,0,0)),(6,(1,0,1,-1,0,-1)),(1,(1,0,1,0,0,0))]
def typedRow381 : LPoly := [(3,(-1,0,-1,0,0,0)),(1,(-1,0,-1,0,0,1)),(14,(-1,0,0,0,0,0)),(1,(-1,0,1,0,0,-1)),(-2,(0,0,-1,-1,0,0)),(10,(0,0,-1,0,0,0)),(23,(0,0,-1,0,0,1)),(1,(0,0,0,-1,0,-1)),(6,(0,0,0,-1,0,0)),(4,(0,0,0,0,0,-1)),(170,(0,0,0,0,0,0)),(4,(0,0,0,0,0,1)),(1,(0,0,1,-1,0,-1)),(23,(0,0,1,0,0,-1)),(10,(0,0,1,0,0,0)),(7,(1,0,-1,-1,0,0)),(1,(1,0,-1,0,0,1)),(-3,(1,0,0,-1,0,-1)),(35,(1,0,0,-1,0,0)),(14,(1,0,0,0,0,0))]
def typedRow382 : LPoly := [(10,(1,0,1,-1,0,-1)),(1,(1,0,1,0,0,-1)),(3,(1,0,1,0,0,0))]
def typedRow383 : LPoly := (typedRow381++typedRow382)
def typedRow384 : LPoly := [(1,(-1,0,-1,0,0,0)),(1,(-1,0,-1,0,0,1)),(1,(-1,0,0,0,0,-1)),(2,(-1,0,0,0,0,0)),(1,(-1,0,1,0,0,-1)),(2,(0,0,-1,0,0,0)),(6,(0,0,-1,0,0,1)),(1,(0,0,0,-1,0,-1)),(1,(0,0,0,-1,0,0)),(2,(0,0,0,0,0,-1)),(17,(0,0,0,0,0,0)),(2,(0,0,0,0,0,1)),(1,(0,0,1,-1,0,-1)),(6,(0,0,1,0,0,-1)),(2,(0,0,1,0,0,0)),(2,(1,0,-1,-1,0,0)),(1,(1,0,-1,0,0,1)),(-1,(1,0,0,-1,0,-1)),(6,(1,0,0,-1,0,0)),(2,(1,0,0,0,0,0))]
def typedRow385 : LPoly := [(1,(1,0,0,0,0,1)),(4,(1,0,1,-1,0,-1)),(1,(1,0,1,0,0,-1)),(1,(1,0,1,0,0,0))]
def typedRow386 : LPoly := (typedRow384++typedRow385)
def SixDet37S3_2_4_5_6_7_8_9_10Val : UPoly := [(1,typedRow375),(2,typedRow376),(3,typedRow377),(4,typedRow378),(5,typedRow379),(6,typedRow380),(7,typedRow383),(8,typedRow386)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet37S3_2_4_5_6_7_8_9_10 : detFuel 8 SixDet37M [2, 4, 5, 6, 7, 8, 9, 10] 3 = SixDet37S3_2_4_5_6_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 7 SixDet37M [4, 5, 6, 7, 8, 9, 10] 4)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 7 SixDet37M [2, 5, 6, 7, 8, 9, 10] 4))) (addUP (mulEntry (Entry.off (1, 0, 0, 0, 0, 0)) (detFuel 7 SixDet37M [2, 4, 5, 6, 8, 9, 10] 4)) (addUP (mulEntry (Entry.off (0, 0, 0, 1, 0, 0)) (detFuel 7 SixDet37M [2, 4, 5, 6, 7, 8, 10] 4)) ([])))) = SixDet37S3_2_4_5_6_7_8_9_10Val
  rw [SixDet37S4_4_5_6_7_8_9_10, SixDet37S4_2_5_6_7_8_9_10, SixDet37S4_2_4_5_6_8_9_10, SixDet37S4_2_4_5_6_7_8_10]
  all_goals decide +kernel

def typedRow387 : LPoly := [(1,(0,0,0,0,0,0))]
def typedRow388 : LPoly := [(21,(0,0,0,0,0,0))]
def typedRow389 : LPoly := [(178,(0,0,0,0,0,0))]
def typedRow390 : LPoly := [(1,(-1,0,0,0,0,0)),(1,(-1,0,0,1,0,0)),(1,(0,0,-1,0,0,0)),(1,(0,0,-1,0,0,1)),(786,(0,0,0,0,0,0)),(1,(0,0,1,0,0,-1)),(1,(0,0,1,0,0,0)),(1,(1,0,0,-1,0,0)),(1,(1,0,0,0,0,0))]
def typedRow391 : LPoly := [(11,(-1,0,0,0,0,0)),(10,(-1,0,0,1,0,0)),(11,(0,0,-1,0,0,0)),(12,(0,0,-1,0,0,1)),(1945,(0,0,0,0,0,0)),(12,(0,0,1,0,0,-1)),(11,(0,0,1,0,0,0)),(10,(1,0,0,-1,0,0)),(11,(1,0,0,0,0,0))]
def typedRow392 : LPoly := [(1,(-1,0,-1,0,0,0)),(1,(-1,0,-1,1,0,1)),(42,(-1,0,0,0,0,0)),(36,(-1,0,0,1,0,0)),(1,(-1,0,1,1,0,0)),(43,(0,0,-1,0,0,0)),(50,(0,0,-1,0,0,1)),(1,(0,0,0,-1,0,0)),(1,(0,0,0,0,0,-1)),(2698,(0,0,0,0,0,0)),(1,(0,0,0,0,0,1)),(1,(0,0,0,1,0,0)),(50,(0,0,1,0,0,-1)),(43,(0,0,1,0,0,0)),(1,(1,0,-1,-1,0,0)),(36,(1,0,0,-1,0,0)),(42,(1,0,0,0,0,0)),(1,(1,0,1,-1,0,-1)),(1,(1,0,1,0,0,0))]
def typedRow393 : LPoly := [(6,(-1,0,-1,0,0,0)),(1,(-1,0,-1,0,0,1)),(6,(-1,0,-1,1,0,1)),(67,(-1,0,0,0,0,0)),(56,(-1,0,0,1,0,0)),(-1,(-1,0,0,1,0,1)),(1,(-1,0,1,0,0,-1)),(5,(-1,0,1,1,0,0)),(-1,(0,0,-1,-1,0,0)),(72,(0,0,-1,0,0,0)),(87,(0,0,-1,0,0,1)),(5,(0,0,0,-1,0,0)),(7,(0,0,0,0,0,-1)),(1983,(0,0,0,0,0,0)),(7,(0,0,0,0,0,1)),(5,(0,0,0,1,0,0)),(87,(0,0,1,0,0,-1)),(72,(0,0,1,0,0,0)),(-1,(0,0,1,1,0,0)),(5,(1,0,-1,-1,0,0))]
def typedRow394 : LPoly := [(1,(1,0,-1,0,0,1)),(-1,(1,0,0,-1,0,-1)),(56,(1,0,0,-1,0,0)),(67,(1,0,0,0,0,0)),(6,(1,0,1,-1,0,-1)),(1,(1,0,1,0,0,-1)),(6,(1,0,1,0,0,0))]
def typedRow395 : LPoly := (typedRow393++typedRow394)
def typedRow396 : LPoly := [(10,(-1,0,-1,0,0,0)),(3,(-1,0,-1,0,0,1)),(10,(-1,0,-1,1,0,1)),(1,(-1,0,0,0,0,-1)),(42,(-1,0,0,0,0,0)),(35,(-1,0,0,1,0,0)),(-3,(-1,0,0,1,0,1)),(3,(-1,0,1,0,0,-1)),(7,(-1,0,1,1,0,0)),(-2,(0,0,-1,-1,0,0)),(49,(0,0,-1,0,0,0)),(60,(0,0,-1,0,0,1)),(1,(0,0,-1,1,0,1)),(1,(0,0,0,-1,0,-1)),(6,(0,0,0,-1,0,0)),(13,(0,0,0,0,0,-1)),(676,(0,0,0,0,0,0)),(13,(0,0,0,0,0,1)),(6,(0,0,0,1,0,0)),(1,(0,0,0,1,0,1))]
def typedRow397 : LPoly := [(1,(0,0,1,-1,0,-1)),(60,(0,0,1,0,0,-1)),(49,(0,0,1,0,0,0)),(-2,(0,0,1,1,0,0)),(7,(1,0,-1,-1,0,0)),(3,(1,0,-1,0,0,1)),(-3,(1,0,0,-1,0,-1)),(35,(1,0,0,-1,0,0)),(42,(1,0,0,0,0,0)),(1,(1,0,0,0,0,1)),(10,(1,0,1,-1,0,-1)),(3,(1,0,1,0,0,-1)),(10,(1,0,1,0,0,0))]
def typedRow398 : LPoly := (typedRow396++typedRow397)
def typedRow399 : LPoly := [(4,(-1,0,-1,0,0,0)),(2,(-1,0,-1,0,0,1)),(4,(-1,0,-1,1,0,1)),(2,(-1,0,0,0,0,-1)),(7,(-1,0,0,0,0,0)),(6,(-1,0,0,1,0,0)),(-1,(-1,0,0,1,0,1)),(2,(-1,0,1,0,0,-1)),(2,(-1,0,1,1,0,0)),(11,(0,0,-1,0,0,0)),(13,(0,0,-1,0,0,1)),(1,(0,0,-1,1,0,1)),(1,(0,0,0,-1,0,-1)),(1,(0,0,0,-1,0,0)),(5,(0,0,0,0,0,-1)),(77,(0,0,0,0,0,0)),(5,(0,0,0,0,0,1)),(1,(0,0,0,1,0,0)),(1,(0,0,0,1,0,1)),(1,(0,0,1,-1,0,-1))]
def typedRow400 : LPoly := [(13,(0,0,1,0,0,-1)),(11,(0,0,1,0,0,0)),(2,(1,0,-1,-1,0,0)),(2,(1,0,-1,0,0,1)),(-1,(1,0,0,-1,0,-1)),(6,(1,0,0,-1,0,0)),(7,(1,0,0,0,0,0)),(2,(1,0,0,0,0,1)),(4,(1,0,1,-1,0,-1)),(2,(1,0,1,0,0,-1)),(4,(1,0,1,0,0,0))]
def typedRow401 : LPoly := (typedRow399++typedRow400)
def SixDet37S3_3_4_5_6_7_8_9_10Val : UPoly := [(0,typedRow387),(1,typedRow388),(2,typedRow389),(3,typedRow390),(4,typedRow391),(5,typedRow392),(6,typedRow395),(7,typedRow398),(8,typedRow401)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet37S3_3_4_5_6_7_8_9_10 : detFuel 8 SixDet37M [3, 4, 5, 6, 7, 8, 9, 10] 3 = SixDet37S3_3_4_5_6_7_8_9_10Val := by
  change addUP (mulEntry (Entry.diag 3) (detFuel 7 SixDet37M [4, 5, 6, 7, 8, 9, 10] 4)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 7 SixDet37M [3, 5, 6, 7, 8, 9, 10] 4))) (addUP (mulEntry (Entry.off (1, 0, 0, 0, 0, 0)) (detFuel 7 SixDet37M [3, 4, 5, 6, 8, 9, 10] 4)) (addUP (mulEntry (Entry.off (0, 0, 0, 1, 0, 0)) (detFuel 7 SixDet37M [3, 4, 5, 6, 7, 8, 10] 4)) ([])))) = SixDet37S3_3_4_5_6_7_8_9_10Val
  rw [SixDet37S4_4_5_6_7_8_9_10, SixDet37S4_3_5_6_7_8_9_10, SixDet37S4_3_4_5_6_8_9_10, SixDet37S4_3_4_5_6_7_8_10]
  all_goals decide +kernel

def typedRow402 : LPoly := [(-1,(0,-1,0,0,0,0))]
def typedRow403 : LPoly := [(-17,(0,-1,0,0,0,0)),(1,(0,0,0,0,-1,0))]
def typedRow404 : LPoly := [(-113,(0,-1,0,0,0,0)),(14,(0,0,0,0,-1,0))]
def typedRow405 : LPoly := [(-1,(0,-1,-1,0,0,0)),(-1,(0,-1,-1,0,0,1)),(-377,(0,-1,0,0,0,0)),(-1,(0,-1,1,0,0,-1)),(-1,(0,-1,1,0,0,0)),(72,(0,0,0,0,-1,0)),(-1,(1,-1,0,-1,-1,0)),(1,(1,0,0,-1,-1,0))]
def typedRow406 : LPoly := [(-7,(0,-1,-1,0,0,0)),(-8,(0,-1,-1,0,0,1)),(1,(0,-1,0,-1,-1,0)),(-673,(0,-1,0,0,0,0)),(-8,(0,-1,1,0,0,-1)),(-7,(0,-1,1,0,0,0)),(1,(0,0,-1,0,-1,0)),(1,(0,0,-1,0,-1,1)),(170,(0,0,0,0,-1,0)),(1,(0,0,1,0,-1,-1)),(1,(0,0,1,0,-1,0)),(-8,(1,-1,0,-1,-1,0)),(8,(1,0,0,-1,-1,0))]
def typedRow407 : LPoly := [(-1,(0,-1,-1,-1,-1,0)),(-16,(0,-1,-1,0,0,0)),(-21,(0,-1,-1,0,0,1)),(5,(0,-1,0,-1,-1,0)),(-1,(0,-1,0,0,0,-1)),(-632,(0,-1,0,0,0,0)),(-1,(0,-1,0,0,0,1)),(-21,(0,-1,1,0,0,-1)),(-16,(0,-1,1,0,0,0)),(4,(0,0,-1,0,-1,0)),(6,(0,0,-1,0,-1,1)),(188,(0,0,0,0,-1,0)),(6,(0,0,1,0,-1,-1)),(4,(0,0,1,0,-1,0)),(-1,(1,-1,-1,-1,-1,0)),(-21,(1,-1,0,-1,-1,0)),(-1,(1,-1,1,-1,-1,-1)),(1,(1,0,-1,-1,-1,0)),(21,(1,0,0,-1,-1,0)),(1,(1,0,1,-1,-1,-1))]
def typedRow408 : LPoly := [(-3,(0,-1,-1,-1,-1,0)),(-14,(0,-1,-1,0,0,0)),(-22,(0,-1,-1,0,0,1)),(1,(0,-1,0,-1,-1,-1)),(6,(0,-1,0,-1,-1,0)),(-3,(0,-1,0,0,0,-1)),(-281,(0,-1,0,0,0,0)),(-3,(0,-1,0,0,0,1)),(1,(0,-1,1,-1,-1,-1)),(-22,(0,-1,1,0,0,-1)),(-14,(0,-1,1,0,0,0)),(4,(0,0,-1,0,-1,0)),(9,(0,0,-1,0,-1,1)),(1,(0,0,0,0,-1,-1)),(88,(0,0,0,0,-1,0)),(1,(0,0,0,0,-1,1)),(9,(0,0,1,0,-1,-1)),(4,(0,0,1,0,-1,0)),(-3,(1,-1,-1,-1,-1,0)),(1,(1,-1,0,-1,-1,-1))]
def typedRow409 : LPoly := [(-20,(1,-1,0,-1,-1,0)),(-4,(1,-1,1,-1,-1,-1)),(3,(1,0,-1,-1,-1,0)),(-1,(1,0,0,-1,-1,-1)),(20,(1,0,0,-1,-1,0)),(4,(1,0,1,-1,-1,-1))]
def typedRow410 : LPoly := (typedRow408++typedRow409)
def typedRow411 : LPoly := [(-2,(0,-1,-1,-1,-1,0)),(-4,(0,-1,-1,0,0,0)),(-8,(0,-1,-1,0,0,1)),(2,(0,-1,0,-1,-1,-1)),(1,(0,-1,0,-1,-1,0)),(-2,(0,-1,0,0,0,-1)),(-43,(0,-1,0,0,0,0)),(-2,(0,-1,0,0,0,1)),(1,(0,-1,1,-1,-1,-1)),(-8,(0,-1,1,0,0,-1)),(-4,(0,-1,1,0,0,0)),(1,(0,0,-1,0,-1,0)),(4,(0,0,-1,0,-1,1)),(1,(0,0,0,0,-1,-1)),(12,(0,0,0,0,-1,0)),(1,(0,0,0,0,-1,1)),(4,(0,0,1,0,-1,-1)),(1,(0,0,1,0,-1,0)),(-2,(1,-1,-1,-1,-1,0)),(1,(1,-1,0,-1,-1,-1))]
def typedRow412 : LPoly := [(-5,(1,-1,0,-1,-1,0)),(-3,(1,-1,1,-1,-1,-1)),(2,(1,0,-1,-1,-1,0)),(-1,(1,0,0,-1,-1,-1)),(5,(1,0,0,-1,-1,0)),(3,(1,0,1,-1,-1,-1))]
def typedRow413 : LPoly := (typedRow411++typedRow412)
def SixDet37S2_0_1_2_5_6_7_8_9_10Val : UPoly := [(2,typedRow402),(3,typedRow403),(4,typedRow404),(5,typedRow405),(6,typedRow406),(7,typedRow407),(8,typedRow410),(9,typedRow413)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet37S2_0_1_2_5_6_7_8_9_10 : detFuel 9 SixDet37M [0, 1, 2, 5, 6, 7, 8, 9, 10] 2 = SixDet37S2_0_1_2_5_6_7_8_9_10Val := by
  change addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, -1, 0)) (detFuel 8 SixDet37M [0, 2, 5, 6, 7, 8, 9, 10] 3))) (addUP (mulEntry (Entry.diag 2) (detFuel 8 SixDet37M [0, 1, 5, 6, 7, 8, 9, 10] 3)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 1, 0, 0)) (detFuel 8 SixDet37M [0, 1, 2, 5, 6, 7, 8, 10] 3))) ([]))) = SixDet37S2_0_1_2_5_6_7_8_9_10Val
  rw [SixDet37S3_0_2_5_6_7_8_9_10, SixDet37S3_0_1_5_6_7_8_9_10, SixDet37S3_0_1_2_5_6_7_8_10]
  all_goals decide +kernel

def typedRow414 : LPoly := [(1,(0,0,0,0,-1,0))]
def typedRow415 : LPoly := [(-1,(0,-1,0,0,-1,0)),(-1,(0,-1,0,0,0,0)),(18,(0,0,0,0,-1,0))]
def typedRow416 : LPoly := [(-14,(0,-1,0,0,-1,0)),(-14,(0,-1,0,0,0,0)),(127,(0,0,0,0,-1,0))]
def typedRow417 : LPoly := [(-1,(-1,-1,0,0,-1,0)),(-1,(-1,-1,0,1,0,0)),(1,(-1,0,0,1,-1,0)),(-72,(0,-1,0,0,-1,0)),(-72,(0,-1,0,0,0,0)),(1,(0,0,-1,0,-1,0)),(1,(0,0,-1,0,-1,1)),(449,(0,0,0,0,-1,0)),(1,(0,0,1,0,-1,-1)),(1,(0,0,1,0,-1,0)),(-1,(1,-1,0,-1,-1,0)),(1,(1,0,0,-1,-1,0))]
def typedRow418 : LPoly := [(-9,(-1,-1,0,0,-1,0)),(-8,(-1,-1,0,1,0,0)),(8,(-1,0,0,1,-1,0)),(-1,(0,-1,-1,0,-1,0)),(-1,(0,-1,-1,0,-1,1)),(-1,(0,-1,-1,0,0,0)),(-1,(0,-1,-1,0,0,1)),(1,(0,-1,0,-1,-1,0)),(-169,(0,-1,0,0,-1,0)),(-170,(0,-1,0,0,0,0)),(-1,(0,-1,1,0,-1,-1)),(-1,(0,-1,1,0,-1,0)),(-1,(0,-1,1,0,0,-1)),(-1,(0,-1,1,0,0,0)),(8,(0,0,-1,0,-1,0)),(9,(0,0,-1,0,-1,1)),(842,(0,0,0,0,-1,0)),(9,(0,0,1,0,-1,-1)),(8,(0,0,1,0,-1,0)),(-8,(1,-1,0,-1,-1,0))]
def typedRow419 : LPoly := [(8,(1,0,0,-1,-1,0))]
def typedRow420 : LPoly := (typedRow418++typedRow419)
def typedRow421 : LPoly := [(-1,(-1,-1,-1,0,-1,0)),(-1,(-1,-1,-1,1,0,1)),(-25,(-1,-1,0,0,-1,0)),(-21,(-1,-1,0,1,0,0)),(-1,(-1,-1,1,1,0,0)),(1,(-1,0,-1,1,-1,1)),(21,(-1,0,0,1,-1,0)),(1,(-1,0,1,1,-1,0)),(-1,(0,-1,-1,-1,-1,0)),(-5,(0,-1,-1,0,-1,0)),(-5,(0,-1,-1,0,-1,1)),(-4,(0,-1,-1,0,0,0)),(-6,(0,-1,-1,0,0,1)),(5,(0,-1,0,-1,-1,0)),(-183,(0,-1,0,0,-1,0)),(-188,(0,-1,0,0,0,0)),(-5,(0,-1,1,0,-1,-1)),(-5,(0,-1,1,0,-1,0)),(-6,(0,-1,1,0,0,-1)),(-4,(0,-1,1,0,0,0))]
def typedRow422 : LPoly := [(21,(0,0,-1,0,-1,0)),(26,(0,0,-1,0,-1,1)),(1,(0,0,0,0,-1,-1)),(815,(0,0,0,0,-1,0)),(1,(0,0,0,0,-1,1)),(26,(0,0,1,0,-1,-1)),(21,(0,0,1,0,-1,0)),(-1,(1,-1,-1,-1,-1,0)),(-21,(1,-1,0,-1,-1,0)),(-1,(1,-1,1,-1,-1,-1)),(1,(1,0,-1,-1,-1,0)),(21,(1,0,0,-1,-1,0)),(1,(1,0,1,-1,-1,-1))]
def typedRow423 : LPoly := (typedRow421++typedRow422)
def typedRow424 : LPoly := [(-4,(-1,-1,-1,0,-1,0)),(-1,(-1,-1,-1,0,-1,1)),(-4,(-1,-1,-1,1,0,1)),(-23,(-1,-1,0,0,-1,0)),(-20,(-1,-1,0,1,0,0)),(1,(-1,-1,0,1,0,1)),(-1,(-1,-1,1,0,-1,-1)),(-3,(-1,-1,1,1,0,0)),(4,(-1,0,-1,1,-1,1)),(20,(-1,0,0,1,-1,0)),(-1,(-1,0,0,1,-1,1)),(3,(-1,0,1,1,-1,0)),(-3,(0,-1,-1,-1,-1,0)),(-7,(0,-1,-1,0,-1,0)),(-5,(0,-1,-1,0,-1,1)),(-4,(0,-1,-1,0,0,0)),(-9,(0,-1,-1,0,0,1)),(1,(0,-1,0,-1,-1,-1)),(6,(0,-1,0,-1,-1,0)),(-1,(0,-1,0,0,-1,-1))]
def typedRow425 : LPoly := [(-83,(0,-1,0,0,-1,0)),(-1,(0,-1,0,0,-1,1)),(-1,(0,-1,0,0,0,-1)),(-88,(0,-1,0,0,0,0)),(-1,(0,-1,0,0,0,1)),(1,(0,-1,1,-1,-1,-1)),(-5,(0,-1,1,0,-1,-1)),(-7,(0,-1,1,0,-1,0)),(-9,(0,-1,1,0,0,-1)),(-4,(0,-1,1,0,0,0)),(21,(0,0,-1,0,-1,0)),(27,(0,0,-1,0,-1,1)),(4,(0,0,0,0,-1,-1)),(364,(0,0,0,0,-1,0)),(4,(0,0,0,0,-1,1)),(27,(0,0,1,0,-1,-1)),(21,(0,0,1,0,-1,0)),(-3,(1,-1,-1,-1,-1,0)),(1,(1,-1,0,-1,-1,-1)),(-20,(1,-1,0,-1,-1,0))]
def typedRow426 : LPoly := [(-4,(1,-1,1,-1,-1,-1)),(3,(1,0,-1,-1,-1,0)),(-1,(1,0,0,-1,-1,-1)),(20,(1,0,0,-1,-1,0)),(4,(1,0,1,-1,-1,-1))]
def typedRow427 : LPoly := (typedRow424++(typedRow425++typedRow426))
def typedRow428 : LPoly := [(-3,(-1,-1,-1,0,-1,0)),(-1,(-1,-1,-1,0,-1,1)),(-3,(-1,-1,-1,1,0,1)),(-1,(-1,-1,0,0,-1,-1)),(-5,(-1,-1,0,0,-1,0)),(-5,(-1,-1,0,1,0,0)),(1,(-1,-1,0,1,0,1)),(-1,(-1,-1,1,0,-1,-1)),(-2,(-1,-1,1,1,0,0)),(3,(-1,0,-1,1,-1,1)),(5,(-1,0,0,1,-1,0)),(-1,(-1,0,0,1,-1,1)),(2,(-1,0,1,1,-1,0)),(-2,(0,-1,-1,-1,-1,0)),(-3,(0,-1,-1,0,-1,0)),(-1,(0,-1,-1,0,-1,1)),(-1,(0,-1,-1,0,0,0)),(-4,(0,-1,-1,0,0,1)),(2,(0,-1,0,-1,-1,-1)),(1,(0,-1,0,-1,-1,0))]
def typedRow429 : LPoly := [(-1,(0,-1,0,0,-1,-1)),(-11,(0,-1,0,0,-1,0)),(-1,(0,-1,0,0,-1,1)),(-1,(0,-1,0,0,0,-1)),(-12,(0,-1,0,0,0,0)),(-1,(0,-1,0,0,0,1)),(1,(0,-1,1,-1,-1,-1)),(-1,(0,-1,1,0,-1,-1)),(-3,(0,-1,1,0,-1,0)),(-4,(0,-1,1,0,0,-1)),(-1,(0,-1,1,0,0,0)),(7,(0,0,-1,0,-1,0)),(9,(0,0,-1,0,-1,1)),(3,(0,0,0,0,-1,-1)),(54,(0,0,0,0,-1,0)),(3,(0,0,0,0,-1,1)),(9,(0,0,1,0,-1,-1)),(7,(0,0,1,0,-1,0)),(-2,(1,-1,-1,-1,-1,0)),(1,(1,-1,0,-1,-1,-1))]
def typedRow430 : LPoly := [(-5,(1,-1,0,-1,-1,0)),(-3,(1,-1,1,-1,-1,-1)),(2,(1,0,-1,-1,-1,0)),(-1,(1,0,0,-1,-1,-1)),(5,(1,0,0,-1,-1,0)),(3,(1,0,1,-1,-1,-1))]
def typedRow431 : LPoly := (typedRow428++(typedRow429++typedRow430))
def SixDet37S2_0_1_3_5_6_7_8_9_10Val : UPoly := [(2,typedRow414),(3,typedRow415),(4,typedRow416),(5,typedRow417),(6,typedRow420),(7,typedRow423),(8,typedRow427),(9,typedRow431)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet37S2_0_1_3_5_6_7_8_9_10 : detFuel 9 SixDet37M [0, 1, 3, 5, 6, 7, 8, 9, 10] 2 = SixDet37S2_0_1_3_5_6_7_8_9_10Val := by
  change addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, -1, 0)) (detFuel 8 SixDet37M [0, 3, 5, 6, 7, 8, 9, 10] 3))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 8 SixDet37M [0, 1, 5, 6, 7, 8, 9, 10] 3)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 1, 0, 0)) (detFuel 8 SixDet37M [0, 1, 3, 5, 6, 7, 8, 10] 3))) ([]))) = SixDet37S2_0_1_3_5_6_7_8_9_10Val
  rw [SixDet37S3_0_3_5_6_7_8_9_10, SixDet37S3_0_1_5_6_7_8_9_10, SixDet37S3_0_1_3_5_6_7_8_10]
  all_goals decide +kernel

def typedRow432 : LPoly := [(-1,(0,-1,0,0,-1,0))]
def typedRow433 : LPoly := [(-18,(0,-1,0,0,-1,0)),(1,(0,0,0,0,-1,0))]
def typedRow434 : LPoly := [(-127,(0,-1,0,0,-1,0)),(14,(0,0,0,0,-1,0))]
def typedRow435 : LPoly := [(-1,(-1,-1,0,0,-1,0)),(-1,(-1,-1,0,1,0,0)),(1,(-1,0,0,1,-1,0)),(-1,(0,-1,-1,0,-1,0)),(-1,(0,-1,-1,0,-1,1)),(-448,(0,-1,0,0,-1,0)),(-1,(0,-1,1,0,-1,-1)),(-1,(0,-1,1,0,-1,0)),(72,(0,0,0,0,-1,0)),(-1,(1,-1,0,0,-1,0)),(1,(1,0,0,0,-1,0))]
def typedRow436 : LPoly := [(-9,(-1,-1,0,0,-1,0)),(-8,(-1,-1,0,1,0,0)),(8,(-1,0,0,1,-1,0)),(-8,(0,-1,-1,0,-1,0)),(-9,(0,-1,-1,0,-1,1)),(-833,(0,-1,0,0,-1,0)),(1,(0,-1,0,1,0,0)),(-9,(0,-1,1,0,-1,-1)),(-8,(0,-1,1,0,-1,0)),(1,(0,0,-1,0,-1,0)),(1,(0,0,-1,0,-1,1)),(169,(0,0,0,0,-1,0)),(-1,(0,0,0,1,-1,0)),(1,(0,0,1,0,-1,-1)),(1,(0,0,1,0,-1,0)),(-9,(1,-1,0,0,-1,0)),(9,(1,0,0,0,-1,0))]
def typedRow437 : LPoly := [(-1,(-1,-1,-1,0,-1,0)),(-1,(-1,-1,-1,1,0,1)),(-25,(-1,-1,0,0,-1,0)),(-21,(-1,-1,0,1,0,0)),(-1,(-1,-1,1,1,0,0)),(1,(-1,0,-1,1,-1,1)),(21,(-1,0,0,1,-1,0)),(1,(-1,0,1,1,-1,0)),(-21,(0,-1,-1,0,-1,0)),(-25,(0,-1,-1,0,-1,1)),(-1,(0,-1,0,0,-1,-1)),(-789,(0,-1,0,0,-1,0)),(-1,(0,-1,0,0,-1,1)),(5,(0,-1,0,1,0,0)),(-25,(0,-1,1,0,-1,-1)),(-21,(0,-1,1,0,-1,0)),(-1,(0,-1,1,1,0,0)),(5,(0,0,-1,0,-1,0)),(5,(0,0,-1,0,-1,1)),(183,(0,0,0,0,-1,0))]
def typedRow438 : LPoly := [(-5,(0,0,0,1,-1,0)),(5,(0,0,1,0,-1,-1)),(5,(0,0,1,0,-1,0)),(1,(0,0,1,1,-1,0)),(-25,(1,-1,0,0,-1,0)),(-1,(1,-1,1,0,-1,0)),(25,(1,0,0,0,-1,0)),(1,(1,0,1,0,-1,0))]
def typedRow439 : LPoly := (typedRow437++typedRow438)
def typedRow440 : LPoly := [(-4,(-1,-1,-1,0,-1,0)),(-1,(-1,-1,-1,0,-1,1)),(-4,(-1,-1,-1,1,0,1)),(-23,(-1,-1,0,0,-1,0)),(-20,(-1,-1,0,1,0,0)),(1,(-1,-1,0,1,0,1)),(-1,(-1,-1,1,0,-1,-1)),(-3,(-1,-1,1,1,0,0)),(4,(-1,0,-1,1,-1,1)),(20,(-1,0,0,1,-1,0)),(-1,(-1,0,0,1,-1,1)),(3,(-1,0,1,1,-1,0)),(-20,(0,-1,-1,0,-1,0)),(-23,(0,-1,-1,0,-1,1)),(1,(0,-1,-1,1,0,1)),(-4,(0,-1,0,0,-1,-1)),(-339,(0,-1,0,0,-1,0)),(-4,(0,-1,0,0,-1,1)),(6,(0,-1,0,1,0,0)),(1,(0,-1,0,1,0,1))]
def typedRow441 : LPoly := [(-23,(0,-1,1,0,-1,-1)),(-20,(0,-1,1,0,-1,0)),(-3,(0,-1,1,1,0,0)),(7,(0,0,-1,0,-1,0)),(5,(0,0,-1,0,-1,1)),(-1,(0,0,-1,1,-1,1)),(1,(0,0,0,0,-1,-1)),(83,(0,0,0,0,-1,0)),(1,(0,0,0,0,-1,1)),(-6,(0,0,0,1,-1,0)),(-1,(0,0,0,1,-1,1)),(5,(0,0,1,0,-1,-1)),(7,(0,0,1,0,-1,0)),(3,(0,0,1,1,-1,0)),(-1,(1,-1,-1,0,-1,1)),(-23,(1,-1,0,0,-1,0)),(-1,(1,-1,1,0,-1,-1)),(-4,(1,-1,1,0,-1,0)),(1,(1,0,-1,0,-1,1)),(23,(1,0,0,0,-1,0))]
def typedRow442 : LPoly := [(1,(1,0,1,0,-1,-1)),(4,(1,0,1,0,-1,0))]
def typedRow443 : LPoly := (typedRow440++(typedRow441++typedRow442))
def typedRow444 : LPoly := [(-3,(-1,-1,-1,0,-1,0)),(-1,(-1,-1,-1,0,-1,1)),(-3,(-1,-1,-1,1,0,1)),(-1,(-1,-1,0,0,-1,-1)),(-5,(-1,-1,0,0,-1,0)),(-5,(-1,-1,0,1,0,0)),(1,(-1,-1,0,1,0,1)),(-1,(-1,-1,1,0,-1,-1)),(-2,(-1,-1,1,1,0,0)),(3,(-1,0,-1,1,-1,1)),(5,(-1,0,0,1,-1,0)),(-1,(-1,0,0,1,-1,1)),(2,(-1,0,1,1,-1,0)),(-6,(0,-1,-1,0,-1,0)),(-6,(0,-1,-1,0,-1,1)),(1,(0,-1,-1,1,0,1)),(-2,(0,-1,0,0,-1,-1)),(-48,(0,-1,0,0,-1,0)),(-2,(0,-1,0,0,-1,1)),(1,(0,-1,0,1,0,0))]
def typedRow445 : LPoly := [(2,(0,-1,0,1,0,1)),(-6,(0,-1,1,0,-1,-1)),(-6,(0,-1,1,0,-1,0)),(-2,(0,-1,1,1,0,0)),(3,(0,0,-1,0,-1,0)),(1,(0,0,-1,0,-1,1)),(-1,(0,0,-1,1,-1,1)),(1,(0,0,0,0,-1,-1)),(11,(0,0,0,0,-1,0)),(1,(0,0,0,0,-1,1)),(-1,(0,0,0,1,-1,0)),(-2,(0,0,0,1,-1,1)),(1,(0,0,1,0,-1,-1)),(3,(0,0,1,0,-1,0)),(2,(0,0,1,1,-1,0)),(-1,(1,-1,-1,0,-1,1)),(-5,(1,-1,0,0,-1,0)),(-1,(1,-1,0,0,-1,1)),(-1,(1,-1,1,0,-1,-1)),(-3,(1,-1,1,0,-1,0))]
def typedRow446 : LPoly := [(1,(1,0,-1,0,-1,1)),(5,(1,0,0,0,-1,0)),(1,(1,0,0,0,-1,1)),(1,(1,0,1,0,-1,-1)),(3,(1,0,1,0,-1,0))]
def typedRow447 : LPoly := (typedRow444++(typedRow445++typedRow446))
def SixDet37S2_0_1_4_5_6_7_8_9_10Val : UPoly := [(2,typedRow432),(3,typedRow433),(4,typedRow434),(5,typedRow435),(6,typedRow436),(7,typedRow439),(8,typedRow443),(9,typedRow447)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet37S2_0_1_4_5_6_7_8_9_10 : detFuel 9 SixDet37M [0, 1, 4, 5, 6, 7, 8, 9, 10] 2 = SixDet37S2_0_1_4_5_6_7_8_9_10Val := by
  change addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, -1, 0)) (detFuel 8 SixDet37M [0, 4, 5, 6, 7, 8, 9, 10] 3))) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 1, 0, 0)) (detFuel 8 SixDet37M [0, 1, 4, 5, 6, 7, 8, 10] 3))) ([])) = SixDet37S2_0_1_4_5_6_7_8_9_10Val
  rw [SixDet37S3_0_4_5_6_7_8_9_10, SixDet37S3_0_1_4_5_6_7_8_10]
  all_goals decide +kernel

def typedRow448 : LPoly := [(1,(0,0,0,0,0,0))]
def typedRow449 : LPoly := [(-1,(0,-1,0,0,0,0)),(20,(0,0,0,0,0,0))]
def typedRow450 : LPoly := [(-16,(0,-1,0,0,0,0)),(161,(0,0,0,0,0,0))]
def typedRow451 : LPoly := [(-1,(-1,-1,0,0,0,0)),(1,(-1,0,0,1,0,0)),(-99,(0,-1,0,0,0,0)),(1,(0,0,-1,0,0,0)),(1,(0,0,-1,0,0,1)),(675,(0,0,0,0,0,0)),(1,(0,0,1,0,0,-1)),(1,(0,0,1,0,0,0)),(-1,(1,-1,0,-1,0,0)),(1,(1,0,0,-1,0,0))]
def typedRow452 : LPoly := [(-11,(-1,-1,0,0,0,0)),(9,(-1,0,0,1,0,0)),(-1,(0,-1,-1,0,0,0)),(-1,(0,-1,-1,0,0,1)),(1,(0,-1,0,-1,0,0)),(-302,(0,-1,0,0,0,0)),(-1,(0,-1,1,0,0,-1)),(-1,(0,-1,1,0,0,0)),(10,(0,0,-1,0,0,0)),(11,(0,0,-1,0,0,1)),(1594,(0,0,0,0,0,0)),(11,(0,0,1,0,0,-1)),(10,(0,0,1,0,0,0)),(-9,(1,-1,0,-1,0,0)),(9,(1,0,0,-1,0,0))]
def typedRow453 : LPoly := [(-1,(-1,-1,-1,0,0,0)),(-42,(-1,-1,0,0,0,0)),(1,(-1,0,-1,1,0,1)),(29,(-1,0,0,1,0,0)),(1,(-1,0,1,1,0,0)),(-1,(0,-1,-1,-1,0,0)),(-7,(0,-1,-1,0,0,0)),(-7,(0,-1,-1,0,0,1)),(6,(0,-1,0,-1,0,0)),(-479,(0,-1,0,0,0,0)),(-7,(0,-1,1,0,0,-1)),(-7,(0,-1,1,0,0,0)),(35,(0,0,-1,0,0,0)),(43,(0,0,-1,0,0,1)),(1,(0,0,0,0,0,-1)),(2142,(0,0,0,0,0,0)),(1,(0,0,0,0,0,1)),(43,(0,0,1,0,0,-1)),(35,(0,0,1,0,0,0)),(-1,(1,-1,-1,-1,0,0))]
def typedRow454 : LPoly := [(-29,(1,-1,0,-1,0,0)),(-1,(1,-1,1,-1,0,-1)),(1,(1,0,-1,-1,0,0)),(29,(1,0,0,-1,0,0)),(1,(1,0,1,-1,0,-1))]
def typedRow455 : LPoly := (typedRow453++typedRow454)
def typedRow456 : LPoly := [(-6,(-1,-1,-1,0,0,0)),(-1,(-1,-1,-1,0,0,1)),(-67,(-1,-1,0,0,0,0)),(-1,(-1,-1,1,0,0,-1)),(5,(-1,0,-1,1,0,1)),(41,(-1,0,0,1,0,0)),(-1,(-1,0,0,1,0,1)),(4,(-1,0,1,1,0,0)),(-4,(0,-1,-1,-1,0,0)),(-16,(0,-1,-1,0,0,0)),(-15,(0,-1,-1,0,0,1)),(1,(0,-1,0,-1,0,-1)),(11,(0,-1,0,-1,0,0)),(-1,(0,-1,0,0,0,-1)),(-382,(0,-1,0,0,0,0)),(-1,(0,-1,0,0,0,1)),(1,(0,-1,1,-1,0,-1)),(-15,(0,-1,1,0,0,-1)),(-16,(0,-1,1,0,0,0)),(54,(0,0,-1,0,0,0))]
def typedRow457 : LPoly := [(73,(0,0,-1,0,0,1)),(6,(0,0,0,0,0,-1)),(1571,(0,0,0,0,0,0)),(6,(0,0,0,0,0,1)),(73,(0,0,1,0,0,-1)),(54,(0,0,1,0,0,0)),(-4,(1,-1,-1,-1,0,0)),(1,(1,-1,0,-1,0,-1)),(-41,(1,-1,0,-1,0,0)),(-5,(1,-1,1,-1,0,-1)),(4,(1,0,-1,-1,0,0)),(-1,(1,0,0,-1,0,-1)),(41,(1,0,0,-1,0,0)),(5,(1,0,1,-1,0,-1))]
def typedRow458 : LPoly := (typedRow456++typedRow457)
def typedRow459 : LPoly := [(-10,(-1,-1,-1,0,0,0)),(-3,(-1,-1,-1,0,0,1)),(-1,(-1,-1,0,0,0,-1)),(-42,(-1,-1,0,0,0,0)),(-3,(-1,-1,1,0,0,-1)),(7,(-1,0,-1,1,0,1)),(25,(-1,0,0,1,0,0)),(-2,(-1,0,0,1,0,1)),(5,(-1,0,1,1,0,0)),(-5,(0,-1,-1,-1,0,0)),(-14,(0,-1,-1,0,0,0)),(-11,(0,-1,-1,0,0,1)),(3,(0,-1,0,-1,0,-1)),(7,(0,-1,0,-1,0,0)),(-3,(0,-1,0,0,0,-1)),(-134,(0,-1,0,0,0,0)),(-3,(0,-1,0,0,0,1)),(2,(0,-1,1,-1,0,-1)),(-11,(0,-1,1,0,0,-1)),(-14,(0,-1,1,0,0,0))]
def typedRow460 : LPoly := [(37,(0,0,-1,0,0,0)),(54,(0,0,-1,0,0,1)),(10,(0,0,0,0,0,-1)),(558,(0,0,0,0,0,0)),(10,(0,0,0,0,0,1)),(54,(0,0,1,0,0,-1)),(37,(0,0,1,0,0,0)),(-5,(1,-1,-1,-1,0,0)),(2,(1,-1,0,-1,0,-1)),(-25,(1,-1,0,-1,0,0)),(-7,(1,-1,1,-1,0,-1)),(5,(1,0,-1,-1,0,0)),(-2,(1,0,0,-1,0,-1)),(25,(1,0,0,-1,0,0)),(7,(1,0,1,-1,0,-1))]
def typedRow461 : LPoly := (typedRow459++typedRow460)
def typedRow462 : LPoly := [(-4,(-1,-1,-1,0,0,0)),(-2,(-1,-1,-1,0,0,1)),(-2,(-1,-1,0,0,0,-1)),(-7,(-1,-1,0,0,0,0)),(-2,(-1,-1,1,0,0,-1)),(3,(-1,0,-1,1,0,1)),(5,(-1,0,0,1,0,0)),(-1,(-1,0,0,1,0,1)),(2,(-1,0,1,1,0,0)),(-2,(0,-1,-1,-1,0,0)),(-4,(0,-1,-1,0,0,0)),(-2,(0,-1,-1,0,0,1)),(2,(0,-1,0,-1,0,-1)),(1,(0,-1,0,-1,0,0)),(-2,(0,-1,0,0,0,-1)),(-14,(0,-1,0,0,0,0)),(-2,(0,-1,0,0,0,1)),(1,(0,-1,1,-1,0,-1)),(-2,(0,-1,1,0,0,-1)),(-4,(0,-1,1,0,0,0))]
def typedRow463 : LPoly := [(9,(0,0,-1,0,0,0)),(14,(0,0,-1,0,0,1)),(5,(0,0,0,0,0,-1)),(69,(0,0,0,0,0,0)),(5,(0,0,0,0,0,1)),(14,(0,0,1,0,0,-1)),(9,(0,0,1,0,0,0)),(-2,(1,-1,-1,-1,0,0)),(1,(1,-1,0,-1,0,-1)),(-5,(1,-1,0,-1,0,0)),(-3,(1,-1,1,-1,0,-1)),(2,(1,0,-1,-1,0,0)),(-1,(1,0,0,-1,0,-1)),(5,(1,0,0,-1,0,0)),(3,(1,0,1,-1,0,-1))]
def typedRow464 : LPoly := (typedRow462++typedRow463)
def SixDet37S2_0_2_3_5_6_7_8_9_10Val : UPoly := [(1,typedRow448),(2,typedRow449),(3,typedRow450),(4,typedRow451),(5,typedRow452),(6,typedRow455),(7,typedRow458),(8,typedRow461),(9,typedRow464)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet37S2_0_2_3_5_6_7_8_9_10 : detFuel 9 SixDet37M [0, 2, 3, 5, 6, 7, 8, 9, 10] 2 = SixDet37S2_0_2_3_5_6_7_8_9_10Val := by
  change addUP (negUP (mulEntry (Entry.diag 2) (detFuel 8 SixDet37M [0, 3, 5, 6, 7, 8, 9, 10] 3))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 8 SixDet37M [0, 2, 5, 6, 7, 8, 9, 10] 3)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 1, 0, 0)) (detFuel 8 SixDet37M [0, 2, 3, 5, 6, 7, 8, 10] 3))) ([]))) = SixDet37S2_0_2_3_5_6_7_8_9_10Val
  rw [SixDet37S3_0_3_5_6_7_8_9_10, SixDet37S3_0_2_5_6_7_8_9_10, SixDet37S3_0_2_3_5_6_7_8_10]
  all_goals decide +kernel

def typedRow465 : LPoly := [(-1,(0,-1,0,0,0,0))]
def typedRow466 : LPoly := [(-20,(0,-1,0,0,0,0)),(1,(0,0,0,0,0,0))]
def typedRow467 : LPoly := [(-162,(0,-1,0,0,0,0)),(16,(0,0,0,0,0,0))]
def typedRow468 : LPoly := [(-1,(-1,-1,0,0,0,0)),(1,(-1,0,0,1,0,0)),(-1,(0,-1,-1,0,0,0)),(-1,(0,-1,-1,0,0,1)),(-687,(0,-1,0,0,0,0)),(-1,(0,-1,1,0,0,-1)),(-1,(0,-1,1,0,0,0)),(99,(0,0,0,0,0,0)),(-1,(1,-1,0,0,0,0)),(1,(1,0,0,0,0,0))]
def typedRow469 : LPoly := [(-11,(-1,-1,0,0,0,0)),(9,(-1,0,0,1,0,0)),(-10,(0,-1,-1,0,0,0)),(-11,(0,-1,-1,0,0,1)),(-1644,(0,-1,0,0,0,0)),(-11,(0,-1,1,0,0,-1)),(-10,(0,-1,1,0,0,0)),(1,(0,0,-1,0,0,0)),(1,(0,0,-1,0,0,1)),(302,(0,0,0,0,0,0)),(-1,(0,0,0,1,0,0)),(1,(0,0,1,0,0,-1)),(1,(0,0,1,0,0,0)),(-11,(1,-1,0,0,0,0)),(11,(1,0,0,0,0,0))]
def typedRow470 : LPoly := [(-1,(-1,-1,-1,0,0,0)),(-42,(-1,-1,0,0,0,0)),(1,(-1,0,-1,1,0,1)),(29,(-1,0,0,1,0,0)),(1,(-1,0,1,1,0,0)),(-36,(0,-1,-1,0,0,0)),(-43,(0,-1,-1,0,0,1)),(-1,(0,-1,0,0,0,-1)),(-2227,(0,-1,0,0,0,0)),(-1,(0,-1,0,0,0,1)),(-43,(0,-1,1,0,0,-1)),(-36,(0,-1,1,0,0,0)),(7,(0,0,-1,0,0,0)),(7,(0,0,-1,0,0,1)),(479,(0,0,0,0,0,0)),(-6,(0,0,0,1,0,0)),(7,(0,0,1,0,0,-1)),(7,(0,0,1,0,0,0)),(1,(0,0,1,1,0,0)),(-42,(1,-1,0,0,0,0))]
def typedRow471 : LPoly := [(-1,(1,-1,1,0,0,0)),(42,(1,0,0,0,0,0)),(1,(1,0,1,0,0,0))]
def typedRow472 : LPoly := (typedRow470++typedRow471)
def typedRow473 : LPoly := [(-6,(-1,-1,-1,0,0,0)),(-1,(-1,-1,-1,0,0,1)),(-67,(-1,-1,0,0,0,0)),(-1,(-1,-1,1,0,0,-1)),(5,(-1,0,-1,1,0,1)),(41,(-1,0,0,1,0,0)),(-1,(-1,0,0,1,0,1)),(4,(-1,0,1,1,0,0)),(-56,(0,-1,-1,0,0,0)),(-73,(0,-1,-1,0,0,1)),(-6,(0,-1,0,0,0,-1)),(-1621,(0,-1,0,0,0,0)),(-6,(0,-1,0,0,0,1)),(-73,(0,-1,1,0,0,-1)),(-56,(0,-1,1,0,0,0)),(16,(0,0,-1,0,0,0)),(15,(0,0,-1,0,0,1)),(-1,(0,0,-1,1,0,1)),(1,(0,0,0,0,0,-1)),(382,(0,0,0,0,0,0))]
def typedRow474 : LPoly := [(1,(0,0,0,0,0,1)),(-11,(0,0,0,1,0,0)),(-1,(0,0,0,1,0,1)),(15,(0,0,1,0,0,-1)),(16,(0,0,1,0,0,0)),(4,(0,0,1,1,0,0)),(-1,(1,-1,-1,0,0,1)),(-67,(1,-1,0,0,0,0)),(-1,(1,-1,1,0,0,-1)),(-6,(1,-1,1,0,0,0)),(1,(1,0,-1,0,0,1)),(67,(1,0,0,0,0,0)),(1,(1,0,1,0,0,-1)),(6,(1,0,1,0,0,0))]
def typedRow475 : LPoly := (typedRow473++typedRow474)
def typedRow476 : LPoly := [(-10,(-1,-1,-1,0,0,0)),(-3,(-1,-1,-1,0,0,1)),(-1,(-1,-1,0,0,0,-1)),(-42,(-1,-1,0,0,0,0)),(-3,(-1,-1,1,0,0,-1)),(7,(-1,0,-1,1,0,1)),(25,(-1,0,0,1,0,0)),(-2,(-1,0,0,1,0,1)),(5,(-1,0,1,1,0,0)),(-36,(0,-1,-1,0,0,0)),(-52,(0,-1,-1,0,0,1)),(-10,(0,-1,0,0,0,-1)),(-557,(0,-1,0,0,0,0)),(-10,(0,-1,0,0,0,1)),(-52,(0,-1,1,0,0,-1)),(-36,(0,-1,1,0,0,0)),(14,(0,0,-1,0,0,0)),(11,(0,0,-1,0,0,1)),(-2,(0,0,-1,1,0,1)),(3,(0,0,0,0,0,-1))]
def typedRow477 : LPoly := [(134,(0,0,0,0,0,0)),(3,(0,0,0,0,0,1)),(-7,(0,0,0,1,0,0)),(-3,(0,0,0,1,0,1)),(11,(0,0,1,0,0,-1)),(14,(0,0,1,0,0,0)),(5,(0,0,1,1,0,0)),(-3,(1,-1,-1,0,0,1)),(-42,(1,-1,0,0,0,0)),(-1,(1,-1,0,0,0,1)),(-3,(1,-1,1,0,0,-1)),(-10,(1,-1,1,0,0,0)),(3,(1,0,-1,0,0,1)),(42,(1,0,0,0,0,0)),(1,(1,0,0,0,0,1)),(3,(1,0,1,0,0,-1)),(10,(1,0,1,0,0,0))]
def typedRow478 : LPoly := (typedRow476++typedRow477)
def typedRow479 : LPoly := [(-4,(-1,-1,-1,0,0,0)),(-2,(-1,-1,-1,0,0,1)),(-2,(-1,-1,0,0,0,-1)),(-7,(-1,-1,0,0,0,0)),(-2,(-1,-1,1,0,0,-1)),(3,(-1,0,-1,1,0,1)),(5,(-1,0,0,1,0,0)),(-1,(-1,0,0,1,0,1)),(2,(-1,0,1,1,0,0)),(-8,(0,-1,-1,0,0,0)),(-12,(0,-1,-1,0,0,1)),(-4,(0,-1,0,0,0,-1)),(-65,(0,-1,0,0,0,0)),(-4,(0,-1,0,0,0,1)),(-12,(0,-1,1,0,0,-1)),(-8,(0,-1,1,0,0,0)),(4,(0,0,-1,0,0,0)),(2,(0,0,-1,0,0,1)),(-1,(0,0,-1,1,0,1)),(2,(0,0,0,0,0,-1))]
def typedRow480 : LPoly := [(14,(0,0,0,0,0,0)),(2,(0,0,0,0,0,1)),(-1,(0,0,0,1,0,0)),(-2,(0,0,0,1,0,1)),(2,(0,0,1,0,0,-1)),(4,(0,0,1,0,0,0)),(2,(0,0,1,1,0,0)),(-2,(1,-1,-1,0,0,1)),(-7,(1,-1,0,0,0,0)),(-2,(1,-1,0,0,0,1)),(-2,(1,-1,1,0,0,-1)),(-4,(1,-1,1,0,0,0)),(2,(1,0,-1,0,0,1)),(7,(1,0,0,0,0,0)),(2,(1,0,0,0,0,1)),(2,(1,0,1,0,0,-1)),(4,(1,0,1,0,0,0))]
def typedRow481 : LPoly := (typedRow479++typedRow480)
def SixDet37S2_0_2_4_5_6_7_8_9_10Val : UPoly := [(1,typedRow465),(2,typedRow466),(3,typedRow467),(4,typedRow468),(5,typedRow469),(6,typedRow472),(7,typedRow475),(8,typedRow478),(9,typedRow481)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet37S2_0_2_4_5_6_7_8_9_10 : detFuel 9 SixDet37M [0, 2, 4, 5, 6, 7, 8, 9, 10] 2 = SixDet37S2_0_2_4_5_6_7_8_9_10Val := by
  change addUP (negUP (mulEntry (Entry.diag 2) (detFuel 8 SixDet37M [0, 4, 5, 6, 7, 8, 9, 10] 3))) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 1, 0, 0)) (detFuel 8 SixDet37M [0, 2, 4, 5, 6, 7, 8, 10] 3))) ([])) = SixDet37S2_0_2_4_5_6_7_8_9_10Val
  rw [SixDet37S3_0_4_5_6_7_8_9_10, SixDet37S3_0_2_4_5_6_7_8_10]
  all_goals decide +kernel

def typedRow482 : LPoly := [(-1,(0,-1,0,0,0,0))]
def typedRow483 : LPoly := [(-17,(0,-1,0,0,0,0)),(1,(0,0,0,0,0,0))]
def typedRow484 : LPoly := [(-1,(-1,-1,0,1,0,0)),(-1,(-1,0,0,1,0,0)),(-112,(0,-1,0,0,0,0)),(13,(0,0,0,0,0,0))]
def typedRow485 : LPoly := [(-1,(-1,-1,0,0,0,0)),(-10,(-1,-1,0,1,0,0)),(-9,(-1,0,0,1,0,0)),(-1,(0,-1,-1,0,0,0)),(-1,(0,-1,-1,0,0,1)),(-363,(0,-1,0,0,0,0)),(-1,(0,-1,1,0,0,-1)),(-1,(0,-1,1,0,0,0)),(61,(0,0,0,0,0,0)),(1,(0,0,0,1,0,0)),(-1,(1,-1,0,0,0,0)),(1,(1,0,0,0,0,0))]
def typedRow486 : LPoly := [(-1,(-1,-1,-1,1,0,1)),(-8,(-1,-1,0,0,0,0)),(-36,(-1,-1,0,1,0,0)),(-1,(-1,-1,1,1,0,0)),(-1,(-1,0,-1,1,0,1)),(-29,(-1,0,0,1,0,0)),(-1,(-1,0,1,1,0,0)),(-7,(0,-1,-1,0,0,0)),(-9,(0,-1,-1,0,0,1)),(-605,(0,-1,0,0,0,0)),(-1,(0,-1,0,1,0,0)),(-9,(0,-1,1,0,0,-1)),(-7,(0,-1,1,0,0,0)),(1,(0,0,-1,0,0,0)),(1,(0,0,-1,0,0,1)),(127,(0,0,0,0,0,0)),(7,(0,0,0,1,0,0)),(1,(0,0,1,0,0,-1)),(1,(0,0,1,0,0,0)),(-1,(0,0,1,1,0,0))]
def typedRow487 : LPoly := [(-8,(1,-1,0,0,0,0)),(8,(1,0,0,0,0,0))]
def typedRow488 : LPoly := (typedRow486++typedRow487)
def typedRow489 : LPoly := [(-1,(-1,-1,-1,0,0,0)),(-6,(-1,-1,-1,1,0,1)),(-19,(-1,-1,0,0,0,0)),(-56,(-1,-1,0,1,0,0)),(1,(-1,-1,0,1,0,1)),(-5,(-1,-1,1,1,0,0)),(-5,(-1,0,-1,1,0,1)),(-41,(-1,0,0,1,0,0)),(1,(-1,0,0,1,0,1)),(-4,(-1,0,1,1,0,0)),(-15,(0,-1,-1,0,0,0)),(-25,(0,-1,-1,0,0,1)),(-1,(0,-1,0,0,0,-1)),(-493,(0,-1,0,0,0,0)),(-1,(0,-1,0,0,0,1)),(-5,(0,-1,0,1,0,0)),(-25,(0,-1,1,0,0,-1)),(-15,(0,-1,1,0,0,0)),(1,(0,-1,1,1,0,0)),(4,(0,0,-1,0,0,0))]
def typedRow490 : LPoly := [(5,(0,0,-1,0,0,1)),(1,(0,0,-1,1,0,1)),(116,(0,0,0,0,0,0)),(16,(0,0,0,1,0,0)),(1,(0,0,0,1,0,1)),(5,(0,0,1,0,0,-1)),(4,(0,0,1,0,0,0)),(-5,(0,0,1,1,0,0)),(-19,(1,-1,0,0,0,0)),(-1,(1,-1,1,0,0,0)),(19,(1,0,0,0,0,0)),(1,(1,0,1,0,0,0))]
def typedRow491 : LPoly := (typedRow489++typedRow490)
def typedRow492 : LPoly := [(-3,(-1,-1,-1,0,0,0)),(-1,(-1,-1,-1,0,0,1)),(-10,(-1,-1,-1,1,0,1)),(-14,(-1,-1,0,0,0,0)),(-35,(-1,-1,0,1,0,0)),(3,(-1,-1,0,1,0,1)),(-1,(-1,-1,1,0,0,-1)),(-7,(-1,-1,1,1,0,0)),(-7,(-1,0,-1,1,0,1)),(-25,(-1,0,0,1,0,0)),(2,(-1,0,0,1,0,1)),(-5,(-1,0,1,1,0,0)),(-10,(0,-1,-1,0,0,0)),(-23,(0,-1,-1,0,0,1)),(-1,(0,-1,-1,1,0,1)),(-4,(0,-1,0,0,0,-1)),(-170,(0,-1,0,0,0,0)),(-4,(0,-1,0,0,0,1)),(-6,(0,-1,0,1,0,0)),(-1,(0,-1,0,1,0,1))]
def typedRow493 : LPoly := [(-23,(0,-1,1,0,0,-1)),(-10,(0,-1,1,0,0,0)),(2,(0,-1,1,1,0,0)),(4,(0,0,-1,0,0,0)),(5,(0,0,-1,0,0,1)),(3,(0,0,-1,1,0,1)),(1,(0,0,0,0,0,-1)),(40,(0,0,0,0,0,0)),(1,(0,0,0,0,0,1)),(13,(0,0,0,1,0,0)),(4,(0,0,0,1,0,1)),(5,(0,0,1,0,0,-1)),(4,(0,0,1,0,0,0)),(-7,(0,0,1,1,0,0)),(-1,(1,-1,-1,0,0,1)),(-14,(1,-1,0,0,0,0)),(-1,(1,-1,1,0,0,-1)),(-3,(1,-1,1,0,0,0)),(1,(1,0,-1,0,0,1)),(14,(1,0,0,0,0,0))]
def typedRow494 : LPoly := [(1,(1,0,1,0,0,-1)),(3,(1,0,1,0,0,0))]
def typedRow495 : LPoly := (typedRow492++(typedRow493++typedRow494))
def typedRow496 : LPoly := [(-1,(-1,-1,-1,0,0,0)),(-1,(-1,-1,-1,0,0,1)),(-4,(-1,-1,-1,1,0,1)),(-1,(-1,-1,0,0,0,-1)),(-2,(-1,-1,0,0,0,0)),(-6,(-1,-1,0,1,0,0)),(1,(-1,-1,0,1,0,1)),(-1,(-1,-1,1,0,0,-1)),(-2,(-1,-1,1,1,0,0)),(-3,(-1,0,-1,1,0,1)),(-5,(-1,0,0,1,0,0)),(1,(-1,0,0,1,0,1)),(-2,(-1,0,1,1,0,0)),(-2,(0,-1,-1,0,0,0)),(-6,(0,-1,-1,0,0,1)),(-1,(0,-1,-1,1,0,1)),(-2,(0,-1,0,0,0,-1)),(-17,(0,-1,0,0,0,0)),(-2,(0,-1,0,0,0,1)),(-1,(0,-1,0,1,0,0))]
def typedRow497 : LPoly := [(-1,(0,-1,0,1,0,1)),(-6,(0,-1,1,0,0,-1)),(-2,(0,-1,1,0,0,0)),(1,(0,0,-1,0,0,0)),(1,(0,0,-1,0,0,1)),(2,(0,0,-1,1,0,1)),(1,(0,0,0,0,0,-1)),(3,(0,0,0,0,0,0)),(1,(0,0,0,0,0,1)),(2,(0,0,0,1,0,0)),(3,(0,0,0,1,0,1)),(1,(0,0,1,0,0,-1)),(1,(0,0,1,0,0,0)),(-2,(0,0,1,1,0,0)),(-1,(1,-1,-1,0,0,1)),(-2,(1,-1,0,0,0,0)),(-1,(1,-1,0,0,0,1)),(-1,(1,-1,1,0,0,-1)),(-1,(1,-1,1,0,0,0)),(1,(1,0,-1,0,0,1))]
def typedRow498 : LPoly := [(2,(1,0,0,0,0,0)),(1,(1,0,0,0,0,1)),(1,(1,0,1,0,0,-1)),(1,(1,0,1,0,0,0))]
def typedRow499 : LPoly := (typedRow496++(typedRow497++typedRow498))
def SixDet37S2_0_3_4_5_6_7_8_9_10Val : UPoly := [(2,typedRow482),(3,typedRow483),(4,typedRow484),(5,typedRow485),(6,typedRow488),(7,typedRow491),(8,typedRow495),(9,typedRow499)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet37S2_0_3_4_5_6_7_8_9_10 : detFuel 9 SixDet37M [0, 3, 4, 5, 6, 7, 8, 9, 10] 2 = SixDet37S2_0_3_4_5_6_7_8_9_10Val := by
  change addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 8 SixDet37M [0, 4, 5, 6, 7, 8, 9, 10] 3))) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 1, 0, 0)) (detFuel 8 SixDet37M [0, 3, 4, 5, 6, 7, 8, 10] 3))) ([])) = SixDet37S2_0_3_4_5_6_7_8_9_10Val
  rw [SixDet37S3_0_4_5_6_7_8_9_10, SixDet37S3_0_3_4_5_6_7_8_10]
  all_goals decide +kernel

def typedRow500 : LPoly := [(-1,(0,-1,0,0,0,0))]
def typedRow501 : LPoly := [(-16,(0,-1,0,0,0,0)),(1,(0,0,0,0,-1,0))]
def typedRow502 : LPoly := [(-1,(-1,-1,0,0,0,0)),(-99,(0,-1,0,0,0,0)),(13,(0,0,0,0,-1,0)),(-1,(1,-1,0,-1,0,0)),(-1,(1,0,0,-1,-1,0))]
def typedRow503 : LPoly := [(-11,(-1,-1,0,0,0,0)),(1,(-1,0,0,0,-1,0)),(-1,(0,-1,-1,0,0,0)),(-1,(0,-1,-1,0,0,1)),(1,(0,-1,0,-1,0,0)),(-302,(0,-1,0,0,0,0)),(-1,(0,-1,1,0,0,-1)),(-1,(0,-1,1,0,0,0)),(1,(0,0,0,-1,-1,0)),(61,(0,0,0,0,-1,0)),(-9,(1,-1,0,-1,0,0)),(-9,(1,0,0,-1,-1,0))]
def typedRow504 : LPoly := [(-1,(-1,-1,-1,0,0,0)),(-42,(-1,-1,0,0,0,0)),(8,(-1,0,0,0,-1,0)),(-1,(0,-1,-1,-1,0,0)),(-7,(0,-1,-1,0,0,0)),(-7,(0,-1,-1,0,0,1)),(6,(0,-1,0,-1,0,0)),(-479,(0,-1,0,0,0,0)),(-7,(0,-1,1,0,0,-1)),(-7,(0,-1,1,0,0,0)),(-1,(0,0,-1,-1,-1,0)),(1,(0,0,-1,0,-1,0)),(1,(0,0,-1,0,-1,1)),(7,(0,0,0,-1,-1,0)),(127,(0,0,0,0,-1,0)),(1,(0,0,1,0,-1,-1)),(1,(0,0,1,0,-1,0)),(-1,(1,-1,-1,-1,0,0)),(-29,(1,-1,0,-1,0,0)),(-1,(1,-1,1,-1,0,-1))]
def typedRow505 : LPoly := [(-1,(1,0,-1,-1,-1,0)),(-29,(1,0,0,-1,-1,0)),(-1,(1,0,1,-1,-1,-1))]
def typedRow506 : LPoly := (typedRow504++typedRow505)
def typedRow507 : LPoly := [(-6,(-1,-1,-1,0,0,0)),(-1,(-1,-1,-1,0,0,1)),(-67,(-1,-1,0,0,0,0)),(-1,(-1,-1,1,0,0,-1)),(1,(-1,0,-1,0,-1,0)),(19,(-1,0,0,0,-1,0)),(-4,(0,-1,-1,-1,0,0)),(-16,(0,-1,-1,0,0,0)),(-15,(0,-1,-1,0,0,1)),(1,(0,-1,0,-1,0,-1)),(11,(0,-1,0,-1,0,0)),(-1,(0,-1,0,0,0,-1)),(-382,(0,-1,0,0,0,0)),(-1,(0,-1,0,0,0,1)),(1,(0,-1,1,-1,0,-1)),(-15,(0,-1,1,0,0,-1)),(-16,(0,-1,1,0,0,0)),(-5,(0,0,-1,-1,-1,0)),(4,(0,0,-1,0,-1,0)),(5,(0,0,-1,0,-1,1))]
def typedRow508 : LPoly := [(1,(0,0,0,-1,-1,-1)),(16,(0,0,0,-1,-1,0)),(116,(0,0,0,0,-1,0)),(1,(0,0,1,-1,-1,-1)),(5,(0,0,1,0,-1,-1)),(4,(0,0,1,0,-1,0)),(-4,(1,-1,-1,-1,0,0)),(1,(1,-1,0,-1,0,-1)),(-41,(1,-1,0,-1,0,0)),(-5,(1,-1,1,-1,0,-1)),(-4,(1,0,-1,-1,-1,0)),(1,(1,0,0,-1,-1,-1)),(-41,(1,0,0,-1,-1,0)),(-5,(1,0,1,-1,-1,-1))]
def typedRow509 : LPoly := (typedRow507++typedRow508)
def typedRow510 : LPoly := [(-10,(-1,-1,-1,0,0,0)),(-3,(-1,-1,-1,0,0,1)),(-1,(-1,-1,0,0,0,-1)),(-42,(-1,-1,0,0,0,0)),(-3,(-1,-1,1,0,0,-1)),(3,(-1,0,-1,0,-1,0)),(1,(-1,0,-1,0,-1,1)),(14,(-1,0,0,0,-1,0)),(1,(-1,0,1,0,-1,-1)),(-5,(0,-1,-1,-1,0,0)),(-14,(0,-1,-1,0,0,0)),(-11,(0,-1,-1,0,0,1)),(3,(0,-1,0,-1,0,-1)),(7,(0,-1,0,-1,0,0)),(-3,(0,-1,0,0,0,-1)),(-134,(0,-1,0,0,0,0)),(-3,(0,-1,0,0,0,1)),(2,(0,-1,1,-1,0,-1)),(-11,(0,-1,1,0,0,-1)),(-14,(0,-1,1,0,0,0))]
def typedRow511 : LPoly := [(-7,(0,0,-1,-1,-1,0)),(4,(0,0,-1,0,-1,0)),(5,(0,0,-1,0,-1,1)),(4,(0,0,0,-1,-1,-1)),(13,(0,0,0,-1,-1,0)),(1,(0,0,0,0,-1,-1)),(40,(0,0,0,0,-1,0)),(1,(0,0,0,0,-1,1)),(3,(0,0,1,-1,-1,-1)),(5,(0,0,1,0,-1,-1)),(4,(0,0,1,0,-1,0)),(-5,(1,-1,-1,-1,0,0)),(2,(1,-1,0,-1,0,-1)),(-25,(1,-1,0,-1,0,0)),(-7,(1,-1,1,-1,0,-1)),(-5,(1,0,-1,-1,-1,0)),(2,(1,0,0,-1,-1,-1)),(-25,(1,0,0,-1,-1,0)),(-7,(1,0,1,-1,-1,-1))]
def typedRow512 : LPoly := (typedRow510++typedRow511)
def typedRow513 : LPoly := [(-4,(-1,-1,-1,0,0,0)),(-2,(-1,-1,-1,0,0,1)),(-2,(-1,-1,0,0,0,-1)),(-7,(-1,-1,0,0,0,0)),(-2,(-1,-1,1,0,0,-1)),(1,(-1,0,-1,0,-1,0)),(1,(-1,0,-1,0,-1,1)),(1,(-1,0,0,0,-1,-1)),(2,(-1,0,0,0,-1,0)),(1,(-1,0,1,0,-1,-1)),(-2,(0,-1,-1,-1,0,0)),(-4,(0,-1,-1,0,0,0)),(-2,(0,-1,-1,0,0,1)),(2,(0,-1,0,-1,0,-1)),(1,(0,-1,0,-1,0,0)),(-2,(0,-1,0,0,0,-1)),(-14,(0,-1,0,0,0,0)),(-2,(0,-1,0,0,0,1)),(1,(0,-1,1,-1,0,-1)),(-2,(0,-1,1,0,0,-1))]
def typedRow514 : LPoly := [(-4,(0,-1,1,0,0,0)),(-2,(0,0,-1,-1,-1,0)),(1,(0,0,-1,0,-1,0)),(1,(0,0,-1,0,-1,1)),(3,(0,0,0,-1,-1,-1)),(2,(0,0,0,-1,-1,0)),(1,(0,0,0,0,-1,-1)),(3,(0,0,0,0,-1,0)),(1,(0,0,0,0,-1,1)),(2,(0,0,1,-1,-1,-1)),(1,(0,0,1,0,-1,-1)),(1,(0,0,1,0,-1,0)),(-2,(1,-1,-1,-1,0,0)),(1,(1,-1,0,-1,0,-1)),(-5,(1,-1,0,-1,0,0)),(-3,(1,-1,1,-1,0,-1)),(-2,(1,0,-1,-1,-1,0)),(1,(1,0,0,-1,-1,-1)),(-5,(1,0,0,-1,-1,0)),(-3,(1,0,1,-1,-1,-1))]
def typedRow515 : LPoly := (typedRow513++typedRow514)
def SixDet37S2_1_2_3_5_6_7_8_9_10Val : UPoly := [(2,typedRow500),(3,typedRow501),(4,typedRow502),(5,typedRow503),(6,typedRow506),(7,typedRow509),(8,typedRow512),(9,typedRow515)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet37S2_1_2_3_5_6_7_8_9_10 : detFuel 9 SixDet37M [1, 2, 3, 5, 6, 7, 8, 9, 10] 2 = SixDet37S2_1_2_3_5_6_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, -1, 0)) (detFuel 8 SixDet37M [2, 3, 5, 6, 7, 8, 9, 10] 3)) (addUP (negUP (mulEntry (Entry.diag 2) (detFuel 8 SixDet37M [1, 3, 5, 6, 7, 8, 9, 10] 3))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 8 SixDet37M [1, 2, 5, 6, 7, 8, 9, 10] 3)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 1, 0, 0)) (detFuel 8 SixDet37M [1, 2, 3, 5, 6, 7, 8, 10] 3))) ([])))) = SixDet37S2_1_2_3_5_6_7_8_9_10Val
  rw [SixDet37S3_2_3_5_6_7_8_9_10, SixDet37S3_1_3_5_6_7_8_9_10, SixDet37S3_1_2_5_6_7_8_9_10, SixDet37S3_1_2_3_5_6_7_8_10]
  all_goals decide +kernel

def typedRow516 : LPoly := [(-1,(0,-1,0,0,0,0))]
def typedRow517 : LPoly := [(-20,(0,-1,0,0,0,0)),(1,(0,0,0,0,-1,0))]
def typedRow518 : LPoly := [(-162,(0,-1,0,0,0,0)),(17,(0,0,0,0,-1,0))]
def typedRow519 : LPoly := [(-1,(-1,-1,0,0,0,0)),(-1,(0,-1,-1,0,0,0)),(-1,(0,-1,-1,0,0,1)),(-687,(0,-1,0,0,0,0)),(-1,(0,-1,1,0,0,-1)),(-1,(0,-1,1,0,0,0)),(112,(0,0,0,0,-1,0)),(-1,(1,-1,0,0,0,0)),(1,(1,0,0,-1,-1,0))]
def typedRow520 : LPoly := [(-11,(-1,-1,0,0,0,0)),(1,(-1,0,0,0,-1,0)),(-10,(0,-1,-1,0,0,0)),(-11,(0,-1,-1,0,0,1)),(-1644,(0,-1,0,0,0,0)),(-11,(0,-1,1,0,0,-1)),(-10,(0,-1,1,0,0,0)),(1,(0,0,-1,0,-1,0)),(1,(0,0,-1,0,-1,1)),(363,(0,0,0,0,-1,0)),(1,(0,0,1,0,-1,-1)),(1,(0,0,1,0,-1,0)),(-11,(1,-1,0,0,0,0)),(10,(1,0,0,-1,-1,0)),(1,(1,0,0,0,-1,0))]
def typedRow521 : LPoly := [(-1,(-1,-1,-1,0,0,0)),(-42,(-1,-1,0,0,0,0)),(8,(-1,0,0,0,-1,0)),(-36,(0,-1,-1,0,0,0)),(-43,(0,-1,-1,0,0,1)),(-1,(0,-1,0,0,0,-1)),(-2227,(0,-1,0,0,0,0)),(-1,(0,-1,0,0,0,1)),(-43,(0,-1,1,0,0,-1)),(-36,(0,-1,1,0,0,0)),(7,(0,0,-1,0,-1,0)),(9,(0,0,-1,0,-1,1)),(1,(0,0,0,-1,-1,0)),(605,(0,0,0,0,-1,0)),(9,(0,0,1,0,-1,-1)),(7,(0,0,1,0,-1,0)),(-42,(1,-1,0,0,0,0)),(-1,(1,-1,1,0,0,0)),(1,(1,0,-1,-1,-1,0)),(36,(1,0,0,-1,-1,0))]
def typedRow522 : LPoly := [(8,(1,0,0,0,-1,0)),(1,(1,0,1,-1,-1,-1))]
def typedRow523 : LPoly := (typedRow521++typedRow522)
def typedRow524 : LPoly := [(-6,(-1,-1,-1,0,0,0)),(-1,(-1,-1,-1,0,0,1)),(-67,(-1,-1,0,0,0,0)),(-1,(-1,-1,1,0,0,-1)),(1,(-1,0,-1,0,-1,0)),(19,(-1,0,0,0,-1,0)),(-56,(0,-1,-1,0,0,0)),(-73,(0,-1,-1,0,0,1)),(-6,(0,-1,0,0,0,-1)),(-1621,(0,-1,0,0,0,0)),(-6,(0,-1,0,0,0,1)),(-73,(0,-1,1,0,0,-1)),(-56,(0,-1,1,0,0,0)),(-1,(0,0,-1,-1,-1,0)),(15,(0,0,-1,0,-1,0)),(25,(0,0,-1,0,-1,1)),(5,(0,0,0,-1,-1,0)),(1,(0,0,0,0,-1,-1)),(493,(0,0,0,0,-1,0)),(1,(0,0,0,0,-1,1))]
def typedRow525 : LPoly := [(25,(0,0,1,0,-1,-1)),(15,(0,0,1,0,-1,0)),(-1,(1,-1,-1,0,0,1)),(-67,(1,-1,0,0,0,0)),(-1,(1,-1,1,0,0,-1)),(-6,(1,-1,1,0,0,0)),(5,(1,0,-1,-1,-1,0)),(-1,(1,0,0,-1,-1,-1)),(56,(1,0,0,-1,-1,0)),(19,(1,0,0,0,-1,0)),(6,(1,0,1,-1,-1,-1)),(1,(1,0,1,0,-1,0))]
def typedRow526 : LPoly := (typedRow524++typedRow525)
def typedRow527 : LPoly := [(-10,(-1,-1,-1,0,0,0)),(-3,(-1,-1,-1,0,0,1)),(-1,(-1,-1,0,0,0,-1)),(-42,(-1,-1,0,0,0,0)),(-3,(-1,-1,1,0,0,-1)),(3,(-1,0,-1,0,-1,0)),(1,(-1,0,-1,0,-1,1)),(14,(-1,0,0,0,-1,0)),(1,(-1,0,1,0,-1,-1)),(-36,(0,-1,-1,0,0,0)),(-52,(0,-1,-1,0,0,1)),(-10,(0,-1,0,0,0,-1)),(-557,(0,-1,0,0,0,0)),(-10,(0,-1,0,0,0,1)),(-52,(0,-1,1,0,0,-1)),(-36,(0,-1,1,0,0,0)),(-2,(0,0,-1,-1,-1,0)),(10,(0,0,-1,0,-1,0)),(23,(0,0,-1,0,-1,1)),(1,(0,0,0,-1,-1,-1))]
def typedRow528 : LPoly := [(6,(0,0,0,-1,-1,0)),(4,(0,0,0,0,-1,-1)),(170,(0,0,0,0,-1,0)),(4,(0,0,0,0,-1,1)),(1,(0,0,1,-1,-1,-1)),(23,(0,0,1,0,-1,-1)),(10,(0,0,1,0,-1,0)),(-3,(1,-1,-1,0,0,1)),(-42,(1,-1,0,0,0,0)),(-1,(1,-1,0,0,0,1)),(-3,(1,-1,1,0,0,-1)),(-10,(1,-1,1,0,0,0)),(7,(1,0,-1,-1,-1,0)),(1,(1,0,-1,0,-1,1)),(-3,(1,0,0,-1,-1,-1)),(35,(1,0,0,-1,-1,0)),(14,(1,0,0,0,-1,0)),(10,(1,0,1,-1,-1,-1)),(1,(1,0,1,0,-1,-1)),(3,(1,0,1,0,-1,0))]
def typedRow529 : LPoly := (typedRow527++typedRow528)
def typedRow530 : LPoly := [(-4,(-1,-1,-1,0,0,0)),(-2,(-1,-1,-1,0,0,1)),(-2,(-1,-1,0,0,0,-1)),(-7,(-1,-1,0,0,0,0)),(-2,(-1,-1,1,0,0,-1)),(1,(-1,0,-1,0,-1,0)),(1,(-1,0,-1,0,-1,1)),(1,(-1,0,0,0,-1,-1)),(2,(-1,0,0,0,-1,0)),(1,(-1,0,1,0,-1,-1)),(-8,(0,-1,-1,0,0,0)),(-12,(0,-1,-1,0,0,1)),(-4,(0,-1,0,0,0,-1)),(-65,(0,-1,0,0,0,0)),(-4,(0,-1,0,0,0,1)),(-12,(0,-1,1,0,0,-1)),(-8,(0,-1,1,0,0,0)),(2,(0,0,-1,0,-1,0)),(6,(0,0,-1,0,-1,1)),(1,(0,0,0,-1,-1,-1))]
def typedRow531 : LPoly := [(1,(0,0,0,-1,-1,0)),(2,(0,0,0,0,-1,-1)),(17,(0,0,0,0,-1,0)),(2,(0,0,0,0,-1,1)),(1,(0,0,1,-1,-1,-1)),(6,(0,0,1,0,-1,-1)),(2,(0,0,1,0,-1,0)),(-2,(1,-1,-1,0,0,1)),(-7,(1,-1,0,0,0,0)),(-2,(1,-1,0,0,0,1)),(-2,(1,-1,1,0,0,-1)),(-4,(1,-1,1,0,0,0)),(2,(1,0,-1,-1,-1,0)),(1,(1,0,-1,0,-1,1)),(-1,(1,0,0,-1,-1,-1)),(6,(1,0,0,-1,-1,0)),(2,(1,0,0,0,-1,0)),(1,(1,0,0,0,-1,1)),(4,(1,0,1,-1,-1,-1)),(1,(1,0,1,0,-1,-1))]
def typedRow532 : LPoly := [(1,(1,0,1,0,-1,0))]
def typedRow533 : LPoly := (typedRow530++(typedRow531++typedRow532))
def SixDet37S2_1_2_4_5_6_7_8_9_10Val : UPoly := [(1,typedRow516),(2,typedRow517),(3,typedRow518),(4,typedRow519),(5,typedRow520),(6,typedRow523),(7,typedRow526),(8,typedRow529),(9,typedRow533)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet37S2_1_2_4_5_6_7_8_9_10 : detFuel 9 SixDet37M [1, 2, 4, 5, 6, 7, 8, 9, 10] 2 = SixDet37S2_1_2_4_5_6_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, -1, 0)) (detFuel 8 SixDet37M [2, 4, 5, 6, 7, 8, 9, 10] 3)) (addUP (negUP (mulEntry (Entry.diag 2) (detFuel 8 SixDet37M [1, 4, 5, 6, 7, 8, 9, 10] 3))) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 1, 0, 0)) (detFuel 8 SixDet37M [1, 2, 4, 5, 6, 7, 8, 10] 3))) ([]))) = SixDet37S2_1_2_4_5_6_7_8_9_10Val
  rw [SixDet37S3_2_4_5_6_7_8_9_10, SixDet37S3_1_4_5_6_7_8_9_10, SixDet37S3_1_2_4_5_6_7_8_10]
  all_goals decide +kernel

def typedRow534 : LPoly := [(1,(0,0,0,0,-1,0))]
def typedRow535 : LPoly := [(-1,(0,-1,0,0,0,0)),(21,(0,0,0,0,-1,0))]
def typedRow536 : LPoly := [(-17,(0,-1,0,0,0,0)),(178,(0,0,0,0,-1,0))]
def typedRow537 : LPoly := [(-1,(-1,-1,0,1,0,0)),(1,(-1,0,0,0,-1,0)),(1,(-1,0,0,1,-1,0)),(-112,(0,-1,0,0,0,0)),(1,(0,0,-1,0,-1,0)),(1,(0,0,-1,0,-1,1)),(786,(0,0,0,0,-1,0)),(1,(0,0,1,0,-1,-1)),(1,(0,0,1,0,-1,0)),(1,(1,0,0,-1,-1,0)),(1,(1,0,0,0,-1,0))]
def typedRow538 : LPoly := [(-1,(-1,-1,0,0,0,0)),(-10,(-1,-1,0,1,0,0)),(11,(-1,0,0,0,-1,0)),(10,(-1,0,0,1,-1,0)),(-1,(0,-1,-1,0,0,0)),(-1,(0,-1,-1,0,0,1)),(-363,(0,-1,0,0,0,0)),(-1,(0,-1,1,0,0,-1)),(-1,(0,-1,1,0,0,0)),(11,(0,0,-1,0,-1,0)),(12,(0,0,-1,0,-1,1)),(1945,(0,0,0,0,-1,0)),(12,(0,0,1,0,-1,-1)),(11,(0,0,1,0,-1,0)),(-1,(1,-1,0,0,0,0)),(10,(1,0,0,-1,-1,0)),(11,(1,0,0,0,-1,0))]
def typedRow539 : LPoly := [(-1,(-1,-1,-1,1,0,1)),(-8,(-1,-1,0,0,0,0)),(-36,(-1,-1,0,1,0,0)),(-1,(-1,-1,1,1,0,0)),(1,(-1,0,-1,0,-1,0)),(1,(-1,0,-1,1,-1,1)),(42,(-1,0,0,0,-1,0)),(36,(-1,0,0,1,-1,0)),(1,(-1,0,1,1,-1,0)),(-7,(0,-1,-1,0,0,0)),(-9,(0,-1,-1,0,0,1)),(-605,(0,-1,0,0,0,0)),(-1,(0,-1,0,1,0,0)),(-9,(0,-1,1,0,0,-1)),(-7,(0,-1,1,0,0,0)),(43,(0,0,-1,0,-1,0)),(50,(0,0,-1,0,-1,1)),(1,(0,0,0,-1,-1,0)),(1,(0,0,0,0,-1,-1)),(2698,(0,0,0,0,-1,0))]
def typedRow540 : LPoly := [(1,(0,0,0,0,-1,1)),(1,(0,0,0,1,-1,0)),(50,(0,0,1,0,-1,-1)),(43,(0,0,1,0,-1,0)),(-8,(1,-1,0,0,0,0)),(1,(1,0,-1,-1,-1,0)),(36,(1,0,0,-1,-1,0)),(42,(1,0,0,0,-1,0)),(1,(1,0,1,-1,-1,-1)),(1,(1,0,1,0,-1,0))]
def typedRow541 : LPoly := (typedRow539++typedRow540)
def typedRow542 : LPoly := [(-1,(-1,-1,-1,0,0,0)),(-6,(-1,-1,-1,1,0,1)),(-19,(-1,-1,0,0,0,0)),(-56,(-1,-1,0,1,0,0)),(1,(-1,-1,0,1,0,1)),(-5,(-1,-1,1,1,0,0)),(6,(-1,0,-1,0,-1,0)),(1,(-1,0,-1,0,-1,1)),(6,(-1,0,-1,1,-1,1)),(67,(-1,0,0,0,-1,0)),(56,(-1,0,0,1,-1,0)),(-1,(-1,0,0,1,-1,1)),(1,(-1,0,1,0,-1,-1)),(5,(-1,0,1,1,-1,0)),(-15,(0,-1,-1,0,0,0)),(-25,(0,-1,-1,0,0,1)),(-1,(0,-1,0,0,0,-1)),(-493,(0,-1,0,0,0,0)),(-1,(0,-1,0,0,0,1)),(-5,(0,-1,0,1,0,0))]
def typedRow543 : LPoly := [(-25,(0,-1,1,0,0,-1)),(-15,(0,-1,1,0,0,0)),(1,(0,-1,1,1,0,0)),(-1,(0,0,-1,-1,-1,0)),(72,(0,0,-1,0,-1,0)),(87,(0,0,-1,0,-1,1)),(5,(0,0,0,-1,-1,0)),(7,(0,0,0,0,-1,-1)),(1983,(0,0,0,0,-1,0)),(7,(0,0,0,0,-1,1)),(5,(0,0,0,1,-1,0)),(87,(0,0,1,0,-1,-1)),(72,(0,0,1,0,-1,0)),(-1,(0,0,1,1,-1,0)),(-19,(1,-1,0,0,0,0)),(-1,(1,-1,1,0,0,0)),(5,(1,0,-1,-1,-1,0)),(1,(1,0,-1,0,-1,1)),(-1,(1,0,0,-1,-1,-1)),(56,(1,0,0,-1,-1,0))]
def typedRow544 : LPoly := [(67,(1,0,0,0,-1,0)),(6,(1,0,1,-1,-1,-1)),(1,(1,0,1,0,-1,-1)),(6,(1,0,1,0,-1,0))]
def typedRow545 : LPoly := (typedRow542++(typedRow543++typedRow544))
def typedRow546 : LPoly := [(-3,(-1,-1,-1,0,0,0)),(-1,(-1,-1,-1,0,0,1)),(-10,(-1,-1,-1,1,0,1)),(-14,(-1,-1,0,0,0,0)),(-35,(-1,-1,0,1,0,0)),(3,(-1,-1,0,1,0,1)),(-1,(-1,-1,1,0,0,-1)),(-7,(-1,-1,1,1,0,0)),(10,(-1,0,-1,0,-1,0)),(3,(-1,0,-1,0,-1,1)),(10,(-1,0,-1,1,-1,1)),(1,(-1,0,0,0,-1,-1)),(42,(-1,0,0,0,-1,0)),(35,(-1,0,0,1,-1,0)),(-3,(-1,0,0,1,-1,1)),(3,(-1,0,1,0,-1,-1)),(7,(-1,0,1,1,-1,0)),(-10,(0,-1,-1,0,0,0)),(-23,(0,-1,-1,0,0,1)),(-1,(0,-1,-1,1,0,1))]
def typedRow547 : LPoly := [(-4,(0,-1,0,0,0,-1)),(-170,(0,-1,0,0,0,0)),(-4,(0,-1,0,0,0,1)),(-6,(0,-1,0,1,0,0)),(-1,(0,-1,0,1,0,1)),(-23,(0,-1,1,0,0,-1)),(-10,(0,-1,1,0,0,0)),(2,(0,-1,1,1,0,0)),(-2,(0,0,-1,-1,-1,0)),(49,(0,0,-1,0,-1,0)),(60,(0,0,-1,0,-1,1)),(1,(0,0,-1,1,-1,1)),(1,(0,0,0,-1,-1,-1)),(6,(0,0,0,-1,-1,0)),(13,(0,0,0,0,-1,-1)),(676,(0,0,0,0,-1,0)),(13,(0,0,0,0,-1,1)),(6,(0,0,0,1,-1,0)),(1,(0,0,0,1,-1,1)),(1,(0,0,1,-1,-1,-1))]
def typedRow548 : LPoly := [(60,(0,0,1,0,-1,-1)),(49,(0,0,1,0,-1,0)),(-2,(0,0,1,1,-1,0)),(-1,(1,-1,-1,0,0,1)),(-14,(1,-1,0,0,0,0)),(-1,(1,-1,1,0,0,-1)),(-3,(1,-1,1,0,0,0)),(7,(1,0,-1,-1,-1,0)),(3,(1,0,-1,0,-1,1)),(-3,(1,0,0,-1,-1,-1)),(35,(1,0,0,-1,-1,0)),(42,(1,0,0,0,-1,0)),(1,(1,0,0,0,-1,1)),(10,(1,0,1,-1,-1,-1)),(3,(1,0,1,0,-1,-1)),(10,(1,0,1,0,-1,0))]
def typedRow549 : LPoly := (typedRow546++(typedRow547++typedRow548))
def typedRow550 : LPoly := [(-1,(-1,-1,-1,0,0,0)),(-1,(-1,-1,-1,0,0,1)),(-4,(-1,-1,-1,1,0,1)),(-1,(-1,-1,0,0,0,-1)),(-2,(-1,-1,0,0,0,0)),(-6,(-1,-1,0,1,0,0)),(1,(-1,-1,0,1,0,1)),(-1,(-1,-1,1,0,0,-1)),(-2,(-1,-1,1,1,0,0)),(4,(-1,0,-1,0,-1,0)),(2,(-1,0,-1,0,-1,1)),(4,(-1,0,-1,1,-1,1)),(2,(-1,0,0,0,-1,-1)),(7,(-1,0,0,0,-1,0)),(6,(-1,0,0,1,-1,0)),(-1,(-1,0,0,1,-1,1)),(2,(-1,0,1,0,-1,-1)),(2,(-1,0,1,1,-1,0)),(-2,(0,-1,-1,0,0,0)),(-6,(0,-1,-1,0,0,1))]
def typedRow551 : LPoly := [(-1,(0,-1,-1,1,0,1)),(-2,(0,-1,0,0,0,-1)),(-17,(0,-1,0,0,0,0)),(-2,(0,-1,0,0,0,1)),(-1,(0,-1,0,1,0,0)),(-1,(0,-1,0,1,0,1)),(-6,(0,-1,1,0,0,-1)),(-2,(0,-1,1,0,0,0)),(11,(0,0,-1,0,-1,0)),(13,(0,0,-1,0,-1,1)),(1,(0,0,-1,1,-1,1)),(1,(0,0,0,-1,-1,-1)),(1,(0,0,0,-1,-1,0)),(5,(0,0,0,0,-1,-1)),(77,(0,0,0,0,-1,0)),(5,(0,0,0,0,-1,1)),(1,(0,0,0,1,-1,0)),(1,(0,0,0,1,-1,1)),(1,(0,0,1,-1,-1,-1)),(13,(0,0,1,0,-1,-1))]
def typedRow552 : LPoly := [(11,(0,0,1,0,-1,0)),(-1,(1,-1,-1,0,0,1)),(-2,(1,-1,0,0,0,0)),(-1,(1,-1,0,0,0,1)),(-1,(1,-1,1,0,0,-1)),(-1,(1,-1,1,0,0,0)),(2,(1,0,-1,-1,-1,0)),(2,(1,0,-1,0,-1,1)),(-1,(1,0,0,-1,-1,-1)),(6,(1,0,0,-1,-1,0)),(7,(1,0,0,0,-1,0)),(2,(1,0,0,0,-1,1)),(4,(1,0,1,-1,-1,-1)),(2,(1,0,1,0,-1,-1)),(4,(1,0,1,0,-1,0))]
def typedRow553 : LPoly := (typedRow550++(typedRow551++typedRow552))
def SixDet37S2_1_3_4_5_6_7_8_9_10Val : UPoly := [(1,typedRow534),(2,typedRow535),(3,typedRow536),(4,typedRow537),(5,typedRow538),(6,typedRow541),(7,typedRow545),(8,typedRow549),(9,typedRow553)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet37S2_1_3_4_5_6_7_8_9_10 : detFuel 9 SixDet37M [1, 3, 4, 5, 6, 7, 8, 9, 10] 2 = SixDet37S2_1_3_4_5_6_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, -1, 0)) (detFuel 8 SixDet37M [3, 4, 5, 6, 7, 8, 9, 10] 3)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 8 SixDet37M [1, 4, 5, 6, 7, 8, 9, 10] 3))) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 1, 0, 0)) (detFuel 8 SixDet37M [1, 3, 4, 5, 6, 7, 8, 10] 3))) ([]))) = SixDet37S2_1_3_4_5_6_7_8_9_10Val
  rw [SixDet37S3_3_4_5_6_7_8_9_10, SixDet37S3_1_4_5_6_7_8_9_10, SixDet37S3_1_3_4_5_6_7_8_10]
  all_goals decide +kernel

def typedRow554 : LPoly := [(1,(0,0,0,0,0,0))]
def typedRow555 : LPoly := [(23,(0,0,0,0,0,0))]
def typedRow556 : LPoly := [(218,(0,0,0,0,0,0))]
def typedRow557 : LPoly := [(1,(-1,0,0,0,0,0)),(1,(-1,0,0,1,0,0)),(1,(0,0,-1,0,0,0)),(1,(0,0,-1,0,0,1)),(1108,(0,0,0,0,0,0)),(1,(0,0,1,0,0,-1)),(1,(0,0,1,0,0,0)),(1,(1,0,0,-1,0,0)),(1,(1,0,0,0,0,0))]
def typedRow558 : LPoly := [(13,(-1,0,0,0,0,0)),(11,(-1,0,0,1,0,0)),(13,(0,0,-1,0,0,0)),(14,(0,0,-1,0,0,1)),(3292,(0,0,0,0,0,0)),(14,(0,0,1,0,0,-1)),(13,(0,0,1,0,0,0)),(11,(1,0,0,-1,0,0)),(13,(1,0,0,0,0,0))]
def typedRow559 : LPoly := [(1,(-1,0,-1,0,0,0)),(1,(-1,0,-1,1,0,1)),(62,(-1,0,0,0,0,0)),(46,(-1,0,0,1,0,0)),(1,(-1,0,1,1,0,0)),(63,(0,0,-1,0,0,0)),(73,(0,0,-1,0,0,1)),(1,(0,0,0,-1,0,0)),(1,(0,0,0,0,0,-1)),(5849,(0,0,0,0,0,0)),(1,(0,0,0,0,0,1)),(1,(0,0,0,1,0,0)),(73,(0,0,1,0,0,-1)),(63,(0,0,1,0,0,0)),(1,(1,0,-1,-1,0,0)),(46,(1,0,0,-1,0,0)),(62,(1,0,0,0,0,0)),(1,(1,0,1,-1,0,-1)),(1,(1,0,1,0,0,0))]
def typedRow560 : LPoly := [(8,(-1,0,-1,0,0,0)),(1,(-1,0,-1,0,0,1)),(7,(-1,0,-1,1,0,1)),(136,(-1,0,0,0,0,0)),(92,(-1,0,0,1,0,0)),(-1,(-1,0,0,1,0,1)),(1,(-1,0,1,0,0,-1)),(6,(-1,0,1,1,0,0)),(-1,(0,0,-1,-1,0,0)),(143,(0,0,-1,0,0,0)),(178,(0,0,-1,0,0,1)),(6,(0,0,0,-1,0,0)),(9,(0,0,0,0,0,-1)),(6108,(0,0,0,0,0,0)),(9,(0,0,0,0,0,1)),(6,(0,0,0,1,0,0)),(178,(0,0,1,0,0,-1)),(143,(0,0,1,0,0,0)),(-1,(0,0,1,1,0,0)),(6,(1,0,-1,-1,0,0))]
def typedRow561 : LPoly := [(1,(1,0,-1,0,0,1)),(-1,(1,0,0,-1,0,-1)),(92,(1,0,0,-1,0,0)),(136,(1,0,0,0,0,0)),(7,(1,0,1,-1,0,-1)),(1,(1,0,1,0,0,-1)),(8,(1,0,1,0,0,0))]
def typedRow562 : LPoly := (typedRow560++typedRow561)
def typedRow563 : LPoly := [(20,(-1,0,-1,0,0,0)),(5,(-1,0,-1,0,0,1)),(16,(-1,0,-1,1,0,1)),(1,(-1,0,0,0,0,-1)),(142,(-1,0,0,0,0,0)),(91,(-1,0,0,1,0,0)),(-4,(-1,0,0,1,0,1)),(5,(-1,0,1,0,0,-1)),(12,(-1,0,1,1,0,0)),(-3,(0,0,-1,-1,0,0)),(157,(0,0,-1,0,0,0)),(209,(0,0,-1,0,0,1)),(1,(0,0,-1,1,0,1)),(1,(0,0,0,-1,0,-1)),(11,(0,0,0,-1,0,0)),(26,(0,0,0,0,0,-1)),(3533,(0,0,0,0,0,0)),(26,(0,0,0,0,0,1)),(11,(0,0,0,1,0,0)),(1,(0,0,0,1,0,1))]
def typedRow564 : LPoly := [(1,(0,0,1,-1,0,-1)),(209,(0,0,1,0,0,-1)),(157,(0,0,1,0,0,0)),(-3,(0,0,1,1,0,0)),(12,(1,0,-1,-1,0,0)),(5,(1,0,-1,0,0,1)),(-4,(1,0,0,-1,0,-1)),(91,(1,0,0,-1,0,0)),(142,(1,0,0,0,0,0)),(1,(1,0,0,0,0,1)),(16,(1,0,1,-1,0,-1)),(5,(1,0,1,0,0,-1)),(20,(1,0,1,0,0,0))]
def typedRow565 : LPoly := (typedRow563++typedRow564)
def typedRow566 : LPoly := [(18,(-1,0,-1,0,0,0)),(7,(-1,0,-1,0,0,1)),(14,(-1,0,-1,1,0,1)),(4,(-1,0,0,0,0,-1)),(65,(-1,0,0,0,0,0)),(41,(-1,0,0,1,0,0)),(-4,(-1,0,0,1,0,1)),(7,(-1,0,1,0,0,-1)),(9,(-1,0,1,1,0,0)),(-2,(0,0,-1,-1,0,0)),(78,(0,0,-1,0,0,0)),(110,(0,0,-1,0,0,1)),(2,(0,0,-1,1,0,1)),(2,(0,0,0,-1,0,-1)),(7,(0,0,0,-1,0,0)),(27,(0,0,0,0,0,-1)),(992,(0,0,0,0,0,0)),(27,(0,0,0,0,0,1)),(7,(0,0,0,1,0,0)),(2,(0,0,0,1,0,1))]
def typedRow567 : LPoly := [(2,(0,0,1,-1,0,-1)),(110,(0,0,1,0,0,-1)),(78,(0,0,1,0,0,0)),(-2,(0,0,1,1,0,0)),(9,(1,0,-1,-1,0,0)),(7,(1,0,-1,0,0,1)),(-4,(1,0,0,-1,0,-1)),(41,(1,0,0,-1,0,0)),(65,(1,0,0,0,0,0)),(4,(1,0,0,0,0,1)),(14,(1,0,1,-1,0,-1)),(7,(1,0,1,0,0,-1)),(18,(1,0,1,0,0,0))]
def typedRow568 : LPoly := (typedRow566++typedRow567)
def typedRow569 : LPoly := [(5,(-1,0,-1,0,0,0)),(3,(-1,0,-1,0,0,1)),(4,(-1,0,-1,1,0,1)),(3,(-1,0,0,0,0,-1)),(9,(-1,0,0,0,0,0)),(6,(-1,0,0,1,0,0)),(-1,(-1,0,0,1,0,1)),(3,(-1,0,1,0,0,-1)),(2,(-1,0,1,1,0,0)),(14,(0,0,-1,0,0,0)),(20,(0,0,-1,0,0,1)),(1,(0,0,-1,1,0,1)),(1,(0,0,0,-1,0,-1)),(1,(0,0,0,-1,0,0)),(8,(0,0,0,0,0,-1)),(97,(0,0,0,0,0,0)),(8,(0,0,0,0,0,1)),(1,(0,0,0,1,0,0)),(1,(0,0,0,1,0,1)),(1,(0,0,1,-1,0,-1))]
def typedRow570 : LPoly := [(20,(0,0,1,0,0,-1)),(14,(0,0,1,0,0,0)),(2,(1,0,-1,-1,0,0)),(3,(1,0,-1,0,0,1)),(-1,(1,0,0,-1,0,-1)),(6,(1,0,0,-1,0,0)),(9,(1,0,0,0,0,0)),(3,(1,0,0,0,0,1)),(4,(1,0,1,-1,0,-1)),(3,(1,0,1,0,0,-1)),(5,(1,0,1,0,0,0))]
def typedRow571 : LPoly := (typedRow569++typedRow570)
def SixDet37S2_2_3_4_5_6_7_8_9_10Val : UPoly := [(0,typedRow554),(1,typedRow555),(2,typedRow556),(3,typedRow557),(4,typedRow558),(5,typedRow559),(6,typedRow562),(7,typedRow565),(8,typedRow568),(9,typedRow571)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet37S2_2_3_4_5_6_7_8_9_10 : detFuel 9 SixDet37M [2, 3, 4, 5, 6, 7, 8, 9, 10] 2 = SixDet37S2_2_3_4_5_6_7_8_9_10Val := by
  change addUP (mulEntry (Entry.diag 2) (detFuel 8 SixDet37M [3, 4, 5, 6, 7, 8, 9, 10] 3)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 8 SixDet37M [2, 4, 5, 6, 7, 8, 9, 10] 3))) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 1, 0, 0)) (detFuel 8 SixDet37M [2, 3, 4, 5, 6, 7, 8, 10] 3))) ([]))) = SixDet37S2_2_3_4_5_6_7_8_9_10Val
  rw [SixDet37S3_3_4_5_6_7_8_9_10, SixDet37S3_2_4_5_6_7_8_9_10, SixDet37S3_2_3_4_5_6_7_8_10]
  all_goals decide +kernel

def typedRow572 : LPoly := [(-1,(0,0,0,0,0,0))]
def typedRow573 : LPoly := [(1,(0,-1,0,0,0,0)),(-22,(0,0,0,0,0,0))]
def typedRow574 : LPoly := [(17,(0,-1,0,0,0,0)),(-199,(0,0,0,0,0,0))]
def typedRow575 : LPoly := [(1,(-1,-1,0,0,0,0)),(-1,(-1,0,0,1,0,0)),(114,(0,-1,0,0,0,0)),(-1,(0,-1,0,0,1,0)),(-1,(0,0,-1,0,0,0)),(-1,(0,0,-1,0,0,1)),(1,(0,0,0,0,-1,0)),(-962,(0,0,0,0,0,0)),(-1,(0,0,1,0,0,-1)),(-1,(0,0,1,0,0,0)),(-1,(0,1,0,0,-1,0)),(1,(1,-1,0,-1,0,0)),(-1,(1,0,0,-1,0,0))]
def typedRow576 : LPoly := [(12,(-1,-1,0,0,0,0)),(-11,(-1,0,0,1,0,0)),(1,(0,-1,-1,0,0,0)),(1,(0,-1,-1,0,0,1)),(-1,(0,-1,0,-1,0,0)),(387,(0,-1,0,0,0,0)),(-14,(0,-1,0,0,1,0)),(1,(0,-1,1,0,0,-1)),(1,(0,-1,1,0,0,0)),(-12,(0,0,-1,0,0,0)),(-13,(0,0,-1,0,0,1)),(13,(0,0,0,0,-1,0)),(-2704,(0,0,0,0,0,0)),(-13,(0,0,1,0,0,-1)),(-12,(0,0,1,0,0,0)),(-14,(0,1,0,0,-1,0)),(10,(1,-1,0,-1,0,0)),(-1,(1,0,0,-1,-1,0)),(-11,(1,0,0,-1,0,0))]
def typedRow577 : LPoly := [(1,(-1,-1,-1,0,0,0)),(52,(-1,-1,0,0,0,0)),(-1,(-1,-1,0,1,1,0)),(-1,(-1,0,-1,1,0,1)),(1,(-1,0,0,0,-1,0)),(-46,(-1,0,0,1,0,0)),(-1,(-1,0,1,1,0,0)),(1,(0,-1,-1,-1,0,0)),(8,(0,-1,-1,0,0,0)),(8,(0,-1,-1,0,0,1)),(-7,(0,-1,0,-1,0,0)),(709,(0,-1,0,0,0,0)),(-72,(0,-1,0,0,1,0)),(8,(0,-1,1,0,0,-1)),(8,(0,-1,1,0,0,0)),(-53,(0,0,-1,0,0,0)),(-63,(0,0,-1,0,0,1)),(1,(0,0,0,-1,-1,0)),(61,(0,0,0,0,-1,0)),(-1,(0,0,0,0,0,-1))]
def typedRow578 : LPoly := [(-4504,(0,0,0,0,0,0)),(-1,(0,0,0,0,0,1)),(-63,(0,0,1,0,0,-1)),(-53,(0,0,1,0,0,0)),(-72,(0,1,0,0,-1,0)),(1,(1,-1,-1,-1,0,0)),(37,(1,-1,0,-1,0,0)),(1,(1,-1,1,-1,0,-1)),(-1,(1,0,-1,-1,0,0)),(-8,(1,0,0,-1,-1,0)),(-46,(1,0,0,-1,0,0)),(-1,(1,0,1,-1,0,-1)),(-1,(1,1,0,-1,-1,0))]
def typedRow579 : LPoly := (typedRow577++typedRow578)
def typedRow580 : LPoly := [(7,(-1,-1,-1,0,0,0)),(1,(-1,-1,-1,0,0,1)),(100,(-1,-1,0,0,0,0)),(-8,(-1,-1,0,1,1,0)),(1,(-1,-1,1,0,0,-1)),(-7,(-1,0,-1,1,0,1)),(8,(-1,0,0,0,-1,0)),(-91,(-1,0,0,1,0,0)),(1,(-1,0,0,1,0,1)),(-6,(-1,0,1,1,0,0)),(5,(0,-1,-1,-1,0,0)),(22,(0,-1,-1,0,0,0)),(21,(0,-1,-1,0,0,1)),(-1,(0,-1,-1,0,1,0)),(-1,(0,-1,-1,0,1,1)),(-1,(0,-1,0,-1,0,-1)),(-16,(0,-1,0,-1,0,0)),(1,(0,-1,0,0,0,-1)),(692,(0,-1,0,0,0,0)),(1,(0,-1,0,0,0,1))]
def typedRow581 : LPoly := [(-170,(0,-1,0,0,1,0)),(-1,(0,-1,1,-1,0,-1)),(21,(0,-1,1,0,0,-1)),(22,(0,-1,1,0,0,0)),(-1,(0,-1,1,0,1,-1)),(-1,(0,-1,1,0,1,0)),(-1,(0,0,-1,-1,-1,0)),(1,(0,0,-1,0,-1,0)),(1,(0,0,-1,0,-1,1)),(-109,(0,0,-1,0,0,0)),(-142,(0,0,-1,0,0,1)),(6,(0,0,0,-1,-1,0)),(127,(0,0,0,0,-1,0)),(-8,(0,0,0,0,0,-1)),(-4340,(0,0,0,0,0,0)),(-8,(0,0,0,0,0,1)),(1,(0,0,1,0,-1,-1)),(1,(0,0,1,0,-1,0)),(-142,(0,0,1,0,0,-1)),(-109,(0,0,1,0,0,0))]
def typedRow582 : LPoly := [(-1,(0,1,-1,0,-1,0)),(-1,(0,1,-1,0,-1,1)),(-170,(0,1,0,0,-1,0)),(-1,(0,1,1,0,-1,-1)),(-1,(0,1,1,0,-1,0)),(5,(1,-1,-1,-1,0,0)),(-1,(1,-1,0,-1,0,-1)),(62,(1,-1,0,-1,0,0)),(6,(1,-1,1,-1,0,-1)),(-1,(1,0,-1,-1,-1,0)),(-6,(1,0,-1,-1,0,0)),(-21,(1,0,0,-1,-1,0)),(1,(1,0,0,-1,0,-1)),(-91,(1,0,0,-1,0,0)),(-1,(1,0,1,-1,-1,-1)),(-7,(1,0,1,-1,0,-1)),(-8,(1,1,0,-1,-1,0))]
def typedRow583 : LPoly := (typedRow580++(typedRow581++typedRow582))
def typedRow584 : LPoly := [(15,(-1,-1,-1,0,0,0)),(4,(-1,-1,-1,0,0,1)),(-1,(-1,-1,-1,1,1,1)),(1,(-1,-1,0,0,0,-1)),(84,(-1,-1,0,0,0,0)),(-21,(-1,-1,0,1,1,0)),(4,(-1,-1,1,0,0,-1)),(-1,(-1,-1,1,1,1,0)),(1,(-1,0,-1,0,-1,0)),(-16,(-1,0,-1,1,0,1)),(19,(-1,0,0,0,-1,0)),(-86,(-1,0,0,1,0,0)),(4,(-1,0,0,1,0,1)),(-12,(-1,0,1,1,0,0)),(8,(0,-1,-1,-1,0,0)),(25,(0,-1,-1,0,0,0)),(21,(0,-1,-1,0,0,1)),(-4,(0,-1,-1,0,1,0)),(-6,(0,-1,-1,0,1,1)),(-4,(0,-1,0,-1,0,-1))]
def typedRow585 : LPoly := [(-13,(0,-1,0,-1,0,0)),(4,(0,-1,0,0,0,-1)),(333,(0,-1,0,0,0,0)),(4,(0,-1,0,0,0,1)),(-188,(0,-1,0,0,1,0)),(-3,(0,-1,1,-1,0,-1)),(21,(0,-1,1,0,0,-1)),(25,(0,-1,1,0,0,0)),(-6,(0,-1,1,0,1,-1)),(-4,(0,-1,1,0,1,0)),(-4,(0,0,-1,-1,-1,0)),(4,(0,0,-1,0,-1,0)),(5,(0,0,-1,0,-1,1)),(-108,(0,0,-1,0,0,0)),(-153,(0,0,-1,0,0,1)),(1,(0,0,0,-1,-1,-1)),(11,(0,0,0,-1,-1,0)),(116,(0,0,0,0,-1,0)),(-20,(0,0,0,0,0,-1)),(-2253,(0,0,0,0,0,0))]
def typedRow586 : LPoly := [(-20,(0,0,0,0,0,1)),(1,(0,0,1,-1,-1,-1)),(5,(0,0,1,0,-1,-1)),(4,(0,0,1,0,-1,0)),(-153,(0,0,1,0,0,-1)),(-108,(0,0,1,0,0,0)),(-4,(0,1,-1,0,-1,0)),(-6,(0,1,-1,0,-1,1)),(-188,(0,1,0,0,-1,0)),(-6,(0,1,1,0,-1,-1)),(-4,(0,1,1,0,-1,0)),(8,(1,-1,-1,-1,0,0)),(-3,(1,-1,0,-1,0,-1)),(45,(1,-1,0,-1,0,0)),(11,(1,-1,1,-1,0,-1)),(-3,(1,0,-1,-1,-1,0)),(-12,(1,0,-1,-1,0,0)),(1,(1,0,0,-1,-1,-1)),(-20,(1,0,0,-1,-1,0)),(4,(1,0,0,-1,0,-1))]
def typedRow587 : LPoly := [(-86,(1,0,0,-1,0,0)),(-4,(1,0,1,-1,-1,-1)),(-16,(1,0,1,-1,0,-1)),(-1,(1,1,-1,-1,-1,0)),(-21,(1,1,0,-1,-1,0)),(-1,(1,1,1,-1,-1,-1))]
def typedRow588 : LPoly := ((typedRow584++typedRow585)++(typedRow586++typedRow587))
def typedRow589 : LPoly := [(10,(-1,-1,-1,0,0,0)),(4,(-1,-1,-1,0,0,1)),(-4,(-1,-1,-1,1,1,1)),(3,(-1,-1,0,0,0,-1)),(26,(-1,-1,0,0,0,0)),(-20,(-1,-1,0,1,1,0)),(1,(-1,-1,0,1,1,1)),(4,(-1,-1,1,0,0,-1)),(-3,(-1,-1,1,1,1,0)),(3,(-1,0,-1,0,-1,0)),(1,(-1,0,-1,0,-1,1)),(-13,(-1,0,-1,1,0,1)),(14,(-1,0,0,0,-1,0)),(-35,(-1,0,0,1,0,0)),(4,(-1,0,0,1,0,1)),(1,(-1,0,1,0,-1,-1)),(-9,(-1,0,1,1,0,0)),(4,(0,-1,-1,-1,0,0)),(11,(0,-1,-1,0,0,0)),(8,(0,-1,-1,0,0,1))]
def typedRow590 : LPoly := [(-4,(0,-1,-1,0,1,0)),(-9,(0,-1,-1,0,1,1)),(-4,(0,-1,0,-1,0,-1)),(-2,(0,-1,0,-1,0,0)),(4,(0,-1,0,0,0,-1)),(65,(0,-1,0,0,0,0)),(4,(0,-1,0,0,0,1)),(-1,(0,-1,0,0,1,-1)),(-88,(0,-1,0,0,1,0)),(-1,(0,-1,0,0,1,1)),(-2,(0,-1,1,-1,0,-1)),(8,(0,-1,1,0,0,-1)),(11,(0,-1,1,0,0,0)),(-9,(0,-1,1,0,1,-1)),(-4,(0,-1,1,0,1,0)),(-4,(0,0,-1,-1,-1,0)),(4,(0,0,-1,0,-1,0)),(5,(0,0,-1,0,-1,1)),(-48,(0,0,-1,0,0,0)),(-73,(0,0,-1,0,0,1))]
def typedRow591 : LPoly := [(3,(0,0,0,-1,-1,-1)),(7,(0,0,0,-1,-1,0)),(1,(0,0,0,0,-1,-1)),(40,(0,0,0,0,-1,0)),(1,(0,0,0,0,-1,1)),(-18,(0,0,0,0,0,-1)),(-540,(0,0,0,0,0,0)),(-18,(0,0,0,0,0,1)),(2,(0,0,1,-1,-1,-1)),(5,(0,0,1,0,-1,-1)),(4,(0,0,1,0,-1,0)),(-73,(0,0,1,0,0,-1)),(-48,(0,0,1,0,0,0)),(-4,(0,1,-1,0,-1,0)),(-9,(0,1,-1,0,-1,1)),(-1,(0,1,0,0,-1,-1)),(-88,(0,1,0,0,-1,0)),(-1,(0,1,0,0,-1,1)),(-9,(0,1,1,0,-1,-1)),(-4,(0,1,1,0,-1,0))]
def typedRow592 : LPoly := [(4,(1,-1,-1,-1,0,0)),(-2,(1,-1,0,-1,0,-1)),(10,(1,-1,0,-1,0,0)),(6,(1,-1,1,-1,0,-1)),(-2,(1,0,-1,-1,-1,0)),(-9,(1,0,-1,-1,0,0)),(1,(1,0,0,-1,-1,-1)),(-5,(1,0,0,-1,-1,0)),(4,(1,0,0,-1,0,-1)),(-35,(1,0,0,-1,0,0)),(-3,(1,0,1,-1,-1,-1)),(-13,(1,0,1,-1,0,-1)),(-3,(1,1,-1,-1,-1,0)),(1,(1,1,0,-1,-1,-1)),(-20,(1,1,0,-1,-1,0)),(-4,(1,1,1,-1,-1,-1))]
def typedRow593 : LPoly := ((typedRow589++typedRow590)++(typedRow591++typedRow592))
def typedRow594 : LPoly := [(1,(-1,-1,-1,0,0,0)),(1,(-1,-1,-1,0,0,1)),(-3,(-1,-1,-1,1,1,1)),(1,(-1,-1,0,0,0,-1)),(2,(-1,-1,0,0,0,0)),(-5,(-1,-1,0,1,1,0)),(1,(-1,-1,0,1,1,1)),(1,(-1,-1,1,0,0,-1)),(-2,(-1,-1,1,1,1,0)),(1,(-1,0,-1,0,-1,0)),(1,(-1,0,-1,0,-1,1)),(-3,(-1,0,-1,1,0,1)),(1,(-1,0,0,0,-1,-1)),(2,(-1,0,0,0,-1,0)),(-5,(-1,0,0,1,0,0)),(1,(-1,0,0,1,0,1)),(1,(-1,0,1,0,-1,-1)),(-2,(-1,0,1,1,0,0)),(1,(0,-1,-1,0,0,0)),(1,(0,-1,-1,0,0,1))]
def typedRow595 : LPoly := [(-1,(0,-1,-1,0,1,0)),(-4,(0,-1,-1,0,1,1)),(1,(0,-1,0,0,0,-1)),(3,(0,-1,0,0,0,0)),(1,(0,-1,0,0,0,1)),(-1,(0,-1,0,0,1,-1)),(-12,(0,-1,0,0,1,0)),(-1,(0,-1,0,0,1,1)),(1,(0,-1,1,0,0,-1)),(1,(0,-1,1,0,0,0)),(-4,(0,-1,1,0,1,-1)),(-1,(0,-1,1,0,1,0)),(1,(0,0,-1,0,-1,0)),(1,(0,0,-1,0,-1,1)),(-7,(0,0,-1,0,0,0)),(-11,(0,0,-1,0,0,1)),(1,(0,0,0,-1,-1,-1)),(1,(0,0,0,-1,-1,0)),(1,(0,0,0,0,-1,-1)),(3,(0,0,0,0,-1,0))]
def typedRow596 : LPoly := [(1,(0,0,0,0,-1,1)),(-5,(0,0,0,0,0,-1)),(-41,(0,0,0,0,0,0)),(-5,(0,0,0,0,0,1)),(1,(0,0,1,-1,-1,-1)),(1,(0,0,1,0,-1,-1)),(1,(0,0,1,0,-1,0)),(-11,(0,0,1,0,0,-1)),(-7,(0,0,1,0,0,0)),(-1,(0,1,-1,0,-1,0)),(-4,(0,1,-1,0,-1,1)),(-1,(0,1,0,0,-1,-1)),(-12,(0,1,0,0,-1,0)),(-1,(0,1,0,0,-1,1)),(-4,(0,1,1,0,-1,-1)),(-1,(0,1,1,0,-1,0)),(-2,(1,0,-1,-1,0,0)),(1,(1,0,0,-1,0,-1)),(-5,(1,0,0,-1,0,0)),(-3,(1,0,1,-1,0,-1))]
def typedRow597 : LPoly := [(-2,(1,1,-1,-1,-1,0)),(1,(1,1,0,-1,-1,-1)),(-5,(1,1,0,-1,-1,0)),(-3,(1,1,1,-1,-1,-1))]
def typedRow598 : LPoly := ((typedRow594++typedRow595)++(typedRow596++typedRow597))
def SixDet37S1_0_1_2_3_5_6_7_8_9_10Val : UPoly := [(1,typedRow572),(2,typedRow573),(3,typedRow574),(4,typedRow575),(5,typedRow576),(6,typedRow579),(7,typedRow583),(8,typedRow588),(9,typedRow593),(10,typedRow598)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet37S1_0_1_2_3_5_6_7_8_9_10 : detFuel 10 SixDet37M [0, 1, 2, 3, 5, 6, 7, 8, 9, 10] 1 = SixDet37S1_0_1_2_3_5_6_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 9 SixDet37M [1, 2, 3, 5, 6, 7, 8, 9, 10] 2)) (addUP (negUP (mulEntry (Entry.diag 2) (detFuel 9 SixDet37M [0, 2, 3, 5, 6, 7, 8, 9, 10] 2))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 1, 0)) (detFuel 9 SixDet37M [0, 1, 3, 5, 6, 7, 8, 9, 10] 2)) (addUP (negUP (mulEntry (Entry.off (0, 1, 0, 0, 0, 0)) (detFuel 9 SixDet37M [0, 1, 2, 5, 6, 7, 8, 9, 10] 2))) ([])))) = SixDet37S1_0_1_2_3_5_6_7_8_9_10Val
  rw [SixDet37S2_1_2_3_5_6_7_8_9_10, SixDet37S2_0_2_3_5_6_7_8_9_10, SixDet37S2_0_1_3_5_6_7_8_9_10, SixDet37S2_0_1_2_5_6_7_8_9_10]
  all_goals decide +kernel

def typedRow599 : LPoly := [(1,(0,-1,0,0,0,0))]
def typedRow600 : LPoly := [(21,(0,-1,0,0,0,0)),(-1,(0,0,0,0,0,0))]
def typedRow601 : LPoly := [(181,(0,-1,0,0,0,0)),(1,(0,0,0,0,-1,0)),(-18,(0,0,0,0,0,0))]
def typedRow602 : LPoly := [(1,(-1,-1,0,0,0,0)),(-1,(-1,0,0,1,0,0)),(1,(0,-1,-1,0,0,0)),(1,(0,-1,-1,0,0,1)),(831,(0,-1,0,0,0,0)),(1,(0,-1,1,0,0,-1)),(1,(0,-1,1,0,0,0)),(17,(0,0,0,0,-1,0)),(-130,(0,0,0,0,0,0)),(1,(1,-1,0,0,0,0)),(-1,(1,0,0,0,0,0))]
def typedRow603 : LPoly := [(12,(-1,-1,0,0,0,0)),(-11,(-1,0,0,1,0,0)),(11,(0,-1,-1,0,0,0)),(12,(0,-1,-1,0,0,1)),(2204,(0,-1,0,0,0,0)),(12,(0,-1,1,0,0,-1)),(11,(0,-1,1,0,0,0)),(-1,(0,0,-1,0,0,0)),(-1,(0,0,-1,0,0,1)),(112,(0,0,0,0,-1,0)),(-486,(0,0,0,0,0,0)),(1,(0,0,0,1,0,0)),(-1,(0,0,1,0,0,-1)),(-1,(0,0,1,0,0,0)),(12,(1,-1,0,0,0,0)),(1,(1,0,0,-1,-1,0)),(-13,(1,0,0,0,0,0))]
def typedRow604 : LPoly := [(1,(-1,-1,-1,0,0,0)),(52,(-1,-1,0,0,0,0)),(-1,(-1,-1,0,1,1,0)),(-1,(-1,0,-1,1,0,1)),(1,(-1,0,0,0,-1,0)),(-46,(-1,0,0,1,0,0)),(-1,(-1,0,1,1,0,0)),(45,(0,-1,-1,0,0,0)),(53,(0,-1,-1,0,0,1)),(1,(0,-1,0,0,0,-1)),(3423,(0,-1,0,0,0,0)),(1,(0,-1,0,0,0,1)),(53,(0,-1,1,0,0,-1)),(45,(0,-1,1,0,0,0)),(1,(0,0,-1,0,-1,0)),(1,(0,0,-1,0,-1,1)),(-9,(0,0,-1,0,0,0)),(-9,(0,0,-1,0,0,1)),(363,(0,0,0,0,-1,0)),(-1011,(0,0,0,0,0,0))]
def typedRow605 : LPoly := [(8,(0,0,0,1,0,0)),(1,(0,0,1,0,-1,-1)),(1,(0,0,1,0,-1,0)),(-9,(0,0,1,0,0,-1)),(-9,(0,0,1,0,0,0)),(-1,(0,0,1,1,0,0)),(52,(1,-1,0,0,0,0)),(1,(1,-1,1,0,0,0)),(10,(1,0,0,-1,-1,0)),(1,(1,0,0,0,-1,0)),(-63,(1,0,0,0,0,0)),(-1,(1,0,1,0,0,0))]
def typedRow606 : LPoly := (typedRow604++typedRow605)
def typedRow607 : LPoly := [(7,(-1,-1,-1,0,0,0)),(1,(-1,-1,-1,0,0,1)),(100,(-1,-1,0,0,0,0)),(-8,(-1,-1,0,1,1,0)),(1,(-1,-1,1,0,0,-1)),(-7,(-1,0,-1,1,0,1)),(8,(-1,0,0,0,-1,0)),(-91,(-1,0,0,1,0,0)),(1,(-1,0,0,1,0,1)),(-6,(-1,0,1,1,0,0)),(84,(0,-1,-1,0,0,0)),(107,(0,-1,-1,0,0,1)),(7,(0,-1,0,0,0,-1)),(3015,(0,-1,0,0,0,0)),(7,(0,-1,0,0,0,1)),(1,(0,-1,0,1,1,0)),(107,(0,-1,1,0,0,-1)),(84,(0,-1,1,0,0,0)),(7,(0,0,-1,0,-1,0)),(9,(0,0,-1,0,-1,1))]
def typedRow608 : LPoly := [(-29,(0,0,-1,0,0,0)),(-28,(0,0,-1,0,0,1)),(1,(0,0,-1,1,0,1)),(1,(0,0,0,-1,-1,0)),(605,(0,0,0,0,-1,0)),(-1,(0,0,0,0,0,-1)),(-1171,(0,0,0,0,0,0)),(-1,(0,0,0,0,0,1)),(22,(0,0,0,1,0,0)),(1,(0,0,0,1,0,1)),(9,(0,0,1,0,-1,-1)),(7,(0,0,1,0,-1,0)),(-28,(0,0,1,0,0,-1)),(-29,(0,0,1,0,0,0)),(-6,(0,0,1,1,0,0)),(1,(1,-1,-1,0,0,1)),(100,(1,-1,0,0,0,0)),(1,(1,-1,1,0,0,-1)),(7,(1,-1,1,0,0,0)),(1,(1,0,-1,-1,-1,0))]
def typedRow609 : LPoly := [(-1,(1,0,-1,0,0,1)),(36,(1,0,0,-1,-1,0)),(8,(1,0,0,0,-1,0)),(-142,(1,0,0,0,0,0)),(1,(1,0,1,-1,-1,-1)),(-1,(1,0,1,0,0,-1)),(-8,(1,0,1,0,0,0))]
def typedRow610 : LPoly := (typedRow607++(typedRow608++typedRow609))
def typedRow611 : LPoly := [(15,(-1,-1,-1,0,0,0)),(4,(-1,-1,-1,0,0,1)),(-1,(-1,-1,-1,1,1,1)),(1,(-1,-1,0,0,0,-1)),(84,(-1,-1,0,0,0,0)),(-21,(-1,-1,0,1,1,0)),(4,(-1,-1,1,0,0,-1)),(-1,(-1,-1,1,1,1,0)),(1,(-1,0,-1,0,-1,0)),(-16,(-1,0,-1,1,0,1)),(19,(-1,0,0,0,-1,0)),(-86,(-1,0,0,1,0,0)),(4,(-1,0,0,1,0,1)),(-12,(-1,0,1,1,0,0)),(71,(0,-1,-1,0,0,0)),(100,(0,-1,-1,0,0,1)),(15,(0,-1,0,0,0,-1)),(1389,(0,-1,0,0,0,0)),(15,(0,-1,0,0,0,1)),(5,(0,-1,0,1,1,0))]
def typedRow612 : LPoly := [(100,(0,-1,1,0,0,-1)),(71,(0,-1,1,0,0,0)),(-1,(0,-1,1,1,1,0)),(-1,(0,0,-1,-1,-1,0)),(15,(0,0,-1,0,-1,0)),(25,(0,0,-1,0,-1,1)),(-41,(0,0,-1,0,0,0)),(-36,(0,0,-1,0,0,1)),(4,(0,0,-1,1,0,1)),(5,(0,0,0,-1,-1,0)),(1,(0,0,0,0,-1,-1)),(493,(0,0,0,0,-1,0)),(1,(0,0,0,0,-1,1)),(-5,(0,0,0,0,0,-1)),(-715,(0,0,0,0,0,0)),(-5,(0,0,0,0,0,1)),(24,(0,0,0,1,0,0)),(5,(0,0,0,1,0,1)),(25,(0,0,1,0,-1,-1)),(15,(0,0,1,0,-1,0))]
def typedRow613 : LPoly := [(-36,(0,0,1,0,0,-1)),(-41,(0,0,1,0,0,0)),(-12,(0,0,1,1,0,0)),(4,(1,-1,-1,0,0,1)),(84,(1,-1,0,0,0,0)),(1,(1,-1,0,0,0,1)),(4,(1,-1,1,0,0,-1)),(15,(1,-1,1,0,0,0)),(5,(1,0,-1,-1,-1,0)),(-5,(1,0,-1,0,0,1)),(-1,(1,0,0,-1,-1,-1)),(56,(1,0,0,-1,-1,0)),(19,(1,0,0,0,-1,0)),(-151,(1,0,0,0,0,0)),(-1,(1,0,0,0,0,1)),(6,(1,0,1,-1,-1,-1)),(1,(1,0,1,0,-1,0)),(-5,(1,0,1,0,0,-1)),(-21,(1,0,1,0,0,0))]
def typedRow614 : LPoly := (typedRow611++(typedRow612++typedRow613))
def typedRow615 : LPoly := [(10,(-1,-1,-1,0,0,0)),(4,(-1,-1,-1,0,0,1)),(-4,(-1,-1,-1,1,1,1)),(3,(-1,-1,0,0,0,-1)),(26,(-1,-1,0,0,0,0)),(-20,(-1,-1,0,1,1,0)),(1,(-1,-1,0,1,1,1)),(4,(-1,-1,1,0,0,-1)),(-3,(-1,-1,1,1,1,0)),(3,(-1,0,-1,0,-1,0)),(1,(-1,0,-1,0,-1,1)),(-13,(-1,0,-1,1,0,1)),(14,(-1,0,0,0,-1,0)),(-35,(-1,0,0,1,0,0)),(4,(-1,0,0,1,0,1)),(1,(-1,0,1,0,-1,-1)),(-9,(-1,0,1,1,0,0)),(24,(0,-1,-1,0,0,0)),(41,(0,-1,-1,0,0,1)),(1,(0,-1,-1,1,1,1))]
def typedRow616 : LPoly := [(10,(0,-1,0,0,0,-1)),(283,(0,-1,0,0,0,0)),(10,(0,-1,0,0,0,1)),(6,(0,-1,0,1,1,0)),(1,(0,-1,0,1,1,1)),(41,(0,-1,1,0,0,-1)),(24,(0,-1,1,0,0,0)),(-3,(0,-1,1,1,1,0)),(-2,(0,0,-1,-1,-1,0)),(10,(0,0,-1,0,-1,0)),(23,(0,0,-1,0,-1,1)),(-25,(0,0,-1,0,0,0)),(-19,(0,0,-1,0,0,1)),(4,(0,0,-1,1,0,1)),(1,(0,0,0,-1,-1,-1)),(6,(0,0,0,-1,-1,0)),(4,(0,0,0,0,-1,-1)),(170,(0,0,0,0,-1,0)),(4,(0,0,0,0,-1,1)),(-7,(0,0,0,0,0,-1))]
def typedRow617 : LPoly := [(-199,(0,0,0,0,0,0)),(-7,(0,0,0,0,0,1)),(9,(0,0,0,1,0,0)),(7,(0,0,0,1,0,1)),(1,(0,0,1,-1,-1,-1)),(23,(0,0,1,0,-1,-1)),(10,(0,0,1,0,-1,0)),(-19,(0,0,1,0,0,-1)),(-25,(0,0,1,0,0,0)),(-9,(0,0,1,1,0,0)),(4,(1,-1,-1,0,0,1)),(26,(1,-1,0,0,0,0)),(3,(1,-1,0,0,0,1)),(4,(1,-1,1,0,0,-1)),(10,(1,-1,1,0,0,0)),(7,(1,0,-1,-1,-1,0)),(1,(1,0,-1,0,-1,1)),(-7,(1,0,-1,0,0,1)),(-3,(1,0,0,-1,-1,-1)),(35,(1,0,0,-1,-1,0))]
def typedRow618 : LPoly := [(14,(1,0,0,0,-1,0)),(-68,(1,0,0,0,0,0)),(-4,(1,0,0,0,0,1)),(10,(1,0,1,-1,-1,-1)),(1,(1,0,1,0,-1,-1)),(3,(1,0,1,0,-1,0)),(-7,(1,0,1,0,0,-1)),(-20,(1,0,1,0,0,0))]
def typedRow619 : LPoly := ((typedRow615++typedRow616)++(typedRow617++typedRow618))
def typedRow620 : LPoly := [(1,(-1,-1,-1,0,0,0)),(1,(-1,-1,-1,0,0,1)),(-3,(-1,-1,-1,1,1,1)),(1,(-1,-1,0,0,0,-1)),(2,(-1,-1,0,0,0,0)),(-5,(-1,-1,0,1,1,0)),(1,(-1,-1,0,1,1,1)),(1,(-1,-1,1,0,0,-1)),(-2,(-1,-1,1,1,1,0)),(1,(-1,0,-1,0,-1,0)),(1,(-1,0,-1,0,-1,1)),(-3,(-1,0,-1,1,0,1)),(1,(-1,0,0,0,-1,-1)),(2,(-1,0,0,0,-1,0)),(-5,(-1,0,0,1,0,0)),(1,(-1,0,0,1,0,1)),(1,(-1,0,1,0,-1,-1)),(-2,(-1,0,1,1,0,0)),(2,(0,-1,-1,0,0,0)),(6,(0,-1,-1,0,0,1))]
def typedRow621 : LPoly := [(1,(0,-1,-1,1,1,1)),(2,(0,-1,0,0,0,-1)),(17,(0,-1,0,0,0,0)),(2,(0,-1,0,0,0,1)),(1,(0,-1,0,1,1,0)),(2,(0,-1,0,1,1,1)),(6,(0,-1,1,0,0,-1)),(2,(0,-1,1,0,0,0)),(-2,(0,-1,1,1,1,0)),(2,(0,0,-1,0,-1,0)),(6,(0,0,-1,0,-1,1)),(-5,(0,0,-1,0,0,0)),(-3,(0,0,-1,0,0,1)),(1,(0,0,-1,1,0,1)),(1,(0,0,0,-1,-1,-1)),(1,(0,0,0,-1,-1,0)),(2,(0,0,0,0,-1,-1)),(17,(0,0,0,0,-1,0)),(2,(0,0,0,0,-1,1)),(-3,(0,0,0,0,0,-1))]
def typedRow622 : LPoly := [(-17,(0,0,0,0,0,0)),(-3,(0,0,0,0,0,1)),(1,(0,0,0,1,0,0)),(2,(0,0,0,1,0,1)),(1,(0,0,1,-1,-1,-1)),(6,(0,0,1,0,-1,-1)),(2,(0,0,1,0,-1,0)),(-3,(0,0,1,0,0,-1)),(-5,(0,0,1,0,0,0)),(-2,(0,0,1,1,0,0)),(1,(1,-1,-1,0,0,1)),(2,(1,-1,0,0,0,0)),(1,(1,-1,0,0,0,1)),(1,(1,-1,1,0,0,-1)),(1,(1,-1,1,0,0,0)),(2,(1,0,-1,-1,-1,0)),(1,(1,0,-1,0,-1,1)),(-3,(1,0,-1,0,0,1)),(-1,(1,0,0,-1,-1,-1)),(6,(1,0,0,-1,-1,0))]
def typedRow623 : LPoly := [(2,(1,0,0,0,-1,0)),(1,(1,0,0,0,-1,1)),(-9,(1,0,0,0,0,0)),(-3,(1,0,0,0,0,1)),(4,(1,0,1,-1,-1,-1)),(1,(1,0,1,0,-1,-1)),(1,(1,0,1,0,-1,0)),(-3,(1,0,1,0,0,-1)),(-5,(1,0,1,0,0,0))]
def typedRow624 : LPoly := ((typedRow620++typedRow621)++(typedRow622++typedRow623))
def SixDet37S1_0_1_2_4_5_6_7_8_9_10Val : UPoly := [(1,typedRow599),(2,typedRow600),(3,typedRow601),(4,typedRow602),(5,typedRow603),(6,typedRow606),(7,typedRow610),(8,typedRow614),(9,typedRow619),(10,typedRow624)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet37S1_0_1_2_4_5_6_7_8_9_10 : detFuel 10 SixDet37M [0, 1, 2, 4, 5, 6, 7, 8, 9, 10] 1 = SixDet37S1_0_1_2_4_5_6_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 9 SixDet37M [1, 2, 4, 5, 6, 7, 8, 9, 10] 2)) (addUP (negUP (mulEntry (Entry.diag 2) (detFuel 9 SixDet37M [0, 2, 4, 5, 6, 7, 8, 9, 10] 2))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 1, 0)) (detFuel 9 SixDet37M [0, 1, 4, 5, 6, 7, 8, 9, 10] 2)) ([]))) = SixDet37S1_0_1_2_4_5_6_7_8_9_10Val
  rw [SixDet37S2_1_2_4_5_6_7_8_9_10, SixDet37S2_0_2_4_5_6_7_8_9_10, SixDet37S2_0_1_4_5_6_7_8_9_10]
  all_goals decide +kernel

def typedRow625 : LPoly := [(1,(0,0,0,0,0,0))]
def typedRow626 : LPoly := [(22,(0,0,0,0,0,0))]
def typedRow627 : LPoly := [(1,(0,-1,0,0,1,0)),(198,(0,0,0,0,0,0)),(1,(0,1,0,0,0,0))]
def typedRow628 : LPoly := [(1,(-1,0,0,0,0,0)),(1,(-1,0,0,1,0,0)),(17,(0,-1,0,0,1,0)),(1,(0,0,-1,0,0,0)),(1,(0,0,-1,0,0,1)),(946,(0,0,0,0,0,0)),(-1,(0,0,0,0,1,0)),(1,(0,0,1,0,0,-1)),(1,(0,0,1,0,0,0)),(16,(0,1,0,0,0,0)),(1,(1,0,0,-1,0,0)),(1,(1,0,0,0,0,0))]
def typedRow629 : LPoly := [(1,(-1,-1,0,1,1,0)),(12,(-1,0,0,0,0,0)),(11,(-1,0,0,1,0,0)),(1,(-1,0,0,1,1,0)),(1,(-1,1,0,1,0,0)),(112,(0,-1,0,0,1,0)),(12,(0,0,-1,0,0,0)),(13,(0,0,-1,0,0,1)),(2605,(0,0,0,0,0,0)),(-13,(0,0,0,0,1,0)),(13,(0,0,1,0,0,-1)),(12,(0,0,1,0,0,0)),(99,(0,1,0,0,0,0)),(11,(1,0,0,-1,0,0)),(12,(1,0,0,0,0,0)),(1,(1,1,0,0,0,0))]
def typedRow630 : LPoly := [(1,(-1,-1,0,0,1,0)),(10,(-1,-1,0,1,1,0)),(1,(-1,0,-1,0,0,0)),(1,(-1,0,-1,1,0,1)),(51,(-1,0,0,0,0,0)),(46,(-1,0,0,1,0,0)),(9,(-1,0,0,1,1,0)),(1,(-1,0,1,1,0,0)),(9,(-1,1,0,1,0,0)),(1,(0,-1,-1,0,1,0)),(1,(0,-1,-1,0,1,1)),(363,(0,-1,0,0,1,0)),(1,(0,-1,1,0,1,-1)),(1,(0,-1,1,0,1,0)),(53,(0,0,-1,0,0,0)),(62,(0,0,-1,0,0,1)),(1,(0,0,0,-1,0,0)),(1,(0,0,0,0,0,-1)),(4205,(0,0,0,0,0,0)),(1,(0,0,0,0,0,1))]
def typedRow631 : LPoly := [(-61,(0,0,0,0,1,0)),(1,(0,0,0,1,0,0)),(-1,(0,0,0,1,1,0)),(62,(0,0,1,0,0,-1)),(53,(0,0,1,0,0,0)),(1,(0,1,-1,0,0,0)),(1,(0,1,-1,0,0,1)),(302,(0,1,0,0,0,0)),(-1,(0,1,0,1,0,0)),(1,(0,1,1,0,0,-1)),(1,(0,1,1,0,0,0)),(1,(1,-1,0,0,1,0)),(1,(1,0,-1,-1,0,0)),(46,(1,0,0,-1,0,0)),(51,(1,0,0,0,0,0)),(-1,(1,0,0,0,1,0)),(1,(1,0,1,-1,0,-1)),(1,(1,0,1,0,0,0)),(11,(1,1,0,0,0,0))]
def typedRow632 : LPoly := (typedRow630++typedRow631)
def typedRow633 : LPoly := [(1,(-1,-1,-1,1,1,1)),(8,(-1,-1,0,0,1,0)),(36,(-1,-1,0,1,1,0)),(1,(-1,-1,1,1,1,0)),(7,(-1,0,-1,0,0,0)),(1,(-1,0,-1,0,0,1)),(7,(-1,0,-1,1,0,1)),(1,(-1,0,-1,1,1,1)),(94,(-1,0,0,0,0,0)),(92,(-1,0,0,1,0,0)),(-1,(-1,0,0,1,0,1)),(29,(-1,0,0,1,1,0)),(1,(-1,0,1,0,0,-1)),(6,(-1,0,1,1,0,0)),(1,(-1,0,1,1,1,0)),(1,(-1,1,-1,1,0,1)),(29,(-1,1,0,1,0,0)),(1,(-1,1,1,1,0,0)),(7,(0,-1,-1,0,1,0)),(9,(0,-1,-1,0,1,1))]
def typedRow634 : LPoly := [(605,(0,-1,0,0,1,0)),(1,(0,-1,0,1,1,0)),(9,(0,-1,1,0,1,-1)),(7,(0,-1,1,0,1,0)),(-1,(0,0,-1,-1,0,0)),(107,(0,0,-1,0,0,0)),(135,(0,0,-1,0,0,1)),(-1,(0,0,-1,0,1,0)),(-1,(0,0,-1,0,1,1)),(6,(0,0,0,-1,0,0)),(8,(0,0,0,0,0,-1)),(3881,(0,0,0,0,0,0)),(8,(0,0,0,0,0,1)),(-127,(0,0,0,0,1,0)),(6,(0,0,0,1,0,0)),(-7,(0,0,0,1,1,0)),(135,(0,0,1,0,0,-1)),(107,(0,0,1,0,0,0)),(-1,(0,0,1,0,1,-1)),(-1,(0,0,1,0,1,0))]
def typedRow635 : LPoly := [(-1,(0,0,1,1,0,0)),(1,(0,0,1,1,1,0)),(7,(0,1,-1,0,0,0)),(7,(0,1,-1,0,0,1)),(479,(0,1,0,0,0,0)),(-6,(0,1,0,1,0,0)),(7,(0,1,1,0,0,-1)),(7,(0,1,1,0,0,0)),(1,(0,1,1,1,0,0)),(8,(1,-1,0,0,1,0)),(6,(1,0,-1,-1,0,0)),(1,(1,0,-1,0,0,1)),(-1,(1,0,0,-1,0,-1)),(92,(1,0,0,-1,0,0)),(94,(1,0,0,0,0,0)),(-8,(1,0,0,0,1,0)),(7,(1,0,1,-1,0,-1)),(1,(1,0,1,0,0,-1)),(7,(1,0,1,0,0,0)),(42,(1,1,0,0,0,0))]
def typedRow636 : LPoly := [(1,(1,1,1,0,0,0))]
def typedRow637 : LPoly := ((typedRow633++typedRow634)++(typedRow635++typedRow636))
def typedRow638 : LPoly := [(1,(-1,-1,-1,0,1,0)),(6,(-1,-1,-1,1,1,1)),(19,(-1,-1,0,0,1,0)),(56,(-1,-1,0,1,1,0)),(-1,(-1,-1,0,1,1,1)),(5,(-1,-1,1,1,1,0)),(14,(-1,0,-1,0,0,0)),(4,(-1,0,-1,0,0,1)),(16,(-1,0,-1,1,0,1)),(5,(-1,0,-1,1,1,1)),(1,(-1,0,0,0,0,-1)),(75,(-1,0,0,0,0,0)),(91,(-1,0,0,1,0,0)),(-4,(-1,0,0,1,0,1)),(41,(-1,0,0,1,1,0)),(-1,(-1,0,0,1,1,1)),(4,(-1,0,1,0,0,-1)),(12,(-1,0,1,1,0,0)),(4,(-1,0,1,1,1,0)),(5,(-1,1,-1,1,0,1))]
def typedRow639 : LPoly := [(41,(-1,1,0,1,0,0)),(-1,(-1,1,0,1,0,1)),(4,(-1,1,1,1,0,0)),(15,(0,-1,-1,0,1,0)),(25,(0,-1,-1,0,1,1)),(1,(0,-1,0,0,1,-1)),(493,(0,-1,0,0,1,0)),(1,(0,-1,0,0,1,1)),(5,(0,-1,0,1,1,0)),(25,(0,-1,1,0,1,-1)),(15,(0,-1,1,0,1,0)),(-1,(0,-1,1,1,1,0)),(-3,(0,0,-1,-1,0,0)),(101,(0,0,-1,0,0,0)),(136,(0,0,-1,0,0,1)),(-4,(0,0,-1,0,1,0)),(-5,(0,0,-1,0,1,1)),(1,(0,0,-1,1,0,1)),(-1,(0,0,-1,1,1,1)),(1,(0,0,0,-1,0,-1))]
def typedRow640 : LPoly := [(11,(0,0,0,-1,0,0)),(20,(0,0,0,0,0,-1)),(1912,(0,0,0,0,0,0)),(20,(0,0,0,0,0,1)),(-116,(0,0,0,0,1,0)),(11,(0,0,0,1,0,0)),(1,(0,0,0,1,0,1)),(-16,(0,0,0,1,1,0)),(-1,(0,0,0,1,1,1)),(1,(0,0,1,-1,0,-1)),(136,(0,0,1,0,0,-1)),(101,(0,0,1,0,0,0)),(-5,(0,0,1,0,1,-1)),(-4,(0,0,1,0,1,0)),(-3,(0,0,1,1,0,0)),(5,(0,0,1,1,1,0)),(16,(0,1,-1,0,0,0)),(15,(0,1,-1,0,0,1)),(-1,(0,1,-1,1,0,1)),(1,(0,1,0,0,0,-1))]
def typedRow641 : LPoly := [(382,(0,1,0,0,0,0)),(1,(0,1,0,0,0,1)),(-11,(0,1,0,1,0,0)),(-1,(0,1,0,1,0,1)),(15,(0,1,1,0,0,-1)),(16,(0,1,1,0,0,0)),(4,(0,1,1,1,0,0)),(19,(1,-1,0,0,1,0)),(1,(1,-1,1,0,1,0)),(12,(1,0,-1,-1,0,0)),(4,(1,0,-1,0,0,1)),(-4,(1,0,0,-1,0,-1)),(91,(1,0,0,-1,0,0)),(75,(1,0,0,0,0,0)),(1,(1,0,0,0,0,1)),(-19,(1,0,0,0,1,0)),(16,(1,0,1,-1,0,-1)),(4,(1,0,1,0,0,-1)),(14,(1,0,1,0,0,0)),(-1,(1,0,1,0,1,0))]
def typedRow642 : LPoly := [(1,(1,1,-1,0,0,1)),(67,(1,1,0,0,0,0)),(1,(1,1,1,0,0,-1)),(6,(1,1,1,0,0,0))]
def typedRow643 : LPoly := ((typedRow638++typedRow639)++(typedRow640++(typedRow641++typedRow642)))
def typedRow644 : LPoly := [(3,(-1,-1,-1,0,1,0)),(1,(-1,-1,-1,0,1,1)),(10,(-1,-1,-1,1,1,1)),(14,(-1,-1,0,0,1,0)),(35,(-1,-1,0,1,1,0)),(-3,(-1,-1,0,1,1,1)),(1,(-1,-1,1,0,1,-1)),(7,(-1,-1,1,1,1,0)),(8,(-1,0,-1,0,0,0)),(4,(-1,0,-1,0,0,1)),(14,(-1,0,-1,1,0,1)),(7,(-1,0,-1,1,1,1)),(3,(-1,0,0,0,0,-1)),(23,(-1,0,0,0,0,0)),(41,(-1,0,0,1,0,0)),(-4,(-1,0,0,1,0,1)),(25,(-1,0,0,1,1,0)),(-2,(-1,0,0,1,1,1)),(4,(-1,0,1,0,0,-1)),(9,(-1,0,1,1,0,0))]
def typedRow645 : LPoly := [(5,(-1,0,1,1,1,0)),(7,(-1,1,-1,1,0,1)),(25,(-1,1,0,1,0,0)),(-2,(-1,1,0,1,0,1)),(5,(-1,1,1,1,0,0)),(10,(0,-1,-1,0,1,0)),(23,(0,-1,-1,0,1,1)),(1,(0,-1,-1,1,1,1)),(4,(0,-1,0,0,1,-1)),(170,(0,-1,0,0,1,0)),(4,(0,-1,0,0,1,1)),(6,(0,-1,0,1,1,0)),(1,(0,-1,0,1,1,1)),(23,(0,-1,1,0,1,-1)),(10,(0,-1,1,0,1,0)),(-2,(0,-1,1,1,1,0)),(-2,(0,0,-1,-1,0,0)),(42,(0,0,-1,0,0,0)),(58,(0,0,-1,0,0,1)),(-4,(0,0,-1,0,1,0))]
def typedRow646 : LPoly := [(-5,(0,0,-1,0,1,1)),(2,(0,0,-1,1,0,1)),(-3,(0,0,-1,1,1,1)),(2,(0,0,0,-1,0,-1)),(7,(0,0,0,-1,0,0)),(17,(0,0,0,0,0,-1)),(435,(0,0,0,0,0,0)),(17,(0,0,0,0,0,1)),(-1,(0,0,0,0,1,-1)),(-40,(0,0,0,0,1,0)),(-1,(0,0,0,0,1,1)),(7,(0,0,0,1,0,0)),(2,(0,0,0,1,0,1)),(-13,(0,0,0,1,1,0)),(-4,(0,0,0,1,1,1)),(2,(0,0,1,-1,0,-1)),(58,(0,0,1,0,0,-1)),(42,(0,0,1,0,0,0)),(-5,(0,0,1,0,1,-1)),(-4,(0,0,1,0,1,0))]
def typedRow647 : LPoly := [(-2,(0,0,1,1,0,0)),(7,(0,0,1,1,1,0)),(14,(0,1,-1,0,0,0)),(11,(0,1,-1,0,0,1)),(-2,(0,1,-1,1,0,1)),(3,(0,1,0,0,0,-1)),(134,(0,1,0,0,0,0)),(3,(0,1,0,0,0,1)),(-7,(0,1,0,1,0,0)),(-3,(0,1,0,1,0,1)),(11,(0,1,1,0,0,-1)),(14,(0,1,1,0,0,0)),(5,(0,1,1,1,0,0)),(1,(1,-1,-1,0,1,1)),(14,(1,-1,0,0,1,0)),(1,(1,-1,1,0,1,-1)),(3,(1,-1,1,0,1,0)),(9,(1,0,-1,-1,0,0)),(4,(1,0,-1,0,0,1)),(-1,(1,0,-1,0,1,1))]
def typedRow648 : LPoly := [(-4,(1,0,0,-1,0,-1)),(41,(1,0,0,-1,0,0)),(23,(1,0,0,0,0,0)),(3,(1,0,0,0,0,1)),(-14,(1,0,0,0,1,0)),(14,(1,0,1,-1,0,-1)),(4,(1,0,1,0,0,-1)),(8,(1,0,1,0,0,0)),(-1,(1,0,1,0,1,-1)),(-3,(1,0,1,0,1,0)),(3,(1,1,-1,0,0,1)),(42,(1,1,0,0,0,0)),(1,(1,1,0,0,0,1)),(3,(1,1,1,0,0,-1)),(10,(1,1,1,0,0,0))]
def typedRow649 : LPoly := ((typedRow644++typedRow645)++(typedRow646++(typedRow647++typedRow648)))
def typedRow650 : LPoly := [(1,(-1,-1,-1,0,1,0)),(1,(-1,-1,-1,0,1,1)),(4,(-1,-1,-1,1,1,1)),(1,(-1,-1,0,0,1,-1)),(2,(-1,-1,0,0,1,0)),(6,(-1,-1,0,1,1,0)),(-1,(-1,-1,0,1,1,1)),(1,(-1,-1,1,0,1,-1)),(2,(-1,-1,1,1,1,0)),(1,(-1,0,-1,0,0,0)),(1,(-1,0,-1,0,0,1)),(4,(-1,0,-1,1,0,1)),(3,(-1,0,-1,1,1,1)),(1,(-1,0,0,0,0,-1)),(2,(-1,0,0,0,0,0)),(6,(-1,0,0,1,0,0)),(-1,(-1,0,0,1,0,1)),(5,(-1,0,0,1,1,0)),(-1,(-1,0,0,1,1,1)),(1,(-1,0,1,0,0,-1))]
def typedRow651 : LPoly := [(2,(-1,0,1,1,0,0)),(2,(-1,0,1,1,1,0)),(3,(-1,1,-1,1,0,1)),(5,(-1,1,0,1,0,0)),(-1,(-1,1,0,1,0,1)),(2,(-1,1,1,1,0,0)),(2,(0,-1,-1,0,1,0)),(6,(0,-1,-1,0,1,1)),(1,(0,-1,-1,1,1,1)),(2,(0,-1,0,0,1,-1)),(17,(0,-1,0,0,1,0)),(2,(0,-1,0,0,1,1)),(1,(0,-1,0,1,1,0)),(1,(0,-1,0,1,1,1)),(6,(0,-1,1,0,1,-1)),(2,(0,-1,1,0,1,0)),(6,(0,0,-1,0,0,0)),(8,(0,0,-1,0,0,1)),(-1,(0,0,-1,0,1,0)),(-1,(0,0,-1,0,1,1))]
def typedRow652 : LPoly := [(1,(0,0,-1,1,0,1)),(-2,(0,0,-1,1,1,1)),(1,(0,0,0,-1,0,-1)),(1,(0,0,0,-1,0,0)),(4,(0,0,0,0,0,-1)),(32,(0,0,0,0,0,0)),(4,(0,0,0,0,0,1)),(-1,(0,0,0,0,1,-1)),(-3,(0,0,0,0,1,0)),(-1,(0,0,0,0,1,1)),(1,(0,0,0,1,0,0)),(1,(0,0,0,1,0,1)),(-2,(0,0,0,1,1,0)),(-3,(0,0,0,1,1,1)),(1,(0,0,1,-1,0,-1)),(8,(0,0,1,0,0,-1)),(6,(0,0,1,0,0,0)),(-1,(0,0,1,0,1,-1)),(-1,(0,0,1,0,1,0)),(2,(0,0,1,1,1,0))]
def typedRow653 : LPoly := [(4,(0,1,-1,0,0,0)),(2,(0,1,-1,0,0,1)),(-1,(0,1,-1,1,0,1)),(2,(0,1,0,0,0,-1)),(14,(0,1,0,0,0,0)),(2,(0,1,0,0,0,1)),(-1,(0,1,0,1,0,0)),(-2,(0,1,0,1,0,1)),(2,(0,1,1,0,0,-1)),(4,(0,1,1,0,0,0)),(2,(0,1,1,1,0,0)),(1,(1,-1,-1,0,1,1)),(2,(1,-1,0,0,1,0)),(1,(1,-1,0,0,1,1)),(1,(1,-1,1,0,1,-1)),(1,(1,-1,1,0,1,0)),(2,(1,0,-1,-1,0,0)),(1,(1,0,-1,0,0,1)),(-1,(1,0,-1,0,1,1)),(-1,(1,0,0,-1,0,-1))]
def typedRow654 : LPoly := [(6,(1,0,0,-1,0,0)),(2,(1,0,0,0,0,0)),(1,(1,0,0,0,0,1)),(-2,(1,0,0,0,1,0)),(-1,(1,0,0,0,1,1)),(4,(1,0,1,-1,0,-1)),(1,(1,0,1,0,0,-1)),(1,(1,0,1,0,0,0)),(-1,(1,0,1,0,1,-1)),(-1,(1,0,1,0,1,0)),(2,(1,1,-1,0,0,1)),(7,(1,1,0,0,0,0)),(2,(1,1,0,0,0,1)),(2,(1,1,1,0,0,-1)),(4,(1,1,1,0,0,0))]
def typedRow655 : LPoly := ((typedRow650++typedRow651)++(typedRow652++(typedRow653++typedRow654)))
def SixDet37S1_0_2_3_4_5_6_7_8_9_10Val : UPoly := [(1,typedRow625),(2,typedRow626),(3,typedRow627),(4,typedRow628),(5,typedRow629),(6,typedRow632),(7,typedRow637),(8,typedRow643),(9,typedRow649),(10,typedRow655)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet37S1_0_2_3_4_5_6_7_8_9_10 : detFuel 10 SixDet37M [0, 2, 3, 4, 5, 6, 7, 8, 9, 10] 1 = SixDet37S1_0_2_3_4_5_6_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 9 SixDet37M [2, 3, 4, 5, 6, 7, 8, 9, 10] 2)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 1, 0)) (detFuel 9 SixDet37M [0, 3, 4, 5, 6, 7, 8, 9, 10] 2))) (addUP (mulEntry (Entry.off (0, 1, 0, 0, 0, 0)) (detFuel 9 SixDet37M [0, 2, 4, 5, 6, 7, 8, 9, 10] 2)) ([]))) = SixDet37S1_0_2_3_4_5_6_7_8_9_10Val
  rw [SixDet37S2_2_3_4_5_6_7_8_9_10, SixDet37S2_0_3_4_5_6_7_8_9_10, SixDet37S2_0_2_4_5_6_7_8_9_10]
  all_goals decide +kernel

def typedRow656 : LPoly := [(1,(0,0,0,0,0,0))]
def typedRow657 : LPoly := [(25,(0,0,0,0,0,0))]
def typedRow658 : LPoly := [(262,(0,0,0,0,0,0))]
def typedRow659 : LPoly := [(1,(-1,0,0,0,0,0)),(1,(-1,0,0,1,0,0)),(1,(0,-1,0,0,1,0)),(1,(0,0,-1,0,0,0)),(1,(0,0,-1,0,0,1)),(1503,(0,0,0,0,0,0)),(1,(0,0,1,0,0,-1)),(1,(0,0,1,0,0,0)),(1,(0,1,0,0,-1,0)),(1,(1,0,0,-1,0,0)),(1,(1,0,0,0,0,0))]
def typedRow660 : LPoly := [(15,(-1,0,0,0,0,0)),(13,(-1,0,0,1,0,0)),(17,(0,-1,0,0,1,0)),(15,(0,0,-1,0,0,0)),(16,(0,0,-1,0,0,1)),(5168,(0,0,0,0,0,0)),(16,(0,0,1,0,0,-1)),(15,(0,0,1,0,0,0)),(17,(0,1,0,0,-1,0)),(13,(1,0,0,-1,0,0)),(15,(1,0,0,0,0,0))]
def typedRow661 : LPoly := [(1,(-1,-1,0,1,1,0)),(1,(-1,0,-1,0,0,0)),(1,(-1,0,-1,1,0,1)),(86,(-1,0,0,0,0,0)),(67,(-1,0,0,1,0,0)),(1,(-1,0,1,1,0,0)),(112,(0,-1,0,0,1,0)),(87,(0,0,-1,0,0,0)),(99,(0,0,-1,0,0,1)),(1,(0,0,0,-1,0,0)),(1,(0,0,0,0,0,-1)),(10960,(0,0,0,0,0,0)),(1,(0,0,0,0,0,1)),(1,(0,0,0,1,0,0)),(99,(0,0,1,0,0,-1)),(87,(0,0,1,0,0,0)),(112,(0,1,0,0,-1,0)),(1,(1,0,-1,-1,0,0)),(67,(1,0,0,-1,0,0)),(86,(1,0,0,0,0,0))]
def typedRow662 : LPoly := [(1,(1,0,1,-1,0,-1)),(1,(1,0,1,0,0,0)),(1,(1,1,0,-1,-1,0))]
def typedRow663 : LPoly := (typedRow661++typedRow662)
def typedRow664 : LPoly := [(1,(-1,-1,0,0,1,0)),(10,(-1,-1,0,1,1,0)),(10,(-1,0,-1,0,0,0)),(1,(-1,0,-1,0,0,1)),(9,(-1,0,-1,1,0,1)),(238,(-1,0,0,0,0,0)),(174,(-1,0,0,1,0,0)),(-1,(-1,0,0,1,0,1)),(1,(-1,0,1,0,0,-1)),(8,(-1,0,1,1,0,0)),(1,(-1,1,0,0,-1,0)),(1,(0,-1,-1,0,1,0)),(1,(0,-1,-1,0,1,1)),(363,(0,-1,0,0,1,0)),(1,(0,-1,1,0,1,-1)),(1,(0,-1,1,0,1,0)),(-1,(0,0,-1,-1,0,0)),(248,(0,0,-1,0,0,0)),(301,(0,0,-1,0,0,1)),(8,(0,0,0,-1,0,0))]
def typedRow665 : LPoly := [(11,(0,0,0,0,0,-1)),(14217,(0,0,0,0,0,0)),(11,(0,0,0,0,0,1)),(8,(0,0,0,1,0,0)),(301,(0,0,1,0,0,-1)),(248,(0,0,1,0,0,0)),(-1,(0,0,1,1,0,0)),(1,(0,1,-1,0,-1,0)),(1,(0,1,-1,0,-1,1)),(363,(0,1,0,0,-1,0)),(1,(0,1,1,0,-1,-1)),(1,(0,1,1,0,-1,0)),(1,(1,-1,0,0,1,0)),(8,(1,0,-1,-1,0,0)),(1,(1,0,-1,0,0,1)),(-1,(1,0,0,-1,0,-1)),(174,(1,0,0,-1,0,0)),(238,(1,0,0,0,0,0)),(9,(1,0,1,-1,0,-1)),(1,(1,0,1,0,0,-1))]
def typedRow666 : LPoly := [(10,(1,0,1,0,0,0)),(10,(1,1,0,-1,-1,0)),(1,(1,1,0,0,-1,0))]
def typedRow667 : LPoly := (typedRow664++(typedRow665++typedRow666))
def typedRow668 : LPoly := [(1,(-1,-1,-1,1,1,1)),(8,(-1,-1,0,0,1,0)),(36,(-1,-1,0,1,1,0)),(1,(-1,-1,1,1,1,0)),(34,(-1,0,-1,0,0,0)),(7,(-1,0,-1,0,0,1)),(29,(-1,0,-1,1,0,1)),(1,(-1,0,0,0,0,-1)),(330,(-1,0,0,0,0,0)),(239,(-1,0,0,1,0,0)),(-6,(-1,0,0,1,0,1)),(7,(-1,0,1,0,0,-1)),(23,(-1,0,1,1,0,0)),(8,(-1,1,0,0,-1,0)),(7,(0,-1,-1,0,1,0)),(9,(0,-1,-1,0,1,1)),(605,(0,-1,0,0,1,0)),(1,(0,-1,0,1,1,0)),(9,(0,-1,1,0,1,-1)),(7,(0,-1,1,0,1,0))]
def typedRow669 : LPoly := [(-5,(0,0,-1,-1,0,0)),(364,(0,0,-1,0,0,0)),(472,(0,0,-1,0,0,1)),(1,(0,0,-1,1,0,1)),(1,(0,0,0,-1,0,-1)),(22,(0,0,0,-1,0,0)),(42,(0,0,0,0,0,-1)),(10824,(0,0,0,0,0,0)),(42,(0,0,0,0,0,1)),(22,(0,0,0,1,0,0)),(1,(0,0,0,1,0,1)),(1,(0,0,1,-1,0,-1)),(472,(0,0,1,0,0,-1)),(364,(0,0,1,0,0,0)),(-5,(0,0,1,1,0,0)),(7,(0,1,-1,0,-1,0)),(9,(0,1,-1,0,-1,1)),(1,(0,1,0,-1,-1,0)),(605,(0,1,0,0,-1,0)),(9,(0,1,1,0,-1,-1))]
def typedRow670 : LPoly := [(7,(0,1,1,0,-1,0)),(8,(1,-1,0,0,1,0)),(23,(1,0,-1,-1,0,0)),(7,(1,0,-1,0,0,1)),(-6,(1,0,0,-1,0,-1)),(239,(1,0,0,-1,0,0)),(330,(1,0,0,0,0,0)),(1,(1,0,0,0,0,1)),(29,(1,0,1,-1,0,-1)),(7,(1,0,1,0,0,-1)),(34,(1,0,1,0,0,0)),(1,(1,1,-1,-1,-1,0)),(36,(1,1,0,-1,-1,0)),(8,(1,1,0,0,-1,0)),(1,(1,1,1,-1,-1,-1))]
def typedRow671 : LPoly := (typedRow668++(typedRow669++typedRow670))
def typedRow672 : LPoly := [(1,(-1,-1,-1,0,1,0)),(6,(-1,-1,-1,1,1,1)),(19,(-1,-1,0,0,1,0)),(56,(-1,-1,0,1,1,0)),(-1,(-1,-1,0,1,1,1)),(5,(-1,-1,1,1,1,0)),(46,(-1,0,-1,0,0,0)),(15,(-1,0,-1,0,0,1)),(40,(-1,0,-1,1,0,1)),(6,(-1,0,0,0,0,-1)),(215,(-1,0,0,0,0,0)),(167,(-1,0,0,1,0,0)),(-11,(-1,0,0,1,0,1)),(15,(-1,0,1,0,0,-1)),(28,(-1,0,1,1,0,0)),(1,(-1,1,-1,0,-1,0)),(19,(-1,1,0,0,-1,0)),(15,(0,-1,-1,0,1,0)),(25,(0,-1,-1,0,1,1)),(1,(0,-1,0,0,1,-1))]
def typedRow673 : LPoly := [(493,(0,-1,0,0,1,0)),(1,(0,-1,0,0,1,1)),(5,(0,-1,0,1,1,0)),(25,(0,-1,1,0,1,-1)),(15,(0,-1,1,0,1,0)),(-1,(0,-1,1,1,1,0)),(-7,(0,0,-1,-1,0,0)),(264,(0,0,-1,0,0,0)),(368,(0,0,-1,0,0,1)),(4,(0,0,-1,1,0,1)),(4,(0,0,0,-1,0,-1)),(24,(0,0,0,-1,0,0)),(66,(0,0,0,0,0,-1)),(4454,(0,0,0,0,0,0)),(66,(0,0,0,0,0,1)),(24,(0,0,0,1,0,0)),(4,(0,0,0,1,0,1)),(4,(0,0,1,-1,0,-1)),(368,(0,0,1,0,0,-1)),(264,(0,0,1,0,0,0))]
def typedRow674 : LPoly := [(-7,(0,0,1,1,0,0)),(-1,(0,1,-1,-1,-1,0)),(15,(0,1,-1,0,-1,0)),(25,(0,1,-1,0,-1,1)),(5,(0,1,0,-1,-1,0)),(1,(0,1,0,0,-1,-1)),(493,(0,1,0,0,-1,0)),(1,(0,1,0,0,-1,1)),(25,(0,1,1,0,-1,-1)),(15,(0,1,1,0,-1,0)),(19,(1,-1,0,0,1,0)),(1,(1,-1,1,0,1,0)),(28,(1,0,-1,-1,0,0)),(15,(1,0,-1,0,0,1)),(-11,(1,0,0,-1,0,-1)),(167,(1,0,0,-1,0,0)),(215,(1,0,0,0,0,0)),(6,(1,0,0,0,0,1)),(40,(1,0,1,-1,0,-1)),(15,(1,0,1,0,0,-1))]
def typedRow675 : LPoly := [(46,(1,0,1,0,0,0)),(5,(1,1,-1,-1,-1,0)),(-1,(1,1,0,-1,-1,-1)),(56,(1,1,0,-1,-1,0)),(19,(1,1,0,0,-1,0)),(6,(1,1,1,-1,-1,-1)),(1,(1,1,1,0,-1,0))]
def typedRow676 : LPoly := ((typedRow672++typedRow673)++(typedRow674++typedRow675))
def typedRow677 : LPoly := [(3,(-1,-1,-1,0,1,0)),(1,(-1,-1,-1,0,1,1)),(10,(-1,-1,-1,1,1,1)),(14,(-1,-1,0,0,1,0)),(35,(-1,-1,0,1,1,0)),(-3,(-1,-1,0,1,1,1)),(1,(-1,-1,1,0,1,-1)),(7,(-1,-1,1,1,1,0)),(21,(-1,0,-1,0,0,0)),(11,(-1,0,-1,0,0,1)),(22,(-1,0,-1,1,0,1)),(9,(-1,0,0,0,0,-1)),(55,(-1,0,0,0,0,0)),(53,(-1,0,0,1,0,0)),(-6,(-1,0,0,1,0,1)),(11,(-1,0,1,0,0,-1)),(13,(-1,0,1,1,0,0)),(3,(-1,1,-1,0,-1,0)),(1,(-1,1,-1,0,-1,1)),(14,(-1,1,0,0,-1,0))]
def typedRow678 : LPoly := [(1,(-1,1,1,0,-1,-1)),(10,(0,-1,-1,0,1,0)),(23,(0,-1,-1,0,1,1)),(1,(0,-1,-1,1,1,1)),(4,(0,-1,0,0,1,-1)),(170,(0,-1,0,0,1,0)),(4,(0,-1,0,0,1,1)),(6,(0,-1,0,1,1,0)),(1,(0,-1,0,1,1,1)),(23,(0,-1,1,0,1,-1)),(10,(0,-1,1,0,1,0)),(-2,(0,-1,1,1,1,0)),(-2,(0,0,-1,-1,0,0)),(85,(0,0,-1,0,0,0)),(128,(0,0,-1,0,0,1)),(4,(0,0,-1,1,0,1)),(4,(0,0,0,-1,0,-1)),(9,(0,0,0,-1,0,0)),(39,(0,0,0,0,0,-1)),(848,(0,0,0,0,0,0))]
def typedRow679 : LPoly := [(39,(0,0,0,0,0,1)),(9,(0,0,0,1,0,0)),(4,(0,0,0,1,0,1)),(4,(0,0,1,-1,0,-1)),(128,(0,0,1,0,0,-1)),(85,(0,0,1,0,0,0)),(-2,(0,0,1,1,0,0)),(-2,(0,1,-1,-1,-1,0)),(10,(0,1,-1,0,-1,0)),(23,(0,1,-1,0,-1,1)),(1,(0,1,0,-1,-1,-1)),(6,(0,1,0,-1,-1,0)),(4,(0,1,0,0,-1,-1)),(170,(0,1,0,0,-1,0)),(4,(0,1,0,0,-1,1)),(1,(0,1,1,-1,-1,-1)),(23,(0,1,1,0,-1,-1)),(10,(0,1,1,0,-1,0)),(1,(1,-1,-1,0,1,1)),(14,(1,-1,0,0,1,0))]
def typedRow680 : LPoly := [(1,(1,-1,1,0,1,-1)),(3,(1,-1,1,0,1,0)),(13,(1,0,-1,-1,0,0)),(11,(1,0,-1,0,0,1)),(-6,(1,0,0,-1,0,-1)),(53,(1,0,0,-1,0,0)),(55,(1,0,0,0,0,0)),(9,(1,0,0,0,0,1)),(22,(1,0,1,-1,0,-1)),(11,(1,0,1,0,0,-1)),(21,(1,0,1,0,0,0)),(7,(1,1,-1,-1,-1,0)),(1,(1,1,-1,0,-1,1)),(-3,(1,1,0,-1,-1,-1)),(35,(1,1,0,-1,-1,0)),(14,(1,1,0,0,-1,0)),(10,(1,1,1,-1,-1,-1)),(1,(1,1,1,0,-1,-1)),(3,(1,1,1,0,-1,0))]
def typedRow681 : LPoly := ((typedRow677++typedRow678)++(typedRow679++typedRow680))
def typedRow682 : LPoly := [(1,(-1,-1,-1,0,1,0)),(1,(-1,-1,-1,0,1,1)),(4,(-1,-1,-1,1,1,1)),(1,(-1,-1,0,0,1,-1)),(2,(-1,-1,0,0,1,0)),(6,(-1,-1,0,1,1,0)),(-1,(-1,-1,0,1,1,1)),(1,(-1,-1,1,0,1,-1)),(2,(-1,-1,1,1,1,0)),(2,(-1,0,-1,0,0,0)),(2,(-1,0,-1,0,0,1)),(4,(-1,0,-1,1,0,1)),(2,(-1,0,0,0,0,-1)),(4,(-1,0,0,0,0,0)),(6,(-1,0,0,1,0,0)),(-1,(-1,0,0,1,0,1)),(2,(-1,0,1,0,0,-1)),(2,(-1,0,1,1,0,0)),(1,(-1,1,-1,0,-1,0)),(1,(-1,1,-1,0,-1,1))]
def typedRow683 : LPoly := [(1,(-1,1,0,0,-1,-1)),(2,(-1,1,0,0,-1,0)),(1,(-1,1,1,0,-1,-1)),(2,(0,-1,-1,0,1,0)),(6,(0,-1,-1,0,1,1)),(1,(0,-1,-1,1,1,1)),(2,(0,-1,0,0,1,-1)),(17,(0,-1,0,0,1,0)),(2,(0,-1,0,0,1,1)),(1,(0,-1,0,1,1,0)),(1,(0,-1,0,1,1,1)),(6,(0,-1,1,0,1,-1)),(2,(0,-1,1,0,1,0)),(9,(0,0,-1,0,0,0)),(15,(0,0,-1,0,0,1)),(1,(0,0,-1,1,0,1)),(1,(0,0,0,-1,0,-1)),(1,(0,0,0,-1,0,0)),(7,(0,0,0,0,0,-1)),(52,(0,0,0,0,0,0))]
def typedRow684 : LPoly := [(7,(0,0,0,0,0,1)),(1,(0,0,0,1,0,0)),(1,(0,0,0,1,0,1)),(1,(0,0,1,-1,0,-1)),(15,(0,0,1,0,0,-1)),(9,(0,0,1,0,0,0)),(2,(0,1,-1,0,-1,0)),(6,(0,1,-1,0,-1,1)),(1,(0,1,0,-1,-1,-1)),(1,(0,1,0,-1,-1,0)),(2,(0,1,0,0,-1,-1)),(17,(0,1,0,0,-1,0)),(2,(0,1,0,0,-1,1)),(1,(0,1,1,-1,-1,-1)),(6,(0,1,1,0,-1,-1)),(2,(0,1,1,0,-1,0)),(1,(1,-1,-1,0,1,1)),(2,(1,-1,0,0,1,0)),(1,(1,-1,0,0,1,1)),(1,(1,-1,1,0,1,-1))]
def typedRow685 : LPoly := [(1,(1,-1,1,0,1,0)),(2,(1,0,-1,-1,0,0)),(2,(1,0,-1,0,0,1)),(-1,(1,0,0,-1,0,-1)),(6,(1,0,0,-1,0,0)),(4,(1,0,0,0,0,0)),(2,(1,0,0,0,0,1)),(4,(1,0,1,-1,0,-1)),(2,(1,0,1,0,0,-1)),(2,(1,0,1,0,0,0)),(2,(1,1,-1,-1,-1,0)),(1,(1,1,-1,0,-1,1)),(-1,(1,1,0,-1,-1,-1)),(6,(1,1,0,-1,-1,0)),(2,(1,1,0,0,-1,0)),(1,(1,1,0,0,-1,1)),(4,(1,1,1,-1,-1,-1)),(1,(1,1,1,0,-1,-1)),(1,(1,1,1,0,-1,0))]
def typedRow686 : LPoly := ((typedRow682++typedRow683)++(typedRow684++typedRow685))
def SixDet37S1_1_2_3_4_5_6_7_8_9_10Val : UPoly := [(0,typedRow656),(1,typedRow657),(2,typedRow658),(3,typedRow659),(4,typedRow660),(5,typedRow663),(6,typedRow667),(7,typedRow671),(8,typedRow676),(9,typedRow681),(10,typedRow686)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet37S1_1_2_3_4_5_6_7_8_9_10 : detFuel 10 SixDet37M [1, 2, 3, 4, 5, 6, 7, 8, 9, 10] 1 = SixDet37S1_1_2_3_4_5_6_7_8_9_10Val := by
  change addUP (mulEntry (Entry.diag 2) (detFuel 9 SixDet37M [2, 3, 4, 5, 6, 7, 8, 9, 10] 2)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 1, 0)) (detFuel 9 SixDet37M [1, 3, 4, 5, 6, 7, 8, 9, 10] 2))) (addUP (mulEntry (Entry.off (0, 1, 0, 0, 0, 0)) (detFuel 9 SixDet37M [1, 2, 4, 5, 6, 7, 8, 9, 10] 2)) ([]))) = SixDet37S1_1_2_3_4_5_6_7_8_9_10Val
  rw [SixDet37S2_2_3_4_5_6_7_8_9_10, SixDet37S2_1_3_4_5_6_7_8_9_10, SixDet37S2_1_2_4_5_6_7_8_9_10]
  all_goals decide +kernel

def typedRow687 : LPoly := [(1,(0,0,0,0,0,0))]
def typedRow688 : LPoly := [(27,(0,0,0,0,0,0))]
def typedRow689 : LPoly := [(312,(0,0,0,0,0,0))]
def typedRow690 : LPoly := [(1,(-1,0,0,0,0,0)),(1,(-1,0,0,1,0,0)),(1,(0,-1,0,0,1,0)),(1,(0,0,-1,0,0,0)),(1,(0,0,-1,0,0,1)),(2027,(0,0,0,0,0,0)),(1,(0,0,1,0,0,-1)),(1,(0,0,1,0,0,0)),(1,(0,1,0,0,-1,0)),(1,(1,0,0,-1,0,0)),(1,(1,0,0,0,0,0))]
def typedRow691 : LPoly := [(17,(-1,0,0,0,0,0)),(15,(-1,0,0,1,0,0)),(19,(0,-1,0,0,1,0)),(17,(0,0,-1,0,0,0)),(18,(0,0,-1,0,0,1)),(8174,(0,0,0,0,0,0)),(18,(0,0,1,0,0,-1)),(17,(0,0,1,0,0,0)),(19,(0,1,0,0,-1,0)),(15,(1,0,0,-1,0,0)),(17,(1,0,0,0,0,0))]
def typedRow692 : LPoly := [(1,(-1,-1,0,1,1,0)),(1,(-1,0,-1,0,0,0)),(1,(-1,0,-1,1,0,1)),(116,(-1,0,0,0,0,0)),(93,(-1,0,0,1,0,0)),(1,(-1,0,1,1,0,0)),(146,(0,-1,0,0,1,0)),(117,(0,0,-1,0,0,0)),(131,(0,0,-1,0,0,1)),(1,(0,0,0,-1,0,0)),(1,(0,0,0,0,0,-1)),(21296,(0,0,0,0,0,0)),(1,(0,0,0,0,0,1)),(1,(0,0,0,1,0,0)),(131,(0,0,1,0,0,-1)),(117,(0,0,1,0,0,0)),(146,(0,1,0,0,-1,0)),(1,(1,0,-1,-1,0,0)),(93,(1,0,0,-1,0,0)),(116,(1,0,0,0,0,0))]
def typedRow693 : LPoly := [(1,(1,0,1,-1,0,-1)),(1,(1,0,1,0,0,0)),(1,(1,1,0,-1,-1,0))]
def typedRow694 : LPoly := (typedRow692++typedRow693)
def typedRow695 : LPoly := [(1,(-1,-1,0,0,1,0)),(12,(-1,-1,0,1,1,0)),(12,(-1,0,-1,0,0,0)),(1,(-1,0,-1,0,0,1)),(11,(-1,0,-1,1,0,1)),(410,(-1,0,0,0,0,0)),(308,(-1,0,0,1,0,0)),(-1,(-1,0,0,1,0,1)),(1,(-1,0,1,0,0,-1)),(10,(-1,0,1,1,0,0)),(1,(-1,1,0,0,-1,0)),(1,(0,-1,-1,0,1,0)),(1,(0,-1,-1,0,1,1)),(587,(0,-1,0,0,1,0)),(1,(0,-1,1,0,1,-1)),(1,(0,-1,1,0,1,0)),(-1,(0,0,-1,-1,0,0)),(422,(0,0,-1,0,0,0)),(499,(0,0,-1,0,0,1)),(10,(0,0,0,-1,0,0))]
def typedRow696 : LPoly := [(13,(0,0,0,0,0,-1)),(36137,(0,0,0,0,0,0)),(13,(0,0,0,0,0,1)),(10,(0,0,0,1,0,0)),(499,(0,0,1,0,0,-1)),(422,(0,0,1,0,0,0)),(-1,(0,0,1,1,0,0)),(1,(0,1,-1,0,-1,0)),(1,(0,1,-1,0,-1,1)),(587,(0,1,0,0,-1,0)),(1,(0,1,1,0,-1,-1)),(1,(0,1,1,0,-1,0)),(1,(1,-1,0,0,1,0)),(10,(1,0,-1,-1,0,0)),(1,(1,0,-1,0,0,1)),(-1,(1,0,0,-1,0,-1)),(308,(1,0,0,-1,0,0)),(410,(1,0,0,0,0,0)),(11,(1,0,1,-1,0,-1)),(1,(1,0,1,0,0,-1))]
def typedRow697 : LPoly := [(12,(1,0,1,0,0,0)),(12,(1,1,0,-1,-1,0)),(1,(1,1,0,0,-1,0))]
def typedRow698 : LPoly := (typedRow695++(typedRow696++typedRow697))
def typedRow699 : LPoly := [(1,(-1,-1,-1,1,1,1)),(10,(-1,-1,0,0,1,0)),(56,(-1,-1,0,1,1,0)),(1,(-1,-1,1,1,1,0)),(54,(-1,0,-1,0,0,0)),(9,(-1,0,-1,0,0,1)),(47,(-1,0,-1,1,0,1)),(1,(-1,0,0,0,0,-1)),(806,(-1,0,0,0,0,0)),(587,(-1,0,0,1,0,0)),(-8,(-1,0,0,1,0,1)),(9,(-1,0,1,0,0,-1)),(39,(-1,0,1,1,0,0)),(10,(-1,1,0,0,-1,0)),(9,(0,-1,-1,0,1,0)),(11,(0,-1,-1,0,1,1)),(1331,(0,-1,0,0,1,0)),(1,(0,-1,0,1,1,0)),(11,(0,-1,1,0,1,-1)),(9,(0,-1,1,0,1,0))]
def typedRow700 : LPoly := [(-7,(0,0,-1,-1,0,0)),(860,(0,0,-1,0,0,0)),(1074,(0,0,-1,0,0,1)),(1,(0,0,-1,1,0,1)),(1,(0,0,0,-1,0,-1)),(38,(0,0,0,-1,0,0)),(64,(0,0,0,0,0,-1)),(39258,(0,0,0,0,0,0)),(64,(0,0,0,0,0,1)),(38,(0,0,0,1,0,0)),(1,(0,0,0,1,0,1)),(1,(0,0,1,-1,0,-1)),(1074,(0,0,1,0,0,-1)),(860,(0,0,1,0,0,0)),(-7,(0,0,1,1,0,0)),(9,(0,1,-1,0,-1,0)),(11,(0,1,-1,0,-1,1)),(1,(0,1,0,-1,-1,0)),(1331,(0,1,0,0,-1,0)),(11,(0,1,1,0,-1,-1))]
def typedRow701 : LPoly := [(9,(0,1,1,0,-1,0)),(10,(1,-1,0,0,1,0)),(39,(1,0,-1,-1,0,0)),(9,(1,0,-1,0,0,1)),(-8,(1,0,0,-1,0,-1)),(587,(1,0,0,-1,0,0)),(806,(1,0,0,0,0,0)),(1,(1,0,0,0,0,1)),(47,(1,0,1,-1,0,-1)),(9,(1,0,1,0,0,-1)),(54,(1,0,1,0,0,0)),(1,(1,1,-1,-1,-1,0)),(56,(1,1,0,-1,-1,0)),(10,(1,1,0,0,-1,0)),(1,(1,1,1,-1,-1,-1))]
def typedRow702 : LPoly := (typedRow699++(typedRow700++typedRow701))
def typedRow703 : LPoly := [(1,(-1,-1,-1,0,1,0)),(8,(-1,-1,-1,1,1,1)),(35,(-1,-1,0,0,1,0)),(128,(-1,-1,0,1,1,0)),(-1,(-1,-1,0,1,1,1)),(7,(-1,-1,1,1,1,0)),(114,(-1,0,-1,0,0,0)),(29,(-1,0,-1,0,0,1)),(98,(-1,0,-1,1,0,1)),(8,(-1,0,0,0,0,-1)),(875,(-1,0,0,0,0,0)),(645,(-1,0,0,1,0,0)),(-23,(-1,0,0,1,0,1)),(29,(-1,0,1,0,0,-1)),(74,(-1,0,1,1,0,0)),(1,(-1,1,-1,0,-1,0)),(35,(-1,1,0,0,-1,0)),(29,(0,-1,-1,0,1,0)),(43,(0,-1,-1,0,1,1)),(1,(0,-1,0,0,1,-1))]
def typedRow704 : LPoly := [(1703,(0,-1,0,0,1,0)),(1,(0,-1,0,0,1,1)),(7,(0,-1,0,1,1,0)),(43,(0,-1,1,0,1,-1)),(29,(0,-1,1,0,1,0)),(-1,(0,-1,1,1,1,0)),(-17,(0,0,-1,-1,0,0)),(992,(0,0,-1,0,0,0)),(1312,(0,0,-1,0,0,1)),(6,(0,0,-1,1,0,1)),(6,(0,0,0,-1,0,-1)),(68,(0,0,0,-1,0,0)),(150,(0,0,0,0,0,-1)),(26102,(0,0,0,0,0,0)),(150,(0,0,0,0,0,1)),(68,(0,0,0,1,0,0)),(6,(0,0,0,1,0,1)),(6,(0,0,1,-1,0,-1)),(1312,(0,0,1,0,0,-1)),(992,(0,0,1,0,0,0))]
def typedRow705 : LPoly := [(-17,(0,0,1,1,0,0)),(-1,(0,1,-1,-1,-1,0)),(29,(0,1,-1,0,-1,0)),(43,(0,1,-1,0,-1,1)),(7,(0,1,0,-1,-1,0)),(1,(0,1,0,0,-1,-1)),(1703,(0,1,0,0,-1,0)),(1,(0,1,0,0,-1,1)),(43,(0,1,1,0,-1,-1)),(29,(0,1,1,0,-1,0)),(35,(1,-1,0,0,1,0)),(1,(1,-1,1,0,1,0)),(74,(1,0,-1,-1,0,0)),(29,(1,0,-1,0,0,1)),(-23,(1,0,0,-1,0,-1)),(645,(1,0,0,-1,0,0)),(875,(1,0,0,0,0,0)),(8,(1,0,0,0,0,1)),(98,(1,0,1,-1,0,-1)),(29,(1,0,1,0,0,-1))]
def typedRow706 : LPoly := [(114,(1,0,1,0,0,0)),(7,(1,1,-1,-1,-1,0)),(-1,(1,1,0,-1,-1,-1)),(128,(1,1,0,-1,-1,0)),(35,(1,1,0,0,-1,0)),(8,(1,1,1,-1,-1,-1)),(1,(1,1,1,0,-1,0))]
def typedRow707 : LPoly := ((typedRow703++typedRow704)++(typedRow705++typedRow706))
def typedRow708 : LPoly := [(5,(-1,-1,-1,0,1,0)),(1,(-1,-1,-1,0,1,1)),(22,(-1,-1,-1,1,1,1)),(52,(-1,-1,0,0,1,0)),(147,(-1,-1,0,1,1,0)),(-5,(-1,-1,0,1,1,1)),(1,(-1,-1,1,0,1,-1)),(17,(-1,-1,1,1,1,0)),(113,(-1,0,-1,0,0,0)),(41,(-1,0,-1,0,0,1)),(102,(-1,0,-1,1,0,1)),(21,(-1,0,0,0,0,-1)),(485,(-1,0,0,0,0,0)),(387,(-1,0,0,1,0,0)),(-28,(-1,0,0,1,0,1)),(41,(-1,0,1,0,0,-1)),(69,(-1,0,1,1,0,0)),(5,(-1,1,-1,0,-1,0)),(1,(-1,1,-1,0,-1,1)),(52,(-1,1,0,0,-1,0))]
def typedRow709 : LPoly := [(1,(-1,1,1,0,-1,-1)),(40,(0,-1,-1,0,1,0)),(73,(0,-1,-1,0,1,1)),(1,(0,-1,-1,1,1,1)),(6,(0,-1,0,0,1,-1)),(1156,(0,-1,0,0,1,0)),(6,(0,-1,0,0,1,1)),(16,(0,-1,0,1,1,0)),(1,(0,-1,0,1,1,1)),(73,(0,-1,1,0,1,-1)),(40,(0,-1,1,0,1,0)),(-4,(0,-1,1,1,1,0)),(-16,(0,0,-1,-1,0,0)),(613,(0,0,-1,0,0,0)),(864,(0,0,-1,0,0,1)),(12,(0,0,-1,1,0,1)),(12,(0,0,0,-1,0,-1)),(57,(0,0,0,-1,0,0)),(171,(0,0,0,0,0,-1)),(9756,(0,0,0,0,0,0))]
def typedRow710 : LPoly := [(171,(0,0,0,0,0,1)),(57,(0,0,0,1,0,0)),(12,(0,0,0,1,0,1)),(12,(0,0,1,-1,0,-1)),(864,(0,0,1,0,0,-1)),(613,(0,0,1,0,0,0)),(-16,(0,0,1,1,0,0)),(-4,(0,1,-1,-1,-1,0)),(40,(0,1,-1,0,-1,0)),(73,(0,1,-1,0,-1,1)),(1,(0,1,0,-1,-1,-1)),(16,(0,1,0,-1,-1,0)),(6,(0,1,0,0,-1,-1)),(1156,(0,1,0,0,-1,0)),(6,(0,1,0,0,-1,1)),(1,(0,1,1,-1,-1,-1)),(73,(0,1,1,0,-1,-1)),(40,(0,1,1,0,-1,0)),(1,(1,-1,-1,0,1,1)),(52,(1,-1,0,0,1,0))]
def typedRow711 : LPoly := [(1,(1,-1,1,0,1,-1)),(5,(1,-1,1,0,1,0)),(69,(1,0,-1,-1,0,0)),(41,(1,0,-1,0,0,1)),(-28,(1,0,0,-1,0,-1)),(387,(1,0,0,-1,0,0)),(485,(1,0,0,0,0,0)),(21,(1,0,0,0,0,1)),(102,(1,0,1,-1,0,-1)),(41,(1,0,1,0,0,-1)),(113,(1,0,1,0,0,0)),(17,(1,1,-1,-1,-1,0)),(1,(1,1,-1,0,-1,1)),(-5,(1,1,0,-1,-1,-1)),(147,(1,1,0,-1,-1,0)),(52,(1,1,0,0,-1,0)),(22,(1,1,1,-1,-1,-1)),(1,(1,1,1,0,-1,-1)),(5,(1,1,1,0,-1,0))]
def typedRow712 : LPoly := ((typedRow708++typedRow709)++(typedRow710++typedRow711))
def typedRow713 : LPoly := [(7,(-1,-1,-1,0,1,0)),(3,(-1,-1,-1,0,1,1)),(24,(-1,-1,-1,1,1,1)),(1,(-1,-1,0,0,1,-1)),(30,(-1,-1,0,0,1,0)),(76,(-1,-1,0,1,1,0)),(-7,(-1,-1,0,1,1,1)),(3,(-1,-1,1,0,1,-1)),(16,(-1,-1,1,1,1,0)),(44,(-1,0,-1,0,0,0)),(24,(-1,0,-1,0,0,1)),(48,(-1,0,-1,1,0,1)),(20,(-1,0,0,0,0,-1)),(114,(-1,0,0,0,0,0)),(112,(-1,0,0,1,0,0)),(-13,(-1,0,0,1,0,1)),(24,(-1,0,1,0,0,-1)),(28,(-1,0,1,1,0,0)),(7,(-1,1,-1,0,-1,0)),(3,(-1,1,-1,0,-1,1))]
def typedRow714 : LPoly := [(1,(-1,1,0,0,-1,-1)),(30,(-1,1,0,0,-1,0)),(3,(-1,1,1,0,-1,-1)),(22,(0,-1,-1,0,1,0)),(52,(0,-1,-1,0,1,1)),(3,(0,-1,-1,1,1,1)),(10,(0,-1,0,0,1,-1)),(357,(0,-1,0,0,1,0)),(10,(0,-1,0,0,1,1)),(13,(0,-1,0,1,1,0)),(3,(0,-1,0,1,1,1)),(52,(0,-1,1,0,1,-1)),(22,(0,-1,1,0,1,0)),(-4,(0,-1,1,1,1,0)),(-4,(0,0,-1,-1,0,0)),(179,(0,0,-1,0,0,0)),(271,(0,0,-1,0,0,1)),(9,(0,0,-1,1,0,1)),(9,(0,0,0,-1,0,-1)),(19,(0,0,0,-1,0,0))]
def typedRow715 : LPoly := [(85,(0,0,0,0,0,-1)),(1748,(0,0,0,0,0,0)),(85,(0,0,0,0,0,1)),(19,(0,0,0,1,0,0)),(9,(0,0,0,1,0,1)),(9,(0,0,1,-1,0,-1)),(271,(0,0,1,0,0,-1)),(179,(0,0,1,0,0,0)),(-4,(0,0,1,1,0,0)),(-4,(0,1,-1,-1,-1,0)),(22,(0,1,-1,0,-1,0)),(52,(0,1,-1,0,-1,1)),(3,(0,1,0,-1,-1,-1)),(13,(0,1,0,-1,-1,0)),(10,(0,1,0,0,-1,-1)),(357,(0,1,0,0,-1,0)),(10,(0,1,0,0,-1,1)),(3,(0,1,1,-1,-1,-1)),(52,(0,1,1,0,-1,-1)),(22,(0,1,1,0,-1,0))]
def typedRow716 : LPoly := [(3,(1,-1,-1,0,1,1)),(30,(1,-1,0,0,1,0)),(1,(1,-1,0,0,1,1)),(3,(1,-1,1,0,1,-1)),(7,(1,-1,1,0,1,0)),(28,(1,0,-1,-1,0,0)),(24,(1,0,-1,0,0,1)),(-13,(1,0,0,-1,0,-1)),(112,(1,0,0,-1,0,0)),(114,(1,0,0,0,0,0)),(20,(1,0,0,0,0,1)),(48,(1,0,1,-1,0,-1)),(24,(1,0,1,0,0,-1)),(44,(1,0,1,0,0,0)),(16,(1,1,-1,-1,-1,0)),(3,(1,1,-1,0,-1,1)),(-7,(1,1,0,-1,-1,-1)),(76,(1,1,0,-1,-1,0)),(30,(1,1,0,0,-1,0)),(1,(1,1,0,0,-1,1))]
def typedRow717 : LPoly := [(24,(1,1,1,-1,-1,-1)),(3,(1,1,1,0,-1,-1)),(7,(1,1,1,0,-1,0))]
def typedRow718 : LPoly := ((typedRow713++typedRow714)++(typedRow715++(typedRow716++typedRow717)))
def typedRow719 : LPoly := [(2,(-1,-1,-1,0,1,0)),(2,(-1,-1,-1,0,1,1)),(8,(-1,-1,-1,1,1,1)),(2,(-1,-1,0,0,1,-1)),(4,(-1,-1,0,0,1,0)),(12,(-1,-1,0,1,1,0)),(-2,(-1,-1,0,1,1,1)),(2,(-1,-1,1,0,1,-1)),(4,(-1,-1,1,1,1,0)),(4,(-1,0,-1,0,0,0)),(4,(-1,0,-1,0,0,1)),(8,(-1,0,-1,1,0,1)),(4,(-1,0,0,0,0,-1)),(8,(-1,0,0,0,0,0)),(12,(-1,0,0,1,0,0)),(-2,(-1,0,0,1,0,1)),(4,(-1,0,1,0,0,-1)),(4,(-1,0,1,1,0,0)),(2,(-1,1,-1,0,-1,0)),(2,(-1,1,-1,0,-1,1))]
def typedRow720 : LPoly := [(2,(-1,1,0,0,-1,-1)),(4,(-1,1,0,0,-1,0)),(2,(-1,1,1,0,-1,-1)),(4,(0,-1,-1,0,1,0)),(12,(0,-1,-1,0,1,1)),(2,(0,-1,-1,1,1,1)),(4,(0,-1,0,0,1,-1)),(34,(0,-1,0,0,1,0)),(4,(0,-1,0,0,1,1)),(2,(0,-1,0,1,1,0)),(2,(0,-1,0,1,1,1)),(12,(0,-1,1,0,1,-1)),(4,(0,-1,1,0,1,0)),(18,(0,0,-1,0,0,0)),(30,(0,0,-1,0,0,1)),(2,(0,0,-1,1,0,1)),(2,(0,0,0,-1,0,-1)),(2,(0,0,0,-1,0,0)),(14,(0,0,0,0,0,-1)),(104,(0,0,0,0,0,0))]
def typedRow721 : LPoly := [(14,(0,0,0,0,0,1)),(2,(0,0,0,1,0,0)),(2,(0,0,0,1,0,1)),(2,(0,0,1,-1,0,-1)),(30,(0,0,1,0,0,-1)),(18,(0,0,1,0,0,0)),(4,(0,1,-1,0,-1,0)),(12,(0,1,-1,0,-1,1)),(2,(0,1,0,-1,-1,-1)),(2,(0,1,0,-1,-1,0)),(4,(0,1,0,0,-1,-1)),(34,(0,1,0,0,-1,0)),(4,(0,1,0,0,-1,1)),(2,(0,1,1,-1,-1,-1)),(12,(0,1,1,0,-1,-1)),(4,(0,1,1,0,-1,0)),(2,(1,-1,-1,0,1,1)),(4,(1,-1,0,0,1,0)),(2,(1,-1,0,0,1,1)),(2,(1,-1,1,0,1,-1))]
def typedRow722 : LPoly := [(2,(1,-1,1,0,1,0)),(4,(1,0,-1,-1,0,0)),(4,(1,0,-1,0,0,1)),(-2,(1,0,0,-1,0,-1)),(12,(1,0,0,-1,0,0)),(8,(1,0,0,0,0,0)),(4,(1,0,0,0,0,1)),(8,(1,0,1,-1,0,-1)),(4,(1,0,1,0,0,-1)),(4,(1,0,1,0,0,0)),(4,(1,1,-1,-1,-1,0)),(2,(1,1,-1,0,-1,1)),(-2,(1,1,0,-1,-1,-1)),(12,(1,1,0,-1,-1,0)),(4,(1,1,0,0,-1,0)),(2,(1,1,0,0,-1,1)),(8,(1,1,1,-1,-1,-1)),(2,(1,1,1,0,-1,-1)),(2,(1,1,1,0,-1,0))]
def typedRow723 : LPoly := ((typedRow719++typedRow720)++(typedRow721++typedRow722))
def SixDet37RootTerm0Val : UPoly := [(0,typedRow687),(1,typedRow688),(2,typedRow689),(3,typedRow690),(4,typedRow691),(5,typedRow694),(6,typedRow698),(7,typedRow702),(8,typedRow707),(9,typedRow712),(10,typedRow718),(11,typedRow723)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet37RootTerm0Eq : mulEntry (Entry.diag 2) SixDet37S1_1_2_3_4_5_6_7_8_9_10Val = SixDet37RootTerm0Val := by decide +kernel

def typedRow724 : LPoly := [(-1,(0,0,0,0,0,0))]
def typedRow725 : LPoly := [(-22,(0,0,0,0,0,0))]
def typedRow726 : LPoly := [(-1,(0,-1,0,0,1,0)),(-198,(0,0,0,0,0,0)),(-1,(0,1,0,0,0,0))]
def typedRow727 : LPoly := [(-1,(-1,0,0,0,0,0)),(-1,(-1,0,0,1,0,0)),(-17,(0,-1,0,0,1,0)),(-1,(0,0,-1,0,0,0)),(-1,(0,0,-1,0,0,1)),(-946,(0,0,0,0,0,0)),(1,(0,0,0,0,1,0)),(-1,(0,0,1,0,0,-1)),(-1,(0,0,1,0,0,0)),(-16,(0,1,0,0,0,0)),(-1,(1,0,0,-1,0,0)),(-1,(1,0,0,0,0,0))]
def typedRow728 : LPoly := [(-1,(-1,-1,0,1,1,0)),(-12,(-1,0,0,0,0,0)),(-11,(-1,0,0,1,0,0)),(-1,(-1,0,0,1,1,0)),(-1,(-1,1,0,1,0,0)),(-112,(0,-1,0,0,1,0)),(-12,(0,0,-1,0,0,0)),(-13,(0,0,-1,0,0,1)),(-2605,(0,0,0,0,0,0)),(13,(0,0,0,0,1,0)),(-13,(0,0,1,0,0,-1)),(-12,(0,0,1,0,0,0)),(-99,(0,1,0,0,0,0)),(-11,(1,0,0,-1,0,0)),(-12,(1,0,0,0,0,0)),(-1,(1,1,0,0,0,0))]
def typedRow729 : LPoly := [(-1,(-1,-1,0,0,1,0)),(-10,(-1,-1,0,1,1,0)),(-1,(-1,0,-1,0,0,0)),(-1,(-1,0,-1,1,0,1)),(-51,(-1,0,0,0,0,0)),(-46,(-1,0,0,1,0,0)),(-9,(-1,0,0,1,1,0)),(-1,(-1,0,1,1,0,0)),(-9,(-1,1,0,1,0,0)),(-1,(0,-1,-1,0,1,0)),(-1,(0,-1,-1,0,1,1)),(-363,(0,-1,0,0,1,0)),(-1,(0,-1,1,0,1,-1)),(-1,(0,-1,1,0,1,0)),(-53,(0,0,-1,0,0,0)),(-62,(0,0,-1,0,0,1)),(-1,(0,0,0,-1,0,0)),(-1,(0,0,0,0,0,-1)),(-4205,(0,0,0,0,0,0)),(-1,(0,0,0,0,0,1))]
def typedRow730 : LPoly := [(61,(0,0,0,0,1,0)),(-1,(0,0,0,1,0,0)),(1,(0,0,0,1,1,0)),(-62,(0,0,1,0,0,-1)),(-53,(0,0,1,0,0,0)),(-1,(0,1,-1,0,0,0)),(-1,(0,1,-1,0,0,1)),(-302,(0,1,0,0,0,0)),(1,(0,1,0,1,0,0)),(-1,(0,1,1,0,0,-1)),(-1,(0,1,1,0,0,0)),(-1,(1,-1,0,0,1,0)),(-1,(1,0,-1,-1,0,0)),(-46,(1,0,0,-1,0,0)),(-51,(1,0,0,0,0,0)),(1,(1,0,0,0,1,0)),(-1,(1,0,1,-1,0,-1)),(-1,(1,0,1,0,0,0)),(-11,(1,1,0,0,0,0))]
def typedRow731 : LPoly := (typedRow729++typedRow730)
def typedRow732 : LPoly := [(-1,(-1,-1,-1,1,1,1)),(-8,(-1,-1,0,0,1,0)),(-36,(-1,-1,0,1,1,0)),(-1,(-1,-1,1,1,1,0)),(-7,(-1,0,-1,0,0,0)),(-1,(-1,0,-1,0,0,1)),(-7,(-1,0,-1,1,0,1)),(-1,(-1,0,-1,1,1,1)),(-94,(-1,0,0,0,0,0)),(-92,(-1,0,0,1,0,0)),(1,(-1,0,0,1,0,1)),(-29,(-1,0,0,1,1,0)),(-1,(-1,0,1,0,0,-1)),(-6,(-1,0,1,1,0,0)),(-1,(-1,0,1,1,1,0)),(-1,(-1,1,-1,1,0,1)),(-29,(-1,1,0,1,0,0)),(-1,(-1,1,1,1,0,0)),(-7,(0,-1,-1,0,1,0)),(-9,(0,-1,-1,0,1,1))]
def typedRow733 : LPoly := [(-605,(0,-1,0,0,1,0)),(-1,(0,-1,0,1,1,0)),(-9,(0,-1,1,0,1,-1)),(-7,(0,-1,1,0,1,0)),(1,(0,0,-1,-1,0,0)),(-107,(0,0,-1,0,0,0)),(-135,(0,0,-1,0,0,1)),(1,(0,0,-1,0,1,0)),(1,(0,0,-1,0,1,1)),(-6,(0,0,0,-1,0,0)),(-8,(0,0,0,0,0,-1)),(-3881,(0,0,0,0,0,0)),(-8,(0,0,0,0,0,1)),(127,(0,0,0,0,1,0)),(-6,(0,0,0,1,0,0)),(7,(0,0,0,1,1,0)),(-135,(0,0,1,0,0,-1)),(-107,(0,0,1,0,0,0)),(1,(0,0,1,0,1,-1)),(1,(0,0,1,0,1,0))]
def typedRow734 : LPoly := [(1,(0,0,1,1,0,0)),(-1,(0,0,1,1,1,0)),(-7,(0,1,-1,0,0,0)),(-7,(0,1,-1,0,0,1)),(-479,(0,1,0,0,0,0)),(6,(0,1,0,1,0,0)),(-7,(0,1,1,0,0,-1)),(-7,(0,1,1,0,0,0)),(-1,(0,1,1,1,0,0)),(-8,(1,-1,0,0,1,0)),(-6,(1,0,-1,-1,0,0)),(-1,(1,0,-1,0,0,1)),(1,(1,0,0,-1,0,-1)),(-92,(1,0,0,-1,0,0)),(-94,(1,0,0,0,0,0)),(8,(1,0,0,0,1,0)),(-7,(1,0,1,-1,0,-1)),(-1,(1,0,1,0,0,-1)),(-7,(1,0,1,0,0,0)),(-42,(1,1,0,0,0,0))]
def typedRow735 : LPoly := [(-1,(1,1,1,0,0,0))]
def typedRow736 : LPoly := ((typedRow732++typedRow733)++(typedRow734++typedRow735))
def typedRow737 : LPoly := [(-1,(-1,-1,-1,0,1,0)),(-6,(-1,-1,-1,1,1,1)),(-19,(-1,-1,0,0,1,0)),(-56,(-1,-1,0,1,1,0)),(1,(-1,-1,0,1,1,1)),(-5,(-1,-1,1,1,1,0)),(-14,(-1,0,-1,0,0,0)),(-4,(-1,0,-1,0,0,1)),(-16,(-1,0,-1,1,0,1)),(-5,(-1,0,-1,1,1,1)),(-1,(-1,0,0,0,0,-1)),(-75,(-1,0,0,0,0,0)),(-91,(-1,0,0,1,0,0)),(4,(-1,0,0,1,0,1)),(-41,(-1,0,0,1,1,0)),(1,(-1,0,0,1,1,1)),(-4,(-1,0,1,0,0,-1)),(-12,(-1,0,1,1,0,0)),(-4,(-1,0,1,1,1,0)),(-5,(-1,1,-1,1,0,1))]
def typedRow738 : LPoly := [(-41,(-1,1,0,1,0,0)),(1,(-1,1,0,1,0,1)),(-4,(-1,1,1,1,0,0)),(-15,(0,-1,-1,0,1,0)),(-25,(0,-1,-1,0,1,1)),(-1,(0,-1,0,0,1,-1)),(-493,(0,-1,0,0,1,0)),(-1,(0,-1,0,0,1,1)),(-5,(0,-1,0,1,1,0)),(-25,(0,-1,1,0,1,-1)),(-15,(0,-1,1,0,1,0)),(1,(0,-1,1,1,1,0)),(3,(0,0,-1,-1,0,0)),(-101,(0,0,-1,0,0,0)),(-136,(0,0,-1,0,0,1)),(4,(0,0,-1,0,1,0)),(5,(0,0,-1,0,1,1)),(-1,(0,0,-1,1,0,1)),(1,(0,0,-1,1,1,1)),(-1,(0,0,0,-1,0,-1))]
def typedRow739 : LPoly := [(-11,(0,0,0,-1,0,0)),(-20,(0,0,0,0,0,-1)),(-1912,(0,0,0,0,0,0)),(-20,(0,0,0,0,0,1)),(116,(0,0,0,0,1,0)),(-11,(0,0,0,1,0,0)),(-1,(0,0,0,1,0,1)),(16,(0,0,0,1,1,0)),(1,(0,0,0,1,1,1)),(-1,(0,0,1,-1,0,-1)),(-136,(0,0,1,0,0,-1)),(-101,(0,0,1,0,0,0)),(5,(0,0,1,0,1,-1)),(4,(0,0,1,0,1,0)),(3,(0,0,1,1,0,0)),(-5,(0,0,1,1,1,0)),(-16,(0,1,-1,0,0,0)),(-15,(0,1,-1,0,0,1)),(1,(0,1,-1,1,0,1)),(-1,(0,1,0,0,0,-1))]
def typedRow740 : LPoly := [(-382,(0,1,0,0,0,0)),(-1,(0,1,0,0,0,1)),(11,(0,1,0,1,0,0)),(1,(0,1,0,1,0,1)),(-15,(0,1,1,0,0,-1)),(-16,(0,1,1,0,0,0)),(-4,(0,1,1,1,0,0)),(-19,(1,-1,0,0,1,0)),(-1,(1,-1,1,0,1,0)),(-12,(1,0,-1,-1,0,0)),(-4,(1,0,-1,0,0,1)),(4,(1,0,0,-1,0,-1)),(-91,(1,0,0,-1,0,0)),(-75,(1,0,0,0,0,0)),(-1,(1,0,0,0,0,1)),(19,(1,0,0,0,1,0)),(-16,(1,0,1,-1,0,-1)),(-4,(1,0,1,0,0,-1)),(-14,(1,0,1,0,0,0)),(1,(1,0,1,0,1,0))]
def typedRow741 : LPoly := [(-1,(1,1,-1,0,0,1)),(-67,(1,1,0,0,0,0)),(-1,(1,1,1,0,0,-1)),(-6,(1,1,1,0,0,0))]
def typedRow742 : LPoly := ((typedRow737++typedRow738)++(typedRow739++(typedRow740++typedRow741)))
def typedRow743 : LPoly := [(-3,(-1,-1,-1,0,1,0)),(-1,(-1,-1,-1,0,1,1)),(-10,(-1,-1,-1,1,1,1)),(-14,(-1,-1,0,0,1,0)),(-35,(-1,-1,0,1,1,0)),(3,(-1,-1,0,1,1,1)),(-1,(-1,-1,1,0,1,-1)),(-7,(-1,-1,1,1,1,0)),(-8,(-1,0,-1,0,0,0)),(-4,(-1,0,-1,0,0,1)),(-14,(-1,0,-1,1,0,1)),(-7,(-1,0,-1,1,1,1)),(-3,(-1,0,0,0,0,-1)),(-23,(-1,0,0,0,0,0)),(-41,(-1,0,0,1,0,0)),(4,(-1,0,0,1,0,1)),(-25,(-1,0,0,1,1,0)),(2,(-1,0,0,1,1,1)),(-4,(-1,0,1,0,0,-1)),(-9,(-1,0,1,1,0,0))]
def typedRow744 : LPoly := [(-5,(-1,0,1,1,1,0)),(-7,(-1,1,-1,1,0,1)),(-25,(-1,1,0,1,0,0)),(2,(-1,1,0,1,0,1)),(-5,(-1,1,1,1,0,0)),(-10,(0,-1,-1,0,1,0)),(-23,(0,-1,-1,0,1,1)),(-1,(0,-1,-1,1,1,1)),(-4,(0,-1,0,0,1,-1)),(-170,(0,-1,0,0,1,0)),(-4,(0,-1,0,0,1,1)),(-6,(0,-1,0,1,1,0)),(-1,(0,-1,0,1,1,1)),(-23,(0,-1,1,0,1,-1)),(-10,(0,-1,1,0,1,0)),(2,(0,-1,1,1,1,0)),(2,(0,0,-1,-1,0,0)),(-42,(0,0,-1,0,0,0)),(-58,(0,0,-1,0,0,1)),(4,(0,0,-1,0,1,0))]
def typedRow745 : LPoly := [(5,(0,0,-1,0,1,1)),(-2,(0,0,-1,1,0,1)),(3,(0,0,-1,1,1,1)),(-2,(0,0,0,-1,0,-1)),(-7,(0,0,0,-1,0,0)),(-17,(0,0,0,0,0,-1)),(-435,(0,0,0,0,0,0)),(-17,(0,0,0,0,0,1)),(1,(0,0,0,0,1,-1)),(40,(0,0,0,0,1,0)),(1,(0,0,0,0,1,1)),(-7,(0,0,0,1,0,0)),(-2,(0,0,0,1,0,1)),(13,(0,0,0,1,1,0)),(4,(0,0,0,1,1,1)),(-2,(0,0,1,-1,0,-1)),(-58,(0,0,1,0,0,-1)),(-42,(0,0,1,0,0,0)),(5,(0,0,1,0,1,-1)),(4,(0,0,1,0,1,0))]
def typedRow746 : LPoly := [(2,(0,0,1,1,0,0)),(-7,(0,0,1,1,1,0)),(-14,(0,1,-1,0,0,0)),(-11,(0,1,-1,0,0,1)),(2,(0,1,-1,1,0,1)),(-3,(0,1,0,0,0,-1)),(-134,(0,1,0,0,0,0)),(-3,(0,1,0,0,0,1)),(7,(0,1,0,1,0,0)),(3,(0,1,0,1,0,1)),(-11,(0,1,1,0,0,-1)),(-14,(0,1,1,0,0,0)),(-5,(0,1,1,1,0,0)),(-1,(1,-1,-1,0,1,1)),(-14,(1,-1,0,0,1,0)),(-1,(1,-1,1,0,1,-1)),(-3,(1,-1,1,0,1,0)),(-9,(1,0,-1,-1,0,0)),(-4,(1,0,-1,0,0,1)),(1,(1,0,-1,0,1,1))]
def typedRow747 : LPoly := [(4,(1,0,0,-1,0,-1)),(-41,(1,0,0,-1,0,0)),(-23,(1,0,0,0,0,0)),(-3,(1,0,0,0,0,1)),(14,(1,0,0,0,1,0)),(-14,(1,0,1,-1,0,-1)),(-4,(1,0,1,0,0,-1)),(-8,(1,0,1,0,0,0)),(1,(1,0,1,0,1,-1)),(3,(1,0,1,0,1,0)),(-3,(1,1,-1,0,0,1)),(-42,(1,1,0,0,0,0)),(-1,(1,1,0,0,0,1)),(-3,(1,1,1,0,0,-1)),(-10,(1,1,1,0,0,0))]
def typedRow748 : LPoly := ((typedRow743++typedRow744)++(typedRow745++(typedRow746++typedRow747)))
def typedRow749 : LPoly := [(-1,(-1,-1,-1,0,1,0)),(-1,(-1,-1,-1,0,1,1)),(-4,(-1,-1,-1,1,1,1)),(-1,(-1,-1,0,0,1,-1)),(-2,(-1,-1,0,0,1,0)),(-6,(-1,-1,0,1,1,0)),(1,(-1,-1,0,1,1,1)),(-1,(-1,-1,1,0,1,-1)),(-2,(-1,-1,1,1,1,0)),(-1,(-1,0,-1,0,0,0)),(-1,(-1,0,-1,0,0,1)),(-4,(-1,0,-1,1,0,1)),(-3,(-1,0,-1,1,1,1)),(-1,(-1,0,0,0,0,-1)),(-2,(-1,0,0,0,0,0)),(-6,(-1,0,0,1,0,0)),(1,(-1,0,0,1,0,1)),(-5,(-1,0,0,1,1,0)),(1,(-1,0,0,1,1,1)),(-1,(-1,0,1,0,0,-1))]
def typedRow750 : LPoly := [(-2,(-1,0,1,1,0,0)),(-2,(-1,0,1,1,1,0)),(-3,(-1,1,-1,1,0,1)),(-5,(-1,1,0,1,0,0)),(1,(-1,1,0,1,0,1)),(-2,(-1,1,1,1,0,0)),(-2,(0,-1,-1,0,1,0)),(-6,(0,-1,-1,0,1,1)),(-1,(0,-1,-1,1,1,1)),(-2,(0,-1,0,0,1,-1)),(-17,(0,-1,0,0,1,0)),(-2,(0,-1,0,0,1,1)),(-1,(0,-1,0,1,1,0)),(-1,(0,-1,0,1,1,1)),(-6,(0,-1,1,0,1,-1)),(-2,(0,-1,1,0,1,0)),(-6,(0,0,-1,0,0,0)),(-8,(0,0,-1,0,0,1)),(1,(0,0,-1,0,1,0)),(1,(0,0,-1,0,1,1))]
def typedRow751 : LPoly := [(-1,(0,0,-1,1,0,1)),(2,(0,0,-1,1,1,1)),(-1,(0,0,0,-1,0,-1)),(-1,(0,0,0,-1,0,0)),(-4,(0,0,0,0,0,-1)),(-32,(0,0,0,0,0,0)),(-4,(0,0,0,0,0,1)),(1,(0,0,0,0,1,-1)),(3,(0,0,0,0,1,0)),(1,(0,0,0,0,1,1)),(-1,(0,0,0,1,0,0)),(-1,(0,0,0,1,0,1)),(2,(0,0,0,1,1,0)),(3,(0,0,0,1,1,1)),(-1,(0,0,1,-1,0,-1)),(-8,(0,0,1,0,0,-1)),(-6,(0,0,1,0,0,0)),(1,(0,0,1,0,1,-1)),(1,(0,0,1,0,1,0)),(-2,(0,0,1,1,1,0))]
def typedRow752 : LPoly := [(-4,(0,1,-1,0,0,0)),(-2,(0,1,-1,0,0,1)),(1,(0,1,-1,1,0,1)),(-2,(0,1,0,0,0,-1)),(-14,(0,1,0,0,0,0)),(-2,(0,1,0,0,0,1)),(1,(0,1,0,1,0,0)),(2,(0,1,0,1,0,1)),(-2,(0,1,1,0,0,-1)),(-4,(0,1,1,0,0,0)),(-2,(0,1,1,1,0,0)),(-1,(1,-1,-1,0,1,1)),(-2,(1,-1,0,0,1,0)),(-1,(1,-1,0,0,1,1)),(-1,(1,-1,1,0,1,-1)),(-1,(1,-1,1,0,1,0)),(-2,(1,0,-1,-1,0,0)),(-1,(1,0,-1,0,0,1)),(1,(1,0,-1,0,1,1)),(1,(1,0,0,-1,0,-1))]
def typedRow753 : LPoly := [(-6,(1,0,0,-1,0,0)),(-2,(1,0,0,0,0,0)),(-1,(1,0,0,0,0,1)),(2,(1,0,0,0,1,0)),(1,(1,0,0,0,1,1)),(-4,(1,0,1,-1,0,-1)),(-1,(1,0,1,0,0,-1)),(-1,(1,0,1,0,0,0)),(1,(1,0,1,0,1,-1)),(1,(1,0,1,0,1,0)),(-2,(1,1,-1,0,0,1)),(-7,(1,1,0,0,0,0)),(-2,(1,1,0,0,0,1)),(-2,(1,1,1,0,0,-1)),(-4,(1,1,1,0,0,0))]
def typedRow754 : LPoly := ((typedRow749++typedRow750)++(typedRow751++(typedRow752++typedRow753)))
def SixDet37RootTerm1Val : UPoly := [(2,typedRow724),(3,typedRow725),(4,typedRow726),(5,typedRow727),(6,typedRow728),(7,typedRow731),(8,typedRow736),(9,typedRow742),(10,typedRow748),(11,typedRow754)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet37RootTerm1Eq : negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) SixDet37S1_0_2_3_4_5_6_7_8_9_10Val) = SixDet37RootTerm1Val := by decide +kernel

def typedRow755 : LPoly := [(-1,(0,0,0,0,0,0))]
def typedRow756 : LPoly := [(-21,(0,0,0,0,0,0)),(1,(0,1,0,0,0,0))]
def typedRow757 : LPoly := [(-181,(0,0,0,0,0,0)),(-1,(0,1,0,0,-1,0)),(18,(0,1,0,0,0,0))]
def typedRow758 : LPoly := [(-1,(-1,0,0,0,0,0)),(1,(-1,1,0,1,0,0)),(-1,(0,0,-1,0,0,0)),(-1,(0,0,-1,0,0,1)),(-831,(0,0,0,0,0,0)),(-1,(0,0,1,0,0,-1)),(-1,(0,0,1,0,0,0)),(-17,(0,1,0,0,-1,0)),(130,(0,1,0,0,0,0)),(-1,(1,0,0,0,0,0)),(1,(1,1,0,0,0,0))]
def typedRow759 : LPoly := [(-12,(-1,0,0,0,0,0)),(11,(-1,1,0,1,0,0)),(-11,(0,0,-1,0,0,0)),(-12,(0,0,-1,0,0,1)),(-2204,(0,0,0,0,0,0)),(-12,(0,0,1,0,0,-1)),(-11,(0,0,1,0,0,0)),(1,(0,1,-1,0,0,0)),(1,(0,1,-1,0,0,1)),(-112,(0,1,0,0,-1,0)),(486,(0,1,0,0,0,0)),(-1,(0,1,0,1,0,0)),(1,(0,1,1,0,0,-1)),(1,(0,1,1,0,0,0)),(-12,(1,0,0,0,0,0)),(-1,(1,1,0,-1,-1,0)),(13,(1,1,0,0,0,0))]
def typedRow760 : LPoly := [(-1,(-1,0,-1,0,0,0)),(-52,(-1,0,0,0,0,0)),(1,(-1,0,0,1,1,0)),(1,(-1,1,-1,1,0,1)),(-1,(-1,1,0,0,-1,0)),(46,(-1,1,0,1,0,0)),(1,(-1,1,1,1,0,0)),(-45,(0,0,-1,0,0,0)),(-53,(0,0,-1,0,0,1)),(-1,(0,0,0,0,0,-1)),(-3423,(0,0,0,0,0,0)),(-1,(0,0,0,0,0,1)),(-53,(0,0,1,0,0,-1)),(-45,(0,0,1,0,0,0)),(-1,(0,1,-1,0,-1,0)),(-1,(0,1,-1,0,-1,1)),(9,(0,1,-1,0,0,0)),(9,(0,1,-1,0,0,1)),(-363,(0,1,0,0,-1,0)),(1011,(0,1,0,0,0,0))]
def typedRow761 : LPoly := [(-8,(0,1,0,1,0,0)),(-1,(0,1,1,0,-1,-1)),(-1,(0,1,1,0,-1,0)),(9,(0,1,1,0,0,-1)),(9,(0,1,1,0,0,0)),(1,(0,1,1,1,0,0)),(-52,(1,0,0,0,0,0)),(-1,(1,0,1,0,0,0)),(-10,(1,1,0,-1,-1,0)),(-1,(1,1,0,0,-1,0)),(63,(1,1,0,0,0,0)),(1,(1,1,1,0,0,0))]
def typedRow762 : LPoly := (typedRow760++typedRow761)
def typedRow763 : LPoly := [(-7,(-1,0,-1,0,0,0)),(-1,(-1,0,-1,0,0,1)),(-100,(-1,0,0,0,0,0)),(8,(-1,0,0,1,1,0)),(-1,(-1,0,1,0,0,-1)),(7,(-1,1,-1,1,0,1)),(-8,(-1,1,0,0,-1,0)),(91,(-1,1,0,1,0,0)),(-1,(-1,1,0,1,0,1)),(6,(-1,1,1,1,0,0)),(-84,(0,0,-1,0,0,0)),(-107,(0,0,-1,0,0,1)),(-7,(0,0,0,0,0,-1)),(-3015,(0,0,0,0,0,0)),(-7,(0,0,0,0,0,1)),(-1,(0,0,0,1,1,0)),(-107,(0,0,1,0,0,-1)),(-84,(0,0,1,0,0,0)),(-7,(0,1,-1,0,-1,0)),(-9,(0,1,-1,0,-1,1))]
def typedRow764 : LPoly := [(29,(0,1,-1,0,0,0)),(28,(0,1,-1,0,0,1)),(-1,(0,1,-1,1,0,1)),(-1,(0,1,0,-1,-1,0)),(-605,(0,1,0,0,-1,0)),(1,(0,1,0,0,0,-1)),(1171,(0,1,0,0,0,0)),(1,(0,1,0,0,0,1)),(-22,(0,1,0,1,0,0)),(-1,(0,1,0,1,0,1)),(-9,(0,1,1,0,-1,-1)),(-7,(0,1,1,0,-1,0)),(28,(0,1,1,0,0,-1)),(29,(0,1,1,0,0,0)),(6,(0,1,1,1,0,0)),(-1,(1,0,-1,0,0,1)),(-100,(1,0,0,0,0,0)),(-1,(1,0,1,0,0,-1)),(-7,(1,0,1,0,0,0)),(-1,(1,1,-1,-1,-1,0))]
def typedRow765 : LPoly := [(1,(1,1,-1,0,0,1)),(-36,(1,1,0,-1,-1,0)),(-8,(1,1,0,0,-1,0)),(142,(1,1,0,0,0,0)),(-1,(1,1,1,-1,-1,-1)),(1,(1,1,1,0,0,-1)),(8,(1,1,1,0,0,0))]
def typedRow766 : LPoly := (typedRow763++(typedRow764++typedRow765))
def typedRow767 : LPoly := [(-15,(-1,0,-1,0,0,0)),(-4,(-1,0,-1,0,0,1)),(1,(-1,0,-1,1,1,1)),(-1,(-1,0,0,0,0,-1)),(-84,(-1,0,0,0,0,0)),(21,(-1,0,0,1,1,0)),(-4,(-1,0,1,0,0,-1)),(1,(-1,0,1,1,1,0)),(-1,(-1,1,-1,0,-1,0)),(16,(-1,1,-1,1,0,1)),(-19,(-1,1,0,0,-1,0)),(86,(-1,1,0,1,0,0)),(-4,(-1,1,0,1,0,1)),(12,(-1,1,1,1,0,0)),(-71,(0,0,-1,0,0,0)),(-100,(0,0,-1,0,0,1)),(-15,(0,0,0,0,0,-1)),(-1389,(0,0,0,0,0,0)),(-15,(0,0,0,0,0,1)),(-5,(0,0,0,1,1,0))]
def typedRow768 : LPoly := [(-100,(0,0,1,0,0,-1)),(-71,(0,0,1,0,0,0)),(1,(0,0,1,1,1,0)),(1,(0,1,-1,-1,-1,0)),(-15,(0,1,-1,0,-1,0)),(-25,(0,1,-1,0,-1,1)),(41,(0,1,-1,0,0,0)),(36,(0,1,-1,0,0,1)),(-4,(0,1,-1,1,0,1)),(-5,(0,1,0,-1,-1,0)),(-1,(0,1,0,0,-1,-1)),(-493,(0,1,0,0,-1,0)),(-1,(0,1,0,0,-1,1)),(5,(0,1,0,0,0,-1)),(715,(0,1,0,0,0,0)),(5,(0,1,0,0,0,1)),(-24,(0,1,0,1,0,0)),(-5,(0,1,0,1,0,1)),(-25,(0,1,1,0,-1,-1)),(-15,(0,1,1,0,-1,0))]
def typedRow769 : LPoly := [(36,(0,1,1,0,0,-1)),(41,(0,1,1,0,0,0)),(12,(0,1,1,1,0,0)),(-4,(1,0,-1,0,0,1)),(-84,(1,0,0,0,0,0)),(-1,(1,0,0,0,0,1)),(-4,(1,0,1,0,0,-1)),(-15,(1,0,1,0,0,0)),(-5,(1,1,-1,-1,-1,0)),(5,(1,1,-1,0,0,1)),(1,(1,1,0,-1,-1,-1)),(-56,(1,1,0,-1,-1,0)),(-19,(1,1,0,0,-1,0)),(151,(1,1,0,0,0,0)),(1,(1,1,0,0,0,1)),(-6,(1,1,1,-1,-1,-1)),(-1,(1,1,1,0,-1,0)),(5,(1,1,1,0,0,-1)),(21,(1,1,1,0,0,0))]
def typedRow770 : LPoly := (typedRow767++(typedRow768++typedRow769))
def typedRow771 : LPoly := [(-10,(-1,0,-1,0,0,0)),(-4,(-1,0,-1,0,0,1)),(4,(-1,0,-1,1,1,1)),(-3,(-1,0,0,0,0,-1)),(-26,(-1,0,0,0,0,0)),(20,(-1,0,0,1,1,0)),(-1,(-1,0,0,1,1,1)),(-4,(-1,0,1,0,0,-1)),(3,(-1,0,1,1,1,0)),(-3,(-1,1,-1,0,-1,0)),(-1,(-1,1,-1,0,-1,1)),(13,(-1,1,-1,1,0,1)),(-14,(-1,1,0,0,-1,0)),(35,(-1,1,0,1,0,0)),(-4,(-1,1,0,1,0,1)),(-1,(-1,1,1,0,-1,-1)),(9,(-1,1,1,1,0,0)),(-24,(0,0,-1,0,0,0)),(-41,(0,0,-1,0,0,1)),(-1,(0,0,-1,1,1,1))]
def typedRow772 : LPoly := [(-10,(0,0,0,0,0,-1)),(-283,(0,0,0,0,0,0)),(-10,(0,0,0,0,0,1)),(-6,(0,0,0,1,1,0)),(-1,(0,0,0,1,1,1)),(-41,(0,0,1,0,0,-1)),(-24,(0,0,1,0,0,0)),(3,(0,0,1,1,1,0)),(2,(0,1,-1,-1,-1,0)),(-10,(0,1,-1,0,-1,0)),(-23,(0,1,-1,0,-1,1)),(25,(0,1,-1,0,0,0)),(19,(0,1,-1,0,0,1)),(-4,(0,1,-1,1,0,1)),(-1,(0,1,0,-1,-1,-1)),(-6,(0,1,0,-1,-1,0)),(-4,(0,1,0,0,-1,-1)),(-170,(0,1,0,0,-1,0)),(-4,(0,1,0,0,-1,1)),(7,(0,1,0,0,0,-1))]
def typedRow773 : LPoly := [(199,(0,1,0,0,0,0)),(7,(0,1,0,0,0,1)),(-9,(0,1,0,1,0,0)),(-7,(0,1,0,1,0,1)),(-1,(0,1,1,-1,-1,-1)),(-23,(0,1,1,0,-1,-1)),(-10,(0,1,1,0,-1,0)),(19,(0,1,1,0,0,-1)),(25,(0,1,1,0,0,0)),(9,(0,1,1,1,0,0)),(-4,(1,0,-1,0,0,1)),(-26,(1,0,0,0,0,0)),(-3,(1,0,0,0,0,1)),(-4,(1,0,1,0,0,-1)),(-10,(1,0,1,0,0,0)),(-7,(1,1,-1,-1,-1,0)),(-1,(1,1,-1,0,-1,1)),(7,(1,1,-1,0,0,1)),(3,(1,1,0,-1,-1,-1)),(-35,(1,1,0,-1,-1,0))]
def typedRow774 : LPoly := [(-14,(1,1,0,0,-1,0)),(68,(1,1,0,0,0,0)),(4,(1,1,0,0,0,1)),(-10,(1,1,1,-1,-1,-1)),(-1,(1,1,1,0,-1,-1)),(-3,(1,1,1,0,-1,0)),(7,(1,1,1,0,0,-1)),(20,(1,1,1,0,0,0))]
def typedRow775 : LPoly := ((typedRow771++typedRow772)++(typedRow773++typedRow774))
def typedRow776 : LPoly := [(-1,(-1,0,-1,0,0,0)),(-1,(-1,0,-1,0,0,1)),(3,(-1,0,-1,1,1,1)),(-1,(-1,0,0,0,0,-1)),(-2,(-1,0,0,0,0,0)),(5,(-1,0,0,1,1,0)),(-1,(-1,0,0,1,1,1)),(-1,(-1,0,1,0,0,-1)),(2,(-1,0,1,1,1,0)),(-1,(-1,1,-1,0,-1,0)),(-1,(-1,1,-1,0,-1,1)),(3,(-1,1,-1,1,0,1)),(-1,(-1,1,0,0,-1,-1)),(-2,(-1,1,0,0,-1,0)),(5,(-1,1,0,1,0,0)),(-1,(-1,1,0,1,0,1)),(-1,(-1,1,1,0,-1,-1)),(2,(-1,1,1,1,0,0)),(-2,(0,0,-1,0,0,0)),(-6,(0,0,-1,0,0,1))]
def typedRow777 : LPoly := [(-1,(0,0,-1,1,1,1)),(-2,(0,0,0,0,0,-1)),(-17,(0,0,0,0,0,0)),(-2,(0,0,0,0,0,1)),(-1,(0,0,0,1,1,0)),(-2,(0,0,0,1,1,1)),(-6,(0,0,1,0,0,-1)),(-2,(0,0,1,0,0,0)),(2,(0,0,1,1,1,0)),(-2,(0,1,-1,0,-1,0)),(-6,(0,1,-1,0,-1,1)),(5,(0,1,-1,0,0,0)),(3,(0,1,-1,0,0,1)),(-1,(0,1,-1,1,0,1)),(-1,(0,1,0,-1,-1,-1)),(-1,(0,1,0,-1,-1,0)),(-2,(0,1,0,0,-1,-1)),(-17,(0,1,0,0,-1,0)),(-2,(0,1,0,0,-1,1)),(3,(0,1,0,0,0,-1))]
def typedRow778 : LPoly := [(17,(0,1,0,0,0,0)),(3,(0,1,0,0,0,1)),(-1,(0,1,0,1,0,0)),(-2,(0,1,0,1,0,1)),(-1,(0,1,1,-1,-1,-1)),(-6,(0,1,1,0,-1,-1)),(-2,(0,1,1,0,-1,0)),(3,(0,1,1,0,0,-1)),(5,(0,1,1,0,0,0)),(2,(0,1,1,1,0,0)),(-1,(1,0,-1,0,0,1)),(-2,(1,0,0,0,0,0)),(-1,(1,0,0,0,0,1)),(-1,(1,0,1,0,0,-1)),(-1,(1,0,1,0,0,0)),(-2,(1,1,-1,-1,-1,0)),(-1,(1,1,-1,0,-1,1)),(3,(1,1,-1,0,0,1)),(1,(1,1,0,-1,-1,-1)),(-6,(1,1,0,-1,-1,0))]
def typedRow779 : LPoly := [(-2,(1,1,0,0,-1,0)),(-1,(1,1,0,0,-1,1)),(9,(1,1,0,0,0,0)),(3,(1,1,0,0,0,1)),(-4,(1,1,1,-1,-1,-1)),(-1,(1,1,1,0,-1,-1)),(-1,(1,1,1,0,-1,0)),(3,(1,1,1,0,0,-1)),(5,(1,1,1,0,0,0))]
def typedRow780 : LPoly := ((typedRow776++typedRow777)++(typedRow778++typedRow779))
def SixDet37RootTerm2Val : UPoly := [(2,typedRow755),(3,typedRow756),(4,typedRow757),(5,typedRow758),(6,typedRow759),(7,typedRow762),(8,typedRow766),(9,typedRow770),(10,typedRow775),(11,typedRow780)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet37RootTerm2Eq : negUP (mulEntry (Entry.off (0, 1, 0, 0, 0, 0)) SixDet37S1_0_1_2_4_5_6_7_8_9_10Val) = SixDet37RootTerm2Val := by decide +kernel

def typedRow781 : LPoly := [(-1,(0,0,0,0,0,0))]
def typedRow782 : LPoly := [(1,(0,-1,0,0,0,0)),(-22,(0,0,0,0,0,0))]
def typedRow783 : LPoly := [(17,(0,-1,0,0,0,0)),(-199,(0,0,0,0,0,0))]
def typedRow784 : LPoly := [(1,(-1,-1,0,0,0,0)),(-1,(-1,0,0,1,0,0)),(114,(0,-1,0,0,0,0)),(-1,(0,-1,0,0,1,0)),(-1,(0,0,-1,0,0,0)),(-1,(0,0,-1,0,0,1)),(1,(0,0,0,0,-1,0)),(-962,(0,0,0,0,0,0)),(-1,(0,0,1,0,0,-1)),(-1,(0,0,1,0,0,0)),(-1,(0,1,0,0,-1,0)),(1,(1,-1,0,-1,0,0)),(-1,(1,0,0,-1,0,0))]
def typedRow785 : LPoly := [(12,(-1,-1,0,0,0,0)),(-11,(-1,0,0,1,0,0)),(1,(0,-1,-1,0,0,0)),(1,(0,-1,-1,0,0,1)),(-1,(0,-1,0,-1,0,0)),(387,(0,-1,0,0,0,0)),(-14,(0,-1,0,0,1,0)),(1,(0,-1,1,0,0,-1)),(1,(0,-1,1,0,0,0)),(-12,(0,0,-1,0,0,0)),(-13,(0,0,-1,0,0,1)),(13,(0,0,0,0,-1,0)),(-2704,(0,0,0,0,0,0)),(-13,(0,0,1,0,0,-1)),(-12,(0,0,1,0,0,0)),(-14,(0,1,0,0,-1,0)),(10,(1,-1,0,-1,0,0)),(-1,(1,0,0,-1,-1,0)),(-11,(1,0,0,-1,0,0))]
def typedRow786 : LPoly := [(1,(-1,-1,-1,0,0,0)),(52,(-1,-1,0,0,0,0)),(-1,(-1,-1,0,1,1,0)),(-1,(-1,0,-1,1,0,1)),(1,(-1,0,0,0,-1,0)),(-46,(-1,0,0,1,0,0)),(-1,(-1,0,1,1,0,0)),(1,(0,-1,-1,-1,0,0)),(8,(0,-1,-1,0,0,0)),(8,(0,-1,-1,0,0,1)),(-7,(0,-1,0,-1,0,0)),(709,(0,-1,0,0,0,0)),(-72,(0,-1,0,0,1,0)),(8,(0,-1,1,0,0,-1)),(8,(0,-1,1,0,0,0)),(-53,(0,0,-1,0,0,0)),(-63,(0,0,-1,0,0,1)),(1,(0,0,0,-1,-1,0)),(61,(0,0,0,0,-1,0)),(-1,(0,0,0,0,0,-1))]
def typedRow787 : LPoly := [(-4504,(0,0,0,0,0,0)),(-1,(0,0,0,0,0,1)),(-63,(0,0,1,0,0,-1)),(-53,(0,0,1,0,0,0)),(-72,(0,1,0,0,-1,0)),(1,(1,-1,-1,-1,0,0)),(37,(1,-1,0,-1,0,0)),(1,(1,-1,1,-1,0,-1)),(-1,(1,0,-1,-1,0,0)),(-8,(1,0,0,-1,-1,0)),(-46,(1,0,0,-1,0,0)),(-1,(1,0,1,-1,0,-1)),(-1,(1,1,0,-1,-1,0))]
def typedRow788 : LPoly := (typedRow786++typedRow787)
def typedRow789 : LPoly := [(7,(-1,-1,-1,0,0,0)),(1,(-1,-1,-1,0,0,1)),(100,(-1,-1,0,0,0,0)),(-8,(-1,-1,0,1,1,0)),(1,(-1,-1,1,0,0,-1)),(-7,(-1,0,-1,1,0,1)),(8,(-1,0,0,0,-1,0)),(-91,(-1,0,0,1,0,0)),(1,(-1,0,0,1,0,1)),(-6,(-1,0,1,1,0,0)),(5,(0,-1,-1,-1,0,0)),(22,(0,-1,-1,0,0,0)),(21,(0,-1,-1,0,0,1)),(-1,(0,-1,-1,0,1,0)),(-1,(0,-1,-1,0,1,1)),(-1,(0,-1,0,-1,0,-1)),(-16,(0,-1,0,-1,0,0)),(1,(0,-1,0,0,0,-1)),(692,(0,-1,0,0,0,0)),(1,(0,-1,0,0,0,1))]
def typedRow790 : LPoly := [(-170,(0,-1,0,0,1,0)),(-1,(0,-1,1,-1,0,-1)),(21,(0,-1,1,0,0,-1)),(22,(0,-1,1,0,0,0)),(-1,(0,-1,1,0,1,-1)),(-1,(0,-1,1,0,1,0)),(-1,(0,0,-1,-1,-1,0)),(1,(0,0,-1,0,-1,0)),(1,(0,0,-1,0,-1,1)),(-109,(0,0,-1,0,0,0)),(-142,(0,0,-1,0,0,1)),(6,(0,0,0,-1,-1,0)),(127,(0,0,0,0,-1,0)),(-8,(0,0,0,0,0,-1)),(-4340,(0,0,0,0,0,0)),(-8,(0,0,0,0,0,1)),(1,(0,0,1,0,-1,-1)),(1,(0,0,1,0,-1,0)),(-142,(0,0,1,0,0,-1)),(-109,(0,0,1,0,0,0))]
def typedRow791 : LPoly := [(-1,(0,1,-1,0,-1,0)),(-1,(0,1,-1,0,-1,1)),(-170,(0,1,0,0,-1,0)),(-1,(0,1,1,0,-1,-1)),(-1,(0,1,1,0,-1,0)),(5,(1,-1,-1,-1,0,0)),(-1,(1,-1,0,-1,0,-1)),(62,(1,-1,0,-1,0,0)),(6,(1,-1,1,-1,0,-1)),(-1,(1,0,-1,-1,-1,0)),(-6,(1,0,-1,-1,0,0)),(-21,(1,0,0,-1,-1,0)),(1,(1,0,0,-1,0,-1)),(-91,(1,0,0,-1,0,0)),(-1,(1,0,1,-1,-1,-1)),(-7,(1,0,1,-1,0,-1)),(-8,(1,1,0,-1,-1,0))]
def typedRow792 : LPoly := (typedRow789++(typedRow790++typedRow791))
def typedRow793 : LPoly := [(15,(-1,-1,-1,0,0,0)),(4,(-1,-1,-1,0,0,1)),(-1,(-1,-1,-1,1,1,1)),(1,(-1,-1,0,0,0,-1)),(84,(-1,-1,0,0,0,0)),(-21,(-1,-1,0,1,1,0)),(4,(-1,-1,1,0,0,-1)),(-1,(-1,-1,1,1,1,0)),(1,(-1,0,-1,0,-1,0)),(-16,(-1,0,-1,1,0,1)),(19,(-1,0,0,0,-1,0)),(-86,(-1,0,0,1,0,0)),(4,(-1,0,0,1,0,1)),(-12,(-1,0,1,1,0,0)),(8,(0,-1,-1,-1,0,0)),(25,(0,-1,-1,0,0,0)),(21,(0,-1,-1,0,0,1)),(-4,(0,-1,-1,0,1,0)),(-6,(0,-1,-1,0,1,1)),(-4,(0,-1,0,-1,0,-1))]
def typedRow794 : LPoly := [(-13,(0,-1,0,-1,0,0)),(4,(0,-1,0,0,0,-1)),(333,(0,-1,0,0,0,0)),(4,(0,-1,0,0,0,1)),(-188,(0,-1,0,0,1,0)),(-3,(0,-1,1,-1,0,-1)),(21,(0,-1,1,0,0,-1)),(25,(0,-1,1,0,0,0)),(-6,(0,-1,1,0,1,-1)),(-4,(0,-1,1,0,1,0)),(-4,(0,0,-1,-1,-1,0)),(4,(0,0,-1,0,-1,0)),(5,(0,0,-1,0,-1,1)),(-108,(0,0,-1,0,0,0)),(-153,(0,0,-1,0,0,1)),(1,(0,0,0,-1,-1,-1)),(11,(0,0,0,-1,-1,0)),(116,(0,0,0,0,-1,0)),(-20,(0,0,0,0,0,-1)),(-2253,(0,0,0,0,0,0))]
def typedRow795 : LPoly := [(-20,(0,0,0,0,0,1)),(1,(0,0,1,-1,-1,-1)),(5,(0,0,1,0,-1,-1)),(4,(0,0,1,0,-1,0)),(-153,(0,0,1,0,0,-1)),(-108,(0,0,1,0,0,0)),(-4,(0,1,-1,0,-1,0)),(-6,(0,1,-1,0,-1,1)),(-188,(0,1,0,0,-1,0)),(-6,(0,1,1,0,-1,-1)),(-4,(0,1,1,0,-1,0)),(8,(1,-1,-1,-1,0,0)),(-3,(1,-1,0,-1,0,-1)),(45,(1,-1,0,-1,0,0)),(11,(1,-1,1,-1,0,-1)),(-3,(1,0,-1,-1,-1,0)),(-12,(1,0,-1,-1,0,0)),(1,(1,0,0,-1,-1,-1)),(-20,(1,0,0,-1,-1,0)),(4,(1,0,0,-1,0,-1))]
def typedRow796 : LPoly := [(-86,(1,0,0,-1,0,0)),(-4,(1,0,1,-1,-1,-1)),(-16,(1,0,1,-1,0,-1)),(-1,(1,1,-1,-1,-1,0)),(-21,(1,1,0,-1,-1,0)),(-1,(1,1,1,-1,-1,-1))]
def typedRow797 : LPoly := ((typedRow793++typedRow794)++(typedRow795++typedRow796))
def typedRow798 : LPoly := [(10,(-1,-1,-1,0,0,0)),(4,(-1,-1,-1,0,0,1)),(-4,(-1,-1,-1,1,1,1)),(3,(-1,-1,0,0,0,-1)),(26,(-1,-1,0,0,0,0)),(-20,(-1,-1,0,1,1,0)),(1,(-1,-1,0,1,1,1)),(4,(-1,-1,1,0,0,-1)),(-3,(-1,-1,1,1,1,0)),(3,(-1,0,-1,0,-1,0)),(1,(-1,0,-1,0,-1,1)),(-13,(-1,0,-1,1,0,1)),(14,(-1,0,0,0,-1,0)),(-35,(-1,0,0,1,0,0)),(4,(-1,0,0,1,0,1)),(1,(-1,0,1,0,-1,-1)),(-9,(-1,0,1,1,0,0)),(4,(0,-1,-1,-1,0,0)),(11,(0,-1,-1,0,0,0)),(8,(0,-1,-1,0,0,1))]
def typedRow799 : LPoly := [(-4,(0,-1,-1,0,1,0)),(-9,(0,-1,-1,0,1,1)),(-4,(0,-1,0,-1,0,-1)),(-2,(0,-1,0,-1,0,0)),(4,(0,-1,0,0,0,-1)),(65,(0,-1,0,0,0,0)),(4,(0,-1,0,0,0,1)),(-1,(0,-1,0,0,1,-1)),(-88,(0,-1,0,0,1,0)),(-1,(0,-1,0,0,1,1)),(-2,(0,-1,1,-1,0,-1)),(8,(0,-1,1,0,0,-1)),(11,(0,-1,1,0,0,0)),(-9,(0,-1,1,0,1,-1)),(-4,(0,-1,1,0,1,0)),(-4,(0,0,-1,-1,-1,0)),(4,(0,0,-1,0,-1,0)),(5,(0,0,-1,0,-1,1)),(-48,(0,0,-1,0,0,0)),(-73,(0,0,-1,0,0,1))]
def typedRow800 : LPoly := [(3,(0,0,0,-1,-1,-1)),(7,(0,0,0,-1,-1,0)),(1,(0,0,0,0,-1,-1)),(40,(0,0,0,0,-1,0)),(1,(0,0,0,0,-1,1)),(-18,(0,0,0,0,0,-1)),(-540,(0,0,0,0,0,0)),(-18,(0,0,0,0,0,1)),(2,(0,0,1,-1,-1,-1)),(5,(0,0,1,0,-1,-1)),(4,(0,0,1,0,-1,0)),(-73,(0,0,1,0,0,-1)),(-48,(0,0,1,0,0,0)),(-4,(0,1,-1,0,-1,0)),(-9,(0,1,-1,0,-1,1)),(-1,(0,1,0,0,-1,-1)),(-88,(0,1,0,0,-1,0)),(-1,(0,1,0,0,-1,1)),(-9,(0,1,1,0,-1,-1)),(-4,(0,1,1,0,-1,0))]
def typedRow801 : LPoly := [(4,(1,-1,-1,-1,0,0)),(-2,(1,-1,0,-1,0,-1)),(10,(1,-1,0,-1,0,0)),(6,(1,-1,1,-1,0,-1)),(-2,(1,0,-1,-1,-1,0)),(-9,(1,0,-1,-1,0,0)),(1,(1,0,0,-1,-1,-1)),(-5,(1,0,0,-1,-1,0)),(4,(1,0,0,-1,0,-1)),(-35,(1,0,0,-1,0,0)),(-3,(1,0,1,-1,-1,-1)),(-13,(1,0,1,-1,0,-1)),(-3,(1,1,-1,-1,-1,0)),(1,(1,1,0,-1,-1,-1)),(-20,(1,1,0,-1,-1,0)),(-4,(1,1,1,-1,-1,-1))]
def typedRow802 : LPoly := ((typedRow798++typedRow799)++(typedRow800++typedRow801))
def typedRow803 : LPoly := [(1,(-1,-1,-1,0,0,0)),(1,(-1,-1,-1,0,0,1)),(-3,(-1,-1,-1,1,1,1)),(1,(-1,-1,0,0,0,-1)),(2,(-1,-1,0,0,0,0)),(-5,(-1,-1,0,1,1,0)),(1,(-1,-1,0,1,1,1)),(1,(-1,-1,1,0,0,-1)),(-2,(-1,-1,1,1,1,0)),(1,(-1,0,-1,0,-1,0)),(1,(-1,0,-1,0,-1,1)),(-3,(-1,0,-1,1,0,1)),(1,(-1,0,0,0,-1,-1)),(2,(-1,0,0,0,-1,0)),(-5,(-1,0,0,1,0,0)),(1,(-1,0,0,1,0,1)),(1,(-1,0,1,0,-1,-1)),(-2,(-1,0,1,1,0,0)),(1,(0,-1,-1,0,0,0)),(1,(0,-1,-1,0,0,1))]
def typedRow804 : LPoly := [(-1,(0,-1,-1,0,1,0)),(-4,(0,-1,-1,0,1,1)),(1,(0,-1,0,0,0,-1)),(3,(0,-1,0,0,0,0)),(1,(0,-1,0,0,0,1)),(-1,(0,-1,0,0,1,-1)),(-12,(0,-1,0,0,1,0)),(-1,(0,-1,0,0,1,1)),(1,(0,-1,1,0,0,-1)),(1,(0,-1,1,0,0,0)),(-4,(0,-1,1,0,1,-1)),(-1,(0,-1,1,0,1,0)),(1,(0,0,-1,0,-1,0)),(1,(0,0,-1,0,-1,1)),(-7,(0,0,-1,0,0,0)),(-11,(0,0,-1,0,0,1)),(1,(0,0,0,-1,-1,-1)),(1,(0,0,0,-1,-1,0)),(1,(0,0,0,0,-1,-1)),(3,(0,0,0,0,-1,0))]
def typedRow805 : LPoly := [(1,(0,0,0,0,-1,1)),(-5,(0,0,0,0,0,-1)),(-41,(0,0,0,0,0,0)),(-5,(0,0,0,0,0,1)),(1,(0,0,1,-1,-1,-1)),(1,(0,0,1,0,-1,-1)),(1,(0,0,1,0,-1,0)),(-11,(0,0,1,0,0,-1)),(-7,(0,0,1,0,0,0)),(-1,(0,1,-1,0,-1,0)),(-4,(0,1,-1,0,-1,1)),(-1,(0,1,0,0,-1,-1)),(-12,(0,1,0,0,-1,0)),(-1,(0,1,0,0,-1,1)),(-4,(0,1,1,0,-1,-1)),(-1,(0,1,1,0,-1,0)),(-2,(1,0,-1,-1,0,0)),(1,(1,0,0,-1,0,-1)),(-5,(1,0,0,-1,0,0)),(-3,(1,0,1,-1,0,-1))]
def typedRow806 : LPoly := [(-2,(1,1,-1,-1,-1,0)),(1,(1,1,0,-1,-1,-1)),(-5,(1,1,0,-1,-1,0)),(-3,(1,1,1,-1,-1,-1))]
def typedRow807 : LPoly := ((typedRow803++typedRow804)++(typedRow805++typedRow806))
def SixDet37RootTerm3Val : UPoly := [(2,typedRow781),(3,typedRow782),(4,typedRow783),(5,typedRow784),(6,typedRow785),(7,typedRow788),(8,typedRow792),(9,typedRow797),(10,typedRow802),(11,typedRow807)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet37RootTerm3Eq : mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) SixDet37S1_0_1_2_3_5_6_7_8_9_10Val = SixDet37RootTerm3Val := by decide +kernel

def typedRow808 : LPoly := [(-1,(0,0,0,0,0,0))]
def typedRow809 : LPoly := [(1,(0,-1,0,0,0,0)),(-22,(0,0,0,0,0,0))]
def typedRow810 : LPoly := [(17,(0,-1,0,0,0,0)),(-199,(0,0,0,0,0,0))]
def typedRow811 : LPoly := [(1,(-1,-1,0,0,0,0)),(-1,(-1,0,0,1,0,0)),(114,(0,-1,0,0,0,0)),(-1,(0,-1,0,0,1,0)),(-1,(0,0,-1,0,0,0)),(-1,(0,0,-1,0,0,1)),(1,(0,0,0,0,-1,0)),(-962,(0,0,0,0,0,0)),(-1,(0,0,1,0,0,-1)),(-1,(0,0,1,0,0,0)),(-1,(0,1,0,0,-1,0)),(1,(1,-1,0,-1,0,0)),(-1,(1,0,0,-1,0,0))]
def typedRow812 : LPoly := [(12,(-1,-1,0,0,0,0)),(-11,(-1,0,0,1,0,0)),(1,(0,-1,-1,0,0,0)),(1,(0,-1,-1,0,0,1)),(-1,(0,-1,0,-1,0,0)),(387,(0,-1,0,0,0,0)),(-14,(0,-1,0,0,1,0)),(1,(0,-1,1,0,0,-1)),(1,(0,-1,1,0,0,0)),(-12,(0,0,-1,0,0,0)),(-13,(0,0,-1,0,0,1)),(13,(0,0,0,0,-1,0)),(-2704,(0,0,0,0,0,0)),(-13,(0,0,1,0,0,-1)),(-12,(0,0,1,0,0,0)),(-14,(0,1,0,0,-1,0)),(10,(1,-1,0,-1,0,0)),(-1,(1,0,0,-1,-1,0)),(-11,(1,0,0,-1,0,0))]
def typedRow813 : LPoly := [(1,(-1,-1,-1,0,0,0)),(52,(-1,-1,0,0,0,0)),(-1,(-1,-1,0,1,1,0)),(-1,(-1,0,-1,1,0,1)),(1,(-1,0,0,0,-1,0)),(-46,(-1,0,0,1,0,0)),(-1,(-1,0,1,1,0,0)),(1,(0,-1,-1,-1,0,0)),(8,(0,-1,-1,0,0,0)),(8,(0,-1,-1,0,0,1)),(-7,(0,-1,0,-1,0,0)),(709,(0,-1,0,0,0,0)),(-72,(0,-1,0,0,1,0)),(8,(0,-1,1,0,0,-1)),(8,(0,-1,1,0,0,0)),(-53,(0,0,-1,0,0,0)),(-63,(0,0,-1,0,0,1)),(1,(0,0,0,-1,-1,0)),(61,(0,0,0,0,-1,0)),(-1,(0,0,0,0,0,-1))]
def typedRow814 : LPoly := [(-4504,(0,0,0,0,0,0)),(-1,(0,0,0,0,0,1)),(-63,(0,0,1,0,0,-1)),(-53,(0,0,1,0,0,0)),(-72,(0,1,0,0,-1,0)),(1,(1,-1,-1,-1,0,0)),(37,(1,-1,0,-1,0,0)),(1,(1,-1,1,-1,0,-1)),(-1,(1,0,-1,-1,0,0)),(-8,(1,0,0,-1,-1,0)),(-46,(1,0,0,-1,0,0)),(-1,(1,0,1,-1,0,-1)),(-1,(1,1,0,-1,-1,0))]
def typedRow815 : LPoly := (typedRow813++typedRow814)
def typedRow816 : LPoly := [(7,(-1,-1,-1,0,0,0)),(1,(-1,-1,-1,0,0,1)),(100,(-1,-1,0,0,0,0)),(-8,(-1,-1,0,1,1,0)),(1,(-1,-1,1,0,0,-1)),(-7,(-1,0,-1,1,0,1)),(8,(-1,0,0,0,-1,0)),(-91,(-1,0,0,1,0,0)),(1,(-1,0,0,1,0,1)),(-6,(-1,0,1,1,0,0)),(5,(0,-1,-1,-1,0,0)),(22,(0,-1,-1,0,0,0)),(21,(0,-1,-1,0,0,1)),(-1,(0,-1,-1,0,1,0)),(-1,(0,-1,-1,0,1,1)),(-1,(0,-1,0,-1,0,-1)),(-16,(0,-1,0,-1,0,0)),(1,(0,-1,0,0,0,-1)),(692,(0,-1,0,0,0,0)),(1,(0,-1,0,0,0,1))]
def typedRow817 : LPoly := [(-170,(0,-1,0,0,1,0)),(-1,(0,-1,1,-1,0,-1)),(21,(0,-1,1,0,0,-1)),(22,(0,-1,1,0,0,0)),(-1,(0,-1,1,0,1,-1)),(-1,(0,-1,1,0,1,0)),(-1,(0,0,-1,-1,-1,0)),(1,(0,0,-1,0,-1,0)),(1,(0,0,-1,0,-1,1)),(-109,(0,0,-1,0,0,0)),(-142,(0,0,-1,0,0,1)),(6,(0,0,0,-1,-1,0)),(127,(0,0,0,0,-1,0)),(-8,(0,0,0,0,0,-1)),(-4340,(0,0,0,0,0,0)),(-8,(0,0,0,0,0,1)),(1,(0,0,1,0,-1,-1)),(1,(0,0,1,0,-1,0)),(-142,(0,0,1,0,0,-1)),(-109,(0,0,1,0,0,0))]
def typedRow818 : LPoly := [(-1,(0,1,-1,0,-1,0)),(-1,(0,1,-1,0,-1,1)),(-170,(0,1,0,0,-1,0)),(-1,(0,1,1,0,-1,-1)),(-1,(0,1,1,0,-1,0)),(5,(1,-1,-1,-1,0,0)),(-1,(1,-1,0,-1,0,-1)),(62,(1,-1,0,-1,0,0)),(6,(1,-1,1,-1,0,-1)),(-1,(1,0,-1,-1,-1,0)),(-6,(1,0,-1,-1,0,0)),(-21,(1,0,0,-1,-1,0)),(1,(1,0,0,-1,0,-1)),(-91,(1,0,0,-1,0,0)),(-1,(1,0,1,-1,-1,-1)),(-7,(1,0,1,-1,0,-1)),(-8,(1,1,0,-1,-1,0))]
def typedRow819 : LPoly := (typedRow816++(typedRow817++typedRow818))
def typedRow820 : LPoly := [(15,(-1,-1,-1,0,0,0)),(4,(-1,-1,-1,0,0,1)),(-1,(-1,-1,-1,1,1,1)),(1,(-1,-1,0,0,0,-1)),(84,(-1,-1,0,0,0,0)),(-21,(-1,-1,0,1,1,0)),(4,(-1,-1,1,0,0,-1)),(-1,(-1,-1,1,1,1,0)),(1,(-1,0,-1,0,-1,0)),(-16,(-1,0,-1,1,0,1)),(19,(-1,0,0,0,-1,0)),(-86,(-1,0,0,1,0,0)),(4,(-1,0,0,1,0,1)),(-12,(-1,0,1,1,0,0)),(8,(0,-1,-1,-1,0,0)),(25,(0,-1,-1,0,0,0)),(21,(0,-1,-1,0,0,1)),(-4,(0,-1,-1,0,1,0)),(-6,(0,-1,-1,0,1,1)),(-4,(0,-1,0,-1,0,-1))]
def typedRow821 : LPoly := [(-13,(0,-1,0,-1,0,0)),(4,(0,-1,0,0,0,-1)),(333,(0,-1,0,0,0,0)),(4,(0,-1,0,0,0,1)),(-188,(0,-1,0,0,1,0)),(-3,(0,-1,1,-1,0,-1)),(21,(0,-1,1,0,0,-1)),(25,(0,-1,1,0,0,0)),(-6,(0,-1,1,0,1,-1)),(-4,(0,-1,1,0,1,0)),(-4,(0,0,-1,-1,-1,0)),(4,(0,0,-1,0,-1,0)),(5,(0,0,-1,0,-1,1)),(-108,(0,0,-1,0,0,0)),(-153,(0,0,-1,0,0,1)),(1,(0,0,0,-1,-1,-1)),(11,(0,0,0,-1,-1,0)),(116,(0,0,0,0,-1,0)),(-20,(0,0,0,0,0,-1)),(-2253,(0,0,0,0,0,0))]
def typedRow822 : LPoly := [(-20,(0,0,0,0,0,1)),(1,(0,0,1,-1,-1,-1)),(5,(0,0,1,0,-1,-1)),(4,(0,0,1,0,-1,0)),(-153,(0,0,1,0,0,-1)),(-108,(0,0,1,0,0,0)),(-4,(0,1,-1,0,-1,0)),(-6,(0,1,-1,0,-1,1)),(-188,(0,1,0,0,-1,0)),(-6,(0,1,1,0,-1,-1)),(-4,(0,1,1,0,-1,0)),(8,(1,-1,-1,-1,0,0)),(-3,(1,-1,0,-1,0,-1)),(45,(1,-1,0,-1,0,0)),(11,(1,-1,1,-1,0,-1)),(-3,(1,0,-1,-1,-1,0)),(-12,(1,0,-1,-1,0,0)),(1,(1,0,0,-1,-1,-1)),(-20,(1,0,0,-1,-1,0)),(4,(1,0,0,-1,0,-1))]
def typedRow823 : LPoly := [(-86,(1,0,0,-1,0,0)),(-4,(1,0,1,-1,-1,-1)),(-16,(1,0,1,-1,0,-1)),(-1,(1,1,-1,-1,-1,0)),(-21,(1,1,0,-1,-1,0)),(-1,(1,1,1,-1,-1,-1))]
def typedRow824 : LPoly := ((typedRow820++typedRow821)++(typedRow822++typedRow823))
def typedRow825 : LPoly := [(10,(-1,-1,-1,0,0,0)),(4,(-1,-1,-1,0,0,1)),(-4,(-1,-1,-1,1,1,1)),(3,(-1,-1,0,0,0,-1)),(26,(-1,-1,0,0,0,0)),(-20,(-1,-1,0,1,1,0)),(1,(-1,-1,0,1,1,1)),(4,(-1,-1,1,0,0,-1)),(-3,(-1,-1,1,1,1,0)),(3,(-1,0,-1,0,-1,0)),(1,(-1,0,-1,0,-1,1)),(-13,(-1,0,-1,1,0,1)),(14,(-1,0,0,0,-1,0)),(-35,(-1,0,0,1,0,0)),(4,(-1,0,0,1,0,1)),(1,(-1,0,1,0,-1,-1)),(-9,(-1,0,1,1,0,0)),(4,(0,-1,-1,-1,0,0)),(11,(0,-1,-1,0,0,0)),(8,(0,-1,-1,0,0,1))]
def typedRow826 : LPoly := [(-4,(0,-1,-1,0,1,0)),(-9,(0,-1,-1,0,1,1)),(-4,(0,-1,0,-1,0,-1)),(-2,(0,-1,0,-1,0,0)),(4,(0,-1,0,0,0,-1)),(65,(0,-1,0,0,0,0)),(4,(0,-1,0,0,0,1)),(-1,(0,-1,0,0,1,-1)),(-88,(0,-1,0,0,1,0)),(-1,(0,-1,0,0,1,1)),(-2,(0,-1,1,-1,0,-1)),(8,(0,-1,1,0,0,-1)),(11,(0,-1,1,0,0,0)),(-9,(0,-1,1,0,1,-1)),(-4,(0,-1,1,0,1,0)),(-4,(0,0,-1,-1,-1,0)),(4,(0,0,-1,0,-1,0)),(5,(0,0,-1,0,-1,1)),(-48,(0,0,-1,0,0,0)),(-73,(0,0,-1,0,0,1))]
def typedRow827 : LPoly := [(3,(0,0,0,-1,-1,-1)),(7,(0,0,0,-1,-1,0)),(1,(0,0,0,0,-1,-1)),(40,(0,0,0,0,-1,0)),(1,(0,0,0,0,-1,1)),(-18,(0,0,0,0,0,-1)),(-540,(0,0,0,0,0,0)),(-18,(0,0,0,0,0,1)),(2,(0,0,1,-1,-1,-1)),(5,(0,0,1,0,-1,-1)),(4,(0,0,1,0,-1,0)),(-73,(0,0,1,0,0,-1)),(-48,(0,0,1,0,0,0)),(-4,(0,1,-1,0,-1,0)),(-9,(0,1,-1,0,-1,1)),(-1,(0,1,0,0,-1,-1)),(-88,(0,1,0,0,-1,0)),(-1,(0,1,0,0,-1,1)),(-9,(0,1,1,0,-1,-1)),(-4,(0,1,1,0,-1,0))]
def typedRow828 : LPoly := [(4,(1,-1,-1,-1,0,0)),(-2,(1,-1,0,-1,0,-1)),(10,(1,-1,0,-1,0,0)),(6,(1,-1,1,-1,0,-1)),(-2,(1,0,-1,-1,-1,0)),(-9,(1,0,-1,-1,0,0)),(1,(1,0,0,-1,-1,-1)),(-5,(1,0,0,-1,-1,0)),(4,(1,0,0,-1,0,-1)),(-35,(1,0,0,-1,0,0)),(-3,(1,0,1,-1,-1,-1)),(-13,(1,0,1,-1,0,-1)),(-3,(1,1,-1,-1,-1,0)),(1,(1,1,0,-1,-1,-1)),(-20,(1,1,0,-1,-1,0)),(-4,(1,1,1,-1,-1,-1))]
def typedRow829 : LPoly := ((typedRow825++typedRow826)++(typedRow827++typedRow828))
def typedRow830 : LPoly := [(1,(-1,-1,-1,0,0,0)),(1,(-1,-1,-1,0,0,1)),(-3,(-1,-1,-1,1,1,1)),(1,(-1,-1,0,0,0,-1)),(2,(-1,-1,0,0,0,0)),(-5,(-1,-1,0,1,1,0)),(1,(-1,-1,0,1,1,1)),(1,(-1,-1,1,0,0,-1)),(-2,(-1,-1,1,1,1,0)),(1,(-1,0,-1,0,-1,0)),(1,(-1,0,-1,0,-1,1)),(-3,(-1,0,-1,1,0,1)),(1,(-1,0,0,0,-1,-1)),(2,(-1,0,0,0,-1,0)),(-5,(-1,0,0,1,0,0)),(1,(-1,0,0,1,0,1)),(1,(-1,0,1,0,-1,-1)),(-2,(-1,0,1,1,0,0)),(1,(0,-1,-1,0,0,0)),(1,(0,-1,-1,0,0,1))]
def typedRow831 : LPoly := [(-1,(0,-1,-1,0,1,0)),(-4,(0,-1,-1,0,1,1)),(1,(0,-1,0,0,0,-1)),(3,(0,-1,0,0,0,0)),(1,(0,-1,0,0,0,1)),(-1,(0,-1,0,0,1,-1)),(-12,(0,-1,0,0,1,0)),(-1,(0,-1,0,0,1,1)),(1,(0,-1,1,0,0,-1)),(1,(0,-1,1,0,0,0)),(-4,(0,-1,1,0,1,-1)),(-1,(0,-1,1,0,1,0)),(1,(0,0,-1,0,-1,0)),(1,(0,0,-1,0,-1,1)),(-7,(0,0,-1,0,0,0)),(-11,(0,0,-1,0,0,1)),(1,(0,0,0,-1,-1,-1)),(1,(0,0,0,-1,-1,0)),(1,(0,0,0,0,-1,-1)),(3,(0,0,0,0,-1,0))]
def typedRow832 : LPoly := [(1,(0,0,0,0,-1,1)),(-5,(0,0,0,0,0,-1)),(-41,(0,0,0,0,0,0)),(-5,(0,0,0,0,0,1)),(1,(0,0,1,-1,-1,-1)),(1,(0,0,1,0,-1,-1)),(1,(0,0,1,0,-1,0)),(-11,(0,0,1,0,0,-1)),(-7,(0,0,1,0,0,0)),(-1,(0,1,-1,0,-1,0)),(-4,(0,1,-1,0,-1,1)),(-1,(0,1,0,0,-1,-1)),(-12,(0,1,0,0,-1,0)),(-1,(0,1,0,0,-1,1)),(-4,(0,1,1,0,-1,-1)),(-1,(0,1,1,0,-1,0)),(-2,(1,0,-1,-1,0,0)),(1,(1,0,0,-1,0,-1)),(-5,(1,0,0,-1,0,0)),(-3,(1,0,1,-1,0,-1))]
def typedRow833 : LPoly := [(-2,(1,1,-1,-1,-1,0)),(1,(1,1,0,-1,-1,-1)),(-5,(1,1,0,-1,-1,0)),(-3,(1,1,1,-1,-1,-1))]
def typedRow834 : LPoly := ((typedRow830++typedRow831)++(typedRow832++typedRow833))
def SixDet37RootSum3Val : UPoly := [(2,typedRow808),(3,typedRow809),(4,typedRow810),(5,typedRow811),(6,typedRow812),(7,typedRow815),(8,typedRow819),(9,typedRow824),(10,typedRow829),(11,typedRow834)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet37RootSum3Eq : addUP SixDet37RootTerm3Val [] = SixDet37RootSum3Val := by decide +kernel

def typedRow835 : LPoly := [(-2,(0,0,0,0,0,0))]
def typedRow836 : LPoly := [(1,(0,-1,0,0,0,0)),(-43,(0,0,0,0,0,0)),(1,(0,1,0,0,0,0))]
def typedRow837 : LPoly := [(17,(0,-1,0,0,0,0)),(-380,(0,0,0,0,0,0)),(-1,(0,1,0,0,-1,0)),(18,(0,1,0,0,0,0))]
def typedRow838 : LPoly := [(1,(-1,-1,0,0,0,0)),(-1,(-1,0,0,0,0,0)),(-1,(-1,0,0,1,0,0)),(1,(-1,1,0,1,0,0)),(114,(0,-1,0,0,0,0)),(-1,(0,-1,0,0,1,0)),(-2,(0,0,-1,0,0,0)),(-2,(0,0,-1,0,0,1)),(1,(0,0,0,0,-1,0)),(-1793,(0,0,0,0,0,0)),(-2,(0,0,1,0,0,-1)),(-2,(0,0,1,0,0,0)),(-18,(0,1,0,0,-1,0)),(130,(0,1,0,0,0,0)),(1,(1,-1,0,-1,0,0)),(-1,(1,0,0,-1,0,0)),(-1,(1,0,0,0,0,0)),(1,(1,1,0,0,0,0))]
def typedRow839 : LPoly := [(12,(-1,-1,0,0,0,0)),(-12,(-1,0,0,0,0,0)),(-11,(-1,0,0,1,0,0)),(11,(-1,1,0,1,0,0)),(1,(0,-1,-1,0,0,0)),(1,(0,-1,-1,0,0,1)),(-1,(0,-1,0,-1,0,0)),(387,(0,-1,0,0,0,0)),(-14,(0,-1,0,0,1,0)),(1,(0,-1,1,0,0,-1)),(1,(0,-1,1,0,0,0)),(-23,(0,0,-1,0,0,0)),(-25,(0,0,-1,0,0,1)),(13,(0,0,0,0,-1,0)),(-4908,(0,0,0,0,0,0)),(-25,(0,0,1,0,0,-1)),(-23,(0,0,1,0,0,0)),(1,(0,1,-1,0,0,0)),(1,(0,1,-1,0,0,1)),(-126,(0,1,0,0,-1,0))]
def typedRow840 : LPoly := [(486,(0,1,0,0,0,0)),(-1,(0,1,0,1,0,0)),(1,(0,1,1,0,0,-1)),(1,(0,1,1,0,0,0)),(10,(1,-1,0,-1,0,0)),(-1,(1,0,0,-1,-1,0)),(-11,(1,0,0,-1,0,0)),(-12,(1,0,0,0,0,0)),(-1,(1,1,0,-1,-1,0)),(13,(1,1,0,0,0,0))]
def typedRow841 : LPoly := (typedRow839++typedRow840)
def typedRow842 : LPoly := [(1,(-1,-1,-1,0,0,0)),(52,(-1,-1,0,0,0,0)),(-1,(-1,-1,0,1,1,0)),(-1,(-1,0,-1,0,0,0)),(-1,(-1,0,-1,1,0,1)),(1,(-1,0,0,0,-1,0)),(-52,(-1,0,0,0,0,0)),(-46,(-1,0,0,1,0,0)),(1,(-1,0,0,1,1,0)),(-1,(-1,0,1,1,0,0)),(1,(-1,1,-1,1,0,1)),(-1,(-1,1,0,0,-1,0)),(46,(-1,1,0,1,0,0)),(1,(-1,1,1,1,0,0)),(1,(0,-1,-1,-1,0,0)),(8,(0,-1,-1,0,0,0)),(8,(0,-1,-1,0,0,1)),(-7,(0,-1,0,-1,0,0)),(709,(0,-1,0,0,0,0)),(-72,(0,-1,0,0,1,0))]
def typedRow843 : LPoly := [(8,(0,-1,1,0,0,-1)),(8,(0,-1,1,0,0,0)),(-98,(0,0,-1,0,0,0)),(-116,(0,0,-1,0,0,1)),(1,(0,0,0,-1,-1,0)),(61,(0,0,0,0,-1,0)),(-2,(0,0,0,0,0,-1)),(-7927,(0,0,0,0,0,0)),(-2,(0,0,0,0,0,1)),(-116,(0,0,1,0,0,-1)),(-98,(0,0,1,0,0,0)),(-1,(0,1,-1,0,-1,0)),(-1,(0,1,-1,0,-1,1)),(9,(0,1,-1,0,0,0)),(9,(0,1,-1,0,0,1)),(-435,(0,1,0,0,-1,0)),(1011,(0,1,0,0,0,0)),(-8,(0,1,0,1,0,0)),(-1,(0,1,1,0,-1,-1)),(-1,(0,1,1,0,-1,0))]
def typedRow844 : LPoly := [(9,(0,1,1,0,0,-1)),(9,(0,1,1,0,0,0)),(1,(0,1,1,1,0,0)),(1,(1,-1,-1,-1,0,0)),(37,(1,-1,0,-1,0,0)),(1,(1,-1,1,-1,0,-1)),(-1,(1,0,-1,-1,0,0)),(-8,(1,0,0,-1,-1,0)),(-46,(1,0,0,-1,0,0)),(-52,(1,0,0,0,0,0)),(-1,(1,0,1,-1,0,-1)),(-1,(1,0,1,0,0,0)),(-11,(1,1,0,-1,-1,0)),(-1,(1,1,0,0,-1,0)),(63,(1,1,0,0,0,0)),(1,(1,1,1,0,0,0))]
def typedRow845 : LPoly := (typedRow842++(typedRow843++typedRow844))
def typedRow846 : LPoly := [(7,(-1,-1,-1,0,0,0)),(1,(-1,-1,-1,0,0,1)),(100,(-1,-1,0,0,0,0)),(-8,(-1,-1,0,1,1,0)),(1,(-1,-1,1,0,0,-1)),(-7,(-1,0,-1,0,0,0)),(-1,(-1,0,-1,0,0,1)),(-7,(-1,0,-1,1,0,1)),(8,(-1,0,0,0,-1,0)),(-100,(-1,0,0,0,0,0)),(-91,(-1,0,0,1,0,0)),(1,(-1,0,0,1,0,1)),(8,(-1,0,0,1,1,0)),(-1,(-1,0,1,0,0,-1)),(-6,(-1,0,1,1,0,0)),(7,(-1,1,-1,1,0,1)),(-8,(-1,1,0,0,-1,0)),(91,(-1,1,0,1,0,0)),(-1,(-1,1,0,1,0,1)),(6,(-1,1,1,1,0,0))]
def typedRow847 : LPoly := [(5,(0,-1,-1,-1,0,0)),(22,(0,-1,-1,0,0,0)),(21,(0,-1,-1,0,0,1)),(-1,(0,-1,-1,0,1,0)),(-1,(0,-1,-1,0,1,1)),(-1,(0,-1,0,-1,0,-1)),(-16,(0,-1,0,-1,0,0)),(1,(0,-1,0,0,0,-1)),(692,(0,-1,0,0,0,0)),(1,(0,-1,0,0,0,1)),(-170,(0,-1,0,0,1,0)),(-1,(0,-1,1,-1,0,-1)),(21,(0,-1,1,0,0,-1)),(22,(0,-1,1,0,0,0)),(-1,(0,-1,1,0,1,-1)),(-1,(0,-1,1,0,1,0)),(-1,(0,0,-1,-1,-1,0)),(1,(0,0,-1,0,-1,0)),(1,(0,0,-1,0,-1,1)),(-193,(0,0,-1,0,0,0))]
def typedRow848 : LPoly := [(-249,(0,0,-1,0,0,1)),(6,(0,0,0,-1,-1,0)),(127,(0,0,0,0,-1,0)),(-15,(0,0,0,0,0,-1)),(-7355,(0,0,0,0,0,0)),(-15,(0,0,0,0,0,1)),(-1,(0,0,0,1,1,0)),(1,(0,0,1,0,-1,-1)),(1,(0,0,1,0,-1,0)),(-249,(0,0,1,0,0,-1)),(-193,(0,0,1,0,0,0)),(-8,(0,1,-1,0,-1,0)),(-10,(0,1,-1,0,-1,1)),(29,(0,1,-1,0,0,0)),(28,(0,1,-1,0,0,1)),(-1,(0,1,-1,1,0,1)),(-1,(0,1,0,-1,-1,0)),(-775,(0,1,0,0,-1,0)),(1,(0,1,0,0,0,-1)),(1171,(0,1,0,0,0,0))]
def typedRow849 : LPoly := [(1,(0,1,0,0,0,1)),(-22,(0,1,0,1,0,0)),(-1,(0,1,0,1,0,1)),(-10,(0,1,1,0,-1,-1)),(-8,(0,1,1,0,-1,0)),(28,(0,1,1,0,0,-1)),(29,(0,1,1,0,0,0)),(6,(0,1,1,1,0,0)),(5,(1,-1,-1,-1,0,0)),(-1,(1,-1,0,-1,0,-1)),(62,(1,-1,0,-1,0,0)),(6,(1,-1,1,-1,0,-1)),(-1,(1,0,-1,-1,-1,0)),(-6,(1,0,-1,-1,0,0)),(-1,(1,0,-1,0,0,1)),(-21,(1,0,0,-1,-1,0)),(1,(1,0,0,-1,0,-1)),(-91,(1,0,0,-1,0,0)),(-100,(1,0,0,0,0,0)),(-1,(1,0,1,-1,-1,-1))]
def typedRow850 : LPoly := [(-7,(1,0,1,-1,0,-1)),(-1,(1,0,1,0,0,-1)),(-7,(1,0,1,0,0,0)),(-1,(1,1,-1,-1,-1,0)),(1,(1,1,-1,0,0,1)),(-44,(1,1,0,-1,-1,0)),(-8,(1,1,0,0,-1,0)),(142,(1,1,0,0,0,0)),(-1,(1,1,1,-1,-1,-1)),(1,(1,1,1,0,0,-1)),(8,(1,1,1,0,0,0))]
def typedRow851 : LPoly := ((typedRow846++typedRow847)++(typedRow848++(typedRow849++typedRow850)))
def typedRow852 : LPoly := [(15,(-1,-1,-1,0,0,0)),(4,(-1,-1,-1,0,0,1)),(-1,(-1,-1,-1,1,1,1)),(1,(-1,-1,0,0,0,-1)),(84,(-1,-1,0,0,0,0)),(-21,(-1,-1,0,1,1,0)),(4,(-1,-1,1,0,0,-1)),(-1,(-1,-1,1,1,1,0)),(1,(-1,0,-1,0,-1,0)),(-15,(-1,0,-1,0,0,0)),(-4,(-1,0,-1,0,0,1)),(-16,(-1,0,-1,1,0,1)),(1,(-1,0,-1,1,1,1)),(19,(-1,0,0,0,-1,0)),(-1,(-1,0,0,0,0,-1)),(-84,(-1,0,0,0,0,0)),(-86,(-1,0,0,1,0,0)),(4,(-1,0,0,1,0,1)),(21,(-1,0,0,1,1,0)),(-4,(-1,0,1,0,0,-1))]
def typedRow853 : LPoly := [(-12,(-1,0,1,1,0,0)),(1,(-1,0,1,1,1,0)),(-1,(-1,1,-1,0,-1,0)),(16,(-1,1,-1,1,0,1)),(-19,(-1,1,0,0,-1,0)),(86,(-1,1,0,1,0,0)),(-4,(-1,1,0,1,0,1)),(12,(-1,1,1,1,0,0)),(8,(0,-1,-1,-1,0,0)),(25,(0,-1,-1,0,0,0)),(21,(0,-1,-1,0,0,1)),(-4,(0,-1,-1,0,1,0)),(-6,(0,-1,-1,0,1,1)),(-4,(0,-1,0,-1,0,-1)),(-13,(0,-1,0,-1,0,0)),(4,(0,-1,0,0,0,-1)),(333,(0,-1,0,0,0,0)),(4,(0,-1,0,0,0,1)),(-188,(0,-1,0,0,1,0)),(-3,(0,-1,1,-1,0,-1))]
def typedRow854 : LPoly := [(21,(0,-1,1,0,0,-1)),(25,(0,-1,1,0,0,0)),(-6,(0,-1,1,0,1,-1)),(-4,(0,-1,1,0,1,0)),(-4,(0,0,-1,-1,-1,0)),(4,(0,0,-1,0,-1,0)),(5,(0,0,-1,0,-1,1)),(-179,(0,0,-1,0,0,0)),(-253,(0,0,-1,0,0,1)),(1,(0,0,0,-1,-1,-1)),(11,(0,0,0,-1,-1,0)),(116,(0,0,0,0,-1,0)),(-35,(0,0,0,0,0,-1)),(-3642,(0,0,0,0,0,0)),(-35,(0,0,0,0,0,1)),(-5,(0,0,0,1,1,0)),(1,(0,0,1,-1,-1,-1)),(5,(0,0,1,0,-1,-1)),(4,(0,0,1,0,-1,0)),(-253,(0,0,1,0,0,-1))]
def typedRow855 : LPoly := [(-179,(0,0,1,0,0,0)),(1,(0,0,1,1,1,0)),(1,(0,1,-1,-1,-1,0)),(-19,(0,1,-1,0,-1,0)),(-31,(0,1,-1,0,-1,1)),(41,(0,1,-1,0,0,0)),(36,(0,1,-1,0,0,1)),(-4,(0,1,-1,1,0,1)),(-5,(0,1,0,-1,-1,0)),(-1,(0,1,0,0,-1,-1)),(-681,(0,1,0,0,-1,0)),(-1,(0,1,0,0,-1,1)),(5,(0,1,0,0,0,-1)),(715,(0,1,0,0,0,0)),(5,(0,1,0,0,0,1)),(-24,(0,1,0,1,0,0)),(-5,(0,1,0,1,0,1)),(-31,(0,1,1,0,-1,-1)),(-19,(0,1,1,0,-1,0)),(36,(0,1,1,0,0,-1))]
def typedRow856 : LPoly := [(41,(0,1,1,0,0,0)),(12,(0,1,1,1,0,0)),(8,(1,-1,-1,-1,0,0)),(-3,(1,-1,0,-1,0,-1)),(45,(1,-1,0,-1,0,0)),(11,(1,-1,1,-1,0,-1)),(-3,(1,0,-1,-1,-1,0)),(-12,(1,0,-1,-1,0,0)),(-4,(1,0,-1,0,0,1)),(1,(1,0,0,-1,-1,-1)),(-20,(1,0,0,-1,-1,0)),(4,(1,0,0,-1,0,-1)),(-86,(1,0,0,-1,0,0)),(-84,(1,0,0,0,0,0)),(-1,(1,0,0,0,0,1)),(-4,(1,0,1,-1,-1,-1)),(-16,(1,0,1,-1,0,-1)),(-4,(1,0,1,0,0,-1)),(-15,(1,0,1,0,0,0)),(-6,(1,1,-1,-1,-1,0))]
def typedRow857 : LPoly := [(5,(1,1,-1,0,0,1)),(1,(1,1,0,-1,-1,-1)),(-77,(1,1,0,-1,-1,0)),(-19,(1,1,0,0,-1,0)),(151,(1,1,0,0,0,0)),(1,(1,1,0,0,0,1)),(-7,(1,1,1,-1,-1,-1)),(-1,(1,1,1,0,-1,0)),(5,(1,1,1,0,0,-1)),(21,(1,1,1,0,0,0))]
def typedRow858 : LPoly := ((typedRow852++(typedRow853++typedRow854))++(typedRow855++(typedRow856++typedRow857)))
def typedRow859 : LPoly := [(10,(-1,-1,-1,0,0,0)),(4,(-1,-1,-1,0,0,1)),(-4,(-1,-1,-1,1,1,1)),(3,(-1,-1,0,0,0,-1)),(26,(-1,-1,0,0,0,0)),(-20,(-1,-1,0,1,1,0)),(1,(-1,-1,0,1,1,1)),(4,(-1,-1,1,0,0,-1)),(-3,(-1,-1,1,1,1,0)),(3,(-1,0,-1,0,-1,0)),(1,(-1,0,-1,0,-1,1)),(-10,(-1,0,-1,0,0,0)),(-4,(-1,0,-1,0,0,1)),(-13,(-1,0,-1,1,0,1)),(4,(-1,0,-1,1,1,1)),(14,(-1,0,0,0,-1,0)),(-3,(-1,0,0,0,0,-1)),(-26,(-1,0,0,0,0,0)),(-35,(-1,0,0,1,0,0)),(4,(-1,0,0,1,0,1))]
def typedRow860 : LPoly := [(20,(-1,0,0,1,1,0)),(-1,(-1,0,0,1,1,1)),(1,(-1,0,1,0,-1,-1)),(-4,(-1,0,1,0,0,-1)),(-9,(-1,0,1,1,0,0)),(3,(-1,0,1,1,1,0)),(-3,(-1,1,-1,0,-1,0)),(-1,(-1,1,-1,0,-1,1)),(13,(-1,1,-1,1,0,1)),(-14,(-1,1,0,0,-1,0)),(35,(-1,1,0,1,0,0)),(-4,(-1,1,0,1,0,1)),(-1,(-1,1,1,0,-1,-1)),(9,(-1,1,1,1,0,0)),(4,(0,-1,-1,-1,0,0)),(11,(0,-1,-1,0,0,0)),(8,(0,-1,-1,0,0,1)),(-4,(0,-1,-1,0,1,0)),(-9,(0,-1,-1,0,1,1)),(-4,(0,-1,0,-1,0,-1))]
def typedRow861 : LPoly := [(-2,(0,-1,0,-1,0,0)),(4,(0,-1,0,0,0,-1)),(65,(0,-1,0,0,0,0)),(4,(0,-1,0,0,0,1)),(-1,(0,-1,0,0,1,-1)),(-88,(0,-1,0,0,1,0)),(-1,(0,-1,0,0,1,1)),(-2,(0,-1,1,-1,0,-1)),(8,(0,-1,1,0,0,-1)),(11,(0,-1,1,0,0,0)),(-9,(0,-1,1,0,1,-1)),(-4,(0,-1,1,0,1,0)),(-4,(0,0,-1,-1,-1,0)),(4,(0,0,-1,0,-1,0)),(5,(0,0,-1,0,-1,1)),(-72,(0,0,-1,0,0,0)),(-114,(0,0,-1,0,0,1)),(-1,(0,0,-1,1,1,1)),(3,(0,0,0,-1,-1,-1)),(7,(0,0,0,-1,-1,0))]
def typedRow862 : LPoly := [(1,(0,0,0,0,-1,-1)),(40,(0,0,0,0,-1,0)),(1,(0,0,0,0,-1,1)),(-28,(0,0,0,0,0,-1)),(-823,(0,0,0,0,0,0)),(-28,(0,0,0,0,0,1)),(-6,(0,0,0,1,1,0)),(-1,(0,0,0,1,1,1)),(2,(0,0,1,-1,-1,-1)),(5,(0,0,1,0,-1,-1)),(4,(0,0,1,0,-1,0)),(-114,(0,0,1,0,0,-1)),(-72,(0,0,1,0,0,0)),(3,(0,0,1,1,1,0)),(2,(0,1,-1,-1,-1,0)),(-14,(0,1,-1,0,-1,0)),(-32,(0,1,-1,0,-1,1)),(25,(0,1,-1,0,0,0)),(19,(0,1,-1,0,0,1)),(-4,(0,1,-1,1,0,1))]
def typedRow863 : LPoly := [(-1,(0,1,0,-1,-1,-1)),(-6,(0,1,0,-1,-1,0)),(-5,(0,1,0,0,-1,-1)),(-258,(0,1,0,0,-1,0)),(-5,(0,1,0,0,-1,1)),(7,(0,1,0,0,0,-1)),(199,(0,1,0,0,0,0)),(7,(0,1,0,0,0,1)),(-9,(0,1,0,1,0,0)),(-7,(0,1,0,1,0,1)),(-1,(0,1,1,-1,-1,-1)),(-32,(0,1,1,0,-1,-1)),(-14,(0,1,1,0,-1,0)),(19,(0,1,1,0,0,-1)),(25,(0,1,1,0,0,0)),(9,(0,1,1,1,0,0)),(4,(1,-1,-1,-1,0,0)),(-2,(1,-1,0,-1,0,-1)),(10,(1,-1,0,-1,0,0)),(6,(1,-1,1,-1,0,-1))]
def typedRow864 : LPoly := [(-2,(1,0,-1,-1,-1,0)),(-9,(1,0,-1,-1,0,0)),(-4,(1,0,-1,0,0,1)),(1,(1,0,0,-1,-1,-1)),(-5,(1,0,0,-1,-1,0)),(4,(1,0,0,-1,0,-1)),(-35,(1,0,0,-1,0,0)),(-26,(1,0,0,0,0,0)),(-3,(1,0,0,0,0,1)),(-3,(1,0,1,-1,-1,-1)),(-13,(1,0,1,-1,0,-1)),(-4,(1,0,1,0,0,-1)),(-10,(1,0,1,0,0,0)),(-10,(1,1,-1,-1,-1,0)),(-1,(1,1,-1,0,-1,1)),(7,(1,1,-1,0,0,1)),(4,(1,1,0,-1,-1,-1)),(-55,(1,1,0,-1,-1,0)),(-14,(1,1,0,0,-1,0)),(68,(1,1,0,0,0,0))]
def typedRow865 : LPoly := [(4,(1,1,0,0,0,1)),(-14,(1,1,1,-1,-1,-1)),(-1,(1,1,1,0,-1,-1)),(-3,(1,1,1,0,-1,0)),(7,(1,1,1,0,0,-1)),(20,(1,1,1,0,0,0))]
def typedRow866 : LPoly := ((typedRow859++(typedRow860++typedRow861))++((typedRow862++typedRow863)++(typedRow864++typedRow865)))
def typedRow867 : LPoly := [(1,(-1,-1,-1,0,0,0)),(1,(-1,-1,-1,0,0,1)),(-3,(-1,-1,-1,1,1,1)),(1,(-1,-1,0,0,0,-1)),(2,(-1,-1,0,0,0,0)),(-5,(-1,-1,0,1,1,0)),(1,(-1,-1,0,1,1,1)),(1,(-1,-1,1,0,0,-1)),(-2,(-1,-1,1,1,1,0)),(1,(-1,0,-1,0,-1,0)),(1,(-1,0,-1,0,-1,1)),(-1,(-1,0,-1,0,0,0)),(-1,(-1,0,-1,0,0,1)),(-3,(-1,0,-1,1,0,1)),(3,(-1,0,-1,1,1,1)),(1,(-1,0,0,0,-1,-1)),(2,(-1,0,0,0,-1,0)),(-1,(-1,0,0,0,0,-1)),(-2,(-1,0,0,0,0,0)),(-5,(-1,0,0,1,0,0))]
def typedRow868 : LPoly := [(1,(-1,0,0,1,0,1)),(5,(-1,0,0,1,1,0)),(-1,(-1,0,0,1,1,1)),(1,(-1,0,1,0,-1,-1)),(-1,(-1,0,1,0,0,-1)),(-2,(-1,0,1,1,0,0)),(2,(-1,0,1,1,1,0)),(-1,(-1,1,-1,0,-1,0)),(-1,(-1,1,-1,0,-1,1)),(3,(-1,1,-1,1,0,1)),(-1,(-1,1,0,0,-1,-1)),(-2,(-1,1,0,0,-1,0)),(5,(-1,1,0,1,0,0)),(-1,(-1,1,0,1,0,1)),(-1,(-1,1,1,0,-1,-1)),(2,(-1,1,1,1,0,0)),(1,(0,-1,-1,0,0,0)),(1,(0,-1,-1,0,0,1)),(-1,(0,-1,-1,0,1,0)),(-4,(0,-1,-1,0,1,1))]
def typedRow869 : LPoly := [(1,(0,-1,0,0,0,-1)),(3,(0,-1,0,0,0,0)),(1,(0,-1,0,0,0,1)),(-1,(0,-1,0,0,1,-1)),(-12,(0,-1,0,0,1,0)),(-1,(0,-1,0,0,1,1)),(1,(0,-1,1,0,0,-1)),(1,(0,-1,1,0,0,0)),(-4,(0,-1,1,0,1,-1)),(-1,(0,-1,1,0,1,0)),(1,(0,0,-1,0,-1,0)),(1,(0,0,-1,0,-1,1)),(-9,(0,0,-1,0,0,0)),(-17,(0,0,-1,0,0,1)),(-1,(0,0,-1,1,1,1)),(1,(0,0,0,-1,-1,-1)),(1,(0,0,0,-1,-1,0)),(1,(0,0,0,0,-1,-1)),(3,(0,0,0,0,-1,0)),(1,(0,0,0,0,-1,1))]
def typedRow870 : LPoly := [(-7,(0,0,0,0,0,-1)),(-58,(0,0,0,0,0,0)),(-7,(0,0,0,0,0,1)),(-1,(0,0,0,1,1,0)),(-2,(0,0,0,1,1,1)),(1,(0,0,1,-1,-1,-1)),(1,(0,0,1,0,-1,-1)),(1,(0,0,1,0,-1,0)),(-17,(0,0,1,0,0,-1)),(-9,(0,0,1,0,0,0)),(2,(0,0,1,1,1,0)),(-3,(0,1,-1,0,-1,0)),(-10,(0,1,-1,0,-1,1)),(5,(0,1,-1,0,0,0)),(3,(0,1,-1,0,0,1)),(-1,(0,1,-1,1,0,1)),(-1,(0,1,0,-1,-1,-1)),(-1,(0,1,0,-1,-1,0)),(-3,(0,1,0,0,-1,-1)),(-29,(0,1,0,0,-1,0))]
def typedRow871 : LPoly := [(-3,(0,1,0,0,-1,1)),(3,(0,1,0,0,0,-1)),(17,(0,1,0,0,0,0)),(3,(0,1,0,0,0,1)),(-1,(0,1,0,1,0,0)),(-2,(0,1,0,1,0,1)),(-1,(0,1,1,-1,-1,-1)),(-10,(0,1,1,0,-1,-1)),(-3,(0,1,1,0,-1,0)),(3,(0,1,1,0,0,-1)),(5,(0,1,1,0,0,0)),(2,(0,1,1,1,0,0)),(-2,(1,0,-1,-1,0,0)),(-1,(1,0,-1,0,0,1)),(1,(1,0,0,-1,0,-1)),(-5,(1,0,0,-1,0,0)),(-2,(1,0,0,0,0,0)),(-1,(1,0,0,0,0,1)),(-3,(1,0,1,-1,0,-1)),(-1,(1,0,1,0,0,-1))]
def typedRow872 : LPoly := [(-1,(1,0,1,0,0,0)),(-4,(1,1,-1,-1,-1,0)),(-1,(1,1,-1,0,-1,1)),(3,(1,1,-1,0,0,1)),(2,(1,1,0,-1,-1,-1)),(-11,(1,1,0,-1,-1,0)),(-2,(1,1,0,0,-1,0)),(-1,(1,1,0,0,-1,1)),(9,(1,1,0,0,0,0)),(3,(1,1,0,0,0,1)),(-7,(1,1,1,-1,-1,-1)),(-1,(1,1,1,0,-1,-1)),(-1,(1,1,1,0,-1,0)),(3,(1,1,1,0,0,-1)),(5,(1,1,1,0,0,0))]
def typedRow873 : LPoly := ((typedRow867++(typedRow868++typedRow869))++(typedRow870++(typedRow871++typedRow872)))
def SixDet37RootSum2Val : UPoly := [(2,typedRow835),(3,typedRow836),(4,typedRow837),(5,typedRow838),(6,typedRow841),(7,typedRow845),(8,typedRow851),(9,typedRow858),(10,typedRow866),(11,typedRow873)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet37RootSum2Eq : addUP SixDet37RootTerm2Val SixDet37RootSum3Val = SixDet37RootSum2Val := by decide +kernel

def typedRow874 : LPoly := [(-3,(0,0,0,0,0,0))]
def typedRow875 : LPoly := [(1,(0,-1,0,0,0,0)),(-65,(0,0,0,0,0,0)),(1,(0,1,0,0,0,0))]
def typedRow876 : LPoly := [(17,(0,-1,0,0,0,0)),(-1,(0,-1,0,0,1,0)),(-578,(0,0,0,0,0,0)),(-1,(0,1,0,0,-1,0)),(17,(0,1,0,0,0,0))]
def typedRow877 : LPoly := [(1,(-1,-1,0,0,0,0)),(-2,(-1,0,0,0,0,0)),(-2,(-1,0,0,1,0,0)),(1,(-1,1,0,1,0,0)),(114,(0,-1,0,0,0,0)),(-18,(0,-1,0,0,1,0)),(-3,(0,0,-1,0,0,0)),(-3,(0,0,-1,0,0,1)),(1,(0,0,0,0,-1,0)),(-2739,(0,0,0,0,0,0)),(1,(0,0,0,0,1,0)),(-3,(0,0,1,0,0,-1)),(-3,(0,0,1,0,0,0)),(-18,(0,1,0,0,-1,0)),(114,(0,1,0,0,0,0)),(1,(1,-1,0,-1,0,0)),(-2,(1,0,0,-1,0,0)),(-2,(1,0,0,0,0,0)),(1,(1,1,0,0,0,0))]
def typedRow878 : LPoly := [(12,(-1,-1,0,0,0,0)),(-1,(-1,-1,0,1,1,0)),(-24,(-1,0,0,0,0,0)),(-22,(-1,0,0,1,0,0)),(-1,(-1,0,0,1,1,0)),(10,(-1,1,0,1,0,0)),(1,(0,-1,-1,0,0,0)),(1,(0,-1,-1,0,0,1)),(-1,(0,-1,0,-1,0,0)),(387,(0,-1,0,0,0,0)),(-126,(0,-1,0,0,1,0)),(1,(0,-1,1,0,0,-1)),(1,(0,-1,1,0,0,0)),(-35,(0,0,-1,0,0,0)),(-38,(0,0,-1,0,0,1)),(13,(0,0,0,0,-1,0)),(-7513,(0,0,0,0,0,0)),(13,(0,0,0,0,1,0)),(-38,(0,0,1,0,0,-1)),(-35,(0,0,1,0,0,0))]
def typedRow879 : LPoly := [(1,(0,1,-1,0,0,0)),(1,(0,1,-1,0,0,1)),(-126,(0,1,0,0,-1,0)),(387,(0,1,0,0,0,0)),(-1,(0,1,0,1,0,0)),(1,(0,1,1,0,0,-1)),(1,(0,1,1,0,0,0)),(10,(1,-1,0,-1,0,0)),(-1,(1,0,0,-1,-1,0)),(-22,(1,0,0,-1,0,0)),(-24,(1,0,0,0,0,0)),(-1,(1,1,0,-1,-1,0)),(12,(1,1,0,0,0,0))]
def typedRow880 : LPoly := (typedRow878++typedRow879)
def typedRow881 : LPoly := [(1,(-1,-1,-1,0,0,0)),(52,(-1,-1,0,0,0,0)),(-1,(-1,-1,0,0,1,0)),(-11,(-1,-1,0,1,1,0)),(-2,(-1,0,-1,0,0,0)),(-2,(-1,0,-1,1,0,1)),(1,(-1,0,0,0,-1,0)),(-103,(-1,0,0,0,0,0)),(-92,(-1,0,0,1,0,0)),(-8,(-1,0,0,1,1,0)),(-2,(-1,0,1,1,0,0)),(1,(-1,1,-1,1,0,1)),(-1,(-1,1,0,0,-1,0)),(37,(-1,1,0,1,0,0)),(1,(-1,1,1,1,0,0)),(1,(0,-1,-1,-1,0,0)),(8,(0,-1,-1,0,0,0)),(8,(0,-1,-1,0,0,1)),(-1,(0,-1,-1,0,1,0)),(-1,(0,-1,-1,0,1,1))]
def typedRow882 : LPoly := [(-7,(0,-1,0,-1,0,0)),(709,(0,-1,0,0,0,0)),(-435,(0,-1,0,0,1,0)),(8,(0,-1,1,0,0,-1)),(8,(0,-1,1,0,0,0)),(-1,(0,-1,1,0,1,-1)),(-1,(0,-1,1,0,1,0)),(-151,(0,0,-1,0,0,0)),(-178,(0,0,-1,0,0,1)),(1,(0,0,0,-1,-1,0)),(-1,(0,0,0,-1,0,0)),(61,(0,0,0,0,-1,0)),(-3,(0,0,0,0,0,-1)),(-12132,(0,0,0,0,0,0)),(-3,(0,0,0,0,0,1)),(61,(0,0,0,0,1,0)),(-1,(0,0,0,1,0,0)),(1,(0,0,0,1,1,0)),(-178,(0,0,1,0,0,-1)),(-151,(0,0,1,0,0,0))]
def typedRow883 : LPoly := [(-1,(0,1,-1,0,-1,0)),(-1,(0,1,-1,0,-1,1)),(8,(0,1,-1,0,0,0)),(8,(0,1,-1,0,0,1)),(-435,(0,1,0,0,-1,0)),(709,(0,1,0,0,0,0)),(-7,(0,1,0,1,0,0)),(-1,(0,1,1,0,-1,-1)),(-1,(0,1,1,0,-1,0)),(8,(0,1,1,0,0,-1)),(8,(0,1,1,0,0,0)),(1,(0,1,1,1,0,0)),(1,(1,-1,-1,-1,0,0)),(37,(1,-1,0,-1,0,0)),(-1,(1,-1,0,0,1,0)),(1,(1,-1,1,-1,0,-1)),(-2,(1,0,-1,-1,0,0)),(-8,(1,0,0,-1,-1,0)),(-92,(1,0,0,-1,0,0)),(-103,(1,0,0,0,0,0))]
def typedRow884 : LPoly := [(1,(1,0,0,0,1,0)),(-2,(1,0,1,-1,0,-1)),(-2,(1,0,1,0,0,0)),(-11,(1,1,0,-1,-1,0)),(-1,(1,1,0,0,-1,0)),(52,(1,1,0,0,0,0)),(1,(1,1,1,0,0,0))]
def typedRow885 : LPoly := ((typedRow881++typedRow882)++(typedRow883++typedRow884))
def typedRow886 : LPoly := [(7,(-1,-1,-1,0,0,0)),(1,(-1,-1,-1,0,0,1)),(-1,(-1,-1,-1,1,1,1)),(100,(-1,-1,0,0,0,0)),(-8,(-1,-1,0,0,1,0)),(-44,(-1,-1,0,1,1,0)),(1,(-1,-1,1,0,0,-1)),(-1,(-1,-1,1,1,1,0)),(-14,(-1,0,-1,0,0,0)),(-2,(-1,0,-1,0,0,1)),(-14,(-1,0,-1,1,0,1)),(-1,(-1,0,-1,1,1,1)),(8,(-1,0,0,0,-1,0)),(-194,(-1,0,0,0,0,0)),(-183,(-1,0,0,1,0,0)),(2,(-1,0,0,1,0,1)),(-21,(-1,0,0,1,1,0)),(-2,(-1,0,1,0,0,-1)),(-12,(-1,0,1,1,0,0)),(-1,(-1,0,1,1,1,0))]
def typedRow887 : LPoly := [(6,(-1,1,-1,1,0,1)),(-8,(-1,1,0,0,-1,0)),(62,(-1,1,0,1,0,0)),(-1,(-1,1,0,1,0,1)),(5,(-1,1,1,1,0,0)),(5,(0,-1,-1,-1,0,0)),(22,(0,-1,-1,0,0,0)),(21,(0,-1,-1,0,0,1)),(-8,(0,-1,-1,0,1,0)),(-10,(0,-1,-1,0,1,1)),(-1,(0,-1,0,-1,0,-1)),(-16,(0,-1,0,-1,0,0)),(1,(0,-1,0,0,0,-1)),(692,(0,-1,0,0,0,0)),(1,(0,-1,0,0,0,1)),(-775,(0,-1,0,0,1,0)),(-1,(0,-1,0,1,1,0)),(-1,(0,-1,1,-1,0,-1)),(21,(0,-1,1,0,0,-1)),(22,(0,-1,1,0,0,0))]
def typedRow888 : LPoly := [(-10,(0,-1,1,0,1,-1)),(-8,(0,-1,1,0,1,0)),(-1,(0,0,-1,-1,-1,0)),(1,(0,0,-1,-1,0,0)),(1,(0,0,-1,0,-1,0)),(1,(0,0,-1,0,-1,1)),(-300,(0,0,-1,0,0,0)),(-384,(0,0,-1,0,0,1)),(1,(0,0,-1,0,1,0)),(1,(0,0,-1,0,1,1)),(6,(0,0,0,-1,-1,0)),(-6,(0,0,0,-1,0,0)),(127,(0,0,0,0,-1,0)),(-23,(0,0,0,0,0,-1)),(-11236,(0,0,0,0,0,0)),(-23,(0,0,0,0,0,1)),(127,(0,0,0,0,1,0)),(-6,(0,0,0,1,0,0)),(6,(0,0,0,1,1,0)),(1,(0,0,1,0,-1,-1))]
def typedRow889 : LPoly := [(1,(0,0,1,0,-1,0)),(-384,(0,0,1,0,0,-1)),(-300,(0,0,1,0,0,0)),(1,(0,0,1,0,1,-1)),(1,(0,0,1,0,1,0)),(1,(0,0,1,1,0,0)),(-1,(0,0,1,1,1,0)),(-8,(0,1,-1,0,-1,0)),(-10,(0,1,-1,0,-1,1)),(22,(0,1,-1,0,0,0)),(21,(0,1,-1,0,0,1)),(-1,(0,1,-1,1,0,1)),(-1,(0,1,0,-1,-1,0)),(-775,(0,1,0,0,-1,0)),(1,(0,1,0,0,0,-1)),(692,(0,1,0,0,0,0)),(1,(0,1,0,0,0,1)),(-16,(0,1,0,1,0,0)),(-1,(0,1,0,1,0,1)),(-10,(0,1,1,0,-1,-1))]
def typedRow890 : LPoly := [(-8,(0,1,1,0,-1,0)),(21,(0,1,1,0,0,-1)),(22,(0,1,1,0,0,0)),(5,(0,1,1,1,0,0)),(5,(1,-1,-1,-1,0,0)),(-1,(1,-1,0,-1,0,-1)),(62,(1,-1,0,-1,0,0)),(-8,(1,-1,0,0,1,0)),(6,(1,-1,1,-1,0,-1)),(-1,(1,0,-1,-1,-1,0)),(-12,(1,0,-1,-1,0,0)),(-2,(1,0,-1,0,0,1)),(-21,(1,0,0,-1,-1,0)),(2,(1,0,0,-1,0,-1)),(-183,(1,0,0,-1,0,0)),(-194,(1,0,0,0,0,0)),(8,(1,0,0,0,1,0)),(-1,(1,0,1,-1,-1,-1)),(-14,(1,0,1,-1,0,-1)),(-2,(1,0,1,0,0,-1))]
def typedRow891 : LPoly := [(-14,(1,0,1,0,0,0)),(-1,(1,1,-1,-1,-1,0)),(1,(1,1,-1,0,0,1)),(-44,(1,1,0,-1,-1,0)),(-8,(1,1,0,0,-1,0)),(100,(1,1,0,0,0,0)),(-1,(1,1,1,-1,-1,-1)),(1,(1,1,1,0,0,-1)),(7,(1,1,1,0,0,0))]
def typedRow892 : LPoly := ((typedRow886++(typedRow887++typedRow888))++(typedRow889++(typedRow890++typedRow891)))
def typedRow893 : LPoly := [(15,(-1,-1,-1,0,0,0)),(4,(-1,-1,-1,0,0,1)),(-1,(-1,-1,-1,0,1,0)),(-7,(-1,-1,-1,1,1,1)),(1,(-1,-1,0,0,0,-1)),(84,(-1,-1,0,0,0,0)),(-19,(-1,-1,0,0,1,0)),(-77,(-1,-1,0,1,1,0)),(1,(-1,-1,0,1,1,1)),(4,(-1,-1,1,0,0,-1)),(-6,(-1,-1,1,1,1,0)),(1,(-1,0,-1,0,-1,0)),(-29,(-1,0,-1,0,0,0)),(-8,(-1,0,-1,0,0,1)),(-32,(-1,0,-1,1,0,1)),(-4,(-1,0,-1,1,1,1)),(19,(-1,0,0,0,-1,0)),(-2,(-1,0,0,0,0,-1)),(-159,(-1,0,0,0,0,0)),(-177,(-1,0,0,1,0,0))]
def typedRow894 : LPoly := [(8,(-1,0,0,1,0,1)),(-20,(-1,0,0,1,1,0)),(1,(-1,0,0,1,1,1)),(-8,(-1,0,1,0,0,-1)),(-24,(-1,0,1,1,0,0)),(-3,(-1,0,1,1,1,0)),(-1,(-1,1,-1,0,-1,0)),(11,(-1,1,-1,1,0,1)),(-19,(-1,1,0,0,-1,0)),(45,(-1,1,0,1,0,0)),(-3,(-1,1,0,1,0,1)),(8,(-1,1,1,1,0,0)),(8,(0,-1,-1,-1,0,0)),(25,(0,-1,-1,0,0,0)),(21,(0,-1,-1,0,0,1)),(-19,(0,-1,-1,0,1,0)),(-31,(0,-1,-1,0,1,1)),(-4,(0,-1,0,-1,0,-1)),(-13,(0,-1,0,-1,0,0)),(4,(0,-1,0,0,0,-1))]
def typedRow895 : LPoly := [(333,(0,-1,0,0,0,0)),(4,(0,-1,0,0,0,1)),(-1,(0,-1,0,0,1,-1)),(-681,(0,-1,0,0,1,0)),(-1,(0,-1,0,0,1,1)),(-5,(0,-1,0,1,1,0)),(-3,(0,-1,1,-1,0,-1)),(21,(0,-1,1,0,0,-1)),(25,(0,-1,1,0,0,0)),(-31,(0,-1,1,0,1,-1)),(-19,(0,-1,1,0,1,0)),(1,(0,-1,1,1,1,0)),(-4,(0,0,-1,-1,-1,0)),(3,(0,0,-1,-1,0,0)),(4,(0,0,-1,0,-1,0)),(5,(0,0,-1,0,-1,1)),(-280,(0,0,-1,0,0,0)),(-389,(0,0,-1,0,0,1)),(4,(0,0,-1,0,1,0)),(5,(0,0,-1,0,1,1))]
def typedRow896 : LPoly := [(-1,(0,0,-1,1,0,1)),(1,(0,0,-1,1,1,1)),(1,(0,0,0,-1,-1,-1)),(11,(0,0,0,-1,-1,0)),(-1,(0,0,0,-1,0,-1)),(-11,(0,0,0,-1,0,0)),(116,(0,0,0,0,-1,0)),(-55,(0,0,0,0,0,-1)),(-5554,(0,0,0,0,0,0)),(-55,(0,0,0,0,0,1)),(116,(0,0,0,0,1,0)),(-11,(0,0,0,1,0,0)),(-1,(0,0,0,1,0,1)),(11,(0,0,0,1,1,0)),(1,(0,0,0,1,1,1)),(1,(0,0,1,-1,-1,-1)),(-1,(0,0,1,-1,0,-1)),(5,(0,0,1,0,-1,-1)),(4,(0,0,1,0,-1,0)),(-389,(0,0,1,0,0,-1))]
def typedRow897 : LPoly := [(-280,(0,0,1,0,0,0)),(5,(0,0,1,0,1,-1)),(4,(0,0,1,0,1,0)),(3,(0,0,1,1,0,0)),(-4,(0,0,1,1,1,0)),(1,(0,1,-1,-1,-1,0)),(-19,(0,1,-1,0,-1,0)),(-31,(0,1,-1,0,-1,1)),(25,(0,1,-1,0,0,0)),(21,(0,1,-1,0,0,1)),(-3,(0,1,-1,1,0,1)),(-5,(0,1,0,-1,-1,0)),(-1,(0,1,0,0,-1,-1)),(-681,(0,1,0,0,-1,0)),(-1,(0,1,0,0,-1,1)),(4,(0,1,0,0,0,-1)),(333,(0,1,0,0,0,0)),(4,(0,1,0,0,0,1)),(-13,(0,1,0,1,0,0)),(-4,(0,1,0,1,0,1))]
def typedRow898 : LPoly := [(-31,(0,1,1,0,-1,-1)),(-19,(0,1,1,0,-1,0)),(21,(0,1,1,0,0,-1)),(25,(0,1,1,0,0,0)),(8,(0,1,1,1,0,0)),(8,(1,-1,-1,-1,0,0)),(-3,(1,-1,0,-1,0,-1)),(45,(1,-1,0,-1,0,0)),(-19,(1,-1,0,0,1,0)),(11,(1,-1,1,-1,0,-1)),(-1,(1,-1,1,0,1,0)),(-3,(1,0,-1,-1,-1,0)),(-24,(1,0,-1,-1,0,0)),(-8,(1,0,-1,0,0,1)),(1,(1,0,0,-1,-1,-1)),(-20,(1,0,0,-1,-1,0)),(8,(1,0,0,-1,0,-1)),(-177,(1,0,0,-1,0,0)),(-159,(1,0,0,0,0,0)),(-2,(1,0,0,0,0,1))]
def typedRow899 : LPoly := [(19,(1,0,0,0,1,0)),(-4,(1,0,1,-1,-1,-1)),(-32,(1,0,1,-1,0,-1)),(-8,(1,0,1,0,0,-1)),(-29,(1,0,1,0,0,0)),(1,(1,0,1,0,1,0)),(-6,(1,1,-1,-1,-1,0)),(4,(1,1,-1,0,0,1)),(1,(1,1,0,-1,-1,-1)),(-77,(1,1,0,-1,-1,0)),(-19,(1,1,0,0,-1,0)),(84,(1,1,0,0,0,0)),(1,(1,1,0,0,0,1)),(-7,(1,1,1,-1,-1,-1)),(-1,(1,1,1,0,-1,0)),(4,(1,1,1,0,0,-1)),(15,(1,1,1,0,0,0))]
def typedRow900 : LPoly := ((typedRow893++(typedRow894++typedRow895))++((typedRow896++typedRow897)++(typedRow898++typedRow899)))
def typedRow901 : LPoly := [(10,(-1,-1,-1,0,0,0)),(4,(-1,-1,-1,0,0,1)),(-3,(-1,-1,-1,0,1,0)),(-1,(-1,-1,-1,0,1,1)),(-14,(-1,-1,-1,1,1,1)),(3,(-1,-1,0,0,0,-1)),(26,(-1,-1,0,0,0,0)),(-14,(-1,-1,0,0,1,0)),(-55,(-1,-1,0,1,1,0)),(4,(-1,-1,0,1,1,1)),(4,(-1,-1,1,0,0,-1)),(-1,(-1,-1,1,0,1,-1)),(-10,(-1,-1,1,1,1,0)),(3,(-1,0,-1,0,-1,0)),(1,(-1,0,-1,0,-1,1)),(-18,(-1,0,-1,0,0,0)),(-8,(-1,0,-1,0,0,1)),(-27,(-1,0,-1,1,0,1)),(-3,(-1,0,-1,1,1,1)),(14,(-1,0,0,0,-1,0))]
def typedRow902 : LPoly := [(-6,(-1,0,0,0,0,-1)),(-49,(-1,0,0,0,0,0)),(-76,(-1,0,0,1,0,0)),(8,(-1,0,0,1,0,1)),(-5,(-1,0,0,1,1,0)),(1,(-1,0,0,1,1,1)),(1,(-1,0,1,0,-1,-1)),(-8,(-1,0,1,0,0,-1)),(-18,(-1,0,1,1,0,0)),(-2,(-1,0,1,1,1,0)),(-3,(-1,1,-1,0,-1,0)),(-1,(-1,1,-1,0,-1,1)),(6,(-1,1,-1,1,0,1)),(-14,(-1,1,0,0,-1,0)),(10,(-1,1,0,1,0,0)),(-2,(-1,1,0,1,0,1)),(-1,(-1,1,1,0,-1,-1)),(4,(-1,1,1,1,0,0)),(4,(0,-1,-1,-1,0,0)),(11,(0,-1,-1,0,0,0))]
def typedRow903 : LPoly := [(8,(0,-1,-1,0,0,1)),(-14,(0,-1,-1,0,1,0)),(-32,(0,-1,-1,0,1,1)),(-1,(0,-1,-1,1,1,1)),(-4,(0,-1,0,-1,0,-1)),(-2,(0,-1,0,-1,0,0)),(4,(0,-1,0,0,0,-1)),(65,(0,-1,0,0,0,0)),(4,(0,-1,0,0,0,1)),(-5,(0,-1,0,0,1,-1)),(-258,(0,-1,0,0,1,0)),(-5,(0,-1,0,0,1,1)),(-6,(0,-1,0,1,1,0)),(-1,(0,-1,0,1,1,1)),(-2,(0,-1,1,-1,0,-1)),(8,(0,-1,1,0,0,-1)),(11,(0,-1,1,0,0,0)),(-32,(0,-1,1,0,1,-1)),(-14,(0,-1,1,0,1,0)),(2,(0,-1,1,1,1,0))]
def typedRow904 : LPoly := [(-4,(0,0,-1,-1,-1,0)),(2,(0,0,-1,-1,0,0)),(4,(0,0,-1,0,-1,0)),(5,(0,0,-1,0,-1,1)),(-114,(0,0,-1,0,0,0)),(-172,(0,0,-1,0,0,1)),(4,(0,0,-1,0,1,0)),(5,(0,0,-1,0,1,1)),(-2,(0,0,-1,1,0,1)),(2,(0,0,-1,1,1,1)),(3,(0,0,0,-1,-1,-1)),(7,(0,0,0,-1,-1,0)),(-2,(0,0,0,-1,0,-1)),(-7,(0,0,0,-1,0,0)),(1,(0,0,0,0,-1,-1)),(40,(0,0,0,0,-1,0)),(1,(0,0,0,0,-1,1)),(-45,(0,0,0,0,0,-1)),(-1258,(0,0,0,0,0,0)),(-45,(0,0,0,0,0,1))]
def typedRow905 : LPoly := [(1,(0,0,0,0,1,-1)),(40,(0,0,0,0,1,0)),(1,(0,0,0,0,1,1)),(-7,(0,0,0,1,0,0)),(-2,(0,0,0,1,0,1)),(7,(0,0,0,1,1,0)),(3,(0,0,0,1,1,1)),(2,(0,0,1,-1,-1,-1)),(-2,(0,0,1,-1,0,-1)),(5,(0,0,1,0,-1,-1)),(4,(0,0,1,0,-1,0)),(-172,(0,0,1,0,0,-1)),(-114,(0,0,1,0,0,0)),(5,(0,0,1,0,1,-1)),(4,(0,0,1,0,1,0)),(2,(0,0,1,1,0,0)),(-4,(0,0,1,1,1,0)),(2,(0,1,-1,-1,-1,0)),(-14,(0,1,-1,0,-1,0)),(-32,(0,1,-1,0,-1,1))]
def typedRow906 : LPoly := [(11,(0,1,-1,0,0,0)),(8,(0,1,-1,0,0,1)),(-2,(0,1,-1,1,0,1)),(-1,(0,1,0,-1,-1,-1)),(-6,(0,1,0,-1,-1,0)),(-5,(0,1,0,0,-1,-1)),(-258,(0,1,0,0,-1,0)),(-5,(0,1,0,0,-1,1)),(4,(0,1,0,0,0,-1)),(65,(0,1,0,0,0,0)),(4,(0,1,0,0,0,1)),(-2,(0,1,0,1,0,0)),(-4,(0,1,0,1,0,1)),(-1,(0,1,1,-1,-1,-1)),(-32,(0,1,1,0,-1,-1)),(-14,(0,1,1,0,-1,0)),(8,(0,1,1,0,0,-1)),(11,(0,1,1,0,0,0)),(4,(0,1,1,1,0,0)),(4,(1,-1,-1,-1,0,0))]
def typedRow907 : LPoly := [(-1,(1,-1,-1,0,1,1)),(-2,(1,-1,0,-1,0,-1)),(10,(1,-1,0,-1,0,0)),(-14,(1,-1,0,0,1,0)),(6,(1,-1,1,-1,0,-1)),(-1,(1,-1,1,0,1,-1)),(-3,(1,-1,1,0,1,0)),(-2,(1,0,-1,-1,-1,0)),(-18,(1,0,-1,-1,0,0)),(-8,(1,0,-1,0,0,1)),(1,(1,0,-1,0,1,1)),(1,(1,0,0,-1,-1,-1)),(-5,(1,0,0,-1,-1,0)),(8,(1,0,0,-1,0,-1)),(-76,(1,0,0,-1,0,0)),(-49,(1,0,0,0,0,0)),(-6,(1,0,0,0,0,1)),(14,(1,0,0,0,1,0)),(-3,(1,0,1,-1,-1,-1)),(-27,(1,0,1,-1,0,-1))]
def typedRow908 : LPoly := [(-8,(1,0,1,0,0,-1)),(-18,(1,0,1,0,0,0)),(1,(1,0,1,0,1,-1)),(3,(1,0,1,0,1,0)),(-10,(1,1,-1,-1,-1,0)),(-1,(1,1,-1,0,-1,1)),(4,(1,1,-1,0,0,1)),(4,(1,1,0,-1,-1,-1)),(-55,(1,1,0,-1,-1,0)),(-14,(1,1,0,0,-1,0)),(26,(1,1,0,0,0,0)),(3,(1,1,0,0,0,1)),(-14,(1,1,1,-1,-1,-1)),(-1,(1,1,1,0,-1,-1)),(-3,(1,1,1,0,-1,0)),(4,(1,1,1,0,0,-1)),(10,(1,1,1,0,0,0))]
def typedRow909 : LPoly := (((typedRow901++typedRow902)++(typedRow903++typedRow904))++((typedRow905++typedRow906)++(typedRow907++typedRow908)))
def typedRow910 : LPoly := [(1,(-1,-1,-1,0,0,0)),(1,(-1,-1,-1,0,0,1)),(-1,(-1,-1,-1,0,1,0)),(-1,(-1,-1,-1,0,1,1)),(-7,(-1,-1,-1,1,1,1)),(1,(-1,-1,0,0,0,-1)),(2,(-1,-1,0,0,0,0)),(-1,(-1,-1,0,0,1,-1)),(-2,(-1,-1,0,0,1,0)),(-11,(-1,-1,0,1,1,0)),(2,(-1,-1,0,1,1,1)),(1,(-1,-1,1,0,0,-1)),(-1,(-1,-1,1,0,1,-1)),(-4,(-1,-1,1,1,1,0)),(1,(-1,0,-1,0,-1,0)),(1,(-1,0,-1,0,-1,1)),(-2,(-1,0,-1,0,0,0)),(-2,(-1,0,-1,0,0,1)),(-7,(-1,0,-1,1,0,1)),(1,(-1,0,0,0,-1,-1))]
def typedRow911 : LPoly := [(2,(-1,0,0,0,-1,0)),(-2,(-1,0,0,0,0,-1)),(-4,(-1,0,0,0,0,0)),(-11,(-1,0,0,1,0,0)),(2,(-1,0,0,1,0,1)),(1,(-1,0,1,0,-1,-1)),(-2,(-1,0,1,0,0,-1)),(-4,(-1,0,1,1,0,0)),(-1,(-1,1,-1,0,-1,0)),(-1,(-1,1,-1,0,-1,1)),(-1,(-1,1,0,0,-1,-1)),(-2,(-1,1,0,0,-1,0)),(-1,(-1,1,1,0,-1,-1)),(1,(0,-1,-1,0,0,0)),(1,(0,-1,-1,0,0,1)),(-3,(0,-1,-1,0,1,0)),(-10,(0,-1,-1,0,1,1)),(-1,(0,-1,-1,1,1,1)),(1,(0,-1,0,0,0,-1)),(3,(0,-1,0,0,0,0))]
def typedRow912 : LPoly := [(1,(0,-1,0,0,0,1)),(-3,(0,-1,0,0,1,-1)),(-29,(0,-1,0,0,1,0)),(-3,(0,-1,0,0,1,1)),(-1,(0,-1,0,1,1,0)),(-1,(0,-1,0,1,1,1)),(1,(0,-1,1,0,0,-1)),(1,(0,-1,1,0,0,0)),(-10,(0,-1,1,0,1,-1)),(-3,(0,-1,1,0,1,0)),(1,(0,0,-1,0,-1,0)),(1,(0,0,-1,0,-1,1)),(-15,(0,0,-1,0,0,0)),(-25,(0,0,-1,0,0,1)),(1,(0,0,-1,0,1,0)),(1,(0,0,-1,0,1,1)),(-1,(0,0,-1,1,0,1)),(1,(0,0,-1,1,1,1)),(1,(0,0,0,-1,-1,-1)),(1,(0,0,0,-1,-1,0))]
def typedRow913 : LPoly := [(-1,(0,0,0,-1,0,-1)),(-1,(0,0,0,-1,0,0)),(1,(0,0,0,0,-1,-1)),(3,(0,0,0,0,-1,0)),(1,(0,0,0,0,-1,1)),(-11,(0,0,0,0,0,-1)),(-90,(0,0,0,0,0,0)),(-11,(0,0,0,0,0,1)),(1,(0,0,0,0,1,-1)),(3,(0,0,0,0,1,0)),(1,(0,0,0,0,1,1)),(-1,(0,0,0,1,0,0)),(-1,(0,0,0,1,0,1)),(1,(0,0,0,1,1,0)),(1,(0,0,0,1,1,1)),(1,(0,0,1,-1,-1,-1)),(-1,(0,0,1,-1,0,-1)),(1,(0,0,1,0,-1,-1)),(1,(0,0,1,0,-1,0)),(-25,(0,0,1,0,0,-1))]
def typedRow914 : LPoly := [(-15,(0,0,1,0,0,0)),(1,(0,0,1,0,1,-1)),(1,(0,0,1,0,1,0)),(-3,(0,1,-1,0,-1,0)),(-10,(0,1,-1,0,-1,1)),(1,(0,1,-1,0,0,0)),(1,(0,1,-1,0,0,1)),(-1,(0,1,0,-1,-1,-1)),(-1,(0,1,0,-1,-1,0)),(-3,(0,1,0,0,-1,-1)),(-29,(0,1,0,0,-1,0)),(-3,(0,1,0,0,-1,1)),(1,(0,1,0,0,0,-1)),(3,(0,1,0,0,0,0)),(1,(0,1,0,0,0,1)),(-1,(0,1,1,-1,-1,-1)),(-10,(0,1,1,0,-1,-1)),(-3,(0,1,1,0,-1,0)),(1,(0,1,1,0,0,-1)),(1,(0,1,1,0,0,0))]
def typedRow915 : LPoly := [(-1,(1,-1,-1,0,1,1)),(-2,(1,-1,0,0,1,0)),(-1,(1,-1,0,0,1,1)),(-1,(1,-1,1,0,1,-1)),(-1,(1,-1,1,0,1,0)),(-4,(1,0,-1,-1,0,0)),(-2,(1,0,-1,0,0,1)),(1,(1,0,-1,0,1,1)),(2,(1,0,0,-1,0,-1)),(-11,(1,0,0,-1,0,0)),(-4,(1,0,0,0,0,0)),(-2,(1,0,0,0,0,1)),(2,(1,0,0,0,1,0)),(1,(1,0,0,0,1,1)),(-7,(1,0,1,-1,0,-1)),(-2,(1,0,1,0,0,-1)),(-2,(1,0,1,0,0,0)),(1,(1,0,1,0,1,-1)),(1,(1,0,1,0,1,0)),(-4,(1,1,-1,-1,-1,0))]
def typedRow916 : LPoly := [(-1,(1,1,-1,0,-1,1)),(1,(1,1,-1,0,0,1)),(2,(1,1,0,-1,-1,-1)),(-11,(1,1,0,-1,-1,0)),(-2,(1,1,0,0,-1,0)),(-1,(1,1,0,0,-1,1)),(2,(1,1,0,0,0,0)),(1,(1,1,0,0,0,1)),(-7,(1,1,1,-1,-1,-1)),(-1,(1,1,1,0,-1,-1)),(-1,(1,1,1,0,-1,0)),(1,(1,1,1,0,0,-1)),(1,(1,1,1,0,0,0))]
def typedRow917 : LPoly := ((typedRow910++(typedRow911++typedRow912))++((typedRow913++typedRow914)++(typedRow915++typedRow916)))
def SixDet37RootSum1Val : UPoly := [(2,typedRow874),(3,typedRow875),(4,typedRow876),(5,typedRow877),(6,typedRow880),(7,typedRow885),(8,typedRow892),(9,typedRow900),(10,typedRow909),(11,typedRow917)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet37RootSum1Eq : addUP SixDet37RootTerm1Val SixDet37RootSum2Val = SixDet37RootSum1Val := by decide +kernel

def typedRow918 : LPoly := [(1,(0,0,0,0,0,0))]
def typedRow919 : LPoly := [(27,(0,0,0,0,0,0))]
def typedRow920 : LPoly := [(309,(0,0,0,0,0,0))]
def typedRow921 : LPoly := [(1,(-1,0,0,0,0,0)),(1,(-1,0,0,1,0,0)),(1,(0,-1,0,0,0,0)),(1,(0,-1,0,0,1,0)),(1,(0,0,-1,0,0,0)),(1,(0,0,-1,0,0,1)),(1962,(0,0,0,0,0,0)),(1,(0,0,1,0,0,-1)),(1,(0,0,1,0,0,0)),(1,(0,1,0,0,-1,0)),(1,(0,1,0,0,0,0)),(1,(1,0,0,-1,0,0)),(1,(1,0,0,0,0,0))]
def typedRow922 : LPoly := [(17,(-1,0,0,0,0,0)),(15,(-1,0,0,1,0,0)),(17,(0,-1,0,0,0,0)),(18,(0,-1,0,0,1,0)),(17,(0,0,-1,0,0,0)),(18,(0,0,-1,0,0,1)),(7596,(0,0,0,0,0,0)),(18,(0,0,1,0,0,-1)),(17,(0,0,1,0,0,0)),(18,(0,1,0,0,-1,0)),(17,(0,1,0,0,0,0)),(15,(1,0,0,-1,0,0)),(17,(1,0,0,0,0,0))]
def typedRow923 : LPoly := [(1,(-1,-1,0,0,0,0)),(1,(-1,-1,0,1,1,0)),(1,(-1,0,-1,0,0,0)),(1,(-1,0,-1,1,0,1)),(114,(-1,0,0,0,0,0)),(91,(-1,0,0,1,0,0)),(1,(-1,0,1,1,0,0)),(1,(-1,1,0,1,0,0)),(114,(0,-1,0,0,0,0)),(128,(0,-1,0,0,1,0)),(114,(0,0,-1,0,0,0)),(128,(0,0,-1,0,0,1)),(1,(0,0,0,-1,0,0)),(1,(0,0,0,0,-1,0)),(1,(0,0,0,0,0,-1)),(18557,(0,0,0,0,0,0)),(1,(0,0,0,0,0,1)),(1,(0,0,0,0,1,0)),(1,(0,0,0,1,0,0)),(128,(0,0,1,0,0,-1))]
def typedRow924 : LPoly := [(114,(0,0,1,0,0,0)),(128,(0,1,0,0,-1,0)),(114,(0,1,0,0,0,0)),(1,(1,-1,0,-1,0,0)),(1,(1,0,-1,-1,0,0)),(91,(1,0,0,-1,0,0)),(114,(1,0,0,0,0,0)),(1,(1,0,1,-1,0,-1)),(1,(1,0,1,0,0,0)),(1,(1,1,0,-1,-1,0)),(1,(1,1,0,0,0,0))]
def typedRow925 : LPoly := (typedRow923++typedRow924)
def typedRow926 : LPoly := [(12,(-1,-1,0,0,0,0)),(1,(-1,-1,0,0,1,0)),(11,(-1,-1,0,1,1,0)),(12,(-1,0,-1,0,0,0)),(1,(-1,0,-1,0,0,1)),(11,(-1,0,-1,1,0,1)),(386,(-1,0,0,0,0,0)),(286,(-1,0,0,1,0,0)),(-1,(-1,0,0,1,0,1)),(-1,(-1,0,0,1,1,0)),(1,(-1,0,1,0,0,-1)),(10,(-1,0,1,1,0,0)),(1,(-1,1,0,0,-1,0)),(10,(-1,1,0,1,0,0)),(1,(0,-1,-1,0,0,0)),(1,(0,-1,-1,0,0,1)),(1,(0,-1,-1,0,1,0)),(1,(0,-1,-1,0,1,1)),(-1,(0,-1,0,-1,0,0)),(387,(0,-1,0,0,0,0))]
def typedRow927 : LPoly := [(461,(0,-1,0,0,1,0)),(1,(0,-1,1,0,0,-1)),(1,(0,-1,1,0,0,0)),(1,(0,-1,1,0,1,-1)),(1,(0,-1,1,0,1,0)),(-1,(0,0,-1,-1,0,0)),(387,(0,0,-1,0,0,0)),(461,(0,0,-1,0,0,1)),(10,(0,0,0,-1,0,0)),(13,(0,0,0,0,-1,0)),(13,(0,0,0,0,0,-1)),(28624,(0,0,0,0,0,0)),(13,(0,0,0,0,0,1)),(13,(0,0,0,0,1,0)),(10,(0,0,0,1,0,0)),(461,(0,0,1,0,0,-1)),(387,(0,0,1,0,0,0)),(-1,(0,0,1,1,0,0)),(1,(0,1,-1,0,-1,0)),(1,(0,1,-1,0,-1,1))]
def typedRow928 : LPoly := [(1,(0,1,-1,0,0,0)),(1,(0,1,-1,0,0,1)),(461,(0,1,0,0,-1,0)),(387,(0,1,0,0,0,0)),(-1,(0,1,0,1,0,0)),(1,(0,1,1,0,-1,-1)),(1,(0,1,1,0,-1,0)),(1,(0,1,1,0,0,-1)),(1,(0,1,1,0,0,0)),(10,(1,-1,0,-1,0,0)),(1,(1,-1,0,0,1,0)),(10,(1,0,-1,-1,0,0)),(1,(1,0,-1,0,0,1)),(-1,(1,0,0,-1,-1,0)),(-1,(1,0,0,-1,0,-1)),(286,(1,0,0,-1,0,0)),(386,(1,0,0,0,0,0)),(11,(1,0,1,-1,0,-1)),(1,(1,0,1,0,0,-1)),(12,(1,0,1,0,0,0))]
def typedRow929 : LPoly := [(11,(1,1,0,-1,-1,0)),(1,(1,1,0,0,-1,0)),(12,(1,1,0,0,0,0))]
def typedRow930 : LPoly := ((typedRow926++typedRow927)++(typedRow928++typedRow929))
def typedRow931 : LPoly := [(1,(-1,-1,-1,0,0,0)),(1,(-1,-1,-1,1,1,1)),(52,(-1,-1,0,0,0,0)),(9,(-1,-1,0,0,1,0)),(45,(-1,-1,0,1,1,0)),(1,(-1,-1,1,1,1,0)),(52,(-1,0,-1,0,0,0)),(9,(-1,0,-1,0,0,1)),(45,(-1,0,-1,1,0,1)),(1,(-1,0,0,0,-1,0)),(1,(-1,0,0,0,0,-1)),(703,(-1,0,0,0,0,0)),(495,(-1,0,0,1,0,0)),(-8,(-1,0,0,1,0,1)),(-8,(-1,0,0,1,1,0)),(9,(-1,0,1,0,0,-1)),(37,(-1,0,1,1,0,0)),(1,(-1,1,-1,1,0,1)),(9,(-1,1,0,0,-1,0)),(37,(-1,1,0,1,0,0))]
def typedRow932 : LPoly := [(1,(-1,1,1,1,0,0)),(1,(0,-1,-1,-1,0,0)),(8,(0,-1,-1,0,0,0)),(8,(0,-1,-1,0,0,1)),(8,(0,-1,-1,0,1,0)),(10,(0,-1,-1,0,1,1)),(-7,(0,-1,0,-1,0,0)),(709,(0,-1,0,0,0,0)),(896,(0,-1,0,0,1,0)),(1,(0,-1,0,1,1,0)),(8,(0,-1,1,0,0,-1)),(8,(0,-1,1,0,0,0)),(10,(0,-1,1,0,1,-1)),(8,(0,-1,1,0,1,0)),(-7,(0,0,-1,-1,0,0)),(709,(0,0,-1,0,0,0)),(896,(0,0,-1,0,0,1)),(1,(0,0,-1,1,0,1)),(1,(0,0,0,-1,-1,0)),(1,(0,0,0,-1,0,-1))]
def typedRow933 : LPoly := [(37,(0,0,0,-1,0,0)),(61,(0,0,0,0,-1,0)),(61,(0,0,0,0,0,-1)),(27126,(0,0,0,0,0,0)),(61,(0,0,0,0,0,1)),(61,(0,0,0,0,1,0)),(37,(0,0,0,1,0,0)),(1,(0,0,0,1,0,1)),(1,(0,0,0,1,1,0)),(1,(0,0,1,-1,0,-1)),(896,(0,0,1,0,0,-1)),(709,(0,0,1,0,0,0)),(-7,(0,0,1,1,0,0)),(8,(0,1,-1,0,-1,0)),(10,(0,1,-1,0,-1,1)),(8,(0,1,-1,0,0,0)),(8,(0,1,-1,0,0,1)),(1,(0,1,0,-1,-1,0)),(896,(0,1,0,0,-1,0)),(709,(0,1,0,0,0,0))]
def typedRow934 : LPoly := [(-7,(0,1,0,1,0,0)),(10,(0,1,1,0,-1,-1)),(8,(0,1,1,0,-1,0)),(8,(0,1,1,0,0,-1)),(8,(0,1,1,0,0,0)),(1,(0,1,1,1,0,0)),(1,(1,-1,-1,-1,0,0)),(37,(1,-1,0,-1,0,0)),(9,(1,-1,0,0,1,0)),(1,(1,-1,1,-1,0,-1)),(37,(1,0,-1,-1,0,0)),(9,(1,0,-1,0,0,1)),(-8,(1,0,0,-1,-1,0)),(-8,(1,0,0,-1,0,-1)),(495,(1,0,0,-1,0,0)),(703,(1,0,0,0,0,0)),(1,(1,0,0,0,0,1)),(1,(1,0,0,0,1,0)),(45,(1,0,1,-1,0,-1)),(9,(1,0,1,0,0,-1))]
def typedRow935 : LPoly := [(52,(1,0,1,0,0,0)),(1,(1,1,-1,-1,-1,0)),(45,(1,1,0,-1,-1,0)),(9,(1,1,0,0,-1,0)),(52,(1,1,0,0,0,0)),(1,(1,1,1,-1,-1,-1)),(1,(1,1,1,0,0,0))]
def typedRow936 : LPoly := ((typedRow931++typedRow932)++(typedRow933++(typedRow934++typedRow935)))
def typedRow937 : LPoly := [(7,(-1,-1,-1,0,0,0)),(1,(-1,-1,-1,0,0,1)),(1,(-1,-1,-1,0,1,0)),(7,(-1,-1,-1,1,1,1)),(100,(-1,-1,0,0,0,0)),(27,(-1,-1,0,0,1,0)),(84,(-1,-1,0,1,1,0)),(-1,(-1,-1,0,1,1,1)),(1,(-1,-1,1,0,0,-1)),(6,(-1,-1,1,1,1,0)),(100,(-1,0,-1,0,0,0)),(27,(-1,0,-1,0,0,1)),(84,(-1,0,-1,1,0,1)),(-1,(-1,0,-1,1,1,1)),(8,(-1,0,0,0,-1,0)),(8,(-1,0,0,0,0,-1)),(681,(-1,0,0,0,0,0)),(462,(-1,0,0,1,0,0)),(-21,(-1,0,0,1,0,1)),(-21,(-1,0,0,1,1,0))]
def typedRow938 : LPoly := [(27,(-1,0,1,0,0,-1)),(62,(-1,0,1,1,0,0)),(-1,(-1,0,1,1,1,0)),(1,(-1,1,-1,0,-1,0)),(6,(-1,1,-1,1,0,1)),(27,(-1,1,0,0,-1,0)),(62,(-1,1,0,1,0,0)),(-1,(-1,1,0,1,0,1)),(5,(-1,1,1,1,0,0)),(5,(0,-1,-1,-1,0,0)),(22,(0,-1,-1,0,0,0)),(21,(0,-1,-1,0,0,1)),(21,(0,-1,-1,0,1,0)),(33,(0,-1,-1,0,1,1)),(-1,(0,-1,0,-1,0,-1)),(-16,(0,-1,0,-1,0,0)),(1,(0,-1,0,0,0,-1)),(692,(0,-1,0,0,0,0)),(1,(0,-1,0,0,0,1)),(1,(0,-1,0,0,1,-1))]
def typedRow939 : LPoly := [(928,(0,-1,0,0,1,0)),(1,(0,-1,0,0,1,1)),(6,(0,-1,0,1,1,0)),(-1,(0,-1,1,-1,0,-1)),(21,(0,-1,1,0,0,-1)),(22,(0,-1,1,0,0,0)),(33,(0,-1,1,0,1,-1)),(21,(0,-1,1,0,1,0)),(-1,(0,-1,1,1,1,0)),(-1,(0,0,-1,-1,-1,0)),(-16,(0,0,-1,-1,0,0)),(1,(0,0,-1,0,-1,0)),(1,(0,0,-1,0,-1,1)),(692,(0,0,-1,0,0,0)),(928,(0,0,-1,0,0,1)),(1,(0,0,-1,0,1,0)),(1,(0,0,-1,0,1,1)),(6,(0,0,-1,1,0,1)),(6,(0,0,0,-1,-1,0)),(6,(0,0,0,-1,0,-1))]
def typedRow940 : LPoly := [(62,(0,0,0,-1,0,0)),(127,(0,0,0,0,-1,0)),(127,(0,0,0,0,0,-1)),(14866,(0,0,0,0,0,0)),(127,(0,0,0,0,0,1)),(127,(0,0,0,0,1,0)),(62,(0,0,0,1,0,0)),(6,(0,0,0,1,0,1)),(6,(0,0,0,1,1,0)),(6,(0,0,1,-1,0,-1)),(1,(0,0,1,0,-1,-1)),(1,(0,0,1,0,-1,0)),(928,(0,0,1,0,0,-1)),(692,(0,0,1,0,0,0)),(1,(0,0,1,0,1,-1)),(1,(0,0,1,0,1,0)),(-16,(0,0,1,1,0,0)),(-1,(0,0,1,1,1,0)),(-1,(0,1,-1,-1,-1,0)),(21,(0,1,-1,0,-1,0))]
def typedRow941 : LPoly := [(33,(0,1,-1,0,-1,1)),(22,(0,1,-1,0,0,0)),(21,(0,1,-1,0,0,1)),(-1,(0,1,-1,1,0,1)),(6,(0,1,0,-1,-1,0)),(1,(0,1,0,0,-1,-1)),(928,(0,1,0,0,-1,0)),(1,(0,1,0,0,-1,1)),(1,(0,1,0,0,0,-1)),(692,(0,1,0,0,0,0)),(1,(0,1,0,0,0,1)),(-16,(0,1,0,1,0,0)),(-1,(0,1,0,1,0,1)),(33,(0,1,1,0,-1,-1)),(21,(0,1,1,0,-1,0)),(21,(0,1,1,0,0,-1)),(22,(0,1,1,0,0,0)),(5,(0,1,1,1,0,0)),(5,(1,-1,-1,-1,0,0)),(-1,(1,-1,0,-1,0,-1))]
def typedRow942 : LPoly := [(62,(1,-1,0,-1,0,0)),(27,(1,-1,0,0,1,0)),(6,(1,-1,1,-1,0,-1)),(1,(1,-1,1,0,1,0)),(-1,(1,0,-1,-1,-1,0)),(62,(1,0,-1,-1,0,0)),(27,(1,0,-1,0,0,1)),(-21,(1,0,0,-1,-1,0)),(-21,(1,0,0,-1,0,-1)),(462,(1,0,0,-1,0,0)),(681,(1,0,0,0,0,0)),(8,(1,0,0,0,0,1)),(8,(1,0,0,0,1,0)),(-1,(1,0,1,-1,-1,-1)),(84,(1,0,1,-1,0,-1)),(27,(1,0,1,0,0,-1)),(100,(1,0,1,0,0,0)),(6,(1,1,-1,-1,-1,0)),(1,(1,1,-1,0,0,1)),(-1,(1,1,0,-1,-1,-1))]
def typedRow943 : LPoly := [(84,(1,1,0,-1,-1,0)),(27,(1,1,0,0,-1,0)),(100,(1,1,0,0,0,0)),(7,(1,1,1,-1,-1,-1)),(1,(1,1,1,0,-1,0)),(1,(1,1,1,0,0,-1)),(7,(1,1,1,0,0,0))]
def typedRow944 : LPoly := ((typedRow937++(typedRow938++typedRow939))++((typedRow940++typedRow941)++(typedRow942++typedRow943)))
def typedRow945 : LPoly := [(15,(-1,-1,-1,0,0,0)),(4,(-1,-1,-1,0,0,1)),(4,(-1,-1,-1,0,1,0)),(1,(-1,-1,-1,0,1,1)),(15,(-1,-1,-1,1,1,1)),(1,(-1,-1,0,0,0,-1)),(84,(-1,-1,0,0,0,0)),(33,(-1,-1,0,0,1,0)),(70,(-1,-1,0,1,1,0)),(-4,(-1,-1,0,1,1,1)),(4,(-1,-1,1,0,0,-1)),(1,(-1,-1,1,0,1,-1)),(11,(-1,-1,1,1,1,0)),(1,(-1,0,-1,0,-1,0)),(84,(-1,0,-1,0,0,0)),(33,(-1,0,-1,0,0,1)),(70,(-1,0,-1,1,0,1)),(-4,(-1,0,-1,1,1,1)),(19,(-1,0,0,0,-1,0)),(19,(-1,0,0,0,0,-1))]
def typedRow946 : LPoly := [(326,(-1,0,0,0,0,0)),(210,(-1,0,0,1,0,0)),(-20,(-1,0,0,1,0,1)),(-20,(-1,0,0,1,1,0)),(1,(-1,0,0,1,1,1)),(33,(-1,0,1,0,0,-1)),(45,(-1,0,1,1,0,0)),(-3,(-1,0,1,1,1,0)),(4,(-1,1,-1,0,-1,0)),(1,(-1,1,-1,0,-1,1)),(11,(-1,1,-1,1,0,1)),(33,(-1,1,0,0,-1,0)),(45,(-1,1,0,1,0,0)),(-3,(-1,1,0,1,0,1)),(1,(-1,1,1,0,-1,-1)),(8,(-1,1,1,1,0,0)),(8,(0,-1,-1,-1,0,0)),(25,(0,-1,-1,0,0,0)),(21,(0,-1,-1,0,0,1)),(21,(0,-1,-1,0,1,0))]
def typedRow947 : LPoly := [(42,(0,-1,-1,0,1,1)),(1,(0,-1,-1,1,1,1)),(-4,(0,-1,0,-1,0,-1)),(-13,(0,-1,0,-1,0,0)),(4,(0,-1,0,0,0,-1)),(333,(0,-1,0,0,0,0)),(4,(0,-1,0,0,0,1)),(5,(0,-1,0,0,1,-1)),(475,(0,-1,0,0,1,0)),(5,(0,-1,0,0,1,1)),(11,(0,-1,0,1,1,0)),(1,(0,-1,0,1,1,1)),(-3,(0,-1,1,-1,0,-1)),(21,(0,-1,1,0,0,-1)),(25,(0,-1,1,0,0,0)),(42,(0,-1,1,0,1,-1)),(21,(0,-1,1,0,1,0)),(-3,(0,-1,1,1,1,0)),(-4,(0,0,-1,-1,-1,0)),(-13,(0,0,-1,-1,0,0))]
def typedRow948 : LPoly := [(4,(0,0,-1,0,-1,0)),(5,(0,0,-1,0,-1,1)),(333,(0,0,-1,0,0,0)),(475,(0,0,-1,0,0,1)),(4,(0,0,-1,0,1,0)),(5,(0,0,-1,0,1,1)),(11,(0,0,-1,1,0,1)),(1,(0,0,-1,1,1,1)),(1,(0,0,0,-1,-1,-1)),(11,(0,0,0,-1,-1,0)),(11,(0,0,0,-1,0,-1)),(46,(0,0,0,-1,0,0)),(116,(0,0,0,0,-1,0)),(116,(0,0,0,0,0,-1)),(4202,(0,0,0,0,0,0)),(116,(0,0,0,0,0,1)),(116,(0,0,0,0,1,0)),(46,(0,0,0,1,0,0)),(11,(0,0,0,1,0,1)),(11,(0,0,0,1,1,0))]
def typedRow949 : LPoly := [(1,(0,0,0,1,1,1)),(1,(0,0,1,-1,-1,-1)),(11,(0,0,1,-1,0,-1)),(5,(0,0,1,0,-1,-1)),(4,(0,0,1,0,-1,0)),(475,(0,0,1,0,0,-1)),(333,(0,0,1,0,0,0)),(5,(0,0,1,0,1,-1)),(4,(0,0,1,0,1,0)),(-13,(0,0,1,1,0,0)),(-4,(0,0,1,1,1,0)),(-3,(0,1,-1,-1,-1,0)),(21,(0,1,-1,0,-1,0)),(42,(0,1,-1,0,-1,1)),(25,(0,1,-1,0,0,0)),(21,(0,1,-1,0,0,1)),(-3,(0,1,-1,1,0,1)),(1,(0,1,0,-1,-1,-1)),(11,(0,1,0,-1,-1,0)),(5,(0,1,0,0,-1,-1))]
def typedRow950 : LPoly := [(475,(0,1,0,0,-1,0)),(5,(0,1,0,0,-1,1)),(4,(0,1,0,0,0,-1)),(333,(0,1,0,0,0,0)),(4,(0,1,0,0,0,1)),(-13,(0,1,0,1,0,0)),(-4,(0,1,0,1,0,1)),(1,(0,1,1,-1,-1,-1)),(42,(0,1,1,0,-1,-1)),(21,(0,1,1,0,-1,0)),(21,(0,1,1,0,0,-1)),(25,(0,1,1,0,0,0)),(8,(0,1,1,1,0,0)),(8,(1,-1,-1,-1,0,0)),(1,(1,-1,-1,0,1,1)),(-3,(1,-1,0,-1,0,-1)),(45,(1,-1,0,-1,0,0)),(33,(1,-1,0,0,1,0)),(11,(1,-1,1,-1,0,-1)),(1,(1,-1,1,0,1,-1))]
def typedRow951 : LPoly := [(4,(1,-1,1,0,1,0)),(-3,(1,0,-1,-1,-1,0)),(45,(1,0,-1,-1,0,0)),(33,(1,0,-1,0,0,1)),(1,(1,0,0,-1,-1,-1)),(-20,(1,0,0,-1,-1,0)),(-20,(1,0,0,-1,0,-1)),(210,(1,0,0,-1,0,0)),(326,(1,0,0,0,0,0)),(19,(1,0,0,0,0,1)),(19,(1,0,0,0,1,0)),(-4,(1,0,1,-1,-1,-1)),(70,(1,0,1,-1,0,-1)),(33,(1,0,1,0,0,-1)),(84,(1,0,1,0,0,0)),(1,(1,0,1,0,1,0)),(11,(1,1,-1,-1,-1,0)),(1,(1,1,-1,0,-1,1)),(4,(1,1,-1,0,0,1)),(-4,(1,1,0,-1,-1,-1))]
def typedRow952 : LPoly := [(70,(1,1,0,-1,-1,0)),(33,(1,1,0,0,-1,0)),(84,(1,1,0,0,0,0)),(1,(1,1,0,0,0,1)),(15,(1,1,1,-1,-1,-1)),(1,(1,1,1,0,-1,-1)),(4,(1,1,1,0,-1,0)),(4,(1,1,1,0,0,-1)),(15,(1,1,1,0,0,0))]
def typedRow953 : LPoly := (((typedRow945++typedRow946)++(typedRow947++typedRow948))++((typedRow949++typedRow950)++(typedRow951++typedRow952)))
def typedRow954 : LPoly := [(10,(-1,-1,-1,0,0,0)),(4,(-1,-1,-1,0,0,1)),(4,(-1,-1,-1,0,1,0)),(2,(-1,-1,-1,0,1,1)),(10,(-1,-1,-1,1,1,1)),(3,(-1,-1,0,0,0,-1)),(26,(-1,-1,0,0,0,0)),(1,(-1,-1,0,0,1,-1)),(16,(-1,-1,0,0,1,0)),(21,(-1,-1,0,1,1,0)),(-3,(-1,-1,0,1,1,1)),(4,(-1,-1,1,0,0,-1)),(2,(-1,-1,1,0,1,-1)),(6,(-1,-1,1,1,1,0)),(3,(-1,0,-1,0,-1,0)),(1,(-1,0,-1,0,-1,1)),(26,(-1,0,-1,0,0,0)),(16,(-1,0,-1,0,0,1)),(21,(-1,0,-1,1,0,1)),(-3,(-1,0,-1,1,1,1))]
def typedRow955 : LPoly := [(14,(-1,0,0,0,-1,0)),(14,(-1,0,0,0,0,-1)),(65,(-1,0,0,0,0,0)),(36,(-1,0,0,1,0,0)),(-5,(-1,0,0,1,0,1)),(-5,(-1,0,0,1,1,0)),(1,(-1,0,0,1,1,1)),(1,(-1,0,1,0,-1,-1)),(16,(-1,0,1,0,0,-1)),(10,(-1,0,1,1,0,0)),(-2,(-1,0,1,1,1,0)),(4,(-1,1,-1,0,-1,0)),(2,(-1,1,-1,0,-1,1)),(6,(-1,1,-1,1,0,1)),(1,(-1,1,0,0,-1,-1)),(16,(-1,1,0,0,-1,0)),(10,(-1,1,0,1,0,0)),(-2,(-1,1,0,1,0,1)),(2,(-1,1,1,0,-1,-1)),(4,(-1,1,1,1,0,0))]
def typedRow956 : LPoly := [(4,(0,-1,-1,-1,0,0)),(11,(0,-1,-1,0,0,0)),(8,(0,-1,-1,0,0,1)),(8,(0,-1,-1,0,1,0)),(20,(0,-1,-1,0,1,1)),(2,(0,-1,-1,1,1,1)),(-4,(0,-1,0,-1,0,-1)),(-2,(0,-1,0,-1,0,0)),(4,(0,-1,0,0,0,-1)),(65,(0,-1,0,0,0,0)),(4,(0,-1,0,0,0,1)),(5,(0,-1,0,0,1,-1)),(99,(0,-1,0,0,1,0)),(5,(0,-1,0,0,1,1)),(7,(0,-1,0,1,1,0)),(2,(0,-1,0,1,1,1)),(-2,(0,-1,1,-1,0,-1)),(8,(0,-1,1,0,0,-1)),(11,(0,-1,1,0,0,0)),(20,(0,-1,1,0,1,-1))]
def typedRow957 : LPoly := [(8,(0,-1,1,0,1,0)),(-2,(0,-1,1,1,1,0)),(-4,(0,0,-1,-1,-1,0)),(-2,(0,0,-1,-1,0,0)),(4,(0,0,-1,0,-1,0)),(5,(0,0,-1,0,-1,1)),(65,(0,0,-1,0,0,0)),(99,(0,0,-1,0,0,1)),(4,(0,0,-1,0,1,0)),(5,(0,0,-1,0,1,1)),(7,(0,0,-1,1,0,1)),(2,(0,0,-1,1,1,1)),(3,(0,0,0,-1,-1,-1)),(7,(0,0,0,-1,-1,0)),(7,(0,0,0,-1,0,-1)),(12,(0,0,0,-1,0,0)),(1,(0,0,0,0,-1,-1)),(40,(0,0,0,0,-1,0)),(1,(0,0,0,0,-1,1)),(40,(0,0,0,0,0,-1))]
def typedRow958 : LPoly := [(490,(0,0,0,0,0,0)),(40,(0,0,0,0,0,1)),(1,(0,0,0,0,1,-1)),(40,(0,0,0,0,1,0)),(1,(0,0,0,0,1,1)),(12,(0,0,0,1,0,0)),(7,(0,0,0,1,0,1)),(7,(0,0,0,1,1,0)),(3,(0,0,0,1,1,1)),(2,(0,0,1,-1,-1,-1)),(7,(0,0,1,-1,0,-1)),(5,(0,0,1,0,-1,-1)),(4,(0,0,1,0,-1,0)),(99,(0,0,1,0,0,-1)),(65,(0,0,1,0,0,0)),(5,(0,0,1,0,1,-1)),(4,(0,0,1,0,1,0)),(-2,(0,0,1,1,0,0)),(-4,(0,0,1,1,1,0)),(-2,(0,1,-1,-1,-1,0))]
def typedRow959 : LPoly := [(8,(0,1,-1,0,-1,0)),(20,(0,1,-1,0,-1,1)),(11,(0,1,-1,0,0,0)),(8,(0,1,-1,0,0,1)),(-2,(0,1,-1,1,0,1)),(2,(0,1,0,-1,-1,-1)),(7,(0,1,0,-1,-1,0)),(5,(0,1,0,0,-1,-1)),(99,(0,1,0,0,-1,0)),(5,(0,1,0,0,-1,1)),(4,(0,1,0,0,0,-1)),(65,(0,1,0,0,0,0)),(4,(0,1,0,0,0,1)),(-2,(0,1,0,1,0,0)),(-4,(0,1,0,1,0,1)),(2,(0,1,1,-1,-1,-1)),(20,(0,1,1,0,-1,-1)),(8,(0,1,1,0,-1,0)),(8,(0,1,1,0,0,-1)),(11,(0,1,1,0,0,0))]
def typedRow960 : LPoly := [(4,(0,1,1,1,0,0)),(4,(1,-1,-1,-1,0,0)),(2,(1,-1,-1,0,1,1)),(-2,(1,-1,0,-1,0,-1)),(10,(1,-1,0,-1,0,0)),(16,(1,-1,0,0,1,0)),(1,(1,-1,0,0,1,1)),(6,(1,-1,1,-1,0,-1)),(2,(1,-1,1,0,1,-1)),(4,(1,-1,1,0,1,0)),(-2,(1,0,-1,-1,-1,0)),(10,(1,0,-1,-1,0,0)),(16,(1,0,-1,0,0,1)),(1,(1,0,-1,0,1,1)),(1,(1,0,0,-1,-1,-1)),(-5,(1,0,0,-1,-1,0)),(-5,(1,0,0,-1,0,-1)),(36,(1,0,0,-1,0,0)),(65,(1,0,0,0,0,0)),(14,(1,0,0,0,0,1))]
def typedRow961 : LPoly := [(14,(1,0,0,0,1,0)),(-3,(1,0,1,-1,-1,-1)),(21,(1,0,1,-1,0,-1)),(16,(1,0,1,0,0,-1)),(26,(1,0,1,0,0,0)),(1,(1,0,1,0,1,-1)),(3,(1,0,1,0,1,0)),(6,(1,1,-1,-1,-1,0)),(2,(1,1,-1,0,-1,1)),(4,(1,1,-1,0,0,1)),(-3,(1,1,0,-1,-1,-1)),(21,(1,1,0,-1,-1,0)),(16,(1,1,0,0,-1,0)),(1,(1,1,0,0,-1,1)),(26,(1,1,0,0,0,0)),(3,(1,1,0,0,0,1)),(10,(1,1,1,-1,-1,-1)),(2,(1,1,1,0,-1,-1)),(4,(1,1,1,0,-1,0)),(4,(1,1,1,0,0,-1))]
def typedRow962 : LPoly := [(10,(1,1,1,0,0,0))]
def typedRow963 : LPoly := (((typedRow954++typedRow955)++(typedRow956++typedRow957))++((typedRow958++typedRow959)++(typedRow960++(typedRow961++typedRow962))))
def typedRow964 : LPoly := [(1,(-1,-1,-1,0,0,0)),(1,(-1,-1,-1,0,0,1)),(1,(-1,-1,-1,0,1,0)),(1,(-1,-1,-1,0,1,1)),(1,(-1,-1,-1,1,1,1)),(1,(-1,-1,0,0,0,-1)),(2,(-1,-1,0,0,0,0)),(1,(-1,-1,0,0,1,-1)),(2,(-1,-1,0,0,1,0)),(1,(-1,-1,0,1,1,0)),(1,(-1,-1,1,0,0,-1)),(1,(-1,-1,1,0,1,-1)),(1,(-1,0,-1,0,-1,0)),(1,(-1,0,-1,0,-1,1)),(2,(-1,0,-1,0,0,0)),(2,(-1,0,-1,0,0,1)),(1,(-1,0,-1,1,0,1)),(1,(-1,0,0,0,-1,-1)),(2,(-1,0,0,0,-1,0)),(2,(-1,0,0,0,0,-1))]
def typedRow965 : LPoly := [(4,(-1,0,0,0,0,0)),(1,(-1,0,0,1,0,0)),(1,(-1,0,1,0,-1,-1)),(2,(-1,0,1,0,0,-1)),(1,(-1,1,-1,0,-1,0)),(1,(-1,1,-1,0,-1,1)),(1,(-1,1,0,0,-1,-1)),(2,(-1,1,0,0,-1,0)),(1,(-1,1,1,0,-1,-1)),(1,(0,-1,-1,0,0,0)),(1,(0,-1,-1,0,0,1)),(1,(0,-1,-1,0,1,0)),(2,(0,-1,-1,0,1,1)),(1,(0,-1,-1,1,1,1)),(1,(0,-1,0,0,0,-1)),(3,(0,-1,0,0,0,0)),(1,(0,-1,0,0,0,1)),(1,(0,-1,0,0,1,-1)),(5,(0,-1,0,0,1,0)),(1,(0,-1,0,0,1,1))]
def typedRow966 : LPoly := [(1,(0,-1,0,1,1,0)),(1,(0,-1,0,1,1,1)),(1,(0,-1,1,0,0,-1)),(1,(0,-1,1,0,0,0)),(2,(0,-1,1,0,1,-1)),(1,(0,-1,1,0,1,0)),(1,(0,0,-1,0,-1,0)),(1,(0,0,-1,0,-1,1)),(3,(0,0,-1,0,0,0)),(5,(0,0,-1,0,0,1)),(1,(0,0,-1,0,1,0)),(1,(0,0,-1,0,1,1)),(1,(0,0,-1,1,0,1)),(1,(0,0,-1,1,1,1)),(1,(0,0,0,-1,-1,-1)),(1,(0,0,0,-1,-1,0)),(1,(0,0,0,-1,0,-1)),(1,(0,0,0,-1,0,0)),(1,(0,0,0,0,-1,-1)),(3,(0,0,0,0,-1,0))]
def typedRow967 : LPoly := [(1,(0,0,0,0,-1,1)),(3,(0,0,0,0,0,-1)),(14,(0,0,0,0,0,0)),(3,(0,0,0,0,0,1)),(1,(0,0,0,0,1,-1)),(3,(0,0,0,0,1,0)),(1,(0,0,0,0,1,1)),(1,(0,0,0,1,0,0)),(1,(0,0,0,1,0,1)),(1,(0,0,0,1,1,0)),(1,(0,0,0,1,1,1)),(1,(0,0,1,-1,-1,-1)),(1,(0,0,1,-1,0,-1)),(1,(0,0,1,0,-1,-1)),(1,(0,0,1,0,-1,0)),(5,(0,0,1,0,0,-1)),(3,(0,0,1,0,0,0)),(1,(0,0,1,0,1,-1)),(1,(0,0,1,0,1,0)),(1,(0,1,-1,0,-1,0))]
def typedRow968 : LPoly := [(2,(0,1,-1,0,-1,1)),(1,(0,1,-1,0,0,0)),(1,(0,1,-1,0,0,1)),(1,(0,1,0,-1,-1,-1)),(1,(0,1,0,-1,-1,0)),(1,(0,1,0,0,-1,-1)),(5,(0,1,0,0,-1,0)),(1,(0,1,0,0,-1,1)),(1,(0,1,0,0,0,-1)),(3,(0,1,0,0,0,0)),(1,(0,1,0,0,0,1)),(1,(0,1,1,-1,-1,-1)),(2,(0,1,1,0,-1,-1)),(1,(0,1,1,0,-1,0)),(1,(0,1,1,0,0,-1)),(1,(0,1,1,0,0,0)),(1,(1,-1,-1,0,1,1)),(2,(1,-1,0,0,1,0)),(1,(1,-1,0,0,1,1)),(1,(1,-1,1,0,1,-1))]
def typedRow969 : LPoly := [(1,(1,-1,1,0,1,0)),(2,(1,0,-1,0,0,1)),(1,(1,0,-1,0,1,1)),(1,(1,0,0,-1,0,0)),(4,(1,0,0,0,0,0)),(2,(1,0,0,0,0,1)),(2,(1,0,0,0,1,0)),(1,(1,0,0,0,1,1)),(1,(1,0,1,-1,0,-1)),(2,(1,0,1,0,0,-1)),(2,(1,0,1,0,0,0)),(1,(1,0,1,0,1,-1)),(1,(1,0,1,0,1,0)),(1,(1,1,-1,0,-1,1)),(1,(1,1,-1,0,0,1)),(1,(1,1,0,-1,-1,0)),(2,(1,1,0,0,-1,0)),(1,(1,1,0,0,-1,1)),(2,(1,1,0,0,0,0)),(1,(1,1,0,0,0,1))]
def typedRow970 : LPoly := [(1,(1,1,1,-1,-1,-1)),(1,(1,1,1,0,-1,-1)),(1,(1,1,1,0,-1,0)),(1,(1,1,1,0,0,-1)),(1,(1,1,1,0,0,0))]
def typedRow971 : LPoly := ((typedRow964++(typedRow965++typedRow966))++((typedRow967++typedRow968)++(typedRow969++typedRow970)))
def SixDet37RootSum0Val : UPoly := [(0,typedRow918),(1,typedRow919),(2,typedRow920),(3,typedRow921),(4,typedRow922),(5,typedRow925),(6,typedRow930),(7,typedRow936),(8,typedRow944),(9,typedRow953),(10,typedRow963),(11,typedRow971)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet37RootSum0Eq : addUP SixDet37RootTerm0Val SixDet37RootSum1Val = SixDet37RootSum0Val := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet37S0_0_1_2_3_4_5_6_7_8_9_10 : detFuel 11 SixDet37M [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] 0 = SixDet37UP := by
  change addUP (mulEntry (Entry.diag 2) (detFuel 10 SixDet37M [1, 2, 3, 4, 5, 6, 7, 8, 9, 10] 1)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 10 SixDet37M [0, 2, 3, 4, 5, 6, 7, 8, 9, 10] 1))) (addUP (negUP (mulEntry (Entry.off (0, 1, 0, 0, 0, 0)) (detFuel 10 SixDet37M [0, 1, 2, 4, 5, 6, 7, 8, 9, 10] 1))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 10 SixDet37M [0, 1, 2, 3, 5, 6, 7, 8, 9, 10] 1)) ([])))) = SixDet37UP
  rw [SixDet37S1_1_2_3_4_5_6_7_8_9_10, SixDet37S1_0_2_3_4_5_6_7_8_9_10, SixDet37S1_0_1_2_4_5_6_7_8_9_10, SixDet37S1_0_1_2_3_5_6_7_8_9_10]
  rw [SixDet37RootTerm0Eq, SixDet37RootTerm1Eq, SixDet37RootTerm2Eq, SixDet37RootTerm3Eq]
  rw [SixDet37RootSum3Eq, SixDet37RootSum2Eq, SixDet37RootSum1Eq, SixDet37RootSum0Eq]
  rfl

lemma SixDet37Eq : detFuel 11 SixDet37M (List.finRange 11) 0 = SixDet37UP :=
  SixDet37S0_0_1_2_3_4_5_6_7_8_9_10
end Astra2.BenzenoidSix
end

section
namespace Astra2.BenzenoidSix
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open Astra2.BenzenoidFive (traceAbs_reindex_eq traceAbs_bipartite_le_of_det_le)
open scoped BigOperators Matrix ComplexConjugate
local instance instDecEdgeSixCase37 (H : Finset (ℤ × ℤ)) (u v : ℤ × ℤ × Bool) : Decidable (IsEdge H u v) := by
  unfold IsEdge; infer_instance

def SixCase37H : Finset (ℤ × ℤ) := {(0, 0), (0, 1), (1, -1), (1, 0), (1, 1), (2, -1)}
def SixCase37L : Fin 11 → ℤ × ℤ × Bool
  | ⟨0, _⟩ => (-1, 1, false)
  | ⟨1, _⟩ => (0, 1, false)
  | ⟨2, _⟩ => (1, 0, false)
  | ⟨3, _⟩ => (0, 0, false)
  | ⟨4, _⟩ => (-1, 0, false)
  | ⟨5, _⟩ => (-1, -1, false)
  | ⟨6, _⟩ => (0, -2, false)
  | ⟨7, _⟩ => (0, -1, false)
  | ⟨8, _⟩ => (1, -2, false)
  | ⟨9, _⟩ => (1, -1, false)
  | ⟨10, _⟩ => (2, -2, false)
def SixCase37R : Fin 11 → ℤ × ℤ × Bool
  | ⟨0, _⟩ => (-1, 0, true)
  | ⟨1, _⟩ => (-1, 1, true)
  | ⟨2, _⟩ => (0, -1, true)
  | ⟨3, _⟩ => (0, 0, true)
  | ⟨4, _⟩ => (0, 1, true)
  | ⟨5, _⟩ => (1, -2, true)
  | ⟨6, _⟩ => (1, -1, true)
  | ⟨7, _⟩ => (1, 0, true)
  | ⟨8, _⟩ => (1, 1, true)
  | ⟨9, _⟩ => (2, -2, true)
  | ⟨10, _⟩ => (2, -1, true)
def SixCase37V : Fin 11 ⊕ Fin 11 → ℤ × ℤ × Bool
  | Sum.inl i => SixCase37L i
  | Sum.inr j => SixCase37R j
def SixCase37Code (v : ℤ × ℤ × Bool) : Fin 11 ⊕ Fin 11 :=
  if v = (-1, 1, false) then Sum.inl 0 else
  if v = (0, 1, false) then Sum.inl 1 else
  if v = (1, 0, false) then Sum.inl 2 else
  if v = (0, 0, false) then Sum.inl 3 else
  if v = (-1, 0, false) then Sum.inl 4 else
  if v = (-1, -1, false) then Sum.inl 5 else
  if v = (0, -2, false) then Sum.inl 6 else
  if v = (0, -1, false) then Sum.inl 7 else
  if v = (1, -2, false) then Sum.inl 8 else
  if v = (1, -1, false) then Sum.inl 9 else
  if v = (2, -2, false) then Sum.inl 10 else
  if v = (-1, 0, true) then Sum.inr 0 else
  if v = (-1, 1, true) then Sum.inr 1 else
  if v = (0, -1, true) then Sum.inr 2 else
  if v = (0, 0, true) then Sum.inr 3 else
  if v = (0, 1, true) then Sum.inr 4 else
  if v = (1, -2, true) then Sum.inr 5 else
  if v = (1, -1, true) then Sum.inr 6 else
  if v = (1, 0, true) then Sum.inr 7 else
  if v = (1, 1, true) then Sum.inr 8 else
  if v = (2, -2, true) then Sum.inr 9 else
  if v = (2, -1, true) then Sum.inr 10 else
  Sum.inl 0
def SixCase37Adj (i : Fin 11) (j : Fin 11) : Bool :=
  match i.val, j.val with
  | 0, 1 => true
  | 0, 4 => true
  | 1, 4 => true
  | 1, 8 => true
  | 2, 7 => true
  | 2, 8 => true
  | 3, 3 => true
  | 3, 4 => true
  | 3, 7 => true
  | 4, 0 => true
  | 4, 1 => true
  | 4, 3 => true
  | 5, 0 => true
  | 5, 2 => true
  | 6, 2 => true
  | 6, 5 => true
  | 7, 2 => true
  | 7, 3 => true
  | 7, 6 => true
  | 8, 5 => true
  | 8, 6 => true
  | 8, 9 => true
  | 9, 6 => true
  | 9, 7 => true
  | 9, 10 => true
  | 10, 9 => true
  | 10, 10 => true
  | _, _ => false
def SixCase37Vec (i : Fin 11) (j : Fin 11) : Exp6 :=
  match i.val, j.val with
  | 7, 3 => (1, 0, 0, 0, 0, 0)
  | 3, 4 => (0, 1, 0, 0, 0, 0)
  | 8, 6 => (0, 0, 1, 0, 0, 0)
  | 9, 7 => (0, 0, 0, 1, 0, 0)
  | 2, 8 => (0, 0, 0, 0, 1, 0)
  | 10, 10 => (0, 0, 0, 0, 0, 1)
  | _, _ => zeroVec
def SixCase37M (i k : Fin 11) : Entry :=
  match i.val, k.val with
  | 0, 0 => Entry.diag 2
  | 0, 1 => Entry.off (0, 0, 0, 0, 0, 0)
  | 0, 3 => Entry.off (0, -1, 0, 0, 0, 0)
  | 0, 4 => Entry.off (0, 0, 0, 0, 0, 0)
  | 1, 0 => Entry.off (0, 0, 0, 0, 0, 0)
  | 1, 1 => Entry.diag 2
  | 1, 2 => Entry.off (0, 0, 0, 0, -1, 0)
  | 1, 3 => Entry.off (0, -1, 0, 0, 0, 0)
  | 2, 1 => Entry.off (0, 0, 0, 0, 1, 0)
  | 2, 2 => Entry.diag 2
  | 2, 3 => Entry.off (0, 0, 0, 0, 0, 0)
  | 2, 9 => Entry.off (0, 0, 0, -1, 0, 0)
  | 3, 0 => Entry.off (0, 1, 0, 0, 0, 0)
  | 3, 1 => Entry.off (0, 1, 0, 0, 0, 0)
  | 3, 2 => Entry.off (0, 0, 0, 0, 0, 0)
  | 3, 3 => Entry.diag 3
  | 3, 4 => Entry.off (0, 0, 0, 0, 0, 0)
  | 3, 7 => Entry.off (-1, 0, 0, 0, 0, 0)
  | 3, 9 => Entry.off (0, 0, 0, -1, 0, 0)
  | 4, 0 => Entry.off (0, 0, 0, 0, 0, 0)
  | 4, 3 => Entry.off (0, 0, 0, 0, 0, 0)
  | 4, 4 => Entry.diag 3
  | 4, 5 => Entry.off (0, 0, 0, 0, 0, 0)
  | 4, 7 => Entry.off (-1, 0, 0, 0, 0, 0)
  | 5, 4 => Entry.off (0, 0, 0, 0, 0, 0)
  | 5, 5 => Entry.diag 2
  | 5, 6 => Entry.off (0, 0, 0, 0, 0, 0)
  | 5, 7 => Entry.off (0, 0, 0, 0, 0, 0)
  | 6, 5 => Entry.off (0, 0, 0, 0, 0, 0)
  | 6, 6 => Entry.diag 2
  | 6, 7 => Entry.off (0, 0, 0, 0, 0, 0)
  | 6, 8 => Entry.off (0, 0, 0, 0, 0, 0)
  | 7, 3 => Entry.off (1, 0, 0, 0, 0, 0)
  | 7, 4 => Entry.off (1, 0, 0, 0, 0, 0)
  | 7, 5 => Entry.off (0, 0, 0, 0, 0, 0)
  | 7, 6 => Entry.off (0, 0, 0, 0, 0, 0)
  | 7, 7 => Entry.diag 3
  | 7, 8 => Entry.off (0, 0, -1, 0, 0, 0)
  | 7, 9 => Entry.off (0, 0, 0, 0, 0, 0)
  | 8, 6 => Entry.off (0, 0, 0, 0, 0, 0)
  | 8, 7 => Entry.off (0, 0, 1, 0, 0, 0)
  | 8, 8 => Entry.diag 3
  | 8, 9 => Entry.off (0, 0, 1, 0, 0, 0)
  | 8, 10 => Entry.off (0, 0, 0, 0, 0, 0)
  | 9, 2 => Entry.off (0, 0, 0, 1, 0, 0)
  | 9, 3 => Entry.off (0, 0, 0, 1, 0, 0)
  | 9, 7 => Entry.off (0, 0, 0, 0, 0, 0)
  | 9, 8 => Entry.off (0, 0, -1, 0, 0, 0)
  | 9, 9 => Entry.diag 3
  | 9, 10 => Entry.off (0, 0, 0, 0, 0, -1)
  | 10, 8 => Entry.off (0, 0, 0, 0, 0, 0)
  | 10, 9 => Entry.off (0, 0, 0, 0, 0, 1)
  | 10, 10 => Entry.diag 2
  | _, _ => Entry.zero
def SixCase37Gauge (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ) : ℤ × ℤ × Bool → ℝ := fun v =>
  if v = (-1, 1, false) then θ (-1, -1, false) (-1, 0, true) + (-θ (-1, 0, false) (-1, 0, true)) + θ (-1, 0, false) (-1, 1, true) + (-θ (-1, 1, false) (-1, 1, true)) else
  if v = (0, 1, false) then θ (-1, -1, false) (-1, 0, true) + (-θ (-1, 0, false) (-1, 0, true)) + θ (-1, 0, false) (-1, 1, true) + (-θ (-1, 1, false) (-1, 1, true)) + θ (-1, 1, false) (0, 1, true) + (-θ (0, 1, false) (0, 1, true)) else
  if v = (1, 0, false) then θ (-1, -1, false) (-1, 0, true) + (-θ (-1, 0, false) (-1, 0, true)) + θ (-1, 0, false) (0, 0, true) + (-θ (0, 0, false) (0, 0, true)) + θ (0, 0, false) (1, 0, true) + (-θ (1, 0, false) (1, 0, true)) else
  if v = (0, 0, false) then θ (-1, -1, false) (-1, 0, true) + (-θ (-1, 0, false) (-1, 0, true)) + θ (-1, 0, false) (0, 0, true) + (-θ (0, 0, false) (0, 0, true)) else
  if v = (-1, 0, false) then θ (-1, -1, false) (-1, 0, true) + (-θ (-1, 0, false) (-1, 0, true)) else
  if v = (-1, -1, false) then 0 else
  if v = (0, -2, false) then θ (-1, -1, false) (0, -1, true) + (-θ (0, -2, false) (0, -1, true)) else
  if v = (0, -1, false) then θ (-1, -1, false) (0, -1, true) + (-θ (0, -1, false) (0, -1, true)) else
  if v = (1, -2, false) then θ (-1, -1, false) (0, -1, true) + (-θ (0, -2, false) (0, -1, true)) + θ (0, -2, false) (1, -2, true) + (-θ (1, -2, false) (1, -2, true)) else
  if v = (1, -1, false) then θ (-1, -1, false) (0, -1, true) + (-θ (0, -1, false) (0, -1, true)) + θ (0, -1, false) (1, -1, true) + (-θ (1, -1, false) (1, -1, true)) else
  if v = (2, -2, false) then θ (-1, -1, false) (0, -1, true) + (-θ (0, -2, false) (0, -1, true)) + θ (0, -2, false) (1, -2, true) + (-θ (1, -2, false) (1, -2, true)) + θ (1, -2, false) (2, -2, true) + (-θ (2, -2, false) (2, -2, true)) else
  if v = (-1, 0, true) then θ (-1, -1, false) (-1, 0, true) else
  if v = (-1, 1, true) then θ (-1, -1, false) (-1, 0, true) + (-θ (-1, 0, false) (-1, 0, true)) + θ (-1, 0, false) (-1, 1, true) else
  if v = (0, -1, true) then θ (-1, -1, false) (0, -1, true) else
  if v = (0, 0, true) then θ (-1, -1, false) (-1, 0, true) + (-θ (-1, 0, false) (-1, 0, true)) + θ (-1, 0, false) (0, 0, true) else
  if v = (0, 1, true) then θ (-1, -1, false) (-1, 0, true) + (-θ (-1, 0, false) (-1, 0, true)) + θ (-1, 0, false) (-1, 1, true) + (-θ (-1, 1, false) (-1, 1, true)) + θ (-1, 1, false) (0, 1, true) else
  if v = (1, -2, true) then θ (-1, -1, false) (0, -1, true) + (-θ (0, -2, false) (0, -1, true)) + θ (0, -2, false) (1, -2, true) else
  if v = (1, -1, true) then θ (-1, -1, false) (0, -1, true) + (-θ (0, -1, false) (0, -1, true)) + θ (0, -1, false) (1, -1, true) else
  if v = (1, 0, true) then θ (-1, -1, false) (-1, 0, true) + (-θ (-1, 0, false) (-1, 0, true)) + θ (-1, 0, false) (0, 0, true) + (-θ (0, 0, false) (0, 0, true)) + θ (0, 0, false) (1, 0, true) else
  if v = (1, 1, true) then θ (-1, -1, false) (-1, 0, true) + (-θ (-1, 0, false) (-1, 0, true)) + θ (-1, 0, false) (-1, 1, true) + (-θ (-1, 1, false) (-1, 1, true)) + θ (-1, 1, false) (0, 1, true) + (-θ (0, 1, false) (0, 1, true)) + θ (0, 1, false) (1, 1, true) else
  if v = (2, -2, true) then θ (-1, -1, false) (0, -1, true) + (-θ (0, -2, false) (0, -1, true)) + θ (0, -2, false) (1, -2, true) + (-θ (1, -2, false) (1, -2, true)) + θ (1, -2, false) (2, -2, true) else
  if v = (2, -1, true) then θ (-1, -1, false) (0, -1, true) + (-θ (0, -1, false) (0, -1, true)) + θ (0, -1, false) (1, -1, true) + (-θ (1, -1, false) (1, -1, true)) + θ (1, -1, false) (2, -1, true) else
  0
def SixCase37Flux (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ) : Fin 6 → ℝ
  | ⟨0, _⟩ => θ (0, -1, false) (0, 0, true) + SixCase37Gauge θ (0, -1, false) - SixCase37Gauge θ (0, 0, true)
  | ⟨1, _⟩ => θ (0, 0, false) (0, 1, true) + SixCase37Gauge θ (0, 0, false) - SixCase37Gauge θ (0, 1, true)
  | ⟨2, _⟩ => θ (1, -2, false) (1, -1, true) + SixCase37Gauge θ (1, -2, false) - SixCase37Gauge θ (1, -1, true)
  | ⟨3, _⟩ => θ (1, -1, false) (1, 0, true) + SixCase37Gauge θ (1, -1, false) - SixCase37Gauge θ (1, 0, true)
  | ⟨4, _⟩ => θ (1, 0, false) (1, 1, true) + SixCase37Gauge θ (1, 0, false) - SixCase37Gauge θ (1, 1, true)
  | ⟨5, _⟩ => θ (2, -2, false) (2, -1, true) + SixCase37Gauge θ (2, -2, false) - SixCase37Gauge θ (2, -1, true)
lemma SixCase37Code_left : Function.LeftInverse SixCase37Code SixCase37V := by
  have h : ∀ x : Fin 11 ⊕ Fin 11, SixCase37Code (SixCase37V x) = x := by decide
  exact h

lemma SixCase37V_mem (x : Fin 11 ⊕ Fin 11) : SixCase37V x ∈ verts SixCase37H := by
  have h : ∀ x : Fin 11 ⊕ Fin 11, SixCase37V x ∈ verts SixCase37H := by decide
  exact h x

lemma SixCase37V_card : Fintype.card (Fin 11 ⊕ Fin 11) = (verts SixCase37H).card := by decide

noncomputable def SixCase37Equiv : Fin 11 ⊕ Fin 11 ≃ verts SixCase37H :=
  Equiv.ofBijective (fun x => ⟨SixCase37V x, SixCase37V_mem x⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun _ _ h => SixCase37Code_left.injective (congrArg Subtype.val h), by rw [Fintype.card_coe]; exact SixCase37V_card⟩)

lemma SixCase37Edge_LL (i j : Fin 11) : ¬ IsEdge SixCase37H (SixCase37L i) (SixCase37L j) := by
  have h : ∀ i j : Fin 11, ¬ IsEdge SixCase37H (SixCase37L i) (SixCase37L j) := by decide
  exact h i j
lemma SixCase37Edge_RR (i j : Fin 11) : ¬ IsEdge SixCase37H (SixCase37R i) (SixCase37R j) := by
  have h : ∀ i j : Fin 11, ¬ IsEdge SixCase37H (SixCase37R i) (SixCase37R j) := by decide
  exact h i j
lemma SixCase37Edge_LR (i : Fin 11) (j : Fin 11) : IsEdge SixCase37H (SixCase37L i) (SixCase37R j) ↔ SixCase37Adj i j=true := by
  have h : ∀ (i : Fin 11) (j : Fin 11), IsEdge SixCase37H (SixCase37L i) (SixCase37R j) ↔ SixCase37Adj i j=true := by decide
  exact h i j
lemma SixCase37Edge_RL (j : Fin 11) (i : Fin 11) : IsEdge SixCase37H (SixCase37R j) (SixCase37L i) ↔ SixCase37Adj i j=true := by
  have h : ∀ (i : Fin 11) (j : Fin 11), IsEdge SixCase37H (SixCase37R j) (SixCase37L i) ↔ SixCase37Adj i j=true := by decide
  exact h i j

lemma SixCase37EdgePhaseRow0 (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ)
    (k : Fin 11) (h : SixCase37Adj 0 k=true) :
    θ (SixCase37L 0) (SixCase37R k) + SixCase37Gauge θ (SixCase37L 0) - SixCase37Gauge θ (SixCase37R k) =
      dotVec (SixCase37Vec 0 k) (SixCase37Flux θ) := by
  fin_cases k <;> simp [SixCase37Adj] at h <;>
    simp [SixCase37L,SixCase37R,SixCase37Gauge,SixCase37Vec,SixCase37Flux,dotVec,zeroVec] <;> try ring

lemma SixCase37EdgePhaseRow1 (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ)
    (k : Fin 11) (h : SixCase37Adj 1 k=true) :
    θ (SixCase37L 1) (SixCase37R k) + SixCase37Gauge θ (SixCase37L 1) - SixCase37Gauge θ (SixCase37R k) =
      dotVec (SixCase37Vec 1 k) (SixCase37Flux θ) := by
  fin_cases k <;> simp [SixCase37Adj] at h <;>
    simp [SixCase37L,SixCase37R,SixCase37Gauge,SixCase37Vec,SixCase37Flux,dotVec,zeroVec] <;> try ring

lemma SixCase37EdgePhaseRow2 (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ)
    (k : Fin 11) (h : SixCase37Adj 2 k=true) :
    θ (SixCase37L 2) (SixCase37R k) + SixCase37Gauge θ (SixCase37L 2) - SixCase37Gauge θ (SixCase37R k) =
      dotVec (SixCase37Vec 2 k) (SixCase37Flux θ) := by
  fin_cases k <;> simp [SixCase37Adj] at h <;>
    simp [SixCase37L,SixCase37R,SixCase37Gauge,SixCase37Vec,SixCase37Flux,dotVec,zeroVec] <;> try ring

lemma SixCase37EdgePhaseRow3 (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ)
    (k : Fin 11) (h : SixCase37Adj 3 k=true) :
    θ (SixCase37L 3) (SixCase37R k) + SixCase37Gauge θ (SixCase37L 3) - SixCase37Gauge θ (SixCase37R k) =
      dotVec (SixCase37Vec 3 k) (SixCase37Flux θ) := by
  fin_cases k <;> simp [SixCase37Adj] at h <;>
    simp [SixCase37L,SixCase37R,SixCase37Gauge,SixCase37Vec,SixCase37Flux,dotVec,zeroVec] <;> try ring

lemma SixCase37EdgePhaseRow4 (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ)
    (k : Fin 11) (h : SixCase37Adj 4 k=true) :
    θ (SixCase37L 4) (SixCase37R k) + SixCase37Gauge θ (SixCase37L 4) - SixCase37Gauge θ (SixCase37R k) =
      dotVec (SixCase37Vec 4 k) (SixCase37Flux θ) := by
  fin_cases k <;> simp [SixCase37Adj] at h <;>
    simp [SixCase37L,SixCase37R,SixCase37Gauge,SixCase37Vec,SixCase37Flux,dotVec,zeroVec] <;> try ring

lemma SixCase37EdgePhaseRow5 (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ)
    (k : Fin 11) (h : SixCase37Adj 5 k=true) :
    θ (SixCase37L 5) (SixCase37R k) + SixCase37Gauge θ (SixCase37L 5) - SixCase37Gauge θ (SixCase37R k) =
      dotVec (SixCase37Vec 5 k) (SixCase37Flux θ) := by
  fin_cases k <;> simp [SixCase37Adj] at h <;>
    simp [SixCase37L,SixCase37R,SixCase37Gauge,SixCase37Vec,SixCase37Flux,dotVec,zeroVec] <;> try ring

lemma SixCase37EdgePhaseRow6 (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ)
    (k : Fin 11) (h : SixCase37Adj 6 k=true) :
    θ (SixCase37L 6) (SixCase37R k) + SixCase37Gauge θ (SixCase37L 6) - SixCase37Gauge θ (SixCase37R k) =
      dotVec (SixCase37Vec 6 k) (SixCase37Flux θ) := by
  fin_cases k <;> simp [SixCase37Adj] at h <;>
    simp [SixCase37L,SixCase37R,SixCase37Gauge,SixCase37Vec,SixCase37Flux,dotVec,zeroVec] <;> try ring

lemma SixCase37EdgePhaseRow7 (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ)
    (k : Fin 11) (h : SixCase37Adj 7 k=true) :
    θ (SixCase37L 7) (SixCase37R k) + SixCase37Gauge θ (SixCase37L 7) - SixCase37Gauge θ (SixCase37R k) =
      dotVec (SixCase37Vec 7 k) (SixCase37Flux θ) := by
  fin_cases k <;> simp [SixCase37Adj] at h <;>
    simp [SixCase37L,SixCase37R,SixCase37Gauge,SixCase37Vec,SixCase37Flux,dotVec,zeroVec] <;> try ring

lemma SixCase37EdgePhaseRow8 (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ)
    (k : Fin 11) (h : SixCase37Adj 8 k=true) :
    θ (SixCase37L 8) (SixCase37R k) + SixCase37Gauge θ (SixCase37L 8) - SixCase37Gauge θ (SixCase37R k) =
      dotVec (SixCase37Vec 8 k) (SixCase37Flux θ) := by
  fin_cases k <;> simp [SixCase37Adj] at h <;>
    simp [SixCase37L,SixCase37R,SixCase37Gauge,SixCase37Vec,SixCase37Flux,dotVec,zeroVec] <;> try ring

lemma SixCase37EdgePhaseRow9 (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ)
    (k : Fin 11) (h : SixCase37Adj 9 k=true) :
    θ (SixCase37L 9) (SixCase37R k) + SixCase37Gauge θ (SixCase37L 9) - SixCase37Gauge θ (SixCase37R k) =
      dotVec (SixCase37Vec 9 k) (SixCase37Flux θ) := by
  fin_cases k <;> simp [SixCase37Adj] at h <;>
    simp [SixCase37L,SixCase37R,SixCase37Gauge,SixCase37Vec,SixCase37Flux,dotVec,zeroVec] <;> try ring

lemma SixCase37EdgePhaseRow10 (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ)
    (k : Fin 11) (h : SixCase37Adj 10 k=true) :
    θ (SixCase37L 10) (SixCase37R k) + SixCase37Gauge θ (SixCase37L 10) - SixCase37Gauge θ (SixCase37R k) =
      dotVec (SixCase37Vec 10 k) (SixCase37Flux θ) := by
  fin_cases k <;> simp [SixCase37Adj] at h <;>
    simp [SixCase37L,SixCase37R,SixCase37Gauge,SixCase37Vec,SixCase37Flux,dotVec,zeroVec] <;> try ring

lemma SixCase37Edge_phase (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ) (i : Fin 11) (j : Fin 11) (h : SixCase37Adj i j=true) :
    θ (SixCase37L i) (SixCase37R j) + SixCase37Gauge θ (SixCase37L i) - SixCase37Gauge θ (SixCase37R j) =
      dotVec (SixCase37Vec i j) (SixCase37Flux θ) := by
  fin_cases i
  · exact SixCase37EdgePhaseRow0 θ j h
  · exact SixCase37EdgePhaseRow1 θ j h
  · exact SixCase37EdgePhaseRow2 θ j h
  · exact SixCase37EdgePhaseRow3 θ j h
  · exact SixCase37EdgePhaseRow4 θ j h
  · exact SixCase37EdgePhaseRow5 θ j h
  · exact SixCase37EdgePhaseRow6 θ j h
  · exact SixCase37EdgePhaseRow7 θ j h
  · exact SixCase37EdgePhaseRow8 θ j h
  · exact SixCase37EdgePhaseRow9 θ j h
  · exact SixCase37EdgePhaseRow10 θ j h

lemma SixCase37Diag : ∀ i, SixCase37M i i = Entry.diag ((common SixCase37Adj i i).card : ℤ) := by
  intro i;fin_cases i <;> decide +kernel

lemma SixCase37OffRow0 : ∀ k, (0:Fin 11)≠k →
    (common SixCase37Adj (0:Fin 11) k=∅ ∧ SixCase37M (0:Fin 11) k=Entry.zero) ∨
    ∃ j : Fin 11, common SixCase37Adj (0:Fin 11) k={j} ∧ SixCase37M (0:Fin 11) k=Entry.off (addVec (SixCase37Vec (0:Fin 11) j) (negVec (SixCase37Vec k j))) := by decide +kernel

lemma SixCase37OffRow1 : ∀ k, (1:Fin 11)≠k →
    (common SixCase37Adj (1:Fin 11) k=∅ ∧ SixCase37M (1:Fin 11) k=Entry.zero) ∨
    ∃ j : Fin 11, common SixCase37Adj (1:Fin 11) k={j} ∧ SixCase37M (1:Fin 11) k=Entry.off (addVec (SixCase37Vec (1:Fin 11) j) (negVec (SixCase37Vec k j))) := by decide +kernel

lemma SixCase37OffRow2 : ∀ k, (2:Fin 11)≠k →
    (common SixCase37Adj (2:Fin 11) k=∅ ∧ SixCase37M (2:Fin 11) k=Entry.zero) ∨
    ∃ j : Fin 11, common SixCase37Adj (2:Fin 11) k={j} ∧ SixCase37M (2:Fin 11) k=Entry.off (addVec (SixCase37Vec (2:Fin 11) j) (negVec (SixCase37Vec k j))) := by decide +kernel

lemma SixCase37OffRow3 : ∀ k, (3:Fin 11)≠k →
    (common SixCase37Adj (3:Fin 11) k=∅ ∧ SixCase37M (3:Fin 11) k=Entry.zero) ∨
    ∃ j : Fin 11, common SixCase37Adj (3:Fin 11) k={j} ∧ SixCase37M (3:Fin 11) k=Entry.off (addVec (SixCase37Vec (3:Fin 11) j) (negVec (SixCase37Vec k j))) := by decide +kernel

lemma SixCase37OffRow4 : ∀ k, (4:Fin 11)≠k →
    (common SixCase37Adj (4:Fin 11) k=∅ ∧ SixCase37M (4:Fin 11) k=Entry.zero) ∨
    ∃ j : Fin 11, common SixCase37Adj (4:Fin 11) k={j} ∧ SixCase37M (4:Fin 11) k=Entry.off (addVec (SixCase37Vec (4:Fin 11) j) (negVec (SixCase37Vec k j))) := by decide +kernel

lemma SixCase37OffRow5 : ∀ k, (5:Fin 11)≠k →
    (common SixCase37Adj (5:Fin 11) k=∅ ∧ SixCase37M (5:Fin 11) k=Entry.zero) ∨
    ∃ j : Fin 11, common SixCase37Adj (5:Fin 11) k={j} ∧ SixCase37M (5:Fin 11) k=Entry.off (addVec (SixCase37Vec (5:Fin 11) j) (negVec (SixCase37Vec k j))) := by decide +kernel

lemma SixCase37OffRow6 : ∀ k, (6:Fin 11)≠k →
    (common SixCase37Adj (6:Fin 11) k=∅ ∧ SixCase37M (6:Fin 11) k=Entry.zero) ∨
    ∃ j : Fin 11, common SixCase37Adj (6:Fin 11) k={j} ∧ SixCase37M (6:Fin 11) k=Entry.off (addVec (SixCase37Vec (6:Fin 11) j) (negVec (SixCase37Vec k j))) := by decide +kernel

lemma SixCase37OffRow7 : ∀ k, (7:Fin 11)≠k →
    (common SixCase37Adj (7:Fin 11) k=∅ ∧ SixCase37M (7:Fin 11) k=Entry.zero) ∨
    ∃ j : Fin 11, common SixCase37Adj (7:Fin 11) k={j} ∧ SixCase37M (7:Fin 11) k=Entry.off (addVec (SixCase37Vec (7:Fin 11) j) (negVec (SixCase37Vec k j))) := by decide +kernel

lemma SixCase37OffRow8 : ∀ k, (8:Fin 11)≠k →
    (common SixCase37Adj (8:Fin 11) k=∅ ∧ SixCase37M (8:Fin 11) k=Entry.zero) ∨
    ∃ j : Fin 11, common SixCase37Adj (8:Fin 11) k={j} ∧ SixCase37M (8:Fin 11) k=Entry.off (addVec (SixCase37Vec (8:Fin 11) j) (negVec (SixCase37Vec k j))) := by decide +kernel

lemma SixCase37OffRow9 : ∀ k, (9:Fin 11)≠k →
    (common SixCase37Adj (9:Fin 11) k=∅ ∧ SixCase37M (9:Fin 11) k=Entry.zero) ∨
    ∃ j : Fin 11, common SixCase37Adj (9:Fin 11) k={j} ∧ SixCase37M (9:Fin 11) k=Entry.off (addVec (SixCase37Vec (9:Fin 11) j) (negVec (SixCase37Vec k j))) := by decide +kernel

lemma SixCase37OffRow10 : ∀ k, (10:Fin 11)≠k →
    (common SixCase37Adj (10:Fin 11) k=∅ ∧ SixCase37M (10:Fin 11) k=Entry.zero) ∨
    ∃ j : Fin 11, common SixCase37Adj (10:Fin 11) k={j} ∧ SixCase37M (10:Fin 11) k=Entry.off (addVec (SixCase37Vec (10:Fin 11) j) (negVec (SixCase37Vec k j))) := by decide +kernel

lemma SixCase37Off : ∀ i k, i≠k →
    (common SixCase37Adj i k=∅ ∧ SixCase37M i k=Entry.zero) ∨
    ∃ j : Fin 11, common SixCase37Adj i k={j} ∧ SixCase37M i k=Entry.off (addVec (SixCase37Vec i j) (negVec (SixCase37Vec k j))) := by
  intro i
  fin_cases i
  · exact SixCase37OffRow0
  · exact SixCase37OffRow1
  · exact SixCase37OffRow2
  · exact SixCase37OffRow3
  · exact SixCase37OffRow4
  · exact SixCase37OffRow5
  · exact SixCase37OffRow6
  · exact SixCase37OffRow7
  · exact SixCase37OffRow8
  · exact SixCase37OffRow9
  · exact SixCase37OffRow10

lemma SixCase37NoDiag (i k : Fin 11) (d : ℤ) (h : SixCase37M i k=Entry.diag d) : i=k := by
  by_contra hn
  rcases SixCase37Off i k hn with ⟨_, hz⟩ | ⟨j,_,ho⟩
  · rw [hz] at h; contradiction
  · rw [ho] at h; contradiction

/-- Scalar conjugacy at an actual bipartite reverse phase. This isolates
the proof from the large reducible original adjacency and phase tables,
which overflowed the recursion-depth budget at the inline congruence. -/
theorem sixScalarConjugate (x : ℝ) :
    Complex.exp (Complex.I * (↑(-x) : ℂ)) =
      star (Complex.exp (Complex.I * (x : ℂ))) := by
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp


theorem SixCase37BoundFromPolys
    (up : UPoly) (cert : List CertRow)
    (detEq : detFuel 11 SixCase37M (List.finRange 11) 0 = up)
    (compEq : normUP up = normCert cert)
    (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ) (hskew : ∀ u v, θ v u = -θ u v) :
    traceAbs (hamiltonian SixCase37H θ) ≤ traceAbs (hamiltonian SixCase37H fun _ _ => 0) := by
  rw [← OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1.traceAbs_gauge SixCase37H θ (SixCase37Gauge θ)]
  let B := codedB SixCase37Adj SixCase37Vec
  have hrew : ∀ φ : Fin 6 → ℝ, ∀ θ' : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ,
      (∀ u v, θ' v u = -θ' u v) →
      (∀ i j, SixCase37Adj i j = true → θ' (SixCase37L i) (SixCase37R j) = dotVec (SixCase37Vec i j) φ) →
      traceAbs (hamiltonian SixCase37H θ') = traceAbs (Matrix.fromBlocks (0 : Matrix (Fin 11) (Fin 11) ℂ) (B φ) (B φ)ᴴ (0 : Matrix (Fin 11) (Fin 11) ℂ)) := by
    intro φ θ' hsk' hph'
    apply traceAbs_reindex_eq SixCase37Equiv
    ext x y
    rcases x with i | j <;> rcases y with k | l
    · simp [Matrix.reindex_apply, Matrix.submatrix_apply, SixCase37Equiv, SixCase37V, hamiltonian, SixCase37Edge_LL]
    · change hamiltonian SixCase37H θ' ⟨SixCase37L i, SixCase37V_mem (Sum.inl i)⟩ ⟨SixCase37R l, SixCase37V_mem (Sum.inr l)⟩ = B φ i l
      simp only [hamiltonian, SixCase37Edge_LR, B,codedB,phaseEntry]
      split_ifs with h
      · rw [hph' i l h]
      · rfl
    · change hamiltonian SixCase37H θ' ⟨SixCase37R j, SixCase37V_mem (Sum.inr j)⟩ ⟨SixCase37L k, SixCase37V_mem (Sum.inl k)⟩ = star (B φ k j)
      simp only [hamiltonian, SixCase37Edge_RL, B,codedB,phaseEntry]
      split_ifs with h
      · rw [hsk' (SixCase37L k) (SixCase37R j), hph' k j h]
        exact sixScalarConjugate (dotVec (SixCase37Vec k j) φ)
      · simp
    · simp [Matrix.reindex_apply, Matrix.submatrix_apply, SixCase37Equiv, SixCase37V, hamiltonian, SixCase37Edge_RR]
  rw [hrew (SixCase37Flux θ) (fun u v => θ u v + SixCase37Gauge θ u - SixCase37Gauge θ v) (fun u v => by rw [hskew v u]; ring) (fun i j h => SixCase37Edge_phase θ i j h)]
  rw [hrew (fun _ => 0) (fun _ _ => 0) (fun _ _ => by ring) (fun i j _ => by simp [dotVec])]
  apply traceAbs_bipartite_le_of_det_le
  intro t ht
  have hd : ∀ φ : Fin 6 → ℝ, (Matrix.det ((1 : Matrix (Fin 11) (Fin 11) ℂ) + ((t ^ 2 : ℝ) : ℂ) • (B φ * (B φ)ᴴ))).re = evalUPR φ up (t ^ 2) := by
    intro φ
    have H := detFuel_eq_det (M := SixCase37M) (φ := φ) (u := ((t ^ 2 : ℝ) : ℂ)) (A := B φ * (B φ)ᴴ)
      (fun i => ⟨_, SixCase37Diag i⟩) SixCase37NoDiag
      (fun i k => BBH_eq SixCase37Adj SixCase37Vec SixCase37M SixCase37Diag SixCase37Off φ i k)
    rw [← H, detEq,evalUP_re]
  rw [hd (SixCase37Flux θ), hd (fun _ => 0)]
  exact evalUPR_le_cert (SixCase37Flux θ) up cert (t^2) (sq_nonneg t) compEq

end Astra2.BenzenoidSix
end
namespace Astra2.BenzenoidSix
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
theorem SixCase37ActualBound
    (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ)
    (hskew : ∀ u v, θ v u = -θ u v) :
    traceAbs (hamiltonian SixCase37H θ) ≤ traceAbs (hamiltonian SixCase37H fun _ _=>0) := by
  apply SixCase37BoundFromPolys SixGap37UP SixGap37Cert _ SixGap37CompEq θ hskew
  have hm : SixCase37M=SixDet37M := rfl
  have hu : SixDet37UP=SixGap37UP := rfl
  rw [hm,←hu]
  exact SixDet37Eq

end Astra2.BenzenoidSix

open OMA.S_benzenoid_zero_flux_minimises_huckel_energy Astra2.BenzenoidSix in
theorem OMA.solution : OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1.H3 := by
  intro θ hθ
  exact SixCase37ActualBound θ hθ
