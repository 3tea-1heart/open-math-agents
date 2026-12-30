import OMAStatements.S_mo_422851

open InnerProductSpace
open scoped ContDiff Laplacian

namespace OMA.TransverseTorus

private lemma two_le_infty : (2 : ℕ∞ω) ≤ ∞ :=
  WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top)

-- 先减去平均值，消除原函数在一个周期上的增量。
private lemma periodicPrimitive (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
    (hp : Function.Periodic f 1) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ Function.Periodic g 1 ∧
      deriv g = fun x => f x - ∫ t in (0 : ℝ)..1, f t := by
  let m := ∫ t in (0 : ℝ)..1, f t
  let h := fun x => f x - m
  have hs : ContDiff ℝ ∞ h := hf.sub contDiff_const
  have ht : Function.Periodic h 1 := fun x => by simp only [h, hp x]
  have hz : (∫ t in (0 : ℝ)..1, h t) = 0 := by
    unfold h
    rw [intervalIntegral.integral_sub (hf.continuous.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_const]
    simp [m]
  let g := fun x => ∫ t in (0 : ℝ)..x, h t
  have hd (x : ℝ) : HasDerivAt g (h x) x :=
    intervalIntegral.integral_hasDerivAt_right (hs.continuous.intervalIntegrable _ _)
      hs.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter hs.continuous.continuousAt
  have de : deriv g = h := funext fun x => (hd x).deriv
  refine ⟨g, contDiff_infty_iff_deriv.mpr ⟨fun x => (hd x).differentiableAt, de.symm ▸ hs⟩,
    ?_, de⟩
  intro x
  unfold g
  rw [ht.intervalIntegral_add_eq_add 0 x (fun a b => hs.continuous.intervalIntegrable a b),
    zero_add, hz, add_zero]

-- 计算一维函数沿实线性方向拉回后的平面 Laplacian。
private lemma laplacePullback (L : ℂ →L[ℝ] ℝ) {u : ℝ → ℝ} (hu : ContDiff ℝ ∞ u)
    (z : ℂ) :
    Δ (u ∘ L) z = (L 1 ^ 2 + L Complex.I ^ 2) * iteratedDeriv 2 u (L z) := by
  simp only [laplacian_eq_iteratedFDeriv_complexPlane,
    L.iteratedFDeriv_comp_right hu z (i := 2) two_le_infty,
    ContinuousMultilinearMap.compContinuousLinearMap_apply,
    iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, Fin.prod_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
  ring

private lemma solveDirection (Λ : Submodule ℤ ℂ) (L : ℂ →L[ℝ] ℝ) (hL : L ≠ 0)
    (hint : ∀ w ∈ Λ, ∃ m : ℤ, L w = (m : ℝ))
    (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (hp : Function.Periodic f 1) :
    ∃ v : ℂ → ℝ, ContDiff ℝ ∞ v ∧ (∀ w ∈ Λ, Function.Periodic v w) ∧
      ∀ z, Δ v z = f (L z) - ∫ t in (0 : ℝ)..1, f t := by
  obtain ⟨g, hg, hgp, dg⟩ := periodicPrimitive f hf hp
  obtain ⟨u, hu, hup, du⟩ := periodicPrimitive g hg hgp
  have ddu : iteratedDeriv 2 u = fun x => f x - ∫ t in (0 : ℝ)..1, f t := by
    rw [show 2 = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, du,
      deriv_sub_const_fun, dg]
  let q := L 1 ^ 2 + L Complex.I ^ 2
  have hq : q ≠ 0 := by
    intro h
    unfold q at h
    have h1 : L 1 = 0 := by nlinarith [sq_nonneg (L Complex.I)]
    have hI : L Complex.I = 0 := by nlinarith [sq_nonneg (L 1)]
    apply hL
    ext z
    have he : z.re • (1 : ℂ) + z.im • Complex.I = z := by
      simpa only [Complex.real_smul, mul_one] using z.re_add_im
    calc
      L z = L (z.re • (1 : ℂ) + z.im • Complex.I) := congrArg L he.symm
      _ = 0 := by rw [map_add, map_smul, map_smul, h1, hI, smul_zero, smul_zero, add_zero]
  have hc : ContDiff ℝ ∞ (u ∘ L) := hu.comp L.contDiff
  refine ⟨q⁻¹ • (u ∘ L), hc.const_smul q⁻¹, ?_, ?_⟩
  · intro w hw z
    obtain ⟨m, hm⟩ := hint w hw
    have hm' : Function.Periodic u (m : ℝ) := by simpa using hup.int_mul m
    simp only [Pi.smul_apply, Function.comp_apply, map_add, hm, hm' (L z)]
  · intro z
    have hc2 : ContDiff ℝ 2 (u ∘ L) := hc.of_le two_le_infty
    rw [laplacian_smul _ (hc2.contDiffAt (x := z)), laplacePullback L hu, ddu,
      smul_eq_mul, inv_mul_cancel_left₀ hq]

private lemma laplaceSum {n : ℕ} (v : Fin n → ℂ → ℝ) (hv : ∀ i, ContDiff ℝ ∞ (v i))
    (z : ℂ) : Δ (fun x => ∑ i, v i x) z = ∑ i, Δ (v i) z := by
  have h (i : Fin n) (_ : i ∈ Finset.univ) : ContDiffAt ℝ (↑(2 : ℕ)) (v i) z :=
    (hv i).contDiffAt.of_le two_le_infty
  simp only [laplacian_eq_iteratedFDeriv_complexPlane, iteratedFDeriv_fun_sum_apply h,
    sum_apply, Finset.sum_add_distrib]

-- Laplacian 为常数时，每个平移差都是有界调和函数。取最大值点即可
-- 排除非零的平移增量，同时推出原 Laplacian 必为零。
private lemma constantOfLaplace (Λ : Submodule ℤ ℂ) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (u : ℂ → ℝ) (hu : ContDiff ℝ 2 u) (hp : ∀ w ∈ Λ, Function.Periodic u w)
    (c : ℝ) (he : ∀ z, Δ u z = c) : (∀ z, u z = u 0) ∧ c = 0 := by
  have hcompact := IsZLattice.isCompact_range_of_periodic Λ u hu.continuous
    (fun z w hw => hp w hw z)
  obtain ⟨_, ⟨p, rfl⟩, hmax⟩ := hcompact.exists_isGreatest (Set.range_nonempty u)
  have step (a z : ℂ) : u (z + a) ≤ u z := by
    let t := fun x => u (x + a)
    have ht : ContDiff ℝ 2 t := hu.comp (contDiff_id.add contDiff_const)
    have hd : Δ (t - u) = 0 := by
      funext x
      rw [(ht.contDiffAt (x := x)).laplacian_sub hu.contDiffAt]
      have hshift : Δ t x = Δ u (x + a) := by
        simp only [t, laplacian_eq_iteratedFDeriv_complexPlane, iteratedFDeriv_comp_add_right]
      rw [hshift, he, he, sub_self, Pi.zero_apply]
    have hh : HarmonicOnNhd (t - u) Set.univ := fun x _ =>
      ⟨(ht.sub hu).contDiffAt, Filter.EventuallyEq.of_eq hd⟩
    have hb := IsZLattice.isCompact_range_of_periodic Λ (t - u) (ht.sub hu).continuous
      (fun x w hw => ((hp w hw).add_const a).sub (hp w hw) x)
    have h := bounded_harmonic_on_complex_plane_is_constant _ hh hb.isBounded z p
    change u (z + a) - u z = u (p + a) - u p at h
    exact sub_nonpos.mp (h.le.trans (sub_nonpos.mpr (hmax (Set.mem_range_self (p + a)))))
  have hconst (z : ℂ) : u z = u 0 := by
    apply le_antisymm
    · simpa using step z 0
    · simpa using step (-z) z
  refine ⟨hconst, ?_⟩
  have h0 := he 0
  rw [show u = fun _ => u 0 from funext hconst, laplacian_const, Pi.zero_apply] at h0
  exact h0.symm

end OMA.TransverseTorus

open OMA.TransverseTorus

theorem OMA.solution : type_of% @OMA.S_mo_422851.main := by
  intro Λ _ _ n ℓ f V hℓ hint hf hp hV
  choose v hv hvp hvΔ using fun i => solveDirection Λ (ℓ i) (hℓ i) (hint i) (f i) (hf i) (hp i)
  let φ := fun z => ∑ i, v i z
  let m := ∑ i, ∫ t in (0 : ℝ)..1, f i t
  have hs : ContDiff ℝ ∞ φ := ContDiff.sum (fun i _ => hv i)
  have hper (w : ℂ) (hw : w ∈ Λ) : Function.Periodic φ w := by
    intro z
    exact Finset.sum_congr rfl (fun i _ => hvp i w hw z)
  have he (z : ℂ) : Δ φ z = V z - m := by
    unfold φ m
    rw [laplaceSum v hv z, hV z, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun i _ => hvΔ i z)
  -- 对比任意解和上面构造的去平均值解，同时得到唯一性和质量约束。
  have compareSol (ψ : ℂ → ℝ) (hψ : ContDiff ℝ 2 ψ)
      (hψp : ∀ w ∈ Λ, Function.Periodic ψ w) (hψe : ∀ z, 1 + Δ ψ z = V z) :
      (∃ c : ℝ, ∀ z, ψ z = φ z + c) ∧ m = 1 := by
    have hs2 : ContDiff ℝ 2 φ := hs.of_le two_le_infty
    have hd (z : ℂ) : Δ (ψ - φ) z = m - 1 := by
      rw [(hψ.contDiffAt (x := z)).laplacian_sub hs2.contDiffAt, he z]
      linarith [hψe z]
    obtain ⟨hc, hm⟩ := constantOfLaplace Λ (ψ - φ) (hψ.sub hs2)
      (fun w hw => (hψp w hw).sub (hper w hw)) (m - 1) hd
    refine ⟨⟨ψ 0 - φ 0, fun z => ?_⟩, sub_eq_zero.mp hm⟩
    have hz : ψ z - φ z = ψ 0 - φ 0 := hc z
    linarith
  constructor
  · rintro ⟨hpos, hm⟩
    have heq (z : ℂ) : 1 + Δ φ z = V z := by
      rw [he z, show m = 1 from hm]
      ring
    exact ⟨φ, hs, hper, fun z => (heq z).symm ▸ hpos z, heq,
      fun ψ hψ hψp hψe => (compareSol ψ hψ hψp hψe).1⟩
  · rintro ⟨ψ, hψ, hψp, hpos, hψe, _⟩
    exact ⟨fun z => (hψe z) ▸ hpos z, (compareSol ψ (hψ.of_le two_le_infty) hψp hψe).2⟩
