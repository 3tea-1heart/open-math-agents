import FormalConjectures.Paper.DeGiorgi
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
先在九维构造解，再用正交投影升维。把第一个坐标记作竖直方向，其余八个坐标分为两组。
在水平圆柱外加入源项，通过平移比较和连续变形固定高度 6 处的采样值。
圆柱半径趋于无穷时，局部紧性给出整空间解。反射对称和采样值排除超平面水平集。

构造的关键是延伸到大半径的严格上屏障。Cone 给出两组坐标平方和之差的角向修正。
Correction 解一维线性化方程，Residual 估计余项，Horizontal 计算水平拉普拉斯量。
最后先加入小的二次扰动使子水平集紧致，再压缩竖直自变量，使竖直二阶导数的影响任意小。
-/
namespace DG
open EuclideanGeometry InnerProductSpace Set Filter Metric
open scoped Laplacian Topology
noncomputable section

-- 比较原理和正导数引理取自 open-math-agents 的 DeGiorgi_ge_nine.R1.H1.R2
-- Credit: @bigdegenenergy, @huurou
private theorem trace_lines {n : ℕ} {f : ℝ^n → ℝ} (hf : ContDiff ℝ 2 f) (x : ℝ^n) :
    (Δ f) x = ∑ i, deriv (deriv (fun t : ℝ => f (x + t • (EuclideanSpace.basisFun (Fin n) ℝ i)))) 0 := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis f (EuclideanSpace.basisFun (Fin n) ℝ)]
  apply Finset.sum_congr rfl
  intro i _
  let d := EuclideanSpace.basisFun (Fin n) ℝ i
  have hl (t : ℝ) : HasDerivAt (fun s : ℝ => x + s • d) d t := by
    simpa using (((hasDerivAt_id t).smul_const d).const_add x)
  have h1 (t : ℝ) := (hf.differentiable (by norm_num) (x + t • d)).hasFDerivAt.comp_hasDerivAt t (hl t)
  have h2 : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have h3 := ((h2.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt 0 (hl 0)).clm_apply
    (hasDerivAt_const (0 : ℝ) d)
  have he : deriv (fun t : ℝ => f (x + t • d)) = fun t => fderiv ℝ f (x + t • d) d :=
    funext fun t => (h1 t).deriv
  change iteratedFDeriv ℝ 2 f x ![d, d] = deriv (deriv (fun t : ℝ => f (x + t • d))) 0
  rw [he, iteratedFDeriv_two_apply]
  simpa using h3.deriv.symm

private theorem laplacian_min {n : ℕ} {f : ℝ^n → ℝ} (hf : ContDiff ℝ 2 f) {x : ℝ^n}
    (hm : ∀ y, f x ≤ f y) : 0 ≤ (Δ f) x := by
  rw [trace_lines hf]
  refine Finset.sum_nonneg fun i _ => ?_
  let g (t : ℝ) := f (x + t • (EuclideanSpace.basisFun (Fin n) ℝ i))
  have hmin : IsLocalMin g 0 :=
    Filter.Eventually.of_forall fun t => by simpa [g] using hm (x + t • _)
  by_contra! h
  have hc : Continuous g := hf.continuous.comp (by fun_prop)
  have hmax := isLocalMax_of_deriv_deriv_neg h hmin.deriv_eq_zero hc.continuousAt
  have eq : g =ᶠ[𝓝 0] fun _ => g 0 := (hmin.and hmax).mono fun t ht => le_antisymm ht.2 ht.1
  have hz : deriv (deriv g) 0 = 0 := by simpa using eq.deriv.deriv_eq
  exact (not_lt_of_ge hz.ge) h

private theorem radial_laplacian {n : ℕ} {g d dd : ℝ → ℝ} (hg : ContDiff ℝ 2 g)
    (h1 : ∀ z, HasDerivAt g (d z) z) (h2 : ∀ z, HasDerivAt d (dd z) z) (x : ℝ^n) :
    (Δ (fun y : ℝ^n => g (‖y‖ ^ 2))) x = 4 * ‖x‖ ^ 2 * dd (‖x‖ ^ 2) + 2 * n * d (‖x‖ ^ 2) := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have hf : ContDiff ℝ 2 (fun y : ℝ^n => g (‖y‖ ^ 2)) := hg.comp (contDiff_norm_sq ℝ)
  rw [trace_lines hf]
  have term (i : Fin n) : deriv (deriv (fun t : ℝ => g (‖x + t • b i‖ ^ 2))) 0 =
      4 * (inner ℝ x (b i)) ^ 2 * dd (‖x‖ ^ 2) + 2 * d (‖x‖ ^ 2) := by
    let q (t : ℝ) := ‖x‖ ^ 2 + 2 * inner ℝ x (b i) * t + t ^ 2
    have eq (t : ℝ) : ‖x + t • b i‖ ^ 2 = q t := by
      rw [norm_add_sq_real, norm_smul, b.orthonormal.norm_eq_one, mul_one, Real.norm_eq_abs,
        sq_abs, real_inner_smul_right]
      dsimp [q]
      ring
    have dq (t : ℝ) : HasDerivAt q (2 * inner ℝ x (b i) + 2 * t) t := by
      apply ((((hasDerivAt_id t).const_mul (2 * inner ℝ x (b i))).const_add (‖x‖ ^ 2)).add
        (hasDerivAt_pow 2 t)).congr_deriv
      simp
    have hfirst : deriv (fun t => g (q t)) = fun t => d (q t) * (2 * inner ℝ x (b i) + 2 * t) :=
      funext fun t => ((h1 _).comp t (dq t)).deriv
    simp_rw [eq]
    rw [hfirst]
    have h := ((h2 _).comp 0 (dq 0)).mul
      (((hasDerivAt_id (0 : ℝ)).const_mul 2).const_add (2 * inner ℝ x (b i)))
    exact h.deriv.trans (by simp [q]; ring)
  change (∑ i, deriv (deriv (fun t : ℝ => g (‖x + t • b i‖ ^ 2))) 0) = _
  simp_rw [term]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, b.sum_sq_inner_left]
  simp
  ring

private theorem weak_maximum {n : ℕ} {v : ℝ^n → ℝ} (hv : ContDiff ℝ 2 v) {B c : ℝ}
    (hB : ∀ x, B ≤ v x) (hc : 0 < c) (hΔ : ∀ x, v x < 0 → (Δ v) x ≤ c * v x) :
    ∀ x, 0 ≤ v x := by
  intro x
  by_contra! hx
  let ε := -(c * v x) / (2 * n + c * ‖x‖ ^ 2 + 1)
  have hden : 0 < 2 * (n : ℝ) + c * ‖x‖ ^ 2 + 1 := by positivity
  have hε : 0 < ε := div_pos (neg_pos.mpr (mul_neg_of_pos_of_neg hc hx)) hden
  have heq : ε * (2 * n + c * ‖x‖ ^ 2 + 1) = -(c * v x) := div_mul_cancel₀ _ hden.ne'
  let P (z : ℝ^n) := ε * ‖z‖ ^ 2
  have hP : ContDiff ℝ 2 P := contDiff_const.mul (contDiff_norm_sq ℝ)
  have hp : ∀ z, (Δ P) z = 2 * n * ε := by
    intro z
    have h := radial_laplacian (g := fun t => ε * t) (d := fun _ => ε) (dd := fun _ => 0)
      (contDiff_const.mul contDiff_id) (fun t => by simpa using (hasDerivAt_id t).const_mul ε)
      (fun t => hasDerivAt_const t ε) z
    simpa only [mul_zero, zero_add] using h
  obtain ⟨y, hm⟩ := (hv.add hP).continuous.exists_forall_le' x (by
    have hlim : Tendsto (fun z : ℝ^n => ε * ‖z‖ ^ 2) (cocompact _) atTop :=
      (tendsto_norm_cocompact_atTop.atTop_mul_atTop₀ tendsto_norm_cocompact_atTop |>.const_mul_atTop
        hε).congr fun _ => by rw [pow_two]
    filter_upwards [hlim.eventually_ge_atTop (v x + P x - B)] with z hz
    change v x + P x ≤ v z + P z
    change _ ≤ P z at hz
    linarith [hB z])
  have hmin := laplacian_min (hv.add hP) hm
  change 0 ≤ (Δ (v + P)) y at hmin
  rw [hv.contDiffAt.laplacian_add hP.contDiffAt, hp] at hmin
  have hy : v y ≤ v x + ε * ‖x‖ ^ 2 := by
    have h := hm x
    change v y + ε * ‖y‖ ^ 2 ≤ v x + ε * ‖x‖ ^ 2 at h
    linarith [mul_nonneg hε.le (sq_nonneg ‖y‖)]
  have hs : c * (v x + ε * ‖x‖ ^ 2) + 2 * n * ε < 0 := by nlinarith only [heq, hε]
  have hneg : v y < 0 := by
    by_contra! h
    nlinarith only [mul_nonneg hc.le (h.trans hy), hs,
      mul_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) hε.le]
  linarith [hΔ y hneg, mul_le_mul_of_nonneg_left hy hc.le]

private theorem gaussian_minorant {n : ℕ} {v : ℝ^n → ℝ} (hv : ContDiff ℝ 2 v) (hn : ∀ x, 0 ≤ v x)
    {K r m a : ℝ} (hK : 0 < K) (hr : 0 < r) (hm : 0 < m) (ha : 0 < a)
    (har : K ≤ 4 * a ^ 2 * r ^ 2 - 2 * n * a) (hin : ∀ x, ‖x‖ < r → m ≤ v x)
    (hout : ∀ x, (Δ v) x ≤ K * v x) : ∀ x, m * Real.exp (-a * ‖x‖ ^ 2) ≤ v x := by
  let g (z : ℝ) := m * Real.exp (-a * z)
  let b (x : ℝ^n) := g (‖x‖ ^ 2)
  have cg : ContDiff ℝ 2 g := by dsimp [g]; fun_prop
  have cb : ContDiff ℝ 2 b := cg.comp (contDiff_norm_sq ℝ)
  have dg (t : ℝ) : HasDerivAt g (-a * g t) t := by
    apply ((((hasDerivAt_id t).const_mul (-a)).exp).const_mul m).congr_deriv
    dsimp [g]
    ring
  have ddg (t : ℝ) : HasDerivAt (fun z => -a * g z) (a ^ 2 * g t) t := by
    apply ((dg t).const_mul (-a)).congr_deriv
    ring
  have hb (x : ℝ^n) : (Δ b) x = (4 * a ^ 2 * ‖x‖ ^ 2 - 2 * n * a) * b x :=
    (radial_laplacian cg dg ddg x).trans (by dsimp [b]; ring)
  have bp (x : ℝ^n) : 0 < b x := mul_pos hm (Real.exp_pos _)
  have bmax (x : ℝ^n) : b x ≤ m :=
    (mul_le_mul_of_nonneg_left
      (Real.exp_le_one_iff.mpr (by nlinarith [mul_nonneg ha.le (sq_nonneg ‖x‖)]))
      hm.le).trans_eq (mul_one m)
  have hh := weak_maximum (v := v - b) (hv.sub cb) (B := -m) (c := K)
    (fun x => by change -m ≤ v x - b x; linarith [bmax x, hn x]) hK (by
      intro x hx
      change v x - b x < 0 at hx
      have hxr : r ≤ ‖x‖ := by by_contra! h; linarith [hin x h, bmax x]
      have hsq : r ^ 2 ≤ ‖x‖ ^ 2 := by gcongr
      have hcoef : K ≤ 4 * a ^ 2 * ‖x‖ ^ 2 - 2 * n * a := by
        linarith [mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 4 * a ^ 2)]
      rw [hv.contDiffAt.laplacian_sub cb.contDiffAt, hb]
      change _ ≤ K * (v x - b x)
      linarith [hout x, mul_le_mul_of_nonneg_right hcoef (bp x).le])
  exact fun x => sub_nonneg.mp (hh x)

private theorem vertical_jet {n : ℕ} {u : ℝ^n → ℝ} (hu : ContDiff ℝ 2 u) (e x : ℝ^n) (t : ℝ) :
    HasDerivAt (fun s : ℝ => u (x + s • e)) (fderiv ℝ u (x + t • e) e) t :=
  (hu.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt t
    (by simpa using ((hasDerivAt_id t).smul_const e).const_add x)

private theorem strict_vertical_deriv_at_origin_of_monotone {n : ℕ} {u : ℝ^n → ℝ}
    (hu : ContDiff ℝ 2 u) {C : ℝ} (hC : ∀ x, |u x| ≤ C)
    (hpde : ∀ x, (Δ u) x + u x - (u x) ^ 3 = 0)
    (e : ℝ^n) (he : ‖e‖ = 1)
    (hmono : ∀ x : ℝ^n, ∀ h : ℝ, 0 ≤ h → u x ≤ u (x + h • e))
    (hanchor : 0 < fderiv ℝ u 0 e) :
    ∀ x : ℝ^n, 0 < fderiv ℝ u x e := by
  let V := fun x : ℝ^n => fderiv ℝ u x e
  let m := V 0 / 2
  have hm : 0 < m := half_pos hanchor
  have hcont : Continuous V := hu.continuous_fderiv (by norm_num) |>.clm_apply continuous_const
  have hnh : ∀ᶠ x in 𝓝 (0 : ℝ^n), m < V x := hcont.continuousAt (lt_mem_nhds (half_lt_self hanchor))
  obtain ⟨R, hR, hball⟩ := Metric.mem_nhds_iff.mp hnh
  let r := R / 2
  have hr : 0 < r := half_pos hR
  let K := 3 * C ^ 2 + 1
  have hK : 0 < K := by dsimp [K]; positivity
  let a := 1 + (2 * n + K) / r ^ 2
  have ha : 0 < a := by dsimp [a]; positivity
  have ha1 : 1 ≤ a := le_add_of_nonneg_right (by positivity : 0 ≤ (2 * (n : ℝ) + K) / r ^ 2)
  have har : K ≤ 4 * a ^ 2 * r ^ 2 - 2 * n * a := by
    have h := div_mul_cancel₀ (2 * (n : ℝ) + K) (pow_ne_zero 2 hr.ne')
    have h1 : 2 * n + K ≤ a * r ^ 2 := by dsimp [a]; nlinarith only [h, sq_nonneg r]
    have h2 : K ≤ 4 * a * r ^ 2 - 2 * n := by nlinarith [mul_nonneg ha.le (sq_nonneg r)]
    have h3 := mul_le_mul ha1 h2 hK.le ha.le
    nlinarith only [h3]
  intro x
  have hlim := (vertical_jet hu e x 0).tendsto_slope_zero_right
  have hlow : m * Real.exp (-a * ‖x‖ ^ 2) ≤ V x := by
    apply le_of_tendsto_of_tendsto tendsto_const_nhds (by simpa [V, smul_eq_mul] using hlim)
    have pos : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h := self_mem_nhdsWithin
    have small : ∀ᶠ h : ℝ in 𝓝[>] 0, h < r := nhdsWithin_le_nhds (Iio_mem_nhds hr)
    filter_upwards [pos, small] with h hh hhr
    let U := fun y : ℝ^n => u (y + h • e)
    let w := fun y : ℝ^n => h⁻¹ * (U y - u y)
    have hU : ContDiff ℝ 2 U := hu.comp (contDiff_id.add contDiff_const)
    have hw : ContDiff ℝ 2 w := contDiff_const.mul (hU.sub hu)
    have hwnonneg : ∀ y : ℝ^n, 0 ≤ w y := fun y =>
      mul_nonneg (inv_nonneg.mpr hh.le) (sub_nonneg.mpr (hmono y h hh.le))
    have hshift (y : ℝ^n) : (Δ U) y = (Δ u) (y + h • e) := by
      simp only [U, laplacian_eq_iteratedFDeriv_stdOrthonormalBasis, iteratedFDeriv_comp_add_right]
    have hΔw (y : ℝ^n) : (Δ w) y ≤ K * w y := by
      have heq : (Δ w) y = ((U y) ^ 2 + U y * u y + (u y) ^ 2 - 1) * w y := by
        change (Δ (h⁻¹ • (U - u))) y = _
        have hsub : ContDiffAt ℝ 2 (U - u) y := (hU.sub hu).contDiffAt
        rw [laplacian_smul h⁻¹ hsub, hU.contDiffAt.laplacian_sub hu.contDiffAt, hshift]
        have h1 := hpde (y + h • e)
        have h2 := hpde y
        change h⁻¹ * ((Δ u) (y + h • e) - (Δ u) y) =
          ((U y) ^ 2 + U y * u y + (u y) ^ 2 - 1) * (h⁻¹ * (U y - u y))
        dsimp only [U]
        linear_combination h⁻¹ * (h1 - h2)
      rw [heq]
      apply mul_le_mul_of_nonneg_right _ (hwnonneg y)
      have h1 : |U y| ≤ C := hC (y + h • e)
      have h2 : |u y| ≤ C := hC y
      have s1 : U y ^ 2 ≤ C ^ 2 :=
        (sq_le_sq₀ (abs_nonneg _) ((abs_nonneg _).trans h1)).2 h1 |>.trans_eq' (sq_abs _)
      have s2 : u y ^ 2 ≤ C ^ 2 :=
        (sq_le_sq₀ (abs_nonneg _) ((abs_nonneg _).trans h2)).2 h2 |>.trans_eq' (sq_abs _)
      dsimp [K]
      nlinarith [sq_nonneg (U y - u y)]
    apply gaussian_minorant (v := w) hw hwnonneg hK hr hm ha har _ hΔw x
    intro y hy
    let f := fun t : ℝ => u (y + t • e)
    obtain ⟨t, ht, hd⟩ := exists_hasDerivAt_eq_slope f (fun t => V (y + t • e)) hh
      ((hu.continuous.comp (by fun_prop)).continuousOn) (fun t _ => vertical_jet hu e y t)
    have hn' : ‖y + t • e‖ < R := by
      have hnorm := norm_add_le y (t • e)
      rw [norm_smul, he, mul_one, Real.norm_eq_abs, abs_of_pos ht.1] at hnorm
      dsimp [r] at hy hhr
      linarith [ht.2]
    have hm' : m < V (y + t • e) := hball (by rwa [Metric.mem_ball, dist_zero_right])
    change m ≤ h⁻¹ * (u (y + h • e) - u y)
    simpa [f, div_eq_inv_mul] using (hm'.le.trans_eq hd)
  exact (mul_pos hm (Real.exp_pos _)).trans_le hlow

private theorem strict_vertical_deriv_of_monotone {u : ℝ^9 → ℝ}
    (hu : DeGiorgi.IsBoundedSolution u)
    (hmono : ∀ x : ℝ^9, ∀ h : ℝ, 0 ≤ h →
      u x ≤ u (x + h • EuclideanSpace.single (0 : Fin 9) (1 : ℝ)))
    {t₁ t₂ : ℝ} (ht : t₁ < t₂)
    (hsep : u (t₁ • EuclideanSpace.single (0 : Fin 9) (1 : ℝ)) <
            u (t₂ • EuclideanSpace.single (0 : Fin 9) (1 : ℝ))) :
    DeGiorgi.HasPositiveDeriv u := by
  let e : ℝ^9 := EuclideanSpace.single (0 : Fin 9) (1 : ℝ)
  have he : ‖e‖ = 1 := by simp [e, EuclideanSpace.single]
  let f : ℝ → ℝ := fun t => u (0 + t • e)
  obtain ⟨t₀, _, hd⟩ := exists_hasDerivAt_eq_slope f
    (fun t => fderiv ℝ u (0 + t • e) e) ht
    ((hu.regular.continuous.comp (by fun_prop)).continuousOn)
    (fun t _ => vertical_jet hu.regular e 0 t)
  have hpos0 : 0 < fderiv ℝ u (t₀ • e) e := by
    have hslope : 0 < (f t₂ - f t₁) / (t₂ - t₁) :=
      div_pos (by simpa [f] using sub_pos.mpr hsep) (sub_pos.mpr ht)
    rw [zero_add] at hd
    linarith
  let p₀ : ℝ^9 := t₀ • e
  let u' : ℝ^9 → ℝ := fun z => u (z + p₀)
  have hu' : ContDiff ℝ 2 u' := hu.regular.comp (contDiff_id.add contDiff_const)
  obtain ⟨C, hC⟩ := hu.bounded
  have hC' : ∀ z, |u' z| ≤ C := fun z => hC (z + p₀)
  have hpde' : ∀ z, (Δ u') z + u' z - (u' z) ^ 3 = 0 := by
    intro z
    have hshift : (Δ u') z = (Δ u) (z + p₀) := by
      simp only [u', laplacian_eq_iteratedFDeriv_stdOrthonormalBasis, iteratedFDeriv_comp_add_right]
    rw [hshift]
    exact hu.solution (z + p₀)
  have hmono' : ∀ z : ℝ^9, ∀ h : ℝ, 0 ≤ h → u' z ≤ u' (z + h • e) := by
    intro z h hh
    change u (z + p₀) ≤ u (z + h • e + p₀)
    have hadd : z + h • e + p₀ = (z + p₀) + h • e := by abel
    rw [hadd]
    exact hmono (z + p₀) h hh
  have hfderiv' : ∀ z : ℝ^9, fderiv ℝ u' z e = fderiv ℝ u (z + p₀) e := by
    intro z
    have h1 := (hu.regular.differentiable (by norm_num) (z + p₀)).hasFDerivAt
    have h2 : HasFDerivAt (fun y : ℝ^9 => y + p₀) (ContinuousLinearMap.id ℝ (ℝ^9)) z :=
      (hasFDerivAt_id z).add_const p₀
    have hcomp : HasFDerivAt u' (fderiv ℝ u (z + p₀)) z := by
      simpa [u', Function.comp_def] using h1.comp z h2
    rw [hcomp.fderiv]
  have hanchor' : 0 < fderiv ℝ u' 0 e := by
    rw [hfderiv' 0, zero_add]
    exact hpos0
  have hall' := strict_vertical_deriv_at_origin_of_monotone hu' hC' hpde' e he hmono' hanchor'
  intro x
  rw [(hu.regular.differentiable (by norm_num) x).lineDeriv_eq_fderiv]
  have hx := hall' (x - p₀)
  rw [hfderiv', sub_add_cancel] at hx
  exact hx


-- 投影升维取自 DeGiorgi_ge_nine.R2，Credit: @huurou
theorem coordinate_laplacian {m n : ℕ} (h : m ≤ n) (u : ℝ^m → ℝ) (hu : ContDiff ℝ 2 u) :
    let p := fun x : ℝ^n => WithLp.toLp 2 (fun i : Fin m => x (i.castLE h))
    ∀ x, (Δ (u ∘ p)) x = (Δ u) (p x) := by
  let P : ℝ^n →L[ℝ] ℝ^m :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m => ℝ)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun i : Fin m => PiLp.proj 2 (fun _ : Fin n => ℝ) (i.castLE h))
  have hin (i : Fin m) : P (EuclideanSpace.single (i.castLE h) 1) = EuclideanSpace.single i 1 := by
    ext j
    change EuclideanSpace.single (i.castLE h) (1 : ℝ) (j.castLE h) = EuclideanSpace.single i (1 : ℝ) j
    simp only [EuclideanSpace.single, PiLp.single_apply, Fin.ext_iff, Fin.val_castLE]
  have hout (j : Fin n) (hj : j ∉ Set.range (Fin.castLE h)) : P (EuclideanSpace.single j 1) = 0 := by
    ext i
    have hij : i.castLE h ≠ j := fun he => hj ⟨i, he⟩
    change EuclideanSpace.single j (1 : ℝ) (i.castLE h) = 0
    simp only [EuclideanSpace.single, PiLp.single_apply, if_neg hij]
  change ∀ x : ℝ^n, (Δ (u ∘ P)) x = (Δ u) (P x)
  intro x
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis (u ∘ P) (EuclideanSpace.basisFun (Fin n) ℝ),
      laplacian_eq_iteratedFDeriv_orthonormalBasis u (EuclideanSpace.basisFun (Fin m) ℝ)]
  simp only [EuclideanSpace.basisFun_apply, P.iteratedFDeriv_comp_right hu x (i := 2) (by norm_num),
    ContinuousMultilinearMap.compContinuousLinearMap_apply]
  symm
  apply Fintype.sum_of_injective (Fin.castLE h) (Fin.castLE_injective h)
  · intro j hj
    apply ContinuousMultilinearMap.map_coord_zero _ 0
    simpa using hout j hj
  · intro i
    congr 1
    funext k
    fin_cases k <;> simpa using (hin i).symm


lemma level_midpoint {n : ℕ} {u : ℝ^n → ℝ}
    (h : DeGiorgi.HasHyperplaneLevelSets u) {x z : ℝ^n} (hxz : u x = u z) :
    u (midpoint ℝ x z) = u x := by
  obtain ⟨S, hS, _⟩ := h (u x) ⟨x, rfl⟩
  have hx : x ∈ (S : Set (ℝ^n)) := hS ▸ (show x ∈ u ⁻¹' {u x} from rfl)
  have hz : z ∈ (S : Set (ℝ^n)) := hS ▸ (show z ∈ u ⁻¹' {u x} from hxz.symm)
  have hm := S.convex.midpoint_mem hx hz
  rwa [← hS] at hm

private theorem lift_midpoint {u : ℝ^9 → ℝ} (hu : DeGiorgi.IsBoundedSolution u)
    (hpos : DeGiorgi.HasPositiveDeriv u) {a b : ℝ^9} (ha : u a = u b)
    (hm : u (midpoint ℝ a b) ≠ u a) : type_of% @DeGiorgi.DeGiorgi_ge_nine := by
  intro n inst hn hflat
  let p : ℝ^n →L[ℝ] ℝ^9 :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 9 => ℝ)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun i : Fin 9 => PiLp.proj 2 (fun _ : Fin n => ℝ) (i.castLE hn))
  have hp (x : ℝ^n) (i : Fin 9) : p x i = x (i.castLE hn) := rfl
  let v : ℝ^n → ℝ := u ∘ p
  have hv : DeGiorgi.IsBoundedSolution v := by
    refine ⟨hu.regular.comp p.contDiff, ?_, ?_⟩
    · obtain ⟨C, hC⟩ := hu.bounded
      exact ⟨C, fun x => hC (p x)⟩
    · intro x
      have hL : (Δ v) x = (Δ u) (p x) := coordinate_laplacian hn u hu.regular x
      exact (congrArg (fun r : ℝ => r + u (p x) - u (p x) ^ 3) hL).trans (hu.solution _)
  have hp0 : p (EuclideanSpace.single 0 1) = EuclideanSpace.single 0 1 := by
    ext i
    change EuclideanSpace.single (0 : Fin n) (1 : ℝ) (i.castLE hn) =
      EuclideanSpace.single (0 : Fin 9) (1 : ℝ) i
    simp only [EuclideanSpace.single, PiLp.single_apply, Fin.ext_iff, Fin.val_castLE, Fin.val_zero]
  have hvpos : DeGiorgi.HasPositiveDeriv v := by
    intro x
    have hd := hu.regular.differentiable (by norm_num) (p x)
    have hc := hd.hasFDerivAt.comp x p.hasFDerivAt
    rw [hc.differentiableAt.lineDeriv_eq_fderiv, hc.fderiv, ContinuousLinearMap.comp_apply, hp0]
    simpa only [hd.lineDeriv_eq_fderiv] using hpos (p x)
  let lift (w : ℝ^9) : ℝ^n := WithLp.toLp 2 fun j : Fin n => if h : j.val < 9 then w ⟨j.val, h⟩ else 0
  have hpLift (w : ℝ^9) : p (lift w) = w := by
    ext i
    simp [hp, lift, i.isLt]
  have hval (w : ℝ^9) : v (lift w) = u w := by simp [v, hpLift]
  have hmid := level_midpoint (hflat v ⟨hv, hvpos⟩)
    (x := lift a) (z := lift b) (by simpa only [hval] using ha)
  apply hm
  simpa [v, Function.comp_apply, midpoint_eq_smul_add, hpLift] using hmid




abbrev Space := EuclideanSpace ℝ (Fin 9)
def axis : Space := EuclideanSpace.single 0 1

private theorem ode_gap (g : ℝ → ℝ) (hg : ContDiff ℝ 2 g)
    (hp : StrictMono g) (h0 : g 0 = 0)
    (he : ∀ t, deriv (deriv g) t = g t ^ 3 - g t) : g 6 ≠ 1/4 := by
  intro h6
  have d : Differentiable ℝ g := hg.differentiable (by norm_num)
  have dd : Differentiable ℝ (deriv g) :=
    hg.differentiable_deriv_two
  have hneg (t : ℝ) (ht : t ∈ Ioo 0 6) : deriv (deriv g) t ≤ -(g t)/2 := by
    rw [he]
    have hl : 0 < g t := h0 ▸ hp ht.1
    have hr : g t < 1/4 := h6 ▸ hp ht.2
    have hs : g t ^ 2 ≤ 1/2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hs hl.le]
  obtain ⟨a,ha,da⟩ := exists_deriv_eq_slope g (show (0:ℝ) < 3 by norm_num)
    d.continuous.continuousOn d.differentiableOn
  obtain ⟨b,hb,db⟩ := exists_deriv_eq_slope (deriv g) (show (3:ℝ) < 6 by norm_num)
    dd.continuous.continuousOn dd.differentiableOn
  obtain ⟨c,hc,dc⟩ := exists_deriv_eq_slope (deriv g) ha.2
    dd.continuous.continuousOn dd.differentiableOn
  have hca : deriv g 3 ≤ deriv g a := by
    have hc0 := ha.1.trans hc.1
    have hle := hneg c ⟨hc0,hc.2.trans (by norm_num)⟩
    have aux : (deriv g 3 - deriv g a) / (3 - a) ≤ 0 := by linarith [hp hc0]
    linarith [(div_le_iff₀ (sub_pos.mpr ha.2)).mp aux]
  have hnonneg : 0 ≤ deriv g 6 := hp.monotone.deriv_nonneg
  linarith [hneg b ⟨lt_trans (by norm_num) hb.1,hb.2⟩, hp hb.1, hp (show (0:ℝ) < 3 by norm_num)]

private theorem axial_lap (u : Space → ℝ) (hu : ContDiff ℝ 2 u)
    (h : ∀ x, u x = u (x 0 • axis)) (t : ℝ) :
    (Δ u) (t • axis) = deriv (deriv (fun s : ℝ => u (s • axis))) t := by
  rw [trace_lines hu, Finset.sum_eq_single (0 : Fin 9)]
  · have he : (fun z : ℝ => u (t • axis + z • EuclideanSpace.basisFun (Fin 9) ℝ 0)) =
        (fun z : ℝ => u ((t + z) • axis)) := by
      funext z
      rw [add_smul, EuclideanSpace.basisFun_apply]
      rfl
    rw [he]
    let g (s : ℝ) := u (s • axis)
    change deriv (deriv (fun z => g (t + z))) 0 = deriv (deriv g) t
    rw [show deriv (fun z => g (t + z)) = (fun z => deriv g (t + z)) from
      funext (deriv_comp_const_add g t), deriv_comp_const_add, add_zero]
  · intro i _ hi
    have he : (fun z : ℝ => u (t • axis + z • EuclideanSpace.basisFun (Fin 9) ℝ i)) =
        (fun _ : ℝ => u (t • axis)) := by
      funext z
      exact (h _).trans (by simp [axis, EuclideanSpace.basisFun_apply, Ne.symm hi])
    rw [he]
    simp
  · simp

theorem two_samples {u : Space → ℝ} (hu : DeGiorgi.IsBoundedSolution u)
    (hmono : ∀ x : Space, ∀ h : ℝ, 0 ≤ h → u x ≤ u (x + h • axis))
    (hsym : ∀ x : Space, u ((2 : ℝ) • (x 0 • axis) - x) = u x)
    (hzero : u 0 = 0) {p : Space} (hp : p 0 = 6)
    (hs : min (u ((6:ℝ) • axis)) (u p) = 1/4) :
    type_of% @DeGiorgi.DeGiorgi_ge_nine := by
  have h6 : u ((0:ℝ) • axis) < u ((6:ℝ) • axis) := by
    rw [zero_smul, hzero]
    linarith [min_le_left (u ((6:ℝ) • axis)) (u p)]
  have hpos := strict_vertical_deriv_of_monotone hu hmono (by norm_num : (0:ℝ) < 6) h6
  intro n inst hn
  by_cases h : ∀ x, u x = u (x 0 • axis)
  · let g := fun t : ℝ => u (t • axis)
    have hg : ContDiff ℝ 2 g := hu.regular.comp (by fun_prop : ContDiff ℝ 2 (fun t : ℝ => t • axis))
    have hsm : StrictMono g := by
      refine strictMono_of_deriv_pos fun t => ?_
      specialize hpos (t • axis)
      change 0 < deriv (fun s : ℝ => u (t • axis + s • axis)) 0 at hpos
      simp_rw [← add_smul] at hpos
      change 0 < deriv (fun s => g (t+s)) 0 at hpos
      simpa only [deriv_comp_const_add, add_zero] using hpos
    have he (t) : deriv (deriv g) t = g t ^ 3 - g t := by
      have eq := hu.solution (t • axis)
      rw [axial_lap u hu.regular h] at eq
      unfold g
      linarith
    rw [h p, hp, min_self] at hs
    exact (ode_gap g hg hsm (by simp [g,hzero]) he hs).elim
  · push Not at h
    obtain ⟨x,hx⟩ := h
    refine lift_midpoint hu hpos (hsym x) ?_ hn
    rw [midpoint_eq_smul_add, sub_add_cancel, smul_smul]
    norm_num
    rw [hsym]
    exact Ne.symm hx

-- 紧性证明改编自 open-math-agents 的 DeGiorgi.DeGiorgi_ge_nine.R2.H2。
-- 其中的二阶导数判别与双变量估计来自 DeGiorgi_two.R1.H1 和 DeGiorgi_three.R1.H1。
namespace Compactness

open EuclideanGeometry InnerProductSpace Metric Filter Set
open scoped Laplacian Topology

abbrev E := ℝ^9

noncomputable def second (u : E → ℝ) (x d : E) : ℝ := (fderiv ℝ (fderiv ℝ u) x d) d

lemma line_deriv {u : E → ℝ} (hu : Differentiable ℝ u) (x d : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ => u (x + s • d)) (fderiv ℝ u (x + t • d) d) t :=
  (hu _).hasFDerivAt.comp_hasDerivAt t
    (by simpa using (((hasDerivAt_id t).smul_const d).const_add x))

lemma line_second {u : E → ℝ} (hu : ContDiff ℝ 2 u) (x d : E) :
    HasDerivAt (fun t : ℝ => fderiv ℝ u (x + t • d) d) (second u x d) 0 := by
  have hF : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  have hl : HasDerivAt (fun t : ℝ => x + t • d) d 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).smul_const d).const_add x)
  have h := (hF.differentiable one_ne_zero (x + (0 : ℝ) • d)).hasFDerivAt.comp_hasDerivAt 0 hl
  have he := h.clm_apply (hasDerivAt_const (0 : ℝ) d)
  simpa [second] using he

lemma sum_second (u : E → ℝ) (b : OrthonormalBasis (Fin 9) ℝ E) (x : E) :
    (Δ u) x = ∑ i, second u x (b i) := by
  simp [laplacian_eq_iteratedFDeriv_orthonormalBasis u b, iteratedFDeriv_two_apply, second]

lemma quadratic_deriv (a b c t : ℝ) :
    HasDerivAt (fun s : ℝ => a + b * s + c * s ^ 2) (b + 2 * c * t) t := by
  have h := (((hasDerivAt_id t).const_mul b).const_add a).add
    ((hasDerivAt_pow 2 t).const_mul c)
  change HasDerivAt (fun s : ℝ => a + b * s + c * s ^ 2) _ t at h
  simpa [mul_comm c, mul_assoc, mul_left_comm] using h

lemma affine_deriv (a b t : ℝ) : HasDerivAt (fun s : ℝ => a + b * s) b t := by
  simpa using (((hasDerivAt_id t).const_mul b).const_add a)

lemma local_max_second_nonpos {f g : ℝ → ℝ} {s : ℝ}
    (hf : ∀ t, HasDerivAt f (g t) t) (hg : HasDerivAt g s 0)
    (hm : IsLocalMax f 0) : s ≤ 0 := by
  by_contra! hs
  have hfg : deriv f = g := funext fun t => (hf t).deriv
  have hmin : IsLocalMin f 0 := by
    apply isLocalMin_of_deriv_deriv_pos _ hm.deriv_eq_zero (hf 0).continuousAt
    rw [hfg, hg.deriv]; exact hs
  have eq : f =ᶠ[𝓝 0] fun _ => f 0 := (hm.and hmin).mono fun t ht => le_antisymm ht.1 ht.2
  have hz : deriv (deriv f) 0 = 0 := by simpa using eq.deriv.deriv_eq
  rw [hfg, hg.deriv] at hz
  linarith

lemma basis_first (d : E) (hd : ‖d‖ = 1) : ∃ b : OrthonormalBasis (Fin 9) ℝ E, b 0 = d := by
  let v : Fin 9 → E := fun _ => d
  let s : Set (Fin 9) := {0}
  have hs : Orthonormal ℝ (s.domRestrict v) := by
    let : Subsingleton s := ⟨fun i j => Subtype.ext
      (Set.subsingleton_singleton (a := (0 : Fin 9)) i.property j.property)⟩
    rw [orthonormal_subsingleton_iff]
    exact fun _ => hd
  obtain ⟨b, hb⟩ := hs.exists_orthonormalBasis_extension_of_card_eq (by simp [E])
  exact ⟨b, hb 0 (by simp [s])⟩

noncomputable def Phi (u : E → ℝ) (L K : ℝ) (x0 x y : E) : ℝ :=
  u x - u y - L * (2 * ‖x - y‖ - ‖x - y‖ ^ 2) - K * ‖x - x0‖ ^ 2

lemma dir {u : E → ℝ} (hu : ContDiff ℝ 2 u) {x y x0 a b d : E} {r c L K : ℝ}
    (hd : ‖d‖ = 1) (ha : ‖a‖ = 1) (hr : 0 < r) (hxy : x - y = r • d) (hab : a - b = c • d)
    (hmax : IsLocalMax (fun t : ℝ => Phi u L K x0 (x + t • a) (y + t • b)) 0) :
    second u x a - second u y b + 2 * L * c ^ 2 - 2 * K ≤ 0 := by
  have hdu := hu.differentiable (by norm_num)
  let A := L * (2 * r - r ^ 2) + K * ‖x - x0‖ ^ 2
  let B := L * (2 * c - 2 * r * c) + 2 * K * inner ℝ (x - x0) a
  let D := -L * c ^ 2 + K
  let p := fun t : ℝ => u (x + t • a) - u (y + t • b) - (A + B * t + D * t ^ 2)
  have heq : (fun t : ℝ => Phi u L K x0 (x + t • a) (y + t • b)) =ᶠ[𝓝 0] p := by
    have hc : ContinuousAt (fun t : ℝ => r + t * c) 0 := by fun_prop
    have hp : ∀ᶠ t : ℝ in 𝓝 0, 0 < r + t * c :=
      hc.eventually (lt_mem_nhds (by simpa using hr))
    filter_upwards [hp] with t ht
    have h1 : ‖x + t • a - (y + t • b)‖ = r + t * c := by
      have : x + t • a - (y + t • b) = (r + t * c) • d := by
        rw [add_smul, mul_smul, ← hab, ← hxy, smul_sub]; abel
      rw [this, norm_smul, hd, mul_one, Real.norm_eq_abs, abs_of_pos ht]
    have h2 : ‖x + t • a - x0‖ ^ 2 = ‖x - x0‖ ^ 2 + 2 * (t * inner ℝ (x - x0) a) + t ^ 2 := by
      rw [show x + t • a - x0 = (x - x0) + t • a by abel, norm_add_sq_real, norm_smul, ha,
        real_inner_smul_right, mul_one, Real.norm_eq_abs, sq_abs]
    simp only [Phi, p, A, B, D, h1, h2]
    ring
  have hm := heq.isLocalMax_iff.mp hmax
  have h := local_max_second_nonpos
    (fun t => ((line_deriv hdu x a t).sub (line_deriv hdu y b t)).sub (quadratic_deriv A B D t))
    (((line_second hu x a).sub (line_second hu y b)).sub (affine_deriv B (2 * D) 0)) hm
  simp only [D] at h
  linarith

def dom (x0 : E) : Set (E × E) := {p | ‖p.1 - x0‖ ≤ 1 / 2 ∧ ‖p.1 - p.2‖ ≤ 1 / 2}

lemma dom_snd {x0 x y : E} (h1 : ‖x - x0‖ ≤ 1 / 2) (h2 : ‖x - y‖ ≤ 1 / 2) : ‖y - x0‖ ≤ 1 := by
  have := norm_sub_le (x - x0) (x - y)
  rw [show x - x0 - (x - y) = y - x0 by abel] at this
  linarith

lemma dom_compact (x0 : E) : IsCompact (dom x0) := by
  have c1 : IsClosed {p : E × E | ‖p.1 - x0‖ ≤ 1 / 2} :=
    isClosed_le (by fun_prop) continuous_const
  have c2 : IsClosed {p : E × E | ‖p.1 - p.2‖ ≤ 1 / 2} :=
    isClosed_le (by fun_prop) continuous_const
  refine ((isCompact_closedBall x0 1).prod (isCompact_closedBall x0 1)).of_isClosed_subset
    (c1.inter c2) ?_
  rintro ⟨z, w⟩ ⟨h1, h2⟩
  refine ⟨?_, ?_⟩
  · rw [mem_closedBall, dist_eq_norm]
    have : ‖z - x0‖ ≤ 1 / 2 := h1
    show ‖z - x0‖ ≤ 1
    linarith
  · rw [mem_closedBall, dist_eq_norm]; exact dom_snd h1 h2

lemma dom_max {u : E → ℝ} (hu : Continuous u) (x0 : E) (L K : ℝ) : ∃ z w : E,
    ‖z - x0‖ ≤ 1 / 2 ∧ ‖z - w‖ ≤ 1 / 2 ∧ ∀ z' w' : E, ‖z' - x0‖ ≤ 1 / 2 → ‖z' - w'‖ ≤ 1 / 2 →
        Phi u L K x0 z' w' ≤ Phi u L K x0 z w := by
  have hcont : Continuous (fun p : E × E => Phi u L K x0 p.1 p.2) := by
    unfold Phi; fun_prop
  have hne : (dom x0).Nonempty := ⟨(x0, x0), by simp [dom]⟩
  obtain ⟨⟨z, w⟩, hzw, hmax⟩ := (dom_compact x0).exists_isMaxOn hne hcont.continuousOn
  exact ⟨z, w, hzw.1, hzw.2, fun z' w' a b => isMaxOn_iff.mp hmax (z', w') ⟨a, b⟩⟩

lemma Phi_max {u : E → ℝ} (hu : ContDiff ℝ 2 u) {x0 : E} {M A : ℝ} (hM : 0 < M) (hA : 0 ≤ A)
    (h1 : ∀ y, ‖y - x0‖ ≤ 1 → |u y| ≤ M) 
    {x y : E} (hx : ‖x - x0‖ ≤ 1 / 2) (hy : ‖x - y‖ ≤ 1 / 2)
    (hpos : 0 < Phi u (A + 30 * M) (8 * M) x0 x y) : ∃ z w : E, ‖z - x0‖ < 1 / 2 ∧ ‖z - w‖ < 1 / 2 ∧
      z ≠ w ∧ ‖w - x0‖ ≤ 1 ∧ ∀ z' w' : E, ‖z' - x0‖ ≤ 1 / 2 → ‖z' - w'‖ ≤ 1 / 2 →
        Phi u (A + 30 * M) (8 * M) x0 z' w' ≤ Phi u (A + 30 * M) (8 * M) x0 z w := by
  set L := A + 30 * M with hL
  obtain ⟨z, w, hz1, hz2, hmax⟩ := dom_max hu.continuous x0 L (8 * M)
  have hp : 0 < Phi u L (8 * M) x0 z w := hpos.trans_le (hmax x y hx hy)
  have hw : ‖w - x0‖ ≤ 1 := dom_snd hz1 hz2
  have uz := abs_le.mp (h1 z (by linarith))
  have uw := abs_le.mp (h1 w hw)
  have hLpos : 0 < L := by rw [hL]; linarith
  have n1 := norm_nonneg (z - w)
  have n2 := norm_nonneg (z - x0)
  have hmod : 0 ≤ L * (2 * ‖z - w‖ - ‖z - w‖ ^ 2) := mul_nonneg hLpos.le (by nlinarith)
  have hpen : 0 ≤ 8 * M * ‖z - x0‖ ^ 2 := by positivity
  have hz1' : ‖z - x0‖ < 1 / 2 := by
    refine lt_of_le_of_ne hz1 fun he => ?_
    rw [Phi, he] at hp
    linarith
  have hz2' : ‖z - w‖ < 1 / 2 := by
    refine lt_of_le_of_ne hz2 fun he => ?_
    rw [Phi, he] at hp
    linarith
  have hne : z ≠ w := by
    rintro rfl
    simp only [Phi, sub_self, norm_zero] at hp
    linarith
  exact ⟨z, w, hz1', hz2', hne, hw, hmax⟩

lemma Phi_nonpos {u : E → ℝ} (hu : ContDiff ℝ 2 u) {x0 : E} {M A : ℝ} (hM : 0 < M) (hA : 0 ≤ A)
    (h1 : ∀ y, ‖y - x0‖ ≤ 1 → |u y| ≤ M) (h2 : ∀ y, ‖y - x0‖ ≤ 1 → |(Δ u) y| ≤ A)
    {x y : E} (hx : ‖x - x0‖ ≤ 1 / 2) (hy : ‖x - y‖ ≤ 1 / 2) :
    Phi u (A + 30 * M) (8 * M) x0 x y ≤ 0 := by
  by_contra! hpos
  obtain ⟨z, w, hz1', hz2', hne, hw, hmax⟩ := Phi_max hu hM hA h1 hx hy hpos
  set L := A + 30 * M with hL
  set r := ‖z - w‖ with hrdef
  have hr : 0 < r := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  let d : E := r⁻¹ • (z - w)
  have hd : ‖d‖ = 1 := by
    simp only [d, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hr, ← hrdef]
    exact inv_mul_cancel₀ hr.ne'
  have hzwd : z - w = r • d := by simp [d, smul_smul, hr.ne']
  have locmax (a b : E) :
      IsLocalMax (fun t : ℝ => Phi u L (8 * M) x0 (z + t • a) (w + t • b)) 0 := by
    have e1 : ∀ᶠ t : ℝ in 𝓝 0, ‖z + t • a - x0‖ < 1 / 2 := by
      have hc : ContinuousAt (fun t : ℝ => ‖z + t • a - x0‖) 0 := by fun_prop
      exact hc.eventually (gt_mem_nhds (by simpa using hz1'))
    have e2 : ∀ᶠ t : ℝ in 𝓝 0, ‖z + t • a - (w + t • b)‖ < 1 / 2 := by
      have hc : ContinuousAt (fun t : ℝ => ‖z + t • a - (w + t • b)‖) 0 := by fun_prop
      exact hc.eventually (gt_mem_nhds (by simpa using hz2'))
    filter_upwards [e1, e2] with t t1 t2
    have := hmax (z + t • a) (w + t • b) t1.le t2.le
    simpa only [zero_smul, add_zero] using this
  obtain ⟨b, hb⟩ := basis_first d hd
  have terms (i : Fin 9) : second u z (b i) - second u w (b i)
      + (if i = 0 then 8 * L else 0) - 16 * M ≤ 0 := by
    by_cases hi : i = 0
    · subst hi
      have h := dir hu (a := d) (b := -d) (c := 2) hd hd hr hzwd (by rw [two_smul]; abel)
        (locmax _ _)
      have hneg : second u w (-d) = second u w d := by simp [second]
      rw [hneg] at h
      simp only [hb, if_true]
      linarith
    · have h := dir hu (a := b i) (b := b i) (c := 0) hd (b.orthonormal.norm_eq_one i) hr hzwd
        (by simp) (locmax _ _)
      simp only [hi, if_false]
      linarith
  have hsum := Finset.sum_nonpos (s := Finset.univ) fun i _ => terms i
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← sum_second u b,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hsum
  have lz := abs_le.mp (h2 z (by linarith))
  have lw := abs_le.mp (h2 w hw)
  push_cast at hsum
  linarith

/-- 对数据呈线性依赖的内部梯度估计。 -/
lemma grad_bound {u : E → ℝ} (hu : ContDiff ℝ 2 u) {x0 : E} {M A : ℝ} (hM : 0 < M) (hA : 0 ≤ A)
    (h1 : ∀ y, ‖y - x0‖ ≤ 1 → |u y| ≤ M) (h2 : ∀ y, ‖y - x0‖ ≤ 1 → |(Δ u) y| ≤ A) :
    ‖fderiv ℝ u x0‖ ≤ 2 * (A + 30 * M) := by
  have hL : 0 ≤ A + 30 * M := by linarith
  have low (e : E) : -(2 * (A + 30 * M) * ‖e‖) ≤ fderiv ℝ u x0 e := by
    have hlim := (line_deriv (hu.differentiable (by norm_num)) x0 e 0).tendsto_slope_zero_right
    simp only [zero_add, zero_smul, add_zero, smul_eq_mul] at hlim
    refine ge_of_tendsto hlim ?_
    have hc : ∀ᶠ t : ℝ in 𝓝[>] 0, ‖t • e‖ < 1 / 2 := by
      have hc : ContinuousAt (fun t : ℝ => ‖t • e‖) 0 := by fun_prop
      exact nhdsWithin_le_nhds (hc.eventually (gt_mem_nhds (by simp)))
    filter_upwards [hc, self_mem_nhdsWithin] with t ht htp
    have htp : 0 < t := htp
    have h := Phi_nonpos hu hM hA h1 h2 (x := x0) (y := x0 + t • e) (by simp) (by simpa using ht.le)
    simp only [Phi, sub_self, norm_zero, sub_add_cancel_left, norm_neg] at h
    have hn : ‖t • e‖ = t * ‖e‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos htp]
    rw [hn] at h
    have h3 : 0 ≤ (A + 30 * M) * (t * ‖e‖) ^ 2 := by positivity
    rw [inv_mul_eq_div, le_div_iff₀ htp]
    nlinarith
  refine ContinuousLinearMap.opNorm_le_bound _ (by linarith) fun e => ?_
  have a1 := low e
  have a2 := low (-e)
  rw [map_neg, norm_neg] at a2
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith

/-- 在每个球上一致收敛。 -/
def LU (f : ℕ → E → ℝ) (F : E → ℝ) : Prop :=
  ∀ R ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ x, ‖x‖ ≤ R → |f n x - F x| ≤ ε

lemma LU.tendsto {f : ℕ → E → ℝ} {F : E → ℝ} (h : LU f F) (x : E) :
    Tendsto (fun n => f n x) atTop (𝓝 (F x)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := h ‖x‖ (ε / 2) (by linarith)
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq]
  linarith [hN n hn x le_rfl]

lemma cau_lim {V : Type*} [NormedAddCommGroup V] [CompleteSpace V] (f : ℕ → E → V)
    (h : ∀ R ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ∀ x, ‖x‖ ≤ R → ‖f m x - f n x‖ ≤ ε) :
    ∃ F : E → V, ∀ R ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ x, ‖x‖ ≤ R → ‖f n x - F x‖ ≤ ε := by
  have hc (x : E) : CauchySeq (fun n => f n x) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := h ‖x‖ (ε / 2) (by linarith)
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [dist_eq_norm]
    linarith [hN m hm n hn x le_rfl]
  choose F hF using fun x => cauchySeq_tendsto_of_complete (hc x)
  refine ⟨F, fun R ε hε => ?_⟩
  obtain ⟨N, hN⟩ := h R ε hε
  refine ⟨N, fun n hn x hx => ?_⟩
  refine le_of_tendsto ((tendsto_const_nhds.sub (hF x)).norm) ?_
  filter_upwards [eventually_ge_atTop N] with m hm
  exact hN n hn m hm x hx

/-- 函数和拉普拉斯量的收敛推出梯度收敛。 -/
lemma core {f : ℕ → E → ℝ} {F H : E → ℝ} (hf : ∀ n, ContDiff ℝ 2 (f n)) (h1 : LU f F)
    (h2 : LU (fun n => Δ (f n)) H) :
    ContDiff ℝ 1 F ∧ ∀ x, Tendsto (fun n => fderiv ℝ (f n) x) atTop (𝓝 (fderiv ℝ F x)) := by
  have hdiff (n : ℕ) := (hf n).differentiable (by norm_num)
  obtain ⟨G, hG⟩ := cau_lim (fun n => fderiv ℝ (f n)) (by
    intro R ε hε
    obtain ⟨N1, hN1⟩ := h1 (R + 1) (ε / 124) (by linarith)
    obtain ⟨N2, hN2⟩ := h2 (R + 1) (ε / 124) (by linarith)
    refine ⟨max N1 N2, fun m hm n hn x hx => ?_⟩
    have hb (y : E) (hy : ‖y - x‖ ≤ 1) : ‖y‖ ≤ R + 1 := by
      have := norm_add_le (y - x) x
      rw [sub_add_cancel] at this
      linarith
    have hg := grad_bound ((hf m).sub (hf n)) (x0 := x) (M := ε / 62) (A := ε / 62)
      (by linarith) (by linarith)
      (by
        intro y hy
        have a1 := abs_le.mp (hN1 m (le_of_max_le_left hm) y (hb y hy))
        have a2 := abs_le.mp (hN1 n (le_of_max_le_left hn) y (hb y hy))
        change |f m y - f n y| ≤ _
        rw [abs_le]
        constructor <;> linarith)
      (by
        intro y hy
        have a1 := abs_le.mp (hN2 m (le_of_max_le_right hm) y (hb y hy))
        have a2 := abs_le.mp (hN2 n (le_of_max_le_right hn) y (hb y hy))
        rw [show (fun z => f m z - f n z) = f m - f n from rfl,
          (hf m).contDiffAt.laplacian_sub (hf n).contDiffAt, abs_le]
        constructor <;> linarith)
    rw [fderiv_fun_sub (hdiff m x) (hdiff n x)] at hg
    linarith)
  have hunif (R : ℝ) : TendstoUniformlyOn (fun n => fderiv ℝ (f n)) G atTop (ball 0 R) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hG R (ε / 2) (by linarith)
    filter_upwards [eventually_ge_atTop N] with n hn x hx
    rw [mem_ball_zero_iff] at hx
    rw [dist_comm, dist_eq_norm]
    linarith [hN n hn x hx.le]
  have hmem (x : E) : x ∈ ball (0 : E) (‖x‖ + 1) := by
    rw [mem_ball_zero_iff]; linarith
  have hderiv (x : E) : HasFDerivAt F (G x) x :=
    hasFDerivAt_of_tendstoUniformlyOn isOpen_ball (hunif (‖x‖ + 1))
      (fun n y _ => (hdiff n y).hasFDerivAt) (fun y _ => h1.tendsto y) (hmem x)
  have hfG : fderiv ℝ F = G := funext fun x => (hderiv x).fderiv
  refine ⟨contDiff_one_iff_fderiv.mpr ⟨fun x => (hderiv x).differentiableAt, ?_⟩, fun x => ?_⟩
  · rw [hfG, continuous_iff_continuousAt]
    intro x
    refine ((hunif (‖x‖ + 1)).continuousOn (Frequently.of_forall fun n => ?_)).continuousAt
      (isOpen_ball.mem_nhds (hmem x))
    exact ((hf n).continuous_fderiv (by norm_num)).continuousOn
  · rw [hfG]
    exact (hunif (‖x‖ + 1)).tendsto_at (hmem x)

lemma dq_unif {F : E → ℝ} (hF : ContDiff ℝ 1 F) (e : E) (R ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ h : ℝ, 0 < h → h < δ → ∀ x, ‖x‖ ≤ R →
      |h⁻¹ * (F (x + h • e) - F x) - fderiv ℝ F x e| ≤ ε := by
  have hcont : Continuous (fun x => fderiv ℝ F x e) :=
    (hF.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hu := (isCompact_closedBall (0 : E) (R + ‖e‖)).uniformContinuousOn_of_continuous
    hcont.continuousOn
  rw [Metric.uniformContinuousOn_iff] at hu
  obtain ⟨δ, hδ, hd⟩ := hu ε hε
  have he := norm_nonneg e
  refine ⟨min 1 (δ / (‖e‖ + 1)), lt_min one_pos (by positivity), fun h hh hhd x hx => ?_⟩
  have hh1 : h < 1 := hhd.trans_le (min_le_left _ _)
  have hh2 : h * (‖e‖ + 1) < δ := by
    have := hhd.trans_le (min_le_right _ _)
    rwa [lt_div_iff₀ (by positivity)] at this
  have hl := line_deriv (hF.differentiable one_ne_zero) x e
  obtain ⟨t, ht, hts⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ => F (x + t • e))
    (fun t => fderiv ℝ F (x + t • e) e) hh
    (fun t _ => (hl t).continuousAt.continuousWithinAt) (fun t _ => hl t)
  have hn : ‖t • e‖ = t * ‖e‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht.1]
  have hm1 : x + t • e ∈ closedBall (0 : E) (R + ‖e‖) := by
    rw [mem_closedBall_zero_iff]
    have := norm_add_le x (t • e)
    nlinarith [ht.2]
  have hm2 : x ∈ closedBall (0 : E) (R + ‖e‖) := by
    rw [mem_closedBall_zero_iff]; linarith
  have hfin := hd _ hm1 _ hm2 (by
    rw [dist_eq_norm, add_sub_cancel_left, hn]
    nlinarith [ht.1, ht.2])
  rw [Real.dist_eq, hts] at hfin
  simp only [zero_smul, add_zero, sub_zero] at hfin
  rw [inv_mul_eq_div]
  exact hfin.le

noncomputable def st (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1)

lemma st_pos (j : ℕ) : 0 < st j := by unfold st; positivity

lemma st_le (j : ℕ) : st j ≤ 1 := by
  unfold st
  rw [div_le_one (by positivity)]
  linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]

lemma st_small (ε : ℝ) (hε : 0 < ε) : ∃ N : ℕ, ∀ j ≥ N, st j < ε := by
  have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (gt_mem_nhds hε)
  exact eventually_atTop.mp h

noncomputable def dq (e : E) (j : ℕ) (f : E → ℝ) (x : E) : ℝ := (st j)⁻¹ * (f (x + st j • e) - f x)

lemma dq_LU {f : ℕ → E → ℝ} {F : E → ℝ} (h : LU f F) (hF : ContDiff ℝ 1 F) (e : E) :
    ∃ K : ℕ → ℕ, ∀ k : ℕ → ℕ, (∀ j, K j ≤ k j) →
      LU (fun j => dq e j (f (k j))) (fun x => fderiv ℝ F x e) := by
  choose K hK using fun j : ℕ => h ((j : ℝ) + ‖e‖) (st j ^ 2 / 2) (by have := st_pos j; positivity)
  refine ⟨K, fun k hk R ε hε => ?_⟩
  obtain ⟨δ, hδ, hd⟩ := dq_unif hF e R (ε / 2) (by linarith)
  obtain ⟨N1, hN1⟩ := st_small δ hδ
  obtain ⟨N2, hN2⟩ := st_small (ε / 2) (by linarith)
  obtain ⟨N3, hN3⟩ := exists_nat_ge R
  refine ⟨max N1 (max N2 N3), fun j hj x hx => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hj
  have s0 := st_pos j
  have s1 := st_le j
  have hjR : R ≤ j := hN3.trans (by exact_mod_cast hj.2.2)
  have he := norm_nonneg e
  have a1 := hd (st j) s0 (hN1 j hj.1) x hx
  have a2 := abs_le.mp (hK j (k j) (hk j) x (by linarith))
  have a3 := abs_le.mp (hK j (k j) (hk j) (x + st j • e) (by
    have h1 := norm_add_le x (st j • e)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos s0] at h1
    nlinarith))
  have a4 := hN2 j hj.2.1
  set T := F (x + st j • e) - F x
  set P := f (k j) (x + st j • e) - f (k j) x
  have hPT : |(st j)⁻¹ * P - (st j)⁻¹ * T| ≤ st j := by
    rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr s0), inv_mul_le_iff₀ s0, abs_le]
    constructor
    · simp only [P, T]; nlinarith
    · simp only [P, T]; nlinarith
  have b1 := abs_le.mp a1
  have b2 := abs_le.mp hPT
  change |(st j)⁻¹ * P - _| ≤ ε
  rw [abs_le]
  constructor <;> linarith

lemma dq_contDiff {f : E → ℝ} (hf : ContDiff ℝ 2 f) (e : E) (j : ℕ) : ContDiff ℝ 2 (dq e j f) :=
  contDiff_const.mul ((hf.comp (contDiff_id.add contDiff_const)).sub hf)

lemma dq_lap {f : E → ℝ} (hf : ContDiff ℝ 2 f) (e : E) (j : ℕ) : Δ (dq e j f) = dq e j (Δ f) := by
  funext x
  let U := fun x => f (x + st j • e)
  have hU : ContDiff ℝ 2 U := hf.comp (contDiff_id.add contDiff_const)
  have shift : (Δ U) x = (Δ f) (x + st j • e) := by
    simp only [U, laplacian_eq_iteratedFDeriv_stdOrthonormalBasis, iteratedFDeriv_comp_add_right]
  change (Δ ((st j)⁻¹ • (U - f))) x = _
  have hsub : ContDiffAt ℝ 2 (U - f) x := (hU.sub hf).contDiffAt
  rw [laplacian_smul _ hsub, hU.contDiffAt.laplacian_sub hf.contDiffAt, shift]
  rfl

lemma limit_contDiff {g : ℕ → E → ℝ} {u G : E → ℝ} (hg : ∀ n, ContDiff ℝ 2 (g n)) (h1 : LU g u)
    (h2 : LU (fun n => Δ (g n)) G) (hG : ContDiff ℝ 1 G) : ContDiff ℝ 2 u := by
  have hu := (core hg h1 h2).1
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_fderiv_apply]
  refine ⟨hu.differentiable one_ne_zero, fun h => by simp at h, fun e => ?_⟩
  obtain ⟨K1, hK1⟩ := dq_LU h1 hu e
  obtain ⟨K2, hK2⟩ := dq_LU h2 hG e
  let k := fun j => max (K1 j) (K2 j)
  have c1 := hK1 k fun j => le_max_left _ _
  have c2 := hK2 k fun j => le_max_right _ _
  refine (core (f := fun j => dq e j (g (k j))) (H := fun x => fderiv ℝ G x e)
    (fun j => dq_contDiff (hg _) e j) c1 ?_).1
  simpa only [dq_lap (hg _)] using c2

lemma lap_continuous {u : E → ℝ} (hu : ContDiff ℝ 2 u) : Continuous (Δ u) := by
  have h : Continuous (fderiv ℝ (fderiv ℝ u)) :=
    (hu.fderiv_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero
  have he : Δ u = fun x => ∑ i, second u x (EuclideanSpace.basisFun (Fin 9) ℝ i) :=
    funext fun x => sum_second u _ x
  rw [he]
  unfold second
  fun_prop

lemma bdry {w : E → ℝ} (hw : ContDiff ℝ 2 w) {x0 : E} {r c : ℝ} (hr : 0 < r) (hc : 0 < c)
    (h : ∀ y, ‖y - x0‖ ≤ r → c ≤ (Δ w) y) :
    ∃ y, ‖y - x0‖ ≤ r ∧ w x0 + c / 36 * r ^ 2 ≤ w y := by
  have hcw := hw.continuous
  obtain ⟨y, hy, hmax⟩ := (isCompact_closedBall x0 r).exists_isMaxOn
    (nonempty_closedBall.mpr hr.le)
    (show Continuous (fun x => w x - c / 36 * ‖x - x0‖ ^ 2) by fun_prop).continuousOn
  have hy : ‖y - x0‖ ≤ r := by rwa [mem_closedBall, dist_eq_norm] at hy
  have hm (z : E) (hz : ‖z - x0‖ ≤ r) :
      w z - c / 36 * ‖z - x0‖ ^ 2 ≤ w y - c / 36 * ‖y - x0‖ ^ 2 :=
    isMaxOn_iff.mp hmax z (by rwa [mem_closedBall, dist_eq_norm])
  refine ⟨y, hy, ?_⟩
  by_cases hyr : ‖y - x0‖ = r
  · have := hm x0 (by simpa using hr.le)
    rw [hyr] at this
    simp only [sub_self, norm_zero] at this
    linarith
  · exfalso
    have hlt := lt_of_le_of_ne hy hyr
    let b := EuclideanSpace.basisFun (Fin 9) ℝ
    have terms (i : Fin 9) : second w y (b i) - c / 18 ≤ 0 := by
      have hbi : ‖b i‖ = 1 := b.orthonormal.norm_eq_one i
      have hloc : IsLocalMax (fun t : ℝ => w (y + t • b i) -
          (c / 36 * ‖y - x0‖ ^ 2 + (c / 18 * inner ℝ (y - x0) (b i)) * t + c / 36 * t ^ 2)) 0 := by
        have hcn : ContinuousAt (fun t : ℝ => ‖y + t • b i - x0‖) 0 := by fun_prop
        filter_upwards [hcn.eventually (gt_mem_nhds (by simpa using hlt))] with t ht
        have h2 : ‖y + t • b i - x0‖ ^ 2
            = ‖y - x0‖ ^ 2 + 2 * (t * inner ℝ (y - x0) (b i)) + t ^ 2 := by
          rw [show y + t • b i - x0 = (y - x0) + t • b i by abel, norm_add_sq_real, norm_smul, hbi,
            real_inner_smul_right, mul_one, Real.norm_eq_abs, sq_abs]
        have h3 := hm (y + t • b i) ht.le
        rw [h2] at h3
        simp only [zero_smul, add_zero]
        linarith
      have := local_max_second_nonpos
        (fun t => (line_deriv (hw.differentiable (by norm_num)) y (b i) t).sub
          (quadratic_deriv _ _ _ t))
        ((line_second hw y (b i)).sub (affine_deriv _ (2 * (c / 36)) 0)) hloc
      linarith
    have hsum := Finset.sum_nonpos (s := Finset.univ) fun i _ => terms i
    simp only [Finset.sum_sub_distrib, ← sum_second w b, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at hsum
    push_cast at hsum
    linarith [h y hy]

lemma lap_le {g : ℕ → E → ℝ} {u G : E → ℝ} (hg : ∀ n, ContDiff ℝ 2 (g n)) (hu : ContDiff ℝ 2 u)
    (h1 : LU g u) (h2 : LU (fun n => Δ (g n)) G) (hG : Continuous G) (x0 : E) :
    (Δ u) x0 ≤ G x0 := by
  by_contra! hlt
  obtain ⟨c, hc0, hc⟩ : ∃ c : ℝ, 0 < c ∧ 2 * c < (Δ u) x0 - G x0 :=
    ⟨((Δ u) x0 - G x0) / 3, by linarith, by linarith⟩
  have hcont : Continuous (fun x => (Δ u) x - G x) := (lap_continuous hu).sub hG
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (hcont.continuousAt.preimage_mem_nhds (lt_mem_nhds hc))
  have hin (y : E) (hy : ‖y - x0‖ ≤ r) : 2 * c < (Δ u) y - G y :=
    hball (by rwa [mem_closedBall, dist_eq_norm])
  have hb (y : E) (hy : ‖y - x0‖ ≤ r) : ‖y‖ ≤ ‖x0‖ + r := by
    have := norm_add_le (y - x0) x0
    rw [sub_add_cancel] at this
    linarith
  obtain ⟨N1, hN1⟩ := h1 (‖x0‖ + r) (c / 36 * r ^ 2 / 3) (by positivity)
  obtain ⟨N2, hN2⟩ := h2 (‖x0‖ + r) c hc0
  let n := max N1 N2
  have hw : ContDiff ℝ 2 (u - g n) := hu.sub (hg n)
  obtain ⟨y, hy, hyw⟩ := bdry hw (x0 := x0) hr hc0 (by
    intro y hy
    rw [hu.contDiffAt.laplacian_sub (hg n).contDiffAt]
    have := abs_le.mp (hN2 n (le_max_right _ _) y (hb y hy))
    linarith [hin y hy])
  have b1 := abs_le.mp (hN1 n (le_max_left _ _) y (hb y hy))
  have b2 := abs_le.mp (hN1 n (le_max_left _ _) x0 (by linarith))
  have b3 : 0 < c / 36 * r ^ 2 := by positivity
  simp only [Pi.sub_apply] at hyw
  linarith

lemma lap_neg {f : E → ℝ} (hf : ContDiff ℝ 2 f) (x : E) : (Δ (fun y => -f y)) x = -(Δ f) x := by
  have h : (fun y => -f y) = (-1 : ℝ) • f := by ext; simp
  rw [h, laplacian_smul _ hf.contDiffAt]
  simp

lemma lap_eq {g : ℕ → E → ℝ} {u G : E → ℝ} (hg : ∀ n, ContDiff ℝ 2 (g n)) (hu : ContDiff ℝ 2 u)
    (h1 : LU g u) (h2 : LU (fun n => Δ (g n)) G) (hG : Continuous G) (x0 : E) :
    (Δ u) x0 = G x0 := by
  refine le_antisymm (lap_le hg hu h1 h2 hG x0) ?_
  have h := lap_le (g := fun n x => -g n x) (u := fun x => -u x) (G := fun x => -G x)
    (fun n => (hg n).neg) hu.neg
    (fun R ε hε => (h1 R ε hε).imp fun N hN n hn x hx => by
      have := abs_le.mp (hN n hn x hx)
      rw [abs_le]; constructor <;> linarith)
    (fun R ε hε => (h2 R ε hε).imp fun N hN n hn x hx => by
      have := abs_le.mp (hN n hn x hx)
      show |(Δ fun x => -g n x) x - -G x| ≤ ε
      rw [lap_neg (hg n), abs_le]; constructor <;> linarith) hG.neg x0
  rw [lap_neg hu] at h
  linarith

/-- 抽取局部一致收敛子列。 -/
lemma extract {f : ℕ → E → ℝ} {C A : ℝ} (hf : ∀ k, ContDiff ℝ 2 (f k)) (hC : 0 ≤ C) (hA : 0 ≤ A)
    (hb : ∀ k x, |f k x| ≤ C) (hl : ∀ (k : ℕ) (x : E), ‖x‖ ≤ k → |(Δ (f k)) x| ≤ A) :
    ∃ (u : E → ℝ) (φ : ℕ → ℕ), StrictMono φ ∧ LU (fun k => f (φ k)) u := by
  let L := 2 * (A + 30 * (C + 1))
  have hL : 0 < L := by simp only [L]; linarith
  have lip (R : ℝ) (k : ℕ) (hk : R + 1 ≤ k) (x y : E) (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) :
      |f k x - f k y| ≤ L * ‖x - y‖ := by
    have hgr (z : E) (hz : z ∈ closedBall (0 : E) R) : ‖fderiv ℝ (f k) z‖ ≤ L := by
      rw [mem_closedBall_zero_iff] at hz
      refine grad_bound (hf k) (M := C + 1) (by linarith) hA
        (fun y _ => (hb k y).trans (by linarith)) fun y hy => hl k y ?_
      have := norm_add_le (y - z) z
      rw [sub_add_cancel] at this
      linarith
    have := (convex_closedBall (0 : E) R).norm_image_sub_le_of_norm_fderiv_le (f := f k)
      (fun z _ => (hf k).differentiable (by norm_num) z) hgr
      (mem_closedBall_zero_iff.mpr hy) (mem_closedBall_zero_iff.mpr hx)
    simpa using this
  let d := TopologicalSpace.denseSeq E
  have hd : DenseRange d := TopologicalSpace.denseRange_denseSeq E
  have hK : IsCompact (Set.pi univ fun _ : ℕ => Icc (-C) C) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨a, -, φ, hφ, ha⟩ := hK.tendsto_subseq (x := fun k i => f k (d i))
    fun k i _ => abs_le.mp (hb k (d i))
  rw [tendsto_pi_nhds] at ha
  obtain ⟨u, hu⟩ := cau_lim (fun k => f (φ k)) (by
    intro R ε hε
    let δ := min 1 (ε / (4 * L))
    have hδ : 0 < δ := lt_min one_pos (by positivity)
    have hδ1 : δ ≤ 1 := min_le_left _ _
    have hδ2 : L * δ ≤ ε / 4 := by
      have : δ ≤ ε / (4 * L) := min_le_right _ _
      rw [le_div_iff₀ (by positivity)] at this
      linarith
    obtain ⟨t, ht⟩ := (isCompact_closedBall (0 : E) R).elim_finite_subcover
      (fun i : ℕ => ball (d i) δ) (fun _ => isOpen_ball) (by
        intro x _
        obtain ⟨i, hi⟩ := hd.exists_dist_lt x hδ
        exact mem_iUnion.mpr ⟨i, mem_ball.mpr hi⟩)
    have hev : ∀ᶠ k in atTop, (∀ i ∈ t, |f (φ k) (d i) - a i| < ε / 4) ∧ R + 2 ≤ ((φ k : ℕ) : ℝ) := by
      refine Eventually.and ?_ ?_
      · rw [Filter.eventually_all_finset]
        intro i _
        have := (Metric.tendsto_nhds.mp (ha i)) (ε / 4) (by linarith)
        simpa only [Real.dist_eq, Function.comp_apply] using this
      · exact (tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop).eventually_ge_atTop (R + 2)
    obtain ⟨N, hN⟩ := eventually_atTop.mp hev
    refine ⟨N, fun m hm n hn x hx => ?_⟩
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (ht (mem_closedBall_zero_iff.mpr hx))
    rw [mem_ball, dist_eq_norm] at hxi
    have hdi : ‖d i‖ ≤ R + 1 := by
      have := norm_sub_le x (x - d i)
      rw [sub_sub_cancel] at this
      linarith
    have hLx : L * ‖x - d i‖ ≤ ε / 4 := (mul_le_mul_of_nonneg_left hxi.le hL.le).trans hδ2
    have l1 := abs_le.mp (lip (R + 1) (φ m) (by linarith [(hN m hm).2]) x (d i) (by linarith) hdi)
    have l2 := abs_le.mp (lip (R + 1) (φ n) (by linarith [(hN n hn).2]) x (d i) (by linarith) hdi)
    have l3 := abs_lt.mp ((hN m hm).1 i hi)
    have l4 := abs_lt.mp ((hN n hn).1 i hi)
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith)
  exact ⟨u, φ, hφ, hu⟩

/-- 借助截断将球上的函数延拓到全空间。 -/
lemma cutoff {v : E → ℝ} {C : ℝ} (hC : 0 ≤ C) (k : ℕ) (hv : ContDiffOn ℝ 2 v (ball 0 ((k : ℝ) + 1)))
    (hb : ∀ x, ‖x‖ < (k : ℝ) + 1 → |v x| ≤ C) :
    ∃ f : E → ℝ, ContDiff ℝ 2 f ∧ (∀ x, |f x| ≤ C) ∧ ∀ x, ‖x‖ < (k : ℝ) + 1 / 2 → f =ᶠ[𝓝 x] v := by
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  let χ : ContDiffBump (0 : E) := ⟨(k : ℝ) + 1 / 2, (k : ℝ) + 3 / 4, by linarith, by linarith⟩
  have hzero (x : E) (hx : (k : ℝ) + 3 / 4 ≤ ‖x‖) : χ x = 0 :=
    χ.zero_of_le_dist (by simpa [χ] using hx)
  refine ⟨fun x => χ x * v x, ?_, ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : ‖x‖ < (k : ℝ) + 1
    · exact χ.contDiff.contDiffAt.mul
        (hv.contDiffAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hx)))
    · have he : (fun x => χ x * v x) =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [continuous_norm.continuousAt.eventually
          (lt_mem_nhds (show (k : ℝ) + 3 / 4 < ‖x‖ by linarith))] with y hy
        rw [hzero y hy.le, zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq he
  · intro x
    by_cases hx : ‖x‖ < (k : ℝ) + 1
    · show |χ x * v x| ≤ C
      rw [abs_mul, abs_of_nonneg χ.nonneg]
      exact (mul_le_of_le_one_left (abs_nonneg _) χ.le_one).trans (hb x hx)
    · show |χ x * v x| ≤ C
      rw [hzero x (by linarith), zero_mul, abs_zero]; exact hC
  · intro x hx
    filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hx)] with y hy
    have : χ y = 1 := χ.one_of_mem_closedBall (by
      rw [mem_closedBall_zero_iff]; exact hy.le)
    rw [this, one_mul]

lemma cubic_bound {s t C : ℝ} (hs : |s| ≤ C) (ht : |t| ≤ C) :
    |(s ^ 3 - s) - (t ^ 3 - t)| ≤ (3 * C ^ 2 + 1) * |s - t| := by
  have h1 := abs_le.mp hs
  have h2 := abs_le.mp ht
  rw [show (s ^ 3 - s) - (t ^ 3 - t) = (s ^ 2 + s * t + t ^ 2 - 1) * (s - t) by ring, abs_mul]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  rw [abs_le]
  constructor
  · nlinarith [sq_nonneg (s + t), sq_nonneg s, sq_nonneg t, sq_nonneg C]
  · nlinarith [sq_nonneg (s - t)]

lemma lap_bound {s l e C : ℝ} (hs : |s| ≤ C) (hl : |l + s - s ^ 3| ≤ e) (he : e ≤ 1) :
    |l| ≤ 1 + C + C ^ 3 := by
  have h1 := abs_le.mp hl
  have h2 := abs_le.mp hs
  have hc : |s ^ 3| ≤ C ^ 3 := by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hs 3
  have h3 := abs_le.mp hc
  rw [abs_le]
  constructor <;> linarith

end Compactness

open Compactness in
open scoped Laplacian Topology in
open Filter in
theorem compact_profiles : ∀ (C : ℝ) (v : ℕ → ℝ^9 → ℝ),
    (∀ k, ContDiffOn ℝ 2 (v k) (Metric.ball 0 ((k:ℝ)+1))) →
    (∀ (k : ℕ) (x : ℝ^9), ‖x‖ < (k:ℝ)+1 → |v k x| ≤ C ∧ |(Δ (v k)) x + v k x - (v k x)^3| ≤ 1/((k:ℝ)+1)) →
    ∃ (u : ℝ^9 → ℝ) (φ : ℕ → ℕ), StrictMono φ ∧ DeGiorgi.IsBoundedSolution u ∧
      ∀ x, Tendsto (fun k => v (φ k) x) atTop (𝓝 (u x)) ∧
        Tendsto (fun k => fderiv ℝ (v (φ k)) x (EuclideanSpace.single 0 1)) atTop
          (𝓝 (fderiv ℝ u x (EuclideanSpace.single 0 1))) := by
  intro C v hv hb
  have hC : 0 ≤ C := (abs_nonneg _).trans (hb 0 0 (by simp)).1
  choose f hf hfb hfe using fun k => cutoff hC k (hv k) fun x hx => (hb k x hx).1
  have res (k : ℕ) (x : E) (hx : ‖x‖ ≤ k) :
      |(Δ (f k)) x + f k x - f k x ^ 3| ≤ 1 / ((k : ℝ) + 1) := by
    have he := hfe k x (by linarith)
    rw [(InnerProductSpace.laplacian_congr_nhds he).eq_of_nhds, he.eq_of_nhds]
    exact (hb k x (by linarith)).2
  obtain ⟨u, φ, hφ, hLU⟩ := extract hf hC (A := 1 + C + C ^ 3) (by positivity) hfb
    (fun k x hx => lap_bound (hfb k x) (res k x hx) (st_le k))
  have hu (x : E) : |u x| ≤ C :=
    le_of_tendsto (hLU.tendsto x).abs (Eventually.of_forall fun k => hfb _ x)
  have hlap : LU (fun k => Δ (f (φ k))) (fun x => u x ^ 3 - u x) := by
    intro R ε hε
    obtain ⟨N1, hN1⟩ := hLU R (ε / (2 * (3 * C ^ 2 + 1))) (by positivity)
    obtain ⟨N2, hN2⟩ := st_small (ε / 2) (by linarith)
    obtain ⟨N3, hN3⟩ := exists_nat_ge R
    refine ⟨max N1 (max N2 N3), fun k hk x hx => ?_⟩
    simp only [ge_iff_le, max_le_iff] at hk
    have hkφ : k ≤ φ k := hφ.id_le k
    have a1 := hN1 k hk.1 x hx
    have a2 := cubic_bound (hfb (φ k) x) (hu x)
    have a3 := res (φ k) x (hx.trans (hN3.trans (by exact_mod_cast hk.2.2.trans hkφ)))
    have a4 := hN2 (φ k) (hk.2.1.trans hkφ)
    have a5 : (3 * C ^ 2 + 1) * |f (φ k) x - u x| ≤ ε / 2 := by
      rw [le_div_iff₀ (by positivity)] at a1
      linarith
    unfold st at a4
    have b1 := abs_le.mp (a2.trans a5)
    have b2 := abs_le.mp a3
    rw [abs_le]
    constructor <;> linarith
  have hu1 := core (fun k => hf (φ k)) hLU hlap
  have hG : ContDiff ℝ 1 (fun x => u x ^ 3 - u x) := (hu1.1.pow 3).sub hu1.1
  have hu2 := limit_contDiff (fun k => hf (φ k)) hLU hlap hG
  refine ⟨u, φ, hφ, ⟨hu2, ⟨C, hu⟩, fun x => ?_⟩, fun x => ?_⟩
  · rw [lap_eq (fun k => hf (φ k)) hu2 hLU hlap hG.continuous x]
    ring
  · have hev : ∀ᶠ k in atTop, f (φ k) =ᶠ[𝓝 x] v (φ k) := by
      filter_upwards [(tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop).eventually_ge_atTop ‖x‖]
        with k hk
      have hk : ‖x‖ ≤ ((φ k : ℕ) : ℝ) := hk
      exact hfe (φ k) x (by linarith)
    refine ⟨(hLU.tendsto x).congr' (hev.mono fun k hk => hk.eq_of_nhds), ?_⟩
    have h := ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single 0 1 : E)).continuous.tendsto
      _).comp (hu1.2 x)
    refine Tendsto.congr' (hev.mono fun k hk => ?_) h
    simp [hk.fderiv_eq]


structure Layer (k : ℕ) (u : Space → ℝ) : Prop where
  smooth : ContDiff ℝ 2 u
  bound : ∀ x, |u x| ≤ 1
  solves : ∀ x, ‖x‖ < (k : ℝ) + 1 → (Δ u) x + u x - u x ^ 3 = 0
  mono : ∀ x : Space, ∀ h : ℝ, 0 ≤ h → u x ≤ u (x + h • axis)
  symm : ∀ x : Space, u ((2 : ℝ) • (x 0 • axis) - x) = u x
  zero : u 0 = 0

def sample (p : Space) (u : Space → ℝ) := min (u ((6:ℝ) • axis)) (u p)

theorem from_layers {p : Space} (hp : p 0 = 6)
    (seq : ∀ k, ∃ u, Layer k u ∧ sample p u = 1/4) :
    type_of% @DeGiorgi.DeGiorgi_ge_nine := by
  choose v hv hs using seq
  obtain ⟨u,φ,_,hu,hlim⟩ := compact_profiles 1 v (fun k => (hv k).smooth.contDiffOn)
    (fun k x hx => ⟨(hv k).bound x, by rw [(hv k).solves x hx,abs_zero]; positivity⟩)
  intro n inst hn
  refine two_samples hu ?_ ?_ ?_ hp ?_ hn
  · intro x h hh
    exact le_of_tendsto_of_tendsto (hlim x).1 (hlim _).1
      (Eventually.of_forall fun k => (hv (φ k)).mono x h hh)
  · intro x
    exact tendsto_nhds_unique (hlim _).1 ((hlim x).1.congr (fun k => (hv (φ k)).symm x |>.symm))
  · exact tendsto_nhds_unique (hlim 0).1 (tendsto_const_nhds.congr (fun k => (hv (φ k)).zero.symm))
  · exact tendsto_nhds_unique ((hlim _).1.min (hlim p).1)
      (tendsto_const_nhds.congr (fun k => (hs (φ k)).symm))

theorem from_paths {p : Space} (hp : p 0 = 6)
    (paths : ∀ k, ∃ w : ℝ → Space → ℝ,
      (∀ t ∈ Icc (0:ℝ) 1, Layer k (w t)) ∧
      (∀ x, ContinuousOn (fun t => w t x) (Icc 0 1)) ∧
      sample p (w 0) ≤ 1/4 ∧ 1/4 ≤ sample p (w 1)) :
    type_of% @DeGiorgi.DeGiorgi_ge_nine := by
  intro n inst hn
  refine from_layers hp ?_ hn
  intro k
  obtain ⟨w,hw,hc,hl,hr⟩ := paths k
  have hs : ContinuousOn (fun t => sample p (w t)) (Icc 0 1) :=
    (hc ((6:ℝ) • axis)).inf (hc p)
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc zero_le_one hs (show (1:ℝ)/4 ∈
    Icc (sample p (w 0)) (sample p (w 1)) from ⟨hl,hr⟩)
  exact ⟨w t,hw t ht,he⟩


namespace Screen
open Real

inductive Wave : (Space → ℝ) → Prop
  | cos (L : Space →L[ℝ] ℝ) (b : ℝ) : Wave (fun x => Real.cos (L x + b))
  | add {f g} : Wave f → Wave g → Wave (fun x => f x + g x)
  | scale (c : ℝ) {f} : Wave f → Wave (fun x => c * f x)

lemma Wave.const (a : ℝ) : Wave (fun _ => a) := by
  simpa using Wave.scale a (Wave.cos 0 0)

lemma Wave.times_cos {f} (h : Wave f) (L : Space →L[ℝ] ℝ) (b : ℝ) :
    Wave (fun x => f x * Real.cos (L x + b)) := by
  induction h with
  | cos A c =>
    convert Wave.scale (1/2) (Wave.add (Wave.cos (A+L) (c+b)) (Wave.cos (A-L) (c-b))) using 1
    funext x
    simp only [add_apply,sub_apply]
    rw [show A x + L x + (c+b) = A x + c + (L x + b) by ring,
        show A x - L x + (c-b) = A x + c - (L x + b) by ring,
        Real.cos_add (A x+c) (L x+b),Real.cos_sub (A x+c) (L x+b)]
    ring
  | add _ _ ih ik => simpa only [add_mul] using Wave.add ih ik
  | scale c _ ih => simpa only [mul_assoc] using Wave.scale c ih

lemma Wave.mul {f g} (hf : Wave f) (hg : Wave g) : Wave (fun x => f x * g x) := by
  induction hg with
  | cos L b => exact hf.times_cos L b
  | add _ _ ih ik => simpa only [mul_add] using Wave.add ih ik
  | scale c _ ih => simpa only [mul_left_comm c] using Wave.scale c ih

abbrev Cube := Fin 9 → Icc (-1:ℝ) 1

def chart (r : ℝ) (x : Space) : Cube :=
  fun i => ⟨Real.sin (x i / r), abs_le.mp (Real.abs_sin_le_one _)⟩

def decode (r : ℝ) (y : Cube) : Space :=
  WithLp.toLp 2 fun i => Real.arcsin (y i) * r

def waves (r : ℝ) : Subalgebra ℝ C(Cube, ℝ) where
  carrier := {g | Wave (fun x => g (chart r x))}
  add_mem' := fun ha hb => Wave.add ha hb
  mul_mem' := fun ha hb => Wave.mul ha hb
  zero_mem' := Wave.const 0
  one_mem' := Wave.const 1
  algebraMap_mem' a := by
    change Wave (fun x => algebraMap ℝ C(Cube, ℝ) a (chart r x))
    simpa [Algebra.algebraMap_eq_smul_one] using Wave.const a

theorem approximate {f : Space → ℝ} (hf : Continuous f) (hb : ∀ x, |f x| ≤ 2)
    (r ε : ℝ) (hr : 0 < r) (he : 0 < ε) :
    ∃ g, Wave g ∧ (∀ x, |g x| ≤ 2 + ε) ∧ ∀ x, ‖x‖ ≤ r → |g x - f x| ≤ ε := by
  have sep : (waves r).SeparatesPoints := by
    intro x y h
    have : ∃ i, (x i : ℝ) ≠ y i := by
      by_contra! eq
      exact h (funext fun i => Subtype.ext (eq i))
    obtain ⟨i,hi⟩ := this
    let g : C(Cube, ℝ) := ⟨fun z => (z i : ℝ), by fun_prop⟩
    refine ⟨_,⟨g,?_,rfl⟩,hi⟩
    change Wave (fun z : Space => Real.sin (z i / r))
    convert Wave.cos (r⁻¹ • (EuclideanSpace.proj (𝕜 := ℝ) i)) (-(π/2)) using 1
    funext z
    change Real.sin (z i / r) = Real.cos (r⁻¹ * z i + -(π/2))
    rw [← sub_eq_add_neg, Real.cos_sub_pi_div_two, div_eq_mul_inv, mul_comm]
  have hdec : Continuous (decode r) := by
    apply (PiLp.continuous_toLp 2 _).comp
    apply continuous_pi
    intro i
    exact (Real.continuous_arcsin.comp (continuous_apply i).subtype_val).mul continuous_const
  obtain ⟨g,hg⟩ := ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints
    (waves r) sep (f ∘ decode r) (hf.comp hdec) ε he
  have ha (x : Space) : |g.val (chart r x) - f (decode r (chart r x))| ≤ ε := by
    simpa using (hg (chart r x)).le
  refine ⟨fun x => g.val (chart r x),g.property,fun x => ?_,fun x hx => ?_⟩
  · rw [abs_le]
    constructor <;> linarith [abs_le.mp (ha x),abs_le.mp (hb (decode r (chart r x)))]
  · have hx' : decode r (chart r x) = x := by
      ext i
      change Real.arcsin (Real.sin (x i / r)) * r = x i
      have h : |x i / r| ≤ 1 := by
        rw [abs_div,abs_of_pos hr,div_le_iff₀ hr,one_mul]
        simpa using (PiLp.norm_apply_le x i).trans hx
      rw [Real.arcsin_sin (by linarith [abs_le.mp h, Real.pi_gt_three])
        (by linarith [abs_le.mp h, Real.pi_gt_three]), div_mul_cancel₀ _ hr.ne']
    simpa only [hx'] using ha x

def Screened (g v : Space → ℝ) : Prop :=
  ContDiff ℝ 2 v ∧ (∃ B, ∀ x, |v x| ≤ B) ∧ ∀ x, 2 * v x - (Δ v) x = g x

theorem solve_wave {g} (hg : Wave g) : ∃ v, Screened g v := by
  induction hg with
  | add _ _ ih ik =>
    obtain ⟨u,hu,⟨A,hA⟩,eu⟩ := ih
    obtain ⟨v,hv,⟨B,hB⟩,ev⟩ := ik
    refine ⟨u+v,hu.add hv,⟨A+B,fun x => (abs_add_le ..).trans (add_le_add (hA x) (hB x))⟩,fun x => ?_⟩
    rw [hu.contDiffAt.laplacian_add hv.contDiffAt, Pi.add_apply]
    linarith [eu x,ev x]
  | scale c _ ih =>
    obtain ⟨u,hu,⟨A,hA⟩,eu⟩ := ih
    refine ⟨c • u,contDiff_const.smul hu,⟨|c| * A, fun x => ?_⟩,fun x => ?_⟩
    · change |c * u x| ≤ _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hA x) (abs_nonneg c)
    · rw [laplacian_smul c hu.contDiffAt]
      simp only [Pi.smul_apply,smul_eq_mul]
      linear_combination c * eu x
  | cos L b =>
    let B := EuclideanSpace.basisFun (Fin 9) ℝ
    let A := ∑ i, (L (B i)) ^ 2
    let u := fun x => Real.cos (L x + b)
    have hA : 0 ≤ A := Finset.sum_nonneg (fun i _ => sq_nonneg _)
    have hu : ContDiff ℝ 2 u := by unfold u; fun_prop
    have eq (x) : (Δ u) x = -u x * A := by
      rw [trace_lines hu,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      let F := fun t : ℝ => L (x + t • B i) + b
      have d (t : ℝ) : HasDerivAt F (L (B i)) t := by
        simpa [F,Function.comp_def] using
          (L.hasFDerivAt.comp_hasDerivAt t
            (((hasDerivAt_id t).smul_const (B i)).const_add x)).add_const b
      have df : deriv (fun t => Real.cos (F t)) =
          fun t => -Real.sin (F t) * L (B i) := funext fun t => (d t).cos.deriv
      change deriv (deriv (fun t => Real.cos (F t))) 0 = _
      rw [df]
      exact (((d 0).sin.neg).mul_const (L (B i))).deriv.trans (by simp [F,u,pow_two,mul_assoc])
    let c := (2+A)⁻¹
    refine ⟨c • u,contDiff_const.smul hu,⟨|c|,fun x => ?_⟩,fun x => ?_⟩
    · change |c * u x| ≤ _
      rw [abs_mul]
      simpa using mul_le_mul_of_nonneg_left (Real.abs_cos_le_one (L x+b)) (abs_nonneg c)
    · rw [laplacian_smul c hu.contDiffAt]
      change 2 * (c * u x) - c * (Δ u) x = u x
      rw [eq]
      have hc : c * (2 + A) = 1 := inv_mul_cancel₀ (by positivity)
      linear_combination u x * hc

end Screen

namespace Screen
open Compactness

lemma Screened.mono {f g u v} (hu : Screened f u) (hv : Screened g v)
    (hle : ∀ x, f x ≤ g x) (x : Space) : u x ≤ v x := by
  obtain ⟨cu,⟨A,hA⟩,eu⟩ := hu
  obtain ⟨cv,⟨B,hB⟩,ev⟩ := hv
  apply sub_nonneg.mp
  refine weak_maximum (v := v-u) (cv.sub cu) (B := -B-A) (c := 2) ?_ (by norm_num) ?_ x
  · intro y
    change -B-A ≤ v y - u y
    linarith [(abs_le.mp (hA y)).2,(abs_le.mp (hB y)).1]
  · intro y _
    rw [cv.contDiffAt.laplacian_sub cu.contDiffAt, Pi.sub_apply]
    linarith [eu y,ev y,hle y]

lemma Screened.bound {f u} (hu : Screened f u) {M : ℝ} (hf : ∀ x, |f x| ≤ 2*M) :
    ∀ x, |u x| ≤ M := by
  have hc (a : ℝ) : Screened (fun _ => 2*a) (fun _ => a) :=
    ⟨contDiff_const,⟨|a|,fun _ => le_rfl⟩,fun x => by simp [InnerProductSpace.laplacian_const]⟩
  exact fun x => abs_le.mpr ⟨(hc (-M)).mono hu (fun y => by linarith [(abs_le.mp (hf y)).1]) x,
    hu.mono (hc M) (fun y => (abs_le.mp (hf y)).2) x⟩

lemma screened_limit {v f : ℕ → Space → ℝ} {u g : Space → ℝ}
    (h : ∀ k, Screened (f k) (v k)) (hu : LU v u) (hg : LU f g)
    (hb : ∀ x, |u x| ≤ 2) (hc : ContDiff ℝ 1 u → ContDiff ℝ 1 g) :
    Screened g u := by
  have eq : LU (fun k => Δ (v k)) (fun x => 2*u x - g x) := by
    intro R ε he
    obtain ⟨m,hm⟩ := hu R (ε/3) (by positivity)
    obtain ⟨n,hn⟩ := hg R (ε/3) (by positivity)
    refine ⟨max m n,fun k hk x hx => ?_⟩
    obtain ⟨hk1,hk2⟩ := max_le_iff.mp hk
    have hv := abs_le.mp (hm k hk1 x hx)
    have hf := abs_le.mp (hn k hk2 x hx)
    rw [abs_le]
    constructor <;> linarith [(h k).2.2 x]
  have hcd : ContDiff ℝ 1 u := (core (fun k => (h k).1) hu eq).1
  have hG : ContDiff ℝ 1 (fun x => 2 * u x - g x) := (contDiff_const.mul hcd).sub (hc hcd)
  have hu2 := limit_contDiff (fun k => (h k).1) hu eq hG
  refine ⟨hu2,⟨2,hb⟩,fun x => ?_⟩
  rw [lap_eq (fun k => (h k).1) hu2 hu eq hG.continuous x]
  ring

theorem screened_exists (f : Space → ℝ) (hf : ContDiff ℝ 1 f) (hb : ∀ x, |f x| ≤ 2) :
    ∃ u, Screened f u := by
  choose g hg hgb hge using fun k : ℕ =>
    approximate hf.continuous hb (k+1) (st k) (by positivity) (st_pos k)
  choose v hv using fun k => solve_wave (hg k)
  have hbound (k : ℕ) (x) : |g k x| ≤ 3 := by linarith [hgb k x, st_le k]
  have hvb (k : ℕ) : ∀ x, |v k x| ≤ 2 :=
    (hv k).bound fun x => by linarith [hbound k x]
  obtain ⟨u,φ,hφ,hu⟩ := extract (fun k => (hv k).1) (by norm_num : (0:ℝ) ≤ 2)
    (by norm_num : (0:ℝ) ≤ 7) hvb (fun k x _ => by
      rw [abs_le]
      constructor <;> linarith [(hv k).2.2 x,abs_le.mp (hvb k x),abs_le.mp (hbound k x)])
  have hlim : LU (fun k => g (φ k)) f := by
    intro R ε hε
    obtain ⟨m,hm⟩ := exists_nat_ge R
    obtain ⟨n,hn⟩ := st_small ε hε
    refine ⟨max m n,fun k hk x hx => ?_⟩
    obtain ⟨a,b⟩ := max_le_iff.mp (hk.trans (hφ.id_le k))
    exact (hge _ x (by linarith [show (m:ℝ) ≤ φ k by exact_mod_cast a])).trans (hn _ b).le
  exact ⟨u,screened_limit (fun k => hv (φ k)) hu hlim
    (fun x => le_of_tendsto (hu.tendsto x).abs (Eventually.of_forall fun k => hvb (φ k) x))
    (fun _ => hf)⟩
end Screen


namespace Screen
open Compactness

structure Source (F : Space → ℝ → ℝ) : Prop where
  regular : ∀ v : Space → ℝ, ContDiff ℝ 1 v → ContDiff ℝ 1 (fun x => F x (v x))
  bound : ∀ x a, |a| ≤ 1 → |F x a| ≤ 2
  order : ∀ x a b, |a| ≤ 1 → |b| ≤ 1 → a ≤ b → F x a ≤ F x b
  lipschitz : ∀ x a b, |a| ≤ 1 → |b| ≤ 1 → |F x a - F x b| ≤ 3 * |a - b|

def Solves (F : Space → ℝ → ℝ) (v : Space → ℝ) : Prop :=
  (∀ x, |v x| ≤ 1) ∧ Screened (fun x => F x (v x)) v

lemma Source.iteration {F} (hF : Source F)
    {l b : Space → ℝ} (hl : ∀ x, |l x| ≤ 1) (hb : ∀ x, |b x| ≤ 1)
    (ho : ∀ x, l x ≤ b x) {f g} (hfl : Screened f l) (hgb : Screened g b)
    (hlo : ∀ x, f x ≤ F x (l x)) (hhi : ∀ x, F x (b x) ≤ g x) :
    ∃ v : ℕ → Space → ℝ, (∀ k x, |v k x| ≤ 1) ∧
      (∀ k x, l x ≤ v k x ∧ v k x ≤ b x) ∧
      (∀ x, Monotone (fun k => v k x)) ∧
      ∀ k, Screened (fun x => F x (v k x)) (v (k+1)) := by
  let X := {w : Space → ℝ // ContDiff ℝ 2 w ∧ ∀ x, |w x| ≤ 1}
  have step (w : X) : ∃ z : X, Screened (fun x => F x (w.val x)) z.val := by
    have hb' (x) := hF.bound x _ (w.property.2 x)
    obtain ⟨u,hu⟩ := screened_exists _ (hF.regular _ (w.property.1.of_le (by norm_num))) hb'
    exact ⟨⟨u,hu.1,hu.bound (fun x => by simpa using hb' x)⟩,hu⟩
  choose T hT using step
  let w : ℕ → X := Nat.rec ⟨l,hfl.1,hl⟩ (fun _ y => T y)
  let v (k : ℕ) := (w k).val
  have hv (k) : Screened (fun x => F x (v k x)) (v (k+1)) := hT (w k)
  have hvb (k x) : |v k x| ≤ 1 := (w k).property.2 x
  have hm (k : ℕ) : ∀ x, v k x ≤ v (k+1) x := by
    induction k with
    | zero => exact hfl.mono (hv 0) hlo
    | succ k ih =>
      exact (hv k).mono (hv (k+1)) (fun x => hF.order x _ _ (hvb k x) (hvb (k+1) x) (ih x))
  have hmono (x) : Monotone (fun k => v k x) := monotone_nat_of_le_succ (fun k => hm k x)
  refine ⟨v,hvb,fun k x => ⟨hmono x (Nat.zero_le k),?_⟩,hmono,hv⟩
  induction k generalizing x with
  | zero => exact ho x
  | succ k ih =>
    exact (hv k).mono hgb (fun y =>
      (hF.order y _ _ (hvb k y) (hb y) (ih y)).trans (hhi y)) x

theorem Source.between {F} (hF : Source F)
    {l b : Space → ℝ} (hl : ∀ x, |l x| ≤ 1) (hb : ∀ x, |b x| ≤ 1)
    (ho : ∀ x, l x ≤ b x) {f g} (hfl : Screened f l) (hgb : Screened g b)
    (hlo : ∀ x, f x ≤ F x (l x)) (hhi : ∀ x, F x (b x) ≤ g x) :
    ∃ u, Solves F u ∧ ∀ x, l x ≤ u x ∧ u x ≤ b x := by
  obtain ⟨v,hvb,hbounds,hm,hv⟩ := hF.iteration hl hb ho hfl hgb hlo hhi
  obtain ⟨u,φ,hφ,hu⟩ := extract (f := fun k => v (k+1)) (fun k => (hv k).1)
    (by norm_num : (0:ℝ) ≤ 1) (by norm_num : (0:ℝ) ≤ 4) (fun k => hvb (k+1))
    (fun k x _ => by
      rw [abs_le]
      constructor <;> linarith [(hv k).2.2 x,abs_le.mp (hvb (k+1) x),
        abs_le.mp (hF.bound x _ (hvb k x))])
  have hub (x) : |u x| ≤ 1 :=
    le_of_tendsto (hu.tendsto x).abs (Eventually.of_forall fun k => hvb (φ k+1) x)
  have hprev : LU (fun k => v (φ k)) u := by
    intro R ε he
    obtain ⟨N,hN⟩ := hu R ε he
    refine ⟨N+1,fun k hk x hx => ?_⟩
    have hlo' := (abs_le.mp (hN N le_rfl x hx)).1
    have hhi' := (abs_le.mp (hN k (by omega) x hx)).2
    have step1 : v (φ N+1) x ≤ v (φ k) x := hm x (hφ (show N < k by omega))
    have step2 : v (φ k) x ≤ v (φ k+1) x := hm x (Nat.le_succ _)
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have hf : LU (fun k x => F x (v (φ k) x)) (fun x => F x (u x)) := by
    intro R ε he
    obtain ⟨N,hN⟩ := hprev R (ε/3) (by positivity)
    refine ⟨N,fun k hk x hx => ?_⟩
    exact (hF.lipschitz x _ _ (hvb (φ k) x) (hub x)).trans (by linarith [hN k hk x hx])
  refine ⟨u,⟨hub,screened_limit (fun k => hv (φ k)) hu hf
    (fun x => (hub x).trans (by norm_num)) (hF.regular u)⟩,fun x => ?_⟩
  exact ⟨ge_of_tendsto (hu.tendsto x) (Eventually.of_forall fun k => (hbounds (φ k+1) x).1),
    le_of_tendsto (hu.tendsto x) (Eventually.of_forall fun k => (hbounds (φ k+1) x).2)⟩
end Screen


namespace Screen

def q (t : ℝ) : ℝ := (Real.exp (Real.sqrt 2 * t) - 1) / (Real.exp (Real.sqrt 2 * t) + 1)

lemma q_abs (t : ℝ) : |q t| < 1 := by
  unfold q
  have h := Real.exp_pos (Real.sqrt 2 * t)
  rw [abs_lt,lt_div_iff₀ (by positivity), div_lt_iff₀ (by positivity)]
  constructor <;> linarith

lemma q_neg (t : ℝ) : q (-t) = -q t := by
  unfold q
  rw [mul_neg,Real.exp_neg]
  have h := Real.exp_pos (Real.sqrt 2 * t)
  field_simp
  ring

lemma q_smooth : ContDiff ℝ 2 q := by
  unfold q
  exact ContDiff.div (by fun_prop) (by fun_prop) (fun _ => by positivity)

lemma q_d (t : ℝ) : HasDerivAt q ((1 - q t ^ 2) * Real.sqrt 2 / 2) t := by
  have h := ((hasDerivAt_id' t).const_mul (Real.sqrt 2)).exp
  apply ((h.sub_const 1).div (h.add_const 1) (by positivity)).congr_deriv
  unfold q
  field_simp
  ring

lemma q_mono : StrictMono q := by
  refine strictMono_of_deriv_pos fun t => ?_
  rw [(q_d t).deriv]
  have : 0 < 1 - q t ^ 2 := by nlinarith [abs_lt.mp (q_abs t)]
  positivity

lemma q_six : 3/4 < q 6 := by
  have h : (1:ℝ) < Real.sqrt 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),Real.sqrt_nonneg (2:ℝ)]
  have hh := Real.add_one_le_exp (Real.sqrt 2 * 6)
  unfold q
  rw [lt_div_iff₀ (by positivity)]
  linarith

def cubic (a : ℝ) := 3*a-a^3

lemma cubic_neg (a) : cubic (-a) = -cubic a := by unfold cubic; ring

lemma cubic_order {a b} (ha : |a| ≤ 1) (hb : |b| ≤ 1) (h : a ≤ b) :
    cubic a ≤ cubic b := by
  have hc : 0 ≤ 3 - (a^2 + a*b + b^2) := by
    nlinarith [abs_le.mp ha,abs_le.mp hb,sq_nonneg (a-b)]
  unfold cubic
  nlinarith only [mul_nonneg (sub_nonneg.mpr h) hc]

lemma cubic_bound {a} (ha : |a| ≤ 1) : |cubic a| ≤ 2 := by
  obtain ⟨l,r⟩ := abs_le.mp ha
  have hl := cubic_order (by norm_num) ha l
  have hr := cubic_order ha (by norm_num) r
  norm_num [cubic] at hl hr
  rw [abs_le]
  unfold cubic
  constructor <;> linarith

lemma cubic_lip {a b} (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    |cubic a - cubic b| ≤ 3 * |a-b| := by
  wlog h : b ≤ a generalizing a b
  · rw [abs_sub_comm,abs_sub_comm a b]
    exact this hb ha (le_of_not_ge h)
  rw [abs_of_nonneg (sub_nonneg.mpr (cubic_order hb ha h)),abs_of_nonneg (sub_nonneg.mpr h)]
  unfold cubic
  have hpos : 0 ≤ a^2 + a*b + b^2 := by nlinarith [sq_nonneg (a+b)]
  nlinarith only [mul_nonneg (sub_nonneg.mpr h) hpos]

def flat (a : ℝ) (x : Space) := q (x 0 + a)

lemma flat_screened (a : ℝ) :
    Screened (fun x => cubic (flat a x)) (flat a) := by
  have hc : ContDiff ℝ 2 (flat a) :=
    q_smooth.comp (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 9)).contDiff).add contDiff_const)
  refine ⟨hc,⟨1,fun x => (q_abs _).le⟩,fun x => ?_⟩
  have hq : deriv q = fun t => (1 - q t ^ 2) * Real.sqrt 2 / 2 := funext fun t => (q_d t).deriv
  have hdd (t : ℝ) : deriv (deriv q) t = q t ^ 3 - q t := by
    rw [hq]
    refine (((((q_d t).pow 2).const_sub 1).mul_const (Real.sqrt 2)).div_const 2).deriv.trans ?_
    linear_combination ((q t ^ 3 - q t)/2) * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have hl : (Δ (flat a)) x = flat a x ^ 3 - flat a x := by
    rw [trace_lines hc,Finset.sum_eq_single (0 : Fin 9)]
    · have eq : (fun s : ℝ => flat a (x + s • EuclideanSpace.basisFun (Fin 9) ℝ 0)) =
          (fun s => q (x 0 + a + s)) := by
        funext s
        simp [flat,add_right_comm]
      rw [eq,show deriv (fun s => q (x 0 + a + s)) = (fun s => deriv q (x 0 + a + s))
        from funext (deriv_comp_const_add q _),deriv_comp_const_add,add_zero,hdd]
      rfl
    · intro i _ hi
      have eq : (fun s : ℝ => flat a (x + s • EuclideanSpace.basisFun (Fin 9) ℝ i)) =
          (fun _ => flat a x) := by
        funext s
        simp [flat,Ne.symm hi]
      rw [eq]
      simp
    · simp
  rw [hl]
  unfold cubic
  ring
end Screen


namespace Screen

def blend (w a : Space → ℝ) (x : Space) (v : ℝ) :=
  (1 - w x) * cubic v + w x * cubic (q (x 0 + a x))

lemma blend_source {w a : Space → ℝ} (hw : ContDiff ℝ 1 w) (ha : ContDiff ℝ 1 a)
    (hw' : ∀ x, w x ∈ Icc (0:ℝ) 1) : Source (blend w a) := by
  have hc : ContDiff ℝ 1 (fun x : Space => q (x 0 + a x)) :=
    (q_smooth.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).comp
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 9)).contDiff.add ha)
  constructor
  · intro v hv
    unfold blend cubic
    fun_prop
  · intro x z hz
    obtain ⟨h0,h1⟩ := hw' x
    have c := abs_le.mp (cubic_bound hz)
    have d := abs_le.mp (cubic_bound (q_abs (x 0 + a x)).le)
    unfold blend
    rw [abs_le]
    constructor
    · linarith [mul_le_mul_of_nonneg_left c.1 (sub_nonneg.mpr h1),mul_le_mul_of_nonneg_left d.1 h0]
    · linarith [mul_le_mul_of_nonneg_left c.2 (sub_nonneg.mpr h1),mul_le_mul_of_nonneg_left d.2 h0]
  · intro x s t hs ht hst
    exact add_le_add_left (mul_le_mul_of_nonneg_left (cubic_order hs ht hst)
      (sub_nonneg.mpr (hw' x).2)) _
  · intro x s t hs ht
    unfold blend
    rw [add_sub_add_right_eq_sub, ← mul_sub,abs_mul,abs_of_nonneg (sub_nonneg.mpr (hw' x).2)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ (hw' x).1)).trans (cubic_lip hs ht)

def Pinned (w a : Space → ℝ) (M : ℝ) (u : Space → ℝ) :=
  Solves (blend w a) u ∧ ∀ x, flat (-M) x ≤ u x ∧ u x ≤ flat M x

theorem pinned_exists {w a : Space → ℝ} {M : ℝ} (hm : 0 ≤ M) (hw : ContDiff ℝ 1 w)
    (ha : ContDiff ℝ 1 a) (hw' : ∀ x, w x ∈ Icc (0:ℝ) 1) (ha' : ∀ x, |a x| ≤ M) :
    ∃ u, Pinned w a M u := by
  refine (blend_source hw ha hw').between (fun x => (q_abs _).le) (fun x => (q_abs _).le)
    ?_ (flat_screened (-M)) (flat_screened M) ?_ ?_
  · exact fun x => q_mono.monotone (by linarith : x 0 + -M ≤ x 0 + M)
  · intro x
    have hlt := cubic_order (q_abs (x 0 + -M)).le (q_abs (x 0 + a x)).le
      (q_mono.monotone (by linarith [(abs_le.mp (ha' x)).1]))
    unfold blend flat
    linarith [mul_le_mul_of_nonneg_left hlt (hw' x).1]
  · intro x
    have hlt := cubic_order (q_abs (x 0 + a x)).le (q_abs (x 0 + M)).le
      (q_mono.monotone (by linarith [(abs_le.mp (ha' x)).2]))
    unfold blend flat
    linarith [mul_le_mul_of_nonneg_left hlt (hw' x).1]

lemma slide_compact {K : Set Space} (hK : IsCompact K) (f : ℝ → Space → ℝ)
    (hc : Continuous (fun p : ℝ × Space => f p.1 p.2)) (A : ℝ)
    (hi : ∃ t ≥ A, ∀ x, 0 ≤ f t x)
    (he : ∀ t > A, (∀ x ∈ K, 0 ≤ f t x) → ∀ x, 0 ≤ f t x)
    (hp : ∀ t > A, (∀ x, 0 ≤ f t x) → ∀ x ∈ K, 0 < f t x) :
    ∀ x, 0 ≤ f A x := by
  let S := {t : ℝ | A ≤ t ∧ ∀ x, 0 ≤ f t x}
  have hS : IsClosed S := by
    change IsClosed (Ici A ∩ {t | ∀ x, 0 ≤ f t x})
    refine isClosed_Ici.inter ?_
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun x => isClosed_le continuous_const
      (hc.comp (continuous_id.prodMk (continuous_const (y := x))))
  obtain ⟨hm,hl⟩ := hS.isLeast_csInf (show S.Nonempty from by
    obtain ⟨t,ht,h⟩ := hi; exact ⟨t,ht,h⟩) ⟨A,fun _ h => h.1⟩
  rcases hm.1.eq_or_lt with h | h
  · exact h.symm ▸ hm.2
  have ev : ∀ᶠ t in 𝓝 (sInf S), ∀ x ∈ K, 0 < f t x :=
    hK.eventually_forall_of_forall_eventually (P := fun t x => 0 < f t x)
      (fun x hx => hc.continuousAt.eventually (lt_mem_nhds (hp _ h hm.2 x hx)))
  have ev' : ∀ᶠ t in 𝓝[<] (sInf S), t ∈ S := by
    filter_upwards [nhdsWithin_le_nhds ev,nhdsWithin_le_nhds (Ioi_mem_nhds h)]
      with t ht hAt
    exact ⟨le_of_lt hAt,he _ hAt (fun x hx => (ht x hx).le)⟩
  obtain ⟨t,ht,ht'⟩ := (ev'.and self_mem_nhdsWithin).exists
  exact (not_lt_of_ge (hl ht) ht').elim

lemma strong {v : Space → ℝ} (hv : ContDiff ℝ 2 v) (hn : ∀ x, 0 ≤ v x)
    (he : ∀ x, (Δ v) x ≤ 2 * v x) (hp : ∃ x, 0 < v x) : ∀ x, 0 < v x := by
  obtain ⟨p,hp⟩ := hp
  let u := fun y => v (y + p)
  have hu : ContDiff ℝ 2 u := hv.comp (contDiff_id.add contDiff_const)
  have hu0 : v p / 2 < u 0 := by simpa [u] using half_lt_self hp
  obtain ⟨r,hr,hin⟩ := Metric.mem_nhds_iff.mp
    (hu.continuous.continuousAt (lt_mem_nhds hu0))
  let a : ℝ := 1 + 20 / r^2
  have ha : 0 < a := by unfold a; positivity
  have ha1 : 1 ≤ a := le_add_of_nonneg_right (by positivity)
  have har : 2 ≤ 4*a^2*r^2 - 2*(9:ℕ)*a := by
    have h : 20 ≤ a*r^2 := by
      unfold a
      linarith [div_mul_cancel₀ (20:ℝ) (pow_ne_zero 2 hr.ne'),sq_nonneg r]
    norm_num
    nlinarith [mul_le_mul_of_nonneg_left h ha.le]
  have hd (x) : (Δ u) x ≤ 2 * u x := by
    have h : (Δ u) x = (Δ v) (x+p) := by
      simp only [u,laplacian_eq_iteratedFDeriv_stdOrthonormalBasis, iteratedFDeriv_comp_add_right]
    exact h.trans_le (he _)
  intro x
  have h := gaussian_minorant hu (fun _ => hn _) (by norm_num : (0:ℝ) < 2)
    hr (half_pos hp) ha har (fun y hy => le_of_lt (hin (by simpa using hy : y ∈ ball 0 r))) hd (x-p)
  simpa [u] using (mul_pos (half_pos hp) (Real.exp_pos _)).trans_le h
end Screen


namespace Screen

lemma cubic_strict {a b} (ha : |a| < 1) (hb : |b| < 1) (h : a < b) :
    cubic a < cubic b := by
  have hc : 0 < 3 - (a^2 + a*b + b^2) := by
    nlinarith [abs_lt.mp ha,abs_lt.mp hb,sq_nonneg (a-b)]
  unfold cubic
  nlinarith only [mul_pos (sub_pos.mpr h) hc]

def shift (x : Space) (t : ℝ) := x + t • axis

@[simp] theorem shift_coord (x : Space) (t : ℝ) : shift x t 0 = x 0 + t := by
  simp [shift,axis]

def Invariant (a : Space → ℝ) := ∀ x t, a (shift x t) = a x

def Rise (M : ℝ) (a : Space → ℝ) := ∀ x t, 0 ≤ t →
  t ≤ (M+1)*(t + a (shift x t) - a x)

lemma slide {w a b u v : Space → ℝ} {M A : ℝ}
    (hw : ∀ x, w x ∈ Icc (0:ℝ) 1) (hwi : Invariant w) (hbi : Rise M b) (hm : 0 ≤ M)
    (hout : ∃ x, w x = 1) {K : Set Space} (hk : IsCompact K)
    (hK : ∀ x ∉ K, w x = 1 ∨ M + 6 ≤ x 0 ∨ x 0 ≤ -(M+6))
    (hu : Pinned w a M u) (hv : Pinned w b M v)
    (hA : 0 ≤ A) (ho : ∀ x, (M+1)*(a x - b x) ≤ A) :
    ∀ x, u x ≤ v (shift x A) := by
  let D := fun t x => v (shift x t) - u x
  have cu := hu.1.2.1
  have cv := hv.1.2.1
  have cd (t) : ContDiff ℝ 2 (D t) :=
    (cv.comp (contDiff_id.add contDiff_const)).sub cu
  have hd (t) (x) :
      (Δ (D t)) x = 2 * D t x - (blend w b (shift x t) (v (shift x t)) - blend w a x (u x)) := by
    let V := fun y => v (shift y t)
    have cV : ContDiff ℝ 2 V := cv.comp (contDiff_id.add contDiff_const)
    have eq : (Δ V) x = (Δ v) (shift x t) := by
      simp only [V,shift,laplacian_eq_iteratedFDeriv_stdOrthonormalBasis,iteratedFDeriv_comp_add_right]
    change (Δ (V-u)) x = _
    rw [cV.contDiffAt.laplacian_sub cu.contDiffAt,eq]
    dsimp only [D]
    linarith [hu.1.2.2.2 x,hv.1.2.2.2 (shift x t)]
  have ltg (t) (ht : A < t) (x) :
      cubic (q (x 0 + a x)) < cubic (q (shift x t 0 + b (shift x t))) := by
    rw [shift_coord]
    apply cubic_strict (q_abs _) (q_abs _) (q_mono _)
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ M+1 by linarith)
    linarith [ho x,hbi x t (by linarith)]
  suffices h : ∀ x, 0 ≤ D A x from fun x => sub_nonneg.mp (h x)
  refine slide_compact hk D ?_ A ?_ ?_ ?_
  · unfold D shift
    have hu' := cu.continuous
    have hv' := cv.continuous
    fun_prop
  · refine ⟨max A (2*M),le_max_left _ _,fun x => sub_nonneg.mpr ?_⟩
    refine (hu.2 x).2.trans (le_trans ?_ (hv.2 _).1)
    unfold flat
    rw [shift_coord]
    exact q_mono.monotone (by linarith [le_max_right A (2*M)])
  · intro t ht hgood
    refine weak_maximum (cd t) (B := -2) (c := 1/2) ?_ (by norm_num) ?_
    · intro x
      dsimp only [D]
      linarith [abs_le.mp (hu.1.1 x),abs_le.mp (hv.1.1 (shift x t))]
    · intro x hx
      have hxK : x ∉ K := fun hxK => (not_lt_of_ge (hgood x hxK)) hx
      rw [hd]
      have ha := mul_le_mul_of_nonneg_left (ltg t ht x).le (hw x).1
      unfold blend
      rw [hwi x t]
      rcases hK x hxK with hw1 | hx1 | hx2
      · rw [hw1] at ha ⊢
        linarith
      · have hb : 3/4 < v (shift x t) := by
          refine q_six.trans_le (le_trans ?_ (hv.2 _).1)
          unfold flat
          rw [shift_coord]
          exact q_mono.monotone (by linarith)
        dsimp only [D] at hx ⊢
        have hp : 3/2 ≤ v (shift x t)^2 + v (shift x t)*u x + u x ^ 2 := by
          nlinarith
        have hs : 3/2 * (v (shift x t)-u x) ≤ cubic (v (shift x t)) - cubic (u x) := by
          unfold cubic
          nlinarith only [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hp) hx.le]
        linarith [mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr (hw x).2),
          mul_nonpos_of_nonneg_of_nonpos (hw x).1 hx.le]
      · have hb : u x < -(3/4) := by
          refine (hu.2 x).2.trans_lt ?_
          unfold flat
          refine (q_mono.monotone (show x 0 + M ≤ -6 by linarith)).trans_lt ?_
          rw [q_neg]
          linarith [q_six]
        dsimp only [D] at hx ⊢
        have hp : 3/2 ≤ v (shift x t)^2 + v (shift x t)*u x + u x ^ 2 := by
          nlinarith
        have hs : 3/2 * (v (shift x t)-u x) ≤ cubic (v (shift x t)) - cubic (u x) := by
          unfold cubic
          nlinarith only [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hp) hx.le]
        linarith [mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr (hw x).2),
          mul_nonpos_of_nonneg_of_nonpos (hw x).1 hx.le]
  · intro t ht hn x _
    refine strong (cd t) hn ?_ ?_ x
    · intro y
      rw [hd,sub_le_self_iff]
      unfold blend
      rw [hwi y t]
      refine sub_nonneg.mpr (add_le_add (mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr (hw y).2))
        (mul_le_mul_of_nonneg_left (ltg t ht y).le (hw y).1))
      exact cubic_order (hu.1.1 y) (hv.1.1 _) (sub_nonneg.mp (hn y))
    · by_contra! h
      have hz : D t = fun _ => 0 := funext fun y => le_antisymm (h y) (hn y)
      obtain ⟨y,hy⟩ := hout
      have hy' := hd t y
      rw [hz,InnerProductSpace.laplacian_const] at hy'
      simp only [blend,hwi _ _,hy,Pi.zero_apply] at hy'
      linarith [ltg t ht y]

end Screen


namespace Screen

-- 水平反射的计算取自 DeGiorgi_ge_nine.R1.H1.R2，Credit: @bigdegenenergy。
def horizReflCLM : ℝ^9 →L[ℝ] ℝ^9 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => (2 : ℝ) • (x 0 • EuclideanSpace.single (0 : Fin 9) (1 : ℝ)) - x
      map_add' := fun x y => by ext i; simp; split_ifs <;> ring
      map_smul' := fun c x => by ext i; simp; split_ifs <;> ring }

private lemma horizRefl_involutive (x : ℝ^9) : horizReflCLM (horizReflCLM x) = x := by
  ext i
  change ((2 : ℝ) • ((horizReflCLM x) 0 • EuclideanSpace.single (0 : Fin 9) (1 : ℝ)) -
    horizReflCLM x) i = x i
  by_cases hi : i = 0
  · subst hi; simp [horizReflCLM]; ring
  · simp [horizReflCLM, hi]

private lemma horizRefl_single_zero :
    horizReflCLM (EuclideanSpace.single (0 : Fin 9) (1 : ℝ)) =
    EuclideanSpace.single (0 : Fin 9) (1 : ℝ) := by
  ext i
  by_cases hi : i = 0
  · subst hi; simp [horizReflCLM]; ring
  · simp [horizReflCLM, hi]

private lemma horizRefl_single_ne_zero {i : Fin 9} (hi : i ≠ 0) :
    horizReflCLM (EuclideanSpace.single i (1 : ℝ)) =
    -(EuclideanSpace.single i (1 : ℝ)) := by
  ext j
  simp [horizReflCLM, hi.symm]

private lemma laplacian_comp_horizRefl {u : ℝ^9 → ℝ} (hu : ContDiff ℝ 2 u) (x : ℝ^9) :
    (Δ (u ∘ horizReflCLM)) x = (Δ u) (horizReflCLM x) := by
  let b := EuclideanSpace.basisFun (Fin 9) ℝ
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis (u ∘ horizReflCLM) b,
      laplacian_eq_iteratedFDeriv_orthonormalBasis u b]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hcomp := horizReflCLM.iteratedFDeriv_comp_right (i := 2) hu x (by norm_num)
  have hval := congrFun (congrArg DFunLike.coe hcomp) ![b i, b i]
  rw [hval]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  by_cases hi : i = 0
  · subst hi
    congr 1
    funext k
    fin_cases k <;> simp [b, horizRefl_single_zero]
  · have harg : (fun k : Fin 2 => horizReflCLM (![b i, b i] k)) = ![-b i, -b i] := by
      funext k
      fin_cases k <;> simp [b, horizRefl_single_ne_zero hi]
    rw [harg, iteratedFDeriv_two_apply, iteratedFDeriv_two_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_neg,
      neg_apply, neg_neg]



lemma iso_lap {u : Space → ℝ} (hu : ContDiff ℝ 2 u) (T : Space ≃ₗᵢ[ℝ] Space) (x : Space) :
    (Δ (u ∘ T)) x = (Δ u) (T x) := by
  let B := EuclideanSpace.basisFun (Fin 9) ℝ
  let L : Space →L[ℝ] Space := T.toContinuousLinearEquiv.toContinuousLinearMap
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis (u ∘ T) B,
      laplacian_eq_iteratedFDeriv_orthonormalBasis u (B.map T)]
  refine Finset.sum_congr rfl fun i _ => ?_
  change iteratedFDeriv ℝ 2 (u ∘ L) x ![B i,B i] = _
  rw [L.iteratedFDeriv_comp_right hu x (le_refl _),
      ContinuousMultilinearMap.compContinuousLinearMap_apply,OrthonormalBasis.map_apply]
  have h : (fun j : Fin 2 => L (![B i,B i] j)) = ![T (B i),T (B i)] := by
    funext j
    fin_cases j <;> rfl
  rw [h]
  rfl

lemma Pinned.reflect {w a u : Space → ℝ} {M : ℝ} (hu : Pinned w a M u)
    (hw : ∀ x, w (horizReflCLM x) = w x) (ha : ∀ x, a (horizReflCLM x) = a x) :
    Pinned w a M (u ∘ horizReflCLM) := by
  have h0 (x : Space) : horizReflCLM x 0 = x 0 := by
    simp [horizReflCLM]
    ring
  have hb (x : Space) : |(u ∘ horizReflCLM) x| ≤ 1 := hu.1.1 _
  refine ⟨⟨hb,hu.1.2.1.comp horizReflCLM.contDiff,⟨1,hb⟩,fun x => ?_⟩,fun x => ?_⟩
  · rw [laplacian_comp_horizRefl hu.1.2.1]
    simpa only [Function.comp_apply,blend,hw,ha,h0] using hu.1.2.2.2 (horizReflCLM x)
  · simpa only [Function.comp_apply,flat,h0] using hu.2 (horizReflCLM x)

lemma Pinned.swap {w a u : Space → ℝ} {M : ℝ} (hu : Pinned w a M u)
    (T : Space ≃ₗᵢ[ℝ] Space) (h0 : ∀ x, T x 0 = -x 0)
    (hw : ∀ x, w (T x) = w x) (ha : ∀ x, a (T x) = -a x) :
    Pinned w a M (-(u ∘ T)) := by
  have hb (x : Space) : |(-(u ∘ T)) x| ≤ 1 := by simpa using hu.1.1 (T x)
  have hcu : ContDiff ℝ 2 (u ∘ T) := hu.1.2.1.comp T.toContinuousLinearEquiv.contDiff
  refine ⟨⟨hb,hcu.neg,⟨1,hb⟩,fun x => ?_⟩,fun x => ?_⟩
  · rw [InnerProductSpace.laplacian_neg]
    simp only [Pi.neg_apply, iso_lap hu.1.2.1 T]
    have hh := hu.1.2.2.2 (T x)
    simp only [blend,hw,h0,ha,← neg_add,q_neg,cubic_neg] at hh
    unfold blend
    simp only [Function.comp_apply,cubic_neg]
    linarith
  · have hh := hu.2 (T x)
    unfold flat at *
    rw [h0,← neg_add, q_neg,show -x 0 + M = -(x 0 + -M) by ring,q_neg] at hh
    simp only [Function.comp_apply,Pi.neg_apply]
    constructor <;> linarith
end Screen


namespace Screen

structure Setup (k : ℕ) (w a : Space → ℝ) (M : ℝ) : Prop where
  nonneg : 0 ≤ M
  cw : ContDiff ℝ 1 w
  ca : ContDiff ℝ 1 a
  weight : ∀ x, w x ∈ Icc (0:ℝ) 1
  bound : ∀ x, |a x| ≤ M
  iw : Invariant w
  ia : Rise M a
  out : ∃ x, w x = 1
  exterior : ∃ K : Set Space, IsCompact K ∧
    ∀ x ∉ K, w x = 1 ∨ M + 6 ≤ x 0 ∨ x 0 ≤ -(M+6)
  interior : ∀ x, ‖x‖ < (k : ℝ) + 1 → w x = 0
  evenW : ∀ x, w (horizReflCLM x) = w x
  evenA : ∀ x, a (horizReflCLM x) = a x
  skew : ∃ T : Space ≃ₗᵢ[ℝ] Space, (∀ x, T x 0 = -x 0) ∧ (∀ x, w (T x) = w x) ∧
    ∀ x, a (T x) = -a x

variable {w a u v : Space → ℝ} {M : ℝ} {k : ℕ}

lemma Setup.unique (s : Setup k w a M) (hu : Pinned w a M u) (hv : Pinned w a M v) :
    u = v := by
  obtain ⟨K,hk,hK⟩ := s.exterior
  have h (u v : Space → ℝ) (h1 : Pinned w a M u) (h2 : Pinned w a M v) (x) : u x ≤ v x := by
    simpa [shift] using slide s.weight s.iw s.ia s.nonneg s.out hk hK h1 h2 (le_refl 0)
      (fun _ => by simp) x
  exact funext fun x => le_antisymm (h u v hu hv x) (h v u hv hu x)

lemma Setup.layer (s : Setup k w a M) (hu : Pinned w a M u) : Layer k u := by
  obtain ⟨K,hk,hK⟩ := s.exterior
  refine ⟨hu.1.2.1,hu.1.1,?_,?_,?_,?_⟩
  · intro x hx
    have h := hu.1.2.2.2 x
    simp only [blend,s.interior x hx,cubic] at h
    linarith
  · intro x t ht
    exact slide s.weight s.iw s.ia s.nonneg s.out hk hK hu hu ht (fun _ => by linarith) x
  · intro x
    exact congrFun (s.unique (hu.reflect s.evenW s.evenA) hu) x
  · obtain ⟨T,h0,hw,ha⟩ := s.skew
    have h := congrFun (s.unique (hu.swap T h0 hw ha) hu) 0
    simp only [Pi.neg_apply, Function.comp_apply, map_zero] at h
    linarith

def deform (a : Space → ℝ) (t : ℝ) (x : Space) := (1-t) * a x

lemma Setup.deform (s : Setup k w a M) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    Setup k w (Screen.deform a t) M := by
  refine ⟨s.nonneg,s.cw,contDiff_const.mul s.ca,s.weight,?_,s.iw,?_,s.out,s.exterior,
    s.interior,s.evenW,?_,?_⟩
  · intro x
    unfold Screen.deform
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr ht.2)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ ht.1)).trans (s.bound x)
  · intro x h hh
    unfold Screen.deform
    linarith [mul_le_mul_of_nonneg_left (s.ia x h hh) (sub_nonneg.mpr ht.2),
      mul_nonneg (mul_nonneg ht.1 s.nonneg) hh]
  · intro x
    rw [Screen.deform,s.evenA]
    rfl
  · obtain ⟨T,h0,hw,ha⟩ := s.skew
    exact ⟨T,h0,hw,fun x => by simp [Screen.deform,ha]⟩

theorem Setup.path (s : Setup k w a M) :
    ∃ U : ℝ → Space → ℝ,
      (∀ t ∈ Icc (0:ℝ) 1, Layer k (U t)) ∧
      (∀ x, ContinuousOn (fun t => U t x) (Icc 0 1)) ∧
      Pinned w a M (U 0) ∧ U 1 = flat 0 := by
  have ex (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : ∃ u, Pinned w (Screen.deform a t) M u :=
    pinned_exists s.nonneg s.cw (s.deform ht).ca s.weight (s.deform ht).bound
  choose! U hU using ex
  refine ⟨U,fun t ht => (s.deform ht).layer (hU t ht),?_,?_,?_⟩
  · intro x t ht
    let d (r : ℝ) := (M+1) * (|t-r| * M)
    have h0 : d t = 0 := by simp [d]
    have hdn (r) : 0 ≤ d r := mul_nonneg (by linarith [s.nonneg]) (mul_nonneg (abs_nonneg _) s.nonneg)
    obtain ⟨K,hk,hK⟩ := s.exterior
    have h' (r y) : |Screen.deform a t y - Screen.deform a r y| ≤ |t-r| * M := by
      unfold Screen.deform
      rw [show (1-t)*a y - (1-r)*a y = (r-t)*a y by ring,abs_mul,abs_sub_comm r t]
      exact mul_le_mul_of_nonneg_left (s.bound y) (abs_nonneg _)
    have c := (hU t ht).1.2.1.continuous
    have hc (b : ℝ → ℝ) (hb : Continuous b) (hz : b t = 0) :
        Tendsto (fun r => U t (shift x (b r))) (𝓝[Icc 0 1] t) (𝓝 (U t x)) := by
      have cont : Continuous (fun r => U t (shift x (b r))) := by unfold shift; fun_prop
      simpa [hz,shift] using cont.continuousWithinAt (x := t) (s := Icc (0:ℝ) 1) |>.tendsto
    have cd : Continuous d := by unfold d; fun_prop
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (hc (fun r => -d r) cd.neg (by simp [h0])) (hc d cd h0) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with r hr
      have hle := slide s.weight s.iw (s.deform hr).ia s.nonneg s.out hk hK (hU t ht) (hU r hr) (hdn r)
        (fun y => mul_le_mul_of_nonneg_left (abs_le.mp (h' r y)).2 (by linarith [s.nonneg])) (shift x (-d r))
      simpa [shift,← add_assoc] using hle
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact slide s.weight s.iw (s.deform ht).ia s.nonneg s.out hk hK (hU r hr) (hU t ht) (hdn r)
        (fun y => mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp (h' r y)).1]) (by linarith [s.nonneg])) x
  · have h := hU 0 (left_mem_Icc.mpr zero_le_one)
    rwa [show Screen.deform a 0 = a by ext; simp [Screen.deform]] at h
  · have h1 := right_mem_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1)
    apply (s.deform h1).unique (hU 1 h1)
    refine ⟨⟨fun x => (q_abs _).le,?_⟩,fun x => ?_⟩
    · have e : (fun x => blend w (Screen.deform a 1) x (flat 0 x)) =
          (fun x => cubic (flat 0 x)) := by
        funext x
        simp [blend,Screen.deform,flat]
        ring
      rw [e]
      exact flat_screened 0
    · unfold flat
      constructor <;> apply q_mono.monotone <;> linarith [s.nonneg]

theorem via_forcing {p : Space} (hp : p 0 = 6)
    (h : ∀ j : ℕ, ∃ (W A : Space → ℝ) (R : ℝ), Setup j W A R ∧
      ∀ U, Pinned W A R U → U p ≤ 1/4) :
    type_of% @DeGiorgi.DeGiorgi_ge_nine := by
  intro n inst hn
  refine from_paths hp ?_ hn
  intro j
  obtain ⟨W,A,R,s,low⟩ := h j
  obtain ⟨U,hU,hc,pin,high⟩ := s.path
  refine ⟨U,hU,hc,(min_le_right _ _).trans (low _ pin),?_⟩
  rw [high]
  simp [sample,flat,hp,axis]
  linarith [q_six]

end Screen


namespace Screen

/-- 在解向下平移时，若它在屏障下方首次接触，差的拉普拉斯量既非负又严格为负。 -/
lemma obstacle_bound {k : ℕ} {w a u B : Space → ℝ} {M : ℝ} {K : Set Space}
    (s : Setup k w a M) (hu : Pinned w a M u) (hK : IsCompact K) (hb : ContDiff ℝ 2 B)
    (hs : ∀ x ∉ K, 1 ≤ B x) (hmin : ∀ x, -1 < B x)
    (hineq : ∀ x, B x < 1 → blend w a x (B x) < 2 * B x - (Δ B) x) :
    ∀ x, u x ≤ B x := by
  let D (t : ℝ) (x : Space) := B x - u (shift x (-t))
  have cu := hu.1.2.1
  have cd : Continuous (fun y : ℝ × Space => D y.1 y.2) := by
    have cb := hb.continuous
    have co := cu.continuous
    unfold D shift
    fun_prop
  have ext (t : ℝ) (x : Space) (hx : x ∉ K) : 0 ≤ D t x :=
    sub_nonneg.mpr ((abs_le.mp (hu.1.1 _)).2.trans (hs x hx))
  suffices h : ∀ x, 0 ≤ D 0 x by
    intro x
    simpa [D,shift] using h x
  refine slide_compact hK D cd 0 ?_ ?_ ?_
  ·
    by_cases non : K.Nonempty
    · obtain ⟨y,hy,hmy⟩ := hK.exists_isMinOn non hb.continuous.continuousOn
      obtain ⟨R,hR⟩ := hK.isBounded.subset_closedBall (0:Space)
      have tl : Tendsto (fun x : ℝ => Real.sqrt 2 * x) atBot atBot :=
        (tendsto_id : Tendsto (fun x : ℝ => x) atBot atBot).const_mul_atBot (by positivity)
      have te := Real.tendsto_exp_atBot.comp tl
      have tq : Tendsto q atBot (𝓝 (-1)) := by
        simpa [Function.comp_def] using! (te.sub_const 1).div (te.add_const 1) (by norm_num)
      obtain ⟨z,hz⟩ := (tq.eventually (gt_mem_nhds (hmin y))).exists
      let t := max 0 (R + M - z)
      refine ⟨t,le_max_left _ _,fun x => ?_⟩
      by_cases hx : x ∈ K
      · refine sub_nonneg.mpr ((hu.2 _).2.trans (le_trans ?_ (hmy hx)))
        have hxr : x 0 ≤ R := by
          have hr := (PiLp.norm_apply_le x 0).trans (mem_closedBall_zero_iff.mp (hR hx))
          exact (le_abs_self _).trans (by simpa using hr)
        unfold flat
        rw [shift_coord]
        exact (q_mono.monotone (by linarith [show R + M - z ≤ t from le_max_right _ _])).trans hz.le
      · exact ext t x hx
    · exact ⟨0,le_rfl,fun x => ext 0 x (fun h => non ⟨x,h⟩)⟩
  · intro t _ h x
    by_cases hx : x ∈ K
    · exact h x hx
    · exact ext t x hx
  · intro t ht hn x _
    by_contra! h
    have hz : D t x = 0 := le_antisymm h (hn x)
    have heq : B x = u (shift x (-t)) := sub_eq_zero.mp hz
    have hm : B x < 1 := heq.trans_lt ((hu.2 _).2.trans_lt (abs_lt.mp (q_abs _)).2)
    let U := fun y => u (shift y (-t))
    have cv : ContDiff ℝ 2 U := cu.comp (contDiff_id.add contDiff_const)
    have hl := laplacian_min (f := B-U) (hb.sub cv) (x := x) (fun y => hz.le.trans (hn y))
    have hshift : (Δ U) x = (Δ u) (shift x (-t)) := by
      simp only [U,shift,laplacian_eq_iteratedFDeriv_stdOrthonormalBasis,iteratedFDeriv_comp_add_right]
    rw [hb.contDiffAt.laplacian_sub cv.contDiffAt,hshift] at hl
    have h1 : shift (shift x (-t)) t = x := by simp [shift]
    have e := s.ia (shift x (-t)) t ht.le
    rw [h1] at e
    have hcomp : shift x (-t) 0 + a (shift x (-t)) ≤ x 0 + a x := by
      rw [shift_coord]
      apply le_of_mul_le_mul_left _ (show 0 < M+1 by linarith [s.nonneg])
      linarith
    have he : blend w a (shift x (-t)) (u (shift x (-t))) ≤ blend w a x (B x) := by
      rw [← heq]
      unfold blend
      rw [s.iw x (-t)]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (cubic_order (q_abs _).le (q_abs _).le (q_mono.monotone hcomp)) (s.weight x).1)
    linarith [hu.1.2.2.2 (shift x (-t)),hineq x hm]
end Screen


namespace Screen

/-- 固定同一个采样点。外部权重在不断扩大的球上消失，屏障只需在低于 1 的区域满足严格不等式。 -/
def Barriers : Prop :=
  ∃ p : Space, p 0 = 6 ∧ ∀ j : ℕ,
    ∃ (w a : Space → ℝ) (M : ℝ) (B : Space → ℝ) (K : Set Space),
      Setup j w a M ∧ IsCompact K ∧ ContDiff ℝ 2 B ∧
      (∀ x ∉ K, 1 ≤ B x) ∧ (∀ x, -1 < B x) ∧
      (∀ x, B x < 1 → blend w a x (B x) < 2 * B x - (Δ B) x) ∧ B p ≤ 1/4

theorem of_barriers (h : Barriers) : type_of% @DeGiorgi.DeGiorgi_ge_nine := by
  obtain ⟨p,hp,h⟩ := h
  intro n inst hn
  refine via_forcing hp ?_ hn
  intro j
  obtain ⟨w,a,M,B,K,s,hK,hb,hs,hmin,hineq,hp'⟩ := h j
  exact ⟨w,a,M,s,fun _ hu => (obstacle_bound s hu hK hb hs hmin hineq p).trans hp'⟩

end Screen

namespace Correction
open Screen Real MeasureTheory

def Slow (f : ℝ → ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∃ C : ℝ, 0 < C ∧ ∀ t, |f t| ≤ C * exp (δ * |t|)

variable {f g : ℝ → ℝ}

lemma slow_bound {C : ℝ} (h : ∀ x, |f x| ≤ C) : Slow f := by
  intro δ hδ _
  refine ⟨|C|+1,by positivity,fun t => ?_⟩
  have he : 1 ≤ exp (δ*|t|) := Real.one_le_exp_iff.mpr (by positivity)
  nlinarith [h t,le_abs_self C,mul_nonneg (abs_nonneg C) (sub_nonneg.mpr he)]

lemma slow_const (c : ℝ) : Slow (fun _ => c) := slow_bound (C := |c|) fun _ => le_rfl
lemma slow_q : Slow q := slow_bound (C := 1) (fun t => (q_abs t).le)

lemma slow_id : Slow (fun t => t) := by
  intro δ hd _
  refine ⟨δ⁻¹,by positivity,fun t => ?_⟩
  rw [le_inv_mul_iff₀ hd]
  linarith [Real.add_one_le_exp (δ * |t|)]

lemma Slow.add (hf : Slow f) (hg : Slow g) : Slow (fun t => f t + g t) := by
  intro δ hd h1
  obtain ⟨A,hA,ha⟩ := hf δ hd h1
  obtain ⟨B,hB,hb⟩ := hg δ hd h1
  refine ⟨A+B,by positivity,fun t => ?_⟩
  rw [add_mul]
  exact (abs_add_le ..).trans (add_le_add (ha t) (hb t))

lemma Slow.mul (hf : Slow f) (hg : Slow g) : Slow (fun t => f t * g t) := by
  intro δ hd h1
  obtain ⟨A,hA,ha⟩ := hf (δ/2) (by linarith) (by linarith)
  obtain ⟨B,hB,hb⟩ := hg (δ/2) (by linarith) (by linarith)
  refine ⟨A*B,by positivity,fun t => ?_⟩
  rw [abs_mul]
  refine (mul_le_mul (ha t) (hb t) (abs_nonneg _) (by positivity)).trans_eq ?_
  rw [mul_mul_mul_comm,← Real.exp_add]
  congr 2
  ring

lemma Slow.neg (hf : Slow f) : Slow (fun t => -f t) := by
  simpa only [neg_one_mul] using (slow_const (-1)).mul hf

lemma Slow.sub (hf : Slow f) (hg : Slow g) : Slow (fun t => f t - g t) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

lemma Slow.sq (hf : Slow f) : Slow (fun t => f t ^ 2) := by simpa only [pow_two] using hf.mul hf

def ρ (x : ℝ) := 1 - q x ^ 2

lemma ρ_pos (x : ℝ) : 0 < ρ x := by unfold ρ; nlinarith [abs_lt.mp (q_abs x)]
lemma ρ_le (x : ℝ) : ρ x ≤ 1 := sub_le_self _ (sq_nonneg _)
lemma ρ_even (x : ℝ) : ρ (-x) = ρ x := by simp [ρ,q_neg]
lemma ρ_d (x : ℝ) : HasDerivAt ρ (-√2 * q x * ρ x) x := by
  apply (((q_d x).pow 2).const_sub 1).congr_deriv
  unfold ρ
  ring
lemma ρ_cont : Continuous ρ := continuous_iff_continuousAt.2 fun x => (ρ_d x).continuousAt
lemma slow_ρ : Slow ρ := (slow_const 1).sub slow_q.sq

lemma exp_ρ (x : ℝ) (hx : 0 ≤ x) : 1 ≤ ρ x * exp (√2*x) ∧ ρ x * exp (√2*x) ≤ 4 := by
  have h : 1 ≤ exp (√2*x) := Real.one_le_exp_iff.mpr (by positivity)
  unfold ρ q
  generalize exp (√2*x) = u at *
  have hu : 0 < u+1 := by linarith
  constructor <;> field_simp <;> nlinarith

def prim (f : ℝ → ℝ) (x : ℝ) := ∫ t in (0:ℝ)..x, f t

lemma prim_d (hf : Continuous f) (x : ℝ) : HasDerivAt (prim f) (f x) x :=
  (hf.integral_hasStrictDerivAt 0 x).hasDerivAt

lemma prim_neg (f : ℝ → ℝ) (x) : prim f (-x) = -prim (fun t => f (-t)) x := by
  simp only [prim,intervalIntegral.integral_comp_neg,neg_zero,intervalIntegral.integral_symm (-x) 0]

lemma prim_slow (hf : Continuous f) (hs : Slow f) : Slow (prim f) := by
  have aux (δ : ℝ) (hd : 0 < δ) (h1 : δ ≤ 1) := hs (δ/2) (by positivity) (by linarith)
  intro δ hd h1
  obtain ⟨A,hA,ha⟩ := aux δ hd h1
  obtain ⟨B,hB,hb⟩ := slow_id (δ/2) (by positivity) (by linarith)
  refine ⟨A*B,by positivity,fun t => ?_⟩
  have hc : Continuous (prim f) := continuous_iff_continuousAt.mpr (fun x => (prim_d hf x).continuousAt)
  have eq : ∃ c, |c| ≤ |t| ∧ prim f t = f c * t := by
    have hz : prim f 0 = 0 := by simp [prim]
    rcases lt_trichotomy t 0 with h | h | h
    · obtain ⟨c,⟨l,r⟩,e⟩ := exists_hasDerivAt_eq_slope _ f h hc.continuousOn
        (fun x _ => prim_d hf x)
      rw [hz,eq_div_iff (by linarith : (0:ℝ)-t ≠ 0)] at e
      exact ⟨c, by rw [abs_of_neg r,abs_of_neg h];linarith, by linarith⟩
    · exact ⟨t,le_rfl,by rw [h,hz,mul_zero]⟩
    · obtain ⟨c,⟨l,r⟩,e⟩ := exists_hasDerivAt_eq_slope _ f h hc.continuousOn
        (fun x _ => prim_d hf x)
      rw [hz,eq_div_iff (by linarith : t-(0:ℝ) ≠ 0)] at e
      exact ⟨c, by rw [abs_of_pos l,abs_of_pos h];linarith, by linarith⟩
  obtain ⟨c,hc',he⟩ := eq
  rw [he,abs_mul]
  have le : |f c| ≤ A * exp (δ/2 * |t|) := by
    refine (ha c).trans ?_
    gcongr
  refine (mul_le_mul le (hb t) (abs_nonneg _) (by positivity)).trans_eq ?_
  rw [mul_mul_mul_comm,← Real.exp_add]
  congr 2
  ring

end Correction


namespace Correction
open Screen Real MeasureTheory

def limLow (f : ℝ → ℝ) := sSup {a : ℝ | ∀ᶠ t : ℝ in atTop, a ≤ f t}

lemma limLow_mem (f : ℝ → ℝ) {a b : ℝ} (h : ∀ᶠ t in atTop, a ≤ f t ∧ f t ≤ b) :
    a ≤ limLow f ∧ limLow f ≤ b := by
  let S := {y : ℝ | ∀ᶠ t in atTop, y ≤ f t}
  have ha : a ∈ S := h.mono fun _ e => e.1
  have hb : b ∈ upperBounds S := by
    intro y hy
    obtain ⟨t,ht,ht'⟩ := (h.and (show ∀ᶠ t in atTop, y ≤ f t from hy)).exists
    exact ht'.trans ht.2
  exact ⟨le_csSup ⟨b,hb⟩ ha,csSup_le ⟨a,ha⟩ hb⟩

lemma decay_prim {g : ℝ → ℝ} (hg : Continuous g) {D c : ℝ} (hD : 0 < D)
    (hc : c ≤ -1) (he : ∀ t : ℝ, 0 ≤ t → |g t| ≤ D * exp (c*t)) {x : ℝ} (hx : 0 ≤ x) :
    |prim g x - limLow (prim g)| ≤ D * exp (c*x) := by
  let R := fun t => D * exp (c*t)
  have dr (t : ℝ) : HasDerivAt R (c * R t) t := by
    apply ((((hasDerivAt_id' t).const_mul c).exp).const_mul D).congr_deriv
    unfold R
    ring
  have aux (t : ℝ) (ht : 0 ≤ t) : g t + c * R t ≤ 0 ∧ 0 ≤ g t - c * R t := by
    have h : c * R t ≤ -R t := by
      nlinarith only [mul_le_mul_of_nonneg_right hc (show 0 ≤ R t by unfold R; positivity)]
    have h' : |g t| ≤ R t := he t ht
    constructor <;> linarith [abs_le.mp h']
  have bound : ∀ᶠ t : ℝ in atTop, prim g x - R x ≤ prim g t ∧ prim g t ≤ prim g x + R x := by
    filter_upwards [eventually_gt_atTop x] with t ht
    have pp : 0 < R t := by unfold R; positivity
    have down (y) := (prim_d hg y).add (dr y)
    have up (y) := (prim_d hg y).sub (dr y)
    obtain ⟨z,hz,eq⟩ := exists_hasDerivAt_eq_slope _ (fun y => g y + c * R y) ht
      (continuous_iff_continuousAt.mpr (fun y => (down y).continuousAt)).continuousOn
      (fun y _ => down y)
    obtain ⟨w,hw,ew⟩ := exists_hasDerivAt_eq_slope _ (fun y => g y - c * R y) ht
      (continuous_iff_continuousAt.mpr (fun y => (up y).continuousAt)).continuousOn
      (fun y _ => up y)
    rw [eq_div_iff (sub_pos.mpr ht).ne'] at eq ew
    simp only [Pi.add_apply, Pi.sub_apply] at eq ew
    exact ⟨by linarith [mul_nonneg (aux w (hx.trans hw.1.le)).2 (sub_pos.mpr ht).le],
      by linarith [mul_nonpos_of_nonpos_of_nonneg (aux z (hx.trans hz.1.le)).1 (sub_pos.mpr ht).le]⟩
  have hh := limLow_mem (prim g) bound
  change |prim g x - _| ≤ R x
  rw [abs_le]
  constructor <;> linarith

def integralFactor (f : ℝ → ℝ) (x : ℝ) := ρ x ^ 2 * f x

def ratio (f : ℝ → ℝ) (x : ℝ) :=
  (prim (integralFactor f) x - limLow (prim (integralFactor f))) / ρ x ^ 2

variable {f : ℝ → ℝ}

lemma ratio_even (ho : ∀ t, f (-t) = -f t) (x) : ratio f (-x) = ratio f x := by
  have h : (fun t => integralFactor f (-t)) = fun t => -integralFactor f t := by
    funext t
    simp [integralFactor,ρ_even,ho]
  unfold ratio
  rw [ρ_even,prim_neg,h]
  simp [prim]

lemma ratio_slow (hf : Continuous f) (hs : Slow f) (ho : ∀ t, f (-t) = -f t) :
    Slow (ratio f) := by
  intro δ hd h1
  obtain ⟨D,hD,h⟩ := hs δ hd h1
  have hc : δ-2*√2 ≤ -1 := by
    nlinarith [Real.sqrt_nonneg 2,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have bound (t : ℝ) (ht : 0 ≤ t) :
      |integralFactor f t| ≤ (16*D) * exp ((δ-2*√2)*t) := by
    have hu := (exp_ρ t ht).2
    have hv := h t
    rw [abs_of_nonneg ht] at hv
    unfold integralFactor
    rw [abs_mul, abs_of_nonneg (sq_nonneg _),sub_mul, Real.exp_sub,
      show 2*√2*t = √2*t + √2*t by ring, Real.exp_add,← pow_two,← mul_div_assoc,
      le_div_iff₀ (by positivity)]
    have hp : (ρ t * exp (√2*t)) ^ 2 ≤ 16 := by
      nlinarith [mul_pos (ρ_pos t) (Real.exp_pos (√2*t))]
    linarith only [mul_le_mul hp hv (abs_nonneg _) (by norm_num)]
  refine ⟨16*D,by positivity,fun x => ?_⟩
  suffices h : ∀ t, 0 ≤ t → |ratio f t| ≤ 16*D * exp (δ*t) by
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]; exact h x hx
    · rw [abs_of_nonpos hx]
      simpa only [ratio_even ho x] using h (-x) (neg_nonneg.mpr hx)
  intro t ht
  have h' := decay_prim (g := integralFactor f) ((ρ_cont.pow 2).mul hf) (by positivity) hc bound ht
  unfold ratio
  rw [abs_div,abs_of_nonneg (sq_nonneg (ρ t)),div_le_iff₀ (pow_pos (ρ_pos t) _)]
  refine h'.trans ?_
  rw [sub_mul,Real.exp_sub,show 2*√2*t = √2*t + √2*t by ring,Real.exp_add,← pow_two,
    ← mul_div_assoc,div_le_iff₀ (by positivity)]
  have hp : 1 ≤ (ρ t * exp (√2*t)) ^ 2 := by nlinarith [(exp_ρ t ht).1]
  linarith only [mul_le_mul_of_nonneg_left hp (show 0 ≤ 16*D*exp (δ*t) by positivity)]

lemma ratio_d (hf : Continuous f) (x : ℝ) :
    HasDerivAt (ratio f) (f x + 2*√2*q x * ratio f x) x := by
  have ha := prim_d (f := integralFactor f) ((ρ_cont.pow 2).mul hf) x
  apply ((ha.sub_const (limLow (prim (integralFactor f)))).div
    ((ρ_d x).pow 2) (pow_pos (ρ_pos _) _).ne').congr_deriv
  unfold ratio
  have hx := (ρ_pos x).ne'
  simp only [integralFactor,Pi.pow_apply]
  field_simp
  ring

end Correction


namespace Correction
open Screen Real

structure Profile where
  h : ℝ → ℝ
  d : ℝ → ℝ
  dd : ℝ → ℝ
  ch : Continuous h
  cd : Continuous d
  cdd : Continuous dd
  sh : Slow h
  sd : Slow d
  sdd : Slow dd
  oh : ∀ t, h (-t) = -h t
  od : ∀ t, d (-t) = d t
  odd : ∀ t, dd (-t) = -dd t
  dh : ∀ t, HasDerivAt (fun x => ρ x * h x) (ρ t * d t) t
  d2 : ∀ t, HasDerivAt (fun x => ρ x * d x) (ρ t * dd t) t

theorem correct (f : ℝ → ℝ) (hf : Continuous f) (hs : Slow f) (ho : ∀ t, f (-t) = -f t) :
    ∃ P : Profile, ∀ t, P.dd t + (1 - 3*q t ^ 2) * P.h t = f t := by
  let H := prim (ratio f)
  let D := fun t => ratio f t - √2 * q t * H t
  let E := fun t => f t - (1 - 3*q t ^ 2) * H t
  have cr : Continuous (ratio f) :=
    continuous_iff_continuousAt.mpr fun t => (ratio_d hf t).continuousAt
  have dh (t) : HasDerivAt H (ratio f t) t := prim_d cr t
  have ch : Continuous H := continuous_iff_continuousAt.mpr fun t => (dh t).continuousAt
  have cq := q_smooth.continuous
  have sr := ratio_slow hf hs ho
  have sh : Slow H := prim_slow cr sr
  have oh (t) : H (-t) = -H t := by
    unfold H
    rw [prim_neg,show (fun t => ratio f (-t)) = ratio f from funext (ratio_even ho)]
  have od (t) : D (-t) = D t := by simp [D,ratio_even ho,q_neg,oh]
  have oe (t) : E (-t) = -E t := by
    simp only [E,ho,q_neg,oh]
    ring
  have d1 (t) : HasDerivAt (fun x => ρ x * H x) (ρ t * D t) t := by
    apply ((ρ_d t).mul (dh t)).congr_deriv
    unfold D
    ring
  have d2 (t) : HasDerivAt (fun x => ρ x * D x) (ρ t * E t) t := by
    have h := (ratio_d hf t).sub (((q_d t).const_mul (√2)).mul (dh t))
    apply ((ρ_d t).mul h).congr_deriv
    simp only [Pi.sub_apply, Pi.mul_apply, E, ρ]
    ring_nf
    norm_num [Real.sq_sqrt]
    ring
  refine ⟨⟨H,D,E,ch,?_,?_,sh,?_,?_,oh,od,oe,d1,d2⟩,?_⟩
  · unfold D; fun_prop
  · unfold E; fun_prop
  · exact sr.sub (((slow_const _).mul slow_q).mul sh)
  · exact hs.sub (((slow_const _).sub ((slow_const _).mul slow_q.sq)).mul sh)
  · intro t
    change E t + _ * H t = f t
    unfold E
    ring

def J1 (t : ℝ) := 3*t^2*(-q t) + 9*t*(√2/2)
def J2 (P : Profile) (t : ℝ) :=
  3*t^2*P.dd t + 13*t*P.d t + 8*P.h t + 3*q t*ρ t*(P.h t)^2

theorem profiles :
    ∃ P Q : Profile,
      (∀ t, P.dd t + (1 - 3*q t ^ 2) * P.h t = J1 t) ∧
      (∀ t, Q.dd t + (1 - 3*q t ^ 2) * Q.h t = J2 P t) := by
  have cq := q_smooth.continuous
  have c1 : Continuous J1 := by unfold J1; fun_prop
  have s1 : Slow J1 := (((slow_const 3).mul slow_id.sq).mul slow_q.neg).add
    (((slow_const 9).mul slow_id).mul (slow_const _))
  obtain ⟨P,hP⟩ := correct J1 c1 s1 (fun t => by simp only [J1,q_neg]; ring)
  have c2 : Continuous (J2 P) := by
    have a := P.ch
    have b := P.cd
    have c := P.cdd
    have d := ρ_cont
    unfold J2
    fun_prop
  have s2 : Slow (J2 P) := (((((slow_const 3).mul slow_id.sq).mul P.sdd).add
    (((slow_const 13).mul slow_id).mul P.sd)).add ((slow_const 8).mul P.sh)).add
    ((((slow_const 3).mul slow_q).mul slow_ρ).mul P.sh.sq)
  obtain ⟨Q,hQ⟩ := correct _ c2 s2 (fun t => by
    simp only [J2,P.odd,P.od,P.oh,q_neg,ρ_even]
    ring)
  exact ⟨P,Q,hP,hQ⟩

end Correction


namespace Residual
open Correction Screen Real

variable {X : Type} {T f g : X → ℝ}
def Controlled (T f : X → ℝ) : Prop := ∃ h, Slow h ∧ ∀ x, |f x| ≤ h (T x)

lemma ctrl_const (T : X → ℝ) (c : ℝ) : Controlled T (fun _ => c) :=
  ⟨fun _ => |c|,slow_const _,fun _ => le_rfl⟩
lemma ctrl_bounded {M : ℝ} (h : ∀ x, |f x| ≤ M) : Controlled T f :=
  ⟨fun _ => M,slow_const _,h⟩
lemma ctrl_slow {p : ℝ → ℝ} (T : X → ℝ) (h : Slow p) :
    Controlled T (fun x => p (T x)) :=
  ⟨fun t => |p t|,fun δ hd hh => by simpa only [abs_abs] using h δ hd hh,fun x => le_rfl⟩
lemma Controlled.mul (a : Controlled T f) (b : Controlled T g) :
    Controlled T (fun x => f x * g x) := by
  obtain ⟨u,hu,h⟩ := a
  obtain ⟨v,hv,k⟩ := b
  refine ⟨_,hu.mul hv,fun x => ?_⟩
  rw [abs_mul]
  exact mul_le_mul (h x) (k x) (abs_nonneg _) ((abs_nonneg _).trans (h x))
lemma Controlled.add (a : Controlled T f) (b : Controlled T g) :
    Controlled T (fun x => f x + g x) := by
  obtain ⟨u,hu,h⟩ := a
  obtain ⟨v,hv,k⟩ := b
  exact ⟨_,hu.add hv,fun x => (abs_add_le ..).trans (add_le_add (h x) (k x))⟩
lemma Controlled.neg (a : Controlled T f) : Controlled T (fun x => -f x) := by
  simpa only [neg_one_mul] using (ctrl_const T (-1)).mul a
lemma Controlled.sub (a : Controlled T f) (b : Controlled T g) :
    Controlled T (fun x => f x - g x) := by simpa only [sub_eq_add_neg] using a.add b.neg
lemma Controlled.pow (a : Controlled T f) (n : ℕ) : Controlled T (fun x => f x ^ n) := by
  induction n with
  | zero => simpa using ctrl_const T 1
  | succ n ih => simpa only [pow_succ] using ih.mul a

lemma Controlled.weight (a : Controlled T f) :
    ∃ C : ℝ, 0 < C ∧ ∀ x, ρ (T x) * |f x| ≤ C := by
  obtain ⟨u,hu,h⟩ := a
  obtain ⟨C,hC,hc⟩ := hu 1 zero_lt_one le_rfl
  refine ⟨4*C,by positivity,fun x => ?_⟩
  have he : ρ (T x) * exp (√2*|T x|) ≤ 4 := by
    have h := (exp_ρ _ (abs_nonneg (T x))).2
    rcases le_total 0 (T x) with hp | hp
    · simpa [abs_of_nonneg hp] using h
    · rwa [abs_of_nonpos hp, ρ_even, ← abs_of_nonpos hp] at h
  have hx : |f x| ≤ C * exp (√2*|T x|) := by
    refine (h x).trans ((le_abs_self _).trans ((hc _).trans ?_))
    have hs : (1:ℝ) ≤ √2 := by nlinarith [Real.sqrt_nonneg 2,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hs (abs_nonneg _))) hC.le
  linarith only [mul_le_mul_of_nonneg_left hx (ρ_pos (T x)).le,
    mul_le_mul_of_nonneg_right he hC.le]

def val (P Q : Profile) (r t : ℝ) :=
  q t + ρ t * (r^2*P.h t + r^4*Q.h t) + r^5

def jet (P Q : Profile) (r t b c g l m : ℝ) :=
  ρ t * (-q t+r^2*P.dd t+r^4*Q.dd t) * (1-3*r^2*t^2+b*r^2*t^2*g) +
  ρ t * (√2/2+r^2*P.d t+r^4*Q.d t) * (-b*r*c-9*r^2*t+b*r^2*t*l) -
  4*r^3*ρ t*P.d t*(r*t+b*m) - 8*r^5*ρ t*Q.d t*(r*t+b*m) -
  8*r^4*ρ t*P.h t - 8*r^6*ρ t*Q.h t - 5*r^7

def U (P Q : Profile) (r t c g l m : ℝ) :=
  t^2*g*(-q t + r^2*P.dd t + r^4*Q.dd t) + t*l*(√2/2+r^2*P.d t+r^4*Q.d t) -
  r*c*(P.d t+r^2*Q.d t) - 4*r*m*(P.d t+2*r^2*Q.d t)

def W (P Q : Profile) (r t : ℝ) :=
  let Y := P.h t + r^2 * Q.h t
  (-3)*t^2*Q.dd t - 17*t*Q.d t - 8*Q.h t -
  3*q t*ρ t*(2*P.h t*Q.h t+r^2*Q.h t^2) - 6*q t*r*Y -
  ρ t^2*Y^3 - 3*r^3*ρ t*Y^2 - 3*r^6*Y

set_option maxHeartbeats 1200000 in
theorem residual (P Q : Profile) (r t b c g l m : ℝ)
    (ep : P.dd t + (1 - 3*q t ^ 2) * P.h t = J1 t)
    (eq : Q.dd t + (1 - 3*q t ^ 2) * Q.h t = J2 P t) :
    jet P Q r t b c g l m + val P Q r t - val P Q r t ^ 3 =
    -b*r*ρ t*c*(√2/2) + b*r^2*ρ t*U P Q r t c g l m + r^6*ρ t*W P Q r t +
    r^5*(-2+3*ρ t)-5*r^7-3*q t*r^10-r^15 := by
  have he : 1 - q t ^ 2 = ρ t := rfl
  unfold J1 at ep
  unfold J2 at eq
  dsimp only [jet,val,U,W]
  linear_combination r^2*ρ t*ep + r^4*ρ t*eq + (q t+3*r^5)*he

structure Params (M : ℝ) where
  r : ℝ
  t : ℝ
  c : ℝ
  g : ℝ
  l : ℝ
  m : ℝ
  hr : |r| ≤ 1
  hc : |c| ≤ M
  hg : |g| ≤ M
  hl : |l| ≤ M
  hm : |m| ≤ M

set_option maxHeartbeats 400000 in
theorem controlled (P Q : Profile) (M : ℝ) :
    Controlled (Params.t (M := M)) (fun x => U P Q x.r x.t x.c x.g x.l x.m) ∧
    Controlled (Params.t (M := M)) (fun x => W P Q x.r x.t) := by
  let t := Params.t (M := M)
  have a : Controlled t Params.r := ctrl_bounded Params.hr
  have b : Controlled t Params.c := ctrl_bounded Params.hc
  have c : Controlled t Params.g := ctrl_bounded Params.hg
  have d : Controlled t Params.l := ctrl_bounded Params.hl
  have e : Controlled t Params.m := ctrl_bounded Params.hm
  have y := ctrl_slow t slow_id
  have z := ctrl_slow t slow_q
  have v := ctrl_slow t slow_ρ
  have h1 := ctrl_slow t P.sh
  have h2 := ctrl_slow t P.sd
  have h3 := ctrl_slow t P.sdd
  have h4 := ctrl_slow t Q.sh
  have h5 := ctrl_slow t Q.sd
  have h6 := ctrl_slow t Q.sdd
  have Y := h1.add ((a.pow 2).mul h4)
  have E := (z.neg.add ((a.pow 2).mul h3)).add ((a.pow 4).mul h6)
  have F := ((ctrl_const t (√2/2)).add ((a.pow 2).mul h2)).add ((a.pow 4).mul h5)
  have G := h2.add ((a.pow 2).mul h5)
  have I := h2.add (((ctrl_const t 2).mul (a.pow 2)).mul h5)
  constructor
  · exact (((((y.pow 2).mul c).mul E).add ((y.mul d).mul F)).sub ((a.mul b).mul G)).sub
      ((((ctrl_const t 4).mul a).mul e).mul I)
  · have h := (((ctrl_const t (-3)).mul (y.pow 2)).mul h6).sub (((ctrl_const t 17).mul y).mul h5)
    have k := (((ctrl_const t 2).mul h1).mul h4).add ((a.pow 2).mul (h4.pow 2))
    have h := (h.sub ((ctrl_const t 8).mul h4)).sub ((((ctrl_const t 3).mul z).mul v).mul k)
    have h := h.sub ((((ctrl_const t 6).mul z).mul a).mul Y)
    have h := h.sub ((v.pow 2).mul (Y.pow 3))
    have h := h.sub ((((ctrl_const t 3).mul (a.pow 3)).mul v).mul (Y.pow 2))
    exact h.sub (((ctrl_const t 3).mul (a.pow 6)).mul Y)
end Residual


namespace Residual
open Correction Screen Real

lemma absorb {r b k D p u : ℝ} (hr : 0 < r) (hb : 0 ≤ b) (hb' : b ≤ 2)
    (hk : 0 < k) (hp : 0 < p) (hD : 0 < D) (h : p * |u|^5 ≤ D) :
    b*r^2*p*u ≤ b*r*p*k + (2*D/k^4)*r^6 := by
  by_cases he : r*u ≤ k
  · linarith only [mul_le_mul_of_nonneg_left he (show 0 ≤ b*r*p by positivity),
      show 0 ≤ 2*D/k^4*r^6 by positivity]
  have hh : k^4 ≤ (r*|u|)^4 :=
    pow_le_pow_left₀ hk.le ((le_of_not_ge he).trans (mul_le_mul_of_nonneg_left (le_abs_self _) hr.le)) _
  have hu : p * u * k^4 ≤ D * r^4 := by
    calc
      _ ≤ p * |u| * (r*|u|)^4 := by gcongr; exact le_abs_self _
      _ = p * |u|^5 * r^4 := by ring
      _ ≤ D * r^4 := by gcongr
  have h1 : b*r^2*p*u ≤ 2*D/k^4*r^6 := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hu (show 0 ≤ b*r^2 by positivity),
      mul_le_mul_of_nonneg_right hb' (show 0 ≤ D*r^6 by positivity)]
  exact h1.trans (le_add_of_nonneg_left (by positivity))

theorem negative (P Q : Profile) (ep : ∀ t, P.dd t + (1 - 3*q t ^ 2) * P.h t = J1 t)
    (eq : ∀ t, Q.dd t + (1 - 3*q t ^ 2) * Q.h t = J2 P t) {M : ℝ} (hM : 1 ≤ M) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ r t b c g l m : ℝ,
      0 < r → K*r ≤ 1 → K*r^4 ≤ b → b ≤ 2 →
      1/M ≤ c → c ≤ M → |g| ≤ M → |l| ≤ M → |m| ≤ M →
      jet P Q r t b c g l m + val P Q r t - val P Q r t ^ 3 < 0 := by
  obtain ⟨hU,hW⟩ := controlled P Q M
  obtain ⟨D,hD,h⟩ := (hU.pow 5).weight
  obtain ⟨E,hE,e⟩ := hW.weight
  have hM' : 0 < M := by linarith
  let k := (1/M)*(√2/2)/2
  have hk : 0 < k := by unfold k; positivity
  let K := 2*D/k^4 + E + 3 + 3/k
  have h1 : 1 ≤ K := by
    unfold K
    linarith [show 0 < 2*D/k^4 by positivity,show 0 < 3/k by positivity]
  refine ⟨K,h1,fun r t b c g l m hr hr' hb hb' hc hc' hg hl hm => ?_⟩
  have hr1 : r ≤ 1 := by nlinarith
  have hb0 : 0 ≤ b := le_trans (mul_nonneg (by linarith) (by positivity)) hb
  have hp := ρ_pos t
  have hc0 : 0 < c := lt_of_lt_of_le (by positivity) hc
  let x : Params M := ⟨r,t,c,g,l,m,by rwa [abs_of_pos hr],by rwa [abs_of_pos hc0],hg,hl,hm⟩
  have hu := absorb (u := U P Q r t c g l m) hr hb0 hb' hk hp hD (by
    simpa only [abs_pow] using h x)
  have hw : ρ t * W P Q r t ≤ E :=
    (mul_le_mul_of_nonneg_left (le_abs_self _) hp.le).trans (e x)
  have hk1 : 2*k ≤ c*(√2/2) := by
    unfold k
    linarith only [mul_le_mul_of_nonneg_right hc (show 0 ≤ √2/2 by positivity)]
  have hk2 : 3/k ≤ K := by unfold K; linarith [show 0 < 2*D/k^4 by positivity]
  have hk3 : 3*r^4 ≤ b*k := by
    rw [← div_le_iff₀ hk]
    linarith only [mul_le_mul_of_nonneg_right hk2 (show 0 ≤ r^4 by positivity),hb,
      show (3/k)*r^4 = 3*r^4/k by ring]
  have he : (2*D/k^4+E+3)*r^6 ≤ r^5 := by
    have h : (2*D/k^4+E+3)*r ≤ 1 := by
      unfold K at hr'
      linarith only [hr',show 0 ≤ 3/k*r by positivity]
    linarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ r^5 by positivity)]
  have ht : -3*q t*r^10 ≤ 3*r^6 := by
    have hq : -3*q t ≤ 3 := by linarith [(abs_lt.mp (q_abs t)).1]
    exact (mul_le_mul_of_nonneg_right hq (by positivity)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr.le hr1 (by decide : 6 ≤ 10)) (by norm_num))
  rw [residual P Q r t b c g l m (ep t) (eq t)]
  linarith only [hu,he,ht,mul_le_mul_of_nonneg_left hw (show 0 ≤ r^6 by positivity),
    mul_le_mul_of_nonneg_left hk1 (show 0 ≤ b*r*ρ t by positivity),
    mul_le_mul_of_nonneg_left hk3 (show 0 ≤ r*ρ t by positivity),
    show 0 < r^5 by positivity,show 0 < r^7 by positivity,show 0 < r^15 by positivity]

end Residual


namespace Residual
open Correction Screen Real

def core (P Q : Profile) (r t : ℝ) := q t + ρ t * (r^2*P.h t + r^4*Q.h t)
def speed (P Q : Profile) (r t : ℝ) := ρ t*(√2/2 + r^2*P.d t + r^4*Q.d t)

lemma core_neg (P Q : Profile) (r t : ℝ) : core P Q r (-t) = -core P Q r t := by
  simp only [core,ρ_even,q_neg,P.oh,Q.oh]
  ring

lemma core_d (P Q : Profile) (r t : ℝ) : HasDerivAt (core P Q r) (speed P Q r t) t := by
  have eq : core P Q r = fun x => q x + (r^2*(ρ x*P.h x) + r^4*(ρ x*Q.h x)) := by
    funext x
    unfold core
    ring
  rw [eq]
  apply ((q_d t).add (((P.dh t).const_mul (r^2)).add ((Q.dh t).const_mul (r^4)))).congr_deriv
  unfold speed ρ
  ring

lemma core_cont (P Q : Profile) (r) : Continuous (core P Q r) :=
  continuous_iff_continuousAt.mpr (fun x => (core_d P Q r x).continuousAt)

lemma slow_control {p : ℝ → ℝ} (h : Slow p) :
    ∃ C : ℝ, 0 < C ∧ ∀ r t : ℝ, 0 < r → r ≤ 1 →
      r^2*ρ t*|p t| ≤ ρ t/4 + C*r^8 := by
  obtain ⟨C,hC,hc⟩ := ((ctrl_slow id h).pow 4).weight
  refine ⟨64*C,by positivity,fun r t hr _ => ?_⟩
  have hρ := ρ_pos t
  by_cases hh : r^2 * |p t| ≤ 1/4
  · linarith only [mul_le_mul_of_nonneg_left hh hρ.le,show 0 < C*r^8 by positivity]
  have ha : (1/4:ℝ)^3 ≤ (r^2 * |p t|)^3 :=
    pow_le_pow_left₀ (by norm_num) (le_of_not_ge hh) 3
  have hb : ρ t * |p t|^4 ≤ C := by simpa only [id_eq,abs_pow] using hc t
  linarith only [mul_le_mul_of_nonneg_right ha (show 0 ≤ r^2*ρ t*|p t| by positivity),
    mul_le_mul_of_nonneg_left hb (show 0 ≤ r^8 by positivity),hρ]

lemma slow_control_pair {p y : ℝ → ℝ} (hp : Slow p) (hy : Slow y) :
    ∃ C : ℝ, 0 < C ∧ ∀ r t : ℝ, 0 < r → r ≤ 1 →
      |ρ t * (r^2*p t + r^4*y t)| ≤ ρ t/2 + C*r^8 := by
  obtain ⟨A,hA,a⟩ := slow_control hp
  obtain ⟨B,hB,b⟩ := slow_control hy
  refine ⟨A+B,by positivity,fun r t hr hr' => ?_⟩
  have hρ := ρ_pos t
  rw [abs_mul,abs_of_pos hρ]
  refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) hρ.le).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos (by positivity : 0 < r^2),abs_of_pos (by positivity : 0 < r^4)]
  have hle := pow_le_pow_of_le_one hr.le hr' (show 2 ≤ 4 by decide)
  linarith only [a r t hr hr',b r t hr hr',
    mul_le_mul_of_nonneg_right hle (show 0 ≤ ρ t*|y t| by positivity)]

theorem estimates (P Q : Profile) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ r t : ℝ, 0 < r → r ≤ 1 →
      |core P Q r t| ≤ 1 + D*r^8 ∧ -D*r^8 ≤ speed P Q r t ∧
      (0 ≤ t → (1-core P Q r t)*t^6 ≤ D) ∧
      (t ≤ 0 → (1+core P Q r t)*t^6 ≤ D) := by
  obtain ⟨A,hA,h⟩ := slow_control_pair P.sh Q.sh
  obtain ⟨B,hB,h'⟩ := slow_control_pair P.sd Q.sd
  obtain ⟨C,hC,hc⟩ := ((ctrl_slow id slow_id).pow 6).weight
  obtain ⟨D,hD,hd⟩ := ((ctrl_slow id P.sh).mul ((ctrl_slow id slow_id).pow 6)).weight
  obtain ⟨E,hE,he⟩ := ((ctrl_slow id Q.sh).mul ((ctrl_slow id slow_id).pow 6)).weight
  let L := 1 + A+B+C+D+E
  have tail (r t : ℝ) (hr : 0 < r) (hr' : r ≤ 1) (ht : 0 ≤ t) :
      (1-core P Q r t)*t^6 ≤ L := by
    have hρ := ρ_pos t
    have hx : 0 ≤ q t := by simpa [show q 0 = 0 by simp [q]] using q_mono.monotone ht
    have hq : 1 - q t ≤ ρ t := by unfold ρ; nlinarith [(abs_lt.mp (q_abs t)).2]
    have hp : ρ t * (-(P.h t*t^6)) ≤ D :=
      (mul_le_mul_of_nonneg_left (neg_le_abs _) hρ.le).trans (hd t)
    have hy : ρ t * (-(Q.h t*t^6)) ≤ E :=
      (mul_le_mul_of_nonneg_left (neg_le_abs _) hρ.le).trans (he t)
    have ht' : ρ t * t^6 ≤ C := (mul_le_mul_of_nonneg_left (le_abs_self _) hρ.le).trans (hc t)
    have ap : r^2 * (ρ t * (-(P.h t*t^6))) ≤ D :=
      (mul_le_mul_of_nonneg_left hp (by positivity)).trans
        (mul_le_of_le_one_left hD.le (pow_le_one₀ hr.le hr'))
    have ay : r^4 * (ρ t * (-(Q.h t*t^6))) ≤ E :=
      (mul_le_mul_of_nonneg_left hy (by positivity)).trans
        (mul_le_of_le_one_left hE.le (pow_le_one₀ hr.le hr'))
    unfold core L
    linarith [mul_le_mul_of_nonneg_right hq (show 0 ≤ t^6 by positivity)]
  refine ⟨L,by unfold L; linarith,fun r t hr hr' => ⟨?_,?_,tail r t hr hr',?_⟩⟩
  · have ht : |q t| + ρ t/2 ≤ 1 := by unfold ρ; nlinarith [sq_abs (q t),sq_nonneg (|q t|-1)]
    exact (abs_add_le ..).trans (by
      linarith only [ht,h r t hr hr',
        mul_le_mul_of_nonneg_right (show A ≤ L by unfold L;linarith) (pow_nonneg hr.le 8)])
  · have hρ := ρ_pos t
    have hh : (1:ℝ) ≤ √2 := by nlinarith [Real.sqrt_nonneg 2,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    unfold speed
    linarith only [(abs_le.mp (h' r t hr hr')).1,mul_le_mul_of_nonneg_left hh hρ.le,
      mul_le_mul_of_nonneg_right (show B ≤ L by unfold L;linarith) (pow_nonneg hr.le 8)]
  · intro ht
    simpa [core_neg,sub_eq_add_neg,show (-t)^6 = t^6 by ring] using tail r (-t) hr hr' (neg_nonneg.mpr ht)
end Residual

namespace Cone
open Real

def A (b : ℝ) := 2 / √(16 + 33*b^2)
def C (b : ℝ) := (1551*b^2-32)/(2*(33*b^2+16)^2)
def H (b : ℝ) := b * (A b * C b)
def J (b : ℝ) := b * (A b * b * C b ^ 2)

theorem smoothA : ContDiff ℝ 2 A := by
  unfold A
  exact contDiff_const.div (ContDiff.sqrt (by fun_prop) (by intro; positivity)) (by intro; positivity)

theorem smoothC : ContDiff ℝ 2 C := by
  unfold C
  exact ContDiff.div (by fun_prop) (by fun_prop) (by intro; positivity)

theorem smoothH : ContDiff ℝ 2 H := contDiff_id.mul (smoothA.mul smoothC)
theorem smoothJ : ContDiff ℝ 2 J := contDiff_id.mul ((smoothA.mul contDiff_id).mul (smoothC.pow 2))

lemma A_pos (b) : 0 < A b := by unfold A; positivity

lemma A_der (b) : deriv A b = -33*b*A b / (16+33*b^2) := by
  have hp : 0 < 16+33*b^2 := by positivity
  have h := (((hasDerivAt_pow 2 b).const_mul (33:ℝ)).const_add 16).sqrt hp.ne'
  have hc := (hasDerivAt_const b (2:ℝ)).div h (Real.sqrt_pos.2 hp).ne'
  apply hc.deriv.trans
  unfold A
  have hsq := Real.sq_sqrt hp.le
  field_simp
  ring_nf at hsq ⊢
  rw [hsq]
  ring

def factor (b d : ℝ) := A b + H b * d + J b * d^2
def F (b d : ℝ) := d * factor b d

lemma factor_pos (b d : ℝ) : 0 < factor b d := by
  unfold factor H J
  have hh : 0 < 1 + b*C b*d + (b*C b*d)^2 := by nlinarith [sq_nonneg (b*C b*d+1/2)]
  linarith only [mul_pos (A_pos b) hh]

def Fa (b d : ℝ) := A b + 2*H b*d + 3*J b*d^2
def Faa (b d : ℝ) := 2*H b + 6*J b*d
def Fb (b d : ℝ) := Fa b d + deriv A b*d + deriv H b*d^2 + deriv J b*d^3
def Fbb (b d : ℝ) := Faa b d + 2*(deriv A b+2*deriv H b*d+3*deriv J b*d^2) +
  deriv (deriv A) b*d + deriv (deriv H) b*d^2 + deriv (deriv J) b*d^3
def radial (b d : ℝ) := F b d - 7/2*b*Fb b d
def gradSq (b d : ℝ) := radial b d ^ 2 + 4*(1-(d-b)^2)*Fa b d ^ 2
def lap (b d : ℝ) := 7*F b d - 63/4*b*Fb b d + 49/4*b^2*Fbb b d +
  4*(1-(d-b)^2)*Faa b d - 16*(d-b)*Fa b d
def curv (b : ℝ) := A b * (825*b^2+8)/(2*(33*b^2+16))

def gErr (b d x k l m n y : ℝ) :=
  33*b^3*k^2 + 49*b^2*k*y + 99*b^2*l*x/2 + 16*b*k^2 + 11*b*k*x + 49*b*m*x/2 + 49*b*y^2/4 + d^4*(-32*b*l^2 - 7*b*l*n + 49*b*n^2/4) + d^3*(51*b^2*l^2 + 147*b^2*l*n/2 - 40*b*k*l - 7*b*k*n - 7*b*l*m + 49*b*m*n/2) + d^2*(297*b^3*l^2/4 + 61*b^2*k*l + 49*b^2*k*n + 147*b^2*l*m/2 - 12*b*k^2 - 7*b*k*m + 36*b*l^2 - 7*b*l*y + 49*b*m^2/4 + 49*b*n*y/2 - 16*l*x - 7*n*x) + d*(99*b^3*k*l + 18*b^2*k^2 + 49*b^2*k*m + 147*b^2*l*y/2 + 48*b*k*l - 7*b*k*y + 20*b*l*x + 49*b*m*y/2 + 49*b*n*x/2 - 8*k*x - 7*m*x) + 24*l*x - 7*x*y
def lErr (b d _x k l m n y z v w : ℝ) :=
  99*b^2*l/2 + 33*b*k/2 + 49*b*m + 49*b*z/4 + d^2*(49*b*w/4 - 56*l - 63*n/4) + d*(195*b*l/4 + 147*b*n/2 + 49*b*v/4 - 24*k - 63*m/4) + 24*l - 63*y/4

def Eg (b d : ℝ) := gErr b d (A b) (A b*C b) (A b*b*C b^2)
  (deriv H b) (deriv J b) (deriv A b)
def El (b d : ℝ) := lErr b d (A b) (A b*C b) (A b*b*C b^2)
  (deriv H b) (deriv J b) (deriv A b)
  (deriv (deriv A) b) (deriv (deriv H) b) (deriv (deriv J) b)

lemma leading (b : ℝ) :
    (16+33*b^2) * A b ^ 2 = 4 ∧
    66*b^2*(A b*C b) + 49*b*deriv A b + 32*(A b*C b) + 2*A b = 0 ∧
    66*b^2*(A b*C b) + 98*b*deriv A b + 32*(A b*C b) + A b = -4 * curv b := by
  refine ⟨?_,?_,?_⟩
  · unfold A
    rw [div_pow,Real.sq_sqrt (by positivity)]
    field_simp
    ring
  · rw [A_der]
    unfold C
    field_simp
    ring
  · rw [A_der]
    unfold C curv
    field_simp
    ring

set_option maxHeartbeats 1000000 in
lemma grad_identity (b d : ℝ) :
    gradSq b d = 1 - 3*F b d ^ 2 + b*d^2*Eg b d := by
  obtain ⟨h,h',_⟩ := leading b
  simp only [gradSq,radial,F,Fb,Fa,factor,Eg,H,J,gErr]
  linear_combination h/4 + b*d*(A b)/2 * h'

set_option maxHeartbeats 1000000 in
lemma lap_identity (b d : ℝ) :
    lap b d = -b*curv b - 9*F b d + b*d*El b d := by
  obtain ⟨_,_,h⟩ := leading b
  simp only [lap,F,Fb,Fbb,Fa,Faa,factor,El,H,J,lErr]
  linear_combination b/4 * h

end Cone


namespace Cone
open Real

lemma conts {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    Continuous f ∧ Continuous (deriv f) ∧ Continuous (deriv (deriv f)) := by
  have h : ContDiff ℝ 1 (deriv f) := by
    exact (show ContDiff ℝ (1+1) f from hf).deriv'
  exact ⟨hf.continuous,h.continuous,h.continuous_deriv le_rfl⟩

def eGrad (b d : ℝ) := Eg b d / factor b d ^ 2
def eLap (b d : ℝ) := El b d / factor b d
def eRad (b d : ℝ) := -7/2 * Fb b d

set_option maxHeartbeats 800000 in
theorem angular_bound : ∃ M : ℝ, 1 ≤ M ∧ ∀ b d : ℝ, |b| ≤ 2 → |d| ≤ 3 →
    |eGrad b d| ≤ M ∧ |eLap b d| ≤ M ∧ |eRad b d| ≤ M ∧
    1/M ≤ curv b ∧ curv b ≤ M ∧ 1/M ≤ factor b d := by
  obtain ⟨ha,ha',ha''⟩ := conts smoothA
  obtain ⟨hh,hh',hh''⟩ := conts smoothH
  obtain ⟨hj,hj',hj''⟩ := conts smoothJ
  have cc := smoothC.continuous
  have cf : Continuous (fun y : ℝ × ℝ => factor y.1 y.2) := by unfold factor; fun_prop
  have cp : Continuous curv := by
    unfold curv
    exact Continuous.div (by fun_prop) (by fun_prop) (fun _ => by positivity)
  have hp (b) : 0 < curv b := by unfold curv; have := A_pos b; positivity
  have cg : Continuous (fun y : ℝ × ℝ => eGrad y.1 y.2) := by
    apply Continuous.div _ (cf.pow 2) (fun y => (pow_pos (factor_pos _ _) _).ne')
    exact (show Continuous (fun p : ℝ × ℝ => Eg p.1 p.2) by unfold Eg gErr; fun_prop)
  have cl : Continuous (fun y : ℝ × ℝ => eLap y.1 y.2) := by
    apply Continuous.div _ cf (fun y => (factor_pos _ _).ne')
    exact (show Continuous (fun p : ℝ × ℝ => El p.1 p.2) by unfold El lErr; fun_prop)
  have cr : Continuous (fun y : ℝ × ℝ => eRad y.1 y.2) := by unfold eRad Fb Fa; fun_prop
  let f := fun y : ℝ × ℝ => |eGrad y.1 y.2| + |eLap y.1 y.2| + |eRad y.1 y.2| +
    curv y.1 + 1/curv y.1 + 1/factor y.1 y.2 + 1
  have c : Continuous f := by
    exact (((((cg.abs.add cl.abs).add cr.abs).add (cp.comp continuous_fst)).add
      (continuous_const.div (cp.comp continuous_fst) (fun y => (hp y.1).ne'))).add
      (continuous_const.div cf (fun y => (factor_pos _ _).ne'))).add continuous_const
  let K := Icc (-2:ℝ) 2 ×ˢ Icc (-3:ℝ) 3
  have hk : IsCompact K := isCompact_Icc.prod isCompact_Icc
  obtain ⟨M,hM⟩ := hk.bddAbove_image c.continuousOn
  have h (b d : ℝ) (hb : |b| ≤ 2) (hd : |d| ≤ 3) : f (b,d) ≤ M :=
    hM ⟨(b,d),⟨abs_le.mp hb,abs_le.mp hd⟩,rfl⟩
  have hx (b d : ℝ) : 1 ≤ f (b,d) := by
    dsimp [f]
    have := hp b
    have := factor_pos b d
    exact le_add_of_nonneg_left (by positivity)
  have hm : 1 ≤ M := (hx 0 0).trans (h 0 0 (by norm_num) (by norm_num))
  have hm' : 0 < M := by linarith
  refine ⟨M,hm,fun b d hb hd => ?_⟩
  have a := h b d hb hd
  dsimp [f] at a
  have h1 := hp b
  have h2 := factor_pos b d
  have h3 := one_div_pos.mpr h1
  have h4 := one_div_pos.mpr h2
  have u := abs_nonneg (eGrad b d)
  have v := abs_nonneg (eLap b d)
  have w := abs_nonneg (eRad b d)
  refine ⟨by linarith,by linarith,by linarith,?_,by linarith,?_⟩
  · rw [div_le_iff₀ hm']
    linarith [(div_le_iff₀ h1).mp (show 1 / curv b ≤ M by linarith)]
  · rw [div_le_iff₀ hm']
    linarith [(div_le_iff₀ h2).mp (show 1 / factor b d ≤ M by linarith)]

end Cone


namespace Cone
open Real

lemma order (a b : ℝ) (ha : |a| ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 3/2) :
    a/2 ≤ F b (a+b) := by
  obtain ⟨al,ar⟩ := abs_le.mp ha
  have h0 := A_pos b
  have hc : -1/16 ≤ C b ∧ C b ≤ 1 := by
    unfold C
    rw [le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
    constructor <;> nlinarith [sq_nonneg (b^2)]
  have h1 : A b ≤ 1/2 := by
    unfold A
    rw [div_le_iff₀ (by positivity)]
    nlinarith [Real.sqrt_nonneg (16+33*b^2),Real.sq_sqrt (by positivity : 0 ≤ 16+33*b^2)]
  have hi : 1 ≤ (2+2*b) * A b := by
    unfold A
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    nlinarith [Real.sq_sqrt (by positivity : 0 ≤ 16+33*b^2)]
  let u := b*C b*(a+b)
  have he : F b (a+b) = A b*(a+b)*(1+u+u^2) := by
    unfold F factor H J u
    ring
  rw [he]
  rcases le_total 0 (a+b) with hd | hd
  · by_cases h : 0 ≤ C b
    · have hp : 0 ≤ u := mul_nonneg (mul_nonneg hb h) hd
      have hh : a/2 ≤ A b*(a+b) := by
        by_cases hp' : 0 ≤ a
        · nlinarith only [mul_le_mul_of_nonneg_left hi hp',
            mul_nonneg (mul_nonneg hb h0.le) (sub_nonneg.mpr ar)]
        · exact le_trans (by linarith) (mul_nonneg h0.le hd)
      exact hh.trans (le_mul_of_one_le_right (mul_nonneg h0.le hd) (by nlinarith))
    · have hbsmall : b ≤ 1/4 := by
        have : 1551*b^2-32 < 0 := by
          have h' : C b < 0 := lt_of_not_ge h
          unfold C at h'
          rw [div_lt_iff₀ (by positivity)] at h'
          linarith
        nlinarith
      have hi' : 1 ≤ (2+b) * A b := by
        unfold A
        rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
        nlinarith [Real.sq_sqrt (by positivity : 0 ≤ 16+33*b^2)]
      have hlow : -b/8 ≤ u := by
        unfold u
        linarith [mul_le_mul_of_nonneg_right hc.1 (mul_nonneg hb hd),
          mul_le_mul_of_nonneg_left (show a+b ≤ 2 by linarith) hb]
      have hh : a/2 ≤ A b*(a+b)*(1-b/8) := by
        by_cases hpos : 0 ≤ a
        · nlinarith only [mul_le_mul_of_nonneg_left hi' hpos,
            mul_nonneg (mul_nonneg hb h0.le) (show 0 ≤ 8-5*a-b by linarith)]
        · have : 0 ≤ A b*(a+b)*(1-b/8) :=
            mul_nonneg (mul_nonneg h0.le hd) (by linarith)
          linarith
      exact hh.trans (mul_le_mul_of_nonneg_left (by nlinarith) (mul_nonneg h0.le hd))
  · have hu : -1 ≤ u ∧ u ≤ b/16 := by
      have hbd : -(1:ℝ) ≤ b*(a+b) := by nlinarith
      have hle := mul_nonpos_of_nonneg_of_nonpos hb hd
      unfold u
      constructor
      · linarith [mul_le_mul_of_nonpos_right hc.2 hle]
      · linarith [mul_le_mul_of_nonpos_right hc.1 hle,
          mul_le_mul_of_nonneg_left (show -1 ≤ a+b by linarith) hb]
    have hpos : 0 ≤ 1+u+u^2 := by nlinarith
    have hle : 1+u+u^2 ≤ 1+b := by nlinarith [mul_nonneg (show 0 ≤ u+1 by linarith) (show 0 ≤ b/16-u by linarith)]
    calc
      _ ≤ (1/2)*(a+b)*(1+b) := by nlinarith
      _ ≤ (1/2)*(a+b)*(1+u+u^2) := mul_le_mul_of_nonpos_left hle (by linarith)
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonpos_right h1 hd) hpos
end Cone


namespace Residual
open Correction Cone Screen Real

def base (P Q : Profile) (r a : ℝ) := (1-r^5/4)*core P Q r (a/2/r)
def wall (P Q : Profile) (r a b : ℝ) := val P Q r (F b (a+b)/r)

lemma big {a b : ℝ} (ha : |a| ≤ 1) (hb : 3/2 ≤ b) :
    1/20 ≤ F b (a+b) := by
  have hb' : 0 < b := by linarith
  have had : b/3 ≤ a+b := by linarith [(abs_le.mp ha).1]
  have h : 1/4 ≤ b*A b := by
    unfold A
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    nlinarith [Real.sq_sqrt (by positivity : 0 ≤ 16+33*b^2)]
  let u := b*C b*(a+b)
  have he : F b (a+b) = A b*(a+b)*(1+u+u^2) := by
    unfold F factor H J u
    ring
  have hu : 3/4 ≤ 1+u+u^2 := by nlinarith [sq_nonneg (u+1/2)]
  rw [he]
  have hm : 1/12 ≤ A b * (a+b) := by linarith [mul_le_mul_of_nonneg_left had (A_pos b).le]
  linarith [mul_le_mul hm hu (by norm_num) (by linarith)]

lemma small {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1/2) : F b (-1+b) ≤ -(1/20) := by
  have h : 1/4 ≤ A b := by
    unfold A
    rw [le_div_iff₀ (by positivity)]
    nlinarith [Real.sq_sqrt (by positivity : 0 ≤ 16+33*b^2)]
  let u := b*C b*(-1+b)
  have he : F b (-1+b) = A b*(-1+b)*(1+u+u^2) := by
    unfold F factor H J u
    ring
  have hu : 3/4 ≤ 1+u+u^2 := by nlinarith [sq_nonneg (u+1/2)]
  have hm : A b * (-1+b) ≤ -(1/8) := by nlinarith
  rw [he]
  linarith [mul_le_mul_of_nonpos_left hu (by linarith : A b * (-1+b) ≤ 0)]

theorem compare (P Q : Profile) :
    ∃ K : ℝ, 2 ≤ K ∧ ∀ r a b : ℝ, 0 < r → K*r ≤ 1 → |a| ≤ 1 → 0 ≤ b →
      |base P Q r a| < 1 ∧ -1 < wall P Q r a b ∧
      (3/2 ≤ b → 1 < wall P Q r a b) ∧
      (a = -1 → b ≤ 1/2 → wall P Q r a b < 0) ∧
      base P Q r a < wall P Q r a b := by
  obtain ⟨D,hD,h⟩ := estimates P Q
  refine ⟨1000000000*D,by linarith,fun r a b hr hr' ha hb => ?_⟩
  have hr1 : r ≤ 1/2 := by nlinarith
  have hr2 : r ≤ 1 := by linarith
  have hdr : D*r ≤ 1/1000000000 := by linarith
  have hd : 0 < D := by linarith
  have hr5 : 0 < r^5 := by positivity
  have hr5' : r^5 ≤ 1/2 := (pow_le_of_le_one hr.le hr2 (by decide : 5 ≠ 0)).trans hr1
  have e8 : D*r^8 < r^5/8 := by
    have hs := pow_le_pow_of_le_one hr.le hr2 (show 6 ≤ 8 by decide)
    linarith only [mul_le_mul_of_nonneg_left hs hd.le,
      mul_le_mul_of_nonneg_right hdr hr5.le,hr5]
  have e7 : D*r^7 < r^5/8 := by
    have hs := pow_le_pow_of_le_one hr.le hr2 (show 6 ≤ 7 by decide)
    linarith only [mul_le_mul_of_nonneg_left hs hd.le,
      mul_le_mul_of_nonneg_right hdr hr5.le,hr5]
  have half (t : ℝ) : |core P Q r t| ≤ 1 + r^5/8 := by linarith [(h r t hr hr2).1]
  let s := a/2/r
  let t := F b (a+b)/r
  have bs : |base P Q r a| < 1 := by
    unfold base
    rw [abs_mul,abs_of_pos (show 0 < 1 - r^5/4 by linarith)]
    nlinarith only [mul_le_mul_of_nonneg_left (half s) (show 0 ≤ 1-r^5/4 by linarith),
      hr5,sq_nonneg (r^5)]
  have tail (z : ℝ) (hz : 1/20 ≤ z*r) (y : ℝ) (hy : y*z^6 ≤ D) : y < r^5/2 := by
    have hz' : 0 < z := pos_of_mul_pos_left (by linarith : 0 < z*r) hr.le
    by_contra! he
    have hc := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/20) hz 6
    have hh : (1/20:ℝ)^6 ≤ 2*D*r := by
      linarith only [hc,mul_le_mul_of_nonneg_right hy hr.le,
        mul_le_mul_of_nonneg_right he (show 0 ≤ z^6*r by positivity)]
    norm_num at hh
    linarith
  have htw : 1/20 ≤ F b (a+b) → 1 < wall P Q r a b := by
    intro hf
    have htr : 1/20 ≤ t*r := by rwa [show t*r=F b (a+b) by unfold t;field_simp]
    have ht : 0 < t := pos_of_mul_pos_left (by linarith : 0 < t*r) hr.le
    have he := tail t htr _ ((h r t hr hr2).2.2.1 ht.le)
    change 1 < core P Q r t + r^5
    linarith
  refine ⟨bs,?_,fun he => htw (big ha he),?_,?_⟩
  · change -1 < core P Q r t + r^5
    linarith [(abs_le.mp (half t)).1]
  · intro hne hb'
    have htr : 1/20 ≤ (-t)*r := by
      have hh := small hb hb'
      have eq : t*r=F b (-1+b) := by unfold t; rw [hne];field_simp
      linarith
    have ht : t ≤ 0 := by nlinarith
    have he := tail (-t) htr (1+core P Q r t)
      (by rw [show (-t)^6=t^6 by ring]; exact (h r t hr hr2).2.2.2 ht)
    change core P Q r t + r^5 < 0
    linarith
  · by_cases ht : 1/20 ≤ F b (a+b)
    · exact (abs_lt.mp bs).2.trans (htw ht)
    have hb' : b ≤ 3/2 := le_of_not_ge (fun h => ht (big ha h))
    have hst : s ≤ t := div_le_div_of_nonneg_right (order a b ha hb hb') hr.le
    have hdiff : core P Q r s - core P Q r t ≤ D*r^7 := by
      rcases hst.eq_or_lt with he | he
      · rw [he,sub_self];positivity
      obtain ⟨z,_,hz⟩ := exists_hasDerivAt_eq_slope _ _ he (core_cont P Q r).continuousOn
        (fun z _ => core_d P Q r z)
      rw [eq_div_iff (sub_pos.mpr he).ne'] at hz
      have hl : (t-s)*r ≤ 1 := by
        unfold s t
        rw [sub_mul,div_mul_cancel₀ _ hr.ne',div_mul_cancel₀ _ hr.ne']
        linarith [(abs_le.mp ha).1]
      linarith only [hz,mul_le_mul_of_nonneg_right (h r z hr hr2).2.1 (sub_pos.mpr he).le,
        mul_le_mul_of_nonneg_left hl (show 0 ≤ D*r^7 by positivity)]
    change (1-r^5/4)*core P Q r s < core P Q r t + r^5
    have hs : -2 ≤ core P Q r s := by linarith [(abs_le.mp (half s)).1]
    linarith only [hdiff,e7,mul_le_mul_of_nonneg_left hs hr5.le,hr5]
end Residual

namespace Horizontal
def dir (i : Fin 8) : Space := EuclideanSpace.single i.succ 1

def line (x : Space) (f : Space → ℝ) (i : Fin 8) (t : ℝ) := f (x + t • dir i)
def first (x : Space) (f : Space → ℝ) (i : Fin 8) := deriv (line x f i) 0
def second (x : Space) (f : Space → ℝ) (i : Fin 8) := deriv (deriv (line x f i)) 0
def lap (f : Space → ℝ) (x : Space) := ∑ i, second x f i

structure Frame where
  x : Space
  e : Fin 8 → ℝ
  z : Fin 8 → ℝ
  h : ℝ
  a : ℝ
  pos : 0 < h
  ee : ∑ i, e i ^ 2 = h
  zz : ∑ i, z i ^ 2 = 4*(1-a^2)*h
  ez : ∑ i, e i * z i = 0

structure Jet (X : Frame) (f : Space → ℝ) (p q L : ℝ) : Prop where
  d : ∀ i, Differentiable ℝ (line X.x f i)
  dd : ∀ i, DifferentiableAt ℝ (deriv (line X.x f i)) 0
  grad : ∀ i, X.h * first X.x f i = p * X.e i + q * X.z i
  trace : X.h * lap f X.x = L

namespace Jet

variable {X : Frame} {p q L u v W : ℝ} {f g : Space → ℝ}

lemma change_vals (a : Jet X f p q L) (h : p = u) (k : q = v) (l : L = W) : Jet X f u v W := by
  rwa [← h,← k,← l]

lemma ip (a : Jet X f p q L) (b : Jet X g u v W) :
    X.h * ∑ i, first X.x f i * first X.x g i = p*u + 4*(1-X.a^2)*q*v := by
  apply mul_left_cancel₀ X.pos.ne'
  calc
    _ = ∑ i, (p*X.e i + q*X.z i) * (u*X.e i + v*X.z i) := by
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [← a.grad,← b.grad];ring
    _ = ∑ i, (p*u*X.e i^2 + (p*v+q*u)*(X.e i*X.z i) + q*v*X.z i^2) := by
      exact Finset.sum_congr rfl fun i _ => by ring
    _ = _ := by rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
        ← Finset.mul_sum,← Finset.mul_sum,X.ee,X.zz,X.ez]; ring

lemma add (a : Jet X f p q L) (b : Jet X g u v W) :
    Jet X (fun y => f y + g y) (p+u) (q+v) (L+W) := by
  have h (i) : deriv (line X.x (fun y => f y + g y) i) =
      fun t => deriv (line X.x f i) t + deriv (line X.x g i) t :=
    funext fun t => ((a.d i t).hasDerivAt.add (b.d i t).hasDerivAt).deriv
  refine ⟨fun i => (a.d i).add (b.d i),fun i => by rw [h]; exact (a.dd i).add (b.dd i),?_,?_⟩
  · intro i
    unfold first
    rw [h]
    change X.h * (first X.x f i + first X.x g i) = _
    rw [mul_add,a.grad,b.grad]
    ring
  · have e (i) : second X.x (fun y => f y + g y) i = second X.x f i + second X.x g i := by
      unfold second
      rw [h]
      exact ((a.dd i).hasDerivAt.add (b.dd i).hasDerivAt).deriv
    unfold lap
    simp_rw [e]
    rw [Finset.sum_add_distrib,mul_add]
    exact congrArg₂ (· + ·) a.trace b.trace

lemma mul (a : Jet X f p q L) (b : Jet X g u v W) :
    Jet X (fun y => f y * g y) (p*g X.x + f X.x*u) (q*g X.x + f X.x*v)
      (L*g X.x + f X.x*W + 2*(p*u + 4*(1-X.a^2)*q*v)) := by
  have h (i) : deriv (line X.x (fun y => f y * g y) i) =
      fun t => deriv (line X.x f i) t * line X.x g i t +
        line X.x f i t * deriv (line X.x g i) t :=
    funext fun t => ((a.d i t).hasDerivAt.mul (b.d i t).hasDerivAt).deriv
  have hd (i) := (((a.dd i).hasDerivAt.mul (b.d i 0).hasDerivAt).add
    ((a.d i 0).hasDerivAt.mul (b.dd i).hasDerivAt))
  have eq (j : Space → ℝ) (i) : line X.x j i 0 = j X.x := by simp [line]
  refine ⟨fun i => (a.d i).mul (b.d i),fun i => by rw [h];exact (hd i).differentiableAt,?_,?_⟩
  · intro i
    unfold first
    simp only [h,eq]
    change X.h * (first X.x f i * g X.x + f X.x * first X.x g i) = _
    linear_combination g X.x * a.grad i + f X.x * b.grad i
  · have e (i) : second X.x (fun y => f y * g y) i =
        second X.x f i * g X.x + f X.x * second X.x g i +
          2*(first X.x f i*first X.x g i) := by
      unfold second first
      rw [h]
      refine (hd i).deriv.trans ?_
      rw [eq,eq]
      ring
    rw [← a.trace,← b.trace,← a.ip b]
    unfold lap
    simp_rw [e]
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib, ← Finset.sum_mul,← Finset.mul_sum,← Finset.mul_sum]
    ring

lemma chain (a : Jet X f p q L) (G D : ℝ → ℝ) (E : ℝ)
    (hg : ∀ y, HasDerivAt G (D (f y)) (f y)) (hd : HasDerivAt D E (f X.x)) :
    Jet X (fun y => G (f y)) (D (f X.x)*p) (D (f X.x)*q)
      (D (f X.x)*L + E*(p*p+4*(1-X.a^2)*q*q)) := by
  have dh (i : Fin 8) (t) : HasDerivAt (line X.x (fun y => G (f y)) i)
      (D (line X.x f i t)*deriv (line X.x f i) t) t :=
    (hg _).comp t (a.d i t).hasDerivAt
  have eq (i) : line X.x f i 0 = f X.x := by simp [line]
  have h (i) : deriv (line X.x (fun y => G (f y)) i) =
      fun t => D (line X.x f i t) * deriv (line X.x f i) t := funext fun t => (dh i t).deriv
  have h2 (i) : HasDerivAt (fun t => D (line X.x f i t)) (E * first X.x f i) 0 :=
    (show HasDerivAt D E (line X.x f i 0) by rwa [eq]).comp 0 (a.d i 0).hasDerivAt
  have h3 (i) := (h2 i).mul (a.dd i).hasDerivAt
  refine ⟨fun i t => (dh i t).differentiableAt,fun i => by rw [h];exact (h3 i).differentiableAt,?_,?_⟩
  · intro i
    unfold first
    simp only [h,eq]
    change X.h * (D (f X.x) * first X.x f i) = _
    linear_combination D (f X.x) * a.grad i
  · have e (i) : second X.x (fun y => G (f y)) i = E * (first X.x f i * first X.x f i) +
        D (f X.x) * second X.x f i := by
      unfold second
      rw [h]
      refine (h3 i).deriv.trans ?_
      simp only [eq,first]
      ring
    rw [← a.trace,← a.ip a]
    unfold lap
    simp_rw [e]
    rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
    ring

lemma fixed {X : Frame} {f : Space → ℝ}
    (h : ∀ i, ∀ t : ℝ, f (X.x + t • dir i) = f X.x) : Jet X f 0 0 0 := by
  have he (i) : line X.x f i = fun _ => f X.x := funext (h i)
  constructor <;> simp [first,second,lap,he,differentiable_const]

lemma const (X : Frame) (c : ℝ) : Jet X (fun _ => c) 0 0 0 := fixed fun _ _ => rfl

lemma square (a : Jet X f p q L) :
    Jet X (fun x => f x ^ 2) (2*f X.x*p) (2*f X.x*q)
      (2*f X.x*L + 2*(p*p+4*(1-X.a^2)*q*q)) := by
  simp only [pow_two]
  exact (a.mul a).change_vals (by ring) (by ring) (by ring)

end Jet
end Horizontal


namespace Horizontal

def sign (i : Fin 8) : ℝ := if i.val < 4 then 1 else -1
def quad (w : Fin 8 → ℝ) (x : Space) := ∑ i, w i * (x i.succ)^2
def rad := quad (fun _ => 1)
def skew := quad sign

lemma rad_sum (x : Space) : rad x = ∑ i : Fin 8, (x i.succ)^2 := by simp [rad,quad]
lemma rad_nonneg (x) : 0 ≤ rad x := by rw [rad_sum]; positivity
lemma sign_sq (i) : sign i ^ 2 = 1 := by unfold sign;split <;> norm_num
lemma sign_abs (i) : |sign i| = 1 := by unfold sign;split <;> norm_num
lemma skew_abs (x) : |skew x| ≤ rad x := by
  unfold skew quad
  rw [rad_sum]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  exact Finset.sum_le_sum fun i _ => by rw [abs_mul,sign_abs,one_mul,abs_of_nonneg (sq_nonneg _)]
lemma quad_cd (w) : ContDiff ℝ 2 (quad w) := by
  unfold quad
  apply ContDiff.sum
  intro i _
  exact contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) i.succ).contDiff.pow 2)

def frame (x : Space) (hx : 0 < rad x) : Frame where
  x := x
  e := fun i => x i.succ
  z := fun i => 2 * (sign i - skew x / rad x) * x i.succ
  h := rad x
  a := skew x / rad x
  pos := hx
  ee := (rad_sum x).symm
  zz := by
    let a := skew x / rad x
    have h : a * rad x = skew x := div_mul_cancel₀ _ hx.ne'
    calc
      _ = ∑ i : Fin 8, (4*(1+a^2)*(x i.succ)^2 - 8*a*(sign i*(x i.succ)^2)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        change (2*(sign i-a)*x i.succ)^2 = _
        linear_combination 4*(x i.succ)^2 * sign_sq i
      _ = _ := by
        rw [Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,← rad_sum]
        change 4*(1+a^2)*rad x - 8*a*skew x = 4*(1-a^2)*rad x
        rw [← h]
        ring
  ez := by
    calc
      _ = ∑ i : Fin 8, (2*(sign i*(x i.succ)^2) - 2*(skew x / rad x)*(x i.succ)^2) :=
        Finset.sum_congr rfl fun i _ => by ring
      _ = _ := by
        rw [Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,← rad_sum]
        change 2 * skew x - 2 * (skew x / rad x) * rad x = 0
        rw [mul_assoc,div_mul_cancel₀ _ hx.ne',sub_self]

lemma quad_jet {X : Frame} (w : Fin 8 → ℝ) (p q L : ℝ)
    (h : ∀ i, X.h * (2*w i*X.x i.succ) = p * X.e i + q * X.z i)
    (l : X.h * (∑ i, 2*w i) = L) : Jet X (quad w) p q L := by
  have eq (i : Fin 8) (t : ℝ) :
      line X.x (quad w) i t = quad w X.x + w i * (2 * X.x i.succ * t + t^2) := by
    unfold line quad
    rw [← sub_eq_iff_eq_add',← Finset.sum_sub_distrib, Finset.sum_eq_single i]
    · simp [dir]; ring
    · intro j _ hj
      simp [dir,hj]
    · simp
  have dl (i : Fin 8) (t : ℝ) :
      HasDerivAt (line X.x (quad w) i) (2*w i*X.x i.succ+2*w i*t) t := by
    rw [funext (eq i)]
    apply (((((hasDerivAt_id' t).const_mul (2*X.x i.succ)).add
      (hasDerivAt_pow 2 t)).const_mul (w i)).const_add (quad w X.x)).congr_deriv
    simp
    ring
  have dl' (i : Fin 8) : HasDerivAt (deriv (line X.x (quad w) i)) (2*w i) 0 := by
    rw [show deriv (line X.x (quad w) i) = (fun t => 2*w i*X.x i.succ+2*w i*t)
      from funext fun t => (dl i t).deriv]
    simpa using ((hasDerivAt_id' (0:ℝ)).const_mul (2*w i)).const_add (2*w i*X.x i.succ)
  refine ⟨fun i t => (dl i t).differentiableAt,fun i => (dl' i).differentiableAt,?_,?_⟩
  · intro i
    simpa [first,(dl i 0).deriv] using h i
  · unfold lap second
    simpa only [fun i => (dl' i).deriv] using l

lemma rad_jet (x) (hx : 0 < rad x) :
    Jet (frame x hx) rad (2 * rad x) 0 (16 * rad x) := by
  apply quad_jet
  · intro i
    simp [frame]; ring
  · simp [frame]; ring

lemma skew_jet (x) (hx : 0 < rad x) :
    Jet (frame x hx) skew (2 * skew x) (rad x) 0 := by
  apply quad_jet
  · intro i
    simp only [frame]
    field_simp
    ring
  · have h : (∑ i : Fin 8, 2*sign i) = 0 := by norm_num [Fin.sum_univ_succ,sign]
    rw [h,mul_zero]

end Horizontal


namespace Horizontal
open Real

def Degree (X : Frame) (f : Space → ℝ) (c : ℝ) :=
  Jet X f (c*f X.x) 0 (c*(c+6)*f X.x)

namespace Degree
variable {X : Frame} {f g : Space → ℝ} {c d : ℝ}

lemma mul (a : Degree X f c) (b : Degree X g d) :
    Degree X (fun x => f x * g x) (c+d) := by
  exact (Jet.mul a b).change_vals (by ring) (by ring) (by ring)

lemma pow (a : Degree X f c) (n : ℕ) : Degree X (fun x => f x ^ n) (n*c) := by
  induction n with
  | zero =>
    simp only [pow_zero,Nat.cast_zero,zero_mul]
    exact (Jet.const X 1).change_vals (by ring) rfl (by ring)
  | succ n ih =>
    simpa only [pow_succ,Nat.cast_succ,add_mul,one_mul] using ih.mul a

lemma inv (a : Degree X f c) (hf : ∀ x, 0 < f x) : Degree X (fun x => (f x)⁻¹) (-c) := by
  have h (t : ℝ) (ht : 0 < t) :
      HasDerivAt (fun y : ℝ => -1 / y ^ 2) (2/t^3) t := by
    apply ((hasDerivAt_const t (-1:ℝ)).div (hasDerivAt_pow 2 t) (pow_pos ht _).ne').congr_deriv
    norm_num
    field_simp
  have j := Jet.chain a (fun t => t⁻¹) (fun t => -1/t^2) _
    (fun y => (hasDerivAt_id' _).inv (hf y).ne') (h _ (hf X.x))
  have := hf X.x
  exact j.change_vals (by field_simp) (by ring) (by field_simp;ring)

lemma sqrt (a : Degree X f c) (hf : ∀ x, 0 < f x) :
    Degree X (fun x => √(f x)) (c/2) := by
  have h (t : ℝ) (ht : 0 < t) :
      HasDerivAt (fun y : ℝ => 1 / (2*√y)) (-1/(4*√t^3)) t := by
    have := Real.sqrt_pos.2 ht
    apply ((hasDerivAt_const t (1:ℝ)).div ((Real.hasDerivAt_sqrt ht.ne').const_mul 2)
      (by positivity)).congr_deriv
    field_simp
    ring
  have j := Jet.chain a Real.sqrt (fun t => 1/(2*√t)) _
    (fun y => Real.hasDerivAt_sqrt (hf y).ne') (h _ (hf X.x))
  have hs := Real.sqrt_pos.2 (hf X.x)
  have he := Real.sq_sqrt (hf X.x).le
  refine j.change_vals ?_ (by ring) ?_
  · field_simp
    rw [he]
    ring
  · field_simp
    ring_nf
    simp only [show √(f X.x)^4 = f X.x ^ 2 by rw [show (4:ℕ)=2*2 from rfl,pow_mul,he],he]
    ring
end Degree

def adjusted (L : ℝ) (x : Space) :=
  rad x + (L+1)*(1-Real.smoothTransition (rad x - L))

def radius (L : ℝ) (x : Space) := √(adjusted L x)
def eps (L : ℝ) (x : Space) := (radius L x)⁻¹
def angle (L : ℝ) (x : Space) := skew x * (adjusted L x)⁻¹
def level (L N : ℝ) (x : Space) := (N + x 0 ^ 2) * (√(eps L x)) ^ 7

lemma adj_bounds {L : ℝ} (hL : 0 < L) (x : Space) :
    L ≤ adjusted L x ∧ rad x ≤ adjusted L x ∧ adjusted L x ≤ rad x + (L+1) := by
  unfold adjusted
  have h1 := smoothTransition.le_one (rad x - L)
  have h2 := smoothTransition.nonneg (rad x - L)
  have he := mul_nonneg (show 0 ≤ L+1 by linarith) (sub_nonneg.mpr h1)
  refine ⟨?_,by linarith,by nlinarith⟩
  by_cases h : rad x ≤ L
  · rw [smoothTransition.zero_of_nonpos (sub_nonpos.mpr h)]
    linarith [rad_nonneg x]
  · linarith

lemma adj_pos {L : ℝ} (hL : 0 < L) (x) : 0 < adjusted L x := hL.trans_le (adj_bounds hL x).1
lemma radius_pos {L : ℝ} (hL : 0 < L) (x) : 0 < radius L x := Real.sqrt_pos.mpr (adj_pos hL x)
lemma eps_pos {L : ℝ} (hL : 0 < L) (x) : 0 < eps L x := inv_pos.mpr (radius_pos hL x)
lemma angle_abs {L : ℝ} (hL : 0 < L) (x) : |angle L x| ≤ 1 := by
  rw [angle,← div_eq_mul_inv,abs_div,abs_of_pos (adj_pos hL x),div_le_iff₀ (adj_pos hL x),one_mul]
  exact (skew_abs x).trans (adj_bounds hL x).2.1

lemma adj_smooth (L) : ContDiff ℝ 2 (adjusted L) := by
  have h : ContDiff ℝ 2 rad := quad_cd _
  have hs : ContDiff ℝ 2 Real.smoothTransition := Real.smoothTransition.contDiff
  exact h.add (contDiff_const.mul (contDiff_const.sub (hs.comp (h.sub contDiff_const))))

lemma adj_local {x : Space} {L : ℝ} (hx : L+1 < rad x) : adjusted L =ᶠ[𝓝 x] rad := by
  have h : Continuous rad := (quad_cd _).continuous
  filter_upwards [h.continuousAt (lt_mem_nhds hx)] with y hy
  change L+1 < rad y at hy
  simp [adjusted,smoothTransition.one_of_one_le (by linarith : 1 ≤ rad y-L)]

lemma adj_degree {x : Space} {L : ℝ} (h : 0 < rad x) (hx : L+1 < rad x) :
    Degree (frame x h) (adjusted L) 2 := by
  have h0 := adj_local hx
  have he (i) : line x (adjusted L) i =ᶠ[𝓝 0] line x rad i := by
    have ht : Tendsto (fun t : ℝ => x + t • dir i) (𝓝 0) (𝓝 x) := by
      simpa using! ((continuous_const.add (continuous_id.smul continuous_const) :
        Continuous (fun t : ℝ => x + t • dir i)).tendsto 0)
    exact ht.eventually h0
  have j := rad_jet x h
  refine ⟨fun i => ((adj_smooth L).differentiable (by norm_num)).comp (by fun_prop :
    Differentiable ℝ (fun t : ℝ => x + t • dir i)),?_,?_,?_⟩
  · intro i
    exact (j.dd i).congr_of_eventuallyEq (he i).deriv
  · intro i
    change rad x * deriv (line x (adjusted L) i) 0 = 2*adjusted L x*x i.succ + 0*_
    rw [(he i).deriv_eq,h0.eq_of_nhds]
    exact j.grad i
  · change rad x * lap (adjusted L) x = 2*(2+6)*adjusted L x
    have he' : lap (adjusted L) x = lap rad x :=
      Finset.sum_congr rfl fun i _ => (he i).deriv.deriv_eq
    rw [he',h0.eq_of_nhds]
    refine (show rad x * lap rad x = 16 * rad x from j.trace).trans ?_
    symm
    ring

lemma initial {x : Space} {L : ℝ} (N) (hL : 0 < L) (h : 0 < rad x) (hx : L+1 < rad x) :
    Degree (frame x h) (radius L) 1 ∧ Degree (frame x h) (eps L) (-1) ∧
    Degree (frame x h) (level L N) (-7/2) ∧ Jet (frame x h) (angle L) 0 1 (-16*angle L x) := by
  have j := adj_degree h hx
  have hr : Degree (frame x h) (radius L) 1 := by
    simpa using! j.sqrt (adj_pos hL)
  have he : Degree (frame x h) (eps L) (-1) := hr.inv (radius_pos hL)
  refine ⟨hr,he,?_,?_⟩
  · have hz : Degree (frame x h) (fun y => N+y 0 ^ 2) 0 :=
      (Jet.fixed (fun i t => by simp [dir])).change_vals (by ring) rfl (by ring)
    convert hz.mul ((he.sqrt (eps_pos hL)).pow 7) using 1 <;> first | rfl | norm_num
  · have ja := (skew_jet x h).mul (j.inv (adj_pos hL))
    have h0 := (adj_local hx).eq_of_nhds
    refine ja.change_vals ?_ ?_ ?_ <;> simp only [frame,angle,h0] <;> field_simp <;> ring

end Horizontal

namespace Horizontal
open Real

lemma Jet.coeff {X : Frame} {B : Space → ℝ} (j : Degree X B (-7/2))
    {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    Jet X (fun y => f (B y)) (-7/2*B X.x*deriv f (B X.x)) 0
      (-35/4 * B X.x * deriv f (B X.x) + 49/4 * B X.x ^ 2 * deriv (deriv f) (B X.x)) := by
  have k := Jet.chain j f (deriv f) _ (fun y => (hf.differentiable (by norm_num) _).hasDerivAt)
    (hf.differentiable_deriv_two _).hasDerivAt
  exact k.change_vals (by ring) (by ring) (by ring)

set_option maxHeartbeats 1000000 in
lemma shape {X : Frame} {B a R : Space → ℝ} (hB : Degree X B (-7/2))
    (ha : Jet X a 0 1 (-16*a X.x)) (hr : Degree X R 1) (he : X.a = a X.x) :
    let b := B X.x
    let d := a X.x + b
    Jet X (fun y => R y * Cone.F (B y) (a y+B y))
      (R X.x * Cone.radial b d) (R X.x * Cone.Fa b d) (R X.x * Cone.lap b d) := by
  have jd : Jet X (fun y => a y+B y) (-7/2*B X.x) 1 (-16*a X.x-35/4*B X.x) :=
    (ha.add hB).change_vals (by ring) (by ring) (by ring)
  have jA := Jet.coeff hB Cone.smoothA
  have jH := Jet.coeff hB Cone.smoothH
  have jJ := Jet.coeff hB Cone.smoothJ
  have j := Jet.mul hr (jd.mul ((jA.add (jH.mul jd)).add (jJ.mul jd.square)))
  dsimp only
  refine j.change_vals ?_ ?_ ?_ <;>
    simp only [he,Cone.radial,Cone.F,Cone.factor,Cone.lap,Cone.Fa,Cone.Faa,Cone.Fb,Cone.Fbb] <;> ring

def phase (L N : ℝ) (x : Space) :=
  radius L x * Cone.F (level L N x) (angle L x + level L N x)

lemma phase_jet {x : Space} {L : ℝ} (N) (hL : 0 < L) (h : 0 < rad x) (hx : L+1 < rad x) :
    let b := level L N x
    let d := angle L x + b
    Jet (frame x h) (phase L N) (radius L x * Cone.radial b d)
      (radius L x * Cone.Fa b d) (radius L x * Cone.lap b d) := by
  obtain ⟨hr,_,hb,ha⟩ := initial N hL h hx
  exact shape hb ha hr (by simp [frame,angle,(adj_local hx).eq_of_nhds,div_eq_mul_inv])

end Horizontal


namespace Horizontal
open Screen Correction Real

def V (P Q : Profile) (L N : ℝ) (x : Space) :=
  Residual.wall P Q (eps L x) (angle L x) (level L N x)

def datum (P Q : Profile) (L : ℝ) (x : Space) :=
  Residual.base P Q (eps L x) (angle L x)

lemma phase_eq (L N : ℝ) (x : Space) :
    phase L N x = Cone.F (level L N x) (angle L x + level L N x) / eps L x := by
  simp [phase, eps, div_eq_mul_inv,mul_comm]

open scoped ContDiff in
lemma prof_cd (P : Profile) : ContDiff ℝ 2 (fun t => ρ t * P.h t) := by
  rw [show (2 : ℕ∞ω) = 1+1 from rfl,contDiff_succ_iff_deriv]
  refine ⟨fun t => (P.dh t).differentiableAt, by simp, ?_⟩
  rw [show deriv (fun t => ρ t * P.h t) = fun t => ρ t * P.d t from funext fun t => (P.dh t).deriv,
    contDiff_one_iff_deriv]
  refine ⟨fun t => (P.d2 t).differentiableAt, ?_⟩
  rw [show deriv (fun t => ρ t * P.d t) = fun t => ρ t * P.dd t from funext fun t => (P.d2 t).deriv]
  exact ρ_cont.mul P.cdd

lemma core_cd (P Q : Profile) {r t : Space → ℝ} (hr : ContDiff ℝ 2 r) (ht : ContDiff ℝ 2 t) :
    ContDiff ℝ 2 (fun x => Residual.core P Q (r x) (t x)) := by
  convert (q_smooth.comp ht).add (((hr.pow 2).mul ((prof_cd P).comp ht)).add
    ((hr.pow 4).mul ((prof_cd Q).comp ht))) using 1
  funext x
  simp only [Residual.core,Function.comp_apply]
  ring

lemma smooth_values (P Q : Profile) {L : ℝ} (hL : 0 < L) (N) :
    ContDiff ℝ 2 (V P Q L N) ∧ ContDiff ℝ 2 (datum P Q L) := by
  have hs : ContDiff ℝ 2 (radius L) := (adj_smooth L).sqrt fun x => (adj_pos hL x).ne'
  have hr : ContDiff ℝ 2 (eps L) := hs.inv fun x => (radius_pos hL x).ne'
  have ha : ContDiff ℝ 2 (angle L) :=
    (quad_cd sign).mul ((adj_smooth L).inv fun x => (adj_pos hL x).ne')
  have hb : ContDiff ℝ 2 (level L N) := by
    have hz : ContDiff ℝ 2 (fun x : Space => N+x 0 ^ 2) := by fun_prop
    exact hz.mul ((hr.sqrt fun x => (eps_pos hL x).ne').pow 7)
  have hd := ha.add hb
  have hf := (Cone.smoothA.comp hb).add ((Cone.smoothH.comp hb).mul hd)
  have ht : ContDiff ℝ 2 (phase L N) :=
    hs.mul (hd.mul (hf.add ((Cone.smoothJ.comp hb).mul (hd.pow 2))))
  constructor
  · convert (core_cd P Q hr ht).add (hr.pow 5) using 1
    funext x
    simp only [V,Residual.wall,Residual.val,Residual.core,phase_eq]
  · exact (contDiff_const.sub ((hr.pow 5).div_const 4)).mul
      (core_cd P Q hr ((ha.div_const 2).div hr fun x => (eps_pos hL x).ne'))

set_option maxHeartbeats 1500000 in
lemma trace_formula (P Q : Profile) {X : Frame} {R m g l : ℝ} {r T : Space → ℝ}
    (hR : 0 < R) (hh : X.h = R^2) (he : r X.x = R⁻¹)
    (hr : Degree X r (-1)) (ht : Jet X T (R*m) (R*g) (R*l)) :
    let t := T X.x
    let s := r X.x
    lap (fun y => Residual.val P Q (r y) (T y)) X.x =
      ρ t * (-q t+s^2*P.dd t+s^4*Q.dd t) * (m^2+4*(1-X.a^2)*g^2) +
      ρ t * (√2/2+s^2*P.d t+s^4*Q.d t) * (s*l) -
      4*s^3*ρ t*P.d t*m - 8*s^5*ρ t*Q.d t*m -
      8*s^4*ρ t*P.h t - 8*s^6*ρ t*Q.h t - 5*s^7 := by
  have hq (t : ℝ) : HasDerivAt (fun y => ρ y*√2/2) (-ρ t*q t) t := by
    apply (((ρ_d t).mul_const (√2)).div_const 2).congr_deriv
    linear_combination -q t * ρ t / 2 * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have jq := ht.chain q (fun y => ρ y*√2/2) _ (fun _ => q_d _) (hq _)
  have j (A : Profile) := ht.chain (fun y => ρ y * A.h y) (fun y => ρ y * A.d y)
    _ (fun _ => A.dh _) (A.d2 _)
  have tr := ((jq.add ((Jet.mul (hr.pow 2) (j P)).add (Jet.mul (hr.pow 4) (j Q)))).add
    (hr.pow 5)).trace
  have eq : (fun y => Residual.val P Q (r y) (T y)) =
      fun y => q (T y) + (r y^2*(ρ (T y)*P.h (T y)) + r y^4*(ρ (T y)*Q.h (T y))) + r y^5 := by
    funext y
    unfold Residual.val
    ring
  dsimp only
  rw [eq]
  apply mul_left_cancel₀ X.pos.ne'
  rw [tr,hh]
  dsimp only
  rw [he]
  push_cast
  field_simp
  ring
end Horizontal


namespace Horizontal
open Screen Correction Real

lemma phase_coeff (r t a b : ℝ) (ht : r*t = Cone.F b (a+b)) :
    let d := a+b
    (Cone.radial b d)^2 + 4*(1-a^2)*Cone.Fa b d ^ 2 =
      1-3*r^2*t^2+b*r^2*t^2*Cone.eGrad b d ∧
    r * Cone.lap b d = -b*r*Cone.curv b-9*r^2*t+b*r^2*t*Cone.eLap b d ∧
    Cone.radial b d = r*t+b*Cone.eRad b d := by
  dsimp only
  have h := Cone.grad_identity b (a+b)
  rw [Cone.gradSq,add_sub_cancel_right] at h
  have hp := Cone.factor_pos b (a+b)
  refine ⟨?_,?_,?_⟩
  · rw [h,show 1-3*r^2*t^2+b*r^2*t^2*Cone.eGrad b (a+b) =
        1-3*(r*t)^2+b*(r*t)^2*Cone.eGrad b (a+b) by ring,ht,Cone.eGrad,Cone.F]
    field_simp
  · rw [Cone.lap_identity,show 9*r^2*t = 9*r*(r*t) by ring, show b*r^2*t = b*r*(r*t) by ring, ht, Cone.eLap, Cone.F]
    field_simp
  · rw [ht,Cone.radial,Cone.eRad]
    ring

lemma lap_V (P Q : Profile) {L : ℝ} (N) (hL : 0 < L) {x : Space} (hx : L+1 < rad x) :
    let b := level L N x
    let d := angle L x + b
    lap (V P Q L N) x = Residual.jet P Q (eps L x) (phase L N x) b (Cone.curv b)
      (Cone.eGrad b d) (Cone.eLap b d) (Cone.eRad b d) := by
  have h : 0 < rad x := by linarith
  have hr : (frame x h).h = radius L x ^ 2 := by
    simp only [frame,radius,Real.sq_sqrt h.le,(adj_local hx).eq_of_nhds]
  have ha : (frame x h).a = angle L x := by
    simp [frame,angle,(adj_local hx).eq_of_nhds,div_eq_mul_inv]
  have ht := trace_formula P Q (radius_pos hL x) hr (show eps L (frame x h).x = (radius L x)⁻¹ from rfl)
    (initial N hL h hx).2.1 (phase_jet N hL h hx)
  obtain ⟨hg,hl,hm⟩ := phase_coeff (eps L x) (phase L N x) (angle L x) (level L N x)
    (by rw [phase_eq,mul_div_cancel₀ _ (eps_pos hL x).ne'])
  have eq : V P Q L N = fun y => Residual.val P Q (eps L y) (phase L N y) := by
    funext y
    rw [phase_eq]
    rfl
  dsimp only at ht ⊢
  rw [eq,Residual.jet,← hg,← hl,← hm]
  rw [ha] at ht
  exact ht
end Horizontal


namespace Horizontal
open Correction Real

lemma norm_eq (x : Space) : ‖x‖^2 = x 0 ^ 2 + rad x := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ,rad_sum]
  simp [Real.norm_eq_abs]

lemma compact_rad {D C : ℝ} {K : Set Space} (hk : IsClosed K)
    (hd : ∀ x ∈ K, rad x ≤ D) (hc : ∀ x ∈ K, x 0 ^ 2 ≤ C) : IsCompact K := by
  apply (isCompact_closedBall (0 : Space) (C+D+1)).of_isClosed_subset hk
  intro x hx
  rw [mem_closedBall,dist_zero_right]
  nlinarith only [norm_eq x,hd x hx,hc x hx,sq_nonneg (‖x‖-1)]

structure Walls (v u : Space → ℝ) : Prop where
  cv : ContDiff ℝ 2 v
  cu : ContDiff ℝ 2 u
  ub : ∀ x, |u x| < 1
  lower : ∀ x, -1 < v x
  order : ∀ x, u x < v x
  strict : ∀ x, v x ≤ 1 → lap v x + v x - v x ^ 3 < 0
  compact : ∀ D : ℝ, IsCompact {x | rad x ≤ D ∧ v x ≤ 1}
  symm : ∀ x y, rad y = rad x → skew y = skew x → u y = u x
  odd : ∀ x y, rad y = rad x → skew y = -skew x → u y = -u x
  sample : ∃ x : Space, x 0 = 0 ∧ v x < 0

lemma level_bound {L N : ℝ} (hL : 1 ≤ L) (hN : 0 ≤ N) (x) :
    (N + x 0 ^ 2) * eps L x ^ 4 ≤ level L N x := by
  have hl : 0 < L := by linarith
  have h : 1 ≤ radius L x :=
    Real.one_le_sqrt.mpr (hL.trans (adj_bounds hl x).1)
  have he : eps L x ≤ 1 := inv_le_one_of_one_le₀ h
  have hp := eps_pos hl x
  have ee : √(eps L x) ≤ 1 := Real.sqrt_le_one.mpr he
  unfold level
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ = (√(eps L x))^8 := by rw [show 8 = 2*4 by decide,pow_mul,Real.sq_sqrt hp.le]
    _ ≤ _ := pow_le_pow_of_le_one (sqrt_nonneg _) ee (by decide)

lemma coordinate_bound {L N C : ℝ} (hl : 0 < L) {x : Space}
    (hb : (N + x 0 ^ 2) * eps L x ^ 4 ≤ 2) (hc : adjusted L x ≤ C) :
    N + x 0 ^ 2 ≤ 2*C^2 := by
  have ha := adj_pos hl x
  have hs : eps L x ^ 4 = (adjusted L x ^ 2)⁻¹ := by
    rw [eps,inv_pow,radius,show 4 = 2*2 by decide,pow_mul,Real.sq_sqrt ha.le]
  rw [hs,← div_eq_mul_inv,div_le_iff₀ (by positivity)] at hb
  exact hb.trans (by gcongr)

def point (R : ℝ) : Space := EuclideanSpace.single 8 R

lemma point_coord (R : ℝ) : (point R) 0 = 0 ∧ rad (point R) = R^2 ∧ skew (point R) = -R^2 := by
  simp +decide [point,rad,skew,quad,sign,Fin.sum_univ_succ]

lemma sample_point {L N : ℝ} (hL : 0 < L) (hN : 0 ≤ N) :
    ∃ x : Space, x 0 = 0 ∧ angle L x = -1 ∧ level L N x ≤ 1/2 := by
  let R := L + 2*N + 3
  have hr : 1 < R := by unfold R; linarith
  have hp : 0 < R := by linarith
  obtain ⟨h0,hd,hk⟩ := point_coord R
  have ht : L+1 < rad (point R) := by
    rw [hd]
    nlinarith [show L+1 < R by unfold R; linarith]
  have ha := (adj_local ht).eq_of_nhds.trans hd
  refine ⟨point R,h0,?_,?_⟩
  · rw [angle,ha,hk]
    field_simp
  · rw [level,h0,eps,radius,ha,sqrt_sq hp.le]
    simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,add_zero]
    have hi := inv_le_one_of_one_le₀ hr.le
    calc
      _ ≤ N * (√(R⁻¹))^2 := mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one (sqrt_nonneg _) (sqrt_le_one.mpr hi) (by decide)) hN
      _ ≤ _ := by
        rw [Real.sq_sqrt (by positivity),← div_eq_mul_inv,div_le_iff₀ hp]
        unfold R
        linarith
end Horizontal


namespace Horizontal
open Correction Real

set_option maxHeartbeats 800000 in
theorem exists_walls : ∃ v u, Walls v u := by
  obtain ⟨P,Q,ep,eq⟩ := profiles
  obtain ⟨M,hM,coeff⟩ := Cone.angular_bound
  obtain ⟨K,hK,neg⟩ := Residual.negative P Q ep eq hM
  obtain ⟨A,hA,cmp⟩ := Residual.compare P Q
  let S := K+A
  let L := S^2
  let N := K+2*(2*L+2)^2
  have hs : 1 ≤ S := by unfold S; linarith
  have hl : 1 ≤ L := by unfold L; nlinarith
  have hL : 0 < L := by linarith
  have hn : K ≤ N := by unfold N; linarith [sq_nonneg (2*L+2)]
  have hN : 0 ≤ N := by linarith
  have he (x : Space) : S * eps L x ≤ 1 := by
    rw [eps,← div_eq_mul_inv,div_le_iff₀ (radius_pos hL x),one_mul]
    exact Real.le_sqrt_of_sq_le (adj_bounds hL x).1
  have hb (x) : 0 ≤ level L N x := by unfold level; positivity
  have cmp' (x) := cmp (eps L x) (angle L x) (level L N x)
    (eps_pos hL x) (le_trans (mul_le_mul_of_nonneg_right (show A ≤ S by unfold S; linarith)
      (eps_pos hL x).le) (he x)) (angle_abs hL x) (hb x)
  have hsmall (x) (h : V P Q L N x ≤ 1) : level L N x ≤ 2 := by
    have ht : level L N x < 3/2 := lt_of_not_ge fun h' => (cmp' x).2.2.1 h' |>.not_ge h
    linarith
  have hc (x) (h : V P Q L N x ≤ 1) (D) (hd : rad x ≤ D) :
      N + x 0 ^ 2 ≤ 2*(D+(L+1))^2 :=
    coordinate_bound hL ((level_bound hl hN x).trans (hsmall x h))
      ((adj_bounds hL x).2.2.trans (by gcongr))
  obtain ⟨cv,cu⟩ := smooth_values P Q hL N
  refine ⟨V P Q L N,datum P Q L,cv,cu,fun x => (cmp' x).1,fun x => (cmp' x).2.1,
    fun x => (cmp' x).2.2.2.2,?_,?_,?_,?_,?_⟩
  · intro x hx
    have hh : L+1 < rad x := by
      by_contra! h
      have hz := hc x hx _ h
      unfold N at hz
      linarith only [hz,hK,sq_nonneg (x 0)]
    have h2 := hsmall x hx
    have hd := abs_le.mpr (show -2 ≤ level L N x ∧ level L N x ≤ 2 by
      constructor <;> linarith [hb x])
    obtain ⟨hg,hl',hm,hc1,hc2,_⟩ := coeff _ (angle L x+level L N x) hd
      ((abs_add_le _ _).trans (by linarith [angle_abs hL x]))
    have hr := eps_pos hL x
    have hb' : K * eps L x ^ 4 ≤ level L N x :=
      le_trans (mul_le_mul_of_nonneg_right (by linarith [sq_nonneg (x 0)]) (by positivity))
        (level_bound hl hN x)
    have hk : K*eps L x ≤ 1 := le_trans
      (mul_le_mul_of_nonneg_right (show K ≤ S by unfold S; linarith) hr.le) (he x)
    rw [lap_V P Q N hL hh]
    have hn' := neg _ (phase L N x) _ _ _ _ _ hr hk hb' h2 hc1 hc2 hg hl' hm
    rw [phase_eq] at hn' ⊢
    exact hn'
  · intro D
    have cr : Continuous rad := (quad_cd _).continuous
    refine compact_rad (D := D) (C := 2*(D+(L+1))^2)
      ((isClosed_le cr continuous_const).inter (isClosed_le cv.continuous continuous_const))
      (fun _ h => h.1) ?_
    intro x hx
    exact (le_add_of_nonneg_left hN).trans (hc x hx.2 _ hx.1)
  · intro x y hy hy'
    simp only [datum,angle,eps,radius,adjusted,hy,hy']
  · intro x y hy hy'
    simp only [datum,Residual.base,angle,eps,radius,adjusted,hy,hy',neg_mul,neg_div,
      Residual.core_neg,mul_neg]
  · obtain ⟨x,hx,ha,hh⟩ := sample_point hL hN
    exact ⟨x,hx,(cmp' x).2.2.2.1 ha hh⟩
end Horizontal

namespace Horizontal
open Screen Real

lemma directional_cont {v : Space → ℝ} (hv : ContDiff ℝ 2 v) (d : Space) :
    Continuous (fun x : Space => deriv (deriv (fun t : ℝ => v (x + t • d))) 0) := by
  have h2 : ContDiff ℝ 1 (fderiv ℝ v) := hv.fderiv_right (by norm_num)
  have hc := h2.continuous_fderiv one_ne_zero
  have eq (x : Space) : deriv (deriv (fun t : ℝ => v (x + t • d))) 0 =
      fderiv ℝ (fderiv ℝ v) x d d := by
    have hl (t : ℝ) : HasDerivAt (fun s : ℝ => x + s • d) d t := by
      simpa using (((hasDerivAt_id t).smul_const d).const_add x)
    have h1 (t : ℝ) := (hv.differentiable (by norm_num) (x+t • d)).hasFDerivAt.comp_hasDerivAt t (hl t)
    have he : deriv (fun t : ℝ => v (x + t • d)) = fun t => fderiv ℝ v (x + t • d) d :=
      funext fun t => (h1 t).deriv
    rw [he]
    have h3 := ((h2.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt 0 (hl 0)).clm_apply
      (hasDerivAt_const (0 : ℝ) d)
    simpa using h3.deriv
  simp_rw [eq]
  fun_prop

lemma lap_cont {v : Space → ℝ} (hv : ContDiff ℝ 2 v) : Continuous (lap v) :=
  continuous_finsetSum _ (fun i _ => directional_cont hv (dir i))

def vertical (v : Space → ℝ) (x : Space) := deriv (deriv (fun t : ℝ => v (x + t • axis))) 0

def liftUp (v : Space → ℝ) (δ : ℝ) (x : Space) := v x + δ * rad x

lemma lift_cd {v : Space → ℝ} (hv : ContDiff ℝ 2 v) (δ) :
    ContDiff ℝ 2 (liftUp v δ) := hv.add (contDiff_const.mul (quad_cd _))

lemma lift_lap {v : Space → ℝ} (hv : ContDiff ℝ 2 v) (δ) (x) :
    lap (liftUp v δ) x = lap v x + 16*δ := by
  have eq (i : Fin 8) (t : ℝ) :
      line x rad i t = rad x + (2*x i.succ*t+t^2) := by
    unfold line
    rw [rad_sum,rad_sum,← sub_eq_iff_eq_add',← Finset.sum_sub_distrib,Finset.sum_eq_single i]
    · simp [dir]; ring
    · intro j _ hj
      simp [dir,hj]
    · simp
  have dd (i : Fin 8) : second x (liftUp v δ) i = second x v i + 2*δ := by
    have cd : ContDiff ℝ 2 (line x v i) := by unfold line; fun_prop
    have dl (t : ℝ) : HasDerivAt (line x rad i) (2*x i.succ+2*t) t := by
      rw [funext (eq i)]
      apply ((((hasDerivAt_id' t).const_mul (2*x i.succ)).add
        (hasDerivAt_pow 2 t)).const_add (rad x)).congr_deriv
      simp
    have hl : deriv (line x (liftUp v δ) i) =
        fun t => deriv (line x v i) t + δ * (2*x i.succ+2*t) := by
      funext t
      exact ((cd.differentiable (by norm_num) t).hasDerivAt.add ((dl t).const_mul δ)).deriv
    have hv' : ContDiff ℝ 1 (deriv (line x v i)) := ContDiff.deriv' (n := 1) cd
    unfold second
    rw [hl]
    have h := ((hv'.differentiable one_ne_zero 0).hasDerivAt.add
      ((((hasDerivAt_id' (0:ℝ)).const_mul 2).const_add (2*x i.succ)).const_mul δ)).deriv
    simpa [mul_comm] using! h
  simp [lap,dd,Finset.sum_add_distrib]
  ring

def stretch (s : ℝ) (x : Space) := shift x (s*(x 0-6)-x 0)

@[simp] lemma stretch_zero (s : ℝ) (x : Space) : stretch s x 0 = s*(x 0-6) := by
  rw [stretch,shift_coord]
  ring
@[simp] lemma stretch_succ (s : ℝ) (x : Space) (i : Fin 8) : stretch s x i.succ = x i.succ := by
  simp [stretch,shift,axis]

lemma stretch_cd (s : ℝ) : ContDiff ℝ 2 (stretch s) := by unfold stretch shift; fun_prop

lemma stretch_lap {v : Space → ℝ} (hv : ContDiff ℝ 2 v) (s : ℝ) (x) :
    Δ (v ∘ stretch s) x = vertical v (stretch s x) * s^2 + lap v (stretch s x) := by
  have eh (i : Fin 8) (t : ℝ) :
      stretch s (x + t • dir i) = stretch s x + t • dir i := by
    ext j
    cases j using Fin.cases with
    | zero => simp [dir]
    | succ j => simp
  have ev (t : ℝ) : stretch s (x + t • axis) = stretch s x + (s*t) • axis := by
    ext j
    cases j using Fin.cases with
    | zero => simp [axis]; ring
    | succ j => simp [axis]
  rw [trace_lines (hv.comp (stretch_cd s)),Fin.sum_univ_succ]
  simp only [EuclideanSpace.basisFun_apply,Function.comp_apply]
  congr 1
  · change deriv (deriv (fun t : ℝ => v (stretch s (x+t • axis)))) 0 = _
    simp_rw [ev]
    let f := fun t : ℝ => v (stretch s x + t • axis)
    change deriv (deriv (fun t => f (s*t))) 0 = deriv (deriv f) 0 * s^2
    rw [show deriv (fun t => f (s*t)) = fun t => s * deriv f (s*t) from
      funext fun t => deriv_comp_mul_left s f t,deriv_const_mul_field,deriv_comp_mul_left]
    simp [smul_eq_mul]
    ring
  · apply Finset.sum_congr rfl
    intro i _
    change deriv (deriv (fun t : ℝ => v (stretch s (x+t • dir i)))) 0 = _
    simp_rw [eh]
    rfl
end Horizontal


namespace Horizontal
open Screen Real

def weight (H : ℝ) (x : Space) := smoothTransition (rad x-H)

lemma weight_range (H x) : weight H x ∈ Icc (0 : ℝ) 1 :=
  ⟨smoothTransition.nonneg _,smoothTransition.le_one _⟩

lemma weight_cd (H : ℝ) : ContDiff ℝ 1 (weight H) :=
  smoothTransition.contDiff.comp (((quad_cd _).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).sub
    contDiff_const)

lemma weight_eq {H : ℝ} {x} (h : H+1 ≤ rad x) : weight H x = 1 :=
  smoothTransition.one_of_one_le (by linarith)

lemma select_lift {v u : Space → ℝ} (h : Walls v u) {H} (hh : 10 ≤ H)
    {p} (hp : v p < 0) :
    ∃ y : Space → ℝ, ContDiff ℝ 2 y ∧ IsCompact {x | y x ≤ 1} ∧
      (∀ x, -1 < y x) ∧ y p < 0 ∧
      ∀ x, y x ≤ 1 → (1-weight H x)*cubic (y x)+weight H x*cubic (u x) < 2*y x-lap y x := by
  let F (δ : ℝ) (x : Space) := 2*liftUp v δ x - (lap v x+16*δ) -
    ((1-weight H x)*cubic (liftUp v δ x)+weight H x*cubic (u x))
  have hs (x) (hx : v x ≤ 1) : 0 < F 0 x := by
    have ho := cubic_order (h.ub x).le (abs_le.mpr ⟨(h.lower x).le,hx⟩) (h.order x).le
    have hm := mul_le_mul_of_nonneg_left ho (weight_range H x).1
    simp only [F,liftUp,zero_mul,mul_zero,add_zero]
    unfold cubic at hm ⊢
    linarith only [hm,h.strict x hx]
  have hc : Continuous (fun z : ℝ × Space => F z.1 z.2) := by
    have cu := h.cu.continuous
    have cv := h.cv.continuous
    have cl := lap_cont h.cv
    have cw := (weight_cd H).continuous
    have cr : Continuous rad := (quad_cd _).continuous
    unfold F liftUp cubic
    fun_prop
  have ev : ∀ᶠ δ in 𝓝 (0:ℝ), ∀ x ∈ {x | rad x ≤ H+1 ∧ v x ≤ 1}, 0 < F δ x :=
    (h.compact (H+1)).eventually_forall_of_forall_eventually (P := fun δ x => 0 < F δ x)
      (fun x hx => hc.continuousAt.eventually (lt_mem_nhds (hs x hx.2)))
  have evp : ∀ᶠ δ in 𝓝 (0:ℝ), liftUp v δ p < 0 := by
    have c : Continuous (fun δ => liftUp v δ p) := by unfold liftUp; fun_prop
    exact c.continuousAt.eventually (gt_mem_nhds (by simpa [liftUp] using hp : liftUp v 0 p < 0))
  obtain ⟨δ,⟨e,ep⟩,hδ⟩ := (((ev.and evp).filter_mono (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).and
    self_mem_nhdsWithin).exists
  change 0 < δ at hδ
  have hy (x) : v x ≤ liftUp v δ x :=
    le_add_of_nonneg_right (mul_nonneg hδ.le (rad_nonneg x))
  refine ⟨liftUp v δ,lift_cd h.cv δ,?_,fun x => (h.lower x).trans_le (hy x),ep,?_⟩
  · apply (h.compact (2/δ)).of_isClosed_subset
      (isClosed_le (lift_cd h.cv δ).continuous continuous_const)
    intro x hx
    change liftUp v δ x ≤ 1 at hx
    refine ⟨(le_div_iff₀ hδ).mpr ?_, (hy x).trans hx⟩
    unfold liftUp at hx
    linarith [h.lower x]
  · intro x hx
    rw [lift_lap h.cv,← sub_pos]
    change 0 < F δ x
    have hx' := (hy x).trans hx
    by_cases hr : rad x ≤ H+1
    · exact e x ⟨hr,hx'⟩
    have a := hs x hx'
    have he := weight_eq (le_of_not_ge hr)
    simp only [F,he,sub_self,zero_mul,one_mul,zero_add,liftUp,mul_zero,add_zero] at a ⊢
    nlinarith only [a,mul_nonneg hδ.le (show 0 ≤ rad x-8 by linarith)]

end Horizontal


namespace Horizontal
open Screen Real

lemma quad_shift (w x t) : quad w (shift x t) = quad w x := by
  simp [quad,shift,axis]
lemma rad_shift (x t) : rad (shift x t) = rad x := quad_shift _ _ _
lemma skew_shift (x t) : skew (shift x t) = skew x := quad_shift _ _ _

lemma refl_zero (x) : horizReflCLM x 0 = x 0 := by simp [horizReflCLM]; ring
lemma quad_refl (w x) : quad w (horizReflCLM x) = quad w x := by
  simp [quad,horizReflCLM]

def permutation : Fin 9 → Fin 9 := ![0,5,6,7,8,1,2,3,4]

def flipBlocks (x : Space) : Space := WithLp.toLp 2 fun i => -x (permutation i)

lemma flip_inv (x) : flipBlocks (flipBlocks x) = x := by
  ext i
  have hi : permutation (permutation i) = i := by fin_cases i <;> rfl
  change - -x (permutation (permutation i)) = _
  rw [hi,neg_neg]

lemma flip_rad (x) : rad (flipBlocks x) = rad x := by
  rw [rad_sum,rad_sum]
  simp only [Fin.sum_univ_succ]
  change (-x 5)^2+((-x 6)^2+((-x 7)^2+((-x 8)^2+((-x 1)^2+((-x 2)^2+((-x 3)^2+
    ((-x 4)^2+0))))))) = x 1^2+(x 2^2+(x 3^2+(x 4^2+(x 5^2+(x 6^2+(x 7^2+(x 8^2+0)))))))
  ring

lemma flip_skew (x) : skew (flipBlocks x) = -skew x := by
  norm_num [skew,quad,sign,Fin.sum_univ_succ]
  simp [flipBlocks,permutation]
  ring

def flipIso : Space ≃ₗᵢ[ℝ] Space where
  toFun := flipBlocks
  invFun := flipBlocks
  left_inv := flip_inv
  right_inv := flip_inv
  map_add' := by intro x y; ext i; simp [flipBlocks,add_comm]
  map_smul' := by intro c x; ext i; simp [flipBlocks]
  norm_map' := by
    intro x
    have h := norm_eq (flipBlocks x)
    rw [flip_rad,show flipBlocks x 0 = -x 0 from rfl,neg_sq,← norm_eq] at h
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

def clip (R z : ℝ) := z-z*smoothTransition (z^2-R)

lemma clip_neg (R z) : clip R (-z) = -clip R z := by rw [clip,neg_sq,clip]; ring
lemma clip_eq {R z : ℝ} (hz : z^2 ≤ R) : clip R z = z := by
  simp [clip,smoothTransition.zero_of_nonpos (sub_nonpos.mpr hz)]

lemma clip_slope (R z t : ℝ) (ht : 0 ≤ t) : clip R (z+t) - clip R z ≤ t := by
  have aux (a b : ℝ) (h : a ≤ b) (ha : 0 ≤ a) :
      a*smoothTransition (a^2-R) ≤ b*smoothTransition (b^2-R) :=
    mul_le_mul h (smoothTransition.monotone (by gcongr)) (smoothTransition.nonneg _)
      (ha.trans h)
  unfold clip
  rcases le_total 0 z with h|h
  · linarith [aux z (z+t) (by linarith) h]
  rcases le_total (z+t) 0 with h'|h'
  · have hh := aux (-(z+t)) (-z) (by linarith) (by linarith)
    rw [neg_sq,neg_sq] at hh
    linarith
  · linarith [mul_nonpos_of_nonpos_of_nonneg h (smoothTransition.nonneg (z^2-R)),
      mul_nonneg h' (smoothTransition.nonneg ((z+t)^2-R))]

lemma clip_cd (R) : ContDiff ℝ 1 (clip R) :=
  contDiff_id.sub (contDiff_id.mul (smoothTransition.contDiff.comp
    ((contDiff_id.pow 2).sub contDiff_const)))

lemma clip_bound (R) : ∃ C : ℝ, ∀ t, |clip R t| ≤ C := by
  refine ⟨|R|+2,fun t => ?_⟩
  by_cases ht : R+1 ≤ t^2
  · rw [clip,smoothTransition.one_of_one_le (by linarith : 1 ≤ t^2-R)]
    simp
    positivity
  · have h := mul_le_mul_of_nonneg_left (show |1-smoothTransition (t^2-R)| ≤ 1 by
      rw [abs_of_nonneg (sub_nonneg.mpr (smoothTransition.le_one _))]
      linarith [smoothTransition.nonneg (t^2-R)]) (abs_nonneg t)
    rw [clip,← mul_one_sub,abs_mul]
    nlinarith [le_abs_self R,sq_abs t,sq_nonneg (|t|-1)]
end Horizontal


namespace Horizontal
open Screen Real

def unq (u : ℝ) := log ((1+u)/(1-u)) / √2

lemma unq_neg (u) : unq (-u) = -unq u := by
  rw [unq,unq,sub_neg_eq_add,← sub_eq_add_neg,show (1-u)/(1+u) = ((1+u)/(1-u))⁻¹ by rw [inv_div],log_inv,neg_div]

lemma q_unq {u : ℝ} (hu : |u| < 1) : q (unq u) = u := by
  obtain ⟨a,b⟩ := abs_lt.mp hu
  have h1 : 0 < 1+u := by linarith
  have h2 := sub_pos.mpr b
  rw [q,unq,mul_div_cancel₀ _ (by positivity : √2 ≠ 0),exp_log (by positivity)]
  field_simp
  ring

structure Offset (g : Space → ℝ) : Prop where
  cg : ContDiff ℝ 1 g
  bound : ∃ C : ℝ, ∀ x, |g x| ≤ C
  inv : Invariant g
  even : ∀ x, g (horizReflCLM x) = g x
  odd : ∀ x, g (flipIso x) = -g x

theorem offset_exists {v u : Space → ℝ} (h : Walls v u) {K : Set Space} (hk : IsCompact K) :
    ∃ g, Offset g ∧ ∀ x ∈ K, q (g x) = u x := by
  have cr : Continuous rad := (quad_cd _).continuous
  obtain ⟨D,hD⟩ := hk.exists_bound_of_continuousOn cr.continuousOn
  let g (x : Space) := (1-weight D x)*unq (u x)
  have cg : ContDiff ℝ 1 g := by
    have cu : ContDiff ℝ 1 u := h.cu.of_le (by norm_num)
    have ha (x) : 0 < 1+u x := by linarith [(abs_lt.mp (h.ub x)).1]
    have hb (x) : 0 < 1-u x := sub_pos.mpr (abs_lt.mp (h.ub x)).2
    have cl : ContDiff ℝ 1 (fun x => log ((1+u x)/(1-u x))) :=
      ((contDiff_const.add cu).div (contDiff_const.sub cu) (fun x => (hb x).ne')).log
        (fun x => (div_pos (ha x) (hb x)).ne')
    exact (contDiff_const.sub (weight_cd D)).mul (cl.div_const _)
  have ig : Invariant g := by
    intro x t
    simp only [g,weight,rad_shift,h.symm x _ (rad_shift x t) (skew_shift x t)]
  refine ⟨g,⟨cg,?_,ig,?_,?_⟩,?_⟩
  · have hb : IsCompact {x : Space | rad x ≤ D+1 ∧ x 0 ^ 2 ≤ 0} :=
      compact_rad (C := 0) (D := D+1) ((isClosed_le cr continuous_const).inter
        (isClosed_le (show Continuous (fun x : Space => x 0 ^ 2) by fun_prop) continuous_const)) (fun _ e => e.1) (fun _ e => e.2)
    obtain ⟨C,hC⟩ := hb.exists_bound_of_continuousOn cg.continuous.continuousOn
    refine ⟨max C 0,fun x => ?_⟩
    by_cases hx : D+1 ≤ rad x
    · simp [g,weight_eq hx]
    · have e := hC (shift x (-x 0)) (by
        exact ⟨by rw [rad_shift]; exact le_of_not_ge hx,by simp⟩)
      rw [ig,Real.norm_eq_abs] at e
      exact e.trans (le_max_left _ _)
  · intro x
    have hr : rad (horizReflCLM x) = rad x := quad_refl _ x
    simp only [g,weight,hr,h.symm x _ hr (quad_refl _ x)]
  · intro x
    have hr : rad (flipIso x) = rad x := flip_rad x
    simp only [g,weight,hr,h.odd x _ hr (flip_skew x),unq_neg,mul_neg]
  · intro x hx
    have e := hD x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (rad_nonneg x)] at e
    simp [g,weight,smoothTransition.zero_of_nonpos (sub_nonpos.mpr e),q_unq (h.ub x)]

def perturb (g : Space → ℝ) (s R : ℝ) (x : Space) := g x - (1-s^2)*clip R (x 0)

theorem setup_exists {g : Space → ℝ} (hg : Offset g) (j : ℕ) {H : ℝ}
    (hh : (j+1 : ℝ)^2 ≤ H) (hH : 10 ≤ H) {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1) (R) :
    ∃ M, Setup j (weight H) (perturb g s R) M := by
  obtain ⟨C,hC⟩ := hg.bound
  obtain ⟨E,hE⟩ := clip_bound R
  let M := max ((s^2)⁻¹) (C + |1-s^2| * E)
  have hm : (s^2)⁻¹ ≤ M := le_max_left _ _
  have hp : 0 ≤ M := le_trans (by positivity) hm
  refine ⟨M,hp,weight_cd H,?_,weight_range H,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact hg.cg.sub (contDiff_const.mul ((clip_cd R).comp (show ContDiff ℝ 1 (fun x : Space => x 0) by fun_prop)))
  · intro x
    unfold perturb
    refine (abs_sub _ _).trans (le_trans ?_ (le_max_right _ _))
    rw [abs_mul]
    exact add_le_add (hC x) (mul_le_mul_of_nonneg_left (hE _) (abs_nonneg _))
  · intro x t
    rw [weight,rad_shift,weight]
  · intro x t ht
    have h1 : s^2*t ≤ t + perturb g s R (shift x t) - perturb g s R x := by
      simp only [perturb,hg.inv x t,shift_coord]
      linarith only [mul_le_mul_of_nonneg_left (clip_slope R (x 0) t ht)
        (show 0 ≤ 1-s^2 by nlinarith)]
    calc
      t = (s^2)⁻¹*(s^2*t) := (inv_mul_cancel_left₀ (by positivity : s^2 ≠ 0) _).symm
      _ ≤ (M+1)*(s^2*t) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)
  · refine ⟨point (H+1),weight_eq ?_⟩
    rw [(point_coord _).2.1]
    nlinarith
  · let K := {x : Space | rad x ≤ H+1 ∧ x 0 ^ 2 ≤ (M+6)^2}
    have cr : Continuous rad := (quad_cd _).continuous
    refine ⟨K,compact_rad (D := H+1) (C := (M+6)^2) ((isClosed_le cr continuous_const).inter
      (isClosed_le (show Continuous (fun x : Space => x 0 ^ 2) by fun_prop) continuous_const)) (fun _ h => h.1) (fun _ h => h.2),?_⟩
    intro x hx
    by_cases he : H+1 ≤ rad x
    · exact Or.inl (weight_eq he)
    right
    by_contra! hh'
    exact hx ⟨le_of_not_ge he,by nlinarith [hh'.1,hh'.2]⟩
  · intro x hx
    apply smoothTransition.zero_of_nonpos
    nlinarith [norm_eq x,norm_nonneg x,sq_nonneg (x 0)]
  · intro x
    rw [weight,show rad (horizReflCLM x) = rad x from quad_refl _ _,weight]
  · intro x
    rw [perturb,hg.even,refl_zero,perturb]
  · refine ⟨flipIso,fun _ => rfl,fun x => ?_,fun x => ?_⟩
    · rw [weight,show rad (flipIso x) = rad x from flip_rad x,weight]
    · rw [perturb,perturb,hg.odd,show flipIso x 0 = -x 0 from rfl,clip_neg]
      ring
end Horizontal


namespace Horizontal
open Screen Real

lemma stretch_back {s : ℝ} (hs : 0 < s) (x : Space) :
    6 + stretch s x 0 / s = x 0 := by
  rw [stretch_zero,mul_div_cancel_left₀ _ hs.ne']
  ring

lemma stretch_compact {s : ℝ} (hs : 0 < s) {K : Set Space} (hk : IsCompact K) :
    IsCompact (stretch s ⁻¹' K) := by
  let back (x : Space) := shift x (6+x 0/s-x 0)
  have hb : Continuous back := by unfold back shift; fun_prop
  apply (hk.image hb).of_isClosed_subset (hk.isClosed.preimage (stretch_cd s).continuous)
  intro x hx
  refine ⟨stretch s x,hx,?_⟩
  ext i
  cases i using Fin.cases with
  | zero => unfold back; rw [shift_coord,stretch_back hs]; ring
  | succ j => simp [back,shift,axis]

lemma select_s {H : ℝ} {y g : Space → ℝ} (cy : ContDiff ℝ 2 y) (cg : ContDiff ℝ 1 g)
    (hk : IsCompact {x | y x ≤ 1})
    (hi : ∀ x, y x ≤ 1 → (1-weight H x)*cubic (y x) + weight H x*cubic (q (g x))
      < 2*y x - lap y x) :
    ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧ ∀ x, y x ≤ 1 →
      (1-weight H x)*cubic (y x) + weight H x*cubic (q (g x + s*x 0 + 6*s^2))
      < 2*y x - (vertical y x*s^2+lap y x) := by
  let f (s : ℝ) (x : Space) := 2*y x - (vertical y x*s^2+lap y x) -
    ((1-weight H x)*cubic (y x) + weight H x*cubic (q (g x + s*x 0 + 6*s^2)))
  have cf : Continuous (fun z : ℝ × Space => f z.1 z.2) := by
    have cv : Continuous (vertical y) := directional_cont cy axis
    have cl := lap_cont cy
    have cw := (weight_cd H).continuous
    have cq := q_smooth.continuous
    have c1 := cy.continuous
    have c2 := cg.continuous
    unfold f cubic
    fun_prop
  have ev : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ x ∈ {x | y x ≤ 1}, 0 < f s x := by
    refine hk.eventually_forall_of_forall_eventually (P := fun s x => 0 < f s x) ?_
    intro x hx
    have h0 : 0 < f 0 x := by simpa [f] using sub_pos.mpr (hi x hx)
    exact cf.continuousAt.eventually (lt_mem_nhds h0)
  have ev' : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s ∧ s ≤ 1 ∧ ∀ x ∈ {x | y x ≤ 1}, 0 < f s x := by
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (gt_mem_nhds (zero_lt_one : (0:ℝ) < 1)),
      nhdsWithin_le_nhds ev] with s hs h1 h
    exact ⟨hs,h1.le,h⟩
  obtain ⟨s,hs,h1,h⟩ := ev'.exists
  exact ⟨s,hs,h1,fun x hx => sub_pos.mp (h x hx)⟩

end Horizontal


namespace Horizontal
open Screen Real

theorem barriers_of_walls {v u : Space → ℝ} (h : Walls v u) : Barriers := by
  obtain ⟨p,hp,hv⟩ := h.sample
  refine ⟨shift p 6,by simp [hp],?_⟩
  intro j
  let H := ((j:ℝ)+1)^2+10
  have hH : 10 ≤ H := by unfold H; linarith [sq_nonneg ((j:ℝ)+1)]
  obtain ⟨y,cy,hk,hy,hp',hi⟩ := select_lift h hH hv
  obtain ⟨g,hg,hq⟩ := offset_exists h hk
  obtain ⟨s,hs,hs',he⟩ := select_s (H := H) cy hg.cg hk
    (fun x hx => by rw [hq x hx]; exact hi x hx)
  have cb : Continuous (fun x : Space => (6+x 0/s)^2) := by fun_prop
  obtain ⟨R,hR⟩ := hk.exists_bound_of_continuousOn cb.continuousOn
  obtain ⟨M,hm⟩ := setup_exists hg j (by unfold H; linarith : ((j:ℝ)+1)^2 ≤ H) hH hs hs' R
  refine ⟨weight H,perturb g s R,M,y ∘ stretch s,stretch s ⁻¹' {x | y x ≤ 1},hm,
    stretch_compact hs hk,cy.comp (stretch_cd s),?_,fun x => hy _,?_,?_⟩
  · intro x hx
    exact (lt_of_not_ge (show ¬ y (stretch s x) ≤ 1 from hx)).le
  · intro x hx
    change y (stretch s x) < 1 at hx
    have hr := hR (stretch s x) hx.le
    rw [stretch_back hs,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)] at hr
    have ha : x 0 + perturb g s R x = g (stretch s x) + s*stretch s x 0 + 6*s^2 := by
      rw [perturb,clip_eq hr,stretch_zero,stretch,hg.inv]
      ring
    have hw : weight H (stretch s x) = weight H x := by rw [weight,stretch,rad_shift,weight]
    have e := he (stretch s x) hx.le
    rw [hw] at e
    rw [blend,ha,stretch_lap cy]
    exact e
  · have eq : stretch s (shift p 6) = p := by
      ext i
      cases i using Fin.cases with
      | zero => simp [hp]
      | succ i => simp [shift,axis]
    rw [Function.comp_apply,eq]
    linarith only [hp']
end Horizontal

end
end DG

theorem OMA.solution : type_of% @DeGiorgi.DeGiorgi_ge_nine := by
  obtain ⟨v,u,h⟩ := DG.Horizontal.exists_walls
  exact @DG.Screen.of_barriers (DG.Horizontal.barriers_of_walls h)
