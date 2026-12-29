import OMAStatements.S_mo_462318
import Mathlib

/-!
# 球面双 Lipschitz 同胚的稳定分解

前半部分合入上游 `mo-462318.R1`、`mo-462318.R1.H1` 和 `mo-462318.R1.H2` 的证明，
各自的作者标注保留在对应段落中。后半部分直接证明局部稳定性 `H3`。

证明的关键在于构造有界的周期浸入族。其首尾两张坐标图相差一个二倍伸缩。
把一致趋于恒等的双 Lipschitz 同胚拉回这些坐标图，在有限多个参数区间上做拼接，
再将拼接得到的薄层映射按二的整数次幂复制到上半空间。下半空间取恒等映射。
最后在一个坐标邻域内与给定映射相等，从而得到两个各自固定非空开集的因子。
-/

/-!
Local-to-global reduction for the bi-Lipschitz stable homeomorphism theorem on spheres

We reduce `OMA.S_mo_462318.main` to three standard components:
- Dimension `0` is proved directly.
- `H1`: Dimension `1` (the circle `Sph 1`).
- `H2`: For `n >= 2`, every globally bi-Lipschitz `TopStable` permutation of `EuclideanSpace ℝ (Fin n)`
  is Frechet differentiable at some point with strictly positive Jacobian determinant
  (Rademacher differentiability plus orientation preservation).
- `H3`: For `n >= 2`, every `K`-bi-Lipschitz permutation of `EuclideanSpace ℝ (Fin n)` that is
  sufficiently `C^0`-close to the identity on the unit ball is `LipStable`
  (the Sullivan-Tukia-Vaisala local bi-Lipschitz stabilization principle).

The reduction itself proves:
1. Dimension `0` directly.
2. Exact chordal-distance identities for stereographic projection and the global bi-Lipschitz
   correspondence between pole-fixing bi-Lipschitz maps on `Sph n` and bi-Lipschitz maps on `ℝ^n`.
3. Radial-cutoff Banach-contraction pushes on `ℝ^n`, giving transitivity of bi-Lipschitz open-fixing
   maps on `Sph n` (`n >= 1`) and descent of `TopStable` from `Sph n` to `ℝ^n` (`n >= 2`) via
   two-segment avoidance paths.
4. `LipStable` for all orientation-preserving affine maps on `ℝ^n` (translations, transvections,
   positive diagonal scalings, and `GL^+(n, ℝ)` via `Matrix.diagonal_transvection_induction`).
5. Rescaling around the differentiability point from `H2` to match `H3`.

-- Credit: @bigdegenenergy
-/

open OMA.S_mo_462318

namespace OMA.R_mo_462318_R1

private abbrev Euc (n : ℕ) : Type := EuclideanSpace ℝ (Fin n)

/-! Section 0: Elementary real inequalities -/

private lemma abs_max_zero_sub_le (a b : ℝ) : |max (0 : ℝ) a - max 0 b| ≤ |a - b| := by
  rw [max_comm 0 a, max_comm 0 b]
  exact abs_max_sub_max_le_abs a b 0

private lemma abs_min_const_sub_le (c a b : ℝ) : |min c a - min c b| ≤ |a - b| := by
  rw [abs_le]
  constructor <;>
  · rcases le_total c a with ha | ha <;> rcases le_total c b with hb | hb <;>
      simp only [min_eq_left, min_eq_right, ha, hb] <;>
      linarith [le_abs_self (a - b), neg_le_abs (a - b)]

/-! Section 1: Basic group properties -/

private lemma isHomeo_of_isBiLipschitz {X : Type} [PseudoMetricSpace X] {g : Equiv.Perm X}
    (hg : IsBiLipschitz g) : IsHomeo g := by
  rcases hg with ⟨K, h1, h2⟩
  exact ⟨h1.continuous, h2.continuous⟩

private lemma isHomeo_inv {X : Type} [TopologicalSpace X] {g : Equiv.Perm X} (hg : IsHomeo g) :
    IsHomeo g⁻¹ := ⟨hg.2, hg.1⟩

private lemma isHomeo_mul {X : Type} [TopologicalSpace X] {f g : Equiv.Perm X}
    (hf : IsHomeo f) (hg : IsHomeo g) : IsHomeo (f * g) :=
  ⟨hf.1.comp hg.1, hg.2.comp hf.2⟩

private lemma isBiLipschitz_one {X : Type} [PseudoMetricSpace X] : IsBiLipschitz (1 : Equiv.Perm X) :=
  ⟨1, LipschitzWith.id, LipschitzWith.id⟩

private lemma isBiLipschitz_inv {X : Type} [PseudoMetricSpace X] {g : Equiv.Perm X}
    (hg : IsBiLipschitz g) : IsBiLipschitz g⁻¹ := by
  rcases hg with ⟨K, h1, h2⟩
  exact ⟨K, h2, h1⟩

private lemma isBiLipschitz_mul {X : Type} [PseudoMetricSpace X] {f g : Equiv.Perm X}
    (hf : IsBiLipschitz f) (hg : IsBiLipschitz g) : IsBiLipschitz (f * g) := by
  rcases hf with ⟨Kf, hf1, hf2⟩
  rcases hg with ⟨Kg, hg1, hg2⟩
  refine ⟨Kf * Kg, ?_, ?_⟩
  · exact hf1.comp hg1
  · rw [mul_comm]; exact hg2.comp hf2

private lemma fixesOpen_inv {X : Type} [TopologicalSpace X] {g : Equiv.Perm X}
    (hg : FixesOpen g) : FixesOpen g⁻¹ := by
  rcases hg with ⟨U, hU, hne, hfix⟩
  refine ⟨U, hU, hne, fun x hx => ?_⟩
  change g.symm x = x
  rw [Equiv.symm_apply_eq]
  exact (hfix x hx).symm

private lemma fixesOpen_conj {X : Type} [TopologicalSpace X] {h g : Equiv.Perm X}
    (hh : IsHomeo h) (hg : FixesOpen g) : FixesOpen (h * g * h⁻¹) := by
  rcases hg with ⟨U, hU, ⟨u, hu⟩, hfix⟩
  refine ⟨h.symm ⁻¹' U, hU.preimage hh.2, ⟨h u, by simpa using hu⟩, fun x hx => ?_⟩
  change h (g (h.symm x)) = x
  rw [hfix (h.symm x) hx, Equiv.apply_symm_apply]

private lemma topStable_one {X : Type} [TopologicalSpace X] : TopStable (1 : Equiv.Perm X) :=
  ⟨[], by simp, rfl⟩

private lemma topStable_single {X : Type} [TopologicalSpace X] {g : Equiv.Perm X}
    (h1 : IsHomeo g) (h2 : FixesOpen g) : TopStable g :=
  ⟨[g], by simpa using And.intro h1 h2, by simp⟩

private lemma topStable_mul {X : Type} [TopologicalSpace X] {f g : Equiv.Perm X}
    (hf : TopStable f) (hg : TopStable g) : TopStable (f * g) := by
  rcases hf with ⟨lf, hlf, rfl⟩
  rcases hg with ⟨lg, hlg, rfl⟩
  refine ⟨lf ++ lg, ?_, List.prod_append⟩
  intro x hx
  rcases List.mem_append.mp hx with h | h
  · exact hlf x h
  · exact hlg x h

private lemma lipStable_one {X : Type} [PseudoMetricSpace X] : LipStable (1 : Equiv.Perm X) :=
  ⟨[], by simp, rfl⟩

private lemma lipStable_single {X : Type} [PseudoMetricSpace X] {g : Equiv.Perm X}
    (h1 : IsBiLipschitz g) (h2 : FixesOpen g) : LipStable g :=
  ⟨[g], by simpa using And.intro h1 h2, by simp⟩

private lemma lipStable_mul {X : Type} [PseudoMetricSpace X] {f g : Equiv.Perm X}
    (hf : LipStable f) (hg : LipStable g) : LipStable (f * g) := by
  rcases hf with ⟨lf, hlf, rfl⟩
  rcases hg with ⟨lg, hlg, rfl⟩
  refine ⟨lf ++ lg, ?_, List.prod_append⟩
  intro x hx
  rcases List.mem_append.mp hx with h | h
  · exact hlf x h
  · exact hlg x h

private lemma list_prod_reverse_inv {G : Type*} [Group G] (l : List G) :
    (l.reverse.map (·⁻¹)).prod = l.prod⁻¹ := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.reverse_cons, List.map_append, List.prod_append, List.map_singleton,
      List.prod_singleton, ih, List.prod_cons, mul_inv_rev]

private lemma lipStable_inv {X : Type} [PseudoMetricSpace X] {f : Equiv.Perm X}
    (hf : LipStable f) : LipStable f⁻¹ := by
  rcases hf with ⟨l, hl, rfl⟩
  refine ⟨l.reverse.map (·⁻¹), ?_, list_prod_reverse_inv l⟩
  intro g hg
  rcases List.mem_map.mp hg with ⟨x, hx, rfl⟩
  have hx' := hl x (List.mem_reverse.mp hx)
  exact ⟨isBiLipschitz_inv hx'.1, fixesOpen_inv hx'.2⟩

private lemma list_prod_conj {G : Type*} [Group G] (h : G) (l : List G) :
    (l.map (fun g => h * g * h⁻¹)).prod = h * l.prod * h⁻¹ := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.prod_cons, ih]
    group

private lemma lipStable_conj {X : Type} [PseudoMetricSpace X] {h f : Equiv.Perm X}
    (hh : IsBiLipschitz h) (hf : LipStable f) : LipStable (h * f * h⁻¹) := by
  rcases hf with ⟨l, hl, rfl⟩
  refine ⟨l.map (fun g => h * g * h⁻¹), ?_, list_prod_conj h l⟩
  intro x hx
  rcases List.mem_map.mp hx with ⟨g, hg, rfl⟩
  have hgb := hl g hg
  exact ⟨isBiLipschitz_mul (isBiLipschitz_mul hh hgb.1) (isBiLipschitz_inv hh),
    fixesOpen_conj (isHomeo_of_isBiLipschitz hh) hgb.2⟩

private lemma topStable_of_lipStable {X : Type} [PseudoMetricSpace X] {f : Equiv.Perm X}
    (hf : LipStable f) : TopStable f := by
  rcases hf with ⟨l, hl, rfl⟩
  exact ⟨l, fun g hg => ⟨isHomeo_of_isBiLipschitz (hl g hg).1, (hl g hg).2⟩, rfl⟩

private lemma lipStable_of_agree_and_fix {X : Type} [PseudoMetricSpace X] {f g : Equiv.Perm X}
    (hf : IsBiLipschitz f) (hg : IsBiLipschitz g) (hgfix : FixesOpen g)
    (hagree : ∃ V : Set X, IsOpen V ∧ V.Nonempty ∧ ∀ x ∈ V, g x = f x) :
    LipStable f := by
  have h1 : LipStable g := lipStable_single hg hgfix
  have h2 : LipStable (g⁻¹ * f) := by
    refine lipStable_single (isBiLipschitz_mul (isBiLipschitz_inv hg) hf) ?_
    rcases hagree with ⟨V, hV, hne, hag⟩
    refine ⟨V, hV, hne, fun x hx => ?_⟩
    change g.symm (f x) = x
    rw [Equiv.symm_apply_eq]
    exact (hag x hx).symm
  have heq : f = g * (g⁻¹ * f) := by group
  rw [heq]
  exact lipStable_mul h1 h2

/-! Section 2: Dimension 0 -/

private lemma case_zero (f : Equiv.Perm (Sph 0)) (htop : TopStable f) : LipStable f := by
  have hfix_eq_one : ∀ g : Equiv.Perm (Sph 0), FixesOpen g → g = 1 := by
    rintro g ⟨U, -, ⟨u, hu⟩, hfix⟩
    have hgu : g u = u := hfix u hu
    have hcoord : ∀ y : Sph 0, (y : Euc 1) 0 = 1 ∨ (y : Euc 1) 0 = -1 := by
      intro y
      have hy : ‖(y : Euc 1)‖ = 1 := by simp
      have hsq : ((y : Euc 1) 0) ^ 2 = 1 := by
        have h1 := EuclideanSpace.norm_sq_eq (y : Euc 1)
        rw [hy, one_pow, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs] at h1
        exact h1.symm
      exact sq_eq_one_iff.mp hsq
    have h1 : ∀ y : Sph 0, y = u ∨ y = -u := by
      intro y
      rcases hcoord y with hy' | hy' <;> rcases hcoord u with hu' | hu'
      · left; apply Subtype.ext; ext i; fin_cases i; exact hy'.trans hu'.symm
      · right; apply Subtype.ext; ext i; fin_cases i
        change (y : Euc 1) 0 = -((u : Euc 1) 0)
        rw [hy', hu']; norm_num
      · right; apply Subtype.ext; ext i; fin_cases i
        change (y : Euc 1) 0 = -((u : Euc 1) 0)
        rw [hy', hu']
      · left; apply Subtype.ext; ext i; fin_cases i; exact hy'.trans hu'.symm
    ext1 x
    rcases h1 x with rfl | rfl
    · exact hgu
    · rcases h1 (g (-u)) with h | h
      · exfalso
        have hinj : (-u : Sph 0) = u := g.injective (h.trans hgu.symm)
        have hne : (-u : Sph 0) ≠ u := by
          intro heq
          have h0 : (u : Euc 1) 0 = 0 := by
            have := congrArg (fun z : Sph 0 => (z : Euc 1) 0) heq
            change -((u : Euc 1) 0) = (u : Euc 1) 0 at this
            linarith
          rcases hcoord u with hu' | hu' <;> linarith
        exact hne hinj
      · exact h
  rcases htop with ⟨l, hl, rfl⟩
  have hprod : l.prod = 1 := by
    induction l with
    | nil => rfl
    | cons a t ih =>
      have ha : a = 1 := hfix_eq_one a (hl a (by simp)).2
      rw [List.prod_cons, ha, one_mul]
      exact ih (fun g hg => hl g (by simp [hg]))
  rw [hprod]
  exact lipStable_one

/-! Section 3: Stereographic chordal distance identities and BiLip(S^n, v) <-> BiLip(R^n) -/

open scoped InnerProductSpace

private noncomputable def stereoChart {n : ℕ} (v : Sph n) : OpenPartialHomeomorph (Sph n) (Euc n) :=
  letI : Fact (Module.finrank ℝ (Euc (n + 1)) = n + 1) :=
    Fact.mk (@finrank_euclideanSpace_fin ℝ _ (n + 1))
  stereographic' n v

private lemma stereoChart_source {n : ℕ} (v : Sph n) :
    (stereoChart v).source = {v}ᶜ := by
  have : Fact (Module.finrank ℝ (Euc (n + 1)) = n + 1) :=
    Fact.mk (@finrank_euclideanSpace_fin ℝ _ (n + 1))
  exact stereographic'_source v

private lemma stereoChart_target {n : ℕ} (v : Sph n) :
    (stereoChart v).target = Set.univ := by
  have : Fact (Module.finrank ℝ (Euc (n + 1)) = n + 1) :=
    Fact.mk (@finrank_euclideanSpace_fin ℝ _ (n + 1))
  exact stereographic'_target v

private lemma stereo_symm_ne {n : ℕ} (v : Sph n) (u : Euc n) :
    (stereoChart v).symm u ≠ v := by
  have hmem : (stereoChart v).symm u ∈ (stereoChart v).source :=
    (stereoChart v).map_target (by rw [stereoChart_target]; trivial)
  rw [stereoChart_source] at hmem
  exact hmem

private lemma stereo_left_inv_of_ne {n : ℕ} (v : Sph n) {x : Sph n} (hx : x ≠ v) :
    (stereoChart v).symm (stereoChart v x) = x :=
  (stereoChart v).left_inv (by rw [stereoChart_source]; exact hx)

private lemma stereo_right_inv_all {n : ℕ} (v : Sph n) (u : Euc n) :
    stereoChart v ((stereoChart v).symm u) = u :=
  (stereoChart v).right_inv (by rw [stereoChart_target]; trivial)

private lemma stereo_dist_pole {n : ℕ} (v : Sph n) (u : Euc n) :
    dist ((stereoChart v).symm u) v = 4 / Real.sqrt (‖u‖ ^ 2 + 4) := by
  have : Fact (Module.finrank ℝ (Euc (n + 1)) = n + 1) :=
    Fact.mk (@finrank_euclideanSpace_fin ℝ _ (n + 1))
  change dist ((stereographic' n v).symm u) v = 4 / Real.sqrt (‖u‖ ^ 2 + 4)
  set U : (ℝ ∙ (v : Euc (n + 1)))ᗮ ≃ₗᵢ[ℝ] Euc n :=
    (OrthonormalBasis.fromOrthogonalSpanSingleton n (ne_zero_of_mem_unit_sphere v)).repr
  set w : (ℝ ∙ (v : Euc (n + 1)))ᗮ := U.symm u
  have hw_norm : ‖(w : Euc (n + 1))‖ = ‖u‖ := U.symm.norm_map u
  have hvw : ⟪(v : Euc (n + 1)), (w : Euc (n + 1))⟫_ℝ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp w.2
  have hwv : ⟪(w : Euc (n + 1)), (v : Euc (n + 1))⟫_ℝ = 0 := by
    rw [real_inner_comm]; exact hvw
  have hv1 : ‖(v : Euc (n + 1))‖ = 1 := by simp
  have hx1 : ‖((stereographic' n v).symm u : Euc (n + 1))‖ = 1 := by simp
  have hpos : 0 < ‖u‖ ^ 2 + 4 := by positivity
  have hsq : dist ((stereographic' n v).symm u) v ^ 2 = (4 / Real.sqrt (‖u‖ ^ 2 + 4)) ^ 2 := by
    change ‖((stereographic' n v).symm u : Euc (n + 1)) - (v : Euc (n + 1))‖ ^ 2 = _
    rw [norm_sub_sq_real, hx1, hv1]
    have hinner : ⟪((stereographic' n v).symm u : Euc (n + 1)), (v : Euc (n + 1))⟫_ℝ =
        (‖u‖ ^ 2 + 4)⁻¹ * (‖u‖ ^ 2 - 4) := by
      rw [stereographic'_symm_apply]
      change ⟪(‖(w : Euc (n + 1))‖ ^ 2 + 4)⁻¹ • (4 : ℝ) • (w : Euc (n + 1)) +
        (‖(w : Euc (n + 1))‖ ^ 2 + 4)⁻¹ • (‖(w : Euc (n + 1))‖ ^ 2 - 4) • (v : Euc (n + 1)),
        (v : Euc (n + 1))⟫_ℝ = _
      rw [inner_add_left]
      simp only [inner_smul_left, RCLike.conj_to_real]
      rw [hwv, real_inner_self_eq_norm_sq, hv1, hw_norm]
      ring
    rw [hinner, div_pow, Real.sq_sqrt hpos.le]
    field_simp
    ring
  have h1 : 0 ≤ dist ((stereographic' n v).symm u) v := dist_nonneg
  have h2 : 0 ≤ 4 / Real.sqrt (‖u‖ ^ 2 + 4) := by positivity
  nlinarith

private lemma stereo_dist_points {n : ℕ} (v : Sph n) (u₁ u₂ : Euc n) :
    dist ((stereoChart v).symm u₁) ((stereoChart v).symm u₂) =
      4 * dist u₁ u₂ / (Real.sqrt (‖u₁‖ ^ 2 + 4) * Real.sqrt (‖u₂‖ ^ 2 + 4)) := by
  have : Fact (Module.finrank ℝ (Euc (n + 1)) = n + 1) :=
    Fact.mk (@finrank_euclideanSpace_fin ℝ _ (n + 1))
  change dist ((stereographic' n v).symm u₁) ((stereographic' n v).symm u₂) = _
  set U : (ℝ ∙ (v : Euc (n + 1)))ᗮ ≃ₗᵢ[ℝ] Euc n :=
    (OrthonormalBasis.fromOrthogonalSpanSingleton n (ne_zero_of_mem_unit_sphere v)).repr
  set w₁ : (ℝ ∙ (v : Euc (n + 1)))ᗮ := U.symm u₁
  set w₂ : (ℝ ∙ (v : Euc (n + 1)))ᗮ := U.symm u₂
  have hw1 : ‖(w₁ : Euc (n + 1))‖ = ‖u₁‖ := U.symm.norm_map u₁
  have hw2 : ‖(w₂ : Euc (n + 1))‖ = ‖u₂‖ := U.symm.norm_map u₂
  have hww : ⟪(w₁ : Euc (n + 1)), (w₂ : Euc (n + 1))⟫_ℝ = ⟪u₁, u₂⟫_ℝ := U.symm.inner_map_map u₁ u₂
  have hvw1 : ⟪(v : Euc (n + 1)), (w₁ : Euc (n + 1))⟫_ℝ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp w₁.2
  have hw1v : ⟪(w₁ : Euc (n + 1)), (v : Euc (n + 1))⟫_ℝ = 0 := by
    rw [real_inner_comm]; exact hvw1
  have hvw2 : ⟪(v : Euc (n + 1)), (w₂ : Euc (n + 1))⟫_ℝ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp w₂.2
  have hv1 : ‖(v : Euc (n + 1))‖ = 1 := by simp
  have hx1 : ‖((stereographic' n v).symm u₁ : Euc (n + 1))‖ = 1 := by simp
  have hx2 : ‖((stereographic' n v).symm u₂ : Euc (n + 1))‖ = 1 := by simp
  have hp1 : 0 < ‖u₁‖ ^ 2 + 4 := by positivity
  have hp2 : 0 < ‖u₂‖ ^ 2 + 4 := by positivity
  have hsq : dist ((stereographic' n v).symm u₁) ((stereographic' n v).symm u₂) ^ 2 =
      (4 * dist u₁ u₂ / (Real.sqrt (‖u₁‖ ^ 2 + 4) * Real.sqrt (‖u₂‖ ^ 2 + 4))) ^ 2 := by
    change ‖((stereographic' n v).symm u₁ : Euc (n + 1)) -
        ((stereographic' n v).symm u₂ : Euc (n + 1))‖ ^ 2 = _
    rw [norm_sub_sq_real, hx1, hx2, dist_eq_norm, div_pow, mul_pow, mul_pow,
      Real.sq_sqrt hp1.le, Real.sq_sqrt hp2.le, norm_sub_sq_real]
    have hinner : ⟪((stereographic' n v).symm u₁ : Euc (n + 1)),
        ((stereographic' n v).symm u₂ : Euc (n + 1))⟫_ℝ =
        (‖u₁‖ ^ 2 + 4)⁻¹ * (‖u₂‖ ^ 2 + 4)⁻¹ *
          (16 * ⟪u₁, u₂⟫_ℝ + (‖u₁‖ ^ 2 - 4) * (‖u₂‖ ^ 2 - 4)) := by
      rw [stereographic'_symm_apply, stereographic'_symm_apply]
      change ⟪(‖(w₁ : Euc (n + 1))‖ ^ 2 + 4)⁻¹ • (4 : ℝ) • (w₁ : Euc (n + 1)) +
        (‖(w₁ : Euc (n + 1))‖ ^ 2 + 4)⁻¹ • (‖(w₁ : Euc (n + 1))‖ ^ 2 - 4) • (v : Euc (n + 1)),
        (‖(w₂ : Euc (n + 1))‖ ^ 2 + 4)⁻¹ • (4 : ℝ) • (w₂ : Euc (n + 1)) +
        (‖(w₂ : Euc (n + 1))‖ ^ 2 + 4)⁻¹ • (‖(w₂ : Euc (n + 1))‖ ^ 2 - 4) • (v : Euc (n + 1))⟫_ℝ = _
      rw [inner_add_left, inner_add_right, inner_add_right]
      simp only [inner_smul_left, inner_smul_right, RCLike.conj_to_real]
      rw [hww, hvw2, hw1v, real_inner_self_eq_norm_sq, hv1, hw1, hw2]
      ring
    rw [hinner]
    field_simp
    ring
  have h1 : 0 ≤ dist ((stereographic' n v).symm u₁) ((stereographic' n v).symm u₂) := dist_nonneg
  have h2 : 0 ≤ 4 * dist u₁ u₂ / (Real.sqrt (‖u₁‖ ^ 2 + 4) * Real.sqrt (‖u₂‖ ^ 2 + 4)) := by
    positivity
  nlinarith

private noncomputable def sphToEuc {n : ℕ} (v : Sph n) (f : Equiv.Perm (Sph n)) (hfv : f v = v) :
    Equiv.Perm (Euc n) where
  toFun u := stereoChart v (f ((stereoChart v).symm u))
  invFun u := stereoChart v (f.symm ((stereoChart v).symm u))
  left_inv u := by
    dsimp only
    have hne : f ((stereoChart v).symm u) ≠ v := by
      intro h
      exact stereo_symm_ne v u (f.injective (h.trans hfv.symm))
    rw [stereo_left_inv_of_ne v hne, Equiv.symm_apply_apply, stereo_right_inv_all]
  right_inv u := by
    dsimp only
    have hfv' : f.symm v = v := by rw [Equiv.symm_apply_eq]; exact hfv.symm
    have hne : f.symm ((stereoChart v).symm u) ≠ v := by
      intro h
      exact stereo_symm_ne v u (f.symm.injective (h.trans hfv'.symm))
    rw [stereo_left_inv_of_ne v hne, Equiv.apply_symm_apply, stereo_right_inv_all]

private noncomputable def eucToSph {n : ℕ} (v : Sph n) (F : Equiv.Perm (Euc n)) :
    Equiv.Perm (Sph n) := by
  classical
  exact
    { toFun := fun x => if x = v then v else (stereoChart v).symm (F (stereoChart v x))
      invFun := fun x => if x = v then v else (stereoChart v).symm (F.symm (stereoChart v x))
      left_inv := fun x => by
        by_cases hx : x = v
        · simp [hx]
        · simp only [hx, ↓reduceIte, stereo_symm_ne v, stereo_right_inv_all,
            Equiv.symm_apply_apply, stereo_left_inv_of_ne v hx]
      right_inv := fun x => by
        by_cases hx : x = v
        · simp [hx]
        · simp only [hx, ↓reduceIte, stereo_symm_ne v, stereo_right_inv_all,
            Equiv.apply_symm_apply, stereo_left_inv_of_ne v hx] }

private lemma eucToSph_pole {n : ℕ} (v : Sph n) (F : Equiv.Perm (Euc n)) :
    eucToSph v F v = v := by
  classical
  simp [eucToSph]

private lemma eucToSph_symm_apply {n : ℕ} (v : Sph n) (F : Equiv.Perm (Euc n)) (u : Euc n) :
    eucToSph v F ((stereoChart v).symm u) = (stereoChart v).symm (F u) := by
  classical
  simp [eucToSph, stereo_symm_ne v u, stereo_right_inv_all]

private lemma eucToSph_mul {n : ℕ} (v : Sph n) (F G : Equiv.Perm (Euc n)) :
    eucToSph v (F * G) = eucToSph v F * eucToSph v G := by
  classical
  ext1 x
  by_cases hx : x = v
  · rw [hx]; simp [eucToSph]
  · simp [eucToSph, hx, stereo_symm_ne v, stereo_right_inv_all]

private lemma eucToSph_one {n : ℕ} (v : Sph n) :
    eucToSph v (1 : Equiv.Perm (Euc n)) = 1 := by
  classical
  ext1 x
  by_cases hx : x = v
  · rw [hx]; simp [eucToSph]
  · simp [eucToSph, hx, stereo_left_inv_of_ne v hx]

private lemma eucToSph_inv {n : ℕ} (v : Sph n) (F : Equiv.Perm (Euc n)) :
    (eucToSph v F).symm = eucToSph v F.symm := by
  classical
  ext1 x
  by_cases hx : x = v
  · rw [hx]; simp [eucToSph]
  · simp [eucToSph, hx]

private lemma eucToSph_sphToEuc {n : ℕ} (v : Sph n) (f : Equiv.Perm (Sph n)) (hfv : f v = v) :
    eucToSph v (sphToEuc v f hfv) = f := by
  classical
  ext1 x
  by_cases hx : x = v
  · rw [hx]; simp [eucToSph, hfv]
  · have hne : f x ≠ v := fun h => hx (f.injective (h.trans hfv.symm))
    simp [eucToSph, sphToEuc, hx, stereo_left_inv_of_ne v hx, stereo_left_inv_of_ne v hne]

private lemma sphToEuc_mul {n : ℕ} (v : Sph n) (f g : Equiv.Perm (Sph n))
    (hfv : f v = v) (hgv : g v = v) :
    sphToEuc v (f * g) (by simp [hfv, hgv]) = sphToEuc v f hfv * sphToEuc v g hgv := by
  ext1 u
  have hne : g ((stereoChart v).symm u) ≠ v :=
    fun h => stereo_symm_ne v u (g.injective (h.trans hgv.symm))
  simp [sphToEuc, stereo_left_inv_of_ne v hne]

private lemma isBiLipschitz_sphToEuc {n : ℕ} (v : Sph n) (f : Equiv.Perm (Sph n))
    (hfv : f v = v) (hlip : IsBiLipschitz f) : IsBiLipschitz (sphToEuc v f hfv) := by
  rcases hlip with ⟨K, hf1, hf2⟩
  have hlip_dir : ∀ (g : Equiv.Perm (Sph n)) (hgv : g v = v),
      LipschitzWith K g → LipschitzWith K g.symm →
      LipschitzWith (K ^ 3) (sphToEuc v g hgv) := by
    intro g hgv hg1 hg2
    rw [lipschitzWith_iff_dist_le_mul]
    intro u₁ u₂
    set x₁ := (stereoChart v).symm u₁
    set x₂ := (stereoChart v).symm u₂
    set u₁' := sphToEuc v g hgv u₁
    set u₂' := sphToEuc v g hgv u₂
    have hx1' : (stereoChart v).symm u₁' = g x₁ := by
      have hne : g x₁ ≠ v := fun h => stereo_symm_ne v u₁ (g.injective (h.trans hgv.symm))
      exact stereo_left_inv_of_ne v hne
    have hx2' : (stereoChart v).symm u₂' = g x₂ := by
      have hne : g x₂ ≠ v := fun h => stereo_symm_ne v u₂ (g.injective (h.trans hgv.symm))
      exact stereo_left_inv_of_ne v hne
    have hK_nonneg : (0 : ℝ) ≤ K := K.coe_nonneg
    have hdist_g : dist (g x₁) (g x₂) ≤ K * dist x₁ x₂ := hg1.dist_le_mul x₁ x₂
    have hgv' : g.symm v = v := by rw [Equiv.symm_apply_eq]; exact hgv.symm
    have hpole1 : dist x₁ v ≤ K * dist (g x₁) v := by
      have h := hg2.dist_le_mul (g x₁) v
      simp only [Equiv.symm_apply_apply, hgv'] at h
      exact h
    have hpole2 : dist x₂ v ≤ K * dist (g x₂) v := by
      have h := hg2.dist_le_mul (g x₂) v
      simp only [Equiv.symm_apply_apply, hgv'] at h
      exact h
    rw [← hx1', stereo_dist_pole v u₁', stereo_dist_pole v u₁] at hpole1
    rw [← hx2', stereo_dist_pole v u₂', stereo_dist_pole v u₂] at hpole2
    rw [← hx1', ← hx2', stereo_dist_points v u₁' u₂', stereo_dist_points v u₁ u₂] at hdist_g
    set s₁ := Real.sqrt (‖u₁‖ ^ 2 + 4)
    set s₂ := Real.sqrt (‖u₂‖ ^ 2 + 4)
    set s₁' := Real.sqrt (‖u₁'‖ ^ 2 + 4)
    set s₂' := Real.sqrt (‖u₂'‖ ^ 2 + 4)
    have hs1 : 0 < s₁ := Real.sqrt_pos.mpr (by positivity)
    have hs2 : 0 < s₂ := Real.sqrt_pos.mpr (by positivity)
    have hs1' : 0 < s₁' := Real.sqrt_pos.mpr (by positivity)
    have hs2' : 0 < s₂' := Real.sqrt_pos.mpr (by positivity)
    have h1 : s₁' ≤ K * s₁ := by
      have : 4 / s₁ ≤ (K : ℝ) * (4 / s₁') := hpole1
      have h' : 4 * s₁' ≤ (K : ℝ) * 4 * s₁ := by
        have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this hs1.le) hs1'.le
        field_simp at this ⊢
        linarith
      linarith
    have h2 : s₂' ≤ K * s₂ := by
      have : 4 / s₂ ≤ (K : ℝ) * (4 / s₂') := hpole2
      have h' : 4 * s₂' ≤ (K : ℝ) * 4 * s₂ := by
        have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this hs2.le) hs2'.le
        field_simp at this ⊢
        linarith
      linarith
    have h3 : 4 * dist u₁' u₂' * (s₁ * s₂) ≤ (K : ℝ) * (4 * dist u₁ u₂) * (s₁' * s₂') := by
      have hmul := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hdist_g (mul_pos hs1' hs2').le) (mul_pos hs1 hs2).le
      field_simp at hmul ⊢
      linarith
    have h4 : s₁' * s₂' ≤ ((K : ℝ) * s₁) * ((K : ℝ) * s₂) :=
      mul_le_mul h1 h2 hs2'.le (mul_nonneg hK_nonneg hs1.le)
    have h5 : 4 * dist u₁' u₂' * (s₁ * s₂) ≤
        ((K : ℝ) ^ 3 * dist u₁ u₂) * (4 * (s₁ * s₂)) := by
      have hnonneg : 0 ≤ (K : ℝ) * (4 * dist u₁ u₂) := by positivity
      have hstep := mul_le_mul_of_nonneg_left h4 hnonneg
      linarith
    have hpos4 : 0 < 4 * (s₁ * s₂) := by positivity
    push_cast
    nlinarith
  have hfv' : f.symm v = v := by rw [Equiv.symm_apply_eq]; exact hfv.symm
  refine ⟨K ^ 3, hlip_dir f hfv hf1 hf2, ?_⟩
  exact hlip_dir f.symm hfv' hf2 hf1

private lemma isBiLipschitz_eucToSph {n : ℕ} (v : Sph n) (F : Equiv.Perm (Euc n))
    (hlip : IsBiLipschitz F) : IsBiLipschitz (eucToSph v F) := by
  rcases hlip with ⟨L, hF1, hF2⟩
  have hlip_dir : ∀ (G : Equiv.Perm (Euc n)),
      LipschitzWith L G → LipschitzWith L G.symm →
      ∃ C : NNReal, LipschitzWith C (eucToSph v G) := by
    intro G hG1 hG2
    set M := ‖G 0‖ + ‖G.symm 0‖ + 1
    have hMpos : 0 < M := by positivity
    set c : ℝ := Real.sqrt (2 * ((L : ℝ) + 1) ^ 2 + 2 * M ^ 2 + 1)
    have hc_pos : 0 < c := Real.sqrt_pos.mpr (by positivity)
    have hc_ge1 : 1 ≤ c := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      nlinarith
    have hratio : ∀ u : Euc n,
        Real.sqrt (‖u‖ ^ 2 + 4) ≤ c * Real.sqrt (‖G u‖ ^ 2 + 4) := by
      intro u
      have hu : ‖u‖ ≤ (L : ℝ) * ‖G u‖ + M := by
        have h1 : dist u (G.symm 0) ≤ (L : ℝ) * dist (G u) 0 := by
          simpa using hG2.dist_le_mul (G u) 0
        rw [dist_eq_norm, dist_zero_right] at h1
        have h2 := norm_le_insert' u (G.symm 0)
        linarith [norm_nonneg (G 0)]
      have hsq : ‖u‖ ^ 2 + 4 ≤ c ^ 2 * (‖G u‖ ^ 2 + 4) := by
        rw [Real.sq_sqrt (by positivity)]
        have h1 : ‖u‖ ^ 2 ≤ ((L : ℝ) * ‖G u‖ + M) ^ 2 := by
          nlinarith [norm_nonneg u]
        have h2 : ((L : ℝ) * ‖G u‖ + M) ^ 2 ≤ 2 * ((L : ℝ) * ‖G u‖) ^ 2 + 2 * M ^ 2 := by
          nlinarith [sq_nonneg ((L : ℝ) * ‖G u‖ - M)]
        have hL : (L : ℝ) ^ 2 ≤ ((L : ℝ) + 1) ^ 2 := by nlinarith [L.coe_nonneg]
        nlinarith [sq_nonneg ‖G u‖]
      have h := Real.sqrt_le_sqrt hsq
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hc_pos.le] at h
      exact h
    set C : NNReal := Real.toNNReal (((L : ℝ) + 1) * c ^ 2)
    have hC_coe : (C : ℝ) = ((L : ℝ) + 1) * c ^ 2 := Real.coe_toNNReal _ (by positivity)
    refine ⟨C, ?_⟩
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    rw [hC_coe]
    by_cases hx : x = v
    · rw [hx]
      by_cases hy : y = v
      · rw [hy]; simp
      · set u := stereoChart v y
        have hy_eq : (stereoChart v).symm u = y := stereo_left_inv_of_ne v hy
        rw [← hy_eq, eucToSph_pole, eucToSph_symm_apply, dist_comm v _, dist_comm v _,
          stereo_dist_pole, stereo_dist_pole]
        have hr := hratio u
        have hs1 : 0 < Real.sqrt (‖u‖ ^ 2 + 4) := Real.sqrt_pos.mpr (by positivity)
        have hs2 : 0 < Real.sqrt (‖G u‖ ^ 2 + 4) := Real.sqrt_pos.mpr (by positivity)
        have h1 : 4 / Real.sqrt (‖G u‖ ^ 2 + 4) ≤ c * (4 / Real.sqrt (‖u‖ ^ 2 + 4)) := by
          calc 4 / Real.sqrt (‖G u‖ ^ 2 + 4)
              = (4 * Real.sqrt (‖u‖ ^ 2 + 4)) / (Real.sqrt (‖G u‖ ^ 2 + 4) * Real.sqrt (‖u‖ ^ 2 + 4)) := by
                field_simp
            _ ≤ (c * 4 * Real.sqrt (‖G u‖ ^ 2 + 4)) / (Real.sqrt (‖G u‖ ^ 2 + 4) * Real.sqrt (‖u‖ ^ 2 + 4)) :=
                div_le_div_of_nonneg_right (by linarith) (mul_pos hs2 hs1).le
            _ = c * (4 / Real.sqrt (‖u‖ ^ 2 + 4)) := by field_simp
        have h2 : c ≤ ((L : ℝ) + 1) * c ^ 2 := by nlinarith [L.coe_nonneg]
        have h3 : 0 ≤ 4 / Real.sqrt (‖u‖ ^ 2 + 4) := by positivity
        nlinarith
    · by_cases hy : y = v
      · rw [hy]
        set u := stereoChart v x
        have hx_eq : (stereoChart v).symm u = x := stereo_left_inv_of_ne v hx
        rw [← hx_eq, eucToSph_pole, eucToSph_symm_apply, stereo_dist_pole, stereo_dist_pole]
        have hr := hratio u
        have hs1 : 0 < Real.sqrt (‖u‖ ^ 2 + 4) := Real.sqrt_pos.mpr (by positivity)
        have hs2 : 0 < Real.sqrt (‖G u‖ ^ 2 + 4) := Real.sqrt_pos.mpr (by positivity)
        have h1 : 4 / Real.sqrt (‖G u‖ ^ 2 + 4) ≤ c * (4 / Real.sqrt (‖u‖ ^ 2 + 4)) := by
          calc 4 / Real.sqrt (‖G u‖ ^ 2 + 4)
              = (4 * Real.sqrt (‖u‖ ^ 2 + 4)) / (Real.sqrt (‖G u‖ ^ 2 + 4) * Real.sqrt (‖u‖ ^ 2 + 4)) := by
                field_simp
            _ ≤ (c * 4 * Real.sqrt (‖G u‖ ^ 2 + 4)) / (Real.sqrt (‖G u‖ ^ 2 + 4) * Real.sqrt (‖u‖ ^ 2 + 4)) :=
                div_le_div_of_nonneg_right (by linarith) (mul_pos hs2 hs1).le
            _ = c * (4 / Real.sqrt (‖u‖ ^ 2 + 4)) := by field_simp
        have h2 : c ≤ ((L : ℝ) + 1) * c ^ 2 := by nlinarith [L.coe_nonneg]
        have h3 : 0 ≤ 4 / Real.sqrt (‖u‖ ^ 2 + 4) := by positivity
        nlinarith
      · set u₁ := stereoChart v x
        set u₂ := stereoChart v y
        have hx_eq : (stereoChart v).symm u₁ = x := stereo_left_inv_of_ne v hx
        have hy_eq : (stereoChart v).symm u₂ = y := stereo_left_inv_of_ne v hy
        rw [← hx_eq, ← hy_eq, eucToSph_symm_apply, eucToSph_symm_apply,
          stereo_dist_points, stereo_dist_points]
        have hG := hG1.dist_le_mul u₁ u₂
        have hr1 := hratio u₁
        have hr2 := hratio u₂
        set s₁ := Real.sqrt (‖u₁‖ ^ 2 + 4)
        set s₂ := Real.sqrt (‖u₂‖ ^ 2 + 4)
        set s₁' := Real.sqrt (‖G u₁‖ ^ 2 + 4)
        set s₂' := Real.sqrt (‖G u₂‖ ^ 2 + 4)
        have hs1 : 0 < s₁ := Real.sqrt_pos.mpr (by positivity)
        have hs2 : 0 < s₂ := Real.sqrt_pos.mpr (by positivity)
        have hs1' : 0 < s₁' := Real.sqrt_pos.mpr (by positivity)
        have hs2' : 0 < s₂' := Real.sqrt_pos.mpr (by positivity)
        have hprod : s₁ * s₂ ≤ c ^ 2 * (s₁' * s₂') := by
          have := mul_le_mul hr1 hr2 hs2.le (by positivity)
          linarith
        rw [div_le_iff₀ (mul_pos hs1' hs2')]
        have hkey : 4 * dist (G u₁) (G u₂) * (s₁ * s₂) ≤
            ((L : ℝ) + 1) * c ^ 2 * (4 * dist u₁ u₂) * (s₁' * s₂') := by
          have hstep1 : 4 * dist (G u₁) (G u₂) ≤ ((L : ℝ) + 1) * (4 * dist u₁ u₂) := by
            nlinarith [dist_nonneg (x := u₁) (y := u₂)]
          have hstep2 : 4 * dist (G u₁) (G u₂) * (s₁ * s₂) ≤
              (((L : ℝ) + 1) * (4 * dist u₁ u₂)) * (c ^ 2 * (s₁' * s₂')) :=
            mul_le_mul hstep1 hprod (mul_pos hs1 hs2).le (by positivity)
          linarith
        have hstep : 4 * dist (G u₁) (G u₂) ≤
            ((L : ℝ) + 1) * c ^ 2 * (4 * dist u₁ u₂) * (s₁' * s₂') / (s₁ * s₂) :=
          (le_div_iff₀ (mul_pos hs1 hs2)).mpr hkey
        have heq : ((L : ℝ) + 1) * c ^ 2 * (4 * dist u₁ u₂ / (s₁ * s₂)) * (s₁' * s₂') =
            ((L : ℝ) + 1) * c ^ 2 * (4 * dist u₁ u₂) * (s₁' * s₂') / (s₁ * s₂) := by ring
        linarith
  rcases hlip_dir F hF1 hF2 with ⟨C1, hC1⟩
  rcases hlip_dir F.symm hF2 hF1 with ⟨C2, hC2⟩
  refine ⟨max C1 C2, hC1.weaken (le_max_left _ _), ?_⟩
  rw [eucToSph_inv]
  exact hC2.weaken (le_max_right _ _)

private lemma fixesOpen_eucToSph {n : ℕ} (v : Sph n) (F : Equiv.Perm (Euc n))
    (hF : FixesOpen F) : FixesOpen (eucToSph v F) := by
  rcases hF with ⟨U, hU, ⟨u, hu⟩, hfix⟩
  refine ⟨(stereoChart v).symm '' U, ?_, ⟨(stereoChart v).symm u, u, hu, rfl⟩, ?_⟩
  · have hopen : IsOpen ((stereoChart v).source ∩ (stereoChart v) ⁻¹' U) :=
      (stereoChart v).continuousOn_toFun.isOpen_inter_preimage (stereoChart v).open_source hU
    convert hopen using 1
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨(stereoChart v).map_target (by rw [stereoChart_target]; trivial),
        by simpa [stereo_right_inv_all] using hy⟩
    · rintro ⟨hx, hux⟩
      refine ⟨stereoChart v x, hux, (stereoChart v).left_inv hx⟩
  · rintro _ ⟨y, hy, rfl⟩
    rw [eucToSph_symm_apply, hfix y hy]

private lemma list_map_eucToSph_prod {n : ℕ} (v : Sph n) (l : List (Equiv.Perm (Euc n))) :
    (l.map (eucToSph v)).prod = eucToSph v l.prod := by
  induction l with
  | nil => simp [eucToSph_one]
  | cons a t ih => simp [eucToSph_mul, ih]

private lemma lipStable_eucToSph {n : ℕ} (v : Sph n) (F : Equiv.Perm (Euc n))
    (hF : LipStable F) : LipStable (eucToSph v F) := by
  rcases hF with ⟨l, hl, rfl⟩
  refine ⟨l.map (eucToSph v), ?_, list_map_eucToSph_prod v l⟩
  intro g hg
  rcases List.mem_map.mp hg with ⟨G, hG, rfl⟩
  exact ⟨isBiLipschitz_eucToSph v G (hl G hG).1, fixesOpen_eucToSph v G (hl G hG).2⟩

/-! Section 4: Radial-cutoff Banach contraction push, sphere transitivity, and TopStable descent -/

private noncomputable def pushMap {n : ℕ} (u w : Euc n) (δ : ℝ) (hδ : 0 < δ)
    (hw : ‖w‖ ≤ δ / 2) : Equiv.Perm (Euc n) :=
  let g : Euc n → Euc n := fun z => max 0 (1 - ‖z - u‖ / δ) • w
  have hg_lip : LipschitzWith (1 / 2 : NNReal) g := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro z₁ z₂
    simp only [g, dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs, NNReal.coe_div,
      NNReal.coe_one, NNReal.coe_ofNat]
    have h1 : |max (0 : ℝ) (1 - ‖z₁ - u‖ / δ) - max 0 (1 - ‖z₂ - u‖ / δ)| ≤
        |(1 - ‖z₁ - u‖ / δ) - (1 - ‖z₂ - u‖ / δ)| := abs_max_zero_sub_le _ _
    have h2 : |(1 - ‖z₁ - u‖ / δ) - (1 - ‖z₂ - u‖ / δ)| = |‖z₂ - u‖ - ‖z₁ - u‖| / δ := by
      have : (1 - ‖z₁ - u‖ / δ) - (1 - ‖z₂ - u‖ / δ) = (‖z₂ - u‖ - ‖z₁ - u‖) / δ := by ring
      rw [this, abs_div, abs_of_pos hδ]
    have h3 : |‖z₂ - u‖ - ‖z₁ - u‖| ≤ ‖z₁ - z₂‖ := by
      have := abs_norm_sub_norm_le (z₂ - u) (z₁ - u)
      have heq : (z₂ - u) - (z₁ - u) = -(z₁ - z₂) := by abel
      rw [heq, norm_neg] at this
      exact this
    have h4 : |max (0 : ℝ) (1 - ‖z₁ - u‖ / δ) - max 0 (1 - ‖z₂ - u‖ / δ)| ≤ ‖z₁ - z₂‖ / δ := by
      calc |max (0 : ℝ) (1 - ‖z₁ - u‖ / δ) - max 0 (1 - ‖z₂ - u‖ / δ)|
          ≤ |‖z₂ - u‖ - ‖z₁ - u‖| / δ := by linarith
        _ ≤ ‖z₁ - z₂‖ / δ := div_le_div_of_nonneg_right h3 hδ.le
    calc |max (0 : ℝ) (1 - ‖z₁ - u‖ / δ) - max 0 (1 - ‖z₂ - u‖ / δ)| * ‖w‖
        ≤ (‖z₁ - z₂‖ / δ) * ‖w‖ := mul_le_mul_of_nonneg_right h4 (norm_nonneg w)
      _ ≤ (‖z₁ - z₂‖ / δ) * (δ / 2) := mul_le_mul_of_nonneg_left hw (div_nonneg (norm_nonneg _) hδ.le)
      _ = 1 / 2 * ‖z₁ - z₂‖ := by field_simp
  have hcontr : ∀ y : Euc n, ContractingWith (1 / 2 : NNReal) (fun z => y - g z) := by
    intro y
    refine ⟨by norm_num, ?_⟩
    rw [lipschitzWith_iff_dist_le_mul]
    intro z₁ z₂
    simpa [dist_eq_norm, sub_sub_sub_cancel_left, norm_sub_rev] using hg_lip.dist_le_mul z₁ z₂
  { toFun := fun z => z + g z
    invFun := fun y => (hcontr y).fixedPoint (fun z => y - g z)
    left_inv := fun z => by
      dsimp only
      have hfix : Function.IsFixedPt (fun z' => (z + g z) - g z') z := by
        change (z + g z) - g z = z; abel
      exact ((hcontr (z + g z)).fixedPoint_unique hfix).symm
    right_inv := fun y => by
      dsimp only
      set z := (hcontr y).fixedPoint (fun z => y - g z)
      have hfix : y - g z = z := (hcontr y).fixedPoint_isFixedPt
      calc z + g z = (y - g z) + g z := by rw [hfix]
        _ = y := sub_add_cancel y (g z) }

private lemma pushMap_apply {n : ℕ} (u w : Euc n) (δ : ℝ) (hδ : 0 < δ) (hw : ‖w‖ ≤ δ / 2)
    (z : Euc n) :
    pushMap u w δ hδ hw z = z + max 0 (1 - ‖z - u‖ / δ) • w := rfl

private lemma pushMap_center {n : ℕ} (u w : Euc n) (δ : ℝ) (hδ : 0 < δ) (hw : ‖w‖ ≤ δ / 2) :
    pushMap u w δ hδ hw u = u + w := by
  simp [pushMap_apply]

private lemma pushMap_fix_outside {n : ℕ} (u w : Euc n) (δ : ℝ) (hδ : 0 < δ) (hw : ‖w‖ ≤ δ / 2)
    {z : Euc n} (hz : δ ≤ ‖z - u‖) : pushMap u w δ hδ hw z = z := by
  rw [pushMap_apply]
  have h1 : 1 - ‖z - u‖ / δ ≤ 0 := by
    have : 1 ≤ ‖z - u‖ / δ := (one_le_div hδ).mpr hz
    linarith
  simp [max_eq_left h1]

private lemma isBiLipschitz_pushMap {n : ℕ} (u w : Euc n) (δ : ℝ) (hδ : 0 < δ) (hw : ‖w‖ ≤ δ / 2) :
    IsBiLipschitz (pushMap u w δ hδ hw) := by
  have hg : ∀ z₁ z₂ : Euc n,
      ‖max (0 : ℝ) (1 - ‖z₁ - u‖ / δ) • w - max (0 : ℝ) (1 - ‖z₂ - u‖ / δ) • w‖ ≤
        (1 / 2) * ‖z₁ - z₂‖ := by
    intro z₁ z₂
    rw [← sub_smul, norm_smul, Real.norm_eq_abs]
    have h1 : |max (0 : ℝ) (1 - ‖z₁ - u‖ / δ) - max 0 (1 - ‖z₂ - u‖ / δ)| ≤
        |‖z₂ - u‖ - ‖z₁ - u‖| / δ := by
      have ha := abs_max_zero_sub_le (1 - ‖z₁ - u‖ / δ) (1 - ‖z₂ - u‖ / δ)
      have hb : (1 - ‖z₁ - u‖ / δ) - (1 - ‖z₂ - u‖ / δ) = (‖z₂ - u‖ - ‖z₁ - u‖) / δ := by ring
      rw [hb, abs_div, abs_of_pos hδ] at ha
      exact ha
    have h2 : |‖z₂ - u‖ - ‖z₁ - u‖| ≤ ‖z₁ - z₂‖ := by
      have := abs_norm_sub_norm_le (z₂ - u) (z₁ - u)
      have heq : (z₂ - u) - (z₁ - u) = -(z₁ - z₂) := by abel
      rw [heq, norm_neg] at this
      exact this
    have h3 : |max (0 : ℝ) (1 - ‖z₁ - u‖ / δ) - max 0 (1 - ‖z₂ - u‖ / δ)| ≤ ‖z₁ - z₂‖ / δ :=
      le_trans h1 (div_le_div_of_nonneg_right h2 hδ.le)
    calc |max (0 : ℝ) (1 - ‖z₁ - u‖ / δ) - max 0 (1 - ‖z₂ - u‖ / δ)| * ‖w‖
        ≤ (‖z₁ - z₂‖ / δ) * ‖w‖ := mul_le_mul_of_nonneg_right h3 (norm_nonneg w)
      _ ≤ (‖z₁ - z₂‖ / δ) * (δ / 2) := mul_le_mul_of_nonneg_left hw (div_nonneg (norm_nonneg _) hδ.le)
      _ = 1 / 2 * ‖z₁ - z₂‖ := by field_simp
  refine ⟨2, ?_, ?_⟩
  · rw [lipschitzWith_iff_dist_le_mul]
    intro z₁ z₂
    simp only [pushMap_apply, dist_eq_norm, NNReal.coe_ofNat]
    have hadd : (z₁ + max (0 : ℝ) (1 - ‖z₁ - u‖ / δ) • w) -
        (z₂ + max (0 : ℝ) (1 - ‖z₂ - u‖ / δ) • w) =
        (z₁ - z₂) + (max (0 : ℝ) (1 - ‖z₁ - u‖ / δ) • w - max (0 : ℝ) (1 - ‖z₂ - u‖ / δ) • w) := by
      abel
    rw [hadd]
    have htr := norm_add_le (z₁ - z₂)
      (max (0 : ℝ) (1 - ‖z₁ - u‖ / δ) • w - max (0 : ℝ) (1 - ‖z₂ - u‖ / δ) • w)
    linarith [hg z₁ z₂, norm_nonneg (z₁ - z₂)]
  · rw [lipschitzWith_iff_dist_le_mul]
    intro y₁ y₂
    set z₁ := (pushMap u w δ hδ hw).symm y₁
    set z₂ := (pushMap u w δ hδ hw).symm y₂
    have hy1 : pushMap u w δ hδ hw z₁ = y₁ := (pushMap u w δ hδ hw).apply_symm_apply y₁
    have hy2 : pushMap u w δ hδ hw z₂ = y₂ := (pushMap u w δ hδ hw).apply_symm_apply y₂
    rw [← hy1, ← hy2]
    simp only [pushMap_apply, dist_eq_norm, NNReal.coe_ofNat]
    have hsub : z₁ - z₂ =
        ((z₁ + max (0 : ℝ) (1 - ‖z₁ - u‖ / δ) • w) - (z₂ + max (0 : ℝ) (1 - ‖z₂ - u‖ / δ) • w)) -
        (max (0 : ℝ) (1 - ‖z₁ - u‖ / δ) • w - max (0 : ℝ) (1 - ‖z₂ - u‖ / δ) • w) := by abel
    have htr := norm_sub_le
      ((z₁ + max (0 : ℝ) (1 - ‖z₁ - u‖ / δ) • w) - (z₂ + max (0 : ℝ) (1 - ‖z₂ - u‖ / δ) • w))
      (max (0 : ℝ) (1 - ‖z₁ - u‖ / δ) • w - max (0 : ℝ) (1 - ‖z₂ - u‖ / δ) • w)
    rw [← hsub] at htr
    linarith [hg z₁ z₂]

private lemma eucToSph_fix_ball_of_fix_large {n : ℕ} (v : Sph n) (F : Equiv.Perm (Euc n))
    (R : ℝ) (hR : 0 ≤ R) (hfix : ∀ u : Euc n, R ≤ ‖u‖ → F u = u) :
    ∀ x ∈ Metric.ball v (4 / Real.sqrt (R ^ 2 + 4)), eucToSph v F x = x := by
  intro x hx
  by_cases hxv : x = v
  · rw [hxv]; exact eucToSph_pole v F
  · set u := stereoChart v x
    have hx_eq : (stereoChart v).symm u = x := stereo_left_inv_of_ne v hxv
    rw [← hx_eq, eucToSph_symm_apply]
    have hdist : dist ((stereoChart v).symm u) v < 4 / Real.sqrt (R ^ 2 + 4) := by
      simpa [hx_eq] using hx
    rw [stereo_dist_pole v u] at hdist
    have hs1 : 0 < Real.sqrt (‖u‖ ^ 2 + 4) := Real.sqrt_pos.mpr (by positivity)
    have hs2 : 0 < Real.sqrt (R ^ 2 + 4) := Real.sqrt_pos.mpr (by positivity)
    have hsq : R ^ 2 + 4 < ‖u‖ ^ 2 + 4 := by
      have hlt : Real.sqrt (R ^ 2 + 4) < Real.sqrt (‖u‖ ^ 2 + 4) := by
        have := (div_lt_div_iff₀ hs1 hs2).mp hdist
        linarith
      have h2 := Real.lt_sqrt (by positivity) |>.mp hlt
      rw [Real.sq_sqrt (by positivity)] at h2
      exact h2
    have hRu : R ≤ ‖u‖ := by nlinarith [norm_nonneg u]
    rw [hfix u hRu]

private lemma sphere_exists_third {n : ℕ} (hn : 1 ≤ n) (x y : Sph n) :
    ∃ p : Sph n, p ≠ x ∧ p ≠ y := by
  have hinf : Set.Infinite (Set.univ : Set (Sph n)) := by
    have hinfE : Infinite (Euc n) := by
      let f : ℝ → Euc n := fun t => t • EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)
      refine Infinite.of_injective f ?_
      intro a b hab
      have h0 := congrArg (fun v : Euc n => v ⟨0, by omega⟩) hab
      simpa [f] using h0
    set v0 : Sph n := ⟨EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ), by simp⟩
    have hinj : Function.Injective (stereoChart v0).symm := by
      intro a b hab
      have := congrArg (stereoChart v0) hab
      simpa [stereo_right_inv_all] using this
    exact Set.infinite_univ_iff.mpr (Infinite.of_injective _ hinj)
  have hdiff : ((Set.univ : Set (Sph n)) \ ({x, y} : Set (Sph n))).Nonempty :=
    (hinf.sdiff (Set.toFinite ({x, y} : Set (Sph n)))).nonempty
  rcases hdiff with ⟨p, -, hp⟩
  exact ⟨p, fun h => hp (Or.inl h), fun h => hp (Or.inr h)⟩

private lemma sphere_transitivity {n : ℕ} (hn : 1 ≤ n) (x y : Sph n) :
    ∃ r : Equiv.Perm (Sph n), IsBiLipschitz r ∧ FixesOpen r ∧ r x = y := by
  rcases sphere_exists_third hn x y with ⟨p, hpx, hpy⟩
  set u := stereoChart p x
  set v := stereoChart p y
  set δ : ℝ := 2 * ‖v - u‖ + 1
  have hδ : 0 < δ := by positivity
  have hw : ‖v - u‖ ≤ δ / 2 := by linarith [norm_nonneg (v - u)]
  set T := pushMap u (v - u) δ hδ hw
  set r := eucToSph p T
  refine ⟨r, isBiLipschitz_eucToSph p T (isBiLipschitz_pushMap u (v - u) δ hδ hw), ?_, ?_⟩
  · set R : ℝ := ‖u‖ + δ
    have hR : 0 ≤ R := by positivity
    have hrad : 0 < 4 / Real.sqrt (R ^ 2 + 4) := by positivity
    refine ⟨Metric.ball p (4 / Real.sqrt (R ^ 2 + 4)), Metric.isOpen_ball,
      ⟨p, Metric.mem_ball_self hrad⟩, ?_⟩
    exact eucToSph_fix_ball_of_fix_large p T R hR fun z hz =>
      pushMap_fix_outside u (v - u) δ hδ hw (by linarith [norm_le_insert' z u])
  · have hx_eq : (stereoChart p).symm u = x := stereo_left_inv_of_ne p hpx.symm
    have hy_eq : (stereoChart p).symm v = y := stereo_left_inv_of_ne p hpy.symm
    rw [← hx_eq, ← hy_eq]
    change eucToSph p T ((stereoChart p).symm u) = (stereoChart p).symm v
    rw [eucToSph_symm_apply, pushMap_center, add_sub_cancel]

private lemma push_segment_avoid {n : ℕ} (a b c : Euc n) (ε : ℝ) (hε : 0 < ε)
    (hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, ε ≤ dist ((1 - t) • a + t • b) c) :
    ∃ (T : Equiv.Perm (Euc n)) (R : ℝ), 0 ≤ R ∧ IsBiLipschitz T ∧ T a = b ∧
      (∀ z ∈ Metric.ball c (ε / 2), T z = z) ∧ (∀ z : Euc n, R ≤ ‖z‖ → T z = z) := by
  set m : ℕ := Nat.ceil (4 * ‖b - a‖ / ε) + 1
  have hm_pos : (0 : ℝ) < m := by positivity
  have hm_ge : 4 * ‖b - a‖ / ε ≤ m := by
    have := Nat.le_ceil (4 * ‖b - a‖ / ε)
    push_cast [m]
    linarith
  set w : Euc n := ((m : ℝ)⁻¹) • (b - a)
  have hw_norm : ‖w‖ ≤ (ε / 2) / 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hm_pos)]
    have h1 : 4 * ‖b - a‖ ≤ (m : ℝ) * ε := (div_le_iff₀ hε).mp hm_ge
    rw [inv_mul_le_iff₀ hm_pos]
    linarith
  set R : ℝ := max ‖a‖ ‖b‖ + ε
  have hR : 0 ≤ R := by positivity
  have hstep : ∀ k : ℕ, k ≤ m →
      ∃ T : Equiv.Perm (Euc n), IsBiLipschitz T ∧
        T a = (1 - (k : ℝ) / m) • a + ((k : ℝ) / m) • b ∧
        (∀ z ∈ Metric.ball c (ε / 2), T z = z) ∧
        (∀ z : Euc n, R ≤ ‖z‖ → T z = z) := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨1, isBiLipschitz_one, by simp, fun _ _ => rfl, fun _ _ => rfl⟩
    | succ k ih =>
      rcases ih (Nat.le_of_succ_le hk) with ⟨T₀, hT0_lip, hT0_a, hT0_c, hT0_R⟩
      set t : ℝ := (k : ℝ) / m
      have ht_mem : t ∈ Set.Icc (0 : ℝ) 1 := by
        constructor
        · positivity
        · exact (div_le_one hm_pos).mpr (by exact_mod_cast Nat.le_of_succ_le hk)
      set u : Euc n := (1 - t) • a + t • b
      set P : Equiv.Perm (Euc n) := pushMap u w (ε / 2) (by linarith) hw_norm
      refine ⟨P * T₀, isBiLipschitz_mul (isBiLipschitz_pushMap u w (ε / 2) (by linarith) hw_norm) hT0_lip, ?_, ?_, ?_⟩
      · change P (T₀ a) = _
        rw [hT0_a, pushMap_center]
        have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
        simp only [u, w, t, Nat.cast_add, Nat.cast_one]
        rw [smul_sub, sub_smul, one_smul, sub_smul, one_smul]
        module
      · intro z hz
        change P (T₀ z) = z
        rw [hT0_c z hz]
        apply pushMap_fix_outside
        have huc : ε ≤ dist u c := hseg t ht_mem
        have hzc : dist z c < ε / 2 := hz
        have htr : dist u c ≤ dist u z + dist z c := dist_triangle u z c
        rw [dist_comm u z] at htr
        have hzu : ε / 2 ≤ dist z u := by linarith
        rwa [dist_eq_norm] at hzu
      · intro z hz
        change P (T₀ z) = z
        rw [hT0_R z hz]
        apply pushMap_fix_outside
        have hu_norm : ‖u‖ ≤ max ‖a‖ ‖b‖ := by
          have h1 : ‖u‖ ≤ ‖(1 - t) • a‖ + ‖t • b‖ := norm_add_le _ _
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg (by linarith [ht_mem.2]), abs_of_nonneg ht_mem.1] at h1
          have ha : ‖a‖ ≤ max ‖a‖ ‖b‖ := le_max_left _ _
          have hb : ‖b‖ ≤ max ‖a‖ ‖b‖ := le_max_right _ _
          nlinarith [ht_mem.1, ht_mem.2]
        linarith [norm_le_insert' z u]
  rcases hstep m (le_refl m) with ⟨T, hT_lip, hT_a, hT_c, hT_R⟩
  have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
  rw [div_self hm_ne, sub_self, zero_smul, zero_add, one_smul] at hT_a
  exact ⟨T, R, hR, hT_lip, hT_a, hT_c, hT_R⟩

private lemma exists_avoiding_midpoint {n : ℕ} (hn : 2 ≤ n) (a b c : Euc n)
    (hca : c ≠ a) (hcb : c ≠ b) :
    ∃ m : Euc n, (∀ t ∈ Set.Icc (0 : ℝ) 1, (1 - t) • a + t • m ≠ c) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, (1 - t) • m + t • b ≠ c) := by
  by_cases hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, (1 - t) • a + t • b ≠ c
  · refine ⟨a, ?_, hseg⟩
    intro t _
    have : (1 - t) • a + t • a = a := by module
    rw [this]
    exact hca.symm
  · push Not at hseg
    rcases hseg with ⟨t₀, ht₀, hc_eq⟩
    let i0 : Fin n := ⟨0, by omega⟩
    let i1 : Fin n := ⟨1, by omega⟩
    have hi01 : i0 ≠ i1 := by simp [i0, i1]
    set d := b - a
    have hv_ex : ∃ v : Euc n, v ≠ 0 ∧ ⟪d, v⟫_ℝ = 0 := by
      by_cases h01 : d i0 = 0 ∧ d i1 = 0
      · refine ⟨EuclideanSpace.single i0 (1 : ℝ), ?_, ?_⟩
        · intro h; have := congrArg (fun x : Euc n => x i0) h; simp at this
        · rw [PiLp.inner_apply]
          refine Finset.sum_eq_zero fun i _ => ?_
          by_cases hi : i = i0
          · subst hi; simp [h01.1]
          · simp [hi]
      · refine ⟨(d i1) • EuclideanSpace.single i0 (1 : ℝ) -
            (d i0) • EuclideanSpace.single i1 (1 : ℝ), ?_, ?_⟩
        · intro h
          have c0 := congrArg (fun x : Euc n => x i0) h
          have c1 := congrArg (fun x : Euc n => x i1) h
          simp [hi01, hi01.symm] at c0 c1
          exact h01 ⟨c1, c0⟩
        · rw [inner_sub_right, inner_smul_right, inner_smul_right]
          have hs : ∀ j : Fin n, ⟪d, EuclideanSpace.single j (1 : ℝ)⟫_ℝ = d j := by
            intro j
            rw [PiLp.inner_apply, Finset.sum_eq_single j]
            · simp
            · intro i _ hij; simp [hij]
            · intro h; exact absurd (Finset.mem_univ j) h
          rw [hs i0, hs i1]; ring
    rcases hv_ex with ⟨v, hv_ne, hdv⟩
    refine ⟨c + v, ?_, ?_⟩
    · intro t _ h
      have h1 : (1 - t) • (a - c) + t • v = 0 := by
        have : (1 - t) • a + t • (c + v) - c = (1 - t) • (a - c) + t • v := by module
        rw [← this, h, sub_self]
      have hac : a - c = (-t₀) • d := by
        rw [← hc_eq]; simp only [d]; module
      have hinner : ⟪(1 - t) • (a - c) + t • v, v⟫_ℝ = 0 := by rw [h1, inner_zero_left]
      rw [inner_add_left, inner_smul_left, inner_smul_left, hac, inner_smul_left, hdv] at hinner
      simp only [RCLike.conj_to_real, mul_zero, zero_add] at hinner
      have hv2 : ⟪v, v⟫_ℝ ≠ 0 := by
        rw [real_inner_self_eq_norm_sq]; exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hv_ne)
      have ht : t = 0 := (mul_eq_zero.mp hinner).resolve_right hv2
      rw [ht] at h
      simp at h
      exact hca h.symm
    · intro t _ h
      have h1 : (1 - t) • v + t • (b - c) = 0 := by
        have : (1 - t) • (c + v) + t • b - c = (1 - t) • v + t • (b - c) := by module
        rw [← this, h, sub_self]
      have hbc : b - c = (1 - t₀) • d := by
        rw [← hc_eq]; simp only [d]; module
      have hinner : ⟪(1 - t) • v + t • (b - c), v⟫_ℝ = 0 := by rw [h1, inner_zero_left]
      rw [inner_add_left, inner_smul_left, inner_smul_left, hbc, inner_smul_left, hdv] at hinner
      simp only [RCLike.conj_to_real, mul_zero, add_zero] at hinner
      have hv2 : ⟪v, v⟫_ℝ ≠ 0 := by
        rw [real_inner_self_eq_norm_sq]; exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hv_ne)
      have ht : 1 - t = 0 := (mul_eq_zero.mp hinner).resolve_right hv2
      have ht1 : t = 1 := by linarith
      rw [ht1] at h
      simp at h
      exact hcb h.symm

private lemma seg_min_dist_pos {n : ℕ} (a b c : Euc n)
    (hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, (1 - t) • a + t • b ≠ c) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, ε ≤ dist ((1 - t) • a + t • b) c := by
  let φ : ℝ → ℝ := fun t => dist ((1 - t) • a + t • b) c
  have hcont : Continuous φ := by
    refine Continuous.dist ?_ continuous_const
    exact ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have hne : (Set.Icc (0 : ℝ) 1).Nonempty := ⟨0, by norm_num, by norm_num⟩
  rcases isCompact_Icc.exists_isMinOn hne hcont.continuousOn with ⟨t₀, ht₀, hmin⟩
  refine ⟨φ t₀, dist_pos.mpr (hseg t₀ ht₀), fun t ht => hmin ht⟩

private lemma sphere_push_fixing_two_opens {n : ℕ} (hn : 2 ≤ n)
    (a b : Sph n) {U₁ U₂ : Set (Sph n)}
    (hU1 : IsOpen U₁) (hne1 : U₁.Nonempty) (hU2 : IsOpen U₂) (hne2 : U₂.Nonempty) :
    ∃ r : Equiv.Perm (Sph n), IsBiLipschitz r ∧ r a = b ∧
      (∃ W₁ : Set (Sph n), IsOpen W₁ ∧ W₁.Nonempty ∧ W₁ ⊆ U₁ ∧ ∀ x ∈ W₁, r x = x) ∧
      (∃ W₂ : Set (Sph n), IsOpen W₂ ∧ W₂.Nonempty ∧ W₂ ⊆ U₂ ∧ ∀ x ∈ W₂, r x = x) := by
  by_cases hab : a = b
  · rw [hab]
    exact ⟨1, isBiLipschitz_one, rfl, ⟨U₁, hU1, hne1, subset_rfl, fun _ _ => rfl⟩,
      ⟨U₂, hU2, hne2, subset_rfl, fun _ _ => rfl⟩⟩
  have open_inf : ∀ {U : Set (Sph n)}, IsOpen U → U.Nonempty → ∃ q ∈ U, q ≠ a ∧ q ≠ b := by
    intro U hU ⟨x₀, hx₀⟩
    rcases sphere_exists_third (by omega : 1 ≤ n) x₀ a with ⟨p, hpx, _⟩
    have hU' : IsOpen ((stereoChart p).symm ⁻¹' U) :=
      hU.preimage ((stereoChart p).continuousOn_invFun.comp_continuous continuous_id
        (fun _ => by rw [stereoChart_target]; trivial))
    set u₀ := stereoChart p x₀
    have hu₀ : u₀ ∈ (stereoChart p).symm ⁻¹' U := by
      change (stereoChart p).symm u₀ ∈ U
      rwa [stereo_left_inv_of_ne p hpx.symm]
    rcases Metric.isOpen_iff.mp hU' u₀ hu₀ with ⟨ρ, hρ, hball⟩
    let e0 : Euc n := EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)
    have he0 : ‖e0‖ = 1 := by simp [e0]
    let pts : Fin 3 → Euc n := fun k => u₀ + ((k : ℝ) * ρ / 4) • e0
    have hpts_mem : ∀ k : Fin 3, (stereoChart p).symm (pts k) ∈ U := by
      intro k
      apply hball
      rw [Metric.mem_ball, dist_eq_norm]
      simp only [pts, add_sub_cancel_left, norm_smul, he0, mul_one, Real.norm_eq_abs]
      have hk : (k : ℝ) ≤ 2 := by fin_cases k <;> norm_num
      have hnn : 0 ≤ (k : ℝ) * ρ / 4 := by positivity
      rw [abs_of_nonneg hnn]
      nlinarith
    have hpts_inj : Function.Injective (fun k : Fin 3 => (stereoChart p).symm (pts k)) := by
      intro k₁ k₂ h
      have h1 : pts k₁ = pts k₂ := by
        have := congrArg (stereoChart p) h
        simpa [stereo_right_inv_all] using this
      have h2 := congrArg (fun z : Euc n => (z - u₀) ⟨0, by omega⟩) h1
      simp [pts, e0] at h2
      have h3 : (k₁ : ℕ) = (k₂ : ℕ) := by
        have := h2.resolve_right hρ.ne'
        exact_mod_cast this
      exact Fin.ext h3
    by_contra hnone
    push Not at hnone
    have h01 : (stereoChart p).symm (pts 0) = a ∨ (stereoChart p).symm (pts 0) = b := by
      by_cases ha : (stereoChart p).symm (pts 0) = a
      · exact Or.inl ha
      · exact Or.inr (hnone _ (hpts_mem 0) ha)
    have h11 : (stereoChart p).symm (pts 1) = a ∨ (stereoChart p).symm (pts 1) = b := by
      by_cases ha : (stereoChart p).symm (pts 1) = a
      · exact Or.inl ha
      · exact Or.inr (hnone _ (hpts_mem 1) ha)
    have h21 : (stereoChart p).symm (pts 2) = a ∨ (stereoChart p).symm (pts 2) = b := by
      by_cases ha : (stereoChart p).symm (pts 2) = a
      · exact Or.inl ha
      · exact Or.inr (hnone _ (hpts_mem 2) ha)
    rcases h01 with h0 | h0 <;> rcases h11 with h1 | h1 <;> rcases h21 with h2 | h2
    · exact absurd (hpts_inj (h0.trans h1.symm)) (by decide)
    · exact absurd (hpts_inj (h0.trans h1.symm)) (by decide)
    · exact absurd (hpts_inj (h0.trans h2.symm)) (by decide)
    · exact absurd (hpts_inj (h1.trans h2.symm)) (by decide)
    · exact absurd (hpts_inj (h1.trans h2.symm)) (by decide)
    · exact absurd (hpts_inj (h0.trans h2.symm)) (by decide)
    · exact absurd (hpts_inj (h0.trans h1.symm)) (by decide)
    · exact absurd (hpts_inj (h0.trans h1.symm)) (by decide)
  rcases open_inf hU1 hne1 with ⟨q₁, hq1, hq1a, hq1b⟩
  rcases open_inf hU2 hne2 with ⟨q₂, hq2, hq2a, hq2b⟩
  set ua := stereoChart q₁ a
  set ub := stereoChart q₁ b
  have ha_eq : (stereoChart q₁).symm ua = a := stereo_left_inv_of_ne q₁ hq1a.symm
  have hb_eq : (stereoChart q₁).symm ub = b := stereo_left_inv_of_ne q₁ hq1b.symm
  by_cases hq12 : q₂ = q₁
  · set δ : ℝ := 2 * ‖ub - ua‖ + 1
    have hδ : 0 < δ := by positivity
    have hw : ‖ub - ua‖ ≤ δ / 2 := by linarith [norm_nonneg (ub - ua)]
    set T := pushMap ua (ub - ua) δ hδ hw
    set r := eucToSph q₁ T
    set R : ℝ := ‖ua‖ + δ
    have hR : 0 ≤ R := by positivity
    have hrad : 0 < 4 / Real.sqrt (R ^ 2 + 4) := by positivity
    have hfixB : ∀ x ∈ Metric.ball q₁ (4 / Real.sqrt (R ^ 2 + 4)), r x = x :=
      eucToSph_fix_ball_of_fix_large q₁ T R hR fun z hz =>
        pushMap_fix_outside ua (ub - ua) δ hδ hw (by linarith [norm_le_insert' z ua])
    refine ⟨r, isBiLipschitz_eucToSph q₁ T (isBiLipschitz_pushMap ua (ub - ua) δ hδ hw), ?_, ?_, ?_⟩
    · rw [← ha_eq, ← hb_eq]
      change eucToSph q₁ T ((stereoChart q₁).symm ua) = (stereoChart q₁).symm ub
      rw [eucToSph_symm_apply, pushMap_center, add_sub_cancel]
    · exact ⟨U₁ ∩ Metric.ball q₁ (4 / Real.sqrt (R ^ 2 + 4)), hU1.inter Metric.isOpen_ball,
        ⟨q₁, hq1, Metric.mem_ball_self hrad⟩, Set.inter_subset_left, fun x hx => hfixB x hx.2⟩
    · exact ⟨U₂ ∩ Metric.ball q₁ (4 / Real.sqrt (R ^ 2 + 4)), hU2.inter Metric.isOpen_ball,
        ⟨q₁, by rwa [← hq12], Metric.mem_ball_self hrad⟩, Set.inter_subset_left, fun x hx => hfixB x hx.2⟩
  · set uc := stereoChart q₁ q₂
    have hq2_eq : (stereoChart q₁).symm uc = q₂ := stereo_left_inv_of_ne q₁ hq12
    have hca : uc ≠ ua := fun h => hq2a (by rw [← hq2_eq, ← ha_eq, h])
    have hcb : uc ≠ ub := fun h => hq2b (by rw [← hq2_eq, ← hb_eq, h])
    rcases exists_avoiding_midpoint hn ua ub uc hca hcb with ⟨um, hseg1, hseg2⟩
    rcases seg_min_dist_pos ua um uc hseg1 with ⟨ε₁, hε1, hmin1⟩
    rcases seg_min_dist_pos um ub uc hseg2 with ⟨ε₂, hε2, hmin2⟩
    set ε : ℝ := min ε₁ ε₂
    have hε : 0 < ε := lt_min hε1 hε2
    rcases push_segment_avoid ua um uc ε hε (fun t ht => le_trans (min_le_left _ _) (hmin1 t ht)) with
      ⟨T₁, R₁, hR1, hT1_lip, hT1_a, hT1_c, hT1_R⟩
    rcases push_segment_avoid um ub uc ε hε (fun t ht => le_trans (min_le_right _ _) (hmin2 t ht)) with
      ⟨T₂, R₂, hR2, hT2_lip, hT2_m, hT2_c, hT2_R⟩
    set T := T₂ * T₁
    set R := max R₁ R₂
    have hR : 0 ≤ R := le_trans hR1 (le_max_left _ _)
    set r := eucToSph q₁ T
    have hrad : 0 < 4 / Real.sqrt (R ^ 2 + 4) := by positivity
    have hfixB1 : ∀ x ∈ Metric.ball q₁ (4 / Real.sqrt (R ^ 2 + 4)), r x = x :=
      eucToSph_fix_ball_of_fix_large q₁ T R hR fun z hz => by
        change T₂ (T₁ z) = z
        rw [hT1_R z (le_trans (le_max_left _ _) hz), hT2_R z (le_trans (le_max_right _ _) hz)]
    have hopenW2 : IsOpen ((stereoChart q₁).symm '' Metric.ball uc (ε / 2)) := by
      have hopen : IsOpen ((stereoChart q₁).source ∩ (stereoChart q₁) ⁻¹' Metric.ball uc (ε / 2)) :=
        (stereoChart q₁).continuousOn_toFun.isOpen_inter_preimage
          (stereoChart q₁).open_source Metric.isOpen_ball
      convert hopen using 1
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨(stereoChart q₁).map_target (by rw [stereoChart_target]; trivial),
          by simpa [stereo_right_inv_all] using hy⟩
      · rintro ⟨hx, hux⟩
        exact ⟨stereoChart q₁ x, hux, (stereoChart q₁).left_inv hx⟩
    refine ⟨r, isBiLipschitz_eucToSph q₁ T (isBiLipschitz_mul hT2_lip hT1_lip), ?_, ?_, ?_⟩
    · rw [← ha_eq, ← hb_eq]
      change eucToSph q₁ T ((stereoChart q₁).symm ua) = (stereoChart q₁).symm ub
      rw [eucToSph_symm_apply]
      change (stereoChart q₁).symm (T₂ (T₁ ua)) = (stereoChart q₁).symm ub
      rw [hT1_a, hT2_m]
    · exact ⟨U₁ ∩ Metric.ball q₁ (4 / Real.sqrt (R ^ 2 + 4)), hU1.inter Metric.isOpen_ball,
        ⟨q₁, hq1, Metric.mem_ball_self hrad⟩, Set.inter_subset_left, fun x hx => hfixB1 x hx.2⟩
    · refine ⟨U₂ ∩ (stereoChart q₁).symm '' Metric.ball uc (ε / 2), hU2.inter hopenW2,
        ⟨q₂, hq2, uc, Metric.mem_ball_self (by linarith), hq2_eq⟩, Set.inter_subset_left, ?_⟩
      rintro x ⟨-, y, hy, rfl⟩
      rw [eucToSph_symm_apply]
      change (stereoChart q₁).symm (T₂ (T₁ y)) = (stereoChart q₁).symm y
      rw [hT1_c y hy, hT2_c y hy]

private lemma topStable_sphToEuc_single {n : ℕ} (hn : 1 ≤ n) (p₀ : Sph n)
    (g : Equiv.Perm (Sph n)) (hgp : g p₀ = p₀) (hg_homeo : IsHomeo g) (hg_fix : FixesOpen g) :
    TopStable (sphToEuc p₀ g hgp) := by
  refine topStable_single ?_ ?_
  · constructor
    · have h1 : Continuous (fun u : Euc n => g ((stereoChart p₀).symm u)) :=
        hg_homeo.1.comp ((stereoChart p₀).continuousOn_invFun.comp_continuous continuous_id
          (fun _ => by rw [stereoChart_target]; trivial))
      exact (stereoChart p₀).continuousOn_toFun.comp_continuous h1 fun u => by
        rw [stereoChart_source]
        exact fun h => stereo_symm_ne p₀ u (g.injective (h.trans hgp.symm))
    · have hgp' : g.symm p₀ = p₀ := by rw [Equiv.symm_apply_eq]; exact hgp.symm
      have h1 : Continuous (fun u : Euc n => g.symm ((stereoChart p₀).symm u)) :=
        hg_homeo.2.comp ((stereoChart p₀).continuousOn_invFun.comp_continuous continuous_id
          (fun _ => by rw [stereoChart_target]; trivial))
      exact (stereoChart p₀).continuousOn_toFun.comp_continuous h1 fun u => by
        rw [stereoChart_source]
        exact fun h => stereo_symm_ne p₀ u (g.symm.injective (h.trans hgp'.symm))
  · rcases hg_fix with ⟨U, hU, ⟨u₀, hu₀⟩, hUfix⟩
    have hne_open : (U \ {p₀}).Nonempty := by
      by_cases hu : u₀ = p₀
      · rcases sphere_exists_third hn p₀ (-p₀) with ⟨p₁, hp1, _⟩
        have hU' : IsOpen ((stereoChart p₁).symm ⁻¹' U) :=
          hU.preimage ((stereoChart p₁).continuousOn_invFun.comp_continuous continuous_id
            (fun _ => by rw [stereoChart_target]; trivial))
        set v₀ := stereoChart p₁ p₀
        have hv₀ : v₀ ∈ (stereoChart p₁).symm ⁻¹' U := by
          change (stereoChart p₁).symm v₀ ∈ U
          rw [stereo_left_inv_of_ne p₁ hp1.symm, ← hu]
          exact hu₀
        rcases Metric.isOpen_iff.mp hU' v₀ hv₀ with ⟨ρ, hρ, hball⟩
        let e0 : Euc n := EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)
        set v₁ := v₀ + (ρ / 2) • e0
        have hv1_mem : (stereoChart p₁).symm v₁ ∈ U := by
          apply hball
          rw [Metric.mem_ball, dist_eq_norm]
          simp [v₁, e0, norm_smul, abs_of_pos hρ]
          linarith
        have hv1_ne : (stereoChart p₁).symm v₁ ≠ p₀ := by
          intro h
          have h1 : v₁ = v₀ := by
            have := congrArg (stereoChart p₁) h
            rw [stereo_right_inv_all] at this
            exact this
          have h2 := congrArg (fun z : Euc n => (z - v₀) ⟨0, by omega⟩) h1
          simp [v₁, e0] at h2
          linarith
        exact ⟨(stereoChart p₁).symm v₁, hv1_mem, hv1_ne⟩
      · exact ⟨u₀, hu₀, hu⟩
    rcases hne_open with ⟨x₁, hx1U, hx1ne⟩
    refine ⟨(stereoChart p₀).symm ⁻¹' U,
      hU.preimage ((stereoChart p₀).continuousOn_invFun.comp_continuous continuous_id
        (fun _ => by rw [stereoChart_target]; trivial)),
      ⟨stereoChart p₀ x₁, by
        change (stereoChart p₀).symm (stereoChart p₀ x₁) ∈ U
        rwa [stereo_left_inv_of_ne p₀ hx1ne]⟩,
      fun u hu => ?_⟩
    change stereoChart p₀ (g ((stereoChart p₀).symm u)) = u
    rw [hUfix _ hu, stereo_right_inv_all]

private lemma topStable_sphToEuc {n : ℕ} (hn : 2 ≤ n) (p₀ : Sph n)
    (f : Equiv.Perm (Sph n)) (hfv : f p₀ = p₀) (htop : TopStable f) :
    TopStable (sphToEuc p₀ f hfv) := by
  rcases htop with ⟨l, hl, rfl⟩
  have hmain : ∀ (k : ℕ) (l : List (Equiv.Perm (Sph n))), l.length = k →
      (∀ g ∈ l, IsHomeo g ∧ FixesOpen g) → (hfix : l.prod p₀ = p₀) →
      TopStable (sphToEuc p₀ l.prod hfix) := by
    intro k
    induction k with
    | zero =>
      intro l hlen _ hfix
      cases l with
      | nil =>
        have : sphToEuc p₀ (1 : Equiv.Perm (Sph n)) hfix = 1 := by
          ext1 u; simp [sphToEuc, stereo_right_inv_all]
        simpa [this] using topStable_one
      | cons _ _ => simp at hlen
    | succ k ih =>
      intro l hlen hl hfix
      cases k with
      | zero =>
        rcases l with _ | ⟨g, l'⟩
        · simp at hlen
        · have hl' : l' = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen)
          subst hl'
          have hg := hl g (by simp)
          have hgp : g p₀ = p₀ := by simpa using hfix
          have heq : sphToEuc p₀ ([g].prod) hfix = sphToEuc p₀ g hgp := by
            ext1 u; simp [sphToEuc]
          rw [heq]
          exact topStable_sphToEuc_single (by omega) p₀ g hgp hg.1 hg.2
      | succ k' =>
        have hsplit : ∃ (init : List (Equiv.Perm (Sph n))) (a b : Equiv.Perm (Sph n)),
            l = init ++ [a, b] := by
          rcases hrev_eq : l.reverse with _ | ⟨b, _ | ⟨a, rest⟩⟩
          · have : l.length = 0 := by rw [← List.length_reverse, hrev_eq]; rfl
            omega
          · have : l.length = 1 := by rw [← List.length_reverse, hrev_eq]; rfl
            omega
          · refine ⟨rest.reverse, a, b, ?_⟩
            have := congrArg List.reverse hrev_eq
            simpa [List.reverse_reverse, List.append_assoc] using this
        rcases hsplit with ⟨init, a, b, rfl⟩
        have ha := hl a (by simp)
        have hb := hl b (by simp)
        rcases ha.2 with ⟨Ua, hUa, hnea, hfixa⟩
        rcases hb.2 with ⟨Ub, hUb, hneb, hfixb⟩
        rcases sphere_push_fixing_two_opens hn (b p₀) p₀ hUa hnea hUb hneb with
          ⟨r, hr_lip, hrb, ⟨Wa, hWa, hneWa, hWaSub, hfixWa⟩, ⟨Wb, hWb, hneWb, hWbSub, hfixWb⟩⟩
        have hr_homeo : IsHomeo r := isHomeo_of_isBiLipschitz hr_lip
        set a' : Equiv.Perm (Sph n) := a * r⁻¹
        set b' : Equiv.Perm (Sph n) := r * b
        have hb'_p : b' p₀ = p₀ := by change r (b p₀) = p₀; exact hrb
        have hprod_eq : (init ++ [a, b]).prod = (init ++ [a']).prod * b' := by
          simp only [List.prod_append, List.prod_cons, List.prod_nil, mul_one, a', b']
          group
        have hinit_p : (init ++ [a']).prod p₀ = p₀ := by
          have h1 : ((init ++ [a']).prod * b') p₀ = p₀ := by rwa [← hprod_eq]
          change (init ++ [a']).prod (b' p₀) = p₀ at h1
          rwa [hb'_p] at h1
        have ha'_homeo : IsHomeo a' := isHomeo_mul ha.1 (isHomeo_inv hr_homeo)
        have ha'_fix : FixesOpen a' := by
          refine ⟨Wa, hWa, hneWa, fun x hx => ?_⟩
          change a (r.symm x) = x
          have hrx : r.symm x = x := by rw [Equiv.symm_apply_eq]; exact (hfixWa x hx).symm
          rw [hrx]
          exact hfixa x (hWaSub hx)
        have hb'_homeo : IsHomeo b' := isHomeo_mul hr_homeo hb.1
        have hb'_fix : FixesOpen b' := by
          refine ⟨Wb, hWb, hneWb, fun x hx => ?_⟩
          change r (b x) = x
          rw [hfixb x (hWbSub hx), hfixWb x hx]
        have hinit_len : (init ++ [a']).length = k' + 1 := by
          simp only [List.length_append, List.length_cons, List.length_nil] at hlen ⊢
          omega
        have hinit_all : ∀ g ∈ init ++ [a'], IsHomeo g ∧ FixesOpen g := by
          intro g hg
          rcases List.mem_append.mp hg with h | h
          · exact hl g (by simp [h])
          · simp only [List.mem_singleton] at h; subst h; exact ⟨ha'_homeo, ha'_fix⟩
        have hih := ih (init ++ [a']) hinit_len hinit_all hinit_p
        have hb'_top : TopStable (sphToEuc p₀ b' hb'_p) :=
          topStable_sphToEuc_single (by omega) p₀ b' hb'_p hb'_homeo hb'_fix
        have hcomp : sphToEuc p₀ (init ++ [a, b]).prod hfix =
            sphToEuc p₀ (init ++ [a']).prod hinit_p * sphToEuc p₀ b' hb'_p := by
          rw [← sphToEuc_mul p₀ (init ++ [a']).prod b' hinit_p hb'_p]
          ext1 u
          simp [sphToEuc, hprod_eq]
        rw [hcomp]
        exact topStable_mul hih hb'_top
  exact hmain l.length l rfl hl hfv

/-! Section 5: Orientation-preserving affine maps on Euc n are LipStable -/

private lemma lipStable_translation {n : ℕ} (v : Euc n) :
    LipStable (Equiv.addRight v) := by
  by_cases hv : v = 0
  · subst hv
    have : Equiv.addRight (0 : Euc n) = 1 := by ext1 x; simp
    rw [this]; exact lipStable_one
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let e : Euc n := ‖v‖⁻¹ • v
  have he_norm : ‖e‖ = 1 := by
    simp [e, norm_smul, hv_pos.ne']
  let h : ℝ → ℝ := fun t => t + min ‖v‖ (max 0 t)
  let hinv : ℝ → ℝ := fun s => s - min ‖v‖ (max 0 (s / 2))
  have hh_left : ∀ t : ℝ, hinv (h t) = t := by
    intro t
    simp only [h, hinv]
    by_cases h1 : t ≤ 0
    · have h2 : max (0 : ℝ) t = 0 := max_eq_left h1
      have h3 : min ‖v‖ (0 : ℝ) = 0 := min_eq_right hv_pos.le
      have h4 : max (0 : ℝ) (t / 2) = 0 := max_eq_left (by linarith)
      rw [h2, h3, add_zero, h4, h3, sub_zero]
    · push Not at h1
      by_cases h2 : t ≤ ‖v‖
      · have h3 : max (0 : ℝ) t = t := max_eq_right h1.le
        have h4 : min ‖v‖ t = t := min_eq_right h2
        have h5 : (t + t) / 2 = t := by ring
        rw [h3, h4, h5, h3, h4]; ring
      · push Not at h2
        have h3 : max (0 : ℝ) t = t := max_eq_right (by linarith)
        have h4 : min ‖v‖ t = ‖v‖ := min_eq_left h2.le
        have h5 : max (0 : ℝ) ((t + ‖v‖) / 2) = (t + ‖v‖) / 2 := max_eq_right (by linarith)
        have h6 : min ‖v‖ ((t + ‖v‖) / 2) = ‖v‖ := min_eq_left (by linarith)
        rw [h3, h4, h5, h6]; ring
  have hh_right : ∀ s : ℝ, h (hinv s) = s := by
    intro s
    simp only [h, hinv]
    by_cases h1 : s ≤ 0
    · have h2 : max (0 : ℝ) (s / 2) = 0 := max_eq_left (by linarith)
      have h3 : min ‖v‖ (0 : ℝ) = 0 := min_eq_right hv_pos.le
      have h4 : max (0 : ℝ) s = 0 := max_eq_left h1
      rw [h2, h3, sub_zero, h4, h3, add_zero]
    · push Not at h1
      by_cases h2 : s ≤ 2 * ‖v‖
      · have h3 : max (0 : ℝ) (s / 2) = s / 2 := max_eq_right (by linarith)
        have h4 : min ‖v‖ (s / 2) = s / 2 := min_eq_right (by linarith)
        have h5 : s - s / 2 = s / 2 := by ring
        rw [h3, h4, h5, h3, h4]; ring
      · push Not at h2
        have h3 : max (0 : ℝ) (s / 2) = s / 2 := max_eq_right (by linarith)
        have h4 : min ‖v‖ (s / 2) = ‖v‖ := min_eq_left (by linarith)
        have h5 : max (0 : ℝ) (s - ‖v‖) = s - ‖v‖ := max_eq_right (by linarith)
        have h6 : min ‖v‖ (s - ‖v‖) = ‖v‖ := min_eq_left (by linarith)
        rw [h3, h4, h5, h6]; ring
  let g : Equiv.Perm (Euc n) :=
    { toFun := fun x => x + min ‖v‖ (max 0 ⟪x, e⟫_ℝ) • e
      invFun := fun y => y - min ‖v‖ (max 0 (⟪y, e⟫_ℝ / 2)) • e
      left_inv := fun x => by
        dsimp only
        have hin : ⟪x + min ‖v‖ (max 0 ⟪x, e⟫_ℝ) • e, e⟫_ℝ = h ⟪x, e⟫_ℝ := by
          rw [inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq, he_norm]
          simp [h]
        rw [hin]
        have hsub : min ‖v‖ (max 0 ⟪x, e⟫_ℝ) - min ‖v‖ (max 0 (h ⟪x, e⟫_ℝ / 2)) = 0 := by
          have := hh_left ⟪x, e⟫_ℝ
          simp only [h, hinv] at this
          linarith
        calc x + min ‖v‖ (max 0 ⟪x, e⟫_ℝ) • e - min ‖v‖ (max 0 (h ⟪x, e⟫_ℝ / 2)) • e
            = x + (min ‖v‖ (max 0 ⟪x, e⟫_ℝ) - min ‖v‖ (max 0 (h ⟪x, e⟫_ℝ / 2))) • e := by module
          _ = x := by rw [hsub, zero_smul, add_zero]
      right_inv := fun y => by
        dsimp only
        have hin : ⟪y - min ‖v‖ (max 0 (⟪y, e⟫_ℝ / 2)) • e, e⟫_ℝ = hinv ⟪y, e⟫_ℝ := by
          rw [inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, he_norm]
          simp [hinv]
        rw [hin]
        have hsub : -min ‖v‖ (max 0 (⟪y, e⟫_ℝ / 2)) + min ‖v‖ (max 0 (hinv ⟪y, e⟫_ℝ)) = 0 := by
          have := hh_right ⟪y, e⟫_ℝ
          simp only [h, hinv] at this
          linarith
        calc y - min ‖v‖ (max 0 (⟪y, e⟫_ℝ / 2)) • e + min ‖v‖ (max 0 (hinv ⟪y, e⟫_ℝ)) • e
            = y + (-min ‖v‖ (max 0 (⟪y, e⟫_ℝ / 2)) + min ‖v‖ (max 0 (hinv ⟪y, e⟫_ℝ))) • e := by module
          _ = y := by rw [hsub, zero_smul, add_zero] }
  have hg_lip : IsBiLipschitz g := by
    refine ⟨2, ?_, ?_⟩
    · rw [lipschitzWith_iff_dist_le_mul]
      intro x y
      simp only [g, Equiv.coe_fn_mk, dist_eq_norm, NNReal.coe_ofNat]
      have hsub : (x + min ‖v‖ (max 0 ⟪x, e⟫_ℝ) • e) - (y + min ‖v‖ (max 0 ⟪y, e⟫_ℝ) • e) =
          (x - y) + (min ‖v‖ (max 0 ⟪x, e⟫_ℝ) - min ‖v‖ (max 0 ⟪y, e⟫_ℝ)) • e := by module
      rw [hsub]
      have htr := norm_add_le (x - y) ((min ‖v‖ (max 0 ⟪x, e⟫_ℝ) - min ‖v‖ (max 0 ⟪y, e⟫_ℝ)) • e)
      rw [norm_smul, he_norm, mul_one, Real.norm_eq_abs] at htr
      have h1 := abs_min_const_sub_le ‖v‖ (max 0 ⟪x, e⟫_ℝ) (max 0 ⟪y, e⟫_ℝ)
      have h2 := abs_max_zero_sub_le ⟪x, e⟫_ℝ ⟪y, e⟫_ℝ
      have h3 : |⟪x, e⟫_ℝ - ⟪y, e⟫_ℝ| ≤ ‖x - y‖ := by
        rw [← inner_sub_left]
        simpa [he_norm] using abs_real_inner_le_norm (x - y) e
      linarith
    · rw [lipschitzWith_iff_dist_le_mul]
      intro x y
      simp only [g, Equiv.coe_fn_symm_mk, dist_eq_norm, NNReal.coe_ofNat]
      have hsub : (x - min ‖v‖ (max 0 (⟪x, e⟫_ℝ / 2)) • e) -
          (y - min ‖v‖ (max 0 (⟪y, e⟫_ℝ / 2)) • e) =
          (x - y) - (min ‖v‖ (max 0 (⟪x, e⟫_ℝ / 2)) - min ‖v‖ (max 0 (⟪y, e⟫_ℝ / 2))) • e := by
        module
      rw [hsub]
      have htr := norm_sub_le (x - y)
        ((min ‖v‖ (max 0 (⟪x, e⟫_ℝ / 2)) - min ‖v‖ (max 0 (⟪y, e⟫_ℝ / 2))) • e)
      rw [norm_smul, he_norm, mul_one, Real.norm_eq_abs] at htr
      have h1 := abs_min_const_sub_le ‖v‖ (max 0 (⟪x, e⟫_ℝ / 2)) (max 0 (⟪y, e⟫_ℝ / 2))
      have h2 := abs_max_zero_sub_le (⟪x, e⟫_ℝ / 2) (⟪y, e⟫_ℝ / 2)
      have h3 : |⟪x, e⟫_ℝ / 2 - ⟪y, e⟫_ℝ / 2| ≤ ‖x - y‖ := by
        have heq : ⟪x, e⟫_ℝ / 2 - ⟪y, e⟫_ℝ / 2 = ⟪x - y, e⟫_ℝ / 2 := by rw [inner_sub_left]; ring
        rw [heq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have := abs_real_inner_le_norm (x - y) e
        rw [he_norm, mul_one] at this
        linarith [norm_nonneg (x - y)]
      linarith
  have htr_lip : IsBiLipschitz (Equiv.addRight v) := by
    refine ⟨1, ?_, ?_⟩
    · rw [lipschitzWith_iff_dist_le_mul]; intro x y; simp [dist_eq_norm]
    · rw [lipschitzWith_iff_dist_le_mul]; intro x y; simp [dist_eq_norm]
  refine lipStable_of_agree_and_fix htr_lip hg_lip ?_ ?_
  · refine ⟨{x : Euc n | ⟪x, e⟫_ℝ < 0},
      isOpen_lt (continuous_id.inner continuous_const) continuous_const,
      ⟨-e, by simp [he_norm]⟩, fun x hx => ?_⟩
    change ⟪x, e⟫_ℝ < 0 at hx
    change x + min ‖v‖ (max 0 ⟪x, e⟫_ℝ) • e = x
    have h1 : max (0 : ℝ) ⟪x, e⟫_ℝ = 0 := max_eq_left hx.le
    have h2 : min ‖v‖ (0 : ℝ) = 0 := min_eq_right hv_pos.le
    rw [h1, h2, zero_smul, add_zero]
  · refine ⟨{x : Euc n | ‖v‖ < ⟪x, e⟫_ℝ},
      isOpen_lt continuous_const (continuous_id.inner continuous_const),
      ⟨(‖v‖ + 1) • e, by simp [inner_smul_left, he_norm]⟩, fun x hx => ?_⟩
    change ‖v‖ < ⟪x, e⟫_ℝ at hx
    change x + min ‖v‖ (max 0 ⟪x, e⟫_ℝ) • e = x + v
    have h1 : max (0 : ℝ) ⟪x, e⟫_ℝ = ⟪x, e⟫_ℝ := max_eq_right (by linarith)
    have h2 : min ‖v‖ ⟪x, e⟫_ℝ = ‖v‖ := min_eq_left hx.le
    rw [h1, h2]
    simp [e, smul_smul, mul_inv_cancel₀ hv_pos.ne']

private noncomputable def matToCLE {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.det ≠ 0) :
    Euc n ≃L[ℝ] Euc n :=
  ((EuclideanSpace.equiv (Fin n) ℝ).toLinearEquiv.trans
    (((Matrix.toLin' M).equivOfDetNeZero (by simpa using hM)).trans
      (EuclideanSpace.equiv (Fin n) ℝ).symm.toLinearEquiv)).toContinuousLinearEquiv

private noncomputable def matToPerm {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.det ≠ 0) :
    Equiv.Perm (Euc n) :=
  (matToCLE M hM).toEquiv

private lemma matToPerm_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.det ≠ 0)
    (x : Euc n) (i : Fin n) :
    matToPerm M hM x i = ∑ j : Fin n, M i j * x j := by
  simp [matToPerm, matToCLE, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]

private lemma matToPerm_mul {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.det ≠ 0) (hB : B.det ≠ 0) :
    matToPerm (A * B) (by simp [hA, hB]) = matToPerm A hA * matToPerm B hB := by
  ext x i
  simp only [Equiv.Perm.coe_mul, Function.comp_apply, matToPerm_apply, Matrix.mul_apply,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring

private lemma isBiLipschitz_cle {n : ℕ} (e : Euc n ≃L[ℝ] Euc n) :
    IsBiLipschitz e.toEquiv := by
  refine ⟨max ‖e.toContinuousLinearMap‖₊ ‖e.symm.toContinuousLinearMap‖₊, ?_, ?_⟩
  · exact e.toContinuousLinearMap.lipschitz.weaken (le_max_left _ _)
  · exact e.symm.toContinuousLinearMap.lipschitz.weaken (le_max_right _ _)

private lemma isBiLipschitz_matToPerm {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.det ≠ 0) :
    IsBiLipschitz (matToPerm M hM) :=
  isBiLipschitz_cle (matToCLE M hM)

private lemma lipStable_transvection {n : ℕ} (t : Matrix.TransvectionStruct (Fin n) ℝ) :
    LipStable (matToPerm t.toMatrix (by simp)) := by
  let g : Equiv.Perm (Euc n) :=
    { toFun := fun x => x + (t.c * max 0 (x t.j)) • EuclideanSpace.single t.i (1 : ℝ)
      invFun := fun y => y - (t.c * max 0 (y t.j)) • EuclideanSpace.single t.i (1 : ℝ)
      left_inv := fun x => by
        ext k
        have hxj : (x + (t.c * max 0 (x t.j)) • EuclideanSpace.single t.i (1 : ℝ)) t.j = x t.j := by
          simp [t.hij.symm]
        simp [hxj]
      right_inv := fun y => by
        ext k
        have hyj : (y - (t.c * max 0 (y t.j)) • EuclideanSpace.single t.i (1 : ℝ)) t.j = y t.j := by
          simp [t.hij.symm]
        simp [hyj] }
  have hg_lip : IsBiLipschitz g := by
    set K : NNReal := Real.toNNReal (1 + |t.c|)
    have hK_coe : (K : ℝ) = 1 + |t.c| := Real.coe_toNNReal _ (by positivity)
    refine ⟨K, ?_, ?_⟩
    · rw [lipschitzWith_iff_dist_le_mul]
      intro x y
      rw [hK_coe]
      simp only [g, Equiv.coe_fn_mk, dist_eq_norm]
      have hsub : (x + (t.c * max 0 (x t.j)) • EuclideanSpace.single t.i (1 : ℝ)) -
          (y + (t.c * max 0 (y t.j)) • EuclideanSpace.single t.i (1 : ℝ)) =
          (x - y) + (t.c * (max 0 (x t.j) - max 0 (y t.j))) • EuclideanSpace.single t.i (1 : ℝ) := by
        module
      rw [hsub]
      have htr := norm_add_le (x - y)
        ((t.c * (max 0 (x t.j) - max 0 (y t.j))) • EuclideanSpace.single t.i (1 : ℝ))
      have he : ‖(EuclideanSpace.single t.i (1 : ℝ) : Euc n)‖ = 1 := by simp
      rw [norm_smul, he, mul_one, Real.norm_eq_abs, abs_mul] at htr
      have h1 := abs_max_zero_sub_le (x t.j) (y t.j)
      have h2 : |x t.j - y t.j| ≤ ‖x - y‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) t.j
      nlinarith [abs_nonneg t.c]
    · rw [lipschitzWith_iff_dist_le_mul]
      intro x y
      rw [hK_coe]
      simp only [g, Equiv.coe_fn_symm_mk, dist_eq_norm]
      have hsub : (x - (t.c * max 0 (x t.j)) • EuclideanSpace.single t.i (1 : ℝ)) -
          (y - (t.c * max 0 (y t.j)) • EuclideanSpace.single t.i (1 : ℝ)) =
          (x - y) - (t.c * (max 0 (x t.j) - max 0 (y t.j))) • EuclideanSpace.single t.i (1 : ℝ) := by
        module
      rw [hsub]
      have htr := norm_sub_le (x - y)
        ((t.c * (max 0 (x t.j) - max 0 (y t.j))) • EuclideanSpace.single t.i (1 : ℝ))
      have he : ‖(EuclideanSpace.single t.i (1 : ℝ) : Euc n)‖ = 1 := by simp
      rw [norm_smul, he, mul_one, Real.norm_eq_abs, abs_mul] at htr
      have h1 := abs_max_zero_sub_le (x t.j) (y t.j)
      have h2 : |x t.j - y t.j| ≤ ‖x - y‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) t.j
      nlinarith [abs_nonneg t.c]
  refine lipStable_of_agree_and_fix (isBiLipschitz_matToPerm t.toMatrix (by simp)) hg_lip ?_ ?_
  · refine ⟨{x : Euc n | x t.j < 0},
      isOpen_lt (PiLp.continuous_apply 2 _ t.j) continuous_const,
      ⟨-EuclideanSpace.single t.j (1 : ℝ), by simp⟩, fun x hx => ?_⟩
    change x t.j < 0 at hx
    change x + (t.c * max 0 (x t.j)) • EuclideanSpace.single t.i (1 : ℝ) = x
    rw [max_eq_left hx.le, mul_zero, zero_smul, add_zero]
  · refine ⟨{x : Euc n | 0 < x t.j},
      isOpen_lt continuous_const (PiLp.continuous_apply 2 _ t.j),
      ⟨EuclideanSpace.single t.j (1 : ℝ), by simp⟩, fun x hx => ?_⟩
    change 0 < x t.j at hx
    ext k
    simp only [g, Equiv.coe_fn_mk, matToPerm_apply, Matrix.TransvectionStruct.toMatrix,
      Matrix.transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, max_eq_right hx.le]
    by_cases hki : k = t.i
    · rw [hki]
      have hsum : ∑ l : Fin n, ((if t.i = l then (1 : ℝ) else 0) +
          (if t.i = t.i ∧ t.j = l then t.c else 0)) * x l = x t.i + t.c * x t.j := by
        simp [add_mul, Finset.sum_add_distrib]
      simpa [PiLp.single_apply] using hsum.symm
    · have hsum : ∑ l : Fin n, ((if k = l then (1 : ℝ) else 0) +
          (if t.i = k ∧ t.j = l then t.c else 0)) * x l = x k := by
        have hne : ¬(t.i = k) := fun h => hki h.symm
        simp [hne]
      simpa [PiLp.single_apply, hki] using hsum.symm

private lemma lipStable_pos_single_diag {n : ℕ} (i₀ : Fin n) (a : ℝ) (ha : 0 < a) :
    let D : Fin n → ℝ := Function.update (fun _ => (1 : ℝ)) i₀ a
    LipStable (matToPerm (Matrix.diagonal D) (by
      rw [Matrix.det_diagonal]
      refine Finset.prod_ne_zero_iff.mpr fun j _ => ?_
      by_cases hj : j = i₀
      · subst hj; simp [D, ha.ne']
      · simp [D, hj])) := by
  intro D
  let h : ℝ → ℝ := fun t => if 0 ≤ t then a * t else t
  let hinv : ℝ → ℝ := fun s => if 0 ≤ s then a⁻¹ * s else s
  have h1 : ∀ t, hinv (h t) = t := by
    intro t; simp only [h, hinv]
    by_cases ht : 0 ≤ t
    · have : 0 ≤ a * t := mul_nonneg ha.le ht
      simp [ht, this, ← mul_assoc, inv_mul_cancel₀ ha.ne']
    · simp [ht]
  have h2 : ∀ s, h (hinv s) = s := by
    intro s; simp only [h, hinv]
    by_cases hs : 0 ≤ s
    · have : 0 ≤ a⁻¹ * s := mul_nonneg (inv_nonneg.mpr ha.le) hs
      simp [hs, this, ← mul_assoc, mul_inv_cancel₀ ha.ne']
    · simp [hs]
  have hlip_piece : ∀ c : ℝ, 0 < c → ∀ s t : ℝ,
      |(if 0 ≤ s then c * s else s) - (if 0 ≤ t then c * t else t)| ≤ max c 1 * |s - t| := by
    intro c hc s t
    by_cases hs : 0 ≤ s <;> by_cases ht : 0 ≤ t
    · simp only [hs, ht, ↓reduceIte, ← mul_sub, abs_mul, abs_of_pos hc]
      exact mul_le_mul_of_nonneg_right (le_max_left c 1) (abs_nonneg _)
    · push Not at ht
      simp only [hs, ht.not_ge, ↓reduceIte]
      rw [abs_of_nonneg (by nlinarith), abs_of_nonneg (by linarith)]
      nlinarith [le_max_left c 1, le_max_right c 1]
    · push Not at hs
      simp only [hs.not_ge, ht, ↓reduceIte]
      rw [abs_of_nonpos (by nlinarith), abs_of_nonpos (by linarith)]
      nlinarith [le_max_left c 1, le_max_right c 1]
    · simp only [hs, ht, ↓reduceIte]
      nlinarith [le_max_right c 1, abs_nonneg (s - t)]
  let g : Equiv.Perm (Euc n) :=
    { toFun := fun x => WithLp.toLp 2 (Function.update (fun j => x j) i₀ (h (x i₀)))
      invFun := fun y => WithLp.toLp 2 (Function.update (fun j => y j) i₀ (hinv (y i₀)))
      left_inv := fun x => by
        ext j; by_cases hj : j = i₀
        · subst hj; simp [h1]
        · simp [hj]
      right_inv := fun y => by
        ext j; by_cases hj : j = i₀
        · subst hj; simp [h2]
        · simp [hj] }
  have hg_lip : IsBiLipschitz g := by
    set K_r : ℝ := max (max a 1) (max a⁻¹ 1)
    have hKr : 0 ≤ K_r := le_trans (by norm_num) (le_trans (le_max_right a 1) (le_max_left _ _))
    set K : NNReal := Real.toNNReal K_r
    have hK_coe : (K : ℝ) = K_r := Real.coe_toNNReal K_r hKr
    refine ⟨K, ?_, ?_⟩
    · rw [lipschitzWith_iff_dist_le_mul]
      intro x y
      rw [hK_coe, dist_eq_norm, dist_eq_norm]
      have hsq : ‖g x - g y‖ ^ 2 ≤ (K_r * ‖x - y‖) ^ 2 := by
        rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ => ?_
        by_cases hj : j = i₀
        · subst hj
          simp only [g, Equiv.coe_fn_mk, PiLp.sub_apply, Function.update_self, Real.norm_eq_abs]
          have := hlip_piece a ha (x j) (y j)
          have hKa : max a 1 ≤ K_r := le_max_left _ _
          have hle : |h (x j) - h (y j)| ≤ K_r * |x j - y j| :=
            le_trans this (mul_le_mul_of_nonneg_right hKa (abs_nonneg _))
          nlinarith [abs_nonneg (h (x j) - h (y j)), abs_nonneg (x j - y j)]
        · simp only [g, Equiv.coe_fn_mk, PiLp.sub_apply, Function.update_of_ne hj, Real.norm_eq_abs]
          have hK1 : 1 ≤ K_r := le_trans (le_max_right a 1) (le_max_left _ _)
          have hK1sq : 1 ≤ K_r ^ 2 := by nlinarith
          nlinarith [sq_nonneg |x j - y j|]
      have hKr_nn : 0 ≤ K_r * ‖x - y‖ := mul_nonneg hKr (norm_nonneg _)
      nlinarith [norm_nonneg (g x - g y)]
    · rw [lipschitzWith_iff_dist_le_mul]
      intro x y
      rw [hK_coe, dist_eq_norm, dist_eq_norm]
      have hsq : ‖g.symm x - g.symm y‖ ^ 2 ≤ (K_r * ‖x - y‖) ^ 2 := by
        rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ => ?_
        by_cases hj : j = i₀
        · subst hj
          simp only [g, Equiv.coe_fn_symm_mk, PiLp.sub_apply, Function.update_self, Real.norm_eq_abs]
          have := hlip_piece a⁻¹ (inv_pos.mpr ha) (x j) (y j)
          have hKa : max a⁻¹ 1 ≤ K_r := le_max_right _ _
          have hle : |hinv (x j) - hinv (y j)| ≤ K_r * |x j - y j| :=
            le_trans this (mul_le_mul_of_nonneg_right hKa (abs_nonneg _))
          nlinarith [abs_nonneg (hinv (x j) - hinv (y j)), abs_nonneg (x j - y j)]
        · simp only [g, Equiv.coe_fn_symm_mk, PiLp.sub_apply, Function.update_of_ne hj,
            Real.norm_eq_abs]
          have hK1 : 1 ≤ K_r := le_trans (le_max_right a 1) (le_max_left _ _)
          have hK1sq : 1 ≤ K_r ^ 2 := by nlinarith
          nlinarith [sq_nonneg |x j - y j|]
      have hKr_nn : 0 ≤ K_r * ‖x - y‖ := mul_nonneg hKr (norm_nonneg _)
      nlinarith [norm_nonneg (g.symm x - g.symm y)]
  refine lipStable_of_agree_and_fix (isBiLipschitz_matToPerm _ _) hg_lip ?_ ?_
  · refine ⟨{x : Euc n | x i₀ < 0},
      isOpen_lt (PiLp.continuous_apply 2 _ i₀) continuous_const,
      ⟨-EuclideanSpace.single i₀ (1 : ℝ), by simp⟩, fun x hx => ?_⟩
    change x i₀ < 0 at hx
    ext j; by_cases hj : j = i₀
    · rw [hj]; simp [g, h, hx.not_ge]
    · simp [g, hj]
  · refine ⟨{x : Euc n | 0 < x i₀},
      isOpen_lt continuous_const (PiLp.continuous_apply 2 _ i₀),
      ⟨EuclideanSpace.single i₀ (1 : ℝ), by simp⟩, fun x hx => ?_⟩
    change 0 < x i₀ at hx
    ext j
    simp only [g, Equiv.coe_fn_mk, matToPerm_apply, Matrix.diagonal_apply, WithLp.ofLp_toLp]
    by_cases hj : j = i₀
    · rw [hj]; simp [D, h, hx.le]
    · simp [D, hj]

private lemma lipStable_neg_pair_diag {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
    let D : Fin n → ℝ := fun k => if k = i ∨ k = j then -1 else 1
    LipStable (matToPerm (Matrix.diagonal D) (by
      rw [Matrix.det_diagonal]
      refine Finset.prod_ne_zero_iff.mpr fun k _ => by by_cases h : k = i ∨ k = j <;> simp [D, h])) := by
  intro D
  let t1 : Matrix.TransvectionStruct (Fin n) ℝ := ⟨i, j, hij, 1⟩
  let t2 : Matrix.TransvectionStruct (Fin n) ℝ := ⟨j, i, hij.symm, -1⟩
  let R : Matrix (Fin n) (Fin n) ℝ := t1.toMatrix * t2.toMatrix * t1.toMatrix
  have hR_det : R.det ≠ 0 := by simp [R]
  have hR_perm : ∀ (x : Euc n) (k : Fin n),
      matToPerm R hR_det x k =
        if k = i then x j else if k = j then -(x i) else x k := by
    have ht1_app : ∀ (x : Euc n) (k : Fin n),
        matToPerm t1.toMatrix (by simp) x k = if k = i then x i + x j else x k := by
      intro x k
      rw [matToPerm_apply]
      simp only [Matrix.TransvectionStruct.toMatrix, Matrix.transvection, t1,
        Matrix.add_apply, Matrix.one_apply, Matrix.single_apply, add_mul, Finset.sum_add_distrib]
      by_cases hki : k = i
      · rw [hki]; simp
      · have : ¬(i = k) := fun h => hki h.symm
        simp [this, hki]
    have ht2_app : ∀ (x : Euc n) (k : Fin n),
        matToPerm t2.toMatrix (by simp) x k = if k = j then x j - x i else x k := by
      intro x k
      rw [matToPerm_apply]
      simp only [Matrix.TransvectionStruct.toMatrix, Matrix.transvection, t2,
        Matrix.add_apply, Matrix.one_apply, Matrix.single_apply, add_mul, Finset.sum_add_distrib]
      by_cases hkj : k = j
      · rw [hkj]; simp [sub_eq_add_neg]
      · have : ¬(j = k) := fun h => hkj h.symm
        simp [this, hkj]
    have hmul : matToPerm R hR_det =
        matToPerm t1.toMatrix (by simp) * matToPerm t2.toMatrix (by simp) *
        matToPerm t1.toMatrix (by simp) := by
      rw [← matToPerm_mul, ← matToPerm_mul]
    intro x k
    rw [hmul]
    change matToPerm t1.toMatrix (by simp)
      (matToPerm t2.toMatrix (by simp) (matToPerm t1.toMatrix (by simp) x)) k = _
    simp only [ht1_app, ht2_app]
    by_cases hki : k = i
    · rw [hki]; simp [hij, hij.symm]
    · by_cases hkj : k = j
      · rw [hkj]; simp [hij.symm]
      · simp [hki, hkj]
  have hsq : matToPerm (Matrix.diagonal D) (by
      rw [Matrix.det_diagonal]
      refine Finset.prod_ne_zero_iff.mpr fun k _ => by by_cases h : k = i ∨ k = j <;> simp [D, h]) =
      matToPerm R hR_det * matToPerm R hR_det := by
    ext x k
    change matToPerm (Matrix.diagonal D) _ x k = matToPerm R hR_det (matToPerm R hR_det x) k
    rw [matToPerm_apply]
    simp only [Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte, hR_perm]
    by_cases hki : k = i
    · rw [hki]; simp [D, hij.symm]
    · by_cases hkj : k = j
      · rw [hkj]; simp [D, hij.symm]
      · simp [D, hki, hkj]
  have hR_lip : LipStable (matToPerm R hR_det) := by
    have h1 : LipStable (matToPerm t1.toMatrix (by simp)) := lipStable_transvection t1
    have h2 : LipStable (matToPerm t2.toMatrix (by simp)) := lipStable_transvection t2
    have hmul : matToPerm R hR_det =
        matToPerm t1.toMatrix (by simp) * matToPerm t2.toMatrix (by simp) *
        matToPerm t1.toMatrix (by simp) := by
      rw [← matToPerm_mul, ← matToPerm_mul]
    rw [hmul]
    exact lipStable_mul (lipStable_mul h1 h2) h1
  rw [hsq]
  exact lipStable_mul hR_lip hR_lip

private lemma lipStable_pos_diag {n : ℕ} (D : Fin n → ℝ) (hD : ∀ i, 0 < D i) :
    LipStable (matToPerm (Matrix.diagonal D) (by
      rw [Matrix.det_diagonal]
      exact Finset.prod_ne_zero_iff.mpr fun i _ => (hD i).ne')) := by
  have hgen : ∀ S : Finset (Fin n),
      let Ds : Fin n → ℝ := fun i => if i ∈ S then D i else 1
      LipStable (matToPerm (Matrix.diagonal Ds) (by
        rw [Matrix.det_diagonal]
        refine Finset.prod_ne_zero_iff.mpr fun i _ => by by_cases h : i ∈ S <;> simp [Ds, h, (hD i).ne'])) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro Ds
      have h2 : matToPerm (Matrix.diagonal Ds) (by
          rw [Matrix.det_diagonal]
          exact Finset.prod_ne_zero_iff.mpr fun i _ => by simp [Ds]) = 1 := by
        ext x i; simp [matToPerm_apply, Matrix.one_apply, Ds]
      rw [h2]; exact lipStable_one
    | @insert a S haS ih =>
      intro Ds
      let D_prev : Fin n → ℝ := fun i => if i ∈ S then D i else 1
      let D_a : Fin n → ℝ := Function.update (fun _ => (1 : ℝ)) a (D a)
      have hmul : Matrix.diagonal Ds = Matrix.diagonal D_a * Matrix.diagonal D_prev := by
        rw [Matrix.diagonal_mul_diagonal]
        congr 1; ext i
        by_cases hi : i = a
        · subst hi; simp [Ds, D_a, D_prev, haS]
        · simp [Ds, D_a, D_prev, hi]
      have hDs_det : (Matrix.diagonal Ds).det ≠ 0 := by
        rw [Matrix.det_diagonal]
        refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
        by_cases h : i ∈ insert a S
        · rw [show Ds i = D i from if_pos h]; exact (hD i).ne'
        · rw [show Ds i = 1 from if_neg h]; exact one_ne_zero
      have hDa_det : (Matrix.diagonal D_a).det ≠ 0 := by
        rw [Matrix.det_diagonal]
        refine Finset.prod_ne_zero_iff.mpr fun j _ => ?_
        by_cases hj : j = a
        · subst hj; simp [D_a, (hD j).ne']
        · simp [D_a, hj]
      have hDp_det : (Matrix.diagonal D_prev).det ≠ 0 := by
        rw [Matrix.det_diagonal]
        exact Finset.prod_ne_zero_iff.mpr fun i _ => by by_cases h : i ∈ S <;> simp [D_prev, h, (hD i).ne']
      have hpa : LipStable (matToPerm (Matrix.diagonal D_a) hDa_det) :=
        lipStable_pos_single_diag a (D a) (hD a)
      have hperm : matToPerm (Matrix.diagonal Ds) hDs_det =
          matToPerm (Matrix.diagonal D_a) hDa_det * matToPerm (Matrix.diagonal D_prev) hDp_det := by
        rw [← matToPerm_mul]; congr 1
      rw [hperm]
      exact lipStable_mul hpa ih
  have hfinal := hgen Finset.univ
  convert hfinal using 2
  ext i j; simp

private lemma lipStable_sign_diag_even {n : ℕ} (S : Finset (Fin n)) (heven : Even S.card) :
    let D : Fin n → ℝ := fun i => if i ∈ S then -1 else 1
    LipStable (matToPerm (Matrix.diagonal D) (by
      rw [Matrix.det_diagonal]
      exact Finset.prod_ne_zero_iff.mpr fun i _ => by by_cases h : i ∈ S <;> simp [D, h])) := by
  rcases heven with ⟨k, hk⟩
  induction k generalizing S with
  | zero =>
    intro D
    have hS : S = ∅ := Finset.card_eq_zero.mp (by omega)
    have h1 : matToPerm (Matrix.diagonal D) (by
        rw [Matrix.det_diagonal]
        exact Finset.prod_ne_zero_iff.mpr fun i _ => by by_cases h : i ∈ S <;> simp [D, h]) = 1 := by
      ext x i; simp [matToPerm_apply, Matrix.one_apply, D, hS]
    rw [h1]; exact lipStable_one
  | succ k ih =>
    intro D
    rcases Finset.one_lt_card.mp (by omega : 1 < S.card) with ⟨a, ha, b, hb, hab⟩
    set S' := (S.erase a).erase b
    have hb_in : b ∈ S.erase a := Finset.mem_erase.mpr ⟨hab.symm, hb⟩
    have hcard' : S'.card = k + k := by
      have h1 : (S.erase a).card = S.card - 1 := Finset.card_erase_of_mem ha
      have h2 : S'.card = (S.erase a).card - 1 := Finset.card_erase_of_mem hb_in
      omega
    let D_ab : Fin n → ℝ := fun i => if i = a ∨ i = b then -1 else 1
    let D' : Fin n → ℝ := fun i => if i ∈ S' then -1 else 1
    have hmul : Matrix.diagonal D = Matrix.diagonal D_ab * Matrix.diagonal D' := by
      rw [Matrix.diagonal_mul_diagonal]
      congr 1; ext i
      by_cases hia : i = a
      · subst hia; simp [D, D_ab, D', S', ha]
      · by_cases hib : i = b
        · subst hib; simp [D, D_ab, D', S', hb]
        · simp [D, D_ab, D', S', hia, hib]
    have hD_det : (Matrix.diagonal D).det ≠ 0 := by
      rw [Matrix.det_diagonal]
      exact Finset.prod_ne_zero_iff.mpr fun i _ => by by_cases h : i ∈ S <;> simp [D, h]
    have hDab_det : (Matrix.diagonal D_ab).det ≠ 0 := by
      rw [Matrix.det_diagonal]
      exact Finset.prod_ne_zero_iff.mpr fun i _ => by by_cases h : i = a ∨ i = b <;> simp [D_ab, h]
    have hD'_det : (Matrix.diagonal D').det ≠ 0 := by
      rw [Matrix.det_diagonal]
      exact Finset.prod_ne_zero_iff.mpr fun i _ => by by_cases h : i ∈ S' <;> simp [D', h]
    have hp1 := lipStable_neg_pair_diag a b hab
    have hp2 := ih S' hcard'
    have hperm : matToPerm (Matrix.diagonal D) hD_det =
        matToPerm (Matrix.diagonal D_ab) hDab_det * matToPerm (Matrix.diagonal D') hD'_det := by
      rw [← matToPerm_mul]; congr 1
    rw [hperm]
    exact lipStable_mul hp1 hp2

private lemma lipStable_matrix_pos_det {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (hM : 0 < M.det) :
    LipStable (matToPerm M hM.ne') := by
  let P : Matrix (Fin n) (Fin n) ℝ → Prop := fun A =>
    ∃ hA : 0 < A.det, LipStable (matToPerm A hA.ne')
  suffices h : P M from h.2
  apply Matrix.diagonal_transvection_induction P M
  · intro D hD
    have hDpos : 0 < (Matrix.diagonal D).det := by rw [hD]; exact hM
    refine ⟨hDpos, ?_⟩
    rw [Matrix.det_diagonal] at hDpos
    have hDne : ∀ i, D i ≠ 0 := fun i =>
      (Finset.prod_ne_zero_iff.mp hDpos.ne') i (Finset.mem_univ i)
    set S : Finset (Fin n) := Finset.univ.filter (fun i => D i < 0)
    have hDabs : ∀ i, 0 < |D i| := fun i => abs_pos.mpr (hDne i)
    let D_sign : Fin n → ℝ := fun i => if i ∈ S then -1 else 1
    let D_abs : Fin n → ℝ := fun i => |D i|
    have hfactor : Matrix.diagonal D = Matrix.diagonal D_sign * Matrix.diagonal D_abs := by
      rw [Matrix.diagonal_mul_diagonal]
      congr 1; ext i
      by_cases hi : D i < 0
      · simp [D_sign, D_abs, S, hi, abs_of_neg hi]
      · have hge : 0 ≤ D i := not_lt.mp hi
        simp [D_sign, D_abs, S, hi, abs_of_nonneg hge]
    have heven : Even S.card := by
      have hprod_eq : ∏ i : Fin n, D i = (-1 : ℝ) ^ S.card * ∏ i : Fin n, |D i| := by
        have h1 : ∏ i : Fin n, D i = ∏ i : Fin n, (D_sign i * D_abs i) := by
          refine Finset.prod_congr rfl fun i _ => ?_
          by_cases hi : D i < 0
          · simp [D_sign, D_abs, S, hi, abs_of_neg hi]
          · have hge : 0 ≤ D i := not_lt.mp hi
            simp [D_sign, D_abs, S, hi, abs_of_nonneg hge]
        rw [h1, Finset.prod_mul_distrib]
        congr 1
        simp only [D_sign]
        rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
        congr 1
        simp
      have hpos_abs : 0 < ∏ i : Fin n, |D i| := Finset.prod_pos fun i _ => hDabs i
      have hneg1_pos : 0 < (-1 : ℝ) ^ S.card := by nlinarith
      rcases Nat.even_or_odd S.card with he | ho
      · exact he
      · exfalso
        rw [ho.neg_one_pow] at hneg1_pos
        linarith
    have hs := lipStable_sign_diag_even S heven
    have ha := lipStable_pos_diag D_abs hDabs
    have hD_det : (Matrix.diagonal D).det ≠ 0 := by rw [hD]; exact hM.ne'
    have hDs_det : (Matrix.diagonal D_sign).det ≠ 0 := by
      rw [Matrix.det_diagonal]
      exact Finset.prod_ne_zero_iff.mpr fun i _ => by by_cases h : i ∈ S <;> simp [D_sign, h]
    have hDa_det : (Matrix.diagonal D_abs).det ≠ 0 := by
      rw [Matrix.det_diagonal]
      exact Finset.prod_ne_zero_iff.mpr fun i _ => (hDabs i).ne'
    have hperm : matToPerm (Matrix.diagonal D) hD_det =
        matToPerm (Matrix.diagonal D_sign) hDs_det * matToPerm (Matrix.diagonal D_abs) hDa_det := by
      rw [← matToPerm_mul]; congr 1
    rw [hperm]
    exact lipStable_mul hs ha
  · intro t
    exact ⟨by simp, lipStable_transvection t⟩
  · rintro A B ⟨hA, hPA⟩ ⟨hB, hPB⟩
    refine ⟨by rw [Matrix.det_mul]; exact mul_pos hA hB, ?_⟩
    have hm : matToPerm (A * B) _ = matToPerm A hA.ne' * matToPerm B hB.ne' :=
      matToPerm_mul A B hA.ne' hB.ne'
    rw [hm]
    exact lipStable_mul hPA hPB

private lemma lipStable_cle_pos_det {n : ℕ} (L : Euc n ≃L[ℝ] Euc n)
    (hdet : 0 < LinearMap.det L.toLinearMap) : LipStable L.toEquiv := by
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let M : Matrix (Fin n) (Fin n) ℝ := LinearMap.toMatrix b b L.toLinearMap
  have hMdet : M.det = LinearMap.det L.toLinearMap := LinearMap.det_toMatrix b L.toLinearMap
  have hMpos : 0 < M.det := by rw [hMdet]; exact hdet
  have hperm : L.toEquiv = matToPerm M hMpos.ne' := by
    ext x i
    rw [matToPerm_apply]
    have hx : x = ∑ j : Fin n, b.repr x j • b j := (b.sum_repr x).symm
    have hrepr : ∀ y : Euc n, ∀ j : Fin n, b.repr y j = y j := fun y j => by
      simp [b, EuclideanSpace.basisFun_repr]
    conv_lhs => rw [hx]
    change (L.toLinearMap (∑ j : Fin n, b.repr x j • b j)) i = _
    rw [map_sum]
    have hsum_apply : ∀ (f : Fin n → Euc n), (∑ j : Fin n, f j) i = ∑ j : Fin n, (f j) i := by
      intro f
      induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih => simp [Finset.sum_insert ha, ih]
    rw [hsum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, PiLp.smul_apply, smul_eq_mul, hrepr x j]
    have hMij : M i j = (L.toLinearMap (b j)) i := by
      change LinearMap.toMatrix b b L.toLinearMap i j = (L.toLinearMap (b j)) i
      rw [LinearMap.toMatrix_apply, hrepr]
    rw [hMij, mul_comm]
  rw [hperm]
  exact lipStable_matrix_pos_det M hMpos

/-! Section 6: Hypotheses H1, H2, H3 and Main Reduction Theorem -/

/-- Dimension 1: every orientation-preserving bi-Lipschitz homeomorphism of `S^1` is `LipStable`. -/
def H1 : Prop :=
  ∀ f : Equiv.Perm (Sph 1), IsBiLipschitz f → TopStable f → LipStable f

/-- Rademacher + orientation preservation: every globally bi-Lipschitz `TopStable` permutation of
`ℝ^n` (`n >= 2`) has a differentiability point with invertible derivative of positive determinant. -/
def H2 : Prop :=
  ∀ (n : ℕ), 2 ≤ n →
  ∀ F : Equiv.Perm (EuclideanSpace ℝ (Fin n)),
    IsBiLipschitz F → TopStable F →
    ∃ (p : EuclideanSpace ℝ (Fin n))
      (L : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)),
      HasFDerivAt F L.toContinuousLinearMap p ∧ 0 < LinearMap.det L.toLinearMap

/-- Sullivan-Tukia-Vaisala local stabilization: for each `n >= 2` and `K`, every globally
`K`-bi-Lipschitz permutation of `ℝ^n` sufficiently `C^0`-close to the identity on the unit ball
is `LipStable`. -/
def H3 : Prop :=
  ∀ (n : ℕ), 2 ≤ n →
  ∀ K : NNReal, ∃ ε : ℝ, 0 < ε ∧
  ∀ F : Equiv.Perm (EuclideanSpace ℝ (Fin n)),
    LipschitzWith K F → LipschitzWith K F.symm →
    (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1, dist (F x) x < ε) →
    LipStable F

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_462318.main := by
  intro h1 h2 h3 n f hlip htop
  match n with
  | 0 => exact case_zero f htop
  | 1 => exact h1 f hlip htop
  | n + 2 =>
    have hn2 : 2 ≤ n + 2 := by omega
    have hn1 : 1 ≤ n + 2 := by omega
    let p₀ : Sph (n + 2) := ⟨EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ), by simp⟩
    rcases sphere_transitivity hn1 (f p₀) p₀ with ⟨r, hr_lip, hr_fix, hr_map⟩
    set f₁ : Equiv.Perm (Sph (n + 2)) := r * f
    have hf1_p : f₁ p₀ = p₀ := hr_map
    have hf1_lip : IsBiLipschitz f₁ := isBiLipschitz_mul hr_lip hlip
    have hr_stab : LipStable r := lipStable_single hr_lip hr_fix
    have hf1_top : TopStable f₁ := topStable_mul (topStable_of_lipStable hr_stab) htop
    set F : Equiv.Perm (Euc (n + 2)) := sphToEuc p₀ f₁ hf1_p
    have hF_lip : IsBiLipschitz F := isBiLipschitz_sphToEuc p₀ f₁ hf1_p hf1_lip
    have hF_top : TopStable F := topStable_sphToEuc hn2 p₀ f₁ hf1_p hf1_top
    rcases h2 (n + 2) hn2 F hF_lip hF_top with ⟨p, L, hFderiv, hLdet⟩
    set Tp : Equiv.Perm (Euc (n + 2)) := Equiv.addRight p
    set TFp : Equiv.Perm (Euc (n + 2)) := Equiv.addRight (-F p)
    set Linv : Equiv.Perm (Euc (n + 2)) := L.symm.toEquiv
    set F₂ : Equiv.Perm (Euc (n + 2)) := Linv * TFp * F * Tp
    have hTp_lip : IsBiLipschitz Tp := ⟨1,
      by rw [lipschitzWith_iff_dist_le_mul]; intro x y; simp [Tp, dist_eq_norm],
      by rw [lipschitzWith_iff_dist_le_mul]; intro x y; simp [Tp, dist_eq_norm]⟩
    have hTFp_lip : IsBiLipschitz TFp := ⟨1,
      by rw [lipschitzWith_iff_dist_le_mul]; intro x y; simp [TFp, dist_eq_norm],
      by rw [lipschitzWith_iff_dist_le_mul]; intro x y; simp [TFp, dist_eq_norm]⟩
    have hLinv_lip : IsBiLipschitz Linv := isBiLipschitz_cle L.symm
    have hF2_lip : IsBiLipschitz F₂ :=
      isBiLipschitz_mul (isBiLipschitz_mul (isBiLipschitz_mul hLinv_lip hTFp_lip) hF_lip) hTp_lip
    have hF2_zero : F₂ 0 = 0 := by
      change L.symm (F (0 + p) + -F p) = 0
      simp
    have hF2_deriv : HasFDerivAt F₂ (ContinuousLinearMap.id ℝ (Euc (n + 2))) 0 := by
      have h1' : HasFDerivAt (fun x : Euc (n + 2) => x + p)
          (ContinuousLinearMap.id ℝ (Euc (n + 2))) 0 :=
        (hasFDerivAt_id 0).add_const p
      have hF0 : HasFDerivAt F L.toContinuousLinearMap (0 + p) := by simpa using hFderiv
      have h2' : HasFDerivAt (fun x : Euc (n + 2) => F (x + p)) L.toContinuousLinearMap 0 := by
        have hc := hF0.comp 0 h1'
        have hid1 : L.toContinuousLinearMap.comp (ContinuousLinearMap.id ℝ (Euc (n + 2))) =
            L.toContinuousLinearMap := by ext x; simp
        rw [hid1] at hc
        exact hc
      have h3' : HasFDerivAt (fun x : Euc (n + 2) => F (x + p) + -F p)
          L.toContinuousLinearMap 0 := h2'.add_const (-F p)
      have h4' : HasFDerivAt (fun x : Euc (n + 2) => L.symm (F (x + p) + -F p))
          (L.symm.toContinuousLinearMap.comp L.toContinuousLinearMap) 0 :=
        L.symm.toContinuousLinearMap.hasFDerivAt.comp 0 h3'
      have hid : L.symm.toContinuousLinearMap.comp L.toContinuousLinearMap =
          ContinuousLinearMap.id ℝ (Euc (n + 2)) := by
        ext x; simp
      rw [hid] at h4'
      have hfun : (F₂ : Euc (n + 2) → Euc (n + 2)) = fun x => L.symm (F (x + p) + -F p) := by
        ext x; rfl
      rw [hfun]
      exact h4'
    rcases hF2_lip with ⟨K, hK1, hK2⟩
    rcases h3 (n + 2) hn2 K with ⟨ε, hε, h3_app⟩
    have hlittleo := hF2_deriv.isLittleO
    rw [Asymptotics.isLittleO_iff] at hlittleo
    have hbound := hlittleo (show 0 < ε / 2 by linarith)
    rw [Metric.eventually_nhds_iff] at hbound
    rcases hbound with ⟨δ, hδ, hδ_bound⟩
    set sc : ℝ := δ / 2
    have hsc_pos : 0 < sc := half_pos hδ
    let S : Equiv.Perm (Euc (n + 2)) :=
      { toFun := fun x => sc • x
        invFun := fun x => sc⁻¹ • x
        left_inv := fun x => by simp [smul_smul, inv_mul_cancel₀ hsc_pos.ne']
        right_inv := fun x => by simp [smul_smul, mul_inv_cancel₀ hsc_pos.ne'] }
    have hS_lip : IsBiLipschitz S := by
      set Ks : NNReal := Real.toNNReal (max sc sc⁻¹)
      have hKs_coe : (Ks : ℝ) = max sc sc⁻¹ :=
        Real.coe_toNNReal _ (le_trans hsc_pos.le (le_max_left _ _))
      refine ⟨Ks, ?_, ?_⟩
      · rw [lipschitzWith_iff_dist_le_mul]
        intro x y
        rw [hKs_coe]
        simp only [S, Equiv.coe_fn_mk, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs,
          abs_of_pos hsc_pos]
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
      · rw [lipschitzWith_iff_dist_le_mul]
        intro x y
        rw [hKs_coe]
        simp only [S, Equiv.coe_fn_symm_mk, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hsc_pos)]
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
    set Fr : Equiv.Perm (Euc (n + 2)) := S⁻¹ * F₂ * S
    have hFr_lip1 : LipschitzWith K Fr := by
      rw [lipschitzWith_iff_dist_le_mul]
      intro x y
      change dist (sc⁻¹ • F₂ (sc • x)) (sc⁻¹ • F₂ (sc • y)) ≤ K * dist x y
      rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hsc_pos)]
      have h := hK1.dist_le_mul (sc • x) (sc • y)
      rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs,
        abs_of_pos hsc_pos] at h
      calc sc⁻¹ * ‖F₂ (sc • x) - F₂ (sc • y)‖
          ≤ sc⁻¹ * ((K : ℝ) * (sc * ‖x - y‖)) := mul_le_mul_of_nonneg_left h (inv_pos.mpr hsc_pos).le
        _ = (K : ℝ) * dist x y := by rw [dist_eq_norm]; field_simp
    have hFr_lip2 : LipschitzWith K Fr.symm := by
      rw [lipschitzWith_iff_dist_le_mul]
      intro x y
      change dist (sc⁻¹ • F₂.symm (sc • x)) (sc⁻¹ • F₂.symm (sc • y)) ≤ K * dist x y
      rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hsc_pos)]
      have h := hK2.dist_le_mul (sc • x) (sc • y)
      rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs,
        abs_of_pos hsc_pos] at h
      calc sc⁻¹ * ‖F₂.symm (sc • x) - F₂.symm (sc • y)‖
          ≤ sc⁻¹ * ((K : ℝ) * (sc * ‖x - y‖)) := mul_le_mul_of_nonneg_left h (inv_pos.mpr hsc_pos).le
        _ = (K : ℝ) * dist x y := by rw [dist_eq_norm]; field_simp
    have hFr_close : ∀ x ∈ Metric.ball (0 : Euc (n + 2)) 1, dist (Fr x) x < ε := by
      intro x hx
      rw [Metric.mem_ball, dist_zero_right] at hx
      have hscx : dist (sc • x) 0 < δ := by
        rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hsc_pos]
        have hsc_lt : sc < δ := by dsimp only [sc]; linarith
        nlinarith [norm_nonneg x]
      have hb := hδ_bound hscx
      simp only [hF2_zero, sub_zero, ContinuousLinearMap.id_apply] at hb
      change dist (sc⁻¹ • F₂ (sc • x)) x < ε
      rw [dist_eq_norm]
      have heq : sc⁻¹ • F₂ (sc • x) - x = sc⁻¹ • (F₂ (sc • x) - sc • x) := by
        rw [smul_sub, smul_smul, inv_mul_cancel₀ hsc_pos.ne', one_smul]
      rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hsc_pos)]
      have hbn : ‖F₂ (sc • x) - sc • x‖ ≤ ε / 2 * (sc * ‖x‖) := by
        simpa [norm_smul, Real.norm_eq_abs, abs_of_pos hsc_pos] using hb
      calc sc⁻¹ * ‖F₂ (sc • x) - sc • x‖
          ≤ sc⁻¹ * (ε / 2 * (sc * ‖x‖)) := mul_le_mul_of_nonneg_left hbn (inv_pos.mpr hsc_pos).le
        _ = ε / 2 * ‖x‖ := by field_simp
        _ < ε := by nlinarith
    have hFr_stab : LipStable Fr := h3_app Fr hFr_lip1 hFr_lip2 hFr_close
    have hF2_stab : LipStable F₂ := by
      have heq : F₂ = S * Fr * S⁻¹ := by simp [Fr]; group
      rw [heq]
      exact lipStable_conj hS_lip hFr_stab
    have hF_stab : LipStable F := by
      have heq : F = TFp⁻¹ * (L.toEquiv * F₂) * Tp⁻¹ := by
        have hL : L.toEquiv * Linv = 1 := by
          ext1 y; exact L.apply_symm_apply y
        symm
        calc TFp⁻¹ * (L.toEquiv * F₂) * Tp⁻¹
            = TFp⁻¹ * ((L.toEquiv * Linv) * TFp * F * Tp) * Tp⁻¹ := by simp only [F₂]; group
          _ = TFp⁻¹ * (1 * TFp * F * Tp) * Tp⁻¹ := by rw [hL]
          _ = F := by group
      rw [heq]
      have hL_stab : LipStable L.toEquiv := lipStable_cle_pos_det L hLdet
      have hTp_stab : LipStable Tp := lipStable_translation p
      have hTFp_stab : LipStable TFp := lipStable_translation (-F p)
      exact lipStable_mul (lipStable_mul (lipStable_inv hTFp_stab) (lipStable_mul hL_stab hF2_stab))
        (lipStable_inv hTp_stab)
    have hf1_stab : LipStable f₁ := by
      rw [← eucToSph_sphToEuc p₀ f₁ hf1_p]
      exact lipStable_eucToSph p₀ F hF_stab
    have hf_eq : f = r⁻¹ * f₁ := by simp [f₁]
    rw [hf_eq]
    exact lipStable_mul (lipStable_inv hr_stab) hf1_stab

end OMA.R_mo_462318_R1

-- Credit: @longvvy


/-!
# Proof of `mo-462318.R1.H1` (1D Bi-Lipschitz Stable Homeomorphism Theorem on `S¹`)

Every orientation-preserving (`TopStable`) bi-Lipschitz permutation `f` of the unit circle `Sph 1`
is `LipStable` (a finite product of bi-Lipschitz permutations each fixing a nonempty open arc).

Proof outline:
1. Establish exact chordal-vs-circular distance equivalence `(2/π) d_circ ≤ d ≤ d_circ` via
   `γ(θ) = (cos θ, sin θ)` and Jordan's inequality.
2. Show every rotation `rot θ` is `LipStable` by factoring small rotations into two piecewise-linear
   bi-Lipschitz arc-fixing maps.
3. Prove every `TopStable` permutation preserves the counterclockwise triple determinant `ccw > 0`.
4. Compose `f` with a rotation so `h = rot θ * f` fixes `γ 0`; by (3), `h` induces a strictly
   increasing bi-Lipschitz bijection `φ : [0, 2π] → [0, 2π]` fixing `0` and `2π`.
5. Factor `φ = ψ ∘ (ψ⁻¹ ∘ φ)` where `ψ` matches `φ` on `[0, δ]`, interpolates linearly on `[δ, π]`,
   and is the identity on `[π, 2π]`; both factors are bi-Lipschitz and fix nonempty open arcs.
-/

namespace MO462318H1

open OMA.S_mo_462318

/-! ### Part 1: Basic Closure Properties of `IsBiLipschitz`, `FixesOpen`, `TopStable`, `LipStable` -/

private lemma isBiLipschitz_one {X : Type} [PseudoMetricSpace X] :
    IsBiLipschitz (1 : Equiv.Perm X) :=
  ⟨1, LipschitzWith.id, LipschitzWith.id⟩

private lemma isBiLipschitz_inv {X : Type} [PseudoMetricSpace X] {g : Equiv.Perm X}
    (hg : IsBiLipschitz g) : IsBiLipschitz g⁻¹ := by
  rcases hg with ⟨K, h1, h2⟩
  exact ⟨K, h2, h1⟩

private lemma isBiLipschitz_mul {X : Type} [PseudoMetricSpace X] {f g : Equiv.Perm X}
    (hf : IsBiLipschitz f) (hg : IsBiLipschitz g) : IsBiLipschitz (f * g) := by
  rcases hf with ⟨Kf, hf1, hf2⟩
  rcases hg with ⟨Kg, hg1, hg2⟩
  refine ⟨Kf * Kg, hf1.comp hg1, ?_⟩
  rw [mul_comm]; exact hg2.comp hf2

private lemma isHomeo_of_isBiLipschitz {X : Type} [PseudoMetricSpace X] {g : Equiv.Perm X}
    (hg : IsBiLipschitz g) : IsHomeo g := by
  rcases hg with ⟨_, h1, h2⟩
  exact ⟨h1.continuous, h2.continuous⟩

private lemma fixesOpen_inv {X : Type} [TopologicalSpace X] {g : Equiv.Perm X}
    (hg : FixesOpen g) : FixesOpen g⁻¹ := by
  rcases hg with ⟨U, hU, hne, hfix⟩
  refine ⟨U, hU, hne, fun x hx => ?_⟩
  change g.symm x = x
  rw [Equiv.symm_apply_eq]
  exact (hfix x hx).symm

private lemma lipStable_one {X : Type} [PseudoMetricSpace X] :
    LipStable (1 : Equiv.Perm X) :=
  ⟨[], by simp, rfl⟩

private lemma lipStable_single {X : Type} [PseudoMetricSpace X] {g : Equiv.Perm X}
    (h1 : IsBiLipschitz g) (h2 : FixesOpen g) : LipStable g :=
  ⟨[g], by simpa using And.intro h1 h2, by simp⟩

private lemma lipStable_mul {X : Type} [PseudoMetricSpace X] {f g : Equiv.Perm X}
    (hf : LipStable f) (hg : LipStable g) : LipStable (f * g) := by
  rcases hf with ⟨lf, hlf, rfl⟩
  rcases hg with ⟨lg, hlg, rfl⟩
  refine ⟨lf ++ lg, ?_, List.prod_append⟩
  intro x hx
  rcases List.mem_append.mp hx with h | h
  · exact hlf x h
  · exact hlg x h

private lemma lipStable_inv {X : Type} [PseudoMetricSpace X] {f : Equiv.Perm X}
    (hf : LipStable f) : LipStable f⁻¹ := by
  rcases hf with ⟨l, hl, rfl⟩
  refine ⟨l.reverse.map (·⁻¹), ?_, ?_⟩
  · intro g hg
    rcases List.mem_map.mp hg with ⟨x, hx, rfl⟩
    have hx' := hl x (List.mem_reverse.mp hx)
    exact ⟨isBiLipschitz_inv hx'.1, fixesOpen_inv hx'.2⟩
  · clear hl
    induction l with
    | nil => simp
    | cons a t ih =>
      simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
        List.prod_append, List.prod_cons, List.prod_nil, mul_one, mul_inv_rev, ih]

private lemma lipStable_pow {X : Type} [PseudoMetricSpace X] {f : Equiv.Perm X}
    (hf : LipStable f) : ∀ n : ℕ, LipStable (f ^ n)
  | 0 => by simp [lipStable_one]
  | n + 1 => by rw [pow_succ]; exact lipStable_mul (lipStable_pow hf n) hf

private lemma topStable_of_lipStable {X : Type} [PseudoMetricSpace X] {f : Equiv.Perm X}
    (hf : LipStable f) : TopStable f := by
  rcases hf with ⟨l, hl, rfl⟩
  exact ⟨l, fun g hg => ⟨isHomeo_of_isBiLipschitz (hl g hg).1, (hl g hg).2⟩, rfl⟩

private lemma topStable_mul {X : Type} [TopologicalSpace X] {f g : Equiv.Perm X}
    (hf : TopStable f) (hg : TopStable g) : TopStable (f * g) := by
  rcases hf with ⟨lf, hlf, rfl⟩
  rcases hg with ⟨lg, hlg, rfl⟩
  refine ⟨lf ++ lg, ?_, List.prod_append⟩
  intro x hx
  rcases List.mem_append.mp hx with h | h
  · exact hlf x h
  · exact hlg x h

/-! ### Part 2: Geometry of `Sph 1`, Angle Coordinates, and Chordal-vs-Circular Distance -/

private noncomputable def mkSph (x y : ℝ) (h : x ^ 2 + y ^ 2 = 1) : Sph 1 :=
  ⟨WithLp.toLp 2 ![x, y], by
    rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_two, h]⟩

private lemma mkSph_coord0 (x y : ℝ) (h : x ^ 2 + y ^ 2 = 1) : (mkSph x y h).1 0 = x := rfl
private lemma mkSph_coord1 (x y : ℝ) (h : x ^ 2 + y ^ 2 = 1) : (mkSph x y h).1 1 = y := rfl

private lemma sph_sq_sum (p : Sph 1) : (p.1 0) ^ 2 + (p.1 1) ^ 2 = 1 := by
  have hnorm : ‖p.1‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
  have hsq : ‖p.1‖ ^ 2 = 1 := by rw [hnorm]; norm_num
  rw [EuclideanSpace.norm_eq] at hsq
  have hnn : 0 ≤ (p.1 0) ^ 2 + (p.1 1) ^ 2 := by positivity
  have h2 : ∑ i : Fin 2, ‖p.1 i‖ ^ 2 = (p.1 0) ^ 2 + (p.1 1) ^ 2 := by
    simp [Fin.sum_univ_two]
  rw [h2, Real.sq_sqrt hnn] at hsq
  exact hsq

private lemma sph_ext {p q : Sph 1} (h0 : p.1 0 = q.1 0) (h1 : p.1 1 = q.1 1) : p = q := by
  apply Subtype.ext
  apply PiLp.ext
  intro i
  fin_cases i
  · exact h0
  · exact h1

private lemma sph_dist_eq (p q : Sph 1) :
    dist p q = Real.sqrt ((p.1 0 - q.1 0) ^ 2 + (p.1 1 - q.1 1) ^ 2) := by
  change dist p.1 q.1 = _
  rw [dist_eq_norm, EuclideanSpace.norm_eq]
  congr 1
  simp [Fin.sum_univ_two]

private noncomputable def γ (θ : ℝ) : Sph 1 :=
  mkSph (Real.cos θ) (Real.sin θ) (Real.cos_sq_add_sin_sq θ)

private lemma γ_coord0 (θ : ℝ) : (γ θ).1 0 = Real.cos θ := rfl
private lemma γ_coord1 (θ : ℝ) : (γ θ).1 1 = Real.sin θ := rfl

private lemma γ_add_two_pi (θ : ℝ) : γ (θ + 2 * Real.pi) = γ θ :=
  sph_ext (Real.cos_add_two_pi θ) (Real.sin_add_two_pi θ)

private lemma γ_dist_eq (a b : ℝ) :
    dist (γ a) (γ b) = 2 * |Real.sin ((a - b) / 2)| := by
  rw [sph_dist_eq, γ_coord0, γ_coord0, γ_coord1, γ_coord1]
  have htrig : (Real.cos a - Real.cos b) ^ 2 + (Real.sin a - Real.sin b) ^ 2 =
      (2 * |Real.sin ((a - b) / 2)|) ^ 2 := by
    have hc1 := Real.cos_sq_add_sin_sq a
    have hc2 := Real.cos_sq_add_sin_sq b
    have hsub := Real.cos_sub a b
    have hhalf : Real.cos (a - b) = 1 - 2 * Real.sin ((a - b) / 2) ^ 2 := by
      have := Real.cos_two_mul ((a - b) / 2)
      have hsq := Real.cos_sq_add_sin_sq ((a - b) / 2)
      have hmul : 2 * ((a - b) / 2) = a - b := by ring
      rw [hmul] at this
      linarith
    rw [mul_pow, sq_abs]
    nlinarith
  rw [htrig, Real.sqrt_sq (by positivity)]

private noncomputable def dCirc (a b : ℝ) : ℝ :=
  min |a - b| (2 * Real.pi - |a - b|)

private lemma dCirc_nonneg {a b : ℝ} (ha : a ∈ Set.Icc 0 (2 * Real.pi))
    (hb : b ∈ Set.Icc 0 (2 * Real.pi)) : 0 ≤ dCirc a b := by
  have hab : |a - b| ≤ 2 * Real.pi := by
    rw [abs_le]; constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]
  exact le_min (abs_nonneg _) (by linarith)

private lemma dCirc_le_pi {a b : ℝ} : dCirc a b ≤ Real.pi := by
  unfold dCirc
  rcases le_total |a - b| Real.pi with h | h
  · exact (min_le_left _ _).trans h
  · exact (min_le_right _ _).trans (by linarith)

private lemma dist_γ_le_dCirc {a b : ℝ} (ha : a ∈ Set.Icc 0 (2 * Real.pi))
    (hb : b ∈ Set.Icc 0 (2 * Real.pi)) :
    dist (γ a) (γ b) ≤ dCirc a b := by
  rw [γ_dist_eq]
  have hab : |a - b| ≤ 2 * Real.pi := by
    rw [abs_le]; constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]
  have h1 : 2 * |Real.sin ((a - b) / 2)| ≤ |a - b| := by
    have h : |Real.sin ((a - b) / 2)| ≤ |(a - b) / 2| := Real.abs_sin_le_abs
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h
    linarith
  have h2 : 2 * |Real.sin ((a - b) / 2)| ≤ 2 * Real.pi - |a - b| := by
    have hsin : |Real.sin ((a - b) / 2)| = Real.sin ((2 * Real.pi - |a - b|) / 2) := by
      have harg : (2 * Real.pi - |a - b|) / 2 = Real.pi - |a - b| / 2 := by ring
      rw [harg, Real.sin_pi_sub]
      have hnn : 0 ≤ Real.sin (|a - b| / 2) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith)
      rcases le_total 0 (a - b) with hpos | hneg
      · rw [abs_of_nonneg hpos, abs_of_nonneg (by rwa [abs_of_nonneg hpos] at hnn)]
      · rw [abs_of_nonpos hneg]
        have heq : (a - b) / 2 = -(-(a - b) / 2) := by ring
        rw [heq, Real.sin_neg, abs_neg, abs_of_nonneg (by rwa [abs_of_nonpos hneg] at hnn)]
    rw [hsin]
    have h := Real.sin_le (by linarith : 0 ≤ (2 * Real.pi - |a - b|) / 2)
    linarith
  exact le_min h1 h2

private lemma dCirc_le_pi_div_two_mul_dist_γ {a b : ℝ} (ha : a ∈ Set.Icc 0 (2 * Real.pi))
    (hb : b ∈ Set.Icc 0 (2 * Real.pi)) :
    (2 / Real.pi) * dCirc a b ≤ dist (γ a) (γ b) := by
  rw [γ_dist_eq]
  have hab : |a - b| ≤ 2 * Real.pi := by
    rw [abs_le]; constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]
  have hsin_eq : |Real.sin ((a - b) / 2)| = Real.sin (dCirc a b / 2) := by
    unfold dCirc
    rcases le_total |a - b| Real.pi with hle | hge
    · rw [min_eq_left (by linarith)]
      have hnn : 0 ≤ Real.sin (|a - b| / 2) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith)
      rcases le_total 0 (a - b) with hpos | hneg
      · rw [abs_of_nonneg hpos, abs_of_nonneg (by rwa [abs_of_nonneg hpos] at hnn)]
      · rw [abs_of_nonpos hneg]
        have heq : (a - b) / 2 = -(-(a - b) / 2) := by ring
        rw [heq, Real.sin_neg, abs_neg, abs_of_nonneg (by rwa [abs_of_nonpos hneg] at hnn)]
    · rw [min_eq_right (by linarith)]
      have harg : (2 * Real.pi - |a - b|) / 2 = Real.pi - |a - b| / 2 := by ring
      rw [harg, Real.sin_pi_sub]
      have hnn : 0 ≤ Real.sin (|a - b| / 2) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith)
      rcases le_total 0 (a - b) with hpos | hneg
      · rw [abs_of_nonneg hpos, abs_of_nonneg (by rwa [abs_of_nonneg hpos] at hnn)]
      · rw [abs_of_nonpos hneg]
        have heq : (a - b) / 2 = -(-(a - b) / 2) := by ring
        rw [heq, Real.sin_neg, abs_neg, abs_of_nonneg (by rwa [abs_of_nonpos hneg] at hnn)]
  rw [hsin_eq]
  have h0 : 0 ≤ dCirc a b / 2 := by linarith [dCirc_nonneg ha hb]
  have hpi : dCirc a b / 2 ≤ Real.pi / 2 := by linarith [dCirc_le_pi (a := a) (b := b)]
  have hjordan := Real.mul_le_sin h0 hpi
  linarith

private lemma γ_injOn_Ico : Set.InjOn γ (Set.Ico 0 (2 * Real.pi)) := by
  intro a ha b hb heq
  have hdist : dist (γ a) (γ b) = 0 := by rw [heq, dist_self]
  have hd0 : dCirc a b ≤ 0 := by
    have h := dCirc_le_pi_div_two_mul_dist_γ ⟨ha.1, le_of_lt ha.2⟩ ⟨hb.1, le_of_lt hb.2⟩
    rw [hdist] at h
    have hpos : 0 < 2 / Real.pi := div_pos two_pos Real.pi_pos
    nlinarith
  have hd : dCirc a b = 0 := le_antisymm hd0 (dCirc_nonneg ⟨ha.1, le_of_lt ha.2⟩ ⟨hb.1, le_of_lt hb.2⟩)
  unfold dCirc at hd
  rcases min_cases |a - b| (2 * Real.pi - |a - b|) with ⟨h, _⟩ | ⟨h, _⟩
  · rw [h] at hd; exact sub_eq_zero.mp (abs_eq_zero.mp hd)
  · rw [h] at hd
    have : |a - b| = 2 * Real.pi := by linarith
    rcases le_total a b with hle | hge
    · rw [abs_of_nonpos (sub_nonpos.mpr hle)] at this; linarith [ha.1, hb.2]
    · rw [abs_of_nonneg (sub_nonneg.mpr hge)] at this; linarith [hb.1, ha.2]

private noncomputable def arg (p : Sph 1) : ℝ :=
  let a := Complex.arg ⟨p.1 0, p.1 1⟩
  if 0 ≤ a then a else a + 2 * Real.pi

private lemma arg_mem_Ico (p : Sph 1) : arg p ∈ Set.Ico 0 (2 * Real.pi) := by
  dsimp only [arg]
  have hlo := Complex.neg_pi_lt_arg ⟨p.1 0, p.1 1⟩
  have hhi := Complex.arg_le_pi ⟨p.1 0, p.1 1⟩
  split_ifs with h
  · exact ⟨h, by linarith [Real.pi_pos]⟩
  · exact ⟨by linarith, by linarith⟩

private lemma γ_arg (p : Sph 1) : γ (arg p) = p := by
  let z : ℂ := ⟨p.1 0, p.1 1⟩
  have hznorm : ‖z‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_apply]
    change Real.sqrt (p.1 0 * p.1 0 + p.1 1 * p.1 1) = 1
    rw [← sq, ← sq, sph_sq_sum p, Real.sqrt_one]
  have hcos : Real.cos (Complex.arg z) = p.1 0 := by
    have := Complex.cos_arg (show z ≠ 0 by intro h; rw [h, norm_zero] at hznorm; norm_num at hznorm)
    rw [hznorm, div_one] at this
    exact this
  have hsin : Real.sin (Complex.arg z) = p.1 1 := by
    have := Complex.sin_arg z
    rw [hznorm, div_one] at this
    exact this
  dsimp only [arg]
  split_ifs
  · exact sph_ext hcos hsin
  · rw [γ_add_two_pi]; exact sph_ext hcos hsin

private lemma arg_γ {θ : ℝ} (hθ : θ ∈ Set.Ico 0 (2 * Real.pi)) : arg (γ θ) = θ :=
  γ_injOn_Ico (arg_mem_Ico (γ θ)) hθ (γ_arg (γ θ))

private lemma γ_continuous : Continuous γ := by
  apply Continuous.subtype_mk
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact Real.continuous_cos
  · exact Real.continuous_sin

private lemma isOpen_γ_Ioo {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 2 * Real.pi) :
    IsOpen (γ '' Set.Ioo a b) := by
  rw [Metric.isOpen_iff]
  rintro _ ⟨t, ht, rfl⟩
  let r : ℝ := min (t - a) (b - t)
  have hr : 0 < r := lt_min (by linarith [ht.1]) (by linarith [ht.2])
  refine ⟨(2 / Real.pi) * r, mul_pos (div_pos two_pos Real.pi_pos) hr, fun p hp => ?_⟩
  rw [Metric.mem_ball] at hp
  have hp_mem := arg_mem_Ico p
  have ht_mem : t ∈ Set.Icc 0 (2 * Real.pi) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hcirc : dCirc (arg p) t < r := by
    have h1 := dCirc_le_pi_div_two_mul_dist_γ ⟨hp_mem.1, le_of_lt hp_mem.2⟩ ht_mem
    rw [γ_arg p] at h1
    have hpos : 0 < 2 / Real.pi := div_pos two_pos Real.pi_pos
    nlinarith
  have habs : |arg p - t| < r := by
    unfold dCirc at hcirc
    rcases min_cases |arg p - t| (2 * Real.pi - |arg p - t|) with ⟨hm, _⟩ | ⟨hm, _⟩
    · rwa [hm] at hcirc
    · rw [hm] at hcirc
      have hr1 : r ≤ t := by linarith [min_le_left (t - a) (b - t)]
      have hr2 : r ≤ 2 * Real.pi - t := by linarith [min_le_right (t - a) (b - t)]
      rcases le_total (arg p) t with hle | hge
      · rw [abs_of_nonpos (sub_nonpos.mpr hle)] at hcirc; linarith [hp_mem.1]
      · rw [abs_of_nonneg (sub_nonneg.mpr hge)] at hcirc; linarith [hp_mem.2]
  have habs' := abs_lt.mp habs
  have hmem : arg p ∈ Set.Ioo a b :=
    ⟨by linarith [min_le_left (t - a) (b - t)], by linarith [min_le_right (t - a) (b - t)]⟩
  exact ⟨arg p, hmem, γ_arg p⟩

private lemma continuousOn_arg : ContinuousOn arg {p : Sph 1 | p ≠ γ 0} := by
  intro p hp
  have harg_ne : arg p ≠ 0 := by
    intro h0; exact hp (by rw [← γ_arg p, h0])
  have hp_mem := arg_mem_Ico p
  have hpos : 0 < arg p := lt_of_le_of_ne hp_mem.1 (Ne.symm harg_ne)
  have hlt : arg p < 2 * Real.pi := hp_mem.2
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  let r : ℝ := min ε (min (arg p) (2 * Real.pi - arg p))
  have hr : 0 < r := lt_min hε (lt_min hpos (by linarith))
  refine ⟨(2 / Real.pi) * r, mul_pos (div_pos two_pos Real.pi_pos) hr, fun q _ hq => ?_⟩
  have hq_mem := arg_mem_Ico q
  have hcirc : dCirc (arg q) (arg p) < r := by
    have h1 := dCirc_le_pi_div_two_mul_dist_γ ⟨hq_mem.1, le_of_lt hq_mem.2⟩ ⟨hp_mem.1, le_of_lt hp_mem.2⟩
    rw [γ_arg q, γ_arg p] at h1
    have h2pi : 0 < 2 / Real.pi := div_pos two_pos Real.pi_pos
    nlinarith
  have habs : |arg q - arg p| < r := by
    unfold dCirc at hcirc
    rcases min_cases |arg q - arg p| (2 * Real.pi - |arg q - arg p|) with ⟨hm, _⟩ | ⟨hm, _⟩
    · rwa [hm] at hcirc
    · rw [hm] at hcirc
      have hr1 : r ≤ arg p := (min_le_right _ _).trans (min_le_left _ _)
      have hr2 : r ≤ 2 * Real.pi - arg p := (min_le_right _ _).trans (min_le_right _ _)
      rcases le_total (arg q) (arg p) with hle | hge
      · rw [abs_of_nonpos (sub_nonpos.mpr hle)] at hcirc; linarith [hq_mem.1]
      · rw [abs_of_nonneg (sub_nonneg.mpr hge)] at hcirc; linarith [hq_mem.2]
  rw [Real.dist_eq]
  exact lt_of_lt_of_le habs (min_le_left _ _)

/-! ### Part 3: Building Bi-Lipschitz Circle Maps from `[0, 2π]` Bijections -/

private noncomputable def permOfInterval (φ ψ : ℝ → ℝ)
    (hφ_mem : ∀ t ∈ Set.Ico 0 (2 * Real.pi), φ t ∈ Set.Ico 0 (2 * Real.pi))
    (hψ_mem : ∀ t ∈ Set.Ico 0 (2 * Real.pi), ψ t ∈ Set.Ico 0 (2 * Real.pi))
    (hleft : ∀ t ∈ Set.Ico 0 (2 * Real.pi), ψ (φ t) = t)
    (hright : ∀ t ∈ Set.Ico 0 (2 * Real.pi), φ (ψ t) = t) : Equiv.Perm (Sph 1) where
  toFun p := γ (φ (arg p))
  invFun p := γ (ψ (arg p))
  left_inv p := by dsimp only; rw [arg_γ (hφ_mem _ (arg_mem_Ico p)), hleft _ (arg_mem_Ico p), γ_arg p]
  right_inv p := by dsimp only; rw [arg_γ (hψ_mem _ (arg_mem_Ico p)), hright _ (arg_mem_Ico p), γ_arg p]

private noncomputable def piDiv2 : NNReal := ⟨Real.pi / 2, by positivity⟩

private lemma lipschitz_of_interval {φ : ℝ → ℝ} {L : NNReal}
    (hmono : MonotoneOn φ (Set.Icc 0 (2 * Real.pi)))
    (h0 : φ 0 = 0) (h2pi : φ (2 * Real.pi) = 2 * Real.pi)
    (hlip : ∀ x ∈ Set.Icc 0 (2 * Real.pi), ∀ y ∈ Set.Icc 0 (2 * Real.pi),
      |φ x - φ y| ≤ (L : ℝ) * |x - y|) :
    LipschitzWith (piDiv2 * L) (fun p : Sph 1 => γ (φ (arg p))) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro p q
  have hp := arg_mem_Ico p
  have hq := arg_mem_Ico q
  have hp' : arg p ∈ Set.Icc 0 (2 * Real.pi) := ⟨hp.1, le_of_lt hp.2⟩
  have hq' : arg q ∈ Set.Icc 0 (2 * Real.pi) := ⟨hq.1, le_of_lt hq.2⟩
  have hφp : φ (arg p) ∈ Set.Icc 0 (2 * Real.pi) :=
    ⟨h0 ▸ hmono ⟨le_rfl, by positivity⟩ hp' hp.1, h2pi ▸ hmono hp' ⟨by positivity, le_rfl⟩ hp'.2⟩
  have hφq : φ (arg q) ∈ Set.Icc 0 (2 * Real.pi) :=
    ⟨h0 ▸ hmono ⟨le_rfl, by positivity⟩ hq' hq.1, h2pi ▸ hmono hq' ⟨by positivity, le_rfl⟩ hq'.2⟩
  have hdcirc : dCirc (φ (arg p)) (φ (arg q)) ≤ (L : ℝ) * dCirc (arg p) (arg q) := by
    have h1 : |φ (arg p) - φ (arg q)| ≤ (L : ℝ) * |arg p - arg q| := hlip _ hp' _ hq'
    have h2 : 2 * Real.pi - |φ (arg p) - φ (arg q)| ≤ (L : ℝ) * (2 * Real.pi - |arg p - arg q|) := by
      rcases le_total (arg p) (arg q) with hle | hge
      · have hφle : φ (arg p) ≤ φ (arg q) := hmono hp' hq' hle
        rw [abs_of_nonpos (sub_nonpos.mpr hle), abs_of_nonpos (sub_nonpos.mpr hφle)]
        have ha := hlip _ hp' 0 ⟨le_rfl, by positivity⟩
        have hb := hlip (2 * Real.pi) ⟨by positivity, le_rfl⟩ _ hq'
        rw [h0, sub_zero, sub_zero, abs_of_nonneg hφp.1, abs_of_nonneg hp.1] at ha
        rw [h2pi, abs_of_nonneg (by linarith [hφq.2]), abs_of_nonneg (by linarith [hq'.2])] at hb
        linarith
      · have hφge : φ (arg q) ≤ φ (arg p) := hmono hq' hp' hge
        rw [abs_of_nonneg (sub_nonneg.mpr hge), abs_of_nonneg (sub_nonneg.mpr hφge)]
        have ha := hlip _ hq' 0 ⟨le_rfl, by positivity⟩
        have hb := hlip (2 * Real.pi) ⟨by positivity, le_rfl⟩ _ hp'
        rw [h0, sub_zero, sub_zero, abs_of_nonneg hφq.1, abs_of_nonneg hq.1] at ha
        rw [h2pi, abs_of_nonneg (by linarith [hφp.2]), abs_of_nonneg (by linarith [hp'.2])] at hb
        linarith
    unfold dCirc
    rcases le_total |arg p - arg q| (2 * Real.pi - |arg p - arg q|) with h | h
    · rw [min_eq_left h]; exact (min_le_left _ _).trans h1
    · rw [min_eq_right h]; exact (min_le_right _ _).trans h2
  have hstep1 := dist_γ_le_dCirc hφp hφq
  have hstep2 := dCirc_le_pi_div_two_mul_dist_γ hp' hq'
  rw [γ_arg p, γ_arg q] at hstep2
  have hpi : 0 < Real.pi := Real.pi_pos
  have hL : (0 : ℝ) ≤ (L : ℝ) := L.2
  have hstep2' : dCirc (arg p) (arg q) ≤ (Real.pi / 2) * dist p q := by
    have : (Real.pi / 2) * ((2 / Real.pi) * dCirc (arg p) (arg q)) ≤ (Real.pi / 2) * dist p q :=
      mul_le_mul_of_nonneg_left hstep2 (by positivity)
    have hcancel : (Real.pi / 2) * ((2 / Real.pi) * dCirc (arg p) (arg q)) = dCirc (arg p) (arg q) := by
      field_simp [hpi.ne']
    rwa [hcancel] at this
  calc dist (γ (φ (arg p))) (γ (φ (arg q)))
      ≤ dCirc (φ (arg p)) (φ (arg q)) := hstep1
    _ ≤ (L : ℝ) * dCirc (arg p) (arg q) := hdcirc
    _ ≤ (L : ℝ) * ((Real.pi / 2) * dist p q) := mul_le_mul_of_nonneg_left hstep2' hL
    _ = ↑(piDiv2 * L) * dist p q := by
        rw [NNReal.coe_mul]; change _ = (Real.pi / 2 * (L : ℝ)) * dist p q; ring

/-! ### Part 4: Rotations Are `LipStable` -/

private noncomputable def rot (θ : ℝ) : Equiv.Perm (Sph 1) where
  toFun p := mkSph (p.1 0 * Real.cos θ - p.1 1 * Real.sin θ)
                   (p.1 0 * Real.sin θ + p.1 1 * Real.cos θ) (by
    have h1 := sph_sq_sum p
    have h2 := Real.cos_sq_add_sin_sq θ
    nlinarith)
  invFun p := mkSph (p.1 0 * Real.cos θ + p.1 1 * Real.sin θ)
                    (-p.1 0 * Real.sin θ + p.1 1 * Real.cos θ) (by
    have h1 := sph_sq_sum p
    have h2 := Real.cos_sq_add_sin_sq θ
    nlinarith)
  left_inv p := sph_ext (by
    change (p.1 0 * Real.cos θ - p.1 1 * Real.sin θ) * Real.cos θ +
      (p.1 0 * Real.sin θ + p.1 1 * Real.cos θ) * Real.sin θ = p.1 0
    linear_combination p.1 0 * Real.cos_sq_add_sin_sq θ) (by
    change -(p.1 0 * Real.cos θ - p.1 1 * Real.sin θ) * Real.sin θ +
      (p.1 0 * Real.sin θ + p.1 1 * Real.cos θ) * Real.cos θ = p.1 1
    linear_combination p.1 1 * Real.cos_sq_add_sin_sq θ)
  right_inv p := sph_ext (by
    change (p.1 0 * Real.cos θ + p.1 1 * Real.sin θ) * Real.cos θ -
      (-p.1 0 * Real.sin θ + p.1 1 * Real.cos θ) * Real.sin θ = p.1 0
    linear_combination p.1 0 * Real.cos_sq_add_sin_sq θ) (by
    change (p.1 0 * Real.cos θ + p.1 1 * Real.sin θ) * Real.sin θ +
      (-p.1 0 * Real.sin θ + p.1 1 * Real.cos θ) * Real.cos θ = p.1 1
    linear_combination p.1 1 * Real.cos_sq_add_sin_sq θ)

private lemma rot_γ (θ t : ℝ) : rot θ (γ t) = γ (t + θ) :=
  sph_ext (by
    change Real.cos t * Real.cos θ - Real.sin t * Real.sin θ = Real.cos (t + θ)
    rw [Real.cos_add]) (by
    change Real.cos t * Real.sin θ + Real.sin t * Real.cos θ = Real.sin (t + θ)
    rw [Real.sin_add]; ring)

private lemma rot_isBiLipschitz (θ : ℝ) : IsBiLipschitz (rot θ) := by
  refine ⟨1, ?_, ?_⟩
  · rw [lipschitzWith_iff_dist_le_mul]
    intro p q
    simp only [NNReal.coe_one, one_mul]
    rw [sph_dist_eq, sph_dist_eq]
    apply le_of_eq; congr 1
    have h := Real.cos_sq_add_sin_sq θ
    change ((p.1 0 * Real.cos θ - p.1 1 * Real.sin θ) - (q.1 0 * Real.cos θ - q.1 1 * Real.sin θ)) ^ 2 +
      ((p.1 0 * Real.sin θ + p.1 1 * Real.cos θ) - (q.1 0 * Real.sin θ + q.1 1 * Real.cos θ)) ^ 2 =
      (p.1 0 - q.1 0) ^ 2 + (p.1 1 - q.1 1) ^ 2
    nlinarith
  · rw [lipschitzWith_iff_dist_le_mul]
    intro p q
    simp only [NNReal.coe_one, one_mul]
    rw [sph_dist_eq, sph_dist_eq]
    apply le_of_eq; congr 1
    have h := Real.cos_sq_add_sin_sq θ
    change ((p.1 0 * Real.cos θ + p.1 1 * Real.sin θ) - (q.1 0 * Real.cos θ + q.1 1 * Real.sin θ)) ^ 2 +
      ((-p.1 0 * Real.sin θ + p.1 1 * Real.cos θ) - (-q.1 0 * Real.sin θ + q.1 1 * Real.cos θ)) ^ 2 =
      (p.1 0 - q.1 0) ^ 2 + (p.1 1 - q.1 1) ^ 2
    nlinarith

private lemma rot_add (θ₁ θ₂ : ℝ) : rot (θ₁ + θ₂) = rot θ₁ * rot θ₂ := by
  apply Equiv.ext; intro p
  let t := arg p
  have hp : p = γ t := (γ_arg p).symm
  rw [hp]
  change rot (θ₁ + θ₂) (γ t) = rot θ₁ (rot θ₂ (γ t))
  rw [rot_γ, rot_γ, rot_γ]; congr 1; ring

private lemma rot_zero : rot 0 = 1 := by
  apply Equiv.ext; intro p
  let t := arg p
  have hp : p = γ t := (γ_arg p).symm
  rw [hp]
  change rot 0 (γ t) = γ t
  rw [rot_γ, add_zero]

private lemma rot_neg (θ : ℝ) : rot (-θ) = (rot θ)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← rot_add, neg_add_cancel, rot_zero]

private lemma rot_nsmul (θ : ℝ) : ∀ n : ℕ, rot (n * θ) = (rot θ) ^ n
  | 0 => by simp [rot_zero]
  | n + 1 => by
    rw [Nat.cast_succ, add_mul, one_mul, rot_add, rot_nsmul θ n, pow_succ]

/-- Helper: a 3-piece or 4-piece bi-Lipschitz gluing lemma on `[0, 2π]`. -/
private lemma glue_lip_2 {f : ℝ → ℝ} {a b c L : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (h1 : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, |f x - f y| ≤ L * |x - y|)
    (h2 : ∀ x ∈ Set.Icc b c, ∀ y ∈ Set.Icc b c, |f x - f y| ≤ L * |x - y|) :
    ∀ x ∈ Set.Icc a c, ∀ y ∈ Set.Icc a c, |f x - f y| ≤ L * |x - y| := by
  intro x hx y hy
  by_cases hxb : x ≤ b <;> by_cases hyb : y ≤ b
  · exact h1 x ⟨hx.1, hxb⟩ y ⟨hy.1, hyb⟩
  · push Not at hyb
    have h1' := h1 x ⟨hx.1, hxb⟩ b ⟨hab, le_rfl⟩
    have h2' := h2 b ⟨le_rfl, hbc⟩ y ⟨le_of_lt hyb, hy.2⟩
    have htri : |f x - f y| ≤ |f x - f b| + |f b - f y| := by
      have : f x - f y = (f x - f b) + (f b - f y) := by ring
      rw [this]; exact abs_add_le _ _
    have habs : |x - b| + |b - y| = |x - y| := by
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      ring
    calc |f x - f y| ≤ |f x - f b| + |f b - f y| := htri
      _ ≤ L * |x - b| + L * |b - y| := add_le_add h1' h2'
      _ = L * (|x - b| + |b - y|) := by ring
      _ = L * |x - y| := by rw [habs]
  · push Not at hxb
    have h2' := h2 x ⟨le_of_lt hxb, hx.2⟩ b ⟨le_rfl, hbc⟩
    have h1' := h1 b ⟨hab, le_rfl⟩ y ⟨hy.1, hyb⟩
    have htri : |f x - f y| ≤ |f x - f b| + |f b - f y| := by
      have : f x - f y = (f x - f b) + (f b - f y) := by ring
      rw [this]; exact abs_add_le _ _
    have habs : |x - b| + |b - y| = |x - y| := by
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      ring
    calc |f x - f y| ≤ |f x - f b| + |f b - f y| := htri
      _ ≤ L * |x - b| + L * |b - y| := add_le_add h2' h1'
      _ = L * (|x - b| + |b - y|) := by ring
      _ = L * |x - y| := by rw [habs]
  · push Not at hxb hyb
    exact h2 x ⟨le_of_lt hxb, hx.2⟩ y ⟨le_of_lt hyb, hy.2⟩

private lemma mono_glue_2 {f : ℝ → ℝ} {a b c : ℝ}
    (h1 : MonotoneOn f (Set.Icc a b)) (h2 : MonotoneOn f (Set.Icc b c)) :
    MonotoneOn f (Set.Icc a c) := by
  intro x hx y hy hxy
  by_cases hxb : x ≤ b <;> by_cases hyb : y ≤ b
  · exact h1 ⟨hx.1, hxb⟩ ⟨hy.1, hyb⟩ hxy
  · push Not at hyb
    exact (h1 ⟨hx.1, hxb⟩ ⟨hx.1.trans hxb, le_rfl⟩ hxb).trans
      (h2 ⟨le_rfl, (le_of_lt hyb).trans hy.2⟩ ⟨le_of_lt hyb, hy.2⟩ (le_of_lt hyb))
  · linarith
  · push Not at hxb hyb
    exact h2 ⟨le_of_lt hxb, hx.2⟩ ⟨le_of_lt hyb, hy.2⟩ hxy

private noncomputable def rS1 (δ : ℝ) : ℝ := (Real.pi / 2 + δ) / (Real.pi / 2)
private noncomputable def rS2 (δ : ℝ) : ℝ := (Real.pi / 2 - δ) / (Real.pi / 2)

private noncomputable def rotAlpha (δ t : ℝ) : ℝ :=
  if t ≤ Real.pi / 2 then t
  else if t ≤ Real.pi then Real.pi / 2 + rS1 δ * (t - Real.pi / 2)
  else if t ≤ 3 * Real.pi / 2 then t + δ
  else 2 * Real.pi - rS2 δ * (2 * Real.pi - t)

private noncomputable def rotBeta (δ y : ℝ) : ℝ :=
  if y ≤ Real.pi / 2 then y
  else if y ≤ Real.pi + δ then Real.pi / 2 + (y - Real.pi / 2) / rS1 δ
  else if y ≤ 3 * Real.pi / 2 + δ then y - δ
  else 2 * Real.pi - (2 * Real.pi - y) / rS2 δ

private lemma rotAlpha_pieces {δ : ℝ} (_hδ0 : 0 ≤ δ) :
    (∀ t ∈ Set.Icc 0 (Real.pi / 2), rotAlpha δ t = t) ∧
    (∀ t ∈ Set.Icc (Real.pi / 2) Real.pi, rotAlpha δ t = Real.pi / 2 + rS1 δ * (t - Real.pi / 2)) ∧
    (∀ t ∈ Set.Icc Real.pi (3 * Real.pi / 2), rotAlpha δ t = t + δ) ∧
    (∀ t ∈ Set.Icc (3 * Real.pi / 2) (2 * Real.pi), rotAlpha δ t = 2 * Real.pi - rS2 δ * (2 * Real.pi - t)) := by
  have hpi := Real.pi_pos
  have hs1_mul : rS1 δ * (Real.pi / 2) = Real.pi / 2 + δ := by dsimp [rS1]; field_simp [hpi.ne']
  have hs2_mul : rS2 δ * (Real.pi / 2) = Real.pi / 2 - δ := by dsimp [rS2]; field_simp [hpi.ne']
  refine ⟨fun t ht => if_pos ht.2, ?_, ?_, ?_⟩
  · intro t ht; unfold rotAlpha
    by_cases h1 : t ≤ Real.pi / 2
    · rw [if_pos h1]; have : t = Real.pi / 2 := le_antisymm h1 ht.1; subst this; ring
    · rw [if_neg h1, if_pos ht.2]
  · intro t ht; unfold rotAlpha
    have h1 : ¬ t ≤ Real.pi / 2 := by linarith [ht.1]
    rw [if_neg h1]
    by_cases h2 : t ≤ Real.pi
    · rw [if_pos h2]; have : t = Real.pi := le_antisymm h2 ht.1; subst this
      have : Real.pi - Real.pi / 2 = Real.pi / 2 := by ring
      rw [this, hs1_mul]; ring
    · rw [if_neg h2, if_pos ht.2]
  · intro t ht; unfold rotAlpha
    have h1 : ¬ t ≤ Real.pi / 2 := by linarith [ht.1]
    have h2 : ¬ t ≤ Real.pi := by linarith [ht.1]
    rw [if_neg h1, if_neg h2]
    by_cases h3 : t ≤ 3 * Real.pi / 2
    · rw [if_pos h3]; have : t = 3 * Real.pi / 2 := le_antisymm h3 ht.1; subst this
      have : 2 * Real.pi - 3 * Real.pi / 2 = Real.pi / 2 := by ring
      rw [this, hs2_mul]; ring
    · rw [if_neg h3]

private lemma rotBeta_pieces {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ Real.pi / 4) :
    (∀ y ∈ Set.Icc 0 (Real.pi / 2), rotBeta δ y = y) ∧
    (∀ y ∈ Set.Icc (Real.pi / 2) (Real.pi + δ), rotBeta δ y = Real.pi / 2 + (y - Real.pi / 2) / rS1 δ) ∧
    (∀ y ∈ Set.Icc (Real.pi + δ) (3 * Real.pi / 2 + δ), rotBeta δ y = y - δ) ∧
    (∀ y ∈ Set.Icc (3 * Real.pi / 2 + δ) (2 * Real.pi), rotBeta δ y = 2 * Real.pi - (2 * Real.pi - y) / rS2 δ) := by
  have hpi := Real.pi_pos
  have hs1_pos : 0 < rS1 δ := by dsimp [rS1]; positivity
  have hs2_pos : 0 < rS2 δ := by dsimp [rS2]; exact div_pos (by linarith) (by positivity)
  have hs1_mul : rS1 δ * (Real.pi / 2) = Real.pi / 2 + δ := by dsimp [rS1]; field_simp [hpi.ne']
  have hs2_mul : rS2 δ * (Real.pi / 2) = Real.pi / 2 - δ := by dsimp [rS2]; field_simp [hpi.ne']
  refine ⟨fun y hy => if_pos hy.2, ?_, ?_, ?_⟩
  · intro y hy; unfold rotBeta
    by_cases h1 : y ≤ Real.pi / 2
    · rw [if_pos h1]; have : y = Real.pi / 2 := le_antisymm h1 hy.1; subst this; ring
    · rw [if_neg h1, if_pos hy.2]
  · intro y hy; unfold rotBeta
    have h1 : ¬ y ≤ Real.pi / 2 := by linarith [hy.1]
    rw [if_neg h1]
    by_cases h2 : y ≤ Real.pi + δ
    · rw [if_pos h2]; have : y = Real.pi + δ := le_antisymm h2 hy.1; subst this
      have : Real.pi + δ - Real.pi / 2 = rS1 δ * (Real.pi / 2) := by linarith [hs1_mul]
      rw [this, mul_div_cancel_left₀ _ hs1_pos.ne']; ring
    · rw [if_neg h2, if_pos hy.2]
  · intro y hy; unfold rotBeta
    have h1 : ¬ y ≤ Real.pi / 2 := by linarith [hy.1]
    have h2 : ¬ y ≤ Real.pi + δ := by linarith [hy.1]
    rw [if_neg h1, if_neg h2]
    by_cases h3 : y ≤ 3 * Real.pi / 2 + δ
    · rw [if_pos h3]; have : y = 3 * Real.pi / 2 + δ := le_antisymm h3 hy.1; subst this
      have : 2 * Real.pi - (3 * Real.pi / 2 + δ) = rS2 δ * (Real.pi / 2) := by linarith [hs2_mul]
      rw [this, mul_div_cancel_left₀ _ hs2_pos.ne']; ring
    · rw [if_neg h3]

private lemma rotAlpha_lip {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ Real.pi / 4) :
    MonotoneOn (rotAlpha δ) (Set.Icc 0 (2 * Real.pi)) ∧
    rotAlpha δ 0 = 0 ∧ rotAlpha δ (2 * Real.pi) = 2 * Real.pi ∧
    (∀ x ∈ Set.Icc 0 (2 * Real.pi), ∀ y ∈ Set.Icc 0 (2 * Real.pi),
      |rotAlpha δ x - rotAlpha δ y| ≤ (2 : ℝ) * |x - y|) := by
  have hpi := Real.pi_pos
  obtain ⟨h1, h2, h3, h4⟩ := rotAlpha_pieces hδ0
  have hs1_pos : 0 < rS1 δ := by dsimp [rS1]; positivity
  have hs1_hi : rS1 δ ≤ 2 := by dsimp [rS1]; rw [div_le_iff₀ (by positivity)]; linarith
  have hs2_pos : 0 < rS2 δ := by dsimp [rS2]; exact div_pos (by linarith) (by positivity)
  have hs2_hi : rS2 δ ≤ 2 := by dsimp [rS2]; rw [div_le_iff₀ (by positivity)]; linarith
  refine ⟨?_, h1 0 ⟨le_rfl, by positivity⟩, by rw [h4 _ ⟨by linarith, le_rfl⟩]; ring, ?_⟩
  · apply mono_glue_2 (b := Real.pi)
    · apply mono_glue_2 (b := Real.pi / 2)
      · intro x hx y hy hxy; rw [h1 x hx, h1 y hy]; exact hxy
      · intro x hx y hy hxy; rw [h2 x hx, h2 y hy]; nlinarith
    · apply mono_glue_2 (b := 3 * Real.pi / 2)
      · intro x hx y hy hxy; rw [h3 x hx, h3 y hy]; linarith
      · intro x hx y hy hxy; rw [h4 x hx, h4 y hy]; nlinarith
  · apply glue_lip_2 (b := Real.pi) (by positivity) (by linarith)
    · apply glue_lip_2 (b := Real.pi / 2) (by positivity) (by linarith)
      · intro x hx y hy; rw [h1 x hx, h1 y hy]; linarith [abs_nonneg (x - y)]
      · intro x hx y hy; rw [h2 x hx, h2 y hy]
        have heq : Real.pi / 2 + rS1 δ * (x - Real.pi / 2) - (Real.pi / 2 + rS1 δ * (y - Real.pi / 2)) =
            rS1 δ * (x - y) := by ring
        rw [heq, abs_mul, abs_of_pos hs1_pos]
        exact mul_le_mul_of_nonneg_right hs1_hi (abs_nonneg _)
    · apply glue_lip_2 (b := 3 * Real.pi / 2) (by linarith) (by linarith)
      · intro x hx y hy; rw [h3 x hx, h3 y hy]
        have heq : x + δ - (y + δ) = x - y := by ring
        rw [heq]; linarith [abs_nonneg (x - y)]
      · intro x hx y hy; rw [h4 x hx, h4 y hy]
        have heq : 2 * Real.pi - rS2 δ * (2 * Real.pi - x) - (2 * Real.pi - rS2 δ * (2 * Real.pi - y)) =
            rS2 δ * (x - y) := by ring
        rw [heq, abs_mul, abs_of_pos hs2_pos]
        exact mul_le_mul_of_nonneg_right hs2_hi (abs_nonneg _)

private lemma rotBeta_lip {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ Real.pi / 4) :
    MonotoneOn (rotBeta δ) (Set.Icc 0 (2 * Real.pi)) ∧
    rotBeta δ 0 = 0 ∧ rotBeta δ (2 * Real.pi) = 2 * Real.pi ∧
    (∀ x ∈ Set.Icc 0 (2 * Real.pi), ∀ y ∈ Set.Icc 0 (2 * Real.pi),
      |rotBeta δ x - rotBeta δ y| ≤ (2 : ℝ) * |x - y|) := by
  have hpi := Real.pi_pos
  obtain ⟨h1, h2, h3, h4⟩ := rotBeta_pieces hδ0 hδ1
  have hs1_lo : 1 ≤ rS1 δ := by dsimp [rS1]; rw [le_div_iff₀ (by positivity)]; linarith
  have hs2_lo : 1 / 2 ≤ rS2 δ := by dsimp [rS2]; rw [le_div_iff₀ (by positivity)]; linarith
  have hs1_pos : 0 < rS1 δ := by linarith
  have hs2_pos : 0 < rS2 δ := by linarith
  refine ⟨?_, h1 0 ⟨le_rfl, by positivity⟩, by rw [h4 _ ⟨by linarith, le_rfl⟩]; ring, ?_⟩
  · apply mono_glue_2 (b := Real.pi + δ)
    · apply mono_glue_2 (b := Real.pi / 2)
      · intro x hx y hy hxy; rw [h1 x hx, h1 y hy]; exact hxy
      · intro x hx y hy hxy; rw [h2 x hx, h2 y hy]
        linarith [div_le_div_of_nonneg_right (by linarith : x - Real.pi / 2 ≤ y - Real.pi / 2) hs1_pos.le]
    · apply mono_glue_2 (b := 3 * Real.pi / 2 + δ)
      · intro x hx y hy hxy; rw [h3 x hx, h3 y hy]; linarith
      · intro x hx y hy hxy; rw [h4 x hx, h4 y hy]
        linarith [div_le_div_of_nonneg_right (by linarith : 2 * Real.pi - y ≤ 2 * Real.pi - x) hs2_pos.le]
  · apply glue_lip_2 (b := Real.pi + δ) (by linarith) (by linarith)
    · apply glue_lip_2 (b := Real.pi / 2) (by positivity) (by linarith)
      · intro x hx y hy; rw [h1 x hx, h1 y hy]; linarith [abs_nonneg (x - y)]
      · intro x hx y hy; rw [h2 x hx, h2 y hy]
        have heq : Real.pi / 2 + (x - Real.pi / 2) / rS1 δ - (Real.pi / 2 + (y - Real.pi / 2) / rS1 δ) =
            (x - y) / rS1 δ := by ring
        rw [heq, abs_div, abs_of_pos hs1_pos, div_le_iff₀ hs1_pos]
        nlinarith [abs_nonneg (x - y)]
    · apply glue_lip_2 (b := 3 * Real.pi / 2 + δ) (by linarith) (by linarith)
      · intro x hx y hy; rw [h3 x hx, h3 y hy]
        have heq : x - δ - (y - δ) = x - y := by ring
        rw [heq]; linarith [abs_nonneg (x - y)]
      · intro x hx y hy; rw [h4 x hx, h4 y hy]
        have heq : 2 * Real.pi - (2 * Real.pi - x) / rS2 δ - (2 * Real.pi - (2 * Real.pi - y) / rS2 δ) =
            (x - y) / rS2 δ := by ring
        rw [heq, abs_div, abs_of_pos hs2_pos, div_le_iff₀ hs2_pos]
        nlinarith [abs_nonneg (x - y)]

private lemma rot_small_lipStable {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ Real.pi / 4) :
    LipStable (rot δ) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hs1_pos : 0 < rS1 δ := by dsimp [rS1]; positivity
  have hs2_pos : 0 < rS2 δ := by dsimp [rS2]; exact div_pos (by linarith) (by positivity)
  have hs1_mul : rS1 δ * (Real.pi / 2) = Real.pi / 2 + δ := by dsimp [rS1]; field_simp [hpi.ne']
  have hs2_mul : rS2 δ * (Real.pi / 2) = Real.pi / 2 - δ := by dsimp [rS2]; field_simp [hpi.ne']
  obtain ⟨hα_p1, hα_p2, hα_p3, hα_p4⟩ := rotAlpha_pieces hδ0
  obtain ⟨hβ_p1, hβ_p2, hβ_p3, hβ_p4⟩ := rotBeta_pieces hδ0 hδ1
  obtain ⟨hα_mono, hα_0, hα_2pi, hα_lip⟩ := rotAlpha_lip hδ0 hδ1
  obtain ⟨hβ_mono, hβ_0, hβ_2pi, hβ_lip⟩ := rotBeta_lip hδ0 hδ1
  have hα_mem : ∀ t ∈ Set.Ico 0 (2 * Real.pi), rotAlpha δ t ∈ Set.Ico 0 (2 * Real.pi) := by
    intro t ht
    refine ⟨hα_0 ▸ hα_mono ⟨le_rfl, by positivity⟩ ⟨ht.1, le_of_lt ht.2⟩ ht.1, ?_⟩
    by_cases h1 : t ≤ Real.pi / 2
    · rw [hα_p1 t ⟨ht.1, h1⟩]; linarith
    · by_cases h2 : t ≤ Real.pi
      · rw [hα_p2 t ⟨by linarith, h2⟩]; nlinarith [hs1_mul]
      · by_cases h3 : t ≤ 3 * Real.pi / 2
        · rw [hα_p3 t ⟨by linarith, h3⟩]; linarith
        · rw [hα_p4 t ⟨by linarith, le_of_lt ht.2⟩]; nlinarith [ht.2]
  have hβ_mem : ∀ y ∈ Set.Ico 0 (2 * Real.pi), rotBeta δ y ∈ Set.Ico 0 (2 * Real.pi) := by
    intro y hy
    refine ⟨hβ_0 ▸ hβ_mono ⟨le_rfl, by positivity⟩ ⟨hy.1, le_of_lt hy.2⟩ hy.1, ?_⟩
    by_cases h1 : y ≤ Real.pi / 2
    · rw [hβ_p1 y ⟨hy.1, h1⟩]; linarith
    · by_cases h2 : y ≤ Real.pi + δ
      · rw [hβ_p2 y ⟨by linarith, h2⟩]
        have : (y - Real.pi / 2) / rS1 δ ≤ (Real.pi / 2 + δ) / rS1 δ :=
          div_le_div_of_nonneg_right (by linarith) hs1_pos.le
        have hval : (Real.pi / 2 + δ) / rS1 δ = Real.pi / 2 := by
          rw [← hs1_mul, mul_div_cancel_left₀ _ hs1_pos.ne']
        linarith
      · by_cases h3 : y ≤ 3 * Real.pi / 2 + δ
        · rw [hβ_p3 y ⟨by linarith, h3⟩]; linarith
        · rw [hβ_p4 y ⟨by linarith, le_of_lt hy.2⟩]
          have : 0 < (2 * Real.pi - y) / rS2 δ := div_pos (by linarith [hy.2]) hs2_pos
          linarith
  have hleft : ∀ t ∈ Set.Ico 0 (2 * Real.pi), rotBeta δ (rotAlpha δ t) = t := by
    intro t ht
    by_cases h1 : t ≤ Real.pi / 2
    · rw [hα_p1 t ⟨ht.1, h1⟩, hβ_p1 t ⟨ht.1, h1⟩]
    · by_cases h2 : t ≤ Real.pi
      · have hαt := hα_p2 t ⟨by linarith, h2⟩
        rw [hβ_p2 _ ⟨by rw [hαt]; nlinarith, by rw [hαt]; nlinarith [hs1_mul]⟩, hαt]
        have : Real.pi / 2 + rS1 δ * (t - Real.pi / 2) - Real.pi / 2 = rS1 δ * (t - Real.pi / 2) := by ring
        rw [this, mul_div_cancel_left₀ _ hs1_pos.ne']; ring
      · by_cases h3 : t ≤ 3 * Real.pi / 2
        · have hαt := hα_p3 t ⟨by linarith, h3⟩
          rw [hβ_p3 _ ⟨by linarith, by linarith⟩, hαt]; ring
        · have hαt := hα_p4 t ⟨by linarith, le_of_lt ht.2⟩
          rw [hβ_p4 _ ⟨by rw [hαt]; nlinarith [hs2_mul], by rw [hαt]; nlinarith [ht.2]⟩, hαt]
          have : 2 * Real.pi - (2 * Real.pi - rS2 δ * (2 * Real.pi - t)) = rS2 δ * (2 * Real.pi - t) := by ring
          rw [this, mul_div_cancel_left₀ _ hs2_pos.ne']; ring
  have hright : ∀ y ∈ Set.Ico 0 (2 * Real.pi), rotAlpha δ (rotBeta δ y) = y := by
    intro y hy
    by_cases h1 : y ≤ Real.pi / 2
    · rw [hβ_p1 y ⟨hy.1, h1⟩, hα_p1 y ⟨hy.1, h1⟩]
    · by_cases h2 : y ≤ Real.pi + δ
      · have hβy := hβ_p2 y ⟨by linarith, h2⟩
        have hlo : Real.pi / 2 ≤ rotBeta δ y := by
          rw [hβy]; linarith [div_nonneg (by linarith : 0 ≤ y - Real.pi / 2) hs1_pos.le]
        have hhi : rotBeta δ y ≤ Real.pi := by
          rw [hβy]
          have : (y - Real.pi / 2) / rS1 δ ≤ (Real.pi / 2 + δ) / rS1 δ :=
            div_le_div_of_nonneg_right (by linarith) hs1_pos.le
          have hval : (Real.pi / 2 + δ) / rS1 δ = Real.pi / 2 := by
            rw [← hs1_mul, mul_div_cancel_left₀ _ hs1_pos.ne']
          linarith
        rw [hα_p2 _ ⟨hlo, hhi⟩, hβy]
        have : Real.pi / 2 + (y - Real.pi / 2) / rS1 δ - Real.pi / 2 = (y - Real.pi / 2) / rS1 δ := by ring
        rw [this, mul_div_cancel₀ _ hs1_pos.ne']; ring
      · by_cases h3 : y ≤ 3 * Real.pi / 2 + δ
        · have hβy := hβ_p3 y ⟨by linarith, h3⟩
          rw [hα_p3 _ ⟨by linarith, by linarith⟩, hβy]; ring
        · have hβy := hβ_p4 y ⟨by linarith, le_of_lt hy.2⟩
          have hlo : 3 * Real.pi / 2 ≤ rotBeta δ y := by
            rw [hβy]
            have : (2 * Real.pi - y) / rS2 δ ≤ (Real.pi / 2 - δ) / rS2 δ :=
              div_le_div_of_nonneg_right (by linarith) hs2_pos.le
            have hval : (Real.pi / 2 - δ) / rS2 δ = Real.pi / 2 := by
              rw [← hs2_mul, mul_div_cancel_left₀ _ hs2_pos.ne']
            linarith
          have hhi : rotBeta δ y ≤ 2 * Real.pi := by
            rw [hβy]; linarith [div_nonneg (by linarith [hy.2] : 0 ≤ 2 * Real.pi - y) hs2_pos.le]
          rw [hα_p4 _ ⟨hlo, hhi⟩, hβy]
          have : 2 * Real.pi - (2 * Real.pi - (2 * Real.pi - y) / rS2 δ) = (2 * Real.pi - y) / rS2 δ := by ring
          rw [this, mul_div_cancel₀ _ hs2_pos.ne']; ring
  let g := permOfInterval (rotAlpha δ) (rotBeta δ) hα_mem hβ_mem hleft hright
  have hg_lip : IsBiLipschitz g :=
    ⟨piDiv2 * 2,
     lipschitz_of_interval (L := 2) hα_mono hα_0 hα_2pi (by simpa using hα_lip),
     lipschitz_of_interval (L := 2) hβ_mono hβ_0 hβ_2pi (by simpa using hβ_lip)⟩
  have hg_fix : FixesOpen g := by
    refine ⟨γ '' Set.Ioo 0 (Real.pi / 2), isOpen_γ_Ioo le_rfl (by linarith),
      ⟨γ (Real.pi / 4), ⟨Real.pi / 4, ⟨by positivity, by linarith⟩, rfl⟩⟩, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    change γ (rotAlpha δ (arg (γ t))) = γ t
    rw [arg_γ ⟨le_of_lt ht.1, by linarith [ht.2]⟩, hα_p1 t ⟨le_of_lt ht.1, le_of_lt ht.2⟩]
  have h2_lip : IsBiLipschitz (g⁻¹ * rot δ) :=
    isBiLipschitz_mul (isBiLipschitz_inv hg_lip) (rot_isBiLipschitz δ)
  have h2_fix : FixesOpen (g⁻¹ * rot δ) := by
    refine ⟨γ '' Set.Ioo Real.pi (3 * Real.pi / 2), isOpen_γ_Ioo (by positivity) (by linarith),
      ⟨γ (5 * Real.pi / 4), ⟨5 * Real.pi / 4, ⟨by linarith, by linarith⟩, rfl⟩⟩, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    change g.symm (rot δ (γ t)) = γ t
    rw [rot_γ, Equiv.symm_apply_eq]
    change γ (t + δ) = γ (rotAlpha δ (arg (γ t)))
    rw [arg_γ ⟨by linarith [ht.1], by linarith [ht.2]⟩, hα_p3 t ⟨le_of_lt ht.1, le_of_lt ht.2⟩]
  have hfact : g * (g⁻¹ * rot δ) = rot δ := by group
  rw [← hfact]
  exact lipStable_mul (lipStable_single hg_lip hg_fix) (lipStable_single h2_lip h2_fix)

private lemma rot_lipStable (θ : ℝ) : LipStable (rot θ) := by
  have hnonneg : ∀ t : ℝ, 0 ≤ t → LipStable (rot t) := by
    intro t ht
    obtain ⟨n, hn⟩ := exists_nat_gt (t / (Real.pi / 4))
    have hn_pos : (0 : ℝ) < (n + 1 : ℕ) := by positivity
    have hδ0 : 0 ≤ t / (n + 1 : ℕ) := div_nonneg ht hn_pos.le
    have hδ1 : t / (n + 1 : ℕ) ≤ Real.pi / 4 := by
      rw [div_le_iff₀ hn_pos]
      have h1 : t < (n : ℝ) * (Real.pi / 4) := (div_lt_iff₀ (by positivity)).mp hn
      push_cast; nlinarith [Real.pi_pos]
    have hstep := rot_small_lipStable hδ0 hδ1
    have hpow := lipStable_pow hstep (n + 1)
    rw [← rot_nsmul, mul_div_cancel₀ _ hn_pos.ne'] at hpow
    exact hpow
  rcases le_total 0 θ with h | h
  · exact hnonneg θ h
  · have := lipStable_inv (hnonneg (-θ) (by linarith))
    rwa [← rot_neg, neg_neg] at this

/-! ### Part 5: Orientation (`ccw`) Preservation by `TopStable` Maps -/

private def ccw (a b c : Sph 1) : ℝ :=
  (b.1 0 - a.1 0) * (c.1 1 - a.1 1) - (b.1 1 - a.1 1) * (c.1 0 - a.1 0)

private lemma ccw_rot (θ : ℝ) (a b c : Sph 1) :
    ccw (rot θ a) (rot θ b) (rot θ c) = ccw a b c := by
  dsimp only [ccw, rot, Equiv.coe_fn_mk, mkSph_coord0, mkSph_coord1]
  linear_combination ((b.1 0 - a.1 0) * (c.1 1 - a.1 1) - (b.1 1 - a.1 1) * (c.1 0 - a.1 0)) *
    Real.cos_sq_add_sin_sq θ

private lemma ccw_cyclic (a b c : Sph 1) : ccw a b c = ccw b c a := by
  dsimp only [ccw]; ring

private lemma ccw_γ_formula (t₁ t₂ t₃ : ℝ) :
    ccw (γ t₁) (γ t₂) (γ t₃) =
      4 * Real.sin ((t₂ - t₁) / 2) * Real.sin ((t₃ - t₂) / 2) * Real.sin ((t₃ - t₁) / 2) := by
  dsimp only [ccw, γ, mkSph_coord0, mkSph_coord1]
  have hdet : (Real.cos t₂ - Real.cos t₁) * (Real.sin t₃ - Real.sin t₁) -
      (Real.sin t₂ - Real.sin t₁) * (Real.cos t₃ - Real.cos t₁) =
      Real.sin (t₃ - t₂) + Real.sin (t₂ - t₁) - Real.sin (t₃ - t₁) := by
    rw [Real.sin_sub, Real.sin_sub, Real.sin_sub]; ring
  rw [hdet]
  let u : ℝ := (t₂ - t₁) / 2
  let v : ℝ := (t₃ - t₂) / 2
  have hu : (t₂ - t₁) / 2 = u := rfl
  have hv : (t₃ - t₂) / 2 = v := rfl
  have huv : (t₃ - t₁) / 2 = u + v := by dsimp [u, v]; ring
  have h2u : t₂ - t₁ = 2 * u := by dsimp [u]; ring
  have h2v : t₃ - t₂ = 2 * v := by dsimp [v]; ring
  have h2uv : t₃ - t₁ = 2 * (u + v) := by dsimp [u, v]; ring
  rw [hu, hv, huv, h2u, h2v, h2uv, Real.sin_two_mul u, Real.sin_two_mul v, Real.sin_two_mul (u + v),
      Real.sin_add u v, Real.cos_add u v]
  linear_combination -2 * Real.sin u * Real.cos u * Real.cos_sq_add_sin_sq v -
    2 * Real.sin v * Real.cos v * Real.cos_sq_add_sin_sq u

private lemma ccw_γ_pos_of_lt {t₁ t₂ t₃ : ℝ} (h0 : 0 ≤ t₁) (h12 : t₁ < t₂)
    (h23 : t₂ < t₃) (h3 : t₃ < 2 * Real.pi) : 0 < ccw (γ t₁) (γ t₂) (γ t₃) := by
  rw [ccw_γ_formula]
  have s1 : 0 < Real.sin ((t₂ - t₁) / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have s2 : 0 < Real.sin ((t₃ - t₂) / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have s3 : 0 < Real.sin ((t₃ - t₁) / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  positivity

private lemma ccw_γ_pos_iff {t₁ t₂ t₃ : ℝ}
    (h1 : t₁ ∈ Set.Ico 0 (2 * Real.pi)) (h2 : t₂ ∈ Set.Ico 0 (2 * Real.pi))
    (h3 : t₃ ∈ Set.Ico 0 (2 * Real.pi)) :
    0 < ccw (γ t₁) (γ t₂) (γ t₃) ↔
      (t₁ < t₂ ∧ t₂ < t₃) ∨ (t₂ < t₃ ∧ t₃ < t₁) ∨ (t₃ < t₁ ∧ t₁ < t₂) := by
  constructor
  · intro hpos
    have hne12 : t₁ ≠ t₂ := fun h => by
      subst h; have h0 : ccw (γ t₁) (γ t₁) (γ t₃) = 0 := by dsimp [ccw]; ring
      linarith
    have hne23 : t₂ ≠ t₃ := fun h => by
      subst h; have h0 : ccw (γ t₁) (γ t₂) (γ t₂) = 0 := by dsimp [ccw]; ring
      linarith
    have hne13 : t₁ ≠ t₃ := fun h => by
      subst h; have h0 : ccw (γ t₁) (γ t₂) (γ t₁) = 0 := by dsimp [ccw]; ring
      linarith
    have hneg : ∀ a b c : ℝ, 0 ≤ a → a < b → b < c → c < 2 * Real.pi →
        ccw (γ c) (γ b) (γ a) < 0 := fun a b c ha hab hbc hc => by
      have hswap : ccw (γ c) (γ b) (γ a) = -ccw (γ a) (γ b) (γ c) := by dsimp [ccw]; ring
      rw [hswap]; linarith [ccw_γ_pos_of_lt ha hab hbc hc]
    rcases lt_or_gt_of_ne hne12 with h12 | h21
    · rcases lt_or_gt_of_ne hne23 with h23 | h32
      · exact Or.inl ⟨h12, h23⟩
      · rcases lt_or_gt_of_ne hne13 with h13 | h31
        · have := hneg t₁ t₃ t₂ h1.1 h13 h32 h2.2
          rw [ccw_cyclic, ccw_cyclic] at this; linarith
        · exact Or.inr (Or.inr ⟨h31, h12⟩)
    · rcases lt_or_gt_of_ne hne23 with h23 | h32
      · rcases lt_or_gt_of_ne hne13 with h13 | h31
        · have := hneg t₂ t₁ t₃ h2.1 h21 h13 h3.2
          rw [ccw_cyclic] at this; linarith
        · exact Or.inr (Or.inl ⟨h23, h31⟩)
      · have := hneg t₃ t₂ t₁ h3.1 h32 h21 h1.2; linarith
  · rintro (⟨h12, h23⟩ | ⟨h23, h31⟩ | ⟨h31, h12⟩)
    · exact ccw_γ_pos_of_lt h1.1 h12 h23 h3.2
    · rw [ccw_cyclic]; exact ccw_γ_pos_of_lt h2.1 h23 h31 h1.2
    · rw [ccw_cyclic, ccw_cyclic]; exact ccw_γ_pos_of_lt h3.1 h31 h12 h2.2

/-- A continuous injection on an open interval `(a, b)` is strictly monotone or strictly antitone. -/
private lemma continuousOn_injOn_strictMono_or_strictAnti {f : ℝ → ℝ} {a b : ℝ}
    (hc : ContinuousOn f (Set.Ioo a b)) (hinj : Set.InjOn f (Set.Ioo a b)) :
    StrictMonoOn f (Set.Ioo a b) ∨ StrictAntiOn f (Set.Ioo a b) := by
  by_cases hne : ∃ x y, x ∈ Set.Ioo a b ∧ y ∈ Set.Ioo a b ∧ x < y ∧ f x < f y
  · left
    rcases hne with ⟨x₀, y₀, hx₀, hy₀, hxy₀, hf₀⟩
    have hdir : ∀ u ∈ Set.Ioo a b, ∀ v ∈ Set.Ioo a b, u < v → f u < f v := by
      intro u hu v hv huv
      by_contra hnot
      have hfu : f v < f u := lt_of_le_of_ne (not_lt.mp hnot) (fun h => (ne_of_lt huv) (hinj hv hu h).symm)
      -- Continuous path from `(x₀, y₀)` to `(u, v)` in `{(s, t) | a < s < t < b}`
      let g : ℝ → ℝ := fun τ => f ((1 - τ) * u + τ * x₀) - f ((1 - τ) * v + τ * y₀)
      have hseg1 : ∀ τ ∈ Set.Icc (0 : ℝ) 1, (1 - τ) * u + τ * x₀ ∈ Set.Ioo a b := fun τ hτ => by
        rcases eq_or_lt_of_le hτ.1 with rfl | hτ0
        · simpa using hu
        · exact ⟨by nlinarith [hu.1, hx₀.1, hτ.2], by nlinarith [hu.2, hx₀.2, hτ.2]⟩
      have hseg2 : ∀ τ ∈ Set.Icc (0 : ℝ) 1, (1 - τ) * v + τ * y₀ ∈ Set.Ioo a b := fun τ hτ => by
        rcases eq_or_lt_of_le hτ.1 with rfl | hτ0
        · simpa using hv
        · exact ⟨by nlinarith [hv.1, hy₀.1, hτ.2], by nlinarith [hv.2, hy₀.2, hτ.2]⟩
      have hg_cont : ContinuousOn g (Set.Icc 0 1) := by
        have c1 : ContinuousOn (fun τ : ℝ => (1 - τ) * u + τ * x₀) (Set.Icc 0 1) := by fun_prop
        have c2 : ContinuousOn (fun τ : ℝ => (1 - τ) * v + τ * y₀) (Set.Icc 0 1) := by fun_prop
        exact (hc.comp c1 hseg1).sub (hc.comp c2 hseg2)
      have hg0 : 0 < g 0 := by dsimp [g]; simp; linarith
      have hg1 : g 1 < 0 := by dsimp [g]; simp; linarith
      have h0mem : (0 : ℝ) ∈ Set.Icc (g 1) (g 0) := ⟨le_of_lt hg1, le_of_lt hg0⟩
      obtain ⟨τ, hτ, hgτ⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1) hg_cont h0mem
      have hlt : (1 - τ) * u + τ * x₀ < (1 - τ) * v + τ * y₀ := by
        rcases eq_or_lt_of_le hτ.1 with rfl | hτ0
        · simpa using huv
        · nlinarith [hτ.2]
      have heq := hinj (hseg1 τ hτ) (hseg2 τ hτ) (sub_eq_zero.mp hgτ)
      linarith
    exact hdir
  · right
    push Not at hne
    intro u hu v hv huv
    exact lt_of_le_of_ne (hne u v hu hv huv) (fun h => (ne_of_lt huv) (hinj hv hu h).symm)

private lemma homeo_fixesOpen_preserves_ccw {g : Equiv.Perm (Sph 1)}
    (hg : IsHomeo g) (hfix : FixesOpen g) :
    ∀ a b c : Sph 1, 0 < ccw a b c → 0 < ccw (g a) (g b) (g c) := by
  rcases hfix with ⟨U, hU_open, ⟨u, huU⟩, hU_fix⟩
  let θ₀ : ℝ := -arg u
  let R := rot θ₀
  let g' : Equiv.Perm (Sph 1) := R * g * R⁻¹
  have hRu : R u = γ 0 := by
    rw [← γ_arg u]; change rot (-arg u) (γ (arg u)) = γ 0
    rw [rot_γ, add_neg_cancel]
  have hg'_homeo : IsHomeo g' := by
    have hR := isHomeo_of_isBiLipschitz (rot_isBiLipschitz θ₀)
    exact ⟨hR.1.comp (hg.1.comp hR.2), hR.1.comp (hg.2.comp hR.2)⟩
  have hg'_fix0 : g' (γ 0) = γ 0 := by
    change R (g (R.symm (γ 0))) = γ 0
    have hsymm : R.symm (γ 0) = u := by rw [Equiv.symm_apply_eq, hRu]
    rw [hsymm, hU_fix u huU, hRu]
  -- `g'` fixes an open neighborhood of `γ 0`, hence fixes `(0, ε)` and `(2π - ε, 2π)`
  have hV_open : IsOpen (R.symm ⁻¹' U) := hU_open.preimage (isHomeo_of_isBiLipschitz (rot_isBiLipschitz θ₀)).2
  have hV_mem : γ 0 ∈ R.symm ⁻¹' U := by
    change R.symm (γ 0) ∈ U
    have : R.symm (γ 0) = u := by rw [Equiv.symm_apply_eq, hRu]
    rwa [this]
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hV_open (γ 0) hV_mem
  let ε : ℝ := min (δ / 2) (Real.pi / 2)
  have hε_pos : 0 < ε := lt_min (by linarith) (by positivity)
  have hfix_near : ∀ t ∈ Set.Ioo 0 (2 * Real.pi), dCirc t 0 < δ → g' (γ t) = γ t := by
    intro t ht hdt
    have hdist : dist (γ t) (γ 0) < δ :=
      lt_of_le_of_lt (dist_γ_le_dCirc ⟨le_of_lt ht.1, le_of_lt ht.2⟩ ⟨le_rfl, by positivity⟩) hdt
    have hmem : γ t ∈ R.symm ⁻¹' U := hball (Metric.mem_ball.mpr hdist)
    change R (g (R.symm (γ t))) = γ t
    rw [hU_fix _ hmem, Equiv.apply_symm_apply]
  -- Induced map `ψ t = arg (g' (γ t))` on `(0, 2π)` is continuous & injective
  let ψ : ℝ → ℝ := fun t => arg (g' (γ t))
  have hψ_mem : ∀ t ∈ Set.Ioo 0 (2 * Real.pi), ψ t ∈ Set.Ioo 0 (2 * Real.pi) := by
    intro t ht
    have hmem := arg_mem_Ico (g' (γ t))
    refine ⟨lt_of_le_of_ne hmem.1 (Ne.symm fun h0 => ?_), hmem.2⟩
    have heq : g' (γ t) = g' (γ 0) := by
      have h0' : arg (g' (γ t)) = 0 := h0
      rw [← γ_arg (g' (γ t)), h0', hg'_fix0]
    have ht0 : γ t = γ 0 := g'.injective heq
    have := γ_injOn_Ico ⟨le_of_lt ht.1, ht.2⟩ ⟨le_rfl, by positivity⟩ ht0
    linarith [ht.1]
  have hψ_cont : ContinuousOn ψ (Set.Ioo 0 (2 * Real.pi)) := by
    refine continuousOn_arg.comp (hg'_homeo.1.comp γ_continuous).continuousOn ?_
    intro t ht
    change g' (γ t) ≠ γ 0
    intro h0
    have heq : g' (γ t) = g' (γ 0) := by rw [h0, hg'_fix0]
    have := γ_injOn_Ico ⟨le_of_lt ht.1, ht.2⟩ ⟨le_rfl, by positivity⟩ (g'.injective heq)
    linarith [ht.1]
  have hψ_inj : Set.InjOn ψ (Set.Ioo 0 (2 * Real.pi)) := by
    intro s hs t ht heq
    have heq' : arg (g' (γ s)) = arg (g' (γ t)) := heq
    have h1 : g' (γ s) = g' (γ t) := by rw [← γ_arg (g' (γ s)), ← γ_arg (g' (γ t)), heq']
    exact γ_injOn_Ico ⟨le_of_lt hs.1, hs.2⟩ ⟨le_of_lt ht.1, ht.2⟩ (g'.injective h1)
  have hψ_mono : StrictMonoOn ψ (Set.Ioo 0 (2 * Real.pi)) := by
    rcases continuousOn_injOn_strictMono_or_strictAnti hψ_cont hψ_inj with hm | ha
    · exact hm
    · exfalso
      have ht1 : ε ∈ Set.Ioo 0 (2 * Real.pi) := ⟨hε_pos, by linarith [min_le_right (δ / 2) (Real.pi / 2), Real.pi_pos]⟩
      have ht2 : 2 * Real.pi - ε ∈ Set.Ioo 0 (2 * Real.pi) :=
        ⟨by linarith [min_le_right (δ / 2) (Real.pi / 2), Real.pi_pos], by linarith⟩
      have h12 : ε < 2 * Real.pi - ε := by linarith [min_le_right (δ / 2) (Real.pi / 2), Real.pi_pos]
      have hd1 : dCirc ε 0 < δ := by
        unfold dCirc; refine lt_of_le_of_lt (min_le_left _ _) ?_
        rw [sub_zero, abs_of_pos hε_pos]; linarith [min_le_left (δ / 2) (Real.pi / 2)]
      have hd2 : dCirc (2 * Real.pi - ε) 0 < δ := by
        unfold dCirc; refine lt_of_le_of_lt (min_le_right _ _) ?_
        rw [sub_zero, abs_of_pos ht2.1]; linarith [min_le_left (δ / 2) (Real.pi / 2)]
      have hψ1 : ψ ε = ε := by dsimp [ψ]; rw [hfix_near ε ht1 hd1, arg_γ ⟨le_of_lt ht1.1, ht1.2⟩]
      have hψ2 : ψ (2 * Real.pi - ε) = 2 * Real.pi - ε := by
        dsimp [ψ]; rw [hfix_near _ ht2 hd2, arg_γ ⟨le_of_lt ht2.1, ht2.2⟩]
      have := ha ht1 ht2 h12
      linarith
  have hψ_mono_Ico : StrictMonoOn ψ (Set.Ico 0 (2 * Real.pi)) := by
    intro s hs t ht hst
    rcases eq_or_lt_of_le hs.1 with rfl | hs0
    · have hψ0 : ψ 0 = 0 := by dsimp [ψ]; rw [hg'_fix0, arg_γ ⟨le_rfl, by positivity⟩]
      rw [hψ0]; exact (hψ_mem t ⟨hst, ht.2⟩).1
    · exact hψ_mono ⟨hs0, hs.2⟩ ⟨hs0.trans hst, ht.2⟩ hst
  -- `g'` preserves `ccw > 0`, hence so does `g = R⁻¹ * g' * R`
  have hg'_ccw : ∀ a b c : Sph 1, 0 < ccw a b c → 0 < ccw (g' a) (g' b) (g' c) := by
    intro a b c hpos
    rw [← γ_arg a, ← γ_arg b, ← γ_arg c] at hpos ⊢
    have h1 := arg_mem_Ico a; have h2 := arg_mem_Ico b; have h3 := arg_mem_Ico c
    have hord := (ccw_γ_pos_iff h1 h2 h3).mp hpos
    rw [← γ_arg (g' (γ (arg a))), ← γ_arg (g' (γ (arg b))), ← γ_arg (g' (γ (arg c)))]
    change 0 < ccw (γ (ψ (arg a))) (γ (ψ (arg b))) (γ (ψ (arg c)))
    rw [ccw_γ_pos_iff (arg_mem_Ico _) (arg_mem_Ico _) (arg_mem_Ico _)]
    rcases hord with ⟨hab, hbc⟩ | ⟨hbc, hca⟩ | ⟨hca, hab⟩
    · exact Or.inl ⟨hψ_mono_Ico h1 h2 hab, hψ_mono_Ico h2 h3 hbc⟩
    · exact Or.inr (Or.inl ⟨hψ_mono_Ico h2 h3 hbc, hψ_mono_Ico h3 h1 hca⟩)
    · exact Or.inr (Or.inr ⟨hψ_mono_Ico h3 h1 hca, hψ_mono_Ico h1 h2 hab⟩)
  intro a b c hpos
  have h1 : 0 < ccw (R a) (R b) (R c) := by rwa [ccw_rot]
  have h2 := hg'_ccw (R a) (R b) (R c) h1
  have heq : ∀ x : Sph 1, g' (R x) = R (g x) := fun x => by
    change R (g (R.symm (R x))) = R (g x); rw [Equiv.symm_apply_apply]
  rw [heq a, heq b, heq c, ccw_rot] at h2
  exact h2

private lemma topStable_preserves_ccw {f : Equiv.Perm (Sph 1)} (hf : TopStable f) :
    ∀ a b c : Sph 1, 0 < ccw a b c → 0 < ccw (f a) (f b) (f c) := by
  rcases hf with ⟨l, hl, rfl⟩
  induction l with
  | nil => intro a b c h; simpa using h
  | cons g gs ih =>
    intro a b c h
    have hgs := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx)) a b c h
    have hg := hl g (List.mem_cons_self ..)
    simpa [List.prod_cons] using homeo_fixesOpen_preserves_ccw hg.1 hg.2 _ _ _ hgs

/-! ### Part 6: Factorization of Orientation-Preserving Bi-Lipschitz Maps Fixing `γ 0` -/

/-- Telescoping lemma: a continuous monotone lift `φ : [0, 2π] → [0, 2π]` of a `K`-Lipschitz circle
map `f : Sph 1 → Sph 1` is globally `(π K / 2)`-Lipschitz on `[0, 2π]`. -/
private lemma interval_lip_of_circle_lip {f : Sph 1 → Sph 1} {K : NNReal} (hK : LipschitzWith K f)
    {φ : ℝ → ℝ} (hmono : MonotoneOn φ (Set.Icc 0 (2 * Real.pi)))
    (hcont : ContinuousOn φ (Set.Icc 0 (2 * Real.pi)))
    (h0 : φ 0 = 0) (h2pi : φ (2 * Real.pi) = 2 * Real.pi)
    (hγ : ∀ s ∈ Set.Icc 0 (2 * Real.pi), γ (φ s) = f (γ s)) :
    ∀ x ∈ Set.Icc 0 (2 * Real.pi), ∀ y ∈ Set.Icc 0 (2 * Real.pi),
      |φ x - φ y| ≤ (Real.pi / 2 * (K : ℝ)) * |x - y| := by
  have huc := isCompact_Icc.uniformContinuousOn_of_continuous hcont
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨ρ, hρ_pos, hρ⟩ := huc Real.pi Real.pi_pos
  have hle_case : ∀ x y : ℝ, x ∈ Set.Icc 0 (2 * Real.pi) → y ∈ Set.Icc 0 (2 * Real.pi) →
      x ≤ y → φ y - φ x ≤ (Real.pi / 2 * (K : ℝ)) * (y - x) := by
    intro x y hx hy hxy
    obtain ⟨N, hN⟩ := exists_nat_gt ((y - x) / ρ)
    let M : ℕ := N + 1
    have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
    let step : ℝ := (y - x) / (M : ℝ)
    have hstep_nn : 0 ≤ step := div_nonneg (by linarith) hM_pos.le
    have hstep_lt : step < ρ := by
      dsimp [step]
      rw [div_lt_iff₀ hM_pos]
      have h1 : y - x < (N : ℝ) * ρ := (div_lt_iff₀ hρ_pos).mp hN
      have h2 : (N : ℝ) < (M : ℝ) := by dsimp [M]; push_cast; linarith
      nlinarith
    let pt : ℕ → ℝ := fun k => x + (k : ℝ) * step
    have hpt_mem : ∀ k ≤ M, pt k ∈ Set.Icc 0 (2 * Real.pi) := fun k hk => by
      have hkM : (k : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hk
      have hle_y : pt k ≤ y := by
        dsimp [pt, step]
        have : (k : ℝ) * ((y - x) / (M : ℝ)) ≤ (M : ℝ) * ((y - x) / (M : ℝ)) :=
          mul_le_mul_of_nonneg_right hkM hstep_nn
        rw [mul_div_cancel₀ _ hM_pos.ne'] at this; linarith
      exact ⟨by dsimp [pt]; nlinarith [hx.1], hle_y.trans hy.2⟩
    have hstep_bound : ∀ k < M, φ (pt (k + 1)) - φ (pt k) ≤ (Real.pi / 2 * (K : ℝ)) * step := by
      intro k hk
      have hmk := hpt_mem k (le_of_lt hk)
      have hmk1 := hpt_mem (k + 1) hk
      have hdiff : pt (k + 1) - pt k = step := by dsimp [pt]; push_cast; ring
      have hdist_pt : dist (pt (k + 1)) (pt k) < ρ := by
        rw [Real.dist_eq, hdiff, abs_of_nonneg hstep_nn]; exact hstep_lt
      have hφ_lt_pi : φ (pt (k + 1)) - φ (pt k) < Real.pi := by
        have h := hρ (pt (k + 1)) hmk1 (pt k) hmk hdist_pt
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hmono hmk hmk1 (by linarith)))] at h
        exact h
      have hφ_mem_k : φ (pt k) ∈ Set.Icc 0 (2 * Real.pi) :=
        ⟨h0 ▸ hmono ⟨le_rfl, by positivity⟩ hmk hmk.1,
         h2pi ▸ hmono hmk ⟨by positivity, le_rfl⟩ hmk.2⟩
      have hφ_mem_k1 : φ (pt (k + 1)) ∈ Set.Icc 0 (2 * Real.pi) :=
        ⟨h0 ▸ hmono ⟨le_rfl, by positivity⟩ hmk1 hmk1.1,
         h2pi ▸ hmono hmk1 ⟨by positivity, le_rfl⟩ hmk1.2⟩
      have hdcirc_eq : dCirc (φ (pt (k + 1))) (φ (pt k)) = φ (pt (k + 1)) - φ (pt k) := by
        unfold dCirc
        have hnn : 0 ≤ φ (pt (k + 1)) - φ (pt k) := sub_nonneg.mpr (hmono hmk hmk1 (by linarith))
        rw [abs_of_nonneg hnn, min_eq_left (by linarith)]
      have h1 := dCirc_le_pi_div_two_mul_dist_γ hφ_mem_k1 hφ_mem_k
      rw [hdcirc_eq, hγ _ hmk1, hγ _ hmk] at h1
      have h2 : dist (f (γ (pt (k + 1)))) (f (γ (pt k))) ≤ (K : ℝ) * dist (γ (pt (k + 1))) (γ (pt k)) :=
        hK.dist_le_mul _ _
      have h3 : dist (γ (pt (k + 1))) (γ (pt k)) ≤ step := by
        have := dist_γ_le_dCirc hmk1 hmk
        have hmin : dCirc (pt (k + 1)) (pt k) ≤ step := by
          unfold dCirc; refine (min_le_left _ _).trans ?_
          rw [hdiff, abs_of_nonneg hstep_nn]
        exact this.trans hmin
      have h4 : (2 / Real.pi) * (φ (pt (k + 1)) - φ (pt k)) ≤ (K : ℝ) * step :=
        h1.trans (h2.trans (mul_le_mul_of_nonneg_left h3 K.2))
      have hpi : 0 < Real.pi := Real.pi_pos
      have h5 := mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ Real.pi / 2)
      have hcancel : (Real.pi / 2) * ((2 / Real.pi) * (φ (pt (k + 1)) - φ (pt k))) =
          φ (pt (k + 1)) - φ (pt k) := by field_simp [hpi.ne']
      rw [hcancel] at h5
      linarith
    have htele : φ (pt M) - φ (pt 0) = ∑ k ∈ Finset.range M, (φ (pt (k + 1)) - φ (pt k)) :=
      (Finset.sum_range_sub (fun k => φ (pt k)) M).symm
    have hpt0 : pt 0 = x := by simp [pt]
    have hptM : pt M = y := by dsimp [pt, step]; rw [mul_div_cancel₀ _ hM_pos.ne']; ring
    conv_lhs => rw [← hptM, ← hpt0]
    rw [htele]
    calc ∑ k ∈ Finset.range M, (φ (pt (k + 1)) - φ (pt k))
        ≤ ∑ _k ∈ Finset.range M, ((Real.pi / 2 * (K : ℝ)) * step) :=
          Finset.sum_le_sum fun k hk => hstep_bound k (Finset.mem_range.mp hk)
      _ = (M : ℝ) * ((Real.pi / 2 * (K : ℝ)) * step) := by simp
      _ = (Real.pi / 2 * (K : ℝ)) * (y - x) := by dsimp [step]; field_simp [hM_pos.ne']
  intro x hx y hy
  rcases le_total x y with hxy | hyx
  · rw [abs_of_nonpos (sub_nonpos.mpr (hmono hx hy hxy)), abs_of_nonpos (sub_nonpos.mpr hxy)]
    have := hle_case x y hx hy hxy; linarith
  · rw [abs_of_nonneg (sub_nonneg.mpr (hmono hy hx hyx)), abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact hle_case y x hy hx hyx

private lemma fix0_biLip_lipStable {h : Equiv.Perm (Sph 1)}
    (hlip : IsBiLipschitz h) (htop : TopStable h) (hfix0 : h (γ 0) = γ 0) :
    LipStable h := by
  rcases hlip with ⟨K, hK1, hK2⟩
  -- Define `φ, φInv : ℝ → ℝ` on `[0, 2π]` with `φ(0) = 0, φ(2π) = 2π`
  let φ : ℝ → ℝ := fun t => if t = 2 * Real.pi then 2 * Real.pi else arg (h (γ t))
  let φInv : ℝ → ℝ := fun t => if t = 2 * Real.pi then 2 * Real.pi else arg (h.symm (γ t))
  have hfix0_symm : h.symm (γ 0) = γ 0 := by rw [Equiv.symm_apply_eq, hfix0]
  have hφ_0 : φ 0 = 0 := by
    dsimp [φ]; rw [if_neg (by linarith [Real.pi_pos]), hfix0, arg_γ ⟨le_rfl, by positivity⟩]
  have hφ_2pi : φ (2 * Real.pi) = 2 * Real.pi := by simp [φ]
  have hφ_Ioo : ∀ t ∈ Set.Ioo 0 (2 * Real.pi), φ t ∈ Set.Ioo 0 (2 * Real.pi) := by
    intro t ht
    dsimp [φ]; rw [if_neg (ne_of_lt ht.2)]
    have hmem := arg_mem_Ico (h (γ t))
    refine ⟨lt_of_le_of_ne hmem.1 (Ne.symm fun h0 => ?_), hmem.2⟩
    have heq : h (γ t) = h (γ 0) := by rw [← γ_arg (h (γ t)), h0, hfix0]
    have := γ_injOn_Ico ⟨le_of_lt ht.1, ht.2⟩ ⟨le_rfl, by positivity⟩ (h.injective heq)
    linarith [ht.1]
  have hφ_Ico : ∀ t ∈ Set.Ico 0 (2 * Real.pi), φ t = arg (h (γ t)) := fun t ht =>
    if_neg (ne_of_lt ht.2)
  have hφInv_Ico : ∀ t ∈ Set.Ico 0 (2 * Real.pi), φInv t = arg (h.symm (γ t)) := fun t ht =>
    if_neg (ne_of_lt ht.2)
  have hφ_cont_Ioo : ContinuousOn φ (Set.Ioo 0 (2 * Real.pi)) := by
    have h1 : ContinuousOn (fun t => arg (h (γ t))) (Set.Ioo 0 (2 * Real.pi)) := by
      refine continuousOn_arg.comp (hK1.continuous.comp γ_continuous).continuousOn ?_
      intro t ht
      change h (γ t) ≠ γ 0
      intro h0
      have heq : h (γ t) = h (γ 0) := by rw [h0, hfix0]
      have := γ_injOn_Ico ⟨le_of_lt ht.1, ht.2⟩ ⟨le_rfl, by positivity⟩ (h.injective heq)
      linarith [ht.1]
    exact h1.congr fun t ht => hφ_Ico t ⟨le_of_lt ht.1, ht.2⟩
  have hφ_inj_Ioo : Set.InjOn φ (Set.Ioo 0 (2 * Real.pi)) := by
    intro s hs t ht heq
    rw [hφ_Ico s ⟨le_of_lt hs.1, hs.2⟩, hφ_Ico t ⟨le_of_lt ht.1, ht.2⟩] at heq
    have h1 : h (γ s) = h (γ t) := by rw [← γ_arg (h (γ s)), ← γ_arg (h (γ t)), heq]
    exact γ_injOn_Ico ⟨le_of_lt hs.1, hs.2⟩ ⟨le_of_lt ht.1, ht.2⟩ (h.injective h1)
  have hφ_strictMono_Ioo : StrictMonoOn φ (Set.Ioo 0 (2 * Real.pi)) := by
    rcases continuousOn_injOn_strictMono_or_strictAnti hφ_cont_Ioo hφ_inj_Ioo with hm | ha
    · exact hm
    · exfalso
      have hccw0 : 0 < ccw (γ 0) (γ (Real.pi / 2)) (γ Real.pi) :=
        ccw_γ_pos_of_lt le_rfl (by positivity) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
      have hccw1 := topStable_preserves_ccw htop _ _ _ hccw0
      rw [hfix0, ← γ_arg (h (γ (Real.pi / 2))), ← γ_arg (h (γ Real.pi))] at hccw1
      have hord := (ccw_γ_pos_iff ⟨le_rfl, by positivity⟩ (arg_mem_Ico _) (arg_mem_Ico _)).mp hccw1
      have hlt : arg (h (γ (Real.pi / 2))) < arg (h (γ Real.pi)) := by
        have hmem1 := arg_mem_Ico (h (γ (Real.pi / 2)))
        have hmem2 := arg_mem_Ico (h (γ Real.pi))
        rcases hord with ⟨_, h23⟩ | ⟨_, h31⟩ | ⟨h31, _⟩
        · exact h23
        · linarith [hmem2.1]
        · linarith [hmem2.1]
      have hp1 : Real.pi / 2 ∈ Set.Ioo 0 (2 * Real.pi) := ⟨by positivity, by linarith [Real.pi_pos]⟩
      have hp2 : Real.pi ∈ Set.Ioo 0 (2 * Real.pi) := ⟨Real.pi_pos, by linarith [Real.pi_pos]⟩
      have hanti := ha hp1 hp2 (by linarith [Real.pi_pos])
      rw [hφ_Ico _ ⟨le_of_lt hp1.1, hp1.2⟩, hφ_Ico _ ⟨le_of_lt hp2.1, hp2.2⟩] at hanti
      linarith
  have hφ_strictMono : StrictMonoOn φ (Set.Icc 0 (2 * Real.pi)) := by
    intro s hs t ht hst
    rcases eq_or_lt_of_le hs.1 with rfl | hs0
    · rw [hφ_0]
      rcases eq_or_lt_of_le ht.2 with rfl | ht2
      · rw [hφ_2pi]; positivity
      · exact (hφ_Ioo t ⟨hst, ht2⟩).1
    · rcases eq_or_lt_of_le ht.2 with rfl | ht2
      · rw [hφ_2pi]; exact (hφ_Ioo s ⟨hs0, hst⟩).2
      · exact hφ_strictMono_Ioo ⟨hs0, hst.trans ht2⟩ ⟨hs0.trans hst, ht2⟩ hst
  -- Surjectivity of `φ` onto `[0, 2π]` via `φInv`
  have hφ_left : ∀ t ∈ Set.Icc 0 (2 * Real.pi), φInv (φ t) = t := by
    intro t ht
    rcases eq_or_lt_of_le ht.2 with rfl | ht2
    · simp [φ, φInv]
    · have hmem : φ t ∈ Set.Ico 0 (2 * Real.pi) := by
        rw [hφ_Ico t ⟨ht.1, ht2⟩]; exact arg_mem_Ico _
      rw [hφInv_Ico _ hmem, hφ_Ico t ⟨ht.1, ht2⟩, γ_arg, Equiv.symm_apply_apply, arg_γ ⟨ht.1, ht2⟩]
  have hφ_right : ∀ y ∈ Set.Icc 0 (2 * Real.pi), φ (φInv y) = y := by
    intro y hy
    rcases eq_or_lt_of_le hy.2 with rfl | hy2
    · simp [φ, φInv]
    · have hmem : φInv y ∈ Set.Ico 0 (2 * Real.pi) := by
        rw [hφInv_Ico y ⟨hy.1, hy2⟩]; exact arg_mem_Ico _
      rw [hφ_Ico _ hmem, hφInv_Ico y ⟨hy.1, hy2⟩, γ_arg, Equiv.apply_symm_apply, arg_γ ⟨hy.1, hy2⟩]
  -- Continuity of `φ` at endpoints `0` and `2π` (from monotonicity + surjectivity!)
  have hφ_cont : ContinuousOn φ (Set.Icc 0 (2 * Real.pi)) := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · rw [Metric.continuousWithinAt_iff]
      intro ε hε
      let y := min ε Real.pi
      have hy_mem : y ∈ Set.Ioo 0 (2 * Real.pi) := ⟨lt_min hε Real.pi_pos, by linarith [min_le_right ε Real.pi, Real.pi_pos]⟩
      let x := φInv y
      have hx_mem : x ∈ Set.Icc 0 (2 * Real.pi) := by
        have hm := arg_mem_Ico (h.symm (γ y))
        rw [show x = arg (h.symm (γ y)) from hφInv_Ico y ⟨le_of_lt hy_mem.1, hy_mem.2⟩]
        exact ⟨hm.1, le_of_lt hm.2⟩
      have hx_pos : 0 < x := by
        rcases eq_or_lt_of_le hx_mem.1 with h0 | hpos
        · exfalso
          have : φ x = 0 := by rw [← h0, hφ_0]
          have : y = 0 := by rw [← hφ_right y ⟨le_of_lt hy_mem.1, le_of_lt hy_mem.2⟩, this]
          linarith [hy_mem.1]
        · exact hpos
      refine ⟨x, hx_pos, fun s hs hdist => ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1] at hdist
      have hφs_ge : 0 ≤ φ s := hφ_0 ▸ hφ_strictMono.monotoneOn ⟨le_rfl, by positivity⟩ hs hs.1
      have hφs_lt : φ s < y := by
        have := hφ_strictMono hs hx_mem hdist
        rwa [hφ_right y ⟨le_of_lt hy_mem.1, le_of_lt hy_mem.2⟩] at this
      rw [Real.dist_eq, hφ_0, sub_zero, abs_of_nonneg hφs_ge]
      exact lt_of_lt_of_le hφs_lt (min_le_left _ _)
    · rcases eq_or_lt_of_le ht.2 with rfl | ht2
      · rw [Metric.continuousWithinAt_iff]
        intro ε hε
        let y := max (2 * Real.pi - ε) Real.pi
        have hy_mem : y ∈ Set.Ioo 0 (2 * Real.pi) :=
          ⟨by linarith [le_max_right (2 * Real.pi - ε) Real.pi, Real.pi_pos],
           max_lt (by linarith) (by linarith [Real.pi_pos])⟩
        let x := φInv y
        have hx_mem : x ∈ Set.Icc 0 (2 * Real.pi) := by
          have hm := arg_mem_Ico (h.symm (γ y))
          rw [show x = arg (h.symm (γ y)) from hφInv_Ico y ⟨le_of_lt hy_mem.1, hy_mem.2⟩]
          exact ⟨hm.1, le_of_lt hm.2⟩
        have hx_lt : x < 2 * Real.pi := by
          rcases eq_or_lt_of_le hx_mem.2 with h2p | hlt
          · exfalso
            have : φ x = 2 * Real.pi := by rw [h2p, hφ_2pi]
            have : y = 2 * Real.pi := by rw [← hφ_right y ⟨le_of_lt hy_mem.1, le_of_lt hy_mem.2⟩, this]
            linarith [hy_mem.2]
          · exact hlt
        refine ⟨2 * Real.pi - x, by linarith, fun s hs hdist => ?_⟩
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hs.2)] at hdist
        have hφs_le : φ s ≤ 2 * Real.pi := hφ_2pi ▸ hφ_strictMono.monotoneOn hs ⟨by positivity, le_rfl⟩ hs.2
        have hφs_gt : y < φ s := by
          have := hφ_strictMono hx_mem hs (by linarith)
          rwa [hφ_right y ⟨le_of_lt hy_mem.1, le_of_lt hy_mem.2⟩] at this
        rw [Real.dist_eq, hφ_2pi, abs_of_nonpos (sub_nonpos.mpr hφs_le)]
        linarith [le_max_left (2 * Real.pi - ε) Real.pi]
      · exact (hφ_cont_Ioo.continuousAt (isOpen_Ioo.mem_nhds ⟨ht0, ht2⟩)).continuousWithinAt
  -- Uniform continuity + telescoping proves `φ` and `φInv` are `(π * K / 2)`-Lipschitz on `[0, 2π]`!
  have hγ_φ : ∀ s ∈ Set.Icc 0 (2 * Real.pi), γ (φ s) = h (γ s) := fun s hs => by
    rcases eq_or_lt_of_le hs.2 with rfl | hs2
    · rw [hφ_2pi, show γ (2 * Real.pi) = γ 0 from by simpa using γ_add_two_pi 0, hfix0]
    · rw [hφ_Ico s ⟨hs.1, hs2⟩, γ_arg]
  have hφ_lip : ∀ x ∈ Set.Icc 0 (2 * Real.pi), ∀ y ∈ Set.Icc 0 (2 * Real.pi),
      |φ x - φ y| ≤ (Real.pi / 2 * (K : ℝ)) * |x - y| :=
    interval_lip_of_circle_lip hK1 hφ_strictMono.monotoneOn hφ_cont hφ_0 hφ_2pi hγ_φ
  have hφInv_strictMono : StrictMonoOn φInv (Set.Icc 0 (2 * Real.pi)) := by
    intro a ha b hb hab
    by_contra hnot
    have hle : φInv b ≤ φInv a := not_lt.mp hnot
    have hma : φInv a ∈ Set.Icc 0 (2 * Real.pi) := by
      rcases eq_or_lt_of_le ha.2 with rfl | ha2
      · simp [φInv, Real.pi_pos.le]
      · rw [hφInv_Ico a ⟨ha.1, ha2⟩]; have hm := arg_mem_Ico (h.symm (γ a)); exact ⟨hm.1, le_of_lt hm.2⟩
    have hmb : φInv b ∈ Set.Icc 0 (2 * Real.pi) := by
      rcases eq_or_lt_of_le hb.2 with rfl | hb2
      · simp [φInv, Real.pi_pos.le]
      · rw [hφInv_Ico b ⟨hb.1, hb2⟩]; have hm := arg_mem_Ico (h.symm (γ b)); exact ⟨hm.1, le_of_lt hm.2⟩
    have := hφ_strictMono.monotoneOn hmb hma hle
    rw [hφ_right a ha, hφ_right b hb] at this
    linarith
  have hφInv_cont : ContinuousOn φInv (Set.Icc 0 (2 * Real.pi)) := by
    have hbij : Set.BijOn φ (Set.Icc 0 (2 * Real.pi)) (Set.Icc 0 (2 * Real.pi)) := by
      refine ⟨fun t ht => ⟨hφ_0 ▸ hφ_strictMono.monotoneOn ⟨le_rfl, by positivity⟩ ht ht.1,
              hφ_2pi ▸ hφ_strictMono.monotoneOn ht ⟨by positivity, le_rfl⟩ ht.2⟩,
              hφ_strictMono.injOn, fun y hy => ?_⟩
      have hmy : φInv y ∈ Set.Icc 0 (2 * Real.pi) := by
        rcases eq_or_lt_of_le hy.2 with rfl | hy2
        · simp [φInv, Real.pi_pos.le]
        · rw [hφInv_Ico y ⟨hy.1, hy2⟩]; have hm := arg_mem_Ico (h.symm (γ y)); exact ⟨hm.1, le_of_lt hm.2⟩
      exact ⟨φInv y, hmy, hφ_right y hy⟩
    let e : Set.Icc (0 : ℝ) (2 * Real.pi) ≃ₜ Set.Icc (0 : ℝ) (2 * Real.pi) :=
      Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective
        (fun x : Set.Icc (0 : ℝ) (2 * Real.pi) => (⟨φ x.1, hbij.mapsTo x.2⟩ : Set.Icc (0 : ℝ) (2 * Real.pi)))
        ⟨fun x y hxy => Subtype.ext (hbij.injOn x.2 y.2 (congr_arg Subtype.val hxy)),
         fun y => by rcases hbij.surjOn y.2 with ⟨x, hx, hxy⟩; exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩⟩)
        (hφ_cont.domRestrict.subtype_mk _)
    have he_symm : ∀ y : Set.Icc (0 : ℝ) (2 * Real.pi), (e.symm y).1 = φInv y.1 := fun y => by
      have h1 : φ (e.symm y).1 = y.1 := congr_arg Subtype.val (e.apply_symm_apply y)
      rw [← hφ_left (e.symm y).1 (e.symm y).2, h1]
    rw [continuousOn_iff_continuous_domRestrict]
    have hc : Continuous (fun y : Set.Icc (0 : ℝ) (2 * Real.pi) => (e.symm y).1) :=
      continuous_subtype_val.comp e.symm.continuous
    exact hc.congr he_symm
  have hφInv_0 : φInv 0 = 0 := by
    conv_lhs => rw [← hφ_0]
    exact hφ_left 0 ⟨le_rfl, by positivity⟩
  have hφInv_2pi : φInv (2 * Real.pi) = 2 * Real.pi := by simp [φInv]
  have hγ_inv : ∀ s ∈ Set.Icc 0 (2 * Real.pi), γ (φInv s) = h.symm (γ s) := fun s hs => by
    rcases eq_or_lt_of_le hs.2 with rfl | hs2
    · rw [hφInv_2pi, show γ (2 * Real.pi) = γ 0 from by simpa using γ_add_two_pi 0, hfix0_symm]
    · rw [hφInv_Ico s ⟨hs.1, hs2⟩, γ_arg]
  have hφInv_lip : ∀ x ∈ Set.Icc 0 (2 * Real.pi), ∀ y ∈ Set.Icc 0 (2 * Real.pi),
      |φInv x - φInv y| ≤ (Real.pi / 2 * (K : ℝ)) * |x - y| :=
    interval_lip_of_circle_lip hK2 hφInv_strictMono.monotoneOn hφInv_cont hφInv_0 hφInv_2pi hγ_inv
  -- Pick `δ ∈ (0, π/2)` with `φ δ < π/2`!
  have hδ_exists : ∃ δ : ℝ, 0 < δ ∧ δ < Real.pi / 2 ∧ φ δ < Real.pi / 2 := by
    have hc0 := Metric.continuousWithinAt_iff.mp (hφ_cont 0 ⟨le_rfl, by positivity⟩)
      (Real.pi / 2) (by positivity)
    obtain ⟨r, hr_pos, hr⟩ := hc0
    let δ : ℝ := min (r / 2) (Real.pi / 4)
    have hδ0 : 0 < δ := lt_min (by linarith) (by positivity)
    have hδ1 : δ < Real.pi / 2 := lt_of_le_of_lt (min_le_right _ _) (by linarith [Real.pi_pos])
    have hδ_mem : δ ∈ Set.Icc 0 (2 * Real.pi) := ⟨le_of_lt hδ0, by linarith [Real.pi_pos]⟩
    have hdist : dist δ 0 < r := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hδ0]; linarith [min_le_left (r / 2) (Real.pi / 4)]
    have hφδ := hr hδ_mem hdist
    rw [Real.dist_eq, hφ_0, sub_zero, abs_of_pos (hφ_Ioo δ ⟨hδ0, by linarith [Real.pi_pos]⟩).1] at hφδ
    exact ⟨δ, hδ0, hδ1, hφδ⟩
  obtain ⟨δ, hδ0, hδ1, hφδ1⟩ := hδ_exists
  have hφδ0 : 0 < φ δ := (hφ_Ioo δ ⟨hδ0, by linarith [Real.pi_pos]⟩).1
  let s : ℝ := (Real.pi - φ δ) / (Real.pi - δ)
  have hs_pos : 0 < s := div_pos (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  -- Define `ψ` matching `φ` on `[0, δ]`, linear on `[δ, π]`, and `id` on `[π, 2π]`, with explicit inverse `ψInv`!
  let ψ : ℝ → ℝ := fun t =>
    if t ≤ δ then φ t
    else if t ≤ Real.pi then φ δ + s * (t - δ)
    else t
  let ψInv : ℝ → ℝ := fun y =>
    if y ≤ φ δ then φInv y
    else if y ≤ Real.pi then δ + (y - φ δ) / s
    else y
  have hψ_p1 : ∀ t ∈ Set.Icc 0 δ, ψ t = φ t := fun t ht => if_pos ht.2
  have hψ_p2 : ∀ t ∈ Set.Icc δ Real.pi, ψ t = φ δ + s * (t - δ) := by
    intro t ht; dsimp [ψ]; split_ifs with h1 h2
    · have : t = δ := le_antisymm h1 ht.1; subst this; ring
    · rfl
    · exact (h2 ht.2).elim
  have hψ_p3 : ∀ t ∈ Set.Icc Real.pi (2 * Real.pi), ψ t = t := by
    intro t ht; dsimp [ψ]; split_ifs with h1 h2
    · linarith [ht.1]
    · have : t = Real.pi := le_antisymm h2 ht.1; subst this
      dsimp [s]; rw [div_mul_cancel₀ _ (by linarith [Real.pi_pos] : Real.pi - δ ≠ 0)]; ring
    · rfl
  have hψInv_p1 : ∀ y ∈ Set.Icc 0 (φ δ), ψInv y = φInv y := fun y hy => if_pos hy.2
  have hψInv_p2 : ∀ y ∈ Set.Icc (φ δ) Real.pi, ψInv y = δ + (y - φ δ) / s := by
    intro y hy; dsimp [ψInv]; split_ifs with h1 h2
    · have : y = φ δ := le_antisymm h1 hy.1; subst this
      rw [hφ_left δ ⟨le_of_lt hδ0, by linarith [Real.pi_pos]⟩]; ring
    · rfl
    · exact (h2 hy.2).elim
  have hs_div : (Real.pi - φ δ) / s = Real.pi - δ := by
    dsimp [s]
    have h1 : Real.pi - φ δ ≠ 0 := by linarith [Real.pi_pos]
    have h2 : Real.pi - δ ≠ 0 := by linarith [Real.pi_pos]
    field_simp [h1, h2]
  have hψInv_p3 : ∀ y ∈ Set.Icc Real.pi (2 * Real.pi), ψInv y = y := by
    intro y hy; dsimp [ψInv]; split_ifs with h1 h2
    · linarith [hy.1]
    · have : y = Real.pi := le_antisymm h2 hy.1; subst this
      rw [hs_div]; ring
    · rfl
  have hψ_0 : ψ 0 = 0 := by rw [hψ_p1 0 ⟨le_rfl, le_of_lt hδ0⟩, hφ_0]
  have hψ_2pi : ψ (2 * Real.pi) = 2 * Real.pi := hψ_p3 _ ⟨by linarith [Real.pi_pos], le_rfl⟩
  have hψInv_0 : ψInv 0 = 0 := by
    rw [hψInv_p1 0 ⟨le_rfl, le_of_lt hφδ0⟩]
    conv_lhs => rw [← hφ_0]
    exact hφ_left 0 ⟨le_rfl, by positivity⟩
  have hψInv_2pi : ψInv (2 * Real.pi) = 2 * Real.pi := hψInv_p3 _ ⟨by linarith [Real.pi_pos], le_rfl⟩
  have hψ_mono : MonotoneOn ψ (Set.Icc 0 (2 * Real.pi)) := by
    apply mono_glue_2 (b := Real.pi)
    · apply mono_glue_2 (b := δ)
      · intro x hx y hy hxy
        rw [hψ_p1 x hx, hψ_p1 y hy]
        exact hφ_strictMono.monotoneOn ⟨hx.1, by linarith [hx.2, Real.pi_pos]⟩
          ⟨hy.1, by linarith [hy.2, Real.pi_pos]⟩ hxy
      · intro x hx y hy hxy; rw [hψ_p2 x hx, hψ_p2 y hy]; nlinarith
    · intro x hx y hy hxy; rw [hψ_p3 x hx, hψ_p3 y hy]; exact hxy
  have hψInv_mono : MonotoneOn ψInv (Set.Icc 0 (2 * Real.pi)) := by
    apply mono_glue_2 (b := Real.pi)
    · apply mono_glue_2 (b := φ δ)
      · intro x hx y hy hxy
        rw [hψInv_p1 x hx, hψInv_p1 y hy]
        exact hφInv_strictMono.monotoneOn ⟨hx.1, by linarith [hx.2, Real.pi_pos]⟩
          ⟨hy.1, by linarith [hy.2, Real.pi_pos]⟩ hxy
      · intro x hx y hy hxy; rw [hψInv_p2 x hx, hψInv_p2 y hy]
        have := div_le_div_of_nonneg_right (by linarith : x - φ δ ≤ y - φ δ) hs_pos.le
        linarith
    · intro x hx y hy hxy; rw [hψInv_p3 x hx, hψInv_p3 y hy]; exact hxy
  let L0 : ℝ := max (Real.pi / 2 * (K : ℝ)) (max s (max (s⁻¹) 1))
  have hL0_nn : 0 ≤ L0 := le_trans zero_le_one ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hL0_K : Real.pi / 2 * (K : ℝ) ≤ L0 := le_max_left _ _
  have hL0_s : s ≤ L0 := (le_max_left _ _).trans (le_max_right _ _)
  have hL0_sinv : s⁻¹ ≤ L0 := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hL0_1 : 1 ≤ L0 := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hψ_lip : ∀ x ∈ Set.Icc 0 (2 * Real.pi), ∀ y ∈ Set.Icc 0 (2 * Real.pi),
      |ψ x - ψ y| ≤ L0 * |x - y| := by
    apply glue_lip_2 (b := Real.pi) (by positivity) (by linarith [Real.pi_pos])
    · apply glue_lip_2 (b := δ) (le_of_lt hδ0) (by linarith [Real.pi_pos])
      · intro x hx y hy
        rw [hψ_p1 x hx, hψ_p1 y hy]
        exact (hφ_lip x ⟨hx.1, by linarith [hx.2, Real.pi_pos]⟩ y ⟨hy.1, by linarith [hy.2, Real.pi_pos]⟩).trans
          (mul_le_mul_of_nonneg_right hL0_K (abs_nonneg _))
      · intro x hx y hy
        rw [hψ_p2 x hx, hψ_p2 y hy]
        have : φ δ + s * (x - δ) - (φ δ + s * (y - δ)) = s * (x - y) := by ring
        rw [this, abs_mul, abs_of_pos hs_pos]
        exact mul_le_mul_of_nonneg_right hL0_s (abs_nonneg _)
    · intro x hx y hy
      rw [hψ_p3 x hx, hψ_p3 y hy]
      nlinarith [abs_nonneg (x - y)]
  have hψInv_lip : ∀ x ∈ Set.Icc 0 (2 * Real.pi), ∀ y ∈ Set.Icc 0 (2 * Real.pi),
      |ψInv x - ψInv y| ≤ L0 * |x - y| := by
    apply glue_lip_2 (b := Real.pi) (by positivity) (by linarith [Real.pi_pos])
    · apply glue_lip_2 (b := φ δ) (le_of_lt hφδ0) (by linarith [Real.pi_pos])
      · intro x hx y hy
        rw [hψInv_p1 x hx, hψInv_p1 y hy]
        exact (hφInv_lip x ⟨hx.1, by linarith [hx.2, Real.pi_pos]⟩ y ⟨hy.1, by linarith [hy.2, Real.pi_pos]⟩).trans
          (mul_le_mul_of_nonneg_right hL0_K (abs_nonneg _))
      · intro x hx y hy
        rw [hψInv_p2 x hx, hψInv_p2 y hy]
        have : δ + (x - φ δ) / s - (δ + (y - φ δ) / s) = s⁻¹ * (x - y) := by ring
        rw [this, abs_mul, abs_of_pos (inv_pos.mpr hs_pos)]
        exact mul_le_mul_of_nonneg_right hL0_sinv (abs_nonneg _)
    · intro x hx y hy
      rw [hψInv_p3 x hx, hψInv_p3 y hy]
      nlinarith [abs_nonneg (x - y)]
  -- Bijection on `[0, 2π)`
  have hψ_mem : ∀ t ∈ Set.Ico 0 (2 * Real.pi), ψ t ∈ Set.Ico 0 (2 * Real.pi) := by
    intro t ht
    refine ⟨hψ_0 ▸ hψ_mono ⟨le_rfl, by positivity⟩ ⟨ht.1, le_of_lt ht.2⟩ ht.1, ?_⟩
    by_cases h1 : t ≤ δ
    · rw [hψ_p1 t ⟨ht.1, h1⟩]
      have : φ t ≤ φ δ := hφ_strictMono.monotoneOn ⟨ht.1, by linarith [Real.pi_pos]⟩
        ⟨le_of_lt hδ0, by linarith [Real.pi_pos]⟩ h1
      linarith [Real.pi_pos]
    · by_cases h2 : t ≤ Real.pi
      · rw [hψ_p2 t ⟨by linarith, h2⟩]
        have hle : φ δ + s * (t - δ) ≤ φ δ + s * (Real.pi - δ) := by nlinarith
        have hval : φ δ + s * (Real.pi - δ) = Real.pi := by
          dsimp [s]; rw [div_mul_cancel₀ _ (by linarith [Real.pi_pos] : Real.pi - δ ≠ 0)]; ring
        linarith [Real.pi_pos]
      · rw [hψ_p3 t ⟨by linarith, le_of_lt ht.2⟩]; exact ht.2
  have hψInv_mem : ∀ y ∈ Set.Ico 0 (2 * Real.pi), ψInv y ∈ Set.Ico 0 (2 * Real.pi) := by
    intro y hy
    refine ⟨hψInv_0 ▸ hψInv_mono ⟨le_rfl, by positivity⟩ ⟨hy.1, le_of_lt hy.2⟩ hy.1, ?_⟩
    by_cases h1 : y ≤ φ δ
    · rw [hψInv_p1 y ⟨hy.1, h1⟩]
      have : φInv y ≤ φInv (φ δ) := hφInv_strictMono.monotoneOn ⟨hy.1, by linarith [Real.pi_pos]⟩
        ⟨le_of_lt hφδ0, by linarith [Real.pi_pos]⟩ h1
      rw [hφ_left δ ⟨le_of_lt hδ0, by linarith [Real.pi_pos]⟩] at this
      linarith [Real.pi_pos]
    · by_cases h2 : y ≤ Real.pi
      · rw [hψInv_p2 y ⟨by linarith, h2⟩]
        have hle : (y - φ δ) / s ≤ (Real.pi - φ δ) / s :=
          div_le_div_of_nonneg_right (by linarith) hs_pos.le
        have hval : (Real.pi - φ δ) / s = Real.pi - δ := hs_div
        linarith [Real.pi_pos]
      · rw [hψInv_p3 y ⟨by linarith, le_of_lt hy.2⟩]; exact hy.2
  have hψ_left : ∀ t ∈ Set.Ico 0 (2 * Real.pi), ψInv (ψ t) = t := by
    intro t ht
    by_cases h1 : t ≤ δ
    · have hψt := hψ_p1 t ⟨ht.1, h1⟩
      have hlo : 0 ≤ ψ t := hψ_0 ▸ hψ_mono ⟨le_rfl, by positivity⟩ ⟨ht.1, le_of_lt ht.2⟩ ht.1
      have hhi : ψ t ≤ φ δ := by
        rw [hψt]; exact hφ_strictMono.monotoneOn ⟨ht.1, by linarith [Real.pi_pos]⟩
          ⟨le_of_lt hδ0, by linarith [Real.pi_pos]⟩ h1
      rw [hψInv_p1 _ ⟨hlo, hhi⟩, hψt, hφ_left t ⟨ht.1, le_of_lt ht.2⟩]
    · by_cases h2 : t ≤ Real.pi
      · have hψt := hψ_p2 t ⟨by linarith, h2⟩
        have hlo : φ δ ≤ ψ t := by rw [hψt]; nlinarith
        have hhi : ψ t ≤ Real.pi := by
          rw [hψt]
          have hval : φ δ + s * (Real.pi - δ) = Real.pi := by
            dsimp [s]; rw [div_mul_cancel₀ _ (by linarith [Real.pi_pos] : Real.pi - δ ≠ 0)]; ring
          nlinarith
        rw [hψInv_p2 _ ⟨hlo, hhi⟩, hψt]
        have : φ δ + s * (t - δ) - φ δ = s * (t - δ) := by ring
        rw [this, mul_div_cancel_left₀ _ hs_pos.ne']; ring
      · have hψt := hψ_p3 t ⟨by linarith, le_of_lt ht.2⟩
        rw [hψt, hψInv_p3 t ⟨by linarith, le_of_lt ht.2⟩]
  have hψ_right : ∀ y ∈ Set.Ico 0 (2 * Real.pi), ψ (ψInv y) = y := by
    intro y hy
    by_cases h1 : y ≤ φ δ
    · have hψy := hψInv_p1 y ⟨hy.1, h1⟩
      have hlo : 0 ≤ ψInv y := hψInv_0 ▸ hψInv_mono ⟨le_rfl, by positivity⟩ ⟨hy.1, le_of_lt hy.2⟩ hy.1
      have hhi : ψInv y ≤ δ := by
        rw [hψy]
        have := hφInv_strictMono.monotoneOn ⟨hy.1, by linarith [Real.pi_pos]⟩
          ⟨le_of_lt hφδ0, by linarith [Real.pi_pos]⟩ h1
        rwa [hφ_left δ ⟨le_of_lt hδ0, by linarith [Real.pi_pos]⟩] at this
      rw [hψ_p1 _ ⟨hlo, hhi⟩, hψy, hφ_right y ⟨hy.1, le_of_lt hy.2⟩]
    · by_cases h2 : y ≤ Real.pi
      · have hψy := hψInv_p2 y ⟨by linarith, h2⟩
        have hlo : δ ≤ ψInv y := by rw [hψy]; linarith [div_nonneg (by linarith : 0 ≤ y - φ δ) hs_pos.le]
        have hhi : ψInv y ≤ Real.pi := by
          rw [hψy]
          have hle : (y - φ δ) / s ≤ (Real.pi - φ δ) / s :=
            div_le_div_of_nonneg_right (by linarith) hs_pos.le
          have hval : (Real.pi - φ δ) / s = Real.pi - δ := hs_div
          linarith
        rw [hψ_p2 _ ⟨hlo, hhi⟩, hψy]
        have : δ + (y - φ δ) / s - δ = (y - φ δ) / s := by ring
        rw [this, mul_div_cancel₀ _ hs_pos.ne']; ring
      · have hψy := hψInv_p3 y ⟨by linarith, le_of_lt hy.2⟩
        rw [hψy, hψ_p3 y ⟨by linarith, le_of_lt hy.2⟩]
  -- Assemble `g := permOfInterval ψ ψInv` and factor `h = g * (g⁻¹ * h)`!
  let g := permOfInterval ψ ψInv hψ_mem hψInv_mem hψ_left hψ_right
  have hg_lip : IsBiLipschitz g :=
    ⟨piDiv2 * ⟨L0, hL0_nn⟩,
     lipschitz_of_interval (L := ⟨L0, hL0_nn⟩) hψ_mono hψ_0 hψ_2pi hψ_lip,
     lipschitz_of_interval (L := ⟨L0, hL0_nn⟩) hψInv_mono hψInv_0 hψInv_2pi hψInv_lip⟩
  have hg_fix : FixesOpen g := by
    refine ⟨γ '' Set.Ioo Real.pi (2 * Real.pi), isOpen_γ_Ioo (by positivity) le_rfl,
      ⟨γ (3 * Real.pi / 2), ⟨3 * Real.pi / 2, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, rfl⟩⟩, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    change γ (ψ (arg (γ t))) = γ t
    rw [arg_γ ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩, hψ_p3 t ⟨le_of_lt ht.1, le_of_lt ht.2⟩]
  have h2_lip : IsBiLipschitz (g⁻¹ * h) :=
    isBiLipschitz_mul (isBiLipschitz_inv hg_lip) ⟨K, hK1, hK2⟩
  have h2_fix : FixesOpen (g⁻¹ * h) := by
    refine ⟨γ '' Set.Ioo 0 δ, isOpen_γ_Ioo le_rfl (by linarith [Real.pi_pos]),
      ⟨γ (δ / 2), ⟨δ / 2, ⟨by linarith, by linarith⟩, rfl⟩⟩, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    change g.symm (h (γ t)) = γ t
    rw [Equiv.symm_apply_eq]
    change h (γ t) = γ (ψ (arg (γ t)))
    have ht_ico : t ∈ Set.Ico 0 (2 * Real.pi) := ⟨le_of_lt ht.1, by linarith [ht.2, Real.pi_pos]⟩
    rw [arg_γ ht_ico, hψ_p1 t ⟨le_of_lt ht.1, le_of_lt ht.2⟩, hφ_Ico t ht_ico, γ_arg]
  have hfact : g * (g⁻¹ * h) = h := by group
  rw [← hfact]
  exact lipStable_mul (lipStable_single hg_lip hg_fix) (lipStable_single h2_lip h2_fix)

/-! ### Part 7: Main Theorem (`OMA.R_mo_462318_R1.H1`) -/

private theorem mo_462318_R1_H1 : OMA.R_mo_462318_R1.H1 := by
  intro f hlip htop
  let θ : ℝ := -arg (f (γ 0))
  let R := rot θ
  let h : Equiv.Perm (Sph 1) := R * f
  have hR_lip : LipStable R := rot_lipStable θ
  have hh_lip : IsBiLipschitz h := isBiLipschitz_mul (rot_isBiLipschitz θ) hlip
  have hh_top : TopStable h := topStable_mul (topStable_of_lipStable hR_lip) htop
  have hh_fix0 : h (γ 0) = γ 0 := by
    let a := arg (f (γ 0))
    have hf0 : f (γ 0) = γ a := (γ_arg (f (γ 0))).symm
    change rot (-a) (f (γ 0)) = γ 0
    rw [hf0, rot_γ, add_neg_cancel]
  have hh_stable : LipStable h := fix0_biLip_lipStable hh_lip hh_top hh_fix0
  have hfact : R⁻¹ * h = f := by dsimp [h]; group
  rw [← hfact]
  exact lipStable_mul (lipStable_inv hR_lip) hh_stable

end MO462318H1




-- Step mo-462318.R1.H2: hypothesis H2 of reduction mo-462318.R1
-- Credit: @ordinarybob

/-!
# Rademacher differentiability and orientation preservation for bi-Lipschitz stable maps

We prove `OMA.R_mo_462318_R1.H2`: for `n ≥ 2`, every globally bi-Lipschitz `TopStable`
permutation `F` of `EuclideanSpace ℝ (Fin n)` is Fréchet differentiable at some point `p`
with invertible derivative `L` satisfying `0 < LinearMap.det L.toLinearMap`.

Architecture of the proof:
1. Conjugate `F` to `Euc n := Fin n → ℝ` via the continuous linear equivalence `WithLp.linearEquiv`.
2. Use Rademacher's theorem (`LipschitzWith.ae_differentiableAt`) and bi-Lipschitz null-set
   preservation (`hausdorffMeasure_pi_real` + `LipschitzWith.hausdorffMeasure_image_le`) to find
   a point `p` where both `f` and `f.symm` are differentiable, giving an invertible derivative `L`.
3. Build a self-contained analytic Brouwer degree `HasGlobalDeg` for homeomorphisms of `Euc n`:
   - Piola identity, divergence theorem, and smooth linear homotopy invariance of
     `approxDeg 0 R F φ = ∫_{B(0, R)} φ(F x) det(DF(x)) dx`;
   - Affine-isotopy invariance for translated/rescaled bumps and a Fubini-convolution identity
     `approxDeg 0 R F ψ = (∫ ψ) * approxDeg 0 R F φ₀` avoiding any Poincaré lemma;
   - Multiplicativity `deg(g ∘ f) = deg(g) * deg(f)`, `deg(g) = 1` for `FixesOpen g`, hence
     `deg(f) = 1` for `TopStable f`, and `deg(L) = sign(det L)` for invertible linear maps `L`.
4. Rescaling `f_r(x) = r⁻¹ • (f(p + r • x) - f(p))` preserves global degree `1` and converges
   uniformly to `L` on a large ball (with uniform bi-Lipschitz lower bound `‖f_r x‖ ≥ ‖x‖ / K`),
   forcing `sign(det L) = 1`, hence `0 < det L`.
-/

namespace OMA.Proof_mo_462318_R1_H2

open OMA.S_mo_462318
open MeasureTheory Set Metric Filter Topology
open scoped BigOperators ContDiff ENNReal NNReal

noncomputable section

private abbrev Euc (n : ℕ) := Fin n → ℝ

/- Section 1: Partial derivatives, Jacobians, Jacobi formula, Piola identity, divergence theorem -/

private def pderiv {n : ℕ} (i : Fin n) (f : Euc n → ℝ) (x : Euc n) : ℝ :=
  fderiv ℝ f x (Pi.single i 1)

private def jac {n : ℕ} (F : Euc n → Euc n) (x : Euc n) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => pderiv j (fun y => F y i) x

private lemma vec_eq_sum_single {n : ℕ} (v : Euc n) :
    v = ∑ j : Fin n, v j • Pi.single j (1 : ℝ) := by
  ext k
  simp [Finset.sum_apply, Pi.single_apply]

private lemma fderiv_apply_eq_sum_pderiv {n : ℕ} {f : Euc n → ℝ} {x : Euc n} (v : Euc n) :
    fderiv ℝ f x v = ∑ j : Fin n, v j * pderiv j f x := by
  conv_lhs => rw [vec_eq_sum_single v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, smul_eq_mul, pderiv]

private lemma pderiv_const {n : ℕ} (i : Fin n) (c : ℝ) (x : Euc n) :
    pderiv i (fun _ => c) x = 0 := by
  simp [pderiv]

private lemma pderiv_coord {n : ℕ} (i j : Fin n) (x : Euc n) :
    pderiv j (fun y : Euc n => y i) x = if i = j then 1 else 0 := by
  have h : HasFDerivAt (fun y : Euc n => y i)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).hasFDerivAt
  rw [pderiv, h.fderiv]
  simp [Pi.single_apply]

private lemma pderiv_add {n : ℕ} (i : Fin n) {f g : Euc n → ℝ} {x : Euc n}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    pderiv i (fun y => f y + g y) x = pderiv i f x + pderiv i g x := by
  have h : HasFDerivAt (fun y => f y + g y) (fderiv ℝ f x + fderiv ℝ g x) x :=
    hf.hasFDerivAt.add hg.hasFDerivAt
  rw [pderiv, h.fderiv]
  simp [pderiv]

private lemma pderiv_sub {n : ℕ} (i : Fin n) {f g : Euc n → ℝ} {x : Euc n}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    pderiv i (fun y => f y - g y) x = pderiv i f x - pderiv i g x := by
  have h : HasFDerivAt (fun y => f y - g y) (fderiv ℝ f x - fderiv ℝ g x) x :=
    hf.hasFDerivAt.sub hg.hasFDerivAt
  rw [pderiv, h.fderiv]
  simp [pderiv]

private lemma pderiv_const_mul {n : ℕ} (i : Fin n) (c : ℝ) {f : Euc n → ℝ} {x : Euc n}
    (hf : DifferentiableAt ℝ f x) :
    pderiv i (fun y => c * f y) x = c * pderiv i f x := by
  have h : HasFDerivAt (fun y => c * f y) (c • fderiv ℝ f x) x :=
    hf.hasFDerivAt.const_mul c
  rw [pderiv, h.fderiv]
  simp [pderiv]

private lemma pderiv_mul {n : ℕ} (i : Fin n) {f g : Euc n → ℝ} {x : Euc n}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    pderiv i (fun y => f y * g y) x = pderiv i f x * g x + f x * pderiv i g x := by
  have h : HasFDerivAt (fun y => f y * g y) (f x • fderiv ℝ g x + g x • fderiv ℝ f x) x :=
    hf.hasFDerivAt.mul hg.hasFDerivAt
  rw [pderiv, h.fderiv]
  simp [pderiv]
  ring

private lemma differentiableAt_finset_prod {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → Euc n → ℝ) {x : Euc n} (hf : ∀ a ∈ s, DifferentiableAt ℝ (f a) x) :
    DifferentiableAt ℝ (fun y => ∏ a ∈ s, f a y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [differentiableAt_const]
  | @insert a s ha ih =>
    have heq : (fun y => ∏ b ∈ insert a s, f b y) = fun y => f a y * ∏ b ∈ s, f b y := by
      funext y; exact Finset.prod_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

private lemma pderiv_sum {n : ℕ} {ι : Type*} (s : Finset ι) (i : Fin n)
    (f : ι → Euc n → ℝ) {x : Euc n}
    (hf : ∀ a ∈ s, DifferentiableAt ℝ (f a) x) :
    pderiv i (fun y => ∑ a ∈ s, f a y) x = ∑ a ∈ s, pderiv i (f a) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [pderiv_const]
  | @insert a s ha ih =>
    have hfa : DifferentiableAt ℝ (f a) x := hf a (Finset.mem_insert_self a s)
    have hfs : DifferentiableAt ℝ (fun y => ∑ b ∈ s, f b y) x :=
      DifferentiableAt.fun_sum fun b hb => hf b (Finset.mem_insert_of_mem hb)
    have heq : (fun y => ∑ b ∈ insert a s, f b y) = fun y => f a y + ∑ b ∈ s, f b y := by
      funext y; exact Finset.sum_insert ha
    rw [heq, pderiv_add i hfa hfs, Finset.sum_insert ha,
      ih (fun b hb => hf b (Finset.mem_insert_of_mem hb))]

private lemma pderiv_prod {n : ℕ} {ι : Type*} [DecidableEq ι] (s : Finset ι) (i : Fin n)
    (f : ι → Euc n → ℝ) {x : Euc n}
    (hf : ∀ a ∈ s, DifferentiableAt ℝ (f a) x) :
    pderiv i (fun y => ∏ a ∈ s, f a y) x =
      ∑ a ∈ s, (∏ b ∈ s.erase a, f b x) * pderiv i (f a) x := by
  induction s using Finset.induction_on with
  | empty => simp [pderiv_const]
  | @insert a s ha ih =>
    have hfa : DifferentiableAt ℝ (f a) x := hf a (Finset.mem_insert_self a s)
    have hfs : DifferentiableAt ℝ (fun y => ∏ b ∈ s, f b y) x :=
      differentiableAt_finset_prod s f fun b hb => hf b (Finset.mem_insert_of_mem hb)
    have heq : (fun y => ∏ b ∈ insert a s, f b y) = fun y => f a y * ∏ b ∈ s, f b y := by
      funext y; exact Finset.prod_insert ha
    rw [heq, pderiv_mul i hfa hfs, ih (fun b hb => hf b (Finset.mem_insert_of_mem hb))]
    rw [Finset.sum_insert ha, Finset.erase_insert ha, Finset.mul_sum]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun b hb => ?_
      have hba : b ≠ a := fun h => ha (h ▸ hb)
      rw [Finset.erase_insert_of_ne hba.symm, Finset.prod_insert (by simp [ha])]
      ring

private lemma differentiableAt_pi_apply {n : ℕ} {F : Euc n → Euc n} {x : Euc n}
    (hF : DifferentiableAt ℝ F x) (k : Fin n) :
    DifferentiableAt ℝ (fun y => F y k) x :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) k).differentiableAt.comp x hF

private lemma fderiv_comp_single_apply {n : ℕ} {F : Euc n → Euc n} {x : Euc n}
    (hF : DifferentiableAt ℝ F x) (j k : Fin n) :
    (fderiv ℝ F x (Pi.single j 1)) k = jac F x k j := by
  have h1 : HasFDerivAt (fun y => F y k)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) k).comp (fderiv ℝ F x)) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) k).hasFDerivAt.comp x
      hF.hasFDerivAt
  rw [jac, pderiv, h1.fderiv]
  rfl

private lemma pderiv_comp {n : ℕ} (j : Fin n) {g : Euc n → ℝ} {F : Euc n → Euc n} {x : Euc n}
    (hg : DifferentiableAt ℝ g (F x)) (hF : DifferentiableAt ℝ F x) :
    pderiv j (fun y => g (F y)) x = ∑ k : Fin n, pderiv k g (F x) * jac F x k j := by
  change fderiv ℝ (g ∘ F) x (Pi.single j 1) = _
  rw [fderiv_comp x hg hF, ContinuousLinearMap.comp_apply, fderiv_apply_eq_sum_pderiv]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [fderiv_comp_single_apply hF j k, mul_comm]

private lemma jac_comp {n : ℕ} {G F : Euc n → Euc n} {x : Euc n}
    (hG : DifferentiableAt ℝ G (F x)) (hF : DifferentiableAt ℝ F x) :
    jac (G ∘ F) x = jac G (F x) * jac F x := by
  ext i j
  rw [jac, Matrix.mul_apply]
  exact pderiv_comp j (differentiableAt_pi_apply hG i) hF

private lemma jac_id {n : ℕ} (x : Euc n) : jac (id : Euc n → Euc n) x = 1 := by
  ext i j
  simp [jac, pderiv_coord, Matrix.one_apply]

private lemma contDiff_pderiv {n : ℕ} {m : ℕ∞} (i : Fin n) {f : Euc n → ℝ}
    (hf : ContDiff ℝ (m + 1) f) : ContDiff ℝ m (pderiv i f) :=
  (hf.fderiv_right le_rfl).clm_apply contDiff_const

private lemma contDiff_pderiv_infty {n : ℕ} (i : Fin n) {f : Euc n → ℝ}
    (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (pderiv i f) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const

private lemma contDiff_pderiv_of_two {n : ℕ} (i : Fin n) {f : Euc n → ℝ}
    (hf : ContDiff ℝ 2 f) : ContDiff ℝ 1 (pderiv i f) :=
  (hf.fderiv_right (by norm_num)).clm_apply contDiff_const

private lemma pderiv_pderiv_eq_sndFDeriv {n : ℕ} (i j : Fin n) {f : Euc n → ℝ} {x : Euc n}
    (hf : DifferentiableAt ℝ (fderiv ℝ f) x) :
    pderiv i (pderiv j f) x = fderiv ℝ (fderiv ℝ f) x (Pi.single i 1) (Pi.single j 1) := by
  have h1 : HasFDerivAt (fun y => fderiv ℝ f y (Pi.single j 1))
      ((fderiv ℝ f x).comp 0 + (fderiv ℝ (fderiv ℝ f) x).flip (Pi.single j 1)) x :=
    hf.hasFDerivAt.clm_apply (hasFDerivAt_const (Pi.single j (1 : ℝ) : Euc n) x)
  rw [pderiv, show pderiv j f = fun y => fderiv ℝ f y (Pi.single j 1) from rfl, h1.fderiv]
  simp

private lemma pderiv_comm {n : ℕ} (i j : Fin n) {f : Euc n → ℝ} {x : Euc n}
    (hf : ContDiffAt ℝ 2 f x) :
    pderiv i (pderiv j f) x = pderiv j (pderiv i f) x := by
  have hdiff : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  rw [pderiv_pderiv_eq_sndFDeriv i j hdiff, pderiv_pderiv_eq_sndFDeriv j i hdiff]
  exact (hf.isSymmSndFDerivAt (by simp)).eq (Pi.single i 1) (Pi.single j 1)

private lemma hasDerivAt_update {n : ℕ} (x : Euc n) (i : Fin n) (t : ℝ) :
    HasDerivAt (fun s : ℝ => Function.update x i s) (Pi.single i (1 : ℝ)) t := by
  rw [hasDerivAt_pi]
  intro k
  by_cases hk : k = i
  · subst hk
    simpa [Function.update_self, Pi.single_eq_same] using hasDerivAt_id' t
  · simpa [Function.update_of_ne hk, Pi.single_eq_of_ne hk] using hasDerivAt_const t (x k)

private lemma hasDerivAt_comp_update {n : ℕ} {f : Euc n → ℝ} {x : Euc n} (i : Fin n) (t : ℝ)
    (hf : DifferentiableAt ℝ f (Function.update x i t)) :
    HasDerivAt (fun s : ℝ => f (Function.update x i s))
      (pderiv i f (Function.update x i t)) t :=
  hf.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_update x i t)

private lemma det_eq_sum_row_prod {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    M.det = ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℝ) * ∏ r : Fin n, M r (σ r) := by
  rw [← Matrix.det_transpose, Matrix.det_apply']
  rfl

private lemma adjugate_eq_sum_perm {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (j i : Fin n) :
    M.adjugate j i =
      ∑ σ : Equiv.Perm (Fin n),
        (if σ i = j then (Equiv.Perm.sign σ : ℝ) * ∏ r ∈ Finset.univ.erase i, M r (σ r) else 0) := by
  rw [Matrix.adjugate_apply, det_eq_sum_row_prod]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have hrow : (M.updateRow i (Pi.single j 1)) i (σ i) = if σ i = j then 1 else 0 := by
    simp [Matrix.updateRow_self, Pi.single_apply]
  have hrest : ∏ r ∈ Finset.univ.erase i, (M.updateRow i (Pi.single j 1)) r (σ r) =
      ∏ r ∈ Finset.univ.erase i, M r (σ r) := by
    refine Finset.prod_congr rfl fun r hr => ?_
    simp [Matrix.updateRow_ne (Finset.ne_of_mem_erase hr)]
  rw [hrow, hrest]
  split_ifs <;> ring

private lemma hasDerivAt_det {n : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {A' : Matrix (Fin n) (Fin n) ℝ} {t : ℝ}
    (hA : ∀ r c, HasDerivAt (fun s => A s r c) (A' r c) t) :
    HasDerivAt (fun s => (A s).det)
      (∑ i : Fin n, ∑ j : Fin n, (A t).adjugate j i * A' i j) t := by
  have h1 : HasDerivAt
      (fun s => ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℝ) * ∏ r : Fin n, A s r (σ r))
      (∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℝ) *
        ∑ i : Fin n, (∏ r ∈ Finset.univ.erase i, A t r (σ r)) * A' i (σ i)) t := by
    refine HasDerivAt.fun_sum fun σ _ => ?_
    have hprod := HasDerivAt.finsetProd (u := Finset.univ)
      (f := fun r s => A s r (σ r)) (f' := fun r => A' r (σ r)) (fun r _ => hA r (σ r))
    have hprod' : HasDerivAt (fun s => ∏ r : Fin n, A s r (σ r))
        (∑ i : Fin n, (∏ r ∈ Finset.univ.erase i, A t r (σ r)) * A' i (σ i)) t := by
      have hfun : (∏ r : Fin n, fun s => A s r (σ r)) = fun s => ∏ r : Fin n, A s r (σ r) := by
        funext s; simp [Finset.prod_apply]
      rw [hfun] at hprod
      exact hprod.congr_deriv (Finset.sum_congr rfl fun i _ => by simp [smul_eq_mul])
    exact hprod'.const_mul (Equiv.Perm.sign σ : ℝ)
  have heq : (fun s => (A s).det) =
      fun s => ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℝ) * ∏ r : Fin n, A s r (σ r) := by
    funext s; exact det_eq_sum_row_prod (A s)
  rw [heq]
  convert h1 using 1
  calc
    ∑ i : Fin n, ∑ j : Fin n, (A t).adjugate j i * A' i j
      = ∑ i : Fin n, ∑ j : Fin n,
          (∑ σ : Equiv.Perm (Fin n),
            (if σ i = j then (Equiv.Perm.sign σ : ℝ) *
              (∏ r ∈ Finset.univ.erase i, A t r (σ r)) * A' i j else 0)) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [adjugate_eq_sum_perm, Finset.sum_mul]
        refine Finset.sum_congr rfl fun σ _ => ?_
        split_ifs <;> ring
    _ = ∑ i : Fin n, ∑ σ : Equiv.Perm (Fin n),
          ∑ j : Fin n,
            (if σ i = j then (Equiv.Perm.sign σ : ℝ) *
              (∏ r ∈ Finset.univ.erase i, A t r (σ r)) * A' i j else 0) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ i : Fin n, ∑ σ : Equiv.Perm (Fin n),
          (Equiv.Perm.sign σ : ℝ) * (∏ r ∈ Finset.univ.erase i, A t r (σ r)) * A' i (σ i) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun σ _ => ?_
        simp
    _ = ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℝ) *
          ∑ i : Fin n, (∏ r ∈ Finset.univ.erase i, A t r (σ r)) * A' i (σ i) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring

private lemma contDiff_jac_entry {n : ℕ} {F : Euc n → Euc n} (hF : ContDiff ℝ 2 F) (r c : Fin n) :
    ContDiff ℝ 1 (fun y => jac F y r c) :=
  contDiff_pderiv_of_two c ((contDiff_apply ℝ ℝ r).comp hF)

private lemma contDiff_finset_prod {n : ℕ} {ι : Type*} {m : WithTop ℕ∞} (s : Finset ι)
    (f : ι → Euc n → ℝ) (hf : ∀ a ∈ s, ContDiff ℝ m (f a)) :
    ContDiff ℝ m (fun y => ∏ a ∈ s, f a y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using contDiff_const
  | @insert a s ha ih =>
    have heq : (fun y => ∏ b ∈ insert a s, f b y) = fun y => f a y * ∏ b ∈ s, f b y := by
      funext y; exact Finset.prod_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

private lemma contDiff_adjugate_entry {n : ℕ} {F : Euc n → Euc n} (hF : ContDiff ℝ 2 F)
    (j i : Fin n) :
    ContDiff ℝ 1 (fun y => (jac F y).adjugate j i) := by
  have heq : (fun y => (jac F y).adjugate j i) =
      fun y => ∑ σ : Equiv.Perm (Fin n),
        if σ i = j then (Equiv.Perm.sign σ : ℝ) * ∏ r ∈ Finset.univ.erase i, jac F y r (σ r)
        else 0 := by
    funext y; exact adjugate_eq_sum_perm (jac F y) j i
  rw [heq]
  refine ContDiff.sum fun σ _ => ?_
  split_ifs
  · exact contDiff_const.mul (contDiff_finset_prod _ _ fun r _ => contDiff_jac_entry hF r (σ r))
  · exact contDiff_const

private lemma piola_identity {n : ℕ} {F : Euc n → Euc n} (hF : ContDiff ℝ 2 F)
    (i : Fin n) (x : Euc n) :
    ∑ j : Fin n, pderiv j (fun y => (jac F y).adjugate j i) x = 0 := by
  have hdiff_jac : ∀ r c, DifferentiableAt ℝ (fun y => jac F y r c) x := fun r c =>
    (contDiff_jac_entry hF r c).differentiable (by simp) x
  have hstep1 : ∀ j : Fin n,
      pderiv j (fun y => (jac F y).adjugate j i) x =
        ∑ σ : Equiv.Perm (Fin n),
          if σ i = j then
            (Equiv.Perm.sign σ : ℝ) *
              ∑ s ∈ Finset.univ.erase i,
                (∏ r ∈ (Finset.univ.erase i).erase s, jac F x r (σ r)) *
                  pderiv j (fun y => jac F y s (σ s)) x
          else 0 := by
    intro j
    have heq : (fun y => (jac F y).adjugate j i) =
        fun y => ∑ σ : Equiv.Perm (Fin n),
          if σ i = j then (Equiv.Perm.sign σ : ℝ) * ∏ r ∈ Finset.univ.erase i, jac F y r (σ r)
          else 0 := by
      funext y; exact adjugate_eq_sum_perm (jac F y) j i
    rw [heq, pderiv_sum]
    · refine Finset.sum_congr rfl fun σ _ => ?_
      split_ifs
      · rw [pderiv_const_mul _ _ (differentiableAt_finset_prod _ _ fun r _ => hdiff_jac r (σ r))]
        rw [pderiv_prod _ _ _ (fun r _ => hdiff_jac r (σ r))]
      · exact pderiv_const j 0 x
    · intro σ _
      split_ifs
      · exact (differentiableAt_finset_prod _ _ fun r _ => hdiff_jac r (σ r)).const_mul _
      · exact differentiableAt_const 0
  simp_rw [hstep1]
  rw [Finset.sum_comm]
  have hcollapse :
      (∑ σ : Equiv.Perm (Fin n), ∑ j : Fin n,
        if σ i = j then
          (Equiv.Perm.sign σ : ℝ) *
            ∑ s ∈ Finset.univ.erase i,
              (∏ r ∈ (Finset.univ.erase i).erase s, jac F x r (σ r)) *
                pderiv j (fun y => jac F y s (σ s)) x
        else 0) =
      ∑ s ∈ Finset.univ.erase i, ∑ σ : Equiv.Perm (Fin n),
        (Equiv.Perm.sign σ : ℝ) *
          (∏ r ∈ (Finset.univ.erase i).erase s, jac F x r (σ r)) *
            pderiv (σ i) (fun y => jac F y s (σ s)) x := by
    have h1 : ∀ σ : Equiv.Perm (Fin n),
        (∑ j : Fin n, if σ i = j then
          (Equiv.Perm.sign σ : ℝ) *
            ∑ s ∈ Finset.univ.erase i,
              (∏ r ∈ (Finset.univ.erase i).erase s, jac F x r (σ r)) *
                pderiv j (fun y => jac F y s (σ s)) x
        else 0) =
        ∑ s ∈ Finset.univ.erase i,
          (Equiv.Perm.sign σ : ℝ) *
            (∏ r ∈ (Finset.univ.erase i).erase s, jac F x r (σ r)) *
              pderiv (σ i) (fun y => jac F y s (σ s)) x := by
      intro σ
      rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _), Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => by ring
    simp_rw [h1]
    exact Finset.sum_comm
  rw [hcollapse]
  refine Finset.sum_eq_zero fun s hs => ?_
  have hsi : s ≠ i := Finset.ne_of_mem_erase hs
  let g : Equiv.Perm (Fin n) → ℝ := fun σ =>
    (Equiv.Perm.sign σ : ℝ) *
      (∏ r ∈ (Finset.univ.erase i).erase s, jac F x r (σ r)) *
        pderiv (σ i) (fun y => jac F y s (σ s)) x
  change ∑ σ : Equiv.Perm (Fin n), g σ = 0
  have hneg : ∀ σ : Equiv.Perm (Fin n), g (σ * Equiv.swap i s) = -g σ := by
    intro σ
    dsimp only [g]
    have hsign : (Equiv.Perm.sign (σ * Equiv.swap i s) : ℝ) = -(Equiv.Perm.sign σ : ℝ) := by
      rw [map_mul, Equiv.Perm.sign_swap hsi.symm]
      simp
    have hprod : ∏ r ∈ (Finset.univ.erase i).erase s, jac F x r ((σ * Equiv.swap i s) r) =
        ∏ r ∈ (Finset.univ.erase i).erase s, jac F x r (σ r) := by
      refine Finset.prod_congr rfl fun r hr => ?_
      have hrs : r ≠ s := Finset.ne_of_mem_erase hr
      have hri : r ≠ i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hr)
      simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hri hrs]
    have hcomm : pderiv ((σ * Equiv.swap i s) i)
        (fun y => jac F y s ((σ * Equiv.swap i s) s)) x =
        pderiv (σ i) (fun y => jac F y s (σ s)) x := by
      have hi1 : (σ * Equiv.swap i s) i = σ s := by simp [Equiv.Perm.mul_apply]
      have hs1 : (σ * Equiv.swap i s) s = σ i := by simp [Equiv.Perm.mul_apply]
      rw [hi1, hs1]
      have hFs : ContDiffAt ℝ 2 (fun y => F y s) x :=
        ((contDiff_apply ℝ ℝ s).comp hF).contDiffAt
      exact pderiv_comm (σ s) (σ i) hFs
    rw [hsign, hprod, hcomm]
    ring
  have hbij : ∑ σ : Equiv.Perm (Fin n), g (σ * Equiv.swap i s) =
      ∑ σ : Equiv.Perm (Fin n), g σ :=
    Fintype.sum_equiv (Equiv.mulRight (Equiv.swap i s)) _ _ (fun _ => rfl)
  have h2 : ∑ σ : Equiv.Perm (Fin n), g σ = -(∑ σ : Equiv.Perm (Fin n), g σ) := by
    calc ∑ σ : Equiv.Perm (Fin n), g σ
        = ∑ σ : Equiv.Perm (Fin n), g (σ * Equiv.swap i s) := hbij.symm
      _ = ∑ σ : Equiv.Perm (Fin n), -g σ := Finset.sum_congr rfl fun σ _ => hneg σ
      _ = -(∑ σ : Equiv.Perm (Fin n), g σ) := by simp [Finset.sum_neg_distrib]
  linarith

private lemma pderiv_congr_nhds {n : ℕ} (i : Fin n) {f g : Euc n → ℝ} {x : Euc n}
    (h : f =ᶠ[𝓝 x] g) : pderiv i f x = pderiv i g x := by
  simp only [pderiv, h.fderiv_eq]

private lemma hasCompactSupport_pderiv {n : ℕ} (i : Fin n) {g : Euc n → ℝ}
    (hg : HasCompactSupport g) : HasCompactSupport (pderiv i g) := by
  refine HasCompactSupport.of_support_subset_isCompact hg fun x hx => ?_
  by_contra hnot
  apply hx
  have hopen : IsOpen (tsupport g)ᶜ := (isClosed_tsupport g).isOpen_compl
  have hzero : g =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) :=
    Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨(tsupport g)ᶜ, hopen.mem_nhds hnot, fun z hz => image_eq_zero_of_notMem_tsupport hz⟩
  rw [pderiv_congr_nhds i hzero, pderiv_const]

private lemma integral_pderiv_eq_zero {n : ℕ} (i : Fin n) {g : Euc n → ℝ}
    (hg_diff : ContDiff ℝ 1 g) (hg_supp : HasCompactSupport g) :
    ∫ x : Euc n, pderiv i g x = 0 := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ m =>
    have hpd_cont : Continuous (pderiv i g) :=
      ((hg_diff.fderiv_right (m := 0) le_rfl).clm_apply contDiff_const).continuous
    have hpd_supp : HasCompactSupport (pderiv i g) := hasCompactSupport_pderiv i hg_supp
    have hpd_int : Integrable (pderiv i g) volume :=
      hpd_cont.integrable_of_hasCompactSupport hpd_supp
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i
    have hmp : MeasurePreserving e volume volume :=
      volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i
    have hmp_symm : MeasurePreserving e.symm volume volume := hmp.symm
    have hcomp_eq : ∫ x : Euc (m + 1), pderiv i g x =
        ∫ p : ℝ × Euc m, pderiv i g (e.symm p) :=
      (hmp_symm.integral_comp' (pderiv i g)).symm
    have hcomp_int : Integrable (fun p : ℝ × Euc m => pderiv i g (e.symm p)) volume :=
      (hmp_symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hpd_int
    rw [hcomp_eq]
    change ∫ p : ℝ × Euc m, pderiv i g (e.symm p) ∂(volume.prod volume) = 0
    rw [MeasureTheory.integral_prod_symm _ hcomp_int]
    obtain ⟨M, hM_sub⟩ := hg_supp.isBounded.subset_ball (0 : Euc (m + 1))
    let R : ℝ := max M 1
    have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
    have hR_sub : tsupport g ⊆ Metric.ball (0 : Euc (m + 1)) R :=
      hM_sub.trans (Metric.ball_subset_ball (le_max_left M 1))
    refine MeasureTheory.integral_eq_zero_of_ae (Filter.Eventually.of_forall fun y => ?_)
    let h : ℝ → ℝ := fun t => g (i.insertNth t y)
    have hins : ∀ t : ℝ, e.symm (t, y) = i.insertNth t y := fun _ => rfl
    have hupd : ∀ t : ℝ, Function.update (e.symm (0, y)) i t = e.symm (t, y) := by
      intro t
      ext k
      change Function.update (i.insertNth (α := fun _ => ℝ) (0 : ℝ) y) i t k =
        i.insertNth (α := fun _ => ℝ) t y k
      refine i.succAboveCases ?_ ?_ k
      · simp
      · intro j; simp
    have hderiv : ∀ t : ℝ, HasDerivAt h (pderiv i g (e.symm (t, y))) t := by
      intro t
      have h1 := hasDerivAt_comp_update (f := g) (x := e.symm (0, y)) i t
        (hg_diff.differentiable (by simp) _)
      rw [hupd t] at h1
      have hfun : (fun s : ℝ => g (Function.update (e.symm (0, y)) i s)) = h := by
        funext s; simp [h, hins]
      rwa [hfun] at h1
    have houtside : ∀ t : ℝ, t ∉ Set.Ioc (-R) R →
        h t = 0 ∧ pderiv i g (e.symm (t, y)) = 0 := by
      intro t ht
      have hge : R ≤ |t| := by
        simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at ht
        rcases ht with hle | hlt
        · rw [abs_of_nonpos (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      have hnot_ball : e.symm (t, y) ∉ Metric.ball (0 : Euc (m + 1)) R := by
        rw [Metric.mem_ball, dist_zero_right, not_lt]
        have hle : ‖(e.symm (t, y)) i‖ ≤ ‖e.symm (t, y)‖ := norm_le_pi_norm (e.symm (t, y)) i
        have hval : (e.symm (t, y)) i = t := by simp [hins]
        rw [hval, Real.norm_eq_abs] at hle
        exact le_trans hge hle
      have hnot_supp : e.symm (t, y) ∉ tsupport g := fun hmem => hnot_ball (hR_sub hmem)
      have hg0 : h t = 0 := by
        change g (e.symm (t, y)) = 0
        exact image_eq_zero_of_notMem_tsupport hnot_supp
      have hp0 : pderiv i g (e.symm (t, y)) = 0 := by
        have hopen : IsOpen (tsupport g)ᶜ := (isClosed_tsupport g).isOpen_compl
        have hzero : g =ᶠ[𝓝 (e.symm (t, y))] (fun _ => (0 : ℝ)) :=
          Filter.eventuallyEq_iff_exists_mem.mpr
            ⟨(tsupport g)ᶜ, hopen.mem_nhds hnot_supp,
              fun z hz => image_eq_zero_of_notMem_tsupport hz⟩
        rw [pderiv_congr_nhds i hzero, pderiv_const]
      exact ⟨hg0, hp0⟩
    have hcont_d : Continuous (deriv h) := by
      have heq : deriv h = fun t => pderiv i g (e.symm (t, y)) := by
        funext t; exact (hderiv t).deriv
      rw [heq]
      refine hpd_cont.comp ?_
      rw [continuous_pi_iff]
      intro k
      refine i.succAboveCases ?_ ?_ k
      · have hci : (fun a : ℝ => e.symm (a, y) i) = id := funext fun a => by simp [hins]
        rw [hci]; exact continuous_id
      · intro j
        have hcj : (fun a : ℝ => e.symm (a, y) (i.succAbove j)) = fun _ => y j :=
          funext fun a => by simp [hins]
        rw [hcj]; exact continuous_const
    have heq_f : (fun t : ℝ => pderiv i g (e.symm (t, y))) = deriv h := by
      funext t; rw [(hderiv t).deriv]
    change ∫ t : ℝ, pderiv i g (e.symm (t, y)) = 0
    rw [heq_f]
    rw [← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Ioc (-R) R)
      (fun t ht => by rw [(hderiv t).deriv]; exact (houtside t ht).2)]
    rw [← intervalIntegral.integral_of_le (by linarith : -R ≤ R)]
    rw [intervalIntegral.integral_deriv_eq_sub
      (fun t _ => (hderiv t).differentiableAt)
      (hcont_d.intervalIntegrable (-R) R)]
    have hR0 : h R = 0 := by
      have hnot_ball : e.symm (R, y) ∉ Metric.ball (0 : Euc (m + 1)) R := by
        rw [Metric.mem_ball, dist_zero_right, not_lt]
        have hle : ‖(e.symm (R, y)) i‖ ≤ ‖e.symm (R, y)‖ := norm_le_pi_norm (e.symm (R, y)) i
        have hval : (e.symm (R, y)) i = R := by simp [hins]
        rw [hval, Real.norm_eq_abs, abs_of_pos hR_pos] at hle
        exact hle
      change g (e.symm (R, y)) = 0
      exact image_eq_zero_of_notMem_tsupport fun hmem => hnot_ball (hR_sub hmem)
    have hnegR0 : h (-R) = 0 := (houtside (-R) (by simp)).1
    rw [hR0, hnegR0, sub_self]

/- Section 2: Cube bumps, smooth cutoffs, and Stone-Weierstrass smooth approximation -/

private def bump1d (rIn rOut : ℝ) (h1 : 0 < rIn) (h2 : rIn < rOut) : ContDiffBump (0 : ℝ) where
  rIn := rIn
  rOut := rOut
  rIn_pos := h1
  rIn_lt_rOut := h2

private def cubeBump {n : ℕ} (c : Euc n) (rIn rOut : ℝ) (h1 : 0 < rIn) (h2 : rIn < rOut)
    (x : Euc n) : ℝ :=
  ∏ i : Fin n, bump1d rIn rOut h1 h2 (x i - c i)

private lemma contDiff_cubeBump {n : ℕ} (c : Euc n) (rIn rOut : ℝ) (h1 : 0 < rIn) (h2 : rIn < rOut) :
    ContDiff ℝ ∞ (cubeBump c rIn rOut h1 h2) := by
  refine contDiff_finset_prod Finset.univ _ fun i _ => ?_
  exact ((bump1d rIn rOut h1 h2).contDiff (n := (⊤ : ℕ∞))).comp
    ((contDiff_apply ℝ ℝ i).sub contDiff_const)

private lemma cubeBump_nonneg {n : ℕ} (c : Euc n) (rIn rOut : ℝ) (h1 : 0 < rIn) (h2 : rIn < rOut)
    (x : Euc n) : 0 ≤ cubeBump c rIn rOut h1 h2 x :=
  Finset.prod_nonneg fun _ _ => (bump1d rIn rOut h1 h2).nonneg

private lemma cubeBump_le_one {n : ℕ} (c : Euc n) (rIn rOut : ℝ) (h1 : 0 < rIn) (h2 : rIn < rOut)
    (x : Euc n) : cubeBump c rIn rOut h1 h2 x ≤ 1 :=
  Finset.prod_le_one (fun _ _ => (bump1d rIn rOut h1 h2).nonneg)
    (fun _ _ => (bump1d rIn rOut h1 h2).le_one)

private lemma cubeBump_eq_one_of_mem_closedBall {n : ℕ} (c : Euc n) (rIn rOut : ℝ)
    (h1 : 0 < rIn) (h2 : rIn < rOut) {x : Euc n} (hx : x ∈ Metric.closedBall c rIn) :
    cubeBump c rIn rOut h1 h2 x = 1 := by
  refine Finset.prod_eq_one fun i _ => ?_
  refine (bump1d rIn rOut h1 h2).one_of_mem_closedBall ?_
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
  have hle : dist (x i) (c i) ≤ dist x c := dist_le_pi_dist x c i
  rw [Real.dist_eq] at hle
  exact le_trans hle (Metric.mem_closedBall.mp hx)

private lemma cubeBump_eq_zero_of_notMem_ball {n : ℕ} (c : Euc n) (rIn rOut : ℝ)
    (h1 : 0 < rIn) (h2 : rIn < rOut) {x : Euc n} (hx : x ∉ Metric.ball c rOut) :
    cubeBump c rIn rOut h1 h2 x = 0 := by
  have hrOut : 0 < rOut := lt_trans h1 h2
  rw [Metric.mem_ball, dist_pi_lt_iff hrOut, not_forall] at hx
  obtain ⟨i, hi⟩ := hx
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  refine (bump1d rIn rOut h1 h2).zero_of_le_dist ?_
  rw [dist_zero_right, Real.norm_eq_abs]
  rw [Real.dist_eq] at hi
  exact le_of_not_gt hi

private lemma tsupport_cubeBump_subset {n : ℕ} (c : Euc n) (rIn rOut : ℝ)
    (h1 : 0 < rIn) (h2 : rIn < rOut) :
    tsupport (cubeBump c rIn rOut h1 h2) ⊆ Metric.closedBall c rOut := by
  refine closure_minimal ?_ Metric.isClosed_closedBall
  intro x hx
  by_contra hnot
  have hnot_ball : x ∉ Metric.ball c rOut := fun h => hnot (Metric.ball_subset_closedBall h)
  exact hx (cubeBump_eq_zero_of_notMem_ball c rIn rOut h1 h2 hnot_ball)

private lemma hasCompactSupport_cubeBump {n : ℕ} (c : Euc n) (rIn rOut : ℝ)
    (h1 : 0 < rIn) (h2 : rIn < rOut) :
    HasCompactSupport (cubeBump c rIn rOut h1 h2) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall c rOut)
    ((subset_tsupport _).trans (tsupport_cubeBump_subset c rIn rOut h1 h2))

private lemma integral_cubeBump_pos {n : ℕ} (c : Euc n) (rIn rOut : ℝ)
    (h1 : 0 < rIn) (h2 : rIn < rOut) :
    0 < ∫ x : Euc n, cubeBump c rIn rOut h1 h2 x := by
  have heq : ∫ x : Euc n, cubeBump c rIn rOut h1 h2 x =
      ∏ i : Fin n, ∫ t : ℝ, bump1d rIn rOut h1 h2 (t - c i) :=
    MeasureTheory.integral_fintype_prod_eq_prod
      (f := fun (i : Fin n) (t : ℝ) => (bump1d rIn rOut h1 h2) (t - c i))
      (μ := fun _ : Fin n => (volume : Measure ℝ))
  rw [heq]
  refine Finset.prod_pos fun i _ => ?_
  have hsub : ∫ t : ℝ, bump1d rIn rOut h1 h2 (t - c i) = ∫ t : ℝ, bump1d rIn rOut h1 h2 t :=
    MeasureTheory.integral_sub_right_eq_self (fun t => bump1d rIn rOut h1 h2 t) (c i)
  rw [hsub]
  have hint : Integrable (fun t : ℝ => bump1d rIn rOut h1 h2 t) volume :=
    (bump1d rIn rOut h1 h2).continuous.integrable_of_hasCompactSupport
      (bump1d rIn rOut h1 h2).hasCompactSupport
  rw [MeasureTheory.integral_pos_iff_support_of_nonneg
    (fun _ => (bump1d rIn rOut h1 h2).nonneg) hint]
  rw [(bump1d rIn rOut h1 h2).support_eq]
  exact Metric.measure_ball_pos volume 0 (lt_trans h1 h2)

private def stdBump (n : ℕ) (x : Euc n) : ℝ :=
  (∫ y : Euc n, cubeBump (0 : Euc n) (1 / 4) (1 / 2) (by norm_num) (by norm_num) y)⁻¹ *
    cubeBump (0 : Euc n) (1 / 4) (1 / 2) (by norm_num) (by norm_num) x

private lemma stdBump_contDiff (n : ℕ) : ContDiff ℝ ∞ (stdBump n) :=
  contDiff_const.mul (contDiff_cubeBump (0 : Euc n) (1 / 4) (1 / 2) (by norm_num) (by norm_num))

private lemma stdBump_nonneg (n : ℕ) (x : Euc n) : 0 ≤ stdBump n x :=
  mul_nonneg
    (inv_nonneg.mpr (integral_cubeBump_pos (0 : Euc n) (1 / 4) (1 / 2) (by norm_num) (by norm_num)).le)
    (cubeBump_nonneg _ _ _ _ _ x)

private lemma stdBump_tsupport_subset (n : ℕ) : tsupport (stdBump n) ⊆ Metric.ball (0 : Euc n) 1 := by
  calc tsupport (stdBump n)
      ⊆ tsupport (cubeBump (0 : Euc n) (1 / 4) (1 / 2) (by norm_num) (by norm_num)) :=
        tsupport_mul_subset_right
    _ ⊆ Metric.closedBall (0 : Euc n) (1 / 2) :=
        tsupport_cubeBump_subset (0 : Euc n) (1 / 4) (1 / 2) (by norm_num) (by norm_num)
    _ ⊆ Metric.ball (0 : Euc n) 1 := Metric.closedBall_subset_ball (by norm_num)

private lemma stdBump_hasCompactSupport (n : ℕ) : HasCompactSupport (stdBump n) :=
  (hasCompactSupport_cubeBump (0 : Euc n) (1 / 4) (1 / 2) (by norm_num) (by norm_num)).mul_left

private lemma stdBump_integral (n : ℕ) : ∫ x : Euc n, stdBump n x = 1 := by
  unfold stdBump
  rw [MeasureTheory.integral_const_mul,
    inv_mul_cancel₀ (integral_cubeBump_pos (0 : Euc n) (1 / 4) (1 / 2) (by norm_num) (by norm_num)).ne']

private lemma exists_smooth_cutoff {n : ℕ} {K V : Set (Euc n)}
    (hK : IsCompact K) (hV : IsOpen V) (hKV : K ⊆ V) :
    ∃ χ : Euc n → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      tsupport χ ⊆ V ∧ (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧ ∀ x ∈ K, χ x = 1 := by
  have hrad : ∀ x ∈ K, ∃ r : ℝ, 0 < r ∧ Metric.closedBall x (2 * r) ⊆ V := by
    intro x hx
    obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp hV x (hKV hx)
    refine ⟨δ / 3, by linarith, (Metric.closedBall_subset_ball (by linarith)).trans hsub⟩
  choose r hr_pos hr_sub using hrad
  have hcover' : K ⊆ ⋃ p : K, Metric.ball p.1 (r p.1 p.2) := by
    intro x hx
    exact Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hr_pos x hx)⟩
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun p : K => Metric.ball p.1 (r p.1 p.2))
    (fun _ => Metric.isOpen_ball) hcover'
  let b : K → Euc n → ℝ := fun p =>
    cubeBump p.1 (r p.1 p.2) (2 * r p.1 p.2) (hr_pos p.1 p.2) (by linarith [hr_pos p.1 p.2])
  let χ : Euc n → ℝ := fun z => 1 - ∏ p ∈ s, (1 - b p z)
  have hcompact_U : IsCompact (⋃ p ∈ s, Metric.closedBall p.1 (2 * r p.1 p.2)) :=
    s.isCompact_biUnion fun p _ => isCompact_closedBall _ _
  have hsupp_sub : Function.support χ ⊆ ⋃ p ∈ s, Metric.closedBall p.1 (2 * r p.1 p.2) := by
    intro z hz
    by_contra hnot
    have hprod1 : ∏ p ∈ s, (1 - b p z) = 1 := by
      refine Finset.prod_eq_one fun p hp => ?_
      have hznot : z ∉ Metric.closedBall p.1 (2 * r p.1 p.2) := fun hm =>
        hnot (Set.mem_biUnion hp hm)
      have hb0 : b p z = 0 := cubeBump_eq_zero_of_notMem_ball _ _ _ _ _
        (fun hm => hznot (Metric.ball_subset_closedBall hm))
      rw [hb0, sub_zero]
    exact hz (by simp [χ, hprod1])
  refine ⟨χ, ?_, ?_, ?_, ?_, ?_⟩
  · exact contDiff_const.sub (contDiff_finset_prod s _ fun p _ =>
      contDiff_const.sub (contDiff_cubeBump _ _ _ _ _))
  · exact HasCompactSupport.of_support_subset_isCompact hcompact_U hsupp_sub
  · exact (closure_minimal hsupp_sub hcompact_U.isClosed).trans
      (Set.iUnion₂_subset fun p _ => hr_sub p.1 p.2)
  · intro z
    have h0 : 0 ≤ ∏ p ∈ s, (1 - b p z) :=
      Finset.prod_nonneg fun p _ => sub_nonneg.mpr (cubeBump_le_one _ _ _ _ _ z)
    have h1 : ∏ p ∈ s, (1 - b p z) ≤ 1 := by
      refine Finset.prod_le_one (fun p _ => sub_nonneg.mpr (cubeBump_le_one _ _ _ _ _ z)) fun p _ => ?_
      have hbn : 0 ≤ b p z := cubeBump_nonneg _ _ _ _ _ z
      linarith
    exact ⟨by dsimp [χ]; linarith, by dsimp [χ]; linarith⟩
  · intro x hx
    have hmem := hs hx
    simp only [Set.mem_iUnion] at hmem
    obtain ⟨p, hp, hball⟩ := hmem
    have hb1 : b p x = 1 :=
      cubeBump_eq_one_of_mem_closedBall _ _ _ _ _ (Metric.ball_subset_closedBall hball)
    have hprod0 : ∏ q ∈ s, (1 - b q x) = 0 :=
      Finset.prod_eq_zero hp (by rw [hb1, sub_self])
    simp [χ, hprod0]

private lemma exists_contDiff_approx_real {n : ℕ} {K : Set (Euc n)} (hK : IsCompact K)
    {h : Euc n → ℝ} (hh : ContinuousOn h K) {ε : ℝ} (hε : 0 < ε) :
    ∃ F : Euc n → ℝ, ContDiff ℝ ∞ F ∧ ∀ x ∈ K, |F x - h x| < ε := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let A : Subalgebra ℝ C(K, ℝ) :=
    { carrier := {g : C(K, ℝ) | ∃ F : Euc n → ℝ, ContDiff ℝ ∞ F ∧ ∀ x : K, F x.1 = g x}
      mul_mem' := fun ⟨F₁, hF₁, eq₁⟩ ⟨F₂, hF₂, eq₂⟩ =>
        ⟨fun z => F₁ z * F₂ z, hF₁.mul hF₂, fun x => by simp [eq₁ x, eq₂ x]⟩
      one_mem' := ⟨fun _ => 1, contDiff_const, fun _ => rfl⟩
      add_mem' := fun ⟨F₁, hF₁, eq₁⟩ ⟨F₂, hF₂, eq₂⟩ =>
        ⟨fun z => F₁ z + F₂ z, hF₁.add hF₂, fun x => by simp [eq₁ x, eq₂ x]⟩
      zero_mem' := ⟨fun _ => 0, contDiff_const, fun _ => rfl⟩
      algebraMap_mem' := fun c => ⟨fun _ => c, contDiff_const, fun _ => rfl⟩ }
  have hsep : A.SeparatesPoints := by
    intro x y hxy
    have hne : x.1 ≠ y.1 := fun h => hxy (Subtype.ext h)
    have hex : ∃ i : Fin n, x.1 i ≠ y.1 i := by
      by_contra hall
      push Not at hall
      exact hne (funext hall)
    obtain ⟨i, hi⟩ := hex
    let gi : C(K, ℝ) := ⟨fun z : K => z.1 i, (continuous_apply i).comp continuous_subtype_val⟩
    refine ⟨gi, ⟨gi, ⟨fun z => z i, contDiff_apply ℝ ℝ i, fun _ => rfl⟩, rfl⟩, hi⟩
  have htop : A.topologicalClosure = ⊤ :=
    ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints A hsep
  let hK_map : C(K, ℝ) := ⟨fun x : K => h x.1, continuousOn_iff_continuous_domRestrict.mp hh⟩
  have hmem : hK_map ∈ closure (A : Set C(K, ℝ)) := by
    have : hK_map ∈ A.topologicalClosure := by rw [htop]; trivial
    exact this
  obtain ⟨g, hgA, hdist⟩ := Metric.mem_closure_iff.mp hmem ε hε
  obtain ⟨F, hF, hFeq⟩ := hgA
  refine ⟨F, hF, fun x hx => ?_⟩
  have hle : dist (g ⟨x, hx⟩) (hK_map ⟨x, hx⟩) ≤ dist g hK_map :=
    ContinuousMap.dist_apply_le_dist (⟨x, hx⟩ : K)
  rw [dist_comm] at hdist
  have hlt : dist (g ⟨x, hx⟩) (hK_map ⟨x, hx⟩) < ε := lt_of_le_of_lt hle hdist
  change |F x - h x| < ε
  rw [Real.dist_eq, ← hFeq ⟨x, hx⟩] at hlt
  exact hlt

private lemma exists_contDiff_approx {n : ℕ} {K : Set (Euc n)} (hK : IsCompact K)
    {f : Euc n → Euc n} (hf : ContinuousOn f K) {ε : ℝ} (hε : 0 < ε) :
    ∃ f_tilde : Euc n → Euc n, ContDiff ℝ ∞ f_tilde ∧ ∀ x ∈ K, ‖f_tilde x - f x‖ < ε := by
  have hcoord : ∀ i : Fin n, ∃ F : Euc n → ℝ, ContDiff ℝ ∞ F ∧ ∀ x ∈ K, |F x - f x i| < ε :=
    fun i => exists_contDiff_approx_real hK ((continuous_apply i).comp_continuousOn hf) hε
  choose F hF_cd hF_dist using hcoord
  refine ⟨fun x i => F i x, contDiff_pi.mpr hF_cd, fun x hx => ?_⟩
  rw [← dist_eq_norm, dist_pi_lt_iff hε]
  intro i
  simpa [Real.dist_eq] using hF_dist i x hx

private lemma contDiff_cutoff_ball {n : ℕ} {m : WithTop ℕ∞} {h : Euc n → ℝ} {x₀ : Euc n} {ρ r : ℝ}
    (hρr : ρ < r) (hh : ContDiff ℝ m h)
    (hzero : ∀ x ∈ Metric.ball x₀ r, x ∉ Metric.closedBall x₀ ρ → h x = 0) :
    let h_cut : Euc n → ℝ := Set.indicator (Metric.ball x₀ r) h
    ContDiff ℝ m h_cut ∧
      HasCompactSupport h_cut ∧
      tsupport h_cut ⊆ Metric.closedBall x₀ ρ ∧
      (∀ i x, pderiv i h_cut x = Set.indicator (Metric.ball x₀ r) (pderiv i h) x) := by
  intro h_cut
  have hsupp_sub : Function.support h_cut ⊆ Metric.closedBall x₀ ρ := by
    intro x hx
    by_contra hnot
    apply hx
    by_cases hb : x ∈ Metric.ball x₀ r
    · simp only [h_cut, Set.indicator_of_mem hb]
      exact hzero x hb hnot
    · simp only [h_cut, Set.indicator_of_notMem hb]
  have htsupp : tsupport h_cut ⊆ Metric.closedBall x₀ ρ :=
    closure_minimal hsupp_sub Metric.isClosed_closedBall
  have hcs : HasCompactSupport h_cut :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x₀ ρ) hsupp_sub
  have hev_ball : ∀ x ∈ Metric.ball x₀ r, h_cut =ᶠ[𝓝 x] h := fun x hx =>
    Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨Metric.ball x₀ r, Metric.isOpen_ball.mem_nhds hx, fun y hy => Set.indicator_of_mem hy h⟩
  have hev_out : ∀ x ∉ Metric.closedBall x₀ ρ, h_cut =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := fun x hx =>
    Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨(Metric.closedBall x₀ ρ)ᶜ, Metric.isClosed_closedBall.isOpen_compl.mem_nhds hx,
        fun y hy => by
          by_contra hne
          exact hy (hsupp_sub hne)⟩
  have hcd : ContDiff ℝ m h_cut := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ Metric.ball x₀ r
    · exact hh.contDiffAt.congr_of_eventuallyEq (hev_ball x hx)
    · have hnot : x ∉ Metric.closedBall x₀ ρ := fun hm =>
        hx (Metric.closedBall_subset_ball hρr hm)
      exact contDiffAt_const.congr_of_eventuallyEq (hev_out x hnot)
  have hpd : ∀ i x, pderiv i h_cut x = Set.indicator (Metric.ball x₀ r) (pderiv i h) x := by
    intro i x
    by_cases hx : x ∈ Metric.ball x₀ r
    · rw [Set.indicator_of_mem hx]
      exact pderiv_congr_nhds i (hev_ball x hx)
    · rw [Set.indicator_of_notMem hx]
      have hnot : x ∉ Metric.closedBall x₀ ρ := fun hm =>
        hx (Metric.closedBall_subset_ball hρr hm)
      rw [pderiv_congr_nhds i (hev_out x hnot), pderiv_const]
  exact ⟨hcd, hcs, htsupp, hpd⟩

/- Section 3: Smooth linear homotopy invariance, affine bump scaling, and Fubini convolution -/

private lemma contDiff_det_jac {n : ℕ} {F : Euc n → Euc n} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (fun x => (jac F x).det) := by
  have heq : (fun x => (jac F x).det) =
      fun x => ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℝ) * ∏ r : Fin n, jac F x r (σ r) := by
    funext x; exact det_eq_sum_row_prod (jac F x)
  rw [heq]
  refine ContDiff.sum fun σ _ => contDiff_const.mul ?_
  refine contDiff_finset_prod Finset.univ _ fun r _ => ?_
  exact contDiff_pderiv_infty (σ r) ((contDiff_apply ℝ ℝ r).comp hF)

private lemma det_fderiv_eq_det_jac {n : ℕ} {F : Euc n → Euc n} {x : Euc n}
    (hF : DifferentiableAt ℝ F x) :
    (fderiv ℝ F x).det = (jac F x).det := by
  change LinearMap.det (fderiv ℝ F x : Euc n →ₗ[ℝ] Euc n) = (jac F x).det
  rw [← LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin n))]
  congr 1
  ext i j
  rw [LinearMap.toMatrix_apply]
  simp only [Pi.basisFun_repr, Pi.basisFun_apply]
  exact fderiv_comp_single_apply hF j i

private lemma affine_lin_homotopy_jac {n : ℕ} {F₀ F₁ : Euc n → Euc n}
    (hF₀ : Differentiable ℝ F₀) (hF₁ : Differentiable ℝ F₁) (t : ℝ) (x : Euc n) :
    jac (fun y => (1 - t) • F₀ y + t • F₁ y) x = (1 - t) • jac F₀ x + t • jac F₁ x := by
  ext i j
  simp only [jac, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  have h1 : DifferentiableAt ℝ (fun y : Euc n => (1 - t) * F₀ y i) x :=
    (differentiableAt_pi_apply (hF₀ x) i).const_mul _
  have h2 : DifferentiableAt ℝ (fun y : Euc n => t * F₁ y i) x :=
    (differentiableAt_pi_apply (hF₁ x) i).const_mul _
  change pderiv j (fun y : Euc n => (1 - t) * F₀ y i + t * F₁ y i) x = _
  rw [pderiv_add j h1 h2, pderiv_const_mul j _ (differentiableAt_pi_apply (hF₀ x) i),
    pderiv_const_mul j _ (differentiableAt_pi_apply (hF₁ x) i)]

private lemma sum_pderiv_lin_homotopy_vec {n : ℕ} {F₀ F₁ : Euc n → Euc n}
    (hF₀ : ContDiff ℝ 2 F₀) (hF₁ : ContDiff ℝ 2 F₁)
    {φ : Euc n → ℝ} (hφ : Differentiable ℝ φ) (t : ℝ) (x : Euc n) :
    let H : ℝ → Euc n → Euc n := fun s y => (1 - s) • F₀ y + s • F₁ y
    HasDerivAt (fun s => φ (H s x) * (jac (H s) x).det)
      (∑ j : Fin n, pderiv j (fun y =>
        φ (H t y) * ∑ i : Fin n, (jac (H t) y).adjugate j i * (F₁ y i - F₀ y i)) x) t := by
  intro H
  have hF₀d : Differentiable ℝ F₀ := hF₀.differentiable (by simp)
  have hF₁d : Differentiable ℝ F₁ := hF₁.differentiable (by simp)
  have hHt : ContDiff ℝ 2 (H t) := (hF₀.const_smul (1 - t)).add (hF₁.const_smul t)
  have hHtdiff : DifferentiableAt ℝ (H t) x := hHt.differentiable (by simp) x
  have hH_t_deriv : HasDerivAt (fun s => H s x) (F₁ x - F₀ x) t := by
    have h1 : HasDerivAt (fun s : ℝ => (1 - s) • F₀ x) ((-1 : ℝ) • F₀ x) t :=
      ((hasDerivAt_id' t).const_sub 1).smul_const (F₀ x)
    have h2 : HasDerivAt (fun s : ℝ => s • F₁ x) ((1 : ℝ) • F₁ x) t :=
      (hasDerivAt_id' t).smul_const (F₁ x)
    exact (h1.add h2).congr_deriv (by
      ext i; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring)
  have hφ_deriv : HasDerivAt (fun s => φ (H s x))
      (∑ i : Fin n, pderiv i φ (H t x) * (F₁ x i - F₀ x i)) t := by
    have h : HasDerivAt (fun s => φ (H s x)) (fderiv ℝ φ (H t x) (F₁ x - F₀ x)) t :=
      (hφ (H t x)).hasFDerivAt.comp_hasDerivAt t hH_t_deriv
    refine h.congr_deriv ?_
    rw [fderiv_apply_eq_sum_pderiv]
    refine Finset.sum_congr rfl fun i _ => by simp only [Pi.sub_apply]; ring
  have hjac_deriv : ∀ r c, HasDerivAt (fun s => jac (H s) x r c)
      (pderiv c (fun y => F₁ y r - F₀ y r) x) t := by
    intro r c
    have heq : (fun s => jac (H s) x r c) =
        fun s => (1 - s) * jac F₀ x r c + s * jac F₁ x r c := by
      funext s; rw [affine_lin_homotopy_jac hF₀d hF₁d s x]; simp
    rw [heq]
    refine ((((hasDerivAt_id' t).const_sub 1).mul_const _).add
      ((hasDerivAt_id' t).mul_const _)).congr_deriv ?_
    rw [pderiv_sub c (differentiableAt_pi_apply (hF₁d x) r) (differentiableAt_pi_apply (hF₀d x) r)]
    simp only [jac]; ring
  have hdet_deriv : HasDerivAt (fun s => (jac (H s) x).det)
      (∑ i : Fin n, ∑ j : Fin n, (jac (H t) x).adjugate j i *
        pderiv j (fun y => F₁ y i - F₀ y i) x) t :=
    hasDerivAt_det hjac_deriv
  refine (hφ_deriv.mul hdet_deriv).congr_deriv ?_
  have hadj_diff : ∀ j i, DifferentiableAt ℝ (fun y => (jac (H t) y).adjugate j i) x := fun j i =>
    (contDiff_adjugate_entry hHt j i).differentiable (by simp) x
  have hdiff_sub : ∀ i, DifferentiableAt ℝ (fun y => F₁ y i - F₀ y i) x := fun i =>
    (differentiableAt_pi_apply (hF₁d x) i).sub (differentiableAt_pi_apply (hF₀d x) i)
  have hφH_diff : DifferentiableAt ℝ (fun y => φ (H t y)) x := (hφ (H t x)).comp x hHtdiff
  have hsum_diff : ∀ j, DifferentiableAt ℝ
      (fun y => ∑ i : Fin n, (jac (H t) y).adjugate j i * (F₁ y i - F₀ y i)) x := fun j =>
    DifferentiableAt.fun_sum fun i _ => (hadj_diff j i).fun_mul (hdiff_sub i)
  have hexpand : ∀ j : Fin n,
      pderiv j (fun y => φ (H t y) * ∑ i : Fin n, (jac (H t) y).adjugate j i * (F₁ y i - F₀ y i)) x =
        (∑ k : Fin n, pderiv k φ (H t x) * jac (H t) x k j) *
          (∑ i : Fin n, (jac (H t) x).adjugate j i * (F₁ x i - F₀ x i)) +
        φ (H t x) * ∑ i : Fin n, pderiv j (fun y => (jac (H t) y).adjugate j i) x * (F₁ x i - F₀ x i) +
        φ (H t x) * ∑ i : Fin n, (jac (H t) x).adjugate j i * pderiv j (fun y => F₁ y i - F₀ y i) x := by
    intro j
    rw [pderiv_mul j hφH_diff (hsum_diff j), pderiv_comp j (hφ (H t x)) hHtdiff,
      pderiv_sum _ _ (fun i y => (jac (H t) y).adjugate j i * (F₁ y i - F₀ y i))
        (fun i _ => (hadj_diff j i).fun_mul (hdiff_sub i))]
    have hinner : ∑ i : Fin n, pderiv j (fun y => (jac (H t) y).adjugate j i * (F₁ y i - F₀ y i)) x =
        (∑ i : Fin n, pderiv j (fun y => (jac (H t) y).adjugate j i) x * (F₁ x i - F₀ x i)) +
        (∑ i : Fin n, (jac (H t) x).adjugate j i * pderiv j (fun y => F₁ y i - F₀ y i) x) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => pderiv_mul j (hadj_diff j i) (hdiff_sub i)
    rw [hinner]; ring
  simp_rw [hexpand, Finset.sum_add_distrib]
  have hterm2 : ∑ j : Fin n,
      φ (H t x) * ∑ i : Fin n, pderiv j (fun y => (jac (H t) y).adjugate j i) x * (F₁ x i - F₀ x i) = 0 := by
    rw [← Finset.mul_sum, Finset.sum_comm]
    have h0 : ∑ i : Fin n, ∑ j : Fin n,
        pderiv j (fun y => (jac (H t) y).adjugate j i) x * (F₁ x i - F₀ x i) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [← Finset.sum_mul, piola_identity hHt i x, zero_mul]
    rw [h0, mul_zero]
  have hterm1 :
      ∑ j : Fin n, (∑ k : Fin n, pderiv k φ (H t x) * jac (H t) x k j) *
        (∑ i : Fin n, (jac (H t) x).adjugate j i * (F₁ x i - F₀ x i)) =
      (∑ i : Fin n, pderiv i φ (H t x) * (F₁ x i - F₀ x i)) * (jac (H t) x).det := by
    calc ∑ j : Fin n, (∑ k : Fin n, pderiv k φ (H t x) * jac (H t) x k j) *
            (∑ i : Fin n, (jac (H t) x).adjugate j i * (F₁ x i - F₀ x i))
        = ∑ i : Fin n, ∑ k : Fin n, pderiv k φ (H t x) * (F₁ x i - F₀ x i) *
            (∑ j : Fin n, jac (H t) x k j * (jac (H t) x).adjugate j i) := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          conv_lhs =>
            arg 2; ext k
            rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
          refine Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ i : Fin n, ∑ k : Fin n, pderiv k φ (H t x) * (F₁ x i - F₀ x i) *
            (if k = i then (jac (H t) x).det else 0) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
          have hma : (jac (H t) x * (jac (H t) x).adjugate) k i =
              if k = i then (jac (H t) x).det else 0 := by
            rw [Matrix.mul_adjugate]; simp [Matrix.one_apply]
          rw [← Matrix.mul_apply, hma]
      _ = (∑ i : Fin n, pderiv i φ (H t x) * (F₁ x i - F₀ x i)) * (jac (H t) x).det := by
          simp [Finset.sum_mul]
  have hterm3 :
      ∑ j : Fin n, φ (H t x) *
        ∑ i : Fin n, (jac (H t) x).adjugate j i * pderiv j (fun y => F₁ y i - F₀ y i) x =
      φ (H t x) * ∑ i : Fin n, ∑ j : Fin n,
        (jac (H t) x).adjugate j i * pderiv j (fun y => F₁ y i - F₀ y i) x := by
    rw [← Finset.mul_sum, Finset.sum_comm]
  rw [hterm1, hterm2, hterm3, add_zero]

private def approxDeg {n : ℕ} (r : ℝ) (F : Euc n → Euc n) (φ : Euc n → ℝ) : ℝ :=
  ∫ x : Euc n, Set.indicator (Metric.ball (0 : Euc n) r) (fun z => φ (F z) * (jac F z).det) x

private lemma approxDeg_lin_homotopy_eq {n : ℕ} {r : ℝ} (hr : 0 < r)
    {F₀ F₁ : Euc n → Euc n} (hF₀ : ContDiff ℝ ∞ F₀) (hF₁ : ContDiff ℝ ∞ F₁)
    {φ : Euc n → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hmiss : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ Metric.sphere (0 : Euc n) r,
      (1 - t) • F₀ x + t • F₁ x ∉ tsupport φ) :
    approxDeg r F₀ φ = approxDeg r F₁ φ := by
  let H : ℝ → Euc n → Euc n := fun t y => (1 - t) • F₀ y + t • F₁ y
  have hH_joint_cont : Continuous (fun p : ℝ × Euc n => H p.1 p.2) :=
    ((continuous_const.sub continuous_fst).smul (hF₀.continuous.comp continuous_snd)).add
      (continuous_fst.smul (hF₁.continuous.comp continuous_snd))
  let K_bdry : Set (ℝ × Euc n) := Set.Icc (0 : ℝ) 1 ×ˢ Metric.sphere (0 : Euc n) r
  have hK_bdry_comp : IsCompact K_bdry := isCompact_Icc.prod (isCompact_sphere 0 r)
  let O_miss : Set (ℝ × Euc n) := (fun p => H p.1 p.2) ⁻¹' (tsupport φ)ᶜ
  have hO_miss_open : IsOpen O_miss := (isClosed_tsupport φ).isOpen_compl.preimage hH_joint_cont
  have hK_sub_O : K_bdry ⊆ O_miss := fun ⟨t, x⟩ ⟨ht, hx⟩ => hmiss t ht x hx
  have hδ_ex : ∃ δ > 0, δ < r ∧
      ∀ t ∈ Set.Icc (-δ) (1 + δ), ∀ x ∈ Metric.closedBall (0 : Euc n) r,
        x ∉ Metric.closedBall (0 : Euc n) (r - δ) → H t x ∉ tsupport φ := by
    have hrad : ∀ p ∈ K_bdry, ∃ δ > 0, Metric.ball p.1 δ ×ˢ Metric.ball p.2 δ ⊆ O_miss := by
      intro p hp
      obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp hO_miss_open p (hK_sub_O hp)
      refine ⟨δ, hδ, fun q hq => hsub ?_⟩
      rw [Metric.mem_ball, Prod.dist_eq]
      exact max_lt (Metric.mem_ball.mp hq.1) (Metric.mem_ball.mp hq.2)
    choose δp hδp_pos hδp_sub using hrad
    have hcover : K_bdry ⊆ ⋃ p : K_bdry,
        Metric.ball p.1.1 (δp p.1 p.2 / 2) ×ˢ Metric.ball p.1.2 (δp p.1 p.2 / 2) := fun p hp =>
      Set.mem_iUnion.mpr ⟨⟨p, hp⟩,
        ⟨Metric.mem_ball_self (by linarith [hδp_pos p hp]),
         Metric.mem_ball_self (by linarith [hδp_pos p hp])⟩⟩
    obtain ⟨s, hs⟩ := hK_bdry_comp.elim_finite_subcover
      (fun p : K_bdry => Metric.ball p.1.1 (δp p.1 p.2 / 2) ×ˢ Metric.ball p.1.2 (δp p.1 p.2 / 2))
      (fun _ => Metric.isOpen_ball.prod Metric.isOpen_ball) hcover
    by_cases hne : s.Nonempty
    · let δ₀ : ℝ := s.inf' hne fun p => δp p.1 p.2 / 2
      have hδ₀_pos : 0 < δ₀ := (Finset.lt_inf'_iff hne).mpr fun p _ => by linarith [hδp_pos p.1 p.2]
      let δ : ℝ := min (δ₀ / 2) (r / 2)
      have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
      have hδ_lt_r : δ < r := lt_of_le_of_lt (min_le_right _ _) (by linarith)
      have hδ_lt_δ₀ : δ < δ₀ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
      refine ⟨δ, hδ_pos, hδ_lt_r, fun t ht x hxB hxnot => ?_⟩
      let t' : ℝ := max 0 (min 1 t)
      have ht'_mem : t' ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
      have hdt' : dist t t' ≤ δ := by
        rw [Real.dist_eq]
        have h1 : -δ ≤ t := ht.1
        have h2 : t ≤ 1 + δ := ht.2
        dsimp [t']
        by_cases hle0 : t ≤ 0
        · rw [min_eq_right (by linarith), max_eq_left hle0, sub_zero, abs_of_nonpos hle0]; linarith
        · by_cases hle1 : t ≤ 1
          · rw [min_eq_right hle1, max_eq_right (by linarith), sub_self, abs_zero]; linarith
          · rw [min_eq_left (by linarith), max_eq_right zero_le_one,
              abs_of_nonneg (by linarith)]; linarith
      have hdx_gt : r - δ < ‖x‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hxnot
      have hdx_pos : 0 < ‖x‖ := by linarith
      have hdx_le : ‖x‖ ≤ r := by simpa [Metric.mem_closedBall, dist_zero_right] using hxB
      let x' : Euc n := (r / ‖x‖) • x
      have hx'_mem : x' ∈ Metric.sphere (0 : Euc n) r := by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos (div_pos hr hdx_pos), div_mul_cancel₀ _ hdx_pos.ne']
      have hdx' : dist x x' < δ := by
        have heq : x - x' = (1 - r / ‖x‖) • x := by
          ext i; simp only [x', Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
        rw [dist_eq_norm, heq, norm_smul, Real.norm_eq_abs]
        have hle1 : 1 ≤ r / ‖x‖ := (one_le_div hdx_pos).mpr hdx_le
        rw [abs_of_nonpos (by linarith)]
        have : -(1 - r / ‖x‖) * ‖x‖ = r - ‖x‖ := by field_simp [hdx_pos.ne']; ring
        rw [this]; linarith
      have hmem := hs (show (t', x') ∈ K_bdry from ⟨ht'_mem, hx'_mem⟩)
      simp only [Set.mem_iUnion] at hmem
      obtain ⟨p, hp_s, ht'_b, hx'_b⟩ := hmem
      have hδ₀_le : δ₀ ≤ δp p.1 p.2 / 2 := Finset.inf'_le _ hp_s
      have ht_b : t ∈ Metric.ball p.1.1 (δp p.1 p.2) := by
        rw [Metric.mem_ball]
        have h1 := Metric.mem_ball.mp ht'_b
        linarith [dist_triangle t t' p.1.1]
      have hx_b : x ∈ Metric.ball p.1.2 (δp p.1 p.2) := by
        rw [Metric.mem_ball]
        have h1 := Metric.mem_ball.mp hx'_b
        linarith [dist_triangle x x' p.1.2]
      exact hδp_sub p.1 p.2 (show (t, x) ∈ Metric.ball p.1.1 (δp p.1 p.2) ×ˢ
        Metric.ball p.1.2 (δp p.1 p.2) from ⟨ht_b, hx_b⟩)
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      refine ⟨r / 2, by linarith, by linarith, fun t _ x hxB hxnot => ?_⟩
      have hdx_gt : r - r / 2 < ‖x‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hxnot
      have hdx_pos : 0 < ‖x‖ := by linarith
      have hne_K : K_bdry.Nonempty := by
        refine ⟨(0, (r / ‖x‖) • x), ⟨⟨le_rfl, zero_le_one⟩, ?_⟩⟩
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos (div_pos hr hdx_pos), div_mul_cancel₀ _ hdx_pos.ne']
      obtain ⟨p, hp⟩ := hne_K
      have hmem := hs hp
      simp [hne] at hmem
  obtain ⟨δ, hδ_pos, hδ_lt_r, hH_miss⟩ := hδ_ex
  let Φ_hom : ℝ → Euc n → ℝ := fun t y => φ (H t y) * (jac (H t) y).det
  let I : ℝ → ℝ := fun t => ∫ y : Euc n, Set.indicator (Metric.ball (0 : Euc n) r) (Φ_hom t) y
  have hF₀_c2 : ContDiff ℝ 2 F₀ := hF₀.of_le (WithTop.coe_le_coe.mpr le_top)
  have hF₁_c2 : ContDiff ℝ 2 F₁ := hF₁.of_le (WithTop.coe_le_coe.mpr le_top)
  have hI_deriv : ∀ t₀ ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt I 0 t₀ := by
    intro t₀ ht₀
    let s : Set ℝ := Metric.closedBall t₀ (δ / 2)
    have hs_nhds : s ∈ 𝓝 t₀ := Metric.closedBall_mem_nhds t₀ (by linarith)
    have hs_sub : s ⊆ Set.Icc (-δ) (1 + δ) := by
      have ht₀_b : 0 ≤ t₀ ∧ t₀ ≤ 1 := by simpa [Set.uIcc_of_le zero_le_one] using ht₀
      intro t ht
      have hdt : |t - t₀| ≤ δ / 2 := by simpa [s, Metric.mem_closedBall, Real.dist_eq] using ht
      have h1 := abs_le.mp hdt
      exact ⟨by linarith, by linarith⟩
    let V : ℝ → Fin n → Euc n → ℝ := fun t j y =>
      φ (H t y) * ∑ i : Fin n, (jac (H t) y).adjugate j i * (F₁ y i - F₀ y i)
    let F' : ℝ → Euc n → ℝ := fun t y =>
      Set.indicator (Metric.ball (0 : Euc n) r) (fun z => ∑ j : Fin n, pderiv j (V t j) z) y
    have hV_c1 : ∀ t : ℝ, ∀ j : Fin n, ContDiff ℝ 1 (V t j) := by
      intro t j
      have hHt_c2 : ContDiff ℝ 2 (H t) := (hF₀_c2.const_smul (1 - t)).add (hF₁_c2.const_smul t)
      refine ((hφ.of_le (by simp)).comp (hHt_c2.of_le (by simp))).mul ?_
      refine ContDiff.sum fun i _ => (contDiff_adjugate_entry hHt_c2 j i).mul ?_
      exact (((contDiff_apply ℝ ℝ i).comp hF₁).sub ((contDiff_apply ℝ ℝ i).comp hF₀)).of_le (by simp)
    have hΦ_hom_c1 : ∀ t : ℝ, ContDiff ℝ 1 (Φ_hom t) := by
      intro t
      have hHt_cd : ContDiff ℝ ∞ (H t) := (hF₀.const_smul (1 - t)).add (hF₁.const_smul t)
      exact ((hφ.comp hHt_cd).mul (contDiff_det_jac hHt_cd)).of_le (by simp)
    have hF_cut_prop : ∀ t ∈ s,
        ContDiff ℝ 1 (Set.indicator (Metric.ball (0 : Euc n) r) (Φ_hom t)) ∧
        HasCompactSupport (Set.indicator (Metric.ball (0 : Euc n) r) (Φ_hom t)) := by
      intro t ht
      obtain ⟨h1, h2, _, _⟩ := contDiff_cutoff_ball (ρ := r - δ) (r := r) (by linarith)
        (hΦ_hom_c1 t) (fun y hyb hynot => by
          have h0 : φ (H t y) = 0 := image_eq_zero_of_notMem_tsupport
            (hH_miss t (hs_sub ht) y (Metric.ball_subset_closedBall hyb) hynot)
          simp only [Φ_hom, h0, zero_mul])
      exact ⟨h1, h2⟩
    have hV_cut_prop : ∀ t ∈ s, ∀ j : Fin n,
        ContDiff ℝ 1 (Set.indicator (Metric.ball (0 : Euc n) r) (V t j)) ∧
        HasCompactSupport (Set.indicator (Metric.ball (0 : Euc n) r) (V t j)) ∧
        (∀ k y, pderiv k (Set.indicator (Metric.ball (0 : Euc n) r) (V t j)) y =
          Set.indicator (Metric.ball (0 : Euc n) r) (pderiv k (V t j)) y) := by
      intro t ht j
      obtain ⟨h1, h2, _, h4⟩ := contDiff_cutoff_ball (ρ := r - δ) (r := r) (by linarith)
        (hV_c1 t j) (fun y hyb hynot => by
          have h0 : φ (H t y) = 0 := image_eq_zero_of_notMem_tsupport
            (hH_miss t (hs_sub ht) y (Metric.ball_subset_closedBall hyb) hynot)
          simp only [V, h0, zero_mul])
      exact ⟨h1, h2, h4⟩
    have hF'_eq_sum : ∀ t ∈ s, ∀ y : Euc n,
        F' t y = ∑ j : Fin n, pderiv j (Set.indicator (Metric.ball (0 : Euc n) r) (V t j)) y := by
      intro t ht y
      by_cases hy : y ∈ Metric.ball (0 : Euc n) r
      · simp_rw [F', Set.indicator_of_mem hy, (hV_cut_prop t ht _).2.2 _ y, Set.indicator_of_mem hy]
      · simp_rw [F', Set.indicator_of_notMem hy, (hV_cut_prop t ht _).2.2 _ y,
          Set.indicator_of_notMem hy, Finset.sum_const_zero]
    let dΦ_joint : ℝ × Euc n → ℝ := fun p =>
      (∑ i : Fin n, pderiv i φ (H p.1 p.2) * (F₁ p.2 i - F₀ p.2 i)) * (jac (H p.1) p.2).det +
      φ (H p.1 p.2) * ∑ i : Fin n, ∑ j : Fin n,
        (jac (H p.1) p.2).adjugate j i * pderiv j (fun z => F₁ z i - F₀ z i) p.2
    have hjacH_joint_cont : ∀ r' c', Continuous (fun p : ℝ × Euc n => jac (H p.1) p.2 r' c') := by
      intro r' c'
      have heq : (fun p : ℝ × Euc n => jac (H p.1) p.2 r' c') =
          fun p => (1 - p.1) * jac F₀ p.2 r' c' + p.1 * jac F₁ p.2 r' c' := by
        funext p
        rw [affine_lin_homotopy_jac (hF₀.differentiable (by simp)) (hF₁.differentiable (by simp)) p.1 p.2]
        simp
      rw [heq]
      exact ((continuous_const.sub continuous_fst).mul
        ((contDiff_jac_entry hF₀_c2 r' c').continuous.comp continuous_snd)).add
        (continuous_fst.mul ((contDiff_jac_entry hF₁_c2 r' c').continuous.comp continuous_snd))
    have hdetH_joint_cont : Continuous (fun p : ℝ × Euc n => (jac (H p.1) p.2).det) := by
      have heq : (fun p : ℝ × Euc n => (jac (H p.1) p.2).det) =
          fun p => ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℝ) *
            ∏ r' : Fin n, jac (H p.1) p.2 r' (σ r') := by
        funext p; exact det_eq_sum_row_prod (jac (H p.1) p.2)
      rw [heq]
      exact continuous_finsetSum _ fun σ _ => continuous_const.mul
        (continuous_finsetProd _ fun r' _ => hjacH_joint_cont r' (σ r'))
    have hadjH_joint_cont : ∀ j i, Continuous (fun p : ℝ × Euc n => (jac (H p.1) p.2).adjugate j i) := by
      intro j i
      have heq : (fun p : ℝ × Euc n => (jac (H p.1) p.2).adjugate j i) =
          fun p => ∑ σ : Equiv.Perm (Fin n),
            if σ i = j then (Equiv.Perm.sign σ : ℝ) *
              ∏ r' ∈ Finset.univ.erase i, jac (H p.1) p.2 r' (σ r')
            else 0 := by
        funext p; exact adjugate_eq_sum_perm (jac (H p.1) p.2) j i
      rw [heq]
      refine continuous_finsetSum _ fun σ _ => ?_
      split_ifs
      · exact continuous_const.mul (continuous_finsetProd _ fun r' _ => hjacH_joint_cont r' (σ r'))
      · exact continuous_const
    have hdΦ_cont : Continuous dΦ_joint := by
      refine ((continuous_finsetSum _ fun i _ =>
        (((contDiff_pderiv_infty i hφ).continuous.comp hH_joint_cont).mul
          ((((continuous_apply i).comp hF₁.continuous).sub
            ((continuous_apply i).comp hF₀.continuous)).comp continuous_snd))).mul
        hdetH_joint_cont).add ?_
      refine (hφ.continuous.comp hH_joint_cont).mul
        (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
          (hadjH_joint_cont j i).mul ?_)
      have hcd : ContDiff ℝ ∞ (fun z => F₁ z i - F₀ z i) :=
        ((contDiff_apply ℝ ℝ i).comp hF₁).sub ((contDiff_apply ℝ ℝ i).comp hF₀)
      exact (contDiff_pderiv_infty j hcd).continuous.comp continuous_snd
    have hF'_eq_dΦ : ∀ t y,
        HasDerivAt (fun τ => Set.indicator (Metric.ball (0 : Euc n) r) (Φ_hom τ) y) (F' t y) t ∧
        (y ∈ Metric.ball (0 : Euc n) r → F' t y = dΦ_joint (t, y)) := by
      intro t y
      by_cases hy : y ∈ Metric.ball (0 : Euc n) r
      · have hfun : (fun τ => Set.indicator (Metric.ball (0 : Euc n) r) (Φ_hom τ) y) =
            fun τ => Φ_hom τ y := funext fun τ => Set.indicator_of_mem hy _
        rw [hfun]
        have hd1 := sum_pderiv_lin_homotopy_vec hF₀_c2 hF₁_c2 (hφ.differentiable (by simp)) t y
        have hF'_val : F' t y = ∑ j : Fin n, pderiv j (V t j) y := Set.indicator_of_mem hy _
        rw [hF'_val]
        have hd2 : HasDerivAt (fun τ => Φ_hom τ y) (dΦ_joint (t, y)) t := by
          have hH_t_deriv : HasDerivAt (fun τ => H τ y) (F₁ y - F₀ y) t := by
            have h1 : HasDerivAt (fun τ : ℝ => (1 - τ) • F₀ y) ((-1 : ℝ) • F₀ y) t :=
              ((hasDerivAt_id' t).const_sub 1).smul_const (F₀ y)
            have h2 : HasDerivAt (fun τ : ℝ => τ • F₁ y) ((1 : ℝ) • F₁ y) t :=
              (hasDerivAt_id' t).smul_const (F₁ y)
            exact (h1.add h2).congr_deriv (by
              ext i; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring)
          have hφ_deriv : HasDerivAt (fun τ => φ (H τ y))
              (∑ i : Fin n, pderiv i φ (H t y) * (F₁ y i - F₀ y i)) t := by
            have h := ((hφ.differentiable (by simp)) (H t y)).hasFDerivAt.comp_hasDerivAt t hH_t_deriv
            refine h.congr_deriv ?_
            rw [fderiv_apply_eq_sum_pderiv]
            refine Finset.sum_congr rfl fun i _ => by simp only [Pi.sub_apply]; ring
          have hjac_deriv : ∀ r' c', HasDerivAt (fun τ => jac (H τ) y r' c')
              (pderiv c' (fun z => F₁ z r' - F₀ z r') y) t := by
            intro r' c'
            have heq : (fun τ => jac (H τ) y r' c') =
                fun τ => (1 - τ) * jac F₀ y r' c' + τ * jac F₁ y r' c' := by
              funext τ
              rw [affine_lin_homotopy_jac (hF₀.differentiable (by simp)) (hF₁.differentiable (by simp)) τ y]
              simp
            rw [heq]
            refine ((((hasDerivAt_id' t).const_sub 1).mul_const _).add
              ((hasDerivAt_id' t).mul_const _)).congr_deriv ?_
            rw [pderiv_sub c' (differentiableAt_pi_apply (hF₁.differentiable (by simp) y) r')
              (differentiableAt_pi_apply (hF₀.differentiable (by simp) y) r')]
            simp only [jac]; ring
          exact (hφ_deriv.mul (hasDerivAt_det hjac_deriv))
        exact ⟨hd1, fun _ => hd1.unique hd2⟩
      · have h0 : (fun τ => Set.indicator (Metric.ball (0 : Euc n) r) (Φ_hom τ) y) = fun _ => 0 :=
          funext fun τ => Set.indicator_of_notMem hy _
        rw [h0]
        simp only [F', Set.indicator_of_notMem hy]
        exact ⟨hasDerivAt_const t (0 : ℝ), fun h => absurd h hy⟩
    have hB_comp : IsCompact (Metric.closedBall (0 : Euc n) r) := isCompact_closedBall 0 r
    obtain ⟨C, hC⟩ := ((isCompact_closedBall t₀ (δ / 2)).prod hB_comp).exists_bound_of_continuousOn
      hdΦ_cont.norm.continuousOn
    let bound : Euc n → ℝ := Set.indicator (Metric.closedBall (0 : Euc n) r) (fun _ => max C 0)
    have hbound_int : Integrable bound volume :=
      (integrableOn_const (hs := hB_comp.measure_lt_top.ne)).integrable_indicator
        hB_comp.isClosed.measurableSet
    have ht₀_s : t₀ ∈ s := Metric.mem_closedBall_self (by linarith)
    have hmain_deriv := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun τ y => Set.indicator (Metric.ball (0 : Euc n) r) (Φ_hom τ) y)
      (F' := F') (bound := bound) (x₀ := t₀) (s := s) hs_nhds
      (Filter.eventually_of_mem hs_nhds fun t ht =>
        ((hF_cut_prop t ht).1.continuous.integrable_of_hasCompactSupport
          (hF_cut_prop t ht).2).aestronglyMeasurable)
      ((hF_cut_prop t₀ ht₀_s).1.continuous.integrable_of_hasCompactSupport (hF_cut_prop t₀ ht₀_s).2)
      (by
        have hsum_meas : F' t₀ = fun y =>
            ∑ j : Fin n, pderiv j (Set.indicator (Metric.ball (0 : Euc n) r) (V t₀ j)) y :=
          funext (hF'_eq_sum t₀ ht₀_s)
        rw [hsum_meas]
        exact (continuous_finsetSum _ fun j _ =>
          (contDiff_pderiv (m := 0) j (hV_cut_prop t₀ ht₀_s j).1).continuous).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun y t ht => by
        dsimp only [bound]
        by_cases hy : y ∈ Metric.ball (0 : Euc n) r
        · rw [(hF'_eq_dΦ t y).2 hy, Set.indicator_of_mem (Metric.ball_subset_closedBall hy)]
          have hle := hC (t, y) ⟨ht, Metric.ball_subset_closedBall hy⟩
          rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at hle
          exact le_trans hle (le_max_left C 0)
        · simp only [F', Set.indicator_of_notMem hy, norm_zero]
          by_cases hyB : y ∈ Metric.closedBall (0 : Euc n) r
          · rw [Set.indicator_of_mem hyB]; exact le_max_right C 0
          · rw [Set.indicator_of_notMem hyB])
      hbound_int
      (Filter.Eventually.of_forall fun y t _ => (hF'_eq_dΦ t y).1)
    have hint_F'_zero : ∫ y : Euc n, F' t₀ y = 0 := by
      have heq_f : F' t₀ = fun y =>
          ∑ j : Fin n, pderiv j (Set.indicator (Metric.ball (0 : Euc n) r) (V t₀ j)) y :=
        funext (hF'_eq_sum t₀ ht₀_s)
      rw [heq_f, MeasureTheory.integral_finsetSum Finset.univ (fun j _ =>
        ((contDiff_pderiv (m := 0) j (hV_cut_prop t₀ ht₀_s j).1).continuous).integrable_of_hasCompactSupport
          (hasCompactSupport_pderiv j (hV_cut_prop t₀ ht₀_s j).2.1))]
      exact Finset.sum_eq_zero fun j _ =>
        integral_pderiv_eq_zero j (hV_cut_prop t₀ ht₀_s j).1 (hV_cut_prop t₀ ht₀_s j).2.1
    rw [hint_F'_zero] at hmain_deriv
    exact hmain_deriv.2
  have hI_eq : I 1 = I 0 := by
    have hftc := intervalIntegral.integral_deriv_eq_sub
      (f := I) (a := (0 : ℝ)) (b := (1 : ℝ))
      (fun t ht => (hI_deriv t ht).differentiableAt)
      (by
        have h0 : Set.EqOn (deriv I) (fun _ => (0 : ℝ)) (Set.uIcc (0 : ℝ) 1) :=
          fun t ht => (hI_deriv t ht).deriv
        exact (intervalIntegrable_const (c := (0 : ℝ))).congr
          (fun t ht => (h0 (Set.uIoc_subset_uIcc ht)).symm))
    have hzero : ∫ t in (0 : ℝ)..1, deriv I t = 0 := by
      have h0 : Set.EqOn (deriv I) (fun _ => (0 : ℝ)) (Set.uIcc (0 : ℝ) 1) :=
        fun t ht => (hI_deriv t ht).deriv
      rw [intervalIntegral.integral_congr h0]
      simp
    linarith
  have hI0 : I 0 = approxDeg r F₀ φ := by
    dsimp [I, approxDeg, Φ_hom, H]; simp
  have hI1 : I 1 = approxDeg r F₁ φ := by
    dsimp [I, approxDeg, Φ_hom, H]; simp
  linarith

private def scaledBump (n : ℕ) (y : Euc n) (δ : ℝ) (z : Euc n) : ℝ :=
  (δ⁻¹) ^ n * stdBump n (δ⁻¹ • (z - y))

private lemma scaledBump_contDiff (n : ℕ) (y : Euc n) (δ : ℝ) :
    ContDiff ℝ ∞ (scaledBump n y δ) :=
  contDiff_const.mul ((stdBump_contDiff n).comp
    ((contDiff_id.sub contDiff_const).const_smul δ⁻¹))

private lemma scaledBump_continuous_left (n : ℕ) (δ : ℝ) (z : Euc n) :
    Continuous (fun y : Euc n => scaledBump n y δ z) :=
  continuous_const.mul ((stdBump_contDiff n).continuous.comp
    ((continuous_const.sub continuous_id).const_smul δ⁻¹))

private lemma scaledBump_nonneg (n : ℕ) (y : Euc n) {δ : ℝ} (hδ : 0 < δ) (z : Euc n) :
    0 ≤ scaledBump n y δ z :=
  mul_nonneg (pow_nonneg (inv_nonneg.mpr hδ.le) n) (stdBump_nonneg n _)

private lemma scaledBump_tsupport_subset (n : ℕ) (y : Euc n) {δ : ℝ} (hδ : 0 < δ) :
    tsupport (scaledBump n y δ) ⊆ Metric.ball y δ := by
  have hsupp : Function.support (scaledBump n y δ) ⊆ Metric.closedBall y (δ / 2) := by
    intro z hz
    have hcb : cubeBump (0 : Euc n) (1 / 4) (1 / 2) (by norm_num) (by norm_num)
        (δ⁻¹ • (z - y)) ≠ 0 := by
      intro h0
      apply hz
      rw [scaledBump, stdBump, h0, mul_zero, mul_zero]
    have hmem : δ⁻¹ • (z - y) ∈ Metric.closedBall (0 : Euc n) (1 / 2) :=
      tsupport_cubeBump_subset (0 : Euc n) (1 / 4) (1 / 2) (by norm_num) (by norm_num)
        (subset_tsupport _ hcb)
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_inv, abs_of_pos hδ] at hmem
    rw [Metric.mem_closedBall, dist_eq_norm]
    have := mul_le_mul_of_nonneg_left hmem hδ.le
    rw [← mul_assoc, mul_inv_cancel₀ hδ.ne', one_mul] at this
    linarith
  exact (closure_minimal hsupp Metric.isClosed_closedBall).trans
    (Metric.closedBall_subset_ball (by linarith))

private lemma scaledBump_integral_right (n : ℕ) (y : Euc n) {δ : ℝ} (hδ : 0 < δ) :
    ∫ z : Euc n, scaledBump n y δ z = 1 := by
  let T : Euc n → Euc n := fun u => y + δ • u
  have hT_cd : ContDiff ℝ ∞ T := contDiff_const.add (contDiff_id.const_smul δ)
  have hT_inj : Set.InjOn T Set.univ := fun u₁ _ u₂ _ h => by
    have h1 : δ • u₁ = δ • u₂ := add_left_cancel h
    exact smul_right_injective (Euc n) hδ.ne' h1
  have hT_img : T '' Set.univ = Set.univ := by
    ext z; simp only [Set.mem_image, Set.mem_univ, true_and, iff_true]
    exact ⟨δ⁻¹ • (z - y), by simp [T, smul_smul, mul_inv_cancel₀ hδ.ne']⟩
  have hdet : ∀ u : Euc n, |(fderiv ℝ T u).det| = δ ^ n := by
    intro u
    have hfd : fderiv ℝ T u = δ • ContinuousLinearMap.id ℝ (Euc n) := by
      have h1 : HasFDerivAt T (δ • ContinuousLinearMap.id ℝ (Euc n)) u := by
        simpa [T] using (hasFDerivAt_const y u).add ((hasFDerivAt_id (𝕜 := ℝ) u).const_smul δ)
      exact h1.fderiv
    rw [hfd]
    change |LinearMap.det (δ • LinearMap.id : Euc n →ₗ[ℝ] Euc n)| = δ ^ n
    rw [LinearMap.det_smul, LinearMap.det_id, mul_one, Module.finrank_fin_fun,
      abs_of_pos (pow_pos hδ n)]
  have hcov := MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul
    (s := Set.univ) (f := T) (f' := fderiv ℝ T) volume MeasurableSet.univ
    (fun u _ => (hT_cd.differentiable (by simp) u).hasFDerivAt.hasFDerivWithinAt)
    hT_inj (scaledBump n y δ)
  rw [hT_img, MeasureTheory.setIntegral_univ, MeasureTheory.setIntegral_univ] at hcov
  rw [hcov]
  have hfun : (fun u : Euc n => |(fderiv ℝ T u).det| • scaledBump n y δ (T u)) = stdBump n := by
    funext u
    rw [hdet u, smul_eq_mul]
    simp only [scaledBump, T, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hδ.ne', one_smul]
    rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hδ.ne', one_pow, one_mul]
  rw [hfun, stdBump_integral]

private lemma scaledBump_integral_left (n : ℕ) (z : Euc n) {δ : ℝ} (hδ : 0 < δ) :
    ∫ y : Euc n, scaledBump n y δ z = 1 := by
  let T : Euc n → Euc n := fun u => z - δ • u
  have hT_cd : ContDiff ℝ ∞ T := contDiff_const.sub (contDiff_id.const_smul δ)
  have hT_inj : Set.InjOn T Set.univ := fun u₁ _ u₂ _ h => by
    have h1 : δ • u₁ = δ • u₂ := sub_right_injective h
    exact smul_right_injective (Euc n) hδ.ne' h1
  have hT_img : T '' Set.univ = Set.univ := by
    ext y; simp only [Set.mem_image, Set.mem_univ, true_and, iff_true]
    exact ⟨δ⁻¹ • (z - y), by simp [T, smul_smul, mul_inv_cancel₀ hδ.ne']⟩
  have hdet : ∀ u : Euc n, |(fderiv ℝ T u).det| = δ ^ n := by
    intro u
    have hfd : fderiv ℝ T u = (-δ) • ContinuousLinearMap.id ℝ (Euc n) := by
      have h1 : HasFDerivAt T ((-δ) • ContinuousLinearMap.id ℝ (Euc n)) u := by
        simpa [T, neg_smul] using (hasFDerivAt_const z u).sub ((hasFDerivAt_id (𝕜 := ℝ) u).const_smul δ)
      exact h1.fderiv
    rw [hfd]
    change |LinearMap.det ((-δ) • LinearMap.id : Euc n →ₗ[ℝ] Euc n)| = δ ^ n
    rw [LinearMap.det_smul, LinearMap.det_id, mul_one, Module.finrank_fin_fun,
      abs_pow, abs_neg, abs_of_pos hδ]
  have hcov := MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul
    (s := Set.univ) (f := T) (f' := fderiv ℝ T) volume MeasurableSet.univ
    (fun u _ => (hT_cd.differentiable (by simp) u).hasFDerivAt.hasFDerivWithinAt)
    hT_inj (fun y => scaledBump n y δ z)
  rw [hT_img, MeasureTheory.setIntegral_univ, MeasureTheory.setIntegral_univ] at hcov
  rw [hcov]
  have hfun : (fun u : Euc n => |(fderiv ℝ T u).det| • scaledBump n (T u) δ z) = stdBump n := by
    funext u
    rw [hdet u, smul_eq_mul]
    simp only [scaledBump, T, sub_sub_cancel, smul_smul, inv_mul_cancel₀ hδ.ne', one_smul]
    rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hδ.ne', one_pow, one_mul]
  rw [hfun, stdBump_integral]

private lemma approxDeg_scaledBump_eq_std {n : ℕ} {R : ℝ} (hR : 0 < R)
    {F : Euc n → Euc n} (hF : ContDiff ℝ ∞ F)
    {y : Euc n} {δ : ℝ} (hδ : 0 < δ)
    (hfar : ∀ x ∈ Metric.sphere (0 : Euc n) R, ‖y‖ + max 1 δ + 2 ≤ ‖F x‖) :
    approxDeg R F (scaledBump n y δ) = approxDeg R F (stdBump n) := by
  let F₁ : Euc n → Euc n := fun x => F x - y
  let F₂ : Euc n → Euc n := fun x => δ⁻¹ • (F x - y)
  have hF₁ : ContDiff ℝ ∞ F₁ := hF.sub contDiff_const
  have hF₂ : ContDiff ℝ ∞ F₂ := hF₁.const_smul δ⁻¹
  have hstep1 : approxDeg R F (stdBump n) = approxDeg R F₁ (stdBump n) := by
    refine approxDeg_lin_homotopy_eq hR hF hF₁ (stdBump_contDiff n) fun t ht x hx hmem => ?_
    have hlt : ‖(1 - t) • F x + t • F₁ x‖ < 1 := by
      have := stdBump_tsupport_subset n hmem
      simpa [Metric.mem_ball, dist_zero_right] using this
    have heq : (1 - t) • F x + t • F₁ x = F x - t • y := by
      ext i; simp only [F₁, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [heq] at hlt
    have h1 : ‖F x‖ - ‖t • y‖ ≤ ‖F x - t • y‖ := norm_sub_norm_le (F x) (t • y)
    have hty : ‖t • y‖ ≤ ‖y‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
      exact mul_le_of_le_one_left (norm_nonneg y) ht.2
    have hfx := hfar x hx
    have hm : (1 : ℝ) ≤ max 1 δ := le_max_left 1 δ
    linarith
  have hstep2 : approxDeg R F₁ (stdBump n) = approxDeg R F₂ (stdBump n) := by
    refine approxDeg_lin_homotopy_eq hR hF₁ hF₂ (stdBump_contDiff n) fun t ht x hx hmem => ?_
    have hlt : ‖(1 - t) • F₁ x + t • F₂ x‖ < 1 := by
      have := stdBump_tsupport_subset n hmem
      simpa [Metric.mem_ball, dist_zero_right] using this
    have heq : (1 - t) • F₁ x + t • F₂ x = ((1 - t) + t * δ⁻¹) • F₁ x := by
      ext i; simp only [F₂, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [heq, norm_smul, Real.norm_eq_abs] at hlt
    have hc_pos : 0 < (1 - t) + t * δ⁻¹ := by
      have : 0 ≤ (1 - t) := sub_nonneg.mpr ht.2
      have : 0 ≤ t * δ⁻¹ := mul_nonneg ht.1 (inv_nonneg.mpr hδ.le)
      by_cases ht0 : t = 0
      · subst ht0; norm_num
      · have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
        linarith [mul_pos htpos (inv_pos.mpr hδ)]
    rw [abs_of_pos hc_pos] at hlt
    have hc_ge : min 1 δ⁻¹ ≤ (1 - t) + t * δ⁻¹ := by
      have h1 : (1 - t) * min 1 δ⁻¹ ≤ (1 - t) * 1 :=
        mul_le_mul_of_nonneg_left (min_le_left _ _) (sub_nonneg.mpr ht.2)
      have h2 : t * min 1 δ⁻¹ ≤ t * δ⁻¹ :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) ht.1
      linarith
    have hF1_ge : max 1 δ + 2 ≤ ‖F₁ x‖ := by
      have hsub := norm_sub_norm_le (F x) y
      have hfx := hfar x hx
      dsimp [F₁]
      linarith
    have hprod_ge : 1 ≤ min 1 δ⁻¹ * max 1 δ := by
      rcases le_total 1 δ with hle | hge
      · rw [max_eq_right hle, min_eq_right ((inv_le_one₀ hδ).mpr hle), inv_mul_cancel₀ hδ.ne']
      · rw [max_eq_left hge, min_eq_left ((one_le_inv₀ hδ).mpr hge), mul_one]
    have hmin_pos : 0 < min 1 δ⁻¹ := lt_min zero_lt_one (inv_pos.mpr hδ)
    have hmul : min 1 δ⁻¹ * max 1 δ ≤ ((1 - t) + t * δ⁻¹) * ‖F₁ x‖ :=
      mul_le_mul hc_ge (by linarith) (le_trans zero_le_one (le_max_left 1 δ)) hc_pos.le
    linarith
  have hstep3 : approxDeg R F₂ (stdBump n) = approxDeg R F (scaledBump n y δ) := by
    unfold approxDeg
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ Metric.ball (0 : Euc n) R
    · simp only [Set.indicator_of_mem hx, scaledBump]
      have hjac2 : jac F₂ x = δ⁻¹ • jac F x := by
        have hF2_eq : F₂ = (fun w : Euc n => δ⁻¹ • (w - y)) ∘ F := rfl
        have hA_diff : DifferentiableAt ℝ (fun w : Euc n => δ⁻¹ • (w - y)) (F x) :=
          ((differentiableAt_id.sub (differentiableAt_const y)).const_smul δ⁻¹)
        rw [hF2_eq, jac_comp hA_diff (hF.differentiable (by simp) x)]
        have hjacA : jac (fun w : Euc n => δ⁻¹ • (w - y)) (F x) = δ⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) := by
          ext i j
          simp only [jac, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
          change pderiv j (fun w : Euc n => δ⁻¹ * (w i - y i)) (F x) = _
          have hcoord : DifferentiableAt ℝ (fun w : Euc n => w i) (F x) :=
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).differentiableAt
          have hsub_d : DifferentiableAt ℝ (fun w : Euc n => w i - y i) (F x) :=
            hcoord.fun_sub (differentiableAt_const (y i))
          rw [pderiv_const_mul j δ⁻¹ hsub_d, pderiv_sub j hcoord (differentiableAt_const (y i)),
            pderiv_coord, pderiv_const, sub_zero]
        rw [hjacA, Matrix.smul_mul, Matrix.one_mul]
      rw [hjac2, Matrix.det_smul, Fintype.card_fin]
      dsimp [F₂, F₁]
      ring
    · simp only [Set.indicator_of_notMem hx]
  linarith

private lemma approxDeg_eq_integral_mul_std {n : ℕ} {R M : ℝ} (hR : 0 < R) (_hM : 1 ≤ M)
    {F : Euc n → Euc n} (hF : ContDiff ℝ ∞ F)
    {ψ : Euc n → ℝ} (hψ_cont : Continuous ψ) (hψ_supp : tsupport ψ ⊆ Metric.ball (0 : Euc n) M)
    (hfar : ∀ x ∈ Metric.sphere (0 : Euc n) R, M + 5 ≤ ‖F x‖) :
    approxDeg R F ψ = (∫ y : Euc n, ψ y) * approxDeg R F (stdBump n) := by
  have hψ_cs : HasCompactSupport ψ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 M)
      ((subset_tsupport ψ).trans (hψ_supp.trans Metric.ball_subset_closedBall))
  have hψ_uc : UniformContinuous ψ := hψ_cs.uniformContinuous_of_continuous hψ_cont
  have hdet_cont : Continuous (fun x => (jac F x).det) := (contDiff_det_jac hF).continuous
  obtain ⟨Cdet, hCdet⟩ := (isCompact_closedBall (0 : Euc n) R).exists_bound_of_continuousOn
    hdet_cont.continuousOn
  let C : ℝ := (max Cdet 0) * (volume (Metric.closedBall (0 : Euc n) R)).toReal + 1
  have hC_pos : 0 < C := by
    have h1 : 0 ≤ (max Cdet 0) * (volume (Metric.closedBall (0 : Euc n) R)).toReal :=
      mul_nonneg (le_max_right _ _) ENNReal.toReal_nonneg
    linarith
  have hdiff_small : ∀ ε > 0, |approxDeg R F ψ - (∫ y : Euc n, ψ y) * approxDeg R F (stdBump n)| ≤ ε * C := by
    intro ε hε
    obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.uniformContinuous_iff.mp hψ_uc ε hε
    let δ : ℝ := min δ₀ 1
    have hδ_pos : 0 < δ := lt_min hδ₀_pos zero_lt_one
    have hδ_le1 : δ ≤ 1 := min_le_right _ _
    let ψδ : Euc n → ℝ := fun z => ∫ y : Euc n, ψ y * scaledBump n y δ z
    have hψδ_close : ∀ z : Euc n, |ψδ z - ψ z| ≤ ε := by
      intro z
      have hsc_left : HasCompactSupport (fun y : Euc n => scaledBump n y δ z) := by
        refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall z δ) fun y hy => ?_
        have hmem : z ∈ Metric.ball y δ :=
          scaledBump_tsupport_subset n y hδ_pos (subset_tsupport _ hy)
        rw [Metric.mem_ball, dist_comm] at hmem
        exact Metric.mem_closedBall.mpr hmem.le
      have hint1 : Integrable (fun y : Euc n => ψ y * scaledBump n y δ z) volume :=
        (hψ_cont.mul (scaledBump_continuous_left n δ z)).integrable_of_hasCompactSupport
          hψ_cs.mul_right
      have hint2 : Integrable (fun y : Euc n => ψ z * scaledBump n y δ z) volume :=
        (continuous_const.mul (scaledBump_continuous_left n δ z)).integrable_of_hasCompactSupport
          hsc_left.mul_left
      have hsub_eq : ψδ z - ψ z = ∫ y : Euc n, (ψ y - ψ z) * scaledBump n y δ z := by
        have h1 : ψ z = ∫ y : Euc n, ψ z * scaledBump n y δ z := by
          rw [MeasureTheory.integral_const_mul, scaledBump_integral_left n z hδ_pos, mul_one]
        conv_lhs => rw [h1]
        dsimp only [ψδ]
        rw [← MeasureTheory.integral_sub hint1 hint2]
        refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y => by ring)
      rw [hsub_eq]
      have hbound : ∀ y : Euc n, ‖(ψ y - ψ z) * scaledBump n y δ z‖ ≤ ε * scaledBump n y δ z := by
        intro y
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (scaledBump_nonneg n y hδ_pos z)]
        by_cases hsb : scaledBump n y δ z = 0
        · simp [hsb]
        · have hmem : z ∈ Metric.ball y δ :=
            scaledBump_tsupport_subset n y hδ_pos (subset_tsupport _ hsb)
          have hlt : dist y z < δ₀ := by
            rw [Metric.mem_ball, dist_comm] at hmem
            exact lt_of_lt_of_le hmem (min_le_left _ _)
          have hclose := hδ₀ hlt
          rw [Real.dist_eq] at hclose
          exact mul_le_mul_of_nonneg_right hclose.le (scaledBump_nonneg n y hδ_pos z)
      have hint_rhs : Integrable (fun y : Euc n => ε * scaledBump n y δ z) volume :=
        (continuous_const.mul (scaledBump_continuous_left n δ z)).integrable_of_hasCompactSupport
          hsc_left.mul_left
      calc |∫ y : Euc n, (ψ y - ψ z) * scaledBump n y δ z|
          = ‖∫ y : Euc n, (ψ y - ψ z) * scaledBump n y δ z‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∫ y : Euc n, ‖(ψ y - ψ z) * scaledBump n y δ z‖ :=
            MeasureTheory.norm_integral_le_integral_norm _
        _ ≤ ∫ y : Euc n, ε * scaledBump n y δ z :=
            MeasureTheory.integral_mono
              ((hint1.sub hint2).congr (Filter.Eventually.of_forall fun y => by
                simp only [Pi.sub_apply]; ring)).norm
              hint_rhs hbound
        _ = ε := by rw [MeasureTheory.integral_const_mul, scaledBump_integral_left n z hδ_pos, mul_one]
    have hψδ_eq : approxDeg R F ψδ = (∫ y : Euc n, ψ y) * approxDeg R F (stdBump n) := by
      let G : Euc n → Euc n → ℝ := fun x y =>
        Set.indicator (Metric.ball (0 : Euc n) R) (fun z => ψ y * scaledBump n y δ (F z) * (jac F z).det) x
      have hG_int : Integrable (Function.uncurry G) (volume.prod volume) := by
        have hcont_inner : Continuous (fun p : Euc n × Euc n =>
            ψ p.2 * scaledBump n p.2 δ (F p.1) * (jac F p.1).det) :=
          ((hψ_cont.comp continuous_snd).mul
            (((stdBump_contDiff n).continuous.comp
              (((hF.continuous.comp continuous_fst).sub continuous_snd).const_smul δ⁻¹)).const_mul _)).mul
            (hdet_cont.comp continuous_fst)
        let Kprod : Set (Euc n × Euc n) :=
          Metric.closedBall (0 : Euc n) R ×ˢ Metric.closedBall (0 : Euc n) M
        have hKprod : IsCompact Kprod :=
          (isCompact_closedBall (0 : Euc n) R).prod (isCompact_closedBall (0 : Euc n) M)
        obtain ⟨B, hB⟩ := hKprod.exists_bound_of_continuousOn hcont_inner.continuousOn
        have hmeas_G : AEStronglyMeasurable (Function.uncurry G) (volume.prod volume) := by
          have heq : Function.uncurry G =
              Set.indicator (Metric.ball (0 : Euc n) R ×ˢ Set.univ)
                (fun p : Euc n × Euc n => ψ p.2 * scaledBump n p.2 δ (F p.1) * (jac F p.1).det) := by
            funext ⟨x, y⟩
            by_cases hx : x ∈ Metric.ball (0 : Euc n) R <;> simp [G, hx]
          rw [heq]
          exact hcont_inner.aestronglyMeasurable.indicator
            (Metric.isOpen_ball.measurableSet.prod MeasurableSet.univ)
        have hdom_int : Integrable (Set.indicator Kprod (fun _ : Euc n × Euc n => max B 0))
            (volume.prod volume) :=
          (integrableOn_const (hs := hKprod.measure_lt_top.ne)).integrable_indicator
            hKprod.isClosed.measurableSet
        refine hdom_int.mono' hmeas_G (Filter.Eventually.of_forall fun ⟨x, y⟩ => ?_)
        by_cases hx : x ∈ Metric.ball (0 : Euc n) R
        · by_cases hy : y ∈ Metric.closedBall (0 : Euc n) M
          · have hmem : (x, y) ∈ Kprod := ⟨Metric.ball_subset_closedBall hx, hy⟩
            simp only [Function.uncurry, G, Set.indicator_of_mem hx, Set.indicator_of_mem hmem]
            exact le_trans (hB (x, y) hmem) (le_max_left B 0)
          · have hψ0 : ψ y = 0 := image_eq_zero_of_notMem_tsupport fun hm =>
              hy (Metric.ball_subset_closedBall (hψ_supp hm))
            simp only [Function.uncurry, G, Set.indicator_of_mem hx, hψ0, zero_mul, norm_zero]
            by_cases hmem : (x, y) ∈ Kprod
            · rw [Set.indicator_of_mem hmem]; exact le_max_right B 0
            · rw [Set.indicator_of_notMem hmem]
        · simp only [Function.uncurry, G, Set.indicator_of_notMem hx, norm_zero]
          by_cases hmem : (x, y) ∈ Kprod
          · rw [Set.indicator_of_mem hmem]; exact le_max_right B 0
          · rw [Set.indicator_of_notMem hmem]
      have hswap := MeasureTheory.integral_integral_swap hG_int
      have hlhs : ∫ x : Euc n, ∫ y : Euc n, G x y = approxDeg R F ψδ := by
        unfold approxDeg
        refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        by_cases hx : x ∈ Metric.ball (0 : Euc n) R
        · simp only [G, Set.indicator_of_mem hx, ψδ]
          exact MeasureTheory.integral_mul_const _ _
        · simp only [G, Set.indicator_of_notMem hx, MeasureTheory.integral_zero]
      have hrhs : ∫ y : Euc n, ∫ x : Euc n, G x y = (∫ y : Euc n, ψ y) * approxDeg R F (stdBump n) := by
        have hinner : ∀ y : Euc n, ∫ x : Euc n, G x y = ψ y * approxDeg R F (stdBump n) := by
          intro y
          have hpull : (fun x => G x y) = fun x => ψ y * Set.indicator (Metric.ball (0 : Euc n) R)
              (fun z => scaledBump n y δ (F z) * (jac F z).det) x := by
            funext x
            by_cases hx : x ∈ Metric.ball (0 : Euc n) R <;> simp [G, hx, mul_assoc]
          rw [hpull, MeasureTheory.integral_const_mul]
          change ψ y * approxDeg R F (scaledBump n y δ) = ψ y * approxDeg R F (stdBump n)
          by_cases hy : y ∈ Metric.ball (0 : Euc n) M
          · congr 1
            refine approxDeg_scaledBump_eq_std hR hF hδ_pos fun x hx => ?_
            have hy_lt : ‖y‖ < M := by simpa [Metric.mem_ball, dist_zero_right] using hy
            have hmax1 : max 1 δ = 1 := max_eq_left hδ_le1
            have hfx := hfar x hx
            linarith
          · have hψ0 : ψ y = 0 := image_eq_zero_of_notMem_tsupport fun hm => hy (hψ_supp hm)
            simp [hψ0]
        simp_rw [hinner]
        exact MeasureTheory.integral_mul_const _ _
      linarith
    rw [← hψδ_eq]
    have hcont_ψδ : Continuous ψδ := by
      have hM_bound : 0 ≤ (δ⁻¹) ^ n * (∫ w : Euc n, cubeBump (0 : Euc n) (1 / 4) (1 / 2)
          (by norm_num) (by norm_num) w)⁻¹ :=
        mul_nonneg (pow_nonneg (inv_nonneg.mpr hδ_pos.le) n)
          (inv_nonneg.mpr (integral_cubeBump_pos _ _ _ _ _).le)
      refine continuous_of_dominated (μ := volume) (bound := fun y => |ψ y| * ((δ⁻¹) ^ n *
          (∫ w : Euc n, cubeBump (0 : Euc n) (1 / 4) (1 / 2) (by norm_num) (by norm_num) w)⁻¹))
        (fun z => (hψ_cont.mul (scaledBump_continuous_left n δ z)).aestronglyMeasurable)
        (fun z => Filter.Eventually.of_forall fun y => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (scaledBump_nonneg n y hδ_pos z)]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          dsimp [scaledBump, stdBump]
          rw [← mul_assoc]
          have h1 := cubeBump_le_one (0 : Euc n) (1 / 4) (1 / 2) (by norm_num) (by norm_num)
            (δ⁻¹ • (z - y))
          nlinarith)
        ((hψ_cont.abs.integrable_of_hasCompactSupport hψ_cs.abs).mul_const _)
        (Filter.Eventually.of_forall fun y =>
          continuous_const.mul (scaledBump_contDiff n y δ).continuous)
    have hint_diff : Integrable (fun x : Euc n =>
        Set.indicator (Metric.ball (0 : Euc n) R) (fun z => (ψ (F z) - ψδ (F z)) * (jac F z).det) x) volume :=
      ((((hψ_cont.comp hF.continuous).sub (hcont_ψδ.comp hF.continuous)).mul
        hdet_cont).continuousOn.integrableOn_compact (isCompact_closedBall 0 R))
        |>.mono_set Metric.ball_subset_closedBall
        |>.integrable_indicator Metric.isOpen_ball.measurableSet
    have hsub_deg : approxDeg R F ψ - approxDeg R F ψδ =
        ∫ x : Euc n, Set.indicator (Metric.ball (0 : Euc n) R)
          (fun z => (ψ (F z) - ψδ (F z)) * (jac F z).det) x := by
      have hint1 : Integrable (Set.indicator (Metric.ball (0 : Euc n) R)
          (fun z => ψ (F z) * (jac F z).det)) volume :=
        ((((hψ_cont.comp hF.continuous).mul hdet_cont).continuousOn.integrableOn_compact
          (isCompact_closedBall 0 R)).mono_set Metric.ball_subset_closedBall)
          |>.integrable_indicator Metric.isOpen_ball.measurableSet
      have hint2 : Integrable (Set.indicator (Metric.ball (0 : Euc n) R)
          (fun z => ψδ (F z) * (jac F z).det)) volume :=
        ((((hcont_ψδ.comp hF.continuous).mul hdet_cont).continuousOn.integrableOn_compact
          (isCompact_closedBall 0 R)).mono_set Metric.ball_subset_closedBall)
          |>.integrable_indicator Metric.isOpen_ball.measurableSet
      unfold approxDeg
      rw [← MeasureTheory.integral_sub hint1 hint2]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      by_cases hx : x ∈ Metric.ball (0 : Euc n) R <;> simp [hx, sub_mul]
    rw [hsub_deg]
    let Bfn : Euc n → ℝ := Set.indicator (Metric.closedBall (0 : Euc n) R) (fun _ => ε * max Cdet 0)
    have hBfn_int : Integrable Bfn volume :=
      (integrableOn_const (hs := (isCompact_closedBall (0 : Euc n) R).measure_lt_top.ne)).integrable_indicator
        Metric.isClosed_closedBall.measurableSet
    have hpt : ∀ x : Euc n,
        ‖Set.indicator (Metric.ball (0 : Euc n) R)
          (fun z => (ψ (F z) - ψδ (F z)) * (jac F z).det) x‖ ≤ Bfn x := by
      intro x
      by_cases hx : x ∈ Metric.ball (0 : Euc n) R
      · have hxc : x ∈ Metric.closedBall (0 : Euc n) R := Metric.ball_subset_closedBall hx
        simp only [Set.indicator_of_mem hx, Bfn, Set.indicator_of_mem hxc, Real.norm_eq_abs, abs_mul]
        have h1 : |ψ (F x) - ψδ (F x)| ≤ ε := by rw [abs_sub_comm]; exact hψδ_close (F x)
        have h2 : |(jac F x).det| ≤ max Cdet 0 := by
          have := hCdet x hxc
          rw [Real.norm_eq_abs] at this
          exact le_trans this (le_max_left _ _)
        exact mul_le_mul h1 h2 (abs_nonneg _) hε.le
      · simp only [Set.indicator_of_notMem hx, norm_zero, Bfn]
        by_cases hxc : x ∈ Metric.closedBall (0 : Euc n) R
        · rw [Set.indicator_of_mem hxc]; exact mul_nonneg hε.le (le_max_right _ _)
        · rw [Set.indicator_of_notMem hxc]
    calc |∫ x : Euc n, Set.indicator (Metric.ball (0 : Euc n) R)
            (fun z => (ψ (F z) - ψδ (F z)) * (jac F z).det) x|
        = ‖∫ x : Euc n, Set.indicator (Metric.ball (0 : Euc n) R)
            (fun z => (ψ (F z) - ψδ (F z)) * (jac F z).det) x‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ x : Euc n, ‖Set.indicator (Metric.ball (0 : Euc n) R)
            (fun z => (ψ (F z) - ψδ (F z)) * (jac F z).det) x‖ :=
          MeasureTheory.norm_integral_le_integral_norm _
      _ ≤ ∫ x : Euc n, Bfn x := MeasureTheory.integral_mono hint_diff.norm hBfn_int hpt
      _ = (volume (Metric.closedBall (0 : Euc n) R)).toReal * (ε * max Cdet 0) := by
          dsimp [Bfn]
          rw [MeasureTheory.integral_indicator Metric.isClosed_closedBall.measurableSet,
            MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real]
      _ ≤ ε * C := by dsimp [C]; nlinarith
  have hzero : |approxDeg R F ψ - (∫ y : Euc n, ψ y) * approxDeg R F (stdBump n)| = 0 := by
    by_contra hne
    have hpos : 0 < |approxDeg R F ψ - (∫ y : Euc n, ψ y) * approxDeg R F (stdBump n)| :=
      lt_of_le_of_ne (abs_nonneg _) (Ne.symm hne)
    let ε := |approxDeg R F ψ - (∫ y : Euc n, ψ y) * approxDeg R F (stdBump n)| / (2 * C)
    have hε : 0 < ε := div_pos hpos (by linarith)
    have hle := hdiff_small ε hε
    have hmul : ε * C = |approxDeg R F ψ - (∫ y : Euc n, ψ y) * approxDeg R F (stdBump n)| / 2 := by
      dsimp [ε]; field_simp [hC_pos.ne']
    linarith
  exact sub_eq_zero.mp (abs_eq_zero.mp hzero)

/- Section 4: Global analytic Brouwer degree for homeomorphisms of Euc n -/

private def HasGlobalDeg {n : ℕ} (f : Euc n ≃ₜ Euc n) (d : ℝ) : Prop :=
  ∀ (R : ℝ), 0 < R → (∀ x : Euc n, R ≤ ‖x‖ → 4 < ‖f x‖) →
    ∀ (F : Euc n → Euc n), ContDiff ℝ ∞ F →
      (∀ x ∈ Metric.closedBall (0 : Euc n) R, ‖F x - f x‖ < 1) →
      approxDeg R F (stdBump n) = d

private lemma homeo_proper {n : ℕ} (f : Euc n ≃ₜ Euc n) (M : ℝ) :
    ∃ R : ℝ, 0 < R ∧ ∀ x : Euc n, R ≤ ‖x‖ → M < ‖f x‖ := by
  have hK : IsCompact (f.symm '' Metric.closedBall (0 : Euc n) M) :=
    (isCompact_closedBall (0 : Euc n) M).image f.symm.continuous
  obtain ⟨R₀, hR₀⟩ := hK.isBounded.subset_ball (0 : Euc n)
  refine ⟨max R₀ 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun x hx => ?_⟩
  by_contra hle
  push Not at hle
  have hmem : x ∈ f.symm '' Metric.closedBall (0 : Euc n) M :=
    ⟨f x, by simpa [Metric.mem_closedBall, dist_zero_right] using hle, f.symm_apply_apply x⟩
  have hball : x ∈ Metric.ball (0 : Euc n) R₀ := hR₀ hmem
  rw [Metric.mem_ball, dist_zero_right] at hball
  linarith [le_max_left R₀ 1]

private lemma approxDeg_radius_eq {n : ℕ} {R₁ R₂ : ℝ} (hR : R₁ ≤ R₂)
    {F : Euc n → Euc n} {φ : Euc n → ℝ}
    (hzero : ∀ x ∈ Metric.ball (0 : Euc n) R₂, x ∉ Metric.ball (0 : Euc n) R₁ → F x ∉ tsupport φ) :
    approxDeg R₁ F φ = approxDeg R₂ F φ := by
  unfold approxDeg
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  by_cases h1 : x ∈ Metric.ball (0 : Euc n) R₁
  · have h2 : x ∈ Metric.ball (0 : Euc n) R₂ := Metric.ball_subset_ball hR h1
    simp [h1, h2]
  · by_cases h2 : x ∈ Metric.ball (0 : Euc n) R₂
    · have hφ0 : φ (F x) = 0 := image_eq_zero_of_notMem_tsupport (hzero x h2 h1)
      simp [h1, h2, hφ0]
    · simp [h1, h2]

private lemma approxDeg_homeo_eq {n : ℕ} (f : Euc n ≃ₜ Euc n)
    {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR₂ : 0 < R₂)
    (hfar₁ : ∀ x : Euc n, R₁ ≤ ‖x‖ → 4 < ‖f x‖)
    (hfar₂ : ∀ x : Euc n, R₂ ≤ ‖x‖ → 4 < ‖f x‖)
    {F₁ F₂ : Euc n → Euc n} (hF₁ : ContDiff ℝ ∞ F₁) (hF₂ : ContDiff ℝ ∞ F₂)
    (hclose₁ : ∀ x ∈ Metric.closedBall (0 : Euc n) R₁, ‖F₁ x - f x‖ < 1)
    (hclose₂ : ∀ x ∈ Metric.closedBall (0 : Euc n) R₂, ‖F₂ x - f x‖ < 1) :
    approxDeg R₁ F₁ (stdBump n) = approxDeg R₂ F₂ (stdBump n) := by
  let R : ℝ := max R₁ R₂
  obtain ⟨F₃, hF₃, hclose₃⟩ := exists_contDiff_approx (isCompact_closedBall (0 : Euc n) R)
    f.continuous.continuousOn zero_lt_one
  have hhom : ∀ {r : ℝ} (hr : 0 < r) (hrR : r ≤ R)
      (hfar : ∀ x : Euc n, r ≤ ‖x‖ → 4 < ‖f x‖)
      {F : Euc n → Euc n} (hF : ContDiff ℝ ∞ F)
      (hclose : ∀ x ∈ Metric.closedBall (0 : Euc n) r, ‖F x - f x‖ < 1),
      approxDeg r F (stdBump n) = approxDeg R F₃ (stdBump n) := by
    intro r hr hrR hfar F hF hclose
    have hstep1 : approxDeg r F (stdBump n) = approxDeg r F₃ (stdBump n) := by
      refine approxDeg_lin_homotopy_eq hr hF hF₃ (stdBump_contDiff n) fun t ht x hx hmem => ?_
      have hxn : ‖x‖ = r := by simpa [Metric.mem_sphere, dist_zero_right] using hx
      have hfx : 4 < ‖f x‖ := hfar x (le_of_eq hxn.symm)
      have hx_c : x ∈ Metric.closedBall (0 : Euc n) r := Metric.sphere_subset_closedBall hx
      have hc1 : ‖F x - f x‖ < 1 := hclose x hx_c
      have hc3 : ‖F₃ x - f x‖ < 1 := hclose₃ x (Metric.closedBall_subset_closedBall hrR hx_c)
      have hdiff : ((1 - t) • F x + t • F₃ x) - f x =
          (1 - t) • (F x - f x) + t • (F₃ x - f x) := by
        ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
      have hnorm_diff : ‖((1 - t) • F x + t • F₃ x) - f x‖ < 1 := by
        rw [hdiff]
        have htri := norm_add_le ((1 - t) • (F x - f x)) (t • (F₃ x - f x))
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (sub_nonneg.mpr ht.2), abs_of_nonneg ht.1] at htri
        by_cases ht0 : t = 0
        · subst ht0; linarith
        · have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
          have h1 : (1 - t) * ‖F x - f x‖ ≤ (1 - t) * 1 :=
            mul_le_mul_of_nonneg_left hc1.le (sub_nonneg.mpr ht.2)
          have h2 : t * ‖F₃ x - f x‖ < t * 1 := mul_lt_mul_of_pos_left hc3 htpos
          linarith
      have hlt1 : ‖(1 - t) • F x + t • F₃ x‖ < 1 := by
        simpa [Metric.mem_ball, dist_zero_right] using stdBump_tsupport_subset n hmem
      have hsub := norm_sub_norm_le (f x) ((1 - t) • F x + t • F₃ x)
      rw [norm_sub_rev] at hsub
      linarith
    have hstep2 : approxDeg r F₃ (stdBump n) = approxDeg R F₃ (stdBump n) := by
      refine approxDeg_radius_eq hrR fun x hxR hxr hmem => ?_
      have hge : r ≤ ‖x‖ := by simpa [Metric.mem_ball, dist_zero_right] using hxr
      have hfx : 4 < ‖f x‖ := hfar x hge
      have hc3 : ‖F₃ x - f x‖ < 1 := hclose₃ x (Metric.ball_subset_closedBall hxR)
      have hlt1 : ‖F₃ x‖ < 1 := by
        simpa [Metric.mem_ball, dist_zero_right] using stdBump_tsupport_subset n hmem
      have hsub := norm_sub_norm_le (f x) (F₃ x)
      rw [norm_sub_rev] at hsub
      linarith
    exact hstep1.trans hstep2
  exact (hhom hR₁ (le_max_left R₁ R₂) hfar₁ hF₁ hclose₁).trans
    (hhom hR₂ (le_max_right R₁ R₂) hfar₂ hF₂ hclose₂).symm

private lemma hasGlobalDeg_of_witness {n : ℕ} {f : Euc n ≃ₜ Euc n} {d : ℝ}
    {R : ℝ} (hR : 0 < R) (hfar : ∀ x : Euc n, R ≤ ‖x‖ → 4 < ‖f x‖)
    {F : Euc n → Euc n} (hF : ContDiff ℝ ∞ F)
    (hclose : ∀ x ∈ Metric.closedBall (0 : Euc n) R, ‖F x - f x‖ < 1)
    (heq : approxDeg R F (stdBump n) = d) : HasGlobalDeg f d := by
  intro R' hR' hfar' F' hF' hclose'
  rw [← heq]
  exact approxDeg_homeo_eq f hR' hR hfar' hfar hF' hF hclose' hclose

private lemma hasGlobalDeg_unique {n : ℕ} {f : Euc n ≃ₜ Euc n} {d₁ d₂ : ℝ}
    (h₁ : HasGlobalDeg f d₁) (h₂ : HasGlobalDeg f d₂) : d₁ = d₂ := by
  obtain ⟨R, hR, hfar⟩ := homeo_proper f 4
  obtain ⟨F, hF, hclose⟩ := exists_contDiff_approx (isCompact_closedBall (0 : Euc n) R)
    f.continuous.continuousOn zero_lt_one
  exact (h₁ R hR hfar F hF hclose).symm.trans (h₂ R hR hfar F hF hclose)

private lemma hasGlobalDeg_comp {n : ℕ} {g f : Euc n ≃ₜ Euc n} {dg df : ℝ}
    (hg : HasGlobalDeg g dg) (hf : HasGlobalDeg f df) :
    HasGlobalDeg (f.trans g) (dg * df) := by
  obtain ⟨R_g, hR_g_pos, hRg_far⟩ := homeo_proper g 4
  obtain ⟨R_f, hR_f_pos, hRf_far⟩ := homeo_proper f (max 4 (R_g + 10))
  obtain ⟨R_c₀, hR_c₀_pos, hRc₀_far⟩ := homeo_proper (f.trans g) 4
  let R_c : ℝ := max R_c₀ R_f
  have hR_c_pos : 0 < R_c := lt_of_lt_of_le hR_c₀_pos (le_max_left _ _)
  have hRf_le_Rc : R_f ≤ R_c := le_max_right _ _
  have hRc_far : ∀ x : Euc n, R_c ≤ ‖x‖ → 4 < ‖(f.trans g) x‖ :=
    fun x hx => hRc₀_far x (le_trans (le_max_left _ _) hx)
  have hK_img : IsCompact (f '' Metric.closedBall (0 : Euc n) R_c) :=
    (isCompact_closedBall (0 : Euc n) R_c).image f.continuous
  obtain ⟨R_K₀, hR_K₀⟩ := hK_img.isBounded.subset_ball (0 : Euc n)
  let R_K : ℝ := max R_K₀ (R_g + 2)
  have hRK_ge : R_g + 2 ≤ R_K := le_max_right _ _
  have hf_bound : ∀ x ∈ Metric.closedBall (0 : Euc n) R_c, ‖f x‖ < R_K := by
    intro x hx
    have hmem : f x ∈ Metric.ball (0 : Euc n) R_K₀ := hR_K₀ ⟨x, hx, rfl⟩
    rw [Metric.mem_ball, dist_zero_right] at hmem
    exact lt_of_lt_of_le hmem (le_max_left _ _)
  obtain ⟨G, hG_cd, hG_approx⟩ := exists_contDiff_approx
    (isCompact_closedBall (0 : Euc n) (R_K + 1)) g.continuous.continuousOn (by norm_num : (0 : ℝ) < 1 / 2)
  have hG_deg : approxDeg R_g G (stdBump n) = dg :=
    hg R_g hR_g_pos hRg_far G hG_cd fun y hy => lt_trans
      (hG_approx y (Metric.closedBall_subset_closedBall (by linarith) hy)) (by norm_num)
  have hG_out_zero : ∀ y ∈ Metric.closedBall (0 : Euc n) (R_K + 1),
      R_g ≤ ‖y‖ → G y ∉ tsupport (stdBump n) := by
    intro y hy hy_ge hmem
    have hgy : 4 < ‖g y‖ := hRg_far y hy_ge
    have hc : ‖G y - g y‖ < 1 / 2 := hG_approx y hy
    have hlt1 : ‖G y‖ < 1 := by
      simpa [Metric.mem_ball, dist_zero_right] using stdBump_tsupport_subset n hmem
    have hsub := norm_sub_norm_le (g y) (G y)
    rw [norm_sub_rev] at hsub
    linarith
  have hρ_ex : ∃ ρ : ℝ, ρ < R_g ∧ ∀ y ∈ Metric.ball (0 : Euc n) R_g,
      y ∉ Metric.closedBall (0 : Euc n) ρ → stdBump n (G y) * (jac G y).det = 0 := by
    let S : Set (Euc n) := Metric.closedBall (0 : Euc n) R_g ∩ {y | ‖G y‖ ≤ 1}
    have hS_comp : IsCompact S :=
      (isCompact_closedBall (0 : Euc n) R_g).inter_right
        (isClosed_le hG_cd.continuous.norm continuous_const)
    by_cases hSne : S.Nonempty
    · obtain ⟨y₀, hy₀S, hy₀max⟩ := hS_comp.exists_isMaxOn hSne continuous_norm.continuousOn
      have hy₀_lt : ‖y₀‖ < R_g := by
        have hle : ‖y₀‖ ≤ R_g := by simpa [Metric.mem_closedBall, dist_zero_right] using hy₀S.1
        refine lt_of_le_of_ne hle fun heq => ?_
        have hgy := hRg_far y₀ (le_of_eq heq.symm)
        have hGc := hG_approx y₀ (Metric.closedBall_subset_closedBall (by linarith) hy₀S.1)
        have hsub := norm_sub_norm_le (g y₀) (G y₀)
        have hG1 : ‖G y₀‖ ≤ 1 := hy₀S.2
        rw [norm_sub_rev] at hsub
        linarith
      refine ⟨‖y₀‖, hy₀_lt, fun y hyb hynot => ?_⟩
      have hnotS : y ∉ S := fun hyS => hynot (by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact hy₀max hyS)
      have hGgt : 1 < ‖G y‖ := by
        by_contra hle; push Not at hle
        exact hnotS ⟨Metric.ball_subset_closedBall hyb, hle⟩
      have h0 : stdBump n (G y) = 0 := image_eq_zero_of_notMem_tsupport fun hm => by
        have hlt : ‖G y‖ < 1 := by
          simpa [Metric.mem_ball, dist_zero_right] using stdBump_tsupport_subset n hm
        linarith
      simp [h0]
    · rw [Set.not_nonempty_iff_eq_empty] at hSne
      refine ⟨R_g / 2, by linarith, fun y hyb _ => ?_⟩
      have hGgt : 1 < ‖G y‖ := by
        by_contra hle; push Not at hle
        have : y ∈ S := ⟨Metric.ball_subset_closedBall hyb, hle⟩
        rw [hSne] at this
        exact this
      have h0 : stdBump n (G y) = 0 := image_eq_zero_of_notMem_tsupport fun hm => by
        have hlt : ‖G y‖ < 1 := by
          simpa [Metric.mem_ball, dist_zero_right] using stdBump_tsupport_subset n hm
        linarith
      simp [h0]
  obtain ⟨ρ, hρ_lt, hρ_zero⟩ := hρ_ex
  let ψ : Euc n → ℝ := Set.indicator (Metric.ball (0 : Euc n) R_g)
    (fun z => stdBump n (G z) * (jac G z).det)
  obtain ⟨hψ_cd, _, hψ_tsupp, _⟩ := contDiff_cutoff_ball (m := ∞) hρ_lt
    (((stdBump_contDiff n).comp hG_cd).mul (contDiff_det_jac hG_cd)) hρ_zero
  have hψ_int : ∫ y : Euc n, ψ y = dg := hG_deg
  have hG_uc : UniformContinuousOn G (Metric.closedBall (0 : Euc n) (R_K + 1)) :=
    (isCompact_closedBall (0 : Euc n) (R_K + 1)).uniformContinuousOn_of_continuous
      hG_cd.continuous.continuousOn
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.uniformContinuousOn_iff.mp hG_uc (1 / 2) (by norm_num)
  let δ : ℝ := min δ₀ 1
  have hδ_pos : 0 < δ := lt_min hδ₀_pos zero_lt_one
  obtain ⟨F, hF_cd, hF_approx⟩ := exists_contDiff_approx
    (isCompact_closedBall (0 : Euc n) R_c) f.continuous.continuousOn hδ_pos
  have hF_in_RK : ∀ x ∈ Metric.closedBall (0 : Euc n) R_c,
      F x ∈ Metric.closedBall (0 : Euc n) (R_K + 1) := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    have h1 := hf_bound x hx
    have h2 : ‖F x - f x‖ < 1 := lt_of_lt_of_le (hF_approx x hx) (min_le_right _ _)
    have htri := norm_add_le (F x - f x) (f x)
    rw [sub_add_cancel] at htri
    linarith
  have hGF_close : ∀ x ∈ Metric.closedBall (0 : Euc n) R_c, ‖(G ∘ F) x - (f.trans g) x‖ < 1 := by
    intro x hx
    have hf_in : f x ∈ Metric.closedBall (0 : Euc n) (R_K + 1) := by
      rw [Metric.mem_closedBall, dist_zero_right]; linarith [hf_bound x hx]
    have hF_in : F x ∈ Metric.closedBall (0 : Euc n) (R_K + 1) := hF_in_RK x hx
    have hdist : dist (F x) (f x) < δ₀ := by
      rw [dist_eq_norm]; exact lt_of_lt_of_le (hF_approx x hx) (min_le_left _ _)
    have h1 : ‖G (F x) - G (f x)‖ < 1 / 2 := by
      simpa [dist_eq_norm] using hδ₀ (F x) hF_in (f x) hf_in hdist
    have h2 : ‖G (f x) - g (f x)‖ < 1 / 2 := hG_approx (f x) hf_in
    have htri := norm_add_le (G (F x) - G (f x)) (G (f x) - g (f x))
    have hcancel : (G (F x) - G (f x)) + (G (f x) - g (f x)) = (G ∘ F) x - (f.trans g) x := by
      change (G (F x) - G (f x)) + (G (f x) - g (f x)) = G (F x) - g (f x)
      abel
    rw [hcancel] at htri
    linarith
  have hstep1 : approxDeg R_c (G ∘ F) (stdBump n) = approxDeg R_f (G ∘ F) (stdBump n) := by
    symm
    refine approxDeg_radius_eq hRf_le_Rc fun x hxRc hxRf => ?_
    have hge : R_f ≤ ‖x‖ := by simpa [Metric.mem_ball, dist_zero_right] using hxRf
    have hfx : max 4 (R_g + 10) < ‖f x‖ := hRf_far x hge
    have hF_c : ‖F x - f x‖ < 1 :=
      lt_of_lt_of_le (hF_approx x (Metric.ball_subset_closedBall hxRc)) (min_le_right _ _)
    have hsub := norm_sub_norm_le (f x) (F x)
    rw [norm_sub_rev] at hsub
    have hFx_ge : R_g ≤ ‖F x‖ := by linarith [le_max_right 4 (R_g + 10)]
    exact hG_out_zero (F x) (hF_in_RK x (Metric.ball_subset_closedBall hxRc)) hFx_ge
  have hstep2 : approxDeg R_f (G ∘ F) (stdBump n) = approxDeg R_f F ψ := by
    unfold approxDeg
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ Metric.ball (0 : Euc n) R_f
    · simp only [Set.indicator_of_mem hx, Function.comp_apply]
      have hjac : (jac (G ∘ F) x).det = (jac G (F x)).det * (jac F x).det := by
        rw [jac_comp (hG_cd.differentiable (by simp) (F x)) (hF_cd.differentiable (by simp) x),
          Matrix.det_mul]
      rw [hjac]
      by_cases hFx : F x ∈ Metric.ball (0 : Euc n) R_g
      · simp only [ψ, Set.indicator_of_mem hFx]; ring
      · simp only [ψ, Set.indicator_of_notMem hFx, zero_mul]
        have hFx_ge : R_g ≤ ‖F x‖ := by simpa [Metric.mem_ball, dist_zero_right] using hFx
        have hx_c : x ∈ Metric.closedBall (0 : Euc n) R_c :=
          Metric.closedBall_subset_closedBall hRf_le_Rc (Metric.ball_subset_closedBall hx)
        have h0 : stdBump n (G (F x)) = 0 :=
          image_eq_zero_of_notMem_tsupport (hG_out_zero (F x) (hF_in_RK x hx_c) hFx_ge)
        simp [h0]
    · simp only [Set.indicator_of_notMem hx]
  have hstep3 : approxDeg R_f F ψ = dg * df := by
    have hψ_sub : tsupport ψ ⊆ Metric.ball (0 : Euc n) (max 1 R_g) :=
      hψ_tsupp.trans (Metric.closedBall_subset_ball (lt_of_lt_of_le hρ_lt (le_max_right 1 R_g)))
    have hF_far_sphere : ∀ x ∈ Metric.sphere (0 : Euc n) R_f, max 1 R_g + 5 ≤ ‖F x‖ := by
      intro x hx
      have hxn : ‖x‖ = R_f := by simpa [Metric.mem_sphere, dist_zero_right] using hx
      have hfx : max 4 (R_g + 10) < ‖f x‖ := hRf_far x (le_of_eq hxn.symm)
      have hx_c : x ∈ Metric.closedBall (0 : Euc n) R_c :=
        Metric.closedBall_subset_closedBall hRf_le_Rc (Metric.sphere_subset_closedBall hx)
      have hFc : ‖F x - f x‖ < 1 := lt_of_lt_of_le (hF_approx x hx_c) (min_le_right _ _)
      have hsub := norm_sub_norm_le (f x) (F x)
      rw [norm_sub_rev] at hsub
      rcases le_total 1 R_g with hle | hge
      · rw [max_eq_right hle]; linarith [le_max_right 4 (R_g + 10)]
      · rw [max_eq_left hge]; linarith [le_max_right 4 (R_g + 10)]
    have hψ_cont : Continuous ψ := hψ_cd.continuous
    rw [approxDeg_eq_integral_mul_std hR_f_pos (le_max_left 1 R_g) hF_cd hψ_cont
      hψ_sub hF_far_sphere, hψ_int]
    have hF_deg : approxDeg R_f F (stdBump n) = df :=
      hf R_f hR_f_pos (fun x hx => lt_of_le_of_lt (le_max_left 4 (R_g + 10)) (hRf_far x hx)) F hF_cd
        (fun x hx => lt_of_lt_of_le
          (hF_approx x (Metric.closedBall_subset_closedBall hRf_le_Rc hx)) (min_le_right _ _))
    rw [hF_deg]
  exact hasGlobalDeg_of_witness hR_c_pos hRc_far (hG_cd.comp hF_cd) hGF_close
    (hstep1.trans (hstep2.trans hstep3))

private lemma jac_congr_nhds {n : ℕ} {F₁ F₂ : Euc n → Euc n} {x : Euc n}
    (h : F₁ =ᶠ[𝓝 x] F₂) : jac F₁ x = jac F₂ x := by
  ext i j
  exact pderiv_congr_nhds j (h.mono fun y hy => congrArg (fun v => v i) hy)

private lemma hasGlobalDeg_of_fixesOpen {n : ℕ} (g : Euc n ≃ₜ Euc n)
    (U : Set (Euc n)) (hU : IsOpen U) (hne : U.Nonempty) (hfix : ∀ x ∈ U, g x = x) :
    HasGlobalDeg g 1 := by
  obtain ⟨y₀, hy₀⟩ := hne
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.isOpen_iff.mp hU y₀ hy₀
  let δ : ℝ := r₀ / 3
  have hδ_pos : 0 < δ := by positivity
  have hcb_sub : Metric.closedBall y₀ (2 * δ) ⊆ U :=
    (Metric.closedBall_subset_ball (by dsimp [δ]; linarith)).trans hr₀_sub
  obtain ⟨R₀, hR₀_pos, hR₀_far⟩ := homeo_proper g (max 4 (‖y₀‖ + max 1 (δ / 2) + 4))
  let R : ℝ := max R₀ (‖y₀‖ + 2 * δ + 1)
  have hR_pos : 0 < R := lt_of_lt_of_le hR₀_pos (le_max_left _ _)
  have hR_far : ∀ x : Euc n, R ≤ ‖x‖ → max 4 (‖y₀‖ + max 1 (δ / 2) + 4) < ‖g x‖ :=
    fun x hx => hR₀_far x (le_trans (le_max_left _ _) hx)
  have hcb_in_R : Metric.closedBall y₀ (2 * δ) ⊆ Metric.ball (0 : Euc n) R := by
    intro x hx
    rw [Metric.mem_closedBall, dist_eq_norm] at hx
    rw [Metric.mem_ball, dist_zero_right]
    have htri := norm_add_le (x - y₀) y₀
    rw [sub_add_cancel] at htri
    linarith [le_max_right R₀ (‖y₀‖ + 2 * δ + 1)]
  obtain ⟨χ, hχ_cd, _, hχ_tsupp, hχ_01, hχ_one⟩ := exists_smooth_cutoff
    (K := Metric.closedBall y₀ δ) (V := Metric.ball y₀ (2 * δ))
    (isCompact_closedBall y₀ δ) Metric.isOpen_ball (Metric.closedBall_subset_ball (by linarith))
  let ε : ℝ := min (1 / 2) (δ / 4)
  have hε_pos : 0 < ε := lt_min (by norm_num) (by linarith)
  obtain ⟨G₀, hG₀_cd, hG₀_approx⟩ := exists_contDiff_approx
    (isCompact_closedBall (0 : Euc n) R) g.continuous.continuousOn hε_pos
  let G : Euc n → Euc n := fun x => χ x • x + (1 - χ x) • G₀ x
  have hG_cd : ContDiff ℝ ∞ G := by
    refine contDiff_pi.mpr fun i => ?_
    exact (hχ_cd.mul (contDiff_apply ℝ ℝ i)).add
      ((contDiff_const.sub hχ_cd).mul ((contDiff_apply ℝ ℝ i).comp hG₀_cd))
  have hG_close : ∀ x ∈ Metric.closedBall (0 : Euc n) R, ‖G x - g x‖ < ε := by
    intro x hx
    by_cases hball : x ∈ Metric.ball y₀ (2 * δ)
    · have hgx : g x = x := hfix x (hcb_sub (Metric.ball_subset_closedBall hball))
      have heq : G x - g x = (1 - χ x) • (G₀ x - g x) := by
        ext i; simp only [G, hgx, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [heq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (hχ_01 x).2)]
      have hle1 : 1 - χ x ≤ 1 := by linarith [(hχ_01 x).1]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) hle1) (hG₀_approx x hx)
    · have hχ0 : χ x = 0 := image_eq_zero_of_notMem_tsupport fun hm => hball (hχ_tsupp hm)
      have heq : G x = G₀ x := by simp [G, hχ0]
      rw [heq]
      exact hG₀_approx x hx
  have hG_eq_id : ∀ x ∈ Metric.ball y₀ δ, G =ᶠ[𝓝 x] (id : Euc n → Euc n) := fun x hx =>
    Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨Metric.ball y₀ δ, Metric.isOpen_ball.mem_nhds hx, fun z hz => by
        have h1 : χ z = 1 := hχ_one z (Metric.ball_subset_closedBall hz)
        simp [G, h1]⟩
  have hstep1 : approxDeg R G (stdBump n) = approxDeg R G (scaledBump n y₀ (δ / 2)) := by
    symm
    refine approxDeg_scaledBump_eq_std hR_pos hG_cd (by linarith) fun x hx => ?_
    have hxn : ‖x‖ = R := by simpa [Metric.mem_sphere, dist_zero_right] using hx
    have hgx : max 4 (‖y₀‖ + max 1 (δ / 2) + 4) < ‖g x‖ := hR_far x (le_of_eq hxn.symm)
    have hGc : ‖G x - g x‖ < 1 / 2 :=
      lt_of_lt_of_le (hG_close x (Metric.sphere_subset_closedBall hx)) (min_le_left _ _)
    have hsub := norm_sub_norm_le (g x) (G x)
    rw [norm_sub_rev] at hsub
    linarith [le_max_right 4 (‖y₀‖ + max 1 (δ / 2) + 4)]
  have hstep2 : approxDeg R G (scaledBump n y₀ (δ / 2)) = 1 := by
    unfold approxDeg
    have hpt : ∀ x : Euc n,
        Set.indicator (Metric.ball (0 : Euc n) R)
          (fun z => scaledBump n y₀ (δ / 2) (G z) * (jac G z).det) x =
        scaledBump n y₀ (δ / 2) x := by
      intro x
      by_cases hx_in : x ∈ Metric.ball y₀ δ
      · have hxR : x ∈ Metric.ball (0 : Euc n) R :=
          hcb_in_R (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hx_in))
        have hGx : G x = x := (hG_eq_id x hx_in).eq_of_nhds
        have hjac : jac G x = 1 := by
          rw [jac_congr_nhds (hG_eq_id x hx_in), jac_id]
        simp [Set.indicator_of_mem hxR, hGx, hjac]
      · have hrhs0 : scaledBump n y₀ (δ / 2) x = 0 :=
          image_eq_zero_of_notMem_tsupport fun hm =>
            hx_in (Metric.ball_subset_ball (by linarith) (scaledBump_tsupport_subset n y₀ (by linarith) hm))
        rw [hrhs0]
        by_cases hxR : x ∈ Metric.ball (0 : Euc n) R
        · rw [Set.indicator_of_mem hxR]
          have hGc : ‖G x - g x‖ < δ / 4 :=
            lt_of_lt_of_le (hG_close x (Metric.ball_subset_closedBall hxR)) (min_le_right _ _)
          have hG_far : δ / 2 ≤ ‖G x - y₀‖ := by
            by_cases hx2 : x ∈ Metric.ball y₀ (2 * δ)
            · have hgx : g x = x := hfix x (hcb_sub (Metric.ball_subset_closedBall hx2))
              have hge : δ ≤ ‖x - y₀‖ := by simpa [Metric.mem_ball, dist_eq_norm] using hx_in
              have hsub := norm_sub_norm_le (x - y₀) (x - G x)
              have hcancel : (x - y₀) - (x - G x) = G x - y₀ := by abel
              rw [hcancel, norm_sub_rev x (G x)] at hsub
              rw [hgx] at hGc
              linarith
            · have hgx_out : g x ∉ Metric.ball y₀ (2 * δ) := by
                intro hm
                have hgg : g (g x) = g x := hfix (g x) (hcb_sub (Metric.ball_subset_closedBall hm))
                have hxeq : g x = x := g.injective hgg
                rw [hxeq] at hm
                exact hx2 hm
              have hge : 2 * δ ≤ ‖g x - y₀‖ := by simpa [Metric.mem_ball, dist_eq_norm] using hgx_out
              have hsub := norm_sub_norm_le (g x - y₀) (g x - G x)
              have hcancel : (g x - y₀) - (g x - G x) = G x - y₀ := by abel
              rw [hcancel, norm_sub_rev (g x) (G x)] at hsub
              linarith
          have h0 : scaledBump n y₀ (δ / 2) (G x) = 0 :=
            image_eq_zero_of_notMem_tsupport fun hm => by
              have hlt : ‖G x - y₀‖ < δ / 2 := by
                simpa [Metric.mem_ball, dist_eq_norm] using scaledBump_tsupport_subset n y₀ (by linarith) hm
              linarith
          simp [h0]
        · rw [Set.indicator_of_notMem hxR]
    simp_rw [hpt]
    exact scaledBump_integral_right n y₀ (by linarith)
  exact hasGlobalDeg_of_witness hR_pos
    (fun x hx => lt_of_le_of_lt (le_max_left 4 _) (hR_far x hx)) hG_cd
    (fun x hx => lt_trans (hG_close x hx) (lt_of_le_of_lt (min_le_left _ _) (by norm_num)))
    (hstep1.trans hstep2)

private lemma hasGlobalDeg_id (n : ℕ) : HasGlobalDeg (Homeomorph.refl (Euc n)) 1 :=
  hasGlobalDeg_of_fixesOpen (Homeomorph.refl (Euc n)) Set.univ isOpen_univ ⟨0, trivial⟩ (fun _ _ => rfl)

private lemma hasGlobalDeg_of_topStable {n : ℕ} {f : Equiv.Perm (Euc n)} (htop : TopStable f) :
    ∃ h : Euc n ≃ₜ Euc n, h.toEquiv = f ∧ HasGlobalDeg h 1 := by
  rcases htop with ⟨l, hl, rfl⟩
  induction l with
  | nil =>
    exact ⟨Homeomorph.refl (Euc n), rfl, hasGlobalDeg_id n⟩
  | cons a t ih =>
    have ha : IsHomeo a ∧ FixesOpen a := hl a (by simp)
    obtain ⟨ht, hteq, htdeg⟩ := ih fun g hg => hl g (by simp [hg])
    let ha_homeo : Euc n ≃ₜ Euc n :=
      { toEquiv := a
        continuous_toFun := ha.1.1
        continuous_invFun := ha.1.2 }
    rcases ha.2 with ⟨U, hU, hne, hfix⟩
    have hadeg : HasGlobalDeg ha_homeo 1 := hasGlobalDeg_of_fixesOpen ha_homeo U hU hne hfix
    refine ⟨ht.trans ha_homeo, ?_, ?_⟩
    · rw [List.prod_cons]
      ext1 x
      change ha_homeo (ht x) = (a * t.prod) x
      rw [Equiv.Perm.mul_apply, ← hteq]
      rfl
    · simpa using hasGlobalDeg_comp hadeg htdeg

private lemma hasGlobalDeg_addRight {n : ℕ} (v : Euc n) :
    HasGlobalDeg (Homeomorph.addRight v) 1 := by
  let R : ℝ := ‖v‖ + 5
  have hR_pos : 0 < R := by linarith [norm_nonneg v]
  have hfar : ∀ x : Euc n, R ≤ ‖x‖ → 4 < ‖Homeomorph.addRight v x‖ := by
    intro x hx
    change 4 < ‖x + v‖
    have hsub := norm_sub_norm_le x (-v)
    rw [sub_neg_eq_add, norm_neg] at hsub
    dsimp [R] at hx
    linarith
  have hF_cd : ContDiff ℝ ∞ (fun x : Euc n => x + v) := contDiff_id.add contDiff_const
  have hclose : ∀ x ∈ Metric.closedBall (0 : Euc n) R, ‖(x + v) - Homeomorph.addRight v x‖ < 1 := by
    intro x _; change ‖(x + v) - (x + v)‖ < 1; simp
  have hdeg : approxDeg R (fun x : Euc n => x + v) (stdBump n) = 1 := by
    unfold approxDeg
    have hpt : ∀ x : Euc n,
        Set.indicator (Metric.ball (0 : Euc n) R)
          (fun z => stdBump n (z + v) * (jac (fun y => y + v) z).det) x =
        stdBump n (x + v) := by
      intro x
      have hjac : jac (fun y : Euc n => y + v) x = 1 := by
        ext i j
        simp only [jac, Matrix.one_apply]
        change pderiv j (fun y : Euc n => y i + v i) x = _
        have hcoord : DifferentiableAt ℝ (fun y : Euc n => y i) x :=
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).differentiableAt
        rw [pderiv_add j hcoord (differentiableAt_const (v i)),
          pderiv_coord, pderiv_const, add_zero]
      by_cases hx : x ∈ Metric.ball (0 : Euc n) R
      · simp [Set.indicator_of_mem hx, hjac]
      · rw [Set.indicator_of_notMem hx]
        have hge : R ≤ ‖x‖ := by simpa [Metric.mem_ball, dist_zero_right] using hx
        have hgt : 4 < ‖x + v‖ := hfar x hge
        symm
        exact image_eq_zero_of_notMem_tsupport fun hm => by
          have hlt : ‖x + v‖ < 1 := by
            simpa [Metric.mem_ball, dist_zero_right] using stdBump_tsupport_subset n hm
          linarith
    simp_rw [hpt]
    rw [MeasureTheory.integral_add_right_eq_self (stdBump n) v, stdBump_integral]
  exact hasGlobalDeg_of_witness hR_pos hfar hF_cd hclose hdeg

private lemma hasGlobalDeg_linearEquiv {n : ℕ} (L : Euc n ≃L[ℝ] Euc n) :
    HasGlobalDeg L.toHomeomorph (if 0 < LinearMap.det L.toLinearMap then 1 else -1) := by
  obtain ⟨R, hR_pos, hfar⟩ := homeo_proper L.toHomeomorph 4
  have hdet_ne : LinearMap.det L.toLinearMap ≠ 0 := by
    intro h0
    have hmul : LinearMap.det (L.toLinearMap.comp L.symm.toLinearMap) = 1 := by
      have hid : L.toLinearMap.comp L.symm.toLinearMap = LinearMap.id := by ext x; simp
      rw [hid, LinearMap.det_id]
    rw [LinearMap.det_comp, h0, zero_mul] at hmul
    exact zero_ne_one hmul
  have hjac_det : ∀ x : Euc n, (jac L x).det = LinearMap.det L.toLinearMap := by
    intro x
    rw [← det_fderiv_eq_det_jac (L.differentiableAt)]
    rw [L.hasFDerivAt.fderiv]
    rfl
  have hdeg : approxDeg R L (stdBump n) = if 0 < LinearMap.det L.toLinearMap then 1 else -1 := by
    unfold approxDeg
    have hpt : ∀ x : Euc n,
        Set.indicator (Metric.ball (0 : Euc n) R) (fun z => stdBump n (L z) * (jac L z).det) x =
        stdBump n (L x) * LinearMap.det L.toLinearMap := by
      intro x
      by_cases hx : x ∈ Metric.ball (0 : Euc n) R
      · rw [Set.indicator_of_mem hx, hjac_det x]
      · rw [Set.indicator_of_notMem hx]
        have hge : R ≤ ‖x‖ := by simpa [Metric.mem_ball, dist_zero_right] using hx
        have hgt : 4 < ‖L x‖ := hfar x hge
        have h0 : stdBump n (L x) = 0 := image_eq_zero_of_notMem_tsupport fun hm => by
          have hlt : ‖L x‖ < 1 := by
            simpa [Metric.mem_ball, dist_zero_right] using stdBump_tsupport_subset n hm
          linarith
        simp [h0]
    simp_rw [hpt]
    rw [MeasureTheory.integral_mul_const]
    have hcov := MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul
      (s := Set.univ) (f := L) (f' := fun _ => L.toContinuousLinearMap) volume MeasurableSet.univ
      (fun u _ => L.hasFDerivAt.hasFDerivWithinAt)
      (fun u₁ _ u₂ _ h => L.injective h) (stdBump n)
    have himg : (L : Euc n → Euc n) '' Set.univ = Set.univ := by
      ext y; simp only [Set.mem_image, Set.mem_univ, true_and, iff_true]
      exact ⟨L.symm y, L.apply_symm_apply y⟩
    rw [himg, MeasureTheory.setIntegral_univ, MeasureTheory.setIntegral_univ, stdBump_integral] at hcov
    simp_rw [smul_eq_mul] at hcov
    rw [MeasureTheory.integral_const_mul] at hcov
    have hcov2 : 1 = |LinearMap.det L.toLinearMap| * ∫ x : Euc n, stdBump n (L x) := hcov
    have hint_val : ∫ x : Euc n, stdBump n (L x) = |LinearMap.det L.toLinearMap|⁻¹ := by
      have habs_ne : |LinearMap.det L.toLinearMap| ≠ 0 := abs_ne_zero.mpr hdet_ne
      exact eq_inv_of_mul_eq_one_right hcov2.symm
    rw [hint_val]
    split_ifs with hpos
    · rw [abs_of_pos hpos, inv_mul_cancel₀ hpos.ne']
    · have hneg : LinearMap.det L.toLinearMap < 0 := lt_of_le_of_ne (not_lt.mp hpos) hdet_ne
      rw [abs_of_neg hneg, inv_neg, neg_mul, inv_mul_cancel₀ hneg.ne]
  exact hasGlobalDeg_of_witness hR_pos hfar L.contDiff (fun x _ => by simp) hdeg

private def smulCLE {n : ℕ} (r : ℝ) (hr : 0 < r) : Euc n ≃L[ℝ] Euc n :=
  { toFun := fun x => r • x
    invFun := fun x => r⁻¹ • x
    map_add' := fun x y => smul_add r x y
    map_smul' := fun c x => smul_comm r c x
    left_inv := fun x => by simp [smul_smul, inv_mul_cancel₀ hr.ne']
    right_inv := fun x => by simp [smul_smul, mul_inv_cancel₀ hr.ne']
    continuous_toFun := continuous_id.const_smul r
    continuous_invFun := continuous_id.const_smul r⁻¹ }

private lemma hasGlobalDeg_smul_pos {n : ℕ} (r : ℝ) (hr : 0 < r) :
    HasGlobalDeg (smulCLE (n := n) r hr).toHomeomorph 1 := by
  have hdet : LinearMap.det (smulCLE (n := n) r hr).toLinearMap = r ^ n := by
    have heq : (smulCLE (n := n) r hr).toLinearMap = r • LinearMap.id := by
      ext x i; simp [smulCLE]
    rw [heq, LinearMap.det_smul, LinearMap.det_id, mul_one, Module.finrank_fin_fun]
  have h := hasGlobalDeg_linearEquiv (smulCLE (n := n) r hr)
  rw [hdet, if_pos (pow_pos hr n)] at h
  exact h

/- Section 5: Rescaling at a differentiability point forces det L > 0 -/

private lemma det_pos_of_hasFDerivAt {n : ℕ} (f : Equiv.Perm (Euc n))
    {K : NNReal} (hfinv_lip : LipschitzWith K f.symm)
    {hf_homeo : Euc n ≃ₜ Euc n} (hfeq : hf_homeo.toEquiv = f)
    (hdeg : HasGlobalDeg hf_homeo 1)
    {p : Euc n} {L : Euc n ≃L[ℝ] Euc n}
    (hderiv : HasFDerivAt f L.toContinuousLinearMap p) :
    0 < LinearMap.det L.toLinearMap := by
  let R : ℝ := max (10 * (K : ℝ) + 1) (10 * ‖L.symm.toContinuousLinearMap‖ + 1)
  have hR_pos : 0 < R := by
    have : 0 < 10 * (K : ℝ) + 1 := by positivity
    exact lt_of_lt_of_le this (le_max_left _ _)
  have hL_far : ∀ x : Euc n, R ≤ ‖x‖ → 10 < ‖L x‖ := by
    intro x hx
    have hnorm : ‖x‖ ≤ ‖L.symm.toContinuousLinearMap‖ * ‖L x‖ := by
      simpa using L.symm.toContinuousLinearMap.le_opNorm (L x)
    have hge : 10 * ‖L.symm.toContinuousLinearMap‖ + 1 ≤ ‖x‖ :=
      le_trans (le_max_right _ _) hx
    by_contra hle
    push Not at hle
    have h1 : ‖L.symm.toContinuousLinearMap‖ * ‖L x‖ ≤ ‖L.symm.toContinuousLinearMap‖ * 10 :=
      mul_le_mul_of_nonneg_left hle (norm_nonneg _)
    linarith
  have hlo := Asymptotics.isLittleO_iff.mp hderiv.isLittleO
    (show (0 : ℝ) < 1 / (4 * R) by positivity)
  obtain ⟨δ, hδ_pos, hδ_bound⟩ := Metric.eventually_nhds_iff.mp hlo
  let r : ℝ := δ / (2 * R)
  have hr_pos : 0 < r := by positivity
  let A₁ : Euc n ≃ₜ Euc n := (smulCLE (n := n) r hr_pos).toHomeomorph.trans (Homeomorph.addRight p)
  let A₂ : Euc n ≃ₜ Euc n :=
    (Homeomorph.addRight (-f p)).trans (smulCLE (n := n) r⁻¹ (inv_pos.mpr hr_pos)).toHomeomorph
  let fr : Euc n ≃ₜ Euc n := (A₁.trans hf_homeo).trans A₂
  have hfr_apply : ∀ x : Euc n, fr x = r⁻¹ • (f (p + r • x) - f p) := by
    intro x
    change r⁻¹ • (hf_homeo (r • x + p) + -f p) = r⁻¹ • (f (p + r • x) - f p)
    have h1 : hf_homeo (r • x + p) = f (r • x + p) := congrArg (fun e => e (r • x + p)) hfeq
    rw [h1, add_comm (r • x) p, sub_eq_add_neg]
  have hfr_deg : HasGlobalDeg fr 1 := by
    have hA₁ : HasGlobalDeg A₁ 1 := by
      simpa using hasGlobalDeg_comp (hasGlobalDeg_addRight p) (hasGlobalDeg_smul_pos r hr_pos)
    have hA₂ : HasGlobalDeg A₂ 1 := by
      simpa using hasGlobalDeg_comp (hasGlobalDeg_smul_pos r⁻¹ (inv_pos.mpr hr_pos))
        (hasGlobalDeg_addRight (-f p))
    have hmid : HasGlobalDeg (A₁.trans hf_homeo) 1 := by
      simpa using hasGlobalDeg_comp hdeg hA₁
    simpa using hasGlobalDeg_comp hA₂ hmid
  have hfr_far : ∀ x : Euc n, R ≤ ‖x‖ → 10 < ‖fr x‖ := by
    intro x hx
    have hlip := hfinv_lip.dist_le_mul (f (p + r • x)) (f p)
    simp only [Equiv.symm_apply_apply, dist_eq_norm, add_sub_cancel_left] at hlip
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos] at hlip
    have hnorm_fr : ‖fr x‖ = r⁻¹ * ‖f (p + r • x) - f p‖ := by
      rw [hfr_apply, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr_pos)]
    have hle : ‖x‖ ≤ (K : ℝ) * ‖fr x‖ := by
      have hmul := mul_le_mul_of_nonneg_left hlip (inv_pos.mpr hr_pos).le
      rw [← mul_assoc, inv_mul_cancel₀ hr_pos.ne', one_mul] at hmul
      have hrhs : r⁻¹ * ((K : ℝ) * ‖f (p + r • x) - f p‖) = (K : ℝ) * ‖fr x‖ := by
        rw [hnorm_fr]; ring
      linarith
    have hge : 10 * (K : ℝ) + 1 ≤ ‖x‖ := le_trans (le_max_left _ _) hx
    by_contra hle10
    push Not at hle10
    have h1 : (K : ℝ) * ‖fr x‖ ≤ (K : ℝ) * 10 := mul_le_mul_of_nonneg_left hle10 K.coe_nonneg
    linarith
  have hfr_close_L : ∀ x ∈ Metric.closedBall (0 : Euc n) R, ‖fr x - L x‖ < 1 / 2 := by
    intro x hx
    have hxn : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
    have hdist : dist (p + r • x) p < δ := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos]
      have hmul : r * ‖x‖ ≤ r * R := mul_le_mul_of_nonneg_left hxn hr_pos.le
      have hrR : r * R = δ / 2 := by dsimp [r]; field_simp [hR_pos.ne']
      linarith
    have hb := hδ_bound hdist
    simp only [add_sub_cancel_left] at hb
    have hdiff_eq : fr x - L x = r⁻¹ • (f (p + r • x) - f p - L (r • x)) := by
      rw [hfr_apply, smul_sub r⁻¹ (f (p + r • x) - f p) (L (r • x)),
        map_smul, smul_smul, inv_mul_cancel₀ hr_pos.ne', one_smul]
    rw [hdiff_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr_pos)]
    have hnorm_rx : ‖r • x‖ = r * ‖x‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos]
    rw [hnorm_rx] at hb
    have hmul : r⁻¹ * ‖f (p + r • x) - f p - L (r • x)‖ ≤ r⁻¹ * (1 / (4 * R) * (r * ‖x‖)) :=
      mul_le_mul_of_nonneg_left hb (inv_pos.mpr hr_pos).le
    have hsimp : r⁻¹ * (1 / (4 * R) * (r * ‖x‖)) = ‖x‖ / (4 * R) := by
      field_simp [hr_pos.ne', hR_pos.ne']
    have hle14 : ‖x‖ / (4 * R) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith
  obtain ⟨F, hF_cd, hF_approx⟩ := exists_contDiff_approx
    (isCompact_closedBall (0 : Euc n) R) fr.continuous.continuousOn (by norm_num : (0 : ℝ) < 1 / 2)
  have hdeg_F : approxDeg R F (stdBump n) = 1 :=
    hfr_deg R hR_pos (fun x hx => lt_trans (by norm_num) (hfr_far x hx)) F hF_cd
      (fun x hx => lt_trans (hF_approx x hx) (by norm_num))
  have hhom : approxDeg R F (stdBump n) = approxDeg R L (stdBump n) := by
    refine approxDeg_lin_homotopy_eq hR_pos hF_cd L.contDiff (stdBump_contDiff n)
      fun t ht x hx hmem => ?_
    have hxn : ‖x‖ = R := by simpa [Metric.mem_sphere, dist_zero_right] using hx
    have hx_c : x ∈ Metric.closedBall (0 : Euc n) R := Metric.sphere_subset_closedBall hx
    have hLx : 10 < ‖L x‖ := hL_far x (le_of_eq hxn.symm)
    have hFL : ‖F x - L x‖ < 1 := by
      have h1 := hF_approx x hx_c
      have h2 := hfr_close_L x hx_c
      have htri := norm_add_le (F x - fr x) (fr x - L x)
      rw [sub_add_sub_cancel] at htri
      linarith
    have heq : (1 - t) • F x + t • L x - L x = (1 - t) • (F x - L x) := by
      ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hdist_L : ‖(1 - t) • F x + t • L x - L x‖ < 1 := by
      rw [heq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht.2)]
      have hle1 : 1 - t ≤ 1 := by linarith [ht.1]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) hle1) hFL
    have hlt1 : ‖(1 - t) • F x + t • L x‖ < 1 := by
      simpa [Metric.mem_ball, dist_zero_right] using stdBump_tsupport_subset n hmem
    have hsub := norm_sub_norm_le (L x) ((1 - t) • F x + t • L x)
    rw [norm_sub_rev] at hsub
    linarith
  have hdeg_L : approxDeg R L (stdBump n) = if 0 < LinearMap.det L.toLinearMap then 1 else -1 :=
    hasGlobalDeg_linearEquiv L R hR_pos (fun x hx => lt_trans (by norm_num) (hL_far x hx))
      L L.contDiff (fun x _ => by simp)
  have h1eq : (1 : ℝ) = if 0 < LinearMap.det L.toLinearMap then 1 else -1 := by
    linarith
  by_contra hnot
  rw [if_neg hnot] at h1eq
  norm_num at h1eq

/- Section 6: Rademacher differentiability and bi-Lipschitz null-set pullback -/

private lemma exists_invertible_fderiv {n : ℕ} (f : Equiv.Perm (Euc n))
    (hf : IsBiLipschitz f) :
    ∃ (p : Euc n) (L : Euc n ≃L[ℝ] Euc n), HasFDerivAt f L.toContinuousLinearMap p := by
  rcases hf with ⟨K, hf_lip, hfinv_lip⟩
  have h1 : ∀ᵐ x ∂(volume : Measure (Euc n)), DifferentiableAt ℝ f x :=
    hf_lip.ae_differentiableAt
  have h2 : ∀ᵐ y ∂(volume : Measure (Euc n)), DifferentiableAt ℝ f.symm y :=
    hfinv_lip.ae_differentiableAt
  let N : Set (Euc n) := {y | ¬ DifferentiableAt ℝ f.symm y}
  have hN_zero : (volume : Measure (Euc n)) N = 0 := MeasureTheory.ae_iff.mp h2
  have hpre_eq : f ⁻¹' N = f.symm '' N := by
    ext x
    constructor
    · intro hx; exact ⟨f x, hx, f.symm_apply_apply x⟩
    · rintro ⟨y, hy, rfl⟩; simpa using hy
  have hpre_zero : (volume : Measure (Euc n)) (f ⁻¹' N) = 0 := by
    rw [hpre_eq]
    have hvol : (Measure.hausdorffMeasure (Fintype.card (Fin n) : ℝ) : Measure (Euc n)) = volume :=
      hausdorffMeasure_pi_real
    have hle := hfinv_lip.hausdorffMeasure_image_le (Nat.cast_nonneg (Fintype.card (Fin n))) N
    rw [hvol, hN_zero, mul_zero] at hle
    exact nonpos_iff_eq_zero.mp hle
  have h2' : ∀ᵐ x ∂(volume : Measure (Euc n)), DifferentiableAt ℝ f.symm (f x) :=
    MeasureTheory.ae_iff.mpr hpre_zero
  have hboth : ∀ᵐ x ∂(volume : Measure (Euc n)),
      DifferentiableAt ℝ f x ∧ DifferentiableAt ℝ f.symm (f x) := h1.and h2'
  have hex : ∃ p : Euc n, DifferentiableAt ℝ f p ∧ DifferentiableAt ℝ f.symm (f p) := by
    by_contra hall
    push Not at hall
    have huniv : {x : Euc n | ¬ (DifferentiableAt ℝ f x ∧ DifferentiableAt ℝ f.symm (f x))} = Set.univ := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, not_and]
      exact hall x
    have hvol_univ : (volume : Measure (Euc n)) Set.univ = 0 := by
      rw [← huniv]
      exact MeasureTheory.ae_iff.mp hboth
    have hball_pos : 0 < (volume : Measure (Euc n)) (Metric.ball (0 : Euc n) 1) :=
      Metric.measure_ball_pos volume 0 zero_lt_one
    have hball_le : (volume : Measure (Euc n)) (Metric.ball (0 : Euc n) 1) ≤
        (volume : Measure (Euc n)) Set.univ := measure_mono (Set.subset_univ _)
    rw [hvol_univ] at hball_le
    exact (not_le_of_gt hball_pos) hball_le
  obtain ⟨p, hfp, hfip⟩ := hex
  let A : Euc n →L[ℝ] Euc n := fderiv ℝ f p
  let B : Euc n →L[ℝ] Euc n := fderiv ℝ f.symm (f p)
  have hBA : B.comp A = ContinuousLinearMap.id ℝ (Euc n) := by
    have hcomp : HasFDerivAt (f.symm ∘ f) (B.comp A) p := hfip.hasFDerivAt.comp p hfp.hasFDerivAt
    have hid : (f.symm ∘ f : Euc n → Euc n) = id := funext f.symm_apply_apply
    rw [hid] at hcomp
    exact hcomp.unique (hasFDerivAt_id p)
  have hAB : A.comp B = ContinuousLinearMap.id ℝ (Euc n) := by
    have hfp' : DifferentiableAt ℝ f (f.symm (f p)) := by simpa using hfp
    have hcomp : HasFDerivAt (f ∘ f.symm) (A.comp B) (f p) :=
      (by simpa [A] using hfp'.hasFDerivAt : HasFDerivAt f A (f.symm (f p))).comp (f p) hfip.hasFDerivAt
    have hid : (f ∘ f.symm : Euc n → Euc n) = id := funext f.apply_symm_apply
    rw [hid] at hcomp
    exact hcomp.unique (hasFDerivAt_id (f p))
  let L : Euc n ≃L[ℝ] Euc n :=
    { toLinearMap := A.toLinearMap
      invFun := B
      left_inv := fun v => by
        change (B.comp A) v = v
        rw [hBA]; rfl
      right_inv := fun v => by
        change (A.comp B) v = v
        rw [hAB]; rfl
      continuous_toFun := A.continuous
      continuous_invFun := B.continuous }
  refine ⟨p, L, ?_⟩
  have hL_eq : L.toContinuousLinearMap = A := by ext v; rfl
  rw [hL_eq]
  exact hfp.hasFDerivAt

/- Section 7: Transport from EuclideanSpace ℝ (Fin n) to Euc n and main theorem -/

private lemma main_proof : OMA.R_mo_462318_R1.H2 := by
  intro n _ F hF_lip hF_top
  let e_lin : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] Euc n := WithLp.linearEquiv 2 ℝ (Fin n → ℝ)
  let e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] Euc n :=
    { toLinearEquiv := e_lin
      continuous_toFun := e_lin.toLinearMap.continuous_of_finiteDimensional
      continuous_invFun := e_lin.symm.toLinearMap.continuous_of_finiteDimensional }
  let conj : Equiv.Perm (EuclideanSpace ℝ (Fin n)) → Equiv.Perm (Euc n) :=
    fun g => (e.symm.toEquiv.trans g).trans e.toEquiv
  let f : Equiv.Perm (Euc n) := conj F
  have hf_lip : IsBiLipschitz f := by
    rcases hF_lip with ⟨K, hF1, hF2⟩
    let C : NNReal := ‖e.toContinuousLinearMap‖₊ * K * ‖e.symm.toContinuousLinearMap‖₊
    refine ⟨C, ?_, ?_⟩
    · have h1 : LipschitzWith (‖e.toContinuousLinearMap‖₊ * (K * ‖e.symm.toContinuousLinearMap‖₊))
          (fun x : Euc n => e (F (e.symm x))) :=
        e.toContinuousLinearMap.lipschitz.comp (hF1.comp e.symm.toContinuousLinearMap.lipschitz)
      change LipschitzWith C (fun x : Euc n => e (F (e.symm x)))
      simpa [C, mul_assoc] using h1
    · have h2 : LipschitzWith (‖e.toContinuousLinearMap‖₊ * (K * ‖e.symm.toContinuousLinearMap‖₊))
          (fun x : Euc n => e (F.symm (e.symm x))) :=
        e.toContinuousLinearMap.lipschitz.comp (hF2.comp e.symm.toContinuousLinearMap.lipschitz)
      change LipschitzWith C (fun x : Euc n => e (F.symm (e.symm x)))
      simpa [C, mul_assoc] using h2
  have hf_top : TopStable f := by
    have hconj_prod : ∀ l' : List (Equiv.Perm (EuclideanSpace ℝ (Fin n))),
        (l'.map conj).prod = conj l'.prod := by
      intro l'
      induction l' with
      | nil =>
        ext1 x; change x = e (e.symm x); simp
      | cons a t ih =>
        rw [List.map_cons, List.prod_cons, List.prod_cons, ih]
        ext1 x
        change e (a (e.symm (e (t.prod (e.symm x))))) = e (a (t.prod (e.symm x)))
        simp
    rcases hF_top with ⟨l, hl, hprod⟩
    refine ⟨l.map conj, ?_, ?_⟩
    · intro g hg
      rcases List.mem_map.mp hg with ⟨G, hG, rfl⟩
      obtain ⟨⟨hGc1, hGc2⟩, ⟨U, hU, ⟨u, hu⟩, hfix⟩⟩ := hl G hG
      refine ⟨⟨e.continuous.comp (hGc1.comp e.symm.continuous),
          e.continuous.comp (hGc2.comp e.symm.continuous)⟩, ?_⟩
      refine ⟨e.symm ⁻¹' U, hU.preimage e.symm.continuous, ⟨e u, by simpa using hu⟩, fun x hx => ?_⟩
      change e (G (e.symm x)) = x
      rw [hfix (e.symm x) hx, e.apply_symm_apply]
    · rw [hconj_prod l, hprod]
  obtain ⟨p₀, L₀, hf_deriv⟩ := exists_invertible_fderiv f hf_lip
  obtain ⟨hf_homeo, hfeq, hdeg⟩ := hasGlobalDeg_of_topStable hf_top
  rcases hf_lip with ⟨Kf, _, hfinv_lip⟩
  have hdet_pos₀ : 0 < LinearMap.det L₀.toLinearMap :=
    det_pos_of_hasFDerivAt f hfinv_lip hfeq hdeg hf_deriv
  let p : EuclideanSpace ℝ (Fin n) := e.symm p₀
  let L : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) := (e.trans L₀).trans e.symm
  refine ⟨p, L, ?_, ?_⟩
  · have hFeq : (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =
        fun x => e.symm (f (e x)) := by
      funext x
      change F x = e.symm (e (F (e.symm (e x))))
      simp
    rw [hFeq]
    have h1 : HasFDerivAt f L₀.toContinuousLinearMap (e p) := by
      simpa [p] using hf_deriv
    have h2 : HasFDerivAt (fun x => f (e x)) (L₀.toContinuousLinearMap.comp e.toContinuousLinearMap) p :=
      h1.comp p e.hasFDerivAt
    have h3 : HasFDerivAt (fun x => e.symm (f (e x)))
        (e.symm.toContinuousLinearMap.comp (L₀.toContinuousLinearMap.comp e.toContinuousLinearMap)) p :=
      e.symm.hasFDerivAt.comp p h2
    have hLeq : e.symm.toContinuousLinearMap.comp (L₀.toContinuousLinearMap.comp e.toContinuousLinearMap) =
        L.toContinuousLinearMap := by
      ext v; rfl
    rw [hLeq] at h3
    exact h3
  · have hconj : LinearMap.det (e_lin.symm.toLinearMap.comp (L₀.toLinearMap.comp e_lin.toLinearMap)) =
        LinearMap.det L₀.toLinearMap := by
      simpa [LinearEquiv.conj_apply] using LinearMap.det_conj L₀.toLinearMap e_lin.symm
    have hL_eq : L.toLinearMap = e_lin.symm.toLinearMap.comp (L₀.toLinearMap.comp e_lin.toLinearMap) := by
      ext v; rfl
    rw [hL_eq, hconj]
    exact hdet_pos₀

end

end OMA.Proof_mo_462318_R1_H2

/-! 在高度 1 和 2 处满足伸缩相容条件的映射可以铺满整个上半空间。近点对放到同一加宽薄层中估计，远点对用相对于高度的位移界估计。 -/

noncomputable section
namespace DyadicStability

open OMA.S_mo_462318 Set Metric
open scoped NNReal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def band (t : E →ₗ[ℝ] ℝ) (r : ℝ) : Set E := {x | 1 - r ≤ t x ∧ t x ≤ 2 + r}

structure Pattern (t : E →ₗ[ℝ] ℝ) (r : ℝ) (f : E → E) : Prop where
  small : ∀ x ∈ band t 0, dist (f x) x ≤ r
  lip : ∃ K : ℝ≥0, LipschitzOnWith K f (band t r)
  join : ∀ x, 1 - r ≤ t x → t x ≤ 1 + r → f ((2 : ℝ) • x) = (2 : ℝ) • f x

private theorem level_exists (u : ℝ) (hu : 0 < u) :
    ∃ n : ℤ, (2 : ℝ)^n ≤ u ∧ u < 2 * (2 : ℝ)^n := by
  obtain ⟨n, hl, hr⟩ := exists_mem_Ico_zpow hu (show (1 : ℝ) < 2 by norm_num)
  rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one, mul_comm] at hr
  exact ⟨n, hl, hr⟩

def unfoldBand (t : E →ₗ[ℝ] ℝ) (f : E → E) (x : E) : E :=
  if h : 0 < t x then
    let d := (2 : ℝ) ^ (level_exists _ h).choose
    d • f (d⁻¹ • x)
  else x

variable {t : E →ₗ[ℝ] ℝ} {r : ℝ} {f g : E → E}

private theorem scaled_dist {d : ℝ} (hd : 0 < d) (x y : E) :
    dist (d • x) (d • y) = d * dist x y := by
  simp only [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hd]

private theorem in_band {x : E} {d : ℝ} (hd : 0 < d)
    (h₁ : d ≤ t x) (h₂ : t x < 2 * d) : d⁻¹ • x ∈ band t 0 := by
  change 1 - 0 ≤ t _ ∧ t _ ≤ 2 + 0
  rw [map_smul, smul_eq_mul, ← div_eq_inv_mul, le_div_iff₀ hd, div_le_iff₀ hd]
  constructor <;> linarith

private theorem unfoldBand_eq (hr : r < 1/4) (hf : Pattern t r f)
    (n : ℤ) (x : E) (hx : x ∈ band t r) :
    unfoldBand t f ((2 : ℝ)^n • x) = (2 : ℝ)^n • f x := by
  obtain ⟨hl, hu⟩ := hx
  have hd : 0 < (2 : ℝ)^n := by positivity
  have hpos : 0 < t ((2 : ℝ)^n • x) := by
    rw [map_smul, smul_eq_mul]
    exact mul_pos hd (by linarith)
  unfold unfoldBand
  rw [dif_pos hpos]
  generalize hn : (level_exists _ hpos).choose = m
  have hm := (level_exists _ hpos).choose_spec
  rw [hn, map_smul, smul_eq_mul] at hm
  clear hn
  have hmono : StrictMono (fun k : ℤ => (2 : ℝ)^k) :=
    zpow_right_strictMono₀ (by norm_num)
  have hm₁ : n ≤ m+1 := by
    by_contra! h
    have a : (2 : ℝ)^(m+2) ≤ 2^n := hmono.monotone (by omega : m+2 ≤ n)
    rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_ofNat] at a
    nlinarith [mul_pos hd (show 0 < t x - 1/2 by linarith)]
  have hm₂ : m ≤ n+1 := by
    by_contra! h
    have a : (2 : ℝ)^(n+2) ≤ 2^m := hmono.monotone (by omega : n+2 ≤ m)
    rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_ofNat] at a
    nlinarith [mul_pos hd (show 0 < 3 - t x by linarith)]
  dsimp only
  rcases (show m+1 = n ∨ m = n ∨ m = n+1 by omega) with he | he | he
  · subst n
    rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one] at hm ⊢
    have hx' : t x < 1 := by
      apply lt_of_mul_lt_mul_left _ (show 0 ≤ (2 : ℝ)^m by positivity)
      nlinarith [hm.2]
    rw [← mul_smul, inv_mul_cancel_left₀ (by positivity : (2 : ℝ)^m ≠ 0),
      hf.join x hl (by linarith), mul_smul]
  · subst m
    rw [inv_smul_smul₀ hd.ne']
  · subst m
    rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one] at hm ⊢
    have hx' : 2 ≤ t x := le_of_mul_le_mul_left hm.1 hd
    have ht' : t ((2 : ℝ)⁻¹ • x) = (2 : ℝ)⁻¹ * t x := by rw [map_smul, smul_eq_mul]
    have he := hf.join ((2 : ℝ)⁻¹ • x) (by linarith) (by linarith)
    rw [smul_inv_smul₀ (by norm_num : (2 : ℝ) ≠ 0)] at he
    rw [mul_inv_rev, mul_smul, mul_smul, inv_smul_smul₀ hd.ne', ← he]

private theorem unfoldBand_close (hr : r < 1/4) (hr₀ : 0 < r) (hf : Pattern t r f)
    (x : E) : dist (unfoldBand t f x) x ≤ max (t x) 0 := by
  by_cases h : 0 < t x
  · obtain ⟨n,h₁,h₂⟩ := level_exists _ h
    set d := (2 : ℝ)^n
    have hd : 0 < d := by unfold d; positivity
    have hz := in_band hd h₁ h₂
    have hz' : d⁻¹ • x ∈ band t r := ⟨by linarith [hz.1], by linarith [hz.2]⟩
    have he := unfoldBand_eq hr hf n _ hz'
    rw [smul_inv_smul₀ hd.ne'] at he
    rw [he, max_eq_left h.le]
    calc
      _ = dist (d • f (d⁻¹ • x)) (d • d⁻¹ • x) := by rw [smul_inv_smul₀ hd.ne']
      _ = d * dist (f (d⁻¹ • x)) (d⁻¹ • x) := scaled_dist hd _ _
      _ ≤ d * r := mul_le_mul_of_nonneg_left (hf.small _ hz) hd.le
      _ ≤ t x := by nlinarith
  · simp [unfoldBand, h, max_eq_right (not_lt.mp h)]

private theorem unfoldBand_lip (ht : LipschitzWith 1 t)
    (hr : r < 1/4) (hr₀ : 0 < r) (hf : Pattern t r f) :
    ∃ K : ℝ≥0, LipschitzWith K (unfoldBand t f) := by
  obtain ⟨K, hK⟩ := hf.lip
  let C := max (K : ℝ) (1 + 4 / r)
  have hc : (K : ℝ) ≤ C := le_max_left _ _
  have hc' : 1 + 4 / r ≤ C := le_max_right _ _
  have h1 : 1 ≤ C := by linarith [show 0 < 4 / r by positivity]
  refine ⟨⟨C, by linarith⟩, LipschitzWith.of_dist_le_mul ?_⟩
  intro x y
  change dist _ _ ≤ C * dist x y
  have hxy : |t x - t y| ≤ dist x y := by simpa [Real.dist_eq] using ht.dist_le_mul x y
  wlog h : t y ≤ t x generalizing x y
  · rw [dist_comm, dist_comm x y]
    exact this y x (by rwa [abs_sub_comm, dist_comm]) (le_of_not_ge h)
  by_cases hs : 4 * dist x y ≤ 2 * r * t x ∧ 0 < t x
  · obtain ⟨n,h₁,h₂⟩ := level_exists _ hs.2
    set d := (2 : ℝ)^n
    have hd : 0 < d := by unfold d; positivity
    have hx := in_band hd h₁ h₂
    have hx' : d⁻¹ • x ∈ band t r := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hy' : d⁻¹ • y ∈ band t r := by
      change 1 - r ≤ t _ ∧ t _ ≤ 2 + r
      rw [map_smul, smul_eq_mul, ← div_eq_inv_mul, le_div_iff₀ hd, div_le_iff₀ hd]
      constructor <;> nlinarith [le_trans (le_abs_self _) hxy, hs.1]
    have a := unfoldBand_eq hr hf n _ hx'
    have b := unfoldBand_eq hr hf n _ hy'
    rw [smul_inv_smul₀ hd.ne'] at a b
    rw [a,b,scaled_dist hd]
    refine (mul_le_mul_of_nonneg_left (hK.dist_le_mul _ hx' _ hy') hd.le).trans ?_
    rw [scaled_dist (inv_pos.mpr hd)]
    calc
      _ = K * dist x y := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hc dist_nonneg
  · have hb : max (t x) 0 ≤ 2 / r * dist x y := by
      rw [max_le_iff, div_mul_eq_mul_div]
      refine ⟨(le_div_iff₀ hr₀).mpr ?_, by positivity⟩
      by_cases hh : 0 < t x
      · have hl : ¬4 * dist x y ≤ 2 * r * t x := fun hp => hs ⟨hp, hh⟩
        linarith
      · nlinarith [dist_nonneg (x := x) (y := y)]
    have hx := (unfoldBand_close hr hr₀ hf x).trans hb
    have hy := (unfoldBand_close hr hr₀ hf y).trans ((max_le_max h le_rfl).trans hb)
    have hu := mul_le_mul_of_nonneg_right hc' (dist_nonneg (x := x) (y := y))
    rw [show (4 : ℝ) / r = 2 * (2 / r) by ring] at hu
    linarith [dist_triangle (unfoldBand t f x) x (unfoldBand t f y),
      dist_triangle x y (unfoldBand t f y), dist_comm y (unfoldBand t f y),
      show (4 : ℝ) / r = 2 * (2 / r) by ring]

private theorem unfoldBand_left (ht : LipschitzWith 1 t)
    (hr : r < 1/4) (hr₀ : 0 < r) (hf : Pattern t r f) (hg : Pattern t r g)
    (inv : ∀ x ∈ band t 0, g (f x) = x) :
    Function.LeftInverse (unfoldBand t g) (unfoldBand t f) := by
  intro x
  by_cases h : 0 < t x
  · obtain ⟨n,h₁,h₂⟩ := level_exists _ h
    set d := (2 : ℝ)^n
    have hd : 0 < d := by unfold d; positivity
    have hz := in_band hd h₁ h₂
    have hz' : d⁻¹ • x ∈ band t r := ⟨by linarith [hz.1], by linarith [hz.2]⟩
    have hp : |t (f (d⁻¹ • x)) - t (d⁻¹ • x)| ≤ r := by
      have hb := ht.dist_le_mul (f (d⁻¹ • x)) (d⁻¹ • x)
      rw [Real.dist_eq, NNReal.coe_one, one_mul] at hb
      exact hb.trans (hf.small _ hz)
    have hw : f (d⁻¹ • x) ∈ band t r :=
      ⟨by linarith [(abs_le.mp hp).1, hz.1], by linarith [(abs_le.mp hp).2, hz.2]⟩
    have he := unfoldBand_eq hr hf n _ hz'
    rw [smul_inv_smul₀ hd.ne'] at he
    rw [he, unfoldBand_eq hr hg n _ hw, inv _ hz, smul_inv_smul₀ hd.ne']
  · simp [unfoldBand, h]

theorem extend_pattern (ht : LipschitzWith 1 t)
    (hr : r < 1/4) (hr₀ : 0 < r) (hf : Pattern t r f) (hg : Pattern t r g)
    (inv : ∀ x ∈ band t 0, g (f x) = x) (inv' : ∀ x ∈ band t 0, f (g x) = x) :
    ∃ G : Equiv.Perm E, IsBiLipschitz G ∧
      (∀ x, t x ≤ 0 → G x = x) ∧ EqOn G f (band t r) := by
  let G : Equiv.Perm E := ⟨_, _, unfoldBand_left ht hr hr₀ hf hg inv,
    unfoldBand_left ht hr hr₀ hg hf inv'⟩
  obtain ⟨K,hK⟩ := unfoldBand_lip ht hr hr₀ hf
  obtain ⟨L,hL⟩ := unfoldBand_lip ht hr hr₀ hg
  refine ⟨G, ⟨max K L, hK.weaken (le_max_left _ _), hL.weaken (le_max_right _ _)⟩,
    fun x hx => ?_, fun x hx => ?_⟩
  · change unfoldBand _ _ _ = _
    rw [unfoldBand, dif_neg (not_lt.mpr hx)]
  · change unfoldBand t f x = f x
    simpa using unfoldBand_eq hr hf 0 x hx

open scoped Topology

end DyadicStability
end

/-! 用序列描述趋近恒等的局部映射。Bridge 表示两端分别符合指定局部映射的薄层。repeatPiece 使用 Brown 的折叠方法，在薄层内重用较低的一段，使相邻参数间的过渡总有足够的空间。 -/

noncomputable section

namespace Collar
open Filter Set Metric
open scoped Topology NNReal

variable {X : Type} [NormedAddCommGroup X]

abbrev W (X : Type) := X × ℝ
abbrev Seq (X : Type) := ℕ → W X → W X

def Near (a : ℝ) (P : ℕ → W X → Prop) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, ∀ x, |x.2 - a| < δ → P n x

theorem Near.mono {a : ℝ} {P Q : ℕ → W X → Prop}
    (h : Near a P) (hp : ∀ n x, P n x → Q n x) : Near a Q := by
  obtain ⟨δ,hδ,h⟩ := h
  exact ⟨δ,hδ,h.mono fun n hn x hx => hp n x (hn x hx)⟩

theorem Near.and {a : ℝ} {P Q : ℕ → W X → Prop}
    (h : Near a P) (k : Near a Q) : Near a (fun n x => P n x ∧ Q n x) := by
  obtain ⟨δ,hδ,h⟩ := h
  obtain ⟨ε,hε,k⟩ := k
  refine ⟨min δ ε, lt_min hδ hε, ?_⟩
  filter_upwards [h,k] with n hn kn x hx
  exact ⟨hn x (lt_min_iff.mp hx).1, kn x (lt_min_iff.mp hx).2⟩

theorem near_lt (a : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    Near a (fun _ (x : W X) => |x.2 - a| < δ) :=
  ⟨δ,hδ,Eventually.of_forall fun _ _ hx => hx⟩

abbrev tube (a δ : ℝ) : Set (W X) := {x | |x.2 - a| < δ}

def Same (a : ℝ) (f g : Seq X) := Near a (fun n x => f n x = g n x)

theorem Same.refl {a : ℝ} (f : Seq X) : Same a f f :=
  ⟨1,one_pos,Eventually.of_forall fun _ _ _ => rfl⟩

theorem Same.symm {a : ℝ} {f g : Seq X} (h : Same a f g) : Same a g f :=
  Near.mono h fun _ _ hx => hx.symm

theorem Same.trans {a : ℝ} {f g k : Seq X} (h : Same a f g) (h' : Same a g k) :
    Same a f k := Near.mono (Near.and h h') fun _ _ hx => hx.1.trans hx.2

structure Goes (a b : ℝ) (f : Seq X) : Prop where
  moves : ∀ ε : ℝ, 0 < ε →
    Near a (fun n x => dist (f n x) (x.1,b) < ε)
  lip : ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, ∃ K : ℝ≥0, LipschitzOnWith K (f n) (tube a δ)

variable {a b c : ℝ} {f g k : Seq X}

theorem Goes.snd (h : Goes a b f) {δ : ℝ} (hδ : 0 < δ) :
    Near a (fun n x => |(f n x).2 - b| < δ) :=
  (h.moves δ hδ).mono fun n x hx => by
    rw [Prod.dist_eq,Real.dist_eq] at hx
    exact (max_lt_iff.mp hx).2

theorem Goes.pull (h : Goes a b f) {P : ℕ → W X → Prop} (hp : Near b P) :
    Near a (fun n x => P n (f n x)) := by
  obtain ⟨δ,hδ,hu⟩ := hp
  obtain ⟨ε,hε,hw⟩ := h.snd hδ
  refine ⟨ε,hε,?_⟩
  filter_upwards [hu,hw] with n hn kn x hx
  exact hn _ (kn x hx)

theorem Goes.close (h : Goes a a f) {ε : ℝ} (he : 0 < ε) :
    Near a (fun n x => dist (f n x) x < ε) := by
  refine ((h.moves _ (half_pos he)).and (near_lt a (half_pos he))).mono ?_
  rintro n x ⟨h1,h2⟩
  rw [Prod.dist_eq, max_lt_iff,Real.dist_eq] at h1 ⊢
  exact ⟨by linarith [h1.1], by
    rw [abs_lt] at h2 ⊢
    have := abs_lt.mp h1.2
    constructor <;> linarith⟩

def chain (g f : Seq X) : Seq X := fun n x => g n (f n x)

theorem Goes.comp (hg : Goes b c g) (hf : Goes a b f) : Goes a c (chain g f) := by
  constructor
  · intro ε hε
    have hh := half_pos hε
    refine ((hf.pull (hg.moves _ hh)).and (hf.moves _ hh)).mono ?_
    rintro n x ⟨h1,h2⟩
    have h3 : dist ((f n x).1, c) (x.1,c) < ε / 2 := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
      rw [Prod.dist_eq] at h2
      exact (max_lt_iff.mp h2).1
    unfold chain
    exact (dist_triangle _ ((f n x).1,c) _).trans_lt (by linarith)
  · obtain ⟨δ,hδ,hg'⟩ := hg.lip
    obtain ⟨ε,hε,hf'⟩ := hf.lip
    obtain ⟨r,hr,hr'⟩ := hf.snd hδ
    refine ⟨min ε r,lt_min hε hr,?_⟩
    filter_upwards [hg',hf',hr'] with n hn kn rn
    obtain ⟨L,hL⟩ := hn
    obtain ⟨K,hK⟩ := kn
    refine ⟨L*K, hL.comp (hK.mono ?_) ?_⟩
    · intro x hx
      exact (lt_min_iff.mp (show |x.2-a| < min ε r from hx)).1
    · exact fun x hx => rn x (lt_min_iff.mp hx).2

theorem Goes.congr (hf : Goes a b f) (he : Same a f g) : Goes a b g := by
  constructor
  · intro ε hε
    exact ((hf.moves _ hε).and he).mono fun n x hx => hx.2 ▸ hx.1
  · obtain ⟨δ,hδ,h⟩ := hf.lip
    obtain ⟨r,hr,k⟩ := he
    refine ⟨min δ r,lt_min hδ hr,?_⟩
    filter_upwards [h,k] with n hn kn
    obtain ⟨K,hK⟩ := hn
    refine ⟨K,LipschitzOnWith.of_dist_le_mul ?_⟩
    intro x hx y hy
    rw [← kn x (lt_min_iff.mp hx).2, ← kn y (lt_min_iff.mp hy).2]
    exact hK.dist_le_mul _ (lt_min_iff.mp (show |x.2-a| < min δ r from hx)).1 _ (lt_min_iff.mp (show |y.2-a| < min δ r from hy)).1

structure Iso (X : Type) where
  f : Seq X
  g : Seq X

def Iso.rev (p : Iso X) : Iso X := ⟨p.g,p.f⟩
def cat (q p : Iso X) : Iso X := ⟨chain q.f p.f, chain p.g q.g⟩

structure Good (a b : ℝ) (p : Iso X) : Prop where
  fw : Goes a b p.f
  bw : Goes b a p.g
  back : Near a (fun n x => p.g n (p.f n x) = x)
  forth : Near b (fun n x => p.f n (p.g n x) = x)

structure Match (a : ℝ) (p q : Iso X) : Prop where
  fw : Same a p.f q.f
  bw : Same a p.g q.g

variable {p q s : Iso X}

theorem Match.refl (p : Iso X) : Match a p p := ⟨Same.refl _,Same.refl _⟩
theorem Match.symm (h : Match a p q) : Match a q p := ⟨h.fw.symm,h.bw.symm⟩
theorem Match.trans (h : Match a p q) (i : Match a q s) : Match a p s :=
  ⟨h.fw.trans i.fw, h.bw.trans i.bw⟩

theorem Good.rev (h : Good a b p) : Good b a p.rev := ⟨h.bw,h.fw,h.forth,h.back⟩

theorem Good.comp (hq : Good b c q) (hp : Good a b p) : Good a c (cat q p) := by
  refine ⟨hq.fw.comp hp.fw, hp.bw.comp hq.bw, ?_, ?_⟩
  · refine ((hp.fw.pull hq.back).and hp.back).mono ?_
    intro n x hx
    exact (congrArg (p.g n) hx.1).trans hx.2
  · refine ((hq.bw.pull hp.forth).and hq.forth).mono ?_
    intro n x hx
    exact (congrArg (q.f n) hx.1).trans hx.2

theorem Good.congr (hp : Good a a p) (he : Match a p q) : Good a a q := by
  refine ⟨hp.fw.congr he.fw,hp.bw.congr he.bw,?_,?_⟩
  · refine ((hp.fw.pull he.bw).and (Near.and he.fw hp.back)).mono ?_
    intro n x hx
    rw [← hx.2.1, ← hx.1, hx.2.2]
  · refine ((hp.bw.pull he.fw).and (Near.and he.bw hp.forth)).mono ?_
    intro n x hx
    rw [← hx.2.1, ← hx.1, hx.2.2]

def liftR (u : ℝ → ℝ) : Seq X := fun _ x => (x.1,u x.2)

theorem liftR_goes {u : ℝ → ℝ} (hu : Continuous u) (hl : ∃ K, LipschitzWith K u)
    (he : u a = b) : Goes (X := X) a b (liftR u) := by
  constructor
  · intro ε hε
    obtain ⟨δ,hδ,h⟩ := Metric.continuousAt_iff.mp (hu.continuousAt (x := a)) ε hε
    refine ⟨δ,hδ,Eventually.of_forall fun n x hx => ?_⟩
    have h' := h (show dist x.2 a < δ by rwa [Real.dist_eq])
    rw [he] at h'
    simpa [liftR,Prod.dist_eq,hε,dist_nonneg] using h'
  · obtain ⟨K,hK⟩ := hl
    refine ⟨1,one_pos,Eventually.of_forall fun n => ⟨max 1 K, ?_⟩⟩
    refine LipschitzOnWith.of_dist_le_mul fun x _ y _ => ?_
    simp only [liftR,Prod.dist_eq,NNReal.coe_max,NNReal.coe_one]
    exact max_le
      (le_trans (le_max_left _ _) (le_mul_of_one_le_left (le_trans dist_nonneg (le_max_left _ _)) (le_max_left _ _)))
      ((hK.dist_le_mul _ _).trans (mul_le_mul (le_max_right _ _) (le_max_right _ _)
        dist_nonneg (le_trans zero_le_one (le_max_left _ _))))

def move (d : ℝ) : Iso X :=
  ⟨liftR (· + d), liftR (· - d)⟩

theorem move_good (d : ℝ) (he : a+d=b) : Good (X := X) a b (move d) := by
  refine ⟨liftR_goes (by fun_prop) ⟨1,(isometry_add_right d).lipschitz⟩ he,
    liftR_goes (u := fun x => x - d) (by fun_prop) ⟨1,by simpa [sub_eq_add_neg] using (isometry_add_right (-d)).lipschitz⟩ (by linarith),
    ⟨1,one_pos,Eventually.of_forall fun n x _ => ?_⟩,
    ⟨1,one_pos,Eventually.of_forall fun n x _ => ?_⟩⟩ <;> simp [move,liftR]

def shift (d : ℝ) (p : Iso X) := cat (move d) (cat p (move d).rev)

theorem shift_good (d : ℝ) (h : Good a a p) (he : a+d=b) : Good b b (shift d p) :=
  (move_good d he).comp (h.comp (move_good d he).rev)

theorem shift_match (d : ℝ) (h : Match a p q) (he : a+d=b) :
    Match b (shift d p) (shift d q) := by
  have hu := (move_good (X := X) d he).bw
  constructor
  · exact (hu.pull h.fw).mono fun n x hx => congrArg ((move d).f n) hx
  · exact (hu.pull h.bw).mono fun n x hx => congrArg ((move d).f n) hx

theorem shift_shift (d e : ℝ) (p : Iso X) : shift d (shift e p) = shift (d+e) p := by
  unfold shift cat move chain liftR Iso.rev
  simp only
  congr 1 <;> funext n x <;> simp [sub_sub,add_comm d e,add_assoc]

def paste (b : ℝ) (p q : Iso X) : Iso X :=
  ⟨fun n x => if x.2 ≤ b then p.f n x else q.f n x,
   fun n x => if x.2 ≤ b then p.g n x else q.g n x⟩

theorem paste_l (h : a < b) (p q : Iso X) : Match a (paste b p q) p := by
  have hs : Near a (fun _ (x : W X) => x.2 ≤ b) :=
    (near_lt a (sub_pos.mpr h)).mono fun _ x hx => by linarith [(abs_lt.mp hx).2]
  exact ⟨hs.mono fun _ _ hx => if_pos hx,hs.mono fun _ _ hx => if_pos hx⟩

theorem paste_r (h : b < a) (p q : Iso X) : Match a (paste b p q) q := by
  have hs : Near a (fun _ (x : W X) => ¬ x.2 ≤ b) :=
    (near_lt a (sub_pos.mpr h)).mono fun _ x hx => by linarith [(abs_lt.mp hx).1]
  exact ⟨hs.mono fun _ _ hx => if_neg hx,hs.mono fun _ _ hx => if_neg hx⟩

theorem paste_mid (h : Match b p q) : Match b (paste b p q) p := by
  constructor
  · exact Near.mono h.fw fun n x hx => by simp [paste,← hx]
  · exact Near.mono h.bw fun n x hx => by simp [paste,← hx]

def Bridge (p q : Iso X) : Prop :=
  ∃ (d : ℝ) (h : Iso X), 0 < d ∧ (∀ a ∈ Icc (0:ℝ) d, Good a a h) ∧
    Match 0 h p ∧ Match d h (shift d q)

theorem Bridge.trans (h : Bridge p q) (k : Bridge q s) : Bridge p s := by
  obtain ⟨d,u,hd,hu,hu₀,hu₁⟩ := h
  obtain ⟨e,v,he,hv,hv₀,hv₁⟩ := k
  refine ⟨d+e,paste d u (shift d v),add_pos hd he,?_,
    (paste_l hd _ _).trans hu₀,?_⟩
  · rintro t ⟨ht,ht'⟩
    rcases lt_trichotomy t d with hl|hl|hl
    · exact (hu t ⟨ht,hl.le⟩).congr (paste_l hl _ _).symm
    · subst t
      have ha := hu₁.trans (shift_match d hv₀ (zero_add _)).symm
      exact (hu d ⟨ht,le_rfl⟩).congr (paste_mid ha).symm
    · have hb := shift_good d (hv (t-d) ⟨by linarith, by linarith⟩) (sub_add_cancel t d)
      exact hb.congr (paste_r hl _ _).symm
  · have hm := shift_match d hv₁ (add_comm e d)
    rw [shift_shift] at hm
    exact (paste_r (by linarith : d < d+e) _ _).trans hm

theorem Good.match_of_forward (hp : Good a a p) (hq : Good a a q)
    (h : Same a p.f q.f) : Match a p q := by
  refine ⟨h, ((hp.bw.pull h).and (hp.forth.and (hp.bw.pull hq.back))).mono ?_⟩
  intro n x hx
  have ha : q.f n (p.g n x) = x := hx.1.symm.trans hx.2.1
  exact hx.2.2.symm.trans (congrArg (q.g n) ha)

def ramp (d t : ℝ) := t + max 0 (min d (d/2 - 2*t/3))
def unramp (d t : ℝ) := t - max 0 (min d (3*d/2 - 2*t))
def adjust (d : ℝ) : Iso X := ⟨liftR (ramp d), liftR (unramp d)⟩

theorem ramp_pair (d x y : ℝ) (hd : 0 < d) :
    (ramp d x = y ↔ unramp d y = x) := by
  unfold ramp unramp
  simp only [max_def,min_def]
  split_ifs <;> constructor <;> intro h <;> linarith

theorem ramp_lip (d : ℝ) : LipschitzWith 4 (ramp d) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [Real.dist_eq,ramp,max_def,min_def,NNReal.coe_ofNat]
  have h := abs_nonneg (x-y)
  split_ifs <;> rw [abs_le] <;> constructor <;>
    linarith [le_abs_self (x-y),neg_le_abs (x-y)]

theorem unramp_lip (d : ℝ) : LipschitzWith 4 (unramp d) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [Real.dist_eq,unramp,max_def,min_def,NNReal.coe_ofNat]
  have h := abs_nonneg (x-y)
  split_ifs <;> rw [abs_le] <;> constructor <;>
    linarith [le_abs_self (x-y),neg_le_abs (x-y)]

theorem adjust_good {d : ℝ} (hd : 0 < d) (e : ramp d a = b) : Good (X := X) a b (adjust d) := by
  have h1 := ramp_lip d
  have h2 := unramp_lip d
  refine ⟨liftR_goes h1.continuous ⟨_,h1⟩ e,
    liftR_goes h2.continuous ⟨_,h2⟩ ((ramp_pair _ _ _ hd).mp e),
    ⟨1,one_pos,Eventually.of_forall fun n x _ => ?_⟩,
    ⟨1,one_pos,Eventually.of_forall fun n x _ => ?_⟩⟩
  · exact Prod.ext rfl ((ramp_pair d _ _ hd).mp rfl)
  · exact Prod.ext rfl ((ramp_pair d _ _ hd).mpr rfl)

def repeatPiece (d : ℝ) (p s : Iso X) : Iso X :=
  cat p (cat (adjust d) (cat p.rev (cat (adjust d).rev (shift d s))))

theorem repeat_good {d : ℝ} (hd : 0 < d) (hp : ∀ u ∈ Icc (-d) d, Good u u p)
    (hs : ∀ u ∈ Icc (-d) 0, Good u u s) (ha : a ∈ Icc 0 d) : Good a a (repeatPiece d p s) := by
  obtain ⟨h,h'⟩ := ha
  have hu : unramp d a ∈ Icc (-d) d := by
    unfold unramp
    constructor <;> simp only [min_def,max_def] <;> split_ifs <;> linarith
  have hb := adjust_good (X := X) hd ((ramp_pair d _ _ hd).mpr (rfl : unramp d a = _))
  exact (hp a ⟨by linarith,h'⟩).comp (hb.comp ((hp _ hu).rev.comp
    (hb.rev.comp (shift_good d (hs (a-d) ⟨by linarith,by linarith⟩) (sub_add_cancel a d)))))

theorem ramp_low {d t : ℝ} (hd : 0 < d) (ht : |t - -d| < d/4) : ramp d t = t+d := by
  rw [ramp, min_eq_left (by linarith [(abs_lt.mp ht).2]), max_eq_right hd.le]

theorem ramp_high {d t : ℝ} (hd : 0 < d) (ht : |t - d| < d/4) : ramp d t = t := by
  rw [ramp, max_eq_left (by linarith [(abs_lt.mp ht).1, min_le_right d (d/2-2*t/3)]),add_zero]

theorem repeat_all {d : ℝ} (hd : 0 < d) (hp : ∀ u ∈ Icc (-d) d, Good u u p)
    (hs : ∀ u ∈ Icc (-d) 0, Good u u s) (hm : Match (-d) s p) (hm' : Match 0 s q) :
    Bridge p q := by
  refine ⟨d,repeatPiece d p s,hd,fun a => repeat_good hd hp hs,?_⟩
  have h₀ := hp 0 ⟨by linarith, hd.le⟩
  have h₁ := hp (-d) ⟨le_rfl,by linarith⟩
  have h₂ := hp d ⟨by linarith,le_rfl⟩
  have hl := (move_good (X := X) d (neg_add_cancel d)).bw
  have hr := shift_good d (hs 0 ⟨by linarith, le_rfl⟩) (zero_add _)
  have h4 : 0 < d / 4 := by positivity
  constructor
  · refine (repeat_good hd hp hs ⟨le_rfl,hd.le⟩).match_of_forward h₀ ?_
    refine (hl.pull (Near.and hm.fw ((h₁.fw.snd h4).and ((near_lt (-d) h4).and h₁.back)))).mono ?_
    rintro n x ⟨heq,ha,hb,hc⟩
    let y : W X := (x.1, x.2 - d)
    change |(p.f n y).2 - -d| < d/4 at ha
    change |y.2 - -d| < d/4 at hb
    change p.g n (p.f n y) = y at hc
    have he : (adjust d).g n ((shift d s).f n x) = p.f n y := by
      change (adjust d).g n ((move d).f n (s.f n y)) = _
      change s.f n y = p.f n y at heq
      rw [heq]
      refine Prod.ext rfl ?_
      exact (ramp_pair d _ _ hd).mp (ramp_low hd ha)
    change p.f n ((adjust d).f n (p.g n ((adjust d).g n ((shift d s).f n x)))) = p.f n x
    rw [he,hc]
    exact congrArg (p.f n) (Prod.ext rfl ((ramp_low hd hb).trans (sub_add_cancel _ _)))
  · refine Match.trans ((repeat_good hd hp hs ⟨hd.le,le_rfl⟩).match_of_forward hr ?_) (shift_match d hm' (zero_add _))
    refine (hr.fw.pull ((near_lt d h4).and ((h₂.bw.snd h4).and h₂.forth))).mono ?_
    rintro n x ⟨ha,hb,hc⟩
    let y := (shift d s).f n x
    have he : (adjust d).g n y = y := Prod.ext rfl ((ramp_pair d _ _ hd).mp (ramp_high hd ha))
    have he' : (adjust d).f n (p.g n y) = p.g n y := Prod.ext rfl (ramp_high hd hb)
    change p.f n ((adjust d).f n (p.g n ((adjust d).g n y))) = y
    rw [he,he']
    exact hc

theorem Bridge.path {p : ℝ → Iso X}
    (h : ∀ t ∈ Icc (0 : ℝ) 1, ∀ᶠ u in 𝓝 t, Bridge (p t) (p u) ∧ Bridge (p u) (p t)) :
    Bridge (p 0) (p 1) := by
  let S := {t : ℝ | Bridge (p 0) (p t)}
  have h0 : 0 ∈ S := ((h 0 ⟨le_rfl,zero_le_one⟩).self_of_nhds).1
  let A := interior S
  let B := interior (Sᶜ)
  have ha (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (hs : t ∈ S) : t ∈ A :=
    mem_interior_iff_mem_nhds.mpr ((h t ht).mono fun _ hu => Bridge.trans hs hu.1)
  have hb (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (hs : t ∉ S) : t ∈ B :=
    mem_interior_iff_mem_nhds.mpr ((h t ht).mono fun _ hu hk => hs (Bridge.trans hk hu.2))
  by_contra hn
  have hc : Icc (0 : ℝ) 1 ⊆ A ∪ B := by
    intro t ht
    by_cases hs : t ∈ S
    · exact Or.inl (ha t ht hs)
    · exact Or.inr (hb t ht hs)
  obtain ⟨x,_,hx,hx'⟩ := isPreconnected_Icc A B isOpen_interior isOpen_interior hc
    ⟨0,⟨le_rfl,zero_le_one⟩,ha _ ⟨le_rfl,zero_le_one⟩ h0⟩
    ⟨1,⟨zero_le_one,le_rfl⟩,hb _ ⟨zero_le_one,le_rfl⟩ hn⟩
  exact (show x ∉ S from interior_subset hx') (interior_subset hx)


def Area (f g : Seq X) (s : Set ℝ) (ε : ℝ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, ∃ K : ℝ≥0, ∀ a ∈ s,
    (∀ x ∈ tube a δ, dist (f n x) x < ε ∧ g n (f n x) = x) ∧
    LipschitzOnWith K (f n) (tube a δ)

theorem area_of_good {s : Set ℝ} (hs : IsCompact s)
    (h : ∀ a ∈ s, Good a a p) {ε : ℝ} (he : 0 < ε) : Area p.f p.g s ε := by
  apply hs.induction_on (p := fun T => Area p.f p.g T ε)
  · exact ⟨1,one_pos,Eventually.of_forall fun _ => ⟨0,fun _ ht => ht.elim⟩⟩
  · rintro u v huv ⟨δ,hδ,hw⟩
    refine ⟨δ,hδ,hw.mono ?_⟩
    rintro n ⟨K,hK⟩
    exact ⟨K,fun a ha => hK a (huv ha)⟩
  · rintro u v ⟨r,hr,hu⟩ ⟨t,ht,hv⟩
    refine ⟨min r t,lt_min hr ht,?_⟩
    filter_upwards [hu,hv] with n hn kn
    obtain ⟨K,hK⟩ := hn
    obtain ⟨L,hL⟩ := kn
    refine ⟨max K L,?_⟩
    rintro a (ha|ha)
    · have sub : tube (X := X) a (min r t) ⊆ tube a r := fun x hx =>
        (show |x.2-a| < min r t from hx).trans_le (min_le_left _ _)
      exact ⟨fun x hx => (hK a ha).1 _ (sub hx), ((hK a ha).2.mono sub).weaken (le_max_left _ _)⟩
    · have sub : tube (X := X) a (min r t) ⊆ tube a t := fun x hx =>
        (show |x.2-a| < min r t from hx).trans_le (min_le_right _ _)
      exact ⟨fun x hx => (hL a ha).1 _ (sub hx), ((hL a ha).2.mono sub).weaken (le_max_right _ _)⟩
  · intro a ha
    have hg := h a ha
    obtain ⟨r,hr,hu⟩ := (hg.fw.close he).and hg.back
    obtain ⟨t,ht,hv⟩ := hg.fw.lip
    let δ := min r t / 2
    have hδ := half_pos (lt_min hr ht)
    refine ⟨ball a δ,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds a hδ),δ,hδ,?_⟩
    filter_upwards [hu,hv] with n hn kn
    obtain ⟨K,hK⟩ := kn
    refine ⟨K,fun b hb => ?_⟩
    rw [mem_ball,Real.dist_eq] at hb
    have hsub (x : W X) (hx : x ∈ tube b δ) : |x.2-a| < min r t := by
      change |x.2-b| < δ at hx
      exact (abs_sub_le _ b _).trans_lt ((add_lt_add hx hb).trans_eq (add_halves _))
    exact ⟨fun x hx => hn x ((hsub x hx).trans_le (min_le_left _ _)), hK.mono fun x hx =>
      (hsub x hx).trans_le (min_le_right _ _)⟩

def wide (d r : ℝ) : Set (W X) := {x | -r ≤ x.2 ∧ x.2 ≤ d+r}

theorem wide_of_area {d ε : ℝ} (hd : 0 < d) (h : Area f g (Icc 0 d) ε)
    (he : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ n in atTop,
      (∀ x ∈ wide d r, dist (f n x) x < ε ∧ g n (f n x) = x) ∧
      ∃ K : ℝ≥0, LipschitzOnWith K (f n) (wide d r) := by
  obtain ⟨δ,hδ,hw⟩ := h
  let r := δ/3
  have hr : 0 < r := by unfold r; positivity
  have near (x : W X) (hx : x ∈ wide d r) :
      ∃ a ∈ Icc (0 : ℝ) d, |x.2 - a| ≤ r := by
    obtain ⟨hl,hu⟩ := hx
    refine ⟨max 0 (min d x.2), ⟨le_max_left _ _,max_le hd.le (min_le_left _ _)⟩,?_⟩
    rw [abs_le]
    simp only [min_def,max_def]
    split_ifs <;> constructor <;> linarith
  refine ⟨r,hr,?_⟩
  filter_upwards [hw] with n hn
  obtain ⟨K,hK⟩ := hn
  have hx (x : W X) (h : x ∈ wide d r) : dist (f n x) x < ε ∧ g n (f n x) = x := by
    obtain ⟨a,ha,hxa⟩ := near x h
    exact (hK a ha).1 x (hxa.trans_lt (by dsimp [r];linarith))
  let C : ℝ≥0 := ⟨1 + 2*ε/r, by positivity⟩
  refine ⟨hx, max K C,LipschitzOnWith.of_dist_le_mul ?_⟩
  intro x xh y yh
  rw [NNReal.coe_max]
  by_cases hsmall : dist x y < r
  · obtain ⟨a,ha,hxa⟩ := near x xh
    have hxy : |x.2-y.2| < r := by
      rw [Prod.dist_eq,Real.dist_eq] at hsmall
      exact (max_lt_iff.mp hsmall).2
    have hy : |y.2-a| < δ := by
      rw [abs_sub_comm] at hxy
      dsimp [r] at hxa hxy
      linarith [abs_sub_le y.2 x.2 a]
    exact ((hK a ha).2.dist_le_mul x (hxa.trans_lt (by dsimp [r];linarith : r < δ)) y hy).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)
  · refine le_trans (b := (C : ℝ) * dist x y) ?_
      (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)
    change _ ≤ (1+2*ε/r)*dist x y
    have h₁ := mul_le_mul_of_nonneg_left (le_of_not_gt hsmall) (by positivity : 0 ≤ 2*ε/r)
    rw [div_mul_cancel₀ _ hr.ne'] at h₁
    linarith [(hx x xh).1,(hx y yh).1,dist_triangle (f n x) x (f n y),
      dist_triangle x y (f n y),dist_comm (f n y) y]

end Collar
end

/-! 用紧致性统一控制闭区间上的估计。把高度从 [0,d] 归一化到 [1,2]，即可应用前面的伸缩延拓。 -/

noncomputable section
namespace Collar
open DyadicStability Filter Set Metric OMA.S_mo_462318
open scoped Topology NNReal
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

def height : W X →ₗ[ℝ] ℝ := LinearMap.snd ℝ X ℝ

theorem height_lip : LipschitzWith 1 (height (X := X)) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  change dist x.2 y.2 ≤ _
  rw [Prod.dist_eq,NNReal.coe_one,one_mul]
  exact le_max_right _ _

def down (d : ℝ) (x : W X) : W X := d • x - (0,d)
def up (d : ℝ) (x : W X) : W X := d⁻¹ • (x + (0,d))

theorem up_down {d : ℝ} (hd : 0 < d) (x : W X) : up d (down d x) = x := by
  simp [up,down,hd.ne']

theorem down_up {d : ℝ} (hd : 0 < d) (x : W X) : down d (up d x) = x := by
  simp [up,down,hd.ne']

theorem dist_up {d : ℝ} (hd : 0 < d) (x y : W X) :
    dist (up d x) (up d y) = d⁻¹ * dist x y := by
  simp only [up,dist_eq_norm,← smul_sub,add_sub_add_right_eq_sub,norm_smul,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hd)]

theorem dist_down {d : ℝ} (hd : 0 < d) (x y : W X) :
    dist (down d x) (down d y) = d * dist x y := by
  simp only [down,dist_eq_norm,sub_sub_sub_cancel_right,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos hd]

def normSeq (d : ℝ) (f : Seq X) : Seq X := fun n x => up d (f n (down d x))

def Rescale (p q : Iso X) : Prop :=
  Near 0 fun n x => q.f n ((2:ℝ) • x) = (2:ℝ) • p.f n x ∧
    q.g n ((2:ℝ) • x) = (2:ℝ) • p.g n x

theorem join_near {d : ℝ} {f h : Seq X} (hd : 0 < d) (he : Same 0 h f)
    {k : Seq X} (he' : Same d h (chain (move d).f (chain k (move d).g)))
    (hr : Near 0 (fun n x => k n ((2:ℝ) • x) = (2:ℝ) • f n x)) :
    Near 1 (fun n x => normSeq d h n ((2:ℝ) • x) = (2:ℝ) • normSeq d h n x) := by
  obtain ⟨r,hr',hw⟩ := Near.and he hr
  obtain ⟨s,hs,hu⟩ := he'
  let δ := min (r/d) (s/(2*d))
  refine ⟨δ,by dsimp [δ]; positivity,?_⟩
  filter_upwards [hw,hu] with n hn kn x hx
  obtain ⟨h1,h2⟩ := lt_min_iff.mp hx
  have a : |(down d x).2 - 0| < r := by
    change |d * x.2 - d - 0| < r
    rw [show d * x.2 - d - 0 = (x.2-1)*d by ring,abs_mul,abs_of_pos hd]
    exact (lt_div_iff₀ hd).mp h1
  have b : |(down d ((2:ℝ) • x)).2 - d| < s := by
    change |d * (2 * x.2) - d - d| < s
    rw [show d*(2*x.2)-d-d = (x.2-1)*(2*d) by ring,abs_mul,abs_of_pos (by positivity : 0 < 2*d)]
    exact (lt_div_iff₀ (by positivity : 0 < 2*d)).mp h2
  have eq : (move d).g n (down d ((2:ℝ) • x)) = (2:ℝ) • down d x := by
    apply Prod.ext
    · simp [move,liftR,down,smul_comm d (2:ℝ)]
    · change d * (2*x.2)-d-d = 2*(d*x.2-d)
      ring
  obtain ⟨a₁,a₂⟩ := hn _ a
  unfold normSeq
  rw [a₁,kn _ b]
  unfold chain
  rw [eq,a₂]
  have e (z : W X) : (move d).f n z = z + (0,d) := by ext <;> simp [move,liftR]
  rw [e]
  unfold up
  rw [add_assoc, ← two_smul ℝ ((0,d) : W X), ← smul_add, smul_comm d⁻¹ (2:ℝ)]

theorem normSeq_pattern {d : ℝ} (hd : 0 < d) {p : Iso X}
    (hp : ∀ a ∈ Icc (0:ℝ) d, Good a a p)
    (hj : Near 1 (fun n x => normSeq d p.f n ((2:ℝ) • x) = (2:ℝ) • normSeq d p.f n x)) :
    ∃ R : ℝ, 0 < R ∧ ∀ r : ℝ, 0 < r → r < R → ∀ᶠ n in atTop,
      Pattern height r (normSeq d p.f n) ∧
      ∀ x ∈ band (height (X := X)) 0, normSeq d p.g n (normSeq d p.f n x) = x := by
  obtain ⟨w,hw,hj⟩ := hj
  obtain ⟨s,hs,hu⟩ := wide_of_area hd (area_of_good isCompact_Icc hp one_pos) one_pos
  refine ⟨min w (s/d),lt_min hw (div_pos hs hd),?_⟩
  intro r hr hr'
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hr'
  have hrd := (lt_div_iff₀ hd).mp h₂
  obtain ⟨t,ht,hv⟩ := wide_of_area hd (area_of_good isCompact_Icc hp (mul_pos hd hr)) (mul_pos hd hr)
  have sub {x : W X} (hx : x ∈ band height 0) : down d x ∈ wide d t := by
    change 1 - 0 ≤ x.2 ∧ x.2 ≤ 2 + 0 at hx
    change -t ≤ d*x.2-d ∧ d*x.2-d ≤ d+t
    constructor <;> nlinarith [hx.1,hx.2]
  have sub' {x : W X} (hx : x ∈ band height r) : down d x ∈ wide d s := by
    change 1 - r ≤ x.2 ∧ x.2 ≤ 2 + r at hx
    change -s ≤ d*x.2-d ∧ d*x.2-d ≤ d+s
    constructor <;> nlinarith [hx.1,hx.2]
  filter_upwards [hj,hu,hv] with n j u v
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro x hx
    have h := mul_lt_mul_of_pos_left (v.1 _ (sub hx)).1 (inv_pos.mpr hd)
    rw [inv_mul_cancel_left₀ hd.ne', ← dist_up hd, up_down hd] at h
    exact h.le
  · obtain ⟨K,hK⟩ := u.2
    refine ⟨K,LipschitzOnWith.of_dist_le_mul ?_⟩
    intro x hx y hy
    unfold normSeq
    rw [dist_up hd]
    refine (mul_le_mul_of_nonneg_left (hK.dist_le_mul _ (sub' hx) _ (sub' hy)) (inv_pos.mpr hd).le).trans ?_
    rw [dist_down hd]
    exact le_of_eq (by field_simp)
  · intro x hx hy
    change 1 - r ≤ x.2 at hx
    change x.2 ≤ 1 + r at hy
    exact j x (abs_lt.mpr ⟨by linarith, by linarith⟩)
  · intro x hx
    unfold normSeq
    rw [down_up hd, (v.1 _ (sub hx)).2, up_down hd]

set_option maxHeartbeats 650000 in
theorem Bridge.global {p q : Iso X} (hb : Bridge p q) (hr : Rescale p q) :
    ∃ d : ℝ, 0 < d ∧ ∃ r : ℝ, 0 < r ∧ ∀ᶠ n in atTop,
    ∃ G : Equiv.Perm (W X), IsBiLipschitz G ∧
      (∀ x, x.2 ≤ 0 → G x = x) ∧ ∀ x, |x.2-1| < r → G x = normSeq d p.f n x := by
  obtain ⟨d,s,hd,h,hl,hu⟩ := hb
  have hf := join_near hd hl.fw (k := q.f) hu.fw (Near.mono hr fun _ _ hx => hx.1)
  have hg := join_near hd hl.bw (k := q.g) hu.bw (Near.mono hr fun _ _ hx => hx.2)
  obtain ⟨a,ha,hf'⟩ := normSeq_pattern hd h hf
  obtain ⟨b,hb,hg'⟩ := normSeq_pattern (p := s.rev) hd (fun t ht => (h t ht).rev) hg
  obtain ⟨c,hc,hw⟩ := hl.fw
  obtain ⟨r,hr₀,hr'⟩ := exists_between
    (lt_min (lt_min ha hb) (lt_min (div_pos hc hd) (by norm_num : (0 : ℝ) < 1/4)))
  simp only [lt_min_iff] at hr'
  refine ⟨d,hd,r,hr₀,?_⟩
  filter_upwards [hf' r hr₀ hr'.1.1,hg' r hr₀ hr'.1.2,hw] with n hn kn wn
  obtain ⟨G,hG,hfix,hG'⟩ := extend_pattern height_lip hr'.2.2 hr₀ hn.1 kn.1 hn.2 kn.2
  refine ⟨G,hG,hfix,fun x hx => ?_⟩
  have hz : x ∈ band height r := by
    change 1-r ≤ x.2 ∧ x.2 ≤ 2+r
    have := abs_lt.mp hx
    constructor <;> linarith
  have hw' : |(down d x).2 - 0| < c := by
    change |d*x.2-d-0| < c
    rw [show d*x.2-d-0 = (x.2-1)*d by ring,abs_mul,abs_of_pos hd]
    exact (lt_div_iff₀ hd).mp (hx.trans hr'.2.1)
  rw [hG' hz]
  unfold normSeq
  rw [wn _ hw']

end Collar
end

/-! 在导数可逆的点附近，用有限维 Lipschitz 延拓处理非线性误差，从而得到一个在该邻域内与原坐标图相等的全局双 Lipschitz 置换。 -/

noncomputable section
namespace Collar

open Metric Set Filter OMA.S_mo_462318
open scoped Topology NNReal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

def NiceAt (e : E → E) (x : E) : Prop :=
  ∃ A : Equiv.Perm E, IsBiLipschitz A ∧ ∀ᶠ y in 𝓝 x, e y = A y

theorem nice_strict {e : E → E} {x : E} {L : E ≃L[ℝ] E}
    (h : HasStrictFDerivAt e (L : E →L[ℝ] E) x) : NiceAt e x := by
  letI := FiniteDimensional.complete ℝ E
  by_cases hE : Subsingleton E
  · exact ⟨1,⟨1,LipschitzWith.id,LipschitzWith.id⟩,Eventually.of_forall fun _ => hE.elim _ _⟩
  letI : Nontrivial E := not_subsingleton_iff_nontrivial.mp hE
  let N := ‖L.symm.toContinuousLinearMap‖₊
  have hn : 0 < N := by
    refine nnnorm_pos.mpr fun hzero => ?_
    obtain ⟨z,hz⟩ := exists_ne (0 : E)
    apply hz
    apply L.symm.injective
    change L.symm.toContinuousLinearMap z = L.symm.toContinuousLinearMap 0
    rw [hzero]
    rfl
  have hl := lipschitzExtensionConstant_pos E
  obtain ⟨c,hc,hc'⟩ := exists_between (div_pos (inv_pos.mpr hn) hl)
  obtain ⟨s,hs,ha⟩ := h.approximates_deriv_on_nhds (Or.inr hc)
  obtain ⟨g,hg,he⟩ := ha.lipschitzOnWith.extend_finite_dimension
  let f : E → E := g + ⇑L
  let K := lipschitzExtensionConstant E * c
  have hf : ApproximatesLinearOn f (L : E →L[ℝ] E) univ K := by
    apply LipschitzOnWith.approximatesLinearOn
    change LipschitzOnWith K (g + ⇑L - ⇑L) univ
    rw [add_sub_cancel_right]
    exact hg.lipschitzOnWith
  have hk : K < N⁻¹ := by
    simpa only [K,mul_comm] using (lt_div_iff₀ hl).mp hc'
  let A : Equiv.Perm E := Equiv.ofBijective f ⟨(injOn_univ.mp (hf.injOn (Or.inr hk))),hf.surjective (Or.inr hk)⟩
  have hA : LipschitzWith (‖L.toContinuousLinearMap‖₊ + K) A := by
    refine LipschitzWith.of_dist_le_mul fun a b => ?_
    exact hf.lipschitz.dist_le_mul ⟨a,mem_univ _⟩ ⟨b,mem_univ _⟩
  have hA' : LipschitzWith (N⁻¹-K)⁻¹ A.symm := by
    refine LipschitzWith.of_dist_le_mul fun a b => ?_
    have u := (hf.antilipschitz (Or.inr hk)).le_mul_dist
      ⟨A.symm a,mem_univ _⟩ ⟨A.symm b,mem_univ _⟩
    change dist (A.symm a) (A.symm b) ≤ _ * dist (A (A.symm a)) (A (A.symm b)) at u
    rwa [Equiv.apply_symm_apply,Equiv.apply_symm_apply] at u
  refine ⟨A,⟨max (‖L.toContinuousLinearMap‖₊ + K) (N⁻¹-K)⁻¹,hA.weaken (le_max_left _ _),
    hA'.weaken (le_max_right _ _)⟩,?_⟩
  filter_upwards [hs] with y hy
  have hh : e y - L y = g y := he hy
  change e y = g y + L y
  rw [← hh,sub_add_cancel]

theorem nice_of_injective {e : E → E} {x : E} (hc : ContDiff ℝ 1 e)
    (hi : Function.Injective (fderiv ℝ e x)) : NiceAt e x := by
  let L : E →ₗ[ℝ] E := (fderiv ℝ e x).toLinearMap
  let A := (LinearEquiv.ofBijective L ⟨hi,(LinearMap.injective_iff_surjective.mp hi)⟩).toContinuousLinearEquiv
  exact nice_strict (L := A) (hc.contDiffAt.hasStrictFDerivAt one_ne_zero)

def Covers (e : E → E) (U : Set E) (r : ℝ) (K : ℝ≥0) : Prop :=
  ∀ x ∈ U, ∃ A : Equiv.Perm E, LipschitzWith K A ∧ LipschitzWith K A.symm ∧ EqOn e A (ball x r)

theorem covers_of_compact {e : E → E} {S : Set E} (hs : IsCompact S) (h : ∀ x ∈ S, NiceAt e x) :
    ∃ r : ℝ, 0 < r ∧ ∃ K : ℝ≥0, 1 ≤ K ∧ Covers e S r K := by
  apply hs.induction_on (p := fun T => ∃ r : ℝ, 0 < r ∧ ∃ K : ℝ≥0, 1 ≤ K ∧ Covers e T r K)
  · exact ⟨1,one_pos,1,le_rfl,fun _ hx => hx.elim⟩
  · rintro u v huv ⟨r,hr,K,hK,hc⟩
    exact ⟨r,hr,K,hK,fun x hx => hc x (huv hx)⟩
  · rintro u v ⟨r,hr,K,hK,hc⟩ ⟨s,hs',L,hL,hc'⟩
    refine ⟨min r s,lt_min hr hs',max K L,hK.trans (le_max_left _ _),?_⟩
    rintro x (hx|hx)
    · obtain ⟨A,ha,hb,he⟩ := hc x hx
      exact ⟨A,ha.weaken (le_max_left _ _),hb.weaken (le_max_left _ _),
        he.mono (ball_subset_ball (min_le_left _ _))⟩
    · obtain ⟨A,ha,hb,he⟩ := hc' x hx
      exact ⟨A,ha.weaken (le_max_right _ _),hb.weaken (le_max_right _ _),
        he.mono (ball_subset_ball (min_le_right _ _))⟩
  · intro x hx
    obtain ⟨A,⟨K,ha,hb⟩,he⟩ := h x hx
    obtain ⟨r,hr,hu⟩ := Metric.eventually_nhds_iff.mp he
    refine ⟨ball x (r/2),mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ (half_pos hr)),r/2,half_pos hr,
      max 1 K,le_max_left _ _,fun y hy => ⟨A,ha.weaken (le_max_right _ _),
      hb.weaken (le_max_right _ _),fun z hz => hu ?_⟩⟩
    exact (dist_triangle z y x).trans_lt ((add_lt_add (mem_ball.mp hz) (mem_ball.mp hy)).trans_eq
      (add_halves r))

end Collar
end

/-! 在一个紧的周期区域上取得统一的坐标半径。点的像由局部坐标中的原映射给出，局部单射性保证不同坐标给出的像一致。 -/

noncomputable section
namespace Collar
open Metric Set Filter OMA.S_mo_462318
open scoped Topology NNReal
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def SmallSeq (F : ℕ → E → E) : Prop :=
  (∀ n, ∃ K : ℝ≥0, LipschitzWith K (F n)) ∧
  ∀ ε : ℝ, 0 < ε → ∀ S : Set E, IsCompact S →
    ∀ᶠ n in atTop, ∀ x ∈ S, dist (F n x) x < ε

def Approaching (F : ℕ → Equiv.Perm E) : Prop :=
  SmallSeq (fun n => F n) ∧ SmallSeq (fun n => (F n).symm)

structure Atlas (e : E → E) (U : Set E) where
  r : ℝ
  hr : 0 < r
  K : ℝ≥0
  hk : 1 ≤ K
  A : E → Equiv.Perm E
  fw : ∀ x ∈ U, LipschitzWith K (A x)
  bw : ∀ x ∈ U, LipschitzWith K (A x).symm
  eqn : ∀ x ∈ U, EqOn e (A x) (ball x r)
  bounded : ∃ S : Set E, IsCompact S ∧ MapsTo e U S

variable {e : E → E} {U : Set E} (C : Atlas e U)

def Atlas.act (F : E → E) (x : E) : E := (C.A x).symm (F (e x))

theorem Atlas.small {F : ℕ → E → E} (hF : SmallSeq F) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x ∈ U, dist (C.act (F n) x) x < ε := by
  obtain ⟨S,hs,hu⟩ := C.bounded
  have hk : 0 < (C.K : ℝ) := NNReal.coe_pos.mpr (zero_lt_one.trans_le C.hk)
  filter_upwards [hF.2 _ (div_pos he hk) S hs] with n hn x hx
  have h := (C.bw x hx).dist_le_mul (F n (e x)) (C.A x x)
  rw [Equiv.symm_apply_apply,← C.eqn x hx (mem_ball_self C.hr)] at h
  exact h.trans_lt ((lt_div_iff₀' hk).mp (hn _ (hu hx)))

theorem Atlas.eval (F : E → E) (x : E) (hx : x ∈ U)
    (h : dist (C.act F x) x < C.r) : e (C.act F x) = F (e x) := by
  rw [C.eqn x hx (mem_ball.mpr h)]
  exact (C.A x).apply_symm_apply _

theorem Atlas.unique (x : E) (hx : x ∈ U) {y z : E}
    (hy : dist y x < C.r) (hz : dist z x < C.r) (h : e y = e z) : y = z := by
  rw [C.eqn x hx (mem_ball.mpr hy),C.eqn x hx (mem_ball.mpr hz)] at h
  exact (C.A x).injective h

theorem Atlas.lip {F : ℕ → E → E} (hF : SmallSeq F) :
    ∀ᶠ n in atTop, ∃ L : ℝ≥0, LipschitzOnWith L (C.act (F n)) U := by
  filter_upwards [C.small hF (half_pos C.hr)] with n hn
  obtain ⟨K,hK⟩ := hF.1 n
  refine ⟨max 3 (C.K * (K*C.K)), LipschitzOnWith.of_dist_le_mul ?_⟩
  intro x hx y hy
  rw [NNReal.coe_max]
  by_cases h : dist y x < C.r/2
  · have eq (z : E) (hz : z ∈ U) (h' : dist z x < C.r/2) :
        C.act (F n) z = (C.A x).symm (F n (C.A x z)) := by
      have a := hn z hz
      have b : dist (C.act (F n) z) x < C.r := by
        linarith [dist_triangle (C.act (F n) z) z x]
      rw [Equiv.eq_symm_apply,← C.eqn x hx (mem_ball.mpr b),
        ← C.eqn x hx (mem_ball.mpr (by linarith [C.hr] : dist z x < C.r))]
      exact C.eval _ _ hz (by linarith [C.hr])
    rw [eq x hx (by simpa using half_pos C.hr),eq y hy h]
    exact (((C.bw x hx).comp (hK.comp (C.fw x hx))).dist_le_mul x y).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)
  · refine le_trans (b := ((3 : ℝ≥0) : ℝ) * dist x y) ?_
      (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)
    norm_num
    linarith [dist_comm y x,hn x hx,hn y hy,dist_triangle (C.act (F n) x) x (C.act (F n) y),
      dist_triangle x y (C.act (F n) y),dist_comm (C.act (F n) y) y]

theorem Atlas.inverse (F : Equiv.Perm E) (x : E) (hx : x ∈ U)
    (ha : dist (C.act F x) x < C.r) (hy : C.act F x ∈ U)
    (hb : dist (C.act F.symm (C.act F x)) (C.act F x) < C.r) :
    C.act F.symm (C.act F x) = x := by
  apply C.unique _ hy hb (by rwa [dist_comm])
  rw [C.eval _ _ hy hb,C.eval _ _ hx ha,Equiv.symm_apply_apply]

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {H : W X → W X} {V : Set (W X)} {F : ℕ → Equiv.Perm (W X)} {a : ℝ}

structure Lifts (F : ℕ → Equiv.Perm (W X)) (H : W X → W X) (a : ℝ) (p : Iso X) : Prop where
  good : Good a a p
  act : Near a (fun n x => H (p.f n x) = F n (H x))

def Atlas.lift (C : Atlas H V) (F : ℕ → Equiv.Perm (W X)) : Iso X :=
  ⟨fun n => C.act (F n),fun n => C.act (F n).symm⟩

theorem Atlas.goes (C : Atlas H V) {f : Seq X} (hf : SmallSeq f) {r : ℝ}
    (hr : 0 < r) (hv : tube a r ⊆ V) : Goes a a (fun n => C.act (f n)) := by
  constructor
  · intro ε hε
    refine ⟨min r (ε/2),lt_min hr (half_pos hε),?_⟩
    filter_upwards [C.small hf (half_pos hε)] with n hn x hx
    have hb := hn x (hv (lt_min_iff.mp hx).1)
    have he : dist x (x.1,a) < ε/2 := by
      rw [Prod.dist_eq,dist_self,Real.dist_eq,max_lt_iff]
      exact ⟨half_pos hε,(lt_min_iff.mp hx).2⟩
    exact (dist_triangle _ x _).trans_lt ((add_lt_add hb he).trans_eq (add_halves _))
  · refine ⟨r,hr,(C.lip hf).mono ?_⟩
    rintro n ⟨K,hK⟩
    exact ⟨K,hK.mono hv⟩

theorem Atlas.lifts (C : Atlas H V) (hF : Approaching F) {r : ℝ}
    (hr : 0 < r) (hv : tube a r ⊆ V) : Lifts F H a (C.lift F) := by
  have hf : Goes a a (C.lift F).f := C.goes hF.1 hr hv
  have hg : Goes a a (C.lift F).g := C.goes hF.2 hr hv
  have hu : Near a (fun _ x => x ∈ V) := (near_lt a hr).mono fun _ _ hx => hv hx
  refine ⟨⟨hf,hg,?_,?_⟩,?_⟩
  · refine ((hu.and (hf.close C.hr)).and (hf.pull (hu.and (hg.close C.hr)))).mono ?_
    rintro n x ⟨⟨hx,h1⟩,hy,h2⟩
    exact C.inverse (F n) x hx h1 hy h2
  · refine ((hu.and (hg.close C.hr)).and (hg.pull (hu.and (hf.close C.hr)))).mono ?_
    rintro n x ⟨⟨hx,h1⟩,hy,h2⟩
    exact C.inverse (F n).symm x hx h1 hy h2
  · exact (hu.and (hf.close C.hr)).mono fun n x hx => C.eval (F n) x hx.1 hx.2

theorem Lifts.matching {p q : Iso X} {H' : W X → W X}
    (hp : Lifts F H a p) (hq : Lifts F H' a q) (C : Atlas H V)
    {r : ℝ} (hr : 0 < r) (hv : tube a r ⊆ V) (he : EqOn H H' (tube a r)) :
    Match a p q := by
  have hu : Near a (fun _ x => x ∈ tube (X := X) a r) := near_lt a hr
  refine hp.good.match_of_forward hq.good ?_
  refine ((hu.and (hq.good.fw.pull hu)).and
    (((hp.good.fw.close C.hr).and (hq.good.fw.close C.hr)).and (hp.act.and hq.act))).mono ?_
  rintro n x ⟨⟨hx,hy⟩,⟨h1,h2⟩,h3,h4⟩
  exact C.unique x (hv hx) h1 h2 (by rw [h3,he hy,h4,he hx])

theorem Lifts.back {p : Iso X} (hp : Lifts F H a p) :
    Near a (fun n x => H (p.g n x) = (F n).symm (H x)) := by
  refine ((hp.good.bw.pull hp.act).and hp.good.forth).mono ?_
  rintro n x ⟨h1,h2⟩
  rw [Equiv.eq_symm_apply,← h1,h2]

theorem Lifts.doubling {p q : Iso X} {H' : W X → W X}
    (hp : Lifts F H 0 p) (hq : Lifts F H' 0 q) (C : Atlas H' V)
    {r : ℝ} (hr : 0 < r) (hv : tube 0 r ⊆ V)
    (he : ∀ x : W X, H' ((2:ℝ) • x) = H x) :
    Near 0 (fun n x => q.f n ((2:ℝ) • x) = (2:ℝ) • p.f n x ∧
      q.g n ((2:ℝ) • x) = (2:ℝ) • p.g n x) := by
  have mul (x : W X) : |((2:ℝ) • x).2 - 0| = 2*|x.2-0| := by simp [abs_mul]
  have pull {P : ℕ → W X → Prop} (h : Near 0 P) : Near 0 (fun n x => P n ((2:ℝ) • x)) := by
    obtain ⟨δ,hδ,hw⟩ := h
    exact ⟨δ/2,half_pos hδ,hw.mono fun n hn x hx => hn _ (by rw [mul];linarith)⟩
  have hu : Near 0 (fun _ x => x ∈ V) := (near_lt 0 hr).mono fun _ _ hx => hv hx
  refine ((pull (hu.and ((hq.act.and hq.back).and
    ((hq.good.fw.close C.hr).and (hq.good.bw.close C.hr))))).and
    ((hp.act.and hp.back).and ((hp.good.fw.close (half_pos C.hr)).and
      (hp.good.bw.close (half_pos C.hr))))).mono ?_
  rintro n x ⟨⟨hx,⟨hf,hg⟩,h1,h2⟩,⟨ha,hb⟩,h3,h4⟩
  have hs (y : W X) (hy : dist y x < C.r/2) :
      dist ((2:ℝ) • y) ((2:ℝ) • x) < C.r := by
    rw [dist_eq_norm,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 2),
      ← dist_eq_norm]
    linarith
  exact ⟨C.unique _ hx h1 (hs _ h3) (by rw [hf,he,he,ha]),
    C.unique _ hx h2 (hs _ h4) (by rw [hg,he,he,hb])⟩

def Repeats (K : Set X) (H : W X → W X) : Prop :=
  ∀ u : X, ∃ v ∈ K, ∀ x, H (x + (v-u,0)) = H x

def Regular (H : W X → W X) (x : W X) := Function.Injective (fderiv ℝ H x)

variable [FiniteDimensional ℝ X]
theorem atlas_of_repeats {K : Set X} (hk : IsCompact K) (hp : Repeats K H)
    (hc : ContDiff ℝ 1 H) {r : ℝ}
    (h : ∀ x ∈ K ×ˢ Icc (-r) r, Regular H x) :
    Nonempty (Atlas H (univ ×ˢ Icc (-r) r)) := by
  let S := K ×ˢ Icc (-r) r
  have hs : IsCompact S := hk.prod isCompact_Icc
  have hv := covers_of_compact (e := H) hs (fun x hx => nice_of_injective hc (h x hx))
  obtain ⟨δ,hδ,L,hL,hv⟩ := hv
  let U : Set (W X) := univ ×ˢ Icc (-r) r
  have shifts (x : W X) (hx : x ∈ U) :
      ∃ w : W X, x + w ∈ S ∧ ∀ y, H (y+w) = H y := by
    obtain ⟨v,hy,ha⟩ := hp x.1
    refine ⟨(v-x.1,0),?_,ha⟩
    exact ⟨by simpa [add_comm] using hy, by simpa using hx.2⟩
  have hall (x : W X) : ∃ A : Equiv.Perm (W X), x ∈ U →
      LipschitzWith L A ∧ LipschitzWith L A.symm ∧ EqOn H A (ball x δ) := by
    by_cases hx : x ∈ U
    · obtain ⟨w,hw,he⟩ := shifts x hx
      obtain ⟨A,hA,hB,hc'⟩ := hv _ hw
      let D : Equiv.Perm (W X) := Equiv.addRight w
      have hD : LipschitzWith 1 D := (isometry_add_right w).lipschitz
      have hD' : LipschitzWith 1 D.symm := by
        apply LipschitzWith.of_dist_le_mul
        intro y z
        have hh : dist (D (D.symm y)) (D (D.symm z)) = dist (D.symm y) (D.symm z) :=
          (isometry_add_right w).dist_eq _ _
        simpa using hh.ge
      refine ⟨D.trans A,fun _ => ⟨?_,?_,?_⟩⟩
      · exact (hA.comp hD).weaken (by simp)
      · exact (hD'.comp hB).weaken (by simp)
      · intro y hy
        exact (he y).symm.trans (hc' (show y+w ∈ ball (x+w) δ by
          simpa [mem_ball,dist_eq_norm] using hy))
    · exact ⟨1,fun h' => (hx h').elim⟩
  choose A hA using hall
  refine ⟨⟨δ,hδ,L,hL,A,fun x hx => (hA x hx).1,fun x hx => (hA x hx).2.1,
    fun x hx => (hA x hx).2.2, H '' S, hs.image hc.continuous,?_⟩⟩
  intro x hx
  obtain ⟨w,hw,he⟩ := shifts x hx
  exact ⟨_,hw,he x⟩

theorem sub_tube {d : ℝ} (ha : |a| ≤ d) (hd : 0 < d) :
    tube (X := X) a d ⊆ univ ×ˢ Icc (-(2*d)) (2*d) := by
  intro x hx
  change |x.2 - a| < d at hx
  rw [abs_lt] at hx
  rw [abs_le] at ha
  exact ⟨mem_univ _,by constructor <;> linarith⟩

theorem lift_exists {K : Set X} (hk : IsCompact K) (hp : Repeats K H)
    (hc : ContDiff ℝ 1 H) {d : ℝ} (hd : 0 < d)
    (h : ∀ x ∈ K ×ˢ Icc (-(2*d)) (2*d), Regular H x)
    (hF : Approaching F) :
    ∃ p : Iso X, (∀ t ∈ Icc (-d) d, Lifts F H t p) ∧
    Nonempty (Atlas H (univ ×ˢ Icc (-(2*d)) (2*d))) := by
  obtain ⟨A⟩ := atlas_of_repeats hk hp hc h
  exact ⟨A.lift F,fun _ ht => A.lifts hF hd (sub_tube (abs_le.mpr ht) hd),⟨A⟩⟩

end Collar
end

/-! 相邻参数的浸入之间可以在高度方向插入光滑过渡，导数单射性由紧致性及开性保证。参数区间连通，故有限次过渡就能连接两端。 -/

noncomputable section
namespace Collar
open Metric Set Filter OMA.S_mo_462318
open scoped Topology NNReal
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

def Family (K : Set X) (H : ℝ → W X → W X) : Prop :=
  IsCompact K ∧ ContDiff ℝ 1 (Function.uncurry H) ∧
  (∀ u : X, ∃ v ∈ K, ∀ s x, H s (x + (v-u,0)) = H s x) ∧
  (∀ s ∈ Icc (0:ℝ) 1, ∀ u ∈ K, Regular (H s) (u,0))

variable {K : Set X} {H : ℝ → W X → W X}

def WideReg (K : Set X) (d : ℝ) (e : W X → W X) : Prop :=
  ∀ x ∈ K ×ˢ Icc (-(2*d)) (2*d), Regular e x

theorem regular_open {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {G : P → W X → W X} (hg : ContDiff ℝ 1 (Function.uncurry G)) :
    IsOpen {z : P × W X | Regular (G z.1) z.2} := by
  have hc : ContDiff ℝ 1 (Function.uncurry (fun z : P × W X => G z.1)) :=
    hg.comp (show ContDiff ℝ 1 (fun y : (P × W X) × W X => (y.1.1,y.2)) by fun_prop)
  have he : ContDiff ℝ 0 (fun z : P × W X => fderiv ℝ (G z.1) z.2) :=
    ContDiff.fderiv (f := fun z : P × W X => G z.1) hc contDiff_snd (by simp)
  exact ContinuousLinearMap.isOpen_injective.preimage he.continuous

theorem family_wide (h : Family K H) :
    ∃ d : ℝ, 0 < d ∧ ∀ s ∈ Icc (0:ℝ) 1, WideReg K d (H s) := by
  have ho : IsOpen {z : ℝ × ℝ × X | Regular (H z.2.1) (z.2.2,z.1)} :=
    (regular_open h.2.1).preimage
      (show Continuous (fun z : ℝ × ℝ × X => (z.2.1,(z.2.2,z.1))) by fun_prop)
  have hk := (isCompact_Icc (a := (0:ℝ)) (b := 1)).prod h.1
  obtain ⟨u,v,hu,_,ha,hb,hw⟩ := generalized_tube_lemma (isCompact_singleton (x := (0:ℝ))) hk ho
    (by rintro ⟨t,s,x⟩ ⟨ht,hs,hx⟩; change t = 0 at ht; subst t; exact h.2.2.2 s hs x hx)
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (hu.mem_nhds (ha (mem_singleton 0)))
  refine ⟨r/3,by positivity,?_⟩
  intro s hss
  rintro ⟨x,t⟩ ⟨hx,ht,ht'⟩
  have ht₁ : t ∈ ball (0:ℝ) r := by
    rw [mem_ball,dist_zero_right,Real.norm_eq_abs,abs_lt]
    change -(2*(r/3)) ≤ t at ht
    change t ≤ 2*(r/3) at ht'
    constructor <;> linarith
  exact hw (show (t,s,x) ∈ u ×ˢ v from ⟨hs ht₁,hb ⟨hss,hx⟩⟩)

theorem wide_open {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {G : P → W X → W X} (hk : IsCompact K) (hg : ContDiff ℝ 1 (Function.uncurry G))
    {d : ℝ} {s : P} (hs : WideReg K d (G s)) :
    ∀ᶠ t in 𝓝 s, WideReg K d (G t) := by
  obtain ⟨u,v,hu,_,ha,hb,hw⟩ := generalized_tube_lemma (isCompact_singleton (x := s))
    (hk.prod (isCompact_Icc (a := -(2*d)) (b := 2*d))) (regular_open hg)
    (by rintro ⟨t,x⟩ ⟨ht,hx⟩; change t = s at ht; subst t; exact hs x hx)
  filter_upwards [hu.mem_nhds (ha (mem_singleton _))] with t ht
  exact fun x hx => hw (show (t,x) ∈ u ×ˢ v from ⟨ht,hb hx⟩)

def interpolate (H : ℝ → W X → W X) (d s t : ℝ) (x : W X) : W X :=
  H (s + Real.smoothTransition (3 * x.2 / d + 2) * (t-s)) x

theorem interpolated_family (h : Family K H) (d : ℝ) :
    ContDiff ℝ 1 (Function.uncurry (fun z : ℝ × ℝ => interpolate H d z.1 z.2)) := by
  let f : (ℝ × ℝ) × W X → ℝ × W X := fun y =>
    (y.1.1 + Real.smoothTransition (3 * y.2.2 / d + 2) * (y.1.2 - y.1.1), y.2)
  have hf : ContDiff ℝ 1 f := by unfold f; fun_prop
  exact h.2.1.comp hf

theorem slice_cd {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {G : P → W X → W X} (hg : ContDiff ℝ 1 (Function.uncurry G)) (s : P) :
    ContDiff ℝ 1 (G s) :=
  hg.comp (show ContDiff ℝ 1 (fun x : W X => (s,x)) by fun_prop)

theorem interpolates_bridge {F : ℕ → Equiv.Perm (W X)} (hF : Approaching F)
    (h : Family K H) {d s t : ℝ} (hd : 0 < d)
    (hi : WideReg K d (interpolate H d s t))
    {p q : Iso X} (hp : ∀ u ∈ Icc (-d) d, Lifts F (H s) u p)
    (hq : ∀ u ∈ Icc (-d) d, Lifts F (H t) u q) :
    Bridge p q := by
  have hre : Repeats K (interpolate H d s t) := by
    intro x
    obtain ⟨y,hy,hh⟩ := h.2.2.1 x
    refine ⟨y,hy,fun z => ?_⟩
    unfold interpolate
    rw [hh]
    simp
  obtain ⟨b,hb,⟨A⟩⟩ := lift_exists h.1 hre (slice_cd (interpolated_family h d) (s,t)) hd hi hF
  have hsub (a : ℝ) (ha : |a| ≤ d) : tube (X := X) a (d/3) ⊆ univ ×ˢ Icc (-(2*d)) (2*d) :=
    fun x hx => sub_tube ha hd (show x ∈ tube a d from
      (show |x.2-a| < d/3 from hx).trans (by linarith))
  have hm : -d ∈ Icc (-d) d := ⟨le_rfl,by linarith⟩
  have hz : (0:ℝ) ∈ Icc (-d) d := ⟨by linarith,hd.le⟩
  refine repeat_all hd (fun u hu => (hp u hu).good)
    (fun u hu => (hb u ⟨hu.1,hu.2.trans hd.le⟩).good)
    ((hb _ hm).matching (hp _ hm) A (by positivity : 0 < d/3) (hsub _ (abs_le.mpr hm)) ?_)
    ((hb _ hz).matching (hq _ hz) A (by positivity : 0 < d/3) (hsub _ (abs_le.mpr hz)) ?_)
  · intro x hx
    change |x.2 - -d| < d/3 at hx
    have h0 : 3*x.2/d+2 ≤ 0 := by
      rw [← le_sub_iff_add_le,div_le_iff₀ hd]
      linarith [(abs_lt.mp hx).2]
    simp [interpolate,Real.smoothTransition.zero_of_nonpos h0]
  · intro x hx
    change |x.2 - 0| < d/3 at hx
    have h1 : 1 ≤ 3*x.2/d+2 := by
      rw [← sub_le_iff_le_add,le_div_iff₀ hd]
      linarith [(abs_lt.mp hx).1]
    simp [interpolate,Real.smoothTransition.one_of_one_le h1]

theorem bridge_of_family {F : ℕ → Equiv.Perm (W X)} (hF : Approaching F)
    (h : Family K H) (he : ∀ x, H 1 ((2 : ℝ) • x) = H 0 x) :
    ∃ p q : Iso X, Bridge p q ∧ Lifts F (H 0) 0 p ∧
      Near 0 (fun n x => q.f n ((2:ℝ) • x) = (2:ℝ) • p.f n x ∧
        q.g n ((2:ℝ) • x) = (2:ℝ) • p.g n x) := by
  obtain ⟨d,hd,hw⟩ := family_wide h
  have hr (t : ℝ) : Repeats K (H t) := by
    intro x
    obtain ⟨y,hy,hh⟩ := h.2.2.1 x
    exact ⟨y,hy,hh t⟩
  have hex (t : ℝ) : ∃ p : Iso X, WideReg K d (H t) →
      ∀ u ∈ Icc (-d) d, Lifts F (H t) u p := by
    by_cases ht : WideReg K d (H t)
    · obtain ⟨p,hp,_⟩ := lift_exists h.1 (hr t) (slice_cd h.2.1 t) hd ht hF
      exact ⟨p,fun _ => hp⟩
    · exact ⟨move 0,fun h => (ht h).elim⟩
  choose p hp using hex
  have hpath : Bridge (p 0) (p 1) := by
    apply Bridge.path
    intro s hs
    have hs' := hw s hs
    have hi : WideReg K d (interpolate H d s s) := by
      have : interpolate H d s s = H s := by funext x; simp [interpolate]
      rwa [this]
    have hf := wide_open h.1 (interpolated_family h d) (s := (s,s)) hi
    have hl : Tendsto (fun t : ℝ => (s,t)) (𝓝 s) (𝓝 (s,s)) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    have hr' : Tendsto (fun t : ℝ => (t,s)) (𝓝 s) (𝓝 (s,s)) :=
      tendsto_id.prodMk_nhds tendsto_const_nhds
    filter_upwards [hl.eventually hf,hr'.eventually hf,wide_open h.1 h.2.1 hs'] with t hu hv ht
    exact ⟨interpolates_bridge hF h hd hu (hp s hs') (hp t ht),
      interpolates_bridge hF h hd hv (hp t ht) (hp s hs')⟩
  have hz : 0 ∈ Icc (-d) d := ⟨by linarith,hd.le⟩
  have h₀ := hp 0 (hw _ ⟨le_rfl,zero_le_one⟩) 0 hz
  have h₁ := hp 1 (hw _ ⟨zero_le_one,le_rfl⟩) 0 hz
  obtain ⟨A⟩ := atlas_of_repeats h.1 (hr 1) (slice_cd h.2.1 1) (hw _ ⟨zero_le_one,le_rfl⟩)
  exact ⟨p 0,p 1,hpath,h₀,h₀.doubling h₁ A hd (sub_tube (abs_le.mpr hz) hd) he⟩

end Collar
end

/-! 平面曲线的切向量为 (2-s)(U,V)，横向量为 (-V,U)。当 U 消失时 V 严格为负，因此方向始终独立。把新曲线套在上一步的最后一个坐标上，逐维构造周期浸入。 -/

noncomputable section
namespace Collar

open Real Set Filter
open scoped Topology

def U (s x : ℝ) := (1-s)*cos (2*x)+s*cos x
def V (s x : ℝ) := (U s x)^2 - ((1-s)^2+s^2)/2
def P (s x : ℝ) := (2-s)*((1-s)/2 * sin (2*x) + s * sin x)
def Q (s x : ℝ) := (2-s)*((1-s)^2/8 * sin (4*x) +
  (1-s)*s * (sin (3*x)/3 + sin x) + s^2/4 * sin (2*x))

def turn (s : ℝ) (z : W ℝ) : W ℝ :=
  (P s z.1 - z.2 * V s z.1, Q s z.1 + z.2 * U s z.1)

theorem turn_cd : ContDiff ℝ 1 (Function.uncurry turn) := by
  unfold Function.uncurry turn P Q V U
  fun_prop

theorem turn_double (x y : ℝ) : turn 1 (2*x,y) = turn 0 (x,y) := by
  simp [turn,P,Q,U,V]
  all_goals rw [show 2*(2*x) = 4*x by ring] <;> constructor <;> ring

theorem turn_period (s : ℝ) (z : W ℝ) : turn s (z.1 + 2*π,z.2) = turn s z := by
  simp only [turn,P,Q,V,U,mul_add]
  rw [show 4*(2*π) = 2*π + 2*π + 2*π + 2*π by ring,
      show 3*(2*π) = 2*π + 2*π + 2*π by ring,show 2*(2*π) = 2*π + 2*π by ring]
  simp only [← add_assoc, Real.sin_add_two_pi,Real.cos_add_two_pi]

theorem turn_P (s x : ℝ) : HasDerivAt (P s) ((2-s)*U s x) x := by
  have h := hasDerivAt_id' x
  have h' := ((((h.const_mul 2).sin.const_mul ((1-s)/2)).add
    (h.sin.const_mul s)).const_mul (2-s))
  convert! h' using 1
  unfold U
  ring

theorem turn_Q (s x : ℝ) : HasDerivAt (Q s) ((2-s)*V s x) x := by
  have h := hasDerivAt_id' x
  have h' := (((((h.const_mul 4).sin.const_mul ((1-s)^2/8)).add
    ((((h.const_mul 3).sin.div_const 3).add h.sin).const_mul ((1-s)*s))).add
    ((h.const_mul 2).sin.const_mul (s^2/4))).const_mul (2-s))
  have h4 : cos (4*x) = 2*cos (2*x)^2-1 := by
    simpa only [show 2*(2*x) = 4*x by ring] using Real.cos_two_mul (2*x)
  have h3 : cos (3*x) = 2*cos (2*x)*cos x - cos x := by
    have h₁ := Real.cos_add (2*x) x
    have h₂ := Real.cos_sub (2*x) x
    rw [show 2*x+x=3*x by ring] at h₁
    rw [show 2*x-x=x by ring] at h₂
    linarith
  convert! h' using 1
  unfold V U
  rw [h4,h3]
  have h2 := Real.cos_two_mul x
  rw [h2]
  ring

theorem uv_pos (s x : ℝ) : 0 < U s x ^ 2 + V s x ^ 2 := by
  by_cases h : U s x = 0
  · have hv : V s x ≠ 0 := by
      rw [V,h]
      nlinarith [sq_nonneg (s-1/2)]
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hv)
  exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg _)

theorem turn_regular (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) (x : ℝ) :
    Regular (turn s) (x,0) := by
  have hc := slice_cd turn_cd s
  have h := (hc.differentiable one_ne_zero (x,0)).hasFDerivAt
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨u,v⟩ hv
  let a (t : ℝ) := x + t*u
  let b (t : ℝ) := t*v
  have ha : HasDerivAt a u 0 := by simpa [a] using ((hasDerivAt_id' (0:ℝ)).mul_const u).const_add x
  have hb : HasDerivAt b v 0 := by simpa [b] using ((hasDerivAt_id' (0:ℝ)).mul_const v)
  have ha0 : a 0 = x := by simp [a]
  have hb0 : b 0 = 0 := by simp [b]
  have hh : HasDerivAt (fun t => turn s (a t,b t)) 0 0 := by
    have hd : HasFDerivAt (turn s) (fderiv ℝ (turn s) (x,0)) (a 0,b 0) := by rwa [ha0,hb0]
    rw [← hv]
    exact hd.comp_hasDerivAt 0 (ha.prodMk hb)
  have hu : DifferentiableAt ℝ (fun t => U s (a t)) 0 := by unfold a U; fun_prop
  have hw : DifferentiableAt ℝ (fun t => V s (a t)) 0 := by unfold a V U; fun_prop
  have hp := ((turn_P s (a 0)).comp 0 ha).sub (hb.mul hw.hasDerivAt)
  have hq := ((turn_Q s (a 0)).comp 0 ha).add (hb.mul hu.hasDerivAt)
  have he := (hp.prodMk hq).unique hh
  simp only [ha0,hb0,zero_mul,add_zero,Prod.mk_eq_zero] at he
  obtain ⟨h1,h2⟩ := he
  have hpos := uv_pos s x
  have hp' := mul_pos (show 0 < 2-s by linarith [hs.2]) hpos
  have h3 : (2-s)*(U s x ^ 2 + V s x ^ 2)*u = 0 := by
    linear_combination U s x * h1 + V s x * h2
  have h4 : (U s x ^ 2 + V s x ^ 2)*v = 0 := by
    linear_combination U s x * h2 - V s x * h1
  exact Prod.ext ((mul_eq_zero.mp h3).resolve_left hp'.ne') ((mul_eq_zero.mp h4).resolve_left hpos.ne')

def circleBox : Set ℝ := Icc 0 (2*π)

theorem turn_family : Family circleBox turn := by
  refine ⟨isCompact_Icc, turn_cd, ?_,fun s hs x _ => turn_regular s hs x⟩
  intro u
  obtain ⟨m,hm,-⟩ := existsUnique_sub_zsmul_mem_Ico (by positivity : (0:ℝ)<2*π) u 0
  refine ⟨u-m • (2*π),⟨hm.1,by simpa using hm.2.le⟩,?_⟩
  rintro s ⟨x,t⟩
  have hp : Function.Periodic (fun y => turn s (y,t)) (2*π) := fun y => turn_period s (y,t)
  change turn s (x+(u-m • (2*π)-u),t+0) = _
  rw [add_zero,show x+(u-m • (2*π)-u) = x-m • (2*π) by abel]
  exact hp.sub_zsmul_eq m

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

def Doubling (H : ℝ → W X → W X) : Prop := ∀ x, H 1 ((2:ℝ) • x) = H 0 x

def weave (H : ℝ → W X → W X) (c s : ℝ) (z : W (W X)) : W (W X) :=
  let p := H s (z.1.1,z.2)
  let q := turn s (z.1.2,c*p.2)
  ((p.1,q.1),q.2)

variable {K : Set X} {H : ℝ → W X → W X}

theorem weave_cd (h : Family K H) (c : ℝ) :
    ContDiff ℝ 1 (Function.uncurry (weave H c)) := by
  let p (y : ℝ × W (W X)) := H y.1 (y.2.1.1,y.2.2)
  let q (y : ℝ × W (W X)) := turn y.1 (y.2.1.2,c*(p y).2)
  have hp : ContDiff ℝ 1 p :=
    h.2.1.comp (show ContDiff ℝ 1 (fun y : ℝ × W (W X) => (y.1,y.2.1.1,y.2.2)) by fun_prop)
  have hq : ContDiff ℝ 1 q := turn_cd.comp (show ContDiff ℝ 1 (fun y : ℝ × W (W X) =>
    (y.1,y.2.1.2,c*(p y).2)) by fun_prop)
  exact (hp.fst.prodMk hq.fst).prodMk hq.snd

theorem weave_double (h : Doubling H) (c : ℝ) : Doubling (weave H c) := by
  rintro ⟨⟨x,y⟩,t⟩
  have e : H 1 ((2:ℝ) • x,2*t) = H 0 (x,t) := h (x,t)
  simp only [weave,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,e,turn_double]

theorem weave_periodic (h : Family K H) (c : ℝ) (u : W X) :
    ∃ v ∈ K ×ˢ circleBox, ∀ s x, weave H c s (x + (v-u,0)) = weave H c s x := by
  obtain ⟨a,ha,ea⟩ := h.2.2.1 u.1
  obtain ⟨b,hb,eb⟩ := turn_family.2.2.1 u.2
  refine ⟨(a,b),⟨ha,hb⟩,?_⟩
  rintro s ⟨⟨x,y⟩,t⟩
  have hx : H s (x+(a-u.1),t+0) = H s (x,t) := ea s (x,t)
  have hy (w : ℝ) : turn s (y+(b-u.2),w) = turn s (y,w) := by
    simpa using eb s (y,w)
  change weave H c s ((x+(a-u.1),y+(b-u.2)),t+0) = _
  simp only [weave,hx,hy]

theorem line_deriv {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (x v : Y) :
    HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
  simpa using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x

theorem weave_regular (h : Family K H) {c s : ℝ} (hc : 0 < c)
    (x : X) (y : ℝ) (hr : Regular (H s) (x,0))
    (ht : Regular (turn s) (y,c*(H s (x,0)).2)) :
    Regular (weave H c s) ((x,y),0) := by
  let z : W (W X) := ((x,y),0)
  let p := H s (x,0)
  let A := fderiv ℝ (H s) (x,0)
  let B := fderiv ℝ (turn s) (y,c*p.2)
  let D := fderiv ℝ (weave H c s) z
  have hd := ((slice_cd (weave_cd h c) s).differentiable one_ne_zero z).hasFDerivAt
  have ha := ((slice_cd h.2.1 s).differentiable one_ne_zero (x,0)).hasFDerivAt
  have hb := ((slice_cd turn_cd s).differentiable one_ne_zero (y,c*p.2)).hasFDerivAt
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨⟨u,v⟩,w⟩ hzero
  let l (t : ℝ) := ((x,(0:ℝ)) : W X) + t • (u,w)
  let a := A (u,w)
  let b := B (v,c*a.2)
  have ha' : HasFDerivAt (H s) A (l 0) := by simpa [l,A] using ha
  have hl : HasDerivAt (fun t => H s (l t)) a 0 :=
    ha'.comp_hasDerivAt 0 (line_deriv _ _)
  have hfst : HasDerivAt (fun t => (H s (l t)).1) a.1 0 :=
    (ContinuousLinearMap.fst ℝ X ℝ).hasFDerivAt.comp_hasDerivAt _ hl
  have hsnd : HasDerivAt (fun t => (H s (l t)).2) a.2 0 :=
    (ContinuousLinearMap.snd ℝ X ℝ).hasFDerivAt.comp_hasDerivAt _ hl
  let m (t : ℝ) := (y+t*v,c*(H s (l t)).2)
  have hm : HasDerivAt m (v,c*a.2) 0 := (line_deriv y v).prodMk (hsnd.const_mul c)
  have hb' : HasFDerivAt (turn s) B (m 0) := by simpa [m,l,p,B] using hb
  have hq : HasDerivAt (fun t => turn s (m t)) b 0 := hb'.comp_hasDerivAt 0 hm
  have hf : HasDerivAt (fun t => (turn s (m t)).1) b.1 0 :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt _ hq
  have hg : HasDerivAt (fun t => (turn s (m t)).2) b.2 0 :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt _ hq
  let V : W (W X) := ((u,v),w)
  have hd' : HasFDerivAt (weave H c s) D (z+(0:ℝ) • V) := by simpa [D] using hd
  have he : ((a.1,b.1),b.2) = D V :=
    ((hfst.prodMk hf).prodMk hg).unique (hd'.comp_hasDerivAt 0 (line_deriv z V))
  have he' : ((a.1,b.1),b.2) = (0 : W (W X)) := he.trans hzero
  have hz : b = 0 := Prod.ext (congrArg (fun t : W (W X) => t.1.2) he') (congrArg (fun t : W (W X) => t.2) he')
  have hz' : (v,c*a.2) = (0: W ℝ) := ht (hz.trans (map_zero B).symm)
  have hz'' : a = 0 := Prod.ext (congrArg (fun t : W (W X) => t.1.1) he')
    ((mul_eq_zero.mp (show c*a.2 = 0 from congrArg Prod.snd hz')).resolve_left hc.ne')
  have hw : (u,w) = (0: W X) := hr (hz''.trans (map_zero A).symm)
  simp only [Prod.mk_eq_zero] at hw hz' ⊢
  exact ⟨⟨hw.1,hz'.1⟩,hw.2⟩

theorem step_family (h : Family K H) :
    ∃ c : ℝ, Family (K ×ˢ circleBox) (weave H c) := by
  obtain ⟨d,hd,hw⟩ := family_wide turn_family
  let M := fun z : ℝ × X => (H z.1 (z.2,0)).2
  have hm : Continuous M := (h.2.1.continuous.comp
    (show Continuous (fun z : ℝ × X => (z.1,z.2,(0:ℝ))) by fun_prop)).snd
  have hc := ((isCompact_Icc (a := (0:ℝ)) (b := 1)).prod h.1).image hm
  obtain ⟨B,hB⟩ := hc.isBounded.exists_norm_le
  let c := d / (|B| + 1)
  have hp : 0 < c := by dsimp [c]; positivity
  refine ⟨c, h.1.prod turn_family.1, weave_cd h c, weave_periodic h c,?_⟩
  rintro s hs ⟨x,y⟩ ⟨hx,hy⟩
  apply weave_regular h hp x y (h.2.2.2 s hs x hx)
  have ha := hB (M (s,x)) ⟨(s,x),⟨hs,hx⟩,rfl⟩
  rw [Real.norm_eq_abs] at ha
  have hv : |c * M (s,x)| ≤ d := by
    rw [abs_mul,abs_of_pos hp]
    refine (mul_le_mul_of_nonneg_left (ha.trans (show B ≤ |B|+1 by linarith [le_abs_self B])) hp.le).trans ?_
    dsimp [c]
    rw [div_mul_cancel₀ _ (by positivity : |B|+1 ≠ 0)]
  apply hw s hs
  refine ⟨hy,?_⟩
  change -(2*d) ≤ c*M (s,x) ∧ c*M (s,x) ≤ 2*d
  rw [abs_le] at hv
  constructor <;> linarith

theorem families (n : ℕ) :
    ∃ (Y : Type) (_ : NormedAddCommGroup Y) (_ : NormedSpace ℝ Y)
      (_ : FiniteDimensional ℝ Y) (S : Set Y) (G : ℝ → W Y → W Y),
      Module.finrank ℝ Y = n ∧ Family S G ∧ Doubling G := by
  induction n with
  | zero =>
    let Y := Fin 0 → ℝ
    let G : ℝ → W Y → W Y := fun s z => (2-s) • z
    refine ⟨Y,inferInstance,inferInstance,inferInstance,{0},G,by simp [Y],
      ⟨isCompact_singleton,?_,?_,?_⟩,?_⟩
    · unfold Function.uncurry G
      fun_prop
    · intro u
      exact ⟨u,Subsingleton.elim u 0,fun s z => by rw [sub_self]; exact congrArg (G s) (add_zero z)⟩
    · intro s hs u _
      have h₁ := (hasFDerivAt_id (𝕜 := ℝ) ((u,(0:ℝ)) : W Y)).const_smul (2-s)
      change Function.Injective (fderiv ℝ ((2-s) • (id : W Y → W Y)) _)
      rw [h₁.fderiv]
      intro x y hxy
      change (2-s) • x = (2-s) • y at hxy
      have hs' : 2-s ≠ 0 := by linarith [hs.2]
      simpa only [inv_smul_smul₀ hs'] using congrArg (fun z : W Y => (2-s)⁻¹ • z) hxy
    · intro z
      simp [G,show (2:ℝ)-1=1 by norm_num]
  | succ n ih =>
    obtain ⟨Y,i,j,k,S,G,hn,hg,he⟩ := ih
    obtain ⟨c,hc⟩ := step_family hg
    exact ⟨W Y,inferInstance,inferInstance,inferInstance,_,_,by simp [W,Module.finrank_prod,hn],
      hc,weave_double he c⟩

end Collar
end

/-! 若局部稳定性失败，缩放一列反例，得到在紧集上一致趋于恒等的映射及其逆。上面的构造保证充分靠后的每一项都具有稳定分解，产生矛盾。 -/

noncomputable section
namespace Collar

open OMA.S_mo_462318 Metric Filter Set
open scoped Topology NNReal

variable {X E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem stable_of_patch {F : Equiv.Perm E} (hF : IsBiLipschitz F)
    {G : Equiv.Perm (W X)} (hG : IsBiLipschitz G) (hfix : ∀ x, x.2 ≤ 0 → G x = x)
    (A : W X ≃ E) {v v' : ℝ≥0} (hv : LipschitzWith v A) (hv' : LipschitzWith v' A.symm)
    (p : W X) (hh : ∀ᶠ x in 𝓝 p, A (G x) = F (A x)) : LipStable F := by
  obtain ⟨u,hu,hu'⟩ := hF
  obtain ⟨w,hw,hw'⟩ := hG
  let B : Equiv.Perm E := A.symm.trans (G.trans A)
  have hb : IsBiLipschitz B := ⟨v * (w * v'), hv.comp (hw.comp hv'), hv.comp (hw'.comp hv')⟩
  have hb' : FixesOpen B := by
    refine ⟨{x | (A.symm x).2 < 0}, isOpen_lt hv'.continuous.snd continuous_const,
      ⟨A (0,-1), ?_⟩, ?_⟩
    · change (A.symm (A (0,-1))).2 < 0
      simp
    · intro y hy
      change A (G (A.symm y)) = y
      rw [hfix _ (le_of_lt hy), Equiv.apply_symm_apply]
  let C := B⁻¹ * F
  have hc : IsBiLipschitz C := by
    obtain ⟨k,hk,hk'⟩ := hb
    refine ⟨k * u, hk'.comp hu, ?_⟩
    rw [mul_comm]
    exact hu'.comp hk
  have hc' : FixesOpen C := by
    have ha : Filter.Tendsto A.symm (𝓝 (A p)) (𝓝 p) := by
      simpa using (hv'.continuous.tendsto (A p))
    obtain ⟨U,hU,ho,hm⟩ := _root_.mem_nhds_iff.mp (ha.eventually hh)
    refine ⟨U,ho,⟨_,hm⟩,fun x hx => ?_⟩
    change B.symm (F x) = x
    rw [Equiv.symm_apply_eq]
    change F x = A (G (A.symm x))
    have hh' : A (G (A.symm x)) = F (A (A.symm x)) := hU hx
    rw [hh', Equiv.apply_symm_apply]
  refine ⟨[B,C], ?_, by simp [C]⟩
  intro e he'
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he'
  rcases he' with rfl | rfl
  · exact ⟨hb, hb'⟩
  · exact ⟨hc, hc'⟩


def changeChart (T : W X ≃ E) (F : Equiv.Perm E) : Equiv.Perm (W X) :=
  T.trans (F.trans T.symm)

theorem eventual_patch [FiniteDimensional ℝ X]
    {T : ℕ → W X ≃ E} {F : ℕ → Equiv.Perm E}
    (hF : ∀ n, IsBiLipschitz (F n))
    (hT : ∀ n, ∃ K L, LipschitzWith K (T n) ∧ LipschitzWith L (T n).symm)
    (hR : Approaching (fun n => changeChart (T n) (F n)))
    {K : Set X} {H : ℝ → W X → W X} (h : Family K H) (he : Doubling H) :
    ∀ᶠ n in atTop, LipStable (F n) := by
  obtain ⟨p,q,hb,hp,hq⟩ := bridge_of_family hR h he
  obtain ⟨d,hd,r,hr,hw⟩ := hb.global hq
  obtain ⟨v,hv,-⟩ := h.2.2.1 0
  let z : W X := (v,0)
  obtain ⟨A,⟨L,hA,hA'⟩,heq⟩ :=
    nice_of_injective (slice_cd h.2.1 0) (h.2.2.2 0 ⟨le_rfl,zero_le_one⟩ v hv)
  obtain ⟨ε,hε,hb⟩ := Metric.eventually_nhds_iff.mp heq
  have hi : Near 0 (fun n x => dist (p.f n x) x < ε/2 ∧
      H 0 (p.f n x) = changeChart (T n) (F n) (H 0 x)) :=
    (hp.good.fw.close (half_pos hε)).and hp.act
  obtain ⟨δ,hδ,hj⟩ := hi
  let D : W X ≃ W X := ⟨down d,up d,up_down hd,down_up hd⟩
  have hD : LipschitzWith ⟨d,hd.le⟩ D := LipschitzWith.of_dist_le_mul fun x y =>
    (dist_down hd x y).le
  have hD' : LipschitzWith ⟨d⁻¹,(inv_pos.mpr hd).le⟩ D.symm :=
    LipschitzWith.of_dist_le_mul fun x y => (dist_up hd x y).le
  filter_upwards [hw,hj] with n hn jn
  obtain ⟨G,hG,hfix,hagree⟩ := hn
  obtain ⟨M,N,hm,hn'⟩ := hT n
  refine stable_of_patch (hF n) hG hfix (D.trans (A.trans (T n)))
    (hm.comp (hA.comp hD)) (hD'.comp (hA'.comp hn')) (D.symm z) ?_
  have hd₀ : (D.symm z).2 = 1 := by
    change d⁻¹ * (0 + d) = 1
    rw [zero_add,inv_mul_cancel₀ hd.ne']
  have hx : Tendsto D (𝓝 (D.symm z)) (𝓝 z) := by simpa using hD.continuous.tendsto (D.symm z)
  have hu : ∀ᶠ x : W X in 𝓝 (D.symm z), |x.2-1| < r :=
    (isOpen_lt (by fun_prop : Continuous fun x : W X => |x.2-1|) continuous_const).mem_nhds
      (by simpa [hd₀])
  have hh : ∀ᶠ y : W X in 𝓝 z, |y.2-0| < δ :=
    (isOpen_lt (by fun_prop : Continuous fun y : W X => |y.2-0|) continuous_const).mem_nhds
      (by simpa [z])
  filter_upwards [hu,hx.eventually hh,hx (ball_mem_nhds z (half_pos hε))] with x h₁ h₂ h₃
  have h₄ := mem_ball.mp h₃
  obtain ⟨hy,hact⟩ := jn _ h₂
  have h₅ : D (G x) = p.f n (D x) := by
    rw [hagree x h₁]
    exact down_up hd _
  have eq1 : H 0 (D x) = A (D x) := hb (by change dist (D x) z < ε;linarith)
  have eq2 : H 0 (p.f n (D x)) = A (p.f n (D x)) := hb
    ((dist_triangle _ (D x) z).trans_lt ((add_lt_add hy h₄).trans_eq (add_halves _)))
  change T n (A (D (G x))) = F n (T n (A (D x)))
  rw [h₅,← eq2,hact,eq1]
  exact (T n).apply_symm_apply _


def scale (L : W X ≃L[ℝ] E) (k : ℝ) (hk : 0 < k) : W X ≃ E where
  toFun x := k⁻¹ • L x
  invFun y := L.symm (k • y)
  left_inv x := by simp [hk.ne']
  right_inv y := by simp [hk.ne']

theorem scale_lip (L : W X ≃L[ℝ] E) (k : ℝ) (hk : 0 < k) :
    ∃ A B, LipschitzWith A (scale L k hk) ∧ LipschitzWith B (scale L k hk).symm := by
  have h (s : ℝ) : LipschitzWith ‖s‖₊ (fun y : E => s • y) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    simp [dist_eq_norm,← smul_sub,norm_smul]
  exact ⟨_,_,(h k⁻¹).comp L.lipschitz,L.symm.lipschitz.comp (h k)⟩

def mag (i : ℕ) : ℝ := i + 1
theorem mag_pos (i : ℕ) : 0 < mag i := by unfold mag; positivity
def zoom (L : W X ≃L[ℝ] E) (i : ℕ) := scale L (mag i) (mag_pos i)

theorem small_zoom (L : W X ≃L[ℝ] E) (F : ℕ → E → E) {K : ℝ≥0}
    (hf : ∀ i, LipschitzWith K (F i)) {C : ℝ} (hc : 0 ≤ C)
    (hs : ∀ i x, ‖x‖ < 1 → dist (F i x) x ≤ C / (mag i)^2) :
    SmallSeq (fun i x => (zoom L i).symm (F i (zoom L i x))) := by
  constructor
  · intro n
    obtain ⟨A,B,ha,hb⟩ := scale_lip L (mag n) (mag_pos n)
    exact ⟨_,hb.comp ((hf n).comp ha)⟩
  intro ε hε S hS
  obtain ⟨B,hB⟩ := (hS.image L.continuous).isBounded.exists_norm_le
  let D := ‖L.symm.toContinuousLinearMap‖₊
  have ht : Tendsto mag atTop atTop := by
    exact tendsto_atTop_mono (f := fun n : ℕ => (n:ℝ)) (fun i => by unfold mag; linarith)
      tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_gt_atTop B),
    ht.eventually (eventually_gt_atTop ((D:ℝ)*C/ε))] with n hn hn' x hx
  let k := mag n
  have hk := mag_pos n
  have hb : ‖zoom L n x‖ < 1 := by
    change ‖k⁻¹ • L x‖ < 1
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hk),← div_eq_inv_mul,div_lt_iff₀ hk,one_mul]
    exact (hB _ ⟨x,hx,rfl⟩).trans_lt hn
  have h := L.symm.lipschitz.dist_le_mul (k • F n (zoom L n x)) (k • zoom L n x)
  change dist ((zoom L n).symm (F n (zoom L n x))) ((zoom L n).symm (zoom L n x)) ≤
    (D:ℝ) * dist (k • F n (zoom L n x)) (k • zoom L n x) at h
  rw [Equiv.symm_apply_apply] at h
  refine h.trans_lt ?_
  rw [dist_eq_norm,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos hk,← dist_eq_norm]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hs n _ hb) hk.le) D.coe_nonneg).trans_lt ?_
  rw [show (D:ℝ) * (k * (C/(mag n)^2)) = (D:ℝ)*C/k by dsimp [k]; field_simp]
  rw [div_lt_iff₀ hk,mul_comm ε]
  exact (div_lt_iff₀ hε).mp hn'

theorem local_stability :
    ∀ (n : ℕ), 2 ≤ n → ∀ K : ℝ≥0, ∃ ε : ℝ, 0 < ε ∧
    ∀ F : Equiv.Perm (EuclideanSpace ℝ (Fin n)), LipschitzWith K F → LipschitzWith K F.symm →
    (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, dist (F x) x < ε) → LipStable F := by
  intro n hn K
  obtain ⟨Y,i,j,k,S,H,hY,h,he⟩ := families (n-1)
  let E := EuclideanSpace ℝ (Fin n)
  let L : W Y ≃L[ℝ] E := ContinuousLinearEquiv.ofFinrankEq (by
    simp only [W,Module.finrank_prod,hY,Module.finrank_self,E,finrank_euclideanSpace_fin]
    omega)
  by_contra! hbad
  have hh (m : ℕ) := hbad (1 / mag m ^ 2) (by have := mag_pos m; positivity)
  choose F hf hg hs hne using hh
  have hd (m : ℕ) (x : E) (hx : ‖x‖ < 1) : dist (F m x) x ≤ 1 / mag m ^ 2 :=
    (hs m x (by simpa [mem_ball] using hx)).le
  have hi (m : ℕ) (x : E) (hx : ‖x‖ < 1) : dist ((F m).symm x) x ≤ (K:ℝ) / mag m ^ 2 := by
    have ha := (hg m).dist_le_mul x (F m x)
    rw [Equiv.symm_apply_apply,dist_comm x] at ha
    exact ha.trans (by simpa [div_eq_mul_inv] using
      mul_le_mul_of_nonneg_left (hd m x hx) K.coe_nonneg)
  have hr : Approaching (fun n => changeChart (zoom L n) (F n)) :=
    ⟨small_zoom L (fun n => F n) hf zero_le_one hd,
      small_zoom L (fun n => (F n).symm) hg K.coe_nonneg hi⟩
  have hresult := eventual_patch (F := F) (T := zoom L) (fun n => ⟨K,hf n,hg n⟩)
    (fun n => scale_lip L _ _) hr h he
  obtain ⟨m,hm⟩ := hresult.exists
  exact hne m hm

end Collar
end

theorem OMA.solution : type_of% @OMA.S_mo_462318.main :=
  OMA.R_mo_462318_R1.main MO462318H1.mo_462318_R1_H1
    OMA.Proof_mo_462318_R1_H2.main_proof Collar.local_stability
