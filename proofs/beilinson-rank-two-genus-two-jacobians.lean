import OMAStatements.S_beilinson_rank_two_genus_two_jacobians

open Filter Module Submodule
open scoped Topology

namespace OMA.S_beilinson_rank_two_genus_two_jacobians

private lemma leading_term (L : ℂ → ℂ) (h : analyticOrderAt L 1 = 2) :
    ∃ c : ℂ, Tendsto (fun s : ℂ => L s / (s - 1)^2) (𝓝[≠] 1) (𝓝 c) ∧ c ≠ 0 := by
  have ha : AnalyticAt ℂ L 1 := (analyticOrderAt_ne_zero.mp (by simp [h])).1
  obtain ⟨g, hg, hg₁, hf⟩ :=
    (ha.analyticOrderAt_eq_natCast (n := 2)).mp (by simpa using h)
  refine ⟨g 1, ?_, hg₁⟩
  apply (hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin, hf.filter_mono nhdsWithin_le_nhds] with s hs he
  have hne : (s - 1)^2 ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hs)
  rw [he, smul_eq_mul, mul_comm, mul_div_cancel_right₀ _ hne]

variable {V : Type} [AddCommGroup V] [Module ℚ V]
variable {D : Type} [AddCommGroup D] [Module ℝ D] [Module ℚ D] [IsScalarTower ℚ ℝ D]

-- 把周期形式沿有理线性映射拉回。行列式的换基因子属于 ℚ。
private lemma period_change (r : V →ₗ[ℚ] D) (θ : AlternatingMap ℝ D ℝ (Fin 3))
    (b : Basis (Fin 3) ℚ V) (v : Fin 3 → V) :
    (θ (r ∘ v) : ℂ) = (b.det v : ℂ) * (θ (r ∘ b) : ℂ) := by
  let ψ : AlternatingMap ℚ D ℝ (Fin 3) :=
    { toMultilinearMap := θ.toMultilinearMap.restrictScalars ℚ
      map_eq_zero_of_eq' := fun w _ _ h hij => θ.map_eq_zero_of_eq w h hij }
  let f := ψ.compLinearMap r
  have he : f = b.det.smulRight (f b) := by
    refine b.ext_alternating fun u hu => ?_
    let σ : Equiv.Perm (Fin 3) := Equiv.ofBijective u (Finite.injective_iff_bijective.mp hu)
    change f (b ∘ σ) = (b.det.smulRight (f b)) (b ∘ σ)
    rw [AlternatingMap.map_perm, AlternatingMap.map_perm]
    change _ = _ • (b.det b • f b)
    rw [b.det_self, one_smul]
  have hv : θ (r ∘ v) = b.det v • θ (r ∘ b) := congrArg (fun g => g v) he
  rw [hv, Rat.smul_def, Complex.ofReal_mul, Complex.ofReal_ratCast]

omit [Module ℚ D] [IsScalarTower ℚ ℝ D] in
private lemma real_basis (hD : finrank ℝ D = 3) (θ : AlternatingMap ℝ D ℝ (Fin 3))
    (w : Fin 3 → D) {c : ℂ} (hc : c ≠ 0) {q : ℚ} (hq : q ≠ 0)
    (hp : (θ w : ℂ) = (q : ℂ) * c) :
    LinearIndependent ℝ w ∧ span ℝ (Set.range w) = ⊤ := by
  let := Module.finite_of_finrank_eq_succ hD
  let e := finBasisOfFinrankEq ℝ D hD
  apply e.is_basis_iff_det.mpr
  apply isUnit_iff_ne_zero.mpr
  intro hz
  have hzero : θ w = 0 := by
    rw [θ.eq_smul_basis_det e, AlternatingMap.smul_apply, hz, smul_zero]
  exact mul_ne_zero (by exact_mod_cast hq : (q : ℂ) ≠ 0) hc
    (hp.symm.trans (by rw [hzero, Complex.ofReal_zero]))

-- 用交替性证明 Cramer 法则，所用的基不必将 θ 归一化。
omit [Module ℚ D] [IsScalarTower ℚ ℝ D] in
private lemma period_update (θ : AlternatingMap ℝ D ℝ (Fin 3))
    (e : Basis (Fin 3) ℝ D) (i : Fin 3) (y : D) :
    θ (Function.update (⇑e) i y) = e.repr y i * θ e := by
  have he : θ.toMultilinearMap.toLinearMap e i = θ e • e.coord i := by
    apply e.ext
    intro j
    rw [MultilinearMap.toLinearMap_apply, LinearMap.smul_apply, Basis.coord_apply,
      e.repr_self_apply, smul_eq_mul]
    by_cases hij : i = j
    · subst j
      simp
    · rw [if_neg (Ne.symm hij), mul_zero]
      exact θ.map_update_self e hij
  rw [mul_comm]
  exact DFunLike.congr_fun he y

-- 单列替换给出每个生成元的三个坐标。单射性将展开式从 D 提回 V。
private lemma span_of_period_tests (r : V →ₗ[ℚ] D) (hr : Function.Injective r)
    (θ : AlternatingMap ℝ D ℝ (Fin 3)) (S : Set V) (hS : span ℚ S = ⊤)
    (v : Fin 3 → V) (hli : LinearIndependent ℝ (r ∘ v))
    (hsp : span ℝ (Set.range (r ∘ v)) = ⊤)
    {c : ℂ} (hc : c ≠ 0) {q : ℚ} (hq : q ≠ 0)
    (hp : (θ (r ∘ v) : ℂ) = (q : ℂ) * c)
    (ht : ∀ i : Fin 3, ∀ z ∈ S, ∃ a : ℚ,
      (θ (r ∘ Function.update v i z) : ℂ) = (a : ℂ) * c) :
    ⊤ ≤ span ℚ (Set.range v) := by
  let e := Basis.mk hli hsp.ge
  have he : ⇑e = r ∘ v := Basis.coe_mk _ _
  rw [← hS]
  apply span_le.mpr
  intro z hz
  have hrat (i : Fin 3) : ∃ t : ℚ, e.repr (r z) i = (t : ℝ) := by
    obtain ⟨a, ha⟩ := ht i z hz
    rw [Function.comp_update, ← he, period_update, Complex.ofReal_mul, he, hp] at ha
    refine ⟨a / q, Complex.ofReal_injective ?_⟩
    rw [Complex.ofReal_ratCast, Rat.cast_div, eq_div_iff (by exact_mod_cast hq : (q : ℂ) ≠ 0)]
    exact mul_right_cancel₀ hc (by rw [mul_assoc, ha])
  choose t ht' using hrat
  have heq : z = ∑ i, t i • v i := by
    apply hr
    rw [map_sum]
    calc
      r z = ∑ i, e.repr (r z) i • e i := (e.sum_repr _).symm
      _ = ∑ i, r (t i • v i) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [ht', Rat.cast_smul_eq_qsmul, he, Function.comp_apply, map_smul]
  rw [heq]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (subset_span (Set.mem_range_self i))

-- H 的两个有理基向量至多张成一个实平面。满秩时额外的代数方向必须补足一维。
private lemma split_rank (hD : finrank ℝ D = 3) (hV : finrank ℚ V = 2)
    (r : (V × ℚ) →ₗ[ℚ] D) (hall : span ℝ (Set.range r) = ⊤) :
    let W := span ℝ (Set.range fun x : V => r (x, 0))
    finrank ℝ W = 2 ∧ r (0, 1) ∉ W := by
  let := Module.finite_of_finrank_eq_succ hV
  let := Module.finite_of_finrank_eq_succ hD
  let b := finBasisOfFinrankEq ℚ V hV
  let f := r.comp (LinearMap.inl ℚ V ℚ)
  let W := span ℝ (Set.range f)
  change finrank ℝ W = 2 ∧ r (0, 1) ∉ W
  have hle : W ≤ span ℝ (Set.range (f ∘ b)) := by
    apply span_le.mpr
    rintro _ ⟨x, rfl⟩
    apply span_le_restrictScalars ℚ ℝ (Set.range (f ∘ b))
    rw [Set.range_comp, ← Submodule.map_span, b.span_eq, Submodule.map_top]
    exact LinearMap.mem_range_self f x
  have hdim : finrank ℝ W ≤ 2 := by
    apply (Submodule.finrank_mono hle).trans
    simpa only [Set.finrank, Fintype.card_fin] using finrank_range_le_card (R := ℝ) (f ∘ b)
  have hsup : W ⊔ span ℝ {r (0, 1)} = ⊤ := by
    apply top_unique
    rw [← hall]
    apply span_le.mpr
    rintro _ ⟨⟨x, a⟩, rfl⟩
    have hx : r (x, a) = f x + (a : ℝ) • r (0, 1) := by
      rw [Rat.cast_smul_eq_qsmul, ← map_smul]
      change r (x, a) = r (x, 0) + r (a • ((0, 1) : V × ℚ))
      rw [← map_add]
      simp
    rw [hx]
    exact Submodule.add_mem_sup (subset_span (Set.mem_range_self x))
      (Submodule.smul_mem _ _ (subset_span (Set.mem_singleton _)))
  have hout : r (0, 1) ∉ W := by
    intro hin
    rw [sup_eq_left.mpr ((span_singleton_le_iff_mem _ _).mpr hin)] at hsup
    rw [hsup, finrank_top, hD] at hdim
    exact (by decide : ¬ (3 : ℕ) ≤ 2) hdim
  have h := Submodule.finrank_sup_span_singleton hout
  rw [hsup, finrank_top, hD] at h
  exact ⟨by omega, hout⟩

end OMA.S_beilinson_rank_two_genus_two_jacobians

open OMA.S_beilinson_rank_two_genus_two_jacobians

theorem OMA.solution : type_of% @OMA.S_beilinson_rank_two_genus_two_jacobians.main := by
  intro L hL
  obtain ⟨c, hlim, hc⟩ := leading_term L hL
  refine ⟨c, hlim, hc, ?_⟩
  intro H _ _ D _ _ _ _ hD r θ _hθ S hS
  dsimp only
  constructor
  · rintro ⟨hr, v, ⟨q, hq, hp⟩, ht⟩
    obtain ⟨hli, hsp⟩ := real_basis hD θ (r ∘ v) hc hq hp
    have hv := LinearIndependent.of_comp r (hli.restrict_scalars' ℚ)
    have hsv := span_of_period_tests r hr θ S hS v hli hsp hc hq hp ht
    let b := Basis.mk hv hsv
    have hb : ⇑b = v := Basis.coe_mk _ _
    have hH : finrank ℚ H = 2 := by
      let := b.finiteDimensional_of_finite
      let := Module.Finite.of_surjective (LinearMap.fst ℚ H ℚ) LinearMap.fst_surjective
      have h := Module.finrank_eq_card_basis b
      rw [Module.finrank_prod, Module.finrank_self, Fintype.card_fin] at h
      omega
    have hall : span ℝ (Set.range r) = ⊤ :=
      top_unique (hsp.ge.trans (span_mono (Set.range_comp_subset_range _ _)))
    obtain ⟨hW, hout⟩ := split_rank hD hH r hall
    refine ⟨hH, hall, hW, hout, ?_⟩
    intro b'
    refine ⟨b.det b' * q, mul_ne_zero (b.isUnit_det b').ne_zero hq, ?_⟩
    rw [period_change r θ b b', hb, hp, Rat.cast_mul, mul_assoc]
  · rintro ⟨hH, _, _, _, hperiod⟩
    let := Module.finite_of_finrank_eq_succ hH
    have hdim : finrank ℚ (H × ℚ) = 3 := by
      rw [Module.finrank_prod, Module.finrank_self, hH]
    let b := finBasisOfFinrankEq ℚ (H × ℚ) hdim
    obtain ⟨q, hq, hp⟩ := hperiod b
    have hli := (real_basis hD θ (r ∘ b) hc hq hp).1
    have hd := Submodule.range_ker_disjoint (hli.restrict_scalars' ℚ)
    rw [b.span_eq, top_disjoint] at hd
    refine ⟨LinearMap.ker_eq_bot.mp hd, b, ⟨q, hq, hp⟩, ?_⟩
    intro i z _
    refine ⟨b.det (Function.update (⇑b) i z) * q, ?_⟩
    rw [period_change r θ b, hp, Rat.cast_mul, mul_assoc]
