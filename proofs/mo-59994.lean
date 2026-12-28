import OMAStatements.S_mo_59994

open AlgebraicGeometry CategoryTheory
open scoped NNReal Topology

namespace OMA.S_mo_59994

private theorem approximate {F I : Type} [Field F] [Finite I]
    (v : I → AbsoluteValue F ℝ) (hnt : ∀ i, (v i).IsNontrivial)
    (hind : Pairwise fun i j => ¬(v i).IsEquiv (v j))
    (hna : ∀ i, IsNonarchimedean (v i)) (a : I → F) (ha : ∀ i, a i ≠ 0) :
    ∃ f : F, f ≠ 0 ∧ ∀ i, v i f = v i (a i) := by
  cases isEmpty_or_nonempty I with
  | inl _ => exact ⟨1, one_ne_zero, fun i => isEmptyElim i⟩
  | inr hI =>
    let z : (i : I) → WithAbs (v i) := fun i => WithAbs.toAbs (v i) (a i)
    let B := fun i => Metric.ball (z i) (v i (a i))
    have hB : Set.univ.pi B ∈ 𝓝 z :=
      set_pi_mem_nhds Set.finite_univ fun i _ => Metric.ball_mem_nhds _ ((v i).pos (ha i))
    obtain ⟨f, hf⟩ := (AbsoluteValue.denseRange_algebraMap_pi hnt hind).mem_nhds hB
    have heq (i : I) : v i f = v i (a i) := by
      have hi := Metric.mem_ball.mp (hf i (Set.mem_univ i))
      rw [dist_eq_norm] at hi
      change v i (f - a i) < v i (a i) at hi
      simpa only [sub_add_cancel] using (hna i).add_eq_right_of_lt hi
    obtain ⟨i⟩ := hI
    exact ⟨f, (v i).pos_iff.mp ((heq i).symm ▸ (v i).pos (ha i)), heq⟩

private theorem two_gt_one : 1 < (2 : ℝ≥0) := by norm_num

private theorem valuation_eq {R F : Type} [CommRing R] [IsDedekindDomain R]
    [Field F] [Algebra R F] [IsFractionRing R F]
    (v : IsDedekindDomain.HeightOneSpectrum R) {a b : F}
    (h : v.adicAbv two_gt_one a = v.adicAbv two_gt_one b) :
    v.valuation F a = v.valuation F b :=
  (WithZeroMulInt.toNNReal_strictMono two_gt_one).injective (NNReal.coe_injective h)

section Stalk

variable {X : Scheme.{0}} [IsIntegral X] (x : X)
  [IsDiscreteValuationRing (X.presheaf.stalk x)]

private noncomputable def pointAbs : AbsoluteValue X.functionField ℝ :=
  (IsDiscreteValuationRing.maximalIdeal (X.presheaf.stalk x)).adicAbv two_gt_one

private theorem pointAbs_nontrivial : (pointAbs x).IsNontrivial := by
  let v := IsDiscreteValuationRing.maximalIdeal (X.presheaf.stalk x)
  obtain ⟨a, ha⟩ := v.valuation_exists_uniformizer X.functionField
  refine ⟨a, ?_, ?_⟩
  · intro h
    rw [h, map_zero] at ha
    exact WithZero.exp_ne_zero ha.symm
  · intro h
    have he := valuation_eq v (a := a) (b := 1) (h.trans (map_one (pointAbs x)).symm)
    simp [ha] at he

private theorem pointAbs_unit {U : X.Opens} [Nonempty U] (hx : x ∈ U) (r : Γ(X, U)) :
    pointAbs x (X.germToFunctionField U r) = 1 ↔ x ∈ X.basicOpen r := by
  rw [X.mem_basicOpen r x hx, ← X.algebraMap_germ_eq_germToFunctionField hx r,
    pointAbs, IsDedekindDomain.HeightOneSpectrum.adicAbv_coe_eq_one_iff]
  simp [IsDiscreteValuationRing.maximalIdeal, mem_nonunits_iff]

-- 一个基本开集能区分同一仿射开集中的两个不同闭点。
private theorem pointAbs_independent (y : X)
    [IsDiscreteValuationRing (X.presheaf.stalk y)]
    {U : X.Opens} (hU : IsAffineOpen U) (hx : x ∈ U) (hy : y ∈ U)
    (hyc : IsClosed {y}) (hne : x ≠ y) :
    ¬(pointAbs x).IsEquiv (pointAbs y) := by
  let V : X.Opens := ⟨({y} : Set X)ᶜ, hyc.isOpen_compl⟩
  have hxV : x ∈ V := hne
  have : Nonempty U := ⟨⟨x, hx⟩⟩
  obtain ⟨r, hr, hxr⟩ := hU.exists_basicOpen_le (V := V) ⟨x, hxV⟩ hx
  intro h
  have hyr := (pointAbs_unit y hy r).mp (h.eq_one_iff.mp ((pointAbs_unit x hx r).mpr hxr))
  exact (show y ∉ V from fun h => h rfl) (hr hyr)

-- 取值群为 ℤᵐ⁰，且 ordHom 是离散赋值的逆。
private theorem target_order [IsLocallyNoetherian X] (n : ℤ) :
    ∃ a : X.functionField, a ≠ 0 ∧ ∀ f : X.functionField, f ≠ 0 →
      pointAbs x f = pointAbs x a → Scheme.ord f x = n := by
  let v := IsDiscreteValuationRing.maximalIdeal (X.presheaf.stalk x)
  obtain ⟨a, ha⟩ := v.valuation_surjective X.functionField (WithZero.exp (-n))
  refine ⟨a, ?_, ?_⟩
  · intro h
    rw [h, map_zero] at ha
    exact WithZero.exp_ne_zero ha.symm
  intro f hf h
  have hc : Order.coheight x = 1 := by
    apply WithBot.coe_eq_coe.mp
    rw [← ringKrullDim_stalk_eq_coheight, IsDiscreteValuationRing.ringKrullDim_eq_one,
      WithBot.coe_one]
  rw [Scheme.ord_eq_iff hc hf]
  change Ring.ordFrac (X.presheaf.stalk x) f = WithZero.exp n
  rw [Ring.ordFrac_eq_valuation_inv, valuation_eq v (a := f) (b := a) h, ha,
    WithZero.exp_neg, inv_inv]

end Stalk

private theorem prescribe {X : Scheme.{0}} [IsIntegral X] [IsLocallyNoetherian X]
    (S : Finset (closedPoints X)) {U : X.Opens} (hU : IsAffineOpen U)
    (hsub : ∀ x : S, x.val.val ∈ U)
    (hreg : ∀ x : S, IsDiscreteValuationRing (X.presheaf.stalk x.val.val))
    (m : S → ℤ) :
    ∃ f : X.functionField, f ≠ 0 ∧ ∀ x : S, Scheme.ord f x.val.val = m x := by
  let v : S → AbsoluteValue X.functionField ℝ := fun i =>
    let _ := hreg i
    pointAbs i.val.val
  have hnt (i : S) : (v i).IsNontrivial := by
    have := hreg i
    exact pointAbs_nontrivial i.val.val
  have hind : Pairwise fun i j => ¬(v i).IsEquiv (v j) := by
    intro i j hij
    have hi := hreg i
    have hj := hreg j
    exact pointAbs_independent i.val.val j.val.val hU (hsub i) (hsub j) j.val.property
      (fun e => hij (Subtype.ext (Subtype.ext e)))
  have hna (i : S) : IsNonarchimedean (v i) := by
    have := hreg i
    exact (IsDiscreteValuationRing.maximalIdeal (X.presheaf.stalk i.val.val)).isNonarchimedean_adicAbv
      (K := X.functionField) two_gt_one
  have targets (i : S) : ∃ a : X.functionField, a ≠ 0 ∧
      ∀ f : X.functionField, f ≠ 0 → v i f = v i a → Scheme.ord f i.val.val = m i := by
    have := hreg i
    exact target_order i.val.val (m i)
  choose a ha hord using targets
  obtain ⟨f, hf, he⟩ := approximate v hnt hind hna a ha
  exact ⟨f, hf, fun i => hord i f hf (he i)⟩

end OMA.S_mo_59994

open OMA.S_mo_59994

theorem OMA.solution : type_of% @OMA.S_mo_59994.main := by
  intro X _ _ S U hU hsub hreg
  have move := prescribe S hU hsub hreg
  refine ⟨move, ?_⟩
  intro K _ q hprincipal
  unfold divisorIndex
  apply congrArg sInf
  ext n
  constructor
  · rintro ⟨hn, D, _, hd⟩
    exact ⟨hn, D, fun x => False.elim (Finset.notMem_empty _ x.property), hd⟩
  · rintro ⟨hn, D, _, hd⟩
    -- 减去在边界上与 D 系数相同的主除子。
    obtain ⟨f, hf, horder⟩ := move (fun x => D x.val)
    obtain ⟨P, hp, hzero⟩ := hprincipal f hf
    refine ⟨hn, D - P, ?_, ?_⟩
    · intro x
      rw [Finsupp.sub_apply, hp, horder x, sub_self]
    · rw [map_sub, hzero, sub_zero, hd]
