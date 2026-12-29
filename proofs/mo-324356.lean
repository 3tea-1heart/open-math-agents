import OMAStatements.S_mo_324356

namespace OMA.S_mo_324356

/-- 绕原点一周的圆没有连续对数。对径点的对数差若存在，
其指数恒为 -1，故差为常数。但交换对径点又使差变号。 -/
private theorem noCircleLog (r : ℂ) (L : Circle → ℂ) (hL : Continuous L)
    (he : ∀ u : Circle, Complex.exp (L u) = r * (u : ℂ)) : False := by
  let d : Circle → ℂ := fun u => L (-u) - L u
  have hd : Continuous d := (hL.comp continuous_neg).sub hL
  have hexp (u : Circle) : Complex.exp (d u) = -1 := by
    have hn := Complex.exp_ne_zero (L u)
    rw [he] at hn
    dsimp only [d]
    rw [Complex.exp_sub, he, he, Circle.coe_neg, mul_neg, neg_div, div_self hn]
  have hc : d (-1) = d 1 :=
    Complex.isCoveringMap_exp.const_of_comp hd
      (fun a b => Subtype.ext ((hexp a).trans (hexp b).symm)) (-1) 1
  have hz : d 1 = 0 := CharZero.neg_eq_self_iff.mp (by
    simpa only [d, neg_neg, neg_sub] using hc)
  have h := hexp 1
  rw [hz, Complex.exp_zero] at h
  norm_num at h

/-- 平面恒等映射加任意有界连续扰动后仍取到零。
若处处非零，则在单连通平面上可取连续对数。在大圆上扣除
相对扰动的主值对数，就得到了该圆的连续对数。 -/
private theorem perturbedZero (g : ℂ → ℂ) (hg : Continuous g)
    (R : ℝ) (hb : ∀ z, ‖g z‖ < R) : ∃ z, z + g z = 0 := by
  by_contra! hn
  let f : C(ℂ, ℂ) := ⟨fun z => z + g z, continuous_id.add hg⟩
  obtain ⟨L, ⟨_, hL⟩, _⟩ :=
    Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts f
      (a₀ := 0) (Complex.exp_log (show f 0 ≠ 0 from hn 0)) (fun z => hn z)
  have hR : 0 < R := (norm_nonneg _).trans_lt (hb 0)
  let Z : Circle → ℂ := fun u => (R : ℂ) * (u : ℂ)
  have hZ : Continuous Z := continuous_const.mul continuous_subtype_val
  have hnorm (u : Circle) : ‖Z u‖ = R := by
    simp [Z, Circle.norm_coe, abs_of_pos hR]
  have hnZ (u : Circle) : Z u ≠ 0 := norm_pos_iff.mp (by rw [hnorm]; exact hR)
  let a : Circle → ℂ := fun u => 1 + g (Z u) / Z u
  have ha : Continuous a := continuous_const.add ((hg.comp hZ).div₀ hZ hnZ)
  have hslit (u : Circle) : a u ∈ Complex.slitPlane := by
    apply Complex.mem_slitPlane_of_norm_lt_one
    rw [norm_div, hnorm, div_lt_one hR]
    exact hb _
  refine noCircleLog (R : ℂ) (fun u => L (Z u) - Complex.log (a u))
    ((L.continuous.comp hZ).sub (ha.clog hslit)) ?_
  intro u
  have he : Complex.exp (L (Z u)) = Z u + g (Z u) := congrFun hL (Z u)
  have hne := Complex.slitPlane_ne_zero (hslit u)
  rw [Complex.exp_sub, he, Complex.exp_log hne, div_eq_iff hne]
  change Z u + g (Z u) = Z u * (1 + g (Z u) / Z u)
  rw [mul_add, mul_one, mul_div_cancel₀ _ (hnZ u)]

/-- 从常值 1 出发的圆值同伦可以提升为连续的实值角度。 -/
private theorem angleLift (D : C(unitInterval × Torus, Circle))
    (hD : ∀ x, D (0, x) = 1) :
    ∃ u : C(Torus, ℝ), ∀ x, Circle.exp (u x) = D (1, x) := by
  have h₀ (x : Torus) : D (0, x) = Circle.exp ((0 : C(Torus, ℝ)) x) := by
    simp [hD]
  let A := Circle.isCoveringMap_exp.liftHomotopy D 0 h₀
  refine ⟨⟨fun x => A (1, x), A.continuous.comp (continuous_const.prodMk continuous_id)⟩, ?_⟩
  exact fun x => congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts D 0 h₀) (1, x)

private noncomputable def torusExp : C(ℂ, Torus) :=
  ⟨fun z => (Circle.exp z.re, Circle.exp z.im),
    (Circle.exp.continuous.comp Complex.continuous_re).prodMk
      (Circle.exp.continuous.comp Complex.continuous_im)⟩

private theorem torusExp_add (z w : ℂ) : torusExp (z + w) = torusExp z * torusExp w := by
  apply Prod.ext <;> simp [torusExp, Circle.exp_add]

/-- 提升位移 H(t,x) / x。由于环面紧致，提升后的位移一致有界。 -/
private theorem torusSurjective (H : C(unitInterval × Torus, Torus))
    (hH : ∀ x, H (0, x) = x) (p : Torus) : ∃ x, H (1, x) = p := by
  let D : C(unitInterval × Torus, Torus) :=
    ⟨fun tx => H tx / tx.2, H.continuous.div' continuous_snd⟩
  have hD (x : Torus) : D (0, x) = 1 := by simp [D, hH]
  obtain ⟨u, hu⟩ := angleLift ⟨fun tx => (D tx).1, D.continuous.fst⟩
    (fun x => congrArg Prod.fst (hD x))
  obtain ⟨v, hv⟩ := angleLift ⟨fun tx => (D tx).2, D.continuous.snd⟩
    (fun x => congrArg Prod.snd (hD x))
  let U : Torus → ℂ := fun x => (u x : ℂ) + (v x : ℂ) * Complex.I
  have hU : Continuous U := by unfold U; fun_prop
  have he (x : Torus) : H (1, x) = x * torusExp (U x) := by
    apply div_eq_iff_eq_mul'.mp
    change D (1, x) = torusExp (U x)
    apply Prod.ext
    · simpa [torusExp, U] using (hu x).symm
    · simpa [torusExp, U] using (hv x).symm
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hU.continuousOn
  obtain ⟨z, hz⟩ := perturbedZero (fun z => U (p * torusExp z))
    (hU.comp (continuous_const.mul torusExp.continuous)) (B + 1)
    (fun z => (hB _ (Set.mem_univ _)).trans_lt (lt_add_one B))
  refine ⟨p * torusExp z, ?_⟩
  rw [he, mul_assoc, ← torusExp_add, hz]
  simp [torusExp]

end OMA.S_mo_324356

open OMA.S_mo_324356

theorem OMA.solution : type_of% @OMA.S_mo_324356.main := by
  intro H hH p
  obtain ⟨x, hx⟩ := torusSurjective ⟨fun tx => (H tx).1, H.continuous.fst⟩
    (fun x => congrArg Prod.fst (hH x)) p
  obtain ⟨y, hy⟩ := torusSurjective ⟨fun tx => (H tx).2, H.continuous.snd⟩
    (fun x => congrArg Prod.snd (hH x)) p
  exact ⟨⟨x, (H (1, x)).2, Prod.ext hx rfl⟩, ⟨y, (H (1, y)).1, Prod.ext rfl hy⟩⟩
