import OMAStatements.S_mo_141030_c2
open Polynomial
open scoped PowerSeries
universe u
namespace OMA.P_mo_141030_c2

/-- Hensel in the form used here. -/
lemma root_of_near {B : Type*} [CommRing B] (I : Ideal B) [IsAdicComplete I B] (g : B[X])
    (h0 : g.eval 0 ∈ I) (h1 : g.derivative.eval 0 - 1 ∈ I) : ∃ y ∈ I, g.eval y = 0 := by
  have hder : ∀ z ∈ I, 1 - g.derivative.eval z ∈ I := by
    intro z hz
    obtain ⟨c, hc⟩ := g.derivative.evalSubFactor z 0
    have : 1 - g.derivative.eval z = -(g.derivative.eval 0 - 1) - c * z := by
      linear_combination -hc
    rw [this]
    exact I.sub_mem (I.neg_mem h1) (I.mul_mem_left _ hz)
  have hval : ∀ z ∈ I, g.eval z ∈ I := by
    intro z hz
    obtain ⟨c, hc⟩ := g.evalSubFactor z 0
    have : g.eval z = g.eval 0 + c * z := by linear_combination hc
    rw [this]
    exact I.add_mem h0 (I.mul_mem_left _ hz)
  let x : ℕ → B := fun n => Nat.rec 0 (fun _ y => y - g.eval y) n
  have xs : ∀ n, x (n + 1) = x n - g.eval (x n) := fun n => rfl
  have hx : ∀ n, x n ∈ I := by
    intro n
    induction n with
    | zero => exact I.zero_mem
    | succ n ih => rw [xs]; exact I.sub_mem ih (hval _ ih)
  have hg : ∀ n, g.eval (x n) ∈ I ^ (n + 1) := by
    intro n
    induction n with
    | zero => simpa using hval _ (hx 0)
    | succ n ih =>
      obtain ⟨c, hc⟩ := g.binomExpansion (x n) (-g.eval (x n))
      have : g.eval (x (n + 1)) =
          (1 - g.derivative.eval (x n) + c * g.eval (x n)) * g.eval (x n) := by
        rw [xs, sub_eq_add_neg, hc]; ring
      rw [this, pow_succ' I (n + 1)]
      exact Ideal.mul_mem_mul
        (I.add_mem (hder _ (hx n)) (I.mul_mem_left _ (hval _ (hx n)))) ih
  have hc : ∀ {m n : ℕ}, m ≤ n → x m ≡ x n [SMOD (I ^ m • ⊤ : Submodule B B)] := by
    intro m n hmn
    induction n, hmn using Nat.le_induction with
    | base => rfl
    | succ n hmn ih =>
      refine ih.trans ?_
      rw [SModEq.sub_mem, xs]
      simp only [smul_eq_mul, Ideal.mul_top, sub_sub_cancel]
      exact Ideal.pow_le_pow_right (by omega) (hg n)
  obtain ⟨L, hL⟩ := IsPrecomplete.prec' (I := I) x hc
  have hL' : ∀ n, x n - L ∈ I ^ n := by
    intro n
    have := hL n
    rw [SModEq.sub_mem] at this
    simpa using this
  refine ⟨L, ?_, ?_⟩
  · have := I.sub_mem (hx 1) (by simpa using hL' 1)
    simpa using this
  · refine IsHausdorff.haus' (I := I) _ fun n => ?_
    rw [SModEq.zero]
    simp only [smul_eq_mul, Ideal.mul_top]
    obtain ⟨c, hc⟩ := g.evalSubFactor (x n) L
    have : g.eval L = g.eval (x n) - c * (x n - L) := by linear_combination -hc
    rw [this]
    exact Ideal.sub_mem _ (Ideal.pow_le_pow_right (by omega) (hg n)) (Ideal.mul_mem_left _ _ (hL' n))

lemma complete_of_finite {A B : Type u} [CommRing A] [IsNoetherianRing A] [CommRing B] [Algebra A B]
    [Module.Finite A B] (I : Ideal A) [IsAdicComplete I A] :
    IsAdicComplete (I.map (algebraMap A B)) B := by
  rw [IsAdicComplete.map_algebraMap_iff, ← AdicCompletion.of_bijective_iff]
  have h1 := AdicCompletion.ofTensorProduct_bijective_of_finite_of_isNoetherian I B
  let e := TensorProduct.congr (AdicCompletion.ofLinearEquiv I A) (LinearEquiv.refl A B)
  have h2 : (AdicCompletion.of I B : B → _) =
      AdicCompletion.ofTensorProduct I B ∘ e ∘ (TensorProduct.lid A B).symm := by
    funext b
    simp only [Function.comp, TensorProduct.lid_symm_apply, e, TensorProduct.congr_tmul,
      LinearEquiv.refl_apply, AdicCompletion.ofTensorProduct_tmul, AdicCompletion.ofLinearEquiv_apply]
    exact (one_smul (AdicCompletion I A) _).symm
  rw [h2]
  exact h1.comp (e.bijective.comp (LinearEquiv.bijective _))

/-- Root of `q` in `B`, close to the root `t` of `p`. -/
lemma root_close {B : Type*} [CommRing B] (I : Ideal B) [IsAdicComplete I B] (q : B[X])
    (t b δ c c' : B) (hc : c ∈ I) (hc' : c' ∈ I) (h0 : q.eval t = δ ^ 2 * c)
    (h1 : q.derivative.eval t * b = δ + δ ^ 2 * c') : ∃ s, s - t ∈ I ∧ q.eval s = 0 := by
  obtain ⟨G, hG⟩ := (q.map (C : B →+* B[X])).binomExpansion (C t) (C (b * δ) * X)
  let g : B[X] := C c + C (1 + δ * c') * X + G * C (b ^ 2) * X ^ 2
  have key : ∀ y, q.eval (t + b * δ * y) = δ ^ 2 * g.eval y := by
    intro y
    have := congrArg (eval y) hG
    simp only [derivative_map, eval_map, eval_add, eval_mul, eval_pow, eval_C, eval_X, eval₂_at_apply] at this
    have e : eval y (eval₂ C (C t + C (b * δ) * X) q) = q.eval (t + b * δ * y) := by
      rw [← coe_evalRingHom, Polynomial.hom_eval₂]
      have : (evalRingHom y).comp (C : B →+* B[X]) = RingHom.id B := by ext; simp
      rw [this]; simp [eval₂_id]
    rw [e, h0] at this
    rw [this]
    simp only [g, eval_add, eval_mul, eval_pow, eval_C, eval_X]
    linear_combination (δ * y) * h1
  obtain ⟨y, hy, hy'⟩ := root_of_near I g (by simpa [g] using hc) (by
    simpa [g] using I.mul_mem_left _ hc')
  refine ⟨t + b * δ * y, ?_, by rw [key, hy', mul_zero]⟩
  rw [add_sub_cancel_left]
  exact I.mul_mem_left _ hy

theorem monic_case {A : Type u} [CommRing A] [IsNoetherianRing A] (ϖ : A)
    [IsAdicComplete (Ideal.span {ϖ}) A] (p q a b h : A[X]) (δ : A) (hp : p.Monic) (hq : q.Monic)
    (hdeg : q.natDegree = p.natDegree) (hab : p * a + p.derivative * b = C δ)
    (hqp : q - p = C (δ ^ 2 * ϖ) * h) : Nonempty (AdjoinRoot p ≃ₐ[A] AdjoinRoot q) := by
  have : Module.Finite A (AdjoinRoot p) := hp.finite_adjoinRoot
  have : Module.Finite A (AdjoinRoot q) := hq.finite_adjoinRoot
  set I := Ideal.span {ϖ}
  set J := I.map (algebraMap A (AdjoinRoot p)) with hJ
  have : IsAdicComplete J (AdjoinRoot p) := complete_of_finite I
  have hϖ : algebraMap A (AdjoinRoot p) ϖ ∈ J :=
    Ideal.mem_map_of_mem _ (Ideal.mem_span_singleton_self _)
  set t := AdjoinRoot.root p
  have hpt : aeval t p = 0 := by simp [t]
  obtain rfl : q = p + C (δ ^ 2 * ϖ) * h := by linear_combination hqp
  set q := p + C (δ ^ 2 * ϖ) * h with hqdef
  obtain ⟨s, hs, hs0⟩ := root_close J (q.map (algebraMap A (AdjoinRoot p))) t (aeval t b)
    (algebraMap A _ δ) (algebraMap A _ ϖ * aeval t h) (algebraMap A _ ϖ * aeval t (derivative h * b))
    (J.mul_mem_right _ hϖ) (J.mul_mem_right _ hϖ)
    (by simp only [eval_map_algebraMap, hqdef, map_add, map_mul, hpt, aeval_C, map_pow]; ring)
    (by
      have := congrArg (aeval t) hab
      simp only [map_add, map_mul, hpt, aeval_C] at this
      rw [derivative_map, eval_map_algebraMap, hqdef, derivative_add, derivative_C_mul]
      simp only [map_add, map_mul, aeval_C, map_pow]
      linear_combination this)
  rw [eval_map_algebraMap] at hs0
  let φ : AdjoinRoot q →ₐ[A] AdjoinRoot p := AdjoinRoot.liftAlgHom q (Algebra.ofId A _) s hs0
  have hφ : ∀ f : A[X], φ (AdjoinRoot.mk q f) = aeval s f := fun f => by
    simp [φ, AdjoinRoot.liftAlgHom, aeval_def]
  have hsurj : Function.Surjective φ := by
    have : (⊤ : Submodule A (AdjoinRoot p)) ≤ LinearMap.range φ.toLinearMap := by
      refine Submodule.le_of_le_smul_of_le_jacobson_bot (I := I) Module.Finite.fg_top
        (IsAdicComplete.le_jacobson_bot I) ?_
      intro x _
      obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective x
      obtain ⟨c, hc⟩ := (f.map (algebraMap A (AdjoinRoot p))).evalSubFactor s t
      simp only [eval_map_algebraMap] at hc
      have e : AdjoinRoot.mk p f = aeval s f + -(c * (s - t)) := by
        rw [← hc, AdjoinRoot.aeval_eq]; ring
      rw [e]
      refine Submodule.add_mem_sup ⟨AdjoinRoot.mk q f, hφ f⟩ ?_
      rw [Ideal.smul_top_eq_map]
      exact J.neg_mem (J.mul_mem_left _ hs)
    exact fun x => this trivial
  let e : AdjoinRoot p ≃ₗ[A] AdjoinRoot q :=
    (AdjoinRoot.powerBasis' hp).basis.equiv (AdjoinRoot.powerBasis' hq).basis
      (finCongr (by simp [hdeg]))
  have hb := OrzechProperty.bijective_of_surjective_of_injective e.symm.toLinearMap φ.toLinearMap
    e.symm.injective hsurj
  exact ⟨(AlgEquiv.ofBijective φ hb).symm⟩

theorem unit_case {A : Type u} [CommRing A] [IsNoetherianRing A] (ϖ : A)
    [IsAdicComplete (Ideal.span {ϖ}) A] (p q : A[X]) (hp : IsUnit p.leadingCoeff)
    (hdeg : q.natDegree = p.natDegree) (hqp : C (p.discr ^ 2 * ϖ) ∣ q - p) :
    Nonempty (AdjoinRoot p ≃ₐ[A] AdjoinRoot q) := by
  obtain ⟨h, hh⟩ := hqp
  set n := p.natDegree with hn
  obtain ⟨u, hu⟩ := hp
  -- the leading coefficient of `q`
  have hlc : q.leadingCoeff = u + p.discr ^ 2 * ϖ * h.coeff n := by
    have := congrArg (fun f => f.coeff n) hh
    simp only [coeff_sub, coeff_C_mul] at this
    rw [leadingCoeff, hdeg, hu, leadingCoeff, ← hn]
    linear_combination this
  have hv : IsUnit q.leadingCoeff := by
    have hj : ϖ * (p.discr ^ 2 * h.coeff n * ↑u⁻¹) ∈ (⊥ : Ideal A).jacobson :=
      Ideal.mul_mem_right _ _
        (IsAdicComplete.le_jacobson_bot (Ideal.span {ϖ}) (Ideal.mem_span_singleton_self ϖ))
    have h1 := Ideal.mem_jacobson_bot.1 hj 1
    have : q.leadingCoeff = u * (ϖ * (p.discr ^ 2 * h.coeff n * ↑u⁻¹) * 1 + 1) := by
      rw [hlc]
      linear_combination (-(p.discr ^ 2 * ϖ * h.coeff n)) * u.mul_inv
    rw [this]
    exact u.isUnit.mul h1
  obtain ⟨v, hv⟩ := hv
  by_cases hn0 : n = 0
  · have h1 : IsUnit p := by
      rw [eq_C_of_natDegree_eq_zero (p := p) (hn.symm.trans hn0)]
      refine IsUnit.map C ?_
      have : p.coeff 0 = u := by rw [hu, leadingCoeff, ← hn, hn0]
      rw [this]; exact u.isUnit
    have h2 : IsUnit q := by
      rw [eq_C_of_natDegree_eq_zero (p := q) (hdeg.trans hn0)]
      refine IsUnit.map C ?_
      have : q.coeff 0 = v := by rw [hv, leadingCoeff, hdeg, hn0]
      rw [this]; exact v.isUnit
    have s1 : Subsingleton (AdjoinRoot p) :=
      Ideal.Quotient.subsingleton_iff.2 (Ideal.span_singleton_eq_top.2 h1)
    have s2 : Subsingleton (AdjoinRoot q) :=
      Ideal.Quotient.subsingleton_iff.2 (Ideal.span_singleton_eq_top.2 h2)
    exact ⟨AlgEquiv.ofBijective
      ({ toFun := fun _ => 0, map_one' := Subsingleton.elim _ _,
         map_mul' := fun _ _ => Subsingleton.elim _ _, map_zero' := rfl,
         map_add' := fun _ _ => Subsingleton.elim _ _,
         commutes' := fun _ => Subsingleton.elim _ _ } : AdjoinRoot p →ₐ[A] AdjoinRoot q)
      ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩⟩
  -- Bezout for the discriminant
  obtain ⟨a, b, -, -, hab⟩ := exists_mul_add_mul_eq_C_resultant p p.derivative
    (m := n) (n := n - 1) le_rfl (natDegree_derivative_le p) (Or.inl hn0)
  rw [resultant_deriv (natDegree_pos_iff_degree_pos.1 (Nat.pos_of_ne_zero hn0)), ← hu] at hab
  set ε : A := (-1) ^ (p.natDegree * (p.natDegree - 1) / 2) with hε
  have hε2 : ε * ε = 1 := by rw [hε, ← mul_pow]; simp
  have cu : (C (u : A) : A[X]) * C (↑u⁻¹ : A) = 1 := by rw [← C_mul, u.mul_inv, C_1]
  have cv : (C (v : A) : A[X]) * C (↑v⁻¹ : A) = 1 := by rw [← C_mul, v.mul_inv, C_1]
  have ce : (C ε : A[X]) * C ε = 1 := by rw [← C_mul, hε2, C_1]
  have mp : (C (↑u⁻¹ : A) * p).Monic := by
    rw [Monic, leadingCoeff_C_mul_of_isUnit u⁻¹.isUnit, ← hu, u.inv_mul]
  have mq : (C (↑v⁻¹ : A) * q).Monic := by
    rw [Monic, leadingCoeff_C_mul_of_isUnit v⁻¹.isUnit, ← hv, v.inv_mul]
  have hvu : (C (v : A) : A[X]) - C (u : A) = C (p.discr ^ 2 * ϖ) * C (h.coeff n) := by
    rw [← C_sub, ← C_mul, hv, hlc]; congr 1; ring
  obtain ⟨e⟩ := monic_case ϖ (C (↑u⁻¹ : A) * p) (C (↑v⁻¹ : A) * q) (C ε * a) (C ε * b)
    (C (↑v⁻¹ : A) * h - C (↑v⁻¹ : A) * C (↑u⁻¹ : A) * C (h.coeff n) * p) p.discr mp mq
    (by rw [natDegree_C_mul_of_isUnit v⁻¹.isUnit, natDegree_C_mul_of_isUnit u⁻¹.isUnit, hdeg])
    (by
      rw [derivative_C_mul]
      simp only [map_mul] at hab
      linear_combination (C (↑u⁻¹ : A) * C ε) * hab + (C ε * C ε * C p.discr) * cu + C p.discr * ce)
    (by
      linear_combination C (↑v⁻¹ : A) * hh - (C (↑v⁻¹ : A) * C (↑u⁻¹ : A) * p) * hvu
        + (C (↑u⁻¹ : A) * p) * cv - (C (↑v⁻¹ : A) * p) * cu)
  have ap : Ideal.span {C (↑u⁻¹ : A) * p} = Ideal.span {p} :=
    Ideal.span_singleton_mul_left_unit (u⁻¹.isUnit.map C) p
  have aq : Ideal.span {C (↑v⁻¹ : A) * q} = Ideal.span {q} :=
    Ideal.span_singleton_mul_left_unit (v⁻¹.isUnit.map C) q
  exact ⟨((Ideal.quotientEquivAlgOfEq A ap).symm.trans e).trans (Ideal.quotientEquivAlgOfEq A aq)⟩

theorem artinian : OMA.S_mo_141030_c2.ArtinianClaim.{u} := by
  intro R _ _ p q hp hdeg hqp
  exact unit_case PowerSeries.X p q hp hdeg hqp

theorem field : OMA.S_mo_141030_c2.FieldClaim.{u} := by
  intro k _ _ p q d hp hdeg hd hqp
  refine unit_case PowerSeries.X p q hp hdeg (dvd_trans (map_dvd C ?_) hqp)
  have h0 : p.discr ≠ 0 := by
    intro h; rw [h, PowerSeries.order_zero] at hd; exact ENat.top_ne_natCast d hd
  have h1 : p.discr ∣ PowerSeries.X ^ d := by
    obtain ⟨w, hw⟩ : (PowerSeries.X : k⟦X⟧) ^ d ∣ p.discr :=
      PowerSeries.X_pow_dvd_iff.2 fun m hm => PowerSeries.coeff_of_lt_order m (by
        rw [hd]; exact_mod_cast hm)
    have hw' : IsUnit w := by
      rw [PowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero]
      have := (PowerSeries.order_eq_nat.1 hd).1
      rwa [hw, PowerSeries.coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self,
        PowerSeries.coeff_zero_eq_constantCoeff_apply] at this
    obtain ⟨w, rfl⟩ := hw'
    exact ⟨↑w⁻¹, by rw [hw, mul_assoc, w.mul_inv, mul_one]⟩
  rw [pow_succ _ (2 * d), mul_comm 2 d, pow_mul]
  exact mul_dvd_mul_right (pow_dvd_pow_of_dvd h1 2) _

end OMA.P_mo_141030_c2

theorem OMA.solution : type_of% @OMA.S_mo_141030_c2.main :=
  ⟨OMA.P_mo_141030_c2.field, OMA.P_mo_141030_c2.artinian⟩
