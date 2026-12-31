import OMAStatements.S_mo_309609_c2

namespace OMA.P_mo_309609_c2

open PowerSeries OMA.S_mo_309609_c2

variable {k : Type} [Field k]

theorem hs {S : k⟦X⟧} (h : constantCoeff S = 0) : HasSubst S := HasSubst.of_constantCoeff_zero' h

/-- splitting off the constant term -/
theorem split (p : k⟦X⟧) : ∃ q : k⟦X⟧, p = C (constantCoeff p) + X * q ∧ constantCoeff q = coeff 1 p := by
  refine ⟨PowerSeries.mk fun n => coeff (n + 1) p, ?_, ?_⟩
  · rw [add_comm]; exact eq_X_mul_shift_add_const p
  · rw [← coeff_zero_eq_constantCoeff_apply, coeff_mk]

theorem subst_split {S : k⟦X⟧} (h : constantCoeff S = 0) (r : k) (q : k⟦X⟧) :
    (C r + X * q).subst S = C r + S * q.subst S := by
  rw [subst_add (hs h), subst_mul (hs h), subst_X (hs h)]
  congr 1
  exact subst_C _

theorem const_subst {S : k⟦X⟧} (h : constantCoeff S = 0) (p : k⟦X⟧) :
    constantCoeff (p.subst S) = constantCoeff p := by
  obtain ⟨q, hq, -⟩ := split p
  rw [hq, subst_split h]
  simp [h]

theorem dvd_all {p : k⟦X⟧} (h : ∀ n, X ^ n ∣ p) : p = 0 := by
  ext n
  simpa using (X_pow_dvd_iff.1 (h (n + 1))) n (Nat.lt_succ_self n)

theorem diff1 {S T : k⟦X⟧} (hS : constantCoeff S = 0) (hT : constantCoeff T = 0) (m : ℕ)
    (h : X ^ m ∣ S - T) (j : ℕ) (hj : j ≤ m) (p : k⟦X⟧) : X ^ j ∣ p.subst S - p.subst T := by
  induction j generalizing p with
  | zero => simp
  | succ j ih =>
    obtain ⟨q, hq, -⟩ := split p
    rw [hq, subst_split hS, subst_split hT]
    have h1 : X ^ (j + 1) ∣ (S - T) * q.subst S :=
      Dvd.dvd.mul_right ((pow_dvd_pow _ hj).trans h) _
    have h2 : X ^ (j + 1) ∣ T * (q.subst S - q.subst T) := by
      rw [pow_succ']
      exact mul_dvd_mul (X_dvd_iff.2 hT) (ih (by omega) q)
    have := dvd_add h1 h2
    convert this using 1
    ring

theorem diff2 {S T : k⟦X⟧} (hS : constantCoeff S = 0) (hT : constantCoeff T = 0) (m : ℕ)
    (h : X ^ m ∣ S - T) (p : k⟦X⟧) :
    X ^ (m + 1) ∣ p.subst S - p.subst T - C (coeff 1 p) * (S - T) := by
  obtain ⟨q, hq, hq0⟩ := split p
  rw [← hq0]
  have h1 : X ^ (m + 1) ∣ (S - T) * (q.subst S - C (constantCoeff q)) := by
    rw [pow_succ]
    refine mul_dvd_mul h (X_dvd_iff.2 ?_)
    simp [const_subst hS]
  have h2 : X ^ (m + 1) ∣ T * (q.subst S - q.subst T) := by
    rw [pow_succ']
    exact mul_dvd_mul (X_dvd_iff.2 hT) (diff1 hS hT m h m le_rfl q)
  have := dvd_add h1 h2
  convert this using 1
  rw [hq, subst_split hS, subst_split hT]
  ring

theorem lhs_diff (a b : k⟦X⟧) (c : k) {S T : k⟦X⟧} (hS : constantCoeff S = 0)
    (hT : constantCoeff T = 0) (m : ℕ) (h : X ^ m ∣ S - T) :
    X ^ (m + 1) ∣ lhs a b c S - lhs a b c T - C (slopeAt a b c) * (S - T) := by
  have h1 := Dvd.dvd.mul_right (diff2 hS hT m h a) (C c + X)
  have h2 := diff2 hS hT m h b
  have h3 : X ^ (m + 1) ∣ C (coeff 1 a) * ((S - T) * X) := by
    rw [pow_succ]
    exact Dvd.dvd.mul_left (mul_dvd_mul h dvd_rfl) _
  have := dvd_add (dvd_add h1 h2) h3
  convert this using 1
  simp only [lhs, slopeAt, map_add, map_mul]
  ring

theorem lhs_const {a b : k⟦X⟧} {c : k} (h : EisensteinAt a b c) {S : k⟦X⟧}
    (hS : constantCoeff S = 0) : constantCoeff (lhs a b c S) = 0 := by
  have := h.1
  simp [lhs, const_subst hS, this]

theorem step_const {a b : k⟦X⟧} {c : k} (h : EisensteinAt a b c) {S : k⟦X⟧}
    (hS : constantCoeff S = 0) : constantCoeff (step a b c S) = 0 := by
  simp [step, hS, lhs_const h hS]

theorem step_diff {a b : k⟦X⟧} {c : k} (h : EisensteinAt a b c) {S T : k⟦X⟧}
    (hS : constantCoeff S = 0) (hT : constantCoeff T = 0) (m : ℕ) (hm : X ^ m ∣ S - T) :
    X ^ (m + 1) ∣ step a b c S - step a b c T := by
  have h1 := Dvd.dvd.mul_left (lhs_diff a b c hS hT m hm) (-C (slopeAt a b c)⁻¹)
  convert h1 using 1
  have h2 : C (slopeAt a b c)⁻¹ * C (slopeAt a b c) = (1 : k⟦X⟧) := by
    rw [← map_mul, inv_mul_cancel₀ h.2.2, map_one]
  simp only [step]
  linear_combination (S - T) * (-h2)

theorem uniq {a b : k⟦X⟧} {c : k} (h : EisensteinAt a b c) {S T : k⟦X⟧}
    (hS : constantCoeff S = 0) (hT : constantCoeff T = 0) (h1 : lhs a b c S = 0)
    (h2 : lhs a b c T = 0) : S = T := by
  refine sub_eq_zero.1 (dvd_all fun n => ?_)
  induction n with
  | zero => simp
  | succ n ih =>
    have := step_diff h hS hT n ih
    simpa [step, h1, h2] using this

theorem iter_const {a b : k⟦X⟧} {c : k} (h : EisensteinAt a b c) (n : ℕ) :
    constantCoeff ((step a b c)^[n] 0) = 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply']; exact step_const h ih

theorem iter_diff {a b : k⟦X⟧} {c : k} (h : EisensteinAt a b c) (n : ℕ) :
    X ^ (n + 1) ∣ (step a b c)^[n + 1] 0 - (step a b c)^[n] 0 := by
  induction n with
  | zero =>
    have := iter_const h 1
    simpa [X_dvd_iff] using this
  | succ n ih =>
    rw [Function.iterate_succ_apply' _ (n + 1), Function.iterate_succ_apply' _ n]
    rw [Function.iterate_succ_apply' _ n] at ih
    have h1 := iter_const h (n + 1)
    rw [Function.iterate_succ_apply' _ n] at h1
    exact step_diff h h1 (iter_const h n) _ ih

theorem image_diff {a b : k⟦X⟧} {c : k} (h : EisensteinAt a b c) (n : ℕ) :
    X ^ (n + 1) ∣ imageOfT a b c - (step a b c)^[n] 0 := by
  rw [X_pow_dvd_iff]
  intro m hm
  have key : ∀ d, coeff m ((step a b c)^[m + d] 0) = coeff m ((step a b c)^[m] 0) := by
    intro d
    induction d with
    | zero => rfl
    | succ d ih =>
      have := X_pow_dvd_iff.1 (iter_diff h (m + d)) m (by omega)
      rw [map_sub, sub_eq_zero] at this
      rw [← ih, ← this]; rfl
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt_succ hm)
  rw [map_sub, key d, imageOfT, coeff_mk, sub_self]

theorem image_const {a b : k⟦X⟧} {c : k} (h : EisensteinAt a b c) :
    constantCoeff (imageOfT a b c) = 0 := by
  have := image_diff h 0
  simpa [X_dvd_iff] using this

theorem image_lhs {a b : k⟦X⟧} {c : k} (h : EisensteinAt a b c) :
    lhs a b c (imageOfT a b c) = 0 := by
  have h1 : C (slopeAt a b c)⁻¹ * lhs a b c (imageOfT a b c) = 0 := by
    refine dvd_all fun n => ?_
    have h2 := step_diff h (image_const h) (iter_const h n) _ (image_diff h n)
    have h3 := image_diff h (n + 1)
    rw [Function.iterate_succ_apply'] at h3
    have h4 := dvd_sub ((pow_dvd_pow X (by omega : n ≤ n + 1 + 1)).trans h3)
      ((pow_dvd_pow X (by omega : n ≤ n + 1 + 1)).trans h2)
    convert h4 using 1
    simp only [step]
    ring
  rcases mul_eq_zero.1 h1 with h2 | h2
  · exact absurd ((map_eq_zero_iff C (C_injective)).1 h2) (inv_ne_zero h.2.2)
  · exact h2

/-- `T` is `X²` times a unit -/
theorem image_order {a b : k⟦X⟧} {c : k} (h : EisensteinAt a b c) {T : k⟦X⟧}
    (hT : constantCoeff T = 0) (h0 : lhs a b c T = 0) :
    ∃ V W : k⟦X⟧, T = X ^ 2 * V ∧ V * W = 1 := by
  obtain ⟨p, hp, hp0⟩ := split a
  obtain ⟨q, hq, hq0⟩ := split b
  set W := p.subst T * (C c + X) + q.subst T with hW
  have hW0 : constantCoeff W ≠ 0 := by
    have := h.2.2
    simpa [hW, const_subst hT, hp0, hq0, slopeAt] using this
  have h1 : T * W = - X ^ 2 := by
    have e1 : a.subst T = C (constantCoeff a) + T * p.subst T := by
      conv_lhs => rw [hp]
      exact subst_split hT _ _
    have e2 : b.subst T = C (constantCoeff b) + T * q.subst T := by
      conv_lhs => rw [hq]
      exact subst_split hT _ _
    have e3 := congrArg (C : k → k⟦X⟧) h.1
    have e4 := congrArg (C : k → k⟦X⟧) h.2.1
    simp only [map_add, map_mul, map_pow, map_zero, map_ofNat] at e3 e4
    rw [lhs, e1, e2] at h0
    linear_combination h0 - e3 - X * e4
  have h2 : W * W⁻¹ = 1 := PowerSeries.mul_inv_cancel _ hW0
  refine ⟨-W⁻¹, -W, ?_, by linear_combination h2⟩
  linear_combination W⁻¹ * h1 - T * h2

theorem inj {T V W : k⟦X⟧} (hT : constantCoeff T = 0) (hV : T = X ^ 2 * V) (hW : V * W = 1)
    (n : ℕ) : ∀ p q : k⟦X⟧, p.subst T + q.subst T * X = 0 → X ^ n ∣ p ∧ X ^ n ∣ q := by
  have hT0 : T ≠ 0 := by
    rintro rfl
    have hV0 : V ≠ 0 := by rintro rfl; simp at hW
    exact mul_ne_zero (pow_ne_zero 2 X_ne_zero) hV0 hV.symm
  induction n with
  | zero => simp
  | succ n ih =>
    intro p q h
    obtain ⟨p', hp, -⟩ := split p
    obtain ⟨q', hq, -⟩ := split q
    have h1 : constantCoeff p = 0 := by
      have := congrArg constantCoeff h
      simpa [const_subst hT] using this
    rw [h1] at hp
    have e1 : p.subst T = T * p'.subst T := by
      rw [hp, subst_split hT]; simp
    have h2 : constantCoeff q = 0 := by
      have h3 : X * (X * (V * p'.subst T) + q.subst T) = 0 := by
        rw [← h, e1]
        linear_combination (-(p'.subst T)) * hV
      have h4 := (mul_eq_zero.1 h3).resolve_left X_ne_zero
      have := congrArg constantCoeff h4
      simpa [const_subst hT] using this
    rw [h2] at hq
    have e2 : q.subst T = T * q'.subst T := by
      rw [hq, subst_split hT]; simp
    have h5 : T * (p'.subst T + q'.subst T * X) = 0 := by
      rw [← h, e1, e2]; ring
    obtain ⟨i1, i2⟩ := ih p' q' ((mul_eq_zero.1 h5).resolve_left hT0)
    rw [hp, hq, map_zero, zero_add, zero_add, pow_succ']
    exact ⟨mul_dvd_mul_left _ i1, mul_dvd_mul_left _ i2⟩

theorem surj {T V W : k⟦X⟧} (hT : constantCoeff T = 0) (hV : T = X ^ 2 * V) (hW : V * W = 1)
    (w : k⟦X⟧) : ∃ p q : k⟦X⟧, p.subst T + q.subst T * X = w := by
  have hstep : ∀ w : k⟦X⟧, ∃ w' : k⟦X⟧, w = C (constantCoeff w) + C (coeff 1 w) * X + T * w' := by
    intro w
    obtain ⟨w1, h1, h1'⟩ := split w
    obtain ⟨w2, h2, -⟩ := split w1
    refine ⟨W * w2, ?_⟩
    rw [h1'] at h2
    linear_combination h1 + X * h2 - W * w2 * hV - X ^ 2 * w2 * hW
  choose nxt hn using hstep
  let s : ℕ → k⟦X⟧ := fun n => nxt^[n] w
  have hs1 : ∀ n, s (n + 1) = nxt (s n) := fun n => Function.iterate_succ_apply' _ _ _
  let P : ℕ → k⟦X⟧ := fun n => PowerSeries.mk fun i => constantCoeff (s (n + i))
  let Q : ℕ → k⟦X⟧ := fun n => PowerSeries.mk fun i => coeff 1 (s (n + i))
  have hP : ∀ n, P n = C (constantCoeff (s n)) + X * P (n + 1) := by
    intro n
    ext i
    cases i with
    | zero => simp [P]
    | succ i => simp [P, coeff_succ_X_mul, add_assoc, add_comm 1 i]
  have hQ : ∀ n, Q n = C (coeff 1 (s n)) + X * Q (n + 1) := by
    intro n
    ext i
    cases i with
    | zero => simp [Q]
    | succ i => simp [Q, coeff_succ_X_mul, add_assoc, add_comm 1 i]
  have hG : ∀ n, s n - ((P n).subst T + (Q n).subst T * X) =
      T * (s (n + 1) - ((P (n + 1)).subst T + (Q (n + 1)).subst T * X)) := by
    intro n
    rw [hP n, hQ n, subst_split hT, subst_split hT, hs1]
    linear_combination hn (s n)
  have hall : ∀ m n, X ^ m ∣ s n - ((P n).subst T + (Q n).subst T * X) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      intro n
      rw [hG n, pow_succ']
      exact mul_dvd_mul (X_dvd_iff.2 hT) (ih (n + 1))
  exact ⟨P 0, Q 0, (sub_eq_zero.1 (dvd_all fun m => hall m 0)).symm⟩

theorem quad_monic (a b : k⟦X⟧) : (quad a b).Monic := by
  unfold quad; monicity!

theorem quad_natDegree (a b : k⟦X⟧) : (quad a b).natDegree = 2 := by
  unfold quad; compute_degree!

theorem root_eq (a b : k⟦X⟧) :
    AdjoinRoot.root (quad a b) ^ 2 + AdjoinRoot.of (quad a b) a * AdjoinRoot.root (quad a b) +
      AdjoinRoot.of (quad a b) b = 0 := by
  have h1 : AdjoinRoot.mk (quad a b) (quad a b) = 0 := AdjoinRoot.mk_self
  have h2 : AdjoinRoot.mk (quad a b) (Polynomial.X ^ 2 + Polynomial.C a * Polynomial.X +
    Polynomial.C b) = 0 := h1
  simpa only [map_add, map_mul, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C] using h2

theorem rep (a b : k⟦X⟧) (z : AdjoinRoot (quad a b)) : ∃ p q : k⟦X⟧,
    z = AdjoinRoot.of (quad a b) p + AdjoinRoot.of (quad a b) q * AdjoinRoot.root (quad a b) := by
  obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective z
  have h1 : AdjoinRoot.mk (quad a b) g = AdjoinRoot.mk (quad a b) (g %ₘ quad a b) := by
    rw [AdjoinRoot.mk_eq_mk]
    exact ⟨g /ₘ quad a b, by linear_combination -(Polynomial.modByMonic_add_div g (quad a b))⟩
  have h2 : (g %ₘ quad a b).natDegree ≤ 1 := by
    have := Polynomial.natDegree_modByMonic_lt g (quad_monic a b) (by
      intro h; have := quad_natDegree a b; rw [h] at this; simp at this)
    rw [quad_natDegree] at this
    omega
  obtain ⟨q, p, h3⟩ := Polynomial.exists_eq_X_add_C_of_natDegree_le_one h2
  refine ⟨p, q, ?_⟩
  rw [h1, h3]
  simp [add_comm]

theorem indep (a b : k⟦X⟧) (p q : k⟦X⟧) (h : AdjoinRoot.of (quad a b) p +
    AdjoinRoot.of (quad a b) q * AdjoinRoot.root (quad a b) = 0) : p = 0 ∧ q = 0 := by
  have h1 : AdjoinRoot.mk (quad a b) (Polynomial.C q * Polynomial.X + Polynomial.C p) = 0 := by
    rw [← h]; simp [add_comm]
  rw [AdjoinRoot.mk_eq_zero] at h1
  have h2 : Polynomial.C q * Polynomial.X + Polynomial.C p = 0 := by
    refine Polynomial.eq_zero_of_dvd_of_degree_lt h1 ?_
    refine lt_of_le_of_lt (Polynomial.degree_linear_le) ?_
    rw [Polynomial.degree_eq_natDegree (quad_monic a b).ne_zero, quad_natDegree]
    norm_num
  constructor
  · simpa using congrArg (fun r => Polynomial.coeff r 0) h2
  · simpa using congrArg (fun r => Polynomial.coeff r 1) h2

theorem alg_of (a b : k⟦X⟧) (r : k) :
    algebraMap k (AdjoinRoot (quad a b)) r = AdjoinRoot.of (quad a b) (C r) := rfl

theorem forward {a b : k⟦X⟧} {c : k} (h : EisensteinAt a b c) {T : k⟦X⟧}
    (hT : constantCoeff T = 0) (h0 : lhs a b c T = 0) :
    ∃ e : AdjoinRoot (quad a b) ≃ₐ[k] k⟦X⟧,
        e (AdjoinRoot.root (quad a b)) = C c + X ∧
        ∀ g : k⟦X⟧, e (AdjoinRoot.of (quad a b) g) = g.subst T := by
  let φ : k⟦X⟧ →+* k⟦X⟧ := (substAlgHom (R := k) (hs hT)).toRingHom
  have hφ : ∀ g, φ g = g.subst T := fun g => congrFun (coe_substAlgHom (hs hT)) g
  have hev : (quad a b).eval₂ φ (C c + X) = 0 := by
    rw [← h0]
    simp [quad, lhs, hφ]
  let ψ : AdjoinRoot (quad a b) →+* k⟦X⟧ := AdjoinRoot.lift φ (C c + X) hev
  have hr : ψ (AdjoinRoot.root (quad a b)) = C c + X := AdjoinRoot.lift_root hev
  have ho : ∀ g, ψ (AdjoinRoot.of (quad a b) g) = g.subst T := fun g =>
    (AdjoinRoot.lift_of hev).trans (hφ g)
  let ψ' : AdjoinRoot (quad a b) →ₐ[k] k⟦X⟧ :=
    { ψ with
      commutes' := fun r => by
        change ψ (algebraMap k _ r) = _
        rw [alg_of, ho]
        exact subst_C _ }
  obtain ⟨V, W, hV, hW⟩ := image_order h hT h0
  have hbij : Function.Bijective ψ' := by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro z hz
      change ψ z = 0 at hz
      obtain ⟨p, q, rfl⟩ := rep a b z
      rw [map_add, map_mul, ho, ho, hr] at hz
      have h1 : (p + C c * q).subst T + q.subst T * X = 0 := by
        rw [subst_add (hs hT), subst_mul (hs hT)]
        have : (C c : k⟦X⟧).subst T = C c := subst_C _
        rw [this, ← hz]; ring
      have h2 := fun n => inj hT hV hW n _ _ h1
      have hq : q = 0 := dvd_all fun n => (h2 n).2
      have hp : p + C c * q = 0 := dvd_all fun n => (h2 n).1
      rw [hq, mul_zero, add_zero] at hp
      simp [hp, hq]
    · intro w
      obtain ⟨p, q, hpq⟩ := surj hT hV hW w
      refine ⟨AdjoinRoot.of (quad a b) (p - C c * q) +
        AdjoinRoot.of (quad a b) q * AdjoinRoot.root (quad a b), ?_⟩
      change ψ _ = w
      rw [map_add, map_mul, ho, ho, hr, subst_sub (hs hT), subst_mul (hs hT)]
      have : (C c : k⟦X⟧).subst T = C c := subst_C _
      rw [this, ← hpq]; ring
  exact ⟨AlgEquiv.ofBijective ψ' hbij, hr, ho⟩

theorem irred {a b : k⟦X⟧} (e : AdjoinRoot (quad a b) ≃ₐ[k] k⟦X⟧) : Irreducible (quad a b) := by
  have h1 : IsDomain (AdjoinRoot (quad a b)) := e.toMulEquiv.isDomain
  have h2 : (Ideal.span {quad a b}).IsPrime := (Ideal.Quotient.isDomain_iff_prime _).1 h1
  exact ((Ideal.span_singleton_prime (quad_monic a b).ne_zero).1 h2).irreducible

theorem backward {a b : k⟦X⟧} (e : AdjoinRoot (quad a b) ≃ₐ[k] k⟦X⟧) :
    ∃ c, EisensteinAt a b c := by
  set o := AdjoinRoot.of (quad a b) with ho
  set α := AdjoinRoot.root (quad a b) with hα
  have hroot : α ^ 2 + o a * α + o b = 0 := root_eq a b
  have hC : ∀ r : k, e (o (C r)) = C r := fun r => e.commutes r
  set T := e (o X) with hTdef
  -- `α - r` and `1` are not divisible by `t`
  have nd1 : ∀ (r : k) (z : AdjoinRoot (quad a b)), α - o (C r) ≠ o X * z := by
    intro r z hz
    obtain ⟨p, q, rfl⟩ := rep a b z
    have := indep a b (-C r - X * p) (1 - X * q) (by
      simp only [map_sub, map_neg, map_mul, map_one]
      linear_combination hz)
    have := congrArg constantCoeff this.2
    simp at this
  have nd2 : ∀ (z : AdjoinRoot (quad a b)), 1 ≠ o X * z := by
    intro z hz
    obtain ⟨p, q, rfl⟩ := rep a b z
    have := indep a b (1 - X * p) (- X * q) (by
      simp only [map_sub, map_neg, map_mul, map_one]
      linear_combination hz)
    have := congrArg constantCoeff this.1
    simp at this
  have hT : constantCoeff T = 0 := by
    by_contra h
    apply nd2 (e.symm T⁻¹)
    apply e.injective
    rw [map_one, map_mul, e.apply_symm_apply]
    exact (PowerSeries.mul_inv_cancel _ h).symm
  have hsp : ∀ (r : k) (q : k⟦X⟧), e (o (C r + X * q)) = C r + T * e (o q) := by
    intro r q
    rw [map_add, map_mul, map_add, map_mul, hC]
  have hc : ∀ p, constantCoeff (e (o p)) = constantCoeff p := by
    intro p
    obtain ⟨q, hq, -⟩ := split p
    rw [hq, hsp]
    simp [hT]
  set c := constantCoeff (e α) with hcdef
  have h1 : c ^ 2 + constantCoeff a * c + constantCoeff b = 0 := by
    have := congrArg (fun z => constantCoeff (e z)) hroot
    simpa [hc] using this
  set U := e (α - o (C c)) with hU
  have hU0 : constantCoeff U = 0 := by
    rw [hU, map_sub, hC]; simp [hcdef]
  -- the shifted equation
  obtain ⟨a', ha', -⟩ := split (a + C (2 * c))
  obtain ⟨b', hb', hb1⟩ := split (C (c ^ 2) + a * C c + b)
  have hb0 : constantCoeff (C (c ^ 2) + a * C c + b) = 0 := by
    rw [← h1]; simp
  rw [hb0, map_zero, zero_add] at hb'
  have hsh : (α - o (C c)) ^ 2 + o (a + C (2 * c)) * (α - o (C c)) +
      o (C (c ^ 2) + a * C c + b) = 0 := by
    simp only [map_add, map_mul, map_pow, map_ofNat]
    linear_combination hroot
  have h2 : 2 * c + constantCoeff a = 0 := by
    by_contra h
    set Y := e (α - o (C c) + o (a + C (2 * c))) with hY
    have hY0 : constantCoeff Y ≠ 0 := by
      rw [hY, map_add, map_add, hc, ← hU, hU0]
      simpa [add_comm] using h
    apply nd1 c (-o b' * e.symm Y⁻¹)
    apply e.injective
    have e1 : U * Y = - T * e (o b') := by
      have := congrArg e hsh
      rw [hb'] at this
      rw [hU, hY, ← map_mul, hTdef, neg_mul, ← map_mul, ← map_neg]
      congr 1
      rw [hb'] at hsh
      rw [map_mul o] at hsh
      linear_combination hsh
    have e2 : Y * Y⁻¹ = 1 := PowerSeries.mul_inv_cancel _ hY0
    rw [map_mul, map_mul, map_neg, e.apply_symm_apply, ← hU, ← hTdef]
    linear_combination Y⁻¹ * e1 - U * e2
  refine ⟨c, h1, h2, fun h3 => ?_⟩
  -- the linear coefficients of `T` and `U`
  have hT1 : coeff 1 T = 0 := by
    by_contra h
    obtain ⟨T', hT', hT0'⟩ := split T
    obtain ⟨U', hU', -⟩ := split U
    rw [hT, map_zero, zero_add] at hT'
    rw [hU0, map_zero, zero_add] at hU'
    have e2 : T' * T'⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by rwa [hT0'])
    apply nd1 c (e.symm (T'⁻¹ * U'))
    apply e.injective
    rw [map_mul, e.apply_symm_apply, ← hU, ← hTdef]
    linear_combination hU' - X * U' * e2 - T'⁻¹ * U' * hT'
  have hX2 : X ^ 2 ∣ T := by
    rw [X_pow_dvd_iff]
    intro m hm
    interval_cases m
    · simpa using hT
    · exact hT1
  have hU1 : ¬ X ^ 2 ∣ U := by
    intro hd
    obtain ⟨p, q, hpq⟩ := rep a b (e.symm X)
    have e1 : X = e (o (p + q * C c)) + e (o q) * U := by
      rw [hU, ← map_mul, ← map_add, ← e.apply_symm_apply X, hpq]
      congr 1
      simp only [map_add, map_mul]
      ring
    obtain ⟨p', hp', -⟩ := split (p + q * C c)
    rw [hp', hsp] at e1
    have e2 : X ^ 2 ∣ X - C (constantCoeff (p + q * C c)) := by
      have := dvd_add (Dvd.dvd.mul_right hX2 (e (o p'))) (Dvd.dvd.mul_left hd (e (o q)))
      convert this using 1
      linear_combination e1
    have := X_pow_dvd_iff.1 e2 1 (by norm_num)
    simp [coeff_C] at this
  have hb1' : constantCoeff b' = 0 := by
    rw [hb1, ← h3, map_add, map_add, coeff_C, if_neg one_ne_zero, coeff_mul_C, zero_add]
    rfl
  obtain ⟨b'', hb'', -⟩ := split b'
  rw [hb1', map_zero, zero_add] at hb''
  have ha0 : constantCoeff (a + C (2 * c)) = 0 := by rw [← h2]; simp [add_comm]
  rw [ha0, map_zero, zero_add] at ha'
  have hUU : U ^ 2 = - (T * e (o a') * U + T * T * e (o b'')) := by
    have := congrArg e hsh
    rw [ha', hb', hb''] at this
    simp only [map_add, map_mul, map_pow, map_zero] at this
    rw [← hTdef] at this
    rw [hU]
    simp only [map_mul, map_pow, map_sub] at this ⊢
    linear_combination this
  apply hU1
  have hXU : X ∣ U := X_dvd_iff.2 hU0
  have d3 : X ^ 3 ∣ U ^ 2 := by
    rw [hUU, dvd_neg]
    apply dvd_add
    · have : X ^ 3 = (X ^ 2 * X : k⟦X⟧) := by ring
      rw [this, mul_assoc]
      exact mul_dvd_mul hX2 (Dvd.dvd.mul_left hXU _)
    · have : X ^ 3 = (X ^ 2 * X : k⟦X⟧) := by ring
      rw [this]
      exact Dvd.dvd.mul_right (mul_dvd_mul hX2 ((dvd_pow_self X two_ne_zero).trans hX2)) _
  obtain ⟨U', hU'⟩ := hXU
  have d4 : X ∣ U' ^ 2 := by
    have : X ^ 2 * X ∣ (X ^ 2 * U' ^ 2 : k⟦X⟧) := by
      have h : (X ^ 2 * U' ^ 2 : k⟦X⟧) = U ^ 2 := by rw [hU']; ring
      rw [h, ← pow_succ]
      exact d3
    exact (mul_dvd_mul_iff_left (pow_ne_zero 2 X_ne_zero)).1 this
  rw [pow_two, hU']
  exact mul_dvd_mul_left _ (X_prime.dvd_of_dvd_pow d4)

end OMA.P_mo_309609_c2

open OMA.S_mo_309609_c2 OMA.P_mo_309609_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_309609_c2.main := by
  intro k _ a b
  refine ⟨⟨fun ⟨e⟩ => backward e, fun ⟨c, h⟩ => ?_⟩, fun c h => ?_⟩
  · obtain ⟨e, -⟩ := forward h (image_const h) (image_lhs h)
    exact ⟨e⟩
  · obtain ⟨e, he⟩ := forward h (image_const h) (image_lhs h)
    exact ⟨irred e, ⟨image_const h, image_lhs h⟩,
      fun S h1 h2 => uniq h h1 (image_const h) h2 (image_lhs h), e, he⟩
