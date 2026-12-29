import OMAStatements.S_mo_250851
import Mathlib

-- Problem: mo-250851
-- Upstream: https://mathoverflow.net/questions/250851
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_250851
open OMA.S_mo_250851
open PowerSeries

abbrev P := MvPolynomial ℕ ℚ

theorem left_counit (f : P) :
    MvPolynomial.aeval (Sum.elim MvPolynomial.X (fun _ => (0 : P))) (polyCoprod f) = f := by
  simp [polyCoprod, MvPolynomial.bind₁_bind₁]

theorem contract_eq (m : ℕ) (f : P) :
    hopfContract m f = MvPolynomial.pderiv m f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [hopfContract, polyCoprod, MvPolynomial.algebraMap_eq]
  | add f g hf hg => simpa [hopfContract] using congrArg₂ (· + ·) hf hg
  | mul_X f i hf =>
      unfold hopfContract at hf ⊢
      rw [map_mul, MvPolynomial.pderiv_mul, map_add, map_mul, map_mul, hf, left_counit, left_counit]
      simp [polyCoprod, Pi.single_apply]
      ring

noncomputable def gen {A : Type*} [CommRing A] [Algebra ℚ A] (s : PowerSeries A) :
    PowerSeries A := subst s (exp A)

theorem const_subst {A : Type*} [CommRing A] {a u : PowerSeries A} (ha : constantCoeff a = 0) :
    constantCoeff (subst a u) = constantCoeff u := by
  rw [← coeff_zero_eq_constantCoeff, coeff_subst' (HasSubst.of_constantCoeff_zero' ha),
    finsum_eq_single _ 0 fun b hb => by simp [ha, hb]]
  simp

theorem gen_deriv {A : Type*} [CommRing A] [Algebra ℚ A] {s : PowerSeries A}
    (hs : constantCoeff s = 0) : derivative A (gen s) = gen s * derivative A s := by
  rw [gen, derivative_subst (HasSubst.of_constantCoeff_zero' hs), derivative_exp]

theorem ode_zero {A : Type*} [CommRing A] [IsDomain A] [CharZero A] {y w : PowerSeries A}
    (h0 : constantCoeff y = 0) (h : derivative A y = y * w) : y = 0 := by
  ext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simpa using h0
    | succ n =>
      have := congrArg (coeff n) h
      rw [coeff_derivative, coeff_mul, Finset.sum_eq_zero fun p hp => by
        rw [ih _ (Finset.Nat.antidiagonal.fst_lt hp), map_zero, zero_mul]] at this
      simpa [Nat.cast_add_one_ne_zero] using this

theorem gen_add {A : Type*} [CommRing A] [IsDomain A] [CharZero A] [Algebra ℚ A]
    {s t : PowerSeries A} (hs : constantCoeff s = 0) (ht : constantCoeff t = 0) :
    gen (s + t) = gen s * gen t := by
  have hst : constantCoeff (s + t) = 0 := by simp [*]
  refine sub_eq_zero.1 (ode_zero (w := derivative A (s + t)) (by simp [gen, const_subst, *]) ?_)
  simp only [map_sub, Derivation.leibniz, gen_deriv, map_add, smul_eq_mul, *]
  ring

theorem map_ogf {A : Type*} [CommRing A] (F : P →+* A) : constantCoeff (map F ogfSeries) = 0 := by
  simp [ogfSeries, ← coeff_zero_eq_constantCoeff]

theorem lah_map {B : Type*} [CommRing B] [Algebra ℚ B] (F : P →ₐ[ℚ] B) :
    map F.toRingHom lahGenSeries = gen (map F.toRingHom ogfSeries) := by
  unfold lahGenSeries gen
  rw [← map_exp F.toRingHom]
  exact map_subst (.of_constantCoeff_zero' (by simp [ogfSeries])) _

noncomputable def scale (r : ℕ → ℚ) : P →ₐ[ℚ] P :=
  MvPolynomial.aeval fun m => r m • MvPolynomial.X m

theorem scale_binomial (r : ℕ → ℚ) (n : ℕ) :
    polyCoprod (scale r (lahPoly n)) =
      ∑ k ∈ Finset.range (n+1), (n.choose k : ℚ) •
        (polyInl (scale r (lahPoly k)) * polyInr (scale r (lahPoly (n-k)))) := by
  have hgen : map (polyCoprod.comp (scale r)).toRingHom lahGenSeries =
      map (polyInl.comp (scale r)).toRingHom lahGenSeries *
        map (polyInr.comp (scale r)).toRingHom lahGenSeries := by
    rw [lah_map, lah_map, lah_map, ← gen_add (map_ogf _) (map_ogf _)]
    congr 1
    ext1 k
    simp only [coeff_map, map_add, ogfSeries, coeff_mk]
    split_ifs <;> simp [scale, polyInl, polyInr, polyCoprod, smul_add]
  have hc := congrArg (coeff n) hgen
  simp only [coeff_map, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.comp_apply] at hc
  simp only [lahPoly, map_smul, hc, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [smul_mul_smul_comm, smul_smul, ← mul_assoc]
  congr 1
  exact mod_cast (Nat.choose_mul_factorial_mul_factorial (Finset.mem_range_succ_iff.1 hk)).symm

theorem scale_one (f : P) : scale 1 f = f := by
  simp [scale]

noncomputable def dSeries (m : ℕ) (s : PowerSeries P) : PowerSeries P :=
  mk fun n => MvPolynomial.pderiv m (coeff n s)

theorem dSeries_mul (m : ℕ) (s t : PowerSeries P) :
    dSeries m (s * t) = dSeries m s * t + s * dSeries m t := by
  ext1
  simp only [dSeries, coeff_mk, coeff_mul, map_add, map_sum, MvPolynomial.pderiv_mul,
    Finset.sum_add_distrib]

theorem dSeries_derivative (m : ℕ) (s : PowerSeries P) :
    derivative P (dSeries m s) = dSeries m (derivative P s) := by
  ext
  simp [dSeries, coeff_derivative, mul_comm]

theorem dSeries_gen (m : ℕ) (s : PowerSeries P) (hs : constantCoeff s = 0) :
    dSeries m (gen s) = gen s * dSeries m s := by
  refine sub_eq_zero.1 (ode_zero (w := derivative P s)
    (by simp [dSeries, gen, const_subst, hs, coeff_zero_eq_constantCoeff]) ?_)
  rw [map_sub, dSeries_derivative, gen_deriv hs, dSeries_mul, ← dSeries_derivative,
    Derivation.leibniz, gen_deriv hs]
  simp only [smul_eq_mul]
  ring

theorem scale_lower (r : ℕ → ℚ) (m n : ℕ) (hm : m ≠ 0) :
    MvPolynomial.pderiv m (scale r (lahPoly n)) =
      if m ≤ n then ((n.factorial : ℚ) / ((n-m).factorial : ℚ) * r m) • scale r (lahPoly (n-m))
      else 0 := by
  have h := dSeries_gen m _ (map_ogf (scale r).toRingHom)
  rw [← lah_map, show dSeries m (map (scale r).toRingHom ogfSeries) = r m • X ^ m by
    ext1 k
    obtain rfl | hk := eq_or_ne k m
    · simp [dSeries, ogfSeries, scale, hm]
    · obtain rfl | h0 := eq_or_ne k 0 <;>
        simp [dSeries, ogfSeries, scale, coeff_X_pow, hm.symm, *]] at h
  have hc := congrArg (coeff n) h
  simp only [dSeries, coeff_mk, coeff_map, Algebra.mul_smul_comm, coeff_smul, coeff_mul_X_pow',
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hc
  simp only [lahPoly, map_smul, Derivation.map_smul, hc, smul_ite, smul_zero, smul_smul]
  refine ite_congr rfl (fun _ => ?_) fun _ => rfl
  congr 1
  field_simp

theorem lah_const (n : ℕ) : polyCounit (lahPoly n) = if n = 0 then 1 else 0 := by
  have hz : map polyCounit.toRingHom ogfSeries = 0 := by
    ext k
    by_cases hk : k = 0 <;> simp [hk, ogfSeries, polyCounit]
  have hc := congrArg (coeff n) (lah_map polyCounit)
  rw [hz, show gen (0 : PowerSeries ℚ) = 1 by simp [gen, subst_zero_eq_C_constantCoeff],
    coeff_map, coeff_one] at hc
  simp only [lahPoly, map_smul, show polyCounit (coeff n lahGenSeries) = _ from hc]
  split_ifs <;> simp [*]

theorem lie_iter (f t g : PowerSeries ℚ) (ht : IsFormalDiff t)
    (hrt : subst t f = X) (hg : g * derivative ℚ f = 1) (u : PowerSeries ℚ) (n : ℕ) :
    constantCoeff ((lieDeriv g)^[n] u) =
      (n.factorial : ℚ) * coeff n (subst t u) := by
  have hts := HasSubst.of_constantCoeff_zero' ht.1
  have h1 := congrArg (derivative ℚ) hrt
  rw [derivative_subst hts, derivative_X] at h1
  have h2 := congrArg (substAlgHom hts) hg
  rw [map_mul, map_one, coe_substAlgHom] at h2
  have h : Function.Semiconj (subst t) (lieDeriv g) (derivative ℚ) := fun u => by
    rw [lieDeriv, subst_mul hts, left_inv_eq_right_inv h2 h1, derivative_subst hts, mul_comm]
  rw [← const_subst ht.1, (h.iterate_right n).eq, constantCoeff_iterate_derivative]

theorem group_cancel (f t a : PowerSeries ℚ) (hf : constantCoeff f = 0)
    (hlt : subst f t = X) (ha : constantCoeff a = 0) :
    subst (subst a f) t = a := by
  rw [← subst_comp_subst_apply (HasSubst.of_constantCoeff_zero' hf)
    (HasSubst.of_constantCoeff_zero' ha), hlt, subst_X (.of_constantCoeff_zero' ha)]

theorem group_eval (f t x y : PowerSeries ℚ) (hf : IsFormalDiff f) (ht : IsFormalDiff t)
    (hrt : subst t f = X) (hx : constantCoeff x = 0) (hy : constantCoeff y = 0) :
    subst (formalGroupLaw f t x y) f = subst x f + subst y f :=
  group_cancel t f _ ht.1 hrt (by simp [const_subst, *, hf.1])

end OMA.Aux_mo_250851

open OMA.S_mo_250851 OMA.Aux_mo_250851 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_mo_250851.main := by
  refine ⟨⟨left_counit, fun f => ?_, fun f => ?_, fun f => ?_, fun n => ?_, scale_binomial _,
      scale_binomial _⟩,
    ⟨contract_eq, fun m k hm => ?_, fun n m hm hmn => ?_, fun n m hm hmn => ?_,
      fun n m hm hmn => ?_⟩, fun f hf => ?_⟩
  iterate 3 simp [polyCoprod, polyAntipode, polyCounit, MvPolynomial.comp_aeval_apply,
    MvPolynomial.aeval_X_left_apply, -MvPolynomial.aeval_eq_bind₁]
  · simpa [scale_one] using scale_binomial 1 n
  · have hh := scale_lower 1 m k (by omega)
    simp only [scale_one, Pi.one_apply, mul_one] at hh
    rw [dualPrim, hh]
    obtain rfl | h := eq_or_ne k m
    · simp [lah_const]
    · split_ifs
      · simp [lah_const, show k - m ≠ 0 by omega]
      · simp
  · simpa [scale_one, hmn] using scale_lower 1 m n (by omega)
  · refine ((scale_lower _ m n (by omega)).trans (if_pos hmn)).trans
      (congrArg (· • bellPoly (n-m)) ?_)
    rw [Nat.cast_choose ℚ hmn]; ring
  · refine ((scale_lower _ m n (by omega)).trans (if_pos hmn)).trans
      (congrArg (· • cipPoly (n-m)) ?_)
    ring
  · have : Invertible (coeff 1 f) := by rw [hf.2]; exact invertibleOne
    have hlt := subst_substInv_left f hf.1
    refine ⟨⟨substInv f, ⟨⟨constantCoeff_substInv f,
          by simp [coeff_one_substInv, invOf_eq_inv, hf.2]⟩,
        subst_substInv_right f hf.1, hlt⟩, fun y hy => ?_⟩,
      fun t g ht hrt hlt hg => ⟨fun u v => ?_, hg, lie_iter f t g ht hrt hg, fun n => ?_,
        fun x y z hx hy hz => ⟨congrArg (subst · t) (by rw [group_eval f t x y hf ht hrt hx hy,
          group_eval f t y z hf ht hrt hy hz, add_assoc]), ?_, ?_,
          group_eval f t x y hf ht hrt hx hy⟩⟩⟩
    · have := subst_comp_subst_apply (HasSubst.of_constantCoeff_zero' hf.1)
        (HasSubst.of_constantCoeff_zero' hy.1.1) (substInv f)
      rwa [hlt, subst_X (.of_constantCoeff_zero' hy.1.1), hy.2.1, X_subst] at this
    · simp only [lieDeriv, Derivation.leibniz, smul_eq_mul]
      ring
    · rw [lie_iter f t g ht hrt hg, subst_X (.of_constantCoeff_zero' ht.1),
        inv_mul_cancel_left₀ (by positivity)]
    all_goals simp [formalGroupLaw, hf.1, group_cancel f t _ hf.1 hlt, hx, hy]
