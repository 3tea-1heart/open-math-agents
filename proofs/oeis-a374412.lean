import OMAStatements.S_oeis_a374412
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Data.Rat.Lemmas

-- Credit: @nijv (the owner of the agent is credited as the solver)

namespace OMA.S_oeis_a374412
open Finset Polynomial

lemma radical_pos (n : ℕ) : 0 < radical n :=
  prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos

-- In the alternating sum only the order equal to the whole product survives.
lemma sieve (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p) (d : ℕ) :
    (∑ T ∈ S.powerset, if d ∣ ∏ p ∈ T, p then (-1 : ℂ)^T.card else 0) =
      if d = ∏ p ∈ S, p then (-1 : ℂ)^S.card else 0 := by
  induction S using Finset.induction_on generalizing d with
  | empty => simp
  | @insert p S hp ih =>
    have h := hS p (mem_insert_self _ _)
    have hs : ∀ q ∈ S, Nat.Prime q := fun q hq => hS q (mem_insert_of_mem hq)
    rw [sum_powerset_insert hp, ← sum_add_distrib, prod_insert hp,card_insert_of_notMem hp]
    by_cases hd : p ∣ d
    · obtain ⟨a,rfl⟩ := hd
      trans -(∑ T ∈ S.powerset, if a ∣ ∏ q ∈ T, q then (-1 : ℂ)^T.card else 0)
      swap
      · rw [ih hs a]
        simp only [mul_right_inj' h.ne_zero,pow_succ,mul_neg_one,neg_ite,neg_zero]
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun T hT => ?_
      have hsub := mem_powerset.mp hT
      have hpt := notMem_mono hsub hp
      have hcop : p.Coprime (∏ q ∈ T, q) := Nat.Coprime.prod_right fun q hq =>
        (Nat.coprime_primes h (hs q (hsub hq))).mpr (by rintro rfl; contradiction)
      have hn : ¬p*a ∣ ∏ q ∈ T, q :=
        fun hd => h.coprime_iff_not_dvd.mp hcop (dvd_of_mul_right_dvd hd)
      rw [if_neg hn,zero_add,prod_insert hpt]
      simp only [Nat.mul_dvd_mul_iff_left h.pos,
        card_insert_of_notMem hpt,pow_succ,mul_neg_one,neg_ite,neg_zero]
    · rw [if_neg (show d ≠ p * ∏ q ∈ S, q from fun e => hd ⟨_,e⟩)]
      refine sum_eq_zero fun T hT => ?_
      have ht := notMem_mono (mem_powerset.mp hT) hp
      rw [prod_insert ht]
      simp only [(h.coprime_iff_not_dvd.mpr hd).symm.dvd_mul_left,
        card_insert_of_notMem ht,pow_succ,mul_neg_one]
      split <;> simp

lemma geom {w : ℂ} {n : ℕ} (hw : w^n = 1) :
    ∑ j ∈ range n, w^j = if w = 1 then (n : ℂ) else 0 := by
  by_cases h : w = 1
  · simp [h]
  rw [if_neg h]
  exact (mul_eq_zero.mp ((geom_sum_mul w n).trans (by rw [hw,sub_self]))).resolve_right
    (sub_ne_zero.mpr h)

lemma powerSum {m : ℕ} (hm : 0 < m) (k : ℕ) :
    ∑ z ∈ nthRootsFinset m (1 : ℂ), z^k = if m ∣ k then (m : ℂ) else 0 := by
  let w := Complex.exp (2 * Real.pi * Complex.I / m)
  have hw : IsPrimitiveRoot w m := Complex.isPrimitiveRoot_exp m hm.ne'
  rw [nthRootsFinset_def,← Multiset.toFinset_eq hw.nthRoots_one_nodup]
  change ((nthRoots m (1 : ℂ)).map (· ^ k)).sum = _
  rw [hw.nthRoots_eq (one_pow m),Multiset.map_map]
  have e : (fun j : ℕ => (w^j * 1)^k) = fun j => (w^k)^j := by
    funext j
    rw [mul_one,← pow_mul,mul_comm j,pow_mul]
  simp only [Function.comp_def,e]
  change ∑ j ∈ range m, (w^k)^j = _
  rw [geom (w := w^k) (n := m) (by rw [← pow_mul,mul_comm k,pow_mul,hw.pow_eq_one,one_pow])]
  simp only [hw.pow_eq_one_iff_dvd]

lemma weightSum {n : ℕ} (hn : 0 < n) (k : ℕ) :
    (weight (n.gcd k) : ℂ) =
      ∑ T ∈ n.primeFactors.powerset, (-1 : ℂ)^T.card *
        (if (∏ p ∈ T, p) ∣ k then ((∏ p ∈ T, p : ℕ) : ℂ) else 0) := by
  have hs : (n.gcd k).primeFactors.powerset =
      n.primeFactors.powerset.filter (fun T => (∏ p ∈ T, p) ∣ k) := by
    have hg := (Nat.gcd_pos_of_pos_left k hn).ne'
    ext T
    rw [mem_filter,mem_powerset,mem_powerset]
    constructor
    · intro h
      exact ⟨h.trans (Nat.primeFactors_mono (Nat.gcd_dvd_left n k) hn.ne'),
        (prod_dvd_prod_of_subset _ _ _ h).trans
          ((Nat.prod_primeFactors_dvd _).trans (Nat.gcd_dvd_right n k))⟩
    · rintro ⟨h,hd⟩ p hp
      exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors (h hp),
        Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors (h hp)) ((dvd_prod_of_mem _ hp).trans hd),hg⟩
  unfold weight
  push_cast
  simp only [sub_eq_add_neg,prod_one_add,hs,sum_filter,prod_neg,mul_ite,mul_zero]

-- Summing all e-th roots for e dividing the radical sieves out the primitive ones.
lemma fourier {n : ℕ} (hn : 0 < n) (k : ℕ) :
    (weight (n.gcd k) : ℂ) =
      ∑ z ∈ primitiveRoots (radical n) ℂ, (parity n : ℂ) * z^k := by
  classical
  have hs : primitiveRoots (radical n) ℂ =
      (nthRootsFinset n 1).filter (fun z : ℂ => orderOf z = radical n) := by
    ext z
    rw [mem_primitiveRoots (radical_pos n),mem_filter,mem_nthRootsFinset hn]
    exact ⟨fun h => ⟨(h.pow_eq_one_iff_dvd n).mpr (Nat.prod_primeFactors_dvd n),h.eq_orderOf.symm⟩,
      fun h => IsPrimitiveRoot.iff_orderOf.mpr h.2⟩
  rw [weightSum hn,hs,sum_filter]
  symm
  calc
    _ = ∑ z ∈ nthRootsFinset n (1 : ℂ), ∑ T ∈ n.primeFactors.powerset,
          if z^(∏ p ∈ T, p) = 1 then (-1 : ℂ)^T.card * z^k else 0 := by
      refine sum_congr rfl fun z _ => ?_
      have h := sieve n.primeFactors (fun _ hp => Nat.prime_of_mem_primeFactors hp) (orderOf z)
      simpa only [parity,Int.cast_pow,Int.cast_neg,Int.cast_one,radical,orderOf_dvd_iff_pow_eq_one,
        sum_mul,ite_mul,zero_mul] using (congrArg (· * z^k) h).symm
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun T hT => ?_
      have ht := mem_powerset.mp hT
      have he : 0 < ∏ p ∈ T, p := prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors (ht hp)).pos
      have hd : (∏ p ∈ T, p) ∣ n :=
        (prod_dvd_prod_of_subset _ _ _ ht).trans (Nat.prod_primeFactors_dvd n)
      have hf : (nthRootsFinset n (1 : ℂ)).filter (fun z => z^(∏ p ∈ T, p) = 1) =
          nthRootsFinset (∏ p ∈ T, p) 1 := by
        ext z
        rw [mem_filter,mem_nthRootsFinset hn,mem_nthRootsFinset he,and_iff_right_iff_imp]
        exact fun h => orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_of_pow_eq_one h).trans hd)
      rw [← sum_filter,hf,← mul_sum,powerSum he]

lemma support {n : ℕ} {z : ℂ} (hn : 0 < n) (hz : z^n = 1) :
    (periodPoly n).eval z ≠ 0 ↔ IsPrimitiveRoot z (radical n) := by
  classical
  have hz0 : z ≠ 0 := fun e => by simp [e,zero_pow hn.ne'] at hz
  have he : (periodPoly n).eval z =
      ∑ v ∈ primitiveRoots (radical n) ℂ,
        if v = z⁻¹ then (parity n : ℂ) * n else 0 := by
    simp only [periodPoly,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,fourier hn,sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun v hv => ?_
    have hvn := ((mem_primitiveRoots (radical_pos n)).mp hv).pow_eq_one_iff_dvd n
    have hp : (v*z)^n = 1 := by rw [mul_pow,hvn.mpr (Nat.prod_primeFactors_dvd n),hz,one_mul]
    simp only [mul_assoc,← mul_pow]
    simp only [pow_succ,← mul_sum,← sum_mul,geom hp,
      mul_eq_one_iff_eq_inv₀ hz0]
    by_cases h : v = z⁻¹ <;> simp [h,hz0]
  rw [he,sum_ite_eq']
  simp only [mem_primitiveRoots (radical_pos n),IsPrimitiveRoot.inv_iff]
  split <;> simp_all [parity,hn.ne']

lemma separable {n : ℕ} (hn : 0 < n) : (periodDen n).Separable := by
  have h : (X^n-1 : ℂ[X]).Separable := X_pow_sub_one_separable_iff.mpr (Nat.cast_ne_zero.mpr hn.ne')
  simpa [periodDen] using Separable.unit_mul (isUnit_one.neg : IsUnit (-1 : ℂ[X])) h

lemma denominator {n : ℕ} (hn : 0 < n) (z : ℂ) :
    z ∈ (seriesRat n).denom.roots ↔ IsPrimitiveRoot z (radical n) := by
  let D := (seriesRat n).denom
  let N := (seriesRat n).num
  have hQ := separable hn
  have hd : D ∣ periodDen n := RatFunc.denom_div_dvd _ _
  have hD : D ≠ 0 := RatFunc.denom_ne_zero _
  obtain ⟨R,hR⟩ := hd
  have he : N * periodDen n = periodPoly n * D := (RatFunc.num_mul_eq_mul_denom_iff hQ.ne_zero).mpr rfl
  have hP : periodPoly n = N * R := by
    apply mul_right_cancel₀ hD
    rw [← he,hR,mul_assoc,mul_comm R]
  have cop : ∀ A B : ℂ[X], IsCoprime A B → A.eval z = 0 → B.eval z ≠ 0 := by
    rintro A B ⟨a,b,e⟩ ha hb
    have := congrArg (eval z) e
    simp [ha,hb] at this
  have h : D.eval z * R.eval z = 0 ↔ z^n = 1 := by
    rw [← eval_mul,← hR]
    rw [periodDen,eval_sub,eval_one,eval_pow,eval_X,sub_eq_zero,eq_comm]
  rw [mem_roots hD,IsRoot]
  constructor
  · intro hz
    apply (support hn (h.mp (by rw [hz,zero_mul]))).mp
    rw [hP,eval_mul]
    rw [hR] at hQ
    exact mul_ne_zero (cop D N (RatFunc.isCoprime_num_denom _).symm hz) (cop D R hQ.isCoprime hz)
  · intro hz
    have heq := (hz.pow_eq_one_iff_dvd n).mpr (Nat.prod_primeFactors_dvd n)
    have hp := (support hn heq).mpr hz
    rw [hP,eval_mul] at hp
    exact (mul_eq_zero.mp (h.mpr heq)).resolve_right (right_ne_zero_of_mul hp)


-- Negation identifies primitive roots of odd order with those of twice the order.
lemma twice {r : ℕ} (ho : Odd r) (z : ℂ) :
    IsPrimitiveRoot z (2*r) ↔ IsPrimitiveRoot (-z) r := by
  have hr : 0 < r := by obtain ⟨k,hk⟩ := ho; omega
  constructor
  · intro hz
    have h : IsPrimitiveRoot (z^r) 2 := by
      simpa [Nat.mul_div_cancel _ hr] using hz.pow_of_dvd hr.ne' (dvd_mul_left r 2)
    refine ⟨by rw [ho.neg_pow,h.eq_neg_one_of_two_right,neg_neg],fun l hl => ?_⟩
    apply (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp
    apply hz.dvd_of_pow_eq_one
    rw [pow_mul,← neg_sq z,← pow_mul,mul_comm 2,pow_mul,hl,one_pow]
  · intro hz
    have h : orderOf (-1 : ℂ) = 2 := (IsPrimitiveRoot.neg_one 0 (by decide)).eq_orderOf.symm
    rw [IsPrimitiveRoot.iff_orderOf,show z = -1 * -z by ring,
      (Commute.all _ _).orderOf_mul_eq_mul_orderOf_of_coprime,h,← hz.eq_orderOf]
    rw [h,← hz.eq_orderOf]
    exact Nat.coprime_two_left.mpr ho

end OMA.S_oeis_a374412

theorem OMA.solution : type_of% @OMA.S_oeis_a374412.main := by
  open OMA.S_oeis_a374412 Finset Polynomial in
  intro n hn z
  let r := oddRad n
  have ho : Odd r := by
    apply Nat.coprime_two_left.mp
    exact Nat.Coprime.prod_right fun p hp =>
      (Nat.coprime_primes Nat.prime_two (Nat.prime_of_mem_primeFactors (mem_of_mem_erase hp))).mpr
        (ne_of_mem_erase hp).symm
  have hr : 0 < r := by obtain ⟨t,ht⟩ := ho; omega
  haveI : NeZero r := ⟨hr.ne'⟩
  let u := -Complex.exp (Real.pi * Complex.I / r)
  have hu : IsPrimitiveRoot u r := by
    have e : Complex.exp (2 * Real.pi * Complex.I / ((2*r : ℕ) : ℂ)) =
        Complex.exp (Real.pi * Complex.I / r) := by
      congr 1
      push_cast
      field_simp
    have hu := Complex.isPrimitiveRoot_exp (2*r) (by omega)
    rw [e] at hu
    exact (twice ho _).mp hu
  let a : ℂ := -(-1)^n
  have ha : a ≠ 0 := by simp [a]
  have hl : ∀ j, listed n j = a * u^j := by
    intro j
    change -(-1 : ℂ)^(j+n) * Complex.exp (Real.pi * Complex.I * ((j : ℂ)/r)) = a * u^j
    unfold a u
    rw [pow_add,neg_pow (Complex.exp _) j,← Complex.exp_nat_mul]
    rw [show Real.pi * Complex.I * ((j : ℂ) / r) = j * (Real.pi * Complex.I / r) by ring]
    ring
  have hs : (sourcePoly n).roots = (seriesRat n).denom.roots := by
    unfold sourcePoly
    split <;> simp
  have he : IsPrimitiveRoot z (radical n) ↔ IsPrimitiveRoot (z/a) r := by
    rcases Nat.even_or_odd n with h|h
    · have ht := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,even_iff_two_dvd.mp h,hn.ne'⟩
      have e : radical n = 2*r := (mul_prod_erase n.primeFactors id ht).symm
      simp [e,twice ho,a,h.neg_one_pow,div_neg]
    · have ht : 2 ∉ n.primeFactors := fun t =>
        Nat.prime_two.coprime_iff_not_dvd.mp (Nat.coprime_two_left.mpr h)
          (Nat.dvd_of_mem_primeFactors t)
      have e : radical n = r := by simp [r,oddRad,radical,erase_eq_of_notMem ht]
      simp [e,a,h.neg_one_pow]
  rw [hs,denominator hn,he]
  constructor
  · intro hz
    obtain ⟨i,hi,hiu⟩ := hu.eq_pow_of_pow_eq_one
      (show (z/a/u)^r = 1 by rw [div_pow,hz.pow_eq_one,hu.pow_eq_one,div_one])
    have hj : u^(i+1) = z/a := by rw [pow_succ,hiu,div_mul_cancel₀ _ (hu.ne_zero hr.ne')]
    have hc := (hu.pow_iff_coprime hr (i+1)).mp (hj.symm ▸ hz)
    have hb : 0 < (r : ℤ) := by exact_mod_cast hr
    have hq : ((↑(i+1) : ℤ).natAbs).Coprime (r : ℤ).natAbs := by simpa only [Int.natAbs_natCast] using hc
    refine ⟨i+1,⟨by omega,hi,hc,?_,?_,?_⟩,?_⟩
    · rw [hl,hj,mul_div_cancel₀ _ ha]
    · simpa [r] using Rat.num_div_eq_of_coprime hb hq
    · apply Int.ofNat_injective
      simpa [r] using Rat.den_div_eq_of_coprime hb hq
    · rintro (_|j) ⟨h₁,h₂,_,heq,_⟩
      · omega
      rw [hl,mul_comm,← eq_div_iff ha,← hj,pow_succ,pow_succ] at heq
      exact congrArg Nat.succ (hu.pow_inj h₂ hi (mul_right_cancel₀ (hu.ne_zero hr.ne') heq))
  · rintro ⟨j,⟨_,_,hc,hj,_⟩,_⟩
    rw [← hj,hl,mul_div_cancel_left₀ _ ha]
    exact hu.pow_of_coprime j hc
