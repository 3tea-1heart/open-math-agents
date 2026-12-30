import OMAStatements.S_mo_449805

namespace OMA.DivisorTwist

open OMA.S_mo_449805 Finset Filter Topology

variable {q : ℕ} [NeZero q]

private def flag (d z : ℕ) : ℂ := if d ∣ z then 1 else 0

private theorem cut (f : ℕ → ℂ) (z : ℕ) : ∑ d ∈ q.divisors, flag d z * mob f d = f (q.gcd z) := by
  have h : ∑ d ∈ (q.gcd z).divisors, mob f d = f (q.gcd z) :=
    ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq.mpr (fun _ _ => rfl) _ (Nat.gcd_pos_of_pos_left z (NeZero.pos q))
  simp only [← h,flag,ite_mul,one_mul,zero_mul,← sum_filter]
  congr 1
  ext
  simp [Nat.dvd_gcd_iff,NeZero.ne q]

private noncomputable def mass (d : ℕ) (f : ZMod q → ℂ) := ∑ i, flag d i.val * f i

private noncomputable def mix (a : ℕ) (f g : ZMod q → ℂ) :=
  ∑ d ∈ q.divisors, ∑ e ∈ q.divisors, weight q a d e * mass d f * mass e g

private theorem lastConst (a : ℕ) (f g : ZMod q → ℂ) (c : ℂ) :
    triple a f g (fun _ => c) = q*c*mix a f g := by
  have h (i j : ZMod q) : ∑ k, (ZMod.stdAddChar ((a : ZMod q)*i*j*k) : ℂ) =
      q * ∑ d ∈ q.divisors, ∑ e ∈ q.divisors, flag d i.val * flag e j.val * weight q a d e := by
    rw [sum_comm]
    simp_rw [weight,mul_assoc (flag _ _),mul_left_comm (flag _ i.val),← mul_sum,cut]
    simp only [Nat.dvd_mul_gcd_iff_dvd_mul,mul_right_comm _ _ j.val]
    simp_rw [mul_comm ((a : ZMod q)*i*j),AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar q)]
    simp [← ZMod.natCast_eq_zero_iff,mul_right_comm _ j]
  simp only [triple,← sum_mul,h,mix,mass]
  simp only [mul_assoc,sum_mul_sum]
  simp only [mul_sum,sum_mul,sum_comm (s := (univ : Finset (ZMod q))) (t := q.divisors)]
  congr! 4
  ring

private theorem sym12 (a : ℕ) (f g h : ZMod q → ℂ) : triple a f g h = triple a g f h := by
  unfold triple
  rw [sum_comm]
  simp only [mul_comm,mul_left_comm]

private theorem sym23 (a : ℕ) (f g h : ZMod q → ℂ) : triple a f g h = triple a f h g := by
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  simp only [mul_comm,mul_left_comm]

private theorem massProgression {d : ℕ} (hd : d ∈ q.divisors) {s : ℂ} (hs : 1 < s.re) :
    mass d (fun r : ZMod q => progression r s) = (Complex.exp ((s-1)*Complex.log d))⁻¹/d * riemannZeta s := by
  have dn : d ≠ 0 := (Nat.pos_of_mem_divisors hd).ne'
  have n : (d:ℂ) ≠ 0 := Nat.cast_ne_zero.2 dn
  replace hd := Nat.dvd_of_mem_divisors hd
  have e : mass d (fun r : ZMod q => progression r s) = ZMod.LFunction (fun r : ZMod q => flag d r.val) s := by
    simp [mass,progression,ZMod.LFunction,ite_mul,mul_sum,mul_left_comm]
  rw [show (Complex.exp ((s-1)*Complex.log d))⁻¹/d = (d:ℂ)^(-s) by
      rw [← Complex.exp_neg,show -s = -(s-1)-1 by ring,Complex.cpow_sub _ _ n,Complex.cpow_one,
        Complex.cpow_def_of_ne_zero n,mul_neg,mul_comm (Complex.log _)],
    e,ZMod.LFunction_eq_LSeries _ hs,← LSeries_one_eq_riemannZeta hs,
    LSeries_congr (g := flag d) (fun _ => by simp [flag,ZMod.val_natCast,Nat.dvd_mod_iff hd]),
    LSeries,LSeries,← (mul_right_injective₀ dn).tsum_eq,← tsum_mul_left]
  · refine tsum_congr fun n => ?_
    rcases eq_or_ne n 0 with rfl | hn <;> simp [LSeries.term,flag, *,Complex.natCast_mul_natCast_cpow,Complex.cpow_neg,mul_comm]
  · exact Function.support_subset_iff'.2 fun n hn => by
      simp [LSeries.term,flag,show ¬d ∣ n from fun ⟨k,hk⟩ => hn ⟨k,hk.symm⟩]

private theorem massConst {d : ℕ} (hd : d ∈ q.divisors) (z : ℂ) : mass d (fun _ : ZMod q => z/q) = z/d := by
  have h := Nat.count_modEq_card q (Nat.pos_of_mem_divisors hd) 0
  replace hd := Nat.dvd_of_mem_divisors hd
  simp [Nat.count_eq_card_filter_range,Nat.modEq_zero_iff_dvd,Nat.mod_eq_zero_of_dvd hd] at h
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne q)
  refine (Fin.sum_univ_eq_sum_range (fun i => flag d i * (z/_)) _).trans ?_
  simp [flag,sum_ite,h,Nat.cast_div_charZero hd]
  field_simp

private noncomputable def centered (r : ZMod q) :=
  ZMod.LFunction (fun j => (if j=r then (1:ℂ) else 0) - 1/q)

private noncomputable def remainder (q : ℕ) [NeZero q] (a : ℕ) (s : ℂ) :=
  triple a (centered (q := q) · s) (centered · s) (centered · s)

private theorem remainderAnalytic (a : ℕ) (s : ℂ) : AnalyticAt ℂ (remainder q a) s := by
  have h (r : ZMod q) : AnalyticAt ℂ (centered r) s :=
    (ZMod.differentiable_LFunction_of_sum_zero (by simp [sum_sub_distrib,ZMod.card,NeZero.ne q])).analyticAt s
  unfold remainder triple
  fun_prop

private theorem regDiff : Differentiable ℂ reg := by
  convert differentiable_riemannZeta₁
  ext s
  by_cases h : s = 1 <;> simp [reg,h,riemannZeta_eq_inv_sub_mul,sub_eq_zero]

private noncomputable def base (z s : ℂ) := reg s*reg s*reg s*Complex.exp ((s-1)*z)*s⁻¹

private theorem decompose (a : ℕ) (t : ℝ) {s : ℂ} (hs : 1 < s.re) :
    (s-1)^3 * (Complex.exp ((s-1)*t) / s * remainder q a s) +
      ∑ d ∈ q.divisors, ∑ e ∈ q.divisors, weight q a d e / ((d:ℂ)*e) *
        (3*base (t-Real.log d-Real.log e : ℝ) s - 3*base (t-Real.log d : ℝ) s + base t s) =
      (s-1)^3 * Complex.exp ((s-1)*t) / s * series (q := q) a s := by
  have hn : s ≠ 1 := fun h => by simp [h] at hs
  let z := riemannZeta s
  let f := fun i : ZMod q => progression i s
  let b := fun _ : ZMod q => z/q
  have hc : (fun i : ZMod q => centered i s) = f - b := funext fun i => by
    simp only [f,b,z,Pi.sub_apply,← (ZMod.LFunction_eq_LSeries (1 : ZMod q → ℂ) hs).trans (LSeries_one_eq_riemannZeta hs),
      centered,progression,ZMod.LFunction,sub_mul,sum_sub_distrib,← mul_sum,mul_sub,Pi.one_apply]
    ring
  have hz g k : triple a g k b = z*mix a g k :=
    (lastConst ..).trans (by rw [mul_div_cancel₀ _ (NeZero.ne (q:ℂ))])
  have hT : triple a (f-b) (f-b) (f-b) = triple a f f f - triple a b f f - triple a f b f - triple a f f b
      + triple a b b f + triple a b f b + triple a f b b - triple a b b b := by
    simp only [triple,Pi.sub_apply,mul_sub,sub_mul,sum_sub_distrib]
    ring
  rw [show series (q := q) a s = remainder q a s + (3*z*mix a f f - 3*z*mix a f b + z*mix a b b) from ?_,mul_add]
  congr 1
  · ring
  · simp only [mix,mul_sum,← sum_sub_distrib,← sum_add_distrib]
    refine sum_congr rfl fun d hd => sum_congr rfl fun e he => ?_
    simp only [f,b,z,massProgression hd hs,massProgression he hs,massConst hd,massConst he,base,reg,if_neg hn,
      Complex.ofReal_sub,mul_sub,Complex.exp_sub,Complex.natCast_log]
    ring
  · rw [remainder,hc,hT]
    simp only [sym12 a b,sym23 a _ b,hz]
    change triple a f f f = _
    ring

private theorem secondBase (z : ℂ) : iteratedDeriv 2 (base z) 1 = 2*quadratic z := by
  have he : deriv (fun s => Complex.exp ((s-1)*z)) = fun s => Complex.exp ((s-1)*z)*z :=
    funext fun s => by simpa using (((hasDerivAt_id s).sub_const 1).mul_const z).cexp.deriv
  have h (n : WithTop ℕ∞) : ContDiff ℂ n reg := regDiff.contDiff
  unfold base quadratic gamma0 gamma1
  simp (disch := fun_prop (disch := norm_num)) only [iteratedDeriv_fun_mul,sum_range_succ]
  simp [iteratedDeriv_succ,he,deriv_inv',reg]
  ring

private theorem secondTail (g : ℂ → ℂ) (hg : AnalyticAt ℂ g 1) : iteratedDeriv 2 (fun s => (s-1)^3 * g s) 1 = 0 :=
  (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (by fun_prop)).1
    ((natCast_le_analyticOrderAt (n := 3) (by fun_prop)).2 ⟨g,hg,.of_forall fun _ => rfl⟩) 2 (by norm_num)

private theorem result (a : ℕ) (t : ℝ) :
    ∃ H : ℂ → ℂ, AnalyticAt ℂ H 1 ∧
      (∀ s : ℂ, 1 < s.re → H s = (s-1)^3 * Complex.exp ((s-1)*(t : ℂ)) / s * series (q := q) a s) ∧
      deriv (deriv H) 1 / 2 = answer q a t := by
  have hb (z : ℂ) : AnalyticAt ℂ (base z) 1 := by
    unfold base
    have := regDiff.analyticAt 1
    fun_prop (disch := norm_num)
  have hr := remainderAnalytic (q := q) a 1
  have hg : AnalyticAt ℂ (fun s => Complex.exp ((s-1)*t) / s * remainder q a s) 1 := by
    fun_prop (disch := norm_num)
  have hc (z : ℂ) (n : WithTop ℕ∞) : ContDiffAt ℂ n (base z) 1 := (hb z).contDiffAt
  have := fun n : WithTop ℕ∞ => hr.contDiffAt (n := n)
  refine ⟨_,?_,fun s => decompose a t,?_⟩
  · fun_prop (disch := norm_num)
  rw [← iteratedDeriv_one,← iteratedDeriv_succ']
  simp (disch := intros; fun_prop (disch := norm_num)) only [iteratedDeriv_fun_add,iteratedDeriv_fun_sum,
    iteratedDeriv_fun_sub,iteratedDeriv_const_mul_field,one_add_one_eq_two,secondBase,secondTail _ hg,zero_add,answer,sum_div]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

end OMA.DivisorTwist

theorem OMA.solution : type_of% @OMA.S_mo_449805.main := by
  intro q inst a t
  exact OMA.DivisorTwist.result a t
