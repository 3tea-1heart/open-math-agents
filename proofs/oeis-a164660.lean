import OMAStatements.S_oeis_a164660
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

namespace OMA.P164660

open Polynomial OMA.S_oeis_a164660

lemma moment_monomial (i : ℕ) (c : ℚ) : moment (monomial i c) = ((i : ℚ) + 1)⁻¹ * c := by
  unfold moment
  rw [Polynomial.lsum_apply, Polynomial.sum_monomial_index]
  · simp
  · simp

/-- The moment functional integrates over [0,1]. -/
lemma moment_derivative (q : ℚ[X]) : moment (derivative q) = q.eval 1 - q.eval 0 := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [derivative_add, map_add, hp, hq, eval_add, eval_add]
    ring
  | monomial j c =>
    rcases j with _ | j
    · rw [derivative_monomial]
      simp
    · rw [derivative_monomial, moment_monomial]
      simp only [Nat.add_sub_cancel, eval_monomial, one_pow, mul_one]
      have hj : ((j : ℚ) + 1) ≠ 0 := by positivity
      push_cast
      field_simp
      simp

lemma moment_intCast_mul (k : ℤ) (p : ℚ[X]) : moment ((k : ℚ[X]) * p) = (k : ℚ) * moment p := by
  have e : ((k : ℚ[X]) * p) = (k : ℚ) • p := by
    rw [← Polynomial.C_mul']
    simp
  rw [e, map_smul, smul_eq_mul]

/-- Values of T at 0. -/
noncomputable def e (j : ℕ) : ℚ := (Chebyshev.T ℚ (j : ℤ)).eval 0

lemma e_zero : e 0 = 1 := by simp [e]
lemma e_one : e 1 = 0 := by simp [e]
lemma e_add_two (j : ℕ) : e (j + 2) = - e j := by
  unfold e
  have h := Chebyshev.T_add_two ℚ (j : ℤ)
  have c : ((j + 2 : ℕ) : ℤ) = (j : ℤ) + 2 := by push_cast; ring
  rw [c, h]
  simp

lemma e_even (i : ℕ) : e (2*i)=(-1)^i := by
  induction i with
  | zero => simp [e_zero]
  | succ i ih => rw [Nat.mul_succ,e_add_two,ih,pow_succ]; ring

lemma e_odd (i : ℕ) : e (2*i+1)=0 := by
  induction i with
  | zero => simp [e_one]
  | succ i ih => rw [show 2*i.succ+1=2*i+1+2 by omega,e_add_two,ih,neg_zero]

-- U_{-1}=0 makes the same formula valid for m=0.
lemma moment_U (m : ℕ) : moment (Chebyshev.U ℚ ((m:ℤ)-1))=(1-e m)/m := by
  by_cases h : m=0
  · simp [h,Chebyshev.U_neg_one]
  rw [eq_div_iff (by exact_mod_cast h : (m:ℚ)≠0),mul_comm]
  have t := moment_derivative (Chebyshev.T ℚ m)
  rw [Chebyshev.T_derivative_eq_U,moment_intCast_mul,Chebyshev.T_eval_one] at t
  simpa [e] using t

lemma formula (m : ℕ) :
    r (m+1)=((1+e m)/((m:ℚ)+2) - (1-e m)/m)/2 := by
  have h := congrArg moment (Chebyshev.two_mul_T_eq_U_sub_U ℚ ((m:ℤ)-1))
  rw [two_mul,map_add,←two_mul,map_sub,
    show (m:ℤ)-1+2=((m+2:ℕ):ℤ)-1 by omega,moment_U,moment_U,e_add_two,sub_neg_eq_add] at h
  rw [r,eq_div_iff (by norm_num),mul_comm]
  push_cast at h ⊢
  rw [show (m:ℤ)+2-1=m+1 by ring] at h
  exact h

lemma r_zero : r 0 = 1 := by
  unfold r
  have h : Chebyshev.T ℚ ((0 : ℕ) : ℤ) = monomial 0 1 := by simp
  rw [h, moment_monomial]
  norm_num

theorem main_closed (n : ℕ) (hn : 0 < n) :
    r n = if Even n then -1 / (((n : ℚ) - 1) * ((n : ℚ) + 1))
      else (-1 : ℚ) ^ ((n - 1) / 2) / (2 * (2 * (((n - 1) / 4 : ℕ) : ℚ) + 1)) := by
  obtain _|m := n
  · omega
  rw [formula,Nat.add_sub_cancel]
  by_cases h : Even (m+1)
  · rw [if_pos h]
    rw [Nat.even_iff] at h
    obtain ⟨i,rfl⟩ : ∃ i, m=2*i+1 := ⟨m/2,by omega⟩
    rw [e_odd]
    push_cast
    rw [add_sub_cancel_right]
    field_simp
    ring
  rw [if_neg h]
  rw [Nat.even_iff] at h
  obtain ⟨i,rfl|rfl⟩ : ∃ i, m=4*i ∨ m=4*i+2 := ⟨m/4,by omega⟩
  · rw [show e (4*i)=1 by rw [show 4*i=2*(2*i) by omega,e_even,(even_two_mul i).neg_one_pow],
      show 4*i/4=i by omega,show 4*i/2=2*i by omega,(even_two_mul i).neg_one_pow,
      sub_self,zero_div,sub_zero]
    push_cast
    field_simp
    ring
  · rw [show e (4*i+2)= -1 by rw [show 4*i+2=2*(2*i+1) by omega,e_even,
      (show Odd (2*i+1) from ⟨i,rfl⟩).neg_one_pow],
      show (4*i+2)/4=i by omega,show (4*i+2)/2=2*i+1 by omega,
      (show Odd (2*i+1) from ⟨i,rfl⟩).neg_one_pow,add_neg_cancel,zero_div]
    push_cast
    field_simp
    ring

lemma term_eq (n k : ℕ) (hn : 0 < n) (hk : 0 < k) :
    (1 - 2 * (((k ^ n / n : ℕ) : ℤ) - (((k ^ n - 1) / n : ℕ) : ℤ)))
      = if radical n ∣ k then (-1 : ℤ) else 1 := by
  obtain ⟨m, hm⟩ : ∃ m, k ^ n = m + 1 := ⟨k ^ n - 1, by have := Nat.pow_pos (n := n) hk; omega⟩
  have hdiv : (n ∣ k ^ n) ↔ radical n ∣ k := by
    unfold radical
    rw [Nat.dvd_pow_self_iff (by omega) (by omega), Nat.prod_primeFactors_dvd_iff (by omega)]
  rw [hm, Nat.add_sub_cancel, Nat.succ_div]
  by_cases h : radical n ∣ k
  · rw [if_pos h, if_pos (by rw [← hm]; exact hdiv.mpr h)]
    push_cast
    ring
  · rw [if_neg h, if_neg (by rw [← hm]; exact fun h' => h (hdiv.mp h'))]
    push_cast
    ring

lemma browne (n : ℕ) (hn : 0 < n) : browneProduct n = (-1 : ℤ) ^ (n / radical n) := by
  unfold browneProduct
  rw [Finset.prod_congr rfl (fun k hk => term_eq n k hn (by rw [Finset.mem_Ioc] at hk; omega)),
    Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one, Nat.Ioc_filter_dvd_card_eq_div]

-- For n=2m, the radical divides m iff m is even.
lemma parity (m : ℕ) (hm : m ≠ 0) :
    Even (2*m/radical (2*m)) ↔ Even m := by
  rw [even_iff_two_dvd,even_iff_two_dvd,radical,
    Nat.dvd_div_iff_mul_dvd (Nat.prod_primeFactors_dvd _),mul_comm _ 2,
    Nat.mul_dvd_mul_iff_left (by norm_num),Nat.prod_primeFactors_dvd_iff hm,
    Nat.primeFactors_mul (by norm_num) hm,Nat.Prime.primeFactors Nat.prime_two]
  rw [Finset.union_subset_iff,Finset.singleton_subset_iff,Nat.mem_primeFactors]
  simp [Nat.prime_two,hm]

theorem num_eq (n : ℕ) (hn : 0 < n) : (r (n + 1)).num = (-1 : ℤ) ^ (n / radical n) := by
  rw [main_closed _ (by omega),Nat.add_sub_cancel]
  split
  next h =>
    have ho : Odd n := by rw [Nat.even_iff] at h; rw [Nat.odd_iff]; omega
    rw [(Odd.of_dvd_nat ho (Nat.div_dvd_of_dvd (show radical n ∣ n from Nat.prod_primeFactors_dvd n))).neg_one_pow]
    have t := Rat.num_div_eq_of_coprime (a := -1) (b := (n:ℤ)*(n+2)) (by positivity) (by simp)
    push_cast at t ⊢
    rw [add_sub_cancel_right,show (n:ℚ)+1+1=n+2 by ring]
    exact t
  next h =>
    rw [Nat.even_iff] at h
    obtain ⟨m,rfl⟩ : ∃ m, n=2*m := ⟨n/2,by omega⟩
    rw [neg_one_pow_congr (parity m (by omega)),show 2*m/2=m by omega]
    have t := Rat.num_div_eq_of_coprime (a := (-1:ℤ)^m)
      (b := 2*(2*(((2*m)/4:ℕ):ℤ)+1)) (by positivity) (by simp [Int.natAbs_pow])
    push_cast at t
    exact t

end OMA.P164660

theorem OMA.solution : type_of% @OMA.S_oeis_a164660.main :=
  ⟨⟨OMA.P164660.r_zero, OMA.P164660.main_closed⟩,
    fun n hn => ⟨by rw [OMA.P164660.browne n hn]; exact OMA.P164660.num_eq n hn, OMA.P164660.browne n hn⟩⟩
