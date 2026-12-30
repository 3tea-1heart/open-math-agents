import OMAStatements.S_oeis_a363569
import Mathlib.NumberTheory.Divisors
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open OMA.S_oeis_a363569 PowerSeries Finset
noncomputable section

def T (c : ℂ) (a b : ℕ) := c^(a-b)*(a.choose b : ℂ)

-- Clearing the stride j leaves an ordinary binomial coefficient and
-- a negative-binomial coefficient with transposed parameters.
lemma pair (c : ℂ) {j N : ℕ} (p : 0 < j) (q : 0 < N) :
    coeff N (posTerm c j) + coeff N (negTerm c j) = if j ∣ N then
      T c (2*j) (N/j-1) + T (-c) (N/j) (2*j-1) else 0 := by
  let G := (mk fun k => (-c)^k : PowerSeries ℂ)
  have a : posTerm c j = expand j p.ne' (X*(X+C c)^(2*j)) := by
    simp [posTerm,expand_X,expand_C,add_comm]
  have b : negTerm c j = expand j p.ne' (X^(2*j-1)*G^(2*j)) := by
    have e : invGeom c j = expand j p.ne' G := by
      ext i; simp [invGeom,coeff_expand,G]
    rw [negTerm,e,map_mul,map_pow,map_pow,expand_X,← pow_mul,
      Nat.mul_sub_left_distrib,mul_one,show 2*j^2=j*(2*j) by ring]
  rw [a,b,coeff_expand,coeff_expand]
  split
  next h =>
    have v := Nat.div_pos (Nat.le_of_dvd q h) p
    have d (n) : coeff n ((X+C c)^(2*j)) = T c (2*j) n := by
      rw [← Polynomial.coe_X,← Polynomial.coe_C,← Polynomial.coe_add,
        ← Polynomial.coe_pow,Polynomial.coeff_coe,Polynomial.coeff_X_add_C_pow]; rfl
    rw [← pow_one (X:PowerSeries ℂ),coeff_X_pow_mul',if_pos (show 1≤N/j from v),pow_one,d,coeff_X_pow_mul']
    congr 1
    split
    next l =>
      have r : G = rescale (-c) (mk 1) := by simp [G,rescale_mk]
      rw [r,← map_pow,coeff_rescale]
      conv_lhs => rhs; arg 2; rw [show 2*j=(2*j-1)+1 by omega]
      rw [mk_one_pow_eq_mk_choose_add,coeff_mk,Nat.add_sub_of_le l]; rfl
    next l => simp [T,Nat.choose_eq_zero_of_lt (by omega : N/j < 2*j-1)]
  next => simp

def c : ℂ := Complex.I

lemma formula (N : ℕ) (q : 0 < N) :
    coeff N A = ∑ j ∈ N.divisors, (T c (2*j) (N/j-1) + T (-c) (N/j) (2*j-1)) := by
  rw [A,coeff_mk,if_neg q.ne',zero_add]
  have e : N.divisors = (Icc 1 N).filter (· ∣ N) := by
    ext j
    simp only [Nat.mem_divisors,q.ne',ne_eq,not_false_eq_true,and_true,mem_filter,mem_Icc]
    exact ⟨fun h => ⟨⟨Nat.pos_of_dvd_of_pos h q,Nat.le_of_dvd q h⟩,h⟩,And.right⟩
  rw [e,sum_filter]
  exact sum_congr rfl fun j hj => pair c (mem_Icc.mp hj).1 q

lemma lastTerm {N : ℕ} (h : 1 < N) :
    T c (2*N) (N/N-1) + T (-c) (N/N) (2*N-1) = (c^2)^N := by
  simp [T,Nat.div_self (by omega : 0<N),Nat.choose_eq_zero_of_lt (by omega : 1 < 2*N-1),pow_mul]

lemma binary (m : ℕ) (hm : 0 < m) : coeff (2^m) A = (c^2)^(2^m) := by
  have t : 1 < 2^m := one_lt_pow₀ (by decide) hm.ne'
  rw [formula _ (by omega),Nat.divisors_prime_pow Nat.prime_two,sum_map,sum_range_succ]
  simp only [Function.Embedding.coeFn_mk,lastTerm t,add_eq_right]
  rw [sum_add_distrib,← sum_range_reflect (fun j => T (-c) (2^m/2^j) (2*2^j-1)) m,
    ← sum_add_distrib]
  refine sum_eq_zero fun i hi => ?_
  rw [mem_range] at hi
  let j := m-1-i
  have d (a b : ℕ) (h : a+b+1=m) : 2^m/2^a = 2*2^b := by
    rw [← h,add_assoc,pow_add,Nat.mul_div_cancel_left _ (by positivity),pow_succ']
  rw [d i j (by unfold j;omega),d j i (by unfold j;omega)]
  change T c (2*2^i) (2*2^j-1) + T (-c) (2*2^i) (2*2^j-1) = 0
  by_cases k : 2^i < 2^j
  · simp [T,Nat.choose_eq_zero_of_lt (by omega : 2*2^i < 2*2^j-1)]
  have g : Odd (2*2^i-(2*2^j-1)) := ⟨2^i-2^j,by have := Nat.two_pow_pos j;omega⟩
  simp [T,g.neg_pow]

lemma prime (p : ℕ) (hp : p.Prime) (l : 3 < p) :
    coeff p A = p*c^(p-1) + (c^2)^p := by
  rw [formula _ hp.pos,hp.divisors,sum_pair hp.ne_one.symm,lastTerm (by omega)]
  have t : Even (p-1) := by
    have := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
    exact ⟨(p-1)/2,by omega⟩
  simp [T,Nat.choose_eq_zero_of_lt (by omega : 2 < p-1),t.neg_pow,mul_comm]

theorem OMA.solution : type_of% @OMA.S_oeis_a363569.main := by
  constructor
  · intro m h
    have ev : Even (2^m) := even_iff_two_dvd.mpr (dvd_pow_self _ h.ne')
    rw [binary m h,c,Complex.I_sq,ev.neg_one_pow]
  · intro p hp l
    have o := hp.odd_of_ne_two (by omega)
    have e : Complex.I^(p-1) = (-1:ℂ)^((p-1)/2) := by
      conv_lhs => rw [show p-1=2*((p-1)/2) by have := Nat.odd_iff.mp o;omega,pow_mul,Complex.I_sq]
    rw [prime p hp l,c,e,Complex.I_sq,o.neg_one_pow,sub_eq_add_neg]
