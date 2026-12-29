import OMAStatements.S_oeis_a087659
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open OMA.S_oeis_a087659 Finset

-- As in the first proof, use Legendre's formula, including 2! for
-- the extra factor two. Only the last two residues of k carry.
lemma floors (q a k : ℕ) (hq : 2≤q) :
    a/q+k/q+(k+1)/q+(k+2)/q+(a+k+3)/q ≤ 2/q+(a+k)/q+(a+3*k+3)/q := by
  by_cases t : q=2
  · subst q; omega
  rw [Nat.div_eq_of_lt (by omega : 2 < q)]
  have p : 0<q := by omega
  have e := Nat.div_add_mod k q
  have r := Nat.mod_lt k p
  have grow (x y u : ℕ) (h : x+q*u≤y) : x/q+u≤y/q := by
    rw [← Nat.add_mul_div_left x u p]
    exact Nat.div_le_div_right h
  have stay (u : ℕ) (h : k%q+u<q) : (k+u)/q=k/q := by
    rw [show k+u=q*(k/q)+(k%q+u) by omega,Nat.mul_add_div p,Nat.div_eq_of_lt h,add_zero]
  have inc (x y : ℕ) (h : y≤q) : (x+y)/q≤x/q+1 := by
    rw [← Nat.add_div_right x p]
    exact Nat.div_le_div_right (by omega)
  by_cases b : k%q+2<q
  · rw [stay 1 (by omega),stay 2 b]
    have u := grow a (a+k) (k/q) (by omega)
    have v := grow (a+k+3) (a+3*k+3) (2*(k/q)) (by rw [mul_left_comm q 2];omega)
    omega
  have u := inc k 2 hq
  have v := inc (a+k) 3 (by omega)
  by_cases c : k%q+1<q
  · rw [stay 1 c]
    have w := grow a (a+3*k+3) (3*(k/q)+2) (by rw [mul_add,mul_left_comm q 3];omega)
    omega
  have w := grow a (a+3*k+3) (3*(k/q)+3) (by rw [mul_add,mul_left_comm q 3];omega)
  have := inc k 1 (by omega)
  omega

lemma integral (a k : ℕ) :
    a.factorial*k.factorial*(k+1).factorial*(k+2).factorial*(a+k+3).factorial ∣
      (2:ℕ).factorial*(a+k).factorial*(a+3*k+3).factorial := by
  rw [← Nat.factorization_le_iff_dvd (by positivity) (by positivity)]
  intro p
  by_cases hp : p.Prime
  · have leg (x : ℕ) (h : x≤a+3*k+3) :
        x.factorial.factorization p=∑ j ∈ Ico 1 (a+3*k+4),x/p^j :=
      Nat.factorization_factorial hp (lt_of_le_of_lt (Nat.log_le_self _ _) (by omega))
    simp (disch := positivity) only [Nat.factorization_mul,Finsupp.add_apply]
    simp (disch := omega) only [leg,← sum_add_distrib]
    refine sum_le_sum fun j hj => floors _ _ _ ?_
    exact hp.two_le.trans (by simpa using Nat.pow_le_pow_right hp.pos (mem_Ico.mp hj).1)
  simp [Nat.factorization_eq_zero_of_not_prime _ hp]

theorem OMA.solution : type_of% @OMA.S_oeis_a087659.main := by
  intro n i hi
  have h := integral (n-i) i
  rw [Nat.sub_add_cancel hi,show n-i+3*i+3=n+2*i+3 by omega,show (2:ℕ).factorial=2 by rfl] at h
  apply (mul_dvd_mul_iff_left (by positivity : i.factorial*(n-i).factorial≠0)).mp
  rw [show ∀ c : ℕ,i.factorial*(n-i).factorial*(2*n.choose i*c)=
    2*(n.choose i*i.factorial*(n-i).factorial)*c from fun c => by ring,
    Nat.choose_mul_factorial_mul_factorial hi]
  simpa only [mul_assoc,mul_comm,mul_left_comm] using h
