import OMAReductions.R_oeis_a326929_R1_H1_R1

-- Reduction oeis-a326929.R1.H1.R1.H3.R1 of step oeis-a326929.R1.H1.R1.H3
-- Credit: @dotneet

/-!
A326929, odd numbers with a repeated prime. We retain the parent's
notation for decimal palindromes, and use the carry-free multiplication
argument from the squarefree case (#385263). The parent reduction is by
@zainhash. The crucial use of the full divisor condition is that this
multiplication rule holds even for divisors which are not coprime.

* Two and three distinct primes are impossible, with no bound on the
  number of digits. The finite tests compare high digits (from the
  reversed residues) and low digits of both the product and its divisor
  mean. Every possible extension of a surviving row is kernel-checked.
  Exceptional families with a fourth power use a digit argument instead.
* If 9 divides t, normalizing by 9 leaves a squarefree number u with
  binary decimal digits. Short leading and trailing windows force
  at least 23 primes in u, hence at least 2^23 digits.
* Otherwise a repeated prime ends in 1. A central coefficient of a
  square is a sum of squares. This forces any prime occurring three
  or four times to be 10^j+1. For a repeated prime of any other form
  the central digit is at least 5. The product of selected digits
  over all prime powers is at most 9. Thus at most three primes can
  be repeated, and the remaining single factors have small digits.
* The four hypotheses below are the residual obstructions for the
  explicit product formula for the mean. None is assumed in the
  elimination of the two- or three-prime cases.
-/

namespace OMA.R_oeis_a326929_R1_H1_R1_H3_R1
open Finset OMA.S_oeis_a326929 OMA.R_oeis_a326929_R1_H1_R1

private lemma no_five_nine {t x y : ℕ} (ht : t ≠ 0) (hs : spec t) (hxy : x*y ∣ t)
    (dx : x%10 = 5) (dy : y%10 = 9) : False := by
  have d : 5 ∣ x := by rw [Nat.dvd_iff_mod_eq_zero]; omega
  have hy : Pal y := hs.1 _ (Nat.mem_divisors.mpr ⟨(dvd_mul_left _ _).trans hxy, ht⟩)
  have h5 : Pal (5*y) := hs.1 _ (Nat.mem_divisors.mpr ⟨(mul_dvd_mul_right d y).trans hxy,ht⟩)
  have w := pal_at_log (by omega : y ≠ 0) hy
  rw [dy] at w
  have e : (5*y)%10 = 5 := by rw [Nat.mul_mod,dy]
  have w' := pal_window (k := Nat.log 10 y + 1) h5 (by rw [pow_succ]; omega)
    (by rw [pow_succ]; omega)
  rw [pow_succ,e] at w'
  omega

-- A one-digit carry could only happen for the endings 5 and 9.
private lemma digit_test : ∀ a b : Fin 10, a.val%2 = 1 → b.val%2 = 1 →
    a.val*b.val < (a.val*b.val%10 + 1)*10 →
    a.val*b.val%10*10 < (a.val+1)*(b.val+1) →
    (a.val = 5 ∧ b.val = 9) ∨ (a.val = 9 ∧ b.val = 5) := by decide +kernel

private lemma product_window {t x y : ℕ} (ht : t ≠ 0) (hs : spec t) (hxy : x*y ∣ t)
    (ox : Odd x) (oy : Odd y) :
    (x%10)*(y%10) < 10 ∧ Nat.log 10 (x*y) = Nat.log 10 x + Nat.log 10 y := by
  have px : Pal x := hs.1 _ (Nat.mem_divisors.mpr ⟨(dvd_mul_right _ _).trans hxy, ht⟩)
  have py : Pal y := hs.1 _ (Nat.mem_divisors.mpr ⟨(dvd_mul_left _ _).trans hxy, ht⟩)
  have pxy : Pal (x*y) := hs.1 _ (Nat.mem_divisors.mpr ⟨hxy,ht⟩)
  let k := Nat.log 10 x + Nat.log 10 y
  have wx := pal_at_log (by have := Nat.odd_iff.mp ox; omega : x ≠ 0) px
  have wy := pal_at_log (by have := Nat.odd_iff.mp oy; omega : y ≠ 0) py
  have lo : (x%10)*(y%10)*10^k ≤ x*y := by
    unfold k
    rw [pow_add,mul_mul_mul_comm]
    exact Nat.mul_le_mul wx.2.1 wy.2.1
  have hi : x*y < (x%10+1)*(y%10+1)*10^k := by
    unfold k
    rw [pow_add,mul_mul_mul_comm]
    exact Nat.mul_lt_mul'' wx.2.2 wy.2.2
  have hlo : 10^k ≤ x*y :=
    (show 10^k ≤ (x%10)*(y%10)*10^k by
      simpa using Nat.mul_le_mul_right (10^k) (show 1 ≤ x%10*(y%10) from Nat.mul_pos wx.1 wy.1)).trans lo
  have hhi : x*y < 100*10^k := hi.trans_le (Nat.mul_le_mul_right _ (by
    exact Nat.mul_le_mul (show x%10+1 ≤ 10 by omega) (show y%10+1 ≤ 10 by omega)))
  have win := pal_two_windows pxy hlo hhi
  rw [Nat.mul_mod] at win
  rcases win with w | w
  · have u : x*y < 10*10^k := w.2.2.trans_le (Nat.mul_le_mul_right _ (by omega))
    refine ⟨Nat.lt_of_mul_lt_mul_right (lo.trans_lt u),Nat.log_eq_of_pow_le_of_lt_pow hlo ?_⟩
    simpa only [pow_succ,Nat.mul_comm] using u
  · have he := digit_test ⟨x%10,by omega⟩ ⟨y%10,by omega⟩
      (by have := Nat.odd_iff.mp ox; dsimp; omega) (by have := Nat.odd_iff.mp oy; dsimp; omega)
      (Nat.lt_of_mul_lt_mul_right (lo.trans_lt w.2.2))
      (Nat.lt_of_mul_lt_mul_right (w.2.1.trans_lt hi))
    rcases he with ⟨h5,h9⟩ | ⟨h9,h5⟩
    · exact (no_five_nine ht hs hxy h5 h9).elim
    · rw [mul_comm] at hxy
      exact (no_five_nine ht hs hxy h5 h9).elim

private lemma distinct_coprime {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    p.Coprime q := hp.coprime_iff_not_dvd.mpr (fun h => hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp h))

-- Adapt the digit-polynomial construction in @zainhash's no_pal_fifth
-- (the imported reduction) to products of two different divisors.
section Products
open Polynomial

private lemma dec_poly {n : ℕ} (hn : n ≠ 0) (pal : Pal n) :
    ∃ P : ℕ[X], P.natDegree = Nat.log 10 n ∧ P.reverse = P ∧ P.eval 10 = n ∧
      ∀ i, P.coeff i = n/10^i%10 := by
  let l := Nat.digits 10 n
  let k := Nat.log 10 n
  have hl : l.length = k+1 := Nat.length_digits 10 n (by decide) hn
  have hp : 0 < l.length := by omega
  have rev : l.reverse = l := pal
  let P := Polynomial.ofFn l.length (fun i => l[i.val])
  have coeff (i : ℕ) (h : i < l.length) : P.coeff i = l[i] :=
    Polynomial.ofFn_coeff_eq_val_of_lt _ h
  have nz : P.coeff k ≠ 0 := by
    rw [coeff _ (by omega)]
    have g := Nat.getLast_digit_ne_zero 10 hn
    rw [List.getLast_eq_getElem] at g
    have he : (Nat.digits 10 n).length-1 = k := by change l.length-1 = k; omega
    simpa only [l,he] using g
  have hd : P.natDegree = k := by
    have lo := Polynomial.le_natDegree_of_ne_zero nz
    have hi := Polynomial.ofFn_natDegree_lt hp (fun i => l[i.val])
    change P.natDegree < l.length at hi
    omega
  refine ⟨P, hd, ?_, ?_, ?_⟩
  · ext i
    rw [Polynomial.coeff_reverse,hd]
    by_cases hi : i ≤ k
    · rw [Polynomial.revAt_le hi, coeff _ (by omega), coeff _ (by omega)]
      have hr : i < l.reverse.length := by rw [rev]; omega
      have he := List.getElem_reverse (l := l) hr
      calc
        l[k-i] = l[l.length-1-i] := by congr 1; omega
        _ = l.reverse[i] := he.symm
        _ = l[i] := by congr 1
    · rw [Polynomial.revAt_eq_self_of_lt (Nat.lt_of_not_ge hi)]
  · rw [show P = Polynomial.ofFn l.length (fun i => l[i.val]) from rfl,
        Polynomial.ofFn_eq_sum_monomial, Polynomial.eval_finsetSum]
    simp only [Polynomial.eval_monomial]
    rw [← digits_as_fin_sum]
    exact Nat.ofDigits_digits 10 n
  · intro i
    rw [← Nat.getD_digits n i (by decide : 2 ≤ 10)]
    by_cases small : i < l.length
    · exact (coeff i small).trans (List.getD_eq_getElem l 0 small).symm
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
      exact (List.getD_eq_default l 0 (not_lt.mp small)).symm

private lemma carry_free {t x y : ℕ} (ht : Odd t) (hs : spec t) (h : x*y ∣ t) (i : ℕ) :
    (∑ p ∈ antidiagonal i, (x / 10^p.1 % 10) * (y / 10^p.2 % 10)) = x*y / 10^i%10 := by
  have ht0 : t ≠ 0 := by have := Nat.odd_iff.mp ht; omega
  have hxy := ne_zero_of_dvd_ne_zero ht0 h
  have dx := (dvd_mul_right x y).trans h
  have dy := (dvd_mul_left y x).trans h
  obtain ⟨P,dP,rP,vP,cP⟩ := dec_poly (ne_zero_of_dvd_ne_zero ht0 dx)
    (hs.1 _ (Nat.mem_divisors.mpr ⟨dx,ht0⟩))
  obtain ⟨Q,dQ,rQ,vQ,cQ⟩ := dec_poly (ne_zero_of_dvd_ne_zero ht0 dy)
    (hs.1 _ (Nat.mem_divisors.mpr ⟨dy,ht0⟩))
  have logeq := (product_window ht0 hs h (ht.of_dvd_nat dx) (ht.of_dvd_nat dy)).2
  let A := P*Q
  have rev : A.reverse = A := by unfold A; rw [Polynomial.reverse_mul_of_domain,rP,rQ]
  have val : A.eval 10 = x*y := by unfold A; rw [Polynomial.eval_mul,vP,vQ]
  have deg : A.natDegree = Nat.log 10 (x*y) := by
    have nP : P ≠ 0 := fun hz => hxy (by rw [hz,Polynomial.eval_zero] at vP; rw [← vP,zero_mul])
    have nQ : Q ≠ 0 := fun hz => hxy (by rw [hz,Polynomial.eval_zero] at vQ; rw [← vQ,mul_zero])
    unfold A
    rw [Polynomial.natDegree_mul nP nQ,dP,dQ,logeq]
  let l := List.ofFn (fun i : Fin (A.natDegree+1) => A.coeff i)
  have same : l = Nat.digits 10 (x*y) := by
    have pal := List.Palindrome.of_reverse_eq (hs.1 _ (Nat.mem_divisors.mpr ⟨h,ht0⟩))
    apply palindrome_coeffs_unique (pal_poly_coeffs A rev) pal
    · rw [List.length_ofFn,deg,Nat.length_digits 10 (x*y) (by decide) hxy]
    · exact fun _ hd => Nat.digits_lt_base (by decide) hd
    · rw [poly_coeffs_value A _ le_rfl, val, Nat.ofDigits_digits]
  have he : A.coeff i = l.getD i 0 := by
    by_cases b : i < A.natDegree+1
    · have hlen : l.length = A.natDegree+1 := List.length_ofFn
      rw [List.getD_eq_getElem l 0 (show i < l.length by omega)]
      simp only [l, List.getElem_ofFn]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
        List.getD_eq_default l 0 (show l.length ≤ i by
          change (List.ofFn _).length ≤ i
          rw [List.length_ofFn]; omega)]
  rw [same, Nat.getD_digits _ _ (by decide : 2 ≤ 10)] at he
  simpa only [A, Polynomial.coeff_mul,cP,cQ] using he

end Products

-- Keep two, or three, specified summands of the carry-free convolution.
private lemma ends_le {t x y : ℕ} (ht : Odd t) (hs : spec t) (h : x*y ∣ t)
    {i : ℕ} (hi : 0 < i) :
    x%10*(y/10^i%10) + (x/10^i%10)*(y%10) ≤ x*y/10^i%10 := by
  let f := fun e : ℕ × ℕ => (x / 10^e.1 % 10)*(y / 10^e.2 % 10)
  have sub : {(0,i),(i,0)} ⊆ antidiagonal i := by
    simp [insert_subset_iff]
  have b := sum_le_sum_of_subset (f := f) sub
  rw [sum_pair (by simp [hi.ne,hi.ne'])] at b
  rw [← carry_free ht hs h i]
  simpa only [f,pow_zero,Nat.div_one] using b

private lemma binary {t x y : ℕ} (ht : Odd t) (hs : spec t) (h : x*y ∣ t)
    (hy : 5 ≤ y%10) (i : ℕ) : x / 10^i%10 ≤ 1 := by
  have b : x/10^i%10*(y%10) < 10 := by
    by_cases zero : i = 0
    · rw [zero,pow_zero,Nat.div_one]
      exact (product_window (by have := Nat.odd_iff.mp ht; omega) hs h
        (ht.of_dvd_nat ((dvd_mul_right _ _).trans h)) (ht.of_dvd_nat ((dvd_mul_left _ _).trans h))).1
    have h' := ends_le ht hs h (Nat.pos_of_ne_zero zero)
    omega
  have := Nat.mul_le_mul_left (x / 10^i%10) hy
  omega

-- Reverse the lowest h digits, retaining leading zeroes for short numbers.
section Reverse
variable (rev : ℕ → ℕ → ℕ)
variable (z : ∀ n, rev 0 n = 0)
variable (s : ∀ h n, rev (h+1) n = n%10 * 10^h + rev h (n/10))
include z s

private lemma rev_zero (h : ℕ) : rev h 0 = 0 := by
  induction h with
  | zero => exact z _
  | succ h ih => simp [s, ih]

private lemma rev_mod (h x : ℕ) : rev h (x % 10^h) = rev h x := by
  induction h generalizing x with
  | zero => rw [z, z]
  | succ h ih =>
    rw [s, s h x, pow_succ, Nat.mod_mul_left_mod, Nat.mod_mul_left_div_self, ih]

private lemma rev_small (h x : ℕ) : rev h x < 10^h := by
  induction h generalizing x with
  | zero => simp [z]
  | succ h ih =>
    have hx := Nat.mod_lt x (by decide : 0 < 10)
    have hy := Nat.mul_le_mul_right (10^h) (show x % 10 ≤ 9 by omega)
    rw [s, pow_succ]
    have := ih (x/10)
    omega

private lemma rev_drop (h x : ℕ) : rev (h+1) x / 10 = rev h x := by
  induction h generalizing x with
  | zero => simp [s, z]
  | succ h ih =>
    rw [s, pow_succ, ← Nat.mul_assoc, Nat.add_comm, Nat.add_mul_div_right _ _ (by decide),
      ih, s h x, Nat.add_comm]

private lemma rev_list (h : ℕ) (l : List ℕ) (digits : ∀ x ∈ l, x < 10) :
    rev h (Nat.ofDigits 10 l) * 10^l.length ≤ Nat.ofDigits 10 l.reverse * 10^h ∧
    Nat.ofDigits 10 l.reverse * 10^h < (rev h (Nat.ofDigits 10 l)+1) * 10^l.length := by
  induction h generalizing l with
  | zero =>
    simp only [z, zero_mul, pow_zero, mul_one, zero_add, one_mul, Nat.zero_le, true_and]
    rw [← List.length_reverse (as := l)]
    exact Nat.ofDigits_lt_base_pow_length (by decide) (fun d h => digits d (List.mem_reverse.mp h))
  | succ h ih =>
    cases l with
    | nil => simp [rev_zero rev z s]
    | cons a l =>
      have ha : a < 10 := digits a (by simp)
      obtain ⟨lo,hi⟩ := ih l (fun x hx => digits x (by simp [hx]))
      rw [Nat.ofDigits_cons, List.reverse_cons, Nat.ofDigits_append,
        List.length_reverse, Nat.ofDigits_singleton, List.length_cons,
        s, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha, Nat.add_mul_div_left _ _ (by decide),
        Nat.div_eq_of_lt ha, Nat.zero_add, pow_succ, pow_succ]
      constructor <;> linarith only [lo,hi]

private lemma high_window {n k : ℕ} (hn : n ≠ 0) (hp : Pal n) (hk : Nat.log 10 n = k) (a : ℕ) :
    rev (a+1) n * 10^k ≤ n * 10^a ∧ n * 10^a < (rev (a+1) n + 1) * 10^k := by
  have w := rev_list rev z s (a+1) (Nat.digits 10 n) (fun _ h => Nat.digits_lt_base (by decide) h)
  unfold Pal at hp
  rw [hp, Nat.ofDigits_digits, Nat.length_digits 10 n (by decide) hn, hk, pow_succ, pow_succ] at w
  constructor <;> linarith only [w.1, w.2]
end Reverse

-- Read one further place of a number, from either end.
private lemma lift_dec (x D b : ℕ) :
    x % (D*b) = x % D + (x / D % b)*D := by
  have hh := Nat.mod_add_div (x % (D*b)) D
  rw [Nat.mod_mul_right_mod, Nat.mod_mul_right_div_self, Nat.mul_comm D] at hh
  exact hh.symm

private lemma lift_pow (x i : ℕ) :
    x % 10^(i+1) = x % 10^i + (x/10^i%10)*10^i := by
  rw [pow_succ, lift_dec]

private lemma rev_step (rev : ℕ → ℕ → ℕ) (z : ∀ n, rev 0 n = 0)
    (s : ∀ h n, rev (h+1) n = n%10*10^h + rev h (n/10)) (i x : ℕ) :
    rev (i+1) x = 10*rev i x + x/10^i%10 := by
  induction i generalizing x with
  | zero => simp [s,z]
  | succ i ih =>
    rw [s, ih, s i x, Nat.div_div_eq_div_mul, pow_succ']
    ring

private lemma rev_one (rev : ℕ → ℕ → ℕ) (z : ∀ n, rev 0 n = 0)
    (s : ∀ h n, rev (h+1) n = n%10*10^h + rev h (n/10)) {i x : ℕ}
    (h : x % 10^(i+1) = 1) : rev (i+1) x = 10^i := by
  rw [← rev_mod rev z s,h,s]
  simp [rev_zero rev z s]

-- If the window fits the number, the strict upper bound already pays for +1.
private lemma inc_window {x k b w : ℕ} (fit : k ≤ b)
    (h : x*10^k < (w+1)*10^b) : (x+1)*10^k ≤ (w+1)*10^b := by
  obtain ⟨v,hv⟩ := Nat.pow_dvd_pow 10 fit
  rw [hv,Nat.mul_comm (10^k) v,← Nat.mul_assoc] at h ⊢
  exact Nat.mul_le_mul_right _ (Nat.lt_of_mul_lt_mul_right h)

private lemma from_one (rev : ℕ → ℕ → ℕ) (z : ∀ n, rev 0 n = 0)
    (s : ∀ h n, rev (h+1) n = n%10*10^h + rev h (n/10))
    {x k : ℕ} (hk : 1 ≤ k) (e : x%10^k = 1) :
    rev (k+1) x = 10^k + x/10^k%10 := by
  obtain ⟨i,hi⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  subst k
  rw [rev_step rev z s,rev_one rev z s e,pow_succ']

-- Advancing a row explores all ten choices for each next decimal digit.
private lemma lift_digit (n D : ℕ) :
    n % D + D * ((n / D) % 10) = n % (10*D) := by
  rw [← Nat.mod_mul_left_div_self, ← Nat.mod_mul_left_mod n 10 D]
  exact Nat.mod_add_div _ _

-- Multiplication is carry-free even for overlapping divisors.
private lemma power_data {t p : ℕ} (ht : Odd t) (hs : spec t)
    {a : ℕ} (h : p^a ∣ t) :
    (p%10)^a = p^a%10 ∧ Nat.log 10 (p^a) = Nat.log 10 p * a := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ] at h
    have op := ht.of_dvd_nat ((dvd_mul_left _ _).trans h)
    have v := ih ((dvd_mul_right _ _).trans h)
    have w := product_window (by have := Nat.odd_iff.mp ht; omega) hs h op.pow op
    rw [pow_succ,pow_succ,w.2,v.2,Nat.mul_succ, v.1]
    exact ⟨by rw [Nat.mul_mod, Nat.mod_eq_of_lt w.1],rfl⟩

private lemma power_mean {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime) (ne : p ≠ q)
    (hs : spec (p^a*q^b)) :
    ∃ m : ℕ, Pal m ∧ (a+1)*(b+1)*m =
      (∑ i ∈ range (a+1), p^i)*(∑ i ∈ range (b+1), q^i) := by
  have cop := ((distinct_coprime hp hq ne).pow_left a).pow_right b
  obtain ⟨_,hd,hm⟩ := hs
  have hc : (p^a*q^b).divisors.card = (a+1)*(b+1) := by
    rw [cop.card_divisors_mul]
    simp [Nat.divisors_prime_pow hp,Nat.divisors_prime_pow hq]
  have he : (p^a*q^b).divisors.sum id = (∑ i ∈ range (a+1), p^i)*(∑ i ∈ range (b+1), q^i) := by
    change (∑ d ∈ (p^a*q^b).divisors, d) = _
    rw [cop.sum_divisors_mul]
    simp [Nat.divisors_prime_pow hp,Nat.divisors_prime_pow hq]
  rw [hc,he] at hd hm
  exact ⟨_,hm,Nat.mul_div_cancel' (Nat.dvd_iff_mod_eq_zero.mpr hd)⟩

private lemma geom_bounds (p a : ℕ) (pos : 0 < p) :
    p^a ≤ ∑ i ∈ range (a+1), p^i ∧
    (∑ i ∈ range (a+1), p^i) ≤ (p+1)^a ∧
    (∑ i ∈ range (a+1), p^i) ≤ (a+1)*p^a := by
  have hi : (∑ i ∈ range (a+1), p^i) ≤ (a+1)*p^a := by
    have u := sum_le_sum (s := range (a+1)) (f := fun i => p^i) (g := fun _ => p^a)
      (fun i hi => Nat.pow_le_pow_right pos (by simp at hi; omega))
    simpa using u
  refine ⟨by rw [sum_range_succ]; omega,?_,hi⟩
  clear hi
  induction a with
  | zero => simp
  | succ a ih =>
    rw [sum_range_succ,pow_succ,pow_succ]
    have := Nat.mul_le_mul_right p (Nat.pow_le_pow_left (Nat.le_succ p) a)
    linarith only [this,ih]

private lemma geom_mod (p a D : ℕ) :
    (∑ i ∈ range (a+1), (p%D)^i) % D = (∑ i ∈ range (a+1), p^i)%D := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [sum_range_succ,sum_range_succ (fun i => p^i),Nat.add_mod, ih,← Nat.pow_mod,← Nat.add_mod]

private lemma power_scale {t m d : ℕ}
    (n : t ≠ 0) (low : t ≤ d*m) (hd : d ≤ 100) (mt : m ≤ t) :
    ∃ j ∈ ([1,10,100] : List ℕ), 10^(Nat.log 10 t) = j*10^(Nat.log 10 m) := by
  have a := Nat.log_mono_right (b := 10) mt
  have b : t < 10^(Nat.log 10 m + 1 + 1 + 1) := by
    have := Nat.lt_pow_succ_log_self (by decide : 1 < 10) m
    have := Nat.mul_le_mul_right m hd
    rw [pow_succ,pow_succ]
    omega
  have c := Nat.log_lt_of_lt_pow n b
  rcases (show Nat.log 10 t = Nat.log 10 m ∨ Nat.log 10 t = Nat.log 10 m+1 ∨
      Nat.log 10 t = Nat.log 10 m+1+1 by omega) with h | h | h
  · exact ⟨1,by simp,by rw [h,one_mul]⟩
  · exact ⟨10,by simp,by rw [h,pow_succ']⟩
  · exact ⟨100,by simp,by rw [h,pow_succ',pow_succ']; ring⟩

private lemma geom_opt {p k w : ℕ} (hp : p.Prime)
    (lo : w*10^(Nat.log 10 p) ≤ p*10^k)
    (hi : p*10^k < (w+1)*10^(Nat.log 10 p)) (a : ℕ) :
    let D := 10^k
    let P := 10^(Nat.log 10 p)
    let x := p%(10*D)
    let opt := (w^a,(w+1)^a)::(if 1 < x ∧ x < D ∧ w*10^(Nat.log 10 x) = x*D
      then
        let g := (∑ i ∈ range (a+1), x^i)*(D/10^(Nat.log 10 x))^a
        [(g,g)]
      else [])
    ∃ v ∈ opt, v.1*P^a ≤ (∑ i ∈ range (a+1), p^i)*D^a ∧
      (∑ i ∈ range (a+1), p^i)*D^a ≤ v.2*P^a := by
  let P := 10^(Nat.log 10 p)
  let D := 10^k
  let G := ∑ i ∈ range (a+1), p^i
  have d : 0 < D := by unfold D; positivity
  by_cases h : p < D
  · have v : P ∣ D := Nat.pow_dvd_pow _ (Nat.log_lt_of_lt_pow hp.ne_zero h).le
    have dv := Nat.div_mul_cancel v
    have t : p*(D/P) < w+1 := by
      apply Nat.lt_of_mul_lt_mul_right (a := P)
      rw [mul_assoc,dv]
      exact hi
    have eq : w*P = p*D := by
      refine le_antisymm lo ?_
      have le := Nat.mul_le_mul_right P (show p*(D/P) ≤ w by omega)
      rwa [mul_assoc,dv] at le
    have val : G*(D/P)^a*P^a = G*D^a := by rw [mul_assoc,← mul_pow,dv]
    refine ⟨(G*(D/P)^a,G*(D/P)^a),?_,val.le,val.ge⟩
    apply List.mem_cons_of_mem
    have sub : p%(10*10^k) = p := Nat.mod_eq_of_lt (by unfold D at h; omega)
    rw [sub, if_pos ⟨hp.one_lt,h,eq⟩]
    exact List.mem_singleton.mpr rfl
  · have fit := Nat.le_log_of_pow_le (by decide : 1 < 10) (not_lt.mp h)
    have up := inc_window fit hi
    obtain ⟨gl,gu,_⟩ := geom_bounds p a hp.pos
    refine ⟨(w^a,(w+1)^a), List.mem_cons_self,?_,?_⟩
    · rw [← mul_pow]
      exact (Nat.pow_le_pow_left lo a).trans (by rw [mul_pow]; exact Nat.mul_le_mul_right _ gl)
    · apply (Nat.mul_le_mul_right _ gu).trans
      rw [← mul_pow,← mul_pow]
      exact Nat.pow_le_pow_left up a

private lemma plain_scale {p q P Q a b D w x y : ℕ}
    (hd : 0 < D) (ha : 0 < a) (hb : 0 < b)
    (pl : x*P ≤ p*D) (pu : p*D < (x+1)*P)
    (ql : y*Q ≤ q*D) (qu : q*D < (y+1)*Q)
    (tl : w*(P^a*Q^b) ≤ p^a*q^b*D) (tu : p^a*q^b*D < (w+1)*(P^a*Q^b)) :
    x^a*y^b*D < (w+1)*D^(a+b) ∧ w*D^(a+b) < (x+1)^a*(y+1)^b*D := by
  have l := Nat.mul_le_mul (Nat.pow_le_pow_left pl a) (Nat.pow_le_pow_left ql b)
  have u := Nat.mul_lt_mul'' (Nat.pow_lt_pow_left pu (by omega : a ≠ 0))
    (Nat.pow_lt_pow_left qu (by omega : b ≠ 0))
  simp only [mul_pow] at l u
  rw [pow_add]
  constructor
  · apply Nat.lt_of_mul_lt_mul_right (a := P^a*Q^b)
    linarith only [Nat.mul_le_mul_right D l,Nat.mul_lt_mul_of_pos_right tu (by positivity : 0 < D^a*D^b)]
  · apply Nat.lt_of_mul_lt_mul_right (a := P^a*Q^b)
    linarith only [Nat.mul_lt_mul_of_pos_right u hd,Nat.mul_le_mul_right (D^a*D^b) tl]

private lemma geom_scale {G H P Q a b D w xl yl xu yu m d M j : ℕ}
    (hd : 0 < D) (dp : 0 < d) (mp : 0 < M)
    (pl : xl*P^a ≤ G*D^a) (pu : G*D^a ≤ xu*P^a)
    (ql : yl*Q^b ≤ H*D^b) (qu : H*D^b ≤ yu*Q^b)
    (mean : d*m = G*H) (scale : P^a*Q^b = j*M)
    (ml : w*M ≤ m*D) (mu : m*D < (w+1)*M) :
    xl*yl*D*j < (w+1)*d*D^(a+b) ∧ w*d*D^(a+b) ≤ xu*yu*D*j := by
  have l := Nat.mul_le_mul pl ql
  have u := Nat.mul_le_mul pu qu
  rw [pow_add]
  have e := congrArg (· * (D^a*D^b*D)) mean
  constructor
  · apply Nat.lt_of_mul_lt_mul_right (a := M)
    linarith only [Nat.mul_le_mul_right D l, e, congrArg (· * (xl*yl*D)) scale,
      Nat.mul_lt_mul_of_pos_right mu (show 0 < d*D^a*D^b by positivity)]
  · apply Nat.le_of_mul_le_mul_right _ mp
    linarith only [Nat.mul_le_mul_right D u,e,congrArg (· * (xu*yu*D)) scale,
      Nat.mul_le_mul_right (d*D^a*D^b) ml]

-- Recover the correct possible value of the mean modulo the window,
-- without assuming that the number of divisors is coprime to ten.
private lemma residue {m d y L : ℕ} (dp : 0 < d) (lp : 0 < L) (h : d*m%L = y) :
    ∃ e ∈ List.range d, (y+L*e)%d = 0 ∧ (y+L*e)/d = m%L := by
  let z := d*(m%L)
  have r : z%L = y := by unfold z; rw [Nat.mul_mod_mod,h]
  have rr := Nat.mod_add_div z L
  rw [r] at rr
  have cap : z/L < d := (Nat.div_lt_iff_lt_mul lp).mpr
    (Nat.mul_lt_mul_of_pos_left (Nat.mod_lt m lp) dp)
  refine ⟨z/L,List.mem_range.mpr cap,?_⟩
  rw [rr]
  unfold z
  exact ⟨by simp, Nat.mul_div_cancel_left _ dp⟩

private lemma pair_log {t p q a b : ℕ} (ho : Odd t) (hs : spec t) (eq : p^a*q^b = t) :
    ((p%10)^a*(q%10)^b < 10) ∧
    10^(Nat.log 10 t) = (10^(Nat.log 10 p))^a*(10^(Nat.log 10 q))^b := by
  have ne : t ≠ 0 := by have := Nat.odd_iff.mp ho; omega
  have dp := (dvd_mul_right _ _).trans eq.dvd
  have dq := (dvd_mul_left _ _).trans eq.dvd
  have w := product_window ne hs eq.dvd (ho.of_dvd_nat dp) (ho.of_dvd_nat dq)
  obtain ⟨u,v⟩ := power_data ho hs dp
  obtain ⟨s,z⟩ := power_data ho hs dq
  rw [u,s,← eq,w.2,v,z,pow_add,pow_mul,pow_mul]
  exact ⟨w.1,rfl⟩

set_option maxHeartbeats 1300000 in
private lemma pair_necessary (rev : ℕ → ℕ → ℕ) (rz : ∀ n, rev 0 n = 0)
    (rs : ∀ h n, rev (h+1) n = n%10*10^h + rev h (n/10))
    {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime) (ne : p ≠ q)
    (ho : Odd (p^a*q^b)) (hs : spec (p^a*q^b))
    (ha : 1 ≤ a) (hb : 1 ≤ b) (ca : a ≤ 4) (cb : b ≤ 4) (k : ℕ) :
    let r := p%(10*10^k)
    let s := q%(10*10^k)
    (let D := 10^k
    let x := rev (k+1) r
    let y := rev (k+1) s
    let v := rev (k+1) (r^a*s^b)
    let opts := fun e z w : ℕ => (w^e,(w+1)^e)::(if 1 < z ∧ z < D ∧ w*10^(Nat.log 10 z) = z*D
      then
        let g := (∑ i ∈ range (e+1), z^i)*(D/10^(Nat.log 10 z))^e
        [(g,g)]
      else [])
    let d := (a+1)*(b+1)
    let V := ((∑ i ∈ range (a+1), r^i)*(∑ i ∈ range (b+1), s^i))%(10*D)
    decide (x^a*y^b*D < (v+1)*D^(a+b) ∧ v*D^(a+b) < (x+1)^a*(y+1)^b*D) &&
      (List.range d).any fun e =>
        let c := V+10*D*e
        let u := rev (k+1) (c/d)
        c%d == 0 && c/d%10 != 0 && (opts a r x).any fun l =>
          (opts b s y).any fun h => [1,10,100].any fun j =>
            decide (l.1*h.1*D*j < (u+1)*d*D^(a+b) ∧ u*d*D^(a+b) ≤ l.2*h.2*D*j)) = true := by
  let D := 10^k
  let r := p%(10*D)
  let s := q%(10*D)
  let d := (a+1)*(b+1)
  let t := p^a*q^b
  have dd : 0 < D := by unfold D; positivity
  have dp : 0 < d := by unfold d; positivity
  have dc : d ≤ 25 := Nat.mul_le_mul (show a+1 ≤ 5 by omega) (show b+1 ≤ 5 by omega)
  have tn : t ≠ 0 := by unfold t; have := Nat.odd_iff.mp ho; omega
  have pp := hs.1 p (Nat.mem_divisors.mpr
    ⟨(dvd_pow_self _ (by omega : a ≠ 0)).trans (dvd_mul_right _ _),tn⟩)
  have pq := hs.1 q (Nat.mem_divisors.mpr
    ⟨(dvd_pow_self _ (by omega : b ≠ 0)).trans (dvd_mul_left _ _),tn⟩)
  have pt := hs.1 t (Nat.mem_divisors.mpr ⟨dvd_rfl,tn⟩)
  have hlog := (pair_log ho hs (p := p) (q := q) (a := a) (b := b) rfl).2
  have P := high_window rev rz rs hp.ne_zero pp rfl k
  have Q := high_window rev rz rs hq.ne_zero pq rfl k
  have T := high_window rev rz rs tn pt rfl k
  unfold t at T
  rw [hlog] at T
  have raw := plain_scale dd ha hb P.1 P.2 Q.1 Q.2 T.1 T.2
  obtain ⟨m,pm,hm⟩ := power_mean hp hq ne hs
  have gp := geom_bounds p a hp.pos
  have gq := geom_bounds q b hq.pos
  have low : t ≤ d*m := (Nat.mul_le_mul gp.1 gq.1).trans hm.ge
  have mt : m ≤ t := by
    apply Nat.le_of_mul_le_mul_left _ dp
    unfold d t
    linarith only [hm,Nat.mul_le_mul gp.2.2 gq.2.2]
  obtain ⟨j,jmem,jval⟩ := power_scale tn low (by omega) mt
  unfold t at jval
  rw [hlog] at jval
  have mn : m ≠ 0 := by
    intro h; rw [h,mul_zero] at low; omega
  have M := high_window rev rz rs mn pm rfl k
  obtain ⟨L,lm,ll,lu⟩ := geom_opt hp P.1 P.2 a
  obtain ⟨U,um,ul,uu⟩ := geom_opt hq Q.1 Q.2 b
  have mean := geom_scale dd dp (by positivity) ll lu ul uu hm jval M.1 M.2
  have rem : d*m%(10*D) = ((∑ i ∈ range (a+1), r^i)*(∑ i ∈ range (b+1), s^i))%(10*D) := by
    unfold d r s
    rw [hm,Nat.mul_mod,Nat.mul_mod (∑ i ∈ range (a+1), (p%(10*D))^i),geom_mod,geom_mod]
  obtain ⟨e,em,ex,ey⟩ := residue dp (by positivity) rem
  have rm (x : ℕ) : rev (k+1) (x%(10*10^k)) = rev (k+1) x := by
    rw [← pow_succ',rev_mod rev rz rs]
  have rt : rev (k+1) ((p%(10*10^k))^a*(q%(10*10^k))^b) = rev (k+1) (p^a*q^b) := by
    rw [← rm (p^a*q^b),← rm ((p%(10*10^k))^a*(q%(10*10^k))^b)]
    simp only [Nat.mul_mod,← Nat.pow_mod, Nat.mod_mod]
  dsimp only
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true,beq_iff_eq,bne_iff_ne,rt,rm]
  refine ⟨raw,e,em,⟨ex,?_⟩,L,lm,U,um,j,jmem,?_⟩
  · unfold r s D at ey
    rw [ey,Nat.mod_mul_right_mod]
    exact (pal_at_log mn pm).1.ne'
  · unfold r s D at ey
    rw [ey,rm]
    exact mean

private lemma lift_pair (pred : ℕ → ℕ → ℕ → Bool) (k p q : ℕ)
    (before after : List (ℕ × ℕ)) (mem : (p%10^k,q%10^k) ∈ before)
    (pass : pred k (p%(10*10^k)) (q%(10*10^k)) = true)
    (test : (before.all fun t => (List.range 10).all fun i => (List.range 10).all fun j =>
      let x := t.1 + 10^k*i
      let y := t.2 + 10^k*j
      !pred k x y || decide ((x,y) ∈ after)) = true) :
    (p%10^(k+1),q%10^(k+1)) ∈ after := by
  have h (x : ℕ) : (x/10^k)%10 ∈ List.range 10 := List.mem_range.mpr (Nat.mod_lt _ (by decide))
  have a := List.all_eq_true.mp test _ mem
  have b := List.all_eq_true.mp a _ (h p)
  have c := List.all_eq_true.mp b _ (h q)
  simp only [lift_digit,pass,Bool.not_true,Bool.false_or,decide_eq_true_eq] at c
  rwa [pow_succ']

-- At each level, check all 100 ways to attach one digit to each factor.
set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
private lemma pair_tables :
  let rev := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
    (fun h f n => n%10 * 10^h + f (n/10))
  let test := fun a b k r s : ℕ =>
    let D := 10^k
    let x := rev (k+1) r
    let y := rev (k+1) s
    let v := rev (k+1) (r^a*s^b)
    let opts := fun e z w : ℕ => (w^e,(w+1)^e)::(if 1 < z ∧ z < D ∧ w*10^(Nat.log 10 z) = z*D
      then
        let g := (∑ i ∈ range (e+1), z^i)*(D/10^(Nat.log 10 z))^e
        [(g,g)]
      else [])
    let d := (a+1)*(b+1)
    let V := ((∑ i ∈ range (a+1), r^i)*(∑ i ∈ range (b+1), s^i))%(10*D)
    decide (x^a*y^b*D < (v+1)*D^(a+b) ∧ v*D^(a+b) < (x+1)^a*(y+1)^b*D) &&
      (List.range d).any fun e =>
        let c := V+10*D*e
        let u := rev (k+1) (c/d)
        c%d == 0 && c/d%10 != 0 && (opts a r x).any fun l =>
          (opts b s y).any fun h => [1,10,100].any fun j =>
            decide (l.1*h.1*D*j < (u+1)*d*D^(a+b) ∧ u*d*D^(a+b) ≤ l.2*h.2*D*j)
  ∀ a b p q : ℕ, 2 ≤ a → a ≤ 4 → 1 ≤ b → b ≤ a → ¬(a = 4 ∧ b = 1) →
    (p%10 = 1 ∨ p%10 = 3) → (q%10 = 1 ∨ q%10 = 3) → (p%10)^a*(q%10)^b < 10 →
    (∀ k : ℕ, test a b k (p%(10*10^k)) (q%(10*10^k)) = true) → False := by
  intro rev test a b p q ha ca hb cb ex ep eq bd valid
  have cases' : (a = 2 ∧ b = 1) ∨ (a = 2 ∧ b = 2) ∨
      (a = 3 ∧ b = 1) ∨ (a = 3 ∧ b = 2) ∨ (a = 3 ∧ b = 3) ∨
      (a = 4 ∧ b = 2) ∨ (a = 4 ∧ b = 3) ∨ (a = 4 ∧ b = 4) := by omega
  rcases cases' with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · have h1 : (p%10,q%10) ∈ ([(1,1),(1,3),(3,1)] : List (ℕ × ℕ)) := by
      rcases ep with u | u <;> rcases eq with v | v <;> simp [u,v] at bd ⊢
    have h2 := lift_pair (test 2 1) 1 p q _
      [(1,53),(1,73),(1,93),(11,13),(11,33),(3,1),(13,1)] h1 (valid 1) (by decide +kernel)
    have h3 := lift_pair (test 2 1) 2 p q _
      [(13,1)] h2 (valid 2) (by decide +kernel)
    have h4 := lift_pair (test 2 1) 3 p q _
      [(1013,1)] h3 (valid 3) (by decide +kernel)
    have h5 := lift_pair (test 2 1) 4 p q _
      [] h4 (valid 4) (by decide +kernel)
    exact List.not_mem_nil h5
  · have h1 : (p%10,q%10) ∈ ([(1,1),(1,3),(3,1)] : List (ℕ × ℕ)) := by
      rcases ep with u | u <;> rcases eq with v | v <;> simp [u,v] at bd ⊢
    have h2 := lift_pair (test 2 2) 1 p q _
      [(1,3),(3,1)] h1 (valid 1) (by decide +kernel)
    have h3 := lift_pair (test 2 2) 2 p q _
      [] h2 (valid 2) (by decide +kernel)
    exact List.not_mem_nil h3
  · have h1 : (p%10,q%10) ∈ ([(1,1),(1,3)] : List (ℕ × ℕ)) := by
      rcases ep with u | u <;> rcases eq with v | v <;> simp [u,v] at bd ⊢
    have h2 := lift_pair (test 3 1) 1 p q _
      [(1,1),(1,11),(1,21),(1,31),(1,41),(11,1),(11,3)] h1 (valid 1) (by decide +kernel)
    have h3 := lift_pair (test 3 1) 2 p q _
      [(1,111),(1,521),(1,621),(1,721),(1,821),(1,921),(101,221),(101,321),(101,421),(101,521),(101,621),(1,41),(1,241)] h2 (valid 2) (by decide +kernel)
    have h4 := lift_pair (test 3 1) 3 p q _
      [(1,4821),(1,6821),(1,7821),(1,8821),(1,9821),(1001,1821),(1001,3821),(1001,4821),(1001,5821),(1001,6821),(1,1241),(1,2241),(1,3241),(1,4241),(1,5241),(1,6241),(1,7241),(1,8241)] h3 (valid 3) (by decide +kernel)
    have h5 := lift_pair (test 3 1) 4 p q _
      [] h4 (valid 4) (by decide +kernel)
    exact List.not_mem_nil h5
  · have h1 : (p%10,q%10) ∈ ([(1,1),(1,3)] : List (ℕ × ℕ)) := by
      rcases ep with u | u <;> rcases eq with v | v <;> simp [u,v] at bd ⊢
    have h2 := lift_pair (test 3 2) 1 p q _
      [(1,1),(1,11),(1,21),(1,31),(11,1),(1,3),(1,13)] h1 (valid 1) (by decide +kernel)
    have h3 := lift_pair (test 3 2) 2 p q _
      [(1,11),(1,311),(1,411),(101,11),(1,21),(1,121),(1,221)] h2 (valid 2) (by decide +kernel)
    have h4 := lift_pair (test 3 2) 3 p q _
      [] h3 (valid 3) (by decide +kernel)
    exact List.not_mem_nil h4
  · have h1 : (p%10,q%10) ∈ ([(1,1)] : List (ℕ × ℕ)) := by
      rcases ep with u | u <;> rcases eq with v | v <;> simp [u,v] at bd ⊢
    have h2 := lift_pair (test 3 3) 1 p q _
      [(1,1),(1,11),(11,1)] h1 (valid 1) (by decide +kernel)
    have h3 := lift_pair (test 3 3) 2 p q _
      [(1,1),(1,101),(1,201),(101,1),(101,101),(201,1)] h2 (valid 2) (by decide +kernel)
    have h4 := lift_pair (test 3 3) 3 p q _
      [(1,1),(1,1001),(1001,1)] h3 (valid 3) (by decide +kernel)
    have h5 := lift_pair (test 3 3) 4 p q _
      [] h4 (valid 4) (by decide +kernel)
    exact List.not_mem_nil h5
  · have h1 : (p%10,q%10) ∈ ([(1,1),(1,3)] : List (ℕ × ℕ)) := by
      rcases ep with u | u <;> rcases eq with v | v <;> simp [u,v] at bd ⊢
    have h2 := lift_pair (test 4 2) 1 p q _
      [(1,1),(1,11),(1,21),(1,31),(11,1),(1,3)] h1 (valid 1) (by decide +kernel)
    have h3 := lift_pair (test 4 2) 2 p q _
      [] h2 (valid 2) (by decide +kernel)
    exact List.not_mem_nil h3
  · have h1 : (p%10,q%10) ∈ ([(1,1)] : List (ℕ × ℕ)) := by
      rcases ep with u | u <;> rcases eq with v | v <;> simp [u,v] at bd ⊢
    have h2 := lift_pair (test 4 3) 1 p q _
      [(1,1),(1,11),(11,1)] h1 (valid 1) (by decide +kernel)
    have h3 := lift_pair (test 4 3) 2 p q _
      [(1,11)] h2 (valid 2) (by decide +kernel)
    have h4 := lift_pair (test 4 3) 3 p q _
      [(1,11),(1,1011)] h3 (valid 3) (by decide +kernel)
    have h5 := lift_pair (test 4 3) 4 p q _
      [] h4 (valid 4) (by decide +kernel)
    exact List.not_mem_nil h5
  · have h1 : (p%10,q%10) ∈ ([(1,1)] : List (ℕ × ℕ)) := by
      rcases ep with u | u <;> rcases eq with v | v <;> simp [u,v] at bd ⊢
    have h2 := lift_pair (test 4 4) 1 p q _
      [(1,1),(1,11),(11,1)] h1 (valid 1) (by decide +kernel)
    have h3 := lift_pair (test 4 4) 2 p q _
      [] h2 (valid 2) (by decide +kernel)
    exact List.not_mem_nil h3

private lemma cut_digits {t x y : ℕ} (ht : Odd t) (hs : spec t) (h : x*y ∣ t)
    {i j : ℕ} (hj : 0 < j) (hi : j < i) :
    x%10*(y/10^i%10) + (x/10^i%10)*(y%10) + (x/10^j%10)*(y/10^(i-j)%10) ≤ x*y/10^i%10 := by
  let f := fun e : ℕ × ℕ => (x / 10^e.1 % 10)*(y / 10^e.2 % 10)
  have sub : {(j,i-j),(0,i),(i,0)} ⊆ antidiagonal i := by
    simp [insert_subset_iff, Nat.add_sub_of_le hi.le]
  have b := sum_le_sum_of_subset (f := f) sub
  rw [sum_insert (by simp [hj.ne',hi.ne]),sum_pair (by simp; omega)] at b
  change _ ≤ ∑ e ∈ antidiagonal i, (x/10^e.1%10)*(y/10^e.2%10) at b
  rw [carry_free ht hs h] at b
  simp only [f,pow_zero,Nat.div_one] at b
  omega

private lemma one_piece {t x y : ℕ} (ht : Odd t) (hs : spec t) (d : x*y ∣ t) (i j : ℕ) :
    x/10^i%10*(y/10^j%10) ≤ x*y/10^(i+j)%10 := by
  rw [← carry_free ht hs d]
  exact single_le_sum (f := fun e : ℕ × ℕ => x/10^e.1%10*(y/10^e.2%10))
    (fun _ _ => Nat.zero_le _) (show (i,j) ∈ antidiagonal (i+j) by simp)

private lemma nontrivial_square {t x : ℕ} (ht : Odd t) (hs : spec t) (d : x^2 ∣ t)
    (hx : 1 < x) (u : x%10 = 1) :
    0 < Nat.log 10 x ∧ 2 ≤ x^2 / 10^(Nat.log 10 x)%10 := by
  have b := Nat.log_pos (by decide : 1 < 10) (show 10 ≤ x by omega)
  have ne : t ≠ 0 := by have := Nat.odd_iff.mp ht; omega
  have xp := hs.1 _ (Nat.mem_divisors.mpr
    ⟨(dvd_pow_self x (by decide : 2 ≠ 0)).trans d,ne⟩)
  have l := pal_at_log (by omega : x ≠ 0) xp
  rw [u] at l
  rw [pow_two] at d ⊢
  have v := ends_le ht hs d b
  rw [u, Nat.div_eq_of_lt_le l.2.1 l.2.2] at v
  exact ⟨b,by omega⟩

private lemma leading_place {x : ℕ} (ox : Odd x) (px : Pal x) :
    x/10^(Nat.log 10 x) = x%10 := by
  have w := pal_at_log (by have := Nat.odd_iff.mp ox; omega : x ≠ 0) px
  exact Nat.div_eq_of_lt_le w.2.1 w.2.2

private lemma symmetry_digit {p i : ℕ} (hp : 0 < p) (pal : Pal p) (hi : i ≤ Nat.log 10 p) :
    p/10^(Nat.log 10 p-i)%10 = p/10^i%10 := by
  obtain ⟨P,d,r,_,c⟩ := dec_poly hp.ne' pal
  have w := congrArg (fun F : Polynomial ℕ => F.coeff i) r
  change P.reverse.coeff i = P.coeff i at w
  rw [Polynomial.coeff_reverse,d,Polynomial.revAt_le hi,c,c] at w
  exact w

-- A fourth power forces the middle digit of p² down to 2. Any internal
-- digit of p would contribute its square there in addition to the two ends.
private lemma fourth_shape {t p : ℕ} (ht : Odd t) (hs : spec t) (d : p^4 ∣ t)
    (hp : 1 < p) (u : p%10 = 1) :
    p = 10^(Nat.log 10 p) + 1 ∧ 6 ≤ p^4 / 10^(Nat.log 10 p+Nat.log 10 p)%10 := by
  have n : t ≠ 0 := by have := Nat.odd_iff.mp ht; omega
  have d2 := (pow_dvd_pow p (by decide : 2 ≤ 4)).trans d
  have dp := (dvd_pow_self p (by decide : 2 ≠ 0)).trans d2
  have px := hs.1 _ (Nat.mem_divisors.mpr ⟨dp,n⟩)
  have pp := hs.1 _ (Nat.mem_divisors.mpr ⟨d2,n⟩)
  have op := ht.of_dvd_nat dp
  have l := leading_place op px
  rw [u] at l
  have l' := leading_place (ht.of_dvd_nat d2) pp
  obtain ⟨e,v⟩ := power_data ht hs d2
  rw [u] at e
  rw [Nat.mul_two] at v
  have u' : p^2%10 = 1 := e.symm
  rw [v,u'] at l'
  obtain ⟨b,mid⟩ := nontrivial_square ht hs d2 hp u
  let a := Nat.log 10 p
  have d4 : p^2*p^2 ∣ t := by rw [← pow_add]; exact d
  have h := cut_digits ht hs d4 b (show a < a+a by unfold a; omega)
  rw [u', l', Nat.add_sub_cancel_left, ← pow_add] at h
  have bd : 6 ≤ p^4/10^(a+a)%10 ∧ p^2/10^a%10 = 2 := by
    have cap := Nat.mod_lt (p^4/10^(a+a)) (by decide : 0 < 10)
    have x : p^2/10^a%10 < 3 := by
      by_contra! high
      have g := Nat.mul_le_mul high high
      change 1*(1%10)+(1%10)*1+p^2/10^a%10*(p^2/10^a%10) ≤ p^4/10^(a+a)%10 at h
      omega
    have z : p^2/10^a%10 = 2 := le_antisymm (Nat.le_of_lt_succ x) mid
    rw [z] at h
    exact ⟨h,z⟩
  have empty (i : ℕ) (hi : 0 < i) (ia : i < a) : p/10^i%10 = 0 := by
    have c := cut_digits ht hs (show p*p ∣ t by rwa [← pow_two]) hi ia
    rw [u,l,symmetry_digit (by omega : 0 < p) px ia.le,← pow_two p, bd.2] at c
    by_contra e
    have pos := Nat.mul_pos (Nat.pos_of_ne_zero e) (Nat.pos_of_ne_zero e)
    omega
  have tail (i : ℕ) (hi : 1 ≤ i) (ia : i ≤ a) : p%10^i = 1 := by
    induction i,hi using Nat.le_induction with
    | base => exact u
    | succ i hi ih => rw [lift_pow,empty i hi ia,zero_mul,add_zero,ih (by omega)]
  have z := Nat.mod_add_div p (10^a)
  rw [tail a b le_rfl,l,mul_one,add_comm] at z
  exact ⟨z.symm,bd.1⟩

private lemma fourth_bits {t p q : ℕ} (ht : Odd t) (hs : spec t) (d : p^4*q ∣ t)
    (hp : 1 < p) (u : p%10 = 1) :
    p = 10^(Nat.log 10 p) + 1 ∧ ∀ i, q/10^i%10 ≤ 1 := by
  obtain ⟨a,b⟩ := fourth_shape ht hs ((dvd_mul_right _ _).trans d) hp u
  refine ⟨a,fun i => ?_⟩
  have v := one_piece ht hs d (Nat.log 10 p+Nat.log 10 p) i
  have h := Nat.mul_le_mul_right (q/10^i%10) b
  omega

private lemma four_sum {P S : ℕ} (big : 10 ≤ P)
    (e : S = P^4+5*P^3+10*P^2+10*P+5) :
    (P+5)*P^3 ≤ S ∧ 2*S ≤ (2*P+13)*P^3 := by
  constructor
  · linarith only [e,Nat.zero_le (P^2),Nat.zero_le P]
  · linarith only [e,big,Nat.mul_le_mul_right P big,Nat.mul_le_mul_right (P^2) big]

private lemma four_prefix {F P Q S q m : ℕ} (pq : 0 < Q) (big : 10 ≤ P)
    (e : 10*m = S*(q+1)) (up : 2*S ≤ (2*P+13)*P^3)
    (cap : (q+1)*F ≤ (F+2)*Q) (fp : F ≤ P) :
    10*m*F < (F+10)*(P^4*Q) := by
  have le : (2*P+13)*(F+2) < 2*P*(F+10) := by linarith only [fp,big]
  have lt := Nat.mul_lt_mul_of_pos_right le (show 0 < P^3*Q by positivity)
  rw [e]
  linarith only [lt,Nat.mul_le_mul up cap]

private lemma four_close {P Q S q m : ℕ} (pq : 0 < Q) (big : 10 ≤ P)
    (e : 10*m = S*(q+1)) (up : 2*S ≤ (2*P+13)*P^3)
    (cap : (q+1)*(10*P) ≤ (10*P+2)*Q) :
    10*m*P < (P+7)*(P^4*Q) := by
  have le : (2*P+13)*(10*P+2) < 20*P*(P+7) := by linarith only [big]
  have lt := Nat.mul_lt_mul_of_pos_right le (show 0 < P^3*Q by positivity)
  rw [e]
  linarith only [lt,Nat.mul_le_mul up cap]

private lemma q_bound {q k : ℕ} (hq : q.Prime) (pq : Pal q)
    (bit : ∀ i, q/10^i%10 ≤ 1)
    (hk : 1 ≤ k) (tail : q%10^k = 1) :
    (q+1)*10^k ≤ (10^k+2)*10^(Nat.log 10 q) := by
  let rev := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
    (fun h f n => n%10 * 10^h + f (n/10))
  have rz : ∀ n, rev 0 n = 0 := fun _ => rfl
  have rs : ∀ h n, rev (h+1) n = n%10*10^h + rev h (n/10) := fun _ _ => rfl
  have fit : k ≤ Nat.log 10 q := Nat.le_log_of_pow_le (by decide) (by
    by_contra! lt
    exact hq.ne_one ((Nat.mod_eq_of_lt lt).symm.trans tail))
  have inc := inc_window fit (high_window rev rz rs hq.ne_zero pq rfl k).2
  rw [from_one rev rz rs hk tail] at inc
  exact inc.trans (Nat.mul_le_mul_right _ (by have := bit k; omega))

private lemma ten_log {m k : ℕ} (lo : 10^k ≤ 10*m) (hi : 10*m < 2*10^k) :
    10^k = 10*10^(Nat.log 10 m) := by
  have n : 0 < 10^k := by positivity
  have kp : k ≠ 0 := by intro h; subst k; simp at lo hi; omega
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero kp
  rw [pow_succ'] at lo hi ⊢
  have c : Nat.log 10 m = a := Nat.log_eq_of_pow_le_of_lt_pow (by omega)
    (by rw [pow_succ]; omega)
  rw [c]

private lemma next_zero {q m P w i : ℕ}
    (e : 2*m = (1+2*P+10*P*w)*(q+1))
    (d : 10^i ∣ P) (b : q/10^i%10 ≤ 1)
    (mm : m%10^i = 1) (qm : q%10^i = 1) :
    q%10^(i+1) = 1 := by
  obtain ⟨z,hz⟩ := d
  have a := Nat.mod_add_div m (10^i)
  have c := Nat.mod_add_div q (10^i)
  rw [mm] at a
  rw [qm] at c
  rw [hz] at e
  have v : 2*(m/10^i) = q/10^i + 2*(z*(1+5*w)*(q+1)) := by
    apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 10^i)
    linarith only [a,c,e]
  rw [lift_pow,qm,show q/10^i%10 = 0 by omega,zero_mul,add_zero]

private lemma four_tail {q m S P a Q : ℕ} (hq : q.Prime) (pq : Pal q)
    (pm : Pal m) (nm : m ≠ 0) (bit : ∀ i, q/10^i%10 ≤ 1) (units : q%10 = 1)
    (hQ : Q = 10^(Nat.log 10 q)) (ae : P = 10^a) (big : 10 ≤ P) (ap : 1 ≤ a)
    (mean : 10*m = S*(q+1)) (up : 2*S ≤ (2*P+13)*P^3)
    (tm : P^4*Q = 10*10^(Nat.log 10 m))
    (mt : 10*m < 2*(P^4*Q))
    {w : ℕ} (e : 2*m = (1+2*P+10*P*w)*(q+1)) :
    m%P = 1 ∧ q%(10*P) = 1 := by
  let rev := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
    (fun h f n => n%10 * 10^h + f (n/10))
  have rz : ∀ n, rev 0 n = 0 := fun _ => rfl
  have rs : ∀ h n, rev (h+1) n = n%10*10^h + rev h (n/10) := fun _ _ => rfl
  have pos : 0 < Q := by rw [hQ]; positivity
  have mu : m%10 = 1 := by
    have v := pal_at_log nm pm
    rw [tm] at mt
    by_contra ne
    have := Nat.mul_le_mul_right (10^(Nat.log 10 m)) (by omega : 2 ≤ m%10)
    omega
  have aux (i : ℕ) (hi : 1 ≤ i) (ia : i ≤ a) : m%10^i = 1 ∧ q%10^(i+1) = 1 := by
    induction i,hi using Nat.le_induction with
    | base =>
      exact ⟨mu,next_zero e (by rw [ae]; exact Nat.pow_dvd_pow _ ap) (bit 1) mu units⟩
    | succ i hi ih =>
      obtain ⟨l,r⟩ := ih (by omega)
      have cap := q_bound hq pq bit (by omega) r
      rw [← hQ] at cap
      have fp : 10^(i+1) ≤ P := by rw [ae]; exact Nat.pow_le_pow_right (by decide) ia
      have u := four_prefix pos big mean up cap fp
      rw [tm,pow_succ] at u
      have low := (high_window rev rz rs nm pm rfl i).1
      rw [from_one rev rz rs hi l] at low
      have small : m/10^i%10 = 0 := by
        by_contra bad
        have v := Nat.mul_le_mul_right (10^(Nat.log 10 m))
          (by omega : 1 ≤ m/10^i%10)
        linarith only [v,u,low]
      have m' : m%10^(i+1) = 1 := by rw [lift_pow,small,zero_mul,add_zero,l]
      exact ⟨m',next_zero e (by rw [ae]; exact Nat.pow_dvd_pow _ ia) (bit _) m' r⟩
  rw [ae,← pow_succ']
  exact aux a ap le_rfl

private lemma four_clash {P q m w : ℕ} (pb : 0 < P)
    (e : 2*m = (1+2*P+10*P*w)*(q+1)) (l : m%P = 1) (r : q%(10*P) = 1)
    (hi : m/P%10 < 7) (lo : 5 ≤ m/P%10) : False := by
  have a := Nat.mod_add_div m P
  have b := Nat.mod_add_div q (10*P)
  rw [l] at a
  rw [r] at b
  let y := q/(10*P)
  have v : m/P = 2+5*(y+2*w+2*P*y+10*P*w*y) := by
    apply Nat.eq_of_mul_eq_mul_left pb
    have ee : 2*m = (1+2*P+10*P*w)*(1+10*P*y+1) := by
      rw [e]; unfold y; rw [b]
    linarith only [a,ee]
  omega

-- For p = P+1, the mean satisfies 10m=(P⁴+5P³+10P²+10P+5)(q+1).
-- Its next exposed digit must be 5 or 6 by size, but 2 or 7 by congruence.
set_option maxHeartbeats 1200000 in
private lemma no_fourth {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (ne : p ≠ q)
    (ht : Odd (p^4*q)) (hs : spec (p^4*q)) (ep : p%10 = 1) (eq : q%10 = 1) :
    False := by
  let rev := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
    (fun h f n => n%10 * 10^h + f (n/10))
  have rz : ∀ n, rev 0 n = 0 := fun _ => rfl
  have rs : ∀ h n, rev (h+1) n = n%10*10^h + rev h (n/10) := fun _ _ => rfl
  obtain ⟨pv,bit⟩ := fourth_bits ht hs (dvd_refl _) hp.one_lt ep
  have nz : p^4*q ≠ 0 := by have := Nat.odd_iff.mp ht; omega
  have pq := hs.1 q (Nat.mem_divisors.mpr ⟨dvd_mul_left _ _,nz⟩)
  have sol : spec (p^4*q^1) := by rwa [pow_one]
  obtain ⟨m,pm,hm⟩ := power_mean hp hq ne sol
  let a := Nat.log 10 p
  let P := 10^a
  let Q := 10^(Nat.log 10 q)
  let S := P^4+5*P^3+10*P^2+10*P+5
  have a1 : 1 ≤ a := Nat.log_pos (by decide) (by have := hp.one_lt; omega)
  have big : 10 ≤ P := Nat.pow_le_pow_right (by decide : 0 < 10) a1
  have pp : 0 < P := by omega
  have qp : 0 < Q := by unfold Q; positivity
  have ql : Q ≤ q+1 := (Nat.pow_log_le_self _ hq.ne_zero).trans (Nat.le_succ _)
  change p = P+1 at pv
  have mean : 10*m = S*(q+1) := by
    rw [pv] at hm
    simp only [sum_range_succ,sum_range_zero,pow_zero,pow_one] at hm
    unfold S
    linarith only [hm]
  obtain ⟨low,up⟩ := four_sum big (show S = _ from rfl)
  obtain ⟨t,hp10⟩ : 10 ∣ P := dvd_pow_self 10 (by omega)
  have mod : 2*m = (1+2*P+10*P*(2*t+10*t^2+20*t^3))*(q+1) := by
    unfold S at mean
    rw [hp10] at mean ⊢
    linarith only [mean]
  have b1 : (q+1)*10 ≤ (10+2)*Q := q_bound hq pq bit (k := 1) le_rfl eq
  have mlt := four_prefix qp big mean up b1 big
  have mt : 10*m < 2*(P^4*Q) := by omega
  have lb : (P+5)*(P^4*Q) ≤ 10*m*P := by
    rw [mean]
    linarith only [Nat.mul_le_mul_right P (Nat.mul_le_mul low ql)]
  have ml : P^4*Q ≤ 10*m := by
    apply Nat.le_of_mul_le_mul_right _ pp
    linarith only [lb,Nat.zero_le (P^4*Q)]
  have tm : P^4*Q = 10*10^(Nat.log 10 m) := by
    have y : P^4*Q = 10^(a*4+Nat.log 10 q) := by rw [pow_add,pow_mul]
    rw [y] at ml mt ⊢
    exact ten_log ml mt
  have nm : m ≠ 0 := by
    have : 0 < P^4*Q := by positivity
    omega
  obtain ⟨l,r⟩ := four_tail hq pq pm nm bit eq rfl (show P = 10^a from rfl)
    big a1 mean up tm mt mod
  have close := four_close qp big mean up
    (by rw [← pow_succ'] at r ⊢; exact q_bound hq pq bit (by omega) r)
  have w := high_window rev rz rs nm pm rfl a
  rw [from_one rev rz rs a1 l] at w
  change (P+m/P%10)*10^(Nat.log 10 m) ≤ m*P ∧
    m*P < (P+m/P%10+1)*10^(Nat.log 10 m) at w
  rw [tm] at lb close
  apply four_clash pp mod l r
  · apply Nat.lt_of_mul_lt_mul_right (a := 10^(Nat.log 10 m))
    linarith only [w.1,close]
  · apply Nat.le_of_lt_succ
    apply Nat.lt_of_mul_lt_mul_right (a := 10^(Nat.log 10 m))
    linarith only [w.2,lb]

private lemma square_last {t p : ℕ} (ht : Odd t) (hs : spec t) (d : p^2 ∣ t) :
    p%10 = 1 ∨ p%10 = 3 := by
  have odd := Nat.odd_iff.mp (ht.of_dvd_nat ((dvd_pow_self p (by decide : 2 ≠ 0)).trans d))
  have e := (power_data ht hs d).1
  by_contra h
  have w := Nat.pow_le_pow_left (show 5 ≤ p%10 by omega) 2
  omega

private lemma partner_last {t p q : ℕ} (ht : Odd t) (hs : spec t)
    (hp : p.Prime) (d : p^2*q ∣ t) :
    q%10 = 1 ∨ q%10 = 3 := by
  have d2 := (dvd_mul_right _ _).trans d
  have odd := Nat.odd_iff.mp (ht.of_dvd_nat ((dvd_mul_left _ _).trans d))
  by_contra h
  have low : 5 ≤ q%10 := by omega
  have y := binary ht hs d low
  rcases square_last ht hs d2 with u | u
  · have b := (nontrivial_square ht hs d2 hp.one_lt u).2
    have := y (Nat.log 10 p)
    omega
  · have e := (power_data ht hs d2).1
    rw [u] at e
    have z := y 0
    simp only [pow_zero,Nat.div_one] at z
    omega

set_option maxHeartbeats 2000000 in
private lemma pair_impossible {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime) (ne : p ≠ q)
    (ha : 2 ≤ a) (ca : a ≤ 4) (hb : 1 ≤ b) (cb : b ≤ a)
    (ho : Odd (p^a*q^b)) (hs : spec (p^a*q^b)) : False := by
  let rev := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
    (fun h f n => n%10 * 10^h + f (n/10))
  have rz : ∀ n, rev 0 n = 0 := fun _ => rfl
  have rs : ∀ h n, rev (h+1) n = n%10*10^h + rev h (n/10) := fun _ _ => rfl

  have d := mul_dvd_mul (pow_dvd_pow p ha) (dvd_pow_self q (by omega : b ≠ 0))
  have ep := square_last ho hs ((dvd_mul_right _ _).trans d)
  have eq := partner_last ho hs hp d
  have bound := (pair_log ho hs (p := p) (q := q) (a := a) (b := b) rfl).1
  by_cases h : a = 4 ∧ b = 1
  · obtain ⟨rfl,rfl⟩ := h
    rw [pow_one] at ho hs bound
    have u : p%10 = 1 := by
      rcases ep with u | u
      · exact u
      rcases eq with v | v <;> simp [u,v] at bound
    have v := (fourth_bits ho hs (dvd_refl _) hp.one_lt u).2 0
    simp only [pow_zero,Nat.div_one] at v
    exact no_fourth hp hq ne ho hs u (by omega)
  apply pair_tables a b p q ha ca hb cb h ep eq bound
  intro k
  exact pair_necessary rev rz rs hp hq ne ho hs (by omega) hb ca (by omega) k

private lemma repeated_exists {t : ℕ} (ns : ¬ Squarefree t) :
    ∃ p : ℕ, p.Prime ∧ p^2 ∣ t := by
  rw [Nat.squarefree_iff_prime_squarefree] at ns
  push Not at ns
  simpa only [pow_two] using ns

-- The last remaining possibility with two distinct primes has exponents
-- (4,1). It is handled above by an unbounded digit induction.
private lemma no_two {t : ℕ} (ht : Odd t) (ns : ¬ Squarefree t)
    (hc : t.primeFactors.card = 2) (b : ∀ p, t.factorization p ≤ 4)
    (hs : spec t) : False := by
  have nz : t ≠ 0 := by have := Nat.odd_iff.mp ht; omega
  obtain ⟨p,q,pq,h⟩ := card_eq_two.mp hc
  obtain ⟨hp,dp,_⟩ := Nat.mem_primeFactors.mp (show p ∈ t.primeFactors by simp [h])
  obtain ⟨hq,dq,_⟩ := Nat.mem_primeFactors.mp (show q ∈ t.primeFactors by simp [h])
  have lp : 1 ≤ t.factorization p := (hp.pow_dvd_iff_le_factorization nz).mp (by rwa [pow_one])
  have lq : 1 ≤ t.factorization q := (hq.pow_dvd_iff_le_factorization nz).mp (by rwa [pow_one])
  have f : t = p^t.factorization p * q^t.factorization q := by
    have e := Nat.prod_primeFactors_pow_factorization nz
    rwa [h,prod_pair pq] at e
  obtain ⟨r,hr,dr⟩ := repeated_exists ns
  have dr' := (hr.pow_dvd_iff_le_factorization nz).mp dr
  have where' := Nat.mem_primeFactors.mpr
    ⟨hr,(dvd_pow_self r (by decide : 2 ≠ 0)).trans dr,nz⟩
  rw [h,mem_insert,mem_singleton] at where'
  have big : 2 ≤ t.factorization p ∨ 2 ≤ t.factorization q := by
    rcases where' with rfl | rfl
    · exact Or.inl dr'
    · exact Or.inr dr'
  rcases le_total (t.factorization p) (t.factorization q) with hle | hle
  · rw [mul_comm] at f
    exact pair_impossible hq hp pq.symm (by omega) (b q) lp hle (f ▸ ht) (f ▸ hs)
  · exact pair_impossible hp hq pq (by omega) (b p) lq hle (f ▸ ht) (f ▸ hs)

-- The central coefficient of p² is the sum of the squares of the digits of p.
-- If this is at most four, an interior digit gives either a central one
-- (three ones make a multiple of 3), or two reflected ones (a factorization).
private lemma square_shape {t p : ℕ} (ht : Odd t) (hs : spec t) (d : p^2 ∣ t)
    (hp : p.Prime) (u : p%10 = 1) (h : p^2 / 10^(Nat.log 10 p)%10 ≤ 4) :
    p = 10^(Nat.log 10 p) + 1 := by
  have nz : t ≠ 0 := by have := Nat.odd_iff.mp ht; omega
  have dp := (dvd_pow_self p (by decide : 2 ≠ 0)).trans d
  have px := hs.1 _ (Nat.mem_divisors.mpr ⟨dp,nz⟩)
  let a := Nat.log 10 p
  let f := fun i : ℕ => p/10^i%10
  have a0 : 0 < a := (nontrivial_square ht hs d hp.one_lt u).1
  have l : p/10^a = 1 := (leading_place (ht.of_dvd_nat dp) px).trans u
  have x : f 0 = 1 := by simpa only [f,pow_zero,Nat.div_one] using u
  have y : f a = 1 := by simp [f,l]
  have upper : ∑ i ∈ range (a+1), f i ≤ 4 := by
    rw [pow_two] at d h
    rw [← carry_free ht hs d, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
    refine le_trans (sum_le_sum ?_) h
    intro i hi
    have ia : i ≤ Nat.log 10 p := Nat.le_of_lt_succ (mem_range.mp hi)
    change f i ≤ f i * (p/10^(Nat.log 10 p-i)%10)
    rw [symmetry_digit hp.pos px ia]
    exact Nat.le_mul_self _
  have eval (S : Finset ℕ) (sub : S ⊆ range (a+1))
      (cover : ∀ k ∈ range (a+1), k ∉ S → f k = 0) :
      p = ∑ k ∈ S, f k * 10^k := by
    have hsum (i : ℕ) : p%10^i = ∑ k ∈ range i, f k * 10^k := by
      induction i with
      | zero => rw [pow_zero,Nat.mod_one,sum_range_zero]
      | succ i ih => rw [lift_pow,ih,sum_range_succ]
    have z := hsum (a+1)
    rw [Nat.mod_eq_of_lt (Nat.lt_pow_succ_log_self (by decide) p)] at z
    rw [sum_subset sub (fun k hk h => by rw [cover k hk h,zero_mul])]
    exact z
  have central (i : ℕ) (hi : 0 < i) (ia : i < a) (nz : f i ≠ 0) : a-i = i := by
    by_contra ne
    have e : f (a-i) = f i := symmetry_digit hp.pos px ia.le
    have j : 0 < a-i := by omega
    have ja : a-i < a := by omega
    let S : Finset ℕ := {a-i,i,0,a}
    have sub : S ⊆ range (a+1) := by
      simp [S,insert_subset_iff,ia.trans (Nat.lt_succ_self a),ja.trans (Nat.lt_succ_self a)]
    have v := sum_le_sum_of_subset (f := f) sub
    have ve : ∑ k ∈ S, f k = f i+(f i+(1+1)) := by
      rw [show S = insert (a-i) {i,0,a} from rfl,
        sum_insert (by simp [ne,j.ne',ja.ne]),sum_insert (by simp [hi.ne',ia.ne]),
        sum_pair a0.ne,e,x,y]
    have fi : f i = 1 := by omega
    have cover (k : ℕ) (hk : k ∈ range (a+1)) (nk : k ∉ S) : f k = 0 := by
      have bound := sum_le_sum_of_subset (f := f) (insert_subset hk sub)
      rw [sum_insert nk,ve,fi] at bound
      omega
    have pm := eval S sub cover
    rw [show S = insert (a-i) {i,0,a} from rfl,
      sum_insert (by simp [ne,j.ne',ja.ne]),sum_insert (by simp [hi.ne',ia.ne]),
      sum_pair a0.ne,e,x,y,fi] at pm
    have fac : p = (10^i+1)*(10^(a-i)+1) := by
      rw [add_mul,mul_add,← pow_add,Nat.add_sub_of_le ia.le]
      simpa only [one_mul,pow_zero,mul_one,add_comm,add_left_comm,add_assoc] using pm
    have div : 10^i+1 ∣ p := ⟨_,fac⟩
    have fs : 10^i+1 < p := by
      rw [fac,mul_add,mul_one]
      exact Nat.lt_add_of_pos_left (by positivity)
    have rn : 0 < 10^i := by positivity
    rcases (Nat.dvd_prime hp).mp div with he|he <;> omega
  have empty (i : ℕ) (hi : 0 < i) (ia : i < a) : p/10^i%10 = 0 := by
    change f i = 0
    by_contra ne
    have eq := central i hi ia ne
    have c := cut_digits ht hs (show p*p ∣ t by rwa [← pow_two]) hi ia
    rw [u,l,eq,← pow_two p] at c
    change 1*(1%10)+(1%10)*1+f i*f i ≤ p^2/10^a%10 at c
    change p^2/10^a%10 ≤ 4 at h
    have fi : f i = 1 := by
      by_contra fi
      have b := Nat.mul_le_mul (show 2 ≤ f i by omega) (show 2 ≤ f i by omega)
      omega
    have sub : {i,0,a} ⊆ range (a+1) := by simp [insert_subset_iff,ia.trans (Nat.lt_succ_self a)]
    have cover (k : ℕ) (hk : k ∈ range (a+1)) (nk : k ∉ ({i,0,a} : Finset ℕ)) : f k = 0 := by
      simp only [mem_insert,mem_singleton] at nk
      rw [mem_range] at hk
      by_contra bad
      have := central k (by omega) (by omega) bad
      omega
    have pm := eval _ sub cover
    rw [sum_insert (by simp [hi.ne',ia.ne]),sum_pair a0.ne,fi,x,y] at pm
    have mod (n : ℕ) : 10^n%3 = 1 := by rw [Nat.pow_mod]; simp
    have div : 3 ∣ p := by
      apply Nat.dvd_iff_mod_eq_zero.mpr
      rw [pm,one_mul,one_mul,one_mul,Nat.add_mod,mod,Nat.add_mod (10^0) (10^a),mod,mod]
    rcases (Nat.dvd_prime hp).mp div with he|he <;> omega
  have tail (i : ℕ) (hi : 1 ≤ i) (ia : i ≤ a) : p%10^i = 1 := by
    induction i,hi using Nat.le_induction with
    | base => exact u
    | succ i hi ih => rw [lift_pow,empty i hi ia,zero_mul,add_zero,ih (by omega)]
  have z := Nat.mod_add_div p (10^a)
  rw [tail a a0 le_rfl,l,mul_one,add_comm] at z
  exact z.symm

private lemma cube_shape {t p : ℕ} (ht : Odd t) (hs : spec t) (d : p^3 ∣ t)
    (hp : p.Prime) (u : p%10 = 1) :
    p = 10^(Nat.log 10 p) + 1 := by
  have d2 := (pow_dvd_pow p (by decide : 2 ≤ 3)).trans d
  have dp := (dvd_pow_self p (by decide : 2 ≠ 0)).trans d2
  have nz : t ≠ 0 := by have := Nat.odd_iff.mp ht; omega
  have px := hs.1 _ (Nat.mem_divisors.mpr ⟨dp,nz⟩)
  have pp := hs.1 _ (Nat.mem_divisors.mpr ⟨d2,nz⟩)
  let a := Nat.log 10 p
  let f := fun i : ℕ => p/10^i%10
  let g := fun i : ℕ => p^2/10^i%10
  have x : f 0 = 1 := by simpa only [f,pow_zero,Nat.div_one] using u
  have y : f a = 1 := by simp [f, a, leading_place (ht.of_dvd_nat dp) px,u]
  have m2 : p*p ∣ t := by rwa [← pow_two]
  have m3 : p*p^2 ∣ t := by rwa [← pow_succ']
  apply square_shape ht hs d2 hp u
  change g a ≤ 4
  by_contra! high
  have bit (i : ℕ) : f i ≤ 1 := by
    have b := one_piece ht hs m3 i a
    change f i*g a ≤ _ at b
    have w := Nat.mul_le_mul_left (f i) high
    omega
  have central (i : ℕ) (hi : 0 < i) (ia : i < a) (ne : f i ≠ 0) : a-i = i := by
    by_contra off
    have e : f (a-i) = f i := symmetry_digit hp.pos px ia.le
    have fi : f i = 1 := by have := bit i; omega
    have gi : 2 ≤ g i := by
      have b := ends_le ht hs m2 hi
      rw [u,← pow_two p] at b
      change 1 * f i + f i * 1 ≤ g i at b
      omega
    have ga : 2 ≤ g (a+i) := by
      have b := ends_le ht hs m2 (show 0 < a-i by omega)
      rw [u,← pow_two p] at b
      change 1 * f (a-i) + f (a-i) * 1 ≤ g (a-i) at b
      have l : Nat.log 10 (p^2) = a+a := by rw [(power_data ht hs d2).2,Nat.mul_two]
      have z := symmetry_digit (pow_pos hp.pos 2) pp (show a-i ≤ Nat.log 10 (p^2) by omega)
      rw [l,show a+a-(a-i) = a+i by omega] at z
      change g (a+i) = g (a-i) at z
      omega
    have gii : 1 ≤ g (i+i) := by
      have b := one_piece ht hs m2 i i
      rw [← pow_two p] at b
      change f i*f i ≤ g (i+i) at b
      simpa only [fi,one_mul] using b
    have sub : {a-i,i,0,a} ⊆ range (a+i+1) := by
      simp [insert_subset_iff]
      omega
    have v := sum_le_sum_of_subset (f := fun k => f k * g (a+i-k)) sub
    rw [sum_insert (by simp [off,(show a-i ≠ 0 by omega),(show a-i ≠ a by omega)]),
      sum_insert (by simp [hi.ne',ia.ne]),sum_pair (by omega),e,fi,x,y,
      show a+i-(a-i) = i+i by omega,Nat.add_sub_cancel,Nat.sub_zero,Nat.add_sub_cancel_left] at v
    have c := carry_free ht hs m3 (a+i)
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at c
    change (∑ k ∈ range (a+i+1), f k*g (a+i-k)) = _ at c
    rw [c] at v
    omega
  have c := carry_free ht hs m2 a
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,← pow_two p] at c
  change (∑ k ∈ range (a+1), f k*f (a-k)) = g a at c
  have sub : {0,a,a/2} ⊆ range (a+1) := by simp [insert_subset_iff]; omega
  have cover (k : ℕ) (hk : k ∈ range (a+1)) (nk : k ∉ ({0,a,a/2} : Finset ℕ)) :
      f k*f (a-k) = 0 := by
    simp only [mem_insert,mem_singleton] at nk
    rw [mem_range] at hk
    suffices f k = 0 by rw [this,zero_mul]
    by_contra bad
    have := central k (by omega) (by omega) bad
    omega
  rw [← sum_subset sub cover] at c
  have m := sum_le_sum (s := ({0,a,a/2} : Finset ℕ)) (fun k _ => Nat.mul_le_mul (bit k) (bit (a-k)))
  rw [c,one_mul,sum_const,smul_eq_mul,mul_one] at m
  have := card_insert_le 0 ({a,a/2} : Finset ℕ)
  have := card_insert_le a ({a/2} : Finset ℕ)
  rw [card_singleton] at this
  omega

private lemma repeated_last {t p : ℕ} (ht : Odd t) (hs : spec t)
    (d9 : ¬ 9 ∣ t) (d : p^2 ∣ t) : p%10 = 1 := by
  rcases square_last ht hs d with u | u
  · exact u
  exfalso
  by_cases small : p < 10
  · have : p = 3 := by omega
    subst p
    exact d9 d
  have l := Nat.log_pos (by decide : 1 < 10) (by omega : 10 ≤ p)
  have dp := (dvd_pow_self p (by decide : 2 ≠ 0)).trans d
  have pal := hs.1 p (Nat.mem_divisors.mpr ⟨dp,by have := Nat.odd_iff.mp ht; omega⟩)
  have lead := leading_place (ht.of_dvd_nat dp) pal
  rw [pow_two] at d
  have b := ends_le ht hs d l
  rw [lead,u] at b
  omega

private lemma cube_digit {t p : ℕ} (ht : Odd t) (hs : spec t) (d : p^3 ∣ t)
    (big : 1 < p) (u : p%10 = 1) :
    3 ≤ p^3 / 10^(Nat.log 10 p)%10 := by
  rw [pow_succ] at d ⊢
  have d2 := (dvd_mul_right _ _).trans d
  have dp := (dvd_mul_left _ _).trans d
  have pal := hs.1 p (Nat.mem_divisors.mpr ⟨dp,by have := Nat.odd_iff.mp ht; omega⟩)
  have lead := leading_place (ht.of_dvd_nat dp) pal
  obtain ⟨a,m⟩ := nontrivial_square ht hs d2 big u
  have v := ends_le ht hs d a
  rw [lead,u, pow_mod_ten_of_one u] at v
  omega

-- Every selected digit of a divisor contributes to a digit of each
-- larger divisor. Products of such selected digits cannot exceed nine.
private lemma peak_product {t : ℕ} (ht : Odd t) (hs : spec t)
    {T : Finset ℕ} {f g : ℕ → ℕ} (div : (∏ p ∈ T, f p) ∣ t)
    (each : ∀ p ∈ T, ∃ i, g p ≤ f p / 10^i%10) :
    ∃ i, (∏ p ∈ T, g p) ≤ (∏ p ∈ T, f p) / 10^i%10 := by
  induction T using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert p S hn ih =>
    rw [prod_insert hn] at div
    obtain ⟨i,pi⟩ := each p (mem_insert_self _ _)
    obtain ⟨j,sj⟩ := ih ((dvd_mul_left _ _).trans div)
      (fun x m => each x (mem_insert_of_mem m))
    rw [prod_insert hn,prod_insert hn]
    exact ⟨i+j,(Nat.mul_le_mul pi sj).trans (one_piece ht hs div i j)⟩

private lemma power_peak {t p a : ℕ} (ht : Odd t) (hs : spec t)
    (d9 : ¬9 ∣ t) (hp : p.Prime) (ha : 2 ≤ a) (hb : a ≤ 4) (d : p^a ∣ t) :
    let w := if a = 4 then 6 else if a = 3 then 3 else
      if p = 10^(Nat.log 10 p)+1 then 2 else 5
    (∃ i, w ≤ p^a / 10^i%10) ∧
      (3 ≤ a → p = 10^(Nat.log 10 p)+1) := by
  have d2 := (pow_dvd_pow p ha).trans d
  have u := repeated_last ht hs d9 d2
  have sh := fun (h : 3 ≤ a) => cube_shape ht hs ((pow_dvd_pow p h).trans d) hp u
  refine ⟨?_,sh⟩
  rcases (show a = 2 ∨ a = 3 ∨ a = 4 by omega) with rfl | rfl | rfl
  · refine ⟨Nat.log 10 p,?_⟩
    by_cases form : p = 10^(Nat.log 10 p)+1
    · rw [if_neg (by decide : ¬2=4),if_neg (by decide : ¬2=3),if_pos form]
      exact (nontrivial_square ht hs d hp.one_lt u).2
    · rw [if_neg (by decide : ¬2=4),if_neg (by decide : ¬2=3),if_neg form]
      by_contra! h
      exact form (square_shape ht hs d hp u (by omega))
  · exact ⟨_,cube_digit ht hs d hp.one_lt u⟩
  · exact ⟨_,(fourth_shape ht hs d hp.one_lt u).2⟩

private lemma singleton_of_small_product {T : Finset ℕ} {w : ℕ → ℕ}
    (low : ∀ p ∈ T, 2 ≤ w p) (small : (∏ p ∈ T, w p) < 4) (ne : T.Nonempty) :
    ∃ p, T = {p} := by
  have h : 2^T.card ≤ ∏ p ∈ T, w p := by
    rw [← prod_const]
    exact prod_le_prod (fun _ _ => Nat.zero_le _) low
  have lt : T.card < 2 := by
    by_contra! two
    exact (not_le_of_gt small) ((Nat.pow_le_pow_right (by decide : 0 < 2) two).trans h)
  have := card_pos.mpr ne
  exact card_eq_one.mp (by omega)

private lemma nine_left {u : ℕ} (nu : u ≠ 0) (pu : Pal u) (eu : u%10 = 1)
    (bin : ∀ i, u/10^i%10 ≤ 1) :
    let U := 10^(Nat.log 10 u)
    1000*u ≤ 1112*U ∧ (u%1000 = 1 → 1000*u ≤ 1002*U) ∧
    (u%100 = 1 → 1000*u ≤ 1020*U) ∧ (u%100 = 11 → 11*U ≤ 10*u) := by
  let rev := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
    (fun h f n => n%10 * 10^h + f (n/10))
  have rz : ∀ n, rev 0 n = 0 := fun _ => rfl
  have rs : ∀ h n, rev (h+1) n = n%10*10^h + rev h (n/10) := fun _ _ => rfl
  let U := 10^(Nat.log 10 u)
  have w := high_window rev rz rs nu pu rfl 3
  have a := bin 1
  have b := bin 2
  have c := bin 3
  change u/10%10 ≤ 1 at a
  change u/100%10 ≤ 1 at b
  change u/1000%10 ≤ 1 at c
  have v : rev 4 u = 1000 + u/10%10*100 + u/100%10*10 + u/1000%10 := by
    change u%10*1000 + (u/10%10*100 + (u/10/10%10*10 + (u/10/10/10%10*1 + 0))) = _
    rw [eu,Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul]
    ring
  change rev 4 u * U ≤ u*1000 ∧ u*1000 < (rev 4 u+1)*U at w
  refine ⟨?_,?_,?_,?_⟩
  · exact (Nat.mul_comm 1000 u).le.trans (w.2.le.trans
      (Nat.mul_le_mul_right U (by omega)))
  · intro h
    exact (Nat.mul_comm 1000 u).le.trans (w.2.le.trans
      (Nat.mul_le_mul_right U (by omega)))
  · intro h
    exact (Nat.mul_comm 1000 u).le.trans (w.2.le.trans
      (Nat.mul_le_mul_right U (by omega)))
  · intro h
    have l := (Nat.mul_le_mul_right U (show 1100 ≤ rev 4 u by omega)).trans w.1
    unfold U at l
    omega

private lemma nine_right {m : ℕ} (nm : m ≠ 0) (pm : Pal m) :
    let M := 10^(Nat.log 10 m)
    (m%500 = 171 → 171*M ≤ 100*m ∧ 100*m < 177*M) ∧
    (m%500 = 221 → 122*M ≤ 100*m ∧ 100*m < 128*M) ∧
    (m%50 = 26 → (620*M ≤ 100*m ∧ 100*m < 630*M) ∨
      (670*M ≤ 100*m ∧ 100*m < 680*M)) := by
  let rev := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
    (fun h f n => n%10 * 10^h + f (n/10))
  have rz : ∀ n, rev 0 n = 0 := fun _ => rfl
  have rs : ∀ h n, rev (h+1) n = n%10*10^h + rev h (n/10) := fun _ _ => rfl
  let M := 10^(Nat.log 10 m)
  have w := high_window rev rz rs nm pm rfl 2
  have v : rev 3 m = m%10*100 + m/10%10*10 + m/100%10 := by
    change m%10*100 + (m/10%10*10 + (m/10/10%10*1 + 0)) = _
    rw [Nat.div_div_eq_div_mul]
    ring
  have put (a b : ℕ) (lo : a ≤ rev 3 m) (hi : rev 3 m < b) :
      a*M ≤ 100*m ∧ 100*m < b*M := by
    rw [Nat.mul_comm 100 m]
    exact ⟨(Nat.mul_le_mul_right M lo).trans w.1,w.2.trans_le (Nat.mul_le_mul_right M hi)⟩
  refine ⟨fun h => put _ _ (by omega) (by omega),fun h => put _ _ (by omega) (by omega),?_⟩
  intro h
  by_cases d : m/10%10 = 2
  · exact .inl (put _ _ (by omega) (by omega))
  · exact .inr (put _ _ (by omega) (by omega))

private lemma nine_digit {t x : ℕ} (ht : Odd t) (hs : spec t) (d : x*9 ∣ t) :
    x%10 = 1 ∧ (∀ i, x/10^i%10 ≤ 1) ∧
    (x%1000 = 1 ∨ x%1000 = 101 ∨ x%100 = 11) := by
  have o := Nat.odd_iff.mp (ht.of_dvd_nat ((dvd_mul_right _ _).trans d))
  have b := binary ht hs d (by decide)
  have l : x%10 ≤ 1 := by simpa using b 0
  have v : x/10%10 ≤ 1 := b 1
  have w : x/100%10 ≤ 1 := b 2
  exact ⟨by omega,b,by omega⟩

-- No two factors can both have a nonzero digit in the same position.
-- Thus the half-products below are determined to modulus 50, or even
-- modulus 500 when the tens digit of the product is absent.
private lemma nine_tail_step {p u B : ℕ}
    (a : p%1000 = 1 ∨ p%1000 = 101 ∨ p%100 = 11)
    (b : (u%1000 = 1 ∧ B%500 = 1) ∨ (u%1000 = 101 ∧ B%500 = 51) ∨
      (u%100 = 11 ∧ B%50 = 6))
    (c : p*u%1000 = 1 ∨ p*u%1000 = 101 ∨ p*u%100 = 11) :
    (p*u%1000 = 1 ∧ ((p+1)/2*B)%500 = 1) ∨
    (p*u%1000 = 101 ∧ ((p+1)/2*B)%500 = 51) ∨
    (p*u%100 = 11 ∧ ((p+1)/2*B)%50 = 6) := by
  have e := Nat.mul_mod p u 100
  have f := Nat.mul_mod p u 1000
  have g := Nat.mul_mod ((p+1)/2) B 50
  have h := Nat.mul_mod ((p+1)/2) B 500
  rcases a with a|a|a
  · have t : (p+1)/2%500 = 1 := by omega
    have z : (p+1)/2%50 = 1 := by omega
    have y : p%100 = 1 := by omega
    rw [a] at f
    rw [y] at e
    rw [z] at g
    rw [t] at h
    rcases b with ⟨l,r⟩ | ⟨l,r⟩ | ⟨l,r⟩
    · exact .inl ⟨by rw [f,l],by rw [h,r]⟩
    · exact .inr (.inl ⟨by rw [f,l],by rw [h,r]⟩)
    · exact .inr (.inr ⟨by rw [e,l],by rw [g,r]⟩)
  · have t : (p+1)/2%500 = 51 := by omega
    have z : (p+1)/2%50 = 1 := by omega
    have y : p%100 = 1 := by omega
    rw [a] at f
    rw [y] at e
    rw [z] at g
    rw [t] at h
    rcases b with ⟨l,r⟩ | ⟨l,r⟩ | ⟨l,r⟩
    · exact .inr (.inl ⟨by rw [f,l],by rw [h,r]⟩)
    · rw [l] at f
      norm_num at f
      omega
    · exact .inr (.inr ⟨by rw [e,l],by rw [g,r]⟩)
  · have z : (p+1)/2%50 = 6 := by omega
    rw [a] at e
    rw [z] at g
    rcases b with ⟨l,r⟩ | ⟨l,r⟩ | ⟨l,r⟩
    · exact .inr (.inr ⟨by rw [e,show u%100=1 by omega],
        by rw [g,show B%50=1 by omega]⟩)
    · exact .inr (.inr ⟨by rw [e,show u%100=1 by omega],
        by rw [g,show B%50=1 by omega]⟩)
    · rw [l] at e
      norm_num at e
      omega

private lemma nine_tail {t : ℕ} (ht : Odd t) (hs : spec t) (S : Finset ℕ)
    (d : (∏ p ∈ S, p)*9 ∣ t) :
    let u := ∏ p ∈ S, p
    let B := ∏ p ∈ S, (p+1)/2
    (u%1000 = 1 ∧ B%500 = 1) ∨ (u%1000 = 101 ∧ B%500 = 51) ∨
    (u%100 = 11 ∧ B%50 = 6) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S h ih =>
    dsimp only
    rw [prod_insert h] at d
    rw [prod_insert h,prod_insert h]
    exact nine_tail_step
      (nine_digit ht hs ((mul_dvd_mul_right (dvd_mul_right _ _) 9).trans d)).2.2
      (ih ((mul_dvd_mul_right (dvd_mul_left _ _) 9).trans d))
      (nine_digit ht hs d).2.2

private lemma nine_bounds {t : ℕ} (ht : Odd t) (hs : spec t) (S : Finset ℕ)
    (ps : ∀ p ∈ S, Nat.Prime p) (d : (∏ p ∈ S, p)*9 ∣ t) :
    let u := ∏ p ∈ S, p
    let W := ∏ p ∈ S, (p+1)
    u ≤ W ∧ 10^(Nat.log 10 u)*W ≤ u^2 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S h ih =>
    let v := ∏ q ∈ S, q
    let V := ∏ q ∈ S, (q+1)
    dsimp only
    rw [prod_insert h] at d
    rw [prod_insert h,prod_insert h]
    have pv : p*v ∣ t := (dvd_mul_right _ _).trans d
    have dv : v*9 ∣ t := (mul_dvd_mul_right (dvd_mul_left _ _) 9).trans d
    have pp := ps p (mem_insert_self _ _)
    have ep := (nine_digit ht hs ((mul_dvd_mul_right (dvd_mul_right _ _) 9).trans d)).1
    have lr := (product_window (by have := Nat.odd_iff.mp ht; omega) hs pv
      (ht.of_dvd_nat ((dvd_mul_right _ _).trans pv))
      (ht.of_dvd_nat ((dvd_mul_left _ _).trans pv))).2
    obtain ⟨vl,vh⟩ := ih (fun q hq => ps q (mem_insert_of_mem hq)) dv
    have pl : 10^(Nat.log 10 p) + 1 ≤ p := by
      have le := Nat.pow_log_le_self 10 pp.ne_zero
      have np : 0 < Nat.log 10 p := Nat.log_pos (by decide) (by have := pp.two_le; omega)
      have de := dvd_pow_self 10 np.ne'
      rw [Nat.dvd_iff_mod_eq_zero] at de
      omega
    have ph : 10^(Nat.log 10 p)*(p+1) ≤ p^2 := by
      linarith only [Nat.mul_le_mul_right (p+1) pl]
    refine ⟨Nat.mul_le_mul (Nat.le_succ _) vl,?_⟩
    change 10^(Nat.log 10 (p*v))*( (p+1)*V) ≤ (p*v)^2
    rw [lr,pow_add,mul_mul_mul_comm,mul_pow]
    exact Nat.mul_le_mul ph vh

private lemma nine_extra {t p : ℕ} (ht : Odd t) (hs : spec t) (d : p*9 ∣ t)
    (e : p%100 = 11) :
    12*10^(Nat.log 10 p) ≤ 10*(p+1) ∨ 100*10^(Nat.log 10 p)*(p+1) ≤ 92*p^2 := by
  by_cases same : p = 11
  · left
    rw [same]
    decide +kernel
  have big : 101 ≤ p := by omega
  obtain ⟨e1,b,_⟩ := nine_digit ht hs d
  have nz : t ≠ 0 := by have := Nat.odd_iff.mp ht; omega
  have pp := hs.1 _ (Nat.mem_divisors.mpr ⟨(dvd_mul_right _ _).trans d,nz⟩)
  have l := (nine_left (by omega) pp e1 b).2.2.2 e
  have small : 1000*(p+1) ≤ 1012*p := by omega
  right
  linarith only [Nat.mul_le_mul_right (p+1) l,Nat.mul_le_mul_right p small]

private lemma nine_improved {t : ℕ} (ht : Odd t) (hs : spec t) (S : Finset ℕ)
    (ps : ∀ p ∈ S, Nat.Prime p) (d : (∏ p ∈ S, p)*9 ∣ t) (e : (∏ p ∈ S, p)%100 = 11) :
    let u := ∏ p ∈ S, p
    let W := ∏ p ∈ S, (p+1)
    12*10^(Nat.log 10 u) ≤ 10*W ∨ 100*10^(Nat.log 10 u)*W ≤ 92*u^2 := by
  have ex : ∃ p ∈ S, p%100 = 11 := by
    by_contra! bad
    have allp (p : ℕ) (h : p ∈ S) : p ≡ 1 [MOD 100] := by
      have dp : p*9 ∣ t := (mul_dvd_mul_right (dvd_prod_of_mem (fun x : ℕ => x) h) 9).trans d
      have l := (nine_digit ht hs dp).2.2
      have := bad p h
      change p%100 = 1
      omega
    have l : (∏ p ∈ S, p) ≡ ∏ _p ∈ S, 1 [MOD 100] := Nat.ModEq.prod allp
    rw [prod_const_one] at l
    change (∏ p ∈ S, p)%100 = 1 at l
    omega
  obtain ⟨p,hp,ep⟩ := ex
  let v := ∏ q ∈ S.erase p, q
  let V := ∏ q ∈ S.erase p, (q+1)
  have prod : (∏ p ∈ S, p) = p*v := (mul_prod_erase _ (fun x : ℕ => x) hp).symm
  have prod' : (∏ p ∈ S, (p+1)) = (p+1)*V :=
    (mul_prod_erase _ (fun x : ℕ => x+1) hp).symm
  rw [prod] at d
  have dp : p*9 ∣ t := (mul_dvd_mul_right (dvd_mul_right _ _) 9).trans d
  have dv : v*9 ∣ t := (mul_dvd_mul_right (dvd_mul_left _ _) 9).trans d
  have pv : p*v ∣ t := (dvd_mul_right _ _).trans d
  have nz : t ≠ 0 := by have := Nat.odd_iff.mp ht; omega
  have lv := (product_window nz hs pv
    (ht.of_dvd_nat ((dvd_mul_right _ _).trans pv))
    (ht.of_dvd_nat ((dvd_mul_left _ _).trans pv))).2
  obtain ⟨vl,vh⟩ := nine_bounds ht hs (S.erase p)
    (fun q hq => ps q (mem_of_mem_erase hq)) dv
  change v ≤ V at vl
  change 10^(Nat.log 10 v)*V ≤ v^2 at vh
  dsimp only
  rw [prod,prod',lv,pow_add]
  rcases nine_extra ht hs dp ep with l | h
  · left
    have l' := (Nat.pow_log_le_self 10
      (ne_zero_of_dvd_ne_zero nz ((dvd_mul_right _ _).trans dv))).trans vl
    linarith only [Nat.mul_le_mul l l']
  · right
    linarith only [Nat.mul_le_mul h vh]

private lemma nine_totals (S : Finset ℕ) (ps : ∀ p ∈ S, Nat.Prime p)
    (os : ∀ p ∈ S, Odd p) :
    let u := ∏ p ∈ S, p
    let W := ∏ p ∈ S, (p+1)
    u.divisors.card = 2^S.card ∧ (∑ d ∈ u.divisors, d) = W ∧
    W = 2^S.card * (∏ p ∈ S, (p+1)/2) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S h ih =>
    have hp := ps p (mem_insert_self _ _)
    have op := Nat.odd_iff.mp (os p (mem_insert_self _ _))
    have ps' (q : ℕ) (hq : q ∈ S) := ps q (mem_insert_of_mem hq)
    have cp : Nat.Coprime p (∏ q ∈ S, q) := Nat.Coprime.prod_right
      (fun q hq => distinct_coprime hp (ps' q hq) (fun he => h (he.symm ▸ hq)))
    obtain ⟨a,b,c⟩ := ih ps' (fun q hq => os q (mem_insert_of_mem hq))
    dsimp only
    rw [prod_insert h,prod_insert h,prod_insert h,card_insert_of_notMem h,
      cp.card_divisors_mul,cp.sum_divisors_mul,a,b,hp.divisors,pow_succ']
    have he : p+1 = 2*((p+1)/2) := by omega
    refine ⟨by simp [Ne.symm hp.ne_one],by simp [Ne.symm hp.ne_one,Nat.add_comm],?_⟩
    rw [c, mul_mul_mul_comm]
    exact congrArg (· * _) he

private lemma nine_mean {u : ℕ} (ht : Odd (u*9)) (hs : spec (u*9)) (sf : Squarefree u)
    (co : Nat.Coprime u 9) :
    ∃ m : ℕ, Pal m ∧ 3*2^u.primeFactors.card*m = 13*(∏ p ∈ u.primeFactors, (p+1)) ∧
      3*m = 13*(∏ p ∈ u.primeFactors, (p+1)/2) := by
  obtain ⟨a,b,c⟩ := nine_totals u.primeFactors
    (fun _ h => Nat.prime_of_mem_primeFactors h)
    (fun _ h => ht.of_dvd_nat ((Nat.dvd_of_mem_primeFactors h).trans (dvd_mul_right _ _)))
  rw [Nat.prod_primeFactors_of_squarefree sf] at a b
  let m := (∑ d ∈ (u*9).divisors, d)/(u*9).divisors.card
  have pm : Pal m := hs.2.2
  have e : (u*9).divisors.card*m = ∑ d ∈ (u*9).divisors, d :=
    Nat.mul_div_cancel' (Nat.dvd_iff_mod_eq_zero.mpr hs.2.1)
  have count : (9 : ℕ).divisors.card = 3 := by decide +kernel
  have sm : (∑ d ∈ (9 : ℕ).divisors, d) = 13 := by decide +kernel
  rw [co.card_divisors_mul,co.sum_divisors_mul,a,b,count,sm] at e
  refine ⟨m,pm,by linarith only [e],?_⟩
  apply Nat.eq_of_mul_eq_mul_left (show 0 < 2^u.primeFactors.card by positivity)
  rw [c] at e
  linarith only [e]

private lemma nine_shape {u : ℕ} (ht : Odd (u*9)) (hs : spec (u*9)) :
    Squarefree u ∧ Nat.Coprime u 9 ∧
    (u*9).primeFactors.card = u.primeFactors.card+1 := by
  have nz : u*9 ≠ 0 := by have := Nat.odd_iff.mp ht; omega
  have nu := ne_zero_of_dvd_ne_zero nz (dvd_mul_right u 9)
  have nd : ¬3 ∣ u := by
    intro h
    have z := (nine_digit ht hs (mul_dvd_mul_right h 9)).1
    omega
  have tr : Nat.Prime 3 := by decide
  have co : Nat.Coprime u 9 := (tr.coprime_iff_not_dvd.mpr nd).symm.pow_right 2
  have cnt : (u*9).primeFactors.card = u.primeFactors.card+1 := by
    have notmem : 3 ∉ u.primeFactors := fun h => nd (Nat.dvd_of_mem_primeFactors h)
    rw [Nat.primeFactors_mul nu (by decide),
      show (9 : ℕ).primeFactors = {3} from Nat.primeFactors_prime_pow (by decide : 2 ≠ 0) tr,
      union_comm,singleton_union,card_insert_of_notMem notmem]
  refine ⟨Nat.squarefree_iff_prime_squarefree.mpr ?_,co,cnt⟩
  intro p hp h
  rw [← pow_two] at h
  have d := (dvd_pow_self p (by decide : 2 ≠ 0)).trans h
  have e := (nine_digit ht hs (mul_dvd_mul_right d 9)).1
  have b := (nine_digit ht hs (mul_dvd_mul_right h 9)).2.1 (Nat.log 10 p)
  have l := (nontrivial_square ht hs (h.trans (dvd_mul_right _ _)) hp.one_lt e).2
  omega

private lemma nine_limit {u U W a b c d : ℕ} (pos : 0 < U) (ap : 0 < a)
    (headU : 1000*u ≤ c*U) (up : a*U*W ≤ b*u^2)
    (ok : b*c^2 ≤ 100*a*d) : 10000*W ≤ d*U := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 100*a*U by positivity)
  have sq := Nat.mul_le_mul headU headU
  linarith only [up,Nat.mul_le_mul_left b sq,Nat.mul_le_mul_right (U^2) ok]

-- The leading place M of the mean satisfies M * 10^j = 10*U, where U
-- is the leading place of u. For 2 <= k <= 22 only nine scales arise.
private lemma nine_scale {m W k n : ℕ} (mn : m ≠ 0) (kh : k ≤ 22)
    (lo : 10^n ≤ W) (hi : W ≤ 2*10^n) (e : 3*2^k*m = 13*W) :
    ∃ j : ℕ, j ≤ 8 ∧ 10^(Nat.log 10 m)*10^j = 10*10^n := by
  have mp := Nat.pow_log_le_self 10 mn
  have mu := Nat.lt_pow_succ_log_self (by decide : 1 < 10) m
  rw [pow_succ] at mu
  have low := Nat.mul_le_mul_right m (show 1 ≤ 2^k from Nat.one_le_two_pow)
  have top := Nat.mul_le_mul_right m (Nat.pow_le_pow_right (by decide : 0 < 2) kh)
  have l : Nat.log 10 m ≤ n+1 := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 10)).mp
    rw [pow_succ]
    linarith only [mp,low,e,hi]
  have h : n+1 ≤ Nat.log 10 m + 8 := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 10)).mp
    rw [pow_succ,pow_add]
    linarith only [mu,top,e,lo]
  refine ⟨n+1-Nat.log 10 m,by omega,?_⟩
  rw [mul_comm,Nat.pow_sub_mul_pow _ l,pow_succ']

private lemma nine_test {m W k n j a b x y : ℕ} (mean : 3*2^k*m = 13*W)
    (sc : 10^(Nat.log 10 m)*10^j = 10*10^n)
    (lo : a*10^n ≤ 10000*W) (hi : 10000*W ≤ b*10^n)
    (low : x*10^(Nat.log 10 m) ≤ 100*m) (high : 100*m < y*10^(Nat.log 10 m)) :
    13*10^j*a < y*3000*2^k ∧ x*3000*2^k ≤ 13*10^j*b := by
  have pos : 0 < 10^(Nat.log 10 m) := by positivity
  constructor
  · apply Nat.lt_of_mul_lt_mul_right (a := 10^(Nat.log 10 m))
    linarith only [lo,congrArg (· * a) sc,mean,
      Nat.mul_lt_mul_of_pos_right high (show 0 < 2^k by positivity)]
  · apply Nat.le_of_mul_le_mul_right _ pos
    linarith only [hi,congrArg (· * b) sc,mean,Nat.mul_le_mul_right (2^k) low]

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 8000 in
private lemma nine_numbers : ∀ k : Fin 23, 2 ≤ k.val → ∀ j : Fin 9,
    let test := fun a b x y : ℕ =>
      13*10^j.val*a < y*3000*2^k.val ∧ x*3000*2^k.val ≤ 13*10^j.val*b
    ¬ test 10000 10100 171 177 ∧ ¬ test 10000 10500 122 128 ∧
    ¬ test 11000 11400 620 680 ∧ ¬ test 12000 12369 620 630 ∧
    ¬ test 12000 12369 670 680 := by
  decide +kernel

-- Put U = 10^log u. The two ends of the palindromic mean provide
-- incompatible bounds on the ratio (product (p+1))/U for k <= 22.
set_option maxHeartbeats 900000 in
private lemma nine_short {u : ℕ} (ht : Odd (u*9)) (hs : spec (u*9))
    (sf : Squarefree u) (co : Nat.Coprime u 9)
    (low : 2 ≤ u.primeFactors.card) (top : u.primeFactors.card ≤ 22) : False := by
  let U := 10^(Nat.log 10 u)
  let W := ∏ p ∈ u.primeFactors, (p+1)
  let B := ∏ p ∈ u.primeFactors, (p+1)/2
  have nz : u*9 ≠ 0 := by have := Nat.odd_iff.mp ht; omega
  have nu := ne_zero_of_dvd_ne_zero nz (dvd_mul_right u 9)
  have pu := hs.1 u (Nat.mem_divisors.mpr ⟨dvd_mul_right _ _,nz⟩)
  have up : 0 < U := by unfold U; positivity
  have ul : U ≤ u := Nat.pow_log_le_self _ nu
  have sf' := Nat.prod_primeFactors_of_squarefree sf
  have d : (∏ p ∈ u.primeFactors, p)*9 ∣ u*9 := by rw [sf']
  have ps (p : ℕ) (h : p ∈ u.primeFactors) := Nat.prime_of_mem_primeFactors h
  obtain ⟨eu,bin,_⟩ := nine_digit ht hs (dvd_refl _)
  obtain ⟨bound,small,tiny,large⟩ := nine_left nu pu eu bin
  obtain ⟨wl,wh⟩ := nine_bounds ht hs _ ps d
  rw [sf'] at wl wh
  change u ≤ W at wl
  change U*W ≤ u^2 at wh
  have cap : 10000*W ≤ 12369*U :=
    nine_limit (a := 1) (b := 1) up (by decide) bound (by simpa using wh) (by decide)
  have bot : 10000*U ≤ 10000*W := Nat.mul_le_mul_left _ (ul.trans wl)
  obtain ⟨m,pm,mean,half⟩ := nine_mean ht hs sf co
  change 3*2^u.primeFactors.card*m = 13*W at mean
  change 3*m = 13*B at half
  have nm : m ≠ 0 := by
    intro z
    rw [z,mul_zero] at mean
    omega
  obtain ⟨j,jh,sc⟩ := nine_scale (n := Nat.log 10 u) nm top (ul.trans wl)
    (show W ≤ 2*U by omega) mean
  obtain ⟨p1,p2,p3,p4,p5⟩ := nine_numbers ⟨u.primeFactors.card,by omega⟩ low ⟨j,by omega⟩
  obtain ⟨r1,r2,r3⟩ := nine_right nm pm
  have ends := nine_tail ht hs _ d
  dsimp only at ends
  rw [sf'] at ends
  rcases ends with ⟨e,b⟩ | ⟨e,b⟩ | ⟨e,b⟩
  · change B%500 = 1 at b
    obtain ⟨l,h⟩ := r1 (by omega)
    have lim : 10000*W ≤ 10100*U :=
      nine_limit (a := 1) (b := 1) up (by decide) (small e) (by simpa using wh) (by decide)
    exact p1 (nine_test mean sc bot lim l h)
  · change B%500 = 51 at b
    obtain ⟨l,h⟩ := r2 (by omega)
    have lim : 10000*W ≤ 10500*U :=
      nine_limit (a := 1) (b := 1) up (by decide) (tiny (by omega)) (by simpa using wh) (by decide)
    exact p2 (nine_test mean sc bot lim l h)
  · change B%50 = 6 at b
    have r := r3 (by omega)
    have more := nine_improved ht hs _ ps d (by rwa [sf'])
    dsimp only at more
    rw [sf'] at more
    rcases more with v|v
    · change 12*U ≤ 10*W at v
      have above : 12000*U ≤ 10000*W := by omega
      rcases r with ⟨l,h⟩|⟨l,h⟩
      · exact p4 (nine_test mean sc above cap l h)
      · exact p5 (nine_test mean sc above cap l h)
    · have lim : 10000*W ≤ 11400*U := nine_limit up (by decide) bound v (by decide)
      have above : 11000*U ≤ 10000*W := by
        have l : 11*U ≤ 10*u := large e
        omega
      apply p3
      apply nine_test mean sc above lim
      · omega
      · omega

private lemma nine_size {t : ℕ} (ht : Odd t) (hs : spec t)
    (cnt : 3 ≤ t.primeFactors.card) (d9 : 9 ∣ t) : 24 ≤ t.primeFactors.card := by
  obtain ⟨u,eq⟩ := d9
  rw [mul_comm] at eq
  subst t
  obtain ⟨sf,co,h⟩ := nine_shape ht hs
  by_contra! small
  exact nine_short ht hs sf co (by omega) (by omega)

-- Evaluate at 1 instead of 10. Since no carries are possible, the digit
-- sum of any product dividing t is the product of the digit sums.
section Sums
open Polynomial

private lemma eval_one_digits {x : ℕ} (nx : x ≠ 0) (P : ℕ[X])
    (deg : P.natDegree = Nat.log 10 x) (coeff : ∀ i, P.coeff i = x/10^i%10) :
    P.eval 1 = (Nat.digits 10 x).sum := by
  have len : P.natDegree+1 = (Nat.digits 10 x).length :=
    deg ▸ (Nat.length_digits 10 x (by decide) nx).symm
  let l := Nat.digits 10 x
  have eq : List.ofFn (fun i : Fin l.length => P.coeff i.val) = l := by
    apply List.ext_getElem
    · simp
    · intro i h h'
      rw [List.getElem_ofFn,coeff,← Nat.getD_digits _ _ (by decide : 2 ≤ 10)]
      exact List.getD_eq_getElem _ _ h'
  have y := congrArg List.sum eq
  rw [List.sum_ofFn, Fin.sum_univ_eq_sum_range (fun i => P.coeff i)] at y
  rw [Polynomial.eval_eq_sum_range,len]
  simpa only [one_pow,mul_one] using y

private lemma mass_mul {t x y : ℕ} (ht : Odd t) (hs : spec t) (h : x*y ∣ t) :
    (Nat.digits 10 (x*y)).sum = (Nat.digits 10 x).sum * (Nat.digits 10 y).sum := by
  have nz : t ≠ 0 := by have := Nat.odd_iff.mp ht; omega
  have d := (dvd_mul_right x y).trans h
  have e := (dvd_mul_left y x).trans h
  have xn := ne_zero_of_dvd_ne_zero nz d
  have yn := ne_zero_of_dvd_ne_zero nz e
  obtain ⟨P,dp,_,vp,cp⟩ := dec_poly xn (hs.1 _ (Nat.mem_divisors.mpr ⟨d,nz⟩))
  obtain ⟨Q,dq,_,vq,cq⟩ := dec_poly yn (hs.1 _ (Nat.mem_divisors.mpr ⟨e,nz⟩))
  have da : (P*Q).natDegree = Nat.log 10 (x*y) := by
    have np : P ≠ 0 := fun hz => xn (by rw [hz,Polynomial.eval_zero] at vp; exact vp.symm)
    have nq : Q ≠ 0 := fun hz => yn (by rw [hz,Polynomial.eval_zero] at vq; exact vq.symm)
    rw [Polynomial.natDegree_mul np nq,dp,dq,
      (product_window nz hs h (ht.of_dvd_nat d) (ht.of_dvd_nat e)).2]
  have ca (i : ℕ) : (P*Q).coeff i = x*y/10^i%10 := by
    rw [Polynomial.coeff_mul]
    simpa only [cp,cq] using carry_free ht hs h i
  rw [← eval_one_digits (Nat.mul_ne_zero xn yn) _ da ca,
      ← eval_one_digits xn _ dp cp, ← eval_one_digits yn _ dq cq, Polynomial.eval_mul]
end Sums
private lemma unit_mass {p : ℕ} (hp : p.Prime) (e : p%10 = 1) :
    2 ≤ (Nat.digits 10 p).sum := by
  have empty (l : List ℕ) (h : l.sum = 0) : Nat.ofDigits 10 l = 0 := by
    induction l with
    | nil => simp
    | cons d l ih =>
      rw [List.sum_cons] at h
      rw [Nat.ofDigits_cons,ih (by omega)]
      omega
  have a := hp.two_le
  have ne : (Nat.digits 10 (p/10)).sum ≠ 0 := by
    intro h
    have t := empty _ h
    rw [Nat.ofDigits_digits] at t
    omega
  rw [Nat.digits_eq_cons_digits_div (by decide) hp.ne_zero,List.sum_cons]
  omega
private lemma length_bound {u L a : ℕ} (nz : u ≠ 0)
    (hw : 2^a ≤ (Nat.digits 10 u).sum)
    (bits : ∀ i, u/10^i%10 ≤ L) :
    2^a ≤ L*(Nat.log 10 u + 1) := by
  have c := (Nat.digits 10 u).sum_le_card_nsmul L (by
    intro v hv
    obtain ⟨i,h,eq⟩ := List.getElem_of_mem hv
    have b := bits i
    rw [← Nat.getD_digits _ _ (by decide : 2 ≤ 10),List.getD_eq_getElem _ _ h,eq] at b
    exact b)
  rw [Nat.length_digits _ _ (by decide) nz,smul_eq_mul,mul_comm] at c
  exact hw.trans c

private lemma digit_factors {t : ℕ} (ht : Odd t) (hs : spec t) {S : Finset ℕ}
    (d : (∏ p ∈ S, p) ∣ t) :
    (∏ p ∈ S,p%10) = (∏ p ∈ S,p)%10 ∧
    (Nat.digits 10 (∏ p ∈ S, p)).sum = ∏ p ∈ S, (Nat.digits 10 p).sum := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S h ih =>
    rw [prod_insert h] at d
    have du := (dvd_mul_left _ _).trans d
    obtain ⟨e,f⟩ := ih du
    have b := (product_window (by have := Nat.odd_iff.mp ht; omega) hs d
      (ht.of_dvd_nat ((dvd_mul_right _ _).trans d)) (ht.of_dvd_nat du)).1
    rw [prod_insert h,prod_insert h,prod_insert h,mass_mul ht hs d,f,e,Nat.mul_mod,
      Nat.mod_eq_of_lt b]
    exact ⟨rfl,rfl⟩

private lemma pack_digits {t : ℕ} (ht : Odd t) (hs : spec t) {S : Finset ℕ}
    (d : (∏ p ∈ S, p) ∣ t) (ones : ∀ p ∈ S, Nat.Prime p ∧ p%10 = 1) {L : ℕ}
    (bits : ∀ i, (∏ p ∈ S, p)/10^i%10 ≤ L) :
    2^S.card ≤ L*(Nat.log 10 (∏ p ∈ S,p) + 1) := by
  have low : 2^S.card ≤ (Nat.digits 10 (∏ p ∈ S,p)).sum := by
    rw [(digit_factors ht hs d).2, ← prod_const]
    exact prod_le_prod (fun _ _ => Nat.zero_le _)
      (fun p hp => unit_mass (ones p hp).1 (ones p hp).2)
  exact length_bound (ne_zero_of_dvd_ne_zero (by have := Nat.odd_iff.mp ht; omega) d) low bits

private lemma factor_info {t : ℕ} (ht : Odd t) (hs : spec t) {T S : Finset ℕ}
    {e : ℕ → ℕ} (ps : ∀ p ∈ T, Nat.Prime p)
    (qs : ∀ p ∈ S, Nat.Prime p) (ds : Disjoint T S)
    (eq : (∏ p ∈ T,p^e p)*(∏ q ∈ S,q) = t) :
    ∃ m : ℕ, Pal m ∧ (∏ p ∈ T, (e p+1))*m =
      (∏ p ∈ T, ∑ i ∈ range (e p+1), p^i)*(∏ q ∈ S, (q+1)/2) := by
  have data (A : Finset ℕ) (all : ∀ p ∈ A, Nat.Prime p) :
      let v := ∏ p ∈ A, p^e p
      v.divisors.card = (∏ p ∈ A, (e p+1)) ∧
      (∑ d ∈ v.divisors,d) = (∏ p ∈ A, ∑ i ∈ range (e p+1), p^i) := by
    induction A using Finset.induction_on with
    | empty => simp
    | @insert p B hp ih =>
      have pr := all p (mem_insert_self _ _)
      have rest (q : ℕ) (h : q ∈ B) := all q (mem_insert_of_mem h)
      have co : Nat.Coprime (p^e p) (∏ q ∈ B,q^e q) :=
        Nat.Coprime.prod_right (fun q h =>
          ((distinct_coprime pr (rest q h) (fun w => hp (w.symm ▸ h))).pow_left _).pow_right _)
      obtain ⟨a,b⟩ := ih rest
      dsimp only
      rw [prod_insert hp,prod_insert hp,prod_insert hp,co.card_divisors_mul,
        co.sum_divisors_mul,a,b,Nat.divisors_prime_pow pr]
      simp
  have co : Nat.Coprime (∏ p ∈ T,p^e p) (∏ q ∈ S,q) :=
    Nat.Coprime.prod_left (fun p h => Nat.Coprime.prod_right (fun q k =>
      (distinct_coprime (ps p h) (qs q k)
        (fun w => (Finset.disjoint_left.mp ds h) (w.symm ▸ k))).pow_left _))
  obtain ⟨a,b⟩ := data T ps
  obtain ⟨c,d,h⟩ := nine_totals S qs (fun q k => ht.of_dvd_nat
    ((dvd_prod_of_mem (fun p : ℕ => p) k).trans ((dvd_mul_left _ _).trans eq.dvd)))
  let m := (∑ d ∈ t.divisors,d) / t.divisors.card
  have div : t.divisors.card ∣ ∑ d ∈ t.divisors,d := Nat.dvd_iff_mod_eq_zero.mpr hs.2.1
  have fact : t.divisors.card*m = (∑ d ∈ t.divisors,d) := Nat.mul_div_cancel' div
  refine ⟨m,hs.2.2,?_⟩
  rw [← eq,co.card_divisors_mul,co.sum_divisors_mul,a,b,c,d,h] at fact
  apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2^S.card)
  linarith only [fact]

private lemma bound_ones {S : Finset ℕ} (od : ∀ q ∈ S, Odd q)
    (small : (∏ q ∈ S, q%10) ≤ 4) :
    (∀ q ∈ S, q%10 = 1) ∨
    (∃ q F, S = insert q F ∧ q ∉ F ∧ q%10 = 3 ∧ ∀ r ∈ F, r%10 = 1) := by
  induction S using Finset.induction_on with
  | empty => left; simp
  | @insert p A hp ih =>
    rw [prod_insert hp] at small
    have po := Nat.odd_iff.mp (od _ (mem_insert_self p A))
    have op (q : ℕ) (h : q ∈ A) := od q (mem_insert_of_mem h)
    have ne : 0 < (∏ q ∈ A, q%10) := prod_pos (fun q h => by
      have := Nat.odd_iff.mp (op q h)
      omega)
    have up : p%10 ≤ 4 := (Nat.le_mul_of_pos_right _ ne).trans small
    have lim : (∏ q ∈ A, q%10) ≤ 4 :=
      (Nat.le_mul_of_pos_left _ (show 0 < p%10 by omega)).trans small
    rcases ih op lim with h | ⟨q,F,eq,nq,uq,h⟩
    · rcases (show p%10 = 1 ∨ p%10 = 3 by omega) with u | u
      · exact .inl (by simpa only [forall_mem_insert] using And.intro u h)
      · exact .inr ⟨p,A,rfl,hp,u,h⟩
    · subst A
      have pe : p ≠ q := by intro e; exact hp (by rw [e]; simp)
      have u : p%10 = 1 := by
        rw [prod_insert nq,uq,prod_eq_one h] at small
        omega
      refine .inr ⟨q,insert p F,insert_comm _ _ _,by simp [pe.symm,nq],uq,?_⟩
      exact (by simpa only [forall_mem_insert] using And.intro u h)

private lemma product_large {T : Finset ℕ} {w : ℕ → ℕ}
    (low : ∀ p ∈ T, 2 ≤ w p) (ne : T.Nonempty) :
    2 ≤ (∏ p ∈ T, w p) ∧ 2^T.card ≤ (∏ p ∈ T, w p) := by
  have h : 2^T.card ≤ ∏ p ∈ T, w p := by
    rw [← prod_const]
    exact prod_le_prod (fun _ _ => Nat.zero_le _) low
  exact ⟨(Nat.pow_le_pow_right (by decide : 0 < 2) (card_pos.mpr ne)).trans h,h⟩

private lemma large_weight {T : Finset ℕ} {w : ℕ → ℕ}
    (low : ∀ p ∈ T, 2 ≤ w p) (small : (∏ p ∈ T,w p) ≤ 9)
    {p : ℕ} (mem : p ∈ T) (big : 5 ≤ w p) : T = {p} := by
  by_contra hn
  have rest : (T.erase p).Nonempty := by
    by_contra e
    rw [not_nonempty_iff_eq_empty] at e
    exact hn (by rw [← insert_erase mem,e]; rfl)
  have hi := (product_large (w := w) (fun q h => low q (mem_of_mem_erase h)) rest).1
  have e := prod_erase_mul _ w mem
  have := Nat.mul_le_mul hi big
  omega

private lemma tri_mean {p q r a b c : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (pq : p ≠ q) (pr : p ≠ r) (qr : q ≠ r) (hs : spec (p^a*q^b*r^c)) :
    ∃ m : ℕ, Pal m ∧ (a+1)*(b+1)*(c+1)*m =
      (∑ i ∈ range (a+1), p^i)*(∑ i ∈ range (b+1), q^i)*(∑ i ∈ range (c+1), r^i) := by
  have cop := ((distinct_coprime hp hq pq).pow_left a).pow_right b
  have cop' := (((distinct_coprime hp hr pr).pow_left a).mul_left
    ((distinct_coprime hq hr qr).pow_left b)).pow_right c
  obtain ⟨_,hd,hm⟩ := hs
  have hc : (p^a*q^b*r^c).divisors.card = (a+1)*(b+1)*(c+1) := by
    rw [cop'.card_divisors_mul,cop.card_divisors_mul]
    simp [Nat.divisors_prime_pow hp,Nat.divisors_prime_pow hq,Nat.divisors_prime_pow hr]
  have he : (p^a*q^b*r^c).divisors.sum id =
      (∑ i ∈ range (a+1), p^i)*(∑ i ∈ range (b+1), q^i)*(∑ i ∈ range (c+1), r^i) := by
    change (∑ d ∈ (p^a*q^b*r^c).divisors, d) = _
    rw [cop'.sum_divisors_mul,cop.sum_divisors_mul]
    simp [Nat.divisors_prime_pow hp,Nat.divisors_prime_pow hq,Nat.divisors_prime_pow hr]
  rw [hc,he] at hd hm
  exact ⟨_,hm,Nat.mul_div_cancel' (Nat.dvd_iff_mod_eq_zero.mpr hd)⟩

private lemma tri_log {p q r a b c : ℕ} (ho : Odd (p^a*q^b*r^c)) (hs : spec (p^a*q^b*r^c)) :
    10^(Nat.log 10 (p^a*q^b*r^c)) =
    (10^(Nat.log 10 p))^a*(10^(Nat.log 10 q))^b*(10^(Nat.log 10 r))^c := by
  have ne : p^a*q^b*r^c ≠ 0 := by have := Nat.odd_iff.mp ho; omega
  have lpq : p^a*q^b ∣ p^a*q^b*r^c := dvd_mul_right _ _
  have lp := (dvd_mul_right _ _).trans lpq
  have lq := (dvd_mul_left _ _).trans lpq
  have lr : r^c ∣ p^a*q^b*r^c := dvd_mul_left _ _
  have h := product_window ne hs (dvd_refl _) (ho.of_dvd_nat lpq) (ho.of_dvd_nat lr)
  have k := product_window ne hs lpq (ho.of_dvd_nat lp) (ho.of_dvd_nat lq)
  rw [h.2,k.2,(power_data ho hs lp).2,(power_data ho hs lq).2,(power_data ho hs lr).2,
    pow_add,pow_add,pow_mul,pow_mul,pow_mul]

private lemma tri_raw {p q r P Q R a b c D w x y z : ℕ}
    (hd : 0 < D) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (pl : x*P ≤ p*D) (pu : p*D < (x+1)*P)
    (ql : y*Q ≤ q*D) (qu : q*D < (y+1)*Q)
    (rl : z*R ≤ r*D) (ru : r*D < (z+1)*R)
    (tl : w*(P^a*Q^b*R^c) ≤ p^a*q^b*r^c*D)
    (tu : p^a*q^b*r^c*D < (w+1)*(P^a*Q^b*R^c)) :
    x^a*y^b*z^c*D < (w+1)*D^(a+b+c) ∧ w*D^(a+b+c) < (x+1)^a*(y+1)^b*(z+1)^c*D := by
  have l := Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left pl a)
    (Nat.pow_le_pow_left ql b)) (Nat.pow_le_pow_left rl c)
  have u := Nat.mul_lt_mul'' (Nat.mul_lt_mul'' (Nat.pow_lt_pow_left pu (by omega : a ≠ 0))
    (Nat.pow_lt_pow_left qu (by omega : b ≠ 0))) (Nat.pow_lt_pow_left ru (by omega : c ≠ 0))
  simp only [mul_pow] at l u
  rw [pow_add,pow_add]
  constructor
  · apply Nat.lt_of_mul_lt_mul_right (a := P^a*Q^b*R^c)
    linarith only [Nat.mul_le_mul_right D l,
      Nat.mul_lt_mul_of_pos_right tu (by positivity : 0 < D^a*D^b*D^c)]
  · apply Nat.lt_of_mul_lt_mul_right (a := P^a*Q^b*R^c)
    linarith only [Nat.mul_lt_mul_of_pos_right u hd,Nat.mul_le_mul_right (D^a*D^b*D^c) tl]

private lemma tri_geom {G H I P Q R a b c D w xl yl zl xu yu zu m d M j : ℕ}
    (hd : 0 < D) (dp : 0 < d) (mp : 0 < M)
    (pl : xl*P^a ≤ G*D^a) (pu : G*D^a ≤ xu*P^a)
    (ql : yl*Q^b ≤ H*D^b) (qu : H*D^b ≤ yu*Q^b)
    (rl : zl*R^c ≤ I*D^c) (ru : I*D^c ≤ zu*R^c)
    (mean : d*m = G*H*I) (scale : P^a*Q^b*R^c = j*M)
    (ml : w*M ≤ m*D) (mu : m*D < (w+1)*M) :
    xl*yl*zl*D*j < (w+1)*d*D^(a+b+c) ∧ w*d*D^(a+b+c) ≤ xu*yu*zu*D*j := by
  have l := Nat.mul_le_mul (Nat.mul_le_mul pl ql) rl
  have u := Nat.mul_le_mul (Nat.mul_le_mul pu qu) ru
  rw [pow_add,pow_add]
  have e := congrArg (· * (D^a*D^b*D^c*D)) mean
  constructor
  · apply Nat.lt_of_mul_lt_mul_right (a := M)
    linarith only [Nat.mul_le_mul_right D l,e,congrArg (· * (xl*yl*zl*D)) scale,
      Nat.mul_lt_mul_of_pos_right mu (show 0 < d*D^a*D^b*D^c by positivity)]
  · apply Nat.le_of_mul_le_mul_right _ mp
    linarith only [Nat.mul_le_mul_right D u,e,congrArg (· * (xu*yu*zu*D)) scale,
      Nat.mul_le_mul_right (d*D^a*D^b*D^c) ml]

set_option maxHeartbeats 1500000 in
private lemma tri_necessary (rev : ℕ → ℕ → ℕ) (rz : ∀ n, rev 0 n = 0)
    (rs : ∀ h n, rev (h+1) n = n%10*10^h + rev h (n/10))
    {p q r a b c : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (pq : p ≠ q) (pr : p ≠ r) (qr : q ≠ r)
    (ho : Odd (p^a*q^b*r^c)) (hs : spec (p^a*q^b*r^c))
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (dc : (a+1)*(b+1)*(c+1) ≤ 100) (k : ℕ) :
    let u := p%(10*10^k)
    let v := q%(10*10^k)
    let w := r%(10*10^k)
    (let D := 10^k
    let x := rev (k+1) u
    let y := rev (k+1) v
    let z := rev (k+1) w
    let t := rev (k+1) (u^a*v^b*w^c)
    let opts := fun e h i : ℕ => (i^e,(i+1)^e)::(if 1 < h ∧ h < D ∧ i*10^(Nat.log 10 h) = h*D
      then
        let g := (∑ j ∈ range (e+1), h^j)*(D/10^(Nat.log 10 h))^e
        [(g,g)]
      else [])
    let d := (a+1)*(b+1)*(c+1)
    let V := ((∑ i ∈ range (a+1), u^i)*(∑ i ∈ range (b+1), v^i)*(∑ i ∈ range (c+1), w^i))%(10*D)
    decide (x^a*y^b*z^c*D < (t+1)*D^(a+b+c) ∧ t*D^(a+b+c) < (x+1)^a*(y+1)^b*(z+1)^c*D) &&
      (List.range d).any fun e =>
        let N := V+10*D*e
        let W := rev (k+1) (N/d)
        N%d == 0 && N/d%10 != 0 && (opts a u x).any fun L =>
          (opts b v y).any fun M => (opts c w z).any fun H => [1,10,100].any fun j =>
            decide (L.1*M.1*H.1*D*j < (W+1)*d*D^(a+b+c) ∧ W*d*D^(a+b+c) ≤ L.2*M.2*H.2*D*j)) = true := by
  let D := 10^k
  let u := p%(10*D)
  let v := q%(10*D)
  let w := r%(10*D)
  let d := (a+1)*(b+1)*(c+1)
  let t := p^a*q^b*r^c
  have dd : 0 < D := by unfold D; positivity
  have dp : 0 < d := by unfold d; positivity
  have tn : t ≠ 0 := by unfold t; have := Nat.odd_iff.mp ho; omega
  have pq' : p^a*q^b ∣ t := dvd_mul_right _ _
  have pp := hs.1 p (Nat.mem_divisors.mpr
    ⟨(dvd_pow_self _ (by omega : a ≠ 0)).trans ((dvd_mul_right _ _).trans pq'),tn⟩)
  have qp := hs.1 q (Nat.mem_divisors.mpr
    ⟨(dvd_pow_self _ (by omega : b ≠ 0)).trans ((dvd_mul_left _ _).trans pq'),tn⟩)
  have rp := hs.1 r (Nat.mem_divisors.mpr
    ⟨(dvd_pow_self _ (by omega : c ≠ 0)).trans (dvd_mul_left _ _),tn⟩)
  have pt := hs.1 t (Nat.mem_divisors.mpr ⟨dvd_rfl,tn⟩)
  have hlog := tri_log ho hs
  have P := high_window rev rz rs hp.ne_zero pp rfl k
  have Q := high_window rev rz rs hq.ne_zero qp rfl k
  have R := high_window rev rz rs hr.ne_zero rp rfl k
  have T := high_window rev rz rs tn pt rfl k
  unfold t at T
  rw [hlog] at T
  have raw := tri_raw dd ha hb hc P.1 P.2 Q.1 Q.2 R.1 R.2 T.1 T.2
  obtain ⟨m,pm,hm⟩ := tri_mean hp hq hr pq pr qr hs
  have gp := geom_bounds p a hp.pos
  have gq := geom_bounds q b hq.pos
  have gr := geom_bounds r c hr.pos
  have low : t ≤ d*m := (Nat.mul_le_mul (Nat.mul_le_mul gp.1 gq.1) gr.1).trans hm.ge
  have mt : m ≤ t := by
    apply Nat.le_of_mul_le_mul_left _ dp
    unfold d t
    linarith only [hm,Nat.mul_le_mul (Nat.mul_le_mul gp.2.2 gq.2.2) gr.2.2]
  obtain ⟨j,jmem,jval⟩ := power_scale tn low dc mt
  unfold t at jval
  rw [hlog] at jval
  have mn : m ≠ 0 := by
    intro h; rw [h,mul_zero] at low; omega
  have M := high_window rev rz rs mn pm rfl k
  obtain ⟨L,lm,ll,lu⟩ := geom_opt hp P.1 P.2 a
  obtain ⟨U,um,ul,uu⟩ := geom_opt hq Q.1 Q.2 b
  obtain ⟨H,wm,wl,wu⟩ := geom_opt hr R.1 R.2 c
  have mean := tri_geom dd dp (by positivity) ll lu ul uu wl wu hm jval M.1 M.2
  have rem : d*m%(10*D) =
      ((∑ i ∈ range (a+1), u^i)*(∑ i ∈ range (b+1), v^i)*(∑ i ∈ range (c+1), w^i))%(10*D) := by
    unfold d u v w
    rw [hm]
    simp only [Nat.mul_mod,geom_mod,Nat.mod_mod]
  obtain ⟨e,em,ex,ey⟩ := residue dp (by positivity) rem
  have rm (x : ℕ) : rev (k+1) (x%(10*10^k)) = rev (k+1) x := by
    rw [← pow_succ',rev_mod rev rz rs]
  have rt : rev (k+1) ((p%(10*10^k))^a*(q%(10*10^k))^b*(r%(10*10^k))^c) =
      rev (k+1) (p^a*q^b*r^c) := by
    rw [← rm (p^a*q^b*r^c),← rm ((p%(10*10^k))^a*(q%(10*10^k))^b*(r%(10*10^k))^c)]
    simp only [Nat.mul_mod,← Nat.pow_mod,Nat.mod_mod]
  dsimp only
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true,beq_iff_eq,bne_iff_ne,rt,rm]
  refine ⟨raw,e,em,⟨ex,?_⟩,L,lm,U,um,H,wm,j,jmem,?_⟩
  · unfold u v w D at ey
    rw [ey,Nat.mod_mul_right_mod]
    exact (pal_at_log mn pm).1.ne'
  · unfold u v w D at ey
    rw [ey,rm]
    exact mean

-- The digit caps keep the kernel checks for the three-factor windows small.
private lemma tri_lift (pred : ℕ → ℕ → ℕ → ℕ → Bool) (k p q r : ℕ) {A B C : ℕ}
    (bp : p/10^k%10 ≤ A) (bq : q/10^k%10 ≤ B) (br : r/10^k%10 ≤ C)
    (rows nextRows : List (ℕ × ℕ × ℕ))
    (old : (p%10^k,q%10^k,r%10^k) ∈ rows)
    (pass : pred k (p%(10*10^k)) (q%(10*10^k)) (r%(10*10^k)) = true)
    (table : (rows.all fun t => (List.range (A+1)).all fun i => (List.range (B+1)).all fun j =>
      (List.range (C+1)).all fun l =>
      let x := t.1 + 10^k*i
      let y := t.2.1 + 10^k*j
      let z := t.2.2 + 10^k*l
      !pred k x y z || decide ((x,y,z) ∈ nextRows)) = true) :
    (p%10^(k+1),q%10^(k+1),r%10^(k+1)) ∈ nextRows := by
  have t := List.all_eq_true.mp table _ old
  have x := List.all_eq_true.mp t _ (List.mem_range.mpr (Nat.lt_succ_of_le bp))
  have y := List.all_eq_true.mp x _ (List.mem_range.mpr (Nat.lt_succ_of_le bq))
  have z := List.all_eq_true.mp y _ (List.mem_range.mpr (Nat.lt_succ_of_le br))
  simp only [lift_digit,pass,Bool.not_true,Bool.false_or,decide_eq_true_eq] at z
  rwa [pow_succ']

-- The possible fourth power in a triple forces a factor ending in 0011.
-- Longer factors give the wrong leading digit for the divisor mean.
private lemma scale_411 {k m : ℕ} (lo : 10^k ≤ 20*m) (hi : 100*m < 7*10^k) :
    10^k = 100*10^(Nat.log 10 m) := by
  have large : 2 ≤ k := by by_contra h; interval_cases k <;> norm_num at lo hi <;> omega
  obtain ⟨n,hn⟩ : ∃ n, k = n+1+1 := ⟨k-2,by omega⟩
  rw [hn,pow_succ',pow_succ'] at lo hi ⊢
  have e : Nat.log 10 m = n := Nat.log_eq_of_pow_le_of_lt_pow
    (by omega) (by rw [pow_succ]; omega)
  rw [e]
  omega

private lemma unit_411 {P q r S m : ℕ} (div : 100 ∣ P)
    (eq : q%10000 = 11) (er : r%100 = 1)
    (s : S = P^4+5*P^3+10*P^2+10*P+5)
    (e : 20*m = S*(q+1)*(r+1)) : m%10 ≠ 5 := by
  have q25 : (q+1)%25 = 12 := by omega
  have r25 : (r+1)%25 = 2 := by omega
  have sp : S%25 = 5 := by
    obtain ⟨x,hx⟩ := div
    have u : S = 5 + 25*(4*x*(P^3+5*P^2+10*P+10)) := by
      rw [s,hx]
      ring
    rw [u,Nat.add_mul_mod_self_left]
  have c : 20*m%25 = 20 := by rw [e,Nat.mul_mod,Nat.mul_mod S,sp,q25,r25]
  omega

private lemma partner_411 {q : ℕ} (hq : q.Prime) (pq : Pal q)
    (eq : q%10000 = 11) (ne : q ≠ 11) :
    (q+1)*1000 ≤ 1101*10^(Nat.log 10 q) := by
  let rev := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
    (fun h f n => n%10 * 10^h + f (n/10))
  have rz : ∀ n, rev 0 n = 0 := fun _ => rfl
  have rs : ∀ h n, rev (h+1) n = n%10*10^h + rev h (n/10) := fun _ _ => rfl
  have fit : 3 ≤ Nat.log 10 q := Nat.le_log_of_pow_le (by decide)
    (by norm_num; omega)
  have win := inc_window fit (high_window rev rz rs hq.ne_zero pq rfl 3).2
  have v : rev 4 q = 1100 := by rw [← rev_mod rev rz rs 4 q,show q%10^4 = 11 from eq]; rfl
  change (q+1)*1000 ≤ (rev 4 q+1)*10^(Nat.log 10 q) at win
  rw [v] at win
  exact win

private lemma bounds_411 {P Q R S q r m : ℕ} (big : 100 ≤ P)
    (qp : 0 < Q) (rp : 0 < R) (ql : Q ≤ q) (rl : R ≤ r)
    (up : 2*S ≤ (2*P+13)*P^3) (low : (P+5)*P^3 ≤ S)
    (u : (q+1)*1000 ≤ 1200*Q)
    (v : q ≠ 11 → (q+1)*1000 ≤ 1101*Q)
    (w : (r+1)*100 ≤ 102*R)
    (e : 20*m = S*(q+1)*(r+1)) :
    P^4*Q*R ≤ 20*m ∧ 100*m < 7*(P^4*Q*R) ∧ (q ≠ 11 → 100*m < 6*(P^4*Q*R)) := by
  have pp : 0 < P := by omega
  have x : 200*S ≤ 213*P^4 := by linarith only [up,Nat.mul_le_mul_right (P^3) big]
  have y : P^4 ≤ S := by linarith only [low,Nat.zero_le (P^3)]
  have pos : 0 < P^4*Q*R := by positivity
  refine ⟨?_,?_,fun ne => ?_⟩
  · rw [e]
    exact Nat.mul_le_mul (Nat.mul_le_mul y (ql.trans (Nat.le_succ _))) (rl.trans (Nat.le_succ _))
  · linarith only [e,Nat.mul_le_mul (Nat.mul_le_mul x u) w,pos]
  · linarith only [e,Nat.mul_le_mul (Nat.mul_le_mul x (v ne)) w,pos]

-- When q = 11, m agrees with 3(r+1) modulo 10^a, where p = 10^a+1.
private lemma congr_411 {P r S m : ℕ} (div : 100 ∣ P)
    (s : S = P^4+5*P^3+10*P^2+10*P+5)
    (e : 20*m = S*(11+1)*(r+1)) :
    ∀ D, D ∣ P → m%D = (3*(r%D+1))%D := by
  have d5 := dvd_trans (by decide : 5 ∣ 100) div
  obtain ⟨b,hb⟩ := d5
  have w : m = 3*(r+1) + P*(3*(b*P^2+P^2+2*P+2)*(r+1)) := by
    rw [s,hb] at e
    rw [hb]
    linarith only [e]
  intro D hd
  have he : m ≡ 3*(r+1) [MOD P] := by
    rw [w]
    exact Nat.add_mul_mod_self_left _ _ _
  have hD : m%D = 3*(r+1)%D := he.of_dvd hd
  rw [hD]
  simp only [Nat.mul_mod,Nat.add_mod,Nat.mod_mod]

-- At the first nonzero digit 10^i of r above its units, the new digit
-- of m would be 3, whereas the corresponding leading digit is at least 6.
set_option maxHeartbeats 1200000 in
private lemma tail_411 {r m S a P R : ℕ}
    (pr : Pal r) (nr : r ≠ 0) (pm : Pal m) (nm : m ≠ 0) (u : r%10 = 1)
    (bit : ∀ i, r/10^i%10 ≤ 1) (ha : 1 ≤ a)
    (ee : P = 10^a) (rr : R = 10^(Nat.log 10 r))
    (low : (P+5)*P^3 ≤ S) (e : 20*m = S*(11+1)*(r+1))
    (scale : P^4*R = 10*10^(Nat.log 10 m))
    (cong : ∀ D, D ∣ P → m%D = (3*(r%D+1))%D) : False := by
  let rev := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
    (fun h f n => n%10 * 10^h + f (n/10))
  have rz : ∀ n, rev 0 n = 0 := fun _ => rfl
  have rs : ∀ h n, rev (h+1) n = n%10*10^h + rev h (n/10) := fun _ _ => rfl
  have win (i : ℕ) (hi : 1 ≤ i) (ia : i ≤ a) (tail : r%10^i = 1) :
      m%10^i = 6 ∧
        m*10^i < (6*10^i + m/10^i%10 + 1)*10^(Nat.log 10 m) := by
    have d : 10^i ∣ P := by rw [ee]; exact Nat.pow_dvd_pow _ ia
    have big : 10 ≤ 10^i := Nat.pow_le_pow_right (by decide : 0 < 10) hi
    have mm : m%10^i = 6 := by rw [cong _ d,tail,Nat.mod_eq_of_lt (by omega)]
    have w := (high_window rev rz rs nm pm rfl i).2
    have g : 10*rev i m = 6*10^i := by
      obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
      rw [← rev_mod rev rz rs b.succ m,mm,rs b 6]
      simp only [show 6%10 = 6 from rfl,show 6/10 = 0 from rfl,rev_zero rev rz rs b,Nat.succ_eq_add_one,pow_succ']
      ring
    rw [rev_step rev rz rs,g] at w
    exact ⟨mm,w⟩
  have tails (i : ℕ) (hi : 1 ≤ i) (ia : i ≤ a) : r%10^i = 1 := by
    induction i,hi using Nat.le_induction with
    | base => exact u
    | succ i hi ih =>
      have prev := ih (by omega)
      by_cases h : r/10^i%10 = 0
      · rw [lift_pow,prev,h,zero_mul,add_zero]
      have digit : r/10^i%10 = 1 := by have := bit i; omega
      have big : 10 ≤ 10^i := Nat.pow_le_pow_right (by decide : 0 < 10) hi
      have d : 10^(i+1) ∣ P := by rw [ee]; exact Nat.pow_dvd_pow _ ia
      have mm : m%10^(i+1) = 6+3*10^i := by
        rw [cong _ d,lift_pow r,prev,digit,one_mul,Nat.mod_eq_of_lt (by rw [pow_succ]; omega)]
        omega
      obtain ⟨v,z⟩ := win i hi (by omega) prev
      rw [lift_pow m,v] at mm
      have md := Nat.eq_of_mul_eq_mul_right (by positivity : 0 < 10^i) (Nat.add_left_cancel mm)
      rw [md] at z
      have lower := (high_window rev rz rs nr pr rfl i).1
      rw [from_one rev rz rs hi prev,digit,← rr] at lower
      have p4 : P^4 ≤ S := by linarith only [low,Nat.zero_le (P^3)]
      have l : (10^i+1)*R ≤ (r+1)*10^i := lower.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))
      exfalso
      linarith only [z,Nat.mul_le_mul p4 l,congrArg (· * 10^i) e,
        congrArg (· * (10^i+1)) scale,show 0 < 10^(Nat.log 10 m) by positivity]
  have hi := (win a ha le_rfl (tails a ha le_rfl)).2
  rw [← ee] at hi
  have top := Nat.mul_le_mul_right (10^(Nat.log 10 m)) (show 6*P+m/P%10+1 ≤ 6*P+10 by omega)
  have rl : R ≤ r+1 := by rw [rr]; exact (Nat.pow_log_le_self _ nr).trans (Nat.le_succ _)
  linarith only [hi.trans_le top, Nat.mul_le_mul_right P (Nat.mul_le_mul low rl),
    congrArg (· * P) e, congrArg (· * (P+5)) scale,show 0 < 10^(Nat.log 10 m) by positivity]

set_option maxHeartbeats 1400000 in
private lemma tri_411 {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (pq : p ≠ q) (pr : p ≠ r) (qr : q ≠ r)
    (ho : Odd (p^4*q^1*r^1)) (hs : spec (p^4*q^1*r^1))
    (ep : p%100 = 1) (eq : q%10000 = 11) (er : r%100 = 1) : False := by
  obtain ⟨m,pm,hm⟩ := tri_mean hp hq hr pq pr qr hs
  rw [pow_one,pow_one] at ho hs
  have nz : p^4*q*r ≠ 0 := by have := Nat.odd_iff.mp ho; omega
  have d := dvd_mul_right (p^4*q) r
  have d' : p^4*r ∣ p^4*q*r := by rw [mul_right_comm]; exact dvd_mul_right _ _
  have p1 : p%10 = 1 := by omega
  have palq := hs.1 q (Nat.mem_divisors.mpr ⟨(dvd_mul_left _ _).trans d,nz⟩)
  have palr := hs.1 r (Nat.mem_divisors.mpr ⟨dvd_mul_left _ _,nz⟩)
  obtain ⟨pp,bit⟩ := fourth_bits ho hs d' hp.one_lt p1
  let a := Nat.log 10 p
  let P := 10^a
  let Q := 10^(Nat.log 10 q)
  let R := 10^(Nat.log 10 r)
  let S := P^4+5*P^3+10*P^2+10*P+5
  have a2 : 2 ≤ a := Nat.le_log_of_pow_le (by decide) (by have := hp.one_lt; norm_num; omega)
  have big : 100 ≤ P := Nat.pow_le_pow_right (by decide : 0 < 10) a2
  have div : 100 ∣ P := Nat.pow_dvd_pow 10 a2
  have qp : 0 < Q := by unfold Q; positivity
  have rp : 0 < R := by unfold R; positivity
  have e : 20*m = S*(q+1)*(r+1) := by
    change p = P+1 at pp
    rw [pp] at hm
    simp only [sum_range_succ,sum_range_zero,pow_zero,pow_one] at hm
    unfold S
    linarith only [hm]
  obtain ⟨low,up⟩ := four_sum (show 10 ≤ P by omega) (show S = _ from rfl)
  have v : q ≠ 11 → (q+1)*1000 ≤ 1101*Q := partner_411 hq palq eq
  have u : (q+1)*1000 ≤ 1200*Q := by
    by_cases h : q = 11
    · unfold Q
      rw [h]
      decide
    · have := v h; omega
  have w : (r+1)*100 ≤ 102*R := q_bound hr palr bit (k := 2) (by decide) er
  obtain ⟨l,h,h'⟩ := bounds_411 big qp rp (Nat.pow_log_le_self _ hq.ne_zero)
    (Nat.pow_log_le_self _ hr.ne_zero) up low u v w e
  have mn : m ≠ 0 := by
    have : 0 < P^4*Q*R := by positivity
    omega
  have scale : P^4*Q*R = 100*10^(Nat.log 10 m) := by
    have t : P^4*Q*R = 10^(a*4+Nat.log 10 q+Nat.log 10 r) := by rw [pow_add,pow_add,pow_mul]
    rw [t] at l h ⊢
    exact scale_411 l h
  by_cases ne : q ≠ 11
  · have hi := h' ne
    rw [scale] at l hi
    have pos : 0 < 10^(Nat.log 10 m) := by positivity
    have bounds := (pal_at_log mn pm).2
    have lo : 5 < m%10+1 := Nat.lt_of_mul_lt_mul_right (a := 10^(Nat.log 10 m))
      (show 5*10^(Nat.log 10 m) < (m%10+1)*10^(Nat.log 10 m) by omega)
    have upper : m%10 < 6 := Nat.lt_of_mul_lt_mul_right (a := 10^(Nat.log 10 m))
      (show m%10*10^(Nat.log 10 m) < 6*10^(Nat.log 10 m) by omega)
    exact unit_411 div eq er rfl e (by omega)
  · have q11 := not_not.mp ne
    have q10 : Q = 10 := by unfold Q; rw [q11]; decide
    rw [q11] at e
    rw [q10] at scale
    have short : P^4*R = 10*10^(Nat.log 10 m) := by linarith only [scale]
    exact tail_411 palr hr.ne_zero pm mn (by omega) bit (a := a) (by omega)
      rfl rfl low e short (congr_411 div rfl e)

private lemma tri_exponents {p q r a b c : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (ho : Odd (p^a*q^b*r^c)) (hs : spec (p^a*q^b*r^c))
    (ep : p%10 = 1) (eq : q%10 = 1) (er : r%10 = 1) :
    (4 ≤ a → 2 > b) ∧ (3 ≤ a → 2 ≤ b → 2 > c) := by
  have pq' : p^a*q^b ∣ p^a*q^b*r^c := dvd_mul_right _ _
  constructor
  · intro ca
    by_contra! cb
    have d := (mul_dvd_mul (pow_dvd_pow p ca) (pow_dvd_pow q cb)).trans pq'
    have v := (fourth_bits ho hs d hp.one_lt ep).2 (Nat.log 10 q)
    have u := (nontrivial_square ho hs ((dvd_mul_left _ _).trans d) hq.one_lt eq).2
    omega
  · intro ca cb
    by_contra! cc
    have d := mul_dvd_mul (mul_dvd_mul (pow_dvd_pow p ca) (pow_dvd_pow q cb)) (pow_dvd_pow r cc)
    have f := (dvd_mul_right _ _).trans d
    have u := cube_digit ho hs ((dvd_mul_right _ _).trans f) hp.one_lt ep
    have v := (nontrivial_square ho hs ((dvd_mul_left _ _).trans f) hq.one_lt eq).2
    have w := (nontrivial_square ho hs ((dvd_mul_left _ _).trans d) hr.one_lt er).2
    have z := (Nat.mul_le_mul u v).trans (one_piece ho hs f (Nat.log 10 p) (Nat.log 10 q))
    have y := (Nat.mul_le_mul z w).trans
      (one_piece ho hs d (Nat.log 10 p+Nat.log 10 q) (Nat.log 10 r))
    omega

private lemma tri_shape_bits {p : ℕ} (ep : p%10 = 1)
    (form : p = 10^(Nat.log 10 p)+1) (k : ℕ) : p/10^k%10 ≤ 1 := by
  by_cases h0 : k = 0
  · rw [h0,pow_zero,Nat.div_one,ep]
  by_cases sm : k < Nat.log 10 p
  · obtain ⟨d,hd⟩ := Nat.pow_dvd_pow 10 (show k+1 ≤ Nat.log 10 p by omega)
    have lo : 1 < 10^k := Nat.one_lt_pow h0 (by decide)
    rw [pow_succ'] at hd
    rw [form,hd,Nat.add_comm,← Nat.mod_mul_left_div_self,
      Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega),Nat.div_eq_of_lt lo]
    omega
  have big := Nat.pow_le_pow_right (by decide : 0 < 10) (le_of_not_gt sm)
  have lo : 1 < 10^k := Nat.one_lt_pow h0 (by decide)
  have le : p/10^k < 2 := (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by omega)
  exact (Nat.mod_le _ _).trans (by omega)

private lemma tri_precision {p q r a b c : ℕ} (hp : p.Prime) (hq : q.Prime)
    (ho : Odd (p^a*q^b*r^c)) (hs : spec (p^a*q^b*r^c))
    (ha : 2 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (ep : p%10 = 1) (eq : q%10 = 1) :
    let s := p = 10^(Nat.log 10 p)+1
    let A := if s then 1 else 3
    let L := if a = 4 ∨ ¬s then 1 else if a = 3 then 3 else 4
    (¬s → a = 2 ∧ b = 1) ∧
    (∀ k : ℕ, p/10^k%10 ≤ A) ∧ (∀ k : ℕ, q/10^k%10 ≤ L) ∧
    (∀ k : ℕ, r/10^k%10 ≤ L) ∧ (∀ k : ℕ, q*r/10^k%10 ≤ L) := by
  have dp : p^a ∣ p^a*q^b*r^c := (dvd_mul_right _ _).trans (dvd_mul_right _ _)
  have d2 := (pow_dvd_pow p ha).trans dp
  have upper (ns : ¬p = 10^(Nat.log 10 p)+1) : 5 ≤ p^2/10^(Nat.log 10 p)%10 := by
    by_contra! small
    exact ns (square_shape ho hs d2 hp ep (by omega))
  intro s A L
  have cap (x : ℕ) (d : p^a*x ∣ p^a*q^b*r^c) (k : ℕ) :
      x/10^k%10 ≤ L := by
    unfold L
    split
    · rename_i h
      rcases h with e|e
      · subst a
        exact (fourth_bits ho hs d hp.one_lt ep).2 k
      · have dx := (mul_dvd_mul_right (pow_dvd_pow p ha) x).trans d
        have v := (Nat.mul_le_mul_right (x/10^k%10) (upper e)).trans
          (one_piece ho hs dx (Nat.log 10 p) k)
        omega
    split
    · rename_i h
      subst a
      have u := cube_digit ho hs dp hp.one_lt ep
      have v := (Nat.mul_le_mul_right (x/10^k%10) u).trans (one_piece ho hs d (Nat.log 10 p) k)
      omega
    · have dx := (mul_dvd_mul_right (pow_dvd_pow p ha) x).trans d
      have u := (nontrivial_square ho hs d2 hp.one_lt ep).2
      have v := (Nat.mul_le_mul_right (x/10^k%10) u).trans
        (one_piece ho hs dx (Nat.log 10 p) k)
      omega
  have dq := dvd_pow_self q (by omega : b ≠ 0)
  have dr := dvd_pow_self r (by omega : c ≠ 0)
  have d : p^a*(q*r) ∣ p^a*q^b*r^c := by
    rw [mul_assoc (p^a) (q^b)]
    exact mul_dvd_mul_left _ (mul_dvd_mul dq dr)
  refine ⟨?_,?_,cap q ((mul_dvd_mul_left _ (dvd_mul_right _ _)).trans d),
    cap r ((mul_dvd_mul_left _ (dvd_mul_left _ _)).trans d),cap _ d⟩
  · intro ns
    have ca : ¬3 ≤ a := fun h => ns (cube_shape ho hs ((pow_dvd_pow p h).trans dp) hp ep)
    have cb : ¬2 ≤ b := by
      intro h
      have prod := (mul_dvd_mul (pow_dvd_pow p ha) (pow_dvd_pow q h)).trans
        (dvd_mul_right _ (r^c))
      have z := (nontrivial_square ho hs ((dvd_mul_left _ _).trans prod) hq.one_lt eq).2
      have w := (Nat.mul_le_mul (upper ns) z).trans (one_piece ho hs prod (Nat.log 10 p) (Nat.log 10 q))
      omega
    omega
  intro k
  unfold A
  split
  · rename_i h
    exact tri_shape_bits ep h k
  rw [pow_two] at d2
  by_contra! lk
  have := (Nat.mul_le_mul lk lk).trans (one_piece ho hs d2 k k)
  omega

-- Two repeated primes force a central coefficient of at least four
-- in p²q², and the central coefficient of q² itself is at most four.
private lemma tri_qr_caps {p q r a b c : ℕ} (hp : p.Prime) (hq : q.Prime)
    (ho : Odd (p^a*q^b*r^c)) (hs : spec (p^a*q^b*r^c))
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 1 ≤ c) (ep : p%10 = 1) (eq : q%10 = 1)
    (k : ℕ) : q/10^k%10 ≤ 1 ∧ r/10^k%10 ≤ 2 := by
  have d := mul_dvd_mul (mul_dvd_mul (pow_dvd_pow p ha) (pow_dvd_pow q hb))
    (dvd_pow_self r (by omega : c ≠ 0))
  have f := (dvd_mul_right _ _).trans d
  have dp := (dvd_mul_right _ _).trans f
  have dq := (dvd_mul_left _ _).trans f
  have u := (nontrivial_square ho hs dp hp.one_lt ep).2
  have v := (nontrivial_square ho hs dq hq.one_lt eq).2
  have w := one_piece ho hs f (Nat.log 10 p) (Nat.log 10 q)
  have z := (Nat.mul_le_mul u v).trans w
  have h := (Nat.mul_le_mul_right (r/10^k%10) z).trans
    (one_piece ho hs d (Nat.log 10 p+Nat.log 10 q) k)
  have lo := Nat.mul_le_mul_right (q^2/10^(Nat.log 10 q)%10) u
  exact ⟨tri_shape_bits eq (square_shape ho hs dq hq eq (by omega)) k,by omega⟩

-- Consequences of the necessary prefix and suffix windows. At most
-- 4*5*5 choices are checked per retained row. The central digit of
-- the repeated square bounds each digit of the product of its partners.
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private lemma tri_units_first :
  let rev := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
    (fun h f n => n%10 * 10^h + f (n/10))
  let test := fun a b c L k u v w : ℕ =>
    let D := 10^k
    let x := rev (k+1) u
    let y := rev (k+1) v
    let z := rev (k+1) w
    let t := rev (k+1) (u^a*v^b*w^c)
    let opts := fun e h i : ℕ => (i^e,(i+1)^e)::(if 1 < h ∧ h < D ∧ i*10^(Nat.log 10 h) = h*D
      then
        let g := (∑ j ∈ range (e+1), h^j)*(D/10^(Nat.log 10 h))^e
        [(g,g)]
      else [])
    let d := (a+1)*(b+1)*(c+1)
    let V := ((∑ i ∈ range (a+1), u^i)*(∑ i ∈ range (b+1), v^i)*(∑ i ∈ range (c+1), w^i))%(10*D)
    decide (v*w/D%10 ≤ L) &&
    (decide (x^a*y^b*z^c*D < (t+1)*D^(a+b+c) ∧ t*D^(a+b+c) < (x+1)^a*(y+1)^b*(z+1)^c*D) &&
      (List.range d).any fun e =>
        let N := V+10*D*e
        let W := rev (k+1) (N/d)
        N%d == 0 && N/d%10 != 0 && (opts a u x).any fun L =>
          (opts b v y).any fun M => (opts c w z).any fun H => [1,10,100].any fun j =>
            decide (L.1*M.1*H.1*D*j < (W+1)*d*D^(a+b+c) ∧ W*d*D^(a+b+c) ≤ L.2*M.2*H.2*D*j))
  ∀ a b c A L B C p q r : ℕ, ((a = 2 ∧ b = 1 ∧ c = 1 ∧ A = 1 ∧ L = 4 ∧ B = 4 ∧ C = 4)) →
    p%10 = 1 → q%10 = 1 → r%10 = 1 →
    (∀ k, p/10^k%10 ≤ A) → (∀ k, q/10^k%10 ≤ B) → (∀ k, r/10^k%10 ≤ C) →
    (∀ k, test a b c L k (p%(10*10^k)) (q%(10*10^k)) (r%(10*10^k)) = true) →
    a = 4 ∧ b = 1 ∧ c = 1 ∧ p%100 = 1 ∧
      ((q%10000 = 11 ∧ r%100 = 1) ∨ (r%10000 = 11 ∧ q%100 = 1)) := by
  intro rev test a b c A L B C p q r comb ep eq er bp bq br pass
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := comb
  · have h1 : (p%10,q%10,r%10) ∈ ([(1,1,1)] : List (ℕ × ℕ × ℕ)) := by simp [ep,eq,er]
    have h2 := tri_lift (test 2 1 1 4) 1 p q r (bp 1) (bq 1) (br 1) _
      [(1,1,1), (1,1,11), (1,1,21), (1,1,31), (1,1,41), (1,11,1), (1,11,11), (1,11,21), (1,11,31),
       (1,21,1), (1,21,11), (1,21,21), (1,31,1), (1,31,11), (1,41,1), (11,1,1), (11,1,11),
       (11,1,21), (11,1,31), (11,1,41), (11,11,1), (11,11,11), (11,11,21), (11,21,1), (11,21,11),
       (11,31,1), (11,41,1)] h1 (pass 1) (by decide +kernel)
    have h3 := tri_lift (test 2 1 1 4) 2 p q r (bp 2) (bq 2) (br 2) _
      [(1,1,41), (1,1,241), (1,1,441), (1,101,141), (1,101,341), (1,201,41), (1,201,141), (1,201,241),
       (101,1,41), (101,1,141), (101,1,241), (101,1,341), (101,1,441), (1,21,21), (101,21,21),
       (1,41,1), (1,41,201), (1,141,101), (1,141,201), (1,241,1), (1,241,201), (1,341,101),
       (1,441,1), (101,41,1), (101,141,1), (101,241,1), (101,341,1), (101,441,1), (11,1,1),
       (11,1,201), (11,1,301), (11,101,101), (11,101,201), (11,201,1), (11,201,101), (11,301,1),
       (11,1,21), (11,1,121), (11,1,221), (11,1,321), (11,101,21), (11,101,121), (111,1,21),
       (11,21,1), (11,21,101), (11,121,1), (11,121,101), (11,221,1), (11,321,1), (111,21,1)] h2 (pass 2) (by decide +kernel)
    have h4 := tri_lift (test 2 1 1 4) 3 p q r (bp 3) (bq 3) (br 3) _
      [(101,1,1241), (101,1001,241), (101,1,441), (101,21,21), (101,241,1001), (101,1241,1),
       (101,441,1), (11,1,201), (11,1,1201), (11,1,3201), (11,1001,201), (11,1001,2201),
       (11,2001,1201), (11,3001,201), (11,101,101), (11,101,1101), (11,101,3101), (11,1101,101),
       (11,1101,2101), (11,2101,1101), (11,3101,101), (11,201,1), (11,201,1001), (11,201,3001),
       (11,1201,1), (11,1201,2001), (11,2201,1001), (11,3201,1), (11,101,121), (11,101,1121),
       (111,1,1021), (111,1001,21), (11,121,101), (11,1121,101), (111,21,1001), (111,1021,1)] h3 (pass 3) (by decide +kernel)
    have h5 := tri_lift (test 2 1 1 4) 4 p q r (bp 4) (bq 4) (br 4) _
      [(11,1,3201), (11,1001,20201), (11,1001,2201), (11,2001,1201), (11,101,10101), (11,10101,101),
       (11,20201,1001), (11,1201,2001), (11,2201,1001), (11,3201,1), (111,1,1021), (111,1,11021),
       (111,1001,21), (111,21,1001), (111,1021,1), (111,11021,1)] h4 (pass 4) (by decide +kernel)
    have h6 := tri_lift (test 2 1 1 4) 5 p q r (bp 5) (bq 5) (br 5) _
      [(11,101,110101), (11,101,310101), (11,100101,10101), (11,100101,210101), (11,200101,110101),
       (11,300101,10101), (11,10101,100101), (11,10101,300101), (11,110101,101),
       (11,110101,200101), (11,210101,100101), (11,310101,101), (111,1,1021), (111,1,201021),
       (111,100001,101021), (111,1021,1), (111,101021,100001), (111,201021,1)] h5 (pass 5) (by decide +kernel)
    have h7 := tri_lift (test 2 1 1 4) 6 p q r (bp 6) (bq 6) (br 6) _
      [] h6 (pass 6) (by decide +kernel)
    exact (List.not_mem_nil h7).elim

-- Consequences of the necessary prefix and suffix windows. At most
-- 4*5*5 choices are checked per retained row. The central digit of
-- the repeated square bounds each digit of the product of its partners.
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private lemma tri_units_rest :
  let rev := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
    (fun h f n => n%10 * 10^h + f (n/10))
  let test := fun a b c L k u v w : ℕ =>
    let D := 10^k
    let x := rev (k+1) u
    let y := rev (k+1) v
    let z := rev (k+1) w
    let t := rev (k+1) (u^a*v^b*w^c)
    let opts := fun e h i : ℕ => (i^e,(i+1)^e)::(if 1 < h ∧ h < D ∧ i*10^(Nat.log 10 h) = h*D
      then
        let g := (∑ j ∈ range (e+1), h^j)*(D/10^(Nat.log 10 h))^e
        [(g,g)]
      else [])
    let d := (a+1)*(b+1)*(c+1)
    let V := ((∑ i ∈ range (a+1), u^i)*(∑ i ∈ range (b+1), v^i)*(∑ i ∈ range (c+1), w^i))%(10*D)
    decide (v*w/D%10 ≤ L) &&
    (decide (x^a*y^b*z^c*D < (t+1)*D^(a+b+c) ∧ t*D^(a+b+c) < (x+1)^a*(y+1)^b*(z+1)^c*D) &&
      (List.range d).any fun e =>
        let N := V+10*D*e
        let W := rev (k+1) (N/d)
        N%d == 0 && N/d%10 != 0 && (opts a u x).any fun L =>
          (opts b v y).any fun M => (opts c w z).any fun H => [1,10,100].any fun j =>
            decide (L.1*M.1*H.1*D*j < (W+1)*d*D^(a+b+c) ∧ W*d*D^(a+b+c) ≤ L.2*M.2*H.2*D*j))
  ∀ a b c A L B C p q r : ℕ, ((a = 2 ∧ b = 1 ∧ c = 1 ∧ A = 3 ∧ L = 1 ∧ B = 1 ∧ C = 1) ∨
    (a = 2 ∧ b = 2 ∧ c = 1 ∧ A = 1 ∧ L = 4 ∧ B = 1 ∧ C = 2) ∨
    (a = 2 ∧ b = 2 ∧ c = 2 ∧ A = 1 ∧ L = 4 ∧ B = 1 ∧ C = 2) ∨
    (a = 3 ∧ b = 1 ∧ c = 1 ∧ A = 1 ∧ L = 3 ∧ B = 3 ∧ C = 3) ∨
    (a = 3 ∧ b = 2 ∧ c = 1 ∧ A = 1 ∧ L = 3 ∧ B = 1 ∧ C = 2) ∨
    (a = 3 ∧ b = 3 ∧ c = 1 ∧ A = 1 ∧ L = 3 ∧ B = 1 ∧ C = 2) ∨
    (a = 4 ∧ b = 1 ∧ c = 1 ∧ A = 1 ∧ L = 1 ∧ B = 1 ∧ C = 1)) →
    p%10 = 1 → q%10 = 1 → r%10 = 1 →
    (∀ k, p/10^k%10 ≤ A) → (∀ k, q/10^k%10 ≤ B) → (∀ k, r/10^k%10 ≤ C) →
    (∀ k, test a b c L k (p%(10*10^k)) (q%(10*10^k)) (r%(10*10^k)) = true) →
    a = 4 ∧ b = 1 ∧ c = 1 ∧ p%100 = 1 ∧
      ((q%10000 = 11 ∧ r%100 = 1) ∨ (r%10000 = 11 ∧ q%100 = 1)) := by
  intro rev test a b c A L B C p q r comb ep eq er bp bq br pass
  rcases comb with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · have h1 : (p%10,q%10,r%10) ∈ ([(1,1,1)] : List (ℕ × ℕ × ℕ)) := by simp [ep,eq,er]
    have h2 := tri_lift (test 2 1 1 1) 1 p q r (bp 1) (bq 1) (br 1) _
      [(1,1,1), (1,1,11), (1,11,1), (11,1,1), (11,1,11), (11,11,1), (21,1,1), (21,1,11), (21,11,1),
       (31,1,1)] h1 (pass 1) (by decide +kernel)
    have h3 := tri_lift (test 2 1 1 1) 2 p q r (bp 2) (bq 2) (br 2) _
      [(11,1,1), (311,1,1), (21,1,1), (21,1,101), (21,101,1), (121,1,1), (121,1,101), (121,101,1),
       (221,1,1)] h2 (pass 2) (by decide +kernel)
    have h4 := tri_lift (test 2 1 1 1) 3 p q r (bp 3) (bq 3) (br 3) _
      [] h3 (pass 3) (by decide +kernel)
    exact (List.not_mem_nil h4).elim
  · have h1 : (p%10,q%10,r%10) ∈ ([(1,1,1)] : List (ℕ × ℕ × ℕ)) := by simp [ep,eq,er]
    have h2 := tri_lift (test 2 2 1 4) 1 p q r (bp 1) (bq 1) (br 1) _
      [(1,1,11), (1,11,21), (11,1,21), (11,11,1)] h1 (pass 1) (by decide +kernel)
    have h3 := tri_lift (test 2 2 1 4) 2 p q r (bp 2) (bq 2) (br 2) _
      [(1,101,111), (101,1,111), (101,101,111)] h2 (pass 2) (by decide +kernel)
    have h4 := tri_lift (test 2 2 1 4) 3 p q r (bp 3) (bq 3) (br 3) _
      [] h3 (pass 3) (by decide +kernel)
    exact (List.not_mem_nil h4).elim
  · have h1 : (p%10,q%10,r%10) ∈ ([(1,1,1)] : List (ℕ × ℕ × ℕ)) := by simp [ep,eq,er]
    have h2 := tri_lift (test 2 2 2 4) 1 p q r (bp 1) (bq 1) (br 1) _
      [] h1 (pass 1) (by decide +kernel)
    exact (List.not_mem_nil h2).elim
  · have h1 : (p%10,q%10,r%10) ∈ ([(1,1,1)] : List (ℕ × ℕ × ℕ)) := by simp [ep,eq,er]
    have h2 := tri_lift (test 3 1 1 3) 1 p q r (bp 1) (bq 1) (br 1) _
      [(1,1,1), (1,1,21), (1,11,11), (1,21,1), (11,1,11), (11,1,21), (11,11,1), (11,21,1)] h1 (pass 1) (by decide +kernel)
    have h3 := tri_lift (test 3 1 1 3) 2 p q r (bp 2) (bq 2) (br 2) _
      [(1,1,1), (1,1,301), (1,101,201), (1,201,101), (1,301,1), (101,1,1), (101,1,101), (101,1,201),
       (101,1,301), (101,101,1), (101,101,101), (101,101,201), (101,201,1), (101,201,101),
       (101,301,1), (11,1,21), (11,21,1)] h2 (pass 2) (by decide +kernel)
    have h4 := tri_lift (test 3 1 1 3) 3 p q r (bp 3) (bq 3) (br 3) _
      [(1,1,1), (1,1,1001), (1,1,2001), (1,1,3001), (1,1001,1), (1,1001,1001), (1,1001,2001),
       (1,2001,1), (1,2001,1001), (1,3001,1), (1001,1,1), (11,1,1021), (11,1021,1)] h3 (pass 3) (by decide +kernel)
    have h5 := tri_lift (test 3 1 1 3) 4 p q r (bp 4) (bq 4) (br 4) _
      [] h4 (pass 4) (by decide +kernel)
    exact (List.not_mem_nil h5).elim
  · have h1 : (p%10,q%10,r%10) ∈ ([(1,1,1)] : List (ℕ × ℕ × ℕ)) := by simp [ep,eq,er]
    have h2 := tri_lift (test 3 2 1 3) 1 p q r (bp 1) (bq 1) (br 1) _
      [(1,1,1), (1,1,11), (1,1,21), (1,11,1), (1,11,11), (1,11,21), (11,1,1), (11,1,11), (11,1,21)] h1 (pass 1) (by decide +kernel)
    have h3 := tri_lift (test 3 2 1 3) 2 p q r (bp 2) (bq 2) (br 2) _
      [(1,11,11), (1,11,111), (1,111,11), (1,11,121), (1,111,21), (11,1,1), (11,1,101), (11,1,11),
       (11,1,111), (11,1,21)] h2 (pass 2) (by decide +kernel)
    have h4 := tri_lift (test 3 2 1 3) 3 p q r (bp 3) (bq 3) (br 3) _
      [(1,11,11), (1,11,1011), (1001,11,11), (1,11,2111), (1,111,11), (11,1,1), (11,1,1001),
       (11,1,2001), (11,1001,1), (11,1001,1001), (11,1,2101), (11,1001,101)] h3 (pass 3) (by decide +kernel)
    have h5 := tri_lift (test 3 2 1 3) 4 p q r (bp 4) (bq 4) (br 4) _
      [(1001,11,11)] h4 (pass 4) (by decide +kernel)
    have h6 := tri_lift (test 3 2 1 3) 5 p q r (bp 5) (bq 5) (br 5) _
      [] h5 (pass 5) (by decide +kernel)
    exact (List.not_mem_nil h6).elim
  · have h1 : (p%10,q%10,r%10) ∈ ([(1,1,1)] : List (ℕ × ℕ × ℕ)) := by simp [ep,eq,er]
    have h2 := tri_lift (test 3 3 1 3) 1 p q r (bp 1) (bq 1) (br 1) _
      [(1,1,11), (1,1,21), (1,11,1), (1,11,11), (1,11,21), (11,1,1), (11,1,11), (11,1,21)] h1 (pass 1) (by decide +kernel)
    have h3 := tri_lift (test 3 3 1 3) 2 p q r (bp 2) (bq 2) (br 2) _
      [] h2 (pass 2) (by decide +kernel)
    exact (List.not_mem_nil h3).elim
  · have h1 : (p%10,q%10,r%10) ∈ ([(1,1,1)] : List (ℕ × ℕ × ℕ)) := by simp [ep,eq,er]
    have h2 := tri_lift (test 4 1 1 1) 1 p q r (bp 1) (bq 1) (br 1) _
      [(1,1,1), (1,1,11), (1,11,1), (11,1,1)] h1 (pass 1) (by decide +kernel)
    have h3 := tri_lift (test 4 1 1 1) 2 p q r (bp 2) (bq 2) (br 2) _
      [(1,1,11), (1,101,11), (101,1,11), (101,1,111), (101,101,11), (1,11,1), (1,11,101), (101,11,1),
       (101,11,101), (101,111,1)] h2 (pass 2) (by decide +kernel)
    have h4 := tri_lift (test 4 1 1 1) 3 p q r (bp 3) (bq 3) (br 3) _
      [(1,1,11), (1,1001,11), (1001,1,11), (1001,1001,11), (1,101,11), (1001,101,11), (1,11,1),
       (1,11,1001), (1001,11,1), (1001,11,1001), (1,11,101), (1001,11,101)] h3 (pass 3) (by decide +kernel)
    have h5 := tri_lift (test 4 1 1 1) 4 p q r (bp 4) (bq 4) (br 4) _
      [(1,1,11), (1,10001,11), (10001,1,11), (10001,10001,11), (1,1001,11), (10001,1001,11), (1,11,1),
       (1,11,10001), (10001,11,1), (10001,11,10001), (1,11,1001), (10001,11,1001)] h4 (pass 4) (by decide +kernel)
    have auto : ((([(1,1,11), (1,10001,11), (10001,1,11), (10001,10001,11), (1,1001,11), (10001,1001,11), (1,11,1),
       (1,11,10001), (10001,11,1), (10001,11,10001), (1,11,1001), (10001,11,1001)] : List (ℕ × ℕ × ℕ))).all fun t => decide (t.1%100 = 1 ∧
          ((t.2.1%10000 = 11 ∧ t.2.2%100 = 1) ∨ (t.2.2%10000 = 11 ∧ t.2.1%100 = 1)))) = true := by
      decide +kernel
    have short := of_decide_eq_true (List.all_eq_true.mp auto _ h5)
    change (p%100000)%100 = 1 ∧
      (((q%100000)%10000 = 11 ∧ (r%100000)%100 = 1) ∨
      ((r%100000)%10000 = 11 ∧ (q%100000)%100 = 1)) at short
    exact ⟨rfl,rfl,rfl,by omega⟩

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 120000 in
private lemma tri_pattern :
    ∀ x y z : Fin 5, ∀ flag : Bool,
    let a := x.val
    let b := y.val
    let c := z.val
    let s := flag = true
    let A := if s then 1 else 3
    let L := if a = 4 ∨ ¬s then 1 else if a = 3 then 3 else 4
    let B := if 2 ≤ b then 1 else L
    let C := if 2 ≤ b then 2 else L
    2 ≤ a → b ≤ a → c ≤ b → 1 ≤ c → (4 ≤ a → 2 > b) → (3 ≤ a → 2 ≤ b → 2 > c) →
    (¬s → a = 2 ∧ b = 1) → ¬(a = 2 ∧ b = 1 ∧ s) →
    ((a = 2 ∧ b = 1 ∧ c = 1 ∧ A = 3 ∧ L = 1 ∧ B = 1 ∧ C = 1) ∨
    (a = 2 ∧ b = 2 ∧ c = 1 ∧ A = 1 ∧ L = 4 ∧ B = 1 ∧ C = 2) ∨
    (a = 2 ∧ b = 2 ∧ c = 2 ∧ A = 1 ∧ L = 4 ∧ B = 1 ∧ C = 2) ∨
    (a = 3 ∧ b = 1 ∧ c = 1 ∧ A = 1 ∧ L = 3 ∧ B = 3 ∧ C = 3) ∨
    (a = 3 ∧ b = 2 ∧ c = 1 ∧ A = 1 ∧ L = 3 ∧ B = 1 ∧ C = 2) ∨
    (a = 3 ∧ b = 3 ∧ c = 1 ∧ A = 1 ∧ L = 3 ∧ B = 1 ∧ C = 2) ∨
    (a = 4 ∧ b = 1 ∧ c = 1 ∧ A = 1 ∧ L = 1 ∧ B = 1 ∧ C = 1)) := by
  dsimp only
  decide +kernel

-- Every remaining triple has a fourth power and a prime ending in
-- 0011. Switching the other two primes if necessary, use the exact
-- fourth-power argument above to finish.
set_option maxHeartbeats 2000000 in
private lemma tri_units {p q r a b c : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (pq : p ≠ q) (pr : p ≠ r) (qr : q ≠ r)
    (ho : Odd (p^a*q^b*r^c)) (hs : spec (p^a*q^b*r^c))
    (ha : 2 ≤ a) (ca : a ≤ 4) (ba : b ≤ a) (cb : c ≤ b) (hc : 1 ≤ c)
    (ep : p%10 = 1) (eq : q%10 = 1) (er : r%10 = 1) : False := by
  let rev := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
    (fun h f n => n%10 * 10^h + f (n/10))
  have rz : ∀ n, rev 0 n = 0 := fun _ => rfl
  have rs : ∀ h n, rev (h+1) n = n%10*10^h + rev h (n/10) := fun _ _ => rfl
  obtain ⟨c4,c3⟩ := tri_exponents hp hq hr ho hs ep eq er
  have hb : 1 ≤ b := hc.trans cb
  have dc : (a+1)*(b+1)*(c+1) ≤ 100 := Nat.mul_le_mul
    (Nat.mul_le_mul (show a+1 ≤ 5 by omega) (show b+1 ≤ 5 by omega)) (show c+1 ≤ 4 by omega)
  let s := p = 10^(Nat.log 10 p)+1
  let A := if s then 1 else 3
  let L := if a = 4 ∨ ¬s then 1 else if a = 3 then 3 else 4
  let B := if 2 ≤ b then 1 else L
  let C := if 2 ≤ b then 2 else L
  obtain ⟨ns,bp,bq,br,bqr⟩ := tri_precision hp hq ho hs ha hb hc ep eq
  have bq' (k : ℕ) : q/10^k%10 ≤ B := by
    unfold B
    split
    · rename_i h
      exact (tri_qr_caps hp hq ho hs ha h hc ep eq k).1
    · exact bq k
  have br' (k : ℕ) : r/10^k%10 ≤ C := by
    unfold C
    split
    · rename_i h
      exact (tri_qr_caps hp hq ho hs ha h hc ep eq k).2
    · exact br k
  have both {b : Bool} {P : Prop} [Decidable P] (h : P) (e : b = true) : (decide P && b) = true := by
    simp [h,e]
  have pass (k : ℕ) := both
    (show (q%(10*10^k))*(r%(10*10^k))/10^k%10 ≤ L by
        rw [← Nat.mod_mul_left_div_self,← Nat.mul_mod,Nat.mod_mul_left_div_self]
        exact bqr k)
      (tri_necessary rev rz rs hp hq hr pq pr qr ho hs (by omega) hb hc dc k)
  have done : a = 4 ∧ b = 1 ∧ c = 1 ∧ p%100 = 1 ∧
      ((q%10000 = 11 ∧ r%100 = 1) ∨ (r%10000 = 11 ∧ q%100 = 1)) := by
    by_cases first : a = 2 ∧ b = 1 ∧ s
    · refine tri_units_first a b c A L B C p q r ?_ ep eq er bp bq' br' pass
      unfold A B C L
      have sh := first.2.2
      have c1 : c = 1 := by omega
      simp [first.1,first.2.1,c1,sh]
    · refine tri_units_rest a b c A L B C p q r ?_ ep eq er bp bq' br' pass
      change (¬s → a = 2 ∧ b = 1) at ns
      have h := tri_pattern ⟨a,by omega⟩ ⟨b,by omega⟩ ⟨c,by omega⟩ (decide s)
      dsimp only at h
      simp only [decide_eq_true_eq] at h
      exact h ha ba cb hc c4 c3 ns first
  obtain ⟨rfl,rfl,rfl,hp',tail⟩ := done
  rcases tail with ⟨u,v⟩|⟨u,v⟩
  · exact tri_411 hp hq hr pq pr qr ho hs hp' u v
  · rw [mul_right_comm] at ho hs
    exact tri_411 hp hr hq pr pq qr.symm ho hs hp' u v

-- One repeated prime and one factor ending in three. The central digit
-- of p² bounds every digit of the complementary factor q*r by four.
private lemma trio_bounds {p q r a : ℕ} (hp : p.Prime)
    (ep : p%10 = 1) (eq : q%10 = 3) (er : r%10 = 1)
    (ht : Odd (p^a*q*r)) (hs : spec (p^a*q*r)) (ha : 2 ≤ a) (i : ℕ) :
    p/10^i%10 ≤ 1 ∧ q/10^i%10 ≤ 4 ∧ r/10^i%10 ≤ 1 ∧ q*r/10^i%10 ≤ 4 := by
  have d : p^2*(q*r) ∣ p^a*q*r := by
    rw [mul_assoc]
    exact mul_dvd_mul_right (pow_dvd_pow p ha) _
  have dp := (dvd_mul_right _ _).trans d
  have dq := (dvd_mul_left _ _).trans d
  have en : q*r%10 = 3 := by rw [Nat.mul_mod,eq,er]
  have u := one_piece ht hs d i 0
  rw [pow_zero,Nat.div_one,en] at u
  have v := one_piece ht hs d (Nat.log 10 p) i
  have b := (nontrivial_square ht hs dp hp.one_lt ep).2
  have w := Nat.mul_le_mul_right (q*r/10^i%10) b
  by_cases z : i = 0
  · rw [z,pow_zero]
    simp [eq,er,en,ep]
  · rw [pow_two] at dp
    have xp := ends_le ht hs dp (Nat.pos_of_ne_zero z)
    have xr := ends_le ht hs dq (Nat.pos_of_ne_zero z)
    rw [ep,← pow_two] at xp
    rw [eq,er] at xr
    omega

private lemma qr_digit (q r k : ℕ) :
    (q%(10*10^k))*(r%(10*10^k))/10^k%10 = q*r/10^k%10 := by
  rw [← Nat.mod_mul_left_div_self, ← Nat.mul_mod, Nat.mod_mul_left_div_self]

-- Exhaust the windows for exponent patterns (2,1,1) and (3,1,1)
-- with last digits (3,1,1) or (1,3,1). No assumption on the lengths is needed.
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private lemma trio_tables :
  let rev := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
    (fun h f n => n%10 * 10^h + f (n/10))
  let test := fun a b c k u v w : ℕ =>
    let D := 10^k
    let x := rev (k+1) u
    let y := rev (k+1) v
    let z := rev (k+1) w
    let t := rev (k+1) (u^a*v^b*w^c)
    let opts := fun e h i : ℕ => (i^e,(i+1)^e)::(if 1 < h ∧ h < D ∧ i*10^(Nat.log 10 h) = h*D
      then
        let g := (∑ j ∈ range (e+1), h^j)*(D/10^(Nat.log 10 h))^e
        [(g,g)]
      else [])
    let d := (a+1)*(b+1)*(c+1)
    let V := ((∑ i ∈ range (a+1), u^i)*(∑ i ∈ range (b+1), v^i)*(∑ i ∈ range (c+1), w^i))%(10*D)
    decide (x^a*y^b*z^c*D < (t+1)*D^(a+b+c) ∧ t*D^(a+b+c) < (x+1)^a*(y+1)^b*(z+1)^c*D) &&
      (List.range d).any fun e =>
        let N := V+10*D*e
        let W := rev (k+1) (N/d)
        N%d == 0 && N/d%10 != 0 && (opts a u x).any fun L =>
          (opts b v y).any fun M => (opts c w z).any fun H => [1,10,100].any fun j =>
            decide (L.1*M.1*H.1*D*j < (W+1)*d*D^(a+b+c) ∧ W*d*D^(a+b+c) ≤ L.2*M.2*H.2*D*j)
  ∀ a p q r : ℕ,
    ((a = 2 ∧ p%10 = 3 ∧ q%10 = 1 ∧ r%10 = 1 ∧
      ∀ k : ℕ, 0 < k → p/10^k%10 ≤ 1 ∧ q/10^k%10 ≤ 1 ∧ r/10^k%10 ≤ 1) ∨
     (2 ≤ a ∧ a ≤ 3 ∧ p%10 = 1 ∧ q%10 = 3 ∧ r%10 = 1 ∧
      ∀ k : ℕ, p/10^k%10 ≤ 1 ∧ q/10^k%10 ≤ 4 ∧ r/10^k%10 ≤ 1 ∧ q*r/10^k%10 ≤ 4)) →
    (∀ k : ℕ, test a 1 1 k (p%(10*10^k)) (q%(10*10^k)) (r%(10*10^k)) = true) → False := by
  intro rev test a p q r cases' valid
  rcases cases' with ⟨rfl,ep,eq,er,bound⟩ | ⟨ha,ca,ep,eq,er,bound⟩
  · have start : (p%10,q%10,r%10) ∈ ([(3,1,1)] : List (ℕ × ℕ × ℕ)) := by simp [ep,eq,er]
    have step (k : ℕ) (hk : 0 < k) := tri_lift (test 2 1 1) k p q r
      (bound k hk).1 (bound k hk).2.1 (bound k hk).2.2
    have R2 := step 1 (by decide) _ [(3,1,1),(3,1,11),(3,11,1)]
      start (valid 1) (by decide +kernel)
    have R3 := step 2 (by decide) _ [] R2 (valid 2) (by decide +kernel)
    exact List.not_mem_nil R3
  let pred := fun k x y z : ℕ => decide (y*z/10^k%10 ≤ 4) && test a 1 1 k x y z
  have ok (k : ℕ) : pred k (p%(10*10^k)) (q%(10*10^k)) (r%(10*10^k)) = true := by
    simp only [pred,qr_digit,valid,Bool.and_true,decide_eq_true_eq]
    exact (bound k).2.2.2
  have start : (p%10,q%10,r%10) ∈ ([(1,3,1)] : List (ℕ × ℕ × ℕ)) := by simp [ep,eq,er]
  have step (k : ℕ) := tri_lift pred k p q r (bound k).1 (bound k).2.1 (bound k).2.2.1
  rcases (show a = 2 ∨ a = 3 by omega) with rfl | rfl
  · have R2 := step 1 _
      [(1,3,1),(1,13,1),(1,13,11),(1,23,1),(1,33,1)]
      start (ok 1) (by decide +kernel)
    have R3 := step 2 _
      [(1,3,1),(1,3,101),(1,13,11),(1,13,111),(1,23,1),(1,103,1),
       (1,103,101),(1,113,11),(1,203,1),(1,213,11),(1,223,1),(1,303,1),
       (1,313,11),(1,403,1),(101,3,1),(101,13,11),(101,103,1),(101,113,11),
       (101,303,1)]
      R2 (ok 2) (by decide +kernel)
    have R4 := step 3 _
      [(1,103,101),(1,1103,101),(1,2103,101),(1,3103,101),(1,4103,101),(101,303,1),
       (101,303,1001),(101,1303,1),(101,2303,1),(101,3303,1),(101,4303,1),(1001,103,101),
       (1001,1103,101),(1001,2103,101),(1001,3103,101),(1101,103,1001),(1101,1103,1),(1101,2103,1),
       (1101,3103,1)]
      R3 (ok 3) (by decide +kernel)
    have R5 := step 4 _
      [(1001,103,101),(1001,10103,101),(1001,20103,101),(1001,30103,101),(11001,103,101),(11001,10103,101),
       (11001,20103,101)]
      R4 (ok 4) (by decide +kernel)
    have R6 := step 5 _
      []
      R5 (ok 5) (by decide +kernel)
    exact List.not_mem_nil R6
  · have R2 := step 1 _
      [(1,3,1),(1,3,11),(1,13,1),(1,13,11),(1,23,1),(1,33,1),
       (1,43,1),(11,3,1)]
      start (ok 1) (by decide +kernel)
    have R3 := step 2 _
      [(1,3,1),(1,3,11),(1,3,101),(1,3,111),(1,13,11),(1,43,1),
       (1,43,101),(1,103,11),(1,103,111),(1,143,101),(1,203,11),(1,213,11),
       (1,243,1),(1,303,11),(1,403,11),(1,443,1),(101,3,11),(101,23,1)]
      R2 (ok 2) (by decide +kernel)
    have R4 := step 3 _
      [(1,3,101),(1,3,1101),(1001,3,101),(1001,3,111)]
      R3 (ok 3) (by decide +kernel)
    have R5 := step 4 _
      []
      R4 (ok 4) (by decide +kernel)
    exact List.not_mem_nil R5

-- Any prime power multiplying a divisor with some digit at least five is
-- a first power and ends in one. A square would contribute a digit ≥ 2.
private lemma trio_simple {t x y a i : ℕ} (ht : Odd t) (hs : spec t)
    (hx : x.Prime) (ha : 1 ≤ a) (d : x^a*y ∣ t) (hy : 5 ≤ y/10^i%10) :
    a = 1 ∧ x%10 = 1 := by
  have dp := dvd_pow_self x (by omega : a ≠ 0)
  have w := one_piece ht hs ((mul_dvd_mul_right dp y).trans d) 0 i
  rw [pow_zero,Nat.div_one] at w
  have ox := Nat.odd_iff.mp (ht.of_dvd_nat (dp.trans ((dvd_mul_right _ _).trans d)))
  have e : x%10 = 1 := by
    have := Nat.mul_le_mul_left (x%10) hy
    omega
  refine ⟨?_,e⟩
  by_contra h
  have d2 := (mul_dvd_mul_right (pow_dvd_pow x (show 2 ≤ a by omega)) y).trans d
  have lb := (nontrivial_square ht hs ((dvd_mul_right _ _).trans d2) hx.one_lt e).2
  have g := one_piece ht hs d2 (Nat.log 10 x) i
  have := Nat.mul_le_mul lb hy
  omega

set_option maxHeartbeats 1200000 in
private lemma trio_mixed {p q r a b c : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (pq : p ≠ q) (pr : p ≠ r) (qr : q ≠ r)
    (ht : Odd (p^a*q^b*r^c)) (hs : spec (p^a*q^b*r^c))
    (ha : 2 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (last : p%10 = 3 ∨ (p%10 = 1 ∧ q%10 = 3)) : False := by
  let rev := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
    (fun h f n => n%10 * 10^h + f (n/10))
  have rz : ∀ n, rev 0 n = 0 := fun _ => rfl
  have rs : ∀ h n, rev (h+1) n = n%10*10^h + rev h (n/10) := fun _ _ => rfl
  have dpq : p^a*q^b ∣ p^a*q^b*r^c := dvd_mul_right _ _
  have dp := (dvd_mul_right _ _).trans dpq
  have d2 := (pow_dvd_pow p ha).trans dp
  rcases last with ep | ⟨ep,eq⟩
  · have aa : a = 2 := by
      by_contra h
      have g := (power_data ht hs ((pow_dvd_pow p (show 3 ≤ a by omega)).trans dp)).1
      rw [ep] at g
      omega
    have e : p^2%10 = 9 := by rw [Nat.pow_mod,ep]
    have d : 5 ≤ p^2 / 10^0 % 10 := by simp [e]
    have dq : q^b*p^2 ∣ p^a*q^b*r^c := by rw [mul_comm,aa]; exact dvd_mul_right _ _
    have dr : r^c*p^2 ∣ p^a*q^b*r^c := by
      rw [mul_comm,aa,mul_right_comm (p^2) (q^b)]
      exact dvd_mul_right _ _
    obtain ⟨bb,eq⟩ := trio_simple ht hs hq hb dq d
    obtain ⟨cc,er⟩ := trio_simple ht hs hr hc dr d
    subst a b c
    apply trio_tables 2 p q r
    · left
      refine ⟨rfl,ep,eq,er,fun k hk => ?_⟩
      nth_rw 1 [pow_two] at d2
      have f := ends_le ht hs d2 hk
      rw [ep] at f
      nth_rw 1 [pow_one] at dq
      nth_rw 1 [pow_one] at dr
      exact ⟨by omega,binary ht hs dq (by omega) k,binary ht hs dr (by omega) k⟩
    · exact fun k => tri_necessary rev rz rs hp hq hr pq pr qr ht hs
        (by decide) (by decide) (by decide) (by decide) k
  · have dq := dvd_pow_self q (by omega : b ≠ 0)
    have d := mul_dvd_mul (pow_dvd_pow p ha) dq
    have d' := d.trans dpq
    have h : 5 ≤ p^2*q/10^(Nat.log 10 p)%10 := by
      have u := one_piece ht hs d' (Nat.log 10 p) 0
      rw [pow_zero,Nat.div_one,eq,Nat.add_zero] at u
      have := (nontrivial_square ht hs d2 hp.one_lt ep).2
      omega
    have dr : r^c*(p^2*q) ∣ p^a*q^b*r^c := by rw [mul_comm]; exact mul_dvd_mul_right d _
    obtain ⟨cc,er⟩ := trio_simple ht hs hr hc dr h
    have bb : b = 1 := by
      by_contra hb'
      have dd : q^1*(p^2*q) ∣ p^a*q^b*r^c := by
        rw [pow_one,mul_left_comm,← pow_two]
        exact (mul_dvd_mul (pow_dvd_pow p ha) (pow_dvd_pow q (by omega : 2 ≤ b))).trans dpq
      have := (trio_simple ht hs hq le_rfl dd h).2
      omega
    have ca : a ≤ 3 := by
      by_contra hi
      have d4 := (mul_dvd_mul (pow_dvd_pow p (by omega : 4 ≤ a)) dq).trans dpq
      have v := (fourth_bits ht hs d4 hp.one_lt ep).2 0
      rw [pow_zero,Nat.div_one,eq] at v
      omega
    subst b c
    apply trio_tables a p q r
    · right
      rw [pow_one,pow_one] at ht hs
      exact ⟨ha,ca,ep,eq,er,trio_bounds hp ep eq er ht hs ha⟩
    · exact fun k => tri_necessary rev rz rs hp hq hr pq pr qr ht hs
        (by omega) (by decide) (by decide) (by omega) k

private lemma power_order {S : Finset ℕ} (hs : S.card = 3) (f : ℕ → ℕ) :
    ∃ p q r : ℕ, p ≠ q ∧ p ≠ r ∧ q ≠ r ∧ S = {p,q,r} ∧ f p ≤ f q ∧ f q ≤ f r := by
  obtain ⟨x,y,z,a,b,c,rfl⟩ := card_eq_three.mp hs
  rcases le_total (f x) (f y) with h | h
  · rcases le_total (f y) (f z) with i | i
    · exact ⟨x,y,z,a,b,c,rfl,h,i⟩
    rcases le_total (f x) (f z) with j | j
    · exact ⟨x,z,y,b,a,c.symm,by ext; simp; tauto,j,i⟩
    · exact ⟨z,x,y,b.symm,c.symm,a,by ext; simp; tauto,j,h⟩
  · rcases le_total (f x) (f z) with i | i
    · exact ⟨y,x,z,a.symm,c,b,by ext; simp; tauto,h,i⟩
    rcases le_total (f y) (f z) with j | j
    · exact ⟨y,z,x,c,a.symm,b.symm,by ext; simp; tauto,j,i⟩
    · exact ⟨z,y,x,c.symm,b.symm,a.symm,by ext; simp; tauto,j,h⟩

-- Sort by exponent so that p is a repeated prime. If either of the
-- other two primes ends in three, put that prime second.
private lemma trio_by_last {p q r a b c : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (pq : p ≠ q) (pr : p ≠ r) (qr : q ≠ r)
    (ht : Odd (p^a*q^b*r^c)) (hs : spec (p^a*q^b*r^c))
    (ha : 2 ≤ a) (ca : a ≤ 4) (ba : b ≤ a) (cb : c ≤ b) (hc : 1 ≤ c) : False := by
  have hb : 1 ≤ b := hc.trans cb
  have d : p^a*q^b ∣ p^a*q^b*r^c := dvd_mul_right _ _
  have d2 := pow_dvd_pow p ha
  have dp := d2.trans ((dvd_mul_right _ _).trans d)
  have dq := (mul_dvd_mul d2 (dvd_pow_self q (by omega : b ≠ 0))).trans d
  have dr : p^2*r ∣ p^a*q^b*r^c :=
    mul_dvd_mul (d2.trans (dvd_mul_right _ _)) (dvd_pow_self r (by omega))
  rcases square_last ht hs dp with ep | ep
  · rcases partner_last ht hs hp dq with eq | eq
    · rcases partner_last ht hs hp dr with er | er
      · exact tri_units hp hq hr pq pr qr ht hs ha ca ba cb hc ep eq er
      · rw [mul_right_comm (p^a)] at ht hs
        exact trio_mixed hp hr hq pr pq qr.symm ht hs ha hc hb (.inr ⟨ep,er⟩)
    · exact trio_mixed hp hq hr pq pr qr ht hs ha hb hc (.inr ⟨ep,eq⟩)
  · exact trio_mixed hp hq hr pq pr qr ht hs ha hb hc (.inl ep)

private lemma no_three_powers {t : ℕ} (ht : Odd t) (ns : ¬ Squarefree t)
    (hc : t.primeFactors.card = 3) (b : ∀ p, t.factorization p ≤ 4)
    (hs : spec t) : False := by
  have nz : t ≠ 0 := by have := Nat.odd_iff.mp ht; omega
  obtain ⟨r,q,p,rq,rp,qp,h,cb,ba⟩ := power_order hc t.factorization
  obtain ⟨hp,_,_⟩ := Nat.mem_primeFactors.mp (show p ∈ t.primeFactors by simp [h])
  obtain ⟨hq,_,_⟩ := Nat.mem_primeFactors.mp (show q ∈ t.primeFactors by simp [h])
  obtain ⟨hr,dr,_⟩ := Nat.mem_primeFactors.mp (show r ∈ t.primeFactors by simp [h])
  have lr : 1 ≤ t.factorization r := (hr.pow_dvd_iff_le_factorization nz).mp (by rwa [pow_one])
  have f : t = p^t.factorization p * q^t.factorization q * r^t.factorization r := by
    have e := Nat.prod_primeFactors_pow_factorization nz
    rw [h,prod_insert (by simp [rq,rp]),prod_pair qp] at e
    exact e.trans (by ac_rfl)
  obtain ⟨x,hx,dx⟩ := repeated_exists ns
  have lx := (hx.pow_dvd_iff_le_factorization nz).mp dx
  have place := Nat.mem_primeFactors.mpr
    ⟨hx,(dvd_pow_self x (by decide : 2 ≠ 0)).trans dx,nz⟩
  rw [h,mem_insert,mem_insert,mem_singleton] at place
  have lp : 2 ≤ t.factorization p := by rcases place with rfl | rfl | rfl <;> omega
  exact trio_by_last hp hq hr qp.symm rp.symm rq.symm (f ▸ ht) (f ▸ hs) lp (b p) ba cb lr

-- There is a factor 9. Even the remaining binary multiple needs at
-- least 2^23 decimal digits. Its average is specified by a product.
def H1 : Prop :=
  ∀ (S : Finset ℕ) (m : ℕ), 23 ≤ S.card →
    (∀ p ∈ S, Nat.Prime p ∧ p%10 = 1) →
    let u := ∏ p ∈ S, p
    2^S.card ≤ Nat.log 10 u + 1 →
    (∀ i, u/10^i%10 ≤ 1) → (∀ d ∈ (u*9).divisors, Pal d) →
    3*m = 13*(∏ p ∈ S, (p+1)/2) → ¬Pal m

-- A prime ending in 3 occurs once. The only prime occurring more
-- than once has two nonzero digits, and its exponent is 2 or 3.
def H2 : Prop :=
  ∀ (S : Finset ℕ) (p a q m : ℕ), 2 ≤ S.card →
    (∀ x ∈ S, Nat.Prime x ∧ x%10 = 1) → p ∉ S → q ∉ S →
    p.Prime → p = 10^(Nat.log 10 p)+1 → 2 ≤ a → a ≤ 3 →
    q.Prime → q%10 = 3 →
    let u := ∏ x ∈ S, x
    2^S.card ≤ Nat.log 10 u + 1 →
    (∀ i, u/10^i%10 ≤ 1) → (∀ i, (q*u/10^i%10)*a ≤ 9) →
    (∀ d ∈ (p^a*(q*u)).divisors, Pal d) →
    (a+1)*m = (∑ i ∈ range (a+1), p^i)*((q+1)/2*(∏ x ∈ S,(x+1)/2)) → ¬Pal m

-- One repeated prime with an interior digit. The central digit of
-- its square is at least five, leaving only binary digits in u.
def H3 : Prop :=
  ∀ (S : Finset ℕ) (p m : ℕ), 3 ≤ S.card →
    (∀ x ∈ S, Nat.Prime x ∧ x%10 = 1) → p ∉ S → p.Prime → p%10 = 1 →
    p ≠ 10^(Nat.log 10 p)+1 → 5 ≤ p^2/10^(Nat.log 10 p)%10 →
    let u := ∏ x ∈ S, x
    2^S.card ≤ Nat.log 10 u + 1 →
    (∀ i, u/10^i%10 ≤ 1) → (∀ d ∈ (p^2*u).divisors, Pal d) →
    3*m = (∑ i ∈ range 3, p^i)*(∏ x ∈ S,(x+1)/2) → ¬Pal m

-- Every repeated prime has just two nonzero digits. The product W
-- of central binomial coefficients controls every digit of u.
def H4 : Prop :=
  ∀ (T S : Finset ℕ) (e : ℕ → ℕ) (m : ℕ), Disjoint T S →
    4 ≤ T.card+S.card → 1 ≤ T.card → T.card ≤ 3 →
    (∀ p ∈ T, Nat.Prime p ∧ p = 10^(Nat.log 10 p)+1 ∧ 2 ≤ e p ∧ e p ≤ 4) →
    (∀ q ∈ S, Nat.Prime q ∧ q%10 = 1) →
    let v := ∏ p ∈ T, p^e p
    let u := ∏ q ∈ S, q
    let W := ∏ p ∈ T, if e p = 4 then 6 else e p
    W ≤ 9 → 2^S.card ≤ (9/W)*(Nat.log 10 u + 1) →
    (∀ i, u/10^i%10 ≤ 9/W) → (∀ d ∈ (v*u).divisors, Pal d) →
    (∏ p ∈ T, (e p+1))*m =
      (∏ p ∈ T, ∑ i ∈ range (e p+1), p^i)*(∏ q ∈ S, (q+1)/2) → ¬Pal m

section

set_option maxHeartbeats 3400000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a326929_R1_H1_R1.H3 := by
  intro h h₂ h₃ h₄ t _ ht ns card b hs
  by_cases two : t.primeFactors.card = 2
  · exact no_two ht ns two b hs
  have cnt : 3 ≤ t.primeFactors.card := by omega
  by_cases d9 : 9 ∣ t
  · have c := nine_size ht hs cnt d9
    obtain ⟨u,eq⟩ := d9
    rw [mul_comm] at eq
    subst t
    obtain ⟨sf,co,hc⟩ := nine_shape ht hs
    obtain ⟨m,pm,_,hm⟩ := nine_mean ht hs sf co
    let S := u.primeFactors
    have si : (∏ p ∈ S,p) = u := Nat.prod_primeFactors_of_squarefree sf
    have ps (p : ℕ) (hp : p ∈ S) : p.Prime ∧ p%10 = 1 :=
      ⟨Nat.prime_of_mem_primeFactors hp,
        (nine_digit ht hs (mul_dvd_mul_right (Nat.dvd_of_mem_primeFactors hp) 9)).1⟩
    have b := (nine_digit ht hs (dvd_refl _)).2.1
    have len := pack_digits ht hs (si.dvd.trans (dvd_mul_right _ _))
      ps (L := 1) (by rwa [si])
    rw [si,one_mul] at len
    have a := h S m (by unfold S; omega) ps
    dsimp only at a
    rw [si] at a
    exact a len b hs.1 hm pm
  by_cases three : t.primeFactors.card = 3
  · exact no_three_powers ht ns three b hs
  have cnt : 4 ≤ t.primeFactors.card := by omega
  let e := fun p => t.factorization p
  let T := t.primeFactors.filter (fun p => 2 ≤ e p)
  let S := t.primeFactors.filter (fun p => ¬2 ≤ e p)
  let w := fun p => if e p = 4 then 6 else if e p = 3 then 3 else
    if p = 10^(Nat.log 10 p)+1 then 2 else 5
  let W := ∏ p ∈ T, w p
  let v := ∏ p ∈ T, p^e p
  let u := ∏ p ∈ S, p
  have n : t ≠ 0 := by have := Nat.odd_iff.mp ht; omega
  have dis : Disjoint T S := by
    apply Finset.disjoint_left.mpr
    intro p h k
    exact (mem_filter.mp k).2 (mem_filter.mp h).2
  have tc : T.card + S.card = t.primeFactors.card := card_filter_add_card_filter_not _
  have subT : T ⊆ t.primeFactors := filter_subset _ _
  have subS : S ⊆ t.primeFactors := filter_subset _ _
  have ps (p : ℕ) (h : p ∈ T) := Nat.prime_of_mem_primeFactors (subT h)
  have qs (p : ℕ) (h : p ∈ S) := Nat.prime_of_mem_primeFactors (subS h)
  have od (p : ℕ) (h : p ∈ S) := ht.of_dvd_nat (Nat.dvd_of_mem_primeFactors (subS h))
  have low (p : ℕ) (h : p ∈ T) : 2 ≤ e p := (mem_filter.mp h).2
  have sub (p : ℕ) (h : p ∈ T) : p^e p ∣ t :=
    ((ps p h).pow_dvd_iff_le_factorization n).mpr le_rfl
  have simple (p : ℕ) (h : p ∈ S) : p^e p = p := by
    have a : 1 ≤ e p := ((qs p h).pow_dvd_iff_le_factorization n).mp
      (by rw [pow_one]; exact Nat.dvd_of_mem_primeFactors (subS h))
    have c : ¬2 ≤ e p := (mem_filter.mp h).2
    rw [show e p = 1 by omega,pow_one]
  have eq : v*u = t := by
    have y := prod_filter_mul_prod_filter_not t.primeFactors (fun p => 2 ≤ e p) (fun p => p^e p)
    rw [prod_congr (s₁ := S) (s₂ := S) rfl simple] at y
    exact y.trans (Nat.prod_primeFactors_pow_factorization n).symm
  have tn : T.Nonempty := by
    obtain ⟨p,hp,d⟩ := repeated_exists ns
    exact ⟨p,mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
      ⟨hp,(dvd_pow_self _ (by decide : 2 ≠ 0)).trans d,n⟩,
      (hp.pow_dvd_iff_le_factorization n).mp d⟩⟩
  have pu (p : ℕ) (h : p ∈ T) : p%10 = 1 :=
    repeated_last ht hs d9 ((pow_dvd_pow p (low p h)).trans (sub p h))
  have data (p : ℕ) (h : p ∈ T) :
      (∃ i, w p ≤ p^e p / 10^i%10) ∧
      (3 ≤ e p → p = 10^(Nat.log 10 p)+1) :=
    power_peak ht hs d9 (ps p h) (low p h) (b p) (sub p h)
  have wl (p : ℕ) (_ : p ∈ T) : 2 ≤ w p := by unfold w; split_ifs <;> decide
  have dv : v ∣ t := (dvd_mul_right _ _).trans eq.dvd
  have du : u ∣ t := (dvd_mul_left _ _).trans eq.dvd
  obtain ⟨i,peak⟩ := peak_product ht hs (T := T) (f := fun p => p^e p) (g := w) dv
    (fun p h => (data p h).1)
  change W ≤ v/10^i%10 at peak
  have bound (j : ℕ) : W*(u/10^j%10) ≤ 9 := by
    have a := (Nat.mul_le_mul_right (u/10^j%10) peak).trans (one_piece ht hs eq.dvd i j)
    omega
  have small : W ≤ 9 := by omega
  obtain ⟨large,pow⟩ := product_large wl tn
  change 2 ≤ W at large
  change 2^T.card ≤ W at pow
  have last : W*(u%10) ≤ 9 := by simpa only [pow_zero,Nat.div_one] using bound 0
  have uw := (digit_factors ht hs (S := S) du).1
  change _ = u%10 at uw
  have narrow : (∏ q ∈ S,q%10) ≤ 4 := by
    rw [uw]
    have := Nat.mul_le_mul_right (u%10) large
    omega
  obtain ⟨m,pm,hm⟩ := factor_info ht hs (e := e) ps qs dis eq
  have pals := hs.1
  rw [← eq] at pals
  rcases bound_ones od narrow with all | ⟨q,F,eqS,out,dq,others⟩
  · have ones (q : ℕ) (h : q ∈ S) := And.intro (qs q h) (all q h)
    by_cases shape : ∀ p ∈ T, p = 10^(Nat.log 10 p)+1
    · have tight : T.card ≤ 3 := by
        by_contra! bad
        have := (Nat.pow_le_pow_right (by decide : 0 < 2) (show 4 ≤ T.card by omega)).trans pow
        omega
      have val : W = (∏ p ∈ T, if e p = 4 then 6 else e p) := by
        apply prod_congr rfl
        intro p h
        have a := low p h
        have z : e p ≤ 4 := b p
        unfold w
        rw [if_pos (shape p h)]
        split_ifs <;> omega
      have bits (j : ℕ) : u/10^j%10 ≤ 9/W :=
        (Nat.le_div_iff_mul_le (by omega : 0 < W)).mpr (by rw [mul_comm]; exact bound j)
      have len := pack_digits ht hs du ones bits
      have use := h₄ T S e m dis (by omega) (card_pos.mpr tn) tight
        (fun p h => ⟨ps p h,shape p h,low p h,b p⟩) ones
      dsimp only at use
      rw [← val] at use
      exact use small len bits pals hm pm
    push Not at shape
    obtain ⟨p,hp,bad⟩ := shape
    have ee : e p = 2 := by
      have := mt (data p hp).2 bad
      have := low p hp
      omega
    have high : w p = 5 := by simp only [w,ee,if_neg bad]; decide
    have one := large_weight wl small hp high.ge
    have we : W = 5 := by unfold W; rw [one,prod_singleton,high]
    have bits (j : ℕ) : u/10^j%10 ≤ 1 := by
      have y := bound j
      rw [we] at y
      omega
    have len := pack_digits ht hs du ones bits
    rw [one_mul] at len
    have cn : T.card = 1 := by rw [one,card_singleton]
    have cap : 5 ≤ p^2/10^(Nat.log 10 p)%10 := by
      have d2 := sub p hp
      rw [ee] at d2
      by_contra! h
      exact bad (square_shape ht hs d2 (ps p hp) (pu p hp) (by omega))
    unfold v at pals
    rw [one,prod_singleton,ee] at pals
    rw [one,prod_singleton,prod_singleton,ee] at hm
    exact h₃ S p m (by omega) ones (Finset.disjoint_left.mp dis hp)
      (ps p hp) (pu p hp) bad cap len bits pals hm pm
  · have digit : u%10 = 3 := by
      rw [← uw,eqS,prod_insert out,dq,prod_eq_one others,mul_one]
    rw [digit] at last
    obtain ⟨p,one⟩ := singleton_of_small_product wl (show W < 4 by omega) tn
    have hp : p ∈ T := by rw [one]; simp
    have wp : W = w p := by unfold W; rw [one,prod_singleton]
    have lo := low p hp
    have hi : e p ≤ 4 := b p
    have form : p = 10^(Nat.log 10 p)+1 ∧ e p ≤ 3 ∧ W = e p := by
      have sh := (data p hp).2
      rw [wp] at last ⊢
      unfold w at last ⊢
      split_ifs at last ⊢ <;> omega
    obtain ⟨sh,lim,we⟩ := form
    have eqU : u = q*(∏ x ∈ F,x) := by unfold u; rw [eqS,prod_insert out]
    have qS : q ∈ S := by simp [eqS]
    have fs : F ⊆ S := by rw [eqS]; exact subset_insert _ _
    have ones (x : ℕ) (h : x ∈ F) := And.intro (qs x (fs h)) (others x h)
    have df := prod_dvd_prod_of_subset F S (fun x : ℕ => x) fs
    have cf : 2 ≤ F.card := by
      rw [one,card_singleton,eqS,card_insert_of_notMem out] at tc
      omega
    have bw (j : ℕ) : (q*(∏ x ∈ F,x)/10^j%10)*e p ≤ 9 := by
      rw [mul_comm,← we,← eqU]
      exact bound j
    have bits (j : ℕ) : (∏ x ∈ F,x)/10^j%10 ≤ 1 := by
      have z := one_piece ht hs (eqU.symm.dvd.trans du) 0 j
      rw [pow_zero,Nat.div_one,dq,Nat.zero_add] at z
      have g := Nat.mul_le_mul_left (q*(∏ x ∈ F,x)/10^j%10) lo
      have y := bw j
      omega
    have len := pack_digits ht hs (df.trans du) ones bits
    rw [one_mul] at len
    unfold v at pals
    rw [one,prod_singleton,eqU] at pals
    rw [one,prod_singleton,prod_singleton,eqS,prod_insert out] at hm
    exact h₂ F p (e p) q m cf ones (fun h => Finset.disjoint_left.mp dis hp (fs h))
      out (ps p hp) sh lo lim (qs q qS) dq len bits bw pals hm pm

end

end OMA.R_oeis_a326929_R1_H1_R1_H3_R1
