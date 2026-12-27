import OMAReductions.R_oeis_a326929_R1_H1_R1

-- Reduction oeis-a326929.R1.H1.R1.H2.R1 of step oeis-a326929.R1.H1.R1.H2
-- Credit: @dotneet

/-!
Odd squarefree members in OEIS A326929. This file rules out three prime
divisors with no size restriction, then separates the general case by
the prime divisors whose units digit is not 1.

* Palindromicity of every divisor prevents carries even in products.
  In particular the units digits multiply to less than 10.
* For three primes p,q,r the divisor mean is m = (p+1)(q+1)(r+1)/8.
  Compare high and low digits of t and m simultaneously. The short
  tables are checked exhaustively in the kernel, including coverage.
  A possible exception has p,q ending in 00001 and r ending in 997.
* For this exception let j be the first nonzero place above the units
  of p or q. A five-state recursion for the reversed low digits of m
  and r forces p = 10^j+1 (after swapping) and a run of nines in r.
  Multiplication copies the run, leaving no space for other digits.
  The high and low windows for m then disagree. See no_three.
* For four or more primes, let S comprise all those ending in 1.
  The sum of the digits of their product is exactly the product of the
  individual digit sums, at least 2^|S|. The exceptional digits give
  further restrictions on that product. The four hypotheses at the
  end concern only the possibility that the explicit mean is a palindrome.

This uses the imported A326929 reduction by @zainhash, in particular
palindrome_coeffs_unique, pal_at_log and prime_log_even.
-/

namespace OMA.R_oeis_a326929_R1_H1_R1_H2_R1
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

private lemma last_product {t : ℕ} (ht : Odd t) (sf : Squarefree t) (hs : spec t) :
    (∏ p ∈ t.primeFactors, p%10) = t%10 := by
  have ne : t ≠ 0 := by have := Nat.odd_iff.mp ht; omega
  have full := Nat.prod_primeFactors_of_squarefree sf
  suffices hh : ∀ S : Finset ℕ, S ⊆ t.primeFactors →
      (∏ p ∈ S, p%10) = (∏ p ∈ S, p)%10 by
    simpa only [full] using hh t.primeFactors (Subset.rfl)
  intro S
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S h ih =>
    intro sub
    have d : p * (∏ x ∈ S, x) ∣ t := by
      have := prod_dvd_prod_of_subset _ _ (fun x : ℕ => x) sub
      rw [prod_insert h, full] at this
      exact this
    have b := (product_window ne hs d
        (ht.of_dvd_nat ((dvd_mul_right _ _).trans d))
        (ht.of_dvd_nat ((dvd_mul_left _ _).trans d))).1
    rw [prod_insert h, prod_insert h, ih ((subset_insert _ _).trans sub), Nat.mul_mod,
      Nat.mod_eq_of_lt b]

private lemma distinct_coprime {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    p.Coprime q := hp.coprime_iff_not_dvd.mpr (fun h => hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp h))

private lemma mean_three {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (pq : p ≠ q) (pr : p ≠ r) (qr : q ≠ r) (h : spec (p*q*r)) :
    ∃ m : ℕ, Pal m ∧ 8*m = (p+1)*(q+1)*(r+1) := by
  have co := distinct_coprime hp hq pq
  have co' := (distinct_coprime hp hr pr).mul_left (distinct_coprime hq hr qr)
  have count : (p*q*r).divisors.card = 8 := by
    rw [co'.card_divisors_mul, co.card_divisors_mul, hp.divisors, hq.divisors, hr.divisors]
    simp [Ne.symm hp.ne_one, Ne.symm hq.ne_one, Ne.symm hr.ne_one]
  have sm : (p*q*r).divisors.sum id = (p+1)*(q+1)*(r+1) := by
    change (∑ d ∈ (p*q*r).divisors, d) = _
    rw [co'.sum_divisors_mul, co.sum_divisors_mul, hp.divisors, hq.divisors, hr.divisors]
    simp [Ne.symm hp.ne_one, Ne.symm hq.ne_one, Ne.symm hr.ne_one, Nat.add_comm]
  obtain ⟨_,div,pal⟩ := h
  rw [count,sm] at div pal
  exact ⟨_,pal,Nat.mul_div_cancel' (Nat.dvd_iff_mod_eq_zero.mpr div)⟩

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

private lemma cut_le {t x y : ℕ} (ht : Odd t) (hs : spec t) (h : x*y ∣ t)
    {i j : ℕ} (hj : 0 < j) (hi : j < i) :
    x%10*(y/10^i%10) + (x/10^i%10)*(y%10) + (x/10^j%10)*(y/10^(i-j)%10) ≤ 9 := by
  let f := fun e : ℕ × ℕ => (x / 10^e.1 % 10)*(y / 10^e.2 % 10)
  have sub : {(j,i-j),(0,i),(i,0)} ⊆ antidiagonal i := by
    simp [insert_subset_iff, Nat.add_sub_of_le hi.le]
  have b := sum_le_sum_of_subset (f := f) sub
  rw [sum_insert (by simp [hj.ne',hi.ne]),sum_pair (by simp; omega)] at b
  change _ ≤ ∑ e ∈ antidiagonal i, (x/10^e.1%10)*(y/10^e.2%10) at b
  rw [carry_free ht hs h] at b
  simp only [f,pow_zero,Nat.div_one] at b
  omega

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

-- A short prime contributes a whole place value when it is incremented.
-- This only arises in the search below for p < 10^k.
private lemma plus_bounds {p k w : ℕ} (hp : p.Prime) (pal : Pal p)
    (lo : w * 10^(Nat.log 10 p) ≤ p * 10^k)
    (hi : p * 10^k < (w+1) * 10^(Nat.log 10 p)) :
    let D := 10^k
    let x := p % (10*D)
    let A := 10^(Nat.log 10 p)
    let pad := if x < D ∧ 1 < x ∧ (x < 10 ∨ x = 11 ∨ 100 ≤ x)
      then D / 10^(Nat.log 10 x) else 1
    (x%10 = 5 → x = 5) ∧
    (if x = 5 then 6*D else w)*A ≤ (p+1)*D ∧
    (p+1)*D ≤ (w+pad)*A := by
  let a := Nat.log 10 p
  let D := 10^k
  let A := 10^a
  let x := p % (10*D)
  have hD : 0 < D := by unfold D; positivity
  change w*A ≤ p*D at lo
  change p*D < (w+1)*A at hi
  have five (h : x%10 = 5) : p = 5 := by
    unfold x at h
    rw [Nat.mod_mul_right_mod] at h
    have dv : 5 ∣ p := by rw [Nat.dvd_iff_mod_eq_zero]; omega
    exact ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) hp).mp dv).symm
  refine ⟨fun hx => ?_, ?_, ?_⟩
  · change x = 5
    have h := five hx
    exact (Nat.mod_eq_of_lt (show p < 10*D by omega)).trans h
  · change (if x = 5 then 6*D else w)*A ≤ (p+1)*D
    split_ifs with e
    · have h := five (by rw [e])
      have ha : A = 1 := by unfold A a; rw [h]; decide
      rw [ha,h, Nat.mul_one]
    · exact lo.trans (Nat.mul_le_mul_right _ (by omega))
  · by_cases short : p < D
    · have e : x = p := Nat.mod_eq_of_lt (by omega)
      have e' : a < k := Nat.log_lt_of_lt_pow hp.ne_zero short
      have ok : p < 10 ∨ p = 11 ∨ 100 ≤ p := by
        by_contra! h
        have ev := prime_log_even hp h.2.1 pal
        have e1 : Nat.log 10 p = 1 := Nat.log_eq_of_pow_le_of_lt_pow h.1 h.2.2
        rw [e1, Nat.even_iff] at ev
        omega
      have dv : A ∣ D := Nat.pow_dvd_pow _ e'.le
      have f : (D/A)*A = D := Nat.div_mul_cancel dv
      have g : p*(D/A) < w+1 := by
        apply Nat.lt_of_mul_lt_mul_right (a := A)
        rw [Nat.mul_assoc, f]
        exact hi
      have up : (p+1)*D ≤ (w+D/A)*A := by
        calc
          (p+1)*D = (p*(D/A)+D/A)*A := by rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc, f, Nat.one_mul]
          _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
      change (p+1)*D ≤ (w+(if x < D ∧ 1 < x ∧ (x < 10 ∨ x = 11 ∨ 100 ≤ x)
        then D / 10^(Nat.log 10 x) else 1))*A
      rw [e, if_pos ⟨short,hp.one_lt,ok⟩]
      exact up
    · have dv : D ∣ A := Nat.pow_dvd_pow _ (Nat.le_log_of_pow_le (by decide) (not_lt.mp short))
      obtain ⟨v,hv⟩ := dv
      have ep : p < (w+1)*v := by
        apply Nat.lt_of_mul_lt_mul_right (a := D)
        rw [hv, Nat.mul_comm D v, ← Nat.mul_assoc] at hi
        exact hi
      have up : (p+1)*D ≤ (w+1)*A := by
        rw [hv, Nat.mul_comm D v, ← Nat.mul_assoc]
        exact Nat.mul_le_mul_right _ ep
      change (p+1)*D ≤ (w+(if x < D ∧ 1 < x ∧ (x < 10 ∨ x = 11 ∨ 100 ≤ x)
        then D / 10^(Nat.log 10 x) else 1))*A
      split_ifs with h
      · have he : Nat.log 10 x < k := Nat.log_lt_of_lt_pow (by omega) h.1
        have hb : 1 ≤ D/10^(Nat.log 10 x) :=
          (Nat.le_div_iff_mul_le (by positivity)).mpr
            (by rw [Nat.one_mul]; exact Nat.pow_le_pow_right (by decide) he.le)
        exact up.trans (Nat.mul_le_mul_right A (by omega))
      · exact up

private lemma half_congr (D a : ℕ) (oa : Odd a) :
    (a+1)/2 ≡ (a%(10*D)+1)/2 [MOD 5*D] := by
  have ox : a % (10*D) % 2 = 1 := by
    rw [Nat.mod_mod_of_dvd _ (show 2 ∣ 10*D from dvd_mul_of_dvd_left (by decide) _)]
    exact Nat.odd_iff.mp oa
  have o := Nat.odd_iff.mp oa
  apply Nat.ModEq.mul_left_cancel' (show (2:ℕ) ≠ 0 by decide)
  rw [show 2*((a+1)/2) = a+1 by omega, show 2*((a%(10*D)+1)/2) = a%(10*D)+1 by omega,
      ← Nat.mul_assoc]
  exact (show a ≡ a % (10*D) [MOD 10*D] from (Nat.mod_mod _ _).symm).add_right 1

private lemma two_ends {D m t : ℕ} (hd : 0 < D) (e : m ≡ t [MOD 5*D]) :
    m%(10*D) = t%(5*D) ∨ m%(10*D) = t%(5*D)+5*D := by
  have e' : m%(10*D)%(5*D) = t%(5*D) :=
    (Nat.mod_mod_of_dvd _ (show 5*D ∣ 10*D from mul_dvd_mul_right (by decide) _)).trans e
  have le := Nat.mod_lt m (by omega : 0 < 10*D)
  by_cases small : m%(10*D) < 5*D
  · left; rwa [Nat.mod_eq_of_lt small] at e'
  · have h : m%(10*D)%(5*D) = m%(10*D)-5*D := by
      rw [Nat.mod_eq_sub_mod (by omega : 5*D ≤ m%(10*D)), Nat.mod_eq_of_lt (by omega)]
    right
    omega

private lemma mean_ends {p q r m D : ℕ} (hp : Odd p) (hq : Odd q) (hr : Odd r) (hd : 0 < D)
    (e : 8*m = (p+1)*(q+1)*(r+1)) :
    let a := p%(10*D)
    let b := q%(10*D)
    let c := r%(10*D)
    let u := ((a+1)/2*((b+1)/2)*((c+1)/2))%(5*D)
    m%(10*D) = u ∨ m%(10*D) = u + 5*D := by
  have f (x : ℕ) (h : Odd x) : x+1 = 2*((x+1)/2) := by
    have := Nat.odd_iff.mp h
    omega
  have em : m = (p+1)/2*((q+1)/2)*((r+1)/2) := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 8)
    calc
      8*m = _ := e
      _ = (2*((p+1)/2))*(2*((q+1)/2))*(2*((r+1)/2)) :=
        congrArg₂ (· * ·) (congrArg₂ (· * ·) (f p hp) (f q hq)) (f r hr)
      _ = _ := by ring
  rw [em]
  exact two_ends hd (((half_congr D p hp).mul (half_congr D q hq)).mul (half_congr D r hr))

private lemma mean_scale {t m : ℕ} (mt : m ≤ t) (tm : t ≤ 8*m) (pos : t ≠ 0) :
    ∃ b : ℕ, (b = 1 ∨ b = 10) ∧ 10*10^(Nat.log 10 m) = b*10^(Nat.log 10 t) := by
  have a := Nat.log_mono_right (b := 10) mt
  have upper : t < 10^(Nat.log 10 m + 1 + 1) := by
    rw [pow_succ]
    have := Nat.lt_pow_succ_log_self (by decide : 1 < (10:ℕ)) m
    omega
  have b := Nat.log_lt_of_lt_pow pos upper
  rcases a.eq_or_lt with h | h
  · exact ⟨10,Or.inr rfl,by rw [h]⟩
  · exact ⟨1,Or.inl rfl,by rw [show Nat.log 10 t = Nat.log 10 m + 1 by omega, pow_succ]; ring⟩

private lemma scale_raw {a b c p q r P Q R D w : ℕ}
    (hd : 0 < D)
    (hlp : a*P ≤ p*D) (hup : p*D < (a+1)*P)
    (hlq : b*Q ≤ q*D) (huq : q*D < (b+1)*Q)
    (hlr : c*R ≤ r*D) (hur : r*D < (c+1)*R)
    (hlt : w*(P*Q*R) ≤ p*q*r*D) (hut : p*q*r*D < (w+1)*(P*Q*R)) :
    a*b*c < (w+1)*D^2 ∧ w*D^2 < (a+1)*(b+1)*(c+1) := by
  have lo := Nat.mul_le_mul (Nat.mul_le_mul hlp hlq) hlr
  have hi := Nat.mul_lt_mul'' (Nat.mul_lt_mul'' hup huq) hur
  constructor
  · apply Nat.lt_of_mul_lt_mul_right (a := P*Q*R)
    linarith only [lo, Nat.mul_lt_mul_of_pos_right hut (pow_pos hd 2)]
  · apply Nat.lt_of_mul_lt_mul_right (a := P*Q*R)
    linarith only [hi,Nat.mul_le_mul_right (D^2) hlt]

private lemma scale_mean {a b c x y z p q r P Q R D w m M j : ℕ}
    (hd : 0 < D) (mean : 8*m = (p+1)*(q+1)*(r+1))
    (hlp : a*P ≤ (p+1)*D) (hup : (p+1)*D ≤ x*P)
    (hlq : b*Q ≤ (q+1)*D) (huq : (q+1)*D ≤ y*Q)
    (hlr : c*R ≤ (r+1)*D) (hur : (r+1)*D ≤ z*R)
    (scale : 10*M = j*(P*Q*R)) (nz : 0 < P*Q*R)
    (hlm : w*M ≤ m*D) (hum : m*D < (w+1)*M) :
    10*(a*b*c) < (w+1)*(8*D^2)*j ∧ w*(8*D^2)*j ≤ 10*(x*y*z) := by
  have lo := Nat.mul_le_mul (Nat.mul_le_mul hlp hlq) hlr
  have hi := Nat.mul_le_mul (Nat.mul_le_mul hup huq) hur
  have sm := congrArg (· * (10*D^3)) mean
  constructor
  · apply Nat.lt_of_mul_lt_mul_right (a := P*Q*R)
    linarith only [lo, sm, congrArg (· * ((w+1)*8*D^2)) scale,
      Nat.mul_lt_mul_of_pos_right hum (show 0 < 80*D^2 by positivity)]
  · apply Nat.le_of_mul_le_mul_right _ nz
    linarith only [hi, sm, congrArg (· * (w*8*D^2)) scale, Nat.mul_le_mul_right (80*D^2) hlm]

private lemma necessary (rev : ℕ → ℕ → ℕ)
    (rz : ∀ n, rev 0 n = 0)
    (rs : ∀ h n, rev (h+1) n = n%10*10^h + rev h (n/10))
    {p q r m : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (op : Odd p) (oq : Odd q) (or' : Odd r)
    (pp : Pal p) (pq : Pal q) (pr : Pal r) (pt : Pal (p*q*r)) (pm : Pal m)
    (hl : Nat.log 10 (p*q*r) = Nat.log 10 p + Nat.log 10 q + Nat.log 10 r)
    (hm : 8*m = (p+1)*(q+1)*(r+1)) (k : ℕ)
    (o₁ : rev (k+1) p ≤ rev (k+1) q) (o₂ : rev (k+1) q ≤ rev (k+1) r) :
    let x := p%(10*10^k)
    let y := q%(10*10^k)
    let z := r%(10*10^k)
    let D := 10^k
    let a := rev (k+1) x
    let b := rev (k+1) y
    let c := rev (k+1) z
    let pad := fun v : ℕ => if v < D ∧ 1 < v ∧ (v < 10 ∨ v = 11 ∨ 100 ≤ v)
      then D / 10^(Nat.log 10 v) else 1
    let lo := (if x = 5 then 6*D else a) * (if y = 5 then 6*D else b) *
      (if z = 5 then 6*D else c)
    let hi := (a + pad x)*(b + pad y)*(c + pad z)
    let u := ((x+1)/2*((y+1)/2)*((z+1)/2))%(5*D)
    let w := rev (k+1) (x*y*z)
    let fit := fun v : ℕ =>
      let e := rev (k+1) v
      let ok := fun j : ℕ => 10*lo < (e+1)*(8*D^2)*j ∧ e*(8*D^2)*j ≤ 10*hi
      0 < v%10 ∧ (ok 1 ∨ ok 10)
    a ≤ b ∧ b ≤ c ∧ (x%10 = 5 → x = 5) ∧ (y%10 = 5 → y = 5) ∧
      (z%10 = 5 → z = 5) ∧ a*b*c < (w+1)*D^2 ∧ w*D^2 < (a+1)*(b+1)*(c+1) ∧
      (fit u ∨ fit (u+5*D)) := by
  let D := 10^k
  have dd : 0 < D := by unfold D; positivity
  have rmod (n : ℕ) : rev (k+1) (n%(10*10^k)) = rev (k+1) n := by
    rw [← pow_succ', rev_mod rev rz rs]
  have rprod : rev (k+1) (p%(10*10^k)*(q%(10*10^k))*(r%(10*10^k))) =
      rev (k+1) (p*q*r) := by
    rw [← rmod (p*q*r), ← rmod (_ * _ * (r%(10*10^k)))]
    simp only [Nat.mul_mod, Nat.mod_mod]
  have a := high_window rev rz rs hp.ne_zero pp rfl k
  have b := high_window rev rz rs hq.ne_zero pq rfl k
  have c := high_window rev rz rs hr.ne_zero pr rfl k
  have nz : p*q*r ≠ 0 := Nat.mul_ne_zero (Nat.mul_ne_zero hp.ne_zero hq.ne_zero) hr.ne_zero
  have t := high_window rev rz rs nz pt hl k
  rw [pow_add,pow_add] at t
  have tr := scale_raw dd a.1 a.2 b.1 b.2 c.1 c.2 t.1 t.2
  have h1 := plus_bounds hp pp a.1 a.2
  have h2 := plus_bounds hq pq b.1 b.2
  have h3 := plus_bounds hr pr c.1 c.2
  have upper : m ≤ p*q*r := by
    have L := Nat.mul_le_mul (Nat.mul_le_mul (show p+1 ≤ 2*p by have := hp.two_le; omega)
        (show q+1 ≤ 2*q by have := hq.two_le; omega)) (show r+1 ≤ 2*r by have := hr.two_le; omega)
    linarith only [hm,L]
  have lower : p*q*r ≤ 8*m := by
    rw [hm]
    exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
  have mn : m ≠ 0 := by omega
  have md : 0 < m%(10*10^k)%10 := by
    rw [Nat.mod_mul_right_mod]
    exact (pal_at_log mn pm).1
  have mw := high_window rev rz rs mn pm rfl k
  obtain ⟨j,hj,he⟩ := mean_scale upper lower nz
  rw [hl,pow_add,pow_add] at he
  have bounds := scale_mean dd hm h1.2.1 h1.2.2 h2.2.1 h2.2.2 h3.2.1 h3.2.2 he
      (by positivity) mw.1 mw.2
  have ends := mean_ends op oq or' dd hm
  dsimp only
  rw [rprod,rmod p,rmod q,rmod r]
  refine ⟨o₁,o₂,h1.1,h2.1,h3.1,tr.1,tr.2,?_⟩
  rw [← rmod m] at bounds
  dsimp only [D] at ends
  rcases ends with e | e
  · left
    rw [← e]
    refine ⟨md,?_⟩
    rcases hj with rfl | rfl
    · exact Or.inl bounds
    · exact Or.inr bounds
  · right
    rw [← e]
    refine ⟨md,?_⟩
    rcases hj with rfl | rfl
    · exact Or.inl bounds
    · exact Or.inr bounds

-- Advancing a row explores all ten choices for each next decimal digit.
private lemma lift_digit (n D : ℕ) :
    n % D + D * ((n / D) % 10) = n % (10*D) := by
  rw [← Nat.mod_mul_left_div_self, ← Nat.mod_mul_left_mod n 10 D]
  exact Nat.mod_add_div _ _

private lemma advance (pred : ℕ → ℕ → ℕ → ℕ → Bool) (k : ℕ) (p q r : ℕ)
    (rows nextRows : List (ℕ × ℕ × ℕ))
    (old : (p%10^k,q%10^k,r%10^k) ∈ rows)
    (pass : pred k (p%(10*10^k)) (q%(10*10^k)) (r%(10*10^k)) = true)
    (table : (rows.all fun t => (List.range 10).all fun i => (List.range 10).all fun j =>
      (List.range 10).all fun l =>
      let x := t.1 + 10^k*i
      let y := t.2.1 + 10^k*j
      let z := t.2.2 + 10^k*l
      !pred k x y z || decide ((x,y,z) ∈ nextRows)) = true) :
    (p%10^(k+1),q%10^(k+1),r%10^(k+1)) ∈ nextRows := by
  have mem (x : ℕ) : (x / 10^k)%10 ∈ List.range 10 := List.mem_range.mpr (Nat.mod_lt _ (by decide))
  have t := List.all_eq_true.mp table _ old
  have u := List.all_eq_true.mp t _ (mem p)
  have v := List.all_eq_true.mp u _ (mem q)
  have w := List.all_eq_true.mp v _ (mem r)
  simp only [lift_digit, pass, Bool.not_true, Bool.false_or, decide_eq_true_eq] at w
  rwa [pow_succ']

private lemma sorted_three {S : Finset ℕ} (hs : S.card = 3) (f : ℕ → ℕ) :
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

private lemma unit_rows : ∀ a b c : Fin 10,
    (a.val%2 = 1 ∧ b.val%2 = 1 ∧ c.val%2 = 1 ∧ a.val ≤ b.val ∧ b.val ≤ c.val ∧
     a.val*b.val*c.val < 10 ∧ a.val*b.val*c.val ≠ 7) →
    (a.val,b.val,c.val) ∈ ([(1,1,1),(1,1,3),(1,1,5),(1,1,9),(1,3,3)] : List (ℕ × ℕ × ℕ)) := by
  decide +kernel

-- The first, second and third levels have 5, 4 and 15 rows.
-- At the fourth level there is no surviving row.
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
private lemma tables :
  let rev := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
    (fun h f n => n%10 * 10^h + f (n/10))
  let test := fun k x y z : ℕ =>
    let D := 10^k
    let a := rev (k+1) x
    let b := rev (k+1) y
    let c := rev (k+1) z
    let pad := fun v : ℕ => if v < D ∧ 1 < v ∧ (v < 10 ∨ v = 11 ∨ 100 ≤ v)
      then D / 10^(Nat.log 10 v) else 1
    let lo := (if x = 5 then 6*D else a) * (if y = 5 then 6*D else b) *
      (if z = 5 then 6*D else c)
    let hi := (a + pad x)*(b + pad y)*(c + pad z)
    let u := ((x+1)/2*((y+1)/2)*((z+1)/2))%(5*D)
    let w := rev (k+1) (x*y*z)
    let fit := fun v : ℕ =>
      let e := rev (k+1) v
      let ok := fun j : ℕ => 10*lo < (e+1)*(8*D^2)*j ∧ e*(8*D^2)*j ≤ 10*hi
      0 < v%10 ∧ (ok 1 ∨ ok 10)
    decide (a ≤ b ∧ b ≤ c ∧ (x%10 = 5 → x = 5) ∧ (y%10 = 5 → y = 5) ∧
      (z%10 = 5 → z = 5) ∧ a*b*c < (w+1)*D^2 ∧ w*D^2 < (a+1)*(b+1)*(c+1) ∧
      (fit u ∨ fit (u+5*D)))
  ∀ p q r : ℕ,
    (p%10,q%10,r%10) ∈ ([(1,1,1),(1,1,3),(1,1,5),(1,1,9),(1,3,3)] : List (ℕ × ℕ × ℕ)) →
    (∀ k : ℕ, k ≤ 3 → test k (p%(10*10^k)) (q%(10*10^k)) (r%(10*10^k)) = true) →
    False := by
  intro rev test p q r h0 hk
  let rows0 : List (ℕ × ℕ × ℕ) := [(1,1,1),(1,1,3),(1,1,5),(1,1,9),(1,3,3)]
  let rows1 : List (ℕ × ℕ × ℕ) := [(1,1,1),(1,1,21),(1,1,41),(1,11,5)]
  let rows2 : List (ℕ × ℕ × ℕ) := [(1,1,721),(1,1,921),(1,101,621),(1,101,821),(1,201,521),(1,201,721),(1,301,421),(1,301,621),(1,401,321),(101,101,521),(101,101,721),(101,201,421),(101,201,621),(101,301,321),(201,201,321)]
  let rows3 : List (ℕ × ℕ × ℕ) := []
  have h1 := advance test 1 p q r rows0 rows1 h0 (hk 1 (by decide)) (by
    unfold test rev rows0 rows1
    decide +kernel)
  have h2 := advance test 2 p q r rows1 rows2 h1 (hk 2 (by decide)) (by
    unfold test rev rows1 rows2
    decide +kernel)
  have h3 := advance test 3 p q r rows2 rows3 h2 (hk 3 (by decide)) (by
    unfold test rev rows2 rows3
    decide +kernel)
  exact List.not_mem_nil h3

private lemma three_factors {t : ℕ} (ht : Odd t) (sf : Squarefree t)
    (card : t.primeFactors.card = 3) (hs : spec t) : t%10 = 7 := by
  let rev := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
    (fun h f n => n%10 * 10^h + f (n/10))
  have rz : ∀ n, rev 0 n = 0 := fun _ => rfl
  have rs : ∀ h n, rev (h+1) n = n%10*10^h + rev h (n/10) := fun _ _ => rfl
  have smaller (x y : ℕ) (h : rev 4 x ≤ rev 4 y) (k : ℕ) (hk : k ≤ 3) :
      rev (k+1) x ≤ rev (k+1) y := by
    have drop (a : ℕ) (le : rev (a+1) x ≤ rev (a+1) y) : rev a x ≤ rev a y := by
      rw [← rev_drop rev rz rs a x, ← rev_drop rev rz rs a y]
      exact Nat.div_le_div_right le
    have h3 := drop 3 h
    have h2 := drop 2 h3
    have h1 := drop 1 h2
    interval_cases k <;> assumption
  obtain ⟨p,q,r,pq,pr,qr,eq,h1,h2⟩ := sorted_three card (rev 4)
  have mp : p ∈ t.primeFactors := by simp [eq]
  have mq : q ∈ t.primeFactors := by simp [eq]
  have mr : r ∈ t.primeFactors := by simp [eq]
  have hp := Nat.prime_of_mem_primeFactors mp
  have hq := Nat.prime_of_mem_primeFactors mq
  have hr := Nat.prime_of_mem_primeFactors mr
  have dp := Nat.dvd_of_mem_primeFactors mp
  have dq := Nat.dvd_of_mem_primeFactors mq
  have dr := Nat.dvd_of_mem_primeFactors mr
  have op := ht.of_dvd_nat dp
  have oq := ht.of_dvd_nat dq
  have or' := ht.of_dvd_nat dr
  have ne := (show t ≠ 0 by have := Nat.odd_iff.mp ht; omega)
  have pp := hs.1 _ (Nat.mem_divisors.mpr ⟨dp,ne⟩)
  have qp := hs.1 _ (Nat.mem_divisors.mpr ⟨dq,ne⟩)
  have rp := hs.1 _ (Nat.mem_divisors.mpr ⟨dr,ne⟩)
  have value : p*q*r = t := by
    simpa [eq,pq,pr,qr,mul_assoc] using Nat.prod_primeFactors_of_squarefree sf
  have ends : p%10*(q%10)*(r%10) = t%10 := by
    simpa [eq,pq,pr,qr,mul_assoc] using last_product ht sf hs
  have logeq : Nat.log 10 (p*q*r) = Nat.log 10 p + Nat.log 10 q + Nat.log 10 r := by
    have d : p*q*r ∣ t := value.dvd
    have l := (product_window ne hs ((dvd_mul_right _ _).trans d) op oq).2
    rw [(product_window ne hs d (op.mul oq) or').2,l]
  have tp := hs.1 _ (Nat.mem_divisors.mpr ⟨value.dvd,ne⟩)
  obtain ⟨m,pm,hm⟩ := mean_three hp hq hr pq pr qr (value.symm ▸ hs)
  by_contra h7
  apply tables p q r
  · have unit (x : ℕ) : rev 1 x = x%10 := by simp [rs,rz]
    have a := smaller p q h1 0 (by decide)
    have b := smaller q r h2 0 (by decide)
    simp only [unit] at a b
    have odd (x : ℕ) (o : Odd x) : x%10%2 = 1 := by
      have := Nat.odd_iff.mp o
      omega
    exact unit_rows ⟨p%10,by omega⟩ ⟨q%10,by omega⟩ ⟨r%10,by omega⟩
      ⟨odd _ op,odd _ oq,odd _ or',a,b,by dsimp; omega,by dsimp; omega⟩
  · intro k hk
    exact decide_eq_true (necessary rev rz rs hp hq hr op oq or' pp qp rp tp pm logeq hm k
      (smaller p q h1 k hk) (smaller q r h2 k hk))

private lemma plus_option {p k w : ℕ} (hp : p.Prime)
    (lo : w * 10^(Nat.log 10 p) ≤ p * 10^k)
    (hi : p * 10^k < (w+1) * 10^(Nat.log 10 p)) :
    let D := 10^k
    let A := 10^(Nat.log 10 p)
    let v := p%(10*D)
    let opt := (w,w+1)::(if v < D ∧ 1 < v ∧ v ≠ 10001 ∧ w*10^(Nat.log 10 v) = v*D
        then [(w+D/10^(Nat.log 10 v),w+D/10^(Nat.log 10 v))] else [])
    ∃ X ∈ opt, X.1*A ≤ (p+1)*D ∧ (p+1)*D ≤ X.2*A := by
  let a := Nat.log 10 p
  let D := 10^k
  let A := 10^a
  have d : 0 < D := by unfold D; positivity
  change w*A ≤ p*D at lo
  change p*D < (w+1)*A at hi
  by_cases short : p < D
  · have h : p%(10*D) = p := Nat.mod_eq_of_lt (by omega)
    have e : a < k := Nat.log_lt_of_lt_pow hp.ne_zero short
    have ne : p ≠ 10001 := by
      intro eq
      subst p
      have h73 : 73 ∣ (10001:ℕ) := ⟨137,rfl⟩
      have := (Nat.dvd_prime hp).mp h73
      omega
    have dv : A ∣ D := Nat.pow_dvd_pow _ e.le
    have f : D/A*A = D := Nat.div_mul_cancel dv
    have g : p*(D/A) < w+1 := by
      apply Nat.lt_of_mul_lt_mul_right (a := A)
      rw [Nat.mul_assoc,f]
      exact hi
    have eq : w*A = p*D := by
      apply le_antisymm lo
      have ul := Nat.mul_le_mul_right A (show p*(D/A) ≤ w by omega)
      rwa [Nat.mul_assoc,f] at ul
    have extra : (w+D/A)*A = (p+1)*D := by rw [Nat.add_mul, eq, f, Nat.add_mul,Nat.one_mul]
    refine ⟨(w+D/A,w+D/A), ?_, extra.le, extra.ge⟩
    apply List.mem_cons_of_mem
    unfold D at h
    rw [h, if_pos ⟨short,hp.one_lt,ne,eq⟩]
    exact List.mem_singleton.mpr rfl
  · refine ⟨(w,w+1),List.mem_cons_self, lo.trans (Nat.mul_le_mul_right _ (by omega)),?_⟩
    have dv : D ∣ A := Nat.pow_dvd_pow _ (Nat.le_log_of_pow_le (by decide) (not_lt.mp short))
    obtain ⟨v,hv⟩ := dv
    have ep : p < (w+1)*v := by
      apply Nat.lt_of_mul_lt_mul_right (a := D)
      rw [hv, Nat.mul_comm D v, ← Nat.mul_assoc] at hi
      exact hi
    change (p+1)*D ≤ (w+1)*A
    rw [hv, Nat.mul_comm D v, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ ep

private lemma necessary7 (rev : ℕ → ℕ → ℕ)
    (rz : ∀ n, rev 0 n = 0)
    (rs : ∀ h n, rev (h+1) n = n%10*10^h + rev h (n/10))
    {p q r m : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (op : Odd p) (oq : Odd q) (or' : Odd r)
    (pp : Pal p) (pq : Pal q) (pr : Pal r) (pt : Pal (p*q*r)) (pm : Pal m)
    (hl : Nat.log 10 (p*q*r) = Nat.log 10 p + Nat.log 10 q + Nat.log 10 r)
    (hm : 8*m = (p+1)*(q+1)*(r+1)) (k : ℕ) :
  let test := fun k x y z : ℕ =>
    let D := 10^k
    let a := rev (k+1) x
    let b := rev (k+1) y
    let c := rev (k+1) z
    let opt := fun v w : ℕ =>
      (w,w+1)::(if v < D ∧ 1 < v ∧ v ≠ 10001 ∧ w*10^(Nat.log 10 v) = v*D
        then [(w+D/10^(Nat.log 10 v),w+D/10^(Nat.log 10 v))] else [])
    let u := ((x+1)/2*((y+1)/2)*((z+1)/2))%(5*D)
    let w := rev (k+1) (x*y*z)
    decide (a*b*c < (w+1)*D^2 ∧ w*D^2 < (a+1)*(b+1)*(c+1)) &&
    ((opt x a).any fun X => (opt y b).any fun Y => (opt z c).any fun Z =>
      [u,u+5*D].any fun v =>
      let e := rev (k+1) v
      [1,10].any fun j =>
        decide (10*(X.1*Y.1*Z.1) < (e+1)*(8*D^2)*j ∧ e*(8*D^2)*j ≤ 10*(X.2*Y.2*Z.2)))
  test k (p%(10*10^k)) (q%(10*10^k)) (r%(10*10^k)) = true := by
  intro test
  let D := 10^k
  have dd : 0 < D := by unfold D; positivity
  have rmod (n : ℕ) : rev (k+1) (n%(10*10^k)) = rev (k+1) n := by
    rw [← pow_succ', rev_mod rev rz rs]
  have rprod : rev (k+1) (p%(10*10^k)*(q%(10*10^k))*(r%(10*10^k))) =
      rev (k+1) (p*q*r) := by
    rw [← rmod (p*q*r), ← rmod (_ * _ * (r%(10*10^k)))]
    simp only [Nat.mul_mod, Nat.mod_mod]
  have a := high_window rev rz rs hp.ne_zero pp rfl k
  have b := high_window rev rz rs hq.ne_zero pq rfl k
  have c := high_window rev rz rs hr.ne_zero pr rfl k
  have nz : p*q*r ≠ 0 := Nat.mul_ne_zero (Nat.mul_ne_zero hp.ne_zero hq.ne_zero) hr.ne_zero
  have t := high_window rev rz rs nz pt hl k
  rw [pow_add,pow_add] at t
  have tr := scale_raw dd a.1 a.2 b.1 b.2 c.1 c.2 t.1 t.2
  obtain ⟨X,mX,lX,uX⟩ := plus_option hp a.1 a.2
  obtain ⟨Y,mY,lY,uY⟩ := plus_option hq b.1 b.2
  obtain ⟨Z,mZ,lZ,uZ⟩ := plus_option hr c.1 c.2
  have upper : m ≤ p*q*r := by
    have L := Nat.mul_le_mul (Nat.mul_le_mul (show p+1 ≤ 2*p by have := hp.two_le; omega)
        (show q+1 ≤ 2*q by have := hq.two_le; omega)) (show r+1 ≤ 2*r by have := hr.two_le; omega)
    linarith only [hm,L]
  have lower : p*q*r ≤ 8*m := by
    rw [hm]
    exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
  have mn : m ≠ 0 := by omega
  have mw := high_window rev rz rs mn pm rfl k
  obtain ⟨j,hj,he⟩ := mean_scale upper lower nz
  rw [hl,pow_add,pow_add] at he
  have bounds := scale_mean dd hm lX uX lY uY lZ uZ he (by positivity) mw.1 mw.2
  have ends := mean_ends op oq or' dd hm
  unfold test
  dsimp only
  rw [rprod,rmod p,rmod q,rmod r, Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨tr,List.any_eq_true.mpr ⟨X,mX,List.any_eq_true.mpr ⟨Y,mY,List.any_eq_true.mpr
    ⟨Z,mZ,List.any_eq_true.mpr ⟨m%(10*10^k),?_,List.any_eq_true.mpr ⟨j,?_,?_⟩⟩⟩⟩⟩⟩
  · rw [List.mem_cons,List.mem_singleton]; exact ends
  · rw [List.mem_cons,List.mem_singleton]; exact hj
  · rw [decide_eq_true_eq,rmod m]
    exact bounds

private lemma next7 (pred : ℕ → ℕ → ℕ → ℕ → Bool) (k : ℕ) (p q r : ℕ)
    (ap : ∀ i, p/10^i%10 ≤ 1) (aq : ∀ i, q/10^i%10 ≤ 1)
    (rows nextRows : List (ℕ × ℕ × ℕ))
    (old : (p%10^k,q%10^k,r%10^k) ∈ rows)
    (pass : pred k (p%(10*10^k)) (q%(10*10^k)) (r%(10*10^k)) = true)
    (table : (rows.all fun t => (List.range 2).all fun i => (List.range 2).all fun j =>
      (List.range 10).all fun l =>
      let x := t.1 + 10^k*i
      let y := t.2.1 + 10^k*j
      let z := t.2.2 + 10^k*l
      !pred k x y z || decide ((x,y,z) ∈ nextRows)) = true) :
    (p%10^(k+1),q%10^(k+1),r%10^(k+1)) ∈ nextRows := by
  have mem (x : ℕ) : (x / 10^k)%10 ∈ List.range 10 := List.mem_range.mpr (Nat.mod_lt _ (by decide))
  have t := List.all_eq_true.mp table _ old
  have u := List.all_eq_true.mp t _ (List.mem_range.mpr (show (p / 10^k)%10 < 2 from Nat.lt_succ_of_le (ap k)))
  have v := List.all_eq_true.mp u _ (List.mem_range.mpr (show (q / 10^k)%10 < 2 from Nat.lt_succ_of_le (aq k)))
  have w := List.all_eq_true.mp v _ (mem r)
  simp only [lift_digit, pass, Bool.not_true, Bool.false_or, decide_eq_true_eq] at w
  rwa [pow_succ']


-- Retain both possibilities for a short factor, including its exact
-- increment. Binary factors only need two choices at each new digit.
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private lemma table7 :
  let rev := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
    (fun h f n => n%10 * 10^h + f (n/10))
  let test := fun k x y z : ℕ =>
    let D := 10^k
    let a := rev (k+1) x
    let b := rev (k+1) y
    let c := rev (k+1) z
    let opt := fun v w : ℕ =>
      (w,w+1)::(if v < D ∧ 1 < v ∧ v ≠ 10001 ∧ w*10^(Nat.log 10 v) = v*D
        then [(w+D/10^(Nat.log 10 v),w+D/10^(Nat.log 10 v))] else [])
    let u := ((x+1)/2*((y+1)/2)*((z+1)/2))%(5*D)
    let w := rev (k+1) (x*y*z)
    decide (a*b*c < (w+1)*D^2 ∧ w*D^2 < (a+1)*(b+1)*(c+1)) &&
    ((opt x a).any fun X => (opt y b).any fun Y => (opt z c).any fun Z =>
      [u,u+5*D].any fun v =>
      let e := rev (k+1) v
      [1,10].any fun j =>
        decide (10*(X.1*Y.1*Z.1) < (e+1)*(8*D^2)*j ∧ e*(8*D^2)*j ≤ 10*(X.2*Y.2*Z.2)))
  ∀ p q r : ℕ, p%10 = 1 → q%10 = 1 → r%10 = 7 →
    (∀ i, p/10^i%10 ≤ 1) → (∀ i, q/10^i%10 ≤ 1) →
    (∀ k : ℕ, k ≤ 6 → test k (p%(10*10^k)) (q%(10*10^k)) (r%(10*10^k)) = true) →
    p%100000 = 1 ∧ q%100000 = 1 ∧ r%1000 = 997 := by
  intro rev test p q r ep eq er ap aq hk
  let t0 : List (ℕ × ℕ × ℕ) := [(1,1,7)]
  let t1 : List (ℕ × ℕ × ℕ) := [(1,1,17),(1,1,37),(1,1,57),(1,1,77),(1,1,97)]
  let t2 : List (ℕ × ℕ × ℕ) := [(1,1,17),(1,1,37),(1,1,177),(1,1,197),(1,1,217),
    (1,1,237),(1,1,377),(1,1,397),(1,1,417),(1,1,437),
    (1,1,577),(1,1,597),(1,1,617),(1,1,777),(1,1,797),
    (1,1,817),(1,1,977),(1,1,997),(1,101,77),(1,101,97),
    (1,101,117),(1,101,277),(101,1,77),(101,1,97),(101,1,117),
    (101,1,277)]
  let t3 : List (ℕ × ℕ × ℕ) := [(1,1,197),(1,1,397),(1,1,1237),(1,1,1797),(1,1,1997),
    (1,1,2197),(1,1,2397),(1,1,3237),(1,1,3797),(1,1,3997),
    (1,1,4197),(1,1,4397),(1,1,5237),(1,1,5797),(1,1,5997),
    (1,1,6197),(1,1,7037),(1,1,7237),(1,1,7797),(1,1,7997),
    (1,1,8197),(1,1,9037),(1,1,9237),(1,1,9797),(1,1,9997),
    (1,101,1277),(1,101,4117),(1,101,6117),(1,101,8117),(1,1001,237),
    (1,1001,797),(1,1001,997),(1,1001,1197),(1,1001,2037),(1,1001,2237),
    (1,1001,2597),(1,1001,2797),(1,1101,1117),(101,1,1277),(101,1,4117),
    (101,1,6117),(101,1,8117),(101,1001,1117),(1001,1,237),(1001,1,797),
    (1001,1,997),(1001,1,1197),(1001,1,2037),(1001,1,2237),(1001,1,2597),
    (1001,1,2797),(1001,101,1117),(1101,1,1117)]
  let t4 : List (ℕ × ℕ × ℕ) := [(1,1,1997),(1,1,3997),(1,1,12397),(1,1,17997),(1,1,19997),
    (1,1,21997),(1,1,23997),(1,1,32397),(1,1,37997),(1,1,39997),
    (1,1,41997),(1,1,43997),(1,1,50397),(1,1,52397),(1,1,57997),
    (1,1,59997),(1,1,61997),(1,1,70397),(1,1,72397),(1,1,77997),
    (1,1,79997),(1,1,81997),(1,1,90397),(1,1,92397),(1,1,97997),
    (1,1,99997),(1,1001,237),(1,1001,997),(1,1001,1197),(1,1001,20237),
    (1,1001,40237),(1,1001,60237),(1,10001,397),(1,10001,2397),(1,10001,7997),
    (1,10001,9997),(1,10001,11997),(1,10001,19237),(1,10001,20397),(1,10001,22397),
    (1,10001,25997),(1,10001,27997),(1001,1,237),(1001,1,997),(1001,1,1197),
    (1001,1,20237),(1001,1,40237),(1001,1,60237),(10001,1,397),(10001,1,2397),
    (10001,1,7997),(10001,1,9997),(10001,1,11997),(10001,1,19237),(10001,1,20397),
    (10001,1,22397),(10001,1,25997),(10001,1,27997)]
  let t5 : List (ℕ × ℕ × ℕ) := [(1,1,19997),(1,1,39997),(1,1,123997),(1,1,179997),(1,1,199997),
    (1,1,219997),(1,1,239997),(1,1,323997),(1,1,379997),(1,1,399997),
    (1,1,419997),(1,1,439997),(1,1,503997),(1,1,523997),(1,1,579997),
    (1,1,599997),(1,1,619997),(1,1,703997),(1,1,723997),(1,1,779997),
    (1,1,799997),(1,1,819997),(1,1,903997),(1,1,923997),(1,1,979997),
    (1,1,999997),(1,10001,9997),(1,10001,11997),(1,100001,3997),(1,100001,23997),
    (1,100001,79997),(1,100001,99997),(1,100001,119997),(1,100001,192397),(1,100001,203997),
    (1,100001,223997),(1,100001,259997),(1,100001,279997),(10001,1,9997),(10001,1,11997),
    (100001,1,3997),(100001,1,23997),(100001,1,79997),(100001,1,99997),(100001,1,119997),
    (100001,1,192397),(100001,1,203997),(100001,1,223997),(100001,1,259997),(100001,1,279997)]
  let t6 : List (ℕ × ℕ × ℕ) := [(1,1,199997),(1,1,399997),(1,1,1239997),(1,1,1799997),(1,1,1999997),
    (1,1,2199997),(1,1,2399997),(1,1,3239997),(1,1,3799997),(1,1,3999997),
    (1,1,4199997),(1,1,4399997),(1,1,5039997),(1,1,5239997),(1,1,5799997),
    (1,1,5999997),(1,1,6199997),(1,1,7039997),(1,1,7239997),(1,1,7799997),
    (1,1,7999997),(1,1,8199997),(1,1,9039997),(1,1,9239997),(1,1,9799997),
    (1,1,9999997),(1,100001,23997),(1,100001,99997),(1,100001,119997),(1,1000001,39997),
    (1,1000001,239997),(1,1000001,799997),(1,1000001,999997),(1,1000001,1199997),(1,1000001,1923997),
    (1,1000001,2039997),(1,1000001,2239997),(1,1000001,2599997),(1,1000001,2799997),(100001,1,23997),
    (100001,1,99997),(100001,1,119997),(1000001,1,39997),(1000001,1,239997),(1000001,1,799997),
    (1000001,1,999997),(1000001,1,1199997),(1000001,1,1923997),(1000001,1,2039997),(1000001,1,2239997),
    (1000001,1,2599997),(1000001,1,2799997)]
  have h0 : (p%10^1,q%10^1,r%10^1) ∈ t0 := by simp [t0,ep,eq,er]
  have h1 := next7 test 1 p q r ap aq t0 t1 h0 (hk 1 (by decide)) (by
    unfold test rev t0 t1
    decide +kernel)
  have h2 := next7 test 2 p q r ap aq t1 t2 h1 (hk 2 (by decide)) (by
    unfold test rev t1 t2
    decide +kernel)
  have h3 := next7 test 3 p q r ap aq t2 t3 h2 (hk 3 (by decide)) (by
    unfold test rev t2 t3
    decide +kernel)
  have h4 := next7 test 4 p q r ap aq t3 t4 h3 (hk 4 (by decide)) (by
    unfold test rev t3 t4
    decide +kernel)
  have h5 := next7 test 5 p q r ap aq t4 t5 h4 (hk 5 (by decide)) (by
    unfold test rev t4 t5
    decide +kernel)
  have h6 := next7 test 6 p q r ap aq t5 t6 h5 (hk 6 (by decide)) (by
    unfold test rev t5 t6
    decide +kernel)
  have tail : (t6.all fun t => decide (t.1%100000 = 1 ∧ t.2.1%100000 = 1 ∧
      t.2.2%1000 = 997)) = true := by unfold t6; decide +kernel
  have result := of_decide_eq_true (List.all_eq_true.mp tail _ h6)
  simpa only [Nat.mod_mod_of_dvd _ (by decide : 100000 ∣ 10^(6+1)),
    Nat.mod_mod_of_dvd _ (by decide : 1000 ∣ 10^(6+1))] using result

private lemma force7 {p q r m : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (op : Odd p) (oq : Odd q) (or' : Odd r) (hs : spec (p*q*r))
    (ep : p%10 = 1) (eq : q%10 = 1) (er : r%10 = 7)
    (pm : Pal m) (hm : 8*m = (p+1)*(q+1)*(r+1)) :
    p%100000 = 1 ∧ q%100000 = 1 ∧ r%1000 = 997 := by
  let rev := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
    (fun h f n => n%10 * 10^h + f (n/10))
  have ht := (op.mul oq).mul or'
  have ne := Nat.mul_ne_zero (Nat.mul_ne_zero hp.ne_zero hq.ne_zero) hr.ne_zero
  have pp : Pal p := hs.1 _ (Nat.mem_divisors.mpr ⟨(dvd_mul_right p q).trans (dvd_mul_right _ _),ne⟩)
  have pq : Pal q := hs.1 _ (Nat.mem_divisors.mpr ⟨(dvd_mul_left q p).trans (dvd_mul_right _ _),ne⟩)
  have pr : Pal r := hs.1 _ (Nat.mem_divisors.mpr ⟨dvd_mul_left _ _,ne⟩)
  have pt : Pal (p*q*r) := hs.1 _ (Nat.mem_divisors.mpr ⟨dvd_rfl,ne⟩)
  have hl : Nat.log 10 (p*q*r) = Nat.log 10 p + Nat.log 10 q + Nat.log 10 r := by
    rw [(product_window ne hs (dvd_refl _) (op.mul oq) or').2,
        (product_window ne hs (dvd_mul_right _ _) op oq).2]
  have ap := binary ht hs (x := p) (y := r)
    (by rw [mul_right_comm p q r]; exact dvd_mul_right _ _) (by omega)
  have aq := binary ht hs (x := q) (y := r) (by rw [mul_assoc]; exact dvd_mul_left _ _) (by omega)
  apply table7 p q r ep eq er ap aq
  exact fun k _ => necessary7 rev (fun _ => rfl) (fun _ _ => rfl)
    hp hq hr op oq or' pp pq pr pt pm hl hm k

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

private lemma mod_series {r m H : ℕ} (hh : ∃ a, 2*m + H = r+1+100*H*a)
    (er : r%10 = 7) (i : ℕ) (hi : 1 ≤ i) (hd : 10^i ∣ H) :
    let D := 10^i
    let C := 2*(m%D)/D
    C ≤ 1 ∧ 2*(m%D) = r%D + 1 + D*C := by
  let D := 10^i
  have hD : 0 < D := by unfold D; positivity
  have last : r%D%10 = 7 := (Nat.mod_mod_of_dvd _ (show 10 ∣ D from
    dvd_pow_self _ (by omega))).trans er
  have cap : r%D + 1 < D := by
    have ed : D%10 = 0 := Nat.dvd_iff_mod_eq_zero.mp (dvd_pow_self _ (by omega))
    have := Nat.mod_lt r hD
    omega
  obtain ⟨a,ha⟩ := hh
  obtain ⟨v,hv⟩ := hd
  change H = D*v at hv
  have e : 2*(m%D)%D = r%D+1 := by
    rw [Nat.mul_mod_mod]
    have hx := congrArg (· % D) ha
    rw [hv,show 100*(D*v)*a = D*(100*v*a) by ring,
      Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left] at hx
    rw [hx,← Nat.mod_add_mod, Nat.mod_eq_of_lt cap]
  refine ⟨?_,?_⟩
  · change 2*(m%D)/D ≤ 1
    apply Nat.lt_succ_iff.mp
    rw [Nat.div_lt_iff_lt_mul hD]
    have := Nat.mod_lt m hD
    omega
  · have p := Nat.mod_add_div (2*(m%D)) D
    rw [e] at p
    exact p.symm

private lemma series_step {m r i c d : ℕ}
    (hc : 2*(m%10^i) = r%10^i + 1 + 10^i*c)
    (hd : 2*(m%10^(i+1)) = r%10^(i+1) + 1 + 10^(i+1)*d) :
    2*(m/10^i%10) + c = r/10^i%10 + 10*d := by
  rw [lift_pow,lift_pow,pow_succ] at hd
  apply Nat.eq_of_mul_eq_mul_left (show 0 < 10^i by positivity)
  linarith only [hc,hd]

private lemma series_boundary {m r H c : ℕ} (hH : 0 < H)
    (hh : ∃ a, 2*m + H = r+1+100*H*a)
    (hc : 2*(m%H) = r%H + 1 + H*c) :
    (2*(m/H%10+10*(m/(H*10)%10))+c+1)%100 = r/H%100 := by
  obtain ⟨a,ha⟩ := hh
  have g : 2*(m/H)+c+1 = r/H + 100*a := by
    apply Nat.eq_of_mul_eq_mul_left hH
    linarith only [ha,hc,Nat.mod_add_div m H,Nat.mod_add_div r H]
  have t := lift_dec (m/H) 10 10
  rw [Nat.div_div_eq_div_mul, Nat.mul_comm (m/(H*10)%10)] at t
  rw [← t,show 10*10 = 100 by decide]
  omega

private lemma mean_series {p q r m H : ℕ}
    (hm : 8*m = (p+1)*(q+1)*(r+1)) (evenH : H%2 = 0)
    (ep : p%(100*H) = 1 + H) (eq : q%(100*H) = 1) (er : r%1000 = 997) :
    ∃ a, 2*m + H = r+1+100*H*a := by
  have hp := Nat.mod_add_div p (100*H)
  have hq := Nat.mod_add_div q (100*H)
  rw [ep] at hp
  rw [eq] at hq
  let a := p/(100*H)
  let b := q/(100*H)
  let c := (r+3)/1000
  let d := (r+1)/2
  let g := H/2
  have hc : r+3 = 1000*c := by unfold c; omega
  have hd : r+1 = 2*d := by unfold d; omega
  have hg : H = 2*g := by unfold g; omega
  refine ⟨5*c+(a+b)*d+g*b*d+25*H*a*b*(r+1), ?_⟩
  have he : 8*m = (1+H+100*H*a+1)*(1+100*H*b+1)*(r+1) := by
    rw [hm]; exact congrArg (fun z => z*(r+1))
      (congrArg₂ (· * ·) (congrArg (· + 1) hp.symm) (congrArg (· + 1) hq.symm))
  have ha := congrArg (fun z => 2*H*z) hc
  have hb := congrArg (fun z => (200*H*(a+b)+100*H^2*b)*z) hd
  have hf := congrArg (fun z => 200*H*b*d*z) hg
  linarith only [he,ha,hb,hf]

-- The possible normalized differences and carries when a digit is appended.
set_option maxHeartbeats 800000 in
private lemma next_state {z w : ℤ} {c d x y : ℕ}
    (st : (z = 1 ∧ c = 1) ∨ (z = -1 ∧ c = 0) ∨ (z = 5 ∧ c = 0) ∨
      (z = 4 ∧ c = 1) ∨ (z = -2 ∧ c = 1))
    (dx : x < 10) (dy : y < 10) (lo : -3 ≤ w) (hi : w ≤ 6)
    (step : w = 10*z+4*y-5*x) (add : 2*y+c = x+10*d) :
    (z = 1 ∧ x = 9 ∧ w = 1 ∧ d = 1) ∨ (z = 1 ∧ x = 3 ∧ w = -1 ∧ d = 0) ∨
    (z = 1 ∧ x = 1 ∧ w = 5 ∧ d = 0) ∨ (z = -1 ∧ x = 2 ∧ w = 4 ∧ d = 1) ∨
    (z = -1 ∧ x = 4 ∧ w = -2 ∧ d = 1) := by
  have dd : d = 0 ∨ d = 1 := by omega
  rcases dd with hd | hd <;> rcases st with h | h | h | h | h <;> omega

private lemma top_state {z w : ℤ} {c d y : ℕ}
    (st : (z = 1 ∧ c = 1) ∨ (z = -1 ∧ c = 0) ∨ (z = 5 ∧ c = 0) ∨
      (z = 4 ∧ c = 1) ∨ (z = -2 ∧ c = 1))
    (dy : y < 10) (lo : 2 ≤ w) (hi : w ≤ 15)
    (step : w = 10*z+4*y-5*7) (add : 2*y+c = 7+10*d) :
    w = 7 ∧ d = 1 := by
  rcases st with h | h | h | h | h <;> omega

set_option maxHeartbeats 1500000 in
private lemma boundary_state {z w f : ℤ} {c d x y u v a : ℕ}
    (st : (z = 1 ∧ c = 1) ∨ (z = -1 ∧ c = 0) ∨ (z = 5 ∧ c = 0) ∨
      (z = 4 ∧ c = 1) ∨ (z = -2 ∧ c = 1))
    (dx : x < 10) (dy : y < 10) (lo : 0 ≤ w) (hi : w ≤ 14)
    (step : w = 10*z+4*y-5*x) (add : 2*y+c = x+10*d)
    (hu : u ≤ 2) (hv : v < 10) (ha : a < 10)
    (ff : f = 100*w+40*v-50*u+4*a) (av : (2*(v+10*a)+d+1)%100 = u)
    (range : (700 < 2*f+8 ∧ 2*f-10 < 851) ∨ (1400 < 2*f+8 ∧ 2*f-10 < 1641)) :
    z = -1 ∧ x = 2 ∧ u = 0 ∧ 1000 < 2*f := by
  have dd : d = 0 ∨ d = 1 := by omega
  have vv : (d = 0 ∧ u = 1 ∧ v = 0) ∨ (d = 1 ∧ u = 2 ∧ v = 0) ∨
      (d = 1 ∧ u = 0 ∧ v = 9) := by
    have b : (2*v+d+1)%10 = u := by omega
    rcases dd with hd | hd <;> omega
  have ww : (w = 5 ∧ d = 0) ∨ (w = 11 ∧ d = 0) ∨
      (w = 13 ∧ d = 1) ∨ (w = 7 ∧ d = 1) ∨ (w = 1 ∧ d = 1) ∨ (w = 10 ∧ d = 1) ∨
      (w = 4 ∧ d = 1 ∧ z = -1 ∧ x = 2) := by
    clear ff av range vv
    rcases dd with hd | hd <;> rcases st with h | h | h | h | h <;> omega
  clear step add st dd av
  rcases vv with h | h | h <;> omega

-- T = PQ R is the leading place of pqr, and Δ = 8m - PQ r.
-- The two palindromes squeeze the same Δ between bounds from their low digits.
private lemma diff_window (rev : ℕ → ℕ → ℕ) (z : ∀ n, rev 0 n = 0)
    (s : ∀ h n, rev (h+1) n = n%10*10^h + rev h (n/10))
    {m r A T Δ : ℕ} (pm : Pal m) (pr : Pal r) (nm : m ≠ 0) (nr : r ≠ 0)
    (pa : 0 < A) (tm : T = 10*10^(Nat.log 10 m)) (tr : T = A*10^(Nat.log 10 r))
    (delt : 8*m = A*r + Δ) (i : ℕ) (hi : 1 ≤ i)
    (l u : ℕ) (lo : l*T ≤ Δ*10^i) (up : Δ*10^i ≤ u*T) :
    let Z : ℤ := 4*(rev i m : ℤ)-5*(rev i r : ℤ)
    (l:ℤ) < 2*Z+8 ∧ 2*Z-10 < (u:ℤ) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  dsimp only
  simp only [Nat.succ_eq_add_one] at lo up ⊢
  obtain ⟨a,b⟩ := high_window rev z s nm pm rfl n
  obtain ⟨c,d⟩ := high_window rev z s nr pr rfl n
  let X := rev (n+1) m
  let Y := rev (n+1) r
  have hl : X*T ≤ m*10^(n+1) := by rw [tm,pow_succ]; unfold X; linarith only [a]
  have hu : m*10^(n+1) < (X+1)*T := by rw [tm,pow_succ]; unfold X; linarith only [b]
  have rl : 10*Y*T ≤ A*r*10^(n+1) := by
    rw [tr,pow_succ]; unfold Y; linarith only [Nat.mul_le_mul_left A c]
  have ru : A*r*10^(n+1) < 10*(Y+1)*T := by
    rw [tr,pow_succ]; unfold Y; linarith only [Nat.mul_lt_mul_of_pos_left d pa]
  have e := congrArg (· * 10^(n+1)) delt
  have ll : l + 10*Y < 8*(X+1) := by
    apply Nat.lt_of_mul_lt_mul_right (a := T)
    linarith only [rl,hu,lo,e]
  have uu : 8*X < u + 10*(Y+1) := by
    apply Nat.lt_of_mul_lt_mul_right (a := T)
    linarith only [hl,ru,up,e]
  unfold X Y at *
  omega

-- Only two states can have successors. Retain the precise low digits in those states.
set_option maxHeartbeats 600000 in
private lemma states_ind (Z : ℕ → ℤ) (C : ℕ → ℕ)
    {m r : ℕ} (init : Z 1 = 1 ∧ C 1 = 1) (er : r%10 = 7)
    (step : ∀ i, Z (i+1) = 10*Z i+4*(m/10^i%10:ℕ)-5*(r/10^i%10:ℕ))
    {i : ℕ} (hi : 1 ≤ i)
    (eq : ∀ n, 1 ≤ n → n ≤ i → 2*(m%10^n) = r%10^n + 1 + 10^n*C n)
    (bd : ∀ n, 1 ≤ n → n ≤ i → -3 ≤ Z n ∧ Z n ≤ 6) :
    ((Z i = 1 ∧ C i = 1) ∨ (Z i = -1 ∧ C i = 0) ∨ (Z i = 5 ∧ C i = 0) ∨
      (Z i = 4 ∧ C i = 1) ∨ (Z i = -2 ∧ C i = 1)) ∧
    (Z i = 1 → r%10^i+3 = 10^i) ∧
    (Z i = -1 → 5*(r%10^i+3) = 2*10^i) := by
  induction i,hi using Nat.le_induction with
  | base =>
    rw [init.1,init.2,pow_one,er]
    decide
  | succ i hi ih =>
    obtain ⟨st,u,v⟩ := ih (fun n h k => eq n h (by omega)) (fun n h k => bd n h (by omega))
    obtain ⟨lo,up⟩ := bd (i+1) (by omega) le_rfl
    have e := series_step (eq i hi (by omega)) (eq (i+1) (by omega) le_rfl)
    have s := next_state st (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) lo up (step i) e
    rw [lift_pow,pow_succ]
    rcases s with ⟨az,ax,bz,bc⟩ | ⟨az,ax,bz,bc⟩ | ⟨az,ax,bz,bc⟩ | ⟨az,ax,bz,bc⟩ | ⟨az,ax,bz,bc⟩ <;>
      rw [ax,bz,bc] <;> omega

private lemma prior_bd {A N T c j n : ℕ} (tr : T = A*10^c) (bn : 10*N*10^j ≤ 164*T)
    (hn : n < j) (hc : n ≤ c) : (A+N)*10^n ≤ 4*T := by
  have x := Nat.mul_le_mul_left (10*N)
    (Nat.pow_le_pow_right (by decide : 0 < 10) (show n+1 ≤ j by omega))
  rw [pow_succ] at x
  have y := Nat.mul_le_mul_left A (Nat.pow_le_pow_right (by decide : 0 < 10) hc)
  linarith only [x,y,tr,bn, Nat.zero_le T]

-- A shorter r must end with a 7 in state (7,1). The very next digit is impossible.
set_option maxHeartbeats 700000 in
private lemma no_short_r (Z : ℕ → ℤ) (C : ℕ → ℕ) {m r A N T c j : ℕ}
    (eq : ∀ i, 1 ≤ i → i ≤ j → 2*(m%10^i) = r%10^i + 1 + 10^i*C i)
    (hh : ∃ a, 2*m + 10^j = r+1+100*10^j*a)
    (step : ∀ i, Z (i+1) = 10*Z i+4*(m/10^i%10:ℕ)-5*(r/10^i%10:ℕ))
    (st : ∀ i, 1 ≤ i → i < j → i ≤ c → ((Z i = 1 ∧ C i = 1) ∨ (Z i = -1 ∧ C i = 0) ∨ (Z i = 5 ∧ C i = 0) ∨
      (Z i = 4 ∧ C i = 1) ∨ (Z i = -2 ∧ C i = 1)) ∧
      (Z i = 1 → r%10^i+3 = 10^i) ∧ (Z i = -1 → 5*(r%10^i+3) = 2*10^i))
    (win : ∀ i, 1 ≤ i → ∀ l u : ℕ, l*T ≤ (A+N)*10^i → (A+N)*10^i ≤ u*T →
      (l:ℤ) < 2*Z i+8 ∧ 2*Z i-10 < (u:ℤ))
    (tr : T = A*10^c) (bn : 10*N*10^j ≤ 164*T)
    (edge : c+1 = j → 10*N*10^j ≤ 85*T)
    (hc : 1 ≤ c) (cj : c < j) (top : r/10^c = 7) : False := by
  have v := (st c hc cj le_rfl).1
  have nc : N*10^(c+1) ≤ 12*T := by
    by_cases e : c+1 = j
    · rw [e]; linarith only [edge e,Nat.zero_le T]
    · have le := Nat.mul_le_mul_left (10*N)
        (Nat.pow_le_pow_right (by decide : 0 < 10) (show c+1+1 ≤ j by omega))
      rw [pow_succ] at le
      linarith only [le,bn,Nat.zero_le T]
  have tc : A*10^(c+1) = 10*T := by rw [tr,pow_succ]; ring
  have b := win (c+1) (by omega) 10 22
    (by rw [Nat.add_mul,tc]; omega) (by rw [Nat.add_mul,tc]; omega)
  have e := series_step (eq c hc cj.le) (eq (c+1) (by omega) cj)
  have k := step c
  rw [top,show 7%10 = 7 by decide] at e k
  obtain ⟨zz,cc⟩ := top_state v (Nat.mod_lt _ (by decide)) (by omega) (by omega) k e
  have out : r/10^(c+1) = 0 := by rw [pow_succ,← Nat.div_div_eq_div_mul,top]
  by_cases a : c+1 = j
  · subst j
    have rr := series_boundary (by positivity) hh (eq (c+1) (by omega) le_rfl)
    rw [out,cc] at rr
    have first : m/10^(c+1)%10 = 9 := by omega
    have s := step (c+1)
    rw [out,first,zz] at s
    have b' := win (c+1+1) (by omega) 0 185
      (by simp) (by
        rw [pow_succ,Nat.add_mul,← Nat.mul_assoc,← Nat.mul_assoc,tc]
        linarith only [edge rfl])
    omega
  · have e' := series_step (eq (c+1) (by omega) cj) (eq (c+1+1) (by omega) (by omega))
    rw [out,cc] at e'
    omega

-- If r extends beyond j, the first exceptional digit of p must be its leading one.
set_option maxHeartbeats 1100000 in
private lemma force_terminal (Z : ℕ → ℤ) (C : ℕ → ℕ) {m r A N T c j : ℕ}
    (eq : ∀ i, 1 ≤ i → i ≤ j → 2*(m%10^i) = r%10^i + 1 + 10^i*C i)
    (hh : ∃ a, 2*m + 10^j = r+1+100*10^j*a)
    (step : ∀ i, Z (i+1) = 10*Z i+4*(m/10^i%10:ℕ)-5*(r/10^i%10:ℕ))
    (st : ∀ i, 1 ≤ i → i < j → i ≤ c → ((Z i = 1 ∧ C i = 1) ∨ (Z i = -1 ∧ C i = 0) ∨ (Z i = 5 ∧ C i = 0) ∨
      (Z i = 4 ∧ C i = 1) ∨ (Z i = -2 ∧ C i = 1)) ∧
      (Z i = 1 → r%10^i+3 = 10^i) ∧ (Z i = -1 → 5*(r%10^i+3) = 2*10^i))
    (win : ∀ i, 1 ≤ i → ∀ l u : ℕ, l*T ≤ (A+N)*10^i → (A+N)*10^i ≤ u*T →
      (l:ℤ) < 2*Z i+8 ∧ 2*Z i-10 < (u:ℤ))
    (tr : T = A*10^c) (bn : 10*N*10^j ≤ 164*T)
    {a : ℕ} (hj : 5 ≤ j) (jc : j+2 ≤ c)
    (hcase : (a = j ∧ 14*T ≤ N*10^j) ∨ (j < a ∧ 10*N*10^j ≤ 85*T))
    (low : 7*T ≤ N*10^j) (u : r/10^j%10 ≤ 2) (u' : r/10^(j+1)%10 = 0) :
    a = j ∧ 100*(r%10^j+3) = 24*10^j ∧ r/10^j%10 = 0 := by
  have a2 := Nat.mul_le_mul_left A (Nat.pow_le_pow_right (by decide : 0 < 10) jc)
  rw [pow_succ,pow_succ] at a2
  rw [← tr] at a2
  have hjz := win j (by omega) 7 18
    (by linarith only [low,Nat.zero_le (A*10^j)]) (by linarith only [a2,bn,Nat.zero_le T])
  have k : 0 ≤ Z j ∧ Z j ≤ 14 := by omega
  have b : (700 < 2*Z (j+2)+8 ∧ 2*Z (j+2)-10 < 851) ∨
      (1400 < 2*Z (j+2)+8 ∧ 2*Z (j+2)-10 < 1641) := by
    rcases hcase with h | h
    · right
      exact win (j+2) (by omega) 1400 1641
        (by rw [pow_succ,pow_succ]; linarith only [h.2,Nat.zero_le (A*10^j)])
        (by rw [pow_succ,pow_succ]; linarith only [a2,bn])
    · left
      exact win (j+2) (by omega) 700 851
        (by rw [pow_succ,pow_succ]; linarith only [low,Nat.zero_le (A*10^j)])
        (by rw [pow_succ,pow_succ]; linarith only [a2,h.2])
  have endeq := series_boundary (by positivity) hh (eq j (by omega) le_rfl)
  have dr : r / 10^j%100 = r / 10^j%10 := by
    have d := lift_dec (r/10^j) 10 10
    rw [Nat.div_div_eq_div_mul, ← pow_succ, u', zero_mul, add_zero] at d
    exact d
  rw [dr, ← pow_succ] at endeq
  have ff : Z (j+2) = 100*Z j+40*(m/10^j%10 : ℕ)-50*(r/10^j%10 : ℕ)+4*(m/10^(j+1)%10 : ℕ) := by
    rw [step (j+1),step j,u']
    push_cast; ring
  obtain ⟨i,hi⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  obtain ⟨v,_,rem⟩ := st i (by omega) (by omega) (by omega)
  have k' := step i
  have e' := series_step (eq i (by omega) (by omega)) (eq (i+1) (by omega) (by omega))
  change j = i+1 at hi
  rw [← hi] at k' e'
  obtain ⟨z,x,zz,hf⟩ := boundary_state v (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
    k.1 k.2 k' e' u (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) ff endeq b
  refine ⟨?_,?_,zz⟩
  · rcases hcase with h | h
    · exact h.1
    · have t := win (j+2) (by omega) 0 851 (by simp)
        (by rw [pow_succ,pow_succ]; linarith only [a2,h.2])
      omega
  · rw [hi,lift_pow,x,pow_succ]
    have := rem z
    omega

set_option maxHeartbeats 850000 in
private lemma first_forced {m r A N T a j : ℕ} (pm : Pal m) (pr : Pal r)
    (nm : m ≠ 0) (nr : r ≠ 0) (pa : 0 < A) (em : m%10 = 9) (er : r%10 = 7)
    (tm : T = 10*10^(Nat.log 10 m)) (tr : T = A*10^(Nat.log 10 r))
    (delt : 8*m = A*r + (A+N))
    (hh : ∃ b, 2*m + 10^j = r+1+100*10^j*b)
    (bn : 10*N*10^j ≤ 164*T) (low : 7*T ≤ N*10^j)
    (hcase : (a = j ∧ 14*T ≤ N*10^j) ∨ (j < a ∧ 10*N*10^j ≤ 85*T))
    (hj : 5 ≤ j) (hc : 1 ≤ Nat.log 10 r) (ca : Nat.log 10 r + 1 ≠ a)
    (u : r/10^j%10 ≤ 2) (u' : r/10^(j+1)%10 = 0) :
    a = j ∧ 100*(r%10^j+3) = 24*10^j ∧ r/10^j%10 = 0 := by
  let rev := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
    (fun h f n => n%10 * 10^h + f (n/10))
  have rz : ∀ n, rev 0 n = 0 := fun _ => rfl
  have rs : ∀ h n, rev (h+1) n = n%10*10^h + rev h (n/10) := fun _ _ => rfl
  let c := Nat.log 10 r
  let Z : ℕ → ℤ := fun i => 4*(Int.ofNat (rev i m))-5*(Int.ofNat (rev i r))
  let C : ℕ → ℕ := fun i => 2*(m%10^i)/10^i
  have step (i : ℕ) : Z (i+1) = 10*Z i+4*(m/10^i%10:ℕ)-5*(r/10^i%10:ℕ) := by
    unfold Z
    rw [rev_step rev rz rs,rev_step rev rz rs i r]
    simp only [Int.ofNat_eq_natCast,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]; ring
  have init : Z 1 = 1 ∧ C 1 = 1 := by
    simp [Z,C,rs,rz,em,er]
  have eq (n : ℕ) (h : 1 ≤ n) (k : n ≤ j) : 2*(m%10^n) = r%10^n + 1 + 10^n*C n :=
    (mod_series hh er n h (Nat.pow_dvd_pow _ k)).2
  have win : ∀ i, 1 ≤ i → ∀ l u : ℕ, l*T ≤ (A+N)*10^i → (A+N)*10^i ≤ u*T →
      (l:ℤ) < 2*Z i+8 ∧ 2*Z i-10 < (u:ℤ) :=
    diff_window rev rz rs pm pr nm nr pa tm tr delt
  have st (i : ℕ) (hi : 1 ≤ i) (ij : i < j) (ic : i ≤ c) :
      ((Z i = 1 ∧ C i = 1) ∨ (Z i = -1 ∧ C i = 0) ∨ (Z i = 5 ∧ C i = 0) ∨
      (Z i = 4 ∧ C i = 1) ∨ (Z i = -2 ∧ C i = 1)) ∧
      (Z i = 1 → r%10^i+3 = 10^i) ∧ (Z i = -1 → 5*(r%10^i+3) = 2*10^i) := by
    apply states_ind Z C init er step hi (fun n hn _ => eq n hn (by omega))
    intro n hn ni
    have b := win n hn 0 4 (by simp) (prior_bd tr bn (by omega) (ni.trans ic))
    omega
  have top : r/10^c = 7 := by
    have h := pal_at_log nr pr
    rw [er] at h
    exact Nat.div_eq_of_lt_le h.2.1 h.2.2
  by_cases cj : c < j
  · exfalso
    apply no_short_r Z C eq hh step st win tr bn _ hc cj top
    intro he
    rcases hcase with h | h
    · exact (ca (he.trans h.1.symm)).elim
    · exact h.2
  have jc : j+2 ≤ c := by
    by_contra h
    rcases (show c = j ∨ c = j+1 by omega) with he | he
    · rw [he] at top; omega
    · rw [he] at top; omega
  exact force_terminal Z C eq hh step st win tr bn hj jc hcase low u u'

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

private lemma binary_head {x k : ℕ} (nx : x ≠ 0) (px : Pal x) (hk : 1 ≤ k)
    (tail : x%10^k = 1) (fit : k+1 ≤ Nat.log 10 x)
    (bit : ∀ i, x/10^i%10 ≤ 1) :
    10*(x+1)*10^k ≤ (10*10^k+12)*10^(Nat.log 10 x) := by
  let rev := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
    (fun h f n => n%10 * 10^h + f (n/10))
  have rz : ∀ n, rev 0 n = 0 := fun _ => rfl
  have rs : ∀ h n, rev (h+1) n = n%10*10^h + rev h (n/10) := fun _ _ => rfl
  have h := inc_window fit (high_window rev rz rs nx px rfl (k+1)).2
  rw [rev_step rev rz rs,from_one rev rz rs hk tail] at h
  have b := Nat.mul_le_mul_right (10^(Nat.log 10 x))
    (show 10*(10^k+x/10^k%10)+x/10^(k+1)%10+1 ≤ 10*10^k+12 by
      have := bit k
      have := bit (k+1)
      omega)
  rw [pow_succ] at h b
  linarith only [h,b]

private lemma near_one {x k : ℕ} (nx : x ≠ 0) (px : Pal x) (hk : 1 ≤ k)
    (tail : x%10^k = 1) (gap : x/10^(k+1)%10 = 0)
    (fit : k+2 ≤ Nat.log 10 x) (bit : ∀ i, x/10^i%10 ≤ 1) :
    (10^k+x/10^k%10)*10^(Nat.log 10 x) ≤ (x+1)*10^k ∧
    100*(x+1)*10^k ≤ (100*(10^k+x/10^k%10)+2)*10^(Nat.log 10 x) := by
  let rev := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
    (fun h f n => n%10 * 10^h + f (n/10))
  have rz : ∀ n, rev 0 n = 0 := fun _ => rfl
  have rs : ∀ h n, rev (h+1) n = n%10*10^h + rev h (n/10) := fun _ _ => rfl
  have h := inc_window fit (high_window rev rz rs nx px rfl (k+2)).2
  have l := (high_window rev rz rs nx px rfl k).1
  rw [rev_step rev rz rs,rev_step rev rz rs (k+1),from_one rev rz rs hk tail,gap] at h
  rw [from_one rev rz rs hk tail] at l
  have b := Nat.mul_le_mul_right (10^(Nat.log 10 x)) (bit (k+2))
  rw [pow_succ,pow_succ] at h b
  exact ⟨l.trans (Nat.mul_le_mul_right _ (Nat.le_succ _)),by linarith only [h,b]⟩

-- With A = PQ and (p+1)(q+1) = A+X we have 1 ≤ XH/A ≤ 1.05
-- unless p ends here, in which case the interval is [2,2.03].
private lemma extra_product {p q P Q H X : ℕ} (big : 100000 ≤ H)
    (eq : (p+1)*(q+1) = P*Q + X)
    (ql : Q ≤ q+1) (qu : 100*(q+1)*H ≤ (100*H+2)*Q)
    (pl : (H+1)*P ≤ (p+1)*H) (pu : 100*(p+1)*H ≤ (100*H+200)*P) :
    P*Q ≤ X*H ∧ 100*X*H ≤ 203*(P*Q) ∧
    ((H+2)*P ≤ (p+1)*H → 2*(P*Q) ≤ X*H) ∧
    (100*(p+1)*H ≤ (100*H+102)*P → 100*X*H ≤ 105*(P*Q)) := by
  have ge := Nat.mul_le_mul_right (P*Q) big
  have nn := Nat.zero_le (P*Q)
  have e := congrArg (· * H) eq
  have ee := congrArg (fun y => y*H*H) eq
  refine ⟨?_,?_,?_,?_⟩
  · linarith only [Nat.mul_le_mul pl ql,e]
  · apply Nat.le_of_mul_le_mul_right _ (show 0 < H by omega)
    linarith only [Nat.mul_le_mul pu qu,ee,ge,nn]
  · intro term
    linarith only [Nat.mul_le_mul term ql,e]
  · intro small
    apply Nat.le_of_mul_le_mul_right _ (show 0 < H by omega)
    linarith only [Nat.mul_le_mul small qu,ee,ge,nn]

private lemma abnormal {p q r m a j : ℕ}
    (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0) (pm : Pal m)
    (ep : p%10 = 1) (eq : q%10 = 1) (er : r%10 = 7)
    (pp : Pal p) (pq : Pal q) (pr : Pal r) (hm : 8*m = (p+1)*(q+1)*(r+1))
    (em : m%10 = 9) (ha : Nat.log 10 p = a) (haj : j ≤ a) (hj : 5 ≤ j) :
    10^a*10^(Nat.log 10 q)*10^(Nat.log 10 r) = 10*10^(Nat.log 10 m) := by
  have x := pal_at_log hp pp
  have y := pal_at_log hq pq
  have z := pal_at_log hr pr
  rw [ep,ha] at x
  rw [eq] at y
  rw [er] at z
  let b := Nat.log 10 q
  let c := Nat.log 10 r
  let k := a+b+c
  have t : 10^k = 10^a*10^b*10^c := by unfold k; rw [pow_add,pow_add]
  have lo : 7*10^k ≤ 8*m := by
    rw [hm,t]
    have hh := Nat.mul_le_mul (Nat.mul_le_mul
      (x.2.1.trans (Nat.le_succ _)) (y.2.1.trans (Nat.le_succ _))) (z.2.1.trans (Nat.le_succ _))
    unfold b c
    linarith only [hh]
  have hi : 8*m ≤ 32*10^k := by
    rw [hm,t]
    have hh := Nat.mul_le_mul (Nat.mul_le_mul x.2.2 y.2.2) z.2.2
    unfold b c
    linarith only [hh]
  have lt : m < 10^k := by
    by_contra! le
    have w := pal_window pm le (by omega)
    rw [em] at w
    have pos : 0 < 10^k := by positivity
    omega
  change 10^a*10^b*10^c = _
  rw [← t]
  obtain ⟨i,he⟩ : ∃ i, k = i+1 := ⟨k-1,by unfold k; omega⟩
  rw [he,pow_succ'] at lo
  have h : Nat.log 10 m = i := Nat.log_eq_of_pow_le_of_lt_pow
    (by omega) (by rwa [← he])
  rw [h,he,pow_succ']

private lemma tail_fit {x j : ℕ} (h : x.Prime) (px : Pal x) (u : x%10 = 1)
    (e : x%10^j = 1) (g : x/10^(j+1)%10 = 0) :
    (Nat.log 10 x = j ∧ x = 10^j+1 ∧ x/10^j%10 = 1) ∨ j+2 ≤ Nat.log 10 x := by
  have cap : j ≤ Nat.log 10 x := Nat.le_log_of_pow_le (by decide) (by
    by_contra! b
    exact h.ne_one ((Nat.mod_eq_of_lt b).symm.trans e))
  have w := pal_at_log h.ne_zero px
  rw [u] at w
  have d := Nat.div_eq_of_lt_le w.2.1 w.2.2
  rcases (show Nat.log 10 x = j ∨ Nat.log 10 x = j+1 ∨ j+2 ≤ Nat.log 10 x by omega) with l | l | l
  · rw [l] at d
    have a := Nat.mod_add_div x (10^j)
    rw [e,d] at a
    left; exact ⟨l,by omega,by rw [d]⟩
  · rw [l] at d
    omega
  · exact .inr l

private lemma pre_est {p q j : ℕ} (hp : p.Prime) (hq : q.Prime)
    (pp : Pal p) (pq : Pal q) (ep : p%10 = 1) (eq : q%10 = 1)
    (bp : ∀ i, p/10^i%10 ≤ 1) (bq : ∀ i, q/10^i%10 ≤ 1)
    (hj : 5 ≤ j) (jp : p%10^j = 1) (jq : q%10^j = 1)
    (ip : p/10^j%10 = 1) (iq : q/10^j%10 = 0)
    (gp : p/10^(j+1)%10 = 0) (gq : q/10^(j+1)%10 = 0) :
    let P := 10^(Nat.log 10 p)
    let Q := 10^(Nat.log 10 q)
    let H := 10^j
    j ≤ Nat.log 10 p ∧ (Nat.log 10 p = j → p = H+1) ∧
    ∃ X : ℕ, (p+1)*(q+1) = P*Q+X ∧ P*Q ≤ X*H ∧ 100*X*H ≤ 203*(P*Q) ∧
      ((Nat.log 10 p = j ∧ 2*(P*Q) ≤ X*H) ∨
       (j < Nat.log 10 p ∧ 100*X*H ≤ 105*(P*Q))) := by
  let P := 10^(Nat.log 10 p)
  let Q := 10^(Nat.log 10 q)
  let H := 10^j
  have big : 100000 ≤ H := Nat.pow_le_pow_right (by decide : 0 < 10) hj
  have f := tail_fit hp pp ep jp gp
  have f' : j+2 ≤ Nat.log 10 q := by
    rcases tail_fit hq pq eq jq gq with h | h <;> omega
  refine ⟨by omega,by intro he; change p = H+1; unfold H; omega,?_⟩
  have lp : P ≤ p+1 := (Nat.pow_log_le_self _ hp.ne_zero).trans (Nat.le_succ _)
  have lq : Q ≤ q+1 := (Nat.pow_log_le_self _ hq.ne_zero).trans (Nat.le_succ _)
  obtain ⟨X,he⟩ := Nat.exists_eq_add_of_le (Nat.mul_le_mul lp lq)
  refine ⟨X,he,?_⟩
  have qu := (near_one hq.ne_zero pq (by omega) jq gq f' bq).2
  rw [iq,add_zero] at qu
  rcases f with ⟨ha,hv,_⟩ | hf
  · have ph : P = H := by unfold P H; rw [ha]
    change p = H+1 at hv
    have pl : (H+2)*P = (p+1)*H := by rw [ph,hv]
    have test := extra_product big he lq qu
      (by rw [← pl]; exact Nat.mul_le_mul_right P (by omega))
      (by rw [ph,hv]; exact le_of_eq (by ring))
    exact ⟨test.1,test.2.1,Or.inl ⟨ha,test.2.2.1 pl.le⟩⟩
  · obtain ⟨pl,pu⟩ := near_one hp.ne_zero pp (by omega) jp gp hf bp
    rw [ip] at pl pu
    have u : 100*(p+1)*H ≤ (100*H+102)*P := by
      convert pu using 1
      unfold P H
      ring
    have test := extra_product big he lq qu pl
      (u.trans (Nat.mul_le_mul_right P (by omega)))
    exact ⟨test.1,test.2.1,Or.inr ⟨by omega,test.2.2.2 u⟩⟩

set_option maxHeartbeats 850000 in
private lemma stage_one {p q r m j : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (pp : Pal p) (pq : Pal q) (pr : Pal r) (pm : Pal m)
    (ep : p%10 = 1) (eq : q%10 = 1) (er : r%1000 = 997)
    (hm : 8*m = (p+1)*(q+1)*(r+1))
    (bp : ∀ i, p/10^i%10 ≤ 1) (bq : ∀ i, q/10^i%10 ≤ 1)
    (hj : 5 ≤ j) (jp : p%10^j = 1) (jq : q%10^j = 1)
    (ip : p/10^j%10 = 1) (iq : q/10^j%10 = 0)
    (gp : p/10^(j+1)%10 = 0) (gq : q/10^(j+1)%10 = 0)
    (u : r/10^j%10 ≤ 2) (u' : r/10^(j+1)%10 = 0) :
    p = 10^j+1 ∧ 100*(r%10^j+3) = 24*10^j ∧ r/10^j%10 = 0 ∧
    10^j*10^(Nat.log 10 q)*10^(Nat.log 10 r) = 10*10^(Nat.log 10 m) := by
  let a := Nat.log 10 p
  let A := 10^a*10^(Nat.log 10 q)
  let R := 10^(Nat.log 10 r)
  let T := A*R
  have dn : 100 ∣ 10^j := Nat.pow_dvd_pow 10 (show 2 ≤ j by omega)
  have d := Nat.dvd_iff_mod_eq_zero.mp dn
  have ep2 : p%(100*10^j) = 1 + 10^j := by
    rw [show 100*10^j = 10^(j+1+1) by rw [pow_succ,pow_succ]; ring,
        lift_pow,gp,zero_mul,add_zero,lift_pow,ip,jp,one_mul]
  have eq2 : q%(100*10^j) = 1 := by
    rw [show 100*10^j = 10^(j+1+1) by rw [pow_succ,pow_succ]; ring,
        lift_pow,gq,zero_mul,add_zero,lift_pow,iq,jq,zero_mul,add_zero]
  have hh := mean_series hm (by omega) ep2 eq2 er
  have em : m%10 = 9 := by
    obtain ⟨v,hv⟩ := hh
    rw [Nat.mul_assoc 100] at hv
    omega
  have er' : r%10 = 7 := by omega
  obtain ⟨ja,e,X,hx,xl,xu,xc⟩ := pre_est hp hq pp pq ep eq bp bq hj jp jq ip iq gp gq
  have tm : T = 10*10^(Nat.log 10 m) :=
    abnormal hp.ne_zero hq.ne_zero hr.ne_zero pm ep eq er' pp pq pr hm em rfl ja hj
  let N := X*(r+1)
  have delt : 8*m = A*r + (A+N) := by
    rw [hm,hx]
    change (A+X)*(r+1) = A*r+(A+X*(r+1))
    ring
  have w := pal_at_log hr.ne_zero pr
  rw [er'] at w
  have wl : 7*R ≤ r+1 := w.2.1.trans (Nat.le_succ _)
  have wu : r+1 ≤ 8*R := w.2.2
  change A ≤ X*10^j at xl
  change 100*X*10^j ≤ 203*A at xu
  have low : 7*T ≤ N*10^j := by unfold T N; linarith only [Nat.mul_le_mul xl wl]
  have bn : 10*N*10^j ≤ 164*T := by
    unfold N T
    linarith only [Nat.mul_le_mul xu wu,Nat.zero_le (A*R)]
  have cases' : (a = j ∧ 14*T ≤ N*10^j) ∨ (j < a ∧ 10*N*10^j ≤ 85*T) := by
    rcases xc with ⟨l,h⟩ | ⟨l,h⟩
    · change 2*A ≤ X*10^j at h
      left; refine ⟨l,?_⟩; unfold T N; linarith only [Nat.mul_le_mul h wl]
    · change 100*X*10^j ≤ 105*A at h
      right; refine ⟨l,?_⟩; unfold T N
      linarith only [Nat.mul_le_mul h wu,Nat.zero_le (A*R)]
  have ca : Nat.log 10 r + 1 ≠ a := by
    have ea := prime_log_even hp (by
      intro h; rw [h,Nat.mod_eq_of_lt (show 11 < 10^j from
        lt_of_lt_of_le (by decide : 11 < 10^5) (Nat.pow_le_pow_right (by decide) hj))] at jp
      omega) pp
    have ec := prime_log_even hr (by omega) pr
    rw [Nat.even_iff] at ea ec
    unfold a
    omega
  have hc : 1 ≤ Nat.log 10 r := Nat.le_log_of_pow_le (by decide) (by rw [pow_one]; omega)
  obtain ⟨aj,v,z⟩ := first_forced pm pr (by omega) hr.ne_zero
    (show 0 < A by unfold A; positivity) em er' tm rfl delt hh bn low cases' hj hc ca u u'
  exact ⟨e aj,v,z,aj ▸ (show 10^a*10^(Nat.log 10 q)*10^(Nat.log 10 r) = _ from tm)⟩

-- In the terminal state write j = k+2, B = 10^k. Since r ends in
-- 24B-3, the digits 1,...,k-1 are all 9, then 3,2.
private lemma tail_three {r k : ℕ} (dv : 10^k ∣ r+3) {i : ℕ} (hi : 1 ≤ i) (ik : i ≤ k) :
    r%10^i + 3 = 10^i := by
  have d : 10^i ∣ r%10^i+3 := by
    rw [Nat.dvd_iff_mod_eq_zero,Nat.mod_add_mod]
    exact Nat.dvd_iff_mod_eq_zero.mp ((Nat.pow_dvd_pow 10 ik).trans dv)
  have ten : 10 ≤ 10^i := Nat.pow_le_pow_right (by decide : 0 < 10) hi
  have lt := Nat.mod_lt r (show 0 < 10^i by omega)
  obtain ⟨v,hv⟩ := d
  rcases (show v = 0 ∨ v = 1 ∨ 2 ≤ v by omega) with h | h | h
  · rw [h] at hv; omega
  · rw [hv,h,mul_one]
  · have := Nat.mul_le_mul_left (10^i) h; omega

private lemma nines {r k : ℕ} (dv : 10^k ∣ r+3) {i : ℕ} (hi : 1 ≤ i) (ik : i < k) :
    r/10^i%10 = 9 := by
  have v := tail_three dv (i := i+1) (by omega) ik
  have w := tail_three dv hi ik.le
  rw [lift_pow,pow_succ] at v
  apply Nat.eq_of_mul_eq_mul_right (show 0 < 10^i by positivity)
  linarith only [v,w]

private lemma tail_digits {r k : ℕ} (hk : 3 ≤ k)
    (h : r%10^(k+2)+3 = 24*10^k) :
    10^k ∣ r+3 ∧ r/10^k%10 = 3 ∧ r/10^(k+1)%10 = 2 := by
  have d : 10^k ∣ r+3 := by
    refine ⟨24+100*(r/10^(k+2)),?_⟩
    have x := Nat.mod_add_div r (10^(k+2))
    have y : 10^(k+2)*(r/10^(k+2)) = 100*10^k*(r/10^(k+2)) := by
      rw [show 10^(k+2) = 100*10^k by rw [pow_add]; ring]
    linarith only [x,h,y]
  have v := tail_three d (i := k) (by omega) le_rfl
  have e : r/10^k%10 + 10*(r/10^(k+1)%10) = 23 := by
    rw [lift_pow,lift_pow] at h
    have s : r/10^(k+1)%10*10^(k+1) = r/10^(k+1)%10*(10^k*10) :=
      congrArg (r/10^(k+1)%10 * ·) (pow_succ _ _)
    apply Nat.eq_of_mul_eq_mul_right (show 0 < 10^k by positivity)
    linarith only [h,s,v]
  exact ⟨d,by omega,by omega⟩

private lemma rev_nines (rev : ℕ → ℕ → ℕ) (z : ∀ n, rev 0 n = 0)
    (s : ∀ h n, rev (h+1) n = n%10*10^h + rev h (n/10))
    {r k : ℕ} (hk : 3 ≤ k) (h : r%10^(k+2)+3 = 24*10^k) :
    rev (k+2) r + 68 = 80*10^k := by
  obtain ⟨d,a,b⟩ := tail_digits hk h
  have e (i : ℕ) (hi : 1 ≤ i) (ik : i ≤ k) : 10*(rev i r+1) = 8*10^i := by
    induction i,hi using Nat.le_induction with
    | base =>
      have u := tail_three d (i := 1) (by decide) (by omega)
      rw [s,z,pow_zero]
      rw [pow_one] at u ⊢
      omega
    | succ i hi ih =>
      have u := ih (by omega)
      rw [rev_step rev z s, nines d hi ik, pow_succ]
      omega
  rw [rev_step rev z s,rev_step rev z s k,a,b]
  have := e k (by omega) le_rfl
  omega

-- Multiplication by the factor with a 1 at place j copies these nines.
-- There is no room for a digit of q or r in the copied run.
private lemma copied_nines (rev : ℕ → ℕ → ℕ) (z : ∀ n, rev 0 n = 0)
    (s : ∀ h n, rev (h+1) n = n%10*10^h + rev h (n/10))
    {q r k : ℕ} (hk : 3 ≤ k) (h : r%10^(k+2)+3 = 24*10^k)
    (qj : q%10^(k+2) = 1) (q0 : q/10^(k+2)%10 = 0) (r0 : r/10^(k+2)%10 = 0)
    (cap : ∀ n, 0 < n → 7*(q/10^(k+2+n)%10) + r/10^(k+2+n)%10 + r/10^n%10 ≤ 9) :
    let i := k+2+k
    q%10^(i+1) = 1 ∧ r%10^i+3 = 24*10^k ∧ r/10^i%10 ≤ 6 ∧
    rev (i+1) r + 680*10^k = 8*10^i + r/10^i%10 := by
  obtain ⟨d,a,_⟩ := tail_digits hk h
  have e (n : ℕ) (hn : n ≤ k) : q%10^(k+2+n) = 1 ∧
      r%10^(k+2+n) = r%10^(k+2) ∧ rev (k+2+n) r = 10^n*rev (k+2) r := by
    induction n with
    | zero => simp [qj]
    | succ n ih =>
      obtain ⟨ql,rl,vl⟩ := ih (by omega)
      have z' : q/10^(k+2+n)%10 = 0 ∧ r/10^(k+2+n)%10 = 0 := by
        by_cases eq : n = 0
        · subst n; exact ⟨q0,r0⟩
        have up := cap n (by omega)
        rw [nines d (by omega) hn] at up
        omega
      rw [← Nat.add_assoc,lift_pow,lift_pow,rev_step rev z s,z'.1,z'.2,ql,rl,vl,pow_succ]
      refine ⟨by simp,by simp,by ring⟩
  obtain ⟨ql,rl,vl⟩ := e k le_rfl
  have up := cap k (by omega)
  rw [a] at up
  have qe : q/10^(k+2+k)%10 = 0 := by omega
  dsimp only
  refine ⟨by rw [lift_pow,qe,zero_mul,add_zero,ql],by rw [rl,h],by omega,?_⟩
  have hn := congrArg (fun w => 10^k*w) (rev_nines rev z s hk h)
  rw [rev_step rev z s,vl,pow_add 10 (k+2) k,pow_add 10 k 2]
  linarith only [hn]

private lemma across_gap {q r k : ℕ} (hq : q.Prime) (hr : r.Prime)
    (pq : Pal q) (pr : Pal r) (er : r%10 = 7) (hk : 3 ≤ k)
    (h : r%10^(k+2)+3 = 24*10^k) (qj : q%10^(k+2) = 1)
    (q0 : q/10^(k+2)%10 = 0) (r0 : r/10^(k+2)%10 = 0)
    (cap : ∀ n, 0 < n → 7*(q/10^(k+2+n)%10) + r/10^(k+2+n)%10 + r/10^n%10 ≤ 9)
    (bq : ∀ i, q/10^i%10 ≤ 1) :
    let i := k+2+k
    let U := r/10^i%10
    let Q := 10^(Nat.log 10 q)
    let R := 10^(Nat.log 10 r)
    let F := 10^i
    let B := 10^k
    q%(10*F) = 1 ∧ r%(10*F)+3 = 24*B+U*F ∧ U ≤ 6 ∧
    100*(q+1)*F ≤ (100*F+12)*Q ∧
    (8*F+U)*R ≤ (r+1)*F + 680*B*R ∧ (r+1)*F + 680*B*R ≤ (8*F+U+1)*R := by
  let rev := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
    (fun h f n => n%10 * 10^h + f (n/10))
  have rz : ∀ n, rev 0 n = 0 := fun _ => rfl
  have rs : ∀ h n, rev (h+1) n = n%10*10^h + rev h (n/10) := fun _ _ => rfl
  let i := k+2+k
  let B := 10^k
  obtain ⟨l,w,u,v⟩ := copied_nines rev rz rs hk h qj q0 r0 cap
  change q%10^(i+1) = 1 at l
  change r%10^i+3 = 24*B at w
  have fit : i+1 ≤ Nat.log 10 q := Nat.le_log_of_pow_le (by decide) (by
    by_contra! b; exact hq.ne_one ((Nat.mod_eq_of_lt b).symm.trans l))
  have big : 11 < 10^(i+1) := lt_of_lt_of_le (by decide : 11 < 10^2)
    (Nat.pow_le_pow_right (by decide) (by unfold i; omega))
  have ev := prime_log_even hq (by intro e; rw [e,Nat.mod_eq_of_lt big] at l; omega) pq
  rw [Nat.even_iff] at ev
  have fit' : i+1+1 ≤ Nat.log 10 q := by unfold i at *; omega
  have b := binary_head hq.ne_zero pq (by omega) l fit' bq
  have fitr : i ≤ Nat.log 10 r := Nat.le_log_of_pow_le (by decide) (by
    by_contra! lt
    rw [Nat.mod_eq_of_lt lt] at w
    have pb : 0 < B := by unfold B; positivity
    have lr : Nat.log 10 r = k+1 := Nat.log_eq_of_pow_le_of_lt_pow
      (by rw [pow_succ]; change B*10 ≤ r; omega)
      (by rw [pow_succ,pow_succ]; change r < B*10*10; omega)
    have t := (pal_at_log hr.ne_zero pr).2.1
    rw [lr,er,pow_succ] at t
    change 7*(B*10) ≤ r at t
    omega)
  obtain ⟨lo,up⟩ := high_window rev rz rs hr.ne_zero pr rfl i
  have up' := inc_window fitr up
  change rev (i+1) r + 680*B = 8*10^i + r/10^i%10 at v
  have ve := congrArg (· * 10^(Nat.log 10 r)) v
  dsimp only
  change q%(10*10^i) = 1 ∧ r%(10*10^i)+3 = 24*B+(r/10^i%10)*10^i ∧ r/10^i%10 ≤ 6 ∧
    100*(q+1)*10^i ≤ (100*10^i+12)*10^(Nat.log 10 q) ∧
    (8*10^i+r/10^i%10)*10^(Nat.log 10 r) ≤ (r+1)*10^i + 680*B*10^(Nat.log 10 r) ∧
    (r+1)*10^i + 680*B*10^(Nat.log 10 r) ≤ (8*10^i+r/10^i%10+1)*10^(Nat.log 10 r)
  rw [← pow_succ',lift_pow r]
  rw [pow_succ] at b
  exact ⟨l,by omega,u,by linarith only [b],by linarith only [lo,ve,Nat.zero_le (10^i)],
    by linarith only [up',ve]⟩

-- F = 100B². For Y = 10F-830B the first i+1 digits W of m must satisfy
-- Y-17 ≤ W < Y-10+U/2, where U is the digit of r at place i.
set_option maxHeartbeats 700000 in
private lemma narrow_band {m q r B F U Q R W : ℕ}
    (big : 1000 ≤ B) (f : F = 100*B^2) (u : U ≤ 6)
    (qp : 0 < Q) (rp : 0 < R) (ql : Q ≤ q+1) (rh : r+1 ≤ 8*R)
    (e : 8*m = (100*B+2)*(q+1)*(r+1))
    (qb : 100*(q+1)*F ≤ (100*F+12)*Q)
    (rl : (8*F+U)*R ≤ (r+1)*F + 680*B*R)
    (ru : (r+1)*F + 680*B*R ≤ (8*F+U+1)*R)
    (a : W*(100*B*(Q*R)) ≤ 10*m*F)
    (b : 10*m*F < (W+1)*(100*B*(Q*R))) :
    10*F ≤ W+830*B+17 ∧ 2*(W+830*B+10) < 20*F+U := by
  let S := Q*R
  have sp : 0 < S := Nat.mul_pos qp rp
  have bs : 0 < B*S := Nat.mul_pos (by omega) sp
  have l : 8*F*S ≤ (q+1)*(r+1)*F + 680*B*S := by
    unfold S
    linarith only [Nat.mul_le_mul_right Q rl,Nat.mul_le_mul_right ((r+1)*F) ql,
      Nat.zero_le (U*Q*R)]
  have h : 100*(q+1)*(r+1)*F + 68000*B*S ≤ (800*F+100*U+196)*S := by
    unfold S
    linarith only [Nat.mul_le_mul_right (r+1) qb,Nat.mul_le_mul_left Q ru,Nat.mul_le_mul_left Q rh]
  change W*(100*B*S) ≤ 10*m*F at a
  change 10*m*F < (W+1)*(100*B*S) at b
  have val := congrArg (· * F) e
  have ff := congrArg (· * S) f
  constructor
  · apply Nat.le_of_lt_succ
    apply Nat.lt_of_mul_lt_mul_right (a := B*S)
    linarith only [val,b,ff,Nat.mul_le_mul_left (100*B+2) l]
  · apply Nat.lt_of_mul_lt_mul_right (a := B*S)
    linarith only [val,a,ff,Nat.mul_le_mul_left (100*B+2) h,
      Nat.mul_le_mul_right (B*S) u,Nat.mul_le_mul_right S u,Nat.mul_le_mul_right S big,sp]

-- On the other hand, expanding the mean modulo 10F gives
-- 2m+76B+2 = (U+12+10b) F. Keeping the factor 2 avoids lifting an
-- ambiguous residue of m from modulus 5F to modulus 10F.
private lemma tail_band {m q r B F U : ℕ}
    (f : F = 100*B^2) (er : r%10 = 7)
    (e : 8*m = (100*B+2)*(q+1)*(r+1))
    (l : q%(10*F) = 1) (w : r%(10*F)+3 = 24*B+U*F) :
    ∃ b : ℕ, 2*m+76*B+2 = (U+12+10*b)*F := by
  let a := q/(10*F)
  let v := r/(10*F)
  let d := (r+1)/2
  have hd : r+1 = 2*d := by unfold d; omega
  have hq : q+1 = 2*(1+5*F*a) := by
    have t := Nat.mod_add_div q (10*F)
    rw [l] at t
    unfold a; linarith only [t]
  have hr : r+1+2 = 24*B+U*F+10*F*v := by
    unfold v; linarith only [w,Nat.mod_add_div r (10*F)]
  refine ⟨v+5*B*U+50*B*v+a*(1+50*B)*d,?_⟩
  rw [hq] at e
  have hr' := congrArg (fun x => (1+50*B)*x) hr
  have hd' := congrArg (fun x => 5*F*a*(1+50*B)*x) hd
  linarith only [hr',hd',e,f]

private lemma two_places {m D B U b : ℕ} (hD : 76*B+2 < D)
    (e : 2*m+76*B+2 = (U+12+10*b)*(D*10)) :
    m/D+1 = 5*(U+12+10*b) := by
  have h : 0 < D := by omega
  have v := Nat.mod_add_div m D
  have w := Nat.mod_lt m h
  have lo : m/D < 5*(U+12+10*b) := by
    apply Nat.lt_of_mul_lt_mul_left (a := D)
    linarith only [v,e,Nat.zero_le (m%D),Nat.zero_le B]
  have hi : 2*(5*(U+12+10*b)) < 2*(m/D)+3 := by
    apply Nat.lt_of_mul_lt_mul_left (a := D)
    linarith only [v,e,w,hD]
  omega

private lemma incompatible {x y W B F U h b t : ℕ}
    (dx : x < 10) (dy : y < 10) (u : U ≤ 6)
    (fb : F%10 = 0) (bb : B%10 = 0)
    (low : 10*F ≤ W+830*B+17) (up : 2*(W+830*B+10) < 20*F+U)
    (digits : h+1 = 5*(U+12+10*b))
    (tx : x = h%10) (ty : y = h/10%10) (wh : W = 100*t+10*x+y) :
    False := by
  have d : x = 4 ∨ x = 9 := by omega
  rcases d with hx | hx <;> omega

private lemma no_band {m q r Q R k i U : ℕ} (pm : Pal m) (nm : m ≠ 0)
    (qp : 0 < Q) (rp : 0 < R) (ql : Q ≤ q+1) (rh : r+1 ≤ 8*R) (er : r%10 = 7)
    (hk : 3 ≤ k) (u : U ≤ 6) (f : 10^(i+1) = 100*(10^k)^2)
    (e : 8*m = (100*10^k+2)*(q+1)*(r+1))
    (tm : 100*10^k*Q*R = 10*10^(Nat.log 10 m))
    (l : q%(10*10^(i+1)) = 1) (w : r%(10*10^(i+1))+3 = 24*10^k+U*10^(i+1))
    (qb : 100*(q+1)*10^(i+1) ≤ (100*10^(i+1)+12)*Q)
    (rl : (8*10^(i+1)+U)*R ≤ (r+1)*10^(i+1) + 680*10^k*R)
    (ru : (r+1)*10^(i+1) + 680*10^k*R ≤ (8*10^(i+1)+U+1)*R) : False := by
  let rev := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
    (fun h f n => n%10 * 10^h + f (n/10))
  have rz : ∀ n, rev 0 n = 0 := fun _ => rfl
  have rs : ∀ h n, rev (h+1) n = n%10*10^h + rev h (n/10) := fun _ _ => rfl
  let W := rev (i+1+1) m
  have big : 1000 ≤ 10^k := Nat.pow_le_pow_right (by decide : 0 < 10) hk
  have hD : 76*10^k+2 < 10^i := by
    rw [pow_succ] at f
    nlinarith only [f,big]
  obtain ⟨a,b⟩ := high_window rev rz rs nm pm rfl (i+1)
  have t : 100*10^k*(Q*R) = 10*10^(Nat.log 10 m) := by rw [← mul_assoc,tm]
  have lo : W*(100*10^k*(Q*R)) ≤ 10*m*10^(i+1) := by rw [t]; unfold W; linarith only [a]
  have hi : 10*m*10^(i+1) < (W+1)*(100*10^k*(Q*R)) := by rw [t]; unfold W; linarith only [b]
  obtain ⟨v,z⟩ := narrow_band big f u qp rp ql rh e qb rl ru lo hi
  obtain ⟨d,hd⟩ := tail_band f er e l w
  rw [pow_succ] at hd
  have eq := two_places hD hd
  have fb : 10^(i+1)%10 = 0 := by rw [pow_succ]; simp
  have bb : 10^k%10 = 0 := Nat.dvd_iff_mod_eq_zero.mp (dvd_pow_self _ (by omega))
  have wh : W = 100*rev i m + 10*(m/10^i%10)+m/10^i/10%10 := by
    unfold W
    rw [rev_step rev rz rs,rev_step rev rz rs i,Nat.div_div_eq_div_mul,pow_succ]
    ring
  exact incompatible (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
    u fb bb v z eq rfl rfl wh

private lemma no_run {p q r m j : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (pp : Pal p) (pq : Pal q) (pr : Pal r) (pm : Pal m)
    (ep : p%10 = 1) (eq : q%10 = 1) (er : r%1000 = 997)
    (hm : 8*m = (p+1)*(q+1)*(r+1))
    (bp : ∀ i, p/10^i%10 ≤ 1) (bq : ∀ i, q/10^i%10 ≤ 1)
    (hj : 5 ≤ j) (jp : p%10^j = 1) (jq : q%10^j = 1)
    (ip : p/10^j%10 = 1) (iq : q/10^j%10 = 0)
    (hjmax : r/10^j%10 ≤ 2)
    (caps : ∀ n, 0 < n → 7*(p/10^(j+n)%10+q/10^(j+n)%10)+r/10^(j+n)%10+r/10^n%10 ≤ 9) :
    False := by
  have g := caps 1 (by decide)
  rw [show r/10^1%10 = 9 by rw [pow_one]; omega] at g
  obtain ⟨pv,v,rz,tm⟩ := stage_one hp hq hr pp pq pr pm ep eq er hm bp bq hj jp jq ip iq
    (by omega) (by omega) hjmax (by omega)
  obtain ⟨k,hk⟩ : ∃ k, j = k+2 := ⟨j-2,by omega⟩
  subst j
  have h : r%10^(k+2)+3 = 24*10^k := by
    rw [show 24*10^(k+2) = 24*100*10^k by rw [pow_add]; ring] at v
    omega
  have cap (n : ℕ) (hn : 0 < n) :
      7*(q/10^(k+2+n)%10)+r/10^(k+2+n)%10+r/10^n%10 ≤ 9 := by
    have := caps n hn; omega
  have er' : r%10 = 7 := by omega
  obtain ⟨l,w,u,qb,rl,ru⟩ := across_gap hq hr pq pr er' (by omega) h jq iq rz cap bq
  have ef : 10^(k+2+k) = 100*(10^k)^2 := by rw [pow_add,pow_add]; ring
  have ew : k+2+k = k+k+1+1 := by omega
  rw [ew] at ef l w u qb rl ru
  have t : 10^(k+2) = 100*10^k := by rw [pow_add]; ring
  rw [t] at tm pv
  rw [pv] at hm
  have e : 8*m = (100*10^k+2)*(q+1)*(r+1) := hm
  have nm : m ≠ 0 := by
    have : 0 < 8*m := by rw [e]; positivity
    omega
  have rh := (pal_at_log hr.ne_zero pr).2.2
  rw [er'] at rh
  exact no_band pm nm (by positivity) (by positivity)
    ((Nat.pow_log_le_self _ hq.ne_zero).trans (Nat.le_succ _))
    rh er' (by omega) u ef e tm l w qb rl ru

private lemma place_seven {p q r m j : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (op : Odd p) (oq : Odd q) (or' : Odd r) (hs : spec (p*q*r))
    (ep : p%10 = 1) (eq : q%10 = 1) (er : r%1000 = 997)
    (pm : Pal m) (hm : 8*m = (p+1)*(q+1)*(r+1))
    (hj : 5 ≤ j) (jp : p%10^j = 1) (jq : q%10^j = 1) (ip : p/10^j%10 ≠ 0) :
    False := by
  have ht := (op.mul oq).mul or'
  have ne := Nat.mul_ne_zero (Nat.mul_ne_zero hp.ne_zero hq.ne_zero) hr.ne_zero
  have pp := hs.1 p (Nat.mem_divisors.mpr ⟨(dvd_mul_right p q).trans (dvd_mul_right _ _),ne⟩)
  have pq := hs.1 q (Nat.mem_divisors.mpr ⟨(dvd_mul_left q p).trans (dvd_mul_right _ _),ne⟩)
  have pr := hs.1 r (Nat.mem_divisors.mpr ⟨dvd_mul_left _ _,ne⟩)
  have bp := binary ht hs (x := p) (y := r)
    (by rw [mul_right_comm p q r]; exact dvd_mul_right _ _) (by omega)
  have bq := binary ht hs (x := q) (y := r) (by rw [mul_assoc]; exact dvd_mul_left _ _) (by omega)
  have b := binary ht hs (x := p*q) (y := r) dvd_rfl (by omega) j
  have le (i : ℕ) (hi : 0 < i) : p/10^i%10+q/10^i%10 ≤ p*q/10^i%10 := by
    have e := ends_le ht hs (dvd_mul_right (p*q) r) hi
    rw [ep,eq] at e
    omega
  have e := le j (by omega)
  have ip' : p/10^j%10 = 1 := by omega
  have iq : q/10^j%10 = 0 := by omega
  have au : p*q/10^j%10 = 1 := by omega
  have el : p*q%10 = 1 := by rw [Nat.mul_mod,ep,eq]
  have er' : r%10 = 7 := by omega
  apply no_run hp hq hr pp pq pr pm ep eq er hm bp bq hj jp jq ip' iq
  · have h := ends_le ht hs (dvd_refl _) (show 0 < j by omega)
    rw [el,er',au] at h
    omega
  · intro n hn
    have h := cut_le ht hs (dvd_refl _) (show 0 < j by omega) (show j < j+n by omega)
    rw [el,au,er',Nat.add_sub_cancel_left] at h
    have := le (j+n) (by omega)
    omega

private lemma first_nonzero {p q : ℕ} (hp : p.Prime)
    (p5 : p%100000 = 1) (q5 : q%100000 = 1) :
    ∃ j : ℕ, 5 ≤ j ∧ p%10^j = 1 ∧ q%10^j = 1 ∧ (p/10^j%10 ≠ 0 ∨ q/10^j%10 ≠ 0) := by
  let E := fun j : ℕ => 5 ≤ j ∧ (p%10^(j+1) ≠ 1 ∨ q%10^(j+1) ≠ 1)
  have ex : ∃ j, E j := by
    refine ⟨Nat.log 10 p+5,by omega,Or.inl ?_⟩
    have a := Nat.lt_pow_succ_log_self (by decide : 1 < 10) p
    rw [Nat.mod_eq_of_lt (a.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))]
    exact hp.ne_one
  let j := Nat.find ex
  have e : E j := Nat.find_spec ex
  obtain ⟨a,b⟩ : p%10^j = 1 ∧ q%10^j = 1 := by
    by_cases eq : j = 5
    · rw [eq]; exact ⟨p5,q5⟩
    have h : ¬E (j-1) := Nat.find_min ex (show j-1 < j by omega)
    unfold E at h
    rw [Nat.sub_add_cancel (show 1 ≤ j by omega)] at h
    omega
  refine ⟨j,e.1,a,b,?_⟩
  by_contra! h
  obtain ⟨_,r⟩ := e
  rw [lift_pow,lift_pow,a,b,h.1,h.2] at r
  simp at r

private lemma no_seven {p q r m : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (op : Odd p) (oq : Odd q) (or' : Odd r) (hs : spec (p*q*r))
    (ep : p%10 = 1) (eq : q%10 = 1) (er : r%10 = 7)
    (pm : Pal m) (hm : 8*m = (p+1)*(q+1)*(r+1)) : False := by
  obtain ⟨p5,q5,r3⟩ := force7 hp hq hr op oq or' hs ep eq er pm hm
  obtain ⟨j,hj,a,b,ip|iq⟩ := first_nonzero hp p5 q5
  · exact place_seven hp hq hr op oq or' hs ep eq r3 pm hm hj a b ip
  · rw [mul_comm p q] at hs
    rw [mul_comm (p+1) (q+1)] at hm
    exact place_seven hq hp hr oq op or' hs eq ep r3 pm hm hj b a iq

private lemma units_seven : ∀ x y z : Fin 10, x.val ≤ y.val → y.val ≤ z.val →
    x.val*y.val*z.val = 7 → x.val = 1 ∧ y.val = 1 ∧ z.val = 7 := by decide +kernel

-- No restriction on the sizes of the three distinct prime factors.
private lemma no_three {t : ℕ} (ht : Odd t) (sf : Squarefree t)
    (card : t.primeFactors.card = 3) (hs : spec t) : False := by
  have h7 := three_factors ht sf card hs
  obtain ⟨p,q,r,pq,pr,qr,eq,h1,h2⟩ := sorted_three card (fun x => x%10)
  have mp : p ∈ t.primeFactors := by simp [eq]
  have mq : q ∈ t.primeFactors := by simp [eq]
  have mr : r ∈ t.primeFactors := by simp [eq]
  have hp := Nat.prime_of_mem_primeFactors mp
  have hq := Nat.prime_of_mem_primeFactors mq
  have hr := Nat.prime_of_mem_primeFactors mr
  have dp := Nat.dvd_of_mem_primeFactors mp
  have dq := Nat.dvd_of_mem_primeFactors mq
  have dr := Nat.dvd_of_mem_primeFactors mr
  have op := ht.of_dvd_nat dp
  have oq := ht.of_dvd_nat dq
  have or' := ht.of_dvd_nat dr
  have value : p*q*r = t := by
    simpa [eq,pq,pr,qr,mul_assoc] using Nat.prod_primeFactors_of_squarefree sf
  have ends : p%10*(q%10)*(r%10) = t%10 := by
    simpa [eq,pq,pr,qr,mul_assoc] using last_product ht sf hs
  have st : spec (p*q*r) := value.symm ▸ hs
  obtain ⟨m,pm,hm⟩ := mean_three hp hq hr pq pr qr st
  obtain ⟨ap,aq,ar⟩ := units_seven ⟨p%10,by omega⟩ ⟨q%10,by omega⟩ ⟨r%10,by omega⟩ h1 h2
    (ends.trans h7)
  exact no_seven hp hq hr op oq or' st ap aq ar pm hm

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

private lemma mass_product {t : ℕ} (ht : Odd t) (sf : Squarefree t) (hs : spec t)
    (S : Finset ℕ) (sub : S ⊆ t.primeFactors) :
    (Nat.digits 10 (∏ p ∈ S, p)).sum = ∏ p ∈ S, (Nat.digits 10 p).sum := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hn ih =>
    have d := prod_dvd_prod_of_subset _ _ (fun x : ℕ => x) sub
    rw [Nat.prod_primeFactors_of_squarefree sf,prod_insert hn] at d
    rw [prod_insert hn,prod_insert hn,mass_mul ht hs d,ih ((subset_insert _ _).trans sub)]

private lemma mean_all {t : ℕ} (ht : Odd t) (sf : Squarefree t) (hs : spec t) :
    Pal (∏ p ∈ t.primeFactors, (p+1)/2) := by
  have fact (S : Finset ℕ) (h : S ⊆ t.primeFactors) :
      let u := ∏ x ∈ S, x
      (∑ d ∈ u.divisors, d) = (∏ p ∈ S, (p+1)/2)*u.divisors.card := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert p S hn ih =>
      have mp := h (mem_insert_self p S)
      have hp := Nat.prime_of_mem_primeFactors mp
      have op := ht.of_dvd_nat (Nat.dvd_of_mem_primeFactors mp)
      have sub := (subset_insert _ _).trans h
      have cop : Nat.Coprime p (∏ x ∈ S, x) := Nat.Coprime.prod_right
        (fun q hq => distinct_coprime hp (Nat.prime_of_mem_primeFactors (sub hq))
          (fun he => hn (he.symm ▸ hq)))
      have hw : (∑ d ∈ p.divisors, d) = (p+1)/2*p.divisors.card := by
        simp [hp.divisors, Ne.symm hp.ne_one]
        have := Nat.odd_iff.mp op
        omega
      dsimp only
      rw [prod_insert hn,prod_insert hn, cop.sum_divisors_mul,cop.card_divisors_mul,hw,ih sub]
      ring
  have n : t ≠ 0 := by have := Nat.odd_iff.mp ht; omega
  have f := fact t.primeFactors Subset.rfl
  dsimp only at f
  rw [Nat.prod_primeFactors_of_squarefree sf] at f
  have c : 0 < t.divisors.card := card_pos.mpr ⟨t,Nat.mem_divisors.mpr ⟨dvd_rfl,n⟩⟩
  have p := hs.2.2
  change Pal ((∑ d ∈ t.divisors, d) / t.divisors.card) at p
  rwa [f,Nat.mul_div_cancel _ c] at p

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

private lemma mass_length {t : ℕ} (ht : Odd t) (sf : Squarefree t) (hs : spec t)
    {S : Finset ℕ} (sub : S ⊆ t.primeFactors) (ones : ∀ p ∈ S, p%10 = 1) :
    2^S.card ≤ (Nat.digits 10 (∏ x ∈ S, x)).sum := by
  rw [mass_product ht sf hs S sub, ← prod_const]
  exact prod_le_prod (fun _ _ => Nat.zero_le _)
    (fun p hp => unit_mass (Nat.prime_of_mem_primeFactors (sub hp)) (ones p hp))

private lemma small_digits {t x y L : ℕ} (ht : Odd t) (hs : spec t) (h : x*y ∣ t)
    (cap : 10 ≤ (L+1)*(y%10)) : ∀ i, x/10^i%10 ≤ L := by
  intro i
  by_contra! bad
  have b := cap.trans (Nat.mul_le_mul_right _ bad)
  by_cases e : i = 0
  · rw [e,pow_zero,Nat.div_one] at b
    have lt := product_window (by have := Nat.odd_iff.mp ht; omega) hs h
      (ht.of_dvd_nat ((dvd_mul_right _ _).trans h)) (ht.of_dvd_nat ((dvd_mul_left _ _).trans h))
    exact (not_le_of_gt lt.1) b
  · have := ends_le ht hs h (by omega : 0 < i)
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

-- For the remaining cases collect the primes ending in 1 in S and all
-- other primes in E. Their product of units digits is strictly below 10.
private lemma exceptions {E : Finset ℕ}
    (large : ∀ p ∈ E, 3 ≤ p%10) (h : (∏ p ∈ E, p%10) < 10) :
    E = ∅ ∨ (∃ p, E = {p}) ∨ (∃ p q, p ≠ q ∧ E = {p,q} ∧ p%10 = 3 ∧ q%10 = 3) := by
  have b : 3^E.card ≤ (∏ p ∈ E, p%10) := by
    rw [← prod_const]
    exact prod_le_prod (by intros; omega) large
  have bd : E.card < 3 := by
    by_contra! c
    have w := Nat.pow_le_pow_right (by decide : 0 < 3) c
    omega
  rcases (show E.card = 0 ∨ E.card = 1 ∨ E.card = 2 by omega) with a | a | a
  · exact .inl (card_eq_zero.mp a)
  · exact .inr (.inl (card_eq_one.mp a))
  · obtain ⟨p,q,neq,hE⟩ := card_eq_two.mp a
    rw [hE,prod_pair neq] at h
    have l := large p (by simp [hE])
    have r := large q (by simp [hE])
    have := Nat.mul_le_mul_left (p%10) r
    have := Nat.mul_le_mul_right (q%10) l
    exact .inr (.inr ⟨p,q,neq,hE,by omega,by omega⟩)

private lemma exception_digit {p : ℕ} (hp : p.Prime) (o : Odd p) (u : p%10 ≠ 1) :
    p%10 = 3 ∨ p = 5 ∨ p%10 = 7 ∨ p%10 = 9 := by
  by_cases h : p%10 = 5
  · have f : 5 ∣ p := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
    exact .inr (.inl ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) hp).mp f).symm)
  have := Nat.odd_iff.mp o
  omega

private lemma unit_rem {S : Finset ℕ} (h : ∀ p ∈ S, p%10 = 1) :
    (∏ p ∈ S, p%10) = 1 ∧ (∏ p ∈ S, (p+1)/2)%5 = 1 := by
  refine ⟨prod_eq_one h,?_⟩
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hn ih =>
    have a := h p (mem_insert_self _ _)
    have b : ((p+1)/2)%5 = 1 := by omega
    rw [prod_insert hn,Nat.mul_mod,b,ih (fun q hq => h q (mem_insert_of_mem hq))]

-- All prime divisors end in 1.
def H1 : Prop :=
  ∀ (S : Finset ℕ), 4 ≤ S.card → (∀ x ∈ S, Nat.Prime x ∧ x%10 = 1) →
    let u := ∏ x ∈ S, x
    let m := ∏ x ∈ S, (x+1)/2
    m%5 = 1 → (Nat.digits 10 u).sum = (∏ x ∈ S, (Nat.digits 10 x).sum) →
    2^S.card ≤ 9*(Nat.log 10 u + 1) →
    (∀ d ∈ u.divisors, Pal d) →
    ¬Pal m

-- A single prime ends in 3. The other primes have product with digits at most 3.
def H2 : Prop :=
  ∀ (S : Finset ℕ) (p : ℕ), 3 ≤ S.card → (∀ x ∈ S, Nat.Prime x ∧ x%10 = 1) →
    p.Prime → p%10 = 3 →
    let u := ∏ x ∈ S, x
    let m := ∏ x ∈ S, (x+1)/2
    m%5 = 1 → (Nat.digits 10 u).sum = (∏ x ∈ S, (Nat.digits 10 x).sum) →
    2^S.card ≤ 3*(Nat.log 10 u + 1) →
    (∀ i : ℕ, u/10^i%10 ≤ 3) →
    (∀ d ∈ (u*p).divisors, Pal d) →
    ¬Pal (m*((p+1)/2))

-- One prime ends in 5, 7 or 9. Every digit of the remaining product is 0 or 1.
def H3 : Prop :=
  ∀ (S : Finset ℕ) (p : ℕ), 3 ≤ S.card → (∀ x ∈ S, Nat.Prime x ∧ x%10 = 1) →
    p.Prime → (p = 5 ∨ p%10 = 7 ∨ p%10 = 9) →
    let u := ∏ x ∈ S, x
    let m := ∏ x ∈ S, (x+1)/2
    m%5 = 1 → (Nat.digits 10 u).sum = (∏ x ∈ S, (Nat.digits 10 x).sum) →
    2^S.card ≤ (Nat.log 10 u + 1) →
    (∀ i : ℕ, u/10^i%10 ≤ 1) →
    (∀ d ∈ (u*p).divisors, Pal d) →
    ¬Pal (m*((p+1)/2))

-- Two primes end in 3. Again every digit of the remaining product is 0 or 1.
def H4 : Prop :=
  ∀ (S : Finset ℕ) (p q : ℕ), 2 ≤ S.card → (∀ x ∈ S, Nat.Prime x ∧ x%10 = 1) →
    p.Prime → q.Prime → p ≠ q → p%10 = 3 → q%10 = 3 →
    let u := ∏ x ∈ S, x
    let m := ∏ x ∈ S, (x+1)/2
    m%5 = 1 → (Nat.digits 10 u).sum = (∏ x ∈ S, (Nat.digits 10 x).sum) →
    2^S.card ≤ (Nat.log 10 u + 1) →
    (∀ i : ℕ, u/10^i%10 ≤ 1) →
    (∀ d ∈ (u*(p*q)).divisors, Pal d) →
    ¬Pal (m*((p+1)/2*((q+1)/2)))

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a326929_R1_H1_R1.H2 := by
  intro h₁ h₂ h₃ h₄ t ht ho sf cnt hs
  by_cases c : t.primeFactors.card = 3
  · exact no_three ho sf c hs
  let S := t.primeFactors.filter (fun p => p%10 = 1)
  let E := t.primeFactors.filter (fun p => ¬p%10 = 1)
  let u := ∏ x ∈ S, x
  let m := ∏ x ∈ S, (x+1)/2
  have sub : S ⊆ t.primeFactors := filter_subset _ _
  have ones (p : ℕ) (h : p ∈ S) : p%10 = 1 := (mem_filter.mp h).2
  have ps (p : ℕ) (h : p ∈ S) := And.intro (Nat.prime_of_mem_primeFactors (sub h)) (ones p h)
  have ex (p : ℕ) (h : p ∈ E) : p.Prime ∧ Odd p ∧ p%10 ≠ 1 := by
    obtain ⟨hp,he⟩ := mem_filter.mp h
    exact ⟨Nat.prime_of_mem_primeFactors hp,ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp),he⟩
  have large (p : ℕ) (h : p ∈ E) : 3 ≤ p%10 := by
    obtain ⟨_,o,n⟩ := ex p h
    have := Nat.odd_iff.mp o
    omega
  obtain ⟨one,rem⟩ := unit_rem ones
  have b : (∏ p ∈ E, p%10) < 10 := by
    have a := prod_filter_mul_prod_filter_not t.primeFactors (fun p => p%10 = 1) (fun p => p%10)
    change (∏ p ∈ S, p%10)*(∏ p ∈ E, p%10) = _ at a
    rw [one,one_mul,last_product ho sf hs] at a
    omega
  have cnt' : S.card + E.card = t.primeFactors.card := card_filter_add_card_filter_not _
  have prod_eq : u*(∏ p ∈ E,p) = t :=
    (prod_filter_mul_prod_filter_not _ (fun p => p%10 = 1) (fun p => p)).trans
      (Nat.prod_primeFactors_of_squarefree sf)
  have mp : Pal (m*(∏ p ∈ E,(p+1)/2)) := by
    have a := mean_all ho sf hs
    rw [← prod_filter_mul_prod_filter_not _ (fun p => p%10 = 1)] at a
    exact a
  have mass := mass_product ho sf hs S sub
  have low := mass_length ho sf hs sub ones
  have nz : u ≠ 0 := ne_zero_of_dvd_ne_zero (by omega : t ≠ 0)
    ((dvd_mul_right _ _).trans prod_eq.dvd)
  have dull := hs.1
  rw [← prod_eq] at dull
  rcases exceptions large b with he | ⟨p,he⟩ | ⟨p,q,ne,he,v,w⟩
  · rw [he, card_empty] at cnt'
    rw [he,prod_empty,mul_one] at dull mp
    have len := length_bound nz low (L := 9) (fun _ => by omega)
    exact h₁ S (by omega) ps rem mass len dull mp
  · obtain ⟨hp,op,np⟩ := ex p (by simp [he])
    rw [he,card_singleton] at cnt'
    rw [he,prod_singleton] at prod_eq dull mp
    rcases exception_digit hp op np with d | d
    · have bits := small_digits ho hs prod_eq.dvd (L := 3) (by rw [d]; decide)
      exact h₂ S p (by omega) ps hp d rem mass (length_bound nz low bits) bits dull mp
    · have bits := binary ho hs prod_eq.dvd (by omega)
      have len := length_bound nz low bits
      rw [one_mul] at len
      exact h₃ S p (by omega) ps hp d rem mass len bits dull mp
  · have hp := (ex p (by simp [he])).1
    have hq := (ex q (by simp [he])).1
    rw [he,card_pair ne] at cnt'
    rw [he,prod_pair ne] at prod_eq dull mp
    have bits := binary ho hs prod_eq.dvd (by rw [Nat.mul_mod,v,w]; decide)
    have len := length_bound nz low bits
    rw [one_mul] at len
    exact h₄ S p q (by omega) ps hp hq ne v w rem mass len bits dull mp

end OMA.R_oeis_a326929_R1_H1_R1_H2_R1
