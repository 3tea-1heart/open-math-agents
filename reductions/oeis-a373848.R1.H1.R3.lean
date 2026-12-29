import OMAReductions.R_oeis_a373848_R1

-- Reduction oeis-a373848.R1.H1.R3 of step oeis-a373848.R1.H1
-- Credit: @winsid96

namespace OMA.R_oeis_a373848_R1_H1_R3

/- OEIS A373848, the two-prime case. Each fixed smaller prime p gives a
finite test for the initial digits of the larger prime q. The possible
prefixes depend only on p, even when q is unbounded. After removing the
prefix we ask about shifted equations for the remaining digits. -/

open OMA.S_oeis_a373848 Finset

private lemma unfold_go (x i : ℕ) :
    go x i = Nat.nth Nat.Prime i ^ (x % Nat.nth Nat.Prime i) *
      go (x / Nat.nth Nat.Prime i) (i+1) := by
  cases x <;> simp [go]

-- Adapted from tail_avoids in the parent reduction.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/be00e81aa1fb89363111c121f999d957947cd2fa/reductions/oeis-a373848.R1.lean#L104-L119
-- Credit: @ordinarybob
private lemma avoids (x i k : ℕ) (h : k < i) : ¬ Nat.nth Nat.Prime k ∣ go x i := by
  induction x using Nat.strong_induction_on generalizing i with
  | h x ih =>
    cases x with
    | zero => simpa [go] using (Nat.prime_nth_prime k).not_dvd_one
    | succ n =>
      have hp := Nat.prime_nth_prime k
      have hi := Nat.prime_nth_prime i
      rw [unfold_go, hp.dvd_mul]
      rintro (he | he)
      · exact (Nat.nth_strictMono Nat.infinite_setOfPred_prime h).ne
          ((Nat.prime_dvd_prime_iff_eq hp hi).mp (hp.dvd_of_dvd_pow he))
      · exact ih _ (Nat.div_lt_self (Nat.succ_pos _) hi.one_lt) _ (by omega) he

private lemma digit (x i k : ℕ) :
    Nat.nth Nat.Prime (i+k) ∣ go x i ↔
      ¬ Nat.nth Nat.Prime (i+k) ∣ x / (∏ j ∈ range k, Nat.nth Nat.Prime (i+j)) := by
  induction k generalizing x i with
  | zero =>
    simp only [Nat.add_zero, range_zero, prod_empty, Nat.div_one]
    rw [unfold_go, (Nat.prime_nth_prime i).dvd_mul,
      or_iff_left (avoids _ _ _ (Nat.lt_succ_self i))]
    by_cases h : Nat.nth Nat.Prime i ∣ x
    · simp [h, Nat.mod_eq_zero_of_dvd h, (Nat.prime_nth_prime i).not_dvd_one]
    · have hd := mt Nat.dvd_of_mod_eq_zero h
      exact iff_of_true (dvd_pow_self _ hd) h
  | succ k ih =>
    rw [unfold_go, (Nat.prime_nth_prime (i+k.succ)).dvd_mul]
    have hn : ¬ Nat.nth Nat.Prime (i+k.succ) ∣
        Nat.nth Nat.Prime i ^ (x % Nat.nth Nat.Prime i) := by
      intro hd
      have hp := Nat.prime_nth_prime (i+k.succ)
      exact (Nat.nth_strictMono Nat.infinite_setOfPred_prime (show i < i+k.succ by omega)).ne
        ((Nat.prime_dvd_prime_iff_eq hp (Nat.prime_nth_prime i)).mp (hp.dvd_of_dvd_pow hd)).symm
    rw [or_iff_right hn, show i+k.succ = i+1+k by omega, ih, Nat.div_div_eq_div_mul,
      prod_range_succ', Nat.add_zero]
    rw [mul_comm (Nat.nth Nat.Prime i)]
    have he : (∏ j ∈ range k, Nat.nth Nat.Prime (i+(j+1))) =
        ∏ j ∈ range k, Nat.nth Nat.Prime (i+1+j) := by
      refine prod_congr rfl fun j _ => ?_
      rw [show i+(j+1) = i+1+j by omega]
    rw [he]
    rfl

theorem digit_iff (x k : ℕ) :
    Nat.nth Nat.Prime k ∣ pbe x ↔
      ¬ Nat.nth Nat.Prime k ∣ x / (∏ i ∈ range k, Nat.nth Nat.Prime i) := by
  simpa [pbe] using digit x 0 k

/-- A prefix cannot already have the residue that forces the next digit to be positive. -/
theorem prefix_obstruction (p q k : ℕ) (hp : p.Prime) (h : pbe (p*q) = p+q)
    (hne : Nat.nth Nat.Prime k ≠ p) :
    ¬ Nat.nth Nat.Prime k ∣ (p*q) % (∏ i ∈ range k, Nat.nth Nat.Prime i) + p^2 := by
  let r := Nat.nth Nat.Prime k
  let P := ∏ i ∈ range k, Nat.nth Nat.Prime i
  have hr : r.Prime := Nat.prime_nth_prime k
  have hrp : ¬ r ∣ p := fun hd => hne ((Nat.prime_dvd_prime_iff_eq hr hp).mp hd)
  have hrP : ¬ r ∣ P := by
    intro hd
    obtain ⟨i, hi, hd⟩ := (hr.prime.dvd_finsetProd_iff _).mp hd
    exact (Nat.nth_strictMono Nat.infinite_setOfPred_prime (mem_range.mp hi)).ne
      ((Nat.prime_dvd_prime_iff_eq hr (Nat.prime_nth_prime i)).mp hd).symm
  intro forbidden
  have sum : p * (p+q) = ((p*q) % P + p^2) + P * (p*q/P) := by
    rw [Nat.mul_add, ← pow_two]
    have := Nat.mod_add_div (p*q) P
    omega
  have he : r ∣ p+q ↔ r ∣ p*q/P := by
    rw [← or_iff_right hrp (b := r ∣ p+q), ← hr.dvd_mul, sum,
      Nat.dvd_add_right forbidden, hr.dvd_mul, or_iff_right hrP]
  have hd : r ∣ p+q ↔ ¬ r ∣ p*q/P := by rw [← h]; exact digit_iff _ _
  exact iff_not_self (he.symm.trans hd)

/- The digit at p is zero because p does not divide p+q. Thus p divides
the quotient of pq by the product P of primes below p. Writing q = Pt+b
forces pb < P. In particular, we only have to test b below P/p. -/
private lemma window {p q P : ℕ} (hp : 0 < p) (hP : 0 < P) (h : p ∣ p*q/P) :
    p*(q%P) < P := by
  obtain ⟨s, hs⟩ := h
  have rem := Nat.mod_add_div (p*q) P
  rw [hs, ← Nat.mul_assoc, Nat.mul_comm P p, Nat.mul_assoc] at rem
  have hle : P*s ≤ q := Nat.le_of_mul_le_mul_left (by omega : p*(P*s) ≤ p*q) hp
  have eq : p*(q - P*s) = (p*q)%P := by rw [Nat.mul_sub]; omega
  have lt : p*(q - P*s) < P := by rw [eq]; exact Nat.mod_lt _ hP
  have hz : q - P*s < P := lt_of_le_of_lt (Nat.le_mul_of_pos_left _ hp) lt
  have hh : q%P = q - P*s := by
    calc
      q%P = (q - P*s + P*s)%P := by rw [Nat.sub_add_cancel hle]
      _ = _ := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hz]
  rwa [hh]

theorem prime_window (q k : ℕ) (hq : q.Prime) (hlt : Nat.nth Nat.Prime k < q)
    (h : pbe (Nat.nth Nat.Prime k * q) = Nat.nth Nat.Prime k + q) :
    Nat.nth Nat.Prime k * (q % (∏ i ∈ range k, Nat.nth Nat.Prime i)) <
        ∏ i ∈ range k, Nat.nth Nat.Prime i := by
  have hp := Nat.prime_nth_prime k
  apply window hp.pos (prod_pos fun i _ => (Nat.prime_nth_prime i).pos)
  by_contra hn
  have he := (digit_iff _ k).mpr hn
  rw [h, Nat.dvd_add_right (dvd_refl _)] at he
  exact hlt.ne ((Nat.prime_dvd_prime_iff_eq hp hq).mp he)

private lemma passes_of_digit {p q r P B : ℕ} (hr : r.Prime) (hq : q.Prime)
    (hlt : r < q) (hd : P*r ∣ B) (h : r ∣ p+q ↔ ¬r ∣ p*q/P) :
    (q%B)%r ≠ 0 ∧ ((p+q%B)%r = 0 ↔ (p*(q%B)/P)%r ≠ 0) := by
  have hrB := dvd_trans (dvd_mul_left r P) hd
  have hv : (q%B)%r ≠ 0 := by
    rw [Nat.mod_mod_of_dvd q hrB]
    exact fun hz => hlt.ne ((Nat.prime_dvd_prime_iff_eq hr hq).mp (Nat.dvd_of_mod_eq_zero hz))
  have h1 : (p+q%B)%r = (p+q)%r := by
    rw [Nat.add_mod, Nat.mod_mod_of_dvd _ hrB, ← Nat.add_mod]
  have h2 : (p*(q%B)/P)%r = (p*q/P)%r := by
    rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self,
      ← Nat.mod_mod_of_dvd (p*(q%B)) hd, Nat.mul_mod_mod, Nat.mod_mod_of_dvd _ hd]
  simp only [Nat.dvd_iff_mod_eq_zero] at h
  rw [h1, h2]
  exact ⟨hv, h⟩

private lemma r13 : Nat.nth Nat.Prime 5 = 13 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 13) (by decide)
  rwa [show Nat.count Nat.Prime 13 = 5 by decide] at h

private lemma r17 : Nat.nth Nat.Prime 6 = 17 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 17) (by decide)
  rwa [show Nat.count Nat.Prime 17 = 6 by decide] at h

private lemma all_digits {p q : ℕ} (h : pbe (p*q) = p+q) (j : ℕ) :
    Nat.nth Nat.Prime j ∣ p+q ↔
        ¬ Nat.nth Nat.Prime j ∣ p*q / (∏ i ∈ range j, Nat.nth Nat.Prime i) := by
  rw [← h]
  exact digit_iff _ _

private lemma prod0 : (∏ j ∈ range 0, Nat.nth Nat.Prime j) = 1 := by
  simp

private lemma prod1 : (∏ j ∈ range 1, Nat.nth Nat.Prime j) = 2 := by
  rw [prod_range_succ _ 0, prod0, Nat.nth_prime_zero_eq_two]
  rfl

private lemma prod2 : (∏ j ∈ range 2, Nat.nth Nat.Prime j) = 6 := by
  rw [prod_range_succ _ 1, prod1,
    Nat.nth_prime_one_eq_three]
  rfl

private lemma prod3 : (∏ j ∈ range 3, Nat.nth Nat.Prime j) = 30 := by
  rw [prod_range_succ _ 2, prod2, Nat.nth_prime_two_eq_five]
  rfl

private lemma prod4 : (∏ j ∈ range 4, Nat.nth Nat.Prime j) = 210 := by
  rw [prod_range_succ _ 3, prod3,
    Nat.nth_prime_three_eq_seven]
  rfl

private lemma prod5 : (∏ j ∈ range 5, Nat.nth Nat.Prime j) = 2310 := by
  rw [prod_range_succ _ 4, prod4, Nat.nth_prime_four_eq_eleven]
  rfl

private lemma prod6 : (∏ j ∈ range 6, Nat.nth Nat.Prime j) = 30030 := by
  rw [prod_range_succ _ 5, prod5, r13]
  rfl

/- The case p = 7 was identified in @tanaeem-moosa's desk note #2919011.
The same finite residue test below also excludes 11, 13 and 17. -/
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem exclude7 (q : ℕ) (hq : q.Prime) (hlt : 7 < q) :
    pbe (7*q) ≠ 7+q := by
  intro h
  have hw := prime_window q 3 hq
    (by simpa only [Nat.nth_prime_three_eq_seven] using hlt)
    (by simpa only [Nat.nth_prime_three_eq_seven] using h)
  have d0 := all_digits h 0
  have d1 := all_digits h 1
  have d2 := all_digits h 2
  simp only [Nat.nth_prime_zero_eq_two, prod0, Nat.nth_prime_one_eq_three, prod1,
    Nat.nth_prime_two_eq_five, prod2, Nat.nth_prime_three_eq_seven, prod3] at hw d0 d1 d2
  have e0 := passes_of_digit (B := 30) (P := 1) (by decide : Nat.Prime 2) hq
    (by omega) (by decide) d0
  have e1 := passes_of_digit (B := 30) (P := 2) (by decide : Nat.Prime 3) hq
    (by omega) (by decide) d1
  have e2 := passes_of_digit (B := 30) (P := 6) (by decide : Nat.Prime 5) hq
    (by omega) (by decide) d2
  have cert : (List.range 5).all (fun b =>
      decide (¬((b%2 ≠ 0 ∧ ((7+b)%2 = 0 ↔ (7*b/1)%2 ≠ 0)) ∧
        (b%3 ≠ 0 ∧ ((7+b)%3 = 0 ↔ (7*b/2)%3 ≠ 0)) ∧
        (b%5 ≠ 0 ∧ ((7+b)%5 = 0 ↔ (7*b/6)%5 ≠ 0))))) = true := by decide +kernel
  have ht := List.all_eq_true.mp cert (q%30) (List.mem_range.mpr (by omega))
  exact (of_decide_eq_true ht) ⟨e0, e1, e2⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem exclude11 (q : ℕ) (hq : q.Prime) (hlt : 11 < q) :
    pbe (11*q) ≠ 11+q := by
  intro h
  have hw := prime_window q 4 hq
    (by simpa only [Nat.nth_prime_four_eq_eleven] using hlt)
    (by simpa only [Nat.nth_prime_four_eq_eleven] using h)
  have d0 := all_digits h 0
  have d1 := all_digits h 1
  have d2 := all_digits h 2
  have d3 := all_digits h 3
  simp only [Nat.nth_prime_zero_eq_two, prod0, Nat.nth_prime_one_eq_three, prod1,
    Nat.nth_prime_two_eq_five, prod2, Nat.nth_prime_three_eq_seven, prod3,
    Nat.nth_prime_four_eq_eleven, prod4] at hw d0 d1 d2 d3
  have e0 := passes_of_digit (B := 210) (P := 1) (by decide : Nat.Prime 2) hq
    (by omega) (by decide) d0
  have e1 := passes_of_digit (B := 210) (P := 2) (by decide : Nat.Prime 3) hq
    (by omega) (by decide) d1
  have e2 := passes_of_digit (B := 210) (P := 6) (by decide : Nat.Prime 5) hq
    (by omega) (by decide) d2
  have e3 := passes_of_digit (B := 210) (P := 30) (by decide : Nat.Prime 7) hq
    (by omega) (by decide) d3
  have cert : (List.range 20).all (fun b =>
      decide (¬((b%2 ≠ 0 ∧ ((11+b)%2 = 0 ↔ (11*b/1)%2 ≠ 0)) ∧
        (b%3 ≠ 0 ∧ ((11+b)%3 = 0 ↔ (11*b/2)%3 ≠ 0)) ∧
        (b%5 ≠ 0 ∧ ((11+b)%5 = 0 ↔ (11*b/6)%5 ≠ 0)) ∧
        (b%7 ≠ 0 ∧ ((11+b)%7 = 0 ↔ (11*b/30)%7 ≠ 0))))) = true := by decide +kernel
  have ht := List.all_eq_true.mp cert (q%210) (List.mem_range.mpr (by omega))
  exact (of_decide_eq_true ht) ⟨e0, e1, e2, e3⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem exclude13 (q : ℕ) (hq : q.Prime) (hlt : 13 < q) :
    pbe (13*q) ≠ 13+q := by
  intro h
  have hw := prime_window q 5 hq
    (by simpa only [r13] using hlt)
    (by simpa only [r13] using h)
  have d0 := all_digits h 0
  have d1 := all_digits h 1
  have d2 := all_digits h 2
  have d3 := all_digits h 3
  have d4 := all_digits h 4
  simp only [Nat.nth_prime_zero_eq_two, prod0, Nat.nth_prime_one_eq_three, prod1,
    Nat.nth_prime_two_eq_five, prod2, Nat.nth_prime_three_eq_seven, prod3,
    Nat.nth_prime_four_eq_eleven, prod4, r13, prod5] at hw d0 d1 d2 d3 d4
  have e0 := passes_of_digit (B := 2310) (P := 1) (by decide : Nat.Prime 2) hq
    (by omega) (by decide) d0
  have e1 := passes_of_digit (B := 2310) (P := 2) (by decide : Nat.Prime 3) hq
    (by omega) (by decide) d1
  have e2 := passes_of_digit (B := 2310) (P := 6) (by decide : Nat.Prime 5) hq
    (by omega) (by decide) d2
  have e3 := passes_of_digit (B := 2310) (P := 30) (by decide : Nat.Prime 7) hq
    (by omega) (by decide) d3
  have e4 := passes_of_digit (B := 2310) (P := 210) (by decide : Nat.Prime 11) hq
    (by omega) (by decide) d4
  have cert : (List.range 178).all (fun b =>
      decide (¬((b%2 ≠ 0 ∧ ((13+b)%2 = 0 ↔ (13*b/1)%2 ≠ 0)) ∧
        (b%3 ≠ 0 ∧ ((13+b)%3 = 0 ↔ (13*b/2)%3 ≠ 0)) ∧
        (b%5 ≠ 0 ∧ ((13+b)%5 = 0 ↔ (13*b/6)%5 ≠ 0)) ∧
        (b%7 ≠ 0 ∧ ((13+b)%7 = 0 ↔ (13*b/30)%7 ≠ 0)) ∧
        (b%11 ≠ 0 ∧ ((13+b)%11 = 0 ↔ (13*b/210)%11 ≠ 0))))) = true := by decide +kernel
  have ht := List.all_eq_true.mp cert (q%2310) (List.mem_range.mpr (by omega))
  exact (of_decide_eq_true ht) ⟨e0, e1, e2, e3, e4⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem exclude17 (q : ℕ) (hq : q.Prime) (hlt : 17 < q) :
    pbe (17*q) ≠ 17+q := by
  intro h
  have hw := prime_window q 6 hq
    (by simpa only [r17] using hlt)
    (by simpa only [r17] using h)
  have d0 := all_digits h 0
  have d1 := all_digits h 1
  have d2 := all_digits h 2
  have d3 := all_digits h 3
  have d4 := all_digits h 4
  have d5 := all_digits h 5
  simp only [Nat.nth_prime_zero_eq_two, prod0, Nat.nth_prime_one_eq_three, prod1,
    Nat.nth_prime_two_eq_five, prod2, Nat.nth_prime_three_eq_seven, prod3,
    Nat.nth_prime_four_eq_eleven, prod4, r13, prod5,
    r17, prod6] at hw d0 d1 d2 d3 d4 d5
  have e0 := passes_of_digit (B := 30030) (P := 1) (by decide : Nat.Prime 2) hq
    (by omega) (by decide) d0
  have e1 := passes_of_digit (B := 30030) (P := 2) (by decide : Nat.Prime 3) hq
    (by omega) (by decide) d1
  have e2 := passes_of_digit (B := 30030) (P := 6) (by decide : Nat.Prime 5) hq
    (by omega) (by decide) d2
  have e3 := passes_of_digit (B := 30030) (P := 30) (by decide : Nat.Prime 7) hq
    (by omega) (by decide) d3
  have e4 := passes_of_digit (B := 30030) (P := 210) (by decide : Nat.Prime 11) hq
    (by omega) (by decide) d4
  have e5 := passes_of_digit (B := 30030) (P := 2310) (by decide : Nat.Prime 13) hq
    (by omega) (by decide) d5
  have cert : (List.range 1767).all (fun b =>
      decide (¬((b%2 ≠ 0 ∧ ((17+b)%2 = 0 ↔ (17*b/1)%2 ≠ 0)) ∧
        (b%3 ≠ 0 ∧ ((17+b)%3 = 0 ↔ (17*b/2)%3 ≠ 0)) ∧
        (b%5 ≠ 0 ∧ ((17+b)%5 = 0 ↔ (17*b/6)%5 ≠ 0)) ∧
        (b%7 ≠ 0 ∧ ((17+b)%7 = 0 ↔ (17*b/30)%7 ≠ 0)) ∧
        (b%11 ≠ 0 ∧ ((17+b)%11 = 0 ↔ (17*b/210)%11 ≠ 0)) ∧
        (b%13 ≠ 0 ∧ ((17+b)%13 = 0 ↔ (17*b/2310)%13 ≠ 0))))) = true := by decide +kernel
  have ht := List.all_eq_true.mp cert (q%30030) (List.mem_range.mpr (by omega))
  exact (of_decide_eq_true ht) ⟨e0, e1, e2, e3, e4, e5⟩

/-- If a block of digits fits before the cut, the following digits start from the quotient. -/
private lemma append_digits (k i x t : ℕ)
    (h : x < ∏ j ∈ range k, Nat.nth Nat.Prime (i+j)) :
    go (x + (∏ j ∈ range k, Nat.nth Nat.Prime (i+j))*t) i = go x i * go t (i+k) := by
  induction k generalizing i x with
  | zero =>
    simp only [range_zero, prod_empty] at h
    simp [show x = 0 by omega, go]
  | succ k ih =>
    let r := Nat.nth Nat.Prime i
    let D := ∏ j ∈ range k, Nat.nth Nat.Prime (i+1+j)
    have hr : 0 < r := (Nat.prime_nth_prime i).pos
    have e : (∏ j ∈ range (k+1), Nat.nth Nat.Prime (i+j)) = r*D := by
      rw [prod_range_succ', mul_comm, Nat.add_zero]
      apply congrArg (r * ·)
      refine prod_congr rfl fun j _ => ?_
      rw [show i+(j+1) = i+1+j by omega]
    rw [e] at h ⊢
    have hx : x/r < D := (Nat.div_lt_iff_lt_mul hr).mpr (by rwa [mul_comm D r])
    rw [unfold_go _ i, unfold_go x i, mul_assoc r D t]
    change r^((x+r*(D*t))%r) * go ((x+r*(D*t))/r) (i+1) =
      r^(x%r) * go (x/r) (i+1) * go t (i+(k+1))
    rw [Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ hr, ih (i+1) (x/r) hx,
      show i+(k+1) = i+1+k by omega, mul_assoc]

-- The substitution for 2q also appears in @ihor-sokoliuk’s desk note #2914747.
private lemma two_case (q : ℕ) (hq : q.Prime) (hgt : 3 < q)
    (h : pbe (2*q) = 2+q) : ∃ t : ℕ, 1 < t ∧ q = 3*t-2 ∧ go (t-1) 2 = t := by
  have hn : ¬3 ∣ q := fun hd => hgt.ne ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp hd)
  have d := all_digits h 1
  rw [Nat.nth_prime_one_eq_three, prod1, Nat.mul_div_cancel_left _ (by decide : 0 < 2)] at d
  have hd := d.mpr hn
  let t := (2+q)/3
  refine ⟨t, by dsimp [t]; omega, by dsimp [t]; omega, ?_⟩
  unfold pbe at h
  rw [unfold_go, Nat.nth_prime_zero_eq_two, Nat.mul_mod_right, pow_zero, one_mul,
    Nat.mul_div_cancel_left _ (by decide : 0 < 2), unfold_go, Nat.nth_prime_one_eq_three,
    show q%3 = 1 by omega, pow_one, show q/3 = t-1 by dsimp [t]; omega] at h
  change 3 * go (t-1) 2 = 2 + q at h
  dsimp [t] at *
  omega

-- The substitution q = 18t−5 is from @woud420, desk note #2299718.
private lemma five_case (q : ℕ) (hq : q.Prime) (hgt : 5 < q)
    (h : pbe (5*q) = 5+q) : ∃ t : ℕ, 0 < t ∧ q = 18*t-5 ∧ go (3*t-1) 3 = t := by
  have hw := prime_window q 2 hq (by simpa using hgt) (by simpa using h)
  rw [prod2, Nat.nth_prime_two_eq_five] at hw
  have odd := Nat.odd_iff.mp (hq.odd_of_ne_two (by omega))
  have hq6 : q%6 = 1 := by omega
  unfold pbe at h
  rw [unfold_go, Nat.nth_prime_zero_eq_two, show 5*q%2 = 1 by omega, pow_one,
    unfold_go, Nat.nth_prime_one_eq_three, show 5*q/2%3 = 2 by omega,
    unfold_go, Nat.nth_prime_two_eq_five, show 5*q/2/3%5 = 0 by omega, pow_zero, one_mul] at h
  change 2 * (9 * go (5*q/2/3/5) 3) = 5+q at h
  let t := go (5*q/2/3/5) 3
  refine ⟨t, by dsimp [t]; omega, by dsimp [t]; omega, ?_⟩
  have ht : 3*t-1 = 5*q/2/3/5 := by dsimp [t]; omega
  rw [ht]

/-- After the digits at 2 and 3. -/
def H1 : Prop := ∀ t : ℕ, 1 < t → (3*t-2).Prime → go (t-1) 2 ≠ t

/-- After the digits at 2, 3 and 5. -/
def H2 : Prop := ∀ t : ℕ, 0 < t → (18*t-5).Prime → go (3*t-1) 3 ≠ t

/-- For each remaining smaller prime, test only the prefixes that pass all lower digits.
The tail starts strictly after that prime. -/
def H3 : Prop :=
  let r := Nat.nth Nat.Prime
  let B (k : ℕ) := ∏ i ∈ range k, r i
  ∀ k b t : ℕ, 19 ≤ r k → r k < B k*t+b → (B k*t+b).Prime → r k*b < B k →
    (∀ j < k, b % r j ≠ 0 ∧ ((r k+b)%r j = 0 ↔ (r k*b/B j)%r j ≠ 0)) →
    go (r k*b) 0 * go t (k+1) ≠ r k + (B k*t+b)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a373848_R1.H1 := by
  intro h₂ h₅ hbig p q hp hq hlt h
  by_cases large : 19 ≤ p
  · obtain ⟨k, rfl⟩ : ∃ k, p = Nat.nth Nat.Prime k := ⟨_, (Nat.nth_count hp).symm⟩
    let r := Nat.nth Nat.Prime
    let B (k : ℕ) := ∏ i ∈ range k, r i
    let b := q % B k
    let t := q / B k
    have div : B k*t+b = q := Nat.div_add_mod _ _
    have hw : r k*b < B k := prime_window q k hq hlt h
    have test (j : ℕ) (hj : j < k) :
        b % r j ≠ 0 ∧ ((r k+b)%r j = 0 ↔ (r k*b/B j)%r j ≠ 0) := by
      have hd : B j * r j ∣ B k := by
        rw [show B j * r j = B (j+1) from (prod_range_succ r j).symm]
        exact prod_dvd_prod_of_subset _ _ _ (range_mono hj)
      have hlt' := (Nat.nth_strictMono Nat.infinite_setOfPred_prime hj).trans hlt
      exact passes_of_digit (Nat.prime_nth_prime j) hq hlt' hd (all_digits h j)
    have ht := hbig k b t large (by change r k < B k*t+b; rwa [div])
      (by change (B k*t+b).Prime; rwa [div]) hw test
    change go (r k*b) 0 * go t (k+1) ≠ r k + (B k*t+b) at ht
    rw [div] at ht
    exfalso
    apply ht
    have app := append_digits k 0 (r k*b) (r k*t) (by simpa only [Nat.zero_add] using hw)
    simp only [Nat.zero_add] at app
    have he : r k*q = r k*b + B k*(r k*t) := by
      calc
        r k*q = r k*(B k*t+b) := congrArg (r k * ·) div.symm
        _ = _ := by rw [Nat.mul_add, Nat.mul_left_comm, Nat.add_comm]
    change go (r k*q) 0 = r k+q at h
    rw [he, app, unfold_go (r k*t) k] at h
    change go (r k*b) 0 * (r k ^ (r k*t%r k) * go (r k*t/r k) (k+1)) = r k+q at h
    rwa [Nat.mul_mod_right, pow_zero, one_mul, Nat.mul_div_cancel_left _ hp.pos] at h
  have cases' : ∀ i : Fin 19, i.val.Prime →
      i.val = 2 ∨ i.val = 3 ∨ i.val = 5 ∨ i.val = 7 ∨ i.val = 11 ∨
      i.val = 13 ∨ i.val = 17 := by decide +kernel
  have small : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 :=
    cases' ⟨p, by omega⟩ hp
  rcases small with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · by_cases h3 : q = 3
    · omega
    obtain ⟨t, ht, e, hh⟩ := two_case q hq (by omega) h
    exact (h₂ t ht (e ▸ hq) hh).elim
  · have w := prime_window q 1 hq (by simpa using hlt) (by simpa using h)
    rw [prod1,
    Nat.nth_prime_one_eq_three] at w
    have hodd := Nat.odd_iff.mp (hq.odd_of_ne_two (by omega))
    omega
  · obtain ⟨t, ht, e, hh⟩ := five_case q hq hlt h
    exact (h₅ t ht (e ▸ hq) hh).elim
  · exact (exclude7 q hq hlt h).elim
  · exact (exclude11 q hq hlt h).elim
  · exact (exclude13 q hq hlt h).elim
  · exact (exclude17 q hq hlt h).elim

end OMA.R_oeis_a373848_R1_H1_R3
