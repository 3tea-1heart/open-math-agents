import OMAReductions.R_oeis_a380984_R1

/-!
A076850 on the odd exponents. Write x(n) = (5·10^(2n)+1)/3.

* An unconditional block estimate: more than h/2 distinct primes divide
  the h terms with 2h ≤ n < 3h. The maximum power of each prime is
  charged once. Every repeated power divides 10^(2d)−1 at a gap d.
* For prime values, a lower Bonferroni estimate and a separate
  simultaneous-divisibility estimate suffice. These are open inputs.
  The second concerns the whole sequence, including terms excluded by
  the small-prime sieve.
-/

namespace OMA.R_oeis_a380984_R1_H1_R1

open Finset

/-- Positive odd truncation of inclusion-exclusion for arbitrarily late blocks.
The jth sum counts incidences of j distinct small primes at one index. -/
def H1 : Prop :=
  let x : ℕ → ℕ := fun n => (5 * 10^(2*n) + 1) / 3
  let r := fun n : ℕ =>
    ((x n).primeFactors.filter fun p => p < 10^(n - Nat.log 10 n)).card
  ∀ B : ℕ, ∃ h > B, 0 <
    ∑ j ∈ range (2 * Nat.log 2 h + 1 + 1), (-1 : ℤ)^j *
      ∑ i ∈ range h, ((r (2*h+i)).choose j : ℤ)

/-- Only finitely many indices admit two distinct prime divisors above
the cutoff. There is no restriction here on other prime divisors. -/
def H2 : Prop :=
  let x : ℕ → ℕ := fun n => (5 * 10^(2*n) + 1) / 3
  {n : ℕ | ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧
    10^(n - Nat.log 10 n) ≤ p ∧ 10^(n - Nat.log 10 n) ≤ q ∧ p*q ∣ x n}.Finite

lemma exact_div (n : ℕ) : 3 * ((5 * 10^(2*n) + 1) / 3) = 5 * 10^(2*n) + 1 := by
  have h : 10 ^ (2*n) ≡ 1 [MOD 3] := by
    simpa using (show 10 ≡ 1 [MOD 3] by decide).pow (2*n)
  change 10 ^ (2*n) % 3 = 1 % 3 at h
  omega

lemma value {x : ℕ → ℕ} (hx : ∀ n, 3 * x n = 5 * 10^(2*n) + 1)
    {n : ℕ} (hn : 0 < n) :
    10^(2*n) < x n ∧ x n < 10^(2*n+1) ∧ x n % 4 = 3 := by
  have div : 4 ∣ 10^(2*n) := by
    rw [pow_mul]
    exact dvd_trans (by decide : 4 ∣ 10^2) (dvd_pow_self _ hn.ne')
  have pos : 0 < (10:ℕ)^(2*n) := by positivity
  have := hx n
  rw [pow_succ]
  omega

lemma survives (r : ℕ → ℕ) (h J : ℕ)
    (good : 0 < ∑ j ∈ range (2*J+1+1), (-1 : ℤ)^j *
      ∑ i ∈ range h, ((r (2*h+i)).choose j : ℤ)) :
    ∃ i < h, r (2*h+i) = 0 := by
  simp only [Finset.mul_sum] at good
  rw [sum_comm] at good
  by_contra! bad
  apply good.not_ge
  apply sum_nonpos
  intro i hi
  obtain ⟨v, hv⟩ := Nat.exists_eq_succ_of_ne_zero (bad i (mem_range.mp hi))
  rw [hv, Int.alternating_sum_range_choose_eq_choose, pow_succ,
    pow_mul, show (-1 : ℤ)^2 = 1 by decide, one_pow]
  simp

lemma cutoff (n : ℕ) (hn : 0 < n) : 2*n+1 ≤ (n - Nat.log 10 n)*3 := by
  have aux (m : ℕ) : 3*m+1 ≤ 10^m := by
    induction m with
    | zero => decide
    | succ m ih => rw [pow_succ]; omega
  have := (aux (Nat.log 10 n)).trans (Nat.pow_log_le_self 10 hn.ne')
  omega

/-- A number below the cube of its least allowed factor is prime or semiprime. -/
lemma two_primes {n z : ℕ} (hn : 1 < n) (small : n < z ^ 3)
    (large : ∀ p ∈ n.primeFactors, z ≤ p) (comp : ¬n.Prime) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p * q := by
  have pos : 0 < n := by omega
  have rough {d : ℕ} (hb : d ≠ 1) (dv : d ∣ n) : z ≤ d := by
    obtain ⟨p, hp, pd⟩ := Nat.exists_prime_and_dvd hb
    exact (large p (Nat.mem_primeFactors.mpr ⟨hp, pd.trans dv, pos.ne'⟩)).trans
      (Nat.le_of_dvd (Nat.pos_of_dvd_of_pos dv pos) pd)
  obtain ⟨p, hp, q, eq⟩ := Nat.exists_prime_and_dvd hn.ne'
  refine ⟨p, q, hp, ?_, eq⟩
  have qne : q ≠ 1 := by rintro rfl; rw [mul_one] at eq; exact comp (eq ▸ hp)
  by_contra bad
  obtain ⟨r, hr, s, qs⟩ := Nat.exists_prime_and_dvd qne
  have sne : s ≠ 1 := by rintro rfl; rw [mul_one] at qs; exact bad (qs ▸ hr)
  have qp : q ∣ n := eq.symm ▸ dvd_mul_left q p
  have pz := rough hp.ne_one (show p ∣ n from ⟨q, eq⟩)
  have rz := rough hr.ne_one ((show r ∣ q from ⟨s, qs⟩).trans qp)
  have sz := rough sne ((show s ∣ q by rw [qs]; exact dvd_mul_left _ _).trans qp)
  apply small.not_ge
  rw [eq, qs, show z ^ 3 = z * (z*z) by ring]
  exact Nat.mul_le_mul pz (Nat.mul_le_mul rz sz)

lemma factors_eq {n : ℕ} (hn : 0 < n) {s : Finset ℕ} (sub : n.primeFactors ⊆ s) :
    (∏ p ∈ s, p ^ n.factorization p) = n := by
  have eq := Nat.prod_factorization_pow_eq_self hn.ne'
  change (∏ p ∈ n.factorization.support, p ^ n.factorization p) = n at eq
  rw [Nat.support_factorization] at eq
  refine (prod_subset sub ?_).symm.trans eq
  intro p _ hp
  have z : n.factorization p = 0 := by
    rw [← Nat.support_factorization] at hp
    exact not_ne_iff.mp (fun bad => hp (Finsupp.mem_support_iff.mpr bad))
  rw [z, pow_zero]

lemma factors_le {n : ℕ} (hn : 0 < n) (s : Finset ℕ) :
    (∏ p ∈ s, p ^ n.factorization p) ≤ n := by
  have bigger : n.primeFactors ⊆ n.primeFactors ∪ s := subset_union_left
  refine le_trans ?_ (factors_eq hn bigger).le
  apply prod_le_prod_of_subset_of_one_le subset_union_right (fun _ _ => Nat.zero_le _)
  intro p hp h
  have pr := Nat.prime_of_mem_primeFactors ((mem_union.mp hp).resolve_right h)
  exact Nat.one_le_pow _ _ pr.pos

lemma sum_shift_le (f g : ℕ → ℕ) (h : ℕ) (bound : ∀ i < h, g i < h)
    (inj : ∀ i j : ℕ, i < h → j < h → g i = g j → i = j) :
    (∑ i ∈ range h, f (g i)) ≤ ∑ i ∈ range h, f i := by
  have hi : Set.InjOn g ↑(range h) :=
    fun i a j b => inj i j (mem_range.mp a) (mem_range.mp b)
  rw [← sum_image hi]
  apply sum_le_sum_of_subset
  intro i hi
  obtain ⟨j, hj, rfl⟩ := mem_image.mp hi
  exact mem_range.mpr (bound j (mem_range.mp hj))

/-- For each prime, charge its maximum valuation once. Charge the others
to the two possible directions from the maximizing index. -/
lemma charge {h : ℕ} (pos : 0 < h) (v w : ℕ → ℕ)
    (rep : ∀ i j : ℕ, i < j → j < h → min (v i) (v j) ≤ w (j-i)) :
    ∃ i < h, (∑ j ∈ range h, v j) ≤ v i + 2*(∑ d ∈ range h, w d) := by
  obtain ⟨i, hi, mx⟩ := exists_max_image (range h) v ⟨0, mem_range.mpr pos⟩
  have ih := mem_range.mp hi
  let r := fun j : ℕ => if i ≤ j then j-i else j+h-i
  let l := fun j : ℕ => if j ≤ i then i-j else i+h-j
  have sr := sum_shift_le w r h (by intro j hj; unfold r; split <;> omega)
    (by intro j k hj hk; unfold r; split <;> split <;> omega)
  have sl := sum_shift_le w l h (by intro j hj; unfold l; split <;> omega)
    (by intro j k hj hk; unfold l; split <;> split <;> omega)
  refine ⟨i, ih, ?_⟩
  calc
    _ ≤ ∑ j ∈ range h, ((if i = j then v j else 0) + w (r j) + w (l j)) := by
      apply sum_le_sum
      intro j hj
      have jh := mem_range.mp hj
      have le := mx j hj
      rcases lt_trichotomy i j with a | a | a
      · have b := rep i j a jh
        rw [min_eq_right le] at b
        rw [show r j = j-i from if_pos a.le]
        omega
      · subst j
        rw [if_pos rfl]
        omega
      · have b := rep j i a ih
        rw [min_eq_left le] at b
        rw [show l j = i-j from if_pos a.le]
        omega
    _ ≤ _ := by
      rw [sum_add_distrib, sum_add_distrib]
      simp only [sum_ite_eq, if_pos hi]
      omega

/-- A size versus overlap estimate for arbitrary finite families. -/
lemma product_bound {h A : ℕ} (pos : 0 < h) (x y : ℕ → ℕ)
    (hx : ∀ i < h, 0 < x i ∧ x i ≤ A)
    (hy : ∀ d < h, 0 < y d)
    (gaps : ∀ i j : ℕ, i < j → j < h → ∀ m : ℕ, m ∣ x i → m ∣ x j → m ∣ y (j-i)) :
    let S := (range h).biUnion fun i => (x i).primeFactors
    (∏ i ∈ range h, x i) ≤ A^S.card * (∏ d ∈ range h, y d)^2 := by
  let S := (range h).biUnion fun i => (x i).primeFactors
  have decomp (i : ℕ) (hi : i ∈ range h) :
      x i = ∏ p ∈ S, p ^ (x i).factorization p := by
    apply (factors_eq (hx i (mem_range.mp hi)).1 _).symm
    exact fun _ mem => mem_biUnion.mpr ⟨i, hi, mem⟩
  have per (p : ℕ) (mem : p ∈ S) :
      (∏ i ∈ range h, p ^ (x i).factorization p) ≤ A *
        (∏ d ∈ range h, p ^ (y d).factorization p)^2 := by
    obtain ⟨j, _, jp⟩ := mem_biUnion.mp mem
    have pr := Nat.prime_of_mem_primeFactors jp
    let v := fun i => (x i).factorization p
    let w := fun d => (y d).factorization p
    have rep (i j : ℕ) (lt : i < j) (jh : j < h) : min (v i) (v j) ≤ w (j-i) := by
      apply (pr.pow_dvd_iff_le_factorization (hy _ (by omega)).ne').mp
      apply gaps i j lt jh
      · exact (pr.pow_dvd_iff_le_factorization (hx i (by omega)).1.ne').mpr (min_le_left _ _)
      · exact (pr.pow_dvd_iff_le_factorization (hx j jh).1.ne').mpr (min_le_right _ _)
    obtain ⟨i, ih, total⟩ := charge pos v w rep
    have one : p ^ v i ≤ A :=
      (Nat.le_of_dvd (hx i ih).1 ((pr.pow_dvd_iff_le_factorization (hx i ih).1.ne').mpr
        le_rfl)).trans (hx i ih).2
    rw [prod_pow_eq_pow_sum, prod_pow_eq_pow_sum]
    refine (Nat.pow_le_pow_right pr.pos total).trans ?_
    rw [pow_add, mul_comm 2, pow_mul]
    exact Nat.mul_le_mul_right _ one
  calc
    _ = ∏ i ∈ range h, ∏ p ∈ S, p ^ (x i).factorization p := prod_congr rfl decomp
    _ = ∏ p ∈ S, ∏ i ∈ range h, p ^ (x i).factorization p := prod_comm
    _ ≤ ∏ p ∈ S, A * (∏ d ∈ range h, p ^ (y d).factorization p)^2 :=
      prod_le_prod (fun _ _ => Nat.zero_le _) per
    _ = A^S.card * (∏ d ∈ range h, ∏ p ∈ S, p ^ (y d).factorization p)^2 := by
      rw [prod_mul_distrib, prod_const, prod_pow, prod_comm (s := S)]
    _ ≤ A^S.card * (∏ d ∈ range h, y d)^2 := by
      apply Nat.mul_le_mul_left
      apply Nat.pow_le_pow_left
      exact prod_le_prod (fun _ _ => Nat.zero_le _)
        (fun d hd => factors_le (hy d (mem_range.mp hd)) S)

lemma common_gap {x : ℕ → ℕ} (hx : ∀ n, 3 * x n = 5 * 10^(2*n) + 1)
    {k l m : ℕ} (lt : k < l) (a : m ∣ x k) (b : m ∣ x l) :
    m ∣ 10^(2*(l-k)) - 1 := by
  have same : 10^(2*l) = 10^(2*k)*10^(2*(l-k)) := by
    rw [← pow_add, ← mul_add, Nat.add_sub_of_le lt.le]
  have eq : 3 * x k * 10 ^ (2*(l-k)) + 1 = 3 * x l + 10 ^ (2*(l-k)) := by
    rw [hx, hx, same]
    ring
  rw [show 10 ^ (2*(l-k)) - 1 = 3 * x k * 10 ^ (2*(l-k)) - 3 * x l by omega]
  exact Nat.dvd_sub (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right a _) _)
    (dvd_mul_of_dvd_right b _)

/-- A lower bound for the full union before sieving. -/
lemma linear {x : ℕ → ℕ} (hx : ∀ n, 3 * x n = 5 * 10^(2*n) + 1)
    (h : ℕ) (ph : 0 < h) :
    h < 2 * ((range h).biUnion fun i => (x (2*h+i)).primeFactors).card := by
  let X := fun i : ℕ => x (2*h+i)
  let y := fun d : ℕ => if d = 0 then 1 else (10 : ℕ)^(2*d)-1
  let S := (range h).biUnion fun i => (X i).primeFactors
  have vis (i : ℕ) := value hx (by omega : 0 < 2*h+i)
  have hb (i : ℕ) (ih : i < h) : 0 < X i ∧ X i ≤ 10^(6*h) :=
    ⟨(Nat.zero_le _).trans_lt (vis i).1, (vis i).2.1.le.trans
      (Nat.pow_le_pow_right (by decide) (by omega))⟩
  have hy (d : ℕ) (_ : d < h) : 0 < y d := by
    unfold y
    split
    · exact Nat.zero_lt_one
    · have : 1 < (10:ℕ)^(2*d) := by
        simpa only [pow_zero] using Nat.pow_lt_pow_right (by decide : 1 < 10)
          (by omega : 0 < 2*d)
      omega
  have gaps (i j : ℕ) (lt : i < j) (_ : j < h) (m : ℕ)
      (a : m ∣ X i) (b : m ∣ X j) : m ∣ y (j-i) := by
    have gap := common_gap hx (by omega : 2*h+i < 2*h+j) a b
    rw [show 2*h+j-(2*h+i) = j-i by omega] at gap
    simpa only [y, if_neg (by omega : j-i ≠ 0)] using gap
  have low (i : ℕ) (_ : i ∈ range h) : 10^(2*(2*h+i)) < X i := (vis i).1
  have upper := product_bound ph X y hb hy gaps
  have lower := prod_lt_prod_of_nonempty (fun i _ => by positivity) low
    ⟨0, mem_range.mpr ph⟩
  have corr : (∏ d ∈ range h, y d) ≤ ∏ d ∈ range h, (10 : ℕ)^(2*d) := by
    apply prod_le_prod (fun _ _ => Nat.zero_le _)
    intro d _
    unfold y
    split
    · exact Nat.one_le_pow _ _ (by decide)
    · exact Nat.sub_le _ _
  have big : (∏ i ∈ range h, (10:ℕ)^(2*(2*h+i))) <
      (10^(6*h))^S.card * (∏ d ∈ range h, (10:ℕ)^(2*d))^2 :=
    lower.trans_le (upper.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left corr 2)))
  rw [prod_pow_eq_pow_sum, prod_pow_eq_pow_sum, ← pow_mul, ← pow_mul, ← pow_add] at big
  have exp := (Nat.pow_lt_pow_iff_right (by decide : 1 < 10)).mp big
  simp only [mul_add, sum_add_distrib, sum_const, card_range, smul_eq_mul] at exp
  have sum : (∑ j ∈ range h, 2*j) ≤ h*h := by
    rw [← Finset.mul_sum, mul_comm, sum_range_id_mul_two]
    exact Nat.mul_le_mul_left h (Nat.sub_le _ _)
  change h < 2*S.card
  apply Nat.lt_of_mul_lt_mul_left (a := 3*h)
  nlinarith only [sum, exp]

theorem main : H1 → H2 → OMA.R_oeis_a380984_R1.H1 := by
  intro sieve rare
  let x : ℕ → ℕ := fun n => (5 * 10^(2*n) + 1) / 3
  let r := fun n : ℕ =>
    ((x n).primeFactors.filter fun p => p < 10^(n - Nat.log 10 n)).card
  let bad := {n : ℕ | ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧
    10^(n - Nat.log 10 n) ≤ p ∧ 10^(n - Nat.log 10 n) ≤ q ∧ p*q ∣ x n}
  change bad.Finite at rare
  obtain ⟨b, bound⟩ := rare.bddAbove
  apply Set.infinite_iff_exists_gt.mpr
  intro B
  obtain ⟨h, hb, good⟩ := sieve (b+B)
  obtain ⟨i, _, hi⟩ := survives r h (Nat.log 2 h) good
  let n := 2*h+i
  have nb : b+B < n := by unfold n; omega
  have pos : 0 < n := by omega
  let z := 10^(n - Nat.log 10 n)
  have large (p : ℕ) (hp : p ∈ (x n).primeFactors) : z ≤ p := by
    by_contra! lt
    have mem : p ∈ (x n).primeFactors.filter (fun q => q < z) :=
      mem_filter.mpr ⟨hp, lt⟩
    exact (card_pos.mpr ⟨p, mem⟩).ne' hi
  obtain ⟨lo, up, rem⟩ := value (x := x) exact_div pos
  have one : 1 < x n := (Nat.one_le_pow _ _ (by decide : 0 < 10)).trans_lt lo
  have small : x n < z^3 := by
    unfold z
    rw [← pow_mul]
    exact up.trans_le (Nat.pow_le_pow_right (by decide) (cutoff n pos))
  have pr : (x n).Prime := by
    by_contra comp
    obtain ⟨p, q, hp, hq, eq⟩ := two_primes one small large comp
    have ne : p ≠ q := by
      rintro rfl
      rw [eq, Nat.mul_mod] at rem
      have nsq : ∀ a : Fin 4, (a.val*a.val)%4 ≠ 3 := by decide
      exact nsq ⟨_, Nat.mod_lt p (by decide)⟩ rem
    have pd : p ∣ x n := ⟨q, eq⟩
    have qd : q ∣ x n := by rw [eq]; exact dvd_mul_left _ _
    have pn := large p (Nat.mem_primeFactors.mpr ⟨hp, pd, by omega⟩)
    have qn := large q (Nat.mem_primeFactors.mpr ⟨hq, qd, by omega⟩)
    have hit : n ∈ bad := ⟨p, q, hp, hq, ne, pn, qn, eq ▸ dvd_refl _⟩
    have : n ≤ b := bound hit
    omega
  have same : (10^(2*n+1)+2)/6 = x n := by
    rw [pow_succ]
    have eq : 3 * x n = 5 * 10^(2*n) + 1 := exact_div _
    omega
  exact ⟨2*n+1, ⟨by omega, same.symm ▸ pr⟩, by omega⟩

end OMA.R_oeis_a380984_R1_H1_R1
