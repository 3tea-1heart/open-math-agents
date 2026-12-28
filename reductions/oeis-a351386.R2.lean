import OMAStatements.S_oeis_a351386

/-!
# Testing Rejmer's rule from an earlier, shorter word

Credit @PythonProgrammer77. Source OEIS A351386 and Jarosław Grytczuk,
arXiv:2003.02887 §4.4. The paper allows only upper-half switches.
Use @survexman's frozen prime window (note 876233), and the single-prime
criterion in @mikaeldusenne's notes 750943 and 750985. Compare the
middle-band cancellation of @parton69 in the first reduction.

The new split forgets **all** signs on primes above a cutoff r.
If (r+1)^2 > n then each remaining nonsmooth term has one large
prime p and a cofactor at most r. The entire group costs only the
absolute value of a short initial sum. In particular, after 255
the main estimate uses just the word of length 2 floor(n/13).
The other cost has cofactors at most 12 and uses only length 24.
-/

namespace OMA.R_oeis_a351386_R2
open OMA.S_oeis_a351386 Finset

/-- Short initial range with the exact combined budget. -/
def H1 : Prop :=
  ∀ n : ℕ, 4 ≤ n → n < 256 → Even n →
    let r := max n.sqrt (n/13)
    ∀ f, state (min (2*r) (n-1) - 1) = some f →
      |(∑ i ∈ Icc 1 n with (∀ q ∈ i.primeFactorsList, q ≤ r), (if digit f i then (1 : ℤ) else -1))| +
        (∑ p ∈ ((Icc (r+1) (n/2)).filter Nat.Prime), |(∑ i ∈ Icc 1 (n / p), (if digit f i then (1 : ℤ) else -1))|)
            ≤ (((Icc (n/2+1) n).filter Nat.Prime).card : ℤ)

/-- Cost of integers all of whose prime factors are at most floor(n/13). -/
def H2 : Prop :=
  ∀ n : ℕ, 256 ≤ n → Even n →
    let r := n/13
    ∀ f, state (2*r-1) = some f →
      3 * |(∑ i ∈ Icc 1 n with (∀ q ∈ i.primeFactorsList, q ≤ r), (if digit f i then (1 : ℤ) else -1))|
          ≤ (((Icc (n/2+1) n).filter Nat.Prime).card : ℤ)

/-- Bound for ordinary prime counts with weights from a fixed short word. -/
def H3 : Prop :=
  ∀ n : ℕ, 256 ≤ n → Even n →
    let r := n/13
    ∀ f, state 23 = some f →
      3 * (∑ p ∈ ((Icc (r+1) (n/2)).filter Nat.Prime),
          |(∑ i ∈ Icc 1 (n / p), (if digit f i then (1 : ℤ) else -1))|)
        ≤ 2 * (((Icc (n/2+1) n).filter Nat.Prime).card : ℤ)

lemma same {f g : ℕ → Bool} {i : ℕ} (h : ∀ q ∈ i.primeFactorsList, f q = g q) :
    digit f i = digit g i := by
  unfold digit
  rw [List.filter_congr (p := fun q => decide (f q = false))
    (q := fun q => decide (g q = false)) (l := i.primeFactorsList)
    (fun q hq => by rw [h q hq])]

lemma one_prime (f : ℕ → Bool) {p : ℕ} (hp : p.Prime) :
    digit f p = f p := by
  cases e : f p <;> simp [digit, Nat.primeFactorsList_prime hp, e]

lemma product (f : ℕ → Bool) {p k : ℕ} (hp : p.Prime) (hk : 0 < k) :
    (if digit f (k*p) then (1 : ℤ) else -1) = (if digit f p then (1 : ℤ) else -1) * (if digit f k then (1 : ℤ) else -1) := by
  rw [Nat.mul_comm, one_prime f hp]
  have e := Nat.perm_primeFactorsList_mul hp.ne_zero hk.ne'
  rw [Nat.primeFactorsList_prime hp] at e
  have a := (e.filter (fun q => decide (f q = false))).length_eq
  unfold digit
  rw [a]
  cases v : f p <;>
    by_cases d : Even (k.primeFactorsList.filter (fun q => !f q)).length <;>
    simp [v, Nat.even_add_one, ← Nat.not_even_iff_odd, d]

lemma group_sum (f : ℕ → Bool) (n : ℕ) {p : ℕ} (hp : p.Prime) :
    (∑ i ∈ Icc 1 n with p ∣ i, (if digit f i then (1 : ℤ) else -1)) = (if digit f p then (1 : ℤ) else -1) *
        (∑ i ∈ Icc 1 (n / p), (if digit f i then (1 : ℤ) else -1)) := by
  rw [mul_sum]
  symm
  refine sum_bij (fun k _ => k*p) ?_ ?_ ?_ ?_
  · intro k hk
    obtain ⟨hk,ub⟩ := mem_Icc.mp hk
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hk hp.pos,
      (Nat.le_div_iff_mul_le hp.pos).mp ub⟩, dvd_mul_left p k⟩
  · intro k _ l _ he
    exact Nat.eq_of_mul_eq_mul_right hp.pos he
  · intro i hi
    obtain ⟨hi, k, rfl⟩ := mem_filter.mp hi
    obtain ⟨low,up⟩ := mem_Icc.mp hi
    have hk : 1 ≤ k := by by_contra! z; simp [show k=0 by omega] at low
    exact ⟨k,mem_Icc.mpr ⟨hk,(Nat.le_div_iff_mul_le hp.pos).mpr
      (by rwa [Nat.mul_comm])⟩, Nat.mul_comm _ _⟩
  · intro k hk
    exact (product f hp (mem_Icc.mp hk).1).symm

lemma one_large {n r i p q : ℕ} (hs : n < (r+1)*(r+1)) (hi : i ∈ Icc 1 n)
    (ap : r < p) (aq : r < q) (hp : p.Prime) (hq : q.Prime)
    (dp : p ∣ i) (dq : q ∣ i) : p = q := by
  obtain ⟨k, rfl⟩ := dp
  rcases hq.dvd_mul.mp dq with h|h
  · exact ((Nat.dvd_prime hp).mp h |>.resolve_left hq.ne_one).symm
  · obtain ⟨a,b⟩ := mem_Icc.mp hi
    have hk : 0 < k := Nat.pos_of_ne_zero (by intro z; simp [z] at a)
    have u : (r+1)*(r+1) ≤ p*k := Nat.mul_le_mul ap (aq.trans_le (Nat.le_of_dvd hk h))
    omega

lemma partition (f : ℕ → Bool) {n r : ℕ} (hs : n < (r+1)*(r+1)) :
    (∑ i ∈ Icc 1 n, (if digit f i then (1 : ℤ) else -1)) = (∑ i ∈ Icc 1 n with (∀ q ∈ i.primeFactorsList, q ≤ r), (if digit f i then (1 : ℤ) else -1))
        + ∑ p ∈ ((Icc (r+1) n).filter Nat.Prime), (if digit f p then (1 : ℤ) else -1) *
        (∑ i ∈ Icc 1 (n / p), (if digit f i then (1 : ℤ) else -1)) := by
  have e :
      (∑ p ∈ ((Icc (r+1) n).filter Nat.Prime), (if digit f p then (1 : ℤ) else -1) *
      (∑ i ∈ Icc 1 (n / p), (if digit f i then (1 : ℤ) else -1))) =
      ∑ p ∈ ((Icc (r+1) n).filter Nat.Prime), ∑ i ∈ Icc 1 n with p ∣ i, (if digit f i then (1 : ℤ) else -1) := by
    refine sum_congr rfl fun p hp => ?_
    exact (group_sum f n (mem_filter.mp hp).2).symm
  rw [e, sum_filter]
  simp_rw [sum_filter (p := fun i => _ ∣ i)]
  rw [sum_comm (s := ((Icc (r+1) n).filter Nat.Prime)), ← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  have pos : i ≠ 0 := Nat.ne_of_gt (mem_Icc.mp hi).1
  by_cases small : ∀ q ∈ i.primeFactorsList, q ≤ r
  · rw [if_pos small, sum_eq_zero]
    · simp
    intro p hp
    obtain ⟨hp,pp⟩ := mem_filter.mp hp
    refine if_neg fun d => ?_
    have := small p ((Nat.mem_primeFactorsList pos).mpr ⟨pp,d⟩)
    have := (mem_Icc.mp hp).1
    omega
  · rw [if_neg small,zero_add]
    push Not at small
    obtain ⟨p,pm,pl⟩ := small
    obtain ⟨pp,dp⟩ := (Nat.mem_primeFactorsList pos).mp pm
    have h : p ∈ ((Icc (r+1) n).filter Nat.Prime) := mem_filter.mpr ⟨mem_Icc.mpr
      ⟨pl,(Nat.le_of_dvd (mem_Icc.mp hi).1 dp).trans (mem_Icc.mp hi).2⟩,pp⟩
    rw [sum_eq_single_of_mem p h]
    · rw [if_pos dp]
    intro q hq ne
    obtain ⟨hq,pq⟩ := mem_filter.mp hq
    exact if_neg fun d => ne (one_large hs hi (mem_Icc.mp hq).1 pl pq pp d dp)

lemma large_tail (f : ℕ → Bool) {n r : ℕ} (hr : r ≤ n/2)
    (hs : n < (r+1)*(r+1)) :
    |(∑ i ∈ Icc 1 n, (if digit f i then (1 : ℤ) else -1)) - (∑ p ∈ ((Icc (n/2+1) n).filter Nat.Prime), (if digit f p then (1 : ℤ) else -1))| ≤ |(∑ i ∈ Icc 1 n with (∀ q ∈ i.primeFactorsList, q ≤ r), (if digit f i then (1 : ℤ) else -1))| +
        (∑ p
        ∈ ((Icc (r+1) (n/2)).filter Nat.Prime), |(∑ i ∈ Icc 1 (n / p), (if digit f i then (1 : ℤ) else -1))|) := by
  have set1 : ((Icc (r+1) n).filter Nat.Prime).filter (fun p => p ≤ n/2) = ((Icc (r+1) (n/2)).filter Nat.Prime) := by
    ext p; by_cases a : p.Prime <;> simp [a]; omega
  have set2 : ((Icc (r+1) n).filter Nat.Prime).filter (fun p => ¬p ≤ n/2) = ((Icc (n/2+1) n).filter Nat.Prime) := by
    ext p; by_cases a : p.Prime <;> simp [a]; omega
  have hW : (∑ p ∈ ((Icc (n/2+1) n).filter Nat.Prime), (if digit f p then (1 : ℤ) else -1) *
      (∑ i ∈ Icc 1 (n / p),
      (if digit f i then (1 : ℤ) else -1))) =
      ∑ p ∈ ((Icc (n/2+1) n).filter Nat.Prime), (if digit f p then (1 : ℤ) else -1) := by
    refine sum_congr rfl fun p hp => ?_
    obtain ⟨h,pr⟩ := mem_filter.mp hp
    obtain ⟨lo,up⟩ := mem_Icc.mp h
    have d : n / p = 1 := by
      have h₁ := (Nat.le_div_iff_mul_le pr.pos).2
        (show 1 * p ≤ n by simpa using up)
      have h₂ := (Nat.div_lt_iff_lt_mul pr.pos).2 (show n < 2*p by omega)
      omega
    simp [d,digit]
  rw [partition f hs, ← sum_filter_add_sum_filter_not ((Icc (r+1) n).filter Nat.Prime) (fun p => p ≤ n/2),
    set1, set2, hW, ← add_assoc, add_sub_cancel_right]
  apply (abs_add_le _ _).trans
  apply add_le_add le_rfl
  refine (abs_sum_le_sum_abs _ _).trans ?_
  apply le_of_eq
  refine sum_congr rfl fun p _ => ?_
  rw [abs_mul]
  split <;> simp

lemma find_sign (f : ℕ → Bool) {n r : ℕ} (hr : r ≤ n/2)
    (hs : n < (r+1)*(r+1)) (bound : |(∑ i ∈ Icc 1 n with (∀ q ∈ i.primeFactorsList, q ≤ r), (if digit f i then (1 : ℤ) else -1))| +
        (∑ p ∈ ((Icc (r+1) (n/2)).filter Nat.Prime), |(∑ i ∈ Icc 1 (n / p), (if digit f i then (1 : ℤ) else -1))|)
        ≤ (((Icc (n/2+1) n).filter Nat.Prime).card : ℤ))
    (e : ℤ) (he : e=1 ∨ e= -1) (ht : (∑ i ∈ Icc 1 n, (if digit f i then (1 : ℤ) else -1)) = 2*e) :
    ∃ p ∈ ((Icc (n/2+1) n).filter Nat.Prime), (if digit f p then (1 : ℤ) else -1) = e := by
  by_contra! none
  have h : (
      ∑ p ∈ ((Icc (n/2+1) n).filter Nat.Prime), (if digit f p then (1 : ℤ) else -1)) = (((Icc (n/2+1) n).filter Nat.Prime).card : ℤ)*(-e) := by
    have hh : ∀ p ∈ ((Icc (n/2+1) n).filter Nat.Prime), (if digit f p then (1 : ℤ) else -1) = -e := by
      intro p hp
      have := none p hp
      by_cases a : digit f p = true <;> simp only [a, if_true, if_false, Bool.false_eq_true] at this ⊢ <;> omega
    rw [sum_congr rfl hh, sum_const, nsmul_eq_mul]
  have z := (large_tail f hr hs).trans bound
  rw [ht,h] at z
  rw [abs_le] at z
  rcases he with h|h <;> rw [h] at z <;> simp only [neg_neg, mul_neg, mul_one] at z <;> omega

lemma share_cost {n r L : ℕ} {f g : ℕ → Bool}
    (low : ∀ p ∈ ((Icc (r+1) (n/2)).filter Nat.Prime), n / p ≤ L) (sameOn : ∀ i, i ≤ L → f i = g i) :
    (∑ p ∈ ((Icc (r+1) (n/2)).filter Nat.Prime), |(∑ i ∈ Icc 1 (n / p), (if digit f i then (1 : ℤ) else -1))|) =
        (∑ p
        ∈ ((Icc (r+1) (n/2)).filter Nat.Prime), |(∑ i ∈ Icc 1 (n/p), (if digit g i then (1 : ℤ) else -1))|) := by
  refine sum_congr rfl fun p hp => ?_
  congr 1
  refine sum_congr rfl fun i hi => ?_
  obtain ⟨a,b⟩ := mem_Icc.mp hi
  have s : digit f i = digit g i := by
    exact same fun q hq => sameOn q ((Nat.le_of_dvd a (Nat.dvd_of_mem_primeFactorsList hq)).trans
      (b.trans (low p hp)))
  rw [s]

lemma share_smooth {n r : ℕ} {f g : ℕ → Bool}
    (sameOn : ∀ i, i ≤ r → f i = g i) :
    (∑ i ∈ Icc 1 n with (∀ q ∈ i.primeFactorsList, q ≤ r),
        (if digit f i then (1 : ℤ) else -1)) =
        (∑ i ∈ Icc 1 n with (∀ q ∈ i.primeFactorsList, q ≤ r), (if digit g i then (1 : ℤ) else -1)) := by
  refine sum_congr rfl fun i hi => ?_
  have s : digit f i = digit g i := same fun q hq => sameOn q ((mem_filter.mp hi).2 q hq)
  rw [s]

lemma cost (h1 : H1) (h2 : H2) (h3 : H3) {n : ℕ}
    (lo : 4 ≤ n) (ev : Even n) (f : ℕ → Bool)
    (hist : ∀ t, 1 ≤ t → t < n → ∃ g, state (t-1) = some g ∧
      ∀ i, 2*i ≤ t ∨ t=n-1 → f i=g i) :
    let r := max n.sqrt (n/13)
    |(∑ i ∈ Icc 1 n with (∀ q ∈ i.primeFactorsList, q ≤ r), (if digit f i then (1 : ℤ) else -1))| +
        (∑ p ∈ ((Icc (r+1) (n/2)).filter Nat.Prime), |(∑ i ∈ Icc 1 (n / p), (if digit f i then (1 : ℤ) else -1))|)
        ≤ (((Icc (n/2+1) n).filter Nat.Prime).card : ℤ) := by
  intro r
  have hs : n < (r+1)*(r+1) :=
    (Nat.lt_succ_sqrt n).trans_le (Nat.mul_le_mul (by unfold r; omega) (by unfold r; omega))
  have hpos : 1 ≤ r := by by_contra!; interval_cases r; omega
  obtain ⟨g,hg,eq⟩ := hist (min (2*r) (n-1)) (by omega) (by omega)
  have ef : ∀ i, i ≤ r → f i = g i := fun i hi => eq i (by omega)
  rw [share_smooth (n:=n) ef]
  by_cases small : n < 256
  · have lim : ∀ p ∈ ((Icc (r+1) (n/2)).filter Nat.Prime), n / p ≤ r := by
      intro p hp
      obtain ⟨a,b⟩ := mem_filter.mp hp
      have lt : n / p < r+1 := (Nat.div_lt_iff_lt_mul b.pos).mpr
        (hs.trans_le (Nat.mul_le_mul_left _ (mem_Icc.mp a).1))
      omega
    rw [share_cost lim ef]
    exact h1 n lo small ev g hg
  · have hi : 256 ≤ n := by omega
    have hroot : n.sqrt ≤ n/13 := by
      have := Nat.sqrt_le n
      by_contra! h
      have e : 13*n.sqrt > n := by omega
      have d : 13 < n.sqrt := by omega
      nlinarith
    have er : r = n/13 := max_eq_right hroot
    rw [show min (2*r) (n-1) = 2*r by omega] at hg
    obtain ⟨a,ha,ea⟩ := hist 24 (by decide) (by omega)
    have lim : ∀ p ∈ ((Icc (r+1) (n/2)).filter Nat.Prime), n / p ≤ 12 := by
      intro p hp
      obtain ⟨b,c⟩ := mem_filter.mp hp
      have := (mem_Icc.mp b).1
      have z : n / p < 13 := (Nat.div_lt_iff_lt_mul c.pos).2 (show n < 13*p by omega)
      omega
    rw [share_cost lim (g:=a) (f:=f) (fun i h => ea i (by omega))]
    rw [er] at hg ⊢
    have a1 := h2 n hi ev g hg
    have a2 := h3 n hi ev a ha
    omega

lemma discrepancy (f : ℕ → Bool) (n : ℕ) :
    (∑ i ∈ Icc 1 n, (if digit f i then (1 : ℤ) else -1)) = 2 * (ones f n : ℤ) - n := by
  have h (i : ℕ) : (if digit f i then (1 : ℤ) else -1) = (if digit f i then (2 : ℤ) else 0) - 1 := by
    cases v : digit f i <;> simp
  simp_rw [h]
  rw [sum_sub_distrib, ← sum_filter]
  simp [ones,mul_comm]

lemma switch (f : ℕ → Bool) {n p : ℕ} (hp : p.Prime)
    (pm : p ≤ n) (big : n < 2*p) (e : ℤ) (ht : (∑ i ∈ Icc 1 n,
        (if digit f i then (1 : ℤ) else -1)) = 2*e) (he : (if digit f p then (1 : ℤ) else -1) = e) :
    Balanced (flip f p) n := by
  let g := flip f p
  have h : ∀ i ∈ Icc 1 n, (if digit g i then (1 : ℤ) else -1) =
      (if digit f i then (1 : ℤ) else -1) - if i=p then 2*e else 0 := by
    intro i hi
    by_cases eq : i=p
    · subst i
      rw [if_pos rfl, he, one_prime g hp]
      rw [one_prime f hp] at he
      unfold g OMA.S_oeis_a351386.flip
      rw [Function.update_self]
      cases z : f p <;> simp [z] at he ⊢ <;> omega
    · have v : digit g i = digit f i := by
        apply same
        intro q hq
        have ne : q ≠ p := by
          rintro rfl
          obtain ⟨k,hk⟩ := Nat.dvd_of_mem_primeFactorsList hq
          obtain ⟨l,u⟩ := mem_Icc.mp hi
          have lt : k < 2 := by
            by_contra! z
            have := Nat.mul_le_mul_left q z
            omega
          interval_cases k <;> simp_all
        exact Function.update_of_ne ne _ _
      rw [v, if_neg eq, sub_zero]
  have pm' := mem_Icc.mpr ⟨hp.pos,pm⟩
  change |2 * (ones g n : ℤ) - n| ≤ 1
  rw [← discrepancy, sum_congr rfl h, sum_sub_distrib, ht]
  simp [pm']

lemma repair_exists (h1 : H1) (h2 : H2) (h3 : H3) {n : ℕ}
    (lo : 4 ≤ n) (ev : Even n) (f : ℕ → Bool)
    (hist : ∀ t, 1 ≤ t → t < n → ∃ g, state (t-1) = some g ∧
      ∀ i, 2*i ≤ t ∨ t=n-1 → f i=g i)
    (e : ℤ) (he : e=1 ∨ e= -1) (ht : (∑ i ∈ Icc 1 n, (if digit f i then (1 : ℤ) else -1)) = 2*e) :
    ∃ p, p.Prime ∧ p ≤ n ∧ n < 2*p ∧ Balanced (flip f p) n := by
  let r := max n.sqrt (n/13)
  have hs : n < (r+1)*(r+1) :=
    (Nat.lt_succ_sqrt n).trans_le (Nat.mul_le_mul (by unfold r; omega) (by unfold r; omega))
  have hr : r ≤ n/2 := by
    have h := Nat.sqrt_le n
    unfold r
    have : n.sqrt ≤ n/2 := by
      by_contra! hh
      have a : 2 ≤ n.sqrt := by omega
      have l := Nat.mul_le_mul_right n.sqrt a
      omega
    omega
  obtain ⟨p,hp,z⟩ := find_sign f hr hs (cost h1 h2 h3 lo ev f hist) e he ht
  obtain ⟨pu,pp⟩ := mem_filter.mp hp
  obtain ⟨l,u⟩ := mem_Icc.mp pu
  exact ⟨p,pp,u,by omega,switch f pp u (by omega) e ht z⟩

lemma extend (f g : ℕ → Bool) {n : ℕ} (hn : 1 ≤ n)
    (agree : ∀ q, q < n → g q = f q) :
    (∑ i ∈ Icc 1 n, (if digit g i then (1 : ℤ) else -1)) = 2 * (ones f (n-1) : ℤ) - (n-1 : ℕ) +
      (if digit g n then (1 : ℤ) else -1) := by
  have e : Icc 1 n = insert n (Icc 1 (n-1)) := by ext i; simp; omega
  rw [e, sum_insert (by simp; omega), add_comm, ← discrepancy]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  obtain ⟨lo,up⟩ := mem_Icc.mp hi
  have z : digit g i = digit f i := by
    refine same fun q hq => agree q ?_
    have := Nat.le_of_dvd lo (Nat.dvd_of_mem_primeFactorsList hq)
    omega
  rw [z]

lemma next_word (h1 : H1) (h2 : H2) (h3 : H3)
    (k : ℕ) (f : ℕ → Bool) (sf : state k = some f) (bal : Balanced f (k+1))
    (hist : ∀ t, 1 ≤ t → t ≤ k+1 → ∃ g, state (t-1) = some g ∧
      ∀ i, 2*i ≤ t → f i=g i) :
    ∃ b, state (k+1) = some b ∧ Balanced b (k+2) ∧
      ∀ i, 2*i ≤ k+1 → b i = f i := by
  classical
  let n := k+2
  let g := if n.Prime then Function.update f n false else f
  have order : n = k+2 := rfl
  have ag : ∀ i, i < n → g i = f i := by
    intro i hi
    unfold g
    split
    · exact Function.update_of_ne hi.ne _ _
    · rfl
  have z := extend f g (n:=n) (by omega) ag
  rw [show n-1=k+1 by omega] at z
  have start : 2 ≤ n := by omega
  rw [state, sf]
  change ∃ b, (if Balanced g n then some g else
    if ∃ p, p.Prime ∧ p ≤ n ∧ Balanced (flip g p) n then
      some (flip g (Nat.findGreatest (fun p => p.Prime ∧ Balanced (flip g p) n) n))
    else none) = some b ∧ Balanced b n ∧ _
  by_cases good : Balanced g n
  · exact ⟨g,by rw [if_pos good],good,fun i hi => ag i (by omega)⟩
  have bad : ¬ |(∑ i ∈ Icc 1 n, (if digit g i then (1 : ℤ) else -1))| ≤ 1 := by rwa [discrepancy]
  have ds : ((∑ i ∈ Icc 1 n, (if digit g i then (1 : ℤ) else -1)) = 2 ∨ (∑ i ∈ Icc 1 n,
      (if digit g i then (1 : ℤ) else -1)) = -2) ∧ Even n := by
    unfold OMA.S_oeis_a351386.Balanced at bal
    rw [abs_le] at bal bad
    have eq := discrepancy g n
    rw [Nat.even_iff]
    split at z <;> omega
  have np : ¬n.Prime := by
    intro hp
    have ne : n=2 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp
      (even_iff_two_dvd.mp ds.2) |>.symm
    have v : digit g 2 = false := by
      rw [one_prime g Nat.prime_two]
      simp [g, ne, Nat.prime_two]
    have old : digit g 1 = true := by simp [digit]
    apply bad
    rw [ne, show Icc 1 2 = ({1,2}:Finset ℕ) by decide]
    simp [v,old]
  have low : 4 ≤ n := by
    have h := Nat.even_iff.mp ds.2
    have : n ≠ 2 := by intro h2; exact np (h2.symm ▸ Nat.prime_two)
    omega
  have hgf : g = f := if_neg np
  have hh : ∀ t, 1 ≤ t → t < n → ∃ a, state (t-1) = some a ∧
      ∀ i, 2*i ≤ t ∨ t=n-1 → g i=a i := by
    intro t ht tu
    rw [hgf]
    by_cases last : t=n-1
    · exact ⟨f,by rw [show t-1=k by omega];exact sf,fun _ _ => rfl⟩
    obtain ⟨a,sa,eq⟩ := hist t ht (by omega)
    exact ⟨a,sa,fun i hi => eq i (hi.resolve_right last)⟩
  have ex : ∃ p, p.Prime ∧ p ≤ n ∧ n < 2*p ∧ Balanced (flip g p) n := by
    rcases ds.1 with d|d
    · exact repair_exists h1 h2 h3 low ds.2 g hh 1 (.inl rfl) (by omega)
    · exact repair_exists h1 h2 h3 low ds.2 g hh (-1) (.inr rfl) (by omega)
  obtain ⟨p,pp,pn,big,pb⟩ := ex
  let P := fun i => i.Prime ∧ Balanced (flip g i) n
  have hp : P p := ⟨pp,pb⟩
  have ge := Nat.le_findGreatest (P:=P) pn hp
  have spec := Nat.findGreatest_spec (P:=P) pn hp
  refine ⟨flip g (Nat.findGreatest P n), ?_, spec.2, ?_⟩
  · rw [if_neg good, if_pos ⟨p,pp,pn,pb⟩]
  intro i hi
  change (Function.update g (Nat.findGreatest P n) _) i = _
  rw [Function.update_of_ne (by omega : i ≠ Nat.findGreatest P n), hgf]

lemma history (h1 : H1) (h2 : H2) (h3 : H3) (k : ℕ) :
    ∃ f, state k = some f ∧ Balanced f (k+1) ∧
    ∀ t, 1 ≤ t → t ≤ k+1 → ∃ g, state (t-1) = some g ∧
      ∀ i, 2*i ≤ t → f i=g i := by
  induction k with
  | zero =>
    refine ⟨fun _ => true,rfl,?_,?_⟩
    · unfold OMA.S_oeis_a351386.Balanced
      simp [ones,digit]
    intro t ht tu
    rw [show t=1 by omega]
    exact ⟨_,rfl,fun i _ => rfl⟩
  | succ k ih =>
    obtain ⟨f,sf,b,h⟩ := ih
    obtain ⟨a,sa,ba,eq⟩ := next_word h1 h2 h3 k f sf b h
    refine ⟨a,sa,ba,?_⟩
    intro t ht tu
    by_cases top : t=k+2
    · exact ⟨a,by rw [show t-1=k+1 by omega];exact sa,fun _ _ => rfl⟩
    obtain ⟨g,sg,e⟩ := h t ht (by omega)
    exact ⟨g,sg,fun i hi => (eq i (by omega)).trans (e i hi)⟩

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a351386.main := by
  intro h1 h2 h3 k
  obtain ⟨f,sf,_⟩ := history h1 h2 h3 k
  simp [sf]

end OMA.R_oeis_a351386_R2
