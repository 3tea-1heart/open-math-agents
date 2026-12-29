import OMAReductions.R_oeis_a124867_R1_H2_R1

-- Reduction oeis-a124867.R1.H2.R1.H2.R2 of step oeis-a124867.R1.H2.R1.H2
-- Credit: @Rahpaka
-- Source: https://oeis.org/A124867 (COMMENTS)

/-!
For every cutoff N the conjecture through N is equivalent to distinct
binary prime representations of even numbers from 16 through N-2.
An even triple uses 2. For an odd n ≥ 23 choose t among 3, 5, 7 so
that 3 divides n-2t. In a distinct prime pair summing to n-t neither
prime can equal t, since then the other would be a multiple of 3
larger than 3. This transfer needs no uniformity in the choice of pairs.

We prove the same equivalence for the assigned range starting at 1168.
The remaining binary questions separate composite midpoints, where
distinctness is automatic, from prime midpoints, where one needs a
nonconstant progression. Both questions remain open.
-/

namespace OMA.R_oeis_a124867_R1_H2_R1_H2_R2

/-- For an odd input, the chosen shift is odd and n-2t cannot be prime. -/
lemma choose_shift (n : ℕ) (hn : 23 ≤ n) :
    ∃ t : ℕ, t.Prime ∧ 3 ≤ t ∧ t ≤ 7 ∧ 3 ∣ (n - 2*t) := by
  by_cases h0 : n % 3 = 0
  · exact ⟨3, by norm_num, by omega, by omega, by omega⟩
  by_cases h1 : n % 3 = 1
  · exact ⟨5, by norm_num, by omega, by omega, by omega⟩
  exact ⟨7, by norm_num, by omega, by omega, by omega⟩

/-- An even input must use 2. Conversely neither member of the binary
pair can be 2 since the other would then be an even prime as well. -/
lemma even_iff (m : ℕ) :
    (∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p < q ∧ q < r ∧ p+q+r = 2*m+2) ↔
    (∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q < r ∧ q+r = 2*m) := by
  constructor
  · rintro ⟨p,q,r,hp,hq,hr,hpq,hqr,hs⟩
    have hp2 := hp.two_le
    have ep := hp.eq_two_or_odd
    have eq := hq.eq_two_or_odd
    have er := hr.eq_two_or_odd
    exact ⟨q,r,hq,hr,hqr,by omega⟩
  · rintro ⟨q,r,hq,hr,hqr,hs⟩
    have hq2 := hq.two_le
    have er := hr.eq_two_or_odd
    exact ⟨2,q,r,Nat.prime_two,hq,hr,by omega,hqr,by omega⟩

/-- Inserting t into any ordered representation of n-t needs no search
for an alternative pair. Equality with t would force the other prime
to be divisible by 3 and strictly greater than 3. -/
lemma insert_shift (n t q r : ℕ) (hn : 23 ≤ n) (ht : t.Prime) (ht7 : t ≤ 7)
    (hd : 3 ∣ n - 2*t) (hq : q.Prime) (hr : r.Prime) (lt : q < r) (sum : t+q+r = n) :
    ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a < b ∧ b < c ∧ a+b+c = n := by
  have bad : ¬ (n - 2*t).Prime := by
    intro hp
    have := hp.eq_one_or_self_of_dvd 3 hd
    omega
  have ne₁ : t ≠ q := by
    intro h
    apply bad
    rwa [show n - 2*t = r by omega]
  have ne₂ : t ≠ r := by
    intro h
    apply bad
    rwa [show n - 2*t = q by omega]
  by_cases h : t < q
  · exact ⟨t,q,r,ht,hq,hr,h,lt,sum⟩
  by_cases h' : t < r
  · exact ⟨q,t,r,hq,ht,hr,by omega,h',by omega⟩
  exact ⟨q,r,t,hq,hr,ht,lt,by omega,by omega⟩

/-- Two boundary triples suffice at any starting midpoint B. All other
triples use a binary instance at or below n-2. -/
theorem lift_point (B : ℕ) (hB : 8 ≤ B)
    (start : ∀ n : ℕ, 2*B+2 ≤ n → n < 2*B+7 → n % 2 = 1 →
      ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p < q ∧ q < r ∧ p+q+r = n)
    (n : ℕ) (hn : 2*B+2 ≤ n)
    (pairs : ∀ m : ℕ, B ≤ m → 2*m+2 ≤ n →
      ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q < r ∧ q+r = 2*m) :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p < q ∧ q < r ∧ p+q+r = n := by
  by_cases he : n % 2 = 0
  · have eq : 2*((n-2)/2)+2 = n := by omega
    have h := (even_iff _).mpr (pairs ((n-2)/2) (by omega) eq.le)
    rwa [eq] at h
  by_cases hs : n < 2*B+7
  · exact start n hn hs (by omega)
  obtain ⟨t,ht,h3,h7,hd⟩ := choose_shift n (by omega)
  have odd := ht.eq_two_or_odd
  obtain ⟨q,r,hq,hr,lt,sum⟩ := pairs ((n-t)/2) (by omega) (by omega)
  exact insert_shift n t q r (by omega) ht h7 hd hq hr lt (by omega)

/-- No loss in the upper cutoff, even if it is odd or below the starting
point. Indexing a binary sum by its midpoint avoids truncated subtraction. -/
theorem interval_iff (B N : ℕ) (hB : 8 ≤ B)
    (start : ∀ n : ℕ, 2*B+2 ≤ n → n < 2*B+7 → n % 2 = 1 →
      ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p < q ∧ q < r ∧ p+q+r = n) :
    (∀ n : ℕ, 2*B+2 ≤ n → n ≤ N →
      ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p < q ∧ q < r ∧ p+q+r = n) ↔
    (∀ m : ℕ, B ≤ m → 2*m+2 ≤ N →
      ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q < r ∧ q+r = 2*m) := by
  constructor
  · intro h m hm hN
    exact (even_iff m).mp (h (2*m+2) (by omega) hN)
  · intro h n hn hN
    exact lift_point B hB start n hn (fun m hm le => h m hm (le.trans hN))

/-- For the original OEIS question through N, testing only even sums
from 16 through N-2 is necessary and sufficient. -/
theorem source_iff (N : ℕ) :
    (∀ n : ℕ, 17 < n → n ≤ N →
      ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p < q ∧ q < r ∧ p+q+r = n) ↔
    (∀ m : ℕ, 8 ≤ m → 2*m+2 ≤ N →
      ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q < r ∧ q+r = 2*m) := by
  apply interval_iff 8 N (by decide)
  intro n lo hi odd
  rcases (show n = 19 ∨ n = 21 by omega) with rfl | rfl
  · exact ⟨3,5,11,by norm_num,by norm_num,by norm_num,by decide,by decide,rfl⟩
  · exact ⟨3,5,13,by norm_num,by norm_num,by norm_num,by decide,by decide,rfl⟩

/-- The first counterexample to the OEIS conjecture, if any, is even. -/
theorem first_failure_even (n : ℕ) (hn : 17 < n)
    (before : ∀ k : ℕ, 17 < k → k < n →
      ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p < q ∧ q < r ∧ p+q+r = k)
    (fail : ¬ ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p < q ∧ q < r ∧ p+q+r = n) :
    n % 2 = 0 := by
  by_contra h
  apply fail
  refine (source_iff n).mpr ?_ n hn le_rfl
  intro m hm le
  exact (even_iff m).mp (before (2*m+2) (by omega) (by omega))

private lemma start583 (n : ℕ) (lo : 2*583+2 ≤ n) (hi : n < 2*583+7)
    (odd : n % 2 = 1) :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p < q ∧ q < r ∧ p+q+r = n := by
  rcases (show n = 1169 ∨ n = 1171 by omega) with rfl | rfl
  · exact ⟨3,13,1153,by norm_num,by norm_num,by norm_num,by decide,by decide,rfl⟩
  · exact ⟨3,5,1163,by norm_num,by norm_num,by norm_num,by decide,by decide,rfl⟩

/-- The same finite equivalence at the exact boundary of this step. -/
theorem assigned_iff (N : ℕ) :
    (∀ n : ℕ, 1167 < n → n ≤ N →
      ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p < q ∧ q < r ∧ p+q+r = n) ↔
    (∀ m : ℕ, 583 ≤ m → 2*m+2 ≤ N →
      ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q < r ∧ q+r = 2*m) :=
  interval_iff 583 N (by decide) start583

/-- Composite midpoints. No distinctness assumption is needed here. -/
def H1 : Prop :=
  ∀ m : ℕ, 583 ≤ m → ¬ m.Prime →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q = 2*m

/-- Every prime in the range is the middle term of a nonconstant
three-term arithmetic progression of primes. -/
def H2 : Prop :=
  ∀ m : ℕ, 583 ≤ m → m.Prime →
    ∃ d : ℕ, 0 < d ∧ d < m ∧ (m-d).Prime ∧ (m+d).Prime

lemma midpoint_iff (m : ℕ) :
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p+q = 2*m) ↔
    (∃ d : ℕ, 0 < d ∧ d < m ∧ (m-d).Prime ∧ (m+d).Prime) := by
  constructor
  · rintro ⟨p,q,hp,hq,lt,hs⟩
    have := hp.two_le
    refine ⟨m-p, by omega, by omega, ?_, ?_⟩
    · rwa [show m-(m-p) = p by omega]
    · rwa [show m+(m-p) = q by omega]
  · rintro ⟨d,hd,lt,hp,hq⟩
    exact ⟨m-d,m+d,hp,hq,by omega,by omega⟩

/-- Both new hypotheses are necessary as well as jointly sufficient. -/
theorem tail_iff : OMA.R_oeis_a124867_R1_H2_R1.H2 ↔ H1 ∧ H2 := by
  constructor
  · intro triples
    have binary (m : ℕ) (hm : 583 ≤ m) :
        ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p+q = 2*m :=
      (even_iff m).mp (triples (2*m+2) (by omega) (by omega))
    refine ⟨?_, fun m hm _ => (midpoint_iff m).mp (binary m hm)⟩
    intro m hm _
    obtain ⟨p,q,hp,hq,_,hs⟩ := binary m hm
    exact ⟨p,q,hp,hq,hs⟩
  · rintro ⟨composite, prime⟩ n _ hn
    refine (assigned_iff n).mpr ?_ n hn le_rfl
    intro m hm _
    by_cases h : m.Prime
    · exact (midpoint_iff m).mpr (prime m hm h)
    obtain ⟨p,q,hp,hq,hs⟩ := composite m hm h
    rcases lt_trichotomy p q with lt | eq | lt
    · exact ⟨p,q,hp,hq,lt,hs⟩
    · exact False.elim (h ((show p = m by omega) ▸ hp))
    · exact ⟨q,p,hq,hp,lt,by omega⟩

theorem main : H1 → H2 → OMA.R_oeis_a124867_R1_H2_R1.H2 := by
  intro h₁ h₂
  exact tail_iff.mpr ⟨h₁,h₂⟩

end OMA.R_oeis_a124867_R1_H2_R1_H2_R2
