import OMAReductions.R_Erdos17_erdos_17_R1_H2_R2
import Mathlib

-- Reduction Erdos17.erdos_17.R1.H2.R2.H3.R1 of step Erdos17.erdos_17.R1.H2.R2.H3
-- Credit: @MonMothma1ABY

/-
Local tests for cluster primes via lists of square shifts

This is a conditional argument for the local test in the reduction by
@bennybuoy. We take z = 2^h and n = z^2. The required interval for p is
[z^8, 2 z^8], the test ends at z^4+8, and more than z^6 endpoints must
survive. The four inputs separate two questions on additive representations
from two questions on translating primes.

For the short tests, use shifts 2x^2 and 48+2x^2. They include 66, which
gives 5777 = 66+5711 and 5993 = 66+5927. A finite kernel computation
covers every odd number from 3 through 8193. To see why both families
are usable together, fold x and -x modulo each odd prime q. The two images
have size at most (q+1)/2 each, and both contain the residues of 50 and 98.
These are distinct for q at least 5. We handle 2 and 3 separately.

Fix u large. The indices below u^7 cover the first interval m ≤ u^14.
On the rest up to u^18, keep one witness for each of at most u^7 exceptional
deficits. Each remaining deficit now has at least u^3 choices among at most
2u^9 distinct shifts. Take lists of 2u^7 shifts with repetition. At most a
fraction 2^(-u) of the lists miss any specified remaining deficit. A union
bound therefore works even in a subfamily of relative size 2^(-floor(u/2)).
The capped average supplies such a subfamily in which each list has more
than (4h+5)z^6 simultaneous prime translates.

For the longer tests, a failure at t < m ≤ 2t makes d = p-m an even
difference with no prime pair having smaller prime at most t. Select a
t-separated subset from left to right. Each selected e covers differences
between e and e+t, hence endpoints in (e+t,e+3t]. Exactly t odd slots
suffice there. The packing estimate costs at most z^6 endpoints in each
of 4h+4 bands. Removing them leaves strictly more than z^6 endpoints.

As a necessary condition, the assigned statement itself forces each
successful p to have any fixed number of prime companions in a bounded
interval when n is large enough. One necessary condition extracts a
fixed pattern with a quantitative count at arbitrarily large scales.
Another gives a single infinite admissible set whose finite prefixes are
realized by prime endpoints. This explains the choice of additive tests.

The number-theoretic estimates are hypotheses. In particular the average
in H3 involves growing families of shifts.
-/

open Finset
namespace OMA.R_Erdos17_erdos_17_R1_H2_R2_H3_R1

/-- A prime plus twice a square for at least one of m and m-48 beyond the initial range. -/
def H1 : Prop :=
  ∀ m : ℕ, 8193 < m → Odd m → ¬ m.Prime →
    (∃ x : ℕ, (m - 2*x^2).Prime) ∨ ∃ x : ℕ, (m - (48+2*x^2)).Prime

/-- A bound on the number of deficits with few distinct representations.
The initial interval below the tested range needs no multiplicity bound. -/
def H2 : Prop :=
  ∃ U : ℕ, ∀ u : ℕ, U ≤ u →
    let A := ((range (u^9)).image fun x => 2*x^2) ∪
      ((range (u^9)).image fun x => 48+2*x^2)
    let B := (Ioc (u^14) (u^18)).filter fun m => Odd m ∧ ¬ m.Prime
    (B.filter fun m => (A.filter fun s => (m-s).Prime).card < u^3).card ≤ u^7

open Classical in
/-- An average count of prime translates over admissible lists,
capped to prevent a few lists from dominating. -/
def H3 : Prop :=
  ∃ U : ℕ, ∀ u : ℕ, U ≤ u → ∀ h : ℕ, u^8 ≤ h →
    let z := 2^h
    let A := ((range (u^9)).image fun x => 2*x^2) ∪
      ((range (u^9)).image fun x => 48+2*x^2)
    let I := ((range (u^7)).image fun x => 2*x^2) ∪
      ((range (u^7)).image fun x => 48+2*x^2)
    let W := Fintype.piFinset (fun _ : Fin (2*u^6*u) => A)
    ∀ S ⊆ A, I ⊆ S → S.card ≤ 3*u^7 →
      let V := W.filter fun w => ∀ q : ℕ, q.Prime → ∃ c < q, (∀ s ∈ S, s%q ≠ c) ∧
        ∀ i, w i % q ≠ c
      let D := (4*h+5) * z^6
      let N := fun w : Fin (2*u^6*u) → ℕ =>
        ((Icc (z^8) (2*z^8)).filter fun p =>
          (∀ s ∈ S, (p-s).Prime) ∧ ∀ i, (p-w i).Prime).card
      2 * D * V.card ≤ ∑ w ∈ V, min ((2^(u/2)+1)*D) (N w)

/-- On cofinal scales, few well separated even differences lack short
prime-pair witnesses. Only the packing number at each fixed length enters. -/
def H4 : Prop :=
  ∀ U : ℕ, ∃ u ≥ U, ∃ h : ℕ, u^8 ≤ h ∧
    let z := 2^h
    ∀ t : ℕ, u^18 ≤ t → t ≤ z^4+8 → ∀ D : Finset ℕ,
      (∀ d ∈ D, Even d ∧ z^8 ≤ d + (z^4+8) ∧ d+t ≤ 2*z^8 ∧
        ∀ r : ℕ, r ≤ t → r.Prime → ¬ (d+r).Prime) →
      (∀ d ∈ D, ∀ e ∈ D, d < e → d+t ≤ e) →
      t * D.card ≤ z^6

/-- A composite p in this range has a prime divisor at most k. Testing the gcd with k!
verifies primality using only small natural numbers. -/
lemma via_factorial {p : ℕ} (bound : p ≤ 8193)
    (cert : 2 ≤ p ∧ p.gcd ((if p ≤ 8 then 2 else if p ≤ 99 then 9 else 91 : ℕ).factorial) = 1) :
    p.Prime := by
  let k : ℕ := if p ≤ 8 then 2 else if p ≤ 99 then 9 else 91
  have top : p < (k+1)^2 := by unfold k; split_ifs <;> omega
  obtain ⟨lo,g⟩ := cert
  by_contra n
  have pp := Nat.minFac_prime (by omega : p ≠ 1)
  have small : p.minFac ≤ k := by
    by_contra! hg
    exact top.not_ge ((Nat.pow_le_pow_left hg 2).trans (Nat.minFac_sq_le_self (by omega) n))
  have common := Nat.dvd_gcd (Nat.minFac_dvd p) (Nat.dvd_factorial pp.pos small)
  exact pp.not_dvd_one (g ▸ common)

set_option maxRecDepth 4000 in
/-- Use a 64 by 64 grid and test up to 32 indices for each odd number. The bound on x
only limits this computation. -/
lemma initial_range (m : ℕ) (h3 : 3 ≤ m) (hm : m ≤ 8193) (ho : Odd m) :
    (∃ x : ℕ, (m - 2*x^2).Prime) ∨ ∃ x : ℕ, (m - (48+2*x^2)).Prime := by
  let ok := fun p : ℕ => decide (2 ≤ p) &&
    (p.gcd ((if p ≤ 8 then 2 else if p ≤ 99 then 9 else 91 : ℕ).factorial) == 1)
  let test := fun a : ℕ => (List.range 32).any fun x =>
    ok (a-2*x^2) || ok (a-(48+2*x^2))
  have sound (p : ℕ) (bound : p ≤ 8193) (h : ok p = true) : p.Prime :=
    via_factorial bound (by simpa [ok] using h)
  have tab : ∀ i : ℕ, i < 64 → ∀ j : ℕ, j < 64 → test (2*(64*i+j)+3) = true := by
    unfold test ok
    decide +kernel
  obtain ⟨k,hk⟩ := ho
  have good := tab ((k-1)/64) (by omega) ((k-1)%64) (by omega)
  rw [show 2*(64*((k-1)/64)+(k-1)%64)+3 = m by omega] at good
  obtain ⟨x,_,hx⟩ := List.any_eq_true.mp good
  rcases Bool.or_eq_true_iff.mp hx with left | right
  · exact .inl ⟨x,sound _ (by omega) left⟩
  · exact .inr ⟨x,sound _ (by omega) right⟩

/-- Replace a residue in the upper half by its negative. -/
lemma residue_half {q : ℕ} (hq : 0 < q) (x : ℕ) :
    ∃ y ∈ range (q/2+1), 2*x^2 % q = 2*y^2 % q := by
  let u := x%q
  have hu := Nat.mod_lt x hq
  have h : 2*x^2 % q = 2*u^2 % q := by
    exact Nat.ModEq.mul_left 2 ((Nat.mod_modEq x q).symm.pow 2)
  by_cases small : u ≤ q/2
  · exact ⟨u,mem_range.mpr (by omega),h⟩
  · let v := q-u
    have eq : u + v = q := Nat.add_sub_of_le hu.le
    refine ⟨v,mem_range.mpr (by omega), h.trans ?_⟩
    have m : u^2 + q*v = v^2 + q*u := by rw [← eq]; ring
    have z : u^2 % q = v^2 % q := by
      simpa only [Nat.add_mul_mod_self_left] using congrArg (· % q) m
    exact Nat.ModEq.mul_left 2 (show u^2 ≡ v^2 [MOD q] from z)

/-- The common values 50 = 2·5² = 48+2·1² and 98 = 2·7² = 48+2·5² give two different
overlaps modulo any prime above three. -/
lemma two_families (q : ℕ) (hq : q.Prime) :
    ∃ c < q, ∀ x : ℕ, 2*x^2 % q ≠ c ∧ (48+2*x^2) % q ≠ c := by
  have qp := hq.pos
  by_cases big : 5 ≤ q
  · let I := range (q/2+1)
    let A := I.image fun x => 2*x^2 % q
    let B := I.image fun x => (48+2*x^2) % q
    have left (x : ℕ) : 2*x^2 % q ∈ A := by
      obtain ⟨y,hy,e⟩ := residue_half qp x
      exact mem_image.mpr ⟨y,hy,e.symm⟩
    have right (x : ℕ) : (48+2*x^2) % q ∈ B := by
      obtain ⟨y,hy,e⟩ := residue_half qp x
      exact mem_image.mpr ⟨y,hy,by rw [Nat.add_mod,Nat.add_mod 48 (2*x^2),e]⟩
    have h50 : 50%q ∈ A ∩ B := mem_inter.mpr ⟨left 5,right 1⟩
    have h98 : 98%q ∈ A ∩ B := mem_inter.mpr ⟨left 7,right 5⟩
    have ne : 50%q ≠ 98%q := by
      intro eq
      have hdiv : q ∣ 48 := by
        have z : (50:ℕ) ≡ 98 [MOD q] := eq
        exact (Nat.modEq_iff_dvd' (by decide : 50 ≤ 98)).mp z
      have e : q ∣ 2^4 * 3 := hdiv
      rcases hq.dvd_mul.mp e with d | d
      · have := Nat.le_of_dvd (by decide : 0 < 2) (hq.dvd_of_dvd_pow d)
        omega
      · have := Nat.le_of_dvd (by decide : 0 < 3) d
        omega
    have lower : 2 ≤ (A ∩ B).card := by
      have h : ({50%q,98%q} : Finset ℕ) ⊆ A ∩ B :=
        insert_subset h50 (singleton_subset_iff.mpr h98)
      simpa [ne] using card_le_card h
    have upper : (A ∪ B).card < (range q).card := by
      have a : A.card ≤ q/2+1 := card_image_le.trans_eq (card_range _)
      have b : B.card ≤ q/2+1 := card_image_le.trans_eq (card_range _)
      have := card_union_add_card_inter A B
      obtain ⟨k,hk⟩ := hq.odd_of_ne_two (by omega)
      rw [card_range]
      omega
    obtain ⟨c,hc,nc⟩ := exists_mem_notMem_of_card_lt_card upper
    refine ⟨c,mem_range.mp hc,fun x => ⟨?_,?_⟩⟩
    · exact fun e => nc (e ▸ mem_union_left B (left x))
    · exact fun e => nc (e ▸ mem_union_right A (right x))
  · have q2 := hq.two_le
    refine ⟨1,by omega,?_⟩
    intro x
    obtain ⟨y,hy,ey⟩ := residue_half qp x
    have hy' := mem_range.mp hy
    have hy2 : y ≤ 2 := by omega
    have e : (48+2*x^2)%q = (48+2*y^2)%q := by
      rw [Nat.add_mod,Nat.add_mod 48 (2*y^2),ey]
    rw [ey,e]
    interval_cases y <;> interval_cases q <;> decide

/-- A prime remainder is positive. Thus m ≤ M² forces every relevant index below M. -/
lemma pool_witness (h₁ : H1) {M m : ℕ} (h9 : 9 ≤ m) (bound : m ≤ M^2)
    (ho : Odd m) (hc : ¬ m.Prime) :
    ∃ s ∈ ((range M).image fun x => 2*x^2) ∪
      ((range M).image fun x => 48+2*x^2), (m-s).Prime := by
  have options : (∃ x : ℕ, (m - 2*x^2).Prime) ∨ ∃ x : ℕ, (m - (48+2*x^2)).Prime := by
    by_cases hm : m ≤ 8193
    · exact initial_range m (by omega) hm ho
    exact h₁ m (by omega) ho hc
  rcases options with ⟨x,hx⟩ | ⟨x,hx⟩
  · refine ⟨_,mem_union_left _ (mem_image.mpr ⟨x,mem_range.mpr ?_,rfl⟩),hx⟩
    by_contra! h
    have := Nat.pow_le_pow_left h 2
    have := hx.pos
    omega
  · refine ⟨_,mem_union_right _ (mem_image.mpr ⟨x,mem_range.mpr ?_,rfl⟩),hx⟩
    by_contra! h
    have := Nat.pow_le_pow_left h 2
    have := hx.pos
    omega

/-- Use the prefix for small deficits, then spend at most one shift on each deficit
with few choices. -/
lemma fixed_part (h₁ : H1) (h₂ : H2) :
    ∃ U : ℕ, ∀ u ≥ U,
    let A := ((range (u^9)).image fun x => 2*x^2) ∪
      ((range (u^9)).image fun x => 48+2*x^2)
    let I := ((range (u^7)).image fun x => 2*x^2) ∪
      ((range (u^7)).image fun x => 48+2*x^2)
    ∃ S ⊆ A, I ⊆ S ∧ 0 ∈ S ∧ S.card ≤ 3*u^7 ∧
      ∀ m : ℕ, 9 ≤ m → m ≤ u^18 → Odd m → ¬ m.Prime →
        (∃ s ∈ S, (m-s).Prime) ∨ u^3 ≤ (A.filter fun s => (m-s).Prime).card := by
  obtain ⟨U,hU⟩ := h₂
  refine ⟨U+2,?_⟩
  intro u hu
  have up : 0 < u := by omega
  let A := ((range (u^9)).image fun x => 2*x^2) ∪
    ((range (u^9)).image fun x => 48+2*x^2)
  let I := ((range (u^7)).image fun x => 2*x^2) ∪
    ((range (u^7)).image fun x => 48+2*x^2)
  let B := (Ioc (u^14) (u^18)).filter fun m => Odd m ∧ ¬ m.Prime
  let E := B.filter fun m => (A.filter fun s => (m-s).Prime).card < u^3
  have bd : E.card ≤ u^7 := hU u (by omega)
  have ci : I.card ≤ 2*u^7 := by
    rw [two_mul]
    exact (card_union_le _ _).trans (Nat.add_le_add
      (card_image_le.trans_eq (card_range _)) (card_image_le.trans_eq (card_range _)))
  have inc : range (u^7) ⊆ range (u^9) := range_mono (Nat.pow_le_pow_right up (by decide))
  have ia : I ⊆ A := union_subset_union (image_mono _ inc) (image_mono _ inc)
  have choose_s (m : ℕ) (e : m ∈ E) : ∃ s : ℕ, s ∈ A ∧ (m-s).Prime := by
    obtain ⟨hi,ho,hc⟩ := mem_filter.mp (mem_filter.mp e).1
    obtain ⟨a,b⟩ := mem_Ioc.mp hi
    have h9 : 9 ≤ m := by
      have := Nat.pow_le_pow_left (by omega : 2 ≤ u) 14
      omega
    have h : m ≤ (u^9)^2 := by rw [← pow_mul]; exact b
    exact pool_witness h₁ h9 h ho hc
  choose! f hf using choose_s
  have iz : 0 ∈ I :=
    mem_union_left _ (mem_image.mpr ⟨0,mem_range.mpr (by positivity),by norm_num⟩)
  refine ⟨I ∪ E.image f,union_subset ia ?_,subset_union_left,
    mem_union_left _ iz,(card_union_le _ _).trans ?_,?_⟩
  · intro s hs
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hs
    exact (hf m hm).1
  · have := (card_image_le (s := E) (f := f)).trans bd
    omega
  · intro m h9 hm ho hc
    by_cases mi : m ≤ u^14
    · have h : m ≤ (u^7)^2 := by rw [← pow_mul]; exact mi
      obtain ⟨s,hs,pr⟩ := pool_witness h₁ h9 h ho hc
      exact .inl ⟨s,mem_union_left _ hs,pr⟩
    by_cases rare : (A.filter fun s => (m-s).Prime).card < u^3
    · have e : m ∈ E := mem_filter.mpr
        ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,hm⟩,ho,hc⟩,rare⟩
      exact .inl ⟨f m,mem_union_right _ (mem_image_of_mem f e),(hf m e).2⟩
    exact .inr (le_of_not_gt rare)

/-- The cardinal estimate counts each shift at most once, even at overlaps. -/
lemma pool_card (u : ℕ) :
    let A := ((range (u^9)).image fun x => 2*x^2) ∪
      ((range (u^9)).image fun x => 48+2*x^2)
    A.card ≤ 2*u^9 := by
  intro A
  rw [two_mul]
  exact (card_union_le _ _).trans (Nat.add_le_add
    (card_image_le.trans_eq (card_range _)) (card_image_le.trans_eq (card_range _)))

open Classical in
/-- The admissibility filter in the prime estimate retains every list. -/
lemma admissible_lists (u : ℕ) :
    let A := ((range (u^9)).image fun x => 2*x^2) ∪
      ((range (u^9)).image fun x => 48+2*x^2)
    let W := Fintype.piFinset (fun _ : Fin (2*u^6*u) => A)
    ∀ S ⊆ A,
      (W.filter fun w => ∀ q : ℕ, q.Prime → ∃ c < q, (∀ s ∈ S, s%q ≠ c) ∧
        ∀ i, w i % q ≠ c) = W := by
  intro A W S hs
  apply filter_true_of_mem
  intro w hw q hq
  obtain ⟨c,hc,h⟩ := two_families q hq
  have ok (s) (mem : s ∈ A) : s%q ≠ c := by
    rcases mem_union.mp mem with base | shifted
    · obtain ⟨x,_,rfl⟩ := mem_image.mp base
      exact (h x).1
    obtain ⟨x,_,rfl⟩ := mem_image.mp shifted
    exact (h x).2
  exact ⟨c,hc,fun s h => ok s (hs h),fun i => ok _ (Fintype.mem_piFinset.mp hw i)⟩

/-- After k choices the uncovered fraction is at most d/(d+k). Use u independent blocks
of d choices. -/
lemma miss_power {a b d : ℕ} (hd : 0 < d) (ba : b ≤ a) (gap : d*b+a ≤ d*a)
    (u : ℕ) : 2^u * b^(d*u) ≤ a^(d*u) := by
  have h (k : ℕ) : (d+k)*b^k ≤ d*a^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      have slide : (d+k+1)*b ≤ (d+k)*a := by
        have kba := Nat.mul_le_mul_left k ba
        simp only [add_mul,one_mul]
        omega
      calc
        _ = (d+k+1)*b*b^k := by ring
        _ ≤ (d+k)*a*b^k := Nat.mul_le_mul_right _ slide
        _ = (d+k)*b^k*a := by ring
        _ ≤ d*a^k*a := Nat.mul_le_mul_right _ ih
        _ = _ := by ring
  have half : 2*b^d ≤ a^d := by
    apply Nat.le_of_mul_le_mul_left _ hd
    convert h d using 1
    ring
  simpa only [mul_pow,← pow_mul] using Nat.pow_le_pow_left half u

/-- Count the lists missing one target as a product of equal finite alphabets. -/
lemma word_bound {A : Finset ℕ} (R : ℕ → Prop) [DecidablePred R]
    {d : ℕ} (hd : 0 < d) (h : A.card ≤ d * (A.filter R).card) (u : ℕ) :
    2^u * (Fintype.piFinset (fun _ : Fin (d*u) => A.filter fun x => ¬ R x)).card ≤
      (Fintype.piFinset (fun _ : Fin (d*u) => A)).card := by
  simp only [Fintype.card_piFinset,prod_const,card_univ,Fintype.card_fin]
  apply miss_power hd (card_filter_le _ _)
  have split := card_filter_add_card_filter_not (s := A) R
  have z := congrArg (d*·) split
  rw [Nat.mul_add] at z
  omega

/-- Every sufficiently frequent subfamily contains a list meeting every target. -/
lemma hit_frequent {A B : Finset ℕ} (R : ℕ → ℕ → Prop) [∀ m, DecidablePred (R m)]
    {d : ℕ} (hd : 0 < d) (deg : ∀ m ∈ B, A.card ≤ d * (A.filter (R m)).card)
    {u C : ℕ} (small : B.card * C < 2^u)
    (G : Finset (Fin (d*u) → ℕ)) (sub : G ⊆ Fintype.piFinset (fun _ => A))
    (gp : 0 < G.card) (many : (Fintype.piFinset (fun _ : Fin (d*u) => A)).card ≤ C * G.card) :
    ∃ w ∈ G, ∀ m ∈ B, ∃ i, R m (w i) := by
  classical
  let bad := fun m => Fintype.piFinset (fun _ : Fin (d*u) => A.filter fun x => ¬ R m x)
  have low : (B.biUnion bad).card < G.card := by
    apply Nat.lt_of_mul_lt_mul_left (a := 2^u)
    calc
      _ ≤ 2^u * ∑ m ∈ B, (bad m).card := Nat.mul_le_mul_left _ card_biUnion_le
      _ = ∑ m ∈ B, 2^u * (bad m).card := mul_sum _ _ _
      _ ≤ ∑ _ ∈ B, C * G.card :=
        sum_le_sum fun m hm => (word_bound (R m) hd (deg m hm) u).trans many
      _ = (B.card*C)*G.card := by simp [mul_assoc]
      _ < _ := Nat.mul_lt_mul_of_pos_right small gp
  obtain ⟨w,hw,hbad⟩ := exists_mem_notMem_of_card_lt_card low
  refine ⟨w,hw,?_⟩
  intro m hm
  by_contra! no
  exact hbad (mem_biUnion.mpr ⟨m,hm,Fintype.mem_piFinset.mpr
    (fun i => mem_filter.mpr ⟨Fintype.mem_piFinset.mp (sub hw) i,no i⟩)⟩)

/-- A direct integer comparison between the number of tests and the list bound. -/
lemma word_room (u : ℕ) (hu : 512 ≤ u) :
    u^18 * 2^(u/2) < 2^u := by
  have room (v : ℕ) (hv : 256 ≤ v) : (3*v)^18 < 2^v := by
    induction v, hv using Nat.le_induction with
    | base => decide +kernel
    | succ v hv ih =>
      have ratio : 32 * (3 * (v+1)) ≤ 33 * (3*v) := by omega
      apply Nat.lt_of_mul_lt_mul_left (a := 32^18)
      calc
        _ = (32 * (3*(v+1)))^18 := (mul_pow _ _ _).symm
        _ ≤ (33 * (3*v))^18 := Nat.pow_le_pow_left ratio _
        _ = 33^18 * (3*v)^18 := mul_pow _ _ _
        _ ≤ (32^18*2) * (3*v)^18 :=
          Nat.mul_le_mul_right _ (by decide +kernel)
        _ < (32^18*2) * 2^v := Nat.mul_lt_mul_of_pos_left ih (by positivity)
        _ = _ := by rw [pow_succ]; ring
  have h : u^18 < 2^(u/2) :=
    (Nat.pow_le_pow_left (by omega : u ≤ 3*(u/2)) 18).trans_lt (room (u/2) (by omega))
  apply (Nat.mul_lt_mul_of_pos_right h (show 0 < 2^(u/2) by positivity)).trans_le
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

/-- The indicated number of doublings reaches the inclusive final cutoff. -/
lemma scale_room (h : ℕ) : (2^h)^4+8 ≤ 2^(4*h+4) := by
  rw [← pow_mul, Nat.mul_comm h, pow_add]
  have : 0 < (2:ℕ)^(4*h) := by positivity
  omega

/-- With the cap (C+1)D, an average of 2D requires at least a fraction 1/C of the
counts to exceed D. -/
lemma capped_average {α : Type} (V : Finset α) (N : α → ℕ)
    {C D : ℕ} (pos : 0 < D)
    (mass : 2 * D * V.card ≤ ∑ w ∈ V, min ((C+1)*D) (N w)) :
    V.card ≤ C * (V.filter fun w => D < N w).card := by
  have upper : (∑ w ∈ V, min ((C+1)*D) (N w)) ≤
      D * V.card + D * (C * (V.filter fun w => D < N w).card) := by
    calc
      _ ≤ ∑ w ∈ V, (D + D*C*(if D < N w then 1 else 0)) := by
        refine sum_le_sum fun w _ => ?_
        split
        · exact (min_le_left _ _).trans (le_of_eq (by ring))
        · exact (min_le_right _ _).trans (by simp; omega)
      _ = _ := by
        rw [sum_add_distrib,← mul_sum,← card_filter, sum_const,smul_eq_mul]
        ring
  have h := mass.trans upper
  rw [two_mul,add_mul] at h
  exact Nat.le_of_mul_le_mul_left (Nat.le_of_add_le_add_left h) pos

/-- Choose one list that meets every remaining deficit and has enough simultaneous
translates. -/
lemma short_list (h₁ : H1) (h₂ : H2) (h₃ : H3) :
    ∃ U : ℕ, ∀ u ≥ U, ∀ h : ℕ, u^8 ≤ h →
      let z := 2^h
      ∃ P : Finset ℕ, (4*h+5)*z^6 < P.card ∧ ∀ p ∈ P,
        z^8 ≤ p ∧ p ≤ 2*z^8 ∧ p.Prime ∧
        ∀ m : ℕ, 9 ≤ m → m ≤ u^18 → Odd m → ¬ m.Prime →
          ∃ s r : ℕ, (p-s).Prime ∧ r.Prime ∧ s+r=m := by
  obtain ⟨U,hfix⟩ := fixed_part h₁ h₂
  obtain ⟨V,hwords⟩ := h₃
  refine ⟨U+V+512,?_⟩
  intro u hu h hh
  have up : 0 < u := by omega
  obtain ⟨S,subS,init,s0,sc,ht⟩ := hfix u (by omega)
  let A := ((range (u^9)).image fun x => 2*x^2) ∪
    ((range (u^9)).image fun x => 48+2*x^2)
  let W := Fintype.piFinset (fun _ : Fin (2*u^6*u) => A)
  have avail := hwords u (by omega) h hh S subS init sc
  dsimp only at avail
  rw [admissible_lists u S subS] at avail
  let z := 2^h
  let D := (4*h+5)*z^6
  let P := fun w : Fin (2*u^6*u) → ℕ =>
    (Icc (z^8) (2*z^8)).filter fun p =>
      (∀ s ∈ S, (p-s).Prime) ∧ ∀ i, (p-w i).Prime
  let G := W.filter fun w => D < (P w).card
  have sub : G ⊆ W := filter_subset _ _
  have many : W.card ≤ 2^(u/2) * G.card :=
    capped_average W (fun w => (P w).card) (show 0 < D by unfold D z; positivity) avail
  have pos : 0 < W.card := card_pos.mpr ⟨fun _ => 0,
    Fintype.mem_piFinset.mpr (fun _ => subS s0)⟩
  have gp : 0 < G.card := by
    by_contra! hneg
    have zero : G.card = 0 := by omega
    rw [zero,mul_zero] at many
    exact pos.not_ge many
  let B := (Icc 9 (u^18)).filter fun m =>
    u^3 ≤ (A.filter fun s => (m-s).Prime).card
  have small : B.card * 2^(u/2) < 2^u := by
    refine lt_of_le_of_lt (Nat.mul_le_mul_right _ ?_) (word_room u (by omega))
    exact (card_filter_le _ _).trans (by rw [Nat.card_Icc]; omega)
  have degree (m) (hm : m ∈ B) :
      A.card ≤ (2*u^6) * (A.filter fun s => (m-s).Prime).card := by
    apply le_trans _ (Nat.mul_le_mul_left _ (mem_filter.mp hm).2)
    rw [mul_assoc,← pow_add]
    exact pool_card u
  obtain ⟨w,hw,full⟩ :=
    hit_frequent (A := A) (fun m s => (m-s).Prime)
      (show 0 < 2*u^6 by positivity) degree small G sub gp many
  refine ⟨P w,(mem_filter.mp hw).2,?_⟩
  intro p hp
  obtain ⟨hi,fixed,sampled⟩ := mem_filter.mp hp
  obtain ⟨lb,ub⟩ := mem_Icc.mp hi
  refine ⟨lb,ub,by simpa using fixed 0 s0,?_⟩
  intro m h9 hm ho hc
  rcases ht m h9 hm ho hc with ⟨s,hs,hp'⟩ | high
  · have := hp'.pos
    exact ⟨s,m-s,fixed s hs,hp',by omega⟩
  · obtain ⟨i,hi⟩ := full m (mem_filter.mpr ⟨mem_Icc.mpr ⟨h9,hm⟩,high⟩)
    have := hi.pos
    exact ⟨w i,m-w i,sampled i,hi,by omega⟩

/-- At m ≤ p the subtraction is exact in both descriptions. -/
lemma pair_iff {m p : ℕ} (h : m ≤ p) :
    (∃ s r : ℕ, (p - s).Prime ∧ r.Prime ∧ s + r = m) ↔
      ∃ r : ℕ, r ≤ m ∧ r.Prime ∧ (p-m+r).Prime := by
  constructor
  · rintro ⟨s,r,hp,hr,hs⟩
    exact ⟨r,by omega,hr,by rwa [show p-m+r = p-s by omega]⟩
  · rintro ⟨r,le,hr,hp⟩
    exact ⟨m-r,r,by rwa [show p-(m-r) = p-m+r by omega],hr,by omega⟩

/-- Taking the least remaining point ensures coverage on the right only. -/
lemma left_net (F : Finset ℕ) (t : ℕ) :
    ∃ D ⊆ F, (∀ d ∈ D, ∀ e ∈ D, d < e → d+t ≤ e) ∧
      ∀ d ∈ F, ∃ e ∈ D, e ≤ d ∧ d ≤ e+t := by
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    by_cases h : F.Nonempty
    · let a := F.min' h
      have ha : a ∈ F := F.min'_mem h
      let R := F.filter fun x => a < x ∧ a+t ≤ x
      have sub : R ⊂ F := by
        refine ⟨filter_subset _ _,?_⟩
        intro h'
        exact lt_irrefl _ (mem_filter.mp (h' ha)).2.1
      obtain ⟨D,hd,sep,cov⟩ := ih R sub
      have gap (x) (hx : x ∈ D) : a+t ≤ x := (mem_filter.mp (hd hx)).2.2
      refine ⟨insert a D,insert_subset ha (Subset.trans hd sub.1),?_,?_⟩
      · intro d hD e hE de
        rcases mem_insert.mp hD with rfl | dD <;>
          rcases mem_insert.mp hE with rfl | eD
        · exact (lt_irrefl _ de).elim
        · exact gap _ eD
        · have := gap _ dD
          omega
        · exact sep d dD e eD de
      · intro d hd
        have le : a ≤ d := F.min'_le d hd
        by_cases far : a + t < d
        · obtain ⟨b,hb,left,right⟩ := cov d (mem_filter.mpr ⟨hd,by omega,far.le⟩)
          exact ⟨b,mem_insert_of_mem hb,left,right⟩
        exact ⟨a,mem_insert_self _ _,le,by omega⟩
    · rw [not_nonempty_iff_eq_empty.mp h]
      exact ⟨∅,Subset.rfl,by simp,by simp⟩

/-- From each selected difference keep the t odd slots in an interval of length 2t. -/
lemma one_band {X L t C : ℕ}
    (pack : ∀ D : Finset ℕ,
      (∀ d ∈ D, Even d ∧ X ≤ d+L ∧ d+t ≤ 2*X ∧
        ∀ r : ℕ, r ≤ t → r.Prime → ¬ (d+r).Prime) →
      (∀ d ∈ D, ∀ e ∈ D, d < e → d+t ≤ e) → t*D.card ≤ C) :
    ∃ E : Finset ℕ, E.card ≤ C ∧
      ∀ p : ℕ, X ≤ p → p ≤ 2*X → Odd p → p ∉ E →
      ∀ m : ℕ, t < m → m ≤ 2*t → m ≤ L → m ≤ p → Odd m →
        ∃ s r : ℕ, (p-s).Prime ∧ r.Prime ∧ s+r=m := by
  classical
  let F := (Icc 0 (2*X)).filter fun d =>
    Even d ∧ X ≤ d+L ∧ d+t ≤ 2*X ∧
    ∀ r : ℕ, r ≤ t → r.Prime → ¬ (d+r).Prime
  obtain ⟨D,sub,sep,cov⟩ := left_net F t
  have bd := pack D (fun d hd => (mem_filter.mp (sub hd)).2) sep
  let slots := fun e => (range t).image fun i => e+t+1 + (e+t)%2 + 2*i
  refine ⟨D.biUnion slots,?_,?_⟩
  · calc
      _ ≤ ∑ e ∈ D, (slots e).card := card_biUnion_le
      _ ≤ ∑ _ ∈ D, t :=
        sum_le_sum (fun _ _ => card_image_le.trans_eq (card_range _))
      _ = t*D.card := by simp [mul_comm]
      _ ≤ C := bd
  · intro p lo hi op good m tm mt ml mp om
    apply (pair_iff mp).mpr
    by_contra! miss
    obtain ⟨a,ha⟩ := op
    obtain ⟨b,hb⟩ := om
    have hf : p-m ∈ F := by
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _,by omega⟩,
        ⟨a-b,by omega⟩,by omega,by omega,fun r hr => miss r (by omega)⟩
    obtain ⟨e,he,left,right⟩ := cov (p-m) hf
    apply good
    refine mem_biUnion.mpr ⟨e,he,mem_image.mpr ?_⟩
    exact ⟨(p-(e+t+1))/2,mem_range.mpr (by omega),by omega⟩

/-- Combine consecutive bands. The lower endpoint is open and the upper endpoint is
closed. -/
lemma many_bands {X L B C : ℕ}
    (pack : ∀ t : ℕ, B ≤ t → t ≤ L → ∀ D : Finset ℕ,
      (∀ d ∈ D, Even d ∧ X ≤ d+L ∧ d+t ≤ 2*X ∧
        ∀ r : ℕ, r ≤ t → r.Prime → ¬ (d+r).Prime) →
      (∀ d ∈ D, ∀ e ∈ D, d < e → d+t ≤ e) → t*D.card ≤ C)
    (k : ℕ) :
    ∃ E : Finset ℕ, E.card ≤ k*C ∧
      ∀ p : ℕ, X ≤ p → p ≤ 2*X → Odd p → p ∉ E →
      ∀ m : ℕ, B < m → m ≤ 2^k * B → m ≤ L → m ≤ p → Odd m →
        ∃ s r : ℕ, (p-s).Prime ∧ r.Prime ∧ s+r=m := by
  induction k with
  | zero =>
    refine ⟨∅,by simp,?_⟩
    intro p _ _ _ _ m hm h
    simp only [pow_zero, one_mul] at h
    exact (hm.not_ge h).elim
  | succ k ih =>
    obtain ⟨E,cardE,old⟩ := ih
    let t := 2^k*B
    have bt : B ≤ t := Nat.le_mul_of_pos_left _ (by positivity)
    by_cases stop : L ≤ t
    · refine ⟨E,cardE.trans (Nat.mul_le_mul_right C (Nat.le_succ _)),?_⟩
      intro p lo hi op hp m bm _ ml
      exact old p lo hi op hp m bm (ml.trans stop) ml
    obtain ⟨F,cardF,new⟩ := one_band (pack t bt (by omega))
    refine ⟨E ∪ F,(card_union_le _ _).trans ?_,?_⟩
    · rw [Nat.succ_mul]
      exact Nat.add_le_add cardE cardF
    · intro p lo hi op hp m bm ub ml mp om
      by_cases prev : m ≤ t
      · exact old p lo hi op (fun h => hp (mem_union_left _ h)) m bm prev ml mp om
      · exact new p lo hi op (fun h => hp (mem_union_right _ h)) m (by omega)
          (by unfold t; rw [pow_succ] at ub; convert ub using 1; ring) ml mp om

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos17_erdos_17_R1_H2_R2.H3 := by
  intro h₁ h₂ h₃ h₄ N
  obtain ⟨U,early⟩ := short_list h₁ h₂ h₃
  obtain ⟨u,hu,h,hh,pack⟩ := h₄ (U+N+8)
  let z := 2^h
  have uh : u ≤ h := (Nat.le_self_pow (by decide) u).trans hh
  have hz : h ≤ z := Nat.lt_two_pow_self.le
  have zp : 8 ≤ z := by omega
  have bp : 0 < u^18 := pow_pos (by omega) _
  obtain ⟨P,pc,tests⟩ := early u (by omega) h hh
  obtain ⟨E,ec,late⟩ := many_bands pack (4*h+4)
  have bound := scale_room h
  have can : z^6 + E.card ≤ (4*h+5)*z^6 := by
    calc
      _ ≤ z^6 + (4*h+4)*z^6 := Nat.add_le_add_left ec _
      _ = _ := by ring
  have top : z^4+8 ≤ 2^(4*h+4)*u^18 :=
    bound.trans (Nat.le_mul_of_pos_right _ bp)
  refine ⟨z^2,le_trans (by omega : N ≤ z) (Nat.le_self_pow (by decide) _),P \ E,?_,?_⟩
  · rw [← pow_mul]
    have size : (4*h+5)*z^6 < P.card := pc
    have := card_le_card_sdiff_add_card (s := P) (t := E)
    change z^6 < (P \ E).card
    omega
  · intro p hp
    obtain ⟨inside,outside⟩ := mem_sdiff.mp hp
    obtain ⟨lo,hi,pr,test⟩ := tests p inside
    rw [← pow_mul]
    refine ⟨lo,hi,pr,?_⟩
    intro m h9 ml mp om cm
    by_cases sm : m ≤ u^18
    · exact test m h9 sm om cm
    · have ge : 8 ≤ p := zp.trans ((Nat.le_self_pow (by decide : 8 ≠ 0) z).trans lo)
      have op := pr.odd_of_ne_two (by omega)
      rw [← pow_mul] at ml
      exact late p lo hi op outside m (by omega) (ml.trans top) ml mp om


/-- A composite deficit that cannot be witnessed by any shift up to B.
Take a = 2B+3 and m = a+2a!. Then a-s is a proper divisor of m-s
throughout the entire initial interval. -/
lemma obstruction (B : ℕ) :
    ∃ m : ℕ, B < m ∧ 9 ≤ m ∧ Odd m ∧ ¬ m.Prime ∧
      ∀ s : ℕ, s ≤ B → ¬ (m-s).Prime := by
  let a := 2*B+3
  let m := a + 2*a.factorial
  have pa : 3 ≤ a := by unfold a; omega
  have fa : 6 ≤ a.factorial := Nat.factorial_le pa
  have no (s : ℕ) (hs : s ≤ B) : ¬ (m-s).Prime := by
    have lower : 2 ≤ a-s := by unfold a; omega
    have dvd := Nat.dvd_factorial (by omega : 0 < a-s) (Nat.sub_le a s)
    have e : m-s = a-s + 2*a.factorial := by unfold m; omega
    intro pr
    exact (Nat.prime_def_lt'.mp pr).2 (a-s) lower (by omega)
      (e.symm ▸ dvd_add (dvd_refl (a-s)) (dvd_mul_of_dvd_right dvd 2))
  refine ⟨m,?_,?_,⟨B+1+a.factorial,?_⟩,by simpa using no 0 (Nat.zero_le _),no⟩
  · unfold m a
    omega
  · unfold m
    omega
  · unfold m a
    ring

/-- Iteration forces k distinct positive shifts in a bounded interval.
The bound depends only on k. -/
lemma force_many (k : ℕ) :
    ∃ B : ℕ, ∀ p : ℕ,
      (∀ m : ℕ, 9 ≤ m → m ≤ B → Odd m → ¬ m.Prime →
        ∃ s r : ℕ, (p-s).Prime ∧ r.Prime ∧ s+r=m) →
      ∃ S ⊆ Icc 1 B, S.card = k ∧ ∀ s ∈ S, (p-s).Prime := by
  induction k with
  | zero => exact ⟨0,fun _ _ => ⟨∅,empty_subset _,card_empty,by simp⟩⟩
  | succ k ih =>
    obtain ⟨B,old⟩ := ih
    obtain ⟨m,hb,h9,ho,hc,no⟩ := obstruction B
    refine ⟨m,?_⟩
    intro p pass
    obtain ⟨s,r,hp,hr,e⟩ := pass m h9 le_rfl ho hc
    have far : B < s := by
      by_contra! le
      exact no s le (by rwa [show m-s = r by omega])
    obtain ⟨S,sub,sc,ts⟩ := old p (fun a ha h => pass a ha (h.trans hb.le))
    have fresh : s ∉ S := fun hs => far.not_ge (mem_Icc.mp (sub hs)).2
    refine ⟨insert s S,insert_subset (mem_Icc.mpr ⟨by omega,by omega⟩) ?_,
      by rw [card_insert_of_notMem fresh,sc],?_⟩
    · exact Subset.trans sub (Icc_subset_Icc le_rfl hb.le)
    · intro x hx
      rcases mem_insert.mp hx with rfl | h
      · exact hp
      · exact ts x h

/-- A necessary consequence of the assigned step. For each k there is
one fixed set of k positive shifts with many simultaneous prime
translates on cofinally many scales. Choosing the pattern after choosing
the scale would give a weaker statement. -/
lemma necessary_patterns (h : OMA.R_Erdos17_erdos_17_R1_H2_R2.H3) (k : ℕ) :
    ∃ B : ℕ, ∃ S ⊆ Icc 1 B, S.card = k ∧
      ∀ N : ℕ, ∃ n ≥ N, ∃ P : Finset ℕ, n^3 < B.choose k * P.card ∧
        ∀ p ∈ P, n^4 ≤ p ∧ p ≤ 2*n^4 ∧ p.Prime ∧ ∀ s ∈ S, (p-s).Prime := by
  classical
  obtain ⟨B,force⟩ := force_many k
  let C := powersetCard k (Icc 1 B)
  have count : C.card = B.choose k := by simp [C,card_powersetCard,Nat.card_Icc]
  refine ⟨B,?_⟩
  by_contra! no
  have avoid (S : Finset ℕ) (hs : S ∈ C) : ∃ N : ℕ,
      ∀ n ≥ N, ∀ P : Finset ℕ, n^3 < C.card * P.card →
        ¬ (∀ p ∈ P, n^4 ≤ p ∧ p ≤ 2*n^4 ∧ p.Prime ∧ ∀ s ∈ S, (p-s).Prime) := by
    obtain ⟨sub,size⟩ := mem_powersetCard.mp hs
    obtain ⟨N,hN⟩ := no S sub size
    refine ⟨N,fun n hn P hp z => ?_⟩
    rw [count] at hp
    obtain ⟨p,pP,fail⟩ := hN n hn P hp
    obtain ⟨lo,hi,pr,pat⟩ := z p pP
    obtain ⟨s,hs,notprime⟩ := fail lo hi pr
    exact notprime (pat s hs)
  choose! N hN using avoid
  obtain ⟨n,hn,P,pc,good⟩ := h (B+C.sup N)
  let T := fun S : Finset ℕ => P.filter fun p => ∀ s ∈ S, (p-s).Prime
  have cover : P ⊆ C.biUnion T := by
    intro p hp
    obtain ⟨lo,hi,pr,test⟩ := good p hp
    have bn : B ≤ n := by omega
    have bn2 := bn.trans (Nat.le_self_pow (by decide : 2 ≠ 0) n)
    have bp := (bn.trans (Nat.le_self_pow (by decide : 4 ≠ 0) n)).trans lo
    obtain ⟨S,sb,sc,pass⟩ := force p (fun m h9 hm => test m h9 (by omega) (hm.trans bp))
    exact mem_biUnion.mpr ⟨S,mem_powersetCard.mpr ⟨sb,sc⟩,mem_filter.mpr ⟨hp,pass⟩⟩
  have total := pc.trans_le ((card_le_card cover).trans card_biUnion_le)
  have small (S) (hs : S ∈ C) : C.card * (T S).card ≤ n^3 := by
    by_contra! more
    have cut := le_sup (f := N) hs
    apply hN S hs n (by omega) (T S) more
    intro p hp
    obtain ⟨pP,t⟩ := mem_filter.mp hp
    obtain ⟨lo,hi,pr,_⟩ := good p pP
    exact ⟨lo,hi,pr,t⟩
  have cp : 0 < C.card := by
    by_contra! z
    have e : C = ∅ := card_eq_zero.mp (by omega)
    simp [e] at total
  have sm := sum_le_sum small
  rw [← mul_sum, sum_const,smul_eq_mul] at sm
  exact (Nat.mul_lt_mul_of_pos_left total cp).not_ge sm

open Filter
open scoped Topology

/-- A different necessary condition. One infinite admissible set of even
shifts suffices to complement every odd m at least three. Each finite
prefix of its indicator is realized exactly at arbitrarily large prime
endpoints. Compactness gives consistency across the prefixes. -/
lemma coherent (h : OMA.R_Erdos17_erdos_17_R1_H2_R2.H3) : ∃ T : Set ℕ, 0 ∈ T ∧ T.Infinite ∧
    (∀ m : ℕ, 3 ≤ m → Odd m → ∃ s ∈ T, (m-s).Prime) ∧
    (∀ B N : ℕ, ∃ p ≥ N, p.Prime ∧ ∀ s ≤ B, s ∈ T ↔ (p-s).Prime) ∧
    (∀ s ∈ T, Even s) ∧ (∀ q : ℕ, q.Prime → ∃ c < q, ∀ s ∈ T, s%q ≠ c) := by
  classical
  have chooseP (i : ℕ) : ∃ p ≥ i, p.Prime ∧
      ∀ m : ℕ, 3 ≤ m → m ≤ i → Odd m → ∃ s ≤ m, (p-s).Prime ∧ (m-s).Prime := by
    obtain ⟨n,hn,P,hP,good⟩ := h i
    obtain ⟨p,hp⟩ := card_pos.mp ((Nat.zero_le _).trans_lt hP)
    obtain ⟨lb,_,pr,test⟩ := good p hp
    have ip := (hn.trans (Nat.le_self_pow (by decide : 4 ≠ 0) n)).trans lb
    refine ⟨p,ip,pr,?_⟩
    intro m hm mi odd
    by_cases mp : m.Prime
    · exact ⟨0,by omega,by simpa,by simpa⟩
    have h9 : 9 ≤ m := by
      by_contra! lt
      interval_cases m <;> norm_num at *
    have in2 := hn.trans (Nat.le_self_pow (by decide : 2 ≠ 0) n)
    obtain ⟨s,r,ps,rp,e⟩ := test m h9 (by omega) (mi.trans ip) odd mp
    exact ⟨s,by omega,ps,by rwa [show m-s = r by omega]⟩
  choose p big isP hit using chooseP
  let f (i s : ℕ) := decide ((p i - s).Prime)
  obtain ⟨g,φ,inc,conv⟩ := CompactSpace.tendsto_subseq f
  let T := {s : ℕ | g s = true}
  have uniform (B : ℕ) : ∀ᶠ j in atTop, ∀ s ≤ B, s ∈ T ↔ (p (φ j) - s).Prime := by
    have point (s) : ∀ᶠ j in atTop, f (φ j) s = g s :=
      (tendsto_pi_nhds.mp conv s).eventually
        (show ∀ᶠ b in 𝓝 (g s), b = g s by simp [nhds_discrete])
    filter_upwards [(eventually_all_finset (Iic B)).mpr (fun s _ => point s)] with j hj
    intro s hs
    change g s = true ↔ _
    rw [← hj s (mem_Iic.mpr hs)]
    simp [f]
  have real (B N : ℕ) : ∃ a ≥ N, a.Prime ∧ ∀ s ≤ B, s ∈ T ↔ (a-s).Prime := by
    obtain ⟨j,hj,b⟩ := ((uniform B).and (eventually_ge_atTop N)).exists
    exact ⟨p (φ j),b.trans ((inc.id_le _).trans (big _)),isP _,hj⟩
  have cover (m : ℕ) (hm : 3 ≤ m) (om : Odd m) : ∃ s ∈ T, (m-s).Prime := by
    obtain ⟨j,hj,b⟩ := ((uniform m).and (eventually_ge_atTop m)).exists
    obtain ⟨s,sm,ps,ms⟩ := hit (φ j) m hm (b.trans (inc.id_le _)) om
    exact ⟨s,(hj s sm).mpr ps,ms⟩
  refine ⟨T,?_,Set.infinite_iff_exists_gt.mpr ?_,cover,real,?_,?_⟩
  · obtain ⟨a,_,pa,h⟩ := real 0 0
    exact (h 0 le_rfl).mpr (by simpa)
  · intro B
    obtain ⟨m,_,h9,om,_,no⟩ := obstruction B
    obtain ⟨s,hs,hp⟩ := cover m (by omega) om
    exact ⟨s,hs,lt_of_not_ge (fun h => no s h hp)⟩
  · intro s hs
    obtain ⟨a,ha,pa,w⟩ := real s (s+3)
    obtain ⟨x,hx⟩ := pa.odd_of_ne_two (by omega)
    obtain ⟨y,hy⟩ := ((w s le_rfl).mp hs).odd_of_ne_two (by omega)
    exact ⟨x-y,by omega⟩
  · intro q hq
    by_contra! bad
    choose! a ha using bad
    let B := (range q).sup a
    obtain ⟨r,hr,_,w⟩ := real B (B+q+1)
    have c := Nat.mod_lt r hq.pos
    have le : a (r%q) ≤ B := le_sup (f := a) (mem_range.mpr c)
    obtain ⟨hs,eq⟩ := ha (r%q) c
    have hd : q ∣ r-a (r%q) := (Nat.modEq_iff_dvd' (by omega)).mp eq
    have := ((w _ le).mp hs).dvd_iff_eq hq.ne_one |>.mp hd
    omega

end OMA.R_Erdos17_erdos_17_R1_H2_R2_H3_R1
