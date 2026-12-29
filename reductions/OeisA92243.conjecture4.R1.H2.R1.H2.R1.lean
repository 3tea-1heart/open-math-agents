import OMAReductions.R_OeisA92243_conjecture4_R1_H2_R1

/-!
# Increasing prime gaps from clusters in arithmetic progressions

Use shifts of the form L! * 3^i for i < L. Every subsequence of these
shifts has increasing gaps. To ensure that no intervening primes spoil
this property, cover all the other offsets in the interval by fixed
prime divisors larger than its diameter. The two inputs concern prime
counts and finite congruences respectively. Neither involves prime gaps.
-/

namespace OMA.R_OeisA92243_conjecture4_R1_H2_R1_H2_R1

open Finset

private def shifts (L : ℕ) : Finset ℕ :=
  (range L).image fun i => L.factorial * 3 ^ i

private lemma growth (L : ℕ) :
    StrictMono (fun i : ℕ => L.factorial * 3 ^ i) := by
  intro i j hij
  exact Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right (by decide) hij)
    (Nat.factorial_pos L)

private lemma size (L : ℕ) : (shifts L).card = L := by
  rw [shifts, card_image_of_injective _ (growth L).injective, card_range]

private lemma misses (L q : ℕ) (hq : q.Prime) :
    ∃ r < q, ∀ s ∈ shifts L, s % q ≠ r := by
  by_cases h : q ≤ L
  · refine ⟨1, hq.one_lt, ?_⟩
    intro s hs
    obtain ⟨i, _, rfl⟩ := mem_image.mp hs
    have hd := dvd_mul_of_dvd_left (Nat.dvd_factorial hq.pos h) (3 ^ i)
    rw [Nat.mod_eq_zero_of_dvd hd]
    decide
  · have hc : ((shifts L).image fun s => s % q).card < (range q).card := by
      rw [card_range]
      exact lt_of_le_of_lt card_image_le (by rw [size]; omega)
    obtain ⟨r, hr, hn⟩ := exists_mem_notMem_of_card_lt_card hc
    exact ⟨r, mem_range.mp hr, fun s hs he => hn (mem_image.mpr ⟨s, hs, he⟩)⟩

private lemma separated {L y z : ℕ} (hy : y ∈ shifts L) (hz : z ∈ shifts L)
    (hlt : y < z) : 2 * y < z := by
  obtain ⟨i, _, rfl⟩ := mem_image.mp hy
  obtain ⟨j, _, rfl⟩ := mem_image.mp hz
  have hij : i < j := (growth L).lt_iff_lt.mp hlt
  have he : L.factorial * 3 ^ (i + 1) ≤ L.factorial * 3 ^ j :=
    (growth L).monotone hij
  rw [pow_succ, ← mul_assoc] at he
  have hp : 0 < L.factorial * 3 ^ i := by positivity
  omega

/-- Count the indices of the prime hits. Their span contains at least
as many consecutive primes, all in the same interval. -/
private lemma block {S : Finset ℕ} {N D k : ℕ} (hN : 2 < N)
    (hc : k + 2 ≤ (S.filter fun s => (N + s).Prime).card)
    (hD : ∀ s ∈ S, s ≤ D) :
    ∃ i : ℕ, 1 ≤ i ∧ ∀ j ≤ k + 1, Nat.nth Nat.Prime (i + j) ∈ Icc N (N + D) := by
  let F := S.filter fun s => (N + s).Prime
  let f := fun s => Nat.count Nat.Prime (N + s)
  let A := F.image f
  have hit (s : ℕ) (hs : s ∈ F) : Nat.nth Nat.Prime (f s) = N + s :=
    Nat.nth_count (mem_filter.mp hs).2
  have hinj : Set.InjOn f (F : Set ℕ) := by
    intro s hs t ht he
    have hh := congrArg (Nat.nth Nat.Prime) he
    rw [hit s hs, hit t ht] at hh
    exact Nat.add_left_cancel hh
  have ha : k + 2 ≤ A.card := by
    rw [show A = F.image f from rfl, card_image_of_injOn hinj]
    exact hc
  have ne : A.Nonempty := card_pos.mp (by omega)
  have bounds (r : ℕ) (hr : r ∈ A) : Nat.nth Nat.Prime r ∈ Icc N (N + D) := by
    obtain ⟨s, hs, rfl⟩ := mem_image.mp hr
    rw [hit s hs]
    exact mem_Icc.mpr ⟨Nat.le_add_right _ _, Nat.add_le_add_left (hD s (mem_filter.mp hs).1) _⟩
  let i := A.min' ne
  let u := A.max' ne
  have lo : N ≤ Nat.nth Nat.Prime i := (mem_Icc.mp (bounds i (min'_mem A ne))).1
  have hi : Nat.nth Nat.Prime u ≤ N + D := (mem_Icc.mp (bounds u (max'_mem A ne))).2
  have span : A.card ≤ (Icc i u).card :=
    card_le_card fun r hr => mem_Icc.mpr ⟨min'_le A r hr, le_max' A r hr⟩
  rw [Nat.card_Icc] at span
  have mono := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  refine ⟨i, ?_, ?_⟩
  · by_contra! hz
    rw [show i = 0 by omega, Nat.nth_prime_zero_eq_two] at lo
    omega
  · intro j hj
    exact mem_Icc.mpr ⟨lo.trans (mono.monotone (by omega)), (mono.monotone (by omega)).trans hi⟩

/-- Prime clusters in a fixed progression. Each prime misses some residue
of the shifts and the progression preserves local solubility. -/
def H1 : Prop :=
  ∀ m : ℕ, ∃ L : ℕ, ∀ S : Finset ℕ, L ≤ S.card →
    (∀ q : ℕ, q.Prime → ∃ r < q, ∀ s ∈ S, s % q ≠ r) →
    ∀ M b : ℕ, 0 < M →
    (∀ q : ℕ, q.Prime → q ∣ M → ∀ s ∈ S, ¬ q ∣ b + s) →
    ∀ B : ℕ, ∃ n : ℕ, B < M * n + b ∧
      m ≤ (S.filter fun s => (M * n + b + s).Prime).card

/-- Finite congruence covering. Assign a different prime above D to
each forbidden shift and solve the simultaneous congruences. Every
prime in the modulus must be accounted for by such an assignment. -/
def H2 : Prop :=
  ∀ (D : ℕ) (T : Finset ℕ), ∃ M b : ℕ, 0 < M ∧
    (∀ t ∈ T, ∃ q : ℕ, q.Prime ∧ q ∣ M ∧ q ∣ b + t) ∧
    (∀ q : ℕ, q.Prime → q ∣ M → D < q ∧ ∃ t ∈ T, q ∣ b + t)

theorem main : H1 → H2 → OMA.R_OeisA92243_conjecture4_R1_H2_R1.H2 := by
  intro hc hs k
  have isolated :
      ∃ L N D : ℕ, 2 < N ∧
        k + 2 ≤ ((shifts L).filter fun s => (N + s).Prime).card ∧
        (∀ s ∈ shifts L, s ≤ D) ∧
        ∀ t ≤ D, (N + t).Prime → t ∈ shifts L := by
    obtain ⟨L, hL⟩ := hc (k + 2)
    let D := L.factorial * 3 ^ L
    have hD : ∀ s ∈ shifts L, s ≤ D := by
      intro s hs'
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hs'
      exact (growth L).monotone (mem_range.mp hi).le
    let T := range (D + 1) \ shifts L
    obtain ⟨M, b, hM, cover, support⟩ := hs D T
    have avoid : ∀ q : ℕ, q.Prime → q ∣ M → ∀ s ∈ shifts L, ¬ q ∣ b + s := by
      intro q hq hdiv s hs' hbad
      obtain ⟨hbig, t, ht, htq⟩ := support q hq hdiv
      obtain ⟨htD, hnot⟩ := mem_sdiff.mp ht
      have htlt := mem_range.mp htD
      have he : b + s ≡ b + t [MOD q] :=
        (Nat.modEq_zero_iff_dvd.mpr hbad).trans (Nat.modEq_zero_iff_dvd.mpr htq).symm
      have he' : s ≡ t [MOD q] := Nat.ModEq.add_left_cancel (Nat.ModEq.refl b) he
      exact hnot (he'.eq_of_lt_of_lt (lt_of_le_of_lt (hD s hs') hbig) (by omega) ▸ hs')
    obtain ⟨n, hn, hsize⟩ :=
      hL (shifts L) (size L).ge (misses L) M b hM avoid (M + 2)
    refine ⟨L, M * n + b, D, by omega, hsize, hD, ?_⟩
    intro t ht hp
    by_contra hnot
    obtain ⟨q, hq, hd, hbt⟩ := cover t (mem_sdiff.mpr ⟨mem_range.mpr (by omega), hnot⟩)
    have hdiv : q ∣ M * n + b + t := by
      rw [add_assoc]
      exact dvd_add (dvd_mul_of_dvd_left hd n) hbt
    have hle := Nat.le_of_dvd hM hd
    have he := (Nat.prime_dvd_prime_iff_eq hq hp).mp hdiv
    omega
  obtain ⟨L, N, D, hN, hsize, hD, hall⟩ := isolated
  obtain ⟨i, hi, hblock⟩ := block hN hsize hD
  have inside (j : ℕ) (hj : j ≤ k + 1) :
      Nat.nth Nat.Prime (i + j) - N ∈ shifts L := by
    obtain ⟨hl, hu⟩ := mem_Icc.mp (hblock j hj)
    apply hall _ (by omega)
    rw [Nat.add_sub_of_le hl]
    exact Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _
  refine ⟨i + 1, by omega, ?_⟩
  intro j hj
  have mono := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hy := inside (j + 1) (by omega)
  have hz := inside (j + 2) (by omega)
  have hm : Nat.nth Nat.Prime (i + (j + 1)) < Nat.nth Nat.Prime (i + (j + 2)) :=
    mono (by omega)
  have hx := (mem_Icc.mp (hblock j (by omega))).1
  have hlow := (mem_Icc.mp (hblock (j + 1) (by omega))).1
  have hsep := separated hy hz (by omega)
  unfold OeisA92243.primeGap
  rw [show i + 1 + j + 1 - 1 = i + 1 + j by omega,
      show i + 1 + j - 1 = i + j by omega,
      show i + 1 + j + 1 = i + (j + 2) by omega,
      show i + 1 + j = i + (j + 1) by omega]
  omega

end OMA.R_OeisA92243_conjecture4_R1_H2_R1_H2_R1
