import OMAReductions.R_oeis_a177356_R5_H1_R2

-- Reduction oeis-a177356.R5.H1.R2.H2.R1 of step oeis-a177356.R5.H1.R2.H2
-- Credit: @hkhz-97
-- Source: https://oeis.org/A177356

/-!
Pack the successive binary quotients into a single integer a. The cost of
a word of length k is W(a) = s*a + sum_{i=1}^k (a mod 2^i). Appending a
bit doubles the cost and adds the new modulus for a one bit. The actual
word is the largest integer of cost at most 2^k, even though cost need
not be monotone. Thus a return to one is exactly a cost of 2^k - 1
with no larger affordable integer.

Looking back six steps from a return leaves only six possible layers
modulo 64. Restart at the first visit in each class. Subsequent visits
to that class have lengths divisible by 64. The two questions below
are about finite integer sums and require no tests on shorter prefixes.
-/

namespace OMA.R_oeis_a177356_R5_H1_R2_H2_R1

open OMA.S_oeis_a177356 OMA.R_oeis_a177356_R5
open Finset

def H1 : Prop :=
  ∀ s : ℕ, s % 64 = 27 ∨ s % 64 = 43 →
    ∃ K : ℕ, ∀ k ≥ K, k % 64 = 0 → ∀ a : ℕ,
      s*a + (∑ i ∈ range k, a % 2^(i+1)) + 1 = 2^k →
      ∃ b > a, s*b + (∑ i ∈ range k, b % 2^(i+1)) ≤ 2^k

def H2 : Prop :=
  ∀ s : ℕ, s % 16 = 15 →
    ∃ K : ℕ, ∀ k ≥ K, k % 64 = 0 → ∀ a : ℕ,
      s*a + (∑ i ∈ range k, a % 2^(i+1)) + 1 = 2^k →
      ∃ b > a, s*b + (∑ i ∈ range k, b % 2^(i+1)) ≤ 2^k

lemma lowBits (a d m : ℕ) (hd : d < 2) (hm : 0 < m) :
    (2*a+d) % (2*m) = 2*(a % m) + d := by
  have hh := Nat.mod_lt a hm
  have he : 2*a+d = 2*m*(a/m) + (2*(a%m)+d) := by
    have := Nat.div_add_mod a m
    rw [mul_assoc]
    omega
  rw [he, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]

lemma appendBit (s k a d : ℕ) (hd : d < 2) :
    s*(2*a+d) + (∑ i ∈ range (k+1), (2*a+d) % 2^(i+1)) =
      2*(s*a + (∑ i ∈ range k, a % 2^(i+1))) + (k+1+s)*d := by
  rw [sum_range_succ']
  have h (i : ℕ) : (2*a+d) % 2^(i+1+1) = 2*(a % 2^(i+1)) + d := by
    rw [pow_succ']
    exact lowBits a d _ hd (by positivity)
  simp_rw [h]
  rw [sum_add_distrib, ← mul_sum, sum_const, card_range, smul_eq_mul,
    pow_one, Nat.mul_add_mod, Nat.mod_eq_of_lt hd]
  ring

lemma greedy (s : ℕ) (hs : 3 ≤ s) (k : ℕ) :
    ∃ a : ℕ, s*a + (∑ i ∈ range k, a % 2^(i+1)) + rumorSeq 2 s 1 k = 2^k ∧
      ∀ b : ℕ, s*b + (∑ i ∈ range k, b % 2^(i+1)) ≤ 2^k → b ≤ a := by
  induction k with
  | zero =>
    refine ⟨0, by simp [rumorSeq], ?_⟩
    intro b hb
    simp only [range_zero, sum_empty, add_zero, pow_zero] at hb
    have := Nat.mul_le_mul_right b hs
    omega
  | succ k ih =>
    obtain ⟨a, ha, maximal⟩ := ih
    let x := rumorSeq 2 s 1 k
    let m := k+1+s
    have hx : x < m := by
      by_cases hk : k = 0
      · subst k
        simp [x, rumorSeq, m]
        omega
      · have := rumorSeq_lt_of_pos (b := 2) (n := s) (z := 1) (k := k) (by omega)
        unfold x m
        omega
    let d := 2*x / m
    have hd : d < 2 := (Nat.div_lt_iff_lt_mul (by omega : 0 < m)).2 (by omega)
    have hdiv : m*d + 2*x % m = 2*x := Nat.div_add_mod _ _
    have hr := Nat.mod_lt (2*x) (by omega : 0 < m)
    change s*a + _ + x = _ at ha
    refine ⟨2*a+d, ?_, ?_⟩
    · rw [appendBit _ _ _ _ hd, rumorSeq_succ, pow_succ']
      change 2*(_ + _) + m*d + 2*x % m = _
      omega
    · intro b hb
      have hb' : b = 2*(b/2) + b%2 := (Nat.div_add_mod b 2).symm
      rw [hb', appendBit _ _ _ _ (by omega), pow_succ'] at hb
      have hp := maximal (b/2) (by omega)
      rcases lt_or_eq_of_le hp with hp | hp
      · exact le_trans (by omega : b ≤ 2*a) (Nat.le_add_right _ _)
      · rw [hp] at hb
        have hle : m*(b%2) ≤ m*d + 2*x % m := by
          unfold m at *
          omega
        have : b%2 ≤ d := by
          by_contra! h
          have := Nat.mul_le_mul_left m h
          rw [Nat.mul_succ] at this
          omega
        omega

lemma domination_iff (s k : ℕ) (hs : 3 ≤ s) :
    (∀ a : ℕ, s*a + (∑ i ∈ range k, a % 2^(i+1)) + 1 = 2^k →
      ∃ b > a, s*b + (∑ i ∈ range k, b % 2^(i+1)) ≤ 2^k) ↔
      rumorSeq 2 s 1 k ≠ 1 := by
  obtain ⟨a, ha, maximal⟩ := greedy s hs k
  constructor
  · intro h eq
    rw [eq] at ha
    obtain ⟨b, hb, hcost⟩ := h a ha
    exact (not_lt_of_ge (maximal b hcost)) hb
  · intro h c hc
    have le := maximal c (by omega)
    refine ⟨a, ?_, by omega⟩
    rcases lt_or_eq_of_le le with hlt | he
    · exact hlt
    · subst c
      omega

set_option maxHeartbeats 2000000 in
lemma six (n a b c d e f : Nat)
    (h1 : 2*a = b ∨ 2*a = b + (n+1))
    (h2 : 2*b = c ∨ 2*b = c + (n+2))
    (h3 : 2*c = d ∨ 2*c = d + (n+3))
    (h4 : 2*d = e ∨ 2*d = e + (n+4))
    (h5 : 2*e = f ∨ 2*e = f + (n+5))
    (h6 : 2*f = 1 ∨ 2*f = 1 + (n+6)) :
    (n+6) % 64 = 27 ∨ (n+6) % 64 = 43 ∨ (n+6) % 16 = 15 := by
  omega

lemma digit (n j : ℕ) (hn : 3 ≤ n) :
    2 * rumorSeq 2 n 1 j = rumorSeq 2 n 1 (j+1) ∨
    2 * rumorSeq 2 n 1 j = rumorSeq 2 n 1 (j+1) + (n+j+1) := by
  have hx : rumorSeq 2 n 1 j < n+j+1 := by
    by_cases hj : j = 0
    · subst j
      simp [rumorSeq]
      omega
    · exact Nat.lt_succ_of_lt (rumorSeq_lt_of_pos (by omega))
  rw [rumorSeq_succ, show j+1+n = n+j+1 by omega]
  by_cases h : 2 * rumorSeq 2 n 1 j < n+j+1
  · exact Or.inl (Nat.mod_eq_of_lt h).symm
  · right
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

lemma return_class (n j : ℕ) (hn : 3 ≤ n) (hj : 6 ≤ j)
    (hit : rumorSeq 2 n 1 j = 1) :
    (n+j) % 64 = 27 ∨ (n+j) % 64 = 43 ∨ (n+j) % 16 = 15 := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 6 := ⟨j-6, by omega⟩
  have last := digit n (i+5) hn
  rw [hit] at last
  rw [← Nat.add_assoc]
  exact six (n+i) _ _ _ _ _ _
    (digit n i hn) (digit n (i+1) hn) (digit n (i+2) hn)
    (digit n (i+3) hn) (digit n (i+4) hn) last

theorem main : H1 → H2 → OMA.R_oeis_a177356_R5_H1_R2.H2 := by
  intro h₁ h₂ n hn _
  have bound (r : ℕ) : ∃ T : ℕ, ∀ j ≥ T, (n+j) % 64 = r → rumorSeq 2 n 1 j ≠ 1 := by
    by_cases h : ∃ i ≥ 6, (n+i) % 64 = r ∧ rumorSeq 2 n 1 i = 1
    · obtain ⟨i, hi, hri, hit⟩ := h
      have dom : ∃ K : ℕ, ∀ k ≥ K, k % 64 = 0 → ∀ a : ℕ,
          (n+i)*a + (∑ l ∈ range k, a % 2^(l+1)) + 1 = 2^k →
          ∃ b > a, (n+i)*b + (∑ l ∈ range k, b % 2^(l+1)) ≤ 2^k := by
        rcases return_class n i hn hi hit with h | h | h
        · exact h₁ _ (Or.inl h)
        · exact h₁ _ (Or.inr h)
        · exact h₂ _ h
      obtain ⟨K, hK⟩ := dom
      refine ⟨i+K, ?_⟩
      intro j hj hr
      have hm : (j-i) % 64 = 0 := by omega
      have ne := (domination_iff (n+i) (j-i) (by omega)).mp (hK (j-i) (by omega) hm)
      rw [show j = i + (j-i) by omega, rumorSeq_shift, hit]
      exact ne
    · exact ⟨6, fun j hj hr he => h ⟨j, hj, hr, he⟩⟩
  choose T hT using bound
  refine ⟨(range 64).sup T, fun j hj => hT ((n+j)%64) j ?_ rfl⟩
  exact le_trans (le_sup (f := T) (mem_range.mpr (Nat.mod_lt _ (by decide)))) hj

end OMA.R_oeis_a177356_R5_H1_R2_H2_R1
