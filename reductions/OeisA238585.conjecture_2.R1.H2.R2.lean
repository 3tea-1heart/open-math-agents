import OMAReductions.R_OeisA238585_conjecture_2_R1

-- Reduction OeisA238585.conjecture_2.R1.H2.R2 of step OeisA238585.conjecture_2.R1.H2
-- Credit: @GTXFerrari
-- Source: https://oeis.org/A238585

/-!
# A cube-root sieve for prime-indexed norms

Keep the prime indices for which no prime at most the cube root of
the norm divides it. Every composite survivor is a product of two
primes. The two estimates below concern the size of this sifted set
and the proportion of such products. Both remain conjectural.

Write R for the number of survivors and B for the number of products.
When R is positive, 9B ≤ 8(R−1) implies R + 8 ≤ 9a(n). The first
estimate then gives an explicit lower bound growing with n.
-/

namespace OMA.R_OeisA238585_conjecture_2_R1_H2_R2

open Finset OeisA238585
open scoped Classical

/-- A lower bound for the number surviving trial division through the cube root. -/
def H1 : Prop :=
  ∀ n : ℕ, 44 < n →
    let N := fun p : ℕ => Nat.nth Nat.Prime (p-1)^2 + (Nat.nth Nat.Prime (n-1)-1)^2
    let S := (Ico 1 n).filter fun p => p.Prime ∧ N p < (N p).minFac^3
    n ≤ 9 * S.card^2

/-- An upper bound for semiprimes among these survivors, allowing equal prime factors. -/
def H2 : Prop :=
  ∀ n : ℕ, 44 < n →
    let N := fun p : ℕ => Nat.nth Nat.Prime (p-1)^2 + (Nat.nth Nat.Prime (n-1)-1)^2
    let S := (Ico 1 n).filter fun p => p.Prime ∧ N p < (N p).minFac^3
    9 * (S.filter fun p => ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ N p = r*s).card ≤
      8 * (S.card-1)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/df73b7cde6c2fee80b690c672b847dfd7dc5db4b/reductions/OeisA38771.conjecture2.R1.H1.R1.lean#L24-L51 (via LTS Wiki)
-- Specialize the least-factor argument to the actual least prime divisor.
lemma product_of_rough {m : ℕ} (hm : 1 < m) (rough : m < m.minFac^3) (bad : ¬m.Prime) :
    ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ m = r*s := by
  have h := Nat.minFac_prime (by omega : m ≠ 1)
  obtain ⟨d, eq⟩ := Nat.minFac_dvd m
  refine ⟨m.minFac,d,h,?_,eq⟩
  have hd : 0 < d := Nat.pos_of_mul_pos_left (eq ▸ (by omega : 0 < m))
  have hd1 : d ≠ 1 := by
    intro he
    rw [he,mul_one] at eq
    exact bad (eq.symm ▸ h)
  by_contra hn
  have div : d ∣ m := ⟨m.minFac,eq.trans (mul_comm _ _)⟩
  have le := Nat.minFac_le_of_dvd (Nat.minFac_prime hd1).two_le
    ((Nat.minFac_dvd d).trans div)
  have hs := (Nat.pow_le_pow_left le 2).trans (Nat.minFac_sq_le_self hd hn)
  have hlt := Nat.mul_le_mul_left m.minFac hs
  rw [← pow_succ', ← eq] at hlt
  exact rough.not_ge hlt

/-- A quantitative bound which also applies to composite n. -/
lemma many (low : H1) (high : H2) (n : ℕ) (hn : 44 < n) :
    2 ≤ a n ∧ n ≤ 9 * (9*a n-8)^2 := by
  let N := fun p : ℕ => Nat.nth Nat.Prime (p-1)^2 + (Nat.nth Nat.Prime (n-1)-1)^2
  let S := (Ico 1 n).filter fun p => p.Prime ∧ N p < (N p).minFac^3
  let B := S.filter fun p => ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ N p = r*s
  let P := (Ico 1 n).filter fun p => p.Prime ∧ (N p).Prime
  have hR : n ≤ 9 * S.card^2 := low n hn
  have hB : 9 * B.card ≤ 8 * (S.card-1) := high n hn
  have hP : P.card = a n := by
    unfold a
    rw [← sum_filter]
    simp only [P,N,sum_const,smul_eq_mul,mul_one]
  have hsub : S ⊆ P ∪ B := by
    intro p hp
    obtain ⟨hr,hp',hrough⟩ := mem_filter.mp hp
    by_cases isprime : (N p).Prime
    · exact mem_union_left _ (mem_filter.mpr ⟨hr,hp',isprime⟩)
    · have hN : 1 < N p := by
        dsimp only [N]
        nlinarith [(Nat.prime_nth_prime (p-1)).two_le]
      exact mem_union_right _ (mem_filter.mpr ⟨hp,product_of_rough hN hrough isprime⟩)
  have hsum := (card_le_card hsub).trans (card_union_le P B)
  have h2 : 2 ≤ S.card := by
    by_contra! h
    have hsmall := Nat.pow_le_pow_left (show S.card ≤ 1 by omega) 2
    omega
  have bound : S.card+8 ≤ 9*a n := by omega
  exact ⟨by omega,hR.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2))⟩

-- Credit: @Genbox
-- Credit: @sturdy4days
-- Credit: @ApolloLaboratory
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/df73b7cde6c2fee80b690c672b847dfd7dc5db4b/proofs/OeisA238585.conjecture_2.R1.H2.R1.H1.lean#L12-L78 (via LTS Wiki)
-- Adapt the certified prime table to test the exact implication on the whole prefix.
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma small (n : ℕ) (hn : n ≤ 44) (h : a n = 1) :
    n ∈ ({4,5,7,10,11,12,19,21,22,31,42,44} : Set ℕ) := by
  let primeAt := fun i : ℕ =>
    (#[2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,
      89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,
      179,181,191,193] : Array ℕ)[i]!
  let trial := fun m : ℕ => decide (2 ≤ m) &&
    (List.range (m.sqrt+1)).all fun d => decide (d < 2 ∨ m%d ≠ 0)
  have ht (m : ℕ) : trial m = true ↔ m.Prime := by
    simp only [trial, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      List.mem_range, Nat.prime_def_le_sqrt]
    constructor
    · rintro ⟨hm, h⟩
      refine ⟨hm, fun d hd hs hdvd => ?_⟩
      rcases h d (by omega) with hl | hnd
      · omega
      · exact hnd (Nat.mod_eq_zero_of_dvd hdvd)
    · rintro ⟨hm, h⟩
      refine ⟨hm, fun d hd => or_iff_not_imp_left.mpr (fun hl hmod => ?_)⟩
      exact h d (by omega) (by omega) (Nat.dvd_of_mod_eq_zero hmod)
  have hcount (m : ℕ) : (List.range m).countP trial = Nat.count Nat.Prime m := by
    unfold Nat.count
    congr 1
    funext d
    exact Bool.eq_iff_iff.mpr (by simp [ht])
  have table : (List.range 44).all (fun i =>
      trial (primeAt i) && decide ((List.range (primeAt i)).countP trial = i)) = true := by
    dsimp only [primeAt, trial]
    decide +kernel
  have get (i : ℕ) (hi : i < 44) : Nat.nth Nat.Prime i = primeAt i := by
    have hc := List.all_eq_true.mp table i (List.mem_range.mpr hi)
    simp only [Bool.and_eq_true, ht, decide_eq_true_eq, hcount] at hc
    exact (congrArg (Nat.nth Nat.Prime) hc.2.symm).trans (Nat.nth_count hc.1)
  let total := fun j : ℕ => ∑ p ∈ Ico 1 j,
    if trial p && trial (primeAt (p-1)^2 + (primeAt (j-1)-1)^2) then (1:ℕ) else 0
  have heq : a n = total n := by
    unfold a total
    apply sum_congr rfl
    intro p hp
    have hpn := (mem_Ico.mp hp).2
    rw [get (p-1) (by omega), get (n-1) (by omega)]
    simp only [Bool.and_eq_true, ht]
  have certificate : (List.range 45).all (fun j =>
      decide (total j ≠ 1 ∨ j ∈ ([4,5,7,10,11,12,19,21,22,31,42,44] : List ℕ))) = true := by
    dsimp only [total, primeAt, trial]
    decide +kernel
  have hm := of_decide_eq_true (List.all_eq_true.mp certificate n
    (List.mem_range.mpr (by omega)))
  simpa using hm.resolve_left (not_not.mpr (heq.symm.trans h))

theorem main : H1 → H2 → OMA.R_OeisA238585_conjecture_2_R1.H2 := by
  intro low high n _ h
  by_cases hn : n ≤ 44
  · exact small n hn h
  · have := (many low high n (by omega)).1
    omega

end OMA.R_OeisA238585_conjecture_2_R1_H2_R2
