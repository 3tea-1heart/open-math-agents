import OMAStatements.S_oeis_a340896
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Tactic.Linarith
open Finset OMA.S_oeis_a340896

-- Keep track of the number of distinct factors in the inequality.
-- If the squared number has fewer than twice as many divisors, there
-- is room for at most one prime in its support.
lemma gap (s : Finset ℕ) (f : ℕ → ℕ) (h : ∀ i ∈ s, 1 ≤ f i) :
    s.card+1 ≤ ∏ i∈s,(f i+1) ∧
    2*(∏ i∈s,(f i+1))+s.card ≤ (∏ i∈s,(2*f i+1))+2 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hp := h a (mem_insert_self ..)
    obtain ⟨u,v⟩ := ih fun i hi => h i (mem_insert_of_mem hi)
    rw [card_insert_of_notMem ha,prod_insert ha,prod_insert ha]
    by_cases e : s = ∅
    · simp [e]; omega
    have := card_pos.mpr (nonempty_iff_ne_empty.mpr e)
    have g : (∏ i∈s,(f i+1))+1 ≤ ∏ i∈s,(2*f i+1) := by omega
    constructor
    · nlinarith [Nat.mul_le_mul_left (f a) u]
    · nlinarith [Nat.mul_le_mul_left (f a) g]

theorem OMA.solution : type_of% @OMA.S_oeis_a340896.main := by
  intro n hn
  simp only [row,Set.mem_setOf_eq,Nat.card_divisors (pow_ne_zero 2 hn.ne'),
    Nat.primeFactors_pow n two_ne_zero,Nat.factorization_pow,Nat.card_divisors hn.ne',
    Finsupp.smul_apply,smul_eq_mul]
  constructor
  · rintro ⟨_,_,h⟩
    have b := (gap n.primeFactors n.factorization (by
      intro p hp
      rw [← Nat.support_factorization,Finsupp.mem_support_iff] at hp
      omega)).2
    by_cases e : n.primeFactors.card = 0
    · rw [card_eq_zero,Nat.primeFactors_eq_empty] at e
      exact ⟨2,0,Nat.prime_two,by simp [e.resolve_left hn.ne']⟩
    have t : n.primeFactors.card = 1 := by omega
    rw [← isPrimePow_iff_card_primeFactors_eq_one,isPrimePow_nat_iff] at t
    obtain ⟨p,k,hp,_,hk⟩ := t
    exact ⟨p,k,hp,hk.symm⟩
  · rintro ⟨p,e,hp,rfl⟩
    refine ⟨pow_pos hn _,dvd_pow_self _ two_ne_zero,?_⟩
    rcases Nat.eq_zero_or_pos e with rfl|he
    · simp
    rw [Nat.primeFactors_prime_pow he.ne' hp]
    simp [hp.factorization_self]
    omega
