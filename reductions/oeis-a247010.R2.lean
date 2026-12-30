import OMAStatements.S_oeis_a247010
import Mathlib

-- Reduction oeis-a247010.R2 of OEIS A247010
-- Credit: @TheBeems
-- @RuochengYan20's desk notes discuss rough triples, periodic twists
-- and a two-form parity test. Here we use the ordinary mean and parity
-- of the TOTAL number of prime factors with multiplicity. A 2:1 mixture
-- of totals four and five attains both thresholds without a prime triple.

namespace OMA.R_oeis_a247010_R2

theorem factors (n : ℕ) (hn : 1 < n) :
    1 ≤ n.primeFactorsList.length ∧ (n.primeFactorsList.length = 1 → n.Prime) := by
  have he := Nat.prod_primeFactorsList (by omega : n ≠ 0)
  cases hl : n.primeFactorsList with
  | nil =>
    rw [hl, List.prod_nil] at he
    omega
  | cons p l =>
    have hp : p.Prime := Nat.prime_of_mem_primeFactorsList (n := n) (by rw [hl]; simp)
    constructor
    · simp
    · intro h
      have hz : l = [] := by simpa using h
      have hpn : p = n := by simpa [hl, hz] using he
      exact hpn ▸ hp

theorem extract (s : Finset ℕ) (hs : ∀ q ∈ s, 1 < q)
    :
  let total (q : ℕ) : ℕ :=
    q.primeFactorsList.length + (2*q+3).primeFactorsList.length +
      (4*q+9).primeFactorsList.length
  let penalty (q : ℕ) : ℕ := if total q % 2 = 0 then 1 else 0
  3 * (∑ q ∈ s, total q) < 13 * s.card →
  3 * (∑ q ∈ s, penalty q) ≤ 2 * s.card →
    ∃ q ∈ s, q.Prime ∧ (2*q+3).Prime ∧ (4*q+9).Prime := by
  intro total penalty hm he
  by_contra bad
  have h : ∀ q ∈ s, 5 ≤ total q + penalty q := by
    intro q hq
    obtain ⟨ha, pa⟩ := factors q (hs q hq)
    obtain ⟨hb, pb⟩ := factors (2*q+3) (by omega)
    obtain ⟨hc, pc⟩ := factors (4*q+9) (by omega)
    have hmin : 4 ≤ total q := by
      unfold total
      by_contra low
      exact bad ⟨q, hq, pa (by omega), pb (by omega), pc (by omega)⟩
    unfold penalty
    split <;> omega
  have hsum : (∑ _q ∈ s, (5 : ℕ)) ≤ ∑ q ∈ s, (total q + penalty q) :=
    Finset.sum_le_sum h
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at hsum
  omega

-- A first-moment bound on arbitrarily large windows.
def H1 : Prop :=
  let window (x : ℕ) := (Finset.Ioc x (2*x)).filter fun q =>
    q < q.minFac ^ 3 ∧ 2*q+3 < (2*q+3).minFac ^ 3 ∧ 4*q+9 < (4*q+9).minFac ^ 3
  let total (q : ℕ) : ℕ :=
    q.primeFactorsList.length + (2*q+3).primeFactorsList.length +
      (4*q+9).primeFactorsList.length
  ∀ M : ℕ, ∃ x : ℕ, M < x ∧
  3 * (∑ q ∈ window x, total q) < 13 * (window x).card

-- A one-sided parity estimate, allowing up to two thirds even.
def H2 : Prop :=
  let window (x : ℕ) := (Finset.Ioc x (2*x)).filter fun q =>
    q < q.minFac ^ 3 ∧ 2*q+3 < (2*q+3).minFac ^ 3 ∧ 4*q+9 < (4*q+9).minFac ^ 3
  let total (q : ℕ) : ℕ :=
    q.primeFactorsList.length + (2*q+3).primeFactorsList.length +
      (4*q+9).primeFactorsList.length
  let penalty (q : ℕ) : ℕ := if total q % 2 = 0 then 1 else 0
  ∃ N : ℕ, ∀ x : ℕ, N ≤ x →
  3 * (∑ q ∈ window x, penalty q) ≤ 2 * (window x).card

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a247010.main := by
  intro firstMoment parity
  let window (x : ℕ) := (Finset.Ioc x (2*x)).filter fun q =>
    q < q.minFac ^ 3 ∧ 2*q+3 < (2*q+3).minFac ^ 3 ∧ 4*q+9 < (4*q+9).minFac ^ 3
  obtain ⟨N, hN⟩ := parity
  rw [Set.infinite_iff_exists_gt]
  intro M
  obtain ⟨x, hx, hm⟩ := firstMoment (M + N + 1)
  have large : ∀ q ∈ window x, x < q := by
    intro q hq
    unfold window at hq
    exact (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1).1
  obtain ⟨q, hq, a, b, c⟩ := extract (window x)
    (fun q hq => lt_trans (by omega : 1 < x) (large q hq)) hm (hN x (by omega))
  have hqx := large q hq
  refine ⟨2*q+3, ⟨b, ?_, ?_⟩, by omega⟩
  · rwa [show (2*q+3-3)/2 = q by omega]
  · rwa [show 2*(2*q+3)+3 = 4*q+9 by omega]

end OMA.R_oeis_a247010_R2
