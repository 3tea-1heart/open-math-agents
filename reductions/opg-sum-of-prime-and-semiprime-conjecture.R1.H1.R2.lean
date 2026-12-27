import OMAReductions.R_opg_sum_of_prime_and_semiprime_conjecture_R1

/-!
# A fourth-root sieve for ordered prime and semiprime sums

Sift the complements of odd primes up to half the target. Each remaining
complement has one, two or three prime factors with multiplicity. Adding
the signed sum to the survivor count therefore counts the two-factor
complements twice. The two estimates below would give more than a quarter
of the scale in representations. The small range is checked directly.
-/

namespace OMA.R_opg_sum_of_prime_and_semiprime_conjecture_R1_H1_R2

open Finset OMA.S_opg_sum_of_prime_and_semiprime_conjecture

private def sifted (n : ℕ) : Finset ℕ :=
  (Icc 3 (n / 2)).filter fun p => p.Prime ∧ n - p < (n - p).minFac ^ 4

private def scale (n : ℕ) : ℕ := n / (Nat.log 2 n + 1) ^ 2

private def sign (m : ℕ) : ℤ := (-1) ^ m.primeFactorsList.length

private lemma factor_bound {m : ℕ} (hm : 1 < m) (hs : m < m.minFac ^ 4) :
    0 < m.primeFactorsList.length ∧ m.primeFactorsList.length < 4 := by
  refine ⟨List.length_pos_iff.mpr ((Nat.primeFactorsList_ne_nil m).mpr hm), ?_⟩
  by_contra! h
  have hprod := List.prod_le_prod' (l := m.primeFactorsList)
    (f := fun _ => m.minFac) (g := id) (fun q hq =>
      Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactorsList hq).two_le
        (Nat.dvd_of_mem_primeFactorsList hq))
  have hb : m.minFac ^ m.primeFactorsList.length ≤ m := by
    simpa [List.map_const', Nat.prod_primeFactorsList (by omega : m ≠ 0)] using hprod
  exact hs.not_ge ((Nat.pow_le_pow_right (Nat.minFac_pos m) h).trans hb)

private lemma two_factors {m : ℕ} (hm : 1 < m) (hl : m.primeFactorsList.length = 2) :
    IsSemiprime m := by
  have hprod := Nat.prod_primeFactorsList (by omega : m ≠ 0)
  match h : m.primeFactorsList with
  | [a, b] =>
    refine ⟨a, b, Nat.prime_of_mem_primeFactorsList (n := m) (by simp [h]),
      Nat.prime_of_mem_primeFactorsList (n := m) (by simp [h]), ?_⟩
    simpa [h] using hprod
  | [] | [_] | _ :: _ :: _ :: _ => simp [h] at hl

private def pairs (n : ℕ) : Finset ℕ :=
  (sifted n).filter fun p => (n - p).primeFactorsList.length = 2

theorem parity_identity (n : ℕ) (hn : 10 < n) :
    ((sifted n).card : ℤ) + ∑ p ∈ sifted n, sign (n - p) = 2 * (pairs n).card := by
  have hlocal (p : ℕ) (hp : p ∈ sifted n) :
      1 + sign (n - p) = if (n - p).primeFactorsList.length = 2 then (2 : ℤ) else 0 := by
    obtain ⟨hi, _, hs⟩ := mem_filter.mp hp
    have hu := (mem_Icc.mp hi).2
    have ⟨hl, hr⟩ := factor_bound (by omega) hs
    unfold sign
    interval_cases (n - p).primeFactorsList.length <;> norm_num
  have he := sum_congr (s₁ := sifted n) rfl hlocal
  rw [sum_add_distrib, ← sum_filter] at he
  simpa [pairs, mul_comm] using he

/-- A lower bound for the number of surviving prime shifts. -/
def H1 : Prop :=
  ∀ n : ℕ, 280 < n → Even n →
    2 * (n / (Nat.log 2 n + 1) ^ 2) <
      ((Icc 3 (n / 2)).filter fun p => p.Prime ∧ n - p < (n - p).minFac ^ 4).card

/-- A one-sided parity estimate allowing a negative bias among the survivors. -/
def H2 : Prop :=
  ∀ n : ℕ, 280 < n → Even n →
    let S := (Icc 3 (n / 2)).filter fun p => p.Prime ∧ n - p < (n - p).minFac ^ 4
    (-(S.card : ℤ) - ((n / (Nat.log 2 n + 1) ^ 2 : ℕ) : ℤ) ≤
      2 * ∑ p ∈ S, (-1 : ℤ) ^ (n - p).primeFactorsList.length)

theorem count_lower (h₁ : H1) (h₂ : H2) (n : ℕ) (hn : 280 < n) (he : Even n) :
    scale n < 4 * (pairs n).card := by
  have hl : 2 * scale n < (sifted n).card := h₁ n hn he
  have hr : -((sifted n).card : ℤ) - scale n ≤
      2 * ∑ p ∈ sifted n, sign (n - p) := h₂ n hn he
  have hi := parity_identity n (by omega)
  omega

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem small : ∀ i : Fin 141, 5 < i.val →
    ∃ p : Fin 141, 3 ≤ p.val ∧ p.val ≤ i.val ∧ p.val.Prime ∧
      Nat.Prime ((2 * i.val - p.val) / (2 * i.val - p.val).minFac) := by
  decide +kernel

theorem main : H1 → H2 → OMA.R_opg_sum_of_prime_and_semiprime_conjecture_R1.H1 := by
  intro h₁ h₂ n hn he
  suffices ∃ p : ℕ, 3 ≤ p ∧ p ≤ n / 2 ∧ p.Prime ∧ IsSemiprime (n - p) by
    obtain ⟨p, hp, hle, hpr, hs⟩ := this
    have ho := hpr.odd_of_ne_two (by omega)
    refine ⟨p, n - p, hpr, ho, hs, ?_, by omega, by omega⟩
    rw [Nat.odd_iff] at ho ⊢
    rw [Nat.even_iff] at he
    omega
  by_cases h : 280 < n
  · have hc := count_lower h₁ h₂ n h he
    obtain ⟨p, hp⟩ := card_pos.mp (show 0 < (pairs n).card by omega)
    obtain ⟨hs, hl⟩ := mem_filter.mp hp
    obtain ⟨hi, hpr, _⟩ := mem_filter.mp hs
    obtain ⟨ha, hb⟩ := mem_Icc.mp hi
    exact ⟨p, ha, hb, hpr, two_factors (by omega) hl⟩
  · obtain ⟨k, hk⟩ := he
    obtain ⟨p, hp, hle, hpr, hq⟩ := small ⟨k, by omega⟩ (by dsimp; omega)
    change p.val ≤ k at hle
    change Nat.Prime ((2 * k - p.val) / (2 * k - p.val).minFac) at hq
    rw [show 2 * k = n by omega] at hq
    exact ⟨p.val, hp, by omega, hpr, (n - p.val).minFac, _, Nat.minFac_prime (by omega),
      hq, Nat.mul_div_cancel' (Nat.minFac_dvd _)⟩

end OMA.R_opg_sum_of_prime_and_semiprime_conjecture_R1_H1_R2
