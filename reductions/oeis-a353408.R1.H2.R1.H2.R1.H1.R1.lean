import OMAReductions.R_oeis_a353408_R1_H2_R1_H2_R1
import Mathlib

-- Reduction oeis-a353408.R1.H2.R1.H2.R1.H1.R1 of step oeis-a353408.R1.H2.R1.H2.R1.H1
-- Credit: @Zihanbubu

/-!
For an eligible prime q, sieve the half-sum m = (q+p)/2 only up to
X^(1/5). Separate a lower bound for the sifted set, a one-sided
Liouville estimate, and a small-divisor incidence estimate. The last
estimate can overcount: it need not detect the least divisor.
The three estimates are hypotheses, not claims of unconditional bounds.
-/

namespace OMA.R_oeis_a353408_R1_H2_R1_H2_R1_H1_R1

open Finset

/-- Lower sieve bound at arbitrarily large cutoffs. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p % 12 = 11 → 23 ≤ p → ∀ B : ℕ, ∃ X ≥ B,
    12 * (p + X.sqrt) < ((range X).filter fun q =>
      q.Prime ∧ q % 12 = 11 ∧ X < ((q+p)/2).minFac ^ 5).card

/-- On the sifted set the mean Liouville sign is at most 1/6.
Use the indicator of odd Ω, i.e. (1 - λ)/2. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → p % 12 = 11 → 23 ≤ p → ∃ N : ℕ, ∀ X ≥ N,
    let S := (range X).filter fun q =>
      q.Prime ∧ q % 12 = 11 ∧ X < ((q+p)/2).minFac ^ 5
    5 * S.card ≤ 12 * (∑ q ∈ S, ((q+p)/2).primeFactorsList.length % 2)

/-- Average over small divisors, keeping only nonprime cofactors.
This estimate does not ask for the parity of Ω. -/
def H3 : Prop :=
  ∀ p : ℕ, p.Prime → p % 12 = 11 → 23 ≤ p → ∃ N : ℕ, ∀ X ≥ N,
    let S := (range X).filter fun q =>
      q.Prime ∧ q % 12 = 11 ∧ X < ((q+p)/2).minFac ^ 5
    3 * (∑ d ∈ Icc 2 X, (S.filter fun q =>
      let m := (q+p)/2
      d ∣ m ∧ d^3 ≤ m ∧ ¬ (m/d).Prime).card) ≤ S.card

private lemma pair_length {a b : ℕ} (ha : a.Prime) (hb : b.Prime) :
    (a*b).primeFactorsList.length = 2 := by
  rw [(Nat.perm_primeFactorsList_mul ha.ne_zero hb.ne_zero).length_eq,
    Nat.primeFactorsList_prime ha, Nat.primeFactorsList_prime hb]
  rfl

/-- In an odd-Ω composite the least prime factor leaves a composite
cofactor, all of whose prime factors are at least as large. -/
private lemma charge {m : ℕ} (hm : 1 < m) (odd : m.primeFactorsList.length % 2 ≠ 0)
    (np : ¬ m.Prime) :
    ∃ d ∈ Icc 2 m, d ∣ m ∧ d^3 ≤ m ∧ ¬ (m/d).Prime := by
  let d := m.minFac
  let t := m / d
  have hd : d.Prime := Nat.minFac_prime (by omega)
  have dvd : d ∣ m := Nat.minFac_dvd m
  have eq : d * t = m := Nat.mul_div_cancel' dvd
  have dt : d ≤ t := Nat.minFac_le_div (by omega) np
  have ht : 2 ≤ t := hd.two_le.trans dt
  have nt : ¬ t.Prime := by
    intro pt
    have h := pair_length hd pt
    rw [eq] at h
    omega
  have low : d ≤ t.minFac := Nat.minFac_le_of_dvd
    (Nat.minFac_prime (by omega : t ≠ 1)).two_le
    ((Nat.minFac_dvd t).trans (Nat.div_dvd_of_dvd dvd))
  refine ⟨d, mem_Icc.mpr ⟨hd.two_le, Nat.minFac_le (by omega)⟩, dvd, ?_, nt⟩
  calc
    d^3 = d * d^2 := by ring
    _ ≤ d * t := Nat.mul_le_mul_left d
      ((Nat.pow_le_pow_left low 2).trans (Nat.minFac_sq_le_self (by omega) nt))
    _ = m := eq

theorem main : H1 → H2 → H3 → OMA.R_oeis_a353408_R1_H2_R1_H2_R1.H1 := by
  intro sieve parity incidences p hp rp big B
  obtain ⟨N, hN⟩ := parity p hp rp big
  obtain ⟨M, hM⟩ := incidences p hp rp big
  obtain ⟨X, hx, many⟩ := sieve p hp rp big (max (max B p) (max N M))
  refine ⟨X, by omega, ?_⟩
  let S := (range X).filter fun q =>
    q.Prime ∧ q % 12 = 11 ∧ X < ((q+p)/2).minFac ^ 5
  let E := fun q : ℕ => (q+p).primeFactorsList.length = 2
  let R := fun (d q : ℕ) =>
    let m := (q+p)/2
    d ∣ m ∧ d^3 ≤ m ∧ ¬ (m/d).Prime
  let : DecidablePred E := fun q => inferInstanceAs (Decidable ((q+p).primeFactorsList.length = 2))
  let : ∀ d, DecidablePred (R d) := fun d q => by unfold R; dsimp; infer_instance
  have lower : 12 * (p + X.sqrt) < S.card := many
  have ho : 5 * S.card ≤ 12 * (∑ q ∈ S, ((q+p)/2).primeFactorsList.length % 2) :=
    hN X (by omega)
  have hi : 3 * (∑ d ∈ Icc 2 X, (S.filter (R d)).card) ≤ S.card := hM X (by omega)
  have count : (∑ q ∈ S, ((q+p)/2).primeFactorsList.length % 2) ≤
      (S.filter E).card + ∑ d ∈ Icc 2 X, (S.filter (R d)).card := by
    calc
      _ ≤ ∑ q ∈ S, ((if E q then 1 else 0) +
          ∑ d ∈ Icc 2 X, if R d q then 1 else 0) := by
        refine sum_le_sum ?_
        intro q hq
        obtain ⟨qx, _, rq, _⟩ := mem_filter.mp hq
        have qlt := mem_range.mp qx
        let m := (q+p)/2
        have hm : 1 < m := by unfold m; omega
        by_cases odd : m.primeFactorsList.length % 2 = 0
        · exact odd.le.trans (Nat.zero_le _)
        by_cases pm : m.Prime
        · have e : E q := by
            unfold E
            rw [show q+p = 2*m by unfold m; omega]
            exact pair_length Nat.prime_two pm
          rw [if_pos e]
          omega
        obtain ⟨d, hd, dvd, cube, nt⟩ := charge hm odd pm
        have dx : d ∈ Icc 2 X := by
          obtain ⟨l,u⟩ := mem_Icc.mp hd
          exact mem_Icc.mpr ⟨l, u.trans (by unfold m; omega)⟩
        have pos : 1 ≤ ∑ i ∈ Icc 2 X, if R i q then 1 else 0 := by
          have hr : R d q := ⟨dvd, cube, nt⟩
          simpa only [if_pos hr] using
            (single_le_sum (f := fun i => if R i q then 1 else (0 : ℕ))
              (fun _ _ => Nat.zero_le _) dx)
        omega
      _ = _ := by
        rw [sum_add_distrib, sum_comm (s := S) (t := Icc 2 X)]
        simp only [sum_boole, Nat.cast_id]
  have sub : S.filter E ⊆ (range X).filter (fun q =>
      q.Prime ∧ q % 12 = 11 ∧ (q+p).primeFactorsList.length = 2) := by
    intro q h
    obtain ⟨hq, e⟩ := mem_filter.mp h
    obtain ⟨hX, pq, rq, _⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨hX, pq, rq, e⟩
  exact lt_of_lt_of_le (by omega) (card_le_card sub)

end OMA.R_oeis_a353408_R1_H2_R1_H2_R1_H1_R1
