import OMAReductions.R_oeis_a184995_R2
import Mathlib

-- Reduction oeis-a184995.R2.H1.R1 of step oeis-a184995.R2.H1
-- Credit: @kumagi

/-!
# Sifting the shifts of primes within classes modulo six

Remove first the primes dividing N up to its cube root. In each residue class
estimate the desired intersection by multiplying marginal counts and dividing by
the class size. The exact correction is a sum of discrepancies on disjoint layers
indexed by the least prime divisor removed. Empty classes contribute zero.
-/

namespace OMA.R_oeis_a184995_R2_H1_R1

open Finset


/-- On either reduced class the discarded points partition into layers
indexed by primes at least five, coprime to N, up to its cube root. -/
lemma layer_sum (N a : ℕ) (ha : a ∈ ({1, 5} : Finset ℕ)) (f : ℕ → ℝ) :
    let D := (Icc 2 (N - 2)).filter fun m =>
      m % 6 = a ∧ ∀ p ∈ N.primeFactors, p^3 ≤ N → ¬ p ∣ m
    let Q := N.primesLE.filter fun p => 5 ≤ p ∧ p^3 ≤ N ∧ p ∉ N.primeFactors
    ∑ p ∈ Q, ∑ m ∈ D with m.minFac = p, f m =
      ∑ m ∈ D with m.minFac ^ 3 ≤ N, f m := by
  intro D Q
  let T := D.filter fun m => m.minFac ^ 3 ≤ N
  have hmap : ∀ m ∈ T, m.minFac ∈ Q := by
    intro m hm
    obtain ⟨hd, hcube⟩ := mem_filter.mp hm
    obtain ⟨hi, he, hs⟩ := mem_filter.mp hd
    obtain ⟨hl, hu⟩ := mem_Icc.mp hi
    have hp := Nat.minFac_prime (show m ≠ 1 by omega)
    have h5 : 5 ≤ m.minFac := by
      have h2 := hp.two_le
      have hdv := Nat.minFac_dvd m
      simp only [mem_insert, mem_singleton] at ha
      by_contra! h
      have hc : m.minFac = 2 ∨ m.minFac = 3 ∨ m.minFac = 4 := by omega
      rcases hc with h | h | h <;> rw [h] at hdv <;> omega
    refine mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨(Nat.minFac_le (by omega)).trans
      (by omega), hp⟩, h5, hcube, ?_⟩
    exact fun hv => hs _ hv hcube (Nat.minFac_dvd m)
  rw [← sum_fiberwise_of_maps_to hmap f]
  refine sum_congr rfl fun p hp => ?_
  have hc := (mem_filter.mp hp).2.2.1
  have eq : D.filter (fun m => m.minFac = p) = T.filter (fun m => m.minFac = p) := by
    ext m
    simp only [T, mem_filter]
    exact ⟨fun h => ⟨⟨h.1, by rw [h.2]; exact hc⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
  rw [eq]

/-- A point surviving the cube-root sieve is in a reduced class and passes
all the preliminary exclusions, even if N has several small prime factors. -/
lemma survivors (N : ℕ) (hN : 200 ≤ N) :
    let D := fun a : ℕ => (Icc 2 (N - 2)).filter fun m =>
      m % 6 = a ∧ ∀ p ∈ N.primeFactors, p^3 ≤ N → ¬ p ∣ m
    let b := fun m : ℕ => if (N - m).Prime then (1 : ℝ) else 0
    let S := (Icc 2 (N - 2)).filter fun m => (N - m).Prime ∧ N < m.minFac ^ 3
    ∑ a ∈ ({1, 5} : Finset ℕ), ∑ m ∈ D a with N < m.minFac^3, b m = (#S : ℝ) := by
  intro D b S
  let T := (Icc 2 (N - 2)).filter fun m => N < m.minFac^3
  have avoid (m : ℕ) (hc : N < m.minFac^3) (p : ℕ) (hp : 2 ≤ p) (h : p^3 ≤ N) :
      ¬ p ∣ m := by
    intro hd
    exact hc.not_ge ((Nat.pow_le_pow_left (Nat.minFac_le_of_dvd hp hd) 3).trans h)
  have hmap : ∀ m ∈ T, m % 6 ∈ ({1, 5} : Finset ℕ) := by
    intro m hm
    have hc := (mem_filter.mp hm).2
    have h2 := avoid m hc 2 le_rfl (by norm_num; omega)
    have h3 := avoid m hc 3 (by decide) (by norm_num; omega)
    simp only [mem_insert, mem_singleton]
    omega
  have eq (a : ℕ) : (D a).filter (fun m => N < m.minFac^3) =
      T.filter (fun m => m % 6 = a) := by
    ext m
    simp only [D, T, mem_filter]
    exact ⟨fun h => ⟨⟨h.1.1, h.2⟩, h.1.2.1⟩, fun h =>
      ⟨⟨h.1.1, h.2, fun p hp => avoid m h.1.2 p (Nat.prime_of_mem_primeFactors hp).two_le⟩,
        h.1.2⟩⟩
  simp_rw [eq]
  rw [sum_fiberwise_of_maps_to hmap b]
  have he : T.filter (fun m => (N - m).Prime) = S := by
    ext m
    simp only [T, S, mem_filter]
    tauto
  change (∑ m ∈ T, if (N - m).Prime then (1 : ℝ) else 0) = _
  rw [sum_boole, he]

/-- The difference between the weighted observed and predicted counts
on the survivors is exactly the unused budget on the discarded points. -/
lemma balance (N : ℕ) (D : Finset ℕ) (b : ℕ → ℝ) (u v : ℝ) :
    let ρ := (∑ m ∈ D, b m) / (#D : ℝ)
    (∑ m ∈ D with m.minFac ^ 3 ≤ N, (u * b m - v * ρ)) =
      (u-v) * (∑ m ∈ D, b m) -
        (u * (∑ m ∈ D with N < m.minFac ^ 3, b m) -
          v * ((#(D.filter fun m => N < m.minFac ^ 3) : ℝ) * ρ)) := by
  intro ρ
  have hρ : (#D : ℝ) * ρ = ∑ m ∈ D, b m := by
    by_cases h : D = ∅
    · simp [h]
    · have hpos : (0 : ℝ) < #D := by exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr h)
      exact mul_div_cancel₀ _ hpos.ne'
  have sum_on (U : Finset ℕ) :
      (∑ m ∈ U, (u * b m - v * ρ)) = u * (∑ m ∈ U, b m) - v * ((#U : ℝ) * ρ) := by
    rw [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
    ring
  have h := sum_filter_add_sum_filter_not D (fun m => m.minFac^3 ≤ N)
    (fun m => u * b m - v * ρ)
  simp only [not_le] at h
  rw [sum_on D, hρ, sum_on (D.filter fun m => N < m.minFac ^ 3)] at h
  exact eq_sub_iff_add_eq.mpr (by rw [h, sub_mul])

/-- A marginal estimate. The prime and rough counts are taken separately. -/
def H1 : Prop :=
  ∀ n : ℕ, 100 ≤ n →
    let N := 2 * n
    let D := fun a : ℕ => (Icc 2 (N - 2)).filter fun m =>
      m % 6 = a ∧ ∀ p ∈ N.primeFactors, p^3 ≤ N → ¬ p ∣ m
    let b := fun m : ℕ => if (N - m).Prime then (1 : ℝ) else 0
    let ρ := fun a => (∑ m ∈ D a, b m) / (#(D a) : ℝ)
    let M := ∑ a ∈ ({1, 5} : Finset ℕ),
      (#((D a).filter fun m => N < m.minFac ^ 3) : ℝ) * ρ a
    15 * ((n : ℝ) - 3) * (∏ r ∈ N.primeFactors.erase 2, ((r : ℝ) - 1) / (r - 2 : ℝ)) <
      4 * M * Real.log N ^ 2

/-- A weighted sieve bound involving only discarded layers and class totals.
This statement uses neither logarithms nor the singular product. -/
def H2 : Prop :=
  ∀ n : ℕ, 100 ≤ n →
    let N := 2 * n
    let D := fun a : ℕ => (Icc 2 (N - 2)).filter fun m =>
      m % 6 = a ∧ ∀ p ∈ N.primeFactors, p^3 ≤ N → ¬ p ∣ m
    let b := fun m : ℕ => if (N - m).Prime then (1 : ℝ) else 0
    let ρ := fun a => (∑ m ∈ D a, b m) / (#(D a) : ℝ)
    let Q := N.primesLE.filter fun p => 5 ≤ p ∧ p^3 ≤ N ∧ p ∉ N.primeFactors
    (∑ a ∈ ({1, 5} : Finset ℕ), ∑ p ∈ Q, ∑ m ∈ D a with m.minFac = p,
      (5 * ((n : ℝ) - 3) * b m - 4 * n * ρ a)) ≤
      ((n : ℝ) - 15) * ∑ a ∈ ({1, 5} : Finset ℕ), ∑ m ∈ D a, b m

theorem main : H1 → H2 → OMA.R_oeis_a184995_R2.H1 := by
  intro h1 h2 n hn
  let N := 2 * n
  let R : Finset ℕ := {1, 5}
  let D := fun a : ℕ => (Icc 2 (N - 2)).filter fun m =>
    m % 6 = a ∧ ∀ p ∈ N.primeFactors, p^3 ≤ N → ¬ p ∣ m
  let b := fun m : ℕ => if (N - m).Prime then (1 : ℝ) else 0
  let ρ := fun a => (∑ m ∈ D a, b m) / (#(D a) : ℝ)
  let Q := N.primesLE.filter fun p => 5 ≤ p ∧ p^3 ≤ N ∧ p ∉ N.primeFactors
  let S := (Icc 2 (N - 2)).filter fun m => (N - m).Prime ∧ N < m.minFac ^ 3
  let G := fun a => (D a).filter fun m => N < m.minFac ^ 3
  let M := ∑ a ∈ R, (#(G a) : ℝ) * ρ a
  let P := ∏ r ∈ N.primeFactors.erase 2, ((r : ℝ) - 1) / (r - 2 : ℝ)
  let u := 5 * ((n : ℝ) - 3)
  let v := 4 * (n : ℝ)
  let B := fun a => ∑ m ∈ D a, b m
  let L := fun a => ∑ p ∈ Q, ∑ m ∈ D a with m.minFac = p, (u * b m - v * ρ a)
  have hL : (∑ a ∈ R, L a) ≤ (u - v) * ∑ a ∈ R, B a := by
    rw [show u - v = (n : ℝ) - 15 by unfold u v; ring]
    exact h2 n hn
  have he (a : ℕ) (ha : a ∈ R) :
      L a = (u - v) * B a - (u * (∑ m ∈ G a, b m) - v * ((#(G a) : ℝ) * ρ a)) :=
    (layer_sum N a ha (fun m => u * b m - v * ρ a)).trans (balance N (D a) b u v)
  have hs : (∑ a ∈ R, ∑ m ∈ G a, b m) = (#S : ℝ) :=
    survivors N (by unfold N; omega)
  have hpred : v * M ≤ u * (#S : ℝ) := by
    rw [sum_congr rfl he, sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum,
      ← mul_sum, hs] at hL
    change (u - v) * (∑ a ∈ R, B a) - (u * (#S : ℝ) - v * M) ≤
      (u - v) * (∑ a ∈ R, B a) at hL
    linarith only [hL]
  have hM : 15 * ((n : ℝ) - 3) * P < 4 * M * Real.log N ^ 2 := h1 n hn
  have hn' : (100 : ℝ) ≤ n := by exact_mod_cast hn
  have hu : 0 < u := by unfold u; linarith
  show 3 * (n : ℝ) * P < (#S : ℝ) * Real.log N ^ 2
  apply lt_of_mul_lt_mul_left _ hu.le
  calc
    u * (3 * (n : ℝ) * P) = (n : ℝ) * (15 * ((n : ℝ) - 3) * P) := by unfold u; ring
    _ < (n : ℝ) * (4 * M * Real.log N ^ 2) :=
      mul_lt_mul_of_pos_left hM (by linarith)
    _ = v * M * Real.log N ^ 2 := by unfold v; ring
    _ ≤ u * (#S : ℝ) * Real.log N ^ 2 := mul_le_mul_of_nonneg_right hpred (sq_nonneg _)
    _ = u * ((#S : ℝ) * Real.log N ^ 2) := mul_assoc _ _ _

end OMA.R_oeis_a184995_R2_H1_R1
