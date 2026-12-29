import OMAReductions.R_mo_479618_R3

/-!
Split H1 by p ≤ 1 vs 1 < p.
-/

namespace OMA.R_mo_479618_R3_H1_R1

open Finset
open Finset
open Finset
open Finset Filter
open scoped Topology
open Finset OMA.S_mo_479618
open Finset OMA.S_mo_479618
open Finset OMA.S_mo_479618
open Finset OMA.S_mo_479618
open Finset OMA.S_mo_479618
open Finset
open PascalPeaks Finset
open PascalPeaks Finset
open Real
open PascalPeaks Real Finset
open PascalPeaks Real Finset
open Real Finset Filter
open PascalPeaks PascalEnergy Finset
open PascalPeaks Finset
open PascalPeaks Finset
open PascalPeaks Finset
open Finset PascalPeaks
open Filter
open OMA.S_mo_479618 MeasureTheory ProbabilityTheory Filter
open Finset Filter OMA.S_mo_479618 MeasureTheory ProbabilityTheory
open Filter MeasureTheory ProbabilityTheory OMA.S_mo_479618 PascalPeaks

def H1 : Prop :=
  ∀ (p : ℝ), p ≤ 1 → 0 < p → p ≤ 1 →
    ∀ (x : ℤ → ℝ), x 0 = 1 → (∀ i, 0 ≤ x i ∧ x i ≤ 1) →
    (∀ (s : Finset ℤ) (k : ℤ → ℕ),
      (∀ a ∈ s, ∀ b ∈ s, a ≠ b → a+2 ≤ b ∨ b+2 ≤ a) →
      (∀ a ∈ s, 2 ≤ (2:ℝ)^(k a) * x a) →
      1/2 ≤ ∏ a ∈ s, (1-p^(2*k a))) →
    (∀ (s : Finset ℤ) (k : ℕ),
      (∀ a ∈ s, ∀ b ∈ s, a ≠ b → a+2 ≤ b ∨ b+2 ≤ a) →
      1 < 2^k * p^2 * (2-p) →
      (2^k * p^2 * (2-p) - 1) * (∑ a ∈ s, x a^k) ≤ 2*8^k) →
    (∀ (a : ℤ) (K m : ℕ) (s : ℝ), 0 ≤ s →
      ((∀ j : ℤ, j < a → a ≤ j+↑(m*K) → x j ≤ s) ∨
       (∀ j : ℤ, a < j → j ≤ a+↑(m*K) → x j ≤ s)) →
      (K:ℝ)*(x a-(2^(m*K)-1)*s)*(1-(1-p^K)^m) ≤ 1) →
    ∀ W : (d : ℕ) → (Fin (d+1) → ℝ) → ℝ,
      (∀ z, W 0 z = z 0) →
      (∀ d z, W (d+1) z = max (univ.sup' univ_nonempty z)
        (∑ e : Fin (d+1) → Bool, (∏ i, if e i then p else 1-p) *
          W d (fun i => if e i then z i.castSucc + z i.succ else |z i.castSucc - z i.succ|))) →
      ∃ n : ℕ, 1 < W (n+n) (fun i => x ((i.val:ℤ)-n))

def H2 : Prop :=
  ∀ (p : ℝ), 1 < p → 0 < p → p ≤ 1 →
    ∀ (x : ℤ → ℝ), x 0 = 1 → (∀ i, 0 ≤ x i ∧ x i ≤ 1) →
    (∀ (s : Finset ℤ) (k : ℤ → ℕ),
      (∀ a ∈ s, ∀ b ∈ s, a ≠ b → a+2 ≤ b ∨ b+2 ≤ a) →
      (∀ a ∈ s, 2 ≤ (2:ℝ)^(k a) * x a) →
      1/2 ≤ ∏ a ∈ s, (1-p^(2*k a))) →
    (∀ (s : Finset ℤ) (k : ℕ),
      (∀ a ∈ s, ∀ b ∈ s, a ≠ b → a+2 ≤ b ∨ b+2 ≤ a) →
      1 < 2^k * p^2 * (2-p) →
      (2^k * p^2 * (2-p) - 1) * (∑ a ∈ s, x a^k) ≤ 2*8^k) →
    (∀ (a : ℤ) (K m : ℕ) (s : ℝ), 0 ≤ s →
      ((∀ j : ℤ, j < a → a ≤ j+↑(m*K) → x j ≤ s) ∨
       (∀ j : ℤ, a < j → j ≤ a+↑(m*K) → x j ≤ s)) →
      (K:ℝ)*(x a-(2^(m*K)-1)*s)*(1-(1-p^K)^m) ≤ 1) →
    ∀ W : (d : ℕ) → (Fin (d+1) → ℝ) → ℝ,
      (∀ z, W 0 z = z 0) →
      (∀ d z, W (d+1) z = max (univ.sup' univ_nonempty z)
        (∑ e : Fin (d+1) → Bool, (∏ i, if e i then p else 1-p) *
          W d (fun i => if e i then z i.castSucc + z i.succ else |z i.castSucc - z i.succ|))) →
      ∃ n : ℕ, 1 < W (n+n) (fun i => x ((i.val:ℤ)-n))

theorem main : H1 → H2 → OMA.R_mo_479618_R3.H1 := by
  intro h1 h2 p
  by_cases h : p ≤ 1
  · exact h1 p h
  · exact h2 p (lt_of_not_ge h)

end OMA.R_mo_479618_R3_H1_R1
