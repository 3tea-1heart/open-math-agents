import OMAReductions.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H4_R1_H2_R1_H3_R2
import Mathlib

-- Reduction LonelyRunnerConjecture.lonely_runner_conjecture.R1.H4.R1.H2.R1.H3.R2.H2.R1
-- Credit: @waltcf
-- Ten speeds, sieve mod 22p: 4 parts of the primes 151, 197, 223, 229, 233, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 419, 431, 433, 443, 457, 463, 467, 479, 487, 491, 499, 503, 509

namespace OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H4_R1_H2_R1_H3_R2_H2_R1

def H1 : Prop :=
  ∀ p ∈ ({151, 229, 233, 271, 277, 307, 419, 479, 509} : Finset ℕ),
    ∀ a : Fin 10 → ℕ, a 0 = 1 → Monotone a → a 9 ≤ p / 2 →
    ∀ y : Fin 10 → ℕ, (∀ i : Fin 10, y i % p = a i) →
      1 ≤ (Finset.univ.filter (fun i : Fin 10 => 2 ∣ y i)).card →
      (Finset.univ.filter (fun i : Fin 10 => 2 ∣ y i)).card ≤ 8 →
      1 ≤ (Finset.univ.filter (fun i : Fin 10 => 11 ∣ y i)).card →
      (Finset.univ.filter (fun i : Fin 10 => 11 ∣ y i)).card ≤ 4 →
      ∃ s : ℕ, ∀ i : Fin 10, 2 * p ≤ (s * y i) % (22 * p) ∧ (s * y i) % (22 * p) ≤ 20 * p

def H2 : Prop :=
  ∀ p ∈ ({241, 257, 263, 269, 311, 457, 467, 499} : Finset ℕ),
    ∀ a : Fin 10 → ℕ, a 0 = 1 → Monotone a → a 9 ≤ p / 2 →
    ∀ y : Fin 10 → ℕ, (∀ i : Fin 10, y i % p = a i) →
      1 ≤ (Finset.univ.filter (fun i : Fin 10 => 2 ∣ y i)).card →
      (Finset.univ.filter (fun i : Fin 10 => 2 ∣ y i)).card ≤ 8 →
      1 ≤ (Finset.univ.filter (fun i : Fin 10 => 11 ∣ y i)).card →
      (Finset.univ.filter (fun i : Fin 10 => 11 ∣ y i)).card ≤ 4 →
      ∃ s : ℕ, ∀ i : Fin 10, 2 * p ≤ (s * y i) % (22 * p) ∧ (s * y i) % (22 * p) ≤ 20 * p

def H3 : Prop :=
  ∀ p ∈ ({223, 251, 281, 283, 293, 443, 487, 491} : Finset ℕ),
    ∀ a : Fin 10 → ℕ, a 0 = 1 → Monotone a → a 9 ≤ p / 2 →
    ∀ y : Fin 10 → ℕ, (∀ i : Fin 10, y i % p = a i) →
      1 ≤ (Finset.univ.filter (fun i : Fin 10 => 2 ∣ y i)).card →
      (Finset.univ.filter (fun i : Fin 10 => 2 ∣ y i)).card ≤ 8 →
      1 ≤ (Finset.univ.filter (fun i : Fin 10 => 11 ∣ y i)).card →
      (Finset.univ.filter (fun i : Fin 10 => 11 ∣ y i)).card ≤ 4 →
      ∃ s : ℕ, ∀ i : Fin 10, 2 * p ≤ (s * y i) % (22 * p) ∧ (s * y i) % (22 * p) ≤ 20 * p

def H4 : Prop :=
  ∀ p ∈ ({197, 431, 433, 463, 503} : Finset ℕ),
    ∀ a : Fin 10 → ℕ, a 0 = 1 → Monotone a → a 9 ≤ p / 2 →
    ∀ y : Fin 10 → ℕ, (∀ i : Fin 10, y i % p = a i) →
      1 ≤ (Finset.univ.filter (fun i : Fin 10 => 2 ∣ y i)).card →
      (Finset.univ.filter (fun i : Fin 10 => 2 ∣ y i)).card ≤ 8 →
      1 ≤ (Finset.univ.filter (fun i : Fin 10 => 11 ∣ y i)).card →
      (Finset.univ.filter (fun i : Fin 10 => 11 ∣ y i)).card ≤ 4 →
      ∃ s : ℕ, ∀ i : Fin 10, 2 * p ≤ (s * y i) % (22 * p) ∧ (s * y i) % (22 * p) ≤ 20 * p

/-- a class range followed by a tail gives the tail from the start of the range -/
lemma glue_tail (p g : ℕ) (D E : List ℕ) (lo mid : ℕ) (hE : ∀ k < lo, E.getD k 0 = D.getD k 0)
    (hlm : lo ≤ mid) (h1 : (∀ a : Fin 10 → ℕ, a 0 = 1 → Monotone a → a 9 ≤ p / 2 → (∃ i j : Fin 10, i ≠ j ∧ ∃ k, k < mid ∧ (a j % p = g ^ D.getD k 0 * a i % p ∨ (a j + g ^ D.getD k 0 * a i) % p = 0)) → (∀ i j : Fin 10, i ≠ j → ∀ k, k < lo → ¬ (a j % p = g ^ D.getD k 0 * a i % p ∨ (a j + g ^ D.getD k 0 * a i) % p = 0)) → ∀ y : Fin 10 → ℕ, (∀ i : Fin 10, y i % p = a i) →
      1 ≤ (Finset.univ.filter (fun i : Fin 10 => 2 ∣ y i)).card →
      (Finset.univ.filter (fun i : Fin 10 => 2 ∣ y i)).card ≤ 8 →
      1 ≤ (Finset.univ.filter (fun i : Fin 10 => 11 ∣ y i)).card →
      (Finset.univ.filter (fun i : Fin 10 => 11 ∣ y i)).card ≤ 4 →
      ∃ s : ℕ, ∀ i : Fin 10, 2 * p ≤ (s * y i) % (22 * p) ∧ (s * y i) % (22 * p) ≤ 20 * p)) (h2 : (∀ a : Fin 10 → ℕ, a 0 = 1 → Monotone a → a 9 ≤ p / 2 → (∀ i j : Fin 10, i ≠ j → ∀ k, k < mid → ¬ (a j % p = g ^ D.getD k 0 * a i % p ∨ (a j + g ^ D.getD k 0 * a i) % p = 0)) → ∀ y : Fin 10 → ℕ, (∀ i : Fin 10, y i % p = a i) →
      1 ≤ (Finset.univ.filter (fun i : Fin 10 => 2 ∣ y i)).card →
      (Finset.univ.filter (fun i : Fin 10 => 2 ∣ y i)).card ≤ 8 →
      1 ≤ (Finset.univ.filter (fun i : Fin 10 => 11 ∣ y i)).card →
      (Finset.univ.filter (fun i : Fin 10 => 11 ∣ y i)).card ≤ 4 →
      ∃ s : ℕ, ∀ i : Fin 10, 2 * p ≤ (s * y i) % (22 * p) ∧ (s * y i) % (22 * p) ≤ 20 * p)) : (∀ a : Fin 10 → ℕ, a 0 = 1 → Monotone a → a 9 ≤ p / 2 → (∀ i j : Fin 10, i ≠ j → ∀ k, k < lo → ¬ (a j % p = g ^ E.getD k 0 * a i % p ∨ (a j + g ^ E.getD k 0 * a i) % p = 0)) → ∀ y : Fin 10 → ℕ, (∀ i : Fin 10, y i % p = a i) →
      1 ≤ (Finset.univ.filter (fun i : Fin 10 => 2 ∣ y i)).card →
      (Finset.univ.filter (fun i : Fin 10 => 2 ∣ y i)).card ≤ 8 →
      1 ≤ (Finset.univ.filter (fun i : Fin 10 => 11 ∣ y i)).card →
      (Finset.univ.filter (fun i : Fin 10 => 11 ∣ y i)).card ≤ 4 →
      ∃ s : ℕ, ∀ i : Fin 10, 2 * p ≤ (s * y i) % (22 * p) ∧ (s * y i) % (22 * p) ≤ 20 * p) := by
  intro a h0 hmono h9 hno
  by_cases hc : ∃ i j : Fin 10, i ≠ j ∧ ∃ k, k < mid ∧ (a j % p = g ^ D.getD k 0 * a i % p ∨ (a j + g ^ D.getD k 0 * a i) % p = 0)
  · refine h1 a h0 hmono h9 hc ?_
    intro i j hij k hk hr
    exact hno i j hij k hk (by rw [hE k hk]; exact hr)
  · refine h2 a h0 hmono h9 ?_
    intro i j hij k hk hr
    exact hc ⟨i, j, hij, k, hk, hr⟩

/-- two consecutive class ranges give their union -/
lemma glue_case (p g : ℕ) (D E : List ℕ) (lo mid hi : ℕ) (hE : ∀ k < mid, D.getD k 0 = E.getD k 0)
    (hlm : lo ≤ mid) (h1 : (∀ a : Fin 10 → ℕ, a 0 = 1 → Monotone a → a 9 ≤ p / 2 → (∃ i j : Fin 10, i ≠ j ∧ ∃ k, k < mid ∧ (a j % p = g ^ D.getD k 0 * a i % p ∨ (a j + g ^ D.getD k 0 * a i) % p = 0)) → (∀ i j : Fin 10, i ≠ j → ∀ k, k < lo → ¬ (a j % p = g ^ D.getD k 0 * a i % p ∨ (a j + g ^ D.getD k 0 * a i) % p = 0)) → ∀ y : Fin 10 → ℕ, (∀ i : Fin 10, y i % p = a i) →
      1 ≤ (Finset.univ.filter (fun i : Fin 10 => 2 ∣ y i)).card →
      (Finset.univ.filter (fun i : Fin 10 => 2 ∣ y i)).card ≤ 8 →
      1 ≤ (Finset.univ.filter (fun i : Fin 10 => 11 ∣ y i)).card →
      (Finset.univ.filter (fun i : Fin 10 => 11 ∣ y i)).card ≤ 4 →
      ∃ s : ℕ, ∀ i : Fin 10, 2 * p ≤ (s * y i) % (22 * p) ∧ (s * y i) % (22 * p) ≤ 20 * p)) (h2 : (∀ a : Fin 10 → ℕ, a 0 = 1 → Monotone a → a 9 ≤ p / 2 → (∃ i j : Fin 10, i ≠ j ∧ ∃ k, k < hi ∧ (a j % p = g ^ E.getD k 0 * a i % p ∨ (a j + g ^ E.getD k 0 * a i) % p = 0)) → (∀ i j : Fin 10, i ≠ j → ∀ k, k < mid → ¬ (a j % p = g ^ E.getD k 0 * a i % p ∨ (a j + g ^ E.getD k 0 * a i) % p = 0)) → ∀ y : Fin 10 → ℕ, (∀ i : Fin 10, y i % p = a i) →
      1 ≤ (Finset.univ.filter (fun i : Fin 10 => 2 ∣ y i)).card →
      (Finset.univ.filter (fun i : Fin 10 => 2 ∣ y i)).card ≤ 8 →
      1 ≤ (Finset.univ.filter (fun i : Fin 10 => 11 ∣ y i)).card →
      (Finset.univ.filter (fun i : Fin 10 => 11 ∣ y i)).card ≤ 4 →
      ∃ s : ℕ, ∀ i : Fin 10, 2 * p ≤ (s * y i) % (22 * p) ∧ (s * y i) % (22 * p) ≤ 20 * p)) : (∀ a : Fin 10 → ℕ, a 0 = 1 → Monotone a → a 9 ≤ p / 2 → (∃ i j : Fin 10, i ≠ j ∧ ∃ k, k < hi ∧ (a j % p = g ^ E.getD k 0 * a i % p ∨ (a j + g ^ E.getD k 0 * a i) % p = 0)) → (∀ i j : Fin 10, i ≠ j → ∀ k, k < lo → ¬ (a j % p = g ^ E.getD k 0 * a i % p ∨ (a j + g ^ E.getD k 0 * a i) % p = 0)) → ∀ y : Fin 10 → ℕ, (∀ i : Fin 10, y i % p = a i) →
      1 ≤ (Finset.univ.filter (fun i : Fin 10 => 2 ∣ y i)).card →
      (Finset.univ.filter (fun i : Fin 10 => 2 ∣ y i)).card ≤ 8 →
      1 ≤ (Finset.univ.filter (fun i : Fin 10 => 11 ∣ y i)).card →
      (Finset.univ.filter (fun i : Fin 10 => 11 ∣ y i)).card ≤ 4 →
      ∃ s : ℕ, ∀ i : Fin 10, 2 * p ≤ (s * y i) % (22 * p) ∧ (s * y i) % (22 * p) ≤ 20 * p) := by
  intro a h0 hmono h9 hex hno
  by_cases hc : ∃ i j : Fin 10, i ≠ j ∧ ∃ k, k < mid ∧ (a j % p = g ^ E.getD k 0 * a i % p ∨ (a j + g ^ E.getD k 0 * a i) % p = 0)
  · refine h1 a h0 hmono h9 ?_ ?_
    · obtain ⟨i, j, hij, k, hk, hr⟩ := hc
      exact ⟨i, j, hij, k, hk, by rw [hE k hk]; exact hr⟩
    · intro i j hij k hk hr
      exact hno i j hij k hk (by rw [← hE k (by omega)]; exact hr)
  · refine h2 a h0 hmono h9 hex ?_
    intro i j hij k hk hr
    exact hc ⟨i, j, hij, k, hk, hr⟩

/-- the tail from class 0 is the whole sieve at p -/
lemma tail_zero (p g : ℕ) (D : List ℕ) (h : (∀ a : Fin 10 → ℕ, a 0 = 1 → Monotone a → a 9 ≤ p / 2 → (∀ i j : Fin 10, i ≠ j → ∀ k, k < 0 → ¬ (a j % p = g ^ D.getD k 0 * a i % p ∨ (a j + g ^ D.getD k 0 * a i) % p = 0)) → ∀ y : Fin 10 → ℕ, (∀ i : Fin 10, y i % p = a i) →
      1 ≤ (Finset.univ.filter (fun i : Fin 10 => 2 ∣ y i)).card →
      (Finset.univ.filter (fun i : Fin 10 => 2 ∣ y i)).card ≤ 8 →
      1 ≤ (Finset.univ.filter (fun i : Fin 10 => 11 ∣ y i)).card →
      (Finset.univ.filter (fun i : Fin 10 => 11 ∣ y i)).card ≤ 4 →
      ∃ s : ℕ, ∀ i : Fin 10, 2 * p ≤ (s * y i) % (22 * p) ∧ (s * y i) % (22 * p) ≤ 20 * p)) : (∀ a : Fin 10 → ℕ, a 0 = 1 → Monotone a → a 9 ≤ p / 2 → ∀ y : Fin 10 → ℕ, (∀ i : Fin 10, y i % p = a i) →
      1 ≤ (Finset.univ.filter (fun i : Fin 10 => 2 ∣ y i)).card →
      (Finset.univ.filter (fun i : Fin 10 => 2 ∣ y i)).card ≤ 8 →
      1 ≤ (Finset.univ.filter (fun i : Fin 10 => 11 ∣ y i)).card →
      (Finset.univ.filter (fun i : Fin 10 => 11 ∣ y i)).card ≤ 4 →
      ∃ s : ℕ, ∀ i : Fin 10, 2 * p ≤ (s * y i) % (22 * p) ∧ (s * y i) % (22 * p) ≤ 20 * p) := by
  intro a h0 hmono h9
  exact h a h0 hmono h9 (fun _ _ _ k hk => absurd hk (Nat.not_lt_zero k))

theorem main : H1 → H2 → H3 → H4 → OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H4_R1_H2_R1_H3_R2.H2 := by
  intro h1 h2 h3 h4 p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1 _ (by simp)
  · exact h4 _ (by simp)
  · exact h3 _ (by simp)
  · exact h1 _ (by simp)
  · exact h1 _ (by simp)
  · exact h2 _ (by simp)
  · exact h3 _ (by simp)
  · exact h2 _ (by simp)
  · exact h2 _ (by simp)
  · exact h2 _ (by simp)
  · exact h1 _ (by simp)
  · exact h1 _ (by simp)
  · exact h3 _ (by simp)
  · exact h3 _ (by simp)
  · exact h3 _ (by simp)
  · exact h1 _ (by simp)
  · exact h2 _ (by simp)
  · exact h1 _ (by simp)
  · exact h4 _ (by simp)
  · exact h4 _ (by simp)
  · exact h3 _ (by simp)
  · exact h2 _ (by simp)
  · exact h4 _ (by simp)
  · exact h2 _ (by simp)
  · exact h1 _ (by simp)
  · exact h3 _ (by simp)
  · exact h3 _ (by simp)
  · exact h2 _ (by simp)
  · exact h4 _ (by simp)
  · exact h1 _ (by simp)

end OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H4_R1_H2_R1_H3_R2_H2_R1
