import OMAReductions.R_arxiv_2411_06953_R2_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

open Filter Topology Set
open scoped BigOperators

namespace OMA.R_arxiv_2411_06953_R2_H1_R1_H3_R1

private abbrev Dig := ℕ → ℤ

private def Valid (a : Dig) : Prop := ∀ n, -1 ≤ a n ∧ a n ≤ 1

private noncomputable def F (a : Dig) (x : ℝ) : ℝ :=
  1 + ∑' n : ℕ, (a n : ℝ) * x ^ (n + 1)

private def Cross (a : Dig) (x : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ l r, |l - x| < ε ∧ |r - x| < ε ∧ F a l < 0 ∧ 0 < F a r

private def Pushes (a b : Dig) (x : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ w : ℝ, |w - x| < η ∧ F a w * F b x < 0

private def Rigid (x y : ℝ) : Prop :=
  ∀ a, Valid a → F a x = 0 → F a y = 0 →
    (∃ η : ℝ, 0 < η ∧ ∀ z : ℝ,
      (0 < |z - x| → |z - x| < η → F a z ≠ 0) ∧
      (0 < |z - y| → |z - y| < η → F a z ≠ 0)) ∧
    ¬ (∃ᶠ n in atTop, ∃ b, (Valid b ∧ ∀ i, i ≠ n → b i = a i) ∧
      Pushes a b x ∧ Pushes a b y)

private noncomputable def val (c : Dig) (x : ℝ) : ℝ :=
  ∑' n : ℕ, (c n : ℝ) * x ^ n

private def cut (c : Dig) (n : ℕ) : Dig :=
  fun i => c (i + n)

private def Stay (s r : ℝ) (c : Dig) : Prop :=
  ∀ n : ℕ, |val (cut c n) s| ≤ r

private def Reach (s t r x y : ℝ) : Prop :=
  ∃ c, Valid c ∧ Stay s r c ∧ val c s = x ∧ val c t = y

private def Above (s t r x y : ℝ) : Prop :=
  ∃ z, Reach s t r x z ∧ y < z

private def OuterBridge1 (s t r : ℝ) : Prop :=
  ∀ u v : ℝ, |u| ≤ r → |v| ≤ r → s * (u + v) = 1 → r < |u - v| →
    ∃ y₁ y₂, Reach s t r u y₁ ∧ Reach s t r v y₂ ∧ 1 < t * (y₁ + y₂)

private def OuterBridge2 (s t r : ℝ) : Prop :=
  ∀ u v : ℝ, |u| ≤ r → |v| ≤ r → s * (u + v) = -1 → r < |u - v| →
    ∃ y₁ y₂, Reach s t r u y₁ ∧ Reach s t r v y₂ ∧ -1 < t * (y₁ + y₂)

private def digits (c : Dig) : Dig
  | 0 => 1
  | n + 1 => c n

private def shift (k : ℕ) (a : Dig) : Dig :=
  fun n => if k ≤ n then a (n - k) else 0

private def productDigits (N : ℕ) (b a : Dig) : Dig :=
  fun n => ∑ k ∈ Finset.range (N + 1), b k * shift k a n

private def NoFiniteMultiple (c : Dig) (s : ℝ) : Prop :=
  ∀ (N : ℕ) (b : Dig), b 0 = 1 →
    (∑ k ∈ Finset.range (N + 1), b k) = 0 →
    (∑ k ∈ Finset.range (N + 1), (b k : ℝ) * s ^ k) ≠ 0 →
    ¬ Valid (productDigits N b (digits c))

private def MultiplierStep : Prop :=
  ∀ s t : ℝ, 0 < s → s < t → t < 1 → Rigid s t →
    ∀ c : Dig, Valid c → F c s = 0 → F c t = 0 → Cross c s →
      (∃ d : ℤ, ∀ᶠ n in atTop, c n = d) → NoFiniteMultiple c s

private def TailSign (c : Dig) (t : ℝ) (d : ℤ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ x, 0 < |x - t| → |x - t| < δ → F c x * (d : ℝ) < 0

private def SignStep : Prop :=
  ∀ s t : ℝ, 0 < s → s < t → t < 1 → Rigid s t →
    ∀ c : Dig, Valid c → F c s = 0 → F c t = 0 → Cross c s →
      ∀ d : ℤ, (d = 1 ∨ d = -1) → (∀ᶠ n in atTop, c n = d) → TailSign c t d

def H1 : Prop := MultiplierStep ∧ SignStep

-- The remaining step excludes witnesses with the wrong local sign and witnesses
-- whose numerator has an integral digit multiple preserving the crossing. Exact
-- root isolation and finite multiplier searches can screen witnesses before fiber analysis.
private def pad (N : ℕ) (a : Fin N → ℤ) (d : ℤ) : Dig :=
  fun n => if h : n < N then a ⟨n, h⟩ else d

def H2 : Prop :=
  ∀ s t : ℝ, 0 < s → s < t → t < 1 → s * t < 1 / 2 → Rigid s t →
    (∃ (N : ℕ) (a : Fin N → ℤ) (d : ℤ), (d = 1 ∨ d = -1) ∧
      let c := pad N a d
      Valid c ∧ F c s = 0 ∧ F c t = 0 ∧ Cross c s ∧ TailSign c t d ∧
        NoFiniteMultiple c s) →
    (∀ r : ℝ, s⁻¹ ≤ r → r < (1 - s)⁻¹ →
      ¬ (Above s t r (-s⁻¹) (-t⁻¹) ∧ OuterBridge1 s t r ∧ OuterBridge2 s t r)) →
    False

theorem main : H1 → H2 → OMA.R_arxiv_2411_06953_R2_H1_R1.H3 := by
  intro h1 h2 s t hs hst ht hp hrig hc hobs
  obtain ⟨c, hv, hcs, hct, hcross, _, d, hd, htail⟩ := hc
  obtain ⟨N, hN⟩ := eventually_atTop.mp htail
  let a : Fin N → ℤ := fun n => c n
  have hpad : pad N a d = c := by
    funext n
    by_cases hn : n < N
    · simp [pad, hn, a]
    · simpa [pad, hn] using (hN n (by omega)).symm
  refine h2 s t hs hst ht hp hrig ⟨N, a, d, hd, ?_⟩ hobs
  dsimp only
  rw [hpad]
  exact ⟨hv, hcs, hct, hcross, h1.2 s t hs hst ht hrig c hv hcs hct hcross d hd htail,
    h1.1 s t hs hst ht hrig c hv hcs hct hcross ⟨d, htail⟩⟩

end OMA.R_arxiv_2411_06953_R2_H1_R1_H3_R1
