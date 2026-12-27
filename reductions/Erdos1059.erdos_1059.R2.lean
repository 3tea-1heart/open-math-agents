import FormalConjectures.ErdosProblems.«1059»
import Mathlib

/-! Factorial differences via sparse shifts, after Johan Land, 2026.
   The application below requires good prime mass only for a sequence of
   windows. We find them using elementary Chebyshev bounds. -/
namespace OMA.R_Erdos1059_erdos_1059_R2
open Filter Asymptotics
open scoped Classical

-- Primitive character sum estimate over the prime window.
def H1 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 3 ≤ X → ∀ Q : ℕ, (Q : ℝ) ≤ X ^ ((1 : ℝ) / 50) →
    ∑ q ∈ Finset.Ioc 0 Q, ∑ χ ∈ (if hq : q = 0 then (∅ : Finset (DirichletCharacter ℂ q))
      else have : NeZero q := ⟨hq⟩
           (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (·.IsPrimitive)),
      ‖∑ p ∈ (Finset.Ioc ⌊2 * X⌋₊ ⌊3 * X⌋₊).filter Nat.Prime,
        χ (p : ZMod q) * (Real.log (p : ℝ) : ℂ)‖ ≤ C * X * Real.log X ^ 4

-- Tilted Euler product and reciprocal logarithmic normalizer.
def H2 : Prop :=
  let ρ := fun d : ℕ => ∏ q ∈ d.primeFactors, 1 / ((q : ℝ) - 2)
  (∀ {z y : ℝ}, 4 ≤ z → z ≤ y → ∀ {γ : ℝ}, 0 ≤ γ → γ ≤ 2 / Real.log y →
    ∀ {P : Finset ℕ}, (∀ p ∈ P, p.Prime ∧ z < (p : ℝ) ∧ (p : ℝ) ≤ y) →
    ∑ d ∈ (∏ p ∈ P, p).divisors, ρ d * (d : ℝ) ^ γ ≤
      Real.exp (1 / 2 + 16 * Real.exp 2 + 12) * (Real.log y / Real.log z)) ∧
  (∀ᶠ X : ℝ in atTop, ∀ (k : ℕ) (h : Fin k → ℕ),
    (∀ i, 1 ≤ h i) → Function.Injective h → (∀ i, (h i : ℝ) ≤ X) → (k : ℝ) ≤ Real.log X →
    let z := Real.log X ^ 100
    let y := Real.exp (Real.log X / Real.log (Real.log X) ^ 5)
    let Δ := (∏ i, h i) * ∏ p ∈ (Finset.univ : Finset (Fin k × Fin k)).filter (fun p => p.1 < p.2),
      Nat.dist (h p.1) (h p.2)
    let P := ((Finset.Ioc ⌊z⌋₊ ⌊y⌋₊).filter (fun q : ℕ => q.Prime ∧ z < (q : ℝ))).filter (fun q => ¬q ∣ Δ)
    1 / (3200 * Real.exp 6) ≤ ∑ d ∈ (∏ p ∈ P, p).divisors.erase 1, ρ d / Real.log d)

-- Truncated sieve with the two analytic estimates as inputs.
def H3 : Prop :=
  (∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 3 ≤ X → ∀ Q : ℕ, (Q : ℝ) ≤ X ^ ((1 : ℝ) / 50) →
    ∑ q ∈ Finset.Ioc 0 Q, ∑ χ ∈ (if hq : q = 0 then (∅ : Finset (DirichletCharacter ℂ q))
      else have : NeZero q := ⟨hq⟩
           (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (·.IsPrimitive)),
      ‖∑ p ∈ (Finset.Ioc ⌊2 * X⌋₊ ⌊3 * X⌋₊).filter Nat.Prime,
        χ (p : ZMod q) * (Real.log (p : ℝ) : ℂ)‖ ≤ C * X * Real.log X ^ 4) →
  (
    let ρ := fun d : ℕ => ∏ q ∈ d.primeFactors, 1 / ((q : ℝ) - 2)
    (∀ {z y : ℝ}, 4 ≤ z → z ≤ y → ∀ {γ : ℝ}, 0 ≤ γ → γ ≤ 2 / Real.log y →
      ∀ {P : Finset ℕ}, (∀ p ∈ P, p.Prime ∧ z < (p : ℝ) ∧ (p : ℝ) ≤ y) →
      ∑ d ∈ (∏ p ∈ P, p).divisors, ρ d * (d : ℝ) ^ γ ≤
        Real.exp (1 / 2 + 16 * Real.exp 2 + 12) * (Real.log y / Real.log z)) ∧
    (∀ᶠ X : ℝ in atTop, ∀ (k : ℕ) (h : Fin k → ℕ),
      (∀ i, 1 ≤ h i) → Function.Injective h → (∀ i, (h i : ℝ) ≤ X) → (k : ℝ) ≤ Real.log X →
      let z := Real.log X ^ 100
      let y := Real.exp (Real.log X / Real.log (Real.log X) ^ 5)
      let Δ := (∏ i, h i) * ∏ p ∈ (Finset.univ : Finset (Fin k × Fin k)).filter (fun p => p.1 < p.2),
        Nat.dist (h p.1) (h p.2)
      let P := ((Finset.Ioc ⌊z⌋₊ ⌊y⌋₊).filter (fun q : ℕ => q.Prime ∧ z < (q : ℝ))).filter (fun q => ¬q ∣ Δ)
      1 / (3200 * Real.exp 6) ≤ ∑ d ∈ (∏ p ∈ P, p).divisors.erase 1, ρ d / Real.log d)) →
  ∀ K : ℝ → ℕ, (fun X => (K X : ℝ)) =o[atTop] Real.log →
  ∀ᶠ X in atTop, X / 2 ≤ (∑ p ∈ (Finset.Ioc ⌊2*X⌋₊ ⌊3*X⌋₊).filter Nat.Prime, Real.log (p : ℝ)) → (∑ p ∈ (Finset.Ioc ⌊2*X⌋₊ ⌊3*X⌋₊).filter Nat.Prime, Real.log (p : ℝ)) ≤ 5 * X →
  ∀ k ≤ K X, ∀ h : Fin k → ℕ, Function.Injective h → (∀ i, 1 ≤ h i ∧ (h i : ℝ) ≤ X) →
  ∃ p : ℕ, p.Prime ∧ 2*X < p ∧ (p : ℝ) ≤ 3*X ∧ ∀ i, (p - h i).Composite

-- Factorial envelope and cofinal windows of adequate prime mass.
def H4 : Prop :=
  ∃ K : ℝ → ℕ, (fun X => (K X : ℝ)) =o[atTop] Real.log ∧
  ∀ T : ℝ, ∃ X ≥ T, X / 2 ≤ (∑ p ∈ (Finset.Ioc ⌊2*X⌋₊ ⌊3*X⌋₊).filter Nat.Prime, Real.log (p : ℝ)) ∧
    (∑ p ∈ (Finset.Ioc ⌊2*X⌋₊ ⌊3*X⌋₊).filter Nat.Prime, Real.log (p : ℝ)) ≤ 5 * X ∧
    1 ≤ K X ∧ (Nat.factorial (K X) : ℝ) ≤ X ∧ 3*X < Nat.factorial (K X+1)

theorem main : H1 → H2 → H3 → H4 → type_of% @Erdos1059.erdos_1059 := by
  intro hV hN hS hF
  obtain ⟨K, hK, hw⟩ := hF
  obtain ⟨T, ht⟩ := Filter.eventually_atTop.mp (hS hV hN K hK)
  apply Set.infinite_of_forall_exists_gt
  intro n
  obtain ⟨X, hx, hlow, hupp, hm, hfac, hnext⟩ := hw (max T (n : ℝ))
  let k := K X
  let h : Fin k → ℕ := fun i => Nat.factorial (i.val + 1)
  have hinj : Function.Injective h := by
    intro i j hij
    apply Fin.ext
    by_cases he : i.val = j.val
    · exact he
    · have hne : 1 < i.val + 1 ∨ 1 < j.val + 1 := by omega
      have := (Nat.factorial_inj' hne).mp hij
      omega
  have hb : ∀ i, 1 ≤ h i ∧ (h i : ℝ) ≤ X := by
    intro i
    refine ⟨Nat.factorial_pos _, le_trans ?_ hfac⟩
    exact Nat.cast_le.mpr (Nat.factorial_le i.isLt)
  obtain ⟨p, hp, hlo, hhi, hc⟩ :=
    ht X ((le_max_left _ _).trans hx) hlow hupp k le_rfl h hinj hb
  have hn : (n : ℝ) ≤ X := (le_max_right _ _).trans hx
  refine ⟨p, ⟨hp, ?_⟩, Nat.cast_lt.mp (by linarith : (n : ℝ) < p)⟩
  rintro d ⟨hd, j, rfl⟩
  have hj : j ≤ k := by
    by_contra! he
    have hf : (Nat.factorial (K X + 1) : ℝ) ≤ Nat.factorial j :=
      Nat.cast_le.mpr (Nat.factorial_le he)
    linarith [Nat.cast_lt (α := ℝ) |>.mpr hd]
  cases j with
  | zero =>
    simpa [h] using hc ⟨0, hm⟩
  | succ j => exact hc ⟨j, hj⟩

end OMA.R_Erdos1059_erdos_1059_R2
