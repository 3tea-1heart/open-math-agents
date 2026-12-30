import OMAReductions.R_mo_510858_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_mo_510858_R1_H2_R1_H1_R1

open Filter SimpleGraph
open OMA.S_mo_510858 (expectedIntersections QuasiIsometricToLattice)

/-- Analytic and low-degree reduction: every connected infinite vertex-transitive graph
of degree `1 ≤ d ≤ 4` that is not a positive power of `ℤ` and has polynomial expected
intersections must have degree `3 ≤ d ≤ 4`, be unimodular, and have sub-quartic ball
growth along a subsequence with a power saving `4 - δ`. -/
def H1 : Prop :=
  ∀ (V : Type) [Infinite V] (G : SimpleGraph V) [G.LocallyFinite]
    (d : ℕ) (v : V) (neighbors : ∀ x : V, (G.neighborFinset x).Nonempty),
    G.Connected → 0 < d → d ≤ 4 → G.IsRegularOfDegree d →
    (∀ x y : V, ∃ e : G ≃g G, e x = y) →
    (¬ ∃ (m : ℕ) (e : V ≃ ℤ), 0 < m ∧
      ∀ x y : V, G.Adj x y ↔
        0 < (e x - e y).natAbs ∧ (e x - e y).natAbs ≤ m) →
    (∃ (c α : ℝ), 0 < c ∧ 0 < α ∧
      ∀ᶠ n : ℕ in atTop, c * (n : ℝ) ^ α ≤ expectedIntersections G neighbors v n) →
    3 ≤ d ∧
    (∀ x y : V,
      ({z : V | ∃ e : G ≃g G, e x = x ∧ e y = z} : Set V).ncard =
      ({z : V | ∃ e : G ≃g G, e y = y ∧ e x = z} : Set V).ncard) ∧
    (∃ δ : ℝ, 0 < δ ∧
      ∀ c₀ : ℝ, 0 < c₀ → ∃ r : ℕ, 1 ≤ r ∧
        (({x : V | G.dist v x ≤ r} : Set V).ncard : ℝ) < c₀ * (r : ℝ) ^ ((4 : ℝ) - δ))

/-- Purely geometric sub-quartic structure theorem: every connected infinite unimodular
vertex-transitive graph of degree `3 ≤ d ≤ 4` (not a positive power of `ℤ`) whose ball
volumes drop below `c₀ * r ^ (4 - δ)` for every `c₀ > 0` is quasi-isometric to `ℤ^k`
for some `1 ≤ k ≤ 3`. This eliminates all random-walk, probability, spectral, and
isoperimetric analysis from the target, leaving only the geometric Trofimov-Gromov step
for sub-quartic unimodular graphs of degree 3 or 4. -/
def H2 : Prop :=
  ∀ (V : Type) [Infinite V] (G : SimpleGraph V) [G.LocallyFinite]
    (d : ℕ) (v : V),
    G.Connected → 3 ≤ d → d ≤ 4 → G.IsRegularOfDegree d →
    (∀ x y : V, ∃ e : G ≃g G, e x = y) →
    (¬ ∃ (m : ℕ) (e : V ≃ ℤ), 0 < m ∧
      ∀ x y : V, G.Adj x y ↔
        0 < (e x - e y).natAbs ∧ (e x - e y).natAbs ≤ m) →
    (∀ x y : V,
      ({z : V | ∃ e : G ≃g G, e x = x ∧ e y = z} : Set V).ncard =
      ({z : V | ∃ e : G ≃g G, e y = y ∧ e x = z} : Set V).ncard) →
    (∃ δ : ℝ, 0 < δ ∧
      ∀ c₀ : ℝ, 0 < c₀ → ∃ r : ℕ, 1 ≤ r ∧
        (({x : V | G.dist v x ≤ r} : Set V).ncard : ℝ) < c₀ * (r : ℝ) ^ ((4 : ℝ) - δ)) →
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3 ∧ QuasiIsometricToLattice G k

theorem main : H1 → H2 → OMA.R_mo_510858_R1_H2_R1.H1 := by
  intro h1 h2 V _ G _ d v neighbors hc hd h4 hreg ht hno hint
  obtain ⟨hd3, hunim, hvol⟩ := h1 V G d v neighbors hc hd h4 hreg ht hno hint
  exact h2 V G d v hc hd3 h4 hreg ht hno hunim hvol

end OMA.R_mo_510858_R1_H2_R1_H1_R1
