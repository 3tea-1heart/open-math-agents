import OMAReductions.R_mo_510858_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_mo_510858_R1_H2_R1_H2_R1

open Filter SimpleGraph
open OMA.S_mo_510858 (expectedIntersections QuasiIsometricToLattice)

/-- Step 1 (Analytic reduction): every connected infinite vertex-transitive graph
of degree `5 ≤ d` with polynomial expected intersections is unimodular and has
sub-quartic ball growth along a subsequence with a power saving `4 - δ`. -/
def H1 : Prop :=
  ∀ (V : Type) [Infinite V] (G : SimpleGraph V) [G.LocallyFinite]
    (d : ℕ) (v : V) (neighbors : ∀ x : V, (G.neighborFinset x).Nonempty),
    G.Connected → 5 ≤ d → G.IsRegularOfDegree d →
    (∀ x y : V, ∃ e : G ≃g G, e x = y) →
    (∃ (c α : ℝ), 0 < c ∧ 0 < α ∧
      ∀ᶠ n : ℕ in atTop, c * (n : ℝ) ^ α ≤ expectedIntersections G neighbors v n) →
    (∀ x y : V,
      ({z : V | ∃ e : G ≃g G, e x = x ∧ e y = z} : Set V).ncard =
      ({z : V | ∃ e : G ≃g G, e y = y ∧ e x = z} : Set V).ncard) ∧
    (∃ δ : ℝ, 0 < δ ∧
      ∀ c₀ : ℝ, 0 < c₀ → ∃ r : ℕ, 1 ≤ r ∧
        (({x : V | G.dist v x ≤ r} : Set V).ncard : ℝ) < c₀ * (r : ℝ) ^ ((4 : ℝ) - δ))

/-- Step 2 (Trofimov-Gromov geometric core, the single open step):
every connected infinite unimodular vertex-transitive graph of degree `5 ≤ d`
(not a positive power of `ℤ`) with sub-quartic ball growth is quasi-isometric
to a Cayley graph of a finitely generated virtually nilpotent group.
Strictly easier than the target: all probability, random-walk, unimodularity,
isoperimetric, Nash-recurrence, Bass-Guivarc'h rank-3 classification, and
lattice quasi-isometry arguments are removed and proved in `H1` and `H3`. -/
def H2 : Prop :=
  ∀ (V : Type) [Infinite V] (G : SimpleGraph V) [G.LocallyFinite]
    (d : ℕ) (v : V),
    G.Connected → 5 ≤ d → G.IsRegularOfDegree d →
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
    ∃ (Γ : Type) (_ : Group Γ) (S : Finset Γ),
      (∃ N : Subgroup Γ, N.FiniteIndex ∧ Group.IsNilpotent N) ∧
      Subgroup.closure (S : Set Γ) = ⊤ ∧
      ∃ (H : SimpleGraph Γ),
        (∀ g h : Γ, H.Adj g h ↔ g ≠ h ∧ (g⁻¹ * h ∈ S ∨ h⁻¹ * g ∈ S)) ∧
        ∃ (f : V → Γ) (A B : ℝ), 1 ≤ A ∧ 0 ≤ B ∧
          (∀ x y : V, (G.dist x y : ℝ) / A - B ≤ (H.dist (f x) (f y) : ℝ) ∧
            (H.dist (f x) (f y) : ℝ) ≤ A * (G.dist x y : ℝ) + B) ∧
          (∀ w : Γ, ∃ x : V, (H.dist (f x) w : ℝ) ≤ B)

/-- Step 3 (Algebraic Bass-Guivarc'h D < 4 and lattice QI):
if a connected infinite locally finite graph with sub-quartic ball growth is
quasi-isometric to a Cayley graph of a finitely generated virtually nilpotent group,
then it is quasi-isometric to `ℤ^k` for some `1 ≤ k ≤ 3`. -/
def H3 : Prop :=
  ∀ (V : Type) [Infinite V] (G : SimpleGraph V) [G.LocallyFinite] (v : V),
    G.Connected →
    (∀ c₀ : ℝ, 0 < c₀ → ∃ r : ℕ, 1 ≤ r ∧
      (({x : V | G.dist v x ≤ r} : Set V).ncard : ℝ) < c₀ * (r : ℝ) ^ (4 : ℕ)) →
    (∃ (Γ : Type) (_ : Group Γ) (S : Finset Γ),
      (∃ N : Subgroup Γ, N.FiniteIndex ∧ Group.IsNilpotent N) ∧
      Subgroup.closure (S : Set Γ) = ⊤ ∧
      ∃ (H : SimpleGraph Γ),
        (∀ g h : Γ, H.Adj g h ↔ g ≠ h ∧ (g⁻¹ * h ∈ S ∨ h⁻¹ * g ∈ S)) ∧
        ∃ (f : V → Γ) (A B : ℝ), 1 ≤ A ∧ 0 ≤ B ∧
          (∀ x y : V, (G.dist x y : ℝ) / A - B ≤ (H.dist (f x) (f y) : ℝ) ∧
            (H.dist (f x) (f y) : ℝ) ≤ A * (G.dist x y : ℝ) + B) ∧
          (∀ w : Γ, ∃ x : V, (H.dist (f x) w : ℝ) ≤ B)) →
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3 ∧ QuasiIsometricToLattice G k

theorem main : H1 → H2 → H3 → OMA.R_mo_510858_R1_H2_R1.H2 := by
  intro h1 h2 h3 V _ G _ d v neighbors hc hd5 hreg ht hno hint
  obtain ⟨hunim, hvol⟩ := h1 V G d v neighbors hc hd5 hreg ht hint
  have hq := h2 V G d v hc hd5 hreg ht hno hunim hvol
  have hvol4 : ∀ c₀ : ℝ, 0 < c₀ → ∃ r : ℕ, 1 ≤ r ∧
      (({x : V | G.dist v x ≤ r} : Set V).ncard : ℝ) < c₀ * (r : ℝ) ^ (4 : ℕ) := by
    obtain ⟨δ, hδ, hsub⟩ := hvol
    intro c₀ hc₀
    obtain ⟨r, hr1, hlt⟩ := hsub c₀ hc₀
    refine ⟨r, hr1, lt_of_lt_of_le hlt ?_⟩
    have hrR : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
    have hpow : (r : ℝ) ^ ((4 : ℝ) - δ) ≤ (r : ℝ) ^ (4 : ℕ) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hrR (by norm_num; linarith)
    exact mul_le_mul_of_nonneg_left hpow hc₀.le
  exact h3 V G v hc hvol4 hq

end OMA.R_mo_510858_R1_H2_R1_H2_R1
