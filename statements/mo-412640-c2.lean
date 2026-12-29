-- corrects: mo-412640
import Mathlib

/-!
# Vanishing averages over large cubes, compared with BMO, VMO, L^p and Sobolev spaces

Source: https://mathoverflow.net/questions/412640
Credit: @yhay81

The source takes a vector field `V` on `ℝⁿ` whose averages over the cubes `x + [0,l]ⁿ` tend to `0`
as `l → ∞`, uniformly in `x`. It asks how this condition is related to better known ones, whether
such a `V` is in BMO, in VMO, in any `L^p` or in any Sobolev space, and whether the answers change
when `V` is also in `L^∞`. The former edition only bounded the averages of `sin` on the line.

The theorem answers these questions for every `n ≥ 1`:
1. every `V` in `L^p`, or in `W^{k,p}`, with `1 ≤ p < ∞` satisfies the condition;
2. some `V` lies in BMO, VMO, `L^∞` and all `W^{k,∞}` and does not satisfy it;
3. some `V` satisfies it and lies in none of BMO, VMO, `L^p`, `W^{k,p}` (`1 ≤ p ≤ ∞`, all `k`);
4. every `V` in `L^∞` that satisfies it is in BMO (the condition is not needed for this);
5. some `V` in `L^∞` satisfies it and lies in none of VMO, `L^p` for `1 ≤ p < ∞`, and `W^{k,p}` for
   `k ≥ 1` and `1 ≤ p ≤ ∞`.

The source's general question about `more well-known conditions` is treated only for the spaces it
names. In a comment Christian Remling points out that those spaces impose local requirements, which
the condition does not.

Conventions: `V` is locally integrable, so that the averages make sense. The domain is
`Fin n → ℝ` with Lebesgue measure (the choice of a norm on it plays no role), and
values have the Euclidean norm. BMO and VMO use the mean oscillation over cubes with sides parallel to the axes; VMO is the set of BMO
functions whose mean oscillation tends to `0` uniformly as the side of the cube tends to `0`.
`W^{k,p}` has integer order `k` and is defined by weak partial derivatives; `W^{0,p}` is `L^p`.
-/

namespace OMA.S_mo_412640_c2

open MeasureTheory Filter Topology
open scoped ENNReal

/-- Vector fields on `ℝⁿ`, with Euclidean norm on the values. -/
abbrev VecField (n : ℕ) : Type := (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)

/-- The cube `x + [0,l]ⁿ`. -/
def cube {n : ℕ} (x : Fin n → ℝ) (l : ℝ) : Set (Fin n → ℝ) :=
  Set.Icc x (fun i => x i + l)

/-- The condition of the source: `sup_x |l⁻ⁿ ∫_{[0,l]ⁿ} V (x + y) dy| → 0` as `l → ∞`. -/
def VanishingAverages {n : ℕ} (V : VecField n) : Prop :=
  LocallyIntegrable V ∧
    Tendsto (fun l : ℝ => ⨆ x : Fin n → ℝ, ‖(l ^ n)⁻¹ • ∫ y in cube 0 l, V (x + y)‖ₑ) atTop (𝓝 0)

/-- Mean oscillation of `V` over the cube `x + [0,l]ⁿ`. -/
noncomputable def meanOsc {n : ℕ} (V : VecField n) (x : Fin n → ℝ) (l : ℝ) : ℝ :=
  ⨍ y in cube x l, ‖V y - ⨍ z in cube x l, V z‖

/-- Bounded mean oscillation. -/
def MemBMO {n : ℕ} (V : VecField n) : Prop :=
  LocallyIntegrable V ∧ ∃ C : ℝ, ∀ x : Fin n → ℝ, ∀ l : ℝ, 0 < l → meanOsc V x l ≤ C

/-- Vanishing mean oscillation. -/
def MemVMO {n : ℕ} (V : VecField n) : Prop :=
  MemBMO V ∧ ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ x : Fin n → ℝ, ∀ l : ℝ, 0 < l → l < δ → meanOsc V x l ≤ ε

/-- `G` is the weak partial derivative of `V` in the direction of the `i`-th coordinate. -/
def IsWeakPartial {n : ℕ} (i : Fin n) (V G : VecField n) : Prop :=
  ∀ φ : (Fin n → ℝ) → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
    ∫ x, fderiv ℝ φ x (Pi.single i 1) • V x = -∫ x, φ x • G x

/-- The Sobolev space `W^{k,p}`: weak partial derivatives up to order `k` exist and are in `L^p`. -/
def MemSobolev {n : ℕ} (p : ℝ≥0∞) : ℕ → VecField n → Prop
  | 0, V => MemLp V p
  | k + 1, V => MemLp V p ∧ ∀ i : Fin n, ∃ G : VecField n, IsWeakPartial i V G ∧ MemSobolev p k G

theorem main : ∀ n : ℕ, 1 ≤ n →
    (∀ (V : VecField n) (p : ℝ≥0∞) (k : ℕ), 1 ≤ p → p ≠ ∞ → (MemLp V p ∨ MemSobolev p k V) →
      VanishingAverages V) ∧
    (∃ V : VecField n, MemBMO V ∧ MemVMO V ∧ MemLp V ∞ ∧ (∀ k : ℕ, MemSobolev ∞ k V) ∧
      ¬ VanishingAverages V) ∧
    (∃ V : VecField n, VanishingAverages V ∧ ¬ MemBMO V ∧ ¬ MemVMO V ∧
      (∀ p : ℝ≥0∞, 1 ≤ p → ¬ MemLp V p) ∧
      (∀ (p : ℝ≥0∞) (k : ℕ), 1 ≤ p → ¬ MemSobolev p k V)) ∧
    (∀ V : VecField n, MemLp V ∞ → VanishingAverages V → MemBMO V) ∧
    (∃ V : VecField n, MemLp V ∞ ∧ VanishingAverages V ∧ ¬ MemVMO V ∧
      (∀ p : ℝ≥0∞, 1 ≤ p → p ≠ ∞ → ¬ MemLp V p) ∧
      (∀ (p : ℝ≥0∞) (k : ℕ), 1 ≤ p → 1 ≤ k → ¬ MemSobolev p k V)) := by
  sorry

end OMA.S_mo_412640_c2
