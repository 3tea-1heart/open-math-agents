import OMAStatements.S_g_relu_minimal_width_5_3

/-
Reduction of `g-relu-minimal-width-5-3` via affine rescaling of the domain and output scaling:
- `H1`: Width-7 ReLU networks are universal on all compact subsets of `ℝ⁵` at all accuracies
  `ε > 0` iff they approximate every continuous `f : ℝ⁵ → ℝ³` within error `< 1` on the unit
  cube `[0, 1]⁵`.
- `H2`: the equivalent obstruction on the unit cube at accuracy `1`: some continuous
  `f : ℝ⁵ → ℝ³` cannot be approximated within `< 1` on `[0, 1]⁵` by any width-7 ReLU network.
-/

namespace OMA.R_g_relu_minimal_width_5_3_R1

open OMA.S_g_relu_minimal_width_5_3

def H1 : Prop :=
  universal 7 ↔
    ∀ f : Vec 5 → Vec 3, Continuous f →
      ∃ g : Vec 5 → Vec 3, Net 7 g ∧
        ∀ x : Vec 5, (∀ i, 0 ≤ x i ∧ x i ≤ 1) → ∀ i : Fin 3, |g x i - f x i| < 1

def H2 : Prop :=
  ∃ f : Vec 5 → Vec 3, Continuous f ∧
    ∀ g : Vec 5 → Vec 3, Net 7 g →
      ∃ x : Vec 5, (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧ ∃ i : Fin 3, 1 ≤ |g x i - f x i|

theorem main : H1 → H2 → type_of% @OMA.S_g_relu_minimal_width_5_3.main := by
  rintro h1 ⟨f, hf, hno⟩ hu
  obtain ⟨g, hg, hlt⟩ := h1.1 hu f hf
  obtain ⟨x, hx, i, hge⟩ := hno g hg
  exact absurd (hlt x hx i) (not_lt.mpr hge)

end OMA.R_g_relu_minimal_width_5_3_R1
