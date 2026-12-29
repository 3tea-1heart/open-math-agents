import OMAReductions.R_Mandelbrot_volume_frontier_mandelbrotSet_eq_zero_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_Mandelbrot_volume_frontier_mandelbrotSet_eq_zero_R1_H2_R1_H2_R1_H1_R1

open MeasureTheory Filter Metric Mandelbrot

-- On disks where the critical polynomial stays bounded, its oscillation
-- on each fixed smaller concentric disk tends to zero at almost every
-- recurrent boundary parameter.
def H1 : Prop :=
  let P := fun (n : ℕ) (c : ℂ) => (fun z : ℂ => z ^ 2 + c)^[n] 0
  ∀ᵐ c : ℂ ∂volume, c ∈ frontier mandelbrotSet →
    (∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ k ≥ N, ‖P k c‖ < ε) →
    ∀ b : ℝ, 0 < b → b < 1 → ∀ a : ℝ, 0 < a → ∀ᶠ n in atTop,
      ∀ r : ℝ, 0 < r → (∀ z ∈ ball c r, ‖P n z‖ ≤ 4) →
        ∀ z ∈ ball c (b*r), dist (P n z) (P n c) < a

-- Propagate the disk estimate through the quadratic recurrence.
def H2 : Prop :=
  let P := fun (n : ℕ) (c : ℂ) => (fun z : ℂ => z ^ 2 + c)^[n] 0
  ∀ c ∈ frontier mandelbrotSet,
    (∀ b : ℝ, 0 < b → b < 1 → ∀ a : ℝ, 0 < a → ∀ᶠ n in atTop,
      ∀ r : ℝ, 0 < r → (∀ z ∈ ball c r, ‖P n z‖ ≤ 4) →
        ∀ z ∈ ball c (b*r), dist (P n z) (P n c) < a) →
    ∀ b : ℝ, 0 < b → b < 1 → ∀ a : ℝ, 0 < a → ∀ᶠ n : ℕ in atTop,
      ∀ z ∈ ball c (b^n), ∀ j ≤ n, dist (P j z) (P j c) < a

-- Only the following case remains. Both uniform estimates are available.
-- In particular one can perturb c on every exponentially shrinking disk
-- while controlling the entire critical orbit up to time n. This removes
-- all parameters with exponential separation, even along a subsequence.
def H3 : Prop :=
  let P := fun (n : ℕ) (c : ℂ) => (fun z : ℂ => z ^ 2 + c)^[n] 0
  volume {c : ℂ | c ∈ frontier mandelbrotSet ∧ 0 < c.im ∧
    (∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ k ≥ N, ‖P k c‖ < ε) ∧
    (∀ b : ℝ, 0 < b → b < 1 → ∀ a : ℝ, 0 < a → ∀ᶠ n in atTop,
      ∀ r : ℝ, 0 < r → (∀ z ∈ ball c r, ‖P n z‖ ≤ 4) →
        ∀ z ∈ ball c (b*r), dist (P n z) (P n c) < a) ∧
    (∀ b : ℝ, 0 < b → b < 1 → ∀ a : ℝ, 0 < a → ∀ᶠ n : ℕ in atTop,
      ∀ z ∈ ball c (b^n), ∀ j ≤ n, dist (P j z) (P j c) < a)} = 0

theorem main : H1 → H2 → H3 →
    OMA.R_Mandelbrot_volume_frontier_mandelbrotSet_eq_zero_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 h3
  unfold H1 at h1
  unfold H2 at h2
  unfold H3 at h3
  dsimp only at h1 h2 h3
  rw [measure_eq_zero_iff_ae_notMem] at h3
  unfold OMA.R_Mandelbrot_volume_frontier_mandelbrotSet_eq_zero_R1_H2_R1_H2_R1.H1
  rw [measure_eq_zero_iff_ae_notMem]
  filter_upwards [h1, h3] with c hc hout
  rintro ⟨hf,hi,hr⟩
  have flat := hc hf hr
  exact hout ⟨hf,hi,hr,flat,h2 c hf flat⟩

end OMA.R_Mandelbrot_volume_frontier_mandelbrotSet_eq_zero_R1_H2_R1_H2_R1_H1_R1
