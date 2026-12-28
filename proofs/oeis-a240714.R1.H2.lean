import OMAReductions.R_oeis_a240714_R1
import Mathlib

-- Credit: @jmillertasirio
/-! The smaller part p is at most n/2. For each such p only two larger parts need testing. -/

open OMA.S_oeis_a240714

private def inputs : List ℕ := [2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 32, 68, 152, 458]

private instance (n p : ℕ) : Decidable (IsSmallerPart n p) := by
  unfold IsSmallerPart
  infer_instance

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private theorem check_gaps : ∀ n ∈ inputs, 0 < n ∧ Even n ∧
    ∀ i : Fin (n / 2 + 1), IsSmallerPart n i.val →
      ¬ IsSmallerPart n (i.val + 6) ∧ ¬ IsSmallerPart n (i.val + 12) := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a240714_R1.H2 := by
  intro n hn
  have hin : n ∈ inputs := by simpa [inputs] using hn
  obtain ⟨hp, he, hg⟩ := check_gaps n hin
  refine ⟨hp, he, ?_⟩
  rintro ⟨p, q, h₁, h₂, hq⟩
  have hle := h₁.2.2
  have hx := hg ⟨p, by omega⟩ h₁
  rcases hq with rfl | rfl
  · exact hx.1 h₂
  · exact hx.2 h₂
