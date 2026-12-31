import OMAReductions.R_oeis_a401737_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @jmillertasirio
/-! Each positive side length can forbid at most one color. -/

open OMA.S_oeis_a401737 Finset

private theorem color_bound {T : ℕ → ℕ → ℕ} (hT : Good T) (x y : ℕ) :
    T x y ≤ min x y := by
  let sides := Icc 1 (min x y)
  let corner := fun d => T (x - d) (y - d)
  have sub : range (T x y) ⊆ sides.image corner := by
    intro c hc
    have hl := mem_range.mp hc
    by_contra hmiss
    apply (not_le_of_gt hl) ((hT x y).2 ?_)
    rintro ⟨d, hd, hx, hy, _, _, he⟩
    exact hmiss (mem_image.mpr ⟨d, mem_Icc.mpr ⟨hd, le_min hx hy⟩, he⟩)
  calc
    T x y = (range (T x y)).card := (card_range _).symm
    _ ≤ (sides.image corner).card := card_le_card sub
    _ ≤ sides.card := card_image_le
    _ = min x y := by simp [sides, Nat.card_Icc]

theorem OMA.solution : OMA.R_oeis_a401737_R1_H2_R1_H1_R1.H2 := by
  intro T h hT
  have := color_bound hT 0 0
  omega
