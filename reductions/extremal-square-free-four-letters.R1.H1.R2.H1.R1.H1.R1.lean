import OMAReductions.R_extremal_square_free_four_letters_R1_H1_R2_H1_R1

-- Credit: @bigdegenenergy

namespace OMA.R_extremal_square_free_four_letters_R1_H1_R2_H1_R1_H1_R1

open OMA.S_extremal_square_free_four_letters (SquareFree)
open OMA.R_extremal_square_free_four_letters_R1 (sq_iff ins_get)

open Classical in
-- The finite search assigns 125 letters, so it removes 64 letter choices.
-- An unknown letter can match any letter in a possible square.
def H1 : Prop :=
  ∀ v : List (Fin 4), v.length = 125 → SquareFree v →
    let masked (j : ℕ) : Option (Fin 4) := if 32 ≤ j then v[j - 32]? else none
    let inserted (p : ℕ × Fin 4) (j : ℕ) : Option (Fin 4) :=
      if j < p.1 then masked j else if j = p.1 then some p.2 else masked (j - 1)
    17 ≤ (((Finset.range 190 ×ˢ (Finset.univ : Finset (Fin 4))).filter
      (fun p => 63 ≤ p.1 ∧ p.1 < 127 ∧
        ∀ i l : ℕ, 1 ≤ l → l ≤ 32 → i + 2 * l ≤ 190 →
          i ≤ p.1 → p.1 < i + 2 * l → ¬ ∀ t, t < l →
            ∀ a b, inserted p (i + t) = some a →
              inserted p (i + l + t) = some b → a = b))).card

def H2 : Prop :=
  ∀ (w : List (Fin 4)) (p : ℕ × Fin 4),
    w.length = 189 → SquareFree w → p.1 ≤ w.length →
    let v := (w.drop 32).take 125
    let masked (j : ℕ) : Option (Fin 4) := if 32 ≤ j then v[j - 32]? else none
    let inserted (j : ℕ) : Option (Fin 4) :=
      if j < p.1 then masked j else if j = p.1 then some p.2 else masked (j - 1)
    (∀ i l : ℕ, 1 ≤ l → l ≤ 32 → i + 2 * l ≤ 190 →
      i ≤ p.1 → p.1 < i + 2 * l → ¬ ∀ t, t < l →
        ∀ a b, inserted (i + t) = some a → inserted (i + l + t) = some b → a = b) →
    ∀ i l : ℕ, 1 ≤ l → l ≤ 32 → i + 2 * l ≤ w.length + 1 →
      ¬ ∀ t, t < l → (w.take p.1 ++ p.2 :: w.drop p.1)[i + t]? =
        (w.take p.1 ++ p.2 :: w.drop p.1)[i + l + t]?

private theorem crop_free (w : List (Fin 4)) (hw : SquareFree w) :
    SquareFree ((w.drop 32).take 125) := by
  intro i _ l hl hi h
  have hl₁ := (Finset.mem_Icc.mp hl).1
  have hn : ((w.drop 32).take 125).length = min 125 (w.length - 32) := by simp
  have hb : i + 2 * l ≤ 125 := by omega
  apply hw (32 + i) (Finset.mem_range.mpr (by omega))
    l (Finset.mem_Icc.mpr ⟨hl₁, by omega⟩) (by omega)
  apply (sq_iff _ _ _).mpr
  intro t ht
  have hget := (sq_iff _ _ _).mp h t ht
  simp only [List.getElem?_take_of_lt (show i + t < 125 by omega),
    List.getElem?_take_of_lt (show i + l + t < 125 by omega),
    List.getElem?_drop] at hget
  simpa only [Nat.add_assoc] using hget

open Classical in
set_option maxRecDepth 2048 in
theorem main : H1 → H2 → OMA.R_extremal_square_free_four_letters_R1_H1_R2_H1_R1.H1 := by
  intro h₁ h₂ w hn hw
  have hwc : ((w.drop 32).take 125).length = 125 := by simp [hn]
  refine (h₁ ((w.drop 32).take 125) hwc (crop_free w hw)).trans ?_
  apply Finset.card_le_card
  intro p hp
  obtain ⟨hp, hlo, hhi, hpass⟩ := Finset.mem_filter.mp hp
  exact Finset.mem_filter.mpr ⟨by simpa [hn] using hp, hlo, hhi,
    h₂ w p hn hw (by omega) hpass⟩

end OMA.R_extremal_square_free_four_letters_R1_H1_R2_H1_R1_H1_R1
