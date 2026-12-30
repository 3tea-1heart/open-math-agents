import OMAReductions.R_extremal_square_free_four_letters_R1_H1_R2_H1_R1_H1_R1

-- Credit: @bigdegenenergy

namespace OMA.P_extremal_square_free_four_letters_R1_H1_R2_H1_R1_H1_R1_H2

open OMA.R_extremal_square_free_four_letters_R1 (ins_get)
open OMA.R_extremal_square_free_four_letters_R1_H1_R2_H1_R1 (noSquare)
open OMA.R_extremal_square_free_four_letters_R1_H1_R2_H1_R1_H1_R1

private def masked (v : List (Fin 4)) (j : ℕ) : Option (Fin 4) :=
  if 32 ≤ j then v[j - 32]? else none

private def inserted (v : List (Fin 4)) (p : ℕ × Fin 4) (j : ℕ) : Option (Fin 4) :=
  if j < p.1 then masked v j else if j = p.1 then some p.2 else masked v (j - 1)

private theorem masked_some (w : List (Fin 4)) (j : ℕ) (a : Fin 4)
    (h : masked ((w.drop 32).take 125) j = some a) : w[j]? = some a := by
  by_cases hj : 32 ≤ j
  · have hindex : j - 32 < 125 := by
      by_contra hnot
      simp [masked, hj, hnot] at h
    simpa [masked, hj, List.getElem?_take, hindex, List.getElem?_drop,
      show 32 + (j - 32) = j by omega] using h
  · simp [masked, hj] at h

private theorem inserted_some (w : List (Fin 4)) (p : ℕ × Fin 4) (hp : p.1 ≤ w.length)
    (j : ℕ) (a : Fin 4) (h : inserted ((w.drop 32).take 125) p j = some a) :
    (w.take p.1 ++ p.2 :: w.drop p.1)[j]? = some a := by
  rw [ins_get _ _ _ hp]
  by_cases hlt : j < p.1
  · rw [if_pos hlt]
    exact masked_some _ _ _ (by simpa [inserted, hlt] using h)
  · by_cases heq : j = p.1
    · simpa [inserted, hlt, heq] using h
    · rw [if_neg hlt, if_neg heq]
      exact masked_some _ _ _ (by simpa [inserted, hlt, heq] using h)

theorem transfer : H2 := by
  intro w p hn hw hp
  dsimp only
  intro hv i l hl₁ hl₂ hib hs
  by_cases hleft : i + 2 * l ≤ p.1
  · apply noSquare w hw hl₁ (i := i) (by omega)
    intro t ht
    simpa [ins_get _ _ _ hp, show i + t < p.1 by omega,
      show i + l + t < p.1 by omega] using hs t ht
  · by_cases hright : p.1 < i
    · apply noSquare w hw hl₁ (i := i - 1) (by omega)
      intro t ht
      simpa [ins_get _ _ _ hp, show ¬ i + t < p.1 by omega,
        show i + t ≠ p.1 by omega, show ¬ i + l + t < p.1 by omega,
        show i + l + t ≠ p.1 by omega, show i + t - 1 = i - 1 + t by omega,
        show i + l + t - 1 = i - 1 + l + t by omega] using hs t ht
    · change (∀ i l : ℕ, 1 ≤ l → l ≤ 32 → i + 2 * l ≤ 190 →
        i ≤ p.1 → p.1 < i + 2 * l → ¬ ∀ t, t < l →
          ∀ a b, inserted ((w.drop 32).take 125) p (i + t) = some a →
            inserted ((w.drop 32).take 125) p (i + l + t) = some b → a = b) at hv
      apply hv i l hl₁ hl₂ (by omega) (by omega) (by omega)
      intro t ht a b ha hb
      have ha' := inserted_some w p hp _ _ ha
      have hb' := inserted_some w p hp _ _ hb
      rw [hs t ht, hb'] at ha'
      exact (Option.some.inj ha').symm

end OMA.P_extremal_square_free_four_letters_R1_H1_R2_H1_R1_H1_R1_H2

theorem OMA.solution : OMA.R_extremal_square_free_four_letters_R1_H1_R2_H1_R1_H1_R1.H2 :=
  OMA.P_extremal_square_free_four_letters_R1_H1_R2_H1_R1_H1_R1_H2.transfer
