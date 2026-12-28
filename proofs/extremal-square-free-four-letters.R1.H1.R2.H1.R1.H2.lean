import OMAReductions.R_extremal_square_free_four_letters_R1_H1_R2_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_extremal_square_free_four_letters_R1_H1_R2_H1_R1_H2

open OMA.R_extremal_square_free_four_letters_R1_H1_R2_H1_R1
open OMA.S_extremal_square_free_four_letters (SquareFree)
open OMA.R_extremal_square_free_four_letters_R1 (ins_get)

private def Good (w : List (Fin 4)) (p : ℕ × Fin 4) : Prop :=
  ∀ i l : ℕ, 1 ≤ l → l ≤ 32 → i + 2 * l ≤ w.length + 1 →
    ¬ ∀ t, t < l → (w.take p.1 ++ p.2 :: w.drop p.1)[i + t]? =
      (w.take p.1 ++ p.2 :: w.drop p.1)[i + l + t]?

private def Local (w : List (Fin 4)) (a : ℕ) : List (Fin 4) :=
  ((w.drop (a - 63)).take 189)

private theorem local_get' (w : List (Fin 4)) (a j : ℕ) (hj : j < 189) :
    (Local w a)[j]? = w[a - 63 + j]? := local_get w a j hj

private theorem inside (w : List (Fin 4)) (hw : SquareFree w)
    {b i l : ℕ} {c : Fin 4} (hb : b ≤ w.length) (hl : 1 ≤ l)
    (hi : i + 2 * l ≤ w.length + 1)
    (h : ∀ t, t < l → (w.take b ++ c :: w.drop b)[i + t]? =
      (w.take b ++ c :: w.drop b)[i + l + t]?) :
    i ≤ b ∧ b < i + 2 * l := by
  constructor
  · by_contra! h'
    apply noSquare w hw hl (i := i - 1) (by omega)
    intro t ht
    have he := h t ht
    rw [ins_get _ _ _ hb, ins_get _ _ _ hb] at he
    simp only [if_neg (show ¬ i + t < b by omega),
      if_neg (show ¬ i + t = b by omega), if_neg (show ¬ i + l + t < b by omega),
      if_neg (show ¬ i + l + t = b by omega)] at he
    rwa [show i + t - 1 = i - 1 + t by omega,
      show i + l + t - 1 = i - 1 + l + t by omega] at he
  · by_contra! h'
    apply noSquare w hw hl (i := i) (by omega)
    intro t ht
    have he := h t ht
    rw [ins_get _ _ _ hb, ins_get _ _ _ hb] at he
    simp only [if_pos (show i + t < b by omega), if_pos (show i + l + t < b by omega)] at he
    exact he

private theorem put_get (w : List (Fin 4)) {a b j : ℕ} {c : Fin 4}
    (hb : b ≤ (Local w a).length) (hb' : a - 63 + b ≤ w.length)
    (hj : j ≤ 189) (hj' : j = 189 → b ≤ j) :
    ((Local w a).take b ++ c :: (Local w a).drop b)[j]? =
      (w.take (a - 63 + b) ++ c :: w.drop (a - 63 + b))[a - 63 + j]? := by
  rw [ins_get _ _ _ hb, ins_get _ _ _ hb']
  by_cases hlt : j < b
  · rw [if_pos hlt, if_pos (show a - 63 + j < a - 63 + b by omega),
      local_get' _ _ _ (by omega)]
  rw [if_neg hlt, if_neg (show ¬ a - 63 + j < a - 63 + b by omega)]
  by_cases heq : j = b
  · rw [if_pos heq, if_pos (show a - 63 + j = a - 63 + b by omega)]
  rw [if_neg heq, if_neg (show ¬ a - 63 + j = a - 63 + b by omega),
    local_get' _ _ _ (by omega)]
  rw [show a - 63 + (j - 1) = a - 63 + j - 1 by omega]

private theorem transport (w : List (Fin 4)) (hw : SquareFree w)
    {a b : ℕ} {c : Fin 4} (hb : b ≤ (Local w a).length)
    (ha : a ≤ a - 63 + b) (ha' : a - 63 + b < a + 64)
    (h : Good (Local w a) (b, c)) :
    Good w (a - 63 + b, c) := by
  have hn : (Local w a).length = min 189 (w.length - (a - 63)) := local_length w a
  have hw' : a - 63 + b ≤ w.length := by omega
  intro i l hl hl' hi he
  obtain ⟨hleft, hright⟩ := inside w hw hw' hl hi he
  have hs : a - 63 ≤ i := by omega
  have hcap : i + 2 * l ≤ a - 63 + 190 := by omega
  apply h (i - (a - 63)) l hl hl' (by omega)
  intro t ht
  rw [put_get w hb hw' (by omega) (by omega),
    put_get w hb hw' (by omega) (by omega)]
  simpa only [show a - 63 + (i - (a - 63) + t) = i + t by omega,
    show a - 63 + (i - (a - 63) + l + t) = i + l + t by omega] using he t ht

open Classical in
theorem locality : H2 := by
  intro w hw a _
  let count (w : List (Fin 4)) (a m : ℕ) : ℕ :=
    (((Finset.range (w.length + 1) ×ˢ (Finset.univ : Finset (Fin 4))).filter
      (fun p : ℕ × Fin 4 => a ≤ p.1 ∧ p.1 < a + m ∧ Good w p))).card
  change count (Local w a) (a - (a - 63)) 64 ≤ count w a 64
  dsimp only [count]
  apply Finset.card_le_card_of_injOn (fun p : ℕ × Fin 4 => (a - 63 + p.1, p.2))
  · rintro ⟨b, c⟩ hp
    obtain ⟨hp, hlow, hhigh, hgood⟩ := Finset.mem_filter.mp hp
    have hb : b ≤ (Local w a).length :=
      Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_product.mp hp).1)
    have hlen : (Local w a).length = min 189 (w.length - (a - 63)) := local_length w a
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr ?_,
      Finset.mem_univ _⟩, ?_, ?_, ?_⟩
    · dsimp
      omega
    · dsimp at hlow ⊢
      omega
    · dsimp at hhigh ⊢
      omega
    · exact transport w hw hb (by dsimp at hlow; omega)
        (by dsimp at hhigh; omega) hgood
  · rintro ⟨b, c⟩ _ ⟨d, e⟩ _ he
    simpa using Prod.mk.inj he

end OMA.P_extremal_square_free_four_letters_R1_H1_R2_H1_R1_H2

theorem OMA.solution : OMA.R_extremal_square_free_four_letters_R1_H1_R2_H1_R1.H2 :=
  OMA.P_extremal_square_free_four_letters_R1_H1_R2_H1_R1_H2.locality
