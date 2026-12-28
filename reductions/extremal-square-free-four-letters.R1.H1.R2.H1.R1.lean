import OMAReductions.R_extremal_square_free_four_letters_R1_H1_R2
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_extremal_square_free_four_letters_R1_H1_R2_H1_R1

open OMA.S_extremal_square_free_four_letters (SquareFree)
open OMA.R_extremal_square_free_four_letters_R1 (sq_iff ins_get)

-- The remaining step is one finite test: only the central 64 gaps of
-- words of exactly 189 letters. The other 125 letters supply all context
-- for half-lengths up to 32. The ends of the large window need no test.
def H1 : Prop := by
  classical
  let count (w : List (Fin 4)) (a m : ℕ) : ℕ :=
    (((Finset.range (w.length + 1) ×ˢ (Finset.univ : Finset (Fin 4))).filter
      (fun p : ℕ × Fin 4 => a ≤ p.1 ∧ p.1 < a + m ∧
        ∀ i l : ℕ, 1 ≤ l → l ≤ 32 → i + 2 * l ≤ w.length + 1 →
          ¬ ∀ t, t < l → (w.take p.1 ++ p.2 :: w.drop p.1)[i + t]? =
            (w.take p.1 ++ p.2 :: w.drop p.1)[i + l + t]?))).card
  exact ∀ w : List (Fin 4), w.length = 189 → SquareFree w → 17 ≤ count w 63 64

def H2 : Prop := by
  classical
  let count (w : List (Fin 4)) (a m : ℕ) : ℕ :=
    (((Finset.range (w.length + 1) ×ˢ (Finset.univ : Finset (Fin 4))).filter
      (fun p : ℕ × Fin 4 => a ≤ p.1 ∧ p.1 < a + m ∧
        ∀ i l : ℕ, 1 ≤ l → l ≤ 32 → i + 2 * l ≤ w.length + 1 →
          ¬ ∀ t, t < l → (w.take p.1 ++ p.2 :: w.drop p.1)[i + t]? =
            (w.take p.1 ++ p.2 :: w.drop p.1)[i + l + t]?))).card
  exact ∀ w : List (Fin 4), SquareFree w → ∀ a : ℕ, a + 64 ≤ w.length + 1 →
    count ((w.drop (a - 63)).take 189) (a - (a - 63)) 64 ≤ count w a 64

theorem noSquare (w : List (Fin 4)) (hw : SquareFree w) {i l : ℕ}
    (hl : 1 ≤ l) (hi : i + 2 * l ≤ w.length) :
    ¬ ∀ t, t < l → w[i + t]? = w[i + l + t]? := by
  exact fun h => hw i (Finset.mem_range.mpr (by omega)) l
    (Finset.mem_Icc.mpr ⟨hl, by omega⟩) hi ((sq_iff _ _ _).mpr h)

theorem local_get (w : List (Fin 4)) (a j : ℕ) (hj : j < 189) :
    (((w.drop (a - 63)).take 189))[j]? = w[(a - 63) + j]? := by
  simp only [List.getElem?_take_of_lt hj, List.getElem?_drop]

theorem local_length (w : List (Fin 4)) (a : ℕ) :
    (((w.drop (a - 63)).take 189)).length = min 189 (w.length - (a - 63)) := by
  simp

theorem local_free (w : List (Fin 4)) (hw : SquareFree w) (a : ℕ) :
    SquareFree (((w.drop (a - 63)).take 189)) := by
  intro i _ l hl hi h
  have hn := local_length w a
  have h1 : i + 2 * l ≤ 189 := by omega
  have h2 := (Finset.mem_Icc.mp hl).1
  apply noSquare w hw h2 (i := (a - 63) + i) (by omega)
  intro t ht
  have h3 := (sq_iff _ _ _).mp h t ht
  rw [local_get _ _ _ (by omega), local_get _ _ _ (by omega)] at h3
  simpa only [Nat.add_assoc] using h3

open Classical in
private theorem count_join (s : Finset (ℕ × Fin 4)) (a m n : ℕ) :
    let count (a m : ℕ) := (s.filter (fun p => a ≤ p.1 ∧ p.1 < a + m)).card
    count a (m + n) = count a m + count (a + m) n := by
  dsimp only
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext p
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hp, hlo, hhi⟩
      rcases lt_or_ge p.1 (a + m) with ht | ht
      · exact Or.inl ⟨hp, hlo, ht⟩
      · exact Or.inr ⟨hp, ht, by omega⟩
    · rintro (⟨hp, hlo, hhi⟩ | ⟨hp, hlo, hhi⟩)
      · exact ⟨hp, hlo, by omega⟩
      · exact ⟨hp, by omega, by omega⟩
  · rw [Finset.disjoint_left]
    intro p hp hq
    have hl := (Finset.mem_filter.mp hp).2.2
    have hr := (Finset.mem_filter.mp hq).2.1
    omega

open Classical in
theorem main : H1 → H2 → OMA.R_extremal_square_free_four_letters_R1_H1_R2.H1 := by
  intro h₁ h₂ w hw a ha
  let count (w : List (Fin 4)) (a m : ℕ) : ℕ :=
    (((Finset.range (w.length + 1) ×ˢ (Finset.univ : Finset (Fin 4))).filter
      (fun p : ℕ × Fin 4 => a ≤ p.1 ∧ p.1 < a + m ∧
        ∀ i l : ℕ, 1 ≤ l → l ≤ 32 → i + 2 * l ≤ w.length + 1 →
          ¬ ∀ t, t < l → (w.take p.1 ++ p.2 :: w.drop p.1)[i + t]? =
            (w.take p.1 ++ p.2 :: w.drop p.1)[i + l + t]?))).card
  change ∀ v : List (Fin 4), v.length = 189 → SquareFree v → 17 ≤ count v 63 64 at h₁
  change ∀ v : List (Fin 4), SquareFree v → ∀ b : ℕ, b + 64 ≤ v.length + 1 →
    count ((v.drop (b - 63)).take 189) (b - (b - 63)) 64 ≤ count v b 64 at h₂
  have one : ∀ b, 63 ≤ b → b + 126 ≤ w.length → 17 ≤ count w b 64 := by
    intro b hb hend
    have hn := local_length w b
    have he : b - (b - 63) = 63 := by omega
    have hlocal := h₂ w hw b (by omega)
    rw [he] at hlocal
    exact (h₁ ((w.drop (b - 63)).take 189) (by omega) (local_free w hw b)).trans hlocal
  have many : ∀ k b, 63 ≤ b → b + k * 64 + 62 ≤ w.length →
      k * 17 ≤ count w b (k * 64) := by
    intro k
    induction k with
    | zero => intro b _ _; omega
    | succ k ih =>
      intro b hb hend
      rw [show (k + 1) * 64 = k * 64 + 64 by omega]
      let pool := ((Finset.range (w.length + 1) ×ˢ (Finset.univ : Finset (Fin 4))).filter
        (fun p : ℕ × Fin 4 => ∀ i l : ℕ, 1 ≤ l → l ≤ 32 → i + 2 * l ≤ w.length + 1 →
          ¬ ∀ t, t < l → (w.take p.1 ++ p.2 :: w.drop p.1)[i + t]? =
            (w.take p.1 ++ p.2 :: w.drop p.1)[i + l + t]?))
      have swap (b m : ℕ) :
          (pool.filter (fun p => b ≤ p.1 ∧ p.1 < b + m)).card = count w b m := by
        congr 1
        ext p
        simp only [pool, Finset.mem_filter]
        tauto
      have hjoin := count_join pool b (k * 64) 64
      dsimp only at hjoin
      rw [swap, swap, swap] at hjoin
      rw [hjoin]
      have hfirst := ih b hb (by omega)
      have hlast := one (b + k * 64) (by omega) (by omega)
      omega
  have h := many 62 (a + 64) (by omega) (by omega)
  have hsub : count w (a + 64) (62 * 64) ≤ count w a 4096 := by
    dsimp only [count]
    apply Finset.card_le_card
    intro p hp
    obtain ⟨hm, hlo, hhi, hg⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨hm, by omega, by omega, hg⟩
  change 1024 ≤ count w a 4096
  omega

end OMA.R_extremal_square_free_four_letters_R1_H1_R2_H1_R1
