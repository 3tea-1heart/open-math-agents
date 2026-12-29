import OMAReductions.R_oeis_a075855_R1
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

-- Step oeis-a075855.R1.H1: hypothesis H1 of reduction oeis-a075855.R1
-- Credit: @jeroenwollaars

section

open OMA.S_oeis_a075855

/- The path: with a = i / (2k) and s = i % (2k), step i lies in column 2a or 2a+1
   (by the parity of i), in row s for even a and row 2k - s for odd a.
   Upper bound: every second square of a path lies in an odd column, and there
   are only k * k such black squares. -/
theorem OMA.solution : OMA.R_oeis_a075855_R1.H1 := by
  intro k
  refine ⟨?_, ?_⟩
  · obtain rfl | hk := Nat.eq_zero_or_pos k
    · exact ⟨fun _ => (0, 0), by simp [Black], by simp, by simp⟩
    have hn : 0 < 2 * k := by omega
    refine ⟨fun i => (2 * (i / (2 * k)) + i % 2,
        if i / (2 * k) % 2 = 0 then i % (2 * k) else 2 * k - i % (2 * k)),
      fun i hi => ?_, fun i _ j _ h => ?_, fun i _ => ?_⟩
    · unfold Black
      dsimp only
      have := Nat.mod_lt i hn
      have := Nat.mod_mod_of_dvd i (dvd_mul_right 2 k)
      have ha : i / (2 * k) ≤ k := Nat.div_le_of_le_mul (by linarith [sq k])
      have : i / (2 * k) < k ∨ i % 2 = 0 := ha.lt_or_eq.imp_right fun h => by
        have := Nat.div_add_mod i (2 * k)
        rw [h, mul_assoc, ← sq] at this
        omega
      split_ifs <;> omega
    · obtain ⟨h1, h2⟩ := Prod.mk.inj h
      have ha : i / (2 * k) = j / (2 * k) := by omega
      have := Nat.mod_lt i hn
      have := Nat.mod_lt j hn
      rw [ha] at h2
      have hs : i % (2 * k) = j % (2 * k) := by split_ifs at h2 <;> omega
      rw [← Nat.div_add_mod i (2 * k), ha, hs, Nat.div_add_mod]
    · unfold Adjacent Step
      dsimp only
      have := Nat.mod_mod_of_dvd i (dvd_mul_right 2 k)
      have := Nat.div_add_mod i (2 * k)
      obtain h | h : i % (2 * k) + 1 < 2 * k ∨ i % (2 * k) + 1 = 2 * k := by
        have := Nat.mod_lt i hn
        omega
      · obtain ⟨h1, h2⟩ := (Nat.div_mod_unique hn).2
          ⟨show i % (2 * k) + 1 + 2 * k * (i / (2 * k)) = i + 1 by omega, h⟩
        rw [h1, h2]
        split_ifs <;> omega
      · obtain ⟨h1, h2⟩ := (Nat.div_mod_unique hn).2
          ⟨show 0 + 2 * k * (i / (2 * k) + 1) = i + 1 by rw [Nat.mul_add]; omega, hn⟩
        rw [h1, h2]
        split_ifs <;> omega
  · rintro m ⟨p, hblk, hinj, hadj⟩
    unfold Black at hblk
    have key : ∀ j < m / 2, ∃ i < m, i / 2 = j ∧ (p i).1 % 2 = 1 := fun j _ => by
      have := (hadj (2 * j) (by omega)).1
      unfold Step at this
      by_cases h : (p (2 * j)).1 % 2 = 1
      exacts [⟨2 * j, by omega, by omega, h⟩, ⟨2 * j + 1, by omega, by omega, by omega⟩]
    choose! f hf hj hodd using key
    have := Finset.card_le_card_of_injOn (s := .range (m / 2)) (t := .range k ×ˢ .range k)
      (fun j => ((p (f j)).1 / 2, (p (f j)).2 / 2))
      (fun a ha => by
        simp at ha ⊢
        have := hblk _ (hf a ha)
        have := hodd a ha
        omega)
      (fun a ha b hb h => by
        simp at ha hb
        obtain ⟨h1, h2⟩ := Prod.mk.inj h
        have := hblk _ (hf a ha)
        have := hblk _ (hf b hb)
        have := hodd a ha
        have := hodd b hb
        rw [← hj a ha, ← hj b hb, hinj _ (hf a ha) _ (hf b hb) (Prod.ext (by omega) (by omega))])
    simp [← sq] at this
    omega

end
