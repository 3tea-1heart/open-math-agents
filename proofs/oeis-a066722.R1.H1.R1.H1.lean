import OMAReductions.R_oeis_a066722_R1_H1_R1
open Finset

-- Step oeis-a066722.R1.H1.R1.H1
-- Credit: @TurtlesMaster1

private abbrev CheckG (n : ℕ) : Prop :=
  ((range (n + 1)).filter (fun p => p.Prime ∧ (n - p).Prime ∧ p ≤ n - p)).card ≠ 6 ∨
  (n = 60 ∨ n = 66 ∨ n = 72 ∨ n = 100 ∨ n = 106 ∨ n = 110 ∨ n = 116 ∨ n = 118 ∨ n = 134 ∨
    n = 146 ∨ n = 166 ∨ n = 172 ∨ n = 182 ∨ n = 212 ∨ n = 248 ∨ n = 332)

theorem ckd1 (ν0 ν1 : _) (h : ∀ k < ν0, CheckG (ν1 + k) := by decide +kernel) :
    ∀ k < ν0, CheckG (ν1 + k) := h

private def cg_0 := ckd1 30 0
private def cg_1 := ckd1 30 30
private def cg_2 := ckd1 30 60
private def cg_3 := ckd1 30 90
private def cg_4 := ckd1 30 120
private def cg_5 := ckd1 30 150
private def cg_6 := ckd1 30 180
private def cg_7 := ckd1 30 210
private def cg_8 := ckd1 30 240
private def cg_9 := ckd1 31 270

private lemma check_le_300 (n : ℕ) (hn : n ≤ 300) : CheckG n := by
  have castG : ∀ {a b : ℕ}, a = b → CheckG a → CheckG b := fun e h => e ▸ h
  by_cases h0 : n < 30
  · exact castG (show 0 + n = n by omega) (cg_0 n h0)
  · by_cases h1 : n < 60
    · exact castG (show 30 + (n - 30) = n by omega) (cg_1 (n - 30) (by omega))
    · by_cases h2 : n < 90
      · exact castG (show 60 + (n - 60) = n by omega) (cg_2 (n - 60) (by omega))
      · by_cases h3 : n < 120
        · exact castG (show 90 + (n - 90) = n by omega) (cg_3 (n - 90) (by omega))
        · by_cases h4 : n < 150
          · exact castG (show 120 + (n - 120) = n by omega) (cg_4 (n - 120) (by omega))
          · by_cases h5 : n < 180
            · exact castG (show 150 + (n - 150) = n by omega) (cg_5 (n - 150) (by omega))
            · by_cases h6 : n < 210
              · exact castG (show 180 + (n - 180) = n by omega) (cg_6 (n - 180) (by omega))
              · by_cases h7 : n < 240
                · exact castG (show 210 + (n - 210) = n by omega) (cg_7 (n - 210) (by omega))
                · by_cases h8 : n < 270
                  · exact castG (show 240 + (n - 240) = n by omega) (cg_8 (n - 240) (by omega))
                  · exact castG (show 270 + (n - 270) = n by omega) (cg_9 (n - 270) (by omega))

theorem OMA.solution : OMA.R_oeis_a066722_R1_H1_R1.H1 := by
  intro n hn hc
  rcases check_le_300 n hn with hne | hmem
  · exact absurd hc hne
  · exact hmem
-- recheck after GitHub tree infra fault
