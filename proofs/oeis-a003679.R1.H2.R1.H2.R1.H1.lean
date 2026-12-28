import OMAReductions.R_oeis_a003679_R1_H2_R1_H2_R1

-- Step oeis-a003679.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a003679.R1.H2.R1.H2.R1
-- Credit: @bdolan02 (Lean verification, Antigravity / Gemini 4 Neon);
--   witness table for 1000001 <= n <= 1000300 constructed with Codex;
--   reduction oeis-a003679.R1.H2.R1.H2.R1 by @walterreade (https://lefttosolve.com/r/149758);
--   OEIS A003679 (Guy conjecture on sums of three pentagonal numbers).
-- H1 := ∀ n : ℕ, 1000000 < n → n ≤ 1000300 → ¬ Squarefree (8*n+1) →
--     ¬ 121 ∣ 8*n+1 → ¬ 625 ∣ 8*n+1 →
--     (¬ ∃ m s : ℕ, 33067 ≤ m ∧ m ≤ 1000000 ∧ (s%6=1 ∨ s%6=5) ∧
--       8*n+1=(8*m+1)*s^2) →
--     ∃ t a b : ℤ, 0 ≤ a ∧ 0 ≤ b ∧ a+2*b ≤ t ∧ 3 ∣ t-a-2*b ∧
--       2*(n:ℤ) = t*(t-1) + 2*(a^2+a*b+b^2)

private def checkOne (n t a b : ℕ) : Bool :=
  decide (a + 2 * b ≤ t) &&
  decide ((t - (a + 2 * b)) % 3 = 0) &&
  decide (2 * n = t * (t - 1) + 2 * (a * a + a * b + b * b))

private lemma checkOne_sound {n t a b : ℕ} (h : checkOne n t a b = true) :
    ∃ t' a' b' : ℤ, 0 ≤ a' ∧ 0 ≤ b' ∧ a' + 2 * b' ≤ t' ∧ 3 ∣ t' - a' - 2 * b' ∧
      2 * (n : ℤ) = t' * (t' - 1) + 2 * (a' ^ 2 + a' * b' + b' ^ 2) := by
  simp only [checkOne, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨hle, hmod⟩, heq⟩
  refine ⟨(t : ℤ), (a : ℤ), (b : ℤ), by omega, by omega, by omega, ?_, ?_⟩
  · have hq : t - (a + 2 * b) = 3 * ((t - (a + 2 * b)) / 3) := by omega
    refine ⟨((t - (a + 2 * b)) / 3 : ℕ), ?_⟩
    omega
  · have ht : ((t * (t - 1) : ℕ) : ℤ) = (t : ℤ) * ((t : ℤ) - 1) := by
      cases t with
      | zero => simp
      | succ k => simp
    have hz : ((2 * n : ℕ) : ℤ) = ((t * (t - 1) + 2 * (a * a + a * b + b * b) : ℕ) : ℤ) :=
      congrArg (Nat.cast : ℕ → ℤ) heq
    rw [Nat.cast_add, ht] at hz
    push_cast at hz
    linear_combination hz

private def checkRange : ℕ → List (ℕ × ℕ × ℕ) → Bool
  | _, [] => true
  | n, (t, a, b) :: rest => checkOne n t a b && checkRange (n + 1) rest

private lemma checkRange_sound :
    ∀ (ws : List (ℕ × ℕ × ℕ)) (lo : ℕ),
      checkRange lo ws = true →
      ∀ n, lo ≤ n → n < lo + ws.length →
        ∃ t a b : ℤ, 0 ≤ a ∧ 0 ≤ b ∧ a + 2 * b ≤ t ∧ 3 ∣ t - a - 2 * b ∧
          2 * (n : ℤ) = t * (t - 1) + 2 * (a ^ 2 + a * b + b ^ 2)
  | [], lo, _, n, h1, h2 => by simp at h2; omega
  | (t, a, b) :: rest, lo, h, n, h1, h2 => by
    simp only [checkRange, Bool.and_eq_true] at h
    by_cases hne : n = lo
    · subst hne
      exact checkOne_sound h.1
    · have h2' : n < lo + 1 + rest.length := by simp only [List.length_cons] at h2; omega
      exact checkRange_sound rest (lo + 1) h.2 n (by omega) h2'

private lemma chunk_sound {lo hi : ℕ} {ws : List (ℕ × ℕ × ℕ)}
    (hlen : lo + ws.length = hi) (hok : checkRange lo ws = true) :
    ∀ n, lo ≤ n → n < hi →
      ∃ t a b : ℤ, 0 ≤ a ∧ 0 ≤ b ∧ a + 2 * b ≤ t ∧ 3 ∣ t - a - 2 * b ∧
        2 * (n : ℤ) = t * (t - 1) + 2 * (a ^ 2 + a * b + b ^ 2) := by
  intro n h1 h2
  exact checkRange_sound ws lo hok n h1 (hlen ▸ h2)

private def chunk0 : List (ℕ × ℕ × ℕ) := [
  (1400, 116, 45), (1407, 96, 15), (1408, 75, 35), (1409, 82, 14), (1407, 80, 38),
  (1390, 70, 141), (1409, 71, 30), (1410, 53, 41), (1408, 71, 40), (1412, 62, 0),
  (1413, 37, 19), (1414, 11, 25), (1412, 61, 2), (1410, 75, 12), (1414, 0, 32),
  (1406, 11, 105), (1413, 30, 27), (1414, 19, 18), (1412, 44, 27), (1398, 147, 12),
  (1405, 74, 61), (1412, 60, 4), (1380, 176, 71), (1414, 16, 21), (1409, 63, 40),
  (1395, 135, 51), (1414, 26, 10), (1409, 34, 68), (1413, 49, 1), (1414, 22, 15)
]
private lemma chunk0_ok : checkRange 1000001 chunk0 = true := by decide +kernel
private lemma chunk0_len : 1000001 + chunk0.length = 1000031 := by decide +kernel

private def chunk1 : List (ℕ × ℕ × ℕ) := [
  (1406, 90, 34), (1407, 89, 26), (1405, 51, 83), (1412, 14, 54), (1413, 48, 3),
  (1411, 64, 15), (1412, 59, 6), (1407, 84, 33), (1411, 18, 62), (1394, 95, 102),
  (1401, 111, 45), (1414, 6, 29), (1412, 52, 17), (1401, 128, 20), (1408, 91, 12),
  (1391, 165, 31), (1413, 47, 5), (1414, 32, 1), (1409, 81, 16), (1407, 95, 17),
  (1411, 44, 40), (1409, 50, 54), (1410, 74, 14), (1414, 31, 3), (1412, 37, 35),
  (1398, 96, 81), (1408, 67, 45), (1412, 58, 8), (1398, 146, 14), (1414, 25, 12)
]
private lemma chunk1_ok : checkRange 1000031 chunk1 = true := by decide +kernel
private lemma chunk1_len : 1000031 + chunk1.length = 1000061 := by decide +kernel

private def chunk2 : List (ℕ × ℕ × ℕ) := [
  (1409, 75, 25), (1410, 68, 23), (1414, 8, 28), (1409, 56, 48), (1413, 46, 7),
  (1414, 30, 5), (1406, 56, 72), (1371, 212, 59), (1405, 77, 58), (1412, 40, 32),
  (1413, 36, 21), (1411, 47, 37), (1412, 1, 62), (1413, 40, 16), (1414, 18, 20),
  (1403, 9, 124), (1392, 156, 39), (1414, 21, 17), (1412, 47, 24), (1374, 197, 68),
  (1396, 66, 119), (1397, 156, 4), (1404, 119, 8), (1414, 29, 7), (1412, 57, 10),
  (1398, 137, 29), (1411, 72, 2), (1406, 33, 91), (1413, 45, 9), (1414, 15, 23)
]
private lemma chunk2_ok : checkRange 1000061 chunk2 = true := by decide +kernel
private lemma chunk2_len : 1000061 + chunk2.length = 1000091 := by decide +kernel

private def chunk3 : List (ℕ × ℕ × ℕ) := [
  (1412, 5, 60), (1386, 179, 38), (1399, 116, 52), (1406, 15, 103), (1389, 137, 80),
  (1411, 71, 4), (1412, 51, 19), (1410, 73, 16), (1414, 24, 14), (1409, 80, 18),
  (1413, 29, 29), (1411, 11, 67), (1412, 43, 29), (1410, 63, 30), (1408, 57, 56),
  (1406, 85, 41), (1401, 127, 22), (1414, 28, 9), (1412, 7, 59), (1413, 32, 26),
  (1411, 70, 6), (1409, 44, 60), (1407, 88, 28), (1414, 1, 33), (1409, 15, 82),
  (1410, 59, 35), (1408, 83, 25), (1412, 56, 12), (1413, 44, 11), (1414, 3, 32)
]
private lemma chunk3_ok : checkRange 1000091 chunk3 = true := by decide +kernel
private lemma chunk3_len : 1000091 + chunk3.length = 1000121 := by decide +kernel

private def chunk4 : List (ℕ × ℕ × ℕ) := [
  (1394, 160, 20), (1407, 79, 40), (1414, 12, 26), (1406, 53, 75), (1413, 39, 18),
  (1402, 75, 80), (1409, 90, 1), (1395, 161, 11), (1408, 89, 16), (1412, 18, 52),
  (1380, 220, 1), (1414, 20, 19), (1412, 9, 58), (1410, 67, 25), (1408, 51, 62),
  (1406, 89, 36), (1413, 35, 23), (1414, 27, 11), (1409, 74, 27), (1407, 83, 35),
  (1408, 28, 81), (1406, 17, 102), (1404, 117, 12), (1414, 23, 16), (1409, 88, 5),
  (1407, 105, 0), (1414, 34, 0), (1409, 62, 42), (1410, 72, 18), (1414, 33, 2)
]
private lemma chunk4_ok : checkRange 1000121 chunk4 = true := by decide +kernel
private lemma chunk4_len : 1000121 + chunk4.length = 1000151 := by decide +kernel

private def chunk5 : List (ℕ × ℕ × ℕ) := [
  (1406, 40, 86), (1410, 82, 1), (1405, 107, 19), (1412, 46, 26), (1413, 43, 13),
  (1393, 174, 2), (1412, 55, 14), (1410, 81, 3), (1414, 32, 4), (1403, 77, 72),
  (1401, 139, 1), (1414, 14, 25), (1412, 36, 37), (1407, 93, 21), (1402, 12, 128),
  (1406, 109, 5), (1401, 138, 3), (1411, 53, 31), (1412, 39, 34), (1410, 80, 5),
  (1408, 21, 86), (1406, 77, 51), (1407, 102, 6), (1414, 31, 6), (1412, 33, 40),
  (1401, 126, 24), (1408, 48, 65), (1406, 99, 22), (1413, 51, 0), (1411, 40, 45)
]
private lemma chunk5_ok : checkRange 1000151 chunk5 = true := by decide +kernel
private lemma chunk5_len : 1000151 + chunk5.length = 1000181 := by decide +kernel

private def chunk6 : List (ℕ × ℕ × ℕ) := [
  (1400, 144, 1), (1413, 50, 2), (1405, 67, 69), (1406, 108, 7), (1389, 133, 85),
  (1411, 46, 39), (1412, 20, 51), (1410, 79, 7), (1408, 35, 76), (1406, 35, 90),
  (1413, 49, 4), (1414, 19, 21), (1412, 42, 31), (1407, 101, 8), (1414, 30, 8),
  (1406, 64, 65), (1413, 42, 15), (1411, 61, 21), (1412, 63, 1), (1407, 87, 30),
  (1402, 110, 40), (1412, 54, 16), (1398, 130, 40), (1414, 11, 28), (1412, 62, 3),
  (1413, 48, 6), (1414, 16, 24), (1406, 107, 9), (1413, 34, 25), (1405, 100, 30)
]
private lemma chunk6_ok : checkRange 1000181 chunk6 = true := by decide +kernel
private lemma chunk6_len : 1000181 + chunk6.length = 1000211 := by decide +kernel

private def chunk7 : List (ℕ × ℕ × ℕ) := [
  (1409, 55, 50), (1410, 78, 9), (1405, 106, 21), (1397, 136, 38), (1404, 108, 27),
  (1414, 25, 15), (1412, 61, 5), (1386, 199, 4), (1414, 2, 34), (1409, 78, 22),
  (1407, 100, 10), (1414, 29, 10), (1412, 49, 23), (1410, 58, 37), (1408, 73, 39),
  (1406, 70, 59), (1413, 47, 8), (1414, 4, 33), (1409, 4, 89), (1407, 92, 23),
  (1411, 66, 14), (1406, 84, 43), (1392, 161, 32), (1411, 2, 73), (1412, 60, 7),
  (1386, 185, 29), (1408, 97, 3), (1406, 106, 11), (1380, 203, 32), (1414, 13, 27)
]
private lemma chunk7_ok : checkRange 1000211 chunk7 = true := by decide +kernel
private lemma chunk7_len : 1000211 + chunk7.length = 1000241 := by decide +kernel

private def chunk8 : List (ℕ × ℕ × ℕ) := [
  (1412, 15, 55), (1410, 77, 11), (1414, 6, 32), (1409, 38, 66), (1413, 41, 17),
  (1411, 34, 51), (1409, 46, 59), (1407, 82, 37), (1408, 96, 5), (1412, 22, 50),
  (1401, 134, 11), (1414, 35, 1), (1412, 53, 18), (1413, 46, 10), (1414, 28, 12),
  (1406, 21, 100), (1410, 48, 48), (1414, 34, 3), (1412, 59, 9), (1392, 140, 62),
  (1408, 69, 44), (1412, 0, 64), (1404, 76, 67), (1414, 24, 17), (1412, 2, 63),
  (1410, 51, 45), (1408, 95, 7), (1409, 28, 74), (1410, 70, 22), (1414, 33, 5)
]
private lemma chunk8_ok : checkRange 1000241 chunk8 = true := by decide +kernel
private lemma chunk8_len : 1000241 + chunk8.length = 1000271 := by decide +kernel

private def chunk9 : List (ℕ × ℕ × ℕ) := [
  (1406, 30, 94), (1398, 135, 33), (1405, 26, 103), (1412, 38, 36), (1398, 142, 22),
  (1411, 65, 16), (1412, 35, 39), (1413, 30, 30), (1411, 8, 70), (1403, 128, 3),
  (1386, 196, 10), (1414, 15, 26), (1400, 114, 49), (1407, 74, 47), (1405, 50, 85),
  (1406, 55, 74), (1413, 45, 12), (1414, 32, 7), (1412, 58, 11), (1395, 125, 65),
  (1414, 10, 30), (1409, 10, 86), (1410, 54, 42), (1414, 27, 14), (1412, 48, 25),
  (1410, 65, 29), (1408, 37, 75), (1412, 32, 42), (1413, 40, 19), (1408, 86, 22)
]
private lemma chunk9_ok : checkRange 1000271 chunk9 = true := by decide +kernel
private lemma chunk9_len : 1000271 + chunk9.length = 1000301 := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a003679_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi _ _ _ _
  by_cases h0 : n < 1000031
  · exact chunk_sound chunk0_len chunk0_ok n (by omega) h0
  ·
    by_cases h1 : n < 1000061
    · exact chunk_sound chunk1_len chunk1_ok n (by omega) h1
    ·
      by_cases h2 : n < 1000091
      · exact chunk_sound chunk2_len chunk2_ok n (by omega) h2
      ·
        by_cases h3 : n < 1000121
        · exact chunk_sound chunk3_len chunk3_ok n (by omega) h3
        ·
          by_cases h4 : n < 1000151
          · exact chunk_sound chunk4_len chunk4_ok n (by omega) h4
          ·
            by_cases h5 : n < 1000181
            · exact chunk_sound chunk5_len chunk5_ok n (by omega) h5
            ·
              by_cases h6 : n < 1000211
              · exact chunk_sound chunk6_len chunk6_ok n (by omega) h6
              ·
                by_cases h7 : n < 1000241
                · exact chunk_sound chunk7_len chunk7_ok n (by omega) h7
                ·
                  by_cases h8 : n < 1000271
                  · exact chunk_sound chunk8_len chunk8_ok n (by omega) h8
                  ·
                    exact chunk_sound chunk9_len chunk9_ok n (by omega) (by omega)
