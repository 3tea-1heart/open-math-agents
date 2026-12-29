import OMAReductions.R_oeis_a210471_R1_H2_R1_H2_R1

-- Step oeis-a210471.R1.H2.R1.H2.R1.H1: for each odd m in [10, 310] the orbit of 5 m + 6 under
-- u ↦ u / 2 (u even), 3 u + (4 m + 3) (u odd) enters a cycle after a steps with period p (found offline);
-- the first a + p iterates are bounded by B, checked in one pass by the kernel, so the whole orbit is.

private def allLe (f : ℕ → ℕ) (B : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | n + 1, x => decide (x ≤ B) && allLe f B n (f x)

private theorem allLe_spec (f : ℕ → ℕ) (B : ℕ) :
    ∀ n x, allLe f B n x = true → ∀ i < n, f^[i] x ≤ B
  | 0, _, _, i, hi => absurd hi (Nat.not_lt_zero _)
  | n + 1, x, h, i, hi => by
    simp only [allLe, Bool.and_eq_true, decide_eq_true_eq] at h
    cases i with
    | zero => simpa using h.1
    | succ i =>
      rw [Function.iterate_succ_apply]
      exact allLe_spec f B n (f x) h.2 i (by omega)

private theorem bounded_of_cycle (f : ℕ → ℕ) (x a p B : ℕ) (hp : 0 < p)
    (hcyc : f^[a + p] x = f^[a] x) (hB : ∀ i < a + p, f^[i] x ≤ B) : ∀ k, f^[k] x ≤ B := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    by_cases hk : k < a + p
    · exact hB k hk
    · have h1 : f^[k] x = f^[k - p] x := by
        have e : k = (k - (a + p)) + (a + p) := by omega
        have e2 : k - p = (k - (a + p)) + a := by omega
        rw [e2, Function.iterate_add_apply, ← hcyc, ← Function.iterate_add_apply, ← e]
      rw [h1]
      exact ih (k - p) (by omega)

set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_oeis_a210471_R1_H2_R1_H2_R1.H1 := by
  intro m h1 h2 h3 _ _
  obtain ⟨s, rfl⟩ : ∃ s, m = 2 * s + 1 := ⟨m / 2, by omega⟩
  have hs1 : 5 ≤ s := by omega
  have hs2 : s ≤ 154 := by omega
  interval_cases s
  · exact ⟨1976, fun k _ => bounded_of_cycle _ _ 0 44 1976 (by norm_num) (by decide +kernel) (allLe_spec _ 1976 _ _ (by decide +kernel)) k⟩
  · exact ⟨268, fun k _ => bounded_of_cycle _ _ 0 16 268 (by norm_num) (by decide +kernel) (allLe_spec _ 268 _ _ (by decide +kernel)) k⟩
  · exact ⟨1656, fun k _ => bounded_of_cycle _ _ 26 6 1656 (by norm_num) (by decide +kernel) (allLe_spec _ 1656 _ _ (by decide +kernel)) k⟩
  · exact ⟨7976, fun k _ => bounded_of_cycle _ _ 81 15 7976 (by norm_num) (by decide +kernel) (allLe_spec _ 7976 _ _ (by decide +kernel)) k⟩
  · exact ⟨1840, fun k _ => bounded_of_cycle _ _ 0 64 1840 (by norm_num) (by decide +kernel) (allLe_spec _ 1840 _ _ (by decide +kernel)) k⟩
  · exact ⟨4200, fun k _ => bounded_of_cycle _ _ 50 26 4200 (by norm_num) (by decide +kernel) (allLe_spec _ 4200 _ _ (by decide +kernel)) k⟩
  · exact ⟨9152, fun k _ => bounded_of_cycle _ _ 0 108 9152 (by norm_num) (by decide +kernel) (allLe_spec _ 9152 _ _ (by decide +kernel)) k⟩
  · exact ⟨1180, fun k _ => bounded_of_cycle _ _ 0 67 1180 (by norm_num) (by decide +kernel) (allLe_spec _ 1180 _ _ (by decide +kernel)) k⟩
  · exact ⟨912, fun k _ => bounded_of_cycle _ _ 0 9 912 (by norm_num) (by decide +kernel) (allLe_spec _ 912 _ _ (by decide +kernel)) k⟩
  · exact ⟨19688, fun k _ => bounded_of_cycle _ _ 0 117 19688 (by norm_num) (by decide +kernel) (allLe_spec _ 19688 _ _ (by decide +kernel)) k⟩
  · exact ⟨4120, fun k _ => bounded_of_cycle _ _ 0 55 4120 (by norm_num) (by decide +kernel) (allLe_spec _ 4120 _ _ (by decide +kernel)) k⟩
  · exact ⟨4104, fun k _ => bounded_of_cycle _ _ 12 8 4104 (by norm_num) (by decide +kernel) (allLe_spec _ 4104 _ _ (by decide +kernel)) k⟩
  · exact ⟨132896, fun k _ => bounded_of_cycle _ _ 6 220 132896 (by norm_num) (by decide +kernel) (allLe_spec _ 132896 _ _ (by decide +kernel)) k⟩
  · exact ⟨11416, fun k _ => bounded_of_cycle _ _ 33 112 11416 (by norm_num) (by decide +kernel) (allLe_spec _ 11416 _ _ (by decide +kernel)) k⟩
  · exact ⟨6972, fun k _ => bounded_of_cycle _ _ 42 46 6972 (by norm_num) (by decide +kernel) (allLe_spec _ 6972 _ _ (by decide +kernel)) k⟩
  · exact ⟨9872, fun k _ => bounded_of_cycle _ _ 75 26 9872 (by norm_num) (by decide +kernel) (allLe_spec _ 9872 _ _ (by decide +kernel)) k⟩
  · exact ⟨1432, fun k _ => bounded_of_cycle _ _ 0 12 1432 (by norm_num) (by decide +kernel) (allLe_spec _ 1432 _ _ (by decide +kernel)) k⟩
  · exact ⟨4008, fun k _ => bounded_of_cycle _ _ 50 7 4008 (by norm_num) (by decide +kernel) (allLe_spec _ 4008 _ _ (by decide +kernel)) k⟩
  · exact ⟨217832, fun k _ => bounded_of_cycle _ _ 46 65 217832 (by norm_num) (by decide +kernel) (allLe_spec _ 217832 _ _ (by decide +kernel)) k⟩
  · exact ⟨952, fun k _ => bounded_of_cycle _ _ 3 21 952 (by norm_num) (by decide +kernel) (allLe_spec _ 952 _ _ (by decide +kernel)) k⟩
  · exact ⟨44784, fun k _ => bounded_of_cycle _ _ 1 69 44784 (by norm_num) (by decide +kernel) (allLe_spec _ 44784 _ _ (by decide +kernel)) k⟩
  · exact ⟨9776, fun k _ => bounded_of_cycle _ _ 0 56 9776 (by norm_num) (by decide +kernel) (allLe_spec _ 9776 _ _ (by decide +kernel)) k⟩
  · exact ⟨9328, fun k _ => bounded_of_cycle _ _ 0 71 9328 (by norm_num) (by decide +kernel) (allLe_spec _ 9328 _ _ (by decide +kernel)) k⟩
  · exact ⟨4236, fun k _ => bounded_of_cycle _ _ 3 54 4236 (by norm_num) (by decide +kernel) (allLe_spec _ 4236 _ _ (by decide +kernel)) k⟩
  · exact ⟨22472, fun k _ => bounded_of_cycle _ _ 0 84 22472 (by norm_num) (by decide +kernel) (allLe_spec _ 22472 _ _ (by decide +kernel)) k⟩
  · exact ⟨15436, fun k _ => bounded_of_cycle _ _ 0 108 15436 (by norm_num) (by decide +kernel) (allLe_spec _ 15436 _ _ (by decide +kernel)) k⟩
  · exact ⟨33996, fun k _ => bounded_of_cycle _ _ 0 156 33996 (by norm_num) (by decide +kernel) (allLe_spec _ 33996 _ _ (by decide +kernel)) k⟩
  · exact ⟨7196, fun k _ => bounded_of_cycle _ _ 3 61 7196 (by norm_num) (by decide +kernel) (allLe_spec _ 7196 _ _ (by decide +kernel)) k⟩
  · exact ⟨65068, fun k _ => bounded_of_cycle _ _ 357 65 65068 (by norm_num) (by decide +kernel) (allLe_spec _ 65068 _ _ (by decide +kernel)) k⟩
  · exact ⟨3816, fun k _ => bounded_of_cycle _ _ 24 35 3816 (by norm_num) (by decide +kernel) (allLe_spec _ 3816 _ _ (by decide +kernel)) k⟩
  · exact ⟨99884, fun k _ => bounded_of_cycle _ _ 136 39 99884 (by norm_num) (by decide +kernel) (allLe_spec _ 99884 _ _ (by decide +kernel)) k⟩
  · exact ⟨30028, fun k _ => bounded_of_cycle _ _ 22 32 30028 (by norm_num) (by decide +kernel) (allLe_spec _ 30028 _ _ (by decide +kernel)) k⟩
  · exact ⟨38760, fun k _ => bounded_of_cycle _ _ 74 20 38760 (by norm_num) (by decide +kernel) (allLe_spec _ 38760 _ _ (by decide +kernel)) k⟩
  · exact ⟨299888, fun k _ => bounded_of_cycle _ _ 207 93 299888 (by norm_num) (by decide +kernel) (allLe_spec _ 299888 _ _ (by decide +kernel)) k⟩
  · exact ⟨42940, fun k _ => bounded_of_cycle _ _ 39 156 42940 (by norm_num) (by decide +kernel) (allLe_spec _ 42940 _ _ (by decide +kernel)) k⟩
  · exact ⟨34284, fun k _ => bounded_of_cycle _ _ 0 82 34284 (by norm_num) (by decide +kernel) (allLe_spec _ 34284 _ _ (by decide +kernel)) k⟩
  · exact ⟨4136, fun k _ => bounded_of_cycle _ _ 0 60 4136 (by norm_num) (by decide +kernel) (allLe_spec _ 4136 _ _ (by decide +kernel)) k⟩
  · exact ⟨30400, fun k _ => bounded_of_cycle _ _ 12 60 30400 (by norm_num) (by decide +kernel) (allLe_spec _ 30400 _ _ (by decide +kernel)) k⟩
  · exact ⟨9504, fun k _ => bounded_of_cycle _ _ 28 5 9504 (by norm_num) (by decide +kernel) (allLe_spec _ 9504 _ _ (by decide +kernel)) k⟩
  · exact ⟨121052, fun k _ => bounded_of_cycle _ _ 163 23 121052 (by norm_num) (by decide +kernel) (allLe_spec _ 121052 _ _ (by decide +kernel)) k⟩
  · exact ⟨7852, fun k _ => bounded_of_cycle _ _ 5 197 7852 (by norm_num) (by decide +kernel) (allLe_spec _ 7852 _ _ (by decide +kernel)) k⟩
  · exact ⟨11724, fun k _ => bounded_of_cycle _ _ 4 52 11724 (by norm_num) (by decide +kernel) (allLe_spec _ 11724 _ _ (by decide +kernel)) k⟩
  · exact ⟨73592, fun k _ => bounded_of_cycle _ _ 170 124 73592 (by norm_num) (by decide +kernel) (allLe_spec _ 73592 _ _ (by decide +kernel)) k⟩
  · exact ⟨15832, fun k _ => bounded_of_cycle _ _ 13 97 15832 (by norm_num) (by decide +kernel) (allLe_spec _ 15832 _ _ (by decide +kernel)) k⟩
  · exact ⟨5520, fun k _ => bounded_of_cycle _ _ 20 54 5520 (by norm_num) (by decide +kernel) (allLe_spec _ 5520 _ _ (by decide +kernel)) k⟩
  · exact ⟨3560, fun k _ => bounded_of_cycle _ _ 0 63 3560 (by norm_num) (by decide +kernel) (allLe_spec _ 3560 _ _ (by decide +kernel)) k⟩
  · exact ⟨16396, fun k _ => bounded_of_cycle _ _ 7 208 16396 (by norm_num) (by decide +kernel) (allLe_spec _ 16396 _ _ (by decide +kernel)) k⟩
  · exact ⟨17784, fun k _ => bounded_of_cycle _ _ 10 44 17784 (by norm_num) (by decide +kernel) (allLe_spec _ 17784 _ _ (by decide +kernel)) k⟩
  · exact ⟨132968, fun k _ => bounded_of_cycle _ _ 38 51 132968 (by norm_num) (by decide +kernel) (allLe_spec _ 132968 _ _ (by decide +kernel)) k⟩
  · exact ⟨2092, fun k _ => bounded_of_cycle _ _ 0 19 2092 (by norm_num) (by decide +kernel) (allLe_spec _ 2092 _ _ (by decide +kernel)) k⟩
  · exact ⟨353400, fun k _ => bounded_of_cycle _ _ 9 92 353400 (by norm_num) (by decide +kernel) (allLe_spec _ 353400 _ _ (by decide +kernel)) k⟩
  · exact ⟨16208, fun k _ => bounded_of_cycle _ _ 23 72 16208 (by norm_num) (by decide +kernel) (allLe_spec _ 16208 _ _ (by decide +kernel)) k⟩
  · exact ⟨76348, fun k _ => bounded_of_cycle _ _ 45 210 76348 (by norm_num) (by decide +kernel) (allLe_spec _ 76348 _ _ (by decide +kernel)) k⟩
  · exact ⟨8698944, fun k _ => bounded_of_cycle _ _ 178 40 8698944 (by norm_num) (by decide +kernel) (allLe_spec _ 8698944 _ _ (by decide +kernel)) k⟩
  · exact ⟨20912, fun k _ => bounded_of_cycle _ _ 8 157 20912 (by norm_num) (by decide +kernel) (allLe_spec _ 20912 _ _ (by decide +kernel)) k⟩
  · exact ⟨41632, fun k _ => bounded_of_cycle _ _ 134 134 41632 (by norm_num) (by decide +kernel) (allLe_spec _ 41632 _ _ (by decide +kernel)) k⟩
  · exact ⟨4032, fun k _ => bounded_of_cycle _ _ 5 8 4032 (by norm_num) (by decide +kernel) (allLe_spec _ 4032 _ _ (by decide +kernel)) k⟩
  · exact ⟨7436, fun k _ => bounded_of_cycle _ _ 39 11 7436 (by norm_num) (by decide +kernel) (allLe_spec _ 7436 _ _ (by decide +kernel)) k⟩
  · exact ⟨47308, fun k _ => bounded_of_cycle _ _ 15 108 47308 (by norm_num) (by decide +kernel) (allLe_spec _ 47308 _ _ (by decide +kernel)) k⟩
  · exact ⟨6252, fun k _ => bounded_of_cycle _ _ 0 48 6252 (by norm_num) (by decide +kernel) (allLe_spec _ 6252 _ _ (by decide +kernel)) k⟩
  · exact ⟨141344, fun k _ => bounded_of_cycle _ _ 0 155 141344 (by norm_num) (by decide +kernel) (allLe_spec _ 141344 _ _ (by decide +kernel)) k⟩
  · exact ⟨522352, fun k _ => bounded_of_cycle _ _ 62 320 522352 (by norm_num) (by decide +kernel) (allLe_spec _ 522352 _ _ (by decide +kernel)) k⟩
  · exact ⟨20784, fun k _ => bounded_of_cycle _ _ 7 30 20784 (by norm_num) (by decide +kernel) (allLe_spec _ 20784 _ _ (by decide +kernel)) k⟩
  · exact ⟨37292, fun k _ => bounded_of_cycle _ _ 147 64 37292 (by norm_num) (by decide +kernel) (allLe_spec _ 37292 _ _ (by decide +kernel)) k⟩
  · exact ⟨6496, fun k _ => bounded_of_cycle _ _ 0 84 6496 (by norm_num) (by decide +kernel) (allLe_spec _ 6496 _ _ (by decide +kernel)) k⟩
  · exact ⟨3240, fun k _ => bounded_of_cycle _ _ 10 6 3240 (by norm_num) (by decide +kernel) (allLe_spec _ 3240 _ _ (by decide +kernel)) k⟩
  · exact ⟨38216, fun k _ => bounded_of_cycle _ _ 10 132 38216 (by norm_num) (by decide +kernel) (allLe_spec _ 38216 _ _ (by decide +kernel)) k⟩
  · exact ⟨20704, fun k _ => bounded_of_cycle _ _ 56 108 20704 (by norm_num) (by decide +kernel) (allLe_spec _ 20704 _ _ (by decide +kernel)) k⟩
  · exact ⟨38184, fun k _ => bounded_of_cycle _ _ 0 210 38184 (by norm_num) (by decide +kernel) (allLe_spec _ 38184 _ _ (by decide +kernel)) k⟩
  · exact ⟨193688, fun k _ => bounded_of_cycle _ _ 150 55 193688 (by norm_num) (by decide +kernel) (allLe_spec _ 193688 _ _ (by decide +kernel)) k⟩
  · exact ⟨10540, fun k _ => bounded_of_cycle _ _ 20 39 10540 (by norm_num) (by decide +kernel) (allLe_spec _ 10540 _ _ (by decide +kernel)) k⟩
  · exact ⟨15456, fun k _ => bounded_of_cycle _ _ 42 120 15456 (by norm_num) (by decide +kernel) (allLe_spec _ 15456 _ _ (by decide +kernel)) k⟩
  · exact ⟨38120, fun k _ => bounded_of_cycle _ _ 81 114 38120 (by norm_num) (by decide +kernel) (allLe_spec _ 38120 _ _ (by decide +kernel)) k⟩
  · exact ⟨251116, fun k _ => bounded_of_cycle _ _ 169 153 251116 (by norm_num) (by decide +kernel) (allLe_spec _ 251116 _ _ (by decide +kernel)) k⟩
  · exact ⟨133020, fun k _ => bounded_of_cycle _ _ 98 15 133020 (by norm_num) (by decide +kernel) (allLe_spec _ 133020 _ _ (by decide +kernel)) k⟩
  · exact ⟨385832, fun k _ => bounded_of_cycle _ _ 57 265 385832 (by norm_num) (by decide +kernel) (allLe_spec _ 385832 _ _ (by decide +kernel)) k⟩
  · exact ⟨75532, fun k _ => bounded_of_cycle _ _ 90 296 75532 (by norm_num) (by decide +kernel) (allLe_spec _ 75532 _ _ (by decide +kernel)) k⟩
  · exact ⟨67416, fun k _ => bounded_of_cycle _ _ 244 28 67416 (by norm_num) (by decide +kernel) (allLe_spec _ 67416 _ _ (by decide +kernel)) k⟩
  · exact ⟨117728, fun k _ => bounded_of_cycle _ _ 16 190 117728 (by norm_num) (by decide +kernel) (allLe_spec _ 117728 _ _ (by decide +kernel)) k⟩
  · exact ⟨25264, fun k _ => bounded_of_cycle _ _ 98 144 25264 (by norm_num) (by decide +kernel) (allLe_spec _ 25264 _ _ (by decide +kernel)) k⟩
  · exact ⟨5592, fun k _ => bounded_of_cycle _ _ 5 11 5592 (by norm_num) (by decide +kernel) (allLe_spec _ 5592 _ _ (by decide +kernel)) k⟩
  · exact ⟨95756, fun k _ => bounded_of_cycle _ _ 61 192 95756 (by norm_num) (by decide +kernel) (allLe_spec _ 95756 _ _ (by decide +kernel)) k⟩
  · exact ⟨352888, fun k _ => bounded_of_cycle _ _ 541 54 352888 (by norm_num) (by decide +kernel) (allLe_spec _ 352888 _ _ (by decide +kernel)) k⟩
  · exact ⟨16560, fun k _ => bounded_of_cycle _ _ 15 64 16560 (by norm_num) (by decide +kernel) (allLe_spec _ 16560 _ _ (by decide +kernel)) k⟩
  · exact ⟨484076, fun k _ => bounded_of_cycle _ _ 0 227 484076 (by norm_num) (by decide +kernel) (allLe_spec _ 484076 _ _ (by decide +kernel)) k⟩
  · exact ⟨14584, fun k _ => bounded_of_cycle _ _ 49 66 14584 (by norm_num) (by decide +kernel) (allLe_spec _ 14584 _ _ (by decide +kernel)) k⟩
  · exact ⟨50856, fun k _ => bounded_of_cycle _ _ 8 60 50856 (by norm_num) (by decide +kernel) (allLe_spec _ 50856 _ _ (by decide +kernel)) k⟩
  · exact ⟨240704, fun k _ => bounded_of_cycle _ _ 97 102 240704 (by norm_num) (by decide +kernel) (allLe_spec _ 240704 _ _ (by decide +kernel)) k⟩
  · exact ⟨67024, fun k _ => bounded_of_cycle _ _ 5 429 67024 (by norm_num) (by decide +kernel) (allLe_spec _ 67024 _ _ (by decide +kernel)) k⟩
  · exact ⟨1058880, fun k _ => bounded_of_cycle _ _ 24 251 1058880 (by norm_num) (by decide +kernel) (allLe_spec _ 1058880 _ _ (by decide +kernel)) k⟩
  · exact ⟨52412, fun k _ => bounded_of_cycle _ _ 72 103 52412 (by norm_num) (by decide +kernel) (allLe_spec _ 52412 _ _ (by decide +kernel)) k⟩
  · exact ⟨513448, fun k _ => bounded_of_cycle _ _ 396 100 513448 (by norm_num) (by decide +kernel) (allLe_spec _ 513448 _ _ (by decide +kernel)) k⟩
  · exact ⟨37800, fun k _ => bounded_of_cycle _ _ 58 26 37800 (by norm_num) (by decide +kernel) (allLe_spec _ 37800 _ _ (by decide +kernel)) k⟩
  · exact ⟨51500, fun k _ => bounded_of_cycle _ _ 15 195 51500 (by norm_num) (by decide +kernel) (allLe_spec _ 51500 _ _ (by decide +kernel)) k⟩
  · exact ⟨28048, fun k _ => bounded_of_cycle _ _ 0 105 28048 (by norm_num) (by decide +kernel) (allLe_spec _ 28048 _ _ (by decide +kernel)) k⟩
  · exact ⟨10536, fun k _ => bounded_of_cycle _ _ 26 14 10536 (by norm_num) (by decide +kernel) (allLe_spec _ 10536 _ _ (by decide +kernel)) k⟩
  · exact ⟨298232, fun k _ => bounded_of_cycle _ _ 5 168 298232 (by norm_num) (by decide +kernel) (allLe_spec _ 298232 _ _ (by decide +kernel)) k⟩
  · exact ⟨18604, fun k _ => bounded_of_cycle _ _ 0 148 18604 (by norm_num) (by decide +kernel) (allLe_spec _ 18604 _ _ (by decide +kernel)) k⟩
  · exact ⟨71832, fun k _ => bounded_of_cycle _ _ 35 183 71832 (by norm_num) (by decide +kernel) (allLe_spec _ 71832 _ _ (by decide +kernel)) k⟩
  · exact ⟨259088, fun k _ => bounded_of_cycle _ _ 238 44 259088 (by norm_num) (by decide +kernel) (allLe_spec _ 259088 _ _ (by decide +kernel)) k⟩
  · exact ⟨31840, fun k _ => bounded_of_cycle _ _ 64 222 31840 (by norm_num) (by decide +kernel) (allLe_spec _ 31840 _ _ (by decide +kernel)) k⟩
  · exact ⟨82368, fun k _ => bounded_of_cycle _ _ 0 108 82368 (by norm_num) (by decide +kernel) (allLe_spec _ 82368 _ _ (by decide +kernel)) k⟩
  · exact ⟨125120, fun k _ => bounded_of_cycle _ _ 127 117 125120 (by norm_num) (by decide +kernel) (allLe_spec _ 125120 _ _ (by decide +kernel)) k⟩
  · exact ⟨45400, fun k _ => bounded_of_cycle _ _ 139 318 45400 (by norm_num) (by decide +kernel) (allLe_spec _ 45400 _ _ (by decide +kernel)) k⟩
  · exact ⟨10608, fun k _ => bounded_of_cycle _ _ 16 58 10608 (by norm_num) (by decide +kernel) (allLe_spec _ 10608 _ _ (by decide +kernel)) k⟩
  · exact ⟨60920, fun k _ => bounded_of_cycle _ _ 4 153 60920 (by norm_num) (by decide +kernel) (allLe_spec _ 60920 _ _ (by decide +kernel)) k⟩
  · exact ⟨45244, fun k _ => bounded_of_cycle _ _ 71 128 45244 (by norm_num) (by decide +kernel) (allLe_spec _ 45244 _ _ (by decide +kernel)) k⟩
  · exact ⟨20064, fun k _ => bounded_of_cycle _ _ 3 42 20064 (by norm_num) (by decide +kernel) (allLe_spec _ 20064 _ _ (by decide +kernel)) k⟩
  · exact ⟨370616, fun k _ => bounded_of_cycle _ _ 213 92 370616 (by norm_num) (by decide +kernel) (allLe_spec _ 370616 _ _ (by decide +kernel)) k⟩
  · exact ⟨64960, fun k _ => bounded_of_cycle _ _ 102 102 64960 (by norm_num) (by decide +kernel) (allLe_spec _ 64960 _ _ (by decide +kernel)) k⟩
  · exact ⟨12240, fun k _ => bounded_of_cycle _ _ 7 29 12240 (by norm_num) (by decide +kernel) (allLe_spec _ 12240 _ _ (by decide +kernel)) k⟩
  · exact ⟨37496, fun k _ => bounded_of_cycle _ _ 20 240 37496 (by norm_num) (by decide +kernel) (allLe_spec _ 37496 _ _ (by decide +kernel)) k⟩
  · exact ⟨7672, fun k _ => bounded_of_cycle _ _ 5 14 7672 (by norm_num) (by decide +kernel) (allLe_spec _ 7672 _ _ (by decide +kernel)) k⟩
  · exact ⟨301848, fun k _ => bounded_of_cycle _ _ 19 100 301848 (by norm_num) (by decide +kernel) (allLe_spec _ 301848 _ _ (by decide +kernel)) k⟩
  · exact ⟨63692, fun k _ => bounded_of_cycle _ _ 28 390 63692 (by norm_num) (by decide +kernel) (allLe_spec _ 63692 _ _ (by decide +kernel)) k⟩
  · exact ⟨9136, fun k _ => bounded_of_cycle _ _ 0 74 9136 (by norm_num) (by decide +kernel) (allLe_spec _ 9136 _ _ (by decide +kernel)) k⟩
  · exact ⟨12144, fun k _ => bounded_of_cycle _ _ 28 36 12144 (by norm_num) (by decide +kernel) (allLe_spec _ 12144 _ _ (by decide +kernel)) k⟩
  · exact ⟨26384, fun k _ => bounded_of_cycle _ _ 19 95 26384 (by norm_num) (by decide +kernel) (allLe_spec _ 26384 _ _ (by decide +kernel)) k⟩
  · exact ⟨152224, fun k _ => bounded_of_cycle _ _ 0 390 152224 (by norm_num) (by decide +kernel) (allLe_spec _ 152224 _ _ (by decide +kernel)) k⟩
  · exact ⟨124848, fun k _ => bounded_of_cycle _ _ 46 9 124848 (by norm_num) (by decide +kernel) (allLe_spec _ 124848 _ _ (by decide +kernel)) k⟩
  · exact ⟨8192, fun k _ => bounded_of_cycle _ _ 0 20 8192 (by norm_num) (by decide +kernel) (allLe_spec _ 8192 _ _ (by decide +kernel)) k⟩
  · exact ⟨302044, fun k _ => bounded_of_cycle _ _ 0 180 302044 (by norm_num) (by decide +kernel) (allLe_spec _ 302044 _ _ (by decide +kernel)) k⟩
  · exact ⟨133116, fun k _ => bounded_of_cycle _ _ 128 80 133116 (by norm_num) (by decide +kernel) (allLe_spec _ 133116 _ _ (by decide +kernel)) k⟩
  · exact ⟨2116520, fun k _ => bounded_of_cycle _ _ 9 435 2116520 (by norm_num) (by decide +kernel) (allLe_spec _ 2116520 _ _ (by decide +kernel)) k⟩
  · exact ⟨133120, fun k _ => bounded_of_cycle _ _ 542 209 133120 (by norm_num) (by decide +kernel) (allLe_spec _ 133120 _ _ (by decide +kernel)) k⟩
  · exact ⟨44076, fun k _ => bounded_of_cycle _ _ 26 87 44076 (by norm_num) (by decide +kernel) (allLe_spec _ 44076 _ _ (by decide +kernel)) k⟩
  · exact ⟨98492, fun k _ => bounded_of_cycle _ _ 19 124 98492 (by norm_num) (by decide +kernel) (allLe_spec _ 98492 _ _ (by decide +kernel)) k⟩
  · exact ⟨558232, fun k _ => bounded_of_cycle _ _ 104 226 558232 (by norm_num) (by decide +kernel) (allLe_spec _ 558232 _ _ (by decide +kernel)) k⟩
  · exact ⟨177192, fun k _ => bounded_of_cycle _ _ 15 117 177192 (by norm_num) (by decide +kernel) (allLe_spec _ 177192 _ _ (by decide +kernel)) k⟩
  · exact ⟨302240, fun k _ => bounded_of_cycle _ _ 16 644 302240 (by norm_num) (by decide +kernel) (allLe_spec _ 302240 _ _ (by decide +kernel)) k⟩
  · exact ⟨264352, fun k _ => bounded_of_cycle _ _ 57 423 264352 (by norm_num) (by decide +kernel) (allLe_spec _ 264352 _ _ (by decide +kernel)) k⟩
  · exact ⟨146256, fun k _ => bounded_of_cycle _ _ 0 152 146256 (by norm_num) (by decide +kernel) (allLe_spec _ 146256 _ _ (by decide +kernel)) k⟩
  · exact ⟨177128, fun k _ => bounded_of_cycle _ _ 154 158 177128 (by norm_num) (by decide +kernel) (allLe_spec _ 177128 _ _ (by decide +kernel)) k⟩
  · exact ⟨93772, fun k _ => bounded_of_cycle _ _ 345 100 93772 (by norm_num) (by decide +kernel) (allLe_spec _ 93772 _ _ (by decide +kernel)) k⟩
  · exact ⟨28056, fun k _ => bounded_of_cycle _ _ 16 127 28056 (by norm_num) (by decide +kernel) (allLe_spec _ 28056 _ _ (by decide +kernel)) k⟩
  · exact ⟨200840, fun k _ => bounded_of_cycle _ _ 0 108 200840 (by norm_num) (by decide +kernel) (allLe_spec _ 200840 _ _ (by decide +kernel)) k⟩
  · exact ⟨1401784, fun k _ => bounded_of_cycle _ _ 60 732 1401784 (by norm_num) (by decide +kernel) (allLe_spec _ 1401784 _ _ (by decide +kernel)) k⟩
  · exact ⟨66240, fun k _ => bounded_of_cycle _ _ 45 55 66240 (by norm_num) (by decide +kernel) (allLe_spec _ 66240 _ _ (by decide +kernel)) k⟩
  · exact ⟨824384, fun k _ => bounded_of_cycle _ _ 350 160 824384 (by norm_num) (by decide +kernel) (allLe_spec _ 824384 _ _ (by decide +kernel)) k⟩
  · exact ⟨212008, fun k _ => bounded_of_cycle _ _ 3 270 212008 (by norm_num) (by decide +kernel) (allLe_spec _ 212008 _ _ (by decide +kernel)) k⟩
  · exact ⟨247848, fun k _ => bounded_of_cycle _ _ 66 136 247848 (by norm_num) (by decide +kernel) (allLe_spec _ 247848 _ _ (by decide +kernel)) k⟩
  · exact ⟨229472, fun k _ => bounded_of_cycle _ _ 187 28 229472 (by norm_num) (by decide +kernel) (allLe_spec _ 229472 _ _ (by decide +kernel)) k⟩
  · exact ⟨17560, fun k _ => bounded_of_cycle _ _ 0 66 17560 (by norm_num) (by decide +kernel) (allLe_spec _ 17560 _ _ (by decide +kernel)) k⟩
  · exact ⟨200928, fun k _ => bounded_of_cycle _ _ 14 158 200928 (by norm_num) (by decide +kernel) (allLe_spec _ 200928 _ _ (by decide +kernel)) k⟩
  · exact ⟨128768, fun k _ => bounded_of_cycle _ _ 55 284 128768 (by norm_num) (by decide +kernel) (allLe_spec _ 128768 _ _ (by decide +kernel)) k⟩
  · exact ⟨68524, fun k _ => bounded_of_cycle _ _ 69 181 68524 (by norm_num) (by decide +kernel) (allLe_spec _ 68524 _ _ (by decide +kernel)) k⟩
  · exact ⟨36936, fun k _ => bounded_of_cycle _ _ 14 8 36936 (by norm_num) (by decide +kernel) (allLe_spec _ 36936 _ _ (by decide +kernel)) k⟩
  · exact ⟨41888, fun k _ => bounded_of_cycle _ _ 30 61 41888 (by norm_num) (by decide +kernel) (allLe_spec _ 41888 _ _ (by decide +kernel)) k⟩
  · exact ⟨133168, fun k _ => bounded_of_cycle _ _ 0 565 133168 (by norm_num) (by decide +kernel) (allLe_spec _ 133168 _ _ (by decide +kernel)) k⟩
  · exact ⟨684240, fun k _ => bounded_of_cycle _ _ 257 126 684240 (by norm_num) (by decide +kernel) (allLe_spec _ 684240 _ _ (by decide +kernel)) k⟩
