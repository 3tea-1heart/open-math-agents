import OMAReductions.R_oeis_a210471_R1_H1_R1_H1_R1

-- Step oeis-a210471.R1.H1.R1.H1.R1.H1: for each even m in (250, 550] the orbit of m + 1 under
-- u ↦ u / 2 (u even), 3 u + (4 m + 1) (u odd) enters a cycle after a steps with period p (found offline);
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
theorem OMA.solution : OMA.R_oeis_a210471_R1_H1_R1_H1_R1.H1 := by
  intro m h1 h2 h3 _
  obtain ⟨s, rfl⟩ : ∃ s, m = 2 * s := ⟨m / 2, by omega⟩
  have hs1 : 126 ≤ s := by omega
  have hs2 : s ≤ 275 := by omega
  interval_cases s
  · exact ⟨26008, fun k _ => bounded_of_cycle _ _ 0 130 26008 (by norm_num) (by decide +kernel) (allLe_spec _ 26008 _ _ (by decide +kernel)) k⟩
  · exact ⟨38304, fun k _ => bounded_of_cycle _ _ 69 41 38304 (by norm_num) (by decide +kernel) (allLe_spec _ 38304 _ _ (by decide +kernel)) k⟩
  · exact ⟨37424, fun k _ => bounded_of_cycle _ _ 21 240 37424 (by norm_num) (by decide +kernel) (allLe_spec _ 37424 _ _ (by decide +kernel)) k⟩
  · exact ⟨1673860, fun k _ => bounded_of_cycle _ _ 54 567 1673860 (by norm_num) (by decide +kernel) (allLe_spec _ 1673860 _ _ (by decide +kernel)) k⟩
  · exact ⟨352212, fun k _ => bounded_of_cycle _ _ 164 92 352212 (by norm_num) (by decide +kernel) (allLe_spec _ 352212 _ _ (by decide +kernel)) k⟩
  · exact ⟨55844, fun k _ => bounded_of_cycle _ _ 538 68 55844 (by norm_num) (by decide +kernel) (allLe_spec _ 55844 _ _ (by decide +kernel)) k⟩
  · exact ⟨115984, fun k _ => bounded_of_cycle _ _ 257 84 115984 (by norm_num) (by decide +kernel) (allLe_spec _ 115984 _ _ (by decide +kernel)) k⟩
  · exact ⟨37236, fun k _ => bounded_of_cycle _ _ 75 16 37236 (by norm_num) (by decide +kernel) (allLe_spec _ 37236 _ _ (by decide +kernel)) k⟩
  · exact ⟨63464, fun k _ => bounded_of_cycle _ _ 0 108 63464 (by norm_num) (by decide +kernel) (allLe_spec _ 63464 _ _ (by decide +kernel)) k⟩
  · exact ⟨21652, fun k _ => bounded_of_cycle _ _ 1 47 21652 (by norm_num) (by decide +kernel) (allLe_spec _ 21652 _ _ (by decide +kernel)) k⟩
  · exact ⟨30708, fun k _ => bounded_of_cycle _ _ 1 134 30708 (by norm_num) (by decide +kernel) (allLe_spec _ 30708 _ _ (by decide +kernel)) k⟩
  · exact ⟨84800, fun k _ => bounded_of_cycle _ _ 0 111 84800 (by norm_num) (by decide +kernel) (allLe_spec _ 84800 _ _ (by decide +kernel)) k⟩
  · exact ⟨352084, fun k _ => bounded_of_cycle _ _ 43 116 352084 (by norm_num) (by decide +kernel) (allLe_spec _ 352084 _ _ (by decide +kernel)) k⟩
  · exact ⟨92544, fun k _ => bounded_of_cycle _ _ 80 336 92544 (by norm_num) (by decide +kernel) (allLe_spec _ 92544 _ _ (by decide +kernel)) k⟩
  · exact ⟨261080, fun k _ => bounded_of_cycle _ _ 26 350 261080 (by norm_num) (by decide +kernel) (allLe_spec _ 261080 _ _ (by decide +kernel)) k⟩
  · exact ⟨4096, fun k _ => bounded_of_cycle _ _ 0 18 4096 (by norm_num) (by decide +kernel) (allLe_spec _ 4096 _ _ (by decide +kernel)) k⟩
  · exact ⟨16680, fun k _ => bounded_of_cycle _ _ 89 42 16680 (by norm_num) (by decide +kernel) (allLe_spec _ 16680 _ _ (by decide +kernel)) k⟩
  · exact ⟨55508, fun k _ => bounded_of_cycle _ _ 23 408 55508 (by norm_num) (by decide +kernel) (allLe_spec _ 55508 _ _ (by decide +kernel)) k⟩
  · exact ⟨94408, fun k _ => bounded_of_cycle _ _ 56 158 94408 (by norm_num) (by decide +kernel) (allLe_spec _ 94408 _ _ (by decide +kernel)) k⟩
  · exact ⟨25380, fun k _ => bounded_of_cycle _ _ 71 14 25380 (by norm_num) (by decide +kernel) (allLe_spec _ 25380 _ _ (by decide +kernel)) k⟩
  · exact ⟨2048, fun k _ => bounded_of_cycle _ _ 0 15 2048 (by norm_num) (by decide +kernel) (allLe_spec _ 2048 _ _ (by decide +kernel)) k⟩
  · exact ⟨126004, fun k _ => bounded_of_cycle _ _ 0 239 126004 (by norm_num) (by decide +kernel) (allLe_spec _ 126004 _ _ (by decide +kernel)) k⟩
  · exact ⟨15828, fun k _ => bounded_of_cycle _ _ 22 32 15828 (by norm_num) (by decide +kernel) (allLe_spec _ 15828 _ _ (by decide +kernel)) k⟩
  · exact ⟨182888, fun k _ => bounded_of_cycle _ _ 276 311 182888 (by norm_num) (by decide +kernel) (allLe_spec _ 182888 _ _ (by decide +kernel)) k⟩
  · exact ⟨33652, fun k _ => bounded_of_cycle _ _ 19 40 33652 (by norm_num) (by decide +kernel) (allLe_spec _ 33652 _ _ (by decide +kernel)) k⟩
  · exact ⟨2598168, fun k _ => bounded_of_cycle _ _ 99 240 2598168 (by norm_num) (by decide +kernel) (allLe_spec _ 2598168 _ _ (by decide +kernel)) k⟩
  · exact ⟨42440, fun k _ => bounded_of_cycle _ _ 111 119 42440 (by norm_num) (by decide +kernel) (allLe_spec _ 42440 _ _ (by decide +kernel)) k⟩
  · exact ⟨417184, fun k _ => bounded_of_cycle _ _ 144 420 417184 (by norm_num) (by decide +kernel) (allLe_spec _ 417184 _ _ (by decide +kernel)) k⟩
  · exact ⟨8712, fun k _ => bounded_of_cycle _ _ 21 18 8712 (by norm_num) (by decide +kernel) (allLe_spec _ 8712 _ _ (by decide +kernel)) k⟩
  · exact ⟨64856, fun k _ => bounded_of_cycle _ _ 26 124 64856 (by norm_num) (by decide +kernel) (allLe_spec _ 64856 _ _ (by decide +kernel)) k⟩
  · exact ⟨115600, fun k _ => bounded_of_cycle _ _ 145 169 115600 (by norm_num) (by decide +kernel) (allLe_spec _ 115600 _ _ (by decide +kernel)) k⟩
  · exact ⟨63096, fun k _ => bounded_of_cycle _ _ 120 284 63096 (by norm_num) (by decide +kernel) (allLe_spec _ 63096 _ _ (by decide +kernel)) k⟩
  · exact ⟨235124, fun k _ => bounded_of_cycle _ _ 10 348 235124 (by norm_num) (by decide +kernel) (allLe_spec _ 235124 _ _ (by decide +kernel)) k⟩
  · exact ⟨161236, fun k _ => bounded_of_cycle _ _ 52 258 161236 (by norm_num) (by decide +kernel) (allLe_spec _ 161236 _ _ (by decide +kernel)) k⟩
  · exact ⟨54084, fun k _ => bounded_of_cycle _ _ 0 180 54084 (by norm_num) (by decide +kernel) (allLe_spec _ 54084 _ _ (by decide +kernel)) k⟩
  · exact ⟨98024, fun k _ => bounded_of_cycle _ _ 134 175 98024 (by norm_num) (by decide +kernel) (allLe_spec _ 98024 _ _ (by decide +kernel)) k⟩
  · exact ⟨24136, fun k _ => bounded_of_cycle _ _ 47 162 24136 (by norm_num) (by decide +kernel) (allLe_spec _ 24136 _ _ (by decide +kernel)) k⟩
  · exact ⟨36756, fun k _ => bounded_of_cycle _ _ 1 52 36756 (by norm_num) (by decide +kernel) (allLe_spec _ 36756 _ _ (by decide +kernel)) k⟩
  · exact ⟨383600, fun k _ => bounded_of_cycle _ _ 334 120 383600 (by norm_num) (by decide +kernel) (allLe_spec _ 383600 _ _ (by decide +kernel)) k⟩
  · exact ⟨115456, fun k _ => bounded_of_cycle _ _ 21 175 115456 (by norm_num) (by decide +kernel) (allLe_spec _ 115456 _ _ (by decide +kernel)) k⟩
  · exact ⟨351636, fun k _ => bounded_of_cycle _ _ 122 23 351636 (by norm_num) (by decide +kernel) (allLe_spec _ 351636 _ _ (by decide +kernel)) k⟩
  · exact ⟨115424, fun k _ => bounded_of_cycle _ _ 25 150 115424 (by norm_num) (by decide +kernel) (allLe_spec _ 115424 _ _ (by decide +kernel)) k⟩
  · exact ⟨57088, fun k _ => bounded_of_cycle _ _ 52 56 57088 (by norm_num) (by decide +kernel) (allLe_spec _ 57088 _ _ (by decide +kernel)) k⟩
  · exact ⟨156864, fun k _ => bounded_of_cycle _ _ 26 120 156864 (by norm_num) (by decide +kernel) (allLe_spec _ 156864 _ _ (by decide +kernel)) k⟩
  · exact ⟨47984, fun k _ => bounded_of_cycle _ _ 131 190 47984 (by norm_num) (by decide +kernel) (allLe_spec _ 47984 _ _ (by decide +kernel)) k⟩
  · exact ⟨185344, fun k _ => bounded_of_cycle _ _ 366 153 185344 (by norm_num) (by decide +kernel) (allLe_spec _ 185344 _ _ (by decide +kernel)) k⟩
  · exact ⟨10368, fun k _ => bounded_of_cycle _ _ 13 9 10368 (by norm_num) (by decide +kernel) (allLe_spec _ 10368 _ _ (by decide +kernel)) k⟩
  · exact ⟨930368, fun k _ => bounded_of_cycle _ _ 131 488 930368 (by norm_num) (by decide +kernel) (allLe_spec _ 930368 _ _ (by decide +kernel)) k⟩
  · exact ⟨5584, fun k _ => bounded_of_cycle _ _ 0 21 5584 (by norm_num) (by decide +kernel) (allLe_spec _ 5584 _ _ (by decide +kernel)) k⟩
  · exact ⟨62808, fun k _ => bounded_of_cycle _ _ 120 76 62808 (by norm_num) (by decide +kernel) (allLe_spec _ 62808 _ _ (by decide +kernel)) k⟩
  · exact ⟨95840, fun k _ => bounded_of_cycle _ _ 153 75 95840 (by norm_num) (by decide +kernel) (allLe_spec _ 95840 _ _ (by decide +kernel)) k⟩
  · exact ⟨351460, fun k _ => bounded_of_cycle _ _ 37 162 351460 (by norm_num) (by decide +kernel) (allLe_spec _ 351460 _ _ (by decide +kernel)) k⟩
  · exact ⟨115248, fun k _ => bounded_of_cycle _ _ 97 52 115248 (by norm_num) (by decide +kernel) (allLe_spec _ 115248 _ _ (by decide +kernel)) k⟩
  · exact ⟨806324, fun k _ => bounded_of_cycle _ _ 1 87 806324 (by norm_num) (by decide +kernel) (allLe_spec _ 806324 _ _ (by decide +kernel)) k⟩
  · exact ⟨351412, fun k _ => bounded_of_cycle _ _ 75 390 351412 (by norm_num) (by decide +kernel) (allLe_spec _ 351412 _ _ (by decide +kernel)) k⟩
  · exact ⟨115200, fun k _ => bounded_of_cycle _ _ 26 66 115200 (by norm_num) (by decide +kernel) (allLe_spec _ 115200 _ _ (by decide +kernel)) k⟩
  · exact ⟨2259416, fun k _ => bounded_of_cycle _ _ 214 160 2259416 (by norm_num) (by decide +kernel) (allLe_spec _ 2259416 _ _ (by decide +kernel)) k⟩
  · exact ⟨272632, fun k _ => bounded_of_cycle _ _ 28 300 272632 (by norm_num) (by decide +kernel) (allLe_spec _ 272632 _ _ (by decide +kernel)) k⟩
  · exact ⟨163752, fun k _ => bounded_of_cycle _ _ 9 117 163752 (by norm_num) (by decide +kernel) (allLe_spec _ 163752 _ _ (by decide +kernel)) k⟩
  · exact ⟨629072, fun k _ => bounded_of_cycle _ _ 242 298 629072 (by norm_num) (by decide +kernel) (allLe_spec _ 629072 _ _ (by decide +kernel)) k⟩
  · exact ⟨333712, fun k _ => bounded_of_cycle _ _ 135 236 333712 (by norm_num) (by decide +kernel) (allLe_spec _ 333712 _ _ (by decide +kernel)) k⟩
  · exact ⟨36372, fun k _ => bounded_of_cycle _ _ 15 66 36372 (by norm_num) (by decide +kernel) (allLe_spec _ 36372 _ _ (by decide +kernel)) k⟩
  · exact ⟨176324, fun k _ => bounded_of_cycle _ _ 1 84 176324 (by norm_num) (by decide +kernel) (allLe_spec _ 176324 _ _ (by decide +kernel)) k⟩
  · exact ⟨39256, fun k _ => bounded_of_cycle _ _ 193 36 39256 (by norm_num) (by decide +kernel) (allLe_spec _ 39256 _ _ (by decide +kernel)) k⟩
  · exact ⟨62568, fun k _ => bounded_of_cycle _ _ 66 33 62568 (by norm_num) (by decide +kernel) (allLe_spec _ 62568 _ _ (by decide +kernel)) k⟩
  · exact ⟨930404, fun k _ => bounded_of_cycle _ _ 0 834 930404 (by norm_num) (by decide +kernel) (allLe_spec _ 930404 _ _ (by decide +kernel)) k⟩
  · exact ⟨132520, fun k _ => bounded_of_cycle _ _ 77 246 132520 (by norm_num) (by decide +kernel) (allLe_spec _ 132520 _ _ (by decide +kernel)) k⟩
  · exact ⟨115008, fun k _ => bounded_of_cycle _ _ 28 96 115008 (by norm_num) (by decide +kernel) (allLe_spec _ 115008 _ _ (by decide +kernel)) k⟩
  · exact ⟨242432, fun k _ => bounded_of_cycle _ _ 191 60 242432 (by norm_num) (by decide +kernel) (allLe_spec _ 242432 _ _ (by decide +kernel)) k⟩
  · exact ⟨3185524, fun k _ => bounded_of_cycle _ _ 0 240 3185524 (by norm_num) (by decide +kernel) (allLe_spec _ 3185524 _ _ (by decide +kernel)) k⟩
  · exact ⟨103728, fun k _ => bounded_of_cycle _ _ 130 68 103728 (by norm_num) (by decide +kernel) (allLe_spec _ 103728 _ _ (by decide +kernel)) k⟩
  · exact ⟨1059728, fun k _ => bounded_of_cycle _ _ 428 218 1059728 (by norm_num) (by decide +kernel) (allLe_spec _ 1059728 _ _ (by decide +kernel)) k⟩
  · exact ⟨219904, fun k _ => bounded_of_cycle _ _ 166 100 219904 (by norm_num) (by decide +kernel) (allLe_spec _ 219904 _ _ (by decide +kernel)) k⟩
  · exact ⟨114912, fun k _ => bounded_of_cycle _ _ 54 16 114912 (by norm_num) (by decide +kernel) (allLe_spec _ 114912 _ _ (by decide +kernel)) k⟩
  · exact ⟨299360, fun k _ => bounded_of_cycle _ _ 585 43 299360 (by norm_num) (by decide +kernel) (allLe_spec _ 299360 _ _ (by decide +kernel)) k⟩
  · exact ⟨188968, fun k _ => bounded_of_cycle _ _ 232 95 188968 (by norm_num) (by decide +kernel) (allLe_spec _ 188968 _ _ (by decide +kernel)) k⟩
  · exact ⟨20148, fun k _ => bounded_of_cycle _ _ 130 24 20148 (by norm_num) (by decide +kernel) (allLe_spec _ 20148 _ _ (by decide +kernel)) k⟩
  · exact ⟨128528, fun k _ => bounded_of_cycle _ _ 269 180 128528 (by norm_num) (by decide +kernel) (allLe_spec _ 128528 _ _ (by decide +kernel)) k⟩
  · exact ⟨78868, fun k _ => bounded_of_cycle _ _ 9 165 78868 (by norm_num) (by decide +kernel) (allLe_spec _ 78868 _ _ (by decide +kernel)) k⟩
  · exact ⟨167304, fun k _ => bounded_of_cycle _ _ 30 234 167304 (by norm_num) (by decide +kernel) (allLe_spec _ 167304 _ _ (by decide +kernel)) k⟩
  · exact ⟨1913972, fun k _ => bounded_of_cycle _ _ 1 320 1913972 (by norm_num) (by decide +kernel) (allLe_spec _ 1913972 _ _ (by decide +kernel)) k⟩
  · exact ⟨233368, fun k _ => bounded_of_cycle _ _ 1 556 233368 (by norm_num) (by decide +kernel) (allLe_spec _ 233368 _ _ (by decide +kernel)) k⟩
  · exact ⟨179892, fun k _ => bounded_of_cycle _ _ 24 108 179892 (by norm_num) (by decide +kernel) (allLe_spec _ 179892 _ _ (by decide +kernel)) k⟩
  · exact ⟨143120, fun k _ => bounded_of_cycle _ _ 45 84 143120 (by norm_num) (by decide +kernel) (allLe_spec _ 143120 _ _ (by decide +kernel)) k⟩
  · exact ⟨402448, fun k _ => bounded_of_cycle _ _ 20 466 402448 (by norm_num) (by decide +kernel) (allLe_spec _ 402448 _ _ (by decide +kernel)) k⟩
  · exact ⟨350916, fun k _ => bounded_of_cycle _ _ 1 641 350916 (by norm_num) (by decide +kernel) (allLe_spec _ 350916 _ _ (by decide +kernel)) k⟩
  · exact ⟨326276, fun k _ => bounded_of_cycle _ _ 346 265 326276 (by norm_num) (by decide +kernel) (allLe_spec _ 326276 _ _ (by decide +kernel)) k⟩
  · exact ⟨350884, fun k _ => bounded_of_cycle _ _ 75 260 350884 (by norm_num) (by decide +kernel) (allLe_spec _ 350884 _ _ (by decide +kernel)) k⟩
  · exact ⟨70932, fun k _ => bounded_of_cycle _ _ 0 102 70932 (by norm_num) (by decide +kernel) (allLe_spec _ 70932 _ _ (by decide +kernel)) k⟩
  · exact ⟨367808, fun k _ => bounded_of_cycle _ _ 213 195 367808 (by norm_num) (by decide +kernel) (allLe_spec _ 367808 _ _ (by decide +kernel)) k⟩
  · exact ⟨27952, fun k _ => bounded_of_cycle _ _ 104 54 27952 (by norm_num) (by decide +kernel) (allLe_spec _ 27952 _ _ (by decide +kernel)) k⟩
  · exact ⟨38160, fun k _ => bounded_of_cycle _ _ 1 95 38160 (by norm_num) (by decide +kernel) (allLe_spec _ 38160 _ _ (by decide +kernel)) k⟩
  · exact ⟨59204, fun k _ => bounded_of_cycle _ _ 0 144 59204 (by norm_num) (by decide +kernel) (allLe_spec _ 59204 _ _ (by decide +kernel)) k⟩
  · exact ⟨880852, fun k _ => bounded_of_cycle _ _ 0 569 880852 (by norm_num) (by decide +kernel) (allLe_spec _ 880852 _ _ (by decide +kernel)) k⟩
  · exact ⟨272040, fun k _ => bounded_of_cycle _ _ 269 46 272040 (by norm_num) (by decide +kernel) (allLe_spec _ 272040 _ _ (by decide +kernel)) k⟩
  · exact ⟨177416, fun k _ => bounded_of_cycle _ _ 75 332 177416 (by norm_num) (by decide +kernel) (allLe_spec _ 177416 _ _ (by decide +kernel)) k⟩
  · exact ⟨13060, fun k _ => bounded_of_cycle _ _ 0 82 13060 (by norm_num) (by decide +kernel) (allLe_spec _ 13060 _ _ (by decide +kernel)) k⟩
  · exact ⟨114528, fun k _ => bounded_of_cycle _ _ 142 48 114528 (by norm_num) (by decide +kernel) (allLe_spec _ 114528 _ _ (by decide +kernel)) k⟩
  · exact ⟨1269248, fun k _ => bounded_of_cycle _ _ 41 168 1269248 (by norm_num) (by decide +kernel) (allLe_spec _ 1269248 _ _ (by decide +kernel)) k⟩
  · exact ⟨285568, fun k _ => bounded_of_cycle _ _ 82 203 285568 (by norm_num) (by decide +kernel) (allLe_spec _ 285568 _ _ (by decide +kernel)) k⟩
  · exact ⟨114480, fun k _ => bounded_of_cycle _ _ 9 46 114480 (by norm_num) (by decide +kernel) (allLe_spec _ 114480 _ _ (by decide +kernel)) k⟩
  · exact ⟨2049824, fun k _ => bounded_of_cycle _ _ 0 340 2049824 (by norm_num) (by decide +kernel) (allLe_spec _ 2049824 _ _ (by decide +kernel)) k⟩
  · exact ⟨203908, fun k _ => bounded_of_cycle _ _ 123 108 203908 (by norm_num) (by decide +kernel) (allLe_spec _ 203908 _ _ (by decide +kernel)) k⟩
  · exact ⟨1234176, fun k _ => bounded_of_cycle _ _ 73 88 1234176 (by norm_num) (by decide +kernel) (allLe_spec _ 1234176 _ _ (by decide +kernel)) k⟩
  · exact ⟨85256, fun k _ => bounded_of_cycle _ _ 74 105 85256 (by norm_num) (by decide +kernel) (allLe_spec _ 85256 _ _ (by decide +kernel)) k⟩
  · exact ⟨221320, fun k _ => bounded_of_cycle _ _ 0 84 221320 (by norm_num) (by decide +kernel) (allLe_spec _ 221320 _ _ (by decide +kernel)) k⟩
  · exact ⟨67728, fun k _ => bounded_of_cycle _ _ 37 270 67728 (by norm_num) (by decide +kernel) (allLe_spec _ 67728 _ _ (by decide +kernel)) k⟩
  · exact ⟨54104, fun k _ => bounded_of_cycle _ _ 0 204 54104 (by norm_num) (by decide +kernel) (allLe_spec _ 54104 _ _ (by decide +kernel)) k⟩
  · exact ⟨60064, fun k _ => bounded_of_cycle _ _ 0 124 60064 (by norm_num) (by decide +kernel) (allLe_spec _ 60064 _ _ (by decide +kernel)) k⟩
  · exact ⟨67680, fun k _ => bounded_of_cycle _ _ 10 22 67680 (by norm_num) (by decide +kernel) (allLe_spec _ 67680 _ _ (by decide +kernel)) k⟩
  · exact ⟨118208, fun k _ => bounded_of_cycle _ _ 89 184 118208 (by norm_num) (by decide +kernel) (allLe_spec _ 118208 _ _ (by decide +kernel)) k⟩
  · exact ⟨117760, fun k _ => bounded_of_cycle _ _ 0 441 117760 (by norm_num) (by decide +kernel) (allLe_spec _ 117760 _ _ (by decide +kernel)) k⟩
  · exact ⟨182544, fun k _ => bounded_of_cycle _ _ 8 220 182544 (by norm_num) (by decide +kernel) (allLe_spec _ 182544 _ _ (by decide +kernel)) k⟩
  · exact ⟨486224, fun k _ => bounded_of_cycle _ _ 118 250 486224 (by norm_num) (by decide +kernel) (allLe_spec _ 486224 _ _ (by decide +kernel)) k⟩
  · exact ⟨350452, fun k _ => bounded_of_cycle _ _ 7 336 350452 (by norm_num) (by decide +kernel) (allLe_spec _ 350452 _ _ (by decide +kernel)) k⟩
  · exact ⟨1303968, fun k _ => bounded_of_cycle _ _ 94 232 1303968 (by norm_num) (by decide +kernel) (allLe_spec _ 1303968 _ _ (by decide +kernel)) k⟩
  · exact ⟨5782928, fun k _ => bounded_of_cycle _ _ 712 232 5782928 (by norm_num) (by decide +kernel) (allLe_spec _ 5782928 _ _ (by decide +kernel)) k⟩
  · exact ⟨142612, fun k _ => bounded_of_cycle _ _ 0 224 142612 (by norm_num) (by decide +kernel) (allLe_spec _ 142612 _ _ (by decide +kernel)) k⟩
  · exact ⟨114192, fun k _ => bounded_of_cycle _ _ 10 75 114192 (by norm_num) (by decide +kernel) (allLe_spec _ 114192 _ _ (by decide +kernel)) k⟩
  · exact ⟨359120, fun k _ => bounded_of_cycle _ _ 306 576 359120 (by norm_num) (by decide +kernel) (allLe_spec _ 359120 _ _ (by decide +kernel)) k⟩
  · exact ⟨125824, fun k _ => bounded_of_cycle _ _ 0 128 125824 (by norm_num) (by decide +kernel) (allLe_spec _ 125824 _ _ (by decide +kernel)) k⟩
  · exact ⟨143304, fun k _ => bounded_of_cycle _ _ 110 69 143304 (by norm_num) (by decide +kernel) (allLe_spec _ 143304 _ _ (by decide +kernel)) k⟩
  · exact ⟨164672, fun k _ => bounded_of_cycle _ _ 138 120 164672 (by norm_num) (by decide +kernel) (allLe_spec _ 164672 _ _ (by decide +kernel)) k⟩
  · exact ⟨67456, fun k _ => bounded_of_cycle _ _ 44 224 67456 (by norm_num) (by decide +kernel) (allLe_spec _ 67456 _ _ (by decide +kernel)) k⟩
  · exact ⟨28020, fun k _ => bounded_of_cycle _ _ 6 26 28020 (by norm_num) (by decide +kernel) (allLe_spec _ 28020 _ _ (by decide +kernel)) k⟩
  · exact ⟨1058864, fun k _ => bounded_of_cycle _ _ 13 237 1058864 (by norm_num) (by decide +kernel) (allLe_spec _ 1058864 _ _ (by decide +kernel)) k⟩
  · exact ⟨1048624, fun k _ => bounded_of_cycle _ _ 8 332 1048624 (by norm_num) (by decide +kernel) (allLe_spec _ 1048624 _ _ (by decide +kernel)) k⟩
  · exact ⟨35316, fun k _ => bounded_of_cycle _ _ 10 24 35316 (by norm_num) (by decide +kernel) (allLe_spec _ 35316 _ _ (by decide +kernel)) k⟩
  · exact ⟨516440, fun k _ => bounded_of_cycle _ _ 1 514 516440 (by norm_num) (by decide +kernel) (allLe_spec _ 516440 _ _ (by decide +kernel)) k⟩
  · exact ⟨55732, fun k _ => bounded_of_cycle _ _ 0 120 55732 (by norm_num) (by decide +kernel) (allLe_spec _ 55732 _ _ (by decide +kernel)) k⟩
  · exact ⟨256884, fun k _ => bounded_of_cycle _ _ 121 269 256884 (by norm_num) (by decide +kernel) (allLe_spec _ 256884 _ _ (by decide +kernel)) k⟩
  · exact ⟨113984, fun k _ => bounded_of_cycle _ _ 106 444 113984 (by norm_num) (by decide +kernel) (allLe_spec _ 113984 _ _ (by decide +kernel)) k⟩
  · exact ⟨131464, fun k _ => bounded_of_cycle _ _ 0 204 131464 (by norm_num) (by decide +kernel) (allLe_spec _ 131464 _ _ (by decide +kernel)) k⟩
  · exact ⟨61464, fun k _ => bounded_of_cycle _ _ 182 162 61464 (by norm_num) (by decide +kernel) (allLe_spec _ 61464 _ _ (by decide +kernel)) k⟩
  · exact ⟨208832, fun k _ => bounded_of_cycle _ _ 225 378 208832 (by norm_num) (by decide +kernel) (allLe_spec _ 208832 _ _ (by decide +kernel)) k⟩
  · exact ⟨300688, fun k _ => bounded_of_cycle _ _ 234 111 300688 (by norm_num) (by decide +kernel) (allLe_spec _ 300688 _ _ (by decide +kernel)) k⟩
  · exact ⟨32256, fun k _ => bounded_of_cycle _ _ 5 155 32256 (by norm_num) (by decide +kernel) (allLe_spec _ 32256 _ _ (by decide +kernel)) k⟩
  · exact ⟨1001108, fun k _ => bounded_of_cycle _ _ 315 420 1001108 (by norm_num) (by decide +kernel) (allLe_spec _ 1001108 _ _ (by decide +kernel)) k⟩
  · exact ⟨28693588, fun k _ => bounded_of_cycle _ _ 0 422 28693588 (by norm_num) (by decide +kernel) (allLe_spec _ 28693588 _ _ (by decide +kernel)) k⟩
  · exact ⟨350052, fun k _ => bounded_of_cycle _ _ 211 60 350052 (by norm_num) (by decide +kernel) (allLe_spec _ 350052 _ _ (by decide +kernel)) k⟩
  · exact ⟨17288, fun k _ => bounded_of_cycle _ _ 0 60 17288 (by norm_num) (by decide +kernel) (allLe_spec _ 17288 _ _ (by decide +kernel)) k⟩
  · exact ⟨360712, fun k _ => bounded_of_cycle _ _ 415 197 360712 (by norm_num) (by decide +kernel) (allLe_spec _ 360712 _ _ (by decide +kernel)) k⟩
  · exact ⟨248916, fun k _ => bounded_of_cycle _ _ 4 44 248916 (by norm_num) (by decide +kernel) (allLe_spec _ 248916 _ _ (by decide +kernel)) k⟩
  · exact ⟨6371204, fun k _ => bounded_of_cycle _ _ 592 420 6371204 (by norm_num) (by decide +kernel) (allLe_spec _ 6371204 _ _ (by decide +kernel)) k⟩
  · exact ⟨1131460, fun k _ => bounded_of_cycle _ _ 8 600 1131460 (by norm_num) (by decide +kernel) (allLe_spec _ 1131460 _ _ (by decide +kernel)) k⟩
  · exact ⟨519408, fun k _ => bounded_of_cycle _ _ 225 84 519408 (by norm_num) (by decide +kernel) (allLe_spec _ 519408 _ _ (by decide +kernel)) k⟩
  · exact ⟨201224, fun k _ => bounded_of_cycle _ _ 1 186 201224 (by norm_num) (by decide +kernel) (allLe_spec _ 201224 _ _ (by decide +kernel)) k⟩
  · exact ⟨55768, fun k _ => bounded_of_cycle _ _ 51 92 55768 (by norm_num) (by decide +kernel) (allLe_spec _ 55768 _ _ (by decide +kernel)) k⟩
  · exact ⟨349908, fun k _ => bounded_of_cycle _ _ 37 98 349908 (by norm_num) (by decide +kernel) (allLe_spec _ 349908 _ _ (by decide +kernel)) k⟩
  · exact ⟨78704, fun k _ => bounded_of_cycle _ _ 64 90 78704 (by norm_num) (by decide +kernel) (allLe_spec _ 78704 _ _ (by decide +kernel)) k⟩
