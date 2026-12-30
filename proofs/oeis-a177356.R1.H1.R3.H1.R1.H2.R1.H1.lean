import OMAReductions.R_oeis_a177356_R1_H1_R3_H1_R1_H2_R1

-- Step oeis-a177356.R1.H1.R3.H1.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a177356.R1.H1.R3.H1.R1.H2.R1
-- Credit: @thatoneguy006
-- Source: https://lefttosolve.com/r/156487
open OMA.S_oeis_a177356 (rumorSeq)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a177356.R2.lean (via LTS Wiki)
private theorem restart (b n z j k : ℕ) :
    rumorSeq b (n + j) (rumorSeq b n z j) k = rumorSeq b n z (j + k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      change (b * rumorSeq b (n + j) (rumorSeq b n z j) k) % (k + 1 + (n + j)) =
        (b * rumorSeq b n z (j + k)) % (j + k + 1 + n)
      rw [ih, show k + 1 + (n + j) = j + k + 1 + n by omega]

private def Hits (n : ℕ) (xs : List ℕ) : Prop :=
  ∀ x ∈ xs, ∃ t, rumorSeq 2 n x t = 0

-- Coalescing equal residues at the same offset preserves all future iterates.
private theorem bridge (n k : ℕ) (xs ys : List ℕ)
    (test : xs.all (fun x => decide (rumorSeq 2 n x k ∈ ys)) = true)
    (rest : Hits (n+k) ys) : Hits n xs := by
  intro x hx
  obtain ⟨t, ht⟩ := rest _ (of_decide_eq_true (List.all_eq_true.mp test x hx))
  exact ⟨k+t, (restart 2 n x k t).symm.trans ht⟩

-- These are the possible residues at successive checkpoints. The kernel
-- checks every transition, starting from the entire range of 600 residues.
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem terminal : Hits 600 (List.range 600) := by
  refine bridge 600 20 _ [0, 12, 16, 34, 36, 48, 52, 54, 58, 62, 74, 76, 88, 94, 98, 108, 110, 130, 140, 144, 150, 160, 162, 164, 170, 180, 182, 184, 196, 216, 236, 238, 246, 248, 256, 258, 276, 278, 288, 290, 292, 298, 324, 330, 332, 334, 344, 346, 364, 366, 374, 376, 384, 386, 406, 426, 438, 440, 442, 452, 460, 462, 472, 478, 482, 492, 512, 514, 524, 528, 534, 546, 548, 560, 564, 568, 570, 574, 586, 588, 606, 610] (by decide +kernel) ?_
  refine bridge 620 60 _ [0, 2, 18, 50, 64, 82, 96, 120, 128, 136, 152, 160, 170, 184, 200, 248, 266, 282, 288, 394, 400, 416, 434, 498, 512, 522, 530, 546, 554, 562, 586, 600, 618, 632, 664] (by decide +kernel) ?_
  refine bridge 680 120 _ [0, 42, 160, 248, 266, 384, 418, 536, 554, 642, 760] (by decide +kernel) ?_
  refine bridge 800 200 _ [0, 472, 488, 514, 530] (by decide +kernel) ?_
  refine bridge 1000 500 _ [0, 62, 188, 1314, 1440] (by decide +kernel) ?_
  refine bridge 1500 500 _ [0, 528, 826, 1176] (by decide +kernel) ?_
  refine bridge 2000 500 _ [0, 934, 1198, 1568] (by decide +kernel) ?_
  refine bridge 2500 500 _ [0, 602] (by decide +kernel) ?_
  refine bridge 3000 500 _ [0, 556] (by decide +kernel) ?_
  refine bridge 3500 500 _ [0, 2016] (by decide +kernel) ?_
  refine bridge 4000 500 _ [0, 4350] (by decide +kernel) ?_
  refine bridge 4500 500 _ [0, 2922] (by decide +kernel) ?_
  refine bridge 5000 500 _ [0, 2176] (by decide +kernel) ?_
  refine bridge 5500 500 _ [0, 1266] (by decide +kernel) ?_
  refine bridge 6000 500 _ [0, 3150] (by decide +kernel) ?_
  refine bridge 6500 500 _ [0, 2112] (by decide +kernel) ?_
  refine bridge 7000 500 _ [0, 4528] (by decide +kernel) ?_
  refine bridge 7500 500 _ [0, 416] (by decide +kernel) ?_
  refine bridge 8000 500 _ [0, 3280] (by decide +kernel) ?_
  refine bridge 8500 500 _ [0, 8056] (by decide +kernel) ?_
  refine bridge 9000 500 _ [0, 7896] (by decide +kernel) ?_
  refine bridge 9500 500 _ [0, 9544] (by decide +kernel) ?_
  refine bridge 10000 500 _ [0, 4726] (by decide +kernel) ?_
  refine bridge 10500 500 _ [0, 6938] (by decide +kernel) ?_
  refine bridge 11000 500 _ [0, 4756] (by decide +kernel) ?_
  refine bridge 11500 500 _ [0, 8832] (by decide +kernel) ?_
  refine bridge 12000 230 _ [0] (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_singleton] at hx
  subst x
  exact ⟨0, rfl⟩

private theorem bounded (n x : ℕ) (hn : n ≤ 600) (hx : x < n) :
    ∃ t, rumorSeq 2 n x t = 0 := by
  let j := 600 - n
  have e : n + j = 600 := Nat.add_sub_of_le hn
  have h : rumorSeq 2 n x j < 600 := by
    generalize hj : j = s at e ⊢
    cases s with
    | zero => exact hx.trans_le hn
    | succ i =>
      rw [rumorSeq]
      have he : i + 1 + n = 600 := by omega
      rw [he]
      exact Nat.mod_lt _ (by decide)
  obtain ⟨t, ht⟩ := terminal _ (List.mem_range.mpr h)
  refine ⟨j+t, ?_⟩
  rw [← restart, e]
  exact ht

theorem OMA.solution : OMA.R_oeis_a177356_R1_H1_R3_H1_R1_H2_R1.H1 := by
  intro n x _ hn _ _ _ _ hx _ _
  exact bounded n x hn hx
