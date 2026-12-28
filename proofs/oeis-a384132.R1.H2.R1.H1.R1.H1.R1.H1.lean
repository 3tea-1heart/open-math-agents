import OMAReductions.R_oeis_a384132_R1_H2_R1_H1_R1_H1_R1

-- Step oeis-a384132.R1.H2.R1.H1.R1.H1.R1.H1: for each prime p = 3 s + 1 in (4096, 5096], an explicit
-- x < y < z < w with x^3 + y^3 + z^3 + w^3 = p^3 (found by a computer search); composites are refuted by norm_num.

private theorem block0 (s : ℕ) (h1 : 1366 ≤ s) (h2 : s ≤ 1465) (hp : (3 * s + 1).Prime) :
    ∃ x y z w : ℕ, 0 < x ∧ x < y ∧ y < z ∧ z < w ∧ x ^ 3 + y ^ 3 + z ^ 3 + w ^ 3 = (3 * s + 1) ^ 3 := by
  interval_cases s
  · exact ⟨307, 337, 512, 4095, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨279, 364, 568, 4106, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨259, 318, 537, 4125, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨309, 527, 661, 4144, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact ⟨87, 190, 354, 4158, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨17, 160, 364, 4176, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨185, 298, 912, 4186, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨117, 573, 700, 4209, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨111, 178, 536, 4228, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨105, 274, 579, 4239, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨130, 259, 447, 4259, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨390, 455, 559, 4267, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨38, 249, 532, 4294, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨96, 484, 694, 4319, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨97, 434, 523, 4335, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨194, 333, 502, 4354, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact ⟨423, 457, 658, 4355, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)

private theorem block1 (s : ℕ) (h1 : 1466 ≤ s) (h2 : s ≤ 1565) (hp : (3 * s + 1).Prime) :
    ∃ x y z w : ℕ, 0 < x ∧ x < y ∧ y < z ∧ z < w ∧ x ^ 3 + y ^ 3 + z ^ 3 + w ^ 3 = (3 * s + 1) ^ 3 := by
  interval_cases s
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨129, 265, 1029, 4404, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨222, 457, 574, 4436, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact ⟨340, 354, 455, 4444, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨418, 497, 549, 4477, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨100, 227, 364, 4506, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact ⟨52, 457, 594, 4508, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact ⟨39, 189, 379, 4518, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨173, 312, 532, 4546, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨465, 484, 778, 4550, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact ⟨70, 287, 1137, 4543, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨399, 468, 738, 4582, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact ⟨445, 474, 496, 4592, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact ⟨16, 392, 507, 4600, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨13, 270, 354, 4620, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨286, 303, 427, 4637, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨364, 491, 999, 4633, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact ⟨318, 319, 403, 4655, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact ⟨23, 186, 574, 4660, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)

private theorem block2 (s : ℕ) (h1 : 1566 ≤ s) (h2 : s ≤ 1665) (hp : (3 * s + 1).Prime) :
    ∃ x y z w : ℕ, 0 < x ∧ x < y ∧ y < z ∧ z < w ∧ x ^ 3 + y ^ 3 + z ^ 3 + w ^ 3 = (3 * s + 1) ^ 3 := by
  interval_cases s
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨189, 304, 615, 4719, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact ⟨145, 494, 1156, 4704, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨167, 196, 382, 4758, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨133, 200, 877, 4773, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact ⟨117, 172, 396, 4788, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨325, 595, 801, 4790, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨22, 350, 549, 4810, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨82, 316, 903, 4820, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨245, 556, 676, 4854, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨223, 624, 630, 4896, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact ⟨77, 424, 754, 4902, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨58, 700, 845, 4920, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨340, 443, 847, 4941, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact ⟨113, 469, 696, 4951, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨54, 217, 596, 4966, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨133, 447, 655, 4982, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact ⟨19, 324, 487, 4991, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)

private theorem block3 (s : ℕ) (h1 : 1666 ≤ s) (h2 : s ≤ 1698) (hp : (3 * s + 1).Prime) :
    ∃ x y z w : ℕ, 0 < x ∧ x < y ∧ y < z ∧ z < w ∧ x ^ 3 + y ^ 3 + z ^ 3 + w ^ 3 = (3 * s + 1) ^ 3 := by
  interval_cases s
  · exact ⟨44, 171, 763, 4993, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨87, 397, 679, 5006, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨163, 273, 587, 5020, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨217, 396, 433, 5057, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨307, 407, 763, 5070, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)

theorem OMA.solution : OMA.R_oeis_a384132_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro p h1 h2 h3 h4
  obtain ⟨s, rfl⟩ : ∃ s, p = 3 * s + 1 := ⟨p / 3, by omega⟩
  by_cases b0 : s ≤ 1465
  · exact block0 s (by omega) b0 h3
  by_cases b1 : s ≤ 1565
  · exact block1 s (by omega) b1 h3
  by_cases b2 : s ≤ 1665
  · exact block2 s (by omega) b2 h3
  exact block3 s (by omega) (by omega) h3
