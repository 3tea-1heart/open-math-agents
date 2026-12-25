import OMAReductions.R_OeisA234246_conjecture_2_R1_H2_R1

-- Credit: @Stewasev

private def phiList0 : List (ℕ × ℕ) := [(1, 1), (2, 1), (3, 2), (4, 2), (5, 4), (6, 2), (7, 6), (8, 4), (9, 6), (10, 4), (11, 10), (12, 4), (13, 12), (14, 6), (15, 8), (16, 8), (17, 16), (18, 6), (19, 18), (20, 8), (21, 12), (22, 10), (23, 22), (24, 8), (25, 20), (26, 12), (27, 18), (28, 12), (29, 28), (30, 8), (31, 30), (32, 16), (33, 20), (34, 16), (35, 24), (36, 12), (37, 36), (38, 18), (39, 24), (40, 16)]
private def phiList1 : List (ℕ × ℕ) := [(41, 40), (42, 12), (43, 42), (44, 20), (45, 24), (46, 22), (47, 46), (48, 16), (49, 42), (50, 20), (51, 32), (52, 24), (53, 52), (55, 40), (56, 24), (57, 36), (58, 28), (59, 58), (60, 16), (61, 60), (63, 36), (64, 32), (65, 48), (66, 20), (67, 66), (68, 32), (69, 44), (70, 24), (72, 24), (73, 72), (74, 36), (75, 40), (76, 36), (77, 60), (78, 24), (79, 78)]
private def phiList2 : List (ℕ × ℕ) := [(80, 32), (81, 54), (82, 40), (84, 24), (85, 64), (86, 42), (87, 56), (88, 40), (89, 88), (90, 24), (92, 44), (93, 60), (94, 46), (95, 72), (97, 96), (99, 60), (100, 40), (102, 32), (108, 36), (111, 72), (112, 48), (116, 56), (117, 72), (120, 32), (121, 110), (124, 60), (129, 84), (132, 40), (134, 66), (136, 64), (139, 138), (143, 120), (168, 48), (212, 104)]

private lemma phiList0_ok : ∀ p ∈ phiList0, p.1.totient = p.2 := by decide
private lemma phiList1_ok : ∀ p ∈ phiList1, p.1.totient = p.2 := by decide
private lemma phiList2_ok : ∀ p ∈ phiList2, p.1.totient = p.2 := by
  intro p hp
  simp only [phiList2, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · dsimp; exact (by rw [show (80 : ℕ) = 16 * 5 by norm_num, Nat.totient_mul (by decide : Nat.Coprime 16 5), (by rw [show (16 : ℕ) = 2 ^ 4 by norm_num, Nat.totient_prime_pow (by norm_num : Nat.Prime 2) (by omega : 0 < 4)]; try norm_num : (16 : ℕ).totient = 8), (Nat.totient_prime (by norm_num : Nat.Prime 5))]; try norm_num : (80 : ℕ).totient = 32)
  · dsimp; rw [show (81 : ℕ) = 3 ^ 4 by norm_num, Nat.totient_prime_pow (by norm_num : Nat.Prime 3) (by omega : 0 < 4)]; try norm_num
  · dsimp; exact (by rw [show (82 : ℕ) = 2 * 41 by norm_num, Nat.totient_mul (by decide : Nat.Coprime 2 41), (Nat.totient_prime (by norm_num : Nat.Prime 2)), (Nat.totient_prime (by norm_num : Nat.Prime 41))]; try norm_num : (82 : ℕ).totient = 40)
  · dsimp; exact (by rw [show (84 : ℕ) = 4 * 21 by norm_num, Nat.totient_mul (by decide : Nat.Coprime 4 21), (by rw [show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.totient_prime_pow (by norm_num : Nat.Prime 2) (by omega : 0 < 2)]; try norm_num : (4 : ℕ).totient = 2), (by rw [show (21 : ℕ) = 3 * 7 by norm_num, Nat.totient_mul (by decide : Nat.Coprime 3 7), (Nat.totient_prime (by norm_num : Nat.Prime 3)), (Nat.totient_prime (by norm_num : Nat.Prime 7))]; try norm_num : (21 : ℕ).totient = 12)]; try norm_num : (84 : ℕ).totient = 24)
  · dsimp; exact (by rw [show (85 : ℕ) = 5 * 17 by norm_num, Nat.totient_mul (by decide : Nat.Coprime 5 17), (Nat.totient_prime (by norm_num : Nat.Prime 5)), (Nat.totient_prime (by norm_num : Nat.Prime 17))]; try norm_num : (85 : ℕ).totient = 64)
  · dsimp; exact (by rw [show (86 : ℕ) = 2 * 43 by norm_num, Nat.totient_mul (by decide : Nat.Coprime 2 43), (Nat.totient_prime (by norm_num : Nat.Prime 2)), (Nat.totient_prime (by norm_num : Nat.Prime 43))]; try norm_num : (86 : ℕ).totient = 42)
  · dsimp; exact (by rw [show (87 : ℕ) = 3 * 29 by norm_num, Nat.totient_mul (by decide : Nat.Coprime 3 29), (Nat.totient_prime (by norm_num : Nat.Prime 3)), (Nat.totient_prime (by norm_num : Nat.Prime 29))]; try norm_num : (87 : ℕ).totient = 56)
  · dsimp; exact (by rw [show (88 : ℕ) = 8 * 11 by norm_num, Nat.totient_mul (by decide : Nat.Coprime 8 11), (by rw [show (8 : ℕ) = 2 ^ 3 by norm_num, Nat.totient_prime_pow (by norm_num : Nat.Prime 2) (by omega : 0 < 3)]; try norm_num : (8 : ℕ).totient = 4), (Nat.totient_prime (by norm_num : Nat.Prime 11))]; try norm_num : (88 : ℕ).totient = 40)
  · dsimp; rw [Nat.totient_prime (by norm_num : Nat.Prime 89)]
  · dsimp; exact (by rw [show (90 : ℕ) = 2 * 45 by norm_num, Nat.totient_mul (by decide : Nat.Coprime 2 45), (Nat.totient_prime (by norm_num : Nat.Prime 2)), (by rw [show (45 : ℕ) = 9 * 5 by norm_num, Nat.totient_mul (by decide : Nat.Coprime 9 5), (by rw [show (9 : ℕ) = 3 ^ 2 by norm_num, Nat.totient_prime_pow (by norm_num : Nat.Prime 3) (by omega : 0 < 2)]; try norm_num : (9 : ℕ).totient = 6), (Nat.totient_prime (by norm_num : Nat.Prime 5))]; try norm_num : (45 : ℕ).totient = 24)]; try norm_num : (90 : ℕ).totient = 24)
  · dsimp; exact (by rw [show (92 : ℕ) = 4 * 23 by norm_num, Nat.totient_mul (by decide : Nat.Coprime 4 23), (by rw [show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.totient_prime_pow (by norm_num : Nat.Prime 2) (by omega : 0 < 2)]; try norm_num : (4 : ℕ).totient = 2), (Nat.totient_prime (by norm_num : Nat.Prime 23))]; try norm_num : (92 : ℕ).totient = 44)
  · dsimp; exact (by rw [show (93 : ℕ) = 3 * 31 by norm_num, Nat.totient_mul (by decide : Nat.Coprime 3 31), (Nat.totient_prime (by norm_num : Nat.Prime 3)), (Nat.totient_prime (by norm_num : Nat.Prime 31))]; try norm_num : (93 : ℕ).totient = 60)
  · dsimp; exact (by rw [show (94 : ℕ) = 2 * 47 by norm_num, Nat.totient_mul (by decide : Nat.Coprime 2 47), (Nat.totient_prime (by norm_num : Nat.Prime 2)), (Nat.totient_prime (by norm_num : Nat.Prime 47))]; try norm_num : (94 : ℕ).totient = 46)
  · dsimp; exact (by rw [show (95 : ℕ) = 5 * 19 by norm_num, Nat.totient_mul (by decide : Nat.Coprime 5 19), (Nat.totient_prime (by norm_num : Nat.Prime 5)), (Nat.totient_prime (by norm_num : Nat.Prime 19))]; try norm_num : (95 : ℕ).totient = 72)
  · dsimp; rw [Nat.totient_prime (by norm_num : Nat.Prime 97)]
  · dsimp; exact (by rw [show (99 : ℕ) = 9 * 11 by norm_num, Nat.totient_mul (by decide : Nat.Coprime 9 11), (by rw [show (9 : ℕ) = 3 ^ 2 by norm_num, Nat.totient_prime_pow (by norm_num : Nat.Prime 3) (by omega : 0 < 2)]; try norm_num : (9 : ℕ).totient = 6), (Nat.totient_prime (by norm_num : Nat.Prime 11))]; try norm_num : (99 : ℕ).totient = 60)
  · dsimp; exact (by rw [show (100 : ℕ) = 4 * 25 by norm_num, Nat.totient_mul (by decide : Nat.Coprime 4 25), (by rw [show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.totient_prime_pow (by norm_num : Nat.Prime 2) (by omega : 0 < 2)]; try norm_num : (4 : ℕ).totient = 2), (by rw [show (25 : ℕ) = 5 ^ 2 by norm_num, Nat.totient_prime_pow (by norm_num : Nat.Prime 5) (by omega : 0 < 2)]; try norm_num : (25 : ℕ).totient = 20)]; try norm_num : (100 : ℕ).totient = 40)
  · dsimp; exact (by rw [show (102 : ℕ) = 2 * 51 by norm_num, Nat.totient_mul (by decide : Nat.Coprime 2 51), (Nat.totient_prime (by norm_num : Nat.Prime 2)), (by rw [show (51 : ℕ) = 3 * 17 by norm_num, Nat.totient_mul (by decide : Nat.Coprime 3 17), (Nat.totient_prime (by norm_num : Nat.Prime 3)), (Nat.totient_prime (by norm_num : Nat.Prime 17))]; try norm_num : (51 : ℕ).totient = 32)]; try norm_num : (102 : ℕ).totient = 32)
  · dsimp; exact (by rw [show (108 : ℕ) = 4 * 27 by norm_num, Nat.totient_mul (by decide : Nat.Coprime 4 27), (by rw [show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.totient_prime_pow (by norm_num : Nat.Prime 2) (by omega : 0 < 2)]; try norm_num : (4 : ℕ).totient = 2), (by rw [show (27 : ℕ) = 3 ^ 3 by norm_num, Nat.totient_prime_pow (by norm_num : Nat.Prime 3) (by omega : 0 < 3)]; try norm_num : (27 : ℕ).totient = 18)]; try norm_num : (108 : ℕ).totient = 36)
  · dsimp; exact (by rw [show (111 : ℕ) = 3 * 37 by norm_num, Nat.totient_mul (by decide : Nat.Coprime 3 37), (Nat.totient_prime (by norm_num : Nat.Prime 3)), (Nat.totient_prime (by norm_num : Nat.Prime 37))]; try norm_num : (111 : ℕ).totient = 72)
  · dsimp; exact (by rw [show (112 : ℕ) = 16 * 7 by norm_num, Nat.totient_mul (by decide : Nat.Coprime 16 7), (by rw [show (16 : ℕ) = 2 ^ 4 by norm_num, Nat.totient_prime_pow (by norm_num : Nat.Prime 2) (by omega : 0 < 4)]; try norm_num : (16 : ℕ).totient = 8), (Nat.totient_prime (by norm_num : Nat.Prime 7))]; try norm_num : (112 : ℕ).totient = 48)
  · dsimp; exact (by rw [show (116 : ℕ) = 4 * 29 by norm_num, Nat.totient_mul (by decide : Nat.Coprime 4 29), (by rw [show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.totient_prime_pow (by norm_num : Nat.Prime 2) (by omega : 0 < 2)]; try norm_num : (4 : ℕ).totient = 2), (Nat.totient_prime (by norm_num : Nat.Prime 29))]; try norm_num : (116 : ℕ).totient = 56)
  · dsimp; exact (by rw [show (117 : ℕ) = 9 * 13 by norm_num, Nat.totient_mul (by decide : Nat.Coprime 9 13), (by rw [show (9 : ℕ) = 3 ^ 2 by norm_num, Nat.totient_prime_pow (by norm_num : Nat.Prime 3) (by omega : 0 < 2)]; try norm_num : (9 : ℕ).totient = 6), (Nat.totient_prime (by norm_num : Nat.Prime 13))]; try norm_num : (117 : ℕ).totient = 72)
  · dsimp; exact (by rw [show (120 : ℕ) = 8 * 15 by norm_num, Nat.totient_mul (by decide : Nat.Coprime 8 15), (by rw [show (8 : ℕ) = 2 ^ 3 by norm_num, Nat.totient_prime_pow (by norm_num : Nat.Prime 2) (by omega : 0 < 3)]; try norm_num : (8 : ℕ).totient = 4), (by rw [show (15 : ℕ) = 3 * 5 by norm_num, Nat.totient_mul (by decide : Nat.Coprime 3 5), (Nat.totient_prime (by norm_num : Nat.Prime 3)), (Nat.totient_prime (by norm_num : Nat.Prime 5))]; try norm_num : (15 : ℕ).totient = 8)]; try norm_num : (120 : ℕ).totient = 32)
  · dsimp; rw [show (121 : ℕ) = 11 ^ 2 by norm_num, Nat.totient_prime_pow (by norm_num : Nat.Prime 11) (by omega : 0 < 2)]; try norm_num
  · dsimp; exact (by rw [show (124 : ℕ) = 4 * 31 by norm_num, Nat.totient_mul (by decide : Nat.Coprime 4 31), (by rw [show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.totient_prime_pow (by norm_num : Nat.Prime 2) (by omega : 0 < 2)]; try norm_num : (4 : ℕ).totient = 2), (Nat.totient_prime (by norm_num : Nat.Prime 31))]; try norm_num : (124 : ℕ).totient = 60)
  · dsimp; exact (by rw [show (129 : ℕ) = 3 * 43 by norm_num, Nat.totient_mul (by decide : Nat.Coprime 3 43), (Nat.totient_prime (by norm_num : Nat.Prime 3)), (Nat.totient_prime (by norm_num : Nat.Prime 43))]; try norm_num : (129 : ℕ).totient = 84)
  · dsimp; exact (by rw [show (132 : ℕ) = 4 * 33 by norm_num, Nat.totient_mul (by decide : Nat.Coprime 4 33), (by rw [show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.totient_prime_pow (by norm_num : Nat.Prime 2) (by omega : 0 < 2)]; try norm_num : (4 : ℕ).totient = 2), (by rw [show (33 : ℕ) = 3 * 11 by norm_num, Nat.totient_mul (by decide : Nat.Coprime 3 11), (Nat.totient_prime (by norm_num : Nat.Prime 3)), (Nat.totient_prime (by norm_num : Nat.Prime 11))]; try norm_num : (33 : ℕ).totient = 20)]; try norm_num : (132 : ℕ).totient = 40)
  · dsimp; exact (by rw [show (134 : ℕ) = 2 * 67 by norm_num, Nat.totient_mul (by decide : Nat.Coprime 2 67), (Nat.totient_prime (by norm_num : Nat.Prime 2)), (Nat.totient_prime (by norm_num : Nat.Prime 67))]; try norm_num : (134 : ℕ).totient = 66)
  · dsimp; exact (by rw [show (136 : ℕ) = 8 * 17 by norm_num, Nat.totient_mul (by decide : Nat.Coprime 8 17), (by rw [show (8 : ℕ) = 2 ^ 3 by norm_num, Nat.totient_prime_pow (by norm_num : Nat.Prime 2) (by omega : 0 < 3)]; try norm_num : (8 : ℕ).totient = 4), (Nat.totient_prime (by norm_num : Nat.Prime 17))]; try norm_num : (136 : ℕ).totient = 64)
  · dsimp; rw [Nat.totient_prime (by norm_num : Nat.Prime 139)]
  · dsimp; exact (by rw [show (143 : ℕ) = 11 * 13 by norm_num, Nat.totient_mul (by decide : Nat.Coprime 11 13), (Nat.totient_prime (by norm_num : Nat.Prime 11)), (Nat.totient_prime (by norm_num : Nat.Prime 13))]; try norm_num : (143 : ℕ).totient = 120)
  · dsimp; exact (by rw [show (168 : ℕ) = 8 * 21 by norm_num, Nat.totient_mul (by decide : Nat.Coprime 8 21), (by rw [show (8 : ℕ) = 2 ^ 3 by norm_num, Nat.totient_prime_pow (by norm_num : Nat.Prime 2) (by omega : 0 < 3)]; try norm_num : (8 : ℕ).totient = 4), (by rw [show (21 : ℕ) = 3 * 7 by norm_num, Nat.totient_mul (by decide : Nat.Coprime 3 7), (Nat.totient_prime (by norm_num : Nat.Prime 3)), (Nat.totient_prime (by norm_num : Nat.Prime 7))]; try norm_num : (21 : ℕ).totient = 12)]; try norm_num : (168 : ℕ).totient = 48)
  · dsimp; exact (by rw [show (212 : ℕ) = 4 * 53 by norm_num, Nat.totient_mul (by decide : Nat.Coprime 4 53), (by rw [show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.totient_prime_pow (by norm_num : Nat.Prime 2) (by omega : 0 < 2)]; try norm_num : (4 : ℕ).totient = 2), (Nat.totient_prime (by norm_num : Nat.Prime 53))]; try norm_num : (212 : ℕ).totient = 104)

private def phiPairs : List (ℕ × ℕ) := phiList0 ++ phiList1 ++ phiList2

private lemma phiPairs_ok : ∀ p ∈ phiPairs, p.1.totient = p.2 := by
  intro p hp
  simp only [phiPairs, List.mem_append] at hp
  rcases hp with (h | h) | h
  · exact phiList0_ok p h
  · exact phiList1_ok p h
  · exact phiList2_ok p h

private def wit0 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(0, 0, 0, 0, 0, 0), (0, 0, 0, 0, 0, 0), (0, 0, 0, 0, 0, 0), (0, 0, 0, 0, 0, 0), (0, 0, 0, 0, 0, 0), (0, 0, 0, 0, 0, 0), (0, 0, 0, 0, 0, 0), (4, 3, 2, 2, 3, 4), (0, 0, 0, 0, 0, 0), (0, 0, 0, 0, 0, 0), (8, 3, 1, 4, 3, 2), (6, 5, 4, 4, 5, 6), (0, 0, 0, 0, 0, 0), (0, 0, 0, 0, 0, 0), (6, 5, 4, 2, 3, 4), (12, 5, 2, 8, 7, 6), (15, 4, 1, 12, 5, 2), (15, 4, 1, 12, 7, 4), (12, 5, 2, 6, 5, 4), (8, 9, 10, 3, 5, 8), (12, 7, 4, 3, 7, 16), (6, 7, 8, 1, 3, 8), (12, 7, 4, 8, 7, 6), (12, 11, 10, 10, 11, 12), (0, 0, 0, 0, 0, 0), (24, 5, 1, 20, 9, 4), (24, 5, 1, 10, 9, 8), (24, 7, 2, 20, 11, 6), (24, 7, 2, 20, 9, 4), (20, 11, 6, 4, 9, 20), (24, 7, 2, 20, 9, 4), (15, 11, 8, 14, 15, 16), (20, 9, 4, 4, 7, 12), (0, 0, 0, 0, 0, 0), (20, 11, 6, 12, 11, 10), (30, 11, 4, 28, 13, 6), (35, 6, 1, 21, 13, 8), (35, 6, 1, 28, 13, 6), (30, 11, 4, 20, 11, 6), (20, 19, 18, 15, 11, 8), (30, 11, 4, 14, 13, 12), (21, 13, 8, 2, 7, 24), (30, 11, 4, 28, 13, 6), (40, 9, 2, 30, 19, 12), (40, 9, 2, 28, 15, 8), (24, 17, 12, 21, 13, 8), (40, 9, 2, 28, 13, 6), (42, 13, 4, 36, 19, 10), (28, 15, 8, 14, 15, 16), (0, 0, 0, 0, 0, 0), (48, 7, 1, 42, 13, 4)]
private def wit1 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(36, 17, 8, 30, 19, 12), (42, 13, 4, 36, 17, 8), (5, 9, 16, 4, 13, 42), (42, 13, 4, 16, 17, 18), (48, 17, 6, 44, 21, 10), (39, 25, 16, 36, 17, 8), (48, 17, 6, 44, 23, 12), (36, 19, 10, 30, 19, 12), (30, 29, 28, 28, 29, 30), (45, 19, 8, 36, 17, 8), (56, 15, 4, 45, 19, 8), (48, 17, 6, 21, 29, 40), (60, 11, 2, 32, 31, 30), (63, 8, 1, 60, 11, 2), (63, 8, 1, 52, 25, 12), (60, 11, 2, 56, 15, 4), (60, 19, 6, 42, 29, 20), (56, 15, 4, 18, 19, 20), (60, 19, 6, 45, 19, 8), (55, 21, 8, 44, 23, 12), (55, 21, 8, 39, 25, 16), (44, 23, 12, 30, 19, 12), (52, 25, 12, 48, 31, 20), (60, 19, 6, 35, 29, 24), (55, 21, 8, 45, 19, 8), (21, 29, 40, 11, 23, 48), (72, 17, 4, 60, 31, 16), (60, 19, 6, 52, 25, 12), (55, 21, 8, 40, 31, 24), (72, 17, 4, 52, 25, 12), (80, 9, 1, 66, 23, 8), (80, 9, 1, 72, 17, 4), (70, 29, 12, 42, 41, 40), (72, 17, 4, 26, 27, 28), (68, 33, 16, 55, 21, 8), (66, 23, 8, 51, 35, 24), (84, 13, 2, 68, 35, 18), (84, 13, 2, 52, 25, 12), (60, 41, 28, 40, 41, 42), (84, 13, 2, 66, 23, 8), (70, 29, 12, 44, 45, 46), (60, 31, 16, 57, 37, 24), (80, 31, 12, 78, 25, 8), (78, 25, 8, 60, 31, 16), (90, 19, 4, 88, 23, 6), (70, 29, 12, 66, 23, 8), (88, 23, 6, 42, 41, 40), (90, 19, 4, 78, 25, 8), (39, 25, 16, 24, 31, 40), (99, 10, 1, 90, 19, 4), (99, 10, 1, 80, 31, 12)]
private def wit2 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(90, 19, 4, 88, 23, 6), (76, 37, 18, 51, 35, 24), (26, 25, 24, 12, 23, 44), (70, 41, 24, 35, 29, 24), (91, 27, 8, 88, 23, 6), (96, 31, 10, 91, 27, 8), (80, 31, 12, 78, 25, 8), (84, 41, 20, 76, 39, 20), (40, 31, 24, 34, 35, 36), (104, 25, 6, 91, 27, 8), (95, 39, 16, 77, 43, 24), (104, 25, 6, 57, 37, 24), (76, 37, 18, 48, 31, 20), (112, 15, 2, 110, 21, 4), (112, 15, 2, 80, 31, 12), (84, 41, 20, 42, 41, 40), (112, 15, 2, 110, 21, 4), (60, 59, 58, 58, 59, 60), (110, 21, 4, 105, 29, 8), (120, 11, 1, 105, 29, 8), (120, 11, 1, 110, 21, 4), (102, 35, 12, 62, 61, 60), (66, 43, 28, 42, 41, 40), (105, 29, 8, 35, 29, 24), (76, 39, 20, 75, 49, 32), (114, 37, 12, 95, 39, 16), (102, 35, 12, 87, 59, 40), (105, 29, 8, 95, 39, 16), (102, 35, 12, 84, 43, 22), (92, 47, 24, 64, 65, 66), (30, 31, 32, 20, 31, 48), (77, 43, 24, 69, 47, 32), (93, 61, 40, 84, 41, 20), (120, 31, 8, 114, 37, 12), (120, 31, 8, 34, 33, 32), (132, 23, 4, 108, 55, 28), (102, 35, 12, 92, 45, 22), (105, 41, 16, 100, 49, 24), (132, 23, 4, 120, 31, 8), (84, 55, 36, 78, 53, 36), (132, 23, 4, 114, 37, 12), (95, 39, 16, 75, 49, 32), (143, 12, 1, 132, 23, 4), (143, 12, 1, 120, 49, 20), (38, 37, 36, 30, 41, 56), (144, 17, 2, 140, 29, 6), (144, 17, 2, 93, 61, 40), (140, 29, 6, 77, 43, 24), (144, 17, 2, 120, 31, 8), (136, 33, 8, 66, 65, 64), (136, 33, 8, 117, 53, 24)]
private def wit3 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(140, 41, 12, 120, 49, 20), (140, 29, 6, 78, 53, 36), (138, 47, 16, 130, 51, 20), (136, 33, 8, 117, 53, 24), (58, 59, 60, 14, 41, 120), (140, 29, 6, 84, 55, 36), (80, 79, 78, 42, 55, 72), (136, 33, 8, 119, 69, 40), (156, 25, 4, 140, 41, 12), (117, 53, 24, 92, 47, 24), (152, 39, 10, 130, 51, 20), (156, 25, 4, 120, 49, 20), (126, 55, 24, 105, 41, 16), (156, 25, 4, 140, 41, 12), (160, 31, 6, 154, 43, 12), (156, 25, 4, 153, 35, 8), (168, 13, 1, 160, 31, 6), (168, 13, 1, 138, 47, 16), (126, 55, 24, 102, 67, 44), (138, 47, 16, 100, 49, 24), (153, 35, 8, 120, 79, 52), (160, 31, 6, 152, 39, 10), (156, 53, 18, 154, 43, 12), (140, 41, 12, 111, 73, 48), (153, 35, 8, 140, 71, 36), (160, 31, 6, 138, 47, 16), (168, 41, 10, 90, 89, 88), (154, 43, 12, 145, 59, 24), (126, 71, 40, 104, 79, 60), (154, 43, 12, 150, 49, 16), (180, 19, 2, 156, 53, 18), (180, 19, 2, 150, 49, 16), (148, 73, 36, 74, 73, 72), (180, 19, 2, 171, 37, 8), (182, 27, 4, 171, 37, 8), (124, 63, 32, 115, 91, 72), (117, 53, 24, 69, 47, 32), (182, 27, 4, 168, 41, 10), (171, 37, 8, 94, 95, 96), (182, 27, 4, 124, 63, 32), (132, 89, 60, 93, 61, 40), (182, 27, 4, 156, 53, 18), (171, 37, 8, 168, 55, 18), (195, 14, 1, 154, 43, 12), (195, 14, 1, 184, 47, 12), (150, 49, 16, 138, 47, 16), (174, 59, 20, 170, 69, 28), (155, 61, 24, 132, 65, 32), (171, 37, 8, 145, 59, 24), (68, 67, 66, 66, 65, 64), (140, 71, 36, 104, 79, 60)]
private def wit4 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(126, 55, 24, 124, 63, 32), (190, 39, 8, 184, 47, 12), (190, 39, 8, 189, 55, 16), (174, 59, 20, 164, 83, 42), (126, 71, 40, 84, 71, 60), (180, 71, 28, 132, 89, 60), (190, 39, 8, 184, 47, 12), (204, 35, 6, 186, 61, 20), (184, 47, 12, 132, 65, 32), (204, 35, 6, 200, 49, 12), (190, 39, 8, 140, 71, 36), (210, 29, 4, 192, 65, 22), (140, 71, 36, 129, 85, 56), (145, 59, 24, 105, 71, 48), (210, 29, 4, 204, 35, 6), (186, 61, 20, 164, 81, 40), (210, 29, 4, 203, 57, 16), (200, 49, 12, 189, 55, 16), (210, 29, 4, 204, 35, 6), (220, 21, 2, 189, 55, 16), (220, 21, 2, 174, 59, 20), (224, 15, 1, 210, 41, 8), (224, 15, 1, 220, 21, 2), (204, 67, 22, 180, 91, 46), (200, 49, 12, 176, 65, 24), (189, 55, 16, 145, 59, 24), (210, 41, 8, 186, 61, 20), (170, 101, 60, 156, 79, 40), (187, 67, 24, 176, 65, 24), (155, 61, 24, 112, 111, 110), (210, 41, 8, 132, 65, 32), (228, 37, 6, 203, 57, 16), (200, 49, 12, 186, 61, 20), (228, 37, 6, 203, 57, 16), (192, 65, 22, 180, 71, 28), (208, 79, 30, 198, 89, 40), (210, 41, 8, 174, 59, 20), (172, 87, 44, 112, 97, 84), (228, 37, 6, 200, 49, 12), (203, 57, 16, 187, 67, 24), (156, 79, 40, 124, 63, 32), (240, 31, 4, 210, 71, 24), (231, 43, 8, 228, 37, 6), (234, 53, 12, 231, 43, 8), (240, 31, 4, 207, 91, 40), (210, 71, 24, 189, 55, 16), (240, 31, 4, 204, 67, 22), (240, 49, 10, 231, 43, 8), (240, 31, 4, 186, 61, 20), (198, 89, 40, 188, 95, 48), (176, 65, 24, 159, 107, 72)]
private def wit5 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(234, 53, 12, 231, 43, 8), (255, 16, 1, 205, 81, 32), (255, 16, 1, 222, 73, 24), (172, 85, 42, 126, 71, 40), (198, 109, 60, 195, 79, 32), (234, 53, 12, 176, 65, 24), (231, 43, 8, 222, 73, 24), (240, 49, 10, 234, 53, 12), (238, 69, 20, 203, 57, 16), (172, 87, 44, 164, 81, 40), (252, 55, 12, 248, 63, 16), (210, 71, 24, 176, 65, 24), (264, 23, 2, 230, 91, 36), (264, 23, 2, 253, 45, 8), (253, 45, 8, 205, 81, 32), (264, 23, 2, 234, 53, 12), (260, 51, 10, 238, 69, 20), (180, 89, 44, 60, 79, 104), (253, 45, 8, 252, 55, 12), (222, 73, 24, 180, 91, 46), (246, 83, 28, 198, 109, 60), (234, 53, 12, 165, 109, 72), (272, 33, 4, 253, 45, 8), (252, 55, 12, 222, 73, 24), (140, 139, 138, 111, 73, 48), (272, 33, 4, 252, 55, 12), (264, 65, 16, 152, 113, 84), (272, 33, 4, 260, 51, 10), (253, 45, 8, 220, 89, 36), (272, 33, 4, 195, 131, 88), (252, 71, 20, 205, 81, 32), (247, 77, 24, 245, 99, 40), (280, 41, 6, 258, 85, 28), (252, 55, 12, 248, 63, 16), (288, 17, 1, 280, 41, 6), (288, 17, 1, 217, 125, 72), (276, 47, 8, 198, 109, 60), (276, 47, 8, 247, 77, 24), (230, 91, 36, 212, 107, 54), (280, 41, 6, 252, 55, 12), (264, 89, 30, 260, 79, 24), (276, 47, 8, 264, 65, 16), (236, 119, 60, 224, 127, 72), (280, 41, 6, 264, 65, 16), (280, 71, 18, 260, 79, 24), (276, 47, 8, 245, 99, 40)]

private lemma wit0_ok : ∀ i : Fin 51,
    let n := 0 + i.val
    let w := wit0.getD i.val (0, 0, 0, 0, 0, 0)
    n ∈ ({0, 1, 2, 3, 6} : Finset ℕ) ∨
    n ∈ ({4, 5, 8, 9, 12, 13, 24, 33, 49} : Finset ℕ) ∨
    (1 ≤ w.1 ∧ w.1 < n ∧ 1 ≤ w.2.2.2.1 ∧ w.2.2.2.1 < n ∧ w.1 ≠ w.2.2.2.1 ∧
     (n - w.1, w.2.2.1) ∈ phiPairs ∧
     w.2.1 * w.2.1 = w.1 * w.2.2.1 + 1 ∧
     (n - w.2.2.2.1, w.2.2.2.2.2) ∈ phiPairs ∧
     w.2.2.2.2.1 * w.2.2.2.2.1 = w.2.2.2.1 * w.2.2.2.2.2 + 1) := by
  decide
private lemma wit1_ok : ∀ i : Fin 51,
    let n := 51 + i.val
    let w := wit1.getD i.val (0, 0, 0, 0, 0, 0)
    n ∈ ({0, 1, 2, 3, 6} : Finset ℕ) ∨
    n ∈ ({4, 5, 8, 9, 12, 13, 24, 33, 49} : Finset ℕ) ∨
    (1 ≤ w.1 ∧ w.1 < n ∧ 1 ≤ w.2.2.2.1 ∧ w.2.2.2.1 < n ∧ w.1 ≠ w.2.2.2.1 ∧
     (n - w.1, w.2.2.1) ∈ phiPairs ∧
     w.2.1 * w.2.1 = w.1 * w.2.2.1 + 1 ∧
     (n - w.2.2.2.1, w.2.2.2.2.2) ∈ phiPairs ∧
     w.2.2.2.2.1 * w.2.2.2.2.1 = w.2.2.2.1 * w.2.2.2.2.2 + 1) := by
  decide
private lemma wit2_ok : ∀ i : Fin 51,
    let n := 102 + i.val
    let w := wit2.getD i.val (0, 0, 0, 0, 0, 0)
    n ∈ ({0, 1, 2, 3, 6} : Finset ℕ) ∨
    n ∈ ({4, 5, 8, 9, 12, 13, 24, 33, 49} : Finset ℕ) ∨
    (1 ≤ w.1 ∧ w.1 < n ∧ 1 ≤ w.2.2.2.1 ∧ w.2.2.2.1 < n ∧ w.1 ≠ w.2.2.2.1 ∧
     (n - w.1, w.2.2.1) ∈ phiPairs ∧
     w.2.1 * w.2.1 = w.1 * w.2.2.1 + 1 ∧
     (n - w.2.2.2.1, w.2.2.2.2.2) ∈ phiPairs ∧
     w.2.2.2.2.1 * w.2.2.2.2.1 = w.2.2.2.1 * w.2.2.2.2.2 + 1) := by
  decide
private lemma wit3_ok : ∀ i : Fin 51,
    let n := 153 + i.val
    let w := wit3.getD i.val (0, 0, 0, 0, 0, 0)
    n ∈ ({0, 1, 2, 3, 6} : Finset ℕ) ∨
    n ∈ ({4, 5, 8, 9, 12, 13, 24, 33, 49} : Finset ℕ) ∨
    (1 ≤ w.1 ∧ w.1 < n ∧ 1 ≤ w.2.2.2.1 ∧ w.2.2.2.1 < n ∧ w.1 ≠ w.2.2.2.1 ∧
     (n - w.1, w.2.2.1) ∈ phiPairs ∧
     w.2.1 * w.2.1 = w.1 * w.2.2.1 + 1 ∧
     (n - w.2.2.2.1, w.2.2.2.2.2) ∈ phiPairs ∧
     w.2.2.2.2.1 * w.2.2.2.2.1 = w.2.2.2.1 * w.2.2.2.2.2 + 1) := by
  decide
private lemma wit4_ok : ∀ i : Fin 51,
    let n := 204 + i.val
    let w := wit4.getD i.val (0, 0, 0, 0, 0, 0)
    n ∈ ({0, 1, 2, 3, 6} : Finset ℕ) ∨
    n ∈ ({4, 5, 8, 9, 12, 13, 24, 33, 49} : Finset ℕ) ∨
    (1 ≤ w.1 ∧ w.1 < n ∧ 1 ≤ w.2.2.2.1 ∧ w.2.2.2.1 < n ∧ w.1 ≠ w.2.2.2.1 ∧
     (n - w.1, w.2.2.1) ∈ phiPairs ∧
     w.2.1 * w.2.1 = w.1 * w.2.2.1 + 1 ∧
     (n - w.2.2.2.1, w.2.2.2.2.2) ∈ phiPairs ∧
     w.2.2.2.2.1 * w.2.2.2.2.1 = w.2.2.2.1 * w.2.2.2.2.2 + 1) := by
  decide
private lemma wit5_ok : ∀ i : Fin 46,
    let n := 255 + i.val
    let w := wit5.getD i.val (0, 0, 0, 0, 0, 0)
    n ∈ ({0, 1, 2, 3, 6} : Finset ℕ) ∨
    n ∈ ({4, 5, 8, 9, 12, 13, 24, 33, 49} : Finset ℕ) ∨
    (1 ≤ w.1 ∧ w.1 < n ∧ 1 ≤ w.2.2.2.1 ∧ w.2.2.2.1 < n ∧ w.1 ≠ w.2.2.2.1 ∧
     (n - w.1, w.2.2.1) ∈ phiPairs ∧
     w.2.1 * w.2.1 = w.1 * w.2.2.1 + 1 ∧
     (n - w.2.2.2.1, w.2.2.2.2.2) ∈ phiPairs ∧
     w.2.2.2.2.1 * w.2.2.2.2.1 = w.2.2.2.1 * w.2.2.2.2.2 + 1) := by
  decide

private lemma a_ne_one_of_zero_set {n : ℕ} (hn : n ∈ ({0, 1, 2, 3, 6} : Finset ℕ)) :
    OeisA234246.a n ≠ 1 := by
  fin_cases hn <;> decide

private lemma two_le_a {n k1 r1 ph1 k2 r2 ph2 : ℕ}
    (hk1a : 1 ≤ k1) (hk1b : k1 < n) (hk2a : 1 ≤ k2) (hk2b : k2 < n) (hne : k1 ≠ k2)
    (hph1 : (n - k1).totient = ph1) (hr1 : r1 * r1 = k1 * ph1 + 1)
    (hph2 : (n - k2).totient = ph2) (hr2 : r2 * r2 = k2 * ph2 + 1) :
    2 ≤ OeisA234246.a n := by
  unfold OeisA234246.a
  let f : ℕ → ℕ := fun k =>
    let m := k * (n - k).totient + 1
    if ∃ r ≤ m, r * r = m then 1 else 0
  have hsub : ({k1, k2} : Finset ℕ) ⊆ Finset.Ico 1 n := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> simp [Finset.mem_Ico] <;> omega
  have hle : ({k1, k2} : Finset ℕ).sum f ≤ (Finset.Ico 1 n).sum f :=
    Finset.sum_le_sum_of_subset hsub
  have hf1 : f k1 = 1 := by
    simp only [f, hph1]
    rw [if_pos ⟨r1, by nlinarith, hr1⟩]
  have hf2 : f k2 = 1 := by
    simp only [f, hph2]
    rw [if_pos ⟨r2, by nlinarith, hr2⟩]
  calc 2 = f k1 + f k2 := by rw [hf1, hf2]
    _ = ({k1, k2} : Finset ℕ).sum f := (Finset.sum_pair hne).symm
    _ ≤ (Finset.Ico 1 n).sum f := hle

private lemma step_from_chunk (n : ℕ) (ha : OeisA234246.a n = 1)
    {w : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ}
    (hc : n ∈ ({0, 1, 2, 3, 6} : Finset ℕ) ∨
      n ∈ ({4, 5, 8, 9, 12, 13, 24, 33, 49} : Finset ℕ) ∨
      (1 ≤ w.1 ∧ w.1 < n ∧ 1 ≤ w.2.2.2.1 ∧ w.2.2.2.1 < n ∧ w.1 ≠ w.2.2.2.1 ∧
       (n - w.1, w.2.2.1) ∈ phiPairs ∧
       w.2.1 * w.2.1 = w.1 * w.2.2.1 + 1 ∧
       (n - w.2.2.2.1, w.2.2.2.2.2) ∈ phiPairs ∧
       w.2.2.2.2.1 * w.2.2.2.2.1 = w.2.2.2.1 * w.2.2.2.2.2 + 1)) :
    n ∈ ({4, 5, 8, 9, 12, 13, 24, 33, 49} : Finset ℕ) := by
  rcases hc with hz | hexc | ⟨hk1a, hk1b, hk2a, hk2b, hne, hph1, hr1, hph2, hr2⟩
  · exact absurd ha (a_ne_one_of_zero_set hz)
  · exact hexc
  · have h2 := two_le_a hk1a hk1b hk2a hk2b hne (phiPairs_ok _ hph1) hr1 (phiPairs_ok _ hph2) hr2
    omega

theorem OMA.solution : OMA.R_OeisA234246_conjecture_2_R1_H2_R1.H1 := by
  intro n hn ha
  have hsplit : n < 51 ∨ (51 ≤ n ∧ n < 102) ∨ (102 ≤ n ∧ n < 153) ∨
      (153 ≤ n ∧ n < 204) ∨ (204 ≤ n ∧ n < 255) ∨ (255 ≤ n ∧ n ≤ 300) := by omega
  rcases hsplit with h0 | ⟨h1a, h1b⟩ | ⟨h2a, h2b⟩ | ⟨h3a, h3b⟩ | ⟨h4a, h4b⟩ | ⟨h5a, h5b⟩
  · have h := wit0_ok ⟨n, h0⟩; dsimp only at h; rw [show 0 + n = n by omega] at h; exact step_from_chunk n ha h
  · have h := wit1_ok ⟨n - 51, by omega⟩; dsimp only at h; rw [show 51 + (n - 51) = n by omega] at h; exact step_from_chunk n ha h
  · have h := wit2_ok ⟨n - 102, by omega⟩; dsimp only at h; rw [show 102 + (n - 102) = n by omega] at h; exact step_from_chunk n ha h
  · have h := wit3_ok ⟨n - 153, by omega⟩; dsimp only at h; rw [show 153 + (n - 153) = n by omega] at h; exact step_from_chunk n ha h
  · have h := wit4_ok ⟨n - 204, by omega⟩; dsimp only at h; rw [show 204 + (n - 204) = n by omega] at h; exact step_from_chunk n ha h
  · have h := wit5_ok ⟨n - 255, by omega⟩; dsimp only at h; rw [show 255 + (n - 255) = n by omega] at h; exact step_from_chunk n ha h
