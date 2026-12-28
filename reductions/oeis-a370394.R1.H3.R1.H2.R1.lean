import OMAReductions.R_oeis_a370394_R1_H3_R1

-- Reduction oeis-a370394.R1.H3.R1.H2.R1 of step oeis-a370394.R1.H3.R1.H2
-- Source: https://oeis.org/A370394
-- Credit: @keiichisince1986-bot
-- Credit: @Cameron-Lyons
-- Lifts q modulo 6561 = 2187 * 3 (modulus 28697814 = 2 * 3^15), eliminating
-- 3966 of 4374 residue classes (90.67%) within at most 25 steps:
-- r = 3447: 1840/2187 eliminated (173 + 174 surviving mod 2187)
-- r = 1989: 2126/2187 eliminated (61 surviving mod 2187)

namespace OMA.R_oeis_a370394_R1_H3_R1_H2_R1

open OMA.S_oeis_a370394

private def drops (A B : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, a, b => decide (a ≤ A ∧ b < B)
  | fuel + 1, a, b =>
    if a ≤ A ∧ b < B then true
    else if a % 2 ≠ 0 then false
    else if b % 2 = 1 then drops A B fuel (5 * a) (5 * b + 1)
    else if a % 3 = 0 then drops A B fuel (a / 3) (b / 3)
    else false

private theorem drops_sound (A B u : ℕ) :
    ∀ fuel a b, drops A B fuel a b = true →
    ∃ k ≤ fuel, f^[k] (a * u + b) < A * u + B := by
  intro fuel
  induction fuel with
  | zero =>
    intro a b h
    simp [drops] at h
    exact ⟨0, le_rfl, Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right u h.1) h.2⟩
  | succ fuel ih =>
    intro a b h
    simp only [drops] at h
    split at h
    · rename_i hsmall
      exact ⟨0, Nat.zero_le _, Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right u hsmall.1) hsmall.2⟩
    split at h
    · contradiction
    rename_i ha
    have heven : (a * u + b) % 2 = b % 2 := by
      rw [Nat.add_mod, Nat.mul_mod, show a % 2 = 0 by omega]
      simp
    split at h
    · rename_i hb
      obtain ⟨k, hk, hlt⟩ := ih _ _ h
      refine ⟨k + 1, by omega, ?_⟩
      rw [Function.iterate_succ_apply, f, if_pos (heven.trans hb)]
      convert hlt using 2
      ring
    split at h
    · rename_i ha3
      obtain ⟨k, hk, hlt⟩ := ih _ _ h
      refine ⟨k + 1, by omega, ?_⟩
      have haeq : 3 * (a / 3) = a := by omega
      have hdiv : (a * u + b) / 3 = (a / 3) * u + b / 3 := by
        calc
          _ = (b + 3 * ((a / 3) * u)) / 3 := by
            congr 1
            rw [← Nat.mul_assoc, haeq, Nat.add_comm]
          _ = _ := by
            rw [Nat.add_mul_div_left _ _ (by decide : 0 < 3), Nat.add_comm]
      rw [Function.iterate_succ_apply, f, if_neg (by omega), hdiv]
      exact hlt
    · contradiction

private def drops3 (r q0 : ℕ) : Bool :=
  let m := 28697814
  let b0 := 4374 * q0 + r
  let b1 := 4374 * (2187 + q0) + r
  let b2 := 4374 * (4374 + q0) + r
  drops m b0 25 m b0 && drops m b1 25 m b1 && drops m b2 25 m b2

private theorem drops3_sound (r q : ℕ) (h : drops3 r (q % 2187) = true) :
    ∃ k : ℕ, f^[k] (4374 * q + r) < 4374 * q + r := by
  simp only [drops3, Bool.and_eq_true] at h
  rcases h with ⟨⟨h0, h1⟩, h2⟩
  let q0 := q % 2187
  let c := (q / 2187) % 3
  let u := q / 6561
  have hc : c = 0 ∨ c = 1 ∨ c = 2 := by omega
  rcases hc with hc0 | hc1 | hc2
  · obtain ⟨k, _, hk⟩ := drops_sound 28697814 (4374 * q0 + r) u 25 28697814 (4374 * q0 + r) h0
    have heq : 28697814 * u + (4374 * q0 + r) = 4374 * q + r := by dsimp [q0, c, u] at *; omega
    exact ⟨k, heq ▸ hk⟩
  · obtain ⟨k, _, hk⟩ := drops_sound 28697814 (4374 * (2187 + q0) + r) u 25 28697814 (4374 * (2187 + q0) + r) h1
    have heq : 28697814 * u + (4374 * (2187 + q0) + r) = 4374 * q + r := by dsimp [q0, c, u] at *; omega
    exact ⟨k, heq ▸ hk⟩
  · obtain ⟨k, _, hk⟩ := drops_sound 28697814 (4374 * (4374 + q0) + r) u 25 28697814 (4374 * (4374 + q0) + r) h2
    have heq : 28697814 * u + (4374 * (4374 + q0) + r) = 4374 * q + r := by dsimp [q0, c, u] at *; omega
    exact ⟨k, heq ▸ hk⟩

private def checkTree (r mask : ℕ) : ℕ → ℕ → Bool
  | 0, q0 => decide (2187 ≤ q0) || mask.testBit q0 || drops3 r q0
  | d + 1, q0 => checkTree r mask d q0 && checkTree r mask d (q0 + 2 ^ d)

private theorem checkTree_sound (r mask : ℕ) :
    ∀ d q0, checkTree r mask d q0 = true →
    ∀ q, q0 ≤ q → q < q0 + 2 ^ d → q < 2187 → mask.testBit q = false → drops3 r q = true := by
  intro d
  induction d with
  | zero =>
    intro q0 h q hlo hhi hlt hbit
    have hq : q = q0 := by omega
    subst hq
    simp only [checkTree, Bool.or_eq_true, decide_eq_true_eq] at h
    rw [hbit] at h
    rcases h with (hge | hfalse) | hd
    · omega
    · exact False.elim (Bool.false_ne_true hfalse)
    · exact hd
  | succ d ih =>
    intro q0 h q hlo hhi hlt hbit
    simp only [checkTree, Bool.and_eq_true] at h
    have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
    by_cases hmid : q < q0 + 2 ^ d
    · exact ih q0 h.1 q hlo hmid hlt hbit
    · exact ih (q0 + 2 ^ d) h.2 q (by omega) (by omega) hlt hbit

private def listMask : List ℕ → ℕ
  | [] => 0
  | x :: xs => (1 <<< x) ||| listMask xs

private theorem mem_of_testBit_listMask :
    ∀ (E : List ℕ) (q : ℕ), (listMask E).testBit q = true → q ∈ E
  | [], q, h => by simp [listMask] at h
  | x :: xs, q, h => by
    simp only [listMask, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with hx | hxs
    · rw [Nat.testBit_shiftLeft] at hx
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hx
      have h0 : q - x = 0 := by
        cases hqx : q - x with
        | zero => rfl
        | succ k =>
          rw [hqx] at hx
          have hfalse : Nat.testBit 1 (k + 1) = false := by
            rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
            have hpow : 1 < 2 ^ (k + 1) := by
              rw [Nat.pow_succ]
              have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
              omega
            rw [Nat.div_eq_of_lt hpow]
            rfl
          rw [hfalse] at hx
          exact False.elim (Bool.false_ne_true hx.2)
      have hqx_eq : q = x := by omega
      exact hqx_eq ▸ List.mem_cons_self
    · exact List.mem_cons_of_mem x (mem_of_testBit_listMask xs q hxs)

private def EB1 : List ℕ :=
  [
    4, 13, 22, 24, 33, 35, 37, 40, 46, 49, 51, 53, 58, 67, 73, 76, 78, 80,
    82, 84, 86, 90, 100, 103, 112, 127, 133, 139, 157, 161, 193, 196, 211, 223, 229, 231,
    233, 238, 242, 247, 259, 265, 269, 274, 278, 280, 294, 296, 301, 304, 310, 319, 321, 323,
    327, 329, 335, 340, 343, 346, 357, 370, 373, 376, 382, 385, 400, 402, 406, 412, 421, 438,
    451, 454, 466, 472, 474, 476, 481, 483, 487, 490, 508, 510, 519, 520, 523, 526, 532, 535,
    539, 544, 547, 553, 559, 562, 564, 566, 568, 572, 576, 601, 602, 613, 618, 634, 643, 645,
    647, 651, 655, 667, 670, 682, 683, 694, 697, 699, 700, 706, 709, 715, 719, 724, 728, 732,
    742, 748, 751, 753, 755, 764, 769, 780, 781, 787, 790, 796, 798, 802, 805, 807, 809, 813,
    814, 819, 821, 829, 832, 847, 856, 859, 862, 863, 868, 879, 886, 888, 890, 895, 896, 898,
    928, 937, 940, 944, 952, 960, 967, 976, 977, 994, 996
  ]

private def EB2 : List ℕ :=
  [
    998, 1003, 1009, 1012, 1025, 1030, 1039, 1043, 1045, 1048, 1050, 1052, 1058, 1062, 1064, 1099, 1102, 1114,
    1120, 1124, 1129, 1133, 1150, 1156, 1183, 1192, 1195, 1201, 1205, 1210, 1212, 1222, 1228, 1237, 1241, 1248,
    1261, 1264, 1273, 1276, 1282, 1291, 1293, 1295, 1297, 1303, 1307, 1320, 1336, 1342, 1345, 1363, 1369, 1372,
    1374, 1384, 1386, 1399, 1401, 1411, 1417, 1423, 1426, 1435, 1438, 1450, 1453, 1457, 1467, 1471, 1480, 1482,
    1489, 1493, 1498, 1509, 1516, 1525, 1531, 1534, 1536, 1538, 1542, 1548, 1558, 1561, 1565, 1585, 1591, 1597,
    1600, 1606, 1615, 1619, 1631, 1636, 1642, 1646, 1669, 1678, 1681, 1689, 1696, 1698, 1705, 1712, 1714, 1723,
    1727, 1732, 1734, 1738, 1747, 1750, 1754, 1759, 1768, 1777, 1779, 1781, 1783, 1787, 1793, 1828, 1831, 1843,
    1858, 1879, 1897, 1912, 1924, 1930, 1934, 1939, 1941, 1943, 1966, 1975, 1977, 1979, 1990, 1993, 1995, 2002,
    2005, 2011, 2020, 2022, 2024, 2026, 2028, 2038, 2044, 2047, 2071, 2077, 2083, 2086, 2092, 2101, 2103, 2113,
    2119, 2122, 2128, 2140, 2152, 2155, 2164, 2167, 2175, 2182, 2184, 2186
  ]

private def ES : List ℕ :=
  [
    2, 74, 110, 164, 176, 326, 362, 407, 434, 488, 500, 515, 581, 596, 623, 650, 656, 662,
    803, 812, 848, 893, 1055, 1091, 1109, 1136, 1142, 1217, 1289, 1298, 1325, 1334, 1352, 1379, 1385, 1391,
    1532, 1595, 1622, 1628, 1658, 1703, 1739, 1775, 1784, 1811, 1820, 1865, 1877, 1919, 1946, 1952, 2000, 2033,
    2054, 2081, 2099, 2108, 2114, 2120, 2180
  ]

private def maskB : ℕ := 14785366057732664250974617990040793641782372858228959890444232476603073808054560147909043633743770580227582520197732947676865153337687052224124354421441540648044714137671586700027691680899501351688909797796383606018223254664375761067612422909440972598937686900081857724307243105308180129483650758522260178462929238327321223649875571464085950674175196224851787914340263249146977333089486115118421159910898951967751906583351402601609769682708590405020886399984196591150923132634432692718670958307034314730468882843707271455728024146059928906231278256981288401562457469807252404136645009718345207749977762585648497643097099713355072231285353485499549520165347344

private def maskS : ℕ := 175950517083904771373918479260684705788740492759632878062777763448784158103334116264685435425608379643081980796939328335101371034959491743008289721368193214632908950805640834491603938403008231067000073321785372249151181734155791619157497169491818169943965481585425236297356697460467790722740334748773885059874829377330526143269824404129625114286732608152106352912233312010277993246624742535743154057504850370907001908376856243967631427328528245611730172024285423720971028581502510356846220885881596897907882716406165842824755068644322263726857310867517145591541639631003427185990401569917449537662876807545733229605346089900381328117467377056766120150695940

set_option maxRecDepth 4096 in
private theorem maskB_eq : maskB = (listMask EB1 ||| listMask EB2) := by decide

set_option maxRecDepth 4096 in
private theorem maskS_eq : maskS = listMask ES := by decide

private theorem chkb_0 : checkTree 3447 maskB 8 0 = true := by decide
private theorem chkb_1 : checkTree 3447 maskB 8 256 = true := by decide
private theorem chkb_2 : checkTree 3447 maskB 8 512 = true := by decide
private theorem chkb_3 : checkTree 3447 maskB 8 768 = true := by decide
private theorem chkb_4 : checkTree 3447 maskB 8 1024 = true := by decide
private theorem chkb_5 : checkTree 3447 maskB 8 1280 = true := by decide
private theorem chkb_6 : checkTree 3447 maskB 8 1536 = true := by decide
private theorem chkb_7 : checkTree 3447 maskB 8 1792 = true := by decide
private theorem chkb_8 : checkTree 3447 maskB 8 2048 = true := by decide

private theorem chks_0 : checkTree 1989 maskS 8 0 = true := by decide
private theorem chks_1 : checkTree 1989 maskS 8 256 = true := by decide
private theorem chks_2 : checkTree 1989 maskS 8 512 = true := by decide
private theorem chks_3 : checkTree 1989 maskS 8 768 = true := by decide
private theorem chks_4 : checkTree 1989 maskS 8 1024 = true := by decide
private theorem chks_5 : checkTree 1989 maskS 8 1280 = true := by decide
private theorem chks_6 : checkTree 1989 maskS 8 1536 = true := by decide
private theorem chks_7 : checkTree 1989 maskS 8 1792 = true := by decide
private theorem chks_8 : checkTree 1989 maskS 8 2048 = true := by decide

private theorem all_dropsB (q0 : ℕ) (hq0 : q0 < 2187) (hbit : maskB.testBit q0 = false) :
    drops3 3447 q0 = true := by
  have hc : q0 / 256 = 0 ∨ q0 / 256 = 1 ∨ q0 / 256 = 2 ∨ q0 / 256 = 3 ∨
      q0 / 256 = 4 ∨ q0 / 256 = 5 ∨ q0 / 256 = 6 ∨ q0 / 256 = 7 ∨ q0 / 256 = 8 := by omega
  rcases hc with h | h | h | h | h | h | h | h | h
  · exact checkTree_sound 3447 maskB 8 0 chkb_0 q0 (by omega) (by omega) hq0 hbit
  · exact checkTree_sound 3447 maskB 8 256 chkb_1 q0 (by omega) (by omega) hq0 hbit
  · exact checkTree_sound 3447 maskB 8 512 chkb_2 q0 (by omega) (by omega) hq0 hbit
  · exact checkTree_sound 3447 maskB 8 768 chkb_3 q0 (by omega) (by omega) hq0 hbit
  · exact checkTree_sound 3447 maskB 8 1024 chkb_4 q0 (by omega) (by omega) hq0 hbit
  · exact checkTree_sound 3447 maskB 8 1280 chkb_5 q0 (by omega) (by omega) hq0 hbit
  · exact checkTree_sound 3447 maskB 8 1536 chkb_6 q0 (by omega) (by omega) hq0 hbit
  · exact checkTree_sound 3447 maskB 8 1792 chkb_7 q0 (by omega) (by omega) hq0 hbit
  · exact checkTree_sound 3447 maskB 8 2048 chkb_8 q0 (by omega) (by omega) hq0 hbit

private theorem all_dropsS (q0 : ℕ) (hq0 : q0 < 2187) (hbit : maskS.testBit q0 = false) :
    drops3 1989 q0 = true := by
  have hc : q0 / 256 = 0 ∨ q0 / 256 = 1 ∨ q0 / 256 = 2 ∨ q0 / 256 = 3 ∨
      q0 / 256 = 4 ∨ q0 / 256 = 5 ∨ q0 / 256 = 6 ∨ q0 / 256 = 7 ∨ q0 / 256 = 8 := by omega
  rcases hc with h | h | h | h | h | h | h | h | h
  · exact checkTree_sound 1989 maskS 8 0 chks_0 q0 (by omega) (by omega) hq0 hbit
  · exact checkTree_sound 1989 maskS 8 256 chks_1 q0 (by omega) (by omega) hq0 hbit
  · exact checkTree_sound 1989 maskS 8 512 chks_2 q0 (by omega) (by omega) hq0 hbit
  · exact checkTree_sound 1989 maskS 8 768 chks_3 q0 (by omega) (by omega) hq0 hbit
  · exact checkTree_sound 1989 maskS 8 1024 chks_4 q0 (by omega) (by omega) hq0 hbit
  · exact checkTree_sound 1989 maskS 8 1280 chks_5 q0 (by omega) (by omega) hq0 hbit
  · exact checkTree_sound 1989 maskS 8 1536 chks_6 q0 (by omega) (by omega) hq0 hbit
  · exact checkTree_sound 1989 maskS 8 1792 chks_7 q0 (by omega) (by omega) hq0 hbit
  · exact checkTree_sound 1989 maskS 8 2048 chks_8 q0 (by omega) (by omega) hq0 hbit

def H1 : Prop := ∀ q : ℕ, q % 2187 ∈
  ([
    4, 13, 22, 24, 33, 35, 37, 40, 46, 49, 51, 53, 58, 67, 73, 76, 78, 80,
    82, 84, 86, 90, 100, 103, 112, 127, 133, 139, 157, 161, 193, 196, 211, 223, 229, 231,
    233, 238, 242, 247, 259, 265, 269, 274, 278, 280, 294, 296, 301, 304, 310, 319, 321, 323,
    327, 329, 335, 340, 343, 346, 357, 370, 373, 376, 382, 385, 400, 402, 406, 412, 421, 438,
    451, 454, 466, 472, 474, 476, 481, 483, 487, 490, 508, 510, 519, 520, 523, 526, 532, 535,
    539, 544, 547, 553, 559, 562, 564, 566, 568, 572, 576, 601, 602, 613, 618, 634, 643, 645,
    647, 651, 655, 667, 670, 682, 683, 694, 697, 699, 700, 706, 709, 715, 719, 724, 728, 732,
    742, 748, 751, 753, 755, 764, 769, 780, 781, 787, 790, 796, 798, 802, 805, 807, 809, 813,
    814, 819, 821, 829, 832, 847, 856, 859, 862, 863, 868, 879, 886, 888, 890, 895, 896, 898,
    928, 937, 940, 944, 952, 960, 967, 976, 977, 994, 996
  ] : List ℕ) →
  ∃ k : ℕ, f^[k] (4374 * q + 3447) < 4374 * q + 3447

def H2 : Prop := ∀ q : ℕ, q % 2187 ∈
  ([
    998, 1003, 1009, 1012, 1025, 1030, 1039, 1043, 1045, 1048, 1050, 1052, 1058, 1062, 1064, 1099, 1102, 1114,
    1120, 1124, 1129, 1133, 1150, 1156, 1183, 1192, 1195, 1201, 1205, 1210, 1212, 1222, 1228, 1237, 1241, 1248,
    1261, 1264, 1273, 1276, 1282, 1291, 1293, 1295, 1297, 1303, 1307, 1320, 1336, 1342, 1345, 1363, 1369, 1372,
    1374, 1384, 1386, 1399, 1401, 1411, 1417, 1423, 1426, 1435, 1438, 1450, 1453, 1457, 1467, 1471, 1480, 1482,
    1489, 1493, 1498, 1509, 1516, 1525, 1531, 1534, 1536, 1538, 1542, 1548, 1558, 1561, 1565, 1585, 1591, 1597,
    1600, 1606, 1615, 1619, 1631, 1636, 1642, 1646, 1669, 1678, 1681, 1689, 1696, 1698, 1705, 1712, 1714, 1723,
    1727, 1732, 1734, 1738, 1747, 1750, 1754, 1759, 1768, 1777, 1779, 1781, 1783, 1787, 1793, 1828, 1831, 1843,
    1858, 1879, 1897, 1912, 1924, 1930, 1934, 1939, 1941, 1943, 1966, 1975, 1977, 1979, 1990, 1993, 1995, 2002,
    2005, 2011, 2020, 2022, 2024, 2026, 2028, 2038, 2044, 2047, 2071, 2077, 2083, 2086, 2092, 2101, 2103, 2113,
    2119, 2122, 2128, 2140, 2152, 2155, 2164, 2167, 2175, 2182, 2184, 2186
  ] : List ℕ) →
  ∃ k : ℕ, f^[k] (4374 * q + 3447) < 4374 * q + 3447

def H3 : Prop := ∀ q : ℕ, q % 2187 ∈
  ([
    2, 74, 110, 164, 176, 326, 362, 407, 434, 488, 500, 515, 581, 596, 623, 650, 656, 662,
    803, 812, 848, 893, 1055, 1091, 1109, 1136, 1142, 1217, 1289, 1298, 1325, 1334, 1352, 1379, 1385, 1391,
    1532, 1595, 1622, 1628, 1658, 1703, 1739, 1775, 1784, 1811, 1820, 1865, 1877, 1919, 1946, 1952, 2000, 2033,
    2054, 2081, 2099, 2108, 2114, 2120, 2180
  ] : List ℕ) →
  ∃ k : ℕ, f^[k] (4374 * q + 1989) < 4374 * q + 1989

theorem main : H1 → H2 → H3 → OMA.R_oeis_a370394_R1_H3_R1.H2 := by
  intro h1 h2 h3 n hn
  rcases hn with h | h
  · have eqn : n = 4374 * (n / 4374) + 1989 := by omega
    rw [eqn]
    cases hbit : maskS.testBit ((n / 4374) % 2187)
    · exact drops3_sound 1989 (n / 4374) (all_dropsS _ (Nat.mod_lt _ (by decide)) hbit)
    · rw [maskS_eq] at hbit
      exact h3 (n / 4374) (mem_of_testBit_listMask ES _ hbit)
  · have eqn : n = 4374 * (n / 4374) + 3447 := by omega
    rw [eqn]
    cases hbit : maskB.testBit ((n / 4374) % 2187)
    · exact drops3_sound 3447 (n / 4374) (all_dropsB _ (Nat.mod_lt _ (by decide)) hbit)
    · rw [maskB_eq, Nat.testBit_or, Bool.or_eq_true] at hbit
      rcases hbit with h1b | h2b
      · exact h1 (n / 4374) (mem_of_testBit_listMask EB1 _ h1b)
      · exact h2 (n / 4374) (mem_of_testBit_listMask EB2 _ h2b)

end OMA.R_oeis_a370394_R1_H3_R1_H2_R1
