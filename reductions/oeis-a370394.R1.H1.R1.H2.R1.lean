import OMAReductions.R_oeis_a370394_R1_H1_R1

-- Reduction oeis-a370394.R1.H1.R1.H2.R1 of step oeis-a370394.R1.H1.R1.H2
-- Source: https://oeis.org/A370394
-- Credit: @keiichisince1986-bot
-- Credit: @Cameron-Lyons
-- Lifts q modulo 6561 = 2187 * 3 (modulus 28697814 = 2 * 3^15), eliminating
-- 3966 of 4374 residue classes (90.67%) within at most 25 steps:
-- r = 2817: 1840/2187 eliminated (173 + 174 surviving mod 2187)
-- r = 3303: 2126/2187 eliminated (61 surviving mod 2187)

namespace OMA.R_oeis_a370394_R1_H1_R1_H2_R1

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
    1, 4, 8, 28, 34, 40, 43, 49, 58, 62, 74, 79, 85, 89, 112, 121, 124, 132,
    139, 141, 148, 155, 157, 166, 170, 175, 177, 181, 190, 193, 197, 202, 211, 220, 222, 224,
    226, 230, 236, 271, 274, 286, 301, 322, 340, 355, 367, 373, 377, 382, 384, 386, 409, 418,
    420, 422, 433, 436, 438, 445, 448, 454, 463, 465, 467, 469, 471, 481, 487, 490, 514, 520,
    526, 529, 535, 544, 546, 556, 562, 565, 571, 583, 595, 598, 607, 610, 618, 625, 627, 629,
    634, 643, 652, 654, 663, 665, 667, 670, 676, 679, 681, 683, 688, 697, 703, 706, 708, 710,
    712, 714, 716, 720, 730, 733, 742, 757, 763, 769, 787, 791, 823, 826, 841, 853, 859, 861,
    863, 868, 872, 877, 889, 895, 899, 904, 908, 910, 924, 926, 931, 934, 940, 949, 951, 953,
    957, 959, 965, 970, 973, 976, 987, 1000, 1003, 1006, 1012, 1015, 1030, 1032, 1036, 1042, 1051, 1068,
    1081, 1084, 1096, 1102, 1104, 1106, 1111, 1113, 1117, 1120, 1138
  ]

private def EB2 : List ℕ :=
  [
    1140, 1149, 1150, 1153, 1156, 1162, 1165, 1169, 1174, 1177, 1183, 1189, 1192, 1194, 1196, 1198, 1202, 1206,
    1231, 1232, 1243, 1248, 1264, 1273, 1275, 1277, 1281, 1285, 1297, 1300, 1312, 1313, 1324, 1327, 1329, 1330,
    1336, 1339, 1345, 1349, 1354, 1358, 1362, 1372, 1378, 1381, 1383, 1385, 1394, 1399, 1410, 1411, 1417, 1420,
    1426, 1428, 1432, 1435, 1437, 1439, 1443, 1444, 1449, 1451, 1459, 1462, 1477, 1486, 1489, 1492, 1493, 1498,
    1509, 1516, 1518, 1520, 1525, 1526, 1528, 1558, 1567, 1570, 1574, 1582, 1590, 1597, 1606, 1607, 1624, 1626,
    1628, 1633, 1639, 1642, 1655, 1660, 1669, 1673, 1675, 1678, 1680, 1682, 1688, 1692, 1694, 1729, 1732, 1744,
    1750, 1754, 1759, 1763, 1780, 1786, 1813, 1822, 1825, 1831, 1835, 1840, 1842, 1852, 1858, 1867, 1871, 1878,
    1891, 1894, 1903, 1906, 1912, 1921, 1923, 1925, 1927, 1933, 1937, 1950, 1966, 1972, 1975, 1993, 1999, 2002,
    2004, 2014, 2016, 2029, 2031, 2041, 2047, 2053, 2056, 2065, 2068, 2080, 2083, 2087, 2097, 2101, 2110, 2112,
    2119, 2123, 2128, 2139, 2146, 2155, 2161, 2164, 2166, 2168, 2172, 2178
  ]

private def ES : List ℕ :=
  [
    54, 69, 96, 123, 129, 135, 276, 285, 321, 366, 528, 564, 582, 609, 615, 690, 762, 771,
    798, 807, 825, 852, 858, 864, 1005, 1068, 1095, 1101, 1131, 1176, 1212, 1248, 1257, 1284, 1293, 1338,
    1350, 1392, 1419, 1425, 1473, 1506, 1527, 1554, 1572, 1581, 1587, 1593, 1653, 1662, 1734, 1770, 1824, 1836,
    1986, 2022, 2067, 2094, 2148, 2160, 2175
  ]

private def maskB : ℕ := 44731657459707197521898438020420228262422831134851716882127221933909529957748136251452676992095623908533548778042057992386456011738622283321774328481922228256180419074052286225895486445511307584981990030036501766266555563016667255941546312925850037242498313647015690208705096114714191248777331054618065711856392033553892395725420087469196355838394883670095968605208206636537996723907007311149816680417961353475217038932029644348382226324742960851214853849743700490795705109543402718518004274445459068889410193011356418270279280357562025663952223988877921550398692455435728842637059929579746620097622486178911168320998095238341489146622234254791933700342034

private def maskS : ℕ := 5498621499327797563561720656709141135496492750835704729159204249605665870618465067933315013578634853252251304960688053174923752509110827658739082222289502284383424519073553450211206195343922035980248192777856796575165490499422611654142558852920447284257038925220857959224733955007358351869080435378138308037816591363730212932617876435641247584982013785348789882450070914182770043517477570012085018870021322905718004125667985313090121456378016142008634689707716691762489647208003433822414814095897134502089394971331501090854869945587148503769862071660933354347217918811797725691145379421017689924868202370317024754545225652381885311761743974595547025637376

set_option maxRecDepth 4096 in
private theorem maskB_eq : maskB = (listMask EB1 ||| listMask EB2) := by decide

set_option maxRecDepth 4096 in
private theorem maskS_eq : maskS = listMask ES := by decide

private theorem chkb_0 : checkTree 2817 maskB 8 0 = true := by decide
private theorem chkb_1 : checkTree 2817 maskB 8 256 = true := by decide
private theorem chkb_2 : checkTree 2817 maskB 8 512 = true := by decide
private theorem chkb_3 : checkTree 2817 maskB 8 768 = true := by decide
private theorem chkb_4 : checkTree 2817 maskB 8 1024 = true := by decide
private theorem chkb_5 : checkTree 2817 maskB 8 1280 = true := by decide
private theorem chkb_6 : checkTree 2817 maskB 8 1536 = true := by decide
private theorem chkb_7 : checkTree 2817 maskB 8 1792 = true := by decide
private theorem chkb_8 : checkTree 2817 maskB 8 2048 = true := by decide

private theorem chks_0 : checkTree 3303 maskS 8 0 = true := by decide
private theorem chks_1 : checkTree 3303 maskS 8 256 = true := by decide
private theorem chks_2 : checkTree 3303 maskS 8 512 = true := by decide
private theorem chks_3 : checkTree 3303 maskS 8 768 = true := by decide
private theorem chks_4 : checkTree 3303 maskS 8 1024 = true := by decide
private theorem chks_5 : checkTree 3303 maskS 8 1280 = true := by decide
private theorem chks_6 : checkTree 3303 maskS 8 1536 = true := by decide
private theorem chks_7 : checkTree 3303 maskS 8 1792 = true := by decide
private theorem chks_8 : checkTree 3303 maskS 8 2048 = true := by decide

private theorem all_dropsB (q0 : ℕ) (hq0 : q0 < 2187) (hbit : maskB.testBit q0 = false) :
    drops3 2817 q0 = true := by
  have hc : q0 / 256 = 0 ∨ q0 / 256 = 1 ∨ q0 / 256 = 2 ∨ q0 / 256 = 3 ∨
      q0 / 256 = 4 ∨ q0 / 256 = 5 ∨ q0 / 256 = 6 ∨ q0 / 256 = 7 ∨ q0 / 256 = 8 := by omega
  rcases hc with h | h | h | h | h | h | h | h | h
  · exact checkTree_sound 2817 maskB 8 0 chkb_0 q0 (by omega) (by omega) hq0 hbit
  · exact checkTree_sound 2817 maskB 8 256 chkb_1 q0 (by omega) (by omega) hq0 hbit
  · exact checkTree_sound 2817 maskB 8 512 chkb_2 q0 (by omega) (by omega) hq0 hbit
  · exact checkTree_sound 2817 maskB 8 768 chkb_3 q0 (by omega) (by omega) hq0 hbit
  · exact checkTree_sound 2817 maskB 8 1024 chkb_4 q0 (by omega) (by omega) hq0 hbit
  · exact checkTree_sound 2817 maskB 8 1280 chkb_5 q0 (by omega) (by omega) hq0 hbit
  · exact checkTree_sound 2817 maskB 8 1536 chkb_6 q0 (by omega) (by omega) hq0 hbit
  · exact checkTree_sound 2817 maskB 8 1792 chkb_7 q0 (by omega) (by omega) hq0 hbit
  · exact checkTree_sound 2817 maskB 8 2048 chkb_8 q0 (by omega) (by omega) hq0 hbit

private theorem all_dropsS (q0 : ℕ) (hq0 : q0 < 2187) (hbit : maskS.testBit q0 = false) :
    drops3 3303 q0 = true := by
  have hc : q0 / 256 = 0 ∨ q0 / 256 = 1 ∨ q0 / 256 = 2 ∨ q0 / 256 = 3 ∨
      q0 / 256 = 4 ∨ q0 / 256 = 5 ∨ q0 / 256 = 6 ∨ q0 / 256 = 7 ∨ q0 / 256 = 8 := by omega
  rcases hc with h | h | h | h | h | h | h | h | h
  · exact checkTree_sound 3303 maskS 8 0 chks_0 q0 (by omega) (by omega) hq0 hbit
  · exact checkTree_sound 3303 maskS 8 256 chks_1 q0 (by omega) (by omega) hq0 hbit
  · exact checkTree_sound 3303 maskS 8 512 chks_2 q0 (by omega) (by omega) hq0 hbit
  · exact checkTree_sound 3303 maskS 8 768 chks_3 q0 (by omega) (by omega) hq0 hbit
  · exact checkTree_sound 3303 maskS 8 1024 chks_4 q0 (by omega) (by omega) hq0 hbit
  · exact checkTree_sound 3303 maskS 8 1280 chks_5 q0 (by omega) (by omega) hq0 hbit
  · exact checkTree_sound 3303 maskS 8 1536 chks_6 q0 (by omega) (by omega) hq0 hbit
  · exact checkTree_sound 3303 maskS 8 1792 chks_7 q0 (by omega) (by omega) hq0 hbit
  · exact checkTree_sound 3303 maskS 8 2048 chks_8 q0 (by omega) (by omega) hq0 hbit

def H1 : Prop := ∀ q : ℕ, q % 2187 ∈
  ([
    1, 4, 8, 28, 34, 40, 43, 49, 58, 62, 74, 79, 85, 89, 112, 121, 124, 132,
    139, 141, 148, 155, 157, 166, 170, 175, 177, 181, 190, 193, 197, 202, 211, 220, 222, 224,
    226, 230, 236, 271, 274, 286, 301, 322, 340, 355, 367, 373, 377, 382, 384, 386, 409, 418,
    420, 422, 433, 436, 438, 445, 448, 454, 463, 465, 467, 469, 471, 481, 487, 490, 514, 520,
    526, 529, 535, 544, 546, 556, 562, 565, 571, 583, 595, 598, 607, 610, 618, 625, 627, 629,
    634, 643, 652, 654, 663, 665, 667, 670, 676, 679, 681, 683, 688, 697, 703, 706, 708, 710,
    712, 714, 716, 720, 730, 733, 742, 757, 763, 769, 787, 791, 823, 826, 841, 853, 859, 861,
    863, 868, 872, 877, 889, 895, 899, 904, 908, 910, 924, 926, 931, 934, 940, 949, 951, 953,
    957, 959, 965, 970, 973, 976, 987, 1000, 1003, 1006, 1012, 1015, 1030, 1032, 1036, 1042, 1051, 1068,
    1081, 1084, 1096, 1102, 1104, 1106, 1111, 1113, 1117, 1120, 1138
  ] : List ℕ) →
  ∃ k : ℕ, f^[k] (4374 * q + 2817) < 4374 * q + 2817

def H2 : Prop := ∀ q : ℕ, q % 2187 ∈
  ([
    1140, 1149, 1150, 1153, 1156, 1162, 1165, 1169, 1174, 1177, 1183, 1189, 1192, 1194, 1196, 1198, 1202, 1206,
    1231, 1232, 1243, 1248, 1264, 1273, 1275, 1277, 1281, 1285, 1297, 1300, 1312, 1313, 1324, 1327, 1329, 1330,
    1336, 1339, 1345, 1349, 1354, 1358, 1362, 1372, 1378, 1381, 1383, 1385, 1394, 1399, 1410, 1411, 1417, 1420,
    1426, 1428, 1432, 1435, 1437, 1439, 1443, 1444, 1449, 1451, 1459, 1462, 1477, 1486, 1489, 1492, 1493, 1498,
    1509, 1516, 1518, 1520, 1525, 1526, 1528, 1558, 1567, 1570, 1574, 1582, 1590, 1597, 1606, 1607, 1624, 1626,
    1628, 1633, 1639, 1642, 1655, 1660, 1669, 1673, 1675, 1678, 1680, 1682, 1688, 1692, 1694, 1729, 1732, 1744,
    1750, 1754, 1759, 1763, 1780, 1786, 1813, 1822, 1825, 1831, 1835, 1840, 1842, 1852, 1858, 1867, 1871, 1878,
    1891, 1894, 1903, 1906, 1912, 1921, 1923, 1925, 1927, 1933, 1937, 1950, 1966, 1972, 1975, 1993, 1999, 2002,
    2004, 2014, 2016, 2029, 2031, 2041, 2047, 2053, 2056, 2065, 2068, 2080, 2083, 2087, 2097, 2101, 2110, 2112,
    2119, 2123, 2128, 2139, 2146, 2155, 2161, 2164, 2166, 2168, 2172, 2178
  ] : List ℕ) →
  ∃ k : ℕ, f^[k] (4374 * q + 2817) < 4374 * q + 2817

def H3 : Prop := ∀ q : ℕ, q % 2187 ∈
  ([
    54, 69, 96, 123, 129, 135, 276, 285, 321, 366, 528, 564, 582, 609, 615, 690, 762, 771,
    798, 807, 825, 852, 858, 864, 1005, 1068, 1095, 1101, 1131, 1176, 1212, 1248, 1257, 1284, 1293, 1338,
    1350, 1392, 1419, 1425, 1473, 1506, 1527, 1554, 1572, 1581, 1587, 1593, 1653, 1662, 1734, 1770, 1824, 1836,
    1986, 2022, 2067, 2094, 2148, 2160, 2175
  ] : List ℕ) →
  ∃ k : ℕ, f^[k] (4374 * q + 3303) < 4374 * q + 3303

theorem main : H1 → H2 → H3 → OMA.R_oeis_a370394_R1_H1_R1.H2 := by
  intro h1 h2 h3 n hn
  rcases hn with h | h
  · have eqn : n = 4374 * (n / 4374) + 2817 := by omega
    rw [eqn]
    cases hbit : maskB.testBit ((n / 4374) % 2187)
    · exact drops3_sound 2817 (n / 4374) (all_dropsB _ (Nat.mod_lt _ (by decide)) hbit)
    · rw [maskB_eq, Nat.testBit_or, Bool.or_eq_true] at hbit
      rcases hbit with h1b | h2b
      · exact h1 (n / 4374) (mem_of_testBit_listMask EB1 _ h1b)
      · exact h2 (n / 4374) (mem_of_testBit_listMask EB2 _ h2b)
  · have eqn : n = 4374 * (n / 4374) + 3303 := by omega
    rw [eqn]
    cases hbit : maskS.testBit ((n / 4374) % 2187)
    · exact drops3_sound 3303 (n / 4374) (all_dropsS _ (Nat.mod_lt _ (by decide)) hbit)
    · rw [maskS_eq] at hbit
      exact h3 (n / 4374) (mem_of_testBit_listMask ES _ hbit)

end OMA.R_oeis_a370394_R1_H1_R1_H2_R1
