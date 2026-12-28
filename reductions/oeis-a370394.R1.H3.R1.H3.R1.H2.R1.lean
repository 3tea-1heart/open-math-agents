import OMAReductions.R_oeis_a370394_R1_H3_R1_H3_R1

-- Reduction oeis-a370394.R1.H3.R1.H3.R1.H2.R1 of step oeis-a370394.R1.H3.R1.H3.R1.H2
-- Source: https://oeis.org/A370394
-- Credit: @keiichisince1986-bot
-- Credit: @Cameron-Lyons
-- Lifts t = (n / 4374) / 81 modulo 2187 (modulus 774840978 = 2 * 3^18), eliminating
-- 4008 of 4374 residue classes (91.63%) within at most 30 steps:
-- r0 = 66: 2004/2187 eliminated (183 surviving mod 2187)
-- r0 = 72: 2004/2187 eliminated (183 surviving mod 2187)

namespace OMA.R_oeis_a370394_R1_H3_R1_H3_R1_H2_R1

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

private def drops1 (r0 t0 : ℕ) : Bool :=
  let m := 774840978
  let b := 4374 * (81 * t0 + r0) + 3933
  drops m b 30 m b

private theorem drops1_sound (r0 t : ℕ) (h : drops1 r0 (t % 2187) = true) :
    ∃ k : ℕ, f^[k] (4374 * (81 * t + r0) + 3933) < 4374 * (81 * t + r0) + 3933 := by
  let t0 := t % 2187
  let u := t / 2187
  obtain ⟨k, _, hk⟩ := drops_sound 774840978 (4374 * (81 * t0 + r0) + 3933) u 30
    774840978 (4374 * (81 * t0 + r0) + 3933) h
  have heq : 774840978 * u + (4374 * (81 * t0 + r0) + 3933) = 4374 * (81 * t + r0) + 3933 := by
    dsimp [t0, u]
    omega
  exact ⟨k, heq ▸ hk⟩

private def checkTree (r0 mask : ℕ) : ℕ → ℕ → Bool
  | 0, t0 => decide (2187 ≤ t0) || mask.testBit t0 || drops1 r0 t0
  | d + 1, t0 => checkTree r0 mask d t0 && checkTree r0 mask d (t0 + 2 ^ d)

private theorem checkTree_sound (r0 mask : ℕ) :
    ∀ d t0, checkTree r0 mask d t0 = true →
    ∀ t, t0 ≤ t → t < t0 + 2 ^ d → t < 2187 → mask.testBit t = false → drops1 r0 t = true := by
  intro d
  induction d with
  | zero =>
    intro t0 h t hlo hhi hlt hbit
    have ht : t = t0 := by omega
    subst ht
    simp only [checkTree, Bool.or_eq_true, decide_eq_true_eq] at h
    rw [hbit] at h
    rcases h with (hge | hfalse) | hd
    · omega
    · exact False.elim (Bool.false_ne_true hfalse)
    · exact hd
  | succ d ih =>
    intro t0 h t hlo hhi hlt hbit
    simp only [checkTree, Bool.and_eq_true] at h
    have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
    by_cases hmid : t < t0 + 2 ^ d
    · exact ih t0 h.1 t hlo hmid hlt hbit
    · exact ih (t0 + 2 ^ d) h.2 t (by omega) (by omega) hlt hbit

private def E66 : List ℕ :=
  [
    2, 11, 36, 38, 65, 80, 86, 91, 92, 110, 117, 118, 128, 146, 161, 172, 173, 194,
    198, 227, 236, 253, 254, 281, 296, 308, 333, 334, 353, 380, 389, 404, 434, 437, 441, 464,
    469, 470, 479, 497, 506, 515, 518, 524, 551, 560, 577, 596, 599, 605, 632, 641, 647, 674,
    680, 684, 686, 711, 713, 722, 728, 731, 740, 765, 767, 794, 809, 815, 820, 821, 839, 846,
    847, 857, 875, 890, 901, 902, 923, 927, 956, 965, 982, 983, 1010, 1025, 1037, 1062, 1063, 1082,
    1109, 1118, 1133, 1163, 1166, 1170, 1193, 1198, 1199, 1208, 1226, 1235, 1244, 1247, 1253, 1280, 1289, 1306,
    1325, 1328, 1334, 1361, 1370, 1376, 1403, 1409, 1413, 1415, 1440, 1442, 1451, 1457, 1460, 1469, 1494, 1496,
    1523, 1538, 1544, 1549, 1550, 1568, 1575, 1576, 1586, 1604, 1619, 1630, 1631, 1652, 1656, 1685, 1694, 1711,
    1712, 1739, 1754, 1766, 1791, 1792, 1811, 1838, 1847, 1862, 1892, 1895, 1899, 1922, 1927, 1928, 1937, 1955,
    1964, 1973, 1976, 1982, 2009, 2018, 2035, 2054, 2057, 2063, 2090, 2099, 2105, 2132, 2138, 2142, 2144, 2169,
    2171, 2180, 2186
  ]

private def E72 : List ℕ :=
  [
    2, 8, 35, 41, 45, 47, 72, 74, 83, 89, 92, 101, 126, 128, 155, 170, 176, 181,
    182, 200, 207, 208, 218, 236, 251, 262, 263, 284, 288, 317, 326, 343, 344, 371, 386, 398,
    423, 424, 443, 470, 479, 494, 524, 527, 531, 554, 559, 560, 569, 587, 596, 605, 608, 614,
    641, 650, 667, 686, 689, 695, 722, 731, 737, 764, 770, 774, 776, 801, 803, 812, 818, 821,
    830, 855, 857, 884, 899, 905, 910, 911, 929, 936, 937, 947, 965, 980, 991, 992, 1013, 1017,
    1046, 1055, 1072, 1073, 1100, 1115, 1127, 1152, 1153, 1172, 1199, 1208, 1223, 1253, 1256, 1260, 1283, 1288,
    1289, 1298, 1316, 1325, 1334, 1337, 1343, 1370, 1379, 1396, 1415, 1418, 1424, 1451, 1460, 1466, 1493, 1499,
    1503, 1505, 1530, 1532, 1541, 1547, 1550, 1559, 1584, 1586, 1613, 1628, 1634, 1639, 1640, 1658, 1665, 1666,
    1676, 1694, 1709, 1720, 1721, 1742, 1746, 1775, 1784, 1801, 1802, 1829, 1844, 1856, 1881, 1882, 1901, 1928,
    1937, 1952, 1982, 1985, 1989, 2012, 2017, 2018, 2027, 2045, 2054, 2063, 2066, 2072, 2099, 2108, 2125, 2144,
    2147, 2153, 2180
  ]

private def mask66 : ℕ := 11437213177149150658989126802540351794629050117156557214155468320933799941359227893126962055617870155490776285478493793171193853077033075794263937249822695436828896567769744101867833753039305738526506505667520674777841876738118820964299871833549192387587654937692865530904510813783052340597327248323559702091742329730131599274403080633219217248546577494990383581819276033236727632261273481853891000803223178697892476969418007631181987012073033289031773558069626624054654654147217445993472016631076218074903224203938167130186467182072498957147616818977557681507297092079124133748634338122653726775696343872821350628951067654710949690797488811588109569183713284
private def mask72 : ℕ := 175950518417882037787515130810276542801320853719877779045129718586879999955909531255248708189807958712130759599082189610817507835526394938730417425163280130263846839991158761800601064534825156103688577105918598763087127350088222224785467919024742171438438257060731506577842417235514896345406610464968940449270364796960009960618507117844237005177064376253989468740575918779122571178416665918152403997337406113739823197934231982773711411806358271478052921845175917562991812332357123341397209012759983227368090019441406748378067484474609106437668682713191069072965698443520496494666480096709456950253874453452438728253990024401969254446421294631876188675506436

set_option maxRecDepth 4096 in
private theorem mask66_eq : mask66 = listMask E66 := by decide

set_option maxRecDepth 4096 in
private theorem mask72_eq : mask72 = listMask E72 := by decide

private theorem chk66_0 : checkTree 66 mask66 8 0 = true := by decide
private theorem chk66_1 : checkTree 66 mask66 8 256 = true := by decide
private theorem chk66_2 : checkTree 66 mask66 8 512 = true := by decide
private theorem chk66_3 : checkTree 66 mask66 8 768 = true := by decide
private theorem chk66_4 : checkTree 66 mask66 8 1024 = true := by decide
private theorem chk66_5 : checkTree 66 mask66 8 1280 = true := by decide
private theorem chk66_6 : checkTree 66 mask66 8 1536 = true := by decide
private theorem chk66_7 : checkTree 66 mask66 8 1792 = true := by decide
private theorem chk66_8 : checkTree 66 mask66 8 2048 = true := by decide

private theorem chk72_0 : checkTree 72 mask72 8 0 = true := by decide
private theorem chk72_1 : checkTree 72 mask72 8 256 = true := by decide
private theorem chk72_2 : checkTree 72 mask72 8 512 = true := by decide
private theorem chk72_3 : checkTree 72 mask72 8 768 = true := by decide
private theorem chk72_4 : checkTree 72 mask72 8 1024 = true := by decide
private theorem chk72_5 : checkTree 72 mask72 8 1280 = true := by decide
private theorem chk72_6 : checkTree 72 mask72 8 1536 = true := by decide
private theorem chk72_7 : checkTree 72 mask72 8 1792 = true := by decide
private theorem chk72_8 : checkTree 72 mask72 8 2048 = true := by decide

private theorem all_drops66 (t0 : ℕ) (ht0 : t0 < 2187) (hbit : mask66.testBit t0 = false) :
    drops1 66 t0 = true := by
  have hc : t0 / 256 = 0 ∨ t0 / 256 = 1 ∨ t0 / 256 = 2 ∨ t0 / 256 = 3 ∨
      t0 / 256 = 4 ∨ t0 / 256 = 5 ∨ t0 / 256 = 6 ∨ t0 / 256 = 7 ∨ t0 / 256 = 8 := by omega
  rcases hc with h | h | h | h | h | h | h | h | h
  · exact checkTree_sound 66 mask66 8 0 chk66_0 t0 (by omega) (by omega) ht0 hbit
  · exact checkTree_sound 66 mask66 8 256 chk66_1 t0 (by omega) (by omega) ht0 hbit
  · exact checkTree_sound 66 mask66 8 512 chk66_2 t0 (by omega) (by omega) ht0 hbit
  · exact checkTree_sound 66 mask66 8 768 chk66_3 t0 (by omega) (by omega) ht0 hbit
  · exact checkTree_sound 66 mask66 8 1024 chk66_4 t0 (by omega) (by omega) ht0 hbit
  · exact checkTree_sound 66 mask66 8 1280 chk66_5 t0 (by omega) (by omega) ht0 hbit
  · exact checkTree_sound 66 mask66 8 1536 chk66_6 t0 (by omega) (by omega) ht0 hbit
  · exact checkTree_sound 66 mask66 8 1792 chk66_7 t0 (by omega) (by omega) ht0 hbit
  · exact checkTree_sound 66 mask66 8 2048 chk66_8 t0 (by omega) (by omega) ht0 hbit

private theorem all_drops72 (t0 : ℕ) (ht0 : t0 < 2187) (hbit : mask72.testBit t0 = false) :
    drops1 72 t0 = true := by
  have hc : t0 / 256 = 0 ∨ t0 / 256 = 1 ∨ t0 / 256 = 2 ∨ t0 / 256 = 3 ∨
      t0 / 256 = 4 ∨ t0 / 256 = 5 ∨ t0 / 256 = 6 ∨ t0 / 256 = 7 ∨ t0 / 256 = 8 := by omega
  rcases hc with h | h | h | h | h | h | h | h | h
  · exact checkTree_sound 72 mask72 8 0 chk72_0 t0 (by omega) (by omega) ht0 hbit
  · exact checkTree_sound 72 mask72 8 256 chk72_1 t0 (by omega) (by omega) ht0 hbit
  · exact checkTree_sound 72 mask72 8 512 chk72_2 t0 (by omega) (by omega) ht0 hbit
  · exact checkTree_sound 72 mask72 8 768 chk72_3 t0 (by omega) (by omega) ht0 hbit
  · exact checkTree_sound 72 mask72 8 1024 chk72_4 t0 (by omega) (by omega) ht0 hbit
  · exact checkTree_sound 72 mask72 8 1280 chk72_5 t0 (by omega) (by omega) ht0 hbit
  · exact checkTree_sound 72 mask72 8 1536 chk72_6 t0 (by omega) (by omega) ht0 hbit
  · exact checkTree_sound 72 mask72 8 1792 chk72_7 t0 (by omega) (by omega) ht0 hbit
  · exact checkTree_sound 72 mask72 8 2048 chk72_8 t0 (by omega) (by omega) ht0 hbit

def H1 : Prop := ∀ t : ℕ, t % 2187 ∈
  ([
    2, 11, 36, 38, 65, 80, 86, 91, 92, 110, 117, 118, 128, 146, 161, 172, 173, 194,
    198, 227, 236, 253, 254, 281, 296, 308, 333, 334, 353, 380, 389, 404, 434, 437, 441, 464,
    469, 470, 479, 497, 506, 515, 518, 524, 551, 560, 577, 596, 599, 605, 632, 641, 647, 674,
    680, 684, 686, 711, 713, 722, 728, 731, 740, 765, 767, 794, 809, 815, 820, 821, 839, 846,
    847, 857, 875, 890, 901, 902, 923, 927, 956, 965, 982, 983, 1010, 1025, 1037, 1062, 1063, 1082,
    1109, 1118, 1133, 1163, 1166, 1170, 1193, 1198, 1199, 1208, 1226, 1235, 1244, 1247, 1253, 1280, 1289, 1306,
    1325, 1328, 1334, 1361, 1370, 1376, 1403, 1409, 1413, 1415, 1440, 1442, 1451, 1457, 1460, 1469, 1494, 1496,
    1523, 1538, 1544, 1549, 1550, 1568, 1575, 1576, 1586, 1604, 1619, 1630, 1631, 1652, 1656, 1685, 1694, 1711,
    1712, 1739, 1754, 1766, 1791, 1792, 1811, 1838, 1847, 1862, 1892, 1895, 1899, 1922, 1927, 1928, 1937, 1955,
    1964, 1973, 1976, 1982, 2009, 2018, 2035, 2054, 2057, 2063, 2090, 2099, 2105, 2132, 2138, 2142, 2144, 2169,
    2171, 2180, 2186
  ] : List ℕ) →
  ∃ k : ℕ, f^[k] (4374 * (81 * t + 66) + 3933) < 4374 * (81 * t + 66) + 3933

def H2 : Prop := ∀ t : ℕ, t % 2187 ∈
  ([
    2, 8, 35, 41, 45, 47, 72, 74, 83, 89, 92, 101, 126, 128, 155, 170, 176, 181,
    182, 200, 207, 208, 218, 236, 251, 262, 263, 284, 288, 317, 326, 343, 344, 371, 386, 398,
    423, 424, 443, 470, 479, 494, 524, 527, 531, 554, 559, 560, 569, 587, 596, 605, 608, 614,
    641, 650, 667, 686, 689, 695, 722, 731, 737, 764, 770, 774, 776, 801, 803, 812, 818, 821,
    830, 855, 857, 884, 899, 905, 910, 911, 929, 936, 937, 947, 965, 980, 991, 992, 1013, 1017,
    1046, 1055, 1072, 1073, 1100, 1115, 1127, 1152, 1153, 1172, 1199, 1208, 1223, 1253, 1256, 1260, 1283, 1288,
    1289, 1298, 1316, 1325, 1334, 1337, 1343, 1370, 1379, 1396, 1415, 1418, 1424, 1451, 1460, 1466, 1493, 1499,
    1503, 1505, 1530, 1532, 1541, 1547, 1550, 1559, 1584, 1586, 1613, 1628, 1634, 1639, 1640, 1658, 1665, 1666,
    1676, 1694, 1709, 1720, 1721, 1742, 1746, 1775, 1784, 1801, 1802, 1829, 1844, 1856, 1881, 1882, 1901, 1928,
    1937, 1952, 1982, 1985, 1989, 2012, 2017, 2018, 2027, 2045, 2054, 2063, 2066, 2072, 2099, 2108, 2125, 2144,
    2147, 2153, 2180
  ] : List ℕ) →
  ∃ k : ℕ, f^[k] (4374 * (81 * t + 72) + 3933) < 4374 * (81 * t + 72) + 3933

theorem main : H1 → H2 → OMA.R_oeis_a370394_R1_H3_R1_H3_R1.H2 := by
  intro h1 h2 n hn hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with h66 | h72
  · have eqn : n = 4374 * (81 * (n / 4374 / 81) + 66) + 3933 := by omega
    rw [eqn]
    cases hbit : mask66.testBit ((n / 4374 / 81) % 2187)
    · exact drops1_sound 66 (n / 4374 / 81) (all_drops66 _ (Nat.mod_lt _ (by decide)) hbit)
    · rw [mask66_eq] at hbit
      exact h1 (n / 4374 / 81) (mem_of_testBit_listMask E66 _ hbit)
  · have eqn : n = 4374 * (81 * (n / 4374 / 81) + 72) + 3933 := by omega
    rw [eqn]
    cases hbit : mask72.testBit ((n / 4374 / 81) % 2187)
    · exact drops1_sound 72 (n / 4374 / 81) (all_drops72 _ (Nat.mod_lt _ (by decide)) hbit)
    · rw [mask72_eq] at hbit
      exact h2 (n / 4374 / 81) (mem_of_testBit_listMask E72 _ hbit)

end OMA.R_oeis_a370394_R1_H3_R1_H3_R1_H2_R1
