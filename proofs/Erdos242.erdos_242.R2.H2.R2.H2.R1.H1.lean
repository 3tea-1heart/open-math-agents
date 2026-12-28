import OMAReductions.R_Erdos242_erdos_242_R2_H2_R2_H2_R1
import Mathlib

-- Credit: @yi908478-oss

/-
A finite verification of the band in this step. I retain the 34 classes
modulo 9240 and only the 40 list-valued exclusions. This leaves 196
integers, for which there are 182 proper divisors and 14 explicit triples.
Neither primality of those 14 nor any search for the triples is trusted.
-/

namespace UnitBand

private def avoids (r : ℕ) : List ℕ → Bool
  | [] => true
  | v::vs => (r != v) && avoids r vs

private theorem avoids_of_notmem {r : ℕ} {vs : List ℕ} (h : r ∉ vs) :
    avoids r vs = true := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    rw [List.mem_cons,not_or] at h
    rw [avoids,Bool.and_eq_true,bne_iff_ne]
    exact ⟨h.1,ih h.2⟩

private def base : List ℕ := [1,169,289,361,529,841,961,1369,1681,1849,2041,2209,2521,2641,2689,2809,3361,3481,3529,3721,4321,4489,5041,5161,5329,5569,6169,6241,6889,7561,7681,7921,8089,8761]

private def keep (p : ℕ) : Bool :=
  avoids (p%17) [10,11,12,14] &&
  (avoids (p%19) [8,12,14,15,18] &&
  (avoids (p%23) [7,10,11,15,17,19,20,21,22] &&
  (avoids (p%29) [18,19,26] &&
  (avoids (p%31) [15,22,23,24,27,29,30] &&
  (avoids (p%41) [26,27,30,34,35,38] &&
  (avoids (p%43) [20,28,32,39,42] &&
  (avoids (p%47) [11,15,20,22,23,31,35,39,40,41,43,44,45,46] &&
  (avoids (p%53) [23,30,35,50] &&
  (avoids (p%59) [23,39,42,44,47,52,55,56,58] &&
  (avoids (p%61) [26,38,54] &&
  (avoids (p%67) [32,44,52,63,66] &&
  (avoids (p%71) [23,34,35,47,52,55,56,59,63,65,67,68,69,70] &&
  (avoids (p%73) [34,52,53,58,62,66] &&
  (avoids (p%79) [24,39,56,63,71,75,77,78] &&
  (avoids (p%83) [47,55,71,76,79,80,82] &&
  (avoids (p%89) [38,58,59,66,74,82,83,86] &&
  (avoids (p%97) [58,82,83,90] &&
  (avoids (p%101) [67,72,74,86,94,98] &&
  (avoids (p%103) [44,48,51,80,87,88,94,95,96,99,101,102] &&
  (avoids (p%107) [68,71,80,84,93,95,96,103,104,106] &&
  (avoids (p%109) [51,62,86,90,98,99] &&
  (avoids (p%113) [54,75,90,94,107,110] &&
  (avoids (p%127) [63,111,112,119,123,125,126] &&
  (avoids (p%131) [56,87,95,96,116,119,120,124,127,128,130] &&
  (avoids (p%137) [82,90,91,102,114,131,134] &&
  (avoids (p%139) [68,92,101,104,108,111,119,128,132,135,138] &&
  (avoids (p%149) [99,126,134,136,139,146] &&
  (avoids (p%151) [75,96,112,120,132,135,140,143,147,149,150] &&
  (avoids (p%157) [38,62,94,98,112,134,142,150] &&
  (avoids (p%163) [76,80,108,116,128,148,159,162] &&
  (avoids (p%167) [23,55,82,83,95,111,119,131,139,143,151,155,159,160,161,163,164,165,166] &&
  (avoids (p%173) [74,102,110,115,134,162,166,170] &&
  (avoids (p%179) [119,143,164,167,175,176,178] &&
  (avoids (p%181) [118,155,158,174] &&
  (avoids (p%191) [47,63,83,94,95,119,127,140,143,155,159,167,168,175,176,179,183,185,187,188,189,190] &&
  (avoids (p%193) [90,154,178] &&
  (avoids (p%197) [118,131,179,186,194] &&
  (avoids (p%199) [99,142,159,173,176,183,191,192,195,197,198] &&
  (avoids (p%211) [104,140,164,207,210])))))))))))))))))))))))))))))))))))))))

private def band (r : ℕ) : List ℕ :=
  ((List.range' 108 217).map (fun q => 9240*q+r)).filter
    (fun p => decide (1000000 < p ∧ p ≤ 3000000) && keep p)

private def Result (p : ℕ) : Prop :=
  p.Prime → ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧
    (4/p : ℚ) = 1/x + 1/y + 1/z

private inductive Cert where
  | factor (t : ℕ)
  | triple (x y z : ℕ)

private def check (p : ℕ) : Cert → Bool
  | .factor t => decide (1 < t ∧ t < p ∧ p % t = 0)
  | .triple x y z => decide (1 ≤ x ∧ x < y ∧ y < z ∧
      4*x*y*z = p*(x*y+x*z+y*z))

private theorem checked {p : ℕ} {c : Cert} (h : check p c = true) : Result p := by
  intro hp
  cases c with
  | factor t =>
    simp only [check,decide_eq_true_eq] at h
    obtain ⟨lo,hi,eq⟩ := h
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero eq) with e | e <;> omega
  | triple x y z =>
    simp only [check,decide_eq_true_eq] at h
    obtain ⟨hx,xy,yz,eq⟩ := h
    refine ⟨x,y,z,hx,xy,yz,?_⟩
    have fact : 4 * (x : ℚ) * y * z = p * (x * y + x * z + y * z) := by
      exact_mod_cast eq
    have hp' : 0 < p := hp.pos
    have hx' : 0 < x := hx
    have hy' := hx'.trans xy
    have hz' := hy'.trans yz
    field_simp
    linarith only [fact]

private def scan : List ℕ → List Cert → Bool
  | [], [] => true
  | p::ps, c::cs => check p c && scan ps cs
  | _, _ => false

private def Complete (r : ℕ) : Prop := ∀ p ∈ band r, Result p

private theorem verify {r : ℕ} (cs : List Cert) (h : scan (band r) cs = true) :
    Complete r := by
  unfold Complete
  generalize band r = ps at *
  induction ps generalizing cs with
  | nil => simp
  | cons p ps ih =>
    cases cs with
    | nil => simp [scan] at h
    | cons c cs =>
      rw [scan,Bool.and_eq_true] at h
      intro z hz
      rcases List.mem_cons.mp hz with rfl | rest
      · exact checked h.1
      · exact ih cs h.2 z rest

private theorem join {r : ℕ} {rs : List ℕ} (hr : Complete r)
    (h : ∀ a ∈ rs, Complete a) : ∀ a ∈ r::rs, Complete a := by
  intro a ha
  rcases List.mem_cons.mp ha with rfl | ha
  · exact hr
  · exact h a ha

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem row1 : Complete 1 :=
  verify [.factor 13,.factor 19,.factor 29,.factor 1231,.factor 1429,.factor 23,.factor 13] (by rfl)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem row169 : Complete 169 :=
  verify [.factor 71,.factor 1373,.factor 1483,.factor 1553,.factor 1597,.factor 1637] (by rfl)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem row289 : Complete 289 :=
  verify [.factor 1117,.factor 1193,.factor 23,.factor 1523] (by rfl)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem row361 : Complete 361 :=
  verify [.factor 1031,.factor 1279,.factor 53,.factor 13,.factor 1559,.triple 651513 154356459960 5091889408488840] (by rfl)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem row529 : Complete 529 :=
  verify [.factor 1013,.factor 1297,.triple 441347 41009521870 786931715163430,.factor 29,.factor 23,.factor 37,.triple 702377 103858974178 3793278391556875546,.factor 17] (by rfl)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem row841 : Complete 841 :=
  verify [.triple 265862 40401452968 139949711875384,.factor 1049,.triple 295891 116735016100 91049425165228853900,.factor 13,.factor 1511,.factor 23,.factor 1709] (by rfl)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem row961 : Complete 961 :=
  verify [.factor 1109,.factor 1201,.factor 1439,.factor 1571] (by rfl)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem row1369 : Complete 1369 :=
  verify [.factor 13,.factor 1283,.factor 59,.factor 1423,.factor 19,.factor 31,.factor 1657] (by rfl)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem row1681 : Complete 1681 :=
  verify [.factor 1009,.factor 1301,.triple 437019 21829099050 182574928863450,.factor 1471,.factor 1499,.factor 1609,.factor 17] (by rfl)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem row1849 : Complete 1849 :=
  verify [.factor 17,.factor 19,.factor 1583,.factor 1693] (by rfl)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem row2041 : Complete 2041 :=
  verify [.factor 587,.factor 31] (by rfl)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem row2209 : Complete 2209 :=
  verify [.factor 1097,.factor 1213,.factor 29,.factor 13,.factor 1367,.factor 1433,.factor 1493,.factor 373] (by rfl)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem row2521 : Complete 2521 :=
  verify [] (by rfl)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem row2641 : Complete 2641 :=
  verify [.factor 1319,.triple 437255 40255007016 359218430464920,.factor 17,.triple 714454 136117823712 10689266499147214556448] (by rfl)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem row2689 : Complete 2689 :=
  verify [.factor 1063,.factor 1093,.factor 1217,.factor 29,.factor 23,.factor 523,.factor 1723] (by rfl)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem row2809 : Complete 2809 :=
  verify [.factor 31,.factor 89,.factor 31,.factor 13,.factor 29,.factor 1487,.factor 1663] (by rfl)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem row3361 : Complete 3361 :=
  verify [.factor 419] (by rfl)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem row3481 : Complete 3481 :=
  verify [.factor 1019,.factor 1151,.factor 19,.factor 1291,.factor 1459,.factor 1481,.factor 1621] (by rfl)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem row3529 : Complete 3529 :=
  verify [.factor 17,.factor 31,.factor 1163,.factor 19,.factor 1427] (by rfl)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem row3721 : Complete 3721 :=
  verify [.factor 17,.factor 1171,.factor 163,.factor 1381,.factor 13,.factor 17,.factor 1601,.factor 1699] (by rfl)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem row4321 : Complete 4321 :=
  verify [.factor 23,.factor 1229,.factor 73,.factor 1361,.factor 43,.factor 17,.factor 1669,.factor 19] (by rfl)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem row4489 : Complete 4489 :=
  verify [.factor 1033,.factor 1123,.factor 1187,.factor 1277,.factor 1453,.factor 1607,.factor 1627] (by rfl)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem row5041 : Complete 5041 :=
  verify [.factor 1051,.factor 17,.factor 1259,.factor 13,.factor 23,.factor 1721,.factor 17] (by rfl)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem row5161 : Complete 5161 :=
  verify [.factor 269,.triple 666571 592421864230 4405401654860488849070,.factor 73] (by rfl)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem row5329 : Complete 5329 :=
  verify [.triple 306254 53594843757 1546680841589535396654,.factor 13,.factor 1327,.factor 1613] (by rfl)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem row5569 : Complete 5569 :=
  verify [.factor 29,.factor 1237,.factor 1447,.factor 23] (by rfl)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem row6169 : Complete 6169 :=
  verify [.factor 1103,.factor 17,.factor 29,.factor 1543,.factor 1697] (by rfl)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem row6241 : Complete 6241 :=
  verify [.factor 1069,.factor 17,.factor 23,.factor 13,.factor 1531,.factor 1549,.factor 1619] (by rfl)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem row6889 : Complete 6889 :=
  verify [.factor 19,.triple 320511 11740638422 198052829540718,.factor 1303,.factor 31,.factor 17,.factor 1567,.factor 1667,.triple 713206 135642699712 10614774222071937040448] (by rfl)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem row7561 : Complete 7561 :=
  verify [.factor 1021,.factor 1091,.factor 151,.factor 23,.factor 1289,.factor 1399,.factor 41] (by rfl)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem row7681 : Complete 7681 :=
  verify [.factor 1039,.factor 1061,.factor 1249,.factor 31,.factor 37,.factor 19,.factor 1579,.factor 29] (by rfl)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem row7921 : Complete 7921 :=
  verify [.triple 420094 47061450444 2726904342397596,.factor 1321,.factor 1409,.factor 1451] (by rfl)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem row8089 : Complete 8089 :=
  verify [.factor 17,.factor 1087,.factor 1153,.factor 13,.factor 1223,.factor 1307,.factor 13,.triple 598009 52980009346 4369953764679866,.factor 199,.factor 13] (by rfl)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem row8761 : Complete 8761 :=
  verify [.factor 1129,.factor 1181,.factor 19,.factor 1489,.factor 37] (by rfl)

private theorem allBands : ∀ a ∈ base, Complete a := by
  unfold base
  refine join row1 ?_
  refine join row169 ?_
  refine join row289 ?_
  refine join row361 ?_
  refine join row529 ?_
  refine join row841 ?_
  refine join row961 ?_
  refine join row1369 ?_
  refine join row1681 ?_
  refine join row1849 ?_
  refine join row2041 ?_
  refine join row2209 ?_
  refine join row2521 ?_
  refine join row2641 ?_
  refine join row2689 ?_
  refine join row2809 ?_
  refine join row3361 ?_
  refine join row3481 ?_
  refine join row3529 ?_
  refine join row3721 ?_
  refine join row4321 ?_
  refine join row4489 ?_
  refine join row5041 ?_
  refine join row5161 ?_
  refine join row5329 ?_
  refine join row5569 ?_
  refine join row6169 ?_
  refine join row6241 ?_
  refine join row6889 ?_
  refine join row7561 ?_
  refine join row7681 ?_
  refine join row7921 ?_
  refine join row8089 ?_
  refine join row8761 ?_
  simp

private theorem solve {p : ℕ} (hp : p.Prime) (hl : 1000000 < p) (hr : p ≤ 3000000)
    (hres : p%9240 ∈ base) (ok : keep p = true) :
    ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧ (4/p : ℚ) = 1/x + 1/y + 1/z := by
  refine allBands (p % 9240) hres p ?_ hp
  rw [band,List.mem_filter,Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨List.mem_map.mpr ⟨p/9240,?_,Nat.div_add_mod p 9240⟩,⟨hl,hr⟩,ok⟩
  rw [List.mem_range'_1]
  omega

end UnitBand

open UnitBand

set_option maxHeartbeats 900000 in
theorem OMA.solution : OMA.R_Erdos242_erdos_242_R2_H2_R2_H2_R1.H1 := by
  intro p hp hl hr hres _ _ _ _ _ _
  intro x17 x19 x23 x29 x31 _ x41 x43 x47 x53 x59 x61 x67 x71 x73 x79 x83 x89 x97 x101 x103 x107 x109 x113 x127 x131 x137 x139 x149 x151 x157 x163 x167 x173 x179 x181 x191 x193 x197 x199 x211
  apply solve hp hl hr hres
  simp only [keep, Bool.and_eq_true]
  exact ⟨avoids_of_notmem x17,
    avoids_of_notmem x19,
    avoids_of_notmem x23,
    avoids_of_notmem x29,
    avoids_of_notmem x31,
    avoids_of_notmem x41,
    avoids_of_notmem x43,
    avoids_of_notmem x47,
    avoids_of_notmem x53,
    avoids_of_notmem x59,
    avoids_of_notmem x61,
    avoids_of_notmem x67,
    avoids_of_notmem x71,
    avoids_of_notmem x73,
    avoids_of_notmem x79,
    avoids_of_notmem x83,
    avoids_of_notmem x89,
    avoids_of_notmem x97,
    avoids_of_notmem x101,
    avoids_of_notmem x103,
    avoids_of_notmem x107,
    avoids_of_notmem x109,
    avoids_of_notmem x113,
    avoids_of_notmem x127,
    avoids_of_notmem x131,
    avoids_of_notmem x137,
    avoids_of_notmem x139,
    avoids_of_notmem x149,
    avoids_of_notmem x151,
    avoids_of_notmem x157,
    avoids_of_notmem x163,
    avoids_of_notmem x167,
    avoids_of_notmem x173,
    avoids_of_notmem x179,
    avoids_of_notmem x181,
    avoids_of_notmem x191,
    avoids_of_notmem x193,
    avoids_of_notmem x197,
    avoids_of_notmem x199,
    avoids_of_notmem x211⟩
