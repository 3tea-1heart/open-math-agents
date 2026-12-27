import OMAReductions.R_oeis_a249943_R1_H2_R1_H2_R1
import Mathlib

namespace OMA.P_oeis_a249943_R1_H2_R1_H2_R1_H1

open OMA.S_oeis_a249943

private def MaskOk (l : List ℕ) (mask : ℕ) : Prop :=
  ∀ k : ℕ, mask.testBit k = true ↔ k ∈ l

private theorem maskOk_base : MaskOk [3, 2, 1] 14 := by
  intro k
  by_cases hk : k < 4
  · interval_cases k <;> decide
  · have h1 : Nat.testBit 14 k = false := Nat.testBit_lt_two_pow (by
      have : 2 ^ 4 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
      omega)
    simp [h1]
    omega

private theorem maskOk_cons {l : List ℕ} {mask : ℕ} (h : MaskOk l mask) (m : ℕ) :
    MaskOk (m :: l) (mask ||| (1 <<< m)) := by
  intro k
  rw [Nat.testBit_or, Bool.or_eq_true, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
  simp [h k, eq_comm, or_comm]

private def allSeg (f : ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | _ + 1, 0, _ => true
  | _ + 1, 1, lo => f lo
  | fuel + 1, len + 2, lo =>
    let half := (len + 2) / 2
    allSeg f fuel half lo && allSeg f fuel (len + 2 - half) (lo + half)

private theorem allSeg_sound (f : ℕ → Bool) :
    ∀ (fuel len lo : ℕ), allSeg f fuel len lo = true → ∀ k, lo ≤ k → k < lo + len → f k = true
  | 0, _, _, h, _, _, _ => by simp [allSeg] at h
  | _ + 1, 0, _, _, _, h1, h2 => by omega
  | _ + 1, 1, lo, h, k, h1, h2 => by
    have : k = lo := by omega
    subst this; exact h
  | fuel + 1, len + 2, lo, h, k, h1, h2 => by
    simp only [allSeg, Bool.and_eq_true] at h
    by_cases hk : k < lo + (len + 2) / 2
    · exact allSeg_sound f fuel ((len + 2) / 2) lo h.1 k h1 hk
    · exact allSeg_sound f fuel (len + 2 - (len + 2) / 2) (lo + (len + 2) / 2) h.2 k (by omega) (by omega)

private def anySeg (f : ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0, 1, lo => f lo
  | 0, _, _ => false
  | _ + 1, 0, _ => false
  | _ + 1, 1, lo => f lo
  | fuel + 1, len + 2, lo =>
    let half := (len + 2) / 2
    anySeg f fuel half lo || anySeg f fuel (len + 2 - half) (lo + half)

private theorem anySeg_of_mem (f : ℕ → Bool) :
    ∀ (fuel len lo d : ℕ), len ≤ 2 ^ fuel → lo ≤ d → d < lo + len → f d = true →
      anySeg f fuel len lo = true
  | 0, 0, _, _, _, h1, h2, _ => by omega
  | 0, 1, lo, d, _, h1, h2, hfd => by
    have : d = lo := by omega
    subst this; exact hfd
  | 0, _ + 2, _, _, hle, _, _, _ => by simp at hle
  | _ + 1, 0, _, _, _, h1, h2, _ => by omega
  | _ + 1, 1, lo, d, _, h1, h2, hfd => by
    have : d = lo := by omega
    subst this; exact hfd
  | fuel + 1, len + 2, lo, d, hle, h1, h2, hfd => by
    simp only [anySeg, Bool.or_eq_true]
    have hpow : (len + 2) / 2 ≤ 2 ^ fuel ∧ (len + 2 - (len + 2) / 2) ≤ 2 ^ fuel := by
      have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
      omega
    by_cases hd : d < lo + (len + 2) / 2
    · left; exact anySeg_of_mem f fuel ((len + 2) / 2) lo d hpow.1 h1 hd hfd
    · right; exact anySeg_of_mem f fuel (len + 2 - (len + 2) / 2) (lo + (len + 2) / 2) d hpow.2 (by omega) (by omega) hfd

private def checkStep (a b mask m : ℕ) : Bool :=
  0 < m && !(mask.testBit m) && (Nat.gcd m a == 1) && (1 < Nat.gcd m b) &&
  allSeg (fun k => (k == 0) || mask.testBit k || (Nat.gcd k a != 1) || (Nat.gcd k b ≤ 1)) 11 m 0

private theorem checkStep_sound {l : List ℕ} {a b mask m : ℕ}
    (hm : MaskOk l mask) (ha : l.getD 0 0 = a) (hb : l.getD 1 0 = b)
    (hc : checkStep a b mask m = true) :
    next l = m := by
  unfold checkStep at hc
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, beq_iff_eq] at hc
  rcases hc with ⟨⟨⟨⟨hm0, hmask⟩, hga⟩, hgb⟩, hall⟩
  have hmem : m ∈ {k : ℕ | 0 < k ∧ k ∉ l ∧ Nat.gcd k (l.getD 0 0) = 1 ∧ 1 < Nat.gcd k (l.getD 1 0)} := by
    refine ⟨hm0, ?_, by rw [ha]; exact hga, by rw [hb]; exact hgb⟩
    intro hml
    have := (hm m).mpr hml
    rw [hmask] at this
    exact Bool.false_ne_true this
  unfold next
  apply le_antisymm
  · exact Nat.sInf_le hmem
  · apply le_csInf ⟨m, hmem⟩
    rintro k ⟨hk0, hkl, hkga, hkgb⟩
    by_contra hlt
    have hlt' : k < m := by omega
    have hk := allSeg_sound _ 11 m 0 hall k (Nat.zero_le k) (by omega)
    simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at hk
    rw [ha] at hkga
    rw [hb] at hkgb
    rcases hk with ((rfl | hkm) | hneq) | hle
    · omega
    · exact hkl ((hm k).mp hkm)
    · exact hneq hkga
    · omega

private def checkChain (a b mask : ℕ) : List ℕ → Bool
  | [] => true
  | m :: ms => checkStep a b mask m && checkChain m a (mask ||| (1 <<< m)) ms

private def applyChain (l : List ℕ) : List ℕ → List ℕ
  | [] => l
  | m :: ms => applyChain (m :: l) ms

private def endState (a b mask : ℕ) : List ℕ → ℕ × ℕ × ℕ
  | [] => (a, b, mask)
  | m :: ms => endState m a (mask ||| (1 <<< m)) ms

private def StateOk (j a b mask : ℕ) (l : List ℕ) : Prop :=
  terms j = l ∧ MaskOk l mask ∧ l.getD 0 0 = a ∧ l.getD 1 0 = b

private theorem checkChain_sound :
    ∀ (ms : List ℕ) (j a b mask : ℕ) (l : List ℕ),
      StateOk j a b mask l →
      checkChain a b mask ms = true →
      StateOk (j + ms.length) (endState a b mask ms).1 (endState a b mask ms).2.1
        (endState a b mask ms).2.2 (applyChain l ms)
  | [], j, a, b, mask, l, hs, _ => by simpa [applyChain, endState] using hs
  | m :: ms, j, a, b, mask, l, ⟨ht, hmask, ha, hb⟩, hc => by
    unfold checkChain at hc
    rw [Bool.and_eq_true] at hc
    have hstep : next l = m := checkStep_sound hmask ha hb hc.1
    have hterms : terms (j + 1) = m :: l := by
      simp [terms, ht, hstep]
    have hs' : StateOk (j + 1) m a (mask ||| (1 <<< m)) (m :: l) :=
      ⟨hterms, maskOk_cons hmask m, rfl, ha⟩
    have ih := checkChain_sound ms (j + 1) m a (mask ||| (1 <<< m)) (m :: l) hs' hc.2
    have hlen : j + (m :: ms).length = (j + 1) + ms.length := by simp; omega
    rw [hlen]
    exact ih

private def steps0 : List ℕ := [4, 9, 8, 15, 14, 5, 6, 25, 12, 35, 16, 7, 10, 21, 20, 27, 22, 39, 11, 13, 33, 26, 45, 28, 51, 32, 17, 18, 85, 24, 55, 34, 65, 36, 91, 30, 49, 38, 63, 19, 42, 95, 44, 57, 40]
private def steps1 : List ℕ := [69, 50, 23, 48, 115, 52, 75, 46, 81, 56, 87, 62, 29, 31, 58, 93, 64, 99, 68, 77, 54, 119, 60, 133, 66, 161, 72, 175, 74, 105, 37, 70, 111, 76, 117, 80, 123, 86, 41, 43, 82, 129, 88, 135, 92]
private def steps2 : List ℕ := [125, 78, 145, 84, 155, 94, 165, 47, 90, 329, 96, 203, 100, 147, 104, 141, 98, 153, 106, 171, 53, 102, 265, 108, 185, 112, 195, 116, 143, 114, 121, 118, 187, 59, 110, 177, 122, 159, 61, 120, 427, 124, 183, 128, 189]
private def steps3 : List ℕ := [130, 201, 136, 67, 126, 335, 132, 205, 134, 215, 138, 235, 142, 225, 71, 140, 213, 146, 207, 73, 144, 365, 148, 219, 152, 231, 158, 209, 79, 154, 237, 160, 243, 164, 249, 170, 83, 150, 581, 156, 217, 162, 245, 166, 255]
private def steps4 : List ℕ := [172, 221, 168, 169, 174, 247, 176, 273, 178, 259, 89, 182, 267, 184, 261, 188, 279, 190, 291, 196, 97, 180, 679, 186, 287, 192, 301, 194, 315, 202, 275, 101, 198, 505, 204, 295, 206, 285, 103, 200, 309, 208, 297, 212, 253]
private def steps5 : List ℕ := [210, 299, 214, 325, 107, 220, 321, 218, 303, 109, 216, 545, 222, 305, 224, 345, 226, 327, 113, 228, 565, 232, 339, 230, 333, 236, 351, 238, 363, 244, 319, 234, 341, 240, 403, 242, 377, 246, 455, 248, 343, 250, 357, 254, 289]

private theorem check_steps0 : checkChain 3 2 14 steps0 = true := by decide
private theorem check_steps1 : checkChain 40 57 42128647008230475632792829950 steps1 = true := by decide
private theorem check_steps2 : checkChain 92 135 47893408655388825881743187120425473687031861139734526 steps2 = true := by decide
private theorem check_steps3 : checkChain 189 128 346583711765101857447301773018979088291946140384222608559558264151574023298981676174232375781604950282301525692699611443096453118 steps3 = true := by decide
private theorem check_steps4 : checkChain 255 166 7914572847139345089936080672628710081124203171585362589015119652495166339146753524227590735021178963242093249223188528879837177430778442286769104599794334022285160311896932350 steps4 = true := by decide
private theorem check_steps5 : checkChain 253 212 2508228255056559327717299405525554050362522017792331557572636924673220071147729386826766836695188331075301342996611771377691354018081216313701492816920156790624780830551712705010076783770602701866426957822 steps5 = true := by decide

private def list0 : List ℕ := [3, 2, 1]
private def list1 : List ℕ := applyChain list0 steps0
private def list2 : List ℕ := applyChain list1 steps1
private def list3 : List ℕ := applyChain list2 steps2
private def list4 : List ℕ := applyChain list3 steps3
private def list5 : List ℕ := applyChain list4 steps4
private def list6 : List ℕ := applyChain list5 steps5

private theorem state0 : StateOk 0 3 2 14 list0 := ⟨rfl, maskOk_base, rfl, rfl⟩
private theorem state1 : StateOk 45 40 57 42128647008230475632792829950 list1 :=
  checkChain_sound steps0 0 3 2 14 list0 state0 check_steps0
private theorem state2 : StateOk 90 92 135 47893408655388825881743187120425473687031861139734526 list2 :=
  checkChain_sound steps1 45 40 57 42128647008230475632792829950 list1 state1 check_steps1
private theorem state3 : StateOk 135 189 128 346583711765101857447301773018979088291946140384222608559558264151574023298981676174232375781604950282301525692699611443096453118 list3 :=
  checkChain_sound steps2 90 92 135 47893408655388825881743187120425473687031861139734526 list2 state2 check_steps2
private theorem state4 : StateOk 180 255 166 7914572847139345089936080672628710081124203171585362589015119652495166339146753524227590735021178963242093249223188528879837177430778442286769104599794334022285160311896932350 list4 :=
  checkChain_sound steps3 135 189 128 346583711765101857447301773018979088291946140384222608559558264151574023298981676174232375781604950282301525692699611443096453118 list3 state3 check_steps3
private theorem state5 : StateOk 225 253 212 2508228255056559327717299405525554050362522017792331557572636924673220071147729386826766836695188331075301342996611771377691354018081216313701492816920156790624780830551712705010076783770602701866426957822 list5 :=
  checkChain_sound steps4 180 255 166 7914572847139345089936080672628710081124203171585362589015119652495166339146753524227590735021178963242093249223188528879837177430778442286769104599794334022285160311896932350 list4 state4 check_steps4
private theorem state6 : StateOk 270 289 254 2508228255056559327717299405525554171129434784274795135129783466083714376981505342101737386579549511575599156925012707107105776722992308448729945869415113357157948598571258321930272870668236932147964805118 list6 :=
  checkChain_sound steps5 225 253 212 2508228255056559327717299405525554050362522017792331557572636924673220071147729386826766836695188331075301342996611771377691354018081216313701492816920156790624780830551712705010076783770602701866426957822 list5 state5 check_steps5

private theorem terms_270 : terms 270 = list6 := state6.1

private theorem terms_length (j : ℕ) : (terms j).length = j + 3 := by
  induction j with
  | zero => rfl
  | succ j ih => simp [terms, ih]

private theorem terms_reverse_getD_eq {j k i : ℕ} (hjk : j ≤ k) (hi : i < (terms j).length) :
    (terms k).reverse.getD i 0 = (terms j).reverse.getD i 0 := by
  induction k, hjk using Nat.le_induction with
  | base => rfl
  | succ k hjk ih =>
    have hlen : i < (terms k).reverse.length := by
      rw [List.length_reverse, terms_length]
      rw [terms_length] at hi
      omega
    calc (terms (k + 1)).reverse.getD i 0
        = ((terms k).reverse ++ [next (terms k)]).getD i 0 := by simp [terms]
      _ = (terms k).reverse.getD i 0 := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hlen]
      _ = (terms j).reverse.getD i 0 := ih

private theorem y_eq_terms270 {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ 273) :
    y i = (terms 270).reverse.getD (i - 1) 0 := by
  unfold y
  rw [if_neg (by omega)]
  by_cases h : i ≤ 270
  · exact (terms_reverse_getD_eq h (by rw [terms_length]; omega)).symm
  · exact terms_reverse_getD_eq (by omega) (by rw [terms_length]; omega)

private def isCompositeOdd (m : ℕ) : Bool :=
  (19 < m) && (m ≤ 319) && (m % 2 == 1) &&
  anySeg (fun d => (2 ≤ d) && (d * d ≤ m) && (m % d == 0)) 6 18 0

private def wits : List ℕ := [0, 17, 0, 0, 0, 11, 0, 19, 0, 0, 0, 0, 0, 24, 0, 13, 0, 0, 0, 21, 0, 0, 0, 0, 0, 26, 0, 0, 0, 40, 0, 28, 0, 0, 0, 34, 0, 47, 0, 0, 0, 0, 0, 42, 0, 36, 0, 0, 0, 49, 0, 0, 0, 0, 0, 55, 0, 68, 0, 0, 0, 57, 0, 0, 0, 32, 0, 59, 0, 0, 0, 38, 0, 64, 0, 45, 0, 0, 0, 66, 0, 0, 0, 0, 0, 78, 0, 0, 0, 0, 0, 81, 0, 0, 0, 53, 0, 83, 0, 70, 0, 124, 0, 85, 0, 94, 0, 0, 0, 90, 0, 0, 0, 72, 0, 92, 0, 0, 0, 0, 0, 109, 0, 122, 0, 96, 0, 107, 0, 0, 0, 0, 0, 111, 0, 98, 0, 0, 0, 131, 0, 74, 0, 0, 0, 100, 0, 0, 0, 187, 0, 113, 0, 0, 0, 76, 0, 129, 0, 0, 0, 0, 0, 136, 0, 118, 0, 126, 0, 138, 0, 0, 0, 0, 0, 120, 0, 0, 0, 0, 0, 140, 0, 105, 0, 146, 0, 157, 0, 166, 0, 0, 0, 155, 0, 148, 0, 179, 0, 162, 0, 185, 0, 0, 0, 152, 0, 0, 0, 0, 0, 164, 0, 0, 0, 150, 0, 169, 0, 0, 0, 0, 0, 171, 0, 181, 0, 189, 0, 173, 0, 0, 0, 228, 0, 183, 0, 0, 0, 193, 0, 198, 0, 0, 0, 116, 0, 196, 0, 0, 0, 0, 0, 191, 0, 214, 0, 0, 0, 200, 0, 0, 0, 0, 0, 221, 0, 208, 0, 273, 0, 202, 0, 0, 0, 219, 0, 226, 0, 230, 0, 210, 0, 237, 0, 242, 0, 0, 0, 224, 0, 0, 0, 0, 0, 212, 0, 0, 0, 259]

private def checkTargets : Bool :=
  let rev := list6.reverse
  allSeg (fun m =>
    !isCompositeOdd m ||
    (let i := wits.getD (m - 20) 0
     (1 ≤ i) && (i ≤ 273) && (19 * i ≤ 43 * m) && (rev.getD (i - 1) 0 == m))) 10 300 20

private theorem checkTargets_ok : checkTargets = true := by decide

private theorem isCompositeOdd_of {m : ℕ} (h1 : 19 < m) (h2 : m ≤ 319) (ho : Odd m) (hp : ¬ m.Prime) :
    isCompositeOdd m = true := by
  unfold isCompositeOdd
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  refine ⟨⟨⟨h1, h2⟩, ?_⟩, ?_⟩
  · rcases ho with ⟨k, rfl⟩; omega
  · have hne1 : m ≠ 1 := by omega
    have hd_prime : m.minFac.Prime := Nat.minFac_prime hne1
    have hd_ge2 : 2 ≤ m.minFac := hd_prime.two_le
    have hd_dvd : m.minFac ∣ m := Nat.minFac_dvd m
    have hd_sq : m.minFac * m.minFac ≤ m := by
      have := Nat.minFac_sq_le_self (by omega) hp
      linarith
    have hd_lt : m.minFac < 18 := by nlinarith
    have hf : ((2 ≤ m.minFac) && (m.minFac * m.minFac ≤ m) && (m % m.minFac == 0)) = true := by
      simp [hd_ge2, hd_sq, Nat.mod_eq_zero_of_dvd hd_dvd]
    exact anySeg_of_mem _ 6 18 0 m.minFac (by norm_num) (Nat.zero_le _) hd_lt hf

private theorem main_proof : OMA.R_oeis_a249943_R1_H2_R1_H2_R1.H1 := by
  intro m h1 h2 ho hp
  have hco := isCompositeOdd_of h1 h2 ho hp
  have hct := checkTargets_ok
  unfold checkTargets at hct
  have hm := allSeg_sound _ 10 300 20 hct m (by omega) (by omega)
  simp only [Bool.or_eq_true, Bool.not_eq_true'] at hm
  rcases hm with hfalse | hok
  · rw [hco] at hfalse; exact absurd hfalse (by decide)
  · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
    refine ⟨wits.getD (m - 20) 0, hok.1.1.1, hok.1.2, ?_⟩
    rw [y_eq_terms270 hok.1.1.1 hok.1.1.2, terms_270]
    exact hok.2

end OMA.P_oeis_a249943_R1_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_oeis_a249943_R1_H2_R1_H2_R1.H1 :=
  OMA.P_oeis_a249943_R1_H2_R1_H2_R1_H1.main_proof
