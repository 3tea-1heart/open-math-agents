import OMAReductions.R_oeis_a370394_R1_H3_R1_H3_R1

-- Reduction oeis-a370394.R1.H3.R1.H3.R1.H1.R1 of step oeis-a370394.R1.H3.R1.H3.R1.H1
-- Source: https://oeis.org/A370394
-- Credit: @keiichisince1986-bot
-- Credit: @Cameron-Lyons
-- Lifts t = (n / 4374) / 81 modulo 2187 = 729 * 3 (modulus 774840978 = 2 * 3^18),
-- eliminating 3176 of 3645 residue classes (87.13%) within at most 30 steps:
-- r0 in 6, 15, 33, 51: 668/729 eliminated each (61 surviving mod 729 each)
-- r0 = 60: 504/729 eliminated (225 surviving mod 729)

namespace OMA.R_oeis_a370394_R1_H3_R1_H3_R1_H1_R1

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

private def drops3 (r0 t0 : ℕ) : Bool :=
  let m := 774840978
  let b0 := 4374 * (81 * t0 + r0) + 3933
  let b1 := 4374 * (81 * (729 + t0) + r0) + 3933
  let b2 := 4374 * (81 * (1458 + t0) + r0) + 3933
  drops m b0 30 m b0 && drops m b1 30 m b1 && drops m b2 30 m b2

private theorem drops3_sound (r0 t : ℕ) (h : drops3 r0 (t % 729) = true) :
    ∃ k : ℕ, f^[k] (4374 * (81 * t + r0) + 3933) < 4374 * (81 * t + r0) + 3933 := by
  simp only [drops3, Bool.and_eq_true] at h
  rcases h with ⟨⟨h0, h1⟩, h2⟩
  let t0 := t % 729
  let c := (t / 729) % 3
  let u := t / 2187
  have hc : c = 0 ∨ c = 1 ∨ c = 2 := by omega
  rcases hc with hc0 | hc1 | hc2
  · obtain ⟨k, _, hk⟩ := drops_sound 774840978 (4374 * (81 * t0 + r0) + 3933) u 30
      774840978 (4374 * (81 * t0 + r0) + 3933) h0
    have heq : 774840978 * u + (4374 * (81 * t0 + r0) + 3933) = 4374 * (81 * t + r0) + 3933 := by
      dsimp [t0, c, u] at *; omega
    exact ⟨k, heq ▸ hk⟩
  · obtain ⟨k, _, hk⟩ := drops_sound 774840978 (4374 * (81 * (729 + t0) + r0) + 3933) u 30
      774840978 (4374 * (81 * (729 + t0) + r0) + 3933) h1
    have heq : 774840978 * u + (4374 * (81 * (729 + t0) + r0) + 3933) = 4374 * (81 * t + r0) + 3933 := by
      dsimp [t0, c, u] at *; omega
    exact ⟨k, heq ▸ hk⟩
  · obtain ⟨k, _, hk⟩ := drops_sound 774840978 (4374 * (81 * (1458 + t0) + r0) + 3933) u 30
      774840978 (4374 * (81 * (1458 + t0) + r0) + 3933) h2
    have heq : 774840978 * u + (4374 * (81 * (1458 + t0) + r0) + 3933) = 4374 * (81 * t + r0) + 3933 := by
      dsimp [t0, c, u] at *; omega
    exact ⟨k, heq ▸ hk⟩

private def checkTree (r0 mask : ℕ) : ℕ → ℕ → Bool
  | 0, t0 => decide (729 ≤ t0) || mask.testBit t0 || drops3 r0 t0
  | d + 1, t0 => checkTree r0 mask d t0 && checkTree r0 mask d (t0 + 2 ^ d)

private theorem checkTree_sound (r0 mask : ℕ) :
    ∀ d t0, checkTree r0 mask d t0 = true →
    ∀ t, t0 ≤ t → t < t0 + 2 ^ d → t < 729 → mask.testBit t = false → drops3 r0 t = true := by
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

private def E_6 : List ℕ :=
  [
    8, 14, 18, 20, 45, 47, 56, 62, 65, 74, 99, 101, 128, 143, 149, 154, 155, 173,
    180, 181, 191, 209, 224, 235, 236, 257, 261, 290, 299, 316, 317, 344, 359, 371, 396, 397,
    416, 443, 452, 467, 497, 500, 504, 527, 532, 533, 542, 560, 569, 578, 581, 587, 614, 623,
    640, 659, 662, 668, 695, 704, 710
  ]

private def mask_6 : ℕ := 5470705716858478083330756357382059253330985970176621414555665997533070742076558260667709103493324585287182839075229468748125652938449423839237840602197863029681183769011743170408591207868074948373507716320882606336

set_option maxRecDepth 4096 in
private theorem mask_6_eq : mask_6 = listMask E_6 := by decide

private theorem chk_6_0 : checkTree 6 mask_6 8 0 = true := by decide
private theorem chk_6_1 : checkTree 6 mask_6 8 256 = true := by decide
private theorem chk_6_2 : checkTree 6 mask_6 8 512 = true := by decide

private theorem all_drops_6 (t0 : ℕ) (ht0 : t0 < 729) (hbit : mask_6.testBit t0 = false) :
    drops3 6 t0 = true := by
  have hc : t0 / 256 = 0 ∨ t0 / 256 = 1 ∨ t0 / 256 = 2 := by omega
  rcases hc with h | h | h
  · exact checkTree_sound 6 mask_6 8 0 chk_6_0 t0 (by omega) (by omega) ht0 hbit
  · exact checkTree_sound 6 mask_6 8 256 chk_6_1 t0 (by omega) (by omega) ht0 hbit
  · exact checkTree_sound 6 mask_6 8 512 chk_6_2 t0 (by omega) (by omega) ht0 hbit

private def E_15 : List ℕ :=
  [
    6, 7, 26, 53, 62, 77, 107, 110, 114, 137, 142, 143, 152, 170, 179, 188, 191, 197,
    224, 233, 250, 269, 272, 278, 305, 314, 320, 347, 353, 357, 359, 384, 386, 395, 401, 404,
    413, 438, 440, 467, 482, 488, 493, 494, 512, 519, 520, 530, 548, 563, 574, 575, 596, 600,
    629, 638, 655, 656, 683, 698, 710
  ]

private def mask_15 : ℕ := 5387694237292574094203838443657658828276547569133939187281264357521824463928134492702456781909351023260747322162863583954276598874545302615887232442687791529359631764016651169442339348964697835456472713544106770624

set_option maxRecDepth 4096 in
private theorem mask_15_eq : mask_15 = listMask E_15 := by decide

private theorem chk_15_0 : checkTree 15 mask_15 8 0 = true := by decide
private theorem chk_15_1 : checkTree 15 mask_15 8 256 = true := by decide
private theorem chk_15_2 : checkTree 15 mask_15 8 512 = true := by decide

private theorem all_drops_15 (t0 : ℕ) (ht0 : t0 < 729) (hbit : mask_15.testBit t0 = false) :
    drops3 15 t0 = true := by
  have hc : t0 / 256 = 0 ∨ t0 / 256 = 1 ∨ t0 / 256 = 2 := by omega
  rcases hc with h | h | h
  · exact checkTree_sound 15 mask_15 8 0 chk_15_0 t0 (by omega) (by omega) ht0 hbit
  · exact checkTree_sound 15 mask_15 8 256 chk_15_1 t0 (by omega) (by omega) ht0 hbit
  · exact checkTree_sound 15 mask_15 8 512 chk_15_2 t0 (by omega) (by omega) ht0 hbit

private def E_33 : List ℕ :=
  [
    2, 11, 26, 56, 59, 63, 86, 91, 92, 101, 119, 128, 137, 140, 146, 173, 182, 199,
    218, 221, 227, 254, 263, 269, 296, 302, 306, 308, 333, 335, 344, 350, 353, 362, 387, 389,
    416, 431, 437, 442, 443, 461, 468, 469, 479, 497, 512, 523, 524, 545, 549, 578, 587, 604,
    605, 632, 647, 659, 684, 685, 704
  ]

private def mask_33 : ℕ := 84162415214688854162428051981814531225745141809244589987621470500638278727532833736974289630117759511476960100141684052482581343151229670903851404697375264144682624065396260881477778813088238761945869488517810180

set_option maxRecDepth 4096 in
private theorem mask_33_eq : mask_33 = listMask E_33 := by decide

private theorem chk_33_0 : checkTree 33 mask_33 8 0 = true := by decide
private theorem chk_33_1 : checkTree 33 mask_33 8 256 = true := by decide
private theorem chk_33_2 : checkTree 33 mask_33 8 512 = true := by decide

private theorem all_drops_33 (t0 : ℕ) (ht0 : t0 < 729) (hbit : mask_33.testBit t0 = false) :
    drops3 33 t0 = true := by
  have hc : t0 / 256 = 0 ∨ t0 / 256 = 1 ∨ t0 / 256 = 2 := by omega
  rcases hc with h | h | h
  · exact checkTree_sound 33 mask_33 8 0 chk_33_0 t0 (by omega) (by omega) ht0 hbit
  · exact checkTree_sound 33 mask_33 8 256 chk_33_1 t0 (by omega) (by omega) ht0 hbit
  · exact checkTree_sound 33 mask_33 8 512 chk_33_2 t0 (by omega) (by omega) ht0 hbit

private def E_51 : List ℕ :=
  [
    12, 31, 34, 40, 67, 76, 82, 109, 115, 119, 121, 146, 148, 157, 163, 166, 175, 200,
    202, 229, 244, 250, 255, 256, 274, 281, 282, 292, 310, 325, 336, 337, 358, 362, 391, 400,
    417, 418, 445, 460, 472, 497, 498, 517, 544, 553, 568, 598, 601, 605, 628, 633, 634, 643,
    661, 670, 679, 682, 688, 715, 724
  ]

private def mask_51 : ℕ := 88422800344160525712080870216158628870245951720649948803627489164127696422754681085379118634065336751832335766437379515857700821353500300445381685708676412251262494079479064837873865961189028372170446089003947821895680

set_option maxRecDepth 4096 in
private theorem mask_51_eq : mask_51 = listMask E_51 := by decide

private theorem chk_51_0 : checkTree 51 mask_51 8 0 = true := by decide
private theorem chk_51_1 : checkTree 51 mask_51 8 256 = true := by decide
private theorem chk_51_2 : checkTree 51 mask_51 8 512 = true := by decide

private theorem all_drops_51 (t0 : ℕ) (ht0 : t0 < 729) (hbit : mask_51.testBit t0 = false) :
    drops3 51 t0 = true := by
  have hc : t0 / 256 = 0 ∨ t0 / 256 = 1 ∨ t0 / 256 = 2 := by omega
  rcases hc with h | h | h
  · exact checkTree_sound 51 mask_51 8 0 chk_51_0 t0 (by omega) (by omega) ht0 hbit
  · exact checkTree_sound 51 mask_51 8 256 chk_51_1 t0 (by omega) (by omega) ht0 hbit
  · exact checkTree_sound 51 mask_51 8 512 chk_51_2 t0 (by omega) (by omega) ht0 hbit

private def E_60 : List ℕ :=
  [
    1, 2, 5, 17, 18, 20, 28, 29, 32, 33, 34, 38, 43, 44, 45, 47, 56, 59,
    61, 62, 65, 70, 74, 79, 80, 82, 83, 86, 88, 90, 92, 98, 104, 110, 115, 117,
    119, 122, 124, 125, 126, 128, 137, 140, 141, 146, 155, 160, 163, 164, 167, 169, 171, 173,
    174, 179, 188, 191, 196, 201, 205, 206, 207, 209, 211, 216, 218, 221, 227, 230, 233, 234,
    236, 238, 243, 244, 245, 248, 250, 252, 254, 255, 260, 261, 263, 272, 275, 277, 286, 288,
    290, 292, 295, 297, 299, 302, 304, 305, 308, 317, 326, 331, 332, 333, 335, 336, 341, 342,
    344, 347, 353, 358, 362, 369, 373, 374, 378, 379, 380, 383, 384, 385, 386, 389, 398, 403,
    407, 411, 417, 421, 422, 423, 425, 428, 431, 434, 439, 449, 450, 454, 458, 459, 461, 464,
    465, 466, 467, 468, 470, 473, 476, 477, 479, 487, 488, 491, 500, 503, 504, 506, 509, 512,
    515, 518, 520, 529, 531, 533, 542, 545, 546, 547, 548, 551, 552, 554, 557, 558, 560, 569,
    574, 576, 578, 584, 589, 590, 593, 594, 596, 599, 601, 605, 612, 623, 626, 627, 632, 635,
    638, 639, 641, 646, 650, 660, 665, 673, 674, 677, 680, 682, 683, 686, 692, 693, 697, 702,
    704, 707, 713, 716, 719, 720, 722, 725, 727
  ]

private def mask_60 : ℕ := 913229048062787902810063220028504821418452271174116544032034848171792094456317086087243255807603978920090582598794548830807454963967841943532580677358538693657123675347955089426150651838260207452276281107371277170376742

set_option maxRecDepth 4096 in
private theorem mask_60_eq : mask_60 = listMask E_60 := by decide

private theorem chk_60_0 : checkTree 60 mask_60 8 0 = true := by decide
private theorem chk_60_1 : checkTree 60 mask_60 8 256 = true := by decide
private theorem chk_60_2 : checkTree 60 mask_60 8 512 = true := by decide

private theorem all_drops_60 (t0 : ℕ) (ht0 : t0 < 729) (hbit : mask_60.testBit t0 = false) :
    drops3 60 t0 = true := by
  have hc : t0 / 256 = 0 ∨ t0 / 256 = 1 ∨ t0 / 256 = 2 := by omega
  rcases hc with h | h | h
  · exact checkTree_sound 60 mask_60 8 0 chk_60_0 t0 (by omega) (by omega) ht0 hbit
  · exact checkTree_sound 60 mask_60 8 256 chk_60_1 t0 (by omega) (by omega) ht0 hbit
  · exact checkTree_sound 60 mask_60 8 512 chk_60_2 t0 (by omega) (by omega) ht0 hbit

def H1 : Prop := ∀ t : ℕ, ∀ r0 : ℕ,
  ((r0 = 6 ∧ t % 729 ∈ ([
    8, 14, 18, 20, 45, 47, 56, 62, 65, 74, 99, 101, 128, 143, 149, 154, 155, 173,
    180, 181, 191, 209, 224, 235, 236, 257, 261, 290, 299, 316, 317, 344, 359, 371, 396, 397,
    416, 443, 452, 467, 497, 500, 504, 527, 532, 533, 542, 560, 569, 578, 581, 587, 614, 623,
    640, 659, 662, 668, 695, 704, 710
  ] : List ℕ)) ∨
   (r0 = 15 ∧ t % 729 ∈ ([
    6, 7, 26, 53, 62, 77, 107, 110, 114, 137, 142, 143, 152, 170, 179, 188, 191, 197,
    224, 233, 250, 269, 272, 278, 305, 314, 320, 347, 353, 357, 359, 384, 386, 395, 401, 404,
    413, 438, 440, 467, 482, 488, 493, 494, 512, 519, 520, 530, 548, 563, 574, 575, 596, 600,
    629, 638, 655, 656, 683, 698, 710
  ] : List ℕ))) →
  ∃ k : ℕ, f^[k] (4374 * (81 * t + r0) + 3933) < 4374 * (81 * t + r0) + 3933

def H2 : Prop := ∀ t : ℕ, ∀ r0 : ℕ,
  ((r0 = 33 ∧ t % 729 ∈ ([
    2, 11, 26, 56, 59, 63, 86, 91, 92, 101, 119, 128, 137, 140, 146, 173, 182, 199,
    218, 221, 227, 254, 263, 269, 296, 302, 306, 308, 333, 335, 344, 350, 353, 362, 387, 389,
    416, 431, 437, 442, 443, 461, 468, 469, 479, 497, 512, 523, 524, 545, 549, 578, 587, 604,
    605, 632, 647, 659, 684, 685, 704
  ] : List ℕ)) ∨
   (r0 = 51 ∧ t % 729 ∈ ([
    12, 31, 34, 40, 67, 76, 82, 109, 115, 119, 121, 146, 148, 157, 163, 166, 175, 200,
    202, 229, 244, 250, 255, 256, 274, 281, 282, 292, 310, 325, 336, 337, 358, 362, 391, 400,
    417, 418, 445, 460, 472, 497, 498, 517, 544, 553, 568, 598, 601, 605, 628, 633, 634, 643,
    661, 670, 679, 682, 688, 715, 724
  ] : List ℕ))) →
  ∃ k : ℕ, f^[k] (4374 * (81 * t + r0) + 3933) < 4374 * (81 * t + r0) + 3933

def H3 : Prop := ∀ t : ℕ, t % 729 ∈
  ([
    1, 2, 5, 17, 18, 20, 28, 29, 32, 33, 34, 38, 43, 44, 45, 47, 56, 59,
    61, 62, 65, 70, 74, 79, 80, 82, 83, 86, 88, 90, 92, 98, 104, 110, 115, 117,
    119, 122, 124, 125, 126, 128, 137, 140, 141, 146, 155, 160, 163, 164, 167, 169, 171, 173,
    174, 179, 188, 191, 196, 201, 205, 206, 207, 209, 211, 216, 218, 221, 227, 230, 233, 234,
    236, 238, 243, 244, 245, 248, 250, 252, 254, 255, 260, 261, 263, 272, 275, 277, 286, 288,
    290, 292, 295, 297, 299, 302, 304, 305, 308, 317, 326, 331, 332, 333, 335, 336, 341, 342,
    344, 347, 353, 358, 362, 369, 373, 374, 378, 379, 380, 383, 384, 385, 386, 389, 398, 403,
    407, 411, 417, 421, 422, 423, 425, 428, 431, 434, 439, 449, 450, 454, 458, 459, 461, 464,
    465, 466, 467, 468, 470, 473, 476, 477, 479, 487, 488, 491, 500, 503, 504, 506, 509, 512,
    515, 518, 520, 529, 531, 533, 542, 545, 546, 547, 548, 551, 552, 554, 557, 558, 560, 569,
    574, 576, 578, 584, 589, 590, 593, 594, 596, 599, 601, 605, 612, 623, 626, 627, 632, 635,
    638, 639, 641, 646, 650, 660, 665, 673, 674, 677, 680, 682, 683, 686, 692, 693, 697, 702,
    704, 707, 713, 716, 719, 720, 722, 725, 727
  ] : List ℕ) →
  ∃ k : ℕ, f^[k] (4374 * (81 * t + 60) + 3933) < 4374 * (81 * t + 60) + 3933

theorem main : H1 → H2 → H3 → OMA.R_oeis_a370394_R1_H3_R1_H3_R1.H1 := by
  intro h1 h2 h3 n hn hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with h6 | h15 | h33 | h51 | h60
  · have eqn : n = 4374 * (81 * (n / 4374 / 81) + 6) + 3933 := by omega
    rw [eqn]
    cases hbit : mask_6.testBit ((n / 4374 / 81) % 729)
    · exact drops3_sound 6 (n / 4374 / 81) (all_drops_6 _ (Nat.mod_lt _ (by decide)) hbit)
    · rw [mask_6_eq] at hbit
      exact h1 (n / 4374 / 81) 6 (Or.inl ⟨rfl, mem_of_testBit_listMask E_6 _ hbit⟩)
  · have eqn : n = 4374 * (81 * (n / 4374 / 81) + 15) + 3933 := by omega
    rw [eqn]
    cases hbit : mask_15.testBit ((n / 4374 / 81) % 729)
    · exact drops3_sound 15 (n / 4374 / 81) (all_drops_15 _ (Nat.mod_lt _ (by decide)) hbit)
    · rw [mask_15_eq] at hbit
      exact h1 (n / 4374 / 81) 15 (Or.inr ⟨rfl, mem_of_testBit_listMask E_15 _ hbit⟩)
  · have eqn : n = 4374 * (81 * (n / 4374 / 81) + 33) + 3933 := by omega
    rw [eqn]
    cases hbit : mask_33.testBit ((n / 4374 / 81) % 729)
    · exact drops3_sound 33 (n / 4374 / 81) (all_drops_33 _ (Nat.mod_lt _ (by decide)) hbit)
    · rw [mask_33_eq] at hbit
      exact h2 (n / 4374 / 81) 33 (Or.inl ⟨rfl, mem_of_testBit_listMask E_33 _ hbit⟩)
  · have eqn : n = 4374 * (81 * (n / 4374 / 81) + 51) + 3933 := by omega
    rw [eqn]
    cases hbit : mask_51.testBit ((n / 4374 / 81) % 729)
    · exact drops3_sound 51 (n / 4374 / 81) (all_drops_51 _ (Nat.mod_lt _ (by decide)) hbit)
    · rw [mask_51_eq] at hbit
      exact h2 (n / 4374 / 81) 51 (Or.inr ⟨rfl, mem_of_testBit_listMask E_51 _ hbit⟩)
  · have eqn : n = 4374 * (81 * (n / 4374 / 81) + 60) + 3933 := by omega
    rw [eqn]
    cases hbit : mask_60.testBit ((n / 4374 / 81) % 729)
    · exact drops3_sound 60 (n / 4374 / 81) (all_drops_60 _ (Nat.mod_lt _ (by decide)) hbit)
    · rw [mask_60_eq] at hbit
      exact h3 (n / 4374 / 81) (mem_of_testBit_listMask E_60 _ hbit)

end OMA.R_oeis_a370394_R1_H3_R1_H3_R1_H1_R1
