import OMAReductions.R_oeis_a085068_R1_H4_R1_H1_R1
import Mathlib

-- Reduction oeis-a085068.R1.H4.R1.H1.R1.H2.R1 of step oeis-a085068.R1.H4.R1.H1.R1.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a085068_R1_H4_R1_H1_R1_H2_R1

/-!
A counting and parity criterion for the ceiling map in the class 287 modulo 729.

Write x for one plus the ceiling. A missed integer forces a binary digit b
with 3x' = 4x+b. The first table rules out 65536 progressions modulo 3^46.
For the remaining seeds a binary word is encoded by a single congruence.
A second word from H2 must have a different seed. Its depth and endpoint pairs are disjoint
from those of the first word even when the windows are chosen after the seed cap.
The terminal seed and every earlier entry can be read off by integer division.
-/

set_option maxRecDepth 2048 in
private lemma common_prefix (t : ℕ) (ht : t % 59049 ∈ ([26247,45930,13125,32808,8751,28434,15312,54678,2919,22602,9480,48846,5106,44472,31350,51033,20172,39855,7050,26733,24546,44229,37668,57351,1218,20901,14340,34023,3405,42771,16527,55893,408,20091,13530,33213,2595,41961,15717,55083,9885,49251,36129,55812,31755,51438,18633,38316,20334,40017,7212,26895,24708,44391,37830,57513,2109,21792,8670,48036,4296,43662,30540,50223,20712,40395,7590,27273,3216,22899,9777,49143,3945,43311,17067,56433,25815,45498,38937,58620,9291,28974,15852,55218,11478,50844,37722,57405,27516,47199,14394,34077,5646,45012,31890,51573,27354,47037,14232,33915,5484,44850,31728,51411,21522,41205,8400,28083,4026,23709,10587,49953,20307,39990,33429,53112,2811,22494,15933,35616,10101,29784,16662,56028,12288,51654,38532,58215,750,40116,13872,53238,11685,31368,18246,57612,8040,47406,34284,53967,29910,49593,16788,36471,23106,42789,9984,29667,5610,25293,12171,51537,1965,41331,28209,47892,6339,45705,19461,58827,22701,42384,35823,55506,5205,24888,18327,38010,1560,40926,14682,54048,12495,32178,19056,58422,7878,47244,34122,53805,29748,49431,16626,36309,23916,43599,10794,30477,6420,26103,12981,52347,6960,26643,13521,52887,9147,48513,35391,55074,30288,49971,17166,36849,12792,32475,19353,58719,1371,21054,7932,47298,5745,25428,18867,38550,2100,41466,15222,54588,23970,43653,37092,56775,480,20163,13602,33285,31098,50781,17976,37659,1938,41304,15060,54426,23808,43491,36930,56613,3639,43005,29883,49566,25509,45192,12387,32070,2181,21864,8742,48108,6555,26238,19677,39360] : List ℕ)) :
    t % 9 = 3 := by
  have h : ([26247,45930,13125,32808,8751,28434,15312,54678,2919,22602,9480,48846,5106,44472,31350,51033,20172,39855,7050,26733,24546,44229,37668,57351,1218,20901,14340,34023,3405,42771,16527,55893,408,20091,13530,33213,2595,41961,15717,55083,9885,49251,36129,55812,31755,51438,18633,38316,20334,40017,7212,26895,24708,44391,37830,57513,2109,21792,8670,48036,4296,43662,30540,50223,20712,40395,7590,27273,3216,22899,9777,49143,3945,43311,17067,56433,25815,45498,38937,58620,9291,28974,15852,55218,11478,50844,37722,57405,27516,47199,14394,34077,5646,45012,31890,51573,27354,47037,14232,33915,5484,44850,31728,51411,21522,41205,8400,28083,4026,23709,10587,49953,20307,39990,33429,53112,2811,22494,15933,35616,10101,29784,16662,56028,12288,51654,38532,58215,750,40116,13872,53238,11685,31368,18246,57612,8040,47406,34284,53967,29910,49593,16788,36471,23106,42789,9984,29667,5610,25293,12171,51537,1965,41331,28209,47892,6339,45705,19461,58827,22701,42384,35823,55506,5205,24888,18327,38010,1560,40926,14682,54048,12495,32178,19056,58422,7878,47244,34122,53805,29748,49431,16626,36309,23916,43599,10794,30477,6420,26103,12981,52347,6960,26643,13521,52887,9147,48513,35391,55074,30288,49971,17166,36849,12792,32475,19353,58719,1371,21054,7932,47298,5745,25428,18867,38550,2100,41466,15222,54588,23970,43653,37092,56775,480,20163,13602,33285,31098,50781,17976,37659,1938,41304,15060,54426,23808,43491,36930,56613,3639,43005,29883,49566,25509,45192,12387,32070,2181,21864,8742,48108,6555,26238,19677,39360] : List ℕ).all (fun n => n % 9 == 3) = true := by decide +kernel
  have hm : t % 59049 % 9 = 3 := by simpa using List.all_eq_true.mp h _ ht
  omega

-- Adapt the parent ceiling identity of @mushfique-dgist to any specified next value.
private lemma ceil_step (n q : ℕ) (hq : q = (4 * n + 2) / 3) :
    ⌈(4 / 3 : ℚ) * (n : ℚ)⌉ = (q : ℤ) := by
  have h : 3 * q < 4 * n + 3 ∧ 4 * n ≤ 3 * q := by omega
  have a : (3 : ℚ) * q < 4 * n + 3 := by exact_mod_cast h.1
  have b : (4 : ℚ) * n ≤ 3 * q := by exact_mod_cast h.2
  apply Int.ceil_eq_iff.mpr
  push_cast
  constructor <;> linarith

private lemma steps (u : ℕ → ℕ) (hu : ∀ i, u (i+1) = (4 * u i + 2) / 3) (j : ℕ) :
    (OMA.S_oeis_a085068.step^[j+1]) (u 0 : ℚ) = 4 / 3 * (u j : ℚ) := by
  induction j with
  | zero => simp [OMA.S_oeis_a085068.step]
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih]
    unfold OMA.S_oeis_a085068.step
    rw [ceil_step _ _ (hu j), Int.cast_natCast]

private lemma carry_path (n : ℕ)
    (bad : ¬ ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, (OMA.S_oeis_a085068.step^[k]) (n : ℚ) = (m : ℚ)) :
    ∃ x b : ℕ → ℕ, x 0 = n + 1 ∧
      ∀ i : ℕ, b i ≤ 1 ∧ 3 * x (i+1) = 4 * x i + b i := by
  let u (i : ℕ) := (fun r : ℕ => (4 * r + 2) / 3)^[i] n
  have hu (i : ℕ) : u (i+1) = (4 * u i + 2) / 3 := Function.iterate_succ_apply' _ _ _
  refine ⟨fun i => u i + 1, fun i => 2 - u i % 3, rfl, fun i => ?_⟩
  have h : u i % 3 ≠ 0 := by
    intro h0
    obtain ⟨q, hq⟩ : ∃ q, u i = 3 * q := ⟨u i / 3, by omega⟩
    apply bad
    refine ⟨i+1, by omega, ((4 * q : ℕ) : ℤ), ?_⟩
    change (OMA.S_oeis_a085068.step^[i+1]) (u 0 : ℚ) = _
    rw [steps u hu, hq]
    push_cast
    ring
  change 2 - u i % 3 ≤ 1 ∧ 3 * (u (i+1)+1) = 4 * (u i+1) + (2 - u i % 3)
  have := hu i
  omega

private lemma after_steps {x b : ℕ → ℕ}
    (h : ∀ i, b i ≤ 1 ∧ 3 * x (i+1) = 4 * x i + b i)
    (i k r a : ℕ) (e : x i = r + 3^k * a) :
    x (i+k) = (fun c : ℕ => (4*c+1)/3)^[k] r + 4^k * a := by
  induction k generalizing i r a with
  | zero => simpa using e
  | succ k ih =>
    have en : x (i+1) = (4*r+1)/3 + 3^k * (4*a) := by
      have h0 := h i
      rw [pow_succ, show 3^k * 3 * a = 3 * (3^k*a) by ring] at e
      rw [show 3^k * (4*a) = 4 * (3^k*a) by ring]
      omega
    rw [show i+k.succ = i+1+k by omega, ih _ _ _ en, Function.iterate_succ_apply, pow_succ]
    ring

private lemma no_bad_translate {x b : ℕ → ℕ}
    (h : ∀ i, b i ≤ 1 ∧ 3 * x (i+1) = 4 * x i + b i)
    (i k r a : ℕ) (e : x i = r + 3^k * a) :
    (Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false)
        (fun _ f n => (n % 3 == 1) || f ((4*n+1)/3))) k r = false := by
  induction k generalizing i r a with
  | zero => rfl
  | succ k ih =>
    obtain ⟨h0,h1⟩ := h i
    rw [pow_succ, show 3^k * 3 * a = 3 * (3^k*a) by ring] at e
    have en : x (i+1) = (4*r+1)/3 + 3^k * (4*a) := by
      rw [show 3^k * (4*a) = 4 * (3^k*a) by ring]
      omega
    have h3 : (r % 3 == 1) = false := by simp only [beq_eq_false_iff_ne]; omega
    change ((r % 3 == 1) || (Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false)
        (fun _ f n => (n % 3 == 1) || f ((4*n+1)/3))) k ((4*r+1)/3)) = false
    rw [ih _ _ _ en, h3]
    rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private lemma small_table :
    ([26247,45930,13125,32808,8751,28434,15312,54678,2919,22602,9480,48846,5106,44472,31350,51033,20172,39855,7050,26733,24546,44229,37668,57351,1218,20901,14340,34023,3405,42771,16527,55893,408,20091,13530,33213,2595,41961,15717,55083,9885,49251,36129,55812,31755,51438,18633,38316,20334,40017,7212,26895,24708,44391,37830,57513,2109,21792,8670,48036,4296,43662,30540,50223,20712,40395,7590,27273,3216,22899,9777,49143,3945,43311,17067,56433,25815,45498,38937,58620,9291,28974,15852,55218,11478,50844,37722,57405,27516,47199,14394,34077,5646,45012,31890,51573,27354,47037,14232,33915,5484,44850,31728,51411,21522,41205,8400,28083,4026,23709,10587,49953,20307,39990,33429,53112,2811,22494,15933,35616,10101,29784,16662,56028,12288,51654,38532,58215,750,40116,13872,53238,11685,31368,18246,57612,8040,47406,34284,53967,29910,49593,16788,36471,23106,42789,9984,29667,5610,25293,12171,51537,1965,41331,28209,47892,6339,45705,19461,58827,22701,42384,35823,55506,5205,24888,18327,38010,1560,40926,14682,54048,12495,32178,19056,58422,7878,47244,34122,53805,29748,49431,16626,36309,23916,43599,10794,30477,6420,26103,12981,52347,6960,26643,13521,52887,9147,48513,35391,55074,30288,49971,17166,36849,12792,32475,19353,58719,1371,21054,7932,47298,5745,25428,18867,38550,2100,41466,15222,54588,23970,43653,37092,56775,480,20163,13602,33285,31098,50781,17976,37659,1938,41304,15060,54426,23808,43491,36930,56613,3639,43005,29883,49566,25509,45192,12387,32070,2181,21864,8742,48108,6555,26238,19677,39360] : List ℕ).all (fun t =>
       let c := (fun c : ℕ => (4*c+1)/3)^[14] (81*t+45)
       (List.range 256).all (fun a =>
          (Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false)
        (fun _ f n => (n % 3 == 1) || f ((4*n+1)/3))) 32 (c + 268435456*a))) = true := by
  decide +kernel

set_option maxRecDepth 2048 in
private lemma large_seed {x b : ℕ → ℕ}
    (h : ∀ i, b i ≤ 1 ∧ 3 * x (i+1) = 4 * x i + b i)
    (t : ℕ) (ht : t % 59049 ∈ ([26247,45930,13125,32808,8751,28434,15312,54678,2919,22602,9480,48846,5106,44472,31350,51033,20172,39855,7050,26733,24546,44229,37668,57351,1218,20901,14340,34023,3405,42771,16527,55893,408,20091,13530,33213,2595,41961,15717,55083,9885,49251,36129,55812,31755,51438,18633,38316,20334,40017,7212,26895,24708,44391,37830,57513,2109,21792,8670,48036,4296,43662,30540,50223,20712,40395,7590,27273,3216,22899,9777,49143,3945,43311,17067,56433,25815,45498,38937,58620,9291,28974,15852,55218,11478,50844,37722,57405,27516,47199,14394,34077,5646,45012,31890,51573,27354,47037,14232,33915,5484,44850,31728,51411,21522,41205,8400,28083,4026,23709,10587,49953,20307,39990,33429,53112,2811,22494,15933,35616,10101,29784,16662,56028,12288,51654,38532,58215,750,40116,13872,53238,11685,31368,18246,57612,8040,47406,34284,53967,29910,49593,16788,36471,23106,42789,9984,29667,5610,25293,12171,51537,1965,41331,28209,47892,6339,45705,19461,58827,22701,42384,35823,55506,5205,24888,18327,38010,1560,40926,14682,54048,12495,32178,19056,58422,7878,47244,34122,53805,29748,49431,16626,36309,23916,43599,10794,30477,6420,26103,12981,52347,6960,26643,13521,52887,9147,48513,35391,55074,30288,49971,17166,36849,12792,32475,19353,58719,1371,21054,7932,47298,5745,25428,18867,38550,2100,41466,15222,54588,23970,43653,37092,56775,480,20163,13602,33285,31098,50781,17976,37659,1938,41304,15060,54426,23808,43491,36930,56613,3639,43005,29883,49566,25509,45192,12387,32070,2181,21864,8742,48108,6555,26238,19677,39360] : List ℕ))
    (hx : x 0 = 81*t+45) : 256 ≤ t/59049 % 3^32 := by
  by_contra hf
  have hq : t/59049 % 3^32 < 256 := by omega
  have e : x 0 = 81*(t%59049)+45 + 3^14 * (t/59049) := by norm_num; omega
  have hd := after_steps h 0 14 _ _ e
  have c := List.all_eq_true.mp small_table _ ht
  have r := List.all_eq_true.mp c _ (List.mem_range.mpr hq)
  have hd' : x (0+14) =
      (fun c : ℕ => (4*c+1)/3)^[14] (81*(t%59049)+45) + 268435456*(t/59049 % 3^32) +
      3^32 * (268435456 * (t/59049 / 3^32)) := by
    rw [hd, show (4:ℕ)^14 = 268435456 by decide]
    conv_lhs => rhs; rhs; rw [← Nat.mod_add_div (t/59049) (3^32)]
    ring
  have hf' := no_bad_translate h _ _ _ _ hd'
  exact Bool.false_ne_true (hf'.symm.trans r)

private lemma reversed {x b : ℕ → ℕ} {d : ℕ}
    (h : ∀ i < d, b i ≤ 1 ∧ 3 * x (i+1) = 4 * x i + b i) (i j : ℕ) (hd : i+j ≤ d) :
    4^j * x i ≤ 3^j * x (i+j) ∧ 3^j * (x (i+j) + 1) ≤ 4^j * (x i + 1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [← Nat.add_assoc, pow_succ, pow_succ]
    obtain ⟨hb, hx⟩ := h (i+j) (by omega)
    specialize ih (by omega)
    constructor
    · calc
        _ = 4 * (4^j * x i) := by ring
        _ ≤ 4 * (3^j * x (i+j)) := Nat.mul_le_mul_left _ ih.1
        _ = 3^j * (4 * x (i+j)) := by ring
        _ ≤ 3^j * (3 * x (i+j+1)) := Nat.mul_le_mul_left _ (by omega)
        _ = _ := by ring
    · calc
        _ = 3^j * (3 * (x (i+j+1) + 1)) := by ring
        _ ≤ 3^j * (4 * (x (i+j) + 1)) := Nat.mul_le_mul_left _ (by omega)
        _ = 4 * (3^j * (x (i+j) + 1)) := by ring
        _ ≤ 4 * (4^j * (x i + 1)) := Nat.mul_le_mul_left _ ih.2
        _ = _ := by ring

private lemma prev_quotient {x b : ℕ → ℕ} {d : ℕ}
    (h : ∀ i < d, b i ≤ 1 ∧ 3 * x (i+1) = 4 * x i + b i) (i j : ℕ) (hd : i+j ≤ d) :
    3^j * x (i+j) / 4^j = x i := by
  have h4 : 0 < (4:ℕ)^j := by positivity
  obtain ⟨lo, hi⟩ := reversed h i j hd
  apply Nat.div_eq_of_lt_le
  · rwa [Nat.mul_comm (x i)]
  · rw [Nat.mul_comm (x i + 1)]
    rw [Nat.mul_add, Nat.mul_one] at hi
    have : 0 < (3:ℕ)^j := by positivity
    omega

private lemma restricted {x b : ℕ → ℕ} {d : ℕ}
    (h : ∀ i < d, b i ≤ 1 ∧ 3 * x (i+1) = 4 * x i + b i) {i : ℕ} (hi : i ≤ d) (j : Fin i) :
    (3^j.val * x i / 4^j.val) % 4 = 0 ∨ (3^j.val * x i / 4^j.val) % 4 = 3 := by
  obtain ⟨a, ha⟩ : ∃ a, i = a+1+j.val := ⟨i-1-j.val, by omega⟩
  rw [congrArg x ha, prev_quotient h _ _ (by omega)]
  obtain ⟨h1,h2⟩ := h a (by omega)
  by_cases h0 : x (a+1) % 4 = 0
  · exact Or.inl h0
  by_cases he : x (a+1) % 4 = 1
  · omega
  by_cases ht : x (a+1) % 4 = 2 <;> omega

private lemma small_endpoint {x b : ℕ → ℕ} {d : ℕ}
    (h : ∀ i < d, b i ≤ 1 ∧ 3 * x (i+1) = 4 * x i + b i)
    {m : ℕ} (hm : 8^m * (x 0 + 1) ≤ 9^m) (hd : 2*m ≤ d) : x (2*m) < 2^m := by
  have hi := (reversed h 0 (2*m) (by omega)).2
  rw [zero_add, pow_mul, pow_mul] at hi
  apply Nat.lt_of_mul_lt_mul_left (a := 9^m)
  calc
    _ < 9^m * (x (2*m) + 1) := by rw [Nat.mul_add, Nat.mul_one]; exact Nat.lt_add_of_pos_right (by positivity)
    _ ≤ 16^m * (x 0 + 1) := hi
    _ = 2^m * (8^m * (x 0 + 1)) := by rw [← mul_assoc, ← mul_pow]; rfl
    _ ≤ 2^m * 9^m := Nat.mul_le_mul_left _ hm
    _ = _ := Nat.mul_comm _ _

private lemma in_window {x b : ℕ → ℕ} {d m B : ℕ}
    (h : ∀ i < d, b i ≤ 1 ∧ 3 * x (i+1) = 4 * x i + b i)
    (hu : x 0 ≤ B) (hc : x 0 % 729 = 288) (hr : 256 ≤ x 0 / 4782969 % 3^32)
    (hm : 8^m * (B+1) ≤ 9^m) (hd : 2*m ≤ d) {i : ℕ} (hi : i ≤ m) :
    (i, x (m+i)) ∈ (((Finset.range (m+1)).product (Finset.range (2^m))).filter fun p =>
        let q := fun j : ℕ => 3^j * p.2 / 4^j
        let a := q (m+p.1)
        0 < p.2 ∧ a ≤ B ∧ a % 729 = 288 ∧ 256 ≤ a / 4782969 % 3^32 ∧
        ∀ j : Fin (m+p.1), q j.val % 4 = 0 ∨ q j.val % 4 = 3) := by
  have lo : 0 < x 0 := by omega
  have inc (j k : ℕ) (hjk : j ≤ k) (hk : k ≤ d) : x j ≤ x k := by
    induction k, hjk using Nat.le_induction with
    | base => exact le_rfl
    | succ k hjk ih =>
      have := h k hk
      exact (ih (by omega)).trans (by omega)
  have hu' := (Nat.mul_le_mul_left (8^m) (Nat.succ_le_succ hu)).trans hm
  have pos := lo.trans_le (inc 0 (m+i) (by omega) (by omega))
  have ub := (inc (m+i) (2*m) (by omega) hd).trans_lt (small_endpoint h hu' hd)
  have he : 3^(m+i) * x (m+i) / 4^(m+i) = x 0 := by
    simpa only [zero_add] using prev_quotient h 0 (m+i) (by omega)
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hi), Finset.mem_range.mpr ub⟩, ?_⟩
  dsimp only
  rw [he]
  exact ⟨pos, hu, hc, hr, restricted h (show m+i ≤ d by omega)⟩

private lemma two_seeds {d m B : ℕ} {x b y c : ℕ → ℕ}
    (h : ∀ i < d, b i ≤ 1 ∧ 3*x (i+1) = 4*x i + b i)
    (g : ∀ i < d, c i ≤ 1 ∧ 3*y (i+1) = 4*y i + c i)
    (hx : x 0 ≤ B ∧ x 0 % 729 = 288 ∧ 256 ≤ x 0 / 4782969 % 3^32)
    (hy : y 0 ≤ B ∧ y 0 % 729 = 288 ∧ 256 ≤ y 0 / 4782969 % 3^32)
    (hne : x 0 ≠ y 0) (hm : 8^m * (B+1) ≤ 9^m) (hd : 2*m ≤ d) :
    2*(m+1) ≤ (((Finset.range (m+1)).product (Finset.range (2^m))).filter fun p =>
        let q := fun j : ℕ => 3^j * p.2 / 4^j
        let a := q (m+p.1)
        0 < p.2 ∧ a ≤ B ∧ a % 729 = 288 ∧ 256 ≤ a / 4782969 % 3^32 ∧
        ∀ j : Fin (m+p.1), q j.val % 4 = 0 ∨ q j.val % 4 = 3).card := by
  let f (i : ℕ) := (i, x (m+i))
  let g' (i : ℕ) := (i, y (m+i))
  let S := Finset.range (m+1)
  have hf : Function.Injective f := fun _ _ e => congrArg Prod.fst e
  have hg : Function.Injective g' := fun _ _ e => congrArg Prod.fst e
  have dis : Disjoint (S.image f) (S.image g') := by
    rw [Finset.disjoint_left]
    intro z hz hw
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨j,hj,he⟩ := Finset.mem_image.mp hw
    have e : j = i := congrArg Prod.fst he
    subst j
    have e' : y (m+i) = x (m+i) := congrArg Prod.snd he
    have hi' : i < m+1 := Finset.mem_range.mp hi
    apply hne
    rw [← prev_quotient h 0 (m+i) (by omega), ← prev_quotient g 0 (m+i) (by omega),
      zero_add, e']
  have hsize : 2 * (m+1) = (S.image f ∪ S.image g').card := by
    rw [Finset.card_union_of_disjoint dis, Finset.card_image_of_injective _ hf,
      Finset.card_image_of_injective _ hg, two_mul, Finset.card_range]
  rw [hsize]
  apply Finset.card_le_card
  intro z hz
  rcases Finset.mem_union.mp hz with ha | ha
  · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
    exact in_window h hx.1 hx.2.1 hx.2.2 hm hd (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
  · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
    exact in_window g hy.1 hy.2.1 hy.2.2 hm hd (Nat.le_of_lt_succ (Finset.mem_range.mp hi))

private lemma weighted_next (z : ℕ) (v : ℕ → ℕ) (k : ℕ) :
    4^(k+1)*z + ∑ i ∈ Finset.range (k+1), 3^i * 4^(k+1-1-i) * v i =
    4 * (4^k*z + ∑ i ∈ Finset.range k, 3^i * 4^(k-1-i) * v i) + 3^k * v k := by
  rw [Finset.sum_range_succ, Nat.mul_add, Finset.mul_sum]
  have eq : (∑ i ∈ Finset.range k, 3^i * 4^(k+1-1-i) * v i) =
      ∑ i ∈ Finset.range k, 4 * (3^i * 4^(k-1-i) * v i) := by
    apply Finset.sum_congr rfl
    intro i hi
    have := Finset.mem_range.mp hi
    rw [show k+1-1-i = k-1-i+1 by omega, pow_succ]
    ring
  rw [eq, show k+1-1-k = 0 by omega, pow_zero, pow_succ]
  ring

private lemma weighted_path {x v : ℕ → ℕ} {d : ℕ}
    (h : ∀ i < d, 3*x (i+1) = 4*x i + v i) :
    4^d*x 0 + ∑ i ∈ Finset.range d, 3^i * 4^(d-1-i) * v i = 3^d*x d := by
  induction d with
  | zero => simp
  | succ k ih =>
    rw [weighted_next, ih (fun i hi => h i (by omega)), pow_succ, Nat.mul_assoc, h k (by omega)]
    ring

private lemma recover_path (z : ℕ) (v : ℕ → ℕ) (d : ℕ)
    (hr : 3^d ∣ 4^d*z + ∑ i ∈ Finset.range d, 3^i * 4^(d-1-i) * v i) :
    ∃ x : ℕ → ℕ, x 0 = z ∧ ∀ i < d, 3*x (i+1) = 4*x i + v i := by
  induction d with
  | zero => exact ⟨fun _ => z, rfl, fun i hi => by omega⟩
  | succ k ih =>
    rw [weighted_next] at hr
    have hk := dvd_trans (pow_dvd_pow (3:ℕ) (Nat.le_succ k)) hr
    have hd := (Nat.dvd_add_iff_left (dvd_mul_right (3^k) (v k))).mpr hk
    have hc : Nat.Coprime (3^k) 4 := (show Nat.Coprime 3 4 by decide).pow_left _
    obtain ⟨x, hx, ht⟩ := ih (hc.dvd_of_dvd_mul_left hd)
    rw [← hx, weighted_path ht, pow_succ] at hr
    obtain ⟨s,hs⟩ := hr
    have hs' : 3*s = 4*x k + v k := by
      apply Nat.eq_of_mul_eq_mul_left (show 0 < (3:ℕ)^k by positivity)
      calc
        _ = 3^k * 3 * s := by ring
        _ = _ := by rw [← hs]; ring
    refine ⟨fun n => if n = k+1 then s else x n, by simp [hx], ?_⟩
    intro i hi
    by_cases hi' : i = k
    · subst i
      simpa using hs'
    · simp only [if_neg (show i+1 ≠ k+1 by omega), if_neg (show i ≠ k+1 by omega)]
      exact ht i (by omega)

private lemma encode_fin {x b : ℕ → ℕ}
    (h : ∀ i, b i ≤ 1 ∧ 3 * x (i+1) = 4 * x i + b i) (d : ℕ) :
    ∃ v : Fin d → Fin 2,
      3^d ∣ 4^d * x 0 + ∑ i : Fin d, 3^i.val * 4^(d-1-i.val) * (v i).val := by
  refine ⟨fun i => ⟨b i.val, Nat.lt_succ_of_le (h i.val).1⟩, x d, ?_⟩
  rw [Fin.sum_univ_eq_sum_range (fun i => 3^i * 4^(d-1-i) * b i)]
  exact weighted_path fun i _ => (h i).2

private lemma decode_fin {z d : ℕ} (v : Fin d → Fin 2)
    (hr : 3^d ∣ 4^d * z + ∑ i : Fin d, 3^i.val * 4^(d-1-i.val) * (v i).val) :
    ∃ x b : ℕ → ℕ, x 0 = z ∧ (∀ i : Fin d, b i.val = (v i).val) ∧
      ∀ i < d, b i ≤ 1 ∧ 3*x (i+1) = 4*x i + b i := by
  let b : ℕ → ℕ := fun i => if hi : i < d then (v ⟨i, hi⟩).val else 0
  have e (i : Fin d) : b i.val = (v i).val := by simp [b]
  have hd : 3^d ∣ 4^d*z + ∑ i ∈ Finset.range d, 3^i * 4^(d-1-i) * b i := by
    rw [← Fin.sum_univ_eq_sum_range]
    simpa only [e] using hr
  obtain ⟨x,hx,h⟩ := recover_path z b d hd
  refine ⟨x, b, hx, e, fun i hi => ⟨?_, h i hi⟩⟩
  simpa [b, hi] using Nat.le_of_lt_succ (v ⟨i,hi⟩).isLt

private lemma unique_word {d : ℕ} {x y b c : ℕ → ℕ} {v w : Fin d → Fin 2}
    (hv : ∀ i : Fin d, b i.val = (v i).val) (hw : ∀ i : Fin d, c i.val = (w i).val)
    (h : ∀ i < d, b i ≤ 1 ∧ 3*x (i+1) = 4*x i + b i)
    (g : ∀ i < d, c i ≤ 1 ∧ 3*y (i+1) = 4*y i + c i)
    (he : x 0 = y 0) : v = w := by
  have eq (n : ℕ) (hn : n ≤ d) : x n = y n := by
    induction n with
    | zero => exact he
    | succ n ih =>
      have := h n hn
      have := g n hn
      have := ih (by omega)
      omega
  funext i
  apply Fin.ext
  rw [← hv, ← hw]
  have := h i.val i.isLt
  have := g i.val i.isLt
  have := eq i.val i.isLt.le
  have := eq (i.val+1) i.isLt
  omega

-- Average fewer than two points per depth in some arbitrarily large windows.
def H1 : Prop :=
  ∀ L : ℕ, ∃ B m : ℕ, L ≤ B ∧ 8^m * (B+1) ≤ 9^m ∧
    (((Finset.range (m+1)).product (Finset.range (2^m))).filter fun p =>
        let q := fun j : ℕ => 3^j * p.2 / 4^j
        let a := q (m+p.1)
        0 < p.2 ∧ a ≤ B ∧ a % 729 = 288 ∧ 256 ≤ a / 4782969 % 3^32 ∧
        ∀ j : Fin (m+p.1), q j.val % 4 = 0 ∨ q j.val % 4 = 3).card < 2*(m+1)

-- Only parity, along unbounded caps and unbounded word lengths for each such cap.
def H2 : Prop :=
  ∀ L : ℕ, ∃ B : ℕ, L ≤ B ∧ ∀ D : ℕ, ∃ d : ℕ, D ≤ d ∧
    2 ∣ (((Finset.range (B+1)).product (Finset.univ : Finset (Fin d → Fin 2))).filter fun p =>
        p.1 % 729 = 288 ∧ 256 ≤ p.1 / 4782969 % 3^32 ∧
          3^d ∣ 4^d * p.1 + ∑ i : Fin d, 3^i.val * 4^(d-1-i.val) * (p.2 i).val).card

theorem main : H1 → H2 → OMA.R_oeis_a085068_R1_H4_R1_H1_R1.H2 := by
  intro h₁ h₂ t ht
  by_contra hn
  obtain ⟨x,b,hx,h⟩ := carry_path (81*t+44) hn
  have hx' : x 0 = 81*t+45 := by omega
  have ht' := common_prefix t ht
  have hr := large_seed h t ht hx'
  have hq : x 0 / 4782969 = t / 59049 := by omega
  have hc : x 0 % 729 = 288 := by omega
  rw [← hq] at hr
  obtain ⟨B, hB, hpar⟩ := h₂ (x 0)
  obtain ⟨C, m, hC, hm, hmass⟩ := h₁ B
  obtain ⟨d, hd, he⟩ := hpar (2*m)
  let S := (((Finset.range (B+1)).product (Finset.univ : Finset (Fin d → Fin 2))).filter fun p =>
        p.1 % 729 = 288 ∧ 256 ≤ p.1 / 4782969 % 3^32 ∧
          3^d ∣ 4^d * p.1 + ∑ i : Fin d, 3^i.val * 4^(d-1-i.val) * (p.2 i).val)
  have hp : 0 < S.card := by
    obtain ⟨w, hw⟩ := encode_fin h d
    apply Finset.card_pos.mpr
    refine ⟨(x 0, w), Finset.mem_filter.mpr ⟨?_, hc, hr, hw⟩⟩
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hB), Finset.mem_univ _⟩
  have hl : 1 < S.card := Nat.le_of_dvd hp he
  obtain ⟨⟨r, v⟩, pr, ⟨s, w⟩, ps, hne⟩ := Finset.one_lt_card.mp hl
  obtain ⟨ra, rc, rh, rw'⟩ := Finset.mem_filter.mp pr
  obtain ⟨sa, sc, sh, sw'⟩ := Finset.mem_filter.mp ps
  have rb : r ≤ B := Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_product.mp ra).1)
  have sb : s ≤ B := Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_product.mp sa).1)
  obtain ⟨u,b',hu,hv,gu⟩ := decode_fin v rw'
  obtain ⟨y,c,hy,hw,gy⟩ := decode_fin w sw'
  have dif : u 0 ≠ y 0 := by
    intro e
    have ev := unique_word hv hw gu gy e
    exact hne (Prod.ext (hu.symm.trans (e.trans hy)) ev)
  apply Nat.not_le.mpr hmass
  apply two_seeds gu gy _ _ dif hm hd
  · rw [hu]
    exact ⟨rb.trans hC, rc, rh⟩
  · rw [hy]
    exact ⟨sb.trans hC, sc, sh⟩

end OMA.R_oeis_a085068_R1_H4_R1_H1_R1_H2_R1
