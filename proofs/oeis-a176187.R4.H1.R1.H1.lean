import OMAReductions.R_oeis_a176187_R4_H1_R1
import Mathlib

-- Credit: @jmillertasirio
/-
All iterates for every start up to 512 stay in a set of 544 states.
The maximum is 1236 and is reached after two steps from 309. For each
order we check the power and rule out division by any prime factor.
-/
namespace OrderClosure
open OMA.S_oeis_a176187

-- Bits above position 512 select the extra 31 states.
private def kept (n : ℕ) : Bool :=
  decide (n ≤ 512) || (decide (n ≤ 1236) && Nat.testBit 0x1000000000000000000000000000000000000000000000000000000400000000000000000410000000040000041000041000001410100010040010001000000000001010000010001410000000041000000400000410041000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 n)

private def exactOrder (n d : ℕ) : Bool :=
  let p := 2*n+1
  decide (0 < d ∧ 2^d % p = 1 % p) &&
    d.primeFactorsList.all fun q => decide (2^(d/q) % p ≠ 1 % p)

private theorem certify {n d : ℕ} (h : exactOrder n d = true) : f n = d := by
  simp only [exactOrder, Bool.and_eq_true, decide_eq_true_eq] at h
  have castIff (j : ℕ) : (2 : ZMod (2*n+1)) ^ j = 1 ↔
      (2:ℕ)^j % (2*n+1) = 1 % (2*n+1) := by
    change _ ↔ (2:ℕ)^j ≡ 1 [MOD 2*n+1]
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  refine orderOf_eq_of_pow_and_pow_div_prime h.1.1 ((castIff d).mpr h.1.2) ?_
  intro q hq dvd eq
  exact (of_decide_eq_true (List.all_eq_true.mp h.2 q
    ((Nat.mem_primeFactorsList h.1.1.ne').mpr ⟨hq,dvd⟩))) ((castIff _).mp eq)

private def valid (n d : ℕ) : Bool :=
  !kept n || (kept d && exactOrder n d)

-- The next 11 bits give a candidate, not an assumption.
private def scan : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | k+1, i, a => valid i (a &&& 2047) && scan k (i+1) (a >>> 11)

private theorem extract {k i a : ℕ} (h : scan k i a = true) :
    ∀ j, i ≤ j → j < i + k → ∃ w, valid j w = true := by
  induction k generalizing i a with
  | zero => intros; omega
  | succ k ih =>
    rw [scan, Bool.and_eq_true] at h
    intro j lo hi
    rcases eq_or_ne i j with rfl | hn
    · exact ⟨_, h.1⟩
    · exact ih h.2 j (by omega) (by omega)

private def Covers (l u : ℕ) : Prop :=
  ∀ j, l ≤ j → j < u → ∃ w, valid j w = true

private theorem glue {l m u : ℕ} (a : Covers l m) (b : Covers m u) : Covers l u := by
  intro j lo hi
  by_cases h : j < m
  · exact a j lo h
  · exact b j (by omega) hi

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private theorem part0 : Covers 0 64 := by
  exact extract (k := 64) (i := 0)
    (a := 0xe1900a06e0300301601c0480903500c0661900f0300480280600b0380202903604e0780a0090460582100c00c0f01d0120280d00401502e030070140180900600a00a07009014016018090080080300500600601001001)
    (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private theorem part1 : Covers 64 128 := by
  exact extract (k := 64) (i := 64)
    (a := 0x101b819052048150510180ee1382e01d03c1307103c04a0600900f0381186905a0840502a0420c6310060600be048140240782d05903a0782b00909c0a6050510210680d00a01801e2501501c0780b8450440480484100e)
    (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private theorem part2 : Covers 128 192 := by
  exact extract (k := 64) (i := 128)
    (a := 0x17e038bd0540c85d04e03c16e0903715616606046058048570ad02c1260280e0151080900f0450480f02406a1184f00609c1361983303c0c80a84205a0e8490180880780902f04603c1700a00c10e4300b03410615012010)
    (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private theorem part3 : Covers 192 256 := by
  exact extract (k := 64) (i := 192)
    (a := 0x127f04e0641f6298530690780e0f50a21e60c0210241de2705a046068108e90141ce7302404c0180780a0e01280b0dd02a0923180e0480560f01e028114690d108a1482b8220cc1681b01e0c80240b04e0820b06101503c)
    (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private theorem part4 : Covers 256 320 := by
  exact extract (k := 64) (i := 256)
    (a := 0x1a41500e0d205a1202d1f40423193509a0289908a05425e370210192563180c0941881692500c2083d8300901b82f83911c06c071190280a88b0120271f80f111024168870690b21a80f0570fd0500f10510415839866012)
    (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private theorem part5 : Covers 320 384 := by
  exact extract (k := 64) (i := 320)
    (a := 0x2b80601217c0dcbd01e0322ee4f87b0942e60907b14a0a83d01c1e60f22300c0332ce3b81e03709cb109605c048af01d0282280787309c0981100b0e2060a905a0300781289a024030a5149012208a300f1222860706b040)
    (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private theorem part6 : Covers 384 448 := by
  exact extract (k := 64) (i := 384)
    (a := 0x2c8678870153761d1b9037248db096030108618440ac35e0f1ad1ac048d50c605e2942702332c346168a60a80b8cf19d014336cd00607e288438871942182102d042170c701a03c0a8419890341f81185a024028c1008180)
    (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private theorem part7 : Covers 448 512 := by
  exact extract (k := 64) (i := 448)
    (a := 0x14551fd0540a8170151f83a82107403c048530c601e3de268450c43d6090371e8078228610483c61809f09b198230be044278091d90241b8eb04e0750504d83f1d00cc2d0d20661326181e19a0b64b1c50b40541a046084)
    (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private theorem part8 : Covers 512 576 := by
  exact extract (k := 64) (i := 512)
    (a := 0x4b0000000000000009c00000000000000000000000005b000000000000000fd000000000000000000000000000000000000000000000002d0000000000000000000000000014)
    (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private theorem part9 : Covers 576 640 := by
  exact extract (k := 64) (i := 576)
    (a := 0x135000000000000001a4000000000000000000000000000000000000000000000000000000000000000000000160000000000000000000000000000)
    (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private theorem part10 : Covers 640 704 := by
  exact extract (k := 64) (i := 640)
    (a := 0x1d20000000000000000000000000000000000000000000000000000000000000000140000000000000000000000000000000000000000003c0002480000000000000054000000000000000000000000000000000)
    (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private theorem part11 : Covers 704 768 := by
  exact extract (k := 64) (i := 704)
    (a := 0x5800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002400000000000)
    (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private theorem part12 : Covers 768 832 := by
  exact extract (k := 64) (i := 768)
    (a := 0x5c0003f00000000000000222000000000000000000012c0000000000000000000000000000000000000000020a0000000000000000000000000a50000000000000000000000000000000000000cc00000000000)
    (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private theorem part13 : Covers 832 896 := by
  exact extract (k := 64) (i := 832)
    (a := 0x16000000000000000920000000000000000000000000000000000000000000000032000000000000000140000000000000000000000000000000000000000000000000000000)
    (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private theorem part14 : Covers 896 960 := by
  exact extract (k := 64) (i := 896)
    (a := 0x168000000000000005a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003f0000000000000000000000000000)
    (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private theorem part15 : Covers 960 1024 := by
  exact extract (k := 64) (i := 960)
    (a := 0xc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private theorem part16 : Covers 1024 1088 := by
  exact extract (k := 64) (i := 1024)
    (a := 0x0)
    (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private theorem part17 : Covers 1088 1152 := by
  exact extract (k := 64) (i := 1088)
    (a := 0x0)
    (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private theorem part18 : Covers 1152 1216 := by
  exact extract (k := 64) (i := 1152)
    (a := 0x0)
    (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private theorem part19 : Covers 1216 1237 := by
  exact extract (k := 21) (i := 1216)
    (a := 0x26a0000000000000000000000000000000000000000000000000000000)
    (by decide +kernel)

private theorem checked : Covers 0 1237 :=
  (glue (glue (glue (glue part0 part1) (glue part2 (glue part3 part4))) (glue (glue part5 part6) (glue part7 (glue part8 part9)))) (glue (glue (glue part10 part11) (glue part12 (glue part13 part14))) (glue (glue part15 part16) (glue part17 (glue part18 part19)))))

private theorem small {n : ℕ} (h : kept n = true) : n ≤ 1236 := by
  simp only [kept, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with t|t
  · omega
  · exact t.1

private theorem closed {n : ℕ} (h : kept n = true) : kept (f n) = true := by
  obtain ⟨w, hw⟩ := checked n (Nat.zero_le _) (by have := small h; omega)
  simp only [valid, h, Bool.not_true, Bool.false_or, Bool.and_eq_true] at hw
  rw [certify hw.2]
  exact hw.1

private theorem bounded {n : ℕ} (h : n ≤ 512) (m : ℕ) : f^[m] n ≤ 1236 := by
  apply small
  induction m with
  | zero => simp [kept,h]
  | succ m ih => rw [Function.iterate_succ_apply']; exact closed ih

private theorem sharp : f^[2] 309 = 1236 := by
  change f (f 309) = 1236
  rw [certify (n := 309) (d := 618) (by decide +kernel),
      certify (n := 618) (d := 1236) (by decide +kernel)]

end OrderClosure

theorem OMA.solution : OMA.R_oeis_a176187_R4_H1_R1.H1 := by
  intro n h
  refine ⟨1236, fun m _ => ?_⟩
  have t := OrderClosure.bounded (n := n) (by omega) (m+1)
  rw [Function.iterate_succ_apply'] at t
  exact t
