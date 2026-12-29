import OMAReductions.R_opg_chords_of_longest_cycles_R1_H2_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy
-- The rim labelling follows the argument of @William7743.
-- The first three steps check disjoint parts of the six-label search tree.
-- Each step uses the same Boolean program. The split limits kernel memory.
-- The state stores current and seen labels, total weight, both matrices of
-- past transitions and the pairs excluded by two earlier cuts.
-- Step four is the only remaining graph problem.
namespace OMA.R_opg_chords_of_longest_cycles_R1_H2_R1_H1_R1_H2_R1_H2_R1

open private OMA.R_opg_chords_of_longest_cycles_R1_H2_R1_H1_R1.RimSystem OMA.R_opg_chords_of_longest_cycles_R1_H2_R1_H1_R1.Packed
  OMA.R_opg_chords_of_longest_cycles_R1_H2_R1_H1_R1.Hit OMA.R_opg_chords_of_longest_cycles_R1_H2_R1_H1_R1.hubs
  OMA.R_opg_chords_of_longest_cycles_R1_H2_R1_H1_R1.feet OMA.R_opg_chords_of_longest_cycles_R1_H2_R1_H1_R1.join
  OMA.R_opg_chords_of_longest_cycles_R1_H2_R1_H1_R1.closeChain OMA.R_opg_chords_of_longest_cycles_R1_H2_R1_H1_R1.wrap from
  OMAReductions.R_opg_chords_of_longest_cycles_R1_H2_R1_H1_R1
open SimpleGraph Finset
open scoped Classical
open OMA.R_opg_chords_of_longest_cycles_R1_H2_R1_H1_R1_H2_R1.RimTurns

private def turn (n c i : ℕ) := if c+i < n then c+i else c+i-n

private lemma under {n c i : ℕ} (hc : c < n) (hi : i ≤ n) : turn n c i < n := by
  unfold turn; split <;> omega

private lemma nextTurn {n c i : ℕ} (hc : c < n) (hi : i < n) :
    turn n c (i+1) = (turn n c i + 1) % n := by
  by_cases e : turn n c i + 1 = n
  · rw [e,Nat.mod_self]
    unfold turn at *
    split_ifs at * <;> omega
  have h := under hc hi.le
  rw [Nat.mod_eq_of_lt (show turn n c i + 1 < n by omega)]
  unfold turn at e ⊢
  split_ifs at e ⊢ <;> omega

private lemma turns {n c i j k : ℕ} (ij : i < j) (jk : j < k) (hk : k < n) :
    let f := turn n c
    (f i < f j ∧ f j < f k) ∨ (f j < f k ∧ f k < f i) ∨ (f k < f i ∧ f i < f j) := by
  dsimp only [turn]
  split_ifs <;> omega

private def Ban {α : Type} (P : ℕ → α → α → Prop) (i j k : ℕ) : Prop :=
  ∀ x y z, P k x y →
    ¬ ((P i z x ∧ P j z y) ∨ (P i x z ∧ P j y z) ∨
       (P i z x ∧ P j y z) ∨ (P i z y ∧ P j x z))

private lemma spin {α : Type} {P : ℕ → α → α → Prop} {i j k : ℕ}
    (h : Ban P j k i) : Ban P i j k := by
  intro x y z l
  rintro (⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|⟨a,b⟩)
  · exact h z x y a (.inr (.inl ⟨b,l⟩))
  · exact h x z y a (.inr (.inr (.inr ⟨b,l⟩)))
  · exact h z x y a (.inr (.inr (.inl ⟨b,l⟩)))
  exact h z y x a (.inl ⟨b,l⟩)

-- The labelling and mask arguments adapt the five-centre proof of @William7743.
-- Each row stores six ordered pairs. The first transition must land at a shared vertex.
private def bank : List (List ℕ) := [
    [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63],
    [2,4,6,8,10,12,14,16,18,20,22,24,26,28,30,32,34,36,38,40,42,44,46,48,50,52,54,56,58,60,62],
    [1,4,5,8,9,12,13,16,17,20,21,24,25,28,29,32,33,36,37,40,41,44,45,48,49,52,53,56,57,60,61],
    [4,8,12,16,20,24,28,32,36,40,44,48,52,56,60],
    [1,2,3,8,9,10,11,16,17,18,19,24,25,26,27,32,33,34,35,40,41,42,43,48,49,50,51,56,57,58,59],
    [2,8,10,16,18,24,26,32,34,40,42,48,50,56,58],
    [1,8,9,16,17,24,25,32,33,40,41,48,49,56,57],
    [8,16,24,32,40,48,56],
    [1,2,3,4,5,6,7,16,17,18,19,20,21,22,23,32,33,34,35,36,37,38,39,48,49,50,51,52,53,54,55],
    [2,4,6,16,18,20,22,32,34,36,38,48,50,52,54],
    [1,4,5,16,17,20,21,32,33,36,37,48,49,52,53],
    [4,16,20,32,36,48,52],
    [1,2,3,16,17,18,19,32,33,34,35,48,49,50,51],
    [2,16,18,32,34,48,50],
    [1,16,17,32,33,48,49],
    [16,32,48],
    [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47],
    [2,4,6,8,10,12,14,32,34,36,38,40,42,44,46],
    [1,4,5,8,9,12,13,32,33,36,37,40,41,44,45],
    [4,8,12,32,36,40,44],
    [1,2,3,8,9,10,11,32,33,34,35,40,41,42,43],
    [2,8,10,32,34,40,42],
    [1,8,9,32,33,40,41],
    [8,32,40],
    [1,2,3,4,5,6,7,32,33,34,35,36,37,38,39],
    [2,4,6,32,34,36,38],
    [1,4,5,32,33,36,37],
    [4,32,36],
    [1,2,3,32,33,34,35],
    [2,32,34],
    [1,32,33],
    [32],
    [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31],
    [2,4,6,8,10,12,14,16,18,20,22,24,26,28,30],
    [1,4,5,8,9,12,13,16,17,20,21,24,25,28,29],
    [4,8,12,16,20,24,28],
    [1,2,3,8,9,10,11,16,17,18,19,24,25,26,27],
    [2,8,10,16,18,24,26],
    [1,8,9,16,17,24,25],
    [8,16,24],
    [1,2,3,4,5,6,7,16,17,18,19,20,21,22,23],
    [2,4,6,16,18,20,22],
    [1,4,5,16,17,20,21],
    [4,16,20],
    [1,2,3,16,17,18,19],
    [2,16,18],
    [1,16,17],
    [16],
    [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15],
    [2,4,6,8,10,12,14],
    [1,4,5,8,9,12,13],
    [4,8,12],
    [1,2,3,8,9,10,11],
    [2,8,10],
    [1,8,9],
    [8],
    [1,2,3,4,5,6,7],
    [2,4,6],
    [1,4,5],
    [4],
    [1,2,3],
    [2],
    [1],
    []]

private def branches (a : ℕ) := bank.getD a []

private def cross (a b : ℕ) : ℕ :=
  ((0x82082083041041020820800c104100082080083041001020820000c104000082002083040041020800800c100100082000083040001020800000c100000080082083001041020020800c004100080080083001001020020000c004000080002083000041020000800c000100080000083000001020000000c000000002082082041041000820800810410000208008204100100082000081040000020020820400410008008008100100002000082040001000800000810000000008208200104100002080080041000000800820010010000200008004000000002082000041000000800800010000000008200000100000000080000000 >>> (31*a)) &&& 2147483647)*b

private def rows (a h : ℕ) : ℕ :=
  let w := cross a 63 &&& h
  (w ||| (w >>> 6) ||| (w >>> 12) ||| (w >>> 18) ||| (w >>> 24) ||| (w >>> 30)) &&& 63

private def countBits (a : ℕ) : ℕ := (0xd6cb23b238dab238da8da691b238da8da6918da691691448 >>> (3*a)) &&& 7

private def extra (a b h r : ℕ) : ℕ :=
  let x := rows a h
  let y := rows b r
  let z := rows b h
  cross x b ||| cross (y ||| z) a ||| cross a z

private def expand (go : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool) (a seen w h r f : ℕ) : Bool :=
    let bad := f ||| h ||| 34630287489
    let banned := rows a bad
    let wt := w + countBits a
    (branches banned).all fun b =>
      let u := seen ||| b
      if (u &&& (u+1)) != 0 then true
      else if w == 0 && countBits b < 2 then true
      else if 18 ≤ wt then false
      else go b u wt (h ||| cross a b) (r ||| cross b a) (f ||| extra a b h r)

private def checkTree (fuel : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool :=
  Nat.rec (motive:=fun _ => ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool)
    (fun _ _ _ _ _ _ => false) (fun _ go => expand go) fuel

theorem combine (k a s w h r f : ℕ)
    (e : expand (checkTree k) a s w h r f = true) :
    checkTree (k+1) a s w h r f = true := e

theorem both {a b : Bool} (p : a = true) (q : b = true) : (a && b) = true :=
  by rw [p,q]; rfl

def H1 : Prop :=
  checkTree 18 63 63 0 0 0 0 = true ∧
  checkTree 18 31 31 0 0 0 0 = true ∧
  checkTree 18 15 15 0 0 0 0 = true ∧
  checkTree 18 7 7 0 0 0 0 = true ∧
  checkTree 18 3 3 0 0 0 0 = true ∧
  checkTree 16 1 7 3 4166 4166 24960 = true ∧
  checkTree 15 1 15 4 295430 1577032 1606144 = true ∧
  checkTree 16 9 15 3 37446 1577030 24960 = true ∧
  checkTree 16 24 31 3 99846 102240320 0 = true ∧
  checkTree 16 25 31 3 104006 102240326 24960 = true ∧
  checkTree 16 56 63 3 232966 6544691264 0 = true ∧
  checkTree 16 57 63 3 237126 6544691270 24960 = true

def H2 : Prop :=
  checkTree 15 3 15 4 819718 1577544 3703304 = true ∧
  checkTree 15 4 15 4 1081862 1609792 2097160 = true ∧
  checkTree 15 5 15 4 1344006 1609800 3703304 = true ∧
  checkTree 15 6 15 4 1606150 1610304 2097160 = true ∧
  checkTree 15 7 15 4 1868294 1610312 3703304 = true ∧
  checkTree 15 16 31 4 4227590 135794752 0 = true ∧
  checkTree 15 17 31 4 4489734 135794760 1606144 = true ∧
  checkTree 15 18 31 4 4751878 135795264 2097160 = true ∧
  checkTree 15 19 31 4 5014022 135795272 3703304 = true ∧
  checkTree 15 20 31 4 5276166 135827520 2097160 = true ∧
  checkTree 15 21 31 4 5538310 135827528 3703304 = true ∧
  checkTree 15 22 31 4 5800454 135828032 2097160 = true ∧
  checkTree 15 23 31 4 6062598 135828040 3703304 = true ∧
  checkTree 15 48 63 4 12616198 8725729344 0 = true ∧
  checkTree 15 49 63 4 12878342 8725729352 1606144 = true ∧
  checkTree 15 50 63 4 13140486 8725729856 2097160 = true ∧
  checkTree 15 51 63 4 13402630 8725729864 3703304 = true ∧
  checkTree 15 52 63 4 13664774 8725762112 2097160 = true ∧
  checkTree 15 53 63 4 13926918 8725762120 3703304 = true ∧
  checkTree 15 54 63 4 14189062 8725762624 2097160 = true ∧
  checkTree 15 55 63 4 14451206 8725762632 3703304 = true

def H3 : Prop :=
  checkTree 15 2 15 4 557574 1577536 2097160 = true ∧
  checkTree 17 14 15 1 14 266304 0 = true ∧
  checkTree 17 30 31 1 30 17043520 0 = true ∧
  checkTree 17 62 63 1 62 1090785344 0 = true

section Assembly

set_option maxHeartbeats 2000000 in
private theorem split436 (go : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool)
    (p0 : go 1 15 4 295430 1577032 1606144 = true)
    (p1 : go 2 15 4 557574 1577536 2097160 = true)
    (p2 : go 3 15 4 819718 1577544 3703304 = true)
    (p3 : go 4 15 4 1081862 1609792 2097160 = true)
    (p4 : go 5 15 4 1344006 1609800 3703304 = true)
    (p5 : go 6 15 4 1606150 1610304 2097160 = true)
    (p6 : go 7 15 4 1868294 1610312 3703304 = true)
    (p7 : go 16 31 4 4227590 135794752 0 = true)
    (p8 : go 17 31 4 4489734 135794760 1606144 = true)
    (p9 : go 18 31 4 4751878 135795264 2097160 = true)
    (p10 : go 19 31 4 5014022 135795272 3703304 = true)
    (p11 : go 20 31 4 5276166 135827520 2097160 = true)
    (p12 : go 21 31 4 5538310 135827528 3703304 = true)
    (p13 : go 22 31 4 5800454 135828032 2097160 = true)
    (p14 : go 23 31 4 6062598 135828040 3703304 = true)
    (p15 : go 48 63 4 12616198 8725729344 0 = true)
    (p16 : go 49 63 4 12878342 8725729352 1606144 = true)
    (p17 : go 50 63 4 13140486 8725729856 2097160 = true)
    (p18 : go 51 63 4 13402630 8725729864 3703304 = true)
    (p19 : go 52 63 4 13664774 8725762112 2097160 = true)
    (p20 : go 53 63 4 13926918 8725762120 3703304 = true)
    (p21 : go 54 63 4 14189062 8725762624 2097160 = true)
    (p22 : go 55 63 4 14451206 8725762632 3703304 = true)
    : expand go 8 15 3 33286 1577024 0 = true :=
  (both p0 (both p1 (both p2 (both p3 (both p4 (both p5 (both p6 (both p7 (both p8 (both p9 (both p10 (both p11 (both p12 (both p13 (both p14 (both (Eq.refl true) (both (Eq.refl true) (both (Eq.refl true) (both (Eq.refl true) (both (Eq.refl true) (both (Eq.refl true) (both (Eq.refl true) (both (Eq.refl true) (both p15 (both p16 (both p17 (both p18 (both p19 (both p20 (both p21 (both p22 (Eq.refl true))))))))))))))))))))))))))))))))

private theorem makepiece437 (t : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool)
    (step : ∀ k a s w h r f, expand (t k) a s w h r f = true → t (k+1) a s w h r f = true)
    (piece189 : t 15 1 15 4 295430 1577032 1606144 = true)
    (piece246 : t 15 2 15 4 557574 1577536 2097160 = true)
    (piece247 : t 15 3 15 4 819718 1577544 3703304 = true)
    (piece304 : t 15 4 15 4 1081862 1609792 2097160 = true)
    (piece305 : t 15 5 15 4 1344006 1609800 3703304 = true)
    (piece306 : t 15 6 15 4 1606150 1610304 2097160 = true)
    (piece307 : t 15 7 15 4 1868294 1610312 3703304 = true)
    (piece420 : t 15 16 31 4 4227590 135794752 0 = true)
    (piece421 : t 15 17 31 4 4489734 135794760 1606144 = true)
    (piece422 : t 15 18 31 4 4751878 135795264 2097160 = true)
    (piece423 : t 15 19 31 4 5014022 135795272 3703304 = true)
    (piece424 : t 15 20 31 4 5276166 135827520 2097160 = true)
    (piece425 : t 15 21 31 4 5538310 135827528 3703304 = true)
    (piece426 : t 15 22 31 4 5800454 135828032 2097160 = true)
    (piece427 : t 15 23 31 4 6062598 135828040 3703304 = true)
    (piece428 : t 15 48 63 4 12616198 8725729344 0 = true)
    (piece429 : t 15 49 63 4 12878342 8725729352 1606144 = true)
    (piece430 : t 15 50 63 4 13140486 8725729856 2097160 = true)
    (piece431 : t 15 51 63 4 13402630 8725729864 3703304 = true)
    (piece432 : t 15 52 63 4 13664774 8725762112 2097160 = true)
    (piece433 : t 15 53 63 4 13926918 8725762120 3703304 = true)
    (piece434 : t 15 54 63 4 14189062 8725762624 2097160 = true)
    (piece435 : t 15 55 63 4 14451206 8725762632 3703304 = true)
    : t 16 8 15 3 33286 1577024 0 = true :=
  step 15 8 15 3 33286 1577024 0 (split436 (t 15) piece189 piece246 piece247 piece304 piece305 piece306 piece307 piece420 piece421 piece422 piece423 piece424 piece425 piece426 piece427 piece428 piece429 piece430 piece431 piece432 piece433 piece434 piece435)

set_option maxHeartbeats 2000000 in
private theorem split443 (go : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool)
    (p0 : go 1 7 3 4166 4166 24960 = true)
    (p1 : go 8 15 3 33286 1577024 0 = true)
    (p2 : go 9 15 3 37446 1577030 24960 = true)
    (p3 : go 24 31 3 99846 102240320 0 = true)
    (p4 : go 25 31 3 104006 102240326 24960 = true)
    (p5 : go 56 63 3 232966 6544691264 0 = true)
    (p6 : go 57 63 3 237126 6544691270 24960 = true)
    : expand go 6 7 1 6 4160 0 = true :=
  (both p0 (both p1 (both p2 (both (Eq.refl true) (both (Eq.refl true) (both p3 (both p4 (both (Eq.refl true) (both (Eq.refl true) (both (Eq.refl true) (both (Eq.refl true) (both (Eq.refl true) (both (Eq.refl true) (both p5 (both p6 (Eq.refl true))))))))))))))))

private theorem makepiece444 (t : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool)
    (step : ∀ k a s w h r f, expand (t k) a s w h r f = true → t (k+1) a s w h r f = true)
    (piece150 : t 16 1 7 3 4166 4166 24960 = true)
    (piece437 : t 16 8 15 3 33286 1577024 0 = true)
    (piece438 : t 16 9 15 3 37446 1577030 24960 = true)
    (piece439 : t 16 24 31 3 99846 102240320 0 = true)
    (piece440 : t 16 25 31 3 104006 102240326 24960 = true)
    (piece441 : t 16 56 63 3 232966 6544691264 0 = true)
    (piece442 : t 16 57 63 3 237126 6544691270 24960 = true)
    : t 17 6 7 1 6 4160 0 = true :=
  step 16 6 7 1 6 4160 0 (split443 (t 16) piece150 piece437 piece438 piece439 piece440 piece441 piece442)

set_option maxHeartbeats 2000000 in
private theorem split602 (go : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool)
    (p0 : go 6 7 1 6 4160 0 = true)
    (p1 : go 14 15 1 14 266304 0 = true)
    (p2 : go 30 31 1 30 17043520 0 = true)
    (p3 : go 62 63 1 62 1090785344 0 = true)
    : expand go 1 1 0 0 0 0 = true :=
  (both p0 (both (Eq.refl true) (both (Eq.refl true) (both (Eq.refl true) (both p1 (both (Eq.refl true) (both (Eq.refl true) (both (Eq.refl true) (both (Eq.refl true) (both (Eq.refl true) (both (Eq.refl true) (both (Eq.refl true) (both p2 (both (Eq.refl true) (both (Eq.refl true) (both (Eq.refl true) (both (Eq.refl true) (both (Eq.refl true) (both (Eq.refl true) (both (Eq.refl true) (both (Eq.refl true) (both (Eq.refl true) (both (Eq.refl true) (both (Eq.refl true) (both (Eq.refl true) (both (Eq.refl true) (both (Eq.refl true) (both (Eq.refl true) (both p3 (Eq.refl true))))))))))))))))))))))))))))))

private theorem makeroot1 (t : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool)
    (step : ∀ k a s w h r f, expand (t k) a s w h r f = true → t (k+1) a s w h r f = true)
    (piece444 : t 17 6 7 1 6 4160 0 = true)
    (piece563 : t 17 14 15 1 14 266304 0 = true)
    (piece600 : t 17 30 31 1 30 17043520 0 = true)
    (piece601 : t 17 62 63 1 62 1090785344 0 = true)
    : t 18 1 1 0 0 0 0 = true :=
  step 17 1 1 0 0 0 0 (split602 (t 17) piece444 piece563 piece600 piece601)

end Assembly

theorem first_order {α : Type} [Fintype α] (card : Fintype.card α = 6)
    (S : ℕ → Finset α) (occurs : ∀ x, ∃ i, x ∈ S i) :
    ∃ e : Fin 6 ≃ α, ∀ i : ℕ, ∀ j k : Fin 6,
      j < k → e k ∈ S i → ∃ t ≤ i, e j ∈ S t := by
  classical
  let f := Fintype.equivFinOfCardEq card
  let start (x) := Nat.find (occurs x)
  let key (x) := 6*start x + (f x).val
  have inj : Function.Injective key := by
    intro x y h
    apply f.injective
    apply Fin.ext
    unfold key at h
    omega
  have early (x) (i) (m : x ∈ S i) : start x ≤ i := Nat.find_min' (occurs x) m
  have occursAt (x) : x ∈ S (start x) := Nat.find_spec (occurs x)
  let ord : LinearOrder α := LinearOrder.lift' key inj
  let e := Fintype.orderIsoFinOfCardEq α card
  refine ⟨e.toEquiv,?_⟩
  intro i j k h mem
  have step : key (e j) ≤ key (e k) := e.monotone h.le
  have km : start (e k) ≤ i := early (e k) i mem
  refine ⟨start (e j),?_,occursAt (e j)⟩
  unfold key at step
  omega

theorem disjoint_bits (a b : ℕ) (ha : a < 64)
    (hm : ∀ i : Fin 6, a.testBit i.val = true → b.testBit i.val = true → False) :
    a &&& b = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and,Nat.zero_testBit]
  by_cases small : i < 6
  · have := hm ⟨i,small⟩
    dsimp at this
    cases e : a.testBit i <;> cases d : b.testBit i <;> simp_all
  have big : a < 2^i := lt_of_lt_of_le ha (Nat.pow_le_pow_right (show (0:ℕ) < 2 by decide) (show 6 ≤ i by omega))
  simp [Nat.testBit_eq_false_of_lt big]

theorem encoding_exists (S : Finset (Fin 6)) :
    ∃ a : Fin 64, ∀ i : Fin 6, a.val.testBit i.val = true ↔ i ∈ S := by
  revert S
  decide +kernel

theorem canonical (a : Fin 64)
    (h : ∀ i j : Fin 6, i < j → a.val.testBit j.val = true → a.val.testBit i.val = true) :
    a.val &&& (a.val+1) = 0 := by
  revert a
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem search_tables (h1 : H1) (h2 : H2) (h3 : H3) :
    ∃ (cross rows : ℕ → ℕ → ℕ) (weight : ℕ → ℕ)
      (test : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool),
      (∀ a b : ℕ, a < 64 → b < 64 → ∀ i j : Fin 6,
        (cross a b).testBit (6*i.val+j.val) = (a.testBit i.val && b.testBit j.val)) ∧
      (∀ a : ℕ, a < 64 → weight a =
        (univ.filter (fun i : Fin 6 => a.testBit i.val = true)).card) ∧
      (∀ a h : ℕ, rows a h < 64) ∧
      (∀ a h : ℕ, a < 64 → ∀ j : Fin 6, (rows a h).testBit j.val = true ↔
        ∃ i : Fin 6, a.testBit i.val = true ∧ h.testBit (6*i.val+j.val) = true) ∧
      (∀ a : ℕ, 0 < a → a < 64 → a &&& (a+1) = 0 → test 18 a a 0 0 0 0 = true) ∧
      (∀ a s w h r f, test 0 a s w h r f ≠ true) ∧
      (∀ k a s w h r f b : ℕ, test (k+1) a s w h r f = true →
        0 < b → b < 64 → (s ||| b) &&& ((s ||| b)+1) = 0 →
        b &&& rows a (f ||| h ||| 34630287489) = 0 →
        (w = 0 → 2 ≤ weight b) →
        w + weight a < 18 ∧
        test k b (s ||| b) (w+weight a) (h ||| cross a b) (r ||| cross b a)
          (f ||| (cross (rows a h) b |||
            cross (rows b r ||| rows b h) a ||| cross a (rows b h))) = true) := by
  have dots : ∀ a b : Fin 64, ∀ i j : Fin 6, (cross a.val b.val).testBit (6*i.val+j.val) =
      (a.val.testBit i.val && b.val.testBit j.val) := by
    intro a
    fin_cases a <;> decide +kernel
  have weights : ∀ a : Fin 64, countBits a.val =
      (univ.filter fun i : Fin 6 => a.val.testBit i.val = true).card := by decide +kernel
  have small (a h : ℕ) : rows a h < 64 :=
    lt_of_le_of_lt Nat.and_le_right (by decide : 63 < 64)
  refine ⟨cross,rows,countBits,checkTree,fun a b l u => dots ⟨a,l⟩ ⟨b,u⟩,
    fun a l => weights ⟨a,l⟩,small,?_,?_,?_,?_⟩
  · intro a h ha j
    have on (i : Fin 6) : (cross a 63).testBit (6*i.val+j.val) = a.testBit i.val := by
      have one : ∀ t : Fin 6, (63:ℕ).testBit t.val = true := by decide
      simpa [one] using dots ⟨a,ha⟩ ⟨63,by decide⟩ i j
    have one : (63:ℕ).testBit j.val = true := by exact (show ∀ t : Fin 6, (63:ℕ).testBit t.val = true by decide) j
    simp only [rows,Nat.testBit_and,one,Bool.and_true,Nat.testBit_or,Nat.testBit_shiftRight,
      Bool.or_eq_true,Bool.and_eq_true]
    have cv : ∀ F : Fin 6 → Prop, (∃ i, F i) ↔ F 0 ∨ F 1 ∨ F 2 ∨ F 3 ∨ F 4 ∨ F 5 := by
      intro F
      constructor
      · rintro ⟨i,hi⟩
        fin_cases i
        · exact Or.inl hi
        · exact Or.inr (Or.inl hi)
        · exact Or.inr (Or.inr (Or.inl hi))
        · exact Or.inr (Or.inr (Or.inr (Or.inl hi)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hi)))))
      · rintro (l|l|l|l|l|l)
        · exact ⟨0,l⟩
        · exact ⟨1,l⟩
        · exact ⟨2,l⟩
        · exact ⟨3,l⟩
        · exact ⟨4,l⟩
        exact ⟨5,l⟩
    rw [cv]
    simp only [← on,or_assoc]
    simp only [Fin.val_zero,mul_zero,zero_add]
    rfl
  · intro a ha hb lo
    rcases h1 with ⟨root63,root31,root15,root7,root3,piece150,piece189,piece438,piece439,piece440,piece441,piece442⟩
    rcases h2 with ⟨piece247,piece304,piece305,piece306,piece307,piece420,piece421,piece422,piece423,piece424,piece425,piece426,piece427,piece428,piece429,piece430,piece431,piece432,piece433,piece434,piece435⟩
    rcases h3 with ⟨piece246,piece563,piece600,piece601⟩
    have piece437 : checkTree 16 8 15 3 33286 1577024 0 = true := makepiece437 checkTree combine piece189 piece246 piece247 piece304 piece305 piece306 piece307 piece420 piece421 piece422 piece423 piece424 piece425 piece426 piece427 piece428 piece429 piece430 piece431 piece432 piece433 piece434 piece435
    have piece444 : checkTree 17 6 7 1 6 4160 0 = true := makepiece444 checkTree combine piece150 piece437 piece438 piece439 piece440 piece441 piece442
    have root1 : checkTree 18 1 1 0 0 0 0 = true := makeroot1 checkTree combine piece444 piece563 piece600 piece601
    have choices : ∀ v : Fin 64, 0 < v.val → v.val &&& (v.val+1) = 0 →
        v.val = 1 ∨ v.val = 3 ∨ v.val = 7 ∨ v.val = 15 ∨ v.val = 31 ∨ v.val = 63 := by decide
    rcases choices ⟨a,hb⟩ ha lo with e|e|e|e|e|e <;>
      change a = _ at e <;> subst a
    · exact root1
    · exact root3
    · exact root7
    · exact root15
    · exact root31
    · exact root63
  · intro a s w h r f
    exact Bool.false_ne_true
  · intro k a s w h r f b ok pb hb seen valid first
    have cover : ∀ m l : Fin 64, 0 < l.val → l.val &&& m.val = 0 →
        l.val ∈ branches m.val := by decide +kernel
    have mem : b ∈ branches (rows a (f ||| h ||| 34630287489)) :=
      cover ⟨_,small _ _⟩ ⟨b,hb⟩ pb valid
    change expand (checkTree k) a s w h r f = true at ok
    unfold expand at ok
    dsimp only at ok
    have good : (w == 0 && decide (countBits b < 2)) = false := by
      simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne,decide_eq_false_iff_not]
      by_cases e : w = 0
      · exact .inr (by have := first e; omega)
      exact .inl e
    have test := List.all_eq_true.mp ok b mem
    simp only [good,seen,bne_self_eq_false, Bool.false_eq_true,if_false] at test
    split at test
    · contradiction
    rename_i lt
    exact ⟨by omega,test⟩

theorem preserve_ban (cross rows : ℕ → ℕ → ℕ)
    (cc : ∀ a b : ℕ, a < 64 → b < 64 → ∀ i j : Fin 6,
        (cross a b).testBit (6*i.val+j.val) = (a.testBit i.val && b.testBit j.val))
    (small : ∀ a h, rows a h < 64)
    (rr : ∀ a h : ℕ, a < 64 → ∀ j : Fin 6, (rows a h).testBit j.val = true ↔
        ∃ i : Fin 6, a.testBit i.val = true ∧ h.testBit (6*i.val+j.val) = true)
    (P : ℕ → Fin 6 → Fin 6 → Prop) (L : ℕ)
    (no : ∀ i j k, i < j → j < k → k < L → ∀ x y z, P k x y →
      ¬ ((P i z x ∧ P j z y) ∨ (P i x z ∧ P j y z) ∨
         (P i z x ∧ P j y z) ∨ (P i z y ∧ P j x z)))
    (a b h r f j : ℕ) (ha : a < 64) (hb : b < 64)
    (now : ∀ x y : Fin 6, a.testBit x.val = true → b.testBit y.val = true → P j x y)
    (hist : ∀ x y : Fin 6, h.testBit (6*x.val+y.val) = true → ∃ i < j, P i x y)
    (rev : ∀ x y : Fin 6, r.testBit (6*x.val+y.val) = true → ∃ i < j, P i y x)
    (safe : ∀ k, j ≤ k → k < L → ∀ x y : Fin 6, P k x y →
      f.testBit (6*x.val+y.val) ≠ true) :
    ∀ k, j+1 ≤ k → k < L → ∀ x y : Fin 6, P k x y →
      (f ||| (cross (rows a h) b ||| cross (rows b r ||| rows b h) a |||
        cross a (rows b h))).testBit (6*x.val+y.val) ≠ true := by
  intro k jk hk x y last bad
  have cap : rows b r ||| rows b h < 64 :=
    Nat.or_lt_two_pow (n:=6) (small _ _) (small _ _)
  simp only [Nat.testBit_or,Bool.or_eq_true] at bad
  rcases bad with old | ((left|middle)|right)
  · exact safe k (by omega) hk x y last old
  · rw [cc _ _ (small _ _) hb x y,Bool.and_eq_true] at left
    obtain ⟨z,az,prev⟩ := (rr _ _ ha x).mp left.1
    obtain ⟨i,ij,histx⟩ := hist z x prev
    exact no i j k ij jk hk x y z last (.inl ⟨histx,now z y az left.2⟩)
  · rw [cc _ _ cap ha x y,Bool.and_eq_true,Nat.testBit_or,Bool.or_eq_true] at middle
    rcases middle with ⟨old|old,ay⟩
    · obtain ⟨z,bz,prev⟩ := (rr _ _ hb x).mp old
      obtain ⟨i,ij,px⟩ := rev z x prev
      exact no i j k ij jk hk x y z last (.inr (.inl ⟨px,now y z ay bz⟩))
    · obtain ⟨z,bz,prev⟩ := (rr _ _ hb x).mp old
      obtain ⟨i,ij,px⟩ := hist z x prev
      exact no i j k ij jk hk x y z last (.inr (.inr (.inl ⟨px,now y z ay bz⟩)))
  · rw [cc _ _ ha (small _ _) x y,Bool.and_eq_true] at right
    obtain ⟨z,bz,prev⟩ := (rr _ _ hb y).mp right.2
    obtain ⟨i,ij,py⟩ := hist z y prev
    exact no i j k ij jk hk x y z last (.inr (.inr (.inr ⟨py,now x z right.1 bz⟩)))

theorem admissible_mask (rows : ℕ → ℕ → ℕ)
    (rr : ∀ a h : ℕ, a < 64 → ∀ j : Fin 6, (rows a h).testBit j.val = true ↔
        ∃ i : Fin 6, a.testBit i.val = true ∧ h.testBit (6*i.val+j.val) = true)
    (P : ℕ → Fin 6 → Fin 6 → Prop) (j : ℕ)
    (unique : ∀ i < j, ∀ x y, P i x y → P j x y → False)
    (sep : ∀ x y, P j x y → x ≠ y)
    (a b h f : ℕ) (ha : a < 64) (hb : b < 64)
    (now : ∀ x y : Fin 6, a.testBit x.val = true → b.testBit y.val = true → P j x y)
    (hist : ∀ x y : Fin 6, h.testBit (6*x.val+y.val) = true → ∃ i < j, P i x y)
    (safe : ∀ x y : Fin 6, P j x y → f.testBit (6*x.val+y.val) ≠ true) :
    b &&& rows a (f ||| h ||| 34630287489) = 0 := by
  have diag : ∀ x y : Fin 6, (34630287489:ℕ).testBit (6*x.val+y.val) = true → x = y := by
    decide +kernel
  apply disjoint_bits _ _ hb
  intro y hy bad
  obtain ⟨x,hx,bb⟩ := (rr _ _ ha y).mp bad
  have atj := now _ _ hx hy
  simp only [Nat.testBit_or,Bool.or_eq_true] at bb
  rcases bb with (e|e)|e
  · exact safe x y atj e
  · obtain ⟨i,ij,p⟩ := hist _ _ e
    exact unique i ij x y p atj
  · exact sep x y atj (diag _ _ e)

theorem record_step (cross : ℕ → ℕ → ℕ)
    (cc : ∀ a b : ℕ, a < 64 → b < 64 → ∀ i j : Fin 6,
        (cross a b).testBit (6*i.val+j.val) = (a.testBit i.val && b.testBit j.val))
    (P : ℕ → Fin 6 → Fin 6 → Prop) (j : ℕ)
    (a b h : ℕ) (ha : a < 64) (hb : b < 64)
    (now : ∀ x y : Fin 6, a.testBit x.val = true → b.testBit y.val = true → P j x y)
    (hist : ∀ x y : Fin 6, h.testBit (6*x.val+y.val) = true → ∃ i < j, P i x y) :
    ∀ x y : Fin 6, (h ||| cross a b).testBit (6*x.val+y.val) = true → ∃ i < j+1, P i x y := by
  intro x y hit
  rw [Nat.testBit_or,Bool.or_eq_true,cc _ _ ha hb x y,Bool.and_eq_true] at hit
  rcases hit with e|⟨l,r⟩
  · obtain ⟨i,ij,p⟩ := hist _ _ e
    exact ⟨i,by omega,p⟩
  exact ⟨j,Nat.lt_succ_self _,now x y l r⟩

/-- If no loop, repeated transition or three-cut reconnection
occurs, the total number of incidences on a six-centre path is at most 14.
The final position in S is an extra endpoint and has no weight. -/
theorem six_path (h1 : H1) (h2 : H2) (h3 : H3) (L : ℕ) (S : ℕ → Finset (Fin 6))
    (live : ∀ i ≤ L, (S i).Nonempty)
    (second : 2 ≤ (S 1).card)
    (ordered : ∀ i : ℕ, ∀ x y : Fin 6, x < y → y ∈ S i → ∃ t ≤ i, x ∈ S t)
    (P : ℕ → Fin 6 → Fin 6 → Prop)
    (now : ∀ i < L, ∀ x y, x ∈ S i → y ∈ S (i+1) → P i x y)
    (unique : ∀ i j, i < j → j < L → ∀ x y, P i x y → P j x y → False)
    (sep : ∀ i < L, ∀ x y, P i x y → x ≠ y)
    (no : ∀ i j k, i < j → j < k → k < L → ∀ x y z, P k x y →
      ¬ ((P i z x ∧ P j z y) ∨ (P i x z ∧ P j y z) ∨
         (P i z x ∧ P j y z) ∨ (P i z y ∧ P j x z))) :
    (∑ i ∈ range L, (S i).card) < 18 := by
  obtain ⟨cross,rows,weight,test,cc,weights,small,rr,roots,base,step⟩ := search_tables h1 h2 h3
  choose enc spec using fun i => encoding_exists (S i)
  let A (i) := (enc i).val
  have bound (i) : A i < 64 := (enc i).isLt
  have spec' (i) (x : Fin 6) : (A i).testBit x.val = true ↔ x ∈ S i := spec i x
  have pos (i) (hi : i ≤ L) : 0 < A i := by
    obtain ⟨x,hx⟩ := live i hi
    have one := (spec' i x).mpr hx
    by_contra! bad
    rw [show A i = 0 by omega,Nat.zero_testBit] at one
    contradiction
  have wt (i) : weight (A i) = (S i).card := by
    rw [weights _ (bound i)]
    congr 1
    ext j
    simp [spec']
  have normal (i s : ℕ) (bs : s < 64)
      (vis : ∀ x : Fin 6, s.testBit x.val = true ↔ ∃ t ≤ i, x ∈ S t) :
      s &&& (s+1) = 0 := by
    apply canonical ⟨s,bs⟩
    intro x y xy seen
    obtain ⟨t,ti,hy⟩ := (vis y).mp seen
    obtain ⟨u,ut,hx⟩ := ordered t x y xy hy
    exact (vis x).mpr ⟨u,ut.trans ti,hx⟩
  have sound (fuel i s w h r f : ℕ) (il : i ≤ L) (bs : s < 64)
      (vis : ∀ x : Fin 6, s.testBit x.val = true ↔ ∃ t ≤ i, x ∈ S t)
      (cost : w = ∑ j ∈ range i, (S j).card) (lw : w < 18)
      (hist : ∀ x y : Fin 6, h.testBit (6*x.val+y.val) = true → ∃ j < i, P j x y)
      (rev : ∀ x y : Fin 6, r.testBit (6*x.val+y.val) = true → ∃ j < i, P j y x)
      (safe : ∀ k, i ≤ k → k < L → ∀ x y : Fin 6, P k x y → f.testBit (6*x.val+y.val) ≠ true)
      (ok : test fuel (A i) s w h r f = true) :
      (∑ j ∈ range L, (S j).card) < 18 := by
    induction fuel generalizing i s w h r f with
    | zero => exact (base _ _ _ _ _ _ ok).elim
    | succ k ih =>
      by_cases eq : i = L
      · subst i
        exact cost ▸ lw
      have li : i < L := by omega
      have nxt (x y : Fin 6) (hx : (A i).testBit x.val = true)
          (hy : (A (i+1)).testBit y.val = true) : P i x y :=
        now i li x y ((spec' _ _).mp hx) ((spec' _ _).mp hy)
      have bn : s ||| A (i+1) < 64 := Nat.or_lt_two_pow (n:=6) bs (bound _)
      have joined (x : Fin 6) :
          (s ||| A (i+1)).testBit x.val = true ↔ ∃ t ≤ i+1, x ∈ S t := by
        rw [Nat.testBit_or,Bool.or_eq_true,vis,spec']
        constructor
        · rintro (⟨t,ti,ht⟩|h)
          · exact ⟨t,by omega,ht⟩
          exact ⟨_,le_rfl,h⟩
        rintro ⟨t,ti,ht⟩
        rcases Nat.eq_or_lt_of_le ti with rfl|lt
        · exact .inr ht
        exact .inl ⟨t,by omega,ht⟩
      have legal := admissible_mask rows rr P i (fun j hj => unique j i hj li)
        (sep i li) _ _ _ _ (bound i) (bound (i+1)) nxt hist (safe i le_rfl li)
      have first (hw : w = 0) : 2 ≤ weight (A (i+1)) := by
        rw [wt]
        by_cases zi : i = 0
        · subst i; exact second
        have bound0 := single_le_sum (f:=fun j => (S j).card) (s:=range i)
          (fun _ _ => Nat.zero_le _) (mem_range.mpr (Nat.pos_of_ne_zero zi))
        have hpos := card_pos.mpr (live 0 (Nat.zero_le _))
        omega
      obtain ⟨budget,checked⟩ := step _ _ _ _ _ _ _ _ ok (pos _ li)
        (bound _) (normal _ _ bn joined) legal first
      exact ih (i+1) _ _ _ _ _ li bn joined (by rw [sum_range_succ,wt,cost]) budget
        (record_step cross cc P i _ _ _ (bound _) (bound _) nxt hist)
        (record_step cross cc (fun j x y => P j y x) i _ _ _ (bound _) (bound _)
          (fun x y hx hy => nxt y x hy hx) rev)
        (preserve_ban cross rows cc small rr P L no _ _ _ _ _ i
          (bound _) (bound _) nxt hist rev safe) checked
  have initial (x : Fin 6) : (A 0).testBit x.val = true ↔ ∃ t ≤ 0, x ∈ S t := by
    simp [spec']
  exact sound 18 0 (A 0) 0 0 0 0 (Nat.zero_le _) (bound 0) initial (by simp) (by decide)
    (by simp) (by simp) (by simp)
    (roots _ (pos _ (Nat.zero_le _)) (bound 0) (normal 0 _ (bound _) initial))

theorem six_abstract (h1 : H1) (h2 : H2) (h3 : H3) {α : Type} [Fintype α] (card : Fintype.card α = 6)
    (L : ℕ) (s : ℕ → Finset α)
    (live : ∀ i ≤ L, (s i).Nonempty)
    (second : 2 ≤ (s 1).card)
    (all : ∀ x, ∃ i, x ∈ s i)
    (P : ℕ → α → α → Prop)
    (now : ∀ i < L, ∀ x y, x ∈ s i → y ∈ s (i+1) → P i x y)
    (unique : ∀ i j, i < j → j < L → ∀ x y, P i x y → P j x y → False)
    (sep : ∀ i < L, ∀ x y, P i x y → x ≠ y)
    (no : ∀ i j k, i < j → j < k → k < L → ∀ x y z, P k x y →
      ¬ ((P i z x ∧ P j z y) ∨ (P i x z ∧ P j y z) ∨
         (P i z x ∧ P j y z) ∨ (P i z y ∧ P j x z))) :
    (∑ i ∈ range L, (s i).card) < 18 := by
  classical
  obtain ⟨e,he⟩ := first_order card s all
  let S (i) := univ.filter fun j => e j ∈ s i
  have spec (i j) : j ∈ S i ↔ e j ∈ s i := by simp [S]
  have eq (i) : (S i).card = (s i).card := by
    apply card_bij (fun j _ => e j)
    · exact fun j h => (spec i j).mp h
    · exact fun _ _ _ _ h => e.injective h
    intro x hx
    exact ⟨e.symm x,(spec _ _).mpr (by simpa),e.apply_symm_apply _⟩
  have alive (i : ℕ) (hi : i ≤ L) : (S i).Nonempty :=
    card_pos.mp ((card_pos.mpr (live i hi)).trans_eq (eq i).symm)
  have early (i : ℕ) (x y : Fin 6) (lt : x < y) (hy : y ∈ S i) :
      ∃ t ≤ i, x ∈ S t := by
    simp only [spec]
    exact he i x y lt ((spec _ _).mp hy)
  simp_rw [← eq]
  exact six_path h1 h2 h3 L S alive (by rw [eq]; exact second) early (fun i x y => P i (e x) (e y))
    (fun i hi x y hx hy => now i hi _ _ ((spec _ _).mp hx) ((spec _ _).mp hy))
    (fun i j ij jl x y => unique i j ij jl (e x) (e y))
    (fun i hi x y h xy => sep i hi _ _ h (congrArg e xy))
    (fun i j k ij jk kl x y z => no i j k ij jk kl (e x) (e y) (e z))



/-- The remaining problem starts at seven hubs. It excludes every cyclic
segment with eighteen incidences on six selected hubs, when they cover
the segment including its far endpoint and share its second vertex.
This is a local restriction for all larger hub counts as well. -/
def H4 : Prop :=
  ∀ (V : Type) [Fintype V] (Q : SimpleGraph V) (u : V) (d : Q.Walk u u),
    OMA.R_opg_chords_of_longest_cycles_R1_H2_R1_H1_R1.Packed d →
    let H := OMA.R_opg_chords_of_longest_cycles_R1_H2_R1_H1_R1.hubs Q d.support.tail
    7 ≤ H.card → 4*d.length + 2*H.card ≤ 3*H.card^2 →
    (∃ x ∈ H, ∃ y ∈ H, x ≠ y ∧ ∃ r ∈ d.support.tail, Q.Adj x r ∧ Q.Adj y r) →
    (∀ (β : Type) [Fintype β], Fintype.card β = 6 →
      ∀ (e : β → {x // x ∈ H}), Function.Injective e →
      ∀ c < d.support.tail.length, ∀ m ≤ d.support.tail.length, 0 < m →
      ∀ T : ℕ → Finset β, (∀ i ≤ m, (T i).Nonempty) → 2 ≤ (T 1).card →
      (∀ i ≤ m, ∀ x ∈ T i, Q.Adj (e x).val
        ((u :: d.support.tail).getD (turn d.support.tail.length c i) u)) →
      (∑ i ∈ range m, (T i).card) < 18) →
    ∃ v, ∃ p : Q.Walk v v, p.IsCycle ∧ d.length < p.length

theorem main : H1 → H2 → H3 → H4 → OMA.R_opg_chords_of_longest_cycles_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 h3 hard V inst Q u d packed H0 six lim overlap
  by_contra nope
  have longest : ∀ x, ∀ p : Q.Walk x x, p.IsCycle → p.length ≤ d.length :=
    fun x p hp => le_of_not_gt fun gt => nope ⟨x,p,hp,gt⟩
  let L := d.support.tail
  let H := OMA.R_opg_chords_of_longest_cycles_R1_H2_R1_H1_R1.hubs Q L
  let α := {x // x ∈ H}
  let tag (x : α) (v : V) := Q.Adj x.val v
  let s (i : ℕ) := univ.filter fun x : α => tag x ((u::L).getD i u)
  change 6 ≤ H.card at six
  have saved := packed
  obtain ⟨hs,feet,hits,_⟩ := packed
  have nd : L.Nodup := hs.1.support_nodup
  have chain : (u :: L).IsChain Q.Adj := by
    rw [show u :: L = d.support from d.cons_tail_support]
    exact d.isChain_adj_support
  have len : L.length = d.length := by simp [L]
  have last : (u :: L).getLast? = some u := by
    rw [show u :: L = d.support from d.cons_tail_support,
      List.getLast?_eq_some_getLast (by simp), d.getLast_support]
  have three := hs.1.three_le_length
  have hlast : L.getLast? = some u := by
    cases he : L with
    | nil => simp [he] at len; omega
    | cons a A => simpa [he,List.getLast?_cons] using last
  have hu : u ∈ L := by
    obtain ⟨A,hA⟩ := List.getLast?_eq_some_iff.mp hlast
    simp [hA]
  have mem (v : V) : v ∈ d.support ↔ v ∈ L := by
    rw [show d.support = u :: L from d.cons_tail_support.symm, List.mem_cons]
    exact ⟨fun h => h.elim (fun e => e.symm ▸ hu) id, Or.inr⟩
  have cover (v : V) (hv : v ∈ L) : ∃ x : {x // x ∈ H}, Q.Adj x.val v := by
    obtain ⟨x,hx,e⟩ := hs.2.2.2.1 v ((mem v).mpr hv)
    exact ⟨⟨x,mem_filter.mpr ⟨mem_univ _,fun h => hx ((mem x).mpr h),v,e.symm⟩⟩,e.symm⟩
  have live (i) (hi : i ≤ L.length) : (s i).Nonempty := by
    have v : (u::L).getD i u ∈ L := by
      rw [← mem,← d.cons_tail_support,List.getD_eq_getElem _ _ (by simp;omega)]
      exact List.getElem_mem _
    obtain ⟨x,hx⟩ := cover _ v
    exact ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩⟩
  have threefeet (x : α) : 3 ≤ (L.toFinset.filter (tag x)).card := (feet x.val x.property).1
  let P (i : ℕ) (x y : α) := Q.Adj x.val ((u::L).getD i u) ∧ Q.Adj y.val (L.getD i u)
  have hit (i) (hi : i < L.length) (x y : α) (p : P i x y) :
      OMA.R_opg_chords_of_longest_cycles_R1_H2_R1_H1_R1.Hit Q u L x.val y.val (L.getD i u) := by
    refine ⟨L.take i,L.drop (i+1),(u::L).getD i u,?_,prefix_head L u i hi,p⟩
    rw [List.getD_eq_getElem _ _ hi,← List.drop_eq_getElem_cons hi,List.take_append_drop]
  have sep (i) (hi : i < L.length) (x y : α) (p : P i x y) : x ≠ y :=
    fun e => (hits _ x.property _ y.property _ (hit i hi _ _ p)).1 (congrArg Subtype.val e)
  have unique (i j) (ij : i < j) (hj : j < L.length) (x y : α)
      (p : P i x y) (q : P j x y) : False := by
    have hi := ij.trans hj
    have same := (hits _ x.property _ y.property _ (hit i hi _ _ p)).2 _ (hit j hj _ _ q)
    rw [List.getD_eq_getElem _ _ hi,List.getD_eq_getElem _ _ hj] at same
    exact ij.ne (nd.getElem_inj_iff.mp same)
  have out (x : V) (hx : x ∈ H) : x ∉ L := (mem_filter.mp hx).2.1
  rw [← len] at longest
  have ban (i j k) (ij : i < j) (jk : j < k) (hk : k < L.length) : Ban P i j k :=
    local_obstruction u L H out nd chain hlast longest P (fun _ _ _ _ h => h)
      sep i j k ij jk hk
  have thin (β : Type) [Fintype β] (size : Fintype.card β = 6)
      (e : β → α) (inj : Function.Injective e)
      (c : ℕ) (hc : c < L.length) (m : ℕ) (hm : m ≤ L.length) (pos : 0 < m)
      (T : ℕ → Finset β) (nonempty : ∀ i ≤ m, (T i).Nonempty) (shared : 2 ≤ (T 1).card)
      (adj : ∀ i ≤ m, ∀ x ∈ T i, Q.Adj (e x).val
        ((u :: L).getD (turn L.length c i) u)) :
      (∑ i ∈ range m, (T i).card) < 18 := by
    let f := turn L.length c
    let S (i) := if i ≤ m then T i else univ
    have eq (i) (hi : i ≤ m) : S i = T i := if_pos hi
    have sumEq : (∑ i ∈ range m, (S i).card) = ∑ i ∈ range m, (T i).card :=
      sum_congr rfl fun i hi => by rw [eq i (mem_range.mp hi).le]
    rw [← sumEq]
    apply six_abstract h1 h2 h3 (α:=β) size m S (fun i hi => by rw [eq i hi]; exact nonempty i hi)
      (by rw [eq 1 pos]; exact shared) (fun x => ⟨m+1, by simp [S]⟩)
      (fun i x y => P (f i) (e x) (e y))
    · intro i hi x y a b
      rw [eq i hi.le] at a
      rw [eq (i+1) hi] at b
      refine ⟨adj i hi.le x a,?_⟩
      have hy := adj (i+1) hi y b
      rw [nextTurn hc (hi.trans_le hm),cyclic_step L u hlast _ (under hc (hi.le.trans hm))] at hy
      exact hy
    · intro i j ij hj x y a b
      have fj := under hc (hj.le.trans hm)
      have fi := under hc ((ij.trans hj).le.trans hm)
      have ne : f i ≠ f j := by
        unfold f turn
        split_ifs <;> omega
      rcases lt_or_gt_of_ne ne with h|h
      · exact unique _ _ h fj _ _ a b
      exact unique _ _ h fi _ _ b a
    · intro i hi x y a same
      exact sep _ (under hc (hi.le.trans hm)) _ _ a (congrArg e same)
    intro i j k ij jk hk x y z
    have fi := under hc ((ij.trans (jk.trans hk)).le.trans hm)
    have fj := under hc ((jk.trans hk).le.trans hm)
    have fk := under hc (hk.le.trans hm)
    have safe : Ban P (f i) (f j) (f k) := by
      rcases turns (c:=c) ij jk (hk.trans_le hm) with h|h|h
      · exact ban _ _ _ h.1 h.2 fk
      · exact spin (ban _ _ _ h.1 h.2 fi)
      exact spin (spin (ban _ _ _ h.1 h.2 fj))
    exact safe (e x) (e y) (e z)
  have large : 7 ≤ H.card := by
    by_contra! small
    have cap : Fintype.card α = 6 := (Fintype.card_coe H).trans (by omega)
    obtain ⟨x,hx,y,hy,ne,v,hv,a,b⟩ := overlap
    obtain ⟨c,hc,ec⟩ := List.mem_iff_getElem.mp hv
    change c < L.length at hc
    let f := turn L.length c
    have land : (u::L).getD (f 1) u = v := by
      rw [show f 1 = (c+1)%L.length by
        rw [show f 1 = turn L.length c (0+1) from rfl,nextTurn hc (by omega)]
        simp only [turn,Nat.add_zero,if_pos hc],cyclic_step L u hlast c hc,List.getD_eq_getElem _ _ hc,ec]
    have pair : 2 ≤ (s (f 1)).card := by
      apply Finset.one_lt_card.mpr
      refine ⟨⟨x,hx⟩,mem_filter.mpr ⟨mem_univ _,?_⟩,⟨y,hy⟩,mem_filter.mpr ⟨mem_univ _,?_⟩,
        fun e => ne (congrArg Subtype.val e)⟩
      · change Q.Adj x ((u :: L).getD (f 1) u)
        rwa [land]
      change Q.Adj y ((u :: L).getD (f 1) u)
      rwa [land]
    have upper := thin α cap id Function.injective_id c hc L.length le_rfl (by omega)
      (fun i => s (f i)) (fun i hi => live _ (under hc hi).le) pair
      (fun _ _ _ h => (mem_filter.mp h).2)
    have rot : (∑ i ∈ range L.length, (s (f i)).card) = ∑ i ∈ range L.length, (s i).card := by
      apply sum_bij (fun i _ => f i)
      · exact fun i hi => mem_range.mpr (under hc (mem_range.mp hi).le)
      · intro i hi j hj h
        rw [mem_range] at hi hj
        dsimp [f,turn] at h
        split_ifs at h <;> omega
      · intro j hj
        rw [mem_range] at hj
        refine ⟨if c ≤ j then j-c else L.length+j-c,?_,?_⟩
        · rw [mem_range]; split <;> omega
        unfold f turn
        split_ifs <;> omega
      exact fun _ _ => rfl
    rw [rot] at upper
    have count : (∑ i ∈ range L.length, (s i).card) =
        ∑ x, (L.toFinset.filter (tag x)).card := tally L u nd hlast tag
    have lower := sum_le_sum (s:=univ) (fun x _ => threefeet x)
    rw [sum_const,card_univ,cap] at lower
    rw [count] at upper
    norm_num at lower
    omega
  exact nope (hard V Q u d saved large lim overlap thin)

end OMA.R_opg_chords_of_longest_cycles_R1_H2_R1_H1_R1_H2_R1_H2_R1
