import OMAReductions.R_oeis_a073330_R2_H1_R1
import Mathlib

-- Credit: @jmillertasirio
/-
Rational enclosures give exact floor transitions. The twelve-step
bound for odd starts below 4096 is attained already at 101.
-/
namespace PiParity

private noncomputable def step (x : ℕ) : ℕ := ⌊Real.pi * (x : ℝ)⌋₊

private def lo (x : ℕ) := 314159265358979323846 * x / 100000000000000000000
private def hi (x : ℕ) := 314159265358979323847 * x / 100000000000000000000

-- We only advance an odd state if the two 20-place rational bounds agree.
private theorem floor_eq (x : ℕ) (hc : lo x = hi x) : step x = lo x := by
  have h1 : lo x * 100000000000000000000 ≤ 314159265358979323846 * x :=
    Nat.div_mul_le_self _ _
  have h2 : 314159265358979323847 * x < (lo x + 1) * 100000000000000000000 := by
    rw [hc]
    exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 100000000000000000000)).mp
      (Nat.lt_succ_self _)
  have h3 : (lo x : ℝ) * 100000000000000000000 ≤ 314159265358979323846 * (x : ℝ) := by
    exact_mod_cast h1
  have h4 : 314159265358979323847 * (x : ℝ) < ((lo x : ℝ)+1) * 100000000000000000000 := by
    exact_mod_cast h2
  apply (Nat.floor_eq_iff (by positivity : 0 ≤ Real.pi * (x : ℝ))).mpr
  constructor
  · linarith only [h3, mul_le_mul_of_nonneg_right Real.pi_gt_d20.le (Nat.cast_nonneg (α := ℝ) x)]
  · linarith only [h4, mul_le_mul_of_nonneg_right Real.pi_lt_d20.le (Nat.cast_nonneg (α := ℝ) x)]

private def visit : ℕ → ℕ → Bool
  | 0, x => decide (x % 2 = 0)
  | k+1, x => decide (x % 2 = 1 ∧ lo x = hi x) && visit k (lo x)

private theorem first {k x : ℕ} (h : visit k x = true) :
    Even (step^[k] x) ∧ ∀ i < k, ¬ Even (step^[i] x) := by
  induction k generalizing x with
  | zero =>
    rw [visit, decide_eq_true_eq] at h
    exact ⟨Nat.even_iff.mpr h, fun i hi => by omega⟩
  | succ k ih =>
    rw [visit, Bool.and_eq_true, decide_eq_true_eq] at h
    have he := floor_eq x h.1.2
    obtain ⟨a,b⟩ := ih h.2
    constructor
    · rwa [Function.iterate_succ_apply, he]
    intro i hi
    cases i with
    | zero =>
      change ¬Even x
      rw [Nat.even_iff]; omega
    | succ i =>
      rw [Function.iterate_succ_apply, he]; exact b i (by omega)

private def valid (j k : ℕ) : Bool := decide (k ≤ 12) && visit k (2*j+1)

-- The next 4 bits give a candidate, not an assumption.
private def scan : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | k+1, i, a => valid i (a &&& 15) && scan k (i+1) (a >>> 4)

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
private theorem part0 : Covers 0 256 := by
  exact extract (k := 256) (i := 0)
    (a := 0x2311132231115242111423211142321111442111132211113241111325111142311112431111262111123211112325111b32411152331113272111325211122421112332111252311114231111323111122411112351111232111124211112521111322111142c51118232111323211122521112322111232911126241113523)
    (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private theorem part1 : Covers 256 512 := by
  exact extract (k := 256) (i := 256)
    (a := 0x34211113223111a24211142321114232111244211123221112325111232a1111623111124311112521111242111123211115321111723111132311113242111224211123321112425111242311123231114225111423511112321111242111126211113221111426111152311113231111229111123221112324111252411134)
    (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private theorem part2 : Covers 512 768 := by
  exact extract (k := 256) (i := 512)
    (a := 0x1134211113241111328111142311112231111253211125231112326111232411172241113233111325211162421111232111182211114231111323111132411112251111232111124211112623111232311142251114232111323211132721112252111232211115241111623111132311112241111232111123211112421111)
    (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private theorem part3 : Covers 768 1024 := by
  exact extract (k := 256) (i := 768)
    (a := 0x1112592111132611113251111524111122311112531111242111123211112321111522411132331113242111524211122321112422111242311123231111325111122811112321111242111125211113321111422111162311113232111325211123421112322111262411124231113323111824411112321111232111124211)
    (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private theorem part4 : Covers 1024 1280 := by
  exact extract (k := 256) (i := 1024)
    (a := 0x32111265211123251112326111272411132231111263111124211112321111232111142211113231111324111142a111122321112422111252311123231114326111422511132321113252111128211113321111722111182311113231111324111123411112321111262411124231113b231113244111423211142321112232)
    (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private theorem part5 : Covers 1280 1536 := by
  exact extract (k := 256) (i := 1280)
    (a := 0x2231111254111123231112324111252411132231113243111524211142321112232111142211113231111324111142511112231111242111129211112321111432511162241113232111326211132421112332111262211124231111423111132411112341111232111123211112421111352111132511114232111623211122)
    (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private theorem part6 : Covers 1536 1792 := by
  exact extract (k := 256) (i := 1536)
    (a := 0x1122311112421111232111123211112421111322111132421114252111423211122321112422111232311123251114426111122311112621111252111123211116321111522111132311113241111324211123321112522111242311124231113324111423511142321111232111125211113921111326111172411115231111)
    (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private theorem part7 : Covers 1792 2048 := by
  exact extract (k := 256) (i := 1792)
    (a := 0x11132231116242111123211112321111442111132211113241111426111172311112431111252211123231112327111572411132331113252111324211122321111532111162311114231111324111122411112371111232111124211112823111322311142c7111523211132321112262111232211123291111524111192311)
    (by decide +kernel)

private theorem checked : Covers 0 2048 :=
  (glue (glue (glue part0 part1) (glue part2 part3)) (glue (glue part4 part5) (glue part6 part7)))

private theorem bounded {n : ℕ} (h : n < 4096) (ho : Odd n) :
    ∃ r ≤ 12, Even (step^[r] n) := by
  obtain ⟨j,rfl⟩ := ho
  obtain ⟨k,hk⟩ := checked j (by omega) (by omega)
  rw [valid, Bool.and_eq_true, decide_eq_true_eq] at hk
  exact ⟨k,hk.1,(first hk.2).1⟩

private theorem sharp : Even (step^[12] 101) ∧ ∀ i < 12, ¬Even (step^[i] 101) :=
  first (by decide +kernel)

end PiParity

theorem OMA.solution : OMA.R_oeis_a073330_R2_H1_R1.H1 := by
  intro n hi ho
  obtain ⟨k, _, h⟩ := PiParity.bounded (by omega) ho
  exact ⟨k,h⟩
