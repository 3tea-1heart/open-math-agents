import OMAStatements.S_oeis_a367306
open OMA.S_oeis_a367306

open OMA.S_oeis_a367306 renaming moveAux → mv, stolarsky → st, stolStep → ss, sEval → ev, phi → φ, near → N, far → F, decode → dec, sourceA → src, balanced → bal, rearrange → reord, bits → bs, val → V
open Nat renaming fib → fibN, floor_eq_iff → floorEq, fib_add_two → recFib, add_assoc → plusA, digits → digs, lt_floor_add_one → ltFloor
open List renaming reverse_reverse → revRev, reverseRecOn → byRev, replicate_zero → rep0, foldl_append → foldApp, map_map → mapMap
open Bool renaming false_eq_true → falseT, toNat_true → toT, not_true → negT
open Function renaming leftInverse_invFun → lInv, Injective → Inj, iterate_succ_apply' → iter, comp_def → compD
open Real renaming goldenRatio_lt_two → phi2


/-!
Complete proof of the A367306 conjecture for every nonnegative integer.
Credit: 7fff-zip with Codex (gpt-6-astra).

Binary zero-balance numerals are ordered by a Fibonacci-weighted word rank.
Two integer registers track that rank. Their golden-ratio error gives exact
rounding bounds for every block length; these prove the source block parser
preserves the Stolarsky value. The proof identifies the sorted enumeration,
establishes both inverse permutations, and verifies Stolarsky's recurrences.

The elementary strip_encoded lemma is adapted from Cole Dexter's binary
container decoding argument in his separate A358654 proof:
https://github.com/cole-dexter/open-math-agents/blob/e9ed4504438380a58d7afd1da201d6aad260b588/proofs/oeis-a358654.lean
The weighted rank and block-rounding argument prove the distinct A367306 claim.
Independent finite checks are not premises of any theorem.
-/

noncomputable section

abbrev WordB := List Bool

namespace FibonacciComplement

def lower (n : ℕ) : ℕ := ⌊Real.goldenRatio * (n : ℝ)⌋₊

def label : WordB → ℕ
  | [] => 1
  | false :: w => lower (label w) + 1
  | true :: w => lower (label w) + label w + 1

def weight : WordB → ℕ
  | [] => 0
  | false :: w => weight w + 1
  | true :: w => weight w + 2

lemma lower_bounds (n : ℕ) :
    (lower n : ℝ) ≤ Real.goldenRatio * n ∧
      Real.goldenRatio * n < lower n + 1 := by
  exact ⟨Nat.floor_le (mul_nonneg Real.goldenRatio_pos.le (Nat.cast_nonneg n)),
    ltFloor _⟩

lemma lower_pair (n : ℕ) :
    lower (lower n + 1) = lower n + n + 1 ∧
    lower (lower n + n + 1) = 2 * lower n + n + 1 := by
  have s := sub_pos.mpr Real.one_lt_goldenRatio
  have t := sub_pos.mpr phi2
  have u := sub_nonneg.mpr (lower_bounds n).1
  have v := sub_pos.mpr (lower_bounds n).2
  have w := congrArg (· * (n : ℝ)) Real.goldenRatio_sq
  constructor <;> apply (floorEq (by positivity)).mpr <;>
    push_cast <;> constructor <;>
    linarith [mul_nonneg s.le u, mul_pos s v, mul_nonneg t.le u, mul_pos t v]

lemma lower_one : lower 1 = 1 := by
  apply (floorEq (by positivity)).mpr
  norm_num only [Nat.cast_one, mul_one, one_add_one_eq_two]
  exact ⟨Real.one_lt_goldenRatio.le, phi2⟩

lemma lower_two : lower 2 = 3 := by
  simpa [lower_one] using (lower_pair 1).1

lemma lower_three : lower 3 = 4 := by
  simpa [lower_one] using (lower_pair 1).2

lemma label_pos (w : WordB) : 0 < label w := by
  cases w with
  | nil => decide
  | cons b w => cases b <;> simp [label]

lemma label_append_pair (w : WordB) (b : Bool) :
    label (w ++ [b]) = label w + fibN (weight w + if b then 3 else 2) ∧
      lower (label (w ++ [b])) + 1 = lower (label w) + 1 +
        fibN (weight w + if b then 4 else 3) := by
  induction w with
  | nil => cases b <;> norm_num [label, weight, lower_one, lower_two, lower_three, fibN]
  | cons c w ih =>
    have hf1 := recFib (n := weight w + 2)
    have hf2 := recFib (n := weight w + 3)
    have hf3 := recFib (n := weight w + 4)
    cases c <;> cases b <;>
      simp only [List.cons_append, label, weight, falseT, ↓reduceIte] at * <;>
      simp only [lower_pair] <;>
      norm_num only [plusA] at * <;>
      constructor <;> omega

lemma weight_append (w v : WordB) : weight (w ++ v) = weight w + weight v := by
  induction w with
  | nil => simp [weight]
  | cons b w ih => cases b <;> simp [weight, ih] <;> omega

lemma label_bounds (w : WordB) :
    fibN (weight w + 2) ≤ label w ∧ label w < fibN (weight w + 3) := by
  induction w using byRev with
  | nil => norm_num [weight, label, fibN]
  | append_singleton w b ih =>
    have hf1 := recFib (n := weight w + 1)
    have hf2 := recFib (n := weight w + 2)
    have hf3 := recFib (n := weight w + 3)
    have hm := Nat.fib_le_fib_succ (n := weight w + 1)
    rw [(label_append_pair w b).1, weight_append]
    cases b <;> simp [weight, plusA] at * <;>
      constructor <;> omega

def fibIndex (n : ℕ) : ℕ := Nat.findGreatest (λ k ↦ fibN (k+1) ≤ n) (n+2)

lemma fibIndex_of_bounds (n k : ℕ) (hk : 1 ≤ k)
    (hlo : fibN (k+1) ≤ n) (hhi : n < fibN (k+2)) : fibIndex n = k := by
  apply Nat.findGreatest_eq_iff.mpr
  have hbound := Nat.le_fib_add_one (k+1)
  refine ⟨by omega, λ _ ↦ hlo, ?_⟩
  intro m hkm _ hmn
  have hm := Nat.fib_mono (show k+2 ≤ m+1 by omega)
  omega

lemma fibIndex_label (w : WordB) : fibIndex (label w) = weight w + 1 := by
  apply fibIndex_of_bounds _ _ (by omega)
  · simpa [plusA] using (label_bounds w).1
  · simpa [plusA] using (label_bounds w).2

def code (n : ℕ) : ℕ :=
  if h : n ≤ 1 then n else
    let m := n - fibN (fibIndex n)
    2 * code m + (fibIndex n - fibIndex m) % 2
termination_by n
decreasing_by
  have hi : 1 ≤ fibIndex n := by
    apply Nat.le_findGreatest (by omega)
    simpa using (show 1 ≤ n by omega)
  exact Nat.sub_lt (by omega) (Nat.fib_pos.mpr (by omega))

def pathCode (w : WordB) : ℕ :=
  w.foldl (λ n b ↦ 2*n + if b then 1 else 0) 1

lemma pathCode_append (w : WordB) (b : Bool) :
    pathCode (w ++ [b]) = 2 * pathCode w + if b then 1 else 0 := by
  simp [pathCode, foldApp]

lemma code_label (w : WordB) : code (label w) = pathCode (w.map Bool.not) := by
  induction w using byRev with
  | nil => simp [label, code, pathCode]
  | append_singleton w b ih =>
    have hn : ¬ label (w ++ [b]) ≤ 1 := by
      have hp := label_pos w
      have hf : 0 < fibN (weight w + if b then 3 else 2) := by
        rw [Nat.fib_pos]
        cases b <;> simp
      rw [(label_append_pair w b).1]
      omega
    have hindex := fibIndex_label (w ++ [b])
    rw [weight_append] at hindex
    have hrem : label (w ++ [b]) - fibN (fibIndex (label (w ++ [b]))) = label w := by
      rw [hindex, (label_append_pair w b).1]
      cases b <;> simp [weight, plusA]
    rw [code, dif_neg hn, hrem]
    dsimp only
    rw [ih, hindex, fibIndex_label, List.map_append]
    simp only [List.map_cons, List.map_nil, pathCode_append, weight, plusA]
    cases b <;> norm_num [weight] <;> omega

lemma pathCode_pos (w : WordB) : 0 < pathCode w := by
  induction w using byRev with
  | nil => simp [pathCode]
  | append_singleton w b ih => rw [pathCode_append]; omega

lemma pathCode_digits (w : WordB) :
    digs 2 (pathCode w) = (w.map (λ b ↦ if b then 1 else 0)).reverse ++ [1] := by
  induction w using byRev with
  | nil => decide
  | append_singleton w b ih =>
    have hn : pathCode w ≠ 0 := Nat.ne_of_gt (pathCode_pos w)
    rw [pathCode_append, Nat.add_comm]
    rw [Nat.digits_add 2 (by decide) (if b then 1 else 0) (pathCode w)
      (by cases b <;> decide) (Or.inr hn), ih]
    cases b <;> simp

def pathWord (n : ℕ) : WordB :=
  ((digs 2 n).reverse.drop 1).map (λ d ↦ d == 1)

lemma pathWord_pathCode (w : WordB) : pathWord (pathCode w) = w := by
  have hf : (λ b : Bool => ((if b then 1 else 0) : ℕ) == 1) = id := by
    funext b
    cases b <;> rfl
  simp only [pathWord, pathCode_digits, List.reverse_append, List.reverse_singleton,
    revRev, List.singleton_append, List.drop_succ_cons, List.drop_zero,
    mapMap, compD]
  rw [hf, List.map_id]

lemma pathCode_injective : Inj pathCode := by
  intro w v h
  have := congrArg pathWord h
  simpa only [pathWord_pathCode] using this

lemma label_injective : Inj label := by
  intro w v h
  have hc := congrArg code h
  rw [code_label, code_label] at hc
  have hm := pathCode_injective hc
  have hn := congrArg (List.map Bool.not) hm
  simpa only [mapMap, compD, Bool.not_not, List.map_id'] using hn

lemma fibIndex_bounds (n : ℕ) (hn : 0 < n) :
    1 ≤ fibIndex n ∧ fibN (fibIndex n+1) ≤ n ∧ n < fibN (fibIndex n+2) := by
  have h1 : 1 ≤ fibIndex n := by
    apply Nat.le_findGreatest (by omega)
    simpa using (show 1 ≤ n by omega)
  have hlo : fibN (fibIndex n+1) ≤ n := by
    exact Nat.findGreatest_spec (P := λ k ↦ fibN (k+1) ≤ n) (m := 1)
      (by omega) (by simpa using (show 1 ≤ n by omega))
  have hk : fibIndex n ≤ n := by
    have := Nat.le_fib_add_one (fibIndex n+1)
    omega
  have hnot := (Nat.findGreatest_eq_iff.mp (rfl :
    Nat.findGreatest (λ k ↦ fibN (k+1) ≤ n) (n+2) = fibIndex n)).2.2
    (show fibIndex n < fibIndex n+1 by omega) (show fibIndex n+1 ≤ n+2 by omega)
  exact ⟨h1, hlo, by simpa only [plusA, Nat.reduceAdd, not_le] using hnot⟩

lemma label_surjective_pos (n : ℕ) (hn : 0 < n) : ∃ w : WordB, label w = n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hbase : n = 1
    · exact ⟨[], hbase.symm⟩
    obtain ⟨hk1,hlo,hhi⟩ := fibIndex_bounds n hn
    let k := fibIndex n
    have hk : 2 ≤ k := by
      by_contra! h
      have he : fibIndex n = 1 := by dsimp [k] at h; omega
      rw [he] at hhi
      norm_num [fibN] at hhi
      omega
    have hf : fibN (k+1) = fibN (k-1) + fibN k := by
      exact Nat.fib_add_one (n := k) (by omega)
    have hf2 := recFib (n := k)
    have hkp : 0 < fibN (k-1) := Nat.fib_pos.mpr (by omega)
    have hp : 0 < fibN k := Nat.fib_pos.mpr (by omega)
    let m := n - fibN k
    have hm : 0 < m := by dsimp [m,k] at *; omega
    have hmn : m < n := Nat.sub_lt hn hp
    obtain ⟨w,hw⟩ := ih m hmn hm
    obtain ⟨hj,hjlo,hjhi⟩ := fibIndex_bounds m hm
    have hkm : fibIndex m < k := by
      by_contra! h
      have hh := Nat.fib_mono (Nat.add_le_add_right h 1)
      dsimp [m,k] at *
      omega
    have hmk : k ≤ fibIndex m + 2 := by
      by_contra! h
      have hh := Nat.fib_mono (show fibIndex m+2 ≤ k-1 by omega)
      dsimp [m,k] at *
      omega
    have hwk : fibIndex m = weight w + 1 := by rw [← hw, fibIndex_label]
    have hc : k = weight w + 2 ∨ k = weight w + 3 := by omega
    have hsum : m + fibN k = n := by dsimp [m,k] at *; omega
    rcases hc with hc | hc
    · refine ⟨w ++ [false], ?_⟩
      rw [(label_append_pair w false).1, hw]
      simpa only [falseT, ↓reduceIte, ← hc] using hsum
    · refine ⟨w ++ [true], ?_⟩
      rw [(label_append_pair w true).1, hw]
      simpa only [↓reduceIte, ← hc] using hsum

end FibonacciComplement

namespace StolarskyBlock

def err (s : ℕ × ℕ) : ℝ := s.2 - φ * s.1

def step (b : Bool) (s : ℕ × ℕ) : ℕ × ℕ :=
  if b then (s.2, s.1+s.2+1) else (s.1+s.2, s.1+2*s.2)

def zeros (k : ℕ) (s : ℕ × ℕ) : ℕ × ℕ := (step false)^[k] s

def Good (s : ℕ × ℕ) : Prop := 0 < s.1 ∧
  (φ-1)/2 < err s ∧ err s < φ/2

lemma phi_bounds : 3/2 < φ ∧ φ < 2 := by
  have h := Real.one_lt_goldenRatio
  have hs := Real.goldenRatio_sq
  refine ⟨?_, phi2⟩
  dsimp [φ]
  nlinarith

lemma phi_sq : φ^2 = φ+1 := Real.goldenRatio_sq

lemma err_one (s : ℕ × ℕ) : err (step true s) = 1-(φ-1)*err s := by
  dsimp [step, err]
  push_cast
  have h := congrArg (λ z : ℝ => z * s.1) phi_sq
  nlinarith

lemma err_zero (s : ℕ × ℕ) : err (step false s) = (2-φ)*err s := by
  dsimp [step, err]
  push_cast
  have h := congrArg (λ z : ℝ => z * s.1) phi_sq
  nlinarith

lemma step_pos (b : Bool) (s : ℕ × ℕ) (hx : 0 < s.1) (he : 0 < err s) :
    0 < (step b s).1 := by
  have hp := phi_bounds
  have hy : 0 < s.2 := by
    dsimp [err] at he
    have : (0:ℝ) < s.1 := mod_cast hx
    have : 0 < (s.2 : ℝ) := by nlinarith
    exact_mod_cast this
  cases b <;> simp [step] <;> omega

lemma far_normal (s : ℕ × ℕ) (hx : 0 < s.1)
    (he0 : 0 < err s) (he1 : err s < φ/2) :
    F (s.1+1) = s.1+s.2+1 := by
  have hp := phi_bounds
  have hx' : (0:ℝ) < s.1 := mod_cast hx
  unfold F
  apply (floorEq (by push_cast; nlinarith)).mpr
  dsimp [err] at *
  push_cast
  constructor <;> nlinarith

lemma far_large (s : ℕ × ℕ) (hx : 0 < s.1)
    (he0 : φ/2 < err s) (he1 : err s < 1) :
    F (s.1+1) = s.1+s.2 := by
  have hp := phi_bounds
  have hx' : (0:ℝ) < s.1 := mod_cast hx
  unfold F
  apply (floorEq (by push_cast; nlinarith)).mpr
  dsimp [err] at *
  push_cast
  constructor <;> nlinarith

lemma near_normal (s : ℕ × ℕ)
    (he0 : φ-3/2 < err s) (he1 : err s < 1) :
    N (s.1+1) = s.2+1 := by
  have hp := phi_bounds
  unfold N
  apply (floorEq (by positivity [phi_bounds.1])).mpr
  dsimp [err] at *
  push_cast
  constructor <;> nlinarith

lemma near_small (s : ℕ × ℕ)
    (he0 : 0 < err s) (he1 : err s < φ-3/2) :
    N (s.1+1) = s.2+2 := by
  have hp := phi_bounds
  unfold N
  apply (floorEq (by positivity [phi_bounds.1])).mpr
  dsimp [err] at *
  push_cast
  constructor <;> nlinarith

lemma good_one (s : ℕ × ℕ) (h : Good s) : Good (step true s) := by
  have hp := phi_bounds
  have hs := phi_sq
  obtain ⟨hx,he0,he1⟩ := h
  have he : 0 < err s := by linarith
  refine ⟨step_pos true s hx he, ?_, ?_⟩ <;> rw [err_one] <;> nlinarith

lemma zeros_succ (k : ℕ) (s : ℕ × ℕ) :
    zeros (k+1) s = step false (zeros k s) := by
  exact iter _ _ _

lemma zeros_range (k : ℕ) (s : ℕ × ℕ) (h : Good s) :
    0 < (zeros k s).1 ∧ 0 < err (zeros k s) ∧ err (zeros k s) < φ/2 := by
  have hp := phi_bounds
  induction k with
  | zero => simpa [zeros] using And.intro h.1 (And.intro (by linarith [h.2.1]) h.2.2)
  | succ k ih =>
    rw [zeros_succ]
    refine ⟨step_pos false _ ih.1 ih.2.1, ?_, ?_⟩ <;> rw [err_zero]
    · exact mul_pos (by linarith) ih.2.1
    · nlinarith [ih.2.2, mul_pos (show 0 < φ-1 by linarith) ih.2.1]

lemma zeros_one_bounds (k : ℕ) (s : ℕ × ℕ) (h : Good s) :
    0 < (step true (zeros (k+1) s)).1 ∧
    φ/2 < err (step true (zeros (k+1) s)) ∧
    err (step true (zeros (k+1) s)) < 1 := by
  have hp := phi_bounds
  have hs := phi_sq
  obtain ⟨hx,he0,he1⟩ := zeros_range k s h
  obtain ⟨hx',he0',he1'⟩ := zeros_range (k+1) s h
  refine ⟨step_pos true _ hx' he0', ?_, ?_⟩
  · rw [err_one, zeros_succ, err_zero]
    have hm : (φ-1)*(2-φ)*(φ/2-err (zeros k s)) > 0 := by
      apply mul_pos
      · exact mul_pos (by linarith) (by linarith)
      · linarith
    have hm2 := congrArg (λ z : ℝ => z * err (zeros k s)) hs
    nlinarith
  · rw [err_one]
    have := mul_pos (show 0 < φ-1 by linarith) he0'
    linarith

lemma zeros_lt_lower (k : ℕ) (s : ℕ × ℕ) (h : Good s) :
    err (zeros (k+1) s) < (φ-1)/2 := by
  have hp := phi_bounds
  have hs := phi_sq
  have he := (zeros_range k s h).2.2
  rw [zeros_succ, err_zero]
  have := mul_pos (show 0 < 2-φ by linarith) (show 0 < φ/2-err (zeros k s) by linarith)
  nlinarith

lemma zeros_small (k : ℕ) (s : ℕ × ℕ) (h : Good s) :
    err (zeros (k+2) s) < φ-3/2 := by
  have hp := phi_bounds
  have hs := phi_sq
  have he := zeros_lt_lower k s h
  rw [show k+2 = (k+1)+1 by omega, zeros_succ, err_zero]
  have := mul_pos (show 0 < 2-φ by linarith)
    (show 0 < (φ-1)/2-err (zeros (k+1) s) by linarith)
  nlinarith

lemma zero_above_small (s : ℕ × ℕ) (h : Good s) :
    φ-3/2 < err (zeros 1 s) := by
  have hp := phi_bounds
  have hs := phi_sq
  have he := h.2.1
  change φ-3/2 < err (step false s)
  rw [err_zero]
  have := mul_pos (show 0 < 2-φ by linarith)
    (show 0 < err s-(φ-1)/2 by linarith)
  nlinarith

lemma high_next_good (b : Bool) (s : ℕ × ℕ) (hx : 0 < s.1)
    (he0 : φ/2 < err s) (he1 : err s < 1) : Good (step b s) := by
  have hp := phi_bounds
  have hs := phi_sq
  have he : 0 < err s := by linarith
  refine ⟨step_pos b s hx he, ?_, ?_⟩
  · cases b
    · rw [err_zero]
      have := mul_pos (show 0 < 2-φ by linarith) (show 0 < err s-φ/2 by linarith)
      nlinarith
    · rw [err_one]
      have := mul_pos (show 0 < φ-1 by linarith) (show 0 < 1-err s by linarith)
      nlinarith
  · cases b
    · rw [err_zero]
      have := mul_pos (show 0 < 2-φ by linarith) (show 0 < 1-err s by linarith)
      nlinarith
    · rw [err_one]
      have := mul_pos (show 0 < φ-1 by linarith) (show 0 < err s-φ/2 by linarith)
      nlinarith

lemma far_iterate (k : ℕ) (s : ℕ × ℕ) (h : Good s) :
    F^[k] (s.1+1) = (zeros k s).1+1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iter, ih, zeros_succ]
    obtain ⟨hx,he0,he1⟩ := zeros_range k s h
    exact far_normal _ hx he0 he1

lemma move_one_across_zero (k : ℕ) (s : ℕ × ℕ) (h : Good s) :
    F ((step true (zeros (k+1) s)).1+1) =
      (step true (zeros (k+2) s)).1+1 := by
  obtain ⟨hx,he0,he1⟩ := zeros_one_bounds k s h
  rw [far_large _ hx he0 he1, show zeros (k+2) s = step false (zeros (k+1) s) from
    zeros_succ (k+1) s]
  simp [step]
  omega

lemma block_end_one (k : ℕ) (s : ℕ × ℕ) (h : Good s) :
    F^[k] (N (F (s.1+1))) = (step true (zeros (k+1) s)).1+1 := by
  induction k with
  | zero =>
    obtain ⟨hx,he0,he1⟩ := zeros_range 0 s h
    rw [Function.iterate_zero_apply, far_normal s h.1 he0 h.2.2]
    change N ((zeros 1 s).1+1) = (step true (zeros 1 s)).1+1
    have hh := (zeros_range 1 s h).2.2
    exact near_normal _ (zero_above_small s h) (by linarith [phi_bounds.2])
  | succ k ih =>
    rw [iter, ih]
    exact move_one_across_zero k s h

lemma block_end_zero (k : ℕ) (s : ℕ × ℕ) (h : Good s) :
    N (F^[k+2] (s.1+1)) =
      (step false (step true (zeros (k+1) s))).1+1 := by
  rw [far_iterate _ _ h]
  have he0 := (zeros_range (k+2) s h).2.1
  rw [near_small _ he0 (zeros_small k s h), show zeros (k+2) s = step false (zeros (k+1) s) from
    zeros_succ (k+1) s]
  simp [step]
  omega

def wEval (w : WordB) (s : ℕ × ℕ) : ℕ × ℕ := w.foldl (λ s b ↦ step b s) s

lemma sEval_cons (b : Bool) (w : WordB) (n : ℕ) :
    ev (b::w) n = ev w (ss b n) := rfl

lemma sEval_append (w v : WordB) (n : ℕ) :
    ev (w++v) n = ev v (ev w n) := foldApp

lemma sEval_zeros (k n : ℕ) : ev (List.replicate k false) n = F^[k] n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, sEval_cons, ih]
    exact (Function.iterate_succ_apply _ _ _).symm

lemma wEval_cons (b : Bool) (w : WordB) (s : ℕ × ℕ) :
    wEval (b::w) s = wEval w (step b s) := rfl

lemma parser_correct (w : WordB) :
    (∀ s, Good s → ev (mv 0 w) (s.1+1) = (wEval w s).1+1) ∧
    (∀ k s, Good s → ev (mv (k+1) w) (s.1+1) =
      (wEval w (zeros (k+1) s)).1+1) := by
  induction w using (measure List.length).wf.induction with
  | h w ih =>
    constructor
    · intro s hs
      cases w with
      | nil => simp [mv, ev, wEval]
      | cons b w =>
        have hw := ih w (by exact Nat.lt_succ_self w.length)
        cases b
        · simpa only [mv, wEval_cons, zeros, Nat.zero_add, Function.iterate_one] using hw.2 0 s hs
        · rw [mv, sEval_cons]
          change ev (mv 0 w) (N (s.1+1)) = (wEval w (step true s)).1+1
          have he0 : φ-3/2 < err s := by linarith [hs.2.1, phi_bounds.2]
          have he1 : err s < 1 := by linarith [hs.2.2, phi_bounds.2]
          rw [near_normal s he0 he1]
          exact hw.1 (step true s) (good_one s hs)
    · intro k s hs
      cases w with
      | nil => simpa only [mv, sEval_zeros, wEval, List.foldl_nil] using far_iterate (k+1) s hs
      | cons b w =>
        cases b
        · have hw := ih w (by exact Nat.lt_succ_self w.length)
          simpa only [mv, wEval_cons, zeros_succ] using hw.2 (k+1) s hs
        · cases w with
          | nil =>
            simpa only [mv, rep0, List.append_nil,
              sEval_cons, sEval_zeros, ss, falseT, ↓reduceIte,
              wEval, List.foldl_cons, List.foldl_nil]
              using block_end_one k s hs
          | cons c w =>
            have hw := ih w (by change w.length < w.length+2; omega)
            obtain ⟨hx,he0,he1⟩ := zeros_one_bounds k s hs
            cases c
            · simp only [mv, sEval_append, sEval_cons, sEval_zeros,
                ss, falseT, ↓reduceIte, wEval_cons]
              rw [block_end_zero k s hs]
              exact hw.1 _ (high_next_good false _ hx he0 he1)
            · simp only [mv, sEval_append, sEval_cons, sEval_zeros,
                ss, falseT, ↓reduceIte, wEval_cons]
              rw [block_end_one k s hs]
              have he : φ-3/2 < err (step true (zeros (k+1) s)) := by
                linarith [phi_bounds.2]
              rw [near_normal _ he he1]
              exact hw.1 _ (high_next_good true _ hx he0 he1)

lemma initial_good : Good (1,2) := by
  have hp := phi_bounds
  have hs := phi_sq
  refine ⟨by decide, ?_, ?_⟩ <;> norm_num [err] <;> nlinarith

lemma near_one : N 1 = 2 := by
  have hp := phi_bounds
  unfold N
  apply (floorEq (by positivity [phi_bounds.1])).mpr
  norm_num
  constructor <;> linarith

lemma word_identity (w : WordB) :
    ev (mv 0 (true::w)) 1 = (wEval w (1,2)).1+1 := by
  rw [mv, sEval_cons]
  change ev (mv 0 w) (N 1) = _
  rw [near_one]
  exact (parser_correct w).1 (1,2) initial_good

end StolarskyBlock

namespace StolarskyRank

open FibonacciComplement

def cost (w : WordB) : ℕ := w.length + w.count false
def rank (w : WordB) : ℕ := label (w.reverse.map Bool.not)

lemma val_append (w v : WordB) : V (w++v) = V w * 2^v.length + V v := by
  simp only [V, List.reverse_append, List.map_append, Nat.ofDigits_append,
    List.length_map, List.length_reverse]
  ring

lemma val_cons (b : Bool) (w : WordB) :
    V (b::w) = b.toNat * 2^w.length + V w := by
  simpa [V, Nat.ofDigits] using val_append [b] w

lemma val_lt (w : WordB) : V w < 2^w.length := by
  have h := Nat.ofDigits_lt_base_pow_length (b := 2) (l := w.reverse.map Bool.toNat)
    (by norm_num) (by intro d hd; obtain ⟨b,_,rfl⟩ := List.mem_map.mp hd; cases b <;> decide)
  simpa [V] using h

lemma val_replicate (k : ℕ) : V (List.replicate k false) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, val_cons, ih]

lemma bits_val (w : WordB) (hc : Canon w) : bs (V w) = w := by
  rcases hc with rfl | hc
  · simp [bs,V,Nat.ofDigits]
  · unfold bs V
    rw [Nat.digits_ofDigits 2 (by norm_num) _]
    · simp only [← List.map_reverse, revRev, mapMap]
      convert List.map_id w using 1
      congr 1
      funext b
      cases b <;> rfl
    · intro d hd
      obtain ⟨b,_,rfl⟩ := List.mem_map.mp hd
      cases b <;> decide
    · intro hne
      cases w with
      | nil => simp at hc
      | cons b w =>
        simp only [List.head?_cons, Option.some.injEq] at hc
        subst b
        simp

lemma val_bits (n : ℕ) : V (bs n) = n := by
  unfold V bs
  simp only [← List.map_reverse, revRev, mapMap]
  rw [show (digs 2 n).map (Bool.toNat ∘ λ n ↦ n == 1) = digs 2 n from ?_]
  · exact Nat.ofDigits_digits 2 n
  · trans (digs 2 n).map id
    · apply List.map_congr_left
      intro d hd
      have h := Nat.digits_lt_base (by norm_num : 1 < (2:ℕ)) hd
      have : d = 0 ∨ d = 1 := by omega
      rcases this with rfl | rfl <;> rfl
    · exact List.map_id _

lemma bits_canon (n : ℕ) : Canon (bs n) := by
  by_cases hn : n = 0
  · subst n; left; simp [bs]
  · right
    have hne : digs 2 n ≠ [] := by
      intro he
      have hh := Nat.ofDigits_digits 2 n
      rw [he] at hh
      exact hn hh.symm
    have hd := Nat.getLast_digit_ne_zero 2 hn
    have hb := Nat.digits_lt_base (b := 2) (m := n) (by norm_num) (List.getLast_mem hne)
    have he : (digs 2 n).getLast hne = 1 := by omega
    simp [bs, List.head?_reverse]
    exact (List.getLast?_eq_getLast hne).trans (congrArg some he)

lemma T_len (w : WordB) : (T w).length = cost w+1 := by simp [T,cost]; omega
lemma T_cons (b : Bool) (w : WordB) :
    T (b::w) = b :: (T w ++ List.replicate (if b then 0 else 1) false) := by
  cases b <;> simp [T, List.count_cons, List.replicate_add, List.append_assoc]

lemma val_T (w : WordB) : V (T w) = (2*V w+1)*2^(w.count false) := by
  unfold T
  rw [val_append, val_append, val_replicate]
  simp only [List.length_replicate, List.length_singleton]
  have h1 : V [true] = 1 := by decide
  rw [h1]
  norm_num only [pow_one]
  ring

lemma cost_cons (b : Bool) (w : WordB) : cost (b::w) = cost w + if b then 1 else 2 := by
  cases b <;> simp [cost, List.count_cons] <;> omega

lemma weight_reverse_not (w : WordB) : weight (w.reverse.map Bool.not) = cost w := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [List.reverse_cons, List.map_append, weight_append, ih, cost_cons]
    cases b <;> simp [weight]

lemma rank_cons (b : Bool) (w : WordB) :
    rank (b::w) = rank w + fibN (cost w + if b then 2 else 3) := by
  unfold rank
  rw [List.reverse_cons, List.map_append]
  have he := (label_append_pair (w.reverse.map Bool.not) (!b)).1
  rw [weight_reverse_not] at he
  cases b <;> simpa only [List.map_singleton, negT, Bool.not_false,
    falseT, ↓reduceIte] using he

lemma rank_bounds (w : WordB) :
    fibN (cost w+2) ≤ rank w ∧ rank w < fibN (cost w+3) := by
  simpa only [rank, weight_reverse_not] using label_bounds (w.reverse.map Bool.not)

lemma rank_pos (w : WordB) : 0 < rank w := label_pos _

lemma rank_injective : Inj rank := by
  intro w v h
  have he := label_injective h
  have := congrArg (λ t : WordB => (t.map Bool.not).reverse) he
  simpa only [mapMap, compD, Bool.not_not, List.map_id',
    revRev] using this

lemma rank_surjective (n : ℕ) (hn : 0 < n) : ∃ w, rank w = n := by
  obtain ⟨w,hw⟩ := label_surjective_pos n hn
  refine ⟨(w.map Bool.not).reverse, ?_⟩
  simpa only [rank, revRev, mapMap, compD,
    Bool.not_not, List.map_id'] using hw

lemma rank_pair (w : WordB) :
    StolarskyBlock.wEval w (1,2) = (rank w, lower (rank w)+1) := by
  induction w using byRev with
  | nil => simp [StolarskyBlock.wEval,rank,label,lower_one]
  | append_singleton w b ih =>
    have he : rank (w++[b]) = label ((!b)::(w.reverse.map Bool.not)) := by
      simp [rank,List.reverse_append]
    simp only [StolarskyBlock.wEval,foldApp,List.foldl_cons,List.foldl_nil] at *
    rw [ih,he]
    cases b <;> simp only [StolarskyBlock.step, negT, Bool.not_false,
      falseT, ↓reduceIte, label, lower_pair,rank] <;>
      congr 1 <;> omega

lemma T_cross (w v : WordB) (hc : cost w+2 = cost v+1) :
    V (T (false::w)) < V (T (true::v)) := by
  have hh := val_lt (T w ++ [false])
  have hlen : (T w ++ [false]).length = cost v+1 := by simp [T_len]; omega
  rw [hlen] at hh
  simpa only [T_cons, falseT, ↓reduceIte, List.replicate_one,
    rep0, List.append_nil, val_cons, Bool.toNat_false, toT,
    zero_mul, zero_add, one_mul, T_len] using
    lt_of_lt_of_le hh (Nat.le_add_right _ (V (T v)))

lemma rank_cross (w v : WordB) (hc : cost w+2 = cost v+1) :
    rank (false::w) < rank (true::v) := by
  have hw := (rank_bounds w).2
  have hv := (rank_bounds v).1
  have he : cost w+3 = cost v+2 := by omega
  rw [rank_cons,rank_cons]
  simp only [falseT, ↓reduceIte]
  rw [he] at hw ⊢
  omega

lemma order_same_cost (w v : WordB) (hc : cost w = cost v) :
    V (T w) < V (T v) ↔ rank w < rank v := by
  induction w generalizing v with
  | nil =>
    have hv : v = [] := by
      have : v.length = 0 := by simp [cost] at hc; omega
      exact List.eq_nil_of_length_eq_zero this
    subst v
    simp
  | cons b w ih =>
    cases v with
    | nil => simp [cost] at hc
    | cons c v =>
      rw [cost_cons,cost_cons] at hc
      cases b <;> cases c
      · simp only [falseT, ↓reduceIte] at hc
        have he : cost w = cost v := by omega
        have hh := ih v he
        simpa only [T_cons, falseT, ↓reduceIte, List.replicate_one,
          val_cons, Bool.toNat_false, zero_mul, zero_add, val_append,
          List.length_singleton, pow_one, show V [false] = 0 from rfl,
          Nat.add_zero, rank_cons, he, Nat.add_lt_add_iff_right,
          Nat.mul_lt_mul_right (by decide : 0 < (2:ℕ))] using hh
      · exact iff_of_true (T_cross w v (by simpa using hc)) (rank_cross w v (by simpa using hc))
      · have ht := T_cross v w (by simpa using hc.symm)
        have hr := rank_cross v w (by simpa using hc.symm)
        exact iff_of_false (not_lt_of_gt ht) (not_lt_of_gt hr)
      · simp only [↓reduceIte] at hc
        have he : cost w = cost v := by omega
        have hh := ih v he
        simpa only [T_cons, ↓reduceIte, rep0, List.append_nil,
          val_cons, toT, one_mul, T_len, he,
          Nat.add_lt_add_iff_left, rank_cons, Nat.add_lt_add_iff_right] using hh

lemma order_by_cost (w v : WordB) (hc : cost w < cost v) :
    V (T (true::w)) < V (T (true::v)) ∧ rank w < rank v := by
  have hl := val_lt (T (true::w))
  have ht : T (true::v) = true::T v := by simp [T_cons]
  have he : (T (true::w)).length = cost w+2 := by simp [T_len,cost_cons]
  rw [he] at hl
  have hp := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show cost w+2 ≤ cost v+1 by omega)
  have hrw := (rank_bounds w).2
  have hrv := (rank_bounds v).1
  have hf := Nat.fib_mono (show cost w+3 ≤ cost v+2 by omega)
  refine ⟨?_, by omega⟩
  rw [ht,val_cons,T_len]
  simp only [toT,one_mul]
  omega

lemma order_iff (w v : WordB) :
    V (T (true::w)) < V (T (true::v)) ↔ rank w < rank v := by
  rcases lt_trichotomy (cost w) (cost v) with hc | hc | hc
  · exact iff_of_true (order_by_cost w v hc).1 (order_by_cost w v hc).2
  · simpa only [T_cons, ↓reduceIte, rep0,List.append_nil,
      val_cons,toT,one_mul,T_len,hc,Nat.add_lt_add_iff_left]
      using order_same_cost w v hc
  · exact iff_of_false (not_lt_of_gt (order_by_cost v w hc).1)
      (not_lt_of_gt (order_by_cost v w hc).2)

def rankNat (n : ℕ) : ℕ := match bs n with | [] => 0 | _::w => rank w
def atRank (n : ℕ) : WordB := Function.invFun rank n
def g (n : ℕ) : ℕ := if n=0 then 1 else V (T (true::atRank n))

lemma atRank_eq (n : ℕ) (hn : 0 < n) : rank (atRank n) = n :=
  Function.invFun_eq (rank_surjective n hn)

lemma atRank_rank (w : WordB) : atRank (rank w) = w :=
  lInv rank_injective w

lemma T_gt_one (w : WordB) : 1 < V (T (true::w)) := by
  rw [val_T, val_cons]
  simp only [toT,one_mul]
  have hp : 0 < 2^w.length := by positivity
  have hq : 0 < 2^((true::w).count false) := by positivity
  nlinarith

lemma g_maps (n : ℕ) : bal (g n) := by
  by_cases hn : n=0
  · subst n
    exact ⟨[],Or.inl rfl,rfl⟩
  · exact ⟨true::atRank n,Or.inr rfl,by simp [g,hn]⟩

lemma g_strictMono : StrictMono g := by
  intro n m hnm
  by_cases hn : n=0
  · subst n
    simpa [g,show m ≠ 0 by omega] using T_gt_one (atRank m)
  · have hm : m ≠ 0 := by omega
    simp only [g,hn,hm,if_false]
    apply (order_iff _ _).mpr
    rw [atRank_eq n (by omega),atRank_eq m (by omega)]
    exact hnm

lemma g_surjective {n : ℕ} (hn : bal n) : ∃ k, g k = n := by
  obtain ⟨w,hc,he⟩ := hn
  rcases hc with rfl | hc
  · exact ⟨0,he⟩
  · cases w with
    | nil => simp at hc
    | cons b w =>
      simp only [List.head?_cons,Option.some.injEq] at hc
      subst b
      refine ⟨rank w,?_⟩
      simp only [g,ne_of_gt (rank_pos w),if_false,atRank_rank]
      exact he

lemma balanced_infinite : (Set.ofPred bal).Infinite :=
  Set.infinite_of_injective_forall_mem g_strictMono.injective g_maps

lemma g_nth (n : ℕ) : g n = Nat.nth bal n := by
  have hs : ∀m:ℕ, m ∈ {n:ℕ | ∀hf : (Set.ofPred bal).Finite, n < hf.toFinset.card} :=
    λ m hf ↦ absurd hf balanced_infinite
  apply Nat.eq_nth_of_strictMonoOn_of_mapsTo_of_surjOn g _ _ _ (hs n)
  · intro x hx
    obtain ⟨k,hk⟩ := g_surjective hx
    exact ⟨k,hs k,hk⟩
  · intro k _
    exact g_maps k
  · intro a _ b _ hab
    exact g_strictMono hab

lemma strip_encoded (n k : ℕ) : strip ((2*n+1)*2^k-1) = n := by
  induction k with
  | zero => rw [strip]; simp
  | succ k ih =>
    have hp : 1 ≤ (2*n+1)*2^k := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have he : (2*n+1)*2^(k+1)-1 = 2*((2*n+1)*2^k-1)+1 := by
      have : (2*n+1)*2^(k+1) = 2*((2*n+1)*2^k) := by ring
      omega
    rw [he,strip,dif_neg (by omega)]
    rw [show (2*((2*n+1)*2^k-1)+1)/2 = (2*n+1)*2^k-1 by omega,ih]

lemma strip_T (w : WordB) : strip (V (T w)-1) = V w := by
  rw [val_T,strip_encoded]

lemma sourceA_zero : src 0 = 0 := by
  unfold src
  rw [← g_nth]
  change strip (1-1) = 0
  rw [strip]
  rfl

lemma sourceA_pos (n : ℕ) (hn : 0 < n) : src n = V (true::atRank n) := by
  unfold src
  rw [← g_nth]
  simp only [g,ne_of_gt hn,if_false]
  exact strip_T _

lemma sourceA_rankNat (n : ℕ) : src (rankNat n) = n := by
  have hc := bits_canon n
  have hv := val_bits n
  cases he : bs n with
  | nil =>
    have hn : n=0 := by rw [he] at hv; exact hv.symm
    subst n
    simpa [rankNat,bs] using sourceA_zero
  | cons b w =>
    have hb : b=true := by
      rw [he] at hc
      rcases hc with hc | hc
      · contradiction
      · simpa using hc
    subst b
    simp only [rankNat,he]
    rw [sourceA_pos _ (rank_pos w),atRank_rank]
    simpa only [he] using hv

lemma rankNat_sourceA (n : ℕ) : rankNat (src n) = n := by
  by_cases hn : n=0
  · subst n; rw [sourceA_zero]; simp [rankNat,bs]
  · rw [sourceA_pos n (by omega)]
    unfold rankNat
    rw [bits_val _ (Or.inr rfl)]
    exact atRank_eq n (by omega)

lemma sourceA_injective : Inj src :=
  Function.LeftInverse.injective rankNat_sourceA

lemma inverseA_eq (n : ℕ) : inverseA n = rankNat n := by
  have he := lInv sourceA_injective (rankNat n)
  rw [sourceA_rankNat] at he
  exact he

end StolarskyRank

namespace StolarskyBlock

lemma near_bounds (n : ℕ) :
    (N n : ℝ) ≤ φ*n+1/2 ∧ φ*n+1/2 < N n+1 := by
  exact ⟨Nat.floor_le (by positivity [phi_bounds.1]), ltFloor _⟩

lemma far_bounds (n : ℕ) (hn : 0 < n) :
    (F n : ℝ) ≤ (φ+1)*n-φ/2 ∧ (φ+1)*n-φ/2 < F n+1 := by
  have hp := phi_bounds
  have hn' : (1:ℝ) ≤ n := mod_cast hn
  exact ⟨Nat.floor_le (by nlinarith), ltFloor _⟩

lemma near_injective : Inj N := by
  suffices StrictMono N from this.injective
  intro n m hnm
  have h : (n:ℝ)+1 ≤ m := mod_cast hnm
  have : (N n : ℝ) < N m := by
    nlinarith [phi_bounds.1, (near_bounds n).1, (near_bounds m).2]
  exact_mod_cast this

lemma far_injective {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (he : F n = F m) : n = m := by
  have hp := phi_bounds
  obtain ⟨hn1,hn2⟩ := far_bounds n hn
  obtain ⟨hm1,hm2⟩ := far_bounds m hm
  rw [he] at hn1 hn2
  rcases lt_trichotomy n m with h|h|h
  · have : (n:ℝ)+1 ≤ m := mod_cast h
    nlinarith
  · exact h
  · have : (m:ℝ)+1 ≤ n := mod_cast h
    nlinarith

lemma far_ne_near {n m : ℕ} (hn : 0 < n) (hm : 0 < m) : F n ≠ N m := by
  intro he
  let k := N m
  let a : ℝ := φ*m+1/2-k
  let b : ℝ := (φ+1)*n-φ/2-k
  have hp := phi_bounds
  obtain ⟨ha0,ha1⟩ : 0 ≤ a ∧ a < 1 := by
    dsimp [a,k]
    constructor <;> linarith [(near_bounds m).1,(near_bounds m).2]
  obtain ⟨hb0,hb1⟩ : 0 ≤ b ∧ b < 1 := by
    have h := far_bounds n hn
    rw [he] at h
    dsimp [b,k]
    constructor <;> linarith [h.1,h.2]
  have hid : (φ-1)*a+(2-φ)*b = (m:ℝ)+n-k := by
    have hs1 := congrArg (λ z : ℝ => z*(n:ℝ)) phi_sq
    have hs2 := congrArg (λ z : ℝ => z*(m:ℝ)) phi_sq
    dsimp [a,b]
    nlinarith [phi_sq]
  have hlo : (k:ℝ) ≤ m+n := by
    have h1 := mul_nonneg (show 0 ≤ φ-1 by linarith) ha0
    have h2 := mul_nonneg (show 0 ≤ 2-φ by linarith) hb0
    linarith
  have hhi : (m:ℝ)+n < k+1 := by
    have h1 := mul_pos (show 0 < φ-1 by linarith) (show 0 < 1-a by linarith)
    have h2 := mul_pos (show 0 < 2-φ by linarith) (show 0 < 1-b by linarith)
    linarith
  have heq : m+n = k := by
    have hl : k ≤ m+n := mod_cast hlo
    have hh : m+n < k+1 := mod_cast hhi
    omega
  have heq' : (m:ℝ)+n = k := mod_cast heq
  have ha : a = 0 := by
    have hb := mul_nonneg (show 0 ≤ 2-φ by linarith) hb0
    nlinarith
  have hi : Irrational (φ*m+1/2) := by
    simpa [φ] using
      (Real.goldenRatio_irrational.mul_natCast (show m ≠ 0 by omega)).add_ratCast (q := 1/2)
  apply hi.ne_nat k
  dsimp [a] at ha
  linarith

lemma near_ge (n : ℕ) (hn : 0 < n) : n+1 ≤ N n := by
  have hp := phi_bounds
  have hn' : (1:ℝ) ≤ n := mod_cast hn
  have hh := (near_bounds n).2
  have he : (n:ℝ) < N n := by nlinarith
  exact_mod_cast he

lemma far_ge (n : ℕ) (hn : 0 < n) : n ≤ F n := by
  have hp := phi_bounds
  have hn' : (1:ℝ) ≤ n := mod_cast hn
  have hh := (far_bounds n hn).2
  have he : (n:ℝ) < F n+1 := by nlinarith
  have : n < F n+1 := mod_cast he
  omega

lemma sEval_ge (w : WordB) (n : ℕ) (hn : 0 < n) : n ≤ ev w n := by
  induction w generalizing n with
  | nil => rfl
  | cons b w ih =>
    have hh : n ≤ ss b n := by
      cases b
      · exact far_ge n hn
      · exact le_trans (by omega) (near_ge n hn)
    rw [sEval_cons]
    exact hh.trans (ih _ (by omega))

end StolarskyBlock

namespace StolarskyMain

open StolarskyBlock StolarskyRank

lemma bits_append (n : ℕ) (b : Bool) (h : 0 < n ∨ b=true) :
    bs (2*n+b.toNat) = bs n ++ [b] := by
  have hv : V (bs n++[b]) = 2*n+b.toNat := by
    rw [val_append,val_bits]
    have hb : V [b] = b.toNat := by cases b <;> rfl
    rw [hb]
    simp
    omega
  rw [← hv]
  apply bits_val
  have hc := bits_canon n
  rcases hc with he | he
  · have hn : n=0 := by have hh := val_bits n; rw [he] at hh; exact hh.symm
    have hb : b=true := by rcases h with h | h; omega; exact h
    simp [he,hb,Canon]
  · right
    cases hh : bs n with
    | nil => simp [hh] at he
    | cons a w => simpa [hh] using he

lemma decode_zero : dec 0 = 1 := by simp [dec,bs,ev]

lemma decode_ge_two (n : ℕ) (hn : 0 < n) : 2 ≤ dec n := by
  have hc := bits_canon n
  rcases hc with he | he
  · have hh := val_bits n
    rw [he] at hh
    have : n=0 := hh.symm
    omega
  · cases hh : bs n with
    | nil => simp [hh] at he
    | cons b w =>
      have hb : b=true := by simpa [hh] using he
      subst b
      simp only [dec,hh,sEval_cons,ss,↓reduceIte,near_one]
      exact sEval_ge w 2 (by decide)

lemma decode_pos (n : ℕ) : 0 < dec n := by
  by_cases hn : n=0
  · subst n; rw [decode_zero]; decide
  · have := decode_ge_two n (by omega); omega

lemma decode_append (n : ℕ) (b : Bool) (h : 0 < n ∨ b=true) :
    dec (2*n+b.toNat) = ss b (dec n) := by
  simp [dec,bits_append n b h,ev,foldApp]

lemma decode_injective : Inj dec := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro m he
    by_cases hn : n=0
    · subst n
      rw [decode_zero] at he
      by_contra hm
      have hh := decode_ge_two m (by omega)
      omega
    by_cases hm : m=0
    · subst m
      rw [decode_zero] at he
      have hh := decode_ge_two n (by omega)
      omega
    have step (k : ℕ) (hk : k ≠ 0) :
        ∃ b : Bool, k = 2*(k/2)+b.toNat ∧ dec k = ss b (dec (k/2)) := by
      let b : Bool := k%2 == 1
      have e : k = 2*(k/2)+b.toNat := by
        rcases Nat.mod_two_eq_zero_or_one k with h|h <;> simp [b,h] <;> omega
      refine ⟨b, e, (congrArg dec e).trans (decode_append _ _ ?_)⟩
      cases hb : b <;> simp [hb] at e ⊢ <;> omega
    obtain ⟨b,hen,hdn⟩ := step n hn
    obtain ⟨c,hem,hdm⟩ := step m hm
    rw [hdn,hdm] at he
    have haux : ∀ b c, ss b (dec (n/2)) = ss c (dec (m/2)) →
        b=c ∧ dec (n/2) = dec (m/2) := by
      intro b c he
      cases b <;> cases c
      · exact ⟨rfl,far_injective (decode_pos _) (decode_pos _) he⟩
      · exact False.elim (far_ne_near (decode_pos _) (decode_pos _) he)
      · exact False.elim (far_ne_near (decode_pos _) (decode_pos _) he.symm)
      · exact ⟨rfl,near_injective he⟩
    have hpair := haux b c he
    have hq := ih (n/2) (by omega) hpair.2
    have hr := congrArg Bool.toNat hpair.1
    omega

lemma moved_canon (n : ℕ) : Canon (mv 0 (bs n)) := by
  have hc := bits_canon n
  rcases hc with he | he
  · left; simp [he,mv]
  · right
    cases hh : bs n with
    | nil => simp [hh] at he
    | cons b w =>
      have hb : b=true := by simpa [hh] using he
      subst b
      simp [mv]

lemma decode_rearrange (n : ℕ) : dec (reord n) = inverseA n+1 := by
  unfold dec reord
  rw [bits_val _ (moved_canon n),inverseA_eq]
  have hc := bits_canon n
  rcases hc with he | he
  · simp [he,mv,ev,rankNat]
  · cases hh : bs n with
    | nil => simp [hh] at he
    | cons b w =>
      have hb : b=true := by simpa [hh] using he
      subst b
      rw [word_identity,rank_pair]
      simp only [rankNat,hh]

lemma complete_solution (n : ℕ) : reord n = st (inverseA n+1) := by
  rw [← decode_rearrange]
  exact (lInv decode_injective (reord n)).symm

lemma decode_surjective_pos (n : ℕ) (hn : 0 < n) : ∃ k, dec k = n := by
  refine ⟨reord (src (n-1)),?_⟩
  rw [decode_rearrange,inverseA_eq,rankNat_sourceA]
  omega

lemma stolarsky_spec (n : ℕ) (hn : 0 < n) : dec (st n) = n :=
  Function.invFun_eq (decode_surjective_pos n hn)

lemma stolarsky_decode (n : ℕ) : st (dec n) = n :=
  lInv decode_injective n

lemma stolarsky_one : st 1 = 0 := by
  rw [← decode_zero,stolarsky_decode]

lemma stolarsky_near (n : ℕ) (hn : 0 < n) :
    st (N n) = 2*st n+1 := by
  have he := decode_append (st n) true (Or.inr rfl)
  rw [stolarsky_spec n hn] at he
  change dec (2*st n+1) = N n at he
  rw [← he,stolarsky_decode]

lemma stolarsky_far (n : ℕ) (hn : 0 < n) :
    st (F n) = 2*st n := by
  by_cases he : st n = 0
  · have hh := stolarsky_spec n hn
    rw [he,decode_zero] at hh
    subst n
    have hf : F 1 = 1 := by
      have hp := phi_bounds
      unfold F
      apply (floorEq (by norm_num; linarith)).mpr
      norm_num
      constructor <;> linarith
    rw [hf,stolarsky_one]
  · have hh := decode_append (st n) false (Or.inl (by omega))
    rw [stolarsky_spec n hn] at hh
    change dec (2*st n+0) = F n at hh
    simp only [Nat.add_zero] at hh
    rw [← hh,stolarsky_decode]

end StolarskyMain

theorem OMA.solution : type_of% @OMA.S_oeis_a367306.main :=
  StolarskyMain.complete_solution
