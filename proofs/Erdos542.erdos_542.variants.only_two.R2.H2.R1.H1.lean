import OMAReductions.R_Erdos542_erdos_542_variants_only_two_R2_H2_R1

-- Step Erdos542.erdos_542.variants.only_two.R2.H2.R1.H1: hypothesis H1 of reduction Erdos542.erdos_542.variants.only_two.R2.H2.R1
-- Credit: @benfavre

/-
Dual-weight proof of Erdos542.erdos_542.variants.only_two.R2.H2.R1.H1 for 12 <= n <= 300.
Partitions A into prime-multiple classes for primes p > sqrt n and sqrt n-smooth elements,
bounding each prime class via small (k <= 11) and dual weights (12 <= k <= 17), and bounding
the smooth part via 51 block dual weight trees verified by kernel reduction.
-/

namespace OMA.P_Erdos542_R2_H2_R1_H1

open Finset
open scoped BigOperators

private def Mnum (k : ℕ) : ℕ :=
  if k = 5 then 31 else if k = 11 then 1175 else 1

private def Mden (k : ℕ) : ℕ :=
  if k = 5 then 30 else if k = 11 then 1155 else 1

private def smallPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17]

private def stripP (p : ℕ) : ℕ → ℕ → ℕ
  | 0, m => m
  | fuel + 1, m => if m % p = 0 then stripP p fuel (m / p) else m

private def isSmoothFast (s m : ℕ) : Bool :=
  let m := stripP 2 9 m
  let m := stripP 3 6 m
  let m := if 5 ≤ s then stripP 5 4 m else m
  let m := if 7 ≤ s then stripP 7 3 m else m
  let m := if 11 ≤ s then stripP 11 3 m else m
  let m := if 13 ≤ s then stripP 13 3 m else m
  let m := if 17 ≤ s then stripP 17 3 m else m
  m == 1

private def isPrime300 (p : ℕ) : Bool :=
  decide (2 ≤ p) && smallPrimes.all (fun d => decide (p = d) || decide (p % d ≠ 0))

private inductive WTree : Type
  | zero : WTree
  | leaf : ℕ → WTree
  | node : WTree → WTree → WTree

private def WTree.get : ℕ → WTree → ℕ → ℕ
  | _, .zero, _ => 0
  | 0, .leaf v, _ => v
  | 0, .node _ _, _ => 0
  | d + 1, .node l r, i =>
    if i % 2 = 0 then WTree.get d l (i / 2) else WTree.get d r (i / 2)
  | _ + 1, .leaf v, _ => v

private def WTree.addAt : ℕ → WTree → ℕ → ℕ → WTree
  | 0, .zero, _, δ => .leaf δ
  | 0, .leaf v, _, δ => .leaf (v + δ)
  | 0, .node l _, _, _ => .node l .zero
  | d + 1, .zero, i, δ =>
    if i % 2 = 0 then .node (WTree.addAt d .zero (i / 2) δ) .zero
    else .node .zero (WTree.addAt d .zero (i / 2) δ)
  | d + 1, .node l r, i, δ =>
    if i % 2 = 0 then .node (WTree.addAt d l (i / 2) δ) r
    else .node l (WTree.addAt d r (i / 2) δ)
  | _ + 1, .leaf v, _, δ => .leaf (v + δ)

private def sumMultsLoop (w : WTree) (a : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | k + 1, acc => sumMultsLoop w a k (acc + w.get 9 ((k + 1) * a))

private def sumWLoop (w : WTree) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | k + 1, acc => sumWLoop w k (acc + w.get 9 (k + 1))

private def dualWAll (k : ℕ) : WTree :=
  (List.range (k - 1)).foldl (fun w idx =>
    let m := k - idx
    let cur := sumMultsLoop w m (k / m) 0
    let need := (10000 + m - 1) / m
    if cur < need then
      let target := if 2 * m ≤ k then 2 * m else m
      w.addAt 9 target (need - cur)
    else w) .zero

private def checkSmallK (k : ℕ) : Bool :=
  let w := dualWAll k
  let wSum := sumWLoop w k 0
  let coverOk := (List.range (k - 1)).all fun idx =>
    let a := 2 + idx
    decide (10000 ≤ a * sumMultsLoop w a (k / a) 0)
  decide (wSum ≤ 10000) && coverOk

private def sqrt300 (n : ℕ) : ℕ :=
  if n < 16 then 3 else if n < 25 then 4 else if n < 36 then 5 else if n < 49 then 6
  else if n < 64 then 7 else if n < 81 then 8 else if n < 100 then 9 else if n < 121 then 10
  else if n < 144 then 11 else if n < 169 then 12 else if n < 196 then 13 else if n < 225 then 14
  else if n < 256 then 15 else if n < 289 then 16 else 17

private lemma sqrt300_bounds :
    (List.range 289).all (fun k =>
      let n := 12 + k
      let s := sqrt300 n
      decide (s * s ≤ n ∧ n < (s + 1) * (s + 1))) = true := by decide +kernel

private lemma sqrt300_eq {n : ℕ} (h12 : 12 ≤ n) (h300 : n ≤ 300) : sqrt300 n = Nat.sqrt n := by
  apply Nat.eq_sqrt.mpr
  have h := sqrt300_bounds
  simp only [List.all_eq_true, decide_eq_true_eq] at h
  have h1 := h (n - 12) (List.mem_range.mpr (by omega))
  rwa [show 12 + (n - 12) = n by omega] at h1

private def dualLoop (L s : ℕ) : ℕ → WTree → WTree
  | 0, w => w
  | rem + 1, w =>
    let m := s + rem + 1
    let w' :=
      if isSmoothFast s m then
        let cur := sumMultsLoop w m (L / m) 0
        let need := (10000 + m - 1) / m
        if cur < need then
          let target := if 2 * m ≤ L then 2 * m else m
          w.addAt 9 target (need - cur)
        else w
      else w
    dualLoop L s rem w'

private def dualBase (L : ℕ) : WTree :=
  let s := sqrt300 L
  dualLoop L s (L - s) .zero

private def primeBound (n : ℕ) : ℕ :=
  let s := sqrt300 n
  (List.range (n - s)).foldl (fun acc idx =>
    let p := s + 1 + idx
    if isPrime300 p then
      let q := n / p
      let num := Mnum q
      let den := Mden q
      acc + (10000 * num + den * p - 1) / (den * p)
    else acc) 0

private def extraSmoothSum (L n s : ℕ) : ℕ :=
  (List.range (n - L)).foldl (fun acc idx =>
    let m := L + 1 + idx
    if isSmoothFast s m then acc + (10000 + m - 1) / m else acc) 0

private def covLoop (w : WTree) (L s : ℕ) : ℕ → Bool
  | 0 => true
  | rem + 1 =>
    let a := s + rem + 1
    let ok := if isSmoothFast s a then
      decide (10000 ≤ a * sumMultsLoop w a (L / a) 0)
    else true
    ok && covLoop w L s rem

private def checkBlock (L R : ℕ) : Bool :=
  let s := sqrt300 L
  let w := dualBase L
  let wSum := sumWLoop w L 0
  let covOk := covLoop w L s (L - s)
  let sumsOk := (List.range (R + 1 - L)).all fun idx =>
    let n := L + idx
    decide (sqrt300 n = s) &&
    decide (primeBound n + wSum + extraSmoothSum L n s ≤ 10000)
  decide (12 ≤ L) && decide (L ≤ R) && covOk && sumsOk

private def blocks1 : List (ℕ × ℕ) :=
  [(12, 15), (16, 17), (18, 23), (24, 24), (25, 28), (29, 29), (30, 35), (36, 40),
   (41, 44), (45, 47), (48, 48), (49, 53), (54, 58), (59, 59), (60, 63), (64, 71),
   (72, 78), (79, 80), (81, 88), (89, 96), (97, 99), (100, 106), (107, 111), (112, 120),
   (121, 127), (128, 134), (135, 143)]

private def blocks2 : List (ℕ × ℕ) :=
  [(144, 150), (151, 159), (160, 164), (165, 168), (169, 178), (179, 181), (182, 191),
   (192, 195), (196, 207), (208, 215), (216, 224), (225, 233), (234, 240)]

private def blocks3 : List (ℕ × ℕ) :=
  [(241, 249), (250, 255), (256, 262), (263, 268), (269, 270), (271, 272), (273, 279),
   (280, 287), (288, 288), (289, 296), (297, 300)]

private lemma checkSmallK_ok : (List.range 6).all (fun i => checkSmallK (12 + i)) = true := by
  decide +kernel

private lemma blocks1_ok : blocks1.all (fun p => checkBlock p.1 p.2) = true := by decide +kernel
private lemma blocks2_ok : blocks2.all (fun p => checkBlock p.1 p.2) = true := by decide +kernel
private lemma blocks3_ok : blocks3.all (fun p => checkBlock p.1 p.2) = true := by decide +kernel

private lemma blocks_cover_all :
    (List.range 289).all (fun i =>
      let n := 12 + i
      (blocks1 ++ blocks2 ++ blocks3).any (fun p => decide (p.1 ≤ n ∧ n ≤ p.2))) = true := by
  decide +kernel

private lemma exists_block {n : ℕ} (h12 : 12 ≤ n) (h300 : n ≤ 300) :
    ∃ L R : ℕ, L ≤ n ∧ n ≤ R ∧ checkBlock L R = true := by
  have hc := blocks_cover_all
  simp only [List.all_eq_true, List.any_eq_true, decide_eq_true_eq] at hc
  have hmem : n - 12 ∈ List.range 289 := List.mem_range.mpr (by omega)
  obtain ⟨⟨L, R⟩, hp_mem, hL, hR⟩ := hc (n - 12) hmem
  rw [show 12 + (n - 12) = n by omega] at hL hR
  refine ⟨L, R, hL, hR, ?_⟩
  simp only [List.mem_append] at hp_mem
  rcases hp_mem with (h1 | h2) | h3
  · exact (List.all_eq_true.mp blocks1_ok) (L, R) h1
  · exact (List.all_eq_true.mp blocks2_ok) (L, R) h2
  · exact (List.all_eq_true.mp blocks3_ok) (L, R) h3

private lemma sumMultsLoop_eq (w : WTree) (a : ℕ) :
    ∀ k acc : ℕ, sumMultsLoop w a k acc = acc + ∑ i ∈ Finset.Icc 1 k, w.get 9 (i * a) := by
  intro k
  induction k with
  | zero => intro acc; simp [sumMultsLoop]
  | succ k ih =>
    intro acc
    unfold sumMultsLoop
    rw [ih, Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1)]
    omega

private lemma sumWLoop_eq (w : WTree) :
    ∀ k acc : ℕ, sumWLoop w k acc = acc + ∑ m ∈ Finset.Icc 1 k, w.get 9 m := by
  intro k
  induction k with
  | zero => intro acc; simp [sumWLoop]
  | succ k ih =>
    intro acc
    unfold sumWLoop
    rw [ih, Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1)]
    omega

private lemma covLoop_sound (w : WTree) (L s : ℕ) :
    ∀ rem : ℕ, covLoop w L s rem = true →
      ∀ a : ℕ, s < a → a ≤ s + rem → isSmoothFast s a = true →
        10000 ≤ a * sumMultsLoop w a (L / a) 0 := by
  intro rem
  induction rem with
  | zero => intro _ a h1 h2; omega
  | succ rem ih =>
    intro h a h1 h2 hsm
    unfold covLoop at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨hcur, hrest⟩ := h
    by_cases heq : a = s + rem + 1
    · subst heq
      simp only [hsm, ↓reduceIte, decide_eq_true_eq] at hcur
      exact hcur
    · exact ih hrest a h1 (by omega) hsm

private lemma foldl_add_eq_sum_range (f : ℕ → ℕ) (m : ℕ) :
    ∀ acc : ℕ, (List.range m).foldl (fun a i => a + f i) acc = acc + ∑ i ∈ Finset.range m, f i := by
  induction m with
  | zero => intro acc; simp
  | succ m ih =>
    intro acc
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      ih, Finset.sum_range_succ, add_assoc]

private lemma primeBound_eq {n : ℕ} (h12 : 12 ≤ n) (h300 : n ≤ 300) :
    primeBound n = ∑ p ∈ (Finset.Ioc (Nat.sqrt n) n).filter (fun p => isPrime300 p = true),
      (10000 * Mnum (n / p) + Mden (n / p) * p - 1) / (Mden (n / p) * p) := by
  unfold primeBound
  rw [sqrt300_eq h12 h300]
  set s := Nat.sqrt n
  have h1 :
      (List.range (n - s)).foldl (fun acc idx =>
        let p := s + 1 + idx
        if isPrime300 p then
          let q := n / p
          let num := Mnum q
          let den := Mden q
          acc + (10000 * num + den * p - 1) / (den * p)
        else acc) 0 =
      (List.range (n - s)).foldl (fun acc idx =>
        acc + if isPrime300 (s + 1 + idx) = true then
          (10000 * Mnum (n / (s + 1 + idx)) + Mden (n / (s + 1 + idx)) * (s + 1 + idx) - 1) /
            (Mden (n / (s + 1 + idx)) * (s + 1 + idx))
        else 0) 0 := by
    congr 1
    funext acc idx
    by_cases h : isPrime300 (s + 1 + idx) = true <;> simp [h]
  rw [h1, foldl_add_eq_sum_range, zero_add]
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun idx _ => s + 1 + idx) ?_ ?_ ?_ ?_
  · intro idx hidx
    simp only [Finset.mem_filter, Finset.mem_range] at hidx
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, hidx.2⟩
  · intro i _ j _ h; omega
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hp
    refine ⟨p - (s + 1), Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩, by omega⟩
    rw [show s + 1 + (p - (s + 1)) = p by omega]
    exact hp.2
  · intro idx _; rfl

private lemma extraSmoothSum_eq {L n s : ℕ} (hLn : L ≤ n) :
    extraSmoothSum L n s =
      ∑ m ∈ Finset.Ioc L n, if isSmoothFast s m = true then (10000 + m - 1) / m else 0 := by
  unfold extraSmoothSum
  have h1 :
      (List.range (n - L)).foldl (fun acc idx =>
        let m := L + 1 + idx
        if isSmoothFast s m then acc + (10000 + m - 1) / m else acc) 0 =
      (List.range (n - L)).foldl (fun acc idx =>
        acc + if isSmoothFast s (L + 1 + idx) = true then
          (10000 + (L + 1 + idx) - 1) / (L + 1 + idx) else 0) 0 := by
    congr 1
    funext acc idx
    by_cases h : isSmoothFast s (L + 1 + idx) = true <;> simp [h]
  rw [h1, foldl_add_eq_sum_range, zero_add]
  refine Finset.sum_bij (fun idx _ => L + 1 + idx) ?_ ?_ ?_ ?_
  · intro idx hidx
    simp only [Finset.mem_range] at hidx
    exact Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
  · intro i _ j _ h; omega
  · intro m hm
    simp only [Finset.mem_Ioc] at hm
    exact ⟨m - (L + 1), Finset.mem_range.mpr (by omega), by omega⟩
  · intro idx _; rfl

private lemma weighted_sum_le_of_lcmFree {n S : ℕ} (_hS : 0 < S) (w : ℕ → ℕ)
    {A' : Finset ℕ}
    (hmem : ∀ a ∈ A', 0 < a ∧ a ≤ n)
    (hlcm : ∀ a ∈ A', ∀ b ∈ A', a ≠ b → n < Nat.lcm a b)
    (hcov : ∀ a ∈ A', S ≤ a * ∑ k ∈ Finset.Icc 1 (n / a), w (k * a)) :
    (S : ℝ) * ∑ a ∈ A', (1 : ℝ) / a ≤ (∑ m ∈ Finset.Icc 1 n, w m : ℕ) := by
  let M : ℕ → Finset ℕ := fun a => (Finset.Icc 1 (n / a)).image (fun k => k * a)
  have hdisj : (A' : Set ℕ).PairwiseDisjoint M := by
    intro a ha b hb hab
    rw [Function.onFun, Finset.disjoint_left]
    intro m hma hmb
    obtain ⟨ka, hka, rfl⟩ := Finset.mem_image.mp hma
    obtain ⟨kb, hkb, heq⟩ := Finset.mem_image.mp hmb
    have hka' := Finset.mem_Icc.mp hka
    have hkb' := Finset.mem_Icc.mp hkb
    have hda : a ∣ ka * a := dvd_mul_left a ka
    have hdb : b ∣ ka * a := heq ▸ dvd_mul_left b kb
    have hdlcm : Nat.lcm a b ∣ ka * a := Nat.lcm_dvd hda hdb
    have hpos : 0 < ka * a := Nat.mul_pos (by omega) (hmem a ha).1
    have hle1 : Nat.lcm a b ≤ ka * a := Nat.le_of_dvd hpos hdlcm
    have hle2 : ka * a ≤ n :=
      (Nat.mul_le_mul_right a hka'.2).trans (Nat.div_mul_le_self n a)
    have hlt := hlcm a ha b hb hab
    omega
  have hsub : A'.biUnion M ⊆ Finset.Icc 1 n := by
    intro m hm
    obtain ⟨a, ha, hma⟩ := Finset.mem_biUnion.mp hm
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hma
    have hk' := Finset.mem_Icc.mp hk
    have ha' := hmem a ha
    exact Finset.mem_Icc.mpr ⟨Nat.mul_pos (by omega) ha'.1,
      (Nat.mul_le_mul_right a hk'.2).trans (Nat.div_mul_le_self n a)⟩
  have hstep : ∀ a ∈ A', (S : ℝ) * ((1 : ℝ) / a) ≤ ((∑ m ∈ M a, w m : ℕ) : ℝ) := by
    intro a ha
    have ha_pos : (0 : ℝ) < a := by exact_mod_cast (hmem a ha).1
    have hinj : Set.InjOn (fun k => k * a) (Finset.Icc 1 (n / a) : Set ℕ) := by
      intro x _ y _ hxy
      exact Nat.eq_of_mul_eq_mul_right (hmem a ha).1 hxy
    have hsumM : ∑ m ∈ M a, w m = ∑ k ∈ Finset.Icc 1 (n / a), w (k * a) :=
      Finset.sum_image hinj
    rw [hsumM]
    have hnat : (S : ℝ) ≤ (a : ℝ) * ((∑ k ∈ Finset.Icc 1 (n / a), w (k * a) : ℕ) : ℝ) := by
      exact_mod_cast hcov a ha
    rw [mul_one_div, div_le_iff₀ ha_pos, mul_comm]
    exact hnat
  calc
    (S : ℝ) * ∑ a ∈ A', (1 : ℝ) / a
        = ∑ a ∈ A', (S : ℝ) * ((1 : ℝ) / a) := Finset.mul_sum _ _ _
    _ ≤ ∑ a ∈ A', ((∑ m ∈ M a, w m : ℕ) : ℝ) := Finset.sum_le_sum hstep
    _ = ((∑ a ∈ A', ∑ m ∈ M a, w m : ℕ) : ℝ) := by push_cast; rfl
    _ = ((∑ m ∈ A'.biUnion M, w m : ℕ) : ℝ) := by
        rw [Finset.sum_biUnion hdisj]
    _ ≤ ((∑ m ∈ Finset.Icc 1 n, w m : ℕ) : ℝ) := by
        exact_mod_cast Finset.sum_le_sum_of_subset hsub

private lemma sum_inv_le_M {k : ℕ} (hk1 : 1 ≤ k) (hk17 : k ≤ 17)
    {B : Finset ℕ} (hB : Erdos542.IsLcmFree k B) :
    ∑ b ∈ B, (1 : ℝ) / b ≤ (Mnum k : ℝ) / (Mden k : ℝ) := by
  by_cases hk11 : k ≤ 11
  · by_cases hgt : 1 < ∑ b ∈ B, (1 : ℝ) / b
    · rcases OMA.R_Erdos542_erdos_542_variants_only_two_R2.small hk11 hB hgt with rfl | rfl
      · have h5 : 5 ≤ k := (Finset.mem_Icc.mp (hB.1 (by decide : 5 ∈ ({2, 3, 5} : Finset ℕ)))).2
        have hlt6 : k < Nat.lcm 2 3 :=
          hB.2 (by decide : 2 ∈ ({2, 3, 5} : Finset ℕ)) (by decide : 3 ∈ ({2, 3, 5} : Finset ℕ)) (by decide)
        have hk5 : k = 5 := by
          have : Nat.lcm 2 3 = 6 := by decide
          omega
        subst hk5
        norm_num [Mnum, Mden]
      · have h11 : 11 ≤ k :=
          (Finset.mem_Icc.mp (hB.1 (by decide : 11 ∈ ({3, 4, 5, 7, 11} : Finset ℕ)))).2
        have hk11' : k = 11 := by omega
        subst hk11'
        norm_num [Mnum, Mden]
    · push Not at hgt
      have hM : (1 : ℝ) ≤ (Mnum k : ℝ) / (Mden k : ℝ) := by
        unfold Mnum Mden
        split_ifs <;> norm_num
      exact hgt.trans hM
  · have hM1 : (Mnum k : ℝ) / (Mden k : ℝ) = 1 := by
      unfold Mnum Mden
      have h5 : k ≠ 5 := by omega
      have h11 : k ≠ 11 := by omega
      simp [h5, h11]
    rw [hM1]
    by_cases h1B : 1 ∈ B
    · have hBeq : B = {1} := by
        ext b
        simp only [Finset.mem_singleton]
        refine ⟨fun hb => ?_, fun h => h ▸ h1B⟩
        by_contra hne
        have hlt := hB.2 h1B hb (Ne.symm hne)
        have hle := (Finset.mem_Icc.mp (hB.1 hb)).2
        dsimp only at hlt
        rw [Nat.lcm_one_left] at hlt
        omega
      rw [hBeq]; norm_num
    · have hck : checkSmallK k = true := by
        have h := checkSmallK_ok
        simp only [List.all_eq_true] at h
        have hmem : k - 12 ∈ List.range 6 := List.mem_range.mpr (by omega)
        have hk' := h (k - 12) hmem
        rwa [show 12 + (k - 12) = k by omega] at hk'
      simp only [checkSmallK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hck
      obtain ⟨hsumW, hcovAll⟩ := hck
      have hwt := weighted_sum_le_of_lcmFree (n := k) (S := 10000) (by decide)
        (fun m => (dualWAll k).get 9 m) (A' := B)
        (fun b hb => Finset.mem_Icc.mp (hB.1 hb))
        (fun a ha b hb hab => hB.2 ha hb hab)
        (fun a ha => by
          have ha' := Finset.mem_Icc.mp (hB.1 ha)
          have ha2 : 2 ≤ a := by
            have : a ≠ 1 := fun h => h1B (h ▸ ha)
            omega
          have hmem : a - 2 ∈ List.range (k - 1) := List.mem_range.mpr (by omega)
          have h := hcovAll (a - 2) hmem
          rw [show 2 + (a - 2) = a by omega] at h
          rw [sumMultsLoop_eq, zero_add] at h
          exact h)
      have hsumW' : (∑ m ∈ Finset.Icc 1 k, (dualWAll k).get 9 m : ℕ) ≤ 10000 := by
        rw [sumWLoop_eq, zero_add] at hsumW
        exact hsumW
      have hle : (10000 : ℝ) * ∑ b ∈ B, (1 : ℝ) / b ≤ 10000 :=
        hwt.trans (by exact_mod_cast hsumW')
      linarith

private lemma stripP_dvd (p fuel m : ℕ) : stripP p fuel m ∣ m := by
  induction fuel generalizing m with
  | zero => exact dvd_refl m
  | succ fuel ih =>
    unfold stripP
    split_ifs with h
    · exact (ih (m / p)).trans (Nat.div_dvd_of_dvd (Nat.dvd_of_mod_eq_zero h))
    · exact dvd_refl m

private lemma stripP_pos {p fuel m : ℕ} (hp : 2 ≤ p) (hm : 0 < m) : 0 < stripP p fuel m := by
  induction fuel generalizing m with
  | zero => exact hm
  | succ fuel ih =>
    unfold stripP
    split_ifs with h
    · have hpm : p ≤ m := Nat.le_of_dvd hm (Nat.dvd_of_mod_eq_zero h)
      exact ih (Nat.div_pos hpm (by omega))
    · exact hm

private lemma not_dvd_stripP_pow {p fuel m : ℕ} (hp : 2 ≤ p) (hm0 : 0 < m) (hm : m < p ^ fuel) :
    ¬ p ∣ stripP p fuel m := by
  induction fuel generalizing m with
  | zero => simp at hm; omega
  | succ fuel ih =>
    unfold stripP
    split_ifs with h
    · have hpm : p ≤ m := Nat.le_of_dvd hm0 (Nat.dvd_of_mod_eq_zero h)
      have hlt : m / p < p ^ fuel := by
        rw [Nat.div_lt_iff_lt_mul (by omega : 0 < p)]
        simpa [pow_succ, mul_comm] using hm
      exact ih (Nat.div_pos hpm (by omega)) hlt
    · intro hd
      exact h (Nat.mod_eq_zero_of_dvd hd)

private lemma prime_mem_smallPrimes {q : ℕ} (hq : q.Prime) (hle : q ≤ 17) : q ∈ smallPrimes := by
  have h2 := hq.two_le
  interval_cases q
  all_goals first | (exact absurd hq (by decide)) | (simp [smallPrimes])

private lemma isSmoothFast_of_no_large_prime {n m : ℕ} (hn : n ≤ 300) (hm0 : 0 < m) (hmn : m ≤ n)
    (hno : ∀ p : ℕ, p.Prime → Nat.sqrt n < p → ¬ p ∣ m) :
    isSmoothFast (Nat.sqrt n) m = true := by
  set s := Nat.sqrt n
  have hs17 : s ≤ 17 := by
    have : Nat.sqrt 300 = 17 := (Nat.eq_sqrt.mpr (by omega : 17 * 17 ≤ 300 ∧ 300 < (17 + 1) * (17 + 1))).symm
    exact (Nat.sqrt_le_sqrt hn).trans_eq this
  have hstep : ∀ (p fuel x : ℕ), 2 ≤ p → 0 < x → x ≤ 300 → 300 < p ^ fuel →
      let y := stripP p fuel x
      0 < y ∧ y ∣ x ∧ y ≤ 300 ∧ ¬ p ∣ y := by
    intro p fuel x hp hx0 hx300 hpow
    have hd := stripP_dvd p fuel x
    have hpos := stripP_pos (fuel := fuel) hp hx0
    exact ⟨hpos, hd, (Nat.le_of_dvd hx0 hd).trans hx300,
      not_dvd_stripP_pow hp hx0 (lt_of_le_of_lt hx300 hpow)⟩
  unfold isSmoothFast
  set m2 := stripP 2 9 m
  obtain ⟨h2pos, h2dvd, h2le, h2nd⟩ := hstep 2 9 m (by decide) hm0 (by omega) (by decide)
  set m3 := stripP 3 6 m2
  obtain ⟨h3pos, h3dvd, h3le, h3nd⟩ := hstep 3 6 m2 (by decide) h2pos h2le (by decide)
  set m5 := if 5 ≤ s then stripP 5 4 m3 else m3
  have h5 : 0 < m5 ∧ m5 ∣ m3 ∧ m5 ≤ 300 ∧ (5 ≤ s → ¬ 5 ∣ m5) := by
    by_cases hs5 : 5 ≤ s
    · simp only [m5, if_pos hs5]
      obtain ⟨a, b, c, d⟩ := hstep 5 4 m3 (by decide) h3pos h3le (by decide)
      exact ⟨a, b, c, fun _ => d⟩
    · simp only [m5, if_neg hs5]
      exact ⟨h3pos, dvd_refl _, h3le, fun h => absurd h hs5⟩
  set m7 := if 7 ≤ s then stripP 7 3 m5 else m5
  have h7 : 0 < m7 ∧ m7 ∣ m5 ∧ m7 ≤ 300 ∧ (7 ≤ s → ¬ 7 ∣ m7) := by
    by_cases hs7 : 7 ≤ s
    · simp only [m7, if_pos hs7]
      obtain ⟨a, b, c, d⟩ := hstep 7 3 m5 (by decide) h5.1 h5.2.2.1 (by decide)
      exact ⟨a, b, c, fun _ => d⟩
    · simp only [m7, if_neg hs7]
      exact ⟨h5.1, dvd_refl _, h5.2.2.1, fun h => absurd h hs7⟩
  set m11 := if 11 ≤ s then stripP 11 3 m7 else m7
  have h11 : 0 < m11 ∧ m11 ∣ m7 ∧ m11 ≤ 300 ∧ (11 ≤ s → ¬ 11 ∣ m11) := by
    by_cases hs11 : 11 ≤ s
    · simp only [m11, if_pos hs11]
      obtain ⟨a, b, c, d⟩ := hstep 11 3 m7 (by decide) h7.1 h7.2.2.1 (by decide)
      exact ⟨a, b, c, fun _ => d⟩
    · simp only [m11, if_neg hs11]
      exact ⟨h7.1, dvd_refl _, h7.2.2.1, fun h => absurd h hs11⟩
  set m13 := if 13 ≤ s then stripP 13 3 m11 else m11
  have h13 : 0 < m13 ∧ m13 ∣ m11 ∧ m13 ≤ 300 ∧ (13 ≤ s → ¬ 13 ∣ m13) := by
    by_cases hs13 : 13 ≤ s
    · simp only [m13, if_pos hs13]
      obtain ⟨a, b, c, d⟩ := hstep 13 3 m11 (by decide) h11.1 h11.2.2.1 (by decide)
      exact ⟨a, b, c, fun _ => d⟩
    · simp only [m13, if_neg hs13]
      exact ⟨h11.1, dvd_refl _, h11.2.2.1, fun h => absurd h hs13⟩
  set m17 := if 17 ≤ s then stripP 17 3 m13 else m13
  have h17 : 0 < m17 ∧ m17 ∣ m13 ∧ (17 ≤ s → ¬ 17 ∣ m17) := by
    by_cases hs17' : 17 ≤ s
    · simp only [m17, if_pos hs17']
      obtain ⟨a, b, _, d⟩ := hstep 17 3 m13 (by decide) h13.1 h13.2.2.1 (by decide)
      exact ⟨a, b, fun _ => d⟩
    · simp only [m17, if_neg hs17']
      exact ⟨h13.1, dvd_refl _, fun h => absurd h hs17'⟩
  suffices hm1 : m17 = 1 by
    change (m17 == 1) = true
    simp [hm1]
  by_contra hne
  have hq_pr : m17.minFac.Prime := Nat.minFac_prime hne
  have hq_dvd : m17.minFac ∣ m17 := Nat.minFac_dvd m17
  have h17_13 : m17 ∣ m13 := h17.2.1
  have h17_11 : m17 ∣ m11 := h17_13.trans h13.2.1
  have h17_7 : m17 ∣ m7 := h17_11.trans h11.2.1
  have h17_5 : m17 ∣ m5 := h17_7.trans h7.2.1
  have h17_3 : m17 ∣ m3 := h17_5.trans h5.2.1
  have h17_2 : m17 ∣ m2 := h17_3.trans h3dvd
  have h17_m : m17 ∣ m := h17_2.trans h2dvd
  have hq_le_s : m17.minFac ≤ s := by
    by_contra hgt
    push Not at hgt
    exact hno m17.minFac hq_pr hgt (hq_dvd.trans h17_m)
  have hq_mem := prime_mem_smallPrimes hq_pr (by omega)
  simp only [smallPrimes, List.mem_cons, List.not_mem_nil, or_false] at hq_mem
  rcases hq_mem with hq | hq | hq | hq | hq | hq | hq
  · rw [hq] at hq_dvd; exact h2nd (hq_dvd.trans h17_2)
  · rw [hq] at hq_dvd; exact h3nd (hq_dvd.trans h17_3)
  · rw [hq] at hq_dvd hq_le_s; exact h5.2.2.2 hq_le_s (hq_dvd.trans h17_5)
  · rw [hq] at hq_dvd hq_le_s; exact h7.2.2.2 hq_le_s (hq_dvd.trans h17_7)
  · rw [hq] at hq_dvd hq_le_s; exact h11.2.2.2 hq_le_s (hq_dvd.trans h17_11)
  · rw [hq] at hq_dvd hq_le_s; exact h13.2.2.2 hq_le_s (hq_dvd.trans h17_13)
  · rw [hq] at hq_dvd hq_le_s; exact h17.2.2 hq_le_s hq_dvd

private lemma isPrime300_of_prime {p : ℕ} (hp : p.Prime) : isPrime300 p = true := by
  unfold isPrime300
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true]
  refine ⟨hp.two_le, fun d hd => ?_⟩
  have hd_pr : d.Prime := by
    simp only [smallPrimes, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  by_cases hmod : p % d = 0
  · left
    exact ((Nat.prime_dvd_prime_iff_eq hd_pr hp).mp (Nat.dvd_of_mod_eq_zero hmod)).symm
  · right; exact hmod

private lemma sum_inv_div_prime {n p : ℕ} (hp : p.Prime) (hpn : p ≤ n)
    (hs : Nat.sqrt n < p) (hn300 : n ≤ 300)
    {A : Finset ℕ} (hA : Erdos542.IsLcmFree n A) :
    (10000 : ℝ) * ∑ a ∈ A.filter (fun a => p ∣ a), (1 : ℝ) / a ≤
      (((10000 * Mnum (n / p) + Mden (n / p) * p - 1) / (Mden (n / p) * p) : ℕ) : ℝ) := by
  set Ap := A.filter (fun a => p ∣ a)
  set B := Ap.image (fun a => a / p)
  have hB : Erdos542.IsLcmFree (n / p) B := by
    refine ⟨?_, ?_⟩
    · intro b hb
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
      obtain ⟨haA, hpa⟩ := Finset.mem_filter.mp ha
      have ha' := Finset.mem_Icc.mp (hA.1 haA)
      exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd ha'.1 hpa) hp.pos,
        Nat.div_le_div_right ha'.2⟩
    · intro b₁ hb₁ b₂ hb₂ hne
      obtain ⟨a₁, ha₁, rfl⟩ := Finset.mem_image.mp hb₁
      obtain ⟨a₂, ha₂, rfl⟩ := Finset.mem_image.mp hb₂
      obtain ⟨ha₁A, hp₁⟩ := Finset.mem_filter.mp ha₁
      obtain ⟨ha₂A, hp₂⟩ := Finset.mem_filter.mp ha₂
      have ha_ne : a₁ ≠ a₂ := fun h => hne (by rw [h])
      have hlt : n < Nat.lcm a₁ a₂ := hA.2 ha₁A ha₂A ha_ne
      obtain ⟨k₁, hk₁⟩ := hp₁
      obtain ⟨k₂, hk₂⟩ := hp₂
      have hd₁ : a₁ / p = k₁ := by rw [hk₁, Nat.mul_div_cancel_left _ hp.pos]
      have hd₂ : a₂ / p = k₂ := by rw [hk₂, Nat.mul_div_cancel_left _ hp.pos]
      rw [hd₁, hd₂]
      rw [hk₁, hk₂, Nat.lcm_mul_left] at hlt
      rw [Nat.div_lt_iff_lt_mul hp.pos]
      simpa [mul_comm] using hlt
  have hq1 : 1 ≤ n / p := Nat.div_pos hpn hp.pos
  have hq17 : n / p ≤ 17 := by
    have hs17 : Nat.sqrt n ≤ 17 := by
      have : Nat.sqrt 300 = 17 := (Nat.eq_sqrt.mpr (by omega : 17 * 17 ≤ 300 ∧ 300 < (17 + 1) * (17 + 1))).symm
      exact (Nat.sqrt_le_sqrt hn300).trans_eq this
    have hsq : n < (Nat.sqrt n + 1) * (Nat.sqrt n + 1) := Nat.lt_succ_sqrt n
    have hlt : n / p < Nat.sqrt n + 1 := by
      rw [Nat.div_lt_iff_lt_mul hp.pos]
      calc n < (Nat.sqrt n + 1) * (Nat.sqrt n + 1) := hsq
        _ ≤ (Nat.sqrt n + 1) * p := Nat.mul_le_mul_left _ (by omega)
    omega
  have hsumB := sum_inv_le_M hq1 hq17 hB
  have hsumAp : ∑ a ∈ Ap, (1 : ℝ) / a = (1 / (p : ℝ)) * ∑ b ∈ B, (1 : ℝ) / b := by
    rw [Finset.mul_sum]
    have hinj : Set.InjOn (fun a => a / p) (Ap : Set ℕ) := by
      intro x hx y hy hxy
      dsimp only at hxy
      have hpx := (Finset.mem_filter.mp hx).2
      have hpy := (Finset.mem_filter.mp hy).2
      rw [← Nat.mul_div_cancel' hpx, ← Nat.mul_div_cancel' hpy, hxy]
    rw [Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun a ha => ?_
    have hpa := (Finset.mem_filter.mp ha).2
    have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have ha0 : (a : ℝ) ≠ 0 := by
      have := (Finset.mem_Icc.mp (hA.1 (Finset.mem_filter.mp ha).1)).1
      exact_mod_cast (by omega : a ≠ 0)
    have hcast : ((a / p : ℕ) : ℝ) = (a : ℝ) / (p : ℝ) := Nat.cast_div hpa hp0
    rw [hcast]
    field_simp
  rw [hsumAp]
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hden_pos : 0 < Mden (n / p) * p := by
    have : 0 < Mden (n / p) := by unfold Mden; split_ifs <;> decide
    exact Nat.mul_pos this hp.pos
  have h1 : (10000 : ℝ) * ((1 / (p : ℝ)) * ∑ b ∈ B, (1 : ℝ) / b) ≤
      (10000 * Mnum (n / p) : ℝ) / ((Mden (n / p) * p : ℕ) : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hsumB (by positivity : (0 : ℝ) ≤ 10000 * (1 / (p : ℝ)))
    calc (10000 : ℝ) * ((1 / (p : ℝ)) * ∑ b ∈ B, (1 : ℝ) / b)
        = (10000 * (1 / (p : ℝ))) * ∑ b ∈ B, (1 : ℝ) / b := by ring
      _ ≤ (10000 * (1 / (p : ℝ))) * ((Mnum (n / p) : ℝ) / (Mden (n / p) : ℝ)) := hmul
      _ = (10000 * Mnum (n / p) : ℝ) / ((Mden (n / p) * p : ℕ) : ℝ) := by
          push_cast; field_simp
  refine h1.trans ?_
  rw [div_le_iff₀ (by exact_mod_cast hden_pos : (0 : ℝ) < (Mden (n / p) * p : ℕ))]
  have hceil : 10000 * Mnum (n / p) ≤
      ((10000 * Mnum (n / p) + Mden (n / p) * p - 1) / (Mden (n / p) * p)) *
        (Mden (n / p) * p) := by
    have hmod := Nat.div_add_mod (10000 * Mnum (n / p) + Mden (n / p) * p - 1) (Mden (n / p) * p)
    have hlt := Nat.mod_lt (10000 * Mnum (n / p) + Mden (n / p) * p - 1) hden_pos
    rw [mul_comm] at hmod
    omega
  exact_mod_cast hceil

theorem main_solution : OMA.R_Erdos542_erdos_542_variants_only_two_R2_H2_R1.H1 := by
  intro n hn300 A hn12 hA _ hgt _ _ _ _
  set s := Nat.sqrt n
  set P := (Finset.Ioc s n).filter Nat.Prime
  set As := A.filter (fun a => ∀ p ∈ P, ¬ p ∣ a)
  have hPdisj : (P : Set ℕ).PairwiseDisjoint (fun p => A.filter (fun a => p ∣ a)) := by
    intro p₁ hp₁ p₂ hp₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro a ha₁ ha₂
    obtain ⟨haA, hd₁⟩ := Finset.mem_filter.mp ha₁
    obtain ⟨_, hd₂⟩ := Finset.mem_filter.mp ha₂
    obtain ⟨hp₁I, hp₁pr⟩ := Finset.mem_filter.mp hp₁
    obtain ⟨hp₂I, hp₂pr⟩ := Finset.mem_filter.mp hp₂
    have hcop : Nat.Coprime p₁ p₂ := (Nat.coprime_primes hp₁pr hp₂pr).mpr hne
    have hmul_dvd : p₁ * p₂ ∣ a := hcop.mul_dvd_of_dvd_of_dvd hd₁ hd₂
    have ha_pos : 0 < a := (Finset.mem_Icc.mp (hA.1 haA)).1
    have ha_le : a ≤ n := (Finset.mem_Icc.mp (hA.1 haA)).2
    have hle : p₁ * p₂ ≤ n := (Nat.le_of_dvd ha_pos hmul_dvd).trans ha_le
    have hsq : n < (s + 1) * (s + 1) := Nat.lt_succ_sqrt n
    have h1 : s + 1 ≤ p₁ := (Finset.mem_Ioc.mp hp₁I).1
    have h2 : s + 1 ≤ p₂ := (Finset.mem_Ioc.mp hp₂I).1
    have : (s + 1) * (s + 1) ≤ p₁ * p₂ := Nat.mul_le_mul h1 h2
    omega
  have hpart : A = As ∪ P.biUnion (fun p => A.filter (fun a => p ∣ a)) := by
    ext a
    simp only [As, Finset.mem_union, Finset.mem_filter, Finset.mem_biUnion]
    constructor
    · intro ha
      by_cases hex : ∃ p ∈ P, p ∣ a
      · obtain ⟨p, hp, hpa⟩ := hex
        exact Or.inr ⟨p, hp, ha, hpa⟩
      · push Not at hex
        exact Or.inl ⟨ha, hex⟩
    · rintro (⟨ha, _⟩ | ⟨_, _, ha, _⟩) <;> exact ha
  have hdisj_As : Disjoint As (P.biUnion (fun p => A.filter (fun a => p ∣ a))) := by
    rw [Finset.disjoint_left]
    intro a ha₁ ha₂
    obtain ⟨_, hno⟩ := Finset.mem_filter.mp ha₁
    obtain ⟨p, hp, hap⟩ := Finset.mem_biUnion.mp ha₂
    exact hno p hp (Finset.mem_filter.mp hap).2
  have hsum_split :
      ∑ a ∈ A, (1 : ℝ) / a =
        (∑ a ∈ As, (1 : ℝ) / a) +
          ∑ p ∈ P, ∑ a ∈ A.filter (fun a => p ∣ a), (1 : ℝ) / a := by
    conv_lhs => rw [hpart]
    rw [Finset.sum_union hdisj_As, Finset.sum_biUnion hPdisj]
  obtain ⟨L, R, hLn, hnR, hblk⟩ := exists_block hn12 hn300
  dsimp only [checkBlock] at hblk
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hblk
  obtain ⟨⟨⟨hL12, hLR⟩, hcovOk⟩, hsumsOk⟩ := hblk
  have hidx_mem : n - L ∈ List.range (R + 1 - L) := List.mem_range.mpr (by omega)
  have hn_ok := hsumsOk (n - L) hidx_mem
  rw [show L + (n - L) = n by omega] at hn_ok
  obtain ⟨hsEq, htot⟩ := hn_ok
  have hsL : sqrt300 L = s := by
    rw [← hsEq, sqrt300_eq hn12 hn300]
  have hs_le_L : s ≤ L := by
    have := Nat.sqrt_le L
    have hsqL : sqrt300 L = Nat.sqrt L := sqrt300_eq hL12 (by omega)
    rw [hsL] at hsqL
    nlinarith
  let wBlk : ℕ → ℕ := fun m =>
    if m ≤ L then (dualBase L).get 9 m
    else if isSmoothFast s m = true then (10000 + m - 1) / m else 0
  have hsmooth_bound :
      (10000 : ℝ) * ∑ a ∈ As, (1 : ℝ) / a ≤
        ((sumWLoop (dualBase L) L 0 + extraSmoothSum L n s : ℕ) : ℝ) := by
    have hwt := weighted_sum_le_of_lcmFree (n := n) (S := 10000) (by decide) wBlk (A' := As)
      (fun a ha => Finset.mem_Icc.mp (hA.1 (Finset.mem_filter.mp ha).1))
      (fun a ha b hb hab => hA.2 (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1 hab)
      (fun a ha => by
        obtain ⟨haA, hnoP⟩ := Finset.mem_filter.mp ha
        have ha' := Finset.mem_Icc.mp (hA.1 haA)
        have ha_gt_s : s < a := by
          have hlt := hgt a haA
          have hle := Nat.sqrt_le n
          nlinarith
        have hsm : isSmoothFast s a = true := by
          apply isSmoothFast_of_no_large_prime hn300 ha'.1 ha'.2
          intro p hp hps hd
          have hple : p ≤ n := (Nat.le_of_dvd ha'.1 hd).trans ha'.2
          exact hnoP p (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hps, hple⟩, hp⟩) hd
        by_cases haL : a ≤ L
        · have hc := covLoop_sound (dualBase L) L (sqrt300 L) (L - sqrt300 L) hcovOk a
            (by omega) (by omega) (by rwa [hsL])
          rw [sumMultsLoop_eq, zero_add] at hc
          refine hc.trans (Nat.mul_le_mul_left a ?_)
          have hsub : Finset.Icc 1 (L / a) ⊆ Finset.Icc 1 (n / a) :=
            Finset.Icc_subset_Icc_right (Nat.div_le_div_right hLn)
          calc
            ∑ k ∈ Finset.Icc 1 (L / a), (dualBase L).get 9 (k * a)
                = ∑ k ∈ Finset.Icc 1 (L / a), wBlk (k * a) := by
                  refine Finset.sum_congr rfl fun k hk => ?_
                  have hk' := Finset.mem_Icc.mp hk
                  have hka : k * a ≤ L :=
                    (Nat.mul_le_mul_right a hk'.2).trans (Nat.div_mul_le_self L a)
                  simp only [wBlk, if_pos hka]
            _ ≤ ∑ k ∈ Finset.Icc 1 (n / a), wBlk (k * a) :=
                  Finset.sum_le_sum_of_subset hsub
        · have h1mem : 1 ∈ Finset.Icc 1 (n / a) :=
            Finset.mem_Icc.mpr ⟨le_rfl, Nat.div_pos ha'.2 ha'.1⟩
          have hle1 : wBlk (1 * a) ≤ ∑ k ∈ Finset.Icc 1 (n / a), wBlk (k * a) :=
            Finset.single_le_sum (f := fun k => wBlk (k * a)) (fun _ _ => Nat.zero_le _) h1mem
          have hw1 : wBlk (1 * a) = (10000 + a - 1) / a := by
            simp only [one_mul, wBlk, if_neg haL, if_pos hsm]
          rw [hw1] at hle1
          have hceil : 10000 ≤ a * ((10000 + a - 1) / a) := by
            have hmod := Nat.div_add_mod (10000 + a - 1) a
            have hlt := Nat.mod_lt (10000 + a - 1) ha'.1
            omega
          exact hceil.trans (Nat.mul_le_mul_left a hle1))
    have hsplitW :
        ∑ m ∈ Finset.Icc 1 n, wBlk m = sumWLoop (dualBase L) L 0 + extraSmoothSum L n s := by
      have hIcc : Finset.Icc 1 n = Finset.Icc 1 L ∪ Finset.Ioc L n := by
        ext m; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]; omega
      have hdisjW : Disjoint (Finset.Icc 1 L) (Finset.Ioc L n) := by
        rw [Finset.disjoint_left]; intro m h1 h2
        simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
      rw [hIcc, Finset.sum_union hdisjW, sumWLoop_eq, zero_add, extraSmoothSum_eq hLn]
      congr 1
      · refine Finset.sum_congr rfl fun m hm => ?_
        have hm' := Finset.mem_Icc.mp hm
        simp only [wBlk, if_pos hm'.2]
      · refine Finset.sum_congr rfl fun m hm => ?_
        have hm' := Finset.mem_Ioc.mp hm
        simp only [wBlk, if_neg (by omega : ¬ m ≤ L)]
    rw [hsplitW] at hwt
    exact hwt
  have hprime_bound :
      (10000 : ℝ) * ∑ p ∈ P, ∑ a ∈ A.filter (fun a => p ∣ a), (1 : ℝ) / a ≤
        (primeBound n : ℝ) := by
    rw [Finset.mul_sum, primeBound_eq hn12 hn300]
    have hPsub : P ⊆ (Finset.Ioc s n).filter (fun p => isPrime300 p = true) := by
      intro p hp
      obtain ⟨hpI, hppr⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨hpI, isPrime300_of_prime hppr⟩
    calc
      ∑ p ∈ P, (10000 : ℝ) * ∑ a ∈ A.filter (fun a => p ∣ a), (1 : ℝ) / a
          ≤ ∑ p ∈ P, (((10000 * Mnum (n / p) + Mden (n / p) * p - 1) / (Mden (n / p) * p) : ℕ) : ℝ) := by
            refine Finset.sum_le_sum fun p hp => ?_
            obtain ⟨hpI, hppr⟩ := Finset.mem_filter.mp hp
            have hpI' := Finset.mem_Ioc.mp hpI
            exact sum_inv_div_prime hppr hpI'.2 hpI'.1 hn300 hA
      _ ≤ ∑ p ∈ (Finset.Ioc s n).filter (fun p => isPrime300 p = true),
            (((10000 * Mnum (n / p) + Mden (n / p) * p - 1) / (Mden (n / p) * p) : ℕ) : ℝ) := by
            exact Finset.sum_le_sum_of_subset_of_nonneg hPsub (fun _ _ _ => Nat.cast_nonneg _)
      _ = ((∑ p ∈ (Finset.Ioc s n).filter (fun p => isPrime300 p = true),
            (10000 * Mnum (n / p) + Mden (n / p) * p - 1) / (Mden (n / p) * p) : ℕ) : ℝ) := by
            push_cast; rfl
  have hcomb : (10000 : ℝ) * ∑ a ∈ A, (1 : ℝ) / a ≤ 10000 := by
    rw [hsum_split, mul_add]
    have htotR : (primeBound n : ℝ) + ((sumWLoop (dualBase L) L 0 + extraSmoothSum L n s : ℕ) : ℝ) ≤ 10000 := by
      push_cast
      rw [hsL] at htot
      have htot' : (primeBound n : ℝ) + (sumWLoop (dualBase L) L 0 : ℝ) +
          (extraSmoothSum L n s : ℝ) ≤ 10000 := by
        exact_mod_cast htot
      linarith
    linarith
  linarith

end OMA.P_Erdos542_R2_H2_R1_H1

theorem OMA.solution : OMA.R_Erdos542_erdos_542_variants_only_two_R2_H2_R1.H1 :=
  OMA.P_Erdos542_R2_H2_R1_H1.main_solution
