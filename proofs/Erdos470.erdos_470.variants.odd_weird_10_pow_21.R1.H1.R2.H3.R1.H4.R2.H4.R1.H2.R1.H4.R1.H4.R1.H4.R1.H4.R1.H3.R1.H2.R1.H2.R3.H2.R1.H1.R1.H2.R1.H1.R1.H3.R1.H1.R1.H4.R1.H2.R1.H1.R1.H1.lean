import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R3_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1
import Mathlib.NumberTheory.Divisors
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic

/-!
# Odd Weird Numbers < 10^21: 27·7^e7·19·23·31·43 Implication (Cutoff 103 → Cutoff 45)

Formalizes `Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H2.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H2.R3.H2.R1.H1.R1.H2.R1.H1.R1.H3.R1.H1.R1.H4.R1.H2.R1.H1.R1.H1` (`H1`):
```
closes [(3,3,true),(7,1,true),(19,1,false),(23,1,false),(31,1,false),(43,1,false)] 103 3 (10^21) →
closes [(3,3,true),(7,1,false),(19,1,false),(23,1,false),(31,1,false),(43,1,false)] 45 3 (10^21)
```

## Proof Outline
1. **`e7 ≥ 3`:** The proper divisor `d = 27·7³·19·23·31·43 = 5,392,709,253` already satisfies
   `σ(d) = 10,813,440,000 > 10,785,418,506 = 2·d`, contradicting `∀ d ∈ n.properDivisors, d.Deficient`.
2. **`e7 = 2`:** Lifting `82,593 = 27·7·19·23` `GoodCov` (`U = 70,988`, gaps `≤ 18`) by `7` via the
   `[27, 33]` residue window of `11,799 = 27·19·23` and remaining prime powers forces `Δ ∈ {2, 6, 14, 18}`;
   meanwhile `19 ∣ 57 = σ(7²)` and `19 ∣ n` force `19 ∣ Δ`, impossible.
3. **`e7 = 1` and `103 ≤ q1`:** Delegated directly to the premise.
4. **`e7 = 1` and `47 ≤ q1 ≤ 101`:** `GoodCov` + `4 ∣ σ(27)` + `Odd n` force `Δ ∈ {2, 6, 14, 18}`,
   `{19, 23, 31, 43, 21, 27} ∤ σ(n)`, and 3 balanced `decide +kernel` shards (`5,942` total `checkQ3` calls)
   refute all `28` odd candidates `q1 ∈ [47, 101]`.

## Attribution
* Erdős problem #470 on odd weird numbers.
* Wenjie Fang, *Odd weird numbers up to 10^21*, arXiv:2207.12906 (2022).
* Defining OMA reduction `R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R3_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1`.
* Prior accepted `@bdolan02` siblings: same-parent `H2` (`82,593` `GoodCov`, cutoff `103`) and variable-`7` cutoff-`45` (`104,139`).
-/

open scoped BigOperators

namespace Erdos470Cutoff45_103H1

private def LIMIT : ℕ := 10 ^ 21

/- ### Part 1: Pure-`ℕ` `sigmaPE`, multiplicative divisor sum, and pseudoperfect helpers -/

private def sigmaPE (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => sigmaPE p e + p ^ (e + 1)

private lemma sigmaPE_pos (p e : ℕ) : 0 < sigmaPE p e := by
  induction e with
  | zero => simp [sigmaPE]
  | succ k ih => simp only [sigmaPE]; omega

private lemma base_le_pow {p e : ℕ} (hp : 1 ≤ p) (he : 1 ≤ e) : p ≤ p ^ e := by
  calc p = p ^ 1 := (pow_one p).symm
    _ ≤ p ^ e := Nat.pow_le_pow_right hp he

private lemma sigmaPE_eq_sum (p e : ℕ) :
    sigmaPE p e = ∑ i ∈ Finset.range (e + 1), p ^ i := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih => rw [sigmaPE, Finset.sum_range_succ, ih]

private lemma sum_divisors_prime_pow_eq_sigmaPE {p : ℕ} (hp : p.Prime) (e : ℕ) :
    ∑ d ∈ (p ^ e).divisors, d = sigmaPE p e := by
  rw [Nat.sum_divisors_prime_pow hp, sigmaPE_eq_sum]

private lemma add_one_mul_pow_le_sigmaPE {p e : ℕ} (he : 1 ≤ e) :
    (p + 1) * p ^ (e - 1) ≤ sigmaPE p e := by
  cases e with
  | zero => omega
  | succ k =>
    cases k with
    | zero => simp [sigmaPE, add_comm]
    | succ m =>
      have h1 : sigmaPE p (m + 2) = sigmaPE p m + p ^ (m + 1) + p ^ (m + 2) := by
        simp only [sigmaPE]
      have h2 : (p + 1) * p ^ (m + 1) = p ^ (m + 1) + p ^ (m + 2) := by
        rw [pow_succ']; ring
      have h3 : 0 < sigmaPE p m := sigmaPE_pos p m
      change (p + 1) * p ^ (m + 1) ≤ sigmaPE p (m + 2)
      omega

private lemma sigmaPE_mul_pred_lt {p : ℕ} (hp : 1 < p) (e : ℕ) :
    sigmaPE p e * (p - 1) < p ^ (e + 1) := by
  have h : sigmaPE p e * (p - 1) + 1 = p ^ (e + 1) := by
    induction e with
    | zero => simp [sigmaPE]; omega
    | succ k ih =>
      rw [sigmaPE, add_mul]
      have h1 : p ^ (k + 1) * (p - 1) + p ^ (k + 1) = p ^ (k + 2) := by
        rw [← mul_add_one, Nat.sub_add_cancel (by omega : 1 ≤ p), ← pow_succ]
      have h2 : k + 1 + 1 = k + 2 := by omega
      rw [h2]; omega
  omega

private lemma sigmaPE_ratio_lt_of_ge {p c : ℕ} (hc : 1 < c) (hcp : c ≤ p) (a : ℕ) :
    sigmaPE p a * (c - 1) < c * p ^ a := by
  have hp1 : 1 < p := lt_of_lt_of_le hc hcp
  have h1 : sigmaPE p a * (p - 1) < p * p ^ a := by
    simpa [pow_succ'] using sigmaPE_mul_pred_lt hp1 a
  have h2 : sigmaPE p a * (p - 1) * (c - 1) < p * p ^ a * (c - 1) :=
    Nat.mul_lt_mul_of_pos_right h1 (by omega)
  have h3 : p * (c - 1) ≤ c * (p - 1) := by
    have hpc : p * (c - 1) + p = p * c := by
      rw [← mul_add_one, Nat.sub_add_cancel (by omega : 1 ≤ c)]
    have hcp' : c * (p - 1) + c = c * p := by
      rw [← mul_add_one, Nat.sub_add_cancel (by omega : 1 ≤ p)]
    have hcomm : p * c = c * p := mul_comm p c
    omega
  have h4 : p * p ^ a * (c - 1) ≤ c * p ^ a * (p - 1) := by
    calc p * p ^ a * (c - 1) = p ^ a * (p * (c - 1)) := by ring
      _ ≤ p ^ a * (c * (p - 1)) := Nat.mul_le_mul_left _ h3
      _ = c * p ^ a * (p - 1) := by ring
  have h5 : sigmaPE p a * (c - 1) * (p - 1) < c * p ^ a * (p - 1) := by
    have heq : sigmaPE p a * (c - 1) * (p - 1) = sigmaPE p a * (p - 1) * (c - 1) := by ring
    rw [heq]; exact lt_of_lt_of_le h2 h4
  exact Nat.lt_of_mul_lt_mul_right h5

private lemma sum_divisors_mul_coprime {a b : ℕ} (h : Nat.Coprime a b) :
    ∑ d ∈ (a * b).divisors, d = (∑ d ∈ a.divisors, d) * (∑ d ∈ b.divisors, d) := by
  have h1 : (ArithmeticFunction.sigma 1) (a * b) =
      (ArithmeticFunction.sigma 1) a * (ArithmeticFunction.sigma 1) b :=
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h
  simpa [ArithmeticFunction.sigma_apply] using h1

private lemma pseudoperfect_of_sub_eq {n : ℕ} (hn : 0 < n)
    (hab : 2 * n < ∑ d ∈ n.divisors, d)
    {T : Finset ℕ} (hT : T ⊆ n.properDivisors)
    (hsum : ∑ d ∈ T, d = (∑ d ∈ n.divisors, d) - 2 * n) :
    n.Pseudoperfect := by
  refine ⟨hn, n.properDivisors \ T, Finset.sdiff_subset, ?_⟩
  have hprop : ∑ d ∈ n.properDivisors, d + n = ∑ d ∈ n.divisors, d :=
    (Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)).symm
  have hsdiff : ∑ d ∈ n.properDivisors \ T, d + ∑ d ∈ T, d = ∑ d ∈ n.properDivisors, d :=
    Finset.sum_sdiff hT
  omega

private lemma subset_properDivisors_of_sum_lt {n : ℕ} {S : Finset ℕ}
    (hS : S ⊆ n.divisors) (hsum : ∑ d ∈ S, d < n) :
    S ⊆ n.properDivisors := by
  intro d hd
  have hmem := Nat.mem_divisors.mp (hS hd)
  rw [Nat.mem_properDivisors]
  refine ⟨hmem.1, ?_⟩
  have hle : d ≤ ∑ x ∈ S, x := Finset.single_le_sum (f := fun x => x) (fun _ _ => Nat.zero_le _) hd
  omega

private lemma coprime_of_prime_gt {p m : ℕ} (hp : p.Prime) (hnd : ¬ p ∣ m) :
    Nat.Coprime m p :=
  (hp.coprime_iff_not_dvd.mpr hnd).symm

/- ### Part 2: `GoodCov` over `[0, U] \ {2, 5, 6, 14, 15, 18}` from `82593 = 27 * 7 * 19 * 23` and lifting -/

private def HasSum (D : Finset ℕ) (s : ℕ) : Prop :=
  ∃ S ⊆ D, ∑ d ∈ S, d = s

private def isGap (s : ℕ) : Bool :=
  s == 2 || s == 5 || s == 6 || s == 14 || s == 15 || s == 18

private lemma isGap_false_of_ge19 {s : ℕ} (hs : 19 ≤ s) : isGap s = false := by
  simp only [isGap, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
  omega

private def GoodCov (D : Finset ℕ) (U : ℕ) : Prop :=
  ∀ s ≤ U, isGap s = false → HasSum D s

private def canMake : List ℕ → ℕ → Bool
  | [], t => t == 0
  | d :: ds, t => if d ≤ t then canMake ds (t - d) || canMake ds t else canMake ds t

private lemma canMake_sound {l : List ℕ} {t : ℕ} (hnd : l.Nodup) (h : canMake l t = true) :
    HasSum l.toFinset t := by
  induction l generalizing t with
  | nil =>
    simp only [canMake, beq_iff_eq] at h
    exact ⟨∅, Finset.empty_subset _, by simp [h]⟩
  | cons d ds ih =>
    rw [List.nodup_cons] at hnd
    rcases hnd with ⟨hd_not, hds_nd⟩
    unfold canMake at h
    split_ifs at h with hle
    · simp only [Bool.or_eq_true] at h
      rcases h with h1 | h2
      · rcases ih hds_nd h1 with ⟨S, hSsub, hSsum⟩
        have hd_notS : d ∉ S := fun hm => hd_not (List.mem_toFinset.mp (hSsub hm))
        refine ⟨insert d S, ?_, ?_⟩
        · rw [List.toFinset_cons]; exact Finset.insert_subset_insert d hSsub
        · rw [Finset.sum_insert hd_notS, hSsum]; omega
      · rcases ih hds_nd h2 with ⟨S, hSsub, hSsum⟩
        exact ⟨S, by rw [List.toFinset_cons]; exact Finset.Subset.trans hSsub (Finset.subset_insert d _), hSsum⟩
    · rcases ih hds_nd h with ⟨S, hSsub, hSsum⟩
      exact ⟨S, by rw [List.toFinset_cons]; exact Finset.Subset.trans hSsub (Finset.subset_insert d _), hSsum⟩

private def seed8List : List ℕ := [1, 3, 7, 9, 19, 21, 23, 27]
private def extra23List : List ℕ :=
  [57, 63, 69, 133, 161, 171, 189, 207, 399, 437, 483, 513, 621,
   1197, 1311, 1449, 3059, 3591, 3933, 4347, 9177, 11799, 27531]

private lemma seed8_goodCov : GoodCov seed8List.toFinset 91 := by
  have hchk : (List.range 92).all (fun s => isGap s || canMake seed8List s) = true := by
    decide +kernel
  have hnd : seed8List.Nodup := by decide
  intro s hs hgap
  have hmem : s ∈ List.range 92 := List.mem_range.mpr (by omega)
  have h1 := List.all_eq_true.mp hchk s hmem
  rw [Bool.or_eq_true, hgap] at h1
  rcases h1 with hfalse | hmk
  · cases hfalse
  · exact canMake_sound hnd hmk

private lemma goodCov_insert {D : Finset ℕ} {U d : ℕ}
    (hcov : GoodCov D U) (hd_not : d ∉ D) (hd_le : d ≤ U - 18) :
    GoodCov (insert d D) (U + d) := by
  intro s hs hgap
  by_cases hsU : s ≤ U
  · rcases hcov s hsU hgap with ⟨S, hSsub, hSsum⟩
    exact ⟨S, Finset.Subset.trans hSsub (Finset.subset_insert d D), hSsum⟩
  · rcases hcov (s - d) (by omega) (isGap_false_of_ge19 (by omega)) with ⟨S, hSsub, hSsum⟩
    have hd_notS : d ∉ S := fun hm => hd_not (hSsub hm)
    refine ⟨insert d S, Finset.insert_subset_insert d hSsub, ?_⟩
    rw [Finset.sum_insert hd_notS, hSsum]; omega

private def checkInsertChain : ℕ → List ℕ → Bool
  | _, [] => true
  | u, d :: ds => decide (d ≤ u - 18) && checkInsertChain (u + d) ds

private lemma goodCov_chain {D : Finset ℕ} {U : ℕ} {ds : List ℕ}
    (hcov : GoodCov D U) (hnd : ds.Nodup)
    (hdisj : ∀ d ∈ ds, d ∉ D) (hchk : checkInsertChain U ds = true) :
    GoodCov (D ∪ ds.toFinset) (U + ds.sum) := by
  induction ds generalizing D U with
  | nil => simpa using hcov
  | cons d rest ih =>
    rw [List.nodup_cons] at hnd
    rcases hnd with ⟨hd_not_rest, hrest_nd⟩
    simp only [checkInsertChain, Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨hd_le, hrest_chk⟩
    have hd_not_D : d ∉ D := hdisj d List.mem_cons_self
    have hcov1 : GoodCov (insert d D) (U + d) := goodCov_insert hcov hd_not_D hd_le
    have hdisj1 : ∀ x ∈ rest, x ∉ insert d D := by
      intro x hx hmem
      rcases Finset.mem_insert.mp hmem with rfl | hxD
      · exact hd_not_rest hx
      · exact hdisj x (List.mem_cons_of_mem _ hx) hxD
    have hih := ih hcov1 hrest_nd hdisj1 hrest_chk
    have hunion : insert d D ∪ rest.toFinset = D ∪ (d :: rest).toFinset := by
      ext x; simp
    rw [hunion] at hih
    simpa [List.sum_cons, Nat.add_assoc] using hih

private lemma base82593_goodCov : GoodCov (82593 : ℕ).divisors 70988 := by
  have hchk : checkInsertChain 91 extra23List = true := by decide
  have hnd : extra23List.Nodup := by decide
  have hdisj : ∀ d ∈ extra23List, d ∉ seed8List.toFinset := by decide
  have hsum : 91 + extra23List.sum = 70988 := by decide
  have hcov := goodCov_chain seed8_goodCov hnd hdisj hchk
  rw [hsum] at hcov
  have hsub : seed8List.toFinset ∪ extra23List.toFinset ⊆ (82593 : ℕ).divisors := by
    have hall : (seed8List ++ extra23List).all (fun d => decide (82593 % d = 0 ∧ d ≠ 0)) = true := by
      decide
    intro d hd
    have hmem : d ∈ seed8List ++ extra23List := by
      rw [Finset.mem_union, List.mem_toFinset, List.mem_toFinset] at hd
      exact List.mem_append.mpr hd
    have h1 := List.all_eq_true.mp hall d hmem
    simp only [decide_eq_true_eq] at h1
    exact Nat.mem_divisors.mpr ⟨Nat.dvd_of_mod_eq_zero h1.1, by norm_num⟩
  intro s hs hgap
  rcases hcov s hs hgap with ⟨S, hSsub, hSsum⟩
  exact ⟨S, Finset.Subset.trans hSsub hsub, hSsum⟩

private def win19List : List ℕ := [1, 3, 7, 9, 21, 23, 27]
private def win23List : List ℕ := [1, 3, 7, 9, 19, 21, 27]

private lemma win19_cop : ∀ t, 19 ≤ t → t < 19 + 19 → HasSum (4347 : ℕ).divisors t := by
  have hchk : (List.range 19).all (fun k => canMake win19List (19 + k)) = true := by decide +kernel
  have hnd : win19List.Nodup := by decide
  have hsub : win19List.toFinset ⊆ (4347 : ℕ).divisors := by
    have hall : win19List.all (fun d => decide (4347 % d = 0 ∧ d ≠ 0)) = true := by decide
    intro d hd
    have h1 := List.all_eq_true.mp hall d (List.mem_toFinset.mp hd)
    simp only [decide_eq_true_eq] at h1
    exact Nat.mem_divisors.mpr ⟨Nat.dvd_of_mod_eq_zero h1.1, by norm_num⟩
  intro t ht1 ht2
  have hmem : t - 19 ∈ List.range 19 := List.mem_range.mpr (by omega)
  have hmk : canMake win19List t = true := by
    have h1 := List.all_eq_true.mp hchk (t - 19) hmem
    simpa [Nat.add_sub_cancel' ht1] using h1
  rcases canMake_sound hnd hmk with ⟨S, hSsub, hSsum⟩
  exact ⟨S, Finset.Subset.trans hSsub hsub, hSsum⟩

private lemma win23_cop : ∀ t, 19 ≤ t → t < 19 + 23 → HasSum (3591 : ℕ).divisors t := by
  have hchk : (List.range 23).all (fun k => canMake win23List (19 + k)) = true := by decide +kernel
  have hnd : win23List.Nodup := by decide
  have hsub : win23List.toFinset ⊆ (3591 : ℕ).divisors := by
    have hall : win23List.all (fun d => decide (3591 % d = 0 ∧ d ≠ 0)) = true := by decide
    intro d hd
    have h1 := List.all_eq_true.mp hall d (List.mem_toFinset.mp hd)
    simp only [decide_eq_true_eq] at h1
    exact Nat.mem_divisors.mpr ⟨Nat.dvd_of_mod_eq_zero h1.1, by norm_num⟩
  intro t ht1 ht2
  have hmem : t - 19 ∈ List.range 23 := List.mem_range.mpr (by omega)
  have hmk : canMake win23List t = true := by
    have h1 := List.all_eq_true.mp hchk (t - 19) hmem
    simpa [Nat.add_sub_cancel' ht1] using h1
  rcases canMake_sound hnd hmk with ⟨S, hSsub, hSsum⟩
  exact ⟨S, Finset.Subset.trans hSsub hsub, hSsum⟩

private lemma hasSum_disjoint_union {D1 D2 : Finset ℕ} {a b : ℕ}
    (hdisj : Disjoint D1 D2) (h1 : HasSum D1 a) (h2 : HasSum D2 b) :
    HasSum (D1 ∪ D2) (a + b) := by
  rcases h1 with ⟨S1, hS1, hs1⟩
  rcases h2 with ⟨S2, hS2, hs2⟩
  refine ⟨S1 ∪ S2, Finset.union_subset_union hS1 hS2, ?_⟩
  rw [Finset.sum_union (Disjoint.mono hS1 hS2 hdisj), hs1, hs2]

private lemma hasSum_image_mul {D : Finset ℕ} {p a : ℕ} (hp : 0 < p) (h : HasSum D a) :
    HasSum (D.image (p * ·)) (p * a) := by
  rcases h with ⟨S, hS, hs⟩
  refine ⟨S.image (p * ·), Finset.image_subset_image hS, ?_⟩
  rw [Finset.sum_image (fun x _ y _ hxy => mul_left_cancel₀ hp.ne' hxy), ← Finset.mul_sum, hs]

private lemma goodCov_mul_div_prime_pow {m m_cop U p W : ℕ}
    (hm : 0 < m) (hp : p.Prime)
    (hsub : m_cop ∣ m) (hnd : ¬ p ∣ m_cop)
    (hcov : GoodCov m.divisors U)
    (hwin : ∀ t, W ≤ t → t < W + p → HasSum m_cop.divisors t)
    (hstep : W + 19 * p ≤ U)
    (k : ℕ) :
    GoodCov (m * p ^ k).divisors (U * p ^ k) := by
  have hppos : 0 < p := hp.pos
  induction k with
  | zero => simpa using hcov
  | succ k ih =>
    set M := m * p ^ k
    set Uk := U * p ^ k
    have hMpos : 0 < M := Nat.mul_pos hm (Nat.pow_pos hppos)
    have hUge : U ≤ Uk := Nat.le_mul_of_pos_right U (Nat.pow_pos hppos)
    have hsubM : m_cop ∣ M := dvd_trans hsub ⟨p ^ k, rfl⟩
    have hmul_eq : m * p ^ (k + 1) = M * p := by dsimp only [M]; rw [pow_succ]; ring
    have hUk_eq : U * p ^ (k + 1) = Uk * p := by dsimp only [Uk]; rw [pow_succ]; ring
    rw [hmul_eq, hUk_eq]
    intro s hs hgap
    by_cases hsUk : s ≤ Uk
    · rcases ih s hsUk hgap with ⟨S, hSsub, hSsum⟩
      refine ⟨S, Finset.Subset.trans hSsub ?_, hSsum⟩
      intro d hd
      have hdm := Nat.mem_divisors.mp hd
      exact Nat.mem_divisors.mpr ⟨dvd_trans hdm.1 ⟨p, rfl⟩, (Nat.mul_pos hMpos hppos).ne'⟩
    · have hs_ge_W : W ≤ s := by omega
      set q := (s - W) / p
      set r0 := (s - W) % p
      set r := W + r0
      have hr0_lt : r0 < p := Nat.mod_lt (s - W) hppos
      have hdiv : p * q + r0 = s - W := Nat.div_add_mod (s - W) p
      have hs_eq : r + p * q = s := by omega
      have hq_ge : 19 ≤ q := by
        have h1 : 19 * p ≤ s - W := by omega
        by_contra hlt
        have h2 : q + 1 ≤ 19 := by omega
        have h3 : p * q + p ≤ 19 * p := by nlinarith
        omega
      have hq_le : q ≤ Uk := by
        by_contra hgt
        have h1 : Uk + 1 ≤ q := by omega
        have h2 : p * (Uk + 1) ≤ p * q := Nat.mul_le_mul_left p h1
        have h3 : p * Uk + p = p * (Uk + 1) := by ring
        have h4 : Uk * p = p * Uk := mul_comm Uk p
        omega
      have h1 : HasSum m_cop.divisors r := hwin r (by omega) (by omega)
      have h2 : HasSum (M.divisors.image (p * ·)) (p * q) :=
        hasSum_image_mul hppos (ih q hq_le (isGap_false_of_ge19 hq_ge))
      have hdisj : Disjoint m_cop.divisors (M.divisors.image (p * ·)) := by
        rw [Finset.disjoint_left]
        intro d hd1 hd2
        rcases Finset.mem_image.mp hd2 with ⟨x, _, rfl⟩
        have hdm := (Nat.mem_divisors.mp hd1).1
        exact hnd (dvd_trans ⟨x, rfl⟩ hdm)
      have hcomb := hasSum_disjoint_union hdisj h1 h2
      rw [hs_eq] at hcomb
      have hunion_sub : m_cop.divisors ∪ M.divisors.image (p * ·) ⊆ (M * p).divisors := by
        intro d hd
        rcases Finset.mem_union.mp hd with h1' | h2'
        · have hdm := (Nat.mem_divisors.mp h1').1
          exact Nat.mem_divisors.mpr ⟨dvd_trans hdm (dvd_trans hsubM ⟨p, rfl⟩),
            (Nat.mul_pos hMpos hppos).ne'⟩
        · rcases Finset.mem_image.mp h2' with ⟨x, hx, rfl⟩
          have hxm := (Nat.mem_divisors.mp hx).1
          exact Nat.mem_divisors.mpr ⟨by rw [mul_comm M p]; exact Nat.mul_dvd_mul_left p hxm,
            (Nat.mul_pos hMpos hppos).ne'⟩
      rcases hcomb with ⟨S, hSsub, hSsum⟩
      exact ⟨S, Finset.Subset.trans hSsub hunion_sub, hSsum⟩

private lemma goodCov_mul_prime_pow {m U p : ℕ}
    (hm : 0 < m) (hp : p.Prime) (hnd : ¬ p ∣ m)
    (hcov : GoodCov m.divisors U) (hstep : 19 + 19 * p ≤ U) (e : ℕ) :
    GoodCov (m * p ^ e).divisors (U * p ^ e) :=
  goodCov_mul_div_prime_pow hm hp dvd_rfl hnd hcov
    (fun t ht1 ht2 => hcov t (by omega) (isGap_false_of_ge19 ht1)) hstep e


private lemma sigmaPE_one (p : ℕ) : sigmaPE p 1 = p + 1 := by simp [sigmaPE]; ring
private lemma sigmaPE_two (p : ℕ) : sigmaPE p 2 = 1 + p + p * p := by simp [sigmaPE]; ring

private lemma sigmaPE_ge_top_two_add_one {p k : ℕ} :
    p ^ (k + 2) + p ^ (k + 1) + 1 ≤ sigmaPE p (k + 2) := by
  have hpos : 0 < sigmaPE p k := sigmaPE_pos p k
  simp only [sigmaPE]
  rw [show k + 1 + 1 = k + 2 by omega]
  omega

private lemma coprime_pow_right {a p : ℕ} (hp : p.Prime) (hnd : ¬ p ∣ a) (e : ℕ) :
    Nat.Coprime a (p ^ e) :=
  ((hp.coprime_iff_not_dvd.mpr hnd).symm).pow_right e

private lemma sum_divisors_mul_prime_pow {a p : ℕ} (hp : p.Prime) (hnd : ¬ p ∣ a) (e : ℕ) :
    ∑ d ∈ (a * p ^ e).divisors, d = (∑ d ∈ a.divisors, d) * sigmaPE p e := by
  rw [sum_divisors_mul_coprime (coprime_pow_right hp hnd e), sum_divisors_prime_pow_eq_sigmaPE hp]

private lemma not_dvd_prime_pow_of_ne {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (e : ℕ) : ¬ p ∣ q ^ e := by
  intro h
  have hdvd : p ∣ q := hp.dvd_of_dvd_pow h
  exact hne ((hq.eq_one_or_self_of_dvd p hdvd).resolve_left hp.ne_one)

private lemma not_dvd_mul_of_not {p a b : ℕ} (hp : p.Prime) (ha : ¬ p ∣ a) (hb : ¬ p ∣ b) :
    ¬ p ∣ a * b := by
  intro h
  rcases hp.dvd_mul.mp h with h1 | h2
  · exact ha h1
  · exact hb h2

private lemma not_dvd_27 {p : ℕ} (hp : p.Prime) (hlo : 5 ≤ p) : ¬ p ∣ 27 := by
  intro h
  have hdvd : p ∣ 3 ^ 3 := by simpa using h
  have := hp.dvd_of_dvd_pow hdvd
  have := Nat.le_of_dvd (by norm_num) this
  omega

private lemma deficient_to_sum_lt {d : ℕ} (hd : d.Deficient) :
    ∑ x ∈ d.divisors, x < 2 * d := by
  have h1 : ∑ x ∈ d.properDivisors, x < d := hd
  have h2 := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := d)
  omega

private lemma proper_divisor_of_mul_gt1 {a b : ℕ} (ha : 0 < a) (hb : 1 < b) :
    a ∈ (a * b).properDivisors := by
  rw [Nat.mem_properDivisors]
  refine ⟨⟨b, rfl⟩, ?_⟩
  have := Nat.mul_lt_mul_of_pos_left hb ha
  simpa using this

private lemma prime_mod_ne_zero {q d : ℕ} (hq : q.Prime) (hd : 1 < d) (hlt : d < q) :
    q % d ≠ 0 := by
  intro h
  have hdvd : d ∣ q := Nat.dvd_of_mod_eq_zero h
  rcases hq.eq_one_or_self_of_dvd d hdvd with h1 | h2 <;> omega

/- ### Part 3: Window `[27, 33]` for `7`, `e7 ≥ 3` abundance kill, and `Δ ∈ {2, 6, 14, 18}` -/

private def win7List : List ℕ := [1, 3, 9, 19, 23, 27]

private lemma win7_cop : ∀ t, 27 ≤ t → t < 27 + 7 → HasSum (11799 : ℕ).divisors t := by
  have hchk : (List.range 7).all (fun k => canMake win7List (27 + k)) = true := by decide +kernel
  have hnd : win7List.Nodup := by decide
  have hsub : win7List.toFinset ⊆ (11799 : ℕ).divisors := by
    have hall : win7List.all (fun d => decide (11799 % d = 0 ∧ d ≠ 0)) = true := by decide
    intro d hd
    have h1 := List.all_eq_true.mp hall d (List.mem_toFinset.mp hd)
    simp only [decide_eq_true_eq] at h1
    exact Nat.mem_divisors.mpr ⟨Nat.dvd_of_mod_eq_zero h1.1, by norm_num⟩
  intro t ht1 ht2
  have hmem : t - 27 ∈ List.range 7 := List.mem_range.mpr (by omega)
  have hmk : canMake win7List t = true := by
    have h1 := List.all_eq_true.mp hchk (t - 27) hmem
    simpa [Nat.add_sub_cancel' ht1] using h1
  rcases canMake_sound hnd hmk with ⟨S, hSsub, hSsum⟩
  exact ⟨S, Finset.Subset.trans hSsub hsub, hSsum⟩

private lemma contra_e7_ge3
    {e7 e19 e23 e31 e43 e1 e2 e3 q1 q2 q3 : ℕ}
    (he7 : 3 ≤ e7) (he19 : 1 ≤ e19) (he23 : 1 ≤ e23) (he31 : 1 ≤ e31) (he43 : 1 ≤ e43)
    (he1 : 1 ≤ e1) (_he2 : 1 ≤ e2) (_he3 : 1 ≤ e3)
    (hq1p : q1.Prime) (hq2p : q2.Prime) (hq3p : q3.Prime) (hq1_lo : 47 ≤ q1)
    (hdef : ∀ d ∈ (27 * 7 ^ e7 * 19 ^ e19 * 23 ^ e23 * 31 ^ e31 * 43 ^ e43 *
      q1 ^ e1 * q2 ^ e2 * q3 ^ e3).properDivisors, d.Deficient) :
    False := by
  let D0 := 27
  let D1 := D0 * 7 ^ 3
  let D2 := D1 * 19 ^ 1
  let D3 := D2 * 23 ^ 1
  let D4 := D3 * 31 ^ 1
  let D5 := D4 * 43 ^ 1
  have hp7 : Nat.Prime 7 := by norm_num
  have hp19 : Nat.Prime 19 := by norm_num
  have hp23 : Nat.Prime 23 := by norm_num
  have hp31 : Nat.Prime 31 := by norm_num
  have hp43 : Nat.Prime 43 := by norm_num
  have hsig0 : ∑ d ∈ D0.divisors, d = 40 := by decide
  have hsig1 : ∑ d ∈ D1.divisors, d = 40 * sigmaPE 7 3 := by
    rw [sum_divisors_mul_prime_pow hp7 (not_dvd_27 hp7 (by omega)) 3, hsig0]
  have hsig2 : ∑ d ∈ D2.divisors, d = 40 * sigmaPE 7 3 * sigmaPE 19 1 := by
    have hnd : ¬ 19 ∣ D1 := not_dvd_mul_of_not hp19 (not_dvd_27 hp19 (by omega))
      (not_dvd_prime_pow_of_ne hp19 hp7 (by omega) 3)
    rw [sum_divisors_mul_prime_pow hp19 hnd 1, hsig1]
  have hsig3 : ∑ d ∈ D3.divisors, d = 40 * sigmaPE 7 3 * sigmaPE 19 1 * sigmaPE 23 1 := by
    have hnd : ¬ 23 ∣ D2 := not_dvd_mul_of_not hp23
      (not_dvd_mul_of_not hp23 (not_dvd_27 hp23 (by omega)) (not_dvd_prime_pow_of_ne hp23 hp7 (by omega) 3))
      (not_dvd_prime_pow_of_ne hp23 hp19 (by omega) 1)
    rw [sum_divisors_mul_prime_pow hp23 hnd 1, hsig2]
  have hsig4 : ∑ d ∈ D4.divisors, d =
      40 * sigmaPE 7 3 * sigmaPE 19 1 * sigmaPE 23 1 * sigmaPE 31 1 := by
    have hnd : ¬ 31 ∣ D3 := not_dvd_mul_of_not hp31
      (not_dvd_mul_of_not hp31
        (not_dvd_mul_of_not hp31 (not_dvd_27 hp31 (by omega)) (not_dvd_prime_pow_of_ne hp31 hp7 (by omega) 3))
        (not_dvd_prime_pow_of_ne hp31 hp19 (by omega) 1))
      (not_dvd_prime_pow_of_ne hp31 hp23 (by omega) 1)
    rw [sum_divisors_mul_prime_pow hp31 hnd 1, hsig3]
  have hsig5 : ∑ d ∈ D5.divisors, d =
      40 * sigmaPE 7 3 * sigmaPE 19 1 * sigmaPE 23 1 * sigmaPE 31 1 * sigmaPE 43 1 := by
    have hnd : ¬ 43 ∣ D4 := not_dvd_mul_of_not hp43
      (not_dvd_mul_of_not hp43
        (not_dvd_mul_of_not hp43
          (not_dvd_mul_of_not hp43 (not_dvd_27 hp43 (by omega)) (not_dvd_prime_pow_of_ne hp43 hp7 (by omega) 3))
          (not_dvd_prime_pow_of_ne hp43 hp19 (by omega) 1))
        (not_dvd_prime_pow_of_ne hp43 hp23 (by omega) 1))
      (not_dvd_prime_pow_of_ne hp43 hp31 (by omega) 1)
    rw [sum_divisors_mul_prime_pow hp43 hnd 1, hsig4]
  let K := 7 ^ (e7 - 3) * 19 ^ (e19 - 1) * 23 ^ (e23 - 1) * 31 ^ (e31 - 1) * 43 ^ (e43 - 1) *
    q1 ^ e1 * q2 ^ e2 * q3 ^ e3
  have hsplit : 27 * 7 ^ e7 * 19 ^ e19 * 23 ^ e23 * 31 ^ e31 * 43 ^ e43 *
      q1 ^ e1 * q2 ^ e2 * q3 ^ e3 = D5 * K := by
    have h7 : 7 ^ 3 * 7 ^ (e7 - 3) = 7 ^ e7 := by rw [← pow_add, Nat.add_sub_cancel' he7]
    have h19 : 19 ^ 1 * 19 ^ (e19 - 1) = 19 ^ e19 := by rw [← pow_add, Nat.add_sub_cancel' he19]
    have h23 : 23 ^ 1 * 23 ^ (e23 - 1) = 23 ^ e23 := by rw [← pow_add, Nat.add_sub_cancel' he23]
    have h31 : 31 ^ 1 * 31 ^ (e31 - 1) = 31 ^ e31 := by rw [← pow_add, Nat.add_sub_cancel' he31]
    have h43 : 43 ^ 1 * 43 ^ (e43 - 1) = 43 ^ e43 := by rw [← pow_add, Nat.add_sub_cancel' he43]
    dsimp only [D5, D4, D3, D2, D1, D0, K]
    calc 27 * 7 ^ e7 * 19 ^ e19 * 23 ^ e23 * 31 ^ e31 * 43 ^ e43 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3
        = 27 * (7 ^ 3 * 7 ^ (e7 - 3)) * (19 ^ 1 * 19 ^ (e19 - 1)) * (23 ^ 1 * 23 ^ (e23 - 1)) *
          (31 ^ 1 * 31 ^ (e31 - 1)) * (43 ^ 1 * 43 ^ (e43 - 1)) * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 := by
          rw [h7, h19, h23, h31, h43]
      _ = _ := by ring
  have hq1_gt1 : 1 < q1 ^ e1 := lt_of_lt_of_le (by omega) (base_le_pow hq1p.pos he1)
  have hK_gt1 : 1 < K := by
    have hq2p' := hq2p.pos; have hq3p' := hq3p.pos
    have hother : 0 < 7 ^ (e7 - 3) * 19 ^ (e19 - 1) * 23 ^ (e23 - 1) * 31 ^ (e31 - 1) *
        43 ^ (e43 - 1) * q2 ^ e2 * q3 ^ e3 := by positivity
    have hKeq : K = q1 ^ e1 * (7 ^ (e7 - 3) * 19 ^ (e19 - 1) * 23 ^ (e23 - 1) * 31 ^ (e31 - 1) *
        43 ^ (e43 - 1) * q2 ^ e2 * q3 ^ e3) := by dsimp only [K]; ring
    rw [hKeq]
    exact lt_of_lt_of_le hq1_gt1 (Nat.le_mul_of_pos_right _ hother)
  have hmem : D5 ∈ (27 * 7 ^ e7 * 19 ^ e19 * 23 ^ e23 * 31 ^ e31 * 43 ^ e43 *
      q1 ^ e1 * q2 ^ e2 * q3 ^ e3).properDivisors := by
    rw [hsplit]
    exact proper_divisor_of_mul_gt1 (by norm_num [D5, D4, D3, D2, D1, D0]) hK_gt1
  have hlt := deficient_to_sum_lt (hdef D5 hmem)
  rw [hsig5] at hlt
  have hval : 2 * D5 < 40 * sigmaPE 7 3 * sigmaPE 19 1 * sigmaPE 23 1 * sigmaPE 31 1 * sigmaPE 43 1 := by
    dsimp only [D5, D4, D3, D2, D1, D0]
    decide
  omega

private lemma goodCov_n_of_box
    {e7 e19 e23 e31 e43 e1 e2 e3 q1 q2 q3 n : ℕ}
    (he7 : 1 ≤ e7) (he19 : 1 ≤ e19) (he23 : 1 ≤ e23) (he31 : 1 ≤ e31) (he43 : 1 ≤ e43)
    (he1 : 1 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3)
    (hq1 : q1.Prime) (hq2 : q2.Prime) (hq3 : q3.Prime)
    (hq1_lo : 47 ≤ q1) (hq2_lo : 53 ≤ q2) (hq3_lo : 59 ≤ q3)
    (hq12 : q1 + 2 ≤ q2) (hq23 : q2 + 2 ≤ q3)
    (hn_eq : n = 27 * 7 ^ e7 * 19 ^ e19 * 23 ^ e23 * 31 ^ e31 * 43 ^ e43 *
      q1 ^ e1 * q2 ^ e2 * q3 ^ e3)
    (hn_lt : n < LIMIT) :
    ∃ U, GoodCov n.divisors U ∧ 82593 * U = 70988 * n := by
  have hp7 : Nat.Prime 7 := by norm_num
  have hp19 : Nat.Prime 19 := by norm_num
  have hp23 : Nat.Prime 23 := by norm_num
  have hp31 : Nat.Prime 31 := by norm_num
  have hp43 : Nat.Prime 43 := by norm_num
  -- Step 1: 82593 -> M1 = 82593 * 7^(e7 - 1)
  let M1 := 82593 * 7 ^ (e7 - 1)
  let U1 := 70988 * 7 ^ (e7 - 1)
  have hcov1 : GoodCov M1.divisors U1 :=
    goodCov_mul_div_prime_pow (by norm_num) hp7 ⟨7, by norm_num⟩ (by norm_num)
      base82593_goodCov win7_cop (by norm_num) (e7 - 1)
  have hU1_ge : 70988 ≤ U1 := Nat.le_mul_of_pos_right 70988 (Nat.pow_pos (by norm_num))
  have hM1_ge : 82593 ≤ M1 := Nat.le_mul_of_pos_right 82593 (Nat.pow_pos (by norm_num))
  have hM1_pos : 0 < M1 := by positivity
  -- Step 2: M1 -> M2 = M1 * 19^(e19 - 1)
  let M2 := M1 * 19 ^ (e19 - 1)
  let U2 := U1 * 19 ^ (e19 - 1)
  have h4347_M1 : 4347 ∣ M1 := dvd_mul_of_dvd_left ⟨19, by norm_num⟩ _
  have hcov2 : GoodCov M2.divisors U2 :=
    goodCov_mul_div_prime_pow hM1_pos hp19 h4347_M1 (by norm_num)
      hcov1 win19_cop (by omega) (e19 - 1)
  have hU2_ge : 70988 ≤ U2 := le_trans hU1_ge (Nat.le_mul_of_pos_right U1 (Nat.pow_pos (by norm_num)))
  have hM2_ge : 82593 ≤ M2 := le_trans hM1_ge (Nat.le_mul_of_pos_right M1 (Nat.pow_pos (by norm_num)))
  have hM2_pos : 0 < M2 := by positivity
  -- Step 3: M2 -> M3 = M2 * 23^(e23 - 1)
  let M3 := M2 * 23 ^ (e23 - 1)
  let U3 := U2 * 23 ^ (e23 - 1)
  have h3591_M2 : 3591 ∣ M2 := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ⟨23, by norm_num⟩ _) _
  have hcov3 : GoodCov M3.divisors U3 :=
    goodCov_mul_div_prime_pow hM2_pos hp23 h3591_M2 (by norm_num)
      hcov2 win23_cop (by omega) (e23 - 1)
  have hU3_ge : 70988 ≤ U3 := le_trans hU2_ge (Nat.le_mul_of_pos_right U2 (Nat.pow_pos (by norm_num)))
  have hM3_ge : 82593 ≤ M3 := le_trans hM2_ge (Nat.le_mul_of_pos_right M2 (Nat.pow_pos (by norm_num)))
  have hM3_pos : 0 < M3 := by positivity
  have hM3_eq : M3 = 27 * 7 ^ e7 * 19 ^ e19 * 23 ^ e23 := by
    have h7 : 7 * 7 ^ (e7 - 1) = 7 ^ e7 := by rw [← pow_succ', Nat.sub_add_cancel he7]
    have h19 : 19 * 19 ^ (e19 - 1) = 19 ^ e19 := by rw [← pow_succ', Nat.sub_add_cancel he19]
    have h23 : 23 * 23 ^ (e23 - 1) = 23 ^ e23 := by rw [← pow_succ', Nat.sub_add_cancel he23]
    dsimp only [M3, M2, M1]
    calc 82593 * 7 ^ (e7 - 1) * 19 ^ (e19 - 1) * 23 ^ (e23 - 1)
        = 27 * (7 * 7 ^ (e7 - 1)) * (19 * 19 ^ (e19 - 1)) * (23 * 23 ^ (e23 - 1)) := by ring
      _ = 27 * 7 ^ e7 * 19 ^ e19 * 23 ^ e23 := by rw [h7, h19, h23]
  -- Step 4: M3 -> M4 = M3 * 31^e31
  have hnd31_M3 : ¬ 31 ∣ M3 := by
    rw [hM3_eq]
    exact not_dvd_mul_of_not hp31
      (not_dvd_mul_of_not hp31
        (not_dvd_mul_of_not hp31 (not_dvd_27 hp31 (by omega))
          (not_dvd_prime_pow_of_ne hp31 hp7 (by omega) _))
        (not_dvd_prime_pow_of_ne hp31 hp19 (by omega) _))
      (not_dvd_prime_pow_of_ne hp31 hp23 (by omega) _)
  let M4 := M3 * 31 ^ e31
  let U4 := U3 * 31 ^ e31
  have hcov4 : GoodCov M4.divisors U4 :=
    goodCov_mul_prime_pow hM3_pos hp31 hnd31_M3 hcov3 (by omega) e31
  have h31_le : 31 ≤ 31 ^ e31 := base_le_pow (by omega) he31
  have hU4_ge : 70988 * 31 ≤ U4 := Nat.mul_le_mul hU3_ge h31_le
  have hM4_ge : 82593 * 31 ≤ M4 := Nat.mul_le_mul hM3_ge h31_le
  have hM4_pos : 0 < M4 := by positivity
  -- Step 5: M4 -> M5 = M4 * 43^e43
  have hnd43_M4 : ¬ 43 ∣ M4 := by
    dsimp only [M4]; rw [hM3_eq]
    exact not_dvd_mul_of_not hp43
      (not_dvd_mul_of_not hp43
        (not_dvd_mul_of_not hp43
          (not_dvd_mul_of_not hp43 (not_dvd_27 hp43 (by omega))
            (not_dvd_prime_pow_of_ne hp43 hp7 (by omega) _))
          (not_dvd_prime_pow_of_ne hp43 hp19 (by omega) _))
        (not_dvd_prime_pow_of_ne hp43 hp23 (by omega) _))
      (not_dvd_prime_pow_of_ne hp43 hp31 (by omega) _)
  let M5 := M4 * 43 ^ e43
  let U5 := U4 * 43 ^ e43
  have hcov5 : GoodCov M5.divisors U5 :=
    goodCov_mul_prime_pow hM4_pos hp43 hnd43_M4 hcov4 (by omega) e43
  have h43_le : 43 ≤ 43 ^ e43 := base_le_pow (by omega) he43
  have hU5_ge : 70988 * 31 * 43 ≤ U5 := Nat.mul_le_mul hU4_ge h43_le
  have hM5_ge : 82593 * 31 * 43 ≤ M5 := Nat.mul_le_mul hM4_ge h43_le
  have hM5_pos : 0 < M5 := by positivity
  have hM5_eq : M5 = 27 * 7 ^ e7 * 19 ^ e19 * 23 ^ e23 * 31 ^ e31 * 43 ^ e43 := by
    dsimp only [M5, M4]; rw [hM3_eq]
  have hn_M5 : n = M5 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 := by rw [hn_eq, hM5_eq]
  -- Step 6: M5 -> M6 = M5 * q1^e1
  have hq1_lt : q1 < 21000 := by
    by_contra hge; push Not at hge
    have hq13 : 21000 * 21000 * 21000 ≤ q1 ^ e1 * q2 ^ e2 * q3 ^ e3 :=
      Nat.mul_le_mul (Nat.mul_le_mul (le_trans hge (base_le_pow hq1.pos he1))
        (le_trans (by omega) (base_le_pow hq2.pos he2))) (le_trans (by omega) (base_le_pow hq3.pos he3))
    have hbig : (82593 * 31 * 43) * (21000 * 21000 * 21000) ≤ n := by
      rw [hn_M5, show M5 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 = M5 * (q1 ^ e1 * q2 ^ e2 * q3 ^ e3) by ring]
      exact Nat.mul_le_mul hM5_ge hq13
    have hlim : LIMIT ≤ (82593 * 31 * 43) * (21000 * 21000 * 21000) := by unfold LIMIT; norm_num
    omega
  have hnd1_M5 : ¬ q1 ∣ M5 := by
    rw [hM5_eq]
    exact not_dvd_mul_of_not hq1
      (not_dvd_mul_of_not hq1
        (not_dvd_mul_of_not hq1
          (not_dvd_mul_of_not hq1
            (not_dvd_mul_of_not hq1 (not_dvd_27 hq1 (by omega))
              (not_dvd_prime_pow_of_ne hq1 hp7 (by omega) _))
            (not_dvd_prime_pow_of_ne hq1 hp19 (by omega) _))
          (not_dvd_prime_pow_of_ne hq1 hp23 (by omega) _))
        (not_dvd_prime_pow_of_ne hq1 hp31 (by omega) _))
      (not_dvd_prime_pow_of_ne hq1 hp43 (by omega) _)
  let M6 := M5 * q1 ^ e1
  let U6 := U5 * q1 ^ e1
  have hcov6 : GoodCov M6.divisors U6 :=
    goodCov_mul_prime_pow hM5_pos hq1 hnd1_M5 hcov5 (by omega) e1
  have hq1_le : 47 ≤ q1 ^ e1 := le_trans hq1_lo (base_le_pow hq1.pos he1)
  have hU6_ge : 70988 * 31 * 43 * 47 ≤ U6 := Nat.mul_le_mul hU5_ge hq1_le
  have hM6_ge : 82593 * 31 * 43 * 47 ≤ M6 := Nat.mul_le_mul hM5_ge hq1_le
  have hM6_pos : 0 < M6 := by positivity
  -- Step 7: M6 -> M7 = M6 * q2^e2
  have hq2_lt : q2 < 440000 := by
    by_contra hge; push Not at hge
    have hq22 : 440000 * 440000 ≤ q2 ^ e2 * q3 ^ e3 :=
      Nat.mul_le_mul (le_trans hge (base_le_pow hq2.pos he2))
        (le_trans (by omega) (base_le_pow hq3.pos he3))
    have hbig : (82593 * 31 * 43 * 47) * (440000 * 440000) ≤ n := by
      rw [hn_M5, show M5 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 = M6 * (q2 ^ e2 * q3 ^ e3) by dsimp only [M6]; ring]
      exact Nat.mul_le_mul hM6_ge hq22
    have hlim : LIMIT ≤ (82593 * 31 * 43 * 47) * (440000 * 440000) := by unfold LIMIT; norm_num
    omega
  have hnd2_M6 : ¬ q2 ∣ M6 := by
    dsimp only [M6]; rw [hM5_eq]
    exact not_dvd_mul_of_not hq2
      (not_dvd_mul_of_not hq2
        (not_dvd_mul_of_not hq2
          (not_dvd_mul_of_not hq2
            (not_dvd_mul_of_not hq2
              (not_dvd_mul_of_not hq2 (not_dvd_27 hq2 (by omega))
                (not_dvd_prime_pow_of_ne hq2 hp7 (by omega) _))
              (not_dvd_prime_pow_of_ne hq2 hp19 (by omega) _))
            (not_dvd_prime_pow_of_ne hq2 hp23 (by omega) _))
          (not_dvd_prime_pow_of_ne hq2 hp31 (by omega) _))
        (not_dvd_prime_pow_of_ne hq2 hp43 (by omega) _))
      (not_dvd_prime_pow_of_ne hq2 hq1 (by omega) _)
  let M7 := M6 * q2 ^ e2
  let U7 := U6 * q2 ^ e2
  have hcov7 : GoodCov M7.divisors U7 :=
    goodCov_mul_prime_pow hM6_pos hq2 hnd2_M6 hcov6 (by omega) e2
  have hq2_le : 53 ≤ q2 ^ e2 := le_trans hq2_lo (base_le_pow hq2.pos he2)
  have hU7_ge : 70988 * 31 * 43 * 47 * 53 ≤ U7 := Nat.mul_le_mul hU6_ge hq2_le
  have hM7_ge : 82593 * 31 * 43 * 47 * 53 ≤ M7 := Nat.mul_le_mul hM6_ge hq2_le
  have hM7_pos : 0 < M7 := by positivity
  -- Step 8: M7 -> M8 = M7 * q3^e3 = n
  have hq3_lt : q3 < 3650000000 := by
    by_contra hge; push Not at hge
    have hc1 : 3650000000 ≤ q3 ^ e3 := le_trans hge (base_le_pow hq3.pos he3)
    have hbig : (82593 * 31 * 43 * 47 * 53) * 3650000000 ≤ n := by
      rw [hn_M5, show M5 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 = M7 * q3 ^ e3 by dsimp only [M7, M6]]
      exact Nat.mul_le_mul hM7_ge hc1
    have hlim : LIMIT ≤ (82593 * 31 * 43 * 47 * 53) * 3650000000 := by unfold LIMIT; norm_num
    omega
  have hnd3_M7 : ¬ q3 ∣ M7 := by
    dsimp only [M7, M6]; rw [hM5_eq]
    exact not_dvd_mul_of_not hq3
      (not_dvd_mul_of_not hq3
        (not_dvd_mul_of_not hq3
          (not_dvd_mul_of_not hq3
            (not_dvd_mul_of_not hq3
              (not_dvd_mul_of_not hq3
                (not_dvd_mul_of_not hq3 (not_dvd_27 hq3 (by omega))
                  (not_dvd_prime_pow_of_ne hq3 hp7 (by omega) _))
                (not_dvd_prime_pow_of_ne hq3 hp19 (by omega) _))
              (not_dvd_prime_pow_of_ne hq3 hp23 (by omega) _))
            (not_dvd_prime_pow_of_ne hq3 hp31 (by omega) _))
          (not_dvd_prime_pow_of_ne hq3 hp43 (by omega) _))
        (not_dvd_prime_pow_of_ne hq3 hq1 (by omega) _))
      (not_dvd_prime_pow_of_ne hq3 hq2 (by omega) _)
  let M8 := M7 * q3 ^ e3
  let U8 := U7 * q3 ^ e3
  have hcov8 : GoodCov M8.divisors U8 :=
    goodCov_mul_prime_pow hM7_pos hq3 hnd3_M7 hcov7 (by omega) e3
  have hM8_eq : M8 = n := by rw [hn_M5]
  have hratio : 82593 * U8 = 70988 * M8 := by
    dsimp only [U8, U7, U6, U5, U4, U3, U2, U1, M8, M7, M6, M5, M4, M3, M2, M1]
    ring
  rw [hM8_eq] at hcov8 hratio
  exact ⟨U8, hcov8, hratio⟩

private lemma delta_le_U_58 {s n U : ℕ}
    (hab : 2 * n < s) (hmul : s * 58 < 2 * 59 * n) (hUeq : 82593 * U = 70988 * n) :
    s - 2 * n ≤ U ∧ s - 2 * n < n := by
  have h1 : 29 * (s - 2 * n) < n := by clear hUeq; omega
  have h2 : 82593 * (s - 2 * n) ≤ 82593 * U := by
    have ha : 82593 * (s - 2 * n) ≤ (70988 * 29) * (s - 2 * n) :=
      Nat.mul_le_mul_right _ (by norm_num)
    have hb : (70988 * 29) * (s - 2 * n) = 70988 * (29 * (s - 2 * n)) := by ring
    have hc : 70988 * (29 * (s - 2 * n)) ≤ 70988 * n :=
      Nat.mul_le_mul_left 70988 (Nat.le_of_lt h1)
    rw [hUeq]; exact le_trans ha (by rw [hb]; exact hc)
  have hlt : s - 2 * n < n := by clear hUeq h2; omega
  exact ⟨Nat.le_of_mul_le_mul_left h2 (by norm_num), hlt⟩

private lemma mod4_of_sub_two_mul {s n : ℕ} (hab : 2 * n < s) (h4 : 4 ∣ s) (hodd : Odd n) :
    (s - 2 * n) % 4 = 2 := by
  rcases h4 with ⟨q, hq⟩
  rcases hodd with ⟨m, hm⟩
  omega

private lemma gap_mod4_eq_two {Δ : ℕ} (hgap : isGap Δ = true) (hmod4 : Δ % 4 = 2) :
    Δ = 2 ∨ Δ = 6 ∨ Δ = 14 ∨ Δ = 18 := by
  simp only [isGap, Bool.or_eq_true, beq_iff_eq] at hgap
  rcases hgap with ((((h | h) | h) | h) | h) | h <;> omega

private lemma delta_in_set_of_box
    {e7 e19 e23 e31 e43 e1 e2 e3 q1 q2 q3 n : ℕ}
    (he7 : 1 ≤ e7) (he19 : 1 ≤ e19) (he23 : 1 ≤ e23) (he31 : 1 ≤ e31) (he43 : 1 ≤ e43)
    (he1 : 1 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3)
    (hq1 : q1.Prime) (hq2 : q2.Prime) (hq3 : q3.Prime)
    (hodd1 : Odd q1) (hodd2 : Odd q2) (hodd3 : Odd q3)
    (hq1_lo : 47 ≤ q1) (hq2_lo : 53 ≤ q2) (hq3_lo : 59 ≤ q3)
    (hq12 : q1 + 2 ≤ q2) (hq23 : q2 + 2 ≤ q3)
    (hn_eq : n = 27 * 7 ^ e7 * 19 ^ e19 * 23 ^ e23 * 31 ^ e31 * 43 ^ e43 *
      q1 ^ e1 * q2 ^ e2 * q3 ^ e3)
    (hsig_eq : ∑ d ∈ n.divisors, d =
      40 * sigmaPE 7 e7 * sigmaPE 19 e19 * sigmaPE 23 e23 * sigmaPE 31 e31 * sigmaPE 43 e43 *
        sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3)
    (hdef_M2 : 40 * sigmaPE 7 e7 * sigmaPE 19 e19 * sigmaPE 23 e23 * sigmaPE 31 e31 * sigmaPE 43 e43 *
      sigmaPE q1 e1 * sigmaPE q2 e2 <
      2 * (27 * 7 ^ e7 * 19 ^ e19 * 23 ^ e23 * 31 ^ e31 * 43 ^ e43 * q1 ^ e1 * q2 ^ e2))
    (hn_lt : n < LIMIT) (hw : n.Weird) :
    ∃ Δ, (Δ = 2 ∨ Δ = 6 ∨ Δ = 14 ∨ Δ = 18) ∧ ∑ d ∈ n.divisors, d = 2 * n + Δ := by
  have hab : 2 * n < ∑ d ∈ n.divisors, d := by
    have hprop : n < ∑ d ∈ n.properDivisors, d := hw.1
    have htot := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
    omega
  have hn_pos : 0 < n := by
    rw [hn_eq]
    have hq1_pos : 0 < q1 := hq1.pos
    have hq2_pos : 0 < q2 := hq2.pos
    have hq3_pos : 0 < q3 := hq3.pos
    positivity
  rcases goodCov_n_of_box he7 he19 he23 he31 he43 he1 he2 he3 hq1 hq2 hq3
      hq1_lo hq2_lo hq3_lo hq12 hq23 hn_eq hn_lt with ⟨U, hcov, hU⟩
  have hr3 : sigmaPE q3 e3 * 58 < 59 * q3 ^ e3 :=
    sigmaPE_ratio_lt_of_ge (p := q3) (c := 59) (by omega) (by omega) e3
  have hmul : (∑ d ∈ n.divisors, d) * 58 < 2 * 59 * n := by
    have hlhs : (∑ d ∈ n.divisors, d) * 58 =
        (40 * sigmaPE 7 e7 * sigmaPE 19 e19 * sigmaPE 23 e23 * sigmaPE 31 e31 * sigmaPE 43 e43 *
          sigmaPE q1 e1 * sigmaPE q2 e2) * (sigmaPE q3 e3 * 58) := by
      rw [hsig_eq]; ring
    have hrhs : 2 * 59 * n =
        (2 * (27 * 7 ^ e7 * 19 ^ e19 * 23 ^ e23 * 31 ^ e31 * 43 ^ e43 * q1 ^ e1 * q2 ^ e2)) *
          (59 * q3 ^ e3) := by
      rw [hn_eq]; ring
    rw [hlhs, hrhs]; exact Nat.mul_lt_mul'' hdef_M2 hr3
  obtain ⟨hΔ_le_U, hΔ_lt_n⟩ := delta_le_U_58 hab hmul hU
  have hgap : isGap (∑ d ∈ n.divisors, d - 2 * n) = true := by
    by_contra hnf
    have hfalse : isGap (∑ d ∈ n.divisors, d - 2 * n) = false := by
      cases h : isGap (∑ d ∈ n.divisors, d - 2 * n) <;> simp_all
    rcases hcov (∑ d ∈ n.divisors, d - 2 * n) hΔ_le_U hfalse with ⟨T, hTsub, hTsum⟩
    have hTprop : T ⊆ n.properDivisors :=
      subset_properDivisors_of_sum_lt hTsub (hTsum.symm ▸ hΔ_lt_n)
    exact hw.2 (pseudoperfect_of_sub_eq hn_pos hab hTprop hTsum)
  have h4 : 4 ∣ ∑ d ∈ n.divisors, d := by
    rw [hsig_eq]
    exact ⟨10 * sigmaPE 7 e7 * sigmaPE 19 e19 * sigmaPE 23 e23 * sigmaPE 31 e31 * sigmaPE 43 e43 *
      sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3, by ring⟩
  have hodd_n : Odd n := by
    rw [hn_eq]
    have h27 : Odd (27 : ℕ) := ⟨13, by norm_num⟩
    have h7 : Odd (7 : ℕ) := ⟨3, by norm_num⟩
    have h19 : Odd (19 : ℕ) := ⟨9, by norm_num⟩
    have h23 : Odd (23 : ℕ) := ⟨11, by norm_num⟩
    have h31 : Odd (31 : ℕ) := ⟨15, by norm_num⟩
    have h43 : Odd (43 : ℕ) := ⟨21, by norm_num⟩
    exact (((((((h27.mul (Odd.pow h7)).mul (Odd.pow h19)).mul (Odd.pow h23)).mul
      (Odd.pow h31)).mul (Odd.pow h43)).mul (Odd.pow hodd1)).mul
      (Odd.pow hodd2)).mul (Odd.pow hodd3)
  have hset := gap_mod4_eq_two hgap (mod4_of_sub_two_mul hab h4 hodd_n)
  exact ⟨∑ d ∈ n.divisors, d - 2 * n, hset, (Nat.add_sub_of_le (le_of_lt hab)).symm⟩

/- ### Part 4: Modular exclusions, O(1) `q3` pin for `Δ ∈ {2, 6, 14, 18}`, and 3-shard certificate -/

private def badSE (se : ℕ) : Bool :=
  se % 19 == 0 || se % 23 == 0 || se % 31 == 0 || se % 43 == 0 || se % 21 == 0 || se % 27 == 0

private def badS (S : ℕ) : Bool :=
  S % 21 == 0 || S % 27 == 0

private lemma not_dvd_of_gt18 {m x S n Δ : ℕ}
    (hm : 18 < m) (hmn : m ∣ n) (hxS : x ∣ S) (hΔ : Δ = 2 ∨ Δ = 6 ∨ Δ = 14 ∨ Δ = 18)
    (heq : S = 2 * n + Δ) : ¬ m ∣ x := by
  intro hmx
  have hmS : m ∣ S := dvd_trans hmx hxS
  rw [heq] at hmS
  have hmΔ : m ∣ Δ := (Nat.dvd_add_right (dvd_mul_of_dvd_right hmn 2)).mp hmS
  rcases hΔ with rfl | rfl | rfl | rfl
  · have := Nat.le_of_dvd (by norm_num) hmΔ; omega
  · have := Nat.le_of_dvd (by norm_num) hmΔ; omega
  · have := Nat.le_of_dvd (by norm_num) hmΔ; omega
  · have := Nat.le_of_dvd (by norm_num) hmΔ; omega

private lemma badSE_false_of_dvd {se S n Δ : ℕ}
    (h19 : 19 ∣ n) (h23 : 23 ∣ n) (h31 : 31 ∣ n) (h43 : 43 ∣ n) (h21 : 21 ∣ n) (h27 : 27 ∣ n)
    (hse_dvd : se ∣ S) (hΔ : Δ = 2 ∨ Δ = 6 ∨ Δ = 14 ∨ Δ = 18) (heq : S = 2 * n + Δ) :
    badSE se = false := by
  simp only [badSE, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
  refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · intro h; exact not_dvd_of_gt18 (by norm_num) h19 hse_dvd hΔ heq (Nat.dvd_of_mod_eq_zero h)
  · intro h; exact not_dvd_of_gt18 (by norm_num) h23 hse_dvd hΔ heq (Nat.dvd_of_mod_eq_zero h)
  · intro h; exact not_dvd_of_gt18 (by norm_num) h31 hse_dvd hΔ heq (Nat.dvd_of_mod_eq_zero h)
  · intro h; exact not_dvd_of_gt18 (by norm_num) h43 hse_dvd hΔ heq (Nat.dvd_of_mod_eq_zero h)
  · intro h; exact not_dvd_of_gt18 (by norm_num) h21 hse_dvd hΔ heq (Nat.dvd_of_mod_eq_zero h)
  · intro h; exact not_dvd_of_gt18 (by norm_num) h27 hse_dvd hΔ heq (Nat.dvd_of_mod_eq_zero h)

private lemma badS_false_of_dvd {S0 S n Δ : ℕ}
    (h21 : 21 ∣ n) (h27 : 27 ∣ n) (hS0_dvd : S0 ∣ S)
    (hΔ : Δ = 2 ∨ Δ = 6 ∨ Δ = 14 ∨ Δ = 18) (heq : S = 2 * n + Δ) :
    badS S0 = false := by
  simp only [badS, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
  refine ⟨?_, ?_⟩
  · intro h; exact not_dvd_of_gt18 (by norm_num) h21 hS0_dvd hΔ heq (Nat.dvd_of_mod_eq_zero h)
  · intro h; exact not_dvd_of_gt18 (by norm_num) h27 hS0_dvd hΔ heq (Nat.dvd_of_mod_eq_zero h)

private def checkE3Loop (M2 S2 q3 : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, pw3, _ => decide (¬ (M2 * pw3 < LIMIT))
  | k + 1, pw3, se3 =>
    if ¬ (M2 * pw3 < LIMIT) then true
    else
      let lhs := S2 * se3
      let rhs := 2 * M2 * pw3
      decide (lhs ≠ rhs + 2 ∧ lhs ≠ rhs + 6 ∧ lhs ≠ rhs + 14 ∧ lhs ≠ rhs + 18) &&
      checkE3Loop M2 S2 q3 k (pw3 * q3) (se3 + pw3 * q3)

private lemma checkE3Loop_sound {M2 S2 q3 Δ : ℕ} (hq3pos : 0 < q3)
    (hΔ : Δ = 2 ∨ Δ = 6 ∨ Δ = 14 ∨ Δ = 18) :
    ∀ {k e0 : ℕ},
      checkE3Loop M2 S2 q3 k (q3 ^ e0) (sigmaPE q3 e0) = true →
      ∀ {e3 : ℕ}, e0 ≤ e3 → M2 * q3 ^ e3 < LIMIT →
        S2 * sigmaPE q3 e3 = 2 * M2 * q3 ^ e3 + Δ → False
  | 0, e0, hchk, e3, he0, hlt, _ => by
    simp only [checkE3Loop, decide_eq_true_eq] at hchk
    have hle : M2 * q3 ^ e0 ≤ M2 * q3 ^ e3 :=
      Nat.mul_le_mul_left M2 (Nat.pow_le_pow_right hq3pos he0)
    omega
  | k + 1, e0, hchk, e3, he0, hlt, heq => by
    have hlt0 : M2 * q3 ^ e0 < LIMIT := by
      have hle : M2 * q3 ^ e0 ≤ M2 * q3 ^ e3 :=
        Nat.mul_le_mul_left M2 (Nat.pow_le_pow_right hq3pos he0)
      omega
    simp only [checkE3Loop, hlt0, not_true_eq_false, ite_false, Bool.and_eq_true,
      decide_eq_true_eq] at hchk
    by_cases hcur : e3 = e0
    · subst hcur
      rcases hchk.1 with ⟨h2, h6, h14, h18⟩
      rcases hΔ with rfl | rfl | rfl | rfl
      · exact h2 heq
      · exact h6 heq
      · exact h14 heq
      · exact h18 heq
    · have hnext : e0 + 1 ≤ e3 := by omega
      have hstep : q3 ^ e0 * q3 = q3 ^ (e0 + 1) := (pow_succ q3 e0).symm
      rw [hstep] at hchk
      exact checkE3Loop_sound hq3pos hΔ hchk.2 hnext hlt heq

private def checkDelta1 (M2 S2 D2 q2 d : ℕ) : Bool :=
  if decide (d < S2) && (S2 - d) % D2 == 0 then
    let q3 := (S2 - d) / D2
    if decide (q2 + 2 ≤ q3) && q3 % 2 == 1 && decide (M2 * q3 < LIMIT) &&
       q3 % 3 != 0 && q3 % 5 != 0 && q3 % 7 != 0 && q3 % 11 != 0 &&
       !badSE (q3 + 1) && !badS (S2 * (q3 + 1)) then false
    else true
  else true

private lemma checkDelta1_sound {M2 S2 q2 q3 d : ℕ}
    (hdef : S2 < 2 * M2) (hS2_gt : d < S2)
    (hq3p : q3.Prime) (hq3o : Odd q3) (hq3_lo : 59 ≤ q3) (hq23 : q2 + 2 ≤ q3)
    (hlt : M2 * q3 < LIMIT)
    (heq : S2 * (q3 + 1) = 2 * M2 * q3 + d)
    (hbad3 : badSE (q3 + 1) = false) (hbadS : badS (S2 * (q3 + 1)) = false)
    (hchk : checkDelta1 M2 S2 (2 * M2 - S2) q2 d = true) :
    False := by
  set D2 := 2 * M2 - S2
  have hD2_pos : 0 < D2 := by omega
  have h2M2 : 2 * M2 = S2 + D2 := by omega
  have hDq3 : D2 * q3 = S2 - d := by
    have hmul : 2 * M2 * q3 = S2 * q3 + D2 * q3 := by rw [h2M2]; ring
    have hmul2 : S2 * (q3 + 1) = S2 * q3 + S2 := by ring
    omega
  have hmod0 : ((S2 - d) % D2 == 0) = true :=
    beq_iff_eq.mpr (by rw [← hDq3, Nat.mul_mod_right])
  have hdiv_eq : (S2 - d) / D2 = q3 := by
    rw [← hDq3, Nat.mul_div_right q3 hD2_pos]
  have hm2 : (q3 % 2 == 1) = true := beq_iff_eq.mpr (by rcases hq3o with ⟨k, rfl⟩; omega)
  have hm3 : (q3 % 3 != 0) = true := bne_iff_ne.mpr (prime_mod_ne_zero hq3p (by omega) (by omega))
  have hm5 : (q3 % 5 != 0) = true := bne_iff_ne.mpr (prime_mod_ne_zero hq3p (by omega) (by omega))
  have hm7 : (q3 % 7 != 0) = true := bne_iff_ne.mpr (prime_mod_ne_zero hq3p (by omega) (by omega))
  have hm11 : (q3 % 11 != 0) = true := bne_iff_ne.mpr (prime_mod_ne_zero hq3p (by omega) (by omega))
  simp only [checkDelta1, hS2_gt, decide_true, hmod0, hdiv_eq, hq23, hm2, hlt,
    hm3, hm5, hm7, hm11, hbad3, hbadS, Bool.not_false, Bool.and_self, ite_true,
    Bool.false_eq_true] at hchk

private def checkQ3 (M2 S2 q2 : ℕ) : Bool :=
  let D2 := 2 * M2 - S2
  checkDelta1 M2 S2 D2 q2 2 && checkDelta1 M2 S2 D2 q2 6 &&
  checkDelta1 M2 S2 D2 q2 14 && checkDelta1 M2 S2 D2 q2 18 &&
  (let q3 := S2 / D2 + 1
   if decide (q2 + 2 ≤ q3) && q3 % 2 == 1 && decide (M2 * (q3 * q3) < LIMIT) &&
      q3 % 3 != 0 && q3 % 5 != 0 && q3 % 7 != 0 && q3 % 11 != 0 then
     checkE3Loop M2 S2 q3 6 (q3 * q3) (1 + q3 + q3 * q3)
   else true)

private lemma checkQ3_sound {M2 S2 q2 q3 e3 Δ : ℕ}
    (hdef : S2 < 2 * M2) (hS2_gt18 : 18 < S2)
    (he3 : 1 ≤ e3) (hq3p : q3.Prime) (hq3o : Odd q3)
    (hq3_lo : 59 ≤ q3) (hq23 : q2 + 2 ≤ q3)
    (hlt : M2 * q3 ^ e3 < LIMIT)
    (hΔ : Δ = 2 ∨ Δ = 6 ∨ Δ = 14 ∨ Δ = 18)
    (heq : S2 * sigmaPE q3 e3 = 2 * M2 * q3 ^ e3 + Δ)
    (hbad3 : badSE (sigmaPE q3 e3) = false)
    (hbadS : badS (S2 * sigmaPE q3 e3) = false)
    (hchk : checkQ3 M2 S2 q2 = true) :
    False := by
  simp only [checkQ3, Bool.and_eq_true] at hchk
  rcases hchk with ⟨⟨⟨⟨hc2, hc6⟩, hc14⟩, hc18⟩, hce2⟩
  set D2 := 2 * M2 - S2
  have hD2_pos : 0 < D2 := by omega
  have h2M2 : 2 * M2 = S2 + D2 := by omega
  by_cases he3_1 : e3 = 1
  · subst he3_1
    rw [sigmaPE_one, pow_one] at heq
    rw [pow_one] at hlt
    rw [sigmaPE_one] at hbad3 hbadS
    rcases hΔ with rfl | rfl | rfl | rfl
    · exact checkDelta1_sound hdef (by omega) hq3p hq3o hq3_lo hq23 hlt heq hbad3 hbadS hc2
    · exact checkDelta1_sound hdef (by omega) hq3p hq3o hq3_lo hq23 hlt heq hbad3 hbadS hc6
    · exact checkDelta1_sound hdef (by omega) hq3p hq3o hq3_lo hq23 hlt heq hbad3 hbadS hc14
    · exact checkDelta1_sound hdef (by omega) hq3p hq3o hq3_lo hq23 hlt heq hbad3 hbadS hc18
  · have he3_ge2 : 2 ≤ e3 := by omega
    have hΔ_le18 : Δ ≤ 18 := by rcases hΔ with rfl | rfl | rfl | rfl <;> omega
    have hlo : S2 < D2 * q3 := by
      have hge : q3 ^ e3 + q3 ^ (e3 - 1) + 1 ≤ sigmaPE q3 e3 := by
        obtain ⟨k, hk⟩ : ∃ k, e3 = k + 2 := ⟨e3 - 2, by omega⟩
        subst hk
        have hsub : k + 2 - 1 = k + 1 := by omega
        rw [hsub]; exact sigmaPE_ge_top_two_add_one
      have hmul := Nat.mul_le_mul_left S2 hge
      have hexp : S2 * (q3 ^ e3 + q3 ^ (e3 - 1) + 1) =
          S2 * q3 ^ e3 + S2 * q3 ^ (e3 - 1) + S2 := by ring
      have h2m : 2 * M2 * q3 ^ e3 = S2 * q3 ^ e3 + D2 * q3 ^ e3 := by rw [h2M2]; ring
      have hpow_step : q3 ^ e3 = q3 * q3 ^ (e3 - 1) := by
        conv_lhs => rw [show e3 = (e3 - 1) + 1 by omega, pow_succ']
      have hlt_pow : S2 * q3 ^ (e3 - 1) < (D2 * q3) * q3 ^ (e3 - 1) := by
        have : (D2 * q3) * q3 ^ (e3 - 1) = D2 * q3 ^ e3 := by rw [hpow_step]; ring
        omega
      exact Nat.lt_of_mul_lt_mul_right hlt_pow
    have hhi : D2 * q3 < S2 + D2 := by
      have hsp := sigmaPE_mul_pred_lt (by omega : 1 < q3) e3
      have h1 : 2 * M2 * q3 ^ e3 * (q3 - 1) < S2 * q3 ^ (e3 + 1) := by
        calc 2 * M2 * q3 ^ e3 * (q3 - 1)
            ≤ (2 * M2 * q3 ^ e3 + Δ) * (q3 - 1) := Nat.mul_le_mul_right _ (by omega)
          _ = S2 * (sigmaPE q3 e3 * (q3 - 1)) := by rw [← heq]; ring
          _ < S2 * q3 ^ (e3 + 1) := Nat.mul_lt_mul_of_pos_left hsp (by omega)
      have h2 : (2 * M2 * (q3 - 1)) * q3 ^ e3 < (S2 * q3) * q3 ^ e3 := by
        have hl : 2 * M2 * q3 ^ e3 * (q3 - 1) = (2 * M2 * (q3 - 1)) * q3 ^ e3 := by ring
        have hr : S2 * q3 ^ (e3 + 1) = (S2 * q3) * q3 ^ e3 := by rw [pow_succ]; ring
        omega
      have h3 : 2 * M2 * (q3 - 1) < S2 * q3 := Nat.lt_of_mul_lt_mul_right h2
      have h4 : 2 * M2 * (q3 - 1) + 2 * M2 = 2 * M2 * q3 := by
        have : (q3 - 1) + 1 = q3 := by omega
        calc 2 * M2 * (q3 - 1) + 2 * M2 = 2 * M2 * ((q3 - 1) + 1) := by ring
          _ = 2 * M2 * q3 := by rw [this]
      have h5 : 2 * M2 * q3 = S2 * q3 + D2 * q3 := by rw [h2M2]; ring
      omega
    have hq3_eq : S2 / D2 + 1 = q3 := by
      have hdm := Nat.div_add_mod S2 D2
      have hmod_lt := Nat.mod_lt S2 hD2_pos
      rcases lt_trichotomy (S2 / D2 + 1) q3 with hlt' | heq' | hgt'
      · have hle : S2 / D2 + 2 ≤ q3 := by omega
        have hm := Nat.mul_le_mul_left D2 hle
        have : D2 * (S2 / D2 + 2) = D2 * (S2 / D2) + D2 + D2 := by ring
        omega
      · exact heq'
      · have hle : q3 ≤ S2 / D2 := by omega
        have hm := Nat.mul_le_mul_left D2 hle
        omega
    have hlt2 : M2 * (q3 * q3) < LIMIT := by
      have hpow : q3 * q3 ≤ q3 ^ e3 := by
        rw [← pow_two]; exact Nat.pow_le_pow_right hq3p.pos he3_ge2
      exact lt_of_le_of_lt (Nat.mul_le_mul_left M2 hpow) hlt
    have hm2 : (q3 % 2 == 1) = true := beq_iff_eq.mpr (by rcases hq3o with ⟨k, rfl⟩; omega)
    have hm3 : (q3 % 3 != 0) = true := bne_iff_ne.mpr (prime_mod_ne_zero hq3p (by omega) (by omega))
    have hm5 : (q3 % 5 != 0) = true := bne_iff_ne.mpr (prime_mod_ne_zero hq3p (by omega) (by omega))
    have hm7 : (q3 % 7 != 0) = true := bne_iff_ne.mpr (prime_mod_ne_zero hq3p (by omega) (by omega))
    have hm11 : (q3 % 11 != 0) = true := bne_iff_ne.mpr (prime_mod_ne_zero hq3p (by omega) (by omega))
    simp only [hq3_eq, hq23, hm2, hlt2, decide_true, hm3, hm5, hm7, hm11,
      eq_self, and_self, ite_true] at hce2
    have h2' : checkE3Loop M2 S2 q3 6 (q3 ^ 2) (sigmaPE q3 2) = true := by
      rwa [pow_two, sigmaPE_two]
    exact checkE3Loop_sound hq3p.pos hΔ h2' he3_ge2 hlt heq

private def checkE2Loop (M1 S1 q2 : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, pw2, _ => decide (¬ (M1 * pw2 * (q2 + 2) < LIMIT))
  | k + 1, pw2, se2 =>
    if ¬ (M1 * pw2 * (q2 + 2) < LIMIT) then true
    else
      (if badSE se2 || badS (S1 * se2) || !decide (S1 * se2 < 2 * (M1 * pw2)) then true
       else checkQ3 (M1 * pw2) (S1 * se2) q2) &&
      checkE2Loop M1 S1 q2 k (pw2 * q2) (se2 + pw2 * q2)

private lemma checkE2Loop_sound {M1 S1 q2 q3 e3 Δ : ℕ}
    (hS1_gt18 : 18 < S1) (he3 : 1 ≤ e3)
    (hq2p : q2.Prime) (hq3p : q3.Prime) (hq3o : Odd q3)
    (hq3_lo : 59 ≤ q3) (hq23 : q2 + 2 ≤ q3)
    (hΔ : Δ = 2 ∨ Δ = 6 ∨ Δ = 14 ∨ Δ = 18) :
    ∀ {k e0 : ℕ},
      checkE2Loop M1 S1 q2 k (q2 ^ e0) (sigmaPE q2 e0) = true →
      ∀ {e2 : ℕ}, e0 ≤ e2 →
        M1 * q2 ^ e2 * q3 ^ e3 < LIMIT →
        S1 * sigmaPE q2 e2 < 2 * (M1 * q2 ^ e2) →
        badSE (sigmaPE q2 e2) = false →
        badS (S1 * sigmaPE q2 e2) = false →
        badSE (sigmaPE q3 e3) = false →
        badS (S1 * sigmaPE q2 e2 * sigmaPE q3 e3) = false →
        S1 * sigmaPE q2 e2 * sigmaPE q3 e3 = 2 * (M1 * q2 ^ e2) * q3 ^ e3 + Δ →
        False
  | 0, e0, hchk, e2, he0, hlt, _, _, _, _, _, _ => by
    simp only [checkE2Loop, decide_eq_true_eq] at hchk
    have hpow2 : q2 ^ e0 ≤ q2 ^ e2 := Nat.pow_le_pow_right hq2p.pos he0
    have hq3_ge : q2 + 2 ≤ q3 ^ e3 := le_trans hq23 (base_le_pow hq3p.pos he3)
    have hle : M1 * q2 ^ e0 * (q2 + 2) ≤ M1 * q2 ^ e2 * q3 ^ e3 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left M1 hpow2) hq3_ge
    omega
  | k + 1, e0, hchk, e2, he0, hlt, hdef2, hbad2, hbadS2, hbad3, hbadS3, heq => by
    have hlt0 : M1 * q2 ^ e0 * (q2 + 2) < LIMIT := by
      have hpow2 : q2 ^ e0 ≤ q2 ^ e2 := Nat.pow_le_pow_right hq2p.pos he0
      have hq3_ge : q2 + 2 ≤ q3 ^ e3 := le_trans hq23 (base_le_pow hq3p.pos he3)
      have hle : M1 * q2 ^ e0 * (q2 + 2) ≤ M1 * q2 ^ e2 * q3 ^ e3 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left M1 hpow2) hq3_ge
      omega
    simp only [checkE2Loop, hlt0, not_true_eq_false, ite_false, Bool.and_eq_true] at hchk
    by_cases hcur : e2 = e0
    · subst hcur
      have h1 := hchk.1
      simp only [hbad2, hbadS2, hdef2, decide_true, Bool.not_true, Bool.or_self,
        Bool.false_eq_true, ite_false] at h1
      have hS2_gt18 : 18 < S1 * sigmaPE q2 e2 := by
        have := Nat.mul_le_mul_left S1 (Nat.succ_le_of_lt (sigmaPE_pos q2 e2))
        omega
      exact checkQ3_sound hdef2 hS2_gt18 he3 hq3p hq3o hq3_lo hq23 hlt hΔ heq hbad3 hbadS3 h1
    · have hnext : e0 + 1 ≤ e2 := by omega
      have hstep : q2 ^ e0 * q2 = q2 ^ (e0 + 1) := (pow_succ q2 e0).symm
      rw [hstep] at hchk
      exact checkE2Loop_sound hS1_gt18 he3 hq2p hq3p hq3o hq3_lo hq23 hΔ hchk.2 hnext hlt
        hdef2 hbad2 hbadS2 hbad3 hbadS3 heq

private def checkQ2One (M1 S1 q2 : ℕ) : Bool :=
  if q2 % 3 == 0 || q2 % 5 == 0 || q2 % 7 == 0 || q2 % 11 == 0 ||
     q2 % 13 == 0 || q2 % 17 == 0 || q2 % 19 == 0 || q2 % 23 == 0 then true
  else checkE2Loop M1 S1 q2 6 q2 (q2 + 1)

private lemma checkQ2One_sound {M1 S1 q2 q3 e2 e3 Δ : ℕ}
    (hS1_gt18 : 18 < S1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3)
    (hq2p : q2.Prime) (hq3p : q3.Prime) (hq3o : Odd q3)
    (hq2_lo : 53 ≤ q2) (hq3_lo : 59 ≤ q3) (hq23 : q2 + 2 ≤ q3)
    (hlt : M1 * q2 ^ e2 * q3 ^ e3 < LIMIT)
    (hdef2 : S1 * sigmaPE q2 e2 < 2 * (M1 * q2 ^ e2))
    (hbad2 : badSE (sigmaPE q2 e2) = false) (hbadS2 : badS (S1 * sigmaPE q2 e2) = false)
    (hbad3 : badSE (sigmaPE q3 e3) = false) (hbadS3 : badS (S1 * sigmaPE q2 e2 * sigmaPE q3 e3) = false)
    (hΔ : Δ = 2 ∨ Δ = 6 ∨ Δ = 14 ∨ Δ = 18)
    (heq : S1 * sigmaPE q2 e2 * sigmaPE q3 e3 = 2 * (M1 * q2 ^ e2) * q3 ^ e3 + Δ)
    (hchk : checkQ2One M1 S1 q2 = true) :
    False := by
  have hm3 : (q2 % 3 == 0) = false := beq_eq_false_iff_ne.mpr (prime_mod_ne_zero hq2p (by omega) (by omega))
  have hm5 : (q2 % 5 == 0) = false := beq_eq_false_iff_ne.mpr (prime_mod_ne_zero hq2p (by omega) (by omega))
  have hm7 : (q2 % 7 == 0) = false := beq_eq_false_iff_ne.mpr (prime_mod_ne_zero hq2p (by omega) (by omega))
  have hm11 : (q2 % 11 == 0) = false := beq_eq_false_iff_ne.mpr (prime_mod_ne_zero hq2p (by omega) (by omega))
  have hm13 : (q2 % 13 == 0) = false := beq_eq_false_iff_ne.mpr (prime_mod_ne_zero hq2p (by omega) (by omega))
  have hm17 : (q2 % 17 == 0) = false := beq_eq_false_iff_ne.mpr (prime_mod_ne_zero hq2p (by omega) (by omega))
  have hm19 : (q2 % 19 == 0) = false := beq_eq_false_iff_ne.mpr (prime_mod_ne_zero hq2p (by omega) (by omega))
  have hm23 : (q2 % 23 == 0) = false := beq_eq_false_iff_ne.mpr (prime_mod_ne_zero hq2p (by omega) (by omega))
  simp only [checkQ2One, hm3, hm5, hm7, hm11, hm13, hm17, hm19, hm23,
    Bool.or_false, Bool.false_eq_true, ite_false] at hchk
  have hchk' : checkE2Loop M1 S1 q2 6 (q2 ^ 1) (sigmaPE q2 1) = true := by
    rwa [pow_one, sigmaPE_one]
  exact checkE2Loop_sound hS1_gt18 he3 hq2p hq3p hq3o hq3_lo hq23 hΔ hchk' he2 hlt
    hdef2 hbad2 hbadS2 hbad3 hbadS3 heq

private def checkQ2Run (M1 S1 q2_cap : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | n + 1, q2 =>
    if decide (q2_cap < q2) then true
    else checkQ2One M1 S1 q2 && checkQ2Run M1 S1 q2_cap n (q2 + 2)

private lemma checkQ2Run_sound {M1 S1 q2_cap q2 q3 e2 e3 Δ : ℕ}
    (hS1_gt18 : 18 < S1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3)
    (hq2p : q2.Prime) (hq3p : q3.Prime) (hq3o : Odd q3)
    (hq2_lo : 53 ≤ q2) (hq3_lo : 59 ≤ q3) (hq23 : q2 + 2 ≤ q3)
    (hlt : M1 * q2 ^ e2 * q3 ^ e3 < LIMIT)
    (hdef2 : S1 * sigmaPE q2 e2 < 2 * (M1 * q2 ^ e2))
    (hbad2 : badSE (sigmaPE q2 e2) = false) (hbadS2 : badS (S1 * sigmaPE q2 e2) = false)
    (hbad3 : badSE (sigmaPE q3 e3) = false) (hbadS3 : badS (S1 * sigmaPE q2 e2 * sigmaPE q3 e3) = false)
    (hΔ : Δ = 2 ∨ Δ = 6 ∨ Δ = 14 ∨ Δ = 18)
    (heq : S1 * sigmaPE q2 e2 * sigmaPE q3 e3 = 2 * (M1 * q2 ^ e2) * q3 ^ e3 + Δ)
    (hcap : q2 ≤ q2_cap) :
    ∀ {n q0 : ℕ},
      checkQ2Run M1 S1 q2_cap n q0 = true →
      q0 ≤ q2 → q2 < q0 + 2 * n → (q2 - q0) % 2 = 0 → False
  | 0, _, _, _, hlt', _ => by omega
  | n + 1, q0, hchk, hle, hlt', hpar => by
    have hq0_cap : ¬ q2_cap < q0 := by omega
    simp only [checkQ2Run, hq0_cap, decide_false, Bool.false_eq_true, ite_false,
      Bool.and_eq_true] at hchk
    by_cases hcur : q2 = q0
    · subst hcur
      exact checkQ2One_sound hS1_gt18 he2 he3 hq2p hq3p hq3o hq2_lo hq3_lo hq23 hlt
        hdef2 hbad2 hbadS2 hbad3 hbadS3 hΔ heq hchk.1
    · exact checkQ2Run_sound hS1_gt18 he2 he3 hq2p hq3p hq3o hq2_lo hq3_lo hq23 hlt
        hdef2 hbad2 hbadS2 hbad3 hbadS3 hΔ heq hcap hchk.2 (by omega) (by omega) (by omega)

private def checkQ2Blocks (M1 S1 q2_cap : ℕ) : ℕ → ℕ → Bool
  | 0, q2 => decide (q2_cap < q2) || decide (¬ (M1 * q2 * (q2 + 2) < LIMIT))
  | b + 1, q2 =>
    if decide (q2_cap < q2) || !decide (M1 * q2 * (q2 + 2) < LIMIT) then true
    else checkQ2Run M1 S1 q2_cap 32 q2 && checkQ2Blocks M1 S1 q2_cap b (q2 + 64)

private lemma checkQ2Blocks_sound {M1 S1 q2_cap q2 q3 e2 e3 Δ : ℕ}
    (hS1_gt18 : 18 < S1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3)
    (hq2p : q2.Prime) (hq3p : q3.Prime) (hq3o : Odd q3)
    (hq2_lo : 53 ≤ q2) (hq3_lo : 59 ≤ q3) (hq23 : q2 + 2 ≤ q3)
    (hlt : M1 * q2 ^ e2 * q3 ^ e3 < LIMIT)
    (hdef2 : S1 * sigmaPE q2 e2 < 2 * (M1 * q2 ^ e2))
    (hbad2 : badSE (sigmaPE q2 e2) = false) (hbadS2 : badS (S1 * sigmaPE q2 e2) = false)
    (hbad3 : badSE (sigmaPE q3 e3) = false) (hbadS3 : badS (S1 * sigmaPE q2 e2 * sigmaPE q3 e3) = false)
    (hΔ : Δ = 2 ∨ Δ = 6 ∨ Δ = 14 ∨ Δ = 18)
    (heq : S1 * sigmaPE q2 e2 * sigmaPE q3 e3 = 2 * (M1 * q2 ^ e2) * q3 ^ e3 + Δ)
    (hcap : q2 ≤ q2_cap) :
    ∀ {b q0 : ℕ},
      checkQ2Blocks M1 S1 q2_cap b q0 = true →
      q0 ≤ q2 → (q2 - q0) % 2 = 0 → False
  | 0, q0, hchk, hle, _ => by
    simp only [checkQ2Blocks, Bool.or_eq_true, decide_eq_true_eq] at hchk
    have hq2_sz : M1 * q0 * (q0 + 2) < LIMIT := by
      have hq0_le_pow : q0 ≤ q2 ^ e2 := le_trans hle (base_le_pow hq2p.pos he2)
      have hq02_le_pow : q0 + 2 ≤ q3 ^ e3 := le_trans (by omega) (base_le_pow hq3p.pos he3)
      have hle' : M1 * q0 * (q0 + 2) ≤ M1 * q2 ^ e2 * q3 ^ e3 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left M1 hq0_le_pow) hq02_le_pow
      omega
    rcases hchk with h1 | h2 <;> omega
  | b + 1, q0, hchk, hle, hpar => by
    simp only [checkQ2Blocks] at hchk
    have hq2_sz : M1 * q0 * (q0 + 2) < LIMIT := by
      have hq0_le_pow : q0 ≤ q2 ^ e2 := le_trans hle (base_le_pow hq2p.pos he2)
      have hq02_le_pow : q0 + 2 ≤ q3 ^ e3 := le_trans (by omega) (base_le_pow hq3p.pos he3)
      have hle' : M1 * q0 * (q0 + 2) ≤ M1 * q2 ^ e2 * q3 ^ e3 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left M1 hq0_le_pow) hq02_le_pow
      omega
    have hq0_cap : ¬ q2_cap < q0 := by omega
    simp only [hq0_cap, hq2_sz, decide_false, decide_true, Bool.not_true, Bool.or_self,
      Bool.false_eq_true, ite_false, Bool.and_eq_true] at hchk
    by_cases hin : q2 < q0 + 64
    · exact checkQ2Run_sound hS1_gt18 he2 he3 hq2p hq3p hq3o hq2_lo hq3_lo hq23 hlt
        hdef2 hbad2 hbadS2 hbad3 hbadS3 hΔ heq hcap hchk.1 hle (by omega) hpar
    · exact checkQ2Blocks_sound hS1_gt18 he2 he3 hq2p hq3p hq3o hq2_lo hq3_lo hq23 hlt
        hdef2 hbad2 hbadS2 hbad3 hbadS3 hΔ heq hcap hchk.2 (by omega) (by omega)

private lemma q2_le_2tail_cap {M1 S1 q2_start q2 q3 e2 e3 : ℕ}
    (hdef1 : S1 < 2 * M1) (hq2_start_pos : 0 < q2_start)
    (hq2_start_le : q2_start ≤ q2) (hq2_ge : 3 ≤ q2) (hq23 : q2 + 2 ≤ q3)
    (hab : 2 * (M1 * q2 ^ e2 * q3 ^ e3) < S1 * sigmaPE q2 e2 * sigmaPE q3 e3) :
    q2 ≤ (2 * S1 + 2 * M1 / q2_start) / (2 * M1 - S1) := by
  set D := 2 * M1 - S1
  have hD_pos : 0 < D := by omega
  have h2M : 2 * M1 = S1 + D := by omega
  have hsp2 := sigmaPE_mul_pred_lt (by omega : 1 < q2) e2
  have hsp3 := sigmaPE_mul_pred_lt (by omega : 1 < q3) e3
  have hS1_pos : 0 < S1 := by
    by_contra h0; simp only [not_lt, Nat.le_zero] at h0; rw [h0] at hab; simp at hab
  have h1 : 2 * M1 * (q2 - 1) * (q3 - 1) < S1 * q2 * q3 := by
    have ha : (2 * M1 * (q2 - 1) * (q3 - 1)) * (q2 ^ e2 * q3 ^ e3) <
        (S1 * q2 * q3) * (q2 ^ e2 * q3 ^ e3) := by
      have hl : (2 * M1 * (q2 - 1) * (q3 - 1)) * (q2 ^ e2 * q3 ^ e3) =
          2 * (M1 * q2 ^ e2 * q3 ^ e3) * ((q2 - 1) * (q3 - 1)) := by ring
      have hr : (S1 * q2 * q3) * (q2 ^ e2 * q3 ^ e3) = S1 * q2 ^ (e2 + 1) * q3 ^ (e3 + 1) := by
        rw [pow_succ, pow_succ]; ring
      rw [hl, hr]
      calc 2 * (M1 * q2 ^ e2 * q3 ^ e3) * ((q2 - 1) * (q3 - 1))
          < (S1 * sigmaPE q2 e2 * sigmaPE q3 e3) * ((q2 - 1) * (q3 - 1)) :=
            Nat.mul_lt_mul_of_pos_right hab (Nat.mul_pos (by omega) (by omega))
        _ = S1 * (sigmaPE q2 e2 * (q2 - 1)) * (sigmaPE q3 e3 * (q3 - 1)) := by ring
        _ < S1 * q2 ^ (e2 + 1) * q3 ^ (e3 + 1) := by
            have hm1 : S1 * (sigmaPE q2 e2 * (q2 - 1)) < S1 * q2 ^ (e2 + 1) :=
              Nat.mul_lt_mul_of_pos_left hsp2 hS1_pos
            exact Nat.mul_lt_mul'' hm1 hsp3
    exact Nat.lt_of_mul_lt_mul_right ha
  have hq3_rel : (q2 + 1) * q3 ≤ (q2 + 2) * (q3 - 1) := by
    have hq3' : q3 = (q3 - 1) + 1 := by omega
    nlinarith
  have h2 : 2 * M1 * (q2 - 1) * (q2 + 1) < S1 * q2 * (q2 + 2) := by
    have h2a : (2 * M1 * (q2 - 1) * (q2 + 1)) * (q3 - 1) <
        (S1 * q2 * (q2 + 2)) * (q3 - 1) := by
      calc (2 * M1 * (q2 - 1) * (q2 + 1)) * (q3 - 1)
          = (2 * M1 * (q2 - 1) * (q3 - 1)) * (q2 + 1) := by ring
        _ < (S1 * q2 * q3) * (q2 + 1) := Nat.mul_lt_mul_of_pos_right h1 (by omega)
        _ = S1 * q2 * ((q2 + 1) * q3) := by ring
        _ ≤ S1 * q2 * ((q2 + 2) * (q3 - 1)) := Nat.mul_le_mul_left _ hq3_rel
        _ = (S1 * q2 * (q2 + 2)) * (q3 - 1) := by ring
    exact Nat.lt_of_mul_lt_mul_right h2a
  have h3 : D * q2 * q2 < 2 * S1 * q2 + 2 * M1 := by
    have hsq : (q2 - 1) * (q2 + 1) + 1 = q2 * q2 := by
      have : q2 = (q2 - 1) + 1 := by omega
      nlinarith
    have h2' : 2 * M1 * (q2 * q2) < S1 * q2 * (q2 + 2) + 2 * M1 := by
      have : 2 * M1 * (q2 * q2) = 2 * M1 * ((q2 - 1) * (q2 + 1)) + 2 * M1 := by
        rw [← hsq]; ring
      have : 2 * M1 * (q2 - 1) * (q2 + 1) = 2 * M1 * ((q2 - 1) * (q2 + 1)) := by ring
      omega
    have hexp1 : 2 * M1 * (q2 * q2) = S1 * q2 * q2 + D * q2 * q2 := by rw [h2M]; ring
    have hexp2 : S1 * q2 * (q2 + 2) = S1 * q2 * q2 + 2 * S1 * q2 := by ring
    omega
  have hdiv_le : 2 * M1 / q2 ≤ 2 * M1 / q2_start := Nat.div_le_div_left hq2_start_le hq2_start_pos
  have h4 : D * q2 ≤ 2 * S1 + 2 * M1 / q2 := by
    have hdm := Nat.div_add_mod (2 * M1) q2
    have hmod_lt : (2 * M1) % q2 < q2 := Nat.mod_lt _ (by omega)
    by_contra hgt
    have hge : 2 * S1 + 2 * M1 / q2 + 1 ≤ D * q2 := by omega
    have hmul := Nat.mul_le_mul_right q2 hge
    have hexp : (2 * S1 + 2 * M1 / q2 + 1) * q2 =
        2 * S1 * q2 + q2 * (2 * M1 / q2) + q2 := by ring
    omega
  have h5 : D * q2 ≤ 2 * S1 + 2 * M1 / q2_start := by omega
  exact (Nat.le_div_iff_mul_le hD_pos).mpr (by rw [Nat.mul_comm]; exact h5)

private def checkTailQ2 (M1 S1 q1 : ℕ) : Bool :=
  let q2_start := max 53 (q1 + 2)
  let D1 := 2 * M1 - S1
  let q2_cap := (2 * S1 + 2 * M1 / q2_start) / D1
  checkQ2Blocks M1 S1 q2_cap 210 q2_start

private lemma checkTailQ2_sound {M1 S1 q1 q2 q3 e2 e3 Δ : ℕ}
    (hdef1 : S1 < 2 * M1) (hS1_gt18 : 18 < S1)
    (he2 : 1 ≤ e2) (he3 : 1 ≤ e3)
    (hq1o : Odd q1) (hq2p : q2.Prime) (hq3p : q3.Prime) (hq2o : Odd q2) (hq3o : Odd q3)
    (hq2_lo : 53 ≤ q2) (hq3_lo : 59 ≤ q3) (hq12 : q1 + 2 ≤ q2) (hq23 : q2 + 2 ≤ q3)
    (hlt : M1 * q2 ^ e2 * q3 ^ e3 < LIMIT)
    (hdef2 : S1 * sigmaPE q2 e2 < 2 * (M1 * q2 ^ e2))
    (hbad2 : badSE (sigmaPE q2 e2) = false) (hbadS2 : badS (S1 * sigmaPE q2 e2) = false)
    (hbad3 : badSE (sigmaPE q3 e3) = false) (hbadS3 : badS (S1 * sigmaPE q2 e2 * sigmaPE q3 e3) = false)
    (hΔ : Δ = 2 ∨ Δ = 6 ∨ Δ = 14 ∨ Δ = 18)
    (heq : S1 * sigmaPE q2 e2 * sigmaPE q3 e3 = 2 * (M1 * q2 ^ e2) * q3 ^ e3 + Δ)
    (hchk : checkTailQ2 M1 S1 q1 = true) :
    False := by
  set q2_start := max 53 (q1 + 2)
  have hq2_start_pos : 0 < q2_start := lt_of_lt_of_le (by omega) (le_max_left _ _)
  have hq2_start_le : q2_start ≤ q2 := max_le hq2_lo hq12
  have hq2_start_odd : Odd q2_start := by
    dsimp only [q2_start]
    rcases le_total 53 (q1 + 2) with h | h
    · rw [max_eq_right h]; rcases hq1o with ⟨k, rfl⟩; exact ⟨k + 1, by ring⟩
    · rw [max_eq_left h]; exact ⟨26, by norm_num⟩
  have hΔ_pos : 0 < Δ := by rcases hΔ with rfl | rfl | rfl | rfl <;> omega
  have hab : 2 * (M1 * q2 ^ e2 * q3 ^ e3) < S1 * sigmaPE q2 e2 * sigmaPE q3 e3 := by
    have : 2 * (M1 * q2 ^ e2 * q3 ^ e3) = 2 * (M1 * q2 ^ e2) * q3 ^ e3 := by ring
    omega
  have hcap : q2 ≤ (2 * S1 + 2 * M1 / q2_start) / (2 * M1 - S1) :=
    q2_le_2tail_cap hdef1 hq2_start_pos hq2_start_le (by omega) hq23 hab
  have hpar : (q2 - q2_start) % 2 = 0 := by
    rcases hq2o with ⟨a, rfl⟩
    rcases hq2_start_odd with ⟨b, hb⟩
    rw [hb]; omega
  simp only [checkTailQ2] at hchk
  exact checkQ2Blocks_sound hS1_gt18 he2 he3 hq2p hq3p hq3o hq2_lo hq3_lo hq23
    hlt hdef2 hbad2 hbadS2 hbad3 hbadS3 hΔ heq hcap hchk hq2_start_le hpar

private def checkE1Loop (M S q1 : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, pw1, _ => decide (¬ (M * pw1 * (q1 + 2) * (q1 + 4) < LIMIT))
  | k + 1, pw1, se1 =>
    if ¬ (M * pw1 * (q1 + 2) * (q1 + 4) < LIMIT) then true
    else
      (if badSE se1 || badS (S * se1) || !decide (S * se1 < 2 * (M * pw1)) then true
       else checkTailQ2 (M * pw1) (S * se1) q1) &&
      checkE1Loop M S q1 k (pw1 * q1) (se1 + pw1 * q1)

private lemma checkE1Loop_sound {M S q1 q2 q3 e2 e3 Δ : ℕ}
    (hS_gt18 : 18 < S) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3)
    (hq1p : q1.Prime) (hq2p : q2.Prime) (hq3p : q3.Prime)
    (hq1o : Odd q1) (hq2o : Odd q2) (hq3o : Odd q3)
    (hq2_lo : 53 ≤ q2) (hq3_lo : 59 ≤ q3) (hq12 : q1 + 2 ≤ q2) (hq23 : q2 + 2 ≤ q3)
    (hΔ : Δ = 2 ∨ Δ = 6 ∨ Δ = 14 ∨ Δ = 18) :
    ∀ {k e0 : ℕ},
      checkE1Loop M S q1 k (q1 ^ e0) (sigmaPE q1 e0) = true →
      ∀ {e1 : ℕ}, e0 ≤ e1 →
        M * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 < LIMIT →
        S * sigmaPE q1 e1 < 2 * (M * q1 ^ e1) →
        S * sigmaPE q1 e1 * sigmaPE q2 e2 < 2 * (M * q1 ^ e1 * q2 ^ e2) →
        badSE (sigmaPE q1 e1) = false → badS (S * sigmaPE q1 e1) = false →
        badSE (sigmaPE q2 e2) = false → badS (S * sigmaPE q1 e1 * sigmaPE q2 e2) = false →
        badSE (sigmaPE q3 e3) = false → badS (S * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3) = false →
        S * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 =
          2 * (M * q1 ^ e1 * q2 ^ e2) * q3 ^ e3 + Δ →
        False
  | 0, e0, hchk, e1, he0, hlt, _, _, _, _, _, _, _, _, _ => by
    simp only [checkE1Loop, decide_eq_true_eq] at hchk
    have hpow1 : q1 ^ e0 ≤ q1 ^ e1 := Nat.pow_le_pow_right hq1p.pos he0
    have hq2_ge : q1 + 2 ≤ q2 ^ e2 := le_trans hq12 (base_le_pow hq2p.pos he2)
    have hq3_ge : q1 + 4 ≤ q3 ^ e3 := le_trans (by omega) (base_le_pow hq3p.pos he3)
    have hle : M * q1 ^ e0 * (q1 + 2) * (q1 + 4) ≤ M * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left M hpow1) hq2_ge) hq3_ge
    omega
  | k + 1, e0, hchk, e1, he0, hlt, hdef1, hdef2, hbad1, hbadS1, hbad2, hbadS2, hbad3, hbadS3, heq => by
    have hlt0 : M * q1 ^ e0 * (q1 + 2) * (q1 + 4) < LIMIT := by
      have hpow1 : q1 ^ e0 ≤ q1 ^ e1 := Nat.pow_le_pow_right hq1p.pos he0
      have hq2_ge : q1 + 2 ≤ q2 ^ e2 := le_trans hq12 (base_le_pow hq2p.pos he2)
      have hq3_ge : q1 + 4 ≤ q3 ^ e3 := le_trans (by omega) (base_le_pow hq3p.pos he3)
      have hle : M * q1 ^ e0 * (q1 + 2) * (q1 + 4) ≤ M * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left M hpow1) hq2_ge) hq3_ge
      omega
    simp only [checkE1Loop, hlt0, not_true_eq_false, ite_false, Bool.and_eq_true] at hchk
    by_cases hcur : e1 = e0
    · subst hcur
      have h1 := hchk.1
      simp only [hbad1, hbadS1, hdef1, decide_true, Bool.not_true, Bool.or_self,
        Bool.false_eq_true, ite_false] at h1
      have hS1_gt18 : 18 < S * sigmaPE q1 e1 := by
        have := Nat.mul_le_mul_left S (Nat.succ_le_of_lt (sigmaPE_pos q1 e1))
        omega
      exact checkTailQ2_sound hdef1 hS1_gt18 he2 he3 hq1o hq2p hq3p hq2o hq3o
        hq2_lo hq3_lo hq12 hq23 hlt hdef2 hbad2 hbadS2 hbad3 hbadS3 hΔ heq h1
    · have hnext : e0 + 1 ≤ e1 := by omega
      have hstep : q1 ^ e0 * q1 = q1 ^ (e0 + 1) := (pow_succ q1 e0).symm
      rw [hstep] at hchk
      exact checkE1Loop_sound hS_gt18 he2 he3 hq1p hq2p hq3p hq1o hq2o hq3o
        hq2_lo hq3_lo hq12 hq23 hΔ hchk.2 hnext hlt
        hdef1 hdef2 hbad1 hbadS1 hbad2 hbadS2 hbad3 hbadS3 heq

private def checkQ1One (M S q1 : ℕ) : Bool :=
  if q1 % 3 == 0 || q1 % 5 == 0 || q1 % 7 == 0 || q1 % 11 == 0 ||
     q1 % 13 == 0 || q1 % 17 == 0 || q1 % 19 == 0 || q1 % 23 == 0 then true
  else checkE1Loop M S q1 6 q1 (q1 + 1)

private lemma checkQ1One_sound {M S q1 q2 q3 e1 e2 e3 Δ : ℕ}
    (hS_gt18 : 18 < S) (he1 : 1 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3)
    (hq1p : q1.Prime) (hq2p : q2.Prime) (hq3p : q3.Prime)
    (hq1o : Odd q1) (hq2o : Odd q2) (hq3o : Odd q3)
    (hq1_lo : 47 ≤ q1) (hq2_lo : 53 ≤ q2) (hq3_lo : 59 ≤ q3)
    (hq12 : q1 + 2 ≤ q2) (hq23 : q2 + 2 ≤ q3)
    (hlt : M * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 < LIMIT)
    (hdef1 : S * sigmaPE q1 e1 < 2 * (M * q1 ^ e1))
    (hdef2 : S * sigmaPE q1 e1 * sigmaPE q2 e2 < 2 * (M * q1 ^ e1 * q2 ^ e2))
    (hbad1 : badSE (sigmaPE q1 e1) = false) (hbadS1 : badS (S * sigmaPE q1 e1) = false)
    (hbad2 : badSE (sigmaPE q2 e2) = false) (hbadS2 : badS (S * sigmaPE q1 e1 * sigmaPE q2 e2) = false)
    (hbad3 : badSE (sigmaPE q3 e3) = false) (hbadS3 : badS (S * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3) = false)
    (hΔ : Δ = 2 ∨ Δ = 6 ∨ Δ = 14 ∨ Δ = 18)
    (heq : S * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 =
      2 * (M * q1 ^ e1 * q2 ^ e2) * q3 ^ e3 + Δ)
    (hchk : checkQ1One M S q1 = true) :
    False := by
  have hm3 : (q1 % 3 == 0) = false := beq_eq_false_iff_ne.mpr (prime_mod_ne_zero hq1p (by omega) (by omega))
  have hm5 : (q1 % 5 == 0) = false := beq_eq_false_iff_ne.mpr (prime_mod_ne_zero hq1p (by omega) (by omega))
  have hm7 : (q1 % 7 == 0) = false := beq_eq_false_iff_ne.mpr (prime_mod_ne_zero hq1p (by omega) (by omega))
  have hm11 : (q1 % 11 == 0) = false := beq_eq_false_iff_ne.mpr (prime_mod_ne_zero hq1p (by omega) (by omega))
  have hm13 : (q1 % 13 == 0) = false := beq_eq_false_iff_ne.mpr (prime_mod_ne_zero hq1p (by omega) (by omega))
  have hm17 : (q1 % 17 == 0) = false := beq_eq_false_iff_ne.mpr (prime_mod_ne_zero hq1p (by omega) (by omega))
  have hm19 : (q1 % 19 == 0) = false := beq_eq_false_iff_ne.mpr (prime_mod_ne_zero hq1p (by omega) (by omega))
  have hm23 : (q1 % 23 == 0) = false := beq_eq_false_iff_ne.mpr (prime_mod_ne_zero hq1p (by omega) (by omega))
  simp only [checkQ1One, hm3, hm5, hm7, hm11, hm13, hm17, hm19, hm23,
    Bool.or_false, Bool.false_eq_true, ite_false] at hchk
  have hchk' : checkE1Loop M S q1 6 (q1 ^ 1) (sigmaPE q1 1) = true := by
    rwa [pow_one, sigmaPE_one]
  exact checkE1Loop_sound hS_gt18 he2 he3 hq1p hq2p hq3p hq1o hq2o hq3o
    hq2_lo hq3_lo hq12 hq23 hΔ hchk' he1 hlt
    hdef1 hdef2 hbad1 hbadS1 hbad2 hbadS2 hbad3 hbadS3 heq

private def checkQ1Run (M S q1_cap : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | n + 1, q1 =>
    if decide (q1_cap < q1) then true
    else checkQ1One M S q1 && checkQ1Run M S q1_cap n (q1 + 2)

private lemma checkQ1Run_sound {M S q1_cap q1 q2 q3 e1 e2 e3 Δ : ℕ}
    (hS_gt18 : 18 < S) (he1 : 1 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3)
    (hq1p : q1.Prime) (hq2p : q2.Prime) (hq3p : q3.Prime)
    (hq1o : Odd q1) (hq2o : Odd q2) (hq3o : Odd q3)
    (hq1_lo : 47 ≤ q1) (hq2_lo : 53 ≤ q2) (hq3_lo : 59 ≤ q3)
    (hq12 : q1 + 2 ≤ q2) (hq23 : q2 + 2 ≤ q3)
    (hlt : M * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 < LIMIT)
    (hdef1 : S * sigmaPE q1 e1 < 2 * (M * q1 ^ e1))
    (hdef2 : S * sigmaPE q1 e1 * sigmaPE q2 e2 < 2 * (M * q1 ^ e1 * q2 ^ e2))
    (hbad1 : badSE (sigmaPE q1 e1) = false) (hbadS1 : badS (S * sigmaPE q1 e1) = false)
    (hbad2 : badSE (sigmaPE q2 e2) = false) (hbadS2 : badS (S * sigmaPE q1 e1 * sigmaPE q2 e2) = false)
    (hbad3 : badSE (sigmaPE q3 e3) = false) (hbadS3 : badS (S * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3) = false)
    (hΔ : Δ = 2 ∨ Δ = 6 ∨ Δ = 14 ∨ Δ = 18)
    (heq : S * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 =
      2 * (M * q1 ^ e1 * q2 ^ e2) * q3 ^ e3 + Δ)
    (hcap : q1 ≤ q1_cap) :
    ∀ {n q0 : ℕ},
      checkQ1Run M S q1_cap n q0 = true →
      q0 ≤ q1 → q1 < q0 + 2 * n → (q1 - q0) % 2 = 0 → False
  | 0, _, _, _, hlt', _ => by omega
  | n + 1, q0, hchk, hle, hlt', hpar => by
    have hq0_cap : ¬ q1_cap < q0 := by omega
    simp only [checkQ1Run, hq0_cap, decide_false, Bool.false_eq_true, ite_false,
      Bool.and_eq_true] at hchk
    by_cases hcur : q1 = q0
    · subst hcur
      exact checkQ1One_sound hS_gt18 he1 he2 he3 hq1p hq2p hq3p hq1o hq2o hq3o
        hq1_lo hq2_lo hq3_lo hq12 hq23 hlt hdef1 hdef2
        hbad1 hbadS1 hbad2 hbadS2 hbad3 hbadS3 hΔ heq hchk.1
    · exact checkQ1Run_sound hS_gt18 he1 he2 he3 hq1p hq2p hq3p hq1o hq2o hq3o
        hq1_lo hq2_lo hq3_lo hq12 hq23 hlt hdef1 hdef2
        hbad1 hbadS1 hbad2 hbadS2 hbad3 hbadS3 hΔ heq hcap hchk.2
        (by omega) (by omega) (by omega)

private def checkPrefix (M S : ℕ) : Bool :=
  checkQ1Run M S 101 28 47

private def checkExpLoop (p rem_min : ℕ) (cont : ℕ → ℕ → Bool) :
    ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, M, _, pw, _ => decide (¬ (M * pw * rem_min < LIMIT))
  | k + 1, M, S, pw, se =>
    if ¬ (M * pw * rem_min < LIMIT) then true
    else
      (if badSE se || badS (S * se) || !decide (S * se < 2 * (M * pw)) then true
       else cont (M * pw) (S * se)) &&
      checkExpLoop p rem_min cont k M S (pw * p) (se + pw * p)

private lemma checkExpLoop_extract {p rem_min : ℕ} {cont : ℕ → ℕ → Bool}
    (hp : 1 ≤ p) {M S : ℕ} :
    ∀ {k e0 : ℕ},
      checkExpLoop p rem_min cont k M S (p ^ e0) (sigmaPE p e0) = true →
      ∀ {e : ℕ}, e0 ≤ e → M * p ^ e * rem_min < LIMIT →
        S * sigmaPE p e < 2 * (M * p ^ e) →
        badSE (sigmaPE p e) = false → badS (S * sigmaPE p e) = false →
        cont (M * p ^ e) (S * sigmaPE p e) = true
  | 0, e0, hchk, e, he0, hlt, _, _, _ => by
    simp only [checkExpLoop, decide_eq_true_eq] at hchk
    have hle : M * p ^ e0 * rem_min ≤ M * p ^ e * rem_min :=
      Nat.mul_le_mul_right rem_min (Nat.mul_le_mul_left M (Nat.pow_le_pow_right hp he0))
    omega
  | k + 1, e0, hchk, e, he0, hlt, hdef, hbad, hbadS => by
    have hlt0 : M * p ^ e0 * rem_min < LIMIT := by
      have hle : M * p ^ e0 * rem_min ≤ M * p ^ e * rem_min :=
        Nat.mul_le_mul_right rem_min (Nat.mul_le_mul_left M (Nat.pow_le_pow_right hp he0))
      omega
    simp only [checkExpLoop, hlt0, not_true_eq_false, ite_false, Bool.and_eq_true] at hchk
    by_cases hcur : e = e0
    · subst hcur
      have h1 := hchk.1
      simp only [hbad, hbadS, hdef, decide_true, Bool.not_true, Bool.or_self,
        Bool.false_eq_true, ite_false] at h1
      exact h1
    · have hnext : e0 + 1 ≤ e := by omega
      have hstep : p ^ e0 * p = p ^ (e0 + 1) := (pow_succ p e0).symm
      rw [hstep] at hchk
      exact checkExpLoop_extract hp hchk.2 hnext hlt hdef hbad hbadS

private lemma checkExpLoop_extract_one {p rem_min : ℕ} {cont : ℕ → ℕ → Bool}
    (hp : 1 ≤ p) {M S : ℕ} {k : ℕ}
    (hchk : checkExpLoop p rem_min cont k M S p (p + 1) = true)
    {e : ℕ} (he : 1 ≤ e) (hlt : M * p ^ e * rem_min < LIMIT)
    (hdef : S * sigmaPE p e < 2 * (M * p ^ e))
    (hbad : badSE (sigmaPE p e) = false) (hbadS : badS (S * sigmaPE p e) = false) :
    cont (M * p ^ e) (S * sigmaPE p e) = true := by
  have hchk' : checkExpLoop p rem_min cont k M S (p ^ 1) (sigmaPE p 1) = true := by
    rwa [pow_one, sigmaPE_one]
  exact checkExpLoop_extract hp hchk' he hlt hdef hbad hbadS

private def checkFrom31 (M23 S23 : ℕ) : Bool :=
  checkExpLoop 31 6319667 (fun M31 S31 =>
    checkExpLoop 43 146969 checkPrefix 8 M31 S31 43 44)
    8 M23 S23 31 32

private def checkFrom23 (M19 S19 : ℕ) : Bool :=
  checkExpLoop 23 195909677 checkFrom31 8 M19 S19 23 24

-- 3 balanced kernel-checked shards (5,942 total checkQ3 calls; max 2,683/shard)
private lemma cert_b1_c1 :
    checkFrom31 (189 * 19 * 23) (320 * 20 * 24) = true := by
  decide +kernel

private lemma cert_b1_c2p :
    checkExpLoop 23 195909677 checkFrom31 8 (189 * 19) (320 * 20) 529 553 = true := by
  decide +kernel

private lemma cert_b2p :
    checkExpLoop 19 4505922571 checkFrom23 8 189 320 361 381 = true := by
  decide +kernel

private lemma close_e7_one_small_q1
    {e19 e23 e31 e43 e1 e2 e3 q1 q2 q3 Δ : ℕ}
    (he19 : 1 ≤ e19) (he23 : 1 ≤ e23) (he31 : 1 ≤ e31) (he43 : 1 ≤ e43)
    (he1 : 1 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3)
    (hq1p : q1.Prime) (hq2p : q2.Prime) (hq3p : q3.Prime)
    (hq1o : Odd q1) (hq2o : Odd q2) (hq3o : Odd q3)
    (hq1_lo : 47 ≤ q1) (hq1_hi : q1 ≤ 101) (hq2_lo : 53 ≤ q2) (hq3_lo : 59 ≤ q3)
    (hq12 : q1 + 2 ≤ q2) (hq23 : q2 + 2 ≤ q3)
    (hn_lt : 189 * 19 ^ e19 * 23 ^ e23 * 31 ^ e31 * 43 ^ e43 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 < LIMIT)
    (hdef19 : 320 * sigmaPE 19 e19 < 2 * (189 * 19 ^ e19))
    (hdef23 : 320 * sigmaPE 19 e19 * sigmaPE 23 e23 < 2 * (189 * 19 ^ e19 * 23 ^ e23))
    (hdef31 : 320 * sigmaPE 19 e19 * sigmaPE 23 e23 * sigmaPE 31 e31 <
      2 * (189 * 19 ^ e19 * 23 ^ e23 * 31 ^ e31))
    (hdef43 : 320 * sigmaPE 19 e19 * sigmaPE 23 e23 * sigmaPE 31 e31 * sigmaPE 43 e43 <
      2 * (189 * 19 ^ e19 * 23 ^ e23 * 31 ^ e31 * 43 ^ e43))
    (hdef1 : 320 * sigmaPE 19 e19 * sigmaPE 23 e23 * sigmaPE 31 e31 * sigmaPE 43 e43 * sigmaPE q1 e1 <
      2 * (189 * 19 ^ e19 * 23 ^ e23 * 31 ^ e31 * 43 ^ e43 * q1 ^ e1))
    (hdef2 : 320 * sigmaPE 19 e19 * sigmaPE 23 e23 * sigmaPE 31 e31 * sigmaPE 43 e43 * sigmaPE q1 e1 *
      sigmaPE q2 e2 < 2 * (189 * 19 ^ e19 * 23 ^ e23 * 31 ^ e31 * 43 ^ e43 * q1 ^ e1 * q2 ^ e2))
    (hb19 : badSE (sigmaPE 19 e19) = false) (hbS19 : badS (320 * sigmaPE 19 e19) = false)
    (hb23 : badSE (sigmaPE 23 e23) = false) (hbS23 : badS (320 * sigmaPE 19 e19 * sigmaPE 23 e23) = false)
    (hb31 : badSE (sigmaPE 31 e31) = false)
    (hbS31 : badS (320 * sigmaPE 19 e19 * sigmaPE 23 e23 * sigmaPE 31 e31) = false)
    (hb43 : badSE (sigmaPE 43 e43) = false)
    (hbS43 : badS (320 * sigmaPE 19 e19 * sigmaPE 23 e23 * sigmaPE 31 e31 * sigmaPE 43 e43) = false)
    (hb1 : badSE (sigmaPE q1 e1) = false)
    (hbS1 : badS (320 * sigmaPE 19 e19 * sigmaPE 23 e23 * sigmaPE 31 e31 * sigmaPE 43 e43 * sigmaPE q1 e1) = false)
    (hb2 : badSE (sigmaPE q2 e2) = false)
    (hbS2 : badS (320 * sigmaPE 19 e19 * sigmaPE 23 e23 * sigmaPE 31 e31 * sigmaPE 43 e43 * sigmaPE q1 e1 *
      sigmaPE q2 e2) = false)
    (hb3 : badSE (sigmaPE q3 e3) = false)
    (hbS3 : badS (320 * sigmaPE 19 e19 * sigmaPE 23 e23 * sigmaPE 31 e31 * sigmaPE 43 e43 * sigmaPE q1 e1 *
      sigmaPE q2 e2 * sigmaPE q3 e3) = false)
    (hΔ : Δ = 2 ∨ Δ = 6 ∨ Δ = 14 ∨ Δ = 18)
    (heq : 320 * sigmaPE 19 e19 * sigmaPE 23 e23 * sigmaPE 31 e31 * sigmaPE 43 e43 *
      sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 =
      2 * (189 * 19 ^ e19 * 23 ^ e23 * 31 ^ e31 * 43 ^ e43 * q1 ^ e1 * q2 ^ e2) * q3 ^ e3 + Δ) :
    False := by
  have hp23_le : 23 ≤ 23 ^ e23 := base_le_pow (by omega) he23
  have hp31_le : 31 ≤ 31 ^ e31 := base_le_pow (by omega) he31
  have hp43_le : 43 ≤ 43 ^ e43 := base_le_pow (by omega) he43
  have hpq1_le : 47 ≤ q1 ^ e1 := le_trans hq1_lo (base_le_pow hq1p.pos he1)
  have hpq2_le : 53 ≤ q2 ^ e2 := le_trans hq2_lo (base_le_pow hq2p.pos he2)
  have hpq3_le : 59 ≤ q3 ^ e3 := le_trans hq3_lo (base_le_pow hq3p.pos he3)
  have hrem43 : 146969 ≤ q1 ^ e1 * q2 ^ e2 * q3 ^ e3 :=
    le_trans (by norm_num) (Nat.mul_le_mul (Nat.mul_le_mul hpq1_le hpq2_le) hpq3_le)
  have hrem31 : 6319667 ≤ 43 ^ e43 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 := by
    have m := Nat.mul_le_mul hp43_le hrem43
    have h1 : 43 * 146969 = 6319667 := by norm_num
    have h2 : 43 ^ e43 * (q1 ^ e1 * q2 ^ e2 * q3 ^ e3) = 43 ^ e43 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 := by ring
    rw [← h1, ← h2]; exact m
  have hrem23 : 195909677 ≤ 31 ^ e31 * 43 ^ e43 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 := by
    have m := Nat.mul_le_mul hp31_le hrem31
    have h1 : 31 * 6319667 = 195909677 := by norm_num
    have h2 : 31 ^ e31 * (43 ^ e43 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) =
        31 ^ e31 * 43 ^ e43 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 := by ring
    rw [← h1, ← h2]; exact m
  have hrem19 : 4505922571 ≤ 23 ^ e23 * 31 ^ e31 * 43 ^ e43 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 := by
    have m := Nat.mul_le_mul hp23_le hrem23
    have h1 : 23 * 195909677 = 4505922571 := by norm_num
    have h2 : 23 ^ e23 * (31 ^ e31 * 43 ^ e43 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) =
        23 ^ e23 * 31 ^ e31 * 43 ^ e43 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 := by ring
    rw [← h1, ← h2]; exact m
  have hlt19 : 189 * 19 ^ e19 * 4505922571 < LIMIT := by
    have m := Nat.mul_le_mul_left (189 * 19 ^ e19) hrem19
    have h2 : 189 * 19 ^ e19 * (23 ^ e23 * 31 ^ e31 * 43 ^ e43 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) =
        189 * 19 ^ e19 * 23 ^ e23 * 31 ^ e31 * 43 ^ e43 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 := by ring
    exact lt_of_le_of_lt (h2 ▸ m) hn_lt
  have hlt23 : 189 * 19 ^ e19 * 23 ^ e23 * 195909677 < LIMIT := by
    have m := Nat.mul_le_mul_left (189 * 19 ^ e19 * 23 ^ e23) hrem23
    have h2 : 189 * 19 ^ e19 * 23 ^ e23 * (31 ^ e31 * 43 ^ e43 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) =
        189 * 19 ^ e19 * 23 ^ e23 * 31 ^ e31 * 43 ^ e43 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 := by ring
    exact lt_of_le_of_lt (h2 ▸ m) hn_lt
  have hlt31 : 189 * 19 ^ e19 * 23 ^ e23 * 31 ^ e31 * 6319667 < LIMIT := by
    have m := Nat.mul_le_mul_left (189 * 19 ^ e19 * 23 ^ e23 * 31 ^ e31) hrem31
    have h2 : 189 * 19 ^ e19 * 23 ^ e23 * 31 ^ e31 * (43 ^ e43 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) =
        189 * 19 ^ e19 * 23 ^ e23 * 31 ^ e31 * 43 ^ e43 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 := by ring
    exact lt_of_le_of_lt (h2 ▸ m) hn_lt
  have hlt43 : 189 * 19 ^ e19 * 23 ^ e23 * 31 ^ e31 * 43 ^ e43 * 146969 < LIMIT := by
    have m := Nat.mul_le_mul_left (189 * 19 ^ e19 * 23 ^ e23 * 31 ^ e31 * 43 ^ e43) hrem43
    have h2 : 189 * 19 ^ e19 * 23 ^ e23 * 31 ^ e31 * 43 ^ e43 * (q1 ^ e1 * q2 ^ e2 * q3 ^ e3) =
        189 * 19 ^ e19 * 23 ^ e23 * 31 ^ e31 * 43 ^ e43 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 := by ring
    exact lt_of_le_of_lt (h2 ▸ m) hn_lt
  have hchk31 :
      checkFrom31 (189 * 19 ^ e19 * 23 ^ e23) (320 * sigmaPE 19 e19 * sigmaPE 23 e23) = true := by
    by_cases hb1' : e19 = 1
    · subst hb1'
      rw [pow_one] at hlt23 hdef23 ⊢
      rw [sigmaPE_one] at hdef23 hbS23 ⊢
      by_cases hc1' : e23 = 1
      · subst hc1'; rw [pow_one, sigmaPE_one]; exact cert_b1_c1
      · have h23_2 : (23 : ℕ) ^ 2 = 529 := by norm_num
        have hs23_2 : sigmaPE 23 2 = 553 := by decide
        have h := cert_b1_c2p; rw [← h23_2, ← hs23_2] at h
        exact checkExpLoop_extract (by omega) h (by omega) hlt23 hdef23 hb23 hbS23
    · have h19_2 : (19 : ℕ) ^ 2 = 361 := by norm_num
      have hs19_2 : sigmaPE 19 2 = 381 := by decide
      have h := cert_b2p; rw [← h19_2, ← hs19_2] at h
      have hc23 := checkExpLoop_extract (by omega) h (by omega) hlt19 hdef19 hb19 hbS19
      simp only [checkFrom23] at hc23
      exact checkExpLoop_extract_one (by omega) hc23 he23 hlt23 hdef23 hb23 hbS23
  simp only [checkFrom31] at hchk31
  have hc31 := checkExpLoop_extract_one (by omega) hchk31 he31 hlt31 hdef31 hb31 hbS31
  have hc43 := checkExpLoop_extract_one (by omega) hc31 he43 hlt43 hdef43 hb43 hbS43
  have hS43_gt18 :
      18 < 320 * sigmaPE 19 e19 * sigmaPE 23 e23 * sigmaPE 31 e31 * sigmaPE 43 e43 := by
    have h1 := sigmaPE_pos 19 e19; have h2 := sigmaPE_pos 23 e23
    have h3 := sigmaPE_pos 31 e31; have h4 := sigmaPE_pos 43 e43
    have hp : 0 < sigmaPE 19 e19 * sigmaPE 23 e23 * sigmaPE 31 e31 * sigmaPE 43 e43 := by positivity
    have hmul := Nat.mul_le_mul_left 320 (Nat.succ_le_of_lt hp)
    have he : 320 * (sigmaPE 19 e19 * sigmaPE 23 e23 * sigmaPE 31 e31 * sigmaPE 43 e43) =
        320 * sigmaPE 19 e19 * sigmaPE 23 e23 * sigmaPE 31 e31 * sigmaPE 43 e43 := by ring
    omega
  have hpar : (q1 - 47) % 2 = 0 := by rcases hq1o with ⟨k, rfl⟩; omega
  simp only [checkPrefix] at hc43
  exact checkQ1Run_sound hS43_gt18 he1 he2 he3 hq1p hq2p hq3p hq1o hq2o hq3o
    hq1_lo hq2_lo hq3_lo hq12 hq23 hn_lt hdef1 hdef2
    hb1 hbS1 hb2 hbS2 hb3 hbS3 hΔ heq hq1_hi hc43 hq1_lo (by omega) hpar

/- ### Part 5: Main `H1` implication proof -/

private lemma h1_proof : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R3_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1.H1 := by
  intro hprem xs ys ⟨hxs, hys, hylen⟩ hpw
  dsimp only
  intro hn_lt hw hdef
  rcases xs with _ | ⟨x3, _ | ⟨x7, _ | ⟨x19, _ | ⟨x23, _ | ⟨x31, _ | ⟨x43, _ | _⟩⟩⟩⟩⟩⟩
  all_goals try (simp at hxs; done)
  simp only [List.forall₂_cons, List.forall₂_nil_left_iff, and_true] at hxs
  rcases hxs with ⟨⟨hx3p, h3eq, hx3ge, h3fix⟩, ⟨hx7p, h7eq, he7, _⟩, ⟨hx19p, h19eq, he19, _⟩,
    ⟨hx23p, h23eq, he23, _⟩, ⟨hx31p, h31eq, he31, _⟩, ⟨hx43p, h43eq, he43, _⟩⟩
  rcases ys with _ | ⟨y1, ys1⟩; · simp at hylen
  rcases ys1 with _ | ⟨y2, ys2⟩; · simp at hylen
  rcases ys2 with _ | ⟨y3, ys3⟩; · simp at hylen
  rcases ys3 with _ | ⟨_, _⟩; swap; · simp at hylen
  simp only [List.foldr] at hys
  rcases hys with ⟨hq1_45, hq1_gt2, hq1p, hq1o, he1, hq12, hq2_gt2, hq2p, hq2o, he2,
    hq23, hq3_gt2, hq3p, hq3o, he3, _⟩
  -- Case 1: e7 = 1 ∧ 103 ≤ y1.1 -> delegate directly to premise hprem!
  by_cases hprem_case : x7.2 = 1 ∧ 103 ≤ y1.1
  · rcases hprem_case with ⟨he7_1, hq1_103⟩
    have hxs' : List.Forall₂
        (fun s x => x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2))
        [(3,3,true),(7,1,true),(19,1,false),(23,1,false),(31,1,false),(43,1,false)]
        [x3, x7, x19, x23, x31, x43] := by
      simp only [List.forall₂_cons, List.forall₂_nil_left_iff, and_true]
      exact ⟨⟨hx3p, h3eq, hx3ge, h3fix⟩, ⟨hx7p, h7eq, he7, fun _ => he7_1.symm⟩,
        ⟨hx19p, h19eq, he19, by simp⟩, ⟨hx23p, h23eq, he23, by simp⟩,
        ⟨hx31p, h31eq, he31, by simp⟩, ⟨hx43p, h43eq, he43, by simp⟩⟩
    have hys' : ([y1, y2, y3].foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) 103) := by
      simp only [List.foldr]
      exact ⟨hq1_103, hq1_gt2, hq1p, hq1o, he1, hq12, hq2_gt2, hq2p, hq2o, he2,
        hq23, hq3_gt2, hq3p, hq3o, he3, trivial⟩
    exact hprem [x3, x7, x19, x23, x31, x43] [y1, y2, y3] ⟨hxs', hys', hylen⟩ hpw hn_lt hw hdef
  -- Remaining cases: rewrite n explicitly
  have hq1_47 : 47 ≤ y1.1 := by
    have hne45 : y1.1 ≠ 45 := by intro h; rw [h] at hq1p; exact absurd hq1p (by norm_num)
    rcases hq1o with ⟨k, hk⟩; omega
  have hq2_53 : 53 ≤ y2.1 := by
    have hne49 : y2.1 ≠ 49 := by intro h; rw [h] at hq2p; exact absurd hq2p (by norm_num)
    have hne51 : y2.1 ≠ 51 := by intro h; rw [h] at hq2p; exact absurd hq2p (by norm_num)
    rcases hq2o with ⟨k, hk⟩; omega
  have hq3_59 : 59 ≤ y3.1 := by
    have hne55 : y3.1 ≠ 55 := by intro h; rw [h] at hq3p; exact absurd hq3p (by norm_num)
    have hne57 : y3.1 ≠ 57 := by intro h; rw [h] at hq3p; exact absurd hq3p (by norm_num)
    rcases hq3o with ⟨k, hk⟩; omega
  have h3e : x3.2 = 3 := (h3fix trivial).symm
  have hn_eq :
      (([x3, x7, x19, x23, x31, x43] ++ [y1, y2, y3]).map fun (p, e) => p ^ e).prod =
        27 * 7 ^ x7.2 * 19 ^ x19.2 * 23 ^ x23.2 * 31 ^ x31.2 * 43 ^ x43.2 *
        y1.1 ^ y1.2 * y2.1 ^ y2.2 * y3.1 ^ y3.2 := by
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one, ← h3eq, ← h7eq, ← h19eq, ← h23eq, ← h31eq,
      ← h43eq, h3e]
    ring
  rw [hn_eq] at hn_lt hw hdef
  -- Case 2: 3 ≤ x7.2 -> proper divisor 27*7^3*19*23*31*43 is already abundant!
  by_cases he7_ge3 : 3 ≤ x7.2
  · exact contra_e7_ge3 he7_ge3 he19 he23 he31 he43 he1 he2 he3 hq1p hq2p hq3p hq1_47 hdef
  -- Now x7.2 ∈ {1, 2}: compute sigma multiplicatively and isolate Δ ∈ {2, 6, 14, 18}
  have hp7 : Nat.Prime 7 := by norm_num
  have hp19 : Nat.Prime 19 := by norm_num
  have hp23 : Nat.Prime 23 := by norm_num
  have hp31 : Nat.Prime 31 := by norm_num
  have hp43 : Nat.Prime 43 := by norm_num
  let N0 := 27
  let N1 := N0 * 7 ^ x7.2
  let N2 := N1 * 19 ^ x19.2
  let N3 := N2 * 23 ^ x23.2
  let N4 := N3 * 31 ^ x31.2
  let N5 := N4 * 43 ^ x43.2
  let N6 := N5 * y1.1 ^ y1.2
  let N7 := N6 * y2.1 ^ y2.2
  let N8 := N7 * y3.1 ^ y3.2
  have hsig0 : ∑ d ∈ N0.divisors, d = 40 := by decide
  have hsig1 : ∑ d ∈ N1.divisors, d = 40 * sigmaPE 7 x7.2 := by
    rw [sum_divisors_mul_prime_pow hp7 (not_dvd_27 hp7 (by omega)) x7.2, hsig0]
  have hsig2 : ∑ d ∈ N2.divisors, d = 40 * sigmaPE 7 x7.2 * sigmaPE 19 x19.2 := by
    have hnd : ¬ 19 ∣ N1 := not_dvd_mul_of_not hp19 (not_dvd_27 hp19 (by omega))
      (not_dvd_prime_pow_of_ne hp19 hp7 (by omega) _)
    rw [sum_divisors_mul_prime_pow hp19 hnd x19.2, hsig1]
  have hsig3 : ∑ d ∈ N3.divisors, d = 40 * sigmaPE 7 x7.2 * sigmaPE 19 x19.2 * sigmaPE 23 x23.2 := by
    have hnd : ¬ 23 ∣ N2 := not_dvd_mul_of_not hp23
      (not_dvd_mul_of_not hp23 (not_dvd_27 hp23 (by omega)) (not_dvd_prime_pow_of_ne hp23 hp7 (by omega) _))
      (not_dvd_prime_pow_of_ne hp23 hp19 (by omega) _)
    rw [sum_divisors_mul_prime_pow hp23 hnd x23.2, hsig2]
  have hsig4 : ∑ d ∈ N4.divisors, d =
      40 * sigmaPE 7 x7.2 * sigmaPE 19 x19.2 * sigmaPE 23 x23.2 * sigmaPE 31 x31.2 := by
    have hnd : ¬ 31 ∣ N3 := not_dvd_mul_of_not hp31
      (not_dvd_mul_of_not hp31
        (not_dvd_mul_of_not hp31 (not_dvd_27 hp31 (by omega)) (not_dvd_prime_pow_of_ne hp31 hp7 (by omega) _))
        (not_dvd_prime_pow_of_ne hp31 hp19 (by omega) _))
      (not_dvd_prime_pow_of_ne hp31 hp23 (by omega) _)
    rw [sum_divisors_mul_prime_pow hp31 hnd x31.2, hsig3]
  have hsig5 : ∑ d ∈ N5.divisors, d =
      40 * sigmaPE 7 x7.2 * sigmaPE 19 x19.2 * sigmaPE 23 x23.2 * sigmaPE 31 x31.2 * sigmaPE 43 x43.2 := by
    have hnd : ¬ 43 ∣ N4 := not_dvd_mul_of_not hp43
      (not_dvd_mul_of_not hp43
        (not_dvd_mul_of_not hp43
          (not_dvd_mul_of_not hp43 (not_dvd_27 hp43 (by omega)) (not_dvd_prime_pow_of_ne hp43 hp7 (by omega) _))
          (not_dvd_prime_pow_of_ne hp43 hp19 (by omega) _))
        (not_dvd_prime_pow_of_ne hp43 hp23 (by omega) _))
      (not_dvd_prime_pow_of_ne hp43 hp31 (by omega) _)
    rw [sum_divisors_mul_prime_pow hp43 hnd x43.2, hsig4]
  have hsig6 : ∑ d ∈ N6.divisors, d =
      40 * sigmaPE 7 x7.2 * sigmaPE 19 x19.2 * sigmaPE 23 x23.2 * sigmaPE 31 x31.2 * sigmaPE 43 x43.2 *
      sigmaPE y1.1 y1.2 := by
    have hnd : ¬ y1.1 ∣ N5 := not_dvd_mul_of_not hq1p
      (not_dvd_mul_of_not hq1p
        (not_dvd_mul_of_not hq1p
          (not_dvd_mul_of_not hq1p
            (not_dvd_mul_of_not hq1p (not_dvd_27 hq1p (by omega)) (not_dvd_prime_pow_of_ne hq1p hp7 (by omega) _))
            (not_dvd_prime_pow_of_ne hq1p hp19 (by omega) _))
          (not_dvd_prime_pow_of_ne hq1p hp23 (by omega) _))
        (not_dvd_prime_pow_of_ne hq1p hp31 (by omega) _))
      (not_dvd_prime_pow_of_ne hq1p hp43 (by omega) _)
    rw [sum_divisors_mul_prime_pow hq1p hnd y1.2, hsig5]
  have hsig7 : ∑ d ∈ N7.divisors, d =
      40 * sigmaPE 7 x7.2 * sigmaPE 19 x19.2 * sigmaPE 23 x23.2 * sigmaPE 31 x31.2 * sigmaPE 43 x43.2 *
      sigmaPE y1.1 y1.2 * sigmaPE y2.1 y2.2 := by
    have hnd : ¬ y2.1 ∣ N6 := not_dvd_mul_of_not hq2p
      (not_dvd_mul_of_not hq2p
        (not_dvd_mul_of_not hq2p
          (not_dvd_mul_of_not hq2p
            (not_dvd_mul_of_not hq2p
              (not_dvd_mul_of_not hq2p (not_dvd_27 hq2p (by omega))
                (not_dvd_prime_pow_of_ne hq2p hp7 (by omega) _))
              (not_dvd_prime_pow_of_ne hq2p hp19 (by omega) _))
            (not_dvd_prime_pow_of_ne hq2p hp23 (by omega) _))
          (not_dvd_prime_pow_of_ne hq2p hp31 (by omega) _))
        (not_dvd_prime_pow_of_ne hq2p hp43 (by omega) _))
      (not_dvd_prime_pow_of_ne hq2p hq1p (by omega) _)
    rw [sum_divisors_mul_prime_pow hq2p hnd y2.2, hsig6]
  have hsig8 : ∑ d ∈ N8.divisors, d =
      40 * sigmaPE 7 x7.2 * sigmaPE 19 x19.2 * sigmaPE 23 x23.2 * sigmaPE 31 x31.2 * sigmaPE 43 x43.2 *
      sigmaPE y1.1 y1.2 * sigmaPE y2.1 y2.2 * sigmaPE y3.1 y3.2 := by
    have hnd : ¬ y3.1 ∣ N7 := not_dvd_mul_of_not hq3p
      (not_dvd_mul_of_not hq3p
        (not_dvd_mul_of_not hq3p
          (not_dvd_mul_of_not hq3p
            (not_dvd_mul_of_not hq3p
              (not_dvd_mul_of_not hq3p
                (not_dvd_mul_of_not hq3p (not_dvd_27 hq3p (by omega))
                  (not_dvd_prime_pow_of_ne hq3p hp7 (by omega) _))
                (not_dvd_prime_pow_of_ne hq3p hp19 (by omega) _))
              (not_dvd_prime_pow_of_ne hq3p hp23 (by omega) _))
            (not_dvd_prime_pow_of_ne hq3p hp31 (by omega) _))
          (not_dvd_prime_pow_of_ne hq3p hp43 (by omega) _))
        (not_dvd_prime_pow_of_ne hq3p hq1p (by omega) _))
      (not_dvd_prime_pow_of_ne hq3p hq2p (by omega) _)
    rw [sum_divisors_mul_prime_pow hq3p hnd y3.2, hsig7]
  have hq1_pos := hq1p.pos; have hq2_pos := hq2p.pos; have hq3_pos := hq3p.pos
  have hq3_gt1 : 1 < y3.1 ^ y3.2 := lt_of_lt_of_le (by omega) (base_le_pow hq3_pos he3)
  have hq2_gt1 : 1 < y2.1 ^ y2.2 := lt_of_lt_of_le (by omega) (base_le_pow hq2_pos he2)
  have hq1_gt1 : 1 < y1.1 ^ y1.2 := lt_of_lt_of_le (by omega) (base_le_pow hq1_pos he1)
  have h43_gt1 : 1 < 43 ^ x43.2 := lt_of_lt_of_le (by omega) (base_le_pow (by omega) he43)
  have h31_gt1 : 1 < 31 ^ x31.2 := lt_of_lt_of_le (by omega) (base_le_pow (by omega) he31)
  have h23_gt1 : 1 < 23 ^ x23.2 := lt_of_lt_of_le (by omega) (base_le_pow (by omega) he23)
  have hdef_N7 : 40 * sigmaPE 7 x7.2 * sigmaPE 19 x19.2 * sigmaPE 23 x23.2 * sigmaPE 31 x31.2 *
      sigmaPE 43 x43.2 * sigmaPE y1.1 y1.2 * sigmaPE y2.1 y2.2 <
      2 * (27 * 7 ^ x7.2 * 19 ^ x19.2 * 23 ^ x23.2 * 31 ^ x31.2 * 43 ^ x43.2 * y1.1 ^ y1.2 * y2.1 ^ y2.2) := by
    have hmem : N7 ∈ N8.properDivisors := proper_divisor_of_mul_gt1 (by positivity) hq3_gt1
    have h := deficient_to_sum_lt (hdef N7 hmem)
    rw [hsig7] at h; exact h
  rcases delta_in_set_of_box he7 he19 he23 he31 he43 he1 he2 he3 hq1p hq2p hq3p hq1o hq2o hq3o
      hq1_47 hq2_53 hq3_59 hq12 hq23 rfl hsig8 hdef_N7 hn_lt hw with ⟨Δ, hΔ, hdelta_raw⟩
  have hdelta : 40 * sigmaPE 7 x7.2 * sigmaPE 19 x19.2 * sigmaPE 23 x23.2 * sigmaPE 31 x31.2 *
      sigmaPE 43 x43.2 * sigmaPE y1.1 y1.2 * sigmaPE y2.1 y2.2 * sigmaPE y3.1 y3.2 = 2 * N8 + Δ := by
    rw [← hsig8]; exact hdelta_raw
  have hd19 : 19 ∣ N8 := dvd_trans (dvd_pow_self 19 (Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one he19)))
    ⟨27 * 7 ^ x7.2 * 23 ^ x23.2 * 31 ^ x31.2 * 43 ^ x43.2 * y1.1 ^ y1.2 * y2.1 ^ y2.2 * y3.1 ^ y3.2, by
      dsimp only [N8, N7, N6, N5, N4, N3, N2, N1, N0]; ring⟩
  -- Case 3: x7.2 = 2 -> 19 | sigmaPE 7 2 = 57 | sigma(n), impossible since 19 ∤ Δ!
  by_cases he7_2 : x7.2 = 2
  · have h19_57 : 19 ∣ sigmaPE 7 x7.2 := by rw [he7_2, sigmaPE_two]; exact ⟨3, by norm_num⟩
    have hse7_dvd : sigmaPE 7 x7.2 ∣ 40 * sigmaPE 7 x7.2 * sigmaPE 19 x19.2 * sigmaPE 23 x23.2 *
        sigmaPE 31 x31.2 * sigmaPE 43 x43.2 * sigmaPE y1.1 y1.2 * sigmaPE y2.1 y2.2 * sigmaPE y3.1 y3.2 :=
      ⟨40 * sigmaPE 19 x19.2 * sigmaPE 23 x23.2 * sigmaPE 31 x31.2 * sigmaPE 43 x43.2 *
        sigmaPE y1.1 y1.2 * sigmaPE y2.1 y2.2 * sigmaPE y3.1 y3.2, by ring⟩
    exact not_dvd_of_gt18 (by norm_num) hd19 hse7_dvd hΔ hdelta h19_57
  -- Case 4: x7.2 = 1 and y1.1 ≤ 101 -> 3 balanced shards!
  have he7_1 : x7.2 = 1 := by omega
  have hq1_hi : y1.1 ≤ 101 := by
    have hnot : ¬ 103 ≤ y1.1 := fun h => hprem_case ⟨he7_1, h⟩
    rcases hq1o with ⟨k, hk⟩; omega
  have hdef_N6 : 40 * sigmaPE 7 x7.2 * sigmaPE 19 x19.2 * sigmaPE 23 x23.2 * sigmaPE 31 x31.2 *
      sigmaPE 43 x43.2 * sigmaPE y1.1 y1.2 <
      2 * (27 * 7 ^ x7.2 * 19 ^ x19.2 * 23 ^ x23.2 * 31 ^ x31.2 * 43 ^ x43.2 * y1.1 ^ y1.2) := by
    have hmul_eq : N8 = N6 * (y2.1 ^ y2.2 * y3.1 ^ y3.2) := by dsimp only [N8, N7]; ring
    have hmem : N6 ∈ N8.properDivisors := by
      rw [hmul_eq]; exact proper_divisor_of_mul_gt1 (by positivity)
        (lt_of_lt_of_le hq2_gt1 (Nat.le_mul_of_pos_right _ (by positivity)))
    have h := deficient_to_sum_lt (hdef N6 hmem); rw [hsig6] at h; exact h
  have hdef_N5 : 40 * sigmaPE 7 x7.2 * sigmaPE 19 x19.2 * sigmaPE 23 x23.2 * sigmaPE 31 x31.2 *
      sigmaPE 43 x43.2 <
      2 * (27 * 7 ^ x7.2 * 19 ^ x19.2 * 23 ^ x23.2 * 31 ^ x31.2 * 43 ^ x43.2) := by
    have hmul_eq : N8 = N5 * (y1.1 ^ y1.2 * (y2.1 ^ y2.2 * y3.1 ^ y3.2)) := by dsimp only [N8, N7, N6]; ring
    have hmem : N5 ∈ N8.properDivisors := by
      rw [hmul_eq]; exact proper_divisor_of_mul_gt1 (by positivity)
        (lt_of_lt_of_le hq1_gt1 (Nat.le_mul_of_pos_right _ (by positivity)))
    have h := deficient_to_sum_lt (hdef N5 hmem); rw [hsig5] at h; exact h
  have hdef_N4 : 40 * sigmaPE 7 x7.2 * sigmaPE 19 x19.2 * sigmaPE 23 x23.2 * sigmaPE 31 x31.2 <
      2 * (27 * 7 ^ x7.2 * 19 ^ x19.2 * 23 ^ x23.2 * 31 ^ x31.2) := by
    have hmul_eq : N8 = N4 * (43 ^ x43.2 * (y1.1 ^ y1.2 * (y2.1 ^ y2.2 * y3.1 ^ y3.2))) := by
      dsimp only [N8, N7, N6, N5]; ring
    have hmem : N4 ∈ N8.properDivisors := by
      rw [hmul_eq]; exact proper_divisor_of_mul_gt1 (by positivity)
        (lt_of_lt_of_le h43_gt1 (Nat.le_mul_of_pos_right _ (by positivity)))
    have h := deficient_to_sum_lt (hdef N4 hmem); rw [hsig4] at h; exact h
  have hdef_N3 : 40 * sigmaPE 7 x7.2 * sigmaPE 19 x19.2 * sigmaPE 23 x23.2 <
      2 * (27 * 7 ^ x7.2 * 19 ^ x19.2 * 23 ^ x23.2) := by
    have hmul_eq : N8 = N3 * (31 ^ x31.2 * (43 ^ x43.2 * (y1.1 ^ y1.2 * (y2.1 ^ y2.2 * y3.1 ^ y3.2)))) := by
      dsimp only [N8, N7, N6, N5, N4]; ring
    have hmem : N3 ∈ N8.properDivisors := by
      rw [hmul_eq]; exact proper_divisor_of_mul_gt1 (by positivity)
        (lt_of_lt_of_le h31_gt1 (Nat.le_mul_of_pos_right _ (by positivity)))
    have h := deficient_to_sum_lt (hdef N3 hmem); rw [hsig3] at h; exact h
  have hdef_N2 : 40 * sigmaPE 7 x7.2 * sigmaPE 19 x19.2 <
      2 * (27 * 7 ^ x7.2 * 19 ^ x19.2) := by
    have hmul_eq : N8 = N2 * (23 ^ x23.2 * (31 ^ x31.2 * (43 ^ x43.2 * (y1.1 ^ y1.2 * (y2.1 ^ y2.2 * y3.1 ^ y3.2))))) := by
      dsimp only [N8, N7, N6, N5, N4, N3]; ring
    have hmem : N2 ∈ N8.properDivisors := by
      rw [hmul_eq]; exact proper_divisor_of_mul_gt1 (by positivity)
        (lt_of_lt_of_le h23_gt1 (Nat.le_mul_of_pos_right _ (by positivity)))
    have h := deficient_to_sum_lt (hdef N2 hmem); rw [hsig2] at h; exact h
  have hd23 : 23 ∣ N8 := dvd_trans (dvd_pow_self 23 (Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one he23)))
    ⟨27 * 7 ^ x7.2 * 19 ^ x19.2 * 31 ^ x31.2 * 43 ^ x43.2 * y1.1 ^ y1.2 * y2.1 ^ y2.2 * y3.1 ^ y3.2, by
      dsimp only [N8, N7, N6, N5, N4, N3, N2, N1, N0]; ring⟩
  have hd31 : 31 ∣ N8 := dvd_trans (dvd_pow_self 31 (Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one he31)))
    ⟨27 * 7 ^ x7.2 * 19 ^ x19.2 * 23 ^ x23.2 * 43 ^ x43.2 * y1.1 ^ y1.2 * y2.1 ^ y2.2 * y3.1 ^ y3.2, by
      dsimp only [N8, N7, N6, N5, N4, N3, N2, N1, N0]; ring⟩
  have hd43 : 43 ∣ N8 := dvd_trans (dvd_pow_self 43 (Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one he43)))
    ⟨27 * 7 ^ x7.2 * 19 ^ x19.2 * 23 ^ x23.2 * 31 ^ x31.2 * y1.1 ^ y1.2 * y2.1 ^ y2.2 * y3.1 ^ y3.2, by
      dsimp only [N8, N7, N6, N5, N4, N3, N2, N1, N0]; ring⟩
  have hd21 : 21 ∣ N8 := by
    have h7d : 7 ∣ 7 ^ x7.2 := dvd_pow_self 7 (Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one he7))
    rcases h7d with ⟨k7, hk7⟩
    refine ⟨9 * k7 * 19 ^ x19.2 * 23 ^ x23.2 * 31 ^ x31.2 * 43 ^ x43.2 * y1.1 ^ y1.2 * y2.1 ^ y2.2 * y3.1 ^ y3.2, ?_⟩
    dsimp only [N8, N7, N6, N5, N4, N3, N2, N1, N0]; rw [hk7]; ring
  have hd27 : 27 ∣ N8 :=
    ⟨7 ^ x7.2 * 19 ^ x19.2 * 23 ^ x23.2 * 31 ^ x31.2 * 43 ^ x43.2 * y1.1 ^ y1.2 * y2.1 ^ y2.2 * y3.1 ^ y3.2, by
      dsimp only [N8, N7, N6, N5, N4, N3, N2, N1, N0]; ring⟩
  have h189 : 27 * 7 ^ x7.2 = 189 := by rw [he7_1]; norm_num
  have h320 : 40 * sigmaPE 7 x7.2 = 320 := by rw [he7_1]; decide
  rw [h189] at hn_lt hdef_N2 hdef_N3 hdef_N4 hdef_N5 hdef_N6 hdef_N7
  rw [h320] at hdef_N2 hdef_N3 hdef_N4 hdef_N5 hdef_N6 hdef_N7 hdelta
  have hdelta_eq : 320 * sigmaPE 19 x19.2 * sigmaPE 23 x23.2 * sigmaPE 31 x31.2 * sigmaPE 43 x43.2 *
      sigmaPE y1.1 y1.2 * sigmaPE y2.1 y2.2 * sigmaPE y3.1 y3.2 =
      2 * (189 * 19 ^ x19.2 * 23 ^ x23.2 * 31 ^ x31.2 * 43 ^ x43.2 * y1.1 ^ y1.2 * y2.1 ^ y2.2) * y3.1 ^ y3.2 + Δ := by
    have hN8_eq : 2 * N8 = 2 * (189 * 19 ^ x19.2 * 23 ^ x23.2 * 31 ^ x31.2 * 43 ^ x43.2 *
        y1.1 ^ y1.2 * y2.1 ^ y2.2) * y3.1 ^ y3.2 := by
      dsimp only [N8, N7, N6, N5, N4, N3, N2, N1, N0]; rw [h189]; ring
    rw [hdelta, hN8_eq]
  have hb19 : badSE (sigmaPE 19 x19.2) = false := badSE_false_of_dvd hd19 hd23 hd31 hd43 hd21 hd27
    ⟨320 * sigmaPE 23 x23.2 * sigmaPE 31 x31.2 * sigmaPE 43 x43.2 * sigmaPE y1.1 y1.2 *
      sigmaPE y2.1 y2.2 * sigmaPE y3.1 y3.2, by ring⟩ hΔ hdelta
  have hbS19 : badS (320 * sigmaPE 19 x19.2) = false := badS_false_of_dvd hd21 hd27
    ⟨sigmaPE 23 x23.2 * sigmaPE 31 x31.2 * sigmaPE 43 x43.2 * sigmaPE y1.1 y1.2 *
      sigmaPE y2.1 y2.2 * sigmaPE y3.1 y3.2, by ring⟩ hΔ hdelta
  have hb23 : badSE (sigmaPE 23 x23.2) = false := badSE_false_of_dvd hd19 hd23 hd31 hd43 hd21 hd27
    ⟨320 * sigmaPE 19 x19.2 * sigmaPE 31 x31.2 * sigmaPE 43 x43.2 * sigmaPE y1.1 y1.2 *
      sigmaPE y2.1 y2.2 * sigmaPE y3.1 y3.2, by ring⟩ hΔ hdelta
  have hbS23 : badS (320 * sigmaPE 19 x19.2 * sigmaPE 23 x23.2) = false := badS_false_of_dvd hd21 hd27
    ⟨sigmaPE 31 x31.2 * sigmaPE 43 x43.2 * sigmaPE y1.1 y1.2 * sigmaPE y2.1 y2.2 * sigmaPE y3.1 y3.2, by ring⟩
    hΔ hdelta
  have hb31 : badSE (sigmaPE 31 x31.2) = false := badSE_false_of_dvd hd19 hd23 hd31 hd43 hd21 hd27
    ⟨320 * sigmaPE 19 x19.2 * sigmaPE 23 x23.2 * sigmaPE 43 x43.2 * sigmaPE y1.1 y1.2 *
      sigmaPE y2.1 y2.2 * sigmaPE y3.1 y3.2, by ring⟩ hΔ hdelta
  have hbS31 : badS (320 * sigmaPE 19 x19.2 * sigmaPE 23 x23.2 * sigmaPE 31 x31.2) = false :=
    badS_false_of_dvd hd21 hd27
      ⟨sigmaPE 43 x43.2 * sigmaPE y1.1 y1.2 * sigmaPE y2.1 y2.2 * sigmaPE y3.1 y3.2, by ring⟩ hΔ hdelta
  have hb43 : badSE (sigmaPE 43 x43.2) = false := badSE_false_of_dvd hd19 hd23 hd31 hd43 hd21 hd27
    ⟨320 * sigmaPE 19 x19.2 * sigmaPE 23 x23.2 * sigmaPE 31 x31.2 * sigmaPE y1.1 y1.2 *
      sigmaPE y2.1 y2.2 * sigmaPE y3.1 y3.2, by ring⟩ hΔ hdelta
  have hbS43 : badS (320 * sigmaPE 19 x19.2 * sigmaPE 23 x23.2 * sigmaPE 31 x31.2 * sigmaPE 43 x43.2) = false :=
    badS_false_of_dvd hd21 hd27
      ⟨sigmaPE y1.1 y1.2 * sigmaPE y2.1 y2.2 * sigmaPE y3.1 y3.2, by ring⟩ hΔ hdelta
  have hb1 : badSE (sigmaPE y1.1 y1.2) = false := badSE_false_of_dvd hd19 hd23 hd31 hd43 hd21 hd27
    ⟨320 * sigmaPE 19 x19.2 * sigmaPE 23 x23.2 * sigmaPE 31 x31.2 * sigmaPE 43 x43.2 *
      sigmaPE y2.1 y2.2 * sigmaPE y3.1 y3.2, by ring⟩ hΔ hdelta
  have hbS1 : badS (320 * sigmaPE 19 x19.2 * sigmaPE 23 x23.2 * sigmaPE 31 x31.2 * sigmaPE 43 x43.2 *
      sigmaPE y1.1 y1.2) = false := badS_false_of_dvd hd21 hd27
    ⟨sigmaPE y2.1 y2.2 * sigmaPE y3.1 y3.2, by ring⟩ hΔ hdelta
  have hb2 : badSE (sigmaPE y2.1 y2.2) = false := badSE_false_of_dvd hd19 hd23 hd31 hd43 hd21 hd27
    ⟨320 * sigmaPE 19 x19.2 * sigmaPE 23 x23.2 * sigmaPE 31 x31.2 * sigmaPE 43 x43.2 *
      sigmaPE y1.1 y1.2 * sigmaPE y3.1 y3.2, by ring⟩ hΔ hdelta
  have hbS2 : badS (320 * sigmaPE 19 x19.2 * sigmaPE 23 x23.2 * sigmaPE 31 x31.2 * sigmaPE 43 x43.2 *
      sigmaPE y1.1 y1.2 * sigmaPE y2.1 y2.2) = false := badS_false_of_dvd hd21 hd27
    ⟨sigmaPE y3.1 y3.2, by ring⟩ hΔ hdelta
  have hb3 : badSE (sigmaPE y3.1 y3.2) = false := badSE_false_of_dvd hd19 hd23 hd31 hd43 hd21 hd27
    ⟨320 * sigmaPE 19 x19.2 * sigmaPE 23 x23.2 * sigmaPE 31 x31.2 * sigmaPE 43 x43.2 *
      sigmaPE y1.1 y1.2 * sigmaPE y2.1 y2.2, by ring⟩ hΔ hdelta
  have hbS3 : badS (320 * sigmaPE 19 x19.2 * sigmaPE 23 x23.2 * sigmaPE 31 x31.2 * sigmaPE 43 x43.2 *
      sigmaPE y1.1 y1.2 * sigmaPE y2.1 y2.2 * sigmaPE y3.1 y3.2) = false :=
    badS_false_of_dvd hd21 hd27 dvd_rfl hΔ hdelta
  exact close_e7_one_small_q1 he19 he23 he31 he43 he1 he2 he3 hq1p hq2p hq3p hq1o hq2o hq3o
    hq1_47 hq1_hi hq2_53 hq3_59 hq12 hq23 hn_lt
    hdef_N2 hdef_N3 hdef_N4 hdef_N5 hdef_N6 hdef_N7
    hb19 hbS19 hb23 hbS23 hb31 hbS31 hb43 hbS43 hb1 hbS1 hb2 hbS2 hb3 hbS3 hΔ hdelta_eq

end Erdos470Cutoff45_103H1

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R3_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1.H1 :=
  Erdos470Cutoff45_103H1.h1_proof
