import OMAReductions.R_sync_random_sqrt_n_R1_H4_R1_H4_R1_H1_R1
import Mathlib
/- 
改编自 Linh V. H. Le 的 SzykulaAvgReset (Apache-2.0)。
https://github.com/linh-math-proofs/szykula-avg-reset-o-sqrt-n-whp-expectation-and-lower-tail
https://doi.org/10.5281/zenodo.25415274
版本 21c6feb5f3778885afca0c205751e0096bae4bc7。仅保留高概率上界所需部分，
按 OMA 的接口分解证明，并适配 Lean 4.33.1。
-/
noncomputable section
/- 将前面的分布估计应用于每个检查点，得到新揭示状态数及可用状态不足次数的两个期望界。 -/
namespace SzykulaAvgReset
open Finset BigOperators
open law_cases law_cases.FinProb.supportBounds law_cases.FinProb.modelSupport
open law_cases.FinProb.entropy_budget resetScale rates depths times windows epochs scaleBounds
open wordFailure colorBounds firstImage pairFailure
open safeWalks mergeGraphs
open preimageProfiles
open periodicWords transitionBounds walkMass excisions walkEvents
open mergeRates epochLengths redExits
open mixingObservations scheduleCases resolventEvents
open seedBounds auxiliaryLaws freshRedChoices blockConditions canonCases
abbrev StepAux (n : ℕ) (δ₀ : ℝ) (em : ℕ) : Type :=
  Bool × (Fin (dEpoch n δ₀ em) → Bool) ×
    Fin (missSamplerDenom n (dEpoch n δ₀ em) (rEpoch n δ₀ em))
abbrev MacroBlockAux (n : ℕ) (δ₀ : ℝ) (em : ℕ) : Type :=
  (Fin (L_macro n) → Bool) × (Fin (B_macro n) → StepAux n δ₀ em)
end SzykulaAvgReset
namespace SzykulaAvgReset
open Finset BigOperators Step2 Step1
open law_cases law_cases.FinProb.supportBounds law_cases.FinProb.modelSupport
open law_cases.FinProb.entropy_budget resetScale rates depths times windows epochs scaleBounds
open wordFailure colorBounds firstImage pairFailure
open safeWalks mergeGraphs
open preimageProfiles
open periodicWords transitionBounds walkMass excisions walkEvents
open mergeRates epochLengths redExits
open mixingObservations scheduleCases resolventEvents
open seedBounds auxiliaryLaws freshRedChoices blockConditions canonCases
open fiberConditions patchedMaps localLaws deterministicRuns stepTrajectories unusedTargets
open localOutputs outputWords coupledLaws birthSets rareEvents checkpointEvents
open walkEstimates blockEstimates
open couplingEstimates birthEstimates
open Step1.segmentBounds
private def E_Uold {n : ℕ} {δ₀ : ℝ} {m : Fin (M_epochs n)} (D : MacroGoodData n δ₀ m)
    (y : Fin n) (w_suf : List Bool) : Prop :=
  survivesInBU D.val.1 D.val.2.1 D.val.2.2.2 w_suf y ∧ ¬ survivesInBlue D.val.1 D.val.2.1 w_suf y
private noncomputable def muEUold {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (d : ℕ) : ℝ :=
  open Classical in
  mean (unif (Ω := Fin n)) (fun y =>
    mean (bits alphaTilt alphaTilt_nonneg alphaTilt_le_one d) (fun u =>
      if E_Uold D y (List.ofFn u) then (1 : ℝ) else 0))
private lemma matMul_assoc_step2 {n : ℕ} (M₁ M₂ M₃ : Fin n → Fin n → ℝ) (x y : Fin n) :
    matMul (matMul M₁ M₂) M₃ x y = matMul M₁ (matMul M₂ M₃) x y := by
  unfold matMul
  simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm
private lemma matPow_succ_left_step2 {n : ℕ} (M : Fin n → Fin n → ℝ) :
    ∀ (d : ℕ) (x y : Fin n), matPow M (d + 1) x y = matMul M (matPow M d) x y
  | 0, x, y => by
      simp [matPow, matMul]
  | d + 1, x, y => by
      change matMul (matPow M (d + 1)) M x y = matMul M (matMul (matPow M d) M) x y
      rw [← matMul_assoc_step2]
      unfold matMul
      apply Finset.sum_congr rfl; intro z _
      rw [matPow_succ_left_step2 M d x z]
      rfl
private lemma rowSum_matMul_step2 {n : ℕ} (M N : Fin n → Fin n → ℝ) (x : Fin n) :
    rowSum (matMul M N) x = ∑ z : Fin n, M x z * rowSum N z := by
  unfold rowSum matMul
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro z _
  rw [Finset.mul_sum]
private lemma wordDist_expect_survivesInBU {n : ℕ} (A : (Bool → Fin n → Fin n)) (χ : Fin n → Bool)
    (U : Finset (Fin n)) :
    ∀ (d : ℕ) (x : Fin n),
      open Classical in
      mean (bits alphaTilt alphaTilt_nonneg alphaTilt_le_one d)
        (fun u => if survivesInBU A χ U (List.ofFn u) x then (1 : ℝ) else 0) =
        rowSum (matPow (matQU A χ U) d) x
  | 0, x => by
      classical
      have h1 : ∀ u : Fin 0 → Bool,
          (if survivesInBU A χ U (List.ofFn u) x then (1 : ℝ) else 0) = 1 := by
        intro u; simp [survivesInBU]
      simp_rw [h1, FinProb.expect_const]
      simp [rowSum, matPow]
  | d + 1, x => by
      classical
      obtain ⟨e, he_ofFn, he_w⟩ := wordDist_split_at (N := d + 1) (t := 0) (Nat.succ_pos d)
      let P_bit := coin alphaTilt alphaTilt_nonneg alphaTilt_le_one
      let P_suf := bits alphaTilt alphaTilt_nonneg alphaTilt_le_one d
      have hsplit :
          mean (bits alphaTilt alphaTilt_nonneg alphaTilt_le_one (d + 1))
            (fun u => if survivesInBU A χ U (List.ofFn u) x then (1 : ℝ) else 0) =
          mean P_bit (fun c => mean P_suf (fun u' =>
            if survivesInBU A χ U (c :: List.ofFn u') x then (1 : ℝ) else 0)) := by
        unfold mean
        simp_rw [Finset.mul_sum]
        rw [← Finset.sum_product']
        refine Finset.sum_bij (fun u _ => (e u).2)
          (fun _ _ => Finset.mem_univ _)
          (fun u₁ _ u₂ _ h => by
            apply e.injective
            apply Prod.ext
            · funext i; exact Fin.elim0 i
            · exact h)
          (fun p _ => ⟨e.symm (Fin.elim0, p), Finset.mem_univ _, by
            have := e.apply_symm_apply (Fin.elim0, p)
            exact congrArg Prod.snd this⟩) ?_
        intro u _
        have hnil : List.ofFn (e u).1 = [] := List.ofFn_zero
        have hlen0 : (bits alphaTilt alphaTilt_nonneg alphaTilt_le_one 0).val (e u).1 = 1 := by
          simp [bits, productLaw]
        rw [he_w u, hlen0, one_mul, he_ofFn u, hnil, List.nil_append, mul_assoc]
        rfl
      rw [hsplit]
      have hbit :
          mean P_bit (fun c => mean P_suf (fun u' =>
            if survivesInBU A χ U (c :: List.ofFn u') x then (1 : ℝ) else 0)) =
          (1 - alphaTilt) * mean P_suf (fun u' =>
            if survivesInBU A χ U (List.ofFn u') (A false x) then (1 : ℝ) else 0) +
          (if χ x = true ∨ x ∈ U then alphaTilt else 0) * mean P_suf (fun u' =>
            if survivesInBU A χ U (List.ofFn u') (A true x) then (1 : ℝ) else 0) := by
        unfold mean
        rw [Fintype.sum_bool]
        simp only [P_bit, coin, survivesInBU, Bool.false_eq_true, false_implies,
          true_and, true_implies, ↓reduceIte]
        by_cases hcond : χ x = true ∨ x ∈ U
        · simp only [hcond, true_and, ↓reduceIte]
          ring
        · have hz : ∀ u' : Fin d → Bool,
              (if (χ x = true ∨ x ∈ U) ∧ survivesInBU A χ U (List.ofFn u') (A true x)
                then (1 : ℝ) else 0) = 0 := fun u' => by simp [hcond]
          simp_rw [hz, mul_zero, Finset.sum_const_zero]
          simp only [hcond, ↓reduceIte]
          ring
      rw [hbit, wordDist_expect_survivesInBU A χ U d (A false x),
        wordDist_expect_survivesInBU A χ U d (A true x)]
      have hrow : rowSum (matPow (matQU A χ U) (d + 1)) x =
          ∑ z : Fin n, matQU A χ U x z * rowSum (matPow (matQU A χ U) d) z := by
        have h1 : matPow (matQU A χ U) (d + 1) = matMul (matQU A χ U) (matPow (matQU A χ U) d) := by
          funext a b; exact matPow_succ_left_step2 (matQU A χ U) d a b
        rw [h1, rowSum_matMul_step2]
      rw [hrow]
      unfold matQU
      simp_rw [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      congr 1
      by_cases hcond : χ x = true ∨ x ∈ U
      · simp [hcond]
      · simp [hcond]
private lemma matQU_empty_eq_matMB {n : ℕ} (A : (Bool → Fin n → Fin n)) (χ : Fin n → Bool) :
    matQU A χ ∅ = matMB A χ := by
  funext x y
  simp [matQU, matMB]
private lemma muEUold_eq_matPow_diff {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (d : ℕ) :
    muEUold D d =
      (∑ x : Fin n,
        (rowSum (matPow (matQU D.val.1 D.val.2.1 D.val.2.2.2) d) x -
         rowSum (matPow (matMB D.val.1 D.val.2.1) d) x)) / (n : ℝ) := by
  classical
  unfold muEUold
  have hpoint : ∀ x : Fin n,
      mean (bits alphaTilt alphaTilt_nonneg alphaTilt_le_one d) (fun u =>
        if E_Uold D x (List.ofFn u) then (1 : ℝ) else 0) =
      rowSum (matPow (matQU D.val.1 D.val.2.1 D.val.2.2.2) d) x -
        rowSum (matPow (matMB D.val.1 D.val.2.1) d) x := by
    intro x
    have hind : ∀ u : Fin d → Bool,
        (if E_Uold D x (List.ofFn u) then (1 : ℝ) else 0) =
        (if survivesInBU D.val.1 D.val.2.1 D.val.2.2.2 (List.ofFn u) x then (1 : ℝ) else 0) -
        (if survivesInBlue D.val.1 D.val.2.1 (List.ofFn u) x then (1 : ℝ) else 0) := by
      intro u
      unfold E_Uold
      by_cases hB : survivesInBlue D.val.1 D.val.2.1 (List.ofFn u) x
      · have hBU : survivesInBU D.val.1 D.val.2.1 D.val.2.2.2 (List.ofFn u) x :=
          isBlueSafe_imp_survivesInBU D.val.1 D.val.2.1 D.val.2.2.2 (List.ofFn u) x
            ((survivesInBlue_iff_isBlueSafe D.val.1 D.val.2.1 (List.ofFn u) x).mp hB)
        simp [hB, hBU]
      · by_cases hBU : survivesInBU D.val.1 D.val.2.1 D.val.2.2.2 (List.ofFn u) x
        · simp [hB, hBU]
        · simp [hB, hBU]
    simp_rw [hind]
    rw [FinProb.expect_sub, wordDist_expect_survivesInBU D.val.1 D.val.2.1 D.val.2.2.2 d x]
    have hblue := wordDist_expect_survivesInBU D.val.1 D.val.2.1 ∅ d x
    rw [matQU_empty_eq_matMB] at hblue
    exact congrArg (rowSum (matPow (matQU D.val.1 D.val.2.1 D.val.2.2.2) d) x - ·) hblue
  simp_rw [hpoint]
  unfold mean unif
  simp only [Fintype.card_fin]
  rw [← Finset.mul_sum, inv_mul_eq_div]
private lemma muEUold_nonneg {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (d : ℕ) :
    0 ≤ muEUold D d := by
  classical
  unfold muEUold
  exact expect_nonneg _ _ fun y => expect_nonneg _ _ fun u => by split_ifs <;> norm_num
private lemma muEUold_sum_le {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (τ : ℕ) (hτ : τ ≤ batchLen n δ₀ (m.1 + 1)) :
    ∑ d ∈ Finset.range τ, muEUold D d ≤ (2123 / 10000 : ℝ) := by
  set L := batchLen n δ₀ (m.1 + 1)
  have hsub : ∑ d ∈ Finset.range τ, muEUold D d ≤ ∑ d ∈ Finset.range (L + 2), muEUold D d :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
      (fun d _ _ => muEUold_nonneg D d)
  have hsum_eq : ∑ d ∈ Finset.range (L + 2), muEUold D d =
      (∑ x : Fin n, deltaPsiU D.val.1 D.val.2.1 D.val.2.2.2 (L + 1) x) / (n : ℝ) := by
    simp_rw [muEUold_eq_matPow_diff D]
    rw [← Finset.sum_div, Finset.sum_comm]
    congr 1
    apply Finset.sum_congr rfl; intro x _
    simp [deltaPsiU, psiU, psiB, Finset.sum_sub_distrib]
  have hsqrt : 78 * Real.sqrt epsRev ≤ (2122 / 10000 : ℝ) := by
    have hsq : (78 * Real.sqrt epsRev) ^ 2 ≤ (2122 / 10000 : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by unfold epsRev; positivity)]
      unfold epsRev
      norm_num
    nlinarith [Real.sqrt_nonneg epsRev]
  have hΔψ := D.property.2.2.2.2.2.2.2.2.2.2
  calc ∑ d ∈ Finset.range τ, muEUold D d
      ≤ ∑ d ∈ Finset.range (L + 2), muEUold D d := hsub
    _ = (∑ x : Fin n, deltaPsiU D.val.1 D.val.2.1 D.val.2.2.2 (L + 1) x) / (n : ℝ) := hsum_eq
    _ ≤ 78 * Real.sqrt epsRev + 1 / 10000 := hΔψ
    _ ≤ (2123 / 10000 : ℝ) := by linarith only [hsqrt]
private lemma muEUold_pointwise_le
    (lemma5_1_telescoping : telescopingEstimate) {n : ℕ} [NeZero n] {δ₀ : ℝ}
    (hadm : Phase2Admissible n δ₀) {m : Fin (M_epochs n)} (D : MacroGoodData n δ₀ m)
    (d : ℕ) (hd : d ≤ batchLen n δ₀ (m.1 + 1)) :
    muEUold D d ≤ (1777 / 100000 : ℝ) := by
  set L := batchLen n δ₀ (m.1 + 1)
  have hL_le : L ≤ L_max n :=
    le_trans (batchLen_le_L_max_sub_one hadm m.isLt) (Nat.sub_le _ _)
  have htel := lemma5_1_telescoping D.property.2.2.1 D.property.2.2.2.1 hL_le (by unfold epsRev; positivity) D.property.2.2.2.2.2.2.2.2.2.1 d hd
  rw [← muEUold_eq_matPow_diff D d] at htel
  have hsqrt : 18 * Real.sqrt epsRev ≤ (4897 / 100000 : ℝ) := by
    have hsq : (18 * Real.sqrt epsRev) ^ 2 ≤ (4897 / 100000 : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by unfold epsRev; positivity)]
      unfold epsRev
      norm_num
    nlinarith [Real.sqrt_nonneg epsRev]
  have hpow : 12 * ((91 / 100 : ℝ) ^ D_nu) ≤ (39 / 100000 : ℝ) := by
    unfold D_nu
    norm_num
  have hα : alphaTilt = (9 / 25 : ℝ) := rfl
  have hcomb : alphaTilt * (18 * Real.sqrt epsRev + 12 * ((91 / 100 : ℝ) ^ D_nu)) ≤
      (1777 / 100000 : ℝ) := by
    rw [hα]
    linarith only [hsqrt, hpow]
  exact le_trans htel hcomb
private lemma survivesInBlue_patchDFA_congr {n : ℕ} {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (Y : (freshDomain D) → Fin n) (w : List Bool) (x : Fin n) :
    survivesInBlue (patchDFA D.val.1 (freshDomain D) Y) D.val.2.1 w x ↔ survivesInBlue D.val.1 D.val.2.1 w x := by
  unfold survivesInBlue
  exact (survivesInBU_and_applyWord_congr_revealed (patchDFA_blueObs D Y)
    (fun _ h => absurd h (Finset.notMem_empty _)) w x).1
private lemma detRun_congr_prefix_step2 {n : ℕ} {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (Y₁ Y₂ : (freshDomain D) → Fin n) (w₁ w₂ : List Bool) (t : ℕ)
    (hw : w₁.take t = w₂.take t)
    (hY : ∀ v : (freshDomain D),
      v.1 ∈ detRevAt (patchDFA D.val.1 (freshDomain D) Y₁) D.val.2.1 D.val.2.2.1 D.val.2.2.2 w₁ t → Y₁ v = Y₂ v)
    (s : ℕ) (hs : s ≤ t) :
    detRun (patchDFA D.val.1 (freshDomain D) Y₁) D.val.2.1 D.val.2.2.1 D.val.2.2.2 (w₁.take s) =
      detRun (patchDFA D.val.1 (freshDomain D) Y₂) D.val.2.1 D.val.2.2.1 D.val.2.2.2 (w₂.take s) := by
  have htake : w₁.take s = w₂.take s := by
    have h1 : (w₁.take t).take s = w₁.take s := by rw [List.take_take, Nat.min_eq_left hs]
    have h2 : (w₂.take t).take s = w₂.take s := by rw [List.take_take, Nat.min_eq_left hs]
    rw [← h1, hw, h2]
  rw [← htake]
  refine (detRun_congr_on_U_end
    (A₁ := patchDFA D.val.1 (freshDomain D) Y₂) (A₂ := patchDFA D.val.1 (freshDomain D) Y₁)
    (funext fun _ => rfl)
    (fun v hv => by
      have hnotR : v ∉ (freshDomain D) := by simp [freshDomain, hv]
      simp [patchDFA, hnotR])
    D.val.2.2.1 D.val.2.2.2 (w₁.take s) ?_).symm
  intro v hv
  simp only [patchDFA, Bool.true_eq_false, ↓reduceIte]
  split_ifs with hvR
  · exact (hY ⟨v, hvR⟩ (detRevAt_mono _ _ _ _ _ hs hv)).symm
  · rfl
private lemma applyWord_congr_prefix_step2 {n : ℕ} {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (Y₁ Y₂ : (freshDomain D) → Fin n) (w₁ w₂ : List Bool) (t : ℕ)
    (hw : w₁.take t = w₂.take t)
    (hY : ∀ v : (freshDomain D),
      v.1 ∈ detRevAt (patchDFA D.val.1 (freshDomain D) Y₁) D.val.2.1 D.val.2.2.1 D.val.2.2.2 w₁ t → Y₁ v = Y₂ v) :
    ∀ s ≤ t, ∀ x₀ ∈ D.val.2.2.1,
      applyWord (patchDFA D.val.1 (freshDomain D) Y₁) (w₁.take s) x₀ =
        applyWord (patchDFA D.val.1 (freshDomain D) Y₂) (w₂.take s) x₀ := by
  intro s
  induction s with
  | zero =>
      intro _ x₀ _
      simp [applyWord]
  | succ s ih =>
      intro hs x₀ hx₀
      have htake_s1 : w₁.take (s + 1) = w₂.take (s + 1) := by
        have h1 : (w₁.take t).take (s + 1) = w₁.take (s + 1) := by
          rw [List.take_take, Nat.min_eq_left hs]
        have h2 : (w₂.take t).take (s + 1) = w₂.take (s + 1) := by
          rw [List.take_take, Nat.min_eq_left hs]
        rw [← h1, hw, h2]
      by_cases hlen : s < w₁.length
      · have hlen2 : s < w₂.length := by
          have := congrArg List.length htake_s1
          simp only [List.length_take] at this
          omega
        have hget : w₁[s] = w₂[s] := by
          have h := congrArg (fun l => l[s]?) htake_s1
          rw [List.getElem?_take_of_lt (Nat.lt_succ_self s),
            List.getElem?_take_of_lt (Nat.lt_succ_self s),
            List.getElem?_eq_getElem hlen, List.getElem?_eq_getElem hlen2] at h
          exact Option.some.inj h
        rw [applyWord_take_succ_step1 _ w₁ (List.getElem?_eq_getElem hlen),
          applyWord_take_succ_step1 _ w₂ (List.getElem?_eq_getElem hlen2), ← hget,
          ← ih (Nat.le_of_succ_le hs) x₀ hx₀]
        set u := applyWord (patchDFA D.val.1 (freshDomain D) Y₁) (w₁.take s) x₀
        cases hw_s : w₁[s]
        · rfl
        · simp only [patchDFA, Bool.true_eq_false, ↓reduceIte]
          split_ifs with huR
          · have huS : u ∈ detStateAt (patchDFA D.val.1 (freshDomain D) Y₁) D.val.2.1 D.val.2.2.1 D.val.2.2.2 w₁ s :=
              (mem_detStateAt_iff _ _ _ _ _ _ _).mpr ⟨x₀, hx₀, rfl⟩
            have huχ : D.val.2.1 u = false := (Finset.mem_filter.mp huR).2.1
            have huU : u ∈ detRevAt (patchDFA D.val.1 (freshDomain D) Y₁) D.val.2.1 D.val.2.2.1 D.val.2.2.2 w₁ (s + 1) := by
              rw [detRevAt_succ _ _ _ _ _ hlen, hw_s]
              exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨huS, huχ⟩)
            exact hY ⟨u, huR⟩ (detRevAt_mono _ _ _ _ _ hs huU)
          · rfl
      · have hlen2 : ¬ s < w₂.length := by
          have := congrArg List.length htake_s1
          simp only [List.length_take] at this
          omega
        have h1 : w₁.take (s + 1) = w₁.take s := by
          rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
        have h2 : w₂.take (s + 1) = w₂.take s := by
          rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
        rw [h1, h2]
        exact ih (Nat.le_of_succ_le hs) x₀ hx₀
private lemma getElem?_eq_of_take_eq {w₁ w₂ : List Bool} {t s : ℕ}
    (hw : w₁.take t = w₂.take t) (hs : s < t) : w₁[s]? = w₂[s]? := by
  have h := congrArg (fun l => l[s]?) hw
  rwa [List.getElem?_take_of_lt hs, List.getElem?_take_of_lt hs] at h
private lemma subword_eq_of_take_eq {w₁ w₂ : List Bool} {t a : ℕ}
    (hw : w₁.take t = w₂.take t) :
    (w₁.drop a).take (t - a) = (w₂.drop a).take (t - a) := by
  have h : ∀ w : List Bool, (w.drop a).take (t - a) = (w.take t).drop a := by
    intro w; rw [List.drop_take]
  rw [h w₁, h w₂, hw]
private lemma firstFreshAt_adapted {n : ℕ} {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (t : ℕ) :
    ∀ (Y₁ Y₂ : (freshDomain D) → Fin n) (w₁ w₂ : List Bool),
      w₁.take t = w₂.take t →
      (∀ v : (freshDomain D),
        v.1 ∈ detRevAt (patchDFA D.val.1 (freshDomain D) Y₁) D.val.2.1 D.val.2.2.1 D.val.2.2.2 w₁ t → Y₁ v = Y₂ v) →
      firstFreshAt (patchDFA D.val.1 (freshDomain D) Y₁) D.val.2.1 D.val.2.2.1 D.val.2.2.2 w₁ t =
        firstFreshAt (patchDFA D.val.1 (freshDomain D) Y₂) D.val.2.1 D.val.2.2.1 D.val.2.2.2 w₂ t := by
  classical
  intro Y₁ Y₂ w₁ w₂ hw hY
  have hfresh : ∀ s ≤ t,
      freshAt (patchDFA D.val.1 (freshDomain D) Y₁) D.val.2.1 D.val.2.2.1 D.val.2.2.2 w₁ s =
        freshAt (patchDFA D.val.1 (freshDomain D) Y₂) D.val.2.1 D.val.2.2.1 D.val.2.2.2 w₂ s := by
    intro s hs
    have hdet := detRun_congr_prefix_step2 D Y₁ Y₂ w₁ w₂ t hw hY s hs
    unfold freshAt detStateAt detRevAt
    rw [hdet]
  have happ := applyWord_congr_prefix_step2 D Y₁ Y₂ w₁ w₂ t hw hY
  unfold firstFreshAt
  rw [hfresh t le_rfl]
  apply Finset.filter_congr
  intro v _
  constructor <;> rintro ⟨x₀, hx₀, heq, hno⟩
  · refine ⟨x₀, hx₀, by rw [← happ t le_rfl x₀ hx₀]; exact heq, ?_⟩
    intro s hs hws2
    rw [← happ s (le_of_lt hs) x₀ hx₀, ← hfresh s (le_of_lt hs)]
    exact hno s hs ((getElem?_eq_of_take_eq hw hs).trans hws2)
  · refine ⟨x₀, hx₀, by rw [happ t le_rfl x₀ hx₀]; exact heq, ?_⟩
    intro s hs hws1
    rw [happ s (le_of_lt hs) x₀ hx₀, hfresh s (le_of_lt hs)]
    exact hno s hs ((getElem?_eq_of_take_eq hw hs).symm.trans hws1)
private lemma freshBirthUold_adapted {n : ℕ} {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (t : ℕ) :
    ∀ (Y₁ Y₂ : (freshDomain D) → Fin n) (w₁ w₂ : List Bool),
      w₁.take t = w₂.take t →
      (∀ v : (freshDomain D),
        v.1 ∈ detRevAt (patchDFA D.val.1 (freshDomain D) Y₁) D.val.2.1 D.val.2.2.1 D.val.2.2.2 w₁ t → Y₁ v = Y₂ v) →
      freshBirthUold (patchDFA D.val.1 (freshDomain D) Y₁) D.val.2.1 D.val.2.2.1 D.val.2.2.2 w₁ t =
        freshBirthUold (patchDFA D.val.1 (freshDomain D) Y₂) D.val.2.1 D.val.2.2.1 D.val.2.2.2 w₂ t := by
  classical
  intro Y₁ Y₂ w₁ w₂ hw hY
  have hdet : ∀ s ≤ t,
      detRun (patchDFA D.val.1 (freshDomain D) Y₁) D.val.2.1 D.val.2.2.1 D.val.2.2.2 (w₁.take s) =
        detRun (patchDFA D.val.1 (freshDomain D) Y₂) D.val.2.1 D.val.2.2.1 D.val.2.2.2 (w₂.take s) :=
    detRun_congr_prefix_step2 D Y₁ Y₂ w₁ w₂ t hw hY
  have hfresh : ∀ s ≤ t,
      freshAt (patchDFA D.val.1 (freshDomain D) Y₁) D.val.2.1 D.val.2.2.1 D.val.2.2.2 w₁ s =
        freshAt (patchDFA D.val.1 (freshDomain D) Y₂) D.val.2.1 D.val.2.2.1 D.val.2.2.2 w₂ s := by
    intro s hs; unfold freshAt detStateAt detRevAt; rw [hdet s hs]
  have hAtrue : ∀ s < t, w₁[s]? = some true →
      ∀ v ∈ freshAt (patchDFA D.val.1 (freshDomain D) Y₁) D.val.2.1 D.val.2.2.1 D.val.2.2.2 w₁ s,
        patchDFA D.val.1 (freshDomain D) Y₁ true v = patchDFA D.val.1 (freshDomain D) Y₂ true v := by
    intro s hs hws v hv
    have hvU : v ∈ detRevAt (patchDFA D.val.1 (freshDomain D) Y₁) D.val.2.1 D.val.2.2.1 D.val.2.2.2 w₁ t :=
      (Finset.mem_sdiff.mp ((mem_detRevAt_sdiff_iff _ _ _ _ _ t v).mpr ⟨s, hs, hws, hv⟩)).1
    simp only [patchDFA, Bool.true_eq_false, ↓reduceIte]
    split_ifs with hvR
    · exact hY ⟨v, hvR⟩ hvU
    · rfl
  unfold freshBirthUold
  have hS : detStateAt (patchDFA D.val.1 (freshDomain D) Y₁) D.val.2.1 D.val.2.2.1 D.val.2.2.2 w₁ t =
      detStateAt (patchDFA D.val.1 (freshDomain D) Y₂) D.val.2.1 D.val.2.2.1 D.val.2.2.2 w₂ t := by
    unfold detStateAt; rw [hdet t le_rfl]
  rw [hS]
  apply Finset.filter_congr
  intro z _
  constructor
  · rintro ⟨s, hs, hws1, v, hv1, hBU1, hnotB1, happ1⟩
    have hws2 : w₂[s]? = some true := (getElem?_eq_of_take_eq hw hs).symm.trans hws1
    have hv2 : v ∈ freshAt (patchDFA D.val.1 (freshDomain D) Y₂) D.val.2.1 D.val.2.2.1 D.val.2.2.2 w₂ s := by
      rwa [← hfresh s (le_of_lt hs)]
    have hsub : (w₁.drop (s + 1)).take (t - (s + 1)) = (w₂.drop (s + 1)).take (t - (s + 1)) :=
      subword_eq_of_take_eq hw
    have hAv := hAtrue s hs hws1 v hv1
    refine ⟨s, hs, hws2, v, hv2, ?_, ?_, ?_⟩
    · rw [← hsub, ← hAv]
      exact (survivesInBU_patchDFA_congr D Y₂ _ _).1.mpr ((survivesInBU_patchDFA_congr D Y₁ _ _).1.mp hBU1)
    · rw [← hsub, ← hAv]
      intro hB2
      exact hnotB1 ((survivesInBlue_patchDFA_congr D Y₁ _ _).mpr ((survivesInBlue_patchDFA_congr D Y₂ _ _).mp hB2))
    · rw [← hsub, ← hAv]
      have hBU0 := (survivesInBU_patchDFA_congr D Y₁ _ _).1.mp hBU1
      rw [(survivesInBU_patchDFA_congr D Y₂ _ _).2 hBU0, ← (survivesInBU_patchDFA_congr D Y₁ _ _).2 hBU0]
      exact happ1
  · rintro ⟨s, hs, hws2, v, hv2, hBU2, hnotB2, happ2⟩
    have hws1 : w₁[s]? = some true := (getElem?_eq_of_take_eq hw hs).trans hws2
    have hv1 : v ∈ freshAt (patchDFA D.val.1 (freshDomain D) Y₁) D.val.2.1 D.val.2.2.1 D.val.2.2.2 w₁ s := by
      rwa [hfresh s (le_of_lt hs)]
    have hsub : (w₁.drop (s + 1)).take (t - (s + 1)) = (w₂.drop (s + 1)).take (t - (s + 1)) :=
      subword_eq_of_take_eq hw
    have hAv := hAtrue s hs hws1 v hv1
    refine ⟨s, hs, hws1, v, hv1, ?_, ?_, ?_⟩
    · rw [hsub, hAv]
      exact (survivesInBU_patchDFA_congr D Y₁ _ _).1.mpr ((survivesInBU_patchDFA_congr D Y₂ _ _).1.mp hBU2)
    · rw [hsub, hAv]
      intro hB1
      exact hnotB2 ((survivesInBlue_patchDFA_congr D Y₂ _ _).mpr ((survivesInBlue_patchDFA_congr D Y₁ _ _).mp hB1))
    · rw [hsub, hAv]
      have hBU0 := (survivesInBU_patchDFA_congr D Y₂ _ _).1.mp hBU2
      rw [(survivesInBU_patchDFA_congr D Y₁ _ _).2 hBU0, ← (survivesInBU_patchDFA_congr D Y₂ _ _).2 hBU0]
      exact happ2
private lemma freshBirthUold_inter_adapted {n : ℕ} {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (t : ℕ) :
    ∀ (Y₁ Y₂ : (freshDomain D) → Fin n) (w₁ w₂ : List Bool),
      w₁.take t = w₂.take t →
      (∀ v : (freshDomain D),
        v.1 ∈ detRevAt (patchDFA D.val.1 (freshDomain D) Y₁) D.val.2.1 D.val.2.2.1 D.val.2.2.2 w₁ t → Y₁ v = Y₂ v) →
      (freshBirthUold (patchDFA D.val.1 (freshDomain D) Y₁) D.val.2.1 D.val.2.2.1 D.val.2.2.2 w₁ t ∩
        freshAt (patchDFA D.val.1 (freshDomain D) Y₁) D.val.2.1 D.val.2.2.1 D.val.2.2.2 w₁ t) =
      (freshBirthUold (patchDFA D.val.1 (freshDomain D) Y₂) D.val.2.1 D.val.2.2.1 D.val.2.2.2 w₂ t ∩
        freshAt (patchDFA D.val.1 (freshDomain D) Y₂) D.val.2.1 D.val.2.2.1 D.val.2.2.2 w₂ t) := by
  intro Y₁ Y₂ w₁ w₂ hw hY
  have h1 := freshBirthUold_adapted D t Y₁ Y₂ w₁ w₂ hw hY
  have h2 : freshAt (patchDFA D.val.1 (freshDomain D) Y₁) D.val.2.1 D.val.2.2.1 D.val.2.2.2 w₁ t =
      freshAt (patchDFA D.val.1 (freshDomain D) Y₂) D.val.2.1 D.val.2.2.1 D.val.2.2.2 w₂ t := by
    unfold freshAt detStateAt detRevAt
    rw [detRun_congr_prefix_step2 D Y₁ Y₂ w₁ w₂ t hw hY t le_rfl]
  rw [h1, h2]
private lemma freshRemAt_adapted {n : ℕ} {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (t : ℕ) :
    ∀ (Y₁ Y₂ : (freshDomain D) → Fin n) (w₁ w₂ : List Bool),
      w₁.take t = w₂.take t →
      (∀ v : (freshDomain D),
        v.1 ∈ detRevAt (patchDFA D.val.1 (freshDomain D) Y₁) D.val.2.1 D.val.2.2.1 D.val.2.2.2 w₁ t → Y₁ v = Y₂ v) →
      freshRemAt (patchDFA D.val.1 (freshDomain D) Y₁) D.val.2.1 D.val.2.2.1 D.val.2.2.2 w₁ t =
        freshRemAt (patchDFA D.val.1 (freshDomain D) Y₂) D.val.2.1 D.val.2.2.1 D.val.2.2.2 w₂ t := by
  intro Y₁ Y₂ w₁ w₂ hw hY
  unfold freshRemAt
  have h0 : freshAt (patchDFA D.val.1 (freshDomain D) Y₁) D.val.2.1 D.val.2.2.1 D.val.2.2.2 w₁ t =
      freshAt (patchDFA D.val.1 (freshDomain D) Y₂) D.val.2.1 D.val.2.2.1 D.val.2.2.2 w₂ t := by
    unfold freshAt detStateAt detRevAt
    rw [detRun_congr_prefix_step2 D Y₁ Y₂ w₁ w₂ t hw hY t le_rfl]
  rw [h0, firstFreshAt_adapted D t Y₁ Y₂ w₁ w₂ hw hY, freshBirthUold_adapted D t Y₁ Y₂ w₁ w₂ hw hY]
private lemma sum_firstFreshAt_card_le {n : ℕ} (A : (Bool → Fin n → Fin n)) (χ : Fin n → Bool)
    (S₀ U₀ : Finset (Fin n)) (w : List Bool) (τ : ℕ) :
    (∑ t ∈ Finset.range τ,
      if w[t]? = some true then (firstFreshAt A χ S₀ U₀ w t).card else 0) ≤ S₀.card := by
  classical
  let G : Finset (Σ _ : ℕ, Fin n) :=
    (Finset.range τ).sigma (fun t => if w[t]? = some true then firstFreshAt A χ S₀ U₀ w t else ∅)
  have hcardG : G.card =
      ∑ t ∈ Finset.range τ,
        if w[t]? = some true then (firstFreshAt A χ S₀ U₀ w t).card else 0 := by
    rw [Finset.card_sigma]
    apply Finset.sum_congr rfl; intro t _
    split_ifs <;> simp
  rw [← hcardG]
  have hmem : ∀ p ∈ G,
      ∃ x₀ ∈ S₀, applyWord A (w.take p.1) x₀ = p.2 ∧
        ∀ s < p.1, w[s]? = some true → applyWord A (w.take s) x₀ ∉ freshAt A χ S₀ U₀ w s := by
    intro p hp
    rcases Finset.mem_sigma.mp hp with ⟨_, hp2⟩
    split_ifs at hp2 with hwt
    · exact (Finset.mem_filter.mp hp2).2
    · exact absurd hp2 (Finset.notMem_empty _)
  let f : (Σ _ : ℕ, Fin n) → Fin n := fun p =>
    if hp : p ∈ G then (hmem p hp).choose else p.2
  refine Finset.card_le_card_of_injOn f (fun p hp => by
      have hp' : p ∈ G := Finset.mem_coe.mp hp
      simp only [f, hp', ↓reduceDIte]
      exact (hmem p hp').choose_spec.1) ?_
  intro p₁ hp₁ p₂ hp₂ hfeq
  have hp₁' : p₁ ∈ G := Finset.mem_coe.mp hp₁
  have hp₂' : p₂ ∈ G := Finset.mem_coe.mp hp₂
  simp only [f, hp₁', hp₂', ↓reduceDIte] at hfeq
  have hs₁ := (hmem p₁ hp₁').choose_spec
  have hs₂ := (hmem p₂ hp₂').choose_spec
  have hw₁ : w[p₁.1]? = some true ∧ p₁.2 ∈ freshAt A χ S₀ U₀ w p₁.1 := by
    have h2 := (Finset.mem_sigma.mp hp₁').2
    split_ifs at h2 with hwt
    · exact ⟨hwt, (Finset.mem_filter.mp h2).1⟩
    · exact absurd h2 (Finset.notMem_empty _)
  have hw₂ : w[p₂.1]? = some true ∧ p₂.2 ∈ freshAt A χ S₀ U₀ w p₂.1 := by
    have h2 := (Finset.mem_sigma.mp hp₂').2
    split_ifs at h2 with hwt
    · exact ⟨hwt, (Finset.mem_filter.mp h2).1⟩
    · exact absurd h2 (Finset.notMem_empty _)
  have ht_eq : p₁.1 = p₂.1 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 := hs₂.2.2 p₁.1 hlt hw₁.1
      rw [← hfeq, hs₁.2.1] at h1
      exact h1 hw₁.2
    · have h2 := hs₁.2.2 p₂.1 hgt hw₂.1
      rw [hfeq, hs₂.2.1] at h2
      exact h2 hw₂.2
  cases p₁ with | mk t₁ v₁ =>
  cases p₂ with | mk t₂ v₂ =>
  dsimp only at ht_eq hs₁ hs₂ hfeq
  subst ht_eq
  have hv_eq : v₁ = v₂ := by rw [← hs₁.2.1, hfeq, hs₂.2.1]
  subst hv_eq
  rfl
private lemma sum_freshAt_inter_card_le {n : ℕ} (A : (Bool → Fin n → Fin n)) (χ : Fin n → Bool)
    (S₀ U₀ W : Finset (Fin n)) (w : List Bool) (τ : ℕ) :
    (∑ t ∈ Finset.range τ,
      if w[t]? = some true then (freshAt A χ S₀ U₀ w t ∩ W).card else 0) ≤ W.card := by
  classical
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range τ) : Set ℕ)
      (fun t => if w[t]? = some true then freshAt A χ S₀ U₀ w t ∩ W else ∅) := by
    intro t₁ _ t₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    split_ifs at hv₁ with h1
    · split_ifs at hv₂ with h2
      · exact hne (freshAt_reveal_unique A χ S₀ U₀ w h1 (Finset.mem_inter.mp hv₁).1
          h2 (Finset.mem_inter.mp hv₂).1)
      · exact absurd hv₂ (Finset.notMem_empty _)
    · exact absurd hv₁ (Finset.notMem_empty _)
  have hcard :
      ((Finset.range τ).biUnion
        (fun t => if w[t]? = some true then freshAt A χ S₀ U₀ w t ∩ W else ∅)).card =
      ∑ t ∈ Finset.range τ,
        if w[t]? = some true then (freshAt A χ S₀ U₀ w t ∩ W).card else 0 := by
    rw [Finset.card_biUnion hdisj]
    apply Finset.sum_congr rfl; intro t _
    split_ifs <;> simp
  rw [← hcard]
  refine Finset.card_le_card ?_
  intro v hv
  rcases Finset.mem_biUnion.mp hv with ⟨t, _, hvt⟩
  split_ifs at hvt with ht
  · exact (Finset.mem_inter.mp hvt).2
  · exact absurd hvt (Finset.notMem_empty _)
private lemma detRevAt_sdiff_card_eq_sum_freshAt {n : ℕ} (A : (Bool → Fin n → Fin n)) (χ : Fin n → Bool)
    (S₀ U₀ : Finset (Fin n)) (w : List Bool) (L : ℕ) :
    (detRevAt A χ S₀ U₀ w L \ U₀).card =
      ∑ t ∈ Finset.range L,
        if w[t]? = some true then (freshAt A χ S₀ U₀ w t).card else 0 := by
  classical
  have hset : detRevAt A χ S₀ U₀ w L \ U₀ =
      (Finset.range L).biUnion (fun t => if w[t]? = some true then freshAt A χ S₀ U₀ w t else ∅) := by
    ext v
    rw [mem_detRevAt_sdiff_iff, Finset.mem_biUnion]
    constructor
    · rintro ⟨t, ht, hwt, hvf⟩
      exact ⟨t, Finset.mem_range.mpr ht, by simp [hwt, hvf]⟩
    · rintro ⟨t, ht, hv⟩
      split_ifs at hv with hwt
      · exact ⟨t, Finset.mem_range.mp ht, hwt, hv⟩
      · exact absurd hv (Finset.notMem_empty _)
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range L) : Set ℕ)
      (fun t => if w[t]? = some true then freshAt A χ S₀ U₀ w t else ∅) := by
    intro t₁ _ t₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    split_ifs at hv₁ with h1
    · split_ifs at hv₂ with h2
      · exact hne (freshAt_reveal_unique A χ S₀ U₀ w h1 hv₁ h2 hv₂)
      · exact absurd hv₂ (Finset.notMem_empty _)
    · exact absurd hv₁ (Finset.notMem_empty _)
  rw [hset, Finset.card_biUnion hdisj]
  apply Finset.sum_congr rfl; intro t _
  split_ifs <;> simp
private lemma sEpoch_mono_step2 {n : ℕ} {δ₀ : ℝ} (hδ : 0 < δ₀) {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) :
    sEpoch n δ₀ m₂ ≤ sEpoch n δ₀ m₁ := by
  unfold sEpoch
  have hpow : (2 : ℝ) ^ (-(m₂ : ℤ)) ≤ (2 : ℝ) ^ (-(m₁ : ℤ)) :=
    zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
  have hmul : 0 ≤ δ₀ * Real.sqrt (n : ℝ) := by positivity
  nlinarith
private lemma two_B_macro_le_sEpoch {n : ℕ} {δ₀ : ℝ} (hadm : Phase2Admissible n δ₀)
    {m : Fin (M_epochs n)} :
    2 * (B_macro n : ℝ) ≤ (2 / 100000 : ℝ) * sEpoch n δ₀ (m.1 + 1) := by
  have h1 : 100000 * (B_macro n : ℝ) * (L_max n : ℝ) ^ 3 ≤ sEpoch n δ₀ (M_epochs n) :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hadm.2.2.2.2.2
  have h2 : sEpoch n δ₀ (M_epochs n) ≤ sEpoch n δ₀ (m.1 + 1) :=
    sEpoch_mono_step2 hadm.2.1 m.isLt
  have hL : (1000 : ℝ) ≤ (L_max n : ℝ) := L_max_ge_1000 hadm.1
  have hL3 : (1 : ℝ) ≤ (L_max n : ℝ) ^ 3 :=
    one_le_pow₀ (by linarith only [hL] : (1 : ℝ) ≤ (L_max n : ℝ))
  have hB_nn : (0 : ℝ) ≤ (B_macro n : ℝ) := Nat.cast_nonneg _
  nlinarith
private lemma batchLen_ge_32240 (n : ℕ) (δ₀ : ℝ) (em : ℕ) :
    32240 ≤ batchLen n δ₀ em := by
  unfold batchLen L_macro tPad tEarly tStar R0Param s2Param h2Param D_nu
  omega
private lemma freshAt_subset_three_parts {n : ℕ} (A : (Bool → Fin n → Fin n)) (χ : Fin n → Bool)
    (S₀ U₀ : Finset (Fin n)) (w : List Bool) (t : ℕ) :
    freshAt A χ S₀ U₀ w t ⊆
      firstFreshAt A χ S₀ U₀ w t ∪
        ((freshBirthUold A χ S₀ U₀ w t ∩ freshAt A χ S₀ U₀ w t) ∪
          freshRemAt A χ S₀ U₀ w t) := by
  intro v hv
  by_cases h1 : v ∈ firstFreshAt A χ S₀ U₀ w t
  · exact Finset.mem_union_left _ h1
  · by_cases h2 : v ∈ freshBirthUold A χ S₀ U₀ w t
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨h2, hv⟩))
    · refine Finset.mem_union_right _ (Finset.mem_union_right _ ?_)
      unfold freshRemAt
      exact Finset.mem_sdiff.mpr ⟨hv, fun h => by
        rcases Finset.mem_union.mp h with ha | hb
        · exact h1 ha
        · exact h2 hb⟩
theorem step2_Abirth_Uold_expect_le
    (step1_Ffresh_rem_expect_le : freshRemainder)
    (birth_subprob_domination_hit : hitBound)
    (birth_subprob_domination_nonHit_uncond : missBound)
    (birth_subprob_domination_nonHit_cond : conditionalMissBound)
    (lemma5_1_telescoping : telescopingEstimate) {n : ℕ} [NeZero n] {δ₀ : ℝ}
    (hadm : Phase2Admissible n δ₀) {m : Fin (M_epochs n)} (D : MacroGoodData n δ₀ m)
    (τ : ℕ) (hτ : τ ≤ batchLen n δ₀ (m.1 + 1)) :
    mean (localProb D) (fun z =>
      ((freshBirthUold (patchDFA D.val.1 (freshDomain D) z.1) D.val.2.1 D.val.2.2.1 D.val.2.2.2
        (localWord D z.1 z.2) τ).card : ℝ)) ≤
      (1003 / 10000 : ℝ) * sEpoch n δ₀ (m.1 + 1) := by
  classical
  set L := batchLen n δ₀ (m.1 + 1)
  set sm := sEpoch n δ₀ (m.1 + 1)
  let a : ℕ → ℝ := fun τ' =>
    mean (localProb D) (fun z =>
      ((freshBirthUold (patchDFA D.val.1 (freshDomain D) z.1) D.val.2.1 D.val.2.2.1 D.val.2.2.2
        (localWord D z.1 z.2) τ').card : ℝ))
  have hne : (Finset.range (L + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos L)⟩
  set a_max : ℝ := (Finset.range (L + 1)).sup' hne a
  have ha_le_max : ∀ τ' ≤ L, a τ' ≤ a_max := fun τ' hτ' =>
    Finset.le_sup' a (Finset.mem_range.mpr (Nat.lt_succ_of_le hτ'))
  have ha_nonneg : ∀ τ', 0 ≤ a τ' := fun τ' =>
    expect_nonneg _ _ fun _ => Nat.cast_nonneg _
  have ha_max_nn : 0 ≤ a_max := le_trans (ha_nonneg 0) (ha_le_max 0 (Nat.zero_le L))
  have hstep : ∀ τ' ≤ L,
      a τ' ≤
        (2 * alphaTilt ^ 2 * M_ub * (2123 / 10000 : ℝ) +
          (2 / 100000 : ℝ) +
          Lambda2 * (1777 / 100000 : ℝ) * 2 +
          Lambda2 * alphaTilt * (58 / 100 : ℝ) * (2123 / 10000 : ℝ)) * sm +
        (Lambda2 * alphaTilt * (2123 / 10000 : ℝ)) * a_max := by
    intro τ' hτ'
    have hdet_ub : ∀ z : ((freshDomain D) → Fin n) × MacroBlockAux n δ₀ (m.1 + 1),
        ((freshBirthUold (patchDFA D.val.1 (freshDomain D) z.1) D.val.2.1 D.val.2.2.1 D.val.2.2.2
            (localWord D z.1 z.2) τ').card : ℝ) ≤
        (∑ t ∈ Finset.range τ',
          if isHitStepAt D z.1 z.2 t ∧ (localWord D z.1 z.2)[t]? = some true then
            (((freshAt (patchDFA D.val.1 (freshDomain D) z.1) D.val.2.1 D.val.2.2.1 D.val.2.2.2
                (localWord D z.1 z.2) t).filter (fun v =>
              E_Uold D (patchDFA D.val.1 (freshDomain D) z.1 true v)
                (((localWord D z.1 z.2).drop (t + 1)).take (τ' - (t + 1))))).card : ℝ)
          else 0) +
        (2 * (B_macro n : ℝ)) +
        (∑ t ∈ Finset.range τ',
          if ¬ isHitStepAt D z.1 z.2 t ∧ (localWord D z.1 z.2)[t]? = some true then
            let excl :=
              if L_macro n ≤ t ∧ (t - L_macro n) % (1 + dEpoch n δ₀ (m.1 + 1)) = 0 then
                localWinners D z.1 z.2
              else ∅
            (((firstFreshAt (patchDFA D.val.1 (freshDomain D) z.1) D.val.2.1 D.val.2.2.1 D.val.2.2.2
                (localWord D z.1 z.2) t \ excl).filter (fun v =>
              E_Uold D (patchDFA D.val.1 (freshDomain D) z.1 true v)
                (((localWord D z.1 z.2).drop (t + 1)).take (τ' - (t + 1))))).card : ℝ)
          else 0) +
        (∑ t ∈ Finset.range τ',
          if ¬ isHitStepAt D z.1 z.2 t ∧ (localWord D z.1 z.2)[t]? = some true then
            let excl :=
              if L_macro n ≤ t ∧ (t - L_macro n) % (1 + dEpoch n δ₀ (m.1 + 1)) = 0 then
                localWinners D z.1 z.2
              else ∅
            ((((freshBirthUold (patchDFA D.val.1 (freshDomain D) z.1) D.val.2.1 D.val.2.2.1 D.val.2.2.2
                  (localWord D z.1 z.2) t ∩
                freshAt (patchDFA D.val.1 (freshDomain D) z.1) D.val.2.1 D.val.2.2.1 D.val.2.2.2
                  (localWord D z.1 z.2) t) \ excl).filter (fun v =>
              E_Uold D (patchDFA D.val.1 (freshDomain D) z.1 true v)
                (((localWord D z.1 z.2).drop (t + 1)).take (τ' - (t + 1))))).card : ℝ)
          else 0) +
        (∑ t ∈ Finset.range τ',
          if ¬ isHitStepAt D z.1 z.2 t ∧ (localWord D z.1 z.2)[t]? = some true then
            let excl :=
              if L_macro n ≤ t ∧ (t - L_macro n) % (1 + dEpoch n δ₀ (m.1 + 1)) = 0 then
                localWinners D z.1 z.2
              else ∅
            (((freshRemAt (patchDFA D.val.1 (freshDomain D) z.1) D.val.2.1 D.val.2.2.1 D.val.2.2.2
                (localWord D z.1 z.2) t \ excl).filter (fun v =>
              E_Uold D (patchDFA D.val.1 (freshDomain D) z.1 true v)
                (((localWord D z.1 z.2).drop (t + 1)).take (τ' - (t + 1))))).card : ℝ)
          else 0) := by
      intro z
      set A := patchDFA D.val.1 (freshDomain D) z.1
      set w := localWord D z.1 z.2
      have hunion :
          (freshBirthUold A D.val.2.1 D.val.2.2.1 D.val.2.2.2 w τ').card ≤
            ∑ t ∈ Finset.range τ',
              if w[t]? = some true then
                ((freshAt A D.val.2.1 D.val.2.2.1 D.val.2.2.2 w t).filter (fun v =>
                  E_Uold D (A true v) ((w.drop (t + 1)).take (τ' - (t + 1))))).card
              else 0 := by
        have hsub : freshBirthUold A D.val.2.1 D.val.2.2.1 D.val.2.2.2 w τ' ⊆
            (Finset.range τ').biUnion (fun t =>
              if w[t]? = some true then
                ((freshAt A D.val.2.1 D.val.2.2.1 D.val.2.2.2 w t).filter (fun v =>
                  E_Uold D (A true v) ((w.drop (t + 1)).take (τ' - (t + 1))))).image
                  (fun v => applyWord A ((w.drop (t + 1)).take (τ' - (t + 1))) (A true v))
              else ∅) := by
          intro x hx
          rcases (Finset.mem_filter.mp hx).2 with ⟨t, ht, hwt, v, hv, hBU, hnotB, happ⟩
          rw [Finset.mem_biUnion]
          refine ⟨t, Finset.mem_range.mpr ht, ?_⟩
          simp only [hwt, ↓reduceIte, Finset.mem_image]
          refine ⟨v, Finset.mem_filter.mpr ⟨hv, ?_⟩, happ⟩
          exact ⟨(survivesInBU_patchDFA_congr D z.1 _ _).1.mp hBU,
            fun hB => hnotB ((survivesInBlue_patchDFA_congr D z.1 _ _).mpr hB)⟩
        refine le_trans (Finset.card_le_card hsub) (le_trans Finset.card_biUnion_le ?_)
        apply Finset.sum_le_sum; intro t _
        split_ifs
        · exact Finset.card_image_le
        · simp
      have hsplit_t : ∀ t ∈ Finset.range τ',
          (if w[t]? = some true then
            ((freshAt A D.val.2.1 D.val.2.2.1 D.val.2.2.2 w t).filter (fun v =>
              E_Uold D (A true v) ((w.drop (t + 1)).take (τ' - (t + 1))))).card
          else 0) ≤
          (if isHitStepAt D z.1 z.2 t ∧ w[t]? = some true then
            ((freshAt A D.val.2.1 D.val.2.2.1 D.val.2.2.2 w t).filter (fun v =>
              E_Uold D (A true v) ((w.drop (t + 1)).take (τ' - (t + 1))))).card
          else 0) +
          (if w[t]? = some true then (freshAt A D.val.2.1 D.val.2.2.1 D.val.2.2.2 w t ∩ localWinners D z.1 z.2).card else 0) +
          (if ¬ isHitStepAt D z.1 z.2 t ∧ w[t]? = some true then
            let excl :=
              if L_macro n ≤ t ∧ (t - L_macro n) % (1 + dEpoch n δ₀ (m.1 + 1)) = 0 then
                localWinners D z.1 z.2
              else ∅
            ((firstFreshAt A D.val.2.1 D.val.2.2.1 D.val.2.2.2 w t \ excl).filter (fun v =>
              E_Uold D (A true v) ((w.drop (t + 1)).take (τ' - (t + 1))))).card
          else 0) +
          (if ¬ isHitStepAt D z.1 z.2 t ∧ w[t]? = some true then
            let excl :=
              if L_macro n ≤ t ∧ (t - L_macro n) % (1 + dEpoch n δ₀ (m.1 + 1)) = 0 then
                localWinners D z.1 z.2
              else ∅
            (((freshBirthUold A D.val.2.1 D.val.2.2.1 D.val.2.2.2 w t ∩ freshAt A D.val.2.1 D.val.2.2.1 D.val.2.2.2 w t) \ excl).filter (fun v =>
              E_Uold D (A true v) ((w.drop (t + 1)).take (τ' - (t + 1))))).card
          else 0) +
          (if ¬ isHitStepAt D z.1 z.2 t ∧ w[t]? = some true then
            let excl :=
              if L_macro n ≤ t ∧ (t - L_macro n) % (1 + dEpoch n δ₀ (m.1 + 1)) = 0 then
                localWinners D z.1 z.2
              else ∅
            ((freshRemAt A D.val.2.1 D.val.2.2.1 D.val.2.2.2 w t \ excl).filter (fun v =>
              E_Uold D (A true v) ((w.drop (t + 1)).take (τ' - (t + 1))))).card
          else 0) := by
        intro t _
        by_cases hwt : w[t]? = some true
        · by_cases hhit : isHitStepAt D z.1 z.2 t
          · simp [hwt, hhit]
          · simp only [hwt, hhit, not_false_eq_true, and_self, ↓reduceIte, false_and, zero_add]
            set excl : Finset (Fin n) :=
              if L_macro n ≤ t ∧ (t - L_macro n) % (1 + dEpoch n δ₀ (m.1 + 1)) = 0 then
                localWinners D z.1 z.2
              else ∅
            have hexcl_sub : excl ⊆ localWinners D z.1 z.2 := by
              dsimp only [excl]; split_ifs; exact Finset.Subset.refl _; exact Finset.empty_subset _
            set P : Fin n → Prop := fun v => E_Uold D (A true v) ((w.drop (t + 1)).take (τ' - (t + 1)))
            have hcov : (freshAt A D.val.2.1 D.val.2.2.1 D.val.2.2.2 w t).filter P ⊆
                (freshAt A D.val.2.1 D.val.2.2.1 D.val.2.2.2 w t ∩ localWinners D z.1 z.2) ∪
                ((firstFreshAt A D.val.2.1 D.val.2.2.1 D.val.2.2.2 w t \ excl).filter P ∪
                 (((freshBirthUold A D.val.2.1 D.val.2.2.1 D.val.2.2.2 w t ∩ freshAt A D.val.2.1 D.val.2.2.1 D.val.2.2.2 w t) \ excl).filter P ∪
                  (freshRemAt A D.val.2.1 D.val.2.2.1 D.val.2.2.2 w t \ excl).filter P)) := by
              intro v hv
              obtain ⟨hvF, hvP⟩ := Finset.mem_filter.mp hv
              by_cases hve : v ∈ excl
              · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hvF, hexcl_sub hve⟩)
              · refine Finset.mem_union_right _ ?_
                have h3 := freshAt_subset_three_parts A D.val.2.1 D.val.2.2.1 D.val.2.2.2 w t hvF
                rcases Finset.mem_union.mp h3 with h1 | h23
                · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨h1, hve⟩, hvP⟩)
                · rcases Finset.mem_union.mp h23 with h2 | h3'
                  · exact Finset.mem_union_right _ (Finset.mem_union_left _
                      (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨h2, hve⟩, hvP⟩))
                  · exact Finset.mem_union_right _ (Finset.mem_union_right _
                      (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨h3', hve⟩, hvP⟩))
            have hcard := Finset.card_le_card hcov
            have h1 := Finset.card_union_le
              (freshAt A D.val.2.1 D.val.2.2.1 D.val.2.2.2 w t ∩ localWinners D z.1 z.2)
              ((firstFreshAt A D.val.2.1 D.val.2.2.1 D.val.2.2.2 w t \ excl).filter P ∪
                (((freshBirthUold A D.val.2.1 D.val.2.2.1 D.val.2.2.2 w t ∩ freshAt A D.val.2.1 D.val.2.2.1 D.val.2.2.2 w t) \ excl).filter P ∪
                 (freshRemAt A D.val.2.1 D.val.2.2.1 D.val.2.2.2 w t \ excl).filter P))
            have h2 := Finset.card_union_le
              ((firstFreshAt A D.val.2.1 D.val.2.2.1 D.val.2.2.2 w t \ excl).filter P)
              (((freshBirthUold A D.val.2.1 D.val.2.2.1 D.val.2.2.2 w t ∩ freshAt A D.val.2.1 D.val.2.2.1 D.val.2.2.2 w t) \ excl).filter P ∪
                (freshRemAt A D.val.2.1 D.val.2.2.1 D.val.2.2.2 w t \ excl).filter P)
            have h3 := Finset.card_union_le
              (((freshBirthUold A D.val.2.1 D.val.2.2.1 D.val.2.2.2 w t ∩ freshAt A D.val.2.1 D.val.2.2.1 D.val.2.2.2 w t) \ excl).filter P)
              ((freshRemAt A D.val.2.1 D.val.2.2.1 D.val.2.2.2 w t \ excl).filter P)
            dsimp only [P] at hcard h1 h2 h3
            omega
        · simp [hwt]
      have hwin : (∑ t ∈ Finset.range τ',
          if w[t]? = some true then (freshAt A D.val.2.1 D.val.2.2.1 D.val.2.2.2 w t ∩ localWinners D z.1 z.2).card else 0) ≤
          2 * B_macro n :=
        le_trans (sum_freshAt_inter_card_le A D.val.2.1 D.val.2.2.1 D.val.2.2.2 (localWinners D z.1 z.2) w τ')
          (localWinners_spec D z.1 z.2).1
      have hnat : (freshBirthUold A D.val.2.1 D.val.2.2.1 D.val.2.2.2 w τ').card ≤
          (∑ t ∈ Finset.range τ',
            if isHitStepAt D z.1 z.2 t ∧ w[t]? = some true then
              ((freshAt A D.val.2.1 D.val.2.2.1 D.val.2.2.2 w t).filter (fun v =>
                E_Uold D (A true v) ((w.drop (t + 1)).take (τ' - (t + 1))))).card
            else 0) +
          2 * B_macro n +
          (∑ t ∈ Finset.range τ',
            if ¬ isHitStepAt D z.1 z.2 t ∧ w[t]? = some true then
              let excl :=
                if L_macro n ≤ t ∧ (t - L_macro n) % (1 + dEpoch n δ₀ (m.1 + 1)) = 0 then
                  localWinners D z.1 z.2
                else ∅
              ((firstFreshAt A D.val.2.1 D.val.2.2.1 D.val.2.2.2 w t \ excl).filter (fun v =>
                E_Uold D (A true v) ((w.drop (t + 1)).take (τ' - (t + 1))))).card
            else 0) +
          (∑ t ∈ Finset.range τ',
            if ¬ isHitStepAt D z.1 z.2 t ∧ w[t]? = some true then
              let excl :=
                if L_macro n ≤ t ∧ (t - L_macro n) % (1 + dEpoch n δ₀ (m.1 + 1)) = 0 then
                  localWinners D z.1 z.2
                else ∅
              (((freshBirthUold A D.val.2.1 D.val.2.2.1 D.val.2.2.2 w t ∩ freshAt A D.val.2.1 D.val.2.2.1 D.val.2.2.2 w t) \ excl).filter (fun v =>
                E_Uold D (A true v) ((w.drop (t + 1)).take (τ' - (t + 1))))).card
            else 0) +
          (∑ t ∈ Finset.range τ',
            if ¬ isHitStepAt D z.1 z.2 t ∧ w[t]? = some true then
              let excl :=
                if L_macro n ≤ t ∧ (t - L_macro n) % (1 + dEpoch n δ₀ (m.1 + 1)) = 0 then
                  localWinners D z.1 z.2
                else ∅
              ((freshRemAt A D.val.2.1 D.val.2.2.1 D.val.2.2.2 w t \ excl).filter (fun v =>
                E_Uold D (A true v) ((w.drop (t + 1)).take (τ' - (t + 1))))).card
            else 0) := by
        have hsum := Finset.sum_le_sum hsplit_t
        simp only [Finset.sum_add_distrib] at hsum
        dsimp only at hsum ⊢
        omega
      have hcast : ((freshBirthUold A D.val.2.1 D.val.2.2.1 D.val.2.2.2 w τ').card : ℝ) ≤ _ :=
        Nat.cast_le.mpr hnat
      push_cast at hcast
      exact hcast
    have hexp_le := FinProb.expect_mono (localProb D) hdet_ub
    simp only [FinProb.expect_add, FinProb.expect_const, FinProb.expect_sum] at hexp_le
    have hsum_mu : ∑ t ∈ Finset.range τ', muEUold D (τ' - (t + 1)) ≤ (2123 / 10000 : ℝ) := by
      have hbij : ∑ t ∈ Finset.range τ', muEUold D (τ' - (t + 1)) =
          ∑ d ∈ Finset.range τ', muEUold D d := by
        refine Finset.sum_bij (fun t _ => τ' - (t + 1))
          (fun t ht => Finset.mem_range.mpr (by have := Finset.mem_range.mp ht; omega))
          (fun t₁ ht₁ t₂ ht₂ h => by
            have := Finset.mem_range.mp ht₁; have := Finset.mem_range.mp ht₂; omega)
          (fun d hd => ⟨τ' - (d + 1), Finset.mem_range.mpr (by have := Finset.mem_range.mp hd; omega),
            by have := Finset.mem_range.mp hd; omega⟩)
          (fun _ _ => rfl)
      rw [hbij]
      exact muEUold_sum_le D τ' hτ'
    have hsm_nn : 0 ≤ sm := by unfold sm sEpoch; have hδ := hadm.2.1; positivity
    have hΛ_nn : 0 ≤ Lambda2 := by unfold Lambda2 M_ub; positivity
    have hα_nn : 0 ≤ alphaTilt := alphaTilt_nonneg
    have hT1 :
        (∑ t ∈ Finset.range τ',
          mean (localProb D) (fun z =>
            if isHitStepAt D z.1 z.2 t ∧ (localWord D z.1 z.2)[t]? = some true then
              (((freshAt (patchDFA D.val.1 (freshDomain D) z.1) D.val.2.1 D.val.2.2.1 D.val.2.2.2
                  (localWord D z.1 z.2) t).filter (fun v =>
                E_Uold D (patchDFA D.val.1 (freshDomain D) z.1 true v)
                  (((localWord D z.1 z.2).drop (t + 1)).take (τ' - (t + 1))))).card : ℝ)
            else 0)) ≤
        2 * alphaTilt ^ 2 * M_ub * (2123 / 10000 : ℝ) * sm := by
      calc _ ≤ ∑ t ∈ Finset.range τ', 2 * alphaTilt ^ 2 * M_ub * sm * muEUold D (τ' - (t + 1)) := by
            apply Finset.sum_le_sum; intro t ht
            exact birth_subprob_domination_hit hadm D t τ' (Finset.mem_range.mp ht) hτ' (E_Uold D)
        _ = 2 * alphaTilt ^ 2 * M_ub * sm * ∑ t ∈ Finset.range τ', muEUold D (τ' - (t + 1)) := by
            rw [← Finset.mul_sum]
        _ ≤ 2 * alphaTilt ^ 2 * M_ub * sm * (2123 / 10000 : ℝ) := by
            have hcoeff : 0 ≤ 2 * alphaTilt ^ 2 * M_ub * sm := by unfold M_ub; positivity
            exact mul_le_mul_of_nonneg_left hsum_mu hcoeff
        _ = 2 * alphaTilt ^ 2 * M_ub * (2123 / 10000 : ℝ) * sm := by ring
    have hT2 : 2 * (B_macro n : ℝ) ≤ (2 / 100000 : ℝ) * sm := two_B_macro_le_sEpoch hadm
    have hT3 :
        (∑ t ∈ Finset.range τ',
          mean (localProb D) (fun z =>
            if ¬ isHitStepAt D z.1 z.2 t ∧ (localWord D z.1 z.2)[t]? = some true then
              let excl :=
                if L_macro n ≤ t ∧ (t - L_macro n) % (1 + dEpoch n δ₀ (m.1 + 1)) = 0 then
                  localWinners D z.1 z.2
                else ∅
              (((firstFreshAt (patchDFA D.val.1 (freshDomain D) z.1) D.val.2.1 D.val.2.2.1 D.val.2.2.2
                  (localWord D z.1 z.2) t \ excl).filter (fun v =>
                E_Uold D (patchDFA D.val.1 (freshDomain D) z.1 true v)
                  (((localWord D z.1 z.2).drop (t + 1)).take (τ' - (t + 1))))).card : ℝ)
            else 0)) ≤
        Lambda2 * (1777 / 100000 : ℝ) * 2 * sm := by
      have hper : ∀ t ∈ Finset.range τ',
          mean (localProb D) (fun z =>
            if ¬ isHitStepAt D z.1 z.2 t ∧ (localWord D z.1 z.2)[t]? = some true then
              let excl :=
                if L_macro n ≤ t ∧ (t - L_macro n) % (1 + dEpoch n δ₀ (m.1 + 1)) = 0 then
                  localWinners D z.1 z.2
                else ∅
              (((firstFreshAt (patchDFA D.val.1 (freshDomain D) z.1) D.val.2.1 D.val.2.2.1 D.val.2.2.2
                  (localWord D z.1 z.2) t \ excl).filter (fun v =>
                E_Uold D (patchDFA D.val.1 (freshDomain D) z.1 true v)
                  (((localWord D z.1 z.2).drop (t + 1)).take (τ' - (t + 1))))).card : ℝ)
            else 0) ≤
          Lambda2 * (1777 / 100000 : ℝ) *
            mean (localProb D) (fun z =>
              if (localWord D z.1 z.2)[t]? = some true then
                ((firstFreshAt (patchDFA D.val.1 (freshDomain D) z.1) D.val.2.1 D.val.2.2.1 D.val.2.2.2
                  (localWord D z.1 z.2) t).card : ℝ)
              else 0) := by
        intro t ht
        have hdom := birth_subprob_domination_nonHit_cond hadm D t τ' (Finset.mem_range.mp ht) hτ'
          (fun A w s => firstFreshAt A D.val.2.1 D.val.2.2.1 D.val.2.2.2 w s)
          (fun Y mb => Finset.filter_subset _ _)
          (firstFreshAt_adapted D t) (E_Uold D)
        have hmu := (muEUold_pointwise_le lemma5_1_telescoping) hadm D (τ' - (t + 1)) (by omega)
        have hexp_nn : 0 ≤ mean (localProb D) (fun z =>
            if (localWord D z.1 z.2)[t]? = some true then
              ((firstFreshAt (patchDFA D.val.1 (freshDomain D) z.1) D.val.2.1 D.val.2.2.1 D.val.2.2.2
                (localWord D z.1 z.2) t).card : ℝ)
            else 0) := expect_nonneg _ _ fun z => by split_ifs <;> first | exact Nat.cast_nonneg _ | exact le_rfl
        calc _ ≤ Lambda2 * mean (localProb D) (fun z =>
                if (localWord D z.1 z.2)[t]? = some true then
                  ((firstFreshAt (patchDFA D.val.1 (freshDomain D) z.1) D.val.2.1 D.val.2.2.1 D.val.2.2.2
                    (localWord D z.1 z.2) t).card : ℝ)
                else 0) * muEUold D (τ' - (t + 1)) := hdom
          _ ≤ Lambda2 * mean (localProb D) (fun z =>
                if (localWord D z.1 z.2)[t]? = some true then
                  ((firstFreshAt (patchDFA D.val.1 (freshDomain D) z.1) D.val.2.1 D.val.2.2.1 D.val.2.2.2
                    (localWord D z.1 z.2) t).card : ℝ)
                else 0) * (1777 / 100000 : ℝ) :=
              mul_le_mul_of_nonneg_left hmu (mul_nonneg hΛ_nn hexp_nn)
          _ = Lambda2 * (1777 / 100000 : ℝ) * mean (localProb D) (fun z =>
                if (localWord D z.1 z.2)[t]? = some true then
                  ((firstFreshAt (patchDFA D.val.1 (freshDomain D) z.1) D.val.2.1 D.val.2.2.1 D.val.2.2.2
                    (localWord D z.1 z.2) t).card : ℝ)
                else 0) := by ring
      have hsum_first :
          mean (localProb D) (fun z =>
            ∑ t ∈ Finset.range τ',
              if (localWord D z.1 z.2)[t]? = some true then
                ((firstFreshAt (patchDFA D.val.1 (freshDomain D) z.1) D.val.2.1 D.val.2.2.1 D.val.2.2.2
                  (localWord D z.1 z.2) t).card : ℝ)
              else 0) ≤ 2 * sm := by
        calc _ ≤ mean (localProb D) (fun _ => (D.val.2.2.1.card : ℝ)) := by
              apply FinProb.expect_mono; intro z
              have hle := sum_firstFreshAt_card_le (patchDFA D.val.1 (freshDomain D) z.1) D.val.2.1 D.val.2.2.1 D.val.2.2.2
                (localWord D z.1 z.2) τ'
              have hcast : ((∑ t ∈ Finset.range τ',
                  if (localWord D z.1 z.2)[t]? = some true then
                    (firstFreshAt (patchDFA D.val.1 (freshDomain D) z.1) D.val.2.1 D.val.2.2.1 D.val.2.2.2
                      (localWord D z.1 z.2) t).card
                  else 0 : ℕ) : ℝ) ≤ (D.val.2.2.1.card : ℝ) := Nat.cast_le.mpr hle
              simpa only [Nat.cast_sum, apply_ite Nat.cast, Nat.cast_zero] using hcast
          _ = (D.val.2.2.1.card : ℝ) := FinProb.expect_const _ _
          _ ≤ 2 * sm := D.property.2.2.2.2.2.2.2.2.1
      calc _ ≤ ∑ t ∈ Finset.range τ',
              Lambda2 * (1777 / 100000 : ℝ) *
                mean (localProb D) (fun z =>
                  if (localWord D z.1 z.2)[t]? = some true then
                    ((firstFreshAt (patchDFA D.val.1 (freshDomain D) z.1) D.val.2.1 D.val.2.2.1 D.val.2.2.2
                      (localWord D z.1 z.2) t).card : ℝ)
                  else 0) := Finset.sum_le_sum hper
        _ = Lambda2 * (1777 / 100000 : ℝ) *
              mean (localProb D) (fun z =>
                ∑ t ∈ Finset.range τ',
                  if (localWord D z.1 z.2)[t]? = some true then
                    ((firstFreshAt (patchDFA D.val.1 (freshDomain D) z.1) D.val.2.1 D.val.2.2.1 D.val.2.2.2
                      (localWord D z.1 z.2) t).card : ℝ)
                  else 0) := by rw [← Finset.mul_sum, FinProb.expect_sum]
        _ ≤ Lambda2 * (1777 / 100000 : ℝ) * (2 * sm) :=
              mul_le_mul_of_nonneg_left hsum_first (by positivity)
        _ = Lambda2 * (1777 / 100000 : ℝ) * 2 * sm := by ring
    have hT4 :
        (∑ t ∈ Finset.range τ',
          mean (localProb D) (fun z =>
            if ¬ isHitStepAt D z.1 z.2 t ∧ (localWord D z.1 z.2)[t]? = some true then
              let excl :=
                if L_macro n ≤ t ∧ (t - L_macro n) % (1 + dEpoch n δ₀ (m.1 + 1)) = 0 then
                  localWinners D z.1 z.2
                else ∅
              ((((freshBirthUold (patchDFA D.val.1 (freshDomain D) z.1) D.val.2.1 D.val.2.2.1 D.val.2.2.2
                    (localWord D z.1 z.2) t ∩
                  freshAt (patchDFA D.val.1 (freshDomain D) z.1) D.val.2.1 D.val.2.2.1 D.val.2.2.2
                    (localWord D z.1 z.2) t) \ excl).filter (fun v =>
                E_Uold D (patchDFA D.val.1 (freshDomain D) z.1 true v)
                  (((localWord D z.1 z.2).drop (t + 1)).take (τ' - (t + 1))))).card : ℝ)
            else 0)) ≤
        Lambda2 * alphaTilt * (2123 / 10000 : ℝ) * a_max := by
      have hper : ∀ t ∈ Finset.range τ',
          mean (localProb D) (fun z =>
            if ¬ isHitStepAt D z.1 z.2 t ∧ (localWord D z.1 z.2)[t]? = some true then
              let excl :=
                if L_macro n ≤ t ∧ (t - L_macro n) % (1 + dEpoch n δ₀ (m.1 + 1)) = 0 then
                  localWinners D z.1 z.2
                else ∅
              ((((freshBirthUold (patchDFA D.val.1 (freshDomain D) z.1) D.val.2.1 D.val.2.2.1 D.val.2.2.2
                    (localWord D z.1 z.2) t ∩
                  freshAt (patchDFA D.val.1 (freshDomain D) z.1) D.val.2.1 D.val.2.2.1 D.val.2.2.2
                    (localWord D z.1 z.2) t) \ excl).filter (fun v =>
                E_Uold D (patchDFA D.val.1 (freshDomain D) z.1 true v)
                  (((localWord D z.1 z.2).drop (t + 1)).take (τ' - (t + 1))))).card : ℝ)
            else 0) ≤
          Lambda2 * alphaTilt * a_max * muEUold D (τ' - (t + 1)) := by
        intro t ht
        have ht_lt : t < τ' := Finset.mem_range.mp ht
        have hdom := birth_subprob_domination_nonHit_uncond hadm D t τ' ht_lt hτ'
          (fun A w s => freshBirthUold A D.val.2.1 D.val.2.2.1 D.val.2.2.2 w s ∩ freshAt A D.val.2.1 D.val.2.2.1 D.val.2.2.2 w s)
          (fun Y mb => Finset.inter_subset_right)
          (freshBirthUold_inter_adapted D t) (E_Uold D)
        have hinter_le :
            mean (localProb D) (fun z =>
              (((freshBirthUold (patchDFA D.val.1 (freshDomain D) z.1) D.val.2.1 D.val.2.2.1 D.val.2.2.2
                  (localWord D z.1 z.2) t ∩
                freshAt (patchDFA D.val.1 (freshDomain D) z.1) D.val.2.1 D.val.2.2.1 D.val.2.2.2
                  (localWord D z.1 z.2) t).card : ℝ))) ≤ a_max :=
          le_trans (FinProb.expect_mono _ fun z =>
            Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_left))
            (ha_le_max t (le_trans (le_of_lt ht_lt) hτ'))
        exact le_trans hdom (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hinter_le (mul_nonneg hΛ_nn hα_nn))
          (muEUold_nonneg D (τ' - (t + 1))))
      calc _ ≤ ∑ t ∈ Finset.range τ', Lambda2 * alphaTilt * a_max * muEUold D (τ' - (t + 1)) :=
            Finset.sum_le_sum hper
        _ = Lambda2 * alphaTilt * a_max * ∑ t ∈ Finset.range τ', muEUold D (τ' - (t + 1)) := by
            rw [← Finset.mul_sum]
        _ ≤ Lambda2 * alphaTilt * a_max * (2123 / 10000 : ℝ) :=
            mul_le_mul_of_nonneg_left hsum_mu (mul_nonneg (mul_nonneg hΛ_nn hα_nn) ha_max_nn)
        _ = Lambda2 * alphaTilt * (2123 / 10000 : ℝ) * a_max := by ring
    have hT5 :
        (∑ t ∈ Finset.range τ',
          mean (localProb D) (fun z =>
            if ¬ isHitStepAt D z.1 z.2 t ∧ (localWord D z.1 z.2)[t]? = some true then
              let excl :=
                if L_macro n ≤ t ∧ (t - L_macro n) % (1 + dEpoch n δ₀ (m.1 + 1)) = 0 then
                  localWinners D z.1 z.2
                else ∅
              (((freshRemAt (patchDFA D.val.1 (freshDomain D) z.1) D.val.2.1 D.val.2.2.1 D.val.2.2.2
                  (localWord D z.1 z.2) t \ excl).filter (fun v =>
                E_Uold D (patchDFA D.val.1 (freshDomain D) z.1 true v)
                  (((localWord D z.1 z.2).drop (t + 1)).take (τ' - (t + 1))))).card : ℝ)
            else 0)) ≤
        Lambda2 * alphaTilt * (58 / 100 : ℝ) * (2123 / 10000 : ℝ) * sm := by
      have hper : ∀ t ∈ Finset.range τ',
          mean (localProb D) (fun z =>
            if ¬ isHitStepAt D z.1 z.2 t ∧ (localWord D z.1 z.2)[t]? = some true then
              let excl :=
                if L_macro n ≤ t ∧ (t - L_macro n) % (1 + dEpoch n δ₀ (m.1 + 1)) = 0 then
                  localWinners D z.1 z.2
                else ∅
              (((freshRemAt (patchDFA D.val.1 (freshDomain D) z.1) D.val.2.1 D.val.2.2.1 D.val.2.2.2
                  (localWord D z.1 z.2) t \ excl).filter (fun v =>
                E_Uold D (patchDFA D.val.1 (freshDomain D) z.1 true v)
                  (((localWord D z.1 z.2).drop (t + 1)).take (τ' - (t + 1))))).card : ℝ)
            else 0) ≤
          Lambda2 * alphaTilt * ((58 / 100 : ℝ) * sm) * muEUold D (τ' - (t + 1)) := by
        intro t ht
        have ht_lt : t < τ' := Finset.mem_range.mp ht
        have hdom := birth_subprob_domination_nonHit_uncond hadm D t τ' ht_lt hτ'
          (fun A w s => freshRemAt A D.val.2.1 D.val.2.2.1 D.val.2.2.2 w s)
          (fun Y mb => Finset.sdiff_subset)
          (freshRemAt_adapted D t) (E_Uold D)
        have hrem := step1_Ffresh_rem_expect_le hadm D t (lt_of_lt_of_le ht_lt hτ')
        exact le_trans hdom (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hrem (mul_nonneg hΛ_nn hα_nn))
          (muEUold_nonneg D (τ' - (t + 1))))
      calc _ ≤ ∑ t ∈ Finset.range τ',
              Lambda2 * alphaTilt * ((58 / 100 : ℝ) * sm) * muEUold D (τ' - (t + 1)) :=
            Finset.sum_le_sum hper
        _ = Lambda2 * alphaTilt * ((58 / 100 : ℝ) * sm) *
              ∑ t ∈ Finset.range τ', muEUold D (τ' - (t + 1)) := by rw [← Finset.mul_sum]
        _ ≤ Lambda2 * alphaTilt * ((58 / 100 : ℝ) * sm) * (2123 / 10000 : ℝ) :=
            mul_le_mul_of_nonneg_left hsum_mu (by positivity)
        _ = Lambda2 * alphaTilt * (58 / 100 : ℝ) * (2123 / 10000 : ℝ) * sm := by ring
    linarith only [hexp_le, hT1, hT2, hT3, hT4, hT5]
  have hmax_le :
      a_max ≤
        (2 * alphaTilt ^ 2 * M_ub * (2123 / 10000 : ℝ) +
          (2 / 100000 : ℝ) +
          Lambda2 * (1777 / 100000 : ℝ) * 2 +
          Lambda2 * alphaTilt * (58 / 100 : ℝ) * (2123 / 10000 : ℝ)) * sm +
        (Lambda2 * alphaTilt * (2123 / 10000 : ℝ)) * a_max :=
    Finset.sup'_le hne a (fun τ' hτ' => hstep τ' (Nat.lt_succ_iff.mp (Finset.mem_range.mp hτ')))
  have hnum :
      2 * alphaTilt ^ 2 * M_ub * (2123 / 10000 : ℝ) +
        (2 / 100000 : ℝ) +
        Lambda2 * (1777 / 100000 : ℝ) * 2 +
        Lambda2 * alphaTilt * (58 / 100 : ℝ) * (2123 / 10000 : ℝ) ≤
      (1003 / 10000 : ℝ) * (1 - Lambda2 * alphaTilt * (2123 / 10000 : ℝ)) := by
    unfold Lambda2 M_ub alphaTilt
    norm_num
  have hdenom : 0 < 1 - Lambda2 * alphaTilt * (2123 / 10000 : ℝ) := by
    unfold Lambda2 M_ub alphaTilt
    norm_num
  have hsm_nn : 0 ≤ sm := by unfold sm sEpoch; have hδ := hadm.2.1; positivity
  have ha_max_bound : a_max ≤ (1003 / 10000 : ℝ) * sm := by
    nlinarith only [hmax_le, hnum, hdenom, hsm_nn]
  exact le_trans (ha_le_max τ hτ) ha_max_bound
theorem step2_local_reveal_expect_le
    (step1_Ffresh_rem_expect_le : freshRemainder)
    (birth_subprob_domination_hit : hitBound)
    (birth_subprob_domination_nonHit_uncond : missBound)
    (birth_subprob_domination_nonHit_cond : conditionalMissBound)
    (lemma5_1_telescoping : telescopingEstimate) {n : ℕ} [NeZero n] {δ₀ : ℝ}
    (hadm : Phase2Admissible n δ₀) {m : Fin (M_epochs n)} (D : MacroGoodData n δ₀ m) :
    mean (localProb D) (fun z =>
      (((localRun D z.1 z.2 (batchLen n δ₀ (m.1 + 1))).2.1 \ D.val.2.2.2).card : ℝ)) ≤
      (286 / 1000 : ℝ) * (batchLen n δ₀ (m.1 + 1) : ℝ) * sEpoch n δ₀ (m.1 + 1) := by
  classical
  set L := batchLen n δ₀ (m.1 + 1)
  set sm := sEpoch n δ₀ (m.1 + 1)
  let E_triv : Fin n → List Bool → Prop := fun _ _ => True
  have hdet_ub : ∀ z : ((freshDomain D) → Fin n) × MacroBlockAux n δ₀ (m.1 + 1),
      (((localRun D z.1 z.2 L).2.1 \ D.val.2.2.2).card : ℝ) ≤
      (D.val.2.2.1.card : ℝ) + (2 * (B_macro n : ℝ)) +
      (∑ t ∈ Finset.range L,
        if isHitStepAt D z.1 z.2 t ∧ (localWord D z.1 z.2)[t]? = some true then
          (((freshAt (patchDFA D.val.1 (freshDomain D) z.1) D.val.2.1 D.val.2.2.1 D.val.2.2.2
              (localWord D z.1 z.2) t).filter (fun v =>
            E_triv (patchDFA D.val.1 (freshDomain D) z.1 true v)
              (((localWord D z.1 z.2).drop (t + 1)).take (t + 1 - (t + 1))))).card : ℝ)
        else 0) +
      (∑ t ∈ Finset.range L,
        if ¬ isHitStepAt D z.1 z.2 t ∧ (localWord D z.1 z.2)[t]? = some true then
          let excl :=
            if L_macro n ≤ t ∧ (t - L_macro n) % (1 + dEpoch n δ₀ (m.1 + 1)) = 0 then
              localWinners D z.1 z.2
            else ∅
          ((((freshBirthUold (patchDFA D.val.1 (freshDomain D) z.1) D.val.2.1 D.val.2.2.1 D.val.2.2.2
                (localWord D z.1 z.2) t ∩
              freshAt (patchDFA D.val.1 (freshDomain D) z.1) D.val.2.1 D.val.2.2.1 D.val.2.2.2
                (localWord D z.1 z.2) t) \ excl).filter (fun v =>
            E_triv (patchDFA D.val.1 (freshDomain D) z.1 true v)
              (((localWord D z.1 z.2).drop (t + 1)).take (t + 1 - (t + 1))))).card : ℝ)
        else 0) +
      (∑ t ∈ Finset.range L,
        if ¬ isHitStepAt D z.1 z.2 t ∧ (localWord D z.1 z.2)[t]? = some true then
          let excl :=
            if L_macro n ≤ t ∧ (t - L_macro n) % (1 + dEpoch n δ₀ (m.1 + 1)) = 0 then
              localWinners D z.1 z.2
            else ∅
          (((freshRemAt (patchDFA D.val.1 (freshDomain D) z.1) D.val.2.1 D.val.2.2.1 D.val.2.2.2
              (localWord D z.1 z.2) t \ excl).filter (fun v =>
            E_triv (patchDFA D.val.1 (freshDomain D) z.1 true v)
              (((localWord D z.1 z.2).drop (t + 1)).take (t + 1 - (t + 1))))).card : ℝ)
        else 0) := by
    intro z
    set A := patchDFA D.val.1 (freshDomain D) z.1
    set w := localWord D z.1 z.2
    have hUeq : (localRun D z.1 z.2 L).2.1 = detRevAt A D.val.2.1 D.val.2.2.1 D.val.2.2.2 w L :=
      (localRun_eq_detRun_localWord D z.1 z.2 L le_rfl).2
    have hcard_eq : ((localRun D z.1 z.2 L).2.1 \ D.val.2.2.2).card =
        ∑ t ∈ Finset.range L,
          if w[t]? = some true then (freshAt A D.val.2.1 D.val.2.2.1 D.val.2.2.2 w t).card else 0 := by
      rw [hUeq]; exact detRevAt_sdiff_card_eq_sum_freshAt A D.val.2.1 D.val.2.2.1 D.val.2.2.2 w L
    have hsplit_t : ∀ t ∈ Finset.range L,
        (if w[t]? = some true then (freshAt A D.val.2.1 D.val.2.2.1 D.val.2.2.2 w t).card else 0) ≤
        (if w[t]? = some true then (firstFreshAt A D.val.2.1 D.val.2.2.1 D.val.2.2.2 w t).card else 0) +
        (if w[t]? = some true then (freshAt A D.val.2.1 D.val.2.2.1 D.val.2.2.2 w t ∩ localWinners D z.1 z.2).card else 0) +
        (if isHitStepAt D z.1 z.2 t ∧ w[t]? = some true then
          ((freshAt A D.val.2.1 D.val.2.2.1 D.val.2.2.2 w t).filter (fun v =>
            E_triv (A true v) ((w.drop (t + 1)).take (t + 1 - (t + 1))))).card
        else 0) +
        (if ¬ isHitStepAt D z.1 z.2 t ∧ w[t]? = some true then
          let excl :=
            if L_macro n ≤ t ∧ (t - L_macro n) % (1 + dEpoch n δ₀ (m.1 + 1)) = 0 then
              localWinners D z.1 z.2
            else ∅
          (((freshBirthUold A D.val.2.1 D.val.2.2.1 D.val.2.2.2 w t ∩ freshAt A D.val.2.1 D.val.2.2.1 D.val.2.2.2 w t) \ excl).filter (fun v =>
            E_triv (A true v) ((w.drop (t + 1)).take (t + 1 - (t + 1))))).card
        else 0) +
        (if ¬ isHitStepAt D z.1 z.2 t ∧ w[t]? = some true then
          let excl :=
            if L_macro n ≤ t ∧ (t - L_macro n) % (1 + dEpoch n δ₀ (m.1 + 1)) = 0 then
              localWinners D z.1 z.2
            else ∅
          ((freshRemAt A D.val.2.1 D.val.2.2.1 D.val.2.2.2 w t \ excl).filter (fun v =>
            E_triv (A true v) ((w.drop (t + 1)).take (t + 1 - (t + 1))))).card
        else 0) := by
      intro t _
      by_cases hwt : w[t]? = some true
      · by_cases hhit : isHitStepAt D z.1 z.2 t
        · simp [hwt, hhit, E_triv]
        · simp only [hwt, hhit, not_false_eq_true, and_self, ↓reduceIte, false_and, add_zero, E_triv,
            Finset.filter_true]
          set excl : Finset (Fin n) :=
            if L_macro n ≤ t ∧ (t - L_macro n) % (1 + dEpoch n δ₀ (m.1 + 1)) = 0 then
              localWinners D z.1 z.2
            else ∅
          have hexcl_sub : excl ⊆ localWinners D z.1 z.2 := by
            dsimp only [excl]; split_ifs; exact Finset.Subset.refl _; exact Finset.empty_subset _
          have hcov : freshAt A D.val.2.1 D.val.2.2.1 D.val.2.2.2 w t ⊆
              firstFreshAt A D.val.2.1 D.val.2.2.1 D.val.2.2.2 w t ∪
              ((freshAt A D.val.2.1 D.val.2.2.1 D.val.2.2.2 w t ∩ localWinners D z.1 z.2) ∪
               (((freshBirthUold A D.val.2.1 D.val.2.2.1 D.val.2.2.2 w t ∩ freshAt A D.val.2.1 D.val.2.2.1 D.val.2.2.2 w t) \ excl) ∪
                (freshRemAt A D.val.2.1 D.val.2.2.1 D.val.2.2.2 w t \ excl))) := by
            intro v hvF
            have h3 := freshAt_subset_three_parts A D.val.2.1 D.val.2.2.1 D.val.2.2.2 w t hvF
            rcases Finset.mem_union.mp h3 with h1 | h23
            · exact Finset.mem_union_left _ h1
            · refine Finset.mem_union_right _ ?_
              by_cases hve : v ∈ excl
              · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hvF, hexcl_sub hve⟩)
              · refine Finset.mem_union_right _ ?_
                rcases Finset.mem_union.mp h23 with h2 | h3'
                · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨h2, hve⟩)
                · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨h3', hve⟩)
          have hcard := Finset.card_le_card hcov
          have h1 := Finset.card_union_le (firstFreshAt A D.val.2.1 D.val.2.2.1 D.val.2.2.2 w t)
            ((freshAt A D.val.2.1 D.val.2.2.1 D.val.2.2.2 w t ∩ localWinners D z.1 z.2) ∪
              (((freshBirthUold A D.val.2.1 D.val.2.2.1 D.val.2.2.2 w t ∩ freshAt A D.val.2.1 D.val.2.2.1 D.val.2.2.2 w t) \ excl) ∪
               (freshRemAt A D.val.2.1 D.val.2.2.1 D.val.2.2.2 w t \ excl)))
          have h2 := Finset.card_union_le (freshAt A D.val.2.1 D.val.2.2.1 D.val.2.2.2 w t ∩ localWinners D z.1 z.2)
            (((freshBirthUold A D.val.2.1 D.val.2.2.1 D.val.2.2.2 w t ∩ freshAt A D.val.2.1 D.val.2.2.1 D.val.2.2.2 w t) \ excl) ∪
              (freshRemAt A D.val.2.1 D.val.2.2.1 D.val.2.2.2 w t \ excl))
          have h3 := Finset.card_union_le
            ((freshBirthUold A D.val.2.1 D.val.2.2.1 D.val.2.2.2 w t ∩ freshAt A D.val.2.1 D.val.2.2.1 D.val.2.2.2 w t) \ excl)
            (freshRemAt A D.val.2.1 D.val.2.2.1 D.val.2.2.2 w t \ excl)
          omega
      · simp [hwt]
    have hfirst := sum_firstFreshAt_card_le A D.val.2.1 D.val.2.2.1 D.val.2.2.2 w L
    have hwin : (∑ t ∈ Finset.range L,
        if w[t]? = some true then (freshAt A D.val.2.1 D.val.2.2.1 D.val.2.2.2 w t ∩ localWinners D z.1 z.2).card else 0) ≤
        2 * B_macro n :=
      le_trans (sum_freshAt_inter_card_le A D.val.2.1 D.val.2.2.1 D.val.2.2.2 (localWinners D z.1 z.2) w L)
        (localWinners_spec D z.1 z.2).1
    have hnat : ((localRun D z.1 z.2 L).2.1 \ D.val.2.2.2).card ≤
        D.val.2.2.1.card + 2 * B_macro n +
        (∑ t ∈ Finset.range L,
          if isHitStepAt D z.1 z.2 t ∧ w[t]? = some true then
            ((freshAt A D.val.2.1 D.val.2.2.1 D.val.2.2.2 w t).filter (fun v =>
              E_triv (A true v) ((w.drop (t + 1)).take (t + 1 - (t + 1))))).card
          else 0) +
        (∑ t ∈ Finset.range L,
          if ¬ isHitStepAt D z.1 z.2 t ∧ w[t]? = some true then
            let excl :=
              if L_macro n ≤ t ∧ (t - L_macro n) % (1 + dEpoch n δ₀ (m.1 + 1)) = 0 then
                localWinners D z.1 z.2
              else ∅
            (((freshBirthUold A D.val.2.1 D.val.2.2.1 D.val.2.2.2 w t ∩ freshAt A D.val.2.1 D.val.2.2.1 D.val.2.2.2 w t) \ excl).filter (fun v =>
              E_triv (A true v) ((w.drop (t + 1)).take (t + 1 - (t + 1))))).card
          else 0) +
        (∑ t ∈ Finset.range L,
          if ¬ isHitStepAt D z.1 z.2 t ∧ w[t]? = some true then
            let excl :=
              if L_macro n ≤ t ∧ (t - L_macro n) % (1 + dEpoch n δ₀ (m.1 + 1)) = 0 then
                localWinners D z.1 z.2
              else ∅
            ((freshRemAt A D.val.2.1 D.val.2.2.1 D.val.2.2.2 w t \ excl).filter (fun v =>
              E_triv (A true v) ((w.drop (t + 1)).take (t + 1 - (t + 1))))).card
          else 0) := by
      have hsum := Finset.sum_le_sum hsplit_t
      simp only [Finset.sum_add_distrib] at hsum
      dsimp only at hsum ⊢
      omega
    have hcast : (((localRun D z.1 z.2 L).2.1 \ D.val.2.2.2).card : ℝ) ≤ _ := Nat.cast_le.mpr hnat
    push_cast at hcast
    exact hcast
  have hexp_le := FinProb.expect_mono (localProb D) hdet_ub
  simp only [FinProb.expect_add, FinProb.expect_const, FinProb.expect_sum] at hexp_le
  have hΛ_nn : 0 ≤ Lambda2 := by unfold Lambda2 M_ub; positivity
  have hα_nn : 0 ≤ alphaTilt := alphaTilt_nonneg
  have hHit :
      (∑ t ∈ Finset.range L,
        mean (localProb D) (fun z =>
          if isHitStepAt D z.1 z.2 t ∧ (localWord D z.1 z.2)[t]? = some true then
            (((freshAt (patchDFA D.val.1 (freshDomain D) z.1) D.val.2.1 D.val.2.2.1 D.val.2.2.2
                (localWord D z.1 z.2) t).filter (fun v =>
              E_triv (patchDFA D.val.1 (freshDomain D) z.1 true v)
                (((localWord D z.1 z.2).drop (t + 1)).take (t + 1 - (t + 1))))).card : ℝ)
          else 0)) ≤
      (L : ℝ) * (2 * alphaTilt ^ 2 * M_ub * sm) := by
    calc _ ≤ ∑ t ∈ Finset.range L, (2 * alphaTilt ^ 2 * M_ub * sm) := by
          apply Finset.sum_le_sum; intro t ht
          have h := birth_subprob_domination_hit hadm D t (t + 1) (Nat.lt_succ_self t)
            (Nat.succ_le_of_lt (Finset.mem_range.mp ht)) E_triv
          simp only [E_triv, ↓reduceIte, FinProb.expect_const, mul_one] at h
          exact h
      _ = (L : ℝ) * (2 * alphaTilt ^ 2 * M_ub * sm) := by
          simp [Finset.sum_const, nsmul_eq_mul]
  have hUold :
      (∑ t ∈ Finset.range L,
        mean (localProb D) (fun z =>
          if ¬ isHitStepAt D z.1 z.2 t ∧ (localWord D z.1 z.2)[t]? = some true then
            let excl :=
              if L_macro n ≤ t ∧ (t - L_macro n) % (1 + dEpoch n δ₀ (m.1 + 1)) = 0 then
                localWinners D z.1 z.2
              else ∅
            ((((freshBirthUold (patchDFA D.val.1 (freshDomain D) z.1) D.val.2.1 D.val.2.2.1 D.val.2.2.2
                  (localWord D z.1 z.2) t ∩
                freshAt (patchDFA D.val.1 (freshDomain D) z.1) D.val.2.1 D.val.2.2.1 D.val.2.2.2
                  (localWord D z.1 z.2) t) \ excl).filter (fun v =>
              E_triv (patchDFA D.val.1 (freshDomain D) z.1 true v)
                (((localWord D z.1 z.2).drop (t + 1)).take (t + 1 - (t + 1))))).card : ℝ)
          else 0)) ≤
      (L : ℝ) * (Lambda2 * alphaTilt * ((1003 / 10000 : ℝ) * sm)) := by
    calc _ ≤ ∑ t ∈ Finset.range L, (Lambda2 * alphaTilt * ((1003 / 10000 : ℝ) * sm)) := by
          apply Finset.sum_le_sum; intro t ht
          have ht_lt : t < L := Finset.mem_range.mp ht
          have hdom := birth_subprob_domination_nonHit_uncond hadm D t (t + 1) (Nat.lt_succ_self t)
            (Nat.succ_le_of_lt ht_lt)
            (fun A w s => freshBirthUold A D.val.2.1 D.val.2.2.1 D.val.2.2.2 w s ∩ freshAt A D.val.2.1 D.val.2.2.1 D.val.2.2.2 w s)
            (fun Y mb => Finset.inter_subset_right)
            (freshBirthUold_inter_adapted D t) E_triv
          simp only [E_triv, ↓reduceIte, FinProb.expect_const, mul_one] at hdom
          have hstep2 := (step2_Abirth_Uold_expect_le step1_Ffresh_rem_expect_le birth_subprob_domination_hit birth_subprob_domination_nonHit_uncond birth_subprob_domination_nonHit_cond lemma5_1_telescoping) hadm D t (le_of_lt ht_lt)
          have hinter_le :
              mean (localProb D) (fun z =>
                (((freshBirthUold (patchDFA D.val.1 (freshDomain D) z.1) D.val.2.1 D.val.2.2.1 D.val.2.2.2
                    (localWord D z.1 z.2) t ∩
                  freshAt (patchDFA D.val.1 (freshDomain D) z.1) D.val.2.1 D.val.2.2.1 D.val.2.2.2
                    (localWord D z.1 z.2) t).card : ℝ))) ≤
              (1003 / 10000 : ℝ) * sm :=
            le_trans (FinProb.expect_mono _ fun z =>
              Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_left)) hstep2
          exact le_trans hdom (mul_le_mul_of_nonneg_left hinter_le (mul_nonneg hΛ_nn hα_nn))
      _ = (L : ℝ) * (Lambda2 * alphaTilt * ((1003 / 10000 : ℝ) * sm)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
  have hRem :
      (∑ t ∈ Finset.range L,
        mean (localProb D) (fun z =>
          if ¬ isHitStepAt D z.1 z.2 t ∧ (localWord D z.1 z.2)[t]? = some true then
            let excl :=
              if L_macro n ≤ t ∧ (t - L_macro n) % (1 + dEpoch n δ₀ (m.1 + 1)) = 0 then
                localWinners D z.1 z.2
              else ∅
            (((freshRemAt (patchDFA D.val.1 (freshDomain D) z.1) D.val.2.1 D.val.2.2.1 D.val.2.2.2
                (localWord D z.1 z.2) t \ excl).filter (fun v =>
              E_triv (patchDFA D.val.1 (freshDomain D) z.1 true v)
                (((localWord D z.1 z.2).drop (t + 1)).take (t + 1 - (t + 1))))).card : ℝ)
          else 0)) ≤
      (L : ℝ) * (Lambda2 * alphaTilt * ((58 / 100 : ℝ) * sm)) := by
    calc _ ≤ ∑ t ∈ Finset.range L, (Lambda2 * alphaTilt * ((58 / 100 : ℝ) * sm)) := by
          apply Finset.sum_le_sum; intro t ht
          have ht_lt : t < L := Finset.mem_range.mp ht
          have hdom := birth_subprob_domination_nonHit_uncond hadm D t (t + 1) (Nat.lt_succ_self t)
            (Nat.succ_le_of_lt ht_lt)
            (fun A w s => freshRemAt A D.val.2.1 D.val.2.2.1 D.val.2.2.2 w s)
            (fun Y mb => Finset.sdiff_subset)
            (freshRemAt_adapted D t) E_triv
          simp only [E_triv, ↓reduceIte, FinProb.expect_const, mul_one] at hdom
          exact le_trans hdom (mul_le_mul_of_nonneg_left (step1_Ffresh_rem_expect_le hadm D t ht_lt)
            (mul_nonneg hΛ_nn hα_nn))
      _ = (L : ℝ) * (Lambda2 * alphaTilt * ((58 / 100 : ℝ) * sm)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
  have hS0 : (D.val.2.2.1.card : ℝ) ≤ 2 * sm := D.property.2.2.2.2.2.2.2.2.1
  have hWin : 2 * (B_macro n : ℝ) ≤ (2 / 100000 : ℝ) * sm := two_B_macro_le_sEpoch (m := m) hadm
  have hL_ge : (32240 : ℝ) ≤ (L : ℝ) := by exact_mod_cast batchLen_ge_32240 n δ₀ (m.1 + 1)
  have hsm_nn : 0 ≤ sm := by unfold sm sEpoch; have hδ := hadm.2.1; positivity
  have hconst_le : (2 + 2 / 100000 : ℝ) * sm ≤ (1 / 10000 : ℝ) * (L : ℝ) * sm := by
    nlinarith only [hL_ge, hsm_nn]
  have hcoeff :
      (1 / 10000 : ℝ) +
        2 * alphaTilt ^ 2 * M_ub +
        Lambda2 * alphaTilt * (1003 / 10000 : ℝ) +
        Lambda2 * alphaTilt * (58 / 100 : ℝ) ≤
      (286 / 1000 : ℝ) := by
    unfold Lambda2 M_ub alphaTilt
    norm_num
  have hLsm_nn : 0 ≤ (L : ℝ) * sm := mul_nonneg (Nat.cast_nonneg L) hsm_nn
  have hUold' :
      (∑ i ∈ Finset.range L,
        mean (localProb D) (fun ω =>
          if ¬ isHitStepAt D ω.1 ω.2 i ∧ (localWord D ω.1 ω.2)[i]? = some true then
            ((((freshBirthUold (patchDFA D.val.1 (freshDomain D) ω.1) D.val.2.1 D.val.2.2.1 D.val.2.2.2
                  (localWord D ω.1 ω.2) i ∩
                freshAt (patchDFA D.val.1 (freshDomain D) ω.1) D.val.2.1 D.val.2.2.1 D.val.2.2.2
                  (localWord D ω.1 ω.2) i) \
              (if L_macro n ≤ i ∧ (i - L_macro n) % (1 + dEpoch n δ₀ (m.1 + 1)) = 0 then
                localWinners D ω.1 ω.2 else ∅)).filter (fun v =>
              E_triv (patchDFA D.val.1 (freshDomain D) ω.1 true v)
                (((localWord D ω.1 ω.2).drop (i + 1)).take (i + 1 - (i + 1))))).card : ℝ)
          else 0)) ≤
      (L : ℝ) * (Lambda2 * alphaTilt * ((1003 / 10000 : ℝ) * sm)) := hUold
  have hRem' :
      (∑ i ∈ Finset.range L,
        mean (localProb D) (fun ω =>
          if ¬ isHitStepAt D ω.1 ω.2 i ∧ (localWord D ω.1 ω.2)[i]? = some true then
            (((freshRemAt (patchDFA D.val.1 (freshDomain D) ω.1) D.val.2.1 D.val.2.2.1 D.val.2.2.2
                (localWord D ω.1 ω.2) i \
              (if L_macro n ≤ i ∧ (i - L_macro n) % (1 + dEpoch n δ₀ (m.1 + 1)) = 0 then
                localWinners D ω.1 ω.2 else ∅)).filter (fun v =>
              E_triv (patchDFA D.val.1 (freshDomain D) ω.1 true v)
                (((localWord D ω.1 ω.2).drop (i + 1)).take (i + 1 - (i + 1))))).card : ℝ)
          else 0)) ≤
      (L : ℝ) * (Lambda2 * alphaTilt * ((58 / 100 : ℝ) * sm)) := hRem
  nlinarith only [hexp_le, hS0, hWin, hHit, hUold', hRem', hconst_le, hcoeff, hLsm_nn]
end SzykulaAvgReset
namespace SzykulaAvgReset.Step3
open Finset BigOperators
open law_cases law_cases.FinProb.supportBounds law_cases.FinProb.modelSupport
open law_cases.FinProb.entropy_budget resetScale rates depths times windows epochs scaleBounds
open wordFailure colorBounds firstImage pairFailure
open safeWalks mergeGraphs
open preimageProfiles
open periodicWords transitionBounds walkMass excisions walkEvents
open mergeRates epochLengths redExits
open mixingObservations scheduleCases resolventEvents
open seedBounds auxiliaryLaws freshRedChoices blockConditions canonCases
open fiberConditions patchedMaps localLaws deterministicRuns stepTrajectories unusedTargets
open localOutputs outputWords coupledLaws birthSets rareEvents checkpointEvents
open walkEstimates blockEstimates
open couplingEstimates birthEstimates
open Step1.segmentBounds
def survivesInBUKilled {n : ℕ} (A : (Bool → Fin n → Fin n)) (χ : Fin n → Bool)
    (U Z : Finset (Fin n)) : List Bool → Fin n → Prop
  | [], x => x ∉ Z
  | c :: ws, x =>
      x ∉ Z ∧ (c = true → χ x = true ∨ x ∈ U) ∧ survivesInBUKilled A χ U Z ws (A c x)
lemma survivesInBUKilled_of_congr {n : ℕ} {A₁ A₂ : (Bool → Fin n → Fin n)} {χ : Fin n → Bool}
    {U Z : Finset (Fin n)}
    (ha : A₁ false = A₂ false)
    (hb : ∀ v, χ v = true ∨ v ∈ U → A₁ true v = A₂ true v) :
    ∀ (w : List Bool) (x : Fin n),
      (survivesInBUKilled A₁ χ U Z w x ↔ survivesInBUKilled A₂ χ U Z w x) ∧
      (survivesInBUKilled A₁ χ U Z w x → applyWord A₁ w x = applyWord A₂ w x)
  | [], x => ⟨Iff.rfl, fun _ => rfl⟩
  | c :: ws, x => by
      have hstep : (c = true → χ x = true ∨ x ∈ U) → A₁ c x = A₂ c x := by
        intro hc
        cases c
        · exact congrFun ha x
        · exact hb x (hc rfl)
      constructor
      · simp only [survivesInBUKilled]
        constructor
        · rintro ⟨hxZ, hc, hrest⟩
          refine ⟨hxZ, hc, ?_⟩
          rw [← hstep hc]
          exact (survivesInBUKilled_of_congr ha hb ws (A₁ c x)).1.mp hrest
        · rintro ⟨hxZ, hc, hrest⟩
          refine ⟨hxZ, hc, ?_⟩
          rw [hstep hc]
          exact (survivesInBUKilled_of_congr ha hb ws (A₂ c x)).1.mpr hrest
      · rintro ⟨_, hc, hrest⟩
        simp only [applyWord_cons, hstep hc]
        rw [← hstep hc]
        exact (survivesInBUKilled_of_congr ha hb ws (A₁ c x)).2 hrest
lemma matMul_assoc_local {n : ℕ} (M₁ M₂ M₃ : Fin n → Fin n → ℝ) (x y : Fin n) :
    matMul (matMul M₁ M₂) M₃ x y = matMul M₁ (matMul M₂ M₃) x y := by
  simp only [matMul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
lemma matPow_succ_left_local {n : ℕ} (M : Fin n → Fin n → ℝ) :
    ∀ r x y, matPow M (r + 1) x y = matMul M (matPow M r) x y
  | 0, x, y => by
      simp [matPow, matMul]
  | r + 1, x, y => by
      change matMul (matPow M (r + 1)) M x y = matMul M (matMul (matPow M r) M) x y
      have ih : matPow M (r + 1) = matMul M (matPow M r) := by
        funext a b; exact matPow_succ_left_local M r a b
      rw [ih, matMul_assoc_local]
lemma rowSum_matMul_local {n : ℕ} (M₁ M₂ : Fin n → Fin n → ℝ) (x : Fin n) :
    rowSum (matMul M₁ M₂) x = ∑ z : Fin n, M₁ x z * rowSum M₂ z := by
  simp only [rowSum, matMul, Finset.mul_sum]
  rw [Finset.sum_comm]
lemma wordDist_expect_cons {r : ℕ} (f : (Fin (r + 1) → Bool) → ℝ) :
    mean (bits alphaTilt alphaTilt_nonneg alphaTilt_le_one (r + 1)) f =
      (1 - alphaTilt) * mean (bits alphaTilt alphaTilt_nonneg alphaTilt_le_one r)
        (fun u => f (Fin.cons false u)) +
      alphaTilt * mean (bits alphaTilt alphaTilt_nonneg alphaTilt_le_one r)
        (fun u => f (Fin.cons true u)) := by
  let e : (Bool × (Fin r → Bool)) ≃ (Fin (r + 1) → Bool) :=
    { toFun := fun p => Fin.cons p.1 p.2
      invFun := fun u => (u 0, fun i => u i.succ)
      left_inv := fun p => by ext <;> simp
      right_inv := fun u => by
        funext i
        refine Fin.cases ?_ ?_ i <;> simp }
  have hsum : mean (bits alphaTilt alphaTilt_nonneg alphaTilt_le_one (r + 1)) f =
      ∑ p : Bool × (Fin r → Bool),
        (bits alphaTilt alphaTilt_nonneg alphaTilt_le_one (r + 1)).val (e p) * f (e p) := by
    unfold mean
    symm
    exact Fintype.sum_equiv e _ _ (fun _ => rfl)
  rw [hsum, Fintype.sum_prod_type]
  have hw : ∀ (c : Bool) (u : Fin r → Bool),
      (bits alphaTilt alphaTilt_nonneg alphaTilt_le_one (r + 1)).val (Fin.cons c u) =
        (coin alphaTilt alphaTilt_nonneg alphaTilt_le_one).val c *
        (bits alphaTilt alphaTilt_nonneg alphaTilt_le_one r).val u := by
    intro c u
    simp only [bits, productLaw, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
  simp only [e, Equiv.coe_fn_mk, hw, Fintype.sum_bool, coin, ↓reduceIte,
    Bool.false_eq_true, mul_assoc, ← Finset.mul_sum]
  rw [add_comm]
  rfl
lemma wordDist_expect_survivesInBUKilled {n : ℕ} (A : (Bool → Fin n → Fin n)) (χ : Fin n → Bool)
    (U Z : Finset (Fin n)) :
    ∀ (r : ℕ) (x : Fin n),
      open Classical in
      mean (bits alphaTilt alphaTilt_nonneg alphaTilt_le_one r)
        (fun u => if survivesInBUKilled A χ U Z (List.ofFn u) x then (1 : ℝ) else 0) =
      if x ∈ Z then 0 else rowSum (matPow (matQUKilled A χ U Z) r) x
  | 0, x => by
      classical
      have hsub : ∀ u : Fin 0 → Bool, List.ofFn u = [] := fun _ => by simp
      simp only [hsub, survivesInBUKilled, mean]
      by_cases hx : x ∈ Z
      · simp [hx]
      · simp only [hx, not_false_eq_true, ↓reduceIte, mul_one, rowSum, matPow,
          Finset.sum_ite_eq, Finset.mem_univ]
        exact (bits alphaTilt alphaTilt_nonneg alphaTilt_le_one 0).sum_one
  | r + 1, x => by
      classical
      rw [wordDist_expect_cons]
      have hcons : ∀ (c : Bool) (u : Fin r → Bool),
          List.ofFn (Fin.cons c u) = c :: List.ofFn u := fun c u => by
        simp [List.ofFn_succ]
      simp only [hcons, survivesInBUKilled]
      by_cases hx : x ∈ Z
      · simp [hx, mean]
      · simp only [hx, not_false_eq_true, true_and, ↓reduceIte, Bool.false_eq_true, IsEmpty.forall_iff,
          forall_true_left]
        rw [wordDist_expect_survivesInBUKilled A χ U Z r (A false x)]
        have hb : mean (bits alphaTilt alphaTilt_nonneg alphaTilt_le_one r)
            (fun u => if (χ x = true ∨ x ∈ U) ∧ survivesInBUKilled A χ U Z (List.ofFn u) (A true x)
              then (1 : ℝ) else 0) =
            if χ x = true ∨ x ∈ U then
              if A true x ∈ Z then 0 else rowSum (matPow (matQUKilled A χ U Z) r) (A true x)
            else 0 := by
          by_cases hBU : χ x = true ∨ x ∈ U
          · simp only [hBU, true_and, ↓reduceIte]
            exact wordDist_expect_survivesInBUKilled A χ U Z r (A true x)
          · simp [hBU, mean]
        rw [hb]
        have hrow : rowSum (matPow (matQUKilled A χ U Z) (r + 1)) x =
            ∑ z : Fin n, matQUKilled A χ U Z x z * rowSum (matPow (matQUKilled A χ U Z) r) z := by
          have h1 : matPow (matQUKilled A χ U Z) (r + 1) =
              matMul (matQUKilled A χ U Z) (matPow (matQUKilled A χ U Z) r) := by
            funext a b; exact matPow_succ_left_local _ r a b
          rw [h1, rowSum_matMul_local]
        rw [hrow]
        simp only [matQUKilled, hx, not_false_eq_true, true_and, matQU]
        have hsplit : ∀ z : Fin n,
            (if z ∉ Z then
              (if A false x = z then 1 - alphaTilt else 0) +
              (if (χ x = true ∨ x ∈ U) ∧ A true x = z then alphaTilt else 0)
            else 0) * rowSum (matPow (matQUKilled A χ U Z) r) z =
            (if A false x = z then
              (1 - alphaTilt) * (if z ∈ Z then 0 else rowSum (matPow (matQUKilled A χ U Z) r) z)
            else 0) +
            (if A true x = z then
              alphaTilt * (if χ x = true ∨ x ∈ U then
                if z ∈ Z then 0 else rowSum (matPow (matQUKilled A χ U Z) r) z
              else 0)
            else 0) := by
          intro z
          by_cases hz : z ∈ Z <;> by_cases ha : A false x = z <;> by_cases hbu : χ x = true ∨ x ∈ U <;>
            by_cases hb' : A true x = z <;> simp only [hz, ha, hbu, hb', ↓reduceIte, not_true_eq_false,
              not_false_eq_true, and_self, and_false, false_and] <;> ring
        simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ]
        simp only [↓reduceIte]
lemma localProb_expect_pad_slice_mul {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (a b : ℕ) (hab : a + b ≤ L_macro n)
    (f : ((freshDomain D) → Fin n) → (Fin (L_macro n) → Bool) → ℝ)
    (hf : ∀ Y w₁ w₂, (∀ i : Fin (L_macro n), i.1 < a → w₁ i = w₂ i) → f Y w₁ = f Y w₂)
    (g : (Fin b → Bool) → ℝ) :
    mean (localProb D) (fun z =>
      f z.1 z.2.1 * g (fun j : Fin b => z.2.1 ⟨a + j.1, by omega⟩)) =
    mean (localProb D) (fun z => f z.1 z.2.1) *
      mean (bits alphaTilt alphaTilt_nonneg alphaTilt_le_one b) g := by
  let S : Finset (Fin (L_macro n)) :=
    Finset.univ.filter (fun i : Fin (L_macro n) => a ≤ i.1 ∧ i.1 < a + b)
  let pB := coin alphaTilt alphaTilt_nonneg alphaTilt_le_one
  let eSlice : Fin b ≃ {i : Fin (L_macro n) // i ∈ S} :=
    { toFun := fun j => ⟨⟨a + j.1, by omega⟩, by simp [S]⟩
      invFun := fun i => ⟨i.1.1 - a, by have hi := Finset.mem_filter.mp i.2; omega⟩
      left_inv := fun j => Fin.ext (by dsimp; omega)
      right_inv := fun i => Subtype.ext (Fin.ext (by have hi := Finset.mem_filter.mp i.2; dsimp; omega)) }
  let eSplit : (Fin (L_macro n) → Bool) ≃
      (({i : Fin (L_macro n) // i ∉ S} → Bool) × (Fin b → Bool)) :=
    { toFun := fun w => (fun i => w i.1, fun j => w (eSlice j).1)
      invFun := fun p i =>
        if hi : i ∈ S then p.2 (eSlice.symm ⟨i, hi⟩) else p.1 ⟨i, hi⟩
      left_inv := fun w => by
        funext i
        by_cases hi : i ∈ S
        · dsimp only
          simp only [hi, ↓reduceDIte]
          have hsub : (eSlice (eSlice.symm ⟨i, hi⟩)).1 = i := congrArg Subtype.val (eSlice.apply_symm_apply ⟨i, hi⟩)
          rw [hsub]
        · dsimp only
          simp only [hi, ↓reduceDIte]
      right_inv := fun p => by
        refine Prod.ext ?_ ?_
        · funext i
          dsimp only
          simp only [i.2, ↓reduceDIte]
        · funext j
          dsimp only
          simp only [(eSlice j).2, ↓reduceDIte]
          exact congrArg p.2 (eSlice.symm_apply_apply j) }
  have hw_split : ∀ w : Fin (L_macro n) → Bool,
      (bits alphaTilt alphaTilt_nonneg alphaTilt_le_one (L_macro n)).val w =
      (productLaw (fun _ : {i : Fin (L_macro n) // i ∉ S} => pB)).val (eSplit w).1 *
      (bits alphaTilt alphaTilt_nonneg alphaTilt_le_one b).val (eSplit w).2 := by
    intro w
    simp only [bits, productLaw, eSplit, Equiv.coe_fn_mk]
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i => i ∈ S)]
    rw [mul_comm]
    refine congrArg₂ (· * ·) ?_ ?_
    · refine (Finset.prod_coe_sort (Finset.univ.filter (fun i => i ∉ S))
        (fun i => pB.val (w i))).symm.trans ?_
      refine Fintype.prod_equiv
        { toFun := fun x => ⟨x.1, (Finset.mem_filter.mp x.2).2⟩
          invFun := fun x => ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl } _ _ (fun _ => rfl)
    · refine (Finset.prod_coe_sort (Finset.univ.filter (fun i => i ∈ S))
        (fun i => pB.val (w i))).symm.trans ?_
      have h1 : ∀ x : {i : Fin (L_macro n) // i ∈ Finset.univ.filter (fun i => i ∈ S)},
          x.1 ∈ S := fun x => (Finset.mem_filter.mp x.2).2
      let e1 : {i : Fin (L_macro n) // i ∈ S} ≃
          {i : Fin (L_macro n) // i ∈ Finset.univ.filter (fun i => i ∈ S)} :=
        { toFun := fun x => ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩
          invFun := fun x => ⟨x.1, h1 x⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      exact (Fintype.prod_equiv (eSlice.trans e1) _ _ (fun _ => rfl)).symm
  have hf_indep : ∀ Y w₁ w₂, (eSplit w₁).1 = (eSplit w₂).1 → f Y w₁ = f Y w₂ := by
    intro Y w₁ w₂ h1
    apply hf Y w₁ w₂
    intro i hi
    have hnotS : i ∉ S := by simp [S]; omega
    exact congrFun h1 ⟨i, hnotS⟩
  let P_rest := productLaw (fun _ : {i : Fin (L_macro n) // i ∉ S} => pB)
  let P_sl := bits alphaTilt alphaTilt_nonneg alphaTilt_le_one b
  let P_Y := productLaw (fun _ : (freshDomain D) => unif (Ω := Fin n))
  let P_steps := productLaw (fun _ : Fin (B_macro n) => stepAuxProb n δ₀ (m.1 + 1))
  have hbase : ∀ (g' : (Fin b → Bool) → ℝ),
      mean (localProb D) (fun z => f z.1 z.2.1 * g' (fun j : Fin b => z.2.1 ⟨a + j.1, by omega⟩)) =
      (∑ Y : (freshDomain D) → Fin n, P_Y.val Y *
        ∑ w_r : {i : Fin (L_macro n) // i ∉ S} → Bool, P_rest.val w_r *
          f Y (eSplit.symm (w_r, fun _ => false))) * mean P_sl g' := by
    intro g'
    simp only [localProb, batchAuxProb, mean, independent]
    rw [Fintype.sum_prod_type]
    have hsteps_one : ∑ st : Fin (B_macro n) → StepAux n δ₀ (m.1 + 1), P_steps.val st = 1 :=
      P_steps.sum_one
    calc ∑ Y : (freshDomain D) → Fin n, ∑ mb : MacroBlockAux n δ₀ (m.1 + 1),
          (P_Y.val Y * ((bits alphaTilt alphaTilt_nonneg alphaTilt_le_one (L_macro n)).val mb.1 *
            P_steps.val mb.2)) * (f Y mb.1 * g' (fun j => mb.1 ⟨a + j.1, by omega⟩))
        = ∑ Y : (freshDomain D) → Fin n, P_Y.val Y *
            (∑ w : Fin (L_macro n) → Bool,
              (bits alphaTilt alphaTilt_nonneg alphaTilt_le_one (L_macro n)).val w *
                (f Y w * g' (fun j => w ⟨a + j.1, by omega⟩))) := by
          refine Finset.sum_congr rfl fun Y _ => ?_
          rw [Fintype.sum_prod_type]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun w _ => ?_
          have hpull : ∑ st : Fin (B_macro n) → StepAux n δ₀ (m.1 + 1),
              (P_Y.val Y * ((bits alphaTilt alphaTilt_nonneg alphaTilt_le_one (L_macro n)).val w *
                P_steps.val st)) * (f Y w * g' (fun j => w ⟨a + j.1, by omega⟩)) =
              (P_Y.val Y * ((bits alphaTilt alphaTilt_nonneg alphaTilt_le_one (L_macro n)).val w *
                (f Y w * g' (fun j => w ⟨a + j.1, by omega⟩)))) *
                ∑ st : Fin (B_macro n) → StepAux n δ₀ (m.1 + 1), P_steps.val st := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun st _ => by ring
          rw [hpull, hsteps_one, mul_one]
      _ = ∑ Y : (freshDomain D) → Fin n, P_Y.val Y *
            ((∑ w_r : {i : Fin (L_macro n) // i ∉ S} → Bool, P_rest.val w_r *
              f Y (eSplit.symm (w_r, fun _ => false))) * mean P_sl g') := by
          refine Finset.sum_congr rfl fun Y _ => ?_
          refine congrArg (P_Y.val Y * ·) ?_
          rw [← Fintype.sum_equiv eSplit.symm _ _ (fun _ => rfl)]
          rw [Fintype.sum_prod_type]
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun w_r _ => ?_
          rw [mean, Finset.mul_sum]
          refine Finset.sum_congr rfl fun w_s _ => ?_
          have hws := hw_split (eSplit.symm (w_r, w_s))
          simp only [Equiv.apply_symm_apply] at hws
          have hf_eq : f Y (eSplit.symm (w_r, w_s)) = f Y (eSplit.symm (w_r, fun _ => false)) := by
            apply hf_indep
            simp only [Equiv.apply_symm_apply]
          have hg_eq : (fun j : Fin b => eSplit.symm (w_r, w_s) ⟨a + j.1, by omega⟩) = w_s := by
            funext j
            have h1 := congrFun (congrArg Prod.snd (eSplit.apply_symm_apply (w_r, w_s))) j
            exact h1
          rw [hws, hf_eq, hg_eq]
          ring
      _ = (∑ Y : (freshDomain D) → Fin n, P_Y.val Y *
            ∑ w_r : {i : Fin (L_macro n) // i ∉ S} → Bool, P_rest.val w_r *
              f Y (eSplit.symm (w_r, fun _ => false))) * mean P_sl g' := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun Y _ => by ring
  rw [hbase g]
  have h1 := hbase (fun _ => (1 : ℝ))
  have hone : mean P_sl (fun _ => (1 : ℝ)) = 1 := by
    simp [mean, P_sl.sum_one]
  simp only [mul_one, hone] at h1
  rw [h1]
lemma survivesInBUKilled_not_mem_Z {n : ℕ} {A : (Bool → Fin n → Fin n)} {χ : Fin n → Bool}
    {U Z : Finset (Fin n)} {w : List Bool} {x : Fin n}
    (h : survivesInBUKilled A χ U Z w x) : x ∉ Z := by
  cases w with
  | nil => exact h
  | cons c ws => exact h.1
noncomputable def surv1Set {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (Z : Finset (Fin n))
    (mb : MacroBlockAux n δ₀ (m.1 + 1)) : Finset (Fin n) :=
  open Classical in
  (D.val.2.2.1 \ Z).filter (fun x =>
    survivesInBUKilled D.val.1 D.val.2.1 D.val.2.2.2 Z ((List.ofFn mb.1).take (tEarly n)) x)
noncomputable def surv2Base {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (Z : Finset (Fin n))
    (Y : (freshDomain D) → Fin n) (w : Fin (L_macro n) → Bool) : Finset (Fin n) :=
  detStateAt (patchDFA D.val.1 (freshDomain D) Y) D.val.2.1 D.val.2.2.1 D.val.2.2.2 (List.ofFn w) (tLate n) \ Z
noncomputable def surv2Set {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (Z : Finset (Fin n))
    (Y : (freshDomain D) → Fin n) (mb : MacroBlockAux n δ₀ (m.1 + 1)) : Finset (Fin n) :=
  open Classical in
  (surv2Base D Z Y mb.1).filter
    (fun x =>
      survivesInBUKilled D.val.1 D.val.2.1 D.val.2.2.2 Z
        (((List.ofFn mb.1).drop (tLate n)).take (tEarly n)) x)
lemma list_ofFn_drop_take_eq {L a b : ℕ} (hab : a + b ≤ L) (w : Fin L → Bool) :
    ((List.ofFn w).drop a).take b = List.ofFn (fun j : Fin b => w ⟨a + j.1, by omega⟩) := by
  apply List.ext_getElem
  · simp [List.length_ofFn]; omega
  · intro i h1 h2
    simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn]
lemma expect_surv1_le {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (Z : Finset (Fin n))
    (hZ : ∀ x : Fin n, x ∉ Z →
      rowSum (matPow (matQUKilled D.val.1 D.val.2.1 D.val.2.2.2 Z) (tEarly n)) x ≤ 58 / 10000) :
    mean (localProb D) (fun z => ((surv1Set D Z z.2).card : ℝ)) ≤
      2 * (58 / 10000 : ℝ) * sEpoch n δ₀ (m.1 + 1) := by
  classical
  have htE_le : 0 + tEarly n ≤ L_macro n := by
    unfold L_macro tPad; omega
  have hcard : ∀ z : ((freshDomain D) → Fin n) × MacroBlockAux n δ₀ (m.1 + 1),
      ((surv1Set D Z z.2).card : ℝ) =
      ∑ x ∈ D.val.2.2.1 \ Z,
        (1 : ℝ) * (if survivesInBUKilled D.val.1 D.val.2.1 D.val.2.2.2 Z
          (List.ofFn (fun j : Fin (tEarly n) => z.2.1 ⟨0 + j.1, by omega⟩)) x then (1 : ℝ) else 0) := by
    intro z
    unfold surv1Set
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    have htake : (List.ofFn z.2.1).take (tEarly n) =
        List.ofFn (fun j : Fin (tEarly n) => z.2.1 ⟨0 + j.1, by omega⟩) := by
      simpa using list_ofFn_drop_take_eq htE_le z.2.1
    rw [htake]
    split_ifs <;> simp
  simp_rw [hcard]
  rw [FinProb.expect_sum]
  calc ∑ x ∈ D.val.2.2.1 \ Z, mean (localProb D) (fun z =>
        (1 : ℝ) * (if survivesInBUKilled D.val.1 D.val.2.1 D.val.2.2.2 Z
          (List.ofFn (fun j : Fin (tEarly n) => z.2.1 ⟨0 + j.1, by omega⟩)) x then (1 : ℝ) else 0))
      = ∑ x ∈ D.val.2.2.1 \ Z, mean (localProb D) (fun _ => (1 : ℝ)) *
          mean (bits alphaTilt alphaTilt_nonneg alphaTilt_le_one (tEarly n))
            (fun u => if survivesInBUKilled D.val.1 D.val.2.1 D.val.2.2.2 Z (List.ofFn u) x then (1 : ℝ) else 0) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        exact localProb_expect_pad_slice_mul D 0 (tEarly n) htE_le (fun _ _ => (1 : ℝ))
          (fun _ _ _ _ => rfl)
          (fun u => if survivesInBUKilled D.val.1 D.val.2.1 D.val.2.2.2 Z (List.ofFn u) x then (1 : ℝ) else 0)
    _ = ∑ x ∈ D.val.2.2.1 \ Z, rowSum (matPow (matQUKilled D.val.1 D.val.2.1 D.val.2.2.2 Z) (tEarly n)) x := by
        refine Finset.sum_congr rfl fun x hx => ?_
        have hxZ : x ∉ Z := (Finset.mem_sdiff.mp hx).2
        have hone : mean (localProb D) (fun _ => (1 : ℝ)) = 1 := by
          exact FinProb.expect_const _ _
        rw [hone, one_mul, wordDist_expect_survivesInBUKilled, ite_eq_right_iff.mpr (fun h => absurd h hxZ)]
    _ ≤ ∑ _x ∈ D.val.2.2.1 \ Z, (58 / 10000 : ℝ) := by
        refine Finset.sum_le_sum fun x hx => hZ x (Finset.mem_sdiff.mp hx).2
    _ = ((D.val.2.2.1 \ Z).card : ℝ) * (58 / 10000 : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (D.val.2.2.1.card : ℝ) * (58 / 10000 : ℝ) := by
        have hsub : (D.val.2.2.1 \ Z).card ≤ D.val.2.2.1.card := Finset.card_le_card Finset.sdiff_subset
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hsub) (by norm_num)
    _ ≤ (2 * sEpoch n δ₀ (m.1 + 1)) * (58 / 10000 : ℝ) := by
        exact mul_le_mul_of_nonneg_right D.property.2.2.2.2.2.2.2.2.1 (by norm_num)
    _ = 2 * (58 / 10000 : ℝ) * sEpoch n δ₀ (m.1 + 1) := by ring
lemma surv2Base_indep {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (Z : Finset (Fin n))
    (Y : (freshDomain D) → Fin n) (w₁ w₂ : Fin (L_macro n) → Bool)
    (hw : ∀ i : Fin (L_macro n), i.1 < tLate n → w₁ i = w₂ i) :
    surv2Base D Z Y w₁ = surv2Base D Z Y w₂ := by
  have htake : (List.ofFn w₁).take (tLate n) = (List.ofFn w₂).take (tLate n) := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp only [List.getElem_take, List.getElem_ofFn]
      have hi : i < tLate n := (lt_min_iff.mp (by simpa using h1)).1
      have hiL : i < L_macro n := (lt_min_iff.mp (by simpa using h1)).2
      exact hw ⟨i, hiL⟩ hi
  unfold surv2Base detStateAt
  rw [htake]
set_option maxRecDepth 4096 in
lemma expect_surv2_le {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (Z : Finset (Fin n))
    (hZ : ∀ x : Fin n, x ∉ Z →
      rowSum (matPow (matQUKilled D.val.1 D.val.2.1 D.val.2.2.2 Z) (tEarly n)) x ≤ 58 / 10000) :
    mean (localProb D) (fun z => ((surv2Set D Z z.1 z.2).card : ℝ)) ≤
      2 * (58 / 10000 : ℝ) * sEpoch n δ₀ (m.1 + 1) := by
  classical
  have htPad_le : tLate n + tEarly n ≤ L_macro n := by
    unfold L_macro tPad tLate; omega
  have hcard : ∀ z : ((freshDomain D) → Fin n) × MacroBlockAux n δ₀ (m.1 + 1),
      ((surv2Set D Z z.1 z.2).card : ℝ) =
      ∑ x : Fin n,
        (if x ∈ surv2Base D Z z.1 z.2.1 then (1 : ℝ) else 0) *
        (if survivesInBUKilled D.val.1 D.val.2.1 D.val.2.2.2 Z
          (List.ofFn (fun j : Fin (tEarly n) => z.2.1 ⟨tLate n + j.1, by omega⟩)) x then (1 : ℝ) else 0) := by
    intro z
    unfold surv2Set
    rw [Finset.card_filter, Nat.cast_sum]
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [list_ofFn_drop_take_eq htPad_le z.2.1]
    split_ifs <;> simp
  simp_rw [hcard]
  rw [FinProb.expect_sum]
  calc ∑ x : Fin n, mean (localProb D) (fun z =>
        (if x ∈ surv2Base D Z z.1 z.2.1 then (1 : ℝ) else 0) *
        (if survivesInBUKilled D.val.1 D.val.2.1 D.val.2.2.2 Z
          (List.ofFn (fun j : Fin (tEarly n) => z.2.1 ⟨tLate n + j.1, by omega⟩)) x then (1 : ℝ) else 0))
      = ∑ x : Fin n, mean (localProb D) (fun z =>
          if x ∈ surv2Base D Z z.1 z.2.1 then (1 : ℝ) else 0) *
          mean (bits alphaTilt alphaTilt_nonneg alphaTilt_le_one (tEarly n))
            (fun u => if survivesInBUKilled D.val.1 D.val.2.1 D.val.2.2.2 Z (List.ofFn u) x then (1 : ℝ) else 0) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        exact localProb_expect_pad_slice_mul D (tLate n) (tEarly n) htPad_le
          (fun Y w => if x ∈ surv2Base D Z Y w then (1 : ℝ) else 0)
          (fun Y w₁ w₂ hw => by rw [surv2Base_indep D Z Y w₁ w₂ hw])
          (fun u => if survivesInBUKilled D.val.1 D.val.2.1 D.val.2.2.2 Z (List.ofFn u) x then (1 : ℝ) else 0)
    _ ≤ ∑ x : Fin n, mean (localProb D) (fun z =>
          if x ∈ surv2Base D Z z.1 z.2.1 then (1 : ℝ) else 0) * (58 / 10000 : ℝ) := by
        refine Finset.sum_le_sum fun x _ => ?_
        rw [wordDist_expect_survivesInBUKilled]
        have hnn : 0 ≤ mean (localProb D) (fun z =>
            if x ∈ surv2Base D Z z.1 z.2.1 then (1 : ℝ) else 0) := by
          refine Finset.sum_nonneg fun z _ => mul_nonneg ((localProb D).nonneg z) ?_
          dsimp only
          split_ifs <;> norm_num
        apply mul_le_mul_of_nonneg_left _ hnn
        by_cases hxZ : x ∈ Z
        · simp only [hxZ, ↓reduceIte]; norm_num
        · simp only [hxZ, ↓reduceIte]; exact hZ x hxZ
    _ = mean (localProb D) (fun z => ((surv2Base D Z z.1 z.2.1).card : ℝ)) * (58 / 10000 : ℝ) := by
        rw [← Finset.sum_mul, ← FinProb.expect_sum]
        refine congrArg (· * (58 / 10000 : ℝ)) ?_
        refine Finset.sum_congr rfl fun z _ => ?_
        refine congrArg ((localProb D).val z * ·) ?_
        dsimp only
        symm
        rw [Finset.card_eq_sum_ones, Nat.cast_sum]
        rw [← Finset.sum_subset (Finset.subset_univ _)]
        · refine Finset.sum_congr rfl fun x hx => by simp [hx]
        · intro x _ hx; simp [hx]
    _ ≤ (D.val.2.2.1.card : ℝ) * (58 / 10000 : ℝ) := by
        apply mul_le_mul_of_nonneg_right _ (by norm_num)
        have hle : ∀ z : ((freshDomain D) → Fin n) × MacroBlockAux n δ₀ (m.1 + 1),
            ((surv2Base D Z z.1 z.2.1).card : ℝ) ≤ (D.val.2.2.1.card : ℝ) := by
          intro z
          have h1 : (surv2Base D Z z.1 z.2.1).card ≤
              (detStateAt (patchDFA D.val.1 (freshDomain D) z.1) D.val.2.1 D.val.2.2.1 D.val.2.2.2
                (List.ofFn z.2.1) (tLate n)).card := Finset.card_le_card Finset.sdiff_subset
          have h2 : (detStateAt (patchDFA D.val.1 (freshDomain D) z.1) D.val.2.1 D.val.2.2.1 D.val.2.2.2
              (List.ofFn z.2.1) (tLate n)).card ≤ D.val.2.2.1.card := detRun_S_card_le _ _ _ _ _
          exact Nat.cast_le.mpr (le_trans h1 h2)
        calc mean (localProb D) (fun z => ((surv2Base D Z z.1 z.2.1).card : ℝ))
            ≤ mean (localProb D) (fun _ => (D.val.2.2.1.card : ℝ)) :=
              FinProb.expect_mono _ hle
          _ = (D.val.2.2.1.card : ℝ) := FinProb.expect_const _ _
    _ ≤ (2 * sEpoch n δ₀ (m.1 + 1)) * (58 / 10000 : ℝ) :=
        mul_le_mul_of_nonneg_right D.property.2.2.2.2.2.2.2.2.1 (by norm_num)
    _ = 2 * (58 / 10000 : ℝ) * sEpoch n δ₀ (m.1 + 1) := by ring
lemma mem_surv1Set {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (Z : Finset (Fin n)) (mb : MacroBlockAux n δ₀ (m.1 + 1)) (x : Fin n) :
    x ∈ surv1Set D Z mb ↔
      x ∈ D.val.2.2.1 \ Z ∧ survivesInBUKilled D.val.1 D.val.2.1 D.val.2.2.2 Z ((List.ofFn mb.1).take (tEarly n)) x := by
  classical
  unfold surv1Set; rw [Finset.mem_filter]
lemma mem_surv2Set {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (Z : Finset (Fin n)) (Y : (freshDomain D) → Fin n)
    (mb : MacroBlockAux n δ₀ (m.1 + 1)) (x : Fin n) :
    x ∈ surv2Set D Z Y mb ↔
      x ∈ surv2Base D Z Y mb.1 ∧
      survivesInBUKilled D.val.1 D.val.2.1 D.val.2.2.2 Z (((List.ofFn mb.1).drop (tLate n)).take (tEarly n)) x := by
  classical
  unfold surv2Set; rw [Finset.mem_filter]
lemma mem_surv2Base {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (Z : Finset (Fin n)) (Y : (freshDomain D) → Fin n)
    (w : Fin (L_macro n) → Bool) (x : Fin n) :
    x ∈ surv2Base D Z Y w ↔
      x ∈ detStateAt (patchDFA D.val.1 (freshDomain D) Y) D.val.2.1 D.val.2.2.1 D.val.2.2.2 (List.ofFn w) (tLate n) ∧ x ∉ Z := by
  unfold surv2Base; rw [Finset.mem_sdiff]
noncomputable def HqSet {n : ℕ} (A : (Bool → Fin n → Fin n)) (χ : Fin n → Bool)
    (S₀ U₀ Z : Finset (Fin n)) (w : List Bool) (τ : ℕ) : Finset (Fin n) :=
  open Classical in
  (detStateAt A χ S₀ U₀ w τ).filter (fun z =>
    ∃ s ≤ τ, ∃ u ∈ Z, applyWord A ((w.drop s).take (τ - s)) u = z)
lemma HqSet_card_le {n : ℕ} (A : (Bool → Fin n → Fin n)) (χ : Fin n → Bool)
    (S₀ U₀ Z : Finset (Fin n)) (w : List Bool) (τ : ℕ) :
    (HqSet A χ S₀ U₀ Z w τ).card ≤ (τ + 1) * Z.card := by
  classical
  have hsub : HqSet A χ S₀ U₀ Z w τ ⊆
      ((Finset.range (τ + 1)).product Z).image
        (fun p => applyWord A ((w.drop p.1).take (τ - p.1)) p.2) := by
    intro z hz
    rcases (Finset.mem_filter.mp hz).2 with ⟨s, hs, u, hu, hzu⟩
    exact Finset.mem_image.mpr ⟨(s, u), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), hu⟩, hzu⟩
  calc (HqSet A χ S₀ U₀ Z w τ).card
      ≤ (((Finset.range (τ + 1)).product Z).image
          (fun p => applyWord A ((w.drop p.1).take (τ - p.1)) p.2)).card :=
        Finset.card_le_card hsub
    _ ≤ ((Finset.range (τ + 1)).product Z).card := Finset.card_image_le
    _ = (τ + 1) * Z.card := by simp [Finset.card_product]
lemma list_take_succ_of_lt {w : List Bool} {s : ℕ} (hs : s < w.length) :
    w.take (s + 1) = w.take s ++ [w[s]] :=
  List.take_succ_eq_append_getElem hs
lemma list_take_eq_take_append_slice {w : List Bool} {a b : ℕ} (hab : a ≤ b) :
    w.take b = w.take a ++ (w.drop a).take (b - a) := by
  have h1 : b = a + (b - a) := by omega
  conv_lhs => rw [h1, List.take_add]
lemma applyWord_take_split {n : ℕ} (A : (Bool → Fin n → Fin n)) (w : List Bool) {a b : ℕ}
    (hab : a ≤ b) (x : Fin n) :
    applyWord A (w.take b) x = applyWord A ((w.drop a).take (b - a)) (applyWord A (w.take a) x) := by
  rw [list_take_eq_take_append_slice hab, applyWord_append]
lemma detRun_S_eq_image {n : ℕ} (A : (Bool → Fin n → Fin n)) (χ : Fin n → Bool)
    (S₀ U₀ : Finset (Fin n)) :
    ∀ (w : List Bool), (detRun A χ S₀ U₀ w).1 = S₀.image (applyWord A w)
  | [] => by ext x; simp [detRun, applyWord_nil]
  | c :: ws => by
      simp only [detRun]
      rw [detRun_S_eq_image A χ (S₀.image (A c)) _ ws, Finset.image_image]
      refine Finset.image_congr fun x _ => by simp [applyWord]
lemma applyWord_mem_detStateAt {n : ℕ} (A : (Bool → Fin n → Fin n)) (χ : Fin n → Bool)
    (S₀ U₀ : Finset (Fin n)) (w : List Bool) (s : ℕ) {x₀ : Fin n} (hx₀ : x₀ ∈ S₀) :
    applyWord A (w.take s) x₀ ∈ detStateAt A χ S₀ U₀ w s := by
  unfold detStateAt
  rw [detRun_S_eq_image]
  exact Finset.mem_image_of_mem _ hx₀
lemma detRevAt_mono {n : ℕ} (A : (Bool → Fin n → Fin n)) (χ : Fin n → Bool)
    (S₀ U₀ : Finset (Fin n)) (w : List Bool) {s t : ℕ} (hst : s ≤ t) :
    detRevAt A χ S₀ U₀ w s ⊆ detRevAt A χ S₀ U₀ w t := by
  unfold detRevAt
  rw [list_take_eq_take_append_slice hst, detRun_append]
  exact detRun_U_subset A χ _ _ _
lemma mem_detRevAt_succ_iff {n : ℕ} (A : (Bool → Fin n → Fin n)) (χ : Fin n → Bool)
    (S₀ U₀ : Finset (Fin n)) (w : List Bool) {s : ℕ} (hs : s < w.length) (v : Fin n) :
    v ∈ detRevAt A χ S₀ U₀ w (s + 1) ↔
      v ∈ detRevAt A χ S₀ U₀ w s ∨
        (w[s]? = some true ∧ v ∈ detStateAt A χ S₀ U₀ w s ∧ χ v = false) := by
  unfold detRevAt detStateAt
  rw [list_take_succ_of_lt hs, detRun_append]
  have hget : w[s]? = some w[s] := List.getElem?_eq_getElem hs
  cases hws : w[s]
  · simp [detRun, hget, hws]
  · simp [detRun, hget, hws, Finset.mem_union, Finset.mem_filter]
lemma detRevTime_spec_of_mem_sdiff {n : ℕ} (A : (Bool → Fin n → Fin n)) (χ : Fin n → Bool)
    (S₀ U₀ : Finset (Fin n)) (w : List Bool) :
    ∀ t ≤ w.length, ∀ v ∈ detRevAt A χ S₀ U₀ w t \ U₀,
      detRevTime A χ S₀ U₀ w v < t ∧
      w[detRevTime A χ S₀ U₀ w v]? = some true ∧
      v ∈ freshAt A χ S₀ U₀ w (detRevTime A χ S₀ U₀ w v)
  | 0, _, v, hv => by
      simp [detRevAt, detRun] at hv
  | t + 1, ht, v, hv => by
      classical
      have ht_lt : t < w.length := Nat.lt_of_succ_le ht
      obtain ⟨hv1, hvU⟩ := Finset.mem_sdiff.mp hv
      by_cases hprev : v ∈ detRevAt A χ S₀ U₀ w t
      · obtain ⟨h1, h2, h3⟩ := detRevTime_spec_of_mem_sdiff A χ S₀ U₀ w t (Nat.le_of_succ_le ht) v
          (Finset.mem_sdiff.mpr ⟨hprev, hvU⟩)
        exact ⟨Nat.lt_succ_of_lt h1, h2, h3⟩
      · have hstep := (mem_detRevAt_succ_iff A χ S₀ U₀ w ht_lt v).mp hv1
        have hfresh : w[t]? = some true ∧ v ∈ freshAt A χ S₀ U₀ w t := by
          rcases hstep with h1 | ⟨hw, hS, hχ⟩
          · exact absurd h1 hprev
          · exact ⟨hw, Finset.mem_filter.mpr ⟨hS, hχ, hprev⟩⟩
        have hex : ∃ s < w.length, w[s]? = some true ∧ v ∈ freshAt A χ S₀ U₀ w s :=
          ⟨t, ht_lt, hfresh.1, hfresh.2⟩
        have hfind_le : Nat.find hex ≤ t := Nat.find_min' hex ⟨ht_lt, hfresh.1, hfresh.2⟩
        have hfind_spec := Nat.find_spec hex
        have hdef : detRevTime A χ S₀ U₀ w v = Nat.find hex := by
          unfold detRevTime; simp only [hex, ↓reduceDIte]
        rw [hdef]
        exact ⟨Nat.lt_succ_of_le hfind_le, hfind_spec.2.1, hfind_spec.2.2⟩
lemma detRevTime_eq_of_freshAt {n : ℕ} (A : (Bool → Fin n → Fin n)) (χ : Fin n → Bool)
    (S₀ U₀ : Finset (Fin n)) (w : List Bool) {s : ℕ} (hs : s < w.length)
    (hws : w[s]? = some true) {v : Fin n} (hv : v ∈ freshAt A χ S₀ U₀ w s) :
    detRevTime A χ S₀ U₀ w v = s := by
  classical
  have hex : ∃ t < w.length, w[t]? = some true ∧ v ∈ freshAt A χ S₀ U₀ w t := ⟨s, hs, hws, hv⟩
  have hdef : detRevTime A χ S₀ U₀ w v = Nat.find hex := by
    unfold detRevTime; simp only [hex, ↓reduceDIte]
  rw [hdef]
  apply le_antisymm
  · exact Nat.find_min' hex ⟨hs, hws, hv⟩
  · by_contra hlt
    have hlt' : Nat.find hex < s := Nat.lt_of_not_ge hlt
    obtain ⟨hft_lt, hwt, hvf⟩ := Nat.find_spec hex
    have hmem_succ : v ∈ detRevAt A χ S₀ U₀ w (Nat.find hex + 1) := by
      rw [mem_detRevAt_succ_iff A χ S₀ U₀ w hft_lt]
      have hvf' := Finset.mem_filter.mp hvf
      exact Or.inr ⟨hwt, hvf'.1, hvf'.2.1⟩
    have hmem_s : v ∈ detRevAt A χ S₀ U₀ w s :=
      detRevAt_mono A χ S₀ U₀ w (Nat.succ_le_of_lt hlt') hmem_succ
    exact (Finset.mem_filter.mp hv).2.2 hmem_s
lemma survivesInBU_slice_of_forall {n : ℕ} (A : (Bool → Fin n → Fin n)) (χ : Fin n → Bool)
    (U₀ : Finset (Fin n)) (w : List Bool) :
    ∀ (d a : ℕ) (x : Fin n), a + d ≤ w.length →
      (∀ s, a ≤ s → s < a + d → w[s]? = some true →
        χ (applyWord A (w.take s) x) = true ∨ applyWord A (w.take s) x ∈ U₀) →
      survivesInBU A χ U₀ ((w.drop a).take d) (applyWord A (w.take a) x)
  | 0, _, _, _, _ => by simp [survivesInBU]
  | d + 1, a, x, had, hall => by
      have ha_lt : a < w.length := by omega
      have hdrop : (w.drop a).take (d + 1) = w[a] :: (w.drop (a + 1)).take d := by
        rw [List.drop_eq_getElem_cons ha_lt, List.take_succ_cons]
      rw [hdrop]
      refine ⟨?_, ?_⟩
      · intro hwa
        have hget : w[a]? = some true := by rw [List.getElem?_eq_getElem ha_lt, hwa]
        exact hall a le_rfl (by omega) hget
      · have hnext : A w[a] (applyWord A (w.take a) x) = applyWord A (w.take (a + 1)) x := by
          rw [list_take_succ_of_lt ha_lt, applyWord_append]; simp [applyWord]
        rw [hnext]
        exact survivesInBU_slice_of_forall A χ U₀ w d (a + 1) x (by omega)
          (fun s hs1 hs2 => hall s (by omega) (by omega))
lemma survivesInBUKilled_slice_of_forall {n : ℕ} (A : (Bool → Fin n → Fin n)) (χ : Fin n → Bool)
    (U₀ Z : Finset (Fin n)) (w : List Bool) :
    ∀ (d a : ℕ) (x : Fin n), a + d ≤ w.length →
      (∀ s, a ≤ s → s ≤ a + d → applyWord A (w.take s) x ∉ Z) →
      (∀ s, a ≤ s → s < a + d → w[s]? = some true →
        χ (applyWord A (w.take s) x) = true ∨ applyWord A (w.take s) x ∈ U₀) →
      survivesInBUKilled A χ U₀ Z ((w.drop a).take d) (applyWord A (w.take a) x)
  | 0, a, x, _, hZ, _ => by
      unfold survivesInBUKilled
      simpa using hZ a le_rfl le_rfl
  | d + 1, a, x, had, hZ, hall => by
      have ha_lt : a < w.length := by omega
      have hdrop : (w.drop a).take (d + 1) = w[a] :: (w.drop (a + 1)).take d := by
        rw [List.drop_eq_getElem_cons ha_lt, List.take_succ_cons]
      rw [hdrop]
      unfold survivesInBUKilled
      refine ⟨hZ a le_rfl (by omega), ?_, ?_⟩
      · intro hwa
        have hget : w[a]? = some true := by rw [List.getElem?_eq_getElem ha_lt, hwa]
        exact hall a le_rfl (by omega) hget
      · have hnext : A w[a] (applyWord A (w.take a) x) = applyWord A (w.take (a + 1)) x := by
          rw [list_take_succ_of_lt ha_lt, applyWord_append]; simp [applyWord]
        rw [hnext]
        exact survivesInBUKilled_slice_of_forall A χ U₀ Z w d (a + 1) x (by omega)
          (fun s hs1 hs2 => hZ s (by omega) (by omega))
          (fun s hs1 hs2 => hall s (by omega) (by omega))
lemma patchDFA_agrees_on_BU {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (Y : (freshDomain D) → Fin n) :
    (patchDFA D.val.1 (freshDomain D) Y) false = D.val.1 false ∧
    ∀ v, D.val.2.1 v = true ∨ v ∈ D.val.2.2.2 → patchDFA D.val.1 (freshDomain D) Y true v = D.val.1 true v := by
  refine ⟨funext (fun _ => rfl), fun v hv => ?_⟩
  have hnot : v ∉ (freshDomain D) := by
    simp only [freshDomain, Finset.mem_filter, Finset.mem_univ, true_and, not_and,
      not_not]
    intro hred
    rcases hv with hB | hU
    · rw [hred] at hB; exact absurd hB (by decide)
    · exact hU
  simp [patchDFA, hnot]
lemma localWord_take_pad {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (Y : (freshDomain D) → Fin n) (mb : MacroBlockAux n δ₀ (m.1 + 1))
    {k : ℕ} (hk : k ≤ L_macro n) :
    (localWord D Y mb).take k = (List.ofFn mb.1).take k := by
  unfold localWord localWordAndWinners
  dsimp only
  exact List.take_append_of_le_length (by simp [List.length_ofFn, hk])
lemma localWord_drop_take_pad {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (Y : (freshDomain D) → Fin n) (mb : MacroBlockAux n δ₀ (m.1 + 1))
    {a b : ℕ} (hab : a + b ≤ L_macro n) :
    ((localWord D Y mb).drop a).take b = ((List.ofFn mb.1).drop a).take b := by
  have h1 : (localWord D Y mb).take (a + b) = (List.ofFn mb.1).take (a + b) :=
    localWord_take_pad D Y mb hab
  have h2 : ∀ l : List Bool, ((l.drop a).take b) = (l.take (a + b)).drop a := fun l => by
    rw [List.drop_take, Nat.add_sub_cancel_left]
  rw [h2, h2, h1]
lemma trajectory_cover_abstract {n : ℕ} (A : (Bool → Fin n → Fin n)) (χ : Fin n → Bool)
    (S₀ U₀ Z : Finset (Fin n)) (w : List Bool) (t_e τ : ℕ)
    (hτ_ge : 9 * t_e ≤ τ) (hτ_w : τ ≤ w.length)
    (hmon : monotoneLagFree t_e w) (x₀ : Fin n) (hx₀ : x₀ ∈ S₀) :
    let z := applyWord A (w.take τ) x₀
    z ∈ HqSet A χ S₀ U₀ Z w τ ∨
    z ∈ rareHopEndStates A χ S₀ U₀ w τ ∨
    survivesInBUKilled A χ U₀ Z (w.take t_e) x₀ ∨
    survivesInBUKilled A χ U₀ Z ((w.drop (8 * t_e)).take t_e) (applyWord A (w.take (8 * t_e)) x₀) ∨
    (∃ t < τ, w[t]? = some true ∧
      applyWord A (w.take t) x₀ ∈ freshAt A χ S₀ U₀ w t ∧
      survivesInBU A χ U₀ ((w.drop (t + 1)).take (τ - (t + 1)))
        (A true (applyWord A (w.take t) x₀))) := by
  classical
  intro z
  have hz_mem : z ∈ detStateAt A χ S₀ U₀ w τ :=
    applyWord_mem_detStateAt A χ S₀ U₀ w τ hx₀
  by_cases hhitZ : ∃ s ≤ τ, applyWord A (w.take s) x₀ ∈ Z
  · left
    rcases hhitZ with ⟨s, hs, hsZ⟩
    refine Finset.mem_filter.mpr ⟨hz_mem, s, hs, applyWord A (w.take s) x₀, hsZ, ?_⟩
    exact (applyWord_take_split A w hs x₀).symm
  · push Not at hhitZ
    let B_steps : Finset ℕ := (Finset.range τ).filter (fun s =>
      w[s]? = some true ∧ χ (applyWord A (w.take s) x₀) = false ∧
      applyWord A (w.take s) x₀ ∉ U₀)
    have hnotB : ∀ s < τ, s ∉ B_steps → w[s]? = some true →
        χ (applyWord A (w.take s) x₀) = true ∨ applyWord A (w.take s) x₀ ∈ U₀ := by
      intro s hs hns hws
      simp only [B_steps, Finset.mem_filter, Finset.mem_range, hs, hws, true_and, not_and,
        not_not] at hns
      by_cases hχ : χ (applyWord A (w.take s) x₀) = true
      · exact Or.inl hχ
      · exact Or.inr (hns (Bool.eq_false_iff.mpr hχ))
    by_cases hno_early : ∀ s ∈ B_steps, t_e ≤ s
    · right; right; left
      have hsurv := survivesInBUKilled_slice_of_forall A χ U₀ Z w t_e 0 x₀ (by omega)
        (fun s _ hs2 => hhitZ s (by omega))
        (fun s _ hs2 hws => hnotB s (by omega) (fun hmem => by have := hno_early s hmem; omega) hws)
      simpa [List.drop_zero, List.take_zero, applyWord_nil] using hsurv
    · push Not at hno_early
      rcases hno_early with ⟨s0, hs0_mem, hs0_lt⟩
      have hne : B_steps.Nonempty := ⟨s0, hs0_mem⟩
      set s_first := B_steps.min' hne
      set s_last := B_steps.max' hne
      have hs_first_lt : s_first < t_e := lt_of_le_of_lt (Finset.min'_le B_steps s0 hs0_mem) hs0_lt
      by_cases hlast_lt : s_last < 8 * t_e
      · right; right; right; left
        exact survivesInBUKilled_slice_of_forall A χ U₀ Z w t_e (8 * t_e) x₀ (by omega)
          (fun s _ hs2 => hhitZ s (by omega))
          (fun s hs1 hs2 hws => hnotB s (by omega)
            (fun hmem => by have := Finset.le_max' B_steps s hmem; omega) hws)
      · have hs_last_ge : 8 * t_e ≤ s_last := Nat.le_of_not_lt hlast_lt
        have hs_last_mem : s_last ∈ B_steps := Finset.max'_mem B_steps hne
        have hs_last_spec := Finset.mem_filter.mp hs_last_mem
        have hs_last_lt_τ : s_last < τ := Finset.mem_range.mp hs_last_spec.1
        by_cases hlast_fresh : applyWord A (w.take s_last) x₀ ∈ freshAt A χ S₀ U₀ w s_last
        · right; right; right; right
          refine ⟨s_last, hs_last_lt_τ, hs_last_spec.2.1, hlast_fresh, ?_⟩
          have hnext : A true (applyWord A (w.take s_last) x₀) =
              applyWord A (w.take (s_last + 1)) x₀ := by
            have hlt : s_last < w.length := by omega
            have hwa : w[s_last] = true := by
              have hq := hs_last_spec.2.1
              rw [List.getElem?_eq_getElem hlt] at hq
              exact Option.some.inj hq
            rw [list_take_succ_of_lt hlt, applyWord_append, hwa]; simp [applyWord]
          rw [hnext]
          exact survivesInBU_slice_of_forall A χ U₀ w (τ - (s_last + 1)) (s_last + 1) x₀
            (by omega)
            (fun s hs1 hs2 hws => hnotB s (by omega)
              (fun hmem => by have := Finset.le_max' B_steps s hmem; omega) hws)
        · have hhop_of_consec : ∀ s t, s ∈ B_steps → t ∈ B_steps → s < t →
              (∀ r ∈ B_steps, ¬ (s < r ∧ r < t)) →
              applyWord A (w.take t) x₀ ∉ freshAt A χ S₀ U₀ w t →
              isDeltaUHop A χ S₀ U₀ w s t
                (applyWord A (w.take s) x₀) (applyWord A (w.take t) x₀) := by
            intro s t hs_m ht_m hst hno_mid ht_nf
            have hs_sp := Finset.mem_filter.mp hs_m
            have ht_sp := Finset.mem_filter.mp ht_m
            have hs_lt_τ : s < τ := Finset.mem_range.mp hs_sp.1
            have ht_lt_τ : t < τ := Finset.mem_range.mp ht_sp.1
            have hs_lt_w : s < w.length := by omega
            have ht_lt_w : t < w.length := by omega
            have hu_S : applyWord A (w.take s) x₀ ∈ detStateAt A χ S₀ U₀ w s :=
              applyWord_mem_detStateAt A χ S₀ U₀ w s hx₀
            have hv_S : applyWord A (w.take t) x₀ ∈ detStateAt A χ S₀ U₀ w t :=
              applyWord_mem_detStateAt A χ S₀ U₀ w t hx₀
            have hu_rev : applyWord A (w.take s) x₀ ∈ detRevAt A χ S₀ U₀ w (s + 1) \ U₀ := by
              refine Finset.mem_sdiff.mpr ⟨?_, hs_sp.2.2.2⟩
              rw [mem_detRevAt_succ_iff A χ S₀ U₀ w hs_lt_w]
              exact Or.inr ⟨hs_sp.2.1, hu_S, hs_sp.2.2.1⟩
            have hv_rev : applyWord A (w.take t) x₀ ∈ detRevAt A χ S₀ U₀ w t \ U₀ := by
              refine Finset.mem_sdiff.mpr ⟨?_, ht_sp.2.2.2⟩
              simp only [freshAt, freshRedSet, Finset.mem_filter, hv_S, ht_sp.2.2.1, true_and,
                not_not] at ht_nf
              exact ht_nf
            have hnext : A true (applyWord A (w.take s) x₀) = applyWord A (w.take (s + 1)) x₀ := by
              have hwa : w[s] = true := by
                have hq := hs_sp.2.1
                rw [List.getElem?_eq_getElem hs_lt_w] at hq
                exact Option.some.inj hq
              rw [list_take_succ_of_lt hs_lt_w, applyWord_append, hwa]; simp [applyWord]
            refine ⟨hst, ht_lt_w, hs_sp.2.1, ht_sp.2.1, hu_S, hu_rev, ?_, ?_, hv_rev⟩
            · rw [hnext]
              exact survivesInBU_slice_of_forall A χ U₀ w (t - (s + 1)) (s + 1) x₀
                (by omega)
                (fun r hr1 hr2 hwr => hnotB r (by omega)
                  (fun hmem => hno_mid r hmem ⟨by omega, by omega⟩) hwr)
            · rw [hnext]
              exact (applyWord_take_split A w (by omega) x₀).symm
          by_cases hex_fresh : ∃ s ∈ B_steps, applyWord A (w.take s) x₀ ∈ freshAt A χ S₀ U₀ w s
          · right; left
            let F_steps := B_steps.filter (fun s =>
              applyWord A (w.take s) x₀ ∈ freshAt A χ S₀ U₀ w s)
            have hFne : F_steps.Nonempty := by
              rcases hex_fresh with ⟨s, hs, hf⟩
              exact ⟨s, Finset.mem_filter.mpr ⟨hs, hf⟩⟩
            set s_star := F_steps.max' hFne
            have hs_star_F : s_star ∈ F_steps := Finset.max'_mem F_steps hFne
            have hs_star_B : s_star ∈ B_steps := (Finset.mem_filter.mp hs_star_F).1
            have hs_star_fresh : applyWord A (w.take s_star) x₀ ∈
                freshAt A χ S₀ U₀ w s_star := (Finset.mem_filter.mp hs_star_F).2
            have hs_star_lt_last : s_star < s_last := by
              have hle : s_star ≤ s_last := Finset.le_max' B_steps s_star hs_star_B
              exact lt_of_le_of_ne hle (fun heq => hlast_fresh (heq ▸ hs_star_fresh))
            let After := B_steps.filter (fun r => s_star < r)
            have hAne : After.Nonempty := ⟨s_last, Finset.mem_filter.mpr ⟨hs_last_mem, hs_star_lt_last⟩⟩
            set s_next := After.min' hAne
            have hs_next_A : s_next ∈ After := Finset.min'_mem After hAne
            have hs_next_B : s_next ∈ B_steps := (Finset.mem_filter.mp hs_next_A).1
            have hs_star_lt_next : s_star < s_next := (Finset.mem_filter.mp hs_next_A).2
            have hs_next_lt_τ : s_next < τ := Finset.mem_range.mp (Finset.mem_filter.mp hs_next_B).1
            have hs_next_nf : applyWord A (w.take s_next) x₀ ∉ freshAt A χ S₀ U₀ w s_next := by
              intro hf
              have hle : s_next ≤ s_star := Finset.le_max' F_steps s_next
                (Finset.mem_filter.mpr ⟨hs_next_B, hf⟩)
              omega
            have hno_mid : ∀ r ∈ B_steps, ¬ (s_star < r ∧ r < s_next) := by
              intro r hr ⟨h1, h2⟩
              have hle : s_next ≤ r := Finset.min'_le After r (Finset.mem_filter.mpr ⟨hr, h1⟩)
              omega
            have hhop := hhop_of_consec s_star s_next hs_star_B hs_next_B hs_star_lt_next hno_mid hs_next_nf
            have hnot_echo : ¬ isEcho4b A χ S₀ U₀ w s_star s_next
                (applyWord A (w.take s_star) x₀) (applyWord A (w.take s_next) x₀) := by
              rintro ⟨s'_a, hs'_lt, _, _, hu_rev', _, _, hw_eq⟩
              have hs_star_lt_w : s_star < w.length := by
                have := Finset.mem_range.mp (Finset.mem_filter.mp hs_star_B).1; omega
              have hta_lt : detRevTime A χ S₀ U₀ w (applyWord A (w.take s_next) x₀) < s_next :=
                (detRevTime_spec_of_mem_sdiff A χ S₀ U₀ w s_next (by omega) _ hhop.2.2.2.2.2.2.2.2).1
              have hrev_u : detRevTime A χ S₀ U₀ w (applyWord A (w.take s_star) x₀) = s_star :=
                detRevTime_eq_of_freshAt A χ S₀ U₀ w hs_star_lt_w hhop.2.2.1 hs_star_fresh
              have hrev_le : detRevTime A χ S₀ U₀ w (applyWord A (w.take s_star) x₀) < s'_a + 1 :=
                (detRevTime_spec_of_mem_sdiff A χ S₀ U₀ w (s'_a + 1) (by omega) _ hu_rev').1
              have hlen_eq : ((w.drop (s'_a + 1)).take
                  (detRevTime A χ S₀ U₀ w (applyWord A (w.take s_next) x₀) - (s'_a + 1))).length =
                  ((w.drop (s_star + 1)).take (s_next - (s_star + 1))).length :=
                congrArg List.length hw_eq
              simp only [List.length_take, List.length_drop] at hlen_eq
              omega
            refine Finset.mem_filter.mpr ⟨hz_mem, s_star, s_next,
              applyWord A (w.take s_star) x₀, applyWord A (w.take s_next) x₀,
              hs_next_lt_τ, ⟨hhop, hnot_echo⟩, ?_⟩
            exact (applyWord_take_split A w (le_of_lt hs_next_lt_τ) x₀).symm
          · push Not at hex_fresh
            let L_steps := B_steps.sort (· ≤ ·)
            have hL_len : L_steps.length = B_steps.card := Finset.length_sort _
            have hL_sorted : L_steps.Pairwise (· < ·) :=
              ((Finset.pairwise_sort B_steps (· ≤ ·)).and (B_steps.sort_nodup (· ≤ ·))).imp
                fun h => lt_of_le_of_ne h.1 h.2
            have hL_mem : ∀ j (hj : j < L_steps.length), L_steps[j] ∈ B_steps := fun j hj =>
              (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hj)
            have hL_consec : ∀ j (hj : j + 1 < L_steps.length),
                isDeltaUHop A χ S₀ U₀ w L_steps[j] L_steps[j + 1]
                  (applyWord A (w.take L_steps[j]) x₀)
                  (applyWord A (w.take L_steps[j + 1]) x₀) := by
              intro j hj
              have hj0 : j < L_steps.length := Nat.lt_of_succ_lt hj
              have hlt : L_steps[j] < L_steps[j + 1] := List.pairwise_iff_getElem.mp hL_sorted j (j + 1) hj0 hj (Nat.lt_succ_self j)
              have hno_mid : ∀ r ∈ B_steps, ¬ (L_steps[j] < r ∧ r < L_steps[j + 1]) := by
                intro r hr ⟨h1, h2⟩
                have hrL : r ∈ L_steps := (Finset.mem_sort (· ≤ ·)).mpr hr
                rcases List.mem_iff_getElem.mp hrL with ⟨idx, hidx, rfl⟩
                by_cases hle : idx ≤ j
                · rcases eq_or_lt_of_le hle with rfl | hlt_ij
                  · omega
                  · have := List.pairwise_iff_getElem.mp hL_sorted idx j hidx hj0 hlt_ij; omega
                · have hge : j + 1 ≤ idx := by omega
                  rcases eq_or_lt_of_le hge with rfl | hlt_ji
                  · omega
                  · have := List.pairwise_iff_getElem.mp hL_sorted (j + 1) idx hj hidx hlt_ji; omega
              exact hhop_of_consec _ _ (hL_mem j hj0) (hL_mem (j + 1) hj) hlt hno_mid
                (hex_fresh _ (hL_mem (j + 1) hj))
            by_cases hex_rare : ∃ j, ∃ hj : j + 1 < L_steps.length,
                ¬ isEcho4b A χ S₀ U₀ w L_steps[j] L_steps[j + 1]
                  (applyWord A (w.take L_steps[j]) x₀)
                  (applyWord A (w.take L_steps[j + 1]) x₀)
            · right; left
              rcases hex_rare with ⟨j, hj, hnecho⟩
              have ht_lt_τ : L_steps[j + 1] < τ :=
                Finset.mem_range.mp (Finset.mem_filter.mp (hL_mem (j + 1) hj)).1
              refine Finset.mem_filter.mpr ⟨hz_mem, L_steps[j], L_steps[j + 1],
                applyWord A (w.take L_steps[j]) x₀, applyWord A (w.take L_steps[j + 1]) x₀,
                ht_lt_τ, ⟨hL_consec j hj, hnecho⟩, ?_⟩
              exact (applyWord_take_split A w (le_of_lt ht_lt_τ) x₀).symm
            · push Not at hex_rare
              exfalso
              apply hmon
              have hL_ge2 : 2 ≤ L_steps.length := by
                have hne_pair : s_first ≠ s_last := by omega
                have hcard_ge2 : 2 ≤ B_steps.card := by
                  have hsub : ({s_first, s_last} : Finset ℕ) ⊆ B_steps := by
                    intro x hx
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                    rcases hx with rfl | rfl
                    · exact Finset.min'_mem B_steps hne
                    · exact hs_last_mem
                  calc 2 = ({s_first, s_last} : Finset ℕ).card := (Finset.card_pair hne_pair).symm
                    _ ≤ B_steps.card := Finset.card_le_card hsub
                omega
              have hL_first : L_steps[0]'(by omega) = s_first := by
                apply le_antisymm
                · have hs_in : s_first ∈ L_steps := (Finset.mem_sort (· ≤ ·)).mpr (Finset.min'_mem B_steps hne)
                  rcases List.mem_iff_getElem.mp hs_in with ⟨idx, hidx, hval⟩
                  rcases Nat.eq_zero_or_pos idx with rfl | hpos
                  · exact le_of_eq hval
                  · exact le_of_lt (hval ▸ List.pairwise_iff_getElem.mp hL_sorted 0 idx (by omega) hidx hpos)
                · exact Finset.min'_le B_steps _ (hL_mem 0 (by omega))
              have hL_last : L_steps[L_steps.length - 1]'(by omega) = s_last := by
                apply le_antisymm
                · exact Finset.le_max' B_steps _ (hL_mem (L_steps.length - 1) (by omega))
                · have hs_in : s_last ∈ L_steps := (Finset.mem_sort (· ≤ ·)).mpr hs_last_mem
                  rcases List.mem_iff_getElem.mp hs_in with ⟨idx, hidx, hval⟩
                  by_cases heq : idx = L_steps.length - 1
                  · simp only [← heq, hval]; exact le_rfl
                  · have hlt : idx < L_steps.length - 1 := by omega
                    exact le_of_lt (hval ▸ List.pairwise_iff_getElem.mp hL_sorted idx (L_steps.length - 1) hidx (by omega) hlt)
              let lagAt (j : ℕ) (hj : j < L_steps.length) : ℕ :=
                L_steps[j] - detRevTime A χ S₀ U₀ w (applyWord A (w.take L_steps[j]) x₀)
              have hecho_step : ∀ j (hj : j + 1 < L_steps.length),
                  lagAt (j + 1) hj ≤ lagAt j (Nat.lt_of_succ_lt hj) ∧
                  1 ≤ lagAt (j + 1) hj ∧
                  (∀ k, L_steps[j] < k → k ≤ L_steps[j + 1] →
                    w[k]? = w[k - lagAt (j + 1) hj]?) := by
                intro j hj
                have hj0 : j < L_steps.length := Nat.lt_of_succ_lt hj
                have hhop := hL_consec j hj
                rcases hex_rare j hj with ⟨s'_a, hs'_lt, _, _, hu_rev', _, _, hw_eq⟩
                set s := L_steps[j]
                set t := L_steps[j + 1]
                set t_a := detRevTime A χ S₀ U₀ w (applyWord A (w.take t) x₀)
                have ht_lt_w : t < w.length := hhop.2.1
                have hs_lt_t : s < t := hhop.1
                have hta_spec := detRevTime_spec_of_mem_sdiff A χ S₀ U₀ w t
                  (le_of_lt ht_lt_w) _ hhop.2.2.2.2.2.2.2.2
                have hta_lt_t : t_a < t := hta_spec.1
                have hu_ta_lt : detRevTime A χ S₀ U₀ w (applyWord A (w.take s) x₀) < s'_a + 1 :=
                  (detRevTime_spec_of_mem_sdiff A χ S₀ U₀ w (s'_a + 1) (by omega) _ hu_rev').1
                have hlen_eq : ((w.drop (s'_a + 1)).take (t_a - (s'_a + 1))).length =
                    ((w.drop (s + 1)).take (t - (s + 1))).length := congrArg List.length hw_eq
                simp only [List.length_take, List.length_drop] at hlen_eq
                have hdiff_eq : t - t_a = s - s'_a := by omega
                have hlag_eq : lagAt (j + 1) hj = t - t_a := rfl
                refine ⟨?_, by omega, fun k hk1 hk2 => ?_⟩
                · change t - t_a ≤ s - detRevTime A χ S₀ U₀ w (applyWord A (w.take s) x₀)
                  omega
                rcases eq_or_lt_of_le hk2 with rfl | hk_lt
                · have hsub : t - lagAt (j + 1) hj = t_a := by omega
                  rw [hsub, hhop.2.2.2.1, hta_spec.2.1]
                · set idx := k - (s + 1)
                  have hidx_lt : idx < t - (s + 1) := by omega
                  have hget_eq : ((w.drop (s'_a + 1)).take (t_a - (s'_a + 1)))[idx]? =
                      ((w.drop (s + 1)).take (t - (s + 1)))[idx]? := by rw [hw_eq]
                  have h1 : ((w.drop (s'_a + 1)).take (t_a - (s'_a + 1)))[idx]? =
                      w[s'_a + 1 + idx]? := by
                    rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop]
                  have h2 : ((w.drop (s + 1)).take (t - (s + 1)))[idx]? = w[s + 1 + idx]? := by
                    rw [List.getElem?_take_of_lt hidx_lt, List.getElem?_drop]
                  rw [h1, h2] at hget_eq
                  have hk_eq1 : s + 1 + idx = k := by omega
                  have hk_eq2 : s'_a + 1 + idx = k - lagAt (j + 1) hj := by omega
                  rw [hk_eq1, hk_eq2] at hget_eq
                  exact hget_eq.symm
              have hlag_anti : ∀ j₁ j₂ (hj₁ : j₁ < L_steps.length) (hj₂ : j₂ < L_steps.length),
                  j₁ ≤ j₂ → lagAt j₂ hj₂ ≤ lagAt j₁ hj₁ := by
                intro j₁ j₂ hj₁ hj₂ hle
                induction j₂ with
                | zero =>
                    have : j₁ = 0 := by omega
                    subst this; exact le_rfl
                | succ j₂ ih =>
                    rcases eq_or_lt_of_le hle with rfl | hlt
                    · exact le_rfl
                    · exact le_trans (hecho_step j₂ hj₂).1 (ih (Nat.lt_of_succ_lt hj₂) (Nat.le_of_lt_succ hlt))
              have hfind_j : ∀ i : Fin (7 * t_e),
                  ∃ j : ℕ, ∃ hj : j + 1 < L_steps.length,
                    L_steps[j]'(Nat.lt_of_succ_lt hj) < t_e + i.1 ∧
                    t_e + i.1 ≤ L_steps[j + 1]'hj := by
                intro i
                have hgt0 : L_steps[0]'(by omega) < t_e + i.1 := by rw [hL_first]; omega
                have hle_end : t_e + i.1 ≤ L_steps[L_steps.length - 1]'(by omega) := by
                  rw [hL_last]; omega
                have hex : ∃ m, ∃ hm : m < L_steps.length, t_e + i.1 ≤ L_steps[m]'hm :=
                  ⟨L_steps.length - 1, by omega, hle_end⟩
                set m := Nat.find hex
                obtain ⟨hm, hle_m⟩ := Nat.find_spec hex
                have hm_pos : 0 < m := by
                  by_contra h0
                  have hm0 : Nat.find hex = 0 := by omega
                  simp only [hm0] at hle_m
                  omega
                refine ⟨m - 1, by omega, ?_, by convert hle_m using 2; omega⟩
                by_contra hge
                have hle_prev : t_e + i.1 ≤ L_steps[m - 1]'(by omega) := Nat.le_of_not_lt hge
                have := Nat.find_min hex (m := m - 1) (by omega)
                exact this ⟨by omega, hle_prev⟩
              let jOf (i : Fin (7 * t_e)) : ℕ := Classical.choose (hfind_j i)
              have hjOf_lt (i : Fin (7 * t_e)) : jOf i + 1 < L_steps.length :=
                (Classical.choose_spec (hfind_j i)).1
              have hjOf_bounds (i : Fin (7 * t_e)) :
                  L_steps[jOf i]'(Nat.lt_of_succ_lt (hjOf_lt i)) < t_e + i.1 ∧
                  t_e + i.1 ≤ L_steps[jOf i + 1]'(hjOf_lt i) :=
                (Classical.choose_spec (hfind_j i)).2
              refine ⟨fun i => lagAt (jOf i + 1) (hjOf_lt i), ?_, ?_, ?_⟩
              · intro i
                refine ⟨(hecho_step (jOf i) (hjOf_lt i)).2.1, ?_⟩
                have hle0 := hlag_anti 0 (jOf i + 1) (by omega) (hjOf_lt i) (Nat.zero_le _)
                have hlag0 : lagAt 0 (by omega) ≤ t_e - 1 := by
                  dsimp only [lagAt]; rw [hL_first]; omega
                exact le_trans hle0 hlag0
              · intro i₁ i₂ hi
                have hj_le : jOf i₁ ≤ jOf i₂ := by
                  by_contra hgt
                  have h1 : jOf i₂ + 1 ≤ jOf i₁ := by omega
                  have h2 : L_steps[jOf i₂ + 1]'(hjOf_lt i₂) ≤
                      L_steps[jOf i₁]'(Nat.lt_of_succ_lt (hjOf_lt i₁)) := by
                    rcases eq_or_lt_of_le h1 with heq | hlt
                    · simp only [heq]; exact le_rfl
                    · exact le_of_lt (List.pairwise_iff_getElem.mp hL_sorted _ _ _ _ hlt)
                  have hb1 := (hjOf_bounds i₁).1
                  have hb2 := (hjOf_bounds i₂).2
                  have : i₁.1 ≤ i₂.1 := hi
                  omega
                exact hlag_anti (jOf i₁ + 1) (jOf i₂ + 1) (hjOf_lt i₁) (hjOf_lt i₂) (by omega)
              · intro i
                exact (hecho_step (jOf i) (hjOf_lt i)).2.2 (t_e + i.1)
                  (hjOf_bounds i).1 (hjOf_bounds i).2
set_option maxRecDepth 4096 in
lemma trajectory_cover_of_monotoneLagFree {n : ℕ} [NeZero n] {δ₀ : ℝ}
    {m : Fin (M_epochs n)} (D : MacroGoodData n δ₀ m)
    (Z : Finset (Fin n)) (Y Y_t : (freshDomain D) → Fin n) (mb : MacroBlockAux n δ₀ (m.1 + 1))
    (w : List Bool) (τ : ℕ) (hτ_ge : tPad n ≤ τ) (hτ_w : τ ≤ w.length)
    (hw_pad : ∀ k ≤ L_macro n, w.take k = (List.ofFn mb.1).take k)
    (hmon : monotoneLagFree (tEarly n) w)
    (hdiff_late : detStateAt (patchDFA D.val.1 (freshDomain D) Y) D.val.2.1 D.val.2.2.1 D.val.2.2.2 w (tLate n) =
      detStateAt (patchDFA D.val.1 (freshDomain D) Y_t) D.val.2.1 D.val.2.2.1 D.val.2.2.2 w (tLate n))
    (x₀ : Fin n) (hx₀ : x₀ ∈ D.val.2.2.1) :
    let A_t := patchDFA D.val.1 (freshDomain D) Y_t
    applyWord A_t (w.take τ) x₀ ∈ HqSet A_t D.val.2.1 D.val.2.2.1 D.val.2.2.2 Z w τ ∨
    applyWord A_t (w.take τ) x₀ ∈ rareHopEndStates A_t D.val.2.1 D.val.2.2.1 D.val.2.2.2 w τ ∨
    applyWord A_t (w.take τ) x₀ ∈ (surv1Set D Z mb).image (applyWord A_t (w.take τ)) ∨
    applyWord A_t (w.take τ) x₀ ∈
      (surv2Set D Z Y mb).image (applyWord A_t ((w.drop (tLate n)).take (τ - tLate n))) ∨
    (∃ t < τ, w[t]? = some true ∧
      applyWord A_t (w.take t) x₀ ∈ freshAt A_t D.val.2.1 D.val.2.2.1 D.val.2.2.2 w t ∧
      survivesInBU A_t D.val.2.1 D.val.2.2.2 ((w.drop (t + 1)).take (τ - (t + 1)))
        (A_t true (applyWord A_t (w.take t) x₀))) := by
  classical
  intro A_t
  have hcov := trajectory_cover_abstract A_t D.val.2.1 D.val.2.2.1 D.val.2.2.2 Z w (tEarly n) τ
    (by unfold tPad at hτ_ge; exact hτ_ge) hτ_w hmon x₀ hx₀
  rcases hcov with h1 | h2 | h3 | h4 | h5
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · right; right; left
    have htE_le_Lm : tEarly n ≤ L_macro n := by unfold L_macro tPad; omega
    have hcongr := patchDFA_agrees_on_BU D Y_t
    have htake_eq : w.take (tEarly n) = (List.ofFn mb.1).take (tEarly n) := hw_pad (tEarly n) htE_le_Lm
    have hsurv_A0 : survivesInBUKilled D.val.1 D.val.2.1 D.val.2.2.2 Z ((List.ofFn mb.1).take (tEarly n)) x₀ := by
      rw [htake_eq] at h3
      exact (survivesInBUKilled_of_congr hcongr.1 hcongr.2 _ x₀).1.mp h3
    have hx0_nZ : x₀ ∉ Z := survivesInBUKilled_not_mem_Z hsurv_A0
    have hx0_s1 : x₀ ∈ surv1Set D Z mb :=
      (mem_surv1Set D Z mb x₀).mpr ⟨Finset.mem_sdiff.mpr ⟨hx₀, hx0_nZ⟩, hsurv_A0⟩
    exact Finset.mem_image.mpr ⟨x₀, hx0_s1, rfl⟩
  · right; right; right; left
    have htLate_le_τ : tLate n ≤ τ := by unfold tLate tPad at *; omega
    have htPad_le_Lm : tLate n + tEarly n ≤ L_macro n := by unfold L_macro tPad tLate; omega
    have hcongr := patchDFA_agrees_on_BU D Y_t
    have hslice_eq : (w.drop (tLate n)).take (tEarly n) =
        ((List.ofFn mb.1).drop (tLate n)).take (tEarly n) := by
      have h1 : w.take (tLate n + tEarly n) = (List.ofFn mb.1).take (tLate n + tEarly n) :=
        hw_pad _ htPad_le_Lm
      have h2 : ∀ l : List Bool, (l.drop (tLate n)).take (tEarly n) =
          (l.take (tLate n + tEarly n)).drop (tLate n) := fun l => by
        rw [List.drop_take, Nat.add_sub_cancel_left]
      rw [h2, h2, h1]
    have hsurv_A0 : survivesInBUKilled D.val.1 D.val.2.1 D.val.2.2.2 Z
        (((List.ofFn mb.1).drop (tLate n)).take (tEarly n))
        (applyWord A_t (w.take (tLate n)) x₀) := by
      have h4' : survivesInBUKilled A_t D.val.2.1 D.val.2.2.2 Z
          ((w.drop (tLate n)).take (tEarly n)) (applyWord A_t (w.take (tLate n)) x₀) := h4
      rw [hslice_eq] at h4'
      exact (survivesInBUKilled_of_congr hcongr.1 hcongr.2 _ _).1.mp h4'
    have hxL_nZ : applyWord A_t (w.take (tLate n)) x₀ ∉ Z := survivesInBUKilled_not_mem_Z hsurv_A0
    have hxL_mem : applyWord A_t (w.take (tLate n)) x₀ ∈ surv2Base D Z Y mb.1 := by
      have hmem_At : applyWord A_t (w.take (tLate n)) x₀ ∈
          detStateAt A_t D.val.2.1 D.val.2.2.1 D.val.2.2.2 w (tLate n) :=
        applyWord_mem_detStateAt A_t D.val.2.1 D.val.2.2.1 D.val.2.2.2 w (tLate n) hx₀
      have hmem_A : applyWord A_t (w.take (tLate n)) x₀ ∈
          detStateAt (patchDFA D.val.1 (freshDomain D) Y) D.val.2.1 D.val.2.2.1 D.val.2.2.2 w (tLate n) := by
        rwa [hdiff_late]
      have htake_L : w.take (tLate n) = (List.ofFn mb.1).take (tLate n) := hw_pad (tLate n) (by omega)
      rw [mem_surv2Base]
      refine ⟨?_, hxL_nZ⟩
      unfold detStateAt at hmem_A ⊢
      rwa [← htake_L]
    have hxL_s2 : applyWord A_t (w.take (tLate n)) x₀ ∈ surv2Set D Z Y mb :=
      (mem_surv2Set D Z Y mb _).mpr ⟨hxL_mem, hsurv_A0⟩
    exact Finset.mem_image.mpr ⟨applyWord A_t (w.take (tLate n)) x₀, hxL_s2,
      (applyWord_take_split A_t w htLate_le_τ x₀).symm⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inr h5)))
end SzykulaAvgReset.Step3
namespace SzykulaAvgReset
open Finset BigOperators Step3
open law_cases law_cases.FinProb.supportBounds law_cases.FinProb.modelSupport
open law_cases.FinProb.entropy_budget resetScale rates depths times windows epochs scaleBounds
open wordFailure colorBounds firstImage pairFailure
open safeWalks mergeGraphs
open preimageProfiles
open periodicWords transitionBounds walkMass excisions walkEvents
open mergeRates epochLengths redExits
open mixingObservations scheduleCases resolventEvents
open seedBounds auxiliaryLaws freshRedChoices blockConditions canonCases
open fiberConditions patchedMaps localLaws deterministicRuns stepTrajectories unusedTargets
open localOutputs outputWords coupledLaws birthSets rareEvents checkpointEvents
open walkEstimates blockEstimates
open couplingEstimates birthEstimates
open Step1.segmentBounds
private lemma matMB_nonneg_s3 {n : ℕ} (A : (Bool → Fin n → Fin n)) (χ : Fin n → Bool) (x y : Fin n) :
    0 ≤ matMB A χ x y := by
  unfold matMB
  have h0 : 0 ≤ alphaTilt := alphaTilt_nonneg
  have h1 : 0 ≤ 1 - alphaTilt := sub_nonneg.mpr alphaTilt_le_one
  exact add_nonneg (by split_ifs <;> linarith) (by split_ifs <;> linarith)
private lemma matPow_nonneg_s3 {n : ℕ} {M : Fin n → Fin n → ℝ}
    (hM : ∀ x y, 0 ≤ M x y) : ∀ r x y, 0 ≤ matPow M r x y
  | 0, x, y => by simp [matPow]; split_ifs <;> norm_num
  | r + 1, x, y => by
      unfold matPow matMul
      exact Finset.sum_nonneg fun z _ => mul_nonneg (matPow_nonneg_s3 hM r x z) (hM z y)
private lemma rowSum_matMB_le_one {n : ℕ} (A : (Bool → Fin n → Fin n)) (χ : Fin n → Bool) (x : Fin n) :
    rowSum (matMB A χ) x ≤ 1 := by
  unfold rowSum matMB
  rw [Finset.sum_add_distrib]
  have h1 : ∑ y : Fin n, (if A false x = y then 1 - alphaTilt else 0) = 1 - alphaTilt := by
    simp
  have h2 : ∑ y : Fin n, (if χ x = true ∧ A true x = y then alphaTilt else 0) ≤ alphaTilt := by
    by_cases hχ : χ x = true
    · simp [hχ]
    · simp [hχ, alphaTilt_nonneg]
  linarith
private def hitUoldEvent {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (y : Fin n) (w_suf : List Bool) : Prop :=
  survivesInBlue D.val.1 D.val.2.1 w_suf y ∧ applyWord D.val.1 w_suf y ∈ D.val.2.2.2
private noncomputable def muHitUold {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (d : ℕ) : ℝ :=
  open Classical in
  mean (unif (Ω := Fin n)) (fun y =>
    mean (bits alphaTilt alphaTilt_nonneg alphaTilt_le_one d) (fun u =>
      if hitUoldEvent D y (List.ofFn u) then (1 : ℝ) else 0))
private lemma wordDist_expect_hitUold {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) :
    ∀ (d : ℕ) (y : Fin n),
      open Classical in
      mean (bits alphaTilt alphaTilt_nonneg alphaTilt_le_one d) (fun u =>
        if hitUoldEvent D y (List.ofFn u) then (1 : ℝ) else 0) =
      ∑ z ∈ D.val.2.2.2, matPow (matMB D.val.1 D.val.2.1) d y z
  | 0, y => by
      classical
      have hnil : ∀ u : Fin 0 → Bool, List.ofFn u = [] := fun u => by simp
      simp only [hnil, hitUoldEvent, survivesInBlue, survivesInBU, applyWord_nil, true_and,
        FinProb.expect_const, matPow, Finset.sum_ite_eq]
  | d + 1, y => by
      classical
      rw [wordDist_expect_cons]
      have hfalse : ∀ u : Fin d → Bool,
          hitUoldEvent D y (List.ofFn (Fin.cons false u)) ↔
            hitUoldEvent D (D.val.1 false y) (List.ofFn u) := by
        intro u
        simp only [List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, hitUoldEvent,
          survivesInBlue, survivesInBU, Bool.false_eq_true, IsEmpty.forall_iff, true_and,
          applyWord, List.foldl_cons]
      have htrue : ∀ u : Fin d → Bool,
          hitUoldEvent D y (List.ofFn (Fin.cons true u)) ↔
            D.val.2.1 y = true ∧ hitUoldEvent D (D.val.1 true y) (List.ofFn u) := by
        intro u
        simp only [List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, hitUoldEvent,
          survivesInBlue, survivesInBU, Finset.notMem_empty, or_false, true_implies,
          applyWord, List.foldl_cons, and_assoc]
      simp_rw [hfalse, htrue]
      rw [wordDist_expect_hitUold D d (D.val.1 false y)]
      have htrue_eval :
          mean (bits alphaTilt alphaTilt_nonneg alphaTilt_le_one d) (fun u =>
            if D.val.2.1 y = true ∧ hitUoldEvent D (D.val.1 true y) (List.ofFn u) then (1 : ℝ) else 0) =
          if D.val.2.1 y = true then ∑ z ∈ D.val.2.2.2, matPow (matMB D.val.1 D.val.2.1) d (D.val.1 true y) z else 0 := by
        by_cases hχ : D.val.2.1 y = true
        · simp only [hχ, true_and, ↓reduceIte]
          exact wordDist_expect_hitUold D d (D.val.1 true y)
        · simp [hχ, FinProb.expect_const]
      rw [htrue_eval]
      have hrhs : ∑ z ∈ D.val.2.2.2, matPow (matMB D.val.1 D.val.2.1) (d + 1) y z =
          (1 - alphaTilt) * (∑ z ∈ D.val.2.2.2, matPow (matMB D.val.1 D.val.2.1) d (D.val.1 false y) z) +
          alphaTilt * (if D.val.2.1 y = true then ∑ z ∈ D.val.2.2.2, matPow (matMB D.val.1 D.val.2.1) d (D.val.1 true y) z else 0) := by
        have hstep : ∀ z : Fin n,
            matPow (matMB D.val.1 D.val.2.1) (d + 1) y z =
              (1 - alphaTilt) * matPow (matMB D.val.1 D.val.2.1) d (D.val.1 false y) z +
              (if D.val.2.1 y = true then alphaTilt * matPow (matMB D.val.1 D.val.2.1) d (D.val.1 true y) z else 0) := by
          intro z
          set M := matMB D.val.1 D.val.2.1
          rw [matPow_succ_left_local M d y z]
          unfold matMul
          have hM : ∀ x : Fin n, M y x =
              (if D.val.1 false y = x then 1 - alphaTilt else 0) +
              (if D.val.2.1 y = true ∧ D.val.1 true y = x then alphaTilt else 0) := fun _ => rfl
          simp_rw [hM, add_mul, ite_mul, zero_mul]
          rw [Finset.sum_add_distrib]
          have ha : ∑ x : Fin n, (if D.val.1 false y = x then (1 - alphaTilt) * matPow M d x z else 0) =
              (1 - alphaTilt) * matPow M d (D.val.1 false y) z := by
            simp
          have hb : ∑ x : Fin n, (if D.val.2.1 y = true ∧ D.val.1 true y = x then alphaTilt * matPow M d x z else 0) =
              if D.val.2.1 y = true then alphaTilt * matPow M d (D.val.1 true y) z else 0 := by
            by_cases hχ : D.val.2.1 y = true <;> simp [hχ]
          rw [ha, hb]
        simp_rw [hstep, Finset.sum_add_distrib, ← Finset.mul_sum]
        congr 1
        by_cases hχ : D.val.2.1 y = true <;> simp [hχ, ← Finset.mul_sum]
      linarith
private lemma muHitUold_eq_sum_nuDist {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (d : ℕ) :
    muHitUold D d = ∑ z ∈ D.val.2.2.2, nuDist D.val.1 D.val.2.1 d z := by
  classical
  unfold muHitUold
  simp_rw [wordDist_expect_hitUold D d]
  unfold mean unif nuDist
  simp only [Fintype.card_fin]
  rw [← Finset.mul_sum, Finset.sum_comm, ← Finset.sum_div, inv_mul_eq_div]
private lemma muHitUold_nonneg {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (d : ℕ) :
    0 ≤ muHitUold D d := by
  rw [muHitUold_eq_sum_nuDist]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  refine Finset.sum_nonneg fun z _ => ?_
  unfold nuDist
  exact div_nonneg (Finset.sum_nonneg fun x _ => matPow_nonneg_s3 (matMB_nonneg_s3 D.val.1 D.val.2.1) d x z) hn_pos.le
private lemma sum_nuDist_le_of_eventEnu {n : ℕ} [NeZero n] {A : (Bool → Fin n → Fin n)}
    {χ : Fin n → Bool} {d : ℕ} (hEnu : eventEnu n A χ) (hd : d < D_nu)
    {U : Finset (Fin n)} {ε : ℝ} (hε : 0 ≤ ε) (hU : (U.card : ℝ) ≤ ε * (n : ℝ)) :
    ∑ z ∈ U, nuDist A χ d z ≤ Real.sqrt (260 / 100 : ℝ) * Real.sqrt ε * ((91 / 100 : ℝ) ^ d) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hnu_nn : ∀ z, 0 ≤ nuDist A χ d z := fun z =>
    div_nonneg (Finset.sum_nonneg fun x _ => matPow_nonneg_s3 (matMB_nonneg_s3 A χ) d x z) hn_pos.le
  have hcs : (∑ z ∈ U, nuDist A χ d z) ^ 2 ≤ (U.card : ℝ) * ∑ z ∈ U, nuDist A χ d z ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq U (fun _ => (1 : ℝ)) (fun z => nuDist A χ d z)
    simpa [one_mul, one_pow] using h
  have hsub : ∑ z ∈ U, nuDist A χ d z ^ 2 ≤ l2NormSq (nuDist A χ d) :=
    Finset.sum_le_univ_sum_of_nonneg fun z => sq_nonneg _
  have hbound : (n : ℝ) * l2NormSq (nuDist A χ d) ≤ (260 / 100 : ℝ) * ((91 / 100 : ℝ) ^ (2 * d)) :=
    hEnu d hd
  have hsq : (∑ z ∈ U, nuDist A χ d z) ^ 2 ≤
      (Real.sqrt (260 / 100 : ℝ) * Real.sqrt ε * ((91 / 100 : ℝ) ^ d)) ^ 2 := by
    calc (∑ z ∈ U, nuDist A χ d z) ^ 2
        ≤ (U.card : ℝ) * l2NormSq (nuDist A χ d) :=
          le_trans hcs (mul_le_mul_of_nonneg_left hsub (Nat.cast_nonneg _))
      _ ≤ (ε * (n : ℝ)) * l2NormSq (nuDist A χ d) :=
          mul_le_mul_of_nonneg_right hU (Finset.sum_nonneg fun z _ => sq_nonneg _)
      _ = ε * ((n : ℝ) * l2NormSq (nuDist A χ d)) := by ring
      _ ≤ ε * ((260 / 100 : ℝ) * ((91 / 100 : ℝ) ^ (2 * d))) :=
          mul_le_mul_of_nonneg_left hbound hε
      _ = (Real.sqrt (260 / 100 : ℝ) * Real.sqrt ε * ((91 / 100 : ℝ) ^ d)) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hε, ← pow_mul]
          ring
  have hlhs_nn : 0 ≤ ∑ z ∈ U, nuDist A χ d z := Finset.sum_nonneg fun z _ => hnu_nn z
  have hrhs_nn : 0 ≤ Real.sqrt (260 / 100 : ℝ) * Real.sqrt ε * ((91 / 100 : ℝ) ^ d) := by positivity
  rw [← Real.sqrt_sq hlhs_nn, ← Real.sqrt_sq hrhs_nn]
  exact Real.sqrt_le_sqrt hsq
private lemma muHitUold_le_lt_Dnu {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) {d : ℕ} (hd : d < D_nu) :
    muHitUold D d ≤ (44 / 10000 : ℝ) * ((91 / 100 : ℝ) ^ d) := by
  rw [muHitUold_eq_sum_nuDist]
  have h1 := sum_nuDist_le_of_eventEnu D.property.2.2.1 hd epsRev_nonneg D.property.2.2.2.2.2.2.2.2.2.1
  have hcoef : Real.sqrt (260 / 100 : ℝ) * Real.sqrt epsRev ≤ (44 / 10000 : ℝ) := by
    rw [← Real.sqrt_mul (by norm_num)]
    have hsq : (260 / 100 : ℝ) * epsRev ≤ (44 / 10000 : ℝ) ^ 2 := by
      unfold epsRev; norm_num
    calc Real.sqrt ((260 / 100 : ℝ) * epsRev)
        ≤ Real.sqrt ((44 / 10000 : ℝ) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = (44 / 10000 : ℝ) := Real.sqrt_sq (by norm_num)
  exact le_trans h1 (mul_le_mul_of_nonneg_right hcoef (by positivity))
private lemma sum_nuDist_succ_le {n : ℕ} [NeZero n] (A : (Bool → Fin n → Fin n)) (χ : Fin n → Bool) (d : ℕ) :
    ∑ z : Fin n, nuDist A χ (d + 1) z ≤ ∑ z : Fin n, nuDist A χ d z := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  unfold nuDist
  rw [← Finset.sum_div, ← Finset.sum_div]
  refine div_le_div_of_nonneg_right ?_ hn_pos.le
  rw [Finset.sum_comm]
  calc ∑ x : Fin n, ∑ y : Fin n, matPow (matMB A χ) (d + 1) x y
      = ∑ x : Fin n, ∑ z : Fin n, matPow (matMB A χ) d x z * rowSum (matMB A χ) z := by
          refine Finset.sum_congr rfl fun x _ => ?_
          simp only [matPow, matMul, rowSum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [← Finset.mul_sum]
    _ ≤ ∑ x : Fin n, ∑ z : Fin n, matPow (matMB A χ) d x z * 1 := by
          refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun z _ => ?_
          exact mul_le_mul_of_nonneg_left (rowSum_matMB_le_one A χ z)
            (matPow_nonneg_s3 (matMB_nonneg_s3 A χ) d x z)
    _ = ∑ z : Fin n, ∑ x : Fin n, matPow (matMB A χ) d x z := by
          simp only [mul_one]
          exact Finset.sum_comm
private lemma sum_nuDist_antitone {n : ℕ} [NeZero n] (A : (Bool → Fin n → Fin n)) (χ : Fin n → Bool)
    {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) :
    ∑ z : Fin n, nuDist A χ d₂ z ≤ ∑ z : Fin n, nuDist A χ d₁ z := by
  induction h with
  | refl => exact le_rfl
  | @step k _ ih => exact le_trans (sum_nuDist_succ_le A χ k) ih
private lemma muHitUold_le_ge_Dnu {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) {d : ℕ} (hd : D_nu ≤ d) :
    muHitUold D d ≤ (6 / 100000 : ℝ) := by
  rw [muHitUold_eq_sum_nuDist]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hnu_nn : ∀ z, 0 ≤ nuDist D.val.1 D.val.2.1 d z := fun z =>
    div_nonneg (Finset.sum_nonneg fun x _ => matPow_nonneg_s3 (matMB_nonneg_s3 D.val.1 D.val.2.1) d x z) hn_pos.le
  have h1 : ∑ z ∈ D.val.2.2.2, nuDist D.val.1 D.val.2.1 d z ≤ ∑ z : Fin n, nuDist D.val.1 D.val.2.1 d z :=
    Finset.sum_le_univ_sum_of_nonneg hnu_nn
  have h2 : ∑ z : Fin n, nuDist D.val.1 D.val.2.1 d z ≤ ∑ z : Fin n, nuDist D.val.1 D.val.2.1 109 z :=
    sum_nuDist_antitone D.val.1 D.val.2.1 (by unfold D_nu at hd; omega)
  have h3 : ∑ z : Fin n, nuDist D.val.1 D.val.2.1 109 z ≤
      Real.sqrt (260 / 100 : ℝ) * Real.sqrt 1 * ((91 / 100 : ℝ) ^ 109) :=
    sum_nuDist_le_of_eventEnu D.property.2.2.1 (by unfold D_nu; omega) (by norm_num) (by simp)
  have h4 : Real.sqrt (260 / 100 : ℝ) * Real.sqrt 1 * ((91 / 100 : ℝ) ^ 109) ≤ (6 / 100000 : ℝ) := by
    rw [Real.sqrt_one, mul_one]
    have hsqrt : Real.sqrt (260 / 100 : ℝ) ≤ (162 / 100 : ℝ) := by
      calc Real.sqrt (260 / 100 : ℝ)
          ≤ Real.sqrt ((162 / 100 : ℝ) ^ 2) := Real.sqrt_le_sqrt (by norm_num)
        _ = (162 / 100 : ℝ) := Real.sqrt_sq (by norm_num)
    have hpow : ((91 / 100 : ℝ) ^ 109) ≤ (35 / 1000000 : ℝ) := by norm_num
    nlinarith [Real.sqrt_nonneg (260 / 100 : ℝ)]
  linarith
private lemma muHitUold_le_44e4 {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (d : ℕ) :
    muHitUold D d ≤ (44 / 10000 : ℝ) := by
  by_cases hd : d < D_nu
  · have h1 := muHitUold_le_lt_Dnu D hd
    have hpow : ((91 / 100 : ℝ) ^ d) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    nlinarith
  · have h1 := muHitUold_le_ge_Dnu D (Nat.le_of_not_lt hd)
    linarith
private lemma muHitUold_le_sqrt_Zd2 {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (d : ℕ) :
    muHitUold D d ≤ Real.sqrt (Z_d2 D.val.1 D.val.2.1 d) := by
  rw [muHitUold_eq_sum_nuDist]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hnu_nn : ∀ z, 0 ≤ nuDist D.val.1 D.val.2.1 d z := fun z =>
    div_nonneg (Finset.sum_nonneg fun x _ => matPow_nonneg_s3 (matMB_nonneg_s3 D.val.1 D.val.2.1) d x z) hn_pos.le
  have h1 : ∑ z ∈ D.val.2.2.2, nuDist D.val.1 D.val.2.1 d z ≤ ∑ z : Fin n, nuDist D.val.1 D.val.2.1 d z :=
    Finset.sum_le_univ_sum_of_nonneg hnu_nn
  have hsum_eq : ∑ z : Fin n, nuDist D.val.1 D.val.2.1 d z =
      (∑ x : Fin n, rowSum (matPow (matMB D.val.1 D.val.2.1) d) x) / (n : ℝ) := by
    simp only [nuDist, rowSum, ← Finset.sum_div]
    rw [Finset.sum_comm]
  have hcs : (∑ x : Fin n, rowSum (matPow (matMB D.val.1 D.val.2.1) d) x) ^ 2 ≤
      (n : ℝ) * ∑ x : Fin n, rowSum (matPow (matMB D.val.1 D.val.2.1) d) x ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
      (fun _ => (1 : ℝ)) (fun x => rowSum (matPow (matMB D.val.1 D.val.2.1) d) x)
    simpa [one_mul, one_pow] using h
  have hsq : ((∑ x : Fin n, rowSum (matPow (matMB D.val.1 D.val.2.1) d) x) / (n : ℝ)) ^ 2 ≤
      Z_d2 D.val.1 D.val.2.1 d := by
    rw [Z_d2, div_pow, div_le_div_iff₀ (sq_pos_of_pos hn_pos) hn_pos]
    calc (∑ x : Fin n, rowSum (matPow (matMB D.val.1 D.val.2.1) d) x) ^ 2 * (n : ℝ)
        ≤ ((n : ℝ) * ∑ x : Fin n, rowSum (matPow (matMB D.val.1 D.val.2.1) d) x ^ 2) * (n : ℝ) :=
          mul_le_mul_of_nonneg_right hcs hn_pos.le
      _ = (∑ x : Fin n, rowSum (matPow (matMB D.val.1 D.val.2.1) d) x ^ 2) * (n : ℝ) ^ 2 := by ring
  have hnn : 0 ≤ (∑ x : Fin n, rowSum (matPow (matMB D.val.1 D.val.2.1) d) x) / (n : ℝ) :=
    div_nonneg (Finset.sum_nonneg fun x _ =>
      Finset.sum_nonneg fun y _ => matPow_nonneg_s3 (matMB_nonneg_s3 D.val.1 D.val.2.1) d x y) hn_pos.le
  have h2 : (∑ x : Fin n, rowSum (matPow (matMB D.val.1 D.val.2.1) d) x) / (n : ℝ) ≤
      Real.sqrt (Z_d2 D.val.1 D.val.2.1 d) := by
    rw [← Real.sqrt_sq hnn]
    exact Real.sqrt_le_sqrt hsq
  linarith
private lemma sum_muHitUold_le {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) {τ : ℕ} (hτ : τ ≤ L_max n) :
    ∑ d ∈ Finset.range τ, muHitUold D d ≤ (493 / 10000 : ℝ) := by
  classical
  have hsplit : ∑ d ∈ Finset.range τ, muHitUold D d =
      (∑ d ∈ (Finset.range τ).filter (· < D_nu), muHitUold D d) +
      (∑ d ∈ (Finset.range τ).filter (fun d => ¬ d < D_nu), muHitUold D d) :=
    (Finset.sum_filter_add_sum_filter_not (Finset.range τ) (· < D_nu) (muHitUold D)).symm
  rw [hsplit]
  have hpart1 : ∑ d ∈ (Finset.range τ).filter (· < D_nu), muHitUold D d ≤ (44 / 900 : ℝ) := by
    have hsub : (Finset.range τ).filter (· < D_nu) ⊆ Finset.range D_nu := by
      intro d hd; exact Finset.mem_range.mpr (Finset.mem_filter.mp hd).2
    calc ∑ d ∈ (Finset.range τ).filter (· < D_nu), muHitUold D d
        ≤ ∑ d ∈ Finset.range D_nu, muHitUold D d :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun d _ _ => muHitUold_nonneg D d
      _ ≤ ∑ d ∈ Finset.range D_nu, (44 / 10000 : ℝ) * ((91 / 100 : ℝ) ^ d) :=
          Finset.sum_le_sum fun d hd => muHitUold_le_lt_Dnu D (Finset.mem_range.mp hd)
      _ = (44 / 10000 : ℝ) * ∑ d ∈ Finset.range D_nu, ((91 / 100 : ℝ) ^ d) := by
          rw [← Finset.mul_sum]
      _ = (44 / 10000 : ℝ) * ((1 - (91 / 100 : ℝ) ^ D_nu) / (1 - (91 / 100 : ℝ))) := by
          rw [geom_sum_eq (by norm_num)]; ring
      _ ≤ (44 / 10000 : ℝ) * (1 / (1 - (91 / 100 : ℝ))) := by
          gcongr
          have : (0 : ℝ) ≤ (91 / 100 : ℝ) ^ D_nu := by positivity
          linarith
      _ = (44 / 900 : ℝ) := by norm_num
  have hpart2 : ∑ d ∈ (Finset.range τ).filter (fun d => ¬ d < D_nu), muHitUold D d ≤
      (4 / 10000 : ℝ) := by
    have hsub : (Finset.range τ).filter (fun d => ¬ d < D_nu) ⊆ Finset.Icc D_nu (L_max n) := by
      intro d hd
      rcases Finset.mem_filter.mp hd with ⟨hr, hge⟩
      exact Finset.mem_Icc.mpr ⟨Nat.le_of_not_lt hge, by have := Finset.mem_range.mp hr; omega⟩
    calc ∑ d ∈ (Finset.range τ).filter (fun d => ¬ d < D_nu), muHitUold D d
        ≤ ∑ d ∈ Finset.Icc D_nu (L_max n), muHitUold D d :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun d _ _ => muHitUold_nonneg D d
      _ ≤ ∑ d ∈ Finset.Icc D_nu (L_max n), Real.sqrt (Z_d2 D.val.1 D.val.2.1 d) :=
          Finset.sum_le_sum fun d _ => muHitUold_le_sqrt_Zd2 D d
      _ ≤ 12 * ((91 / 100 : ℝ) ^ D_nu) := D.property.2.2.2.1.2
      _ ≤ (4 / 10000 : ℝ) := by unfold D_nu; norm_num
  linarith
private lemma survivesInBU_congr {n : ℕ} {A₁ A₂ : (Bool → Fin n → Fin n)} {χ : Fin n → Bool}
    {U : Finset (Fin n)} (ha : A₁ false = A₂ false)
    (hb : ∀ v, χ v = true ∨ v ∈ U → A₁ true v = A₂ true v) :
    ∀ (w : List Bool) (x : Fin n),
      (survivesInBU A₁ χ U w x ↔ survivesInBU A₂ χ U w x) ∧
      (survivesInBU A₁ χ U w x → applyWord A₁ w x = applyWord A₂ w x)
  | [], _ => ⟨Iff.rfl, fun _ => rfl⟩
  | c :: ws, x => by
      cases c
      · have ih := survivesInBU_congr ha hb ws (A₁ false x)
        have hstep : A₁ false x = A₂ false x := congrFun ha x
        refine ⟨?_, ?_⟩
        · simp only [survivesInBU, Bool.false_eq_true, IsEmpty.forall_iff, true_and, ← hstep]
          exact ih.1
        · intro h
          simp only [applyWord, List.foldl_cons]
          rw [← hstep]
          exact ih.2 h.2
      · refine ⟨?_, ?_⟩
        · constructor
          · intro h
            have hstep : A₁ true x = A₂ true x := hb x (h.1 rfl)
            refine ⟨h.1, ?_⟩
            rw [← hstep]
            exact (survivesInBU_congr ha hb ws (A₁ true x)).1.mp h.2
          · intro h
            have hstep : A₁ true x = A₂ true x := hb x (h.1 rfl)
            refine ⟨h.1, ?_⟩
            rw [hstep]
            exact (survivesInBU_congr ha hb ws (A₂ true x)).1.mpr h.2
        · intro h
          have hstep : A₁ true x = A₂ true x := hb x (h.1 rfl)
          simp only [applyWord, List.foldl_cons]
          rw [← hstep]
          exact (survivesInBU_congr ha hb ws (A₁ true x)).2 h.2
private lemma survivesInBlue_congr {n : ℕ} {A₁ A₂ : (Bool → Fin n → Fin n)} {χ : Fin n → Bool}
    (ha : A₁ false = A₂ false)
    (hb : ∀ v, χ v = true → A₁ true v = A₂ true v)
    (w : List Bool) (x : Fin n) :
    (survivesInBlue A₁ χ w x ↔ survivesInBlue A₂ χ w x) ∧
    (survivesInBlue A₁ χ w x → applyWord A₁ w x = applyWord A₂ w x) :=
  survivesInBU_congr ha (fun v hv => hb v (hv.resolve_right (by simp))) w x
private lemma detRun_congr_of_take_eq {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (Y₁ Y₂ : (freshDomain D) → Fin n) (w₁ w₂ : List Bool) (t : ℕ)
    (hw : w₁.take t = w₂.take t)
    (hY : ∀ v : (freshDomain D),
      v.1 ∈ detRevAt (patchDFA D.val.1 (freshDomain D) Y₁) D.val.2.1 D.val.2.2.1 D.val.2.2.2 w₁ t → Y₁ v = Y₂ v) :
    ∀ s ≤ t,
      detRun (patchDFA D.val.1 (freshDomain D) Y₁) D.val.2.1 D.val.2.2.1 D.val.2.2.2 (w₁.take s) =
        detRun (patchDFA D.val.1 (freshDomain D) Y₂) D.val.2.1 D.val.2.2.1 D.val.2.2.2 (w₂.take s) ∧
      ∀ x₀ ∈ D.val.2.2.1,
        applyWord (patchDFA D.val.1 (freshDomain D) Y₁) (w₁.take s) x₀ =
          applyWord (patchDFA D.val.1 (freshDomain D) Y₂) (w₂.take s) x₀ := by
  set A₁ := patchDFA D.val.1 (freshDomain D) Y₁
  set A₂ := patchDFA D.val.1 (freshDomain D) Y₂
  intro s hs
  induction s with
  | zero => simp [detRun, applyWord_nil]
  | succ s ih =>
      obtain ⟨hdet, happ⟩ := ih (Nat.le_of_succ_le hs)
      have hlen_eq : min t w₁.length = min t w₂.length := by
        simpa [List.length_take] using congrArg List.length hw
      by_cases hslen : s < w₁.length
      · have hslen2 : s < w₂.length := by omega
        have hget : w₁[s] = w₂[s] := by
          have h1 : (w₁.take t)[s]'(by simp; omega) = (w₂.take t)[s]'(by simp; omega) := by
            simp [hw]
          simpa [List.getElem_take] using h1
        have hstep_eq : ∀ x ∈ detStateAt A₁ D.val.2.1 D.val.2.2.1 D.val.2.2.2 w₁ s,
            A₁ w₁[s] x = A₂ w₂[s] x := by
          intro x hx
          rw [← hget]
          cases hws : w₁[s]
          · exact congrFun ((patchDFA_agrees_on_BU D Y₁).1.trans (patchDFA_agrees_on_BU D Y₂).1.symm) x
          · by_cases hBU : D.val.2.1 x = true ∨ x ∈ D.val.2.2.2
            · exact ((patchDFA_agrees_on_BU D Y₁).2 x hBU).trans
                ((patchDFA_agrees_on_BU D Y₂).2 x hBU).symm
            · push Not at hBU
              have hR : x ∈ (freshDomain D) := by
                unfold freshDomain
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Bool.eq_false_iff.mpr hBU.1, hBU.2⟩
              have hrev : x ∈ detRevAt A₁ D.val.2.1 D.val.2.2.1 D.val.2.2.2 w₁ (s + 1) := by
                rw [mem_detRevAt_succ_iff A₁ D.val.2.1 D.val.2.2.1 D.val.2.2.2 w₁ hslen x]
                right
                refine ⟨by rw [List.getElem?_eq_getElem hslen, hws], hx, Bool.eq_false_iff.mpr hBU.1⟩
              have hrev_t : x ∈ detRevAt A₁ D.val.2.1 D.val.2.2.1 D.val.2.2.2 w₁ t :=
                detRevAt_mono A₁ D.val.2.1 D.val.2.2.1 D.val.2.2.2 w₁ hs hrev
              have hYeq : Y₁ ⟨x, hR⟩ = Y₂ ⟨x, hR⟩ := hY ⟨x, hR⟩ hrev_t
              simp [A₁, A₂, patchDFA, hR, hYeq]
        constructor
        · rw [list_take_succ_of_lt hslen, list_take_succ_of_lt hslen2,
            detRun_append, detRun_append, ← hdet, ← hget]
          have himg : (detRun A₁ D.val.2.1 D.val.2.2.1 D.val.2.2.2 (w₁.take s)).1.image (A₁ w₁[s]) =
              (detRun A₁ D.val.2.1 D.val.2.2.1 D.val.2.2.2 (w₁.take s)).1.image (A₂ w₁[s]) := by
            refine Finset.image_congr fun x hx => ?_
            have := hstep_eq x hx
            rwa [← hget] at this
          cases hws : w₁[s]
          · rw [hws] at himg; simp [detRun, himg]
          · rw [hws] at himg; simp [detRun, himg]
        · intro x₀ hx₀
          have happ_sing : ∀ (A : (Bool → Fin n → Fin n)) (c : Bool) (x : Fin n), applyWord A [c] x = A c x :=
            fun _ _ _ => rfl
          rw [list_take_succ_of_lt hslen, list_take_succ_of_lt hslen2,
            applyWord_append, applyWord_append, happ_sing, happ_sing, ← happ x₀ hx₀]
          exact hstep_eq _ (applyWord_mem_detStateAt A₁ D.val.2.1 D.val.2.2.1 D.val.2.2.2 w₁ s hx₀)
      · have hslen2 : ¬ s < w₂.length := by omega
        have ht1 : w₁.take (s + 1) = w₁.take s := by
          rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
        have ht2 : w₂.take (s + 1) = w₂.take s := by
          rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
        rw [ht1, ht2]
        exact ⟨hdet, happ⟩
private lemma freshAt_adapted {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (t : ℕ)
    (Y₁ Y₂ : (freshDomain D) → Fin n) (w₁ w₂ : List Bool)
    (hw : w₁.take t = w₂.take t)
    (hY : ∀ v : (freshDomain D),
      v.1 ∈ detRevAt (patchDFA D.val.1 (freshDomain D) Y₁) D.val.2.1 D.val.2.2.1 D.val.2.2.2 w₁ t → Y₁ v = Y₂ v) :
    ∀ s ≤ t,
      freshAt (patchDFA D.val.1 (freshDomain D) Y₁) D.val.2.1 D.val.2.2.1 D.val.2.2.2 w₁ s =
        freshAt (patchDFA D.val.1 (freshDomain D) Y₂) D.val.2.1 D.val.2.2.1 D.val.2.2.2 w₂ s := by
  intro s hs
  have hdet := (detRun_congr_of_take_eq D Y₁ Y₂ w₁ w₂ t hw hY s hs).1
  unfold freshAt detStateAt detRevAt
  rw [hdet]
private lemma firstFreshAt_adapted_starvation {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (t : ℕ)
    (Y₁ Y₂ : (freshDomain D) → Fin n) (w₁ w₂ : List Bool)
    (hw : w₁.take t = w₂.take t)
    (hY : ∀ v : (freshDomain D),
      v.1 ∈ detRevAt (patchDFA D.val.1 (freshDomain D) Y₁) D.val.2.1 D.val.2.2.1 D.val.2.2.2 w₁ t → Y₁ v = Y₂ v) :
    firstFreshAt (patchDFA D.val.1 (freshDomain D) Y₁) D.val.2.1 D.val.2.2.1 D.val.2.2.2 w₁ t =
      firstFreshAt (patchDFA D.val.1 (freshDomain D) Y₂) D.val.2.1 D.val.2.2.1 D.val.2.2.2 w₂ t := by
  classical
  have hcongr := detRun_congr_of_take_eq D Y₁ Y₂ w₁ w₂ t hw hY
  have hfr := freshAt_adapted D t Y₁ Y₂ w₁ w₂ hw hY
  have hget : ∀ s < t, w₁[s]? = w₂[s]? := by
    intro s hs
    have h1 : (w₁.take t)[s]? = (w₂.take t)[s]? := congrArg (·[s]?) hw
    rwa [List.getElem?_take_of_lt hs, List.getElem?_take_of_lt hs] at h1
  unfold firstFreshAt
  rw [hfr t le_rfl]
  refine Finset.filter_congr fun v _ => ?_
  constructor
  · rintro ⟨x₀, hx₀, happ, hno⟩
    refine ⟨x₀, hx₀, (hcongr t le_rfl).2 x₀ hx₀ ▸ happ, fun s hs hws => ?_⟩
    rw [← (hcongr s (le_of_lt hs)).2 x₀ hx₀, ← hfr s (le_of_lt hs)]
    exact hno s hs (by rwa [hget s hs])
  · rintro ⟨x₀, hx₀, happ, hno⟩
    refine ⟨x₀, hx₀, (hcongr t le_rfl).2 x₀ hx₀ |>.trans happ, fun s hs hws => ?_⟩
    rw [(hcongr s (le_of_lt hs)).2 x₀ hx₀, hfr s (le_of_lt hs)]
    exact hno s hs (by rwa [← hget s hs])
private lemma freshBirthUold_adapted_starvation {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (t : ℕ)
    (Y₁ Y₂ : (freshDomain D) → Fin n) (w₁ w₂ : List Bool)
    (hw : w₁.take t = w₂.take t)
    (hY : ∀ v : (freshDomain D),
      v.1 ∈ detRevAt (patchDFA D.val.1 (freshDomain D) Y₁) D.val.2.1 D.val.2.2.1 D.val.2.2.2 w₁ t → Y₁ v = Y₂ v) :
    freshBirthUold (patchDFA D.val.1 (freshDomain D) Y₁) D.val.2.1 D.val.2.2.1 D.val.2.2.2 w₁ t =
      freshBirthUold (patchDFA D.val.1 (freshDomain D) Y₂) D.val.2.1 D.val.2.2.1 D.val.2.2.2 w₂ t := by
  classical
  set A₁ := patchDFA D.val.1 (freshDomain D) Y₁
  set A₂ := patchDFA D.val.1 (freshDomain D) Y₂
  have hcongr := detRun_congr_of_take_eq D Y₁ Y₂ w₁ w₂ t hw hY
  have hfr := freshAt_adapted D t Y₁ Y₂ w₁ w₂ hw hY
  have hget : ∀ s < t, w₁[s]? = w₂[s]? := by
    intro s hs
    have h1 : (w₁.take t)[s]? = (w₂.take t)[s]? := congrArg (·[s]?) hw
    rwa [List.getElem?_take_of_lt hs, List.getElem?_take_of_lt hs] at h1
  have hslice : ∀ s < t, (w₁.drop (s + 1)).take (t - (s + 1)) = (w₂.drop (s + 1)).take (t - (s + 1)) := by
    intro s hs
    have h1 : ∀ l : List Bool, (l.drop (s + 1)).take (t - (s + 1)) = (l.take t).drop (s + 1) := by
      intro l
      rw [List.drop_take]
    rw [h1, h1, hw]
  have hBU : A₁ false = A₂ false ∧ ∀ v, D.val.2.1 v = true ∨ v ∈ D.val.2.2.2 → A₁ true v = A₂ true v :=
    ⟨(patchDFA_agrees_on_BU D Y₁).1.trans (patchDFA_agrees_on_BU D Y₂).1.symm,
     fun v hv => ((patchDFA_agrees_on_BU D Y₁).2 v hv).trans ((patchDFA_agrees_on_BU D Y₂).2 v hv).symm⟩
  have hstep_v : ∀ s < t, w₁[s]? = some true → ∀ v ∈ freshAt A₁ D.val.2.1 D.val.2.2.1 D.val.2.2.2 w₁ s,
      A₁ true v = A₂ true v := by
    intro s hs hws v hv
    have hmemS : v ∈ detStateAt A₁ D.val.2.1 D.val.2.2.1 D.val.2.2.2 w₁ s := (Finset.mem_filter.mp hv).1
    have hred : D.val.2.1 v = false := (Finset.mem_filter.mp hv).2.1
    have hnrev : v ∉ detRevAt A₁ D.val.2.1 D.val.2.2.1 D.val.2.2.2 w₁ s := (Finset.mem_filter.mp hv).2.2
    have hnU0 : v ∉ D.val.2.2.2 := fun h => hnrev (detRun_U_subset A₁ D.val.2.1 D.val.2.2.1 D.val.2.2.2 _ h)
    have hR : v ∈ (freshDomain D) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hred, hnU0⟩
    have hslen : s < w₁.length := by
      by_contra h
      rw [List.getElem?_eq_none (Nat.le_of_not_lt h)] at hws
      cases hws
    have hrev : v ∈ detRevAt A₁ D.val.2.1 D.val.2.2.1 D.val.2.2.2 w₁ (s + 1) := by
      rw [mem_detRevAt_succ_iff A₁ D.val.2.1 D.val.2.2.1 D.val.2.2.2 w₁ hslen v]
      exact Or.inr ⟨hws, hmemS, hred⟩
    have hrev_t : v ∈ detRevAt A₁ D.val.2.1 D.val.2.2.1 D.val.2.2.2 w₁ t :=
      detRevAt_mono A₁ D.val.2.1 D.val.2.2.1 D.val.2.2.2 w₁ hs hrev
    have hYeq : Y₁ ⟨v, hR⟩ = Y₂ ⟨v, hR⟩ := hY ⟨v, hR⟩ hrev_t
    simp [A₁, A₂, patchDFA, hR, hYeq]
  unfold freshBirthUold
  have hS : detStateAt A₁ D.val.2.1 D.val.2.2.1 D.val.2.2.2 w₁ t = detStateAt A₂ D.val.2.1 D.val.2.2.1 D.val.2.2.2 w₂ t := by
    unfold detStateAt; rw [(hcongr t le_rfl).1]
  rw [hS]
  refine Finset.filter_congr fun z _ => ?_
  constructor
  · rintro ⟨s, hs, hws, v, hv, hsurv, hnb, happ⟩
    refine ⟨s, hs, by rwa [← hget s hs], v, by rwa [← hfr s (le_of_lt hs)], ?_, ?_, ?_⟩
    · rw [← hslice s hs, ← hstep_v s hs hws v hv]
      exact (survivesInBU_congr hBU.1 hBU.2 _ _).1.mp hsurv
    · rw [← hslice s hs, ← hstep_v s hs hws v hv]
      intro hb
      exact hnb ((survivesInBlue_congr hBU.1 (fun x hx => hBU.2 x (Or.inl hx)) _ _).1.mpr hb)
    · rw [← hslice s hs, ← hstep_v s hs hws v hv]
      exact ((survivesInBU_congr hBU.1 hBU.2 _ _).2 hsurv).symm.trans happ
  · rintro ⟨s, hs, hws, v, hv, hsurv, hnb, happ⟩
    have hws1 : w₁[s]? = some true := by rwa [hget s hs]
    have hv1 : v ∈ freshAt A₁ D.val.2.1 D.val.2.2.1 D.val.2.2.2 w₁ s := by rwa [hfr s (le_of_lt hs)]
    have hstep := hstep_v s hs hws1 v hv1
    have hsurv1 : survivesInBU A₁ D.val.2.1 D.val.2.2.2 ((w₁.drop (s + 1)).take (t - (s + 1))) (A₁ true v) := by
      rw [hslice s hs, hstep]
      exact (survivesInBU_congr hBU.1 hBU.2 _ _).1.mpr hsurv
    refine ⟨s, hs, hws1, v, hv1, hsurv1, ?_, ?_⟩
    · intro hb
      apply hnb
      rw [← hslice s hs, ← hstep]
      exact (survivesInBlue_congr hBU.1 (fun x hx => hBU.2 x (Or.inl hx)) _ _).1.mp hb
    · rw [hslice s hs, hstep] at hsurv1 ⊢
      exact ((survivesInBU_congr hBU.1 hBU.2 _ _).2 hsurv1).trans happ
private lemma freshRemAt_adapted_starvation {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (t : ℕ)
    (Y₁ Y₂ : (freshDomain D) → Fin n) (w₁ w₂ : List Bool)
    (hw : w₁.take t = w₂.take t)
    (hY : ∀ v : (freshDomain D),
      v.1 ∈ detRevAt (patchDFA D.val.1 (freshDomain D) Y₁) D.val.2.1 D.val.2.2.1 D.val.2.2.2 w₁ t → Y₁ v = Y₂ v) :
    freshRemAt (patchDFA D.val.1 (freshDomain D) Y₁) D.val.2.1 D.val.2.2.1 D.val.2.2.2 w₁ t =
      freshRemAt (patchDFA D.val.1 (freshDomain D) Y₂) D.val.2.1 D.val.2.2.1 D.val.2.2.2 w₂ t := by
  unfold freshRemAt
  rw [freshAt_adapted D t Y₁ Y₂ w₁ w₂ hw hY t le_rfl,
      firstFreshAt_adapted_starvation D t Y₁ Y₂ w₁ w₂ hw hY,
      freshBirthUold_adapted_starvation D t Y₁ Y₂ w₁ w₂ hw hY]
private lemma sum_firstFreshAt_le_S0 {n : ℕ} (A : (Bool → Fin n → Fin n)) (χ : Fin n → Bool)
    (S₀ U₀ : Finset (Fin n)) (w : List Bool) (I : Finset ℕ) :
    ∑ t ∈ I, (if w[t]? = some true then (firstFreshAt A χ S₀ U₀ w t).card else 0) ≤ S₀.card := by
  classical
  let P : Finset (ℕ × Fin n) :=
    I.biUnion (fun t =>
      if w[t]? = some true then (firstFreshAt A χ S₀ U₀ w t).map ⟨fun v => (t, v), fun _ _ h => (Prod.mk.inj h).2⟩
      else ∅)
  have hcard_P : P.card =
      ∑ t ∈ I, (if w[t]? = some true then (firstFreshAt A χ S₀ U₀ w t).card else 0) := by
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun t _ => ?_
      split_ifs <;> simp
    · intro t₁ _ t₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      split_ifs at hp1 hp2
      · rcases Finset.mem_map.mp hp1 with ⟨v₁, _, rfl⟩
        rcases Finset.mem_map.mp hp2 with ⟨v₂, _, h2⟩
        exact hne (Prod.mk.inj h2).1.symm
      · simp at hp2
      · simp at hp1
      · simp at hp1
  rw [← hcard_P]
  have hmemP : ∀ p ∈ P, w[p.1]? = some true ∧ p.2 ∈ firstFreshAt A χ S₀ U₀ w p.1 := by
    intro p hp
    rcases Finset.mem_biUnion.mp hp with ⟨t, _, hpt⟩
    by_cases hwt : w[t]? = some true
    · simp only [hwt, ↓reduceIte] at hpt
      rcases Finset.mem_map.mp hpt with ⟨v, hv, rfl⟩
      exact ⟨hwt, hv⟩
    · simp only [hwt, ↓reduceIte] at hpt; simp at hpt
  have hwit : ∀ p : P, ∃ x₀ ∈ S₀,
      applyWord A (w.take p.1.1) x₀ = p.1.2 ∧
      ∀ s < p.1.1, w[s]? = some true → applyWord A (w.take s) x₀ ∉ freshAt A χ S₀ U₀ w s := by
    intro p
    exact (Finset.mem_filter.mp (hmemP p.1 p.2).2).2
  choose f hfS hfapp hfno using hwit
  have hinj : Function.Injective f := by
    intro p₁ p₂ heq
    apply Subtype.ext
    have h1 := hmemP p₁.1 p₁.2
    have h2 := hmemP p₂.1 p₂.2
    have hfr1 : p₁.1.2 ∈ freshAt A χ S₀ U₀ w p₁.1.1 := (Finset.mem_filter.mp h1.2).1
    have hfr2 : p₂.1.2 ∈ freshAt A χ S₀ U₀ w p₂.1.1 := (Finset.mem_filter.mp h2.2).1
    rcases lt_trichotomy p₁.1.1 p₂.1.1 with hlt | hteq | hgt
    · exfalso
      have := hfno p₂ p₁.1.1 hlt h1.1
      rw [← heq, hfapp p₁] at this
      exact this hfr1
    · apply Prod.ext hteq
      rw [← hfapp p₁, ← hfapp p₂, heq, hteq]
    · exfalso
      have := hfno p₁ p₂.1.1 hgt h2.1
      rw [heq, hfapp p₂] at this
      exact this hfr2
  have hcard := Fintype.card_le_of_injective (fun p : P => (⟨f p, hfS p⟩ : S₀))
    (fun p₁ p₂ h => hinj (congrArg Subtype.val h))
  simpa using hcard
private lemma sum_freshAt_inter_le {n : ℕ} (A : (Bool → Fin n → Fin n)) (χ : Fin n → Bool)
    (S₀ U₀ W : Finset (Fin n)) (w : List Bool) {τ : ℕ} (hτ : τ ≤ w.length) :
    ∑ t ∈ Finset.range τ,
      (if w[t]? = some true then (freshAt A χ S₀ U₀ w t ∩ W).card else 0) ≤ W.card := by
  classical
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range τ) : Set ℕ) (fun t =>
      if w[t]? = some true then freshAt A χ S₀ U₀ w t ∩ W else ∅) := by
    intro t₁ ht₁ t₂ ht₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    by_cases hw1 : w[t₁]? = some true
    · simp only [hw1, ↓reduceIte] at hv₁
      by_cases hw2 : w[t₂]? = some true
      · simp only [hw2, ↓reduceIte] at hv₂
        have hf1 := (Finset.mem_inter.mp hv₁).1
        have hf2 := (Finset.mem_inter.mp hv₂).1
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hlen1 : t₁ < w.length := lt_of_lt_of_le (Finset.mem_range.mp ht₁) hτ
          have hrev1 : v ∈ detRevAt A χ S₀ U₀ w (t₁ + 1) := by
            rw [mem_detRevAt_succ_iff A χ S₀ U₀ w hlen1 v]
            exact Or.inr ⟨hw1, (Finset.mem_filter.mp hf1).1, (Finset.mem_filter.mp hf1).2.1⟩
          have hrev2 : v ∈ detRevAt A χ S₀ U₀ w t₂ := detRevAt_mono A χ S₀ U₀ w hlt hrev1
          exact (Finset.mem_filter.mp hf2).2.2 hrev2
        · have hlen2 : t₂ < w.length := lt_of_lt_of_le (Finset.mem_range.mp ht₂) hτ
          have hrev2 : v ∈ detRevAt A χ S₀ U₀ w (t₂ + 1) := by
            rw [mem_detRevAt_succ_iff A χ S₀ U₀ w hlen2 v]
            exact Or.inr ⟨hw2, (Finset.mem_filter.mp hf2).1, (Finset.mem_filter.mp hf2).2.1⟩
          have hrev1 : v ∈ detRevAt A χ S₀ U₀ w t₁ := detRevAt_mono A χ S₀ U₀ w hgt hrev2
          exact (Finset.mem_filter.mp hf1).2.2 hrev1
      · simp only [hw2, ↓reduceIte] at hv₂; simp at hv₂
    · simp only [hw1, ↓reduceIte] at hv₁; simp at hv₁
  calc ∑ t ∈ Finset.range τ,
        (if w[t]? = some true then (freshAt A χ S₀ U₀ w t ∩ W).card else 0)
      = ∑ t ∈ Finset.range τ, (if w[t]? = some true then freshAt A χ S₀ U₀ w t ∩ W else ∅).card := by
          refine Finset.sum_congr rfl fun t _ => ?_; split_ifs <;> simp
    _ = ((Finset.range τ).biUnion (fun t =>
          if w[t]? = some true then freshAt A χ S₀ U₀ w t ∩ W else ∅)).card :=
          (Finset.card_biUnion hdisj).symm
    _ ≤ W.card := by
          refine Finset.card_le_card ?_
          intro v hv
          rcases Finset.mem_biUnion.mp hv with ⟨t, _, hvt⟩
          split_ifs at hvt
          · exact (Finset.mem_inter.mp hvt).2
          · simp at hvt
private lemma sum_firstFreshAt_tail_le_abstract {n : ℕ} (A : (Bool → Fin n → Fin n)) (χ : Fin n → Bool)
    (S₀ U₀ T : Finset (Fin n)) (w : List Bool) (t₀ τ : ℕ)
    (hcover : ∀ x₀ ∈ S₀,
      (∀ s < t₀, w[s]? = some true → applyWord A (w.take s) x₀ ∉ freshAt A χ S₀ U₀ w s) →
      applyWord A (w.take t₀) x₀ ∈ T) :
    ∑ t ∈ Finset.Ico t₀ τ,
      (if w[t]? = some true then (firstFreshAt A χ S₀ U₀ w t).card else 0) ≤ T.card := by
  classical
  let P : Finset (ℕ × Fin n) :=
    (Finset.Ico t₀ τ).biUnion (fun t =>
      if w[t]? = some true then
        (firstFreshAt A χ S₀ U₀ w t).map ⟨fun v => (t, v), fun _ _ h => (Prod.mk.inj h).2⟩
      else ∅)
  have hcard_P : P.card =
      ∑ t ∈ Finset.Ico t₀ τ,
        (if w[t]? = some true then (firstFreshAt A χ S₀ U₀ w t).card else 0) := by
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun t _ => ?_; split_ifs <;> simp
    · intro t₁ _ t₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      split_ifs at hp1 hp2
      · rcases Finset.mem_map.mp hp1 with ⟨v₁, _, rfl⟩
        rcases Finset.mem_map.mp hp2 with ⟨v₂, _, h2⟩
        exact hne (Prod.mk.inj h2).1.symm
      · simp at hp2
      · simp at hp1
      · simp at hp1
  have hmemP : ∀ p ∈ P, t₀ ≤ p.1 ∧ w[p.1]? = some true ∧ p.2 ∈ firstFreshAt A χ S₀ U₀ w p.1 := by
    intro p hp
    rcases Finset.mem_biUnion.mp hp with ⟨t, ht, hpt⟩
    by_cases hwt : w[t]? = some true
    · simp only [hwt, ↓reduceIte] at hpt
      rcases Finset.mem_map.mp hpt with ⟨v, hv, rfl⟩
      exact ⟨(Finset.mem_Ico.mp ht).1, hwt, hv⟩
    · simp only [hwt, ↓reduceIte] at hpt; simp at hpt
  have hwit : ∀ p : P, ∃ x₀ ∈ S₀,
      applyWord A (w.take p.1.1) x₀ = p.1.2 ∧
      ∀ s < p.1.1, w[s]? = some true → applyWord A (w.take s) x₀ ∉ freshAt A χ S₀ U₀ w s := by
    intro p
    exact (Finset.mem_filter.mp (hmemP p.1 p.2).2.2).2
  choose x0 hx0S hx0app hx0no using hwit
  let φ : P → Fin n := fun p => applyWord A (w.take t₀) (x0 p)
  have hφ_mem : ∀ p : P, φ p ∈ T := fun p =>
    hcover (x0 p) (hx0S p) (fun s hs => hx0no p s (lt_of_lt_of_le hs (hmemP p.1 p.2).1))
  have hφ_inj : Function.Injective φ := by
    intro p₁ p₂ heq
    apply Subtype.ext
    have h1 := hmemP p₁.1 p₁.2
    have h2 := hmemP p₂.1 p₂.2
    have hsame : ∀ s, t₀ ≤ s → applyWord A (w.take s) (x0 p₁) = applyWord A (w.take s) (x0 p₂) := by
      intro s hs
      dsimp only [φ] at heq
      rw [applyWord_take_split A w hs (x0 p₁), applyWord_take_split A w hs (x0 p₂), heq]
    have hfr1 : p₁.1.2 ∈ freshAt A χ S₀ U₀ w p₁.1.1 := (Finset.mem_filter.mp h1.2.2).1
    have hfr2 : p₂.1.2 ∈ freshAt A χ S₀ U₀ w p₂.1.1 := (Finset.mem_filter.mp h2.2.2).1
    rcases lt_trichotomy p₁.1.1 p₂.1.1 with hlt | hteq | hgt
    · exfalso
      have := hx0no p₂ p₁.1.1 hlt h1.2.1
      rw [← hsame p₁.1.1 h1.1, hx0app p₁] at this
      exact this hfr1
    · apply Prod.ext hteq
      rw [← hx0app p₁, ← hx0app p₂, hteq, hsame p₂.1.1 h2.1]
    · exfalso
      have := hx0no p₁ p₂.1.1 hgt h2.2.1
      rw [hsame p₂.1.1 h2.1, hx0app p₂] at this
      exact this hfr2
  rw [← hcard_P]
  have hcard := Fintype.card_le_of_injective (fun p : P => (⟨φ p, hφ_mem p⟩ : T))
    (fun p₁ p₂ h => hφ_inj (congrArg Subtype.val h))
  simpa using hcard
set_option maxRecDepth 4096 in
private lemma tildeY_eq_on_pad_rev {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (Y Y_res : (freshDomain D) → Fin n)
    (mb : MacroBlockAux n δ₀ (m.1 + 1)) (v : (freshDomain D))
    (hv : v.1 ∈ detRevAt (patchDFA D.val.1 (freshDomain D) Y) D.val.2.1 D.val.2.2.1 D.val.2.2.2 (localWord D Y mb) (L_macro n)) :
    Y v = tildeY D Y Y_res mb v := by
  obtain ⟨Lm, hLm⟩ : ∃ x : ℕ, x = L_macro n := ⟨_, rfl⟩
  rw [← hLm] at hv
  have hL_le : Lm ≤ batchLen n δ₀ (m.1 + 1) := by rw [hLm]; unfold batchLen; omega
  have hUeq : (localRun D Y mb Lm).2.1 =
      detRevAt (patchDFA D.val.1 (freshDomain D) Y) D.val.2.1 D.val.2.2.1 D.val.2.2.2 (localWord D Y mb) Lm :=
    (localRun_eq_detRun_localWord D Y mb Lm hL_le).2
  have hnotWin : v.1 ∉ localWinners D Y mb := by
    intro hwin
    have h1 := ((localWinners_spec D Y mb).2 v.1 hwin).2.1
    rw [← hLm, hUeq] at h1
    exact h1 hv
  simp [tildeY, hnotWin]
set_option maxRecDepth 4096 in
private lemma sum_firstFreshAt_tail_le_of_monotoneLagFree
    (local_vs_tilde_diff : resamplingDifference) {n : ℕ} [NeZero n] {δ₀ : ℝ}
    (hadm : Phase2Admissible n δ₀) {m : Fin (M_epochs n)} (D : MacroGoodData n δ₀ m)
    (Z : Finset (Fin n)) (Y Y_res : (freshDomain D) → Fin n) (mb : MacroBlockAux n δ₀ (m.1 + 1))
    {τ : ℕ} (hτ_le : τ ≤ batchLen n δ₀ (m.1 + 1))
    (hmon : monotoneLagFree (tEarly n) (localWord D Y mb)) :
    ∑ t ∈ Finset.Ico (tPad n) τ,
      (if (localWord D Y mb)[t]? = some true then
        (firstFreshAt (patchDFA D.val.1 (freshDomain D) Y) D.val.2.1 D.val.2.2.1 D.val.2.2.2 (localWord D Y mb) t).card
      else 0) ≤
      (HqSet (patchDFA D.val.1 (freshDomain D) (tildeY D Y Y_res mb)) D.val.2.1 D.val.2.2.1 D.val.2.2.2 Z
        (localWord D Y mb) (tPad n)).card +
      (rareHopEndStates (patchDFA D.val.1 (freshDomain D) (tildeY D Y Y_res mb)) D.val.2.1 D.val.2.2.1 D.val.2.2.2
        (localWord D Y mb) (tPad n)).card +
      (surv1Set D Z mb).card +
      (surv2Set D Z Y mb).card := by
  classical
  have _ := hτ_le
  obtain ⟨tp, htp⟩ : ∃ x : ℕ, x = tPad n := ⟨_, rfl⟩
  rw [← htp]
  have hY_pad := tildeY_eq_on_pad_rev D Y Y_res mb
  have hcongr_pad := detRun_congr_of_take_eq D Y (tildeY D Y Y_res mb)
    (localWord D Y mb) (localWord D Y mb) (L_macro n) rfl hY_pad
  have hfr_pad := freshAt_adapted D (L_macro n) Y (tildeY D Y Y_res mb)
    (localWord D Y mb) (localWord D Y mb) rfl hY_pad
  have htPad_le_Lm : tp ≤ L_macro n := by rw [htp]; unfold L_macro; omega
  have htPad_le_w : tp ≤ (localWord D Y mb).length := by
    rw [localWord_length, htp]; unfold batchLen L_macro; omega
  have hdiff_late :
      detStateAt (patchDFA D.val.1 (freshDomain D) Y) D.val.2.1 D.val.2.2.1 D.val.2.2.2 (localWord D Y mb) (tLate n) =
      detStateAt (patchDFA D.val.1 (freshDomain D) (tildeY D Y Y_res mb)) D.val.2.1 D.val.2.2.1 D.val.2.2.2
        (localWord D Y mb) (tLate n) :=
    ((local_vs_tilde_diff hadm D Y Y_res mb).1 (tLate n) (by unfold L_macro tPad tLate; omega)).1
  let A_t := patchDFA D.val.1 (freshDomain D) (tildeY D Y Y_res mb)
  let w := localWord D Y mb
  let T : Finset (Fin n) :=
    HqSet A_t D.val.2.1 D.val.2.2.1 D.val.2.2.2 Z w tp ∪
    rareHopEndStates A_t D.val.2.1 D.val.2.2.1 D.val.2.2.2 w tp ∪
    (surv1Set D Z mb).image (applyWord A_t (w.take tp)) ∪
    (surv2Set D Z Y mb).image (applyWord A_t ((w.drop (tLate n)).take (tp - tLate n)))
  have hstep1 : ∑ t ∈ Finset.Ico tp τ,
      (if w[t]? = some true then
        (firstFreshAt (patchDFA D.val.1 (freshDomain D) Y) D.val.2.1 D.val.2.2.1 D.val.2.2.2 w t).card
      else 0) ≤ T.card := by
    refine sum_firstFreshAt_tail_le_abstract (patchDFA D.val.1 (freshDomain D) Y) D.val.2.1 D.val.2.2.1 D.val.2.2.2 T w
      tp τ fun x₀ hx₀ hno => ?_
    rw [(hcongr_pad tp htPad_le_Lm).2 x₀ hx₀]
    have hcov := trajectory_cover_of_monotoneLagFree D Z Y (tildeY D Y Y_res mb) mb w tp
      (le_of_eq htp.symm) htPad_le_w (fun k hk => localWord_take_pad D Y mb hk) hmon hdiff_late x₀ hx₀
    dsimp only at hcov
    dsimp only [T, A_t]
    rcases hcov with h1 | h2 | h3 | h4 | h5
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ h1))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ h2))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ h3)
    · exact Finset.mem_union_right _ h4
    · exfalso
      rcases h5 with ⟨s, hs, hws, hfr_t, _⟩
      have hs_le : s ≤ L_macro n := le_trans (le_of_lt hs) htPad_le_Lm
      rw [← (hcongr_pad s hs_le).2 x₀ hx₀, ← hfr_pad s hs_le] at hfr_t
      exact hno s hs hws hfr_t
  have hT_le : T.card ≤
      (HqSet A_t D.val.2.1 D.val.2.2.1 D.val.2.2.2 Z w tp).card +
      (rareHopEndStates A_t D.val.2.1 D.val.2.2.1 D.val.2.2.2 w tp).card +
      (surv1Set D Z mb).card +
      (surv2Set D Z Y mb).card := by
    have h1 := Finset.card_union_le
      (HqSet A_t D.val.2.1 D.val.2.2.1 D.val.2.2.2 Z w tp ∪
        rareHopEndStates A_t D.val.2.1 D.val.2.2.1 D.val.2.2.2 w tp ∪
        (surv1Set D Z mb).image (applyWord A_t (w.take tp)))
      ((surv2Set D Z Y mb).image (applyWord A_t ((w.drop (tLate n)).take (tp - tLate n))))
    have h2 := Finset.card_union_le
      (HqSet A_t D.val.2.1 D.val.2.2.1 D.val.2.2.2 Z w tp ∪
        rareHopEndStates A_t D.val.2.1 D.val.2.2.1 D.val.2.2.2 w tp)
      ((surv1Set D Z mb).image (applyWord A_t (w.take tp)))
    have h3 := Finset.card_union_le
      (HqSet A_t D.val.2.1 D.val.2.2.1 D.val.2.2.2 Z w tp)
      (rareHopEndStates A_t D.val.2.1 D.val.2.2.1 D.val.2.2.2 w tp)
    have h4 : ((surv1Set D Z mb).image (applyWord A_t (w.take tp))).card ≤ (surv1Set D Z mb).card :=
      Finset.card_image_le
    have h5 : ((surv2Set D Z Y mb).image (applyWord A_t ((w.drop (tLate n)).take (tp - tLate n)))).card ≤
        (surv2Set D Z Y mb).card :=
      Finset.card_image_le
    dsimp only [T]
    omega
  exact le_trans hstep1 hT_le
private lemma n_zpow_neg12_le {n : ℕ} (hn : N0 ≤ n) :
    (n : ℝ) ^ (-(12 : ℤ)) ≤ (1 / 100000 : ℝ) := by
  have hn_ge : (100 : ℝ) ≤ (n : ℝ) := by
    have h1 : 100 ≤ N0 := by
      have h7 : 100 ≤ 2 ^ 7 := by decide
      have h2 : 1 ≤ 2 := by decide
      have h7500 : 7 ≤ 500 := by decide
      exact le_trans h7 (Nat.pow_le_pow_right h2 h7500)
    exact_mod_cast le_trans h1 hn
  rw [show (-(12 : ℤ)) = -((12 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast]
  have hpow : (100000 : ℝ) ≤ (n : ℝ) ^ 12 := by
    calc (100000 : ℝ) ≤ (100 : ℝ) ^ 12 := by norm_num
      _ ≤ (n : ℝ) ^ 12 := by gcongr
  rw [inv_eq_one_div]
  exact one_div_le_one_div_of_le (by norm_num) hpow
private lemma prob_not_monotoneLagFree_le
    (localWord_law : outputLaw) {n : ℕ} [NeZero n] {δ₀ : ℝ}
    (hadm : Phase2Admissible n δ₀) {m : Fin (M_epochs n)} (D : MacroGoodData n δ₀ m) :
    mass (localExtProb D) (fun z => ¬ monotoneLagFree (tEarly n) (localWord D z.1.1 z.1.2)) ≤
      (n : ℝ) ^ (-(12 : ℤ)) := by
  classical
  have hlift : mass (localExtProb D) (fun z => ¬ monotoneLagFree (tEarly n) (localWord D z.1.1 z.1.2)) =
      mass (localProb D) (fun z => ¬ monotoneLagFree (tEarly n) (List.ofFn (localWordFn D z.1 z.2))) := by
    unfold localExtProb
    simp_rw [FinProb.prob_eq_expect_indicator]
    have h := FinProb.expect_prod_eq_mul (localProb D)
      (productLaw (fun _ : (freshDomain D) => unif (Ω := Fin n)))
      (fun z => if ¬ monotoneLagFree (tEarly n) (localWord D z.1 z.2) then (1 : ℝ) else 0)
      (fun _ => 1)
    simp only [FinProb.expect_const, mul_one] at h
    trans mean (localProb D) (fun z =>
      if ¬ monotoneLagFree (tEarly n) (localWord D z.1 z.2) then (1 : ℝ) else 0)
    · rw [← h]
      refine Finset.sum_congr rfl fun z _ => congrArg ((localExtProb D).val z * ·) ?_
      dsimp only; split_ifs <;> rfl
    · refine Finset.sum_congr rfl fun z _ => congrArg ((localProb D).val z * ·) ?_
      dsimp only
      simp only [list_ofFn_localWordFn]
  rw [hlift, localWord_law hadm D (fun w => ¬ monotoneLagFree (tEarly n) (List.ofFn w))]
  have hL : 8 * tEarly n ≤ batchLen n δ₀ (m.1 + 1) := by
    unfold batchLen L_macro tPad; omega
  exact lemma6_3_monotone_lag n (batchLen n δ₀ (m.1 + 1)) hadm.1 hL
private lemma expect_sum_firstFreshAt_tail_le
    (localWord_law : outputLaw)
    (local_vs_tilde_diff : resamplingDifference)
    (step1_goodTildeBlock_prob_le : resampledFailure) {n : ℕ} [NeZero n] {δ₀ : ℝ}
    (hadm : Phase2Admissible n δ₀) {m : Fin (M_epochs n)} (D : MacroGoodData n δ₀ m)
    {τ : ℕ} (hτ_le : τ ≤ batchLen n δ₀ (m.1 + 1)) :
    mean (localProb D) (fun z =>
      (∑ t ∈ Finset.Ico (tPad n) τ,
        if (localWord D z.1 z.2)[t]? = some true then
          ((firstFreshAt (patchDFA D.val.1 (freshDomain D) z.1) D.val.2.1 D.val.2.2.1 D.val.2.2.2
            (localWord D z.1 z.2) t).card : ℝ)
        else 0)) ≤
      (335 / 10000 : ℝ) * sEpoch n δ₀ (m.1 + 1) := by
  classical
  obtain ⟨Z, hZcard, hZrow⟩ := D.property.2.2.2.2.1
  set L := batchLen n δ₀ (m.1 + 1)
  set sm := sEpoch n δ₀ (m.1 + 1)
  have hsm_nn : 0 ≤ sm := by unfold sm sEpoch; have := hadm.2.1; positivity
  let f : (((freshDomain D) → Fin n) × MacroBlockAux n δ₀ (m.1 + 1)) → ℝ := fun z =>
    ∑ t ∈ Finset.Ico (tPad n) τ,
      if (localWord D z.1 z.2)[t]? = some true then
        ((firstFreshAt (patchDFA D.val.1 (freshDomain D) z.1) D.val.2.1 D.val.2.2.1 D.val.2.2.2
          (localWord D z.1 z.2) t).card : ℝ)
      else 0
  let G1 : ((((freshDomain D) → Fin n) × MacroBlockAux n δ₀ (m.1 + 1)) × ((freshDomain D) → Fin n)) → Prop :=
    fun z => goodTildeBlock D (localWordFn D z.1.1 z.1.2) (tildeY D z.1.1 z.2 z.1.2)
  let G2 : ((((freshDomain D) → Fin n) × MacroBlockAux n δ₀ (m.1 + 1)) × ((freshDomain D) → Fin n)) → Prop :=
    fun z => monotoneLagFree (tEarly n) (localWord D z.1.1 z.1.2)
  have hlift : ∀ g : (((freshDomain D) → Fin n) × MacroBlockAux n δ₀ (m.1 + 1)) → ℝ,
      mean (localProb D) g = mean (localExtProb D) (fun z => g z.1) := by
    intro g
    unfold localExtProb
    have h := FinProb.expect_prod_eq_mul (localProb D)
      (productLaw (fun _ : (freshDomain D) => unif (Ω := Fin n))) g (fun _ => 1)
    simpa [FinProb.expect_const] using h.symm
  have hHq_le : ((tPad n + 1 : ℕ) : ℝ) * (Z.card : ℝ) ≤ (1 / 1000 : ℝ) * sm := by
    have h1 : 1000 * ((L_max n : ℝ) + 1) * (K_Z n : ℝ) ≤ sEpoch n δ₀ (M_epochs n) :=
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hadm.2.2.2.2.2
    have h2 : sEpoch n δ₀ (M_epochs n) ≤ sm :=
      sEpoch_antitone n (le_of_lt hadm.2.1) (Nat.succ_le_of_lt m.isLt)
    have htPad_Lmax : tPad n ≤ L_max n := by
      have hL_le := le_trans (batchLen_le_L_max_sub_one hadm (Nat.succ_le_of_lt m.isLt)) (Nat.sub_le _ _)
      unfold batchLen L_macro at hL_le; omega
    have h3 : ((tPad n + 1 : ℕ) : ℝ) * (Z.card : ℝ) ≤ ((L_max n : ℝ) + 1) * (K_Z n : ℝ) := by
      push_cast
      gcongr
    linarith
  have hpt : ∀ z, f z.1 ≤
      (2 / 1000 : ℝ) * sm +
      ((surv1Set D Z z.1.2).card : ℝ) +
      ((surv2Set D Z z.1.1 z.1.2).card : ℝ) +
      (2 * sm) * (if ¬ G1 z then (1 : ℝ) else 0) +
      (2 * sm) * (if ¬ G2 z then (1 : ℝ) else 0) := by
    intro z
    have hs1_nn : (0 : ℝ) ≤ ((surv1Set D Z z.1.2).card : ℝ) := Nat.cast_nonneg _
    have hs2_nn : (0 : ℝ) ≤ ((surv2Set D Z z.1.1 z.1.2).card : ℝ) := Nat.cast_nonneg _
    by_cases hG1 : G1 z
    · by_cases hG2 : G2 z
      · simp only [hG1, hG2, not_true_eq_false, ↓reduceIte, mul_zero, add_zero]
        have hcov := (sum_firstFreshAt_tail_le_of_monotoneLagFree local_vs_tilde_diff) hadm D Z z.1.1 z.2 z.1.2 hτ_le hG2
        have hf_cast : f z.1 = ((∑ t ∈ Finset.Ico (tPad n) τ,
            if (localWord D z.1.1 z.1.2)[t]? = some true then
              (firstFreshAt (patchDFA D.val.1 (freshDomain D) z.1.1) D.val.2.1 D.val.2.2.1 D.val.2.2.2
                (localWord D z.1.1 z.1.2) t).card
            else 0 : ℕ) : ℝ) := by
          dsimp only [f]
          rw [Nat.cast_sum]
          refine Finset.sum_congr rfl fun t _ => ?_; split_ifs <;> simp
        have hcovR : f z.1 ≤
            ((HqSet (patchDFA D.val.1 (freshDomain D) (tildeY D z.1.1 z.2 z.1.2)) D.val.2.1 D.val.2.2.1 D.val.2.2.2 Z
              (localWord D z.1.1 z.1.2) (tPad n)).card : ℝ) +
            ((rareHopEndStates (patchDFA D.val.1 (freshDomain D) (tildeY D z.1.1 z.2 z.1.2)) D.val.2.1 D.val.2.2.1 D.val.2.2.2
              (localWord D z.1.1 z.1.2) (tPad n)).card : ℝ) +
            ((surv1Set D Z z.1.2).card : ℝ) +
            ((surv2Set D Z z.1.1 z.1.2).card : ℝ) := by
          rw [hf_cast]; exact_mod_cast hcov
        have hHq : ((HqSet (patchDFA D.val.1 (freshDomain D) (tildeY D z.1.1 z.2 z.1.2)) D.val.2.1 D.val.2.2.1 D.val.2.2.2 Z
            (localWord D z.1.1 z.1.2) (tPad n)).card : ℝ) ≤ (1 / 1000 : ℝ) * sm := by
          have h0 := HqSet_card_le (patchDFA D.val.1 (freshDomain D) (tildeY D z.1.1 z.2 z.1.2))
            D.val.2.1 D.val.2.2.1 D.val.2.2.2 Z (localWord D z.1.1 z.1.2) (tPad n)
          exact le_trans (by exact_mod_cast h0) hHq_le
        have hrare : ((rareHopEndStates (patchDFA D.val.1 (freshDomain D) (tildeY D z.1.1 z.2 z.1.2)) D.val.2.1 D.val.2.2.1 D.val.2.2.2
            (localWord D z.1.1 z.1.2) (tPad n)).card : ℝ) ≤ (1 / 1000 : ℝ) * sm := by
          have htPad_le_L : tPad n ≤ L := by unfold L batchLen L_macro; omega
          have h0 := hG1.2.1 (tPad n) htPad_le_L
          rwa [list_ofFn_localWordFn] at h0
        linarith
      · have hle : f z.1 ≤ (D.val.2.2.1.card : ℝ) := by
          have h0 := sum_firstFreshAt_le_S0 (patchDFA D.val.1 (freshDomain D) z.1.1) D.val.2.1 D.val.2.2.1 D.val.2.2.2
            (localWord D z.1.1 z.1.2) (Finset.Ico (tPad n) τ)
          have hf_cast : f z.1 = ((∑ t ∈ Finset.Ico (tPad n) τ,
              if (localWord D z.1.1 z.1.2)[t]? = some true then
                (firstFreshAt (patchDFA D.val.1 (freshDomain D) z.1.1) D.val.2.1 D.val.2.2.1 D.val.2.2.2
                  (localWord D z.1.1 z.1.2) t).card
              else 0 : ℕ) : ℝ) := by
            dsimp only [f]; rw [Nat.cast_sum]
            refine Finset.sum_congr rfl fun t _ => ?_; split_ifs <;> simp
          rw [hf_cast]; exact_mod_cast h0
        simp only [hG1, hG2, not_true_eq_false, not_false_eq_true, ↓reduceIte, mul_zero, mul_one, add_zero]
        linarith [D.property.2.2.2.2.2.2.2.2.1]
    · have hle : f z.1 ≤ (D.val.2.2.1.card : ℝ) := by
        have h0 := sum_firstFreshAt_le_S0 (patchDFA D.val.1 (freshDomain D) z.1.1) D.val.2.1 D.val.2.2.1 D.val.2.2.2
          (localWord D z.1.1 z.1.2) (Finset.Ico (tPad n) τ)
        have hf_cast : f z.1 = ((∑ t ∈ Finset.Ico (tPad n) τ,
            if (localWord D z.1.1 z.1.2)[t]? = some true then
              (firstFreshAt (patchDFA D.val.1 (freshDomain D) z.1.1) D.val.2.1 D.val.2.2.1 D.val.2.2.2
                (localWord D z.1.1 z.1.2) t).card
            else 0 : ℕ) : ℝ) := by
          dsimp only [f]; rw [Nat.cast_sum]
          refine Finset.sum_congr rfl fun t _ => ?_; split_ifs <;> simp
        rw [hf_cast]; exact_mod_cast h0
      have hG2_nn : 0 ≤ (2 * sm) * (if ¬ G2 z then (1 : ℝ) else 0) := by split_ifs <;> positivity
      simp only [hG1, not_false_eq_true, ↓reduceIte, mul_one]
      linarith [D.property.2.2.2.2.2.2.2.2.1]
  have hs1 := expect_surv1_le D Z hZrow
  have hs2 := expect_surv2_le D Z hZrow
  have hp1 := step1_goodTildeBlock_prob_le hadm D
  have hp2 := le_trans ((prob_not_monotoneLagFree_le localWord_law) hadm D) (n_zpow_neg12_le hadm.1)
  have hRHS := (localExtProb D).expect_mono hpt
  rw [hlift f]
  have hexp : mean (localExtProb D) (fun z =>
        (2 / 1000 : ℝ) * sm +
        ((surv1Set D Z z.1.2).card : ℝ) +
        ((surv2Set D Z z.1.1 z.1.2).card : ℝ) +
        (2 * sm) * (if ¬ G1 z then (1 : ℝ) else 0) +
        (2 * sm) * (if ¬ G2 z then (1 : ℝ) else 0)) =
      (2 / 1000 : ℝ) * sm +
      mean (localProb D) (fun z => ((surv1Set D Z z.2).card : ℝ)) +
      mean (localProb D) (fun z => ((surv2Set D Z z.1 z.2).card : ℝ)) +
      (2 * sm) * mass (localExtProb D) (fun z => ¬ G1 z) +
      (2 * sm) * mass (localExtProb D) (fun z => ¬ G2 z) := by
    simp only [FinProb.expect_add, FinProb.expect_const, FinProb.expect_const_mul,
      FinProb.prob_eq_expect_indicator]
    rw [← hlift (fun z => ((surv1Set D Z z.2).card : ℝ)),
        ← hlift (fun z => ((surv2Set D Z z.1 z.2).card : ℝ))]
    refine congrArg₂ (· + ·)
      (congrArg₂ (· + ·) rfl (congrArg _ (Finset.sum_congr rfl fun z _ => congrArg _ (by dsimp only; split_ifs <;> rfl))))
      (congrArg _ (Finset.sum_congr rfl fun z _ => congrArg _ (by dsimp only; split_ifs <;> rfl)))
  rw [hexp] at hRHS
  have hcomb :
      (2 / 1000 : ℝ) * sm +
      mean (localProb D) (fun z => ((surv1Set D Z z.2).card : ℝ)) +
      mean (localProb D) (fun z => ((surv2Set D Z z.1 z.2).card : ℝ)) +
      (2 * sm) * mass (localExtProb D) (fun z => ¬ G1 z) +
      (2 * sm) * mass (localExtProb D) (fun z => ¬ G2 z) ≤
      (2 / 1000 : ℝ) * sm +
      2 * (58 / 10000 : ℝ) * sm +
      2 * (58 / 10000 : ℝ) * sm +
      (2 * sm) * (4 / 1000 : ℝ) +
      (2 * sm) * (1 / 100000 : ℝ) := by
    gcongr
  linarith
private lemma expect_freshBirthBlue_inter_Uold_le
    (localWord_law : outputLaw)
    (local_vs_tilde_diff : resamplingDifference)
    (step1_Ffresh_rem_expect_le : freshRemainder)
    (step1_goodTildeBlock_prob_le : resampledFailure)
    (birth_subprob_domination_hit : hitBound)
    (birth_subprob_domination_nonHit_uncond : missBound)
    (birth_subprob_domination_nonHit_cond : conditionalMissBound)
    (lemma5_1_telescoping : telescopingEstimate) {n : ℕ} [NeZero n] {δ₀ : ℝ}
    (hadm : Phase2Admissible n δ₀) {m : Fin (M_epochs n)} (D : MacroGoodData n δ₀ m)
    {τ : ℕ} (hτ_ge : L_macro n ≤ τ) (hτ_le : τ ≤ batchLen n δ₀ (m.1 + 1)) :
    mean (localProb D) (fun z =>
      open Classical in
      (((freshBirthBlue (patchDFA D.val.1 (freshDomain D) z.1) D.val.2.1 D.val.2.2.1 D.val.2.2.2
        (localWord D z.1 z.2) τ).filter (fun v => v ∈ D.val.2.2.2)).card : ℝ)) ≤
      (144 / 10000 : ℝ) * sEpoch n δ₀ (m.1 + 1) := by
  classical
  set em := m.1 + 1
  set dm := dEpoch n δ₀ em
  set L := batchLen n δ₀ em
  set sm := sEpoch n δ₀ em
  have hsm_nn : 0 ≤ sm := by unfold sm sEpoch; have := hadm.2.1; positivity
  have hL_le_Lmax : L ≤ L_max n :=
    le_trans (batchLen_le_L_max_sub_one hadm (Nat.succ_le_of_lt m.isLt)) (Nat.sub_le _ _)
  have hτ_le_Lmax : τ ≤ L_max n := le_trans hτ_le hL_le_Lmax
  let exclAt : ((freshDomain D) → Fin n) → MacroBlockAux n δ₀ em → ℕ → Finset (Fin n) :=
    fun Y mb t =>
      if L_macro n ≤ t ∧ (t - L_macro n) % (1 + dm) = 0 then localWinners D Y mb else ∅
  let hitTerm : (((freshDomain D) → Fin n) × MacroBlockAux n δ₀ em) → ℕ → ℝ := fun z t =>
    if isHitStepAt D z.1 z.2 t ∧ (localWord D z.1 z.2)[t]? = some true then
      (((freshAt (patchDFA D.val.1 (freshDomain D) z.1) D.val.2.1 D.val.2.2.1 D.val.2.2.2 (localWord D z.1 z.2) t).filter (fun v =>
        hitUoldEvent D (patchDFA D.val.1 (freshDomain D) z.1 true v)
          (((localWord D z.1 z.2).drop (t + 1)).take (τ - (t + 1))))).card : ℝ)
    else 0
  let nonHitTerm : ((Bool → Fin n → Fin n) → List Bool → ℕ → Finset (Fin n)) →
      (((freshDomain D) → Fin n) × MacroBlockAux n δ₀ em) → ℕ → ℝ := fun F_sub z t =>
    if ¬ isHitStepAt D z.1 z.2 t ∧ (localWord D z.1 z.2)[t]? = some true then
      ((((F_sub (patchDFA D.val.1 (freshDomain D) z.1) (localWord D z.1 z.2) t) \ exclAt z.1 z.2 t).filter (fun v =>
        hitUoldEvent D (patchDFA D.val.1 (freshDomain D) z.1 true v)
          (((localWord D z.1 z.2).drop (t + 1)).take (τ - (t + 1))))).card : ℝ)
    else 0
  let F_first : (Bool → Fin n → Fin n) → List Bool → ℕ → Finset (Fin n) := fun A w t =>
    firstFreshAt A D.val.2.1 D.val.2.2.1 D.val.2.2.2 w t
  let F_uold : (Bool → Fin n → Fin n) → List Bool → ℕ → Finset (Fin n) := fun A w t =>
    freshAt A D.val.2.1 D.val.2.2.1 D.val.2.2.2 w t ∩ freshBirthUold A D.val.2.1 D.val.2.2.1 D.val.2.2.2 w t
  let F_rem : (Bool → Fin n → Fin n) → List Bool → ℕ → Finset (Fin n) := fun A w t =>
    freshRemAt A D.val.2.1 D.val.2.2.1 D.val.2.2.2 w t
  have hpt : ∀ z : ((freshDomain D) → Fin n) × MacroBlockAux n δ₀ em,
      (((freshBirthBlue (patchDFA D.val.1 (freshDomain D) z.1) D.val.2.1 D.val.2.2.1 D.val.2.2.2
        (localWord D z.1 z.2) τ).filter (fun v => v ∈ D.val.2.2.2)).card : ℝ) ≤
      (∑ t ∈ Finset.range τ, hitTerm z t) +
      (2 * (B_macro n : ℝ)) +
      (∑ t ∈ Finset.range τ, nonHitTerm F_uold z t) +
      (∑ t ∈ Finset.range τ, nonHitTerm F_rem z t) +
      (∑ t ∈ Finset.range τ, nonHitTerm F_first z t) := by
    intro z
    set A := patchDFA D.val.1 (freshDomain D) z.1
    set w := localWord D z.1 z.2
    have hcongr := patchDFA_agrees_on_BU D z.1
    have hcover : (freshBirthBlue A D.val.2.1 D.val.2.2.1 D.val.2.2.2 w τ).filter (fun v => v ∈ D.val.2.2.2) ⊆
        (Finset.range τ).biUnion (fun t =>
          if w[t]? = some true then
            let w_suf := (w.drop (t + 1)).take (τ - (t + 1))
            ((freshAt A D.val.2.1 D.val.2.2.1 D.val.2.2.2 w t).filter (fun v =>
              hitUoldEvent D (A true v) w_suf)).image (fun v => applyWord A w_suf (A true v))
          else ∅) := by
      intro u hu
      rcases Finset.mem_filter.mp hu with ⟨hfb, huU⟩
      rcases (Finset.mem_filter.mp hfb).2 with ⟨t, ht, hwt, v, hv, hsurv, happ⟩
      refine Finset.mem_biUnion.mpr ⟨t, Finset.mem_range.mpr ht, ?_⟩
      simp only [hwt, ↓reduceIte]
      have hbl := survivesInBlue_congr hcongr.1 (fun x hx => hcongr.2 x (Or.inl hx))
        ((w.drop (t + 1)).take (τ - (t + 1))) (A true v)
      have hhit : hitUoldEvent D (A true v) ((w.drop (t + 1)).take (τ - (t + 1))) := by
        refine ⟨hbl.1.mp hsurv, ?_⟩
        rw [← hbl.2 hsurv, happ]
        exact huU
      exact Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨hv, hhit⟩, happ⟩
    have hcard1 : ((freshBirthBlue A D.val.2.1 D.val.2.2.1 D.val.2.2.2 w τ).filter (fun v => v ∈ D.val.2.2.2)).card ≤
        ∑ t ∈ Finset.range τ,
          if w[t]? = some true then
            ((freshAt A D.val.2.1 D.val.2.2.1 D.val.2.2.2 w t).filter (fun v =>
              hitUoldEvent D (A true v) ((w.drop (t + 1)).take (τ - (t + 1))))).card
          else 0 := by
      calc ((freshBirthBlue A D.val.2.1 D.val.2.2.1 D.val.2.2.2 w τ).filter (fun v => v ∈ D.val.2.2.2)).card
          ≤ _ := Finset.card_le_card hcover
        _ ≤ ∑ t ∈ Finset.range τ, _ := Finset.card_biUnion_le
        _ ≤ _ := by
            refine Finset.sum_le_sum fun t _ => ?_
            split_ifs
            · exact Finset.card_image_le
            · simp
    have hsplit_t : ∀ t ∈ Finset.range τ,
        (if w[t]? = some true then
          (((freshAt A D.val.2.1 D.val.2.2.1 D.val.2.2.2 w t).filter (fun v =>
            hitUoldEvent D (A true v) ((w.drop (t + 1)).take (τ - (t + 1))))).card : ℝ)
        else 0) ≤
        hitTerm z t +
        (if w[t]? = some true then ((freshAt A D.val.2.1 D.val.2.2.1 D.val.2.2.2 w t ∩ localWinners D z.1 z.2).card : ℝ) else 0) +
        nonHitTerm F_uold z t + nonHitTerm F_rem z t + nonHitTerm F_first z t := by
      intro t _
      dsimp only [hitTerm, nonHitTerm]
      change (if w[t]? = some true then _ else 0) ≤
        (if isHitStepAt D z.1 z.2 t ∧ w[t]? = some true then
          (((freshAt A D.val.2.1 D.val.2.2.1 D.val.2.2.2 w t).filter (fun v =>
            hitUoldEvent D (A true v) ((w.drop (t + 1)).take (τ - (t + 1))))).card : ℝ) else 0) +
        (if w[t]? = some true then ((freshAt A D.val.2.1 D.val.2.2.1 D.val.2.2.2 w t ∩ localWinners D z.1 z.2).card : ℝ) else 0) +
        (if ¬ isHitStepAt D z.1 z.2 t ∧ w[t]? = some true then
          ((((F_uold A w t) \ exclAt z.1 z.2 t).filter (fun v =>
            hitUoldEvent D (A true v) ((w.drop (t + 1)).take (τ - (t + 1))))).card : ℝ) else 0) +
        (if ¬ isHitStepAt D z.1 z.2 t ∧ w[t]? = some true then
          ((((F_rem A w t) \ exclAt z.1 z.2 t).filter (fun v =>
            hitUoldEvent D (A true v) ((w.drop (t + 1)).take (τ - (t + 1))))).card : ℝ) else 0) +
        (if ¬ isHitStepAt D z.1 z.2 t ∧ w[t]? = some true then
          ((((F_first A w t) \ exclAt z.1 z.2 t).filter (fun v =>
            hitUoldEvent D (A true v) ((w.drop (t + 1)).take (τ - (t + 1))))).card : ℝ) else 0)
      by_cases hwt : w[t]? = some true
      · by_cases hhit : isHitStepAt D z.1 z.2 t
        · have hnn1 : 0 ≤ ((freshAt A D.val.2.1 D.val.2.2.1 D.val.2.2.2 w t ∩ localWinners D z.1 z.2).card : ℝ) := Nat.cast_nonneg _
          simp only [hwt, hhit, not_true_eq_false, false_and, and_self, ↓reduceIte, add_zero]
          linarith only [hnn1]
        · simp only [hwt, hhit, not_false_eq_true, false_and, true_and, ↓reduceIte, zero_add]
          set w_suf := (w.drop (t + 1)).take (τ - (t + 1))
          set P_ev : Fin n → Prop := fun v => hitUoldEvent D (A true v) w_suf
          have hsub : (freshAt A D.val.2.1 D.val.2.2.1 D.val.2.2.2 w t).filter P_ev ⊆
              (freshAt A D.val.2.1 D.val.2.2.1 D.val.2.2.2 w t ∩ localWinners D z.1 z.2) ∪
              ((F_uold A w t \ exclAt z.1 z.2 t).filter P_ev) ∪
              ((F_rem A w t \ exclAt z.1 z.2 t).filter P_ev) ∪
              ((F_first A w t \ exclAt z.1 z.2 t).filter P_ev) := by
            intro v hv
            rcases Finset.mem_filter.mp hv with ⟨hfr, hP⟩
            by_cases hex : v ∈ exclAt z.1 z.2 t
            · have hwin : v ∈ localWinners D z.1 z.2 := by
                dsimp only [exclAt] at hex; split_ifs at hex; exact hex; simp at hex
              exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
                (Finset.mem_inter.mpr ⟨hfr, hwin⟩)))
            · by_cases h1 : v ∈ firstFreshAt A D.val.2.1 D.val.2.2.1 D.val.2.2.2 w t
              · exact Finset.mem_union_right _
                  (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨h1, hex⟩, hP⟩)
              · by_cases h2 : v ∈ freshBirthUold A D.val.2.1 D.val.2.2.1 D.val.2.2.2 w t
                · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
                    (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨hfr, h2⟩, hex⟩, hP⟩)))
                · have h3 : v ∈ freshRemAt A D.val.2.1 D.val.2.2.1 D.val.2.2.2 w t :=
                    Finset.mem_sdiff.mpr ⟨hfr, by simp [h1, h2]⟩
                  exact Finset.mem_union_left _ (Finset.mem_union_right _
                    (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨h3, hex⟩, hP⟩))
          have hcard_le : ((freshAt A D.val.2.1 D.val.2.2.1 D.val.2.2.2 w t).filter P_ev).card ≤
              (freshAt A D.val.2.1 D.val.2.2.1 D.val.2.2.2 w t ∩ localWinners D z.1 z.2).card +
              ((F_uold A w t \ exclAt z.1 z.2 t).filter P_ev).card +
              ((F_rem A w t \ exclAt z.1 z.2 t).filter P_ev).card +
              ((F_first A w t \ exclAt z.1 z.2 t).filter P_ev).card := by
            calc ((freshAt A D.val.2.1 D.val.2.2.1 D.val.2.2.2 w t).filter P_ev).card
                ≤ _ := Finset.card_le_card hsub
              _ ≤ _ := by
                  have c1 := Finset.card_union_le
                    ((freshAt A D.val.2.1 D.val.2.2.1 D.val.2.2.2 w t ∩ localWinners D z.1 z.2) ∪
                      ((F_uold A w t \ exclAt z.1 z.2 t).filter P_ev) ∪
                      ((F_rem A w t \ exclAt z.1 z.2 t).filter P_ev))
                    ((F_first A w t \ exclAt z.1 z.2 t).filter P_ev)
                  have c2 := Finset.card_union_le
                    ((freshAt A D.val.2.1 D.val.2.2.1 D.val.2.2.2 w t ∩ localWinners D z.1 z.2) ∪
                      ((F_uold A w t \ exclAt z.1 z.2 t).filter P_ev))
                    ((F_rem A w t \ exclAt z.1 z.2 t).filter P_ev)
                  have c3 := Finset.card_union_le
                    (freshAt A D.val.2.1 D.val.2.2.1 D.val.2.2.2 w t ∩ localWinners D z.1 z.2)
                    ((F_uold A w t \ exclAt z.1 z.2 t).filter P_ev)
                  omega
          exact_mod_cast hcard_le
      · simp only [hwt, and_false, ↓reduceIte, add_zero, le_refl]
    have hwin_sum : (∑ t ∈ Finset.range τ,
        if w[t]? = some true then ((freshAt A D.val.2.1 D.val.2.2.1 D.val.2.2.2 w t ∩ localWinners D z.1 z.2).card : ℝ) else 0) ≤
        2 * (B_macro n : ℝ) := by
      have h1 := sum_freshAt_inter_le A D.val.2.1 D.val.2.2.1 D.val.2.2.2 (localWinners D z.1 z.2) w (τ := τ)
        (by rw [localWord_length]; exact hτ_le)
      have h2 := (localWinners_spec D z.1 z.2).1
      have hcast : (∑ t ∈ Finset.range τ,
          if w[t]? = some true then ((freshAt A D.val.2.1 D.val.2.2.1 D.val.2.2.2 w t ∩ localWinners D z.1 z.2).card : ℝ) else 0) =
          ((∑ t ∈ Finset.range τ,
            if w[t]? = some true then (freshAt A D.val.2.1 D.val.2.2.1 D.val.2.2.2 w t ∩ localWinners D z.1 z.2).card else 0 : ℕ) : ℝ) := by
        rw [Nat.cast_sum]
        refine Finset.sum_congr rfl fun t _ => ?_; split_ifs <;> simp
      rw [hcast]
      exact_mod_cast le_trans h1 h2
    have hcard1R : (((freshBirthBlue A D.val.2.1 D.val.2.2.1 D.val.2.2.2 w τ).filter (fun v => v ∈ D.val.2.2.2)).card : ℝ) ≤
        ∑ t ∈ Finset.range τ,
          if w[t]? = some true then
            (((freshAt A D.val.2.1 D.val.2.2.1 D.val.2.2.2 w t).filter (fun v =>
              hitUoldEvent D (A true v) ((w.drop (t + 1)).take (τ - (t + 1))))).card : ℝ)
          else 0 := by
      have hcast : (∑ t ∈ Finset.range τ,
          if w[t]? = some true then
            (((freshAt A D.val.2.1 D.val.2.2.1 D.val.2.2.2 w t).filter (fun v =>
              hitUoldEvent D (A true v) ((w.drop (t + 1)).take (τ - (t + 1))))).card : ℝ)
          else 0) =
          ((∑ t ∈ Finset.range τ,
            if w[t]? = some true then
              ((freshAt A D.val.2.1 D.val.2.2.1 D.val.2.2.2 w t).filter (fun v =>
                hitUoldEvent D (A true v) ((w.drop (t + 1)).take (τ - (t + 1))))).card
            else 0 : ℕ) : ℝ) := by
        rw [Nat.cast_sum]
        refine Finset.sum_congr rfl fun t _ => ?_; split_ifs <;> simp
      rw [hcast]; exact_mod_cast hcard1
    have hsum_le := Finset.sum_le_sum hsplit_t
    simp only [Finset.sum_add_distrib] at hsum_le
    linarith
  have hE_le := (localProb D).expect_mono hpt
  simp only [FinProb.expect_add, FinProb.expect_const, FinProb.expect_sum] at hE_le
  have hsum_mu_reindex : ∑ t ∈ Finset.range τ, muHitUold D (τ - (t + 1)) =
      ∑ d ∈ Finset.range τ, muHitUold D d := by
    refine Finset.sum_nbij (fun t => τ - (t + 1)) ?_ ?_ ?_ ?_
    · intro t ht; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp ht; omega)
    · intro t₁ ht₁ t₂ ht₂ h
      dsimp only at h
      have h1 := Finset.mem_range.mp ht₁
      have h2 := Finset.mem_range.mp ht₂
      omega
    · intro d hd
      have hd' := Finset.mem_range.mp hd
      exact ⟨τ - 1 - d, Finset.mem_range.mpr (by omega), by dsimp only; omega⟩
    · intro _ _; rfl
  have hsum_mu : ∑ t ∈ Finset.range τ, muHitUold D (τ - (t + 1)) ≤ (493 / 10000 : ℝ) := by
    rw [hsum_mu_reindex]
    exact sum_muHitUold_le D hτ_le_Lmax
  have hE_hit : ∑ t ∈ Finset.range τ, mean (localProb D) (fun z => hitTerm z t) ≤
      2 * alphaTilt ^ 2 * M_ub * sm * (493 / 10000 : ℝ) := by
    calc ∑ t ∈ Finset.range τ, mean (localProb D) (fun z => hitTerm z t)
        ≤ ∑ t ∈ Finset.range τ, 2 * alphaTilt ^ 2 * M_ub * sm * muHitUold D (τ - (t + 1)) := by
          refine Finset.sum_le_sum fun t ht => ?_
          exact birth_subprob_domination_hit hadm D t τ (Finset.mem_range.mp ht) hτ_le (hitUoldEvent D)
      _ = 2 * alphaTilt ^ 2 * M_ub * sm * ∑ t ∈ Finset.range τ, muHitUold D (τ - (t + 1)) := by
          rw [← Finset.mul_sum]
      _ ≤ 2 * alphaTilt ^ 2 * M_ub * sm * (493 / 10000 : ℝ) := by
          have hM : 0 ≤ M_ub := by unfold M_ub; norm_num
          have hα : 0 ≤ alphaTilt := alphaTilt_nonneg
          gcongr
  have h2B : 2 * (B_macro n : ℝ) ≤ (2 / 100000 : ℝ) * sm := by
    have h1 : 100000 * (B_macro n : ℝ) * (L_max n : ℝ) ^ 3 ≤ sEpoch n δ₀ (M_epochs n) :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hadm.2.2.2.2.2
    have h2 : sEpoch n δ₀ (M_epochs n) ≤ sm :=
      sEpoch_antitone n (le_of_lt hadm.2.1) (Nat.succ_le_of_lt m.isLt)
    have hL1 : (1 : ℝ) ≤ (L_max n : ℝ) := by
      have := Step1.L_max_ge_1000 hadm.1; linarith
    have hL3 : (1 : ℝ) ≤ (L_max n : ℝ) ^ 3 := one_le_pow₀ hL1
    have hB_nn : (0 : ℝ) ≤ (B_macro n : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hE_uold : ∑ t ∈ Finset.range τ, mean (localProb D) (fun z => nonHitTerm F_uold z t) ≤
      Lambda2 * alphaTilt * ((1003 / 10000 : ℝ) * sm) * (493 / 10000 : ℝ) := by
    have hL2_nn : 0 ≤ Lambda2 := by unfold Lambda2 M_ub; norm_num
    have hα_nn : 0 ≤ alphaTilt := alphaTilt_nonneg
    calc ∑ t ∈ Finset.range τ, mean (localProb D) (fun z => nonHitTerm F_uold z t)
        ≤ ∑ t ∈ Finset.range τ, Lambda2 * alphaTilt * ((1003 / 10000 : ℝ) * sm) * muHitUold D (τ - (t + 1)) := by
          refine Finset.sum_le_sum fun t ht => ?_
          have ht_lt : t < τ := Finset.mem_range.mp ht
          have hdom := birth_subprob_domination_nonHit_uncond hadm D t τ ht_lt hτ_le F_uold
            (fun Y mb => Finset.inter_subset_left)
            (fun Y₁ Y₂ w₁ w₂ hw hY => by
              dsimp only [F_uold]
              rw [freshAt_adapted D t Y₁ Y₂ w₁ w₂ hw hY t le_rfl,
                  freshBirthUold_adapted_starvation D t Y₁ Y₂ w₁ w₂ hw hY])
            (hitUoldEvent D)
          have hcard_le : mean (localProb D) (fun z =>
              ((F_uold (patchDFA D.val.1 (freshDomain D) z.1) (localWord D z.1 z.2) t).card : ℝ)) ≤
              (1003 / 10000 : ℝ) * sm := by
            calc mean (localProb D) (fun z =>
                  ((F_uold (patchDFA D.val.1 (freshDomain D) z.1) (localWord D z.1 z.2) t).card : ℝ))
                ≤ mean (localProb D) (fun z =>
                    ((freshBirthUold (patchDFA D.val.1 (freshDomain D) z.1) D.val.2.1 D.val.2.2.1 D.val.2.2.2
                      (localWord D z.1 z.2) t).card : ℝ)) := by
                  refine (localProb D).expect_mono fun z => ?_
                  exact_mod_cast Finset.card_le_card Finset.inter_subset_right
              _ ≤ (1003 / 10000 : ℝ) * sm :=
                  (step2_Abirth_Uold_expect_le step1_Ffresh_rem_expect_le birth_subprob_domination_hit birth_subprob_domination_nonHit_uncond birth_subprob_domination_nonHit_cond lemma5_1_telescoping) hadm D t (le_trans (le_of_lt ht_lt) hτ_le)
          have hμ_nn := muHitUold_nonneg D (τ - (t + 1))
          exact le_trans hdom (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hcard_le (mul_nonneg hL2_nn hα_nn)) hμ_nn)
      _ = Lambda2 * alphaTilt * ((1003 / 10000 : ℝ) * sm) *
            ∑ t ∈ Finset.range τ, muHitUold D (τ - (t + 1)) := by
          rw [← Finset.mul_sum]
      _ ≤ Lambda2 * alphaTilt * ((1003 / 10000 : ℝ) * sm) * (493 / 10000 : ℝ) := by
          gcongr
  have hE_rem : ∑ t ∈ Finset.range τ, mean (localProb D) (fun z => nonHitTerm F_rem z t) ≤
      Lambda2 * alphaTilt * ((58 / 100 : ℝ) * sm) * (493 / 10000 : ℝ) := by
    have hL2_nn : 0 ≤ Lambda2 := by unfold Lambda2 M_ub; norm_num
    have hα_nn : 0 ≤ alphaTilt := alphaTilt_nonneg
    calc ∑ t ∈ Finset.range τ, mean (localProb D) (fun z => nonHitTerm F_rem z t)
        ≤ ∑ t ∈ Finset.range τ, Lambda2 * alphaTilt * ((58 / 100 : ℝ) * sm) * muHitUold D (τ - (t + 1)) := by
          refine Finset.sum_le_sum fun t ht => ?_
          have ht_lt : t < τ := Finset.mem_range.mp ht
          have hdom := birth_subprob_domination_nonHit_uncond hadm D t τ ht_lt hτ_le F_rem
            (fun Y mb => Finset.sdiff_subset)
            (fun Y₁ Y₂ w₁ w₂ hw hY => freshRemAt_adapted_starvation D t Y₁ Y₂ w₁ w₂ hw hY)
            (hitUoldEvent D)
          have hstep1 := step1_Ffresh_rem_expect_le hadm D t (lt_of_lt_of_le ht_lt hτ_le)
          have hμ_nn := muHitUold_nonneg D (τ - (t + 1))
          exact le_trans hdom (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hstep1 (mul_nonneg hL2_nn hα_nn)) hμ_nn)
      _ = Lambda2 * alphaTilt * ((58 / 100 : ℝ) * sm) *
            ∑ t ∈ Finset.range τ, muHitUold D (τ - (t + 1)) := by
          rw [← Finset.mul_sum]
      _ ≤ Lambda2 * alphaTilt * ((58 / 100 : ℝ) * sm) * (493 / 10000 : ℝ) := by
          gcongr
  have hE_first : ∑ t ∈ Finset.range τ, mean (localProb D) (fun z => nonHitTerm F_first z t) ≤
      Lambda2 * (6 / 100000 : ℝ) * (2 * sm) +
      Lambda2 * (44 / 10000 : ℝ) * ((335 / 10000 : ℝ) * sm) := by
    have hL2_nn : 0 ≤ Lambda2 := by unfold Lambda2 M_ub; norm_num
    have htPad_le_τ : tPad n ≤ τ := le_trans (by unfold L_macro; omega) hτ_ge
    have hsplit : Finset.range τ = Finset.range (tPad n) ∪ Finset.Ico (tPad n) τ := by
      ext t; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range (tPad n)) (Finset.Ico (tPad n) τ) := by
      rw [Finset.disjoint_left]
      intro t ht1 ht2
      have h1 := Finset.mem_range.mp ht1
      have h2 := (Finset.mem_Ico.mp ht2).1
      omega
    rw [hsplit, Finset.sum_union hdisj]
    have hfirst_term : ∀ t < τ,
        mean (localProb D) (fun z => nonHitTerm F_first z t) ≤
          Lambda2 *
            mean (localProb D) (fun z =>
              if (localWord D z.1 z.2)[t]? = some true then
                ((F_first (patchDFA D.val.1 (freshDomain D) z.1) (localWord D z.1 z.2) t).card : ℝ)
              else 0) * muHitUold D (τ - (t + 1)) := by
      intro t ht_lt
      exact birth_subprob_domination_nonHit_cond hadm D t τ ht_lt hτ_le F_first
        (fun Y mb => Finset.filter_subset _ _)
        (fun Y₁ Y₂ w₁ w₂ hw hY => firstFreshAt_adapted_starvation D t Y₁ Y₂ w₁ w₂ hw hY)
        (hitUoldEvent D)
    have hpart_early : ∑ t ∈ Finset.range (tPad n), mean (localProb D) (fun z => nonHitTerm F_first z t) ≤
        Lambda2 * (6 / 100000 : ℝ) * (2 * sm) := by
      calc ∑ t ∈ Finset.range (tPad n), mean (localProb D) (fun z => nonHitTerm F_first z t)
          ≤ ∑ t ∈ Finset.range (tPad n),
              Lambda2 * (6 / 100000 : ℝ) *
                mean (localProb D) (fun z =>
                  if (localWord D z.1 z.2)[t]? = some true then
                    ((F_first (patchDFA D.val.1 (freshDomain D) z.1) (localWord D z.1 z.2) t).card : ℝ)
                  else 0) := by
            refine Finset.sum_le_sum fun t ht => ?_
            have ht_pad : t < tPad n := Finset.mem_range.mp ht
            have ht_lt : t < τ := lt_of_lt_of_le ht_pad htPad_le_τ
            have hd_ge : D_nu ≤ τ - (t + 1) := by unfold L_macro at hτ_ge; omega
            have hmu := muHitUold_le_ge_Dnu D hd_ge
            have hnn : 0 ≤ mean (localProb D) (fun z =>
                if (localWord D z.1 z.2)[t]? = some true then
                  ((F_first (patchDFA D.val.1 (freshDomain D) z.1) (localWord D z.1 z.2) t).card : ℝ)
                else 0) :=
              Finset.sum_nonneg fun z _ => mul_nonneg ((localProb D).nonneg z) (by dsimp only; split_ifs <;> first | exact Nat.cast_nonneg _ | exact le_rfl)
            calc mean (localProb D) (fun z => nonHitTerm F_first z t)
                ≤ Lambda2 * _ * muHitUold D (τ - (t + 1)) := hfirst_term t ht_lt
              _ ≤ Lambda2 * _ * (6 / 100000 : ℝ) := by gcongr
              _ = Lambda2 * (6 / 100000 : ℝ) * _ := by ring
        _ = Lambda2 * (6 / 100000 : ℝ) *
              mean (localProb D) (fun z =>
                ∑ t ∈ Finset.range (tPad n),
                  if (localWord D z.1 z.2)[t]? = some true then
                    ((F_first (patchDFA D.val.1 (freshDomain D) z.1) (localWord D z.1 z.2) t).card : ℝ)
                  else 0) := by
            rw [← Finset.mul_sum, FinProb.expect_sum]
        _ ≤ Lambda2 * (6 / 100000 : ℝ) * (2 * sm) := by
            gcongr
            calc mean (localProb D) _
                ≤ mean (localProb D) (fun _ => (D.val.2.2.1.card : ℝ)) := by
                  refine (localProb D).expect_mono fun z => ?_
                  have h0 := sum_firstFreshAt_le_S0 (patchDFA D.val.1 (freshDomain D) z.1) D.val.2.1 D.val.2.2.1 D.val.2.2.2
                    (localWord D z.1 z.2) (Finset.range (tPad n))
                  have hcast : (∑ t ∈ Finset.range (tPad n),
                      if (localWord D z.1 z.2)[t]? = some true then
                        ((F_first (patchDFA D.val.1 (freshDomain D) z.1) (localWord D z.1 z.2) t).card : ℝ)
                      else 0) =
                      ((∑ t ∈ Finset.range (tPad n),
                        if (localWord D z.1 z.2)[t]? = some true then
                          (F_first (patchDFA D.val.1 (freshDomain D) z.1) (localWord D z.1 z.2) t).card
                        else 0 : ℕ) : ℝ) := by
                    rw [Nat.cast_sum]; refine Finset.sum_congr rfl fun t _ => ?_; split_ifs <;> simp
                  rw [hcast]; exact_mod_cast h0
              _ = (D.val.2.2.1.card : ℝ) := FinProb.expect_const _ _
              _ ≤ 2 * sm := D.property.2.2.2.2.2.2.2.2.1
    have hpart_late : ∑ t ∈ Finset.Ico (tPad n) τ, mean (localProb D) (fun z => nonHitTerm F_first z t) ≤
        Lambda2 * (44 / 10000 : ℝ) * ((335 / 10000 : ℝ) * sm) := by
      calc ∑ t ∈ Finset.Ico (tPad n) τ, mean (localProb D) (fun z => nonHitTerm F_first z t)
          ≤ ∑ t ∈ Finset.Ico (tPad n) τ,
              Lambda2 * (44 / 10000 : ℝ) *
                mean (localProb D) (fun z =>
                  if (localWord D z.1 z.2)[t]? = some true then
                    ((F_first (patchDFA D.val.1 (freshDomain D) z.1) (localWord D z.1 z.2) t).card : ℝ)
                  else 0) := by
            refine Finset.sum_le_sum fun t ht => ?_
            have ht_lt : t < τ := (Finset.mem_Ico.mp ht).2
            have hmu := muHitUold_le_44e4 D (τ - (t + 1))
            have hnn : 0 ≤ mean (localProb D) (fun z =>
                if (localWord D z.1 z.2)[t]? = some true then
                  ((F_first (patchDFA D.val.1 (freshDomain D) z.1) (localWord D z.1 z.2) t).card : ℝ)
                else 0) :=
              Finset.sum_nonneg fun z _ => mul_nonneg ((localProb D).nonneg z) (by dsimp only; split_ifs <;> first | exact Nat.cast_nonneg _ | exact le_rfl)
            calc mean (localProb D) (fun z => nonHitTerm F_first z t)
                ≤ Lambda2 * _ * muHitUold D (τ - (t + 1)) := hfirst_term t ht_lt
              _ ≤ Lambda2 * _ * (44 / 10000 : ℝ) := by gcongr
              _ = Lambda2 * (44 / 10000 : ℝ) * _ := by ring
        _ = Lambda2 * (44 / 10000 : ℝ) *
              mean (localProb D) (fun z =>
                ∑ t ∈ Finset.Ico (tPad n) τ,
                  if (localWord D z.1 z.2)[t]? = some true then
                    ((F_first (patchDFA D.val.1 (freshDomain D) z.1) (localWord D z.1 z.2) t).card : ℝ)
                  else 0) := by
            rw [← Finset.mul_sum, FinProb.expect_sum]
        _ ≤ Lambda2 * (44 / 10000 : ℝ) * ((335 / 10000 : ℝ) * sm) := by
            gcongr
            exact (expect_sum_firstFreshAt_tail_le localWord_law local_vs_tilde_diff step1_goodTildeBlock_prob_le) hadm D hτ_le
    linarith
  have hnum :
      2 * alphaTilt ^ 2 * M_ub * (493 / 10000 : ℝ) +
      (2 / 100000 : ℝ) +
      Lambda2 * alphaTilt * (1003 / 10000 : ℝ) * (493 / 10000 : ℝ) +
      Lambda2 * alphaTilt * (58 / 100 : ℝ) * (493 / 10000 : ℝ) +
      Lambda2 * (6 / 100000 : ℝ) * 2 +
      Lambda2 * (44 / 10000 : ℝ) * (335 / 10000 : ℝ) ≤ (144 / 10000 : ℝ) := by
    unfold Lambda2 alphaTilt M_ub; norm_num
  have hcomb :
      mean (localProb D) (fun z =>
        (((freshBirthBlue (patchDFA D.val.1 (freshDomain D) z.1) D.val.2.1 D.val.2.2.1 D.val.2.2.2
          (localWord D z.1 z.2) τ).filter (fun v => v ∈ D.val.2.2.2)).card : ℝ)) ≤
      (2 * alphaTilt ^ 2 * M_ub * (493 / 10000 : ℝ) +
        (2 / 100000 : ℝ) +
        Lambda2 * alphaTilt * (1003 / 10000 : ℝ) * (493 / 10000 : ℝ) +
        Lambda2 * alphaTilt * (58 / 100 : ℝ) * (493 / 10000 : ℝ) +
        Lambda2 * (6 / 100000 : ℝ) * 2 +
        Lambda2 * (44 / 10000 : ℝ) * (335 / 10000 : ℝ)) * sm := by
    linarith
  exact le_trans hcomb (mul_le_mul_of_nonneg_right hnum hsm_nn)
set_option maxRecDepth 4096 in
private lemma not_starved_of_good_events
    (local_vs_tilde_diff : resamplingDifference) {n : ℕ} [NeZero n] {δ₀ : ℝ}
    (hadm : Phase2Admissible n δ₀) {m : Fin (M_epochs n)} (D : MacroGoodData n δ₀ m)
    (Z : Finset (Fin n)) (hZcard : Z.card ≤ K_Z n)
    (Y Y_res : (freshDomain D) → Fin n) (mb : MacroBlockAux n δ₀ (m.1 + 1))
    (k : Fin (B_macro n))
    (hG1 : goodTildeBlock D (localWordFn D Y mb) (tildeY D Y Y_res mb))
    (hG2 : monotoneLagFree (tEarly n) (localWord D Y mb))
    (hB1 : ((surv1Set D Z mb).card : ℝ) + ((surv2Set D Z Y mb).card : ℝ) ≤
      (20 / 100 : ℝ) * sEpoch n δ₀ (m.1 + 1))
    (hB2 : ((freshBirthUold (patchDFA D.val.1 (freshDomain D) Y) D.val.2.1 D.val.2.2.1 D.val.2.2.2
      (localWord D Y mb) (L_macro n + k.1 * (1 + dEpoch n δ₀ (m.1 + 1)))).card : ℝ) ≤
      (41 / 100 : ℝ) * sEpoch n δ₀ (m.1 + 1))
    (hB3 : open Classical in
      (((freshBirthBlue (patchDFA D.val.1 (freshDomain D) Y) D.val.2.1 D.val.2.2.1 D.val.2.2.2
        (localWord D Y mb) (L_macro n + k.1 * (1 + dEpoch n δ₀ (m.1 + 1)))).filter
        (fun v => v ∈ D.val.2.2.2)).card : ℝ) ≤
      (70 / 1000 : ℝ) * sEpoch n δ₀ (m.1 + 1)) :
    let st := localRun D Y mb (L_macro n + k.1 * (1 + dEpoch n δ₀ (m.1 + 1)))
    ¬ (sEpoch n δ₀ (m.1 + 1) < (st.1.card : ℝ) ∧
       (freshRedSet D.val.2.1 st.1 st.2.1).card < rEpoch n δ₀ (m.1 + 1)) := by
  classical
  intro st ⟨hS_gt, hfr_lt⟩
  let em := m.1 + 1
  let dm := dEpoch n δ₀ em
  let L := batchLen n δ₀ em
  let sm := sEpoch n δ₀ em
  let τ := L_macro n + k.1 * (1 + dm)
  let A := patchDFA D.val.1 (freshDomain D) Y
  let Y_t := tildeY D Y Y_res mb
  let A_t := patchDFA D.val.1 (freshDomain D) Y_t
  let w := localWord D Y mb
  have hτ_le_L : τ ≤ L := by
    unfold τ L batchLen
    have hk := k.isLt
    nlinarith
  have hτ_ge_tPad : tPad n ≤ τ := by unfold τ L_macro; omega
  have hτ_le_w : τ ≤ w.length := by rw [localWord_length]; exact hτ_le_L
  have hL_le_Lmax : L ≤ L_max n :=
    le_trans (batchLen_le_L_max_sub_one hadm (Nat.succ_le_of_lt m.isLt)) (Nat.sub_le _ _)
  have hsm_ge_4e7 : (40000000 : ℝ) ≤ sm :=
    le_trans (le_trans (le_max_left _ _) hadm.2.2.2.2.2)
      (sEpoch_antitone n (le_of_lt hadm.2.1) (Nat.succ_le_of_lt m.isLt))
  have h5BL3 : 5 * (B_macro n : ℝ) * (L : ℝ) ^ 3 ≤ (1 / 10000 : ℝ) * sm := by
    have h1 : 100000 * (B_macro n : ℝ) * (L_max n : ℝ) ^ 3 ≤ sEpoch n δ₀ (M_epochs n) :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hadm.2.2.2.2.2
    have h2 : sEpoch n δ₀ (M_epochs n) ≤ sm :=
      sEpoch_antitone n (le_of_lt hadm.2.1) (Nat.succ_le_of_lt m.isLt)
    have h3 : 5 * (B_macro n : ℝ) * (L : ℝ) ^ 3 ≤ 5 * (B_macro n : ℝ) * (L_max n : ℝ) ^ 3 := by
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hL_le_Lmax) 3)
        (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
    have hnn : 0 ≤ (B_macro n : ℝ) * (L_max n : ℝ) ^ 3 := mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _)
    linarith only [h1, h2, h3, hnn]
  have hHq_le : ((HqSet A_t D.val.2.1 D.val.2.2.1 D.val.2.2.2 Z w τ).card : ℝ) ≤ (1 / 1000 : ℝ) * sm := by
    have h0 := HqSet_card_le A_t D.val.2.1 D.val.2.2.1 D.val.2.2.2 Z w τ
    have h1 : 1000 * ((L_max n : ℝ) + 1) * (K_Z n : ℝ) ≤ sEpoch n δ₀ (M_epochs n) :=
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hadm.2.2.2.2.2
    have h2 : sEpoch n δ₀ (M_epochs n) ≤ sm :=
      sEpoch_antitone n (le_of_lt hadm.2.1) (Nat.succ_le_of_lt m.isLt)
    have h3 : ((τ + 1 : ℕ) : ℝ) * (Z.card : ℝ) ≤ ((L_max n : ℝ) + 1) * (K_Z n : ℝ) := by
      rw [Nat.cast_add, Nat.cast_one]
      exact mul_le_mul (add_le_add (Nat.cast_le.mpr (le_trans hτ_le_L hL_le_Lmax)) le_rfl)
        (Nat.cast_le.mpr hZcard) (Nat.cast_nonneg _) (add_nonneg (Nat.cast_nonneg _) zero_le_one)

    have h0R : ((HqSet A_t D.val.2.1 D.val.2.2.1 D.val.2.2.2 Z w τ).card : ℝ) ≤ ((τ + 1 : ℕ) : ℝ) * (Z.card : ℝ) := by
      exact_mod_cast h0
    linarith only [h0R, h1, h2, h3]
  have hdiff := local_vs_tilde_diff hadm D Y Y_res mb
  have hst_eq := localRun_eq_detRun_localWord D Y mb τ hτ_le_L
  have hS_tilde_ge : (9999 / 10000 : ℝ) * sm < ((detStateAt A_t D.val.2.1 D.val.2.2.1 D.val.2.2.2 w τ).card : ℝ) := by
    have hcard_sdiff : (detStateAt A D.val.2.1 D.val.2.2.1 D.val.2.2.2 w τ).card ≤
        (detStateAt A_t D.val.2.1 D.val.2.2.1 D.val.2.2.2 w τ).card +
        (detStateAt A D.val.2.1 D.val.2.2.1 D.val.2.2.2 w τ \ detStateAt A_t D.val.2.1 D.val.2.2.1 D.val.2.2.2 w τ).card := by
      have hsub : detStateAt A D.val.2.1 D.val.2.2.1 D.val.2.2.2 w τ ⊆
          detStateAt A_t D.val.2.1 D.val.2.2.1 D.val.2.2.2 w τ ∪
          (detStateAt A D.val.2.1 D.val.2.2.1 D.val.2.2.2 w τ \ detStateAt A_t D.val.2.1 D.val.2.2.1 D.val.2.2.2 w τ) := by
        intro x hx; by_cases h : x ∈ detStateAt A_t D.val.2.1 D.val.2.2.1 D.val.2.2.2 w τ <;> simp [hx, h]
      exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
    have h4BL : (detStateAt A D.val.2.1 D.val.2.2.1 D.val.2.2.2 w τ \ detStateAt A_t D.val.2.1 D.val.2.2.1 D.val.2.2.2 w τ).card ≤
        4 * B_macro n * L := (hdiff.2.1 τ hτ_le_L).1
    have hL1 : (1 : ℝ) ≤ (L : ℝ) := by
      have : 1 ≤ D_nu := by unfold D_nu; omega
      have : D_nu ≤ L := by unfold L batchLen L_macro; omega
      exact_mod_cast le_trans ‹1 ≤ D_nu› ‹D_nu ≤ L›
    have h4BL_le : 4 * (B_macro n : ℝ) * (L : ℝ) ≤ 5 * (B_macro n : ℝ) * (L : ℝ) ^ 3 := by
      have hL2 : (1 : ℝ) ≤ (L : ℝ) ^ 2 := by nlinarith only [hL1]
      have hL3 : (L : ℝ) ≤ (L : ℝ) ^ 3 := by nlinarith only [hL1, hL2]
      have hB_nn : (0 : ℝ) ≤ (B_macro n : ℝ) := Nat.cast_nonneg _
      nlinarith only [hL1, hL3, hB_nn]
    have hS_A : sm < ((detStateAt A D.val.2.1 D.val.2.2.1 D.val.2.2.2 w τ).card : ℝ) := by
      unfold detStateAt
      rw [← hst_eq.1]
      exact hS_gt
    have hcard_R : ((detStateAt A D.val.2.1 D.val.2.2.1 D.val.2.2.2 w τ).card : ℝ) ≤
        ((detStateAt A_t D.val.2.1 D.val.2.2.1 D.val.2.2.2 w τ).card : ℝ) + 4 * (B_macro n : ℝ) * (L : ℝ) := by
      exact_mod_cast le_trans hcard_sdiff (Nat.add_le_add_left h4BL _)
    linarith only [hS_A, hcard_R, h4BL_le, h5BL3]
  have hcover_S : detStateAt A_t D.val.2.1 D.val.2.2.1 D.val.2.2.2 w τ ⊆
      HqSet A_t D.val.2.1 D.val.2.2.1 D.val.2.2.2 Z w τ ∪
      rareHopEndStates A_t D.val.2.1 D.val.2.2.1 D.val.2.2.2 w τ ∪
      (surv1Set D Z mb).image (applyWord A_t (w.take τ)) ∪
      (surv2Set D Z Y mb).image (applyWord A_t ((w.drop (tLate n)).take (τ - tLate n))) ∪
      freshBirthUold A_t D.val.2.1 D.val.2.2.1 D.val.2.2.2 w τ ∪
      freshBirthBlue A_t D.val.2.1 D.val.2.2.1 D.val.2.2.2 w τ := by
    intro z hz
    have hz_img : z ∈ D.val.2.2.1.image (applyWord A_t (w.take τ)) := by
      unfold detStateAt at hz; rwa [detRun_S_eq_image] at hz
    rcases Finset.mem_image.mp hz_img with ⟨x₀, hx₀, rfl⟩
    have hdiff_late : detStateAt A D.val.2.1 D.val.2.2.1 D.val.2.2.2 w (tLate n) =
        detStateAt A_t D.val.2.1 D.val.2.2.1 D.val.2.2.2 w (tLate n) :=
      (hdiff.1 (tLate n) (by unfold L_macro tPad tLate; omega)).1
    have hcov := trajectory_cover_of_monotoneLagFree D Z Y Y_t mb w τ hτ_ge_tPad hτ_le_w
      (fun j hj => localWord_take_pad D Y mb hj) hG2 hdiff_late x₀ hx₀
    rcases hcov with h1 | h2 | h3 | h4 | h5
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_union_left _ h1))))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_union_right _ h2))))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_right _ h3)))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ h4))
    · rcases h5 with ⟨t, ht, hwt, hfr, hsurvBU⟩
      have ht_len : t < w.length := lt_of_lt_of_le ht hτ_le_w
      have hwt_val : w[t] = true := by
        have := List.getElem?_eq_getElem ht_len
        rw [this] at hwt; exact Option.some.inj hwt
      have happ_split : applyWord A_t ((w.drop (t + 1)).take (τ - (t + 1)))
          (A_t true (applyWord A_t (w.take t) x₀)) = applyWord A_t (w.take τ) x₀ := by
        have htake : w.take τ = (w.take t ++ [w[t]]) ++ (w.drop (t + 1)).take (τ - (t + 1)) := by
          rw [list_take_eq_take_append_slice (Nat.succ_le_of_lt ht), list_take_succ_of_lt ht_len]
        have happ_sing : ∀ (c : Bool) (x : Fin n), applyWord A_t [c] x = A_t c x := fun _ _ => rfl
        rw [htake, applyWord_append, applyWord_append, happ_sing, hwt_val]
      by_cases hbl : survivesInBlue A_t D.val.2.1 ((w.drop (t + 1)).take (τ - (t + 1)))
          (A_t true (applyWord A_t (w.take t) x₀))
      · exact Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨hz, t, ht, hwt, applyWord A_t (w.take t) x₀, hfr, hbl, happ_split⟩)
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨hz, t, ht, hwt, applyWord A_t (w.take t) x₀, hfr, hsurvBU, hbl, happ_split⟩))
  have hS_tilde_le : ((detStateAt A_t D.val.2.1 D.val.2.2.1 D.val.2.2.2 w τ).card : ℝ) ≤
      ((HqSet A_t D.val.2.1 D.val.2.2.1 D.val.2.2.2 Z w τ).card : ℝ) +
      ((rareHopEndStates A_t D.val.2.1 D.val.2.2.1 D.val.2.2.2 w τ).card : ℝ) +
      ((surv1Set D Z mb).card : ℝ) +
      ((surv2Set D Z Y mb).card : ℝ) +
      ((freshBirthUold A_t D.val.2.1 D.val.2.2.1 D.val.2.2.2 w τ).card : ℝ) +
      ((freshBirthBlue A_t D.val.2.1 D.val.2.2.1 D.val.2.2.2 w τ).card : ℝ) := by
    have hnat : (detStateAt A_t D.val.2.1 D.val.2.2.1 D.val.2.2.2 w τ).card ≤
        (HqSet A_t D.val.2.1 D.val.2.2.1 D.val.2.2.2 Z w τ).card +
        (rareHopEndStates A_t D.val.2.1 D.val.2.2.1 D.val.2.2.2 w τ).card +
        (surv1Set D Z mb).card +
        (surv2Set D Z Y mb).card +
        (freshBirthUold A_t D.val.2.1 D.val.2.2.1 D.val.2.2.2 w τ).card +
        (freshBirthBlue A_t D.val.2.1 D.val.2.2.1 D.val.2.2.2 w τ).card := by
      have c0 := Finset.card_le_card hcover_S
      have c1 := Finset.card_union_le
        (HqSet A_t D.val.2.1 D.val.2.2.1 D.val.2.2.2 Z w τ ∪
          rareHopEndStates A_t D.val.2.1 D.val.2.2.1 D.val.2.2.2 w τ ∪
          (surv1Set D Z mb).image (applyWord A_t (w.take τ)) ∪
          (surv2Set D Z Y mb).image (applyWord A_t ((w.drop (tLate n)).take (τ - tLate n))) ∪
          freshBirthUold A_t D.val.2.1 D.val.2.2.1 D.val.2.2.2 w τ)
        (freshBirthBlue A_t D.val.2.1 D.val.2.2.1 D.val.2.2.2 w τ)
      have c2 := Finset.card_union_le
        (HqSet A_t D.val.2.1 D.val.2.2.1 D.val.2.2.2 Z w τ ∪
          rareHopEndStates A_t D.val.2.1 D.val.2.2.1 D.val.2.2.2 w τ ∪
          (surv1Set D Z mb).image (applyWord A_t (w.take τ)) ∪
          (surv2Set D Z Y mb).image (applyWord A_t ((w.drop (tLate n)).take (τ - tLate n))))
        (freshBirthUold A_t D.val.2.1 D.val.2.2.1 D.val.2.2.2 w τ)
      have c3 := Finset.card_union_le
        (HqSet A_t D.val.2.1 D.val.2.2.1 D.val.2.2.2 Z w τ ∪
          rareHopEndStates A_t D.val.2.1 D.val.2.2.1 D.val.2.2.2 w τ ∪
          (surv1Set D Z mb).image (applyWord A_t (w.take τ)))
        ((surv2Set D Z Y mb).image (applyWord A_t ((w.drop (tLate n)).take (τ - tLate n))))
      have c4 := Finset.card_union_le
        (HqSet A_t D.val.2.1 D.val.2.2.1 D.val.2.2.2 Z w τ ∪
          rareHopEndStates A_t D.val.2.1 D.val.2.2.1 D.val.2.2.2 w τ)
        ((surv1Set D Z mb).image (applyWord A_t (w.take τ)))
      have c5 := Finset.card_union_le
        (HqSet A_t D.val.2.1 D.val.2.2.1 D.val.2.2.2 Z w τ)
        (rareHopEndStates A_t D.val.2.1 D.val.2.2.1 D.val.2.2.2 w τ)
      have i1 : ((surv1Set D Z mb).image (applyWord A_t (w.take τ))).card ≤ (surv1Set D Z mb).card :=
        Finset.card_image_le
      have i2 : ((surv2Set D Z Y mb).image (applyWord A_t ((w.drop (tLate n)).take (τ - tLate n)))).card ≤
          (surv2Set D Z Y mb).card := Finset.card_image_le
      omega
    exact_mod_cast hnat
  have hrare : ((rareHopEndStates A_t D.val.2.1 D.val.2.2.1 D.val.2.2.2 w τ).card : ℝ) ≤ (1 / 1000 : ℝ) * sm := by
    have h0 := hG1.2.1 τ hτ_le_L; rwa [list_ofFn_localWordFn] at h0
  have huold_tilde : ((freshBirthUold A_t D.val.2.1 D.val.2.2.1 D.val.2.2.2 w τ).card : ℝ) ≤ (4101 / 10000 : ℝ) * sm := by
    have h0 : ((freshBirthUold A_t D.val.2.1 D.val.2.2.1 D.val.2.2.2 w τ).card : ℝ) ≤
        ((freshBirthUold A D.val.2.1 D.val.2.2.1 D.val.2.2.2 w τ).card : ℝ) + 5 * (B_macro n : ℝ) * (L : ℝ) ^ 3 := by
      exact_mod_cast hdiff.2.2.2.2.2.1 τ hτ_le_L
    linarith only [h0, hB2, h5BL3]
  have hAfresh_ge : (3878 / 10000 : ℝ) * sm < ((freshBirthBlue A_t D.val.2.1 D.val.2.2.1 D.val.2.2.2 w τ).card : ℝ) := by
    linarith only [hS_tilde_ge, hS_tilde_le, hHq_le, hrare, hB1, huold_tilde]
  have hAfresh_red : (783 / 10000 : ℝ) * sm ≤
      (((freshBirthBlue A_t D.val.2.1 D.val.2.2.1 D.val.2.2.2 w τ).filter (fun v => D.val.2.1 v = false)).card : ℝ) := by
    have h0 := hG1.2.2.2 τ hτ_le_L
    rw [list_ofFn_localWordFn] at h0
    linarith only [h0, hAfresh_ge]
  have hred_cover : (freshBirthBlue A_t D.val.2.1 D.val.2.2.1 D.val.2.2.2 w τ).filter (fun v => D.val.2.1 v = false) ⊆
      freshAt A_t D.val.2.1 D.val.2.2.1 D.val.2.2.2 w τ ∪
      freshBlueHitDeltaU A_t D.val.2.1 D.val.2.2.1 D.val.2.2.2 w τ ∪
      (freshBirthBlue A_t D.val.2.1 D.val.2.2.1 D.val.2.2.2 w τ).filter (fun v => v ∈ D.val.2.2.2) := by
    intro v hv
    rcases Finset.mem_filter.mp hv with ⟨hfb, hred⟩
    have hmemS : v ∈ detStateAt A_t D.val.2.1 D.val.2.2.1 D.val.2.2.2 w τ := (Finset.mem_filter.mp hfb).1
    by_cases hU0 : v ∈ D.val.2.2.2
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hfb, hU0⟩)
    · by_cases hrev : v ∈ detRevAt A_t D.val.2.1 D.val.2.2.1 D.val.2.2.2 w τ
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨hfb, Finset.mem_sdiff.mpr ⟨hrev, hU0⟩⟩))
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨hmemS, hred, hrev⟩))
  have hred_le : (((freshBirthBlue A_t D.val.2.1 D.val.2.2.1 D.val.2.2.2 w τ).filter (fun v => D.val.2.1 v = false)).card : ℝ) ≤
      ((freshAt A_t D.val.2.1 D.val.2.2.1 D.val.2.2.2 w τ).card : ℝ) +
      ((freshBlueHitDeltaU A_t D.val.2.1 D.val.2.2.1 D.val.2.2.2 w τ).card : ℝ) +
      (((freshBirthBlue A_t D.val.2.1 D.val.2.2.1 D.val.2.2.2 w τ).filter (fun v => v ∈ D.val.2.2.2)).card : ℝ) := by
    have hnat : ((freshBirthBlue A_t D.val.2.1 D.val.2.2.1 D.val.2.2.2 w τ).filter (fun v => D.val.2.1 v = false)).card ≤
        (freshAt A_t D.val.2.1 D.val.2.2.1 D.val.2.2.2 w τ).card +
        (freshBlueHitDeltaU A_t D.val.2.1 D.val.2.2.1 D.val.2.2.2 w τ).card +
        ((freshBirthBlue A_t D.val.2.1 D.val.2.2.1 D.val.2.2.2 w τ).filter (fun v => v ∈ D.val.2.2.2)).card := by
      have c0 := Finset.card_le_card hred_cover
      have c1 := Finset.card_union_le
        (freshAt A_t D.val.2.1 D.val.2.2.1 D.val.2.2.2 w τ ∪ freshBlueHitDeltaU A_t D.val.2.1 D.val.2.2.1 D.val.2.2.2 w τ)
        ((freshBirthBlue A_t D.val.2.1 D.val.2.2.1 D.val.2.2.2 w τ).filter (fun v => v ∈ D.val.2.2.2))
      have c2 := Finset.card_union_le
        (freshAt A_t D.val.2.1 D.val.2.2.1 D.val.2.2.2 w τ)
        (freshBlueHitDeltaU A_t D.val.2.1 D.val.2.2.1 D.val.2.2.2 w τ)
      omega
    exact_mod_cast hnat
  have hhitDU : ((freshBlueHitDeltaU A_t D.val.2.1 D.val.2.2.1 D.val.2.2.2 w τ).card : ℝ) ≤ (1 / 1000 : ℝ) * sm := by
    have h0 := hG1.2.2.1 τ hτ_le_L; rwa [list_ofFn_localWordFn] at h0
  have hfbU_tilde : (((freshBirthBlue A_t D.val.2.1 D.val.2.2.1 D.val.2.2.2 w τ).filter (fun v => v ∈ D.val.2.2.2)).card : ℝ) ≤
      (701 / 10000 : ℝ) * sm := by
    have h0 : (((freshBirthBlue A_t D.val.2.1 D.val.2.2.1 D.val.2.2.2 w τ).filter (fun v => v ∈ D.val.2.2.2)).card : ℝ) ≤
        (((freshBirthBlue A D.val.2.1 D.val.2.2.1 D.val.2.2.2 w τ).filter (fun v => v ∈ D.val.2.2.2)).card : ℝ) +
        5 * (B_macro n : ℝ) * (L : ℝ) ^ 3 := by
      exact_mod_cast hdiff.2.2.2.2.2.2 τ hτ_le_L
    linarith only [h0, hB3, h5BL3]
  have hfr_diff : ((freshAt A_t D.val.2.1 D.val.2.2.1 D.val.2.2.2 w τ).card : ℝ) ≤
      ((freshAt A D.val.2.1 D.val.2.2.1 D.val.2.2.2 w τ).card : ℝ) + 5 * (B_macro n : ℝ) * (L : ℝ) ^ 3 := by
    exact_mod_cast hdiff.2.2.2.2.1 τ hτ_le_L
  have hfr_A_ge : (71 / 10000 : ℝ) * sm ≤ ((freshAt A D.val.2.1 D.val.2.2.1 D.val.2.2.2 w τ).card : ℝ) := by
    linarith only [hAfresh_red, hred_le, hhitDU, hfbU_tilde, hfr_diff, h5BL3]
  have hrm_le : (rEpoch n δ₀ em : ℝ) ≤ (26 / 10000 : ℝ) * sm := by
    unfold rEpoch
    have hceil : (Nat.ceil (sm / 400) : ℝ) < sm / 400 + 1 := Nat.ceil_lt_add_one (by linarith only [hsm_ge_4e7])
    linarith only [hceil, hsm_ge_4e7]
  have hfr_eq : freshRedSet D.val.2.1 st.1 st.2.1 = freshAt A D.val.2.1 D.val.2.2.1 D.val.2.2.2 w τ := by
    unfold freshAt detStateAt detRevAt
    rw [← hst_eq.1, ← hst_eq.2]
  have hfr_ltR : ((freshAt A D.val.2.1 D.val.2.2.1 D.val.2.2.2 w τ).card : ℝ) < (rEpoch n δ₀ em : ℝ) := by
    rw [← hfr_eq]; exact_mod_cast hfr_lt
  linarith only [hfr_A_ge, hrm_le, hfr_ltR, hsm_ge_4e7]
set_option maxRecDepth 4096 in
private lemma prob_starved_at_k_le
    (localWord_law : outputLaw)
    (local_vs_tilde_diff : resamplingDifference)
    (step1_Ffresh_rem_expect_le : freshRemainder)
    (step1_goodTildeBlock_prob_le : resampledFailure)
    (birth_subprob_domination_hit : hitBound)
    (birth_subprob_domination_nonHit_uncond : missBound)
    (birth_subprob_domination_nonHit_cond : conditionalMissBound)
    (lemma5_1_telescoping : telescopingEstimate) {n : ℕ} [NeZero n] {δ₀ : ℝ}
    (hadm : Phase2Admissible n δ₀) {m : Fin (M_epochs n)} (D : MacroGoodData n δ₀ m)
    (k : Fin (B_macro n)) :
    mass (localProb D) (fun z =>
      let st := localRun D z.1 z.2 (L_macro n + k.1 * (1 + dEpoch n δ₀ (m.1 + 1)))
      sEpoch n δ₀ (m.1 + 1) < (st.1.card : ℝ) ∧
      (freshRedSet D.val.2.1 st.1 st.2.1).card < rEpoch n δ₀ (m.1 + 1)) ≤
      (58 / 100 : ℝ) := by
  classical
  obtain ⟨Z, hZcard, hZrow⟩ := D.property.2.2.2.2.1
  set em := m.1 + 1
  set dm := dEpoch n δ₀ em
  set τ := L_macro n + k.1 * (1 + dm)
  set sm := sEpoch n δ₀ em
  have hτ_ge : L_macro n ≤ τ := by unfold τ; omega
  have hτ_le : τ ≤ batchLen n δ₀ em := by
    unfold τ batchLen; have := k.isLt; nlinarith
  have hsm_pos : 0 < sm := by
    have h1 : (40000000 : ℝ) ≤ sm :=
      le_trans (le_trans (le_max_left _ _) hadm.2.2.2.2.2)
        (sEpoch_antitone n (le_of_lt hadm.2.1) (Nat.succ_le_of_lt m.isLt))
    linarith
  have hlift_prob : ∀ E : (((freshDomain D) → Fin n) × MacroBlockAux n δ₀ em) → Prop,
      mass (localProb D) E = mass (localExtProb D) (fun z => E z.1) := by
    intro E
    unfold localExtProb
    simp_rw [FinProb.prob_eq_expect_indicator]
    have h := FinProb.expect_prod_eq_mul (localProb D)
      (productLaw (fun _ : (freshDomain D) => unif (Ω := Fin n)))
      (fun z => if E z then (1 : ℝ) else 0) (fun _ => 1)
    simpa [FinProb.expect_const] using h.symm
  rw [hlift_prob]
  let E1 : ((((freshDomain D) → Fin n) × MacroBlockAux n δ₀ em) × ((freshDomain D) → Fin n)) → Prop :=
    fun z => ¬ goodTildeBlock D (localWordFn D z.1.1 z.1.2) (tildeY D z.1.1 z.2 z.1.2)
  let E2 : ((((freshDomain D) → Fin n) × MacroBlockAux n δ₀ em) × ((freshDomain D) → Fin n)) → Prop :=
    fun z => ¬ monotoneLagFree (tEarly n) (localWord D z.1.1 z.1.2)
  let E3 : ((((freshDomain D) → Fin n) × MacroBlockAux n δ₀ em) × ((freshDomain D) → Fin n)) → Prop :=
    fun z => (20 / 100 : ℝ) * sm ≤ ((surv1Set D Z z.1.2).card : ℝ) + ((surv2Set D Z z.1.1 z.1.2).card : ℝ)
  let E4 : ((((freshDomain D) → Fin n) × MacroBlockAux n δ₀ em) × ((freshDomain D) → Fin n)) → Prop :=
    fun z => (41 / 100 : ℝ) * sm ≤
      ((freshBirthUold (patchDFA D.val.1 (freshDomain D) z.1.1) D.val.2.1 D.val.2.2.1 D.val.2.2.2
        (localWord D z.1.1 z.1.2) τ).card : ℝ)
  let E5 : ((((freshDomain D) → Fin n) × MacroBlockAux n δ₀ em) × ((freshDomain D) → Fin n)) → Prop :=
    fun z => (70 / 1000 : ℝ) * sm ≤
      (((freshBirthBlue (patchDFA D.val.1 (freshDomain D) z.1.1) D.val.2.1 D.val.2.2.1 D.val.2.2.2
        (localWord D z.1.1 z.1.2) τ).filter (fun v => v ∈ D.val.2.2.2)).card : ℝ)
  have hsub : mass (localExtProb D) (fun z =>
      let st := localRun D z.1.1 z.1.2 τ
      sm < (st.1.card : ℝ) ∧ (freshRedSet D.val.2.1 st.1 st.2.1).card < rEpoch n δ₀ em) ≤
      mass (localExtProb D) (fun z => E1 z ∨ E2 z ∨ E3 z ∨ E4 z ∨ E5 z) := by
    refine (localExtProb D).prob_mono fun z hst => ?_
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨h1, h2, h3, h4, h5⟩
    dsimp only [E1, E2, E3, E4, E5] at h1 h2 h3 h4 h5
    push Not at h3 h4 h5
    have h1' : goodTildeBlock D (localWordFn D z.1.1 z.1.2) (tildeY D z.1.1 z.2 z.1.2) :=
      not_not.mp h1
    have h2' : monotoneLagFree (tEarly n) (localWord D z.1.1 z.1.2) := not_not.mp h2
    exact (not_starved_of_good_events local_vs_tilde_diff) hadm D Z hZcard z.1.1 z.2 z.1.2 k
      h1' h2' (le_of_lt h3) (le_of_lt h4) (le_of_lt h5) hst
  have hunion : mass (localExtProb D) (fun z => E1 z ∨ E2 z ∨ E3 z ∨ E4 z ∨ E5 z) ≤
      mass (localExtProb D) E1 + mass (localExtProb D) E2 + mass (localExtProb D) E3 +
      mass (localExtProb D) E4 + mass (localExtProb D) E5 := by
    have u1 := (localExtProb D).prob_or_le E1 (fun z => E2 z ∨ E3 z ∨ E4 z ∨ E5 z)
    have u2 := (localExtProb D).prob_or_le E2 (fun z => E3 z ∨ E4 z ∨ E5 z)
    have u3 := (localExtProb D).prob_or_le E3 (fun z => E4 z ∨ E5 z)
    have u4 := (localExtProb D).prob_or_le E4 E5
    linarith
  have hp1 : mass (localExtProb D) E1 ≤ (4 / 1000 : ℝ) := step1_goodTildeBlock_prob_le hadm D
  have hp2 : mass (localExtProb D) E2 ≤ (1 / 100000 : ℝ) :=
    le_trans ((prob_not_monotoneLagFree_le localWord_law) hadm D) (n_zpow_neg12_le hadm.1)
  have hp3 : mass (localExtProb D) E3 ≤ (4 * (58 / 10000 : ℝ)) / (20 / 100 : ℝ) := by
    rw [← hlift_prob (fun z => (20 / 100 : ℝ) * sm ≤ ((surv1Set D Z z.2).card : ℝ) + ((surv2Set D Z z.1 z.2).card : ℝ))]
    have hm := (localProb D).markov
      (f := fun z => ((surv1Set D Z z.2).card : ℝ) + ((surv2Set D Z z.1 z.2).card : ℝ))
      (fun z => add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (t := (20 / 100 : ℝ) * sm) (by positivity)
    have hE : mean (localProb D) (fun z => ((surv1Set D Z z.2).card : ℝ) + ((surv2Set D Z z.1 z.2).card : ℝ)) ≤
        4 * (58 / 10000 : ℝ) * sm := by
      rw [FinProb.expect_add]
      linarith [expect_surv1_le D Z hZrow, expect_surv2_le D Z hZrow]
    calc mass (localProb D) _
        ≤ mean (localProb D) _ / ((20 / 100 : ℝ) * sm) := hm
      _ ≤ (4 * (58 / 10000 : ℝ) * sm) / ((20 / 100 : ℝ) * sm) := by gcongr
      _ = (4 * (58 / 10000 : ℝ)) / (20 / 100 : ℝ) := by field_simp [hsm_pos.ne']
  have hp4 : mass (localExtProb D) E4 ≤ (1003 / 10000 : ℝ) / (41 / 100 : ℝ) := by
    rw [← hlift_prob (fun z => (41 / 100 : ℝ) * sm ≤
      ((freshBirthUold (patchDFA D.val.1 (freshDomain D) z.1) D.val.2.1 D.val.2.2.1 D.val.2.2.2 (localWord D z.1 z.2) τ).card : ℝ))]
    have hm := (localProb D).markov
      (f := fun z => ((freshBirthUold (patchDFA D.val.1 (freshDomain D) z.1) D.val.2.1 D.val.2.2.1 D.val.2.2.2 (localWord D z.1 z.2) τ).card : ℝ))
      (fun z => Nat.cast_nonneg _) (t := (41 / 100 : ℝ) * sm) (by positivity)
    have hE := (step2_Abirth_Uold_expect_le step1_Ffresh_rem_expect_le birth_subprob_domination_hit birth_subprob_domination_nonHit_uncond birth_subprob_domination_nonHit_cond lemma5_1_telescoping) hadm D τ hτ_le
    calc mass (localProb D) _
        ≤ mean (localProb D) _ / ((41 / 100 : ℝ) * sm) := hm
      _ ≤ ((1003 / 10000 : ℝ) * sm) / ((41 / 100 : ℝ) * sm) := by gcongr
      _ = (1003 / 10000 : ℝ) / (41 / 100 : ℝ) := by field_simp [hsm_pos.ne']
  have hp5 : mass (localExtProb D) E5 ≤ (144 / 10000 : ℝ) / (70 / 1000 : ℝ) := by
    rw [← hlift_prob (fun z => (70 / 1000 : ℝ) * sm ≤
      (((freshBirthBlue (patchDFA D.val.1 (freshDomain D) z.1) D.val.2.1 D.val.2.2.1 D.val.2.2.2
        (localWord D z.1 z.2) τ).filter (fun v => v ∈ D.val.2.2.2)).card : ℝ))]
    have hm := (localProb D).markov
      (f := fun z => (((freshBirthBlue (patchDFA D.val.1 (freshDomain D) z.1) D.val.2.1 D.val.2.2.1 D.val.2.2.2
        (localWord D z.1 z.2) τ).filter (fun v => v ∈ D.val.2.2.2)).card : ℝ))
      (fun z => Nat.cast_nonneg _) (t := (70 / 1000 : ℝ) * sm) (by positivity)
    have hE := (expect_freshBirthBlue_inter_Uold_le localWord_law local_vs_tilde_diff step1_Ffresh_rem_expect_le step1_goodTildeBlock_prob_le birth_subprob_domination_hit birth_subprob_domination_nonHit_uncond birth_subprob_domination_nonHit_cond lemma5_1_telescoping) hadm D hτ_ge hτ_le
    calc mass (localProb D) _
        ≤ mean (localProb D) _ / ((70 / 1000 : ℝ) * sm) := hm
      _ ≤ ((144 / 10000 : ℝ) * sm) / ((70 / 1000 : ℝ) * sm) := by gcongr
      _ = (144 / 10000 : ℝ) / (70 / 1000 : ℝ) := by field_simp [hsm_pos.ne']
  have hnum : (4 / 1000 : ℝ) + (1 / 100000 : ℝ) +
      (4 * (58 / 10000 : ℝ)) / (20 / 100 : ℝ) +
      (1003 / 10000 : ℝ) / (41 / 100 : ℝ) +
      (144 / 10000 : ℝ) / (70 / 1000 : ℝ) ≤ (58 / 100 : ℝ) := by norm_num
  linarith
theorem step3_local_starvation_expect_le
    (localWord_law : outputLaw)
    (local_vs_tilde_diff : resamplingDifference)
    (step1_Ffresh_rem_expect_le : freshRemainder)
    (step1_goodTildeBlock_prob_le : resampledFailure)
    (birth_subprob_domination_hit : hitBound)
    (birth_subprob_domination_nonHit_uncond : missBound)
    (birth_subprob_domination_nonHit_cond : conditionalMissBound)
    (lemma5_1_telescoping : telescopingEstimate) {n : ℕ} [NeZero n] {δ₀ : ℝ}
    (hadm : Phase2Admissible n δ₀) {m : Fin (M_epochs n)} (D : MacroGoodData n δ₀ m) :
    mean (localProb D) (fun z => (localStarvedCount D z.1 z.2 : ℝ)) ≤
      (58 / 100 : ℝ) * (B_macro n : ℝ) := by
  classical
  have hcount : ∀ z : ((freshDomain D) → Fin n) × MacroBlockAux n δ₀ (m.1 + 1),
      (localStarvedCount D z.1 z.2 : ℝ) =
      ∑ k : Fin (B_macro n),
        if (let st := localRun D z.1 z.2 (L_macro n + k.1 * (1 + dEpoch n δ₀ (m.1 + 1)))
            sEpoch n δ₀ (m.1 + 1) < (st.1.card : ℝ) ∧
            (freshRedSet D.val.2.1 st.1 st.2.1).card < rEpoch n δ₀ (m.1 + 1)) then (1 : ℝ) else 0 := by
    intro z
    unfold localStarvedCount
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs <;> simp
  simp_rw [hcount]
  rw [FinProb.expect_sum]
  calc ∑ k : Fin (B_macro n),
        mean (localProb D) (fun z =>
          if (let st := localRun D z.1 z.2 (L_macro n + k.1 * (1 + dEpoch n δ₀ (m.1 + 1)))
              sEpoch n δ₀ (m.1 + 1) < (st.1.card : ℝ) ∧
              (freshRedSet D.val.2.1 st.1 st.2.1).card < rEpoch n δ₀ (m.1 + 1)) then (1 : ℝ) else 0)
      = ∑ k : Fin (B_macro n),
          mass (localProb D) (fun z =>
            let st := localRun D z.1 z.2 (L_macro n + k.1 * (1 + dEpoch n δ₀ (m.1 + 1)))
            sEpoch n δ₀ (m.1 + 1) < (st.1.card : ℝ) ∧
            (freshRedSet D.val.2.1 st.1 st.2.1).card < rEpoch n δ₀ (m.1 + 1)) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [FinProb.prob_eq_expect_indicator]
          refine Finset.sum_congr rfl fun z _ => ?_
          congr 1; dsimp only; split_ifs <;> rfl
    _ ≤ ∑ _k : Fin (B_macro n), (58 / 100 : ℝ) :=
          Finset.sum_le_sum fun k _ => (prob_starved_at_k_le localWord_law local_vs_tilde_diff step1_Ffresh_rem_expect_le step1_goodTildeBlock_prob_le birth_subprob_domination_hit birth_subprob_domination_nonHit_uncond birth_subprob_domination_nonHit_cond lemma5_1_telescoping) hadm D k
    _ = (58 / 100 : ℝ) * (B_macro n : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
end SzykulaAvgReset

open SzykulaAvgReset
theorem OMA.solution : OMA.R_sync_random_sqrt_n_R1_H4_R1_H4_R1_H1_R1.H4 := by
  intro localWord_law local_vs_tilde_diff step1_Ffresh_rem_expect_le step1_goodTildeBlock_prob_le birth_subprob_domination_hit birth_subprob_domination_nonHit_uncond birth_subprob_domination_nonHit_cond lemma5_1_telescoping
  exact ⟨(@step2_local_reveal_expect_le step1_Ffresh_rem_expect_le birth_subprob_domination_hit birth_subprob_domination_nonHit_uncond birth_subprob_domination_nonHit_cond lemma5_1_telescoping), (@step3_local_starvation_expect_le localWord_law local_vs_tilde_diff step1_Ffresh_rem_expect_le step1_goodTildeBlock_prob_le birth_subprob_domination_hit birth_subprob_domination_nonHit_uncond birth_subprob_domination_nonHit_cond lemma5_1_telescoping)⟩
