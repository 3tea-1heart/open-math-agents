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
/- 按顺序生成新目标，利用鞅集中界控制重采样后的例外事件和剩余红色状态的期望数。 -/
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
namespace SzykulaAvgReset.Step1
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
structure TapeState (n : ℕ) where
  t : ℕ
  S : Finset (Fin n)
  U : Finset (Fin n)
  revMap : Fin n → Option (Fin n)
  queue : List (Fin n)
def tapeStepB {n : ℕ} {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (revMap : Fin n → Option (Fin n)) (v : Fin n) : Fin n :=
  match revMap v with
  | some y => y
  | none => D.val.1 true v
noncomputable def advanceToNextReveal {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (w : Fin (batchLen n δ₀ (m.1 + 1)) → Bool) :
    ℕ → ℕ → Finset (Fin n) → Finset (Fin n) → (Fin n → Option (Fin n)) → TapeState n
  | 0, t, S, U, revMap => { t := t, S := S, U := U, revMap := revMap, queue := [] }
  | rem + 1, t, S, U, revMap =>
    if ht : t < batchLen n δ₀ (m.1 + 1) then
      if w ⟨t, ht⟩ = false then
        advanceToNextReveal D w rem (t + 1) (S.image (D.val.1 false)) U revMap
      else
        let F := (freshRedSet D.val.2.1 S U).sort (· ≤ ·)
        match F with
        | [] =>
          let U' := U ∪ S.filter (fun v => D.val.2.1 v = false)
          advanceToNextReveal D w rem (t + 1) (S.image (tapeStepB D revMap)) U' revMap
        | v :: rest =>
          { t := t, S := S, U := U, revMap := revMap, queue := v :: rest }
    else
      { t := t, S := S, U := U, revMap := revMap, queue := [] }
noncomputable def tapeStep {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (w : Fin (batchLen n δ₀ (m.1 + 1)) → Bool)
    (st : TapeState n) (y_i : Fin n) : TapeState n :=
  match st.queue with
  | [] => st
  | [v] =>
    let revMap' := Function.update st.revMap v (some y_i)
    let S' := st.S.image (tapeStepB D revMap')
    let U' := st.U ∪ st.S.filter (fun u => D.val.2.1 u = false)
    advanceToNextReveal D w (batchLen n δ₀ (m.1 + 1) - (st.t + 1)) (st.t + 1) S' U' revMap'
  | v :: v2 :: rest =>
    { t := st.t
      S := st.S
      U := st.U
      revMap := Function.update st.revMap v (some y_i)
      queue := v2 :: rest }
noncomputable def tapeInit {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (w : Fin (batchLen n δ₀ (m.1 + 1)) → Bool) : TapeState n :=
  advanceToNextReveal D w (batchLen n δ₀ (m.1 + 1)) 0 D.val.2.2.1 D.val.2.2.2 (fun _ => none)
noncomputable def tapeState {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (w : Fin (batchLen n δ₀ (m.1 + 1)) → Bool)
    {N : ℕ} (y : Fin N → Fin n) : ∀ (k : ℕ), k ≤ N → TapeState n
  | 0, _ => tapeInit D w
  | k + 1, hk => tapeStep D w (tapeState D w y k (Nat.le_of_succ_le hk)) (y ⟨k, hk⟩)
noncomputable def tapeStatePrefix {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (w : Fin (batchLen n δ₀ (m.1 + 1)) → Bool) :
    ∀ (k : ℕ), (Fin k → Fin n) → TapeState n
  | 0, _ => tapeInit D w
  | k + 1, pref =>
    tapeStep D w (tapeStatePrefix D w k (fun j => pref j.castSucc)) (pref (Fin.last k))
lemma tapeState_eq_prefix {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (w : Fin (batchLen n δ₀ (m.1 + 1)) → Bool)
    {N : ℕ} (y : Fin N → Fin n) :
    ∀ (k : ℕ) (hk : k ≤ N),
      tapeState D w y k hk = tapeStatePrefix D w k (fun j => y ⟨j.1, lt_of_lt_of_le j.isLt hk⟩)
  | 0, _ => rfl
  | k + 1, hk => by
    simp only [tapeState, tapeStatePrefix]
    rw [tapeState_eq_prefix D w y k (Nat.le_of_succ_le hk)]
    rfl
def tapeBasicInv {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (w : Fin (batchLen n δ₀ (m.1 + 1)) → Bool)
    (st : TapeState n) : Prop :=
  st.t ≤ batchLen n δ₀ (m.1 + 1) ∧
  st.S.card ≤ D.val.2.2.1.card ∧
  D.val.2.2.2 ⊆ st.U ∧
  (∀ v, st.revMap v ≠ none → v ∈ (freshDomain D)) ∧
  (∀ v, st.revMap v ≠ none → v ∈ st.U ∨ (v ∈ st.S ∧ D.val.2.1 v = false ∧ v ∉ st.queue)) ∧
  (∀ v ∈ st.queue, v ∈ freshRedSet D.val.2.1 st.S st.U ∧ st.revMap v = none) ∧
  st.queue.Nodup ∧
  st.queue.length ≤ st.S.card ∧
  (st.queue = [] → st.t = batchLen n δ₀ (m.1 + 1)) ∧
  (st.queue ≠ [] → ∃ ht : st.t < batchLen n δ₀ (m.1 + 1), w ⟨st.t, ht⟩ = true)
lemma advanceToNextReveal_revMap {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (w : Fin (batchLen n δ₀ (m.1 + 1)) → Bool) :
    ∀ (rem t : ℕ) (S U : Finset (Fin n)) (revMap : Fin n → Option (Fin n)),
      (advanceToNextReveal D w rem t S U revMap).revMap = revMap
  | 0, _, _, _, _ => rfl
  | rem + 1, t, S, U, revMap => by
    unfold advanceToNextReveal
    split_ifs with ht hwf
    · exact advanceToNextReveal_revMap D w rem _ _ _ _
    · dsimp only
      cases hF : (freshRedSet D.val.2.1 S U).sort (· ≤ ·) with
      | nil => exact advanceToNextReveal_revMap D w rem _ _ _ _
      | cons v rest => rfl
    · rfl
lemma advanceToNextReveal_t_ge {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (w : Fin (batchLen n δ₀ (m.1 + 1)) → Bool) :
    ∀ (rem t : ℕ) (S U : Finset (Fin n)) (revMap : Fin n → Option (Fin n)),
      t ≤ (advanceToNextReveal D w rem t S U revMap).t
  | 0, _, _, _, _ => le_rfl
  | rem + 1, t, S, U, revMap => by
    unfold advanceToNextReveal
    split_ifs with ht hwf
    · exact le_trans (Nat.le_succ t) (advanceToNextReveal_t_ge D w rem _ _ _ _)
    · dsimp only
      cases hF : (freshRedSet D.val.2.1 S U).sort (· ≤ ·) with
      | nil => exact le_trans (Nat.le_succ t) (advanceToNextReveal_t_ge D w rem _ _ _ _)
      | cons v rest => exact le_rfl
    · exact le_rfl
lemma advanceToNextReveal_basicInv {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (w : Fin (batchLen n δ₀ (m.1 + 1)) → Bool) :
    ∀ (rem t : ℕ) (S U : Finset (Fin n)) (revMap : Fin n → Option (Fin n)),
      rem + t = batchLen n δ₀ (m.1 + 1) →
      S.card ≤ D.val.2.2.1.card →
      D.val.2.2.2 ⊆ U →
      (∀ v, revMap v ≠ none → v ∈ (freshDomain D)) →
      (∀ v, revMap v ≠ none → v ∈ U) →
      tapeBasicInv D w (advanceToNextReveal D w rem t S U revMap)
  | 0, t, S, U, revMap, hsum, hS, hU, hR, hrevU => by
    have ht : t = batchLen n δ₀ (m.1 + 1) := by omega
    dsimp only [advanceToNextReveal, tapeBasicInv]
    refine ⟨le_of_eq ht, hS, hU, hR, fun v hv => Or.inl (hrevU v hv),
      fun _ hv => absurd hv List.not_mem_nil, List.nodup_nil, by simp, fun _ => ht,
      fun h => absurd rfl h⟩
  | rem + 1, t, S, U, revMap, hsum, hS, hU, hR, hrevU => by
    have ht : t < batchLen n δ₀ (m.1 + 1) := by omega
    unfold advanceToNextReveal
    simp only [ht, ↓reduceDIte]
    by_cases hwf : w ⟨t, ht⟩ = false
    · simp only [hwf, ↓reduceIte]
      exact advanceToNextReveal_basicInv D w rem (t + 1) (S.image (D.val.1 false)) U revMap
        (by omega) (le_trans Finset.card_image_le hS) hU hR hrevU
    · have hwt : w ⟨t, ht⟩ = true := Bool.eq_true_of_not_eq_false hwf
      simp only [hwt, Bool.true_eq_false, ↓reduceIte]
      cases hF : (freshRedSet D.val.2.1 S U).sort (· ≤ ·) with
      | nil =>
        exact advanceToNextReveal_basicInv D w rem (t + 1) (S.image (tapeStepB D revMap))
          (U ∪ S.filter (fun v => D.val.2.1 v = false)) revMap
          (by omega) (le_trans Finset.card_image_le hS)
          (Finset.Subset.trans hU Finset.subset_union_left)
          hR (fun v hv => Finset.mem_union_left _ (hrevU v hv))
      | cons v rest =>
        have hlen : (v :: rest).length = (freshRedSet D.val.2.1 S U).card := by
          rw [← hF, Finset.length_sort]
        have hnodup : (v :: rest).Nodup := by
          rw [← hF]; exact Finset.sort_nodup _ _
        have hmem_sort : ∀ u ∈ v :: rest, u ∈ freshRedSet D.val.2.1 S U := by
          intro u hu
          rw [← hF, Finset.mem_sort] at hu
          exact hu
        dsimp only [tapeBasicInv]
        refine ⟨le_of_lt ht, hS, hU, hR, fun u hu => Or.inl (hrevU u hu),
          fun u hu => ?_, hnodup, ?_, fun h => absurd h (List.cons_ne_nil _ _), fun _ => ⟨ht, hwt⟩⟩
        · have huF := hmem_sort u hu
          refine ⟨huF, ?_⟩
          by_contra hne
          have huU := hrevU u hne
          exact (Finset.mem_filter.mp huF).2.2 huU
        · rw [hlen]
          exact Finset.card_filter_le S _
lemma tapeStep_basicInv {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (w : Fin (batchLen n δ₀ (m.1 + 1)) → Bool)
    {st : TapeState n} (hinv : tapeBasicInv D w st) (y_i : Fin n) :
    tapeBasicInv D w (tapeStep D w st y_i) := by
  obtain ⟨ht_le, hS, hU, hR, hrevS, hq, hnodup, hqlen, hnil, hne⟩ := hinv
  cases hqu : st.queue with
  | nil =>
    simp only [tapeStep, hqu]
    exact ⟨ht_le, hS, hU, hR, hrevS, hq, hnodup, hqlen, hnil, hne⟩
  | cons v rest =>
    have hv_mem : v ∈ freshRedSet D.val.2.1 st.S st.U ∧ st.revMap v = none :=
      hq v (by rw [hqu]; simp)
    have hv_in_R : v ∈ (freshDomain D) := by
      have hf := Finset.mem_filter.mp hv_mem.1
      have hv_notU0 : v ∉ D.val.2.2.2 := fun h => hf.2.2 (hU h)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, hf.2.1, hv_notU0⟩
    have hR' : ∀ u, Function.update st.revMap v (some y_i) u ≠ none → u ∈ (freshDomain D) := by
      intro u hu
      by_cases huv : u = v
      · exact huv ▸ hv_in_R
      · rw [Function.update_of_ne huv] at hu
        exact hR u hu
    cases rest with
    | nil =>
      simp only [tapeStep, hqu]
      obtain ⟨ht_lt, _⟩ := hne (by rw [hqu]; simp)
      apply advanceToNextReveal_basicInv D w _ (st.t + 1) _ _ _ (by omega)
        (le_trans Finset.card_image_le hS)
        (Finset.Subset.trans hU Finset.subset_union_left)
        hR'
      intro u hu
      by_cases huv : u = v
      · subst huv
        have hf := Finset.mem_filter.mp hv_mem.1
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hf.1, hf.2.1⟩)
      · rw [Function.update_of_ne huv] at hu
        rcases hrevS u hu with h1 | h2
        · exact Finset.mem_union_left _ h1
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h2.1, h2.2.1⟩)
    | cons v2 rest2 =>
      simp only [tapeStep, hqu]
      rw [hqu] at hnodup hqlen
      have hv_not_tail : v ∉ v2 :: rest2 := (List.nodup_cons.mp hnodup).1
      have htail_nodup : (v2 :: rest2).Nodup := (List.nodup_cons.mp hnodup).2
      dsimp only [tapeBasicInv]
      refine ⟨ht_le, hS, hU, hR', ?_, ?_, htail_nodup, by simp at hqlen ⊢; omega,
        fun h => absurd h (List.cons_ne_nil _ _), fun _ => hne (by rw [hqu]; simp)⟩
      · intro u hu
        by_cases huv : u = v
        · subst huv
          have hf := Finset.mem_filter.mp hv_mem.1
          exact Or.inr ⟨hf.1, hf.2.1, hv_not_tail⟩
        · rw [Function.update_of_ne huv] at hu
          rcases hrevS u hu with h1 | h2
          · exact Or.inl h1
          · refine Or.inr ⟨h2.1, h2.2.1, fun hmem => h2.2.2 ?_⟩
            rw [hqu]; exact List.mem_cons_of_mem v hmem
      · intro u hu
        have huv : u ≠ v := fun h => hv_not_tail (h ▸ hu)
        have hu_old := hq u (by rw [hqu]; exact List.mem_cons_of_mem v hu)
        exact ⟨hu_old.1, by rw [Function.update_of_ne huv]; exact hu_old.2⟩
lemma tapeState_basicInv {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (w : Fin (batchLen n δ₀ (m.1 + 1)) → Bool)
    {N : ℕ} (y : Fin N → Fin n) :
    ∀ (k : ℕ) (hk : k ≤ N), tapeBasicInv D w (tapeState D w y k hk)
  | 0, _ =>
    advanceToNextReveal_basicInv D w _ 0 D.val.2.2.1 D.val.2.2.2 (fun _ => none)
      (by omega) le_rfl Finset.Subset.rfl (fun _ h => absurd rfl h) (fun _ h => absurd rfl h)
  | k + 1, hk =>
    tapeStep_basicInv D w (tapeState_basicInv D w y k (Nat.le_of_succ_le hk)) (y ⟨k, hk⟩)
lemma tapeStep_revMap_mono {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (w : Fin (batchLen n δ₀ (m.1 + 1)) → Bool)
    {st : TapeState n} (hinv : tapeBasicInv D w st) (y_i : Fin n) {u z : Fin n}
    (hu : st.revMap u = some z) :
    (tapeStep D w st y_i).revMap u = some z := by
  unfold tapeStep
  cases hqu : st.queue with
  | nil => exact hu
  | cons v rest =>
    have hv_none : st.revMap v = none := (hinv.2.2.2.2.2.1 v (by rw [hqu]; simp)).2
    have huv : u ≠ v := by intro h; subst h; rw [hv_none] at hu; cases hu
    cases rest with
    | nil =>
      rw [advanceToNextReveal_revMap]
      rw [Function.update_of_ne huv]
      exact hu
    | cons v2 rest2 =>
      dsimp only
      rw [Function.update_of_ne huv]
      exact hu
lemma tapeState_revMap_mono {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (w : Fin (batchLen n δ₀ (m.1 + 1)) → Bool)
    {N : ℕ} (y : Fin N → Fin n) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ N) {u z : Fin n}
    (hu : (tapeState D w y a (le_trans hab hb)).revMap u = some z) :
    (tapeState D w y b hb).revMap u = some z := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha; exact hu
  | succ b ih =>
    by_cases hEq : a = b + 1
    · subst hEq; exact hu
    · have hab' : a ≤ b := by omega
      have hprev := ih hab' (Nat.le_of_succ_le hb) hu
      exact tapeStep_revMap_mono D w (tapeState_basicInv D w y b (Nat.le_of_succ_le hb)) _ hprev
noncomputable def tapePotential {n : ℕ} {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (st : TapeState n) : ℕ :=
  if st.queue = [] then 0
  else (batchLen n δ₀ (m.1 + 1) - 1 - st.t) * D.val.2.2.1.card + st.queue.length
lemma tapePotential_step_lt {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (w : Fin (batchLen n δ₀ (m.1 + 1)) → Bool)
    {st : TapeState n} (hinv : tapeBasicInv D w st) (hne : st.queue ≠ []) (y_i : Fin n) :
    tapePotential D (tapeStep D w st y_i) + 1 ≤ tapePotential D st := by
  have hinv' := tapeStep_basicInv D w hinv y_i
  obtain ⟨ht_lt, _⟩ := hinv.2.2.2.2.2.2.2.2.2 hne
  unfold tapePotential
  simp only [hne, ↓reduceIte]
  cases hqu : st.queue with
  | nil => exact absurd hqu hne
  | cons v rest =>
    cases rest with
    | nil =>
      have hst_eq : tapeStep D w st y_i =
          advanceToNextReveal D w (batchLen n δ₀ (m.1 + 1) - (st.t + 1)) (st.t + 1)
            (st.S.image (tapeStepB D (Function.update st.revMap v (some y_i))))
            (st.U ∪ st.S.filter (fun u => D.val.2.1 u = false))
            (Function.update st.revMap v (some y_i)) := by
        simp [tapeStep, hqu]
      set st' := tapeStep D w st y_i
      by_cases hq' : st'.queue = []
      · simp only [hq', ↓reduceIte, List.length_singleton]; omega
      · simp only [hq', ↓reduceIte]
        have ht'_ge : st.t + 1 ≤ st'.t := by
          rw [show st' = _ from hst_eq]
          exact advanceToNextReveal_t_ge D w _ _ _ _ _
        have hlen' : st'.queue.length ≤ D.val.2.2.1.card :=
          le_trans hinv'.2.2.2.2.2.2.2.1 hinv'.2.1
        have hsub_le : batchLen n δ₀ (m.1 + 1) - 1 - st'.t + 1 ≤
            batchLen n δ₀ (m.1 + 1) - 1 - st.t := by
          obtain ⟨ht'_lt, _⟩ := hinv'.2.2.2.2.2.2.2.2.2 hq'
          omega
        have hmul : (batchLen n δ₀ (m.1 + 1) - 1 - st'.t) * D.val.2.2.1.card + D.val.2.2.1.card ≤
            (batchLen n δ₀ (m.1 + 1) - 1 - st.t) * D.val.2.2.1.card := by
          calc (batchLen n δ₀ (m.1 + 1) - 1 - st'.t) * D.val.2.2.1.card + D.val.2.2.1.card
              = (batchLen n δ₀ (m.1 + 1) - 1 - st'.t + 1) * D.val.2.2.1.card := by ring
            _ ≤ (batchLen n δ₀ (m.1 + 1) - 1 - st.t) * D.val.2.2.1.card :=
              Nat.mul_le_mul_right _ hsub_le
        simp only [List.length_singleton]
        omega
    | cons v2 rest2 =>
      simp [tapeStep, hqu]
lemma tapeState_done_at_cap {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (w : Fin (batchLen n δ₀ (m.1 + 1)) → Bool)
    (y : Fin (batchLen n δ₀ (m.1 + 1) * D.val.2.2.1.card) → Fin n) :
    (tapeState D w y (batchLen n δ₀ (m.1 + 1) * D.val.2.2.1.card) le_rfl).queue = [] ∧
    (tapeState D w y (batchLen n δ₀ (m.1 + 1) * D.val.2.2.1.card) le_rfl).t =
      batchLen n δ₀ (m.1 + 1) := by
  let Ncap := batchLen n δ₀ (m.1 + 1) * D.val.2.2.1.card
  have hpot : ∀ (k : ℕ) (hk : k ≤ Ncap),
      (tapeState D w y k hk).queue = [] ∨
      tapePotential D (tapeState D w y k hk) + k ≤ Ncap := by
    intro k
    induction k with
    | zero =>
      intro _
      by_cases hq : (tapeInit D w).queue = []
      · exact Or.inl hq
      · right
        have hinv0 := tapeState_basicInv D w y 0 (Nat.zero_le _)
        obtain ⟨ht0, _⟩ := hinv0.2.2.2.2.2.2.2.2.2 hq
        have hlen0 : (tapeInit D w).queue.length ≤ D.val.2.2.1.card :=
          le_trans hinv0.2.2.2.2.2.2.2.1 hinv0.2.1
        unfold tapePotential
        simp only [tapeState, hq, ↓reduceIte, Nat.add_zero]
        have hmul : (batchLen n δ₀ (m.1 + 1) - 1 - (tapeInit D w).t) * D.val.2.2.1.card + D.val.2.2.1.card ≤
            Ncap := by
          calc (batchLen n δ₀ (m.1 + 1) - 1 - (tapeInit D w).t) * D.val.2.2.1.card + D.val.2.2.1.card
              = (batchLen n δ₀ (m.1 + 1) - 1 - (tapeInit D w).t + 1) * D.val.2.2.1.card := by ring
            _ ≤ batchLen n δ₀ (m.1 + 1) * D.val.2.2.1.card :=
              Nat.mul_le_mul_right _ (by omega)
        omega
    | succ k ih =>
      intro hk
      rcases ih (Nat.le_of_succ_le hk) with hnil | hle
      · left
        simp [tapeState, tapeStep, hnil]
      · by_cases hq : (tapeState D w y (k + 1) hk).queue = []
        · exact Or.inl hq
        · right
          have hq_prev : (tapeState D w y k (Nat.le_of_succ_le hk)).queue ≠ [] := by
            intro hnil
            apply hq; simp [tapeState, tapeStep, hnil]
          have hstep := tapePotential_step_lt D w
            (tapeState_basicInv D w y k (Nat.le_of_succ_le hk)) hq_prev (y ⟨k, hk⟩)
          change tapePotential D (tapeState D w y (k + 1) hk) + 1 ≤
            tapePotential D (tapeState D w y k (Nat.le_of_succ_le hk)) at hstep
          omega
  have hdone : (tapeState D w y Ncap le_rfl).queue = [] := by
    rcases hpot Ncap le_rfl with hnil | hle
    · exact hnil
    · by_contra hne
      have hpos : 0 < tapePotential D (tapeState D w y Ncap le_rfl) := by
        unfold tapePotential
        simp only [hne, ↓reduceIte]
        have hlen : 0 < (tapeState D w y Ncap le_rfl).queue.length := List.length_pos_of_ne_nil hne
        omega
      omega
  exact ⟨hdone, (tapeState_basicInv D w y Ncap le_rfl).2.2.2.2.2.2.2.2.1 hdone⟩
noncomputable def tapeActiveVert {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (w : Fin (batchLen n δ₀ (m.1 + 1)) → Bool)
    {N : ℕ} (y : Fin N → Fin n) (i : Fin N) : Option (freshDomain D) :=
  match hq : (tapeState D w y i.1 (le_of_lt i.isLt)).queue with
  | [] => none
  | v :: _ =>
    have hvF := ((tapeState_basicInv D w y i.1 (le_of_lt i.isLt)).2.2.2.2.2.1 v (by rw [hq]; simp)).1
    have hU := (tapeState_basicInv D w y i.1 (le_of_lt i.isLt)).2.2.1
    have hf := Finset.mem_filter.mp hvF
    some ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hf.2.1, fun h => hf.2.2 (hU h)⟩⟩
lemma tapeActiveVert_eq_none {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (w : Fin (batchLen n δ₀ (m.1 + 1)) → Bool)
    {N : ℕ} (y : Fin N → Fin n) (i : Fin N)
    (hq : (tapeState D w y i.1 (le_of_lt i.isLt)).queue = []) :
    tapeActiveVert D w y i = none := by
  unfold tapeActiveVert
  split
  · rfl
  · rename_i v rest hq'
    rw [hq] at hq'; cases hq'
lemma tapeActiveVert_eq_some {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (w : Fin (batchLen n δ₀ (m.1 + 1)) → Bool)
    {N : ℕ} (y : Fin N → Fin n) (i : Fin N) {v : (freshDomain D)} {rest : List (Fin n)}
    (hq : (tapeState D w y i.1 (le_of_lt i.isLt)).queue = v.1 :: rest) :
    tapeActiveVert D w y i = some v := by
  unfold tapeActiveVert
  split
  · rename_i hq'
    rw [hq] at hq'; cases hq'
  · rename_i v' rest' hq'
    rw [hq] at hq'
    have hv : v' = v.1 := (List.cons.inj hq').1.symm
    exact congrArg some (Subtype.ext hv)
lemma tapeActiveVert_inj {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (w : Fin (batchLen n δ₀ (m.1 + 1)) → Bool)
    {N : ℕ} (y : Fin N → Fin n) {i j : Fin N} {v : (freshDomain D)}
    (hi : tapeActiveVert D w y i = some v) (hj : tapeActiveVert D w y j = some v) :
    i = j := by
  by_contra hne
  have hlt_contra : ∀ {a b : Fin N}, a < b →
      tapeActiveVert D w y a = some v → tapeActiveVert D w y b = some v → False := by
    intro a b hab ha hb
    unfold tapeActiveVert at ha hb
    split at ha
    · cases ha
    · rename_i v1 rest1 hq1
      have hv1 : v1 = v.1 := congrArg Subtype.val (Option.some.inj ha)
      subst hv1
      split at hb
      · cases hb
      · rename_i v2 rest2 hq2
        have hv2 : v2 = v.1 := congrArg Subtype.val (Option.some.inj hb)
        subst hv2
        have hstep_some : (tapeState D w y (a.1 + 1) (Nat.succ_le_of_lt a.isLt)).revMap v.1 = some (y a) := by
          simp only [tapeState, tapeStep, hq1]
          cases rest1 with
          | nil => rw [advanceToNextReveal_revMap]; simp
          | cons _ _ => simp
        have hb_some := tapeState_revMap_mono D w y (Nat.succ_le_of_lt hab) (le_of_lt b.isLt) hstep_some
        have hb_none : (tapeState D w y b.1 (le_of_lt b.isLt)).revMap v.1 = none :=
          ((tapeState_basicInv D w y b.1 (le_of_lt b.isLt)).2.2.2.2.2.1 v.1 (by rw [hq2]; simp)).2
        rw [hb_none] at hb_some
        cases hb_some
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hlt_contra hlt hi hj
  · exact hlt_contra hgt hj hi
noncomputable def tapeRunFromY {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (w : Fin (batchLen n δ₀ (m.1 + 1)) → Bool)
    {N : ℕ} (Y_t : (freshDomain D) → Fin n) (ξ : Fin N → Fin n) :
    ∀ (k : ℕ) (hk : k ≤ N), { p : TapeState n × (Fin k → Fin n) // tapeBasicInv D w p.1 }
  | 0, _ =>
    ⟨(tapeInit D w, Fin.elim0),
      advanceToNextReveal_basicInv D w _ 0 D.val.2.2.1 D.val.2.2.2 (fun _ => none)
        (by omega) le_rfl Finset.Subset.rfl (fun _ h => absurd rfl h) (fun _ h => absurd rfl h)⟩
  | k + 1, hk =>
    let prev := tapeRunFromY D w Y_t ξ k (Nat.le_of_succ_le hk)
    let st := prev.1.1
    let pref := prev.1.2
    let yk : Fin n :=
      match hq : st.queue with
      | [] => ξ ⟨k, hk⟩
      | v :: _ =>
        have hvF := (prev.2.2.2.2.2.2.1 v (by rw [hq]; simp)).1
        have hU := prev.2.2.2.1
        have hf := Finset.mem_filter.mp hvF
        Y_t ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hf.2.1, fun h => hf.2.2 (hU h)⟩⟩
    ⟨(tapeStep D w st yk, Fin.snoc pref yk), tapeStep_basicInv D w prev.2 yk⟩
noncomputable def tapeOf {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (w : Fin (batchLen n δ₀ (m.1 + 1)) → Bool)
    {N : ℕ} (Y_t : (freshDomain D) → Fin n) (ξ : Fin N → Fin n) : Fin N → Fin n :=
  (tapeRunFromY D w Y_t ξ N le_rfl).1.2
lemma tapeRunFromY_prefix_agree {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (w : Fin (batchLen n δ₀ (m.1 + 1)) → Bool)
    {N : ℕ} (Y_t : (freshDomain D) → Fin n) (ξ : Fin N → Fin n) :
    ∀ (k : ℕ) (hk : k ≤ N) (j : Fin k),
      (tapeRunFromY D w Y_t ξ k hk).1.2 j = tapeOf D w Y_t ξ ⟨j.1, lt_of_lt_of_le j.isLt hk⟩ := by
  have hstep : ∀ (a b : ℕ) (hab : a ≤ b) (hb : b ≤ N) (j : Fin a),
      (tapeRunFromY D w Y_t ξ a (le_trans hab hb)).1.2 j =
        (tapeRunFromY D w Y_t ξ b hb).1.2 ⟨j.1, lt_of_lt_of_le j.isLt hab⟩ := by
    intro a b hab hb j
    induction b with
    | zero => exact absurd j.isLt (by omega)
    | succ b ih =>
      by_cases hEq : a = b + 1
      · subst hEq; rfl
      · have hab' : a ≤ b := by omega
        have hprev := ih hab' (Nat.le_of_succ_le hb)
        rw [hprev]
        simp only [tapeRunFromY]
        have hcast : (⟨j.1, lt_of_lt_of_le j.isLt hab⟩ : Fin (b + 1)) =
            (⟨j.1, lt_of_lt_of_le j.isLt hab'⟩ : Fin b).castSucc := rfl
        rw [hcast, Fin.snoc_castSucc]
  intro k hk j
  exact hstep k N hk le_rfl j
lemma tapeState_tapeOf_eq {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (w : Fin (batchLen n δ₀ (m.1 + 1)) → Bool)
    {N : ℕ} (Y_t : (freshDomain D) → Fin n) (ξ : Fin N → Fin n) :
    ∀ (k : ℕ) (hk : k ≤ N),
      tapeState D w (tapeOf D w Y_t ξ) k hk = (tapeRunFromY D w Y_t ξ k hk).1.1
  | 0, _ => rfl
  | k + 1, hk => by
    have ih := tapeState_tapeOf_eq D w Y_t ξ k (Nat.le_of_succ_le hk)
    have hlast : tapeOf D w Y_t ξ ⟨k, hk⟩ = (tapeRunFromY D w Y_t ξ (k + 1) hk).1.2 (Fin.last k) := by
      exact (tapeRunFromY_prefix_agree D w Y_t ξ (k + 1) hk (Fin.last k)).symm
    simp only [tapeState, ih, hlast]
    simp only [tapeRunFromY, Fin.snoc_last]
lemma tapeOf_apply {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (w : Fin (batchLen n δ₀ (m.1 + 1)) → Bool)
    {N : ℕ} (Y_t : (freshDomain D) → Fin n) (ξ : Fin N → Fin n) (i : Fin N) :
    tapeOf D w Y_t ξ i =
      match tapeActiveVert D w (tapeOf D w Y_t ξ) i with
      | some v => Y_t v
      | none => ξ i := by
  have h1 : tapeOf D w Y_t ξ i =
      (tapeRunFromY D w Y_t ξ (i.1 + 1) (Nat.succ_le_of_lt i.isLt)).1.2 (Fin.last i.1) :=
    (tapeRunFromY_prefix_agree D w Y_t ξ (i.1 + 1) (Nat.succ_le_of_lt i.isLt) (Fin.last i.1)).symm
  rw [h1]
  simp only [tapeRunFromY, Fin.snoc_last]
  have hst := tapeState_tapeOf_eq D w Y_t ξ i.1 (le_of_lt i.isLt)
  split
  · rename_i hq
    have hq' : (tapeState D w (tapeOf D w Y_t ξ) i.1 (le_of_lt i.isLt)).queue = [] := by
      rw [hst]; exact hq
    rw [tapeActiveVert_eq_none D w _ i hq']
  · rename_i v rest hq
    have hq' : (tapeState D w (tapeOf D w Y_t ξ) i.1 (le_of_lt i.isLt)).queue = v :: rest := by
      rw [hst]; exact hq
    have hvF := ((tapeState_basicInv D w (tapeOf D w Y_t ξ) i.1 (le_of_lt i.isLt)).2.2.2.2.2.1 v
      (by rw [hq']; simp)).1
    have hU := (tapeState_basicInv D w (tapeOf D w Y_t ξ) i.1 (le_of_lt i.isLt)).2.2.1
    have hf := Finset.mem_filter.mp hvF
    let vR : (freshDomain D) := ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hf.2.1, fun h => hf.2.2 (hU h)⟩⟩
    rw [tapeActiveVert_eq_some D w _ i (v := vR) hq']
noncomputable def tapeEquivFwd {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (w : Fin (batchLen n δ₀ (m.1 + 1)) → Bool)
    (N : ℕ) (p : ((freshDomain D) → Fin n) × (Fin N → Fin n)) :
    (Fin N → Fin n) × ((freshDomain D) → Fin n) :=
  open Classical in
  let y := tapeOf D w p.1 p.2
  (y, fun v =>
    if h : ∃ i : Fin N, tapeActiveVert D w y i = some v then p.2 (Classical.choose h) else p.1 v)
noncomputable def tapeEquivInv {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (w : Fin (batchLen n δ₀ (m.1 + 1)) → Bool)
    (N : ℕ) (q : (Fin N → Fin n) × ((freshDomain D) → Fin n)) :
    ((freshDomain D) → Fin n) × (Fin N → Fin n) :=
  open Classical in
  (fun v =>
    if h : ∃ i : Fin N, tapeActiveVert D w q.1 i = some v then q.1 (Classical.choose h) else q.2 v,
   fun i =>
    match tapeActiveVert D w q.1 i with
    | some v => q.2 v
    | none => q.1 i)
lemma tapeEquiv_left_inv {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (w : Fin (batchLen n δ₀ (m.1 + 1)) → Bool) (N : ℕ)
    (p : ((freshDomain D) → Fin n) × (Fin N → Fin n)) :
    tapeEquivInv D w N (tapeEquivFwd D w N p) = p := by
  classical
  rcases p with ⟨Y_t, ξ⟩
  unfold tapeEquivInv tapeEquivFwd
  dsimp only
  set y := tapeOf D w Y_t ξ
  apply Prod.ext
  · funext v
    by_cases h : ∃ i : Fin N, tapeActiveVert D w y i = some v
    · simp only [h, ↓reduceDIte]
      have hspec := Classical.choose_spec h
      have happ := tapeOf_apply D w Y_t ξ (Classical.choose h)
      change y (Classical.choose h) = _ at happ
      rw [hspec] at happ
      exact happ
    · simp only [h, ↓reduceDIte]
  · funext i
    dsimp only
    cases hact : tapeActiveVert D w y i with
    | none =>
      have happ := tapeOf_apply D w Y_t ξ i
      change y i = _ at happ
      rw [hact] at happ
      exact happ
    | some v =>
      have hex : ∃ j : Fin N, tapeActiveVert D w y j = some v := ⟨i, hact⟩
      simp only [hex, ↓reduceDIte]
      have huniq : Classical.choose hex = i :=
        tapeActiveVert_inj D w y (Classical.choose_spec hex) hact
      rw [huniq]
lemma tapeEquiv_right_inv {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (w : Fin (batchLen n δ₀ (m.1 + 1)) → Bool) (N : ℕ)
    (q : (Fin N → Fin n) × ((freshDomain D) → Fin n)) :
    tapeEquivFwd D w N (tapeEquivInv D w N q) = q := by
  classical
  rcases q with ⟨y, Z⟩
  set Y_t := (tapeEquivInv D w N (y, Z)).1
  set ξ := (tapeEquivInv D w N (y, Z)).2
  have hprefix : ∀ (k : ℕ) (hk : k ≤ N),
      (tapeRunFromY D w Y_t ξ k hk).1.1 = tapeState D w y k hk ∧
      ∀ j : Fin k, (tapeRunFromY D w Y_t ξ k hk).1.2 j = y ⟨j.1, lt_of_lt_of_le j.isLt hk⟩ := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨rfl, fun j => Fin.elim0 j⟩
    | succ k ih =>
      intro hk
      obtain ⟨ihst, ihpref⟩ := ih (Nat.le_of_succ_le hk)
      have hyk : (tapeRunFromY D w Y_t ξ (k + 1) hk).1.2 (Fin.last k) = y ⟨k, hk⟩ := by
        simp only [tapeRunFromY, Fin.snoc_last]
        split
        · rename_i hq
          have hq' : (tapeState D w y k (Nat.le_of_succ_le hk)).queue = [] := by
            rw [← ihst]; exact hq
          have hact : tapeActiveVert D w y ⟨k, hk⟩ = none :=
            tapeActiveVert_eq_none D w y ⟨k, hk⟩ hq'
          change ξ ⟨k, hk⟩ = y ⟨k, hk⟩
          dsimp only [ξ, tapeEquivInv]
          rw [hact]
        · rename_i v rest hq
          have hq' : (tapeState D w y k (Nat.le_of_succ_le hk)).queue = v :: rest := by
            rw [← ihst]; exact hq
          have hvF := ((tapeState_basicInv D w y k (Nat.le_of_succ_le hk)).2.2.2.2.2.1 v (by rw [hq']; simp)).1
          have hU := (tapeState_basicInv D w y k (Nat.le_of_succ_le hk)).2.2.1
          have hf := Finset.mem_filter.mp hvF
          let vR : (freshDomain D) := ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hf.2.1, fun h => hf.2.2 (hU h)⟩⟩
          have hact : tapeActiveVert D w y ⟨k, hk⟩ = some vR :=
            tapeActiveVert_eq_some D w y ⟨k, hk⟩ (v := vR) hq'
          change Y_t vR = y ⟨k, hk⟩
          have hex : ∃ i : Fin N, tapeActiveVert D w y i = some vR := ⟨⟨k, hk⟩, hact⟩
          simp only [Y_t, tapeEquivInv, hex, ↓reduceDIte]
          have huniq : Classical.choose hex = ⟨k, hk⟩ :=
            tapeActiveVert_inj D w y (Classical.choose_spec hex) hact
          rw [huniq]
      refine ⟨?_, ?_⟩
      · have hstep_eq : (tapeRunFromY D w Y_t ξ (k + 1) hk).1.1 =
            tapeStep D w (tapeRunFromY D w Y_t ξ k (Nat.le_of_succ_le hk)).1.1
              ((tapeRunFromY D w Y_t ξ (k + 1) hk).1.2 (Fin.last k)) := by
          simp [tapeRunFromY, Fin.snoc_last]
        rw [hstep_eq, ihst, hyk]
        rfl
      · intro j
        refine Fin.lastCases ?_ ?_ j
        · exact hyk
        · intro j'
          have hsnoc : (tapeRunFromY D w Y_t ξ (k + 1) hk).1.2 j'.castSucc =
              (tapeRunFromY D w Y_t ξ k (Nat.le_of_succ_le hk)).1.2 j' := by
            simp [tapeRunFromY, Fin.snoc_castSucc]
          rw [hsnoc]
          exact ihpref j'
  have hy_eq : tapeOf D w Y_t ξ = y := by
    funext i
    exact (hprefix N le_rfl).2 i
  unfold tapeEquivFwd
  dsimp only
  change (tapeOf D w Y_t ξ,
    fun v => if h : ∃ i : Fin N, tapeActiveVert D w (tapeOf D w Y_t ξ) i = some v
      then ξ (Classical.choose h) else Y_t v) = (y, Z)
  apply Prod.ext
  · exact hy_eq
  · funext v
    dsimp only
    rw [hy_eq]
    by_cases h : ∃ i : Fin N, tapeActiveVert D w y i = some v
    · rw [dif_pos h]
      have hspec := Classical.choose_spec h
      change ξ (Classical.choose h) = Z v
      dsimp only [ξ, tapeEquivInv]
      rw [hspec]
    · rw [dif_neg h]
      change Y_t v = Z v
      dsimp only [Y_t, tapeEquivInv]
      rw [dif_neg h]
noncomputable def tapeEquiv {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (w : Fin (batchLen n δ₀ (m.1 + 1)) → Bool) (N : ℕ) :
    (((freshDomain D) → Fin n) × (Fin N → Fin n)) ≃ ((Fin N → Fin n) × ((freshDomain D) → Fin n)) where
  toFun := tapeEquivFwd D w N
  invFun := tapeEquivInv D w N
  left_inv := tapeEquiv_left_inv D w N
  right_inv := tapeEquiv_right_inv D w N
lemma pi_uniform_weight {α : Type} [Fintype α] [DecidableEq α] {n : ℕ} [NeZero n]
    (x : α → Fin n) :
    (productLaw (fun _ : α => unif (Ω := Fin n))).val x =
      ((n : ℝ) ^ (Fintype.card α))⁻¹ := by
  simp [productLaw, unif]
lemma tapeOf_expect_eq {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (w : Fin (batchLen n δ₀ (m.1 + 1)) → Bool) (N : ℕ)
    (f : (Fin N → Fin n) → ℝ) :
    mean (independent (productLaw (fun _ : (freshDomain D) => unif (Ω := Fin n)))
      (productLaw (fun _ : Fin N => unif (Ω := Fin n))))
      (fun p => f (tapeOf D w p.1 p.2)) =
    mean (productLaw (fun _ : Fin N => unif (Ω := Fin n))) f := by
  set PY := productLaw (fun _ : (freshDomain D) => unif (Ω := Fin n))
  set Pξ := productLaw (fun _ : Fin N => unif (Ω := Fin n))
  have h1 : mean (independent PY Pξ) (fun p => f (tapeOf D w p.1 p.2)) =
      mean (independent Pξ PY) (fun q => f q.1) := by
    unfold mean independent
    dsimp only
    have hcomp := Equiv.sum_comp (tapeEquiv D w N) (fun q =>
      Pξ.val q.1 * PY.val q.2 * f q.1)
    rw [← hcomp]
    apply Finset.sum_congr rfl
    intro p _
    have hwt : PY.val p.1 * Pξ.val p.2 =
        Pξ.val (tapeEquiv D w N p).1 * PY.val (tapeEquiv D w N p).2 := by
      simp only [PY, Pξ, pi_uniform_weight]; ring
    rw [hwt]
    rfl
  rw [h1]
  have h2 := FinProb.expect_prod_eq_mul Pξ PY f (fun _ => 1)
  simpa [FinProb.expect_const] using h2
lemma tapeOf_prob_eq {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (w : Fin (batchLen n δ₀ (m.1 + 1)) → Bool) (N : ℕ)
    (E : (Fin N → Fin n) → Prop) :
    mass (independent (productLaw (fun _ : (freshDomain D) => unif (Ω := Fin n)))
      (productLaw (fun _ : Fin N => unif (Ω := Fin n))))
      (fun p => E (tapeOf D w p.1 p.2)) =
    mass (productLaw (fun _ : Fin N => unif (Ω := Fin n))) E := by
  classical
  rw [FinProb.prob_eq_expect_indicator, FinProb.prob_eq_expect_indicator]
  exact tapeOf_expect_eq D w N (fun y => if E y then 1 else 0)
def tapeMatchInv {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (w : Fin (batchLen n δ₀ (m.1 + 1)) → Bool)
    (Y_t : (freshDomain D) → Fin n) (st : TapeState n) : Prop :=
  let A_t := patchDFA D.val.1 (freshDomain D) Y_t
  let wL := List.ofFn w
  st.t ≤ batchLen n δ₀ (m.1 + 1) ∧
  st.S = detStateAt A_t D.val.2.1 D.val.2.2.1 D.val.2.2.2 wL st.t ∧
  st.U = detRevAt A_t D.val.2.1 D.val.2.2.1 D.val.2.2.2 wL st.t ∧
  (∀ v z, st.revMap v = some z → v ∈ (freshDomain D) ∧ z = A_t true v) ∧
  (∀ v ∈ st.U \ D.val.2.2.2, st.revMap v = some (A_t true v)) ∧
  (∀ v ∈ freshAt A_t D.val.2.1 D.val.2.2.1 D.val.2.2.2 wL st.t,
    v ∉ st.queue → st.queue ≠ [] → st.revMap v = some (A_t true v))
lemma tapeStepB_eq_patchDFA {n : ℕ} {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (Y_t : (freshDomain D) → Fin n)
    (revMap : Fin n → Option (Fin n)) (S U : Finset (Fin n))
    (hrev_val : ∀ v z, revMap v = some z → v ∈ (freshDomain D) ∧ z = patchDFA D.val.1 (freshDomain D) Y_t true v)
    (hrev_U : ∀ v ∈ U \ D.val.2.2.2, revMap v = some (patchDFA D.val.1 (freshDomain D) Y_t true v))
    (hrev_F : ∀ v ∈ freshRedSet D.val.2.1 S U, revMap v = some (patchDFA D.val.1 (freshDomain D) Y_t true v)) :
    ∀ x ∈ S, tapeStepB D revMap x = patchDFA D.val.1 (freshDomain D) Y_t true x := by
  intro x hx
  unfold tapeStepB
  cases hrm : revMap x with
  | some z => exact (hrev_val x z hrm).2
  | none =>
    by_cases hR : x ∈ (freshDomain D)
    · have hRf := Finset.mem_filter.mp hR
      by_cases hxU : x ∈ U
      · have := hrev_U x (Finset.mem_sdiff.mpr ⟨hxU, hRf.2.2⟩)
        rw [hrm] at this; cases this
      · have := hrev_F x (Finset.mem_filter.mpr ⟨hx, hRf.2.1, hxU⟩)
        rw [hrm] at this; cases this
    · simp [patchDFA, hR]
lemma advanceToNextReveal_matchInv {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (w : Fin (batchLen n δ₀ (m.1 + 1)) → Bool)
    (Y_t : (freshDomain D) → Fin n) :
    ∀ (rem t : ℕ) (S U : Finset (Fin n)) (revMap : Fin n → Option (Fin n)),
      rem + t = batchLen n δ₀ (m.1 + 1) →
      S = detStateAt (patchDFA D.val.1 (freshDomain D) Y_t) D.val.2.1 D.val.2.2.1 D.val.2.2.2 (List.ofFn w) t →
      U = detRevAt (patchDFA D.val.1 (freshDomain D) Y_t) D.val.2.1 D.val.2.2.1 D.val.2.2.2 (List.ofFn w) t →
      (∀ v z, revMap v = some z → v ∈ (freshDomain D) ∧ z = patchDFA D.val.1 (freshDomain D) Y_t true v) →
      (∀ v ∈ U \ D.val.2.2.2, revMap v = some (patchDFA D.val.1 (freshDomain D) Y_t true v)) →
      tapeMatchInv D w Y_t (advanceToNextReveal D w rem t S U revMap)
  | 0, t, S, U, revMap, hsum, hS, hU, hval, hrevU => by
    dsimp only [advanceToNextReveal, tapeMatchInv]
    refine ⟨by omega, hS, hU, hval, hrevU, fun _ _ _ hne => absurd rfl hne⟩
  | rem + 1, t, S, U, revMap, hsum, hS, hU, hval, hrevU => by
    have ht : t < batchLen n δ₀ (m.1 + 1) := by omega
    have htL : t < (List.ofFn w).length := by simpa [List.length_ofFn] using ht
    let A_t := patchDFA D.val.1 (freshDomain D) Y_t
    let wL := List.ofFn w
    unfold advanceToNextReveal
    simp only [ht, ↓reduceDIte]
    by_cases hwf : w ⟨t, ht⟩ = false
    · simp only [hwf, ↓reduceIte]
      have hwget : wL[t] = false := by simp [wL, hwf]
      have hS' : S.image (D.val.1 false) = detStateAt A_t D.val.2.1 D.val.2.2.1 D.val.2.2.2 wL (t + 1) := by
        rw [detStateAt_succ A_t D.val.2.1 D.val.2.2.1 D.val.2.2.2 wL htL, hwget, ← hS]
        rfl
      have hU' : U = detRevAt A_t D.val.2.1 D.val.2.2.1 D.val.2.2.2 wL (t + 1) := by
        rw [detRevAt_succ A_t D.val.2.1 D.val.2.2.1 D.val.2.2.2 wL htL, hwget, ← hU]
        simp
      exact advanceToNextReveal_matchInv D w Y_t rem (t + 1) _ _ revMap (by omega) hS' hU' hval hrevU
    · have hwt : w ⟨t, ht⟩ = true := Bool.eq_true_of_not_eq_false hwf
      simp only [hwt, Bool.true_eq_false, ↓reduceIte]
      have hwget : wL[t] = true := by simp [wL, hwt]
      cases hF : (freshRedSet D.val.2.1 S U).sort (· ≤ ·) with
      | nil =>
        have hFempty : freshRedSet D.val.2.1 S U = ∅ := by
          apply Finset.card_eq_zero.mp
          rw [← Finset.length_sort (· ≤ ·), hF]; rfl
        have hstepB : ∀ x ∈ S, tapeStepB D revMap x = A_t true x :=
          tapeStepB_eq_patchDFA D Y_t revMap S U hval hrevU (by rw [hFempty]; simp)
        have hS' : S.image (tapeStepB D revMap) = detStateAt A_t D.val.2.1 D.val.2.2.1 D.val.2.2.2 wL (t + 1) := by
          rw [detStateAt_succ A_t D.val.2.1 D.val.2.2.1 D.val.2.2.2 wL htL, hwget, ← hS]
          exact Finset.image_congr hstepB
        have hU_eq : U ∪ S.filter (fun v => D.val.2.1 v = false) = U := by
          apply Finset.union_eq_left.mpr
          intro v hv
          rw [Finset.mem_filter] at hv
          by_contra hvU
          have : v ∈ freshRedSet D.val.2.1 S U := Finset.mem_filter.mpr ⟨hv.1, hv.2, hvU⟩
          rw [hFempty] at this; exact Finset.notMem_empty v this
        have hU' : U ∪ S.filter (fun v => D.val.2.1 v = false) = detRevAt A_t D.val.2.1 D.val.2.2.1 D.val.2.2.2 wL (t + 1) := by
          rw [detRevAt_succ A_t D.val.2.1 D.val.2.2.1 D.val.2.2.2 wL htL, hwget, ← hS, ← hU]
          simp
        exact advanceToNextReveal_matchInv D w Y_t rem (t + 1) _ _ revMap (by omega) hS' hU' hval
          (by rw [hU_eq]; exact hrevU)
      | cons v rest =>
        dsimp only [tapeMatchInv]
        refine ⟨le_of_lt ht, hS, hU, hval, hrevU, fun u hu hnot _ => ?_⟩
        exfalso
        apply hnot
        rw [← hF, Finset.mem_sort]
        simpa [freshAt, hS, hU] using hu
lemma tapeState_tapeOf_matchInv {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (w : Fin (batchLen n δ₀ (m.1 + 1)) → Bool)
    {N : ℕ} (Y_t : (freshDomain D) → Fin n) (ξ : Fin N → Fin n) :
    ∀ (k : ℕ) (hk : k ≤ N),
      tapeMatchInv D w Y_t (tapeState D w (tapeOf D w Y_t ξ) k hk)
  | 0, _ =>
    advanceToNextReveal_matchInv D w Y_t _ 0 D.val.2.2.1 D.val.2.2.2 (fun _ => none) (by omega)
      (by simp [detStateAt, detRun]) (by simp [detRevAt, detRun])
      (fun _ _ h => by cases h) (fun v hv => by simp at hv)
  | k + 1, hk => by
    set y := tapeOf D w Y_t ξ
    set A_t := patchDFA D.val.1 (freshDomain D) Y_t
    set wL := List.ofFn w
    have hprev := tapeState_tapeOf_matchInv D w Y_t ξ k (Nat.le_of_succ_le hk)
    have hbinv := tapeState_basicInv D w y k (Nat.le_of_succ_le hk)
    obtain ⟨ht_le, hS, hU, hval, hrevU, hrevF⟩ := hprev
    let st := tapeState D w y k (Nat.le_of_succ_le hk)
    change tapeMatchInv D w Y_t (tapeStep D w st (y ⟨k, hk⟩))
    cases hqu : st.queue with
    | nil =>
      simp only [tapeStep, hqu]
      exact ⟨ht_le, hS, hU, hval, hrevU, fun _ _ _ hne => absurd hqu hne⟩
    | cons v rest =>
      have hvF : v ∈ freshRedSet D.val.2.1 st.S st.U :=
        (hbinv.2.2.2.2.2.1 v (by rw [hqu]; simp)).1
      have hU0 : D.val.2.2.2 ⊆ st.U := hbinv.2.2.1
      have hvf := Finset.mem_filter.mp hvF
      let vR : (freshDomain D) := ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hvf.2.1, fun h => hvf.2.2 (hU0 h)⟩⟩
      have hact : tapeActiveVert D w y ⟨k, hk⟩ = some vR :=
        tapeActiveVert_eq_some D w y ⟨k, hk⟩ (v := vR) hqu
      have hyk_eq : y ⟨k, hk⟩ = A_t true v := by
        have happ := tapeOf_apply D w Y_t ξ ⟨k, hk⟩
        change y ⟨k, hk⟩ = _ at happ
        rw [hact] at happ
        rw [happ]
        have hvR : v ∈ (freshDomain D) := vR.2
        simp [A_t, patchDFA, hvR, vR]
      have hval' : ∀ u z, Function.update st.revMap v (some (y ⟨k, hk⟩)) u = some z →
          u ∈ (freshDomain D) ∧ z = A_t true u := by
        intro u z huz
        by_cases huv : u = v
        · subst huv
          rw [Function.update_self] at huz
          exact ⟨vR.2, (Option.some.inj huz).symm.trans hyk_eq⟩
        · rw [Function.update_of_ne huv] at huz
          exact hval u z huz
      cases rest with
      | nil =>
        simp only [tapeStep, hqu]
        obtain ⟨ht_lt, hwt⟩ := hbinv.2.2.2.2.2.2.2.2.2 (by rw [hqu]; simp)
        have htL : st.t < wL.length := by simpa [wL, List.length_ofFn] using ht_lt
        have hwget : wL[st.t] = true := by rw [List.getElem_ofFn]; exact hwt
        have hrevF' : ∀ u ∈ freshRedSet D.val.2.1 st.S st.U,
            Function.update st.revMap v (some (y ⟨k, hk⟩)) u = some (A_t true u) := by
          intro u hu
          by_cases huv : u = v
          · subst huv; rw [Function.update_self, hyk_eq]
          · rw [Function.update_of_ne huv]
            apply hrevF u (by simpa [freshAt, ← hS, ← hU] using hu)
            · rw [hqu]; simp [huv]
            · rw [hqu]; simp
        have hrevU' : ∀ u ∈ st.U \ D.val.2.2.2,
            Function.update st.revMap v (some (y ⟨k, hk⟩)) u = some (A_t true u) := by
          intro u hu
          have huv : u ≠ v := fun h => hvf.2.2 (h ▸ (Finset.mem_sdiff.mp hu).1)
          rw [Function.update_of_ne huv]
          exact hrevU u hu
        have hstepB : ∀ x ∈ st.S,
            tapeStepB D (Function.update st.revMap v (some (y ⟨k, hk⟩))) x = A_t true x :=
          tapeStepB_eq_patchDFA D Y_t _ st.S st.U hval' hrevU' hrevF'
        have hS' : st.S.image (tapeStepB D (Function.update st.revMap v (some (y ⟨k, hk⟩)))) =
            detStateAt A_t D.val.2.1 D.val.2.2.1 D.val.2.2.2 wL (st.t + 1) := by
          rw [detStateAt_succ A_t D.val.2.1 D.val.2.2.1 D.val.2.2.2 wL htL, hwget, ← hS]
          exact Finset.image_congr hstepB
        have hU' : st.U ∪ st.S.filter (fun u => D.val.2.1 u = false) =
            detRevAt A_t D.val.2.1 D.val.2.2.1 D.val.2.2.2 wL (st.t + 1) := by
          rw [detRevAt_succ A_t D.val.2.1 D.val.2.2.1 D.val.2.2.2 wL htL, hwget, ← hS, ← hU]
          simp only [↓reduceIte]; rfl
        have ht_lt' : st.t < batchLen n δ₀ (m.1 + 1) := ht_lt
        apply advanceToNextReveal_matchInv D w Y_t _ (st.t + 1) _ _ _ (by omega) hS' hU' hval'
        intro u hu
        rw [Finset.mem_sdiff, Finset.mem_union, Finset.mem_filter] at hu
        rcases hu.1 with huU | ⟨huS, huχ⟩
        · exact hrevU' u (Finset.mem_sdiff.mpr ⟨huU, hu.2⟩)
        · by_cases huU : u ∈ st.U
          · exact hrevU' u (Finset.mem_sdiff.mpr ⟨huU, hu.2⟩)
          · exact hrevF' u (Finset.mem_filter.mpr ⟨huS, huχ, huU⟩)
      | cons v2 rest2 =>
        simp only [tapeStep, hqu]
        dsimp only [tapeMatchInv]
        refine ⟨ht_le, hS, hU, hval', ?_, ?_⟩
        · intro u hu
          have huv : u ≠ v := fun h => hvf.2.2 (h ▸ (Finset.mem_sdiff.mp hu).1)
          rw [Function.update_of_ne huv]
          exact hrevU u hu
        · intro u hu hnot _
          by_cases huv : u = v
          · subst huv; rw [Function.update_self, hyk_eq]
          · rw [Function.update_of_ne huv]
            apply hrevF u hu
            · rw [hqu]; intro hmem
              rcases List.mem_cons.mp hmem with rfl | htail
              · exact huv rfl
              · exact hnot htail
            · rw [hqu]; simp
lemma tapeOf_active_spec {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (w : Fin (batchLen n δ₀ (m.1 + 1)) → Bool)
    {N : ℕ} (Y_t : (freshDomain D) → Fin n) (ξ : Fin N → Fin n) (i : Fin N) (v : (freshDomain D))
    (hact : tapeActiveVert D w (tapeOf D w Y_t ξ) i = some v) :
    let y := tapeOf D w Y_t ξ
    let st := tapeState D w y i.1 (le_of_lt i.isLt)
    let A_t := patchDFA D.val.1 (freshDomain D) Y_t
    let wL := List.ofFn w
    st.t < batchLen n δ₀ (m.1 + 1) ∧
    wL[st.t]? = some true ∧
    v.1 ∈ freshAt A_t D.val.2.1 D.val.2.2.1 D.val.2.2.2 wL st.t ∧
    detRevTime A_t D.val.2.1 D.val.2.2.1 D.val.2.2.2 wL v.1 = st.t ∧
    y i = A_t true v.1 := by
  let y := tapeOf D w Y_t ξ
  let st := tapeState D w y i.1 (le_of_lt i.isLt)
  let A_t := patchDFA D.val.1 (freshDomain D) Y_t
  let wL := List.ofFn w
  have hbinv := tapeState_basicInv D w y i.1 (le_of_lt i.isLt)
  have hminv := tapeState_tapeOf_matchInv D w Y_t ξ i.1 (le_of_lt i.isLt)
  have hact_orig : tapeActiveVert D w y i = some v := hact
  unfold tapeActiveVert at hact
  split at hact
  · cases hact
  · rename_i v0 rest hq
    have hv0 : v0 = v.1 := congrArg Subtype.val (Option.some.inj hact)
    subst hv0
    obtain ⟨ht_lt, hwt⟩ := hbinv.2.2.2.2.2.2.2.2.2 (by rw [hq]; simp)
    have htL : st.t < wL.length := by simpa [wL, List.length_ofFn] using ht_lt
    have hws : wL[st.t]? = some true := by
      rw [List.getElem?_eq_getElem htL]
      exact congrArg some (by rw [List.getElem_ofFn]; exact hwt)
    have hvF : v.1 ∈ freshAt A_t D.val.2.1 D.val.2.2.1 D.val.2.2.2 wL st.t := by
      have h1 := (hbinv.2.2.2.2.2.1 v.1 (by rw [hq]; simp)).1
      change v.1 ∈ freshRedSet D.val.2.1 st.S st.U at h1
      have hS_eq : st.S = detStateAt A_t D.val.2.1 D.val.2.2.1 D.val.2.2.2 wL st.t := hminv.2.1
      have hU_eq : st.U = detRevAt A_t D.val.2.1 D.val.2.2.1 D.val.2.2.2 wL st.t := hminv.2.2.1
      unfold freshAt
      rw [← hS_eq, ← hU_eq]
      exact h1
    have hrevT := detRevTime_eq_of_fresh A_t D.val.2.1 D.val.2.2.1 D.val.2.2.2 wL htL hws hvF
    have hyi : y i = A_t true v.1 := by
      have happ := tapeOf_apply D w Y_t ξ i
      change y i = _ at happ
      rw [hact_orig] at happ
      rw [happ]; simp [A_t, patchDFA, v.2]
    exact ⟨ht_lt, hws, hvF, hrevT, hyi⟩
lemma tapeOf_exists_active_of_fresh {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (w : Fin (batchLen n δ₀ (m.1 + 1)) → Bool)
    (Y_t : (freshDomain D) → Fin n) (ξ : Fin (batchLen n δ₀ (m.1 + 1) * D.val.2.2.1.card) → Fin n)
    {t : ℕ} (ht : t < batchLen n δ₀ (m.1 + 1)) {v : Fin n}
    (hwt : (List.ofFn w)[t]? = some true)
    (hvF : v ∈ freshAt (patchDFA D.val.1 (freshDomain D) Y_t) D.val.2.1 D.val.2.2.1 D.val.2.2.2 (List.ofFn w) t) :
    ∃ (i : Fin (batchLen n δ₀ (m.1 + 1) * D.val.2.2.1.card)) (vR : (freshDomain D)),
      vR.1 = v ∧
      tapeActiveVert D w (tapeOf D w Y_t ξ) i = some vR ∧
      (tapeState D w (tapeOf D w Y_t ξ) i.1 (le_of_lt i.isLt)).t = t ∧
      tapeOf D w Y_t ξ i = patchDFA D.val.1 (freshDomain D) Y_t true v := by
  let Ncap := batchLen n δ₀ (m.1 + 1) * D.val.2.2.1.card
  let y := tapeOf D w Y_t ξ
  let A_t := patchDFA D.val.1 (freshDomain D) Y_t
  let wL := List.ofFn w
  have hdone := tapeState_done_at_cap D w y
  have hminvN := tapeState_tapeOf_matchInv D w Y_t ξ Ncap le_rfl
  have hv_in_UN : v ∈ (tapeState D w y Ncap le_rfl).U \ D.val.2.2.2 := by
    rw [hminvN.2.2.1, hdone.2]
    exact (mem_detRevAt_sdiff_iff A_t D.val.2.1 D.val.2.2.1 D.val.2.2.2 wL (batchLen n δ₀ (m.1 + 1)) v).mpr
      ⟨t, ht, hwt, hvF⟩
  have hsomeN : (tapeState D w y Ncap le_rfl).revMap v = some (A_t true v) :=
    hminvN.2.2.2.2.1 v hv_in_UN
  have hnone0 : (tapeState D w y 0 (Nat.zero_le _)).revMap v = none := by
    simp [tapeState, tapeInit, advanceToNextReveal_revMap]
  have hex_change : ∀ (k : ℕ) (hk : k ≤ Ncap),
      (tapeState D w y k hk).revMap v ≠ none →
      ∃ i : Fin Ncap, i.1 < k ∧
        (tapeState D w y i.1 (le_of_lt i.isLt)).revMap v = none ∧
        (tapeState D w y (i.1 + 1) (Nat.succ_le_of_lt i.isLt)).revMap v ≠ none := by
    intro k
    induction k with
    | zero => intro _ hne; exact absurd hnone0 hne
    | succ k ih =>
      intro hk hne
      by_cases hprev : (tapeState D w y k (Nat.le_of_succ_le hk)).revMap v = none
      · exact ⟨⟨k, hk⟩, Nat.lt_succ_self k, hprev, hne⟩
      · obtain ⟨i, hik, h1, h2⟩ := ih (Nat.le_of_succ_le hk) hprev
        exact ⟨i, Nat.lt_succ_of_lt hik, h1, h2⟩
  obtain ⟨i, _, hi_none, hi_some⟩ := hex_change Ncap le_rfl (by rw [hsomeN]; simp)
  have hq_head : ∃ rest, (tapeState D w y i.1 (le_of_lt i.isLt)).queue = v :: rest := by
    cases hq : (tapeState D w y i.1 (le_of_lt i.isLt)).queue with
    | nil =>
      exfalso; apply hi_some
      simp [tapeState, tapeStep, hq, hi_none]
    | cons u rest =>
      by_cases huv : u = v
      · exact ⟨rest, by rw [huv]⟩
      · exfalso; apply hi_some
        simp only [tapeState, tapeStep, hq]
        cases rest with
        | nil => rw [advanceToNextReveal_revMap, Function.update_of_ne (Ne.symm huv)]; exact hi_none
        | cons _ _ => dsimp only; rw [Function.update_of_ne (Ne.symm huv)]; exact hi_none
  obtain ⟨rest, hq⟩ := hq_head
  have hvR_mem : v ∈ (freshDomain D) := by
    have h1 := ((tapeState_basicInv D w y i.1 (le_of_lt i.isLt)).2.2.2.2.2.1 v (by rw [hq]; simp)).1
    have hU := (tapeState_basicInv D w y i.1 (le_of_lt i.isLt)).2.2.1
    have hf := Finset.mem_filter.mp h1
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, hf.2.1, fun h => hf.2.2 (hU h)⟩
  let vR : (freshDomain D) := ⟨v, hvR_mem⟩
  have hact : tapeActiveVert D w y i = some vR :=
    tapeActiveVert_eq_some D w y i (v := vR) hq
  obtain ⟨_, hwi, hviF, _, hyi⟩ := tapeOf_active_spec D w Y_t ξ i vR hact
  have ht_eq : (tapeState D w y i.1 (le_of_lt i.isLt)).t = t :=
    freshAt_reveal_unique A_t D.val.2.1 D.val.2.2.1 D.val.2.2.2 wL hwi hviF hwt hvF
  exact ⟨i, vR, rfl, hact, ht_eq, hyi⟩
lemma uniform_pi_coord_prob {n N : ℕ} [NeZero n]
    (i : Fin N) (S : Finset (Fin n)) :
    mass (productLaw (fun _ : Fin N => unif (Ω := Fin n))) (fun y => y i ∈ S) =
      (S.card : ℝ) / (n : ℝ) := by
  classical
  let P := productLaw (fun _ : Fin N => unif (Ω := Fin n))
  let f : Fin N → Fin n → ℝ := fun k x => if k = i then (if x ∈ S then 1 else 0) else 1
  have hprod : ∀ y : Fin N → Fin n,
      (if y i ∈ S then (1 : ℝ) else 0) = ∏ k : Fin N, f k (y k) := by
    intro y
    rw [Finset.prod_eq_single i]
    · simp [f]
    · intro k _ hk; simp [f, hk]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hexp : mean P (fun y => if y i ∈ S then (1 : ℝ) else 0) =
      ∏ k : Fin N, mean (unif (Ω := Fin n)) (f k) := by
    conv_lhs =>
      arg 2; ext y; rw [hprod y]
    exact FinProb.expect_pi_prod _ f
  have hbridge : mass (productLaw (fun _ : Fin N => unif (Ω := Fin n))) (fun y => y i ∈ S) =
      mean P (fun y => if y i ∈ S then (1 : ℝ) else 0) := by
    rw [FinProb.prob_eq_expect_indicator]
    unfold mean
    apply Finset.sum_congr rfl; intro y _
    by_cases h : y i ∈ S <;> simp [h, P]
  rw [hbridge, hexp, Finset.prod_eq_single i]
  · simp only [f, ↓reduceIte, mean, unif, Fintype.card_fin]
    rw [← Finset.mul_sum, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
    ring
  · intro k _ hk
    simp only [f, hk, ↓reduceIte, FinProb.expect_const]
  · intro hi; exact absurd (Finset.mem_univ i) hi
lemma uniform_pi_pair_prob_le {n N : ℕ} [NeZero n]
    {i j : Fin N} (hij : i ≠ j) (R : Fin n → Fin n → Prop) {K : ℕ}
    (hK : open Classical in ∀ b : Fin n, (Finset.univ.filter (fun a => R a b)).card ≤ K) :
    mass (productLaw (fun _ : Fin N => unif (Ω := Fin n))) (fun y => R (y i) (y j)) ≤
      (K : ℝ) / (n : ℝ) := by
  classical
  let P := productLaw (fun _ : Fin N => unif (Ω := Fin n))
  rw [FinProb.prob_eq_expect_indicator]
  have hsum_ind : ∀ y : Fin N → Fin n,
      (if R (y i) (y j) then (1 : ℝ) else 0) =
        ∑ b : Fin n, (if y j = b then (1 : ℝ) else 0) * (if R (y i) b then (1 : ℝ) else 0) := by
    intro y
    rw [Finset.sum_eq_single (y j)]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · intro h; exact absurd (Finset.mem_univ (y j)) h
  have hexp_eq : mean P (fun y => if R (y i) (y j) then (1 : ℝ) else 0) =
      ∑ b : Fin n, mean P (fun y =>
        (if y j = b then (1 : ℝ) else 0) * (if R (y i) b then (1 : ℝ) else 0)) := by
    conv_lhs =>
      arg 2; ext y; rw [hsum_ind y]
    exact FinProb.expect_sum P Finset.univ _
  rw [hexp_eq]
  have hterm : ∀ b : Fin n,
      mean P (fun y => (if y j = b then (1 : ℝ) else 0) * (if R (y i) b then (1 : ℝ) else 0)) ≤
        (1 / (n : ℝ)) * ((K : ℝ) / (n : ℝ)) := by
    intro b
    let f : Fin N → Fin n → ℝ := fun k x =>
      if k = j then (if x = b then 1 else 0)
      else if k = i then (if R x b then 1 else 0)
      else 1
    have hprod : ∀ y : Fin N → Fin n,
        (if y j = b then (1 : ℝ) else 0) * (if R (y i) b then (1 : ℝ) else 0) =
          ∏ k : Fin N, f k (y k) := by
      intro y
      have hsplit : ∏ k : Fin N, f k (y k) =
          f j (y j) * ∏ k ∈ Finset.univ.erase j, f k (y k) :=
        (Finset.mul_prod_erase Finset.univ (fun k => f k (y k)) (Finset.mem_univ j)).symm
      rw [hsplit]
      have hi_mem : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩
      rw [Finset.prod_eq_single i]
      · simp [f, hij]
      · intro k hk hki
        have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
        simp [f, hkj, hki]
      · intro h; exact absurd hi_mem h
    have hexp_b : mean P (fun y =>
        (if y j = b then (1 : ℝ) else 0) * (if R (y i) b then (1 : ℝ) else 0)) =
        ∏ k : Fin N, mean (unif (Ω := Fin n)) (f k) := by
      conv_lhs => arg 2; ext y; rw [hprod y]
      exact FinProb.expect_pi_prod _ f
    rw [hexp_b]
    have hsplit : ∏ k : Fin N, mean (unif (Ω := Fin n)) (f k) =
        mean (unif (Ω := Fin n)) (f j) *
          ∏ k ∈ Finset.univ.erase j, mean (unif (Ω := Fin n)) (f k) :=
      (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)).symm
    rw [hsplit]
    have hi_mem : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩
    rw [Finset.prod_eq_single i]
    · have hj_val : mean (unif (Ω := Fin n)) (f j) = 1 / (n : ℝ) := by
        simp only [f, ↓reduceIte, mean, unif, Fintype.card_fin]
        rw [Finset.sum_eq_single b]
        · simp
        · intro x _ hxb; simp [hxb]
        · intro h; exact absurd (Finset.mem_univ b) h
      have hi_val : mean (unif (Ω := Fin n)) (f i) ≤ (K : ℝ) / (n : ℝ) := by
        simp only [f, hij, ↓reduceIte, mean, unif, Fintype.card_fin]
        rw [← Finset.mul_sum, Finset.sum_boole]
        have hcard : ((Finset.univ.filter (fun x : Fin n => R x b)).card : ℝ) ≤ (K : ℝ) := by
          exact_mod_cast hK b
        have hnn : (0 : ℝ) ≤ ((n : ℝ))⁻¹ := by positivity
        calc ((n : ℝ))⁻¹ * ((Finset.univ.filter (fun x : Fin n => R x b)).card : ℝ)
            ≤ ((n : ℝ))⁻¹ * (K : ℝ) := mul_le_mul_of_nonneg_left hcard hnn
          _ = (K : ℝ) / (n : ℝ) := by ring
      rw [hj_val]
      exact mul_le_mul_of_nonneg_left hi_val (by positivity)
    · intro k hk hki
      have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
      simp only [f, hkj, hki, ↓reduceIte, FinProb.expect_const]
    · intro h; exact absurd hi_mem h
  calc ∑ b : Fin n, mean P (fun y =>
          (if y j = b then (1 : ℝ) else 0) * (if R (y i) b then (1 : ℝ) else 0))
      ≤ ∑ _b : Fin n, (1 / (n : ℝ)) * ((K : ℝ) / (n : ℝ)) :=
        Finset.sum_le_sum (fun b _ => hterm b)
    _ = (n : ℝ) * ((1 / (n : ℝ)) * ((K : ℝ) / (n : ℝ))) := by simp
    _ = (K : ℝ) / (n : ℝ) := by
        have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
        field_simp [hn0]
noncomputable def badASet {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (w : Fin (batchLen n δ₀ (m.1 + 1)) → Bool)
    (y : Fin (batchLen n δ₀ (m.1 + 1) * D.val.2.2.1.card) → Fin n) :
    Finset (Fin (batchLen n δ₀ (m.1 + 1) * D.val.2.2.1.card) ×
      Fin (batchLen n δ₀ (m.1 + 1)) × Fin (batchLen n δ₀ (m.1 + 1) + 1) ×
      Fin (batchLen n δ₀ (m.1 + 1)) × D.val.2.2.1) :=
  open Classical in
  let wL := List.ofFn w
  Finset.univ.filter (fun p =>
    let (i, s, τ, t_a, x₀) := p
    s.1 < τ.1 ∧ t_a.1 < τ.1 ∧
    survivesInBU D.val.1 D.val.2.1 D.val.2.2.2 (subword wL (s.1 + 1) τ.1) (y i) ∧
    applyWord D.val.1 (subword wL (s.1 + 1) τ.1) (y i) = applyWord D.val.1 (wL.take t_a.1) x₀.1)
noncomputable def badB1Set {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (w : Fin (batchLen n δ₀ (m.1 + 1)) → Bool)
    (y : Fin (batchLen n δ₀ (m.1 + 1) * D.val.2.2.1.card) → Fin n) :
    Finset (Fin (batchLen n δ₀ (m.1 + 1) * D.val.2.2.1.card) ×
      Fin (batchLen n δ₀ (m.1 + 1) * D.val.2.2.1.card) ×
      Fin (batchLen n δ₀ (m.1 + 1)) × Fin (batchLen n δ₀ (m.1 + 1) + 1) ×
      Fin (batchLen n δ₀ (m.1 + 1)) × Fin (batchLen n δ₀ (m.1 + 1))) :=
  open Classical in
  let wL := List.ofFn w
  Finset.univ.filter (fun p =>
    let (i, j, s, τ, s_a, t_a) := p
    i ≠ j ∧ s.1 < τ.1 ∧ s_a.1 < t_a.1 ∧ t_a.1 < τ.1 ∧
    survivesInBU D.val.1 D.val.2.1 D.val.2.2.2 (subword wL (s.1 + 1) τ.1) (y i) ∧
    survivesInBU D.val.1 D.val.2.1 D.val.2.2.2 (subword wL (s_a.1 + 1) t_a.1) (y j) ∧
    applyWord D.val.1 (subword wL (s.1 + 1) τ.1) (y i) =
      applyWord D.val.1 (subword wL (s_a.1 + 1) t_a.1) (y j))
noncomputable def badB2Set {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (w : Fin (batchLen n δ₀ (m.1 + 1)) → Bool)
    (y : Fin (batchLen n δ₀ (m.1 + 1) * D.val.2.2.1.card) → Fin n) :
    Finset (Fin (batchLen n δ₀ (m.1 + 1) * D.val.2.2.1.card) ×
      Fin (batchLen n δ₀ (m.1 + 1)) × Fin (batchLen n δ₀ (m.1 + 1) + 1) ×
      Fin (batchLen n δ₀ (m.1 + 1)) × Fin (batchLen n δ₀ (m.1 + 1))) :=
  open Classical in
  let wL := List.ofFn w
  Finset.univ.filter (fun p =>
    let (i, s, τ, s_a, t_a) := p
    s.1 < τ.1 ∧ s_a.1 < t_a.1 ∧ t_a.1 < τ.1 ∧
    subword wL (s.1 + 1) τ.1 ≠ subword wL (s_a.1 + 1) t_a.1 ∧
    survivesInBU D.val.1 D.val.2.1 D.val.2.2.2 (subword wL (s.1 + 1) τ.1) (y i) ∧
    survivesInBU D.val.1 D.val.2.1 D.val.2.2.2 (subword wL (s_a.1 + 1) t_a.1) (y i) ∧
    applyWord D.val.1 (subword wL (s.1 + 1) τ.1) (y i) =
      applyWord D.val.1 (subword wL (s_a.1 + 1) t_a.1) (y i))
noncomputable def badRepSet {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (w : Fin (batchLen n δ₀ (m.1 + 1)) → Bool)
    (y : Fin (batchLen n δ₀ (m.1 + 1) * D.val.2.2.1.card) → Fin n) :
    Finset (Fin (batchLen n δ₀ (m.1 + 1) * D.val.2.2.1.card) ×
      Fin (batchLen n δ₀ (m.1 + 1) * D.val.2.2.1.card) ×
      Fin (batchLen n δ₀ (m.1 + 1)) × Fin (batchLen n δ₀ (m.1 + 1)) ×
      Fin (batchLen n δ₀ (m.1 + 1) + 1)) :=
  open Classical in
  let wL := List.ofFn w
  Finset.univ.filter (fun p =>
    let (i, j, s₁, s₂, τ) := p
    i < j ∧ s₁.1 < τ.1 ∧ s₂.1 < τ.1 ∧
    y i ∈ blueSafeStarts D.val.1 D.val.2.1 (subword wL (s₁.1 + 1) τ.1) ∧
    y j ∈ blueSafeStarts D.val.1 D.val.2.1 (subword wL (s₂.1 + 1) τ.1) ∧
    applyWord D.val.1 (subword wL (s₁.1 + 1) τ.1) (y i) =
      applyWord D.val.1 (subword wL (s₂.1 + 1) τ.1) (y j))
noncomputable def badHighSet {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (w : Fin (batchLen n δ₀ (m.1 + 1)) → Bool)
    (y : Fin (batchLen n δ₀ (m.1 + 1) * D.val.2.2.1.card) → Fin n) :
    Finset (Fin (batchLen n δ₀ (m.1 + 1) * D.val.2.2.1.card) ×
      Fin (batchLen n δ₀ (m.1 + 1)) × Fin (batchLen n δ₀ (m.1 + 1) + 1)) :=
  open Classical in
  let wL := List.ofFn w
  Finset.univ.filter (fun p =>
    let (i, s, τ) := p
    s.1 < τ.1 ∧ J0Param n ≤ (subword wL (s.1 + 1) τ.1).count true ∧
    y i ∈ blueSafeStarts D.val.1 D.val.2.1 (subword wL (s.1 + 1) τ.1))
lemma expect_finset_card_eq_sum_prob {Ω ι : Type} [Fintype Ω] [Fintype ι]
    (P : FinProb Ω) (F : Ω → Finset ι) :
    mean P (fun ω => ((F ω).card : ℝ)) = ∑ a : ι, mass P (fun ω => a ∈ F ω) := by
  classical
  have hcard : ∀ ω : Ω, ((F ω).card : ℝ) = ∑ a : ι, if a ∈ F ω then (1 : ℝ) else 0 := by
    intro ω
    rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
  conv_lhs => arg 2; ext ω; rw [hcard ω]
  rw [FinProb.expect_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [FinProb.prob_eq_expect_indicator]
  unfold mean
  apply Finset.sum_congr rfl; intro ω _
  by_cases h : a ∈ F ω <;> simp [h]
lemma reveal_origin_decomp {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (w : Fin (batchLen n δ₀ (m.1 + 1)) → Bool)
    (Y_t : (freshDomain D) → Fin n)
    {τ : ℕ} (hτ : τ ≤ batchLen n δ₀ (m.1 + 1))
    {v : Fin n} (hv : v ∈ detRevAt (patchDFA D.val.1 (freshDomain D) Y_t) D.val.2.1 D.val.2.2.1 D.val.2.2.2 (List.ofFn w) τ \ D.val.2.2.2) :
    let A_t := patchDFA D.val.1 (freshDomain D) Y_t
    let wL := List.ofFn w
    let t_a := detRevTime A_t D.val.2.1 D.val.2.2.1 D.val.2.2.2 wL v
    t_a < τ ∧
    ((∃ x₀ ∈ D.val.2.2.1, survivesInBU D.val.1 D.val.2.1 D.val.2.2.2 (wL.take t_a) x₀ ∧
        applyWord D.val.1 (wL.take t_a) x₀ = v) ∨
     (∃ s_a < t_a, wL[s_a]? = some true ∧
        ∃ u' : Fin n,
          u' ∈ detStateAt A_t D.val.2.1 D.val.2.2.1 D.val.2.2.2 wL s_a ∧
          u' ∈ detRevAt A_t D.val.2.1 D.val.2.2.1 D.val.2.2.2 wL (s_a + 1) \ D.val.2.2.2 ∧
          survivesInBU D.val.1 D.val.2.1 D.val.2.2.2 (subword wL (s_a + 1) t_a) (A_t true u') ∧
          applyWord D.val.1 (subword wL (s_a + 1) t_a) (A_t true u') = v)) := by
  classical
  let A_t := patchDFA D.val.1 (freshDomain D) Y_t
  let wL := List.ofFn w
  have hwL_len : wL.length = batchLen n δ₀ (m.1 + 1) := List.length_ofFn
  have hspec := detRevTime_spec_of_mem_sdiff A_t D.val.2.1 D.val.2.2.1 D.val.2.2.2 wL (by rw [hwL_len]; exact hτ) hv
  set t_a := detRevTime A_t D.val.2.1 D.val.2.2.1 D.val.2.2.2 wL v
  have hta_lt : t_a < τ := hspec.1
  have hvS : v ∈ detStateAt A_t D.val.2.1 D.val.2.2.1 D.val.2.2.2 wL t_a := (Finset.mem_filter.mp hspec.2.2).1
  obtain ⟨x₀, hx₀, hxv⟩ := (mem_detStateAt_iff A_t D.val.2.1 D.val.2.2.1 D.val.2.2.2 wL t_a v).mp hvS
  refine ⟨hta_lt, ?_⟩
  let Srev : Finset ℕ := (Finset.range t_a).filter (fun r =>
    wL[r]? = some true ∧
    applyWord A_t (wL.take r) x₀ ∈ detRevAt A_t D.val.2.1 D.val.2.2.1 D.val.2.2.2 wL (r + 1) \ D.val.2.2.2)
  by_cases hne : Srev.Nonempty
  · right
    let s_a := Srev.max' hne
    have hsa_mem := Finset.mem_filter.mp (Finset.max'_mem Srev hne)
    have hsa_lt : s_a < t_a := Finset.mem_range.mp hsa_mem.1
    have hwsa : wL[s_a]? = some true := hsa_mem.2.1
    set u' := applyWord A_t (wL.take s_a) x₀
    have hu'_rev : u' ∈ detRevAt A_t D.val.2.1 D.val.2.2.1 D.val.2.2.2 wL (s_a + 1) \ D.val.2.2.2 := hsa_mem.2.2
    have hu'_S : u' ∈ detStateAt A_t D.val.2.1 D.val.2.2.1 D.val.2.2.2 wL s_a :=
      (mem_detStateAt_iff A_t D.val.2.1 D.val.2.2.1 D.val.2.2.2 wL s_a u').mpr ⟨x₀, hx₀, rfl⟩
    have hsurv_At : survivesInBU A_t D.val.2.1 D.val.2.2.2 (subword wL (s_a + 1) t_a) (A_t true u') := by
      rw [survivesInBU_subword_iff A_t D.val.2.1 D.val.2.2.2 wL (by omega) (by omega)]
      intro r hr1 hr2 hwr
      have heq_r : applyWord A_t (subword wL (s_a + 1) r) (A_t true u') = applyWord A_t (wL.take r) x₀ := by
        rw [← applyWord_take_succ_step1 A_t wL hwsa x₀, applyWord_subword_eq A_t wL hr1 x₀]
      rw [heq_r]
      by_cases hχr : D.val.2.1 (applyWord A_t (wL.take r) x₀) = true
      · exact Or.inl hχr
      · right
        have hχf : D.val.2.1 (applyWord A_t (wL.take r) x₀) = false := Bool.eq_false_iff.mpr hχr
        by_contra hnotU0
        have hr_ltL : r < wL.length := by omega
        have hwr_get : wL[r] = true := by
          rw [List.getElem?_eq_getElem hr_ltL] at hwr; exact Option.some.inj hwr
        have hSr : applyWord A_t (wL.take r) x₀ ∈ detStateAt A_t D.val.2.1 D.val.2.2.1 D.val.2.2.2 wL r :=
          (mem_detStateAt_iff A_t D.val.2.1 D.val.2.2.1 D.val.2.2.2 wL r _).mpr ⟨x₀, hx₀, rfl⟩
        have hUr1 : applyWord A_t (wL.take r) x₀ ∈ detRevAt A_t D.val.2.1 D.val.2.2.1 D.val.2.2.2 wL (r + 1) := by
          rw [detRevAt_succ A_t D.val.2.1 D.val.2.2.1 D.val.2.2.2 wL hr_ltL, hwr_get]
          simp only [↓reduceIte]
          exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hSr, hχf⟩)
        have hr_in : r ∈ Srev := Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr hr2, hwr, Finset.mem_sdiff.mpr ⟨hUr1, hnotU0⟩⟩
        have hle := Finset.le_max' Srev r hr_in
        omega
    have hcongr := survivesInBU_patchDFA_congr D Y_t (subword wL (s_a + 1) t_a) (A_t true u')
    have hsurv_A0 : survivesInBU D.val.1 D.val.2.1 D.val.2.2.2 (subword wL (s_a + 1) t_a) (A_t true u') :=
      hcongr.1.mp hsurv_At
    have happ_At : applyWord A_t (subword wL (s_a + 1) t_a) (A_t true u') = v := by
      rw [← applyWord_take_succ_step1 A_t wL hwsa x₀, applyWord_subword_eq A_t wL (by omega) x₀, hxv]
    have happ_A0 : applyWord D.val.1 (subword wL (s_a + 1) t_a) (A_t true u') = v :=
      (hcongr.2 hsurv_A0).symm.trans happ_At
    exact ⟨s_a, hsa_lt, hwsa, u', hu'_S, hu'_rev, hsurv_A0, happ_A0⟩
  · left
    have hsurv_At : survivesInBU A_t D.val.2.1 D.val.2.2.2 (wL.take t_a) x₀ := by
      have hsub_eq : wL.take t_a = subword wL 0 t_a := by simp [subword]
      rw [hsub_eq, survivesInBU_subword_iff A_t D.val.2.1 D.val.2.2.2 wL (Nat.zero_le _) (by omega)]
      intro r _ hr2 hwr
      have hsub_r : subword wL 0 r = wL.take r := by simp [subword]
      rw [hsub_r]
      by_cases hχr : D.val.2.1 (applyWord A_t (wL.take r) x₀) = true
      · exact Or.inl hχr
      · right
        have hχf : D.val.2.1 (applyWord A_t (wL.take r) x₀) = false := Bool.eq_false_iff.mpr hχr
        by_contra hnotU0
        have hr_ltL : r < wL.length := by omega
        have hwr_get : wL[r] = true := by
          rw [List.getElem?_eq_getElem hr_ltL] at hwr; exact Option.some.inj hwr
        have hSr : applyWord A_t (wL.take r) x₀ ∈ detStateAt A_t D.val.2.1 D.val.2.2.1 D.val.2.2.2 wL r :=
          (mem_detStateAt_iff A_t D.val.2.1 D.val.2.2.1 D.val.2.2.2 wL r _).mpr ⟨x₀, hx₀, rfl⟩
        have hUr1 : applyWord A_t (wL.take r) x₀ ∈ detRevAt A_t D.val.2.1 D.val.2.2.1 D.val.2.2.2 wL (r + 1) := by
          rw [detRevAt_succ A_t D.val.2.1 D.val.2.2.1 D.val.2.2.2 wL hr_ltL, hwr_get]
          simp only [↓reduceIte]
          exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hSr, hχf⟩)
        exact hne ⟨r, Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr hr2, hwr, Finset.mem_sdiff.mpr ⟨hUr1, hnotU0⟩⟩⟩
    have hcongr := survivesInBU_patchDFA_congr D Y_t (wL.take t_a) x₀
    have hsurv_A0 : survivesInBU D.val.1 D.val.2.1 D.val.2.2.2 (wL.take t_a) x₀ := hcongr.1.mp hsurv_At
    have happ_A0 : applyWord D.val.1 (wL.take t_a) x₀ = v := (hcongr.2 hsurv_A0).symm.trans hxv
    exact ⟨x₀, hx₀, hsurv_A0, happ_A0⟩
noncomputable def tapeLowActive {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (w : Fin (batchLen n δ₀ (m.1 + 1)) → Bool)
    (τ : ℕ) (st : TapeState n) : Prop :=
  st.queue ≠ [] ∧ st.t < τ ∧ (subword (List.ofFn w) (st.t + 1) τ).count true < J0Param n
noncomputable def tapeND {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (w : Fin (batchLen n δ₀ (m.1 + 1)) → Bool)
    (τ : ℕ) (y : Fin (batchLen n δ₀ (m.1 + 1) * D.val.2.2.1.card) → Fin n) : ℝ :=
  open Classical in
  ∑ i : Fin (batchLen n δ₀ (m.1 + 1) * D.val.2.2.1.card),
    let st := tapeState D w y i.1 (le_of_lt i.isLt)
    if tapeLowActive D w τ st ∧ y i ∈ blueSafeStarts D.val.1 D.val.2.1 (subword (List.ofFn w) (st.t + 1) τ)
    then (1 : ℝ) else 0
noncomputable def tapeRraw {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (w : Fin (batchLen n δ₀ (m.1 + 1)) → Bool)
    (τ : ℕ) (y : Fin (batchLen n δ₀ (m.1 + 1) * D.val.2.2.1.card) → Fin n) : ℝ :=
  open Classical in
  ∑ i : Fin (batchLen n δ₀ (m.1 + 1) * D.val.2.2.1.card),
    let st := tapeState D w y i.1 (le_of_lt i.isLt)
    if tapeLowActive D w τ st ∧ y i ∈ blueSafeRedEnds D.val.1 D.val.2.1 (subword (List.ofFn w) (st.t + 1) τ)
    then (1 : ℝ) else 0
end SzykulaAvgReset.Step1
namespace SzykulaAvgReset.Step1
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
private lemma batchLen_succ_le_L_max {n : ℕ} {δ₀ : ℝ}
    (hadm : Phase2Admissible n δ₀) (m : Fin (M_epochs n)) :
    batchLen n δ₀ (m.1 + 1) + 1 ≤ L_max n := by
  have hsub := batchLen_le_L_max_sub_one hadm (show m.1 + 1 ≤ M_epochs n by omega)
  have hL : (1000 : ℝ) ≤ (L_max n : ℝ) := L_max_ge_1000 hadm.1
  have hL1 : 1 ≤ L_max n := by
    have : (1 : ℝ) ≤ (L_max n : ℝ) := by linarith
    exact_mod_cast this
  omega
private lemma prob_of_forall_not {Ω : Type} [Fintype Ω] (P : FinProb Ω)
    {E : Ω → Prop} (hE : ∀ ω, ¬ E ω) : mass P E = 0 := by
  classical
  rw [FinProb.prob_eq_expect_indicator]
  simp [mean, hE]
private lemma sEpoch_nonneg_of_data {n : ℕ} {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) :
    0 ≤ sEpoch n δ₀ (m.1 + 1) := by
  have h0 : (0 : ℝ) ≤ (D.val.2.2.1.card : ℝ) := Nat.cast_nonneg _
  linarith [D.property.2.2.2.2.2.2.2.2.1]
lemma badASet_expect_le {n : ℕ} [NeZero n] {δ₀ : ℝ}
    (hadm : Phase2Admissible n δ₀) {m : Fin (M_epochs n)} (D : MacroGoodData n δ₀ m)
    (w : Fin (batchLen n δ₀ (m.1 + 1)) → Bool) :
    mean (productLaw (fun _ : Fin (batchLen n δ₀ (m.1 + 1) * D.val.2.2.1.card) =>
      unif (Ω := Fin n))) (fun y => ((badASet D w y).card : ℝ)) ≤
      4 * (L_max n : ℝ) ^ 4 * (sEpoch n δ₀ (m.1 + 1)) ^ 2 * ((K_pre n : ℝ) / (n : ℝ)) := by
  classical
  let L := batchLen n δ₀ (m.1 + 1)
  let P := productLaw (fun _ : Fin (L * D.val.2.2.1.card) => unif (Ω := Fin n))
  let wL := List.ofFn w
  change mean P (fun y => ((badASet D w y).card : ℝ)) ≤ _
  rw [expect_finset_card_eq_sum_prob]
  have hterm : ∀ p : Fin (L * D.val.2.2.1.card) × Fin L × Fin (L + 1) × Fin L × D.val.2.2.1,
      mass P (fun y => p ∈ badASet D w y) ≤ (K_pre n : ℝ) / (n : ℝ) := by
    rintro ⟨i, s, τ, t_a, x₀⟩
    by_cases hcond : s.1 < τ.1 ∧ t_a.1 < τ.1
    · let S : Finset (Fin n) := Finset.univ.filter (fun x =>
        survivesInBU D.val.1 D.val.2.1 D.val.2.2.2 (subword wL (s.1 + 1) τ.1) x ∧
        applyWord D.val.1 (subword wL (s.1 + 1) τ.1) x = applyWord D.val.1 (wL.take t_a.1) x₀.1)
      have heq : mass P (fun y => (i, s, τ, t_a, x₀) ∈ badASet D w y) =
          mass P (fun y => y i ∈ S) := by
        congr 1; ext y
        simp only [badASet, S, wL, Finset.mem_filter, Finset.mem_univ, true_and, hcond.1, hcond.2]
      rw [heq, uniform_pi_coord_prob]
      have hlen : (subword wL (s.1 + 1) τ.1).length ≤ L := by
        have := subword_length_le wL (s.1 + 1) τ.1
        simpa [wL, List.length_ofFn] using this
      have hcard : S.card ≤ K_pre n := by
        convert eventEpre_any_len hadm D (applyWord D.val.1 (wL.take t_a.1) x₀.1)
          (subword wL (s.1 + 1) τ.1) hlen using 1
      have hcardR : (S.card : ℝ) ≤ (K_pre n : ℝ) := Nat.cast_le.mpr hcard
      gcongr
    · have hzero : mass P (fun y => (i, s, τ, t_a, x₀) ∈ badASet D w y) = 0 := by
        apply prob_of_forall_not
        intro y hy
        simp only [badASet, Finset.mem_filter, Finset.mem_univ, true_and] at hy
        exact hcond ⟨hy.1, hy.2.1⟩
      rw [hzero]; positivity
  have hsum : ∑ p : Fin (L * D.val.2.2.1.card) × Fin L × Fin (L + 1) × Fin L × D.val.2.2.1,
      mass P (fun y => p ∈ badASet D w y) ≤
      ∑ _p : Fin (L * D.val.2.2.1.card) × Fin L × Fin (L + 1) × Fin L × D.val.2.2.1,
        ((K_pre n : ℝ) / (n : ℝ)) :=
    Finset.sum_le_sum (fun p _ => hterm p)
  refine le_trans hsum ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hL1 : (L : ℝ) + 1 ≤ (L_max n : ℝ) := by
    exact_mod_cast batchLen_succ_le_L_max hadm m
  have hL : (L : ℝ) ≤ (L_max n : ℝ) := by linarith
  have hS0 : (D.val.2.2.1.card : ℝ) ≤ 2 * sEpoch n δ₀ (m.1 + 1) := D.property.2.2.2.2.2.2.2.2.1
  have hsm : 0 ≤ sEpoch n δ₀ (m.1 + 1) := sEpoch_nonneg_of_data D
  have hK : 0 ≤ (K_pre n : ℝ) / (n : ℝ) := by positivity
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, Nat.cast_mul, Nat.cast_add,
    Nat.cast_one]
  calc ((L : ℝ) * (D.val.2.2.1.card : ℝ) * ((L : ℝ) * (((L : ℝ) + 1) * ((L : ℝ) * (D.val.2.2.1.card : ℝ))))) *
          ((K_pre n : ℝ) / (n : ℝ))
      = (L : ℝ) ^ 3 * ((L : ℝ) + 1) * (D.val.2.2.1.card : ℝ) ^ 2 * ((K_pre n : ℝ) / (n : ℝ)) := by ring
    _ ≤ (L_max n : ℝ) ^ 3 * (L_max n : ℝ) * (2 * sEpoch n δ₀ (m.1 + 1)) ^ 2 *
          ((K_pre n : ℝ) / (n : ℝ)) := by gcongr
    _ = 4 * (L_max n : ℝ) ^ 4 * (sEpoch n δ₀ (m.1 + 1)) ^ 2 * ((K_pre n : ℝ) / (n : ℝ)) := by ring
lemma badB1Set_expect_le {n : ℕ} [NeZero n] {δ₀ : ℝ}
    (hadm : Phase2Admissible n δ₀) {m : Fin (M_epochs n)} (D : MacroGoodData n δ₀ m)
    (w : Fin (batchLen n δ₀ (m.1 + 1)) → Bool) :
    mean (productLaw (fun _ : Fin (batchLen n δ₀ (m.1 + 1) * D.val.2.2.1.card) =>
      unif (Ω := Fin n))) (fun y => ((badB1Set D w y).card : ℝ)) ≤
      4 * (L_max n : ℝ) ^ 6 * (sEpoch n δ₀ (m.1 + 1)) ^ 2 * ((K_pre n : ℝ) / (n : ℝ)) := by
  classical
  let L := batchLen n δ₀ (m.1 + 1)
  let P := productLaw (fun _ : Fin (L * D.val.2.2.1.card) => unif (Ω := Fin n))
  let wL := List.ofFn w
  change mean P (fun y => ((badB1Set D w y).card : ℝ)) ≤ _
  rw [expect_finset_card_eq_sum_prob]
  have hterm : ∀ p : Fin (L * D.val.2.2.1.card) × Fin (L * D.val.2.2.1.card) × Fin L × Fin (L + 1) × Fin L × Fin L,
      mass P (fun y => p ∈ badB1Set D w y) ≤ (K_pre n : ℝ) / (n : ℝ) := by
    rintro ⟨i, j, s, τ, s_a, t_a⟩
    by_cases hcond : i ≠ j ∧ s.1 < τ.1 ∧ s_a.1 < t_a.1 ∧ t_a.1 < τ.1
    · let w₁ := subword wL (s.1 + 1) τ.1
      let w₂ := subword wL (s_a.1 + 1) t_a.1
      let R : Fin n → Fin n → Prop := fun a b =>
        survivesInBU D.val.1 D.val.2.1 D.val.2.2.2 w₁ a ∧
        survivesInBU D.val.1 D.val.2.1 D.val.2.2.2 w₂ b ∧
        applyWord D.val.1 w₁ a = applyWord D.val.1 w₂ b
      have heq : mass P (fun y => (i, j, s, τ, s_a, t_a) ∈ badB1Set D w y) =
          mass P (fun y => R (y i) (y j)) := by
        congr 1; ext y
        simp only [badB1Set, R, w₁, w₂, wL, Finset.mem_filter, Finset.mem_univ, true_and,
          hcond.1, hcond.2.1, hcond.2.2.1, hcond.2.2.2, ne_eq, not_false_eq_true]
      rw [heq]
      apply uniform_pi_pair_prob_le hcond.1 R
      intro b
      have hlen : w₁.length ≤ L := by
        have := subword_length_le wL (s.1 + 1) τ.1
        simpa [w₁, wL, List.length_ofFn] using this
      refine le_trans (Finset.card_le_card ?_)
        (eventEpre_any_len hadm D (applyWord D.val.1 w₂ b) w₁ hlen)
      intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, R] at ha ⊢
      exact ⟨ha.1, ha.2.2⟩
    · have hzero : mass P (fun y => (i, j, s, τ, s_a, t_a) ∈ badB1Set D w y) = 0 := by
        apply prob_of_forall_not
        intro y hy
        simp only [badB1Set, Finset.mem_filter, Finset.mem_univ, true_and] at hy
        exact hcond ⟨hy.1, hy.2.1, hy.2.2.1, hy.2.2.2.1⟩
      rw [hzero]; positivity
  have hsum : ∑ p : Fin (L * D.val.2.2.1.card) × Fin (L * D.val.2.2.1.card) × Fin L × Fin (L + 1) × Fin L × Fin L,
      mass P (fun y => p ∈ badB1Set D w y) ≤
      ∑ _p : Fin (L * D.val.2.2.1.card) × Fin (L * D.val.2.2.1.card) × Fin L × Fin (L + 1) × Fin L × Fin L,
        ((K_pre n : ℝ) / (n : ℝ)) :=
    Finset.sum_le_sum (fun p _ => hterm p)
  refine le_trans hsum ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hL1 : (L : ℝ) + 1 ≤ (L_max n : ℝ) := by
    exact_mod_cast batchLen_succ_le_L_max hadm m
  have hL : (L : ℝ) ≤ (L_max n : ℝ) := by linarith
  have hS0 : (D.val.2.2.1.card : ℝ) ≤ 2 * sEpoch n δ₀ (m.1 + 1) := D.property.2.2.2.2.2.2.2.2.1
  have hsm : 0 ≤ sEpoch n δ₀ (m.1 + 1) := sEpoch_nonneg_of_data D
  have hK : 0 ≤ (K_pre n : ℝ) / (n : ℝ) := by positivity
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  calc ((L : ℝ) * (D.val.2.2.1.card : ℝ) * ((L : ℝ) * (D.val.2.2.1.card : ℝ) *
          ((L : ℝ) * (((L : ℝ) + 1) * ((L : ℝ) * (L : ℝ)))))) * ((K_pre n : ℝ) / (n : ℝ))
      = (L : ℝ) ^ 5 * ((L : ℝ) + 1) * (D.val.2.2.1.card : ℝ) ^ 2 * ((K_pre n : ℝ) / (n : ℝ)) := by ring
    _ ≤ (L_max n : ℝ) ^ 5 * (L_max n : ℝ) * (2 * sEpoch n δ₀ (m.1 + 1)) ^ 2 *
          ((K_pre n : ℝ) / (n : ℝ)) := by gcongr
    _ = 4 * (L_max n : ℝ) ^ 6 * (sEpoch n δ₀ (m.1 + 1)) ^ 2 * ((K_pre n : ℝ) / (n : ℝ)) := by ring
lemma badB2Set_expect_le {n : ℕ} [NeZero n] {δ₀ : ℝ}
    (hadm : Phase2Admissible n δ₀) {m : Fin (M_epochs n)} (D : MacroGoodData n δ₀ m)
    (w : Fin (batchLen n δ₀ (m.1 + 1)) → Bool) :
    mean (productLaw (fun _ : Fin (batchLen n δ₀ (m.1 + 1) * D.val.2.2.1.card) =>
      unif (Ω := Fin n))) (fun y => ((badB2Set D w y).card : ℝ)) ≤
      4 * (L_max n : ℝ) ^ 6 * sEpoch n δ₀ (m.1 + 1) *
        ((K_pre n : ℝ) * (c_cyc n : ℝ) / (n : ℝ)) := by
  classical
  let L := batchLen n δ₀ (m.1 + 1)
  let P := productLaw (fun _ : Fin (L * D.val.2.2.1.card) => unif (Ω := Fin n))
  let wL := List.ofFn w
  change mean P (fun y => ((badB2Set D w y).card : ℝ)) ≤ _
  rw [expect_finset_card_eq_sum_prob]
  have hterm : ∀ p : Fin (L * D.val.2.2.1.card) × Fin L × Fin (L + 1) × Fin L × Fin L,
      mass P (fun y => p ∈ badB2Set D w y) ≤
        (2 * (L_max n : ℝ) * (K_pre n : ℝ) * (c_cyc n : ℝ)) / (n : ℝ) := by
    rintro ⟨i, s, τ, s_a, t_a⟩
    let w₁ := subword wL (s.1 + 1) τ.1
    let w₂ := subword wL (s_a.1 + 1) t_a.1
    by_cases hcond : s.1 < τ.1 ∧ s_a.1 < t_a.1 ∧ t_a.1 < τ.1 ∧ w₁ ≠ w₂
    · let S : Finset (Fin n) := Finset.univ.filter (fun x =>
        survivesInBU D.val.1 D.val.2.1 D.val.2.2.2 w₁ x ∧
        survivesInBU D.val.1 D.val.2.1 D.val.2.2.2 w₂ x ∧
        applyWord D.val.1 w₁ x = applyWord D.val.1 w₂ x)
      have heq : mass P (fun y => (i, s, τ, s_a, t_a) ∈ badB2Set D w y) =
          mass P (fun y => y i ∈ S) := by
        congr 1; ext y
        simp only [badB2Set, S, w₁, w₂, wL, Finset.mem_filter, Finset.mem_univ, true_and,
          hcond.1, hcond.2.1, hcond.2.2.1, hcond.2.2.2, ne_eq, not_false_eq_true]
      rw [heq, uniform_pi_coord_prob]
      have hlen1 : w₁.length ≤ L := by
        have := subword_length_le wL (s.1 + 1) τ.1
        simpa [w₁, wL, List.length_ofFn] using this
      have hlen2 : w₂.length ≤ L := by
        have := subword_length_le wL (s_a.1 + 1) t_a.1
        simpa [w₂, wL, List.length_ofFn] using this
      have hcard : S.card ≤ 2 * L_max n * K_pre n * c_cyc n := by
        convert D.property.2.2.2.2.2.2.1 w₁ w₂ hcond.2.2.2 hlen1 hlen2 using 1
      have hcardR : (S.card : ℝ) ≤ 2 * (L_max n : ℝ) * (K_pre n : ℝ) * (c_cyc n : ℝ) := by
        exact_mod_cast hcard
      gcongr
    · have hzero : mass P (fun y => (i, s, τ, s_a, t_a) ∈ badB2Set D w y) = 0 := by
        apply prob_of_forall_not
        intro y hy
        simp only [badB2Set, Finset.mem_filter, Finset.mem_univ, true_and] at hy
        exact hcond ⟨hy.1, hy.2.1, hy.2.2.1, hy.2.2.2.1⟩
      rw [hzero]; positivity
  have hsum : ∑ p : Fin (L * D.val.2.2.1.card) × Fin L × Fin (L + 1) × Fin L × Fin L,
      mass P (fun y => p ∈ badB2Set D w y) ≤
      ∑ _p : Fin (L * D.val.2.2.1.card) × Fin L × Fin (L + 1) × Fin L × Fin L,
        ((2 * (L_max n : ℝ) * (K_pre n : ℝ) * (c_cyc n : ℝ)) / (n : ℝ)) :=
    Finset.sum_le_sum (fun p _ => hterm p)
  refine le_trans hsum ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hL1 : (L : ℝ) + 1 ≤ (L_max n : ℝ) := by
    exact_mod_cast batchLen_succ_le_L_max hadm m
  have hL : (L : ℝ) ≤ (L_max n : ℝ) := by linarith
  have hS0 : (D.val.2.2.1.card : ℝ) ≤ 2 * sEpoch n δ₀ (m.1 + 1) := D.property.2.2.2.2.2.2.2.2.1
  have hsm : 0 ≤ sEpoch n δ₀ (m.1 + 1) := sEpoch_nonneg_of_data D
  have hK : 0 ≤ (2 * (L_max n : ℝ) * (K_pre n : ℝ) * (c_cyc n : ℝ)) / (n : ℝ) := by positivity
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  calc ((L : ℝ) * (D.val.2.2.1.card : ℝ) * ((L : ℝ) * (((L : ℝ) + 1) * ((L : ℝ) * (L : ℝ))))) *
          ((2 * (L_max n : ℝ) * (K_pre n : ℝ) * (c_cyc n : ℝ)) / (n : ℝ))
      = (L : ℝ) ^ 4 * ((L : ℝ) + 1) * (D.val.2.2.1.card : ℝ) *
          ((2 * (L_max n : ℝ) * (K_pre n : ℝ) * (c_cyc n : ℝ)) / (n : ℝ)) := by ring
    _ ≤ (L_max n : ℝ) ^ 4 * (L_max n : ℝ) * (2 * sEpoch n δ₀ (m.1 + 1)) *
          ((2 * (L_max n : ℝ) * (K_pre n : ℝ) * (c_cyc n : ℝ)) / (n : ℝ)) := by gcongr
    _ = 4 * (L_max n : ℝ) ^ 6 * sEpoch n δ₀ (m.1 + 1) *
          ((K_pre n : ℝ) * (c_cyc n : ℝ) / (n : ℝ)) := by ring
lemma badRepSet_expect_le {n : ℕ} [NeZero n] {δ₀ : ℝ}
    (hadm : Phase2Admissible n δ₀) {m : Fin (M_epochs n)} (D : MacroGoodData n δ₀ m)
    (w : Fin (batchLen n δ₀ (m.1 + 1)) → Bool) :
    mean (productLaw (fun _ : Fin (batchLen n δ₀ (m.1 + 1) * D.val.2.2.1.card) =>
      unif (Ω := Fin n))) (fun y => ((badRepSet D w y).card : ℝ)) ≤
      4 * (L_max n : ℝ) ^ 5 * (sEpoch n δ₀ (m.1 + 1)) ^ 2 * ((K_pre n : ℝ) / (n : ℝ)) := by
  classical
  let L := batchLen n δ₀ (m.1 + 1)
  let P := productLaw (fun _ : Fin (L * D.val.2.2.1.card) => unif (Ω := Fin n))
  let wL := List.ofFn w
  change mean P (fun y => ((badRepSet D w y).card : ℝ)) ≤ _
  rw [expect_finset_card_eq_sum_prob]
  have hterm : ∀ p : Fin (L * D.val.2.2.1.card) × Fin (L * D.val.2.2.1.card) × Fin L × Fin L × Fin (L + 1),
      mass P (fun y => p ∈ badRepSet D w y) ≤ (K_pre n : ℝ) / (n : ℝ) := by
    rintro ⟨i, j, s₁, s₂, τ⟩
    by_cases hcond : i < j ∧ s₁.1 < τ.1 ∧ s₂.1 < τ.1
    · let w₁ := subword wL (s₁.1 + 1) τ.1
      let w₂ := subword wL (s₂.1 + 1) τ.1
      let R : Fin n → Fin n → Prop := fun a b =>
        a ∈ blueSafeStarts D.val.1 D.val.2.1 w₁ ∧
        b ∈ blueSafeStarts D.val.1 D.val.2.1 w₂ ∧
        applyWord D.val.1 w₁ a = applyWord D.val.1 w₂ b
      have heq : mass P (fun y => (i, j, s₁, s₂, τ) ∈ badRepSet D w y) =
          mass P (fun y => R (y i) (y j)) := by
        congr 1; ext y
        simp only [badRepSet, R, w₁, w₂, wL, Finset.mem_filter, Finset.mem_univ, true_and,
          hcond.1, hcond.2.1, hcond.2.2]
      rw [heq]
      apply uniform_pi_pair_prob_le (ne_of_lt hcond.1) R
      intro b
      have hlen : w₁.length ≤ L := by
        have := subword_length_le wL (s₁.1 + 1) τ.1
        simpa [w₁, wL, List.length_ofFn] using this
      refine le_trans (Finset.card_le_card ?_)
        (eventEpre_any_len hadm D (applyWord D.val.1 w₂ b) w₁ hlen)
      intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, R] at ha ⊢
      have hblue : isBlueSafe D.val.1 D.val.2.1 w₁ a := by
        simpa [blueSafeStarts] using ha.1
      exact ⟨isBlueSafe_imp_survivesInBU D.val.1 D.val.2.1 D.val.2.2.2 w₁ a hblue, ha.2.2⟩
    · have hzero : mass P (fun y => (i, j, s₁, s₂, τ) ∈ badRepSet D w y) = 0 := by
        apply prob_of_forall_not
        intro y hy
        simp only [badRepSet, Finset.mem_filter, Finset.mem_univ, true_and] at hy
        exact hcond ⟨hy.1, hy.2.1, hy.2.2.1⟩
      rw [hzero]; positivity
  have hsum : ∑ p : Fin (L * D.val.2.2.1.card) × Fin (L * D.val.2.2.1.card) × Fin L × Fin L × Fin (L + 1),
      mass P (fun y => p ∈ badRepSet D w y) ≤
      ∑ _p : Fin (L * D.val.2.2.1.card) × Fin (L * D.val.2.2.1.card) × Fin L × Fin L × Fin (L + 1),
        ((K_pre n : ℝ) / (n : ℝ)) :=
    Finset.sum_le_sum (fun p _ => hterm p)
  refine le_trans hsum ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hL1 : (L : ℝ) + 1 ≤ (L_max n : ℝ) := by
    exact_mod_cast batchLen_succ_le_L_max hadm m
  have hL : (L : ℝ) ≤ (L_max n : ℝ) := by linarith
  have hS0 : (D.val.2.2.1.card : ℝ) ≤ 2 * sEpoch n δ₀ (m.1 + 1) := D.property.2.2.2.2.2.2.2.2.1
  have hsm : 0 ≤ sEpoch n δ₀ (m.1 + 1) := sEpoch_nonneg_of_data D
  have hK : 0 ≤ (K_pre n : ℝ) / (n : ℝ) := by positivity
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  calc ((L : ℝ) * (D.val.2.2.1.card : ℝ) * ((L : ℝ) * (D.val.2.2.1.card : ℝ) *
          ((L : ℝ) * ((L : ℝ) * ((L : ℝ) + 1))))) * ((K_pre n : ℝ) / (n : ℝ))
      = (L : ℝ) ^ 4 * ((L : ℝ) + 1) * (D.val.2.2.1.card : ℝ) ^ 2 * ((K_pre n : ℝ) / (n : ℝ)) := by ring
    _ ≤ (L_max n : ℝ) ^ 4 * (L_max n : ℝ) * (2 * sEpoch n δ₀ (m.1 + 1)) ^ 2 *
          ((K_pre n : ℝ) / (n : ℝ)) := by gcongr
    _ = 4 * (L_max n : ℝ) ^ 5 * (sEpoch n δ₀ (m.1 + 1)) ^ 2 * ((K_pre n : ℝ) / (n : ℝ)) := by ring
lemma badHighSet_expect_le {n : ℕ} [NeZero n] {δ₀ : ℝ}
    (hadm : Phase2Admissible n δ₀) {m : Fin (M_epochs n)} (D : MacroGoodData n δ₀ m)
    (w : Fin (batchLen n δ₀ (m.1 + 1)) → Bool) :
    mean (productLaw (fun _ : Fin (batchLen n δ₀ (m.1 + 1) * D.val.2.2.1.card) =>
      unif (Ω := Fin n))) (fun y => ((badHighSet D w y).card : ℝ)) ≤
      (28 / 10 : ℝ) * (L_max n : ℝ) ^ 3 * sEpoch n δ₀ (m.1 + 1) * (n : ℝ) ^ (-(7 : ℝ) / 20) := by
  classical
  let L := batchLen n δ₀ (m.1 + 1)
  let P := productLaw (fun _ : Fin (L * D.val.2.2.1.card) => unif (Ω := Fin n))
  let wL := List.ofFn w
  change mean P (fun y => ((badHighSet D w y).card : ℝ)) ≤ _
  rw [expect_finset_card_eq_sum_prob]
  have hL_le : L ≤ L_max n := Nat.le_of_succ_le (batchLen_succ_le_L_max hadm m)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hterm : ∀ p : Fin (L * D.val.2.2.1.card) × Fin L × Fin (L + 1),
      mass P (fun y => p ∈ badHighSet D w y) ≤ (14 / 10 : ℝ) * (n : ℝ) ^ (-(7 : ℝ) / 20) := by
    rintro ⟨i, s, τ⟩
    let w₁ := subword wL (s.1 + 1) τ.1
    by_cases hcond : s.1 < τ.1 ∧ J0Param n ≤ w₁.count true
    · have heq : mass P (fun y => (i, s, τ) ∈ badHighSet D w y) =
          mass P (fun y => y i ∈ blueSafeStarts D.val.1 D.val.2.1 w₁) := by
        congr 1; ext y
        simp only [badHighSet, w₁, wL, Finset.mem_filter, Finset.mem_univ, true_and,
          hcond.1, hcond.2]
      rw [heq, uniform_pi_coord_prob]
      have hlen : w₁.length ≤ L_max n := by
        have h1 : w₁.length ≤ L := by
          have := subword_length_le wL (s.1 + 1) τ.1
          simpa [w₁, wL, List.length_ofFn] using this
        exact le_trans h1 hL_le
      have hcard := blueSafeStarts_high_card_le hadm D w₁ hlen hcond.2
      calc ((blueSafeStarts D.val.1 D.val.2.1 w₁).card : ℝ) / (n : ℝ)
          ≤ ((14 / 10 : ℝ) * (n : ℝ) * (n : ℝ) ^ (-(7 : ℝ) / 20)) / (n : ℝ) := by gcongr
        _ = (14 / 10 : ℝ) * (n : ℝ) ^ (-(7 : ℝ) / 20) := by
            have hn0 : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
            field_simp [hn0]
    · have hzero : mass P (fun y => (i, s, τ) ∈ badHighSet D w y) = 0 := by
        apply prob_of_forall_not
        intro y hy
        simp only [badHighSet, Finset.mem_filter, Finset.mem_univ, true_and] at hy
        exact hcond ⟨hy.1, hy.2.1⟩
      rw [hzero]; positivity
  have hsum : ∑ p : Fin (L * D.val.2.2.1.card) × Fin L × Fin (L + 1),
      mass P (fun y => p ∈ badHighSet D w y) ≤
      ∑ _p : Fin (L * D.val.2.2.1.card) × Fin L × Fin (L + 1),
        ((14 / 10 : ℝ) * (n : ℝ) ^ (-(7 : ℝ) / 20)) :=
    Finset.sum_le_sum (fun p _ => hterm p)
  refine le_trans hsum ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hL1 : (L : ℝ) + 1 ≤ (L_max n : ℝ) := by
    exact_mod_cast batchLen_succ_le_L_max hadm m
  have hL : (L : ℝ) ≤ (L_max n : ℝ) := by linarith
  have hS0 : (D.val.2.2.1.card : ℝ) ≤ 2 * sEpoch n δ₀ (m.1 + 1) := D.property.2.2.2.2.2.2.2.2.1
  have hsm : 0 ≤ sEpoch n δ₀ (m.1 + 1) := sEpoch_nonneg_of_data D
  have hpow : 0 ≤ (14 / 10 : ℝ) * (n : ℝ) ^ (-(7 : ℝ) / 20) := by positivity
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  calc ((L : ℝ) * (D.val.2.2.1.card : ℝ) * ((L : ℝ) * ((L : ℝ) + 1))) *
          ((14 / 10 : ℝ) * (n : ℝ) ^ (-(7 : ℝ) / 20))
      = (L : ℝ) ^ 2 * ((L : ℝ) + 1) * (D.val.2.2.1.card : ℝ) *
          ((14 / 10 : ℝ) * (n : ℝ) ^ (-(7 : ℝ) / 20)) := by ring
    _ ≤ (L_max n : ℝ) ^ 2 * (L_max n : ℝ) * (2 * sEpoch n δ₀ (m.1 + 1)) *
          ((14 / 10 : ℝ) * (n : ℝ) ^ (-(7 : ℝ) / 20)) := by gcongr
    _ = (28 / 10 : ℝ) * (L_max n : ℝ) ^ 3 * sEpoch n δ₀ (m.1 + 1) *
          (n : ℝ) ^ (-(7 : ℝ) / 20) := by ring
lemma rareHopEndStates_card_le_bad {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (w : Fin (batchLen n δ₀ (m.1 + 1)) → Bool)
    (Y_t : (freshDomain D) → Fin n) (ξ : Fin (batchLen n δ₀ (m.1 + 1) * D.val.2.2.1.card) → Fin n)
    {τ : ℕ} (hτ : τ ≤ batchLen n δ₀ (m.1 + 1)) :
    let y := tapeOf D w Y_t ξ
    let A_t := patchDFA D.val.1 (freshDomain D) Y_t
    let wL := List.ofFn w
    (rareHopEndStates A_t D.val.2.1 D.val.2.2.1 D.val.2.2.2 wL τ).card ≤
      (badASet D w y).card + (badB1Set D w y).card + (badB2Set D w y).card := by
  classical
  have _ := hτ
  dsimp only
  let L := batchLen n δ₀ (m.1 + 1)
  let y := tapeOf D w Y_t ξ
  let A_t := patchDFA D.val.1 (freshDomain D) Y_t
  let wL := List.ofFn w
  have hwL_len : wL.length = L := List.length_ofFn
  let fA : Fin (L * D.val.2.2.1.card) × Fin L × Fin (L + 1) × Fin L × D.val.2.2.1 → Fin n :=
    fun p => applyWord A_t ((wL.drop p.2.2.1.1).take (τ - p.2.2.1.1))
      (applyWord D.val.1 (subword wL (p.2.1.1 + 1) p.2.2.1.1) (y p.1))
  let fB1 : Fin (L * D.val.2.2.1.card) × Fin (L * D.val.2.2.1.card) × Fin L × Fin (L + 1) × Fin L × Fin L → Fin n :=
    fun p => applyWord A_t ((wL.drop p.2.2.2.1.1).take (τ - p.2.2.2.1.1))
      (applyWord D.val.1 (subword wL (p.2.2.1.1 + 1) p.2.2.2.1.1) (y p.1))
  let fB2 : Fin (L * D.val.2.2.1.card) × Fin L × Fin (L + 1) × Fin L × Fin L → Fin n :=
    fun p => applyWord A_t ((wL.drop p.2.2.1.1).take (τ - p.2.2.1.1))
      (applyWord D.val.1 (subword wL (p.2.1.1 + 1) p.2.2.1.1) (y p.1))
  have hsub : rareHopEndStates A_t D.val.2.1 D.val.2.2.1 D.val.2.2.2 wL τ ⊆
      (badASet D w y).image fA ∪ (badB1Set D w y).image fB1 ∪ (badB2Set D w y).image fB2 := by
    intro z hz
    simp only [rareHopEndStates, Finset.mem_filter] at hz
    obtain ⟨_, s, t, u, v, htτ, ⟨hhop, hnecho⟩, hzv⟩ := hz
    obtain ⟨hst, htL, hws, hwt, huS, huRev, hsurv_At, happ_At, hvRev⟩ := hhop
    have htL' : t < L := by omega
    have hsL : s < L := lt_trans hst htL'
    obtain ⟨s_u, hsu_lt, hwsu, huF⟩ :=
      (mem_detRevAt_sdiff_iff A_t D.val.2.1 D.val.2.2.1 D.val.2.2.2 wL (s + 1) u).mp huRev
    have hsu_L : s_u < L := by omega
    obtain ⟨i, uR, huR_eq, hi_act, _, hyi⟩ :=
      tapeOf_exists_active_of_fresh D w Y_t ξ hsu_L hwsu huF
    change y i = A_t true u at hyi
    have hcongr := survivesInBU_patchDFA_congr D Y_t (subword wL (s + 1) t) (A_t true u)
    have hsurv_A0 : survivesInBU D.val.1 D.val.2.1 D.val.2.2.2 (subword wL (s + 1) t) (y i) := by
      rw [hyi]; exact hcongr.1.mp hsurv_At
    have happ_A0 : applyWord D.val.1 (subword wL (s + 1) t) (y i) = v := by
      rw [hyi]; exact (hcongr.2 (hcongr.1.mp hsurv_At)).symm.trans happ_At
    obtain ⟨hta_lt, hdecomp⟩ := reveal_origin_decomp D w Y_t (le_of_lt htL') hvRev
    set t_a := detRevTime A_t D.val.2.1 D.val.2.2.1 D.val.2.2.2 wL v
    have hta_L : t_a < L := lt_trans hta_lt htL'
    rcases hdecomp with ⟨x₀, hx₀, _, happ_x₀⟩ | ⟨s_a, hsa_lt, hwsa, u', hu'S, hu'Rev, hsurv_u', happ_u'⟩
    ·
      apply Finset.mem_union_left
      apply Finset.mem_union_left
      rw [Finset.mem_image]
      refine ⟨(i, ⟨s, hsL⟩, ⟨t, Nat.lt_succ_of_le (le_of_lt htL')⟩, ⟨t_a, hta_L⟩, ⟨x₀, hx₀⟩), ?_, ?_⟩
      · simp only [badASet, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hst, hta_lt, hsurv_A0, happ_A0.trans happ_x₀.symm⟩
      · dsimp only [fA]
        rw [happ_A0]; exact hzv
    ·
      have hsa_L : s_a < L := lt_trans hsa_lt hta_L
      obtain ⟨s_u', hsu'_lt, hwsu', hu'F⟩ :=
        (mem_detRevAt_sdiff_iff A_t D.val.2.1 D.val.2.2.1 D.val.2.2.2 wL (s_a + 1) u').mp hu'Rev
      have hsu'_L : s_u' < L := by omega
      obtain ⟨j, u'R, hu'R_eq, hj_act, _, hyj⟩ :=
        tapeOf_exists_active_of_fresh D w Y_t ξ hsu'_L hwsu' hu'F
      change y j = A_t true u' at hyj
      by_cases hij : i = j
      ·
        apply Finset.mem_union_right
        rw [Finset.mem_image]
        have hu_eq : u = u' := by
          subst hij
          have hsome : some uR = some u'R := hi_act.symm.trans hj_act
          have hR := Option.some.inj hsome
          exact huR_eq.symm.trans ((congrArg Subtype.val hR).trans hu'R_eq)
        have hne_word : subword wL (s + 1) t ≠ subword wL (s_a + 1) t_a := by
          intro hweq
          apply hnecho
          refine ⟨s_a, hsa_lt, hwsa, hu_eq ▸ hu'S, hu_eq ▸ hu'Rev, ?_, ?_, hweq.symm⟩
          · have hc' := survivesInBU_patchDFA_congr D Y_t (subword wL (s_a + 1) t_a) (A_t true u')
            rw [hu_eq]
            exact hc'.1.mpr hsurv_u'
          · have hc' := survivesInBU_patchDFA_congr D Y_t (subword wL (s_a + 1) t_a) (A_t true u')
            rw [hu_eq]
            exact (hc'.2 hsurv_u').trans happ_u'
        refine ⟨(i, ⟨s, hsL⟩, ⟨t, Nat.lt_succ_of_le (le_of_lt htL')⟩, ⟨s_a, hsa_L⟩, ⟨t_a, hta_L⟩), ?_, ?_⟩
        · simp only [badB2Set, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨hst, hsa_lt, hta_lt, hne_word, hsurv_A0, ?_, ?_⟩
          · rw [hij, hyj]; exact hsurv_u'
          · calc applyWord D.val.1 (subword wL (s + 1) t) (y i)
                = v := happ_A0
              _ = applyWord D.val.1 (subword wL (s_a + 1) t_a) (A_t true u') := happ_u'.symm
              _ = applyWord D.val.1 (subword wL (s_a + 1) t_a) (y i) := by rw [hij, hyj]
        · dsimp only [fB2]
          rw [happ_A0]; exact hzv
      ·
        apply Finset.mem_union_left
        apply Finset.mem_union_right
        rw [Finset.mem_image]
        refine ⟨(i, j, ⟨s, hsL⟩, ⟨t, Nat.lt_succ_of_le (le_of_lt htL')⟩, ⟨s_a, hsa_L⟩, ⟨t_a, hta_L⟩), ?_, ?_⟩
        · simp only [badB1Set, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨hij, hst, hsa_lt, hta_lt, hsurv_A0, ?_, ?_⟩
          · rw [hyj]; exact hsurv_u'
          · rw [hyj]; exact happ_A0.trans happ_u'.symm
        · dsimp only [fB1]
          rw [happ_A0]; exact hzv
  calc (rareHopEndStates A_t D.val.2.1 D.val.2.2.1 D.val.2.2.2 wL τ).card
      ≤ ((badASet D w y).image fA ∪ (badB1Set D w y).image fB1 ∪ (badB2Set D w y).image fB2).card :=
        Finset.card_le_card hsub
    _ ≤ ((badASet D w y).image fA ∪ (badB1Set D w y).image fB1).card +
          ((badB2Set D w y).image fB2).card := Finset.card_union_le _ _
    _ ≤ ((badASet D w y).image fA).card + ((badB1Set D w y).image fB1).card +
          ((badB2Set D w y).image fB2).card := by
        have := Finset.card_union_le ((badASet D w y).image fA) ((badB1Set D w y).image fB1)
        omega
    _ ≤ (badASet D w y).card + (badB1Set D w y).card + (badB2Set D w y).card := by
        have h1 := Finset.card_image_le (f := fA) (s := badASet D w y)
        have h2 := Finset.card_image_le (f := fB1) (s := badB1Set D w y)
        have h3 := Finset.card_image_le (f := fB2) (s := badB2Set D w y)
        omega
lemma freshBlueHitDeltaU_card_le_bad {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (w : Fin (batchLen n δ₀ (m.1 + 1)) → Bool)
    (Y_t : (freshDomain D) → Fin n) (ξ : Fin (batchLen n δ₀ (m.1 + 1) * D.val.2.2.1.card) → Fin n)
    {τ : ℕ} (hτ : τ ≤ batchLen n δ₀ (m.1 + 1)) :
    let y := tapeOf D w Y_t ξ
    let A_t := patchDFA D.val.1 (freshDomain D) Y_t
    let wL := List.ofFn w
    (freshBlueHitDeltaU A_t D.val.2.1 D.val.2.2.1 D.val.2.2.2 wL τ).card ≤
      (badASet D w y).card + (badB1Set D w y).card + (badB2Set D w y).card := by
  classical
  dsimp only
  let L := batchLen n δ₀ (m.1 + 1)
  let y := tapeOf D w Y_t ξ
  let A_t := patchDFA D.val.1 (freshDomain D) Y_t
  let wL := List.ofFn w
  have hwL_len : wL.length = L := List.length_ofFn
  let gA : Fin (L * D.val.2.2.1.card) × Fin L × Fin (L + 1) × Fin L × D.val.2.2.1 → Fin n :=
    fun p => applyWord D.val.1 (subword wL (p.2.1.1 + 1) p.2.2.1.1) (y p.1)
  let gB1 : Fin (L * D.val.2.2.1.card) × Fin (L * D.val.2.2.1.card) × Fin L × Fin (L + 1) × Fin L × Fin L → Fin n :=
    fun p => applyWord D.val.1 (subword wL (p.2.2.1.1 + 1) p.2.2.2.1.1) (y p.1)
  let gB2 : Fin (L * D.val.2.2.1.card) × Fin L × Fin (L + 1) × Fin L × Fin L → Fin n :=
    fun p => applyWord D.val.1 (subword wL (p.2.1.1 + 1) p.2.2.1.1) (y p.1)
  have hsub : freshBlueHitDeltaU A_t D.val.2.1 D.val.2.2.1 D.val.2.2.2 wL τ ⊆
      (badASet D w y).image gA ∪ (badB1Set D w y).image gB1 ∪ (badB2Set D w y).image gB2 := by
    intro v hv
    simp only [freshBlueHitDeltaU, freshBirthBlue, Finset.mem_filter] at hv
    obtain ⟨⟨_, s, hsτ, hws, u, huF, hblue, happ_At⟩, hvRev⟩ := hv
    have hsL : s < L := lt_of_lt_of_le hsτ hτ
    obtain ⟨i, uR, _, _, hi_t, hyi⟩ :=
      tapeOf_exists_active_of_fresh D w Y_t ξ hsL hws huF
    change y i = A_t true u at hyi
    have hsurv_At : survivesInBU A_t D.val.2.1 D.val.2.2.2 (subword wL (s + 1) τ) (A_t true u) :=
      isBlueSafe_imp_survivesInBU A_t D.val.2.1 D.val.2.2.2 _ _
        ((survivesInBlue_iff_isBlueSafe A_t D.val.2.1 _ _).mp hblue)
    have hcongr := survivesInBU_patchDFA_congr D Y_t (subword wL (s + 1) τ) (A_t true u)
    have hsurv_A0 : survivesInBU D.val.1 D.val.2.1 D.val.2.2.2 (subword wL (s + 1) τ) (y i) := by
      rw [hyi]; exact hcongr.1.mp hsurv_At
    have happ_A0 : applyWord D.val.1 (subword wL (s + 1) τ) (y i) = v := by
      rw [hyi]; exact (hcongr.2 (hcongr.1.mp hsurv_At)).symm.trans happ_At
    obtain ⟨hta_lt, hdecomp⟩ := reveal_origin_decomp D w Y_t hτ hvRev
    set t_a := detRevTime A_t D.val.2.1 D.val.2.2.1 D.val.2.2.2 wL v
    have hta_L : t_a < L := lt_of_lt_of_le hta_lt hτ
    rcases hdecomp with ⟨x₀, hx₀, _, happ_x₀⟩ | ⟨s_a, hsa_lt, _, u', _, hu'Rev, hsurv_u', happ_u'⟩
    ·
      apply Finset.mem_union_left
      apply Finset.mem_union_left
      rw [Finset.mem_image]
      refine ⟨(i, ⟨s, hsL⟩, ⟨τ, Nat.lt_succ_of_le hτ⟩, ⟨t_a, hta_L⟩, ⟨x₀, hx₀⟩), ?_, ?_⟩
      · simp only [badASet, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hsτ, hta_lt, hsurv_A0, happ_A0.trans happ_x₀.symm⟩
      · exact happ_A0
    ·
      have hsa_L : s_a < L := lt_trans hsa_lt hta_L
      obtain ⟨s_u', hsu'_lt, hwsu', hu'F⟩ :=
        (mem_detRevAt_sdiff_iff A_t D.val.2.1 D.val.2.2.1 D.val.2.2.2 wL (s_a + 1) u').mp hu'Rev
      have hsu'_L : s_u' < L := by omega
      obtain ⟨j, u'R, _, _, hj_t, hyj⟩ :=
        tapeOf_exists_active_of_fresh D w Y_t ξ hsu'_L hwsu' hu'F
      change y j = A_t true u' at hyj
      by_cases hij : i = j
      ·
        apply Finset.mem_union_right
        rw [Finset.mem_image]
        have hs_le_sa : s ≤ s_a := by
          subst hij
          have hteq : s = s_u' := hi_t.symm.trans hj_t
          omega
        have hne_word : subword wL (s + 1) τ ≠ subword wL (s_a + 1) t_a := by
          intro hweq
          have hlen1 := subword_length_eq wL (a := s + 1) (b := τ) (by omega)
          have hlen2 := subword_length_eq wL (a := s_a + 1) (b := t_a) (by omega)
          have hlen_eq : (subword wL (s + 1) τ).length = (subword wL (s_a + 1) t_a).length :=
            congrArg List.length hweq
          omega
        refine ⟨(i, ⟨s, hsL⟩, ⟨τ, Nat.lt_succ_of_le hτ⟩, ⟨s_a, hsa_L⟩, ⟨t_a, hta_L⟩), ?_, ?_⟩
        · simp only [badB2Set, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨hsτ, hsa_lt, hta_lt, hne_word, hsurv_A0, ?_, ?_⟩
          · rw [hij, hyj]; exact hsurv_u'
          · calc applyWord D.val.1 (subword wL (s + 1) τ) (y i)
                = v := happ_A0
              _ = applyWord D.val.1 (subword wL (s_a + 1) t_a) (A_t true u') := happ_u'.symm
              _ = applyWord D.val.1 (subword wL (s_a + 1) t_a) (y i) := by rw [hij, hyj]
        · exact happ_A0
      ·
        apply Finset.mem_union_left
        apply Finset.mem_union_right
        rw [Finset.mem_image]
        refine ⟨(i, j, ⟨s, hsL⟩, ⟨τ, Nat.lt_succ_of_le hτ⟩, ⟨s_a, hsa_L⟩, ⟨t_a, hta_L⟩), ?_, ?_⟩
        · simp only [badB1Set, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨hij, hsτ, hsa_lt, hta_lt, hsurv_A0, ?_, ?_⟩
          · rw [hyj]; exact hsurv_u'
          · rw [hyj]; exact happ_A0.trans happ_u'.symm
        · exact happ_A0
  calc (freshBlueHitDeltaU A_t D.val.2.1 D.val.2.2.1 D.val.2.2.2 wL τ).card
      ≤ ((badASet D w y).image gA ∪ (badB1Set D w y).image gB1 ∪ (badB2Set D w y).image gB2).card :=
        Finset.card_le_card hsub
    _ ≤ ((badASet D w y).image gA ∪ (badB1Set D w y).image gB1).card +
          ((badB2Set D w y).image gB2).card := Finset.card_union_le _ _
    _ ≤ ((badASet D w y).image gA).card + ((badB1Set D w y).image gB1).card +
          ((badB2Set D w y).image gB2).card := by
        have := Finset.card_union_le ((badASet D w y).image gA) ((badB1Set D w y).image gB1)
        omega
    _ ≤ (badASet D w y).card + (badB1Set D w y).card + (badB2Set D w y).card := by
        have h1 := Finset.card_image_le (f := gA) (s := badASet D w y)
        have h2 := Finset.card_image_le (f := gB1) (s := badB1Set D w y)
        have h3 := Finset.card_image_le (f := gB2) (s := badB2Set D w y)
        omega
end SzykulaAvgReset.Step1
namespace SzykulaAvgReset.Step1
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
lemma uniform_pi_predictable_prod_le_one {n : ℕ} [NeZero n] :
    ∀ (N : ℕ) (g : ∀ k : Fin N, (Fin k.1 → Fin n) → Fin n → ℝ),
      (∀ k pref x, 0 ≤ g k pref x) →
      (∀ k pref, (∑ x : Fin n, g k pref x) / (n : ℝ) ≤ 1) →
      mean (productLaw (fun _ : Fin N => unif (Ω := Fin n)))
        (fun y => ∏ k : Fin N, g k (fun j => y ⟨j.1, lt_trans j.isLt k.isLt⟩) (y k)) ≤ 1 := by
  intro N
  induction N with
  | zero =>
    intro g _ _
    simp only [Finset.univ_eq_empty, Finset.prod_empty, FinProb.expect_const, le_refl]
  | succ N ih =>
    intro g hg_nonneg hg_avg
    let e : ((Fin N → Fin n) × Fin n) ≃ (Fin (N + 1) → Fin n) :=
      { toFun := fun p => Fin.snoc (α := fun _ => Fin n) p.1 p.2
        invFun := fun y => (Fin.init y, y (Fin.last N))
        left_inv := fun p => Prod.ext (Fin.init_snoc (α := fun _ => Fin n) p.2 p.1) (Fin.snoc_last (α := fun _ => Fin n) p.2 p.1)
        right_inv := fun y => Fin.snoc_init_self y }
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
    unfold mean productLaw unif
    simp only [Fintype.card_fin]
    rw [← Equiv.sum_comp e]
    dsimp only [e, Equiv.coe_fn_mk]
    rw [Fintype.sum_prod_type]
    have hsplit : ∀ (pref : Fin N → Fin n),
        (∑ x : Fin n,
          (∏ _ : Fin (N + 1), (n : ℝ)⁻¹) *
            ∏ k : Fin (N + 1), g k
              (fun j => Fin.snoc (α := fun _ => Fin n) pref x ⟨j.1, lt_trans j.isLt k.isLt⟩)
              (Fin.snoc (α := fun _ => Fin n) pref x k)) =
        ((∏ _ : Fin N, (n : ℝ)⁻¹) *
          ∏ k : Fin N, g k.castSucc (fun j => pref ⟨j.1, lt_trans j.isLt k.isLt⟩) (pref k)) *
          ((∑ x : Fin n, g (Fin.last N) pref x) / (n : ℝ)) := by
      intro pref
      have hterm : ∀ x : Fin n,
          (∏ _ : Fin (N + 1), (n : ℝ)⁻¹) *
            ∏ k : Fin (N + 1), g k
              (fun j => Fin.snoc (α := fun _ => Fin n) pref x ⟨j.1, lt_trans j.isLt k.isLt⟩)
              (Fin.snoc (α := fun _ => Fin n) pref x k) =
          (((∏ _ : Fin N, (n : ℝ)⁻¹) *
            ∏ k : Fin N, g k.castSucc (fun j => pref ⟨j.1, lt_trans j.isLt k.isLt⟩) (pref k)) *
            (n : ℝ)⁻¹) * g (Fin.last N) pref x := by
        intro x
        rw [Fin.prod_univ_castSucc (f := fun _ : Fin (N + 1) => (n : ℝ)⁻¹)]
        rw [Fin.prod_univ_castSucc]
        have hlast_pref :
            (fun j : Fin (Fin.last N).1 =>
              Fin.snoc (α := fun _ => Fin n) pref x ⟨j.1, lt_trans j.isLt (Fin.last N).isLt⟩) =
            pref := by
          funext j
          have hj : (⟨j.1, lt_trans j.isLt (Fin.last N).isLt⟩ : Fin (N + 1)) = j.castSucc := rfl
          rw [hj, Fin.snoc_castSucc (α := fun _ => Fin n)]
        have hlast_val : Fin.snoc (α := fun _ => Fin n) pref x (Fin.last N) = x :=
          Fin.snoc_last (α := fun _ => Fin n) x pref
        have hcast_prod :
            (∏ k : Fin N, g k.castSucc
              (fun j => Fin.snoc (α := fun _ => Fin n) pref x
                ⟨j.1, lt_trans j.isLt k.castSucc.isLt⟩)
              (Fin.snoc (α := fun _ => Fin n) pref x k.castSucc)) =
            ∏ k : Fin N, g k.castSucc (fun j => pref ⟨j.1, lt_trans j.isLt k.isLt⟩) (pref k) := by
          apply Finset.prod_congr rfl
          intro k _
          have hk_val : Fin.snoc (α := fun _ => Fin n) pref x k.castSucc = pref k :=
            Fin.snoc_castSucc (α := fun _ => Fin n) x pref k
          have hk_pref :
              (fun j : Fin k.castSucc.1 =>
                Fin.snoc (α := fun _ => Fin n) pref x ⟨j.1, lt_trans j.isLt k.castSucc.isLt⟩) =
              fun j : Fin k.1 => pref ⟨j.1, lt_trans j.isLt k.isLt⟩ := by
            funext j
            have hj : (⟨j.1, lt_trans j.isLt k.castSucc.isLt⟩ : Fin (N + 1)) =
                (⟨j.1, lt_trans j.isLt k.isLt⟩ : Fin N).castSucc := rfl
            rw [hj, Fin.snoc_castSucc (α := fun _ => Fin n)]
          exact congrArg₂ (g k.castSucc) hk_pref hk_val
        rw [hlast_pref, hlast_val, hcast_prod]
        ring
      simp_rw [hterm, ← Finset.mul_sum]
      rw [div_eq_mul_inv]
      ring
    simp_rw [hsplit]
    calc
      ∑ pref : Fin N → Fin n,
          ((∏ _ : Fin N, (n : ℝ)⁻¹) *
            ∏ k : Fin N, g k.castSucc (fun j => pref ⟨j.1, lt_trans j.isLt k.isLt⟩) (pref k)) *
            ((∑ x : Fin n, g (Fin.last N) pref x) / (n : ℝ))
        ≤ ∑ pref : Fin N → Fin n,
          (∏ _ : Fin N, (n : ℝ)⁻¹) *
            ∏ k : Fin N, g k.castSucc (fun j => pref ⟨j.1, lt_trans j.isLt k.isLt⟩) (pref k) := by
            apply Finset.sum_le_sum
            intro pref _
            have hnonneg :
                0 ≤ (∏ _ : Fin N, (n : ℝ)⁻¹) *
                  ∏ k : Fin N, g k.castSucc
                    (fun j => pref ⟨j.1, lt_trans j.isLt k.isLt⟩) (pref k) :=
              mul_nonneg
                (Finset.prod_nonneg (fun _ _ => inv_nonneg.mpr hn_pos.le))
                (Finset.prod_nonneg (fun k _ => hg_nonneg k.castSucc _ _))
            exact mul_le_of_le_one_right hnonneg (hg_avg (Fin.last N) pref)
      _ ≤ 1 := by
            have hih := ih (fun k => g k.castSucc)
              (fun k pref x => hg_nonneg k.castSucc pref x)
              (fun k pref => hg_avg k.castSucc pref)
            unfold mean productLaw unif at hih
            simpa [Fintype.card_fin] using hih
private lemma blueSafeRedEnds_subset_blueSafeStarts {n : ℕ}
    (A : (Bool → Fin n → Fin n)) (χ : Fin n → Bool) (w : List Bool) :
    blueSafeRedEnds A χ w ⊆ blueSafeStarts A χ w := by
  classical
  intro x hx
  exact (Finset.mem_filter.mp hx).1
private lemma sum_three_way_bound {n : ℕ} [NeZero n]
    (S R : Finset (Fin n)) (hRS : R ⊆ S) (f : Fin n → ℝ)
    {cR cS : ℝ}
    (hfR : ∀ x ∈ R, f x ≤ cR)
    (hfS : ∀ x ∈ S \ R, f x ≤ cS)
    (hfO : ∀ x ∉ S, f x ≤ 1) :
    (∑ x : Fin n, f x) ≤
      (n : ℝ) + (R.card : ℝ) * (cR - cS) + (S.card : ℝ) * (cS - 1) := by
  classical
  have hpart1 : (∑ x : Fin n, f x) = (∑ x ∈ S, f x) + (∑ x ∈ Finset.univ \ S, f x) := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff)]
    congr 1
    ext x; simp
  have hpart2 : (∑ x ∈ S, f x) = (∑ x ∈ R, f x) + (∑ x ∈ S \ R, f x) := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff)]
    congr 1
    exact (Finset.union_sdiff_of_subset hRS).symm
  have h1 : ∑ x ∈ R, f x ≤ (R.card : ℝ) * cR := by
    calc ∑ x ∈ R, f x ≤ ∑ _x ∈ R, cR := Finset.sum_le_sum (fun x hx => hfR x hx)
      _ = (R.card : ℝ) * cR := by simp
  have h2 : ∑ x ∈ S \ R, f x ≤ ((S \ R).card : ℝ) * cS := by
    calc ∑ x ∈ S \ R, f x ≤ ∑ _x ∈ S \ R, cS := Finset.sum_le_sum (fun x hx => hfS x hx)
      _ = ((S \ R).card : ℝ) * cS := by simp
  have h3 : ∑ x ∈ Finset.univ \ S, f x ≤ ((Finset.univ \ S).card : ℝ) * 1 := by
    calc ∑ x ∈ Finset.univ \ S, f x ≤ ∑ _x ∈ Finset.univ \ S, (1 : ℝ) :=
          Finset.sum_le_sum (fun x hx => hfO x (Finset.mem_sdiff.mp hx).2)
      _ = ((Finset.univ \ S).card : ℝ) * 1 := by simp
  have hcardSR : ((S \ R).card : ℝ) = (S.card : ℝ) - (R.card : ℝ) := by
    rw [Finset.card_sdiff_of_subset hRS, Nat.cast_sub (Finset.card_le_card hRS)]
  have hcardUS : ((Finset.univ \ S).card : ℝ) = (n : ℝ) - (S.card : ℝ) := by
    have hle : S.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ S)
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Nat.cast_sub hle, Finset.card_univ, Fintype.card_fin]
  rw [hcardSR] at h2
  rw [hcardUS] at h3
  rw [hpart1, hpart2]
  linarith
lemma supermartingale_upper_mgf_le_one {n : ℕ} [NeZero n] {δ₀ : ℝ}
    (hadm : Phase2Admissible n δ₀) {m : Fin (M_epochs n)} (D : MacroGoodData n δ₀ m)
    (w : Fin (batchLen n δ₀ (m.1 + 1)) → Bool) (τ : ℕ) :
    mean (productLaw (fun _ : Fin (batchLen n δ₀ (m.1 + 1) * D.val.2.2.1.card) =>
      unif (Ω := Fin n)))
      (fun y => Real.exp ((4 / 100 : ℝ) * (tapeRraw D w τ y - (275 / 1000 : ℝ) * tapeND D w τ y))) ≤ 1 := by
  classical
  let N := batchLen n δ₀ (m.1 + 1) * D.val.2.2.1.card
  let g : ∀ k : Fin N, (Fin k.1 → Fin n) → Fin n → ℝ := fun k pref x =>
    let st := tapeStatePrefix D w k.1 pref
    let W := subword (List.ofFn w) (st.t + 1) τ
    Real.exp ((4 / 100 : ℝ) *
      ((if tapeLowActive D w τ st ∧ x ∈ blueSafeRedEnds D.val.1 D.val.2.1 W then (1 : ℝ) else 0) -
        (275 / 1000 : ℝ) *
          (if tapeLowActive D w τ st ∧ x ∈ blueSafeStarts D.val.1 D.val.2.1 W then (1 : ℝ) else 0)))
  have hfunc : ∀ y : Fin N → Fin n,
      Real.exp ((4 / 100 : ℝ) * (tapeRraw D w τ y - (275 / 1000 : ℝ) * tapeND D w τ y)) =
      ∏ k : Fin N, g k (fun j => y ⟨j.1, lt_trans j.isLt k.isLt⟩) (y k) := by
    intro y
    unfold tapeRraw tapeND
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum, Real.exp_sum]
    apply Finset.prod_congr rfl
    intro k _
    dsimp only [g]
    rw [tapeState_eq_prefix D w y k.1 (le_of_lt k.isLt)]
  simp_rw [hfunc]
  apply uniform_pi_predictable_prod_le_one N g
  · intro k pref x
    exact (Real.exp_pos _).le
  · intro k pref
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
    rw [div_le_one hn_pos]
    let st := tapeStatePrefix D w k.1 pref
    let W := subword (List.ofFn w) (st.t + 1) τ
    by_cases hact : tapeLowActive D w τ st
    · have hW_len : W.length ≤ L_max n := by
        have hLm : batchLen n δ₀ (m.1 + 1) ≤ L_max n :=
          le_trans (batchLen_le_L_max_sub_one hadm m.isLt) (Nat.sub_le _ _)
        calc W.length ≤ (List.ofFn w).length := subword_length_le _ _ _
          _ = batchLen n δ₀ (m.1 + 1) := List.length_ofFn
          _ ≤ L_max n := hLm
      have hW_cnt : W.count true < J0Param n := hact.2.2
      have hEDR := D.property.2.2.2.2.2.2.2.1 W hW_len hW_cnt
      have hRS : blueSafeRedEnds D.val.1 D.val.2.1 W ⊆ blueSafeStarts D.val.1 D.val.2.1 W :=
        blueSafeRedEnds_subset_blueSafeStarts D.val.1 D.val.2.1 W
      have hsum_le := sum_three_way_bound
        (blueSafeStarts D.val.1 D.val.2.1 W) (blueSafeRedEnds D.val.1 D.val.2.1 W) hRS (g k pref)
        (cR := 1 + (29 / 1000 : ℝ) + (29 / 1000 : ℝ) ^ 2)
        (cS := 1 + (-(11 / 1000 : ℝ)) + (-(11 / 1000 : ℝ)) ^ 2)
        (by
          intro x hxR
          have hxS := hRS hxR
          dsimp only [g]
          change Real.exp ((4 / 100 : ℝ) *
            ((if tapeLowActive D w τ st ∧ x ∈ blueSafeRedEnds D.val.1 D.val.2.1 W then (1 : ℝ) else 0) -
              (275 / 1000 : ℝ) *
                (if tapeLowActive D w τ st ∧ x ∈ blueSafeStarts D.val.1 D.val.2.1 W then (1 : ℝ) else 0))) ≤ _
          simp only [hact, hxR, hxS, and_self, ↓reduceIte]
          have harg : (4 / 100 : ℝ) * ((1 : ℝ) - (275 / 1000 : ℝ) * 1) = (29 / 1000 : ℝ) := by norm_num
          rw [harg]
          exact exp_le_one_add_add_sq (by norm_num))
        (by
          intro x hxSR
          obtain ⟨hxS, hxnotR⟩ := Finset.mem_sdiff.mp hxSR
          dsimp only [g]
          change Real.exp ((4 / 100 : ℝ) *
            ((if tapeLowActive D w τ st ∧ x ∈ blueSafeRedEnds D.val.1 D.val.2.1 W then (1 : ℝ) else 0) -
              (275 / 1000 : ℝ) *
                (if tapeLowActive D w τ st ∧ x ∈ blueSafeStarts D.val.1 D.val.2.1 W then (1 : ℝ) else 0))) ≤ _
          simp only [hact, hxS, hxnotR, and_false, and_self, ↓reduceIte]
          have harg : (4 / 100 : ℝ) * ((0 : ℝ) - (275 / 1000 : ℝ) * 1) = -(11 / 1000 : ℝ) := by norm_num
          rw [harg]
          exact exp_le_one_add_add_sq (by norm_num))
        (by
          intro x hxnotS
          have hxnotR : x ∉ blueSafeRedEnds D.val.1 D.val.2.1 W := fun h => hxnotS (hRS h)
          dsimp only [g]
          change Real.exp ((4 / 100 : ℝ) *
            ((if tapeLowActive D w τ st ∧ x ∈ blueSafeRedEnds D.val.1 D.val.2.1 W then (1 : ℝ) else 0) -
              (275 / 1000 : ℝ) *
                (if tapeLowActive D w τ st ∧ x ∈ blueSafeStarts D.val.1 D.val.2.1 W then (1 : ℝ) else 0))) ≤ _
          simp only [hxnotR, hxnotS, and_false, ↓reduceIte]
          norm_num)
      have hR_ub : ((blueSafeRedEnds D.val.1 D.val.2.1 W).card : ℝ) ≤
          (105 / 100 : ℝ) * (1 / 4 : ℝ) * ((blueSafeStarts D.val.1 D.val.2.1 W).card : ℝ) := by
        simpa [pRed] using hEDR.2.2.2
      have hS_nonneg : (0 : ℝ) ≤ ((blueSafeStarts D.val.1 D.val.2.1 W).card : ℝ) := Nat.cast_nonneg _
      nlinarith
    · have hconst : ∀ x : Fin n, g k pref x = 1 := by
        intro x
        dsimp only [g]
        change Real.exp ((4 / 100 : ℝ) *
          ((if tapeLowActive D w τ st ∧ x ∈ blueSafeRedEnds D.val.1 D.val.2.1 W then (1 : ℝ) else 0) -
            (275 / 1000 : ℝ) *
              (if tapeLowActive D w τ st ∧ x ∈ blueSafeStarts D.val.1 D.val.2.1 W then (1 : ℝ) else 0))) = 1
        simp only [hact, false_and, ↓reduceIte]
        norm_num
      simp [hconst]
lemma supermartingale_lower_mgf_le_one {n : ℕ} [NeZero n] {δ₀ : ℝ}
    (hadm : Phase2Admissible n δ₀) {m : Fin (M_epochs n)} (D : MacroGoodData n δ₀ m)
    (w : Fin (batchLen n δ₀ (m.1 + 1)) → Bool) (τ : ℕ) :
    mean (productLaw (fun _ : Fin (batchLen n δ₀ (m.1 + 1) * D.val.2.2.1.card) =>
      unif (Ω := Fin n)))
      (fun y => Real.exp ((4 / 100 : ℝ) * ((215 / 1000 : ℝ) * tapeND D w τ y - tapeRraw D w τ y))) ≤ 1 := by
  classical
  let N := batchLen n δ₀ (m.1 + 1) * D.val.2.2.1.card
  let g : ∀ k : Fin N, (Fin k.1 → Fin n) → Fin n → ℝ := fun k pref x =>
    let st := tapeStatePrefix D w k.1 pref
    let W := subword (List.ofFn w) (st.t + 1) τ
    Real.exp ((4 / 100 : ℝ) *
      ((215 / 1000 : ℝ) *
          (if tapeLowActive D w τ st ∧ x ∈ blueSafeStarts D.val.1 D.val.2.1 W then (1 : ℝ) else 0) -
        (if tapeLowActive D w τ st ∧ x ∈ blueSafeRedEnds D.val.1 D.val.2.1 W then (1 : ℝ) else 0)))
  have hfunc : ∀ y : Fin N → Fin n,
      Real.exp ((4 / 100 : ℝ) * ((215 / 1000 : ℝ) * tapeND D w τ y - tapeRraw D w τ y)) =
      ∏ k : Fin N, g k (fun j => y ⟨j.1, lt_trans j.isLt k.isLt⟩) (y k) := by
    intro y
    unfold tapeRraw tapeND
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum, Real.exp_sum]
    apply Finset.prod_congr rfl
    intro k _
    dsimp only [g]
    rw [tapeState_eq_prefix D w y k.1 (le_of_lt k.isLt)]
  simp_rw [hfunc]
  apply uniform_pi_predictable_prod_le_one N g
  · intro k pref x
    exact (Real.exp_pos _).le
  · intro k pref
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
    rw [div_le_one hn_pos]
    let st := tapeStatePrefix D w k.1 pref
    let W := subword (List.ofFn w) (st.t + 1) τ
    by_cases hact : tapeLowActive D w τ st
    · have hW_len : W.length ≤ L_max n := by
        have hLm : batchLen n δ₀ (m.1 + 1) ≤ L_max n :=
          le_trans (batchLen_le_L_max_sub_one hadm m.isLt) (Nat.sub_le _ _)
        calc W.length ≤ (List.ofFn w).length := subword_length_le _ _ _
          _ = batchLen n δ₀ (m.1 + 1) := List.length_ofFn
          _ ≤ L_max n := hLm
      have hW_cnt : W.count true < J0Param n := hact.2.2
      have hEDR := D.property.2.2.2.2.2.2.2.1 W hW_len hW_cnt
      have hRS : blueSafeRedEnds D.val.1 D.val.2.1 W ⊆ blueSafeStarts D.val.1 D.val.2.1 W :=
        blueSafeRedEnds_subset_blueSafeStarts D.val.1 D.val.2.1 W
      have hsum_le := sum_three_way_bound
        (blueSafeStarts D.val.1 D.val.2.1 W) (blueSafeRedEnds D.val.1 D.val.2.1 W) hRS (g k pref)
        (cR := 1 + (-(314 / 10000 : ℝ)) + (-(314 / 10000 : ℝ)) ^ 2)
        (cS := 1 + (86 / 10000 : ℝ) + (86 / 10000 : ℝ) ^ 2)
        (by
          intro x hxR
          have hxS := hRS hxR
          dsimp only [g]
          change Real.exp ((4 / 100 : ℝ) *
            ((215 / 1000 : ℝ) *
                (if tapeLowActive D w τ st ∧ x ∈ blueSafeStarts D.val.1 D.val.2.1 W then (1 : ℝ) else 0) -
              (if tapeLowActive D w τ st ∧ x ∈ blueSafeRedEnds D.val.1 D.val.2.1 W then (1 : ℝ) else 0))) ≤ _
          simp only [hact, hxS, hxR, and_self, ↓reduceIte]
          have harg : (4 / 100 : ℝ) * ((215 / 1000 : ℝ) * 1 - (1 : ℝ)) = -(314 / 10000 : ℝ) := by norm_num
          rw [harg]
          exact exp_le_one_add_add_sq (by norm_num))
        (by
          intro x hxSR
          obtain ⟨hxS, hxnotR⟩ := Finset.mem_sdiff.mp hxSR
          dsimp only [g]
          change Real.exp ((4 / 100 : ℝ) *
            ((215 / 1000 : ℝ) *
                (if tapeLowActive D w τ st ∧ x ∈ blueSafeStarts D.val.1 D.val.2.1 W then (1 : ℝ) else 0) -
              (if tapeLowActive D w τ st ∧ x ∈ blueSafeRedEnds D.val.1 D.val.2.1 W then (1 : ℝ) else 0))) ≤ _
          simp only [hact, hxS, hxnotR, and_false, and_self, ↓reduceIte]
          have harg : (4 / 100 : ℝ) * ((215 / 1000 : ℝ) * 1 - (0 : ℝ)) = (86 / 10000 : ℝ) := by norm_num
          rw [harg]
          exact exp_le_one_add_add_sq (by norm_num))
        (by
          intro x hxnotS
          have hxnotR : x ∉ blueSafeRedEnds D.val.1 D.val.2.1 W := fun h => hxnotS (hRS h)
          dsimp only [g]
          change Real.exp ((4 / 100 : ℝ) *
            ((215 / 1000 : ℝ) *
                (if tapeLowActive D w τ st ∧ x ∈ blueSafeStarts D.val.1 D.val.2.1 W then (1 : ℝ) else 0) -
              (if tapeLowActive D w τ st ∧ x ∈ blueSafeRedEnds D.val.1 D.val.2.1 W then (1 : ℝ) else 0))) ≤ _
          simp only [hxnotS, hxnotR, and_false, ↓reduceIte]
          norm_num)
      have hR_lb : (90 / 100 : ℝ) * (1 / 4 : ℝ) * ((blueSafeStarts D.val.1 D.val.2.1 W).card : ℝ) ≤
          ((blueSafeRedEnds D.val.1 D.val.2.1 W).card : ℝ) := by
        simpa [pRed] using hEDR.2.2.1
      have hS_nonneg : (0 : ℝ) ≤ ((blueSafeStarts D.val.1 D.val.2.1 W).card : ℝ) := Nat.cast_nonneg _
      nlinarith
    · have hconst : ∀ x : Fin n, g k pref x = 1 := by
        intro x
        dsimp only [g]
        change Real.exp ((4 / 100 : ℝ) *
          ((215 / 1000 : ℝ) *
              (if tapeLowActive D w τ st ∧ x ∈ blueSafeStarts D.val.1 D.val.2.1 W then (1 : ℝ) else 0) -
            (if tapeLowActive D w τ st ∧ x ∈ blueSafeRedEnds D.val.1 D.val.2.1 W then (1 : ℝ) else 0))) = 1
        simp only [hact, false_and, ↓reduceIte]
        norm_num
      simp [hconst]
private lemma isBlueSafe_patchDFA_congr {n : ℕ} {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (Y : (freshDomain D) → Fin n) :
    ∀ (w : List Bool) (x : Fin n),
      (isBlueSafe (patchDFA D.val.1 (freshDomain D) Y) D.val.2.1 w x ↔ isBlueSafe D.val.1 D.val.2.1 w x) ∧
      (isBlueSafe D.val.1 D.val.2.1 w x → applyWord (patchDFA D.val.1 (freshDomain D) Y) w x = applyWord D.val.1 w x)
  | [], _ => ⟨Iff.rfl, fun _ => rfl⟩
  | c :: ws, x => by
    have hstep : (c = true → D.val.2.1 x = true) → patchDFA D.val.1 (freshDomain D) Y c x = D.val.1 c x := by
      intro hc
      cases c with
      | false => rfl
      | true =>
        have hblue : D.val.2.1 x = true := hc rfl
        have hnot : x ∉ (freshDomain D) := by
          simp [freshDomain, hblue]
        simp [patchDFA, hnot]
    constructor
    · constructor
      · rintro ⟨h1, h2⟩
        refine ⟨h1, ?_⟩
        rw [hstep h1] at h2
        exact (isBlueSafe_patchDFA_congr D Y ws (D.val.1 c x)).1.mp h2
      · rintro ⟨h1, h2⟩
        refine ⟨h1, ?_⟩
        rw [hstep h1]
        exact (isBlueSafe_patchDFA_congr D Y ws (D.val.1 c x)).1.mpr h2
    · rintro ⟨h1, h2⟩
      simp only [applyWord_cons, hstep h1]
      exact (isBlueSafe_patchDFA_congr D Y ws (D.val.1 c x)).2 h2
lemma freshBirthBlue_tape_bounds {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (w : Fin (batchLen n δ₀ (m.1 + 1)) → Bool)
    (Y_t : (freshDomain D) → Fin n) (ξ : Fin (batchLen n δ₀ (m.1 + 1) * D.val.2.2.1.card) → Fin n)
    {τ : ℕ} (hτ : τ ≤ batchLen n δ₀ (m.1 + 1)) :
    let y := tapeOf D w Y_t ξ
    let A_t := patchDFA D.val.1 (freshDomain D) Y_t
    let wL := List.ofFn w
    let Af := freshBirthBlue A_t D.val.2.1 D.val.2.2.1 D.val.2.2.2 wL τ
    let AfR := Af.filter (fun z => D.val.2.1 z = false)
    (Af.card : ℝ) ≤ tapeND D w τ y + (badHighSet D w y).card ∧
    (AfR.card : ℝ) ≤ tapeRraw D w τ y + (badHighSet D w y).card ∧
    tapeND D w τ y ≤ (D.val.2.2.1.card : ℝ) + (badRepSet D w y).card ∧
    tapeRraw D w τ y ≤ (AfR.card : ℝ) + (badRepSet D w y).card := by
  classical
  let L := batchLen n δ₀ (m.1 + 1)
  let Ncap := L * D.val.2.2.1.card
  let y := tapeOf D w Y_t ξ
  let A_t := patchDFA D.val.1 (freshDomain D) Y_t
  let wL := List.ofFn w
  let Af := freshBirthBlue A_t D.val.2.1 D.val.2.2.1 D.val.2.2.2 wL τ
  let AfR := Af.filter (fun z => D.val.2.1 z = false)
  let st : Fin Ncap → TapeState n := fun i => tapeState D w y i.1 (le_of_lt i.isLt)
  let I_low : Finset (Fin Ncap) :=
    Finset.univ.filter (fun i =>
      tapeLowActive D w τ (st i) ∧ y i ∈ blueSafeStarts D.val.1 D.val.2.1 (subword wL ((st i).t + 1) τ))
  let I_red : Finset (Fin Ncap) :=
    Finset.univ.filter (fun i =>
      tapeLowActive D w τ (st i) ∧ y i ∈ blueSafeRedEnds D.val.1 D.val.2.1 (subword wL ((st i).t + 1) τ))
  have htapeND : tapeND D w τ y = (I_low.card : ℝ) := by
    unfold tapeND
    simp only [Finset.sum_boole, Nat.cast_inj]
    congr 1
  have htapeRraw : tapeRraw D w τ y = (I_red.card : ℝ) := by
    unfold tapeRraw
    simp only [Finset.sum_boole, Nat.cast_inj]
    congr 1
  let φ_low : Fin Ncap → Fin n := fun i => applyWord D.val.1 (subword wL ((st i).t + 1) τ) (y i)
  let φ_high : (Fin Ncap × Fin L × Fin (L + 1)) → Fin n :=
    fun p => applyWord D.val.1 (subword wL (p.2.1.1 + 1) p.2.2.1) (y p.1)
  have hAf_decomp : ∀ z ∈ Af,
      (∃ i ∈ I_low, φ_low i = z ∧ (D.val.2.1 z = false → i ∈ I_red)) ∨
      (∃ p ∈ badHighSet D w y, φ_high p = z) := by
    intro z hz
    have hz' := Finset.mem_filter.mp hz
    rcases hz'.2 with ⟨t, ht_lt_τ, hwt, v, hvF, hsurvBlue, happly⟩
    have ht_lt_L : t < L := lt_of_lt_of_le ht_lt_τ hτ
    obtain ⟨i, vR, hvR_eq, hact, hst_t, hyi⟩ :=
      tapeOf_exists_active_of_fresh D w Y_t ξ ht_lt_L hwt hvF
    change (st i).t = t at hst_t
    change y i = A_t true v at hyi
    have hq_ne : (st i).queue ≠ [] := by
      intro hq
      have hnone := tapeActiveVert_eq_none D w y i hq
      rw [hnone] at hact
      cases hact
    have hW_eq : (wL.drop (t + 1)).take (τ - (t + 1)) = subword wL (t + 1) τ := rfl
    rw [hW_eq, ← hyi] at hsurvBlue happly
    have hbs_At : isBlueSafe A_t D.val.2.1 (subword wL (t + 1) τ) (y i) :=
      (survivesInBlue_iff_isBlueSafe A_t D.val.2.1 _ _).mp hsurvBlue
    have hcongr := isBlueSafe_patchDFA_congr D Y_t (subword wL (t + 1) τ) (y i)
    have hbs_A0 : isBlueSafe D.val.1 D.val.2.1 (subword wL (t + 1) τ) (y i) := hcongr.1.mp hbs_At
    have happly_A0 : applyWord D.val.1 (subword wL (t + 1) τ) (y i) = z :=
      (hcongr.2 hbs_A0).symm.trans happly
    have hyi_starts : y i ∈ blueSafeStarts D.val.1 D.val.2.1 (subword wL (t + 1) τ) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbs_A0⟩
    by_cases hcnt : (subword wL (t + 1) τ).count true < J0Param n
    · left
      have hlow : tapeLowActive D w τ (st i) := ⟨hq_ne, by rw [hst_t]; exact ht_lt_τ, by rw [hst_t]; exact hcnt⟩
      refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlow, by rw [hst_t]; exact hyi_starts⟩,
        by dsimp only [φ_low]; rw [hst_t]; exact happly_A0, ?_⟩
      intro hχz
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlow, ?_⟩
      rw [hst_t]
      exact Finset.mem_filter.mpr ⟨hyi_starts, by rw [happly_A0]; exact hχz⟩
    · right
      have hge : J0Param n ≤ (subword wL (t + 1) τ).count true := not_lt.mp hcnt
      let p : Fin Ncap × Fin L × Fin (L + 1) := (i, ⟨t, ht_lt_L⟩, ⟨τ, Nat.lt_succ_of_le hτ⟩)
      refine ⟨p, ?_, happly_A0⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht_lt_τ, hge, hyi_starts⟩
  have h1_nat : Af.card ≤ I_low.card + (badHighSet D w y).card := by
    have hsub : Af ⊆ I_low.image φ_low ∪ (badHighSet D w y).image φ_high := by
      intro z hz
      rcases hAf_decomp z hz with ⟨i, hi, hφ, _⟩ | ⟨p, hp, hφ⟩
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, hi, hφ⟩)
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p, hp, hφ⟩)
    calc Af.card ≤ (I_low.image φ_low ∪ (badHighSet D w y).image φ_high).card := Finset.card_le_card hsub
      _ ≤ (I_low.image φ_low).card + ((badHighSet D w y).image φ_high).card := Finset.card_union_le _ _
      _ ≤ I_low.card + (badHighSet D w y).card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
  have h2_nat : AfR.card ≤ I_red.card + (badHighSet D w y).card := by
    have hsub : AfR ⊆ I_red.image φ_low ∪ (badHighSet D w y).image φ_high := by
      intro z hz
      obtain ⟨hzAf, hχz⟩ := Finset.mem_filter.mp hz
      rcases hAf_decomp z hzAf with ⟨i, _, hφ, hired⟩ | ⟨p, hp, hφ⟩
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, hired hχz, hφ⟩)
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p, hp, hφ⟩)
    calc AfR.card ≤ (I_red.image φ_low ∪ (badHighSet D w y).image φ_high).card := Finset.card_le_card hsub
      _ ≤ (I_red.image φ_low).card + ((badHighSet D w y).image φ_high).card := Finset.card_union_le _ _
      _ ≤ I_red.card + (badHighSet D w y).card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
  have hI_low_mem_Af : ∀ i ∈ I_low, φ_low i ∈ Af := by
    intro i hi
    obtain ⟨_, hlow, hyi_starts⟩ := Finset.mem_filter.mp hi
    have hq_ne : (st i).queue ≠ [] := hlow.1
    cases hq : (st i).queue with
    | nil => exact absurd hq hq_ne
    | cons v0 rest =>
      have hv0F := ((tapeState_basicInv D w y i.1 (le_of_lt i.isLt)).2.2.2.2.2.1 v0 (by rw [hq]; simp)).1
      have hU := (tapeState_basicInv D w y i.1 (le_of_lt i.isLt)).2.2.1
      have hf := Finset.mem_filter.mp hv0F
      let vR : (freshDomain D) := ⟨v0, Finset.mem_filter.mpr ⟨Finset.mem_univ v0, hf.2.1, fun h => hf.2.2 (hU h)⟩⟩
      have hact : tapeActiveVert D w y i = some vR := tapeActiveVert_eq_some D w y i (v := vR) hq
      obtain ⟨_, hwt, hvF, _, hyi⟩ := tapeOf_active_spec D w Y_t ξ i vR hact
      change y i = A_t true vR.1 at hyi
      have hbs_A0 : isBlueSafe D.val.1 D.val.2.1 (subword wL ((st i).t + 1) τ) (y i) :=
        (Finset.mem_filter.mp hyi_starts).2
      have hcongr := isBlueSafe_patchDFA_congr D Y_t (subword wL ((st i).t + 1) τ) (y i)
      have hbs_At : isBlueSafe A_t D.val.2.1 (subword wL ((st i).t + 1) τ) (A_t true vR.1) := by
        rw [← hyi]; exact hcongr.1.mpr hbs_A0
      have hsurvBlue : survivesInBlue A_t D.val.2.1 (subword wL ((st i).t + 1) τ) (A_t true vR.1) :=
        (survivesInBlue_iff_isBlueSafe A_t D.val.2.1 _ _).mpr hbs_At
      have happly_At : applyWord A_t (subword wL ((st i).t + 1) τ) (A_t true vR.1) = φ_low i := by
        rw [← hyi]; exact hcongr.2 hbs_A0
      have hmem_det : φ_low i ∈ detStateAt A_t D.val.2.1 D.val.2.2.1 D.val.2.2.2 wL τ := by
        have hv_det : vR.1 ∈ detStateAt A_t D.val.2.1 D.val.2.2.1 D.val.2.2.2 wL (st i).t :=
          (Finset.mem_filter.mp hvF).1
        obtain ⟨x₀, hx₀, hx₀_eq⟩ := (mem_detStateAt_iff A_t D.val.2.1 D.val.2.2.1 D.val.2.2.2 wL (st i).t vR.1).mp hv_det
        refine (mem_detStateAt_iff A_t D.val.2.1 D.val.2.2.1 D.val.2.2.2 wL τ (φ_low i)).mpr ⟨x₀, hx₀, ?_⟩
        rw [← applyWord_subword_eq A_t wL (Nat.succ_le_of_lt hlow.2.1) x₀,
          applyWord_take_succ_step1 A_t wL hwt x₀, hx₀_eq, happly_At]
      exact Finset.mem_filter.mpr ⟨hmem_det, (st i).t, hlow.2.1, hwt, vR.1, hvF, hsurvBlue, happly_At⟩
  have hpairs_le :
      ((I_low ×ˢ I_low).filter (fun p => p.1 < p.2 ∧ φ_low p.1 = φ_low p.2)).card ≤
        (badRepSet D w y).card := by
    let P_low := (I_low ×ˢ I_low).filter (fun p => p.1 < p.2 ∧ φ_low p.1 = φ_low p.2)
    by_cases hLpos : 0 < L
    · let ψ : Fin Ncap × Fin Ncap → Fin Ncap × Fin Ncap × Fin L × Fin L × Fin (L + 1) :=
        fun p => (p.1, p.2, ⟨(st p.1).t % L, Nat.mod_lt _ hLpos⟩,
          ⟨(st p.2).t % L, Nat.mod_lt _ hLpos⟩, ⟨τ, Nat.lt_succ_of_le hτ⟩)
      apply Finset.card_le_card_of_injOn ψ
      · intro p hp
        obtain ⟨hp_prod, hij, hφeq⟩ := Finset.mem_filter.mp hp
        obtain ⟨hi, hj⟩ := Finset.mem_product.mp hp_prod
        obtain ⟨_, hlow_i, hyi_s⟩ := Finset.mem_filter.mp hi
        obtain ⟨_, hlow_j, hyj_s⟩ := Finset.mem_filter.mp hj
        have hti_lt : (st p.1).t < L := lt_of_lt_of_le hlow_i.2.1 hτ
        have htj_lt : (st p.2).t < L := lt_of_lt_of_le hlow_j.2.1 hτ
        have hti_mod : (st p.1).t % L = (st p.1).t := Nat.mod_eq_of_lt hti_lt
        have htj_mod : (st p.2).t % L = (st p.2).t := Nat.mod_eq_of_lt htj_lt
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        dsimp only [ψ]
        rw [hti_mod, htj_mod]
        exact ⟨hij, hlow_i.2.1, hlow_j.2.1, hyi_s, hyj_s, hφeq⟩
      · intro p₁ _ p₂ _ heq
        dsimp only [ψ] at heq
        have h1 : p₁.1 = p₂.1 := (Prod.mk.inj heq).1
        have h2 : p₁.2 = p₂.2 := (Prod.mk.inj (Prod.mk.inj heq).2).1
        exact Prod.ext h1 h2
    · have hPempty : P_low = ∅ := by
        ext p
        simp only [Finset.notMem_empty, iff_false]
        intro hp
        have hi := (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
        have hti := (Finset.mem_filter.mp hi).2.1.2.1
        omega
      change P_low.card ≤ _
      rw [hPempty, Finset.card_empty]
      exact Nat.zero_le _
  have h3_nat : I_low.card ≤ D.val.2.2.1.card + (badRepSet D w y).card := by
    have hcard := card_le_card_image_add_pairs I_low φ_low
    have himg : (I_low.image φ_low).card ≤ D.val.2.2.1.card := by
      have hsub : I_low.image φ_low ⊆ detStateAt A_t D.val.2.1 D.val.2.2.1 D.val.2.2.2 wL τ := by
        intro z hz
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
        exact (Finset.mem_filter.mp (hI_low_mem_Af i hi)).1
      calc (I_low.image φ_low).card
          ≤ (detStateAt A_t D.val.2.1 D.val.2.2.1 D.val.2.2.2 wL τ).card := Finset.card_le_card hsub
        _ = (D.val.2.2.1.image (applyWord A_t (wL.take τ))).card := by
            unfold detStateAt; rw [detRun_fst_eq_image]
        _ ≤ D.val.2.2.1.card := Finset.card_image_le
    exact le_trans hcard (Nat.add_le_add himg hpairs_le)
  have h4_nat : I_red.card ≤ AfR.card + (badRepSet D w y).card := by
    have hcard := card_le_card_image_add_pairs I_red φ_low
    have hI_red_sub : I_red ⊆ I_low := by
      intro i hi
      obtain ⟨_, hlow, hyi_r⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hlow, blueSafeRedEnds_subset_blueSafeStarts D.val.1 D.val.2.1 _ hyi_r⟩
    have himg : (I_red.image φ_low).card ≤ AfR.card := by
      apply Finset.card_le_card
      intro z hz
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
      have hmemAf := hI_low_mem_Af i (hI_red_sub hi)
      have hyi_r := (Finset.mem_filter.mp hi).2.2
      have hχ : D.val.2.1 (φ_low i) = false := (Finset.mem_filter.mp hyi_r).2
      exact Finset.mem_filter.mpr ⟨hmemAf, hχ⟩
    have hpairs_red :
        ((I_red ×ˢ I_red).filter (fun p => p.1 < p.2 ∧ φ_low p.1 = φ_low p.2)).card ≤
          (badRepSet D w y).card := by
      refine le_trans (Finset.card_le_card ?_) hpairs_le
      intro p hp
      obtain ⟨hp_prod, hrest⟩ := Finset.mem_filter.mp hp
      obtain ⟨hi, hj⟩ := Finset.mem_product.mp hp_prod
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hI_red_sub hi, hI_red_sub hj⟩, hrest⟩
    exact le_trans hcard (Nat.add_le_add himg hpairs_red)
  dsimp only
  rw [htapeND, htapeRraw]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> exact_mod_cast (by first | exact h1_nat | exact h2_nat | exact h3_nat | exact h4_nat)
end SzykulaAvgReset.Step1
namespace SzykulaAvgReset
open Finset BigOperators Step1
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
private lemma n_ge_two_pow_500_real {n : ℕ} (hn : N0 ≤ n) :
    (2 : ℝ) ^ (500 : ℕ) ≤ (n : ℝ) := by
  have h : (2 ^ 500 : ℕ) ≤ n := hn
  exact_mod_cast h
private lemma two_pow_50_le_n_rpow_one_tenth {n : ℕ} (hn : N0 ≤ n) :
    (2 : ℝ) ^ (50 : ℕ) ≤ (n : ℝ) ^ ((1 : ℝ) / 10) := by
  have hnR : (2 : ℝ) ^ (500 : ℕ) ≤ (n : ℝ) := n_ge_two_pow_500_real hn
  have hn_nn : (0 : ℝ) ≤ (n : ℝ) := by positivity
  rw [← pow_le_pow_iff_left₀ (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (50 : ℕ))
    (Real.rpow_nonneg hn_nn _) (by norm_num : (10 : ℕ) ≠ 0)]
  rw [← pow_mul, ← Real.rpow_natCast ((n : ℝ) ^ ((1 : ℝ) / 10)) 10, ← Real.rpow_mul hn_nn]
  norm_num
  exact hnR
private lemma two_pow_125_le_n_rpow_quarter {n : ℕ} (hn : N0 ≤ n) :
    (2 : ℝ) ^ (125 : ℕ) ≤ (n : ℝ) ^ ((1 : ℝ) / 4) := by
  have hnR : (2 : ℝ) ^ (500 : ℕ) ≤ (n : ℝ) := n_ge_two_pow_500_real hn
  have hn_nn : (0 : ℝ) ≤ (n : ℝ) := by positivity
  rw [← pow_le_pow_iff_left₀ (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (125 : ℕ))
    (Real.rpow_nonneg hn_nn _) (by norm_num : (4 : ℕ) ≠ 0)]
  rw [← pow_mul, ← Real.rpow_natCast ((n : ℝ) ^ ((1 : ℝ) / 4)) 4, ← Real.rpow_mul hn_nn]
  norm_num
  exact hnR
private lemma c_cyc_le_two_rpow_quarter {n : ℕ} (hn : N0 ≤ n) :
    (c_cyc n : ℝ) ≤ 2 * (n : ℝ) ^ ((1 : ℝ) / 4) := by
  have hq : (2 : ℝ) ^ (125 : ℕ) ≤ (n : ℝ) ^ ((1 : ℝ) / 4) := two_pow_125_le_n_rpow_quarter hn
  have h1 : (1 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 4) := le_trans (by norm_num) hq
  have hc : (c_cyc n : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 4) + 1 :=
    le_of_lt (Nat.ceil_lt_add_one (by positivity))
  linarith only [hc, h1]
private lemma L_max_cube_le_n_rpow_eighth {n : ℕ} (hn : N0 ≤ n) :
    (L_max n : ℝ) ^ 3 ≤ (n : ℝ) ^ ((1 : ℝ) / 8) := by
  have hL9 : 200 * (L_max n : ℝ) ^ 9 ≤ (n : ℝ) ^ ((3 : ℝ) / 8) := two_hundred_L_max_pow_nine_le hn
  have hn_nn : (0 : ℝ) ≤ (n : ℝ) := by positivity
  rw [← pow_le_pow_iff_left₀ (by positivity : (0 : ℝ) ≤ (L_max n : ℝ) ^ 3)
    (Real.rpow_nonneg hn_nn _) (by norm_num : (3 : ℕ) ≠ 0)]
  rw [← pow_mul, ← Real.rpow_natCast ((n : ℝ) ^ ((1 : ℝ) / 8)) 3, ← Real.rpow_mul hn_nn]
  norm_num
  have hnn : (0 : ℝ) ≤ (L_max n : ℝ) ^ 9 := by positivity
  linarith only [hL9, hnn]
private lemma sEpoch_le_half_delta0Base_rpow_half {n : ℕ} {δ₀ : ℝ}
    (hadm : Phase2Admissible n δ₀) {m : Fin (M_epochs n)} :
    sEpoch n δ₀ (m.1 + 1) ≤ (241 / 20000000 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 2) := by
  unfold sEpoch
  have h2pow : (2 : ℝ) ^ (-((m.1 + 1 : ℕ) : ℤ)) ≤ (1 / 2 : ℝ) := by
    rw [zpow_neg, zpow_natCast]
    have h1 : (2 : ℝ) ^ (1 : ℕ) ≤ (2 : ℝ) ^ (m.1 + 1) :=
      pow_le_pow_right₀ (by norm_num) (Nat.succ_pos m.1)
    have h2 : (1 / 2 : ℝ) = ((2 : ℝ) ^ (1 : ℕ))⁻¹ := by norm_num
    rw [h2]
    exact inv_anti₀ (by norm_num) h1
  have hδ0_pos : 0 < δ₀ := hadm.2.1
  have hδ0_le : δ₀ ≤ (241 / 10000000 : ℝ) := hadm.2.2.1
  have hsqrt : Real.sqrt (n : ℝ) = (n : ℝ) ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow (n : ℝ)
  rw [hsqrt]
  have hprod : (2 : ℝ) ^ (-((m.1 + 1 : ℕ) : ℤ)) * δ₀ ≤ (241 / 20000000 : ℝ) := by
    calc (2 : ℝ) ^ (-((m.1 + 1 : ℕ) : ℤ)) * δ₀
        ≤ (1 / 2 : ℝ) * (241 / 10000000 : ℝ) := by
          exact mul_le_mul h2pow hδ0_le (le_of_lt hδ0_pos) (by norm_num)
      _ = (241 / 20000000 : ℝ) := by norm_num
  exact mul_le_mul_of_nonneg_right hprod (Real.rpow_nonneg (Nat.cast_nonneg n) _)
private lemma goodTildeBlock_of_not_bad_tape {n : ℕ} [NeZero n] {δ₀ : ℝ}
    (hadm : Phase2Admissible n δ₀) {m : Fin (M_epochs n)} (D : MacroGoodData n δ₀ m)
    (w : Fin (batchLen n δ₀ (m.1 + 1)) → Bool)
    (Y_t : (freshDomain D) → Fin n)
    (ξ : Fin (batchLen n δ₀ (m.1 + 1) * D.val.2.2.1.card) → Fin n) :
    let L := batchLen n δ₀ (m.1 + 1)
    let sm := sEpoch n δ₀ (m.1 + 1)
    let y := tapeOf D w Y_t ξ
    ¬ (((badASet D w y).card + (badB1Set D w y).card + (badB2Set D w y).card : ℝ) >
        (1 / 1000 : ℝ) * sm) →
    ¬ (((badRepSet D w y).card : ℝ) > (1 / 1000 : ℝ) * sm) →
    ¬ (((badHighSet D w y).card : ℝ) > (1 / 1000 : ℝ) * sm) →
    ¬ (∃ τ : Fin (L + 1),
        tapeRraw D w τ.1 y - (275 / 1000 : ℝ) * tapeND D w τ.1 y > (15 / 1000 : ℝ) * sm) →
    ¬ (∃ τ : Fin (L + 1),
        (215 / 1000 : ℝ) * tapeND D w τ.1 y - tapeRraw D w τ.1 y > (3 / 1000 : ℝ) * sm) →
    goodTildeBlock D w Y_t := by
  classical
  intro L sm y hrare hrep hhigh hhi hlo
  push Not at hrare hrep hhigh hhi hlo
  have hsm_nn : 0 ≤ sm := by unfold sm sEpoch; have := hadm.2.1; positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t ht
    have ht_le : t ≤ L := le_of_lt ht
    have ht_len : t < (List.ofFn w).length := by simpa [L] using ht
    have hsub := freshRemAt_subset_freshBirthBlue_red_union_rareHopEndStates
      (patchDFA D.val.1 (freshDomain D) Y_t) D.val.2.1 D.val.2.2.1 D.val.2.2.2 (List.ofFn w) ht_len
    have hcard_nat : (freshRemAt (patchDFA D.val.1 (freshDomain D) Y_t) D.val.2.1 D.val.2.2.1 D.val.2.2.2 (List.ofFn w) t).card ≤
        ((freshBirthBlue (patchDFA D.val.1 (freshDomain D) Y_t) D.val.2.1 D.val.2.2.1 D.val.2.2.2 (List.ofFn w) t).filter
          (fun z => D.val.2.1 z = false)).card +
        (rareHopEndStates (patchDFA D.val.1 (freshDomain D) Y_t) D.val.2.1 D.val.2.2.1 D.val.2.2.2 (List.ofFn w) t).card :=
      le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
    have hcard : ((freshRemAt (patchDFA D.val.1 (freshDomain D) Y_t) D.val.2.1 D.val.2.2.1 D.val.2.2.2 (List.ofFn w) t).card : ℝ) ≤
        (((freshBirthBlue (patchDFA D.val.1 (freshDomain D) Y_t) D.val.2.1 D.val.2.2.1 D.val.2.2.2 (List.ofFn w) t).filter
          (fun z => D.val.2.1 z = false)).card : ℝ) +
        ((rareHopEndStates (patchDFA D.val.1 (freshDomain D) Y_t) D.val.2.1 D.val.2.2.1 D.val.2.2.2 (List.ofFn w) t).card : ℝ) := by
      exact_mod_cast hcard_nat
    have htb := freshBirthBlue_tape_bounds D w Y_t ξ ht_le
    have htb_R : (((freshBirthBlue (patchDFA D.val.1 (freshDomain D) Y_t) D.val.2.1 D.val.2.2.1 D.val.2.2.2 (List.ofFn w) t).filter
          (fun z => D.val.2.1 z = false)).card : ℝ) ≤ tapeRraw D w t y + ((badHighSet D w y).card : ℝ) := htb.2.1
    have htb_ND : tapeND D w t y ≤ (D.val.2.2.1.card : ℝ) + ((badRepSet D w y).card : ℝ) := htb.2.2.1
    have hS0 : (D.val.2.2.1.card : ℝ) ≤ 2 * sm := D.property.2.2.2.2.2.2.2.2.1
    have hhi_t : tapeRraw D w t y - (275 / 1000 : ℝ) * tapeND D w t y ≤ (15 / 1000 : ℝ) * sm :=
      hhi ⟨t, Nat.lt_succ_of_le ht_le⟩
    have hrare_t : ((rareHopEndStates (patchDFA D.val.1 (freshDomain D) Y_t) D.val.2.1 D.val.2.2.1 D.val.2.2.2 (List.ofFn w) t).card : ℝ) ≤
        ((badASet D w y).card : ℝ) + ((badB1Set D w y).card : ℝ) + ((badB2Set D w y).card : ℝ) := by
      exact_mod_cast rareHopEndStates_card_le_bad D w Y_t ξ ht_le
    linarith only [hcard, htb_R, htb_ND, hS0, hhi_t, hrare_t, hrare, hrep, hhigh, hsm_nn]
  · intro τ hτ
    have hrare_τ : ((rareHopEndStates (patchDFA D.val.1 (freshDomain D) Y_t) D.val.2.1 D.val.2.2.1 D.val.2.2.2 (List.ofFn w) τ).card : ℝ) ≤
        ((badASet D w y).card : ℝ) + ((badB1Set D w y).card : ℝ) + ((badB2Set D w y).card : ℝ) := by
      exact_mod_cast rareHopEndStates_card_le_bad D w Y_t ξ hτ
    linarith only [hrare_τ, hrare]
  · intro τ hτ
    have hhit_τ : ((freshBlueHitDeltaU (patchDFA D.val.1 (freshDomain D) Y_t) D.val.2.1 D.val.2.2.1 D.val.2.2.2 (List.ofFn w) τ).card : ℝ) ≤
        ((badASet D w y).card : ℝ) + ((badB1Set D w y).card : ℝ) + ((badB2Set D w y).card : ℝ) := by
      exact_mod_cast freshBlueHitDeltaU_card_le_bad D w Y_t ξ hτ
    linarith only [hhit_τ, hrare]
  · intro τ hτ
    have htb := freshBirthBlue_tape_bounds D w Y_t ξ hτ
    have htb_Af : ((freshBirthBlue (patchDFA D.val.1 (freshDomain D) Y_t) D.val.2.1 D.val.2.2.1 D.val.2.2.2 (List.ofFn w) τ).card : ℝ) ≤
        tapeND D w τ y + ((badHighSet D w y).card : ℝ) := htb.1
    have htb_Rlo : tapeRraw D w τ y ≤
        (((freshBirthBlue (patchDFA D.val.1 (freshDomain D) Y_t) D.val.2.1 D.val.2.2.1 D.val.2.2.2 (List.ofFn w) τ).filter
          (fun z => D.val.2.1 z = false)).card : ℝ) + ((badRepSet D w y).card : ℝ) := htb.2.2.2
    have hlo_τ : (215 / 1000 : ℝ) * tapeND D w τ y - tapeRraw D w τ y ≤ (3 / 1000 : ℝ) * sm :=
      hlo ⟨τ, Nat.lt_succ_of_le hτ⟩
    linarith only [htb_Af, htb_Rlo, hlo_τ, hrep, hhigh, hsm_nn]
private lemma supermartingale_union_prob_le {n : ℕ} [NeZero n] {δ₀ : ℝ}
    (hadm : Phase2Admissible n δ₀) {m : Fin (M_epochs n)} (D : MacroGoodData n δ₀ m)
    {c : ℝ} (hc : (12 / 100000 : ℝ) ≤ c)
    (X : ℕ → (Fin (batchLen n δ₀ (m.1 + 1) * D.val.2.2.1.card) → Fin n) → ℝ)
    (hmgf : ∀ τ : ℕ,
      mean (productLaw (fun _ : Fin (batchLen n δ₀ (m.1 + 1) * D.val.2.2.1.card) =>
        unif (Ω := Fin n)))
        (fun y => Real.exp ((4 / 100 : ℝ) * X τ y)) ≤ 1) :
    let L := batchLen n δ₀ (m.1 + 1)
    let sm := sEpoch n δ₀ (m.1 + 1)
    mass (productLaw (fun _ : Fin (L * D.val.2.2.1.card) => unif (Ω := Fin n)))
      (fun y => ∃ τ : Fin (L + 1), (4 / 100 : ℝ) * X τ.1 y > c * sm) ≤
      (1 / 10000 : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 8) := by
  classical
  intro L sm
  let Pξ := productLaw (fun _ : Fin (L * D.val.2.2.1.card) => unif (Ω := Fin n))
  have hn_pos : (0 : ℝ) < (n : ℝ) := n_pos_of_admissible hadm
  have hn_nn : (0 : ℝ) ≤ (n : ℝ) := le_of_lt hn_pos
  have hsm_log : 1000000 * Real.log (n : ℝ) ≤ sm := sm_ge_log_n_step1 hadm
  have hlog_pos : 0 < Real.log (n : ℝ) := by
    have h1 : (1 : ℝ) < (n : ℝ) :=
      lt_of_lt_of_le (one_lt_pow₀ (by norm_num) (by norm_num)) (n_ge_two_pow_500_real hadm.1)
    exact Real.log_pos h1
  have hsm_pos : 0 < sm := by linarith only [hsm_log, hlog_pos]
  have hcs_ge : 2 * Real.log (n : ℝ) ≤ c * sm := by
    calc 2 * Real.log (n : ℝ)
        ≤ (12 / 100000 : ℝ) * (1000000 * Real.log (n : ℝ)) := by linarith only [hlog_pos]
      _ ≤ (12 / 100000 : ℝ) * sm := mul_le_mul_of_nonneg_left hsm_log (by norm_num)
      _ ≤ c * sm := mul_le_mul_of_nonneg_right hc (le_of_lt hsm_pos)
  have hexp_le : Real.exp (-(c * sm)) ≤ (n : ℝ) ^ (-(2 : ℝ)) := by
    calc Real.exp (-(c * sm))
        ≤ Real.exp (-(2 * Real.log (n : ℝ))) := Real.exp_le_exp.mpr (by linarith only [hcs_ge])
      _ = Real.exp (Real.log (n : ℝ) * (-(2 : ℝ))) := by congr 1; ring
      _ = (n : ℝ) ^ (-(2 : ℝ)) := (Real.rpow_def_of_pos hn_pos (-(2 : ℝ))).symm
  have hterm : ∀ τ : Fin (L + 1),
      mass Pξ (fun y => (4 / 100 : ℝ) * X τ.1 y > c * sm) ≤ (n : ℝ) ^ (-(2 : ℝ)) := by
    intro τ
    have hmono : mass Pξ (fun y => (4 / 100 : ℝ) * X τ.1 y > c * sm) ≤
        mass Pξ (fun y => Real.exp (c * sm) ≤ Real.exp ((4 / 100 : ℝ) * X τ.1 y)) :=
      Pξ.prob_mono (fun y hy => Real.exp_le_exp.mpr (le_of_lt hy))
    have hmk := Pξ.markov (f := fun y => Real.exp ((4 / 100 : ℝ) * X τ.1 y))
      (fun _ => le_of_lt (Real.exp_pos _)) (Real.exp_pos (c * sm))
    calc mass Pξ (fun y => (4 / 100 : ℝ) * X τ.1 y > c * sm)
        ≤ mean Pξ (fun y => Real.exp ((4 / 100 : ℝ) * X τ.1 y)) / Real.exp (c * sm) :=
          le_trans hmono hmk
      _ ≤ 1 / Real.exp (c * sm) := div_le_div_of_nonneg_right (hmgf τ.1) (le_of_lt (Real.exp_pos _))
      _ = Real.exp (-(c * sm)) := by rw [one_div, Real.exp_neg]
      _ ≤ (n : ℝ) ^ (-(2 : ℝ)) := hexp_le
  have hunion : mass Pξ (fun y => ∃ τ : Fin (L + 1), (4 / 100 : ℝ) * X τ.1 y > c * sm) ≤
      ∑ τ : Fin (L + 1), mass Pξ (fun y => (4 / 100 : ℝ) * X τ.1 y > c * sm) := by
    calc mass Pξ (fun y => ∃ τ : Fin (L + 1), (4 / 100 : ℝ) * X τ.1 y > c * sm)
        ≤ mass Pξ (fun y => ∃ τ ∈ (Finset.univ : Finset (Fin (L + 1))),
            (4 / 100 : ℝ) * X τ.1 y > c * sm) :=
          Pξ.prob_mono (fun y ⟨τ, hτ⟩ => ⟨τ, Finset.mem_univ τ, hτ⟩)
      _ ≤ ∑ τ : Fin (L + 1), mass Pξ (fun y => (4 / 100 : ℝ) * X τ.1 y > c * sm) :=
          Pξ.prob_exists_finset_le Finset.univ _
  have hsum : ∑ τ : Fin (L + 1), mass Pξ (fun y => (4 / 100 : ℝ) * X τ.1 y > c * sm) ≤
      ((L : ℝ) + 1) * (n : ℝ) ^ (-(2 : ℝ)) := by
    calc ∑ τ : Fin (L + 1), mass Pξ (fun y => (4 / 100 : ℝ) * X τ.1 y > c * sm)
        ≤ ∑ _τ : Fin (L + 1), (n : ℝ) ^ (-(2 : ℝ)) := Finset.sum_le_sum (fun τ _ => hterm τ)
      _ = ((L + 1 : ℕ) : ℝ) * (n : ℝ) ^ (-(2 : ℝ)) := by simp [Finset.sum_const, nsmul_eq_mul]
      _ = ((L : ℝ) + 1) * (n : ℝ) ^ (-(2 : ℝ)) := by push_cast; ring
  have hL_le : (L : ℝ) ≤ (L_max n : ℝ) := by
    exact_mod_cast le_trans (batchLen_le_L_max_sub_one hadm (Nat.succ_le_of_lt m.isLt)) (Nat.sub_le _ _)
  have hLmax_ge : (1000 : ℝ) ≤ (L_max n : ℝ) := L_max_ge_1000 hadm.1
  have hL1_le : (L : ℝ) + 1 ≤ (1 / 100 : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 8) := by
    have h1 : (L : ℝ) + 1 ≤ 2 * (L_max n : ℝ) := by linarith only [hL_le, hLmax_ge]
    have h2 : (L_max n : ℝ) ≤ (L_max n : ℝ) ^ 9 := by
      simpa using (pow_le_pow_right₀ (by linarith only [hLmax_ge] : (1 : ℝ) ≤ (L_max n : ℝ))
        (by norm_num : (1 : ℕ) ≤ 9))
    have hL9 : 200 * (L_max n : ℝ) ^ 9 ≤ (n : ℝ) ^ ((3 : ℝ) / 8) := two_hundred_L_max_pow_nine_le hadm.1
    linarith only [h1, h2, hL9]
  have hn_rpow_32 : (100 : ℝ) ≤ (n : ℝ) ^ ((3 : ℝ) / 2) := by
    have hnR : (2 : ℝ) ^ (500 : ℕ) ≤ (n : ℝ) := n_ge_two_pow_500_real hadm.1
    have h1 : (100 : ℝ) ≤ (n : ℝ) :=
      le_trans (le_trans (by norm_num : (100 : ℝ) ≤ (2 : ℝ) ^ (7 : ℕ))
        (pow_le_pow_right₀ (by norm_num) (by norm_num : 7 ≤ 500))) hnR
    have h2 : (n : ℝ) ^ (1 : ℝ) ≤ (n : ℝ) ^ ((3 : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith only [h1]) (by norm_num)
    rw [Real.rpow_one] at h2
    exact le_trans h1 h2
  have hn_inv_32 : (n : ℝ) ^ (-(3 : ℝ) / 2) ≤ (1 / 100 : ℝ) := by
    rw [show (-(3 : ℝ) / 2) = -((3 : ℝ) / 2) by ring, Real.rpow_neg hn_nn]
    rw [inv_le_comm₀ (Real.rpow_pos_of_pos hn_pos _) (by norm_num)]
    linarith only [hn_rpow_32]
  calc mass Pξ (fun y => ∃ τ : Fin (L + 1), (4 / 100 : ℝ) * X τ.1 y > c * sm)
      ≤ ((L : ℝ) + 1) * (n : ℝ) ^ (-(2 : ℝ)) := le_trans hunion hsum
    _ ≤ ((1 / 100 : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 8)) * (n : ℝ) ^ (-(2 : ℝ)) :=
        mul_le_mul_of_nonneg_right hL1_le (Real.rpow_nonneg hn_nn _)
    _ = (1 / 100 : ℝ) * ((n : ℝ) ^ ((3 : ℝ) / 8) * (n : ℝ) ^ (-(2 : ℝ))) := by ring
    _ = (1 / 100 : ℝ) * (n : ℝ) ^ (-(13 : ℝ) / 8) := by
        rw [← Real.rpow_add hn_pos]; norm_num
    _ = (1 / 100 : ℝ) * ((n : ℝ) ^ (-(3 : ℝ) / 2) * (n : ℝ) ^ (-(1 : ℝ) / 8)) := by
        rw [← Real.rpow_add hn_pos]; norm_num
    _ ≤ (1 / 100 : ℝ) * ((1 / 100 : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 8)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact mul_le_mul_of_nonneg_right hn_inv_32 (Real.rpow_nonneg hn_nn _)
    _ = (1 / 10000 : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 8) := by ring
private lemma fixed_word_goodTildeBlock_fail_prob_le {n : ℕ} [NeZero n] {δ₀ : ℝ}
    (hadm : Phase2Admissible n δ₀) {m : Fin (M_epochs n)} (D : MacroGoodData n δ₀ m)
    (w : Fin (batchLen n δ₀ (m.1 + 1)) → Bool) :
    mass (productLaw (fun _ : (freshDomain D) => unif (Ω := Fin n)))
      (fun Y_t => ¬ goodTildeBlock D w Y_t) ≤
      (1 / 1000 : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 8) := by
  classical
  let L := batchLen n δ₀ (m.1 + 1)
  let sm := sEpoch n δ₀ (m.1 + 1)
  let N := L * D.val.2.2.1.card
  let PY := productLaw (fun _ : (freshDomain D) => unif (Ω := Fin n))
  let Pξ := productLaw (fun _ : Fin N => unif (Ω := Fin n))
  let Erare : (Fin N → Fin n) → Prop := fun y =>
    ((badASet D w y).card + (badB1Set D w y).card + (badB2Set D w y).card : ℝ) >
      (1 / 1000 : ℝ) * sm
  let Erep : (Fin N → Fin n) → Prop := fun y =>
    ((badRepSet D w y).card : ℝ) > (1 / 1000 : ℝ) * sm
  let Ehigh : (Fin N → Fin n) → Prop := fun y =>
    ((badHighSet D w y).card : ℝ) > (1 / 1000 : ℝ) * sm
  let EsupHi : (Fin N → Fin n) → Prop := fun y =>
    ∃ τ : Fin (L + 1),
      tapeRraw D w τ.1 y - (275 / 1000 : ℝ) * tapeND D w τ.1 y > (15 / 1000 : ℝ) * sm
  let EsupLo : (Fin N → Fin n) → Prop := fun y =>
    ∃ τ : Fin (L + 1),
      (215 / 1000 : ℝ) * tapeND D w τ.1 y - tapeRraw D w τ.1 y > (3 / 1000 : ℝ) * sm
  have hlift : mass PY (fun Y_t => ¬ goodTildeBlock D w Y_t) =
      mass (independent PY Pξ) (fun p => ¬ goodTildeBlock D w p.1) := by
    rw [FinProb.prob_eq_expect_indicator, FinProb.prob_eq_expect_indicator]
    have h := FinProb.expect_prod_eq_mul PY Pξ
      (fun Y_t => if ¬ goodTildeBlock D w Y_t then (1 : ℝ) else 0) (fun _ => 1)
    rw [FinProb.expect_const, mul_one] at h
    calc _ = mean PY (fun Y_t => if ¬ goodTildeBlock D w Y_t then (1 : ℝ) else 0) := by
          unfold mean; apply Finset.sum_congr rfl; intro Y_t _
          by_cases hG : goodTildeBlock D w Y_t <;> simp [hG]
      _ = mean (independent PY Pξ) (fun p =>
            (if ¬ goodTildeBlock D w p.1 then (1 : ℝ) else 0) * 1) := h.symm
      _ = _ := by
          unfold mean; apply Finset.sum_congr rfl; intro p _
          by_cases hG : goodTildeBlock D w p.1 <;> simp [hG]
  have hdet : ∀ p : ((freshDomain D) → Fin n) × (Fin N → Fin n),
      ¬ goodTildeBlock D w p.1 →
      let y := tapeOf D w p.1 p.2
      Erare y ∨ Erep y ∨ Ehigh y ∨ EsupHi y ∨ EsupLo y := by
    intro p hnot
    by_contra hall
    dsimp only at hall
    push Not at hall
    rcases hall with ⟨h1, h2, h3, h4, h5⟩
    exact hnot (goodTildeBlock_of_not_bad_tape hadm D w p.1 p.2 h1 h2 h3 h4 h5)
  have htransfer : mass (independent PY Pξ) (fun p => ¬ goodTildeBlock D w p.1) ≤
      mass Pξ Erare + mass Pξ Erep + mass Pξ Ehigh + mass Pξ EsupHi + mass Pξ EsupLo := by
    calc mass (independent PY Pξ) (fun p => ¬ goodTildeBlock D w p.1)
        ≤ mass (independent PY Pξ) (fun p =>
            let y := tapeOf D w p.1 p.2
            Erare y ∨ Erep y ∨ Ehigh y ∨ EsupHi y ∨ EsupLo y) :=
          (independent PY Pξ).prob_mono hdet
      _ = mass Pξ (fun y => Erare y ∨ Erep y ∨ Ehigh y ∨ EsupHi y ∨ EsupLo y) :=
          tapeOf_prob_eq D w N (fun y => Erare y ∨ Erep y ∨ Ehigh y ∨ EsupHi y ∨ EsupLo y)
      _ ≤ mass Pξ Erare + mass Pξ (fun y => Erep y ∨ Ehigh y ∨ EsupHi y ∨ EsupLo y) :=
          Pξ.prob_or_le _ _
      _ ≤ mass Pξ Erare + (mass Pξ Erep + mass Pξ (fun y => Ehigh y ∨ EsupHi y ∨ EsupLo y)) := by
          linarith only [Pξ.prob_or_le Erep (fun y => Ehigh y ∨ EsupHi y ∨ EsupLo y)]
      _ ≤ mass Pξ Erare + mass Pξ Erep + (mass Pξ Ehigh + mass Pξ (fun y => EsupHi y ∨ EsupLo y)) := by
          linarith only [Pξ.prob_or_le Ehigh (fun y => EsupHi y ∨ EsupLo y)]
      _ ≤ mass Pξ Erare + mass Pξ Erep + mass Pξ Ehigh + mass Pξ EsupHi + mass Pξ EsupLo := by
          linarith only [Pξ.prob_or_le EsupHi EsupLo]
  have hn_pos : (0 : ℝ) < (n : ℝ) := n_pos_of_admissible hadm
  have hn_nn : (0 : ℝ) ≤ (n : ℝ) := le_of_lt hn_pos
  have hsm_pos : 0 < sm := by
    unfold sm sEpoch
    have hδ : 0 < δ₀ := hadm.2.1
    positivity
  have hsm_le : sm ≤ (241 / 20000000 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 2) :=
    sEpoch_le_half_delta0Base_rpow_half hadm
  have hLmax_ge : (1000 : ℝ) ≤ (L_max n : ℝ) := L_max_ge_1000 hadm.1
  have hK_le : (K_pre n : ℝ) ≤ (3 / 2 : ℝ) * (L_max n : ℝ) ^ 3 := K_pre_le_cubic hadm.1
  have hL9 : 200 * (L_max n : ℝ) ^ 9 ≤ (n : ℝ) ^ ((3 : ℝ) / 8) := two_hundred_L_max_pow_nine_le hadm.1
  have hL9_le : (L_max n : ℝ) ^ 9 ≤ (1 / 200 : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 8) := by
    linarith only [hL9]
  have hccyc : (c_cyc n : ℝ) ≤ 2 * (n : ℝ) ^ ((1 : ℝ) / 4) := c_cyc_le_two_rpow_quarter hadm.1
  have hrpow_half_neg : (n : ℝ) ^ ((3 : ℝ) / 8) * ((n : ℝ) ^ ((1 : ℝ) / 2) / (n : ℝ)) =
      (n : ℝ) ^ (-(1 : ℝ) / 8) := by
    rw [show (n : ℝ) ^ ((1 : ℝ) / 2) / (n : ℝ) = (n : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ (-1 : ℝ) by
      rw [Real.rpow_neg_one, div_eq_mul_inv]]
    rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
    norm_num
  have hL6K_sm_div_n : (L_max n : ℝ) ^ 6 * sm * ((K_pre n : ℝ) / (n : ℝ)) ≤
      (723 / 8000000000 : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 8) := by
    calc (L_max n : ℝ) ^ 6 * sm * ((K_pre n : ℝ) / (n : ℝ))
        ≤ (L_max n : ℝ) ^ 6 * ((241 / 20000000 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 2)) *
            (((3 / 2 : ℝ) * (L_max n : ℝ) ^ 3) / (n : ℝ)) := by
          gcongr
      _ = (723 / 40000000 : ℝ) * (L_max n : ℝ) ^ 9 * ((n : ℝ) ^ ((1 : ℝ) / 2) / (n : ℝ)) := by
          ring
      _ ≤ (723 / 40000000 : ℝ) * ((1 / 200 : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 8)) *
            ((n : ℝ) ^ ((1 : ℝ) / 2) / (n : ℝ)) := by
          gcongr
      _ = (723 / 8000000000 : ℝ) * ((n : ℝ) ^ ((3 : ℝ) / 8) * ((n : ℝ) ^ ((1 : ℝ) / 2) / (n : ℝ))) := by
          ring
      _ = (723 / 8000000000 : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 8) := by rw [hrpow_half_neg]
  have hP_rare : mass Pξ Erare ≤ (1 / 2500 : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 8) := by
    have hmk := Pξ.markov (f := fun y =>
        ((badASet D w y).card : ℝ) + ((badB1Set D w y).card : ℝ) + ((badB2Set D w y).card : ℝ))
      (fun _ => by positivity) (by positivity : (0 : ℝ) < (1 / 1000 : ℝ) * sm)
    have hmono : mass Pξ Erare ≤ mass Pξ (fun y =>
        (1 / 1000 : ℝ) * sm ≤
          ((badASet D w y).card : ℝ) + ((badB1Set D w y).card : ℝ) + ((badB2Set D w y).card : ℝ)) :=
      Pξ.prob_mono (fun y hy => le_of_lt (by simpa [Erare] using hy))
    have hexp_sum : mean Pξ (fun y =>
        ((badASet D w y).card : ℝ) + ((badB1Set D w y).card : ℝ) + ((badB2Set D w y).card : ℝ)) =
        mean Pξ (fun y => ((badASet D w y).card : ℝ)) +
        mean Pξ (fun y => ((badB1Set D w y).card : ℝ)) +
        mean Pξ (fun y => ((badB2Set D w y).card : ℝ)) := by
      rw [FinProb.expect_add, FinProb.expect_add]
    have hA := badASet_expect_le hadm D w
    have hB1 := badB1Set_expect_le hadm D w
    have hB2 := badB2Set_expect_le hadm D w
    have hL4_le_L6 : (L_max n : ℝ) ^ 4 ≤ (1 / 1000000 : ℝ) * (L_max n : ℝ) ^ 6 := by
      have hsq : (1000000 : ℝ) ≤ (L_max n : ℝ) ^ 2 := by nlinarith only [hLmax_ge]
      have h1 : (1000000 : ℝ) * (L_max n : ℝ) ^ 4 ≤ (L_max n : ℝ) ^ 2 * (L_max n : ℝ) ^ 4 :=
        mul_le_mul_of_nonneg_right hsq (by positivity)
      have h2 : (L_max n : ℝ) ^ 2 * (L_max n : ℝ) ^ 4 = (L_max n : ℝ) ^ 6 := by ring
      linarith only [h1, h2]
    have hA_div : mean Pξ (fun y => ((badASet D w y).card : ℝ)) / ((1 / 1000 : ℝ) * sm) ≤
        (4 / 1000 : ℝ) * ((L_max n : ℝ) ^ 6 * sm * ((K_pre n : ℝ) / (n : ℝ))) := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < (1 / 1000 : ℝ) * sm)]
      calc mean Pξ (fun y => ((badASet D w y).card : ℝ))
          ≤ 4 * (L_max n : ℝ) ^ 4 * sm ^ 2 * ((K_pre n : ℝ) / (n : ℝ)) := hA
        _ ≤ 4 * ((1 / 1000000 : ℝ) * (L_max n : ℝ) ^ 6) * sm ^ 2 * ((K_pre n : ℝ) / (n : ℝ)) := by
            gcongr
        _ = (4 / 1000 : ℝ) * ((L_max n : ℝ) ^ 6 * sm * ((K_pre n : ℝ) / (n : ℝ))) *
              ((1 / 1000 : ℝ) * sm) := by ring
    have hB1_div : mean Pξ (fun y => ((badB1Set D w y).card : ℝ)) / ((1 / 1000 : ℝ) * sm) ≤
        4000 * ((L_max n : ℝ) ^ 6 * sm * ((K_pre n : ℝ) / (n : ℝ))) := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < (1 / 1000 : ℝ) * sm)]
      calc mean Pξ (fun y => ((badB1Set D w y).card : ℝ))
          ≤ 4 * (L_max n : ℝ) ^ 6 * sm ^ 2 * ((K_pre n : ℝ) / (n : ℝ)) := hB1
        _ = 4000 * ((L_max n : ℝ) ^ 6 * sm * ((K_pre n : ℝ) / (n : ℝ))) *
              ((1 / 1000 : ℝ) * sm) := by ring
    have hB2_div : mean Pξ (fun y => ((badB2Set D w y).card : ℝ)) / ((1 / 1000 : ℝ) * sm) ≤
        (1 / 100000 : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 8) := by
      have hq : (2 : ℝ) ^ (125 : ℕ) ≤ (n : ℝ) ^ ((1 : ℝ) / 4) := two_pow_125_le_n_rpow_quarter hadm.1
      have hinvq : (n : ℝ) ^ (-(1 : ℝ) / 4) ≤ (1 / 6000000 : ℝ) := by
        rw [show (-(1 : ℝ) / 4) = -((1 : ℝ) / 4) by ring, Real.rpow_neg hn_nn]
        rw [inv_le_comm₀ (Real.rpow_pos_of_pos hn_pos _) (by norm_num)]
        exact le_trans (by norm_num) hq
      have hrpow_b2 : (n : ℝ) ^ ((3 : ℝ) / 8) * ((n : ℝ) ^ ((1 : ℝ) / 4) / (n : ℝ)) =
          (n : ℝ) ^ (-(1 : ℝ) / 4) * (n : ℝ) ^ (-(1 : ℝ) / 8) := by
        rw [show (n : ℝ) ^ ((1 : ℝ) / 4) / (n : ℝ) = (n : ℝ) ^ ((1 : ℝ) / 4) * (n : ℝ) ^ (-1 : ℝ) by
          rw [Real.rpow_neg_one, div_eq_mul_inv]]
        rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
        norm_num
      have hB2_1 : mean Pξ (fun y => ((badB2Set D w y).card : ℝ)) / ((1 / 1000 : ℝ) * sm) ≤
          4000 * (L_max n : ℝ) ^ 6 * ((K_pre n : ℝ) * (c_cyc n : ℝ) / (n : ℝ)) := by
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < (1 / 1000 : ℝ) * sm)]
        calc mean Pξ (fun y => ((badB2Set D w y).card : ℝ))
            ≤ 4 * (L_max n : ℝ) ^ 6 * sm * ((K_pre n : ℝ) * (c_cyc n : ℝ) / (n : ℝ)) := hB2
          _ = 4000 * (L_max n : ℝ) ^ 6 * ((K_pre n : ℝ) * (c_cyc n : ℝ) / (n : ℝ)) *
                ((1 / 1000 : ℝ) * sm) := by ring
      calc mean Pξ (fun y => ((badB2Set D w y).card : ℝ)) / ((1 / 1000 : ℝ) * sm)
          ≤ 4000 * (L_max n : ℝ) ^ 6 * ((K_pre n : ℝ) * (c_cyc n : ℝ) / (n : ℝ)) := hB2_1
        _ ≤ 4000 * (L_max n : ℝ) ^ 6 *
              (((3 / 2 : ℝ) * (L_max n : ℝ) ^ 3) * (2 * (n : ℝ) ^ ((1 : ℝ) / 4)) / (n : ℝ)) := by
            gcongr
        _ = 12000 * (L_max n : ℝ) ^ 9 * ((n : ℝ) ^ ((1 : ℝ) / 4) / (n : ℝ)) := by ring
        _ ≤ 12000 * ((1 / 200 : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 8)) *
              ((n : ℝ) ^ ((1 : ℝ) / 4) / (n : ℝ)) := by gcongr
        _ = 60 * ((n : ℝ) ^ ((3 : ℝ) / 8) * ((n : ℝ) ^ ((1 : ℝ) / 4) / (n : ℝ))) := by ring
        _ = 60 * ((n : ℝ) ^ (-(1 : ℝ) / 4) * (n : ℝ) ^ (-(1 : ℝ) / 8)) := by rw [hrpow_b2]
        _ ≤ 60 * ((1 / 6000000 : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 8)) := by
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            exact mul_le_mul_of_nonneg_right hinvq (Real.rpow_nonneg hn_nn _)
        _ = (1 / 100000 : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 8) := by ring
    have hsplit : mass Pξ Erare ≤
        mean Pξ (fun y => ((badASet D w y).card : ℝ)) / ((1 / 1000 : ℝ) * sm) +
        mean Pξ (fun y => ((badB1Set D w y).card : ℝ)) / ((1 / 1000 : ℝ) * sm) +
        mean Pξ (fun y => ((badB2Set D w y).card : ℝ)) / ((1 / 1000 : ℝ) * sm) := by
      have h0 := le_trans hmono hmk
      rw [hexp_sum, add_div, add_div] at h0
      exact h0
    have hn_rpow_nn : (0 : ℝ) ≤ (n : ℝ) ^ (-(1 : ℝ) / 8) := Real.rpow_nonneg hn_nn _
    linarith only [hsplit, hA_div, hB1_div, hB2_div, hL6K_sm_div_n, hn_rpow_nn]
  have hP_rep : mass Pξ Erep ≤ (1 / 5000 : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 8) := by
    have hmk := Pξ.markov (f := fun y => ((badRepSet D w y).card : ℝ))
      (fun _ => by positivity) (by positivity : (0 : ℝ) < (1 / 1000 : ℝ) * sm)
    have hmono : mass Pξ Erep ≤ mass Pξ (fun y => (1 / 1000 : ℝ) * sm ≤ ((badRepSet D w y).card : ℝ)) :=
      Pξ.prob_mono (fun y hy => le_of_lt (by simpa [Erep] using hy))
    have hRep := badRepSet_expect_le hadm D w
    have hL5_le_L6 : (L_max n : ℝ) ^ 5 ≤ (1 / 1000 : ℝ) * (L_max n : ℝ) ^ 6 := by
      have h1 : (1000 : ℝ) * (L_max n : ℝ) ^ 5 ≤ (L_max n : ℝ) * (L_max n : ℝ) ^ 5 :=
        mul_le_mul_of_nonneg_right hLmax_ge (by positivity)
      have h2 : (L_max n : ℝ) * (L_max n : ℝ) ^ 5 = (L_max n : ℝ) ^ 6 := by ring
      linarith only [h1, h2]
    have hdiv : mean Pξ (fun y => ((badRepSet D w y).card : ℝ)) / ((1 / 1000 : ℝ) * sm) ≤
        4 * ((L_max n : ℝ) ^ 6 * sm * ((K_pre n : ℝ) / (n : ℝ))) := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < (1 / 1000 : ℝ) * sm)]
      calc mean Pξ (fun y => ((badRepSet D w y).card : ℝ))
          ≤ 4 * (L_max n : ℝ) ^ 5 * sm ^ 2 * ((K_pre n : ℝ) / (n : ℝ)) := hRep
        _ ≤ 4 * ((1 / 1000 : ℝ) * (L_max n : ℝ) ^ 6) * sm ^ 2 * ((K_pre n : ℝ) / (n : ℝ)) := by
            gcongr
        _ = 4 * ((L_max n : ℝ) ^ 6 * sm * ((K_pre n : ℝ) / (n : ℝ))) *
              ((1 / 1000 : ℝ) * sm) := by ring
    have hn_rpow_nn : (0 : ℝ) ≤ (n : ℝ) ^ (-(1 : ℝ) / 8) := Real.rpow_nonneg hn_nn _
    linarith only [hmono, hmk, hdiv, hL6K_sm_div_n, hn_rpow_nn]
  have hP_high : mass Pξ Ehigh ≤ (1 / 5000 : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 8) := by
    have hmk := Pξ.markov (f := fun y => ((badHighSet D w y).card : ℝ))
      (fun _ => by positivity) (by positivity : (0 : ℝ) < (1 / 1000 : ℝ) * sm)
    have hmono : mass Pξ Ehigh ≤ mass Pξ (fun y => (1 / 1000 : ℝ) * sm ≤ ((badHighSet D w y).card : ℝ)) :=
      Pξ.prob_mono (fun y hy => le_of_lt (by simpa [Ehigh] using hy))
    have hHigh := badHighSet_expect_le hadm D w
    have hdiv : mean Pξ (fun y => ((badHighSet D w y).card : ℝ)) / ((1 / 1000 : ℝ) * sm) ≤
        2800 * (L_max n : ℝ) ^ 3 * (n : ℝ) ^ (-(7 : ℝ) / 20) := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < (1 / 1000 : ℝ) * sm)]
      calc mean Pξ (fun y => ((badHighSet D w y).card : ℝ))
          ≤ (28 / 10 : ℝ) * (L_max n : ℝ) ^ 3 * sm * (n : ℝ) ^ (-(7 : ℝ) / 20) := hHigh
        _ = 2800 * (L_max n : ℝ) ^ 3 * (n : ℝ) ^ (-(7 : ℝ) / 20) * ((1 / 1000 : ℝ) * sm) := by ring
    have hL3 : (L_max n : ℝ) ^ 3 ≤ (n : ℝ) ^ ((1 : ℝ) / 8) := L_max_cube_le_n_rpow_eighth hadm.1
    have h50 : (2 : ℝ) ^ (50 : ℕ) ≤ (n : ℝ) ^ ((1 : ℝ) / 10) := two_pow_50_le_n_rpow_one_tenth hadm.1
    have hinv10 : (n : ℝ) ^ (-(1 : ℝ) / 10) ≤ (1 / 14000000 : ℝ) := by
      rw [show (-(1 : ℝ) / 10) = -((1 : ℝ) / 10) by ring, Real.rpow_neg hn_nn]
      rw [inv_le_comm₀ (Real.rpow_pos_of_pos hn_pos _) (by norm_num)]
      exact le_trans (by norm_num) h50
    have hrpow_high : (n : ℝ) ^ ((1 : ℝ) / 8) * (n : ℝ) ^ (-(7 : ℝ) / 20) =
        (n : ℝ) ^ (-(1 : ℝ) / 10) * (n : ℝ) ^ (-(1 : ℝ) / 8) := by
      rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
      norm_num
    calc mass Pξ Ehigh
        ≤ 2800 * (L_max n : ℝ) ^ 3 * (n : ℝ) ^ (-(7 : ℝ) / 20) := le_trans (le_trans hmono hmk) hdiv
      _ ≤ 2800 * (n : ℝ) ^ ((1 : ℝ) / 8) * (n : ℝ) ^ (-(7 : ℝ) / 20) := by gcongr
      _ = 2800 * ((n : ℝ) ^ ((1 : ℝ) / 8) * (n : ℝ) ^ (-(7 : ℝ) / 20)) := by ring
      _ = 2800 * ((n : ℝ) ^ (-(1 : ℝ) / 10) * (n : ℝ) ^ (-(1 : ℝ) / 8)) := by rw [hrpow_high]
      _ ≤ 2800 * ((1 / 14000000 : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 8)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact mul_le_mul_of_nonneg_right hinv10 (Real.rpow_nonneg hn_nn _)
      _ = (1 / 5000 : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 8) := by ring
  have hP_hi : mass Pξ EsupHi ≤ (1 / 10000 : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 8) := by
    have h := supermartingale_union_prob_le hadm D (c := (6 / 10000 : ℝ)) (by norm_num)
      (fun τ y => tapeRraw D w τ y - (275 / 1000 : ℝ) * tapeND D w τ y)
      (fun τ => supermartingale_upper_mgf_le_one hadm D w τ)
    refine le_trans (Pξ.prob_mono (fun y ⟨τ, hτ⟩ => ⟨τ, ?_⟩)) h
    linarith only [hτ]
  have hP_lo : mass Pξ EsupLo ≤ (1 / 10000 : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 8) := by
    have h := supermartingale_union_prob_le hadm D (c := (12 / 100000 : ℝ)) (by norm_num)
      (fun τ y => (215 / 1000 : ℝ) * tapeND D w τ y - tapeRraw D w τ y)
      (fun τ => supermartingale_lower_mgf_le_one hadm D w τ)
    refine le_trans (Pξ.prob_mono (fun y ⟨τ, hτ⟩ => ⟨τ, ?_⟩)) h
    linarith only [hτ]
  linarith only [hlift, htransfer, hP_rare, hP_rep, hP_high, hP_hi, hP_lo]
theorem step1_goodTildeBlock_prob_le
    (clean_rn_transfer : cleanTransfer) {n : ℕ} [NeZero n] {δ₀ : ℝ}
    (hadm : Phase2Admissible n δ₀) {m : Fin (M_epochs n)} (D : MacroGoodData n δ₀ m) :
    mass (localExtProb D) (fun z =>
      ¬ goodTildeBlock D (localWordFn D z.1.1 z.1.2) (tildeY D z.1.1 z.2 z.1.2)) ≤
      (4 / 1000 : ℝ) := by
  classical
  have hrn := clean_rn_transfer hadm D (fun w Y_t => ¬ goodTildeBlock D w Y_t)
  have hind : mass (localIndProb D) (fun p => ¬ goodTildeBlock D p.1 p.2) ≤
      (1 / 1000 : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 8) := by
    let Pw := bits alphaTilt alphaTilt_nonneg alphaTilt_le_one
      (batchLen n δ₀ (m.1 + 1))
    let PY := productLaw (fun _ : (freshDomain D) => unif (Ω := Fin n))
    have hbridge : mass (localIndProb D) (fun p => ¬ goodTildeBlock D p.1 p.2) =
        mean (independent Pw PY) (fun p => if ¬ goodTildeBlock D p.1 p.2 then (1 : ℝ) else 0) := by
      rw [FinProb.prob_eq_expect_indicator]
      unfold localIndProb mean independent
      apply Finset.sum_congr rfl; intro p _
      by_cases h : goodTildeBlock D p.1 p.2 <;> simp [h, Pw, PY]
    rw [hbridge]
    unfold mean independent
    dsimp only
    rw [Fintype.sum_prod_type]
    calc ∑ w : Fin (batchLen n δ₀ (m.1 + 1)) → Bool,
            ∑ Y_t : (freshDomain D) → Fin n,
              Pw.val w * PY.val Y_t * (if ¬ goodTildeBlock D w Y_t then (1 : ℝ) else 0)
        = ∑ w : Fin (batchLen n δ₀ (m.1 + 1)) → Bool,
            Pw.val w * mass PY (fun Y_t => ¬ goodTildeBlock D w Y_t) := by
          apply Finset.sum_congr rfl; intro w _
          rw [FinProb.prob_eq_expect_indicator, mean, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro Y_t _; ring
      _ ≤ ∑ w : Fin (batchLen n δ₀ (m.1 + 1)) → Bool,
            Pw.val w * ((1 / 1000 : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 8)) := by
          apply Finset.sum_le_sum; intro w _
          exact mul_le_mul_of_nonneg_left (fixed_word_goodTildeBlock_fail_prob_le hadm D w) (Pw.nonneg w)
      _ = (1 / 1000 : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 8) := by
          rw [← Finset.sum_mul, Pw.sum_one, one_mul]
  have hn_pos : (0 : ℝ) < (n : ℝ) := n_pos_of_admissible hadm
  have hcancel : (n : ℝ) ^ ((1 : ℝ) / 8) * (n : ℝ) ^ (-(1 : ℝ) / 8) = 1 := by
    rw [← Real.rpow_add hn_pos]; norm_num
  have hmul : 2 * (n : ℝ) ^ ((1 : ℝ) / 8) * mass (localIndProb D) (fun p => ¬ goodTildeBlock D p.1 p.2) ≤
      (2 / 1000 : ℝ) := by
    calc 2 * (n : ℝ) ^ ((1 : ℝ) / 8) * mass (localIndProb D) (fun p => ¬ goodTildeBlock D p.1 p.2)
        ≤ 2 * (n : ℝ) ^ ((1 : ℝ) / 8) * ((1 / 1000 : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 8)) := by
          apply mul_le_mul_of_nonneg_left hind (by positivity)
      _ = (2 / 1000 : ℝ) * ((n : ℝ) ^ ((1 : ℝ) / 8) * (n : ℝ) ^ (-(1 : ℝ) / 8)) := by ring
      _ = (2 / 1000 : ℝ) := by rw [hcancel, mul_one]
  linarith only [hrn, hmul]
theorem step1_Ffresh_rem_expect_le
    (clean_rn_transfer : cleanTransfer)
    (local_vs_tilde_diff : resamplingDifference) {n : ℕ} [NeZero n] {δ₀ : ℝ}
    (hadm : Phase2Admissible n δ₀) {m : Fin (M_epochs n)} (D : MacroGoodData n δ₀ m)
    (t : ℕ) (ht : t < batchLen n δ₀ (m.1 + 1)) :
    mean (localProb D) (fun z =>
      ((freshRemAt (patchDFA D.val.1 (freshDomain D) z.1) D.val.2.1 D.val.2.2.1 D.val.2.2.2
        (localWord D z.1 z.2) t).card : ℝ)) ≤
      (58 / 100 : ℝ) * sEpoch n δ₀ (m.1 + 1) := by
  classical
  let L := batchLen n δ₀ (m.1 + 1)
  let sm := sEpoch n δ₀ (m.1 + 1)
  let f : (((freshDomain D) → Fin n) × MacroBlockAux n δ₀ (m.1 + 1)) → ℝ := fun z =>
    ((freshRemAt (patchDFA D.val.1 (freshDomain D) z.1) D.val.2.1 D.val.2.2.1 D.val.2.2.2
      (localWord D z.1 z.2) t).card : ℝ)
  let G : ((((freshDomain D) → Fin n) × MacroBlockAux n δ₀ (m.1 + 1)) × ((freshDomain D) → Fin n)) → Prop :=
    fun z => goodTildeBlock D (localWordFn D z.1.1 z.1.2) (tildeY D z.1.1 z.2 z.1.2)
  have hlift : mean (localProb D) f = mean (localExtProb D) (fun z => f z.1) := by
    unfold localExtProb
    have h := FinProb.expect_prod_eq_mul (localProb D)
      (productLaw (fun _ : (freshDomain D) => unif (Ω := Fin n))) f (fun _ => 1)
    simpa [FinProb.expect_const] using h.symm
  have hL_le : (L : ℝ) ≤ (L_max n : ℝ) := by
    exact_mod_cast le_trans (batchLen_le_L_max_sub_one hadm (Nat.succ_le_of_lt m.isLt)) (Nat.sub_le _ _)
  have h5BL3 : (5 * (B_macro n : ℝ) * (L : ℝ) ^ 3) ≤ (1 / 10000 : ℝ) * sm := by
    have h1 : 100000 * (B_macro n : ℝ) * (L_max n : ℝ) ^ 3 ≤ sEpoch n δ₀ (M_epochs n) :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hadm.2.2.2.2.2
    have h2 : sEpoch n δ₀ (M_epochs n) ≤ sm :=
      sEpoch_antitone n (le_of_lt hadm.2.1) (Nat.succ_le_of_lt m.isLt)
    have h3 : 5 * (B_macro n : ℝ) * (L : ℝ) ^ 3 ≤ 5 * (B_macro n : ℝ) * (L_max n : ℝ) ^ 3 := by gcongr
    have hnn : 0 ≤ (B_macro n : ℝ) * (L_max n : ℝ) ^ 3 := by positivity
    linarith only [h1, h2, h3, hnn]
  have hsm_nn : 0 ≤ sm := by unfold sm sEpoch; have := hadm.2.1; positivity
  have hpt : ∀ z, f z.1 ≤ (5701 / 10000 : ℝ) * sm + (2 * sm) * (if ¬ G z then (1 : ℝ) else 0) := by
    intro z
    by_cases hG : G z
    · simp only [hG, not_true_eq_false, ↓reduceIte, mul_zero, add_zero]
      have hdiff := (local_vs_tilde_diff hadm D z.1.1 z.2 z.1.2).2.2.2.1 t ht
      have hdiffR : f z.1 ≤
          ((freshRemAt (patchDFA D.val.1 (freshDomain D) (tildeY D z.1.1 z.2 z.1.2)) D.val.2.1 D.val.2.2.1 D.val.2.2.2
            (localWord D z.1.1 z.1.2) t).card : ℝ) + 5 * (B_macro n : ℝ) * (L : ℝ) ^ 3 := by
        dsimp only [f]
        exact_mod_cast hdiff
      have hg1 := hG.1 t ht
      rw [list_ofFn_localWordFn] at hg1
      linarith only [hdiffR, hg1, h5BL3]
    · simp only [hG, not_false_eq_true, ↓reduceIte, mul_one]
      have hsub1 : freshRemAt (patchDFA D.val.1 (freshDomain D) z.1.1) D.val.2.1 D.val.2.2.1 D.val.2.2.2 (localWord D z.1.1 z.1.2) t ⊆
          detStateAt (patchDFA D.val.1 (freshDomain D) z.1.1) D.val.2.1 D.val.2.2.1 D.val.2.2.2 (localWord D z.1.1 z.1.2) t :=
        Finset.Subset.trans Finset.sdiff_subset (Finset.filter_subset _ _)
      have hcard_le : f z.1 ≤ (D.val.2.2.1.card : ℝ) := by
        dsimp only [f]
        exact_mod_cast le_trans (Finset.card_le_card hsub1)
          (detRun_S_card_le (patchDFA D.val.1 (freshDomain D) z.1.1) D.val.2.1 D.val.2.2.1 D.val.2.2.2 _)
      have hS0 : (D.val.2.2.1.card : ℝ) ≤ 2 * sm := D.property.2.2.2.2.2.2.2.2.1
      linarith only [hcard_le, hS0, hsm_nn]
  have hprob := (step1_goodTildeBlock_prob_le clean_rn_transfer) hadm D
  calc mean (localProb D) f
      = mean (localExtProb D) (fun z => f z.1) := hlift
    _ ≤ mean (localExtProb D) (fun z =>
          (5701 / 10000 : ℝ) * sm + (2 * sm) * (if ¬ G z then (1 : ℝ) else 0)) :=
        FinProb.expect_mono _ hpt
    _ = (5701 / 10000 : ℝ) * sm +
          (2 * sm) * mass (localExtProb D) (fun z => ¬ G z) := by
        rw [FinProb.expect_add, FinProb.expect_const, FinProb.expect_const_mul,
          FinProb.prob_eq_expect_indicator]
        congr 1; congr 1
        unfold mean
        apply Finset.sum_congr rfl; intro z _
        by_cases h : G z <;> simp [h]
    _ ≤ (5701 / 10000 : ℝ) * sm + (2 * sm) * (4 / 1000 : ℝ) := by
        gcongr
    _ ≤ (58 / 100 : ℝ) * sm := by linarith only [hsm_nn]
end SzykulaAvgReset

open SzykulaAvgReset
theorem OMA.solution : OMA.R_sync_random_sqrt_n_R1_H4_R1_H4_R1_H1_R1.H2 := by
  intro clean_rn_transfer local_vs_tilde_diff
  exact ⟨(@step1_Ffresh_rem_expect_le clean_rn_transfer local_vs_tilde_diff), (@step1_goodTildeBlock_prob_le clean_rn_transfer)⟩
