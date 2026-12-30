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
/- 分别在命中和未命中时，把新到达状态的联合分布与均匀目标、独立后缀的乘积分布比较。 -/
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
namespace SzykulaAvgReset.Step2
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
lemma pi_uniform_expect_injective_marginal {α : Type} [Fintype α] [DecidableEq α]
    {n r : ℕ} [NeZero n] (idx : Fin r → α) (hidx : Function.Injective idx)
    (G : (Fin r → Fin n) → ℝ) :
    mean (productLaw (fun _ : α => unif (Ω := Fin n))) (fun y => G (fun i => y (idx i))) =
      mean (productLaw (fun _ : Fin r => unif (Ω := Fin n))) G := by
  classical
  let V_img : Finset α := Finset.univ.image idx
  obtain ⟨eF, heF0, _, _, _, heFw⟩ :=
    pi_uniform_split_pred (α := α) (n := n) (fun v => v ∈ V_img)
  let eFin : Fin r ≃ {v : α // v ∈ V_img} :=
    { toFun := fun i => ⟨idx i, Finset.mem_image_of_mem idx (Finset.mem_univ i)⟩
      invFun := fun v => Classical.choose (Finset.mem_image.mp v.2)
      left_inv := fun i =>
        hidx (Classical.choose_spec (Finset.mem_image.mp (Finset.mem_image_of_mem idx (Finset.mem_univ i)))).2
      right_inv := fun v => Subtype.ext (Classical.choose_spec (Finset.mem_image.mp v.2)).2 }
  let eFfun : ({v : α // v ∈ V_img} → Fin n) ≃ (Fin r → Fin n) :=
    Equiv.arrowCongr eFin.symm (Equiv.refl (Fin n))
  have hcardF : Fintype.card {v : α // v ∈ V_img} = r := by
    rw [← Fintype.card_congr eFin, Fintype.card_fin]
  unfold mean
  trans (∑ y1 : {v : α // v ∈ V_img} → Fin n, ∑ y2 : {v : α // v ∉ V_img} → Fin n,
      (productLaw (fun _ => unif (Ω := Fin n))).val y1 *
      (productLaw (fun _ => unif (Ω := Fin n))).val y2 * G (eFfun y1))
  · rw [← Finset.sum_product']
    refine Finset.sum_bij (fun yd _ => eF yd)
      (fun _ _ => Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩)
      (fun _ _ _ _ h => eF.injective h)
      (fun p _ => ⟨eF.symm p, Finset.mem_univ _, eF.apply_symm_apply p⟩) ?_
    intro yd _; dsimp only; rw [heFw yd]
    have hGeq : (fun i => yd (idx i)) = eFfun (eF yd).1 := by
      funext i; dsimp only [eFfun, Equiv.arrowCongr, Equiv.coe_fn_mk, eFin]
      exact (heF0 yd ⟨idx i, Finset.mem_image_of_mem idx (Finset.mem_univ i)⟩).symm
    rw [hGeq]; simp [productLaw, unif]
  · trans (∑ y1 : {v : α // v ∈ V_img} → Fin n,
      (productLaw (fun _ => unif (Ω := Fin n))).val y1 * G (eFfun y1))
    · apply Finset.sum_congr rfl; intro y1 _
      simp_rw [mul_assoc, ← Finset.mul_sum]; congr 1
      rw [← Finset.sum_mul, FinProb.sum_one, one_mul]
    · refine Finset.sum_bij (fun y1 _ => eFfun y1) (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => eFfun.injective h)
        (fun Y' _ => ⟨eFfun.symm Y', Finset.mem_univ _, eFfun.apply_symm_apply Y'⟩) ?_
      intro y1 _
      have hw1 : (productLaw (fun _ : {v : α // v ∈ V_img} => unif (Ω := Fin n))).val y1 =
          (productLaw (fun _ : Fin r => unif (Ω := Fin n))).val (eFfun y1) := by
        have hVc : V_img.card = r := (Fintype.card_coe V_img).symm.trans hcardF
        simp only [productLaw, unif, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin, Fintype.card_coe, hVc]
      rw [hw1]
lemma detRun_expect_le_inv {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (S₀ U₀ : Finset (Fin n)) (w_total : List Bool)
    (h₁ h₂ : Finset (Fin n) → Finset (Fin n) → ((freshDomain D) → Fin n) → ℝ)
    (hbase : ∀ (S' U' : Finset (Fin n)) (Y_bg' : (freshDomain D) → Fin n),
      D.val.2.2.2 ⊆ U' →
      detRun (patchDFA D.val.1 (freshDomain D) Y_bg') D.val.2.1 S₀ U₀ w_total = (S', U') →
      mean (productLaw (fun _ : {v : (freshDomain D) // v.1 ∉ U'} => unif (Ω := Fin n)))
        (fun Y_rem => h₁ S' U' (overrideY U' Y_bg' Y_rem)) ≤
      mean (productLaw (fun _ : {v : (freshDomain D) // v.1 ∉ U'} => unif (Ω := Fin n)))
        (fun Y_rem => h₂ S' U' (overrideY U' Y_bg' Y_rem))) :
    ∀ (w_acc w : List Bool) (S U : Finset (Fin n)) (Y_bg : (freshDomain D) → Fin n),
      w_acc ++ w = w_total →
      D.val.2.2.2 ⊆ U →
      detRun (patchDFA D.val.1 (freshDomain D) Y_bg) D.val.2.1 S₀ U₀ w_acc = (S, U) →
      mean (productLaw (fun _ : {v : (freshDomain D) // v.1 ∉ U} => unif (Ω := Fin n)))
        (fun Y_rem =>
          let Y := overrideY U Y_bg Y_rem
          let r := detRun (patchDFA D.val.1 (freshDomain D) Y) D.val.2.1 S U w
          h₁ r.1 r.2 Y) ≤
      mean (productLaw (fun _ : {v : (freshDomain D) // v.1 ∉ U} => unif (Ω := Fin n)))
        (fun Y_rem =>
          let Y := overrideY U Y_bg Y_rem
          let r := detRun (patchDFA D.val.1 (freshDomain D) Y) D.val.2.1 S U w
          h₂ r.1 r.2 Y) := by
  intro w_acc w
  induction w generalizing w_acc with
  | nil =>
      intro S U Y_bg hwt hU hacc
      rw [List.append_nil] at hwt
      subst hwt
      exact hbase S U Y_bg hU hacc
  | cons c ws ih =>
      intro S U Y_bg hwt hU hacc
      cases c
      · have hacc' : detRun (patchDFA D.val.1 (freshDomain D) Y_bg) D.val.2.1 S₀ U₀ (w_acc ++ [false]) =
            (S.image (D.val.1 false), U) := by
          rw [detRun_append, hacc]; rfl
        exact ih (w_acc ++ [false]) (S.image (D.val.1 false)) U Y_bg
          (by simpa [List.append_assoc] using hwt) hU hacc'
      · classical
        set U' : Finset (Fin n) := U ∪ S.filter (fun v => D.val.2.1 v = false)
        have hU_sub : U ⊆ U' := Finset.subset_union_left
        have hU'_old : D.val.2.2.2 ⊆ U' := Finset.Subset.trans hU hU_sub
        obtain ⟨e, _, _, he1, he2, hew⟩ :=
          pi_uniform_split_pred (α := {v : (freshDomain D) // v.1 ∉ U}) (n := n) (fun v => v.1.1 ∈ U')
        let P_all := productLaw (fun _ : {v : (freshDomain D) // v.1 ∉ U} => unif (Ω := Fin n))
        let P_d := productLaw (fun _ : {v : {v : (freshDomain D) // v.1 ∉ U} // v.1.1 ∈ U'} =>
          unif (Ω := Fin n))
        let P_r := productLaw (fun _ : {v : {v : (freshDomain D) // v.1 ∉ U} // v.1.1 ∉ U'} =>
          unif (Ω := Fin n))
        let P_u' := productLaw (fun _ : {v : (freshDomain D) // v.1 ∉ U'} => unif (Ω := Fin n))
        let eRest : {v : {v : (freshDomain D) // v.1 ∉ U} // v.1.1 ∉ U'} ≃ {v : (freshDomain D) // v.1 ∉ U'} :=
          { toFun := fun x => ⟨x.1.1, x.2⟩
            invFun := fun x => ⟨⟨x.1, fun h => x.2 (hU_sub h)⟩, x.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        let eFun : ({v : {v : (freshDomain D) // v.1 ∉ U} // v.1.1 ∉ U'} → Fin n) ≃
            ({v : (freshDomain D) // v.1 ∉ U'} → Fin n) :=
          Equiv.arrowCongr eRest (Equiv.refl (Fin n))
        have hreidx : ∀ F : ({v : (freshDomain D) // v.1 ∉ U} → Fin n) → ℝ,
            mean P_all F = mean P_d (fun yd => mean P_r (fun yr => F (e.symm (yd, yr)))) := by
          intro F
          unfold mean
          dsimp only
          simp_rw [Finset.mul_sum]
          rw [← Finset.sum_product']
          refine Finset.sum_bij (fun f _ => e f) (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => e.injective h)
            (fun p _ => ⟨e.symm p, Finset.mem_univ _, e.apply_symm_apply p⟩) ?_
          intro f _
          rw [hew f, e.symm_apply_apply, mul_assoc]
        change mean P_all _ ≤ mean P_all _
        rw [hreidx, hreidx]
        apply FinProb.expect_mono
        intro yd
        let Y_bg' : (freshDomain D) → Fin n := fun v =>
          if hv : v.1 ∉ U then
            if hv' : v.1 ∈ U' then yd ⟨⟨v, hv⟩, hv'⟩ else Y_bg v
          else Y_bg v
        have hY_eq : ∀ yr, overrideY U Y_bg (e.symm (yd, yr)) = overrideY U' Y_bg' (eFun yr) := by
          intro yr; funext v
          by_cases hv : v.1 ∉ U
          · by_cases hv' : v.1 ∈ U'
            · simp only [overrideY, hv, hv', ↓reduceDIte, not_true_eq_false, Y_bg']
              exact he1 yd yr ⟨v, hv⟩ hv'
            · simp only [overrideY, hv, hv', ↓reduceDIte, not_false_eq_true, eFun, Equiv.arrowCongr,
                Equiv.coe_fn_mk, eRest]
              exact he2 yd yr ⟨v, hv⟩ hv'
          · have hv' : v.1 ∈ U' := hU_sub (not_not.mp hv)
            simp [overrideY, hv, hv', Y_bg']
        have hS'_eq : ∀ yr, S.image (patchDFA D.val.1 (freshDomain D) (overrideY U Y_bg (e.symm (yd, yr))) true) =
            S.image (patchDFA D.val.1 (freshDomain D) Y_bg' true) := by
          intro yr
          apply Finset.image_congr; intro x hx
          rw [hY_eq yr]
          simp only [patchDFA, Bool.true_eq_false, ↓reduceIte]
          split_ifs with hxR
          · have hxU' : x ∈ U' :=
              Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, (Finset.mem_filter.mp hxR).2.1⟩)
            simp [overrideY, hxU']
          · rfl
        have hdet_eq : ∀ yr,
            detRun (patchDFA D.val.1 (freshDomain D) (overrideY U Y_bg (e.symm (yd, yr)))) D.val.2.1 S U (true :: ws) =
            detRun (patchDFA D.val.1 (freshDomain D) (overrideY U' Y_bg' (eFun yr))) D.val.2.1
              (S.image (patchDFA D.val.1 (freshDomain D) Y_bg' true)) U' ws := by
          intro yr; simp only [detRun, ↓reduceIte]; rw [hS'_eq yr, hY_eq yr]
        have hacc' : detRun (patchDFA D.val.1 (freshDomain D) Y_bg') D.val.2.1 S₀ U₀ (w_acc ++ [true]) =
            (S.image (patchDFA D.val.1 (freshDomain D) Y_bg' true), U') := by
          rw [detRun_append]
          have hpre : detRun (patchDFA D.val.1 (freshDomain D) Y_bg') D.val.2.1 S₀ U₀ w_acc = (S, U) := by
            rw [← hacc]
            exact detRun_congr_on_U_end
              (A₁ := patchDFA D.val.1 (freshDomain D) Y_bg') (A₂ := patchDFA D.val.1 (freshDomain D) Y_bg)
              (funext fun _ => rfl)
              (fun v hv => by
                have hnotR : v ∉ (freshDomain D) := by simp [freshDomain, hv]
                simp [patchDFA, hnotR])
              S₀ U₀ w_acc
              (fun v hv => by
                rw [hacc] at hv
                simp only [patchDFA, Bool.true_eq_false, ↓reduceIte]
                split_ifs with hvR
                · simp [Y_bg', hv]
                · rfl)
          rw [hpre]; rfl
        have hcard_eq : Fintype.card {v : {v : (freshDomain D) // v.1 ∉ U} // v.1.1 ∉ U'} =
            Fintype.card {v : (freshDomain D) // v.1 ∉ U'} := Fintype.card_congr eRest
        have hPr_eq : ∀ F : ({v : (freshDomain D) // v.1 ∉ U'} → Fin n) → ℝ,
            mean P_r (fun yr => F (eFun yr)) = mean P_u' F := by
          intro F; unfold mean
          refine Finset.sum_bij (fun yr _ => eFun yr) (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => eFun.injective h)
            (fun y' _ => ⟨eFun.symm y', Finset.mem_univ _, eFun.apply_symm_apply y'⟩) ?_
          intro yr _; congr 1
          simp [P_r, P_u', productLaw, unif, hcard_eq]
        have hrew1 : ∀ yr,
            (let Y := overrideY U Y_bg (e.symm (yd, yr))
             let r := detRun (patchDFA D.val.1 (freshDomain D) Y) D.val.2.1 S U (true :: ws)
             h₁ r.1 r.2 Y) =
            (let Y := overrideY U' Y_bg' (eFun yr)
             let r := detRun (patchDFA D.val.1 (freshDomain D) Y) D.val.2.1
               (S.image (patchDFA D.val.1 (freshDomain D) Y_bg' true)) U' ws
             h₁ r.1 r.2 Y) := fun yr => by dsimp only; rw [hdet_eq yr, hY_eq yr]
        have hrew2 : ∀ yr,
            (let Y := overrideY U Y_bg (e.symm (yd, yr))
             let r := detRun (patchDFA D.val.1 (freshDomain D) Y) D.val.2.1 S U (true :: ws)
             h₂ r.1 r.2 Y) =
            (let Y := overrideY U' Y_bg' (eFun yr)
             let r := detRun (patchDFA D.val.1 (freshDomain D) Y) D.val.2.1
               (S.image (patchDFA D.val.1 (freshDomain D) Y_bg' true)) U' ws
             h₂ r.1 r.2 Y) := fun yr => by dsimp only; rw [hdet_eq yr, hY_eq yr]
        simp_rw [hrew1, hrew2]
        rw [hPr_eq (fun y' => let Y := overrideY U' Y_bg' y'
              let r := detRun (patchDFA D.val.1 (freshDomain D) Y) D.val.2.1
                (S.image (patchDFA D.val.1 (freshDomain D) Y_bg' true)) U' ws
              h₁ r.1 r.2 Y),
            hPr_eq (fun y' => let Y := overrideY U' Y_bg' y'
              let r := detRun (patchDFA D.val.1 (freshDomain D) Y) D.val.2.1
                (S.image (patchDFA D.val.1 (freshDomain D) Y_bg' true)) U' ws
              h₂ r.1 r.2 Y)]
        exact ih (w_acc ++ [true]) (S.image (patchDFA D.val.1 (freshDomain D) Y_bg' true)) U' Y_bg'
          (by simpa [List.append_assoc] using hwt) hU'_old hacc'
lemma detRun_expect_eq_inv {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (S₀ U₀ : Finset (Fin n)) (w_total : List Bool)
    (h₁ h₂ : Finset (Fin n) → Finset (Fin n) → ((freshDomain D) → Fin n) → ℝ)
    (hbase : ∀ (S' U' : Finset (Fin n)) (Y_bg' : (freshDomain D) → Fin n),
      D.val.2.2.2 ⊆ U' →
      detRun (patchDFA D.val.1 (freshDomain D) Y_bg') D.val.2.1 S₀ U₀ w_total = (S', U') →
      mean (productLaw (fun _ : {v : (freshDomain D) // v.1 ∉ U'} => unif (Ω := Fin n)))
        (fun Y_rem => h₁ S' U' (overrideY U' Y_bg' Y_rem)) =
      mean (productLaw (fun _ : {v : (freshDomain D) // v.1 ∉ U'} => unif (Ω := Fin n)))
        (fun Y_rem => h₂ S' U' (overrideY U' Y_bg' Y_rem))) :
    ∀ (S U : Finset (Fin n)) (Y_bg : (freshDomain D) → Fin n),
      D.val.2.2.2 ⊆ U →
      S₀ = S → U₀ = U →
      mean (productLaw (fun _ : {v : (freshDomain D) // v.1 ∉ U} => unif (Ω := Fin n)))
        (fun Y_rem =>
          let Y := overrideY U Y_bg Y_rem
          let r := detRun (patchDFA D.val.1 (freshDomain D) Y) D.val.2.1 S U w_total
          h₁ r.1 r.2 Y) =
      mean (productLaw (fun _ : {v : (freshDomain D) // v.1 ∉ U} => unif (Ω := Fin n)))
        (fun Y_rem =>
          let Y := overrideY U Y_bg Y_rem
          let r := detRun (patchDFA D.val.1 (freshDomain D) Y) D.val.2.1 S U w_total
          h₂ r.1 r.2 Y) := by
  intro S U Y_bg hU hS hUeq
  subst hS; subst hUeq
  exact le_antisymm
    (detRun_expect_le_inv D S₀ U₀ w_total h₁ h₂ (fun S' U' Y' hU' hd => le_of_eq (hbase S' U' Y' hU' hd))
      [] w_total S₀ U₀ Y_bg rfl hU rfl)
    (detRun_expect_le_inv D S₀ U₀ w_total h₂ h₁ (fun S' U' Y' hU' hd => le_of_eq (hbase S' U' Y' hU' hd).symm)
      [] w_total S₀ U₀ Y_bg rfl hU rfl)
lemma stepsRun_word_expect_take {n : ℕ} [NeZero n] {δ₀ : ℝ}
    (hadm : Phase2Admissible n δ₀) {m : Fin (M_epochs n)} (D : MacroGoodData n δ₀ m)
    (rem : ℕ) (S U : Finset (Fin n)) (Y_bg : (freshDomain D) → Fin n) (hU : D.val.2.2.2 ⊆ U)
    (d' : ℕ) (hd' : d' ≤ rem * (1 + dEpoch n δ₀ (m.1 + 1))) (f : List Bool → ℝ) :
    let P_Y := productLaw (fun _ : {v : (freshDomain D) // v.1 ∉ U} => unif (Ω := Fin n))
    let P_st := productLaw (fun _ : Fin rem => stepAuxProb n δ₀ (m.1 + 1))
    mean (independent P_Y P_st) (fun p =>
      f ((stepsRun D (patchDFA D.val.1 (freshDomain D) (overrideY U Y_bg p.1)) rem p.2 S U).2.2.1.take d')) =
    mean (bits alphaTilt alphaTilt_nonneg alphaTilt_le_one d') (fun u => f (List.ofFn u)) := by
  classical
  set dm := dEpoch n δ₀ (m.1 + 1)
  set N := rem * (1 + dm)
  let P_Y := productLaw (fun _ : {v : (freshDomain D) // v.1 ∉ U} => unif (Ω := Fin n))
  let P_st := productLaw (fun _ : Fin rem => stepAuxProb n δ₀ (m.1 + 1))
  let W : ({v : (freshDomain D) // v.1 ∉ U} → Fin n) × (Fin rem → StepAux n δ₀ (m.1 + 1)) → (Fin N → Bool) :=
    fun p i =>
      (stepsRun D (patchDFA D.val.1 (freshDomain D) (overrideY U Y_bg p.1)) rem p.2 S U).2.2.1[i.1]'(by
        have hlen := (stepsRun_spec D (patchDFA D.val.1 (freshDomain D) (overrideY U Y_bg p.1)) rem p.2 S U hU).1
        rw [hlen]; exact i.isLt)
  have hW_ofFn : ∀ p, List.ofFn (W p) =
      (stepsRun D (patchDFA D.val.1 (freshDomain D) (overrideY U Y_bg p.1)) rem p.2 S U).2.2.1 := by
    intro p
    apply List.ext_getElem
    · simp only [List.length_ofFn, N, dm]
      exact ((stepsRun_spec D _ rem p.2 S U hU).1).symm
    · intro i h1 h2; simp [W]
  have hfull : mean (independent P_Y P_st) (fun p => f ((List.ofFn (W p)).take d')) =
      mean (bits alphaTilt alphaTilt_nonneg alphaTilt_le_one N)
        (fun u => f ((List.ofFn u).take d')) := by
    unfold mean
    rw [← Finset.sum_fiberwise (Finset.univ : Finset _) W]
    apply Finset.sum_congr rfl
    intro u _
    have hconst : ∀ p ∈ Finset.univ.filter (fun p => W p = u),
        (independent P_Y P_st).val p * f ((List.ofFn (W p)).take d') =
        (independent P_Y P_st).val p * f ((List.ofFn u).take d') := by
      intro p hp; rw [(Finset.mem_filter.mp hp).2]
    rw [Finset.sum_congr rfl hconst, ← Finset.sum_mul]
    congr 1
    have hprob := stepsRun_word_prob hadm D rem S U Y_bg (List.ofFn u) hU (by simp [N, dm])
    rw [wordProbAlpha_eq_wordDist_weight u] at hprob
    rw [← hprob]
    unfold mass
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h; rw [← hW_ofFn p, h]
    · intro h
      funext i
      have hget := congrArg (fun l => l[i.1]?) (hW_ofFn p |>.trans h)
      simpa using hget
  obtain ⟨e, he_ofFn, he_w⟩ := wordDist_split_prefix (N := N) (d := d') hd'
  have hmarg : mean (bits alphaTilt alphaTilt_nonneg alphaTilt_le_one N)
      (fun u => f ((List.ofFn u).take d')) =
      mean (bits alphaTilt alphaTilt_nonneg alphaTilt_le_one d')
        (fun u => f (List.ofFn u)) := by
    unfold mean
    trans (∑ u1 : Fin d' → Bool, ∑ u2 : Fin (N - d') → Bool,
        (bits alphaTilt alphaTilt_nonneg alphaTilt_le_one d').val u1 *
        (bits alphaTilt alphaTilt_nonneg alphaTilt_le_one (N - d')).val u2 *
        f (List.ofFn u1))
    · rw [← Finset.sum_product']
      refine Finset.sum_bij (fun u _ => e u)
        (fun _ _ => Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩)
        (fun _ _ _ _ h => e.injective h)
        (fun p _ => ⟨e.symm p, Finset.mem_univ _, e.apply_symm_apply p⟩) ?_
      intro u _
      dsimp only
      rw [he_w u, he_ofFn u, List.take_left' (by simp)]
    · apply Finset.sum_congr rfl; intro u1 _
      simp_rw [mul_assoc, ← Finset.mul_sum]
      congr 1
      rw [← Finset.sum_mul, FinProb.sum_one, one_mul]
  calc mean (independent P_Y P_st) (fun p =>
          f ((stepsRun D (patchDFA D.val.1 (freshDomain D) (overrideY U Y_bg p.1)) rem p.2 S U).2.2.1.take d'))
      = mean (independent P_Y P_st) (fun p => f ((List.ofFn (W p)).take d')) := by
          congr 1; funext p; rw [hW_ofFn p]
    _ = _ := hfull.trans hmarg
lemma detRun_stepsRun_expect_take {n : ℕ} [NeZero n] {δ₀ : ℝ}
    (hadm : Phase2Admissible n δ₀) {m : Fin (M_epochs n)} (D : MacroGoodData n δ₀ m)
    (rem : ℕ) (w_pre : List Bool) (S U : Finset (Fin n)) (Y_bg : (freshDomain D) → Fin n)
    (hU : D.val.2.2.2 ⊆ U) (d' : ℕ) (hd' : d' ≤ rem * (1 + dEpoch n δ₀ (m.1 + 1)))
    (f : List Bool → ℝ) :
    let P_Y := productLaw (fun _ : {v : (freshDomain D) // v.1 ∉ U} => unif (Ω := Fin n))
    let P_st := productLaw (fun _ : Fin rem => stepAuxProb n δ₀ (m.1 + 1))
    mean P_Y (fun Y_rem => mean P_st (fun st =>
      let A := patchDFA D.val.1 (freshDomain D) (overrideY U Y_bg Y_rem)
      let r := detRun A D.val.2.1 S U w_pre
      f ((stepsRun D A rem st r.1 r.2).2.2.1.take d'))) =
    mean (bits alphaTilt alphaTilt_nonneg alphaTilt_le_one d') (fun u => f (List.ofFn u)) := by
  let P_st := productLaw (fun _ : Fin rem => stepAuxProb n δ₀ (m.1 + 1))
  apply detRun_expect_const D
    (mean (bits alphaTilt alphaTilt_nonneg alphaTilt_le_one d') (fun u => f (List.ofFn u)))
    (fun S' U' Y' => mean P_st (fun st =>
      f ((stepsRun D (patchDFA D.val.1 (freshDomain D) Y') rem st S' U').2.2.1.take d')))
  · intro S' U' Y_bg' hU'
    have h := stepsRun_word_expect_take hadm D rem S' U' Y_bg' hU' d' hd' f
    dsimp only at h
    unfold mean at h ⊢
    rw [Fintype.sum_prod_type] at h
    simp_rw [Finset.mul_sum]
    simpa [independent, mul_assoc] using h
  · exact hU
noncomputable def tailExpect {n : ℕ} (E : Fin n → List Bool → Prop) (d : ℕ) (y : Fin n)
    (w_mid : List Bool) : ℝ :=
  open Classical in
  if d ≤ w_mid.length then
    if E y (w_mid.take d) then 1 else 0
  else
    mean (bits alphaTilt alphaTilt_nonneg alphaTilt_le_one (d - w_mid.length))
      (fun u => if E y (w_mid ++ List.ofFn u) then 1 else 0)
lemma tailExpect_nonneg {n : ℕ} (E : Fin n → List Bool → Prop) (d : ℕ) (y : Fin n)
    (w_mid : List Bool) : 0 ≤ tailExpect E d y w_mid := by
  classical
  unfold tailExpect
  split_ifs
  · exact zero_le_one
  · exact le_rfl
  · exact expect_nonneg _ _ fun _ => by split_ifs <;> norm_num
lemma wordDist_expect_tailExpect {n : ℕ} (E : Fin n → List Bool → Prop)
    (d m_len : ℕ) (y : Fin n) :
    open Classical in
    mean (bits alphaTilt alphaTilt_nonneg alphaTilt_le_one m_len)
      (fun u_mid => tailExpect E d y (List.ofFn u_mid)) =
    mean (bits alphaTilt alphaTilt_nonneg alphaTilt_le_one d)
      (fun u => if E y (List.ofFn u) then 1 else 0) := by
  classical
  by_cases hdm : d ≤ m_len
  · obtain ⟨e, he_ofFn, he_w⟩ := wordDist_split_prefix (N := m_len) (d := d) hdm
    have hrew : ∀ u_mid : Fin m_len → Bool,
        tailExpect E d y (List.ofFn u_mid) = if E y ((List.ofFn u_mid).take d) then 1 else 0 := by
      intro u_mid; simp [tailExpect, hdm]
    simp_rw [hrew]
    unfold mean
    trans (∑ u1 : Fin d → Bool, ∑ u2 : Fin (m_len - d) → Bool,
        (bits alphaTilt alphaTilt_nonneg alphaTilt_le_one d).val u1 *
        (bits alphaTilt alphaTilt_nonneg alphaTilt_le_one (m_len - d)).val u2 *
        (if E y (List.ofFn u1) then (1 : ℝ) else 0))
    · rw [← Finset.sum_product']
      refine Finset.sum_bij (fun u _ => e u)
        (fun _ _ => Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩)
        (fun _ _ _ _ h => e.injective h)
        (fun p _ => ⟨e.symm p, Finset.mem_univ _, e.apply_symm_apply p⟩) ?_
      intro u _
      dsimp only
      rw [he_w u, he_ofFn u, List.take_left' (by simp)]
    · apply Finset.sum_congr rfl; intro u1 _
      simp_rw [mul_assoc, ← Finset.mul_sum]
      congr 1
      rw [← Finset.sum_mul, FinProb.sum_one, one_mul]
  · have hmd : m_len ≤ d := by omega
    obtain ⟨e, he_ofFn, he_w⟩ := wordDist_split_prefix (N := d) (d := m_len) hmd
    have hrew : ∀ u_mid : Fin m_len → Bool,
        tailExpect E d y (List.ofFn u_mid) =
          mean (bits alphaTilt alphaTilt_nonneg alphaTilt_le_one (d - m_len))
            (fun u2 => if E y (List.ofFn u_mid ++ List.ofFn u2) then 1 else 0) := by
      intro u_mid
      unfold tailExpect
      have hlen : (List.ofFn u_mid).length = m_len := List.length_ofFn
      rw [hlen, if_neg hdm]
    simp_rw [hrew]
    unfold mean
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_product']
    symm
    refine Finset.sum_bij (fun u _ => e u)
      (fun _ _ => Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩)
      (fun _ _ _ _ h => e.injective h)
      (fun p _ => ⟨e.symm p, Finset.mem_univ _, e.apply_symm_apply p⟩) ?_
    intro u _
    rw [he_w u, he_ofFn u, mul_assoc]
lemma detRun_stepsRun_expect_append_take {n : ℕ} [NeZero n] {δ₀ : ℝ}
    (hadm : Phase2Admissible n δ₀) {m : Fin (M_epochs n)} (D : MacroGoodData n δ₀ m)
    (rem : ℕ) (w_mid : List Bool) (S U : Finset (Fin n)) (Y_bg : (freshDomain D) → Fin n)
    (hU : D.val.2.2.2 ⊆ U) (d : ℕ)
    (hd : d ≤ w_mid.length + rem * (1 + dEpoch n δ₀ (m.1 + 1)))
    (E : Fin n → List Bool → Prop) (y : Fin n) :
    open Classical in
    let P_Y := productLaw (fun _ : {v : (freshDomain D) // v.1 ∉ U} => unif (Ω := Fin n))
    let P_st := productLaw (fun _ : Fin rem => stepAuxProb n δ₀ (m.1 + 1))
    mean P_Y (fun Y_rem => mean P_st (fun st =>
      let A := patchDFA D.val.1 (freshDomain D) (overrideY U Y_bg Y_rem)
      let r := detRun A D.val.2.1 S U w_mid
      if E y ((w_mid ++ (stepsRun D A rem st r.1 r.2).2.2.1).take d) then (1 : ℝ) else 0)) =
    tailExpect E d y w_mid := by
  classical
  by_cases hdm : d ≤ w_mid.length
  · have htake : ∀ w2 : List Bool, (w_mid ++ w2).take d = w_mid.take d :=
      fun w2 => List.take_append_of_le_length hdm
    simp_rw [htake, FinProb.expect_const]
    simp [tailExpect, hdm]
  · have htake : ∀ w2 : List Bool, (w_mid ++ w2).take d = w_mid ++ w2.take (d - w_mid.length) := by
      intro w2
      rw [List.take_append, List.take_of_length_le (by omega)]
    simp_rw [htake]
    have hd' : d - w_mid.length ≤ rem * (1 + dEpoch n δ₀ (m.1 + 1)) := by omega
    have h := detRun_stepsRun_expect_take hadm D rem w_mid S U Y_bg hU (d - w_mid.length) hd'
      (fun s => if E y (w_mid ++ s) then (1 : ℝ) else 0)
    simpa [tailExpect, hdm] using h
lemma pi_uniform_expect_coord {α : Type} [Fintype α] [DecidableEq α]
    {n : ℕ} [NeZero n] (a : α) (f : Fin n → ℝ) :
    mean (productLaw (fun _ : α => unif (Ω := Fin n))) (fun y => f (y a)) =
      mean (unif (Ω := Fin n)) f := by
  classical
  obtain ⟨e, he1, _, _, _, hew⟩ := pi_uniform_split_pred (α := α) (n := n) (fun x => x = a)
  let P1 := productLaw (fun _ : {x : α // x = a} => unif (Ω := Fin n))
  let P2 := productLaw (fun _ : {x : α // x ≠ a} => unif (Ω := Fin n))
  unfold mean
  trans (∑ y1 : {x : α // x = a} → Fin n, ∑ y2 : {x : α // x ≠ a} → Fin n,
      P1.val y1 * P2.val y2 * f (y1 ⟨a, rfl⟩))
  · rw [← Finset.sum_product']
    refine Finset.sum_bij (fun y _ => e y)
      (fun _ _ => Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩)
      (fun _ _ _ _ h => e.injective h)
      (fun p _ => ⟨e.symm p, Finset.mem_univ _, e.apply_symm_apply p⟩) ?_
    intro y _
    dsimp only
    rw [hew y, he1 y ⟨a, rfl⟩]
    simp [P1, P2, productLaw, unif]
  · trans (∑ y1 : {x : α // x = a} → Fin n, P1.val y1 * f (y1 ⟨a, rfl⟩))
    · apply Finset.sum_congr rfl; intro y1 _
      simp_rw [mul_assoc, ← Finset.mul_sum]
      congr 1
      rw [← Finset.sum_mul, FinProb.sum_one, one_mul]
    · let e1 : ({x : α // x = a} → Fin n) ≃ Fin n :=
        { toFun := fun g => g ⟨a, rfl⟩
          invFun := fun z _ => z
          left_inv := fun g => funext fun x => congrArg g (Subtype.ext x.2.symm)
          right_inv := fun _ => rfl }
      refine Finset.sum_bij (fun y1 _ => e1 y1) (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => e1.injective h)
        (fun z _ => ⟨e1.symm z, Finset.mem_univ _, rfl⟩) ?_
      intro y1 _
      have hcard : Fintype.card {x : α // x = a} = 1 := Fintype.card_unique
      simp [P1, productLaw, unif, e1]
lemma expect_R_fresh_eq_overrideY_Uold {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (Y_bg : (freshDomain D) → Fin n) (F : ((freshDomain D) → Fin n) → ℝ) :
    mean (productLaw (fun _ : (freshDomain D) => unif (Ω := Fin n))) F =
    mean (productLaw (fun _ : {v : (freshDomain D) // v.1 ∉ D.val.2.2.2} => unif (Ω := Fin n)))
      (fun Y_rem => F (overrideY D.val.2.2.2 Y_bg Y_rem)) := by
  have hnotU : ∀ v : (freshDomain D), v.1 ∉ D.val.2.2.2 := fun v => (Finset.mem_filter.mp v.2).2.2
  let e : (freshDomain D) ≃ {v : (freshDomain D) // v.1 ∉ D.val.2.2.2} :=
    { toFun := fun v => ⟨v, hnotU v⟩
      invFun := fun v => v.1
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let eF : ((freshDomain D) → Fin n) ≃ ({v : (freshDomain D) // v.1 ∉ D.val.2.2.2} → Fin n) :=
    Equiv.arrowCongr e (Equiv.refl (Fin n))
  have hcard : Fintype.card (freshDomain D) = Fintype.card {v : (freshDomain D) // v.1 ∉ D.val.2.2.2} :=
    Fintype.card_congr e
  unfold mean
  refine Finset.sum_bij (fun Y _ => eF Y) (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ h => eF.injective h)
    (fun Y_rem _ => ⟨eF.symm Y_rem, Finset.mem_univ _, eF.apply_symm_apply Y_rem⟩) ?_
  intro Y _
  have hov : overrideY D.val.2.2.2 Y_bg (eF Y) = Y := by
    funext v
    simp [overrideY, hnotU v, eF, e]
  dsimp only
  rw [hov]
  congr 1
  simp only [productLaw, unif, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hcard]
end SzykulaAvgReset.Step2
namespace SzykulaAvgReset
open Finset BigOperators Step2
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
theorem birth_subprob_domination_pad {n : ℕ} [NeZero n] {δ₀ : ℝ}
    (hadm : Phase2Admissible n δ₀) {m : Fin (M_epochs n)} (D : MacroGoodData n δ₀ m)
    (t τ : ℕ) (ht_pad : t < L_macro n) (ht_lt : t < τ)
    (hτ_le : τ ≤ batchLen n δ₀ (m.1 + 1))
    (F_sub : (Bool → Fin n → Fin n) → List Bool → ℕ → Finset (Fin n))
    (hsub : ∀ Y mb,
      F_sub (patchDFA D.val.1 (freshDomain D) Y) (localWord D Y mb) t ⊆
        freshAt (patchDFA D.val.1 (freshDomain D) Y) D.val.2.1 D.val.2.2.1 D.val.2.2.2 (localWord D Y mb) t)
    (hadapt : ∀ (Y₁ Y₂ : (freshDomain D) → Fin n) (w₁ w₂ : List Bool),
      w₁.take t = w₂.take t →
      (∀ v : (freshDomain D),
        v.1 ∈ detRevAt (patchDFA D.val.1 (freshDomain D) Y₁) D.val.2.1 D.val.2.2.1 D.val.2.2.2 w₁ t → Y₁ v = Y₂ v) →
      F_sub (patchDFA D.val.1 (freshDomain D) Y₁) w₁ t = F_sub (patchDFA D.val.1 (freshDomain D) Y₂) w₂ t)
    (E : Fin n → List Bool → Prop) :
    let d := τ - (t + 1)
    let μ_E : ℝ :=
      open Classical in
      mean (unif (Ω := Fin n)) (fun y =>
        mean (bits alphaTilt alphaTilt_nonneg alphaTilt_le_one d) (fun u =>
          if E y (List.ofFn u) then (1 : ℝ) else 0))
    open Classical in
    mean (localProb D) (fun z =>
      if (localWord D z.1 z.2)[t]? = some true then
        (((F_sub (patchDFA D.val.1 (freshDomain D) z.1) (localWord D z.1 z.2) t).filter (fun v =>
          E (patchDFA D.val.1 (freshDomain D) z.1 true v)
            (((localWord D z.1 z.2).drop (t + 1)).take d))).card : ℝ)
      else 0) =
      mean (localProb D) (fun z =>
        if (localWord D z.1 z.2)[t]? = some true then
          ((F_sub (patchDFA D.val.1 (freshDomain D) z.1) (localWord D z.1 z.2) t).card : ℝ)
        else 0) * μ_E := by
  classical
  intro d μ_E
  set em := m.1 + 1
  set dm := dEpoch n δ₀ em
  obtain ⟨Lm, hLm⟩ : ∃ x : ℕ, x = L_macro n := ⟨_, rfl⟩
  have ht_Lm : t < Lm := by rw [hLm]; exact ht_pad
  obtain ⟨ePad, hePad_ofFn, hePad_w⟩ := wordDist_split_at (N := L_macro n) (t := t) ht_pad
  let P_Y0 := productLaw (fun _ : (freshDomain D) => unif (Ω := Fin n))
  let P_pre := bits alphaTilt alphaTilt_nonneg alphaTilt_le_one t
  let P_bit := coin alphaTilt alphaTilt_nonneg alphaTilt_le_one
  let P_suf := bits alphaTilt alphaTilt_nonneg alphaTilt_le_one (L_macro n - t - 1)
  let P_st := productLaw (fun _ : Fin (B_macro n) => stepAuxProb n δ₀ em)
  have hreidx_loc : ∀ G : ((freshDomain D) → Fin n) → MacroBlockAux n δ₀ em → ℝ,
      mean (localProb D) (fun z => G z.1 z.2) =
        mean P_pre (fun wpre => mean P_Y0 (fun Y =>
          mean P_bit (fun b => mean P_suf (fun wsuf => mean P_st (fun st =>
            G Y (ePad.symm (wpre, b, wsuf), st)))))) := by
    intro G
    unfold localProb batchAuxProb mean
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, independent, Finset.mul_sum]
    trans (∑ Y : (freshDomain D) → Fin n, ∑ wpre : Fin t → Bool, ∑ b : Bool,
        ∑ wsuf : Fin (L_macro n - t - 1) → Bool, ∑ st : Fin (B_macro n) → StepAux n δ₀ em,
        P_Y0.val Y * ((P_pre.val wpre * (P_bit.val b * P_suf.val wsuf)) * P_st.val st) *
          G Y (ePad.symm (wpre, b, wsuf), st))
    · apply Finset.sum_congr rfl; intro Y _
      trans (∑ p1 : (Fin t → Bool) × Bool × (Fin (L_macro n - t - 1) → Bool),
          ∑ st : Fin (B_macro n) → StepAux n δ₀ em,
          P_Y0.val Y * ((P_pre.val p1.1 * (P_bit.val p1.2.1 * P_suf.val p1.2.2)) * P_st.val st) *
            G Y (ePad.symm p1, st))
      · rw [← Equiv.sum_comp ePad.symm]
        apply Finset.sum_congr rfl; intro p _
        apply Finset.sum_congr rfl; intro st _
        have hw := hePad_w (ePad.symm p)
        rw [ePad.apply_symm_apply] at hw
        dsimp only [P_pre, P_bit, P_suf]
        rw [hw]
      · simp_rw [Fintype.sum_prod_type]
    · rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro wpre _
      apply Finset.sum_congr rfl; intro Y _
      apply Finset.sum_congr rfl; intro b _
      apply Finset.sum_congr rfl; intro wsuf _
      apply Finset.sum_congr rfl; intro st _
      ring
  rw [hreidx_loc (fun Y mb =>
        if (localWord D Y mb)[t]? = some true then
          (((F_sub (patchDFA D.val.1 (freshDomain D) Y) (localWord D Y mb) t).filter (fun v =>
            E (patchDFA D.val.1 (freshDomain D) Y true v)
              (((localWord D Y mb).drop (t + 1)).take d))).card : ℝ)
        else 0),
      hreidx_loc (fun Y mb =>
        if (localWord D Y mb)[t]? = some true then
          ((F_sub (patchDFA D.val.1 (freshDomain D) Y) (localWord D Y mb) t).card : ℝ)
        else 0)]
  conv_rhs => rw [mul_comm, ← FinProb.expect_const_mul]
  congr 1; funext wpre
  let Y_dum : (freshDomain D) → Fin n := fun _ => ⟨0, NeZero.pos n⟩
  rw [expect_R_fresh_eq_overrideY_Uold D Y_dum, expect_R_fresh_eq_overrideY_Uold D Y_dum,
    ← FinProb.expect_const_mul]
  let h₁ : Finset (Fin n) → Finset (Fin n) → ((freshDomain D) → Fin n) → ℝ := fun _ _ Y =>
    mean P_bit (fun b => mean P_suf (fun wsuf => mean P_st (fun st =>
      let mb := (ePad.symm (wpre, b, wsuf), st)
      if (localWord D Y mb)[t]? = some true then
        (((F_sub (patchDFA D.val.1 (freshDomain D) Y) (localWord D Y mb) t).filter (fun v =>
          E (patchDFA D.val.1 (freshDomain D) Y true v)
            (((localWord D Y mb).drop (t + 1)).take d))).card : ℝ)
      else 0)))
  let h₂ : Finset (Fin n) → Finset (Fin n) → ((freshDomain D) → Fin n) → ℝ := fun _ _ Y =>
    μ_E * mean P_bit (fun b => mean P_suf (fun wsuf => mean P_st (fun st =>
      let mb := (ePad.symm (wpre, b, wsuf), st)
      if (localWord D Y mb)[t]? = some true then
        ((F_sub (patchDFA D.val.1 (freshDomain D) Y) (localWord D Y mb) t).card : ℝ)
      else 0)))
  refine detRun_expect_eq_inv D D.val.2.2.1 D.val.2.2.2 (List.ofFn wpre) h₁ h₂ ?_ D.val.2.2.1 D.val.2.2.2 Y_dum le_rfl rfl rfl
  intro S' U' Y_bg' hU' hdet'
  set F_det : Finset (Fin n) := F_sub (patchDFA D.val.1 (freshDomain D) Y_bg') (List.ofFn wpre) t
  have hdet_ov : ∀ Y_rem : {v : (freshDomain D) // v.1 ∉ U'} → Fin n,
      detRun (patchDFA D.val.1 (freshDomain D) (overrideY U' Y_bg' Y_rem)) D.val.2.1 D.val.2.2.1 D.val.2.2.2 (List.ofFn wpre) = (S', U') := by
    intro Y_rem
    rw [← hdet']
    exact detRun_congr_on_U_end
      (A₁ := patchDFA D.val.1 (freshDomain D) (overrideY U' Y_bg' Y_rem))
      (A₂ := patchDFA D.val.1 (freshDomain D) Y_bg')
      (funext fun _ => rfl)
      (fun v hv => by
        have hnotR : v ∉ (freshDomain D) := by simp [freshDomain, hv]
        simp [patchDFA, hnotR])
      D.val.2.2.1 D.val.2.2.2 (List.ofFn wpre)
      (fun v hv => by
        rw [hdet'] at hv
        simp only [patchDFA, Bool.true_eq_false, ↓reduceIte]
        split_ifs with hvR
        · simp [overrideY, hv]
        · rfl)
  have hword_parts : ∀ (Y : (freshDomain D) → Fin n) (b : Bool) (wsuf : Fin (L_macro n - t - 1) → Bool)
      (st : Fin (B_macro n) → StepAux n δ₀ em),
      let mb := (ePad.symm (wpre, b, wsuf), st)
      let A := patchDFA D.val.1 (freshDomain D) Y
      let r_pad := detRun A D.val.2.1 D.val.2.2.1 D.val.2.2.2 (List.ofFn (ePad.symm (wpre, b, wsuf)))
      localWord D Y mb =
        List.ofFn wpre ++ (b :: (List.ofFn wsuf ++ (stepsRun D A (B_macro n) st r_pad.1 r_pad.2).2.2.1)) := by
    intro Y b wsuf st
    unfold localWord localWordAndWinners
    dsimp only
    have hpad := hePad_ofFn (ePad.symm (wpre, b, wsuf))
    rw [ePad.apply_symm_apply] at hpad
    rw [hpad, List.append_assoc, List.cons_append]
  have hF_eq : ∀ (Y_rem : {v : (freshDomain D) // v.1 ∉ U'} → Fin n) (b : Bool)
      (wsuf : Fin (L_macro n - t - 1) → Bool) (st : Fin (B_macro n) → StepAux n δ₀ em),
      let Y := overrideY U' Y_bg' Y_rem
      let mb := (ePad.symm (wpre, b, wsuf), st)
      F_sub (patchDFA D.val.1 (freshDomain D) Y) (localWord D Y mb) t = F_det := by
    intro Y_rem b wsuf st
    dsimp only [F_det]
    apply hadapt
    · rw [hword_parts, List.take_left' (by simp), List.take_of_length_le (by simp)]
    · intro v hv
      have hvU' : v.1 ∈ U' := by
        unfold detRevAt at hv
        rw [hword_parts, List.take_left' (by simp), hdet_ov Y_rem] at hv
        exact hv
      simp [overrideY, hvU']
  have hF_sub : F_det ⊆ freshRedSet D.val.2.1 S' U' := by
    let Y_rem0 : {v : (freshDomain D) // v.1 ∉ U'} → Fin n := fun _ => ⟨0, NeZero.pos n⟩
    let mb0 : MacroBlockAux n δ₀ em :=
      (ePad.symm (wpre, false, fun _ => false),
       fun _ => (false, fun _ => false, ⟨0, missSamplerDenom_pos _ _ _⟩))
    have h1 := hsub (overrideY U' Y_bg' Y_rem0) mb0
    rw [hF_eq Y_rem0 false (fun _ => false) (fun _ => (false, fun _ => false, ⟨0, missSamplerDenom_pos _ _ _⟩))] at h1
    unfold freshAt detStateAt detRevAt at h1
    rw [hword_parts, List.take_left' (by simp), hdet_ov Y_rem0] at h1
    exact h1
  let P_Y := productLaw (fun _ : {v : (freshDomain D) // v.1 ∉ U'} => unif (Ω := Fin n))
  have hRHS : mean P_Y (fun Y_rem => h₂ S' U' (overrideY U' Y_bg' Y_rem)) =
      P_bit.val true * ((F_det.card : ℝ) * μ_E) := by
    have h2eq : ∀ Y_rem, h₂ S' U' (overrideY U' Y_bg' Y_rem) =
        P_bit.val true * ((F_det.card : ℝ) * μ_E) := by
      intro Y_rem
      dsimp only [h₂]
      have hb_eval : ∀ b : Bool,
          mean P_suf (fun wsuf => mean P_st (fun st =>
            let mb := (ePad.symm (wpre, b, wsuf), st)
            if (localWord D (overrideY U' Y_bg' Y_rem) mb)[t]? = some true then
              ((F_sub (patchDFA D.val.1 (freshDomain D) (overrideY U' Y_bg' Y_rem))
                (localWord D (overrideY U' Y_bg' Y_rem) mb) t).card : ℝ)
            else 0)) = if b = true then (F_det.card : ℝ) else 0 := by
        intro b
        have hget : ∀ wsuf st,
            (localWord D (overrideY U' Y_bg' Y_rem) (ePad.symm (wpre, b, wsuf), st))[t]? = some b := by
          intro wsuf st
          rw [hword_parts, List.getElem?_append_right (by simp)]
          simp
        simp_rw [hget, hF_eq]
        by_cases hb : b = true
        · simp [hb, FinProb.expect_const]
        · simp [hb, FinProb.expect_const]
      simp_rw [hb_eval]
      unfold mean
      simp [Fintype.sum_bool]
      ring
    simp_rw [h2eq]
    exact P_Y.expect_const _
  rw [hRHS]
  set U1 : Finset (Fin n) := U' ∪ S'.filter (fun v => D.val.2.1 v = false)
  have hU'_sub : U' ⊆ U1 := Finset.subset_union_left
  have hU1_old : D.val.2.2.2 ⊆ U1 := Finset.Subset.trans hU' hU'_sub
  obtain ⟨eU, _, _, heU1, heU2, heUw⟩ :=
    pi_uniform_split_pred (α := {v : (freshDomain D) // v.1 ∉ U'}) (n := n) (fun v => v.1.1 ∈ U1)
  let P_d := productLaw (fun _ : {v : {v : (freshDomain D) // v.1 ∉ U'} // v.1.1 ∈ U1} =>
    unif (Ω := Fin n))
  let P_r := productLaw (fun _ : {v : {v : (freshDomain D) // v.1 ∉ U'} // v.1.1 ∉ U1} =>
    unif (Ω := Fin n))
  let eRest : {v : {v : (freshDomain D) // v.1 ∉ U'} // v.1.1 ∉ U1} ≃ {v : (freshDomain D) // v.1 ∉ U1} :=
    { toFun := fun x => ⟨x.1.1, x.2⟩
      invFun := fun x => ⟨⟨x.1, fun h => x.2 (hU'_sub h)⟩, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let eFun : ({v : {v : (freshDomain D) // v.1 ∉ U'} // v.1.1 ∉ U1} → Fin n) ≃
      ({v : (freshDomain D) // v.1 ∉ U1} → Fin n) :=
    Equiv.arrowCongr eRest (Equiv.refl (Fin n))
  have hreidx_Y : ∀ F : ({v : (freshDomain D) // v.1 ∉ U'} → Fin n) → ℝ,
      mean P_Y F = mean P_d (fun yd => mean P_r (fun yr => F (eU.symm (yd, yr)))) := by
    intro F; unfold mean; dsimp only; simp_rw [Finset.mul_sum]; rw [← Finset.sum_product']
    refine Finset.sum_bij (fun f _ => eU f) (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => eU.injective h)
      (fun p _ => ⟨eU.symm p, Finset.mem_univ _, eU.apply_symm_apply p⟩) ?_
    intro f _; rw [heUw f, eU.symm_apply_apply, mul_assoc]
  have h1_eval : ∀ Y_rem, h₁ S' U' (overrideY U' Y_bg' Y_rem) =
      P_bit.val true * mean P_suf (fun wsuf => mean P_st (fun st =>
        let Y := overrideY U' Y_bg' Y_rem
        let A := patchDFA D.val.1 (freshDomain D) Y
        let r_pad := detRun A D.val.2.1 D.val.2.2.1 D.val.2.2.2 (List.ofFn (ePad.symm (wpre, true, wsuf)))
        ∑ v ∈ F_det,
          if E (A true v) ((List.ofFn wsuf ++ (stepsRun D A (B_macro n) st r_pad.1 r_pad.2).2.2.1).take d)
          then (1 : ℝ) else 0)) := by
    intro Y_rem
    dsimp only [h₁]
    have hbool : ∀ f : Bool → ℝ, mean P_bit f = P_bit.val true * f true + P_bit.val false * f false := by
      intro f; unfold mean; exact Fintype.sum_bool _
    rw [hbool]
    have hfalse : mean P_suf (fun wsuf => mean P_st (fun st =>
        let mb := (ePad.symm (wpre, false, wsuf), st)
        if (localWord D (overrideY U' Y_bg' Y_rem) mb)[t]? = some true then
          (((F_sub (patchDFA D.val.1 (freshDomain D) (overrideY U' Y_bg' Y_rem))
            (localWord D (overrideY U' Y_bg' Y_rem) mb) t).filter (fun v =>
            E (patchDFA D.val.1 (freshDomain D) (overrideY U' Y_bg' Y_rem) true v)
              (((localWord D (overrideY U' Y_bg' Y_rem) mb).drop (t + 1)).take d))).card : ℝ)
        else 0)) = 0 := by
      have hget : ∀ wsuf st,
          (localWord D (overrideY U' Y_bg' Y_rem) (ePad.symm (wpre, false, wsuf), st))[t]? = some false := by
        intro wsuf st
        rw [hword_parts, List.getElem?_append_right (by simp)]; simp
      simp_rw [hget]; simp [FinProb.expect_const]
    rw [hfalse, mul_zero, add_zero]
    apply congrArg (P_bit.val true * ·)
    apply congrArg (mean P_suf); funext wsuf
    apply congrArg (mean P_st); funext st
    have hget : (localWord D (overrideY U' Y_bg' Y_rem) (ePad.symm (wpre, true, wsuf), st))[t]? = some true := by
      rw [hword_parts, List.getElem?_append_right (by simp)]; simp
    have hdrop : (localWord D (overrideY U' Y_bg' Y_rem) (ePad.symm (wpre, true, wsuf), st)).drop (t + 1) =
        List.ofFn wsuf ++
          (stepsRun D (patchDFA D.val.1 (freshDomain D) (overrideY U' Y_bg' Y_rem)) (B_macro n) st
            (detRun (patchDFA D.val.1 (freshDomain D) (overrideY U' Y_bg' Y_rem)) D.val.2.1 D.val.2.2.1 D.val.2.2.2
              (List.ofFn (ePad.symm (wpre, true, wsuf)))).1
            (detRun (patchDFA D.val.1 (freshDomain D) (overrideY U' Y_bg' Y_rem)) D.val.2.1 D.val.2.2.1 D.val.2.2.2
              (List.ofFn (ePad.symm (wpre, true, wsuf)))).2).2.2.1 := by
      rw [hword_parts, List.drop_append, List.drop_of_length_le (by simp)]
      simp only [List.length_ofFn, Nat.add_sub_cancel_left, List.nil_append, List.drop_succ_cons,
        List.drop_zero]
    rw [hget, if_pos rfl, hF_eq, hdrop]
    simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  simp_rw [h1_eval]
  rw [FinProb.expect_const_mul]
  congr 1
  rw [hreidx_Y]
  have hv_props : ∀ v ∈ F_det, v ∈ (freshDomain D) ∧ v ∉ U' ∧ v ∈ U1 := by
    intro v hv
    have hf := hF_sub hv
    simp only [freshRedSet, Finset.mem_filter] at hf
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf.2.1, fun hu => hf.2.2 (hU' hu)⟩,
      hf.2.2, Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hf.1, hf.2.1⟩)⟩
  have hinner_d : ∀ yd, mean P_r (fun yr => mean P_suf (fun wsuf => mean P_st (fun st =>
      let Y := overrideY U' Y_bg' (eU.symm (yd, yr))
      let A := patchDFA D.val.1 (freshDomain D) Y
      let r_pad := detRun A D.val.2.1 D.val.2.2.1 D.val.2.2.2 (List.ofFn (ePad.symm (wpre, true, wsuf)))
      ∑ v ∈ F_det,
        if E (A true v) ((List.ofFn wsuf ++ (stepsRun D A (B_macro n) st r_pad.1 r_pad.2).2.2.1).take d)
        then (1 : ℝ) else 0))) =
      ∑ v ∈ F_det,
        (if hv : v ∈ F_det then
          mean (bits alphaTilt alphaTilt_nonneg alphaTilt_le_one d) (fun u =>
            if E (yd ⟨⟨⟨v, (hv_props v hv).1⟩, (hv_props v hv).2.1⟩, (hv_props v hv).2.2⟩) (List.ofFn u)
            then (1 : ℝ) else 0)
        else 0) := by
    intro yd
    let Y_bg1 : (freshDomain D) → Fin n := fun v =>
      if hv : v.1 ∉ U' then if hv' : v.1 ∈ U1 then yd ⟨⟨v, hv⟩, hv'⟩ else Y_bg' v else Y_bg' v
    have hY_eq : ∀ yr, overrideY U' Y_bg' (eU.symm (yd, yr)) = overrideY U1 Y_bg1 (eFun yr) := by
      intro yr; funext v
      by_cases hv : v.1 ∉ U'
      · by_cases hv' : v.1 ∈ U1
        · simp only [overrideY, hv, hv', ↓reduceDIte, not_true_eq_false, Y_bg1]
          exact heU1 yd yr ⟨v, hv⟩ hv'
        · simp only [overrideY, hv, hv', ↓reduceDIte, not_false_eq_true, eFun, Equiv.arrowCongr,
            Equiv.coe_fn_mk, eRest]
          exact heU2 yd yr ⟨v, hv⟩ hv'
      · have hv' : v.1 ∈ U1 := hU'_sub (not_not.mp hv)
        simp [overrideY, hv, hv', Y_bg1]
    have hS1_eq : ∀ yr, S'.image (patchDFA D.val.1 (freshDomain D) (overrideY U' Y_bg' (eU.symm (yd, yr))) true) =
        S'.image (patchDFA D.val.1 (freshDomain D) Y_bg1 true) := by
      intro yr; apply Finset.image_congr; intro x hx
      rw [hY_eq yr]; simp only [patchDFA, Bool.true_eq_false, ↓reduceIte]
      split_ifs with hxR
      · have hxU1 : x ∈ U1 :=
          Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, (Finset.mem_filter.mp hxR).2.1⟩)
        simp [overrideY, hxU1]
      · rfl
    have hr_pad_eq : ∀ yr wsuf,
        detRun (patchDFA D.val.1 (freshDomain D) (overrideY U' Y_bg' (eU.symm (yd, yr)))) D.val.2.1 D.val.2.2.1 D.val.2.2.2
          (List.ofFn (ePad.symm (wpre, true, wsuf))) =
        detRun (patchDFA D.val.1 (freshDomain D) (overrideY U1 Y_bg1 (eFun yr))) D.val.2.1
          (S'.image (patchDFA D.val.1 (freshDomain D) Y_bg1 true)) U1 (List.ofFn wsuf) := by
      intro yr wsuf
      have hpad := hePad_ofFn (ePad.symm (wpre, true, wsuf))
      rw [ePad.apply_symm_apply] at hpad
      rw [hpad, detRun_append, hdet_ov (eU.symm (yd, yr))]
      simp only [detRun, ↓reduceIte]
      rw [hS1_eq yr, hY_eq yr]
    have hAv_eq : ∀ yr v (hv : v ∈ F_det),
        patchDFA D.val.1 (freshDomain D) (overrideY U' Y_bg' (eU.symm (yd, yr))) true v =
        yd ⟨⟨⟨v, (hv_props v hv).1⟩, (hv_props v hv).2.1⟩, (hv_props v hv).2.2⟩ := by
      intro yr v hv
      simp only [patchDFA, Bool.true_eq_false, ↓reduceIte, (hv_props v hv).1, ↓reduceDIte,
        overrideY, (hv_props v hv).2.1]
      exact heU1 yd yr ⟨⟨v, (hv_props v hv).1⟩, (hv_props v hv).2.1⟩ (hv_props v hv).2.2
    have hswap1 : ∀ yr, mean P_suf (fun wsuf => mean P_st (fun st =>
        let Y := overrideY U' Y_bg' (eU.symm (yd, yr))
        let A := patchDFA D.val.1 (freshDomain D) Y
        let r_pad := detRun A D.val.2.1 D.val.2.2.1 D.val.2.2.2 (List.ofFn (ePad.symm (wpre, true, wsuf)))
        ∑ v ∈ F_det,
          if E (A true v) ((List.ofFn wsuf ++ (stepsRun D A (B_macro n) st r_pad.1 r_pad.2).2.2.1).take d)
          then (1 : ℝ) else 0)) =
        ∑ v ∈ F_det, mean P_suf (fun wsuf => mean P_st (fun st =>
          let Y := overrideY U' Y_bg' (eU.symm (yd, yr))
          let A := patchDFA D.val.1 (freshDomain D) Y
          let r_pad := detRun A D.val.2.1 D.val.2.2.1 D.val.2.2.2 (List.ofFn (ePad.symm (wpre, true, wsuf)))
          if E (A true v) ((List.ofFn wsuf ++ (stepsRun D A (B_macro n) st r_pad.1 r_pad.2).2.2.1).take d)
          then (1 : ℝ) else 0)) := by
      intro yr
      rw [← FinProb.expect_sum]
      congr 1; funext wsuf
      rw [← FinProb.expect_sum]
    simp_rw [hswap1]
    rw [FinProb.expect_sum]
    apply Finset.sum_congr rfl; intro v hv
    rw [dif_pos hv]
    have hswap_rs : mean P_r (fun yr => mean P_suf (fun wsuf => mean P_st (fun st =>
        let Y := overrideY U' Y_bg' (eU.symm (yd, yr))
        let A := patchDFA D.val.1 (freshDomain D) Y
        let r_pad := detRun A D.val.2.1 D.val.2.2.1 D.val.2.2.2 (List.ofFn (ePad.symm (wpre, true, wsuf)))
        if E (A true v) ((List.ofFn wsuf ++ (stepsRun D A (B_macro n) st r_pad.1 r_pad.2).2.2.1).take d)
        then (1 : ℝ) else 0))) =
        mean P_suf (fun wsuf => mean P_r (fun yr => mean P_st (fun st =>
          let A := patchDFA D.val.1 (freshDomain D) (overrideY U1 Y_bg1 (eFun yr))
          let r := detRun A D.val.2.1 (S'.image (patchDFA D.val.1 (freshDomain D) Y_bg1 true)) U1 (List.ofFn wsuf)
          if E (yd ⟨⟨⟨v, (hv_props v hv).1⟩, (hv_props v hv).2.1⟩, (hv_props v hv).2.2⟩)
              ((List.ofFn wsuf ++ (stepsRun D A (B_macro n) st r.1 r.2).2.2.1).take d)
          then (1 : ℝ) else 0))) := by
      have hcongr : ∀ yr wsuf st,
          (let Y := overrideY U' Y_bg' (eU.symm (yd, yr))
           let A := patchDFA D.val.1 (freshDomain D) Y
           let r_pad := detRun A D.val.2.1 D.val.2.2.1 D.val.2.2.2 (List.ofFn (ePad.symm (wpre, true, wsuf)))
           if E (A true v) ((List.ofFn wsuf ++ (stepsRun D A (B_macro n) st r_pad.1 r_pad.2).2.2.1).take d)
           then (1 : ℝ) else 0) =
          (let A := patchDFA D.val.1 (freshDomain D) (overrideY U1 Y_bg1 (eFun yr))
           let r := detRun A D.val.2.1 (S'.image (patchDFA D.val.1 (freshDomain D) Y_bg1 true)) U1 (List.ofFn wsuf)
           if E (yd ⟨⟨⟨v, (hv_props v hv).1⟩, (hv_props v hv).2.1⟩, (hv_props v hv).2.2⟩)
               ((List.ofFn wsuf ++ (stepsRun D A (B_macro n) st r.1 r.2).2.2.1).take d)
           then (1 : ℝ) else 0) := by
        intro yr wsuf st; dsimp only; rw [hAv_eq yr v hv, hr_pad_eq yr wsuf, hY_eq yr]
      simp_rw [hcongr]
      unfold mean; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro wsuf _; apply Finset.sum_congr rfl; intro yr _; ring
    rw [hswap_rs]
    have hcard_eq : Fintype.card {v : {v : (freshDomain D) // v.1 ∉ U'} // v.1.1 ∉ U1} =
        Fintype.card {v : (freshDomain D) // v.1 ∉ U1} := Fintype.card_congr eRest
    have hPr_eq : ∀ F : ({v : (freshDomain D) // v.1 ∉ U1} → Fin n) → ℝ,
        mean P_r (fun yr => F (eFun yr)) =
        mean (productLaw (fun _ : {v : (freshDomain D) // v.1 ∉ U1} => unif (Ω := Fin n))) F := by
      intro F; unfold mean
      refine Finset.sum_bij (fun yr _ => eFun yr) (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => eFun.injective h)
        (fun y' _ => ⟨eFun.symm y', Finset.mem_univ _, eFun.apply_symm_apply y'⟩) ?_
      intro yr _; congr 1
      simp [P_r, productLaw, unif, hcard_eq]
    have hwsuf_eval : ∀ wsuf : Fin (L_macro n - t - 1) → Bool,
        mean P_r (fun yr => mean P_st (fun st =>
          let A := patchDFA D.val.1 (freshDomain D) (overrideY U1 Y_bg1 (eFun yr))
          let r := detRun A D.val.2.1 (S'.image (patchDFA D.val.1 (freshDomain D) Y_bg1 true)) U1 (List.ofFn wsuf)
          if E (yd ⟨⟨⟨v, (hv_props v hv).1⟩, (hv_props v hv).2.1⟩, (hv_props v hv).2.2⟩)
              ((List.ofFn wsuf ++ (stepsRun D A (B_macro n) st r.1 r.2).2.2.1).take d)
          then (1 : ℝ) else 0)) =
        tailExpect E d (yd ⟨⟨⟨v, (hv_props v hv).1⟩, (hv_props v hv).2.1⟩, (hv_props v hv).2.2⟩)
          (List.ofFn wsuf) := by
      intro wsuf
      rw [hPr_eq (fun y' => mean P_st (fun st =>
        let A := patchDFA D.val.1 (freshDomain D) (overrideY U1 Y_bg1 y')
        let r := detRun A D.val.2.1 (S'.image (patchDFA D.val.1 (freshDomain D) Y_bg1 true)) U1 (List.ofFn wsuf)
        if E (yd ⟨⟨⟨v, (hv_props v hv).1⟩, (hv_props v hv).2.1⟩, (hv_props v hv).2.2⟩)
            ((List.ofFn wsuf ++ (stepsRun D A (B_macro n) st r.1 r.2).2.2.1).take d)
        then (1 : ℝ) else 0))]
      apply detRun_stepsRun_expect_append_take hadm D (B_macro n) (List.ofFn wsuf)
        (S'.image (patchDFA D.val.1 (freshDomain D) Y_bg1 true)) U1 Y_bg1 hU1_old d
      · simp only [List.length_ofFn, ← hLm]
        have hLdef : batchLen n δ₀ em = Lm + B_macro n * (1 + dEpoch n δ₀ (m.1 + 1)) := by
          unfold batchLen; rw [hLm]
        omega
    simp_rw [hwsuf_eval]
    exact wordDist_expect_tailExpect E d (L_macro n - t - 1) _
  simp_rw [hinner_d]
  rw [FinProb.expect_sum]
  trans (∑ v ∈ F_det, μ_E)
  · apply Finset.sum_congr rfl; intro v hv
    simp only [hv, ↓reduceDIte]
    let idx : {v : {v : (freshDomain D) // v.1 ∉ U'} // v.1.1 ∈ U1} :=
      ⟨⟨⟨v, (hv_props v hv).1⟩, (hv_props v hv).2.1⟩, (hv_props v hv).2.2⟩
    exact pi_uniform_expect_coord idx
      (fun y => mean (bits alphaTilt alphaTilt_nonneg alphaTilt_le_one d)
        (fun u => if E y (List.ofFn u) then (1 : ℝ) else 0))
  · rw [Finset.sum_const, nsmul_eq_mul]
end SzykulaAvgReset
namespace SzykulaAvgReset.Step2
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
lemma stepsRun_expect_le_inv {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (S₀ U₀ : Finset (Fin n)) (w_len : ℕ)
    (h₁ h₂ : Finset (Fin n) → Finset (Fin n) → List Bool → ((freshDomain D) → Fin n) → ℝ)
    (hbase : ∀ (S' U' : Finset (Fin n)) (w_pre' : List Bool) (Y_bg' : (freshDomain D) → Fin n),
      D.val.2.2.2 ⊆ U' → w_pre'.length = w_len →
      detRun (patchDFA D.val.1 (freshDomain D) Y_bg') D.val.2.1 S₀ U₀ w_pre' = (S', U') →
      mean (productLaw (fun _ : {v : (freshDomain D) // v.1 ∉ U'} => unif (Ω := Fin n)))
        (fun Y_rem => h₁ S' U' w_pre' (overrideY U' Y_bg' Y_rem)) ≤
      mean (productLaw (fun _ : {v : (freshDomain D) // v.1 ∉ U'} => unif (Ω := Fin n)))
        (fun Y_rem => h₂ S' U' w_pre' (overrideY U' Y_bg' Y_rem))) :
    ∀ (k : ℕ) (S U : Finset (Fin n)) (w_acc : List Bool) (Y_bg : (freshDomain D) → Fin n),
      D.val.2.2.2 ⊆ U →
      w_acc.length + k * (1 + dEpoch n δ₀ (m.1 + 1)) = w_len →
      detRun (patchDFA D.val.1 (freshDomain D) Y_bg) D.val.2.1 S₀ U₀ w_acc = (S, U) →
      let P_Y := productLaw (fun _ : {v : (freshDomain D) // v.1 ∉ U} => unif (Ω := Fin n))
      let P_st := productLaw (fun _ : Fin k => stepAuxProb n δ₀ (m.1 + 1))
      mean P_Y (fun Y_rem => mean P_st (fun st =>
        let Y := overrideY U Y_bg Y_rem
        let r := stepsRun D (patchDFA D.val.1 (freshDomain D) Y) k st S U
        h₁ r.1 r.2.1 (w_acc ++ r.2.2.1) Y)) ≤
      mean P_Y (fun Y_rem => mean P_st (fun st =>
        let Y := overrideY U Y_bg Y_rem
        let r := stepsRun D (patchDFA D.val.1 (freshDomain D) Y) k st S U
        h₂ r.1 r.2.1 (w_acc ++ r.2.2.1) Y)) := by
  classical
  set em := m.1 + 1
  set dm := dEpoch n δ₀ em
  set rm := rEpoch n δ₀ em
  intro k
  induction k with
  | zero =>
      intro S U w_acc Y_bg hU hlen hacc
      dsimp only
      have hlen' : w_acc.length = w_len := by simpa using hlen
      have h1 : ∀ Y_rem : {v : (freshDomain D) // v.1 ∉ U} → Fin n,
          mean (productLaw (fun _ : Fin 0 => stepAuxProb n δ₀ em)) (fun st =>
            let Y := overrideY U Y_bg Y_rem
            let r := stepsRun D (patchDFA D.val.1 (freshDomain D) Y) 0 st S U
            h₁ r.1 r.2.1 (w_acc ++ r.2.2.1) Y) = h₁ S U w_acc (overrideY U Y_bg Y_rem) := by
        intro Y_rem; dsimp only [stepsRun]; rw [List.append_nil]; exact FinProb.expect_const _ _
      have h2 : ∀ Y_rem : {v : (freshDomain D) // v.1 ∉ U} → Fin n,
          mean (productLaw (fun _ : Fin 0 => stepAuxProb n δ₀ em)) (fun st =>
            let Y := overrideY U Y_bg Y_rem
            let r := stepsRun D (patchDFA D.val.1 (freshDomain D) Y) 0 st S U
            h₂ r.1 r.2.1 (w_acc ++ r.2.2.1) Y) = h₂ S U w_acc (overrideY U Y_bg Y_rem) := by
        intro Y_rem; dsimp only [stepsRun]; rw [List.append_nil]; exact FinProb.expect_const _ _
      rw [show (fun Y_rem => mean (productLaw (fun _ : Fin 0 => stepAuxProb n δ₀ em)) (fun st =>
            let Y := overrideY U Y_bg Y_rem
            let r := stepsRun D (patchDFA D.val.1 (freshDomain D) Y) 0 st S U
            h₁ r.1 r.2.1 (w_acc ++ r.2.2.1) Y)) = (fun Y_rem => h₁ S U w_acc (overrideY U Y_bg Y_rem))
            from funext h1,
          show (fun Y_rem => mean (productLaw (fun _ : Fin 0 => stepAuxProb n δ₀ em)) (fun st =>
            let Y := overrideY U Y_bg Y_rem
            let r := stepsRun D (patchDFA D.val.1 (freshDomain D) Y) 0 st S U
            h₂ r.1 r.2.1 (w_acc ++ r.2.2.1) Y)) = (fun Y_rem => h₂ S U w_acc (overrideY U Y_bg Y_rem))
            from funext h2]
      exact hbase S U w_acc Y_bg hU hlen' hacc
  | succ k ih =>
      intro S U w_acc Y_bg hU hlen hacc
      dsimp only
      let P_Y := productLaw (fun _ : {v : (freshDomain D) // v.1 ∉ U} => unif (Ω := Fin n))
      let P_sa := stepAuxProb n δ₀ em
      let P_sr := productLaw (fun _ : Fin k => stepAuxProb n δ₀ em)
      let eSt : (Fin (k + 1) → StepAux n δ₀ em) ≃ StepAux n δ₀ em × (Fin k → StepAux n δ₀ em) :=
        { toFun := fun f => (f 0, fun i => f i.succ)
          invFun := fun p i => Fin.cases p.1 p.2 i
          left_inv := fun f => funext fun i => by refine Fin.cases rfl (fun _ => rfl) i
          right_inv := fun p => Prod.ext rfl (funext fun _ => rfl) }
      have heSt_w : ∀ f, (productLaw (fun _ : Fin (k + 1) => P_sa)).val f =
          P_sa.val (eSt f).1 * P_sr.val (eSt f).2 := by
        intro f; dsimp only [productLaw, P_sa, P_sr, eSt, Equiv.coe_fn_mk]; exact Fin.prod_univ_succ _
      have hreidx : ∀ G : Finset (Fin n) → Finset (Fin n) → List Bool → ((freshDomain D) → Fin n) → ℝ,
          mean P_Y (fun Y_rem => mean (productLaw (fun _ : Fin (k + 1) => P_sa)) (fun st =>
            let Y := overrideY U Y_bg Y_rem
            let r := stepsRun D (patchDFA D.val.1 (freshDomain D) Y) (k + 1) st S U
            G r.1 r.2.1 (w_acc ++ r.2.2.1) Y)) =
          mean P_sa (fun sa0 => mean P_Y (fun Y_rem => mean P_sr (fun sr =>
            let Y := overrideY U Y_bg Y_rem
            let A := patchDFA D.val.1 (freshDomain D) Y
            let res1 := localOneStep D A sa0 S U
            let res2 := stepsRun D A k sr res1.1 res1.2.1
            G res2.1 res2.2.1 ((w_acc ++ (sa0.1 :: List.ofFn res1.2.2.1)) ++ res2.2.2.1) Y))) := by
        intro G
        unfold mean
        simp_rw [Finset.mul_sum]
        trans (∑ Y_rem : {v : (freshDomain D) // v.1 ∉ U} → Fin n,
            ∑ sa0 : StepAux n δ₀ em, ∑ sr : Fin k → StepAux n δ₀ em,
              P_Y.val Y_rem * (P_sa.val sa0 * P_sr.val sr) *
                (let Y := overrideY U Y_bg Y_rem
                 let A := patchDFA D.val.1 (freshDomain D) Y
                 let res1 := localOneStep D A sa0 S U
                 let res2 := stepsRun D A k sr res1.1 res1.2.1
                 G res2.1 res2.2.1 ((w_acc ++ (sa0.1 :: List.ofFn res1.2.2.1)) ++ res2.2.2.1) Y))
        · apply Finset.sum_congr rfl; intro Y_rem _
          rw [← Finset.sum_product']
          refine Finset.sum_bij (fun f _ => eSt f)
            (fun _ _ => Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩)
            (fun _ _ _ _ h => eSt.injective h)
            (fun p _ => ⟨eSt.symm p, Finset.mem_univ _, eSt.apply_symm_apply p⟩) ?_
          intro f _
          rw [heSt_w f]
          dsimp only [stepsRun, eSt, Equiv.coe_fn_mk]
          rw [List.append_assoc]; ring
        · rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro sa0 _
          apply Finset.sum_congr rfl; intro Y_rem _
          apply Finset.sum_congr rfl; intro sr _
          ring
      change mean P_Y _ ≤ mean P_Y _
      rw [hreidx h₁, hreidx h₂]
      apply FinProb.expect_mono; intro sa0
      cases hc : sa0.1
      ·
        have hres1 : ∀ Y_rem : {v : (freshDomain D) // v.1 ∉ U} → Fin n,
            let A := patchDFA D.val.1 (freshDomain D) (overrideY U Y_bg Y_rem)
            (localOneStep D A sa0 S U).2.2.1 = sa0.2.1 ∧
            ((localOneStep D A sa0 S U).1, (localOneStep D A sa0 S U).2.1) =
              detRun A D.val.2.1 (S.image (D.val.1 false)) U (List.ofFn sa0.2.1) := by
          intro Y_rem
          have hnotg : ¬ (goodBlueEvent n (D_max n δ₀) (patchDFA D.val.1 (freshDomain D) (overrideY U Y_bg Y_rem)) D.val.2.1 ∧
              sEpoch n δ₀ em < (S.card : ℝ) ∧ rm ≤ (freshRedSet D.val.2.1 S U).card ∧ sa0.1 = true) := by
            simp [hc]
          have h1 : (localOneStep D (patchDFA D.val.1 (freshDomain D) (overrideY U Y_bg Y_rem)) sa0 S U).2.2.1 = sa0.2.1 := by
            unfold localOneStep; dsimp only; rw [dif_neg hnotg]
          have hdet := (localOneStep_winners_spec D (patchDFA D.val.1 (freshDomain D) (overrideY U Y_bg Y_rem)) sa0 S U hU).1
          refine ⟨h1, ?_⟩
          rw [hdet, h1, hc]
          simp only [detRun, Bool.false_eq_true, ↓reduceIte]
          rfl
        have hrew : ∀ (G : Finset (Fin n) → Finset (Fin n) → List Bool → ((freshDomain D) → Fin n) → ℝ) Y_rem,
            mean P_sr (fun sr =>
              let Y := overrideY U Y_bg Y_rem
              let A := patchDFA D.val.1 (freshDomain D) Y
              let res1 := localOneStep D A sa0 S U
              let res2 := stepsRun D A k sr res1.1 res1.2.1
              G res2.1 res2.2.1 ((w_acc ++ (false :: List.ofFn res1.2.2.1)) ++ res2.2.2.1) Y) =
            let Y := overrideY U Y_bg Y_rem
            let r := detRun (patchDFA D.val.1 (freshDomain D) Y) D.val.2.1 (S.image (D.val.1 false)) U (List.ofFn sa0.2.1)
            mean P_sr (fun sr =>
              let res2 := stepsRun D (patchDFA D.val.1 (freshDomain D) Y) k sr r.1 r.2
              G res2.1 res2.2.1 ((w_acc ++ (false :: List.ofFn sa0.2.1)) ++ res2.2.2.1) Y) := by
          intro G Y_rem
          obtain ⟨hu1, hd1⟩ := hres1 Y_rem
          have hS1 : (localOneStep D (patchDFA D.val.1 (freshDomain D) (overrideY U Y_bg Y_rem)) sa0 S U).1 =
              (detRun (patchDFA D.val.1 (freshDomain D) (overrideY U Y_bg Y_rem)) D.val.2.1 (S.image (D.val.1 false)) U (List.ofFn sa0.2.1)).1 :=
            congrArg Prod.fst hd1
          have hU1 : (localOneStep D (patchDFA D.val.1 (freshDomain D) (overrideY U Y_bg Y_rem)) sa0 S U).2.1 =
              (detRun (patchDFA D.val.1 (freshDomain D) (overrideY U Y_bg Y_rem)) D.val.2.1 (S.image (D.val.1 false)) U (List.ofFn sa0.2.1)).2 :=
            congrArg Prod.snd hd1
          dsimp only
          apply congrArg (mean P_sr); funext sr
          rw [hu1, hS1, hU1]
        rw [show (fun Y_rem => mean P_sr (fun sr =>
              let Y := overrideY U Y_bg Y_rem
              let A := patchDFA D.val.1 (freshDomain D) Y
              let res1 := localOneStep D A sa0 S U
              let res2 := stepsRun D A k sr res1.1 res1.2.1
              h₁ res2.1 res2.2.1 ((w_acc ++ (false :: List.ofFn res1.2.2.1)) ++ res2.2.2.1) Y)) = _ from funext (hrew h₁),
            show (fun Y_rem => mean P_sr (fun sr =>
              let Y := overrideY U Y_bg Y_rem
              let A := patchDFA D.val.1 (freshDomain D) Y
              let res1 := localOneStep D A sa0 S U
              let res2 := stepsRun D A k sr res1.1 res1.2.1
              h₂ res2.1 res2.2.1 ((w_acc ++ (false :: List.ofFn res1.2.2.1)) ++ res2.2.2.1) Y)) = _ from funext (hrew h₂)]
        have hacc1 : detRun (patchDFA D.val.1 (freshDomain D) Y_bg) D.val.2.1 S₀ U₀ (w_acc ++ [false]) =
            (S.image (D.val.1 false), U) := by
          rw [detRun_append, hacc]; rfl
        have hwt : (w_acc ++ [false]) ++ List.ofFn sa0.2.1 = w_acc ++ (false :: List.ofFn sa0.2.1) := by
          simp [List.append_assoc]
        refine detRun_expect_le_inv D S₀ U₀ (w_acc ++ (false :: List.ofFn sa0.2.1))
          (fun S' U' Y => mean P_sr (fun sr =>
            let res2 := stepsRun D (patchDFA D.val.1 (freshDomain D) Y) k sr S' U'
            h₁ res2.1 res2.2.1 ((w_acc ++ (false :: List.ofFn sa0.2.1)) ++ res2.2.2.1) Y))
          (fun S' U' Y => mean P_sr (fun sr =>
            let res2 := stepsRun D (patchDFA D.val.1 (freshDomain D) Y) k sr S' U'
            h₂ res2.1 res2.2.1 ((w_acc ++ (false :: List.ofFn sa0.2.1)) ++ res2.2.2.1) Y))
          ?_ (w_acc ++ [false]) (List.ofFn sa0.2.1) (S.image (D.val.1 false)) U Y_bg hwt hU hacc1
        intro S' U' Y_bg' hU' hdet'
        exact ih S' U' (w_acc ++ (false :: List.ofFn sa0.2.1)) Y_bg' hU'
          (by
            simp only [List.length_append, List.length_cons, List.length_ofFn, dm, em]
            rw [add_mul, one_mul] at hlen; omega) hdet'
      ·
        set U1 : Finset (Fin n) := U ∪ S.filter (fun v => D.val.2.1 v = false)
        have hU_sub : U ⊆ U1 := Finset.subset_union_left
        have hU1_old : D.val.2.2.2 ⊆ U1 := Finset.Subset.trans hU hU_sub
        obtain ⟨eU, _, _, heU1, heU2, heUw⟩ :=
          pi_uniform_split_pred (α := {v : (freshDomain D) // v.1 ∉ U}) (n := n) (fun v => v.1.1 ∈ U1)
        let P_d := productLaw (fun _ : {v : {v : (freshDomain D) // v.1 ∉ U} // v.1.1 ∈ U1} =>
          unif (Ω := Fin n))
        let P_r := productLaw (fun _ : {v : {v : (freshDomain D) // v.1 ∉ U} // v.1.1 ∉ U1} =>
          unif (Ω := Fin n))
        let eRest : {v : {v : (freshDomain D) // v.1 ∉ U} // v.1.1 ∉ U1} ≃ {v : (freshDomain D) // v.1 ∉ U1} :=
          { toFun := fun x => ⟨x.1.1, x.2⟩
            invFun := fun x => ⟨⟨x.1, fun h => x.2 (hU_sub h)⟩, x.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        let eFun : ({v : {v : (freshDomain D) // v.1 ∉ U} // v.1.1 ∉ U1} → Fin n) ≃
            ({v : (freshDomain D) // v.1 ∉ U1} → Fin n) :=
          Equiv.arrowCongr eRest (Equiv.refl (Fin n))
        have hreidx_Y : ∀ F : ({v : (freshDomain D) // v.1 ∉ U} → Fin n) → ℝ,
            mean P_Y F = mean P_d (fun yd => mean P_r (fun yr => F (eU.symm (yd, yr)))) := by
          intro F; unfold mean; dsimp only; simp_rw [Finset.mul_sum]; rw [← Finset.sum_product']
          refine Finset.sum_bij (fun f _ => eU f) (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => eU.injective h)
            (fun p _ => ⟨eU.symm p, Finset.mem_univ _, eU.apply_symm_apply p⟩) ?_
          intro f _; rw [heUw f, eU.symm_apply_apply, mul_assoc]
        rw [hreidx_Y, hreidx_Y]
        apply FinProb.expect_mono; intro yd
        let Y_bg1 : (freshDomain D) → Fin n := fun v =>
          if hv : v.1 ∉ U then if hv' : v.1 ∈ U1 then yd ⟨⟨v, hv⟩, hv'⟩ else Y_bg v else Y_bg v
        have hY_eq : ∀ yr, overrideY U Y_bg (eU.symm (yd, yr)) = overrideY U1 Y_bg1 (eFun yr) := by
          intro yr; funext v
          by_cases hv : v.1 ∉ U
          · by_cases hv' : v.1 ∈ U1
            · simp only [overrideY, hv, hv', ↓reduceDIte, not_true_eq_false, Y_bg1]
              exact heU1 yd yr ⟨v, hv⟩ hv'
            · simp only [overrideY, hv, hv', ↓reduceDIte, not_false_eq_true, eFun, Equiv.arrowCongr,
                Equiv.coe_fn_mk, eRest]
              exact heU2 yd yr ⟨v, hv⟩ hv'
          · have hv' : v.1 ∈ U1 := hU_sub (not_not.mp hv)
            simp [overrideY, hv, hv', Y_bg1]
        have hS1_eq : ∀ yr, S.image (patchDFA D.val.1 (freshDomain D) (overrideY U Y_bg (eU.symm (yd, yr))) true) =
            S.image (patchDFA D.val.1 (freshDomain D) Y_bg1 true) := by
          intro yr; apply Finset.image_congr; intro x hx
          rw [hY_eq yr]; simp only [patchDFA, Bool.true_eq_false, ↓reduceIte]
          split_ifs with hxR
          · have hxU1 : x ∈ U1 :=
              Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, (Finset.mem_filter.mp hxR).2.1⟩)
            simp [overrideY, hxU1]
          · rfl
        let u_chosen : Fin dm → Bool :=
          (localOneStep D (patchDFA D.val.1 (freshDomain D) Y_bg1) sa0 S U).2.2.1
        have hu_eq : ∀ yr,
            (localOneStep D (patchDFA D.val.1 (freshDomain D) (overrideY U Y_bg (eU.symm (yd, yr)))) sa0 S U).2.2.1 =
              u_chosen := by
          intro yr
          set A1 := patchDFA D.val.1 (freshDomain D) (overrideY U Y_bg (eU.symm (yd, yr)))
          set A2 := patchDFA D.val.1 (freshDomain D) Y_bg1
          have hbo1 : blueObs A1 D.val.2.1 = blueObs D.val.1 D.val.2.1 := patchDFA_blueObs D _
          have hbo2 : blueObs A2 D.val.2.1 = blueObs D.val.1 D.val.2.1 := patchDFA_blueObs D _
          have hbo : blueObs A1 D.val.2.1 = blueObs A2 D.val.2.1 := hbo1.trans hbo2.symm
          have hbg := blueGraph_congr_blueObs hbo
          have hA_on_F : ∀ v ∈ freshRedSet D.val.2.1 S U, A1 true v = A2 true v := by
            intro v hv
            simp only [freshRedSet, Finset.mem_filter] at hv
            have hvR : v ∈ (freshDomain D) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv.2.1, fun hu => hv.2.2 (hU hu)⟩
            have hvU1 : v ∈ U1 := Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hv.1, hv.2.1⟩)
            simp only [A1, A2, patchDFA, Bool.true_eq_false, ↓reduceIte, hvR, ↓reduceDIte]
            rw [hY_eq yr]
            simp [overrideY, hvU1]
          dsimp only [u_chosen, localOneStep]
          by_cases hg2 : goodBlueEvent n (D_max n δ₀) A2 D.val.2.1 ∧
              sEpoch n δ₀ em < (S.card : ℝ) ∧ rm ≤ (freshRedSet D.val.2.1 S U).card ∧ sa0.1 = true
          · have hg1 : goodBlueEvent n (D_max n δ₀) A1 D.val.2.1 ∧
                sEpoch n δ₀ em < (S.card : ℝ) ∧ rm ≤ (freshRedSet D.val.2.1 S U).card ∧ sa0.1 = true :=
              ⟨(hbg.2.2.2.2.2 (D_max n δ₀)).mpr hg2.1, hg2.2⟩
            rw [dif_pos hg1, dif_pos hg2]
            have hY'eq : (fun i : Fin rm => A1 true (firstKFinset (freshRedSet D.val.2.1 S U) rm hg1.2.2.1 i)) =
                (fun i : Fin rm => A2 true (firstKFinset (freshRedSet D.val.2.1 S U) rm hg2.2.2.1 i)) :=
              funext fun i => hA_on_F _ (firstKFinset_mem _ _ _ i)
            have hY'pt : ∀ i, A1 true (firstKFinset (freshRedSet D.val.2.1 S U) rm hg1.2.2.1 i) =
                A2 true (firstKFinset (freshRedSet D.val.2.1 S U) rm hg2.2.2.1 i) := fun i => congrFun hY'eq i
            have hpred : (fun u : Fin dm → Bool => ∃ i j : Fin rm, i < j ∧
                ((A1 true (firstKFinset (freshRedSet D.val.2.1 S U) rm hg1.2.2.1 i) <
                    A1 true (firstKFinset (freshRedSet D.val.2.1 S U) rm hg1.2.2.1 j) ∧
                  (A1 true (firstKFinset (freshRedSet D.val.2.1 S U) rm hg1.2.2.1 i),
                   A1 true (firstKFinset (freshRedSet D.val.2.1 S U) rm hg1.2.2.1 j)) ∈ minLexCell A1 D.val.2.1 u) ∨
                 (A1 true (firstKFinset (freshRedSet D.val.2.1 S U) rm hg1.2.2.1 j) <
                    A1 true (firstKFinset (freshRedSet D.val.2.1 S U) rm hg1.2.2.1 i) ∧
                  (A1 true (firstKFinset (freshRedSet D.val.2.1 S U) rm hg1.2.2.1 j),
                   A1 true (firstKFinset (freshRedSet D.val.2.1 S U) rm hg1.2.2.1 i)) ∈ minLexCell A1 D.val.2.1 u))) =
                (fun u : Fin dm → Bool => ∃ i j : Fin rm, i < j ∧
                ((A2 true (firstKFinset (freshRedSet D.val.2.1 S U) rm hg2.2.2.1 i) <
                    A2 true (firstKFinset (freshRedSet D.val.2.1 S U) rm hg2.2.2.1 j) ∧
                  (A2 true (firstKFinset (freshRedSet D.val.2.1 S U) rm hg2.2.2.1 i),
                   A2 true (firstKFinset (freshRedSet D.val.2.1 S U) rm hg2.2.2.1 j)) ∈ minLexCell A2 D.val.2.1 u) ∨
                 (A2 true (firstKFinset (freshRedSet D.val.2.1 S U) rm hg2.2.2.1 j) <
                    A2 true (firstKFinset (freshRedSet D.val.2.1 S U) rm hg2.2.2.1 i) ∧
                  (A2 true (firstKFinset (freshRedSet D.val.2.1 S U) rm hg2.2.2.1 j),
                   A2 true (firstKFinset (freshRedSet D.val.2.1 S U) rm hg2.2.2.1 i)) ∈ minLexCell A2 D.val.2.1 u))) := by
              funext u; exact propext (by simp_rw [hY'pt, hbg.2.2.2.1])
            have hmc : mergePairCount A1 D.val.2.1 dm (fun i => A1 true (firstKFinset (freshRedSet D.val.2.1 S U) rm hg1.2.2.1 i)) =
                mergePairCount A2 D.val.2.1 dm (fun i => A2 true (firstKFinset (freshRedSet D.val.2.1 S U) rm hg2.2.2.1 i)) := by
              rw [hY'eq, hbg.2.2.2.2.1]
            by_cases hh2 : mergePairCount A2 D.val.2.1 dm (fun i => A2 true (firstKFinset (freshRedSet D.val.2.1 S U) rm hg2.2.2.1 i)) = 1 ∧
                ∃ u : Fin dm → Bool, ∃ i j : Fin rm, i < j ∧
                  ((A2 true (firstKFinset (freshRedSet D.val.2.1 S U) rm hg2.2.2.1 i) <
                      A2 true (firstKFinset (freshRedSet D.val.2.1 S U) rm hg2.2.2.1 j) ∧
                    (A2 true (firstKFinset (freshRedSet D.val.2.1 S U) rm hg2.2.2.1 i),
                     A2 true (firstKFinset (freshRedSet D.val.2.1 S U) rm hg2.2.2.1 j)) ∈ minLexCell A2 D.val.2.1 u) ∨
                   (A2 true (firstKFinset (freshRedSet D.val.2.1 S U) rm hg2.2.2.1 j) <
                      A2 true (firstKFinset (freshRedSet D.val.2.1 S U) rm hg2.2.2.1 i) ∧
                    (A2 true (firstKFinset (freshRedSet D.val.2.1 S U) rm hg2.2.2.1 j),
                     A2 true (firstKFinset (freshRedSet D.val.2.1 S U) rm hg2.2.2.1 i)) ∈ minLexCell A2 D.val.2.1 u))
            · have hh1 : mergePairCount A1 D.val.2.1 dm (fun i => A1 true (firstKFinset (freshRedSet D.val.2.1 S U) rm hg1.2.2.1 i)) = 1 ∧
                  ∃ u : Fin dm → Bool, ∃ i j : Fin rm, i < j ∧
                    ((A1 true (firstKFinset (freshRedSet D.val.2.1 S U) rm hg1.2.2.1 i) <
                        A1 true (firstKFinset (freshRedSet D.val.2.1 S U) rm hg1.2.2.1 j) ∧
                      (A1 true (firstKFinset (freshRedSet D.val.2.1 S U) rm hg1.2.2.1 i),
                       A1 true (firstKFinset (freshRedSet D.val.2.1 S U) rm hg1.2.2.1 j)) ∈ minLexCell A1 D.val.2.1 u) ∨
                     (A1 true (firstKFinset (freshRedSet D.val.2.1 S U) rm hg1.2.2.1 j) <
                        A1 true (firstKFinset (freshRedSet D.val.2.1 S U) rm hg1.2.2.1 i) ∧
                      (A1 true (firstKFinset (freshRedSet D.val.2.1 S U) rm hg1.2.2.1 j),
                       A1 true (firstKFinset (freshRedSet D.val.2.1 S U) rm hg1.2.2.1 i)) ∈ minLexCell A1 D.val.2.1 u)) :=
                ⟨hmc.trans hh2.1, by rw [hpred]; exact hh2.2⟩
              rw [dif_pos hh1, dif_pos hh2]
              have hcc : ∀ (P₁ P₂ : (Fin dm → Bool) → Prop) (hP : P₁ = P₂)
                  (h₁ : ∃ u, P₁ u) (h₂ : ∃ u, P₂ u), Classical.choose h₁ = Classical.choose h₂ := by
                intro P₁ P₂ hP _ _; subst hP; rfl
              exact hcc _ _ hpred hh1.2 hh2.2
            · have hh1 : ¬ (mergePairCount A1 D.val.2.1 dm (fun i => A1 true (firstKFinset (freshRedSet D.val.2.1 S U) rm hg1.2.2.1 i)) = 1 ∧
                  ∃ u : Fin dm → Bool, ∃ i j : Fin rm, i < j ∧
                    ((A1 true (firstKFinset (freshRedSet D.val.2.1 S U) rm hg1.2.2.1 i) <
                        A1 true (firstKFinset (freshRedSet D.val.2.1 S U) rm hg1.2.2.1 j) ∧
                      (A1 true (firstKFinset (freshRedSet D.val.2.1 S U) rm hg1.2.2.1 i),
                       A1 true (firstKFinset (freshRedSet D.val.2.1 S U) rm hg1.2.2.1 j)) ∈ minLexCell A1 D.val.2.1 u) ∨
                     (A1 true (firstKFinset (freshRedSet D.val.2.1 S U) rm hg1.2.2.1 j) <
                        A1 true (firstKFinset (freshRedSet D.val.2.1 S U) rm hg1.2.2.1 i) ∧
                      (A1 true (firstKFinset (freshRedSet D.val.2.1 S U) rm hg1.2.2.1 j),
                       A1 true (firstKFinset (freshRedSet D.val.2.1 S U) rm hg1.2.2.1 i)) ∈ minLexCell A1 D.val.2.1 u))) := by
                rintro ⟨h1, h2⟩; exact hh2 ⟨hmc.symm.trans h1, by rw [← hpred]; exact h2⟩
              rw [dif_neg hh1, dif_neg hh2, hbo]
          · have hg1 : ¬ (goodBlueEvent n (D_max n δ₀) A1 D.val.2.1 ∧
                sEpoch n δ₀ em < (S.card : ℝ) ∧ rm ≤ (freshRedSet D.val.2.1 S U).card ∧ sa0.1 = true) :=
              fun h => hg2 ⟨(hbg.2.2.2.2.2 (D_max n δ₀)).mp h.1, h.2⟩
            rw [dif_neg hg1, dif_neg hg2]
        have hrew : ∀ (G : Finset (Fin n) → Finset (Fin n) → List Bool → ((freshDomain D) → Fin n) → ℝ) yr,
            mean P_sr (fun sr =>
              let Y := overrideY U Y_bg (eU.symm (yd, yr))
              let A := patchDFA D.val.1 (freshDomain D) Y
              let res1 := localOneStep D A sa0 S U
              let res2 := stepsRun D A k sr res1.1 res1.2.1
              G res2.1 res2.2.1 ((w_acc ++ (true :: List.ofFn res1.2.2.1)) ++ res2.2.2.1) Y) =
            let Y := overrideY U1 Y_bg1 (eFun yr)
            let r := detRun (patchDFA D.val.1 (freshDomain D) Y) D.val.2.1
              (S.image (patchDFA D.val.1 (freshDomain D) Y_bg1 true)) U1 (List.ofFn u_chosen)
            mean P_sr (fun sr =>
              let res2 := stepsRun D (patchDFA D.val.1 (freshDomain D) Y) k sr r.1 r.2
              G res2.1 res2.2.1 ((w_acc ++ (true :: List.ofFn u_chosen)) ++ res2.2.2.1) Y) := by
          intro G yr
          have hdet := (localOneStep_winners_spec D (patchDFA D.val.1 (freshDomain D) (overrideY U Y_bg (eU.symm (yd, yr)))) sa0 S U hU).1
          rw [hu_eq yr, hc] at hdet
          simp only [detRun, ↓reduceIte] at hdet
          rw [hS1_eq yr] at hdet
          conv_rhs at hdet => rw [hY_eq yr]
          have hS1' : (localOneStep D (patchDFA D.val.1 (freshDomain D) (overrideY U Y_bg (eU.symm (yd, yr)))) sa0 S U).1 =
              (detRun (patchDFA D.val.1 (freshDomain D) (overrideY U1 Y_bg1 (eFun yr))) D.val.2.1
                (S.image (patchDFA D.val.1 (freshDomain D) Y_bg1 true)) U1 (List.ofFn u_chosen)).1 :=
            congrArg Prod.fst hdet
          have hU1' : (localOneStep D (patchDFA D.val.1 (freshDomain D) (overrideY U Y_bg (eU.symm (yd, yr)))) sa0 S U).2.1 =
              (detRun (patchDFA D.val.1 (freshDomain D) (overrideY U1 Y_bg1 (eFun yr))) D.val.2.1
                (S.image (patchDFA D.val.1 (freshDomain D) Y_bg1 true)) U1 (List.ofFn u_chosen)).2 :=
            congrArg Prod.snd hdet
          dsimp only
          apply congrArg (mean P_sr); funext sr
          rw [hu_eq yr, hS1', hU1', hY_eq yr]
        have hL_eq : mean P_r (fun yr => mean P_sr (fun sr =>
            let Y := overrideY U Y_bg (eU.symm (yd, yr))
            let A := patchDFA D.val.1 (freshDomain D) Y
            let res1 := localOneStep D A sa0 S U
            let res2 := stepsRun D A k sr res1.1 res1.2.1
            h₁ res2.1 res2.2.1 ((w_acc ++ (true :: List.ofFn res1.2.2.1)) ++ res2.2.2.1) Y)) =
            mean P_r (fun yr =>
              let Y := overrideY U1 Y_bg1 (eFun yr)
              let r := detRun (patchDFA D.val.1 (freshDomain D) Y) D.val.2.1
                (S.image (patchDFA D.val.1 (freshDomain D) Y_bg1 true)) U1 (List.ofFn u_chosen)
              mean P_sr (fun sr =>
                let res2 := stepsRun D (patchDFA D.val.1 (freshDomain D) Y) k sr r.1 r.2
                h₁ res2.1 res2.2.1 ((w_acc ++ (true :: List.ofFn u_chosen)) ++ res2.2.2.1) Y)) :=
          congrArg (mean P_r) (funext (hrew h₁))
        have hR_eq : mean P_r (fun yr => mean P_sr (fun sr =>
            let Y := overrideY U Y_bg (eU.symm (yd, yr))
            let A := patchDFA D.val.1 (freshDomain D) Y
            let res1 := localOneStep D A sa0 S U
            let res2 := stepsRun D A k sr res1.1 res1.2.1
            h₂ res2.1 res2.2.1 ((w_acc ++ (true :: List.ofFn res1.2.2.1)) ++ res2.2.2.1) Y)) =
            mean P_r (fun yr =>
              let Y := overrideY U1 Y_bg1 (eFun yr)
              let r := detRun (patchDFA D.val.1 (freshDomain D) Y) D.val.2.1
                (S.image (patchDFA D.val.1 (freshDomain D) Y_bg1 true)) U1 (List.ofFn u_chosen)
              mean P_sr (fun sr =>
                let res2 := stepsRun D (patchDFA D.val.1 (freshDomain D) Y) k sr r.1 r.2
                h₂ res2.1 res2.2.1 ((w_acc ++ (true :: List.ofFn u_chosen)) ++ res2.2.2.1) Y)) :=
          congrArg (mean P_r) (funext (hrew h₂))
        rw [hL_eq, hR_eq]
        have hcard_eq : Fintype.card {v : {v : (freshDomain D) // v.1 ∉ U} // v.1.1 ∉ U1} =
            Fintype.card {v : (freshDomain D) // v.1 ∉ U1} := Fintype.card_congr eRest
        have hPr_eq : ∀ F : ({v : (freshDomain D) // v.1 ∉ U1} → Fin n) → ℝ,
            mean P_r (fun yr => F (eFun yr)) =
            mean (productLaw (fun _ : {v : (freshDomain D) // v.1 ∉ U1} => unif (Ω := Fin n))) F := by
          intro F; unfold mean
          refine Finset.sum_bij (fun yr _ => eFun yr) (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => eFun.injective h)
            (fun y' _ => ⟨eFun.symm y', Finset.mem_univ _, eFun.apply_symm_apply y'⟩) ?_
          intro yr _; congr 1
          simp only [P_r, productLaw, unif, Finset.prod_const, Finset.card_univ,
            Fintype.card_fin, hcard_eq]
        rw [hPr_eq (fun y' => let Y := overrideY U1 Y_bg1 y'
              let r := detRun (patchDFA D.val.1 (freshDomain D) Y) D.val.2.1
                (S.image (patchDFA D.val.1 (freshDomain D) Y_bg1 true)) U1 (List.ofFn u_chosen)
              mean P_sr (fun sr =>
                let res2 := stepsRun D (patchDFA D.val.1 (freshDomain D) Y) k sr r.1 r.2
                h₁ res2.1 res2.2.1 ((w_acc ++ (true :: List.ofFn u_chosen)) ++ res2.2.2.1) Y)),
            hPr_eq (fun y' => let Y := overrideY U1 Y_bg1 y'
              let r := detRun (patchDFA D.val.1 (freshDomain D) Y) D.val.2.1
                (S.image (patchDFA D.val.1 (freshDomain D) Y_bg1 true)) U1 (List.ofFn u_chosen)
              mean P_sr (fun sr =>
                let res2 := stepsRun D (patchDFA D.val.1 (freshDomain D) Y) k sr r.1 r.2
                h₂ res2.1 res2.2.1 ((w_acc ++ (true :: List.ofFn u_chosen)) ++ res2.2.2.1) Y))]
        have hacc1 : detRun (patchDFA D.val.1 (freshDomain D) Y_bg1) D.val.2.1 S₀ U₀ (w_acc ++ [true]) =
            (S.image (patchDFA D.val.1 (freshDomain D) Y_bg1 true), U1) := by
          rw [detRun_append]
          have hpre : detRun (patchDFA D.val.1 (freshDomain D) Y_bg1) D.val.2.1 S₀ U₀ w_acc = (S, U) := by
            rw [← hacc]
            exact detRun_congr_on_U_end
              (A₁ := patchDFA D.val.1 (freshDomain D) Y_bg1) (A₂ := patchDFA D.val.1 (freshDomain D) Y_bg)
              (funext fun _ => rfl)
              (fun v hv => by
                have hnotR : v ∉ (freshDomain D) := by simp [freshDomain, hv]
                simp [patchDFA, hnotR])
              S₀ U₀ w_acc
              (fun v hv => by
                rw [hacc] at hv
                simp only [patchDFA, Bool.true_eq_false, ↓reduceIte]
                split_ifs with hvR
                · simp [Y_bg1, hv]
                · rfl)
          rw [hpre]; rfl
        have hwt : (w_acc ++ [true]) ++ List.ofFn u_chosen = w_acc ++ (true :: List.ofFn u_chosen) := by
          simp [List.append_assoc]
        refine detRun_expect_le_inv D S₀ U₀ (w_acc ++ (true :: List.ofFn u_chosen))
          (fun S' U' Y => mean P_sr (fun sr =>
            let res2 := stepsRun D (patchDFA D.val.1 (freshDomain D) Y) k sr S' U'
            h₁ res2.1 res2.2.1 ((w_acc ++ (true :: List.ofFn u_chosen)) ++ res2.2.2.1) Y))
          (fun S' U' Y => mean P_sr (fun sr =>
            let res2 := stepsRun D (patchDFA D.val.1 (freshDomain D) Y) k sr S' U'
            h₂ res2.1 res2.2.1 ((w_acc ++ (true :: List.ofFn u_chosen)) ++ res2.2.2.1) Y))
          ?_ (w_acc ++ [true]) (List.ofFn u_chosen)
          (S.image (patchDFA D.val.1 (freshDomain D) Y_bg1 true)) U1 Y_bg1 hwt hU1_old hacc1
        intro S' U' Y_bg' hU' hdet'
        exact ih S' U' (w_acc ++ (true :: List.ofFn u_chosen)) Y_bg' hU'
          (by
            simp only [List.length_append, List.length_cons, List.length_ofFn, dm, em]
            rw [add_mul, one_mul] at hlen; omega) hdet'
lemma stepAux_split_at {n : ℕ} [NeZero n] {δ₀ : ℝ} {em N k : ℕ} (hk : k < N) :
    ∃ e : (Fin N → StepAux n δ₀ em) ≃
        (Fin k → StepAux n δ₀ em) × StepAux n δ₀ em × (Fin (N - k - 1) → StepAux n δ₀ em),
      (∀ f i, (e f).1 i = f ⟨i.1, Nat.lt_trans i.isLt hk⟩) ∧
      (∀ f, (e f).2.1 = f ⟨k, hk⟩) ∧
      (∀ f j, (e f).2.2 j = f ⟨k + 1 + j.1, by omega⟩) ∧
      (∀ f, (productLaw (fun _ : Fin N => stepAuxProb n δ₀ em)).val f =
        (productLaw (fun _ : Fin k => stepAuxProb n δ₀ em)).val (e f).1 *
        ((stepAuxProb n δ₀ em).val (e f).2.1 *
         (productLaw (fun _ : Fin (N - k - 1) => stepAuxProb n δ₀ em)).val (e f).2.2)) := by
  let e : (Fin N → StepAux n δ₀ em) ≃
      (Fin k → StepAux n δ₀ em) × StepAux n δ₀ em × (Fin (N - k - 1) → StepAux n δ₀ em) :=
    { toFun := fun f => (fun i => f ⟨i.1, Nat.lt_trans i.isLt hk⟩,
                         f ⟨k, hk⟩,
                         fun j => f ⟨k + 1 + j.1, by omega⟩)
      invFun := fun p i =>
        if h1 : i.1 < k then p.1 ⟨i.1, h1⟩
        else if h2 : i.1 = k then p.2.1
        else p.2.2 ⟨i.1 - (k + 1), by omega⟩
      left_inv := fun f => funext fun i => by
        by_cases h1 : i.1 < k
        · simp [h1]
        · by_cases h2 : i.1 = k
          · dsimp only; simp only [h1, ↓reduceDIte]; simp only [h2, ↓reduceDIte]; exact congrArg f (Fin.ext h2.symm)
          · dsimp only; simp only [h1, h2, ↓reduceDIte]; exact congrArg f (Fin.ext (by dsimp only; omega))
      right_inv := fun p => Prod.ext
        (funext fun i => by simp [i.isLt])
        (Prod.ext (by simp) (funext fun j => by
          have h1 : ¬ (k + 1 + j.1 < k) := by omega
          have h2 : ¬ (k + 1 + j.1 = k) := by omega
          dsimp only; simp only [h1, h2, ↓reduceDIte]
          exact congrArg p.2.2 (Fin.ext (by dsimp only; omega)))) }
  refine ⟨e, fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl, fun f => ?_⟩
  let g : Fin N → ℝ := fun i => (stepAuxProb n δ₀ em).val (f i)
  change (∏ i : Fin N, g i) = (∏ i : Fin k, g ⟨i.1, Nat.lt_trans i.isLt hk⟩) *
    (g ⟨k, hk⟩ * ∏ j : Fin (N - k - 1), g ⟨k + 1 + j.1, by omega⟩)
  let eIdx : Fin N ≃ Fin k ⊕ (Unit ⊕ Fin (N - k - 1)) :=
    { toFun := fun i =>
        if h1 : i.1 < k then Sum.inl ⟨i.1, h1⟩
        else if h2 : i.1 = k then Sum.inr (Sum.inl ())
        else Sum.inr (Sum.inr ⟨i.1 - (k + 1), by omega⟩)
      invFun := fun s => match s with
        | Sum.inl i => ⟨i.1, Nat.lt_trans i.isLt hk⟩
        | Sum.inr (Sum.inl ()) => ⟨k, hk⟩
        | Sum.inr (Sum.inr j) => ⟨k + 1 + j.1, by omega⟩
      left_inv := fun i => by
        by_cases h1 : i.1 < k
        · simp [h1]
        · by_cases h2 : i.1 = k
          · simp only [h1, ↓reduceDIte]; simp only [h2, ↓reduceDIte]; exact Fin.ext h2.symm
          · simp only [h1, ↓reduceDIte]; simp only [h2, ↓reduceDIte]; exact Fin.ext (by dsimp only; omega)
      right_inv := fun s => by
        rcases s with i | ⟨⟨⟩ | j⟩
        · simp [i.isLt]
        · simp
        · have h1 : ¬ (k + 1 + j.1 < k) := by omega
          have h2 : ¬ (k + 1 + j.1 = k) := by omega
          simp only [h1, ↓reduceDIte]; simp only [h2, ↓reduceDIte]
          exact congrArg (Sum.inr ∘ Sum.inr) (Fin.ext (by dsimp only; omega)) }
  rw [← Equiv.prod_comp eIdx.symm g, Fintype.prod_sum_type]
  congr 1
  rw [Fintype.prod_sum_type, Fintype.prod_unique]
  rfl
lemma qMiss_bounds {n : ℕ} [NeZero n] {δ₀ : ℝ}
    (hadm : Phase2Admissible n δ₀) {m : Fin (M_epochs n)} (D : MacroGoodData n δ₀ m)
    (u : Fin (dEpoch n δ₀ (m.1 + 1)) → Bool) :
    (1 - M_ub) * wordProbAlpha alphaTilt (List.ofFn u) ≤
      qMiss D.val.1 D.val.2.1 (rEpoch n δ₀ (m.1 + 1)) u ∧
    qMiss D.val.1 D.val.2.1 (rEpoch n δ₀ (m.1 + 1)) u ≤
      (1 / (1 - M_ub)) * wordProbAlpha alphaTilt (List.ofFn u) := by
  have h61 := lemma6_1_merge_rate D.property.2.1 (dEpoch_pos hadm m.isLt) (dEpoch_le_D_max hadm m.isLt)
    (le_trans (by norm_num) (rEpoch_ge_100000 hadm m.isLt)) (dEpoch_beta_bounds hadm m.isLt)
  have hM_nn : 0 ≤ totalMergeProb D.val.1 D.val.2.1 (dEpoch n δ₀ (m.1 + 1)) (rEpoch n δ₀ (m.1 + 1)) := by
    unfold totalMergeProb; exact Finset.sum_nonneg fun _ _ => FinProb.prob_nonneg _ _
  have hqM_nn : 0 ≤ qMerge D.val.1 D.val.2.1 (rEpoch n δ₀ (m.1 + 1)) u := FinProb.prob_nonneg _ _
  have hp_nn : 0 ≤ wordProbAlpha alphaTilt (List.ofFn u) := by
    rw [wordProbAlpha_eq_wordDist_weight]; exact FinProb.nonneg _ _
  have h1mM_pos : 0 < 1 - totalMergeProb D.val.1 D.val.2.1 (dEpoch n δ₀ (m.1 + 1)) (rEpoch n δ₀ (m.1 + 1)) := by
    linarith only [h61.2.1, M_ub_lt_one]
  have h1mMub_pos : 0 < 1 - M_ub := by linarith only [M_ub_lt_one]
  unfold qMiss
  constructor
  · rw [le_div_iff₀ h1mM_pos]
    have h1 : (1 - M_ub) * wordProbAlpha alphaTilt (List.ofFn u) *
        (1 - totalMergeProb D.val.1 D.val.2.1 (dEpoch n δ₀ (m.1 + 1)) (rEpoch n δ₀ (m.1 + 1))) ≤
        (1 - M_ub) * wordProbAlpha alphaTilt (List.ofFn u) * 1 := by
      gcongr; linarith only [hM_nn]
    linarith only [h1, h61.1 u]
  · rw [div_le_iff₀ h1mM_pos]
    have h1 : wordProbAlpha alphaTilt (List.ofFn u) - qMerge D.val.1 D.val.2.1 (rEpoch n δ₀ (m.1 + 1)) u ≤
        wordProbAlpha alphaTilt (List.ofFn u) := by linarith only [hqM_nn]
    have h2 : 1 / (1 - M_ub) * wordProbAlpha alphaTilt (List.ofFn u) * (1 - M_ub) =
        wordProbAlpha alphaTilt (List.ofFn u) := by field_simp [ne_of_gt h1mMub_pos]
    have h3 : 1 / (1 - M_ub) * wordProbAlpha alphaTilt (List.ofFn u) * (1 - M_ub) ≤
        1 / (1 - M_ub) * wordProbAlpha alphaTilt (List.ofFn u) *
          (1 - totalMergeProb D.val.1 D.val.2.1 (dEpoch n δ₀ (m.1 + 1)) (rEpoch n δ₀ (m.1 + 1))) := by
      gcongr; linarith only [h61.2.1]
    linarith only [h1, h2, h3]
lemma stepsRun_split_at_k {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (A : (Bool → Fin n → Fin n)) (k : ℕ) (hk : k < B_macro n)
    (st : Fin (B_macro n) → StepAux n δ₀ (m.1 + 1)) (S U : Finset (Fin n)) :
    let r_pre := stepsRun D A k (fun i => st ⟨i.1, Nat.lt_trans i.isLt hk⟩) S U
    let sa_k := st ⟨k, hk⟩
    let r_k := localOneStep D A sa_k r_pre.1 r_pre.2.1
    let r_suf := stepsRun D A (B_macro n - k - 1) (fun j => st ⟨k + 1 + j.1, by omega⟩) r_k.1 r_k.2.1
    (stepsRun D A (B_macro n) st S U).2.2.1 =
      r_pre.2.2.1 ++ ((sa_k.1 :: List.ofFn r_k.2.2.1) ++ r_suf.2.2.1) ∧
    r_k.2.2.2 ⊆ (stepsRun D A (B_macro n) st S U).2.2.2 := by
  have hgen : ∀ (N k : ℕ) (hk : k < N) (st : Fin N → StepAux n δ₀ (m.1 + 1)) (S U : Finset (Fin n)),
      let r_pre := stepsRun D A k (fun i => st ⟨i.1, Nat.lt_trans i.isLt hk⟩) S U
      let sa_k := st ⟨k, hk⟩
      let r_k := localOneStep D A sa_k r_pre.1 r_pre.2.1
      let r_suf := stepsRun D A (N - k - 1) (fun j => st ⟨k + 1 + j.1, by omega⟩) r_k.1 r_k.2.1
      (stepsRun D A N st S U).2.2.1 =
        r_pre.2.2.1 ++ ((sa_k.1 :: List.ofFn r_k.2.2.1) ++ r_suf.2.2.1) ∧
      r_k.2.2.2 ⊆ (stepsRun D A N st S U).2.2.2 := by
    intro N
    induction N with
    | zero => intro k hk; omega
    | succ N ih =>
        intro k hk st S U
        cases k with
        | zero =>
            dsimp only [stepsRun]
            have hsub : N + 1 - 0 - 1 = N := by omega
            have hcast : ∀ (m₁ : ℕ) (hm : m₁ = N) (f : Fin m₁ → StepAux n δ₀ (m.1 + 1))
                (S' U' : Finset (Fin n)),
                (∀ j : Fin m₁, f j = st ⟨1 + j.1, by omega⟩) →
                stepsRun D A m₁ f S' U' = stepsRun D A N (fun j => st j.succ) S' U' := by
              intro m₁ hm; subst hm; intro f S' U' hf
              have : f = fun j => st j.succ := funext fun j => (hf j).trans (congrArg st (Fin.ext (by dsimp only [Fin.succ]; omega)))
              rw [this]
            have hr := hcast (N + 1 - 0 - 1) hsub (fun j => st ⟨0 + 1 + j.1, by omega⟩)
              (localOneStep D A (st 0) S U).1 (localOneStep D A (st 0) S U).2.1 (fun j => rfl)
            have h0 : st ⟨0, hk⟩ = st 0 := rfl
            rw [h0, hr]
            exact ⟨by simp, Finset.subset_union_left⟩
        | succ k' =>
            have hk' : k' < N := by omega
            obtain ⟨ihW, ihWin⟩ := ih k' hk' (fun j => st j.succ)
              (localOneStep D A (st 0) S U).1 (localOneStep D A (st 0) S U).2.1
            dsimp only [stepsRun] at ihW ihWin ⊢
            have hsub : N + 1 - (k' + 1) - 1 = N - k' - 1 := by omega
            have hpre_eq : (fun i : Fin k' => st ⟨i.succ.1, Nat.lt_trans i.succ.isLt hk⟩) =
                (fun i : Fin k' => (fun j : Fin N => st j.succ) ⟨i.1, Nat.lt_trans i.isLt hk'⟩) := by
              funext i; rfl
            have hsak_eq : st ⟨k' + 1, hk⟩ = (fun j : Fin N => st j.succ) ⟨k', hk'⟩ := rfl
            have hsuf_eq : ∀ S' U',
                stepsRun D A (N + 1 - (k' + 1) - 1) (fun j => st ⟨k' + 1 + 1 + j.1, by omega⟩) S' U' =
                stepsRun D A (N - k' - 1) (fun j => (fun j' : Fin N => st j'.succ) ⟨k' + 1 + j.1, by omega⟩) S' U' := by
              intro S' U'
              have hcast : ∀ (m₁ m₂ : ℕ) (hm : m₁ = m₂)
                  (f₁ : Fin m₁ → StepAux n δ₀ (m.1 + 1)) (f₂ : Fin m₂ → StepAux n δ₀ (m.1 + 1)),
                  (∀ j : Fin m₁, f₁ j = f₂ ⟨j.1, hm ▸ j.isLt⟩) →
                  stepsRun D A m₁ f₁ S' U' = stepsRun D A m₂ f₂ S' U' := by
                intro m₁ m₂ hm; subst hm; intro f₁ f₂ hf; rw [funext hf]
              exact hcast _ _ hsub _ _ (fun j => congrArg st (Fin.ext (by dsimp only [Fin.succ]; omega)))
            rw [ihW, hpre_eq, hsak_eq, hsuf_eq]
            exact ⟨by simp [List.append_assoc], Finset.Subset.trans ihWin Finset.subset_union_right⟩
  exact hgen (B_macro n) k hk st S U
lemma localProb_peel_to_step_k {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (k : ℕ) (hk : k < B_macro n)
    (H₁ H₂ : Finset (Fin n) → Finset (Fin n) → List Bool → ((freshDomain D) → Fin n) →
      StepAux n δ₀ (m.1 + 1) → (Fin (B_macro n - k - 1) → StepAux n δ₀ (m.1 + 1)) → ℝ)
    (hstep : ∀ (S_k U_k : Finset (Fin n)) (w_pre : List Bool) (Y_bg : (freshDomain D) → Fin n),
      D.val.2.2.2 ⊆ U_k →
      w_pre.length = L_macro n + k * (1 + dEpoch n δ₀ (m.1 + 1)) →
      detRun (patchDFA D.val.1 (freshDomain D) Y_bg) D.val.2.1 D.val.2.2.1 D.val.2.2.2 w_pre = (S_k, U_k) →
      mean (productLaw (fun _ : {v : (freshDomain D) // v.1 ∉ U_k} => unif (Ω := Fin n)))
        (fun Y_rem => mean (stepAuxProb n δ₀ (m.1 + 1)) (fun sa_k =>
          mean (productLaw (fun _ : Fin (B_macro n - k - 1) => stepAuxProb n δ₀ (m.1 + 1))) (fun st_suf =>
            H₁ S_k U_k w_pre (overrideY U_k Y_bg Y_rem) sa_k st_suf))) ≤
      mean (productLaw (fun _ : {v : (freshDomain D) // v.1 ∉ U_k} => unif (Ω := Fin n)))
        (fun Y_rem => mean (stepAuxProb n δ₀ (m.1 + 1)) (fun sa_k =>
          mean (productLaw (fun _ : Fin (B_macro n - k - 1) => stepAuxProb n δ₀ (m.1 + 1))) (fun st_suf =>
            H₂ S_k U_k w_pre (overrideY U_k Y_bg Y_rem) sa_k st_suf)))) :
    let eSt := (stepAux_split_at (n := n) (δ₀ := δ₀) (em := m.1 + 1) hk).choose
    mean (localProb D) (fun z =>
      let A := patchDFA D.val.1 (freshDomain D) z.1
      let r_pad := detRun A D.val.2.1 D.val.2.2.1 D.val.2.2.2 (List.ofFn z.2.1)
      let p := eSt z.2.2
      let r_pre := stepsRun D A k p.1 r_pad.1 r_pad.2
      H₁ r_pre.1 r_pre.2.1 (List.ofFn z.2.1 ++ r_pre.2.2.1) z.1 p.2.1 p.2.2) ≤
    mean (localProb D) (fun z =>
      let A := patchDFA D.val.1 (freshDomain D) z.1
      let r_pad := detRun A D.val.2.1 D.val.2.2.1 D.val.2.2.2 (List.ofFn z.2.1)
      let p := eSt z.2.2
      let r_pre := stepsRun D A k p.1 r_pad.1 r_pad.2
      H₂ r_pre.1 r_pre.2.1 (List.ofFn z.2.1 ++ r_pre.2.2.1) z.1 p.2.1 p.2.2) := by
  classical
  intro eSt
  let em := m.1 + 1
  let dm := dEpoch n δ₀ em
  have heSt := (stepAux_split_at (n := n) (δ₀ := δ₀) (em := em) hk).choose_spec
  let P_Y0 := productLaw (fun _ : (freshDomain D) => unif (Ω := Fin n))
  let P_pad := bits alphaTilt alphaTilt_nonneg alphaTilt_le_one (L_macro n)
  let P_pre := productLaw (fun _ : Fin k => stepAuxProb n δ₀ em)
  let P_sa := stepAuxProb n δ₀ em
  let P_suf := productLaw (fun _ : Fin (B_macro n - k - 1) => stepAuxProb n δ₀ em)
  have hreidx : ∀ (H : Finset (Fin n) → Finset (Fin n) → List Bool → ((freshDomain D) → Fin n) →
      StepAux n δ₀ em → (Fin (B_macro n - k - 1) → StepAux n δ₀ em) → ℝ),
      mean (localProb D) (fun z =>
        let A := patchDFA D.val.1 (freshDomain D) z.1
        let r_pad := detRun A D.val.2.1 D.val.2.2.1 D.val.2.2.2 (List.ofFn z.2.1)
        let p := eSt z.2.2
        let r_pre := stepsRun D A k p.1 r_pad.1 r_pad.2
        H r_pre.1 r_pre.2.1 (List.ofFn z.2.1 ++ r_pre.2.2.1) z.1 p.2.1 p.2.2) =
      mean P_pad (fun pad => mean P_Y0 (fun Y => mean P_pre (fun st_pre =>
        let A := patchDFA D.val.1 (freshDomain D) Y
        let r_pad := detRun A D.val.2.1 D.val.2.2.1 D.val.2.2.2 (List.ofFn pad)
        let r_pre := stepsRun D A k st_pre r_pad.1 r_pad.2
        mean P_sa (fun sa_k => mean P_suf (fun st_suf =>
          H r_pre.1 r_pre.2.1 (List.ofFn pad ++ r_pre.2.2.1) Y sa_k st_suf))))) := by
    intro H
    unfold localProb batchAuxProb mean
    dsimp only
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, independent, Finset.mul_sum]
    trans (∑ Y : (freshDomain D) → Fin n, ∑ pad : Fin (L_macro n) → Bool,
        ∑ st_pre : Fin k → StepAux n δ₀ em, ∑ sa_k : StepAux n δ₀ em,
        ∑ st_suf : Fin (B_macro n - k - 1) → StepAux n δ₀ em,
          P_Y0.val Y * (P_pad.val pad * (P_pre.val st_pre * (P_sa.val sa_k * P_suf.val st_suf))) *
            (let A := patchDFA D.val.1 (freshDomain D) Y
             let r_pad := detRun A D.val.2.1 D.val.2.2.1 D.val.2.2.2 (List.ofFn pad)
             let r_pre := stepsRun D A k st_pre r_pad.1 r_pad.2
             H r_pre.1 r_pre.2.1 (List.ofFn pad ++ r_pre.2.2.1) Y sa_k st_suf))
    · apply Finset.sum_congr rfl; intro Y _
      apply Finset.sum_congr rfl; intro pad _
      rw [← Equiv.sum_comp eSt.symm]
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl; intro st_pre _
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl; intro sa_k _
      apply Finset.sum_congr rfl; intro st_suf _
      have hw := heSt.2.2.2 (eSt.symm (st_pre, sa_k, st_suf))
      have happ : eSt (eSt.symm (st_pre, sa_k, st_suf)) = (st_pre, sa_k, st_suf) := eSt.apply_symm_apply _
      change (productLaw (fun _ : Fin (B_macro n) => stepAuxProb n δ₀ em)).val (eSt.symm (st_pre, sa_k, st_suf)) =
        P_pre.val (eSt (eSt.symm (st_pre, sa_k, st_suf))).1 *
        (P_sa.val (eSt (eSt.symm (st_pre, sa_k, st_suf))).2.1 *
         P_suf.val (eSt (eSt.symm (st_pre, sa_k, st_suf))).2.2) at hw
      rw [happ] at hw ⊢
      rw [hw]
    · rw [Finset.sum_comm]
      simp only [← mul_assoc, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro pad _
      apply Finset.sum_congr rfl; intro Y _
      apply Finset.sum_congr rfl; intro st_pre _
      simp only [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl; intro b _
      apply Finset.sum_congr rfl; intro c _
      apply Finset.sum_congr rfl; intro d _
      apply Finset.sum_congr rfl; intro st_suf _
      ring
  have h1 := hreidx H₁
  have h2 := hreidx H₂
  rw [h1, h2]
  apply FinProb.expect_mono; intro pad
  obtain ⟨w_pad, hw_pad⟩ : ∃ w : List Bool, w = List.ofFn pad := ⟨_, rfl⟩
  have hw_pad_len : w_pad.length = L_macro n := by rw [hw_pad, List.length_ofFn]
  simp_rw [← hw_pad]
  let g₁ : Finset (Fin n) → Finset (Fin n) → ((freshDomain D) → Fin n) → ℝ := fun S U Y =>
    mean P_pre (fun st_pre =>
      let A := patchDFA D.val.1 (freshDomain D) Y
      let r_pre := stepsRun D A k st_pre S U
      mean P_sa (fun sa_k => mean P_suf (fun st_suf =>
        H₁ r_pre.1 r_pre.2.1 (w_pad ++ r_pre.2.2.1) Y sa_k st_suf)))
  let g₂ : Finset (Fin n) → Finset (Fin n) → ((freshDomain D) → Fin n) → ℝ := fun S U Y =>
    mean P_pre (fun st_pre =>
      let A := patchDFA D.val.1 (freshDomain D) Y
      let r_pre := stepsRun D A k st_pre S U
      mean P_sa (fun sa_k => mean P_suf (fun st_suf =>
        H₂ r_pre.1 r_pre.2.1 (w_pad ++ r_pre.2.2.1) Y sa_k st_suf)))
  let Y_dummy : (freshDomain D) → Fin n := fun _ => ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩
  rw [expect_R_fresh_eq_overrideY_Uold D Y_dummy, expect_R_fresh_eq_overrideY_Uold D Y_dummy]
  have hbase_pad : ∀ (S_p U_p : Finset (Fin n)) (Y_bg : (freshDomain D) → Fin n),
      D.val.2.2.2 ⊆ U_p →
      detRun (patchDFA D.val.1 (freshDomain D) Y_bg) D.val.2.1 D.val.2.2.1 D.val.2.2.2 w_pad = (S_p, U_p) →
      mean (productLaw (fun _ : {v : (freshDomain D) // v.1 ∉ U_p} => unif (Ω := Fin n)))
        (fun Y_rem => g₁ S_p U_p (overrideY U_p Y_bg Y_rem)) ≤
      mean (productLaw (fun _ : {v : (freshDomain D) // v.1 ∉ U_p} => unif (Ω := Fin n)))
        (fun Y_rem => g₂ S_p U_p (overrideY U_p Y_bg Y_rem)) := by
    intro S_p U_p Y_bg hUp hdetp
    exact stepsRun_expect_le_inv D D.val.2.2.1 D.val.2.2.2 (L_macro n + k * (1 + dm))
      (fun S U w Y => mean P_sa (fun sa_k => mean P_suf (fun st_suf => H₁ S U w Y sa_k st_suf)))
      (fun S U w Y => mean P_sa (fun sa_k => mean P_suf (fun st_suf => H₂ S U w Y sa_k st_suf)))
      (fun S_k U_k w_pre Y_bg' hUk hw_len hdetk => hstep S_k U_k w_pre Y_bg' hUk hw_len hdetk)
      k S_p U_p w_pad Y_bg hUp (by rw [hw_pad_len]) hdetp
  have hdet0 : detRun (patchDFA D.val.1 (freshDomain D) Y_dummy) D.val.2.1 D.val.2.2.1 D.val.2.2.2 [] = (D.val.2.2.1, D.val.2.2.2) := rfl
  exact detRun_expect_le_inv D D.val.2.2.1 D.val.2.2.2 w_pad g₁ g₂ hbase_pad [] w_pad D.val.2.2.1 D.val.2.2.2 Y_dummy
    (List.nil_append w_pad) Finset.Subset.rfl hdet0
lemma posC_fixed_u_eval {n : ℕ} [NeZero n] {δ₀ : ℝ}
    (hadm : Phase2Admissible n δ₀) {m : Fin (M_epochs n)} (D : MacroGoodData n δ₀ m)
    (k r t τ : ℕ) (hk : k < B_macro n) (hr1 : 1 ≤ r) (hr2 : r ≤ dEpoch n δ₀ (m.1 + 1))
    (ht_eq : t = L_macro n + k * (1 + dEpoch n δ₀ (m.1 + 1)) + r)
    (ht_lt : t < τ) (hτ_le : τ ≤ batchLen n δ₀ (m.1 + 1))
    (F_sub : (Bool → Fin n → Fin n) → List Bool → ℕ → Finset (Fin n))
    (hadapt : ∀ (Y₁ Y₂ : (freshDomain D) → Fin n) (w₁ w₂ : List Bool),
      w₁.take t = w₂.take t →
      (∀ v : (freshDomain D),
        v.1 ∈ detRevAt (patchDFA D.val.1 (freshDomain D) Y₁) D.val.2.1 D.val.2.2.1 D.val.2.2.2 w₁ t → Y₁ v = Y₂ v) →
      F_sub (patchDFA D.val.1 (freshDomain D) Y₁) w₁ t = F_sub (patchDFA D.val.1 (freshDomain D) Y₂) w₂ t)
    (E : Fin n → List Bool → Prop)
    (S1 U1 : Finset (Fin n)) (w_pre1 : List Bool) (Y_bg1 : (freshDomain D) → Fin n)
    (hU1 : D.val.2.2.2 ⊆ U1)
    (hw_pre1 : w_pre1.length = L_macro n + k * (1 + dEpoch n δ₀ (m.1 + 1)) + 1)
    (hdet1 : detRun (patchDFA D.val.1 (freshDomain D) Y_bg1) D.val.2.1 D.val.2.2.1 D.val.2.2.2 w_pre1 = (S1, U1))
    (u_k : Fin (dEpoch n δ₀ (m.1 + 1)) → Bool) (hu_r : u_k ⟨r - 1, by omega⟩ = true)
    (hsub_u : ∀ (S_t U_t : Finset (Fin n)) (Y_bg_t : (freshDomain D) → Fin n),
      D.val.2.2.2 ⊆ U_t →
      detRun (patchDFA D.val.1 (freshDomain D) Y_bg_t) D.val.2.1 D.val.2.2.1 D.val.2.2.2 (w_pre1 ++ (List.ofFn u_k).take (r - 1)) = (S_t, U_t) →
      F_sub (patchDFA D.val.1 (freshDomain D) Y_bg_t) (w_pre1 ++ (List.ofFn u_k).take (r - 1)) t ⊆
        freshRedSet D.val.2.1 S_t U_t) :
    let d := τ - (t + 1)
    let em := m.1 + 1
    let u_pre := (List.ofFn u_k).take (r - 1)
    let u_suf := (List.ofFn u_k).drop r
    let P_Y1 := productLaw (fun _ : {v : (freshDomain D) // v.1 ∉ U1} => unif (Ω := Fin n))
    let P_suf := productLaw (fun _ : Fin (B_macro n - k - 1) => stepAuxProb n δ₀ em)
    open Classical in
    mean P_Y1 (fun Y_rem1 => mean P_suf (fun st_suf =>
      let Y := overrideY U1 Y_bg1 Y_rem1
      let A := patchDFA D.val.1 (freshDomain D) Y
      let r_end := detRun A D.val.2.1 D.val.2.2.1 D.val.2.2.2 (w_pre1 ++ List.ofFn u_k)
      let w_full := w_pre1 ++ (List.ofFn u_k ++ (stepsRun D A (B_macro n - k - 1) st_suf r_end.1 r_end.2).2.2.1)
      (((F_sub A w_full t).filter (fun v => E (A true v) ((w_full.drop (t + 1)).take d))).card : ℝ))) =
    mean P_Y1 (fun Y_rem1 =>
      let Y := overrideY U1 Y_bg1 Y_rem1
      ((F_sub (patchDFA D.val.1 (freshDomain D) Y) (w_pre1 ++ u_pre) t).card : ℝ)) *
      mean (unif (Ω := Fin n)) (fun y => tailExpect E d y u_suf) := by
  classical
  intro d em u_pre u_suf P_Y1 P_suf
  let dm := dEpoch n δ₀ em
  set μ_suf : ℝ := mean (unif (Ω := Fin n)) (fun y => tailExpect E d y u_suf)
  have hu_split : List.ofFn u_k = u_pre ++ (true :: u_suf) := by
    dsimp only [u_pre, u_suf]
    conv_lhs => rw [← List.take_append_drop (r - 1) (List.ofFn u_k)]
    congr 1
    have hr_lt : r - 1 < (List.ofFn u_k).length := by simp only [List.length_ofFn]; omega
    rw [List.drop_eq_getElem_cons hr_lt]
    have hidx : (List.ofFn u_k)[r - 1]'hr_lt = true := by
      rw [List.getElem_ofFn]; exact hu_r
    rw [hidx]
    congr 1
    rw [Nat.sub_add_cancel hr1]
  have hu_pre_len : u_pre.length = r - 1 := by simp only [u_pre, List.length_take, List.length_ofFn]; omega
  have hu_suf_len : u_suf.length = dm - r := by simp only [u_suf, List.length_drop, List.length_ofFn, dm, em]
  have hwt_len : (w_pre1 ++ u_pre).length = t := by
    rw [List.length_append, hw_pre1, hu_pre_len]; omega
  conv_rhs => rw [mul_comm, ← FinProb.expect_const_mul]
  let h₁ : Finset (Fin n) → Finset (Fin n) → ((freshDomain D) → Fin n) → ℝ := fun _ _ Y =>
    mean P_suf (fun st_suf =>
      let A := patchDFA D.val.1 (freshDomain D) Y
      let r_end := detRun A D.val.2.1 D.val.2.2.1 D.val.2.2.2 (w_pre1 ++ List.ofFn u_k)
      let w_full := w_pre1 ++ (List.ofFn u_k ++ (stepsRun D A (B_macro n - k - 1) st_suf r_end.1 r_end.2).2.2.1)
      (((F_sub A w_full t).filter (fun v => E (A true v) ((w_full.drop (t + 1)).take d))).card : ℝ))
  let h₂ : Finset (Fin n) → Finset (Fin n) → ((freshDomain D) → Fin n) → ℝ := fun _ _ Y =>
    μ_suf * ((F_sub (patchDFA D.val.1 (freshDomain D) Y) (w_pre1 ++ u_pre) t).card : ℝ)
  have hbase_eq : ∀ (S_t U_t : Finset (Fin n)) (Y_bg_t : (freshDomain D) → Fin n),
      D.val.2.2.2 ⊆ U_t →
      detRun (patchDFA D.val.1 (freshDomain D) Y_bg_t) D.val.2.1 D.val.2.2.1 D.val.2.2.2 (w_pre1 ++ u_pre) = (S_t, U_t) →
      mean (productLaw (fun _ : {v : (freshDomain D) // v.1 ∉ U_t} => unif (Ω := Fin n)))
        (fun Y_rem => h₁ S_t U_t (overrideY U_t Y_bg_t Y_rem)) =
      mean (productLaw (fun _ : {v : (freshDomain D) // v.1 ∉ U_t} => unif (Ω := Fin n)))
        (fun Y_rem => h₂ S_t U_t (overrideY U_t Y_bg_t Y_rem)) := by
    intro S_t U_t Y_bg_t hUt hdet_t
    set F_det := F_sub (patchDFA D.val.1 (freshDomain D) Y_bg_t) (w_pre1 ++ u_pre) t
    have hF_sub : F_det ⊆ freshRedSet D.val.2.1 S_t U_t := hsub_u S_t U_t Y_bg_t hUt hdet_t
    have hdet_ov : ∀ Y_rem : {v : (freshDomain D) // v.1 ∉ U_t} → Fin n,
        detRun (patchDFA D.val.1 (freshDomain D) (overrideY U_t Y_bg_t Y_rem)) D.val.2.1 D.val.2.2.1 D.val.2.2.2 (w_pre1 ++ u_pre) = (S_t, U_t) := by
      intro Y_rem
      rw [← hdet_t]
      exact detRun_congr_on_U_end
        (A₁ := patchDFA D.val.1 (freshDomain D) (overrideY U_t Y_bg_t Y_rem))
        (A₂ := patchDFA D.val.1 (freshDomain D) Y_bg_t)
        (funext fun _ => rfl)
        (fun v hv => by have hnotR : v ∉ (freshDomain D) := by simp [freshDomain, hv]
                        simp [patchDFA, hnotR])
        D.val.2.2.1 D.val.2.2.2 (w_pre1 ++ u_pre)
        (fun v hv => by
          rw [hdet_t] at hv; simp only [patchDFA, Bool.true_eq_false, ↓reduceIte]
          split_ifs with hvR <;> simp [overrideY, hv])
    have hF_const1 : ∀ (Y_rem : {v : (freshDomain D) // v.1 ∉ U_t} → Fin n) (w_tail : List Bool),
        F_sub (patchDFA D.val.1 (freshDomain D) (overrideY U_t Y_bg_t Y_rem))
          (w_pre1 ++ (List.ofFn u_k ++ w_tail)) t = F_det := by
      intro Y_rem w_tail
      have hreassoc : w_pre1 ++ (List.ofFn u_k ++ w_tail) = (w_pre1 ++ u_pre) ++ ((true :: u_suf) ++ w_tail) := by
        rw [hu_split]; simp [List.append_assoc]
      apply hadapt
      · rw [hreassoc, List.take_left' hwt_len, List.take_of_length_le (le_of_eq hwt_len)]
      · intro v hv
        have hvUt : v.1 ∈ U_t := by
          unfold detRevAt at hv
          rw [hreassoc, List.take_left' hwt_len, hdet_ov Y_rem] at hv
          exact hv
        simp [overrideY, hvUt]
    have hF_const2 : ∀ Y_rem : {v : (freshDomain D) // v.1 ∉ U_t} → Fin n,
        F_sub (patchDFA D.val.1 (freshDomain D) (overrideY U_t Y_bg_t Y_rem)) (w_pre1 ++ u_pre) t = F_det := by
      intro Y_rem
      apply hadapt
      · rfl
      · intro v hv
        have hvUt : v.1 ∈ U_t := by
          unfold detRevAt at hv
          rw [List.take_of_length_le (le_of_eq hwt_len), hdet_ov Y_rem] at hv
          exact hv
        simp [overrideY, hvUt]
    have hRHS : mean (productLaw (fun _ : {v : (freshDomain D) // v.1 ∉ U_t} => unif (Ω := Fin n)))
        (fun Y_rem => h₂ S_t U_t (overrideY U_t Y_bg_t Y_rem)) = μ_suf * (F_det.card : ℝ) := by
      have h2eq : ∀ Y_rem, h₂ S_t U_t (overrideY U_t Y_bg_t Y_rem) = μ_suf * (F_det.card : ℝ) := by
        intro Y_rem; dsimp only [h₂]; rw [hF_const2 Y_rem]
      simp_rw [h2eq]; exact FinProb.expect_const _ _
    rw [hRHS]
    set U_next : Finset (Fin n) := U_t ∪ S_t.filter (fun v => D.val.2.1 v = false)
    have hUt_sub : U_t ⊆ U_next := Finset.subset_union_left
    have hUnext_old : D.val.2.2.2 ⊆ U_next := Finset.Subset.trans hUt hUt_sub
    obtain ⟨eU, _, _, heU1, heU2, heUw⟩ :=
      pi_uniform_split_pred (α := {v : (freshDomain D) // v.1 ∉ U_t}) (n := n) (fun v => v.1.1 ∈ U_next)
    let P_Yt := productLaw (fun _ : {v : (freshDomain D) // v.1 ∉ U_t} => unif (Ω := Fin n))
    let P_d := productLaw (fun _ : {v : {v : (freshDomain D) // v.1 ∉ U_t} // v.1.1 ∈ U_next} =>
      unif (Ω := Fin n))
    let P_r := productLaw (fun _ : {v : {v : (freshDomain D) // v.1 ∉ U_t} // v.1.1 ∉ U_next} =>
      unif (Ω := Fin n))
    let eRest : {v : {v : (freshDomain D) // v.1 ∉ U_t} // v.1.1 ∉ U_next} ≃ {v : (freshDomain D) // v.1 ∉ U_next} :=
      { toFun := fun x => ⟨x.1.1, x.2⟩
        invFun := fun x => ⟨⟨x.1, fun h => x.2 (hUt_sub h)⟩, x.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    let eFun : ({v : {v : (freshDomain D) // v.1 ∉ U_t} // v.1.1 ∉ U_next} → Fin n) ≃
        ({v : (freshDomain D) // v.1 ∉ U_next} → Fin n) :=
      Equiv.arrowCongr eRest (Equiv.refl (Fin n))
    have hreidx_Y : ∀ F : ({v : (freshDomain D) // v.1 ∉ U_t} → Fin n) → ℝ,
        mean P_Yt F = mean P_d (fun yd => mean P_r (fun yr => F (eU.symm (yd, yr)))) := by
      intro F; unfold mean; dsimp only; simp_rw [Finset.mul_sum]; rw [← Finset.sum_product']
      refine Finset.sum_bij (fun f _ => eU f) (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => eU.injective h)
        (fun p _ => ⟨eU.symm p, Finset.mem_univ _, eU.apply_symm_apply p⟩) ?_
      intro f _; rw [heUw f, eU.symm_apply_apply, mul_assoc]
    have hv_props : ∀ v ∈ F_det, v ∈ (freshDomain D) ∧ v ∉ U_t ∧ v ∈ U_next := by
      intro v hv
      have hf := hF_sub hv
      simp only [freshRedSet, Finset.mem_filter] at hf
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf.2.1, fun hu => hf.2.2 (hUt hu)⟩,
        hf.2.2, Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hf.1, hf.2.1⟩)⟩
    change mean P_Yt _ = _
    rw [hreidx_Y]
    have hinner_d : ∀ yd, mean P_r (fun yr => h₁ S_t U_t (overrideY U_t Y_bg_t (eU.symm (yd, yr)))) =
        ∑ v ∈ F_det,
          if hv : v ∈ F_det then
            tailExpect E d (yd ⟨⟨⟨v, (hv_props v hv).1⟩, (hv_props v hv).2.1⟩, (hv_props v hv).2.2⟩) u_suf
          else 0 := by
      intro yd
      let Y_bg_next : (freshDomain D) → Fin n := fun v =>
        if hv : v.1 ∉ U_t then if hv' : v.1 ∈ U_next then yd ⟨⟨v, hv⟩, hv'⟩ else Y_bg_t v else Y_bg_t v
      have hY_eq : ∀ yr, overrideY U_t Y_bg_t (eU.symm (yd, yr)) = overrideY U_next Y_bg_next (eFun yr) := by
        intro yr; funext v
        by_cases hv : v.1 ∉ U_t
        · by_cases hv' : v.1 ∈ U_next
          · simp only [overrideY, hv, hv', ↓reduceDIte, not_true_eq_false, Y_bg_next]
            exact heU1 yd yr ⟨v, hv⟩ hv'
          · simp only [overrideY, hv, hv', ↓reduceDIte, not_false_eq_true, eFun, Equiv.arrowCongr,
              Equiv.coe_fn_mk, eRest]
            exact heU2 yd yr ⟨v, hv⟩ hv'
        · have hv' : v.1 ∈ U_next := hUt_sub (not_not.mp hv)
          simp [overrideY, hv, hv', Y_bg_next]
      have hSnext_eq : ∀ yr, S_t.image (patchDFA D.val.1 (freshDomain D) (overrideY U_t Y_bg_t (eU.symm (yd, yr))) true) =
          S_t.image (patchDFA D.val.1 (freshDomain D) Y_bg_next true) := by
        intro yr; apply Finset.image_congr; intro x hx
        rw [hY_eq yr]; simp only [patchDFA, Bool.true_eq_false, ↓reduceIte]
        split_ifs with hxR
        · have hxUn : x ∈ U_next :=
            Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, (Finset.mem_filter.mp hxR).2.1⟩)
          simp [overrideY, hxUn]
        · rfl
      have hrend_eq : ∀ yr,
          detRun (patchDFA D.val.1 (freshDomain D) (overrideY U_t Y_bg_t (eU.symm (yd, yr)))) D.val.2.1 D.val.2.2.1 D.val.2.2.2
            (w_pre1 ++ List.ofFn u_k) =
          detRun (patchDFA D.val.1 (freshDomain D) (overrideY U_next Y_bg_next (eFun yr))) D.val.2.1
            (S_t.image (patchDFA D.val.1 (freshDomain D) Y_bg_next true)) U_next u_suf := by
        intro yr
        rw [hu_split, ← List.append_assoc, detRun_append, hdet_ov (eU.symm (yd, yr))]
        simp only [detRun, ↓reduceIte]
        rw [hSnext_eq yr, hY_eq yr]
      have hdrop_eq : ∀ (w_tail : List Bool),
          (w_pre1 ++ (List.ofFn u_k ++ w_tail)).drop (t + 1) = u_suf ++ w_tail := by
        intro w_tail
        have hreassoc : w_pre1 ++ (List.ofFn u_k ++ w_tail) = (w_pre1 ++ u_pre) ++ (true :: (u_suf ++ w_tail)) := by
          rw [hu_split]; simp [List.append_assoc]
        rw [hreassoc, List.drop_append, List.drop_of_length_le (by omega), hwt_len, Nat.add_sub_cancel_left]
        simp
      have hAv_eq : ∀ yr v (hv : v ∈ F_det),
          patchDFA D.val.1 (freshDomain D) (overrideY U_t Y_bg_t (eU.symm (yd, yr))) true v =
          yd ⟨⟨⟨v, (hv_props v hv).1⟩, (hv_props v hv).2.1⟩, (hv_props v hv).2.2⟩ := by
        intro yr v hv
        simp only [patchDFA, Bool.true_eq_false, ↓reduceIte, (hv_props v hv).1, ↓reduceDIte,
          overrideY, (hv_props v hv).2.1]
        exact heU1 yd yr ⟨⟨v, (hv_props v hv).1⟩, (hv_props v hv).2.1⟩ (hv_props v hv).2.2
      have hcard_eq : Fintype.card {v : {v : (freshDomain D) // v.1 ∉ U_t} // v.1.1 ∉ U_next} =
          Fintype.card {v : (freshDomain D) // v.1 ∉ U_next} := Fintype.card_congr eRest
      have hPr_eq : ∀ F : ({v : (freshDomain D) // v.1 ∉ U_next} → Fin n) → ℝ,
          mean P_r (fun yr => F (eFun yr)) =
          mean (productLaw (fun _ : {v : (freshDomain D) // v.1 ∉ U_next} => unif (Ω := Fin n))) F := by
        intro F; unfold mean
        refine Finset.sum_bij (fun yr _ => eFun yr) (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => eFun.injective h)
          (fun y' _ => ⟨eFun.symm y', Finset.mem_univ _, eFun.apply_symm_apply y'⟩) ?_
        intro yr _; congr 1
        simp only [P_r, productLaw, unif, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin, hcard_eq]
      have h1_rew : ∀ yr, h₁ S_t U_t (overrideY U_t Y_bg_t (eU.symm (yd, yr))) =
          ∑ v ∈ F_det, mean P_suf (fun st_suf =>
            if hv : v ∈ F_det then
              let A := patchDFA D.val.1 (freshDomain D) (overrideY U_next Y_bg_next (eFun yr))
              let r := detRun A D.val.2.1 (S_t.image (patchDFA D.val.1 (freshDomain D) Y_bg_next true)) U_next u_suf
              if E (yd ⟨⟨⟨v, (hv_props v hv).1⟩, (hv_props v hv).2.1⟩, (hv_props v hv).2.2⟩)
                ((u_suf ++ (stepsRun D A (B_macro n - k - 1) st_suf r.1 r.2).2.2.1).take d)
              then (1 : ℝ) else 0
            else 0) := by
        intro yr
        dsimp only [h₁]
        rw [← FinProb.expect_sum]
        apply congrArg (mean P_suf); funext st_suf
        rw [hF_const1 (eU.symm (yd, yr)) _, hdrop_eq]
        simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
        apply Finset.sum_congr rfl; intro v hv
        simp only [hv, ↓reduceDIte]
        rw [hAv_eq yr v hv, hrend_eq yr, hY_eq yr]
      simp_rw [h1_rew]
      rw [FinProb.expect_sum]
      apply Finset.sum_congr rfl; intro v hv
      simp only [hv, ↓reduceDIte]
      rw [hPr_eq (fun y' => mean P_suf (fun st_suf =>
        let A := patchDFA D.val.1 (freshDomain D) (overrideY U_next Y_bg_next y')
        let r := detRun A D.val.2.1 (S_t.image (patchDFA D.val.1 (freshDomain D) Y_bg_next true)) U_next u_suf
        if E (yd ⟨⟨⟨v, (hv_props v hv).1⟩, (hv_props v hv).2.1⟩, (hv_props v hv).2.2⟩)
          ((u_suf ++ (stepsRun D A (B_macro n - k - 1) st_suf r.1 r.2).2.2.1).take d)
        then (1 : ℝ) else 0))]
      apply detRun_stepsRun_expect_append_take hadm D (B_macro n - k - 1) u_suf
        (S_t.image (patchDFA D.val.1 (freshDomain D) Y_bg_next true)) U_next Y_bg_next hUnext_old d
      · rw [hu_suf_len]
        have hLdef : batchLen n δ₀ (m.1 + 1) = L_macro n + B_macro n * (1 + dEpoch n δ₀ (m.1 + 1)) := rfl
        have hmul : B_macro n * (1 + dEpoch n δ₀ (m.1 + 1)) =
            k * (1 + dEpoch n δ₀ (m.1 + 1)) + (1 + dEpoch n δ₀ (m.1 + 1)) +
            (B_macro n - k - 1) * (1 + dEpoch n δ₀ (m.1 + 1)) := by
          have : B_macro n = k + 1 + (B_macro n - k - 1) := by omega
          conv_lhs => rw [this]
          ring
        dsimp only [dm, em] at *
        omega
    simp_rw [hinner_d]
    rw [FinProb.expect_sum]
    trans (∑ v ∈ F_det, μ_suf)
    · apply Finset.sum_congr rfl; intro v hv
      simp only [hv, ↓reduceDIte]
      let idx : {v : {v : (freshDomain D) // v.1 ∉ U_t} // v.1.1 ∈ U_next} :=
        ⟨⟨⟨v, (hv_props v hv).1⟩, (hv_props v hv).2.1⟩, (hv_props v hv).2.2⟩
      exact pi_uniform_expect_coord idx (fun y => tailExpect E d y u_suf)
    · rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hle1 := detRun_expect_le_inv D D.val.2.2.1 D.val.2.2.2 (w_pre1 ++ u_pre) h₁ h₂
    (fun S' U' Y' hU' hd => le_of_eq (hbase_eq S' U' Y' hU' hd))
    w_pre1 u_pre S1 U1 Y_bg1 rfl hU1 hdet1
  have hle2 := detRun_expect_le_inv D D.val.2.2.1 D.val.2.2.2 (w_pre1 ++ u_pre) h₂ h₁
    (fun S' U' Y' hU' hd => le_of_eq (hbase_eq S' U' Y' hU' hd).symm)
    w_pre1 u_pre S1 U1 Y_bg1 rfl hU1 hdet1
  have heq := le_antisymm hle1 hle2
  dsimp only [h₁, h₂] at heq
  convert heq using 1
lemma wordDist_sum_bit_tailExpect {n : ℕ} [NeZero n] (dm r d : ℕ) (hr1 : 1 ≤ r) (hr2 : r ≤ dm)
    (E : Fin n → List Bool → Prop) :
    open Classical in
    ∑ u : Fin dm → Bool,
      (if u ⟨r - 1, by omega⟩ = true then
        wordProbAlpha alphaTilt (List.ofFn u) *
          mean (unif (Ω := Fin n)) (fun y => tailExpect E d y ((List.ofFn u).drop r))
      else 0) =
    alphaTilt * mean (unif (Ω := Fin n)) (fun y =>
      mean (bits alphaTilt alphaTilt_nonneg alphaTilt_le_one d) (fun u =>
        if E y (List.ofFn u) then (1 : ℝ) else 0)) := by
  classical
  have ht_lt : r - 1 < dm := by omega
  obtain ⟨e, hew, hewt⟩ := wordDist_split_at (N := dm) (t := r - 1) ht_lt
  have hbit : ∀ u : Fin dm → Bool, u ⟨r - 1, ht_lt⟩ = (e u).2.1 := by
    intro u
    have h1 := hew u
    have hlen : (List.ofFn (e u).1).length = r - 1 := List.length_ofFn
    have hlt1 : r - 1 < (List.ofFn u).length := by simp only [List.length_ofFn]; exact ht_lt
    have hget : (List.ofFn u)[r - 1]'hlt1 =
        (List.ofFn (e u).1 ++ ((e u).2.1 :: List.ofFn (e u).2.2))[r - 1]'(by rw [← h1]; exact hlt1) := by
      simp only [h1]
    rw [List.getElem_ofFn] at hget
    rw [List.getElem_append_right (by omega)] at hget
    simp only [hlen, Nat.sub_self, List.getElem_cons_zero] at hget
    exact hget
  have hdrop : ∀ u : Fin dm → Bool, (List.ofFn u).drop r = List.ofFn (e u).2.2 := by
    intro u
    rw [hew u, List.drop_append]
    have hlen : (List.ofFn (e u).1).length = r - 1 := List.length_ofFn
    have h1 : (List.ofFn (e u).1).drop r = [] := List.drop_of_length_le (by omega)
    rw [h1, List.nil_append, hlen]
    have hrsub : r - (r - 1) = 1 := by omega
    rw [hrsub]; rfl
  simp_rw [wordProbAlpha_eq_wordDist_weight, hbit, hdrop, hewt]
  rw [← Equiv.sum_comp e.symm]
  simp_rw [e.apply_symm_apply]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [Bool.false_eq_true, ↓reduceIte, Finset.sum_const_zero, add_zero]
  have hbern : (coin alphaTilt alphaTilt_nonneg alphaTilt_le_one).val true = alphaTilt := by
    simp [coin]
  simp_rw [hbern]
  have hfac : ∑ u_pre : Fin (r - 1) → Bool, ∑ u_suf : Fin (dm - (r - 1) - 1) → Bool,
      (bits alphaTilt alphaTilt_nonneg alphaTilt_le_one (r - 1)).val u_pre *
        (alphaTilt * (bits alphaTilt alphaTilt_nonneg alphaTilt_le_one (dm - (r - 1) - 1)).val u_suf) *
        mean (unif (Ω := Fin n)) (fun y => tailExpect E d y (List.ofFn u_suf)) =
      (∑ u_pre : Fin (r - 1) → Bool,
        (bits alphaTilt alphaTilt_nonneg alphaTilt_le_one (r - 1)).val u_pre) *
      (alphaTilt * ∑ u_suf : Fin (dm - (r - 1) - 1) → Bool,
        (bits alphaTilt alphaTilt_nonneg alphaTilt_le_one (dm - (r - 1) - 1)).val u_suf *
          mean (unif (Ω := Fin n)) (fun y => tailExpect E d y (List.ofFn u_suf))) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro u_pre _
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro u_suf _
    ring
  rw [hfac, (bits alphaTilt alphaTilt_nonneg alphaTilt_le_one (r - 1)).sum_one, one_mul]
  congr 1
  unfold mean
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro y _
  have htail := wordDist_expect_tailExpect E d (dm - (r - 1) - 1) y
  unfold mean at htail
  trans (unif (Ω := Fin n)).val y *
      ∑ u_suf : Fin (dm - (r - 1) - 1) → Bool,
        (bits alphaTilt alphaTilt_nonneg alphaTilt_le_one (dm - (r - 1) - 1)).val u_suf *
          tailExpect E d y (List.ofFn u_suf)
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro u_suf _; ring
  · rw [htail, Finset.mul_sum]
end SzykulaAvgReset.Step2
namespace SzykulaAvgReset
open Finset BigOperators Step2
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
private def HitPred {n : ℕ} (A : (Bool → Fin n → Fin n)) (χ : Fin n → Bool) (dm rm : ℕ)
    (Y' : Fin rm → Fin n) : Prop :=
  mergePairCount A χ dm Y' = 1 ∧
  ∃ u : Fin dm → Bool, ∃ i j : Fin rm, i < j ∧
    ((Y' i < Y' j ∧ (Y' i, Y' j) ∈ minLexCell A χ u) ∨
     (Y' j < Y' i ∧ (Y' j, Y' i) ∈ minLexCell A χ u))
private def HitU {n : ℕ} (A : (Bool → Fin n → Fin n)) (χ : Fin n → Bool) (dm rm : ℕ)
    (u0 : Fin dm → Bool) (Y' : Fin rm → Fin n) : Prop :=
  mergePairCount A χ dm Y' = 1 ∧
  ∃ i j : Fin rm, i < j ∧
    ((Y' i < Y' j ∧ (Y' i, Y' j) ∈ minLexCell A χ u0) ∨
     (Y' j < Y' i ∧ (Y' j, Y' i) ∈ minLexCell A χ u0))
private lemma freshAt_adapt {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (t : ℕ) :
    ∀ (Y₁ Y₂ : (freshDomain D) → Fin n) (w₁ w₂ : List Bool),
      w₁.take t = w₂.take t →
      (∀ v : (freshDomain D),
        v.1 ∈ detRevAt (patchDFA D.val.1 (freshDomain D) Y₁) D.val.2.1 D.val.2.2.1 D.val.2.2.2 w₁ t → Y₁ v = Y₂ v) →
      freshAt (patchDFA D.val.1 (freshDomain D) Y₁) D.val.2.1 D.val.2.2.1 D.val.2.2.2 w₁ t =
      freshAt (patchDFA D.val.1 (freshDomain D) Y₂) D.val.2.1 D.val.2.2.1 D.val.2.2.2 w₂ t := by
  intro Y₁ Y₂ w₁ w₂ htake hagree
  unfold freshAt detStateAt detRevAt
  rw [← htake]
  have hdet : detRun (patchDFA D.val.1 (freshDomain D) Y₂) D.val.2.1 D.val.2.2.1 D.val.2.2.2 (w₁.take t) =
      detRun (patchDFA D.val.1 (freshDomain D) Y₁) D.val.2.1 D.val.2.2.1 D.val.2.2.2 (w₁.take t) := by
    apply detRun_congr_on_U_end
    · rfl
    · intro v hv
      have hnot : v ∉ (freshDomain D) := by simp [freshDomain, hv]
      simp [patchDFA, hnot]
    · intro v hv
      by_cases hR : v ∈ (freshDomain D)
      · simp only [patchDFA, Bool.true_eq_false, ↓reduceIte, hR, ↓reduceDIte]
        exact (hagree ⟨v, hR⟩ hv).symm
      · simp [patchDFA, hR]
  rw [hdet]
private lemma hitPred_choose_iff_hitU {n : ℕ} [NeZero n] {δ₀ : ℝ}
    (hadm : Phase2Admissible n δ₀) {m : Fin (M_epochs n)} (D : MacroGoodData n δ₀ m)
    (u0 : Fin (dEpoch n δ₀ (m.1 + 1)) → Bool) (Y' : Fin (rEpoch n δ₀ (m.1 + 1)) → Fin n) :
    (∃ h : HitPred D.val.1 D.val.2.1 (dEpoch n δ₀ (m.1 + 1)) (rEpoch n δ₀ (m.1 + 1)) Y',
      Classical.choose h.2 = u0) ↔
    HitU D.val.1 D.val.2.1 (dEpoch n δ₀ (m.1 + 1)) (rEpoch n δ₀ (m.1 + 1)) u0 Y' := by
  classical
  let dm := dEpoch n δ₀ (m.1 + 1)
  let rm := rEpoch n δ₀ (m.1 + 1)
  have hprops := prunedBlue_props_of_goodBlueEvent D.property.2.1
    (dEpoch_pos hadm m.isLt) (dEpoch_le_D_max hadm m.isLt)
  constructor
  · rintro ⟨h, hu⟩
    refine ⟨h.1, ?_⟩
    rw [← hu]
    exact Classical.choose_spec h.2
  · intro hu
    have hp : HitPred D.val.1 D.val.2.1 dm rm Y' := ⟨hu.1, u0, hu.2⟩
    refine ⟨hp, ?_⟩
    rcases Classical.choose_spec hp.2 with ⟨i1, j1, hij1, he1⟩
    rcases hu.2 with ⟨i2, j2, hij2, he2⟩
    have hmem1 : (i1, j1) ∈ Finset.univ.filter (fun p : Fin rm × Fin rm =>
        p.1 < p.2 ∧ Y' p.1 ≠ Y' p.2 ∧
        ((Y' p.1 < Y' p.2 ∧ (Y' p.1, Y' p.2) ∈ prunedBlueEdges D.val.1 D.val.2.1 dm) ∨
         (Y' p.2 < Y' p.1 ∧ (Y' p.2, Y' p.1) ∈ prunedBlueEdges D.val.1 D.val.2.1 dm))) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases he1 with ⟨hlt, hm⟩ | ⟨hlt, hm⟩
      · exact ⟨hij1, ne_of_lt hlt, Or.inl ⟨hlt, (Finset.mem_filter.mp hm).1⟩⟩
      · exact ⟨hij1, ne_of_gt hlt, Or.inr ⟨hlt, (Finset.mem_filter.mp hm).1⟩⟩
    have hmem2 : (i2, j2) ∈ Finset.univ.filter (fun p : Fin rm × Fin rm =>
        p.1 < p.2 ∧ Y' p.1 ≠ Y' p.2 ∧
        ((Y' p.1 < Y' p.2 ∧ (Y' p.1, Y' p.2) ∈ prunedBlueEdges D.val.1 D.val.2.1 dm) ∨
         (Y' p.2 < Y' p.1 ∧ (Y' p.2, Y' p.1) ∈ prunedBlueEdges D.val.1 D.val.2.1 dm))) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases he2 with ⟨hlt, hm⟩ | ⟨hlt, hm⟩
      · exact ⟨hij2, ne_of_lt hlt, Or.inl ⟨hlt, (Finset.mem_filter.mp hm).1⟩⟩
      · exact ⟨hij2, ne_of_gt hlt, Or.inr ⟨hlt, (Finset.mem_filter.mp hm).1⟩⟩
    have hcard_le1 : (Finset.univ.filter (fun p : Fin rm × Fin rm =>
        p.1 < p.2 ∧ Y' p.1 ≠ Y' p.2 ∧
        ((Y' p.1 < Y' p.2 ∧ (Y' p.1, Y' p.2) ∈ prunedBlueEdges D.val.1 D.val.2.1 dm) ∨
         (Y' p.2 < Y' p.1 ∧ (Y' p.2, Y' p.1) ∈ prunedBlueEdges D.val.1 D.val.2.1 dm)))).card ≤ 1 := by
      have h1 := hu.1
      unfold mergePairCount at h1
      exact le_of_eq (by convert h1)
    have heq_p : (i1, j1) = (i2, j2) :=
      Finset.card_le_one.mp hcard_le1 (i1, j1) hmem1 (i2, j2) hmem2
    have hi : i1 = i2 := congrArg Prod.fst heq_p
    have hj : j1 = j2 := congrArg Prod.snd heq_p
    subst hi; subst hj
    rcases he1 with ⟨hlt1, hm1⟩ | ⟨hlt1, hm1⟩ <;> rcases he2 with ⟨hlt2, hm2⟩ | ⟨hlt2, hm2⟩
    · exact (hprops.2.2.2.1 _ (Finset.mem_filter.mp hm1).1).choose_spec.2 _ hm1 |>.trans
        ((hprops.2.2.2.1 _ (Finset.mem_filter.mp hm1).1).choose_spec.2 _ hm2).symm
    · exact absurd hlt2 (not_lt_of_gt hlt1)
    · exact absurd hlt2 (not_lt_of_gt hlt1)
    · exact (hprops.2.2.2.1 _ (Finset.mem_filter.mp hm1).1).choose_spec.2 _ hm1 |>.trans
        ((hprops.2.2.2.1 _ (Finset.mem_filter.mp hm1).1).choose_spec.2 _ hm2).symm
private lemma hit_expect_le_M_ub_alpha_mu {n : ℕ} [NeZero n] {δ₀ : ℝ}
    (hadm : Phase2Admissible n δ₀) {m : Fin (M_epochs n)} (D : MacroGoodData n δ₀ m)
    (r d : ℕ) (hr1 : 1 ≤ r) (hr2 : r ≤ dEpoch n δ₀ (m.1 + 1))
    (E : Fin n → List Bool → Prop) :
    let em := m.1 + 1
    let dm := dEpoch n δ₀ em
    let rm := rEpoch n δ₀ em
    let μ_E : ℝ :=
      open Classical in
      mean (unif (Ω := Fin n)) (fun y =>
        mean (bits alphaTilt alphaTilt_nonneg alphaTilt_le_one d) (fun u =>
          if E y (List.ofFn u) then (1 : ℝ) else 0))
    open Classical in
    mean (productLaw (fun _ : Fin rm => unif (Ω := Fin n))) (fun Y' =>
      if hhit : HitPred D.val.1 D.val.2.1 dm rm Y' then
        if (Classical.choose hhit.2) ⟨r - 1, by dsimp only [dm, em]; omega⟩ = true then
          mean (unif (Ω := Fin n)) (fun y =>
            tailExpect E d y ((List.ofFn (Classical.choose hhit.2)).drop r))
        else 0
      else 0) ≤
    M_ub * (alphaTilt * μ_E) := by
  classical
  intro em dm rm μ_E
  have hr2' : r ≤ dm := hr2
  set P_rm := productLaw (fun _ : Fin rm => unif (Ω := Fin n))
  let g : (Fin dm → Bool) → ℝ := fun u =>
    if u ⟨r - 1, by omega⟩ = true then
      mean (unif (Ω := Fin n)) (fun y => tailExpect E d y ((List.ofFn u).drop r))
    else 0
  have hg_nn : ∀ u, 0 ≤ g u := by
    intro u; dsimp only [g]; split_ifs
    · exact expect_nonneg _ _ fun y => tailExpect_nonneg E d y _
    · exact le_rfl
  have hpoint : ∀ Y' : Fin rm → Fin n,
      (if hhit : HitPred D.val.1 D.val.2.1 dm rm Y' then g (Classical.choose hhit.2) else 0) =
      ∑ u : Fin dm → Bool, if HitU D.val.1 D.val.2.1 dm rm u Y' then g u else 0 := by
    intro Y'
    by_cases hhit : HitPred D.val.1 D.val.2.1 dm rm Y'
    · rw [dif_pos hhit]
      set u0 := Classical.choose hhit.2
      have huniq : ∀ u : Fin dm → Bool, HitU D.val.1 D.val.2.1 dm rm u Y' ↔ u = u0 := by
        intro u
        rw [← hitPred_choose_iff_hitU hadm D u Y']
        constructor
        · rintro ⟨h', hu'⟩; exact hu'.symm
        · intro hu'; exact ⟨hhit, hu'.symm⟩
      simp_rw [huniq]
      rw [Finset.sum_ite_eq' Finset.univ u0]
      simp
    · rw [dif_neg hhit]
      symm
      apply Finset.sum_eq_zero
      intro u _
      have hnu : ¬ HitU D.val.1 D.val.2.1 dm rm u Y' := by
        intro hu; exact hhit ⟨hu.1, u, hu.2⟩
      simp [hnu]
  change mean P_rm (fun Y' => if hhit : HitPred D.val.1 D.val.2.1 dm rm Y' then g (Classical.choose hhit.2) else 0) ≤ _
  simp_rw [hpoint]
  rw [FinProb.expect_sum]
  have hterm : ∀ u : Fin dm → Bool,
      mean P_rm (fun Y' => if HitU D.val.1 D.val.2.1 dm rm u Y' then g u else 0) =
      qMerge D.val.1 D.val.2.1 rm u * g u := by
    intro u
    have h1 : ∀ Y', (if HitU D.val.1 D.val.2.1 dm rm u Y' then g u else 0) =
        g u * (if HitU D.val.1 D.val.2.1 dm rm u Y' then (1 : ℝ) else 0) := by
      intro Y'; split_ifs <;> ring
    simp_rw [h1]
    rw [FinProb.expect_const_mul, mul_comm]
    congr 1
    unfold qMerge mass mean HitU P_rm
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_filter]
    apply Finset.sum_congr rfl; intro x _
    split_ifs <;> rfl
  simp_rw [hterm]
  have h61 := lemma6_1_merge_rate D.property.2.1 (dEpoch_pos hadm m.isLt) (dEpoch_le_D_max hadm m.isLt)
    (le_trans (by norm_num) (rEpoch_ge_100000 hadm m.isLt)) (dEpoch_beta_bounds hadm m.isLt)
  calc ∑ u : Fin dm → Bool, qMerge D.val.1 D.val.2.1 rm u * g u
      ≤ ∑ u : Fin dm → Bool, (M_ub * wordProbAlpha alphaTilt (List.ofFn u)) * g u := by
        apply Finset.sum_le_sum; intro u _
        exact mul_le_mul_of_nonneg_right (h61.1 u) (hg_nn u)
    _ = M_ub * ∑ u : Fin dm → Bool,
          (if u ⟨r - 1, by omega⟩ = true then
            wordProbAlpha alphaTilt (List.ofFn u) *
              mean (unif (Ω := Fin n)) (fun y => tailExpect E d y ((List.ofFn u).drop r))
          else 0) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro u _
        dsimp only [g]; split_ifs <;> ring
    _ = M_ub * (alphaTilt * μ_E) := by
        rw [wordDist_sum_bit_tailExpect dm r d hr1 hr2' E]
set_option maxHeartbeats 1300000 in
set_option maxRecDepth 4000 in
private lemma step_k_hit_bound {n : ℕ} [NeZero n] {δ₀ : ℝ}
    (hadm : Phase2Admissible n δ₀) {m : Fin (M_epochs n)} (D : MacroGoodData n δ₀ m)
    (k r t τ : ℕ) (hk : k < B_macro n) (hr1 : 1 ≤ r) (hr2 : r ≤ dEpoch n δ₀ (m.1 + 1))
    (ht_eq : t = L_macro n + k * (1 + dEpoch n δ₀ (m.1 + 1)) + r)
    (ht_lt : t < τ) (hτ_le : τ ≤ batchLen n δ₀ (m.1 + 1))
    (E : Fin n → List Bool → Prop)
    (S_k U_k : Finset (Fin n)) (w_pre : List Bool) (Y_bg : (freshDomain D) → Fin n)
    (hUk : D.val.2.2.2 ⊆ U_k)
    (hw_pre : w_pre.length = L_macro n + k * (1 + dEpoch n δ₀ (m.1 + 1)))
    (hdet_k : detRun (patchDFA D.val.1 (freshDomain D) Y_bg) D.val.2.1 D.val.2.2.1 D.val.2.2.2 w_pre = (S_k, U_k)) :
    let d := τ - (t + 1)
    let em := m.1 + 1
    let μ_E : ℝ :=
      open Classical in
      mean (unif (Ω := Fin n)) (fun y =>
        mean (bits alphaTilt alphaTilt_nonneg alphaTilt_le_one d) (fun u =>
          if E y (List.ofFn u) then (1 : ℝ) else 0))
    let P_Y := productLaw (fun _ : {v : (freshDomain D) // v.1 ∉ U_k} => unif (Ω := Fin n))
    let P_sa := stepAuxProb n δ₀ em
    let P_suf := productLaw (fun _ : Fin (B_macro n - k - 1) => stepAuxProb n δ₀ em)
    open Classical in
    mean P_Y (fun Y_rem => mean P_sa (fun sa_k => mean P_suf (fun st_suf =>
      let A := patchDFA D.val.1 (freshDomain D) (overrideY U_k Y_bg Y_rem)
      let r_k := localOneStep D A sa_k S_k U_k
      let r_suf := stepsRun D A (B_macro n - k - 1) st_suf r_k.1 r_k.2.1
      let w_full := w_pre ++ ((sa_k.1 :: List.ofFn r_k.2.2.1) ++ r_suf.2.2.1)
      if r_k.2.2.2.Nonempty ∧ w_full[t]? = some true then
        (((freshAt A D.val.2.1 D.val.2.2.1 D.val.2.2.2 w_full t).filter (fun v =>
          E (A true v) ((w_full.drop (t + 1)).take d))).card : ℝ)
      else 0))) ≤
      2 * alphaTilt ^ 2 * M_ub * sEpoch n δ₀ em * μ_E := by
  classical
  intro d em μ_E P_Y P_sa P_suf
  let dm := dEpoch n δ₀ em
  let rm := rEpoch n δ₀ em
  change r ≤ dm at hr2
  change t = L_macro n + k * (1 + dm) + r at ht_eq
  change w_pre.length = L_macro n + k * (1 + dm) at hw_pre
  set F := freshRedSet D.val.2.1 S_k U_k
  have hμ_nn : 0 ≤ μ_E :=
    expect_nonneg _ _ fun y => expect_nonneg _ _ fun u => by split_ifs <;> norm_num
  have hs_nn : 0 ≤ sEpoch n δ₀ em := by unfold sEpoch; have hδ := hadm.2.1; positivity
  have hM_nn : 0 ≤ M_ub := by unfold M_ub; norm_num
  have hα_nn : 0 ≤ alphaTilt := alphaTilt_nonneg
  have hRHS_nn : 0 ≤ 2 * alphaTilt ^ 2 * M_ub * sEpoch n δ₀ em * μ_E := by positivity
  by_cases hgood_cond : sEpoch n δ₀ em < (S_k.card : ℝ) ∧ rm ≤ F.card
  ·
    set U1 : Finset (Fin n) := U_k ∪ S_k.filter (fun v => D.val.2.1 v = false)
    have hU_sub : U_k ⊆ U1 := Finset.subset_union_left
    have hU1_old : D.val.2.2.2 ⊆ U1 := Finset.Subset.trans hUk hU_sub
    let F' : Fin rm → Fin n := firstKFinset F rm hgood_cond.2
    have hF'_inj : Function.Injective F' := firstKFinset_injective F rm hgood_cond.2
    have hF'_mem : ∀ i, F' i ∈ (freshDomain D) ∧ F' i ∉ U_k ∧ F' i ∈ U1 := by
      intro i
      have hmem := firstKFinset_mem F rm hgood_cond.2 i
      simp only [F, freshRedSet, Finset.mem_filter] at hmem
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem.2.1, fun hu => hmem.2.2 (hUk hu)⟩,
        hmem.2.2, Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hmem.1, hmem.2.1⟩)⟩
    obtain ⟨eU, _, _, heU1, heU2, heUw⟩ :=
      pi_uniform_split_pred (α := {v : (freshDomain D) // v.1 ∉ U_k}) (n := n) (fun v => v.1.1 ∈ U1)
    let P_d := productLaw (fun _ : {v : {v : (freshDomain D) // v.1 ∉ U_k} // v.1.1 ∈ U1} =>
      unif (Ω := Fin n))
    let P_r := productLaw (fun _ : {v : {v : (freshDomain D) // v.1 ∉ U_k} // v.1.1 ∉ U1} =>
      unif (Ω := Fin n))
    let eRest : {v : {v : (freshDomain D) // v.1 ∉ U_k} // v.1.1 ∉ U1} ≃ {v : (freshDomain D) // v.1 ∉ U1} :=
      { toFun := fun x => ⟨x.1.1, x.2⟩
        invFun := fun x => ⟨⟨x.1, fun h => x.2 (hU_sub h)⟩, x.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    let eFun : ({v : {v : (freshDomain D) // v.1 ∉ U_k} // v.1.1 ∉ U1} → Fin n) ≃
        ({v : (freshDomain D) // v.1 ∉ U1} → Fin n) :=
      Equiv.arrowCongr eRest (Equiv.refl (Fin n))
    let idxF' : Fin rm → {v : {v : (freshDomain D) // v.1 ∉ U_k} // v.1.1 ∈ U1} :=
      fun i => ⟨⟨⟨F' i, (hF'_mem i).1⟩, (hF'_mem i).2.1⟩, (hF'_mem i).2.2⟩
    have hidxF'_inj : Function.Injective idxF' := by
      intro i j hij
      exact hF'_inj (congrArg (fun x => x.1.1.1) hij)
    have hsplit_Y : ∀ f : ({v : (freshDomain D) // v.1 ∉ U_k} → Fin n) → ℝ,
        mean P_Y f = mean P_d (fun yd => mean P_r (fun yr => f (eU.symm (yd, yr)))) := by
      intro f
      unfold mean
      rw [← Equiv.sum_comp eU.symm]
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl; intro yd _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro yr _
      rw [heUw (eU.symm (yd, yr)), eU.apply_symm_apply]
      ring
    rw [hsplit_Y]
    have hinner_le : ∀ yd : {v : {v : (freshDomain D) // v.1 ∉ U_k} // v.1.1 ∈ U1} → Fin n,
        mean P_r (fun yr => mean P_sa (fun sa_k => mean P_suf (fun st_suf =>
          let A := patchDFA D.val.1 (freshDomain D) (overrideY U_k Y_bg (eU.symm (yd, yr)))
          let r_k := localOneStep D A sa_k S_k U_k
          let r_suf := stepsRun D A (B_macro n - k - 1) st_suf r_k.1 r_k.2.1
          let w_full := w_pre ++ ((sa_k.1 :: List.ofFn r_k.2.2.1) ++ r_suf.2.2.1)
          if r_k.2.2.2.Nonempty ∧ w_full[t]? = some true then
            (((freshAt A D.val.2.1 D.val.2.2.1 D.val.2.2.2 w_full t).filter (fun v =>
              E (A true v) ((w_full.drop (t + 1)).take d))).card : ℝ)
          else 0))) ≤
        alphaTilt * ((2 * sEpoch n δ₀ em) *
          (if hhit : HitPred D.val.1 D.val.2.1 dm rm (fun i => yd (idxF' i)) then
            if (Classical.choose hhit.2) ⟨r - 1, by omega⟩ = true then
              mean (unif (Ω := Fin n)) (fun y =>
                tailExpect E d y ((List.ofFn (Classical.choose hhit.2)).drop r))
            else 0
          else 0)) := by
      intro yd
      set Y' : Fin rm → Fin n := fun i => yd (idxF' i)
      let Y_bg1 : (freshDomain D) → Fin n := fun v =>
        if hv : v.1 ∉ U_k then if hv' : v.1 ∈ U1 then yd ⟨⟨v, hv⟩, hv'⟩ else Y_bg v else Y_bg v
      set w_pre1 : List Bool := w_pre ++ [true]
      set S1 : Finset (Fin n) := S_k.image (patchDFA D.val.1 (freshDomain D) Y_bg1 true)
      have hY_eq : ∀ yr, overrideY U_k Y_bg (eU.symm (yd, yr)) = overrideY U1 Y_bg1 (eFun yr) := by
        intro yr; funext v
        by_cases hv : v.1 ∉ U_k
        · by_cases hv1 : v.1 ∈ U1
          · simp only [overrideY, hv, ↓reduceDIte, hv1, Y_bg1, not_true_eq_false]
            exact heU1 yd yr ⟨v, hv⟩ hv1
          · simp only [overrideY, hv, hv1, eFun, Equiv.arrowCongr_apply, eRest]
            exact heU2 yd yr ⟨v, hv⟩ hv1
        · have hv1 : v.1 ∈ U1 := hU_sub (by push_neg at hv; exact hv)
          simp [overrideY, hv, hv1, Y_bg1]
      have hdet1 : detRun (patchDFA D.val.1 (freshDomain D) Y_bg1) D.val.2.1 D.val.2.2.1 D.val.2.2.2 w_pre1 = (S1, U1) := by
        have hpre_eq : detRun (patchDFA D.val.1 (freshDomain D) Y_bg1) D.val.2.1 D.val.2.2.1 D.val.2.2.2 w_pre = (S_k, U_k) := by
          rw [← hdet_k]
          apply detRun_congr_on_U_end
          · rfl
          · intro v hv
            have hnot : v ∉ (freshDomain D) := by simp [freshDomain, hv]
            simp [patchDFA, hnot]
          · intro v hv
            have hvUk : v ∈ U_k := by rw [hdet_k] at hv; exact hv
            by_cases hR : v ∈ (freshDomain D)
            · simp [patchDFA, hR, Y_bg1, hvUk]
            · simp [patchDFA, hR]
        rw [detRun_append, hpre_eq]
        rfl
      have hstep_sim : ∀ yr (sa_k : StepAux n δ₀ em),
          let Y_full := overrideY U_k Y_bg (eU.symm (yd, yr))
          let A := patchDFA D.val.1 (freshDomain D) Y_full
          let r_k := localOneStep D A sa_k S_k U_k
          (r_k.2.2.2.Nonempty ↔ sa_k.1 = true ∧ HitPred D.val.1 D.val.2.1 dm rm Y') ∧
          (∀ hhit : HitPred D.val.1 D.val.2.1 dm rm Y', sa_k.1 = true →
            r_k.2.2.1 = Classical.choose hhit.2 ∧
            (r_k.1, r_k.2.1) = detRun A D.val.2.1 D.val.2.2.1 D.val.2.2.2 (w_pre1 ++ List.ofFn (Classical.choose hhit.2))) := by
        intro yr sa_k
        set Y_full := overrideY U_k Y_bg (eU.symm (yd, yr))
        set A := patchDFA D.val.1 (freshDomain D) Y_full
        have hboA : blueObs A D.val.2.1 = blueObs D.val.1 D.val.2.1 := patchDFA_blueObs D Y_full
        have hbgA := blueGraph_congr_blueObs hboA
        have hYA : (fun i : Fin rm => A true (F' i)) = Y' := by
          funext i
          simp only [A, patchDFA, Bool.true_eq_false, ↓reduceIte, (hF'_mem i).1, ↓reduceDIte,
            Y_full, overrideY, (hF'_mem i).2.1]
          exact heU1 yd yr ⟨⟨F' i, (hF'_mem i).1⟩, (hF'_mem i).2.1⟩ (hF'_mem i).2.2
        have hYA_pt : ∀ i : Fin rm, A true (F' i) = Y' i := fun i => congrFun hYA i
        have hhit_iff_A : ∀ (hcard : rm ≤ F.card),
            (mergePairCount A D.val.2.1 dm (fun i => A true (firstKFinset F rm hcard i)) = 1 ∧
              ∃ u : Fin dm → Bool, ∃ i j : Fin rm, i < j ∧
                ((A true (firstKFinset F rm hcard i) < A true (firstKFinset F rm hcard j) ∧
                  (A true (firstKFinset F rm hcard i), A true (firstKFinset F rm hcard j)) ∈ minLexCell A D.val.2.1 u) ∨
                 (A true (firstKFinset F rm hcard j) < A true (firstKFinset F rm hcard i) ∧
                  (A true (firstKFinset F rm hcard j), A true (firstKFinset F rm hcard i)) ∈ minLexCell A D.val.2.1 u))) ↔
            HitPred D.val.1 D.val.2.1 dm rm Y' := by
          intro hcard
          have hF'_eq : firstKFinset F rm hcard = F' := rfl
          unfold HitPred
          rw [hF'_eq, hYA, hbgA.2.2.2.2.1]
          simp_rw [hYA_pt, hbgA.2.2.2.1]
        constructor
        · unfold localOneStep; dsimp only
          by_cases hc : sa_k.1 = true
          · have hgoodA : goodBlueEvent n (D_max n δ₀) A D.val.2.1 ∧
                sEpoch n δ₀ em < (S_k.card : ℝ) ∧ rm ≤ F.card ∧ sa_k.1 = true :=
              ⟨(hbgA.2.2.2.2.2 (D_max n δ₀)).mpr D.property.2.1, hgood_cond.1, hgood_cond.2, hc⟩
            rw [dif_pos hgoodA]
            by_cases hhit : HitPred D.val.1 D.val.2.1 dm rm Y'
            · rw [dif_pos ((hhit_iff_A hgoodA.2.2.1).mpr hhit)]
              simp [hc, hhit]
            · rw [dif_neg (mt (hhit_iff_A hgoodA.2.2.1).mp hhit)]
              simp [hc, hhit]
          · have hngoodA : ¬ (goodBlueEvent n (D_max n δ₀) A D.val.2.1 ∧
                sEpoch n δ₀ em < (S_k.card : ℝ) ∧ rm ≤ F.card ∧ sa_k.1 = true) :=
              fun h => hc h.2.2.2
            rw [dif_neg hngoodA]
            simp [hc]
        · intro hhit hc
          have hgoodA : goodBlueEvent n (D_max n δ₀) A D.val.2.1 ∧
              sEpoch n δ₀ em < (S_k.card : ℝ) ∧ rm ≤ F.card ∧ sa_k.1 = true :=
            ⟨(hbgA.2.2.2.2.2 (D_max n δ₀)).mpr D.property.2.1, hgood_cond.1, hgood_cond.2, hc⟩
          have hhitA := (hhit_iff_A hgoodA.2.2.1).mpr hhit
          have hu_eq : (localOneStep D A sa_k S_k U_k).2.2.1 = Classical.choose hhit.2 := by
            unfold localOneStep; dsimp only
            rw [dif_pos hgoodA, dif_pos hhitA]; dsimp only
            have hF'_eq : firstKFinset F rm hgoodA.2.2.1 = F' := rfl
            have hpred_eq :
                (fun u : Fin dm → Bool => ∃ i j : Fin rm, i < j ∧
                  ((A true (firstKFinset F rm hgoodA.2.2.1 i) < A true (firstKFinset F rm hgoodA.2.2.1 j) ∧
                    (A true (firstKFinset F rm hgoodA.2.2.1 i), A true (firstKFinset F rm hgoodA.2.2.1 j)) ∈ minLexCell A D.val.2.1 u) ∨
                   (A true (firstKFinset F rm hgoodA.2.2.1 j) < A true (firstKFinset F rm hgoodA.2.2.1 i) ∧
                    (A true (firstKFinset F rm hgoodA.2.2.1 j), A true (firstKFinset F rm hgoodA.2.2.1 i)) ∈ minLexCell A D.val.2.1 u))) =
                (fun u : Fin dm → Bool => ∃ i j : Fin rm, i < j ∧
                  ((Y' i < Y' j ∧ (Y' i, Y' j) ∈ minLexCell D.val.1 D.val.2.1 u) ∨
                   (Y' j < Y' i ∧ (Y' j, Y' i) ∈ minLexCell D.val.1 D.val.2.1 u))) := by
              funext u
              exact propext (by rw [hF'_eq]; simp_rw [hYA_pt, hbgA.2.2.2.1])
            have hcc : ∀ (P₁ P₂ : (Fin dm → Bool) → Prop) (hP : P₁ = P₂)
                (h₁ : ∃ u, P₁ u) (h₂ : ∃ u, P₂ u), Classical.choose h₁ = Classical.choose h₂ := by
              intro P₁ P₂ hP h₁ h₂; subst hP; rfl
            exact hcc _ _ hpred_eq hhitA.2 hhit.2
          refine ⟨hu_eq, ?_⟩
          have hspec1 := (localOneStep_winners_spec D A sa_k S_k U_k hUk).1
          rw [hspec1, hc, hu_eq]
          have hpre_A : detRun A D.val.2.1 D.val.2.2.1 D.val.2.2.2 w_pre = (S_k, U_k) := by
            rw [← hdet_k]
            apply detRun_congr_on_U_end
            · rfl
            · intro v hv
              have hnot : v ∉ (freshDomain D) := by simp [freshDomain, hv]
              simp [A, patchDFA, hnot]
            · intro v hv
              have hvUk : v ∈ U_k := by rw [hdet_k] at hv; exact hv
              by_cases hR : v ∈ (freshDomain D)
              · simp [A, patchDFA, hR, Y_full, overrideY, hvUk]
              · simp [A, patchDFA, hR]
          rw [show w_pre1 ++ List.ofFn (Classical.choose hhit.2) =
              w_pre ++ (true :: List.ofFn (Classical.choose hhit.2)) by simp [w_pre1],
            detRun_append, hpre_A]
      by_cases hhit : HitPred D.val.1 D.val.2.1 dm rm Y'
      · rw [dif_pos hhit]
        set u_k := Classical.choose hhit.2
        by_cases hu_r : u_k ⟨r - 1, by omega⟩ = true
        · rw [if_pos hu_r]
          have hpeel_sa : ∀ yr,
              mean P_sa (fun sa_k => mean P_suf (fun st_suf =>
                let A := patchDFA D.val.1 (freshDomain D) (overrideY U_k Y_bg (eU.symm (yd, yr)))
                let r_k := localOneStep D A sa_k S_k U_k
                let r_suf := stepsRun D A (B_macro n - k - 1) st_suf r_k.1 r_k.2.1
                let w_full := w_pre ++ ((sa_k.1 :: List.ofFn r_k.2.2.1) ++ r_suf.2.2.1)
                if r_k.2.2.2.Nonempty ∧ w_full[t]? = some true then
                  (((freshAt A D.val.2.1 D.val.2.2.1 D.val.2.2.2 w_full t).filter (fun v =>
                    E (A true v) ((w_full.drop (t + 1)).take d))).card : ℝ)
                else 0)) =
              alphaTilt * mean P_suf (fun st_suf =>
                let Y := overrideY U1 Y_bg1 (eFun yr)
                let A := patchDFA D.val.1 (freshDomain D) Y
                let r_end := detRun A D.val.2.1 D.val.2.2.1 D.val.2.2.2 (w_pre1 ++ List.ofFn u_k)
                let w_full := w_pre1 ++ (List.ofFn u_k ++ (stepsRun D A (B_macro n - k - 1) st_suf r_end.1 r_end.2).2.2.1)
                (((freshAt A D.val.2.1 D.val.2.2.1 D.val.2.2.2 w_full t).filter (fun v =>
                  E (A true v) ((w_full.drop (t + 1)).take d))).card : ℝ)) := by
            intro yr
            set c_val : ℝ := mean P_suf (fun st_suf =>
              let Y := overrideY U1 Y_bg1 (eFun yr)
              let A := patchDFA D.val.1 (freshDomain D) Y
              let r_end := detRun A D.val.2.1 D.val.2.2.1 D.val.2.2.2 (w_pre1 ++ List.ofFn u_k)
              let w_full := w_pre1 ++ (List.ofFn u_k ++ (stepsRun D A (B_macro n - k - 1) st_suf r_end.1 r_end.2).2.2.1)
              (((freshAt A D.val.2.1 D.val.2.2.1 D.val.2.2.2 w_full t).filter (fun v =>
                E (A true v) ((w_full.drop (t + 1)).take d))).card : ℝ))
            have hsa_eq : ∀ sa_k : StepAux n δ₀ em,
                mean P_suf (fun st_suf =>
                  let A := patchDFA D.val.1 (freshDomain D) (overrideY U_k Y_bg (eU.symm (yd, yr)))
                  let r_k := localOneStep D A sa_k S_k U_k
                  let r_suf := stepsRun D A (B_macro n - k - 1) st_suf r_k.1 r_k.2.1
                  let w_full := w_pre ++ ((sa_k.1 :: List.ofFn r_k.2.2.1) ++ r_suf.2.2.1)
                  if r_k.2.2.2.Nonempty ∧ w_full[t]? = some true then
                    (((freshAt A D.val.2.1 D.val.2.2.1 D.val.2.2.2 w_full t).filter (fun v =>
                      E (A true v) ((w_full.drop (t + 1)).take d))).card : ℝ)
                  else 0) =
                if sa_k.1 = true then c_val else 0 := by
              intro sa_k
              obtain ⟨hne_iff, hhit_eq⟩ := hstep_sim yr sa_k
              by_cases hc : sa_k.1 = true
              · rw [if_pos hc]
                obtain ⟨hu_eq, hdet_eq⟩ := hhit_eq hhit hc
                have hne : (localOneStep D (patchDFA D.val.1 (freshDomain D) (overrideY U_k Y_bg (eU.symm (yd, yr)))) sa_k S_k U_k).2.2.2.Nonempty :=
                  hne_iff.mpr ⟨hc, hhit⟩
                dsimp only [c_val]
                congr 1; funext st_suf
                have hA_eq : patchDFA D.val.1 (freshDomain D) (overrideY U_k Y_bg (eU.symm (yd, yr))) =
                    patchDFA D.val.1 (freshDomain D) (overrideY U1 Y_bg1 (eFun yr)) := by
                  rw [hY_eq yr]
                have hrk1 : (localOneStep D (patchDFA D.val.1 (freshDomain D) (overrideY U_k Y_bg (eU.symm (yd, yr)))) sa_k S_k U_k).1 =
                    (detRun (patchDFA D.val.1 (freshDomain D) (overrideY U1 Y_bg1 (eFun yr))) D.val.2.1 D.val.2.2.1 D.val.2.2.2 (w_pre1 ++ List.ofFn u_k)).1 := by
                  rw [← hA_eq]; exact congrArg Prod.fst hdet_eq
                have hrk2 : (localOneStep D (patchDFA D.val.1 (freshDomain D) (overrideY U_k Y_bg (eU.symm (yd, yr)))) sa_k S_k U_k).2.1 =
                    (detRun (patchDFA D.val.1 (freshDomain D) (overrideY U1 Y_bg1 (eFun yr))) D.val.2.1 D.val.2.2.1 D.val.2.2.2 (w_pre1 ++ List.ofFn u_k)).2 := by
                  rw [← hA_eq]; exact congrArg Prod.snd hdet_eq
                have hw_eq : w_pre ++ ((sa_k.1 :: List.ofFn (localOneStep D (patchDFA D.val.1 (freshDomain D) (overrideY U_k Y_bg (eU.symm (yd, yr)))) sa_k S_k U_k).2.2.1) ++
                    (stepsRun D (patchDFA D.val.1 (freshDomain D) (overrideY U_k Y_bg (eU.symm (yd, yr)))) (B_macro n - k - 1) st_suf
                      (localOneStep D (patchDFA D.val.1 (freshDomain D) (overrideY U_k Y_bg (eU.symm (yd, yr)))) sa_k S_k U_k).1
                      (localOneStep D (patchDFA D.val.1 (freshDomain D) (overrideY U_k Y_bg (eU.symm (yd, yr)))) sa_k S_k U_k).2.1).2.2.1) =
                    w_pre1 ++ (List.ofFn u_k ++ (stepsRun D (patchDFA D.val.1 (freshDomain D) (overrideY U1 Y_bg1 (eFun yr))) (B_macro n - k - 1) st_suf
                      (detRun (patchDFA D.val.1 (freshDomain D) (overrideY U1 Y_bg1 (eFun yr))) D.val.2.1 D.val.2.2.1 D.val.2.2.2 (w_pre1 ++ List.ofFn u_k)).1
                      (detRun (patchDFA D.val.1 (freshDomain D) (overrideY U1 Y_bg1 (eFun yr))) D.val.2.1 D.val.2.2.1 D.val.2.2.2 (w_pre1 ++ List.ofFn u_k)).2).2.2.1) := by
                  rw [hc, hu_eq, hrk1, hrk2, hA_eq]
                  simp [w_pre1, List.append_assoc, u_k]
                have hwt : (w_pre1 ++ (List.ofFn u_k ++ (stepsRun D (patchDFA D.val.1 (freshDomain D) (overrideY U1 Y_bg1 (eFun yr))) (B_macro n - k - 1) st_suf
                      (detRun (patchDFA D.val.1 (freshDomain D) (overrideY U1 Y_bg1 (eFun yr))) D.val.2.1 D.val.2.2.1 D.val.2.2.2 (w_pre1 ++ List.ofFn u_k)).1
                      (detRun (patchDFA D.val.1 (freshDomain D) (overrideY U1 Y_bg1 (eFun yr))) D.val.2.1 D.val.2.2.1 D.val.2.2.2 (w_pre1 ++ List.ofFn u_k)).2).2.2.1))[t]? = some true := by
                  have hlen1 : w_pre1.length = L_macro n + k * (1 + dm) + 1 := by simp [w_pre1, hw_pre]
                  rw [List.getElem?_append_right (by omega), List.getElem?_append_left (by simp only [List.length_ofFn]; omega)]
                  have hlt : t - w_pre1.length < (List.ofFn u_k).length := by simp only [List.length_ofFn]; omega
                  rw [List.getElem?_eq_getElem hlt, List.getElem_ofFn]
                  have hidx : (⟨t - w_pre1.length, by omega⟩ : Fin dm) = ⟨r - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
                  rw [hidx, hu_r]
                rw [hw_eq, if_pos ⟨hne, hwt⟩, hA_eq]
              · rw [if_neg hc]
                have hnne : ¬ (localOneStep D (patchDFA D.val.1 (freshDomain D) (overrideY U_k Y_bg (eU.symm (yd, yr)))) sa_k S_k U_k).2.2.2.Nonempty :=
                  fun h => hc (hne_iff.mp h).1
                have h0 : ∀ st_suf, (if (localOneStep D (patchDFA D.val.1 (freshDomain D) (overrideY U_k Y_bg (eU.symm (yd, yr)))) sa_k S_k U_k).2.2.2.Nonempty ∧
                    (w_pre ++ ((sa_k.1 :: List.ofFn (localOneStep D (patchDFA D.val.1 (freshDomain D) (overrideY U_k Y_bg (eU.symm (yd, yr)))) sa_k S_k U_k).2.2.1) ++
                      (stepsRun D (patchDFA D.val.1 (freshDomain D) (overrideY U_k Y_bg (eU.symm (yd, yr)))) (B_macro n - k - 1) st_suf
                        (localOneStep D (patchDFA D.val.1 (freshDomain D) (overrideY U_k Y_bg (eU.symm (yd, yr)))) sa_k S_k U_k).1
                        (localOneStep D (patchDFA D.val.1 (freshDomain D) (overrideY U_k Y_bg (eU.symm (yd, yr)))) sa_k S_k U_k).2.1).2.2.1))[t]? = some true then
                    (((freshAt (patchDFA D.val.1 (freshDomain D) (overrideY U_k Y_bg (eU.symm (yd, yr)))) D.val.2.1 D.val.2.2.1 D.val.2.2.2
                      (w_pre ++ ((sa_k.1 :: List.ofFn (localOneStep D (patchDFA D.val.1 (freshDomain D) (overrideY U_k Y_bg (eU.symm (yd, yr)))) sa_k S_k U_k).2.2.1) ++
                        (stepsRun D (patchDFA D.val.1 (freshDomain D) (overrideY U_k Y_bg (eU.symm (yd, yr)))) (B_macro n - k - 1) st_suf
                          (localOneStep D (patchDFA D.val.1 (freshDomain D) (overrideY U_k Y_bg (eU.symm (yd, yr)))) sa_k S_k U_k).1
                          (localOneStep D (patchDFA D.val.1 (freshDomain D) (overrideY U_k Y_bg (eU.symm (yd, yr)))) sa_k S_k U_k).2.1).2.2.1)) t).filter
                      (fun v => E (patchDFA D.val.1 (freshDomain D) (overrideY U_k Y_bg (eU.symm (yd, yr))) true v)
                        (((w_pre ++ ((sa_k.1 :: List.ofFn (localOneStep D (patchDFA D.val.1 (freshDomain D) (overrideY U_k Y_bg (eU.symm (yd, yr)))) sa_k S_k U_k).2.2.1) ++
                          (stepsRun D (patchDFA D.val.1 (freshDomain D) (overrideY U_k Y_bg (eU.symm (yd, yr)))) (B_macro n - k - 1) st_suf
                            (localOneStep D (patchDFA D.val.1 (freshDomain D) (overrideY U_k Y_bg (eU.symm (yd, yr)))) sa_k S_k U_k).1
                            (localOneStep D (patchDFA D.val.1 (freshDomain D) (overrideY U_k Y_bg (eU.symm (yd, yr)))) sa_k S_k U_k).2.1).2.2.1)).drop (t + 1)).take d))).card : ℝ)
                  else 0) = 0 := fun _ => by simp [hnne]
                simp_rw [h0]; exact FinProb.expect_const _ 0
            simp_rw [hsa_eq]
            let P_us := independent (bits alphaTilt alphaTilt_nonneg alphaTilt_le_one dm)
              (@unif (Fin (missSamplerDenom n dm rm)) _ ⟨⟨0, missSamplerDenom_pos n dm rm⟩⟩)
            change mean (independent (coin alphaTilt alphaTilt_nonneg alphaTilt_le_one) P_us)
              (fun sa_k => if sa_k.1 = true then c_val else 0) = alphaTilt * c_val
            unfold mean independent
            rw [Fintype.sum_prod_type]
            simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, mul_zero,
              Finset.sum_const_zero, add_zero]
            simp only [coin, ↓reduceIte, mul_assoc, ← Finset.mul_sum]
            rw [← Finset.sum_mul, FinProb.sum_one, one_mul]
          simp_rw [hpeel_sa]
          rw [FinProb.expect_const_mul]
          apply mul_le_mul_of_nonneg_left _ hα_nn
          set P_Y1 := productLaw (fun _ : {v : (freshDomain D) // v.1 ∉ U1} => unif (Ω := Fin n))
          have hchange_r : ∀ g : ({v : (freshDomain D) // v.1 ∉ U1} → Fin n) → ℝ,
              mean P_r (fun yr => g (eFun yr)) = mean P_Y1 g := by
            intro g
            unfold mean
            refine Finset.sum_bij (fun yr _ => eFun yr) (fun _ _ => Finset.mem_univ _)
              (fun _ _ _ _ h => eFun.injective h)
              (fun y1 _ => ⟨eFun.symm y1, Finset.mem_univ _, eFun.apply_symm_apply y1⟩) ?_
            intro yr _
            congr 1
            have hcard : Fintype.card {v : {v : (freshDomain D) // v.1 ∉ U_k} // v.1.1 ∉ U1} =
                Fintype.card {v : (freshDomain D) // v.1 ∉ U1} := Fintype.card_congr eRest
            simp [P_r, P_Y1, productLaw, unif, hcard]
          rw [hchange_r (fun Y_rem1 => mean P_suf (fun st_suf =>
            let Y := overrideY U1 Y_bg1 Y_rem1
            let A := patchDFA D.val.1 (freshDomain D) Y
            let r_end := detRun A D.val.2.1 D.val.2.2.1 D.val.2.2.2 (w_pre1 ++ List.ofFn u_k)
            let w_full := w_pre1 ++ (List.ofFn u_k ++ (stepsRun D A (B_macro n - k - 1) st_suf r_end.1 r_end.2).2.2.1)
            (((freshAt A D.val.2.1 D.val.2.2.1 D.val.2.2.2 w_full t).filter (fun v =>
              E (A true v) ((w_full.drop (t + 1)).take d))).card : ℝ)))]
          have hw_pre1 : w_pre1.length = L_macro n + k * (1 + dm) + 1 := by simp [w_pre1, hw_pre]
          have hsub_u : ∀ (S_t U_t : Finset (Fin n)) (Y_bg_t : (freshDomain D) → Fin n),
              D.val.2.2.2 ⊆ U_t →
              detRun (patchDFA D.val.1 (freshDomain D) Y_bg_t) D.val.2.1 D.val.2.2.1 D.val.2.2.2 (w_pre1 ++ (List.ofFn u_k).take (r - 1)) = (S_t, U_t) →
              freshAt (patchDFA D.val.1 (freshDomain D) Y_bg_t) D.val.2.1 D.val.2.2.1 D.val.2.2.2 (w_pre1 ++ (List.ofFn u_k).take (r - 1)) t ⊆
                freshRedSet D.val.2.1 S_t U_t := by
            intro S_t U_t Y_bg_t _ hdet_t
            have hlen : (w_pre1 ++ (List.ofFn u_k).take (r - 1)).length = t := by
              rw [List.length_append, hw_pre1, List.length_take, List.length_ofFn]; omega
            unfold freshAt detStateAt detRevAt
            rw [List.take_of_length_le (le_of_eq hlen), hdet_t]
          have hposC := posC_fixed_u_eval hadm D k r t τ hk hr1 hr2 ht_eq ht_lt hτ_le
            (fun A w t => freshAt A D.val.2.1 D.val.2.2.1 D.val.2.2.2 w t) (freshAt_adapt D t)
            E S1 U1 w_pre1 Y_bg1 hU1_old hw_pre1 hdet1 u_k hu_r hsub_u
          refine hposC.le.trans ?_
          apply mul_le_mul_of_nonneg_right
          · calc mean P_Y1 (fun Y_rem1 =>
                  ((freshAt (patchDFA D.val.1 (freshDomain D) (overrideY U1 Y_bg1 Y_rem1)) D.val.2.1 D.val.2.2.1 D.val.2.2.2
                    (w_pre1 ++ (List.ofFn u_k).take (r - 1)) t).card : ℝ))
                ≤ mean P_Y1 (fun _ => (2 * sEpoch n δ₀ em)) := by
                  apply FinProb.expect_mono
                  intro Y_rem1
                  have hcard_le : (freshAt (patchDFA D.val.1 (freshDomain D) (overrideY U1 Y_bg1 Y_rem1))
                      D.val.2.1 D.val.2.2.1 D.val.2.2.2 (w_pre1 ++ (List.ofFn u_k).take (r - 1)) t).card ≤ D.val.2.2.1.card := by
                    calc (freshAt _ D.val.2.1 D.val.2.2.1 D.val.2.2.2 _ t).card
                        ≤ (detStateAt _ D.val.2.1 D.val.2.2.1 D.val.2.2.2 _ t).card := Finset.card_le_card (Finset.filter_subset _ _)
                      _ ≤ D.val.2.2.1.card := detRun_S_card_le _ _ _ _ _
                  exact le_trans (Nat.cast_le.mpr hcard_le) D.property.2.2.2.2.2.2.2.2.1
              _ = 2 * sEpoch n δ₀ em := FinProb.expect_const _ _
          · exact expect_nonneg _ _ fun y => tailExpect_nonneg E d y _
        · rw [if_neg hu_r]
          have h0 : ∀ yr, mean P_sa (fun sa_k => mean P_suf (fun st_suf =>
              let A := patchDFA D.val.1 (freshDomain D) (overrideY U_k Y_bg (eU.symm (yd, yr)))
              let r_k := localOneStep D A sa_k S_k U_k
              let r_suf := stepsRun D A (B_macro n - k - 1) st_suf r_k.1 r_k.2.1
              let w_full := w_pre ++ ((sa_k.1 :: List.ofFn r_k.2.2.1) ++ r_suf.2.2.1)
              if r_k.2.2.2.Nonempty ∧ w_full[t]? = some true then
                (((freshAt A D.val.2.1 D.val.2.2.1 D.val.2.2.2 w_full t).filter (fun v =>
                  E (A true v) ((w_full.drop (t + 1)).take d))).card : ℝ)
              else 0)) = 0 := by
            intro yr
            have h0sa : ∀ sa_k, mean P_suf (fun st_suf =>
                let A := patchDFA D.val.1 (freshDomain D) (overrideY U_k Y_bg (eU.symm (yd, yr)))
                let r_k := localOneStep D A sa_k S_k U_k
                let r_suf := stepsRun D A (B_macro n - k - 1) st_suf r_k.1 r_k.2.1
                let w_full := w_pre ++ ((sa_k.1 :: List.ofFn r_k.2.2.1) ++ r_suf.2.2.1)
                if r_k.2.2.2.Nonempty ∧ w_full[t]? = some true then
                  (((freshAt A D.val.2.1 D.val.2.2.1 D.val.2.2.2 w_full t).filter (fun v =>
                    E (A true v) ((w_full.drop (t + 1)).take d))).card : ℝ)
                else 0) = 0 := by
              intro sa_k
              obtain ⟨hne_iff, hhit_eq⟩ := hstep_sim yr sa_k
              have h0st : ∀ st_suf,
                  let A := patchDFA D.val.1 (freshDomain D) (overrideY U_k Y_bg (eU.symm (yd, yr)))
                  let r_k := localOneStep D A sa_k S_k U_k
                  let r_suf := stepsRun D A (B_macro n - k - 1) st_suf r_k.1 r_k.2.1
                  let w_full := w_pre ++ ((sa_k.1 :: List.ofFn r_k.2.2.1) ++ r_suf.2.2.1)
                  (if r_k.2.2.2.Nonempty ∧ w_full[t]? = some true then
                    (((freshAt A D.val.2.1 D.val.2.2.1 D.val.2.2.2 w_full t).filter (fun v =>
                      E (A true v) ((w_full.drop (t + 1)).take d))).card : ℝ)
                  else 0) = 0 := by
                intro st_suf
                by_cases hc : sa_k.1 = true
                · obtain ⟨hu_eq, _⟩ := hhit_eq hhit hc
                  have hu_eq' : (localOneStep D (patchDFA D.val.1 (freshDomain D) (overrideY U_k Y_bg (eU.symm (yd, yr)))) sa_k S_k U_k).2.2.1 = u_k := hu_eq
                  have hwt_ne : (w_pre ++ ((sa_k.1 :: List.ofFn (localOneStep D (patchDFA D.val.1 (freshDomain D) (overrideY U_k Y_bg (eU.symm (yd, yr)))) sa_k S_k U_k).2.2.1) ++
                      (stepsRun D (patchDFA D.val.1 (freshDomain D) (overrideY U_k Y_bg (eU.symm (yd, yr)))) (B_macro n - k - 1) st_suf
                        (localOneStep D (patchDFA D.val.1 (freshDomain D) (overrideY U_k Y_bg (eU.symm (yd, yr)))) sa_k S_k U_k).1
                        (localOneStep D (patchDFA D.val.1 (freshDomain D) (overrideY U_k Y_bg (eU.symm (yd, yr)))) sa_k S_k U_k).2.1).2.2.1))[t]? ≠ some true := by
                    rw [hu_eq']
                    set suf_w := (stepsRun D (patchDFA D.val.1 (freshDomain D) (overrideY U_k Y_bg (eU.symm (yd, yr)))) (B_macro n - k - 1) st_suf
                        (localOneStep D (patchDFA D.val.1 (freshDomain D) (overrideY U_k Y_bg (eU.symm (yd, yr)))) sa_k S_k U_k).1
                        (localOneStep D (patchDFA D.val.1 (freshDomain D) (overrideY U_k Y_bg (eU.symm (yd, yr)))) sa_k S_k U_k).2.1).2.2.1
                    rw [show w_pre ++ ((sa_k.1 :: List.ofFn u_k) ++ suf_w) =
                        (w_pre ++ [sa_k.1]) ++ (List.ofFn u_k ++ suf_w) by simp [List.append_assoc]]
                    have hlen1 : (w_pre ++ [sa_k.1]).length = L_macro n + k * (1 + dm) + 1 := by simp [hw_pre]
                    rw [List.getElem?_append_right (by omega), List.getElem?_append_left (by simp only [List.length_ofFn]; omega)]
                    have hlt : t - (w_pre ++ [sa_k.1]).length < (List.ofFn u_k).length := by simp only [List.length_ofFn]; omega
                    rw [List.getElem?_eq_getElem hlt, List.getElem_ofFn]
                    have hidx : (⟨t - (w_pre ++ [sa_k.1]).length, by omega⟩ : Fin dm) = ⟨r - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
                    rw [hidx]; intro h; exact hu_r (Option.some.inj h)
                  exact if_neg (fun h => hwt_ne h.2)
                · have hnne : ¬ (localOneStep D (patchDFA D.val.1 (freshDomain D) (overrideY U_k Y_bg (eU.symm (yd, yr)))) sa_k S_k U_k).2.2.2.Nonempty :=
                    fun h => hc (hne_iff.mp h).1
                  simp [hnne]
              simp_rw [h0st]; exact FinProb.expect_const _ 0
            simp_rw [h0sa]; exact FinProb.expect_const _ 0
          simp_rw [h0]; rw [FinProb.expect_const]; simp
      · rw [dif_neg hhit]
        have h0 : ∀ yr, mean P_sa (fun sa_k => mean P_suf (fun st_suf =>
            let A := patchDFA D.val.1 (freshDomain D) (overrideY U_k Y_bg (eU.symm (yd, yr)))
            let r_k := localOneStep D A sa_k S_k U_k
            let r_suf := stepsRun D A (B_macro n - k - 1) st_suf r_k.1 r_k.2.1
            let w_full := w_pre ++ ((sa_k.1 :: List.ofFn r_k.2.2.1) ++ r_suf.2.2.1)
            if r_k.2.2.2.Nonempty ∧ w_full[t]? = some true then
              (((freshAt A D.val.2.1 D.val.2.2.1 D.val.2.2.2 w_full t).filter (fun v =>
                E (A true v) ((w_full.drop (t + 1)).take d))).card : ℝ)
            else 0)) = 0 := by
          intro yr
          have h0sa : ∀ sa_k, mean P_suf (fun st_suf =>
              let A := patchDFA D.val.1 (freshDomain D) (overrideY U_k Y_bg (eU.symm (yd, yr)))
              let r_k := localOneStep D A sa_k S_k U_k
              let r_suf := stepsRun D A (B_macro n - k - 1) st_suf r_k.1 r_k.2.1
              let w_full := w_pre ++ ((sa_k.1 :: List.ofFn r_k.2.2.1) ++ r_suf.2.2.1)
              if r_k.2.2.2.Nonempty ∧ w_full[t]? = some true then
                (((freshAt A D.val.2.1 D.val.2.2.1 D.val.2.2.2 w_full t).filter (fun v =>
                  E (A true v) ((w_full.drop (t + 1)).take d))).card : ℝ)
              else 0) = 0 := by
            intro sa_k
            have hnne : ¬ (localOneStep D (patchDFA D.val.1 (freshDomain D) (overrideY U_k Y_bg (eU.symm (yd, yr)))) sa_k S_k U_k).2.2.2.Nonempty :=
              fun h => hhit ((hstep_sim yr sa_k).1.mp h).2
            have h0st : ∀ st_suf, (if (localOneStep D (patchDFA D.val.1 (freshDomain D) (overrideY U_k Y_bg (eU.symm (yd, yr)))) sa_k S_k U_k).2.2.2.Nonempty ∧
                (w_pre ++ ((sa_k.1 :: List.ofFn (localOneStep D (patchDFA D.val.1 (freshDomain D) (overrideY U_k Y_bg (eU.symm (yd, yr)))) sa_k S_k U_k).2.2.1) ++
                  (stepsRun D (patchDFA D.val.1 (freshDomain D) (overrideY U_k Y_bg (eU.symm (yd, yr)))) (B_macro n - k - 1) st_suf
                    (localOneStep D (patchDFA D.val.1 (freshDomain D) (overrideY U_k Y_bg (eU.symm (yd, yr)))) sa_k S_k U_k).1
                    (localOneStep D (patchDFA D.val.1 (freshDomain D) (overrideY U_k Y_bg (eU.symm (yd, yr)))) sa_k S_k U_k).2.1).2.2.1))[t]? = some true then
                (((freshAt (patchDFA D.val.1 (freshDomain D) (overrideY U_k Y_bg (eU.symm (yd, yr)))) D.val.2.1 D.val.2.2.1 D.val.2.2.2
                  (w_pre ++ ((sa_k.1 :: List.ofFn (localOneStep D (patchDFA D.val.1 (freshDomain D) (overrideY U_k Y_bg (eU.symm (yd, yr)))) sa_k S_k U_k).2.2.1) ++
                    (stepsRun D (patchDFA D.val.1 (freshDomain D) (overrideY U_k Y_bg (eU.symm (yd, yr)))) (B_macro n - k - 1) st_suf
                      (localOneStep D (patchDFA D.val.1 (freshDomain D) (overrideY U_k Y_bg (eU.symm (yd, yr)))) sa_k S_k U_k).1
                      (localOneStep D (patchDFA D.val.1 (freshDomain D) (overrideY U_k Y_bg (eU.symm (yd, yr)))) sa_k S_k U_k).2.1).2.2.1)) t).filter
                  (fun v => E (patchDFA D.val.1 (freshDomain D) (overrideY U_k Y_bg (eU.symm (yd, yr))) true v)
                    (((w_pre ++ ((sa_k.1 :: List.ofFn (localOneStep D (patchDFA D.val.1 (freshDomain D) (overrideY U_k Y_bg (eU.symm (yd, yr)))) sa_k S_k U_k).2.2.1) ++
                      (stepsRun D (patchDFA D.val.1 (freshDomain D) (overrideY U_k Y_bg (eU.symm (yd, yr)))) (B_macro n - k - 1) st_suf
                        (localOneStep D (patchDFA D.val.1 (freshDomain D) (overrideY U_k Y_bg (eU.symm (yd, yr)))) sa_k S_k U_k).1
                        (localOneStep D (patchDFA D.val.1 (freshDomain D) (overrideY U_k Y_bg (eU.symm (yd, yr)))) sa_k S_k U_k).2.1).2.2.1)).drop (t + 1)).take d))).card : ℝ)
              else 0) = 0 := fun _ => by simp [hnne]
            simp_rw [h0st]; exact FinProb.expect_const _ 0
          simp_rw [h0sa]; exact FinProb.expect_const _ 0
        simp_rw [h0]; rw [FinProb.expect_const]; simp
    calc mean P_d (fun yd => mean P_r (fun yr => mean P_sa (fun sa_k => mean P_suf (fun st_suf =>
            let A := patchDFA D.val.1 (freshDomain D) (overrideY U_k Y_bg (eU.symm (yd, yr)))
            let r_k := localOneStep D A sa_k S_k U_k
            let r_suf := stepsRun D A (B_macro n - k - 1) st_suf r_k.1 r_k.2.1
            let w_full := w_pre ++ ((sa_k.1 :: List.ofFn r_k.2.2.1) ++ r_suf.2.2.1)
            if r_k.2.2.2.Nonempty ∧ w_full[t]? = some true then
              (((freshAt A D.val.2.1 D.val.2.2.1 D.val.2.2.2 w_full t).filter (fun v =>
                E (A true v) ((w_full.drop (t + 1)).take d))).card : ℝ)
            else 0))))
        ≤ mean P_d (fun yd => alphaTilt * ((2 * sEpoch n δ₀ em) *
            (if hhit : HitPred D.val.1 D.val.2.1 dm rm (fun i => yd (idxF' i)) then
              if (Classical.choose hhit.2) ⟨r - 1, by omega⟩ = true then
                mean (unif (Ω := Fin n)) (fun y =>
                  tailExpect E d y ((List.ofFn (Classical.choose hhit.2)).drop r))
              else 0
            else 0))) := FinProb.expect_mono _ hinner_le
      _ = alphaTilt * ((2 * sEpoch n δ₀ em) *
            mean P_d (fun yd =>
              if hhit : HitPred D.val.1 D.val.2.1 dm rm (fun i => yd (idxF' i)) then
                if (Classical.choose hhit.2) ⟨r - 1, by omega⟩ = true then
                  mean (unif (Ω := Fin n)) (fun y =>
                    tailExpect E d y ((List.ofFn (Classical.choose hhit.2)).drop r))
                else 0
              else 0)) := by
          rw [FinProb.expect_const_mul, FinProb.expect_const_mul]
      _ = alphaTilt * ((2 * sEpoch n δ₀ em) *
            mean (productLaw (fun _ : Fin rm => unif (Ω := Fin n))) (fun Y' =>
              if hhit : HitPred D.val.1 D.val.2.1 dm rm Y' then
                if (Classical.choose hhit.2) ⟨r - 1, by omega⟩ = true then
                  mean (unif (Ω := Fin n)) (fun y =>
                    tailExpect E d y ((List.ofFn (Classical.choose hhit.2)).drop r))
                else 0
              else 0)) := by
          congr 2
          exact pi_uniform_expect_injective_marginal idxF' hidxF'_inj (fun Y' =>
            if hhit : HitPred D.val.1 D.val.2.1 dm rm Y' then
              if (Classical.choose hhit.2) ⟨r - 1, by omega⟩ = true then
                mean (unif (Ω := Fin n)) (fun y =>
                  tailExpect E d y ((List.ofFn (Classical.choose hhit.2)).drop r))
              else 0
            else 0)
      _ ≤ alphaTilt * ((2 * sEpoch n δ₀ em) * (M_ub * (alphaTilt * μ_E))) := by
          apply mul_le_mul_of_nonneg_left _ hα_nn
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact hit_expect_le_M_ub_alpha_mu hadm D r d hr1 hr2 E
      _ = 2 * alphaTilt ^ 2 * M_ub * sEpoch n δ₀ em * μ_E := by ring
  ·
    have h0 : ∀ Y_rem sa_k st_suf,
        let A := patchDFA D.val.1 (freshDomain D) (overrideY U_k Y_bg Y_rem)
        let r_k := localOneStep D A sa_k S_k U_k
        let r_suf := stepsRun D A (B_macro n - k - 1) st_suf r_k.1 r_k.2.1
        let w_full := w_pre ++ ((sa_k.1 :: List.ofFn r_k.2.2.1) ++ r_suf.2.2.1)
        (if r_k.2.2.2.Nonempty ∧ w_full[t]? = some true then
          (((freshAt A D.val.2.1 D.val.2.2.1 D.val.2.2.2 w_full t).filter (fun v =>
            E (A true v) ((w_full.drop (t + 1)).take d))).card : ℝ)
        else 0) = 0 := by
      intro Y_rem sa_k st_suf
      have hnne : ¬ (localOneStep D (patchDFA D.val.1 (freshDomain D) (overrideY U_k Y_bg Y_rem)) sa_k S_k U_k).2.2.2.Nonempty := by
        unfold localOneStep; dsimp only
        have hng : ¬ (goodBlueEvent n (D_max n δ₀) (patchDFA D.val.1 (freshDomain D) (overrideY U_k Y_bg Y_rem)) D.val.2.1 ∧
            sEpoch n δ₀ em < (S_k.card : ℝ) ∧ rm ≤ F.card ∧ sa_k.1 = true) :=
          fun h => hgood_cond ⟨h.2.1, h.2.2.1⟩
        rw [dif_neg hng]; simp
      simp [hnne]
    simp_rw [h0]
    simp only [FinProb.expect_const]
    exact hRHS_nn
private lemma birth_hit_lhs_eq {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (t d k r : ℕ)
    (hpad : ¬ t < L_macro n)
    (hk_def : k = (t - L_macro n) / (1 + dEpoch n δ₀ (m.1 + 1)))
    (hr_def : r = (t - L_macro n) % (1 + dEpoch n δ₀ (m.1 + 1)))
    (hk : k < B_macro n) (hr0 : r ≠ 0)
    (E : Fin n → List Bool → Prop)
    (z : ((freshDomain D) → Fin n) × MacroBlockAux n δ₀ (m.1 + 1))
    (w_pad : List Bool) (hw_pad : w_pad = List.ofFn z.2.1) :
    let eSt := (stepAux_split_at (n := n) (δ₀ := δ₀) (em := m.1 + 1) hk).choose
    let A := patchDFA D.val.1 (freshDomain D) z.1
    let r_pad := detRun A D.val.2.1 D.val.2.2.1 D.val.2.2.2 w_pad
    let p := eSt z.2.2
    let r_pre := stepsRun D A k p.1 r_pad.1 r_pad.2
    let r_k := localOneStep D A p.2.1 r_pre.1 r_pre.2.1
    let r_suf := stepsRun D A (B_macro n - k - 1) p.2.2 r_k.1 r_k.2.1
    let w_full := (w_pad ++ r_pre.2.2.1) ++ ((p.2.1.1 :: List.ofFn r_k.2.2.1) ++ r_suf.2.2.1)
    open Classical in
    (if isHitStepAt D z.1 z.2 t ∧ (localWord D z.1 z.2)[t]? = some true then
      (((freshAt A D.val.2.1 D.val.2.2.1 D.val.2.2.2 (localWord D z.1 z.2) t).filter (fun v =>
        E (A true v) (((localWord D z.1 z.2).drop (t + 1)).take d))).card : ℝ)
    else 0) =
    if r_k.2.2.2.Nonempty ∧ w_full[t]? = some true then
      (((freshAt A D.val.2.1 D.val.2.2.1 D.val.2.2.2 w_full t).filter (fun v =>
        E (A true v) ((w_full.drop (t + 1)).take d))).card : ℝ)
    else 0 := by
  classical
  intro eSt A r_pad p r_pre r_k r_suf w_full
  have heSt := (stepAux_split_at (n := n) (δ₀ := δ₀) (em := m.1 + 1) hk).choose_spec
  have hp1 : p.1 = fun i : Fin k => z.2.2 ⟨i.1, Nat.lt_trans i.isLt hk⟩ :=
    funext fun i => heSt.1 z.2.2 i
  have hp21 : p.2.1 = z.2.2 ⟨k, hk⟩ := heSt.2.1 z.2.2
  have hp22 : p.2.2 = fun j : Fin (B_macro n - k - 1) => z.2.2 ⟨k + 1 + j.1, by omega⟩ :=
    funext fun j => heSt.2.2.1 z.2.2 j
  have hsplit := (stepsRun_split_at_k D A k hk z.2.2 r_pad.1 r_pad.2).1
  have hw_full_eq : localWord D z.1 z.2 = w_full := by
    unfold localWord localWordAndWinners
    dsimp only
    rw [← hw_pad]
    change w_pad ++ (stepsRun D A (B_macro n) z.2.2 r_pad.1 r_pad.2).2.2.1 = w_full
    rw [hsplit]
    simp only [w_full, r_pre, r_k, r_suf, hp1, hp21, hp22, List.append_assoc]
  have hhit_iff : isHitStepAt D z.1 z.2 t ↔ r_k.2.2.2.Nonempty := by
    unfold isHitStepAt; dsimp only
    rw [ite_eq_right_iff.mpr (fun h => absurd h hpad)]
    rw [← hk_def, ← hr_def]
    simp only [hk, ↓reduceDIte, hr0, ne_eq, not_false_eq_true, true_and]
    have hchk_le : L_macro n + k * (1 + dEpoch n δ₀ (m.1 + 1)) ≤ batchLen n δ₀ (m.1 + 1) := by
      have hLdef : batchLen n δ₀ (m.1 + 1) = L_macro n + B_macro n * (1 + dEpoch n δ₀ (m.1 + 1)) := rfl
      have hmul : k * (1 + dEpoch n δ₀ (m.1 + 1)) ≤ B_macro n * (1 + dEpoch n δ₀ (m.1 + 1)) :=
        Nat.mul_le_mul_right _ (le_of_lt hk)
      omega
    have hloc := localRun_eq_detRun_localWord D z.1 z.2 (L_macro n + k * (1 + dEpoch n δ₀ (m.1 + 1))) hchk_le
    have hUpad : D.val.2.2.2 ⊆ r_pad.2 := detRun_U_subset A D.val.2.1 D.val.2.2.1 D.val.2.2.2 w_pad
    have hspec_pre := stepsRun_spec D A k p.1 r_pad.1 r_pad.2 hUpad
    have hpre_len : (w_pad ++ r_pre.2.2.1).length = L_macro n + k * (1 + dEpoch n δ₀ (m.1 + 1)) := by
      rw [List.length_append, hw_pad, List.length_ofFn, hspec_pre.1]
    have htake : (localWord D z.1 z.2).take (L_macro n + k * (1 + dEpoch n δ₀ (m.1 + 1))) =
        w_pad ++ r_pre.2.2.1 := by
      rw [hw_full_eq]; dsimp only [w_full]; rw [← hpre_len, List.take_left]
    have hdet_pre : detRun A D.val.2.1 D.val.2.2.1 D.val.2.2.2 (w_pad ++ r_pre.2.2.1) = (r_pre.1, r_pre.2.1) := by
      rw [detRun_append]; exact hspec_pre.2.1.symm
    have hS_eq : (localRun D z.1 z.2 (L_macro n + k * (1 + dEpoch n δ₀ (m.1 + 1)))).1 = r_pre.1 := by
      rw [hloc.1, htake, hdet_pre]
    have hU_eq : (localRun D z.1 z.2 (L_macro n + k * (1 + dEpoch n δ₀ (m.1 + 1)))).2.1 = r_pre.2.1 := by
      rw [hloc.2, htake, hdet_pre]
    rw [hS_eq, hU_eq, ← hp21]
  refine ite_congr (propext (and_congr hhit_iff (by rw [hw_full_eq])))
    (fun _ => by rw [hw_full_eq]) (fun _ => rfl)
theorem birth_subprob_domination_hit {n : ℕ} [NeZero n] {δ₀ : ℝ}
    (hadm : Phase2Admissible n δ₀) {m : Fin (M_epochs n)} (D : MacroGoodData n δ₀ m)
    (t τ : ℕ) (ht_lt : t < τ) (hτ_le : τ ≤ batchLen n δ₀ (m.1 + 1))
    (E : Fin n → List Bool → Prop) :
    let d := τ - (t + 1)
    let μ_E : ℝ :=
      open Classical in
      mean (unif (Ω := Fin n)) (fun y =>
        mean (bits alphaTilt alphaTilt_nonneg alphaTilt_le_one d) (fun u =>
          if E y (List.ofFn u) then (1 : ℝ) else 0))
    open Classical in
    mean (localProb D) (fun z =>
      if isHitStepAt D z.1 z.2 t ∧ (localWord D z.1 z.2)[t]? = some true then
        (((freshAt (patchDFA D.val.1 (freshDomain D) z.1) D.val.2.1 D.val.2.2.1 D.val.2.2.2
            (localWord D z.1 z.2) t).filter (fun v =>
          E (patchDFA D.val.1 (freshDomain D) z.1 true v)
            (((localWord D z.1 z.2).drop (t + 1)).take d))).card : ℝ)
      else 0) ≤
      2 * alphaTilt ^ 2 * M_ub * sEpoch n δ₀ (m.1 + 1) * μ_E := by
  classical
  intro d μ_E
  set em := m.1 + 1
  set dm := dEpoch n δ₀ em
  have hμ_nn : 0 ≤ μ_E :=
    expect_nonneg _ _ fun y => expect_nonneg _ _ fun u => by split_ifs <;> norm_num
  have hs_nn : 0 ≤ sEpoch n δ₀ em := by unfold sEpoch; have hδ := hadm.2.1; positivity
  have hRHS_nn : 0 ≤ 2 * alphaTilt ^ 2 * M_ub * sEpoch n δ₀ em * μ_E := by
    have hM_nn : 0 ≤ M_ub := by unfold M_ub; norm_num
    have hα_nn : 0 ≤ alphaTilt := alphaTilt_nonneg
    positivity
  by_cases hpad : t < L_macro n
  · have hzero : ∀ z : ((freshDomain D) → Fin n) × MacroBlockAux n δ₀ em,
        (if isHitStepAt D z.1 z.2 t ∧ (localWord D z.1 z.2)[t]? = some true then
          (((freshAt (patchDFA D.val.1 (freshDomain D) z.1) D.val.2.1 D.val.2.2.1 D.val.2.2.2
              (localWord D z.1 z.2) t).filter (fun v =>
            E (patchDFA D.val.1 (freshDomain D) z.1 true v)
              (((localWord D z.1 z.2).drop (t + 1)).take d))).card : ℝ)
        else 0) = 0 := by intro z; simp [isHitStepAt, hpad]
    simp_rw [hzero]; rw [FinProb.expect_const]; exact hRHS_nn
  · have ht_ge : L_macro n ≤ t := Nat.le_of_not_lt hpad
    set off := t - L_macro n
    set k := off / (1 + dm)
    set r := off % (1 + dm)
    have hk : k < B_macro n := by
      have hoff_lt : off < B_macro n * (1 + dm) := by
        have hLdef : batchLen n δ₀ em = L_macro n + B_macro n * (1 + dm) := rfl
        omega
      exact Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hoff_lt)
    by_cases hr0 : r = 0
    · have hzero : ∀ z : ((freshDomain D) → Fin n) × MacroBlockAux n δ₀ em,
          (if isHitStepAt D z.1 z.2 t ∧ (localWord D z.1 z.2)[t]? = some true then
            (((freshAt (patchDFA D.val.1 (freshDomain D) z.1) D.val.2.1 D.val.2.2.1 D.val.2.2.2
                (localWord D z.1 z.2) t).filter (fun v =>
              E (patchDFA D.val.1 (freshDomain D) z.1 true v)
                (((localWord D z.1 z.2).drop (t + 1)).take d))).card : ℝ)
          else 0) = 0 := by
        intro z
        have hnh : ¬ isHitStepAt D z.1 z.2 t := by
          unfold isHitStepAt; dsimp only; rw [if_neg hpad]
          by_cases hk' : k < B_macro n
          · rw [dif_pos hk']; rintro ⟨hrne, _⟩; exact hrne hr0
          · rw [dif_neg hk']; exact not_false
        simp [hnh]
      simp_rw [hzero]; rw [FinProb.expect_const]; exact hRHS_nn
    · have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
      have hr2 : r ≤ dm := by have hlt := Nat.mod_lt off (by omega : 0 < 1 + dm); omega
      have ht_eq : t = L_macro n + k * (1 + dm) + r := by
        have hdiv := Nat.div_add_mod off (1 + dm)
        have hcomm : (1 + dm) * k = k * (1 + dm) := Nat.mul_comm _ _
        change (1 + dm) * k + r = off at hdiv; rw [hcomm] at hdiv; omega
      let eSt := (stepAux_split_at (n := n) (δ₀ := δ₀) (em := em) hk).choose
      have heSt := (stepAux_split_at (n := n) (δ₀ := δ₀) (em := em) hk).choose_spec
      let C_rhs : ℝ := 2 * alphaTilt ^ 2 * M_ub * sEpoch n δ₀ em * μ_E
      let H₁ : Finset (Fin n) → Finset (Fin n) → List Bool → ((freshDomain D) → Fin n) →
          StepAux n δ₀ em → (Fin (B_macro n - k - 1) → StepAux n δ₀ em) → ℝ :=
        fun S_k U_k w_pre Y sa_k st_suf =>
          let A := patchDFA D.val.1 (freshDomain D) Y
          let r_k := localOneStep D A sa_k S_k U_k
          let r_suf := stepsRun D A (B_macro n - k - 1) st_suf r_k.1 r_k.2.1
          let w_full := w_pre ++ ((sa_k.1 :: List.ofFn r_k.2.2.1) ++ r_suf.2.2.1)
          if r_k.2.2.2.Nonempty ∧ w_full[t]? = some true then
            (((freshAt A D.val.2.1 D.val.2.2.1 D.val.2.2.2 w_full t).filter (fun v =>
              E (A true v) ((w_full.drop (t + 1)).take d))).card : ℝ)
          else 0
      let H₂ : Finset (Fin n) → Finset (Fin n) → List Bool → ((freshDomain D) → Fin n) →
          StepAux n δ₀ em → (Fin (B_macro n - k - 1) → StepAux n δ₀ em) → ℝ :=
        fun _ _ _ _ _ _ => C_rhs
      have hLHS_eq : mean (localProb D) (fun z =>
          if isHitStepAt D z.1 z.2 t ∧ (localWord D z.1 z.2)[t]? = some true then
            (((freshAt (patchDFA D.val.1 (freshDomain D) z.1) D.val.2.1 D.val.2.2.1 D.val.2.2.2
                (localWord D z.1 z.2) t).filter (fun v =>
              E (patchDFA D.val.1 (freshDomain D) z.1 true v)
                (((localWord D z.1 z.2).drop (t + 1)).take d))).card : ℝ)
          else 0) =
          mean (localProb D) (fun z =>
            let A := patchDFA D.val.1 (freshDomain D) z.1
            let r_pad := detRun A D.val.2.1 D.val.2.2.1 D.val.2.2.2 (List.ofFn z.2.1)
            let p := eSt z.2.2
            let r_pre := stepsRun D A k p.1 r_pad.1 r_pad.2
            H₁ r_pre.1 r_pre.2.1 (List.ofFn z.2.1 ++ r_pre.2.2.1) z.1 p.2.1 p.2.2) := by
        congr 1; funext z
        obtain ⟨w_pad, hw_pad⟩ : ∃ w : List Bool, w = List.ofFn z.2.1 := ⟨_, rfl⟩
        have h := birth_hit_lhs_eq D t d k r hpad rfl rfl hk hr0 E z w_pad hw_pad
        simpa only [hw_pad] using h
      rw [hLHS_eq]
      have hRHS_eq : C_rhs = mean (localProb D) (fun z =>
          let A := patchDFA D.val.1 (freshDomain D) z.1
          let r_pad := detRun A D.val.2.1 D.val.2.2.1 D.val.2.2.2 (List.ofFn z.2.1)
          let p := eSt z.2.2
          let r_pre := stepsRun D A k p.1 r_pad.1 r_pad.2
          H₂ r_pre.1 r_pre.2.1 (List.ofFn z.2.1 ++ r_pre.2.2.1) z.1 p.2.1 p.2.2) := by
        dsimp only [H₂]; exact (FinProb.expect_const _ _).symm
      change _ ≤ C_rhs
      rw [hRHS_eq]
      refine localProb_peel_to_step_k D k hk H₁ H₂ ?_
      intro S_k U_k w_pre Y_bg hUk hw_pre hdet_k
      have hRHS_loc : mean (productLaw (fun _ : {v : (freshDomain D) // v.1 ∉ U_k} => unif (Ω := Fin n)))
          (fun Y_rem => mean (stepAuxProb n δ₀ em) (fun sa_k =>
            mean (productLaw (fun _ : Fin (B_macro n - k - 1) => stepAuxProb n δ₀ em)) (fun st_suf =>
              H₂ S_k U_k w_pre (overrideY U_k Y_bg Y_rem) sa_k st_suf))) = C_rhs := by
        dsimp only [H₂]; simp [FinProb.expect_const]
      rw [hRHS_loc]
      exact step_k_hit_bound hadm D k r t τ hk hr1 hr2 ht_eq ht_lt hτ_le E S_k U_k w_pre Y_bg hUk hw_pre hdet_k
end SzykulaAvgReset
namespace SzykulaAvgReset
open Finset BigOperators Step2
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
private lemma one_le_Lambda2 : (1 : ℝ) ≤ Lambda2 := by
  norm_num [Lambda2, M_ub]
private lemma inv_add_Mub_le_Lambda2 : 1 / (1 - M_ub) + M_ub ≤ Lambda2 := by
  norm_num [Lambda2, M_ub]
private lemma Lambda2_mul_one_sub_Mub : Lambda2 * (1 - M_ub) = 1 / (1 - M_ub) := by
  norm_num [Lambda2, M_ub]
private lemma Lambda2_nonneg : (0 : ℝ) ≤ Lambda2 := by
  norm_num [Lambda2, M_ub]
private lemma muE_nonneg {n : ℕ} [NeZero n] (d : ℕ) (E : Fin n → List Bool → Prop) :
    open Classical in
    0 ≤ mean (unif (Ω := Fin n)) (fun y =>
      mean (bits alphaTilt alphaTilt_nonneg alphaTilt_le_one d) (fun u =>
        if E y (List.ofFn u) then (1 : ℝ) else 0)) := by
  classical
  exact expect_nonneg _ _ fun _ => expect_nonneg _ _ fun _ => by split_ifs <;> norm_num
private lemma sampleMiss_expect_eq {n : ℕ} [NeZero n] {δ₀ : ℝ}
    (hadm : Phase2Admissible n δ₀) {m : Fin (M_epochs n)} (D : MacroGoodData n δ₀ m)
    (g : (Fin (dEpoch n δ₀ (m.1 + 1)) → Bool) → ℝ) :
    let em := m.1 + 1
    let dm := dEpoch n δ₀ em
    let rm := rEpoch n δ₀ em
    mean (@unif (Fin (missSamplerDenom n dm rm)) _ ⟨⟨0, missSamplerDenom_pos n dm rm⟩⟩)
      (fun s => g (sampleMiss (blueObs D.val.1 D.val.2.1) rm s)) =
    ∑ u : Fin dm → Bool, qMiss D.val.1 D.val.2.1 rm u * g u := by
  classical
  intro em dm rm
  have hdm1 : 1 ≤ dm := dEpoch_pos hadm m.isLt
  have hdm2 : dm ≤ D_max n δ₀ := dEpoch_le_D_max hadm m.isLt
  have hrm4 : 4000 ≤ rm := le_trans (by norm_num) (rEpoch_ge_100000 hadm m.isLt)
  have hbeta := dEpoch_beta_bounds hadm m.isLt
  unfold mean
  rw [← Finset.sum_fiberwise (Finset.univ : Finset (Fin (missSamplerDenom n dm rm)))
    (sampleMiss (blueObs D.val.1 D.val.2.1) rm)]
  apply Finset.sum_congr rfl
  intro u _
  have hconst : ∀ s ∈ Finset.univ.filter (fun s => sampleMiss (blueObs D.val.1 D.val.2.1) rm s = u),
      (@unif (Fin (missSamplerDenom n dm rm)) _ ⟨⟨0, missSamplerDenom_pos n dm rm⟩⟩).val s *
        g (sampleMiss (blueObs D.val.1 D.val.2.1) rm s) =
      (@unif (Fin (missSamplerDenom n dm rm)) _ ⟨⟨0, missSamplerDenom_pos n dm rm⟩⟩).val s * g u := by
    intro s hs
    rw [(Finset.mem_filter.mp hs).2]
  rw [Finset.sum_congr rfl hconst, ← Finset.sum_mul]
  congr 1
  have hq := qMiss_prob_sampleMiss D.property.2.1 hdm1 hdm2 hrm4 hbeta u
  unfold mass at hq
  convert hq
private def hitCell {n d : ℕ} (A : (Bool → Fin n → Fin n)) (χ : Fin n → Bool) (u : Fin d → Bool)
    (x y : Fin n) : Prop :=
  (x < y ∧ (x, y) ∈ minLexCell A χ u) ∨ (y < x ∧ (y, x) ∈ minLexCell A χ u)
private lemma minLexCell_fst_lt_snd {n d : ℕ} {A : (Bool → Fin n → Fin n)} {χ : Fin n → Bool}
    {u : Fin d → Bool} {p : Fin n × Fin n} (hp : p ∈ minLexCell A χ u) : p.1 < p.2 := by
  classical
  have h1 : p ∈ prunedBlueEdges A χ d := (Finset.mem_filter.mp hp).1
  have h2 : p ∈ blueGraphEdges A χ d := (Finset.mem_filter.mp h1).1
  exact (Finset.mem_filter.mp h2).2.1
private lemma pi_uniform_expect_hitCell_triple {α : Type} [Fintype α] [DecidableEq α]
    {n d : ℕ} [NeZero n] (A : (Bool → Fin n → Fin n)) (χ : Fin n → Bool) (u : Fin d → Bool)
    (a b c : α) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (f : Fin n → ℝ) :
    open Classical in
    mean (productLaw (fun _ : α => unif (Ω := Fin n)))
      (fun yd => if hitCell A χ u (yd b) (yd c) then f (yd a) else 0) =
    mean (unif (Ω := Fin n)) f *
      (2 * ((minLexCell A χ u).card : ℝ) / ((n : ℝ) ^ 2)) := by
  classical
  let idx : Fin 3 → α := fun i =>
    match i with
    | ⟨0, _⟩ => a
    | ⟨1, _⟩ => b
    | ⟨2, _⟩ => c
  have hidx : Function.Injective idx := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [idx] at hij ⊢
    · exact absurd hij hab
    · exact absurd hij hac
    · exact absurd hij.symm hab
    · exact absurd hij hbc
    · exact absurd hij.symm hac
    · exact absurd hij.symm hbc
  have hmarg := pi_uniform_expect_injective_marginal idx hidx
    (fun z => if hitCell A χ u (z 1) (z 2) then f (z 0) else 0)
  dsimp only [idx] at hmarg
  rw [hmarg]
  let e3 : (Fin 3 → Fin n) ≃ Fin n × (Fin n × Fin n) :=
    { toFun := fun z => (z 0, (z 1, z 2))
      invFun := fun p i => match i with
        | ⟨0, _⟩ => p.1
        | ⟨1, _⟩ => p.2.1
        | ⟨2, _⟩ => p.2.2
      left_inv := fun z => funext fun i => by fin_cases i <;> rfl
      right_inv := fun p => rfl }
  have hcard_hit : (Finset.univ.filter (fun p : Fin n × Fin n => hitCell A χ u p.1 p.2)).card =
      2 * (minLexCell A χ u).card := by
    have hset : Finset.univ.filter (fun p : Fin n × Fin n => hitCell A χ u p.1 p.2) =
        minLexCell A χ u ∪ (minLexCell A χ u).image Prod.swap := by
      ext ⟨x, y⟩
      constructor
      · intro hp
        have hmem := (Finset.mem_filter.mp hp).2
        rcases hmem with ⟨_, h⟩ | ⟨_, h⟩
        · exact Finset.mem_union_left _ h
        · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(y, x), h, rfl⟩)
      · intro hp
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rcases Finset.mem_union.mp hp with h | h
        · exact Or.inl ⟨minLexCell_fst_lt_snd h, h⟩
        · rcases Finset.mem_image.mp h with ⟨⟨a', b'⟩, hab', heq⟩
          simp only [Prod.swap_prod_mk, Prod.mk.injEq] at heq
          rcases heq with ⟨rfl, rfl⟩
          exact Or.inr ⟨minLexCell_fst_lt_snd hab', hab'⟩
    have hdisj : Disjoint (minLexCell A χ u) ((minLexCell A χ u).image Prod.swap) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      rw [Finset.mem_image] at hp2
      rcases hp2 with ⟨q, hq, rfl⟩
      exact lt_asymm (minLexCell_fst_lt_snd hp1) (minLexCell_fst_lt_snd hq)
    rw [hset, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ Prod.swap_injective, two_mul]
  unfold mean
  rw [← Equiv.sum_comp e3.symm, Fintype.sum_prod_type]
  have hw3 : ∀ p : Fin n × (Fin n × Fin n),
      (productLaw (fun _ : Fin 3 => unif (Ω := Fin n))).val (e3.symm p) =
      (unif (Ω := Fin n)).val p.1 * (1 / ((n : ℝ) ^ 2)) := by
    intro p
    simp only [productLaw, unif, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    ring
  have hinner : ∀ x : Fin n,
      ∑ q : Fin n × Fin n,
        (productLaw (fun _ : Fin 3 => unif (Ω := Fin n))).val (e3.symm (x, q)) *
          (if hitCell A χ u (e3.symm (x, q) 1) (e3.symm (x, q) 2) then f (e3.symm (x, q) 0) else 0) =
      ((unif (Ω := Fin n)).val x * f x) *
        (2 * ((minLexCell A χ u).card : ℝ) / ((n : ℝ) ^ 2)) := by
    intro x
    have hpt : ∀ q : Fin n × Fin n,
        (productLaw (fun _ : Fin 3 => unif (Ω := Fin n))).val (e3.symm (x, q)) *
          (if hitCell A χ u (e3.symm (x, q) 1) (e3.symm (x, q) 2) then f (e3.symm (x, q) 0) else 0) =
        ((unif (Ω := Fin n)).val x * f x) * (1 / ((n : ℝ) ^ 2)) *
          (if hitCell A χ u q.1 q.2 then (1 : ℝ) else 0) := by
      intro q
      rw [hw3 (x, q)]
      dsimp only [e3, Equiv.symm_mk, Equiv.coe_fn_mk]
      split_ifs <;> ring
    simp_rw [hpt, ← Finset.mul_sum]
    have hsum_ite : ∑ q : Fin n × Fin n, (if hitCell A χ u q.1 q.2 then (1 : ℝ) else 0) =
        2 * ((minLexCell A χ u).card : ℝ) := by
      rw [Finset.sum_boole, hcard_hit]
      push_cast; rfl
    rw [hsum_ite]; ring
  simp_rw [hinner, ← Finset.sum_mul]
private lemma pairs_sub_hitCell_bound {n : ℕ} [NeZero n] {δ₀ : ℝ}
    (hadm : Phase2Admissible n δ₀) {m : Fin (M_epochs n)} (D : MacroGoodData n δ₀ m)
    (u : Fin (dEpoch n δ₀ (m.1 + 1)) → Bool)
    (pairs_sub : Finset (Fin (rEpoch n δ₀ (m.1 + 1)) × Fin (rEpoch n δ₀ (m.1 + 1))))
    (hpairs : ∀ p ∈ pairs_sub, p.1 < p.2) :
    ∑ _p ∈ pairs_sub, (2 * ((minLexCell D.val.1 D.val.2.1 u).card : ℝ) / ((n : ℝ) ^ 2)) ≤
      M_ub * wordProbAlpha alphaTilt (List.ofFn u) := by
  let em := m.1 + 1
  let dm := dEpoch n δ₀ em
  let rm := rEpoch n δ₀ em
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hrm4 : 4000 ≤ rm := le_trans (by norm_num) (rEpoch_ge_100000 hadm m.isLt)
  have hr_pos : (0 : ℝ) < (rm : ℝ) := Nat.cast_pos.mpr (by omega)
  have hprops := prunedBlue_props_of_goodBlueEvent D.property.2.1 (dEpoch_pos hadm m.isLt)
    (dEpoch_le_D_max hadm m.isLt)
  have hbeta := dEpoch_beta_bounds hadm m.isLt
  have hdisj : Disjoint pairs_sub (pairs_sub.image Prod.swap) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rw [Finset.mem_image] at hp2
    rcases hp2 with ⟨q, hq, rfl⟩
    exact lt_asymm (hpairs (q.2, q.1) hp1) (hpairs q hq)
  have h2card : 2 * pairs_sub.card ≤ rm * rm := by
    calc 2 * pairs_sub.card
        = pairs_sub.card + (pairs_sub.image Prod.swap).card := by
          rw [Finset.card_image_of_injective _ Prod.swap_injective, two_mul]
      _ = (pairs_sub ∪ pairs_sub.image Prod.swap).card := (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ (Finset.univ : Finset (Fin rm × Fin rm)).card := Finset.card_le_univ _
      _ = rm * rm := by simp
  have h2cardR : (pairs_sub.card : ℝ) * 2 ≤ (rm : ℝ) ^ 2 := by
    have : ((2 * pairs_sub.card : ℕ) : ℝ) ≤ ((rm * rm : ℕ) : ℝ) := Nat.cast_le.mpr h2card
    push_cast at this
    nlinarith only [this]
  have hpa_nn : 0 ≤ wordProbAlpha alphaTilt (List.ofFn u) := by
    rw [wordProbAlpha_eq_wordDist_weight]; exact FinProb.nonneg _ _
  rw [Finset.sum_const, nsmul_eq_mul]
  have hrew : (pairs_sub.card : ℝ) * (2 * ((minLexCell D.val.1 D.val.2.1 u).card : ℝ) / ((n : ℝ) ^ 2)) =
      ((pairs_sub.card : ℝ) * 2) * ((minLexCell D.val.1 D.val.2.1 u).card : ℝ) / ((n : ℝ) ^ 2) := by ring
  rw [hrew]
  calc ((pairs_sub.card : ℝ) * 2) * ((minLexCell D.val.1 D.val.2.1 u).card : ℝ) / ((n : ℝ) ^ 2)
      ≤ (rm : ℝ) ^ 2 * ((11 / 20 : ℝ) * (n : ℝ) * betaStar ^ dm *
          wordProbAlpha alphaTilt (List.ofFn u)) / ((n : ℝ) ^ 2) := by
        gcongr; exact hprops.2.2.2.2 u
    _ ≤ (rm : ℝ) ^ 2 * ((11 / 20 : ℝ) * (n : ℝ) * (betaStar * (C0Param * (n : ℝ) / (rm : ℝ) ^ 2)) *
          wordProbAlpha alphaTilt (List.ofFn u)) / ((n : ℝ) ^ 2) := by
        gcongr; exact hbeta.2
    _ = M_ub * wordProbAlpha alphaTilt (List.ofFn u) := by
        unfold M_ub betaStar C0Param
        field_simp [ne_of_gt hn_pos, ne_of_gt hr_pos]
        ring
private lemma inter_freshAt_adapted {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (t : ℕ)
    (F_sub : (Bool → Fin n → Fin n) → List Bool → ℕ → Finset (Fin n))
    (hadapt : ∀ (Y₁ Y₂ : (freshDomain D) → Fin n) (w₁ w₂ : List Bool),
      w₁.take t = w₂.take t →
      (∀ v : (freshDomain D),
        v.1 ∈ detRevAt (patchDFA D.val.1 (freshDomain D) Y₁) D.val.2.1 D.val.2.2.1 D.val.2.2.2 w₁ t → Y₁ v = Y₂ v) →
      F_sub (patchDFA D.val.1 (freshDomain D) Y₁) w₁ t = F_sub (patchDFA D.val.1 (freshDomain D) Y₂) w₂ t) :
    let F_sub' : (Bool → Fin n → Fin n) → List Bool → ℕ → Finset (Fin n) :=
      fun A w t' => F_sub A w t' ∩ freshAt A D.val.2.1 D.val.2.2.1 D.val.2.2.2 w t'
    ∀ (Y₁ Y₂ : (freshDomain D) → Fin n) (w₁ w₂ : List Bool),
      w₁.take t = w₂.take t →
      (∀ v : (freshDomain D),
        v.1 ∈ detRevAt (patchDFA D.val.1 (freshDomain D) Y₁) D.val.2.1 D.val.2.2.1 D.val.2.2.2 w₁ t → Y₁ v = Y₂ v) →
      F_sub' (patchDFA D.val.1 (freshDomain D) Y₁) w₁ t = F_sub' (patchDFA D.val.1 (freshDomain D) Y₂) w₂ t := by
  intro F_sub' Y₁ Y₂ w₁ w₂ htake hagree
  dsimp only [F_sub']
  congr 1
  · exact hadapt Y₁ Y₂ w₁ w₂ htake hagree
  · unfold freshAt detStateAt detRevAt
    rw [← htake]
    have hdet : detRun (patchDFA D.val.1 (freshDomain D) Y₂) D.val.2.1 D.val.2.2.1 D.val.2.2.2 (w₁.take t) =
        detRun (patchDFA D.val.1 (freshDomain D) Y₁) D.val.2.1 D.val.2.2.1 D.val.2.2.2 (w₁.take t) := by
      exact detRun_congr_on_U_end
        (A₁ := patchDFA D.val.1 (freshDomain D) Y₂) (A₂ := patchDFA D.val.1 (freshDomain D) Y₁)
        (funext fun _ => rfl)
        (fun v hv => by
          have hnotR : v ∉ (freshDomain D) := by simp [freshDomain, hv]
          simp [patchDFA, hnotR])
        D.val.2.2.1 D.val.2.2.2 (w₁.take t)
        (fun v hv => by
          simp only [patchDFA, Bool.true_eq_false, ↓reduceIte]
          split_ifs with hvR
          · exact (hagree ⟨v, hvR⟩ hv).symm
          · rfl)
    rw [hdet]
private lemma pad_bit_indep_expect {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (t : ℕ) (ht_pad : t < L_macro n)
    (F_sub : (Bool → Fin n → Fin n) → List Bool → ℕ → Finset (Fin n))
    (hadapt : ∀ (Y₁ Y₂ : (freshDomain D) → Fin n) (w₁ w₂ : List Bool),
      w₁.take t = w₂.take t →
      (∀ v : (freshDomain D),
        v.1 ∈ detRevAt (patchDFA D.val.1 (freshDomain D) Y₁) D.val.2.1 D.val.2.2.1 D.val.2.2.2 w₁ t → Y₁ v = Y₂ v) →
      F_sub (patchDFA D.val.1 (freshDomain D) Y₁) w₁ t = F_sub (patchDFA D.val.1 (freshDomain D) Y₂) w₂ t) :
    open Classical in
    mean (localProb D) (fun z =>
      if (localWord D z.1 z.2)[t]? = some true then
        ((F_sub (patchDFA D.val.1 (freshDomain D) z.1) (localWord D z.1 z.2) t).card : ℝ)
      else 0) =
    alphaTilt * mean (localProb D) (fun z =>
      ((F_sub (patchDFA D.val.1 (freshDomain D) z.1) (localWord D z.1 z.2) t).card : ℝ)) := by
  classical
  let em := m.1 + 1
  obtain ⟨ePad, hePad_ofFn, hePad_w⟩ := wordDist_split_at (N := L_macro n) (t := t) ht_pad
  let P_Y0 := productLaw (fun _ : (freshDomain D) => unif (Ω := Fin n))
  let P_pre := bits alphaTilt alphaTilt_nonneg alphaTilt_le_one t
  let P_bit := coin alphaTilt alphaTilt_nonneg alphaTilt_le_one
  let P_suf := bits alphaTilt alphaTilt_nonneg alphaTilt_le_one (L_macro n - t - 1)
  let P_st := productLaw (fun _ : Fin (B_macro n) => stepAuxProb n δ₀ em)
  have hreidx : ∀ G : ((freshDomain D) → Fin n) → MacroBlockAux n δ₀ em → ℝ,
      mean (localProb D) (fun z => G z.1 z.2) =
        mean P_Y0 (fun Y => mean P_pre (fun wpre =>
          mean P_bit (fun b => mean P_suf (fun wsuf => mean P_st (fun st =>
            G Y (ePad.symm (wpre, b, wsuf), st)))))) := by
    intro G
    unfold localProb batchAuxProb mean
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, independent, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro Y _
    rw [← Equiv.sum_comp ePad.symm, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro wpre _
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro b _
    apply Finset.sum_congr rfl; intro wsuf _
    apply Finset.sum_congr rfl; intro st _
    have hw := hePad_w (ePad.symm (wpre, b, wsuf))
    rw [ePad.apply_symm_apply] at hw
    dsimp only [P_pre, P_bit, P_suf]
    rw [hw]; ring
  rw [hreidx (fun Y mb =>
        if (localWord D Y mb)[t]? = some true then
          ((F_sub (patchDFA D.val.1 (freshDomain D) Y) (localWord D Y mb) t).card : ℝ)
        else 0),
      hreidx (fun Y mb =>
        ((F_sub (patchDFA D.val.1 (freshDomain D) Y) (localWord D Y mb) t).card : ℝ)),
      ← FinProb.expect_const_mul]
  congr 1; funext Y
  rw [← FinProb.expect_const_mul]
  congr 1; funext wpre
  have hparts : ∀ b wsuf st,
      let mb : MacroBlockAux n δ₀ em := (ePad.symm (wpre, b, wsuf), st)
      (localWord D Y mb).take t = List.ofFn wpre ∧ (localWord D Y mb)[t]? = some b := by
    intro b wsuf st
    have hof := hePad_ofFn (ePad.symm (wpre, b, wsuf))
    rw [ePad.apply_symm_apply] at hof
    have hlw : localWord D Y (ePad.symm (wpre, b, wsuf), st) =
        List.ofFn wpre ++ (b :: (List.ofFn wsuf ++
          (stepsRun D (patchDFA D.val.1 (freshDomain D) Y) (B_macro n) st
            (detRun (patchDFA D.val.1 (freshDomain D) Y) D.val.2.1 D.val.2.2.1 D.val.2.2.2 (List.ofFn (ePad.symm (wpre, b, wsuf)))).1
            (detRun (patchDFA D.val.1 (freshDomain D) Y) D.val.2.1 D.val.2.2.1 D.val.2.2.2 (List.ofFn (ePad.symm (wpre, b, wsuf)))).2).2.2.1)) := by
      unfold localWord localWordAndWinners
      dsimp only
      rw [hof]; simp [List.append_assoc]
    refine ⟨?_, ?_⟩
    · rw [hlw, List.take_left' (by simp)]
    · rw [hlw, List.getElem?_append_right (by simp)]; simp
  have hF_const : ∀ b wsuf st,
      F_sub (patchDFA D.val.1 (freshDomain D) Y) (localWord D Y (ePad.symm (wpre, b, wsuf), st)) t =
        F_sub (patchDFA D.val.1 (freshDomain D) Y) (List.ofFn wpre) t := by
    intro b wsuf st
    apply hadapt
    · rw [(hparts b wsuf st).1, List.take_of_length_le (by simp)]
    · intro _ _; rfl
  have hL : mean P_bit (fun b => mean P_suf (fun wsuf => mean P_st (fun st =>
      if (localWord D Y (ePad.symm (wpre, b, wsuf), st))[t]? = some true then
        ((F_sub (patchDFA D.val.1 (freshDomain D) Y) (localWord D Y (ePad.symm (wpre, b, wsuf), st)) t).card : ℝ)
      else 0))) =
      alphaTilt * ((F_sub (patchDFA D.val.1 (freshDomain D) Y) (List.ofFn wpre) t).card : ℝ) := by
    have h1 : ∀ b : Bool,
        mean P_suf (fun wsuf => mean P_st (fun st =>
          if (localWord D Y (ePad.symm (wpre, b, wsuf), st))[t]? = some true then
            ((F_sub (patchDFA D.val.1 (freshDomain D) Y) (localWord D Y (ePad.symm (wpre, b, wsuf), st)) t).card : ℝ)
          else 0)) =
        if b = true then ((F_sub (patchDFA D.val.1 (freshDomain D) Y) (List.ofFn wpre) t).card : ℝ) else 0 := by
      intro b
      simp_rw [(hparts b _ _).2, hF_const b]
      by_cases hb : b = true <;> simp [hb, FinProb.expect_const]
    simp_rw [h1]
    unfold mean
    simp [P_bit, coin]
  have hR : mean P_bit (fun b => mean P_suf (fun wsuf => mean P_st (fun st =>
      ((F_sub (patchDFA D.val.1 (freshDomain D) Y) (localWord D Y (ePad.symm (wpre, b, wsuf), st)) t).card : ℝ)))) =
      ((F_sub (patchDFA D.val.1 (freshDomain D) Y) (List.ofFn wpre) t).card : ℝ) := by
    simp_rw [hF_const, FinProb.expect_const]
  rw [hL, hR]
private lemma localWord_split_at_k {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (k : ℕ) (hk : k < B_macro n)
    (Y : (freshDomain D) → Fin n) (mb : MacroBlockAux n δ₀ (m.1 + 1)) :
    let em := m.1 + 1
    let dm := dEpoch n δ₀ em
    let A := patchDFA D.val.1 (freshDomain D) Y
    let r_pad := detRun A D.val.2.1 D.val.2.2.1 D.val.2.2.2 (List.ofFn mb.1)
    let eSt := (stepAux_split_at (n := n) (δ₀ := δ₀) (em := em) hk).choose
    let p := eSt mb.2
    let r_pre := stepsRun D A k p.1 r_pad.1 r_pad.2
    let r_k := localOneStep D A p.2.1 r_pre.1 r_pre.2.1
    let r_suf := stepsRun D A (B_macro n - k - 1) p.2.2 r_k.1 r_k.2.1
    localWord D Y mb =
      (List.ofFn mb.1 ++ r_pre.2.2.1) ++ ((p.2.1.1 :: List.ofFn r_k.2.2.1) ++ r_suf.2.2.1) ∧
    r_k.2.2.2 ⊆ localWinners D Y mb ∧
    (List.ofFn mb.1 ++ r_pre.2.2.1).length = L_macro n + k * (1 + dm) ∧
    (∀ r : ℕ, 1 ≤ r → r ≤ dm →
      (isHitStepAt D Y mb (L_macro n + k * (1 + dm) + r) ↔ r_k.2.2.2.Nonempty)) := by
  intro em dm A r_pad eSt p r_pre r_k r_suf
  obtain ⟨Lm, hLm⟩ : ∃ x : ℕ, x = L_macro n := ⟨_, rfl⟩
  obtain ⟨w_pad, hw_pad⟩ : ∃ w : List Bool, w = List.ofFn mb.1 := ⟨_, rfl⟩
  have hw_pad_len : w_pad.length = L_macro n := by rw [hw_pad, List.length_ofFn]
  have heSt := (stepAux_split_at (n := n) (δ₀ := δ₀) (em := em) hk).choose_spec
  have hp1 : p.1 = fun i => mb.2 ⟨i.1, Nat.lt_trans i.isLt hk⟩ := funext (heSt.1 mb.2)
  have hp2 : p.2.1 = mb.2 ⟨k, hk⟩ := heSt.2.1 mb.2
  have hp3 : p.2.2 = fun j => mb.2 ⟨k + 1 + j.1, by omega⟩ := funext (heSt.2.2.1 mb.2)
  have hr_pad_eq : r_pad = detRun A D.val.2.1 D.val.2.2.1 D.val.2.2.2 w_pad := by dsimp only [r_pad]; rw [hw_pad]
  have hUpad : D.val.2.2.2 ⊆ r_pad.2 := by rw [hr_pad_eq]; exact detRun_U_subset A D.val.2.1 D.val.2.2.1 D.val.2.2.2 w_pad
  have hrpre_spec := stepsRun_spec D A k p.1 r_pad.1 r_pad.2 hUpad
  have hsplit := stepsRun_split_at_k D A k hk mb.2 r_pad.1 r_pad.2
  have hrpre_eq : stepsRun D A k (fun i => mb.2 ⟨i.1, Nat.lt_trans i.isLt hk⟩) r_pad.1 r_pad.2 = r_pre := by
    dsimp only [r_pre]; rw [hp1]
  have hrk_eq : localOneStep D A (mb.2 ⟨k, hk⟩) r_pre.1 r_pre.2.1 = r_k := by
    dsimp only [r_k]; rw [hp2]
  have hrsuf_eq : stepsRun D A (B_macro n - k - 1) (fun j => mb.2 ⟨k + 1 + j.1, by omega⟩) r_k.1 r_k.2.1 = r_suf := by
    dsimp only [r_suf]; rw [hp3]
  have hword : localWord D Y mb =
      (List.ofFn mb.1 ++ r_pre.2.2.1) ++ ((p.2.1.1 :: List.ofFn r_k.2.2.1) ++ r_suf.2.2.1) := by
    unfold localWord localWordAndWinners
    dsimp only
    have hw := hsplit.1
    rw [hrpre_eq, hrk_eq, hrsuf_eq] at hw
    rw [hw, hp2, List.append_assoc]
  have hwin : r_k.2.2.2 ⊆ localWinners D Y mb := by
    unfold localWinners localWordAndWinners
    dsimp only
    have hwn := hsplit.2
    rw [hrpre_eq, hrk_eq] at hwn
    exact hwn
  have hlen : (List.ofFn mb.1 ++ r_pre.2.2.1).length = L_macro n + k * (1 + dm) := by
    rw [← hw_pad, List.length_append, hw_pad_len, hrpre_spec.1]
  refine ⟨hword, hwin, hlen, ?_⟩
  intro r hr1 hr2
  set t := Lm + k * (1 + dm) + r
  have ht_eq : L_macro n + k * (1 + dm) + r = t := by rw [← hLm]
  rw [ht_eq]
  have hnotpad : ¬ (t < L_macro n) := by rw [← hLm]; omega
  have hoff : t - L_macro n = k * (1 + dm) + r := by rw [← hLm]; omega
  have hdiv : (t - L_macro n) / (1 + dm) = k := by
    rw [hoff, mul_comm k (1 + dm), Nat.mul_add_div (by omega : 0 < 1 + dm),
      Nat.div_eq_of_lt (by omega : r < 1 + dm), Nat.add_zero]
  have hmod : (t - L_macro n) % (1 + dm) = r := by
    rw [hoff, mul_comm k (1 + dm), Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : r < 1 + dm)]
  have ht0_le : L_macro n + k * (1 + dm) ≤ batchLen n δ₀ em := by
    unfold batchLen
    have hk_le : k ≤ B_macro n := le_of_lt hk
    gcongr
  have hst := localRun_eq_detRun_localWord D Y mb (L_macro n + k * (1 + dm)) ht0_le
  have htake : (localWord D Y mb).take (L_macro n + k * (1 + dm)) = w_pad ++ r_pre.2.2.1 := by
    rw [hword, List.take_left' hlen, hw_pad]
  have hdet_pre : detRun A D.val.2.1 D.val.2.2.1 D.val.2.2.2 (w_pad ++ r_pre.2.2.1) = (r_pre.1, r_pre.2.1) := by
    rw [detRun_append, ← hr_pad_eq]
    exact hrpre_spec.2.1.symm
  have hstS : (localRun D Y mb (L_macro n + k * (1 + dm))).1 = r_pre.1 := by
    rw [hst.1, htake, hdet_pre]
  have hstU : (localRun D Y mb (L_macro n + k * (1 + dm))).2.1 = r_pre.2.1 := by
    rw [hst.2, htake, hdet_pre]
  unfold isHitStepAt
  dsimp only
  rw [if_neg hnotpad]
  have hdiv' : (t - L_macro n) / (1 + dEpoch n δ₀ (m.1 + 1)) = k := hdiv
  have hmod' : (t - L_macro n) % (1 + dEpoch n δ₀ (m.1 + 1)) = r := hmod
  have hk' : (t - L_macro n) / (1 + dEpoch n δ₀ (m.1 + 1)) < B_macro n := by rw [hdiv']; exact hk
  rw [dif_pos hk', hmod']
  have hrne : r ≠ 0 := by omega
  simp only [hrne, ne_eq, not_false_eq_true, true_and]
  have hfin : (⟨(t - L_macro n) / (1 + dEpoch n δ₀ (m.1 + 1)), hk'⟩ : Fin (B_macro n)) = ⟨k, hk⟩ :=
    Fin.ext hdiv'
  have harg : (localOneStep D A (mb.2 ⟨(t - L_macro n) / (1 + dEpoch n δ₀ (m.1 + 1)), hk'⟩)
      (localRun D Y mb (L_macro n + (t - L_macro n) / (1 + dEpoch n δ₀ (m.1 + 1)) * (1 + dEpoch n δ₀ (m.1 + 1)))).1
      (localRun D Y mb (L_macro n + (t - L_macro n) / (1 + dEpoch n δ₀ (m.1 + 1)) * (1 + dEpoch n δ₀ (m.1 + 1)))).2.1) = r_k := by
    rw [hfin, hdiv', hstS, hstU, ← hp2]
  rw [harg]
private noncomputable def stepKWord {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (S_k U_k : Finset (Fin n)) (hUk : D.val.2.2.2 ⊆ U_k)
    (yd : {x : {x : (freshDomain D) // x.1 ∉ U_k} // x.1.1 ∈ U_k ∪ S_k.filter (fun x => D.val.2.1 x = false)} → Fin n)
    (us : (Fin (dEpoch n δ₀ (m.1 + 1)) → Bool) ×
      Fin (missSamplerDenom n (dEpoch n δ₀ (m.1 + 1)) (rEpoch n δ₀ (m.1 + 1)))) :
    Fin (dEpoch n δ₀ (m.1 + 1)) → Bool :=
  open Classical in
  let em := m.1 + 1
  let dm := dEpoch n δ₀ em
  let rm := rEpoch n δ₀ em
  let U1 := U_k ∪ S_k.filter (fun x => D.val.2.1 x = false)
  let F := freshRedSet D.val.2.1 S_k U_k
  if hgood : sEpoch n δ₀ em < (S_k.card : ℝ) ∧ rm ≤ F.card then
    let F' := firstKFinset F rm hgood.2
    let hF'_p : ∀ i : Fin rm, F' i ∈ (freshDomain D) ∧ F' i ∉ U_k ∧ F' i ∈ U1 := fun i => by
      have hf := Finset.mem_filter.mp (firstKFinset_mem F rm hgood.2 i)
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf.2.1, fun hu => hf.2.2 (hUk hu)⟩,
        hf.2.2, Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hf.1, hf.2.1⟩)⟩
    let Y' : Fin rm → Fin n := fun i => yd ⟨⟨⟨F' i, (hF'_p i).1⟩, (hF'_p i).2.1⟩, (hF'_p i).2.2⟩
    if hhit : mergePairCount D.val.1 D.val.2.1 dm Y' = 1 ∧
        ∃ u : Fin dm → Bool, ∃ i j : Fin rm, i < j ∧ hitCell D.val.1 D.val.2.1 u (Y' i) (Y' j) then
      Classical.choose hhit.2
    else
      sampleMiss (blueObs D.val.1 D.val.2.1) rm us.2
  else us.1
private noncomputable def stepKWinners {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (S_k U_k : Finset (Fin n)) (hUk : D.val.2.2.2 ⊆ U_k)
    (yd : {x : {x : (freshDomain D) // x.1 ∉ U_k} // x.1.1 ∈ U_k ∪ S_k.filter (fun x => D.val.2.1 x = false)} → Fin n) :
    Finset (Fin n) :=
  open Classical in
  let em := m.1 + 1
  let dm := dEpoch n δ₀ em
  let rm := rEpoch n δ₀ em
  let U1 := U_k ∪ S_k.filter (fun x => D.val.2.1 x = false)
  let F := freshRedSet D.val.2.1 S_k U_k
  if hgood : sEpoch n δ₀ em < (S_k.card : ℝ) ∧ rm ≤ F.card then
    let F' := firstKFinset F rm hgood.2
    let hF'_p : ∀ i : Fin rm, F' i ∈ (freshDomain D) ∧ F' i ∉ U_k ∧ F' i ∈ U1 := fun i => by
      have hf := Finset.mem_filter.mp (firstKFinset_mem F rm hgood.2 i)
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf.2.1, fun hu => hf.2.2 (hUk hu)⟩,
        hf.2.2, Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hf.1, hf.2.1⟩)⟩
    let Y' : Fin rm → Fin n := fun i => yd ⟨⟨⟨F' i, (hF'_p i).1⟩, (hF'_p i).2.1⟩, (hF'_p i).2.2⟩
    if hhit : mergePairCount D.val.1 D.val.2.1 dm Y' = 1 ∧
        ∃ u : Fin dm → Bool, ∃ i j : Fin rm, i < j ∧ hitCell D.val.1 D.val.2.1 u (Y' i) (Y' j) then
      let hpair := Classical.choose_spec hhit.2
      let i0 := Classical.choose hpair
      let j0 := Classical.choose (Classical.choose_spec hpair)
      {F' i0, F' j0}
    else ∅
  else ∅
private lemma localOneStep_true_eq_stepK {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (S_k U_k : Finset (Fin n)) (hUk : D.val.2.2.2 ⊆ U_k)
    (yd : {x : {x : (freshDomain D) // x.1 ∉ U_k} // x.1.1 ∈ U_k ∪ S_k.filter (fun x => D.val.2.1 x = false)} → Fin n)
    (Y_full : (freshDomain D) → Fin n)
    (hY_on_d : ∀ (x : (freshDomain D)) (hx1 : x.1 ∉ U_k) (hx2 : x.1 ∈ U_k ∪ S_k.filter (fun z => D.val.2.1 z = false)),
      Y_full x = yd ⟨⟨x, hx1⟩, hx2⟩)
    (us : (Fin (dEpoch n δ₀ (m.1 + 1)) → Bool) ×
      Fin (missSamplerDenom n (dEpoch n δ₀ (m.1 + 1)) (rEpoch n δ₀ (m.1 + 1)))) :
    let A := patchDFA D.val.1 (freshDomain D) Y_full
    let r_k := localOneStep D A (true, us) S_k U_k
    r_k.2.2.1 = stepKWord D S_k U_k hUk yd us ∧
    r_k.2.2.2 = stepKWinners D S_k U_k hUk yd := by
  classical
  intro A r_k
  let em := m.1 + 1
  let dm := dEpoch n δ₀ em
  let rm := rEpoch n δ₀ em
  let U1 := U_k ∪ S_k.filter (fun x => D.val.2.1 x = false)
  let F := freshRedSet D.val.2.1 S_k U_k
  have hbo : blueObs A D.val.2.1 = blueObs D.val.1 D.val.2.1 := patchDFA_blueObs D Y_full
  have hbg := blueGraph_congr_blueObs hbo
  dsimp only [r_k]
  unfold localOneStep stepKWord stepKWinners
  dsimp only
  by_cases hgood : sEpoch n δ₀ em < (S_k.card : ℝ) ∧ rm ≤ F.card
  · have hgoodA : goodBlueEvent n (D_max n δ₀) A D.val.2.1 ∧ sEpoch n δ₀ em < (S_k.card : ℝ) ∧
        rm ≤ F.card ∧ (true : Bool) = true :=
      ⟨(hbg.2.2.2.2.2 (D_max n δ₀)).mpr D.property.2.1, hgood.1, hgood.2, rfl⟩
    rw [dif_pos hgoodA, dif_pos hgood, dif_pos hgood]
    let F' := firstKFinset F rm hgood.2
    have hF'_p : ∀ i : Fin rm, F' i ∈ (freshDomain D) ∧ F' i ∉ U_k ∧ F' i ∈ U1 := fun i => by
      have hf := Finset.mem_filter.mp (firstKFinset_mem F rm hgood.2 i)
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf.2.1, fun hu => hf.2.2 (hUk hu)⟩,
        hf.2.2, Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hf.1, hf.2.1⟩)⟩
    let Y' : Fin rm → Fin n := fun i => yd ⟨⟨⟨F' i, (hF'_p i).1⟩, (hF'_p i).2.1⟩, (hF'_p i).2.2⟩
    have hYA : (fun i : Fin rm => A true (firstKFinset F rm hgoodA.2.2.1 i)) = Y' := by
      funext i
      have hF'_eq : firstKFinset F rm hgoodA.2.2.1 i = F' i := rfl
      rw [hF'_eq]
      simp only [A, patchDFA, Bool.true_eq_false, ↓reduceIte, (hF'_p i).1, ↓reduceDIte]
      exact hY_on_d ⟨F' i, (hF'_p i).1⟩ (hF'_p i).2.1 (hF'_p i).2.2
    have hYA_pt : ∀ i : Fin rm, A true (firstKFinset F rm hgoodA.2.2.1 i) = Y' i :=
      fun i => congrFun hYA i
    have hpred_eq :
        (fun u : Fin dm → Bool => ∃ i j : Fin rm, i < j ∧
          ((A true (firstKFinset F rm hgoodA.2.2.1 i) < A true (firstKFinset F rm hgoodA.2.2.1 j) ∧
            (A true (firstKFinset F rm hgoodA.2.2.1 i), A true (firstKFinset F rm hgoodA.2.2.1 j)) ∈ minLexCell A D.val.2.1 u) ∨
           (A true (firstKFinset F rm hgoodA.2.2.1 j) < A true (firstKFinset F rm hgoodA.2.2.1 i) ∧
            (A true (firstKFinset F rm hgoodA.2.2.1 j), A true (firstKFinset F rm hgoodA.2.2.1 i)) ∈ minLexCell A D.val.2.1 u))) =
        (fun u : Fin dm → Bool => ∃ i j : Fin rm, i < j ∧ hitCell D.val.1 D.val.2.1 u (Y' i) (Y' j)) := by
      funext u; exact propext (by simp_rw [hitCell, hYA_pt, hbg.2.2.2.1])
    have hmc_eq : mergePairCount A D.val.2.1 dm (fun i => A true (firstKFinset F rm hgoodA.2.2.1 i)) =
        mergePairCount D.val.1 D.val.2.1 dm Y' := by
      rw [hYA, hbg.2.2.2.2.1]
    by_cases hhit : mergePairCount D.val.1 D.val.2.1 dm Y' = 1 ∧
        ∃ u : Fin dm → Bool, ∃ i j : Fin rm, i < j ∧ hitCell D.val.1 D.val.2.1 u (Y' i) (Y' j)
    · have hhitA : mergePairCount A D.val.2.1 dm (fun i => A true (firstKFinset F rm hgoodA.2.2.1 i)) = 1 ∧
          ∃ u : Fin dm → Bool, ∃ i j : Fin rm, i < j ∧
            ((A true (firstKFinset F rm hgoodA.2.2.1 i) < A true (firstKFinset F rm hgoodA.2.2.1 j) ∧
              (A true (firstKFinset F rm hgoodA.2.2.1 i), A true (firstKFinset F rm hgoodA.2.2.1 j)) ∈ minLexCell A D.val.2.1 u) ∨
             (A true (firstKFinset F rm hgoodA.2.2.1 j) < A true (firstKFinset F rm hgoodA.2.2.1 i) ∧
              (A true (firstKFinset F rm hgoodA.2.2.1 j), A true (firstKFinset F rm hgoodA.2.2.1 i)) ∈ minLexCell A D.val.2.1 u)) := by
        refine ⟨hmc_eq.trans hhit.1, ?_⟩
        rw [hpred_eq]; exact hhit.2
      rw [dif_pos hhitA, dif_pos hhit, dif_pos hhit]
      have hpred_u : ∀ u : Fin dm → Bool,
          (fun i : Fin rm => ∃ j : Fin rm, i < j ∧
            ((A true (firstKFinset F rm hgoodA.2.2.1 i) < A true (firstKFinset F rm hgoodA.2.2.1 j) ∧
              (A true (firstKFinset F rm hgoodA.2.2.1 i), A true (firstKFinset F rm hgoodA.2.2.1 j)) ∈ minLexCell A D.val.2.1 u) ∨
             (A true (firstKFinset F rm hgoodA.2.2.1 j) < A true (firstKFinset F rm hgoodA.2.2.1 i) ∧
              (A true (firstKFinset F rm hgoodA.2.2.1 j), A true (firstKFinset F rm hgoodA.2.2.1 i)) ∈ minLexCell A D.val.2.1 u))) =
          (fun i : Fin rm => ∃ j : Fin rm, i < j ∧ hitCell D.val.1 D.val.2.1 u (Y' i) (Y' j)) := by
        intro u; funext i; exact propext (by simp_rw [hitCell, hYA_pt, hbg.2.2.2.1])
      have hpred_ui : ∀ (u : Fin dm → Bool) (i : Fin rm),
          (fun j : Fin rm => i < j ∧
            ((A true (firstKFinset F rm hgoodA.2.2.1 i) < A true (firstKFinset F rm hgoodA.2.2.1 j) ∧
              (A true (firstKFinset F rm hgoodA.2.2.1 i), A true (firstKFinset F rm hgoodA.2.2.1 j)) ∈ minLexCell A D.val.2.1 u) ∨
             (A true (firstKFinset F rm hgoodA.2.2.1 j) < A true (firstKFinset F rm hgoodA.2.2.1 i) ∧
              (A true (firstKFinset F rm hgoodA.2.2.1 j), A true (firstKFinset F rm hgoodA.2.2.1 i)) ∈ minLexCell A D.val.2.1 u))) =
          (fun j : Fin rm => i < j ∧ hitCell D.val.1 D.val.2.1 u (Y' i) (Y' j)) := by
        intro u i; funext j; exact propext (by simp_rw [hitCell, hYA_pt, hbg.2.2.2.1])
      have hcc : ∀ {β : Type} (P₁ P₂ : β → Prop) (hP : P₁ = P₂)
          (h₁ : ∃ x, P₁ x) (h₂ : ∃ x, P₂ x), Classical.choose h₁ = Classical.choose h₂ := by
        intro β P₁ P₂ hP _ _; subst hP; rfl
      have hu_eq : Classical.choose hhitA.2 = Classical.choose hhit.2 :=
        hcc _ _ hpred_eq hhitA.2 hhit.2
      have hi0_eq : Classical.choose (Classical.choose_spec hhitA.2) =
          Classical.choose (Classical.choose_spec hhit.2) := by
        have h1 : (fun i : Fin rm => ∃ j : Fin rm, i < j ∧
            ((A true (firstKFinset F rm hgoodA.2.2.1 i) < A true (firstKFinset F rm hgoodA.2.2.1 j) ∧
              (A true (firstKFinset F rm hgoodA.2.2.1 i), A true (firstKFinset F rm hgoodA.2.2.1 j)) ∈ minLexCell A D.val.2.1 (Classical.choose hhitA.2)) ∨
             (A true (firstKFinset F rm hgoodA.2.2.1 j) < A true (firstKFinset F rm hgoodA.2.2.1 i) ∧
              (A true (firstKFinset F rm hgoodA.2.2.1 j), A true (firstKFinset F rm hgoodA.2.2.1 i)) ∈ minLexCell A D.val.2.1 (Classical.choose hhitA.2)))) =
            (fun i : Fin rm => ∃ j : Fin rm, i < j ∧ hitCell D.val.1 D.val.2.1 (Classical.choose hhit.2) (Y' i) (Y' j)) := by
          rw [hu_eq]; exact hpred_u _
        exact hcc _ _ h1 (Classical.choose_spec hhitA.2) (Classical.choose_spec hhit.2)
      have hj0_eq : Classical.choose (Classical.choose_spec (Classical.choose_spec hhitA.2)) =
          Classical.choose (Classical.choose_spec (Classical.choose_spec hhit.2)) := by
        have h1 : (fun j : Fin rm => Classical.choose (Classical.choose_spec hhitA.2) < j ∧
            ((A true (firstKFinset F rm hgoodA.2.2.1 (Classical.choose (Classical.choose_spec hhitA.2))) < A true (firstKFinset F rm hgoodA.2.2.1 j) ∧
              (A true (firstKFinset F rm hgoodA.2.2.1 (Classical.choose (Classical.choose_spec hhitA.2))), A true (firstKFinset F rm hgoodA.2.2.1 j)) ∈ minLexCell A D.val.2.1 (Classical.choose hhitA.2)) ∨
             (A true (firstKFinset F rm hgoodA.2.2.1 j) < A true (firstKFinset F rm hgoodA.2.2.1 (Classical.choose (Classical.choose_spec hhitA.2))) ∧
              (A true (firstKFinset F rm hgoodA.2.2.1 j), A true (firstKFinset F rm hgoodA.2.2.1 (Classical.choose (Classical.choose_spec hhitA.2)))) ∈ minLexCell A D.val.2.1 (Classical.choose hhitA.2)))) =
            (fun j : Fin rm => Classical.choose (Classical.choose_spec hhit.2) < j ∧
              hitCell D.val.1 D.val.2.1 (Classical.choose hhit.2) (Y' (Classical.choose (Classical.choose_spec hhit.2))) (Y' j)) := by
          have hstep : ∀ (u1 u2 : Fin dm → Bool) (i1 i2 : Fin rm), u1 = u2 → i1 = i2 →
              (fun j : Fin rm => i1 < j ∧
                ((A true (firstKFinset F rm hgoodA.2.2.1 i1) < A true (firstKFinset F rm hgoodA.2.2.1 j) ∧
                  (A true (firstKFinset F rm hgoodA.2.2.1 i1), A true (firstKFinset F rm hgoodA.2.2.1 j)) ∈ minLexCell A D.val.2.1 u1) ∨
                 (A true (firstKFinset F rm hgoodA.2.2.1 j) < A true (firstKFinset F rm hgoodA.2.2.1 i1) ∧
                  (A true (firstKFinset F rm hgoodA.2.2.1 j), A true (firstKFinset F rm hgoodA.2.2.1 i1)) ∈ minLexCell A D.val.2.1 u1))) =
              (fun j : Fin rm => i2 < j ∧ hitCell D.val.1 D.val.2.1 u2 (Y' i2) (Y' j)) := by
            rintro u1 _ i1 _ rfl rfl; exact hpred_ui u1 i1
          exact hstep _ _ _ _ hu_eq hi0_eq
        exact hcc _ _ h1 _ _
      have hpair_set : ∀ (i1 i2 j1 j2 : Fin rm), i1 = i2 → j1 = j2 →
          ({F' i1, F' j1} : Finset (Fin n)) = {F' i2, F' j2} := by
        rintro _ _ _ _ rfl rfl; rfl
      exact ⟨hu_eq, hpair_set _ _ _ _ hi0_eq hj0_eq⟩
    · have hhitA : ¬ (mergePairCount A D.val.2.1 dm (fun i => A true (firstKFinset F rm hgoodA.2.2.1 i)) = 1 ∧
          ∃ u : Fin dm → Bool, ∃ i j : Fin rm, i < j ∧
            ((A true (firstKFinset F rm hgoodA.2.2.1 i) < A true (firstKFinset F rm hgoodA.2.2.1 j) ∧
              (A true (firstKFinset F rm hgoodA.2.2.1 i), A true (firstKFinset F rm hgoodA.2.2.1 j)) ∈ minLexCell A D.val.2.1 u) ∨
             (A true (firstKFinset F rm hgoodA.2.2.1 j) < A true (firstKFinset F rm hgoodA.2.2.1 i) ∧
              (A true (firstKFinset F rm hgoodA.2.2.1 j), A true (firstKFinset F rm hgoodA.2.2.1 i)) ∈ minLexCell A D.val.2.1 u))) := by
        rintro ⟨h1, h2⟩
        exact hhit ⟨hmc_eq.symm.trans h1, by rw [← hpred_eq]; exact h2⟩
      rw [dif_neg hhitA, dif_neg hhit, dif_neg hhit, hbo]
      exact ⟨rfl, rfl⟩
  · have hgoodA : ¬ (goodBlueEvent n (D_max n δ₀) A D.val.2.1 ∧ sEpoch n δ₀ em < (S_k.card : ℝ) ∧
        rm ≤ F.card ∧ (true : Bool) = true) :=
      fun h => hgood ⟨h.2.1, h.2.2.1⟩
    rw [dif_neg hgoodA, dif_neg hgood, dif_neg hgood]
    exact ⟨rfl, rfl⟩
private lemma step_k_posB_vertex_bound {n : ℕ} [NeZero n] {δ₀ : ℝ}
    (hadm : Phase2Admissible n δ₀) {m : Fin (M_epochs n)} (D : MacroGoodData n δ₀ m)
    (d : ℕ) (E : Fin n → List Bool → Prop)
    (S_k U_k : Finset (Fin n)) (hUk : D.val.2.2.2 ⊆ U_k)
    (v : Fin n) (hvF : v ∈ freshRedSet D.val.2.1 S_k U_k) :
    let em := m.1 + 1
    let dm := dEpoch n δ₀ em
    let rm := rEpoch n δ₀ em
    let U1 : Finset (Fin n) := U_k ∪ S_k.filter (fun x => D.val.2.1 x = false)
    let α_d := {x : {x : (freshDomain D) // x.1 ∉ U_k} // x.1.1 ∈ U1}
    let P_d := productLaw (fun _ : α_d => unif (Ω := Fin n))
    let P_us := independent (bits alphaTilt alphaTilt_nonneg alphaTilt_le_one dm)
      (@unif (Fin (missSamplerDenom n dm rm)) _ ⟨⟨0, missSamplerDenom_pos n dm rm⟩⟩)
    let μ_E : ℝ :=
      open Classical in
      mean (unif (Ω := Fin n)) (fun y =>
        mean (bits alphaTilt alphaTilt_nonneg alphaTilt_le_one d) (fun u =>
          if E y (List.ofFn u) then (1 : ℝ) else 0))
    have hv_props : v ∈ (freshDomain D) ∧ v ∉ U_k ∧ v ∈ U1 := by
      have hf := Finset.mem_filter.mp hvF
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf.2.1, fun hu => hf.2.2 (hUk hu)⟩,
        hf.2.2, Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hf.1, hf.2.1⟩)⟩
    let idx_v : α_d := ⟨⟨⟨v, hv_props.1⟩, hv_props.2.1⟩, hv_props.2.2⟩
    open Classical in
    mean P_d (fun yd => mean P_us (fun us =>
      if v ∉ stepKWinners D S_k U_k hUk yd then
        tailExpect E d (yd idx_v) (List.ofFn (stepKWord D S_k U_k hUk yd us))
      else 0)) ≤
    Lambda2 * μ_E := by
  classical
  intro em dm rm U1 α_d P_d P_us μ_E hv_props idx_v
  have hμ_nn : 0 ≤ μ_E := muE_nonneg d E
  by_cases hgood : sEpoch n δ₀ em < (S_k.card : ℝ) ∧ rm ≤ (freshRedSet D.val.2.1 S_k U_k).card
  ·
    let F := freshRedSet D.val.2.1 S_k U_k
    let F' := firstKFinset F rm hgood.2
    have hF'_inj : Function.Injective F' := firstKFinset_injective F rm hgood.2
    have hF'_props : ∀ i : Fin rm, F' i ∈ (freshDomain D) ∧ F' i ∉ U_k ∧ F' i ∈ U1 := fun i => by
      have hf := Finset.mem_filter.mp (firstKFinset_mem F rm hgood.2 i)
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf.2.1, fun hu => hf.2.2 (hUk hu)⟩,
        hf.2.2, Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hf.1, hf.2.1⟩)⟩
    let idx_F : Fin rm → α_d := fun i => ⟨⟨⟨F' i, (hF'_props i).1⟩, (hF'_props i).2.1⟩, (hF'_props i).2.2⟩
    let pairs_avoid : Finset (Fin rm × Fin rm) :=
      Finset.univ.filter (fun p => p.1 < p.2 ∧ F' p.1 ≠ v ∧ F' p.2 ≠ v)
    let missTerm : (α_d → Fin n) → (Fin dm → Bool) × Fin (missSamplerDenom n dm rm) → ℝ :=
      fun yd us => tailExpect E d (yd idx_v) (List.ofFn (sampleMiss (blueObs D.val.1 D.val.2.1) rm us.2))
    let hitTerm : (α_d → Fin n) → ℝ := fun yd =>
      ∑ u : Fin dm → Bool, ∑ p ∈ pairs_avoid,
        if hitCell D.val.1 D.val.2.1 u (yd (idx_F p.1)) (yd (idx_F p.2)) then
          tailExpect E d (yd idx_v) (List.ofFn u)
        else 0
    have hpt : ∀ (yd : α_d → Fin n) (us : (Fin dm → Bool) × Fin (missSamplerDenom n dm rm)),
        (if v ∉ stepKWinners D S_k U_k hUk yd then
          tailExpect E d (yd idx_v) (List.ofFn (stepKWord D S_k U_k hUk yd us))
        else 0) ≤
        missTerm yd us + hitTerm yd := by
      intro yd us
      have hmiss_nn : 0 ≤ missTerm yd us := tailExpect_nonneg E d _ _
      have hhit_nn : 0 ≤ hitTerm yd :=
        Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun p _ => by
          split_ifs
          · exact tailExpect_nonneg E d _ _
          · exact le_rfl
      unfold stepKWinners stepKWord
      dsimp only
      rw [dif_pos hgood, dif_pos hgood]
      by_cases hhit : mergePairCount D.val.1 D.val.2.1 dm (fun i => yd (idx_F i)) = 1 ∧
          ∃ u : Fin dm → Bool, ∃ i j : Fin rm, i < j ∧ hitCell D.val.1 D.val.2.1 u (yd (idx_F i)) (yd (idx_F j))
      · rw [dif_pos hhit, dif_pos hhit]
        set u := Classical.choose hhit.2
        have hpair := Classical.choose_spec hhit.2
        set i0 := Classical.choose hpair
        have hj := Classical.choose_spec hpair
        set j0 := Classical.choose hj
        by_cases hvnot : v ∉ ({F' i0, F' j0} : Finset (Fin n))
        · rw [if_pos hvnot]
          have hij_spec : i0 < j0 ∧ hitCell D.val.1 D.val.2.1 u (yd (idx_F i0)) (yd (idx_F j0)) :=
            Classical.choose_spec hj
          have hne1 : F' i0 ≠ v := fun h => hvnot (by simp [h])
          have hne2 : F' j0 ≠ v := fun h => hvnot (by simp [h])
          have hp_mem : (i0, j0) ∈ pairs_avoid := by
            simp [pairs_avoid, hij_spec.1, hne1, hne2]
          have hterm_le : tailExpect E d (yd idx_v) (List.ofFn u) ≤ hitTerm yd := by
            have h1 : tailExpect E d (yd idx_v) (List.ofFn u) ≤
                ∑ p ∈ pairs_avoid,
                  if hitCell D.val.1 D.val.2.1 u (yd (idx_F p.1)) (yd (idx_F p.2)) then
                    tailExpect E d (yd idx_v) (List.ofFn u)
                  else 0 := by
              have hsingle := Finset.single_le_sum
                (f := fun p : Fin rm × Fin rm =>
                  if hitCell D.val.1 D.val.2.1 u (yd (idx_F p.1)) (yd (idx_F p.2)) then
                    tailExpect E d (yd idx_v) (List.ofFn u)
                  else 0)
                (fun p _ => by split_ifs; exact tailExpect_nonneg E d _ _; exact le_rfl)
                hp_mem
              simpa [hij_spec.2] using hsingle
            have h2 := Finset.single_le_sum
              (f := fun u' : Fin dm → Bool => ∑ p ∈ pairs_avoid,
                if hitCell D.val.1 D.val.2.1 u' (yd (idx_F p.1)) (yd (idx_F p.2)) then
                  tailExpect E d (yd idx_v) (List.ofFn u')
                else 0)
              (fun u' _ => Finset.sum_nonneg fun p _ => by
                split_ifs; exact tailExpect_nonneg E d _ _; exact le_rfl)
              (Finset.mem_univ u)
            exact le_trans h1 h2
          linarith only [hmiss_nn, hterm_le]
        · rw [if_neg hvnot]; linarith only [hmiss_nn, hhit_nn]
      · rw [dif_neg hhit, dif_neg hhit]
        simp only [Finset.notMem_empty, not_false_eq_true, ↓reduceIte]
        change missTerm yd us ≤ missTerm yd us + hitTerm yd
        linarith only [hhit_nn]
    have hmiss_bound : mean P_d (fun yd => mean P_us (fun us => missTerm yd us)) ≤
        (1 / (1 - M_ub)) * μ_E := by
      have hus_eval : ∀ yd : α_d → Fin n, mean P_us (fun us => missTerm yd us) =
          ∑ u : Fin dm → Bool, qMiss D.val.1 D.val.2.1 rm u * tailExpect E d (yd idx_v) (List.ofFn u) := by
        intro yd
        dsimp only [P_us, missTerm]
        unfold mean
        rw [Fintype.sum_prod_type]
        simp_rw [independent]
        trans (∑ u_w : Fin dm → Bool,
            (bits alphaTilt alphaTilt_nonneg alphaTilt_le_one dm).val u_w *
              ∑ s : Fin (missSamplerDenom n dm rm),
                (@unif (Fin (missSamplerDenom n dm rm)) _ ⟨⟨0, missSamplerDenom_pos n dm rm⟩⟩).val s *
                  tailExpect E d (yd idx_v) (List.ofFn (sampleMiss (blueObs D.val.1 D.val.2.1) rm s)))
        · apply Finset.sum_congr rfl; intro u_w _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro s _; ring
        · rw [← Finset.sum_mul, FinProb.sum_one, one_mul]
          exact sampleMiss_expect_eq hadm D (fun u => tailExpect E d (yd idx_v) (List.ofFn u))
      simp_rw [hus_eval]
      calc mean P_d (fun yd => ∑ u : Fin dm → Bool,
              qMiss D.val.1 D.val.2.1 rm u * tailExpect E d (yd idx_v) (List.ofFn u))
          ≤ mean P_d (fun yd => ∑ u : Fin dm → Bool,
              ((1 / (1 - M_ub)) * wordProbAlpha alphaTilt (List.ofFn u)) *
                tailExpect E d (yd idx_v) (List.ofFn u)) := by
            apply FinProb.expect_mono; intro yd
            apply Finset.sum_le_sum; intro u _
            exact mul_le_mul_of_nonneg_right (qMiss_bounds hadm D u).2 (tailExpect_nonneg E d _ _)
        _ = (1 / (1 - M_ub)) * mean P_d (fun yd =>
              mean (bits alphaTilt alphaTilt_nonneg alphaTilt_le_one dm)
                (fun u => tailExpect E d (yd idx_v) (List.ofFn u))) := by
            rw [← FinProb.expect_const_mul]
            congr 1; funext yd
            unfold mean
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro u _
            rw [wordProbAlpha_eq_wordDist_weight]; ring
        _ = (1 / (1 - M_ub)) * μ_E := by
            congr 1
            simp_rw [wordDist_expect_tailExpect E d dm]
            exact pi_uniform_expect_coord idx_v (fun y =>
              mean (bits alphaTilt alphaTilt_nonneg alphaTilt_le_one d)
                (fun u => if E y (List.ofFn u) then (1 : ℝ) else 0))
    have hhit_bound : mean P_d (fun yd => hitTerm yd) ≤ M_ub * μ_E := by
      dsimp only [hitTerm]
      rw [FinProb.expect_sum]
      calc ∑ u : Fin dm → Bool, mean P_d (fun yd => ∑ p ∈ pairs_avoid,
              if hitCell D.val.1 D.val.2.1 u (yd (idx_F p.1)) (yd (idx_F p.2)) then
                tailExpect E d (yd idx_v) (List.ofFn u)
              else 0)
          = ∑ u : Fin dm → Bool,
              (mean (unif (Ω := Fin n)) (fun y => tailExpect E d y (List.ofFn u))) *
                (∑ _p ∈ pairs_avoid, 2 * ((minLexCell D.val.1 D.val.2.1 u).card : ℝ) / ((n : ℝ) ^ 2)) := by
            apply Finset.sum_congr rfl; intro u _
            rw [FinProb.expect_sum, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro p hp
            have hpm := Finset.mem_filter.mp hp
            have hab : idx_v ≠ idx_F p.1 := fun h =>
              hpm.2.2.1 (congrArg (fun x : α_d => x.1.1.1) h).symm
            have hac : idx_v ≠ idx_F p.2 := fun h =>
              hpm.2.2.2 (congrArg (fun x : α_d => x.1.1.1) h).symm
            have hbc : idx_F p.1 ≠ idx_F p.2 := fun h =>
              ne_of_lt hpm.2.1 (hF'_inj (congrArg (fun x : α_d => x.1.1.1) h))
            exact pi_uniform_expect_hitCell_triple D.val.1 D.val.2.1 u idx_v (idx_F p.1) (idx_F p.2)
              hab hac hbc (fun y => tailExpect E d y (List.ofFn u))
        _ ≤ ∑ u : Fin dm → Bool,
              (mean (unif (Ω := Fin n)) (fun y => tailExpect E d y (List.ofFn u))) *
                (M_ub * wordProbAlpha alphaTilt (List.ofFn u)) := by
            apply Finset.sum_le_sum; intro u _
            apply mul_le_mul_of_nonneg_left
            · exact pairs_sub_hitCell_bound hadm D u pairs_avoid
                (fun p hp => (Finset.mem_filter.mp hp).2.1)
            · exact expect_nonneg _ _ fun y => tailExpect_nonneg E d y _
        _ = M_ub * μ_E := by
            have hrew : ∑ u : Fin dm → Bool,
                (mean (unif (Ω := Fin n)) (fun y => tailExpect E d y (List.ofFn u))) *
                  (M_ub * wordProbAlpha alphaTilt (List.ofFn u)) =
                M_ub * mean (unif (Ω := Fin n)) (fun y =>
                  mean (bits alphaTilt alphaTilt_nonneg alphaTilt_le_one dm)
                    (fun u => tailExpect E d y (List.ofFn u))) := by
              unfold mean
              rw [Finset.mul_sum]
              simp_rw [Finset.mul_sum, Finset.sum_mul]
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl; intro y _
              apply Finset.sum_congr rfl; intro u _
              rw [wordProbAlpha_eq_wordDist_weight]; ring
            rw [hrew]
            congr 1
            congr 1; funext y
            exact wordDist_expect_tailExpect E d dm y
    calc mean P_d (fun yd => mean P_us (fun us =>
            if v ∉ stepKWinners D S_k U_k hUk yd then
              tailExpect E d (yd idx_v) (List.ofFn (stepKWord D S_k U_k hUk yd us))
            else 0))
        ≤ mean P_d (fun yd => mean P_us (fun us => missTerm yd us + hitTerm yd)) := by
          apply FinProb.expect_mono; intro yd
          apply FinProb.expect_mono; intro us
          exact hpt yd us
      _ = mean P_d (fun yd => mean P_us (fun us => missTerm yd us)) +
            mean P_d (fun yd => hitTerm yd) := by
          simp_rw [FinProb.expect_add, FinProb.expect_const]
      _ ≤ (1 / (1 - M_ub)) * μ_E + M_ub * μ_E := add_le_add hmiss_bound hhit_bound
      _ = (1 / (1 - M_ub) + M_ub) * μ_E := by ring
      _ ≤ Lambda2 * μ_E := mul_le_mul_of_nonneg_right inv_add_Mub_le_Lambda2 hμ_nn
  ·
    have hsimp : ∀ (yd : α_d → Fin n) (us : (Fin dm → Bool) × Fin (missSamplerDenom n dm rm)),
        (if v ∉ stepKWinners D S_k U_k hUk yd then
          tailExpect E d (yd idx_v) (List.ofFn (stepKWord D S_k U_k hUk yd us))
        else 0) = tailExpect E d (yd idx_v) (List.ofFn us.1) := by
      intro yd us
      unfold stepKWinners stepKWord
      dsimp only
      rw [dif_neg hgood, dif_neg hgood]
      simp
    simp_rw [hsimp]
    have hus_eval : ∀ (yd : α_d → Fin n), mean P_us (fun us => tailExpect E d (yd idx_v) (List.ofFn us.1)) =
        mean (bits alphaTilt alphaTilt_nonneg alphaTilt_le_one dm)
          (fun u => tailExpect E d (yd idx_v) (List.ofFn u)) := by
      intro yd
      dsimp only [P_us]
      unfold mean
      rw [Fintype.sum_prod_type]
      simp_rw [independent]
      apply Finset.sum_congr rfl; intro u _
      trans ((bits alphaTilt alphaTilt_nonneg alphaTilt_le_one dm).val u *
          tailExpect E d (yd idx_v) (List.ofFn u)) *
          ∑ s : Fin (missSamplerDenom n dm rm),
            (@unif (Fin (missSamplerDenom n dm rm)) _ ⟨⟨0, missSamplerDenom_pos n dm rm⟩⟩).val s
      · rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro s _; ring
      · rw [FinProb.sum_one, mul_one]
    have hrew_d : (fun yd : α_d → Fin n => mean P_us (fun us => tailExpect E d (yd idx_v) (List.ofFn us.1))) =
        (fun yd : α_d → Fin n => mean (bits alphaTilt alphaTilt_nonneg alphaTilt_le_one d)
          (fun u => if E (yd idx_v) (List.ofFn u) then (1 : ℝ) else 0)) :=
      funext fun yd => (hus_eval yd).trans (wordDist_expect_tailExpect E d dm (yd idx_v))
    rw [hrew_d]
    rw [pi_uniform_expect_coord idx_v (fun y =>
      mean (bits alphaTilt alphaTilt_nonneg alphaTilt_le_one d)
        (fun u => if E y (List.ofFn u) then (1 : ℝ) else 0))]
    nlinarith only [one_le_Lambda2, hμ_nn]
private lemma step_k_posB_bound {n : ℕ} [NeZero n] {δ₀ : ℝ}
    (hadm : Phase2Admissible n δ₀) {m : Fin (M_epochs n)} (D : MacroGoodData n δ₀ m)
    (k t τ : ℕ) (hk : k < B_macro n)
    (ht_eq : t = L_macro n + k * (1 + dEpoch n δ₀ (m.1 + 1)))
    (ht_lt : t < τ) (hτ_le : τ ≤ batchLen n δ₀ (m.1 + 1))
    (E : Fin n → List Bool → Prop)
    (S_k U_k : Finset (Fin n)) (Y_bg : (freshDomain D) → Fin n)
    (hUk : D.val.2.2.2 ⊆ U_k)
    (F_det : Finset (Fin n)) (hF_sub : F_det ⊆ freshRedSet D.val.2.1 S_k U_k) :
    let d := τ - (t + 1)
    let em := m.1 + 1
    let μ_E : ℝ :=
      open Classical in
      mean (unif (Ω := Fin n)) (fun y =>
        mean (bits alphaTilt alphaTilt_nonneg alphaTilt_le_one d) (fun u =>
          if E y (List.ofFn u) then (1 : ℝ) else 0))
    let P_Y := productLaw (fun _ : {v : (freshDomain D) // v.1 ∉ U_k} => unif (Ω := Fin n))
    let P_sa := stepAuxProb n δ₀ em
    let P_suf := productLaw (fun _ : Fin (B_macro n - k - 1) => stepAuxProb n δ₀ em)
    open Classical in
    mean P_Y (fun Y_rem => mean P_sa (fun sa_k => mean P_suf (fun st_suf =>
      let A := patchDFA D.val.1 (freshDomain D) (overrideY U_k Y_bg Y_rem)
      let r_k := localOneStep D A sa_k S_k U_k
      let r_suf := stepsRun D A (B_macro n - k - 1) st_suf r_k.1 r_k.2.1
      if sa_k.1 = true then
        (((F_det \ r_k.2.2.2).filter (fun v =>
          E (A true v) ((List.ofFn r_k.2.2.1 ++ r_suf.2.2.1).take d))).card : ℝ)
      else 0))) ≤
    Lambda2 * alphaTilt * (F_det.card : ℝ) * μ_E := by
  classical
  intro d em μ_E P_Y P_sa P_suf
  let dm := dEpoch n δ₀ em
  let rm := rEpoch n δ₀ em
  let P_us := independent (bits alphaTilt alphaTilt_nonneg alphaTilt_le_one dm)
    (@unif (Fin (missSamplerDenom n dm rm)) _ ⟨⟨0, missSamplerDenom_pos n dm rm⟩⟩)
  have hbit_pull : ∀ Y_rem,
      mean P_sa (fun sa_k => mean P_suf (fun st_suf =>
        let A := patchDFA D.val.1 (freshDomain D) (overrideY U_k Y_bg Y_rem)
        let r_k := localOneStep D A sa_k S_k U_k
        let r_suf := stepsRun D A (B_macro n - k - 1) st_suf r_k.1 r_k.2.1
        if sa_k.1 = true then
          (((F_det \ r_k.2.2.2).filter (fun v =>
            E (A true v) ((List.ofFn r_k.2.2.1 ++ r_suf.2.2.1).take d))).card : ℝ)
        else 0)) =
      alphaTilt * mean P_us (fun us => mean P_suf (fun st_suf =>
        let A := patchDFA D.val.1 (freshDomain D) (overrideY U_k Y_bg Y_rem)
        let r_k := localOneStep D A (true, us) S_k U_k
        let r_suf := stepsRun D A (B_macro n - k - 1) st_suf r_k.1 r_k.2.1
        (((F_det \ r_k.2.2.2).filter (fun v =>
          E (A true v) ((List.ofFn r_k.2.2.1 ++ r_suf.2.2.1).take d))).card : ℝ))) := by
    intro Y_rem
    dsimp only [P_sa, stepAuxProb, P_us]
    unfold mean
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [Bool.false_eq_true, ↓reduceIte, independent, coin, mul_zero,
      Finset.sum_const_zero, add_zero]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro us _
    ring
  simp_rw [hbit_pull]
  rw [FinProb.expect_const_mul]
  have hgoal_rw : Lambda2 * alphaTilt * (F_det.card : ℝ) * μ_E =
      alphaTilt * ((F_det.card : ℝ) * (Lambda2 * μ_E)) := by ring
  rw [hgoal_rw]
  apply mul_le_mul_of_nonneg_left _ alphaTilt_nonneg
  set U1 : Finset (Fin n) := U_k ∪ S_k.filter (fun x => D.val.2.1 x = false)
  have hUk_sub : U_k ⊆ U1 := Finset.subset_union_left
  have hU1_old : D.val.2.2.2 ⊆ U1 := Finset.Subset.trans hUk hUk_sub
  obtain ⟨eU, _, _, heU1, heU2, heUw⟩ :=
    pi_uniform_split_pred (α := {v : (freshDomain D) // v.1 ∉ U_k}) (n := n) (fun v => v.1.1 ∈ U1)
  let α_d := {v : {v : (freshDomain D) // v.1 ∉ U_k} // v.1.1 ∈ U1}
  let P_d := productLaw (fun _ : α_d => unif (Ω := Fin n))
  let P_r := productLaw (fun _ : {v : {v : (freshDomain D) // v.1 ∉ U_k} // v.1.1 ∉ U1} =>
    unif (Ω := Fin n))
  let eRest : {v : {v : (freshDomain D) // v.1 ∉ U_k} // v.1.1 ∉ U1} ≃ {v : (freshDomain D) // v.1 ∉ U1} :=
    { toFun := fun x => ⟨x.1.1, x.2⟩
      invFun := fun x => ⟨⟨x.1, fun h => x.2 (hUk_sub h)⟩, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let eFun : ({v : {v : (freshDomain D) // v.1 ∉ U_k} // v.1.1 ∉ U1} → Fin n) ≃
      ({v : (freshDomain D) // v.1 ∉ U1} → Fin n) :=
    Equiv.arrowCongr eRest (Equiv.refl (Fin n))
  have hreidx_Y : ∀ G : ({v : (freshDomain D) // v.1 ∉ U_k} → Fin n) → ℝ,
      mean P_Y G = mean P_d (fun yd => mean P_r (fun yr => G (eU.symm (yd, yr)))) := by
    intro G; unfold mean; dsimp only; simp_rw [Finset.mul_sum]; rw [← Finset.sum_product']
    refine Finset.sum_bij (fun f _ => eU f) (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => eU.injective h)
      (fun p _ => ⟨eU.symm p, Finset.mem_univ _, eU.apply_symm_apply p⟩) ?_
    intro f _; rw [heUw f, eU.symm_apply_apply, mul_assoc]
  rw [hreidx_Y]
  have hv_props : ∀ v ∈ F_det, v ∈ (freshDomain D) ∧ v ∉ U_k ∧ v ∈ U1 := by
    intro v hv
    have hf := Finset.mem_filter.mp (hF_sub hv)
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf.2.1, fun hu => hf.2.2 (hUk hu)⟩,
      hf.2.2, Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hf.1, hf.2.1⟩)⟩
  have hinner_d : ∀ (yd : α_d → Fin n),
      mean P_r (fun yr => mean P_us (fun us => mean P_suf (fun st_suf =>
        let A := patchDFA D.val.1 (freshDomain D) (overrideY U_k Y_bg (eU.symm (yd, yr)))
        let r_k := localOneStep D A (true, us) S_k U_k
        let r_suf := stepsRun D A (B_macro n - k - 1) st_suf r_k.1 r_k.2.1
        (((F_det \ r_k.2.2.2).filter (fun v =>
          E (A true v) ((List.ofFn r_k.2.2.1 ++ r_suf.2.2.1).take d))).card : ℝ)))) =
      ∑ v ∈ F_det, mean P_us (fun us =>
        if hv : v ∈ F_det then
          if v ∉ stepKWinners D S_k U_k hUk yd then
            tailExpect E d (yd ⟨⟨⟨v, (hv_props v hv).1⟩, (hv_props v hv).2.1⟩, (hv_props v hv).2.2⟩)
              (List.ofFn (stepKWord D S_k U_k hUk yd us))
          else 0
        else 0) := by
    intro yd
    let Y_bg1 : (freshDomain D) → Fin n := fun v =>
      if hv : v.1 ∉ U_k then if hv' : v.1 ∈ U1 then yd ⟨⟨v, hv⟩, hv'⟩ else Y_bg v else Y_bg v
    have hY_eq : ∀ yr, overrideY U_k Y_bg (eU.symm (yd, yr)) = overrideY U1 Y_bg1 (eFun yr) := by
      intro yr; funext v
      by_cases hv : v.1 ∉ U_k
      · by_cases hv' : v.1 ∈ U1
        · simp only [overrideY, hv, hv', ↓reduceDIte, not_true_eq_false, Y_bg1]
          exact heU1 yd yr ⟨v, hv⟩ hv'
        · simp only [overrideY, hv, hv', ↓reduceDIte, not_false_eq_true, eFun, Equiv.arrowCongr,
            Equiv.coe_fn_mk, eRest]
          exact heU2 yd yr ⟨v, hv⟩ hv'
      · have hv' : v.1 ∈ U1 := hUk_sub (not_not.mp hv)
        simp [overrideY, hv, hv', Y_bg1]
    have hS1_eq : ∀ yr, S_k.image (patchDFA D.val.1 (freshDomain D) (overrideY U_k Y_bg (eU.symm (yd, yr))) true) =
        S_k.image (patchDFA D.val.1 (freshDomain D) Y_bg1 true) := by
      intro yr; apply Finset.image_congr; intro x hx
      rw [hY_eq yr]; simp only [patchDFA, Bool.true_eq_false, ↓reduceIte]
      split_ifs with hxR
      · have hxU1 : x ∈ U1 :=
          Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, (Finset.mem_filter.mp hxR).2.1⟩)
        simp [overrideY, hxU1]
      · rfl
    have hrk_eq : ∀ yr us,
        let A := patchDFA D.val.1 (freshDomain D) (overrideY U_k Y_bg (eU.symm (yd, yr)))
        let r_k := localOneStep D A (true, us) S_k U_k
        r_k.2.2.1 = stepKWord D S_k U_k hUk yd us ∧ r_k.2.2.2 = stepKWinners D S_k U_k hUk yd ∧
        (r_k.1, r_k.2.1) = detRun (patchDFA D.val.1 (freshDomain D) (overrideY U1 Y_bg1 (eFun yr))) D.val.2.1
          (S_k.image (patchDFA D.val.1 (freshDomain D) Y_bg1 true)) U1 (List.ofFn (stepKWord D S_k U_k hUk yd us)) := by
      intro yr us
      have huW := localOneStep_true_eq_stepK D S_k U_k hUk yd
        (overrideY U_k Y_bg (eU.symm (yd, yr)))
        (fun x hx1 hx2 => by simp only [overrideY, hx1]; exact heU1 yd yr ⟨x, hx1⟩ hx2)
        us
      refine ⟨huW.1, huW.2, ?_⟩
      have hdet := (localOneStep_winners_spec D (patchDFA D.val.1 (freshDomain D) (overrideY U_k Y_bg (eU.symm (yd, yr))))
        (true, us) S_k U_k hUk).1
      rw [huW.1] at hdet
      simp only [detRun, ↓reduceIte] at hdet
      rw [hS1_eq yr] at hdet
      conv_rhs at hdet => rw [hY_eq yr]
      exact hdet
    have hAv_eq : ∀ yr v (hv : v ∈ F_det),
        patchDFA D.val.1 (freshDomain D) (overrideY U_k Y_bg (eU.symm (yd, yr))) true v =
        yd ⟨⟨⟨v, (hv_props v hv).1⟩, (hv_props v hv).2.1⟩, (hv_props v hv).2.2⟩ := by
      intro yr v hv
      simp only [patchDFA, Bool.true_eq_false, ↓reduceIte, (hv_props v hv).1, ↓reduceDIte,
        overrideY, (hv_props v hv).2.1]
      exact heU1 yd yr ⟨⟨v, (hv_props v hv).1⟩, (hv_props v hv).2.1⟩ (hv_props v hv).2.2
    have hcard_eq : Fintype.card {v : {v : (freshDomain D) // v.1 ∉ U_k} // v.1.1 ∉ U1} =
        Fintype.card {v : (freshDomain D) // v.1 ∉ U1} := Fintype.card_congr eRest
    have hPr_eq : ∀ G : ({v : (freshDomain D) // v.1 ∉ U1} → Fin n) → ℝ,
        mean P_r (fun yr => G (eFun yr)) =
        mean (productLaw (fun _ : {v : (freshDomain D) // v.1 ∉ U1} => unif (Ω := Fin n))) G := by
      intro G; unfold mean
      refine Finset.sum_bij (fun yr _ => eFun yr) (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => eFun.injective h)
        (fun y' _ => ⟨eFun.symm y', Finset.mem_univ _, eFun.apply_symm_apply y'⟩) ?_
      intro yr _; congr 1
      simp only [P_r, productLaw, unif, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, hcard_eq]
    have hrew1 : ∀ yr,
        mean P_us (fun us => mean P_suf (fun st_suf =>
          let A := patchDFA D.val.1 (freshDomain D) (overrideY U_k Y_bg (eU.symm (yd, yr)))
          let r_k := localOneStep D A (true, us) S_k U_k
          let r_suf := stepsRun D A (B_macro n - k - 1) st_suf r_k.1 r_k.2.1
          (((F_det \ r_k.2.2.2).filter (fun v =>
            E (A true v) ((List.ofFn r_k.2.2.1 ++ r_suf.2.2.1).take d))).card : ℝ))) =
        ∑ v ∈ F_det, mean P_us (fun us =>
          if hv : v ∈ F_det then
            if v ∉ stepKWinners D S_k U_k hUk yd then
              mean P_suf (fun st_suf =>
                let A := patchDFA D.val.1 (freshDomain D) (overrideY U1 Y_bg1 (eFun yr))
                let r := detRun A D.val.2.1 (S_k.image (patchDFA D.val.1 (freshDomain D) Y_bg1 true)) U1
                  (List.ofFn (stepKWord D S_k U_k hUk yd us))
                if E (yd ⟨⟨⟨v, (hv_props v hv).1⟩, (hv_props v hv).2.1⟩, (hv_props v hv).2.2⟩)
                    ((List.ofFn (stepKWord D S_k U_k hUk yd us) ++
                      (stepsRun D A (B_macro n - k - 1) st_suf r.1 r.2).2.2.1).take d)
                then (1 : ℝ) else 0)
            else 0
          else 0) := by
      intro yr
      rw [← FinProb.expect_sum]
      apply congrArg (mean P_us); funext us
      have hcard_sum : ∀ st_suf,
          let A := patchDFA D.val.1 (freshDomain D) (overrideY U_k Y_bg (eU.symm (yd, yr)))
          let r_k := localOneStep D A (true, us) S_k U_k
          let r_suf := stepsRun D A (B_macro n - k - 1) st_suf r_k.1 r_k.2.1
          (((F_det \ r_k.2.2.2).filter (fun v =>
            E (A true v) ((List.ofFn r_k.2.2.1 ++ r_suf.2.2.1).take d))).card : ℝ) =
          ∑ v ∈ F_det,
            if hv : v ∈ F_det then
              if v ∉ stepKWinners D S_k U_k hUk yd then
                let A1 := patchDFA D.val.1 (freshDomain D) (overrideY U1 Y_bg1 (eFun yr))
                let r := detRun A1 D.val.2.1 (S_k.image (patchDFA D.val.1 (freshDomain D) Y_bg1 true)) U1
                  (List.ofFn (stepKWord D S_k U_k hUk yd us))
                if E (yd ⟨⟨⟨v, (hv_props v hv).1⟩, (hv_props v hv).2.1⟩, (hv_props v hv).2.2⟩)
                    ((List.ofFn (stepKWord D S_k U_k hUk yd us) ++
                      (stepsRun D A1 (B_macro n - k - 1) st_suf r.1 r.2).2.2.1).take d)
                then (1 : ℝ) else 0
              else 0
            else 0 := by
        intro st_suf
        obtain ⟨hu_eq, hW_eq, hdet_eq⟩ := hrk_eq yr us
        have hr1 : (localOneStep D (patchDFA D.val.1 (freshDomain D) (overrideY U_k Y_bg (eU.symm (yd, yr)))) (true, us) S_k U_k).1 =
            (detRun (patchDFA D.val.1 (freshDomain D) (overrideY U1 Y_bg1 (eFun yr))) D.val.2.1
              (S_k.image (patchDFA D.val.1 (freshDomain D) Y_bg1 true)) U1 (List.ofFn (stepKWord D S_k U_k hUk yd us))).1 :=
          congrArg Prod.fst hdet_eq
        have hr2 : (localOneStep D (patchDFA D.val.1 (freshDomain D) (overrideY U_k Y_bg (eU.symm (yd, yr)))) (true, us) S_k U_k).2.1 =
            (detRun (patchDFA D.val.1 (freshDomain D) (overrideY U1 Y_bg1 (eFun yr))) D.val.2.1
              (S_k.image (patchDFA D.val.1 (freshDomain D) Y_bg1 true)) U1 (List.ofFn (stepKWord D S_k U_k hUk yd us))).2 :=
          congrArg Prod.snd hdet_eq
        dsimp only
        have hfilt : (F_det \ (localOneStep D (patchDFA D.val.1 (freshDomain D) (overrideY U_k Y_bg (eU.symm (yd, yr)))) (true, us) S_k U_k).2.2.2).filter (fun v =>
            E (patchDFA D.val.1 (freshDomain D) (overrideY U_k Y_bg (eU.symm (yd, yr))) true v)
              ((List.ofFn (localOneStep D (patchDFA D.val.1 (freshDomain D) (overrideY U_k Y_bg (eU.symm (yd, yr)))) (true, us) S_k U_k).2.2.1 ++
                (stepsRun D (patchDFA D.val.1 (freshDomain D) (overrideY U_k Y_bg (eU.symm (yd, yr)))) (B_macro n - k - 1) st_suf
                  (localOneStep D (patchDFA D.val.1 (freshDomain D) (overrideY U_k Y_bg (eU.symm (yd, yr)))) (true, us) S_k U_k).1
                  (localOneStep D (patchDFA D.val.1 (freshDomain D) (overrideY U_k Y_bg (eU.symm (yd, yr)))) (true, us) S_k U_k).2.1).2.2.1).take d)) =
            F_det.filter (fun v => v ∉ stepKWinners D S_k U_k hUk yd ∧
              E (patchDFA D.val.1 (freshDomain D) (overrideY U_k Y_bg (eU.symm (yd, yr))) true v)
                ((List.ofFn (stepKWord D S_k U_k hUk yd us) ++
                  (stepsRun D (patchDFA D.val.1 (freshDomain D) (overrideY U1 Y_bg1 (eFun yr))) (B_macro n - k - 1) st_suf
                    (detRun (patchDFA D.val.1 (freshDomain D) (overrideY U1 Y_bg1 (eFun yr))) D.val.2.1
                      (S_k.image (patchDFA D.val.1 (freshDomain D) Y_bg1 true)) U1 (List.ofFn (stepKWord D S_k U_k hUk yd us))).1
                    (detRun (patchDFA D.val.1 (freshDomain D) (overrideY U1 Y_bg1 (eFun yr))) D.val.2.1
                      (S_k.image (patchDFA D.val.1 (freshDomain D) Y_bg1 true)) U1 (List.ofFn (stepKWord D S_k U_k hUk yd us))).2).2.2.1).take d)) := by
          ext v
          simp only [Finset.mem_filter, Finset.mem_sdiff]
          rw [hW_eq, hu_eq, hr1, hr2, hY_eq yr]
          tauto
        rw [hfilt, Finset.card_filter, Nat.cast_sum]
        apply Finset.sum_congr rfl; intro v hv
        simp only [hv, ↓reduceDIte, hAv_eq yr v hv]
        by_cases hvn : v ∉ stepKWinners D S_k U_k hUk yd <;> simp [hvn]
      simp_rw [hcard_sum]
      rw [FinProb.expect_sum]
      apply Finset.sum_congr rfl; intro v hv
      simp only [hv, ↓reduceDIte]
      by_cases hvn : v ∉ stepKWinners D S_k U_k hUk yd
      · rw [ite_eq_left_iff.mpr (fun h => absurd hvn h)]
        apply congrArg (mean P_suf); funext st_suf
        exact ite_eq_left_iff.mpr (fun h => absurd hvn h)
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hvn)]
        trans mean P_suf (fun _ => (0 : ℝ))
        · apply congrArg (mean P_suf); funext st_suf
          exact ite_eq_right_iff.mpr (fun h => absurd h hvn)
        · exact P_suf.expect_const 0
    simp_rw [hrew1]
    rw [FinProb.expect_sum]
    apply Finset.sum_congr rfl; intro v hv
    simp only [hv, ↓reduceDIte]
    have hswap : mean P_r (fun yr => mean P_us (fun us =>
        if v ∉ stepKWinners D S_k U_k hUk yd then
          mean P_suf (fun st_suf =>
            let A := patchDFA D.val.1 (freshDomain D) (overrideY U1 Y_bg1 (eFun yr))
            let r := detRun A D.val.2.1 (S_k.image (patchDFA D.val.1 (freshDomain D) Y_bg1 true)) U1
              (List.ofFn (stepKWord D S_k U_k hUk yd us))
            if E (yd ⟨⟨⟨v, (hv_props v hv).1⟩, (hv_props v hv).2.1⟩, (hv_props v hv).2.2⟩)
                ((List.ofFn (stepKWord D S_k U_k hUk yd us) ++
                  (stepsRun D A (B_macro n - k - 1) st_suf r.1 r.2).2.2.1).take d)
            then (1 : ℝ) else 0)
        else 0)) =
        mean P_us (fun us => mean P_r (fun yr =>
          if v ∉ stepKWinners D S_k U_k hUk yd then
            mean P_suf (fun st_suf =>
              let A := patchDFA D.val.1 (freshDomain D) (overrideY U1 Y_bg1 (eFun yr))
              let r := detRun A D.val.2.1 (S_k.image (patchDFA D.val.1 (freshDomain D) Y_bg1 true)) U1
                (List.ofFn (stepKWord D S_k U_k hUk yd us))
              if E (yd ⟨⟨⟨v, (hv_props v hv).1⟩, (hv_props v hv).2.1⟩, (hv_props v hv).2.2⟩)
                  ((List.ofFn (stepKWord D S_k U_k hUk yd us) ++
                    (stepsRun D A (B_macro n - k - 1) st_suf r.1 r.2).2.2.1).take d)
              then (1 : ℝ) else 0)
          else 0)) := by
      unfold mean; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro us _; apply Finset.sum_congr rfl; intro yr _; ring
    rw [hswap]
    apply congrArg (mean P_us); funext us
    by_cases hvn : v ∉ stepKWinners D S_k U_k hUk yd
    · rw [ite_eq_left_iff.mpr (fun h => absurd hvn h)]
      have hconst_if : (fun yr => if v ∉ stepKWinners D S_k U_k hUk yd then
          mean P_suf (fun st_suf =>
            let A := patchDFA D.val.1 (freshDomain D) (overrideY U1 Y_bg1 (eFun yr))
            let r := detRun A D.val.2.1 (S_k.image (patchDFA D.val.1 (freshDomain D) Y_bg1 true)) U1
              (List.ofFn (stepKWord D S_k U_k hUk yd us))
            if E (yd ⟨⟨⟨v, (hv_props v hv).1⟩, (hv_props v hv).2.1⟩, (hv_props v hv).2.2⟩)
                ((List.ofFn (stepKWord D S_k U_k hUk yd us) ++
                  (stepsRun D A (B_macro n - k - 1) st_suf r.1 r.2).2.2.1).take d)
            then (1 : ℝ) else 0) else 0) =
          (fun yr => mean P_suf (fun st_suf =>
            let A := patchDFA D.val.1 (freshDomain D) (overrideY U1 Y_bg1 (eFun yr))
            let r := detRun A D.val.2.1 (S_k.image (patchDFA D.val.1 (freshDomain D) Y_bg1 true)) U1
              (List.ofFn (stepKWord D S_k U_k hUk yd us))
            if E (yd ⟨⟨⟨v, (hv_props v hv).1⟩, (hv_props v hv).2.1⟩, (hv_props v hv).2.2⟩)
                ((List.ofFn (stepKWord D S_k U_k hUk yd us) ++
                  (stepsRun D A (B_macro n - k - 1) st_suf r.1 r.2).2.2.1).take d)
            then (1 : ℝ) else 0)) := funext fun _ => ite_eq_left_iff.mpr (fun h => absurd hvn h)
      rw [hconst_if, hPr_eq (fun y' => mean P_suf (fun st_suf =>
        let A := patchDFA D.val.1 (freshDomain D) (overrideY U1 Y_bg1 y')
        let r := detRun A D.val.2.1 (S_k.image (patchDFA D.val.1 (freshDomain D) Y_bg1 true)) U1
          (List.ofFn (stepKWord D S_k U_k hUk yd us))
        if E (yd ⟨⟨⟨v, (hv_props v hv).1⟩, (hv_props v hv).2.1⟩, (hv_props v hv).2.2⟩)
            ((List.ofFn (stepKWord D S_k U_k hUk yd us) ++
              (stepsRun D A (B_macro n - k - 1) st_suf r.1 r.2).2.2.1).take d)
        then (1 : ℝ) else 0))]
      apply detRun_stepsRun_expect_append_take hadm D (B_macro n - k - 1)
        (List.ofFn (stepKWord D S_k U_k hUk yd us))
        (S_k.image (patchDFA D.val.1 (freshDomain D) Y_bg1 true)) U1 Y_bg1 hU1_old d
      · simp only [List.length_ofFn]
        have hLdef : batchLen n δ₀ em = L_macro n + B_macro n * (1 + dm) := rfl
        have hmul : B_macro n * (1 + dm) =
            k * (1 + dm) + (1 + dm) + (B_macro n - k - 1) * (1 + dm) := by
          have hB : B_macro n = k + 1 + (B_macro n - k - 1) := by omega
          conv_lhs => rw [hB]
          ring
        dsimp only [dm, em] at *
        omega
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hvn)]
      have hconst0 : (fun yr => if v ∉ stepKWinners D S_k U_k hUk yd then
          mean P_suf (fun st_suf =>
            let A := patchDFA D.val.1 (freshDomain D) (overrideY U1 Y_bg1 (eFun yr))
            let r := detRun A D.val.2.1 (S_k.image (patchDFA D.val.1 (freshDomain D) Y_bg1 true)) U1
              (List.ofFn (stepKWord D S_k U_k hUk yd us))
            if E (yd ⟨⟨⟨v, (hv_props v hv).1⟩, (hv_props v hv).2.1⟩, (hv_props v hv).2.2⟩)
                ((List.ofFn (stepKWord D S_k U_k hUk yd us) ++
                  (stepsRun D A (B_macro n - k - 1) st_suf r.1 r.2).2.2.1).take d)
            then (1 : ℝ) else 0) else 0) = fun _ => (0 : ℝ) :=
        funext fun _ => ite_eq_right_iff.mpr (fun h => absurd h hvn)
      rw [hconst0, FinProb.expect_const]
  simp_rw [hinner_d]
  rw [FinProb.expect_sum]
  calc ∑ v ∈ F_det, mean P_d (fun yd => mean P_us (fun us =>
          if hv : v ∈ F_det then
            if v ∉ stepKWinners D S_k U_k hUk yd then
              tailExpect E d (yd ⟨⟨⟨v, (hv_props v hv).1⟩, (hv_props v hv).2.1⟩, (hv_props v hv).2.2⟩)
                (List.ofFn (stepKWord D S_k U_k hUk yd us))
            else 0
          else 0))
      ≤ ∑ _v ∈ F_det, (Lambda2 * μ_E) := by
        apply Finset.sum_le_sum; intro v hv
        simp only [hv, ↓reduceDIte]
        exact step_k_posB_vertex_bound hadm D d E S_k U_k hUk v (hF_sub hv)
    _ = (F_det.card : ℝ) * (Lambda2 * μ_E) := by rw [Finset.sum_const, nsmul_eq_mul]
private lemma posB_nonHit_dom {n : ℕ} [NeZero n] {δ₀ : ℝ}
    (hadm : Phase2Admissible n δ₀) {m : Fin (M_epochs n)} (D : MacroGoodData n δ₀ m)
    (t τ k : ℕ) (ht_ge : L_macro n ≤ t) (ht_lt : t < τ) (hτ_le : τ ≤ batchLen n δ₀ (m.1 + 1))
    (hk : k < B_macro n) (ht_eq : t = L_macro n + k * (1 + dEpoch n δ₀ (m.1 + 1)))
    (hr0 : (t - L_macro n) % (1 + dEpoch n δ₀ (m.1 + 1)) = 0)
    (F_sub : (Bool → Fin n → Fin n) → List Bool → ℕ → Finset (Fin n))
    (hsub : ∀ Y mb,
      F_sub (patchDFA D.val.1 (freshDomain D) Y) (localWord D Y mb) t ⊆
        freshAt (patchDFA D.val.1 (freshDomain D) Y) D.val.2.1 D.val.2.2.1 D.val.2.2.2 (localWord D Y mb) t)
    (hadapt : ∀ (Y₁ Y₂ : (freshDomain D) → Fin n) (w₁ w₂ : List Bool),
      w₁.take t = w₂.take t →
      (∀ v : (freshDomain D),
        v.1 ∈ detRevAt (patchDFA D.val.1 (freshDomain D) Y₁) D.val.2.1 D.val.2.2.1 D.val.2.2.2 w₁ t → Y₁ v = Y₂ v) →
      F_sub (patchDFA D.val.1 (freshDomain D) Y₁) w₁ t = F_sub (patchDFA D.val.1 (freshDomain D) Y₂) w₂ t)
    (E : Fin n → List Bool → Prop) :
    let d := τ - (t + 1)
    let μ_E : ℝ :=
      open Classical in
      mean (unif (Ω := Fin n)) (fun y =>
        mean (bits alphaTilt alphaTilt_nonneg alphaTilt_le_one d) (fun u =>
          if E y (List.ofFn u) then (1 : ℝ) else 0))
    open Classical in
    let LHS : ℝ :=
      mean (localProb D) (fun z =>
        if ¬ isHitStepAt D z.1 z.2 t ∧ (localWord D z.1 z.2)[t]? = some true then
          ((((F_sub (patchDFA D.val.1 (freshDomain D) z.1) (localWord D z.1 z.2) t) \
              localWinners D z.1 z.2).filter (fun v =>
            E (patchDFA D.val.1 (freshDomain D) z.1 true v)
              (((localWord D z.1 z.2).drop (t + 1)).take d))).card : ℝ)
        else 0)
    LHS ≤ Lambda2 * alphaTilt *
      mean (localProb D) (fun z =>
        ((F_sub (patchDFA D.val.1 (freshDomain D) z.1) (localWord D z.1 z.2) t).card : ℝ)) * μ_E ∧
    LHS ≤ Lambda2 *
      mean (localProb D) (fun z =>
        if (localWord D z.1 z.2)[t]? = some true then
          ((F_sub (patchDFA D.val.1 (freshDomain D) z.1) (localWord D z.1 z.2) t).card : ℝ)
        else 0) * μ_E := by
  classical
  intro d μ_E LHS
  let em := m.1 + 1
  let dm := dEpoch n δ₀ em
  let rm := rEpoch n δ₀ em
  let F_sub' : (Bool → Fin n → Fin n) → List Bool → ℕ → Finset (Fin n) :=
    fun A w t' => F_sub A w t' ∩ freshAt A D.val.2.1 D.val.2.2.1 D.val.2.2.2 w t'
  have hF'_eq : ∀ Y mb,
      F_sub' (patchDFA D.val.1 (freshDomain D) Y) (localWord D Y mb) t =
      F_sub (patchDFA D.val.1 (freshDomain D) Y) (localWord D Y mb) t := fun Y mb =>
    Finset.inter_eq_left.mpr (hsub Y mb)
  have hsub' : ∀ A w, F_sub' A w t ⊆ freshAt A D.val.2.1 D.val.2.2.1 D.val.2.2.2 w t := fun _ _ =>
    Finset.inter_subset_right
  have hadapt' := inter_freshAt_adapted D t F_sub hadapt
  let eSt := (stepAux_split_at (n := n) (δ₀ := δ₀) (em := em) hk).choose
  let H₁ : Finset (Fin n) → Finset (Fin n) → List Bool → ((freshDomain D) → Fin n) →
      StepAux n δ₀ em → (Fin (B_macro n - k - 1) → StepAux n δ₀ em) → ℝ :=
    fun S_k U_k w_pre Y sa_k st_suf =>
      let A := patchDFA D.val.1 (freshDomain D) Y
      let r_k := localOneStep D A sa_k S_k U_k
      let r_suf := stepsRun D A (B_macro n - k - 1) st_suf r_k.1 r_k.2.1
      let w_full := w_pre ++ ((sa_k.1 :: List.ofFn r_k.2.2.1) ++ r_suf.2.2.1)
      if sa_k.1 = true then
        (((F_sub' A w_full t \ r_k.2.2.2).filter (fun v =>
          E (A true v) ((List.ofFn r_k.2.2.1 ++ r_suf.2.2.1).take d))).card : ℝ)
      else 0
  let H₂_uncond : Finset (Fin n) → Finset (Fin n) → List Bool → ((freshDomain D) → Fin n) →
      StepAux n δ₀ em → (Fin (B_macro n - k - 1) → StepAux n δ₀ em) → ℝ :=
    fun S_k U_k w_pre Y sa_k st_suf =>
      let A := patchDFA D.val.1 (freshDomain D) Y
      let r_k := localOneStep D A sa_k S_k U_k
      let r_suf := stepsRun D A (B_macro n - k - 1) st_suf r_k.1 r_k.2.1
      let w_full := w_pre ++ ((sa_k.1 :: List.ofFn r_k.2.2.1) ++ r_suf.2.2.1)
      Lambda2 * alphaTilt * μ_E * ((F_sub' A w_full t).card : ℝ)
  let H₂_cond : Finset (Fin n) → Finset (Fin n) → List Bool → ((freshDomain D) → Fin n) →
      StepAux n δ₀ em → (Fin (B_macro n - k - 1) → StepAux n δ₀ em) → ℝ :=
    fun S_k U_k w_pre Y sa_k st_suf =>
      let A := patchDFA D.val.1 (freshDomain D) Y
      let r_k := localOneStep D A sa_k S_k U_k
      let r_suf := stepsRun D A (B_macro n - k - 1) st_suf r_k.1 r_k.2.1
      let w_full := w_pre ++ ((sa_k.1 :: List.ofFn r_k.2.2.1) ++ r_suf.2.2.1)
      Lambda2 * μ_E * (if sa_k.1 = true then ((F_sub' A w_full t).card : ℝ) else 0)
  have hz_get : ∀ z : ((freshDomain D) → Fin n) × MacroBlockAux n δ₀ em,
      let A := patchDFA D.val.1 (freshDomain D) z.1
      let r_pad := detRun A D.val.2.1 D.val.2.2.1 D.val.2.2.2 (List.ofFn z.2.1)
      let p := eSt z.2.2
      let r_pre := stepsRun D A k p.1 r_pad.1 r_pad.2
      let r_k := localOneStep D A p.2.1 r_pre.1 r_pre.2.1
      let r_suf := stepsRun D A (B_macro n - k - 1) p.2.2 r_k.1 r_k.2.1
      (localWord D z.1 z.2)[t]? = some p.2.1.1 ∧
      (localWord D z.1 z.2).drop (t + 1) = List.ofFn r_k.2.2.1 ++ r_suf.2.2.1 := by
    intro z
    obtain ⟨hw, _, hlen, _⟩ := localWord_split_at_k D k hk z.1 z.2
    have hlen_t : (List.ofFn z.2.1 ++
        (stepsRun D (patchDFA D.val.1 (freshDomain D) z.1) k (eSt z.2.2).1
          (detRun (patchDFA D.val.1 (freshDomain D) z.1) D.val.2.1 D.val.2.2.1 D.val.2.2.2 (List.ofFn z.2.1)).1
          (detRun (patchDFA D.val.1 (freshDomain D) z.1) D.val.2.1 D.val.2.2.1 D.val.2.2.2 (List.ofFn z.2.1)).2).2.2.1).length = t :=
      hlen.trans ht_eq.symm
    refine ⟨?_, ?_⟩
    · rw [hw, List.getElem?_append_right (le_of_eq hlen_t), hlen_t, Nat.sub_self]; rfl
    · rw [hw, List.drop_append, List.drop_of_length_le (by rw [hlen_t]; exact Nat.le_succ t),
        List.nil_append, hlen_t, Nat.add_sub_cancel_left]; rfl
  have hLHS_le : LHS ≤ mean (localProb D) (fun z =>
      let A := patchDFA D.val.1 (freshDomain D) z.1
      let r_pad := detRun A D.val.2.1 D.val.2.2.1 D.val.2.2.2 (List.ofFn z.2.1)
      let p := eSt z.2.2
      let r_pre := stepsRun D A k p.1 r_pad.1 r_pad.2
      H₁ r_pre.1 r_pre.2.1 (List.ofFn z.2.1 ++ r_pre.2.2.1) z.1 p.2.1 p.2.2) := by
    dsimp only [LHS]
    apply FinProb.expect_mono; intro z
    obtain ⟨hw, hwin, _, _⟩ := localWord_split_at_k D k hk z.1 z.2
    obtain ⟨hget, hdrop⟩ := hz_get z
    have hnotpad : ¬ (t < L_macro n) := not_lt.mpr ht_ge
    have hnh : ¬ isHitStepAt D z.1 z.2 t := by
      unfold isHitStepAt; dsimp only; rw [if_neg hnotpad]
      by_cases hk' : (t - L_macro n) / (1 + dEpoch n δ₀ (m.1 + 1)) < B_macro n
      · rw [dif_pos hk']; rintro ⟨hrne, _⟩; exact hrne hr0
      · rw [dif_neg hk']; exact not_false
    dsimp only [H₁, eSt]
    rw [hget, ← hF'_eq z.1 z.2, hdrop]
    by_cases hb : (eSt z.2.2).2.1.1 = true
    · dsimp only [eSt] at hb ⊢
      simp only [hnh, not_false_eq_true, hb, and_self, ↓reduceIte]
      rw [hw, hb]
      exact Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset_filter _
        (Finset.sdiff_subset_sdiff Subset.rfl hwin)))
    · dsimp only [eSt] at hb ⊢
      simp [hb]
  have hRHS_uncond_eq :
      Lambda2 * alphaTilt *
        mean (localProb D) (fun z =>
          ((F_sub (patchDFA D.val.1 (freshDomain D) z.1) (localWord D z.1 z.2) t).card : ℝ)) * μ_E =
      mean (localProb D) (fun z =>
        let A := patchDFA D.val.1 (freshDomain D) z.1
        let r_pad := detRun A D.val.2.1 D.val.2.2.1 D.val.2.2.2 (List.ofFn z.2.1)
        let p := eSt z.2.2
        let r_pre := stepsRun D A k p.1 r_pad.1 r_pad.2
        H₂_uncond r_pre.1 r_pre.2.1 (List.ofFn z.2.1 ++ r_pre.2.2.1) z.1 p.2.1 p.2.2) := by
    have hmul : Lambda2 * alphaTilt *
        mean (localProb D) (fun z =>
          ((F_sub (patchDFA D.val.1 (freshDomain D) z.1) (localWord D z.1 z.2) t).card : ℝ)) * μ_E =
        (Lambda2 * alphaTilt * μ_E) *
        mean (localProb D) (fun z =>
          ((F_sub (patchDFA D.val.1 (freshDomain D) z.1) (localWord D z.1 z.2) t).card : ℝ)) := by ring
    rw [hmul, ← (localProb D).expect_const_mul]
    apply congrArg (mean (localProb D)); funext z
    obtain ⟨hw, _, _, _⟩ := localWord_split_at_k D k hk z.1 z.2
    dsimp only [H₂_uncond, eSt]; rw [← hF'_eq z.1 z.2, hw]
  have hRHS_cond_eq :
      Lambda2 *
        mean (localProb D) (fun z =>
          if (localWord D z.1 z.2)[t]? = some true then
            ((F_sub (patchDFA D.val.1 (freshDomain D) z.1) (localWord D z.1 z.2) t).card : ℝ)
          else 0) * μ_E =
      mean (localProb D) (fun z =>
        let A := patchDFA D.val.1 (freshDomain D) z.1
        let r_pad := detRun A D.val.2.1 D.val.2.2.1 D.val.2.2.2 (List.ofFn z.2.1)
        let p := eSt z.2.2
        let r_pre := stepsRun D A k p.1 r_pad.1 r_pad.2
        H₂_cond r_pre.1 r_pre.2.1 (List.ofFn z.2.1 ++ r_pre.2.2.1) z.1 p.2.1 p.2.2) := by
    have hmul : Lambda2 *
        mean (localProb D) (fun z =>
          if (localWord D z.1 z.2)[t]? = some true then
            ((F_sub (patchDFA D.val.1 (freshDomain D) z.1) (localWord D z.1 z.2) t).card : ℝ)
          else 0) * μ_E =
        (Lambda2 * μ_E) *
        mean (localProb D) (fun z =>
          if (localWord D z.1 z.2)[t]? = some true then
            ((F_sub (patchDFA D.val.1 (freshDomain D) z.1) (localWord D z.1 z.2) t).card : ℝ)
          else 0) := by ring
    rw [hmul, ← (localProb D).expect_const_mul]
    apply congrArg (mean (localProb D)); funext z
    obtain ⟨hw, _, _, _⟩ := localWord_split_at_k D k hk z.1 z.2
    obtain ⟨hget, _⟩ := hz_get z
    dsimp only [H₂_cond]; rw [hget, ← hF'_eq z.1 z.2, hw]
    dsimp only [eSt]
    simp only [Option.some.injEq]
  have hstep_posB : ∀ (S_k U_k : Finset (Fin n)) (w_pre : List Bool) (Y_bg : (freshDomain D) → Fin n),
      D.val.2.2.2 ⊆ U_k → w_pre.length = L_macro n + k * (1 + dm) →
      detRun (patchDFA D.val.1 (freshDomain D) Y_bg) D.val.2.1 D.val.2.2.1 D.val.2.2.2 w_pre = (S_k, U_k) →
      let P_Y := productLaw (fun _ : {v : (freshDomain D) // v.1 ∉ U_k} => unif (Ω := Fin n))
      let P_sa := stepAuxProb n δ₀ em
      let P_suf := productLaw (fun _ : Fin (B_macro n - k - 1) => stepAuxProb n δ₀ em)
      mean P_Y (fun Y_rem => mean P_sa (fun sa_k => mean P_suf (fun st_suf =>
        H₁ S_k U_k w_pre (overrideY U_k Y_bg Y_rem) sa_k st_suf))) ≤
      mean P_Y (fun Y_rem => mean P_sa (fun sa_k => mean P_suf (fun st_suf =>
        H₂_uncond S_k U_k w_pre (overrideY U_k Y_bg Y_rem) sa_k st_suf))) ∧
      mean P_Y (fun Y_rem => mean P_sa (fun sa_k => mean P_suf (fun st_suf =>
        H₁ S_k U_k w_pre (overrideY U_k Y_bg Y_rem) sa_k st_suf))) ≤
      mean P_Y (fun Y_rem => mean P_sa (fun sa_k => mean P_suf (fun st_suf =>
        H₂_cond S_k U_k w_pre (overrideY U_k Y_bg Y_rem) sa_k st_suf))) := by
    intro S_k U_k w_pre Y_bg hUk hw_pre hdet_k P_Y P_sa P_suf
    set F_det := F_sub' (patchDFA D.val.1 (freshDomain D) Y_bg) w_pre t
    have hw_len_t : w_pre.length = t := hw_pre.trans ht_eq.symm
    have hF_sub : F_det ⊆ freshRedSet D.val.2.1 S_k U_k := by
      have h1 := hsub' (patchDFA D.val.1 (freshDomain D) Y_bg) w_pre
      unfold freshAt detStateAt detRevAt at h1
      rw [List.take_of_length_le (le_of_eq hw_len_t), hdet_k] at h1
      exact h1
    have hdet_ov : ∀ Y_rem : {v : (freshDomain D) // v.1 ∉ U_k} → Fin n,
        detRun (patchDFA D.val.1 (freshDomain D) (overrideY U_k Y_bg Y_rem)) D.val.2.1 D.val.2.2.1 D.val.2.2.2 w_pre = (S_k, U_k) := by
      intro Y_rem
      rw [← hdet_k]
      exact detRun_congr_on_U_end
        (A₁ := patchDFA D.val.1 (freshDomain D) (overrideY U_k Y_bg Y_rem))
        (A₂ := patchDFA D.val.1 (freshDomain D) Y_bg)
        (funext fun _ => rfl)
        (fun v hv => by have hnotR : v ∉ (freshDomain D) := by simp [freshDomain, hv]
                        simp [patchDFA, hnotR])
        D.val.2.2.1 D.val.2.2.2 w_pre
        (fun v hv => by
          rw [hdet_k] at hv; simp only [patchDFA, Bool.true_eq_false, ↓reduceIte]
          split_ifs with hvR <;> simp [overrideY, hv])
    have hF_const : ∀ (Y_rem : {v : (freshDomain D) // v.1 ∉ U_k} → Fin n) (w_tail : List Bool),
        F_sub' (patchDFA D.val.1 (freshDomain D) (overrideY U_k Y_bg Y_rem)) (w_pre ++ w_tail) t = F_det := by
      intro Y_rem w_tail
      apply hadapt'
      · rw [List.take_left' hw_len_t, List.take_of_length_le (le_of_eq hw_len_t)]
      · intro v hv
        have hvUk : v.1 ∈ U_k := by
          unfold detRevAt at hv
          rw [List.take_left' hw_len_t, hdet_ov Y_rem] at hv
          exact hv
        simp [overrideY, hvUk]
    have h1_rew : mean P_Y (fun Y_rem => mean P_sa (fun sa_k => mean P_suf (fun st_suf =>
        H₁ S_k U_k w_pre (overrideY U_k Y_bg Y_rem) sa_k st_suf))) ≤
        Lambda2 * alphaTilt * (F_det.card : ℝ) * μ_E := by
      have heq : mean P_Y (fun Y_rem => mean P_sa (fun sa_k => mean P_suf (fun st_suf =>
          H₁ S_k U_k w_pre (overrideY U_k Y_bg Y_rem) sa_k st_suf))) =
          mean P_Y (fun Y_rem => mean P_sa (fun sa_k => mean P_suf (fun st_suf =>
            let A := patchDFA D.val.1 (freshDomain D) (overrideY U_k Y_bg Y_rem)
            let r_k := localOneStep D A sa_k S_k U_k
            let r_suf := stepsRun D A (B_macro n - k - 1) st_suf r_k.1 r_k.2.1
            if sa_k.1 = true then
              (((F_det \ r_k.2.2.2).filter (fun v =>
                E (A true v) ((List.ofFn r_k.2.2.1 ++ r_suf.2.2.1).take d))).card : ℝ)
            else 0))) := by
        apply congrArg (mean P_Y); funext Y_rem
        apply congrArg (mean P_sa); funext sa_k
        apply congrArg (mean P_suf); funext st_suf
        dsimp only [H₁]; rw [hF_const Y_rem]
      rw [heq]
      exact step_k_posB_bound hadm D k t τ hk ht_eq ht_lt hτ_le E S_k U_k Y_bg hUk F_det hF_sub
    have h2u_eq : mean P_Y (fun Y_rem => mean P_sa (fun sa_k => mean P_suf (fun st_suf =>
        H₂_uncond S_k U_k w_pre (overrideY U_k Y_bg Y_rem) sa_k st_suf))) =
        Lambda2 * alphaTilt * (F_det.card : ℝ) * μ_E := by
      have hc : ∀ Y_rem sa_k st_suf,
          H₂_uncond S_k U_k w_pre (overrideY U_k Y_bg Y_rem) sa_k st_suf =
          Lambda2 * alphaTilt * (F_det.card : ℝ) * μ_E := by
        intro Y_rem sa_k st_suf; dsimp only [H₂_uncond]; rw [hF_const Y_rem]; ring
      simp_rw [hc, FinProb.expect_const]
    have h2c_eq : mean P_Y (fun Y_rem => mean P_sa (fun sa_k => mean P_suf (fun st_suf =>
        H₂_cond S_k U_k w_pre (overrideY U_k Y_bg Y_rem) sa_k st_suf))) =
        Lambda2 * alphaTilt * (F_det.card : ℝ) * μ_E := by
      have hc : ∀ Y_rem sa_k, mean P_suf (fun st_suf =>
          H₂_cond S_k U_k w_pre (overrideY U_k Y_bg Y_rem) sa_k st_suf) =
          if sa_k.1 = true then Lambda2 * μ_E * (F_det.card : ℝ) else 0 := by
        intro Y_rem sa_k
        have hpt : ∀ st_suf, H₂_cond S_k U_k w_pre (overrideY U_k Y_bg Y_rem) sa_k st_suf =
            if sa_k.1 = true then Lambda2 * μ_E * (F_det.card : ℝ) else 0 := by
          intro st_suf; dsimp only [H₂_cond]; rw [hF_const Y_rem]; split_ifs <;> ring
        simp_rw [hpt, FinProb.expect_const]
      simp_rw [hc]
      have hsa : mean P_sa (fun sa_k =>
          if sa_k.1 = true then Lambda2 * μ_E * (F_det.card : ℝ) else 0) =
          Lambda2 * alphaTilt * (F_det.card : ℝ) * μ_E := by
        dsimp only [P_sa, stepAuxProb]; unfold mean
        rw [Fintype.sum_prod_type, Fintype.sum_bool]
        simp only [Bool.false_eq_true, ↓reduceIte, independent, coin, mul_zero,
          Finset.sum_const_zero, add_zero]
        trans (alphaTilt * (Lambda2 * μ_E * (F_det.card : ℝ))) *
            ∑ us : (Fin dm → Bool) × Fin (missSamplerDenom n dm rm),
              (independent (bits alphaTilt alphaTilt_nonneg alphaTilt_le_one dm)
                (@unif (Fin (missSamplerDenom n dm rm)) _ ⟨⟨0, missSamplerDenom_pos n dm rm⟩⟩)).val us
        · rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro us _
          simp only [independent]; ring
        · rw [FinProb.sum_one]; ring
      rw [hsa, FinProb.expect_const]
    rw [h2u_eq, h2c_eq]
    exact ⟨h1_rew, h1_rew⟩
  constructor
  · rw [hRHS_uncond_eq]
    exact le_trans hLHS_le (localProb_peel_to_step_k D k hk H₁ H₂_uncond
      (fun S_k U_k w_pre Y_bg hUk hw hdet => (hstep_posB S_k U_k w_pre Y_bg hUk hw hdet).1))
  · rw [hRHS_cond_eq]
    exact le_trans hLHS_le (localProb_peel_to_step_k D k hk H₁ H₂_cond
      (fun S_k U_k w_pre Y_bg hUk hw hdet => (hstep_posB S_k U_k w_pre Y_bg hUk hw hdet).2))
private lemma wordDist_split_sum_G {n : ℕ} [NeZero n] (dm r d : ℕ) (hr1 : 1 ≤ r) (hr2 : r ≤ dm)
    (E : Fin n → List Bool → Prop) (G : List Bool → ℝ) :
    let μ_E : ℝ :=
      open Classical in
      mean (unif (Ω := Fin n)) (fun y =>
        mean (bits alphaTilt alphaTilt_nonneg alphaTilt_le_one d) (fun u =>
          if E y (List.ofFn u) then (1 : ℝ) else 0))
    let S_G : ℝ :=
      ∑ u_pre : Fin (r - 1) → Bool, wordProbAlpha alphaTilt (List.ofFn u_pre) * G (List.ofFn u_pre)
    open Classical in
    (∑ u : Fin dm → Bool,
      (if u ⟨r - 1, by omega⟩ = true then
        wordProbAlpha alphaTilt (List.ofFn u) *
          (G ((List.ofFn u).take (r - 1)) *
            mean (unif (Ω := Fin n)) (fun y => tailExpect E d y ((List.ofFn u).drop r)))
      else 0)) = alphaTilt * μ_E * S_G ∧
    (∑ u : Fin dm → Bool,
      wordProbAlpha alphaTilt (List.ofFn u) * G ((List.ofFn u).take (r - 1))) = S_G ∧
    (∑ u : Fin dm → Bool,
      (if u ⟨r - 1, by omega⟩ = true then
        wordProbAlpha alphaTilt (List.ofFn u) * G ((List.ofFn u).take (r - 1))
      else 0)) = alphaTilt * S_G := by
  classical
  intro μ_E S_G
  have ht_lt : r - 1 < dm := by omega
  obtain ⟨e, hew, hewt⟩ := wordDist_split_at (N := dm) (t := r - 1) ht_lt
  have htake : ∀ u : Fin dm → Bool, (List.ofFn u).take (r - 1) = List.ofFn (e u).1 := by
    intro u; rw [hew u, List.take_left' (by simp)]
  have hbit : ∀ u : Fin dm → Bool, u ⟨r - 1, ht_lt⟩ = (e u).2.1 := by
    intro u
    have h1 := hew u
    have hlen : (List.ofFn (e u).1).length = r - 1 := List.length_ofFn
    have hlt1 : r - 1 < (List.ofFn u).length := by simp only [List.length_ofFn]; exact ht_lt
    have hget : (List.ofFn u)[r - 1]'hlt1 =
        (List.ofFn (e u).1 ++ ((e u).2.1 :: List.ofFn (e u).2.2))[r - 1]'(by rw [← h1]; exact hlt1) := by
      simp only [h1]
    rw [List.getElem_ofFn] at hget
    rw [List.getElem_append_right (by omega)] at hget
    simp only [hlen, Nat.sub_self, List.getElem_cons_zero] at hget
    exact hget
  have hdrop : ∀ u : Fin dm → Bool, (List.ofFn u).drop r = List.ofFn (e u).2.2 := by
    intro u
    rw [hew u, List.drop_append]
    have hlen : (List.ofFn (e u).1).length = r - 1 := List.length_ofFn
    have h1 : (List.ofFn (e u).1).drop r = [] := List.drop_of_length_le (by omega)
    rw [h1, List.nil_append, hlen]
    have hrsub : r - (r - 1) = 1 := by omega
    rw [hrsub]; rfl
  have hbern : (coin alphaTilt alphaTilt_nonneg alphaTilt_le_one).val true = alphaTilt := by
    simp [coin]
  have hsuf_tail : ∑ u_suf : Fin (dm - (r - 1) - 1) → Bool,
      (bits alphaTilt alphaTilt_nonneg alphaTilt_le_one (dm - (r - 1) - 1)).val u_suf *
        mean (unif (Ω := Fin n)) (fun y => tailExpect E d y (List.ofFn u_suf)) = μ_E := by
    unfold mean
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro y _
    have htail := wordDist_expect_tailExpect E d (dm - (r - 1) - 1) y
    unfold mean at htail
    trans (unif (Ω := Fin n)).val y *
        ∑ u_suf : Fin (dm - (r - 1) - 1) → Bool,
          (bits alphaTilt alphaTilt_nonneg alphaTilt_le_one (dm - (r - 1) - 1)).val u_suf *
            tailExpect E d y (List.ofFn u_suf)
    · rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro u_suf _; ring
    · rw [htail]; rfl
  refine ⟨?_, ?_, ?_⟩
  ·
    simp_rw [wordProbAlpha_eq_wordDist_weight, hbit, htake, hdrop, hewt]
    rw [← Equiv.sum_comp e.symm]
    simp_rw [e.apply_symm_apply]
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [Bool.false_eq_true, ↓reduceIte, Finset.sum_const_zero, add_zero, hbern]
    trans (∑ u_pre : Fin (r - 1) → Bool,
        (bits alphaTilt alphaTilt_nonneg alphaTilt_le_one (r - 1)).val u_pre *
          G (List.ofFn u_pre)) *
        (alphaTilt * ∑ u_suf : Fin (dm - (r - 1) - 1) → Bool,
          (bits alphaTilt alphaTilt_nonneg alphaTilt_le_one (dm - (r - 1) - 1)).val u_suf *
            mean (unif (Ω := Fin n)) (fun y => tailExpect E d y (List.ofFn u_suf)))
    · rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro u_pre _
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro u_suf _
      ring
    · rw [hsuf_tail]
      have hSG : S_G = ∑ u_pre : Fin (r - 1) → Bool,
          (bits alphaTilt alphaTilt_nonneg alphaTilt_le_one (r - 1)).val u_pre *
            G (List.ofFn u_pre) := by
        dsimp only [S_G]; simp_rw [wordProbAlpha_eq_wordDist_weight]
      rw [← hSG]; ring
  ·
    simp_rw [wordProbAlpha_eq_wordDist_weight, htake, hewt]
    rw [← Equiv.sum_comp e.symm]
    simp_rw [e.apply_symm_apply]
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    have hSG : S_G = ∑ u_pre : Fin (r - 1) → Bool,
        (bits alphaTilt alphaTilt_nonneg alphaTilt_le_one (r - 1)).val u_pre *
          G (List.ofFn u_pre) := by
      dsimp only [S_G]; simp_rw [wordProbAlpha_eq_wordDist_weight]
    rw [hSG]
    apply Finset.sum_congr rfl; intro u_pre _
    trans ((bits alphaTilt alphaTilt_nonneg alphaTilt_le_one (r - 1)).val u_pre *
        G (List.ofFn u_pre)) *
        ((∑ b : Bool, (coin alphaTilt alphaTilt_nonneg alphaTilt_le_one).val b) *
         (∑ u_suf : Fin (dm - (r - 1) - 1) → Bool,
           (bits alphaTilt alphaTilt_nonneg alphaTilt_le_one (dm - (r - 1) - 1)).val u_suf))
    · rw [Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro b _
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro u_suf _; ring
    · rw [FinProb.sum_one, FinProb.sum_one, mul_one, mul_one]
  ·
    simp_rw [wordProbAlpha_eq_wordDist_weight, hbit, htake, hewt]
    rw [← Equiv.sum_comp e.symm]
    simp_rw [e.apply_symm_apply]
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [Bool.false_eq_true, ↓reduceIte, Finset.sum_const_zero, add_zero, hbern]
    have hSG : S_G = ∑ u_pre : Fin (r - 1) → Bool,
        (bits alphaTilt alphaTilt_nonneg alphaTilt_le_one (r - 1)).val u_pre *
          G (List.ofFn u_pre) := by
      dsimp only [S_G]; simp_rw [wordProbAlpha_eq_wordDist_weight]
    rw [hSG, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro u_pre _
    trans (alphaTilt * ((bits alphaTilt alphaTilt_nonneg alphaTilt_le_one (r - 1)).val u_pre *
        G (List.ofFn u_pre))) *
        (∑ u_suf : Fin (dm - (r - 1) - 1) → Bool,
          (bits alphaTilt alphaTilt_nonneg alphaTilt_le_one (dm - (r - 1) - 1)).val u_suf)
    · rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro u_suf _; ring
    · rw [FinProb.sum_one, mul_one]
private lemma posC_q_dom {n : ℕ} [NeZero n] (dm r d : ℕ) (hr1 : 1 ≤ r) (hr2 : r ≤ dm)
    (E : Fin n → List Bool → Prop) (G : List Bool → ℝ) (hG_nn : ∀ w, 0 ≤ G w)
    (q : (Fin dm → Bool) → ℝ) (c_lo c_hi : ℝ)
    (_hc_lo_nn : 0 ≤ c_lo) (hc_rel : c_hi ≤ Lambda2 * c_lo)
    (hq : ∀ u : Fin dm → Bool,
      c_lo * wordProbAlpha alphaTilt (List.ofFn u) ≤ q u ∧
      q u ≤ c_hi * wordProbAlpha alphaTilt (List.ofFn u)) :
    let μ_E : ℝ :=
      open Classical in
      mean (unif (Ω := Fin n)) (fun y =>
        mean (bits alphaTilt alphaTilt_nonneg alphaTilt_le_one d) (fun u =>
          if E y (List.ofFn u) then (1 : ℝ) else 0))
    open Classical in
    (∑ u : Fin dm → Bool,
      (if u ⟨r - 1, by omega⟩ = true then
        q u * (G ((List.ofFn u).take (r - 1)) *
          mean (unif (Ω := Fin n)) (fun y => tailExpect E d y ((List.ofFn u).drop r)))
      else 0)) ≤
      Lambda2 * alphaTilt * μ_E *
        ∑ u : Fin dm → Bool, q u * G ((List.ofFn u).take (r - 1)) ∧
    (∑ u : Fin dm → Bool,
      (if u ⟨r - 1, by omega⟩ = true then
        q u * (G ((List.ofFn u).take (r - 1)) *
          mean (unif (Ω := Fin n)) (fun y => tailExpect E d y ((List.ofFn u).drop r)))
      else 0)) ≤
      Lambda2 * μ_E *
        ∑ u : Fin dm → Bool,
          (if u ⟨r - 1, by omega⟩ = true then q u * G ((List.ofFn u).take (r - 1)) else 0) := by
  classical
  intro μ_E
  obtain ⟨h1, h2, h3⟩ := wordDist_split_sum_G dm r d hr1 hr2 E G
  set S_G : ℝ :=
    ∑ u_pre : Fin (r - 1) → Bool, wordProbAlpha alphaTilt (List.ofFn u_pre) * G (List.ofFn u_pre)
  have hSG_nn : 0 ≤ S_G := Finset.sum_nonneg fun u_pre _ =>
    mul_nonneg (by rw [wordProbAlpha_eq_wordDist_weight]; exact FinProb.nonneg _ _) (hG_nn _)
  have hμ_nn : 0 ≤ μ_E := muE_nonneg d E
  have hα_nn : 0 ≤ alphaTilt := alphaTilt_nonneg
  have hL2_nn : 0 ≤ Lambda2 := Lambda2_nonneg
  have hLHS_le :
      (∑ u : Fin dm → Bool,
        (if u ⟨r - 1, by omega⟩ = true then
          q u * (G ((List.ofFn u).take (r - 1)) *
            mean (unif (Ω := Fin n)) (fun y => tailExpect E d y ((List.ofFn u).drop r)))
        else 0)) ≤
      c_hi * (alphaTilt * μ_E * S_G) := by
    calc (∑ u : Fin dm → Bool,
            (if u ⟨r - 1, by omega⟩ = true then
              q u * (G ((List.ofFn u).take (r - 1)) *
                mean (unif (Ω := Fin n)) (fun y => tailExpect E d y ((List.ofFn u).drop r)))
            else 0))
        ≤ ∑ u : Fin dm → Bool,
            (if u ⟨r - 1, by omega⟩ = true then
              (c_hi * wordProbAlpha alphaTilt (List.ofFn u)) *
                (G ((List.ofFn u).take (r - 1)) *
                  mean (unif (Ω := Fin n)) (fun y => tailExpect E d y ((List.ofFn u).drop r)))
            else 0) := by
          apply Finset.sum_le_sum; intro u _
          split_ifs
          · apply mul_le_mul_of_nonneg_right (hq u).2
            exact mul_nonneg (hG_nn _) (expect_nonneg _ _ fun y => tailExpect_nonneg E d y _)
          · exact le_rfl
      _ = c_hi * ∑ u : Fin dm → Bool,
            (if u ⟨r - 1, by omega⟩ = true then
              wordProbAlpha alphaTilt (List.ofFn u) *
                (G ((List.ofFn u).take (r - 1)) *
                  mean (unif (Ω := Fin n)) (fun y => tailExpect E d y ((List.ofFn u).drop r)))
            else 0) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro u _
          split_ifs <;> ring
      _ = c_hi * (alphaTilt * μ_E * S_G) := by rw [h1]
  have hmid : c_hi * (alphaTilt * μ_E * S_G) ≤ (Lambda2 * c_lo) * (alphaTilt * μ_E * S_G) :=
    mul_le_mul_of_nonneg_right hc_rel (by positivity)
  have hR_uncond : c_lo * S_G ≤ ∑ u : Fin dm → Bool, q u * G ((List.ofFn u).take (r - 1)) := by
    calc c_lo * S_G
        = c_lo * ∑ u : Fin dm → Bool,
            wordProbAlpha alphaTilt (List.ofFn u) * G ((List.ofFn u).take (r - 1)) := by rw [h2]
      _ = ∑ u : Fin dm → Bool,
            (c_lo * wordProbAlpha alphaTilt (List.ofFn u)) * G ((List.ofFn u).take (r - 1)) := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro u _; ring
      _ ≤ ∑ u : Fin dm → Bool, q u * G ((List.ofFn u).take (r - 1)) := by
          apply Finset.sum_le_sum; intro u _
          exact mul_le_mul_of_nonneg_right (hq u).1 (hG_nn _)
  have hR_cond : c_lo * (alphaTilt * S_G) ≤
      ∑ u : Fin dm → Bool,
        (if u ⟨r - 1, by omega⟩ = true then q u * G ((List.ofFn u).take (r - 1)) else 0) := by
    calc c_lo * (alphaTilt * S_G)
        = c_lo * ∑ u : Fin dm → Bool,
            (if u ⟨r - 1, by omega⟩ = true then
              wordProbAlpha alphaTilt (List.ofFn u) * G ((List.ofFn u).take (r - 1))
            else 0) := by rw [h3]
      _ = ∑ u : Fin dm → Bool,
            (if u ⟨r - 1, by omega⟩ = true then
              (c_lo * wordProbAlpha alphaTilt (List.ofFn u)) * G ((List.ofFn u).take (r - 1))
            else 0) := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro u _; split_ifs <;> ring
      _ ≤ ∑ u : Fin dm → Bool,
            (if u ⟨r - 1, by omega⟩ = true then q u * G ((List.ofFn u).take (r - 1)) else 0) := by
          apply Finset.sum_le_sum; intro u _
          split_ifs
          · exact mul_le_mul_of_nonneg_right (hq u).1 (hG_nn _)
          · exact le_rfl
  constructor
  · calc _ ≤ (Lambda2 * c_lo) * (alphaTilt * μ_E * S_G) := le_trans hLHS_le hmid
      _ = (Lambda2 * alphaTilt * μ_E) * (c_lo * S_G) := by ring
      _ ≤ (Lambda2 * alphaTilt * μ_E) * ∑ u : Fin dm → Bool, q u * G ((List.ofFn u).take (r - 1)) :=
          mul_le_mul_of_nonneg_left hR_uncond (by positivity)
  · calc _ ≤ (Lambda2 * c_lo) * (alphaTilt * μ_E * S_G) := le_trans hLHS_le hmid
      _ = (Lambda2 * μ_E) * (c_lo * (alphaTilt * S_G)) := by ring
      _ ≤ (Lambda2 * μ_E) * ∑ u : Fin dm → Bool,
            (if u ⟨r - 1, by omega⟩ = true then q u * G ((List.ofFn u).take (r - 1)) else 0) :=
          mul_le_mul_of_nonneg_left hR_cond (by positivity)
private lemma posC_fixed_S1_dom {n : ℕ} [NeZero n] {δ₀ : ℝ}
    (hadm : Phase2Admissible n δ₀) {m : Fin (M_epochs n)} (D : MacroGoodData n δ₀ m)
    (k r t τ : ℕ) (hk : k < B_macro n) (hr1 : 1 ≤ r) (hr2 : r ≤ dEpoch n δ₀ (m.1 + 1))
    (ht_eq : t = L_macro n + k * (1 + dEpoch n δ₀ (m.1 + 1)) + r)
    (ht_lt : t < τ) (hτ_le : τ ≤ batchLen n δ₀ (m.1 + 1))
    (F_sub' : (Bool → Fin n → Fin n) → List Bool → ℕ → Finset (Fin n))
    (hsub' : ∀ A w, F_sub' A w t ⊆ freshAt A D.val.2.1 D.val.2.2.1 D.val.2.2.2 w t)
    (hadapt' : ∀ (Y₁ Y₂ : (freshDomain D) → Fin n) (w₁ w₂ : List Bool),
      w₁.take t = w₂.take t →
      (∀ v : (freshDomain D),
        v.1 ∈ detRevAt (patchDFA D.val.1 (freshDomain D) Y₁) D.val.2.1 D.val.2.2.1 D.val.2.2.2 w₁ t → Y₁ v = Y₂ v) →
      F_sub' (patchDFA D.val.1 (freshDomain D) Y₁) w₁ t = F_sub' (patchDFA D.val.1 (freshDomain D) Y₂) w₂ t)
    (E : Fin n → List Bool → Prop)
    (S1 U1 : Finset (Fin n)) (w_pre1 : List Bool) (Y_bg1 : (freshDomain D) → Fin n)
    (hU1 : D.val.2.2.2 ⊆ U1)
    (hw_pre1 : w_pre1.length = L_macro n + k * (1 + dEpoch n δ₀ (m.1 + 1)) + 1)
    (hdet1 : detRun (patchDFA D.val.1 (freshDomain D) Y_bg1) D.val.2.1 D.val.2.2.1 D.val.2.2.2 w_pre1 = (S1, U1))
    (q : (Fin (dEpoch n δ₀ (m.1 + 1)) → Bool) → ℝ) (c_lo c_hi : ℝ)
    (hc_lo_nn : 0 ≤ c_lo) (hc_rel : c_hi ≤ Lambda2 * c_lo)
    (hq : ∀ u : Fin (dEpoch n δ₀ (m.1 + 1)) → Bool,
      c_lo * wordProbAlpha alphaTilt (List.ofFn u) ≤ q u ∧
      q u ≤ c_hi * wordProbAlpha alphaTilt (List.ofFn u)) :
    let d := τ - (t + 1)
    let em := m.1 + 1
    let dm := dEpoch n δ₀ em
    let μ_E : ℝ :=
      open Classical in
      mean (unif (Ω := Fin n)) (fun y =>
        mean (bits alphaTilt alphaTilt_nonneg alphaTilt_le_one d) (fun u =>
          if E y (List.ofFn u) then (1 : ℝ) else 0))
    let P_Y1 := productLaw (fun _ : {v : (freshDomain D) // v.1 ∉ U1} => unif (Ω := Fin n))
    let P_suf := productLaw (fun _ : Fin (B_macro n - k - 1) => stepAuxProb n δ₀ em)
    open Classical in
    (∑ u : Fin dm → Bool, q u * mean P_Y1 (fun Y_rem1 => mean P_suf (fun st_suf =>
      let Y := overrideY U1 Y_bg1 Y_rem1
      let A := patchDFA D.val.1 (freshDomain D) Y
      let r_end := detRun A D.val.2.1 D.val.2.2.1 D.val.2.2.2 (w_pre1 ++ List.ofFn u)
      let w_full := w_pre1 ++ (List.ofFn u ++ (stepsRun D A (B_macro n - k - 1) st_suf r_end.1 r_end.2).2.2.1)
      if w_full[t]? = some true then
        (((F_sub' A w_full t).filter (fun v => E (A true v) ((w_full.drop (t + 1)).take d))).card : ℝ)
      else 0))) ≤
      Lambda2 * alphaTilt * μ_E *
        ∑ u : Fin dm → Bool, q u * mean P_Y1 (fun Y_rem1 => mean P_suf (fun st_suf =>
          let Y := overrideY U1 Y_bg1 Y_rem1
          let A := patchDFA D.val.1 (freshDomain D) Y
          let r_end := detRun A D.val.2.1 D.val.2.2.1 D.val.2.2.2 (w_pre1 ++ List.ofFn u)
          let w_full := w_pre1 ++ (List.ofFn u ++ (stepsRun D A (B_macro n - k - 1) st_suf r_end.1 r_end.2).2.2.1)
          ((F_sub' A w_full t).card : ℝ))) ∧
    (∑ u : Fin dm → Bool, q u * mean P_Y1 (fun Y_rem1 => mean P_suf (fun st_suf =>
      let Y := overrideY U1 Y_bg1 Y_rem1
      let A := patchDFA D.val.1 (freshDomain D) Y
      let r_end := detRun A D.val.2.1 D.val.2.2.1 D.val.2.2.2 (w_pre1 ++ List.ofFn u)
      let w_full := w_pre1 ++ (List.ofFn u ++ (stepsRun D A (B_macro n - k - 1) st_suf r_end.1 r_end.2).2.2.1)
      if w_full[t]? = some true then
        (((F_sub' A w_full t).filter (fun v => E (A true v) ((w_full.drop (t + 1)).take d))).card : ℝ)
      else 0))) ≤
      Lambda2 * μ_E *
        ∑ u : Fin dm → Bool, q u * mean P_Y1 (fun Y_rem1 => mean P_suf (fun st_suf =>
          let Y := overrideY U1 Y_bg1 Y_rem1
          let A := patchDFA D.val.1 (freshDomain D) Y
          let r_end := detRun A D.val.2.1 D.val.2.2.1 D.val.2.2.2 (w_pre1 ++ List.ofFn u)
          let w_full := w_pre1 ++ (List.ofFn u ++ (stepsRun D A (B_macro n - k - 1) st_suf r_end.1 r_end.2).2.2.1)
          if w_full[t]? = some true then ((F_sub' A w_full t).card : ℝ) else 0)) := by
  classical
  intro d em dm μ_E P_Y1 P_suf
  have hr2_dm : r ≤ dm := hr2
  have hr_lt_dm : r - 1 < dm := by omega
  let G : List Bool → ℝ := fun u_pre =>
    mean P_Y1 (fun Y_rem1 =>
      ((F_sub' (patchDFA D.val.1 (freshDomain D) (overrideY U1 Y_bg1 Y_rem1)) (w_pre1 ++ u_pre) t).card : ℝ))
  have hG_nn : ∀ w, 0 ≤ G w := fun w => expect_nonneg _ _ fun _ => Nat.cast_nonneg _
  have hget_t : ∀ (u : Fin dm → Bool) (w_tail : List Bool),
      (w_pre1 ++ (List.ofFn u ++ w_tail))[t]? = some (u ⟨r - 1, hr_lt_dm⟩) := by
    intro u w_tail
    have hge : w_pre1.length ≤ t := by omega
    rw [List.getElem?_append_right hge]
    have hsub : t - w_pre1.length = r - 1 := by omega
    rw [hsub]
    have hlt : r - 1 < (List.ofFn u).length := by simp only [List.length_ofFn]; exact hr_lt_dm
    rw [List.getElem?_append_left hlt, List.getElem?_eq_getElem hlt, List.getElem_ofFn]
  have hF_const : ∀ (u : Fin dm → Bool) (Y_rem1 : {v : (freshDomain D) // v.1 ∉ U1} → Fin n) (w_tail : List Bool),
      F_sub' (patchDFA D.val.1 (freshDomain D) (overrideY U1 Y_bg1 Y_rem1)) (w_pre1 ++ (List.ofFn u ++ w_tail)) t =
      F_sub' (patchDFA D.val.1 (freshDomain D) (overrideY U1 Y_bg1 Y_rem1)) (w_pre1 ++ (List.ofFn u).take (r - 1)) t := by
    intro u Y_rem1 w_tail
    apply hadapt'
    · have hlen_take : (w_pre1 ++ (List.ofFn u).take (r - 1)).length = t := by
        rw [List.length_append, List.length_take, List.length_ofFn, hw_pre1]; omega
      rw [List.take_of_length_le (le_of_eq hlen_take), List.take_append]
      rw [List.take_of_length_le (by omega : w_pre1.length ≤ t)]
      congr 1
      have hsub : t - w_pre1.length = r - 1 := by omega
      rw [hsub, List.take_append_of_le_length (by simp only [List.length_ofFn]; omega)]
    · intro _ _; rfl
  have hsub_u : ∀ (u : Fin dm → Bool) (S_t U_t : Finset (Fin n)) (Y_bg_t : (freshDomain D) → Fin n),
      D.val.2.2.2 ⊆ U_t →
      detRun (patchDFA D.val.1 (freshDomain D) Y_bg_t) D.val.2.1 D.val.2.2.1 D.val.2.2.2 (w_pre1 ++ (List.ofFn u).take (r - 1)) = (S_t, U_t) →
      F_sub' (patchDFA D.val.1 (freshDomain D) Y_bg_t) (w_pre1 ++ (List.ofFn u).take (r - 1)) t ⊆
        freshRedSet D.val.2.1 S_t U_t := by
    intro u S_t U_t Y_bg_t _ hdet_t
    have h1 := hsub' (patchDFA D.val.1 (freshDomain D) Y_bg_t) (w_pre1 ++ (List.ofFn u).take (r - 1))
    unfold freshAt detStateAt detRevAt at h1
    have hlen_t : (w_pre1 ++ (List.ofFn u).take (r - 1)).length = t := by
      rw [List.length_append, List.length_take, List.length_ofFn, hw_pre1]; omega
    rw [List.take_of_length_le (le_of_eq hlen_t), hdet_t] at h1
    exact h1
  have hLHS_eq :
      (∑ u : Fin dm → Bool, q u * mean P_Y1 (fun Y_rem1 => mean P_suf (fun st_suf =>
        let Y := overrideY U1 Y_bg1 Y_rem1
        let A := patchDFA D.val.1 (freshDomain D) Y
        let r_end := detRun A D.val.2.1 D.val.2.2.1 D.val.2.2.2 (w_pre1 ++ List.ofFn u)
        let w_full := w_pre1 ++ (List.ofFn u ++ (stepsRun D A (B_macro n - k - 1) st_suf r_end.1 r_end.2).2.2.1)
        if w_full[t]? = some true then
          (((F_sub' A w_full t).filter (fun v => E (A true v) ((w_full.drop (t + 1)).take d))).card : ℝ)
        else 0))) =
      ∑ u : Fin dm → Bool,
        (if u ⟨r - 1, hr_lt_dm⟩ = true then
          q u * (G ((List.ofFn u).take (r - 1)) *
            mean (unif (Ω := Fin n)) (fun y => tailExpect E d y ((List.ofFn u).drop r)))
        else 0) := by
    apply Finset.sum_congr rfl; intro u _
    simp_rw [hget_t u]
    by_cases hub : u ⟨r - 1, hr_lt_dm⟩ = true
    · simp only [hub, ↓reduceIte]
      congr 1
      exact posC_fixed_u_eval hadm D k r t τ hk hr1 hr2 ht_eq ht_lt hτ_le
        F_sub' hadapt' E S1 U1 w_pre1 Y_bg1 hU1 hw_pre1 hdet1 u hub (hsub_u u)
    · simp [hub, FinProb.expect_const]
  have hR_uncond_eq :
      (∑ u : Fin dm → Bool, q u * mean P_Y1 (fun Y_rem1 => mean P_suf (fun st_suf =>
        let Y := overrideY U1 Y_bg1 Y_rem1
        let A := patchDFA D.val.1 (freshDomain D) Y
        let r_end := detRun A D.val.2.1 D.val.2.2.1 D.val.2.2.2 (w_pre1 ++ List.ofFn u)
        let w_full := w_pre1 ++ (List.ofFn u ++ (stepsRun D A (B_macro n - k - 1) st_suf r_end.1 r_end.2).2.2.1)
        ((F_sub' A w_full t).card : ℝ)))) =
      ∑ u : Fin dm → Bool, q u * G ((List.ofFn u).take (r - 1)) := by
    apply Finset.sum_congr rfl; intro u _
    congr 1
    dsimp only [G]
    congr 1; funext Y_rem1
    simp_rw [hF_const u Y_rem1]
    exact FinProb.expect_const _ _
  have hR_cond_eq :
      (∑ u : Fin dm → Bool, q u * mean P_Y1 (fun Y_rem1 => mean P_suf (fun st_suf =>
        let Y := overrideY U1 Y_bg1 Y_rem1
        let A := patchDFA D.val.1 (freshDomain D) Y
        let r_end := detRun A D.val.2.1 D.val.2.2.1 D.val.2.2.2 (w_pre1 ++ List.ofFn u)
        let w_full := w_pre1 ++ (List.ofFn u ++ (stepsRun D A (B_macro n - k - 1) st_suf r_end.1 r_end.2).2.2.1)
        if w_full[t]? = some true then ((F_sub' A w_full t).card : ℝ) else 0))) =
      ∑ u : Fin dm → Bool,
        (if u ⟨r - 1, hr_lt_dm⟩ = true then q u * G ((List.ofFn u).take (r - 1)) else 0) := by
    apply Finset.sum_congr rfl; intro u _
    simp_rw [hget_t u]
    by_cases hub : u ⟨r - 1, hr_lt_dm⟩ = true
    · simp only [hub, ↓reduceIte]
      congr 1; dsimp only [G]; congr 1; funext Y_rem1
      simp_rw [hF_const u Y_rem1]
      exact FinProb.expect_const _ _
    · simp [hub, FinProb.expect_const]
  rw [hLHS_eq, hR_uncond_eq, hR_cond_eq]
  exact posC_q_dom dm r d hr1 hr2_dm E G hG_nn q c_lo c_hi hc_lo_nn hc_rel hq
set_option maxHeartbeats 1300000 in
set_option maxRecDepth 4000 in
private lemma step_k_posC_bound {n : ℕ} [NeZero n] {δ₀ : ℝ}
    (hadm : Phase2Admissible n δ₀) {m : Fin (M_epochs n)} (D : MacroGoodData n δ₀ m)
    (k r t τ : ℕ) (hk : k < B_macro n) (hr1 : 1 ≤ r) (hr2 : r ≤ dEpoch n δ₀ (m.1 + 1))
    (ht_eq : t = L_macro n + k * (1 + dEpoch n δ₀ (m.1 + 1)) + r)
    (ht_lt : t < τ) (hτ_le : τ ≤ batchLen n δ₀ (m.1 + 1))
    (F_sub' : (Bool → Fin n → Fin n) → List Bool → ℕ → Finset (Fin n))
    (hsub' : ∀ A w, F_sub' A w t ⊆ freshAt A D.val.2.1 D.val.2.2.1 D.val.2.2.2 w t)
    (hadapt' : ∀ (Y₁ Y₂ : (freshDomain D) → Fin n) (w₁ w₂ : List Bool),
      w₁.take t = w₂.take t →
      (∀ v : (freshDomain D),
        v.1 ∈ detRevAt (patchDFA D.val.1 (freshDomain D) Y₁) D.val.2.1 D.val.2.2.1 D.val.2.2.2 w₁ t → Y₁ v = Y₂ v) →
      F_sub' (patchDFA D.val.1 (freshDomain D) Y₁) w₁ t = F_sub' (patchDFA D.val.1 (freshDomain D) Y₂) w₂ t)
    (E : Fin n → List Bool → Prop) (isCond : Bool)
    (S_k U_k : Finset (Fin n)) (w_pre : List Bool) (Y_bg : (freshDomain D) → Fin n)
    (hUk : D.val.2.2.2 ⊆ U_k)
    (hw_pre : w_pre.length = L_macro n + k * (1 + dEpoch n δ₀ (m.1 + 1)))
    (hdet_k : detRun (patchDFA D.val.1 (freshDomain D) Y_bg) D.val.2.1 D.val.2.2.1 D.val.2.2.2 w_pre = (S_k, U_k)) :
    let d := τ - (t + 1)
    let em := m.1 + 1
    let μ_E : ℝ :=
      open Classical in
      mean (unif (Ω := Fin n)) (fun y =>
        mean (bits alphaTilt alphaTilt_nonneg alphaTilt_le_one d) (fun u =>
          if E y (List.ofFn u) then (1 : ℝ) else 0))
    let P_Y := productLaw (fun _ : {v : (freshDomain D) // v.1 ∉ U_k} => unif (Ω := Fin n))
    let P_sa := stepAuxProb n δ₀ em
    let P_suf := productLaw (fun _ : Fin (B_macro n - k - 1) => stepAuxProb n δ₀ em)
    open Classical in
    mean P_Y (fun Y_rem => mean P_sa (fun sa_k => mean P_suf (fun st_suf =>
      let A := patchDFA D.val.1 (freshDomain D) (overrideY U_k Y_bg Y_rem)
      let r_k := localOneStep D A sa_k S_k U_k
      let r_suf := stepsRun D A (B_macro n - k - 1) st_suf r_k.1 r_k.2.1
      let w_full := w_pre ++ ((sa_k.1 :: List.ofFn r_k.2.2.1) ++ r_suf.2.2.1)
      if ¬ r_k.2.2.2.Nonempty ∧ w_full[t]? = some true then
        (((F_sub' A w_full t).filter (fun v => E (A true v) ((w_full.drop (t + 1)).take d))).card : ℝ)
      else 0))) ≤
    mean P_Y (fun Y_rem => mean P_sa (fun sa_k => mean P_suf (fun st_suf =>
      let A := patchDFA D.val.1 (freshDomain D) (overrideY U_k Y_bg Y_rem)
      let r_k := localOneStep D A sa_k S_k U_k
      let r_suf := stepsRun D A (B_macro n - k - 1) st_suf r_k.1 r_k.2.1
      let w_full := w_pre ++ ((sa_k.1 :: List.ofFn r_k.2.2.1) ++ r_suf.2.2.1)
      if isCond then
        Lambda2 * μ_E * (if w_full[t]? = some true then ((F_sub' A w_full t).card : ℝ) else 0)
      else
        Lambda2 * alphaTilt * μ_E * ((F_sub' A w_full t).card : ℝ)))) := by
  classical
  intro d em μ_E P_Y P_sa P_suf
  let dm := dEpoch n δ₀ em
  let rm := rEpoch n δ₀ em
  let P_bit := coin alphaTilt alphaTilt_nonneg alphaTilt_le_one
  let P_us := independent (bits alphaTilt alphaTilt_nonneg alphaTilt_le_one dm)
    (@unif (Fin (missSamplerDenom n dm rm)) _ ⟨⟨0, missSamplerDenom_pos n dm rm⟩⟩)
  have hreidx_bit : ∀ (H : ({v : (freshDomain D) // v.1 ∉ U_k} → Fin n) → StepAux n δ₀ em → ℝ),
      mean P_Y (fun Y_rem => mean P_sa (fun sa_k => H Y_rem sa_k)) =
      mean P_bit (fun c => mean P_Y (fun Y_rem => mean P_us (fun us => H Y_rem (c, us)))) := by
    intro H
    dsimp only [P_sa, stepAuxProb, P_bit, P_us]
    unfold mean
    simp_rw [Fintype.sum_prod_type, independent, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro c _
    apply Finset.sum_congr rfl; intro Y_rem _
    apply Finset.sum_congr rfl; intro u _
    apply Finset.sum_congr rfl; intro s _
    ring
  rw [hreidx_bit, hreidx_bit]
  apply FinProb.expect_mono; intro c
  have hswap_Y_us : ∀ {β : Type} [Fintype β] (P1 : FinProb β)
      (H : β → (Fin dm → Bool) × Fin (missSamplerDenom n dm rm) → ℝ),
      mean P1 (fun y => mean P_us (fun us => H y us)) =
      mean P_us (fun us => mean P1 (fun y => H y us)) := by
    intro β _ P1 H
    unfold mean; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro us _; apply Finset.sum_congr rfl; intro y _; ring
  have hus_word : ∀ (f : (Fin dm → Bool) → ℝ),
      mean P_us (fun us => f us.1) = ∑ u : Fin dm → Bool, wordProbAlpha alphaTilt (List.ofFn u) * f u := by
    intro f
    dsimp only [P_us]; unfold mean
    rw [Fintype.sum_prod_type]; simp_rw [independent]
    apply Finset.sum_congr rfl; intro u _
    rw [wordProbAlpha_eq_wordDist_weight]
    trans ((bits alphaTilt alphaTilt_nonneg alphaTilt_le_one dm).val u * f u) *
        ∑ s : Fin (missSamplerDenom n dm rm),
          (@unif (Fin (missSamplerDenom n dm rm)) _ ⟨⟨0, missSamplerDenom_pos n dm rm⟩⟩).val s
    · rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro s _; ring
    · rw [FinProb.sum_one, mul_one]
  have hus_miss : ∀ (f : (Fin dm → Bool) → ℝ),
      mean P_us (fun us => f (sampleMiss (blueObs D.val.1 D.val.2.1) rm us.2)) =
        ∑ u : Fin dm → Bool, qMiss D.val.1 D.val.2.1 rm u * f u := by
    intro f
    dsimp only [P_us]; unfold mean
    rw [Fintype.sum_prod_type]; simp_rw [independent]
    trans (∑ u_w : Fin dm → Bool,
        (bits alphaTilt alphaTilt_nonneg alphaTilt_le_one dm).val u_w *
          ∑ s : Fin (missSamplerDenom n dm rm),
            (@unif (Fin (missSamplerDenom n dm rm)) _ ⟨⟨0, missSamplerDenom_pos n dm rm⟩⟩).val s *
              f (sampleMiss (blueObs D.val.1 D.val.2.1) rm s))
    · apply Finset.sum_congr rfl; intro u_w _
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro s _; ring
    · rw [← Finset.sum_mul, FinProb.sum_one, one_mul]
      exact sampleMiss_expect_eq hadm D f
  cases c
  ·
    let S1 : Finset (Fin n) := S_k.image (D.val.1 false)
    let w_pre1 : List Bool := w_pre ++ [false]
    have hw_pre1 : w_pre1.length = L_macro n + k * (1 + dm) + 1 := by simp [w_pre1, hw_pre, dm, em]
    have hdet1 : detRun (patchDFA D.val.1 (freshDomain D) Y_bg) D.val.2.1 D.val.2.2.1 D.val.2.2.2 w_pre1 = (S1, U_k) := by
      rw [detRun_append, hdet_k]; rfl
    have hrk_false : ∀ (Y_rem : {v : (freshDomain D) // v.1 ∉ U_k} → Fin n)
        (us : (Fin dm → Bool) × Fin (missSamplerDenom n dm rm)),
        let A := patchDFA D.val.1 (freshDomain D) (overrideY U_k Y_bg Y_rem)
        let r_k := localOneStep D A (false, us) S_k U_k
        r_k.2.2.1 = us.1 ∧ r_k.2.2.2 = ∅ ∧
        r_k.1 = (detRun A D.val.2.1 D.val.2.2.1 D.val.2.2.2 (w_pre1 ++ List.ofFn us.1)).1 ∧
        r_k.2.1 = (detRun A D.val.2.1 D.val.2.2.1 D.val.2.2.2 (w_pre1 ++ List.ofFn us.1)).2 := by
      intro Y_rem us
      set A := patchDFA D.val.1 (freshDomain D) (overrideY U_k Y_bg Y_rem)
      have hng : ¬ (goodBlueEvent n (D_max n δ₀) A D.val.2.1 ∧ sEpoch n δ₀ em < (S_k.card : ℝ) ∧
          rm ≤ (freshRedSet D.val.2.1 S_k U_k).card ∧ (false : Bool) = true) := by simp
      have h1 : (localOneStep D A (false, us) S_k U_k).2.2.1 = us.1 := by
        unfold localOneStep; dsimp only; rw [dif_neg hng]
      have h2 : (localOneStep D A (false, us) S_k U_k).2.2.2 = ∅ := by
        unfold localOneStep; dsimp only; rw [dif_neg hng]
      have hdet_ov : detRun A D.val.2.1 D.val.2.2.1 D.val.2.2.2 w_pre = (S_k, U_k) := by
        rw [← hdet_k]
        exact detRun_congr_on_U_end
          (A₁ := A) (A₂ := patchDFA D.val.1 (freshDomain D) Y_bg)
          (funext fun _ => rfl)
          (fun v hv => by have hnotR : v ∉ (freshDomain D) := by simp [freshDomain, hv]
                          simp [A, patchDFA, hnotR])
          D.val.2.2.1 D.val.2.2.2 w_pre
          (fun v hv => by
            rw [hdet_k] at hv; simp only [A, patchDFA, Bool.true_eq_false, ↓reduceIte]
            split_ifs with hvR <;> simp [overrideY, hv])
      have h3 := (localOneStep_winners_spec D A (false, us) S_k U_k hUk).1
      rw [h1] at h3
      have hpair : ((localOneStep D A (false, us) S_k U_k).1, (localOneStep D A (false, us) S_k U_k).2.1) =
          detRun A D.val.2.1 D.val.2.2.1 D.val.2.2.2 (w_pre1 ++ List.ofFn us.1) := by
        rw [h3, detRun_append, detRun_append, hdet_ov]; rfl
      exact ⟨h1, h2, congrArg Prod.fst hpair, congrArg Prod.snd hpair⟩
    have hL_rew : ∀ Y_rem us,
        mean P_suf (fun st_suf =>
          let A := patchDFA D.val.1 (freshDomain D) (overrideY U_k Y_bg Y_rem)
          let r_k := localOneStep D A (false, us) S_k U_k
          let r_suf := stepsRun D A (B_macro n - k - 1) st_suf r_k.1 r_k.2.1
          let w_full := w_pre ++ ((false :: List.ofFn r_k.2.2.1) ++ r_suf.2.2.1)
          if ¬ r_k.2.2.2.Nonempty ∧ w_full[t]? = some true then
            (((F_sub' A w_full t).filter (fun v => E (A true v) ((w_full.drop (t + 1)).take d))).card : ℝ)
          else 0) =
        mean P_suf (fun st_suf =>
          let Y := overrideY U_k Y_bg Y_rem
          let A := patchDFA D.val.1 (freshDomain D) Y
          let r_end := detRun A D.val.2.1 D.val.2.2.1 D.val.2.2.2 (w_pre1 ++ List.ofFn us.1)
          let w_full := w_pre1 ++ (List.ofFn us.1 ++ (stepsRun D A (B_macro n - k - 1) st_suf r_end.1 r_end.2).2.2.1)
          if w_full[t]? = some true then
            (((F_sub' A w_full t).filter (fun v => E (A true v) ((w_full.drop (t + 1)).take d))).card : ℝ)
          else 0) := by
      intro Y_rem us
      obtain ⟨hu, hW, hr1', hr2'⟩ := hrk_false Y_rem us
      apply congrArg (mean P_suf); funext st_suf
      dsimp only
      rw [hu, hW, hr1', hr2']
      have hw : w_pre ++ ((false :: List.ofFn us.1) ++
          (stepsRun D (patchDFA D.val.1 (freshDomain D) (overrideY U_k Y_bg Y_rem)) (B_macro n - k - 1) st_suf
            (detRun (patchDFA D.val.1 (freshDomain D) (overrideY U_k Y_bg Y_rem)) D.val.2.1 D.val.2.2.1 D.val.2.2.2 (w_pre1 ++ List.ofFn us.1)).1
            (detRun (patchDFA D.val.1 (freshDomain D) (overrideY U_k Y_bg Y_rem)) D.val.2.1 D.val.2.2.1 D.val.2.2.2 (w_pre1 ++ List.ofFn us.1)).2).2.2.1) =
          w_pre1 ++ (List.ofFn us.1 ++
          (stepsRun D (patchDFA D.val.1 (freshDomain D) (overrideY U_k Y_bg Y_rem)) (B_macro n - k - 1) st_suf
            (detRun (patchDFA D.val.1 (freshDomain D) (overrideY U_k Y_bg Y_rem)) D.val.2.1 D.val.2.2.1 D.val.2.2.2 (w_pre1 ++ List.ofFn us.1)).1
            (detRun (patchDFA D.val.1 (freshDomain D) (overrideY U_k Y_bg Y_rem)) D.val.2.1 D.val.2.2.1 D.val.2.2.2 (w_pre1 ++ List.ofFn us.1)).2).2.2.1) := by
        simp [w_pre1, List.append_assoc]
      rw [hw]; simp
    have hR_rew : ∀ Y_rem us,
        mean P_suf (fun st_suf =>
          let A := patchDFA D.val.1 (freshDomain D) (overrideY U_k Y_bg Y_rem)
          let r_k := localOneStep D A (false, us) S_k U_k
          let r_suf := stepsRun D A (B_macro n - k - 1) st_suf r_k.1 r_k.2.1
          let w_full := w_pre ++ ((false :: List.ofFn r_k.2.2.1) ++ r_suf.2.2.1)
          if isCond then
            Lambda2 * μ_E * (if w_full[t]? = some true then ((F_sub' A w_full t).card : ℝ) else 0)
          else
            Lambda2 * alphaTilt * μ_E * ((F_sub' A w_full t).card : ℝ)) =
        (if isCond then Lambda2 * μ_E else Lambda2 * alphaTilt * μ_E) *
        mean P_suf (fun st_suf =>
          let Y := overrideY U_k Y_bg Y_rem
          let A := patchDFA D.val.1 (freshDomain D) Y
          let r_end := detRun A D.val.2.1 D.val.2.2.1 D.val.2.2.2 (w_pre1 ++ List.ofFn us.1)
          let w_full := w_pre1 ++ (List.ofFn us.1 ++ (stepsRun D A (B_macro n - k - 1) st_suf r_end.1 r_end.2).2.2.1)
          if isCond then (if w_full[t]? = some true then ((F_sub' A w_full t).card : ℝ) else 0)
          else ((F_sub' A w_full t).card : ℝ)) := by
      intro Y_rem us
      obtain ⟨hu, _, hr1', hr2'⟩ := hrk_false Y_rem us
      rw [← P_suf.expect_const_mul]
      apply congrArg (mean P_suf); funext st_suf
      dsimp only; rw [hu, hr1', hr2']
      have hw : w_pre ++ ((false :: List.ofFn us.1) ++
          (stepsRun D (patchDFA D.val.1 (freshDomain D) (overrideY U_k Y_bg Y_rem)) (B_macro n - k - 1) st_suf
            (detRun (patchDFA D.val.1 (freshDomain D) (overrideY U_k Y_bg Y_rem)) D.val.2.1 D.val.2.2.1 D.val.2.2.2 (w_pre1 ++ List.ofFn us.1)).1
            (detRun (patchDFA D.val.1 (freshDomain D) (overrideY U_k Y_bg Y_rem)) D.val.2.1 D.val.2.2.1 D.val.2.2.2 (w_pre1 ++ List.ofFn us.1)).2).2.2.1) =
          w_pre1 ++ (List.ofFn us.1 ++
          (stepsRun D (patchDFA D.val.1 (freshDomain D) (overrideY U_k Y_bg Y_rem)) (B_macro n - k - 1) st_suf
            (detRun (patchDFA D.val.1 (freshDomain D) (overrideY U_k Y_bg Y_rem)) D.val.2.1 D.val.2.2.1 D.val.2.2.2 (w_pre1 ++ List.ofFn us.1)).1
            (detRun (patchDFA D.val.1 (freshDomain D) (overrideY U_k Y_bg Y_rem)) D.val.2.1 D.val.2.2.1 D.val.2.2.2 (w_pre1 ++ List.ofFn us.1)).2).2.2.1) := by
        simp [w_pre1, List.append_assoc]
      rw [hw]; cases isCond <;> rfl
    simp_rw [hL_rew, hR_rew]
    rw [hswap_Y_us P_Y, hswap_Y_us P_Y]
    simp_rw [P_Y.expect_const_mul]
    rw [P_us.expect_const_mul]
    let fL0 : (Fin dm → Bool) → ℝ := fun u =>
      mean P_Y (fun Y_rem1 => mean P_suf (fun st_suf =>
        let Y := overrideY U_k Y_bg Y_rem1
        let A := patchDFA D.val.1 (freshDomain D) Y
        let r_end := detRun A D.val.2.1 D.val.2.2.1 D.val.2.2.2 (w_pre1 ++ List.ofFn u)
        let w_full := w_pre1 ++ (List.ofFn u ++ (stepsRun D A (B_macro n - k - 1) st_suf r_end.1 r_end.2).2.2.1)
        if w_full[t]? = some true then
          (((F_sub' A w_full t).filter (fun v => E (A true v) ((w_full.drop (t + 1)).take d))).card : ℝ)
        else 0))
    let fR0 : (Fin dm → Bool) → ℝ := fun u =>
      mean P_Y (fun Y_rem1 => mean P_suf (fun st_suf =>
        let Y := overrideY U_k Y_bg Y_rem1
        let A := patchDFA D.val.1 (freshDomain D) Y
        let r_end := detRun A D.val.2.1 D.val.2.2.1 D.val.2.2.2 (w_pre1 ++ List.ofFn u)
        let w_full := w_pre1 ++ (List.ofFn u ++ (stepsRun D A (B_macro n - k - 1) st_suf r_end.1 r_end.2).2.2.1)
        if isCond then (if w_full[t]? = some true then ((F_sub' A w_full t).card : ℝ) else 0)
        else ((F_sub' A w_full t).card : ℝ)))
    change mean P_us (fun us => fL0 us.1) ≤
      (if isCond then Lambda2 * μ_E else Lambda2 * alphaTilt * μ_E) * mean P_us (fun us => fR0 us.1)
    rw [hus_word fL0, hus_word fR0]
    have hdom := posC_fixed_S1_dom hadm D k r t τ hk hr1 hr2 ht_eq ht_lt hτ_le
      F_sub' hsub' hadapt' E S1 U_k w_pre1 Y_bg hUk hw_pre1 hdet1
      (fun u => wordProbAlpha alphaTilt (List.ofFn u)) 1 1 zero_le_one
      (by linarith only [one_le_Lambda2]) (fun u => ⟨by simp, by simp⟩)
    cases isCond
    · simpa [fL0, fR0] using hdom.1
    · simpa [fL0, fR0] using hdom.2
  ·
    set U1 : Finset (Fin n) := U_k ∪ S_k.filter (fun x => D.val.2.1 x = false)
    have hUk_sub : U_k ⊆ U1 := Finset.subset_union_left
    have hU1_old : D.val.2.2.2 ⊆ U1 := Finset.Subset.trans hUk hUk_sub
    obtain ⟨eU, _, _, heU1, heU2, heUw⟩ :=
      pi_uniform_split_pred (α := {v : (freshDomain D) // v.1 ∉ U_k}) (n := n) (fun v => v.1.1 ∈ U1)
    let α_d := {v : {v : (freshDomain D) // v.1 ∉ U_k} // v.1.1 ∈ U1}
    let P_d := productLaw (fun _ : α_d => unif (Ω := Fin n))
    let P_r := productLaw (fun _ : {v : {v : (freshDomain D) // v.1 ∉ U_k} // v.1.1 ∉ U1} =>
      unif (Ω := Fin n))
    let eRest : {v : {v : (freshDomain D) // v.1 ∉ U_k} // v.1.1 ∉ U1} ≃ {v : (freshDomain D) // v.1 ∉ U1} :=
      { toFun := fun x => ⟨x.1.1, x.2⟩
        invFun := fun x => ⟨⟨x.1, fun h => x.2 (hUk_sub h)⟩, x.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    let eFun : ({v : {v : (freshDomain D) // v.1 ∉ U_k} // v.1.1 ∉ U1} → Fin n) ≃
        ({v : (freshDomain D) // v.1 ∉ U1} → Fin n) :=
      Equiv.arrowCongr eRest (Equiv.refl (Fin n))
    have hreidx_Y : ∀ G : ({v : (freshDomain D) // v.1 ∉ U_k} → Fin n) → ℝ,
        mean P_Y G = mean P_d (fun yd => mean P_r (fun yr => G (eU.symm (yd, yr)))) := by
      intro G; unfold mean; dsimp only; simp_rw [Finset.mul_sum]; rw [← Finset.sum_product']
      refine Finset.sum_bij (fun f _ => eU f) (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => eU.injective h)
        (fun p _ => ⟨eU.symm p, Finset.mem_univ _, eU.apply_symm_apply p⟩) ?_
      intro f _; rw [heUw f, eU.symm_apply_apply, mul_assoc]
    rw [hreidx_Y, hreidx_Y]
    apply FinProb.expect_mono; intro yd
    let Y_bg1 : (freshDomain D) → Fin n := fun v =>
      if hv : v.1 ∉ U_k then if hv' : v.1 ∈ U1 then yd ⟨⟨v, hv⟩, hv'⟩ else Y_bg v else Y_bg v
    let S1 : Finset (Fin n) := S_k.image (patchDFA D.val.1 (freshDomain D) Y_bg1 true)
    let w_pre1 : List Bool := w_pre ++ [true]
    have hw_pre1 : w_pre1.length = L_macro n + k * (1 + dm) + 1 := by simp [w_pre1, hw_pre, dm, em]
    have hdet1 : detRun (patchDFA D.val.1 (freshDomain D) Y_bg1) D.val.2.1 D.val.2.2.1 D.val.2.2.2 w_pre1 = (S1, U1) := by
      rw [detRun_append]
      have hpre : detRun (patchDFA D.val.1 (freshDomain D) Y_bg1) D.val.2.1 D.val.2.2.1 D.val.2.2.2 w_pre = (S_k, U_k) := by
        rw [← hdet_k]
        exact detRun_congr_on_U_end
          (A₁ := patchDFA D.val.1 (freshDomain D) Y_bg1) (A₂ := patchDFA D.val.1 (freshDomain D) Y_bg)
          (funext fun _ => rfl)
          (fun v hv => by have hnotR : v ∉ (freshDomain D) := by simp [freshDomain, hv]
                          simp [patchDFA, hnotR])
          D.val.2.2.1 D.val.2.2.2 w_pre
          (fun v hv => by
            rw [hdet_k] at hv; simp only [patchDFA, Bool.true_eq_false, ↓reduceIte]
            split_ifs with hvR <;> simp [Y_bg1, hv])
      rw [hpre]; rfl
    have hY_eq : ∀ yr, overrideY U_k Y_bg (eU.symm (yd, yr)) = overrideY U1 Y_bg1 (eFun yr) := by
      intro yr; funext v
      by_cases hv : v.1 ∉ U_k
      · by_cases hv' : v.1 ∈ U1
        · simp only [overrideY, hv, hv', ↓reduceDIte, not_true_eq_false, Y_bg1]
          exact heU1 yd yr ⟨v, hv⟩ hv'
        · simp only [overrideY, hv, hv', ↓reduceDIte, not_false_eq_true, eFun, Equiv.arrowCongr,
            Equiv.coe_fn_mk, eRest]
          exact heU2 yd yr ⟨v, hv⟩ hv'
      · have hv' : v.1 ∈ U1 := hUk_sub (not_not.mp hv)
        simp [overrideY, hv, hv', Y_bg1]
    have hS1_eq : ∀ yr, S_k.image (patchDFA D.val.1 (freshDomain D) (overrideY U_k Y_bg (eU.symm (yd, yr))) true) = S1 := by
      intro yr; apply Finset.image_congr; intro x hx
      rw [hY_eq yr]; simp only [patchDFA, Bool.true_eq_false, ↓reduceIte]
      split_ifs with hxR
      · have hxU1 : x ∈ U1 :=
          Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, (Finset.mem_filter.mp hxR).2.1⟩)
        simp [overrideY, hxU1]
      · rfl
    have hrk_eq : ∀ yr us,
        let A := patchDFA D.val.1 (freshDomain D) (overrideY U_k Y_bg (eU.symm (yd, yr)))
        let r_k := localOneStep D A (true, us) S_k U_k
        r_k.2.2.1 = stepKWord D S_k U_k hUk yd us ∧ r_k.2.2.2 = stepKWinners D S_k U_k hUk yd ∧
        r_k.1 = (detRun (patchDFA D.val.1 (freshDomain D) (overrideY U1 Y_bg1 (eFun yr))) D.val.2.1 D.val.2.2.1 D.val.2.2.2
          (w_pre1 ++ List.ofFn (stepKWord D S_k U_k hUk yd us))).1 ∧
        r_k.2.1 = (detRun (patchDFA D.val.1 (freshDomain D) (overrideY U1 Y_bg1 (eFun yr))) D.val.2.1 D.val.2.2.1 D.val.2.2.2
          (w_pre1 ++ List.ofFn (stepKWord D S_k U_k hUk yd us))).2 := by
      intro yr us
      have huW := localOneStep_true_eq_stepK D S_k U_k hUk yd
        (overrideY U_k Y_bg (eU.symm (yd, yr)))
        (fun x hx1 hx2 => by simp only [overrideY, hx1]; exact heU1 yd yr ⟨x, hx1⟩ hx2)
        us
      have hdet := (localOneStep_winners_spec D (patchDFA D.val.1 (freshDomain D) (overrideY U_k Y_bg (eU.symm (yd, yr))))
        (true, us) S_k U_k hUk).1
      rw [huW.1] at hdet
      simp only [detRun, ↓reduceIte] at hdet
      rw [hS1_eq yr] at hdet
      conv_rhs at hdet => rw [hY_eq yr]
      have hdet1_ov : detRun (patchDFA D.val.1 (freshDomain D) (overrideY U1 Y_bg1 (eFun yr))) D.val.2.1 D.val.2.2.1 D.val.2.2.2 w_pre1 =
          (S1, U1) := by
        rw [← hdet1]
        exact detRun_congr_on_U_end
          (A₁ := patchDFA D.val.1 (freshDomain D) (overrideY U1 Y_bg1 (eFun yr)))
          (A₂ := patchDFA D.val.1 (freshDomain D) Y_bg1)
          (funext fun _ => rfl)
          (fun v hv => by have hnotR : v ∉ (freshDomain D) := by simp [freshDomain, hv]
                          simp [patchDFA, hnotR])
          D.val.2.2.1 D.val.2.2.2 w_pre1
          (fun v hv => by
            rw [hdet1] at hv; simp only [patchDFA, Bool.true_eq_false, ↓reduceIte]
            split_ifs with hvR <;> simp [overrideY, hv])
      have hpair : ((localOneStep D (patchDFA D.val.1 (freshDomain D) (overrideY U_k Y_bg (eU.symm (yd, yr)))) (true, us) S_k U_k).1,
          (localOneStep D (patchDFA D.val.1 (freshDomain D) (overrideY U_k Y_bg (eU.symm (yd, yr)))) (true, us) S_k U_k).2.1) =
          detRun (patchDFA D.val.1 (freshDomain D) (overrideY U1 Y_bg1 (eFun yr))) D.val.2.1 D.val.2.2.1 D.val.2.2.2
            (w_pre1 ++ List.ofFn (stepKWord D S_k U_k hUk yd us)) := by
        rw [detRun_append, hdet1_ov]; exact hdet
      exact ⟨huW.1, huW.2, congrArg Prod.fst hpair, congrArg Prod.snd hpair⟩
    have hcard_eq : Fintype.card {v : {v : (freshDomain D) // v.1 ∉ U_k} // v.1.1 ∉ U1} =
        Fintype.card {v : (freshDomain D) // v.1 ∉ U1} := Fintype.card_congr eRest
    have hPr_eq : ∀ G : ({v : (freshDomain D) // v.1 ∉ U1} → Fin n) → ℝ,
        mean P_r (fun yr => G (eFun yr)) =
        mean (productLaw (fun _ : {v : (freshDomain D) // v.1 ∉ U1} => unif (Ω := Fin n))) G := by
      intro G; unfold mean
      refine Finset.sum_bij (fun yr _ => eFun yr) (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => eFun.injective h)
        (fun y' _ => ⟨eFun.symm y', Finset.mem_univ _, eFun.apply_symm_apply y'⟩) ?_
      intro yr _; congr 1
      simp only [P_r, productLaw, unif, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, hcard_eq]
    by_cases hhit_W : (stepKWinners D S_k U_k hUk yd).Nonempty
    ·
      have hL0 : ∀ yr us st_suf,
          (let A := patchDFA D.val.1 (freshDomain D) (overrideY U_k Y_bg (eU.symm (yd, yr)))
           let r_k := localOneStep D A (true, us) S_k U_k
           let r_suf := stepsRun D A (B_macro n - k - 1) st_suf r_k.1 r_k.2.1
           let w_full := w_pre ++ ((true :: List.ofFn r_k.2.2.1) ++ r_suf.2.2.1)
           if ¬ r_k.2.2.2.Nonempty ∧ w_full[t]? = some true then
             (((F_sub' A w_full t).filter (fun v => E (A true v) ((w_full.drop (t + 1)).take d))).card : ℝ)
           else 0) = 0 := by
        intro yr us st_suf
        dsimp only
        rw [(hrk_eq yr us).2.1]
        simp [hhit_W]
      simp_rw [hL0, FinProb.expect_const]
      have hμ_nn : 0 ≤ μ_E := muE_nonneg d E
      have hL2_nn : 0 ≤ Lambda2 := Lambda2_nonneg
      have hα_nn : 0 ≤ alphaTilt := alphaTilt_nonneg
      exact expect_nonneg _ _ fun _ => expect_nonneg _ _ fun _ => expect_nonneg _ _ fun _ => by
        cases isCond <;> split_ifs <;> positivity
    ·
      have hL_rew : ∀ yr us,
          mean P_suf (fun st_suf =>
            let A := patchDFA D.val.1 (freshDomain D) (overrideY U_k Y_bg (eU.symm (yd, yr)))
            let r_k := localOneStep D A (true, us) S_k U_k
            let r_suf := stepsRun D A (B_macro n - k - 1) st_suf r_k.1 r_k.2.1
            let w_full := w_pre ++ ((true :: List.ofFn r_k.2.2.1) ++ r_suf.2.2.1)
            if ¬ r_k.2.2.2.Nonempty ∧ w_full[t]? = some true then
              (((F_sub' A w_full t).filter (fun v => E (A true v) ((w_full.drop (t + 1)).take d))).card : ℝ)
            else 0) =
          mean P_suf (fun st_suf =>
            let Y := overrideY U1 Y_bg1 (eFun yr)
            let A := patchDFA D.val.1 (freshDomain D) Y
            let u := stepKWord D S_k U_k hUk yd us
            let r_end := detRun A D.val.2.1 D.val.2.2.1 D.val.2.2.2 (w_pre1 ++ List.ofFn u)
            let w_full := w_pre1 ++ (List.ofFn u ++ (stepsRun D A (B_macro n - k - 1) st_suf r_end.1 r_end.2).2.2.1)
            if w_full[t]? = some true then
              (((F_sub' A w_full t).filter (fun v => E (A true v) ((w_full.drop (t + 1)).take d))).card : ℝ)
            else 0) := by
        intro yr us
        obtain ⟨hu, hW, hr1', hr2'⟩ := hrk_eq yr us
        apply congrArg (mean P_suf); funext st_suf
        dsimp only; rw [hu, hW, hr1', hr2', hY_eq yr]
        have hw : w_pre ++ ((true :: List.ofFn (stepKWord D S_k U_k hUk yd us)) ++
            (stepsRun D (patchDFA D.val.1 (freshDomain D) (overrideY U1 Y_bg1 (eFun yr))) (B_macro n - k - 1) st_suf
              (detRun (patchDFA D.val.1 (freshDomain D) (overrideY U1 Y_bg1 (eFun yr))) D.val.2.1 D.val.2.2.1 D.val.2.2.2
                (w_pre1 ++ List.ofFn (stepKWord D S_k U_k hUk yd us))).1
              (detRun (patchDFA D.val.1 (freshDomain D) (overrideY U1 Y_bg1 (eFun yr))) D.val.2.1 D.val.2.2.1 D.val.2.2.2
                (w_pre1 ++ List.ofFn (stepKWord D S_k U_k hUk yd us))).2).2.2.1) =
            w_pre1 ++ (List.ofFn (stepKWord D S_k U_k hUk yd us) ++
            (stepsRun D (patchDFA D.val.1 (freshDomain D) (overrideY U1 Y_bg1 (eFun yr))) (B_macro n - k - 1) st_suf
              (detRun (patchDFA D.val.1 (freshDomain D) (overrideY U1 Y_bg1 (eFun yr))) D.val.2.1 D.val.2.2.1 D.val.2.2.2
                (w_pre1 ++ List.ofFn (stepKWord D S_k U_k hUk yd us))).1
              (detRun (patchDFA D.val.1 (freshDomain D) (overrideY U1 Y_bg1 (eFun yr))) D.val.2.1 D.val.2.2.1 D.val.2.2.2
                (w_pre1 ++ List.ofFn (stepKWord D S_k U_k hUk yd us))).2).2.2.1) := by
          simp [w_pre1, List.append_assoc]
        rw [hw]; simp [hhit_W]
      have hR_rew : ∀ yr us,
          mean P_suf (fun st_suf =>
            let A := patchDFA D.val.1 (freshDomain D) (overrideY U_k Y_bg (eU.symm (yd, yr)))
            let r_k := localOneStep D A (true, us) S_k U_k
            let r_suf := stepsRun D A (B_macro n - k - 1) st_suf r_k.1 r_k.2.1
            let w_full := w_pre ++ ((true :: List.ofFn r_k.2.2.1) ++ r_suf.2.2.1)
            if isCond then
              Lambda2 * μ_E * (if w_full[t]? = some true then ((F_sub' A w_full t).card : ℝ) else 0)
            else
              Lambda2 * alphaTilt * μ_E * ((F_sub' A w_full t).card : ℝ)) =
          (if isCond then Lambda2 * μ_E else Lambda2 * alphaTilt * μ_E) *
          mean P_suf (fun st_suf =>
            let Y := overrideY U1 Y_bg1 (eFun yr)
            let A := patchDFA D.val.1 (freshDomain D) Y
            let u := stepKWord D S_k U_k hUk yd us
            let r_end := detRun A D.val.2.1 D.val.2.2.1 D.val.2.2.2 (w_pre1 ++ List.ofFn u)
            let w_full := w_pre1 ++ (List.ofFn u ++ (stepsRun D A (B_macro n - k - 1) st_suf r_end.1 r_end.2).2.2.1)
            if isCond then (if w_full[t]? = some true then ((F_sub' A w_full t).card : ℝ) else 0)
            else ((F_sub' A w_full t).card : ℝ)) := by
        intro yr us
        obtain ⟨hu, _, hr1', hr2'⟩ := hrk_eq yr us
        rw [← P_suf.expect_const_mul]
        apply congrArg (mean P_suf); funext st_suf
        dsimp only; rw [hu, hr1', hr2', hY_eq yr]
        have hw : w_pre ++ ((true :: List.ofFn (stepKWord D S_k U_k hUk yd us)) ++
            (stepsRun D (patchDFA D.val.1 (freshDomain D) (overrideY U1 Y_bg1 (eFun yr))) (B_macro n - k - 1) st_suf
              (detRun (patchDFA D.val.1 (freshDomain D) (overrideY U1 Y_bg1 (eFun yr))) D.val.2.1 D.val.2.2.1 D.val.2.2.2
                (w_pre1 ++ List.ofFn (stepKWord D S_k U_k hUk yd us))).1
              (detRun (patchDFA D.val.1 (freshDomain D) (overrideY U1 Y_bg1 (eFun yr))) D.val.2.1 D.val.2.2.1 D.val.2.2.2
                (w_pre1 ++ List.ofFn (stepKWord D S_k U_k hUk yd us))).2).2.2.1) =
            w_pre1 ++ (List.ofFn (stepKWord D S_k U_k hUk yd us) ++
            (stepsRun D (patchDFA D.val.1 (freshDomain D) (overrideY U1 Y_bg1 (eFun yr))) (B_macro n - k - 1) st_suf
              (detRun (patchDFA D.val.1 (freshDomain D) (overrideY U1 Y_bg1 (eFun yr))) D.val.2.1 D.val.2.2.1 D.val.2.2.2
                (w_pre1 ++ List.ofFn (stepKWord D S_k U_k hUk yd us))).1
              (detRun (patchDFA D.val.1 (freshDomain D) (overrideY U1 Y_bg1 (eFun yr))) D.val.2.1 D.val.2.2.1 D.val.2.2.2
                (w_pre1 ++ List.ofFn (stepKWord D S_k U_k hUk yd us))).2).2.2.1) := by
          simp [w_pre1, List.append_assoc]
        rw [hw]; cases isCond <;> rfl
      simp_rw [hL_rew, hR_rew]
      rw [hswap_Y_us P_r, hswap_Y_us P_r]
      simp_rw [P_r.expect_const_mul]
      let P_Y1 := productLaw (fun _ : {v : (freshDomain D) // v.1 ∉ U1} => unif (Ω := Fin n))
      let fL : (Fin dm → Bool) → ℝ := fun u =>
        mean P_Y1 (fun Y_rem1 => mean P_suf (fun st_suf =>
          let Y := overrideY U1 Y_bg1 Y_rem1
          let A := patchDFA D.val.1 (freshDomain D) Y
          let r_end := detRun A D.val.2.1 D.val.2.2.1 D.val.2.2.2 (w_pre1 ++ List.ofFn u)
          let w_full := w_pre1 ++ (List.ofFn u ++ (stepsRun D A (B_macro n - k - 1) st_suf r_end.1 r_end.2).2.2.1)
          if w_full[t]? = some true then
            (((F_sub' A w_full t).filter (fun v => E (A true v) ((w_full.drop (t + 1)).take d))).card : ℝ)
          else 0))
      let fR : (Fin dm → Bool) → ℝ := fun u =>
        mean P_Y1 (fun Y_rem1 => mean P_suf (fun st_suf =>
          let Y := overrideY U1 Y_bg1 Y_rem1
          let A := patchDFA D.val.1 (freshDomain D) Y
          let r_end := detRun A D.val.2.1 D.val.2.2.1 D.val.2.2.2 (w_pre1 ++ List.ofFn u)
          let w_full := w_pre1 ++ (List.ofFn u ++ (stepsRun D A (B_macro n - k - 1) st_suf r_end.1 r_end.2).2.2.1)
          if isCond then (if w_full[t]? = some true then ((F_sub' A w_full t).card : ℝ) else 0)
          else ((F_sub' A w_full t).card : ℝ)))
      have hPrL : ∀ us, mean P_r (fun yr => mean P_suf (fun st_suf =>
          let Y := overrideY U1 Y_bg1 (eFun yr)
          let A := patchDFA D.val.1 (freshDomain D) Y
          let u := stepKWord D S_k U_k hUk yd us
          let r_end := detRun A D.val.2.1 D.val.2.2.1 D.val.2.2.2 (w_pre1 ++ List.ofFn u)
          let w_full := w_pre1 ++ (List.ofFn u ++ (stepsRun D A (B_macro n - k - 1) st_suf r_end.1 r_end.2).2.2.1)
          if w_full[t]? = some true then
            (((F_sub' A w_full t).filter (fun v => E (A true v) ((w_full.drop (t + 1)).take d))).card : ℝ)
          else 0)) = fL (stepKWord D S_k U_k hUk yd us) := fun us =>
        hPr_eq (fun Y_rem1 => mean P_suf (fun st_suf =>
          let Y := overrideY U1 Y_bg1 Y_rem1
          let A := patchDFA D.val.1 (freshDomain D) Y
          let u := stepKWord D S_k U_k hUk yd us
          let r_end := detRun A D.val.2.1 D.val.2.2.1 D.val.2.2.2 (w_pre1 ++ List.ofFn u)
          let w_full := w_pre1 ++ (List.ofFn u ++ (stepsRun D A (B_macro n - k - 1) st_suf r_end.1 r_end.2).2.2.1)
          if w_full[t]? = some true then
            (((F_sub' A w_full t).filter (fun v => E (A true v) ((w_full.drop (t + 1)).take d))).card : ℝ)
          else 0))
      have hPrR : ∀ us, mean P_r (fun yr => mean P_suf (fun st_suf =>
          let Y := overrideY U1 Y_bg1 (eFun yr)
          let A := patchDFA D.val.1 (freshDomain D) Y
          let u := stepKWord D S_k U_k hUk yd us
          let r_end := detRun A D.val.2.1 D.val.2.2.1 D.val.2.2.2 (w_pre1 ++ List.ofFn u)
          let w_full := w_pre1 ++ (List.ofFn u ++ (stepsRun D A (B_macro n - k - 1) st_suf r_end.1 r_end.2).2.2.1)
          if isCond then (if w_full[t]? = some true then ((F_sub' A w_full t).card : ℝ) else 0)
          else ((F_sub' A w_full t).card : ℝ))) = fR (stepKWord D S_k U_k hUk yd us) := fun us =>
        hPr_eq (fun Y_rem1 => mean P_suf (fun st_suf =>
          let Y := overrideY U1 Y_bg1 Y_rem1
          let A := patchDFA D.val.1 (freshDomain D) Y
          let u := stepKWord D S_k U_k hUk yd us
          let r_end := detRun A D.val.2.1 D.val.2.2.1 D.val.2.2.2 (w_pre1 ++ List.ofFn u)
          let w_full := w_pre1 ++ (List.ofFn u ++ (stepsRun D A (B_macro n - k - 1) st_suf r_end.1 r_end.2).2.2.1)
          if isCond then (if w_full[t]? = some true then ((F_sub' A w_full t).card : ℝ) else 0)
          else ((F_sub' A w_full t).card : ℝ)))
      simp_rw [hPrL, hPrR]
      rw [P_us.expect_const_mul]
      by_cases hgood : sEpoch n δ₀ em < (S_k.card : ℝ) ∧ rm ≤ (freshRedSet D.val.2.1 S_k U_k).card
      · have hword_miss : ∀ us, stepKWord D S_k U_k hUk yd us = sampleMiss (blueObs D.val.1 D.val.2.1) rm us.2 := by
          intro us
          unfold stepKWord
          dsimp only
          rw [dif_pos hgood]
          let F := freshRedSet D.val.2.1 S_k U_k
          let F' := firstKFinset F rm hgood.2
          have hF'_p : ∀ i : Fin rm, F' i ∈ (freshDomain D) ∧ F' i ∉ U_k ∧ F' i ∈ U1 := fun i => by
            have hf := Finset.mem_filter.mp (firstKFinset_mem F rm hgood.2 i)
            exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf.2.1, fun hu => hf.2.2 (hUk hu)⟩,
              hf.2.2, Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hf.1, hf.2.1⟩)⟩
          let Y' : Fin rm → Fin n := fun i => yd ⟨⟨⟨F' i, (hF'_p i).1⟩, (hF'_p i).2.1⟩, (hF'_p i).2.2⟩
          have hnhit : ¬ (mergePairCount D.val.1 D.val.2.1 dm Y' = 1 ∧
              ∃ u : Fin dm → Bool, ∃ i j : Fin rm, i < j ∧ hitCell D.val.1 D.val.2.1 u (Y' i) (Y' j)) := by
            intro hhit
            apply hhit_W
            unfold stepKWinners; dsimp only
            rw [dif_pos hgood, dif_pos hhit]
            exact Finset.insert_nonempty _ _
          rw [dif_neg hnhit]
        simp_rw [hword_miss]
        rw [hus_miss, hus_miss]
        have hdom := posC_fixed_S1_dom hadm D k r t τ hk hr1 hr2 ht_eq ht_lt hτ_le
          F_sub' hsub' hadapt' E S1 U1 w_pre1 Y_bg1 hU1_old hw_pre1 hdet1
          (fun u => qMiss D.val.1 D.val.2.1 rm u) (1 - M_ub) (1 / (1 - M_ub))
          (by linarith only [M_ub_lt_one]) (le_of_eq Lambda2_mul_one_sub_Mub.symm)
          (fun u => qMiss_bounds hadm D u)
        cases isCond
        · simpa [fL, fR] using hdom.1
        · simpa [fL, fR] using hdom.2
      · have hword_us : ∀ us, stepKWord D S_k U_k hUk yd us = us.1 := by
          intro us; unfold stepKWord; dsimp only; rw [dif_neg hgood]
        simp_rw [hword_us]
        rw [hus_word, hus_word]
        have hdom := posC_fixed_S1_dom hadm D k r t τ hk hr1 hr2 ht_eq ht_lt hτ_le
          F_sub' hsub' hadapt' E S1 U1 w_pre1 Y_bg1 hU1_old hw_pre1 hdet1
          (fun u => wordProbAlpha alphaTilt (List.ofFn u)) 1 1 zero_le_one
          (by linarith only [one_le_Lambda2]) (fun u => ⟨by simp, by simp⟩)
        cases isCond
        · simpa [fL, fR] using hdom.1
        · simpa [fL, fR] using hdom.2
private lemma posC_nonHit_dom {n : ℕ} [NeZero n] {δ₀ : ℝ}
    (hadm : Phase2Admissible n δ₀) {m : Fin (M_epochs n)} (D : MacroGoodData n δ₀ m)
    (t τ k r : ℕ) (ht_lt : t < τ) (hτ_le : τ ≤ batchLen n δ₀ (m.1 + 1))
    (hk : k < B_macro n) (hr1 : 1 ≤ r) (hr2 : r ≤ dEpoch n δ₀ (m.1 + 1))
    (ht_eq : t = L_macro n + k * (1 + dEpoch n δ₀ (m.1 + 1)) + r)
    (F_sub : (Bool → Fin n → Fin n) → List Bool → ℕ → Finset (Fin n))
    (hsub : ∀ Y mb,
      F_sub (patchDFA D.val.1 (freshDomain D) Y) (localWord D Y mb) t ⊆
        freshAt (patchDFA D.val.1 (freshDomain D) Y) D.val.2.1 D.val.2.2.1 D.val.2.2.2 (localWord D Y mb) t)
    (hadapt : ∀ (Y₁ Y₂ : (freshDomain D) → Fin n) (w₁ w₂ : List Bool),
      w₁.take t = w₂.take t →
      (∀ v : (freshDomain D),
        v.1 ∈ detRevAt (patchDFA D.val.1 (freshDomain D) Y₁) D.val.2.1 D.val.2.2.1 D.val.2.2.2 w₁ t → Y₁ v = Y₂ v) →
      F_sub (patchDFA D.val.1 (freshDomain D) Y₁) w₁ t = F_sub (patchDFA D.val.1 (freshDomain D) Y₂) w₂ t)
    (E : Fin n → List Bool → Prop) :
    let d := τ - (t + 1)
    let μ_E : ℝ :=
      open Classical in
      mean (unif (Ω := Fin n)) (fun y =>
        mean (bits alphaTilt alphaTilt_nonneg alphaTilt_le_one d) (fun u =>
          if E y (List.ofFn u) then (1 : ℝ) else 0))
    open Classical in
    let LHS : ℝ :=
      mean (localProb D) (fun z =>
        if ¬ isHitStepAt D z.1 z.2 t ∧ (localWord D z.1 z.2)[t]? = some true then
          (((F_sub (patchDFA D.val.1 (freshDomain D) z.1) (localWord D z.1 z.2) t).filter (fun v =>
            E (patchDFA D.val.1 (freshDomain D) z.1 true v)
              (((localWord D z.1 z.2).drop (t + 1)).take d))).card : ℝ)
        else 0)
    LHS ≤ Lambda2 * alphaTilt *
      mean (localProb D) (fun z =>
        ((F_sub (patchDFA D.val.1 (freshDomain D) z.1) (localWord D z.1 z.2) t).card : ℝ)) * μ_E ∧
    LHS ≤ Lambda2 *
      mean (localProb D) (fun z =>
        if (localWord D z.1 z.2)[t]? = some true then
          ((F_sub (patchDFA D.val.1 (freshDomain D) z.1) (localWord D z.1 z.2) t).card : ℝ)
        else 0) * μ_E := by
  classical
  intro d μ_E LHS
  let em := m.1 + 1
  let F_sub' : (Bool → Fin n → Fin n) → List Bool → ℕ → Finset (Fin n) :=
    fun A w t' => F_sub A w t' ∩ freshAt A D.val.2.1 D.val.2.2.1 D.val.2.2.2 w t'
  have hF'_eq : ∀ Y mb,
      F_sub' (patchDFA D.val.1 (freshDomain D) Y) (localWord D Y mb) t =
      F_sub (patchDFA D.val.1 (freshDomain D) Y) (localWord D Y mb) t := fun Y mb =>
    Finset.inter_eq_left.mpr (hsub Y mb)
  have hsub' : ∀ A w, F_sub' A w t ⊆ freshAt A D.val.2.1 D.val.2.2.1 D.val.2.2.2 w t := fun _ _ =>
    Finset.inter_subset_right
  have hadapt' := inter_freshAt_adapted D t F_sub hadapt
  let eSt := (stepAux_split_at (n := n) (δ₀ := δ₀) (em := em) hk).choose
  let H₁ : Finset (Fin n) → Finset (Fin n) → List Bool → ((freshDomain D) → Fin n) →
      StepAux n δ₀ em → (Fin (B_macro n - k - 1) → StepAux n δ₀ em) → ℝ :=
    fun S_k U_k w_pre Y sa_k st_suf =>
      let A := patchDFA D.val.1 (freshDomain D) Y
      let r_k := localOneStep D A sa_k S_k U_k
      let r_suf := stepsRun D A (B_macro n - k - 1) st_suf r_k.1 r_k.2.1
      let w_full := w_pre ++ ((sa_k.1 :: List.ofFn r_k.2.2.1) ++ r_suf.2.2.1)
      if ¬ r_k.2.2.2.Nonempty ∧ w_full[t]? = some true then
        (((F_sub' A w_full t).filter (fun v => E (A true v) ((w_full.drop (t + 1)).take d))).card : ℝ)
      else 0
  let H₂ : Bool → Finset (Fin n) → Finset (Fin n) → List Bool → ((freshDomain D) → Fin n) →
      StepAux n δ₀ em → (Fin (B_macro n - k - 1) → StepAux n δ₀ em) → ℝ :=
    fun isCond S_k U_k w_pre Y sa_k st_suf =>
      let A := patchDFA D.val.1 (freshDomain D) Y
      let r_k := localOneStep D A sa_k S_k U_k
      let r_suf := stepsRun D A (B_macro n - k - 1) st_suf r_k.1 r_k.2.1
      let w_full := w_pre ++ ((sa_k.1 :: List.ofFn r_k.2.2.1) ++ r_suf.2.2.1)
      if isCond then
        Lambda2 * μ_E * (if w_full[t]? = some true then ((F_sub' A w_full t).card : ℝ) else 0)
      else
        Lambda2 * alphaTilt * μ_E * ((F_sub' A w_full t).card : ℝ)
  have hLHS_eq : LHS = mean (localProb D) (fun z =>
      let A := patchDFA D.val.1 (freshDomain D) z.1
      let r_pad := detRun A D.val.2.1 D.val.2.2.1 D.val.2.2.2 (List.ofFn z.2.1)
      let p := eSt z.2.2
      let r_pre := stepsRun D A k p.1 r_pad.1 r_pad.2
      H₁ r_pre.1 r_pre.2.1 (List.ofFn z.2.1 ++ r_pre.2.2.1) z.1 p.2.1 p.2.2) := by
    dsimp only [LHS]
    apply congrArg (mean (localProb D)); funext z
    obtain ⟨hw, _, _, hhit_iff⟩ := localWord_split_at_k D k hk z.1 z.2
    have hhit_t := hhit_iff r hr1 hr2
    rw [← ht_eq] at hhit_t
    dsimp only [H₁, eSt]
    rw [← hF'_eq z.1 z.2, hw]
    simp only [hhit_t]
  have hRHS_uncond_eq :
      Lambda2 * alphaTilt *
        mean (localProb D) (fun z =>
          ((F_sub (patchDFA D.val.1 (freshDomain D) z.1) (localWord D z.1 z.2) t).card : ℝ)) * μ_E =
      mean (localProb D) (fun z =>
        let A := patchDFA D.val.1 (freshDomain D) z.1
        let r_pad := detRun A D.val.2.1 D.val.2.2.1 D.val.2.2.2 (List.ofFn z.2.1)
        let p := eSt z.2.2
        let r_pre := stepsRun D A k p.1 r_pad.1 r_pad.2
        H₂ false r_pre.1 r_pre.2.1 (List.ofFn z.2.1 ++ r_pre.2.2.1) z.1 p.2.1 p.2.2) := by
    have hmul : Lambda2 * alphaTilt *
        mean (localProb D) (fun z =>
          ((F_sub (patchDFA D.val.1 (freshDomain D) z.1) (localWord D z.1 z.2) t).card : ℝ)) * μ_E =
        (Lambda2 * alphaTilt * μ_E) *
        mean (localProb D) (fun z =>
          ((F_sub (patchDFA D.val.1 (freshDomain D) z.1) (localWord D z.1 z.2) t).card : ℝ)) := by ring
    rw [hmul, ← (localProb D).expect_const_mul]
    apply congrArg (mean (localProb D)); funext z
    obtain ⟨hw, _, _, _⟩ := localWord_split_at_k D k hk z.1 z.2
    dsimp only [H₂, eSt]; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [← hF'_eq z.1 z.2, hw]
  have hRHS_cond_eq :
      Lambda2 *
        mean (localProb D) (fun z =>
          if (localWord D z.1 z.2)[t]? = some true then
            ((F_sub (patchDFA D.val.1 (freshDomain D) z.1) (localWord D z.1 z.2) t).card : ℝ)
          else 0) * μ_E =
      mean (localProb D) (fun z =>
        let A := patchDFA D.val.1 (freshDomain D) z.1
        let r_pad := detRun A D.val.2.1 D.val.2.2.1 D.val.2.2.2 (List.ofFn z.2.1)
        let p := eSt z.2.2
        let r_pre := stepsRun D A k p.1 r_pad.1 r_pad.2
        H₂ true r_pre.1 r_pre.2.1 (List.ofFn z.2.1 ++ r_pre.2.2.1) z.1 p.2.1 p.2.2) := by
    have hmul : Lambda2 *
        mean (localProb D) (fun z =>
          if (localWord D z.1 z.2)[t]? = some true then
            ((F_sub (patchDFA D.val.1 (freshDomain D) z.1) (localWord D z.1 z.2) t).card : ℝ)
          else 0) * μ_E =
        (Lambda2 * μ_E) *
        mean (localProb D) (fun z =>
          if (localWord D z.1 z.2)[t]? = some true then
            ((F_sub (patchDFA D.val.1 (freshDomain D) z.1) (localWord D z.1 z.2) t).card : ℝ)
          else 0) := by ring
    rw [hmul, ← (localProb D).expect_const_mul]
    apply congrArg (mean (localProb D)); funext z
    obtain ⟨hw, _, _, _⟩ := localWord_split_at_k D k hk z.1 z.2
    dsimp only [H₂, eSt]; simp only [↓reduceIte]
    rw [← hF'_eq z.1 z.2, hw]
  constructor
  · rw [hLHS_eq, hRHS_uncond_eq]
    exact localProb_peel_to_step_k D k hk H₁ (H₂ false)
      (fun S_k U_k w_pre Y_bg hUk hw hdet =>
        step_k_posC_bound hadm D k r t τ hk hr1 hr2 ht_eq ht_lt hτ_le
          F_sub' hsub' hadapt' E false S_k U_k w_pre Y_bg hUk hw hdet)
  · rw [hLHS_eq, hRHS_cond_eq]
    exact localProb_peel_to_step_k D k hk H₁ (H₂ true)
      (fun S_k U_k w_pre Y_bg hUk hw hdet =>
        step_k_posC_bound hadm D k r t τ hk hr1 hr2 ht_eq ht_lt hτ_le
          F_sub' hsub' hadapt' E true S_k U_k w_pre Y_bg hUk hw hdet)
private lemma birth_subprob_domination_nonHit_both {n : ℕ} [NeZero n] {δ₀ : ℝ}
    (hadm : Phase2Admissible n δ₀) {m : Fin (M_epochs n)} (D : MacroGoodData n δ₀ m)
    (t τ : ℕ) (ht_lt : t < τ) (hτ_le : τ ≤ batchLen n δ₀ (m.1 + 1))
    (F_sub : (Bool → Fin n → Fin n) → List Bool → ℕ → Finset (Fin n))
    (hsub : ∀ Y mb,
      F_sub (patchDFA D.val.1 (freshDomain D) Y) (localWord D Y mb) t ⊆
        freshAt (patchDFA D.val.1 (freshDomain D) Y) D.val.2.1 D.val.2.2.1 D.val.2.2.2 (localWord D Y mb) t)
    (hadapt : ∀ (Y₁ Y₂ : (freshDomain D) → Fin n) (w₁ w₂ : List Bool),
      w₁.take t = w₂.take t →
      (∀ v : (freshDomain D),
        v.1 ∈ detRevAt (patchDFA D.val.1 (freshDomain D) Y₁) D.val.2.1 D.val.2.2.1 D.val.2.2.2 w₁ t → Y₁ v = Y₂ v) →
      F_sub (patchDFA D.val.1 (freshDomain D) Y₁) w₁ t = F_sub (patchDFA D.val.1 (freshDomain D) Y₂) w₂ t)
    (E : Fin n → List Bool → Prop) :
    let d := τ - (t + 1)
    let μ_E : ℝ :=
      open Classical in
      mean (unif (Ω := Fin n)) (fun y =>
        mean (bits alphaTilt alphaTilt_nonneg alphaTilt_le_one d) (fun u =>
          if E y (List.ofFn u) then (1 : ℝ) else 0))
    open Classical in
    let LHS : ℝ :=
      mean (localProb D) (fun z =>
        if ¬ isHitStepAt D z.1 z.2 t ∧ (localWord D z.1 z.2)[t]? = some true then
          let excl :=
            if L_macro n ≤ t ∧ (t - L_macro n) % (1 + dEpoch n δ₀ (m.1 + 1)) = 0 then
              localWinners D z.1 z.2
            else ∅
          ((((F_sub (patchDFA D.val.1 (freshDomain D) z.1) (localWord D z.1 z.2) t) \ excl).filter (fun v =>
            E (patchDFA D.val.1 (freshDomain D) z.1 true v)
              (((localWord D z.1 z.2).drop (t + 1)).take d))).card : ℝ)
        else 0)
    LHS ≤ Lambda2 * alphaTilt *
      mean (localProb D) (fun z =>
        ((F_sub (patchDFA D.val.1 (freshDomain D) z.1) (localWord D z.1 z.2) t).card : ℝ)) * μ_E ∧
    LHS ≤ Lambda2 *
      mean (localProb D) (fun z =>
        if (localWord D z.1 z.2)[t]? = some true then
          ((F_sub (patchDFA D.val.1 (freshDomain D) z.1) (localWord D z.1 z.2) t).card : ℝ)
        else 0) * μ_E := by
  classical
  intro d μ_E LHS
  let em := m.1 + 1
  let dm := dEpoch n δ₀ em
  have hμ_nn : 0 ≤ μ_E := muE_nonneg d E
  by_cases hpad : t < L_macro n
  ·
    have hLHS_pad : LHS = mean (localProb D) (fun z =>
        if (localWord D z.1 z.2)[t]? = some true then
          (((F_sub (patchDFA D.val.1 (freshDomain D) z.1) (localWord D z.1 z.2) t).filter (fun v =>
            E (patchDFA D.val.1 (freshDomain D) z.1 true v)
              (((localWord D z.1 z.2).drop (t + 1)).take d))).card : ℝ)
        else 0) := by
      dsimp only [LHS]
      apply congrArg (mean (localProb D)); funext z
      have hnh : ¬ isHitStepAt D z.1 z.2 t := by simp [isHitStepAt, hpad]
      have hnotge : ¬ (L_macro n ≤ t) := not_le_of_gt hpad
      simp [hnh, hnotge]
    have hpad_eq := birth_subprob_domination_pad hadm D t τ hpad ht_lt hτ_le F_sub hsub hadapt E
    have hcond_nn : 0 ≤ mean (localProb D) (fun z =>
        if (localWord D z.1 z.2)[t]? = some true then
          ((F_sub (patchDFA D.val.1 (freshDomain D) z.1) (localWord D z.1 z.2) t).card : ℝ)
        else 0) * μ_E :=
      mul_nonneg (expect_nonneg _ _ fun z => by split_ifs; exact Nat.cast_nonneg _; exact le_rfl) hμ_nn
    have hcond : LHS ≤ Lambda2 *
        mean (localProb D) (fun z =>
          if (localWord D z.1 z.2)[t]? = some true then
            ((F_sub (patchDFA D.val.1 (freshDomain D) z.1) (localWord D z.1 z.2) t).card : ℝ)
          else 0) * μ_E := by
      rw [hLHS_pad, hpad_eq]
      have h1 : mean (localProb D) (fun z =>
          if (localWord D z.1 z.2)[t]? = some true then
            ((F_sub (patchDFA D.val.1 (freshDomain D) z.1) (localWord D z.1 z.2) t).card : ℝ)
          else 0) * μ_E ≤
          Lambda2 * (mean (localProb D) (fun z =>
            if (localWord D z.1 z.2)[t]? = some true then
              ((F_sub (patchDFA D.val.1 (freshDomain D) z.1) (localWord D z.1 z.2) t).card : ℝ)
            else 0) * μ_E) := by nlinarith only [one_le_Lambda2, hcond_nn]
      linarith only [h1]
    have huncond : LHS ≤ Lambda2 * alphaTilt *
        mean (localProb D) (fun z =>
          ((F_sub (patchDFA D.val.1 (freshDomain D) z.1) (localWord D z.1 z.2) t).card : ℝ)) * μ_E := by
      have hind := pad_bit_indep_expect D t hpad F_sub hadapt
      rw [hind] at hcond
      linarith only [hcond]
    exact ⟨huncond, hcond⟩
  ·
    have ht_ge : L_macro n ≤ t := Nat.le_of_not_lt hpad
    obtain ⟨Lm, hLm⟩ : ∃ x : ℕ, x = L_macro n := ⟨_, rfl⟩
    have ht_ge_Lm : Lm ≤ t := by rw [hLm]; exact ht_ge
    let off := t - Lm
    let k := off / (1 + dm)
    let r := off % (1 + dm)
    have hoff_eq : t - L_macro n = off := by dsimp only [off]; rw [← hLm]
    have hτ_Lm : τ ≤ Lm + B_macro n * (1 + dm) := by
      have hLdef : batchLen n δ₀ em = Lm + B_macro n * (1 + dm) := by
        unfold batchLen; rw [hLm]
      exact hLdef ▸ hτ_le
    have hk : k < B_macro n := by
      have hoff_lt : off < B_macro n * (1 + dm) := by dsimp only [off]; omega
      exact Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hoff_lt)
    have hdiv_mod : k * (1 + dm) + r = off := by
      have h := Nat.div_add_mod off (1 + dm)
      have hcomm : (1 + dm) * k = k * (1 + dm) := Nat.mul_comm _ _
      change (1 + dm) * k + r = off at h
      rwa [hcomm] at h
    by_cases hr0 : r = 0
    · have ht_eq : t = L_macro n + k * (1 + dEpoch n δ₀ (m.1 + 1)) := by
        rw [← hLm]; dsimp only [dm, em, off] at hdiv_mod ⊢; omega
      have hr0' : (t - L_macro n) % (1 + dEpoch n δ₀ (m.1 + 1)) = 0 := by
        rw [hoff_eq]; exact hr0
      have hLHS_B : LHS = mean (localProb D) (fun z =>
          if ¬ isHitStepAt D z.1 z.2 t ∧ (localWord D z.1 z.2)[t]? = some true then
            ((((F_sub (patchDFA D.val.1 (freshDomain D) z.1) (localWord D z.1 z.2) t) \
                localWinners D z.1 z.2).filter (fun v =>
              E (patchDFA D.val.1 (freshDomain D) z.1 true v)
                (((localWord D z.1 z.2).drop (t + 1)).take d))).card : ℝ)
          else 0) := by
        dsimp only [LHS]; apply congrArg (mean (localProb D)); funext z
        simp only [ht_ge, hr0', and_self, ↓reduceIte]
      rw [hLHS_B]
      exact posB_nonHit_dom hadm D t τ k ht_ge ht_lt hτ_le hk ht_eq hr0' F_sub hsub hadapt E
    · have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
      have hr2 : r ≤ dEpoch n δ₀ (m.1 + 1) := by
        have hlt := Nat.mod_lt off (by omega : 0 < 1 + dm)
        dsimp only [r, dm, em] at hlt ⊢; omega
      have ht_eq : t = L_macro n + k * (1 + dEpoch n δ₀ (m.1 + 1)) + r := by
        rw [← hLm]; dsimp only [dm, em, off] at hdiv_mod ⊢; omega
      have hnotr0 : ¬ (L_macro n ≤ t ∧ (t - L_macro n) % (1 + dEpoch n δ₀ (m.1 + 1)) = 0) := by
        intro h; rw [hoff_eq] at h; exact hr0 h.2
      have hLHS_C : LHS = mean (localProb D) (fun z =>
          if ¬ isHitStepAt D z.1 z.2 t ∧ (localWord D z.1 z.2)[t]? = some true then
            (((F_sub (patchDFA D.val.1 (freshDomain D) z.1) (localWord D z.1 z.2) t).filter (fun v =>
              E (patchDFA D.val.1 (freshDomain D) z.1 true v)
                (((localWord D z.1 z.2).drop (t + 1)).take d))).card : ℝ)
          else 0) := by
        dsimp only [LHS]; apply congrArg (mean (localProb D)); funext z
        simp only [hnotr0, ↓reduceIte, Finset.sdiff_empty]
      rw [hLHS_C]
      exact posC_nonHit_dom hadm D t τ k r ht_lt hτ_le hk hr1 hr2 ht_eq F_sub hsub hadapt E
theorem birth_subprob_domination_nonHit_uncond {n : ℕ} [NeZero n] {δ₀ : ℝ}
    (hadm : Phase2Admissible n δ₀) {m : Fin (M_epochs n)} (D : MacroGoodData n δ₀ m)
    (t τ : ℕ) (ht_lt : t < τ) (hτ_le : τ ≤ batchLen n δ₀ (m.1 + 1))
    (F_sub : (Bool → Fin n → Fin n) → List Bool → ℕ → Finset (Fin n))
    (hsub : ∀ Y mb,
      F_sub (patchDFA D.val.1 (freshDomain D) Y) (localWord D Y mb) t ⊆
        freshAt (patchDFA D.val.1 (freshDomain D) Y) D.val.2.1 D.val.2.2.1 D.val.2.2.2 (localWord D Y mb) t)
    (hadapt : ∀ (Y₁ Y₂ : (freshDomain D) → Fin n) (w₁ w₂ : List Bool),
      w₁.take t = w₂.take t →
      (∀ v : (freshDomain D),
        v.1 ∈ detRevAt (patchDFA D.val.1 (freshDomain D) Y₁) D.val.2.1 D.val.2.2.1 D.val.2.2.2 w₁ t → Y₁ v = Y₂ v) →
      F_sub (patchDFA D.val.1 (freshDomain D) Y₁) w₁ t = F_sub (patchDFA D.val.1 (freshDomain D) Y₂) w₂ t)
    (E : Fin n → List Bool → Prop) :
    let d := τ - (t + 1)
    let μ_E : ℝ :=
      open Classical in
      mean (unif (Ω := Fin n)) (fun y =>
        mean (bits alphaTilt alphaTilt_nonneg alphaTilt_le_one d) (fun u =>
          if E y (List.ofFn u) then (1 : ℝ) else 0))
    open Classical in
    mean (localProb D) (fun z =>
      if ¬ isHitStepAt D z.1 z.2 t ∧ (localWord D z.1 z.2)[t]? = some true then
        let excl :=
          if L_macro n ≤ t ∧ (t - L_macro n) % (1 + dEpoch n δ₀ (m.1 + 1)) = 0 then
            localWinners D z.1 z.2
          else ∅
        ((((F_sub (patchDFA D.val.1 (freshDomain D) z.1) (localWord D z.1 z.2) t) \ excl).filter (fun v =>
          E (patchDFA D.val.1 (freshDomain D) z.1 true v)
            (((localWord D z.1 z.2).drop (t + 1)).take d))).card : ℝ)
      else 0) ≤
      Lambda2 * alphaTilt *
        mean (localProb D) (fun z =>
          ((F_sub (patchDFA D.val.1 (freshDomain D) z.1) (localWord D z.1 z.2) t).card : ℝ)) * μ_E :=
  (birth_subprob_domination_nonHit_both hadm D t τ ht_lt hτ_le F_sub hsub hadapt E).1
theorem birth_subprob_domination_nonHit_cond {n : ℕ} [NeZero n] {δ₀ : ℝ}
    (hadm : Phase2Admissible n δ₀) {m : Fin (M_epochs n)} (D : MacroGoodData n δ₀ m)
    (t τ : ℕ) (ht_lt : t < τ) (hτ_le : τ ≤ batchLen n δ₀ (m.1 + 1))
    (F_sub : (Bool → Fin n → Fin n) → List Bool → ℕ → Finset (Fin n))
    (hsub : ∀ Y mb,
      F_sub (patchDFA D.val.1 (freshDomain D) Y) (localWord D Y mb) t ⊆
        freshAt (patchDFA D.val.1 (freshDomain D) Y) D.val.2.1 D.val.2.2.1 D.val.2.2.2 (localWord D Y mb) t)
    (hadapt : ∀ (Y₁ Y₂ : (freshDomain D) → Fin n) (w₁ w₂ : List Bool),
      w₁.take t = w₂.take t →
      (∀ v : (freshDomain D),
        v.1 ∈ detRevAt (patchDFA D.val.1 (freshDomain D) Y₁) D.val.2.1 D.val.2.2.1 D.val.2.2.2 w₁ t → Y₁ v = Y₂ v) →
      F_sub (patchDFA D.val.1 (freshDomain D) Y₁) w₁ t = F_sub (patchDFA D.val.1 (freshDomain D) Y₂) w₂ t)
    (E : Fin n → List Bool → Prop) :
    let d := τ - (t + 1)
    let μ_E : ℝ :=
      open Classical in
      mean (unif (Ω := Fin n)) (fun y =>
        mean (bits alphaTilt alphaTilt_nonneg alphaTilt_le_one d) (fun u =>
          if E y (List.ofFn u) then (1 : ℝ) else 0))
    open Classical in
    mean (localProb D) (fun z =>
      if ¬ isHitStepAt D z.1 z.2 t ∧ (localWord D z.1 z.2)[t]? = some true then
        let excl :=
          if L_macro n ≤ t ∧ (t - L_macro n) % (1 + dEpoch n δ₀ (m.1 + 1)) = 0 then
            localWinners D z.1 z.2
          else ∅
        ((((F_sub (patchDFA D.val.1 (freshDomain D) z.1) (localWord D z.1 z.2) t) \ excl).filter (fun v =>
          E (patchDFA D.val.1 (freshDomain D) z.1 true v)
            (((localWord D z.1 z.2).drop (t + 1)).take d))).card : ℝ)
      else 0) ≤
      Lambda2 *
        mean (localProb D) (fun z =>
          if (localWord D z.1 z.2)[t]? = some true then
            ((F_sub (patchDFA D.val.1 (freshDomain D) z.1) (localWord D z.1 z.2) t).card : ℝ)
          else 0) * μ_E :=
  (birth_subprob_domination_nonHit_both hadm D t τ ht_lt hτ_le F_sub hsub hadapt E).2
end SzykulaAvgReset

open SzykulaAvgReset
theorem OMA.solution : OMA.R_sync_random_sqrt_n_R1_H4_R1_H4_R1_H1_R1.H3 := by
  exact ⟨(@birth_subprob_domination_hit ), (@birth_subprob_domination_nonHit_uncond ), (@birth_subprob_domination_nonHit_cond )⟩
