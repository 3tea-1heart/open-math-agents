import OMAReductions.R_wpc_graph_isomorphism_in_p_R1_H2_R3

-- Step wpc-graph-isomorphism-in-p.R1.H2.R3.H1: hypothesis H1 of reduction wpc-graph-isomorphism-in-p.R1.H2.R3
-- Credit: @csjune

namespace GraphIsoR1H2R3H1

open OMA.S_wpc_graph_isomorphism_in_p
open Turing StateTransition

private inductive AuxK : Type
  | copy | rev | n1 | n2
  deriving DecidableEq

private instance : Fintype AuxK where
  elems := {.copy, .rev, .n1, .n2}
  complete := fun x => by cases x <;> decide

private inductive AuxL : Type
  | dup1 | dup2 | parse1 | skip1 | parse2 | clearCopy
  | checkZero | cmp | drainN1 | drainN2 | drainK0True | drainK0False
  deriving DecidableEq

private instance : Fintype AuxL where
  elems := {.dup1, .dup2, .parse1, .skip1, .parse2, .clearCopy,
    .checkZero, .cmp, .drainN1, .drainN2, .drainK0True, .drainK0False}
  complete := fun x => by cases x <;> decide

section Wrapper

variable {a : FiniteGraph × FiniteGraph → Bool}
variable (M : TM2ComputableInPolyTime encodeGraphPair encodeBool a)

private abbrev WK : Type := M.tm.K ⊕ AuxK
private abbrev WL : Type := M.tm.Λ ⊕ AuxL
private abbrev WS : Type := M.tm.σ × Option Bool × Option Bool

private abbrev WΓ : WK M → Type
  | .inl k => M.tm.Γ k
  | .inr _ => Bool

private def liftStmt : TM2.Stmt M.tm.Γ M.tm.Λ M.tm.σ → TM2.Stmt (WΓ M) (WL M) (WS M)
  | .push k f q => .push (.inl k) (fun v => f v.1) (liftStmt q)
  | .peek k f q => .peek (.inl k) (fun v o => (f v.1 o, v.2)) (liftStmt q)
  | .pop k f q => .pop (.inl k) (fun v o => (f v.1 o, v.2)) (liftStmt q)
  | .load f q => .load (fun v => (f v.1, v.2)) (liftStmt q)
  | .branch f q1 q2 => .branch (fun v => f v.1) (liftStmt q1) (liftStmt q2)
  | .goto f => .goto (fun v => .inl (f v.1))
  | .halt => .halt

private def auxProg : AuxL → TM2.Stmt (WΓ M) (WL M) (WS M)
  | .dup1 =>
    .pop (.inl M.tm.k₀) (fun v o => (v.1, o.map M.inputAlphabet, v.2.2)) <|
      .branch (fun v => v.2.1.isSome)
        (.push (.inr .rev) (fun v => v.2.1.getD false) (.goto fun _ => .inr .dup1))
        (.goto fun _ => .inr .dup2)
  | .dup2 =>
    .pop (.inr .rev) (fun v o => (v.1, o, v.2.2)) <|
      .branch (fun v => v.2.1.isSome)
        (.push (.inl M.tm.k₀) (fun v => M.inputAlphabet.symm (v.2.1.getD false)) <|
          .push (.inr .copy) (fun v => v.2.1.getD false) (.goto fun _ => .inr .dup2))
        (.goto fun _ => .inr .parse1)
  | .parse1 =>
    .pop (.inr .copy) (fun v _ => v) <|
      .pop (.inr .copy) (fun v o => (v.1, o, v.2.2)) <|
        .branch (fun v => v.2.1 == some true)
          (.pop (.inr .copy) (fun v _ => v) <|
            .pop (.inr .copy) (fun v o => (v.1, v.2.1, o)) <|
              .push (.inr .n1) (fun v => v.2.2.getD false) (.goto fun _ => .inr .parse1))
          (.goto fun _ => .inr .skip1)
  | .skip1 =>
    .pop (.inr .copy) (fun v o => (v.1, o, v.2.2)) <|
      .branch (fun v => v.2.1 == some true)
        (.pop (.inr .copy) (fun v _ => v) (.goto fun _ => .inr .skip1))
        (.goto fun _ => .inr .parse2)
  | .parse2 =>
    .pop (.inr .copy) (fun v o => (v.1, o, v.2.2)) <|
      .branch (fun v => v.2.1 == some true)
        (.pop (.inr .copy) (fun v o => (v.1, v.2.1, o)) <|
          .push (.inr .n2) (fun v => v.2.2.getD false) (.goto fun _ => .inr .parse2))
        (.goto fun _ => .inr .clearCopy)
  | .clearCopy =>
    .pop (.inr .copy) (fun v o => (v.1, o, v.2.2)) <|
      .branch (fun v => v.2.1.isSome)
        (.goto fun _ => .inr .clearCopy)
        (.goto fun _ => .inr .checkZero)
  | .checkZero =>
    .peek (.inr .n1) (fun v o => (v.1, o, v.2.2)) <|
      .peek (.inr .n2) (fun v o => (v.1, v.2.1, o)) <|
        .branch (fun v => v.2.1.isNone && v.2.2.isNone)
          (.goto fun _ => .inr .drainK0True)
          (.goto fun _ => .inr .cmp)
  | .cmp =>
    .pop (.inr .n1) (fun v o => (v.1, o, v.2.2)) <|
      .pop (.inr .n2) (fun v o => (v.1, v.2.1, o)) <|
        .branch (fun v => v.2.1.isNone && v.2.2.isNone)
          (.load (fun _ => (M.tm.initialState, none, none)) (.goto fun _ => .inl M.tm.main))
          (.branch (fun v => v.2.1 == v.2.2)
            (.goto fun _ => .inr .cmp)
            (.goto fun _ => .inr .drainN1))
  | .drainN1 =>
    .pop (.inr .n1) (fun v o => (v.1, o, v.2.2)) <|
      .branch (fun v => v.2.1.isSome)
        (.goto fun _ => .inr .drainN1)
        (.goto fun _ => .inr .drainN2)
  | .drainN2 =>
    .pop (.inr .n2) (fun v o => (v.1, o, v.2.2)) <|
      .branch (fun v => v.2.1.isSome)
        (.goto fun _ => .inr .drainN2)
        (.goto fun _ => .inr .drainK0False)
  | .drainK0True =>
    .pop (.inl M.tm.k₀) (fun v o => (v.1, o.map M.inputAlphabet, v.2.2)) <|
      .branch (fun v => v.2.1.isSome)
        (.goto fun _ => .inr .drainK0True)
        (.load (fun _ => (M.tm.initialState, none, none)) <|
          .push (.inl M.tm.k₁) (fun _ => M.outputAlphabet.symm true) .halt)
  | .drainK0False =>
    .pop (.inl M.tm.k₀) (fun v o => (v.1, o.map M.inputAlphabet, v.2.2)) <|
      .branch (fun v => v.2.1.isSome)
        (.goto fun _ => .inr .drainK0False)
        (.load (fun _ => (M.tm.initialState, none, none)) <|
          .push (.inl M.tm.k₁) (fun _ => M.outputAlphabet.symm false) .halt)

private def wrapProg : WL M → TM2.Stmt (WΓ M) (WL M) (WS M)
  | .inl l => liftStmt M (M.tm.m l)
  | .inr l => auxProg M l

private def wrapTM : FinTM2 where
  K := WK M
  kDecidableEq := inferInstance
  kFin := by letI := M.tm.kFin; infer_instance
  k₀ := .inl M.tm.k₀
  k₁ := .inl M.tm.k₁
  Γ := WΓ M
  Λ := WL M
  main := .inr .dup1
  ΛFin := by letI := M.tm.ΛFin; infer_instance
  σ := WS M
  initialState := (M.tm.initialState, none, none)
  σFin := by letI := M.tm.σFin; infer_instance
  Γk₀Fin := M.tm.Γk₀Fin
  m := wrapProg M

private abbrev WCfg := (wrapTM M).Cfg

private def mkStk (s0 : List (M.tm.Γ M.tm.k₀)) (sc sr s1 s2 : List Bool) :
    ∀ k : WK M, List (WΓ M k)
  | .inl k =>
    if h : k = M.tm.k₀ then h ▸ s0 else []
  | .inr .copy => sc
  | .inr .rev => sr
  | .inr .n1 => s1
  | .inr .n2 => s2

private def liftStk (S : ∀ k : M.tm.K, List (M.tm.Γ k)) : ∀ k : WK M, List (WΓ M k)
  | .inl k => S k
  | .inr _ => []

private def liftCfg (c : M.tm.Cfg) : WCfg M where
  l := c.l.map Sum.inl
  var := (c.var, none, none)
  stk := liftStk M c.stk

private lemma step_wrapTM (l : WL M) (v : WS M) (S : ∀ k : WK M, List (WΓ M k)) :
    (wrapTM M).step ⟨some l, v, S⟩ = some (TM2.stepAux (wrapProg M l) v S) := rfl

private lemma mkStk_k0 (s0 : List (M.tm.Γ M.tm.k₀)) (sc sr s1 s2 : List Bool) :
    mkStk M s0 sc sr s1 s2 (.inl M.tm.k₀) = s0 := by
  simp [mkStk]

private lemma update_mkStk_k0 (s0 s0' : List (M.tm.Γ M.tm.k₀)) (sc sr s1 s2 : List Bool) :
    Function.update (mkStk M s0 sc sr s1 s2) (.inl M.tm.k₀) s0' =
      mkStk M s0' sc sr s1 s2 := by
  funext k
  cases k with
  | inl k =>
    by_cases h : k = M.tm.k₀
    · subst h; simp [Function.update, mkStk]
    · simp [Function.update, mkStk, h]
  | inr k => cases k <;> simp [Function.update, mkStk]

private lemma update_mkStk_copy (s0 : List (M.tm.Γ M.tm.k₀)) (sc sc' sr s1 s2 : List Bool) :
    Function.update (mkStk M s0 sc sr s1 s2) (.inr .copy) sc' =
      mkStk M s0 sc' sr s1 s2 := by
  funext k
  cases k with
  | inl _ => simp [Function.update, mkStk]
  | inr k => cases k <;> simp [Function.update, mkStk]

private lemma update_mkStk_rev (s0 : List (M.tm.Γ M.tm.k₀)) (sc sr sr' s1 s2 : List Bool) :
    Function.update (mkStk M s0 sc sr s1 s2) (.inr .rev) sr' =
      mkStk M s0 sc sr' s1 s2 := by
  funext k
  cases k with
  | inl _ => simp [Function.update, mkStk]
  | inr k => cases k <;> simp [Function.update, mkStk]

private lemma update_mkStk_n1 (s0 : List (M.tm.Γ M.tm.k₀)) (sc sr s1 s1' s2 : List Bool) :
    Function.update (mkStk M s0 sc sr s1 s2) (.inr .n1) s1' =
      mkStk M s0 sc sr s1' s2 := by
  funext k
  cases k with
  | inl _ => simp [Function.update, mkStk]
  | inr k => cases k <;> simp [Function.update, mkStk]

private lemma update_mkStk_n2 (s0 : List (M.tm.Γ M.tm.k₀)) (sc sr s1 s2 s2' : List Bool) :
    Function.update (mkStk M s0 sc sr s1 s2) (.inr .n2) s2' =
      mkStk M s0 sc sr s1 s2' := by
  funext k
  cases k with
  | inl _ => simp [Function.update, mkStk]
  | inr k => cases k <;> simp [Function.update, mkStk]

private lemma initList_wrapTM (s0 : List (M.tm.Γ M.tm.k₀)) :
    initList (wrapTM M) s0 = ⟨some (.inr .dup1), (M.tm.initialState, none, none),
      mkStk M s0 [] [] [] []⟩ := by
  unfold initList
  congr 1
  funext k
  cases k with
  | inl k =>
    by_cases h : k = M.tm.k₀
    · subst h; simp [wrapTM, mkStk]; rfl
    · simp [wrapTM, mkStk, h]
  | inr k => cases k <;> simp [wrapTM, mkStk]

private lemma mkStk_eq_liftInit (s0 : List (M.tm.Γ M.tm.k₀)) :
    mkStk M s0 [] [] [] [] = liftStk M (initList M.tm s0).stk := by
  funext k
  cases k with
  | inl k =>
    by_cases h : k = M.tm.k₀
    · subst h; simp [mkStk, liftStk, initList]
    · simp [mkStk, liftStk, initList, h]
  | inr k => cases k <;> rfl

private lemma update_mkStk_empty_k1 (s : List (M.tm.Γ M.tm.k₁)) :
    Function.update (mkStk M [] [] [] [] []) (.inl M.tm.k₁) s = (haltList (wrapTM M) s).stk := by
  funext k
  cases k with
  | inl k =>
    by_cases h : k = M.tm.k₁
    · subst h; simp [Function.update, haltList, wrapTM]; rfl
    · by_cases h0 : k = M.tm.k₀
      · subst h0; simp [Function.update, haltList, wrapTM, mkStk, h]
      · simp [Function.update, haltList, wrapTM, mkStk, h, h0]
  | inr k => cases k <;> simp [Function.update, haltList, wrapTM, mkStk]

private lemma update_liftStk (S : ∀ k : M.tm.K, List (M.tm.Γ k)) (k : M.tm.K) (xs : List (M.tm.Γ k)) :
    Function.update (liftStk M S) (.inl k) xs = liftStk M (Function.update S k xs) := by
  funext k'
  cases k' with
  | inl k' =>
    by_cases h : k' = k
    · subst h; simp [Function.update, liftStk]
    · simp [Function.update, liftStk, h]
  | inr _ => simp [Function.update, liftStk]

private lemma stepAux_liftStmt (q : TM2.Stmt M.tm.Γ M.tm.Λ M.tm.σ)
    (v : M.tm.σ) (S : ∀ k : M.tm.K, List (M.tm.Γ k)) :
    TM2.stepAux (liftStmt M q) (v, none, none) (liftStk M S) =
    liftCfg M (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push k f q ih =>
    simp only [liftStmt, TM2.stepAux]
    have hupd : Function.update (liftStk M S) (.inl k) (f v :: liftStk M S (.inl k)) =
        liftStk M (Function.update S k (f v :: S k)) := update_liftStk M S k (f v :: S k)
    rw [hupd]
    exact ih v (Function.update S k (f v :: S k))
  | peek k f q ih =>
    simp only [liftStmt, TM2.stepAux, liftStk]
    exact ih (f v (S k).head?) S
  | pop k f q ih =>
    simp only [liftStmt, TM2.stepAux]
    have hupd : Function.update (liftStk M S) (.inl k) (liftStk M S (.inl k)).tail =
        liftStk M (Function.update S k (S k).tail) := update_liftStk M S k (S k).tail
    rw [hupd]
    exact ih (f v (S k).head?) (Function.update S k (S k).tail)
  | load f q ih =>
    simp only [liftStmt, TM2.stepAux]
    exact ih (f v) S
  | branch f q1 q2 ih1 ih2 =>
    simp only [liftStmt, TM2.stepAux]
    cases f v
    · exact ih2 v S
    · exact ih1 v S
  | goto f => rfl
  | halt => rfl

private lemma step_liftCfg (c : M.tm.Cfg) :
    (wrapTM M).step (liftCfg M c) = (M.tm.step c).map (liftCfg M) := by
  cases c with
  | mk l v S =>
    cases l with
    | none => rfl
    | some l =>
      change some (TM2.stepAux (liftStmt M (M.tm.m l)) (v, none, none) (liftStk M S)) =
        some (liftCfg M (TM2.stepAux (M.tm.m l) v S))
      exact congrArg some (stepAux_liftStmt M (M.tm.m l) v S)

private lemma evals_lift (n : ℕ) (c : M.tm.Cfg) :
    (flip bind (wrapTM M).step)^[n] (some (liftCfg M c)) =
      ((flip bind M.tm.step)^[n] (some c)).map (liftCfg M) := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    have hb1 : flip bind (wrapTM M).step (some (liftCfg M c)) = (wrapTM M).step (liftCfg M c) := rfl
    have hb2 : flip bind M.tm.step (some c) = M.tm.step c := rfl
    rw [hb1, hb2, step_liftCfg]
    cases h : M.tm.step c with
    | none =>
      simp only [Option.map_none]
      clear ih h
      induction n with
      | zero => rfl
      | succ n ihn =>
        rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
        have hn1 : flip bind (wrapTM M).step none = none := rfl
        have hn2 : flip bind M.tm.step none = none := rfl
        rw [hn1, hn2]
        exact ihn
    | some c' =>
      simpa using ih c'

private lemma liftCfg_haltList (s : List (M.tm.Γ M.tm.k₁)) :
    liftCfg M (haltList M.tm s) = haltList (wrapTM M) s := by
  unfold liftCfg haltList
  congr 1
  funext k
  cases k with
  | inl k =>
    by_cases h : k = M.tm.k₁
    · subst h; simp [liftStk, wrapTM]; rfl
    · simp [liftStk, wrapTM, h]
  | inr k => cases k <;> simp [liftStk, wrapTM]

private def evals_mono {c₁ : WCfg M} {c₂ : Option (WCfg M)} {m₁ m₂ : ℕ}
    (h : EvalsToInTime (wrapTM M).step c₁ c₂ m₁) (hle : m₁ ≤ m₂) :
    EvalsToInTime (wrapTM M).step c₁ c₂ m₂ :=
  ⟨h.toEvalsTo, le_trans h.steps_le_m hle⟩

private def evals_one {c₁ c₂ : WCfg M} (h : (wrapTM M).step c₁ = some c₂) :
    EvalsToInTime (wrapTM M).step c₁ (some c₂) 1 :=
  ⟨⟨1, h⟩, le_rfl⟩

-- Phase 1a: dup1 pops k0 into rev
private lemma run_dup1 (xs : List Bool) (sr : List Bool) (v : WS M) :
    ∃ v' : WS M, Nonempty (EvalsToInTime (wrapTM M).step
      ⟨some (.inr .dup1), v, mkStk M (xs.map M.inputAlphabet.symm) [] sr [] []⟩
      (some ⟨some (.inr .dup2), v', mkStk M [] [] (xs.reverse ++ sr) [] []⟩)
      (xs.length + 1)) := by
  induction xs generalizing sr v with
  | nil =>
    refine ⟨(v.1, none, v.2.2), ⟨evals_one M ?_⟩⟩
    rw [step_wrapTM]; simp [wrapProg, auxProg, TM2.stepAux, mkStk_k0, update_mkStk_k0]; rfl
  | cons b xs ih =>
    have h1 : (wrapTM M).step
        ⟨some (.inr .dup1), v, mkStk M ((b :: xs).map M.inputAlphabet.symm) [] sr [] []⟩ =
        some ⟨some (.inr .dup1), (v.1, some b, v.2.2),
          mkStk M (xs.map M.inputAlphabet.symm) [] (b :: sr) [] []⟩ := by
      rw [step_wrapTM]; simp [wrapProg, auxProg, TM2.stepAux,
        update_mkStk_k0, update_mkStk_rev, mkStk]; rfl
    obtain ⟨v', ⟨h2⟩⟩ := ih (b :: sr) (v.1, some b, v.2.2)
    refine ⟨v', ⟨?_⟩⟩
    have ht := EvalsToInTime.trans (wrapTM M).step 1 (xs.length + 1) _ _ _ (evals_one M h1) h2
    have hrev : xs.reverse ++ (b :: sr) = (b :: xs).reverse ++ sr := by
      simp [List.reverse_cons, List.append_assoc]
    rw [hrev] at ht
    exact evals_mono M ht (by simp only [List.length_cons]; omega)

-- Phase 1b: dup2 pops rev into both k0 and copy
private lemma run_dup2 (xs acc : List Bool) (v : WS M) :
    ∃ v' : WS M, Nonempty (EvalsToInTime (wrapTM M).step
      ⟨some (.inr .dup2), v, mkStk M (acc.map M.inputAlphabet.symm) acc xs [] []⟩
      (some ⟨some (.inr .parse1), v',
        mkStk M ((xs.reverse ++ acc).map M.inputAlphabet.symm) (xs.reverse ++ acc) [] [] []⟩)
      (xs.length + 1)) := by
  induction xs generalizing acc v with
  | nil =>
    refine ⟨(v.1, none, v.2.2), ⟨evals_one M ?_⟩⟩
    rw [step_wrapTM]; simp [wrapProg, auxProg, TM2.stepAux, mkStk, update_mkStk_rev]; rfl
  | cons b xs ih =>
    have h1 : (wrapTM M).step
        ⟨some (.inr .dup2), v, mkStk M (acc.map M.inputAlphabet.symm) acc (b :: xs) [] []⟩ =
        some ⟨some (.inr .dup2), (v.1, some b, v.2.2),
          mkStk M ((b :: acc).map M.inputAlphabet.symm) (b :: acc) xs [] []⟩ := by
      rw [step_wrapTM]; simp [wrapProg, auxProg, TM2.stepAux, mkStk,
        update_mkStk_rev, update_mkStk_k0, update_mkStk_copy]; rfl
    obtain ⟨v', ⟨h2⟩⟩ := ih (b :: acc) (v.1, some b, v.2.2)
    refine ⟨v', ⟨?_⟩⟩
    have ht := EvalsToInTime.trans (wrapTM M).step 1 (xs.length + 1) _ _ _ (evals_one M h1) h2
    have hrev : xs.reverse ++ (b :: acc) = (b :: xs).reverse ++ acc := by
      simp [List.reverse_cons, List.append_assoc]
    rw [hrev] at ht
    exact evals_mono M ht (by simp only [List.length_cons]; omega)

-- Phase 2: parse1 extracts u from delimit (delimit u ++ v) ++ w into n1
private lemma run_parse1 (s0 : List (M.tm.Γ M.tm.k₀)) (u rem w acc : List Bool) (v : WS M) :
    ∃ v' : WS M, Nonempty (EvalsToInTime (wrapTM M).step
      ⟨some (.inr .parse1), v, mkStk M s0 (delimit (delimit u ++ rem) ++ w) [] acc []⟩
      (some ⟨some (.inr .skip1), v', mkStk M s0 (delimit rem ++ w) [] (u.reverse ++ acc) []⟩)
      (u.length + 1)) := by
  induction u generalizing acc v with
  | nil =>
    refine ⟨(v.1, some false, v.2.2), ⟨evals_one M ?_⟩⟩
    rw [step_wrapTM]; simp [wrapProg, auxProg, TM2.stepAux, delimit, mkStk,
      update_mkStk_copy]; rfl
  | cons b u ih =>
    have h1 : (wrapTM M).step
        ⟨some (.inr .parse1), v, mkStk M s0 (delimit (delimit (b :: u) ++ rem) ++ w) [] acc []⟩ =
        some ⟨some (.inr .parse1), (v.1, some true, some b),
          mkStk M s0 (delimit (delimit u ++ rem) ++ w) [] (b :: acc) []⟩ := by
      rw [step_wrapTM]; simp [wrapProg, auxProg, TM2.stepAux, delimit, mkStk,
        update_mkStk_copy, update_mkStk_n1]; rfl
    obtain ⟨v', ⟨h2⟩⟩ := ih (b :: acc) (v.1, some true, some b)
    refine ⟨v', ⟨?_⟩⟩
    have ht := EvalsToInTime.trans (wrapTM M).step 1 (u.length + 1) _ _ _ (evals_one M h1) h2
    have hrev : u.reverse ++ (b :: acc) = (b :: u).reverse ++ acc := by
      simp [List.reverse_cons, List.append_assoc]
    rw [hrev] at ht
    exact evals_mono M ht (by simp only [List.length_cons]; omega)

-- Phase 3: skip1 consumes delimit rem from copy
private lemma run_skip1 (s0 : List (M.tm.Γ M.tm.k₀)) (rem w s1 : List Bool) (v : WS M) :
    ∃ v' : WS M, Nonempty (EvalsToInTime (wrapTM M).step
      ⟨some (.inr .skip1), v, mkStk M s0 (delimit rem ++ w) [] s1 []⟩
      (some ⟨some (.inr .parse2), v', mkStk M s0 w [] s1 []⟩)
      (rem.length + 1)) := by
  induction rem generalizing v with
  | nil =>
    refine ⟨(v.1, some false, v.2.2), ⟨evals_one M ?_⟩⟩
    rw [step_wrapTM]; simp [wrapProg, auxProg, TM2.stepAux, delimit, mkStk,
      update_mkStk_copy]; rfl
  | cons b rem ih =>
    have h1 : (wrapTM M).step
        ⟨some (.inr .skip1), v, mkStk M s0 (delimit (b :: rem) ++ w) [] s1 []⟩ =
        some ⟨some (.inr .skip1), (v.1, some true, v.2.2),
          mkStk M s0 (delimit rem ++ w) [] s1 []⟩ := by
      rw [step_wrapTM]; simp [wrapProg, auxProg, TM2.stepAux, delimit, mkStk,
        update_mkStk_copy]; rfl
    obtain ⟨v', ⟨h2⟩⟩ := ih (v.1, some true, v.2.2)
    refine ⟨v', ⟨?_⟩⟩
    have ht := EvalsToInTime.trans (wrapTM M).step 1 (rem.length + 1) _ _ _ (evals_one M h1) h2
    exact evals_mono M ht (by simp only [List.length_cons]; omega)

-- Phase 4: parse2 extracts u2 from delimit u2 ++ rem2 into n2
private lemma run_parse2 (s0 : List (M.tm.Γ M.tm.k₀)) (u2 rem2 s1 acc : List Bool) (v : WS M) :
    ∃ v' : WS M, Nonempty (EvalsToInTime (wrapTM M).step
      ⟨some (.inr .parse2), v, mkStk M s0 (delimit u2 ++ rem2) [] s1 acc⟩
      (some ⟨some (.inr .clearCopy), v', mkStk M s0 rem2 [] s1 (u2.reverse ++ acc)⟩)
      (u2.length + 1)) := by
  induction u2 generalizing acc v with
  | nil =>
    refine ⟨(v.1, some false, v.2.2), ⟨evals_one M ?_⟩⟩
    rw [step_wrapTM]; simp [wrapProg, auxProg, TM2.stepAux, delimit, mkStk,
      update_mkStk_copy]; rfl
  | cons b u2 ih =>
    have h1 : (wrapTM M).step
        ⟨some (.inr .parse2), v, mkStk M s0 (delimit (b :: u2) ++ rem2) [] s1 acc⟩ =
        some ⟨some (.inr .parse2), (v.1, some true, some b),
          mkStk M s0 (delimit u2 ++ rem2) [] s1 (b :: acc)⟩ := by
      rw [step_wrapTM]; simp [wrapProg, auxProg, TM2.stepAux, delimit, mkStk,
        update_mkStk_copy, update_mkStk_n2]; rfl
    obtain ⟨v', ⟨h2⟩⟩ := ih (b :: acc) (v.1, some true, some b)
    refine ⟨v', ⟨?_⟩⟩
    have ht := EvalsToInTime.trans (wrapTM M).step 1 (u2.length + 1) _ _ _ (evals_one M h1) h2
    have hrev : u2.reverse ++ (b :: acc) = (b :: u2).reverse ++ acc := by
      simp [List.reverse_cons, List.append_assoc]
    rw [hrev] at ht
    exact evals_mono M ht (by simp only [List.length_cons]; omega)

-- Phase 5: clearCopy empties copy
private lemma run_clearCopy (s0 : List (M.tm.Γ M.tm.k₀)) (rem2 s1 s2 : List Bool) (v : WS M) :
    ∃ v' : WS M, Nonempty (EvalsToInTime (wrapTM M).step
      ⟨some (.inr .clearCopy), v, mkStk M s0 rem2 [] s1 s2⟩
      (some ⟨some (.inr .checkZero), v', mkStk M s0 [] [] s1 s2⟩)
      (rem2.length + 1)) := by
  induction rem2 generalizing v with
  | nil =>
    refine ⟨(v.1, none, v.2.2), ⟨evals_one M ?_⟩⟩
    rw [step_wrapTM]; simp [wrapProg, auxProg, TM2.stepAux, mkStk, update_mkStk_copy]; rfl
  | cons b rem2 ih =>
    have h1 : (wrapTM M).step
        ⟨some (.inr .clearCopy), v, mkStk M s0 (b :: rem2) [] s1 s2⟩ =
        some ⟨some (.inr .clearCopy), (v.1, some b, v.2.2),
          mkStk M s0 rem2 [] s1 s2⟩ := by
      rw [step_wrapTM]; simp [wrapProg, auxProg, TM2.stepAux, mkStk, update_mkStk_copy]; rfl
    obtain ⟨v', ⟨h2⟩⟩ := ih (v.1, some b, v.2.2)
    refine ⟨v', ⟨?_⟩⟩
    have ht := EvalsToInTime.trans (wrapTM M).step 1 (rem2.length + 1) _ _ _ (evals_one M h1) h2
    exact evals_mono M ht (by simp only [List.length_cons]; omega)

-- Phase 6: drain helpers
private lemma run_drainN1 (s0 : List (M.tm.Γ M.tm.k₀)) (s1 s2 : List Bool) (v : WS M) :
    ∃ v' : WS M, Nonempty (EvalsToInTime (wrapTM M).step
      ⟨some (.inr .drainN1), v, mkStk M s0 [] [] s1 s2⟩
      (some ⟨some (.inr .drainN2), v', mkStk M s0 [] [] [] s2⟩)
      (s1.length + 1)) := by
  induction s1 generalizing v with
  | nil =>
    refine ⟨(v.1, none, v.2.2), ⟨evals_one M ?_⟩⟩
    rw [step_wrapTM]; simp [wrapProg, auxProg, TM2.stepAux, mkStk, update_mkStk_n1]; rfl
  | cons b s1 ih =>
    have h1 : (wrapTM M).step ⟨some (.inr .drainN1), v, mkStk M s0 [] [] (b :: s1) s2⟩ =
        some ⟨some (.inr .drainN1), (v.1, some b, v.2.2), mkStk M s0 [] [] s1 s2⟩ := by
      rw [step_wrapTM]; simp [wrapProg, auxProg, TM2.stepAux, mkStk, update_mkStk_n1]; rfl
    obtain ⟨v', ⟨h2⟩⟩ := ih (v.1, some b, v.2.2)
    refine ⟨v', ⟨?_⟩⟩
    have ht := EvalsToInTime.trans (wrapTM M).step 1 (s1.length + 1) _ _ _ (evals_one M h1) h2
    exact evals_mono M ht (by simp only [List.length_cons]; omega)

private lemma run_drainN2 (s0 : List (M.tm.Γ M.tm.k₀)) (s2 : List Bool) (v : WS M) :
    ∃ v' : WS M, Nonempty (EvalsToInTime (wrapTM M).step
      ⟨some (.inr .drainN2), v, mkStk M s0 [] [] [] s2⟩
      (some ⟨some (.inr .drainK0False), v', mkStk M s0 [] [] [] []⟩)
      (s2.length + 1)) := by
  induction s2 generalizing v with
  | nil =>
    refine ⟨(v.1, none, v.2.2), ⟨evals_one M ?_⟩⟩
    rw [step_wrapTM]; simp [wrapProg, auxProg, TM2.stepAux, mkStk, update_mkStk_n2]; rfl
  | cons b s2 ih =>
    have h1 : (wrapTM M).step ⟨some (.inr .drainN2), v, mkStk M s0 [] [] [] (b :: s2)⟩ =
        some ⟨some (.inr .drainN2), (v.1, some b, v.2.2), mkStk M s0 [] [] [] s2⟩ := by
      rw [step_wrapTM]; simp [wrapProg, auxProg, TM2.stepAux, mkStk, update_mkStk_n2]; rfl
    obtain ⟨v', ⟨h2⟩⟩ := ih (v.1, some b, v.2.2)
    refine ⟨v', ⟨?_⟩⟩
    have ht := EvalsToInTime.trans (wrapTM M).step 1 (s2.length + 1) _ _ _ (evals_one M h1) h2
    exact evals_mono M ht (by simp only [List.length_cons]; omega)

private lemma mkStk_empty_inl (k : M.tm.K) : mkStk M [] [] [] [] [] (.inl k) = [] := by
  by_cases h : k = M.tm.k₀
  · subst h; simp [mkStk]
  · simp [mkStk, h]

private lemma mkStk_empty_k1 : mkStk M [] [] [] [] [] (.inl M.tm.k₁) = [] :=
  mkStk_empty_inl M M.tm.k₁

private lemma run_drainK0True (s0 : List (M.tm.Γ M.tm.k₀)) (v : WS M) :
    Nonempty (EvalsToInTime (wrapTM M).step
      ⟨some (.inr .drainK0True), v, mkStk M s0 [] [] [] []⟩
      (some (haltList (wrapTM M) [M.outputAlphabet.symm true]))
      (s0.length + 1)) := by
  induction s0 generalizing v with
  | nil =>
    refine ⟨evals_one M ?_⟩
    rw [step_wrapTM]
    simp only [wrapProg, auxProg, TM2.stepAux, mkStk_k0, List.head?_nil, List.tail_nil,
      Option.map_none, Option.isSome_none, cond_false, update_mkStk_k0, mkStk_empty_k1]
    exact congrArg some (congrArg (TM2.Cfg.mk none (M.tm.initialState, none, none))
      (update_mkStk_empty_k1 M [M.outputAlphabet.symm true]))
  | cons x s0 ih =>
    have h1 : (wrapTM M).step ⟨some (.inr .drainK0True), v, mkStk M (x :: s0) [] [] [] []⟩ =
        some ⟨some (.inr .drainK0True), (v.1, some (M.inputAlphabet x), v.2.2),
          mkStk M s0 [] [] [] []⟩ := by
      rw [step_wrapTM]; simp [wrapProg, auxProg, TM2.stepAux, mkStk_k0, update_mkStk_k0]; rfl
    obtain ⟨h2⟩ := ih (v.1, some (M.inputAlphabet x), v.2.2)
    refine ⟨?_⟩
    have ht := EvalsToInTime.trans (wrapTM M).step 1 (s0.length + 1) _ _ _ (evals_one M h1) h2
    exact evals_mono M ht (by simp only [List.length_cons]; omega)

private lemma run_drainK0False (s0 : List (M.tm.Γ M.tm.k₀)) (v : WS M) :
    Nonempty (EvalsToInTime (wrapTM M).step
      ⟨some (.inr .drainK0False), v, mkStk M s0 [] [] [] []⟩
      (some (haltList (wrapTM M) [M.outputAlphabet.symm false]))
      (s0.length + 1)) := by
  induction s0 generalizing v with
  | nil =>
    refine ⟨evals_one M ?_⟩
    rw [step_wrapTM]
    simp only [wrapProg, auxProg, TM2.stepAux, mkStk_k0, List.head?_nil, List.tail_nil,
      Option.map_none, Option.isSome_none, cond_false, update_mkStk_k0, mkStk_empty_k1]
    exact congrArg some (congrArg (TM2.Cfg.mk none (M.tm.initialState, none, none))
      (update_mkStk_empty_k1 M [M.outputAlphabet.symm false]))
  | cons x s0 ih =>
    have h1 : (wrapTM M).step ⟨some (.inr .drainK0False), v, mkStk M (x :: s0) [] [] [] []⟩ =
        some ⟨some (.inr .drainK0False), (v.1, some (M.inputAlphabet x), v.2.2),
          mkStk M s0 [] [] [] []⟩ := by
      rw [step_wrapTM]; simp [wrapProg, auxProg, TM2.stepAux, mkStk_k0, update_mkStk_k0]; rfl
    obtain ⟨h2⟩ := ih (v.1, some (M.inputAlphabet x), v.2.2)
    refine ⟨?_⟩
    have ht := EvalsToInTime.trans (wrapTM M).step 1 (s0.length + 1) _ _ _ (evals_one M h1) h2
    exact evals_mono M ht (by simp only [List.length_cons]; omega)

-- Phase 6b: cmp when s1 = s2
private lemma run_cmp_eq (s0 : List (M.tm.Γ M.tm.k₀)) (s : List Bool) (v : WS M) :
    Nonempty (EvalsToInTime (wrapTM M).step
      ⟨some (.inr .cmp), v, mkStk M s0 [] [] s s⟩
      (some (liftCfg M (initList M.tm s0)))
      (s.length + 1)) := by
  induction s generalizing v with
  | nil =>
    refine ⟨evals_one M ?_⟩
    rw [step_wrapTM]
    simp only [wrapProg, auxProg, TM2.stepAux, mkStk, List.head?_nil, List.tail_nil,
      update_mkStk_n1, update_mkStk_n2, Option.isNone_none, Bool.and_self, cond_true]
    exact congrArg some (congrArg (TM2.Cfg.mk (some (Sum.inl M.tm.main)) (M.tm.initialState, none, none))
      (mkStk_eq_liftInit M s0))
  | cons b s ih =>
    have h1 : (wrapTM M).step ⟨some (.inr .cmp), v, mkStk M s0 [] [] (b :: s) (b :: s)⟩ =
        some ⟨some (.inr .cmp), (v.1, some b, some b), mkStk M s0 [] [] s s⟩ := by
      rw [step_wrapTM]; simp [wrapProg, auxProg, TM2.stepAux, mkStk, update_mkStk_n1,
        update_mkStk_n2]; rfl
    obtain ⟨h2⟩ := ih (v.1, some b, some b)
    refine ⟨?_⟩
    have ht := EvalsToInTime.trans (wrapTM M).step 1 (s.length + 1) _ _ _ (evals_one M h1) h2
    exact evals_mono M ht (by simp only [List.length_cons]; omega)

-- Phase 6c: cmp when s1 ≠ s2 -> drains n1, n2, k0 and outputs false
private lemma run_cmp_ne (s0 : List (M.tm.Γ M.tm.k₀)) (s1 s2 : List Bool) (hne : s1 ≠ s2) (v : WS M) :
    Nonempty (EvalsToInTime (wrapTM M).step
      ⟨some (.inr .cmp), v, mkStk M s0 [] [] s1 s2⟩
      (some (haltList (wrapTM M) [M.outputAlphabet.symm false]))
      (s1.length + s2.length + s0.length + 4)) := by
  induction s1 generalizing s2 v with
  | nil =>
    cases s2 with
    | nil => exact absurd rfl hne
    | cons b2 t2 =>
      have h1 : (wrapTM M).step ⟨some (.inr .cmp), v, mkStk M s0 [] [] [] (b2 :: t2)⟩ =
          some ⟨some (.inr .drainN1), (v.1, none, some b2), mkStk M s0 [] [] [] t2⟩ := by
        rw [step_wrapTM]; simp [wrapProg, auxProg, TM2.stepAux, mkStk,
          update_mkStk_n1, update_mkStk_n2]; rfl
      obtain ⟨v1, ⟨h2⟩⟩ := run_drainN1 M s0 [] t2 (v.1, none, some b2)
      obtain ⟨v2, ⟨h3⟩⟩ := run_drainN2 M s0 t2 v1
      obtain ⟨h4⟩ := run_drainK0False M s0 v2
      refine ⟨?_⟩
      have h12 := EvalsToInTime.trans (wrapTM M).step 1 _ _ _ _ (evals_one M h1) h2
      have h123 := EvalsToInTime.trans (wrapTM M).step _ _ _ _ _ h12 h3
      have h1234 := EvalsToInTime.trans (wrapTM M).step _ _ _ _ _ h123 h4
      exact evals_mono M h1234 (by simp only [List.length_nil, List.length_cons]; omega)
  | cons b1 t1 ih =>
    cases s2 with
    | nil =>
      have h1 : (wrapTM M).step ⟨some (.inr .cmp), v, mkStk M s0 [] [] (b1 :: t1) []⟩ =
          some ⟨some (.inr .drainN1), (v.1, some b1, none), mkStk M s0 [] [] t1 []⟩ := by
        rw [step_wrapTM]; simp [wrapProg, auxProg, TM2.stepAux, mkStk,
          update_mkStk_n1, update_mkStk_n2]; rfl
      obtain ⟨v1, ⟨h2⟩⟩ := run_drainN1 M s0 t1 [] (v.1, some b1, none)
      obtain ⟨v2, ⟨h3⟩⟩ := run_drainN2 M s0 [] v1
      obtain ⟨h4⟩ := run_drainK0False M s0 v2
      refine ⟨?_⟩
      have h12 := EvalsToInTime.trans (wrapTM M).step 1 _ _ _ _ (evals_one M h1) h2
      have h123 := EvalsToInTime.trans (wrapTM M).step _ _ _ _ _ h12 h3
      have h1234 := EvalsToInTime.trans (wrapTM M).step _ _ _ _ _ h123 h4
      exact evals_mono M h1234 (by simp only [List.length_nil, List.length_cons]; omega)
    | cons b2 t2 =>
      by_cases hb : b1 = b2
      · subst hb
        have htne : t1 ≠ t2 := fun h => hne (by rw [h])
        have h1 : (wrapTM M).step ⟨some (.inr .cmp), v, mkStk M s0 [] [] (b1 :: t1) (b1 :: t2)⟩ =
            some ⟨some (.inr .cmp), (v.1, some b1, some b1), mkStk M s0 [] [] t1 t2⟩ := by
          rw [step_wrapTM]; simp [wrapProg, auxProg, TM2.stepAux, mkStk,
            update_mkStk_n1, update_mkStk_n2]; rfl
        obtain ⟨h2⟩ := ih t2 htne (v.1, some b1, some b1)
        refine ⟨?_⟩
        have ht := EvalsToInTime.trans (wrapTM M).step 1 _ _ _ _ (evals_one M h1) h2
        exact evals_mono M ht (by simp only [List.length_cons]; omega)
      · have h1 : (wrapTM M).step ⟨some (.inr .cmp), v, mkStk M s0 [] [] (b1 :: t1) (b2 :: t2)⟩ =
            some ⟨some (.inr .drainN1), (v.1, some b1, some b2), mkStk M s0 [] [] t1 t2⟩ := by
          have hbeq : ((some b1 : Option Bool) == some b2) = false := by
            cases b1 <;> cases b2 <;> simp_all
          rw [step_wrapTM]; simp [wrapProg, auxProg, TM2.stepAux, mkStk,
            update_mkStk_n1, update_mkStk_n2, hbeq]; rfl
        obtain ⟨v1, ⟨h2⟩⟩ := run_drainN1 M s0 t1 t2 (v.1, some b1, some b2)
        obtain ⟨v2, ⟨h3⟩⟩ := run_drainN2 M s0 t2 v1
        obtain ⟨h4⟩ := run_drainK0False M s0 v2
        refine ⟨?_⟩
        have h12 := EvalsToInTime.trans (wrapTM M).step 1 _ _ _ _ (evals_one M h1) h2
        have h123 := EvalsToInTime.trans (wrapTM M).step _ _ _ _ _ h12 h3
        have h1234 := EvalsToInTime.trans (wrapTM M).step _ _ _ _ _ h123 h4
        exact evals_mono M h1234 (by simp only [List.length_cons]; omega)

private lemma length_delimit (l : List Bool) : (delimit l).length = 2 * l.length + 1 := by
  induction l with
  | nil => rfl
  | cons _ l ih => simp [delimit, ih]; omega

private lemma encodeNat_eq_nil_iff (n : ℕ) : Computability.encodeNat n = [] ↔ n = 0 := by
  constructor
  · intro h
    have h0 : Computability.encodeNat 0 = [] := rfl
    exact Computability.encodingNatBool.encode_injective (h.trans h0.symm)
  · rintro rfl; rfl

private lemma encodeNat_eq_iff (m n : ℕ) :
    Computability.encodeNat m = Computability.encodeNat n ↔ m = n :=
  ⟨fun h => Computability.encodingNatBool.encode_injective h, congrArg _⟩

private noncomputable def wrapPoly : Polynomial ℕ :=
  Polynomial.C 12 * Polynomial.X + Polynomial.C 15 + M.time

private noncomputable def wrapComputable :
    TM2ComputableInPolyTime encodeGraphPair encodeBool
      (fun p =>
        if p.1.n = 0 ∧ p.2.n = 0 then true
        else if p.1.n ≠ p.2.n then false
        else a p) where
  tm := wrapTM M
  inputAlphabet := M.inputAlphabet
  outputAlphabet := M.outputAlphabet
  time := wrapPoly M
  outputsFun := fun p => by
    let xs := encodeGraphPair p
    let s0 := xs.map M.inputAlphabet.symm
    let u1 := Computability.encodeNat p.1.n
    let v1 := adjBits p.1
    let u2 := Computability.encodeNat p.2.n
    let v2 := adjBits p.2
    have hxs : xs = delimit (delimit u1 ++ v1) ++ (delimit u2 ++ v2) := rfl
    have hlen_u1 : u1.length ≤ xs.length := by
      rw [hxs]; simp [List.length_append, length_delimit]; omega
    have hlen_v1 : v1.length ≤ xs.length := by
      rw [hxs]; simp [List.length_append, length_delimit]; omega
    have hlen_u2 : u2.length ≤ xs.length := by
      rw [hxs]; simp [List.length_append, length_delimit]; omega
    have hlen_v2 : v2.length ≤ xs.length := by
      rw [hxs]; simp [List.length_append, length_delimit]; omega
    have hs0len : s0.length = xs.length := List.length_map _
    have hpoly : (wrapPoly M).eval xs.length = 12 * xs.length + 15 + M.time.eval xs.length := by
      simp [wrapPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X]
    -- Run Phases 1..5 to reach checkZero with n1 = u1.reverse, n2 = u2.reverse, k0 = s0
    have hpre : ∃ v5 : WS M, Nonempty (EvalsToInTime (wrapTM M).step
        (initList (wrapTM M) s0)
        (some ⟨some (.inr .checkZero), v5, mkStk M s0 [] [] u1.reverse u2.reverse⟩)
        (6 * xs.length + 6)) := by
      rw [initList_wrapTM]
      obtain ⟨v1s, ⟨h1⟩⟩ := run_dup1 M xs [] (M.tm.initialState, none, none)
      simp only [List.append_nil] at h1
      obtain ⟨v2s, ⟨h2⟩⟩ := run_dup2 M xs.reverse [] v1s
      simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at h2
      have h2' : EvalsToInTime (wrapTM M).step
          ⟨some (.inr .dup2), v1s, mkStk M [] [] xs.reverse [] []⟩
          (some ⟨some (.inr .parse1), v2s, mkStk M s0 (delimit (delimit u1 ++ v1) ++ (delimit u2 ++ v2)) [] [] []⟩)
          (xs.length + 1) := by
        simpa [s0, hxs] using h2
      obtain ⟨v3s, ⟨h3⟩⟩ := run_parse1 M s0 u1 v1 (delimit u2 ++ v2) [] v2s
      simp only [List.append_nil] at h3
      obtain ⟨v4s, ⟨h4⟩⟩ := run_skip1 M s0 v1 (delimit u2 ++ v2) u1.reverse v3s
      obtain ⟨v5s, ⟨h5⟩⟩ := run_parse2 M s0 u2 v2 u1.reverse [] v4s
      simp only [List.append_nil] at h5
      obtain ⟨v6s, ⟨h6⟩⟩ := run_clearCopy M s0 v2 u1.reverse u2.reverse v5s
      have h12 := EvalsToInTime.trans (wrapTM M).step _ _ _ _ _ h1 h2'
      have h123 := EvalsToInTime.trans (wrapTM M).step _ _ _ _ _ h12 h3
      have h1234 := EvalsToInTime.trans (wrapTM M).step _ _ _ _ _ h123 h4
      have h12345 := EvalsToInTime.trans (wrapTM M).step _ _ _ _ _ h1234 h5
      have h123456 := EvalsToInTime.trans (wrapTM M).step _ _ _ _ _ h12345 h6
      exact ⟨v6s, ⟨evals_mono M h123456 (by omega)⟩⟩
    exact Classical.choice (by
      obtain ⟨v5, ⟨hstart⟩⟩ := hpre
      by_cases h00 : p.1.n = 0 ∧ p.2.n = 0
      · have hu1 : u1.reverse = [] := by
          simp [u1, (encodeNat_eq_nil_iff p.1.n).mpr h00.1]
        have hu2 : u2.reverse = [] := by
          simp [u2, (encodeNat_eq_nil_iff p.2.n).mpr h00.2]
        rw [hu1, hu2] at hstart
        have hcz : (wrapTM M).step ⟨some (.inr .checkZero), v5, mkStk M s0 [] [] [] []⟩ =
            some ⟨some (.inr .drainK0True), (v5.1, none, none), mkStk M s0 [] [] [] []⟩ := by
          change some (TM2.stepAux (wrapProg M (.inr .checkZero)) v5 (mkStk M s0 [] [] [] [])) = _
          simp [wrapProg, auxProg, TM2.stepAux, mkStk]; rfl
        obtain ⟨hdrain⟩ := run_drainK0True M s0 (v5.1, none, none)
        have htot := EvalsToInTime.trans (wrapTM M).step _ _ _ _ _
          (EvalsToInTime.trans (wrapTM M).step _ _ _ _ _ hstart (evals_one M hcz)) hdrain
        refine ⟨?_⟩
        show TM2OutputsInTime (wrapTM M) s0
          (some (List.map M.outputAlphabet.invFun (encodeBool
            (if p.1.n = 0 ∧ p.2.n = 0 then true else if p.1.n ≠ p.2.n then false else a p))))
          ((wrapPoly M).eval xs.length)
        rw [if_pos h00]
        exact evals_mono M htot (by rw [hpoly, hs0len]; omega)
      · have hnotboth : ¬ (u1.reverse = [] ∧ u2.reverse = []) := by
          rintro ⟨h1, h2⟩
          apply h00
          exact ⟨(encodeNat_eq_nil_iff p.1.n).mp (List.reverse_eq_nil_iff.mp h1),
                 (encodeNat_eq_nil_iff p.2.n).mp (List.reverse_eq_nil_iff.mp h2)⟩
        have hcz : (wrapTM M).step
            ⟨some (.inr .checkZero), v5, mkStk M s0 [] [] u1.reverse u2.reverse⟩ =
            some ⟨some (.inr .cmp), (v5.1, u1.reverse.head?, u2.reverse.head?),
              mkStk M s0 [] [] u1.reverse u2.reverse⟩ := by
          have hcond : (u1.getLast?.isNone && u2.getLast?.isNone) = false := by
            rw [← List.head?_reverse, ← List.head?_reverse]
            cases h1 : u1.reverse <;> cases h2 : u2.reverse
            · exact absurd ⟨h1, h2⟩ hnotboth
            · simp
            · simp
            · simp
          change some (TM2.stepAux (wrapProg M (.inr .checkZero)) v5
            (mkStk M s0 [] [] u1.reverse u2.reverse)) = _
          simp [wrapProg, auxProg, TM2.stepAux, mkStk, hcond]; rfl
        have htoCmp := EvalsToInTime.trans (wrapTM M).step _ _ _ _ _ hstart (evals_one M hcz)
        by_cases hne : p.1.n ≠ p.2.n
        · have hrevne : u1.reverse ≠ u2.reverse := fun h =>
            hne ((encodeNat_eq_iff p.1.n p.2.n).mp (List.reverse_injective h))
          obtain ⟨hcmp⟩ := run_cmp_ne M s0 u1.reverse u2.reverse hrevne
            (v5.1, u1.reverse.head?, u2.reverse.head?)
          have htot := EvalsToInTime.trans (wrapTM M).step _ _ _ _ _ htoCmp hcmp
          refine ⟨?_⟩
          show TM2OutputsInTime (wrapTM M) s0
            (some (List.map M.outputAlphabet.invFun (encodeBool
              (if p.1.n = 0 ∧ p.2.n = 0 then true else if p.1.n ≠ p.2.n then false else a p))))
            ((wrapPoly M).eval xs.length)
          rw [if_neg h00, if_pos hne]
          exact evals_mono M htot (by rw [hpoly]; simp only [List.length_reverse, hs0len]; omega)
        · have heq : p.1.n = p.2.n := not_ne_iff.mp hne
          have hreveq : u1.reverse = u2.reverse := by simp [u1, u2, heq]
          rw [hreveq] at htoCmp
          obtain ⟨hcmp⟩ := run_cmp_eq M s0 u2.reverse (v5.1, u2.reverse.head?, u2.reverse.head?)
          have hM : EvalsToInTime M.tm.step (initList M.tm s0)
              (some (haltList M.tm (List.map M.outputAlphabet.invFun (encodeBool (a p)))))
              (M.time.eval xs.length) := M.outputsFun p
          have hMlifted : EvalsToInTime (wrapTM M).step
              (liftCfg M (initList M.tm s0))
              (some (haltList (wrapTM M) (List.map M.outputAlphabet.invFun (encodeBool (a p)))))
              (M.time.eval xs.length) := by
            refine ⟨⟨hM.steps, ?_⟩, hM.steps_le_m⟩
            rw [evals_lift, hM.evals_in_steps]
            simp [Option.map_some, liftCfg_haltList]; rfl
          have h12 := EvalsToInTime.trans (wrapTM M).step _ _ _ _ _ htoCmp hcmp
          have htot := EvalsToInTime.trans (wrapTM M).step _ _ _ _ _ h12 hMlifted
          refine ⟨?_⟩
          show TM2OutputsInTime (wrapTM M) s0
            (some (List.map M.outputAlphabet.invFun (encodeBool
              (if p.1.n = 0 ∧ p.2.n = 0 then true else if p.1.n ≠ p.2.n then false else a p))))
            ((wrapPoly M).eval xs.length)
          rw [if_neg h00, if_neg hne]
          exact evals_mono M htot (by rw [hpoly]; simp only [List.length_reverse]; omega))

end Wrapper

end GraphIsoR1H2R3H1

theorem OMA.solution : OMA.R_wpc_graph_isomorphism_in_p_R1_H2_R3.H1 := by
  rintro a ⟨M⟩
  exact ⟨GraphIsoR1H2R3H1.wrapComputable M⟩
