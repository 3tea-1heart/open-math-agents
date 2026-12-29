import OMAReductions.R_wpc_factoring_in_p_R2_H1_R1
-- Credit: @Inous2018

namespace H2Aux

open Computability Turing BigOperators

local instance instKFin (M : FinTM2) : Fintype M.K := M.kFin
local instance instΛFin (M : FinTM2) : Fintype M.Λ := M.ΛFin
local instance instσFin (M : FinTM2) : Fintype M.σ := M.σFin
local instance instΓk₀Fin (M : FinTM2) : Fintype (M.Γ M.k₀) := M.Γk₀Fin

private class BitstringEncoding (α : Type) extends Computability.Encoding α Bool

namespace BitstringEncoding

private def bitEncode {α : Type} [BitstringEncoding α] (a : α) : List Bool :=
  toEncoding.encode a

private def bitDecode {α : Type} [BitstringEncoding α] (l : List Bool) : Option α :=
  toEncoding.decode l

@[simp]
private theorem bitDecode_bitEncode {α : Type} [BitstringEncoding α] (a : α) :
    bitDecode (bitEncode a) = some a :=
  toEncoding.decode_encode a

private instance : BitstringEncoding Bool where
  encode b := [b]
  decode
    | [b] => some b
    | _ => none
  decode_encode _ := rfl

private instance : BitstringEncoding (List Bool) where
  encode := id
  decode := some
  decode_encode _ := rfl

private def delimit : List Bool → List Bool
  | [] => [false]
  | b :: l => true :: b :: delimit l

private def undelimit : List Bool → Option (List Bool × List Bool)
  | false :: rest => some ([], rest)
  | true :: b :: input => (undelimit input).map fun p => (b :: p.1, p.2)
  | _ => none

@[simp]
private theorem undelimit_delimit (l rest : List Bool) :
    undelimit (delimit l ++ rest) = some (l, rest) := by
  induction l with
  | nil => rfl
  | cons b l ih => simp only [delimit, List.cons_append, undelimit, ih, Option.map_some]

@[simp]
private theorem length_delimit (l : List Bool) : (delimit l).length = 2 * l.length + 1 := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    simp only [delimit, List.length_cons, ih]
    omega

private instance {α β : Type} [BitstringEncoding α] [BitstringEncoding β] :
    BitstringEncoding (α × β) where
  encode p := delimit (bitEncode p.1) ++ bitEncode p.2
  decode input :=
    match undelimit input with
    | none => none
    | some (block, rest) =>
      match bitDecode block, bitDecode rest with
      | some a, some b => some (a, b)
      | _, _ => none
  decode_encode p := by
    simp only [undelimit_delimit, bitDecode_bitEncode]

end BitstringEncoding

open BitstringEncoding

private def IsPolyTime {α β : Type} [BitstringEncoding α] [BitstringEncoding β] (f : α → β) : Prop :=
  Nonempty (TM2ComputableInPolyTime
    (BitstringEncoding.toEncoding (α := α)).encode
    (BitstringEncoding.toEncoding (α := β)).encode f)

-- ## Section 1: Sequential composition and input-preserving execution (Worker 1)

private lemma iterate_bind_none {σ : Type*} (step : σ → Option σ) (t : ℕ) :
    (flip bind step)^[t] none = none := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply]
    exact ih

private lemma flip_bind_some {σ : Type*} (step : σ → Option σ) (x : σ) :
    flip bind step (some x) = step x := rfl

private def stmtPushes {K : Type*} {Γ : K → Type*} {Λ σ : Type*} : TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => 1 + stmtPushes q
  | .peek _ _ q => stmtPushes q
  | .pop _ _ q => stmtPushes q
  | .load _ q => stmtPushes q
  | .branch _ q₁ q₂ => max (stmtPushes q₁) (stmtPushes q₂)
  | .goto _ => 0
  | .halt => 0

private lemma stepAux_stk_length_le {K : Type*} [DecidableEq K] {Γ : K → Type*} {Λ σ : Type*}
    (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) (k : K) :
    ((TM2.stepAux q v S).stk k).length ≤ (S k).length + stmtPushes q := by
  induction q generalizing v S with
  | push k' f q ih =>
    simp only [TM2.stepAux, stmtPushes]
    have h1 := ih v (Function.update S k' (f v :: S k'))
    by_cases hk : k = k'
    · subst hk
      simp only [Function.update_self, List.length_cons] at h1
      omega
    · simp only [Function.update_of_ne hk] at h1
      omega
  | peek k' f q ih =>
    simp only [TM2.stepAux, stmtPushes]
    exact ih _ S
  | pop k' f q ih =>
    simp only [TM2.stepAux, stmtPushes]
    have h1 := ih (f v (S k').head?) (Function.update S k' (S k').tail)
    by_cases hk : k = k'
    · subst hk
      simp only [Function.update_self] at h1
      have htail : (S k).tail.length ≤ (S k).length := by cases S k <;> simp
      omega
    · simp only [Function.update_of_ne hk] at h1
      exact h1
  | load a q ih =>
    simp only [TM2.stepAux, stmtPushes]
    exact ih _ S
  | branch p q₁ q₂ ih₁ ih₂ =>
    simp only [TM2.stepAux, stmtPushes]
    cases p v
    · simp only [Bool.cond_false]
      have h2 := ih₂ v S
      omega
    · simp only [Bool.cond_true]
      have h1 := ih₁ v S
      omega
  | goto _ =>
    simp [stmtPushes]
  | halt =>
    simp [stmtPushes]

private def maxPushes (tm : FinTM2) : ℕ :=
  Finset.univ.sup fun l : tm.Λ => stmtPushes (tm.m l)

private lemma evals_stk_length_le (tm : FinTM2) (s : ℕ) (c c' : tm.Cfg)
    (heval : (flip bind tm.step)^[s] (some c) = some c') (k : tm.K) :
    (c'.stk k).length ≤ (c.stk k).length + s * maxPushes tm := by
  induction s generalizing c with
  | zero =>
    simp only [Function.iterate_zero_apply, Option.some.injEq, zero_mul, add_zero] at heval ⊢
    rw [heval]
  | succ s ih =>
    rw [Function.iterate_succ_apply, flip_bind_some] at heval
    rcases c with ⟨l_opt, v, S⟩
    rcases l_opt with _ | l
    · change (flip bind tm.step)^[s] none = some c' at heval
      rw [iterate_bind_none] at heval
      cases heval
    · change (flip bind tm.step)^[s] (some (TM2.stepAux (tm.m l) v S)) = some c' at heval
      have hrec := ih (TM2.stepAux (tm.m l) v S) heval
      have hstep := stepAux_stk_length_le (tm.m l) v S k
      have hle : stmtPushes (tm.m l) ≤ maxPushes tm :=
        Finset.le_sup (f := fun l : tm.Λ => stmtPushes (tm.m l)) (Finset.mem_univ l)
      dsimp only
      rw [Nat.succ_mul]
      omega

private lemma initList_stk_length_le (tm : FinTM2) (L : List (tm.Γ tm.k₀)) (k : tm.K) :
    ((initList tm L).stk k).length ≤ L.length := by
  by_cases hk : k = tm.k₀
  · subst hk
    simp [initList]
  · simp [initList, hk]

private lemma haltList_stk_k1 (tm : FinTM2) (L : List (tm.Γ tm.k₁)) :
    (haltList tm L).stk tm.k₁ = L := by
  simp [haltList]

private lemma poly_eval_mono (P : Polynomial ℕ) {a b : ℕ} (hab : a ≤ b) :
    P.eval a ≤ P.eval b := by
  rw [Polynomial.eval_eq_sum, Polynomial.eval_eq_sum]
  apply Finset.sum_le_sum
  intro i _
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hab i)

private def delimitRevAux : List Bool → List Bool → List Bool
  | [], acc => acc
  | b :: rest, acc => delimitRevAux rest (true :: b :: acc)

private lemma delimitRevAux_append (xs ys acc : List Bool) :
    delimitRevAux (xs ++ ys) acc = delimitRevAux ys (delimitRevAux xs acc) := by
  induction xs generalizing acc with
  | nil => rfl
  | cons b xs ih => exact ih (true :: b :: acc)

private lemma delimitRevAux_reverse (L acc : List Bool) :
    delimitRevAux L.reverse (false :: acc) = delimit L ++ acc := by
  induction L with
  | nil => rfl
  | cons b l ih =>
    simp only [List.reverse_cons, delimitRevAux_append, ih, delimitRevAux, delimit,
      List.cons_append]

private structure CompData where
  tmF : FinTM2
  tmG : FinTM2
  outF : tmF.Γ tmF.k₁ ≃ Bool
  inG : tmG.Γ tmG.k₀ ≃ Bool

private abbrev CompData.CK (C : CompData) : Type := Unit ⊕ C.tmF.K ⊕ C.tmG.K
private abbrev CompData.CΛ (C : CompData) : Type := Fin 2 ⊕ C.tmF.Λ ⊕ C.tmG.Λ
private abbrev CompData.Cσ (C : CompData) : Type := Option Bool × C.tmF.σ × C.tmG.σ
private abbrev CompData.cΓ (C : CompData) : C.CK → Type
  | Sum.inl _ => Bool
  | Sum.inr (Sum.inl kf) => C.tmF.Γ kf
  | Sum.inr (Sum.inr kg) => C.tmG.Γ kg

private def CompData.liftF (C : CompData) (next : C.CΛ) :
    TM2.Stmt C.tmF.Γ C.tmF.Λ C.tmF.σ → TM2.Stmt C.cΓ C.CΛ C.Cσ
  | .push k f q => .push (Sum.inr (Sum.inl k)) (fun v => f v.2.1) (C.liftF next q)
  | .peek k f q => .peek (Sum.inr (Sum.inl k)) (fun v o => (v.1, f v.2.1 o, v.2.2)) (C.liftF next q)
  | .pop k f q => .pop (Sum.inr (Sum.inl k)) (fun v o => (v.1, f v.2.1 o, v.2.2)) (C.liftF next q)
  | .load a q => .load (fun v => (v.1, a v.2.1, v.2.2)) (C.liftF next q)
  | .branch p q₁ q₂ => .branch (fun v => p v.2.1) (C.liftF next q₁) (C.liftF next q₂)
  | .goto l => .goto (fun v => Sum.inr (Sum.inl (l v.2.1)))
  | .halt => .goto (fun _ => next)

private def CompData.liftG (C : CompData) :
    TM2.Stmt C.tmG.Γ C.tmG.Λ C.tmG.σ → TM2.Stmt C.cΓ C.CΛ C.Cσ
  | .push k f q => .push (Sum.inr (Sum.inr k)) (fun v => f v.2.2) (C.liftG q)
  | .peek k f q => .peek (Sum.inr (Sum.inr k)) (fun v o => (v.1, v.2.1, f v.2.2 o)) (C.liftG q)
  | .pop k f q => .pop (Sum.inr (Sum.inr k)) (fun v o => (v.1, v.2.1, f v.2.2 o)) (C.liftG q)
  | .load a q => .load (fun v => (v.1, v.2.1, a v.2.2)) (C.liftG q)
  | .branch p q₁ q₂ => .branch (fun v => p v.2.2) (C.liftG q₁) (C.liftG q₂)
  | .goto l => .goto (fun v => Sum.inr (Sum.inr (l v.2.2)))
  | .halt => .halt

private def CompData.cStmt (C : CompData) : C.CΛ → TM2.Stmt C.cΓ C.CΛ C.Cσ
  | Sum.inl 0 =>
    .pop (Sum.inr (Sum.inl C.tmF.k₁)) (fun v o => (o.map C.outF.toFun, v.2.1, v.2.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inl ()) (fun v => v.1.getD false)
          (.load (fun v => (none, v.2.1, v.2.2))
            (.goto (fun _ => Sum.inl 0))))
        (.goto (fun _ => Sum.inl 1)))
  | Sum.inl 1 =>
    .pop (Sum.inl ()) (fun v o => (o, v.2.1, v.2.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inr (Sum.inr C.tmG.k₀)) (fun v => C.inG.invFun (v.1.getD false))
          (.load (fun v => (none, v.2.1, v.2.2))
            (.goto (fun _ => Sum.inl 1))))
        (.goto (fun _ => Sum.inr (Sum.inr C.tmG.main))))
  | Sum.inr (Sum.inl lf) => C.liftF (Sum.inl 0) (C.tmF.m lf)
  | Sum.inr (Sum.inr lg) => C.liftG (C.tmG.m lg)

private abbrev CompData.cTM (C : CompData) : FinTM2 where
  K := C.CK
  k₀ := Sum.inr (Sum.inl C.tmF.k₀)
  k₁ := Sum.inr (Sum.inr C.tmG.k₁)
  Γ := C.cΓ
  Λ := C.CΛ
  main := Sum.inr (Sum.inl C.tmF.main)
  σ := C.Cσ
  initialState := (none, C.tmF.initialState, C.tmG.initialState)
  Γk₀Fin := C.tmF.Γk₀Fin
  m := C.cStmt

private abbrev CompData.mkCfg (C : CompData) (l : Option C.CΛ) (v : C.Cσ)
    (S : ∀ k : C.CK, List (C.cΓ k)) : C.cTM.Cfg :=
  ⟨l, v, S⟩

private abbrev CompData.initVar (C : CompData) : C.Cσ :=
  (none, C.tmF.initialState, C.tmG.initialState)

@[simp]
private def CompData.mergeF (C : CompData)
    (Sf : ∀ kf, List (C.tmF.Γ kf)) : ∀ k : C.CK, List (C.cΓ k)
  | Sum.inr (Sum.inl kf) => Sf kf
  | _ => []

private def CompData.embedF (C : CompData) (next : C.CΛ) (v1 : Option Bool) (v3 : C.tmG.σ)
    (c : C.tmF.Cfg) : C.cTM.Cfg :=
  C.mkCfg
    (match c.l with
      | some lf => some (Sum.inr (Sum.inl lf))
      | none => some next)
    (v1, c.var, v3)
    (C.mergeF c.stk)

private lemma comp_stepAux_liftF (C : CompData) (next : C.CΛ) (v1 : Option Bool) (v3 : C.tmG.σ)
    (q : TM2.Stmt C.tmF.Γ C.tmF.Λ C.tmF.σ) (vf : C.tmF.σ) (Sf : ∀ kf, List (C.tmF.Γ kf)) :
    TM2.stepAux (C.liftF next q) (v1, vf, v3) (C.mergeF Sf) =
      C.embedF next v1 v3 (TM2.stepAux q vf Sf) := by
  induction q generalizing vf Sf with
  | push kf f q ih =>
    simp only [CompData.liftF, TM2.stepAux]
    have hupd : Function.update (C.mergeF Sf) (Sum.inr (Sum.inl kf))
        (f vf :: C.mergeF Sf (Sum.inr (Sum.inl kf))) =
        C.mergeF (Function.update Sf kf (f vf :: Sf kf)) := by
      funext k; rcases k with (_ | k' | _)
      · simp
      · by_cases hk : k' = kf
        · subst hk; simp
        · simp [hk]
      · simp
    rw [hupd]; exact ih vf _
  | peek _ _ _ ih => simp only [CompData.liftF, TM2.stepAux, CompData.mergeF]; exact ih _ Sf
  | pop kf f q ih =>
    simp only [CompData.liftF, TM2.stepAux]
    have hupd : Function.update (C.mergeF Sf) (Sum.inr (Sum.inl kf))
        (C.mergeF Sf (Sum.inr (Sum.inl kf))).tail =
        C.mergeF (Function.update Sf kf (Sf kf).tail) := by
      funext k; rcases k with (_ | k' | _)
      · simp
      · by_cases hk : k' = kf
        · subst hk; simp
        · simp [hk]
      · simp
    rw [hupd]; exact ih _ _
  | load _ _ ih => simp only [CompData.liftF, TM2.stepAux]; exact ih _ Sf
  | branch p _ _ ih₁ ih₂ =>
    simp only [CompData.liftF, TM2.stepAux]
    cases p vf
    · simp only [Bool.cond_false]; exact ih₂ vf Sf
    · simp only [Bool.cond_true]; exact ih₁ vf Sf
  | goto _ => rfl
  | halt => rfl

private lemma comp_sim_tmF (C : CompData) (v1 : Option Bool) (v3 : C.tmG.σ)
    (s : ℕ) (c c' : C.tmF.Cfg)
    (heval : (flip bind C.tmF.step)^[s] (some c) = some c') :
    (flip bind C.cTM.step)^[s] (some (C.embedF (Sum.inl 0) v1 v3 c)) =
      some (C.embedF (Sum.inl 0) v1 v3 c') := by
  induction s generalizing c with
  | zero =>
    simp only [Function.iterate_zero_apply, Option.some.injEq] at heval ⊢
    rw [heval]
  | succ s ih =>
    rw [Function.iterate_succ_apply, flip_bind_some] at heval ⊢
    rcases c with ⟨_ | lf, vf, Sf⟩
    · change (flip bind C.tmF.step)^[s] none = some c' at heval
      rw [iterate_bind_none] at heval; cases heval
    · change (flip bind C.tmF.step)^[s] (some (TM2.stepAux (C.tmF.m lf) vf Sf)) = some c' at heval
      have hstep : C.cTM.step (C.embedF (Sum.inl 0) v1 v3 ⟨some lf, vf, Sf⟩) =
          some (C.embedF (Sum.inl 0) v1 v3 (TM2.stepAux (C.tmF.m lf) vf Sf)) :=
        congrArg some (comp_stepAux_liftF C (Sum.inl 0) v1 v3 (C.tmF.m lf) vf Sf)
      rw [hstep]; exact ih _ heval

@[simp]
private def CompData.mergeG (C : CompData)
    (Sg : ∀ kg, List (C.tmG.Γ kg)) : ∀ k : C.CK, List (C.cΓ k)
  | Sum.inr (Sum.inr kg) => Sg kg
  | _ => []

private def CompData.embedG (C : CompData) (v1 : Option Bool) (v2 : C.tmF.σ)
    (c : C.tmG.Cfg) : C.cTM.Cfg :=
  C.mkCfg (c.l.map fun lg => Sum.inr (Sum.inr lg)) (v1, v2, c.var) (C.mergeG c.stk)

private lemma comp_stepAux_liftG (C : CompData) (v1 : Option Bool) (v2 : C.tmF.σ)
    (q : TM2.Stmt C.tmG.Γ C.tmG.Λ C.tmG.σ) (vg : C.tmG.σ) (Sg : ∀ kg, List (C.tmG.Γ kg)) :
    TM2.stepAux (C.liftG q) (v1, v2, vg) (C.mergeG Sg) =
      C.embedG v1 v2 (TM2.stepAux q vg Sg) := by
  induction q generalizing vg Sg with
  | push kg f q ih =>
    simp only [CompData.liftG, TM2.stepAux]
    have hupd : Function.update (C.mergeG Sg) (Sum.inr (Sum.inr kg))
        (f vg :: C.mergeG Sg (Sum.inr (Sum.inr kg))) =
        C.mergeG (Function.update Sg kg (f vg :: Sg kg)) := by
      funext k; rcases k with (_ | _ | k')
      · simp
      · simp
      · by_cases hk : k' = kg
        · subst hk; simp
        · simp [hk]
    rw [hupd]; exact ih vg _
  | peek _ _ _ ih => simp only [CompData.liftG, TM2.stepAux, CompData.mergeG]; exact ih _ Sg
  | pop kg f q ih =>
    simp only [CompData.liftG, TM2.stepAux]
    have hupd : Function.update (C.mergeG Sg) (Sum.inr (Sum.inr kg))
        (C.mergeG Sg (Sum.inr (Sum.inr kg))).tail =
        C.mergeG (Function.update Sg kg (Sg kg).tail) := by
      funext k; rcases k with (_ | _ | k')
      · simp
      · simp
      · by_cases hk : k' = kg
        · subst hk; simp
        · simp [hk]
    rw [hupd]; exact ih _ _
  | load _ _ ih => simp only [CompData.liftG, TM2.stepAux]; exact ih _ Sg
  | branch p _ _ ih₁ ih₂ =>
    simp only [CompData.liftG, TM2.stepAux]
    cases p vg
    · simp only [Bool.cond_false]; exact ih₂ vg Sg
    · simp only [Bool.cond_true]; exact ih₁ vg Sg
  | goto _ => rfl
  | halt => rfl

private lemma comp_sim_tmG (C : CompData) (v1 : Option Bool) (v2 : C.tmF.σ)
    (s : ℕ) (c c' : C.tmG.Cfg)
    (heval : (flip bind C.tmG.step)^[s] (some c) = some c') :
    (flip bind C.cTM.step)^[s] (some (C.embedG v1 v2 c)) =
      some (C.embedG v1 v2 c') := by
  induction s generalizing c with
  | zero =>
    simp only [Function.iterate_zero_apply, Option.some.injEq] at heval ⊢
    rw [heval]
  | succ s ih =>
    rw [Function.iterate_succ_apply, flip_bind_some] at heval ⊢
    rcases c with ⟨_ | lg, vg, Sg⟩
    · change (flip bind C.tmG.step)^[s] none = some c' at heval
      rw [iterate_bind_none] at heval; cases heval
    · change (flip bind C.tmG.step)^[s] (some (TM2.stepAux (C.tmG.m lg) vg Sg)) = some c' at heval
      have hstep : C.cTM.step (C.embedG v1 v2 ⟨some lg, vg, Sg⟩) =
          some (C.embedG v1 v2 (TM2.stepAux (C.tmG.m lg) vg Sg)) :=
        congrArg some (comp_stepAux_liftG C v1 v2 (C.tmG.m lg) vg Sg)
      rw [hstep]; exact ih _ heval

private lemma comp_phase0 (C : CompData) (ws : List Bool)
    (S : ∀ k : C.CK, List (C.cΓ k))
    (hw : S (Sum.inr (Sum.inl C.tmF.k₁)) = ws.map C.outF.invFun) :
    ∃ S₁ : ∀ k : C.CK, List (C.cΓ k),
      (flip bind C.cTM.step)^[ws.length + 1] (some (C.mkCfg (some (Sum.inl 0)) C.initVar S)) =
        some (C.mkCfg (some (Sum.inl 1)) C.initVar S₁) ∧
      S₁ (Sum.inr (Sum.inl C.tmF.k₁)) = [] ∧
      S₁ (Sum.inl ()) = ws.reverse ++ S (Sum.inl ()) ∧
      ∀ k, k ≠ Sum.inr (Sum.inl C.tmF.k₁) → k ≠ Sum.inl () → S₁ k = S k := by
  induction ws generalizing S with
  | nil =>
    refine ⟨Function.update S (Sum.inr (Sum.inl C.tmF.k₁)) [], ?_, by simp, by simp, ?_⟩
    · rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
      change TM2.step C.cStmt ⟨some (Sum.inl 0), C.initVar, S⟩ =
        some ⟨some (Sum.inl 1), C.initVar, Function.update S (Sum.inr (Sum.inl C.tmF.k₁)) []⟩
      simp [CompData.cStmt, hw]
    · intro k hkf1 _
      exact Function.update_of_ne hkf1 _ _
  | cons b ws ih =>
    let S' : ∀ k : C.CK, List (C.cΓ k) := Function.update
      (Function.update S (Sum.inr (Sum.inl C.tmF.k₁)) (ws.map C.outF.invFun))
      (Sum.inl ()) (b :: S (Sum.inl ()))
    have hstep : C.cTM.step (C.mkCfg (some (Sum.inl 0)) C.initVar S) =
        some (C.mkCfg (some (Sum.inl 0)) C.initVar S') := by
      change TM2.step C.cStmt ⟨some (Sum.inl 0), C.initVar, S⟩ =
        some ⟨some (Sum.inl 0), C.initVar, S'⟩
      simp [CompData.cStmt, hw, S']
    have hS'kf1 : S' (Sum.inr (Sum.inl C.tmF.k₁)) = ws.map C.outF.invFun := by simp [S']
    have hS'0 : S' (Sum.inl ()) = b :: S (Sum.inl ()) := by simp [S']
    obtain ⟨S₁, heval, h1kf1, h10, h1other⟩ := ih S' hS'kf1
    refine ⟨S₁, ?_, h1kf1, ?_, ?_⟩
    · rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep]; exact heval
    · rw [h10, hS'0, List.reverse_cons, List.append_assoc, List.singleton_append]
    · intro k hkf1 hk0
      rw [h1other k hkf1 hk0]
      simp [S', Function.update_of_ne hk0, Function.update_of_ne hkf1]

private lemma comp_phase1 (C : CompData) (zs : List Bool)
    (S : ∀ k : C.CK, List (C.cΓ k))
    (hz : S (Sum.inl ()) = zs) :
    ∃ S₂ : ∀ k : C.CK, List (C.cΓ k),
      (flip bind C.cTM.step)^[zs.length + 1] (some (C.mkCfg (some (Sum.inl 1)) C.initVar S)) =
        some (C.mkCfg (some (Sum.inr (Sum.inr C.tmG.main))) C.initVar S₂) ∧
      S₂ (Sum.inl ()) = [] ∧
      S₂ (Sum.inr (Sum.inr C.tmG.k₀)) =
        zs.reverse.map C.inG.invFun ++ S (Sum.inr (Sum.inr C.tmG.k₀)) ∧
      ∀ k, k ≠ Sum.inl () → k ≠ Sum.inr (Sum.inr C.tmG.k₀) → S₂ k = S k := by
  induction zs generalizing S with
  | nil =>
    refine ⟨Function.update S (Sum.inl ()) [], ?_, by simp, by simp, ?_⟩
    · rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
      change TM2.step C.cStmt ⟨some (Sum.inl 1), C.initVar, S⟩ =
        some ⟨some (Sum.inr (Sum.inr C.tmG.main)), C.initVar, Function.update S (Sum.inl ()) []⟩
      simp [CompData.cStmt, hz]
    · intro k hk0 _
      exact Function.update_of_ne hk0 _ _
  | cons b zs ih =>
    let S' : ∀ k : C.CK, List (C.cΓ k) := Function.update
      (Function.update S (Sum.inl ()) zs)
      (Sum.inr (Sum.inr C.tmG.k₀))
      (C.inG.invFun b :: S (Sum.inr (Sum.inr C.tmG.k₀)))
    have hstep : C.cTM.step (C.mkCfg (some (Sum.inl 1)) C.initVar S) =
        some (C.mkCfg (some (Sum.inl 1)) C.initVar S') := by
      change TM2.step C.cStmt ⟨some (Sum.inl 1), C.initVar, S⟩ =
        some ⟨some (Sum.inl 1), C.initVar, S'⟩
      simp [CompData.cStmt, hz, S']
    have hS'0 : S' (Sum.inl ()) = zs := by simp [S']
    have hS'kg0 : S' (Sum.inr (Sum.inr C.tmG.k₀)) =
        C.inG.invFun b :: S (Sum.inr (Sum.inr C.tmG.k₀)) := by simp [S']
    obtain ⟨S₂, heval, h20, h2kg0, h2other⟩ := ih S' hS'0
    refine ⟨S₂, ?_, h20, ?_, ?_⟩
    · rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep]; exact heval
    · rw [h2kg0, hS'kg0, List.reverse_cons, List.map_append, List.append_assoc, List.map_singleton,
        List.singleton_append]
    · intro k hk0 hkg0
      rw [h2other k hk0 hkg0]
      simp [S', Function.update_of_ne hkg0, Function.update_of_ne hk0]

private theorem isPolyTime_comp {α β γ : Type}
    [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]
    {f : α → β} {g : β → γ}
    (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun x => g (f x)) := by
  rcases hf with ⟨Mf⟩
  rcases hg with ⟨Mg⟩
  let C : CompData := {
    tmF := Mf.tm
    tmG := Mg.tm
    outF := Mf.outputAlphabet
    inG := Mg.inputAlphabet
  }
  let Bf : ℕ := maxPushes C.tmF
  let polyY : Polynomial ℕ := Polynomial.X + Mf.time * Polynomial.C Bf
  let totalTime : Polynomial ℕ :=
    Mf.time + Polynomial.C 2 * polyY + Polynomial.C 2 + Mg.time.comp polyY
  have hout : ∀ x : α, Nonempty (TM2OutputsInTime C.cTM
      (List.map Mf.inputAlphabet.invFun ((BitstringEncoding.toEncoding (α := α)).encode x))
      (some (List.map Mg.outputAlphabet.invFun
        ((BitstringEncoding.toEncoding (α := γ)).encode (g (f x)))))
      (totalTime.eval ((BitstringEncoding.toEncoding (α := α)).encode x).length)) := fun x => by
    let L : List Bool := bitEncode x
    let Y : List Bool := bitEncode (f x)
    let Z : List Bool := bitEncode (g (f x))
    change Nonempty (TM2OutputsInTime C.cTM (L.map Mf.inputAlphabet.invFun)
      (some (Z.map Mg.outputAlphabet.invFun)) (totalTime.eval L.length))
    have hMf_out : TM2OutputsInTime C.tmF (L.map Mf.inputAlphabet.invFun)
        (some (Y.map C.outF.invFun)) (Mf.time.eval L.length) := Mf.outputsFun x
    have hMg_out : TM2OutputsInTime C.tmG (Y.map C.inG.invFun)
        (some (Z.map Mg.outputAlphabet.invFun)) (Mg.time.eval Y.length) := Mg.outputsFun (f x)
    have hY_len : Y.length ≤ L.length + hMf_out.steps * Bf := by
      have hlen1 := evals_stk_length_le C.tmF hMf_out.steps _ _ hMf_out.evals_in_steps C.tmF.k₁
      rw [haltList_stk_k1, List.length_map] at hlen1
      have hlen0 := initList_stk_length_le C.tmF (L.map Mf.inputAlphabet.invFun) C.tmF.k₁
      rw [List.length_map] at hlen0
      exact le_trans hlen1 (Nat.add_le_add_right hlen0 _)
    have hY_poly : Y.length ≤ polyY.eval L.length := by
      have h1 : hMf_out.steps * Bf ≤ Mf.time.eval L.length * Bf :=
        Nat.mul_le_mul_right Bf hMf_out.steps_le_m
      simp only [polyY, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_mul,
        Polynomial.eval_C]
      omega
    have hMg_steps_le : hMg_out.steps ≤ (Mg.time.comp polyY).eval L.length := by
      rw [Polynomial.eval_comp]
      exact le_trans hMg_out.steps_le_m (poly_eval_mono Mg.time hY_poly)
    have hinit_eq : initList C.cTM (L.map Mf.inputAlphabet.invFun) =
        C.embedF (Sum.inl 0) none C.tmG.initialState
          (initList C.tmF (L.map Mf.inputAlphabet.invFun)) := by
      dsimp [CompData.embedF, CompData.mkCfg, initList, CompData.cTM]
      congr 1; funext k; rcases k with (_ | kf | _)
      · simp
      · by_cases hkf : kf = C.tmF.k₀
        · subst hkf; simp
        · simp [hkf]
      · simp
    have hp0 := comp_sim_tmF C none C.tmG.initialState hMf_out.steps _ _ hMf_out.evals_in_steps
    let c1 := C.embedF (Sum.inl 0) none C.tmG.initialState
      (haltList C.tmF (Y.map C.outF.invFun))
    have hc1_eq : c1 = C.mkCfg (some (Sum.inl 0)) C.initVar c1.stk := rfl
    have hc1_kf1 : c1.stk (Sum.inr (Sum.inl C.tmF.k₁)) = Y.map C.outF.invFun := by
      dsimp [c1, CompData.embedF]; simp [haltList]
    obtain ⟨S₁, hp1, hS1_kf1, hS1_0, hS1_other⟩ := comp_phase0 C Y c1.stk hc1_kf1
    have hc1_0 : c1.stk (Sum.inl ()) = [] := rfl
    rw [hc1_0, List.append_nil] at hS1_0
    obtain ⟨S₂, hp2, hS2_0, hS2_kg0, hS2_other⟩ := comp_phase1 C Y.reverse S₁ hS1_0
    have hS1_kg0 : S₁ (Sum.inr (Sum.inr C.tmG.k₀)) = [] := by
      rw [hS1_other _ (by simp) (by simp)]; rfl
    rw [List.reverse_reverse, hS1_kg0, List.append_nil] at hS2_kg0
    have hcfg3_eq : C.mkCfg (some (Sum.inr (Sum.inr C.tmG.main))) C.initVar S₂ =
        C.embedG none C.tmF.initialState (initList C.tmG (Y.map C.inG.invFun)) := by
      dsimp [CompData.embedG, CompData.mkCfg, CompData.initVar, initList]
      congr 1; funext k; rcases k with (_ | kf | kg)
      · simp [hS2_0]
      · simp only [CompData.mergeG]
        rw [hS2_other _ (by simp) (by simp)]
        by_cases hkf1 : kf = C.tmF.k₁
        · subst hkf1; exact hS1_kf1
        · rw [hS1_other _ (by simp [hkf1]) (by simp)]
          dsimp [c1, CompData.embedF, haltList]; simp [hkf1]
      · by_cases hkg0 : kg = C.tmG.k₀
        · subst hkg0; simp [hS2_kg0]
        · simp only [CompData.mergeG, hkg0, ↓reduceDIte]
          rw [hS2_other _ (by simp) (by simp [hkg0]), hS1_other _ (by simp) (by simp)]
          rfl
    have hp3 := comp_sim_tmG C none C.tmF.initialState hMg_out.steps _ _ hMg_out.evals_in_steps
    have hhalt_eq : C.embedG none C.tmF.initialState
        (haltList C.tmG (Z.map Mg.outputAlphabet.invFun)) =
        haltList C.cTM (Z.map Mg.outputAlphabet.invFun) := by
      dsimp [CompData.embedG, CompData.mkCfg, haltList, CompData.cTM]
      congr 1; funext k; rcases k with (_ | _ | kg)
      · simp
      · simp
      · by_cases hkg1 : kg = C.tmG.k₁
        · subst hkg1; simp
        · simp [hkg1]
    let e0 : StateTransition.EvalsTo C.cTM.step
        (initList C.cTM (L.map Mf.inputAlphabet.invFun)) (some c1) :=
      ⟨hMf_out.steps, by rw [hinit_eq]; exact hp0⟩
    let e1 : StateTransition.EvalsTo C.cTM.step c1
        (some (C.mkCfg (some (Sum.inr (Sum.inr C.tmG.main))) C.initVar S₂)) :=
      StateTransition.EvalsTo.trans C.cTM.step _ _ _
        ⟨Y.length + 1, by rw [hc1_eq]; exact hp1⟩
        ⟨Y.reverse.length + 1, hp2⟩
    let e2 : StateTransition.EvalsTo C.cTM.step
        (C.mkCfg (some (Sum.inr (Sum.inr C.tmG.main))) C.initVar S₂)
        (some (haltList C.cTM (Z.map Mg.outputAlphabet.invFun))) :=
      ⟨hMg_out.steps, by rw [hcfg3_eq, ← hhalt_eq]; exact hp3⟩
    let eAll := StateTransition.EvalsTo.trans C.cTM.step _ _ _ e0
      (StateTransition.EvalsTo.trans C.cTM.step _ _ _ e1 e2)
    refine ⟨⟨eAll, ?_⟩⟩
    dsimp only [eAll, e0, e1, e2, StateTransition.EvalsTo.trans]
    have hMf_le := hMf_out.steps_le_m
    simp only [List.length_reverse, totalTime, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C]
    omega
  exact ⟨{
    tm := C.cTM
    inputAlphabet := Mf.inputAlphabet
    outputAlphabet := Mg.outputAlphabet
    time := totalTime
    outputsFun := fun x => Classical.choice (hout x)
  }⟩

private structure PairIdData where
  tmF : FinTM2
  inF : tmF.Γ tmF.k₀ ≃ Bool
  outF : tmF.Γ tmF.k₁ ≃ Bool

private abbrev PairIdData.PK (D : PairIdData) : Type := Fin 4 ⊕ D.tmF.K
private abbrev PairIdData.PΛ (D : PairIdData) : Type := Fin 5 ⊕ D.tmF.Λ
private abbrev PairIdData.Pσ (D : PairIdData) : Type := Option Bool × D.tmF.σ
private abbrev PairIdData.pΓ (D : PairIdData) : D.PK → Type
  | Sum.inl _ => Bool
  | Sum.inr kf => D.tmF.Γ kf

private def PairIdData.liftF (D : PairIdData) (next : D.PΛ) :
    TM2.Stmt D.tmF.Γ D.tmF.Λ D.tmF.σ → TM2.Stmt D.pΓ D.PΛ D.Pσ
  | .push k f q => .push (Sum.inr k) (fun v => f v.2) (D.liftF next q)
  | .peek k f q => .peek (Sum.inr k) (fun v o => (v.1, f v.2 o)) (D.liftF next q)
  | .pop k f q => .pop (Sum.inr k) (fun v o => (v.1, f v.2 o)) (D.liftF next q)
  | .load a q => .load (fun v => (v.1, a v.2)) (D.liftF next q)
  | .branch p q₁ q₂ => .branch (fun v => p v.2) (D.liftF next q₁) (D.liftF next q₂)
  | .goto l => .goto (fun v => Sum.inr (l v.2))
  | .halt => .goto (fun _ => next)

private def PairIdData.pStmt (D : PairIdData) : D.PΛ → TM2.Stmt D.pΓ D.PΛ D.Pσ
  | Sum.inl 0 =>
    .pop (Sum.inl 0) (fun v o => (o, v.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inl 1) (fun v => v.1.getD false)
          (.push (Sum.inl 2) (fun v => v.1.getD false)
            (.load (fun v => (none, v.2))
              (.goto (fun _ => Sum.inl 0)))))
        (.goto (fun _ => Sum.inl 1)))
  | Sum.inl 1 =>
    .pop (Sum.inl 1) (fun v o => (o, v.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inr D.tmF.k₀) (fun v => D.inF.invFun (v.1.getD false))
          (.load (fun v => (none, v.2))
            (.goto (fun _ => Sum.inl 1))))
        (.goto (fun _ => Sum.inr D.tmF.main)))
  | Sum.inl 2 =>
    .pop (Sum.inr D.tmF.k₁) (fun v o => (o.map D.outF.toFun, v.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inl 1) (fun v => v.1.getD false)
          (.load (fun v => (none, v.2))
            (.goto (fun _ => Sum.inl 2))))
        (.goto (fun _ => Sum.inl 3)))
  | Sum.inl 3 =>
    .pop (Sum.inl 1) (fun v o => (o, v.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inl 3) (fun v => v.1.getD false)
          (.load (fun v => (none, v.2))
            (.goto (fun _ => Sum.inl 3))))
        (.push (Sum.inl 3) (fun _ => false)
          (.goto (fun _ => Sum.inl 4))))
  | Sum.inl 4 =>
    .pop (Sum.inl 2) (fun v o => (o, v.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inl 3) (fun v => v.1.getD false)
          (.push (Sum.inl 3) (fun _ => true)
            (.load (fun v => (none, v.2))
              (.goto (fun _ => Sum.inl 4)))))
        .halt)
  | Sum.inr lf => D.liftF (Sum.inl 2) (D.tmF.m lf)

private abbrev PairIdData.pTM (D : PairIdData) : FinTM2 where
  K := D.PK
  k₀ := Sum.inl 0
  k₁ := Sum.inl 3
  Γ := D.pΓ
  Λ := D.PΛ
  main := Sum.inl 0
  σ := D.Pσ
  initialState := (none, D.tmF.initialState)
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := D.pStmt

private abbrev PairIdData.mkCfg (D : PairIdData) (l : Option D.PΛ) (v : D.Pσ)
    (S : ∀ k : D.PK, List (D.pΓ k)) : D.pTM.Cfg :=
  ⟨l, v, S⟩

private abbrev PairIdData.initVar (D : PairIdData) : D.Pσ :=
  (none, D.tmF.initialState)

@[simp]
private def PairIdData.mergeF (D : PairIdData)
    (baseStk : ∀ k : D.PK, List (D.pΓ k))
    (Sf : ∀ kf, List (D.tmF.Γ kf)) : ∀ k : D.PK, List (D.pΓ k)
  | Sum.inr kf => Sf kf
  | other => baseStk other

private def PairIdData.embedF (D : PairIdData) (next : D.PΛ) (v1 : Option Bool)
    (baseStk : ∀ k : D.PK, List (D.pΓ k)) (c : D.tmF.Cfg) : D.pTM.Cfg :=
  D.mkCfg
    (match c.l with
      | some lf => some (Sum.inr lf)
      | none => some next)
    (v1, c.var)
    (D.mergeF baseStk c.stk)

private lemma pairId_stepAux_liftF (D : PairIdData) (next : D.PΛ) (v1 : Option Bool)
    (baseStk : ∀ k : D.PK, List (D.pΓ k))
    (q : TM2.Stmt D.tmF.Γ D.tmF.Λ D.tmF.σ) (vf : D.tmF.σ) (Sf : ∀ kf, List (D.tmF.Γ kf)) :
    TM2.stepAux (D.liftF next q) (v1, vf) (D.mergeF baseStk Sf) =
      D.embedF next v1 baseStk (TM2.stepAux q vf Sf) := by
  induction q generalizing vf Sf with
  | push kf f q ih =>
    simp only [PairIdData.liftF, TM2.stepAux]
    have hupd : Function.update (D.mergeF baseStk Sf) (Sum.inr kf)
        (f vf :: D.mergeF baseStk Sf (Sum.inr kf)) =
        D.mergeF baseStk (Function.update Sf kf (f vf :: Sf kf)) := by
      funext k; rcases k with (_ | k')
      · simp
      · by_cases hk : k' = kf
        · subst hk; simp
        · simp [hk]
    rw [hupd]; exact ih vf _
  | peek _ _ _ ih => simp only [PairIdData.liftF, TM2.stepAux, PairIdData.mergeF]; exact ih _ Sf
  | pop kf f q ih =>
    simp only [PairIdData.liftF, TM2.stepAux]
    have hupd : Function.update (D.mergeF baseStk Sf) (Sum.inr kf)
        (D.mergeF baseStk Sf (Sum.inr kf)).tail =
        D.mergeF baseStk (Function.update Sf kf (Sf kf).tail) := by
      funext k; rcases k with (_ | k')
      · simp
      · by_cases hk : k' = kf
        · subst hk; simp
        · simp [hk]
    rw [hupd]; exact ih _ _
  | load _ _ ih => simp only [PairIdData.liftF, TM2.stepAux]; exact ih _ Sf
  | branch p _ _ ih₁ ih₂ =>
    simp only [PairIdData.liftF, TM2.stepAux]
    cases p vf
    · simp only [Bool.cond_false]; exact ih₂ vf Sf
    · simp only [Bool.cond_true]; exact ih₁ vf Sf
  | goto _ => rfl
  | halt => rfl

private lemma pairId_sim_tmF (D : PairIdData) (v1 : Option Bool)
    (baseStk : ∀ k : D.PK, List (D.pΓ k))
    (s : ℕ) (c c' : D.tmF.Cfg)
    (heval : (flip bind D.tmF.step)^[s] (some c) = some c') :
    (flip bind D.pTM.step)^[s] (some (D.embedF (Sum.inl 2) v1 baseStk c)) =
      some (D.embedF (Sum.inl 2) v1 baseStk c') := by
  induction s generalizing c with
  | zero =>
    simp only [Function.iterate_zero_apply, Option.some.injEq] at heval ⊢
    rw [heval]
  | succ s ih =>
    rw [Function.iterate_succ_apply, flip_bind_some] at heval ⊢
    rcases c with ⟨_ | lf, vf, Sf⟩
    · change (flip bind D.tmF.step)^[s] none = some c' at heval
      rw [iterate_bind_none] at heval; cases heval
    · change (flip bind D.tmF.step)^[s] (some (TM2.stepAux (D.tmF.m lf) vf Sf)) = some c' at heval
      have hstep : D.pTM.step (D.embedF (Sum.inl 2) v1 baseStk ⟨some lf, vf, Sf⟩) =
          some (D.embedF (Sum.inl 2) v1 baseStk (TM2.stepAux (D.tmF.m lf) vf Sf)) :=
        congrArg some (pairId_stepAux_liftF D (Sum.inl 2) v1 baseStk (D.tmF.m lf) vf Sf)
      rw [hstep]; exact ih _ heval

private lemma pairId_p0 (D : PairIdData) (xs : List Bool)
    (S : ∀ k : D.PK, List (D.pΓ k)) (h0 : S (Sum.inl 0) = xs) :
    ∃ S₁ : ∀ k : D.PK, List (D.pΓ k),
      (flip bind D.pTM.step)^[xs.length + 1] (some (D.mkCfg (some (Sum.inl 0)) D.initVar S)) =
        some (D.mkCfg (some (Sum.inl 1)) D.initVar S₁) ∧
      S₁ (Sum.inl 0) = [] ∧
      S₁ (Sum.inl 1) = xs.reverse ++ S (Sum.inl 1) ∧
      S₁ (Sum.inl 2) = xs.reverse ++ S (Sum.inl 2) ∧
      ∀ k, k ≠ Sum.inl 0 → k ≠ Sum.inl 1 → k ≠ Sum.inl 2 → S₁ k = S k := by
  induction xs generalizing S with
  | nil =>
    refine ⟨Function.update S (Sum.inl 0) [], ?_, by simp, by simp, by simp, ?_⟩
    · rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
      change TM2.step D.pStmt ⟨some (Sum.inl 0), D.initVar, S⟩ =
        some ⟨some (Sum.inl 1), D.initVar, Function.update S (Sum.inl 0) []⟩
      simp [PairIdData.pStmt, h0]
    · intro k hk0 _ _
      exact Function.update_of_ne hk0 _ _
  | cons b xs ih =>
    let S' : ∀ k : D.PK, List (D.pΓ k) :=
      Function.update
        (Function.update (Function.update S (Sum.inl 0) xs) (Sum.inl 1) (b :: S (Sum.inl 1)))
        (Sum.inl 2) (b :: S (Sum.inl 2))
    have hstep : D.pTM.step (D.mkCfg (some (Sum.inl 0)) D.initVar S) =
        some (D.mkCfg (some (Sum.inl 0)) D.initVar S') := by
      change TM2.step D.pStmt ⟨some (Sum.inl 0), D.initVar, S⟩ =
        some ⟨some (Sum.inl 0), D.initVar, S'⟩
      simp [PairIdData.pStmt, h0, S']
    have hS'0 : S' (Sum.inl 0) = xs := by simp [S']
    have hS'1 : S' (Sum.inl 1) = b :: S (Sum.inl 1) := by simp [S']
    have hS'2 : S' (Sum.inl 2) = b :: S (Sum.inl 2) := by simp [S']
    obtain ⟨S₁, heval, h10, h11, h12, h1other⟩ := ih S' hS'0
    refine ⟨S₁, ?_, h10, ?_, ?_, ?_⟩
    · rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep]; exact heval
    · rw [h11, hS'1, List.reverse_cons, List.append_assoc, List.singleton_append]
    · rw [h12, hS'2, List.reverse_cons, List.append_assoc, List.singleton_append]
    · intro k hk0 hk1 hk2
      rw [h1other k hk0 hk1 hk2]
      simp [S', Function.update_of_ne hk2, Function.update_of_ne hk1, Function.update_of_ne hk0]

private lemma pairId_p1 (D : PairIdData) (ys : List Bool)
    (S : ∀ k : D.PK, List (D.pΓ k)) (h1 : S (Sum.inl 1) = ys) :
    ∃ S₂ : ∀ k : D.PK, List (D.pΓ k),
      (flip bind D.pTM.step)^[ys.length + 1] (some (D.mkCfg (some (Sum.inl 1)) D.initVar S)) =
        some (D.mkCfg (some (Sum.inr D.tmF.main)) D.initVar S₂) ∧
      S₂ (Sum.inl 1) = [] ∧
      S₂ (Sum.inr D.tmF.k₀) = ys.reverse.map D.inF.invFun ++ S (Sum.inr D.tmF.k₀) ∧
      ∀ k, k ≠ Sum.inl 1 → k ≠ Sum.inr D.tmF.k₀ → S₂ k = S k := by
  induction ys generalizing S with
  | nil =>
    refine ⟨Function.update S (Sum.inl 1) [], ?_, by simp, by simp, ?_⟩
    · rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
      change TM2.step D.pStmt ⟨some (Sum.inl 1), D.initVar, S⟩ =
        some ⟨some (Sum.inr D.tmF.main), D.initVar, Function.update S (Sum.inl 1) []⟩
      simp [PairIdData.pStmt, h1]
    · intro k hk1 _
      exact Function.update_of_ne hk1 _ _
  | cons b ys ih =>
    let S' : ∀ k : D.PK, List (D.pΓ k) := Function.update
      (Function.update S (Sum.inl 1) ys)
      (Sum.inr D.tmF.k₀) (D.inF.invFun b :: S (Sum.inr D.tmF.k₀))
    have hstep : D.pTM.step (D.mkCfg (some (Sum.inl 1)) D.initVar S) =
        some (D.mkCfg (some (Sum.inl 1)) D.initVar S') := by
      change TM2.step D.pStmt ⟨some (Sum.inl 1), D.initVar, S⟩ =
        some ⟨some (Sum.inl 1), D.initVar, S'⟩
      simp [PairIdData.pStmt, h1, S']
    have hS'1 : S' (Sum.inl 1) = ys := by simp [S']
    have hS'kf : S' (Sum.inr D.tmF.k₀) = D.inF.invFun b :: S (Sum.inr D.tmF.k₀) := by simp [S']
    obtain ⟨S₂, heval, h21, h2kf, h2other⟩ := ih S' hS'1
    refine ⟨S₂, ?_, h21, ?_, ?_⟩
    · rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep]; exact heval
    · rw [h2kf, hS'kf, List.reverse_cons, List.map_append, List.append_assoc, List.map_singleton,
        List.singleton_append]
    · intro k hk1 hkf
      rw [h2other k hk1 hkf]
      simp [S', Function.update_of_ne hkf, Function.update_of_ne hk1]

private lemma pairId_p2 (D : PairIdData) (ws : List Bool)
    (S : ∀ k : D.PK, List (D.pΓ k)) (hw : S (Sum.inr D.tmF.k₁) = ws.map D.outF.invFun) :
    ∃ S₄ : ∀ k : D.PK, List (D.pΓ k),
      (flip bind D.pTM.step)^[ws.length + 1] (some (D.mkCfg (some (Sum.inl 2)) D.initVar S)) =
        some (D.mkCfg (some (Sum.inl 3)) D.initVar S₄) ∧
      S₄ (Sum.inr D.tmF.k₁) = [] ∧
      S₄ (Sum.inl 1) = ws.reverse ++ S (Sum.inl 1) ∧
      ∀ k, k ≠ Sum.inr D.tmF.k₁ → k ≠ Sum.inl 1 → S₄ k = S k := by
  induction ws generalizing S with
  | nil =>
    refine ⟨Function.update S (Sum.inr D.tmF.k₁) [], ?_, by simp, by simp, ?_⟩
    · rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
      change TM2.step D.pStmt ⟨some (Sum.inl 2), D.initVar, S⟩ =
        some ⟨some (Sum.inl 3), D.initVar, Function.update S (Sum.inr D.tmF.k₁) []⟩
      simp [PairIdData.pStmt, hw]
    · intro k hkf1 _
      exact Function.update_of_ne hkf1 _ _
  | cons b ws ih =>
    let S' : ∀ k : D.PK, List (D.pΓ k) := Function.update
      (Function.update S (Sum.inr D.tmF.k₁) (ws.map D.outF.invFun))
      (Sum.inl 1) (b :: S (Sum.inl 1))
    have hstep : D.pTM.step (D.mkCfg (some (Sum.inl 2)) D.initVar S) =
        some (D.mkCfg (some (Sum.inl 2)) D.initVar S') := by
      change TM2.step D.pStmt ⟨some (Sum.inl 2), D.initVar, S⟩ =
        some ⟨some (Sum.inl 2), D.initVar, S'⟩
      simp [PairIdData.pStmt, hw, S']
    have hS'kf1 : S' (Sum.inr D.tmF.k₁) = ws.map D.outF.invFun := by simp [S']
    have hS'1 : S' (Sum.inl 1) = b :: S (Sum.inl 1) := by simp [S']
    obtain ⟨S₄, heval, h4kf1, h41, h4other⟩ := ih S' hS'kf1
    refine ⟨S₄, ?_, h4kf1, ?_, ?_⟩
    · rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep]; exact heval
    · rw [h41, hS'1, List.reverse_cons, List.append_assoc, List.singleton_append]
    · intro k hkf1 hk1
      rw [h4other k hkf1 hk1]
      simp [S', Function.update_of_ne hk1, Function.update_of_ne hkf1]

private lemma pairId_p3 (D : PairIdData) (zs : List Bool)
    (S : ∀ k : D.PK, List (D.pΓ k)) (hz : S (Sum.inl 1) = zs) :
    ∃ S₅ : ∀ k : D.PK, List (D.pΓ k),
      (flip bind D.pTM.step)^[zs.length + 1] (some (D.mkCfg (some (Sum.inl 3)) D.initVar S)) =
        some (D.mkCfg (some (Sum.inl 4)) D.initVar S₅) ∧
      S₅ (Sum.inl 1) = [] ∧
      S₅ (Sum.inl 3) = false :: (zs.reverse ++ S (Sum.inl 3)) ∧
      ∀ k, k ≠ Sum.inl 1 → k ≠ Sum.inl 3 → S₅ k = S k := by
  induction zs generalizing S with
  | nil =>
    let S₅ : ∀ k : D.PK, List (D.pΓ k) := Function.update
      (Function.update S (Sum.inl 1) [])
      (Sum.inl 3) (false :: S (Sum.inl 3))
    refine ⟨S₅, ?_, by simp [S₅], by simp [S₅], ?_⟩
    · rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
      change TM2.step D.pStmt ⟨some (Sum.inl 3), D.initVar, S⟩ =
        some ⟨some (Sum.inl 4), D.initVar, S₅⟩
      simp [PairIdData.pStmt, hz, S₅]
    · intro k hk1 hk3
      simp [S₅, Function.update_of_ne hk3, Function.update_of_ne hk1]
  | cons b zs ih =>
    let S' : ∀ k : D.PK, List (D.pΓ k) := Function.update
      (Function.update S (Sum.inl 1) zs)
      (Sum.inl 3) (b :: S (Sum.inl 3))
    have hstep : D.pTM.step (D.mkCfg (some (Sum.inl 3)) D.initVar S) =
        some (D.mkCfg (some (Sum.inl 3)) D.initVar S') := by
      change TM2.step D.pStmt ⟨some (Sum.inl 3), D.initVar, S⟩ =
        some ⟨some (Sum.inl 3), D.initVar, S'⟩
      simp [PairIdData.pStmt, hz, S']
    have hS'1 : S' (Sum.inl 1) = zs := by simp [S']
    have hS'3 : S' (Sum.inl 3) = b :: S (Sum.inl 3) := by simp [S']
    obtain ⟨S₅, heval, h51, h53, h5other⟩ := ih S' hS'1
    refine ⟨S₅, ?_, h51, ?_, ?_⟩
    · rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep]; exact heval
    · rw [h53, hS'3, List.reverse_cons, List.append_assoc, List.singleton_append]
    · intro k hk1 hk3
      rw [h5other k hk1 hk3]
      simp [S', Function.update_of_ne hk3, Function.update_of_ne hk1]

private lemma pairId_p4 (D : PairIdData) (rs acc : List Bool)
    (S : ∀ k : D.PK, List (D.pΓ k))
    (hr : S (Sum.inl 2) = rs) (hacc : S (Sum.inl 3) = acc) :
    ∃ S₆ : ∀ k : D.PK, List (D.pΓ k),
      (flip bind D.pTM.step)^[rs.length + 1] (some (D.mkCfg (some (Sum.inl 4)) D.initVar S)) =
        some (D.mkCfg none D.initVar S₆) ∧
      S₆ (Sum.inl 2) = [] ∧
      S₆ (Sum.inl 3) = delimitRevAux rs acc ∧
      ∀ k, k ≠ Sum.inl 2 → k ≠ Sum.inl 3 → S₆ k = S k := by
  induction rs generalizing acc S with
  | nil =>
    refine ⟨Function.update S (Sum.inl 2) [], ?_, by simp, by simp [delimitRevAux, hacc], ?_⟩
    · rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
      change TM2.step D.pStmt ⟨some (Sum.inl 4), D.initVar, S⟩ =
        some ⟨none, D.initVar, Function.update S (Sum.inl 2) []⟩
      simp [PairIdData.pStmt, hr]
    · intro k hk2 _
      exact Function.update_of_ne hk2 _ _
  | cons b rs ih =>
    let S' : ∀ k : D.PK, List (D.pΓ k) := Function.update
      (Function.update S (Sum.inl 2) rs)
      (Sum.inl 3) (true :: b :: S (Sum.inl 3))
    have hstep : D.pTM.step (D.mkCfg (some (Sum.inl 4)) D.initVar S) =
        some (D.mkCfg (some (Sum.inl 4)) D.initVar S') := by
      change TM2.step D.pStmt ⟨some (Sum.inl 4), D.initVar, S⟩ =
        some ⟨some (Sum.inl 4), D.initVar, S'⟩
      simp [PairIdData.pStmt, hr, S']
    have hS'2 : S' (Sum.inl 2) = rs := by simp [S']
    have hS'3 : S' (Sum.inl 3) = true :: b :: acc := by simp [S', hacc]
    obtain ⟨S₆, heval, h62, h63, h6other⟩ := ih (true :: b :: acc) S' hS'2 hS'3
    refine ⟨S₆, ?_, h62, h63, ?_⟩
    · rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep]; exact heval
    · intro k hk2 hk3
      rw [h6other k hk2 hk3]
      simp [S', Function.update_of_ne hk3, Function.update_of_ne hk2]

private theorem isPolyTime_pairId {α β : Type}
    [BitstringEncoding α] [BitstringEncoding β]
    {f : α → β} (hf : IsPolyTime f) :
    IsPolyTime (fun x => (x, f x)) := by
  rcases hf with ⟨Mf⟩
  let D : PairIdData := {
    tmF := Mf.tm
    inF := Mf.inputAlphabet
    outF := Mf.outputAlphabet
  }
  let Bf : ℕ := maxPushes D.tmF
  let polyY : Polynomial ℕ := Polynomial.X + Mf.time * Polynomial.C Bf
  let totalTime : Polynomial ℕ :=
    Polynomial.C 3 * Polynomial.X + Polynomial.C 5 + Mf.time + Polynomial.C 2 * polyY
  have hout : ∀ x : α, Nonempty (TM2OutputsInTime D.pTM
      (List.map (Equiv.refl Bool).invFun ((BitstringEncoding.toEncoding (α := α)).encode x))
      (some (List.map (Equiv.refl Bool).invFun
        ((BitstringEncoding.toEncoding (α := α × β)).encode (x, f x))))
      (totalTime.eval ((BitstringEncoding.toEncoding (α := α)).encode x).length)) := fun x => by
    let L : List Bool := bitEncode x
    let Y : List Bool := bitEncode (f x)
    change Nonempty (TM2OutputsInTime D.pTM (List.map (Equiv.refl Bool).invFun L)
      (some (List.map (Equiv.refl Bool).invFun (delimit L ++ Y))) (totalTime.eval L.length))
    have hmapL : List.map (Equiv.refl Bool).invFun L = L := by simp [Equiv.refl]
    have hmapP : List.map (Equiv.refl Bool).invFun (delimit L ++ Y) = delimit L ++ Y := by
      simp [Equiv.refl]
    rw [hmapL, hmapP]
    have hMf_out : TM2OutputsInTime D.tmF (L.map D.inF.invFun)
        (some (Y.map D.outF.invFun)) (Mf.time.eval L.length) := Mf.outputsFun x
    have hY_len : Y.length ≤ L.length + hMf_out.steps * Bf := by
      have hlen1 := evals_stk_length_le D.tmF hMf_out.steps _ _ hMf_out.evals_in_steps D.tmF.k₁
      rw [haltList_stk_k1, List.length_map] at hlen1
      have hlen0 := initList_stk_length_le D.tmF (L.map D.inF.invFun) D.tmF.k₁
      rw [List.length_map] at hlen0
      exact le_trans hlen1 (Nat.add_le_add_right hlen0 _)
    have hY_poly : Y.length ≤ polyY.eval L.length := by
      have h1 : hMf_out.steps * Bf ≤ Mf.time.eval L.length * Bf :=
        Nat.mul_le_mul_right Bf hMf_out.steps_le_m
      simp only [polyY, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_mul,
        Polynomial.eval_C]
      omega
    let c0 := initList D.pTM L
    have hc0_eq : c0 = D.mkCfg (some (Sum.inl 0)) D.initVar c0.stk := rfl
    have hc0_in : c0.stk (Sum.inl 0) = L := by simp [c0, PairIdData.pTM, initList]
    have hc0_other : ∀ k : D.PK, k ≠ Sum.inl 0 → c0.stk k = [] := by
      intro k hk; simp [c0, PairIdData.pTM, initList, hk]
    obtain ⟨S₁, hp0, hS1_0, hS1_1, hS1_2, hS1_other⟩ := pairId_p0 D L c0.stk hc0_in
    rw [hc0_other (Sum.inl 1) (by simp), List.append_nil] at hS1_1
    rw [hc0_other (Sum.inl 2) (by simp), List.append_nil] at hS1_2
    obtain ⟨S₂, hp1, hS2_1, hS2_kf0, hS2_other⟩ := pairId_p1 D L.reverse S₁ hS1_1
    have hS1_kf0 : S₁ (Sum.inr D.tmF.k₀) = [] := by
      rw [hS1_other _ (by simp) (by simp) (by simp)]; exact hc0_other _ (by simp)
    rw [List.reverse_reverse, hS1_kf0, List.append_nil] at hS2_kf0
    have hcfg2_eq : D.mkCfg (some (Sum.inr D.tmF.main)) D.initVar S₂ =
        D.embedF (Sum.inl 2) none S₂ (initList D.tmF (L.map D.inF.invFun)) := by
      dsimp [PairIdData.embedF, PairIdData.mkCfg, PairIdData.initVar, initList]
      congr 1; funext k; rcases k with (_ | kf)
      · rfl
      · by_cases hkf : kf = D.tmF.k₀
        · subst hkf; simp [hS2_kf0]
        · simp only [PairIdData.mergeF, hkf, ↓reduceDIte]
          rw [hS2_other _ (by simp) (by simp [hkf]),
            hS1_other _ (by simp) (by simp) (by simp), hc0_other _ (by simp)]
    have hp2 := pairId_sim_tmF D none S₂ hMf_out.steps _ _ hMf_out.evals_in_steps
    let c3 := D.embedF (Sum.inl 2) none S₂ (haltList D.tmF (Y.map D.outF.invFun))
    have hc3_eq : c3 = D.mkCfg (some (Sum.inl 2)) D.initVar c3.stk := rfl
    have hc3_kf1 : c3.stk (Sum.inr D.tmF.k₁) = Y.map D.outF.invFun := by
      dsimp [c3, PairIdData.embedF]; simp [haltList]
    obtain ⟨S₄, hp3, hS4_kf1, hS4_1, hS4_other⟩ := pairId_p2 D Y c3.stk hc3_kf1
    have hc3_1 : c3.stk (Sum.inl 1) = [] := by
      dsimp [c3, PairIdData.embedF]; exact hS2_1
    rw [hc3_1, List.append_nil] at hS4_1
    obtain ⟨S₅, hp4, hS5_1, hS5_3, hS5_other⟩ := pairId_p3 D Y.reverse S₄ hS4_1
    have hS4_3 : S₄ (Sum.inl 3) = [] := by
      rw [hS4_other _ (by simp) (by simp)]
      dsimp [c3, PairIdData.embedF]
      rw [hS2_other _ (by simp) (by simp), hS1_other _ (by simp) (by simp) (by simp),
        hc0_other _ (by simp)]
    rw [List.reverse_reverse, hS4_3, List.append_nil] at hS5_3
    have hS5_2 : S₅ (Sum.inl 2) = L.reverse := by
      rw [hS5_other _ (by simp) (by simp), hS4_other _ (by simp) (by simp)]
      dsimp [c3, PairIdData.embedF]
      rw [hS2_other _ (by simp) (by simp)]; exact hS1_2
    obtain ⟨S₆, hp5, hS6_2, hS6_3, hS6_other⟩ :=
      pairId_p4 D L.reverse (false :: Y) S₅ hS5_2 hS5_3
    rw [delimitRevAux_reverse] at hS6_3
    have hhalt_eq : D.mkCfg none D.initVar S₆ = haltList D.pTM (delimit L ++ Y) := by
      dsimp [PairIdData.mkCfg, PairIdData.initVar, haltList, PairIdData.pTM]
      congr 1; funext k; rcases k with (i | kf)
      · fin_cases i
        · rw [hS6_other _ (by simp) (by simp), hS5_other _ (by simp) (by simp),
            hS4_other _ (by simp) (by simp)]
          dsimp [c3, PairIdData.embedF]
          rw [hS2_other _ (by simp) (by simp)]; exact hS1_0
        · rw [hS6_other _ (by simp) (by simp)]; exact hS5_1
        · exact hS6_2
        · simp [hS6_3]
      · simp only [show (Sum.inr kf : D.PK) ≠ Sum.inl 3 by simp, ↓reduceDIte]
        rw [hS6_other _ (by simp) (by simp), hS5_other _ (by simp) (by simp)]
        by_cases hkf1 : kf = D.tmF.k₁
        · subst hkf1; exact hS4_kf1
        · rw [hS4_other _ (by simp [hkf1]) (by simp)]
          dsimp [c3, PairIdData.embedF, haltList]; simp [hkf1]
    let e0 : StateTransition.EvalsTo D.pTM.step c0
        (some (D.mkCfg (some (Sum.inl 1)) D.initVar S₁)) :=
      ⟨L.length + 1, by rw [hc0_eq]; exact hp0⟩
    let e1 : StateTransition.EvalsTo D.pTM.step
        (D.mkCfg (some (Sum.inl 1)) D.initVar S₁) (some c3) :=
      StateTransition.EvalsTo.trans D.pTM.step _ _ _
        ⟨L.reverse.length + 1, hp1⟩
        ⟨hMf_out.steps, by rw [hcfg2_eq]; exact hp2⟩
    let e2 : StateTransition.EvalsTo D.pTM.step c3
        (some (D.mkCfg (some (Sum.inl 4)) D.initVar S₅)) :=
      StateTransition.EvalsTo.trans D.pTM.step _ _ _
        ⟨Y.length + 1, by rw [hc3_eq]; exact hp3⟩
        ⟨Y.reverse.length + 1, hp4⟩
    let e3 : StateTransition.EvalsTo D.pTM.step
        (D.mkCfg (some (Sum.inl 4)) D.initVar S₅)
        (some (haltList D.pTM (delimit L ++ Y))) :=
      ⟨L.reverse.length + 1, by rw [← hhalt_eq]; exact hp5⟩
    let eAll := StateTransition.EvalsTo.trans D.pTM.step _ _ _ e0
      (StateTransition.EvalsTo.trans D.pTM.step _ _ _ e1
        (StateTransition.EvalsTo.trans D.pTM.step _ _ _ e2 e3))
    refine ⟨⟨eAll, ?_⟩⟩
    dsimp only [eAll, e0, e1, e2, e3, StateTransition.EvalsTo.trans]
    have hMf_le := hMf_out.steps_le_m
    simp only [List.length_reverse, totalTime, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X]
    omega
  exact ⟨{
    tm := D.pTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := totalTime
    outputsFun := fun x => Classical.choice (hout x)
  }⟩

-- ## Section 2: Concrete FinTM2 primitives (Worker 2)

private lemma w2_flip_bind_some {α β : Type} (f : α → Option β) (a : α) :
    flip bind f (some a) = f a := rfl

private abbrev fstTM : FinTM2 where
  K := Fin 2
  k₀ := 0
  k₁ := 0
  Γ _ := Bool
  Λ := Fin 3
  main := 0
  σ := Option Bool
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m
    | 0 =>
      .pop 0 (fun _ o => o)
        (.branch (fun v => v.getD false)
          (.pop 0 (fun _ o => o)
            (.push 1 (fun v => v.getD false)
              (.load (fun _ => none) (.goto (fun _ => 0)))))
          (.load (fun _ => none) (.goto (fun _ => 1))))
    | 1 =>
      .pop 0 (fun _ o => o)
        (.branch (fun v => v.isSome)
          (.load (fun _ => none) (.goto (fun _ => 1)))
          (.goto (fun _ => 2)))
    | 2 =>
      .pop 1 (fun _ o => o)
        (.branch (fun v => v.isSome)
          (.push 0 (fun v => v.getD false)
            (.load (fun _ => none) (.goto (fun _ => 2))))
          .halt)

private abbrev mkFstCfg (l : Option (Fin 3)) (v : Option Bool) (s0 s1 : List Bool) :
    fstTM.Cfg :=
  ⟨l, v, fun i => if i = 0 then s0 else s1⟩

private lemma fst_phase0 (xs rest acc : List Bool) :
    (flip bind fstTM.step)^[xs.length + 1] (some (mkFstCfg (some 0) none (delimit xs ++ rest) acc)) =
      some (mkFstCfg (some 1) none rest (xs.reverse ++ acc)) := by
  induction xs generalizing acc with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, w2_flip_bind_some]
    change TM2.step fstTM.m ⟨some 0, none, _⟩ = some ⟨some 1, none, _⟩
    simp only [fstTM, delimit, List.singleton_append, TM2.step, TM2.stepAux, ↓reduceIte,
      List.head?_cons, Option.getD_some, Bool.cond_false, List.tail_cons, Option.some.injEq,
      TM2.Cfg.mk.injEq, true_and]
    funext i; fin_cases i <;> simp
  | cons b xs ih =>
    have hstep : fstTM.step (mkFstCfg (some 0) none (delimit (b :: xs) ++ rest) acc) =
        some (mkFstCfg (some 0) none (delimit xs ++ rest) (b :: acc)) := by
      change TM2.step fstTM.m ⟨some 0, none, _⟩ = some ⟨some 0, none, _⟩
      simp only [fstTM, delimit, List.cons_append, TM2.step, TM2.stepAux, ↓reduceIte,
        List.head?_cons, Option.getD_some, Bool.cond_true, List.tail_cons, Function.update_self,
        Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply, w2_flip_bind_some, hstep, ih,
      List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma fst_phase1 (rest s1 : List Bool) :
    (flip bind fstTM.step)^[rest.length + 1] (some (mkFstCfg (some 1) none rest s1)) =
      some (mkFstCfg (some 2) none [] s1) := by
  induction rest with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, w2_flip_bind_some]
    change TM2.step fstTM.m ⟨some 1, none, _⟩ = some ⟨some 2, none, _⟩
    simp only [fstTM, TM2.step, TM2.stepAux, ↓reduceIte, List.head?_nil, Option.isSome_none,
      Bool.cond_false, List.tail_nil, Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
    funext i; fin_cases i <;> simp
  | cons b rest ih =>
    have hstep : fstTM.step (mkFstCfg (some 1) none (b :: rest) s1) =
        some (mkFstCfg (some 1) none rest s1) := by
      change TM2.step fstTM.m ⟨some 1, none, _⟩ = some ⟨some 1, none, _⟩
      simp only [fstTM, TM2.step, TM2.stepAux, ↓reduceIte, List.head?_cons, Option.isSome_some,
        Bool.cond_true, List.tail_cons, Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply, w2_flip_bind_some, hstep, ih]

private lemma fst_phase2 (zs acc : List Bool) :
    (flip bind fstTM.step)^[zs.length + 1] (some (mkFstCfg (some 2) none acc zs)) =
      some (mkFstCfg none none (zs.reverse ++ acc) []) := by
  induction zs generalizing acc with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, w2_flip_bind_some]
    change TM2.step fstTM.m ⟨some 2, none, _⟩ = some ⟨none, none, _⟩
    simp only [fstTM, TM2.step, TM2.stepAux, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte,
      List.head?_nil, Option.isSome_none, Bool.cond_false, List.tail_nil, List.reverse_nil,
      List.nil_append, Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
    funext i; fin_cases i <;> simp
  | cons b zs ih =>
    have hstep : fstTM.step (mkFstCfg (some 2) none acc (b :: zs)) =
        some (mkFstCfg (some 2) none (b :: acc) zs) := by
      change TM2.step fstTM.m ⟨some 2, none, _⟩ = some ⟨some 2, none, _⟩
      simp only [fstTM, TM2.step, TM2.stepAux, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte,
        List.head?_cons, Option.isSome_some, Bool.cond_true, List.tail_cons, Option.getD_some,
        Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply, w2_flip_bind_some, hstep, ih,
      List.reverse_cons, List.append_assoc, List.singleton_append]

private theorem isPolyTime_fst {α β : Type} [BitstringEncoding α] [BitstringEncoding β] :
    IsPolyTime (Prod.fst : α × β → α) := by
  refine ⟨{
    tm := fstTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + Polynomial.C 2
    outputsFun := fun p => ?_
  }⟩
  let X : List Bool := bitEncode p.1
  let U : List Bool := bitEncode p.2
  change TM2OutputsInTime fstTM (List.map (Equiv.refl Bool).invFun (delimit X ++ U))
    (some (List.map (Equiv.refl Bool).invFun X))
    ((Polynomial.X + Polynomial.C 2).eval (delimit X ++ U).length)
  simp only [Equiv.refl, List.map_id]
  have hinit : initList fstTM (delimit X ++ U) = mkFstCfg (some 0) none (delimit X ++ U) [] := rfl
  have hhalt : mkFstCfg none none X [] = haltList fstTM X := rfl
  have hp0 := fst_phase0 X U []
  rw [List.append_nil] at hp0
  have hp1 := fst_phase1 U X.reverse
  have hp2 := fst_phase2 X.reverse []
  rw [List.reverse_reverse, List.append_nil, hhalt] at hp2
  let e0 : StateTransition.EvalsTo fstTM.step (initList fstTM (delimit X ++ U))
      (some (mkFstCfg (some 1) none U X.reverse)) := ⟨X.length + 1, by rw [hinit]; exact hp0⟩
  let e1 : StateTransition.EvalsTo fstTM.step (mkFstCfg (some 1) none U X.reverse)
      (some (mkFstCfg (some 2) none [] X.reverse)) := ⟨U.length + 1, hp1⟩
  let e2 : StateTransition.EvalsTo fstTM.step (mkFstCfg (some 2) none [] X.reverse)
      (some (haltList fstTM X)) := ⟨X.reverse.length + 1, hp2⟩
  let eAll := StateTransition.EvalsTo.trans fstTM.step _ _ _ e0
    (StateTransition.EvalsTo.trans fstTM.step _ _ _ e1 e2)
  refine ⟨eAll, ?_⟩
  dsimp only [eAll, e0, e1, e2, StateTransition.EvalsTo.trans]
  rw [List.length_reverse, List.length_append, length_delimit]
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
  omega

private abbrev dropFirstTM : FinTM2 where
  K := Unit
  k₀ := ()
  k₁ := ()
  Γ _ := Bool
  Λ := Unit
  main := ()
  σ := Option Bool
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m _ :=
    .pop () (fun _ _ => none)
      (.pop () (fun _ o => o)
        (.branch (fun v => v.getD false)
          (.pop () (fun _ _ => none)
            (.pop () (fun _ _ => none)
              (.goto (fun _ => ()))))
          (.load (fun _ => none) .halt)))

private abbrev mkDropCfg (l : Option Unit) (s : List Bool) : dropFirstTM.Cfg :=
  ⟨l, none, fun _ => s⟩

private lemma dropFirst_eval (xs u v : List Bool) :
    (flip bind dropFirstTM.step)^[xs.length + 1]
      (some (mkDropCfg (some ()) (delimit (delimit xs ++ u) ++ v))) =
      some (mkDropCfg none (delimit u ++ v)) := by
  induction xs with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, w2_flip_bind_some]
    change TM2.step dropFirstTM.m ⟨some (), none, _⟩ = some ⟨none, none, _⟩
    simp only [dropFirstTM, delimit, List.cons_append, TM2.step,
      TM2.stepAux, Function.update_self, List.head?_cons, List.tail_cons, Option.getD_some,
      Bool.cond_false, Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
    funext u'; cases u'; rfl
  | cons b xs ih =>
    have hstep : dropFirstTM.step
        (mkDropCfg (some ()) (delimit (delimit (b :: xs) ++ u) ++ v)) =
        some (mkDropCfg (some ()) (delimit (delimit xs ++ u) ++ v)) := by
      change TM2.step dropFirstTM.m ⟨some (), none, _⟩ = some ⟨some (), none, _⟩
      simp only [dropFirstTM, delimit, List.cons_append, TM2.step, TM2.stepAux,
        Function.update_self, List.head?_cons, List.tail_cons, Option.getD_some, Bool.cond_true,
        Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
      funext u'; cases u'; rfl
    rw [List.length_cons, Function.iterate_succ_apply, w2_flip_bind_some, hstep, ih]

private theorem isPolyTime_dropFirst {α β γ : Type}
    [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ] :
    IsPolyTime (fun p : (α × β) × γ => (p.1.2, p.2)) := by
  refine ⟨{
    tm := dropFirstTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + Polynomial.C 1
    outputsFun := fun p => ?_
  }⟩
  let X : List Bool := bitEncode p.1.1
  let U : List Bool := bitEncode p.1.2
  let V : List Bool := bitEncode p.2
  change TM2OutputsInTime dropFirstTM
    (List.map (Equiv.refl Bool).invFun (delimit (delimit X ++ U) ++ V))
    (some (List.map (Equiv.refl Bool).invFun (delimit U ++ V)))
    ((Polynomial.X + Polynomial.C 1).eval (delimit (delimit X ++ U) ++ V).length)
  simp only [Equiv.refl, List.map_id]
  have hinit : initList dropFirstTM (delimit (delimit X ++ U) ++ V) =
      mkDropCfg (some ()) (delimit (delimit X ++ U) ++ V) := rfl
  have hhalt : mkDropCfg none (delimit U ++ V) = haltList dropFirstTM (delimit U ++ V) := rfl
  refine ⟨⟨X.length + 1, by rw [hinit, Option.map_some, ← hhalt]; exact dropFirst_eval X U V⟩, ?_⟩
  simp only [List.length_append, length_delimit, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_C]
  omega

private def pushFoldrStmt (zs : List Bool) :
    TM2.Stmt (fun _ : Unit => Bool) (Fin 2) (Option Bool) :=
  zs.foldr (fun b q => .push () (fun _ => b) q) .halt

private lemma stepAux_pushFoldr (zs : List Bool) (S : Unit → List Bool) :
    TM2.stepAux (pushFoldrStmt zs) none S = ⟨none, none, fun _ => zs.reverse ++ S ()⟩ := by
  induction zs generalizing S with
  | nil =>
    simp only [pushFoldrStmt, List.foldr_nil, TM2.stepAux, List.reverse_nil, List.nil_append]
  | cons b zs ih =>
    rw [pushFoldrStmt, List.foldr_cons]
    change TM2.stepAux (.push () (fun _ => b) (pushFoldrStmt zs)) none S = _
    rw [TM2.stepAux, ih]
    simp only [Function.update_self, List.reverse_cons, List.append_assoc, List.singleton_append]

private abbrev constTM (w : List Bool) : FinTM2 where
  K := Unit
  k₀ := ()
  k₁ := ()
  Γ _ := Bool
  Λ := Fin 2
  main := 0
  σ := Option Bool
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m
    | 0 =>
      .pop () (fun _ o => o)
        (.branch (fun v => v.isSome)
          (.load (fun _ => none) (.goto (fun _ => 0)))
          (.goto (fun _ => 1)))
    | 1 => pushFoldrStmt w.reverse

private abbrev mkConstCfg (w : List Bool) (l : Option (Fin 2)) (s : List Bool) : (constTM w).Cfg :=
  ⟨l, none, fun _ => s⟩

private lemma constTM_drain (w xs : List Bool) :
    (flip bind (constTM w).step)^[xs.length + 1] (some (mkConstCfg w (some 0) xs)) =
      some (mkConstCfg w (some 1) []) := by
  induction xs with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, w2_flip_bind_some]
    change TM2.step (constTM w).m ⟨some 0, none, _⟩ = some ⟨some 1, none, _⟩
    simp only [constTM, TM2.step, TM2.stepAux, List.head?_nil, Option.isSome_none,
      Bool.cond_false, List.tail_nil, Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
    funext u; cases u; rfl
  | cons b xs ih =>
    have hstep : (constTM w).step (mkConstCfg w (some 0) (b :: xs)) =
        some (mkConstCfg w (some 0) xs) := by
      change TM2.step (constTM w).m ⟨some 0, none, _⟩ = some ⟨some 0, none, _⟩
      simp only [constTM, TM2.step, TM2.stepAux, List.head?_cons, Option.isSome_some,
        Bool.cond_true, List.tail_cons, Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
      funext u; cases u; rfl
    rw [List.length_cons, Function.iterate_succ_apply, w2_flip_bind_some, hstep, ih]

private theorem isPolyTime_const {α β : Type} [BitstringEncoding α] [BitstringEncoding β] (c : β) :
    IsPolyTime (fun _ : α => c) := by
  let W : List Bool := bitEncode c
  refine ⟨{
    tm := constTM W
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + Polynomial.C 2
    outputsFun := fun x => ?_
  }⟩
  let L : List Bool := bitEncode x
  change TM2OutputsInTime (constTM W) (List.map (Equiv.refl Bool).invFun L)
    (some (List.map (Equiv.refl Bool).invFun W))
    ((Polynomial.X + Polynomial.C 2).eval L.length)
  simp only [Equiv.refl, List.map_id]
  have hinit : initList (constTM W) L = mkConstCfg W (some 0) L := rfl
  have hhalt : mkConstCfg W none W = haltList (constTM W) W := rfl
  have hp0 := constTM_drain W L
  rw [← hinit] at hp0
  have hp1 : (flip bind (constTM W).step)^[1] (some (mkConstCfg W (some 1) [])) =
      some (haltList (constTM W) W) := by
    rw [Function.iterate_one, w2_flip_bind_some]
    change some (TM2.stepAux (pushFoldrStmt W.reverse) none (fun _ => [])) = _
    rw [stepAux_pushFoldr, List.reverse_reverse, List.append_nil]
    exact congrArg some hhalt
  let eAll := StateTransition.EvalsTo.trans (constTM W).step _ _ _ ⟨L.length + 1, hp0⟩ ⟨1, hp1⟩
  refine ⟨eAll, ?_⟩
  dsimp only [eAll, StateTransition.EvalsTo.trans]
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
  omega


private abbrev appendTM : FinTM2 where
  K := Fin 2
  k₀ := 0
  k₁ := 0
  Γ _ := Bool
  Λ := Fin 2
  main := 0
  σ := Option Bool
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m
    | 0 =>
      .pop 0 (fun _ o => o)
        (.branch (fun v => v.getD false)
          (.pop 0 (fun _ o => o)
            (.push 1 (fun v => v.getD false)
              (.load (fun _ => none) (.goto (fun _ => 0)))))
          (.load (fun _ => none) (.goto (fun _ => 1))))
    | 1 =>
      .pop 1 (fun _ o => o)
        (.branch (fun v => v.isSome)
          (.push 0 (fun v => v.getD false)
            (.load (fun _ => none) (.goto (fun _ => 1))))
          .halt)

private abbrev mkAppCfg (l : Option (Fin 2)) (s0 s1 : List Bool) : appendTM.Cfg :=
  ⟨l, none, fun i => if i = 0 then s0 else s1⟩

private lemma app_p0 (xs rest acc : List Bool) :
    (flip bind appendTM.step)^[xs.length + 1]
      (some (mkAppCfg (some 0) (delimit xs ++ rest) acc)) =
      some (mkAppCfg (some 1) rest (xs.reverse ++ acc)) := by
  induction xs generalizing acc with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, w2_flip_bind_some]
    change TM2.step appendTM.m ⟨some 0, none, _⟩ = some ⟨some 1, none, _⟩
    simp only [appendTM, delimit, List.singleton_append, TM2.step, TM2.stepAux, ↓reduceIte,
      List.head?_cons, Option.getD_some, Bool.cond_false, List.tail_cons, Option.some.injEq,
      TM2.Cfg.mk.injEq, true_and]
    funext i; fin_cases i <;> simp
  | cons b xs ih =>
    have hstep : appendTM.step (mkAppCfg (some 0) (delimit (b :: xs) ++ rest) acc) =
        some (mkAppCfg (some 0) (delimit xs ++ rest) (b :: acc)) := by
      change TM2.step appendTM.m ⟨some 0, none, _⟩ = some ⟨some 0, none, _⟩
      simp only [appendTM, delimit, List.cons_append, TM2.step, TM2.stepAux, ↓reduceIte,
        List.head?_cons, Option.getD_some, Bool.cond_true, List.tail_cons, Function.update_self,
        Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply, w2_flip_bind_some, hstep, ih,
      List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma app_p1 (zs acc : List Bool) :
    (flip bind appendTM.step)^[zs.length + 1] (some (mkAppCfg (some 1) acc zs)) =
      some (mkAppCfg none (zs.reverse ++ acc) []) := by
  induction zs generalizing acc with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, w2_flip_bind_some]
    change TM2.step appendTM.m ⟨some 1, none, _⟩ = some ⟨none, none, _⟩
    simp only [appendTM, TM2.step, TM2.stepAux, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte,
      List.head?_nil, Option.isSome_none, Bool.cond_false, List.tail_nil, List.reverse_nil,
      List.nil_append, Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
    funext i; fin_cases i <;> simp
  | cons b zs ih =>
    have hstep : appendTM.step (mkAppCfg (some 1) acc (b :: zs)) =
        some (mkAppCfg (some 1) (b :: acc) zs) := by
      change TM2.step appendTM.m ⟨some 1, none, _⟩ = some ⟨some 1, none, _⟩
      simp only [appendTM, TM2.step, TM2.stepAux, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte,
        List.head?_cons, Option.isSome_some, Bool.cond_true, List.tail_cons, Option.getD_some,
        Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply, w2_flip_bind_some, hstep, ih,
      List.reverse_cons, List.append_assoc, List.singleton_append]

private theorem isPolyTime_rawAppend :
    IsPolyTime (fun p : List Bool × List Bool => p.1 ++ p.2) := by
  refine ⟨{
    tm := appendTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + Polynomial.C 2
    outputsFun := fun p => ?_
  }⟩
  let X : List Bool := p.1
  let Y : List Bool := p.2
  change TM2OutputsInTime appendTM (List.map (Equiv.refl Bool).invFun (delimit X ++ Y))
    (some (List.map (Equiv.refl Bool).invFun (X ++ Y)))
    ((Polynomial.X + Polynomial.C 2).eval (delimit X ++ Y).length)
  simp only [Equiv.refl, List.map_id]
  have hinit : initList appendTM (delimit X ++ Y) = mkAppCfg (some 0) (delimit X ++ Y) [] := rfl
  have hhalt : mkAppCfg none (X ++ Y) [] = haltList appendTM (X ++ Y) := rfl
  have hp0 := app_p0 X Y []
  rw [List.append_nil, ← hinit] at hp0
  have hp1 := app_p1 X.reverse Y
  rw [List.reverse_reverse, hhalt] at hp1
  let eAll := StateTransition.EvalsTo.trans appendTM.step _ _ _ ⟨X.length + 1, hp0⟩
    ⟨X.reverse.length + 1, hp1⟩
  refine ⟨eAll, ?_⟩
  dsimp only [eAll, StateTransition.EvalsTo.trans]
  simp only [List.length_reverse, List.length_append, length_delimit, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_C]
  omega

-- ## Section 3: Derived combinators (proved in skeleton)

private theorem isPolyTime_pair {α β γ : Type}
    [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]
    {a : α → β} {b : α → γ}
    (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime (fun x => (a x, b x)) := by
  have hp1 : IsPolyTime (fun x => (x, a x)) := isPolyTime_pairId ha
  have hbfst : IsPolyTime (fun p : α × β => b p.1) := isPolyTime_comp isPolyTime_fst hb
  have hp2 : IsPolyTime (fun p : α × β => (p, b p.1)) := isPolyTime_pairId hbfst
  have hp12 : IsPolyTime (fun x => ((x, a x), b x)) := isPolyTime_comp hp1 hp2
  exact isPolyTime_comp hp12 isPolyTime_dropFirst


private theorem isPolyTime_append2 {α : Type} [BitstringEncoding α]
    {a b : α → List Bool} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime (fun x => a x ++ b x) :=
  isPolyTime_comp (isPolyTime_pair ha hb) isPolyTime_rawAppend
-- ## Section 4: Streaming bitstring extractors (Worker 1)

private def sixBit : List Bool := [true, false, true, true, false, false]

private def countTwos : List Bool → ℕ
  | true :: false :: rest => countTwos rest + 1
  | _ => 0

private def twosOut (xs : List Bool) : List Bool :=
  (List.replicate (countTwos xs) sixBit).flatten

private def stripTwos : List Bool → List Bool
  | true :: false :: rest => stripTwos rest
  | xs => xs

private def readFrameBody : List Bool → List Bool
  | true :: b :: xs => true :: b :: readFrameBody xs
  | false :: b :: _ => [false, b]
  | [b] => [b]
  | [] => []

private def readFrame : List Bool → List Bool
  | b0 :: b1 :: xs => b0 :: b1 :: readFrameBody xs
  | xs => xs

private def dropFrameBody : List Bool → List Bool
  | true :: _ :: xs => dropFrameBody xs
  | false :: _ :: xs => xs
  | _ => []

private def dropFrame : List Bool → List Bool
  | _ :: _ :: xs => dropFrameBody xs
  | _ => []

private lemma countTwos_inp (k : ℕ) (bs r : List Bool) :
    countTwos ((List.replicate k [true, false]).flatten ++
      (true :: true :: (bs.flatMap (fun b : Bool => [true, b]) ++ [false, false])) ++ r) = k := by
  induction k with
  | zero =>
    simp [countTwos]
  | succ k ih =>
    simp only [List.replicate_succ, List.flatten_cons, List.cons_append, List.nil_append, countTwos,
      ih]

private lemma twosOut_inp (k : ℕ) (bs r : List Bool) :
    twosOut ((List.replicate k [true, false]).flatten ++
      (true :: true :: (bs.flatMap (fun b : Bool => [true, b]) ++ [false, false])) ++ r) =
      (List.replicate k [true, false, true, true, false, false]).flatten := by
  rw [twosOut, countTwos_inp, sixBit]

private lemma stripTwos_inp (k : ℕ) (bs r : List Bool) :
    stripTwos ((List.replicate k [true, false]).flatten ++
      (true :: true :: (bs.flatMap (fun b : Bool => [true, b]) ++ [false, false])) ++ r) =
      (true :: true :: (bs.flatMap (fun b : Bool => [true, b]) ++ [false, false])) ++ r := by
  induction k with
  | zero =>
    simp [stripTwos]
  | succ k ih =>
    simp only [List.replicate_succ, List.flatten_cons, List.cons_append, List.nil_append, stripTwos,
      ih]

private lemma readFrameBody_flatMap (bs r : List Bool) :
    readFrameBody (bs.flatMap (fun b : Bool => [true, b]) ++ (false :: false :: r)) =
      bs.flatMap (fun b : Bool => [true, b]) ++ [false, false] := by
  induction bs with
  | nil =>
    simp [readFrameBody]
  | cons b bs ih =>
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, readFrameBody, ih]

private lemma readFrame_frame_append (bs r : List Bool) :
    readFrame ((true :: true :: (bs.flatMap (fun b : Bool => [true, b]) ++ [false, false])) ++ r) =
      true :: true :: (bs.flatMap (fun b : Bool => [true, b]) ++ [false, false]) := by
  simp only [List.cons_append, List.append_assoc, readFrame, readFrameBody_flatMap]

private lemma dropFrameBody_flatMap (bs r : List Bool) :
    dropFrameBody (bs.flatMap (fun b : Bool => [true, b]) ++ (false :: false :: r)) = r := by
  induction bs with
  | nil =>
    simp [dropFrameBody]
  | cons b bs ih =>
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, dropFrameBody, ih]

private lemma dropFrame_frame_append (bs r : List Bool) :
    dropFrame ((true :: true :: (bs.flatMap (fun b : Bool => [true, b]) ++ [false, false])) ++ r) =
      r := by
  simp only [List.cons_append, List.append_assoc, List.nil_append, dropFrame, dropFrameBody_flatMap]

private abbrev twosTM : FinTM2 where
  K := Fin 2
  k₀ := 0
  k₁ := 1
  Γ _ := Bool
  Λ := Fin 2
  main := 0
  σ := Option Bool
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m
    | 0 =>
      .pop 0 (fun _ o => o)
        (.branch (fun v => v.getD false)
          (.pop 0 (fun _ o => o)
            (.branch (fun v => v.isSome)
              (.branch (fun v => v.getD false)
                (.load (fun _ => none) (.goto (fun _ => 1)))
                (.push 1 (fun _ => false)
                  (.push 1 (fun _ => false)
                    (.push 1 (fun _ => true)
                      (.push 1 (fun _ => true)
                        (.push 1 (fun _ => false)
                          (.push 1 (fun _ => true)
                            (.load (fun _ => none) (.goto (fun _ => 0))))))))))
              (.load (fun _ => none) (.goto (fun _ => 1)))))
          (.load (fun _ => none) (.goto (fun _ => 1))))
    | 1 =>
      .pop 0 (fun _ o => o)
        (.branch (fun v => v.isSome)
          (.load (fun _ => none) (.goto (fun _ => 1)))
          .halt)

private abbrev mkTwosCfg (l : Option (Fin 2)) (s0 s1 : List Bool) : twosTM.Cfg :=
  ⟨l, none, fun i => if i = 0 then s0 else s1⟩

private lemma twos_p0 (n : ℕ) : ∀ (xs : List Bool) (m : ℕ), xs.length ≤ n →
    ∃ s rem, s + rem.length ≤ xs.length + 1 ∧
      (flip bind twosTM.step)^[s]
        (some (mkTwosCfg (some 0) xs (List.replicate m sixBit).flatten)) =
      some (mkTwosCfg (some 1) rem (List.replicate (countTwos xs + m) sixBit).flatten) := by
  induction n with
  | zero =>
    intro xs m hlen
    have hxs : xs = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
    subst hxs
    refine ⟨1, [], by simp, ?_⟩
    rw [Function.iterate_one, w2_flip_bind_some]
    change TM2.step twosTM.m ⟨some 0, none, _⟩ = some ⟨some 1, none, _⟩
    simp only [twosTM, countTwos, zero_add, TM2.step, TM2.stepAux, Function.update_self,
      Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0), ↓reduceIte, List.head?_nil,
      Option.getD_none, Bool.cond_false, List.tail_nil, Option.some.injEq, TM2.Cfg.mk.injEq,
      true_and]
    funext i; fin_cases i <;> simp
  | succ n ih =>
    intro xs m hlen
    rcases xs with _ | ⟨b0, _ | ⟨b1, rest⟩⟩
    · refine ⟨1, [], by simp, ?_⟩
      rw [Function.iterate_one, w2_flip_bind_some]
      change TM2.step twosTM.m ⟨some 0, none, _⟩ = some ⟨some 1, none, _⟩
      simp only [twosTM, countTwos, zero_add, TM2.step, TM2.stepAux, Function.update_self,
        Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0), ↓reduceIte, List.head?_nil,
        Option.getD_none, Bool.cond_false, List.tail_nil, Option.some.injEq, TM2.Cfg.mk.injEq,
        true_and]
      funext i; fin_cases i <;> simp
    · cases b0
      · refine ⟨1, [], by simp, ?_⟩
        rw [Function.iterate_one, w2_flip_bind_some]
        change TM2.step twosTM.m ⟨some 0, none, _⟩ = some ⟨some 1, none, _⟩
        simp only [twosTM, countTwos, zero_add, TM2.step, TM2.stepAux, Function.update_self,
          Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0), ↓reduceIte, List.head?_cons,
          Option.getD_some, Bool.cond_false, List.tail_cons, Option.some.injEq, TM2.Cfg.mk.injEq,
          true_and]
        funext i; fin_cases i <;> simp
      · refine ⟨1, [], by simp, ?_⟩
        rw [Function.iterate_one, w2_flip_bind_some]
        change TM2.step twosTM.m ⟨some 0, none, _⟩ = some ⟨some 1, none, _⟩
        simp only [twosTM, countTwos, zero_add, TM2.step, TM2.stepAux, Function.update_self,
          Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0), ↓reduceIte, List.head?_cons,
          Option.getD_some, Bool.cond_true, List.head?_nil, Option.isSome_none, Bool.cond_false,
          List.tail_cons, List.tail_nil, Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
        funext i; fin_cases i <;> simp
    · cases b0
      · refine ⟨1, b1 :: rest, by simp only [List.length_cons]; omega, ?_⟩
        rw [Function.iterate_one, w2_flip_bind_some]
        change TM2.step twosTM.m ⟨some 0, none, _⟩ = some ⟨some 1, none, _⟩
        simp only [twosTM, countTwos, zero_add, TM2.step, TM2.stepAux, Function.update_self,
          Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0), ↓reduceIte, List.head?_cons,
          Option.getD_some, Bool.cond_false, List.tail_cons, Option.some.injEq, TM2.Cfg.mk.injEq,
          true_and]
        funext i; fin_cases i <;> simp
      · cases b1
        · have hstep : twosTM.step
              (mkTwosCfg (some 0) (true :: false :: rest) (List.replicate m sixBit).flatten) =
              some (mkTwosCfg (some 0) rest (List.replicate (m + 1) sixBit).flatten) := by
            change TM2.step twosTM.m ⟨some 0, none, _⟩ = some ⟨some 0, none, _⟩
            simp [twosTM, TM2.step, TM2.stepAux]
            funext i; fin_cases i <;> simp [List.replicate_succ, sixBit]
          have hrlen : rest.length ≤ n := by simp only [List.length_cons] at hlen; omega
          obtain ⟨s, rem, hs, heq⟩ := ih rest (m + 1) hrlen
          refine ⟨s + 1, rem, by simp only [List.length_cons]; omega, ?_⟩
          rw [Function.iterate_succ_apply, w2_flip_bind_some, hstep, heq]
          have hc : countTwos rest + (m + 1) = countTwos (true :: false :: rest) + m := by
            simp only [countTwos]; omega
          rw [hc]
        · refine ⟨1, rest, by simp only [List.length_cons]; omega, ?_⟩
          rw [Function.iterate_one, w2_flip_bind_some]
          change TM2.step twosTM.m ⟨some 0, none, _⟩ = some ⟨some 1, none, _⟩
          simp [twosTM, countTwos, TM2.step, TM2.stepAux]
          funext i; fin_cases i <;> simp

private lemma twos_p1 (rem out : List Bool) :
    (flip bind twosTM.step)^[rem.length + 1] (some (mkTwosCfg (some 1) rem out)) =
      some (mkTwosCfg none [] out) := by
  induction rem with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, w2_flip_bind_some]
    change TM2.step twosTM.m ⟨some 1, none, _⟩ = some ⟨none, none, _⟩
    simp [twosTM, TM2.step, TM2.stepAux]
  | cons b rem ih =>
    have hstep : twosTM.step (mkTwosCfg (some 1) (b :: rem) out) =
        some (mkTwosCfg (some 1) rem out) := by
      change TM2.step twosTM.m ⟨some 1, none, _⟩ = some ⟨some 1, none, _⟩
      simp [twosTM, TM2.step, TM2.stepAux]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply, w2_flip_bind_some, hstep, ih]

private theorem isPolyTime_twosOut : IsPolyTime twosOut := by
  refine ⟨{
    tm := twosTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + Polynomial.C 2
    outputsFun := fun xs => ?_
  }⟩
  change TM2OutputsInTime twosTM (List.map (Equiv.refl Bool).invFun xs)
    (some (List.map (Equiv.refl Bool).invFun (twosOut xs)))
    ((Polynomial.X + Polynomial.C 2).eval xs.length)
  simp only [Equiv.refl, List.map_id]
  have h0ex := twos_p0 xs.length xs 0 le_rfl
  let s := Classical.choose h0ex
  have h1ex : ∃ rem, s + rem.length ≤ xs.length + 1 ∧
      (flip bind twosTM.step)^[s]
        (some (mkTwosCfg (some 0) xs (List.replicate 0 sixBit).flatten)) =
      some (mkTwosCfg (some 1) rem (List.replicate (countTwos xs + 0) sixBit).flatten) :=
    Classical.choose_spec h0ex
  let rem := Classical.choose h1ex
  have hspec : s + rem.length ≤ xs.length + 1 ∧
      (flip bind twosTM.step)^[s]
        (some (mkTwosCfg (some 0) xs (List.replicate 0 sixBit).flatten)) =
      some (mkTwosCfg (some 1) rem (List.replicate (countTwos xs + 0) sixBit).flatten) :=
    Classical.choose_spec h1ex
  have hinit : initList twosTM xs = mkTwosCfg (some 0) xs (List.replicate 0 sixBit).flatten := by
    simp only [initList, mkTwosCfg, twosTM, List.replicate_zero, List.flatten_nil]
    congr 1
  have hhalt : mkTwosCfg none [] (twosOut xs) = haltList twosTM (twosOut xs) := by
    simp only [haltList, mkTwosCfg, twosTM]
    congr 1; funext i; fin_cases i <;> rfl
  have hp0 : (flip bind twosTM.step)^[s] (some (initList twosTM xs)) =
      some (mkTwosCfg (some 1) rem (twosOut xs)) := by
    simpa only [hinit, Nat.add_zero, twosOut] using hspec.2
  have hp1 : (flip bind twosTM.step)^[rem.length + 1]
      (some (mkTwosCfg (some 1) rem (twosOut xs))) = some (haltList twosTM (twosOut xs)) := by
    rw [← hhalt]
    exact twos_p1 rem (twosOut xs)
  let eAll := StateTransition.EvalsTo.trans twosTM.step _ _ _ ⟨s, hp0⟩ ⟨rem.length + 1, hp1⟩
  refine ⟨eAll, ?_⟩
  dsimp only [eAll, StateTransition.EvalsTo.trans]
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
  have hs := hspec.1
  omega

private abbrev stripTwosTM : FinTM2 where
  K := Unit
  k₀ := ()
  k₁ := ()
  Γ _ := Bool
  Λ := Unit
  main := ()
  σ := Option Bool
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m _ :=
    .pop () (fun _ o => o)
      (.branch (fun v => v.isSome)
        (.branch (fun v => v.getD false)
          (.pop () (fun _ o => o)
            (.branch (fun v => v.isSome)
              (.branch (fun v => v.getD false)
                (.push () (fun _ => true)
                  (.push () (fun _ => true)
                    (.load (fun _ => none) .halt)))
                (.load (fun _ => none) (.goto (fun _ => ()))))
              (.push () (fun _ => true)
                (.load (fun _ => none) .halt))))
          (.push () (fun _ => false)
            (.load (fun _ => none) .halt)))
        .halt)

private abbrev mkStripCfg (l : Option Unit) (s0 : List Bool) : stripTwosTM.Cfg :=
  ⟨l, none, fun _ => s0⟩

private lemma strip_p0 (n : ℕ) : ∀ (xs : List Bool), xs.length ≤ n →
    ∃ s, s ≤ xs.length + 1 ∧
      (flip bind stripTwosTM.step)^[s] (some (mkStripCfg (some ()) xs)) =
      some (mkStripCfg none (stripTwos xs)) := by
  induction n with
  | zero =>
    intro xs hlen
    have hxs : xs = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
    subst hxs
    refine ⟨1, by simp, ?_⟩
    rw [Function.iterate_one, w2_flip_bind_some]
    change TM2.step stripTwosTM.m ⟨some (), none, _⟩ = some ⟨none, none, _⟩
    simp [stripTwosTM, stripTwos, TM2.step, TM2.stepAux]
  | succ n ih =>
    intro xs hlen
    rcases xs with _ | ⟨b0, _ | ⟨b1, rest⟩⟩
    · refine ⟨1, by simp, ?_⟩
      rw [Function.iterate_one, w2_flip_bind_some]
      change TM2.step stripTwosTM.m ⟨some (), none, _⟩ = some ⟨none, none, _⟩
      simp [stripTwosTM, stripTwos, TM2.step, TM2.stepAux]
    · cases b0
      · refine ⟨1, by simp, ?_⟩
        rw [Function.iterate_one, w2_flip_bind_some]
        change TM2.step stripTwosTM.m ⟨some (), none, _⟩ = some ⟨none, none, _⟩
        simp [stripTwosTM, stripTwos, TM2.step, TM2.stepAux]
      · refine ⟨1, by simp, ?_⟩
        rw [Function.iterate_one, w2_flip_bind_some]
        change TM2.step stripTwosTM.m ⟨some (), none, _⟩ = some ⟨none, none, _⟩
        simp [stripTwosTM, stripTwos, TM2.step, TM2.stepAux]
    · cases b0
      · refine ⟨1, by simp, ?_⟩
        rw [Function.iterate_one, w2_flip_bind_some]
        change TM2.step stripTwosTM.m ⟨some (), none, _⟩ = some ⟨none, none, _⟩
        simp [stripTwosTM, stripTwos, TM2.step, TM2.stepAux]
      · cases b1
        · have hstep : stripTwosTM.step (mkStripCfg (some ()) (true :: false :: rest)) =
              some (mkStripCfg (some ()) rest) := by
            change TM2.step stripTwosTM.m ⟨some (), none, _⟩ = some ⟨some (), none, _⟩
            simp [stripTwosTM, TM2.step, TM2.stepAux]
            funext i; cases i; simp
          have hrlen : rest.length ≤ n := by simp only [List.length_cons] at hlen; omega
          obtain ⟨s, hs, heq⟩ := ih rest hrlen
          refine ⟨s + 1, by simp only [List.length_cons]; omega, ?_⟩
          rw [Function.iterate_succ_apply, w2_flip_bind_some, hstep, heq]
          rfl
        · refine ⟨1, by simp, ?_⟩
          rw [Function.iterate_one, w2_flip_bind_some]
          change TM2.step stripTwosTM.m ⟨some (), none, _⟩ = some ⟨none, none, _⟩
          simp [stripTwosTM, stripTwos, TM2.step, TM2.stepAux]

private theorem isPolyTime_stripTwos : IsPolyTime stripTwos := by
  refine ⟨{
    tm := stripTwosTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + Polynomial.C 1
    outputsFun := fun xs => ?_
  }⟩
  change TM2OutputsInTime stripTwosTM (List.map (Equiv.refl Bool).invFun xs)
    (some (List.map (Equiv.refl Bool).invFun (stripTwos xs)))
    ((Polynomial.X + Polynomial.C 1).eval xs.length)
  simp only [Equiv.refl, List.map_id]
  have hex := strip_p0 xs.length xs le_rfl
  let s := Classical.choose hex
  have hspec : s ≤ xs.length + 1 ∧
      (flip bind stripTwosTM.step)^[s] (some (mkStripCfg (some ()) xs)) =
        some (mkStripCfg none (stripTwos xs)) :=
    Classical.choose_spec hex
  have hinit : initList stripTwosTM xs = mkStripCfg (some ()) xs := by
    simp only [initList, mkStripCfg, stripTwosTM]
    congr 1
  have hhalt : mkStripCfg none (stripTwos xs) = haltList stripTwosTM (stripTwos xs) := by
    simp only [haltList, mkStripCfg, stripTwosTM]
    congr 1
  have hp : (flip bind stripTwosTM.step)^[s] (some (initList stripTwosTM xs)) =
      some (haltList stripTwosTM (stripTwos xs)) := by
    rw [hinit, ← hhalt]; exact hspec.2
  refine ⟨⟨s, hp⟩, ?_⟩
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
  exact hspec.1

private abbrev readFrameTM : FinTM2 where
  K := Fin 2
  k₀ := 0
  k₁ := 0
  Γ _ := Bool
  Λ := Fin 4
  main := 0
  σ := Option Bool
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m
    | 0 =>
      .pop 0 (fun _ o => o)
        (.branch (fun v => v.isSome)
          (.push 1 (fun v => v.getD false)
            (.pop 0 (fun _ o => o)
              (.branch (fun v => v.isSome)
                (.push 1 (fun v => v.getD false)
                  (.load (fun _ => none) (.goto (fun _ => 1))))
                (.load (fun _ => none) (.goto (fun _ => 3))))))
          (.load (fun _ => none) (.goto (fun _ => 3))))
    | 1 =>
      .pop 0 (fun _ o => o)
        (.branch (fun v => v.isSome)
          (.push 1 (fun v => v.getD false)
            (.branch (fun v => v.getD false)
              (.pop 0 (fun _ o => o)
                (.branch (fun v => v.isSome)
                  (.push 1 (fun v => v.getD false)
                    (.load (fun _ => none) (.goto (fun _ => 1))))
                  (.load (fun _ => none) (.goto (fun _ => 2)))))
              (.pop 0 (fun _ o => o)
                (.branch (fun v => v.isSome)
                  (.push 1 (fun v => v.getD false)
                    (.load (fun _ => none) (.goto (fun _ => 2))))
                  (.load (fun _ => none) (.goto (fun _ => 2)))))))
          (.load (fun _ => none) (.goto (fun _ => 2))))
    | 2 =>
      .pop 0 (fun _ o => o)
        (.branch (fun v => v.isSome)
          (.load (fun _ => none) (.goto (fun _ => 2)))
          (.load (fun _ => none) (.goto (fun _ => 3))))
    | 3 =>
      .pop 1 (fun _ o => o)
        (.branch (fun v => v.isSome)
          (.push 0 (fun v => v.getD false)
            (.load (fun _ => none) (.goto (fun _ => 3))))
          .halt)

private abbrev mkRFCfg (l : Option (Fin 4)) (s0 s1 : List Bool) : readFrameTM.Cfg :=
  ⟨l, none, fun i => if i = 0 then s0 else s1⟩

private lemma readFrameBody_length_le (xs : List Bool) : (readFrameBody xs).length ≤ xs.length := by
  fun_induction readFrameBody xs with
  | case1 b xs ih => simp only [List.length_cons]; omega
  | case2 b _ => simp
  | case3 b => simp
  | case4 => simp

private lemma rf_p1 (n : ℕ) : ∀ (xs acc : List Bool), xs.length ≤ n →
    ∃ s rem, s + rem.length ≤ xs.length + 1 ∧
      (flip bind readFrameTM.step)^[s] (some (mkRFCfg (some 1) xs acc)) =
      some (mkRFCfg (some 2) rem ((readFrameBody xs).reverse ++ acc)) := by
  induction n with
  | zero =>
    intro xs acc hlen
    have hxs : xs = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
    subst hxs
    refine ⟨1, [], by simp, ?_⟩
    rw [Function.iterate_one, w2_flip_bind_some]
    change TM2.step readFrameTM.m ⟨some 1, none, _⟩ = some ⟨some 2, none, _⟩
    simp [readFrameTM, readFrameBody, TM2.step, TM2.stepAux]
  | succ n ih =>
    intro xs acc hlen
    rcases xs with _ | ⟨b0, _ | ⟨b1, rest⟩⟩
    · refine ⟨1, [], by simp, ?_⟩
      rw [Function.iterate_one, w2_flip_bind_some]
      change TM2.step readFrameTM.m ⟨some 1, none, _⟩ = some ⟨some 2, none, _⟩
      simp [readFrameTM, readFrameBody, TM2.step, TM2.stepAux]
    · cases b0
      · refine ⟨1, [], by simp, ?_⟩
        rw [Function.iterate_one, w2_flip_bind_some]
        change TM2.step readFrameTM.m ⟨some 1, none, _⟩ = some ⟨some 2, none, _⟩
        simp [readFrameTM, readFrameBody, TM2.step, TM2.stepAux]
        funext i; fin_cases i <;> simp
      · refine ⟨1, [], by simp, ?_⟩
        rw [Function.iterate_one, w2_flip_bind_some]
        change TM2.step readFrameTM.m ⟨some 1, none, _⟩ = some ⟨some 2, none, _⟩
        simp [readFrameTM, readFrameBody, TM2.step, TM2.stepAux]
        funext i; fin_cases i <;> simp
    · cases b0
      · refine ⟨1, rest, by simp only [List.length_cons]; omega, ?_⟩
        rw [Function.iterate_one, w2_flip_bind_some]
        change TM2.step readFrameTM.m ⟨some 1, none, _⟩ = some ⟨some 2, none, _⟩
        simp [readFrameTM, readFrameBody, TM2.step, TM2.stepAux]
        funext i; fin_cases i <;> simp
      · have hstep : readFrameTM.step (mkRFCfg (some 1) (true :: b1 :: rest) acc) =
            some (mkRFCfg (some 1) rest (b1 :: true :: acc)) := by
          change TM2.step readFrameTM.m ⟨some 1, none, _⟩ = some ⟨some 1, none, _⟩
          simp [readFrameTM, TM2.step, TM2.stepAux]
          funext i; fin_cases i <;> simp
        have hrlen : rest.length ≤ n := by simp only [List.length_cons] at hlen; omega
        obtain ⟨s, rem, hs, heq⟩ := ih rest (b1 :: true :: acc) hrlen
        refine ⟨s + 1, rem, by simp only [List.length_cons]; omega, ?_⟩
        rw [Function.iterate_succ_apply, w2_flip_bind_some, hstep, heq]
        simp only [readFrameBody, List.reverse_cons, List.append_assoc, List.cons_append,
          List.nil_append]

private lemma rf_p2 (rem acc : List Bool) :
    (flip bind readFrameTM.step)^[rem.length + 1] (some (mkRFCfg (some 2) rem acc)) =
      some (mkRFCfg (some 3) [] acc) := by
  induction rem with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, w2_flip_bind_some]
    change TM2.step readFrameTM.m ⟨some 2, none, _⟩ = some ⟨some 3, none, _⟩
    simp [readFrameTM, TM2.step, TM2.stepAux]
  | cons b rem ih =>
    have hstep : readFrameTM.step (mkRFCfg (some 2) (b :: rem) acc) =
        some (mkRFCfg (some 2) rem acc) := by
      change TM2.step readFrameTM.m ⟨some 2, none, _⟩ = some ⟨some 2, none, _⟩
      simp [readFrameTM, TM2.step, TM2.stepAux]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply, w2_flip_bind_some, hstep, ih]

private lemma rf_p3 (zs acc : List Bool) :
    (flip bind readFrameTM.step)^[zs.length + 1] (some (mkRFCfg (some 3) acc zs)) =
      some (mkRFCfg none (zs.reverse ++ acc) []) := by
  induction zs generalizing acc with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, w2_flip_bind_some]
    change TM2.step readFrameTM.m ⟨some 3, none, _⟩ = some ⟨none, none, _⟩
    simp [readFrameTM, TM2.step, TM2.stepAux]
  | cons b zs ih =>
    have hstep : readFrameTM.step (mkRFCfg (some 3) acc (b :: zs)) =
        some (mkRFCfg (some 3) (b :: acc) zs) := by
      change TM2.step readFrameTM.m ⟨some 3, none, _⟩ = some ⟨some 3, none, _⟩
      simp [readFrameTM, TM2.step, TM2.stepAux]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply, w2_flip_bind_some, hstep, ih,
      List.reverse_cons, List.append_assoc, List.singleton_append]

private theorem isPolyTime_readFrame : IsPolyTime readFrame := by
  refine ⟨{
    tm := readFrameTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.C 2 * Polynomial.X + Polynomial.C 4
    outputsFun := fun xs => ?_
  }⟩
  change TM2OutputsInTime readFrameTM (List.map (Equiv.refl Bool).invFun xs)
    (some (List.map (Equiv.refl Bool).invFun (readFrame xs)))
    ((Polynomial.C 2 * Polynomial.X + Polynomial.C 4).eval xs.length)
  simp only [Equiv.refl, List.map_id]
  have hinit : initList readFrameTM xs = mkRFCfg (some 0) xs [] := by
    simp only [initList, mkRFCfg, readFrameTM]
    congr 1
  have hhalt : mkRFCfg none (readFrame xs) [] = haltList readFrameTM (readFrame xs) := by
    simp only [haltList, mkRFCfg, readFrameTM]
    congr 1
  rcases xs with _ | ⟨b0, _ | ⟨b1, rest⟩⟩
  · have hp0 : (flip bind readFrameTM.step)^[1] (some (initList readFrameTM [])) =
        some (mkRFCfg (some 3) [] []) := by
      rw [hinit, Function.iterate_one, w2_flip_bind_some]
      change TM2.step readFrameTM.m ⟨some 0, none, _⟩ = some ⟨some 3, none, _⟩
      simp [readFrameTM, TM2.step, TM2.stepAux]
    have hp3 := rf_p3 [] []
    simp only [List.reverse_nil, List.nil_append, List.length_nil, zero_add] at hp3
    rw [show mkRFCfg none [] [] = haltList readFrameTM (readFrame []) from hhalt] at hp3
    let eAll := StateTransition.EvalsTo.trans readFrameTM.step _ _ _ ⟨1, hp0⟩ ⟨1, hp3⟩
    refine ⟨eAll, ?_⟩
    dsimp only [eAll, StateTransition.EvalsTo.trans]
    simp only [List.length_nil, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X]
    omega
  · have hp0 : (flip bind readFrameTM.step)^[1] (some (initList readFrameTM [b0])) =
        some (mkRFCfg (some 3) [] [b0]) := by
      rw [hinit, Function.iterate_one, w2_flip_bind_some]
      change TM2.step readFrameTM.m ⟨some 0, none, _⟩ = some ⟨some 3, none, _⟩
      simp [readFrameTM, TM2.step, TM2.stepAux]
      funext i; fin_cases i <;> simp
    have hp3 := rf_p3 [b0] []
    simp only [List.reverse_singleton, List.singleton_append, List.length_singleton] at hp3
    rw [show mkRFCfg none [b0] [] = haltList readFrameTM (readFrame [b0]) from hhalt] at hp3
    let eAll := StateTransition.EvalsTo.trans readFrameTM.step _ _ _ ⟨1, hp0⟩ ⟨2, hp3⟩
    refine ⟨eAll, ?_⟩
    dsimp only [eAll, StateTransition.EvalsTo.trans]
    simp only [List.length_singleton, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X]
    omega
  · have hp0 : (flip bind readFrameTM.step)^[1]
        (some (initList readFrameTM (b0 :: b1 :: rest))) =
        some (mkRFCfg (some 1) rest [b1, b0]) := by
      rw [hinit, Function.iterate_one, w2_flip_bind_some]
      change TM2.step readFrameTM.m ⟨some 0, none, _⟩ = some ⟨some 1, none, _⟩
      simp [readFrameTM, TM2.step, TM2.stepAux]
      funext i; fin_cases i <;> simp
    have h1ex := rf_p1 rest.length rest [b1, b0] le_rfl
    let s := Classical.choose h1ex
    have hremex : ∃ rem, s + rem.length ≤ rest.length + 1 ∧
        (flip bind readFrameTM.step)^[s] (some (mkRFCfg (some 1) rest [b1, b0])) =
          some (mkRFCfg (some 2) rem ((readFrameBody rest).reverse ++ [b1, b0])) :=
      Classical.choose_spec h1ex
    let rem := Classical.choose hremex
    have hspec : s + rem.length ≤ rest.length + 1 ∧
        (flip bind readFrameTM.step)^[s] (some (mkRFCfg (some 1) rest [b1, b0])) =
          some (mkRFCfg (some 2) rem ((readFrameBody rest).reverse ++ [b1, b0])) :=
      Classical.choose_spec hremex
    have hp1 : (flip bind readFrameTM.step)^[s] (some (mkRFCfg (some 1) rest [b1, b0])) =
        some (mkRFCfg (some 2) rem ((readFrameBody rest).reverse ++ [b1, b0])) := hspec.2
    have hp2 := rf_p2 rem ((readFrameBody rest).reverse ++ [b1, b0])
    have hp3 := rf_p3 ((readFrameBody rest).reverse ++ [b1, b0]) []
    have hrev : (((readFrameBody rest).reverse ++ [b1, b0]).reverse ++ []) =
        readFrame (b0 :: b1 :: rest) := by
      simp [readFrame]
    rw [hrev, hhalt] at hp3
    let e01 := StateTransition.EvalsTo.trans readFrameTM.step _ _ _ ⟨1, hp0⟩ ⟨s, hp1⟩
    let e02 := StateTransition.EvalsTo.trans readFrameTM.step _ _ _ e01 ⟨rem.length + 1, hp2⟩
    let eAll := StateTransition.EvalsTo.trans readFrameTM.step _ _ _ e02
      ⟨((readFrameBody rest).reverse ++ [b1, b0]).length + 1, hp3⟩
    refine ⟨eAll, ?_⟩
    dsimp only [eAll, e02, e01, StateTransition.EvalsTo.trans]
    have hbnd := readFrameBody_length_le rest
    have hs := hspec.1
    simp only [List.length_append, List.length_reverse, List.length_cons, List.length_nil,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    omega

private abbrev dropFrameTM : FinTM2 where
  K := Unit
  k₀ := ()
  k₁ := ()
  Γ _ := Bool
  Λ := Fin 2
  main := 0
  σ := Option Bool
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m
    | 0 =>
      .pop () (fun _ o => o)
        (.pop () (fun _ o => o)
          (.load (fun _ => none) (.goto (fun _ => 1))))
    | 1 =>
      .pop () (fun _ o => o)
        (.branch (fun v => v.getD false)
          (.pop () (fun _ o => o)
            (.load (fun _ => none) (.goto (fun _ => 1))))
          (.pop () (fun _ o => o)
            (.load (fun _ => none) .halt)))

private abbrev mkDropFrameCfg (l : Option (Fin 2)) (s0 : List Bool) : dropFrameTM.Cfg :=
  ⟨l, none, fun _ => s0⟩

private lemma df_p1 (n : ℕ) : ∀ (xs : List Bool), xs.length ≤ n →
    ∃ s, s ≤ xs.length + 1 ∧
      (flip bind dropFrameTM.step)^[s] (some (mkDropFrameCfg (some 1) xs)) =
      some (mkDropFrameCfg none (dropFrameBody xs)) := by
  induction n with
  | zero =>
    intro xs hlen
    have hxs : xs = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
    subst hxs
    refine ⟨1, by simp, ?_⟩
    rw [Function.iterate_one, w2_flip_bind_some]
    change TM2.step dropFrameTM.m ⟨some 1, none, _⟩ = some ⟨none, none, _⟩
    simp [dropFrameTM, dropFrameBody, TM2.step, TM2.stepAux]
  | succ n ih =>
    intro xs hlen
    rcases xs with _ | ⟨b0, _ | ⟨b1, rest⟩⟩
    · refine ⟨1, by simp, ?_⟩
      rw [Function.iterate_one, w2_flip_bind_some]
      change TM2.step dropFrameTM.m ⟨some 1, none, _⟩ = some ⟨none, none, _⟩
      simp [dropFrameTM, dropFrameBody, TM2.step, TM2.stepAux]
    · cases b0
      · refine ⟨1, by simp, ?_⟩
        rw [Function.iterate_one, w2_flip_bind_some]
        change TM2.step dropFrameTM.m ⟨some 1, none, _⟩ = some ⟨none, none, _⟩
        simp [dropFrameTM, dropFrameBody, TM2.step, TM2.stepAux]
        funext i; cases i; simp
      · have hstep1 : dropFrameTM.step (mkDropFrameCfg (some 1) [true]) =
            some (mkDropFrameCfg (some 1) []) := by
          change TM2.step dropFrameTM.m ⟨some 1, none, _⟩ = some ⟨some 1, none, _⟩
          simp [dropFrameTM, TM2.step, TM2.stepAux]
          funext i; cases i; simp
        have hstep2 : dropFrameTM.step (mkDropFrameCfg (some 1) []) =
            some (mkDropFrameCfg none []) := by
          change TM2.step dropFrameTM.m ⟨some 1, none, _⟩ = some ⟨none, none, _⟩
          simp [dropFrameTM, TM2.step, TM2.stepAux]
        refine ⟨2, by simp, ?_⟩
        rw [Function.iterate_succ_apply, w2_flip_bind_some, hstep1, Function.iterate_one,
          w2_flip_bind_some, hstep2]
        rfl
    · cases b0
      · refine ⟨1, by simp, ?_⟩
        rw [Function.iterate_one, w2_flip_bind_some]
        change TM2.step dropFrameTM.m ⟨some 1, none, _⟩ = some ⟨none, none, _⟩
        simp [dropFrameTM, dropFrameBody, TM2.step, TM2.stepAux]
        funext i; cases i; simp
      · have hstep : dropFrameTM.step (mkDropFrameCfg (some 1) (true :: b1 :: rest)) =
            some (mkDropFrameCfg (some 1) rest) := by
          change TM2.step dropFrameTM.m ⟨some 1, none, _⟩ = some ⟨some 1, none, _⟩
          simp [dropFrameTM, TM2.step, TM2.stepAux]
          funext i; cases i; simp
        have hrlen : rest.length ≤ n := by simp only [List.length_cons] at hlen; omega
        obtain ⟨s, hs, heq⟩ := ih rest hrlen
        refine ⟨s + 1, by simp only [List.length_cons]; omega, ?_⟩
        rw [Function.iterate_succ_apply, w2_flip_bind_some, hstep, heq]
        rfl

private theorem isPolyTime_dropFrame : IsPolyTime dropFrame := by
  refine ⟨{
    tm := dropFrameTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + Polynomial.C 3
    outputsFun := fun xs => ?_
  }⟩
  change TM2OutputsInTime dropFrameTM (List.map (Equiv.refl Bool).invFun xs)
    (some (List.map (Equiv.refl Bool).invFun (dropFrame xs)))
    ((Polynomial.X + Polynomial.C 3).eval xs.length)
  simp only [Equiv.refl, List.map_id]
  have hinit : initList dropFrameTM xs = mkDropFrameCfg (some 0) xs := by
    simp only [initList, mkDropFrameCfg, dropFrameTM]
    congr 1
  have hhalt : mkDropFrameCfg none (dropFrame xs) = haltList dropFrameTM (dropFrame xs) := by
    simp only [haltList, mkDropFrameCfg, dropFrameTM]
    congr 1
  have hp0 : (flip bind dropFrameTM.step)^[1] (some (initList dropFrameTM xs)) =
      some (mkDropFrameCfg (some 1) xs.tail.tail) := by
    rw [hinit, Function.iterate_one, w2_flip_bind_some]
    change TM2.step dropFrameTM.m ⟨some 0, none, _⟩ = some ⟨some 1, none, _⟩
    simp [dropFrameTM, TM2.step, TM2.stepAux]
    funext i; cases i; simp
  have heq_df : dropFrame xs = dropFrameBody xs.tail.tail := by
    rcases xs with _ | ⟨_, _ | ⟨_, _⟩⟩ <;> rfl
  have hex := df_p1 xs.tail.tail.length xs.tail.tail le_rfl
  let s := Classical.choose hex
  have hspec : s ≤ xs.tail.tail.length + 1 ∧
      (flip bind dropFrameTM.step)^[s] (some (mkDropFrameCfg (some 1) xs.tail.tail)) =
        some (mkDropFrameCfg none (dropFrameBody xs.tail.tail)) :=
    Classical.choose_spec hex
  have hp1 : (flip bind dropFrameTM.step)^[s] (some (mkDropFrameCfg (some 1) xs.tail.tail)) =
      some (haltList dropFrameTM (dropFrame xs)) := by
    rw [← hhalt, heq_df]; exact hspec.2
  let eAll := StateTransition.EvalsTo.trans dropFrameTM.step _ _ _ ⟨1, hp0⟩ ⟨s, hp1⟩
  refine ⟨eAll, ?_⟩
  dsimp only [eAll, StateTransition.EvalsTo.trans]
  have htl : xs.tail.tail.length ≤ xs.length := by
    simp only [List.length_tail]; omega
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
  have hs := hspec.1
  omega

-- ## Section 5: Unary polynomial evaluation and take-by-length (Worker 2)

private def toUnary (xs : List Bool) : List Bool :=
  List.replicate xs.length true

private def unaryMulFn (p : List Bool × List Bool) : List Bool :=
  List.replicate (p.1.length * p.2.length) true

private def takeByLen (p : List Bool × List Bool) : List Bool :=
  p.2.take p.1.length

private abbrev toUnaryTM : FinTM2 where
  K := Fin 2
  k₀ := 0
  k₁ := 1
  Γ _ := Bool
  Λ := Unit
  main := ()
  σ := Option Bool
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m _ :=
    .pop 0 (fun _ o => o)
      (.branch (fun v => v.isSome)
        (.push 1 (fun _ => true)
          (.load (fun _ => none) (.goto (fun _ => ()))))
        (.load (fun _ => none) .halt))

private abbrev mkToUnaryCfg (l : Option (Fin 2)) (s0 s1 : List Bool) : toUnaryTM.Cfg :=
  ⟨l, none, fun i => if i = 0 then s0 else s1⟩

private lemma toUnary_eval (xs acc : List Bool) :
    (flip bind toUnaryTM.step)^[xs.length + 1] (some (mkToUnaryCfg (some 0) xs acc)) =
      some (mkToUnaryCfg none [] (List.replicate xs.length true ++ acc)) := by
  induction xs generalizing acc with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, w2_flip_bind_some]
    change TM2.step toUnaryTM.m ⟨some 0, none, _⟩ = some ⟨none, none, _⟩
    simp only [toUnaryTM, TM2.step, TM2.stepAux, ↓reduceIte, List.head?_nil,
      Option.isSome_none, Bool.cond_false, List.tail_nil, List.replicate_zero,
      List.nil_append, Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
    funext i; fin_cases i <;> simp
  | cons b xs ih =>
    have hstep : toUnaryTM.step (mkToUnaryCfg (some 0) (b :: xs) acc) =
        some (mkToUnaryCfg (some 0) xs (true :: acc)) := by
      change TM2.step toUnaryTM.m ⟨some 0, none, _⟩ = some ⟨some 0, none, _⟩
      simp only [toUnaryTM, TM2.step, TM2.stepAux, ↓reduceIte, List.head?_cons,
        Option.isSome_some, Bool.cond_true, List.tail_cons, Option.some.injEq, TM2.Cfg.mk.injEq,
        true_and]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply, w2_flip_bind_some, hstep, ih,
      List.replicate_add, List.replicate_one, List.append_assoc, List.singleton_append]

private theorem isPolyTime_toUnary : IsPolyTime toUnary := by
  refine ⟨{
    tm := toUnaryTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + Polynomial.C 1
    outputsFun := fun xs => ?_
  }⟩
  change TM2OutputsInTime toUnaryTM (List.map (Equiv.refl Bool).invFun xs)
    (some (List.map (Equiv.refl Bool).invFun (List.replicate xs.length true)))
    ((Polynomial.X + Polynomial.C 1).eval xs.length)
  simp only [Equiv.refl, List.map_id]
  have hinit : initList toUnaryTM xs = mkToUnaryCfg (some 0) xs [] := rfl
  have hhalt : mkToUnaryCfg none [] (List.replicate xs.length true) =
      haltList toUnaryTM (List.replicate xs.length true) := by
    dsimp only [mkToUnaryCfg, haltList]
    congr 1
    funext i; fin_cases i <;> rfl
  have hev := toUnary_eval xs []
  rw [List.append_nil, ← hinit, hhalt] at hev
  refine ⟨⟨xs.length + 1, by simpa only [Option.map_some] using hev⟩, ?_⟩
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
  omega

private abbrev unaryMulTM : FinTM2 where
  K := Fin 4
  k₀ := 0
  k₁ := 3
  Γ _ := Bool
  Λ := Fin 5
  main := 0
  σ := Option Bool
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m
    | 0 =>
      .pop 0 (fun _ o => o)
        (.branch (fun v => v.getD false)
          (.pop 0 (fun _ _ => none)
            (.push 1 (fun _ => true)
              (.load (fun _ => none) (.goto (fun _ => 0)))))
          (.load (fun _ => none) (.goto (fun _ => 1))))
    | 1 =>
      .pop 1 (fun _ o => o)
        (.branch (fun v => v.isSome)
          (.load (fun _ => none) (.goto (fun _ => 2)))
          (.load (fun _ => none) (.goto (fun _ => 4))))
    | 2 =>
      .pop 0 (fun _ o => o)
        (.branch (fun v => v.isSome)
          (.push 2 (fun v => v.getD false)
            (.push 3 (fun _ => true)
              (.load (fun _ => none) (.goto (fun _ => 2)))))
          (.load (fun _ => none) (.goto (fun _ => 3))))
    | 3 =>
      .pop 2 (fun _ o => o)
        (.branch (fun v => v.isSome)
          (.push 0 (fun v => v.getD false)
            (.load (fun _ => none) (.goto (fun _ => 3))))
          (.load (fun _ => none) (.goto (fun _ => 1))))
    | 4 =>
      .pop 0 (fun _ o => o)
        (.branch (fun v => v.isSome)
          (.load (fun _ => none) (.goto (fun _ => 4)))
          (.load (fun _ => none) .halt))

private abbrev mkMulCfg (l : Option (Fin 5)) (s0 s1 s2 s3 : List Bool) : unaryMulTM.Cfg :=
  ⟨l, none, fun i => match i with | 0 => s0 | 1 => s1 | 2 => s2 | 3 => s3⟩

private lemma mul_p0 (u v acc1 : List Bool) :
    (flip bind unaryMulTM.step)^[u.length + 1]
      (some (mkMulCfg (some 0) (delimit u ++ v) acc1 [] [])) =
      some (mkMulCfg (some 1) v (List.replicate u.length true ++ acc1) [] []) := by
  induction u generalizing acc1 with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, w2_flip_bind_some]
    change TM2.step unaryMulTM.m ⟨some 0, none, _⟩ = some ⟨some 1, none, _⟩
    simp only [unaryMulTM, delimit, List.singleton_append, TM2.step, TM2.stepAux,
      List.head?_cons, Option.getD_some, Bool.cond_false, List.tail_cons,
      List.replicate_zero, List.nil_append, Option.some.injEq,
      TM2.Cfg.mk.injEq, true_and]
    funext i; fin_cases i <;> simp
  | cons b u ih =>
    have hstep : unaryMulTM.step
        (mkMulCfg (some 0) (delimit (b :: u) ++ v) acc1 [] []) =
        some (mkMulCfg (some 0) (delimit u ++ v) (true :: acc1) [] []) := by
      change TM2.step unaryMulTM.m ⟨some 0, none, _⟩ = some ⟨some 0, none, _⟩
      simp only [unaryMulTM, delimit, List.cons_append, TM2.step, TM2.stepAux,
        List.head?_cons, Option.getD_some, Bool.cond_true, List.tail_cons,
        Function.update_self, Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply, w2_flip_bind_some, hstep, ih,
      List.replicate_add, List.replicate_one, List.append_assoc, List.singleton_append]

private lemma mul_p2 (v s1 s2 s3 : List Bool) :
    (flip bind unaryMulTM.step)^[v.length + 1]
      (some (mkMulCfg (some 2) v s1 s2 s3)) =
      some (mkMulCfg (some 3) [] s1 (v.reverse ++ s2) (List.replicate v.length true ++ s3)) := by
  induction v generalizing s2 s3 with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, w2_flip_bind_some]
    change TM2.step unaryMulTM.m ⟨some 2, none, _⟩ = some ⟨some 3, none, _⟩
    simp only [unaryMulTM, TM2.step, TM2.stepAux, List.head?_nil, Option.isSome_none,
      Bool.cond_false, List.tail_nil, List.reverse_nil, List.nil_append,
      List.replicate_zero, Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
    funext i; fin_cases i <;> simp
  | cons b v ih =>
    have hstep : unaryMulTM.step (mkMulCfg (some 2) (b :: v) s1 s2 s3) =
        some (mkMulCfg (some 2) v s1 (b :: s2) (true :: s3)) := by
      change TM2.step unaryMulTM.m ⟨some 2, none, _⟩ = some ⟨some 2, none, _⟩
      simp only [unaryMulTM, TM2.step, TM2.stepAux, List.head?_cons, Option.isSome_some,
        Bool.cond_true, List.tail_cons, Option.getD_some, Option.some.injEq, TM2.Cfg.mk.injEq,
        true_and]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply, w2_flip_bind_some, hstep, ih,
      List.reverse_cons, List.append_assoc, List.singleton_append,
      List.replicate_add, List.replicate_one, List.append_assoc, List.singleton_append]

private lemma mul_p3 (w s0 s1 s3 : List Bool) :
    (flip bind unaryMulTM.step)^[w.length + 1]
      (some (mkMulCfg (some 3) s0 s1 w s3)) =
      some (mkMulCfg (some 1) (w.reverse ++ s0) s1 [] s3) := by
  induction w generalizing s0 with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, w2_flip_bind_some]
    change TM2.step unaryMulTM.m ⟨some 3, none, _⟩ = some ⟨some 1, none, _⟩
    simp only [unaryMulTM, TM2.step, TM2.stepAux, List.head?_nil, Option.isSome_none,
      Bool.cond_false, List.tail_nil, List.reverse_nil, List.nil_append, Option.some.injEq,
      TM2.Cfg.mk.injEq, true_and]
    funext i; fin_cases i <;> simp
  | cons b w ih =>
    have hstep : unaryMulTM.step (mkMulCfg (some 3) s0 s1 (b :: w) s3) =
        some (mkMulCfg (some 3) (b :: s0) s1 w s3) := by
      change TM2.step unaryMulTM.m ⟨some 3, none, _⟩ = some ⟨some 3, none, _⟩
      simp only [unaryMulTM, TM2.step, TM2.stepAux, List.head?_cons, Option.isSome_some,
        Bool.cond_true, List.tail_cons, Option.getD_some, Option.some.injEq, TM2.Cfg.mk.injEq,
        true_and]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply, w2_flip_bind_some, hstep, ih,
      List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma mul_p4 (v s3 : List Bool) :
    (flip bind unaryMulTM.step)^[v.length + 1]
      (some (mkMulCfg (some 4) v [] [] s3)) =
      some (mkMulCfg none [] [] [] s3) := by
  induction v with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, w2_flip_bind_some]
    change TM2.step unaryMulTM.m ⟨some 4, none, _⟩ = some ⟨none, none, _⟩
    simp only [unaryMulTM, TM2.step, TM2.stepAux, List.head?_nil, Option.isSome_none,
      Bool.cond_false, List.tail_nil, Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
    funext i; fin_cases i <;> simp
  | cons b v ih =>
    have hstep : unaryMulTM.step (mkMulCfg (some 4) (b :: v) [] [] s3) =
        some (mkMulCfg (some 4) v [] [] s3) := by
      change TM2.step unaryMulTM.m ⟨some 4, none, _⟩ = some ⟨some 4, none, _⟩
      simp only [unaryMulTM, TM2.step, TM2.stepAux, List.head?_cons, Option.isSome_some,
        Bool.cond_true, List.tail_cons, Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply, w2_flip_bind_some, hstep, ih]

private lemma mul_loop (m : ℕ) (v acc3 : List Bool) :
    (flip bind unaryMulTM.step)^[m * (2 * v.length + 3) + (v.length + 2)]
      (some (mkMulCfg (some 1) v (List.replicate m true) [] acc3)) =
      some (mkMulCfg none [] [] [] (List.replicate (m * v.length) true ++ acc3)) := by
  induction m generalizing acc3 with
  | zero =>
    have hstep : unaryMulTM.step (mkMulCfg (some 1) v [] [] acc3) =
        some (mkMulCfg (some 4) v [] [] acc3) := by
      change TM2.step unaryMulTM.m ⟨some 1, none, _⟩ = some ⟨some 4, none, _⟩
      simp only [unaryMulTM, TM2.step, TM2.stepAux, List.head?_nil, Option.isSome_none,
        Bool.cond_false, List.tail_nil, Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    have hlen : 0 * (2 * v.length + 3) + (v.length + 2) = (v.length + 1) + 1 := by omega
    rw [hlen, Function.iterate_succ_apply, List.replicate_zero, w2_flip_bind_some, hstep, mul_p4]
    simp only [Nat.zero_mul, List.replicate_zero, List.nil_append]
  | succ m ih =>
    have hstep1 : unaryMulTM.step
        (mkMulCfg (some 1) v (true :: List.replicate m true) [] acc3) =
        some (mkMulCfg (some 2) v (List.replicate m true) [] acc3) := by
      change TM2.step unaryMulTM.m ⟨some 1, none, _⟩ = some ⟨some 2, none, _⟩
      simp only [unaryMulTM, TM2.step, TM2.stepAux, List.head?_cons, Option.isSome_some,
        Bool.cond_true, List.tail_cons, Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    have h2 := mul_p2 v (List.replicate m true) [] acc3
    rw [List.append_nil] at h2
    have h3 := mul_p3 v.reverse [] (List.replicate m true) (List.replicate v.length true ++ acc3)
    rw [List.reverse_reverse, List.append_nil] at h3
    have hlen : (m + 1) * (2 * v.length + 3) + (v.length + 2) =
        (m * (2 * v.length + 3) + (v.length + 2)) +
          ((v.reverse.length + 1) + ((v.length + 1) + 1)) := by
      rw [List.length_reverse, Nat.succ_mul]; omega
    have h12 : (flip bind unaryMulTM.step)^[(v.length + 1) + 1]
        (some (mkMulCfg (some 1) v (true :: List.replicate m true) [] acc3)) =
        some (mkMulCfg (some 3) [] (List.replicate m true) v.reverse
          (List.replicate v.length true ++ acc3)) := by
      rw [Function.iterate_succ_apply, w2_flip_bind_some, hstep1, h2]
    have hmid : (flip bind unaryMulTM.step)^[(v.reverse.length + 1) + ((v.length + 1) + 1)]
        (some (mkMulCfg (some 1) v (true :: List.replicate m true) [] acc3)) =
        some (mkMulCfg (some 1) v (List.replicate m true) []
          (List.replicate v.length true ++ acc3)) := by
      rw [Function.iterate_add_apply, h12, h3]
    rw [hlen, Function.iterate_add_apply, List.replicate_succ, hmid, ih,
      ← List.append_assoc, ← List.replicate_add, Nat.succ_mul]

private theorem isPolyTime_unaryMul : IsPolyTime unaryMulFn := by
  refine ⟨{
    tm := unaryMulTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.C 2 * Polynomial.X ^ 2 + Polynomial.C 5 * Polynomial.X + Polynomial.C 3
    outputsFun := fun p => ?_
  }⟩
  let U : List Bool := p.1
  let V : List Bool := p.2
  change TM2OutputsInTime unaryMulTM (List.map (Equiv.refl Bool).invFun (delimit U ++ V))
    (some (List.map (Equiv.refl Bool).invFun (List.replicate (U.length * V.length) true)))
    ((Polynomial.C 2 * Polynomial.X ^ 2 + Polynomial.C 5 * Polynomial.X + Polynomial.C 3).eval
      (delimit U ++ V).length)
  simp only [Equiv.refl, List.map_id]
  have hinit : initList unaryMulTM (delimit U ++ V) =
      mkMulCfg (some 0) (delimit U ++ V) [] [] [] := by
    dsimp only [initList, mkMulCfg]
    congr 1
    funext i; fin_cases i <;> rfl
  have hhalt : mkMulCfg none [] [] [] (List.replicate (U.length * V.length) true) =
      haltList unaryMulTM (List.replicate (U.length * V.length) true) := by
    dsimp only [mkMulCfg, haltList]
    congr 1
    funext i; fin_cases i <;> rfl
  have hp0 := mul_p0 U V []
  rw [List.append_nil, ← hinit] at hp0
  have hloop := mul_loop U.length V []
  rw [List.append_nil, hhalt] at hloop
  let eAll := StateTransition.EvalsTo.trans unaryMulTM.step _ _ _
    ⟨U.length + 1, hp0⟩
    ⟨U.length * (2 * V.length + 3) + (V.length + 2), hloop⟩
  refine ⟨eAll, ?_⟩
  dsimp only [eAll, StateTransition.EvalsTo.trans]
  simp only [List.length_append, length_delimit, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]
  have hsq : U.length * V.length ≤
      (2 * U.length + 1 + V.length) ^ 2 := by
    rw [pow_two]
    exact Nat.mul_le_mul (by omega) (by omega)
  have hmul : U.length * (2 * V.length + 3) = 2 * (U.length * V.length) + 3 * U.length := by ring
  omega

private abbrev takeTM : FinTM2 where
  K := Fin 3
  k₀ := 0
  k₁ := 0
  Γ _ := Bool
  Λ := Fin 4
  main := 0
  σ := Option Bool
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m
    | 0 =>
      .pop 0 (fun _ o => o)
        (.branch (fun v => v.getD false)
          (.pop 0 (fun _ _ => none)
            (.push 1 (fun _ => true)
              (.load (fun _ => none) (.goto (fun _ => 0)))))
          (.load (fun _ => none) (.goto (fun _ => 1))))
    | 1 =>
      .pop 1 (fun _ o => o)
        (.branch (fun v => v.isSome)
          (.pop 0 (fun _ o => o)
            (.branch (fun v => v.isSome)
              (.push 2 (fun v => v.getD false)
                (.load (fun _ => none) (.goto (fun _ => 1))))
              (.load (fun _ => none) (.goto (fun _ => 1)))))
          (.load (fun _ => none) (.goto (fun _ => 2))))
    | 2 =>
      .pop 0 (fun _ o => o)
        (.branch (fun v => v.isSome)
          (.load (fun _ => none) (.goto (fun _ => 2)))
          (.load (fun _ => none) (.goto (fun _ => 3))))
    | 3 =>
      .pop 2 (fun _ o => o)
        (.branch (fun v => v.isSome)
          (.push 0 (fun v => v.getD false)
            (.load (fun _ => none) (.goto (fun _ => 3))))
          (.load (fun _ => none) .halt))

private abbrev mkTakeCfg (l : Option (Fin 4)) (s0 s1 s2 : List Bool) : takeTM.Cfg :=
  ⟨l, none, fun i => match i with | 0 => s0 | 1 => s1 | 2 => s2⟩

private lemma take_p0 (u r acc1 : List Bool) :
    (flip bind takeTM.step)^[u.length + 1]
      (some (mkTakeCfg (some 0) (delimit u ++ r) acc1 [])) =
      some (mkTakeCfg (some 1) r (List.replicate u.length true ++ acc1) []) := by
  induction u generalizing acc1 with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, w2_flip_bind_some]
    change TM2.step takeTM.m ⟨some 0, none, _⟩ = some ⟨some 1, none, _⟩
    simp only [takeTM, delimit, List.singleton_append, TM2.step, TM2.stepAux,
      List.head?_cons, Option.getD_some, Bool.cond_false, List.tail_cons,
      List.replicate_zero, List.nil_append, Option.some.injEq,
      TM2.Cfg.mk.injEq, true_and]
    funext i; fin_cases i <;> simp
  | cons b u ih =>
    have hstep : takeTM.step (mkTakeCfg (some 0) (delimit (b :: u) ++ r) acc1 []) =
        some (mkTakeCfg (some 0) (delimit u ++ r) (true :: acc1) []) := by
      change TM2.step takeTM.m ⟨some 0, none, _⟩ = some ⟨some 0, none, _⟩
      simp only [takeTM, delimit, List.cons_append, TM2.step, TM2.stepAux,
        List.head?_cons, Option.getD_some, Bool.cond_true, List.tail_cons,
        Function.update_self, Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply, w2_flip_bind_some, hstep, ih,
      List.replicate_add, List.replicate_one, List.append_assoc, List.singleton_append]

private lemma take_p1 (n : ℕ) (r acc2 : List Bool) :
    (flip bind takeTM.step)^[n + 1]
      (some (mkTakeCfg (some 1) r (List.replicate n true) acc2)) =
      some (mkTakeCfg (some 2) (r.drop n) [] ((r.take n).reverse ++ acc2)) := by
  induction n generalizing r acc2 with
  | zero =>
    rw [zero_add, Function.iterate_one, w2_flip_bind_some]
    change TM2.step takeTM.m ⟨some 1, none, _⟩ = some ⟨some 2, none, _⟩
    simp only [takeTM, TM2.step, TM2.stepAux, List.replicate_zero, List.head?_nil,
      Option.isSome_none, Bool.cond_false, List.tail_nil, List.drop_zero, List.take_zero,
      List.reverse_nil, List.nil_append, Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
    funext i; fin_cases i <;> simp
  | succ n ih =>
    cases r with
    | nil =>
      have hstep : takeTM.step
          (mkTakeCfg (some 1) [] (true :: List.replicate n true) acc2) =
          some (mkTakeCfg (some 1) [] (List.replicate n true) acc2) := by
        change TM2.step takeTM.m ⟨some 1, none, _⟩ = some ⟨some 1, none, _⟩
        simp only [takeTM, TM2.step, TM2.stepAux, Function.update_apply,
          show (0 : Fin 3) ≠ 1 by decide, ↓reduceIte,
          List.head?_cons, Option.isSome_some, Bool.cond_true, List.tail_cons,
          List.head?_nil, Option.isSome_none, Bool.cond_false, List.tail_nil,
          Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
        funext i; fin_cases i <;> simp
      rw [Function.iterate_succ_apply, List.replicate_succ, w2_flip_bind_some, hstep, ih]
      simp only [List.drop_nil, List.take_nil]
    | cons b r =>
      have hstep : takeTM.step
          (mkTakeCfg (some 1) (b :: r) (true :: List.replicate n true) acc2) =
          some (mkTakeCfg (some 1) r (List.replicate n true) (b :: acc2)) := by
        change TM2.step takeTM.m ⟨some 1, none, _⟩ = some ⟨some 1, none, _⟩
        simp only [takeTM, TM2.step, TM2.stepAux, Function.update_apply,
          show (0 : Fin 3) ≠ 1 by decide, ↓reduceIte,
          List.head?_cons, Option.isSome_some, Bool.cond_true, List.tail_cons,
          Option.getD_some, Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
        funext i; fin_cases i <;> simp
      rw [Function.iterate_succ_apply, List.replicate_succ, w2_flip_bind_some, hstep, ih,
        List.drop_succ_cons, List.take_succ_cons, List.reverse_cons, List.append_assoc,
        List.singleton_append]

private lemma take_p2 (s0 s2 : List Bool) :
    (flip bind takeTM.step)^[s0.length + 1]
      (some (mkTakeCfg (some 2) s0 [] s2)) =
      some (mkTakeCfg (some 3) [] [] s2) := by
  induction s0 with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, w2_flip_bind_some]
    change TM2.step takeTM.m ⟨some 2, none, _⟩ = some ⟨some 3, none, _⟩
    simp only [takeTM, TM2.step, TM2.stepAux, List.head?_nil, Option.isSome_none,
      Bool.cond_false, List.tail_nil, Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
    funext i; fin_cases i <;> simp
  | cons b s0 ih =>
    have hstep : takeTM.step (mkTakeCfg (some 2) (b :: s0) [] s2) =
        some (mkTakeCfg (some 2) s0 [] s2) := by
      change TM2.step takeTM.m ⟨some 2, none, _⟩ = some ⟨some 2, none, _⟩
      simp only [takeTM, TM2.step, TM2.stepAux, List.head?_cons, Option.isSome_some,
        Bool.cond_true, List.tail_cons, Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply, w2_flip_bind_some, hstep, ih]

private lemma take_p3 (s2 s0 : List Bool) :
    (flip bind takeTM.step)^[s2.length + 1]
      (some (mkTakeCfg (some 3) s0 [] s2)) =
      some (mkTakeCfg none (s2.reverse ++ s0) [] []) := by
  induction s2 generalizing s0 with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, w2_flip_bind_some]
    change TM2.step takeTM.m ⟨some 3, none, _⟩ = some ⟨none, none, _⟩
    simp only [takeTM, TM2.step, TM2.stepAux, List.head?_nil, Option.isSome_none,
      Bool.cond_false, List.tail_nil, List.reverse_nil, List.nil_append, Option.some.injEq,
      TM2.Cfg.mk.injEq, true_and]
    funext i; fin_cases i <;> simp
  | cons b s2 ih =>
    have hstep : takeTM.step (mkTakeCfg (some 3) s0 [] (b :: s2)) =
        some (mkTakeCfg (some 3) (b :: s0) [] s2) := by
      change TM2.step takeTM.m ⟨some 3, none, _⟩ = some ⟨some 3, none, _⟩
      simp only [takeTM, TM2.step, TM2.stepAux, List.head?_cons, Option.isSome_some,
        Bool.cond_true, List.tail_cons, Option.getD_some, Option.some.injEq, TM2.Cfg.mk.injEq,
        true_and]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply, w2_flip_bind_some, hstep, ih,
      List.reverse_cons, List.append_assoc, List.singleton_append]

private theorem isPolyTime_takeByLen : IsPolyTime takeByLen := by
  refine ⟨{
    tm := takeTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + Polynomial.C 3
    outputsFun := fun p => ?_
  }⟩
  let U : List Bool := p.1
  let R : List Bool := p.2
  change TM2OutputsInTime takeTM (List.map (Equiv.refl Bool).invFun (delimit U ++ R))
    (some (List.map (Equiv.refl Bool).invFun (R.take U.length)))
    ((Polynomial.X + Polynomial.C 3).eval (delimit U ++ R).length)
  simp only [Equiv.refl, List.map_id]
  have hinit : initList takeTM (delimit U ++ R) =
      mkTakeCfg (some 0) (delimit U ++ R) [] [] := by
    dsimp only [initList, mkTakeCfg]
    congr 1
    funext i; fin_cases i <;> rfl
  have hhalt : mkTakeCfg none (R.take U.length) [] [] =
      haltList takeTM (R.take U.length) := by
    dsimp only [mkTakeCfg, haltList]
    congr 1
    funext i; fin_cases i <;> rfl
  have hp0 := take_p0 U R []
  rw [List.append_nil, ← hinit] at hp0
  have hp1 := take_p1 U.length R []
  rw [List.append_nil] at hp1
  have hp2 := take_p2 (R.drop U.length) (R.take U.length).reverse
  have hp3 := take_p3 (R.take U.length).reverse []
  rw [List.reverse_reverse, List.append_nil, hhalt] at hp3
  let e01 := StateTransition.EvalsTo.trans takeTM.step _ _ _
    ⟨U.length + 1, hp0⟩ ⟨U.length + 1, hp1⟩
  let e23 := StateTransition.EvalsTo.trans takeTM.step _ _ _
    ⟨(R.drop U.length).length + 1, hp2⟩ ⟨(R.take U.length).reverse.length + 1, hp3⟩
  let eAll := StateTransition.EvalsTo.trans takeTM.step _ _ _ e01 e23
  refine ⟨eAll, ?_⟩
  dsimp only [eAll, e01, e23, StateTransition.EvalsTo.trans]
  have htd := congrArg List.length (List.take_append_drop U.length R)
  simp only [List.length_append] at htd
  simp only [List.length_reverse, List.length_append, length_delimit, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_C]
  omega

private def unaryPow : ℕ → List Bool → List Bool
  | 0, _ => [true]
  | e + 1, xs => unaryMulFn (toUnary xs, unaryPow e xs)

private lemma unaryPow_eq (e : ℕ) (xs : List Bool) :
    unaryPow e xs = List.replicate (xs.length ^ e) true := by
  induction e with
  | zero =>
    simp [unaryPow]
  | succ e ih =>
    simp only [unaryPow, unaryMulFn, toUnary, ih, List.length_replicate, ← Nat.pow_succ']

private theorem isPolyTime_unaryPow (e : ℕ) : IsPolyTime (unaryPow e) := by
  induction e with
  | zero =>
    exact isPolyTime_const [true]
  | succ e ih =>
    simpa only [unaryPow] using
      isPolyTime_comp (isPolyTime_pair isPolyTime_toUnary ih) isPolyTime_unaryMul

private def unaryPolySum (q : Polynomial ℕ) : ℕ → List Bool → List Bool
  | 0, _ => []
  | m + 1, xs =>
    unaryPolySum q m xs ++ unaryMulFn (List.replicate (q.coeff m) true, unaryPow m xs)

private lemma unaryPolySum_eq (q : Polynomial ℕ) (m : ℕ) (xs : List Bool) :
    unaryPolySum q m xs =
      List.replicate (∑ i ∈ Finset.range m, q.coeff i * xs.length ^ i) true := by
  induction m with
  | zero =>
    simp [unaryPolySum]
  | succ m ih =>
    simp only [unaryPolySum, ih, unaryMulFn, unaryPow_eq, List.length_replicate,
      Finset.sum_range_succ, List.replicate_add]

private theorem isPolyTime_unaryPolySum (q : Polynomial ℕ) (m : ℕ) :
    IsPolyTime (unaryPolySum q m) := by
  induction m with
  | zero =>
    exact isPolyTime_const []
  | succ m ih =>
    exact isPolyTime_append2 ih
      (isPolyTime_comp (isPolyTime_pair (isPolyTime_const (List.replicate (q.coeff m) true))
        (isPolyTime_unaryPow m)) isPolyTime_unaryMul)

private def unaryPoly (q : Polynomial ℕ) (xs : List Bool) : List Bool :=
  unaryPolySum q (q.natDegree + 1) xs

private lemma unaryPoly_eq (q : Polynomial ℕ) (xs : List Bool) :
    unaryPoly q xs = List.replicate (q.eval xs.length) true := by
  rw [unaryPoly, unaryPolySum_eq, Polynomial.eval_eq_sum_range]

private theorem isPolyTime_unaryPoly (q : Polynomial ℕ) : IsPolyTime (unaryPoly q) :=
  isPolyTime_unaryPolySum q (q.natDegree + 1)

private def coreOut (s : List Bool) : List Bool :=
  readFrame (stripTwos s)

private def restOut (s : List Bool) : List Bool :=
  dropFrame (stripTwos s)

private def seedOut (q : Polynomial ℕ) (s : List Bool) : List Bool :=
  coreOut s ++ takeByLen (unaryPoly q (coreOut s), restOut s)

private theorem isPolyTime_coreOut : IsPolyTime coreOut := by
  unfold coreOut
  exact isPolyTime_comp isPolyTime_stripTwos isPolyTime_readFrame

private theorem isPolyTime_restOut : IsPolyTime restOut := by
  unfold restOut
  exact isPolyTime_comp isPolyTime_stripTwos isPolyTime_dropFrame

private theorem isPolyTime_seedOut (q : Polynomial ℕ) : IsPolyTime (seedOut q) :=
  isPolyTime_append2 isPolyTime_coreOut
    (isPolyTime_comp
      (isPolyTime_pair (isPolyTime_comp isPolyTime_coreOut (isPolyTime_unaryPoly q))
        isPolyTime_restOut)
      isPolyTime_takeByLen)

end H2Aux

theorem OMA.solution : OMA.R_wpc_factoring_in_p_R2_H1_R1.H2 := by
  intro q
  refine ⟨H2Aux.twosOut, H2Aux.coreOut, H2Aux.seedOut q,
    H2Aux.isPolyTime_twosOut, H2Aux.isPolyTime_coreOut, H2Aux.isPolyTime_seedOut q, ?_⟩
  intro k bs r
  dsimp only
  have htwos : H2Aux.twosOut
      ((List.replicate k [true, false]).flatten ++
        (true :: true :: (bs.flatMap (fun b : Bool => [true, b]) ++ [false, false])) ++ r) =
      (List.replicate k [true, false, true, true, false, false]).flatten :=
    H2Aux.twosOut_inp k bs r
  have hstrip : H2Aux.stripTwos
      ((List.replicate k [true, false]).flatten ++
        (true :: true :: (bs.flatMap (fun b : Bool => [true, b]) ++ [false, false])) ++ r) =
      (true :: true :: (bs.flatMap (fun b : Bool => [true, b]) ++ [false, false])) ++ r :=
    H2Aux.stripTwos_inp k bs r
  have hcore : H2Aux.coreOut
      ((List.replicate k [true, false]).flatten ++
        (true :: true :: (bs.flatMap (fun b : Bool => [true, b]) ++ [false, false])) ++ r) =
      true :: true :: (bs.flatMap (fun b : Bool => [true, b]) ++ [false, false]) := by
    rw [H2Aux.coreOut, hstrip, H2Aux.readFrame_frame_append]
  have hrest : H2Aux.restOut
      ((List.replicate k [true, false]).flatten ++
        (true :: true :: (bs.flatMap (fun b : Bool => [true, b]) ++ [false, false])) ++ r) =
      r := by
    rw [H2Aux.restOut, hstrip, H2Aux.dropFrame_frame_append]
  refine ⟨htwos, hcore, ?_⟩
  rw [H2Aux.seedOut, hcore, hrest, H2Aux.unaryPoly_eq, H2Aux.takeByLen, List.length_replicate]
