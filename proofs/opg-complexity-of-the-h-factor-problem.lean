import OMAStatements.S_opg_complexity_of_the_h_factor_problem

/-
本文件的通用多项式时间组合子、编码引理与机器组合证明改编自
Left to Solve 的 proofs/mo-38547.lean 及
proofs/opg-complexity-of-square-root-sum.R1.H2.lean (@RSMT98)。
Copyright 2026 Guillaume Baud and the Left to Solve contributors.
Licensed under the Apache License, Version 2.0.
以下选取与本规约有关的代码并调整了命名空间。
-/
namespace LocalBitstring

open Computability Turing

class BitstringEncoding (α : Type*) extends Computability.Encoding α Bool

namespace BitstringEncoding

variable {α β : Type*}

def bitEncode [BitstringEncoding α] (a : α) : List Bool := toEncoding.encode a

def bitDecode [BitstringEncoding α] (l : List Bool) : Option α := toEncoding.decode l

@[simp]
theorem bitDecode_bitEncode [BitstringEncoding α] (a : α) : bitDecode (bitEncode a) = some a :=
  toEncoding.decode_encode a

theorem bitEncode_injective [BitstringEncoding α] :
    Function.Injective (bitEncode : α → List Bool) :=
  (toEncoding (α := α)).encode_injective

instance : BitstringEncoding ℕ where
  encode := Computability.encodeNat
  decode l := some (Computability.decodeNat l)
  decode_encode n := congrArg some (Computability.decode_encodeNat n)

instance : BitstringEncoding Bool where
  encode b := [b]
  decode l := match l with
    | [b] => some b
    | _ => none
  decode_encode _ := rfl

def delimit : List Bool → List Bool
  | [] => [false]
  | b :: l => true :: b :: delimit l

def undelimit : List Bool → Option (List Bool × List Bool)
  | false :: rest => some ([], rest)
  | true :: b :: input => (undelimit input).map fun p => (b :: p.1, p.2)
  | _ => none

@[simp]
theorem undelimit_delimit (l rest : List Bool) :
    undelimit (delimit l ++ rest) = some (l, rest) := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [delimit, undelimit, ih]

@[simp]
theorem length_delimit (l : List Bool) : (delimit l).length = 2 * l.length + 1 := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [delimit, ih]; omega

def undelimitBlocksAux : ℕ → List Bool → Option (List (List Bool))
  | _, [] => some []
  | 0, _ :: _ => none
  | fuel + 1, input =>
    (undelimit input).bind fun p => (undelimitBlocksAux fuel p.2).map (p.1 :: ·)

def undelimitBlocks (input : List Bool) : Option (List (List Bool)) :=
  undelimitBlocksAux input.length input

theorem length_le_length_flatten_delimit (l : List (List Bool)) :
    l.length ≤ ((l.map delimit).flatten).length := by
  induction l with
  | nil => simp
  | cons b t ih =>
    simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons,
      length_delimit]
    omega

private theorem undelimitBlocksAux_flatten_delimit (l : List (List Bool)) (fuel : ℕ)
    (hfuel : l.length ≤ fuel) : undelimitBlocksAux fuel ((l.map delimit).flatten) = some l := by
  induction l generalizing fuel with
  | nil => cases fuel <;> rfl
  | cons b t ih =>
    rw [List.length_cons] at hfuel
    cases fuel <;> cases b <;> grind [delimit, undelimitBlocksAux, undelimit_delimit]

theorem undelimitBlocks_flatten_delimit (l : List (List Bool)) :
    undelimitBlocks ((l.map delimit).flatten) = some l :=
  undelimitBlocksAux_flatten_delimit l _ (length_le_length_flatten_delimit l)

@[simp]
theorem mapM_bitDecode_map_bitEncode [BitstringEncoding α] (l : List α) :
    (l.map bitEncode).mapM bitDecode = some l := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [ih]

instance [BitstringEncoding α] [BitstringEncoding β] : BitstringEncoding (α × β) where
  encode p := delimit (bitEncode p.1) ++ bitEncode p.2
  decode input :=
    match undelimit input with
    | none => none
    | some (block, rest) =>
      match bitDecode block, bitDecode rest with
      | some a, some b => some (a, b)
      | _, _ => none
  decode_encode p := by simp

instance [BitstringEncoding α] : BitstringEncoding (List α) where
  encode l := ((l.map bitEncode).map delimit).flatten
  decode input := (undelimitBlocks input).bind (·.mapM bitDecode)
  decode_encode l := by
    rw [undelimitBlocks_flatten_delimit (l.map bitEncode)]
    exact mapM_bitDecode_map_bitEncode l

end BitstringEncoding

namespace ComplexityTheory

def IsPolyTimeWithEncoding {α β Γα Γβ : Type} (ea : Encoding α Γα) (eb : Encoding β Γβ)
    (f : α → β) : Prop :=
  Nonempty (TM2ComputableInPolyTime ea.encode eb.encode f)

def IsPolyTime {α β : Type} [BitstringEncoding α] [BitstringEncoding β] (f : α → β) : Prop :=
  IsPolyTimeWithEncoding (BitstringEncoding.toEncoding (α := α)) (BitstringEncoding.toEncoding (α := β)) f

theorem isPolyTime_id {α : Type} [BitstringEncoding α] : IsPolyTime (id : α → α) :=
  ⟨Turing.idComputableInPolyTime BitstringEncoding.bitEncode⟩

end ComplexityTheory

end LocalBitstring

namespace PolyTimeLib

open LocalBitstring LocalBitstring.BitstringEncoding LocalBitstring.ComplexityTheory
open Computability Turing StateTransition BigOperators

local instance instKFin (M : FinTM2) : Fintype M.K := M.kFin
local instance instΛFin (M : FinTM2) : Fintype M.Λ := M.ΛFin
local instance instσFin (M : FinTM2) : Fintype M.σ := M.σFin
local instance instΓk₀Fin (M : FinTM2) : Fintype (M.Γ M.k₀) := M.Γk₀Fin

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

theorem isPolyTime_comp {α β γ : Type}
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
    let e0 : EvalsTo C.cTM.step (initList C.cTM (L.map Mf.inputAlphabet.invFun)) (some c1) :=
      ⟨hMf_out.steps, by rw [hinit_eq]; exact hp0⟩
    let e1 : EvalsTo C.cTM.step c1
        (some (C.mkCfg (some (Sum.inr (Sum.inr C.tmG.main))) C.initVar S₂)) :=
      EvalsTo.trans C.cTM.step _ _ _
        ⟨Y.length + 1, by rw [hc1_eq]; exact hp1⟩
        ⟨Y.reverse.length + 1, hp2⟩
    let e2 : EvalsTo C.cTM.step (C.mkCfg (some (Sum.inr (Sum.inr C.tmG.main))) C.initVar S₂)
        (some (haltList C.cTM (Z.map Mg.outputAlphabet.invFun))) :=
      ⟨hMg_out.steps, by rw [hcfg3_eq, ← hhalt_eq]; exact hp3⟩
    let eAll := EvalsTo.trans C.cTM.step _ _ _ e0 (EvalsTo.trans C.cTM.step _ _ _ e1 e2)
    refine ⟨⟨eAll, ?_⟩⟩
    dsimp only [eAll, e0, e1, e2, EvalsTo.trans]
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

theorem isPolyTime_pairId {α β : Type}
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
    let e0 : EvalsTo D.pTM.step c0 (some (D.mkCfg (some (Sum.inl 1)) D.initVar S₁)) :=
      ⟨L.length + 1, by rw [hc0_eq]; exact hp0⟩
    let e1 : EvalsTo D.pTM.step (D.mkCfg (some (Sum.inl 1)) D.initVar S₁) (some c3) :=
      EvalsTo.trans D.pTM.step _ _ _
        ⟨L.reverse.length + 1, hp1⟩
        ⟨hMf_out.steps, by rw [hcfg2_eq]; exact hp2⟩
    let e2 : EvalsTo D.pTM.step c3 (some (D.mkCfg (some (Sum.inl 4)) D.initVar S₅)) :=
      EvalsTo.trans D.pTM.step _ _ _
        ⟨Y.length + 1, by rw [hc3_eq]; exact hp3⟩
        ⟨Y.reverse.length + 1, hp4⟩
    let e3 : EvalsTo D.pTM.step (D.mkCfg (some (Sum.inl 4)) D.initVar S₅)
        (some (haltList D.pTM (delimit L ++ Y))) :=
      ⟨L.reverse.length + 1, by rw [← hhalt_eq]; exact hp5⟩
    let eAll := EvalsTo.trans D.pTM.step _ _ _ e0
      (EvalsTo.trans D.pTM.step _ _ _ e1 (EvalsTo.trans D.pTM.step _ _ _ e2 e3))
    refine ⟨⟨eAll, ?_⟩⟩
    dsimp only [eAll, e0, e1, e2, e3, EvalsTo.trans]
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
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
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
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih,
      List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma fst_phase1 (rest s1 : List Bool) :
    (flip bind fstTM.step)^[rest.length + 1] (some (mkFstCfg (some 1) none rest s1)) =
      some (mkFstCfg (some 2) none [] s1) := by
  induction rest with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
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
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih]

private lemma fst_phase2 (zs acc : List Bool) :
    (flip bind fstTM.step)^[zs.length + 1] (some (mkFstCfg (some 2) none acc zs)) =
      some (mkFstCfg none none (zs.reverse ++ acc) []) := by
  induction zs generalizing acc with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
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
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih,
      List.reverse_cons, List.append_assoc, List.singleton_append]

theorem isPolyTime_fst {α β : Type} [BitstringEncoding α] [BitstringEncoding β] :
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
  let e0 : EvalsTo fstTM.step (initList fstTM (delimit X ++ U))
      (some (mkFstCfg (some 1) none U X.reverse)) := ⟨X.length + 1, by rw [hinit]; exact hp0⟩
  let e1 : EvalsTo fstTM.step (mkFstCfg (some 1) none U X.reverse)
      (some (mkFstCfg (some 2) none [] X.reverse)) := ⟨U.length + 1, hp1⟩
  let e2 : EvalsTo fstTM.step (mkFstCfg (some 2) none [] X.reverse)
      (some (haltList fstTM X)) := ⟨X.reverse.length + 1, hp2⟩
  let eAll := EvalsTo.trans fstTM.step _ _ _ e0 (EvalsTo.trans fstTM.step _ _ _ e1 e2)
  refine ⟨eAll, ?_⟩
  dsimp only [eAll, e0, e1, e2, EvalsTo.trans]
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
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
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
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih]

theorem isPolyTime_dropFirst {α β γ : Type}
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

theorem isPolyTime_pair {α β γ : Type}
    [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]
    {a : α → β} {b : α → γ}
    (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime (fun x => (a x, b x)) := by
  have hp1 : IsPolyTime (fun x => (x, a x)) := isPolyTime_pairId ha
  have hbfst : IsPolyTime (fun p : α × β => b p.1) := isPolyTime_comp isPolyTime_fst hb
  have hp2 : IsPolyTime (fun p : α × β => (p, b p.1)) := isPolyTime_pairId hbfst
  have hp12 : IsPolyTime (fun x => ((x, a x), b x)) := isPolyTime_comp hp1 hp2
  exact isPolyTime_comp hp12 isPolyTime_dropFirst

private def delimit2RevAux : List Bool → List Bool → List Bool
  | [], acc => acc
  | b :: rest, acc => delimit2RevAux rest (true :: true :: true :: b :: acc)

private lemma delimit2RevAux_append (xs ys acc : List Bool) :
    delimit2RevAux (xs ++ ys) acc = delimit2RevAux ys (delimit2RevAux xs acc) := by
  induction xs generalizing acc with
  | nil => rfl
  | cons b xs ih => exact ih (true :: true :: true :: b :: acc)

private lemma delimit2RevAux_reverse (A B G : List Bool) :
    delimit2RevAux A.reverse (true :: false :: (delimit B ++ G)) =
      delimit (delimit A ++ B) ++ G := by
  induction A with
  | nil => rfl
  | cons b l ih =>
    simp only [List.reverse_cons, delimit2RevAux_append, ih, delimit2RevAux, delimit,
      List.cons_append]

lemma bitEncode_pair {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    (a : α) (b : β) :
    bitEncode (a, b) = delimit (bitEncode a) ++ bitEncode b := rfl

lemma bitEncode_bool (b : Bool) : bitEncode b = [b] := rfl

lemma bitEncode_nil {α : Type} [BitstringEncoding α] :
    bitEncode ([] : List α) = [] := rfl

lemma bitEncode_cons {α : Type} [BitstringEncoding α] (a : α) (l : List α) :
    bitEncode (a :: l) = delimit (bitEncode a) ++ bitEncode l := rfl

lemma bitEncode_singleton {α : Type} [BitstringEncoding α] (a : α) :
    bitEncode [a] = delimit (bitEncode a) := by
  simp [bitEncode_cons, bitEncode_nil]

lemma bitEncode_append {α : Type} [BitstringEncoding α] (xs ys : List α) :
    bitEncode (xs ++ ys) = bitEncode xs ++ bitEncode ys := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [List.cons_append, bitEncode_cons, ih, List.append_assoc]

lemma list_length_le_bitEncode_length {α : Type} [BitstringEncoding α] (xs : List α) :
    xs.length ≤ (bitEncode xs).length := by
  induction xs with
  | nil => simp [bitEncode_nil]
  | cons a xs ih =>
    rw [bitEncode_cons, List.length_append, length_delimit, List.length_cons]
    omega

lemma elem_bitEncode_le_list_bitEncode {α : Type} [BitstringEncoding α]
    {a : α} {xs : List α} (ha : a ∈ xs) :
    (bitEncode a).length ≤ (bitEncode xs).length := by
  induction xs with
  | nil => cases ha
  | cons x xs ih =>
    rw [bitEncode_cons, List.length_append, length_delimit]
    rcases List.mem_cons.mp ha with rfl | hmem
    · omega
    · have h1 := ih hmem; omega

private def evalsInTime_mono {σ : Type*} {f : σ → Option σ} {a : σ} {b : Option σ}
    {m₁ m₂ : ℕ} (h : EvalsToInTime f a b m₁) (hle : m₁ ≤ m₂) : EvalsToInTime f a b m₂ :=
  ⟨h.toEvalsTo, le_trans h.steps_le_m hle⟩

private abbrev sndTM : FinTM2 where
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
      (.branch (fun v => v.getD false)
        (.pop () (fun _ _ => none) (.goto (fun _ => ())))
        (.load (fun _ => none) .halt))

private abbrev mkSndCfg (l : Option Unit) (s : List Bool) : sndTM.Cfg :=
  ⟨l, none, fun _ => s⟩

private lemma snd_eval (xs u : List Bool) :
    (flip bind sndTM.step)^[xs.length + 1] (some (mkSndCfg (some ()) (delimit xs ++ u))) =
      some (mkSndCfg none u) := by
  induction xs with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    change TM2.step sndTM.m ⟨some (), none, _⟩ = some ⟨none, none, _⟩
    simp only [sndTM, delimit, List.singleton_append, TM2.step, TM2.stepAux, Function.update_self,
      List.head?_cons, List.tail_cons, Option.getD_some, Bool.cond_false, Option.some.injEq,
      TM2.Cfg.mk.injEq, true_and]
    funext u'; cases u'; rfl
  | cons b xs ih =>
    have hstep : sndTM.step (mkSndCfg (some ()) (delimit (b :: xs) ++ u)) =
        some (mkSndCfg (some ()) (delimit xs ++ u)) := by
      change TM2.step sndTM.m ⟨some (), none, _⟩ = some ⟨some (), none, _⟩
      simp only [sndTM, delimit, List.cons_append, TM2.step, TM2.stepAux, Function.update_self,
        List.head?_cons, List.tail_cons, Option.getD_some, Bool.cond_true, Option.some.injEq,
        TM2.Cfg.mk.injEq, true_and]
      funext u'; cases u'; rfl
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih]

theorem isPolyTime_snd {α β : Type} [BitstringEncoding α] [BitstringEncoding β] :
    IsPolyTime (Prod.snd : α × β → β) := by
  refine ⟨{
    tm := sndTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + Polynomial.C 1
    outputsFun := fun p => ?_
  }⟩
  let X : List Bool := bitEncode p.1
  let U : List Bool := bitEncode p.2
  change TM2OutputsInTime sndTM (List.map (Equiv.refl Bool).invFun (delimit X ++ U))
    (some (List.map (Equiv.refl Bool).invFun U))
    ((Polynomial.X + Polynomial.C 1).eval (delimit X ++ U).length)
  simp only [Equiv.refl, List.map_id]
  have hinit : initList sndTM (delimit X ++ U) = mkSndCfg (some ()) (delimit X ++ U) := rfl
  have hhalt : mkSndCfg none U = haltList sndTM U := rfl
  refine ⟨⟨X.length + 1, by rw [hinit, Option.map_some, ← hhalt]; exact snd_eval X U⟩, ?_⟩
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
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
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
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih]

theorem isPolyTime_const {α β : Type} [BitstringEncoding α] [BitstringEncoding β] (c : β) :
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
    rw [Function.iterate_one, flip_bind_some]
    change some (TM2.stepAux (pushFoldrStmt W.reverse) none (fun _ => [])) = _
    rw [stepAux_pushFoldr, List.reverse_reverse, List.append_nil]
    exact congrArg some hhalt
  let eAll := EvalsTo.trans (constTM W).step _ _ _ ⟨L.length + 1, hp0⟩ ⟨1, hp1⟩
  refine ⟨eAll, ?_⟩
  dsimp only [eAll, EvalsTo.trans]
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
  omega

private abbrev selectTM : FinTM2 where
  K := Fin 2
  k₀ := 0
  k₁ := 0
  Γ _ := Bool
  Λ := Fin 5
  main := 0
  σ := Option Bool
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m
    | 0 =>
      .pop 0 (fun _ _ => none)
        (.pop 0 (fun _ o => o)
          (.pop 0 (fun v _ => v)
            (.branch (fun v => v.getD false)
              (.load (fun _ => none) (.goto (fun _ => 1)))
              (.load (fun _ => none) (.goto (fun _ => 4))))))
    | 1 =>
      .pop 0 (fun _ o => o)
        (.branch (fun v => v.getD false)
          (.pop 0 (fun _ o => o)
            (.push 1 (fun v => v.getD false)
              (.load (fun _ => none) (.goto (fun _ => 1)))))
          (.load (fun _ => none) (.goto (fun _ => 2))))
    | 2 =>
      .pop 0 (fun _ o => o)
        (.branch (fun v => v.isSome)
          (.load (fun _ => none) (.goto (fun _ => 2)))
          (.goto (fun _ => 3)))
    | 3 =>
      .pop 1 (fun _ o => o)
        (.branch (fun v => v.isSome)
          (.push 0 (fun v => v.getD false)
            (.load (fun _ => none) (.goto (fun _ => 3))))
          .halt)
    | 4 =>
      .pop 0 (fun _ o => o)
        (.branch (fun v => v.getD false)
          (.pop 0 (fun _ _ => none) (.goto (fun _ => 4)))
          (.load (fun _ => none) .halt))

private abbrev mkSelCfg (l : Option (Fin 5)) (s0 s1 : List Bool) : selectTM.Cfg :=
  ⟨l, none, fun i => if i = 0 then s0 else s1⟩

private lemma sel_p1 (xs rest acc : List Bool) :
    (flip bind selectTM.step)^[xs.length + 1]
      (some (mkSelCfg (some 1) (delimit xs ++ rest) acc)) =
      some (mkSelCfg (some 2) rest (xs.reverse ++ acc)) := by
  induction xs generalizing acc with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    change TM2.step selectTM.m ⟨some 1, none, _⟩ = some ⟨some 2, none, _⟩
    simp only [selectTM, delimit, List.singleton_append, TM2.step, TM2.stepAux, ↓reduceIte,
      List.head?_cons, Option.getD_some, Bool.cond_false, List.tail_cons, Option.some.injEq,
      TM2.Cfg.mk.injEq, true_and]
    funext i; fin_cases i <;> simp
  | cons b xs ih =>
    have hstep : selectTM.step (mkSelCfg (some 1) (delimit (b :: xs) ++ rest) acc) =
        some (mkSelCfg (some 1) (delimit xs ++ rest) (b :: acc)) := by
      change TM2.step selectTM.m ⟨some 1, none, _⟩ = some ⟨some 1, none, _⟩
      simp only [selectTM, delimit, List.cons_append, TM2.step, TM2.stepAux, ↓reduceIte,
        List.head?_cons, Option.getD_some, Bool.cond_true, List.tail_cons, Function.update_self,
        Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih,
      List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma sel_p2 (rest s1 : List Bool) :
    (flip bind selectTM.step)^[rest.length + 1] (some (mkSelCfg (some 2) rest s1)) =
      some (mkSelCfg (some 3) [] s1) := by
  induction rest with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    change TM2.step selectTM.m ⟨some 2, none, _⟩ = some ⟨some 3, none, _⟩
    simp only [selectTM, TM2.step, TM2.stepAux, ↓reduceIte, List.head?_nil, Option.isSome_none,
      Bool.cond_false, List.tail_nil, Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
    funext i; fin_cases i <;> simp
  | cons b rest ih =>
    have hstep : selectTM.step (mkSelCfg (some 2) (b :: rest) s1) =
        some (mkSelCfg (some 2) rest s1) := by
      change TM2.step selectTM.m ⟨some 2, none, _⟩ = some ⟨some 2, none, _⟩
      simp only [selectTM, TM2.step, TM2.stepAux, ↓reduceIte, List.head?_cons, Option.isSome_some,
        Bool.cond_true, List.tail_cons, Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih]

private lemma sel_p3 (zs acc : List Bool) :
    (flip bind selectTM.step)^[zs.length + 1] (some (mkSelCfg (some 3) acc zs)) =
      some (mkSelCfg none (zs.reverse ++ acc) []) := by
  induction zs generalizing acc with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    change TM2.step selectTM.m ⟨some 3, none, _⟩ = some ⟨none, none, _⟩
    simp only [selectTM, TM2.step, TM2.stepAux, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte,
      List.head?_nil, Option.isSome_none, Bool.cond_false, List.tail_nil, List.reverse_nil,
      List.nil_append, Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
    funext i; fin_cases i <;> simp
  | cons b zs ih =>
    have hstep : selectTM.step (mkSelCfg (some 3) acc (b :: zs)) =
        some (mkSelCfg (some 3) (b :: acc) zs) := by
      change TM2.step selectTM.m ⟨some 3, none, _⟩ = some ⟨some 3, none, _⟩
      simp only [selectTM, TM2.step, TM2.stepAux, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte,
        List.head?_cons, Option.isSome_some, Bool.cond_true, List.tail_cons, Option.getD_some,
        Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih,
      List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma sel_p4 (xs u : List Bool) :
    (flip bind selectTM.step)^[xs.length + 1] (some (mkSelCfg (some 4) (delimit xs ++ u) [])) =
      some (mkSelCfg none u []) := by
  induction xs with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    change TM2.step selectTM.m ⟨some 4, none, _⟩ = some ⟨none, none, _⟩
    simp only [selectTM, delimit, List.singleton_append, TM2.step, TM2.stepAux, ↓reduceIte,
      List.head?_cons, List.tail_cons, Option.getD_some, Bool.cond_false, Option.some.injEq,
      TM2.Cfg.mk.injEq, true_and]
    funext i; fin_cases i <;> simp
  | cons b xs ih =>
    have hstep : selectTM.step (mkSelCfg (some 4) (delimit (b :: xs) ++ u) []) =
        some (mkSelCfg (some 4) (delimit xs ++ u) []) := by
      change TM2.step selectTM.m ⟨some 4, none, _⟩ = some ⟨some 4, none, _⟩
      simp only [selectTM, delimit, List.cons_append, TM2.step, TM2.stepAux, Function.update_self,
        ↓reduceIte, List.head?_cons, List.tail_cons, Option.getD_some, Bool.cond_true,
        Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih]

theorem isPolyTime_select {β : Type} [BitstringEncoding β] :
    IsPolyTime (fun p : Bool × (β × β) => if p.1 then p.2.1 else p.2.2) := by
  refine ⟨{
    tm := selectTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + Polynomial.C 4
    outputsFun := fun p => ?_
  }⟩
  rcases p with ⟨b, u, v⟩
  let U : List Bool := bitEncode u
  let V : List Bool := bitEncode v
  let inp : List Bool := true :: b :: false :: (delimit U ++ V)
  change TM2OutputsInTime selectTM (List.map (Equiv.refl Bool).invFun inp)
    (some (List.map (Equiv.refl Bool).invFun (bitEncode (if b then u else v))))
    ((Polynomial.X + Polynomial.C 4).eval inp.length)
  simp only [Equiv.refl, List.map_id]
  have hinit : initList selectTM inp = mkSelCfg (some 0) inp [] := rfl
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hhalt : mkSelCfg none V [] = haltList selectTM V := rfl
    have hp0 : (flip bind selectTM.step)^[1] (some (mkSelCfg (some 0) inp [])) =
        some (mkSelCfg (some 4) (delimit U ++ V) []) := by
      rw [Function.iterate_one, flip_bind_some]
      change TM2.step selectTM.m ⟨some 0, none, _⟩ = some ⟨some 4, none, _⟩
      simp only [selectTM, inp, TM2.step, TM2.stepAux, Function.update_self, ↓reduceIte,
        List.head?_cons, List.tail_cons, Option.getD_some, Bool.cond_false, Option.some.injEq,
        TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    rw [← hinit] at hp0
    have hp4 := sel_p4 U V
    rw [hhalt] at hp4
    let eAll := EvalsTo.trans selectTM.step _ _ _ ⟨1, hp0⟩ ⟨U.length + 1, hp4⟩
    refine ⟨eAll, ?_⟩
    dsimp only [eAll, EvalsTo.trans]
    simp only [inp, List.length_cons, List.length_append, length_delimit, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_C]
    omega
  · simp only [↓reduceIte]
    have hhalt : mkSelCfg none U [] = haltList selectTM U := rfl
    have hp0 : (flip bind selectTM.step)^[1] (some (mkSelCfg (some 0) inp [])) =
        some (mkSelCfg (some 1) (delimit U ++ V) []) := by
      rw [Function.iterate_one, flip_bind_some]
      change TM2.step selectTM.m ⟨some 0, none, _⟩ = some ⟨some 1, none, _⟩
      simp only [selectTM, inp, TM2.step, TM2.stepAux, Function.update_self, ↓reduceIte,
        List.head?_cons, List.tail_cons, Option.getD_some, Bool.cond_true, Option.some.injEq,
        TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    rw [← hinit] at hp0
    have hp1 := sel_p1 U V []
    rw [List.append_nil] at hp1
    have hp2 := sel_p2 V U.reverse
    have hp3 := sel_p3 U.reverse []
    rw [List.reverse_reverse, List.append_nil, hhalt] at hp3
    let e01 := EvalsTo.trans selectTM.step _ _ _ ⟨1, hp0⟩ ⟨U.length + 1, hp1⟩
    let e23 := EvalsTo.trans selectTM.step _ _ _ ⟨V.length + 1, hp2⟩ ⟨U.reverse.length + 1, hp3⟩
    let eAll := EvalsTo.trans selectTM.step _ _ _ e01 e23
    refine ⟨eAll, ?_⟩
    dsimp only [eAll, e01, e23, EvalsTo.trans]
    simp only [inp, List.length_reverse, List.length_cons, List.length_append, length_delimit,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    omega

theorem isPolyTime_ite {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {c : α → Bool} {t e : α → β}
    (hc : IsPolyTime c) (ht : IsPolyTime t) (he : IsPolyTime e) :
    IsPolyTime (fun x => if c x then t x else e x) :=
  isPolyTime_comp (isPolyTime_pair hc (isPolyTime_pair ht he)) isPolyTime_select

private abbrev singletonTM : FinTM2 where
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
        (.branch (fun v => v.isSome)
          (.push 1 (fun v => v.getD false)
            (.load (fun _ => none) (.goto (fun _ => 0))))
          (.push 0 (fun _ => false) (.goto (fun _ => 1))))
    | 1 =>
      .pop 1 (fun _ o => o)
        (.branch (fun v => v.isSome)
          (.push 0 (fun v => v.getD false)
            (.push 0 (fun _ => true)
              (.load (fun _ => none) (.goto (fun _ => 1)))))
          .halt)

private abbrev mkSingCfg (l : Option (Fin 2)) (s0 s1 : List Bool) : singletonTM.Cfg :=
  ⟨l, none, fun i => if i = 0 then s0 else s1⟩

private lemma sing_p0 (xs acc : List Bool) :
    (flip bind singletonTM.step)^[xs.length + 1] (some (mkSingCfg (some 0) xs acc)) =
      some (mkSingCfg (some 1) [false] (xs.reverse ++ acc)) := by
  induction xs generalizing acc with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    change TM2.step singletonTM.m ⟨some 0, none, _⟩ = some ⟨some 1, none, _⟩
    simp only [singletonTM, TM2.step, TM2.stepAux, ↓reduceIte, List.head?_nil, Option.isSome_none,
      Bool.cond_false, List.tail_nil, List.reverse_nil, List.nil_append, Option.some.injEq,
      TM2.Cfg.mk.injEq, true_and]
    funext i; fin_cases i <;> simp
  | cons b xs ih =>
    have hstep : singletonTM.step (mkSingCfg (some 0) (b :: xs) acc) =
        some (mkSingCfg (some 0) xs (b :: acc)) := by
      change TM2.step singletonTM.m ⟨some 0, none, _⟩ = some ⟨some 0, none, _⟩
      simp only [singletonTM, TM2.step, TM2.stepAux, ↓reduceIte, List.head?_cons,
        Option.isSome_some, Bool.cond_true, List.tail_cons, Option.getD_some, Option.some.injEq,
        TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih,
      List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma sing_p1 (rs acc : List Bool) :
    (flip bind singletonTM.step)^[rs.length + 1] (some (mkSingCfg (some 1) acc rs)) =
      some (mkSingCfg none (delimitRevAux rs acc) []) := by
  induction rs generalizing acc with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    change TM2.step singletonTM.m ⟨some 1, none, _⟩ = some ⟨none, none, _⟩
    simp only [singletonTM, TM2.step, TM2.stepAux, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte,
      List.head?_nil, Option.isSome_none, Bool.cond_false, List.tail_nil, delimitRevAux,
      Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
    funext i; fin_cases i <;> simp
  | cons b rs ih =>
    have hstep : singletonTM.step (mkSingCfg (some 1) acc (b :: rs)) =
        some (mkSingCfg (some 1) (true :: b :: acc) rs) := by
      change TM2.step singletonTM.m ⟨some 1, none, _⟩ = some ⟨some 1, none, _⟩
      simp only [singletonTM, TM2.step, TM2.stepAux, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte,
        List.head?_cons, Option.isSome_some, Bool.cond_true, List.tail_cons, Option.getD_some,
        Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih, delimitRevAux]

theorem isPolyTime_singleton {α : Type} [BitstringEncoding α] :
    IsPolyTime (fun x : α => [x]) := by
  refine ⟨{
    tm := singletonTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.C 2 * Polynomial.X + Polynomial.C 2
    outputsFun := fun x => ?_
  }⟩
  let X : List Bool := bitEncode x
  change TM2OutputsInTime singletonTM (List.map (Equiv.refl Bool).invFun X)
    (some (List.map (Equiv.refl Bool).invFun (bitEncode [x])))
    ((Polynomial.C 2 * Polynomial.X + Polynomial.C 2).eval X.length)
  rw [bitEncode_singleton]
  simp only [Equiv.refl, List.map_id]
  have hinit : initList singletonTM X = mkSingCfg (some 0) X [] := rfl
  have hhalt : mkSingCfg none (delimit X) [] = haltList singletonTM (delimit X) := rfl
  have hp0 := sing_p0 X []
  rw [List.append_nil, ← hinit] at hp0
  have hp1 := sing_p1 X.reverse [false]
  rw [delimitRevAux_reverse, List.append_nil, hhalt] at hp1
  let eAll := EvalsTo.trans singletonTM.step _ _ _ ⟨X.length + 1, hp0⟩ ⟨X.reverse.length + 1, hp1⟩
  refine ⟨eAll, ?_⟩
  dsimp only [eAll, EvalsTo.trans]
  simp only [List.length_reverse, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X]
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
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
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
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih,
      List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma app_p1 (zs acc : List Bool) :
    (flip bind appendTM.step)^[zs.length + 1] (some (mkAppCfg (some 1) acc zs)) =
      some (mkAppCfg none (zs.reverse ++ acc) []) := by
  induction zs generalizing acc with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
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
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih,
      List.reverse_cons, List.append_assoc, List.singleton_append]

theorem isPolyTime_append {α : Type} [BitstringEncoding α] :
    IsPolyTime (fun p : List α × List α => p.1 ++ p.2) := by
  refine ⟨{
    tm := appendTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + Polynomial.C 2
    outputsFun := fun p => ?_
  }⟩
  let X : List Bool := bitEncode p.1
  let Y : List Bool := bitEncode p.2
  change TM2OutputsInTime appendTM (List.map (Equiv.refl Bool).invFun (delimit X ++ Y))
    (some (List.map (Equiv.refl Bool).invFun (bitEncode (p.1 ++ p.2))))
    ((Polynomial.X + Polynomial.C 2).eval (delimit X ++ Y).length)
  rw [bitEncode_append]
  simp only [Equiv.refl, List.map_id]
  have hinit : initList appendTM (delimit X ++ Y) = mkAppCfg (some 0) (delimit X ++ Y) [] := rfl
  have hhalt : mkAppCfg none (X ++ Y) [] = haltList appendTM (X ++ Y) := rfl
  have hp0 := app_p0 X Y []
  rw [List.append_nil, ← hinit] at hp0
  have hp1 := app_p1 X.reverse Y
  rw [List.reverse_reverse, hhalt] at hp1
  let eAll := EvalsTo.trans appendTM.step _ _ _ ⟨X.length + 1, hp0⟩ ⟨X.reverse.length + 1, hp1⟩
  refine ⟨eAll, ?_⟩
  dsimp only [eAll, EvalsTo.trans]
  simp only [List.length_reverse, List.length_append, length_delimit, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_C]
  omega

private structure FoldData where
  tmI : FinTM2
  tmS : FinTM2
  inI : tmI.Γ tmI.k₀ ≃ Bool
  outI : tmI.Γ tmI.k₁ ≃ Bool
  inS : tmS.Γ tmS.k₀ ≃ Bool
  outS : tmS.Γ tmS.k₁ ≃ Bool

private abbrev FoldData.FK (C : FoldData) : Type := Fin 5 ⊕ C.tmI.K ⊕ C.tmS.K
private abbrev FoldData.FΛ (C : FoldData) : Type := Fin 12 ⊕ C.tmI.Λ ⊕ C.tmS.Λ
private abbrev FoldData.Fσ (C : FoldData) : Type := Option Bool × C.tmI.σ × C.tmS.σ

private abbrev FoldData.fΓ (C : FoldData) : C.FK → Type
  | Sum.inl _ => Bool
  | Sum.inr (Sum.inl ki) => C.tmI.Γ ki
  | Sum.inr (Sum.inr ks) => C.tmS.Γ ks

private def FoldData.liftI (C : FoldData) (next : C.FΛ) :
    TM2.Stmt C.tmI.Γ C.tmI.Λ C.tmI.σ → TM2.Stmt C.fΓ C.FΛ C.Fσ
  | .push k f q => .push (Sum.inr (Sum.inl k)) (fun v => f v.2.1) (C.liftI next q)
  | .peek k f q => .peek (Sum.inr (Sum.inl k)) (fun v o => (v.1, f v.2.1 o, v.2.2)) (C.liftI next q)
  | .pop k f q => .pop (Sum.inr (Sum.inl k)) (fun v o => (v.1, f v.2.1 o, v.2.2)) (C.liftI next q)
  | .load a q => .load (fun v => (v.1, a v.2.1, v.2.2)) (C.liftI next q)
  | .branch p q₁ q₂ => .branch (fun v => p v.2.1) (C.liftI next q₁) (C.liftI next q₂)
  | .goto l => .goto (fun v => Sum.inr (Sum.inl (l v.2.1)))
  | .halt => .goto (fun _ => next)

private def FoldData.liftS (C : FoldData) (next : C.FΛ) :
    TM2.Stmt C.tmS.Γ C.tmS.Λ C.tmS.σ → TM2.Stmt C.fΓ C.FΛ C.Fσ
  | .push k f q => .push (Sum.inr (Sum.inr k)) (fun v => f v.2.2) (C.liftS next q)
  | .peek k f q => .peek (Sum.inr (Sum.inr k)) (fun v o => (v.1, v.2.1, f v.2.2 o)) (C.liftS next q)
  | .pop k f q => .pop (Sum.inr (Sum.inr k)) (fun v o => (v.1, v.2.1, f v.2.2 o)) (C.liftS next q)
  | .load a q => .load (fun v => (v.1, v.2.1, a v.2.2)) (C.liftS next q)
  | .branch p q₁ q₂ => .branch (fun v => p v.2.2) (C.liftS next q₁) (C.liftS next q₂)
  | .goto l => .goto (fun v => Sum.inr (Sum.inr (l v.2.2)))
  | .halt => .goto (fun _ => next)

private def FoldData.fStmt (C : FoldData) : C.FΛ → TM2.Stmt C.fΓ C.FΛ C.Fσ
  | Sum.inl 0 =>
    .pop (Sum.inl 0) (fun v o => (o, v.2.1, v.2.2))
      (.branch (fun v => v.1.getD false)
        (.pop (Sum.inl 0) (fun v o => (o, v.2.1, v.2.2))
          (.push (Sum.inl 1) (fun v => v.1.getD false)
            (.push (Sum.inl 4) (fun v => v.1.getD false)
              (.load (fun v => (none, v.2.1, v.2.2))
                (.goto (fun _ => Sum.inl 0))))))
        (.load (fun v => (none, v.2.1, v.2.2))
          (.goto (fun _ => Sum.inl 1))))
  | Sum.inl 1 =>
    .pop (Sum.inl 4) (fun v o => (o, v.2.1, v.2.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inr (Sum.inl C.tmI.k₀)) (fun v => C.inI.invFun (v.1.getD false))
          (.load (fun v => (none, v.2.1, v.2.2))
            (.goto (fun _ => Sum.inl 1))))
        (.goto (fun _ => Sum.inr (Sum.inl C.tmI.main))))
  | Sum.inl 2 =>
    .pop (Sum.inr (Sum.inl C.tmI.k₁)) (fun v o => (o.map C.outI.toFun, v.2.1, v.2.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inl 2) (fun v => v.1.getD false)
          (.load (fun v => (none, v.2.1, v.2.2))
            (.goto (fun _ => Sum.inl 2))))
        (.goto (fun _ => Sum.inl 3)))
  | Sum.inl 3 =>
    .peek (Sum.inl 0) (fun v o => (o, v.2.1, v.2.2))
      (.branch (fun v => v.1.isSome)
        (.load (fun v => (none, v.2.1, v.2.2)) (.goto (fun _ => Sum.inl 4)))
        (.load (fun v => (none, v.2.1, v.2.2)) (.goto (fun _ => Sum.inl 10))))
  | Sum.inl 4 =>
    .pop (Sum.inl 0) (fun v o => (o, v.2.1, v.2.2))
      (.branch (fun v => v.1.getD false)
        (.pop (Sum.inl 0) (fun v o => (o, v.2.1, v.2.2))
          (.push (Sum.inl 3) (fun v => v.1.getD false)
            (.load (fun v => (none, v.2.1, v.2.2))
              (.goto (fun _ => Sum.inl 4)))))
        (.load (fun v => (none, v.2.1, v.2.2))
          (.goto (fun _ => Sum.inl 5))))
  | Sum.inl 5 =>
    .pop (Sum.inl 3) (fun v o => (o, v.2.1, v.2.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inr (Sum.inr C.tmS.k₀)) (fun v => C.inS.invFun (v.1.getD false))
          (.load (fun v => (none, v.2.1, v.2.2))
            (.goto (fun _ => Sum.inl 5))))
        (.push (Sum.inr (Sum.inr C.tmS.k₀)) (fun _ => C.inS.invFun false)
          (.goto (fun _ => Sum.inl 6))))
  | Sum.inl 6 =>
    .pop (Sum.inl 2) (fun v o => (o, v.2.1, v.2.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inr (Sum.inr C.tmS.k₀)) (fun v => C.inS.invFun (v.1.getD false))
          (.push (Sum.inr (Sum.inr C.tmS.k₀)) (fun _ => C.inS.invFun true)
            (.load (fun v => (none, v.2.1, v.2.2))
              (.goto (fun _ => Sum.inl 6)))))
        (.push (Sum.inr (Sum.inr C.tmS.k₀)) (fun _ => C.inS.invFun false)
          (.push (Sum.inr (Sum.inr C.tmS.k₀)) (fun _ => C.inS.invFun true)
            (.goto (fun _ => Sum.inl 7)))))
  | Sum.inl 7 =>
    .pop (Sum.inl 1) (fun v o => (o, v.2.1, v.2.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inl 4) (fun v => v.1.getD false)
          (.push (Sum.inr (Sum.inr C.tmS.k₀)) (fun v => C.inS.invFun (v.1.getD false))
            (.push (Sum.inr (Sum.inr C.tmS.k₀)) (fun _ => C.inS.invFun true)
              (.push (Sum.inr (Sum.inr C.tmS.k₀)) (fun _ => C.inS.invFun true)
                (.push (Sum.inr (Sum.inr C.tmS.k₀)) (fun _ => C.inS.invFun true)
                  (.load (fun v => (none, v.2.1, v.2.2))
                    (.goto (fun _ => Sum.inl 7))))))))
        (.goto (fun _ => Sum.inl 8)))
  | Sum.inl 8 =>
    .pop (Sum.inl 4) (fun v o => (o, v.2.1, v.2.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inl 1) (fun v => v.1.getD false)
          (.load (fun v => (none, v.2.1, v.2.2))
            (.goto (fun _ => Sum.inl 8))))
        (.goto (fun _ => Sum.inr (Sum.inr C.tmS.main))))
  | Sum.inl 9 =>
    .pop (Sum.inr (Sum.inr C.tmS.k₁)) (fun v o => (o.map C.outS.toFun, v.2.1, v.2.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inl 2) (fun v => v.1.getD false)
          (.load (fun v => (none, v.2.1, v.2.2))
            (.goto (fun _ => Sum.inl 9))))
        (.goto (fun _ => Sum.inl 3)))
  | Sum.inl 10 =>
    .pop (Sum.inl 1) (fun v o => (o, v.2.1, v.2.2))
      (.branch (fun v => v.1.isSome)
        (.load (fun v => (none, v.2.1, v.2.2))
          (.goto (fun _ => Sum.inl 10)))
        (.goto (fun _ => Sum.inl 11)))
  | Sum.inl 11 =>
    .pop (Sum.inl 2) (fun v o => (o, v.2.1, v.2.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inl 0) (fun v => v.1.getD false)
          (.load (fun v => (none, v.2.1, v.2.2))
            (.goto (fun _ => Sum.inl 11))))
        .halt)
  | Sum.inr (Sum.inl li) => C.liftI (Sum.inl 2) (C.tmI.m li)
  | Sum.inr (Sum.inr ls) => C.liftS (Sum.inl 9) (C.tmS.m ls)

private abbrev FoldData.fTM (C : FoldData) : FinTM2 where
  K := C.FK
  k₀ := Sum.inl 0
  k₁ := Sum.inl 0
  Γ := C.fΓ
  Λ := C.FΛ
  main := Sum.inl 0
  σ := C.Fσ
  initialState := (none, C.tmI.initialState, C.tmS.initialState)
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := C.fStmt

private abbrev FoldData.mkCfg (C : FoldData) (l : Option C.FΛ) (v : C.Fσ)
    (S : ∀ k : C.FK, List (C.fΓ k)) : C.fTM.Cfg :=
  ⟨l, v, S⟩

private abbrev FoldData.initVar (C : FoldData) : C.Fσ :=
  (none, C.tmI.initialState, C.tmS.initialState)

@[simp]
private def FoldData.mergeI (C : FoldData)
    (baseStk : ∀ k : C.FK, List (C.fΓ k))
    (Si : ∀ ki, List (C.tmI.Γ ki)) : ∀ k : C.FK, List (C.fΓ k)
  | Sum.inr (Sum.inl ki) => Si ki
  | other => baseStk other

private def FoldData.embedI (C : FoldData) (next : C.FΛ) (v1 : Option Bool) (v3 : C.tmS.σ)
    (baseStk : ∀ k : C.FK, List (C.fΓ k)) (c : C.tmI.Cfg) : C.fTM.Cfg :=
  C.mkCfg
    (match c.l with
      | some li => some (Sum.inr (Sum.inl li))
      | none => some next)
    (v1, c.var, v3)
    (C.mergeI baseStk c.stk)

private lemma fold_stepAux_liftI (C : FoldData) (next : C.FΛ) (v1 : Option Bool) (v3 : C.tmS.σ)
    (baseStk : ∀ k : C.FK, List (C.fΓ k))
    (q : TM2.Stmt C.tmI.Γ C.tmI.Λ C.tmI.σ) (vi : C.tmI.σ) (Si : ∀ ki, List (C.tmI.Γ ki)) :
    TM2.stepAux (C.liftI next q) (v1, vi, v3) (C.mergeI baseStk Si) =
      C.embedI next v1 v3 baseStk (TM2.stepAux q vi Si) := by
  induction q generalizing vi Si with
  | push ki f q ih =>
    simp only [FoldData.liftI, TM2.stepAux]
    have hupd : Function.update (C.mergeI baseStk Si) (Sum.inr (Sum.inl ki))
        (f vi :: C.mergeI baseStk Si (Sum.inr (Sum.inl ki))) =
        C.mergeI baseStk (Function.update Si ki (f vi :: Si ki)) := by
      funext k; rcases k with (_ | k' | _)
      · simp
      · by_cases hk : k' = ki
        · subst hk; simp
        · simp [hk]
      · simp
    rw [hupd]; exact ih vi _
  | peek _ _ _ ih => simp only [FoldData.liftI, TM2.stepAux, FoldData.mergeI]; exact ih _ Si
  | pop ki f q ih =>
    simp only [FoldData.liftI, TM2.stepAux]
    have hupd : Function.update (C.mergeI baseStk Si) (Sum.inr (Sum.inl ki))
        (C.mergeI baseStk Si (Sum.inr (Sum.inl ki))).tail =
        C.mergeI baseStk (Function.update Si ki (Si ki).tail) := by
      funext k; rcases k with (_ | k' | _)
      · simp
      · by_cases hk : k' = ki
        · subst hk; simp
        · simp [hk]
      · simp
    rw [hupd]; exact ih _ _
  | load _ _ ih => simp only [FoldData.liftI, TM2.stepAux]; exact ih _ Si
  | branch p _ _ ih₁ ih₂ =>
    simp only [FoldData.liftI, TM2.stepAux]
    cases p vi
    · simp only [Bool.cond_false]; exact ih₂ vi Si
    · simp only [Bool.cond_true]; exact ih₁ vi Si
  | goto _ => rfl
  | halt => rfl

private lemma fold_sim_tmI (C : FoldData) (v1 : Option Bool) (v3 : C.tmS.σ)
    (baseStk : ∀ k : C.FK, List (C.fΓ k)) (s : ℕ) (c c' : C.tmI.Cfg)
    (heval : (flip bind C.tmI.step)^[s] (some c) = some c') :
    (flip bind C.fTM.step)^[s] (some (C.embedI (Sum.inl 2) v1 v3 baseStk c)) =
      some (C.embedI (Sum.inl 2) v1 v3 baseStk c') := by
  induction s generalizing c with
  | zero =>
    simp only [Function.iterate_zero_apply, Option.some.injEq] at heval ⊢
    rw [heval]
  | succ s ih =>
    rw [Function.iterate_succ_apply, flip_bind_some] at heval ⊢
    rcases c with ⟨_ | li, vi, Si⟩
    · change (flip bind C.tmI.step)^[s] none = some c' at heval
      rw [iterate_bind_none] at heval; cases heval
    · change (flip bind C.tmI.step)^[s] (some (TM2.stepAux (C.tmI.m li) vi Si)) = some c' at heval
      have hstep : C.fTM.step (C.embedI (Sum.inl 2) v1 v3 baseStk ⟨some li, vi, Si⟩) =
          some (C.embedI (Sum.inl 2) v1 v3 baseStk (TM2.stepAux (C.tmI.m li) vi Si)) :=
        congrArg some (fold_stepAux_liftI C (Sum.inl 2) v1 v3 baseStk (C.tmI.m li) vi Si)
      rw [hstep]; exact ih _ heval

@[simp]
private def FoldData.mergeS (C : FoldData)
    (baseStk : ∀ k : C.FK, List (C.fΓ k))
    (Ss : ∀ ks, List (C.tmS.Γ ks)) : ∀ k : C.FK, List (C.fΓ k)
  | Sum.inr (Sum.inr ks) => Ss ks
  | other => baseStk other

private def FoldData.embedS (C : FoldData) (next : C.FΛ) (v1 : Option Bool) (v2 : C.tmI.σ)
    (baseStk : ∀ k : C.FK, List (C.fΓ k)) (c : C.tmS.Cfg) : C.fTM.Cfg :=
  C.mkCfg
    (match c.l with
      | some ls => some (Sum.inr (Sum.inr ls))
      | none => some next)
    (v1, v2, c.var)
    (C.mergeS baseStk c.stk)

private lemma fold_stepAux_liftS (C : FoldData) (next : C.FΛ) (v1 : Option Bool) (v2 : C.tmI.σ)
    (baseStk : ∀ k : C.FK, List (C.fΓ k))
    (q : TM2.Stmt C.tmS.Γ C.tmS.Λ C.tmS.σ) (vs : C.tmS.σ) (Ss : ∀ ks, List (C.tmS.Γ ks)) :
    TM2.stepAux (C.liftS next q) (v1, v2, vs) (C.mergeS baseStk Ss) =
      C.embedS next v1 v2 baseStk (TM2.stepAux q vs Ss) := by
  induction q generalizing vs Ss with
  | push ks f q ih =>
    simp only [FoldData.liftS, TM2.stepAux]
    have hupd : Function.update (C.mergeS baseStk Ss) (Sum.inr (Sum.inr ks))
        (f vs :: C.mergeS baseStk Ss (Sum.inr (Sum.inr ks))) =
        C.mergeS baseStk (Function.update Ss ks (f vs :: Ss ks)) := by
      funext k; rcases k with (_ | _ | k')
      · simp
      · simp
      · by_cases hk : k' = ks
        · subst hk; simp
        · simp [hk]
    rw [hupd]; exact ih vs _
  | peek _ _ _ ih => simp only [FoldData.liftS, TM2.stepAux, FoldData.mergeS]; exact ih _ Ss
  | pop ks f q ih =>
    simp only [FoldData.liftS, TM2.stepAux]
    have hupd : Function.update (C.mergeS baseStk Ss) (Sum.inr (Sum.inr ks))
        (C.mergeS baseStk Ss (Sum.inr (Sum.inr ks))).tail =
        C.mergeS baseStk (Function.update Ss ks (Ss ks).tail) := by
      funext k; rcases k with (_ | _ | k')
      · simp
      · simp
      · by_cases hk : k' = ks
        · subst hk; simp
        · simp [hk]
    rw [hupd]; exact ih _ _
  | load _ _ ih => simp only [FoldData.liftS, TM2.stepAux]; exact ih _ Ss
  | branch p _ _ ih₁ ih₂ =>
    simp only [FoldData.liftS, TM2.stepAux]
    cases p vs
    · simp only [Bool.cond_false]; exact ih₂ vs Ss
    · simp only [Bool.cond_true]; exact ih₁ vs Ss
  | goto _ => rfl
  | halt => rfl

private lemma fold_sim_tmS (C : FoldData) (v1 : Option Bool) (v2 : C.tmI.σ)
    (baseStk : ∀ k : C.FK, List (C.fΓ k)) (s : ℕ) (c c' : C.tmS.Cfg)
    (heval : (flip bind C.tmS.step)^[s] (some c) = some c') :
    (flip bind C.fTM.step)^[s] (some (C.embedS (Sum.inl 9) v1 v2 baseStk c)) =
      some (C.embedS (Sum.inl 9) v1 v2 baseStk c') := by
  induction s generalizing c with
  | zero =>
    simp only [Function.iterate_zero_apply, Option.some.injEq] at heval ⊢
    rw [heval]
  | succ s ih =>
    rw [Function.iterate_succ_apply, flip_bind_some] at heval ⊢
    rcases c with ⟨_ | ls, vs, Ss⟩
    · change (flip bind C.tmS.step)^[s] none = some c' at heval
      rw [iterate_bind_none] at heval; cases heval
    · change (flip bind C.tmS.step)^[s] (some (TM2.stepAux (C.tmS.m ls) vs Ss)) = some c' at heval
      have hstep : C.fTM.step (C.embedS (Sum.inl 9) v1 v2 baseStk ⟨some ls, vs, Ss⟩) =
          some (C.embedS (Sum.inl 9) v1 v2 baseStk (TM2.stepAux (C.tmS.m ls) vs Ss)) :=
        congrArg some (fold_stepAux_liftS C (Sum.inl 9) v1 v2 baseStk (C.tmS.m ls) vs Ss)
      rw [hstep]; exact ih _ heval

@[simp]
private def FoldData.loopStk (C : FoldData) (A rem B : List Bool) :
    ∀ k : C.FK, List (C.fΓ k)
  | Sum.inl 0 => rem
  | Sum.inl 1 => A.reverse
  | Sum.inl 2 => B.reverse
  | _ => []

private abbrev FoldData.loopCfg (C : FoldData) (A rem B : List Bool) : C.fTM.Cfg :=
  C.mkCfg (some (Sum.inl 3)) C.initVar (C.loopStk A rem B)

private lemma fold_p0 (C : FoldData) (xs rest : List Bool)
    (S : ∀ k : C.FK, List (C.fΓ k)) (h0 : S (Sum.inl 0) = delimit xs ++ rest) :
    ∃ S₁ : ∀ k : C.FK, List (C.fΓ k),
      (flip bind C.fTM.step)^[xs.length + 1] (some (C.mkCfg (some (Sum.inl 0)) C.initVar S)) =
        some (C.mkCfg (some (Sum.inl 1)) C.initVar S₁) ∧
      S₁ (Sum.inl 0) = rest ∧
      S₁ (Sum.inl 1) = xs.reverse ++ S (Sum.inl 1) ∧
      S₁ (Sum.inl 4) = xs.reverse ++ S (Sum.inl 4) ∧
      ∀ k, k ≠ Sum.inl 0 → k ≠ Sum.inl 1 → k ≠ Sum.inl 4 → S₁ k = S k := by
  induction xs generalizing S with
  | nil =>
    refine ⟨Function.update S (Sum.inl 0) rest, ?_, by simp, by simp, by simp, ?_⟩
    · rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
      change TM2.step C.fStmt ⟨some (Sum.inl 0), C.initVar, S⟩ =
        some ⟨some (Sum.inl 1), C.initVar, Function.update S (Sum.inl 0) rest⟩
      simp [FoldData.fStmt, h0, delimit]
    · intro k hk0 _ _
      exact Function.update_of_ne hk0 _ _
  | cons b xs ih =>
    let S' : ∀ k : C.FK, List (C.fΓ k) :=
      Function.update
        (Function.update
          (Function.update S (Sum.inl 0) (delimit xs ++ rest))
          (Sum.inl 1) (b :: S (Sum.inl 1)))
        (Sum.inl 4) (b :: S (Sum.inl 4))
    have hstep : C.fTM.step (C.mkCfg (some (Sum.inl 0)) C.initVar S) =
        some (C.mkCfg (some (Sum.inl 0)) C.initVar S') := by
      change TM2.step C.fStmt ⟨some (Sum.inl 0), C.initVar, S⟩ =
        some ⟨some (Sum.inl 0), C.initVar, S'⟩
      simp [FoldData.fStmt, h0, delimit, S']
    obtain ⟨S₁, heval, h10, h11, h14, h1other⟩ := ih S' (by simp [S'])
    refine ⟨S₁, ?_, h10, ?_, ?_, ?_⟩
    · rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep]; exact heval
    · rw [h11, show S' (Sum.inl 1) = b :: S (Sum.inl 1) by simp [S'], List.reverse_cons,
        List.append_assoc, List.singleton_append]
    · rw [h14, show S' (Sum.inl 4) = b :: S (Sum.inl 4) by simp [S'], List.reverse_cons,
        List.append_assoc, List.singleton_append]
    · intro k hk0 hk1 hk4
      rw [h1other k hk0 hk1 hk4]
      simp [S', Function.update_of_ne hk4, Function.update_of_ne hk1, Function.update_of_ne hk0]

private lemma fold_p1 (C : FoldData) (ys : List Bool)
    (S : ∀ k : C.FK, List (C.fΓ k)) (h4 : S (Sum.inl 4) = ys) :
    ∃ S₂ : ∀ k : C.FK, List (C.fΓ k),
      (flip bind C.fTM.step)^[ys.length + 1] (some (C.mkCfg (some (Sum.inl 1)) C.initVar S)) =
        some (C.mkCfg (some (Sum.inr (Sum.inl C.tmI.main))) C.initVar S₂) ∧
      S₂ (Sum.inl 4) = [] ∧
      S₂ (Sum.inr (Sum.inl C.tmI.k₀)) =
        ys.reverse.map C.inI.invFun ++ S (Sum.inr (Sum.inl C.tmI.k₀)) ∧
      ∀ k, k ≠ Sum.inl 4 → k ≠ Sum.inr (Sum.inl C.tmI.k₀) → S₂ k = S k := by
  induction ys generalizing S with
  | nil =>
    refine ⟨Function.update S (Sum.inl 4) [], ?_, by simp, by simp, ?_⟩
    · rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
      change TM2.step C.fStmt ⟨some (Sum.inl 1), C.initVar, S⟩ =
        some ⟨some (Sum.inr (Sum.inl C.tmI.main)), C.initVar, Function.update S (Sum.inl 4) []⟩
      simp [FoldData.fStmt, h4]
    · intro k hk4 _; exact Function.update_of_ne hk4 _ _
  | cons b ys ih =>
    let S' : ∀ k : C.FK, List (C.fΓ k) := Function.update
      (Function.update S (Sum.inl 4) ys)
      (Sum.inr (Sum.inl C.tmI.k₀))
      (C.inI.invFun b :: S (Sum.inr (Sum.inl C.tmI.k₀)))
    have hstep : C.fTM.step (C.mkCfg (some (Sum.inl 1)) C.initVar S) =
        some (C.mkCfg (some (Sum.inl 1)) C.initVar S') := by
      change TM2.step C.fStmt ⟨some (Sum.inl 1), C.initVar, S⟩ =
        some ⟨some (Sum.inl 1), C.initVar, S'⟩
      simp [FoldData.fStmt, h4, S']
    obtain ⟨S₂, heval, h24, h2ki, h2other⟩ := ih S' (by simp [S'])
    have hS'ki : S' (Sum.inr (Sum.inl C.tmI.k₀)) =
        C.inI.invFun b :: S (Sum.inr (Sum.inl C.tmI.k₀)) := by simp [S']
    refine ⟨S₂, ?_, h24, ?_, ?_⟩
    · rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep]; exact heval
    · rw [h2ki, hS'ki, List.reverse_cons,
        List.map_append, List.append_assoc, List.map_singleton, List.singleton_append]
    · intro k hk4 hki
      rw [h2other k hk4 hki]
      simp [S', Function.update_of_ne hki, Function.update_of_ne hk4]

private lemma fold_p2 (C : FoldData) (ws : List Bool)
    (S : ∀ k : C.FK, List (C.fΓ k))
    (hw : S (Sum.inr (Sum.inl C.tmI.k₁)) = ws.map C.outI.invFun) :
    ∃ S₃ : ∀ k : C.FK, List (C.fΓ k),
      (flip bind C.fTM.step)^[ws.length + 1] (some (C.mkCfg (some (Sum.inl 2)) C.initVar S)) =
        some (C.mkCfg (some (Sum.inl 3)) C.initVar S₃) ∧
      S₃ (Sum.inr (Sum.inl C.tmI.k₁)) = [] ∧
      S₃ (Sum.inl 2) = ws.reverse ++ S (Sum.inl 2) ∧
      ∀ k, k ≠ Sum.inr (Sum.inl C.tmI.k₁) → k ≠ Sum.inl 2 → S₃ k = S k := by
  induction ws generalizing S with
  | nil =>
    refine ⟨Function.update S (Sum.inr (Sum.inl C.tmI.k₁)) [], ?_, by simp, by simp, ?_⟩
    · rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
      change TM2.step C.fStmt ⟨some (Sum.inl 2), C.initVar, S⟩ =
        some ⟨some (Sum.inl 3), C.initVar, Function.update S (Sum.inr (Sum.inl C.tmI.k₁)) []⟩
      simp [FoldData.fStmt, hw]
    · intro k hki1 _; exact Function.update_of_ne hki1 _ _
  | cons b ws ih =>
    let S' : ∀ k : C.FK, List (C.fΓ k) := Function.update
      (Function.update S (Sum.inr (Sum.inl C.tmI.k₁)) (ws.map C.outI.invFun))
      (Sum.inl 2) (b :: S (Sum.inl 2))
    have hstep : C.fTM.step (C.mkCfg (some (Sum.inl 2)) C.initVar S) =
        some (C.mkCfg (some (Sum.inl 2)) C.initVar S') := by
      change TM2.step C.fStmt ⟨some (Sum.inl 2), C.initVar, S⟩ =
        some ⟨some (Sum.inl 2), C.initVar, S'⟩
      simp [FoldData.fStmt, hw, S']
    obtain ⟨S₃, heval, h3ki1, h32, h3other⟩ := ih S' (by simp [S'])
    refine ⟨S₃, ?_, h3ki1, ?_, ?_⟩
    · rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep]; exact heval
    · rw [h32, show S' (Sum.inl 2) = b :: S (Sum.inl 2) by simp [S'], List.reverse_cons,
        List.append_assoc, List.singleton_append]
    · intro k hki1 hk2
      rw [h3other k hki1 hk2]
      simp [S', Function.update_of_ne hk2, Function.update_of_ne hki1]

private lemma fold_p4 (C : FoldData) (gs rest : List Bool)
    (S : ∀ k : C.FK, List (C.fΓ k)) (h0 : S (Sum.inl 0) = delimit gs ++ rest) :
    ∃ S₁ : ∀ k : C.FK, List (C.fΓ k),
      (flip bind C.fTM.step)^[gs.length + 1] (some (C.mkCfg (some (Sum.inl 4)) C.initVar S)) =
        some (C.mkCfg (some (Sum.inl 5)) C.initVar S₁) ∧
      S₁ (Sum.inl 0) = rest ∧
      S₁ (Sum.inl 3) = gs.reverse ++ S (Sum.inl 3) ∧
      ∀ k, k ≠ Sum.inl 0 → k ≠ Sum.inl 3 → S₁ k = S k := by
  induction gs generalizing S with
  | nil =>
    refine ⟨Function.update S (Sum.inl 0) rest, ?_, by simp, by simp, ?_⟩
    · rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
      change TM2.step C.fStmt ⟨some (Sum.inl 4), C.initVar, S⟩ =
        some ⟨some (Sum.inl 5), C.initVar, Function.update S (Sum.inl 0) rest⟩
      simp [FoldData.fStmt, h0, delimit]
    · intro k hk0 _; exact Function.update_of_ne hk0 _ _
  | cons b gs ih =>
    let S' : ∀ k : C.FK, List (C.fΓ k) := Function.update
      (Function.update S (Sum.inl 0) (delimit gs ++ rest))
      (Sum.inl 3) (b :: S (Sum.inl 3))
    have hstep : C.fTM.step (C.mkCfg (some (Sum.inl 4)) C.initVar S) =
        some (C.mkCfg (some (Sum.inl 4)) C.initVar S') := by
      change TM2.step C.fStmt ⟨some (Sum.inl 4), C.initVar, S⟩ =
        some ⟨some (Sum.inl 4), C.initVar, S'⟩
      simp [FoldData.fStmt, h0, delimit, S']
    obtain ⟨S₁, heval, h10, h13, h1other⟩ := ih S' (by simp [S'])
    refine ⟨S₁, ?_, h10, ?_, ?_⟩
    · rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep]; exact heval
    · rw [h13, show S' (Sum.inl 3) = b :: S (Sum.inl 3) by simp [S'], List.reverse_cons,
        List.append_assoc, List.singleton_append]
    · intro k hk0 hk3
      rw [h1other k hk0 hk3]
      simp [S', Function.update_of_ne hk3, Function.update_of_ne hk0]

private lemma fold_p5 (C : FoldData) (zs : List Bool)
    (S : ∀ k : C.FK, List (C.fΓ k)) (hz : S (Sum.inl 3) = zs) :
    ∃ S₁ : ∀ k : C.FK, List (C.fΓ k),
      (flip bind C.fTM.step)^[zs.length + 1] (some (C.mkCfg (some (Sum.inl 5)) C.initVar S)) =
        some (C.mkCfg (some (Sum.inl 6)) C.initVar S₁) ∧
      S₁ (Sum.inl 3) = [] ∧
      S₁ (Sum.inr (Sum.inr C.tmS.k₀)) =
        C.inS.invFun false :: (zs.reverse.map C.inS.invFun ++ S (Sum.inr (Sum.inr C.tmS.k₀))) ∧
      ∀ k, k ≠ Sum.inl 3 → k ≠ Sum.inr (Sum.inr C.tmS.k₀) → S₁ k = S k := by
  induction zs generalizing S with
  | nil =>
    let S₁ : ∀ k : C.FK, List (C.fΓ k) := Function.update
      (Function.update S (Sum.inl 3) [])
      (Sum.inr (Sum.inr C.tmS.k₀))
      (C.inS.invFun false :: S (Sum.inr (Sum.inr C.tmS.k₀)))
    refine ⟨S₁, ?_, by simp [S₁], by simp [S₁], ?_⟩
    · rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
      change TM2.step C.fStmt ⟨some (Sum.inl 5), C.initVar, S⟩ =
        some ⟨some (Sum.inl 6), C.initVar, S₁⟩
      simp [FoldData.fStmt, hz, S₁]
    · intro k hk3 hks0
      simp [S₁, Function.update_of_ne hks0, Function.update_of_ne hk3]
  | cons b zs ih =>
    let S' : ∀ k : C.FK, List (C.fΓ k) := Function.update
      (Function.update S (Sum.inl 3) zs)
      (Sum.inr (Sum.inr C.tmS.k₀))
      (C.inS.invFun b :: S (Sum.inr (Sum.inr C.tmS.k₀)))
    have hstep : C.fTM.step (C.mkCfg (some (Sum.inl 5)) C.initVar S) =
        some (C.mkCfg (some (Sum.inl 5)) C.initVar S') := by
      change TM2.step C.fStmt ⟨some (Sum.inl 5), C.initVar, S⟩ =
        some ⟨some (Sum.inl 5), C.initVar, S'⟩
      simp [FoldData.fStmt, hz, S']
    obtain ⟨S₁, heval, h13, h1ks0, h1other⟩ := ih S' (by simp [S'])
    have hS'ks : S' (Sum.inr (Sum.inr C.tmS.k₀)) =
        C.inS.invFun b :: S (Sum.inr (Sum.inr C.tmS.k₀)) := by simp [S']
    refine ⟨S₁, ?_, h13, ?_, ?_⟩
    · rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep]; exact heval
    · rw [h1ks0, hS'ks, List.reverse_cons,
        List.map_append, List.append_assoc, List.map_singleton, List.singleton_append]
    · intro k hk3 hks0
      rw [h1other k hk3 hks0]
      simp [S', Function.update_of_ne hks0, Function.update_of_ne hk3]

private lemma fold_p6 (C : FoldData) (rs acc : List Bool)
    (S : ∀ k : C.FK, List (C.fΓ k))
    (hr : S (Sum.inl 2) = rs)
    (hacc : S (Sum.inr (Sum.inr C.tmS.k₀)) = acc.map C.inS.invFun) :
    ∃ S₁ : ∀ k : C.FK, List (C.fΓ k),
      (flip bind C.fTM.step)^[rs.length + 1] (some (C.mkCfg (some (Sum.inl 6)) C.initVar S)) =
        some (C.mkCfg (some (Sum.inl 7)) C.initVar S₁) ∧
      S₁ (Sum.inl 2) = [] ∧
      S₁ (Sum.inr (Sum.inr C.tmS.k₀)) =
        (true :: false :: delimitRevAux rs acc).map C.inS.invFun ∧
      ∀ k, k ≠ Sum.inl 2 → k ≠ Sum.inr (Sum.inr C.tmS.k₀) → S₁ k = S k := by
  induction rs generalizing acc S with
  | nil =>
    let S₁ : ∀ k : C.FK, List (C.fΓ k) := Function.update
      (Function.update S (Sum.inl 2) [])
      (Sum.inr (Sum.inr C.tmS.k₀))
      (C.inS.invFun true :: C.inS.invFun false :: S (Sum.inr (Sum.inr C.tmS.k₀)))
    refine ⟨S₁, ?_, by simp [S₁], by simp [S₁, delimitRevAux, hacc], ?_⟩
    · rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
      change TM2.step C.fStmt ⟨some (Sum.inl 6), C.initVar, S⟩ =
        some ⟨some (Sum.inl 7), C.initVar, S₁⟩
      simp [FoldData.fStmt, hr, S₁]
    · intro k hk2 hks0
      simp [S₁, Function.update_of_ne hks0, Function.update_of_ne hk2]
  | cons b rs ih =>
    let S' : ∀ k : C.FK, List (C.fΓ k) := Function.update
      (Function.update S (Sum.inl 2) rs)
      (Sum.inr (Sum.inr C.tmS.k₀))
      (C.inS.invFun true :: C.inS.invFun b :: S (Sum.inr (Sum.inr C.tmS.k₀)))
    have hstep : C.fTM.step (C.mkCfg (some (Sum.inl 6)) C.initVar S) =
        some (C.mkCfg (some (Sum.inl 6)) C.initVar S') := by
      change TM2.step C.fStmt ⟨some (Sum.inl 6), C.initVar, S⟩ =
        some ⟨some (Sum.inl 6), C.initVar, S'⟩
      simp [FoldData.fStmt, hr, S']
    obtain ⟨S₁, heval, h12, h1ks0, h1other⟩ :=
      ih (true :: b :: acc) S' (by simp [S']) (by simp [S', hacc])
    refine ⟨S₁, ?_, h12, h1ks0, ?_⟩
    · rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep]; exact heval
    · intro k hk2 hks0
      rw [h1other k hk2 hks0]
      simp [S', Function.update_of_ne hks0, Function.update_of_ne hk2]

private lemma fold_p7 (C : FoldData) (rs acc : List Bool)
    (S : ∀ k : C.FK, List (C.fΓ k))
    (hr : S (Sum.inl 1) = rs)
    (hacc : S (Sum.inr (Sum.inr C.tmS.k₀)) = acc.map C.inS.invFun) :
    ∃ S₁ : ∀ k : C.FK, List (C.fΓ k),
      (flip bind C.fTM.step)^[rs.length + 1] (some (C.mkCfg (some (Sum.inl 7)) C.initVar S)) =
        some (C.mkCfg (some (Sum.inl 8)) C.initVar S₁) ∧
      S₁ (Sum.inl 1) = [] ∧
      S₁ (Sum.inl 4) = rs.reverse ++ S (Sum.inl 4) ∧
      S₁ (Sum.inr (Sum.inr C.tmS.k₀)) = (delimit2RevAux rs acc).map C.inS.invFun ∧
      ∀ k, k ≠ Sum.inl 1 → k ≠ Sum.inl 4 → k ≠ Sum.inr (Sum.inr C.tmS.k₀) → S₁ k = S k := by
  induction rs generalizing acc S with
  | nil =>
    refine ⟨Function.update S (Sum.inl 1) [], ?_, by simp, by simp,
      by simp [delimit2RevAux, hacc], ?_⟩
    · rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
      change TM2.step C.fStmt ⟨some (Sum.inl 7), C.initVar, S⟩ =
        some ⟨some (Sum.inl 8), C.initVar, Function.update S (Sum.inl 1) []⟩
      simp [FoldData.fStmt, hr]
    · intro k hk1 _ _; exact Function.update_of_ne hk1 _ _
  | cons b rs ih =>
    let S' : ∀ k : C.FK, List (C.fΓ k) :=
      Function.update
        (Function.update
          (Function.update S (Sum.inl 1) rs)
          (Sum.inl 4) (b :: S (Sum.inl 4)))
        (Sum.inr (Sum.inr C.tmS.k₀))
        (C.inS.invFun true :: C.inS.invFun true :: C.inS.invFun true :: C.inS.invFun b ::
          S (Sum.inr (Sum.inr C.tmS.k₀)))
    have hstep : C.fTM.step (C.mkCfg (some (Sum.inl 7)) C.initVar S) =
        some (C.mkCfg (some (Sum.inl 7)) C.initVar S') := by
      change TM2.step C.fStmt ⟨some (Sum.inl 7), C.initVar, S⟩ =
        some ⟨some (Sum.inl 7), C.initVar, S'⟩
      simp [FoldData.fStmt, hr, S']
    obtain ⟨S₁, heval, h11, h14, h1ks0, h1other⟩ :=
      ih (true :: true :: true :: b :: acc) S' (by simp [S']) (by simp [S', hacc])
    refine ⟨S₁, ?_, h11, ?_, h1ks0, ?_⟩
    · rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep]; exact heval
    · rw [h14, show S' (Sum.inl 4) = b :: S (Sum.inl 4) by simp [S'], List.reverse_cons,
        List.append_assoc, List.singleton_append]
    · intro k hk1 hk4 hks0
      rw [h1other k hk1 hk4 hks0]
      simp [S', Function.update_of_ne hks0, Function.update_of_ne hk4, Function.update_of_ne hk1]

private lemma fold_p8 (C : FoldData) (ys : List Bool)
    (S : ∀ k : C.FK, List (C.fΓ k)) (h4 : S (Sum.inl 4) = ys) :
    ∃ S₁ : ∀ k : C.FK, List (C.fΓ k),
      (flip bind C.fTM.step)^[ys.length + 1] (some (C.mkCfg (some (Sum.inl 8)) C.initVar S)) =
        some (C.mkCfg (some (Sum.inr (Sum.inr C.tmS.main))) C.initVar S₁) ∧
      S₁ (Sum.inl 4) = [] ∧
      S₁ (Sum.inl 1) = ys.reverse ++ S (Sum.inl 1) ∧
      ∀ k, k ≠ Sum.inl 4 → k ≠ Sum.inl 1 → S₁ k = S k := by
  induction ys generalizing S with
  | nil =>
    refine ⟨Function.update S (Sum.inl 4) [], ?_, by simp, by simp, ?_⟩
    · rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
      change TM2.step C.fStmt ⟨some (Sum.inl 8), C.initVar, S⟩ =
        some ⟨some (Sum.inr (Sum.inr C.tmS.main)), C.initVar, Function.update S (Sum.inl 4) []⟩
      simp [FoldData.fStmt, h4]
    · intro k hk4 _; exact Function.update_of_ne hk4 _ _
  | cons b ys ih =>
    let S' : ∀ k : C.FK, List (C.fΓ k) := Function.update
      (Function.update S (Sum.inl 4) ys)
      (Sum.inl 1) (b :: S (Sum.inl 1))
    have hstep : C.fTM.step (C.mkCfg (some (Sum.inl 8)) C.initVar S) =
        some (C.mkCfg (some (Sum.inl 8)) C.initVar S') := by
      change TM2.step C.fStmt ⟨some (Sum.inl 8), C.initVar, S⟩ =
        some ⟨some (Sum.inl 8), C.initVar, S'⟩
      simp [FoldData.fStmt, h4, S']
    obtain ⟨S₁, heval, h14, h11, h1other⟩ := ih S' (by simp [S'])
    refine ⟨S₁, ?_, h14, ?_, ?_⟩
    · rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep]; exact heval
    · rw [h11, show S' (Sum.inl 1) = b :: S (Sum.inl 1) by simp [S'], List.reverse_cons,
        List.append_assoc, List.singleton_append]
    · intro k hk4 hk1
      rw [h1other k hk4 hk1]
      simp [S', Function.update_of_ne hk1, Function.update_of_ne hk4]

private lemma fold_p9 (C : FoldData) (ws : List Bool)
    (S : ∀ k : C.FK, List (C.fΓ k))
    (hw : S (Sum.inr (Sum.inr C.tmS.k₁)) = ws.map C.outS.invFun) :
    ∃ S₁ : ∀ k : C.FK, List (C.fΓ k),
      (flip bind C.fTM.step)^[ws.length + 1] (some (C.mkCfg (some (Sum.inl 9)) C.initVar S)) =
        some (C.mkCfg (some (Sum.inl 3)) C.initVar S₁) ∧
      S₁ (Sum.inr (Sum.inr C.tmS.k₁)) = [] ∧
      S₁ (Sum.inl 2) = ws.reverse ++ S (Sum.inl 2) ∧
      ∀ k, k ≠ Sum.inr (Sum.inr C.tmS.k₁) → k ≠ Sum.inl 2 → S₁ k = S k := by
  induction ws generalizing S with
  | nil =>
    refine ⟨Function.update S (Sum.inr (Sum.inr C.tmS.k₁)) [], ?_, by simp, by simp, ?_⟩
    · rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
      change TM2.step C.fStmt ⟨some (Sum.inl 9), C.initVar, S⟩ =
        some ⟨some (Sum.inl 3), C.initVar, Function.update S (Sum.inr (Sum.inr C.tmS.k₁)) []⟩
      simp [FoldData.fStmt, hw]
    · intro k hks1 _; exact Function.update_of_ne hks1 _ _
  | cons b ws ih =>
    let S' : ∀ k : C.FK, List (C.fΓ k) := Function.update
      (Function.update S (Sum.inr (Sum.inr C.tmS.k₁)) (ws.map C.outS.invFun))
      (Sum.inl 2) (b :: S (Sum.inl 2))
    have hstep : C.fTM.step (C.mkCfg (some (Sum.inl 9)) C.initVar S) =
        some (C.mkCfg (some (Sum.inl 9)) C.initVar S') := by
      change TM2.step C.fStmt ⟨some (Sum.inl 9), C.initVar, S⟩ =
        some ⟨some (Sum.inl 9), C.initVar, S'⟩
      simp [FoldData.fStmt, hw, S']
    obtain ⟨S₁, heval, h1ks1, h12, h1other⟩ := ih S' (by simp [S'])
    refine ⟨S₁, ?_, h1ks1, ?_, ?_⟩
    · rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep]; exact heval
    · rw [h12, show S' (Sum.inl 2) = b :: S (Sum.inl 2) by simp [S'], List.reverse_cons,
        List.append_assoc, List.singleton_append]
    · intro k hks1 hk2
      rw [h1other k hks1 hk2]
      simp [S', Function.update_of_ne hk2, Function.update_of_ne hks1]

private lemma fold_p10 (C : FoldData) (ys : List Bool)
    (S : ∀ k : C.FK, List (C.fΓ k)) (h1 : S (Sum.inl 1) = ys) :
    ∃ S₁ : ∀ k : C.FK, List (C.fΓ k),
      (flip bind C.fTM.step)^[ys.length + 1] (some (C.mkCfg (some (Sum.inl 10)) C.initVar S)) =
        some (C.mkCfg (some (Sum.inl 11)) C.initVar S₁) ∧
      S₁ (Sum.inl 1) = [] ∧
      ∀ k, k ≠ Sum.inl 1 → S₁ k = S k := by
  induction ys generalizing S with
  | nil =>
    refine ⟨Function.update S (Sum.inl 1) [], ?_, by simp, ?_⟩
    · rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
      change TM2.step C.fStmt ⟨some (Sum.inl 10), C.initVar, S⟩ =
        some ⟨some (Sum.inl 11), C.initVar, Function.update S (Sum.inl 1) []⟩
      simp [FoldData.fStmt, h1]
    · intro k hk1; exact Function.update_of_ne hk1 _ _
  | cons b ys ih =>
    let S' : ∀ k : C.FK, List (C.fΓ k) := Function.update S (Sum.inl 1) ys
    have hstep : C.fTM.step (C.mkCfg (some (Sum.inl 10)) C.initVar S) =
        some (C.mkCfg (some (Sum.inl 10)) C.initVar S') := by
      change TM2.step C.fStmt ⟨some (Sum.inl 10), C.initVar, S⟩ =
        some ⟨some (Sum.inl 10), C.initVar, S'⟩
      simp [FoldData.fStmt, h1, S']
    obtain ⟨S₁, heval, h11, h1other⟩ := ih S' (by simp [S'])
    refine ⟨S₁, ?_, h11, ?_⟩
    · rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep]; exact heval
    · intro k hk1
      rw [h1other k hk1]
      exact Function.update_of_ne hk1 _ _

private lemma fold_p11 (C : FoldData) (zs : List Bool)
    (S : ∀ k : C.FK, List (C.fΓ k)) (h2 : S (Sum.inl 2) = zs) :
    ∃ S₁ : ∀ k : C.FK, List (C.fΓ k),
      (flip bind C.fTM.step)^[zs.length + 1] (some (C.mkCfg (some (Sum.inl 11)) C.initVar S)) =
        some (C.mkCfg none C.initVar S₁) ∧
      S₁ (Sum.inl 2) = [] ∧
      S₁ (Sum.inl 0) = zs.reverse ++ S (Sum.inl 0) ∧
      ∀ k, k ≠ Sum.inl 2 → k ≠ Sum.inl 0 → S₁ k = S k := by
  induction zs generalizing S with
  | nil =>
    refine ⟨Function.update S (Sum.inl 2) [], ?_, by simp, by simp, ?_⟩
    · rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
      change TM2.step C.fStmt ⟨some (Sum.inl 11), C.initVar, S⟩ =
        some ⟨none, C.initVar, Function.update S (Sum.inl 2) []⟩
      simp [FoldData.fStmt, h2]
    · intro k hk2 _; exact Function.update_of_ne hk2 _ _
  | cons b zs ih =>
    let S' : ∀ k : C.FK, List (C.fΓ k) := Function.update
      (Function.update S (Sum.inl 2) zs)
      (Sum.inl 0) (b :: S (Sum.inl 0))
    have hstep : C.fTM.step (C.mkCfg (some (Sum.inl 11)) C.initVar S) =
        some (C.mkCfg (some (Sum.inl 11)) C.initVar S') := by
      change TM2.step C.fStmt ⟨some (Sum.inl 11), C.initVar, S⟩ =
        some ⟨some (Sum.inl 11), C.initVar, S'⟩
      simp [FoldData.fStmt, h2, S']
    obtain ⟨S₁, heval, h12, h10, h1other⟩ := ih S' (by simp [S'])
    refine ⟨S₁, ?_, h12, ?_, ?_⟩
    · rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep]; exact heval
    · rw [h10, show S' (Sum.inl 0) = b :: S (Sum.inl 0) by simp [S'], List.reverse_cons,
        List.append_assoc, List.singleton_append]
    · intro k hk2 hk0
      rw [h1other k hk2 hk0]
      simp [S', Function.update_of_ne hk0, Function.update_of_ne hk2]

private lemma fold_one_iter (C : FoldData) (ps : Polynomial ℕ) (N M : ℕ)
    (A G rem B B' : List Bool)
    (hA : A.length ≤ N) (hG : G.length ≤ N) (hB : B.length ≤ M) (hB' : B'.length ≤ M)
    (hMs : TM2OutputsInTime C.tmS ((delimit (delimit A ++ B) ++ G).map C.inS.invFun)
      (some (B'.map C.outS.invFun)) (ps.eval (delimit (delimit A ++ B) ++ G).length)) :
    Nonempty (EvalsToInTime C.fTM.step
      (C.loopCfg A (delimit G ++ rem) B)
      (some (C.loopCfg A rem B'))
      (4 * N + 2 * M + 8 + ps.eval (5 * N + 2 * M + 3))) := by
  have hp3 : (flip bind C.fTM.step)^[1] (some (C.loopCfg A (delimit G ++ rem) B)) =
      some (C.mkCfg (some (Sum.inl 4)) C.initVar (C.loopStk A (delimit G ++ rem) B)) := by
    rw [Function.iterate_one, flip_bind_some]
    change TM2.step C.fStmt ⟨some (Sum.inl 3), C.initVar, _⟩ = _
    cases G <;> (simp [FoldData.fStmt, delimit, FoldData.loopStk]; rfl)
  obtain ⟨S₄, hp4, hS4_0, hS4_3, hS4_other⟩ :=
    fold_p4 C G rem (C.loopStk A (delimit G ++ rem) B) rfl
  simp only [FoldData.loopStk, List.append_nil] at hS4_3
  obtain ⟨S₅, hp5, hS5_3, hS5_ks0, hS5_other⟩ := fold_p5 C G.reverse S₄ hS4_3
  have hS4_ks0 : S₄ (Sum.inr (Sum.inr C.tmS.k₀)) = [] := by
    rw [hS4_other _ (by simp) (by simp)]; rfl
  rw [List.reverse_reverse, hS4_ks0, List.append_nil] at hS5_ks0
  have hS5_ks0' : S₅ (Sum.inr (Sum.inr C.tmS.k₀)) = (false :: G).map C.inS.invFun := by
    simpa only [List.map_cons] using hS5_ks0
  have hS5_2 : S₅ (Sum.inl 2) = B.reverse := by
    rw [hS5_other _ (by simp) (by simp), hS4_other _ (by simp) (by simp)]; rfl
  obtain ⟨S₆, hp6, hS6_2, hS6_ks0, hS6_other⟩ := fold_p6 C B.reverse (false :: G) S₅ hS5_2 hS5_ks0'
  rw [delimitRevAux_reverse] at hS6_ks0
  have hS6_1 : S₆ (Sum.inl 1) = A.reverse := by
    rw [hS6_other _ (by simp) (by simp), hS5_other _ (by simp) (by simp),
      hS4_other _ (by simp) (by simp)]; rfl
  obtain ⟨S₇, hp7, hS7_1, hS7_4, hS7_ks0, hS7_other⟩ :=
    fold_p7 C A.reverse (true :: false :: (delimit B ++ G)) S₆ hS6_1 hS6_ks0
  rw [delimit2RevAux_reverse] at hS7_ks0
  have hS6_4 : S₆ (Sum.inl 4) = [] := by
    rw [hS6_other _ (by simp) (by simp), hS5_other _ (by simp) (by simp),
      hS4_other _ (by simp) (by simp)]; rfl
  rw [List.reverse_reverse, hS6_4, List.append_nil] at hS7_4
  obtain ⟨S₈, hp8, hS8_4, hS8_1, hS8_other⟩ := fold_p8 C A S₇ hS7_4
  rw [hS7_1, List.append_nil] at hS8_1
  let inpS := delimit (delimit A ++ B) ++ G
  have hcfg8 : C.mkCfg (some (Sum.inr (Sum.inr C.tmS.main))) C.initVar S₈ =
      C.embedS (Sum.inl 9) none C.tmI.initialState S₈ (initList C.tmS (inpS.map C.inS.invFun)) := by
    dsimp [FoldData.embedS, FoldData.mkCfg, FoldData.initVar, initList]
    congr 1; funext k; rcases k with (_ | _ | ks)
    · rfl
    · rfl
    · by_cases hks0 : ks = C.tmS.k₀
      · subst hks0
        dsimp [FoldData.mergeS]
        rw [hS8_other _ (by simp) (by simp), hS7_ks0]
        simp [inpS]
      · simp only [FoldData.mergeS, hks0, ↓reduceDIte]
        rw [hS8_other _ (by simp) (by simp), hS7_other _ (by simp) (by simp) (by simp [hks0]),
          hS6_other _ (by simp) (by simp [hks0]), hS5_other _ (by simp) (by simp [hks0]),
          hS4_other _ (by simp) (by simp)]
        rfl
  have hpS := fold_sim_tmS C none C.tmI.initialState S₈ hMs.steps _ _ hMs.evals_in_steps
  let c9 := C.embedS (Sum.inl 9) none C.tmI.initialState S₈ (haltList C.tmS (B'.map C.outS.invFun))
  have hc9_eq : c9 = C.mkCfg (some (Sum.inl 9)) C.initVar c9.stk := rfl
  have hc9_ks1 : c9.stk (Sum.inr (Sum.inr C.tmS.k₁)) = B'.map C.outS.invFun := by
    dsimp [c9, FoldData.embedS]; simp [haltList]
  obtain ⟨S₉, hp9, hS9_ks1, hS9_2, hS9_other⟩ := fold_p9 C B' c9.stk hc9_ks1
  have hc9_2 : c9.stk (Sum.inl 2) = [] := by
    dsimp [c9, FoldData.embedS]
    rw [hS8_other _ (by simp) (by simp), hS7_other _ (by simp) (by simp) (by simp)]
    exact hS6_2
  rw [hc9_2, List.append_nil] at hS9_2
  have hcfg9 : C.mkCfg (some (Sum.inl 3)) C.initVar S₉ = C.loopCfg A rem B' := by
    dsimp [FoldData.loopCfg, FoldData.mkCfg]
    congr 1; funext k; rcases k with (i | ki | ks)
    · fin_cases i
      · simp only [FoldData.loopStk]
        rw [hS9_other _ (by simp) (by simp)]
        dsimp [c9, FoldData.embedS]
        rw [hS8_other _ (by simp) (by simp), hS7_other _ (by simp) (by simp) (by simp),
          hS6_other _ (by simp) (by simp), hS5_other _ (by simp) (by simp)]
        exact hS4_0
      · simp only [FoldData.loopStk]
        rw [hS9_other _ (by simp) (by simp)]
        dsimp [c9, FoldData.embedS]
        exact hS8_1
      · exact hS9_2
      · simp only [FoldData.loopStk]
        rw [hS9_other _ (by simp) (by simp)]
        dsimp [c9, FoldData.embedS]
        rw [hS8_other _ (by simp) (by simp), hS7_other _ (by simp) (by simp) (by simp),
          hS6_other _ (by simp) (by simp)]
        exact hS5_3
      · simp only [FoldData.loopStk]
        rw [hS9_other _ (by simp) (by simp)]
        dsimp [c9, FoldData.embedS]
        exact hS8_4
    · simp only [FoldData.loopStk]
      rw [hS9_other _ (by simp) (by simp)]
      dsimp [c9, FoldData.embedS]
      rw [hS8_other _ (by simp) (by simp), hS7_other _ (by simp) (by simp) (by simp),
        hS6_other _ (by simp) (by simp), hS5_other _ (by simp) (by simp),
        hS4_other _ (by simp) (by simp)]
      rfl
    · simp only [FoldData.loopStk]
      by_cases hks1 : ks = C.tmS.k₁
      · subst hks1; exact hS9_ks1
      · rw [hS9_other _ (by simp [hks1]) (by simp)]
        dsimp [c9, FoldData.embedS, haltList]
        simp [hks1]
  have hinpS_len : inpS.length ≤ 5 * N + 2 * M + 3 := by
    simp only [inpS, List.length_append, length_delimit]
    omega
  have hMs_le : hMs.steps ≤ ps.eval (5 * N + 2 * M + 3) :=
    le_trans hMs.steps_le_m (poly_eval_mono ps hinpS_len)
  let e34 := EvalsTo.trans C.fTM.step _ _ _ ⟨1, hp3⟩ ⟨G.length + 1, hp4⟩
  let e56 := EvalsTo.trans C.fTM.step _ _ _ ⟨G.reverse.length + 1, hp5⟩ ⟨B.reverse.length + 1, hp6⟩
  let e78 := EvalsTo.trans C.fTM.step _ _ _ ⟨A.reverse.length + 1, hp7⟩ ⟨A.length + 1, hp8⟩
  rw [← hcfg8] at hpS
  rw [← hc9_eq, hcfg9] at hp9
  let eS9 := EvalsTo.trans C.fTM.step _ _ _ ⟨hMs.steps, hpS⟩ ⟨B'.length + 1, hp9⟩
  let eAll := EvalsTo.trans C.fTM.step _ _ _
    (EvalsTo.trans C.fTM.step _ _ _ e34 e56)
    (EvalsTo.trans C.fTM.step _ _ _ e78 eS9)
  refine ⟨⟨eAll, ?_⟩⟩
  dsimp only [eAll, e34, e56, e78, eS9, EvalsTo.trans]
  simp only [List.length_reverse]
  omega

theorem isPolyTime_foldlCtx {α β γ : Type}
    [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]
    {init : α → β} {step : (α × β) × γ → β}
    (hinit : IsPolyTime init) (hstep : IsPolyTime step)
    (B : Polynomial ℕ)
    (hB : ∀ (a : α) (done rem : List γ),
      (bitEncode (done.foldl (fun b g => step ((a, b), g)) (init a))).length ≤
        B.eval (bitEncode (a, done ++ rem)).length) :
    IsPolyTime (fun p : α × List γ => p.2.foldl (fun b g => step ((p.1, b), g)) (init p.1)) := by
  rcases hinit with ⟨Mi⟩
  rcases hstep with ⟨Ms⟩
  let C : FoldData := {
    tmI := Mi.tm
    tmS := Ms.tm
    inI := Mi.inputAlphabet
    outI := Mi.outputAlphabet
    inS := Ms.inputAlphabet
    outS := Ms.outputAlphabet
  }
  let polySIn : Polynomial ℕ := Polynomial.C 5 * Polynomial.X + Polynomial.C 2 * B + Polynomial.C 3
  let polyIter : Polynomial ℕ :=
    Polynomial.C 4 * Polynomial.X + Polynomial.C 2 * B + Polynomial.C 8 + Ms.time.comp polySIn
  let totalTime : Polynomial ℕ :=
    Polynomial.C 3 * Polynomial.X + Polynomial.C 2 * B + Polynomial.C 6 +
      Mi.time + Polynomial.X * polyIter
  have hout : ∀ p : α × List γ, Nonempty (TM2OutputsInTime C.fTM
      (List.map (Equiv.refl Bool).invFun ((BitstringEncoding.toEncoding (α := α × List γ)).encode p))
      (some (List.map (Equiv.refl Bool).invFun
        ((BitstringEncoding.toEncoding (α := β)).encode
          (p.2.foldl (fun b g => step ((p.1, b), g)) (init p.1)))))
      (totalTime.eval ((BitstringEncoding.toEncoding (α := α × List γ)).encode p).length)) :=
    fun ⟨a, gs⟩ => by
      let A : List Bool := bitEncode a
      let GS : List Bool := bitEncode gs
      let N : ℕ := (delimit A ++ GS).length
      let M : ℕ := B.eval N
      let fStep := fun (b : β) (g : γ) => step ((a, b), g)
      let res : β := gs.foldl fStep (init a)
      change Nonempty (TM2OutputsInTime C.fTM (List.map (Equiv.refl Bool).invFun (delimit A ++ GS))
        (some (List.map (Equiv.refl Bool).invFun (bitEncode res))) (totalTime.eval N))
      simp only [Equiv.refl, List.map_id]
      have hA_le : A.length ≤ N := by simp only [N, List.length_append, length_delimit]; omega
      have hGS_le : GS.length ≤ N := by simp only [N, List.length_append]; omega
      have hgs_len : gs.length ≤ N := le_trans (list_length_le_bitEncode_length gs) hGS_le
      let c0 := initList C.fTM (delimit A ++ GS)
      have hc0_eq : c0 = C.mkCfg (some (Sum.inl 0)) C.initVar c0.stk := rfl
      have hc0_in : c0.stk (Sum.inl 0) = delimit A ++ GS := by simp [c0, FoldData.fTM, initList]
      have hc0_other : ∀ k : C.FK, k ≠ Sum.inl 0 → c0.stk k = [] := by
        intro k hk; simp [c0, FoldData.fTM, initList, hk]
      obtain ⟨S₁, hp0, hS1_0, hS1_1, hS1_4, hS1_other⟩ := fold_p0 C A GS c0.stk hc0_in
      rw [hc0_other (Sum.inl 1) (by simp), List.append_nil] at hS1_1
      rw [hc0_other (Sum.inl 4) (by simp), List.append_nil] at hS1_4
      obtain ⟨S₂, hp1, hS2_4, hS2_ki0, hS2_other⟩ := fold_p1 C A.reverse S₁ hS1_4
      have hS1_ki0 : S₁ (Sum.inr (Sum.inl C.tmI.k₀)) = [] := by
        rw [hS1_other _ (by simp) (by simp) (by simp)]; exact hc0_other _ (by simp)
      rw [List.reverse_reverse, hS1_ki0, List.append_nil] at hS2_ki0
      have hMi_out : TM2OutputsInTime C.tmI (A.map C.inI.invFun)
          (some ((bitEncode (init a)).map C.outI.invFun)) (Mi.time.eval A.length) :=
        Mi.outputsFun a
      have hMi_le : hMi_out.steps ≤ Mi.time.eval N :=
        le_trans hMi_out.steps_le_m (poly_eval_mono Mi.time hA_le)
      have hcfg2 : C.mkCfg (some (Sum.inr (Sum.inl C.tmI.main))) C.initVar S₂ =
          C.embedI (Sum.inl 2) none C.tmS.initialState S₂ (initList C.tmI (A.map C.inI.invFun)) := by
        dsimp [FoldData.embedI, FoldData.mkCfg, FoldData.initVar, initList]
        congr 1; funext k; rcases k with (_ | ki | _)
        · rfl
        · by_cases hki0 : ki = C.tmI.k₀
          · subst hki0; simp [hS2_ki0]
          · simp only [FoldData.mergeI, hki0, ↓reduceDIte]
            rw [hS2_other _ (by simp) (by simp [hki0]),
              hS1_other _ (by simp) (by simp) (by simp), hc0_other _ (by simp)]
        · rfl
      have hpI := fold_sim_tmI C none C.tmS.initialState S₂ hMi_out.steps _ _ hMi_out.evals_in_steps
      let B₀ := bitEncode (init a)
      let c2 := C.embedI (Sum.inl 2) none C.tmS.initialState S₂
        (haltList C.tmI (B₀.map C.outI.invFun))
      have hc2_eq : c2 = C.mkCfg (some (Sum.inl 2)) C.initVar c2.stk := rfl
      have hc2_ki1 : c2.stk (Sum.inr (Sum.inl C.tmI.k₁)) = B₀.map C.outI.invFun := by
        dsimp [c2, FoldData.embedI]; simp [haltList]
      obtain ⟨S₃, hp2, hS3_ki1, hS3_2, hS3_other⟩ := fold_p2 C B₀ c2.stk hc2_ki1
      have hc2_2 : c2.stk (Sum.inl 2) = [] := by
        dsimp [c2, FoldData.embedI]
        rw [hS2_other _ (by simp) (by simp), hS1_other _ (by simp) (by simp) (by simp),
          hc0_other _ (by simp)]
      rw [hc2_2, List.append_nil] at hS3_2
      have hcfg3 : C.mkCfg (some (Sum.inl 3)) C.initVar S₃ = C.loopCfg A GS B₀ := by
        dsimp [FoldData.loopCfg, FoldData.mkCfg]
        congr 1; funext k; rcases k with (i | ki | ks)
        · fin_cases i
          · simp only [FoldData.loopStk]
            rw [hS3_other _ (by simp) (by simp)]
            dsimp [c2, FoldData.embedI]
            rw [hS2_other _ (by simp) (by simp)]; exact hS1_0
          · simp only [FoldData.loopStk]
            rw [hS3_other _ (by simp) (by simp)]
            dsimp [c2, FoldData.embedI]
            rw [hS2_other _ (by simp) (by simp)]; exact hS1_1
          · exact hS3_2
          · simp only [FoldData.loopStk]
            rw [hS3_other _ (by simp) (by simp)]
            dsimp [c2, FoldData.embedI]
            rw [hS2_other _ (by simp) (by simp), hS1_other _ (by simp) (by simp) (by simp),
              hc0_other _ (by simp)]
          · simp only [FoldData.loopStk]
            rw [hS3_other _ (by simp) (by simp)]
            dsimp [c2, FoldData.embedI]; exact hS2_4
        · simp only [FoldData.loopStk]
          by_cases hki1 : ki = C.tmI.k₁
          · subst hki1; exact hS3_ki1
          · rw [hS3_other _ (by simp [hki1]) (by simp)]
            dsimp [c2, FoldData.embedI, haltList]; simp [hki1]
        · simp only [FoldData.loopStk]
          rw [hS3_other _ (by simp) (by simp)]
          dsimp [c2, FoldData.embedI]
          rw [hS2_other _ (by simp) (by simp), hS1_other _ (by simp) (by simp) (by simp),
            hc0_other _ (by simp)]
      have hB0_le : B₀.length ≤ M := by
        have h1 := hB a [] gs
        rw [List.nil_append, List.foldl_nil] at h1
        exact h1
      let stepBound := 4 * N + 2 * M + 8 + Ms.time.eval (5 * N + 2 * M + 3)
      have hLoop : ∀ (rem done : List γ), done ++ rem = gs →
          Nonempty (EvalsToInTime C.fTM.step
            (C.loopCfg A (bitEncode rem) (bitEncode (done.foldl fStep (init a))))
            (some (C.loopCfg A [] (bitEncode res)))
            (rem.length * stepBound)) := by
        intro rem
        induction rem with
        | nil =>
          intro done hdone
          rw [List.append_nil] at hdone
          subst hdone
          simp only [bitEncode_nil, List.length_nil, zero_mul]
          exact ⟨EvalsToInTime.refl _ _⟩
        | cons g rem' ih =>
          intro done hdone
          let acc := done.foldl fStep (init a)
          let acc' := (done ++ [g]).foldl fStep (init a)
          have hacc' : acc' = step ((a, acc), g) := by
            simp [acc', acc, fStep]
          have hG_mem : g ∈ gs := by
            rw [← hdone]; exact List.mem_append_right _ List.mem_cons_self
          have hG_le : (bitEncode g).length ≤ N :=
            le_trans (elem_bitEncode_le_list_bitEncode hG_mem) hGS_le
          have hB_cur : (bitEncode acc).length ≤ M := by
            have h1 := hB a done (g :: rem')
            rw [hdone] at h1; exact h1
          have hdone' : (done ++ [g]) ++ rem' = gs := by
            rw [List.append_assoc, List.singleton_append]; exact hdone
          have hB_nxt : (bitEncode acc').length ≤ M := by
            have h1 := hB a (done ++ [g]) rem'
            rw [hdone'] at h1; exact h1
          have hMs_g : TM2OutputsInTime C.tmS
              ((delimit (delimit A ++ bitEncode acc) ++ bitEncode g).map C.inS.invFun)
              (some ((bitEncode acc').map C.outS.invFun))
              (Ms.time.eval (delimit (delimit A ++ bitEncode acc) ++ bitEncode g).length) := by
            rw [hacc']
            exact Ms.outputsFun ((a, acc), g)
          obtain ⟨hone⟩ := fold_one_iter C Ms.time N M A (bitEncode g) (bitEncode rem')
            (bitEncode acc) (bitEncode acc') hA_le hG_le hB_cur hB_nxt hMs_g
          rw [bitEncode_cons]
          obtain ⟨hrest⟩ := ih (done ++ [g]) hdone'
          have hcomb := EvalsToInTime.trans C.fTM.step _ _ _ _ _ hone hrest
          refine ⟨evalsInTime_mono hcomb ?_⟩
          have hmul : (g :: rem').length * stepBound = rem'.length * stepBound + stepBound := by
            rw [List.length_cons]; ring
          rw [hmul]
      obtain ⟨hLoop0⟩ := hLoop gs [] (List.nil_append gs)
      let B_fin := bitEncode res
      have hBfin_le : B_fin.length ≤ M := by
        have h1 := hB a gs []
        rw [List.append_nil] at h1; exact h1
      have hpEnd0 : (flip bind C.fTM.step)^[1] (some (C.loopCfg A [] B_fin)) =
          some (C.mkCfg (some (Sum.inl 10)) C.initVar (C.loopStk A [] B_fin)) := by
        rw [Function.iterate_one, flip_bind_some]
        change TM2.step C.fStmt ⟨some (Sum.inl 3), C.initVar, _⟩ = _
        simp [FoldData.fStmt, FoldData.loopStk]; rfl
      obtain ⟨S₁₀, hp10, hS10_1, hS10_other⟩ := fold_p10 C A.reverse (C.loopStk A [] B_fin) rfl
      have hS10_2 : S₁₀ (Sum.inl 2) = B_fin.reverse := by
        rw [hS10_other _ (by simp)]; rfl
      obtain ⟨S₁₁, hp11, hS11_2, hS11_0, hS11_other⟩ := fold_p11 C B_fin.reverse S₁₀ hS10_2
      have hS10_0 : S₁₀ (Sum.inl 0) = [] := by
        rw [hS10_other _ (by simp)]; rfl
      rw [List.reverse_reverse, hS10_0, List.append_nil] at hS11_0
      have hhalt : C.mkCfg none C.initVar S₁₁ = haltList C.fTM B_fin := by
        dsimp [FoldData.mkCfg, FoldData.initVar, haltList, FoldData.fTM]
        congr 1; funext k; rcases k with (i | ki | ks)
        · fin_cases i <;> dsimp only
          · simp [hS11_0]
          · rw [hS11_other _ (by simp) (by simp)]; exact hS10_1
          · exact hS11_2
          · rw [hS11_other _ (by simp) (by simp), hS10_other _ (by simp)]; rfl
          · rw [hS11_other _ (by simp) (by simp), hS10_other _ (by simp)]; rfl
        · rw [hS11_other _ (by simp) (by simp), hS10_other _ (by simp)]; rfl
        · rw [hS11_other _ (by simp) (by simp), hS10_other _ (by simp)]; rfl
      rw [← hc0_eq] at hp0
      rw [← hcfg2] at hpI
      rw [← hc2_eq, hcfg3] at hp2
      rw [hhalt] at hp11
      let eInit0 := EvalsTo.trans C.fTM.step _ _ _ ⟨A.length + 1, hp0⟩ ⟨A.reverse.length + 1, hp1⟩
      let eInit1 := EvalsTo.trans C.fTM.step _ _ _ ⟨hMi_out.steps, hpI⟩ ⟨B₀.length + 1, hp2⟩
      let eInit : EvalsToInTime C.fTM.step c0 (some (C.loopCfg A GS B₀))
          (2 * N + M + 3 + Mi.time.eval N) :=
        ⟨EvalsTo.trans C.fTM.step _ _ _ eInit0 eInit1, by
          dsimp only [eInit0, eInit1, EvalsTo.trans]
          simp only [List.length_reverse]; omega⟩
      let eEnd0 := EvalsTo.trans C.fTM.step _ _ _ ⟨1, hpEnd0⟩ ⟨A.reverse.length + 1, hp10⟩
      let eEnd : EvalsToInTime C.fTM.step (C.loopCfg A [] B_fin) (some (haltList C.fTM B_fin))
          (N + M + 3) :=
        ⟨EvalsTo.trans C.fTM.step _ _ _ eEnd0 ⟨B_fin.reverse.length + 1, hp11⟩,
          by dsimp only [eEnd0, EvalsTo.trans]; simp only [List.length_reverse]; omega⟩
      let eAll := EvalsToInTime.trans C.fTM.step _ _ _ _ _
        (EvalsToInTime.trans C.fTM.step _ _ _ _ _ eInit hLoop0) eEnd
      refine ⟨evalsInTime_mono eAll ?_⟩
      have hLoopBound : gs.length * stepBound ≤ N * polyIter.eval N := by
        refine Nat.mul_le_mul hgs_len ?_
        simp only [stepBound, polyIter, polySIn, M, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_comp]
        omega
      simp only [totalTime, M, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X]
      omega
  exact ⟨{
    tm := C.fTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := totalTime
    outputsFun := fun p => Classical.choice (hout p)
  }⟩

private lemma foldl_append_flatMap {γ δ : Type} (h : γ → List δ) (xs : List γ) (acc : List δ) :
    xs.foldl (fun b g => b ++ h g) acc = acc ++ xs.flatMap h := by
  induction xs generalizing acc with
  | nil => simp
  | cons g xs ih =>
    simp only [List.foldl_cons, List.flatMap_cons, ih, List.append_assoc]

theorem isPolyTime_flatMap {γ δ : Type} [BitstringEncoding γ] [BitstringEncoding δ]
    {h : γ → List δ} (hh : IsPolyTime h) :
    IsPolyTime (fun xs : List γ => xs.flatMap h) := by
  rcases hh with ⟨Mh⟩
  have hh' : IsPolyTime h := ⟨Mh⟩
  let Bh : ℕ := maxPushes Mh.tm
  let polyH : Polynomial ℕ := Polynomial.X + Mh.time * Polynomial.C Bh
  let B : Polynomial ℕ := Polynomial.X * polyH
  have hStep : IsPolyTime (fun p : (Bool × List δ) × γ => p.1.2 ++ h p.2) :=
    isPolyTime_comp
      (isPolyTime_pair
        (isPolyTime_comp isPolyTime_fst isPolyTime_snd)
        (isPolyTime_comp isPolyTime_snd hh'))
      isPolyTime_append
  have hFold : IsPolyTime
      (fun p : Bool × List γ => p.2.foldl (fun b g => b ++ h g) ([] : List δ)) := by
    refine isPolyTime_foldlCtx (isPolyTime_const []) hStep B ?_
    intro a done rem
    rw [foldl_append_flatMap, List.nil_append]
    let N := (bitEncode (a, done ++ rem)).length
    have hrem_le : (bitEncode (done ++ rem)).length ≤ N := by
      simp only [N, bitEncode_pair, List.length_append]; omega
    have hdone_len : done.length ≤ N := by
      have h1 := list_length_le_bitEncode_length (done ++ rem)
      rw [List.length_append] at h1; omega
    have helem : ∀ g ∈ done, (bitEncode (h g)).length ≤ polyH.eval N := by
      intro g hg
      have hg_mem : g ∈ done ++ rem := List.mem_append_left _ hg
      have hg_len : (bitEncode g).length ≤ N :=
        le_trans (elem_bitEncode_le_list_bitEncode hg_mem) hrem_le
      have hout := Mh.outputsFun g
      have h1 := evals_stk_length_le Mh.tm hout.steps _ _ hout.evals_in_steps Mh.tm.k₁
      rw [haltList_stk_k1, List.length_map] at h1
      have h0 := initList_stk_length_le Mh.tm
        ((bitEncode g).map Mh.inputAlphabet.invFun) Mh.tm.k₁
      rw [List.length_map] at h0
      have h2 : (bitEncode (h g)).length ≤ (bitEncode g).length + hout.steps * Bh :=
        le_trans h1 (Nat.add_le_add_right h0 _)
      have h3 : hout.steps ≤ Mh.time.eval N :=
        le_trans hout.steps_le_m (poly_eval_mono Mh.time hg_len)
      have h4 : hout.steps * Bh ≤ Mh.time.eval N * Bh := Nat.mul_le_mul_right Bh h3
      simp only [polyH, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_mul,
        Polynomial.eval_C]
      omega
    have hsum : ∀ sub : List γ, (∀ g ∈ sub, (bitEncode (h g)).length ≤ polyH.eval N) →
        (bitEncode (sub.flatMap h)).length ≤ sub.length * polyH.eval N := by
      intro sub hsub
      induction sub with
      | nil => simp [bitEncode_nil]
      | cons g sub ih =>
        rw [List.flatMap_cons, bitEncode_append, List.length_append, List.length_cons,
          Nat.succ_mul]
        have hg1 := hsub g List.mem_cons_self
        have hg2 := ih (fun x hx => hsub x (List.mem_cons_of_mem _ hx))
        omega
    have hbound := hsum done helem
    have hmul : done.length * polyH.eval N ≤ N * polyH.eval N :=
      Nat.mul_le_mul_right _ hdone_len
    simp only [B, Polynomial.eval_mul, Polynomial.eval_X]
    exact le_trans hbound hmul
  have hPair : IsPolyTime (fun xs : List γ => (false, xs)) :=
    isPolyTime_pair (isPolyTime_const false) isPolyTime_id
  have hComp := isPolyTime_comp hPair hFold
  have heq : (fun xs : List γ => xs.foldl (fun b g => b ++ h g) []) = (fun xs => xs.flatMap h) := by
    funext xs; rw [foldl_append_flatMap, List.nil_append]
  exact heq ▸ hComp

theorem isPolyTime_map {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {g : α → β} (hg : IsPolyTime g) :
    IsPolyTime (fun xs : List α => xs.map g) := by
  have h1 : IsPolyTime (fun xs : List α => xs.flatMap (fun a => [g a])) :=
    isPolyTime_flatMap (isPolyTime_comp hg isPolyTime_singleton)
  have heq : (fun xs : List α => xs.flatMap (fun a => [g a])) = List.map g := by
    funext xs; induction xs with
    | nil => rfl
    | cons a xs ih => simp [ih]
  exact heq ▸ h1

theorem isPolyTime_filter {α : Type} [BitstringEncoding α]
    {p : α → Bool} (hp : IsPolyTime p) :
    IsPolyTime (fun xs : List α => xs.filter p) := by
  have h1 : IsPolyTime (fun xs : List α => xs.flatMap (fun a => if p a then [a] else [])) :=
    isPolyTime_flatMap (isPolyTime_ite hp isPolyTime_singleton (isPolyTime_const []))
  have heq : (fun xs : List α => xs.flatMap (fun a => if p a then [a] else [])) = List.filter p := by
    funext xs; induction xs with
    | nil => rfl
    | cons a xs ih =>
      simp only [List.flatMap_cons, List.filter_cons, ih]
      cases p a <;> simp
  exact heq ▸ h1

private lemma foldl_append_mapPair {α β : Type} (a : α) (xs : List β) (acc : List (α × β)) :
    xs.foldl (fun b g => b ++ [(a, g)]) acc = acc ++ xs.map (fun g => (a, g)) := by
  induction xs generalizing acc with
  | nil => simp
  | cons g xs ih => simp only [List.foldl_cons, List.map_cons, ih, List.append_assoc,
      List.singleton_append]

theorem isPolyTime_distribRight {α β : Type} [BitstringEncoding α] [BitstringEncoding β] :
    IsPolyTime (fun p : α × List β => p.2.map (fun b => (p.1, b))) := by
  let B : Polynomial ℕ :=
    Polynomial.X * (Polynomial.C 6 * Polynomial.X + Polynomial.C 3)
  have hStep : IsPolyTime (fun q : (α × List (α × β)) × β => q.1.2 ++ [(q.1.1, q.2)]) :=
    isPolyTime_comp
      (isPolyTime_pair
        (isPolyTime_comp isPolyTime_fst isPolyTime_snd)
        (isPolyTime_comp
          (isPolyTime_pair (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_snd)
          isPolyTime_singleton))
      isPolyTime_append
  have hFold := isPolyTime_foldlCtx (isPolyTime_const ([] : List (α × β))) hStep B ?_
  · have heq : (fun p : α × List β => p.2.foldl (fun b g => b ++ [(p.1, g)]) []) =
        (fun p : α × List β => p.2.map (fun b => (p.1, b))) := by
      funext ⟨a, xs⟩; rw [foldl_append_mapPair, List.nil_append]
    exact heq ▸ hFold
  · intro a done rem
    rw [foldl_append_mapPair, List.nil_append]
    let N := (bitEncode (a, done ++ rem)).length
    have hA_le : (bitEncode a).length ≤ N := by
      simp only [N, bitEncode_pair, List.length_append, length_delimit]; omega
    have hrem_le : (bitEncode (done ++ rem)).length ≤ N := by
      simp only [N, bitEncode_pair, List.length_append]; omega
    have hdone_len : done.length ≤ N := by
      have h1 := list_length_le_bitEncode_length (done ++ rem)
      rw [List.length_append] at h1; omega
    have hsum : ∀ sub : List β, (∀ g ∈ sub, (bitEncode g).length ≤ N) →
        (bitEncode (sub.map (fun g => (a, g)))).length ≤ sub.length * (6 * N + 3) := by
      intro sub hsub
      induction sub with
      | nil => simp [bitEncode_nil]
      | cons g sub ih =>
        rw [List.map_cons, bitEncode_cons, List.length_append, length_delimit, bitEncode_pair,
          List.length_append, length_delimit]
        have hmul : (g :: sub).length * (6 * N + 3) = sub.length * (6 * N + 3) + (6 * N + 3) := by
          rw [List.length_cons]; ring
        rw [hmul]
        have hg1 := hsub g List.mem_cons_self
        have hg2 := ih (fun x hx => hsub x (List.mem_cons_of_mem _ hx))
        omega
    have hbound := hsum done (fun g hg =>
      le_trans (elem_bitEncode_le_list_bitEncode (List.mem_append_left _ hg)) hrem_le)
    have hmul : done.length * (6 * N + 3) ≤ N * (6 * N + 3) :=
      Nat.mul_le_mul_right _ hdone_len
    simp only [B, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]
    exact le_trans hbound hmul

def ofBitsLE : List Bool → ℕ
  | [] => 0
  | b :: bs => b.toNat + 2 * ofBitsLE bs

private lemma getLast?_cons_nonempty {α : Type*} (a : α) {l : List α} (hl : l ≠ []) :
    (a :: l).getLast? = l.getLast? := by
  cases l with
  | nil => contradiction
  | cons _ _ => rfl

lemma getLast?_ne_nil {α : Type*} {l : List α} {x : α} (h : l.getLast? = some x) :
    l ≠ [] := by
  intro h0; subst h0; cases h

lemma bitEncode_nat_eq (n : ℕ) : bitEncode n = encodeNat n := rfl

private lemma ofBitsLE_encodePosNum (p : PosNum) : ofBitsLE (encodePosNum p) = (p : ℕ) := by
  induction p with
  | one => rfl
  | bit0 q ih =>
    change 0 + 2 * ofBitsLE (encodePosNum q) = (q : ℕ) + (q : ℕ)
    omega
  | bit1 q ih =>
    change 1 + 2 * ofBitsLE (encodePosNum q) = (q : ℕ) + (q : ℕ) + 1
    omega

lemma ofBitsLE_encodeNat (n : ℕ) : ofBitsLE (encodeNat n) = n := by
  unfold encodeNat
  have hm : ((n : Num) : ℕ) = n := Num.to_of_nat n
  cases h : (n : Num) with
  | zero =>
    rw [h] at hm
    simpa [encodeNum, ofBitsLE] using hm
  | pos p =>
    rw [h] at hm
    simpa [encodeNum, ofBitsLE_encodePosNum] using hm

private lemma encodePosNum_getLast (p : PosNum) : (encodePosNum p).getLast? = some true := by
  induction p with
  | one => rfl
  | bit0 q ih =>
    rw [encodePosNum, getLast?_cons_nonempty _ (encodePosNum_nonempty q)]
    exact ih
  | bit1 q ih =>
    rw [encodePosNum, getLast?_cons_nonempty _ (encodePosNum_nonempty q)]
    exact ih

lemma encodeNat_canonical (n : ℕ) :
    encodeNat n = [] ∨ (encodeNat n).getLast? = some true := by
  unfold encodeNat
  cases (n : Num) with
  | zero => exact Or.inl rfl
  | pos p => exact Or.inr (encodePosNum_getLast p)

private lemma ofBitsLE_pos_of_getLast_true {bs : List Bool} (h : bs.getLast? = some true) :
    0 < ofBitsLE bs := by
  induction bs with
  | nil => cases h
  | cons b bs ih =>
    cases bs with
    | nil =>
      cases b
      · cases h
      · simp [ofBitsLE]
    | cons c cs =>
      have h1 := ih h
      rw [ofBitsLE]
      omega

private lemma tail_canonical {b : Bool} {bs : List Bool}
    (h : (b :: bs).getLast? = some true) : bs = [] ∨ bs.getLast? = some true := by
  cases bs with
  | nil => exact Or.inl rfl
  | cons c cs => exact Or.inr h

private lemma ofBitsLE_inj_canonical {xs ys : List Bool}
    (hx : xs = [] ∨ xs.getLast? = some true)
    (hy : ys = [] ∨ ys.getLast? = some true)
    (heq : ofBitsLE xs = ofBitsLE ys) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    rcases hy with rfl | hyl
    · rfl
    · exfalso
      have hpos := ofBitsLE_pos_of_getLast_true hyl
      change 0 = ofBitsLE ys at heq
      omega
  | cons a xs ih =>
    have hxl : (a :: xs).getLast? = some true := hx.resolve_left (List.cons_ne_nil _ _)
    rcases hy with rfl | hyl
    · exfalso
      have hpos := ofBitsLE_pos_of_getLast_true hxl
      change ofBitsLE (a :: xs) = 0 at heq
      omega
    · cases ys with
      | nil => cases hyl
      | cons b ys =>
        rw [ofBitsLE, ofBitsLE] at heq
        have hab : a = b := by cases a <;> cases b <;> simp at heq ⊢ <;> omega
        have hrest : ofBitsLE xs = ofBitsLE ys := by cases a <;> cases b <;> simp at heq <;> omega
        rw [hab, ih (tail_canonical hxl) (tail_canonical hyl) hrest]

private lemma encodeNat_eq_of_ofBitsLE {n : ℕ} {bs : List Bool}
    (hbs : bs = [] ∨ bs.getLast? = some true) (hval : ofBitsLE bs = n) :
    encodeNat n = bs :=
  ofBitsLE_inj_canonical (encodeNat_canonical n) hbs (by rw [ofBitsLE_encodeNat, hval])

lemma encodeNat_zero : encodeNat 0 = [] := rfl

private lemma encodeNat_ne_nil_of_pos {n : ℕ} (hn : n ≠ 0) : encodeNat n ≠ [] := by
  intro h
  have h0 := ofBitsLE_encodeNat n
  rw [h, ofBitsLE] at h0
  exact hn h0.symm

lemma ofBitsLE_lt_two_pow (bs : List Bool) : ofBitsLE bs < 2 ^ bs.length := by
  induction bs with
  | nil => simp [ofBitsLE]
  | cons b bs ih =>
    have hb : b.toNat ≤ 1 := by cases b <;> decide
    simp only [ofBitsLE, List.length_cons, Nat.pow_succ]
    omega

lemma two_pow_pred_le_of_getLast_true {bs : List Bool} (h : bs.getLast? = some true) :
    2 ^ (bs.length - 1) ≤ ofBitsLE bs := by
  induction bs with
  | nil => cases h
  | cons b bs ih =>
    cases bs with
    | nil =>
      cases b
      · cases h
      · simp [ofBitsLE]
    | cons c cs =>
      have h1 := ih h
      simp only [List.length_cons, Nat.add_sub_cancel, ofBitsLE] at h1 ⊢
      rw [Nat.pow_succ]
      omega

lemma encodeNat_length_le_of_lt_two_pow (n m : ℕ) (h : n < 2 ^ m) :
    (encodeNat n).length ≤ m := by
  rcases encodeNat_canonical n with h0 | hlast
  · rw [h0]; simp
  · have h1 := two_pow_pred_le_of_getLast_true hlast
    rw [ofBitsLE_encodeNat] at h1
    have hne : (encodeNat n).length ≠ 0 :=
      List.length_pos_iff.mpr (getLast?_ne_nil hlast) |> Nat.ne_of_gt
    have hlt : (encodeNat n).length - 1 < m :=
      (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (lt_of_le_of_lt h1 h)
    omega

private lemma ofBitsLE_replicate_false_append (k : ℕ) (bs : List Bool) :
    ofBitsLE (List.replicate k false ++ bs) = 2 ^ k * ofBitsLE bs := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [List.replicate_succ, List.cons_append, ofBitsLE, Bool.toNat_false, zero_add, ih,
      Nat.pow_succ]
    ring

private lemma getLast?_append_of_ne_nil {α : Type*} (xs : List α) {ys : List α} (hys : ys ≠ []) :
    (xs ++ ys).getLast? = ys.getLast? := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.cons_append, getLast?_cons_nonempty _ (List.append_ne_nil_of_right_ne_nil xs hys), ih]

private lemma encodeNat_pos_decomp {n : ℕ} (hn : n ≠ 0) :
    encodeNat n = List.replicate (padicValNat 2 n) false ++ encodeNat (n.divMaxPow 2) ∧
      ∃ tail, encodeNat (n.divMaxPow 2) = true :: tail := by
  let v := padicValNat 2 n
  let u := n.divMaxPow 2
  have hfac : 2 ^ v * u = n := Nat.pow_padicValNat_mul_divMaxPow 2 n
  have hu0 : u ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hfac; exact hn hfac.symm
  have hodd : ¬ 2 ∣ u := Nat.not_dvd_divMaxPow (by decide : 1 < 2) hn
  have hne : encodeNat u ≠ [] := encodeNat_ne_nil_of_pos hu0
  cases hEu : encodeNat u with
  | nil => exact absurd hEu hne
  | cons b tail =>
    have hb_val : b.toNat + 2 * ofBitsLE tail = u := by
      rw [← ofBitsLE, ← hEu, ofBitsLE_encodeNat]
    have hb_true : b = true := by
      cases b
      · exfalso; apply hodd; refine ⟨ofBitsLE tail, ?_⟩; simp at hb_val; omega
      · rfl
    subst hb_true
    have hulast : (true :: tail).getLast? = some true := by
      have h1 := (encodeNat_canonical u).resolve_left hne
      rwa [hEu] at h1
    refine ⟨?_, tail, rfl⟩
    apply encodeNat_eq_of_ofBitsLE
    · right
      rw [getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
      exact hulast
    · rw [ofBitsLE_replicate_false_append, ofBitsLE, hb_val]
      exact hfac

private lemma encodeNat_divMaxPow2 (n : ℕ) :
    encodeNat (n.divMaxPow 2) = (encodeNat n).dropWhile (!·) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [encodeNat_zero]
  · obtain ⟨hdec, tail, htail⟩ := encodeNat_pos_decomp hn
    rw [hdec, htail]
    induction (padicValNat 2 n) with
    | zero => rfl
    | succ k ih =>
      rw [List.replicate_succ, List.cons_append]
      dsimp only [List.dropWhile]
      exact ih

private lemma encodeNat_ones (m : ℕ) : encodeNat (2 ^ m - 1) = List.replicate m true := by
  apply encodeNat_eq_of_ofBitsLE
  · cases m with
    | zero => exact Or.inl rfl
    | succ k =>
      right
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [List.replicate_succ, getLast?_cons_nonempty _ (by simp)]
        exact ih
  · induction m with
    | zero => rfl
    | succ k ih =>
      rw [List.replicate_succ, ofBitsLE, Bool.toNat_true, ih, Nat.pow_succ]
      have hpos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
      omega

private def addBits : Bool → List Bool → List Bool → List Bool
  | false, [], [] => []
  | true, [], [] => [true]
  | c, x :: xs, [] => xor x c :: addBits (x && c) xs []
  | c, [], y :: ys => xor y c :: addBits (y && c) [] ys
  | c, x :: xs, y :: ys =>
    xor (xor x y) c :: addBits ((x && y) || (x && c) || (y && c)) xs ys

private lemma ofBitsLE_addBits (c : Bool) (xs ys : List Bool) :
    ofBitsLE (addBits c xs ys) = c.toNat + ofBitsLE xs + ofBitsLE ys := by
  induction xs generalizing c ys with
  | nil =>
    induction ys generalizing c with
    | nil => cases c <;> simp [addBits, ofBitsLE]
    | cons y ys ihy =>
      simp only [addBits, ofBitsLE, ihy]
      cases c <;> cases y <;> (simp; try omega)
  | cons x xs ihx =>
    cases ys with
    | nil =>
      simp only [addBits, ofBitsLE, ihx]
      cases c <;> cases x <;> (simp; try omega)
    | cons y ys =>
      simp only [addBits, ofBitsLE, ihx]
      cases c <;> cases x <;> cases y <;> (simp; try omega)

private lemma addBits_getLast_true (c : Bool) (xs ys : List Bool)
    (hne : c = true ∨ xs ≠ [] ∨ ys ≠ [])
    (hx : xs = [] ∨ xs.getLast? = some true)
    (hy : ys = [] ∨ ys.getLast? = some true) :
    (addBits c xs ys).getLast? = some true := by
  induction xs generalizing c ys with
  | nil =>
    induction ys generalizing c with
    | nil =>
      rcases hne with rfl | h | h
      · simp [addBits]
      · contradiction
      · contradiction
    | cons y ys ihy =>
      have hyl : (y :: ys).getLast? = some true := hy.resolve_left (List.cons_ne_nil _ _)
      cases ys with
      | nil =>
        have hy_true : y = true := by cases y; cases hyl; rfl
        subst hy_true
        cases c <;> simp [addBits]
      | cons y2 ys2 =>
        have hrec := ihy (y && c) (Or.inr (Or.inr (List.cons_ne_nil _ _))) (Or.inr hyl)
        rw [addBits, getLast?_cons_nonempty _ (getLast?_ne_nil hrec)]
        exact hrec
  | cons x xs ihx =>
    have hxl : (x :: xs).getLast? = some true := hx.resolve_left (List.cons_ne_nil _ _)
    cases ys with
    | nil =>
      cases xs with
      | nil =>
        have hx_true : x = true := by cases x; cases hxl; rfl
        subst hx_true
        cases c <;> simp [addBits]
      | cons x2 xs2 =>
        have hrec := ihx (x && c) [] (Or.inr (Or.inl (List.cons_ne_nil _ _)))
          (Or.inr hxl) (Or.inl rfl)
        rw [addBits, getLast?_cons_nonempty _ (getLast?_ne_nil hrec)]
        exact hrec
    | cons y ys =>
      have hyl : (y :: ys).getLast? = some true := hy.resolve_left (List.cons_ne_nil _ _)
      cases xs with
      | nil =>
        cases ys with
        | nil =>
          have hx_true : x = true := by cases x; cases hxl; rfl
          have hy_true : y = true := by cases y; cases hyl; rfl
          subst hx_true; subst hy_true
          cases c <;> simp [addBits]
        | cons y2 ys2 =>
          have hrec := ihx ((x && y) || (x && c) || (y && c)) (y2 :: ys2)
            (Or.inr (Or.inr (List.cons_ne_nil _ _))) (Or.inl rfl) (Or.inr hyl)
          rw [addBits, getLast?_cons_nonempty _ (getLast?_ne_nil hrec)]
          exact hrec
      | cons x2 xs2 =>
        have hrec := ihx ((x && y) || (x && c) || (y && c)) ys
          (Or.inr (Or.inl (List.cons_ne_nil _ _))) (Or.inr hxl) (tail_canonical hyl)
        rw [addBits, getLast?_cons_nonempty _ (getLast?_ne_nil hrec)]
        exact hrec

private lemma encodeNat_add (a b : ℕ) :
    encodeNat (a + b) = addBits false (encodeNat a) (encodeNat b) := by
  by_cases hab : a = 0 ∧ b = 0
  · rcases hab with ⟨rfl, rfl⟩; simp [encodeNat_zero, addBits]
  · have hne : false = true ∨ encodeNat a ≠ [] ∨ encodeNat b ≠ [] := by
      rcases eq_or_ne a 0 with rfl | ha
      · have hb : b ≠ 0 := fun hb => hab ⟨rfl, hb⟩
        exact Or.inr (Or.inr (encodeNat_ne_nil_of_pos hb))
      · exact Or.inr (Or.inl (encodeNat_ne_nil_of_pos ha))
    apply encodeNat_eq_of_ofBitsLE
    · exact Or.inr (addBits_getLast_true false _ _ hne
        (encodeNat_canonical a) (encodeNat_canonical b))
    · rw [ofBitsLE_addBits, Bool.toNat_false, zero_add, ofBitsLE_encodeNat, ofBitsLE_encodeNat]

private abbrev addNatTM : FinTM2 where
  K := Fin 3
  k₀ := 0
  k₁ := 0
  Γ _ := Bool
  Λ := Fin 4
  main := 0
  σ := Option Bool × Option Bool × Bool
  initialState := (none, none, false)
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m
    | 0 =>
      .pop 0 (fun v o => (o, v.2.1, v.2.2))
        (.branch (fun v => v.1.getD false)
          (.pop 0 (fun v o => (o, v.2.1, v.2.2))
            (.push 1 (fun v => v.1.getD false)
              (.load (fun _ => (none, none, false)) (.goto (fun _ => 0)))))
          (.load (fun _ => (none, none, false)) (.goto (fun _ => 1))))
    | 1 =>
      .pop 1 (fun v o => (o, v.2.1, v.2.2))
        (.branch (fun v => v.1.isSome)
          (.push 2 (fun v => v.1.getD false)
            (.load (fun _ => (none, none, false)) (.goto (fun _ => 1))))
          (.goto (fun _ => 2)))
    | 2 =>
      .pop 2 (fun v ox => (ox, v.2.1, v.2.2))
        (.pop 0 (fun v oy => (v.1, oy, v.2.2))
          (.branch (fun v => v.1.isSome || v.2.1.isSome)
            (.push 1 (fun v => xor (xor (v.1.getD false) (v.2.1.getD false)) v.2.2)
              (.load (fun v =>
                let x := v.1.getD false
                let y := v.2.1.getD false
                let c := v.2.2
                (none, none, (x && y) || (x && c) || (y && c)))
                (.goto (fun _ => 2))))
            (.branch (fun v => v.2.2)
              (.push 1 (fun _ => true)
                (.load (fun _ => (none, none, false)) (.goto (fun _ => 3))))
              (.load (fun _ => (none, none, false)) (.goto (fun _ => 3))))))
    | 3 =>
      .pop 1 (fun v o => (o, v.2.1, v.2.2))
        (.branch (fun v => v.1.isSome)
          (.push 0 (fun v => v.1.getD false)
            (.load (fun _ => (none, none, false)) (.goto (fun _ => 3))))
          .halt)

private abbrev mkAddCfg (l : Option (Fin 4)) (c : Bool) (s0 s1 s2 : List Bool) : addNatTM.Cfg :=
  ⟨l, (none, none, c), fun i => if i = 0 then s0 else if i = 1 then s1 else s2⟩

private lemma add_p0 (xs rest acc : List Bool) :
    (flip bind addNatTM.step)^[xs.length + 1]
      (some (mkAddCfg (some 0) false (delimit xs ++ rest) acc [])) =
      some (mkAddCfg (some 1) false rest (xs.reverse ++ acc) []) := by
  induction xs generalizing acc with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    change TM2.step addNatTM.m ⟨some 0, _, _⟩ = some ⟨some 1, _, _⟩
    simp only [addNatTM, delimit, List.singleton_append, TM2.step, TM2.stepAux, ↓reduceIte,
      List.head?_cons, Option.getD_some, Bool.cond_false, List.tail_cons, Option.some.injEq,
      TM2.Cfg.mk.injEq, true_and]
    funext i; fin_cases i <;> simp
  | cons b xs ih =>
    have hstep : addNatTM.step (mkAddCfg (some 0) false (delimit (b :: xs) ++ rest) acc []) =
        some (mkAddCfg (some 0) false (delimit xs ++ rest) (b :: acc) []) := by
      change TM2.step addNatTM.m ⟨some 0, _, _⟩ = some ⟨some 0, _, _⟩
      simp only [addNatTM, delimit, List.cons_append, TM2.step, TM2.stepAux, Function.update_self,
        ↓reduceIte, List.head?_cons, Option.getD_some, Bool.cond_true, List.tail_cons,
        Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih,
      List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma add_p1 (zs s0 acc : List Bool) :
    (flip bind addNatTM.step)^[zs.length + 1] (some (mkAddCfg (some 1) false s0 zs acc)) =
      some (mkAddCfg (some 2) false s0 [] (zs.reverse ++ acc)) := by
  induction zs generalizing acc with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    change TM2.step addNatTM.m ⟨some 1, _, _⟩ = some ⟨some 2, _, _⟩
    simp only [addNatTM, TM2.step, TM2.stepAux, show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte,
      List.head?_nil, Option.isSome_none, Bool.cond_false, List.tail_nil, List.reverse_nil,
      List.nil_append, Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
    funext i; fin_cases i <;> simp
  | cons b zs ih =>
    have hstep : addNatTM.step (mkAddCfg (some 1) false s0 (b :: zs) acc) =
        some (mkAddCfg (some 1) false s0 zs (b :: acc)) := by
      change TM2.step addNatTM.m ⟨some 1, _, _⟩ = some ⟨some 1, _, _⟩
      simp only [addNatTM, TM2.step, TM2.stepAux, show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte,
        List.head?_cons, Option.isSome_some, Bool.cond_true, List.tail_cons, Option.getD_some,
        Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih,
      List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma add_p2 (c : Bool) (xs ys acc : List Bool) :
    (flip bind addNatTM.step)^[max xs.length ys.length + 1]
      (some (mkAddCfg (some 2) c ys acc xs)) =
      some (mkAddCfg (some 3) false [] ((addBits c xs ys).reverse ++ acc) []) := by
  induction xs generalizing c ys acc with
  | nil =>
    induction ys generalizing c acc with
    | nil =>
      rw [List.length_nil, max_self, zero_add, Function.iterate_one, flip_bind_some]
      cases c <;>
        (change TM2.step addNatTM.m ⟨some 2, _, _⟩ = some ⟨some 3, _, _⟩
         simp [addNatTM, addBits, TM2.step, TM2.stepAux]
         funext i; fin_cases i <;> simp)
    | cons y ys ihy =>
      have hstep : addNatTM.step (mkAddCfg (some 2) c (y :: ys) acc []) =
          some (mkAddCfg (some 2) (y && c) ys (xor y c :: acc) []) := by
        change TM2.step addNatTM.m ⟨some 2, _, _⟩ = some ⟨some 2, _, _⟩
        simp [addNatTM, TM2.step, TM2.stepAux]
        funext i; fin_cases i <;> simp
      rw [List.length_nil, List.length_cons, Nat.zero_max, Function.iterate_succ_apply,
        flip_bind_some, hstep]
      have hrec := ihy (y && c) (xor y c :: acc)
      rw [List.length_nil, Nat.zero_max] at hrec
      rw [hrec, addBits, List.reverse_cons, List.append_assoc, List.singleton_append]
  | cons x xs ihx =>
    cases ys with
    | nil =>
      have hstep : addNatTM.step (mkAddCfg (some 2) c [] acc (x :: xs)) =
          some (mkAddCfg (some 2) (x && c) [] (xor x c :: acc) xs) := by
        change TM2.step addNatTM.m ⟨some 2, _, _⟩ = some ⟨some 2, _, _⟩
        simp [addNatTM, TM2.step, TM2.stepAux]
        funext i; fin_cases i <;> simp
      rw [List.length_cons, List.length_nil, Nat.max_zero, Function.iterate_succ_apply,
        flip_bind_some, hstep]
      have hrec := ihx (x && c) [] (xor x c :: acc)
      rw [List.length_nil, Nat.max_zero] at hrec
      rw [hrec, addBits, List.reverse_cons, List.append_assoc, List.singleton_append]
    | cons y ys =>
      have hstep : addNatTM.step (mkAddCfg (some 2) c (y :: ys) acc (x :: xs)) =
          some (mkAddCfg (some 2) ((x && y) || (x && c) || (y && c)) ys
            (xor (xor x y) c :: acc) xs) := by
        change TM2.step addNatTM.m ⟨some 2, _, _⟩ = some ⟨some 2, _, _⟩
        simp [addNatTM, TM2.step, TM2.stepAux]
        funext i; fin_cases i <;> simp
      rw [List.length_cons, List.length_cons, Nat.succ_max_succ, Function.iterate_succ_apply,
        flip_bind_some, hstep, ihx, addBits, List.reverse_cons, List.append_assoc,
        List.singleton_append]

private lemma add_p3 (zs acc : List Bool) :
    (flip bind addNatTM.step)^[zs.length + 1] (some (mkAddCfg (some 3) false acc zs [])) =
      some (mkAddCfg none false (zs.reverse ++ acc) [] []) := by
  induction zs generalizing acc with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    change TM2.step addNatTM.m ⟨some 3, _, _⟩ = some ⟨none, _, _⟩
    simp only [addNatTM, TM2.step, TM2.stepAux, show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte,
      List.head?_nil, Option.isSome_none, Bool.cond_false, List.tail_nil, List.reverse_nil,
      List.nil_append, Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
    funext i; fin_cases i <;> simp
  | cons b zs ih =>
    have hstep : addNatTM.step (mkAddCfg (some 3) false acc (b :: zs) []) =
        some (mkAddCfg (some 3) false (b :: acc) zs []) := by
      change TM2.step addNatTM.m ⟨some 3, _, _⟩ = some ⟨some 3, _, _⟩
      simp only [addNatTM, TM2.step, TM2.stepAux, show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte,
        List.head?_cons, Option.isSome_some, Bool.cond_true, List.tail_cons, Option.getD_some,
        Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih,
      List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma addBits_length_le (c : Bool) (xs ys : List Bool) :
    (addBits c xs ys).length ≤ max xs.length ys.length + 1 := by
  induction xs generalizing c ys with
  | nil =>
    induction ys generalizing c with
    | nil => cases c <;> simp [addBits]
    | cons y ys ihy =>
      have h1 := ihy (y && c)
      simp only [addBits, List.length_nil, List.length_cons, Nat.zero_max] at h1 ⊢
      omega
  | cons x xs ihx =>
    cases ys with
    | nil =>
      have h1 := ihx (x && c) []
      simp only [addBits, List.length_cons, List.length_nil, Nat.max_zero] at h1 ⊢
      omega
    | cons y ys =>
      have h1 := ihx ((x && y) || (x && c) || (y && c)) ys
      simp only [addBits, List.length_cons, Nat.succ_max_succ]
      omega

theorem isPolyTime_addNat : IsPolyTime (fun p : ℕ × ℕ => p.1 + p.2) := by
  refine ⟨{
    tm := addNatTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.C 4 * Polynomial.X + Polynomial.C 5
    outputsFun := fun ⟨a, b⟩ => ?_
  }⟩
  let A := encodeNat a
  let B := encodeNat b
  let S := addBits false A B
  change TM2OutputsInTime addNatTM (List.map (Equiv.refl Bool).invFun (delimit A ++ B))
    (some (List.map (Equiv.refl Bool).invFun (encodeNat (a + b))))
    ((Polynomial.C 4 * Polynomial.X + Polynomial.C 5).eval (delimit A ++ B).length)
  rw [encodeNat_add]
  simp only [Equiv.refl, List.map_id]
  have hinit : initList addNatTM (delimit A ++ B) = mkAddCfg (some 0) false (delimit A ++ B) [] [] := by
    dsimp [initList, mkAddCfg, addNatTM]; congr 1; funext i; fin_cases i <;> rfl
  have hhalt : mkAddCfg none false S [] [] = haltList addNatTM S := by
    dsimp [haltList, mkAddCfg, addNatTM]; congr 1; funext i; fin_cases i <;> rfl
  have hp0 := add_p0 A B []
  rw [List.append_nil, ← hinit] at hp0
  have hp1 := add_p1 A.reverse B []
  rw [List.reverse_reverse, List.append_nil] at hp1
  have hp2 := add_p2 false A B []
  rw [List.append_nil] at hp2
  have hp3 := add_p3 S.reverse []
  rw [List.reverse_reverse, List.append_nil, hhalt] at hp3
  let e01 := EvalsTo.trans addNatTM.step _ _ _
    ⟨A.length + 1, hp0⟩ ⟨A.reverse.length + 1, hp1⟩
  let e23 := EvalsTo.trans addNatTM.step _ _ _
    ⟨max A.length B.length + 1, hp2⟩ ⟨S.reverse.length + 1, hp3⟩
  let eAll := EvalsTo.trans addNatTM.step _ _ _ e01 e23
  refine ⟨eAll, ?_⟩
  dsimp only [eAll, e01, e23, EvalsTo.trans]
  have hSlen : S.length ≤ max A.length B.length + 1 := addBits_length_le false A B
  simp only [List.length_reverse, List.length_append, length_delimit, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  omega

private abbrev bitsMSBTM : FinTM2 where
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
        (.push 1 (fun _ => false)
          (.push 1 (fun v => v.getD false)
            (.push 1 (fun _ => true)
              (.load (fun _ => none) (.goto (fun _ => ()))))))
        .halt)

private abbrev mkMSB (l : Option Unit) (s0 s1 : List Bool) : bitsMSBTM.Cfg :=
  ⟨l, none, fun i => if i = 0 then s0 else s1⟩

private lemma msb_eval (xs : List Bool) (acc : List Bool) :
    (flip bind bitsMSBTM.step)^[xs.length + 1] (some (mkMSB (some ()) xs acc)) =
      some (mkMSB none [] (bitEncode xs.reverse ++ acc)) := by
  induction xs generalizing acc with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    change TM2.step bitsMSBTM.m ⟨some (), none, _⟩ = some ⟨none, none, _⟩
    simp only [bitsMSBTM, TM2.step, TM2.stepAux, ↓reduceIte, List.head?_nil, Option.isSome_none,
      Bool.cond_false, List.tail_nil, List.reverse_nil, bitEncode_nil, List.nil_append,
      Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
    funext i; fin_cases i <;> simp
  | cons b xs ih =>
    have hstep : bitsMSBTM.step (mkMSB (some ()) (b :: xs) acc) =
        some (mkMSB (some ()) xs ([true, b, false] ++ acc)) := by
      change TM2.step bitsMSBTM.m ⟨some (), none, _⟩ = some ⟨some (), none, _⟩
      simp only [bitsMSBTM, TM2.step, TM2.stepAux, ↓reduceIte, List.head?_cons, Option.isSome_some,
        Bool.cond_true, List.tail_cons, Option.getD_some, List.cons_append, List.nil_append,
        Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih,
      List.reverse_cons, bitEncode_append, List.append_assoc, bitEncode_singleton]
    rfl

theorem isPolyTime_bitsMSB : IsPolyTime (fun n : ℕ => (encodeNat n).reverse) := by
  refine ⟨{
    tm := bitsMSBTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + Polynomial.C 1
    outputsFun := fun n => ?_
  }⟩
  let X := encodeNat n
  change TM2OutputsInTime bitsMSBTM (List.map (Equiv.refl Bool).invFun X)
    (some (List.map (Equiv.refl Bool).invFun (bitEncode X.reverse)))
    ((Polynomial.X + Polynomial.C 1).eval X.length)
  simp only [Equiv.refl, List.map_id]
  have hinit : initList bitsMSBTM X = mkMSB (some ()) X [] := rfl
  have hhalt : mkMSB none [] (bitEncode X.reverse) = haltList bitsMSBTM (bitEncode X.reverse) := by
    dsimp [haltList, mkMSB, bitsMSBTM]; congr 1; funext i; fin_cases i <;> rfl
  have hp := msb_eval X []
  rw [List.append_nil, hhalt] at hp
  refine ⟨⟨X.length + 1, by rw [hinit]; exact hp⟩, ?_⟩
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
  omega

private def ofBitsMSB (bs : List Bool) : ℕ :=
  bs.foldl (fun q bit => 2 * q + bit.toNat) 0

private lemma foldl_horner_mul (a : ℕ) (bs : List Bool) (q : ℕ) :
    bs.foldl (fun acc bit => (acc + acc) + (if bit then a else 0)) (a * q) =
      a * bs.foldl (fun r bit => 2 * r + bit.toNat) q := by
  induction bs generalizing q with
  | nil => rfl
  | cons bit bs ih =>
    simp only [List.foldl_cons]
    have hstep : (a * q + a * q) + (if bit then a else 0) = a * (2 * q + bit.toNat) := by
      cases bit <;> simp <;> ring
    rw [hstep, ih]

private lemma ofBitsMSB_reverse (bs : List Bool) : ofBitsMSB bs.reverse = ofBitsLE bs := by
  unfold ofBitsMSB
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil, ih, ofBitsLE]
    omega

private lemma ofBitsMSB_lt_two_pow (bs : List Bool) : ofBitsMSB bs < 2 ^ bs.length := by
  unfold ofBitsMSB
  have hgen : ∀ (xs : List Bool) (q : ℕ), q < 2 ^ 0 →
      xs.foldl (fun r bit => 2 * r + bit.toNat) q < 2 ^ xs.length := by
    intro xs
    have haux : ∀ (ys : List Bool) (k q : ℕ), q < 2 ^ k →
        ys.foldl (fun r bit => 2 * r + bit.toNat) q < 2 ^ (k + ys.length) := by
      intro ys
      induction ys with
      | nil => intro k q hq; simpa using hq
      | cons b ys ih =>
        intro k q hq
        simp only [List.foldl_cons, List.length_cons]
        have hb : b.toNat ≤ 1 := by cases b <;> decide
        have hq' : 2 * q + b.toNat < 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
        have hrec := ih (k + 1) (2 * q + b.toNat) hq'
        have heq : k + 1 + ys.length = k + (ys.length + 1) := by omega
        rwa [heq] at hrec
    intro q hq
    simpa using haux xs 0 q hq
  exact hgen bs 0 (by decide)

theorem isPolyTime_mulNat : IsPolyTime (fun p : ℕ × ℕ => p.1 * p.2) := by
  have hAcc2 : IsPolyTime (fun q : (ℕ × ℕ) × Bool => q.1.2 + q.1.2) :=
    isPolyTime_comp
      (isPolyTime_pair
        (isPolyTime_comp isPolyTime_fst isPolyTime_snd)
        (isPolyTime_comp isPolyTime_fst isPolyTime_snd))
      isPolyTime_addNat
  have hAddA : IsPolyTime (fun q : (ℕ × ℕ) × Bool => if q.2 then q.1.1 else 0) :=
    isPolyTime_ite isPolyTime_snd
      (isPolyTime_comp isPolyTime_fst isPolyTime_fst)
      (isPolyTime_const 0)
  have hStep : IsPolyTime
      (fun q : (ℕ × ℕ) × Bool => (q.1.2 + q.1.2) + (if q.2 then q.1.1 else 0)) :=
    isPolyTime_comp (isPolyTime_pair hAcc2 hAddA) isPolyTime_addNat
  have hFold : IsPolyTime (fun p : ℕ × List Bool =>
      p.2.foldl (fun acc bit => (acc + acc) + (if bit then p.1 else 0)) 0) := by
    refine isPolyTime_foldlCtx (isPolyTime_const 0) hStep Polynomial.X ?_
    intro a done rem
    let N := (bitEncode (a, done ++ rem)).length
    have hval : done.foldl (fun acc bit => (acc + acc) + (if bit then a else 0)) 0 =
        a * ofBitsMSB done := by
      simpa [ofBitsMSB] using foldl_horner_mul a done 0
    rw [hval, bitEncode_nat_eq]
    apply encodeNat_length_le_of_lt_two_pow
    simp only [Polynomial.eval_X]
    have ha : a < 2 ^ (encodeNat a).length := by
      have h1 := ofBitsLE_lt_two_pow (encodeNat a)
      rwa [ofBitsLE_encodeNat] at h1
    have hd : ofBitsMSB done < 2 ^ done.length := ofBitsMSB_lt_two_pow done
    have hmul : a * ofBitsMSB done < 2 ^ ((encodeNat a).length + done.length) := by
      rw [Nat.pow_add]
      exact Nat.mul_lt_mul'' ha hd
    have hlen : (encodeNat a).length + done.length ≤ N := by
      have h1 := list_length_le_bitEncode_length (done ++ rem)
      rw [List.length_append] at h1
      simp only [N, bitEncode_pair, bitEncode_nat_eq, List.length_append, length_delimit]
      omega
    exact lt_of_lt_of_le hmul (Nat.pow_le_pow_right (by decide : 0 < 2) hlen)
  have hMSB2 := isPolyTime_comp (isPolyTime_snd (α := ℕ) (β := ℕ)) isPolyTime_bitsMSB
  have hPrep : IsPolyTime (fun p : ℕ × ℕ => (p.1, (encodeNat p.2).reverse)) :=
    isPolyTime_pair isPolyTime_fst hMSB2
  have hComp := isPolyTime_comp hPrep hFold
  have heq : (fun p : ℕ × ℕ =>
      ((encodeNat p.2).reverse).foldl (fun acc bit => (acc + acc) + (if bit then p.1 else 0)) 0) =
      (fun p : ℕ × ℕ => p.1 * p.2) := by
    funext ⟨a, b⟩
    have h1 := foldl_horner_mul a (encodeNat b).reverse 0
    rw [Nat.mul_zero] at h1
    rw [h1, show (encodeNat b).reverse.foldl (fun r bit => 2 * r + bit.toNat) 0 =
      ofBitsMSB (encodeNat b).reverse from rfl, ofBitsMSB_reverse, ofBitsLE_encodeNat]
  exact heq ▸ hComp

private def leBits : Bool → List Bool → List Bool → Bool
  | res, [], [] => res
  | res, x :: xs, [] => leBits (if x == false then res else false) xs []
  | res, [], y :: ys => leBits (if false == y then res else y) [] ys
  | res, x :: xs, y :: ys => leBits (if x == y then res else y) xs ys

private lemma leBits_spec (xs ys : List Bool) :
    leBits true xs ys = decide (ofBitsLE xs ≤ ofBitsLE ys) ∧
      leBits false xs ys = decide (ofBitsLE xs < ofBitsLE ys) := by
  induction xs generalizing ys with
  | nil =>
    induction ys with
    | nil => simp [leBits, ofBitsLE]
    | cons y ys ihy =>
      obtain ⟨ht, hf⟩ := ihy
      cases y
      · rw [leBits, leBits]; change leBits true [] ys = _ ∧ leBits false [] ys = _; rw [ht, hf]
        dsimp only [ofBitsLE, Bool.toNat, cond]
        exact ⟨decide_eq_decide.mpr (by omega), decide_eq_decide.mpr (by omega)⟩
      · rw [leBits, leBits]; change leBits true [] ys = _ ∧ leBits true [] ys = _; rw [ht]
        dsimp only [ofBitsLE, Bool.toNat, cond]
        exact ⟨decide_eq_decide.mpr (by omega), decide_eq_decide.mpr (by omega)⟩
  | cons x xs ihx =>
    cases ys with
    | nil =>
      obtain ⟨ht, hf⟩ := ihx []
      cases x
      · rw [leBits, leBits]; change leBits true xs [] = _ ∧ leBits false xs [] = _; rw [ht, hf]
        dsimp only [ofBitsLE, Bool.toNat, cond]
        exact ⟨decide_eq_decide.mpr (by omega), decide_eq_decide.mpr (by omega)⟩
      · rw [leBits, leBits]; change leBits false xs [] = _ ∧ leBits false xs [] = _; rw [hf]
        dsimp only [ofBitsLE, Bool.toNat, cond]
        exact ⟨decide_eq_decide.mpr (by omega), decide_eq_decide.mpr (by omega)⟩
    | cons y ys =>
      obtain ⟨ht, hf⟩ := ihx ys
      cases x <;> cases y
      · rw [leBits, leBits]; change leBits true xs ys = _ ∧ leBits false xs ys = _; rw [ht, hf]
        dsimp only [ofBitsLE, Bool.toNat, cond]
        exact ⟨decide_eq_decide.mpr (by omega), decide_eq_decide.mpr (by omega)⟩
      · rw [leBits, leBits]; change leBits true xs ys = _ ∧ leBits true xs ys = _; rw [ht]
        dsimp only [ofBitsLE, Bool.toNat, cond]
        exact ⟨decide_eq_decide.mpr (by omega), decide_eq_decide.mpr (by omega)⟩
      · rw [leBits, leBits]; change leBits false xs ys = _ ∧ leBits false xs ys = _; rw [hf]
        dsimp only [ofBitsLE, Bool.toNat, cond]
        exact ⟨decide_eq_decide.mpr (by omega), decide_eq_decide.mpr (by omega)⟩
      · rw [leBits, leBits]; change leBits true xs ys = _ ∧ leBits false xs ys = _; rw [ht, hf]
        dsimp only [ofBitsLE, Bool.toNat, cond]
        exact ⟨decide_eq_decide.mpr (by omega), decide_eq_decide.mpr (by omega)⟩

private abbrev leNatTM : FinTM2 where
  K := Fin 3
  k₀ := 0
  k₁ := 0
  Γ _ := Bool
  Λ := Fin 3
  main := 0
  σ := Option Bool × Option Bool × Bool
  initialState := (none, none, true)
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m
    | 0 =>
      .pop 0 (fun v o => (o, v.2.1, v.2.2))
        (.branch (fun v => v.1.getD false)
          (.pop 0 (fun v o => (o, v.2.1, v.2.2))
            (.push 1 (fun v => v.1.getD false)
              (.load (fun _ => (none, none, true)) (.goto (fun _ => 0)))))
          (.load (fun _ => (none, none, true)) (.goto (fun _ => 1))))
    | 1 =>
      .pop 1 (fun v o => (o, v.2.1, v.2.2))
        (.branch (fun v => v.1.isSome)
          (.push 2 (fun v => v.1.getD false)
            (.load (fun _ => (none, none, true)) (.goto (fun _ => 1))))
          (.goto (fun _ => 2)))
    | 2 =>
      .pop 2 (fun v ox => (ox, v.2.1, v.2.2))
        (.pop 0 (fun v oy => (v.1, oy, v.2.2))
          (.branch (fun v => v.1.isSome || v.2.1.isSome)
            (.load (fun v =>
              let x := v.1.getD false
              let y := v.2.1.getD false
              (none, none, if x == y then v.2.2 else y))
              (.goto (fun _ => 2)))
            (.push 0 (fun v => v.2.2)
              (.load (fun _ => (none, none, true)) .halt))))

private abbrev mkLeCfg (l : Option (Fin 3)) (res : Bool) (s0 s1 s2 : List Bool) : leNatTM.Cfg :=
  ⟨l, (none, none, res), fun i => if i = 0 then s0 else if i = 1 then s1 else s2⟩

private lemma le_p0 (xs rest acc : List Bool) :
    (flip bind leNatTM.step)^[xs.length + 1]
      (some (mkLeCfg (some 0) true (delimit xs ++ rest) acc [])) =
      some (mkLeCfg (some 1) true rest (xs.reverse ++ acc) []) := by
  induction xs generalizing acc with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    change TM2.step leNatTM.m ⟨some 0, _, _⟩ = some ⟨some 1, _, _⟩
    simp only [leNatTM, delimit, List.singleton_append, TM2.step, TM2.stepAux, ↓reduceIte,
      List.head?_cons, Option.getD_some, Bool.cond_false, List.tail_cons, Option.some.injEq,
      TM2.Cfg.mk.injEq, true_and]
    funext i; fin_cases i <;> simp
  | cons b xs ih =>
    have hstep : leNatTM.step (mkLeCfg (some 0) true (delimit (b :: xs) ++ rest) acc []) =
        some (mkLeCfg (some 0) true (delimit xs ++ rest) (b :: acc) []) := by
      change TM2.step leNatTM.m ⟨some 0, _, _⟩ = some ⟨some 0, _, _⟩
      simp only [leNatTM, delimit, List.cons_append, TM2.step, TM2.stepAux, Function.update_self,
        ↓reduceIte, List.head?_cons, Option.getD_some, Bool.cond_true, List.tail_cons,
        Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih,
      List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma le_p1 (zs s0 acc : List Bool) :
    (flip bind leNatTM.step)^[zs.length + 1] (some (mkLeCfg (some 1) true s0 zs acc)) =
      some (mkLeCfg (some 2) true s0 [] (zs.reverse ++ acc)) := by
  induction zs generalizing acc with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    change TM2.step leNatTM.m ⟨some 1, _, _⟩ = some ⟨some 2, _, _⟩
    simp only [leNatTM, TM2.step, TM2.stepAux, show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte,
      List.head?_nil, Option.isSome_none, Bool.cond_false, List.tail_nil, List.reverse_nil,
      List.nil_append, Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
    funext i; fin_cases i <;> simp
  | cons b zs ih =>
    have hstep : leNatTM.step (mkLeCfg (some 1) true s0 (b :: zs) acc) =
        some (mkLeCfg (some 1) true s0 zs (b :: acc)) := by
      change TM2.step leNatTM.m ⟨some 1, _, _⟩ = some ⟨some 1, _, _⟩
      simp only [leNatTM, TM2.step, TM2.stepAux, show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte,
        List.head?_cons, Option.isSome_some, Bool.cond_true, List.tail_cons, Option.getD_some,
        Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih,
      List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma le_p2 (res : Bool) (xs ys : List Bool) :
    (flip bind leNatTM.step)^[max xs.length ys.length + 1]
      (some (mkLeCfg (some 2) res ys [] xs)) =
      some (mkLeCfg none true [leBits res xs ys] [] []) := by
  induction xs generalizing res ys with
  | nil =>
    induction ys generalizing res with
    | nil =>
      rw [List.length_nil, max_self, zero_add, Function.iterate_one, flip_bind_some]
      change TM2.step leNatTM.m ⟨some 2, _, _⟩ = some ⟨none, _, _⟩
      simp [leNatTM, leBits, TM2.step, TM2.stepAux]
      funext i; fin_cases i <;> simp
    | cons y ys ihy =>
      have hstep : leNatTM.step (mkLeCfg (some 2) res (y :: ys) [] []) =
          some (mkLeCfg (some 2) (if false == y then res else y) ys [] []) := by
        change TM2.step leNatTM.m ⟨some 2, _, _⟩ = some ⟨some 2, _, _⟩
        simp [leNatTM, TM2.step, TM2.stepAux]
        funext i; fin_cases i <;> simp
      rw [List.length_nil, List.length_cons, Nat.zero_max, Function.iterate_succ_apply,
        flip_bind_some, hstep]
      have hrec := ihy (if false == y then res else y)
      rw [List.length_nil, Nat.zero_max] at hrec
      rw [hrec, leBits]
  | cons x xs ihx =>
    cases ys with
    | nil =>
      have hstep : leNatTM.step (mkLeCfg (some 2) res [] [] (x :: xs)) =
          some (mkLeCfg (some 2) (if x == false then res else false) [] [] xs) := by
        change TM2.step leNatTM.m ⟨some 2, _, _⟩ = some ⟨some 2, _, _⟩
        simp [leNatTM, TM2.step, TM2.stepAux]
        funext i; fin_cases i <;> simp
      rw [List.length_cons, List.length_nil, Nat.max_zero, Function.iterate_succ_apply,
        flip_bind_some, hstep]
      have hrec := ihx (if x == false then res else false) []
      rw [List.length_nil, Nat.max_zero] at hrec
      rw [hrec, leBits]
    | cons y ys =>
      have hstep : leNatTM.step (mkLeCfg (some 2) res (y :: ys) [] (x :: xs)) =
          some (mkLeCfg (some 2) (if x == y then res else y) ys [] xs) := by
        change TM2.step leNatTM.m ⟨some 2, _, _⟩ = some ⟨some 2, _, _⟩
        simp [leNatTM, TM2.step, TM2.stepAux]
        funext i; fin_cases i <;> simp
      rw [List.length_cons, List.length_cons, Nat.succ_max_succ, Function.iterate_succ_apply,
        flip_bind_some, hstep, ihx, leBits]

theorem isPolyTime_leNat : IsPolyTime (fun p : ℕ × ℕ => decide (p.1 ≤ p.2)) := by
  refine ⟨{
    tm := leNatTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.C 3 * Polynomial.X + Polynomial.C 3
    outputsFun := fun ⟨a, b⟩ => ?_
  }⟩
  let A := encodeNat a
  let B := encodeNat b
  change TM2OutputsInTime leNatTM (List.map (Equiv.refl Bool).invFun (delimit A ++ B))
    (some (List.map (Equiv.refl Bool).invFun [decide (a ≤ b)]))
    ((Polynomial.C 3 * Polynomial.X + Polynomial.C 3).eval (delimit A ++ B).length)
  simp only [Equiv.refl, List.map_id]
  have hspec : leBits true A B = decide (a ≤ b) := by
    rw [(leBits_spec A B).1, ofBitsLE_encodeNat, ofBitsLE_encodeNat]
  rw [← hspec]
  have hinit : initList leNatTM (delimit A ++ B) = mkLeCfg (some 0) true (delimit A ++ B) [] [] := by
    dsimp [initList, mkLeCfg, leNatTM]; congr 1; funext i; fin_cases i <;> rfl
  have hhalt : mkLeCfg none true [leBits true A B] [] [] = haltList leNatTM [leBits true A B] := by
    dsimp [haltList, mkLeCfg, leNatTM]; congr 1; funext i; fin_cases i <;> rfl
  have hp0 := le_p0 A B []
  rw [List.append_nil, ← hinit] at hp0
  have hp1 := le_p1 A.reverse B []
  rw [List.reverse_reverse, List.append_nil] at hp1
  have hp2 := le_p2 true A B
  rw [hhalt] at hp2
  let e01 := EvalsTo.trans leNatTM.step _ _ _ ⟨A.length + 1, hp0⟩ ⟨A.reverse.length + 1, hp1⟩
  let eAll := EvalsTo.trans leNatTM.step _ _ _ e01 ⟨max A.length B.length + 1, hp2⟩
  refine ⟨eAll, ?_⟩
  dsimp only [eAll, e01, EvalsTo.trans]
  simp only [List.length_reverse, List.length_append, length_delimit, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  omega

private lemma foldl_add_eq_sum (xs : List ℕ) (acc : ℕ) :
    xs.foldl (· + ·) acc = acc + xs.sum := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.sum_cons, ih]
    omega

theorem isPolyTime_listSum : IsPolyTime (fun xs : List ℕ => xs.sum) := by
  let B : Polynomial ℕ := Polynomial.C 2 * Polynomial.X
  have hStep : IsPolyTime (fun q : (Bool × ℕ) × ℕ => q.1.2 + q.2) :=
    isPolyTime_comp
      (isPolyTime_pair (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_snd)
      isPolyTime_addNat
  have hFold : IsPolyTime (fun p : Bool × List ℕ => p.2.foldl (· + ·) 0) := by
    refine isPolyTime_foldlCtx (isPolyTime_const 0) hStep B ?_
    intro a done rem
    rw [foldl_add_eq_sum, zero_add, bitEncode_nat_eq]
    let N := (bitEncode (a, done ++ rem)).length
    apply encodeNat_length_le_of_lt_two_pow
    simp only [B, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    have hrem_le : (bitEncode (done ++ rem)).length ≤ N := by
      simp only [N, bitEncode_pair, List.length_append]; omega
    have hdone_len : done.length ≤ N := by
      have h1 := list_length_le_bitEncode_length (done ++ rem)
      rw [List.length_append] at h1; omega
    have hsum_le : ∀ sub : List ℕ, (∀ g ∈ sub, g < 2 ^ N) → sub.sum ≤ sub.length * 2 ^ N := by
      intro sub hsub
      induction sub with
      | nil => simp
      | cons g sub ih =>
        rw [List.sum_cons, List.length_cons, Nat.succ_mul]
        have hg1 := hsub g List.mem_cons_self
        have hg2 := ih (fun x hx => hsub x (List.mem_cons_of_mem _ hx))
        omega
    have helem : ∀ g ∈ done, g < 2 ^ N := by
      intro g hg
      have hg_len : (encodeNat g).length ≤ N :=
        le_trans (elem_bitEncode_le_list_bitEncode (List.mem_append_left _ hg)) hrem_le
      have hg_lt := ofBitsLE_lt_two_pow (encodeNat g)
      rw [ofBitsLE_encodeNat] at hg_lt
      exact lt_of_lt_of_le hg_lt (Nat.pow_le_pow_right (by decide : 0 < 2) hg_len)
    have h1 : done.sum ≤ done.length * 2 ^ N := hsum_le done helem
    have h2 : done.length < 2 ^ N := lt_of_le_of_lt hdone_len Nat.lt_two_pow_self
    have h3 : done.length * 2 ^ N < 2 ^ N * 2 ^ N :=
      Nat.mul_lt_mul_of_pos_right h2 (Nat.pow_pos (by decide : 0 < 2))
    rw [show 2 * N = N + N by omega, Nat.pow_add]
    exact lt_of_le_of_lt h1 h3
  have hPair : IsPolyTime (fun xs : List ℕ => (false, xs)) :=
    isPolyTime_pair (isPolyTime_const false) isPolyTime_id
  have hComp := isPolyTime_comp hPair hFold
  have heq : (fun xs : List ℕ => xs.foldl (· + ·) 0) = List.sum := by
    funext xs; rw [foldl_add_eq_sum, zero_add]
  exact heq ▸ hComp

theorem isPolyTime_listLength {α : Type} [BitstringEncoding α] :
    IsPolyTime (fun xs : List α => xs.length) := by
  have h1 : IsPolyTime (fun xs : List α => (xs.map (fun _ => (1 : ℕ))).sum) :=
    isPolyTime_comp (isPolyTime_map (isPolyTime_const (1 : ℕ))) isPolyTime_listSum
  have heq : (fun xs : List α => (xs.map (fun _ => (1 : ℕ))).sum) = List.length := by
    funext xs
    induction xs with
    | nil => rfl
    | cons _ xs ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; omega
  exact heq ▸ h1

private def unaryBlocks : ℕ → List Bool
  | 0 => []
  | m + 1 => true :: true :: false :: unaryBlocks m

private lemma bitEncode_replicate_true (m : ℕ) :
    bitEncode (List.replicate m true) = unaryBlocks m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.replicate_succ, bitEncode_cons, ih]
    rfl

private abbrev unarySuccTM : FinTM2 where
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
        (.push 1 (fun _ => false)
          (.push 1 (fun _ => true)
            (.push 1 (fun _ => true)
              (.load (fun _ => none) (.goto (fun _ => ()))))))
        (.push 1 (fun _ => false)
          (.push 1 (fun _ => true)
            (.push 1 (fun _ => true)
              (.load (fun _ => none) .halt)))))

private abbrev mkUSCfg (l : Option Unit) (s0 s1 : List Bool) : unarySuccTM.Cfg :=
  ⟨l, none, fun i => if i = 0 then s0 else s1⟩

private lemma unarySucc_eval (xs : List Bool) (k : ℕ) :
    (flip bind unarySuccTM.step)^[xs.length + 1] (some (mkUSCfg (some ()) xs (unaryBlocks k))) =
      some (mkUSCfg none [] (unaryBlocks (xs.length + 1 + k))) := by
  induction xs generalizing k with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    change TM2.step unarySuccTM.m ⟨some (), none, _⟩ = some ⟨none, none, _⟩
    simp only [unarySuccTM, TM2.step, TM2.stepAux, ↓reduceIte, List.head?_nil, Option.isSome_none,
      Bool.cond_false, List.tail_nil, Nat.add_comm 1 k, unaryBlocks, Option.some.injEq,
      TM2.Cfg.mk.injEq, true_and]
    funext i; fin_cases i <;> simp
  | cons b xs ih =>
    have hstep : unarySuccTM.step (mkUSCfg (some ()) (b :: xs) (unaryBlocks k)) =
        some (mkUSCfg (some ()) xs (unaryBlocks (k + 1))) := by
      change TM2.step unarySuccTM.m ⟨some (), none, _⟩ = some ⟨some (), none, _⟩
      simp only [unarySuccTM, TM2.step, TM2.stepAux, ↓reduceIte, List.head?_cons,
        Option.isSome_some, Bool.cond_true, List.tail_cons, unaryBlocks, Option.some.injEq,
        TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih (k + 1)]
    have heq : xs.length + 1 + (k + 1) = xs.length + 1 + 1 + k := by omega
    rw [heq]

theorem isPolyTime_unaryBitLenSucc {α : Type} [BitstringEncoding α] :
    IsPolyTime (fun x : α => List.replicate ((bitEncode x).length + 1) true) := by
  refine ⟨{
    tm := unarySuccTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + Polynomial.C 1
    outputsFun := fun x => ?_
  }⟩
  let L := bitEncode x
  change TM2OutputsInTime unarySuccTM (List.map (Equiv.refl Bool).invFun L)
    (some (List.map (Equiv.refl Bool).invFun (bitEncode (List.replicate (L.length + 1) true))))
    ((Polynomial.X + Polynomial.C 1).eval L.length)
  rw [bitEncode_replicate_true]
  simp only [Equiv.refl, List.map_id]
  have hinit : initList unarySuccTM L = mkUSCfg (some ()) L (unaryBlocks 0) := rfl
  have hhalt : mkUSCfg none [] (unaryBlocks (L.length + 1)) =
      haltList unarySuccTM (unaryBlocks (L.length + 1)) := by
    dsimp [haltList, mkUSCfg, unarySuccTM]; congr 1; funext i; fin_cases i <;> rfl
  have hp := unarySucc_eval L 0
  rw [Nat.add_zero, ← hinit, hhalt] at hp
  refine ⟨⟨L.length + 1, hp⟩, ?_⟩
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
  omega

private lemma encodeNat_two_pow (m : ℕ) :
    encodeNat (2 ^ m) = List.replicate m false ++ [true] := by
  apply encodeNat_eq_of_ofBitsLE
  · right
    rw [getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
    rfl
  · rw [ofBitsLE_replicate_false_append, ofBitsLE, ofBitsLE, Bool.toNat_true, mul_zero, add_zero,
      mul_one]

private abbrev pow2LenTM : FinTM2 where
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
    | 0 => .push 1 (fun _ => true) (.goto (fun _ => 1))
    | 1 =>
      .pop 0 (fun _ o => o)
        (.branch (fun v => v.isSome)
          (.pop 0 (fun _ _ => none)
            (.pop 0 (fun _ _ => none)
              (.push 1 (fun _ => false) (.goto (fun _ => 1)))))
          .halt)

private abbrev mkPow2Cfg (l : Option (Fin 2)) (s0 s1 : List Bool) : pow2LenTM.Cfg :=
  ⟨l, none, fun i => if i = 0 then s0 else s1⟩

private lemma pow2Len_p1 (us : List Bool) (k : ℕ) :
    (flip bind pow2LenTM.step)^[us.length + 1]
      (some (mkPow2Cfg (some 1) (bitEncode us) (List.replicate k false ++ [true]))) =
      some (mkPow2Cfg none [] (List.replicate (us.length + k) false ++ [true])) := by
  induction us generalizing k with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    change TM2.step pow2LenTM.m ⟨some 1, none, _⟩ = some ⟨none, none, _⟩
    simp only [pow2LenTM, bitEncode_nil, TM2.step, TM2.stepAux, ↓reduceIte, List.head?_nil,
      Option.isSome_none, Bool.cond_false, List.tail_nil, Option.some.injEq, TM2.Cfg.mk.injEq,
      true_and]
    funext i; fin_cases i <;> simp
  | cons b us ih =>
    have hstep : pow2LenTM.step
        (mkPow2Cfg (some 1) (bitEncode (b :: us)) (List.replicate k false ++ [true])) =
        some (mkPow2Cfg (some 1) (bitEncode us) (List.replicate (k + 1) false ++ [true])) := by
      change TM2.step pow2LenTM.m ⟨some 1, none, _⟩ = some ⟨some 1, none, _⟩
      have hcons : bitEncode (b :: us) = true :: b :: false :: bitEncode us := rfl
      rw [hcons]
      simp only [pow2LenTM, TM2.step, TM2.stepAux, Function.update_self, ↓reduceIte,
        List.head?_cons, Option.isSome_some, Bool.cond_true, List.tail_cons, List.replicate_succ,
        List.cons_append, Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih (k + 1)]
    have heq : us.length + (k + 1) = us.length + 1 + k := by omega
    rw [heq]

theorem isPolyTime_pow2Len : IsPolyTime (fun us : List Bool => 2 ^ us.length) := by
  refine ⟨{
    tm := pow2LenTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + Polynomial.C 2
    outputsFun := fun us => ?_
  }⟩
  let U := bitEncode us
  change TM2OutputsInTime pow2LenTM (List.map (Equiv.refl Bool).invFun U)
    (some (List.map (Equiv.refl Bool).invFun (encodeNat (2 ^ us.length))))
    ((Polynomial.X + Polynomial.C 2).eval U.length)
  rw [encodeNat_two_pow]
  simp only [Equiv.refl, List.map_id]
  have hp0 : (flip bind pow2LenTM.step)^[1] (some (initList pow2LenTM U)) =
      some (mkPow2Cfg (some 1) U (List.replicate 0 false ++ [true])) := by
    rw [Function.iterate_one, flip_bind_some]
    change TM2.step pow2LenTM.m (initList pow2LenTM U) = _
    simp [pow2LenTM, initList, TM2.step, TM2.stepAux]
    dsimp [mkPow2Cfg]; congr 1; congr 1; funext i; fin_cases i <;> simp
  have hp1 := pow2Len_p1 us 0
  have hhalt : mkPow2Cfg none [] (List.replicate us.length false ++ [true]) =
      haltList pow2LenTM (List.replicate us.length false ++ [true]) := by
    dsimp [haltList, mkPow2Cfg, pow2LenTM]; congr 1; funext i; fin_cases i <;> rfl
  simp only [add_zero] at hp1
  rw [hhalt] at hp1
  let eAll := EvalsTo.trans pow2LenTM.step _ _ _ ⟨1, hp0⟩ ⟨us.length + 1, hp1⟩
  refine ⟨eAll, ?_⟩
  dsimp only [eAll, EvalsTo.trans]
  have hlen : us.length ≤ U.length := list_length_le_bitEncode_length us
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
  omega

private lemma replicate_flatMap_replicate (a b : ℕ) :
    (List.replicate a true).flatMap (fun _ => List.replicate b true) =
      List.replicate (a * b) true := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [List.replicate_succ, List.flatMap_cons, ih, ← List.replicate_add, Nat.succ_mul,
      Nat.add_comm]

theorem isPolyTime_unaryPowSucc {α : Type} [BitstringEncoding α] (d : ℕ) :
    IsPolyTime (fun x : α => List.replicate (((bitEncode x).length + 1) ^ (d + 1)) true) := by
  induction d with
  | zero =>
    simpa only [zero_add, pow_one] using (isPolyTime_unaryBitLenSucc (α := α))
  | succ d ih =>
    have hBase : IsPolyTime (fun x : α => List.replicate ((bitEncode x).length + 1) true) :=
      isPolyTime_unaryBitLenSucc
    have hMul := isPolyTime_comp
      (isPolyTime_comp (isPolyTime_pair ih hBase) isPolyTime_distribRight)
      (isPolyTime_flatMap isPolyTime_fst)
    have heq : (fun x : α =>
        ((List.replicate ((bitEncode x).length + 1) true).map (fun b =>
          (List.replicate (((bitEncode x).length + 1) ^ (d + 1)) true, b))).flatMap Prod.fst) =
        (fun x : α => List.replicate (((bitEncode x).length + 1) ^ (d + 2)) true) := by
      funext x
      rw [List.flatMap_map, replicate_flatMap_replicate]
      congr 1; ring
    exact heq ▸ hMul

theorem isPolyTime_pow2BitLenPow {α : Type} [BitstringEncoding α] (d : ℕ) :
    IsPolyTime (fun x : α => 2 ^ (((bitEncode x).length + 1) ^ (d + 1))) := by
  have h1 := isPolyTime_comp (isPolyTime_unaryPowSucc (α := α) d) isPolyTime_pow2Len
  have heq : (fun x : α =>
      2 ^ (List.replicate (((bitEncode x).length + 1) ^ (d + 1)) true).length) =
      (fun x : α => 2 ^ (((bitEncode x).length + 1) ^ (d + 1))) := by
    funext x; rw [List.length_replicate]
  exact heq ▸ h1

def revPows : ℕ → List ℕ
  | 0 => []
  | k + 1 => 2 ^ k :: revPows k

private lemma foldl_build_revPows (bs : List Bool) :
    bs.foldl (fun st _ => (st.1 + st.1, [st.1] ++ st.2)) ((1 : ℕ), ([] : List ℕ)) =
      (2 ^ bs.length, revPows bs.length) := by
  induction bs using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs b ih =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, ih, List.length_append,
      List.length_singleton, revPows, List.singleton_append, Nat.pow_succ]
    congr 1
    omega

private lemma bitEncode_revPows_len (k N : ℕ) (hk : k ≤ N) :
    (bitEncode (revPows k)).length ≤ k * (2 * N + 3) := by
  induction k with
  | zero => simp [revPows, bitEncode_nil]
  | succ k ih =>
    rw [revPows, bitEncode_cons, List.length_append, length_delimit, bitEncode_nat_eq,
      encodeNat_two_pow, List.length_append, List.length_replicate, List.length_singleton,
      Nat.succ_mul]
    have h1 := ih (by omega)
    nlinarith

theorem isPolyTime_powersDesc : IsPolyTime (fun n : ℕ => revPows (encodeNat n).length) := by
  let B : Polynomial ℕ :=
    (Polynomial.X + Polynomial.C 1) * (Polynomial.C 2 * Polynomial.X + Polynomial.C 3)
  have hDouble : IsPolyTime (fun q : (Bool × (ℕ × List ℕ)) × Bool => q.1.2.1 + q.1.2.1) :=
    isPolyTime_comp
      (isPolyTime_pair
        (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_fst)
        (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_fst))
      isPolyTime_addNat
  have hCons : IsPolyTime (fun q : (Bool × (ℕ × List ℕ)) × Bool => [q.1.2.1] ++ q.1.2.2) :=
    isPolyTime_comp
      (isPolyTime_pair
        (isPolyTime_comp
          (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_fst)
          isPolyTime_singleton)
        (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_snd))
      isPolyTime_append
  have hStep := isPolyTime_pair hDouble hCons
  have hFold : IsPolyTime (fun p : Bool × List Bool =>
      p.2.foldl (fun st _ => (st.1 + st.1, [st.1] ++ st.2)) ((1 : ℕ), ([] : List ℕ))) := by
    refine isPolyTime_foldlCtx (isPolyTime_const ((1 : ℕ), ([] : List ℕ))) hStep B ?_
    intro a done rem
    let N := (bitEncode (a, done ++ rem)).length
    rw [foldl_build_revPows, bitEncode_pair, List.length_append, length_delimit, bitEncode_nat_eq,
      encodeNat_two_pow, List.length_append, List.length_replicate, List.length_singleton]
    have hdone_len : done.length ≤ N := by
      have h1 := list_length_le_bitEncode_length (done ++ rem)
      rw [List.length_append] at h1
      have h2 : (bitEncode (done ++ rem)).length ≤ N := by
        simp only [N, bitEncode_pair, List.length_append]; omega
      omega
    have hrev := bitEncode_revPows_len done.length N hdone_len
    have hmul : done.length * (2 * N + 3) ≤ N * (2 * N + 3) :=
      Nat.mul_le_mul_right _ hdone_len
    simp only [B, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]
    nlinarith
  have hPrep : IsPolyTime (fun n : ℕ => (false, (encodeNat n).reverse)) :=
    isPolyTime_pair (isPolyTime_const false) isPolyTime_bitsMSB
  have hComp := isPolyTime_comp (isPolyTime_comp hPrep hFold) isPolyTime_snd
  have heq : (fun n : ℕ =>
      (((encodeNat n).reverse).foldl (fun st _ => (st.1 + st.1, [st.1] ++ st.2))
        ((1 : ℕ), ([] : List ℕ))).2) =
      (fun n : ℕ => revPows (encodeNat n).length) := by
    funext n
    rw [foldl_build_revPows, List.length_reverse]
  exact heq ▸ hComp


theorem tm2CompPoly {α β γ : Type} {ea : α → List Bool} {eb : β → List Bool} {ec : γ → List Bool}
    {f : α → β} {g : β → γ}
    (hf : Nonempty (TM2ComputableInPolyTime ea eb f))
    (hg : Nonempty (TM2ComputableInPolyTime eb ec g)) :
    Nonempty (TM2ComputableInPolyTime ea ec (fun x => g (f x))) := by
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
      (List.map Mf.inputAlphabet.invFun (ea x))
      (some (List.map Mg.outputAlphabet.invFun (ec (g (f x)))))
      (totalTime.eval (ea x).length)) := fun x => by
    let L : List Bool := ea x
    let Y : List Bool := eb (f x)
    let Z : List Bool := ec (g (f x))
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
    let e0 : EvalsTo C.cTM.step (initList C.cTM (L.map Mf.inputAlphabet.invFun)) (some c1) :=
      ⟨hMf_out.steps, by rw [hinit_eq]; exact hp0⟩
    let e1 : EvalsTo C.cTM.step c1
        (some (C.mkCfg (some (Sum.inr (Sum.inr C.tmG.main))) C.initVar S₂)) :=
      EvalsTo.trans C.cTM.step _ _ _
        ⟨Y.length + 1, by rw [hc1_eq]; exact hp1⟩
        ⟨Y.reverse.length + 1, hp2⟩
    let e2 : EvalsTo C.cTM.step (C.mkCfg (some (Sum.inr (Sum.inr C.tmG.main))) C.initVar S₂)
        (some (haltList C.cTM (Z.map Mg.outputAlphabet.invFun))) :=
      ⟨hMg_out.steps, by rw [hcfg3_eq, ← hhalt_eq]; exact hp3⟩
    let eAll := EvalsTo.trans C.cTM.step _ _ _ e0 (EvalsTo.trans C.cTM.step _ _ _ e1 e2)
    refine ⟨⟨eAll, ?_⟩⟩
    dsimp only [eAll, e0, e1, e2, EvalsTo.trans]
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

end PolyTimeLib

namespace PolyTimeRatLib

open LocalBitstring LocalBitstring.BitstringEncoding LocalBitstring.ComplexityTheory
open Computability Turing StateTransition BigOperators
open PolyTimeLib

theorem isPolyTime_of_bitEncode_eq_cod {α β γ : Type}
    [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]
    {f : α → β} {g : α → γ} (hg : IsPolyTime g)
    (h : ∀ a, bitEncode (f a) = bitEncode (g a)) : IsPolyTime f := by
  rcases hg with ⟨M⟩
  refine ⟨{
    tm := M.tm
    inputAlphabet := M.inputAlphabet
    outputAlphabet := M.outputAlphabet
    time := M.time
    outputsFun := fun a => ?_
  }⟩
  have hout := M.outputsFun a
  change TM2OutputsInTime M.tm ((bitEncode a).map M.inputAlphabet.invFun)
    (some ((bitEncode (f a)).map M.outputAlphabet.invFun)) (M.time.eval (bitEncode a).length)
  rw [h a]
  exact hout

theorem isPolyTime_of_bitEncode_eq_dom {α δ β : Type}
    [BitstringEncoding α] [BitstringEncoding δ] [BitstringEncoding β]
    {f : α → β} {g : δ → β} {enc : α → δ} (hg : IsPolyTime g)
    (he : ∀ a, bitEncode (enc a) = bitEncode a) (hf : ∀ a, f a = g (enc a)) :
    IsPolyTime f := by
  rcases hg with ⟨M⟩
  refine ⟨{
    tm := M.tm
    inputAlphabet := M.inputAlphabet
    outputAlphabet := M.outputAlphabet
    time := M.time
    outputsFun := fun a => ?_
  }⟩
  have hout := M.outputsFun (enc a)
  change TM2OutputsInTime M.tm ((bitEncode a).map M.inputAlphabet.invFun)
    (some ((bitEncode (f a)).map M.outputAlphabet.invFun)) (M.time.eval (bitEncode a).length)
  rw [← he a, hf a]
  exact hout

theorem isPolyTime_mapCtx {α β γ : Type}
    [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]
    {f : α → List β} {g : α × β → γ}
    (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun x => (f x).map fun b => g (x, b)) := by
  have h1 : IsPolyTime (fun x => (x, f x)) := isPolyTime_pair isPolyTime_id hf
  have h2 : IsPolyTime (fun x => (f x).map fun b => (x, b)) :=
    isPolyTime_comp h1 isPolyTime_distribRight
  have h3 : IsPolyTime (fun x => ((f x).map fun b => (x, b)).map g) :=
    isPolyTime_comp h2 (isPolyTime_map hg)
  have heq : (fun x => ((f x).map fun b => (x, b)).map g) =
      (fun x => (f x).map fun b => g (x, b)) := by
    funext x; simp
  exact heq ▸ h3

theorem isPolyTime_flatMapCtx {α β γ : Type}
    [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]
    {f : α → List β} {h : α × β → List γ}
    (hf : IsPolyTime f) (hh : IsPolyTime h) :
    IsPolyTime (fun x => (f x).flatMap fun b => h (x, b)) := by
  have h1 : IsPolyTime (fun x => (x, f x)) := isPolyTime_pair isPolyTime_id hf
  have h2 : IsPolyTime (fun x => (f x).map fun b => (x, b)) :=
    isPolyTime_comp h1 isPolyTime_distribRight
  have h3 : IsPolyTime (fun x => ((f x).map fun b => (x, b)).flatMap h) :=
    isPolyTime_comp h2 (isPolyTime_flatMap hh)
  have heq : (fun x => ((f x).map fun b => (x, b)).flatMap h) =
      (fun x => (f x).flatMap fun b => h (x, b)) := by
    funext x; simp [List.flatMap_map]
  exact heq ▸ h3

theorem isPolyTime_not : IsPolyTime (fun b : Bool => !b) := by
  have h1 : IsPolyTime (fun b : Bool => if b then false else true) :=
    isPolyTime_ite isPolyTime_id (isPolyTime_const false) (isPolyTime_const true)
  have heq : (fun b : Bool => if b then false else true) = (fun b : Bool => !b) := by
    funext b; cases b <;> rfl
  exact heq ▸ h1

theorem isPolyTime_and : IsPolyTime (fun p : Bool × Bool => p.1 && p.2) := by
  have h1 : IsPolyTime (fun p : Bool × Bool => if p.1 then p.2 else false) :=
    isPolyTime_ite isPolyTime_fst isPolyTime_snd (isPolyTime_const false)
  have heq : (fun p : Bool × Bool => if p.1 then p.2 else false) = (fun p : Bool × Bool => p.1 && p.2) := by
    funext ⟨a, b⟩; cases a <;> rfl
  exact heq ▸ h1

theorem isPolyTime_or : IsPolyTime (fun p : Bool × Bool => p.1 || p.2) := by
  have h1 : IsPolyTime (fun p : Bool × Bool => if p.1 then true else p.2) :=
    isPolyTime_ite isPolyTime_fst (isPolyTime_const true) isPolyTime_snd
  have heq : (fun p : Bool × Bool => if p.1 then true else p.2) = (fun p : Bool × Bool => p.1 || p.2) := by
    funext ⟨a, b⟩; cases a <;> rfl
  exact heq ▸ h1

theorem isPolyTime_eqNat : IsPolyTime (fun p : ℕ × ℕ => decide (p.1 = p.2)) := by
  have h1 : IsPolyTime (fun p : ℕ × ℕ => decide (p.1 ≤ p.2) && decide (p.2 ≤ p.1)) :=
    isPolyTime_comp
      (isPolyTime_pair isPolyTime_leNat
        (isPolyTime_comp (isPolyTime_pair isPolyTime_snd isPolyTime_fst) isPolyTime_leNat))
      isPolyTime_and
  have heq : (fun p : ℕ × ℕ => decide (p.1 ≤ p.2) && decide (p.2 ≤ p.1)) =
      (fun p : ℕ × ℕ => decide (p.1 = p.2)) := by
    funext ⟨a, b⟩
    by_cases hab : a = b
    · subst hab; simp
    · simp only [hab, decide_false]
      by_cases hle : a ≤ b
      · have hgt : ¬ (b ≤ a) := fun hba => hab (Nat.le_antisymm hle hba)
        simp [hle, hgt]
      · simp [hle]
  exact heq ▸ h1

lemma encodeNat_length_mono {m n : ℕ} (h : m ≤ n) :
    (encodeNat m).length ≤ (encodeNat n).length := by
  rcases encodeNat_canonical m with hm0 | hmlast
  · rw [hm0]; simp
  · have h1 := two_pow_pred_le_of_getLast_true hmlast
    rw [ofBitsLE_encodeNat] at h1
    have h2 := ofBitsLE_lt_two_pow (encodeNat n)
    rw [ofBitsLE_encodeNat] at h2
    have hne : (encodeNat m).length ≠ 0 :=
      Nat.ne_of_gt (List.length_pos_iff.mpr (getLast?_ne_nil hmlast))
    have hlt : (encodeNat m).length - 1 < (encodeNat n).length :=
      (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (lt_of_le_of_lt (le_trans h1 h) h2)
    omega

private def subStep (ab : ℕ × ℕ) (r p : ℕ) : ℕ :=
  if decide (ab.2 + (r + p) ≤ ab.1) then r + p else r

private lemma foldl_subStep_le (ab : ℕ × ℕ) (xs : List ℕ) (r : ℕ) (hr : r ≤ ab.1) :
    xs.foldl (subStep ab) r ≤ ab.1 := by
  induction xs generalizing r with
  | nil => exact hr
  | cons p xs ih =>
    simp only [List.foldl_cons]
    apply ih
    dsimp only [subStep]
    by_cases h : ab.2 + (r + p) ≤ ab.1 <;> simp [h, hr]; omega

private lemma foldl_subStep_gt (ab : ℕ × ℕ) (xs : List ℕ) (hgt : ab.1 < ab.2) :
    xs.foldl (subStep ab) 0 = 0 := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    simp only [List.foldl_cons, subStep]
    have hnot : ¬ (ab.2 + (0 + p) ≤ ab.1) := by omega
    simp only [Nat.zero_add]
    have hnot' : ¬ (ab.2 + p ≤ ab.1) := by omega
    simp [hnot', ih]

private lemma foldl_subStep_le_spec (ab : ℕ × ℕ) (hle : ab.2 ≤ ab.1) (k r : ℕ)
    (hlo : r ≤ ab.1 - ab.2) (hhi : ab.1 - ab.2 < r + 2 ^ k) :
    (revPows k).foldl (subStep ab) r = ab.1 - ab.2 := by
  induction k generalizing r with
  | zero =>
    simp only [revPows, List.foldl_nil]
    omega
  | succ k ih =>
    rw [revPows, List.foldl_cons]
    dsimp only [subStep]
    by_cases h : ab.2 + (r + 2 ^ k) ≤ ab.1
    · simp only [h, decide_true, ↓reduceIte]
      apply ih (r + 2 ^ k) (by omega)
      rw [Nat.pow_succ] at hhi
      omega
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact ih r hlo (by omega)

theorem isPolyTime_subNat : IsPolyTime (fun p : ℕ × ℕ => p.1 - p.2) := by
  have hCand : IsPolyTime (fun q : ((ℕ × ℕ) × ℕ) × ℕ => q.1.2 + q.2) :=
    isPolyTime_comp (isPolyTime_pair (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_snd)
      isPolyTime_addNat
  have hCond : IsPolyTime (fun q : ((ℕ × ℕ) × ℕ) × ℕ => decide (q.1.1.2 + (q.1.2 + q.2) ≤ q.1.1.1)) :=
    isPolyTime_comp
      (isPolyTime_pair
        (isPolyTime_comp
          (isPolyTime_pair (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_snd) hCand)
          isPolyTime_addNat)
        (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_fst))
      isPolyTime_leNat
  have hStep : IsPolyTime (fun q : ((ℕ × ℕ) × ℕ) × ℕ => subStep q.1.1 q.1.2 q.2) :=
    isPolyTime_ite hCond hCand (isPolyTime_comp isPolyTime_fst isPolyTime_snd)
  have hFold : IsPolyTime (fun p : (ℕ × ℕ) × List ℕ => p.2.foldl (subStep p.1) 0) := by
    refine isPolyTime_foldlCtx (isPolyTime_const 0) hStep Polynomial.X ?_
    intro ab done rem
    let N := (bitEncode (ab, done ++ rem)).length
    have hfold_eq : done.foldl (fun b g => subStep ab b g) 0 = done.foldl (subStep ab) 0 := rfl
    rw [hfold_eq]
    have hle : done.foldl (subStep ab) 0 ≤ ab.1 := foldl_subStep_le ab done 0 (Nat.zero_le _)
    have hlen1 : (bitEncode (done.foldl (subStep ab) 0)).length ≤ (encodeNat ab.1).length := by
      rw [bitEncode_nat_eq]; exact encodeNat_length_mono hle
    have hlen2 : (encodeNat ab.1).length ≤ (bitEncode ab).length := by
      rw [bitEncode_pair, bitEncode_nat_eq, List.length_append, length_delimit]; omega
    have hlen3 : (bitEncode ab).length ≤ N := by
      simp only [N, bitEncode_pair, List.length_append, length_delimit]; omega
    simp only [Polynomial.eval_X]
    omega
  have hPows : IsPolyTime (fun ab : ℕ × ℕ => revPows (encodeNat ab.1).length) :=
    isPolyTime_comp (f := Prod.fst) (g := fun n : ℕ => revPows (encodeNat n).length)
      isPolyTime_fst isPolyTime_powersDesc
  have hPrep : IsPolyTime (fun ab : ℕ × ℕ => (ab, revPows (encodeNat ab.1).length)) :=
    isPolyTime_pair isPolyTime_id hPows
  have hComp := isPolyTime_comp hPrep hFold
  have heq : (fun ab : ℕ × ℕ => (revPows (encodeNat ab.1).length).foldl (subStep ab) 0) =
      (fun ab : ℕ × ℕ => ab.1 - ab.2) := by
    funext ⟨a, b⟩
    by_cases h : b ≤ a
    · apply foldl_subStep_le_spec (a, b) h _ 0 (Nat.zero_le _)
      rw [zero_add]
      have hlt := ofBitsLE_lt_two_pow (encodeNat a)
      rw [ofBitsLE_encodeNat] at hlt
      exact lt_of_le_of_lt (Nat.sub_le a b) hlt
    · have hgt : a < b := Nat.lt_of_not_ge h
      rw [foldl_subStep_gt (a, b) _ hgt, Nat.sub_eq_zero_of_le (le_of_lt hgt)]
  exact heq ▸ hComp

private def divModStep (b : ℕ) (qr : ℕ × ℕ) (p : ℕ) : ℕ × ℕ :=
  if decide (b = 0) then qr else
    if decide (p * b ≤ qr.2) then (qr.1 + p, qr.2 - p * b) else qr

private lemma divModStep_zero (qr : ℕ × ℕ) (p : ℕ) : divModStep 0 qr p = qr := rfl

private lemma divModStep_pos {b : ℕ} (hb : b ≠ 0) (qr : ℕ × ℕ) (p : ℕ) :
    divModStep b qr p = if p * b ≤ qr.2 then (qr.1 + p, qr.2 - p * b) else qr := by
  simp [divModStep, hb]

private lemma foldl_divModStep_inv (a b : ℕ) (xs : List ℕ) (q r : ℕ)
    (hinv : b = 0 ∧ q = 0 ∧ r = a ∨ 0 < b ∧ q * b + r = a) :
    let res := xs.foldl (divModStep b) (q, r)
    b = 0 ∧ res.1 = 0 ∧ res.2 = a ∨ 0 < b ∧ res.1 * b + res.2 = a := by
  induction xs generalizing q r with
  | nil => exact hinv
  | cons p xs ih =>
    simp only [List.foldl_cons]
    rcases hinv with ⟨rfl, rfl, rfl⟩ | ⟨hb, heq⟩
    · rw [divModStep_zero]
      exact ih 0 r (Or.inl ⟨rfl, rfl, rfl⟩)
    · have hbnz : b ≠ 0 := Nat.ne_of_gt hb
      rw [divModStep_pos hbnz]
      by_cases hle : p * b ≤ r
      · rw [if_pos hle]
        exact ih (q + p) (r - p * b) (Or.inr ⟨hb, by rw [Nat.add_mul]; omega⟩)
      · rw [if_neg hle]
        exact ih q r (Or.inr ⟨hb, heq⟩)

private lemma foldl_divModStep_spec (a b : ℕ) (hb : 0 < b) (k q r : ℕ)
    (heq : q * b + r = a) (hrem : r < 2 ^ k * b) :
    (revPows k).foldl (divModStep b) (q, r) = (a / b, a % b) := by
  induction k generalizing q r with
  | zero =>
    simp only [revPows, List.foldl_nil, Nat.pow_zero, one_mul] at hrem ⊢
    have hdiv : q = a / b ∧ r = a % b := by
      have h1 : a / b = q := by
        rw [← heq, mul_comm q b, Nat.mul_add_div hb, Nat.div_eq_of_lt hrem, add_zero]
      have h2 : a % b = r := by
        rw [← heq, mul_comm q b, Nat.mul_add_mod, Nat.mod_eq_of_lt hrem]
      exact ⟨h1.symm, h2.symm⟩
    exact Prod.ext hdiv.1 hdiv.2
  | succ k ih =>
    rw [revPows, List.foldl_cons]
    have hbnz : b ≠ 0 := Nat.ne_of_gt hb
    by_cases hle : 2 ^ k * b ≤ r
    · have hstep : divModStep b (q, r) (2 ^ k) = (q + 2 ^ k, r - 2 ^ k * b) := by
        simp [divModStep, hbnz, hle]
      rw [hstep]
      apply ih (q + 2 ^ k) (r - 2 ^ k * b)
      · rw [Nat.add_mul]; omega
      · have h2 : 2 ^ (k + 1) * b = 2 ^ k * b + 2 ^ k * b := by rw [Nat.pow_succ]; ring
        rw [h2] at hrem
        omega
    · have hstep : divModStep b (q, r) (2 ^ k) = (q, r) := by
        simp [divModStep, hbnz, hle]
      rw [hstep]
      exact ih q r heq (Nat.lt_of_not_ge hle)

theorem isPolyTime_divModNat : IsPolyTime (fun p : ℕ × ℕ => (p.1 / p.2, p.1 % p.2)) := by
  have hPb : IsPolyTime (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ => q.2 * q.1.1.2) :=
    isPolyTime_comp
      (isPolyTime_pair isPolyTime_snd
        (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_snd))
      isPolyTime_mulNat
  have hNewQ : IsPolyTime (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ => q.1.2.1 + q.2) :=
    isPolyTime_comp
      (isPolyTime_pair
        (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_fst)
        isPolyTime_snd)
      isPolyTime_addNat
  have hNewR : IsPolyTime (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ => q.1.2.2 - q.2 * q.1.1.2) :=
    isPolyTime_comp
      (isPolyTime_pair
        (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_snd)
        hPb)
      isPolyTime_subNat
  have hCondLe : IsPolyTime (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ => decide (q.2 * q.1.1.2 ≤ q.1.2.2)) :=
    isPolyTime_comp
      (isPolyTime_pair hPb
        (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_snd))
      isPolyTime_leNat
  have hCondB0 : IsPolyTime (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ => decide (q.1.1.2 = 0)) :=
    isPolyTime_comp
      (isPolyTime_pair
        (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_snd)
        (isPolyTime_const 0))
      isPolyTime_eqNat
  have hQR : IsPolyTime (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ => q.1.2) :=
    isPolyTime_comp isPolyTime_fst isPolyTime_snd
  have hInner : IsPolyTime (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ =>
      if decide (q.2 * q.1.1.2 ≤ q.1.2.2) then (q.1.2.1 + q.2, q.1.2.2 - q.2 * q.1.1.2) else q.1.2) :=
    isPolyTime_ite hCondLe (isPolyTime_pair hNewQ hNewR) hQR
  have hStep : IsPolyTime (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ => divModStep q.1.1.2 q.1.2 q.2) :=
    isPolyTime_ite hCondB0 hQR hInner
  have hInit : IsPolyTime (fun ab : ℕ × ℕ => (0, ab.1)) :=
    isPolyTime_pair (isPolyTime_const 0) isPolyTime_fst
  let B : Polynomial ℕ := Polynomial.C 3 * Polynomial.X + Polynomial.C 1
  have hFold : IsPolyTime (fun p : (ℕ × ℕ) × List ℕ => p.2.foldl (divModStep p.1.2) (0, p.1.1)) := by
    refine isPolyTime_foldlCtx hInit hStep B ?_
    intro ab done rem
    let N := (bitEncode (ab, done ++ rem)).length
    have hfold_eq : done.foldl (fun b g => divModStep ab.2 b g) (0, ab.1) =
        done.foldl (divModStep ab.2) (0, ab.1) := rfl
    rw [hfold_eq]
    have hinit_inv : ab.2 = 0 ∧ 0 = 0 ∧ ab.1 = ab.1 ∨ 0 < ab.2 ∧ 0 * ab.2 + ab.1 = ab.1 := by
      rcases Nat.eq_zero_or_pos ab.2 with h0 | hb
      · exact Or.inl ⟨h0, rfl, rfl⟩
      · exact Or.inr ⟨hb, by ring⟩
    have hinv := foldl_divModStep_inv ab.1 ab.2 done 0 ab.1 hinit_inv
    have hq_le : (done.foldl (divModStep ab.2) (0, ab.1)).1 ≤ ab.1 := by
      rcases hinv with ⟨_, hq, _⟩ | ⟨hb, heq⟩
      · omega
      · have h1 : (done.foldl (divModStep ab.2) (0, ab.1)).1 ≤
            (done.foldl (divModStep ab.2) (0, ab.1)).1 * ab.2 := Nat.le_mul_of_pos_right _ hb
        omega
    have hr_le : (done.foldl (divModStep ab.2) (0, ab.1)).2 ≤ ab.1 := by
      rcases hinv with ⟨_, _, hr⟩ | ⟨_, heq⟩ <;> omega
    have hlen_a : (encodeNat ab.1).length ≤ N := by
      have h1 : (encodeNat ab.1).length ≤ (bitEncode ab).length := by
        rw [bitEncode_pair, bitEncode_nat_eq, List.length_append, length_delimit]; omega
      have h2 : (bitEncode ab).length ≤ N := by
        simp only [N, bitEncode_pair, List.length_append, length_delimit]; omega
      omega
    have hq_len : (encodeNat (done.foldl (divModStep ab.2) (0, ab.1)).1).length ≤ N :=
      le_trans (encodeNat_length_mono hq_le) hlen_a
    have hr_len : (encodeNat (done.foldl (divModStep ab.2) (0, ab.1)).2).length ≤ N :=
      le_trans (encodeNat_length_mono hr_le) hlen_a
    rw [bitEncode_pair, List.length_append, length_delimit, bitEncode_nat_eq, bitEncode_nat_eq]
    simp only [B, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    omega
  have hPows : IsPolyTime (fun ab : ℕ × ℕ => revPows (encodeNat ab.1).length) :=
    isPolyTime_comp (f := Prod.fst) (g := fun n : ℕ => revPows (encodeNat n).length)
      isPolyTime_fst isPolyTime_powersDesc
  have hPrep : IsPolyTime (fun ab : ℕ × ℕ => (ab, revPows (encodeNat ab.1).length)) :=
    isPolyTime_pair isPolyTime_id hPows
  have hComp := isPolyTime_comp hPrep hFold
  have heq : (fun ab : ℕ × ℕ => (revPows (encodeNat ab.1).length).foldl (divModStep ab.2) (0, ab.1)) =
      (fun ab : ℕ × ℕ => (ab.1 / ab.2, ab.1 % ab.2)) := by
    funext ⟨a, b⟩
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · have hinv := foldl_divModStep_inv a 0 (revPows (encodeNat a).length) 0 a (Or.inl ⟨rfl, rfl, rfl⟩)
      rcases hinv with ⟨_, h1, h2⟩ | ⟨hc, _⟩
      · simp [Prod.ext_iff, h1, h2]
      · omega
    · apply foldl_divModStep_spec a b hb _ 0 a (by ring)
      have hlt := ofBitsLE_lt_two_pow (encodeNat a)
      rw [ofBitsLE_encodeNat] at hlt
      exact lt_of_lt_of_le hlt (Nat.le_mul_of_pos_right _ hb)
  exact heq ▸ hComp

theorem isPolyTime_divNat : IsPolyTime (fun p : ℕ × ℕ => p.1 / p.2) :=
  isPolyTime_comp isPolyTime_divModNat isPolyTime_fst

theorem isPolyTime_modNat : IsPolyTime (fun p : ℕ × ℕ => p.1 % p.2) :=
  isPolyTime_comp isPolyTime_divModNat isPolyTime_snd

private lemma foldl_indices_spec {α : Type*} (xs : List α) (k : ℕ) (acc : List ℕ) :
    xs.foldl (fun (st : List ℕ × ℕ) (_ : α) => (st.1 ++ [st.2], st.2 + 1)) (acc, k) =
      (acc ++ (List.range xs.length).map (k + ·), k + xs.length) := by
  induction xs generalizing k acc with
  | nil => simp
  | cons _ xs ih =>
    simp only [List.foldl_cons, ih, List.length_cons, List.range_succ_eq_map, List.map_cons,
      List.map_map, List.append_assoc, List.singleton_append, Function.comp_def, Nat.add_zero]
    refine Prod.ext ?_ (by omega)
    have hmap : List.map (fun x => k + 1 + x) (List.range xs.length) =
        List.map ((fun x => k + x) ∘ Nat.succ) (List.range xs.length) :=
      List.map_congr_left fun i _ => by simp [Nat.add_assoc, Nat.add_comm 1 i]
    rw [hmap]
    rfl

private lemma bitEncode_range_len (k N : ℕ) (hk : k ≤ N) :
    (bitEncode (List.range k)).length ≤ k * (2 * N + 1) := by
  induction k with
  | zero => simp [bitEncode_nil]
  | succ k ih =>
    rw [List.range_succ, bitEncode_append, List.length_append, bitEncode_singleton, length_delimit,
      Nat.succ_mul]
    have h1 := ih (by omega)
    have hlt : k < 2 ^ N := lt_trans hk (Nat.lt_two_pow_self (n := N))
    have hlen : (bitEncode k).length ≤ N := by
      rw [bitEncode_nat_eq]; exact encodeNat_length_le_of_lt_two_pow k N hlt
    nlinarith

theorem isPolyTime_listIndices {α : Type} [BitstringEncoding α] :
    IsPolyTime (fun xs : List α => List.range xs.length) := by
  have hAcc : IsPolyTime (fun q : (Bool × (List ℕ × ℕ)) × α => q.1.2.1 ++ [q.1.2.2]) :=
    isPolyTime_comp
      (isPolyTime_pair
        (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_fst)
        (isPolyTime_comp
          (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_snd)
          isPolyTime_singleton))
      isPolyTime_append
  have hK : IsPolyTime (fun q : (Bool × (List ℕ × ℕ)) × α => q.1.2.2 + 1) :=
    isPolyTime_comp
      (f := fun q : (Bool × (List ℕ × ℕ)) × α => (q.1.2.2, (1 : ℕ)))
      (g := fun p : ℕ × ℕ => p.1 + p.2)
      (isPolyTime_pair
        (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_snd)
        (isPolyTime_const (1 : ℕ)))
      isPolyTime_addNat
  have hStep := isPolyTime_pair hAcc hK
  let B : Polynomial ℕ := Polynomial.C 4 * Polynomial.X * Polynomial.X + Polynomial.C 3 * Polynomial.X + Polynomial.C 1
  have hFold : IsPolyTime (fun p : Bool × List α =>
      p.2.foldl (fun (st : List ℕ × ℕ) (_ : α) => (st.1 ++ [st.2], st.2 + 1)) (([] : List ℕ), (0 : ℕ))) := by
    refine isPolyTime_foldlCtx (isPolyTime_const (([] : List ℕ), (0 : ℕ))) hStep B ?_
    intro a done rem
    let N := (bitEncode (a, done ++ rem)).length
    have hfold_eq : done.foldl (fun b _ => (b.1 ++ [b.2], b.2 + 1)) (([] : List ℕ), (0 : ℕ)) =
        done.foldl (fun (st : List ℕ × ℕ) (_ : α) => (st.1 ++ [st.2], st.2 + 1)) (([] : List ℕ), (0 : ℕ)) := rfl
    rw [hfold_eq, foldl_indices_spec, List.nil_append, zero_add]
    have heq_map : (List.range done.length).map (0 + ·) = List.range done.length := by
      simp
    rw [heq_map]
    have hdone_len : done.length ≤ N := by
      have h1 := list_length_le_bitEncode_length (done ++ rem)
      rw [List.length_append] at h1
      have h2 : (bitEncode (done ++ rem)).length ≤ N := by
        simp only [N, bitEncode_pair, List.length_append]; omega
      omega
    have hrange := bitEncode_range_len done.length N hdone_len
    have hlen_k : (encodeNat done.length).length ≤ N := by
      have hlt : done.length < 2 ^ N := lt_of_le_of_lt hdone_len Nat.lt_two_pow_self
      exact encodeNat_length_le_of_lt_two_pow done.length N hlt
    rw [bitEncode_pair, List.length_append, length_delimit, bitEncode_nat_eq]
    have hmul : done.length * (2 * N + 1) ≤ N * (2 * N + 1) :=
      Nat.mul_le_mul_right _ hdone_len
    simp only [B, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    nlinarith
  have hPrep : IsPolyTime (fun xs : List α => (false, xs)) :=
    isPolyTime_pair (isPolyTime_const false) isPolyTime_id
  have hComp := isPolyTime_comp (isPolyTime_comp hPrep hFold) isPolyTime_fst
  have heq : (fun xs : List α =>
      (xs.foldl (fun (st : List ℕ × ℕ) (_ : α) => (st.1 ++ [st.2], st.2 + 1))
        (([] : List ℕ), (0 : ℕ))).1) =
      (fun xs : List α => List.range xs.length) := by
    funext xs; rw [foldl_indices_spec]; simp
  exact heq ▸ hComp

private lemma foldl_getD_spec {α : Type*} (i : ℕ) (xs : List α) (k : ℕ) (cur : α) :
    (xs.foldl (fun (st : ℕ × α) (x : α) =>
      (st.1 + 1, if decide (st.1 = i) then x else st.2)) (k, cur)).2 =
      if k ≤ i ∧ i < k + xs.length then xs[i - k]?.getD cur else cur := by
  induction xs generalizing k cur with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.length_cons]
    rw [ih]
    by_cases hki : k = i
    · subst hki
      simp only [decide_true, ↓reduceIte]
      have hnot : ¬ (k + 1 ≤ k ∧ k < k + 1 + xs.length) := by omega
      have hyes : k ≤ k ∧ k < k + (xs.length + 1) := by omega
      rw [if_neg hnot, if_pos hyes]
      simp
    · simp only [hki, decide_false, Bool.false_eq_true, ↓reduceIte]
      by_cases hle : k + 1 ≤ i ∧ i < k + 1 + xs.length
      · have hle' : k ≤ i ∧ i < k + (xs.length + 1) := by omega
        rw [if_pos hle, if_pos hle']
        have hsub : i - k = (i - (k + 1)) + 1 := by omega
        rw [hsub]
        rfl
      · have hnot' : ¬ (k ≤ i ∧ i < k + (xs.length + 1)) := by omega
        rw [if_neg hle, if_neg hnot']

private lemma foldl_getD_inv {α : Type*} (i : ℕ) (xs : List α) (k : ℕ) (cur : α) :
    let res := xs.foldl (fun (st : ℕ × α) (x : α) =>
      (st.1 + 1, if decide (st.1 = i) then x else st.2)) (k, cur)
    res.1 = k + xs.length ∧ (res.2 = cur ∨ res.2 ∈ xs) := by
  induction xs generalizing k cur with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.length_cons]
    have h1 := ih (k + 1) (if decide (k = i) then x else cur)
    refine ⟨by omega, ?_⟩
    rcases h1.2 with heq | hmem
    · rw [heq]
      by_cases h : k = i
      · simp [h]
      · simp [h]
    · exact Or.inr (List.mem_cons_of_mem _ hmem)

theorem isPolyTime_listGetD {α : Type} [BitstringEncoding α] (d : α) :
    IsPolyTime (fun p : List α × ℕ => p.1[p.2]?.getD d) := by
  have hCond : IsPolyTime (fun q : (ℕ × (ℕ × α)) × α => decide (q.1.2.1 = q.1.1)) :=
    isPolyTime_comp
      (isPolyTime_pair
        (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_fst)
        (isPolyTime_comp isPolyTime_fst isPolyTime_fst))
      isPolyTime_eqNat
  have hK : IsPolyTime (fun q : (ℕ × (ℕ × α)) × α => q.1.2.1 + 1) :=
    isPolyTime_comp
      (f := fun q : (ℕ × (ℕ × α)) × α => (q.1.2.1, (1 : ℕ)))
      (g := fun p : ℕ × ℕ => p.1 + p.2)
      (isPolyTime_pair
        (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_fst)
        (isPolyTime_const (1 : ℕ)))
      isPolyTime_addNat
  have hCur : IsPolyTime (fun q : (ℕ × (ℕ × α)) × α =>
      if decide (q.1.2.1 = q.1.1) then q.2 else q.1.2.2) :=
    isPolyTime_ite hCond isPolyTime_snd
      (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_snd)
  have hStep := isPolyTime_pair hK hCur
  let D : ℕ := (bitEncode d).length
  let B : Polynomial ℕ := Polynomial.C 3 * Polynomial.X + Polynomial.C (D + 1)
  have hFold : IsPolyTime (fun p : ℕ × List α =>
      p.2.foldl (fun (st : ℕ × α) (x : α) =>
        (st.1 + 1, if decide (st.1 = p.1) then x else st.2)) ((0 : ℕ), d)) := by
    refine isPolyTime_foldlCtx (isPolyTime_const ((0 : ℕ), d)) hStep B ?_
    intro i done rem
    let N := (bitEncode (i, done ++ rem)).length
    have hfold_eq : done.foldl (fun b g => (b.1 + 1, if decide (b.1 = i) then g else b.2)) ((0 : ℕ), d) =
        done.foldl (fun (st : ℕ × α) (x : α) =>
          (st.1 + 1, if decide (st.1 = i) then x else st.2)) ((0 : ℕ), d) := rfl
    rw [hfold_eq]
    obtain ⟨hk, hmem⟩ := foldl_getD_inv i done 0 d
    rw [zero_add] at hk
    have hdone_len : done.length ≤ N := by
      have h1 := list_length_le_bitEncode_length (done ++ rem)
      rw [List.length_append] at h1
      have h2 : (bitEncode (done ++ rem)).length ≤ N := by
        simp only [N, bitEncode_pair, List.length_append]; omega
      omega
    have hk_len : (encodeNat done.length).length ≤ N :=
      encodeNat_length_le_of_lt_two_pow done.length N (lt_of_le_of_lt hdone_len Nat.lt_two_pow_self)
    have hcur_len : (bitEncode (done.foldl (fun (st : ℕ × α) (x : α) =>
        (st.1 + 1, if decide (st.1 = i) then x else st.2)) (0, d)).2).length ≤ D + N := by
      rcases hmem with heq | hmem
      · rw [heq]; omega
      · have h1 := elem_bitEncode_le_list_bitEncode (List.mem_append_left rem hmem)
        have h2 : (bitEncode (done ++ rem)).length ≤ N := by
          simp only [N, bitEncode_pair, List.length_append]; omega
        omega
    rw [bitEncode_pair, List.length_append, length_delimit, bitEncode_nat_eq, hk]
    simp only [B, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    omega
  have hPrep : IsPolyTime (fun p : List α × ℕ => (p.2, p.1)) :=
    isPolyTime_pair isPolyTime_snd isPolyTime_fst
  have hComp := isPolyTime_comp (isPolyTime_comp hPrep hFold) isPolyTime_snd
  have heq : (fun p : List α × ℕ =>
      (p.1.foldl (fun (st : ℕ × α) (x : α) =>
        (st.1 + 1, if decide (st.1 = p.2) then x else st.2)) ((0 : ℕ), d)).2) =
      (fun p : List α × ℕ => p.1[p.2]?.getD d) := by
    funext ⟨xs, i⟩
    rw [foldl_getD_spec]
    by_cases hi : i < xs.length
    · simp [hi]
    · simp [hi]
  exact heq ▸ hComp

end PolyTimeRatLib

namespace RawBridge

open LocalBitstring LocalBitstring.BitstringEncoding LocalBitstring.ComplexityTheory
open Computability Turing StateTransition
open PolyTimeLib

lemma bitEncode_listBool_nil : bitEncode ([] : List Bool) = [] := rfl

lemma bitEncode_listBool_cons (b : Bool) (xs : List Bool) :
    bitEncode (b :: xs) = true :: b :: false :: bitEncode xs := rfl

lemma bitEncode_listBool_append (xs ys : List Bool) :
    bitEncode (xs ++ ys) = bitEncode xs ++ bitEncode ys := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    simp only [List.cons_append, bitEncode_listBool_cons, ih]

lemma bitEncode_listBool_len (xs : List Bool) :
    (bitEncode xs).length = 3 * xs.length := by
  induction xs with
  | nil => rfl
  | cons b xs ih => simp only [bitEncode_listBool_cons, List.length_cons, ih]; omega

private abbrev wrapTM : FinTM2 where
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
        (.branch Option.isSome
          (.push 1 (fun v => v.getD false)
            (.load (fun _ => none) (.goto fun _ => 0)))
          (.load (fun _ => none) (.goto fun _ => 1)))
    | 1 =>
      .pop 1 (fun _ o => o)
        (.branch Option.isSome
          (.push 0 (fun _ => false)
            (.push 0 (fun v => v.getD false)
              (.push 0 (fun _ => true)
                (.load (fun _ => none) (.goto fun _ => 1)))))
          (.load (fun _ => none) .halt))

private abbrev mkWrapCfg (l : Option (Fin 2)) (s0 s1 : List Bool) : wrapTM.Cfg :=
  ⟨l, none, fun i => if i = 0 then s0 else s1⟩

private lemma wrap_p0 (xs acc : List Bool) :
    (flip bind wrapTM.step)^[xs.length + 1] (some (mkWrapCfg (some 0) xs acc)) =
      some (mkWrapCfg (some 1) [] (xs.reverse ++ acc)) := by
  induction xs generalizing acc with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one]
    change TM2.step wrapTM.m ⟨some 0, _, _⟩ = some ⟨some 1, _, _⟩
    simp [wrapTM, TM2.step, TM2.stepAux]
  | cons b xs ih =>
    have hstep : wrapTM.step (mkWrapCfg (some 0) (b :: xs) acc) =
        some (mkWrapCfg (some 0) xs (b :: acc)) := by
      change TM2.step wrapTM.m ⟨some 0, _, _⟩ = some ⟨some 0, _, _⟩
      simp [wrapTM, TM2.step, TM2.stepAux]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply]
    change (flip bind wrapTM.step)^[xs.length + 1] (wrapTM.step (mkWrapCfg (some 0) (b :: xs) acc)) = _
    rw [hstep, ih (b :: acc), List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma wrap_p1 (zs acc : List Bool) :
    (flip bind wrapTM.step)^[zs.length + 1] (some (mkWrapCfg (some 1) acc zs)) =
      some (mkWrapCfg none (bitEncode zs.reverse ++ acc) []) := by
  induction zs generalizing acc with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, List.reverse_nil, bitEncode_listBool_nil,
      List.nil_append]
    change TM2.step wrapTM.m ⟨some 1, _, _⟩ = some ⟨none, _, _⟩
    simp [wrapTM, TM2.step, TM2.stepAux]
  | cons b zs ih =>
    have hstep : wrapTM.step (mkWrapCfg (some 1) acc (b :: zs)) =
        some (mkWrapCfg (some 1) (true :: b :: false :: acc) zs) := by
      change TM2.step wrapTM.m ⟨some 1, _, _⟩ = some ⟨some 1, _, _⟩
      simp [wrapTM, TM2.step, TM2.stepAux]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply]
    change (flip bind wrapTM.step)^[zs.length + 1] (wrapTM.step (mkWrapCfg (some 1) acc (b :: zs))) = _
    rw [hstep, ih (true :: b :: false :: acc), List.reverse_cons, bitEncode_listBool_append,
      List.append_assoc]
    rfl

theorem wrapTM_poly :
    Nonempty (TM2ComputableInPolyTime (id : List Bool → List Bool)
      (bitEncode : List Bool → List Bool) id) := by
  refine ⟨{
    tm := wrapTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.C 2 * Polynomial.X + Polynomial.C 2
    outputsFun := fun xs => ?_
  }⟩
  change TM2OutputsInTime wrapTM (List.map (Equiv.refl Bool).invFun xs)
    (some (List.map (Equiv.refl Bool).invFun (bitEncode xs)))
    ((Polynomial.C 2 * Polynomial.X + Polynomial.C 2).eval xs.length)
  simp only [Equiv.refl, List.map_id]
  have hinit : initList wrapTM xs = mkWrapCfg (some 0) xs [] := by
    dsimp [initList, mkWrapCfg, wrapTM]
  have hhalt : mkWrapCfg none (bitEncode xs) [] = haltList wrapTM (bitEncode xs) := by
    dsimp [haltList, mkWrapCfg, wrapTM]
  have hp0 := wrap_p0 xs []
  rw [List.append_nil, ← hinit] at hp0
  have hp1 := wrap_p1 xs.reverse []
  rw [List.reverse_reverse, List.append_nil, List.length_reverse, hhalt] at hp1
  let eAll := EvalsTo.trans wrapTM.step _ _ _ ⟨xs.length + 1, hp0⟩ ⟨xs.length + 1, hp1⟩
  refine ⟨eAll, ?_⟩
  dsimp only [eAll, EvalsTo.trans]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  omega

private abbrev unwrapTM : FinTM2 where
  K := Fin 2
  k₀ := 0
  k₁ := 0
  Γ _ := Bool
  Λ := Fin 2
  main := 0
  σ := Option Bool × Option Bool
  initialState := (none, none)
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m
    | 0 =>
      .pop 0 (fun v o1 => (o1, v.2))
        (.pop 0 (fun v o2 => (v.1, o2))
          (.pop 0 (fun v _ => v)
            (.branch (fun v => v.1.isSome)
              (.push 1 (fun v => v.2.getD false)
                (.load (fun _ => (none, none)) (.goto fun _ => 0)))
              (.load (fun _ => (none, none)) (.goto fun _ => 1)))))
    | 1 =>
      .pop 1 (fun v o => (o, v.2))
        (.branch (fun v => v.1.isSome)
          (.push 0 (fun v => v.1.getD false)
            (.load (fun _ => (none, none)) (.goto fun _ => 1)))
          (.load (fun _ => (none, none)) .halt))

private abbrev mkUnwrapCfg (l : Option (Fin 2)) (s0 s1 : List Bool) : unwrapTM.Cfg :=
  ⟨l, (none, none), fun i => if i = 0 then s0 else s1⟩

private lemma unwrap_p0 (xs acc : List Bool) :
    (flip bind unwrapTM.step)^[xs.length + 1] (some (mkUnwrapCfg (some 0) (bitEncode xs) acc)) =
      some (mkUnwrapCfg (some 1) [] (xs.reverse ++ acc)) := by
  induction xs generalizing acc with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, bitEncode_listBool_nil]
    change TM2.step unwrapTM.m ⟨some 0, _, _⟩ = some ⟨some 1, _, _⟩
    simp [unwrapTM, TM2.step, TM2.stepAux]
  | cons b xs ih =>
    have hstep : unwrapTM.step (mkUnwrapCfg (some 0) (bitEncode (b :: xs)) acc) =
        some (mkUnwrapCfg (some 0) (bitEncode xs) (b :: acc)) := by
      rw [bitEncode_listBool_cons]
      change TM2.step unwrapTM.m ⟨some 0, _, _⟩ = some ⟨some 0, _, _⟩
      simp [unwrapTM, TM2.step, TM2.stepAux]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply]
    change (flip bind unwrapTM.step)^[xs.length + 1]
      (unwrapTM.step (mkUnwrapCfg (some 0) (bitEncode (b :: xs)) acc)) = _
    rw [hstep, ih (b :: acc), List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma unwrap_p1 (zs acc : List Bool) :
    (flip bind unwrapTM.step)^[zs.length + 1] (some (mkUnwrapCfg (some 1) acc zs)) =
      some (mkUnwrapCfg none (zs.reverse ++ acc) []) := by
  induction zs generalizing acc with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, List.reverse_nil, List.nil_append]
    change TM2.step unwrapTM.m ⟨some 1, _, _⟩ = some ⟨none, _, _⟩
    simp [unwrapTM, TM2.step, TM2.stepAux]
  | cons b zs ih =>
    have hstep : unwrapTM.step (mkUnwrapCfg (some 1) acc (b :: zs)) =
        some (mkUnwrapCfg (some 1) (b :: acc) zs) := by
      change TM2.step unwrapTM.m ⟨some 1, _, _⟩ = some ⟨some 1, _, _⟩
      simp [unwrapTM, TM2.step, TM2.stepAux]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply]
    change (flip bind unwrapTM.step)^[zs.length + 1]
      (unwrapTM.step (mkUnwrapCfg (some 1) acc (b :: zs))) = _
    rw [hstep, ih (b :: acc), List.reverse_cons, List.append_assoc, List.singleton_append]

theorem unwrapTM_poly :
    Nonempty (TM2ComputableInPolyTime (bitEncode : List Bool → List Bool)
      (id : List Bool → List Bool) id) := by
  refine ⟨{
    tm := unwrapTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.C 2 * Polynomial.X + Polynomial.C 2
    outputsFun := fun xs => ?_
  }⟩
  change TM2OutputsInTime unwrapTM (List.map (Equiv.refl Bool).invFun (bitEncode xs))
    (some (List.map (Equiv.refl Bool).invFun xs))
    ((Polynomial.C 2 * Polynomial.X + Polynomial.C 2).eval (bitEncode xs).length)
  simp only [Equiv.refl, List.map_id]
  have hinit : initList unwrapTM (bitEncode xs) = mkUnwrapCfg (some 0) (bitEncode xs) [] := by
    dsimp [initList, mkUnwrapCfg, unwrapTM]
  have hhalt : mkUnwrapCfg none xs [] = haltList unwrapTM xs := by
    dsimp [haltList, mkUnwrapCfg, unwrapTM]
  have hp0 := unwrap_p0 xs []
  rw [List.append_nil, ← hinit] at hp0
  have hp1 := unwrap_p1 xs.reverse []
  rw [List.reverse_reverse, List.append_nil, List.length_reverse, hhalt] at hp1
  let eAll := EvalsTo.trans unwrapTM.step _ _ _ ⟨xs.length + 1, hp0⟩ ⟨xs.length + 1, hp1⟩
  refine ⟨eAll, ?_⟩
  dsimp only [eAll, EvalsTo.trans]
  have hlen := bitEncode_listBool_len xs
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  omega

theorem isPolyTime_of_raw {f : List Bool → List Bool}
    (hf : Nonempty (TM2ComputableInPolyTime id id f)) : IsPolyTime f := by
  have h1 := tm2CompPoly unwrapTM_poly hf
  have h2 := tm2CompPoly h1 wrapTM_poly
  exact h2

theorem raw_of_isPolyTime {f : List Bool → List Bool}
    (hf : IsPolyTime f) : Nonempty (TM2ComputableInPolyTime id id f) := by
  have h1 := tm2CompPoly wrapTM_poly hf
  have h2 := tm2CompPoly h1 unwrapTM_poly
  exact h2

end RawBridge
namespace Turing

namespace TM2

variable {K : Type*} {Γ : K → Type*} {Λ σ : Type*}

/-- An upper bound for the pushes executed along any branch of a statement. -/
def Stmt.pushBound : Stmt Γ Λ σ → ℕ
  | .push _ _ q => q.pushBound + 1
  | .peek _ _ q => q.pushBound
  | .pop _ _ q => q.pushBound
  | .load _ q => q.pushBound
  | .branch _ q₁ q₂ => max q₁.pushBound q₂.pushBound
  | .goto _ => 0
  | .halt => 0

/-- A statement can increase any individual stack length by at most its push bound. -/
theorem stepAux_stack_length_le [DecidableEq K] (q : Stmt Γ Λ σ)
    (v : σ) (S : ∀ k, List (Γ k)) (j : K) :
    ((stepAux q v S).stk j).length ≤ (S j).length + q.pushBound := by
  induction q generalizing v S with
  | push k f q ih =>
      have hu : ((Function.update S k (f v :: S k)) j).length ≤ (S j).length + 1 := by
        by_cases h : j = k
        · subst j
          simp
        · rw [Function.update_of_ne h]
          omega
      have hi := ih v (Function.update S k (f v :: S k))
      exact hi.trans (by
        simpa only [Stmt.pushBound, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
          Nat.add_le_add_right hu q.pushBound)
  | peek k f q ih =>
      exact ih (f v (S k).head?) S
  | pop k f q ih =>
      have hu : ((Function.update S k (S k).tail) j).length ≤ (S j).length := by
        by_cases h : j = k
        · subst j
          simp
        · rw [Function.update_of_ne h]
      have hi := ih (f v (S k).head?) (Function.update S k (S k).tail)
      exact hi.trans (by simpa only [Stmt.pushBound] using Nat.add_le_add_right hu q.pushBound)
  | load f q ih =>
      exact ih (f v) S
  | branch f q₁ q₂ ih₁ ih₂ =>
      have h₁ := ih₁ v S
      have h₂ := ih₂ v S
      have hm₁ := Nat.le_max_left q₁.pushBound q₂.pushBound
      have hm₂ := Nat.le_max_right q₁.pushBound q₂.pushBound
      cases h : f v <;> simp only [stepAux, h, cond_false,
        cond_true, Stmt.pushBound] <;> omega
  | goto f => simp [stepAux, Stmt.pushBound]
  | halt => simp [stepAux, Stmt.pushBound]

end TM2

namespace FinTM2

/-- A uniform per-step push bound, obtained by taking a maximum over the finite labels. -/
def pushBound (tm : FinTM2) : ℕ :=
  letI := tm.ΛFin
  Finset.univ.sup fun l => (tm.m l).pushBound

theorem stmt_pushBound_le (tm : FinTM2) (l : tm.Λ) :
    (tm.m l).pushBound ≤ tm.pushBound := by
  let _ := tm.ΛFin
  exact Finset.le_sup (f := fun l => (tm.m l).pushBound) (Finset.mem_univ l)

/-- Every successful machine step increases any fixed stack length by at most a constant. -/
theorem step_stack_length_le (tm : FinTM2) {c d : tm.Cfg}
    (h : tm.step c = some d) (k : tm.K) :
    (d.stk k).length ≤ (c.stk k).length + tm.pushBound := by
  rcases c with ⟨l, v, S⟩
  cases l with
  | none => simp [FinTM2.step, TM2.step] at h
  | some l =>
      change some (TM2.stepAux (tm.m l) v S) = some d at h
      have h := Option.some.inj h
      subst d
      exact (TM2.stepAux_stack_length_le (tm.m l) v S k).trans
        (Nat.add_le_add_left (tm.stmt_pushBound_le l) _)

/-- The length bound after exactly `n` iterations of the option-valued step function. -/
theorem iterate_stack_length_le (tm : FinTM2) (n : ℕ) {c d : tm.Cfg}
    (h : (fun o : Option tm.Cfg => o.bind tm.step)^[n] (some c) = some d)
    (k : tm.K) :
    (d.stk k).length ≤ (c.stk k).length + tm.pushBound * n := by
  induction n generalizing d with
  | zero =>
      simp only [Function.iterate_zero_apply, Option.some.injEq] at h
      subst d
      simp
  | succ n ih =>
      rw [Function.iterate_succ_apply'] at h
      cases he : (fun o : Option tm.Cfg => o.bind tm.step)^[n] (some c) with
      | none =>
          rw [he] at h
          cases h
      | some b =>
          have hb := ih he
          have hs : tm.step b = some d := by
            rw [he] at h
            exact h
          have hd := tm.step_stack_length_le hs k
          simp only [Nat.mul_succ]
          omega

/-- The same bound in the project's bounded execution relation. -/
theorem evalsToInTime_stack_length_le (tm : FinTM2) {c d : tm.Cfg} {t : ℕ}
    (h : StateTransition.EvalsToInTime tm.step c (some d) t) (k : tm.K) :
    (d.stk k).length ≤ (c.stk k).length + tm.pushBound * t := by
  have he : (fun o : Option tm.Cfg => o.bind tm.step)^[h.steps] (some c) = some d :=
    h.evals_in_steps
  exact (tm.iterate_stack_length_le h.steps he k).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left tm.pushBound h.steps_le_m) _)

theorem initList_stack_length_le (tm : FinTM2) (s : List (tm.Γ tm.k₀)) (k : tm.K) :
    ((initList tm s).stk k).length ≤ s.length := by
  by_cases h : k = tm.k₀
  · subst k
    simp [initList]
  · simp [initList, h]

@[simp]
theorem haltList_output_length (tm : FinTM2) (s : List (tm.Γ tm.k₁)) :
    ((haltList tm s).stk tm.k₁).length = s.length := by
  simp [haltList]

/-- A computation in at most `t` steps produces at most `input.length + C * t` symbols. -/
theorem outputsInTime_length_le (tm : FinTM2) {s : List (tm.Γ tm.k₀)}
    {r : List (tm.Γ tm.k₁)} {t : ℕ} (h : TM2OutputsInTime tm s (some r) t) :
    r.length ≤ s.length + tm.pushBound * t := by
  have hb := tm.evalsToInTime_stack_length_le h tm.k₁
  have hi := tm.initList_stack_length_le s tm.k₁
  simpa only [haltList_output_length] using
    hb.trans (Nat.add_le_add_right hi (tm.pushBound * t))

end FinTM2

namespace TM2ComputableInPolyTime

variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ} {f : α → β}

/-- The explicit output-length polynomial for a polynomial-time TM2 witness. -/
noncomputable def outputLengthPolynomial (h : TM2ComputableInPolyTime ea eb f) : Polynomial ℕ :=
  Polynomial.X + Polynomial.C h.tm.pushBound * h.time

/-- Encoded output length is bounded by the input length plus the per-step growth bound. -/
theorem output_length_le (h : TM2ComputableInPolyTime ea eb f) (a : α) :
    (eb (f a)).length ≤ (ea a).length + h.tm.pushBound * h.time.eval (ea a).length := by
  simpa only [List.length_map] using h.tm.outputsInTime_length_le (h.outputsFun a)

/-- Every polynomial-time TM2 witness provides an explicit polynomial output-length bound. -/
theorem output_length_le_polynomial (h : TM2ComputableInPolyTime ea eb f) (a : α) :
    (eb (f a)).length ≤ h.outputLengthPolynomial.eval (ea a).length := by
  simpa only [outputLengthPolynomial, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_mul, Polynomial.eval_C] using h.output_length_le a

end TM2ComputableInPolyTime

end Turing

-- TM2Composition.lean
/-!
# Polynomial-time TM2 composition by sharing the intermediate stack

Stack embeddings transport symbols through equivalences and leave unused stacks empty.
The simulation lemmas only require preservation of successful source steps.
The composite runs both machines in the sum of their execution times. Its polynomial
bound is `h₁.time + h₂.time.comp h₁.outputLengthPolynomial`.
This establishes machine infrastructure, not a square-root-sum decision algorithm.
-/

namespace FactorAdapter

open Turing

namespace TM2Composition

variable {K K' : Type} {Γ : K → Type} {Γ' : K' → Type}

/-- An injective placement of source stacks, including their symbol encodings. -/
structure StackEmbedding (Γ : K → Type) (Γ' : K' → Type) where
  index : K ↪ K'
  symbol : ∀ k, Γ k ≃ Γ' (index k)

namespace StackEmbedding

/-- Transport the source stacks and leave every other stack empty. -/
noncomputable def lift (e : StackEmbedding Γ Γ') (S : ∀ k, List (Γ k))
    (j : K') : List (Γ' j) := by
  classical
  exact if h : ∃ k, e.index k = j then
    h.choose_spec ▸ (S h.choose).map (e.symbol h.choose)
  else []

private theorem transport_index (e : StackEmbedding Γ Γ') (S : ∀ k, List (Γ k))
    (a b : K) (h : e.index a = e.index b) :
    (h ▸ (S a).map (e.symbol a)) = (S b).map (e.symbol b) := by
  have hab := e.index.injective h
  subst b
  rfl

@[simp]
theorem lift_index (e : StackEmbedding Γ Γ') (S : ∀ k, List (Γ k)) (k : K) :
    e.lift S (e.index k) = (S k).map (e.symbol k) := by
  classical
  unfold lift
  split_ifs with h
  · exact transport_index e S h.choose k h.choose_spec
  · exact (h ⟨k, rfl⟩).elim

theorem lift_outside (e : StackEmbedding Γ Γ') (S : ∀ k, List (Γ k)) (j : K')
    (h : ¬ ∃ k, e.index k = j) : e.lift S j = [] := by
  classical
  simp only [lift, dif_neg h]

@[simp]
theorem lift_empty (e : StackEmbedding Γ Γ') :
    e.lift (fun _ => []) = fun _ => [] := by
  classical
  funext j
  by_cases h : ∃ k, e.index k = j
  · obtain ⟨k, rfl⟩ := h
    simp
  · exact e.lift_outside _ j h

theorem lift_update [DecidableEq K] [DecidableEq K'] (e : StackEmbedding Γ Γ')
    (S : ∀ k, List (Γ k)) (k : K) (L : List (Γ k)) :
    e.lift (Function.update S k L) =
      Function.update (e.lift S) (e.index k) (L.map (e.symbol k)) := by
  classical
  funext j
  by_cases h : ∃ i, e.index i = j
  · obtain ⟨i, rfl⟩ := h
    by_cases hi : i = k
    · subst i
      simp
    · have he : e.index i ≠ e.index k := fun h => hi (e.index.injective h)
      simp only [lift_index, Function.update_of_ne hi, Function.update_of_ne he]
  · have he : j ≠ e.index k := fun he => h ⟨k, he.symm⟩
    rw [Function.update_of_ne he, e.lift_outside _ j h, e.lift_outside _ j h]

end StackEmbedding

/-- A state embedding with an update operation compatible with the embedding. -/
structure StateEmbedding (σ σ' : Type) where
  embed : σ → σ'
  project : σ' → σ
  write : σ → σ' → σ'
  project_embed : ∀ v, project (embed v) = v
  write_embed : ∀ u v, write u (embed v) = embed u

variable {Λ Λ' σ σ' : Type}

/-- How labels, terminal labels, state, and stacks are transported. -/
structure Translation (Γ : K → Type) (Γ' : K' → Type) (Λ Λ' σ σ' : Type) where
  «stacks» : StackEmbedding Γ Γ'
  states : StateEmbedding σ σ'
  label : Λ → Λ'
  terminal : Option Λ'

namespace Translation

def labelOption (tr : Translation Γ Γ' Λ Λ' σ σ') : Option Λ → Option Λ'
  | some l => some (tr.label l)
  | none => tr.terminal

noncomputable def cfg (tr : Translation Γ Γ' Λ Λ' σ σ')
    (c : TM2.Cfg Γ Λ σ) : TM2.Cfg Γ' Λ' σ' where
  l := tr.labelOption c.l
  var := tr.states.embed c.var
  stk := tr.stacks.lift c.stk

/-- Translate primitive commands without adding machine steps. -/
noncomputable def stmt (tr : Translation Γ Γ' Λ Λ' σ σ') :
    TM2.Stmt Γ Λ σ → TM2.Stmt Γ' Λ' σ'
  | .push k f q =>
      .push (tr.stacks.index k) (fun v => tr.stacks.symbol k (f (tr.states.project v)))
        (tr.stmt q)
  | .peek k f q =>
      .peek (tr.stacks.index k)
        (fun v a => tr.states.write
          (f (tr.states.project v) (a.map (tr.stacks.symbol k).symm)) v) (tr.stmt q)
  | .pop k f q =>
      .pop (tr.stacks.index k)
        (fun v a => tr.states.write
          (f (tr.states.project v) (a.map (tr.stacks.symbol k).symm)) v) (tr.stmt q)
  | .load f q =>
      .load (fun v => tr.states.write (f (tr.states.project v)) v) (tr.stmt q)
  | .branch f q r => .branch (fun v => f (tr.states.project v)) (tr.stmt q) (tr.stmt r)
  | .goto f => .goto (fun v => tr.label (f (tr.states.project v)))
  | .halt => match tr.terminal with
      | some l => .goto (fun _ => l)
      | none => .halt

private theorem decode_head (e : StackEmbedding Γ Γ') (S : ∀ k, List (Γ k)) (k : K) :
    ((e.lift S (e.index k)).head?).map (e.symbol k).symm = (S k).head? := by
  rw [e.lift_index]
  cases S k <;> simp

/-- Executing a translated statement is exactly the transported source execution. -/
theorem stepAux_cfg [DecidableEq K] [DecidableEq K']
    (tr : Translation Γ Γ' Λ Λ' σ σ') (q : TM2.Stmt Γ Λ σ)
    (v : σ) (S : ∀ k, List (Γ k)) :
    TM2.stepAux (tr.stmt q) (tr.states.embed v) (tr.stacks.lift S) =
      tr.cfg (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push k f q ih =>
      simp only [stmt, TM2.stepAux, tr.states.project_embed]
      rw [tr.stacks.lift_index S k, ← List.map_cons]
      rw [← tr.stacks.lift_update]
      exact ih _ _
  | peek k f q ih =>
      simp only [stmt, TM2.stepAux, tr.states.project_embed, decode_head,
        tr.states.write_embed]
      exact ih _ _
  | pop k f q ih =>
      simp only [stmt, TM2.stepAux, tr.states.project_embed, decode_head,
        tr.states.write_embed]
      rw [tr.stacks.lift_index, ← List.map_tail, ← tr.stacks.lift_update]
      exact ih _ _
  | load f q ih =>
      simp only [stmt, TM2.stepAux, tr.states.project_embed, tr.states.write_embed]
      exact ih _ _
  | branch f q r ihq ihr =>
      cases h : f v <;>
        simp only [stmt, TM2.stepAux, tr.states.project_embed, h, cond_false, cond_true]
      · exact ihr _ _
      · exact ihq _ _
  | goto f =>
      simp only [stmt, TM2.stepAux, tr.states.project_embed, cfg, labelOption]
  | halt =>
      cases h : tr.terminal <;> simp [stmt, h, TM2.stepAux, cfg, labelOption]

/-- Only successful source steps are simulated; no claim is made after source termination. -/
theorem step_cfg [DecidableEq K] [DecidableEq K']
    (tr : Translation Γ Γ' Λ Λ' σ σ')
    (M : Λ → TM2.Stmt Γ Λ σ) (N : Λ' → TM2.Stmt Γ' Λ' σ')
    (hM : ∀ l, N (tr.label l) = tr.stmt (M l))
    {c d : TM2.Cfg Γ Λ σ} (h : TM2.step M c = some d) :
    TM2.step N (tr.cfg c) = some (tr.cfg d) := by
  rcases c with ⟨l, v, S⟩
  cases l with
  | none => cases h
  | some l =>
      change some (TM2.stepAux (M l) v S) = some d at h
      have hd := Option.some.inj h
      subst d
      change some (TM2.stepAux (N (tr.label l)) _ _) = _
      rw [hM, tr.stepAux_cfg]

end Translation

/-- Preservation of successful steps suffices to transport any finite successful execution. -/
theorem iterate_simulation {A B : Type} (f : A → Option A) (g : B → Option B)
    (lift : A → B) (hf : ∀ a b, f a = some b → g (lift a) = some (lift b))
    (n : ℕ) {a b : A}
    (h : (fun o : Option A => o.bind f)^[n] (some a) = some b) :
    (fun o : Option B => o.bind g)^[n] (some (lift a)) = some (lift b) := by
  induction n generalizing b with
  | zero =>
      have hb : a = b := Option.some.inj h
      subst b
      rfl
  | succ n ih =>
      rw [Function.iterate_succ_apply'] at h ⊢
      cases he : (fun o : Option A => o.bind f)^[n] (some a) with
      | none =>
          rw [he] at h
          cases h
      | some c =>
          rw [he] at h
          rw [ih he]
          exact hf c b h

/-- Exact-step simulation preserves the stated upper time bound as well. -/
def evalsToInTime_simulation {A B : Type} (f : A → Option A) (g : B → Option B)
    (lift : A → B) (hf : ∀ a b, f a = some b → g (lift a) = some (lift b))
    {a b : A} {t : ℕ} (h : StateTransition.EvalsToInTime f a (some b) t) :
    StateTransition.EvalsToInTime g (lift a) (some (lift b)) t where
  steps := h.steps
  evals_in_steps := iterate_simulation f g lift hf h.steps h.evals_in_steps
  steps_le_m := h.steps_le_m

/-- All first-machine stacks are retained; only the second input stack is identified. -/
def GluedK (tm₁ tm₂ : FinTM2) :=
  tm₁.K ⊕ {k : tm₂.K // k ≠ tm₂.k₀}

def GluedΓ (tm₁ tm₂ : FinTM2) : GluedK tm₁ tm₂ → Type
  | .inl k => tm₁.Γ k
  | .inr k => tm₂.Γ k.val

def leftStacks (tm₁ tm₂ : FinTM2) :
    StackEmbedding tm₁.Γ (GluedΓ tm₁ tm₂) where
  index := ⟨Sum.inl, Sum.inl_injective⟩
  symbol _ := Equiv.refl _

def rightIndex (tm₁ tm₂ : FinTM2) (k : tm₂.K) : GluedK tm₁ tm₂ :=
  if h : k = tm₂.k₀ then .inl tm₁.k₁ else .inr ⟨k, h⟩

theorem rightIndex_injective (tm₁ tm₂ : FinTM2) :
    Function.Injective (rightIndex tm₁ tm₂) := by
  intro a b h
  by_cases ha : a = tm₂.k₀ <;> by_cases hb : b = tm₂.k₀
  · exact ha.trans hb.symm
  · simp [rightIndex, ha, hb] at h
  · simp [rightIndex, ha, hb] at h
  · unfold rightIndex at h
    change (if h : a = tm₂.k₀ then
      (Sum.inl tm₁.k₁ : tm₁.K ⊕ {k : tm₂.K // k ≠ tm₂.k₀}) else .inr ⟨a, h⟩) =
      (if h : b = tm₂.k₀ then .inl tm₁.k₁ else .inr ⟨b, h⟩) at h
    rw [dif_neg ha, dif_neg hb] at h
    exact congrArg Subtype.val (Sum.inr.inj h)

noncomputable def rightStacks (tm₁ tm₂ : FinTM2)
    (bridge : tm₂.Γ tm₂.k₀ ≃ tm₁.Γ tm₁.k₁) :
    StackEmbedding tm₂.Γ (GluedΓ tm₁ tm₂) where
  index := ⟨rightIndex tm₁ tm₂, rightIndex_injective tm₁ tm₂⟩
  symbol k := by
    change tm₂.Γ k ≃ GluedΓ tm₁ tm₂ (rightIndex tm₁ tm₂ k)
    by_cases h : k = tm₂.k₀
    · subst k
      simpa [rightIndex, GluedΓ] using bridge
    · simpa [rightIndex, h, GluedΓ] using (Equiv.refl (tm₂.Γ k))

theorem right_symbol_input (tm₁ tm₂ : FinTM2)
    (bridge : tm₂.Γ tm₂.k₀ ≃ tm₁.Γ tm₁.k₁) :
    HEq ((rightStacks tm₁ tm₂ bridge).symbol tm₂.k₀) bridge := by
  unfold rightStacks
  dsimp only
  split_ifs with h
  · exact cast_heq _ _
  · exact (h rfl).elim

theorem update_map_heq {A : Type} [DecidableEq K'] {i j : K'} (h : i = j)
    (e : A ≃ Γ' i) (f : A ≃ Γ' j) (he : HEq e f) (L : List A) :
    Function.update (fun _ => []) i (L.map e) =
      Function.update (fun _ => []) j (L.map f) := by
  subst j
  have hef : e = f := eq_of_heq he
  rw [hef]

noncomputable def leftTranslation (tm₁ tm₂ : FinTM2) :
    Translation tm₁.Γ (GluedΓ tm₁ tm₂) tm₁.Λ (tm₁.Λ ⊕ tm₂.Λ)
      tm₁.σ (tm₁.σ × tm₂.σ) where
  «stacks» := leftStacks tm₁ tm₂
  states :=
    { embed := fun v => (v, tm₂.initialState)
      project := Prod.fst
      write := fun u v => (u, v.2)
      project_embed := fun _ => rfl
      write_embed := fun _ _ => rfl }
  label := Sum.inl
  terminal := some (.inr tm₂.main)

noncomputable def rightTranslation (tm₁ tm₂ : FinTM2)
    (bridge : tm₂.Γ tm₂.k₀ ≃ tm₁.Γ tm₁.k₁) :
    Translation tm₂.Γ (GluedΓ tm₁ tm₂) tm₂.Λ (tm₁.Λ ⊕ tm₂.Λ)
      tm₂.σ (tm₁.σ × tm₂.σ) where
  «stacks» := rightStacks tm₁ tm₂ bridge
  states :=
    { embed := fun v => (tm₁.initialState, v)
      project := Prod.snd
      write := fun u v => (v.1, u)
      project_embed := fun _ => rfl
      write_embed := fun _ _ => rfl }
  label := Sum.inr
  terminal := none

/-- The two machines share a stack, so the first halt transfers control without copying. -/
noncomputable def machine (tm₁ tm₂ : FinTM2)
    (bridge : tm₂.Γ tm₂.k₀ ≃ tm₁.Γ tm₁.k₁) : FinTM2 := by
  let _ := tm₁.kFin
  let _ := tm₂.kFin
  let _ := tm₁.ΛFin
  let _ := tm₂.ΛFin
  let _ := tm₁.σFin
  let _ := tm₂.σFin
  exact
    { K := GluedK tm₁ tm₂
      kDecidableEq := inferInstanceAs (DecidableEq (tm₁.K ⊕ {k : tm₂.K // k ≠ tm₂.k₀}))
      kFin := inferInstanceAs (Fintype (tm₁.K ⊕ {k : tm₂.K // k ≠ tm₂.k₀}))
      k₀ := .inl tm₁.k₀
      k₁ := rightIndex tm₁ tm₂ tm₂.k₁
      Γ := GluedΓ tm₁ tm₂
      Λ := tm₁.Λ ⊕ tm₂.Λ
      main := .inl tm₁.main
      ΛFin := inferInstance
      σ := tm₁.σ × tm₂.σ
      initialState := (tm₁.initialState, tm₂.initialState)
      σFin := inferInstance
      Γk₀Fin := tm₁.Γk₀Fin
      m := Sum.elim (fun l => (leftTranslation tm₁ tm₂).stmt (tm₁.m l))
        (fun l => (rightTranslation tm₁ tm₂ bridge).stmt (tm₂.m l)) }

theorem initList_eq (tm : FinTM2) (L : List (tm.Γ tm.k₀)) :
    initList tm L =
      ⟨some tm.main, tm.initialState, Function.update (fun _ => []) tm.k₀ L⟩ := by
  unfold initList
  congr 1
  funext k
  by_cases h : k = tm.k₀
  · subst k
    simp
  · simp [Function.update, h]

theorem haltList_eq (tm : FinTM2) (L : List (tm.Γ tm.k₁)) :
    haltList tm L =
      ⟨none, tm.initialState, Function.update (fun _ => []) tm.k₁ L⟩ := by
  unfold haltList
  congr 1
  funext k
  by_cases h : k = tm.k₁
  · subst k
    simp
  · simp [Function.update, h]

theorem left_init (tm₁ tm₂ : FinTM2)
    (bridge : tm₂.Γ tm₂.k₀ ≃ tm₁.Γ tm₁.k₁) (L : List (tm₁.Γ tm₁.k₀)) :
    (leftTranslation tm₁ tm₂).cfg (initList tm₁ L) =
      initList (machine tm₁ tm₂ bridge) L := by
  let _ : DecidableEq (GluedK tm₁ tm₂) := (machine tm₁ tm₂ bridge).kDecidableEq
  refine Eq.trans ?_ (initList_eq (machine tm₁ tm₂ bridge) L).symm
  simp only [initList_eq]
  simp only [Translation.cfg, Translation.labelOption, leftTranslation,
    StackEmbedding.lift_update, StackEmbedding.lift_empty, leftStacks]
  exact congrArg (fun s : List (tm₁.Γ tm₁.k₀) =>
    (⟨some (.inl tm₁.main), (tm₁.initialState, tm₂.initialState),
      Function.update (fun _ => []) (.inl tm₁.k₀) s⟩ :
      TM2.Cfg (GluedΓ tm₁ tm₂) (tm₁.Λ ⊕ tm₂.Λ) (tm₁.σ × tm₂.σ))) (List.map_id L)

theorem phase_boundary (tm₁ tm₂ : FinTM2)
    (bridge : tm₂.Γ tm₂.k₀ ≃ tm₁.Γ tm₁.k₁)
    (L : List (tm₁.Γ tm₁.k₁)) :
    (leftTranslation tm₁ tm₂).cfg (haltList tm₁ L) =
      (rightTranslation tm₁ tm₂ bridge).cfg
        (initList tm₂ (L.map bridge.symm)) := by
  let _ : DecidableEq (GluedK tm₁ tm₂) := (machine tm₁ tm₂ bridge).kDecidableEq
  rw [haltList_eq, initList_eq]
  simp only [Translation.cfg, Translation.labelOption, leftTranslation, rightTranslation,
    StackEmbedding.lift_update, StackEmbedding.lift_empty]
  congr 1
  have hi : (rightStacks tm₁ tm₂ bridge).index tm₂.k₀ =
      (leftStacks tm₁ tm₂).index tm₁.k₁ := by
    change rightIndex tm₁ tm₂ tm₂.k₀ = .inl tm₁.k₁
    exact dif_pos rfl
  have he := update_map_heq hi ((rightStacks tm₁ tm₂ bridge).symbol tm₂.k₀)
    bridge (right_symbol_input tm₁ tm₂ bridge) (L.map bridge.symm)
  have hm : (L.map bridge.symm).map bridge = L := by simp
  have hu := congrArg (fun s : List (tm₁.Γ tm₁.k₁) =>
    Function.update (fun k : GluedK tm₁ tm₂ => ([] : List (GluedΓ tm₁ tm₂ k)))
      ((leftStacks tm₁ tm₂).index tm₁.k₁) s) hm
  have hid := congrArg (fun s : List (tm₁.Γ tm₁.k₁) =>
    Function.update (fun k : GluedK tm₁ tm₂ => ([] : List (GluedΓ tm₁ tm₂ k)))
      ((leftStacks tm₁ tm₂).index tm₁.k₁) s) (List.map_id L)
  exact hid.trans (he.trans hu).symm

theorem right_halt (tm₁ tm₂ : FinTM2)
    (bridge : tm₂.Γ tm₂.k₀ ≃ tm₁.Γ tm₁.k₁) (L : List (tm₂.Γ tm₂.k₁)) :
    (rightTranslation tm₁ tm₂ bridge).cfg (haltList tm₂ L) =
      haltList (machine tm₁ tm₂ bridge) (L.map ((rightStacks tm₁ tm₂ bridge).symbol tm₂.k₁)) := by
  let _ : DecidableEq (GluedK tm₁ tm₂) := (machine tm₁ tm₂ bridge).kDecidableEq
  simp only [haltList_eq]
  simp only [Translation.cfg, Translation.labelOption, rightTranslation,
    StackEmbedding.lift_update, StackEmbedding.lift_empty]
  rfl

/-- Sharing stacks preserves the sum of the two supplied time bounds. -/
noncomputable def outputsInTime (tm₁ tm₂ : FinTM2)
    (bridge : tm₂.Γ tm₂.k₀ ≃ tm₁.Γ tm₁.k₁)
    {L : List (tm₁.Γ tm₁.k₀)} {M : List (tm₁.Γ tm₁.k₁)}
    {N : List (tm₂.Γ tm₂.k₁)} {s t : ℕ}
    (h₁ : TM2OutputsInTime tm₁ L (some M) s)
    (h₂ : TM2OutputsInTime tm₂ (M.map bridge.symm) (some N) t) :
    TM2OutputsInTime (machine tm₁ tm₂ bridge) L
      (some (N.map ((rightStacks tm₁ tm₂ bridge).symbol tm₂.k₁))) (s + t) := by
  let tr₁ := leftTranslation tm₁ tm₂
  let tr₂ := rightTranslation tm₁ tm₂ bridge
  let tm := machine tm₁ tm₂ bridge
  letI : DecidableEq (GluedK tm₁ tm₂) := tm.kDecidableEq
  have hs₁ : ∀ a b, tm₁.step a = some b → tm.step (tr₁.cfg a) = some (tr₁.cfg b) :=
    fun _ _ h => tr₁.step_cfg tm₁.m tm.m (fun _ => rfl) h
  have hs₂ : ∀ a b, tm₂.step a = some b → tm.step (tr₂.cfg a) = some (tr₂.cfg b) :=
    fun _ _ h => tr₂.step_cfg tm₂.m tm.m (fun _ => rfl) h
  have e₁ := evalsToInTime_simulation tm₁.step tm.step tr₁.cfg hs₁ h₁
  have e₂ := evalsToInTime_simulation tm₂.step tm.step tr₂.cfg hs₂ h₂
  have eb : tr₁.cfg (haltList tm₁ M) = tr₂.cfg (initList tm₂ (M.map bridge.symm)) :=
    phase_boundary tm₁ tm₂ bridge M
  rw [eb] at e₁
  have e := StateTransition.EvalsToInTime.trans tm.step s t _ _ _ e₁ e₂
  change StateTransition.EvalsToInTime (machine tm₁ tm₂ bridge).step
    ((leftTranslation tm₁ tm₂).cfg (initList tm₁ L))
    (some ((rightTranslation tm₁ tm₂ bridge).cfg (haltList tm₂ N))) (t + s) at e
  rw [left_init, right_halt] at e
  change StateTransition.EvalsToInTime (machine tm₁ tm₂ bridge).step
    (initList (machine tm₁ tm₂ bridge) L)
    (some (haltList (machine tm₁ tm₂ bridge)
      (N.map ((rightStacks tm₁ tm₂ bridge).symbol tm₂.k₁)))) (s + t)
  simpa only [Nat.add_comm t s] using e

theorem natPolynomial_monotone (p : Polynomial ℕ) : Monotone p.eval := by
  intro a b hab
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa only [Polynomial.eval_add] using Nat.add_le_add hp hq
  | monomial n c =>
      simp only [Polynomial.eval_monomial]
      exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left hab n)

/-- A polynomial-time witness obtained by sharing the intermediate stack. -/
noncomputable def computer
    {α β γ αΓ βΓ γΓ : Type} {eα : α → List αΓ} {eβ : β → List βΓ}
    {eγ : γ → List γΓ} {f : α → β} {g : β → γ}
    (h₁ : TM2ComputableInPolyTime eα eβ f)
    (h₂ : TM2ComputableInPolyTime eβ eγ g) :
    TM2ComputableInPolyTime eα eγ (g ∘ f) := by
  let bridge := h₂.inputAlphabet.trans h₁.outputAlphabet.symm
  let tm := machine h₁.tm h₂.tm bridge
  let out := (rightStacks h₁.tm h₂.tm bridge).symbol h₂.tm.k₁
  refine
    { tm := tm
      inputAlphabet := h₁.inputAlphabet
      outputAlphabet := out.symm.trans h₂.outputAlphabet
      time := h₁.time + h₂.time.comp h₁.outputLengthPolynomial
      outputsFun := ?_ }
  intro a
  have hm :
      ((eβ (f a)).map h₁.outputAlphabet.invFun).map bridge.symm =
        (eβ (f a)).map h₂.inputAlphabet.invFun := by
    simp [bridge, List.map_map, Function.comp_def]
  have h₂' : TM2OutputsInTime h₂.tm
      (((eβ (f a)).map h₁.outputAlphabet.invFun).map bridge.symm)
      (some ((eγ (g (f a))).map h₂.outputAlphabet.invFun))
      (h₂.time.eval (eβ (f a)).length) := by
    rw [hm]
    exact h₂.outputsFun (f a)
  have e := outputsInTime h₁.tm h₂.tm bridge (h₁.outputsFun a) h₂'
  have hn :
      ((eγ (g (f a))).map h₂.outputAlphabet.invFun).map out =
        (eγ (g (f a))).map (out.symm.trans h₂.outputAlphabet).invFun := by
    rw [List.map_map]
    rfl
  have he : StateTransition.EvalsToInTime tm.step
      (initList tm ((eα a).map h₁.inputAlphabet.invFun))
      (some (haltList tm
        ((eγ (g (f a))).map (out.symm.trans h₂.outputAlphabet).invFun)))
      (h₁.time.eval (eα a).length + h₂.time.eval (eβ (f a)).length) := by
    change StateTransition.EvalsToInTime tm.step
      (initList tm ((eα a).map h₁.inputAlphabet.invFun))
      (some (haltList tm (((eγ (g (f a))).map h₂.outputAlphabet.invFun).map out)))
      (h₁.time.eval (eα a).length + h₂.time.eval (eβ (f a)).length) at e
    exact cast (congrArg (fun s : List (tm.Γ tm.k₁) =>
      StateTransition.EvalsToInTime tm.step
        (initList tm ((eα a).map h₁.inputAlphabet.invFun))
        (some (haltList tm s))
        (h₁.time.eval (eα a).length + h₂.time.eval (eβ (f a)).length)) hn) e
  refine
    { steps := he.steps
      evals_in_steps := he.evals_in_steps
      steps_le_m := ?_ }
  apply he.steps_le_m.trans
  simp only [Polynomial.eval_add, Polynomial.eval_comp]
  exact Nat.add_le_add_left
    (natPolynomial_monotone h₂.time (h₁.output_length_le_polynomial a)) _

end TM2Composition

/-- Polynomial-time TM2 computation is closed under composition, without extra axioms. -/
theorem polytime_comp
    {α β γ αΓ βΓ γΓ : Type} {eα : α → List αΓ} {eβ : β → List βΓ}
    {eγ : γ → List γΓ} {f : α → β} {g : β → γ}
    (h₁ : TM2ComputableInPolyTime eα eβ f)
    (h₂ : TM2ComputableInPolyTime eβ eγ g) :
    Nonempty (TM2ComputableInPolyTime eα eγ (g ∘ f)) :=
  ⟨TM2Composition.computer h₁ h₂⟩

end FactorAdapter

-- TM2Reverse.lean
namespace FactorAdapter

open Turing

namespace TM2Reverse

variable (Γ : Type) [Fintype Γ] [Inhabited Γ]

/-- Two stacks, one label, and one optional symbol of scratch state suffice to reverse a list.
The inhabited alphabet supplies a total push expression; it is used only after a successful pop. -/
def machine : FinTM2 where
  K := Bool
  k₀ := false
  k₁ := true
  Γ _ := Γ
  Λ := Unit
  main := ()
  σ := Option Γ
  initialState := none
  m _ :=
    .pop false (fun _ a => a)
      (.branch Option.isSome
        (.push true (fun a => a.getD default)
          (.load (fun _ => none) (.goto (fun _ => ()))))
        (.load (fun _ => none) .halt))

/-- At a loop boundary the scratch register is reset, with arbitrary unprocessed input and output. -/
def running (input output : List Γ) : (machine Γ).Cfg :=
  ⟨some (), none, fun k => bif k then output else input⟩

/-- The successful-pop branch transfers precisely one symbol and resets the register. -/
theorem step_cons (a : Γ) (input output : List Γ) :
    (machine Γ).step (running Γ (a :: input) output) =
      some (running Γ input (a :: output)) := by
  simp [FinTM2.step, machine, running, TM2.step, TM2.stepAux]
  congr 2
  funext k
  cases k <;> simp [Function.update]

/-- The empty-input branch halts, with the input cleaned and the register reset. -/
theorem step_nil (output : List Γ) :
    (machine Γ).step (running Γ [] output) =
      some (haltList (machine Γ) output) := by
  have hh : haltList (machine Γ) output =
      (⟨none, none, fun k => bif k then output else []⟩ : (machine Γ).Cfg) := by
    change (⟨none, none, _⟩ : (machine Γ).Cfg) = ⟨none, none, _⟩
    congr 1
    funext k
    cases k <;> rfl
  rw [hh]
  simp [FinTM2.step, machine, running, TM2.step, TM2.stepAux]
  congr 2
  funext k
  cases k <;> simp [Function.update]

theorem initList_eq_running (input : List Γ) :
    initList (machine Γ) input = running Γ input [] := by
  change (⟨some (), none, _⟩ : (machine Γ).Cfg) = ⟨some (), none, _⟩
  congr 1
  funext k
  cases k <;> rfl

/-- After processing any prefix, its reversal has been prepended to the old output,
while the remaining input and the reset scratch register are preserved exactly. -/
theorem iterate_prefix (processed remainder output : List Γ) :
    (fun o : Option (machine Γ).Cfg => o.bind (machine Γ).step)^[processed.length]
      (some (running Γ (processed ++ remainder) output)) =
        some (running Γ remainder (processed.reverse ++ output)) := by
  induction processed generalizing output with
  | nil => rfl
  | cons a processed ih =>
      rw [List.length_cons, Function.iterate_succ_apply]
      change (fun o : Option (machine Γ).Cfg => o.bind (machine Γ).step)^[processed.length]
        ((machine Γ).step (running Γ (a :: (processed ++ remainder)) output)) = _
      rw [step_cons, ih]
      simp [List.reverse_cons, List.append_assoc]

/-- Every remaining symbol takes one step, followed by precisely one empty-pop halt step. -/
theorem iterate_halt (input output : List Γ) :
    (fun o : Option (machine Γ).Cfg => o.bind (machine Γ).step)^[input.length + 1]
      (some (running Γ input output)) =
        some (haltList (machine Γ) (input.reverse ++ output)) := by
  have h := iterate_prefix Γ input [] output
  simp only [List.append_nil] at h
  rw [Function.iterate_succ_apply', h]
  exact step_nil Γ _

/-- The actual reversing machine reaches the exact bundled halt configuration in `length + 1`. -/
def outputsInTime (input : List Γ) :
    TM2OutputsInTime (machine Γ) input (some input.reverse) (input.length + 1) where
  steps := input.length + 1
  evals_in_steps := by
    change (fun o : Option (machine Γ).Cfg => o.bind (machine Γ).step)^[input.length + 1]
      (some (initList (machine Γ) input)) =
        some (haltList (machine Γ) input.reverse)
    rw [initList_eq_running]
    simpa only [List.append_nil] using iterate_halt Γ input []
  steps_le_m := le_rfl

/-- A concrete polynomial-time witness with identity input/output encodings and time `X + 1`. -/
noncomputable def computer :
    TM2ComputableInPolyTime (id : List Γ → List Γ) id List.reverse where
  tm := machine Γ
  inputAlphabet := Equiv.refl Γ
  outputAlphabet := Equiv.refl Γ
  time := Polynomial.X + 1
  outputsFun input := by
    simpa [machine] using outputsInTime Γ input

end TM2Reverse

/-- List reversal over a finite inhabited alphabet is computed by an explicit finite TM2. -/
theorem polytime_reverse (Γ : Type) [Fintype Γ] [Inhabited Γ] :
    Nonempty (TM2ComputableInPolyTime (id : List Γ → List Γ) id List.reverse) :=
  ⟨TM2Reverse.computer Γ⟩

end FactorAdapter

-- InstanceEncodingAdapter.lean
namespace FactorAdapter

open Turing

namespace InstanceEncodingAdapter

/-- A comma terminates a field, including an empty field. -/
def reencodeSymbol : Computability.Γ' → List Bool
  | .bit b => [true, b]
  | .comma => [false]
  | .blank | .bra | .ket => []

/-- The literal delimiter encoding, without any arithmetic interpretation. -/
def reencodeWord (word : List Computability.Γ') : List Bool :=
  word.flatMap reencodeSymbol

theorem reencodeWord_length_le (word : List Computability.Γ') :
    (reencodeWord word).length ≤ 2 * word.length := by
  induction word with
  | nil => simp [reencodeWord]
  | cons a word ih =>
      cases a <;> simp [reencodeWord, reencodeSymbol] at * <;> omega

def stackAlphabet : Bool → Type
  | false => Computability.Γ'
  | true => Bool

def isBit : Option Computability.Γ' → Bool
  | some (.bit _) => true
  | _ => false

def bitValue : Option Computability.Γ' → Bool
  | some (.bit b) => b
  | _ => false

def isComma : Option Computability.Γ' → Bool
  | some .comma => true
  | _ => false

/-- One pop and zero, one, or two pushes per loop. Both exits reset the scratch register.
The output is accumulated in reverse order. -/
def reverseMachine : FinTM2 where
  K := Bool
  k₀ := false
  k₁ := true
  Γ := stackAlphabet
  Γk₀Fin := inferInstanceAs (Fintype Computability.Γ')
  Λ := Unit
  main := ()
  σ := Option Computability.Γ'
  initialState := none
  m _ :=
    .pop false (fun _ a => a)
      (.branch Option.isSome
        (.branch isBit
          (.push true (fun _ => true)
            (.push true bitValue
              (.load (fun _ => none) (.goto (fun _ => ())))))
          (.branch isComma
            (.push true (fun _ => false)
              (.load (fun _ => none) (.goto (fun _ => ()))))
            (.load (fun _ => none) (.goto (fun _ => ())))))
        (.load (fun _ => none) .halt))

def running (input : List Computability.Γ') (output : List Bool) :
    reverseMachine.Cfg :=
  ⟨some (), none, fun k => match k with | false => input | true => output⟩

theorem step_cons (a : Computability.Γ') (input : List Computability.Γ')
    (output : List Bool) :
    reverseMachine.step (running (a :: input) output) =
      some (running input ((reencodeSymbol a).reverse ++ output)) := by
  cases a <;>
    simp [FinTM2.step, reverseMachine, running, TM2.step, TM2.stepAux,
      stackAlphabet, isBit, bitValue, isComma, reencodeSymbol]
  all_goals
    congr 2
    funext k
    cases k <;> simp [Function.update]

theorem step_nil (output : List Bool) :
    reverseMachine.step (running [] output) =
      some (haltList reverseMachine output) := by
  have hh : haltList reverseMachine output =
      (⟨none, none, fun k => match k with | false => [] | true => output⟩ :
        reverseMachine.Cfg) := by
    change (⟨none, none, _⟩ : reverseMachine.Cfg) = ⟨none, none, _⟩
    congr 1
    funext k
    cases k <;> rfl
  rw [hh]
  simp [FinTM2.step, reverseMachine, running, TM2.step, TM2.stepAux, stackAlphabet]
  congr 2
  funext k
  cases k <;> simp [Function.update]

theorem initList_eq_running (input : List Computability.Γ') :
    initList reverseMachine input = running input [] := by
  change (⟨some (), none, _⟩ : reverseMachine.Cfg) = ⟨some (), none, _⟩
  congr 1
  funext k
  cases k <;> rfl

/-- A processed prefix has been removed, and exactly its reversed encoding was emitted. -/
theorem iterate_prefix (processed remainder : List Computability.Γ')
    (output : List Bool) :
    (fun o : Option reverseMachine.Cfg => o.bind reverseMachine.step)^[processed.length]
      (some (running (processed ++ remainder) output)) =
        some (running remainder ((reencodeWord processed).reverse ++ output)) := by
  induction processed generalizing output with
  | nil => rfl
  | cons a processed ih =>
      rw [List.length_cons, Function.iterate_succ_apply]
      change (fun o : Option reverseMachine.Cfg => o.bind reverseMachine.step)^[processed.length]
        (reverseMachine.step (running (a :: (processed ++ remainder)) output)) = _
      rw [step_cons, ih]
      simp [reencodeWord, List.reverse_append, List.append_assoc]

/-- Exact cleanup, reset state, and halt after one additional empty pop. -/
theorem iterate_halt (input : List Computability.Γ') (output : List Bool) :
    (fun o : Option reverseMachine.Cfg => o.bind reverseMachine.step)^[input.length + 1]
      (some (running input output)) =
        some (haltList reverseMachine ((reencodeWord input).reverse ++ output)) := by
  have h := iterate_prefix input [] output
  simp only [List.append_nil] at h
  rw [Function.iterate_succ_apply', h]
  exact step_nil _

def reverseOutputsInTime (input : List Computability.Γ') :
    TM2OutputsInTime reverseMachine input
      (some (reencodeWord input).reverse) (input.length + 1) where
  steps := input.length + 1
  evals_in_steps := by
    change (fun o : Option reverseMachine.Cfg => o.bind reverseMachine.step)^[input.length + 1]
      (some (initList reverseMachine input)) =
        some (haltList reverseMachine (reencodeWord input).reverse)
    rw [initList_eq_running]
    simpa only [List.append_nil] using iterate_halt input []
  steps_le_m := le_rfl

noncomputable def reverseComputer :
    TM2ComputableInPolyTime (id : List Computability.Γ' → List Computability.Γ')
      (id : List Bool → List Bool) (fun input => (reencodeWord input).reverse) where
  tm := reverseMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := Polynomial.X + 1
  outputsFun input := by
    simpa [reverseMachine, stackAlphabet] using reverseOutputsInTime input

/-- The second pass is the checked Bool reversal; the intermediate stack is shared. -/
noncomputable def machine : FinTM2 :=
  TM2Composition.machine reverseMachine (TM2Reverse.machine Bool) (Equiv.refl Bool)

noncomputable def outputSymbol :
    Bool ≃ machine.Γ machine.k₁ :=
  (TM2Composition.rightStacks reverseMachine (TM2Reverse.machine Bool)
    (Equiv.refl Bool)).symbol (TM2Reverse.machine Bool).k₁

/-- The actual composed machine computes the forward encoding in at most `3n + 2` steps. -/
noncomputable def outputsInTime (input : List Computability.Γ') :
    TM2OutputsInTime machine input
      (some ((reencodeWord input).map outputSymbol)) (3 * input.length + 2) := by
  have h₂ : TM2OutputsInTime (TM2Reverse.machine Bool)
      (((reencodeWord input).reverse).map (Equiv.refl Bool).symm)
      (some (reencodeWord input))
      ((reencodeWord input).length + 1) := by
    simpa [TM2Reverse.machine] using
      TM2Reverse.outputsInTime Bool (reencodeWord input).reverse
  have h := TM2Composition.outputsInTime reverseMachine (TM2Reverse.machine Bool)
    (Equiv.refl Bool) (reverseOutputsInTime input) h₂
  refine
    { steps := h.steps
      evals_in_steps := h.evals_in_steps
      steps_le_m := h.steps_le_m.trans ?_ }
  have hl := reencodeWord_length_le input
  omega

/-- Identity encodings on words, explicit alphabet equivalences, and time `3X + 2`. -/
noncomputable def computer :
    TM2ComputableInPolyTime (id : List Computability.Γ' → List Computability.Γ')
      (id : List Bool → List Bool) reencodeWord where
  tm := machine
  inputAlphabet := Equiv.refl _
  outputAlphabet := outputSymbol.symm
  time := 3 * Polynomial.X + 2
  outputsFun input := by
    convert outputsInTime input using 1
    congr 1
    · exact List.map_id input
    · simp

theorem polytime_reencodeWord :
    Nonempty (TM2ComputableInPolyTime
      (id : List Computability.Γ' → List Computability.Γ')
      (id : List Bool → List Bool) reencodeWord) :=
  ⟨computer⟩

end InstanceEncodingAdapter
end FactorAdapter

/-
规约分三步。先在变量与子句组成的表格上选取布尔值。列的循环移位迫使
同一变量的选择一致，检查端口则要求每个子句至少有一个真文字。
接着用私有顶点和共享顶点把这些置换条件转化为分块条件。加入颜色轮换的
完整副本提高最小度，由每个副本的加权计数取等推出原有分块条件。
最后按表格坐标和有限角色排列顶点，逐行生成邻接矩阵并转换到题目的编码。
-/
namespace FactorProof
open LocalBitstring LocalBitstring.BitstringEncoding LocalBitstring.ComplexityTheory
open PolyTimeLib PolyTimeRatLib RawBridge Turing
open FactorAdapter FactorAdapter.InstanceEncodingAdapter
open OMA.S_opg_complexity_of_the_h_factor_problem

private lemma pt_fst {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]
    {f : α → β × γ} (hf : IsPolyTime f) : IsPolyTime (fun x => (f x).1) :=
  isPolyTime_comp (β := β × γ) hf isPolyTime_fst

private lemma pt_snd {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]
    {f : α → β × γ} (hf : IsPolyTime f) : IsPolyTime (fun x => (f x).2) :=
  isPolyTime_comp (β := β × γ) hf isPolyTime_snd

private lemma pt_addNat {α : Type} [BitstringEncoding α] {a b : α → ℕ}
    (ha : IsPolyTime a) (hb : IsPolyTime b) : IsPolyTime (fun x => a x + b x) :=
  isPolyTime_comp (β := ℕ × ℕ) (isPolyTime_pair ha hb) isPolyTime_addNat

private lemma pt_subNat {α : Type} [BitstringEncoding α] {a b : α → ℕ}
    (ha : IsPolyTime a) (hb : IsPolyTime b) : IsPolyTime (fun x => a x - b x) :=
  isPolyTime_comp (β := ℕ × ℕ) (isPolyTime_pair ha hb) isPolyTime_subNat

private lemma pt_mulNat {α : Type} [BitstringEncoding α] {a b : α → ℕ}
    (ha : IsPolyTime a) (hb : IsPolyTime b) : IsPolyTime (fun x => a x * b x) :=
  isPolyTime_comp (β := ℕ × ℕ) (isPolyTime_pair ha hb) isPolyTime_mulNat

private lemma pt_modNat {α : Type} [BitstringEncoding α] {a b : α → ℕ}
    (ha : IsPolyTime a) (hb : IsPolyTime b) : IsPolyTime (fun x => a x % b x) :=
  isPolyTime_comp (β := ℕ × ℕ) (isPolyTime_pair ha hb) isPolyTime_modNat

private lemma pt_leNat {α : Type} [BitstringEncoding α] {a b : α → ℕ}
    (ha : IsPolyTime a) (hb : IsPolyTime b) : IsPolyTime (fun x => decide (a x ≤ b x)) :=
  isPolyTime_comp (β := ℕ × ℕ) (isPolyTime_pair ha hb) isPolyTime_leNat

private lemma pt_eqNat {α : Type} [BitstringEncoding α] {a b : α → ℕ}
    (ha : IsPolyTime a) (hb : IsPolyTime b) : IsPolyTime (fun x => decide (a x = b x)) :=
  isPolyTime_comp (β := ℕ × ℕ) (isPolyTime_pair ha hb) isPolyTime_eqNat

private lemma pt_getD {α β : Type} [BitstringEncoding α] [BitstringEncoding β] (d : β)
    {f : α → List β} {i : α → ℕ} (hf : IsPolyTime f) (hi : IsPolyTime i) :
    IsPolyTime (fun x => (f x)[i x]?.getD d) :=
  isPolyTime_comp (β := List β × ℕ) (isPolyTime_pair hf hi) (isPolyTime_listGetD d)

section
variable {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
lemma pt_append {f g : α → List β} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun x => f x ++ g x) :=
  isPolyTime_comp (isPolyTime_pair hf hg) isPolyTime_append
lemma pt_one {f : α → β} (hf : IsPolyTime f) : IsPolyTime (fun x => [f x]) :=
  isPolyTime_comp hf isPolyTime_singleton
lemma pt_len {f : α → List β} (hf : IsPolyTime f) : IsPolyTime (fun x => (f x).length) :=
  isPolyTime_comp hf isPolyTime_listLength
lemma pt_and {f g : α → Bool} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun x => f x && g x) :=
  isPolyTime_comp (isPolyTime_pair hf hg) isPolyTime_and
lemma pt_or {f g : α → Bool} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun x => f x || g x) :=
  isPolyTime_comp (isPolyTime_pair hf hg) isPolyTime_or
lemma pt_fold (init : β) {step : β → α → β}
    (hs : IsPolyTime (fun p : β × α => step p.1 p.2))
    (k : ℕ) (hb : ∀ l : List α, (bitEncode (l.foldl step init)).length ≤
      k * ((bitEncode l).length + 1)) :
    IsPolyTime (fun l : List α => l.foldl step init) := by
  have h : IsPolyTime (fun p : Bool × List α => p.2.foldl step init) := by
    refine isPolyTime_foldlCtx (step := fun p => step p.1.2 p.2)
      (isPolyTime_const init) (isPolyTime_comp (isPolyTime_pair
        (pt_snd isPolyTime_fst) isPolyTime_snd) hs)
      (Polynomial.C k * (Polynomial.X + 1)) ?_
    intro b l r
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_one, bitEncode_pair, bitEncode_append, List.length_append]
    exact (hb l).trans (Nat.mul_le_mul_left _ (by omega))
  exact isPolyTime_comp (β := Bool × List α) (isPolyTime_pair (isPolyTime_const false) isPolyTime_id) h
end

lemma pt_read : IsPolyTime ofBitsMSB := by
  have ht : IsPolyTime (fun b : Bool => b.toNat) := by
    have he : Bool.toNat = fun b => if b then 1 else 0 := by funext b; cases b <;> rfl
    rw [he]
    exact isPolyTime_ite isPolyTime_id (isPolyTime_const _) (isPolyTime_const _)
  refine pt_fold 0 (step := fun (x : ℕ) (b : Bool) => 2 * x + b.toNat)
    (pt_addNat (pt_mulNat (isPolyTime_const _) isPolyTime_fst)
      (isPolyTime_comp isPolyTime_snd ht)) 1 ?_
  intro l
  have h := encodeNat_length_le_of_lt_two_pow _ _ (ofBitsMSB_lt_two_pow l)
  change (Computability.encodeNat (ofBitsMSB l)).length ≤ _
  rw [bitEncode_listBool_len]
  omega

abbrev Clause := List (ℕ × Bool)
abbrev Parse := Bool × Bool × List Bool × ℕ × Clause × CNF
def start : Parse := (true, false, [], 0, [], [])
def ready (f : CNF) : Parse := (false, false, [], 0, [], f)
def digit (p : Parse) (b : Bool) : Parse :=
  let d := p.2.2.1
  let n := p.2.2.2.1
  let a := p.2.2.2.2.1
  let f := p.2.2.2.2.2
  let a' := a ++ [(ofBitsMSB d, b)]
  if p.2.1 then
    if decide (n = 1) then ready (f ++ [a'])
    else (false, false, [], n - 1, a', f)
  else (p.1, false, [b] ++ d, n, a, f)
def mark (p : Parse) : Parse :=
  let d := p.2.2.1
  let n := p.2.2.2.1
  let a := p.2.2.2.2.1
  let f := p.2.2.2.2.2
  if p.1 then ready []
  else if decide (n = 0) then
    if decide (ofBitsMSB d = 0) then ready (f ++ [[]])
    else (false, false, [], ofBitsMSB d, [], f)
  else (false, true, d, n, a, f)
def scan (s : Bool × Parse) (b : Bool) : Bool × Parse :=
  if s.1 then (false, digit s.2 b)
  else if b then (true, s.2) else (false, mark s.2)

lemma pt_ready : IsPolyTime ready :=
  isPolyTime_pair (isPolyTime_const _) (isPolyTime_pair (isPolyTime_const _)
    (isPolyTime_pair (isPolyTime_const _) (isPolyTime_pair (isPolyTime_const _)
      (isPolyTime_pair (isPolyTime_const _) isPolyTime_id))))

set_option maxHeartbeats 800000 in
lemma pt_digit : IsPolyTime (fun s : Parse × Bool => digit s.1 s.2) := by
  have hp := isPolyTime_fst (α := Parse) (β := Bool)
  have hb := isPolyTime_snd (α := Parse) (β := Bool)
  have hd := pt_fst (pt_snd (pt_snd hp))
  have hn := pt_snd (pt_snd (pt_snd hp))
  have hf := pt_snd (pt_snd hn)
  have h := pt_append (pt_fst (pt_snd hn))
    (pt_one (isPolyTime_pair (isPolyTime_comp hd pt_read) hb))
  exact isPolyTime_ite (pt_fst (pt_snd hp))
    (isPolyTime_ite (pt_eqNat (pt_fst hn) (isPolyTime_const 1))
      (isPolyTime_comp (pt_append hf (pt_one h)) pt_ready)
      (isPolyTime_pair (isPolyTime_const false) (isPolyTime_pair (isPolyTime_const false)
        (isPolyTime_pair (isPolyTime_const ([] : List Bool)) (isPolyTime_pair
          (pt_subNat (pt_fst hn) (isPolyTime_const 1)) (isPolyTime_pair h hf))))))
    (isPolyTime_pair (pt_fst hp) (isPolyTime_pair (isPolyTime_const false)
      (isPolyTime_pair (pt_append (pt_one hb) hd) hn)))

set_option maxHeartbeats 800000 in
lemma pt_mark : IsPolyTime mark := by
  have hp := isPolyTime_id (α := Parse)
  have hd := pt_snd (pt_snd hp)
  have hv := isPolyTime_comp (pt_fst hd) pt_read
  have hf := pt_snd (pt_snd (pt_snd hd))
  exact isPolyTime_ite (pt_fst hp) (isPolyTime_const (ready []))
    (isPolyTime_ite (pt_eqNat (pt_fst (pt_snd hd)) (isPolyTime_const 0))
      (isPolyTime_ite (pt_eqNat hv (isPolyTime_const 0))
        (isPolyTime_comp (pt_append hf (isPolyTime_const [[]])) pt_ready)
        (isPolyTime_pair (isPolyTime_const false) (isPolyTime_pair (isPolyTime_const false)
          (isPolyTime_pair (isPolyTime_const ([] : List Bool)) (isPolyTime_pair hv
            (isPolyTime_pair (isPolyTime_const ([] : Clause)) hf))))))
      (isPolyTime_pair (isPolyTime_const false) (isPolyTime_pair (isPolyTime_const true) hd)))

def cost (p : Parse) :=
  10 * p.2.2.1.length + 2 * (bitEncode p.2.2.2.1).length +
    2 * (bitEncode p.2.2.2.2.1).length + (bitEncode p.2.2.2.2.2).length

set_option maxHeartbeats 800000 in
lemma scan_bound (s : Bool × Parse) (b : Bool) : cost (scan s b).2 ≤ cost s.2 + 12 := by
  rcases s with ⟨u,h,w,d,n,a,f⟩
  have h1 := encodeNat_length_le_of_lt_two_pow _ _ (ofBitsMSB_lt_two_pow d)
  have h2 := encodeNat_length_mono (Nat.sub_le n 1)
  have h0 : (Computability.encodeNat 0).length = 0 := rfl
  simp only [scan, digit, mark, ready]
  split_ifs <;> simp only [cost, List.singleton_append, List.length_cons, List.length_nil,
    bitEncode_append, bitEncode_singleton, bitEncode_pair, bitEncode_bool,
    bitEncode_nil, List.length_append, length_delimit, bitEncode_nat_eq] <;> omega

def parse (xs : List Bool) : CNF := (xs.foldl scan (false,start)).2.2.2.2.2.2
lemma pt_parse : IsPolyTime parse := by
  have hs : IsPolyTime (fun x : (Bool × Parse) × Bool => scan x.1 x.2) :=
    isPolyTime_ite (pt_fst isPolyTime_fst)
      (isPolyTime_pair (isPolyTime_const false) (isPolyTime_comp
        (isPolyTime_pair (pt_snd isPolyTime_fst) isPolyTime_snd) pt_digit))
      (isPolyTime_ite isPolyTime_snd
        (isPolyTime_pair (isPolyTime_const true) (pt_snd isPolyTime_fst))
        (isPolyTime_pair (isPolyTime_const false)
          (isPolyTime_comp (pt_snd isPolyTime_fst) pt_mark)))
  have h : IsPolyTime (fun xs : List Bool => xs.foldl scan (false,start)) := by
    refine pt_fold _ hs 20 ?_
    intro l
    have hc : cost (l.foldl scan (false,start)).2 ≤ 12 * l.length := by
      induction l using List.reverseRecOn with
      | nil => exact le_refl 0
      | append_singleton l b ih =>
        rw [List.foldl_append, List.foldl_cons, List.foldl_nil, List.length_append]
        have := scan_bound (l.foldl scan (false,start)) b
        simp only [List.length_singleton]; omega
    rw [bitEncode_listBool_len]
    generalize l.foldl scan (false,start) = s at *
    rcases s with ⟨u,h,w,d,n,a,f⟩
    simp only [cost, bitEncode_pair, List.length_append, length_delimit,
      bitEncode_bool, List.length_cons, List.length_nil, bitEncode_listBool_len] at *
    omega
  exact pt_snd (pt_snd (pt_snd (pt_snd (pt_snd (pt_snd h)))))


abbrev litWord (x : ℕ × Bool) : List Alphabet := encodeNat x.1 ++ [.bit x.2]
def run (s : Parse) (l : List Alphabet) := (reencodeWord l).foldl scan (false,s)

lemma run_add (s t : Parse) (x y : List Alphabet) (h : run s x = (false,t)) :
    run s (x ++ y) = run t y := by
  unfold run reencodeWord at *
  rw [List.flatMap_append, List.foldl_append, h]

lemma run_bits (h : Bool) (d l : List Bool) (n : ℕ) (a : Clause) (f : CNF) :
    run (h,false,d,n,a,f) (l.map Computability.Γ'.bit ++ [.comma]) =
      (false,mark (h,false,l.reverse ++ d,n,a,f)) := by
  induction l generalizing d with
  | nil => rfl
  | cons b l ih =>
    rw [List.map_cons, List.cons_append, List.reverse_cons, List.append_assoc]
    exact ih (b :: d)

lemma run_num (h : Bool) (n v : ℕ) (a : Clause) (f : CNF) :
    run (h,false,[],n,a,f) (encodeNat v) =
      (false,mark (h,false,(Computability.encodeNat v).reverse,n,a,f)) := by
  simpa only [encodeNat, List.append_nil] using run_bits h [] (Computability.encodeNat v) n a f

lemma run_clause (a : Clause) (f : CNF) (acc : Clause) (ha : a ≠ []) :
    run (false,false,[],a.length,acc,f) (a.flatMap litWord) =
      (false,ready (f ++ [acc ++ a])) := by
  induction a generalizing acc with
  | nil => contradiction
  | cons x xs ih =>
    rw [List.flatMap_cons, litWord, List.append_assoc, List.length_cons,
      run_add _ _ _ _ (run_num _ _ _ _ _)]
    simp only [mark, Bool.false_eq_true, decide_eq_true_eq, Nat.succ_ne_zero, if_false]
    rw [run_add _ (digit (false,true,(Computability.encodeNat x.1).reverse,xs.length + 1,acc,f) x.2) [.bit x.2] _ (by rfl)]
    simp only [digit, ofBitsMSB_reverse, ofBitsLE_encodeNat, if_true, decide_eq_true_eq]
    cases xs with
    | nil => rfl
    | cons y ys =>
      rw [if_neg (show (y :: ys).length + 1 ≠ 1 by simp), Nat.add_sub_cancel]
      simpa only [List.append_assoc, List.singleton_append] using ih (acc ++ [x]) (by simp)

lemma run_all (f acc : CNF) :
    run (ready acc) (f.flatMap (encodeList litWord)) = (false,ready (acc ++ f)) := by
  induction f generalizing acc with
  | nil => simp [run, reencodeWord]
  | cons a f ih =>
    rw [ready, List.flatMap_cons, encodeList, List.append_assoc,
      run_add _ _ _ _ (run_num false 0 a.length [] acc)]
    simp only [mark, Bool.false_eq_true, decide_eq_true_eq, if_false, if_true,
      ofBitsMSB_reverse, ofBitsLE_encodeNat]
    by_cases h : a = []
    · subst a
      have e := ih (acc ++ [[]])
      rw [List.append_assoc] at e
      exact e
    · rw [if_neg (by simpa using h), run_add _ _ _ _ (run_clause a acc [] h)]
      simpa [List.append_assoc] using ih (acc ++ [a])

lemma parsed (f : CNF) : parse (reencodeWord (encodeCNF f)) = f := by
  have h : run start (encodeCNF f) = (false,ready f) := by
    change run start (encodeNat f.length ++ f.flatMap (encodeList litWord)) = _
    rw [start, run_add _ _ _ _ (run_num true 0 f.length [] [])]
    exact run_all f []
  change (run start (encodeCNF f)).2.2.2.2.2.2 = f
  rw [h]; rfl


section
variable {α : Type} [BitstringEncoding α] [DecidableEq α] [BEq α] [LawfulBEq α]
lemma pt_mem (he : IsPolyTime (fun p : α × α => decide (p.1 = p.2))) :
    IsPolyTime (fun p : α × List α => decide (p.1 ∈ p.2)) := by
  have hm : IsPolyTime (fun p : α × List α =>
      p.2.flatMap fun a => if decide (p.1 = a) then [true] else []) :=
    isPolyTime_flatMapCtx (h := fun p => if decide (p.1.1 = p.2) then [true] else [])
      isPolyTime_snd (isPolyTime_ite
        (isPolyTime_comp (isPolyTime_pair (pt_fst isPolyTime_fst) isPolyTime_snd) he)
        (isPolyTime_const _) (isPolyTime_const _))
  have h := pt_leNat (isPolyTime_const 1) (pt_len hm)
  convert h using 1
  funext p
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, Nat.one_le_iff_ne_zero, ne_eq, List.length_eq_zero_iff]
  simp [List.flatMap_eq_nil_iff]
end

def fresh (l : List ℕ) (n : ℕ) := if decide (n ∈ l) then l else [n] ++ l
def clauses (f : CNF) : CNF := [(0,true),(0,false)] :: f
def keys (f : CNF) := ((clauses f).flatten.map Prod.fst).foldl fresh []
lemma fresh_prop (l acc : List ℕ) (ha : acc.Nodup) :
    (l.foldl fresh acc).Nodup ∧ ∀ n, n ∈ l.foldl fresh acc ↔ n ∈ l ∨ n ∈ acc := by
  induction l generalizing acc with
  | nil => simp [ha]
  | cons x l ih =>
    rw [List.foldl_cons]
    have hh : (fresh acc x).Nodup := by
      by_cases h : x ∈ acc <;> simp [fresh,h,ha]
    refine ⟨(ih _ hh).1, fun n => ?_⟩
    rw [(ih _ hh).2, List.mem_cons]
    by_cases h : x ∈ acc <;> simp [fresh,h] <;> grind
lemma keys_nd (f : CNF) : (keys f).Nodup := (fresh_prop _ [] (by simp)).1
lemma keys_mem {f : CNF} {a : Clause} {x : ℕ × Bool}
    (ha : a ∈ clauses f) (hx : x ∈ a) : x.1 ∈ keys f := by
  exact ((fresh_prop _ [] (by simp)).2 _).mpr
    (.inl (List.mem_map.mpr ⟨x,List.mem_flatten.mpr ⟨a,ha,hx⟩,rfl⟩))
lemma keys_pos (f : CNF) : 0 < (keys f).length :=
  List.length_pos_of_mem (keys_mem (f := f) (a := [(0,true),(0,false)])
    (x := (0,true)) (by simp [clauses]) (by simp))

lemma pt_clauses : IsPolyTime clauses :=
  pt_append (isPolyTime_const [[(0,true),(0,false)]]) isPolyTime_id

lemma pt_keys : IsPolyTime keys := by
  have hs : IsPolyTime (fun p : List ℕ × ℕ => fresh p.1 p.2) :=
    isPolyTime_ite (isPolyTime_comp (isPolyTime_pair isPolyTime_snd isPolyTime_fst)
      (pt_mem isPolyTime_eqNat)) isPolyTime_fst (pt_append (pt_one isPolyTime_snd) isPolyTime_fst)
  have hf : IsPolyTime (fun l : List ℕ => l.foldl fresh []) := by
    refine pt_fold _ hs 1 ?_
    intro l
    induction l using List.reverseRecOn with
    | nil => simp
    | append_singleton l n ih =>
      rw [List.foldl_append,List.foldl_cons,List.foldl_nil,fresh]
      split <;> simp only [bitEncode_append,List.length_append] <;> omega
  have hm : IsPolyTime (fun f => (clauses f).flatten.map Prod.fst) := by
    have hh := isPolyTime_comp pt_clauses
      (isPolyTime_flatMap (isPolyTime_id (α := Clause)))
    simpa only [Function.comp_def, List.flatMap_id] using
      isPolyTime_comp hh (isPolyTime_map isPolyTime_fst)
  exact isPolyTime_comp (β := List ℕ) (f := fun f => (clauses f).flatten.map Prod.fst) hm hf

lemma pt_litMem : IsPolyTime (fun p : (ℕ × Bool) × Clause => decide (p.1 ∈ p.2)) := by
  apply pt_mem
  have hb : IsPolyTime (fun p : Bool × Bool => decide (p.1 = p.2)) := by
    have e : (fun p : Bool × Bool => decide (p.1 = p.2)) =
        (fun p => if p.1 then p.2 else !p.2) := by
      funext ⟨a,b⟩; cases a <;> cases b <;> rfl
    rw [e]
    exact isPolyTime_ite isPolyTime_fst isPolyTime_snd (isPolyTime_comp isPolyTime_snd isPolyTime_not)
  have e : (fun p : (ℕ × Bool) × ℕ × Bool => decide (p.1 = p.2)) =
      fun p => decide (p.1.1 = p.2.1) && decide (p.1.2 = p.2.2) := by
    funext p; simp [Prod.ext_iff]
  rw [e]
  exact pt_and (pt_eqNat (pt_fst isPolyTime_fst) (pt_fst isPolyTime_snd))
    (isPolyTime_comp (isPolyTime_pair (pt_snd isPolyTime_fst) (pt_snd isPolyTime_snd)) hb)


def tag (b : Bool) := [true,b]
def word (n : ℕ) (l : List Bool) := (Computability.encodeNat n).flatMap tag ++
  false :: l.flatMap tag
def matrix (g : GraphInput) := (List.ofFn fun i => List.ofFn fun j => g.adjacency i j).flatten
lemma matrix_eq (g : GraphInput) :
    encodeGraph g = encodeNat g.order ++ (matrix g).map Computability.Γ'.bit := by
  simp [encodeGraph, matrix, List.map_flatten, List.map_ofFn, Function.comp_def]

namespace Output
def alphabet : Bool → Type
  | false => Bool
  | true => Alphabet
def mach : FinTM2 where
  K := Bool
  k₀ := false
  k₁ := true
  Γ := alphabet
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  Λ := Unit
  main := ()
  σ := Option Bool
  initialState := none
  m _ :=
    .pop false (fun _ a => a)
      (.branch Option.isSome
        (.branch (fun a => a.getD false)
          (.pop false (fun _ a => a)
            (.push true (fun a => Computability.Γ'.bit (a.getD false))
              (.load (fun _ => none) (.goto (fun _ => ())))))
          (.push true (fun _ => Computability.Γ'.comma)
            (.load (fun _ => none) (.goto (fun _ => ())))))
        (.load (fun _ => none) .halt))
def cfg (i : List Bool) (o : List Alphabet) : mach.Cfg :=
  ⟨some (),none,fun k => match k with | false => i | true => o⟩
lemma read_bit (b : Bool) (i : List Bool) (o : List Alphabet) :
    mach.step (cfg (true :: b :: i) o) = some (cfg i (.bit b :: o)) := by
  simp [FinTM2.step,mach,cfg,TM2.step,TM2.stepAux,alphabet]
  congr 2; funext k; cases k <;> simp [Function.update]
lemma read_sep (i : List Bool) (o : List Alphabet) :
    mach.step (cfg (false :: i) o) = some (cfg i (.comma :: o)) := by
  simp [FinTM2.step,mach,cfg,TM2.step,TM2.stepAux,alphabet]
  congr 2; funext k; cases k <;> simp [Function.update]
lemma done (o : List Alphabet) :
    mach.step (cfg [] o) = some (haltList mach o) := by
  have hh : haltList mach o =
      (⟨none, none, fun k => match k with | false => [] | true => o⟩ : mach.Cfg) := by
    change (⟨none, none, _⟩ : mach.Cfg) = ⟨none, none, _⟩
    congr 1; funext k; cases k <;> rfl
  rw [hh]
  simp [FinTM2.step,mach,cfg,TM2.step,TM2.stepAux,alphabet]
  congr 2; funext k; cases k <;> simp [Function.update]

abbrev nextStep (s : Option mach.Cfg) := s.bind mach.step
lemma bits (l i : List Bool) (o : List Alphabet) :
    nextStep^[l.length] (some (cfg (l.flatMap tag ++ i) o)) =
      some (cfg i ((l.map Computability.Γ'.bit).reverse ++ o)) := by
  induction l generalizing o with
  | nil => rfl
  | cons b l ih =>
    rw [List.length_cons, Function.iterate_succ_apply]
    change nextStep^[l.length] (mach.step (cfg (true :: b :: (l.flatMap tag ++ i)) o)) = _
    rw [read_bit,ih]; simp

lemma all (l t : List Bool) :
    nextStep^[(t.length + 1) + 1 + l.length]
      (some (cfg (l.flatMap tag ++ false :: t.flatMap tag) [])) =
      some (haltList mach ((l.map Computability.Γ'.bit ++ [Computability.Γ'.comma]) ++
        t.map Computability.Γ'.bit).reverse) := by
  rw [Function.iterate_add_apply,bits,Function.iterate_succ_apply]
  simp only [List.append_nil]
  change nextStep^[t.length + 1] (mach.step _) = _
  rw [read_sep,Function.iterate_succ_apply']
  have ht := bits t [] (.comma :: (l.map Computability.Γ'.bit).reverse)
  rw [List.append_nil] at ht
  rw [ht]
  simpa using done ((t.map Computability.Γ'.bit).reverse ++
    .comma :: (l.map Computability.Γ'.bit).reverse)

lemma len (l : List Bool) : (l.flatMap tag).length = 2 * l.length := by
  induction l <;> simp [tag, *]; omega

noncomputable def comp :
    TM2ComputableInPolyTime (fun g : GraphInput => word g.order (matrix g))
      (id : List Alphabet → List Alphabet) (fun g => (encodeGraph g).reverse) where
  tm := mach
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := Polynomial.X + 1
  outputsFun g := by
    let l := Computability.encodeNat g.order
    let t := matrix g
    have hc (i : List Bool) : initList mach i = cfg i [] := by
      change (⟨some (),none,_⟩ : mach.Cfg) = ⟨some (),none,_⟩
      congr 1; funext k; cases k <;> rfl
    have he : TM2OutputsInTime mach (word g.order t)
        (some (encodeGraph g).reverse) ((word g.order t).length + 1) := by
      refine ⟨⟨(t.length + 1) + 1 + l.length, ?_⟩, ?_⟩
      · change nextStep^[_] (some (initList mach _)) = some (haltList mach _)
        rw [hc,matrix_eq]
        exact all l t
      · simp only [word,List.length_append,List.length_cons,len,l]; omega
    simpa [mach,alphabet] using he
end Output


lemma pt_rev {α : Type} [BitstringEncoding α] : IsPolyTime (List.reverse : List α → List α) := by
  have he (l a : List α) : l.foldl (fun xs b => [b] ++ xs) a = l.reverse ++ a := by
    induction l generalizing a <;> simp [*, List.append_assoc]
  have hf : IsPolyTime (fun l : List α => l.foldl (fun xs b => [b] ++ xs) []) := by
    refine pt_fold _ (step := fun xs b => [b] ++ xs)
      (pt_append (pt_one isPolyTime_snd) isPolyTime_fst) 1 ?_
    intro l
    rw [he,List.append_nil]
    have hr : (bitEncode l.reverse).length = (bitEncode l).length := by
      induction l with
      | nil => rfl
      | cons x xs ih =>
        rw [List.reverse_cons,bitEncode_append,List.length_append,ih,bitEncode_singleton,
          bitEncode_cons,List.length_append,Nat.add_comm]
    omega
  simpa [he] using hf

lemma pt_word : IsPolyTime (fun p : ℕ × List Bool => word p.1 p.2) := by
  have ht : IsPolyTime tag := pt_append (isPolyTime_const [true]) (pt_one isPolyTime_id)
  have he : IsPolyTime Computability.encodeNat := by
    simpa using isPolyTime_comp isPolyTime_bitsMSB pt_rev
  have hx := isPolyTime_comp he (isPolyTime_flatMap ht)
  have hh := pt_append (isPolyTime_comp (isPolyTime_fst (β := List Bool)) hx)
    (pt_append (isPolyTime_const [false])
      (isPolyTime_comp isPolyTime_snd (isPolyTime_flatMap ht)))
  exact hh

def reindex {A B C D X Y : Type} {ea : A → List X} {eb : B → List Y} {f : A → B}
    (M : TM2ComputableInPolyTime ea eb f) (u : C → A) (v : D → List Y) (g : C → D)
    (h : ∀ c, eb (f (u c)) = v (g c)) :
    TM2ComputableInPolyTime (fun c => ea (u c)) v g where
  toTM2ComputableAux := M.toTM2ComputableAux
  time := M.time
  outputsFun c := by rw [← h]; exact M.outputsFun (u c)

lemma poly_graph (g : CNF → GraphInput)
    (ho : IsPolyTime (fun f => (g f).order))
    (hm : IsPolyTime (fun f => matrix (g f))) :
    Nonempty (TM2ComputableInPolyTime encodeCNF encodeGraph g) := by
  have ht := isPolyTime_comp pt_parse (isPolyTime_comp (isPolyTime_pair ho hm) pt_word)
  obtain ⟨m⟩ := raw_of_isPolyTime ht
  let a := TM2Composition.computer FactorAdapter.InstanceEncodingAdapter.computer m
  let b := reindex a encodeCNF (fun G : GraphInput => word G.order (matrix G)) g
    (fun f => by change word (g (parse (reencodeWord (encodeCNF f)))).order
                   (matrix (g (parse (reencodeWord (encodeCNF f))))) = _; rw [parsed])
  let d := TM2Composition.computer Output.comp (TM2Reverse.computer Alphabet)
  exact ⟨reindex (TM2Composition.computer b d) id encodeGraph g
    (fun f => List.reverse_reverse (encodeGraph (g f)))⟩


abbrev Var (f : CNF) := Fin (keys f).length
abbrev Col (f : CNF) := Fin (clauses f).length
abbrev Cell (f : CNF) := Var f × Col f
def rootVar (f : CNF) : Var f := ⟨0,keys_pos f⟩
def hit (f : CNF) (x : Cell f) (b : Bool) :=
  ((keys f).get x.1,b) ∈ (clauses f).get x.2

lemma table_iff (f : CNF) : Satisfiable f ↔
    ∃ a : Var f → Bool, ∀ j : Col f, ∃ i, hit f (i,j) (a i) := by
  constructor
  · rintro ⟨a,h⟩
    refine ⟨fun i => a ((keys f).get i), fun j => ?_⟩
    have hj := List.get_mem (clauses f) j
    have hh : ∃ x ∈ (clauses f).get j, a x.1 = x.2 := by
      generalize (clauses f).get j = z at *
      rcases List.mem_cons.mp hj with rfl | hz
      · cases he : a 0
        · exact ⟨(0,false),by simp,he⟩
        · exact ⟨(0,true),by simp,he⟩
      · exact h z hz
    obtain ⟨x,hx,e⟩ := hh
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp (keys_mem hj hx)
    exact ⟨i,by unfold hit; dsimp only; rw [hi,e]; exact hx⟩
  · rintro ⟨a,h⟩
    refine ⟨Function.extend (keys f).get a (fun _ => false), fun z hz => ?_⟩
    obtain ⟨j,hj⟩ := List.mem_iff_get.mp (show z ∈ clauses f from List.mem_cons_of_mem _ hz)
    obtain ⟨i,hi⟩ := h j
    exact ⟨((keys f).get i,a i),hj ▸ hi,(keys_nd f).injective_get.extend_apply _ _ _⟩

structure Pins (V : Type) where
  keep : V
  shift : V
  check : V
  ks : keep ≠ shift
  kc : keep ≠ check
  sc : shift ≠ check

abbrev Row (X : Type) := X × Bool
open scoped Classical

def route {V : Type} (p : Pins V) (f : CNF) (k : V) (r : Row (Cell f)) (y : Cell f) : Prop :=
  (k = p.check ∧ y.2 = r.1.2 ∧ (y.1 = rootVar f → hit f r.1 r.2)) ∨
  (k ≠ p.check ∧ y.1 = r.1.1 ∧
    y.2 = if k = p.shift ∧ r.2 = true then finRotate _ r.1.2 else r.1.2)

def Cover {V X : Type} (R : V → Row X → X → Prop) :=
  ∃ a : X → Bool, ∀ k, ∃ g : Equiv.Perm X, ∀ x, R k (x,a x) (g x)

section
variable {V : Type} (p : Pins V) (f : CNF)
open scoped Classical
lemma route_keep (x y : Cell f) (b : Bool) : route p f p.keep (x,b) y ↔ y = x := by
  simp [route,p.kc,p.ks,Prod.ext_iff]
lemma route_shift (x y : Cell f) (b : Bool) : route p f p.shift (x,b) y ↔
    y = (x.1,if b then finRotate _ x.2 else x.2) := by
  simp [route,p.sc,Prod.ext_iff]

set_option maxHeartbeats 1000000 in
lemma sat_cover : Satisfiable f ↔ Cover (route p f) := by
  rw [table_iff]
  constructor
  · rintro ⟨a,h⟩
    choose i hi using h
    refine ⟨fun x => a x.1, fun k => ?_⟩
    by_cases hc : k = p.check
    · let g : Cell f → Cell f := fun x => (Equiv.swap (i x.2) (rootVar f) x.1,x.2)
      have hg : Function.Involutive g := by intro x; simp [g]
      refine ⟨hg.toPerm g,fun x => .inl ⟨hc,rfl,?_⟩⟩
      change Equiv.swap _ _ _ = _ → _
      intro he
      have eq := (Equiv.swap (i x.2) (rootVar f)).injective (he.trans (Equiv.swap_apply_left _ _).symm)
      simpa only [hit,eq] using hi x.2
    · let u (i : Var f) : Equiv.Perm (Col f) :=
        if k = p.shift ∧ a i = true then finRotate _ else Equiv.refl _
      let g : Equiv.Perm (Cell f) :=
        ⟨fun x => (x.1,u x.1 x.2),fun x => (x.1,(u x.1).symm x.2),
          by intro x; simp, by intro x; simp⟩
      refine ⟨g,fun x => .inr ⟨hc,rfl,?_⟩⟩
      change u x.1 x.2 = _
      unfold u; split <;> rfl
  · rintro ⟨a,h⟩
    obtain ⟨g,hg⟩ := h p.shift
    have he (x : Cell f) := (route_shift p f x _ _).mp (hg x)
    have stable (i : Var f) (j : Col f) : a (i,finRotate _ j) = a (i,j) := by
      cases hj : a (i,j) <;> cases hk : a (i,finRotate _ j)
      · rfl
      · obtain ⟨⟨v,t⟩,ht⟩ := g.surjective (i,finRotate _ j)
        rw [he] at ht
        have e := congrArg Prod.fst ht
        change v = i at e
        subst v
        have et := congrArg Prod.snd ht
        change (if a (i,t) then finRotate _ t else t) = finRotate _ j at et
        split at et
        · replace et := (finRotate _).injective et; subst t; simp_all
        · subst t; simp_all
      · have e : g (i,j) = g (i,finRotate _ j) := by rw [he,he]; simp only [hj,hk,if_true,Bool.false_eq_true,if_false]
        have := congrArg a (g.injective e)
        rw [hj,hk] at this; contradiction
      · rfl
    let z : Col f := ⟨0,by simp [clauses]⟩
    have eq (i : Var f) (j : Col f) : a (i,j) = a (i,z) := by
      change Fin (f.length + 1) at j
      induction j using Fin.induction with
      | zero => rfl
      | succ j ih =>
        have e : finRotate (f.length+1) j.castSucc = j.succ := finRotate_of_lt j.isLt
        exact (congrArg (fun t => a (i,t)) e.symm).trans ((stable i j.castSucc).trans ih)
    refine ⟨fun i => a (i,z),fun j => ?_⟩
    obtain ⟨u,hu⟩ := h p.check
    obtain ⟨⟨i,t⟩,ht⟩ := u.surjective (rootVar f,j)
    have hq := hu (i,t)
    rw [ht] at hq
    rcases hq with ⟨_,rfl,hq⟩ | ⟨bad,_⟩
    · exact ⟨i,by change hit f (i,j) (a (i,z)); rw [← eq i j]; exact hq rfl⟩
    · exact (bad rfl).elim
end


open Finset
structure Shape (V : Type) [Fintype V] where
  tip : V
  legs : Finset V
  nonempty : legs.Nonempty
  free : tip ∉ legs
  big : 3 ≤ Fintype.card V

abbrev Port (X V : Type) := Row X × V
abbrev Base (X V : Type) := (Port X V × V) ⊕ X × V
abbrev Grp (X V : Type) := Port X V ⊕ X
section
variable {X V : Type} [Fintype V] (s : Shape V) (R : V → Row X → X → Prop)
def priv (p : Port X V) (i : V) : Base X V := .inl (p,i)
def center (p : Port X V) := priv p s.tip
def item (k : V) (x : X) : Base X V := .inr (x,k)
def edge : Base X V → Base X V → Prop
  | .inl (p,i),.inl (q,j) =>
    (p = q ∧ i ≠ j ∧ (i ∈ s.legs ∨ j ∈ s.legs)) ∨
    (p.1 = q.1 ∧ p.2 ≠ q.2 ∧ i = s.tip ∧ j = s.tip)
  | .inl (p,i),.inr (x,k) => i ∈ s.legs ∧ p.2 = k ∧ R k p.1 x
  | .inr (x,k),.inl (p,i) => i ∈ s.legs ∧ p.2 = k ∧ R k p.1 x
  | .inr _, .inr _ => False

lemma edge_symm (a b : Base X V) : edge s R a b → edge s R b a := by
  rcases a with ⟨p,i⟩ | ⟨x,k⟩ <;> rcases b with ⟨q,j⟩ | ⟨y,l⟩ <;> simp only [edge] <;> grind

lemma edge_irrefl (a : Base X V) : ¬ edge s R a a := by
  rcases a with ⟨p,i⟩ | ⟨x,k⟩ <;> simp [edge]

def basic (s : Shape V) (i j : V) := i ≠ j ∧ (i ∈ s.legs ∨ j ∈ s.legs)

lemma cover_build [Fintype X] (h : Cover R) :
    ∃ e : Grp X V × V ≃ Base X V, ∀ r i j, basic s i j →
      edge s R (e (r,i)) (e (r,j)) := by
  obtain ⟨a,h⟩ := h
  choose g hg using h
  let L : Grp X V × V → Base X V := fun z =>
    match z.1 with
    | .inr x => center s ((x,a x),z.2)
    | .inl p => if z.2 = s.tip ∧ p.1.2 = a p.1.1
        then item p.2 (g p.2 p.1.1) else priv p z.2
  have hs : Function.Surjective L := by
    rintro (⟨⟨⟨x,b⟩,k⟩,i⟩ | ⟨x,k⟩)
    · by_cases h : i = s.tip ∧ b = a x
      · rcases h with ⟨rfl,rfl⟩
        exact ⟨(.inr x,k),rfl⟩
      · exact ⟨(.inl ((x,b),k),i),if_neg h⟩
    · obtain ⟨y,rfl⟩ := (g k).surjective x
      exact ⟨(.inl ((y,a y),k),s.tip),if_pos ⟨rfl,rfl⟩⟩
  have hb : Function.Bijective L := (Fintype.bijective_iff_surjective_and_card L).mpr
    ⟨hs,by simp [Base,Grp,add_mul]⟩
  refine ⟨Equiv.ofBijective L hb,?_⟩
  rintro (⟨⟨x,b⟩,k⟩ | x) i j ⟨hij,h⟩
  · change edge s R (L (.inl ((x,b),k),i)) (L (.inl ((x,b),k),j))
    simp only [L]
    split_ifs with hi hj hj
    · exact (hij (hi.1.trans hj.1.symm)).elim
    · rcases hi with ⟨rfl,rfl⟩
      exact ⟨h.resolve_left s.free,rfl,hg k x⟩
    · rcases hj with ⟨rfl,rfl⟩
      exact ⟨h.resolve_right s.free,rfl,hg k x⟩
    · exact .inl ⟨rfl,hij,h⟩
  · exact .inr ⟨rfl,hij,rfl,rfl⟩

structure Blocks {B : Type} (G : B → B → Prop) (s : Shape V) where
  block : B → Finset B
  own (x) : x ∈ block x
  same {x y} : y ∈ block x → block y = block x
  num (x) : (block x).card = Fintype.card V
  deg (x) : s.legs.card ≤ ((block x).filter (G x)).card
  near {x y} : y ∈ block x → x ≠ y → G x y ∨ ∃ z ∈ block x, G x z ∧ G z y


variable (b : Blocks (edge s R) s)
noncomputable def inside (p : Port X V) : Finset (Base X V) := (univ.erase s.tip).image (priv p)
lemma in_inside (p : Port X V) (x : Base X V) :
    x ∈ inside s p ↔ ∃ i, i ≠ s.tip ∧ priv p i = x := by simp [inside]
lemma size_inside (p : Port X V) : (inside s p).card + 1 = Fintype.card V := by
  unfold inside
  rw [card_image_of_injective _ (by intro i j h; simpa [priv] using h),
    card_erase_add_one (mem_univ _),card_univ]

def permitted (p : Port X V) (x : Base X V) :=
  x = center s p ∨ ∃ y, x = item p.2 y ∧ R p.2 p.1 y

lemma adjacent_priv {p : Port X V} {i : V} {x : Base X V} (hi : i ≠ s.tip)
    (h : edge s R (priv p i) x) : x ∈ inside s p ∨ permitted s R p x := by
  rcases x with ⟨q,j⟩ | ⟨y,k⟩
  · simp only [priv,edge,hi,false_and,and_false,or_false] at h
    rcases h with ⟨rfl,_⟩
    by_cases e : j = s.tip
    · subst j; exact .inr (.inl rfl)
    · exact .inl ((in_inside _ _ _).mpr ⟨j,e,rfl⟩)
  · rcases h with ⟨_,rfl,hy⟩
    exact .inr (.inr ⟨y,rfl,hy⟩)

lemma no_pair {p : Port X V} {x y : Base X V}
    (h : permitted s R p x) (g : permitted s R p y) : ¬ edge s R x y := by
  rcases h with rfl | ⟨x,rfl,_⟩ <;> rcases g with rfl | ⟨y,rfl,_⟩ <;>
    simp [center,priv,item,edge,s.free]

include b in
lemma together (p : Port X V) (i j : V) (hi : i ≠ s.tip) (hj : j ≠ s.tip) :
    b.block (priv p i) = b.block (priv p j) := by
  by_cases hg : ∃ t, t ≠ s.tip ∧ t ∉ s.legs
  · have hall (t : V) (ht : t ≠ s.tip) (hn : t ∉ s.legs) (k : V) (hk : k ∈ s.legs) :
        b.block (priv p k) = b.block (priv p t) := by
      let E := (b.block (priv p t)).filter (edge s R (priv p t))
      have he : E = s.legs.image (priv p) := by
        apply eq_of_subset_of_card_le
        · intro x hx
          have hx' := (mem_filter.mp hx).2
          rcases x with ⟨q,u⟩ | ⟨y,l⟩
          · simp only [priv,edge,ht,hn,false_and,false_or,and_false,or_false] at hx'
            rcases hx' with ⟨rfl,_,hu⟩
            exact mem_image.mpr ⟨u,hu,rfl⟩
          · exact (hn hx'.1).elim
        · exact card_image_le.trans (b.deg _)
      have hm : priv p k ∈ E := by rw [he]; exact mem_image_of_mem _ hk
      exact b.same (mem_filter.mp hm).1
    obtain ⟨t,ht,hn⟩ := hg
    obtain ⟨k,hk⟩ := s.nonempty
    have hb (u : V) (hu : u ≠ s.tip) : b.block (priv p u) = b.block (priv p t) := by
      by_cases h : u ∈ s.legs
      · exact hall t ht hn u h
      · exact (hall u hu h k hk).symm.trans (hall t ht hn k hk)
    exact (hb i hi).trans (hb j hj).symm
  · have hlegs : univ.erase s.tip ⊆ s.legs := fun t ht =>
      Classical.byContradiction fun hn => hg ⟨t,(mem_erase.mp ht).1,hn⟩
    have clique (x y) (hy : y ∈ b.block x) (hxy : x ≠ y) : edge s R x y := by
      have h : (b.block x).filter (edge s R x) = (b.block x).erase x := by
        apply eq_of_subset_of_card_le
        · intro z hz
          obtain ⟨hm,he⟩ := mem_filter.mp hz
          exact mem_erase.mpr ⟨by rintro rfl; exact edge_irrefl _ _ _ he,hm⟩
        · rw [card_erase_of_mem (b.own x),b.num,← card_univ,← card_erase_of_mem (mem_univ s.tip)]
          exact (card_le_card hlegs).trans (b.deg _)
      exact (mem_filter.mp (h.symm ▸ mem_erase.mpr ⟨Ne.symm hxy,hy⟩)).2
    let x := priv p i
    have hx : x ∈ inside s p := (in_inside _ _ _).mpr ⟨_,hi,rfl⟩
    obtain ⟨y,hy,hy'⟩ := exists_mem_notMem_of_card_lt_card
      (show (inside s p).card < (b.block x).card by rw [b.num,← size_inside s p]; omega)
    have hc : permitted s R p y := (adjacent_priv s R hi
      (clique x y hy (by rintro rfl; contradiction))).resolve_left hy'
    have he : b.block x = insert y (inside s p) := by
      apply eq_of_subset_of_card_le
      · intro z hz
        by_cases hm : z ∈ inside s p
        · exact mem_insert_of_mem hm
        have hp := (adjacent_priv s R hi (clique x z hz
          (by rintro rfl; contradiction))).resolve_left hm
        by_cases h : y = z
        · exact mem_insert.mpr (.inl h.symm)
        rw [← b.same hy] at hz
        exact (no_pair s R hc hp (clique y z hz h)).elim
      · rw [card_insert_of_notMem hy',size_inside,b.num]
    exact (b.same (x := x) (y := priv p j) (by rw [he]; exact mem_insert_of_mem ((in_inside _ _ _).mpr ⟨_,hj,rfl⟩))).symm


noncomputable def firstLeg := s.nonempty.choose
lemma leg_mem : firstLeg s ∈ s.legs := s.nonempty.choose_spec
lemma leg_ne : firstLeg s ≠ s.tip := fun h => s.free (h ▸ leg_mem s)
noncomputable def part (p : Port X V) := b.block (priv p (firstLeg s))

include b in
lemma sub_part (p : Port X V) : inside s p ⊆ part s R b p := by
  intro z hz
  obtain ⟨i,hi,rfl⟩ := (in_inside _ _ _).mp hz
  unfold part
  rw [together s R b p _ i (leg_ne _) hi]
  exact b.own _

include b in
lemma extra (p : Port X V) :
    ∃ z, permitted s R p z ∧ z ∉ inside s p ∧ part s R b p = insert z (inside s p) := by
  have hc : (part s R b p).card = (inside s p).card + 1 := (b.num _).trans (size_inside _ _).symm
  obtain ⟨z,hz,hn⟩ := exists_mem_notMem_of_card_lt_card
    (show (inside s p).card < (part s R b p).card by omega)
  have eq : insert z (inside s p) = part s R b p :=
    eq_of_subset_of_card_le (insert_subset hz (sub_part s R b p)) (by rw [hc,card_insert_of_notMem hn])
  refine ⟨z,?_,hn,eq.symm⟩
  have he (x) (hx : x ∈ inside s p) (ha : edge s R x z) : permitted s R p z := by
    obtain ⟨i,hi,rfl⟩ := (in_inside _ _ _).mp hx
    exact (adjacent_priv s R hi ha).resolve_left hn
  have hx : priv p (firstLeg s) ∈ inside s p := (in_inside _ _ _).mpr ⟨_,leg_ne _,rfl⟩
  rcases b.near (x := priv p (firstLeg s)) hz (by rintro rfl; contradiction) with h|⟨w,hw,_,h⟩
  · exact he _ hx h
  · have hw' : w ∈ insert z (inside s p) := eq.symm ▸ (show w ∈ part s R b p from hw)
    exact he _ ((mem_insert.mp hw').resolve_left (by rintro rfl; exact edge_irrefl _ _ _ h)) h

include b in
lemma exclusive {p q : Port X V} {z} (h : z ∈ part s R b p) (g : z ∈ part s R b q) :
    p = q := by
  have eq : part s R b p = part s R b q := (b.same h).symm.trans (b.same g)
  have hm : priv p (firstLeg s) ∈ part s R b q := eq ▸ (show priv p (firstLeg s) ∈ part s R b p from b.own _)
  obtain ⟨w,hw,_,he⟩ := extra s R b q
  rw [he] at hm
  rcases mem_insert.mp hm with rfl|hm
  · rcases hw with h|⟨y,h,_⟩ <;> simp [priv,center,item,leg_ne] at h
  · obtain ⟨i,_,hi⟩ := (in_inside _ _ _).mp hm
    exact (Prod.mk.inj (Sum.inl.inj hi)).1.symm

def loose (p : Port X V) := center s p ∉ part s R b p
include b in
lemma assigned (p : Port X V) (h : loose s R b p) :
    ∃ y, item p.2 y ∈ part s R b p ∧ R p.2 p.1 y := by
  obtain ⟨w,hw,_,he⟩ := extra s R b p
  have hm : w ∈ part s R b p := he.symm ▸ mem_insert_self _ _
  rcases hw with rfl | ⟨y,rfl,hy⟩
  · exact (h hm).elim
  · exact ⟨_,hm,hy⟩

include b in
lemma center_only {p : Port X V} (h : loose s R b p) {z} (hz : z ∈ b.block (center s p))
    (ha : edge s R (center s p) z) :
    ∃ k, z = center s (p.1,k) ∧ loose s R b (p.1,k) := by
  have no (q : Port X V) (g : z ∈ part s R b q) : False := by
    have hh : b.block (center s p) = part s R b q := (b.same hz).symm.trans (b.same g)
    have hm : center s p ∈ part s R b q := hh ▸ b.own _
    obtain ⟨w,hw,_,he⟩ := extra s R b q
    rw [he] at hm
    rcases mem_insert.mp hm with e|hm
    · subst w
      rcases hw with e|⟨y,e,_⟩
      · have : p = q := (Prod.mk.inj (Sum.inl.inj e)).1
        subst q; exact h (hh ▸ b.own _)
      · cases e
    · obtain ⟨i,hi,eq⟩ := (in_inside _ _ _).mp hm
      exact hi (Prod.mk.inj (Sum.inl.inj eq)).2
  rcases z with ⟨q,i⟩|⟨y,k⟩
  · rcases ha with ⟨_,_,h'⟩|⟨e,_,_,eq⟩
    · have hi := h'.resolve_left s.free
      exact (no q (sub_part s R b q ((in_inside _ _ _).mpr
        ⟨i,fun e => s.free (e ▸ hi),rfl⟩))).elim
    · subst i
      have he : (p.1,q.2) = q := Prod.ext e rfl
      exact ⟨q.2,by rw [he]; rfl,by rw [he]; exact no q⟩
  · exact (s.free ha.1).elim

include b in
lemma all_loose {r : Row X} {k : V} (h : loose s R b (r,k)) (l : V) :
    loose s R b (r,l) := by
  let C := b.block (center s (r,k))
  let A := univ.filter (fun i => loose s R b (r,i))
  have hs : C ⊆ A.image (fun i => center s (r,i)) := by
    intro z hz
    have hw : ∃ i, z = center s (r,i) ∧ loose s R b (r,i) := by
      by_cases e : center s (r,k) = z
      · exact ⟨_,e.symm,h⟩
      rcases b.near hz e with ha|⟨w,hw,ha,hz'⟩
      · exact center_only s R b h hz ha
      · obtain ⟨j,rfl,hj⟩ := center_only s R b h hw ha
        exact center_only s R b hj (by rw [b.same hw]; exact hz) hz'
    obtain ⟨i,rfl,hi⟩ := hw
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩,rfl⟩
  have he : A = univ := eq_of_subset_of_card_le (subset_univ _) (by
    rw [card_univ,← b.num (center s (r,k))]
    exact (card_le_card hs).trans card_image_le)
  exact (mem_filter.mp (show l ∈ A by rw [he]; exact mem_univ _)).2

include b in
lemma extract_cover [Fintype X] (k : V) (hk : ∀ r y, R k r y → y = r.1) : Cover R := by
  have ha (x : X) : ∃ t, ∀ j, loose s R b ((x,t),j) := by
    obtain ⟨z,hz⟩ := card_pos.mp (lt_of_lt_of_le (card_pos.mpr s.nonempty) (b.deg (item k x)))
    obtain ⟨hz,he⟩ := mem_filter.mp hz
    rcases z with ⟨⟨⟨y,t⟩,j⟩,i⟩ | ⟨v,l⟩
    · change i ∈ s.legs ∧ j = k ∧ R k (y,t) x at he
      obtain ⟨hi,rfl,hx⟩ := he
      have hey : x = y := hk _ _ hx
      subst y
      let q : Port X V := ((x,t),j)
      have hm : priv q i ∈ part s R b q :=
        sub_part s R b _ ((in_inside _ _ _).mpr ⟨i,fun e => s.free (e ▸ hi),rfl⟩)
      have eh : b.block (item j x) = part s R b q := (b.same hz).symm.trans (b.same hm)
      refine ⟨t,all_loose s R b (k := j) ?_⟩
      intro hc
      have hu : item j x ∈ part s R b q := eh ▸ b.own _
      obtain ⟨w,_,_,eq⟩ := extra s R b q
      change center s q ∈ part s R b q at hc
      rw [eq] at hu hc
      simp [in_inside,priv,item,center] at hu hc
      grind
    · exact False.elim he
  choose a ha using ha
  refine ⟨a,fun j => ?_⟩
  choose g hg using fun x => assigned s R b ((x,a x),j) (ha x j)
  have hin : Function.Injective g := by
    intro x y h
    have h1 : item j (g x) ∈ part s R b ((x,a x),j) := (hg x).1
    rw [h] at h1
    exact congrArg (fun p => p.1.1) (exclusive s R b h1 (hg y).1)
  exact ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp hin),fun x => (hg x).2⟩
end


abbrev Ix (r : ℕ) := Fin (r+2)
structure Plan (r : ℕ) where
  n : Ix r → ℕ
  pos : ∀ i, 0 < n i
  mono : Monotone n
  J : Finset (Ix r)
  casesJ : (J = {0} ∧ 2 ≤ n 1) ∨ (J = {1}ᶜ ∧ (∀ i, n i = 1) ∧ 1 ≤ r)

namespace Plan
variable {r : ℕ} (P : Plan r)
abbrev H := Σ i, Fin (P.n i)
def T := insert (1 : Ix r) P.J
def selected (D : Finset (Ix r)) : Finset P.H := univ.filter (fun u => u.1 ∈ D)
abbrev A := P.selected P.T
abbrev V := ↥P.A
abbrev Rest := ↥(P.Aᶜ)
abbrev h := Fintype.card P.V
abbrev m := (P.selected P.J).card

lemma one_out : (1 : Ix r) ∉ P.J := by rcases P.casesJ with ⟨e,_⟩|⟨e,_⟩ <;> simp [e]
lemma zero_in : (0 : Ix r) ∈ P.J := by rcases P.casesJ with ⟨e,_⟩|⟨e,_⟩ <;> simp [e]
lemma fiber (i : Ix r) : (univ.filter fun u : P.H => u.1 = i).card = P.n i := by
  rw [← Fintype.card_fin (P.n i)]
  apply Eq.symm
  rw [← card_univ]
  refine card_bij (fun x _ => ⟨i,x⟩) (by simp) (by simp) ?_
  rintro ⟨j,x⟩ hx
  simp at hx; subst j; exact ⟨x,mem_univ _,rfl⟩
lemma count (D : Finset (Ix r)) : (P.selected D).card = ∑ i ∈ D, P.n i := by
  unfold selected
  rw [← sum_card_fiberwise_eq_card_filter univ D (fun u : P.H => u.1)]
  simp_rw [P.fiber]
lemma h_eq : P.h = P.A.card := Fintype.card_coe P.A
lemma count_h : P.h = P.n 1 + P.m := by
  rw [P.h_eq,A,count,T,sum_insert P.one_out,m,count]
lemma m_pos : 0 < P.m := by
  exact card_pos.mpr ⟨⟨0,⟨0,P.pos 0⟩⟩,mem_filter.mpr ⟨mem_univ _,P.zero_in⟩⟩
lemma mh : P.m < P.h := by rw [P.count_h]; exact Nat.lt_add_of_pos_left (P.pos _)

lemma lower (D E : Finset (Ix r)) (hd : D = P.J ∨ D = P.T) (hc : D.card ≤ E.card) :
    (P.selected D).card ≤ (P.selected E).card := by
  rw [count,count]
  rcases P.casesJ with ⟨e,_⟩|⟨_,he,_⟩
  · rcases hd with rfl|rfl
    · rw [e,card_singleton] at hc
      obtain ⟨i,hi⟩ := card_pos.mp hc
      rw [e,sum_singleton]
      exact (P.mono (Fin.zero_le i)).trans (single_le_sum (fun _ _ => Nat.zero_le _) hi)
    · simp only [T,e,card_insert_of_notMem (show (1 : Ix r) ∉ {0} by simp),card_singleton] at hc
      obtain ⟨i,hi,j,hj,hne⟩ := one_lt_card.mp hc
      have hg : P.n 1 + P.n 0 ≤ P.n i + P.n j := by
        by_cases q : i = 0
        · subst i
          have h1 := P.mono (show 1 ≤ j from Fin.one_le_of_ne_zero (Ne.symm hne))
          omega
        exact add_le_add (P.mono (Fin.one_le_of_ne_zero q)) (P.mono (Fin.zero_le j))
      rw [T,sum_insert P.one_out,e,sum_singleton]
      have hs : ({i,j} : Finset (Ix r)) ⊆ E := by exact insert_subset hi (singleton_subset_iff.mpr hj)
      refine hg.trans ?_
      simpa [hne] using (sum_le_sum_of_subset hs (f := P.n))
  · simpa [he] using hc

lemma big : 3 ≤ P.h := by
  rw [P.count_h]
  have hm := P.m_pos
  rcases P.casesJ with ⟨_,e⟩|⟨e,h,rh⟩
  · omega
  · unfold m; rw [count,e]; simp [h,card_compl,Ix]; omega

def shape : Shape P.V where
  tip := ⟨⟨1,⟨0,P.pos 1⟩⟩,by simp [A,selected,T]⟩
  legs := univ.filter (fun v : P.V => v.val.1 ∈ P.J)
  nonempty := ⟨⟨⟨0,⟨0,P.pos 0⟩⟩,by simp [A,selected,T,P.zero_in]⟩,
    mem_filter.mpr ⟨mem_univ _,P.zero_in⟩⟩
  free := by simp [P.one_out]
  big := P.big

lemma size_legs : P.shape.legs.card = P.m := by
  refine card_bij (fun v _ => v.val) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
  · intro x hx; exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩
  · intro x hx
    have hj : x.1 ∈ P.J := (mem_filter.mp hx).2
    refine ⟨⟨x,mem_filter.mpr ⟨mem_univ _,mem_insert_of_mem hj⟩⟩,?_,rfl⟩
    exact mem_filter.mpr ⟨mem_univ _,hj⟩
lemma basic_edge (i j : P.V) (h : i.val.1 ≠ j.val.1) : basic P.shape i j := by
  have hi : i.val.1 ∈ P.T := (mem_filter.mp i.property).2
  have hj : j.val.1 ∈ P.T := (mem_filter.mp j.property).2
  refine ⟨by rintro rfl; contradiction,?_⟩
  simp only [shape,mem_filter,mem_univ,true_and]
  simp only [T,mem_insert] at hi hj
  grind

lemma avoid_count (D : Finset (Ix r)) (hd : D = P.J ∨ D = P.T)
    (F : Finset P.H) (c : P.H → Ix r)
    (out : ∀ u ∉ F, c u ∉ D)
    (same : ∀ u ∉ F, ∀ v ∉ F, c u = c v → u.1 = v.1) :
    (P.selected D).card ≤ F.card := by
  let S := Fᶜ.image (fun u => u.1)
  have hs : S.card ≤ (Dᶜ).card := by
    have he : S.card ≤ (Fᶜ.image c).card := by
      have hm : ∀ i ∈ S, ∃ x ∈ Fᶜ, x.1 = i := fun i hi => mem_image.mp hi
      let _ : Nonempty P.H := ⟨⟨0,⟨0,P.pos 0⟩⟩⟩
      choose! g hg hg' using hm
      refine card_le_card_of_injOn (fun i => c (g i))
        (fun i hi => mem_image_of_mem _ (hg i hi)) ?_
      intro i hi j hj e
      exact (hg' i hi).symm.trans ((same _ (mem_compl.mp (hg i hi)) _
        (mem_compl.mp (hg j hj)) e).trans (hg' j hj))
    apply he.trans
    apply card_le_card
    intro x hx
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    exact mem_compl.mpr (out _ (mem_compl.mp hu))
  have hd' : D.card ≤ (Sᶜ).card := by
    have := card_add_card_compl D
    have := card_add_card_compl S
    omega
  apply (P.lower D _ hd hd').trans
  apply card_le_card
  intro x hx
  by_contra hn
  exact (mem_compl.mp (mem_filter.mp hx).2) (mem_image_of_mem _ (mem_compl.mpr hn))


variable {X : Type} {d : ℕ}
abbrev B (X : Type) := Base X P.V
abbrev U (X : Type) := Grp X P.V
abbrev Pad (X : Type) (d : ℕ) := X × Fin d × Fin (r+1)
abbrev Y (X : Type) (d : ℕ) := P.U X ⊕ Pad (r := r) X d
abbrev W (X : Type) (d : ℕ) := P.B X ⊕ ((P.U X × P.Rest) ⊕ (Pad (r := r) X d × P.H))

def rotate (k : Fin (r+1)) : Ix r → Ix r :=
  Fin.cases 0 (fun i => (i + k).succ)
@[simp] lemma rot_zero (k : Fin (r+1)) : rotate k 0 = 0 := rfl
@[simp] lemma rot_succ (k i : Fin (r+1)) : rotate k i.succ = (i+k).succ := by simp [rotate]
lemma rot_inj (k : Fin (r+1)) : Function.Injective (rotate k) := by
  intro i j
  induction i using Fin.cases <;> induction j using Fin.cases <;> simp [eq_comm (a := (0 : Ix r))]

def core : P.W X d → Prop
  | .inl _ => True
  | .inr _ => False
def col : P.W X d → Ix r
  | .inl _ => 1
  | .inr (.inl (_,u)) => u.val.1
  | .inr (.inr (p,u)) => rotate p.2.2 u.1
def link (R : P.V → Row X → X → Prop) (x y : P.W X d) :=
  P.col x ≠ P.col y ∨ ∃ a b, x = .inl a ∧ y = .inl b ∧ edge P.shape R a b
lemma link_symm (R : P.V → Row X → X → Prop) (x y : P.W X d) :
    P.link R x y → P.link R y x := by
  rintro (h|⟨a,b,rfl,rfl,h⟩)
  · exact .inl (Ne.symm h)
  · exact .inr ⟨_,_,rfl,rfl,edge_symm _ _ _ _ h⟩
lemma link_irrefl (R : P.V → Row X → X → Prop) (x : P.W X d) : ¬ P.link R x x := by
  rintro (h|⟨a,b,rfl,he,h⟩)
  · exact h rfl
  · cases he; exact edge_irrefl _ _ _ h
lemma link_inner (R : P.V → Row X → X → Prop) (x y : P.B X) :
    P.link (d := d) R (.inl x) (.inl y) ↔ edge P.shape R x y := by simp [link,col]

noncomputable def loadV (x : P.W X d) : ℕ :=
  (if P.core x then P.m else 0) + (if P.col x ∈ P.J then P.h else 0)
noncomputable def red (g : P.H → P.W X d) := univ.filter (fun u => P.core (g u))
def blue (g : P.H → P.W X d) := univ.filter (fun u => P.col (g u) ∈ P.J)
lemma amount (g : P.H → P.W X d) :
    ∑ u, P.loadV (g u) = (P.red g).card * P.m + (P.blue g).card * P.h := by
  simp only [loadV,sum_add_distrib,← sum_filter,red,blue,sum_const,smul_eq_mul]

def Tile (R : P.V → Row X → X → Prop) (g : P.H → P.W X d) :=
  ∀ u v, u.1 ≠ v.1 → P.link R (g u) (g v)

set_option maxHeartbeats 1200000 in
lemma tile_bound {R : P.V → Row X → X → Prop} {g : P.H → P.W X d} (hg : P.Tile R g) :
    P.h * P.m ≤ ∑ u, P.loadV (g u) ∧
    ((∑ u, P.loadV (g u)) = P.h * P.m → (P.red g).Nonempty →
      (P.red g).card = P.h ∧
      ∀ u : P.H, P.m ≤ ((P.red g).filter (fun v => u.1 ≠ v.1)).card) := by
  have hcol (u) (hu : u ∈ P.red g) : P.col (g u) = 1 := by
    have hx := (mem_filter.mp hu).2
    cases h : g u <;> simp_all only [core,col]
  have hd (u v) (he : P.col (g u) = P.col (g v)) (hn : u.1 ≠ v.1) :
      u ∈ P.red g ∧ v ∈ P.red g := by
    obtain ⟨a,b,ha,hb,_⟩ := (hg u v hn).resolve_left (not_not.mpr he)
    exact ⟨mem_filter.mpr ⟨mem_univ _,by rw [ha]; trivial⟩,
      mem_filter.mpr ⟨mem_univ _,by rw [hb]; trivial⟩⟩
  have hm := P.m_pos
  have hh := P.mh
  rw [P.amount]
  by_cases hz : P.m ≤ (P.blue g).card
  · have he := Nat.mul_le_mul_right P.h hz
    rw [Nat.mul_comm P.m P.h] at he
    refine ⟨by omega,fun h hn => ?_⟩
    have hp := Nat.mul_pos (card_pos.mpr hn) hm
    omega
  have avoid (u) (hu : u ∉ P.red g) : P.col (g u) ≠ 1 := by
    intro eq
    refine hz (P.avoid_count P.J (.inl rfl) (P.blue g) (fun v => P.col (g v)) ?_ ?_)
    · simp [blue]
    · intro v _ w _ hvw
      by_contra hne
      obtain ⟨hv,hw⟩ := hd v w hvw hne
      have e (t) (ht : t ∈ P.red g) : u.1 = t.1 := by
        by_contra hn
        exact hu (hd u t (eq.trans (hcol t ht).symm) hn).1
      exact hne ((e _ hv).symm.trans (e _ hw))
  have hsum : P.h ≤ (P.red g).card + (P.blue g).card := by
    rw [P.h_eq]
    refine (P.avoid_count P.T (.inr rfl) (P.red g ∪ P.blue g) (fun v => P.col (g v)) ?_ ?_).trans
      (card_union_le _ _)
    · intro u hu
      simp only [mem_union,not_or] at hu
      exact fun he => (mem_insert.mp he).elim (avoid u hu.1)
        (fun e => hu.2 (mem_filter.mpr ⟨mem_univ _,e⟩))
    · intro u hu v _ e
      exact Classical.byContradiction fun hn => hu (mem_union_left _ (hd u v e hn).1)
  have he := Nat.mul_le_mul_right P.m hsum
  rw [add_mul] at he
  refine ⟨he.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hh.le) _),fun heq _ => ?_⟩
  have hb : (P.blue g).card = 0 := by
    by_contra hn
    have := Nat.mul_lt_mul_of_pos_left hh (Nat.pos_of_ne_zero hn)
    omega
  rw [hb,zero_mul,add_zero] at heq
  refine ⟨Nat.eq_of_mul_eq_mul_right hm heq,fun u => ?_⟩
  have hn (v) : P.col (g v) ∉ P.J := fun hv =>
    (card_pos.mpr (show (P.blue g).Nonempty from
      ⟨v,mem_filter.mpr ⟨mem_univ _,hv⟩⟩)).ne' hb
  refine P.avoid_count P.J (.inl rfl) _ (fun v => if u.1 = v.1 then 1 else P.col (g v)) ?_ ?_
  · intro v _; split; exact P.one_out; exact hn v
  · intro v hv w hw
    simp only [mem_filter,not_and,not_not] at hv hw
    split_ifs with e e' e'
    · exact fun _ => e.symm.trans e'
    · exact fun eq => (e' (hw (Classical.byContradiction fun h => avoid w h eq.symm))).elim
    · exact fun eq => (e (hv (Classical.byContradiction fun h => avoid v h eq))).elim
    · exact fun eq => Classical.byContradiction fun h => e (hv (hd v w eq h).1)


variable [Fintype X]
lemma sizeB : Fintype.card (P.B X) = Fintype.card (P.U X) * P.h := by
  simp [B,U,Base,Grp,h,add_mul]
lemma sizeW : Fintype.card (P.W X d) = Fintype.card (P.Y X d) * Fintype.card P.H := by
  have hr : Fintype.card P.Rest = (P.Aᶜ).card := Fintype.card_coe _
  unfold W Y
  rw [Fintype.card_sum,P.sizeB,Fintype.card_sum (α := P.U X × P.Rest),
    Fintype.card_sum (α := P.U X),Fintype.card_prod (α := P.U X),
    Fintype.card_prod (α := Pad (r := r) X d),hr,P.h_eq,← add_assoc,← mul_add,
    card_add_card_compl,add_mul]

def place (e : P.U X × P.V ≃ P.B X) (z : P.Y X d × P.H) : P.W X d :=
  match z.1 with
  | .inr p => .inr (.inr (p,z.2))
  | .inl j => if hz : z.2 ∈ P.A then .inl (e (j,⟨z.2,hz⟩))
    else .inr (.inl (j,⟨z.2,mem_compl.mpr hz⟩))

lemma place_bij (e : P.U X × P.V ≃ P.B X) : Function.Bijective (P.place (d := d) e) := by
  apply (Fintype.bijective_iff_surjective_and_card _).mpr
  refine ⟨?_, by rw [P.sizeW,Fintype.card_prod]⟩
  rintro (b | (⟨j,u⟩ | ⟨p,u⟩))
  · obtain ⟨⟨j,u⟩,rfl⟩ := e.surjective b
    exact ⟨(.inl j,u.val),by simp [place,u.property]⟩
  · exact ⟨(.inl j,u.val),by simp [place,mem_compl.mp u.property]⟩
  · exact ⟨(.inr p,u),rfl⟩

lemma build {R : P.V → Row X → X → Prop} (hc : Cover R) :
    ∃ e : P.Y X d × P.H ≃ P.W X d, ∀ t, P.Tile R (fun u => e (t,u)) := by
  obtain ⟨e,he⟩ := cover_build P.shape R hc
  refine ⟨Equiv.ofBijective _ (P.place_bij e),?_⟩
  rintro (j|p) u v h
  · change P.link R (P.place (d := d) e (.inl j,u)) (P.place e (.inl j,v))
    simp only [place]
    split_ifs with hu hv hv
    · exact (P.link_inner _ _ _).mpr (he j _ _ (P.basic_edge _ _ h))
    · exact .inl (show 1 ≠ v.1 from fun eq =>
        hv (mem_filter.mpr ⟨mem_univ _,mem_insert.mpr (.inl eq.symm)⟩))
    · exact .inl (show u.1 ≠ 1 from fun eq =>
        hu (mem_filter.mpr ⟨mem_univ _,mem_insert.mpr (.inl eq)⟩))
    · exact .inl h
  · exact .inl (fun eq => h (rot_inj p.2.2 eq))

lemma rot_count (k : Fin (r+1)) :
    (univ.filter fun u : P.H => rotate k u.1 ∈ P.J).card = P.m := by
  rcases P.casesJ with ⟨e,_⟩|⟨e,h,_⟩
  · have he (i : Ix r) : rotate k i = 0 ↔ i = 0 := ⟨fun hh => rot_inj k (hh.trans (rot_zero k).symm),fun h => h.symm ▸ rot_zero k⟩
    simp [m,selected,e,he]
  · let D := univ.filter (fun i : Ix r => rotate k i ∈ P.J)
    have hD : D.card = P.J.card := by
      refine card_bij (fun i _ => rotate k i) (fun i hi => (mem_filter.mp hi).2)
        (fun _ _ _ _ h => rot_inj k h) ?_
      intro j hj
      obtain ⟨i,rfl⟩ := (Finite.surjective_of_injective (rot_inj k)) j
      exact ⟨i,mem_filter.mpr ⟨mem_univ _,hj⟩,rfl⟩
    have hd : (P.selected D).card = P.m := by simp [count,m,h,hD]
    simpa only [selected,D,mem_filter,mem_univ,true_and] using hd

omit [Fintype X] in
lemma place_load (e : P.U X × P.V ≃ P.B X) (t : P.Y X d) :
    (∑ u, P.loadV (P.place e (t,u))) = P.h * P.m := by
  cases t with
  | inl j =>
    have he (u : P.H) : P.loadV (P.place (d := d) e (.inl j,u)) =
        if u ∈ P.A then P.m else 0 := by
      by_cases hu : u ∈ P.A
      · simp [place,hu,loadV,core,col,P.one_out]
      · have hj : u.1 ∉ P.J := fun h => hu (mem_filter.mpr ⟨mem_univ _,mem_insert_of_mem h⟩)
        simp [place,hu,loadV,core,col,hj]
    simp_rw [he]
    rw [← sum_filter, sum_const,smul_eq_mul,P.h_eq]
    simp
  | inr p =>
    have he (u : P.H) : P.loadV (P.place e (.inr p,u)) =
        if rotate p.2.2 u.1 ∈ P.J then P.h else 0 := by
      unfold loadV
      rw [if_neg (show ¬ P.core (P.place e (.inr p,u)) from id),zero_add]; rfl
    simp_rw [he]
    rw [← sum_filter,sum_const,smul_eq_mul,P.rot_count,Nat.mul_comm]

lemma tight {R : P.V → Row X → X → Prop} {I : Type} [Fintype I]
    (e : I × P.H ≃ P.W X d) (he : ∀ i, P.Tile R (fun u => e (i,u))) (i : I) :
    (∑ u, P.loadV (e (i,u))) = P.h * P.m := by
  have ht : Fintype.card P.H ≠ 0 := (Fintype.card_pos_iff.mpr ⟨⟨0,⟨0,P.pos 0⟩⟩⟩).ne'
  have hs := Fintype.card_congr e
  rw [P.sizeW,Fintype.card_prod] at hs
  have hn := Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero ht) hs
  let a : P.U X × P.V ≃ P.B X := Fintype.equivOfCardEq (by rw [P.sizeB,Fintype.card_prod])
  let q := Equiv.ofBijective _ (P.place_bij (d := d) a)
  have hx : (∑ j : I, P.h * P.m) = ∑ j : I, ∑ u, P.loadV (e (j,u)) := by
    rw [← Fintype.sum_prod_type',Equiv.sum_comp e P.loadV,← Equiv.sum_comp q P.loadV,
        Fintype.sum_prod_type]
    simp only [q,Equiv.ofBijective_apply,P.place_load,sum_const,card_univ,hn]
  have hh (j : I) (_ : j ∈ univ) : P.h * P.m ≤ ∑ u, P.loadV (e (j,u)) :=
    (P.tile_bound (he j)).1
  exact ((sum_eq_sum_iff_of_le hh).mp hx i (mem_univ _)).symm


set_option maxHeartbeats 1400000 in
lemma force {R : P.V → Row X → X → Prop} {I : Type} [Fintype I]
    (e : I × P.H ≃ P.W X d) (he : ∀ i, P.Tile R (fun u => e (i,u)))
    (k : P.V) (hk : ∀ r y, R k r y → y = r.1) : Cover R := by
  let t (x : P.B X) := (e.symm (.inl x)).1
  let u (x : P.B X) := (e.symm (.inl x)).2
  let S (x : P.B X) := univ.filter (fun y => t y = t x)
  let D (x : P.B X) := P.red (fun v => e (t x,v))
  have em (x y : P.B X) (hy : y ∈ S x) : e (t x,u y) = .inl y := by
    rw [← (mem_filter.mp hy).2]
    exact e.apply_symm_apply _
  have own (x : P.B X) : x ∈ S x := mem_filter.mpr ⟨mem_univ _,rfl⟩
  have into (x y) (hy : y ∈ S x) : u y ∈ D x := by
    apply mem_filter.mpr; refine ⟨mem_univ _,?_⟩
    change P.core (e (t x,u y)); rw [em _ _ hy]; trivial
  have onto (x) (v) (hv : v ∈ D x) : ∃ y ∈ S x, u y = v := by
    have h : P.core (e (t x,v)) := (mem_filter.mp hv).2
    cases eq : e (t x,v) with
    | inl y =>
      have hm : e.symm (.inl y) = (t x,v) := by rw [← eq,e.symm_apply_apply]
      exact ⟨y,mem_filter.mpr ⟨mem_univ _,(show (e.symm (.inl y)).1 = (t x,v).1 from congrArg Prod.fst hm)⟩,congrArg Prod.snd hm⟩
    | inr _ => rw [eq] at h; exact False.elim h
  have bij (x) (F : P.H → Prop) [DecidablePred F] :
      ((S x).filter (fun y => F (u y))).card = ((D x).filter F).card := by
    refine card_bij (fun y _ => u y) (fun y hy => mem_filter.mpr
      ⟨into _ _ (mem_filter.mp hy).1,(mem_filter.mp hy).2⟩) ?_ ?_
    · intro y hy z hz h
      apply Sum.inl.inj (β := (P.U X × P.Rest) ⊕ Pad (r := r) X d × P.H)
      rw [← em _ _ (mem_filter.mp hy).1,← em _ _ (mem_filter.mp hz).1,h]
    · intro v hv
      obtain ⟨y,hy,rfl⟩ := onto x v (mem_filter.mp hv).1
      exact ⟨y,mem_filter.mpr ⟨hy,(mem_filter.mp hv).2⟩,rfl⟩
  have bound (x) := (P.tile_bound (he (t x))).2 (P.tight e he _) ⟨u x,into x x (own x)⟩
  have localEdge (x y z) (hy : y ∈ S x) (hz : z ∈ S x) (hn : (u y).1 ≠ (u z).1) :
      edge P.shape R y z := by
    have hh : P.link R (e (t x,u y)) (e (t x,u z)) := he _ _ _ hn
    rw [em _ _ hy,em _ _ hz] at hh
    exact (P.link_inner _ _ _).mp hh
  have low (x) : P.m ≤ ((S x).filter fun y => (u x).1 ≠ (u y).1).card := by
    rw [bij x (fun v => (u x).1 ≠ v.1)]
    exact (bound x).2 (u x)
  refine extract_cover P.shape R
    { block := S
      own := own
      same := ?_
      num := ?_
      deg := ?_
      near := ?_ } k hk
  · intro x y hy
    unfold S; rw [(mem_filter.mp hy).2]
  · intro x
    have hc : (S x).card = (D x).card := by simpa using bij x (fun _ => True)
    exact hc.trans (bound x).1
  · intro x
    rw [P.size_legs]
    refine (low x).trans (card_le_card ?_)
    intro y hy
    obtain ⟨hy,hn⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨hy,localEdge x x y (own x) hy hn⟩
  · intro x y hy _
    by_cases hn : (u x).1 = (u y).1
    · obtain ⟨z,hz⟩ := card_pos.mp (P.m_pos.trans_le (low x))
      obtain ⟨hz,hz'⟩ := mem_filter.mp hz
      exact .inr ⟨z,hz,localEdge x x z (own x) hz hz',
        localEdge x z y hz hy (by rw [← hn]; exact Ne.symm hz')⟩
    exact .inl (localEdge x x y (own x) hy hn)


abbrev N := Fintype.card P.H
abbrev K := 2 * P.h + 1
lemma orderW : Fintype.card (P.W X d) =
    Fintype.card X * (P.K + d * (r+1)) * P.N := by
  rw [P.sizeW]
  simp only [Y,U,Grp,Port,Row,Pad,K,h,N,Fintype.card_sum,Fintype.card_prod,
    Fintype.card_bool,Fintype.card_fin]
  ring
lemma N_eq : P.N = ∑ i, P.n i := by simp [N,H]
lemma N_min : (r+2) * P.n 0 ≤ P.N := by
  rw [P.N_eq]
  simpa [Ix] using (sum_le_sum (s := univ) (fun i _ => P.mono (Fin.zero_le i)))
lemma N_pos : 0 < P.N := (Nat.mul_pos (by omega) (P.pos _)).trans_le P.N_min
lemma n0le : P.n 0 ≤ P.N := by
  rw [P.N_eq]
  exact single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ _)
def good (i : Ix r) : Finset (Fin (r+1) × P.H) :=
  univ.filter fun u => rotate u.1 u.2.1 ≠ i
lemma good_size (i : Ix r) :
    (r+1) * P.N - (P.N - P.n 0) ≤ (P.good i).card := by
  let F := P.good i
  have he : F.card + Fᶜ.card = (r+1) * P.N := by
    rw [card_add_card_compl,Fintype.card_prod,Fintype.card_fin]
  have hm (x : Fin (r+1) × P.H) (hx : x ∈ Fᶜ) : rotate x.1 x.2.1 = i := by
    simpa [F,good] using hx
  suffices hs : Fᶜ.card ≤ P.N - P.n 0 by change _ ≤ F.card; omega
  let L : Finset P.H := univ.filter (fun u => u.1 = 0)
  have hl : L.card = P.n 0 := P.fiber _
  by_cases h : i = 0
  · subst i
    have hs : Fᶜ ⊆ (univ ×ˢ L) := by
      intro x hx
      have heq : x.2.1 = 0 := rot_inj x.1 (hm _ hx)
      exact mem_product.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,heq⟩⟩
    refine (card_le_card hs).trans ?_
    rw [card_product,hl,card_univ,Fintype.card_fin]
    have := P.N_min
    rw [Nat.succ_mul] at this
    omega
  · have hn (x) (hx : x ∈ Fᶜ) : x.2.1 ≠ 0 := by
      intro e
      exact h ((hm x hx).symm.trans (by rw [e,rot_zero]))
    have hs : Fᶜ.card ≤ Lᶜ.card := by
      apply card_le_card_of_injOn Prod.snd
      · intro x hx
        exact mem_compl.mpr (fun g => hn x hx (mem_filter.mp g).2)
      · rintro ⟨k,u⟩ hx ⟨l,v⟩ hy e
        change u = v at e
        subst v
        have heq : rotate k u.1 = rotate l u.1 := (hm _ hx).trans (hm _ hy).symm
        have hne : u.1 ≠ 0 := hn _ hx
        obtain ⟨j,hj⟩ := Fin.exists_succ_eq_of_ne_zero hne
        rw [← hj,rot_succ,rot_succ] at heq
        exact Prod.ext (add_left_cancel (Fin.succ_injective _ heq)) rfl
    rwa [card_compl L,hl] at hs

lemma budget (c : ℝ) (hc : c < 1 - (criticalChromaticNumber P.n)⁻¹) :
    ∃ d : ℕ, c * ((P.K : ℝ) + d * ((r : ℝ)+1)) * P.N ≤
      d * ((((r+1) * P.N - (P.N - P.n 0) : ℕ)) : ℝ) := by
  have hN : 0 < (P.N : ℝ) := by exact_mod_cast P.N_pos
  have hr : 0 < ((r : ℝ) + 1) * P.N := by positivity
  simp only [criticalChromaticNumber,← P.N_eq,inv_div] at hc
  have hδ : 0 < ((r : ℝ)+1)*P.N - (P.N - (P.n 0 : ℝ)) - c*(((r : ℝ)+1)*P.N) := by
    have he := (div_lt_iff₀ hr).mp (show
        ((P.N : ℝ) - P.n 0) / (((r : ℝ)+1)*P.N) < 1 - c by linarith)
    linarith
  obtain ⟨d,hd⟩ := exists_nat_gt (c * P.K * P.N /
    (((r : ℝ)+1)*P.N - (P.N - (P.n 0 : ℝ)) - c*(((r : ℝ)+1)*P.N)))
  refine ⟨d,?_⟩
  have hm : P.N - P.n 0 ≤ (r+1) * P.N := by
    rw [Nat.succ_mul]; omega
  rw [Nat.cast_sub hm,Nat.cast_sub P.n0le,Nat.cast_mul (r+1),Nat.cast_add r 1,Nat.cast_one]
  linarith [(div_lt_iff₀ hδ).mp hd]


noncomputable def graph {l : ℕ} (E : P.W X d ≃ Fin l)
    (R : P.V → Row X → X → Prop) : GraphInput where
  order := l
  adjacency i j := decide (P.link R (E.symm i) (E.symm j))
  symmetric i j := by
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    exact ⟨P.link_symm R _ _,P.link_symm R _ _⟩
  loopless i := by simp [P.link_irrefl]

omit [Fintype X] in
lemma adj {l : ℕ} (E : P.W X d ≃ Fin l) (R : P.V → Row X → X → Prop)
    (x y : Fin l) : (P.graph E R).graph.Adj x y ↔ P.link R (E.symm x) (E.symm y) := by
  change decide _ = true ↔ _
  exact decide_eq_true_iff

lemma factor_iff {l : ℕ} (E : P.W X d ≃ Fin l) (R : P.V → Row X → X → Prop)
    (k : P.V) (hk : ∀ r y, R k r y → y = r.1) :
    HasFactor (SimpleGraph.completeMultipartiteGraph fun i => Fin (P.n i)) (P.graph E R) ↔
      Cover R := by
  constructor
  · rintro ⟨t,e,he⟩
    refine P.force (e.trans E.symm) ?_ k hk
    intro i u v huv
    exact (P.adj E R _ _).mp (he i u v huv)
  · intro h
    obtain ⟨e,he⟩ := P.build (d := d) h
    let q := (Fintype.equivFin (P.Y X d)).symm
    let L := (Equiv.prodCongr q (Equiv.refl P.H)).trans (e.trans E)
    refine ⟨_,L,?_⟩
    intro i u v hv
    apply (P.adj E R _ _).mpr
    change P.link R (E.symm (E (e (q i,u)))) (E.symm (E (e (q i,v))))
    rw [E.symm_apply_apply,E.symm_apply_apply]
    exact he _ _ _ hv

lemma degree {l : ℕ} (E : P.W X d ≃ Fin l) (R : P.V → Row X → X → Prop) (v : Fin l) :
    Fintype.card X * (d * (((r+1) * P.N - (P.N - P.n 0)))) ≤
      ((P.graph E R).graph.neighborSet v).ncard := by
  let i := P.col (E.symm v)
  let D := X × Fin d × ↥(P.good i)
  let f : D → Fin l := fun x => E (.inr (.inr ((x.1,x.2.1,x.2.2.val.1),x.2.2.val.2)))
  have hi : Function.Injective f := by
    rintro ⟨x,t,⟨⟨a,u⟩,ha⟩⟩ ⟨y,w,⟨⟨b,v⟩,hb⟩⟩ eq
    have h := E.injective eq
    simp [Prod.ext_iff] at h
    rcases h with ⟨⟨rfl,rfl,rfl⟩,rfl⟩
    rfl
  have hs : Set.range f ⊆ (P.graph E R).graph.neighborSet v := by
    rintro _ ⟨x,rfl⟩
    apply (P.adj E R _ _).mpr
    unfold f
    rw [E.symm_apply_apply]
    exact .inl (Ne.symm (mem_filter.mp x.2.2.property).2)
  refine le_trans ?_ (Set.ncard_le_ncard hs)
  change _ ≤ Set.ncard (α := Fin l) (Set.range f)
  rw [Set.ncard_range_of_injective hi,Nat.card_eq_fintype_card]
  unfold D
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_fin,Fintype.card_coe]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (P.good_size _))

lemma promise {c : ℝ} (hb : c * ((P.K : ℝ) + d * ((r : ℝ)+1)) * P.N ≤
      d * ((((r+1) * P.N - (P.N - P.n 0) : ℕ)) : ℝ))
    [Nonempty X] {l : ℕ} (E : P.W X d ≃ Fin l) (R : P.V → Row X → X → Prop) :
    0 < (P.graph E R).order ∧ ∀ v, c * ((P.graph E R).order : ℝ) ≤
      (((P.graph E R).graph.neighborSet v).ncard : ℝ) := by
  have hn : (P.graph E R).order = Fintype.card X * (P.K + d*(r+1)) * P.N :=
    (Fintype.card_fin l).symm.trans ((Fintype.card_congr E).symm.trans P.orderW)
  constructor
  · rw [hn]
    exact Nat.mul_pos (Nat.mul_pos Fintype.card_pos (by unfold K; omega)) P.N_pos
  intro v
  refine le_trans ?_ (Nat.cast_le.mpr (P.degree E R v))
  rw [hn,Nat.cast_mul,Nat.cast_mul,Nat.cast_add P.K,Nat.cast_mul d (r+1),Nat.cast_add r 1,Nat.cast_one,
    Nat.cast_mul (Fintype.card X),Nat.cast_mul d]
  linarith [mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α := ℝ) (Fintype.card X))]
end Plan


abbrev Coord := ℕ × ℕ
abbrev Query := CNF × Coord × Coord
def coords {f : CNF} (x : Cell f) : Coord := (x.1.val,x.2.val)
abbrev Test := ∀ f : CNF, Cell f → Cell f → Prop
def Regular (p : Test) := ∃ g : Query → Bool, IsPolyTime g ∧
  ∀ f x y, g (f,coords x,coords y) = true ↔ p f x y

namespace Regular
variable {p q : Test}

lemma const (A : Prop) : Regular (fun _ _ _ => A) :=
  ⟨fun _ => decide A,isPolyTime_const _,by simp⟩
lemma conj (hp : Regular p) (hq : Regular q) :
    Regular (fun f x y => p f x y ∧ q f x y) := by
  obtain ⟨g,hg,eg⟩ := hp
  obtain ⟨h,hh,eh⟩ := hq
  exact ⟨_,pt_and hg hh,fun f x y => by simp only [Bool.and_eq_true,eg,eh]⟩
lemma disj (hp : Regular p) (hq : Regular q) :
    Regular (fun f x y => p f x y ∨ q f x y) := by
  obtain ⟨g,hg,eg⟩ := hp
  obtain ⟨h,hh,eh⟩ := hq
  exact ⟨_,pt_or hg hh,fun f x y => by simp only [Bool.or_eq_true,eg,eh]⟩
lemma neg (hp : Regular p) : Regular (fun f x y => ¬ p f x y) := by
  obtain ⟨g,hg,eg⟩ := hp
  exact ⟨fun w => !(g w),isPolyTime_comp hg isPolyTime_not,fun f x y => by
    simp only [← eg]; simp⟩
lemma flip (hp : Regular p) : Regular (fun f x y => p f y x) := by
  obtain ⟨g,hg,eg⟩ := hp
  have h : IsPolyTime (fun w : Query => (w.1,w.2.2,w.2.1)) :=
    isPolyTime_pair isPolyTime_fst (isPolyTime_pair (pt_snd isPolyTime_snd)
      (pt_fst isPolyTime_snd))
  exact ⟨_,isPolyTime_comp h hg,fun f x y => eg f y x⟩
lemma cong (hp : Regular p) (he : ∀ f x y, p f x y ↔ q f x y) : Regular q := by
  have : p = q := by funext f x y; exact propext (he _ _ _)
  exact this ▸ hp

lemma eq1 : Regular (fun _ x y => x.1 = y.1) := by
  have h := isPolyTime_id (α := Query)
  exact ⟨_,pt_eqNat (pt_fst (pt_fst (pt_snd h))) (pt_fst (pt_snd (pt_snd h))),
    fun _ _ _ => decide_eq_true_iff.trans Fin.ext_iff.symm⟩
lemma eq2 : Regular (fun _ x y => x.2 = y.2) := by
  have h := isPolyTime_id (α := Query)
  exact ⟨_,pt_eqNat (pt_snd (pt_fst (pt_snd h))) (pt_snd (pt_snd (pt_snd h))),
    fun _ _ _ => decide_eq_true_iff.trans Fin.ext_iff.symm⟩
lemma equal : Regular (fun _ x y => x = y) :=
  (eq1.conj eq2).cong (fun _ _ _ => Prod.ext_iff.symm)
lemma zero : Regular (fun f _ y => y.1 = rootVar f) := by
  have h := isPolyTime_id (α := Query)
  exact ⟨_,pt_eqNat (pt_fst (pt_snd (pt_snd h))) (isPolyTime_const 0),
    fun f _ y => decide_eq_true_iff.trans
      (show y.1.val = (rootVar f).val ↔ y.1 = rootVar f from Fin.ext_iff.symm)⟩
lemma rot : Regular (fun _ x y => y.2 = finRotate _ x.2) := by
  have h := isPolyTime_id (α := Query)
  have hl := pt_len (isPolyTime_comp (pt_fst h) pt_clauses)
  have hm := pt_modNat (pt_addNat (pt_snd (pt_fst (pt_snd h))) (isPolyTime_const 1)) hl
  refine ⟨_,pt_eqNat (pt_snd (pt_snd (pt_snd h))) hm,?_⟩
  intro f x y
  refine decide_eq_true_iff.trans ?_
  have aux (n : ℕ) (i : Fin n.succ) :
      (i.val + 1) % n.succ = (finRotate n.succ i).val := by
    rw [coe_finRotate]
    split
    · subst i; simp
    · exact Nat.mod_eq_of_lt (Nat.succ_lt_succ (Fin.val_lt_last ‹i ≠ Fin.last n›))
  refine Iff.trans ?_ (show y.2.val = (finRotate _ x.2).val ↔
      y.2 = finRotate _ x.2 from Fin.ext_iff.symm)
  exact iff_of_eq (congrArg (fun a => y.2.val = a) (aux f.length x.2))
lemma present (b : Bool) : Regular (fun f x _ => hit f x b) := by
  have h := isPolyTime_id (α := Query)
  have hi := pt_getD 0 (isPolyTime_comp (pt_fst h) pt_keys) (pt_fst (pt_fst (pt_snd h)))
  have hj := pt_getD [] (isPolyTime_comp (pt_fst h) pt_clauses) (pt_snd (pt_fst (pt_snd h)))
  refine ⟨_,isPolyTime_comp (isPolyTime_pair (isPolyTime_pair hi (isPolyTime_const b)) hj)
    pt_litMem,?_⟩
  intro f x y
  simp [hit,coords,x.1.isLt,x.2.isLt]
lemma wires {V : Type} (a : Pins V) (k : V) (b : Bool) :
    Regular (fun f x y => route a f k (x,b) y) := by
  have hh := zero.neg.disj (present b)
  have ht : Regular (fun _ x y => y.2 =
      if k = a.shift ∧ b = true then finRotate _ x.2 else x.2) := by
    by_cases h : k = a.shift ∧ b = true
    · simp only [if_pos h]; exact rot
    · simp only [if_neg h]; exact eq2.flip
  refine ((const (k = a.check) |>.conj (eq2.flip.conj hh)).disj
    ((const (k ≠ a.check)).conj (eq1.flip.conj ht))).cong ?_
  intro f x y
  simp only [route,imp_iff_not_or]
end Regular


namespace Plan
variable {r : ℕ} (P : Plan r) (d : ℕ)
abbrev BRole := ((Bool × P.V) × P.V) ⊕ P.V
abbrev URole := (Bool × P.V) ⊕ Unit
abbrev Role := P.BRole ⊕ ((P.URole × P.Rest) ⊕ ((Fin d × Fin (r+1)) × P.H))

def bEquiv (X : Type) : X × P.BRole ≃ P.B X :=
  (Equiv.prodSumDistrib _ _ _).trans (Equiv.sumCongr
    ((Equiv.prodAssoc _ _ _).symm.trans
      (Equiv.prodCongr (Equiv.prodAssoc _ _ _).symm (Equiv.refl _))) (Equiv.refl _))
def uEquiv (X : Type) : X × P.URole ≃ P.U X :=
  (Equiv.prodSumDistrib _ _ _).trans (Equiv.sumCongr
    (Equiv.prodAssoc _ _ _).symm (Equiv.prodUnique _ _))
def roleEquiv (X : Type) : X × P.Role d ≃ P.W X d :=
  (Equiv.prodSumDistrib _ _ _).trans (Equiv.sumCongr (P.bEquiv X)
    ((Equiv.prodSumDistrib _ _ _).trans (Equiv.sumCongr
      ((Equiv.prodAssoc _ _ _).symm.trans (Equiv.prodCongr (P.uEquiv X) (Equiv.refl _)))
      (Equiv.prodAssoc _ _ _).symm)))

set_option maxHeartbeats 800000 in
lemma regInner (p : Pins P.V) (a b : P.BRole) :
    Regular (fun f x y => edge P.shape (route p f)
      (P.bEquiv _ (x,a)) (P.bEquiv _ (y,b))) := by
  rcases a with ⟨⟨s,k⟩,i⟩|k <;> rcases b with ⟨⟨t,l⟩,j⟩|l
  · refine ((Regular.equal.conj (Regular.const (s = t ∧ k = l ∧ i ≠ j ∧
      (i ∈ P.shape.legs ∨ j ∈ P.shape.legs)))).disj
        (Regular.equal.conj (Regular.const (s = t ∧ k ≠ l ∧ i = P.shape.tip ∧ j = P.shape.tip)))).cong ?_
    intro f x y
    change _ ↔ edge P.shape _ (priv ((x,s),k) i) (priv ((y,t),l) j)
    simp only [priv,edge,Prod.mk.injEq,and_assoc]
  · exact (Regular.const (i ∈ P.shape.legs)).conj
      ((Regular.const (k = l)).conj (Regular.wires p l s))
  · exact (Regular.const (j ∈ P.shape.legs)).conj
      ((Regular.const (l = k)).conj (Regular.wires p k t).flip)
  · exact Regular.const False

def shade : P.Role d → Ix r
  | .inl _ => 1
  | .inr (.inl (_,v)) => v.val.1
  | .inr (.inr ((_,j),u)) => rotate j u.1
lemma col_role {X : Type} (x : X) (a : P.Role d) :
    P.col (P.roleEquiv d X (x,a)) = P.shade d a := by
  rcases a with a| (⟨a,v⟩ | ⟨⟨k,j⟩,u⟩) <;> rfl

lemma regLink (p : Pins P.V) (a b : P.Role d) :
    Regular (fun f x y => P.link (route p f)
      (P.roleEquiv d _ (x,a)) (P.roleEquiv d _ (y,b))) := by
  have h := Regular.const (P.shade d a ≠ P.shade d b)
  rcases a with a|a <;> rcases b with b|b
  · refine (P.regInner p a b).cong ?_
    intro f x y
    exact (P.link_inner (d := d) _ _ _).symm
  all_goals
    refine h.cong ?_
    intro f x y
    simp only [link,P.col_role]
    simp [roleEquiv]
end Plan


/-- 两个已能逐项枚举的下标区间，其笛卡尔积也能逐项枚举。 -/
lemma pt_range_mul {α : Type} [BitstringEncoding α] {m n : α → ℕ}
    (hm : IsPolyTime (fun x => List.range (m x)))
    (hn : IsPolyTime (fun x => List.range (n x))) :
    IsPolyTime (fun x => List.range (m x * n x)) := by
  have hf := isPolyTime_comp (isPolyTime_fst (α := α) (β := ℕ)) hn
  have h : IsPolyTime (fun x => (List.range (m x)).flatMap fun _ => List.range (n x)) :=
    isPolyTime_flatMapCtx (h := fun p => List.range (n p.1)) hm hf
  have e (l : List ℕ) (a : ℕ) :
      (l.flatMap fun _ => List.range a).length = l.length * a := by
    induction l with
    | nil => simp
    | cons i l ih => simp [ih,Nat.succ_mul,Nat.add_comm]
  simpa only [e,List.length_range] using isPolyTime_comp h isPolyTime_listIndices

/-- 有限多个固定程序可按输入中的编号选择。 -/
lemma pt_select_finite {α I : Type} [BitstringEncoding α] [Fintype I]
    (key : I → ℕ) (hi : Function.Injective key)
    (g : I → α → Bool) (hg : ∀ i, IsPolyTime (g i)) :
    ∃ h : ℕ × α → Bool, IsPolyTime h ∧ ∀ i x, h (key i,x) = g i x := by
  suffices ∀ s : Finset I, ∃ h : ℕ × α → Bool, IsPolyTime h ∧
      ∀ i ∈ s, ∀ x, h (key i,x) = g i x by
    simpa using this univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨_,isPolyTime_const false,by simp⟩
  | @insert i s _ ih =>
    obtain ⟨h,hh,eh⟩ := ih
    refine ⟨_,isPolyTime_ite (pt_eqNat isPolyTime_fst (isPolyTime_const (key i)))
      (isPolyTime_comp isPolyTime_snd (hg i)) hh,?_⟩
    intro j hj x
    by_cases e : j = i
    · subst j; simp
    · have hne : key j ≠ key i := fun he => e (hi he)
      simpa [hne] using eh j ((mem_insert.mp hj).resolve_left e) x

abbrev IndexQuery := CNF × ℕ × ℕ

lemma map_range {α : Type} (n : ℕ) (g : ℕ → α) :
    (List.range n).map g = List.ofFn (fun i : Fin n => g i.val) := by
  apply List.ext_getElem
  · simp
  · intros; simp

lemma pt_matrix (G : CNF → GraphInput)
    (hl : IsPolyTime (fun f => List.range (G f).order))
    (g : IndexQuery → Bool) (hg : IsPolyTime g)
    (he : ∀ f (i j : Fin (G f).order), g (f,i.val,j.val) = (G f).adjacency i j) :
    IsPolyTime (fun f => matrix (G f)) := by
  have hf := isPolyTime_fst (α := CNF × ℕ) (β := ℕ)
  have hj := isPolyTime_snd (α := CNF × ℕ) (β := ℕ)
  have hq := isPolyTime_comp
    (isPolyTime_pair (pt_fst hf) (isPolyTime_pair (pt_snd hf) hj)) hg
  have hr := isPolyTime_comp (isPolyTime_fst (α := CNF) (β := ℕ)) hl
  have hrow : IsPolyTime (fun p : CNF × ℕ =>
      (List.range (G p.1).order).map fun j => g (p.1,p.2,j)) :=
    isPolyTime_mapCtx hr hq
  have h := isPolyTime_mapCtx hl hrow
  have e : (fun f => (List.range (G f).order).map fun i =>
      (List.range (G f).order).map fun j => g (f,i,j)) =
      (fun f => List.ofFn fun i => List.ofFn fun j => (G f).adjacency i j) := by
    funext f
    simp only [map_range,he]
  rw [e] at h
  simpa only [List.flatMap_id,matrix] using
    isPolyTime_comp h (isPolyTime_flatMap (isPolyTime_id (α := List Bool)))

/-- 顶点先按变量和子句排列，每个单元内部按固定的角色编号排列。 -/
abbrev volume (n : ℕ) (f : CNF) := (keys f).length * (clauses f).length * n
def number {I : Type} {n : ℕ} (e : I ≃ Fin n) (f : CNF) :
    Cell f × I ≃ Fin (volume n f) :=
  (Equiv.prodCongr finProdFinEquiv e).trans finProdFinEquiv

lemma pt_volume (n : ℕ) : IsPolyTime (fun f => List.range (volume n f)) := by
  have hk := isPolyTime_comp pt_keys isPolyTime_listIndices
  have hc := isPolyTime_comp pt_clauses isPolyTime_listIndices
  exact pt_range_mul (m := fun f => (keys f).length * (clauses f).length) (n := fun _ => n)
    (pt_range_mul (m := fun f => (keys f).length) (n := fun f => (clauses f).length) hk hc)
    (isPolyTime_const _)

def readCell (n : ℕ) (f : CNF) (i : ℕ) : Coord :=
  (i / n / (clauses f).length, i / n % (clauses f).length)

lemma pt_readCell {α : Type} [BitstringEncoding α] (n : ℕ)
    {f : α → CNF} {i : α → ℕ} (hf : IsPolyTime f) (hi : IsPolyTime i) :
    IsPolyTime (fun x => readCell n (f x) (i x)) :=
  isPolyTime_comp (isPolyTime_pair
    (isPolyTime_comp (isPolyTime_pair hi (isPolyTime_const n)) isPolyTime_divNat)
    (pt_len (isPolyTime_comp hf pt_clauses))) isPolyTime_divModNat

lemma numbered {I : Type} [Fintype I] {n : ℕ} (e : I ≃ Fin n)
    (R : I → I → Test) (hr : ∀ a b, Regular (R a b)) :
    ∃ g : IndexQuery → Bool, IsPolyTime g ∧
      ∀ f (i j : Fin (volume n f)),
        let x := (number e f).symm i
        let y := (number e f).symm j
        g (f,i.val,j.val) = true ↔ R x.2 y.2 f x.1 y.1 := by
  let k : I → ℕ := fun i => (e i).val
  have hk : Function.Injective k := fun _ _ h => e.injective (Fin.ext h)
  unfold Regular at hr
  choose g hg eg using hr
  choose a ha ea using fun i => pt_select_finite k hk (g i) (hg i)
  obtain ⟨b,hb,eb⟩ := pt_select_finite k hk a ha
  have hf := isPolyTime_fst (α := CNF) (β := ℕ × ℕ)
  have hi := pt_fst (isPolyTime_snd (α := CNF) (β := ℕ × ℕ))
  have hj := pt_snd (isPolyTime_snd (α := CNF) (β := ℕ × ℕ))
  have hp := isPolyTime_pair (pt_modNat hi (isPolyTime_const n))
    (isPolyTime_pair (pt_modNat hj (isPolyTime_const n))
      (isPolyTime_pair hf (isPolyTime_pair (pt_readCell n hf hi) (pt_readCell n hf hj))))
  refine ⟨_,isPolyTime_comp hp hb,?_⟩
  intro f i j
  have he (z : Fin (volume n f)) : z.val % n = k ((number e f).symm z).2 := by
    change z.val % n = (e (e.symm z.modNat)).val
    exact (congrArg Fin.val (e.apply_symm_apply z.modNat)).symm
  change b (i.val % n, j.val % n, f, readCell n f i.val, readCell n f j.val) = true ↔ _
  rw [he i,he j,eb,ea]
  exact eg _ _ f ((number e f).symm i).1 ((number e f).symm j).1

namespace Plan
variable {r : ℕ} (P : Plan r)

lemma pins_exist : Nonempty (Pins P.V) := by
  obtain ⟨a⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin 3) ≤ Fintype.card P.V by rw [Fintype.card_fin]; exact P.big)
  exact ⟨⟨a 0,a 1,a 2,a.injective.ne (by decide),a.injective.ne (by decide),
    a.injective.ne (by decide)⟩⟩

set_option maxHeartbeats 1000000 in
/-- 用单元和角色确定图的标号，使矩阵能按题面规定的顺序输出。 -/
lemma hard (c : ℝ) (hc : c < 1 - (criticalChromaticNumber P.n)⁻¹) :
    DenseFactorNPHard (SimpleGraph.completeMultipartiteGraph fun i => Fin (P.n i)) c := by
  obtain ⟨p⟩ := P.pins_exist
  obtain ⟨d,hd⟩ := P.budget c hc
  let n := Fintype.card (P.Role d)
  let e : P.Role d ≃ Fin n := Fintype.equivFin _
  let E (f : CNF) : P.W (Cell f) d ≃ Fin (volume n f) :=
    (P.roleEquiv d (Cell f)).symm.trans (number e f)
  let G (f : CNF) := P.graph (E f) (route p f)
  refine ⟨G,poly_graph G ?_ ?_,?_⟩
  · have h : IsPolyTime (fun f => volume n f) := by
      simpa only [List.length_range] using pt_len (pt_volume n)
    exact h
  · let R : P.Role d → P.Role d → Test := fun a b f x y =>
      P.link (route p f) (P.roleEquiv d (Cell f) (x,a)) (P.roleEquiv d (Cell f) (y,b))
    obtain ⟨g,hg,he⟩ := numbered e R (P.regLink d p)
    refine pt_matrix G (pt_volume n) g hg ?_
    intro f i j
    apply Bool.eq_iff_iff.mpr
    exact (he f i j).trans (P.adj (E f) (route p f) i j).symm
  · intro f
    let _ : Nonempty (Cell f) := ⟨(rootVar f,⟨0,by simp [clauses]⟩)⟩
    obtain ⟨ho,hv⟩ := P.promise hd (E f) (route p f)
    exact ⟨ho,hv,(sat_cover p f).trans (P.factor_iff (E f) (route p f) p.keep
      (fun x y => (route_keep p f x.1 y x.2).mp)).symm⟩
end Plan
end FactorProof

open OMA.S_opg_complexity_of_the_h_factor_problem

theorem OMA.solution : type_of% @OMA.S_opg_complexity_of_the_h_factor_problem.main := by
  intro r size hp hm h c _ hc
  rcases h with ⟨hr,hs⟩ | hs
  · let P : FactorProof.Plan r := ⟨size,hp,hm,{1}ᶜ,.inr ⟨rfl,hs,hr⟩⟩
    exact P.hard c hc
  · let P : FactorProof.Plan r := ⟨size,hp,hm,{0},.inl ⟨rfl,hs⟩⟩
    exact P.hard c hc
