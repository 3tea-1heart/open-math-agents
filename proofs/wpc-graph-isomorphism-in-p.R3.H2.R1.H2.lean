import OMAReductions.R_wpc_graph_isomorphism_in_p_R3_H2_R1

/-!
# Proof of wpc-graph-isomorphism-in-p.R3.H2.R1.H2

Given any polynomial-time TM2 machine `F` computing `f : Rect × Rect → Bool` on the
delimited encoding `pair`, we construct a polynomial-time TM2 machine `R` computing
`g p = (decide (p.1.1 = p.2.1) && f p)`.

The machine `R` augments `F.tm` with three auxiliary `Bool` stacks (`work`, `stkA`, `stkB`)
and ten guard control labels:
1. Duplicate the input stack onto `work` (via a reverse pass into `stkA` and restore).
2. Parse `u = encodeNat p.1.1` from the doubly-delimited prefix of `work` onto `stkA`,
   skip the remainder of `delimit (pack p.1)`, parse `v = encodeNat p.2.1` onto `stkB`,
   and clear the remainder of `work`.
3. Compare `stkA = u.reverse` and `stkB = v.reverse` bit by bit.
   - If equal (hence `p.1.1 = p.2.1` by injectivity of `encodeNat`), all auxiliary stacks
     are empty and `F.tm`'s input stack holds the exact original input; jump directly to
     the translated program of `F.tm` (via `OMA.R_wpc_graph_isomorphism_in_p_R3.translate_machine`).
   - If unequal, clear `stkA`, `stkB`, and the input stack, push `false` onto the output
     stack, and halt.
-/

namespace OMA.P_wpc_graph_isomorphism_in_p_R3_H2_R1_H2

open OMA.S_wpc_graph_isomorphism_in_p
open OMA.R_wpc_graph_isomorphism_in_p_R3
open Turing StateTransition

private abbrev Rect : Type := Σ n : ℕ, Σ m : ℕ, Fin n → Fin m → Bool

private def pack (M : Rect) : List Bool :=
  delimit (Computability.encodeNat M.1) ++ delimit (Computability.encodeNat M.2.1) ++
    (List.finRange M.1).flatMap (fun i => (List.finRange M.2.1).map (M.2.2 i))

private def pair (p : Rect × Rect) : List Bool :=
  delimit (pack p.1) ++ pack p.2

private def esc : List Bool → List Bool
  | [] => []
  | b :: l => true :: b :: esc l

private lemma esc_length (l : List Bool) : (esc l).length = 2 * l.length := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    simp only [esc, List.length_cons, ih]
    omega

private lemma delimit_eq_esc_append (l : List Bool) : delimit l = esc l ++ [false] := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [delimit, esc, ih]

private lemma esc_append (u v : List Bool) : esc (u ++ v) = esc u ++ esc v := by
  induction u with
  | nil => rfl
  | cons b u ih => simp [esc, ih]

private lemma delimit_append (u v : List Bool) : delimit (u ++ v) = esc u ++ delimit v := by
  rw [delimit_eq_esc_append, esc_append, List.append_assoc, ← delimit_eq_esc_append]

private lemma encodeNat_eq_iff {a b : ℕ} :
    Computability.encodeNat a = Computability.encodeNat b ↔ a = b := by
  constructor
  · intro h
    have h' := congrArg Computability.decodeNat h
    simpa [Computability.decode_encodeNat] using h'
  · intro h
    rw [h]

private lemma pair_decomp (p : Rect × Rect) :
    ∃ rM rN : List Bool,
      let u := Computability.encodeNat p.1.1
      let v := Computability.encodeNat p.2.1
      pair p =
        esc (esc u) ++ (true :: false :: (esc rM ++ (false :: (esc v ++ (false :: rN))))) := by
  let u := Computability.encodeNat p.1.1
  let v := Computability.encodeNat p.2.1
  let rM := delimit (Computability.encodeNat p.1.2.1) ++
    (List.finRange p.1.1).flatMap (fun i => (List.finRange p.1.2.1).map (p.1.2.2 i))
  let rN := delimit (Computability.encodeNat p.2.2.1) ++
    (List.finRange p.2.1).flatMap (fun i => (List.finRange p.2.2.1).map (p.2.2.2 i))
  refine ⟨rM, rN, ?_⟩
  have hpack1 : pack p.1 = esc u ++ (false :: rM) := by
    simp only [pack, u, rM, delimit_eq_esc_append, List.append_assoc, List.cons_append,
      List.nil_append]
  have hpack2 : pack p.2 = esc v ++ (false :: rN) := by
    simp only [pack, v, rN, delimit_eq_esc_append, List.append_assoc, List.cons_append,
      List.nil_append]
  rw [pair, hpack1, hpack2, delimit_append]
  show (esc (esc u) ++ (true :: false :: delimit rM)) ++ (esc v ++ (false :: rN)) = _
  rw [delimit_eq_esc_append rM]
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  rfl

private def evals_step {α : Type*} {step : α → Option α} {a b : α} (h : step a = some b) :
    EvalsToInTime step a (some b) 1 :=
  ⟨⟨1, by simpa [Function.iterate_one, flip] using h⟩, le_rfl⟩

private def evals_mono {α : Type*} {step : α → Option α} {a : α} {b : Option α} {m₁ m₂ : ℕ}
    (h : EvalsToInTime step a b m₁) (hle : m₁ ≤ m₂) :
    EvalsToInTime step a b m₂ :=
  ⟨h.toEvalsTo, h.steps_le_m.trans hle⟩

private inductive AuxStk : Type
  | work
  | stkA
  | stkB
  deriving DecidableEq

private def auxStkEquiv : AuxStk ≃ Fin 3 where
  toFun
    | .work => ⟨0, by decide⟩
    | .stkA => ⟨1, by decide⟩
    | .stkB => ⟨2, by decide⟩
  invFun
    | ⟨0, _⟩ => .work
    | ⟨1, _⟩ => .stkA
    | ⟨_, _⟩ => .stkB
  left_inv
    | .work => rfl
    | .stkA => rfl
    | .stkB => rfl
  right_inv
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
    | ⟨2, _⟩ => rfl
    | ⟨n + 3, h⟩ => absurd h (by omega)

private instance : Fintype AuxStk := Fintype.ofEquiv (Fin 3) auxStkEquiv.symm

private inductive GuardLbl : Type
  | copy1
  | copy2
  | readU
  | skipR1
  | readV
  | clearWork
  | cmp
  | clearA
  | clearB
  | clearInp

private def guardLblEquiv : GuardLbl ≃ Fin 10 where
  toFun
    | .copy1 => ⟨0, by decide⟩
    | .copy2 => ⟨1, by decide⟩
    | .readU => ⟨2, by decide⟩
    | .skipR1 => ⟨3, by decide⟩
    | .readV => ⟨4, by decide⟩
    | .clearWork => ⟨5, by decide⟩
    | .cmp => ⟨6, by decide⟩
    | .clearA => ⟨7, by decide⟩
    | .clearB => ⟨8, by decide⟩
    | .clearInp => ⟨9, by decide⟩
  invFun
    | ⟨0, _⟩ => .copy1
    | ⟨1, _⟩ => .copy2
    | ⟨2, _⟩ => .readU
    | ⟨3, _⟩ => .skipR1
    | ⟨4, _⟩ => .readV
    | ⟨5, _⟩ => .clearWork
    | ⟨6, _⟩ => .cmp
    | ⟨7, _⟩ => .clearA
    | ⟨8, _⟩ => .clearB
    | ⟨_, _⟩ => .clearInp
  left_inv
    | .copy1 => rfl
    | .copy2 => rfl
    | .readU => rfl
    | .skipR1 => rfl
    | .readV => rfl
    | .clearWork => rfl
    | .cmp => rfl
    | .clearA => rfl
    | .clearB => rfl
    | .clearInp => rfl
  right_inv
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
    | ⟨2, _⟩ => rfl
    | ⟨3, _⟩ => rfl
    | ⟨4, _⟩ => rfl
    | ⟨5, _⟩ => rfl
    | ⟨6, _⟩ => rfl
    | ⟨7, _⟩ => rfl
    | ⟨8, _⟩ => rfl
    | ⟨9, _⟩ => rfl
    | ⟨n + 10, h⟩ => absurd h (by omega)

private instance : Fintype GuardLbl := Fintype.ofEquiv (Fin 10) guardLblEquiv.symm

private abbrev RΓ (M : FinTM2) : AuxStk ⊕ M.K → Type
  | Sum.inl _ => Bool
  | Sum.inr k => M.Γ k

private abbrev Rσ (M : FinTM2) : Type :=
  M.σ × (Option Bool × Option Bool)

private def mkStk (M : FinTM2) (sInp : List (M.Γ M.k₀)) (sW sA sB : List Bool) :
    ∀ k : AuxStk ⊕ M.K, List (RΓ M k)
  | Sum.inl .work => sW
  | Sum.inl .stkA => sA
  | Sum.inl .stkB => sB
  | Sum.inr k =>
    @dite (List (M.Γ k)) (k = M.k₀) (M.kDecidableEq k M.k₀)
      (fun h => h ▸ sInp) (fun _ => [])

private lemma mkStk_work (M : FinTM2) (sInp sW sA sB) :
    mkStk M sInp sW sA sB (Sum.inl .work) = sW := rfl

private lemma mkStk_stkA (M : FinTM2) (sInp sW sA sB) :
    mkStk M sInp sW sA sB (Sum.inl .stkA) = sA := rfl

private lemma mkStk_stkB (M : FinTM2) (sInp sW sA sB) :
    mkStk M sInp sW sA sB (Sum.inl .stkB) = sB := rfl

private lemma mkStk_inr_k0 (M : FinTM2) (sInp : List (M.Γ M.k₀)) (sW sA sB : List Bool) :
    mkStk M sInp sW sA sB (Sum.inr M.k₀) = sInp := by
  simp [mkStk]

private lemma update_mkStk_work (M : FinTM2) [DecidableEq (AuxStk ⊕ M.K)]
    (sInp : List (M.Γ M.k₀)) (sW sW' sA sB : List Bool) :
    Function.update (mkStk M sInp sW sA sB) (Sum.inl AuxStk.work) sW' =
      mkStk M sInp sW' sA sB := by
  funext k
  rcases k with s | k
  · cases s <;> simp [Function.update, mkStk]
  · simp [Function.update, mkStk]

private lemma update_mkStk_stkA (M : FinTM2) [DecidableEq (AuxStk ⊕ M.K)]
    (sInp : List (M.Γ M.k₀)) (sW sA sA' sB : List Bool) :
    Function.update (mkStk M sInp sW sA sB) (Sum.inl AuxStk.stkA) sA' =
      mkStk M sInp sW sA' sB := by
  funext k
  rcases k with s | k
  · cases s <;> simp [Function.update, mkStk]
  · simp [Function.update, mkStk]

private lemma update_mkStk_stkB (M : FinTM2) [DecidableEq (AuxStk ⊕ M.K)]
    (sInp : List (M.Γ M.k₀)) (sW sA sB sB' : List Bool) :
    Function.update (mkStk M sInp sW sA sB) (Sum.inl AuxStk.stkB) sB' =
      mkStk M sInp sW sA sB' := by
  funext k
  rcases k with s | k
  · cases s <;> simp [Function.update, mkStk]
  · simp [Function.update, mkStk]

private lemma update_mkStk_inr_k0 (M : FinTM2) [DecidableEq (AuxStk ⊕ M.K)]
    (sInp sInp' : List (M.Γ M.k₀)) (sW sA sB : List Bool) :
    Function.update (mkStk M sInp sW sA sB) (Sum.inr M.k₀) sInp' =
      mkStk M sInp' sW sA sB := by
  funext k
  rcases k with s | k
  · cases s <;> simp [Function.update, mkStk]
  · by_cases hk : k = M.k₀
    · subst hk; simp [Function.update, mkStk]
    · simp [Function.update, mkStk, hk]

private lemma mkStk_empty (M : FinTM2) :
    mkStk M [] [] [] [] = fun k : AuxStk ⊕ M.K => ([] : List (RΓ M k)) := by
  funext k
  rcases k with s | k
  · cases s <;> rfl
  · simp only [mkStk]
    split_ifs with h
    · subst h; rfl
    · rfl

private lemma update_empty_inr_k0 (M : FinTM2) [DecidableEq (AuxStk ⊕ M.K)]
    (sInp : List (M.Γ M.k₀)) :
    Function.update (fun k : AuxStk ⊕ M.K => ([] : List (RΓ M k))) (Sum.inr M.k₀) sInp =
      mkStk M sInp [] [] [] := by
  rw [← mkStk_empty M]
  exact update_mkStk_inr_k0 M [] sInp [] [] []

private def guardProg {f : Rect × Rect → Bool}
    (F : TM2ComputableInPolyTime pair encodeBool f) :
    GuardLbl → TM2.Stmt (RΓ F.tm) (GuardLbl ⊕ F.tm.Λ) (Rσ F.tm)
  | .copy1 =>
    TM2.Stmt.pop (Sum.inr F.tm.k₀)
      (fun _ x => (F.tm.initialState, (x.map F.inputAlphabet, none))) <|
      TM2.Stmt.branch (fun v => v.2.1.isSome)
        (TM2.Stmt.push (Sum.inl .stkA) (fun v => v.2.1.getD false) <|
          TM2.Stmt.goto (fun _ => Sum.inl .copy1))
        (TM2.Stmt.goto (fun _ => Sum.inl .copy2))
  | .copy2 =>
    TM2.Stmt.pop (Sum.inl .stkA) (fun _ b => (F.tm.initialState, (b, none))) <|
      TM2.Stmt.branch (fun v => v.2.1.isSome)
        (TM2.Stmt.push (Sum.inr F.tm.k₀) (fun v => F.inputAlphabet.invFun (v.2.1.getD false)) <|
          TM2.Stmt.push (Sum.inl .work) (fun v => v.2.1.getD false) <|
            TM2.Stmt.goto (fun _ => Sum.inl .copy2))
        (TM2.Stmt.goto (fun _ => Sum.inl .readU))
  | .readU =>
    TM2.Stmt.pop (Sum.inl .work) (fun v _ => v) <|
      TM2.Stmt.pop (Sum.inl .work) (fun _ b => (F.tm.initialState, (b, none))) <|
        TM2.Stmt.branch (fun v => decide (v.2.1 = some true))
          (TM2.Stmt.pop (Sum.inl .work) (fun v _ => v) <|
            TM2.Stmt.pop (Sum.inl .work) (fun _ b => (F.tm.initialState, (b, none))) <|
              TM2.Stmt.push (Sum.inl .stkA) (fun v => v.2.1.getD false) <|
                TM2.Stmt.goto (fun _ => Sum.inl .readU))
          (TM2.Stmt.goto (fun _ => Sum.inl .skipR1))
  | .skipR1 =>
    TM2.Stmt.pop (Sum.inl .work) (fun _ b => (F.tm.initialState, (b, none))) <|
      TM2.Stmt.branch (fun v => decide (v.2.1 = some true))
        (TM2.Stmt.pop (Sum.inl .work) (fun v _ => v) <|
          TM2.Stmt.goto (fun _ => Sum.inl .skipR1))
        (TM2.Stmt.goto (fun _ => Sum.inl .readV))
  | .readV =>
    TM2.Stmt.pop (Sum.inl .work) (fun _ b => (F.tm.initialState, (b, none))) <|
      TM2.Stmt.branch (fun v => decide (v.2.1 = some true))
        (TM2.Stmt.pop (Sum.inl .work) (fun _ b => (F.tm.initialState, (b, none))) <|
          TM2.Stmt.push (Sum.inl .stkB) (fun v => v.2.1.getD false) <|
            TM2.Stmt.goto (fun _ => Sum.inl .readV))
        (TM2.Stmt.goto (fun _ => Sum.inl .clearWork))
  | .clearWork =>
    TM2.Stmt.pop (Sum.inl .work) (fun _ b => (F.tm.initialState, (b, none))) <|
      TM2.Stmt.branch (fun v => v.2.1.isSome)
        (TM2.Stmt.goto (fun _ => Sum.inl .clearWork))
        (TM2.Stmt.goto (fun _ => Sum.inl .cmp))
  | .cmp =>
    TM2.Stmt.pop (Sum.inl .stkA) (fun _ a => (F.tm.initialState, (a, none))) <|
      TM2.Stmt.pop (Sum.inl .stkB) (fun v b => (F.tm.initialState, (v.2.1, b))) <|
        TM2.Stmt.branch (fun v => decide (v.2.1 = v.2.2))
          (TM2.Stmt.branch (fun v => v.2.1.isSome)
            (TM2.Stmt.goto (fun _ => Sum.inl .cmp))
            (TM2.Stmt.goto (fun _ => Sum.inr F.tm.main)))
          (TM2.Stmt.goto (fun _ => Sum.inl .clearA))
  | .clearA =>
    TM2.Stmt.pop (Sum.inl .stkA) (fun _ b => (F.tm.initialState, (b, none))) <|
      TM2.Stmt.branch (fun v => v.2.1.isSome)
        (TM2.Stmt.goto (fun _ => Sum.inl .clearA))
        (TM2.Stmt.goto (fun _ => Sum.inl .clearB))
  | .clearB =>
    TM2.Stmt.pop (Sum.inl .stkB) (fun _ b => (F.tm.initialState, (b, none))) <|
      TM2.Stmt.branch (fun v => v.2.1.isSome)
        (TM2.Stmt.goto (fun _ => Sum.inl .clearB))
        (TM2.Stmt.goto (fun _ => Sum.inl .clearInp))
  | .clearInp =>
    TM2.Stmt.pop (Sum.inr F.tm.k₀)
      (fun _ x => (F.tm.initialState, (x.map F.inputAlphabet, none))) <|
      TM2.Stmt.branch (fun v => v.2.1.isSome)
        (TM2.Stmt.goto (fun _ => Sum.inl .clearInp))
        (TM2.Stmt.push (Sum.inr F.tm.k₁) (fun _ => F.outputAlphabet.invFun false) TM2.Stmt.halt)

lemma guard_polytime (f : Rect × Rect → Bool)
    (hTM : Nonempty (TM2ComputableInPolyTime pair encodeBool f)) :
    ∃ g : Rect × Rect → Bool,
      Nonempty (TM2ComputableInPolyTime pair encodeBool g) ∧
      ∀ p, g p = (decide (p.1.1 = p.2.1) && f p) := by
  obtain ⟨F⟩ := hTM
  let M : FinTM2 := F.tm
  let _ := M.kFin
  let _ := M.ΛFin
  let _ := M.σFin
  obtain ⟨pProg, hpProg⟩ := translate_machine M (B := RΓ M)
    (Sum.inr : M.K → AuxStk ⊕ M.K) Sum.inr_injective (fun k => Equiv.refl (M.Γ k))
    (Sum.inr : M.Λ → GuardLbl ⊕ M.Λ) none
    (fun s => (s, (none, none))) Prod.fst (fun _ => rfl)
  let prog : GuardLbl ⊕ M.Λ → TM2.Stmt (RΓ M) (GuardLbl ⊕ M.Λ) (Rσ M) :=
    Sum.elim (guardProg F) pProg
  let R : FinTM2 :=
    { K := AuxStk ⊕ M.K
      k₀ := Sum.inr M.k₀
      k₁ := Sum.inr M.k₁
      Γ := RΓ M
      Λ := GuardLbl ⊕ M.Λ
      main := Sum.inl .copy1
      σ := Rσ M
      initialState := (M.initialState, (none, none))
      Γk₀Fin := M.Γk₀Fin
      m := prog }
  have hinv : ∀ b : Bool, F.inputAlphabet (F.inputAlphabet.invFun b) = b :=
    F.inputAlphabet.apply_symm_apply
  have exec_copy1 : ∀ (xs acc : List Bool) (v : Rσ M),
      Nonempty (EvalsToInTime R.step
        ⟨some (Sum.inl .copy1), v, mkStk M (xs.map F.inputAlphabet.invFun) [] acc []⟩
        (some ⟨some (Sum.inl .copy2), (M.initialState, (none, none)),
          mkStk M [] [] (xs.reverse ++ acc) []⟩)
        (xs.length + 1)) := by
    intro xs
    induction xs with
    | nil =>
      intro acc v
      refine ⟨evals_step ?_⟩
      change some (TM2.stepAux (guardProg F .copy1) v (mkStk M [] [] acc [])) = _
      simp [M, guardProg, TM2.stepAux, mkStk_inr_k0, update_mkStk_inr_k0]; rfl
    | cons b xs ih =>
      intro acc v
      have h1 : EvalsToInTime R.step
          ⟨some (Sum.inl .copy1), v, mkStk M ((b :: xs).map F.inputAlphabet.invFun) [] acc []⟩
          (some ⟨some (Sum.inl .copy1), (M.initialState, (some b, none)),
            mkStk M (xs.map F.inputAlphabet.invFun) [] (b :: acc) []⟩) 1 := by
        refine evals_step ?_
        change some (TM2.stepAux (guardProg F .copy1) v
          (mkStk M (F.inputAlphabet.invFun b :: xs.map F.inputAlphabet.invFun) [] acc [])) = _
        simp [M, guardProg, TM2.stepAux, mkStk_inr_k0, update_mkStk_inr_k0, hinv,
          mkStk_stkA, update_mkStk_stkA]; rfl
      obtain ⟨h2⟩ := ih (b :: acc) (M.initialState, (some b, none))
      have h12 := EvalsToInTime.trans R.step 1 (xs.length + 1) _ _ _ h1 h2
      have hrev : xs.reverse ++ b :: acc = (b :: xs).reverse ++ acc := by
        simp [List.reverse_cons, List.append_assoc]
      rw [hrev] at h12
      exact ⟨evals_mono h12 (by simp)⟩
  have exec_copy2 : ∀ (ys acc : List Bool) (v : Rσ M),
      Nonempty (EvalsToInTime R.step
        ⟨some (Sum.inl .copy2), v, mkStk M (acc.map F.inputAlphabet.invFun) acc ys []⟩
        (some ⟨some (Sum.inl .readU), (M.initialState, (none, none)),
          mkStk M ((ys.reverse ++ acc).map F.inputAlphabet.invFun) (ys.reverse ++ acc) [] []⟩)
        (ys.length + 1)) := by
    intro ys
    induction ys with
    | nil =>
      intro acc v
      refine ⟨evals_step ?_⟩
      change some (TM2.stepAux (guardProg F .copy2) v
        (mkStk M (acc.map F.inputAlphabet.invFun) acc [] [])) = _
      simp [M, guardProg, TM2.stepAux, mkStk_stkA, update_mkStk_stkA]; rfl
    | cons b ys ih =>
      intro acc v
      have h1 : EvalsToInTime R.step
          ⟨some (Sum.inl .copy2), v, mkStk M (acc.map F.inputAlphabet.invFun) acc (b :: ys) []⟩
          (some ⟨some (Sum.inl .copy2), (M.initialState, (some b, none)),
            mkStk M ((b :: acc).map F.inputAlphabet.invFun) (b :: acc) ys []⟩) 1 := by
        refine evals_step ?_
        change some (TM2.stepAux (guardProg F .copy2) v
          (mkStk M (acc.map F.inputAlphabet.invFun) acc (b :: ys) [])) = _
        simp [M, guardProg, TM2.stepAux, mkStk_stkA, update_mkStk_stkA,
          mkStk_inr_k0, update_mkStk_inr_k0, mkStk_work, update_mkStk_work]; rfl
      obtain ⟨h2⟩ := ih (b :: acc) (M.initialState, (some b, none))
      have h12 := EvalsToInTime.trans R.step 1 (ys.length + 1) _ _ _ h1 h2
      have hrev : ys.reverse ++ b :: acc = (b :: ys).reverse ++ acc := by
        simp [List.reverse_cons, List.append_assoc]
      rw [hrev] at h12
      exact ⟨evals_mono h12 (by simp)⟩
  have exec_readU : ∀ (sInp : List (M.Γ M.k₀)) (u rest acc : List Bool) (v : Rσ M),
      Nonempty (EvalsToInTime R.step
        ⟨some (Sum.inl .readU), v, mkStk M sInp (esc (esc u) ++ true :: false :: rest) acc []⟩
        (some ⟨some (Sum.inl .skipR1), (M.initialState, (some false, none)),
          mkStk M sInp rest (u.reverse ++ acc) []⟩)
        (u.length + 1)) := by
    intro sInp u
    induction u with
    | nil =>
      intro rest acc v
      refine ⟨evals_step ?_⟩
      change some (TM2.stepAux (guardProg F .readU) v
        (mkStk M sInp (true :: false :: rest) acc [])) = _
      simp [M, guardProg, TM2.stepAux, mkStk_work, update_mkStk_work]; rfl
    | cons b u ih =>
      intro rest acc v
      have h1 : EvalsToInTime R.step
          ⟨some (Sum.inl .readU), v,
            mkStk M sInp (esc (esc (b :: u)) ++ true :: false :: rest) acc []⟩
          (some ⟨some (Sum.inl .readU), (M.initialState, (some b, none)),
            mkStk M sInp (esc (esc u) ++ true :: false :: rest) (b :: acc) []⟩) 1 := by
        refine evals_step ?_
        change some (TM2.stepAux (guardProg F .readU) v
          (mkStk M sInp (true :: true :: true :: b :: (esc (esc u) ++ true :: false :: rest))
            acc [])) = _
        simp [M, guardProg, TM2.stepAux, mkStk_work, update_mkStk_work,
          mkStk_stkA, update_mkStk_stkA]; rfl
      obtain ⟨h2⟩ := ih rest (b :: acc) (M.initialState, (some b, none))
      have h12 := EvalsToInTime.trans R.step 1 (u.length + 1) _ _ _ h1 h2
      have hrev : u.reverse ++ b :: acc = (b :: u).reverse ++ acc := by
        simp [List.reverse_cons, List.append_assoc]
      rw [hrev] at h12
      exact ⟨evals_mono h12 (by simp)⟩
  have exec_skipR1 : ∀ (sInp : List (M.Γ M.k₀)) (rM rest sA : List Bool) (v : Rσ M),
      Nonempty (EvalsToInTime R.step
        ⟨some (Sum.inl .skipR1), v, mkStk M sInp (esc rM ++ false :: rest) sA []⟩
        (some ⟨some (Sum.inl .readV), (M.initialState, (some false, none)),
          mkStk M sInp rest sA []⟩)
        (rM.length + 1)) := by
    intro sInp rM
    induction rM with
    | nil =>
      intro rest sA v
      refine ⟨evals_step ?_⟩
      change some (TM2.stepAux (guardProg F .skipR1) v (mkStk M sInp (false :: rest) sA [])) = _
      simp [M, guardProg, TM2.stepAux, mkStk_work, update_mkStk_work]; rfl
    | cons b rM ih =>
      intro rest sA v
      have h1 : EvalsToInTime R.step
          ⟨some (Sum.inl .skipR1), v, mkStk M sInp (esc (b :: rM) ++ false :: rest) sA []⟩
          (some ⟨some (Sum.inl .skipR1), (M.initialState, (some true, none)),
            mkStk M sInp (esc rM ++ false :: rest) sA []⟩) 1 := by
        refine evals_step ?_
        change some (TM2.stepAux (guardProg F .skipR1) v
          (mkStk M sInp (true :: b :: (esc rM ++ false :: rest)) sA [])) = _
        simp [M, guardProg, TM2.stepAux, mkStk_work, update_mkStk_work]; rfl
      obtain ⟨h2⟩ := ih rest sA (M.initialState, (some true, none))
      exact ⟨evals_mono (EvalsToInTime.trans R.step 1 (rM.length + 1) _ _ _ h1 h2) (by simp)⟩
  have exec_readV : ∀ (sInp : List (M.Γ M.k₀)) (w rest sA acc : List Bool) (v : Rσ M),
      Nonempty (EvalsToInTime R.step
        ⟨some (Sum.inl .readV), v, mkStk M sInp (esc w ++ false :: rest) sA acc⟩
        (some ⟨some (Sum.inl .clearWork), (M.initialState, (some false, none)),
          mkStk M sInp rest sA (w.reverse ++ acc)⟩)
        (w.length + 1)) := by
    intro sInp w
    induction w with
    | nil =>
      intro rest sA acc v
      refine ⟨evals_step ?_⟩
      change some (TM2.stepAux (guardProg F .readV) v (mkStk M sInp (false :: rest) sA acc)) = _
      simp [M, guardProg, TM2.stepAux, mkStk_work, update_mkStk_work]; rfl
    | cons b w ih =>
      intro rest sA acc v
      have h1 : EvalsToInTime R.step
          ⟨some (Sum.inl .readV), v, mkStk M sInp (esc (b :: w) ++ false :: rest) sA acc⟩
          (some ⟨some (Sum.inl .readV), (M.initialState, (some b, none)),
            mkStk M sInp (esc w ++ false :: rest) sA (b :: acc)⟩) 1 := by
        refine evals_step ?_
        change some (TM2.stepAux (guardProg F .readV) v
          (mkStk M sInp (true :: b :: (esc w ++ false :: rest)) sA acc)) = _
        simp [M, guardProg, TM2.stepAux, mkStk_work, update_mkStk_work,
          mkStk_stkB, update_mkStk_stkB]; rfl
      obtain ⟨h2⟩ := ih rest sA (b :: acc) (M.initialState, (some b, none))
      have h12 := EvalsToInTime.trans R.step 1 (w.length + 1) _ _ _ h1 h2
      have hrev : w.reverse ++ b :: acc = (b :: w).reverse ++ acc := by
        simp [List.reverse_cons, List.append_assoc]
      rw [hrev] at h12
      exact ⟨evals_mono h12 (by simp)⟩
  have exec_clearWork : ∀ (sInp : List (M.Γ M.k₀)) (w sA sB : List Bool) (v : Rσ M),
      Nonempty (EvalsToInTime R.step
        ⟨some (Sum.inl .clearWork), v, mkStk M sInp w sA sB⟩
        (some ⟨some (Sum.inl .cmp), (M.initialState, (none, none)),
          mkStk M sInp [] sA sB⟩)
        (w.length + 1)) := by
    intro sInp w
    induction w with
    | nil =>
      intro sA sB v
      refine ⟨evals_step ?_⟩
      change some (TM2.stepAux (guardProg F .clearWork) v (mkStk M sInp [] sA sB)) = _
      simp [M, guardProg, TM2.stepAux, mkStk_work, update_mkStk_work]; rfl
    | cons b w ih =>
      intro sA sB v
      have h1 : EvalsToInTime R.step
          ⟨some (Sum.inl .clearWork), v, mkStk M sInp (b :: w) sA sB⟩
          (some ⟨some (Sum.inl .clearWork), (M.initialState, (some b, none)),
            mkStk M sInp w sA sB⟩) 1 := by
        refine evals_step ?_
        change some (TM2.stepAux (guardProg F .clearWork) v (mkStk M sInp (b :: w) sA sB)) = _
        simp [M, guardProg, TM2.stepAux, mkStk_work, update_mkStk_work]; rfl
      obtain ⟨h2⟩ := ih sA sB (M.initialState, (some b, none))
      exact ⟨evals_mono (EvalsToInTime.trans R.step 1 (w.length + 1) _ _ _ h1 h2) (by simp)⟩
  have exec_cmp_eq : ∀ (sInp : List (M.Γ M.k₀)) (a : List Bool) (v : Rσ M),
      Nonempty (EvalsToInTime R.step
        ⟨some (Sum.inl .cmp), v, mkStk M sInp [] a a⟩
        (some ⟨some (Sum.inr M.main), (M.initialState, (none, none)),
          mkStk M sInp [] [] []⟩)
        (a.length + 1)) := by
    intro sInp a
    induction a with
    | nil =>
      intro v
      refine ⟨evals_step ?_⟩
      change some (TM2.stepAux (guardProg F .cmp) v (mkStk M sInp [] [] [])) = _
      simp [M, guardProg, TM2.stepAux, mkStk_stkA, update_mkStk_stkA,
        mkStk_stkB, update_mkStk_stkB]; rfl
    | cons b a ih =>
      intro v
      have h1 : EvalsToInTime R.step
          ⟨some (Sum.inl .cmp), v, mkStk M sInp [] (b :: a) (b :: a)⟩
          (some ⟨some (Sum.inl .cmp), (M.initialState, (some b, some b)),
            mkStk M sInp [] a a⟩) 1 := by
        refine evals_step ?_
        change some (TM2.stepAux (guardProg F .cmp) v (mkStk M sInp [] (b :: a) (b :: a))) = _
        simp [M, guardProg, TM2.stepAux, mkStk_stkA, update_mkStk_stkA,
          mkStk_stkB, update_mkStk_stkB]; rfl
      obtain ⟨h2⟩ := ih (M.initialState, (some b, some b))
      exact ⟨evals_mono (EvalsToInTime.trans R.step 1 (a.length + 1) _ _ _ h1 h2) (by simp)⟩
  have exec_cmp_ne : ∀ (sInp : List (M.Γ M.k₀)) (a b : List Bool), a ≠ b → ∀ (v : Rσ M),
      ∃ (v' : Rσ M) (a' b' : List Bool),
        a'.length ≤ a.length ∧ b'.length ≤ b.length ∧
        Nonempty (EvalsToInTime R.step
          ⟨some (Sum.inl .cmp), v, mkStk M sInp [] a b⟩
          (some ⟨some (Sum.inl .clearA), v', mkStk M sInp [] a' b'⟩)
          (a.length + 1)) := by
    intro sInp a
    induction a with
    | nil =>
      intro b hne v
      cases b with
      | nil => exact absurd rfl hne
      | cons y bs =>
        refine ⟨(M.initialState, (none, some y)), [], bs, le_rfl, by simp, ⟨evals_step ?_⟩⟩
        change some (TM2.stepAux (guardProg F .cmp) v (mkStk M sInp [] [] (y :: bs))) = _
        simp [M, guardProg, TM2.stepAux, mkStk_stkA, update_mkStk_stkA,
          mkStk_stkB, update_mkStk_stkB]; rfl
    | cons x xs ih =>
      intro b hne v
      cases b with
      | nil =>
        refine ⟨(M.initialState, (some x, none)), xs, [], by simp, le_rfl,
          ⟨evals_mono (evals_step ?_) (by simp)⟩⟩
        change some (TM2.stepAux (guardProg F .cmp) v (mkStk M sInp [] (x :: xs) [])) = _
        simp [M, guardProg, TM2.stepAux, mkStk_stkA, update_mkStk_stkA,
          mkStk_stkB, update_mkStk_stkB]; rfl
      | cons y ys =>
        by_cases hxy : x = y
        · subst hxy
          have hxs : xs ≠ ys := fun h => hne (congrArg (List.cons x) h)
          have h1 : EvalsToInTime R.step
              ⟨some (Sum.inl .cmp), v, mkStk M sInp [] (x :: xs) (x :: ys)⟩
              (some ⟨some (Sum.inl .cmp), (M.initialState, (some x, some x)),
                mkStk M sInp [] xs ys⟩) 1 := by
            refine evals_step ?_
            change some (TM2.stepAux (guardProg F .cmp) v
              (mkStk M sInp [] (x :: xs) (x :: ys))) = _
            simp [M, guardProg, TM2.stepAux, mkStk_stkA, update_mkStk_stkA,
              mkStk_stkB, update_mkStk_stkB]; rfl
          obtain ⟨v', a', b', ha', hb', ⟨h2⟩⟩ := ih ys hxs (M.initialState, (some x, some x))
          refine ⟨v', a', b', ha'.trans (by simp), hb'.trans (by simp),
            ⟨evals_mono (EvalsToInTime.trans R.step 1 (xs.length + 1) _ _ _ h1 h2) (by simp)⟩⟩
        · refine ⟨(M.initialState, (some x, some y)), xs, ys, by simp, by simp,
            ⟨evals_mono (evals_step ?_) (by simp)⟩⟩
          change some (TM2.stepAux (guardProg F .cmp) v
            (mkStk M sInp [] (x :: xs) (y :: ys))) = _
          simp [M, guardProg, TM2.stepAux, mkStk_stkA, update_mkStk_stkA,
            mkStk_stkB, update_mkStk_stkB, hxy]; rfl
  have exec_clearA : ∀ (sInp : List (M.Γ M.k₀)) (a b : List Bool) (v : Rσ M),
      Nonempty (EvalsToInTime R.step
        ⟨some (Sum.inl .clearA), v, mkStk M sInp [] a b⟩
        (some ⟨some (Sum.inl .clearB), (M.initialState, (none, none)),
          mkStk M sInp [] [] b⟩)
        (a.length + 1)) := by
    intro sInp a
    induction a with
    | nil =>
      intro b v
      refine ⟨evals_step ?_⟩
      change some (TM2.stepAux (guardProg F .clearA) v (mkStk M sInp [] [] b)) = _
      simp [M, guardProg, TM2.stepAux, mkStk_stkA, update_mkStk_stkA]; rfl
    | cons x a ih =>
      intro b v
      have h1 : EvalsToInTime R.step
          ⟨some (Sum.inl .clearA), v, mkStk M sInp [] (x :: a) b⟩
          (some ⟨some (Sum.inl .clearA), (M.initialState, (some x, none)),
            mkStk M sInp [] a b⟩) 1 := by
        refine evals_step ?_
        change some (TM2.stepAux (guardProg F .clearA) v (mkStk M sInp [] (x :: a) b)) = _
        simp [M, guardProg, TM2.stepAux, mkStk_stkA, update_mkStk_stkA]; rfl
      obtain ⟨h2⟩ := ih b (M.initialState, (some x, none))
      exact ⟨evals_mono (EvalsToInTime.trans R.step 1 (a.length + 1) _ _ _ h1 h2) (by simp)⟩
  have exec_clearB : ∀ (sInp : List (M.Γ M.k₀)) (b : List Bool) (v : Rσ M),
      Nonempty (EvalsToInTime R.step
        ⟨some (Sum.inl .clearB), v, mkStk M sInp [] [] b⟩
        (some ⟨some (Sum.inl .clearInp), (M.initialState, (none, none)),
          mkStk M sInp [] [] []⟩)
        (b.length + 1)) := by
    intro sInp b
    induction b with
    | nil =>
      intro v
      refine ⟨evals_step ?_⟩
      change some (TM2.stepAux (guardProg F .clearB) v (mkStk M sInp [] [] [])) = _
      simp [M, guardProg, TM2.stepAux, mkStk_stkB, update_mkStk_stkB]; rfl
    | cons x b ih =>
      intro v
      have h1 : EvalsToInTime R.step
          ⟨some (Sum.inl .clearB), v, mkStk M sInp [] [] (x :: b)⟩
          (some ⟨some (Sum.inl .clearB), (M.initialState, (some x, none)),
            mkStk M sInp [] [] b⟩) 1 := by
        refine evals_step ?_
        change some (TM2.stepAux (guardProg F .clearB) v (mkStk M sInp [] [] (x :: b))) = _
        simp [M, guardProg, TM2.stepAux, mkStk_stkB, update_mkStk_stkB]; rfl
      obtain ⟨h2⟩ := ih (M.initialState, (some x, none))
      exact ⟨evals_mono (EvalsToInTime.trans R.step 1 (b.length + 1) _ _ _ h1 h2) (by simp)⟩
  have exec_clearInp : ∀ (sInp : List (M.Γ M.k₀)) (v : Rσ M),
      Nonempty (EvalsToInTime R.step
        ⟨some (Sum.inl .clearInp), v, mkStk M sInp [] [] []⟩
        (some (haltList R ([false].map F.outputAlphabet.invFun)))
        (sInp.length + 1)) := by
    intro sInp
    induction sInp with
    | nil =>
      intro v
      refine ⟨evals_step ?_⟩
      change some (TM2.stepAux (guardProg F .clearInp) v (mkStk M [] [] [] [])) =
        some (haltList R [F.outputAlphabet.invFun false])
      have hhalt : haltList R [F.outputAlphabet.invFun false] =
          ⟨none, R.initialState,
            Function.update (fun k : AuxStk ⊕ M.K => ([] : List (RΓ M k))) (Sum.inr M.k₁)
              [F.outputAlphabet.invFun false]⟩ := by
        rw [← singleton_halt R]
        rfl
      rw [hhalt]
      simp only [M, guardProg, TM2.stepAux, mkStk_inr_k0, update_mkStk_inr_k0,
        List.head?_nil, List.tail_nil, Option.map_none, Option.isSome_none, Bool.cond_false]
      rw [mkStk_empty]
      rfl
    | cons x sInp ih =>
      intro v
      have h1 : EvalsToInTime R.step
          ⟨some (Sum.inl .clearInp), v, mkStk M (x :: sInp) [] [] []⟩
          (some ⟨some (Sum.inl .clearInp), (M.initialState, (some (F.inputAlphabet x), none)),
            mkStk M sInp [] [] []⟩) 1 := by
        refine evals_step ?_
        change some (TM2.stepAux (guardProg F .clearInp) v (mkStk M (x :: sInp) [] [] [])) = _
        simp [M, guardProg, TM2.stepAux, mkStk_inr_k0, update_mkStk_inr_k0]; rfl
      obtain ⟨h2⟩ := ih (M.initialState, (some (F.inputAlphabet x), none))
      exact ⟨evals_mono (EvalsToInTime.trans R.step 1 (sInp.length + 1) _ _ _ h1 h2) (by simp)⟩
  let g : Rect × Rect → Bool := fun p => decide (p.1.1 = p.2.1) && f p
  let T : Polynomial ℕ := Polynomial.C 10 + Polynomial.C 6 * Polynomial.X + F.time
  refine ⟨g, ⟨{ tm := R
                inputAlphabet := F.inputAlphabet
                outputAlphabet := F.outputAlphabet
                time := T
                outputsFun := fun p => Classical.choice ?_ }⟩, fun _ => rfl⟩
  let xs := pair p
  let sInp := xs.map F.inputAlphabet.invFun
  let u := Computability.encodeNat p.1.1
  let v := Computability.encodeNat p.2.1
  obtain ⟨rM, rN, hdecomp⟩ := pair_decomp p
  have hlen : xs.length = 4 * u.length + 2 * rM.length + 2 * v.length + rN.length + 4 := by
    dsimp only [xs, u, v]
    rw [hdecomp]
    simp only [List.length_append, List.length_cons, esc_length]
    omega
  have hT : T.eval xs.length = 10 + 6 * xs.length + F.time.eval xs.length := by
    simp [T, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  have hinit : initList R sInp =
      ⟨some (Sum.inl .copy1), (M.initialState, (none, none)), mkStk M sInp [] [] []⟩ := by
    rw [← update_empty_inr_k0 M sInp, ← singleton_init R sInp]
    rfl
  obtain ⟨h0⟩ := exec_copy1 xs [] (M.initialState, (none, none))
  obtain ⟨h1⟩ := exec_copy2 xs.reverse [] (M.initialState, (none, none))
  have h0' : EvalsToInTime R.step
      (initList R sInp)
      (some ⟨some (Sum.inl .copy2), (M.initialState, (none, none)), mkStk M [] [] xs.reverse []⟩)
      (xs.length + 1) := by
    rw [hinit]
    simpa [sInp] using h0
  have h1' : EvalsToInTime R.step
      ⟨some (Sum.inl .copy2), (M.initialState, (none, none)), mkStk M [] [] xs.reverse []⟩
      (some ⟨some (Sum.inl .readU), (M.initialState, (none, none)), mkStk M sInp xs [] []⟩)
      (xs.length + 1) := by
    simpa [sInp, List.reverse_reverse, List.length_reverse] using h1
  have h01 := EvalsToInTime.trans R.step _ _ _ _ _ h0' h1'
  have hxs_eq : xs =
      esc (esc u) ++ (true :: false :: (esc rM ++ (false :: (esc v ++ (false :: rN))))) := hdecomp
  obtain ⟨h2⟩ := exec_readU sInp u (esc rM ++ (false :: (esc v ++ (false :: rN)))) []
    (M.initialState, (none, none))
  obtain ⟨h3⟩ := exec_skipR1 sInp rM (esc v ++ (false :: rN)) u.reverse
    (M.initialState, (some false, none))
  obtain ⟨h4⟩ := exec_readV sInp v rN u.reverse [] (M.initialState, (some false, none))
  obtain ⟨h5⟩ := exec_clearWork sInp rN u.reverse v.reverse (M.initialState, (some false, none))
  have h2' : EvalsToInTime R.step
      ⟨some (Sum.inl .readU), (M.initialState, (none, none)), mkStk M sInp xs [] []⟩
      (some ⟨some (Sum.inl .skipR1), (M.initialState, (some false, none)),
        mkStk M sInp (esc rM ++ (false :: (esc v ++ (false :: rN)))) u.reverse []⟩)
      (u.length + 1) := by
    rw [hxs_eq]
    simpa using h2
  have h4' : EvalsToInTime R.step
      ⟨some (Sum.inl .readV), (M.initialState, (some false, none)),
        mkStk M sInp (esc v ++ (false :: rN)) u.reverse []⟩
      (some ⟨some (Sum.inl .clearWork), (M.initialState, (some false, none)),
        mkStk M sInp rN u.reverse v.reverse⟩)
      (v.length + 1) := by
    simpa using h4
  have hpre :=
    EvalsToInTime.trans R.step _ _ _ _ _
      (EvalsToInTime.trans R.step _ _ _ _ _
        (EvalsToInTime.trans R.step _ _ _ _ _
          (EvalsToInTime.trans R.step _ _ _ _ _ h01 h2') h3) h4') h5
  by_cases hrow : p.1.1 = p.2.1
  · have huv : u = v := encodeNat_eq_iff.mpr hrow
    have hrev : u.reverse = v.reverse := congrArg List.reverse huv
    have hg : g p = f p := by simp [g, hrow]
    obtain ⟨h6⟩ := exec_cmp_eq sInp u.reverse (M.initialState, (none, none))
    have h6' : EvalsToInTime R.step
        ⟨some (Sum.inl .cmp), (M.initialState, (none, none)),
          mkStk M sInp [] u.reverse v.reverse⟩
        (some ⟨some (Sum.inr M.main), (M.initialState, (none, none)),
          mkStk M sInp [] [] []⟩)
        (u.length + 1) := by
      rw [← hrev]
      simpa [List.length_reverse] using h6
    obtain ⟨hM⟩ := hpProg prog (fun _ => rfl) sInp
      ((encodeBool (f p)).map F.outputAlphabet.invFun) (F.time.eval xs.length) (F.outputsFun p)
    have hid_in : sInp.map (Equiv.refl (M.Γ M.k₀)) = sInp := by
      change sInp.map id = sInp
      exact List.map_id _
    have hid_out : ((encodeBool (f p)).map F.outputAlphabet.invFun).map (Equiv.refl (M.Γ M.k₁)) =
        (encodeBool (f p)).map F.outputAlphabet.invFun := by
      change ((encodeBool (f p)).map F.outputAlphabet.invFun).map id = _
      exact List.map_id _
    have hhalt : haltList R ((encodeBool (f p)).map F.outputAlphabet.invFun) =
        ⟨none, (M.initialState, (none, none)),
          Function.update (fun k : AuxStk ⊕ M.K => ([] : List (RΓ M k))) (Sum.inr M.k₁)
            ((encodeBool (f p)).map F.outputAlphabet.invFun)⟩ := by
      rw [← singleton_halt R]
      rfl
    have hM' : EvalsToInTime R.step
        ⟨some (Sum.inr M.main), (M.initialState, (none, none)), mkStk M sInp [] [] []⟩
        (some (haltList R ((encodeBool (g p)).map F.outputAlphabet.invFun)))
        (F.time.eval xs.length) := by
      rw [hg, hhalt, ← update_empty_inr_k0 M sInp]
      erw [hid_in, hid_out] at hM
      exact hM
    have htot := EvalsToInTime.trans R.step _ _ _ _ _
      (EvalsToInTime.trans R.step _ _ _ _ _ hpre h6') hM'
    exact ⟨evals_mono htot (by rw [hT]; omega)⟩
  · have huv : u ≠ v := fun h => hrow (encodeNat_eq_iff.mp h)
    have hrev : u.reverse ≠ v.reverse := fun h => huv (List.reverse_inj.mp h)
    have hg : g p = false := by simp [g, hrow]
    obtain ⟨v', a', b', ha', hb', ⟨h6⟩⟩ :=
      exec_cmp_ne sInp u.reverse v.reverse hrev (M.initialState, (none, none))
    obtain ⟨h7⟩ := exec_clearA sInp a' b' v'
    obtain ⟨h8⟩ := exec_clearB sInp b' (M.initialState, (none, none))
    obtain ⟨h9⟩ := exec_clearInp sInp (M.initialState, (none, none))
    have htot :=
      EvalsToInTime.trans R.step _ _ _ _ _
        (EvalsToInTime.trans R.step _ _ _ _ _
          (EvalsToInTime.trans R.step _ _ _ _ _
            (EvalsToInTime.trans R.step _ _ _ _ _ hpre h6) h7) h8) h9
    have hsInp_len : sInp.length = xs.length := List.length_map _
    have ha'_u : a'.length ≤ u.length := by simpa [List.length_reverse] using ha'
    have hb'_v : b'.length ≤ v.length := by simpa [List.length_reverse] using hb'
    have hurg : u.reverse.length = u.length := List.length_reverse
    change Nonempty (EvalsToInTime R.step (initList R sInp)
      (some (haltList R ((encodeBool (g p)).map F.outputAlphabet.invFun))) (T.eval xs.length))
    rw [hg]
    exact ⟨evals_mono htot (by rw [hT, hsInp_len, hurg]; omega)⟩

end OMA.P_wpc_graph_isomorphism_in_p_R3_H2_R1_H2

theorem OMA.solution : OMA.R_wpc_graph_isomorphism_in_p_R3_H2_R1.H2 := by
  intro f hTM
  exact OMA.P_wpc_graph_isomorphism_in_p_R3_H2_R1_H2.guard_polytime f hTM
