import OMAStatements.S_mo_251145

open Turing StateTransition Computability
namespace OMA.S_mo_251145

abbrev eqAlphabet (α : Type) : Bool → Type
  | false => α
  | true => Bool

def eqStacks {α : Type} (xs : List α) (ys : List Bool) : ∀ k, List (eqAlphabet α k)
  | false => xs
  | true => ys

@[local simp] lemma eqUpdateIn {α : Type} (xs zs : List α) (ys : List Bool) :
    Function.update (eqStacks xs ys) false zs = eqStacks zs ys := by
  funext k
  cases k <;> rfl

@[local simp] lemma eqUpdateOut {α : Type} (xs : List α) (ys zs : List Bool) :
    Function.update (eqStacks xs ys) true zs = eqStacks xs zs := by
  funext k
  cases k <;> rfl

@[local simp] lemma eqStacksIn {α : Type} (xs : List α) (ys : List Bool) :
    eqStacks xs ys false = xs := rfl

@[local simp] lemma eqStacksOut {α : Type} (xs : List α) (ys : List Bool) :
    eqStacks xs ys true = ys := rfl

abbrev EqStmt (α : Type) := TM2.Stmt (eqAlphabet α) Bool Bool

def eqFinish {α : Type} (b : Bool) : EqStmt α :=
  .push true (fun _ => b) (.load (fun _ => false) .halt)

def eqDrain {α : Type} : EqStmt α :=
  .pop false (fun _ a => a.isNone)
    (.branch id (eqFinish false) (.goto (fun _ => false)))

def eqSymbol {α : Type} [DecidableEq α] (p : α) : Option α → Bool
  | none => false
  | some a => decide (a = p)

def eqCheck {α : Type} [DecidableEq α] : List α → EqStmt α
  | [] => .peek false (fun _ a => a.isNone)
      (.branch id (eqFinish true) (.goto (fun _ => false)))
  | p :: ps => .pop false (fun _ => @eqSymbol α _ p)
      (.branch id (eqCheck ps) (.goto (fun _ => false)))

abbrev eqMachine {α : Type} [Fintype α] [DecidableEq α] (p : List α) : FinTM2 where
  K := Bool
  k₀ := false
  k₁ := true
  Γ := eqAlphabet α
  Λ := Bool
  main := true
  σ := Bool
  initialState := false
  Γk₀Fin := ‹Fintype α›
  m b := if b then eqCheck p else eqDrain

lemma eqCheck_ok {α : Type} [DecidableEq α] (p : List α) (v : Bool) :
    TM2.stepAux (eqCheck p) v (eqStacks p []) = ⟨none, false, eqStacks [] [true]⟩ := by
  induction p generalizing v with
  | nil => simp [eqCheck, eqFinish, TM2.stepAux, List.head?, Option.isNone]
  | cons a p ih => simp [eqCheck, TM2.stepAux, List.head?, List.tail, eqSymbol, ih]

lemma eqCheck_bad {α : Type} [DecidableEq α] (p x : List α) (v : Bool) (h : x ≠ p) :
    ∃ y w, y.length ≤ x.length ∧
      TM2.stepAux (eqCheck p) v (eqStacks x []) = ⟨some false, w, eqStacks y []⟩ := by
  induction p generalizing x v with
  | nil =>
    cases x with
    | nil => exact (h rfl).elim
    | cons a x => exact ⟨a :: x, false, le_rfl, by simp [eqCheck, TM2.stepAux, List.head?, Option.isNone]⟩
  | cons a p ih =>
    cases x with
    | nil => exact ⟨[], false, le_rfl, by simp [eqCheck, TM2.stepAux, List.head?, List.tail, eqSymbol]⟩
    | cons b x =>
      by_cases hab : b = a
      · subst b
        obtain ⟨y, w, hlen, he⟩ := ih x true (fun hx => h (congrArg (List.cons a) hx))
        exact ⟨y, w, hlen.trans (Nat.le_succ _), by simpa [eqCheck, TM2.stepAux, List.head?, List.tail, eqSymbol] using he⟩
      · exact ⟨x, false, Nat.le_succ _, by simp [eqCheck, TM2.stepAux, List.head?, List.tail, eqSymbol, hab]⟩

lemma eqInit {α : Type} [Fintype α] [DecidableEq α] (p x : List α) :
    initList (eqMachine p) x = ⟨some true, false, eqStacks x []⟩ := by
  unfold initList
  apply congrArg (fun s => (⟨some true, false, s⟩ : (eqMachine p).Cfg))
  funext k
  cases k <;> rfl

lemma eqHalt {α : Type} [Fintype α] [DecidableEq α] (p : List α) (b : Bool) :
    haltList (eqMachine p) [b] = ⟨none, false, eqStacks [] [b]⟩ := by
  unfold haltList
  apply congrArg (fun s => (⟨none, false, s⟩ : (eqMachine p).Cfg))
  funext k
  cases k <;> rfl

def eqTimedStep {S : Type} {f : S → Option S} {a b : S} (h : f a = some b) :
    EvalsToInTime f a (some b) 1 := ⟨⟨1, h⟩, le_rfl⟩

def eqDrainRuns {α : Type} [Fintype α] [DecidableEq α] (p x : List α) (v : Bool) :
    EvalsToInTime (eqMachine p).step (⟨some false, v, eqStacks x []⟩ : (eqMachine p).Cfg)
      (some (haltList (eqMachine p) [false])) (x.length + 1) := by
  induction x generalizing v with
  | nil =>
    apply eqTimedStep
    rw [eqHalt]
    change some (TM2.stepAux eqDrain v (eqStacks [] [])) = _
    simp [eqDrain, eqFinish, TM2.stepAux, List.head?, List.tail, Option.isNone] <;> rfl
  | cons a x ih =>
    have h : (eqMachine p).step ⟨some false, v, eqStacks (a :: x) []⟩ =
        some ⟨some false, false, eqStacks x []⟩ := by
      change some (TM2.stepAux eqDrain v (eqStacks (a :: x) [])) = _
      simp [eqDrain, TM2.stepAux, List.head?, List.tail, Option.isNone] <;> rfl
    exact (eqTimedStep h).trans _ _ _ _ _ _ (ih false)

lemma eqRun {α : Type} [Fintype α] [DecidableEq α] (p x : List α) :
    Nonempty (TM2OutputsInTime (eqMachine p) x (some [decide (x = p)]) (x.length + 2)) := by
  change Nonempty (EvalsToInTime (eqMachine p).step (initList (eqMachine p) x)
    (some (haltList (eqMachine p) [decide (x = p)])) (x.length + 2))
  by_cases h : x = p
  · subst x
    simp only [decide_true]
    have hs : (eqMachine p).step (initList (eqMachine p) p) =
        some (haltList (eqMachine p) [true]) := by
      rw [eqInit, eqHalt]
      exact congrArg some (eqCheck_ok p false)
    exact ⟨⟨(eqTimedStep hs).toEvalsTo, (eqTimedStep hs).steps_le_m.trans (by omega)⟩⟩
  · obtain ⟨y, w, hlen, he⟩ := eqCheck_bad p x false h
    simp only [decide_eq_false h]
    have hstep : (eqMachine p).step (initList (eqMachine p) x) =
        some ⟨some false, w, eqStacks y []⟩ := by
      rw [eqInit]
      exact congrArg some he
    let run := EvalsToInTime.trans _ _ _ _ _ _ (eqTimedStep hstep) (eqDrainRuns p y w)
    exact ⟨⟨run.toEvalsTo, run.steps_le_m.trans (by omega)⟩⟩

lemma eqPoly {α γ : Type} [Fintype γ] [DecidableEq γ] (e : α → List γ) (p : List γ) :
    Nonempty (TM2ComputableInPolyTime e encodeBool (fun x => decide (e x = p))) := by
  refine ⟨{
    tm := eqMachine p
    inputAlphabet := Equiv.refl γ
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + Polynomial.C 2
    outputsFun := ?_ }⟩
  intro a
  change TM2OutputsInTime (eqMachine p) ((e a).map id) (some [decide (e a = p)]) _
  rw [List.map_id, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
  exact Classical.choice (eqRun p (e a))

def eqFlip : Bool ≃ Bool where
  toFun := Bool.not
  invFun := Bool.not
  left_inv := Bool.not_not
  right_inv := Bool.not_not

lemma eqRecode {α β γ : Type} {e : α → List γ} {d : α → Bool}
    {f : α → β} {out : β → List Bool} (s : Bool ≃ Bool)
    (h : ∀ a, List.map s.invFun (out (f a)) = [d a])
    (hd : Nonempty (TM2ComputableInPolyTime e encodeBool d)) :
    Nonempty (TM2ComputableInPolyTime e out f) := by
  obtain ⟨M⟩ := hd
  refine ⟨{
    tm := M.tm
    inputAlphabet := M.inputAlphabet
    outputAlphabet := M.outputAlphabet.trans s
    time := M.time
    outputsFun := ?_ }⟩
  intro a
  change TM2OutputsInTime M.tm (List.map M.inputAlphabet.invFun (e a))
    (some (List.map (M.outputAlphabet.invFun ∘ s.invFun) (out (f a)))) _
  rw [← List.map_map, h]
  exact M.outputsFun a

lemma eqNeg {α γ : Type} {e : α → List γ} {d : α → Bool}
    (hd : Nonempty (TM2ComputableInPolyTime e encodeBool d)) :
    Nonempty (TM2ComputableInPolyTime e encodeBool (fun x => !d x)) := by
  apply eqRecode eqFlip _ hd
  intro x
  change [!(!d x)] = [d x]
  simp

lemma eqOneP : InP oneWord := by
  refine ⟨_, eqPoly (id : Word → Word) [true], ?_⟩
  intro x
  change x = [true] ↔ decide (x = [true]) = true
  simp

lemma eqCoOneP : InP oneWordᶜ := by
  refine ⟨_, eqNeg (eqPoly (id : Word → Word) [true]), ?_⟩
  intro x
  change x ≠ [true] ↔ (!decide (x = [true])) = true
  simp

lemma eqKarp {A : Language} (hA : InP A) : Karp A oneWord ∧ Karp A oneWordᶜ := by
  obtain ⟨d, hd, ha⟩ := hA
  constructor
  · refine ⟨fun x => [d x], eqRecode (Equiv.refl Bool) (fun _ => rfl) hd, ?_⟩
    intro x
    rw [ha x]
    change d x = true ↔ [d x] ∈ oneWord
    simp [oneWord]
  · refine ⟨fun x => [!d x], eqRecode (Equiv.refl Bool) (fun _ => rfl) (eqNeg hd), ?_⟩
    intro x
    rw [ha x]
    change d x = true ↔ [!d x] ∈ oneWordᶜ
    simp [oneWord]

lemma eqNPWitness {A : Language} (v : Word × Word → Bool)
    (hv : Nonempty (TM2ComputableInPolyTime encodePair encodeBool v))
    (ha : ∀ x : Word, x ∈ A ↔ v (x, []) = true) : InNP A := by
  refine ⟨v, 0, hv, ?_⟩
  intro x
  rw [ha]
  constructor
  · intro h
    exact ⟨[], by simp, h⟩
  · rintro ⟨w, hw, h⟩
    have hlen : w.length = 0 := Nat.eq_zero_of_le_zero (by simpa using hw)
    have hw' : w = [] := List.length_eq_zero_iff.mp hlen
    simpa [hw'] using h

lemma eqPairNil (x : Word) : encodePair (x, []) = [some true, none] ↔ x = [true] := by
  cases x with
  | nil => simp [encodePair]
  | cons a x => cases x <;> simp [encodePair]

lemma eqOneNP : InNP oneWord := by
  refine eqNPWitness _ (eqPoly encodePair [some true, none]) ?_
  intro x
  change x = [true] ↔ decide (encodePair (x, []) = [some true, none]) = true
  simp [eqPairNil]

lemma eqCoOneNP : InNP oneWordᶜ := by
  refine eqNPWitness _ (eqNeg (eqPoly encodePair [some true, none])) ?_
  intro x
  change x ≠ [true] ↔ (!decide (encodePair (x, []) = [some true, none])) = true
  simp [eqPairNil]

lemma eqNoInjective : ¬ ∃ f : Word → Word, Reduces oneWordᶜ oneWord f ∧ Function.Injective f := by
  rintro ⟨f, hr, hf⟩
  have h₀ : f [] = [true] := by
    simpa [oneWord] using (hr []).mp (by simp [oneWord])
  have h₁ : f [false] = [true] := by
    simpa [oneWord] using (hr [false]).mp (by simp [oneWord])
  have h := hf (h₀.trans h₁.symm)
  cases h

end OMA.S_mo_251145

open OMA.S_mo_251145

theorem OMA.solution : type_of% @OMA.S_mo_251145.main := by
  have hk := (eqKarp eqCoOneP).1
  have hc : Collapse → NPComplete oneWord ∧ NPComplete oneWordᶜ := by
    intro h
    exact ⟨⟨eqOneNP, fun A ha => (eqKarp (h A ha)).1⟩,
      ⟨eqCoOneNP, fun A ha => (eqKarp (h A ha)).2⟩⟩
  refine ⟨eqOneP, eqCoOneP, hk, eqNoInjective, hc, ?_⟩
  intro h col
  obtain ⟨f, _, hr, hi⟩ := h _ _ (hc col).2 (hc col).1 hk
  exact eqNoInjective ⟨f, hr, hi⟩
