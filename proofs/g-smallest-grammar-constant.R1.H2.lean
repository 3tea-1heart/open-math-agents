import OMAReductions.R_g_smallest_grammar_constant_R1

-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
-- Formalized with Codex for the statement by @nlhoahiep.
-- @TheBeems proposed the cutoff and literal grammar in reduction #387205.

/- One extra stack stores the original bits and flags computed by a finite scan.
   The return pass either restores the input for the original program, or writes
   the one-rule grammar directly. Each pass uses exactly input length + 1 steps,
   including the empty-stack test. Even on malformed encodings the bound holds. -/

namespace GrammarPatch
open Turing OMA.S_g_smallest_grammar_constant

def render {Q : Type} (step : Q → Bool → Q) (tag : Q → Bool) : Q → List Bool → List Bool
  | _, [] => []
  | q, b :: x => (if tag q then [true,true,b] else [b]) ++ render step tag (step q b) x

end GrammarPatch

namespace GrammarPatch
open Turing StateTransition
open OMA.S_g_smallest_grammar_constant
open Function

variable {Q : Type}

/-- One extra stack holds each original bit and its insertion flag. -/
abbrev tape (t : FinTM2) : Option t.K → Type
  | none => Bool × Bool
  | some k => t.Γ k

abbrev Label (t : FinTM2) (Q : Type) := t.Λ ⊕ (Q ⊕ Bool)
abbrev Reg (t : FinTM2) := t.σ × Option (Bool × Bool)
abbrev Cmd (t : FinTM2) (Q : Type) := TM2.Stmt (tape t) (Label t Q) (Reg t)
abbrev Config (t : FinTM2) (Q : Type) := TM2.Cfg (tape t) (Label t Q) (Reg t)
abbrev Store (t : FinTM2) := ∀ k, List (t.Γ k)

variable (t : FinTM2)

def extend (S : Store t) (a : List (Bool × Bool)) : ∀ k, List (tape t k)
  | none => a
  | some k => S k

theorem updateOld (S : Store t) (a : List (Bool × Bool)) (k : t.K) (v : List (t.Γ k)) :
    update (extend t S a) (some k) v = extend t (update S k v) a := by
  funext j
  cases j with
  | none => rw [update_of_ne (by simp)]; rfl
  | some i =>
    by_cases h : i = k
    · subst i
      rw [update_self]
      exact (update_self k v S).symm
    · rw [update_of_ne (by simpa using h)]
      exact (update_of_ne h v S).symm

theorem updateNew (S : Store t) (a b : List (Bool × Bool)) :
    update (extend t S a) none b = extend t S b := by
  funext j
  cases j with
  | none => rw [update_self]; rfl
  | some k => rw [update_of_ne (by simp)]; rfl

abbrev Runs {A : Type} (f : A → Option A) (n : ℕ) (a b : A) : Prop :=
  (flip bind f)^[n] (some a) = some b

end GrammarPatch

namespace GrammarPatch
open Turing StateTransition Function

/-- Execute the original instructions on the old stacks. -/
def carry (t : FinTM2) {Q : Type} : TM2.Stmt t.Γ t.Λ t.σ → Cmd t Q
  | .push k f r => .push (some k) (fun s => f s.1) (carry t r)
  | .peek k f r => .peek (some k) (fun s x => (f s.1 x, none)) (carry t r)
  | .pop k f r => .pop (some k) (fun s x => (f s.1 x, none)) (carry t r)
  | .load f r => .load (fun s => (f s.1, none)) (carry t r)
  | .branch f r s => .branch (fun v => f v.1) (carry t r) (carry t s)
  | .goto f => .goto (fun s => .inl (f s.1))
  | .halt => .halt

def embed (t : FinTM2) {Q : Type} (c : TM2.Cfg t.Γ t.Λ t.σ) : Config t Q :=
  ⟨c.l.map Sum.inl, (c.var, none), extend t c.stk []⟩

theorem carryAux (t : FinTM2) {Q : Type} (r : TM2.Stmt t.Γ t.Λ t.σ) (v : t.σ) (S : Store t) :
    TM2.stepAux (carry t (Q := Q) r) (v, none) (extend t S []) =
      embed t (TM2.stepAux r v S) := by
  induction r generalizing v S with
  | push k f r ih =>
    simp only [carry, TM2.stepAux, updateOld]
    exact ih _ _
  | peek k f r ih => exact ih _ _
  | pop k f r ih =>
    simp only [carry, TM2.stepAux, updateOld]
    exact ih _ _
  | load f r ih => exact ih _ _
  | branch f r s ih₁ ih₂ =>
    simp only [carry, TM2.stepAux]
    cases f v
    · exact ih₂ _ _
    · exact ih₁ _ _
  | goto f => rfl
  | halt => rfl

theorem carryCommutes (t : FinTM2) {Q : Type} (m : Label t Q → Cmd t Q)
    (hm : ∀ i, m (.inl i) = carry t (t.m i)) :
    Semiconj (Option.map (embed t)) (flip bind (TM2.step t.m)) (flip bind (TM2.step m)) := by
  intro c
  rcases c with _ | ⟨_ | i, v, S⟩
  · rfl
  · rfl
  · change some (embed t (TM2.stepAux (t.m i) v S)) =
      some (TM2.stepAux (m (.inl i)) (v, none) (extend t S []))
    rw [hm, carryAux]

theorem carryRuns (t : FinTM2) {Q : Type} (m : Label t Q → Cmd t Q)
    (hm : ∀ i, m (.inl i) = carry t (t.m i)) {n : ℕ} {a b : TM2.Cfg t.Γ t.Λ t.σ}
    (h : Runs (TM2.step t.m) n a b) : Runs (TM2.step m) n (embed t a) (embed t b) := by
  have e := (carryCommutes t m hm).iterate_right n (some a)
  unfold Runs at h
  rw [h] at e
  exact e.symm

end GrammarPatch

namespace GrammarPatch
open Turing Function
variable {Q : Type}

theorem rstep {A : Type} {f : A → Option A} {n : ℕ} {a b c : A}
    (h : f a = some b) (e : Runs f n b c) : Runs f (n + 1) a c := by
  unfold Runs
  rw [iterate_succ_apply]
  change (flip bind f)^[n] (f a) = some c
  rw [h]
  exact e

theorem radd {A : Type} {f : A → Option A} {n l : ℕ} {a b c : A}
    (h : Runs f n a b) (e : Runs f l b c) : Runs f (l + n) a c := by
  unfold Runs at *
  rw [iterate_add_apply, h, e]

variable (t : FinTM2)

def one (k : t.K) (v : List (t.Γ k)) : Store t :=
  update (fun j => ([] : List (t.Γ j))) k v

theorem oneSelf (k : t.K) (v : List (t.Γ k)) : one t k v k = v :=
  update_self _ _ _

theorem writeOne (k : t.K) (v w : List (t.Γ k)) :
    update (one t k v) k w = one t k w := by
  simp [one]

theorem emptyOne (k : t.K) : one t k [] = (fun _ => []) := by
  funext i
  by_cases h : i = k
  · subst i
    exact oneSelf _ _ _
  · simp [one, h]

theorem oldStk (S : Store t) (a : List (Bool × Bool)) (k : t.K) :
    extend t S a (some k) = S k := rfl

theorem newStk (S : Store t) (a : List (Bool × Bool)) :
    extend t S a none = a := rfl

abbrev Base := TM2ComputableAux Bool Bool
abbrev TagBit := Bool × Bool

variable (M : Base)

def regBit (v : Reg M.tm) := v.2.getD (false,false)

def scan (step : Q → Bool → Q) (tag big : Q → Bool) (q : Q) : Cmd M.tm Q :=
  .pop (some M.tm.k₀) (fun v o => (v.1, o.map (fun c => (M.inputAlphabet c,tag q))))
    (.branch (fun v => v.2.isSome)
      (.push none (regBit M) (.goto fun v => .inr (.inl (step q (regBit M v).1))))
      (if big q then .goto (fun _ => .inr (.inr true))
       else .push (some M.tm.k₁) (fun _ => M.outputAlphabet.symm false)
         (.push (some M.tm.k₁) (fun _ => M.outputAlphabet.symm false)
           (.goto fun _ => .inr (.inr false)))))

def restore : Cmd M.tm Q :=
  .pop none (fun v o => (v.1,o))
    (.branch (fun v => v.2.isSome)
      (.push (some M.tm.k₀) (fun v => M.inputAlphabet.symm (regBit M v).1)
        (.goto fun _ => .inr (.inr true)))
      (.goto fun _ => .inl M.tm.main))

def emitBits : Cmd M.tm Q :=
  let next : Cmd M.tm Q := .goto fun _ => .inr (.inr false)
  .pop none (fun v o => (v.1,o))
    (.branch (fun v => v.2.isSome)
      (.push (some M.tm.k₁) (fun v => M.outputAlphabet.symm (regBit M v).1)
        (.branch (fun v => (regBit M v).2)
          (.push (some M.tm.k₁) (fun _ => M.outputAlphabet.symm true)
            (.push (some M.tm.k₁) (fun _ => M.outputAlphabet.symm true) next)) next))
      .halt)

variable (base : M.tm.Λ → Cmd M.tm Q) (step : Q → Bool → Q) (tag big : Q → Bool)

def prog : Label M.tm Q → Cmd M.tm Q
  | .inl i => base i
  | .inr (.inl q) => scan M step tag big q
  | .inr (.inr true) => restore M
  | .inr (.inr false) => emitBits M

def phase (l : Q ⊕ Bool) (v : Option TagBit) (S : Store M.tm) (a : List TagBit) :
    Config M.tm Q :=
  ⟨some (.inr l), (M.tm.initialState,v), extend M.tm S a⟩

def ins (x : List Bool) := one M.tm M.tm.k₀ (x.map M.inputAlphabet.symm)
def outs (x : List Bool) := one M.tm M.tm.k₁ (x.map M.outputAlphabet.symm)

end GrammarPatch

namespace GrammarPatch
open Turing StateTransition Function
open OMA.S_g_smallest_grammar_constant

variable {Q : Type}

def oldProgram (M : Base) (i : M.tm.Λ) : Cmd M.tm Q := carry M.tm (M.tm.m i)

def augmented [Fintype Q] (M : Base) (q : Q) (step : Q → Bool → Q) (tag big : Q → Bool) :
    FinTM2 where
  K := Option M.tm.K
  kFin := by letI := M.tm.kFin; infer_instance
  k₀ := some M.tm.k₀
  k₁ := some M.tm.k₁
  Γ := tape M.tm
  Λ := Label M.tm Q
  main := .inr (.inl q)
  ΛFin := by letI := M.tm.ΛFin; infer_instance
  σ := Reg M.tm
  initialState := (M.tm.initialState, none)
  σFin := by letI := M.tm.σFin; infer_instance
  Γk₀Fin := M.tm.Γk₀Fin
  m := prog M (oldProgram M) step tag big

theorem originalStart (t : FinTM2) (a : List (t.Γ t.k₀)) :
    initList t a = (⟨some t.main, t.initialState, one t t.k₀ a⟩ : TM2.Cfg t.Γ t.Λ t.σ) := by
  unfold initList
  congr 1
  funext k
  by_cases hk : k = t.k₀
  · subst k
    simp [one]
  · simp [one, hk]

theorem originalStop (t : FinTM2) (a : List (t.Γ t.k₁)) :
    haltList t a = (⟨none, t.initialState, one t t.k₁ a⟩ : TM2.Cfg t.Γ t.Λ t.σ) := by
  unfold haltList
  congr 1
  funext k
  by_cases hk : k = t.k₁
  · subst k
    simp [one]
  · simp [one, hk]

theorem singleExtended (t : FinTM2) (k : t.K) (a : List (t.Γ k)) :
    update (fun j => ([] : List (tape t j))) (some k) a = extend t (one t k a) [] := by
  have h : (fun j => ([] : List (tape t j))) = extend t (fun _ => []) [] := by
    funext j
    cases j <;> rfl
  rw [h, updateOld]
  rfl

theorem augmentedStart [Fintype Q] (M : Base) (q : Q) (step : Q → Bool → Q)
    (tag big : Q → Bool) (x : List Bool) :
    initList (augmented M q step tag big) (x.map M.inputAlphabet.symm) =
      phase M (.inl q) none (ins M x) [] := by
  rw [originalStart]
  exact congrArg (TM2.Cfg.mk (some (.inr (.inl q)) : Option (Label M.tm Q)) (M.tm.initialState, none))
    (singleExtended M.tm M.tm.k₀ (x.map M.inputAlphabet.symm))

theorem augmentedStop [Fintype Q] (M : Base) (q : Q) (step : Q → Bool → Q)
    (tag big : Q → Bool) (x : List Bool) :
    haltList (augmented M q step tag big) (x.map M.outputAlphabet.symm) =
      embed M.tm (Q := Q) (haltList M.tm (x.map M.outputAlphabet.symm)) := by
  rw [originalStop, originalStop]
  exact congrArg (TM2.Cfg.mk none (M.tm.initialState, none))
    (singleExtended M.tm M.tm.k₁ (x.map M.outputAlphabet.symm))

def inTime [Fintype Q] (M : Base) (q : Q) (step : Q → Bool → Q) (tag big : Q → Bool)
    (x y : List Bool) {n b : ℕ}
    (h : Runs (TM2.step (prog M (oldProgram M) step tag big)) n
      (phase M (.inl q) none (ins M x) [])
      (embed M.tm (haltList M.tm (y.map M.outputAlphabet.symm))))
    (hle : n ≤ b) :
    TM2OutputsInTime (augmented M q step tag big) (x.map M.inputAlphabet.symm)
      (some (y.map M.outputAlphabet.symm)) b := by
  unfold TM2OutputsInTime
  rw [augmentedStart, Option.map_some, augmentedStop]
  exact ⟨⟨n, h⟩, hle⟩

end GrammarPatch

namespace GrammarPatch
open Turing Function

variable {Q : Type} (M : Base) (base : M.tm.Λ → Cmd M.tm Q)
  (step : Q → Bool → Q) (tag big : Q → Bool)

def mark : Q → List Bool → List TagBit
  | _, [] => []
  | q, b :: x => (b,tag q) :: mark (step q b) x

def bits (p : TagBit) := if p.2 then [true,true,p.1] else [p.1]

theorem markSpec (q : Q) (x : List Bool) :
    (mark step tag q x).length = x.length ∧ (mark step tag q x).map Prod.fst = x ∧
    (mark step tag q x).flatMap bits = render step tag q x := by
  induction x generalizing q with
  | nil => simp [mark, render]
  | cons b x ih =>
    obtain ⟨hl, hm, hf⟩ := ih (step q b)
    simp [mark, render, hl, hm, hf, bits]

theorem scanOne (q : Q) (b : Bool) (x : List Bool) (v : Option TagBit) (a : List TagBit) :
    (TM2.step (prog M base step tag big)) (phase M (.inl q) v (ins M (b :: x)) a) =
      some (phase M (.inl (step q b)) (some (b, tag q)) (ins M x) ((b, tag q) :: a)) := by
  simp [phase, prog, scan, TM2.stepAux, regBit, ins, oldStk, newStk, oneSelf,
    updateOld, writeOne, updateNew]

theorem restoreOne (p : TagBit) (x : List Bool) (v : Option TagBit) (a : List TagBit) :
    (TM2.step (prog M base step tag big)) (phase M (.inr true) v (ins M x) (p :: a)) =
      some (phase M (.inr true) (some p) (ins M (p.1 :: x)) a) := by
  simp [phase, prog, restore, regBit, ins, oldStk, newStk, oneSelf,
    updateOld, writeOne, updateNew]

theorem emitOne (p : TagBit) (x : List Bool) (v : Option TagBit) (a : List TagBit) :
    (TM2.step (prog M base step tag big)) (phase M (.inr false) v (outs M x) (p :: a)) =
      some (phase M (.inr false) (some p) (outs M (bits p ++ x)) a) := by
  rcases p with ⟨b, f⟩
  cases f <;> simp [phase, prog, emitBits, regBit, bits, outs, oldStk, newStk, oneSelf,
    updateOld, writeOne, updateNew]

def choice (d : Bool) (a : List TagBit) : Config M.tm Q :=
  if d then phase M (.inr true) none (ins M []) a
  else phase M (.inr false) none (outs M [false,false]) a

theorem scanEmpty (q : Q) (v : Option TagBit) (a : List TagBit) :
    (TM2.step (prog M base step tag big)) (phase M (.inl q) v (ins M []) a) = some (choice M (big q) a) := by
  have h : one M.tm M.tm.k₀ [] = one M.tm M.tm.k₁ [] := by simp [emptyOne]
  cases hc : big q
  · simp only [phase, TM2.step, prog, scan, ins, List.map_nil, List.tail_nil, TM2.stepAux,
      oldStk, oneSelf, updateOld, writeOne, hc, Bool.false_eq_true, ↓reduceIte]
    rw [h]
    simp [oneSelf, writeOne, choice, phase, outs]
  · simp [phase, prog, scan, ins, oldStk, oneSelf, updateOld, writeOne, hc, choice]

theorem scanAll (q : Q) (x : List Bool) (v : Option TagBit) (a : List TagBit) :
    Runs (TM2.step (prog M base step tag big)) (x.length + 1) (phase M (.inl q) v (ins M x) a)
      (choice M (big (x.foldl step q)) ((mark step tag q x).reverse ++ a)) := by
  induction x generalizing q v a with
  | nil => exact rstep (scanEmpty M base step tag big q v a) (n := 0) rfl
  | cons b x ih =>
    simp only [List.length_cons, List.foldl_cons, mark, List.reverse_cons,
      List.append_assoc, List.singleton_append]
    exact rstep (scanOne M base step tag big q b x v a) (ih _ _ _)

theorem restoreAll (a : List TagBit) (x : List Bool) (v : Option TagBit) :
    Runs (TM2.step (prog M base step tag big)) (a.length + 1) (phase M (.inr true) v (ins M x) a)
      (embed M.tm (initList M.tm ((a.reverse.map Prod.fst ++ x).map M.inputAlphabet.symm))) := by
  induction a generalizing x v with
  | nil =>
    refine rstep (n := 0) (b := embed M.tm (initList M.tm (x.map M.inputAlphabet.symm))) ?_ rfl
    simp [phase, prog, restore, newStk, updateNew, embed, originalStart, ins]
  | cons p a ih =>
    simp only [List.length_cons, List.reverse_cons, List.map_append, List.map_singleton,
      List.append_assoc, List.singleton_append]
    exact rstep (restoreOne M base step tag big p x v a)
      (by simpa only [List.map_append] using ih (p.1 :: x) (some p))

theorem emitAll (a : List TagBit) (x : List Bool) (v : Option TagBit) :
    Runs (TM2.step (prog M base step tag big)) (a.length + 1) (phase M (.inr false) v (outs M x) a)
      (embed M.tm (haltList M.tm ((a.reverse.flatMap bits ++ x).map M.outputAlphabet.symm))) := by
  induction a generalizing x v with
  | nil =>
    refine rstep (n := 0) (b := embed M.tm (haltList M.tm (x.map M.outputAlphabet.symm))) ?_ rfl
    simp [phase, prog, emitBits, newStk, updateNew, embed, originalStop, outs]
  | cons p a ih =>
    simp only [List.length_cons, List.reverse_cons, List.flatMap_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, List.append_assoc]
    exact rstep (emitOne M base step tag big p x v a) (ih _ _)

theorem front (q : Q) (x : List Bool) :
    Runs (TM2.step (prog M base step tag big)) ((x.length + 1) + (x.length + 1)) (phase M (.inl q) none (ins M x) [])
      (if big (x.foldl step q) then embed M.tm (initList M.tm (x.map M.inputAlphabet.symm))
       else embed M.tm (haltList M.tm
          ((render step tag q x ++ [false,false]).map M.outputAlphabet.symm))) := by
  have hs := scanAll M base step tag big q x none []
  rw [List.append_nil] at hs
  obtain ⟨hl, hm, hf⟩ := markSpec step tag q x
  refine radd hs ?_
  unfold choice
  split
  · simpa only [List.length_reverse, hl, List.reverse_reverse, hm, List.append_nil]
      using restoreAll M base step tag big (mark step tag q x).reverse [] none
  · simpa only [List.length_reverse, hl, List.reverse_reverse, hf]
      using emitAll M base step tag big (mark step tag q x).reverse [false,false] none

end GrammarPatch

namespace GrammarPatch
open Turing StateTransition Function
open OMA.S_g_smallest_grammar_constant

theorem patch
    {Q : Type} [Fintype Q] (q : Q) (step : Q → Bool → Q) (tag big : Q → Bool)
    (g : List Bool → List Bool) (hg : PolyTimeFun g) :
    PolyTimeFun (fun x => if big (x.foldl step q) then g x
      else render step tag q x ++ [false, false]) := by
  obtain ⟨P, hP⟩ := hg
  let M := P.toTM2ComputableAux
  refine ⟨⟨⟨augmented M q step tag big, M.inputAlphabet, M.outputAlphabet⟩,
    P.time + ((Polynomial.X + 1) + (Polynomial.X + 1)), ?_⟩, ?_⟩
  · intro x
    have e := front M (oldProgram M) step tag big q x
    simp only [id_eq, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
    by_cases h : big (x.foldl step q) = true
    · rw [if_pos h] at e ⊢
      have alg := P.outputsFun x
      have cont := carryRuns M.tm (prog M (oldProgram M) step tag big)
        (fun _ => rfl) alg.evals_in_steps
      exact inTime M q step tag big x (g x) (radd e cont)
        (Nat.add_le_add_right alg.steps_le_m _)
    · rw [if_neg h] at e ⊢
      exact inTime M q step tag big x (render step tag q x ++ [false, false]) e
        (Nat.le_add_left _ _)
  · intro k
    change Option M.tm.K at k
    cases k with
    | none => exact inferInstanceAs (Finite (Bool × Bool))
    | some k => exact hP k

end GrammarPatch

namespace GrammarPatch
open OMA.S_g_smallest_grammar_constant

/-- The counter saturates at M + 1. The flags mark a second bit and a pending tag. -/
abbrev Scan (M : ℕ) := Fin (M + 2) × Bool × Bool

def cap (M k : ℕ) : Fin (M + 2) := ⟨min k (M + 1), by omega⟩

def advance {M : ℕ} (s : Scan M) (b : Bool) : Scan M :=
  if s.2.1 then (s.1, false, s.2.2)
  else (if b then s.1 else cap M (s.1.val + 1), true, !b)

def emit {M : ℕ} (s : Scan M) : Bool := !s.2.1 && s.2.2

def startNumber (M k : ℕ) : Scan M := (cap M k, false, true)

theorem cap_step (M k : ℕ) : cap M ((cap M k).val + 1) = cap M (k + 1) := by
  apply Fin.ext
  simp only [cap]
  omega

theorem countNumber (M k : ℕ) (bits : List Bool) (t : Bool) :
    (bits.flatMap digit ++ [false, true]).foldl advance (cap M k, false, t) =
      startNumber M (k + 1) := by
  induction bits generalizing t with
  | nil => simp [advance, cap_step, startNumber]
  | cons b bits ih =>
    change (true :: b :: (bits.flatMap digit ++ [false, true])).foldl advance
      (cap M k, false, t) = _
    exact ih false

theorem countWord (M k : ℕ) (w : List ℕ) :
    (encodeWord w).foldl advance (startNumber M k) = startNumber M (k + w.length) := by
  induction w generalizing k with
  | nil => rfl
  | cons a w ih =>
    change (encodeNat a ++ encodeWord w).foldl advance (cap M k, false, true) = _
    rw [List.foldl_append, encodeNat, countNumber, ih, List.length_cons]
    congr 1
    omega

theorem renderNumber (M k : ℕ) (bits x : List Bool) (t : Bool) :
    render advance emit (cap M k, false, t) (bits.flatMap digit ++ [false, true] ++ x) =
      (if t then [true, true] else []) ++ (bits.flatMap digit ++ [false, true]) ++
        render advance emit (startNumber M (k + 1)) x := by
  induction bits generalizing t with
  | nil => cases t <;> simp [render, advance, emit, cap_step, startNumber]
  | cons b bits ih =>
    have h := ih false
    cases t <;> simp [digit, render, advance, emit] at h ⊢ <;> exact h

theorem renderWord (M k : ℕ) (w : List ℕ) :
    render advance emit (startNumber M k) (encodeWord w) =
      (w.map Sym.t).flatMap encodeSym := by
  induction w generalizing k with
  | nil => simp [encodeWord, render]
  | cons a w ih =>
    change render advance emit (cap M k, false, true) (encodeNat a ++ encodeWord w) = _
    rw [encodeNat, renderNumber, ih]
    simp [encodeSym, encodeNat]

theorem literalRule (w : List ℕ) :
    let D : Grammar := [w.map Sym.t]
    D.Valid ∧ D.word = w ∧ D.size ≤ w.length := by
  dsimp only
  refine ⟨⟨by simp, ?_⟩, ?_, ?_⟩
  · intro i j hj
    simp at hj
  · simp [Grammar.word, Grammar.expansions]
    induction w <;> simp_all
  · simp [Grammar.size]

theorem cutoff :
  ∀ (M : ℕ) (g : List Bool → List Bool), PolyTimeFun g →
    ∃ f : List Bool → List Bool, PolyTimeFun f ∧
      (∀ w : List ℕ, M < w.length → f (encodeWord w) = g (encodeWord w)) ∧
      ∀ w : List ℕ, w.length ≤ M →
        ∃ D : Grammar, f (encodeWord w) = encodeGrammar D ∧ D.Valid ∧
          D.word = w ∧ D.size ≤ w.length := by
  intro M g hg
  refine ⟨_, patch (startNumber M 0) advance emit (fun s => decide (M < s.1.val)) g hg, ?_, ?_⟩
  · intro w hw
    simp only [countWord]
    simp [startNumber, cap, hw]
  · intro w hw
    refine ⟨[w.map Sym.t], ?_, literalRule w⟩
    simp only [countWord, renderWord]
    simp [encodeGrammar, startNumber, cap, Nat.not_lt.mpr hw]

end GrammarPatch

theorem OMA.solution : OMA.R_g_smallest_grammar_constant_R1.H2 := GrammarPatch.cutoff
