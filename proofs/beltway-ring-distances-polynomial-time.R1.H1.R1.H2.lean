-- Credit: @longvvy
import OMAReductions.R_beltway_ring_distances_polynomial_time_R1_H1_R1

/-!
A single five-stack postprocessor scans the double-bit frames, sorts the
distance words by binary value, and subtracts each distance from the
shifted header. Prepending the differences reverses their order. This
retains every occurrence, including equal distances.

The machine composition proof and the insertion phase are adapted from
the proofs of beltway-ring-distances-polynomial-time.R1.H2 and R1.H3
by @longvvy. We include them here so the proof depends only on the
parent reduction and Mathlib.
-/

namespace BeltReflect

/-! ## Connecting two polynomial-time stack machines -/

namespace Chain

open Turing Turing.TM2 Function Polynomial

noncomputable section

-- Only successful runs matter. A run of positive length must start with a successful step.
private def Runs {X : Type} (f : X → Option X) (n : ℕ) (x y : X) : Prop :=
  (flip bind f : Option X → Option X)^[n] (some x) = some y

private theorem firstStep {X : Type} {f : X → Option X} {n : ℕ} {x y : X}
    (h : Runs f (n + 1) x y) : ∃ z, f x = some z ∧ Runs f n z y := by
  unfold Runs at h
  rw [iterate_succ_apply] at h
  change (flip bind f : Option X → Option X)^[n] (f x) = some y at h
  cases e : f x with
  | none =>
    rw [e, iterate_fixed (f := (flip bind f : Option X → Option X))
      (x := none) rfl] at h
    contradiction
  | some z => exact ⟨z, rfl, by rw [e] at h; exact h⟩

private theorem mapRuns {X Y : Type} {f : X → Option X} {g : Y → Option Y} (u : X → Y)
    (hs : ∀ x y, f x = some y → g (u x) = some (u y))
    {n : ℕ} {x y : X} (h : Runs f n x y) : Runs g n (u x) (u y) := by
  induction n generalizing x with
  | zero =>
    have e : x = y := Option.some.inj h
    rw [e]
    rfl
  | succ n ih =>
    obtain ⟨z, hz, hr⟩ := firstStep h
    unfold Runs
    rw [iterate_succ_apply]
    change (flip bind g : Option Y → Option Y)^[n] (g (u x)) = some (u y)
    rw [hs x z hz]
    exact ih hr

-- A single step can contain many pushes, but only a bounded number for a fixed program.
private def pushes {I L V : Type} {D : I → Type} : Stmt D L V → ℕ
  | .push _ _ q => pushes q + 1
  | .peek _ _ q | .pop _ _ q | .load _ q => pushes q
  | .branch _ q r => max (pushes q) (pushes r)
  | .goto _ | .halt => 0

private theorem boundAux {I L V : Type} {D : I → Type} [DecidableEq I]
    (q : Stmt D L V) (v : V) (S : ∀ i, List (D i)) (k : I) :
    ((stepAux q v S).stk k).length ≤ (S k).length + pushes q := by
  induction q generalizing v S with
  | push i f q ih =>
    rw [stepAux, pushes]
    apply (ih _ _).trans
    by_cases h : k = i
    · subst k
      rw [update_self, List.length_cons]
      omega
    · rw [update_of_ne h]
      omega
  | peek _ _ _ ih | load _ _ ih => exact ih _ _
  | pop i f q ih =>
    rw [stepAux, pushes]
    apply (ih _ _).trans
    by_cases h : k = i
    · subst k
      rw [update_self, List.length_tail]
      omega
    · rw [update_of_ne h]
  | branch f q r ih jh =>
    rw [stepAux, pushes]
    cases f v
    · exact (jh v S).trans (Nat.add_le_add_left (le_max_right _ _) _)
    · exact (ih v S).trans (Nat.add_le_add_left (le_max_left _ _) _)
  | goto _ | halt => exact le_rfl

private def rate (A : FinTM2) : ℕ :=
  letI := A.ΛFin
  Finset.univ.sup (fun l => pushes (A.m l))

private abbrev Config (A : FinTM2) := Cfg A.Γ A.Λ A.σ

private theorem boundRun (A : FinTM2) (k : A.K) {n : ℕ} {x y : Config A}
    (h : Runs (step A.m) n x y) :
    (y.stk k).length ≤ (x.stk k).length + rate A * n := by
  induction n generalizing x with
  | zero =>
    have e : x = y := Option.some.inj h
    simp [e]
  | succ n ih =>
    obtain ⟨z, hz, hr⟩ := firstStep h
    apply (ih hr).trans
    have hs : (z.stk k).length ≤ (x.stk k).length + rate A := by
      obtain ⟨_ | l, v, S⟩ := x
      · contradiction
      have e : stepAux (A.m l) v S = z := Option.some.inj hz
      rw [← e]
      let _ := A.ΛFin
      exact (boundAux _ _ _ k).trans (Nat.add_le_add_left
        (Finset.le_sup (f := fun j => pushes (A.m j)) (Finset.mem_univ l)) _)
    rw [Nat.mul_succ]
    omega

private theorem evalMono (p : Polynomial ℕ) {x y : ℕ} (h : x ≤ y) :
    p.eval x ≤ p.eval y := by
  rw [eval_eq_sum, eval_eq_sum]
  exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h i)

-- Put a machine's stacks into a larger family, translating each alphabet separately.
private structure Layout (A : FinTM2) {I : Type} (D : I → Type) where
  key : A.K → I
  inj : Injective key
  code : ∀ k, A.Γ k ≃ D (key k)

private def single {I : Type} {D : I → Type} [DecidableEq I] (k : I) (s : List (D k)) :
    ∀ i, List (D i) := update (fun _ => []) k s

private theorem initEq (A : FinTM2) (s : List (A.Γ A.k₀)) :
    initList A s = (⟨some A.main, A.initialState, single A.k₀ s⟩ : Config A) := by
  unfold initList
  congr 1
  funext k
  by_cases e : k = A.k₀
  · subst k
    simp [single]
  · simp [single, e]

private theorem haltEq (A : FinTM2) (s : List (A.Γ A.k₁)) :
    haltList A s = (⟨none, A.initialState, single A.k₁ s⟩ : Config A) := by
  unfold haltList
  congr 1
  funext k
  by_cases e : k = A.k₁
  · subst k
    simp [single]
  · simp [single, e]

namespace Layout

variable {A : FinTM2} {I : Type} {D : I → Type} (E : Layout A D)

private def liftMem (S : ∀ k, List (A.Γ k)) (i : I) : List (D i) := by
  classical
  exact if h : ∃ k, E.key k = i then
    h.choose_spec ▸ (S h.choose).map (E.code h.choose)
  else []

private theorem read (S : ∀ k, List (A.Γ k)) (k : A.K) :
    E.liftMem S (E.key k) = (S k).map (E.code k) := by
  have h : ∃ j, E.key j = E.key k := ⟨k, rfl⟩
  rw [liftMem, dif_pos h]
  have aux (j : A.K) (p : E.key j = E.key k) :
      (p ▸ (S j).map (E.code j) : List (D (E.key k))) = (S k).map (E.code k) := by
    obtain rfl := E.inj p
    rfl
  exact aux _ h.choose_spec

private theorem empty :
    E.liftMem (fun _ => []) = fun _ => [] := by
  funext i
  by_cases h : ∃ k, E.key k = i
  · obtain ⟨k, rfl⟩ := h
    rw [E.read]
    rfl
  · exact dif_neg h

variable [DecidableEq I]

private theorem write (S : ∀ k, List (A.Γ k)) (k : A.K) (s : List (A.Γ k)) :
    E.liftMem (update S k s) = update (E.liftMem S) (E.key k) (s.map (E.code k)) := by
  funext i
  by_cases h : ∃ j, E.key j = i
  · obtain ⟨j, rfl⟩ := h
    rw [E.read]
    by_cases e : j = k
    · subst j
      rw [update_self, update_self]
    · rw [update_of_ne e, update_of_ne (E.inj.ne e), E.read]
  · rw [update_of_ne (show i ≠ E.key k from fun e => h ⟨k, e.symm⟩)]
    simp only [liftMem, dif_neg h]

private theorem one (k : A.K) (s : List (A.Γ k)) :
    E.liftMem (single k s) = single (E.key k) (s.map (E.code k)) := by
  unfold single
  rw [E.write, E.empty]

end Layout

-- Each phase has its own labels and a retract of the combined finite state.
-- The first phase replaces halt by a jump to the second entry point.
private structure Phase (A : FinTM2) {I : Type} (D : I → Type) (L V : Type) where
  mem : Layout A D
  tag : A.Λ → L
  stop : Option L
  put : A.σ → V
  get : V → A.σ
  retract : LeftInverse get put

namespace Phase

variable {A : FinTM2} {I L V : Type} {D : I → Type} (P : Phase A D L V)

private def compile : Stmt A.Γ A.Λ A.σ → Stmt D L V
  | .push k f q => .push (P.mem.key k) (fun v => P.mem.code k (f (P.get v))) (compile q)
  | .peek k f q =>
    .peek (P.mem.key k) (fun v a => P.put (f (P.get v) (a.map (P.mem.code k).symm))) (compile q)
  | .pop k f q =>
    .pop (P.mem.key k) (fun v a => P.put (f (P.get v) (a.map (P.mem.code k).symm))) (compile q)
  | .load f q => .load (fun v => P.put (f (P.get v))) (compile q)
  | .branch f q r => .branch (fun v => f (P.get v)) (compile q) (compile r)
  | .goto f => .goto (fun v => P.tag (f (P.get v)))
  | .halt => match P.stop with
    | none => .halt
    | some l => .goto (fun _ => l)

private def liftCfg (c : Config A) : Cfg D L V where
  l := c.l.elim P.stop (fun l => some (P.tag l))
  var := P.put c.var
  stk := P.mem.liftMem c.stk

private theorem head {X Y : Type} (e : X ≃ Y) (s : List X) :
    (s.map e).head?.map e.symm = s.head? := by
  cases s <;> simp

variable [DecidableEq I]

private theorem aux (q : Stmt A.Γ A.Λ A.σ) (v : A.σ) (S : ∀ k, List (A.Γ k)) :
    stepAux (P.compile q) (P.put v) (P.mem.liftMem S) = P.liftCfg (stepAux q v S) := by
  induction q generalizing v S with
  | push k f q ih =>
    rw [compile, stepAux, stepAux, P.retract v, P.mem.read, ← ih, P.mem.write, List.map_cons]
  | peek k f q ih =>
    rw [compile, stepAux, stepAux, P.retract v, P.mem.read, head, ih]
  | pop k f q ih =>
    rw [compile, stepAux, stepAux, P.retract v, P.mem.read, head, ← ih, P.mem.write,
      List.map_tail]
  | load f q ih => rw [compile, stepAux, stepAux, P.retract v, ih]
  | branch f q r ih jh =>
    rw [compile, stepAux, stepAux, P.retract v]
    cases f v
    · exact jh _ _
    · exact ih _ _
  | goto f =>
    rw [compile, stepAux, P.retract v]
    rfl
  | halt =>
    rw [compile, stepAux, liftCfg]
    cases P.stop <;> rfl

private theorem simulate (M : L → Stmt D L V)
    (hM : ∀ l, M (P.tag l) = P.compile (A.m l)) {n : ℕ} {x y : Config A}
    (h : Runs (step A.m) n x y) :
    Runs (step M) n (P.liftCfg x) (P.liftCfg y) := by
  apply mapRuns P.liftCfg _ h
  rintro ⟨_ | l, v, S⟩ z hz
  · contradiction
  have e : stepAux (A.m l) v S = z := Option.some.inj hz
  change some (stepAux (M (P.tag l)) (P.put v) (P.mem.liftMem S)) = _
  rw [hM, P.aux, e]

end Phase

-- The first output stack doubles as the second input stack. Packaging the stack
-- index with its alphabet equivalence also covers machines whose input is their output.
private abbrev Letters (A B : FinTM2) : A.K ⊕ B.K → Type := Sum.elim A.Γ B.Γ

private def leftPhase (A B : FinTM2) :
    Phase A (Letters A B) (A.Λ ⊕ B.Λ) (A.σ × B.σ) where
  mem := ⟨Sum.inl, Sum.inl_injective, fun _ => Equiv.refl _⟩
  tag := Sum.inl
  stop := some (.inr B.main)
  put v := (v, B.initialState)
  get := Prod.fst
  retract _ := rfl

section
variable (A B : FinTM2) (e : A.Γ A.k₁ ≃ B.Γ B.k₀)

private def slot (k : B.K) : Σ i, B.Γ k ≃ Letters A B i :=
  if h : k = B.k₀ then ⟨.inl A.k₁, h.symm ▸ e.symm⟩
  else ⟨.inr k, Equiv.refl _⟩

private theorem slotInj : Injective (fun k => (slot A B e k).1) := by
  intro i j h
  by_cases hi : i = B.k₀ <;> by_cases hj : j = B.k₀
  · exact hi.trans hj.symm
  · simp [slot, hi, hj] at h
  · simp [slot, hi, hj] at h
  · simpa [slot, hi, hj] using h

private def rightPhase : Phase B (Letters A B) (A.Λ ⊕ B.Λ) (A.σ × B.σ) where
  mem := ⟨fun k => (slot A B e k).1, slotInj A B e, fun k => (slot A B e k).2⟩
  tag := Sum.inr
  stop := none
  put v := (A.initialState, v)
  get := Prod.snd
  retract _ := rfl

private def program : A.Λ ⊕ B.Λ → Stmt (Letters A B) (A.Λ ⊕ B.Λ) (A.σ × B.σ)
  | .inl l => (leftPhase A B).compile (A.m l)
  | .inr l => (rightPhase A B e).compile (B.m l)

private def combined : FinTM2 :=
  letI := A.kFin
  letI := B.kFin
  letI := A.ΛFin
  letI := B.ΛFin
  letI := A.σFin
  letI := B.σFin
  { K := A.K ⊕ B.K
    k₀ := .inl A.k₀
    k₁ := (rightPhase A B e).mem.key B.k₁
    Γ := Letters A B
    Λ := A.Λ ⊕ B.Λ
    main := .inl A.main
    σ := A.σ × B.σ
    initialState := (A.initialState, B.initialState)
    Γk₀Fin := A.Γk₀Fin
    m := program A B e }

private theorem startEq (s : List (A.Γ A.k₀)) :
    (leftPhase A B).liftCfg (initList A s) = initList (combined A B e) s := by
  erw [initEq, initEq]
  simp only [Phase.liftCfg, Layout.one]
  exact congrArg (fun t : List (A.Γ A.k₀) =>
    (⟨some (.inl A.main), (A.initialState, B.initialState),
      single (D := Letters A B) (.inl A.k₀) t⟩ :
      Cfg (Letters A B) (A.Λ ⊕ B.Λ) (A.σ × B.σ))) (List.map_id s)

private theorem bridgeEq (s : List (A.Γ A.k₁)) :
    (leftPhase A B).liftCfg (haltList A s) =
      (rightPhase A B e).liftCfg (initList B (s.map e)) := by
  rw [haltEq, initEq]
  simp only [Phase.liftCfg, Layout.one]
  change (⟨some (.inr B.main), (A.initialState, B.initialState),
    single (D := Letters A B) (.inl A.k₁) (s.map id)⟩ :
    Cfg (Letters A B) (A.Λ ⊕ B.Λ) (A.σ × B.σ)) =
    ⟨some (.inr B.main), (A.initialState, B.initialState),
      single (D := Letters A B) (slot A B e B.k₀).1 ((s.map e).map (slot A B e B.k₀).2)⟩
  rw [slot, dif_pos rfl]
  simp [Function.comp_def]
  exact congrArg (fun t : List (A.Γ A.k₁) => single (D := Letters A B) (.inl A.k₁) t)
    (show s = s.map (fun x => e.symm (e x)) by simp)

private theorem finishEq (s : List (B.Γ B.k₁)) :
    (rightPhase A B e).liftCfg (haltList B s) =
      haltList (combined A B e) (s.map ((rightPhase A B e).mem.code B.k₁)) := by
  rw [haltEq, haltEq]
  simp only [Phase.liftCfg, Layout.one]
  rfl

private theorem chain {m n : ℕ} {s : List (A.Γ A.k₀)} {t : List (A.Γ A.k₁)}
    {u : List (B.Γ B.k₁)}
    (h : Runs (step A.m) m (initList A s) (haltList A t))
    (j : Runs (step B.m) n (initList B (t.map e)) (haltList B u)) :
    Runs (step (program A B e)) (n + m) (initList (combined A B e) s)
      (haltList (combined A B e) (u.map ((rightPhase A B e).mem.code B.k₁))) := by
  have h₁ := (leftPhase A B).simulate (program A B e) (fun _ => rfl) h
  have h₂ := (rightPhase A B e).simulate (program A B e) (fun _ => rfl) j
  rw [startEq A B e, bridgeEq A B e] at h₁
  rw [finishEq A B e] at h₂
  unfold Runs at *
  rw [iterate_add_apply, h₁, h₂]

end

private theorem lengthBound (A : FinTM2) {s : List (A.Γ A.k₀)} {t : List (A.Γ A.k₁)}
    {n : ℕ} (h : Runs (step A.m) n (initList A s) (haltList A t)) :
    t.length ≤ s.length + rate A * n := by
  have b := boundRun A A.k₁ h
  rw [haltEq, initEq] at b
  change (single A.k₁ t A.k₁).length ≤ (single A.k₀ s A.k₁).length + rate A * n at b
  unfold single at b
  rw [update_self] at b
  refine b.trans (Nat.add_le_add_right ?_ _)
  generalize A.k₁ = k
  by_cases he : k = A.k₀
  · subst k
    rw [update_self]
  · rw [update_of_ne he]
    exact Nat.zero_le _

private theorem outputRun {A : FinTM2} {s : List (A.Γ A.k₀)} {t : List (A.Γ A.k₁)}
    {m : ℕ} (h : TM2OutputsInTime A s (some t) m) :
    Runs (step A.m) h.steps (initList A s) (haltList A t) :=
  h.evals_in_steps

private theorem exchange {X Y Z : Type} (a : X ≃ Z) (b : Y ≃ Z) (s : List Z) :
    (s.map a.invFun).map (a.trans b.symm) = s.map b.invFun := by
  rw [List.map_map]
  apply List.map_congr_left
  intro x _
  exact congrArg b.invFun (a.apply_symm_apply x)

-- The second time bound is evaluated at an upper bound for the length of the
-- intermediate word. All coefficients are natural numbers.
private theorem compose {α β γ X₁ X₂ X₃ : Type} {ea : α → List X₁} {eb : β → List X₂}
    {ec : γ → List X₃} {f : α → β} {g : β → γ}
    (hf : TM2ComputableInPolyTime ea eb f) (hg : TM2ComputableInPolyTime eb ec g) :
    Nonempty (TM2ComputableInPolyTime ea ec (g ∘ f)) := by
  let e := hf.outputAlphabet.trans hg.inputAlphabet.symm
  let out := (rightPhase hf.tm hg.tm e).mem.code hg.tm.k₁
  refine ⟨{
    tm := combined hf.tm hg.tm e
    inputAlphabet := hf.inputAlphabet
    outputAlphabet := out.symm.trans hg.outputAlphabet
    time := hg.time.comp (X + C (rate hf.tm) * hf.time) + hf.time
    outputsFun := ?_ }⟩
  intro a
  let t₁ := hf.outputsFun a
  let t₂ := hg.outputsFun (f a)
  refine ⟨⟨t₂.steps + t₁.steps, ?_⟩, ?_⟩
  · have h := outputRun t₁
    have j := outputRun t₂
    conv at j =>
      arg 3
      rw [← exchange hf.outputAlphabet hg.inputAlphabet]
    have r := chain hf.tm hg.tm e h j
    erw [List.map_map] at r
    exact r
  · rw [eval_add, eval_comp, eval_add, eval_X, eval_mul, eval_C]
    refine Nat.add_le_add (t₂.steps_le_m.trans (evalMono hg.time ?_)) t₁.steps_le_m
    have h := lengthBound hf.tm (outputRun t₁)
    rw [List.length_map, List.length_map] at h
    exact h.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ t₁.steps_le_m) _)

end

end Chain

/-! ## The postprocessor and its sorting phase -/

open Turing StateTransition
open OMA.S_beltway_ring_distances_polynomial_time

abbrev W := List Bool

/- Each instruction tree is one TM2 statement. The only register is the
result of a pop. Jumping clears this register, also on the last step. -/
inductive Port where
  | i | u | a | b | t
  deriving DecidableEq

instance : Fintype Port :=
  ⟨{.i, .u, .a, .b, .t}, by intro k; cases k <;> simp⟩

structure Mem where
  i : W
  u : W
  a : W
  b : W
  t : W

def Mem.get (m : Mem) : Port → W
  | .i => m.i
  | .u => m.u
  | .a => m.a
  | .b => m.b
  | .t => m.t

def Mem.set (m : Mem) (p : Port) (s : W) : Mem :=
  match p with
  | .i => { m with i := s }
  | .u => { m with u := s }
  | .a => { m with a := s }
  | .b => { m with b := s }
  | .t => { m with t := s }

theorem Mem.get_set (m : Mem) (p : Port) (s : W) :
    (m.set p s).get = Function.update m.get p s := by
  funext k
  cases p <;> cases k <;> rfl

inductive PC where
  | scan (boundary : Bool) | start | read | ins | cmp (le : Bool)
  | test (le : Bool) | retry | restore (finish : Bool) | drain (last : Bool)
  | emit (last : Bool) | unwind | clear
  | double | header | flipHeader | visit | sub (borrow : Bool) | pad (borrow : Bool)
  | back (seen : Bool) | erase | copyOut | done
  deriving DecidableEq, Fintype

def label : PC → Option PC
  | .done => none
  | p => some p

inductive Op where
  | go (q : PC)
  | put (k : Port) (v : Bool) (c : Op)
  | take (k : Port) (c : Option Bool → Op)
  | look (k : Port) (c : Option Bool → Op)

abbrev St := TM2.Stmt (fun _ : Port => Bool) PC (Option Bool)
abbrev Cfg := TM2.Cfg (fun _ : Port => Bool) PC (Option Bool)

def pack (p : PC) (m : Mem) : Cfg := ⟨label p, none, m.get⟩

def Op.act : Op → Mem → PC × Mem
  | .go q, m => (q, m)
  | .put k v c, m => c.act (m.set k (v :: m.get k))
  | .take k c, m => (c (m.get k).head?).act (m.set k (m.get k).tail)
  | .look k c, m => (c (m.get k).head?).act m

def selectSt (e f t : St) : St :=
  .branch Option.isSome (.branch (fun v => v.getD false) t f) e

def Op.compile : Op → St
  | .go q => .load (fun _ => none) (match label q with
      | none => .halt
      | some p => .goto (fun _ => p))
  | .put k v c => .push k (fun _ => v) c.compile
  | .take k c => .pop k (fun _ x => x)
      (selectSt (c none).compile (c (some false)).compile (c (some true)).compile)
  | .look k c => .peek k (fun _ x => x)
      (selectSt (c none).compile (c (some false)).compile (c (some true)).compile)

theorem compile_spec (c : Op) (m : Mem) (v : Option Bool) :
    TM2.stepAux c.compile v m.get = pack (c.act m).1 (c.act m).2 := by
  induction c generalizing m v with
  | go q => cases q <;> rfl
  | put k b c ih =>
    simp only [Op.compile, Op.act, TM2.stepAux, ← Mem.get_set]
    exact ih _ _
  | take k c ih =>
    simp only [Op.compile, Op.act, TM2.stepAux, ← Mem.get_set]
    rcases (m.get k).head? with _ | (_ | _) <;> exact ih _ _ _
  | look k c ih =>
    simp only [Op.compile, Op.act, TM2.stepAux]
    rcases (m.get k).head? with _ | (_ | _) <;> exact ih _ _ _

open Op

def tag : W := [true, false]

def putTag (k : Port) (c : Op) : Op := put k false (put k true c)
def twice (k : Port) (b : Bool) (c : Op) : Op := put k b (put k b c)

def upd (r x y : Bool) : Bool := if x == y then r else y

def compareStep (r : Bool) : Op :=
  take .i fun x =>
  take .t fun y =>
  take .t fun z =>
  let endY := y == some true && z == some false
  match x with
  | none =>
    if endY then go (.test r)
    else twice .b (y.getD false) (go (.cmp (upd r false (y.getD false))))
  | some d =>
    put .a d <|
    if endY then putTag .t (go (.cmp (upd r d false)))
    else twice .b (y.getD false) (go (.cmp (upd r d (y.getD false))))

-- The subtraction circuit sees the low bits and the incoming borrow.
def digit (a d r : Bool) := xor (xor a d) r
def borrow (a d r : Bool) := decide (a.toNat < d.toNat + r.toNat)

def record (a d r : Bool) (p : PC) : Op :=
  put .b (digit a d r) (put .b a (go p))

def program : PC → Op
  | .scan boundary =>
    take .i fun
    | none => go (if boundary then .start else .clear)
    | some x => take .i fun
      | none => go .clear
      | some y =>
        if x == y then twice .u x (go (.scan false))
        else if x then put .u true (put .u false (go (.scan true)))
        else go .clear
  | .start => take .u fun
    | none => go .done
    | some _ => take .u fun _ => go .read
  | .read => take .u fun
    | none => go (.drain true)
    | some x => take .u fun y =>
      if y == some x then put .i x (go .read) else go .ins
  | .ins => look .t fun
    | none => go (.drain false)
    | some _ => put .b true (put .b false (go (.cmp true)))
  | .cmp r => compareStep r
  | .test r =>
    if r then putTag .t (go (.restore true))
    else go .retry
  | .retry => take .a fun
    | none => go .ins
    | some x => put .i x (go .retry)
  | .restore f => take .b fun x => take .b fun y =>
    if x == y then twice .t (x.getD false) (go (.restore f))
    else if f then putTag .t (go (.emit false)) else go .unwind
  | .drain last => take .i fun
    | none => putTag .t (go (.emit last))
    | some x => put .a x (go (.drain last))
  | .emit last => take .a fun
    | none => go (if last then .double else .unwind)
    | some x => twice .t x (go (.emit last))
  | .unwind => look .b fun
    | none => go .read
    | some _ => putTag .t (go (.restore false))
  | .clear =>
    take .i fun x => if x.isSome then go .clear else
    take .u fun y => if y.isSome then go .clear else go .done
  -- t holds the sorted stream. Save the shifted header on u and b.
  | .double => twice .u false (put .b false (go .header))
  | .header => take .t fun x => take .t fun y =>
    if x == y then twice .u (x.getD false) (put .b (x.getD false) (go .header))
    else put .u true (put .u false (go .flipHeader))
  | .flipHeader => take .b fun
    | none => go .visit
    | some x => put .a x (go .flipHeader)
  -- a holds the low-first bits of the shifted header. Save each
  -- original frame on u and interleave header and difference bits on b.
  | .visit => look .t fun
    | none => go .erase
    | some _ => putTag .i (go (.sub false))
  | .sub r => take .t fun x => take .t fun y =>
    if x == y then
      let d := x.getD false
      twice .u d <| take .a fun
        | none => go (.sub r)
        | some a => record a d r (.sub (borrow a d r))
    else put .u true (put .u false (go (.pad r)))
  | .pad r => take .a fun
    | none => go (.back false)
    | some a => record a false r (.pad (borrow a false r))
  -- Read the difference high-first, suppress its leading zeros and
  -- restore a for the next subtraction. Stack i grows at its front.
  | .back seen => take .b fun
    | none => go .visit
    | some a => take .b fun d =>
      put .a a <| if seen || d.getD false then
        twice .i (d.getD false) (go (.back true))
      else go (.back false)
  | .erase => take .a fun
    | none => go .copyOut
    | some _ => go .erase
  | .copyOut => take .u fun
    | none => go .done
    | some x => put .i x (go .copyOut)
  | .done => go .done

def machine : FinTM2 where
  K := Port
  k₀ := .i
  k₁ := .i
  Γ _ := Bool
  Λ := PC
  main := .scan true
  σ := Option Bool
  initialState := none
  m p := (program p).compile

def Run (p : PC) (m : Mem) (q : PC) (n : Mem) (k : ℕ) : Prop :=
  Nonempty (EvalsToInTime (TM2.step (fun l => (program l).compile))
    (pack p m) (some (pack q n)) k)

variable {p q r : PC} {m n o : Mem} {j k l : ℕ}

theorem tick (hp : label p = some p) (h : (program p).act m = (q, n)) :
    Run p m q n 1 := by
  refine ⟨⟨⟨1, ?_⟩, le_rfl⟩⟩
  change TM2.step _ (pack p m) = some (pack q n)
  unfold pack at *
  rw [hp, TM2.step, compile_spec, h]
  rfl

theorem Run.trans (h : Run p m q n j) (g : Run q n r o k) :
    Run p m r o (j + k) := by
  obtain ⟨h⟩ := h
  obtain ⟨g⟩ := g
  rw [Nat.add_comm]
  exact ⟨EvalsToInTime.trans _ _ _ _ _ _ h g⟩

theorem Run.le (h : Run p m q n j) (hj : j ≤ k) : Run p m q n k := by
  obtain ⟨h⟩ := h
  exact ⟨⟨h.toEvalsTo, h.steps_le_m.trans hj⟩⟩

theorem same : Run p m p m 0 := ⟨EvalsToInTime.refl _ _⟩

def empty : Mem := ⟨[], [], [], [], []⟩

theorem clearing (i u : W) :
    Run .clear ⟨i,u,[],[],[]⟩ .done empty (i.length + u.length + 1) := by
  induction i with
  | cons d i ih =>
    refine (Run.trans (tick rfl ?_) ih).le ?_
    · rfl
    · simp only [List.length_cons]; omega
  | nil =>
    induction u with
    | cons d u ih =>
      refine (Run.trans (tick rfl ?_) ih).le ?_
      · rfl
      · simp only [List.length_cons]; omega
    | nil => exact tick rfl rfl

def dbl (x : W) : W := x.flatMap fun d => [d,d]
def word (x : W) : W := dbl x ++ tag
def stream (s : List W) : W := s.flatMap word

@[local simp] theorem dbl_nil : dbl [] = [] := rfl
@[local simp] theorem dbl_cons (d : Bool) (x : W) : dbl (d :: x) = d :: d :: dbl x := rfl
@[local simp] theorem dbl_len (x : W) : (dbl x).length = 2 * x.length := by
  induction x <;> simp_all [Nat.mul_add]
@[local simp] theorem word_len (x : W) : (word x).length = 2 * x.length + 2 := by
  simp [word, tag]
@[local simp] theorem stream_nil : stream [] = [] := rfl
@[local simp] theorem stream_cons (x : W) (s : List W) :
    stream (x :: s) = word x ++ stream s := rfl

theorem dbl_rev (x : W) : dbl x.reverse = (dbl x).reverse := by
  induction x with
  | nil => rfl
  | cons d x ih =>
    rw [List.reverse_cons, dbl_cons, List.reverse_cons, List.reverse_cons, ← ih]
    simp [dbl]

def value : W → ℕ
  | [] => 0
  | d :: x => d.toNat + 2 * value x

theorem value_bits (n : ℕ) : value n.bits = n := by
  induction n using Nat.binaryRec' with
  | zero => rw [Nat.zero_bits]; rfl
  | bit d n h ih =>
    rw [Nat.bits_append_bit n d h, value, ih]
    cases d <;> simp [Nat.bit, Nat.add_comm]

/- The comparison flag records whether the low bits seen so far are
in order. Missing high digits are read as zero. -/
def cmp : W → W → Bool → Bool
  | [], [], r => r
  | [], y :: ys, r => cmp [] ys (upd r false y)
  | x :: xs, [], r => cmp xs [] (upd r x false)
  | x :: xs, y :: ys, r => cmp xs ys (upd r x y)

theorem cmp_spec (x y : W) (r : Bool) :
    cmp x y r = true ↔ value x < value y ∨ (value x = value y ∧ r = true) := by
  induction x, y, r using cmp.induct with
  | case1 r => simp [cmp, value]
  | case2 y ys r ih =>
    rw [cmp, ih, value, value]
    cases y <;> cases r <;> simp [upd] <;> omega
  | case3 x xs r ih =>
    rw [cmp, ih, value, value]
    cases x <;> simp [upd]
  | case4 x xs y ys r ih =>
    rw [cmp, ih, value, value]
    cases x <;> cases y <;> simp [upd] <;> omega

theorem cmp_true (x y : W) : cmp x y true = true ↔ value x ≤ value y := by
  simp only [cmp_spec, and_true]
  omega

theorem comparison (x y : W) (r : Bool) (u a b t : W) :
    Run (.cmp r) ⟨x,u,a,b,word y ++ t⟩ (.test (cmp x y r))
      ⟨[],u,x.reverse ++ a,(dbl y).reverse ++ b,t⟩ (x.length + y.length + 1) := by
  induction x, y, r using cmp.induct generalizing a b with
  | case1 r => rw [cmp]; exact tick rfl rfl
  | case2 y ys r ih =>
    rw [cmp, dbl_cons, List.reverse_cons, List.reverse_cons, List.append_assoc, List.append_assoc]
    refine (Run.trans (tick rfl ?_) (ih a (y :: y :: b))).le ?_
    · cases y <;> rfl
    · simp only [List.length_cons]; omega
  | case3 x xs r ih =>
    rw [cmp, List.reverse_cons, List.append_assoc]
    refine (Run.trans (tick rfl ?_) (ih (x :: a) b)).le ?_
    · cases x <;> rfl
    · simp only [List.length_cons]; omega
  | case4 x xs y ys r ih =>
    simp only [cmp, dbl_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
    refine (Run.trans (tick rfl ?_) (ih (x :: a) (y :: y :: b))).le ?_
    · cases x <;> cases y <;> rfl
    · simp only [List.length_cons]; omega

theorem readBits (x i u t : W) :
    Run .read ⟨i,dbl x ++ u,[],[],t⟩ .read ⟨x.reverse ++ i,u,[],[],t⟩ x.length := by
  induction x generalizing i with
  | nil => exact same
  | cons d x ih =>
    rw [List.reverse_cons, List.append_assoc]
    refine (Run.trans (tick rfl ?_) (ih (d :: i))).le ?_
    · cases d <;> rfl
    · simp [Nat.add_comm]

theorem retryBits (x i u b t : W) :
    Run .retry ⟨i,u,x,b,t⟩ .ins ⟨x.reverse ++ i,u,[],b,t⟩ (x.length + 1) := by
  induction x generalizing i with
  | nil => exact tick rfl rfl
  | cons d x ih =>
    rw [List.reverse_cons, List.append_assoc]
    refine (Run.trans (tick rfl ?_) (ih (d :: i))).le ?_
    · rfl
    · simp [Nat.add_comm]

theorem drainBits (f : Bool) (x u a b t : W) :
    Run (.drain f) ⟨x,u,a,b,t⟩ (.emit f)
      ⟨[],u,x.reverse ++ a,b,tag ++ t⟩ (x.length + 1) := by
  induction x generalizing a with
  | nil => exact tick rfl rfl
  | cons d x ih =>
    rw [List.reverse_cons, List.append_assoc]
    refine (Run.trans (tick rfl ?_) (ih (d :: a))).le ?_
    · rfl
    · simp [Nat.add_comm]

theorem emitBits (f : Bool) (x u b t : W) :
    Run (.emit f) ⟨[],u,x,b,t⟩ (if f then .double else .unwind)
      ⟨[],u,[],b,dbl x.reverse ++ t⟩ (x.length + 1) := by
  induction x generalizing t with
  | nil => exact tick rfl rfl
  | cons d x ih =>
    rw [dbl_rev, dbl_cons, List.reverse_cons, List.reverse_cons, List.append_assoc,
      List.append_assoc]
    have h := ih (d :: d :: t)
    rw [dbl_rev] at h
    refine (Run.trans (tick rfl ?_) h).le ?_
    · rfl
    · simp [Nat.add_comm]

theorem drainEmit (f : Bool) (x u b t : W) :
    Run (.drain f) ⟨x,u,[],b,t⟩ (if f then .double else .unwind)
      ⟨[],u,[],b,word x ++ t⟩ (2 * x.length + 2) := by
  have h := drainBits f x u [] b t
  rw [List.append_nil] at h
  have g := h.trans (emitBits f x.reverse u b (tag ++ t))
  rw [List.reverse_reverse, List.length_reverse, ← List.append_assoc] at g
  exact g.le (by omega)

def saved (y : W) : W := (dbl y).reverse ++ tag.reverse

@[local simp] theorem saved_len (y : W) : (saved y).length = 2 * y.length + 2 := by
  simp [saved, tag]

theorem restoreDigits (f : Bool) (y u a b t : W) :
    Run (.restore f) ⟨[],u,a,dbl y ++ b,t⟩ (.restore f)
      ⟨[],u,a,b,dbl y.reverse ++ t⟩ y.length := by
  induction y generalizing t with
  | nil => exact same
  | cons d y ih =>
    rw [dbl_rev, dbl_cons, List.reverse_cons, List.reverse_cons,
      List.append_assoc, List.append_assoc]
    have h := ih (d :: d :: t)
    rw [dbl_rev] at h
    refine (Run.trans (tick rfl ?_) h).le ?_
    · cases d <;> rfl
    · simp [Nat.add_comm]

theorem restoreBits (f : Bool) (y u a b t : W) :
    Run (.restore f) ⟨[],u,a,saved y ++ b,tag ++ t⟩ (.restore f)
      ⟨[],u,a,tag.reverse ++ b,word y ++ t⟩ y.length := by
  have h := restoreDigits f y.reverse u a (tag.reverse ++ b) (tag ++ t)
  rw [List.reverse_reverse, List.length_reverse, dbl_rev, ← List.append_assoc,
    ← List.append_assoc (dbl y)] at h
  exact h

theorem unwindWord (y u b t : W) :
    Run .unwind ⟨[],u,[],saved y ++ b,t⟩ .unwind
      ⟨[],u,[],b,word y ++ t⟩ (y.length + 2) := by
  have h := restoreBits false y u [] b t
  have h₁ : Run .unwind ⟨[],u,[],saved y ++ b,t⟩ (.restore false)
      ⟨[],u,[],saved y ++ b,tag ++ t⟩ 1 := by
    apply tick rfl
    unfold saved
    rw [← dbl_rev]
    cases y.reverse <;> rfl
  refine ((h₁.trans h).trans (tick rfl ?_)).le ?_
  · rfl
  · omega

theorem inspectWord (x y u b t : W) :
    Run .ins ⟨x,u,[],b,word y ++ t⟩ (.test (cmp x y true))
      ⟨[],u,x.reverse,saved y ++ b,t⟩ (x.length + y.length + 2) := by
  have h := comparison x y true u [] (tag.reverse ++ b) t
  rw [List.append_nil, ← List.append_assoc] at h
  refine (Run.trans (tick rfl ?_) h).le ?_
  · cases y <;> rfl
  · omega

theorem insertHere (x y u b t : W) :
    Run (.test true) ⟨[],u,x.reverse,saved y ++ b,t⟩ .unwind
      ⟨[],u,[],b,word x ++ (word y ++ t)⟩ (x.length + y.length + 3) := by
  have h := restoreBits true y u x.reverse b t
  have h₁ : Run (.test true) ⟨[],u,x.reverse,saved y ++ b,t⟩ (.restore true)
      ⟨[],u,x.reverse,saved y ++ b,tag ++ t⟩ 1 := tick rfl rfl
  have g := emitBits false x.reverse u b (tag ++ (word y ++ t))
  rw [List.reverse_reverse, List.length_reverse, ← List.append_assoc (dbl x)] at g
  refine (((h₁.trans h).trans (tick rfl ?_)).trans g).le ?_
  · rfl
  · omega

theorem retryWord (x u b t : W) :
    Run (.test false) ⟨[],u,x.reverse,b,t⟩ .ins
      ⟨x,u,[],b,t⟩ (x.length + 2) := by
  have h := retryBits x.reverse [] u b t
  rw [List.reverse_reverse, List.append_nil, List.length_reverse] at h
  refine (Run.trans (tick rfl ?_) h).le ?_
  · rfl
  · omega

abbrev rel (x y : W) := value x ≤ value y

def budget (N : ℕ) := 6 * N + 10

theorem insertRun (N : ℕ) (x : W) (ds : List W) (u b : W)
    (size : x.length + (stream ds).length ≤ N) :
    Run .ins ⟨x,u,[],b,stream ds⟩ .unwind
      ⟨[],u,[],b,stream (ds.orderedInsert rel x)⟩ ((ds.length + 1) * budget N) := by
  induction ds generalizing b with
  | nil =>
    simp only [List.orderedInsert_nil, stream_cons, stream_nil, List.length_nil, zero_add, one_mul]
    refine (Run.trans (tick rfl ?_) (drainEmit false x u b [])).le ?_
    · rfl
    · unfold budget; omega
  | cons y ds ih =>
    simp only [stream_cons, List.length_append, word_len] at size
    rw [List.orderedInsert_cons, List.length_cons, Nat.add_mul, one_mul]
    have h := inspectWord x y u b (stream ds)
    by_cases hxy : rel x y
    · rw [if_pos hxy]
      rw [(cmp_true x y).mpr hxy] at h
      refine (h.trans (insertHere x y u b (stream ds))).le ?_
      unfold budget; omega
    · rw [if_neg hxy]
      rw [Bool.eq_false_iff.mpr (mt (cmp_true x y).mp hxy)] at h
      have g := h.trans (retryWord x u (saved y ++ b) (stream ds))
      have f := ih (saved y ++ b) (by omega)
      refine ((g.trans f).trans (unwindWord y u b _)).le ?_
      unfold budget; omega

/- A pending word on stack u is its doubled digits in reverse order
followed by a reversed delimiter. This delimiter originally belonged to
the previous word. The first word (the circumference) has none. -/
def pending (x : W) (u : W) := (dbl x).reverse ++ (tag.reverse ++ u)

def queue : List W → W → W
  | [], u => u
  | x :: ds, u => queue ds (pending x u)

@[local simp] theorem pending_len (x u : W) :
    (pending x u).length = 2 * x.length + 2 + u.length := by
  simp [pending, tag]; omega

theorem queue_rev (ds : List W) (u : W) :
    (stream ds).reverse ++ (tag.reverse ++ u) = tag.reverse ++ queue ds u := by
  induction ds generalizing u with
  | nil => rfl
  | cons x ds ih =>
    rw [stream_cons, List.reverse_append, List.append_assoc, queue, ← ih]
    simp only [word, List.reverse_append, List.append_assoc, pending]

def ready (u : W) (ds : List W) : Mem := ⟨[],u,[],[],stream ds⟩

theorem readWord (x u t : W) :
    Run .read ⟨[],pending x u,[],[],t⟩ .ins ⟨x,u,[],[],t⟩ (x.length + 1) := by
  have h := readBits x.reverse [] (tag.reverse ++ u) t
  rw [List.reverse_reverse, List.append_nil, dbl_rev, List.length_reverse] at h
  exact h.trans (tick rfl rfl)

theorem readLast (x t : W) :
    Run .read ⟨[],(dbl x).reverse,[],[],t⟩ .double
      ⟨[],[],[],[],word x ++ t⟩ (3 * x.length + 3) := by
  have h := readBits x.reverse [] [] t
  rw [List.reverse_reverse, List.append_nil, dbl_rev, List.append_nil, List.length_reverse] at h
  refine ((h.trans (tick rfl ?_)).trans (drainEmit true x [] [] t)).le ?_
  · rfl
  · omega

theorem stream_count (ds : List W) : ds.length ≤ (stream ds).length := by
  induction ds with
  | nil => exact le_rfl
  | cons x ds ih =>
    rw [List.length_cons, stream_cons, List.length_append, word_len]; omega

def passCost (N : ℕ) := (N + 2) * budget N

theorem onePass (N : ℕ) (x u : W) (ds : List W)
    (size : u.length + (stream (x :: ds)).length ≤ N) :
    Run .read (ready (pending x u) ds) .read
      (ready u (ds.orderedInsert rel x)) (passCost N) := by
  rw [stream_cons, List.length_append, word_len] at size
  have h := (readWord x u (stream ds)).trans (insertRun N x ds u [] (by omega))
  refine (h.trans (tick rfl ?_)).le ?_
  · rfl
  · have hs := stream_count ds
    have hb := Nat.mul_le_mul_right (budget N) (show ds.length + 1 ≤ N + 1 by omega)
    unfold passCost
    rw [show N + 2 = N + 1 + 1 by rfl, Nat.add_mul (N + 1) 1, one_mul]
    unfold budget at *
    omega

theorem sortLength (ds : List W) :
    (stream (ds.insertionSort rel)).length = (stream ds).length :=
  ((List.perm_insertionSort rel ds).flatMap_right word).length_eq

theorem sortRun (N : ℕ) (ds : List W) (u : W)
    (size : u.length + (stream ds).length ≤ N) :
    Run .read (ready (queue ds u) []) .read
      (ready u (ds.insertionSort rel)) (ds.length * passCost N) := by
  induction ds generalizing u with
  | nil => rw [List.length_nil, zero_mul]; exact same
  | cons x ds ih =>
    rw [queue, List.insertionSort_cons, List.length_cons, Nat.add_mul, one_mul]
    rw [stream_cons, List.length_append, word_len] at size
    apply Run.trans (ih (pending x u) (by rw [pending_len]; omega))
    apply onePass
    rw [stream_cons, List.length_append, word_len, sortLength]; omega

def scanning (i u : W) : Mem := ⟨i,u,[],[],[]⟩

theorem scanWord (x i u : W) (f : Bool) :
    Run (.scan f) (scanning (word x ++ i) u) (.scan true)
      (scanning i ((word x).reverse ++ u)) (x.length + 1) := by
  induction x generalizing u f with
  | nil => exact tick rfl rfl
  | cons d x ih =>
    have he : word (d :: x) = d :: d :: word x := rfl
    rw [he, List.reverse_cons, List.reverse_cons, List.append_assoc, List.append_assoc]
    refine (Run.trans (tick rfl ?_) (ih (d :: d :: u) false)).le ?_
    · cases d <;> rfl
    · simp [Nat.add_comm]

theorem scanStream (ds : List W) (u : W) :
    Run (.scan true) (scanning (stream ds) u) .start
      (scanning [] ((stream ds).reverse ++ u)) ((stream ds).length + 1) := by
  induction ds generalizing u with
  | nil => exact tick rfl rfl
  | cons x ds ih =>
    rw [stream_cons, List.reverse_append, List.append_assoc]
    refine ((scanWord x (stream ds) u true).trans (ih _)).le ?_
    rw [List.length_append, word_len]; omega

def Chunked (s : W) : Prop := ∃ ds, s = stream ds

def Seen (u : W) (f : Bool) : Prop :=
  ∃ ds x, u.reverse = stream ds ++ dbl x ∧ (f = true → x = [])

theorem Seen.digit {u : W} {f : Bool} (h : Seen u f) (d : Bool) :
    Seen (d :: d :: u) false := by
  obtain ⟨ds,x,he,_⟩ := h
  refine ⟨ds,x ++ [d], ?_, by simp⟩
  simp [List.reverse_cons, he, dbl]

theorem Seen.mark {u : W} {f : Bool} (h : Seen u f) :
    Seen (false :: true :: u) true := by
  obtain ⟨ds,x,he,_⟩ := h
  refine ⟨ds ++ [x],[], ?_, fun _ => rfl⟩
  simp [List.reverse_cons, he, stream, word, tag]

theorem badScan (i u : W) (f : Bool) (h : Seen u f) (bad : ¬ Chunked (u.reverse ++ i)) :
    Run (.scan f) (scanning i u) .done empty (2 * i.length + u.length + 2) := by
  induction i using List.twoStepInduction generalizing u f with
  | nil =>
    cases f with
    | false =>
      refine (Run.trans (tick rfl ?_) (clearing [] u)).le ?_
      · rfl
      · simp; omega
    | true =>
      obtain ⟨ds,x,he,hx⟩ := h
      exact (bad ⟨ds, by simp [he, hx rfl]⟩).elim
  | singleton d =>
    refine (Run.trans (tick rfl ?_) (clearing [] u)).le ?_
    · rfl
    · simp; omega
  | cons_cons d e i ih _ =>
    by_cases he : d = e
    · subst e
      refine (Run.trans (tick rfl ?_) (ih _ _ (h.digit d) ?_)).le ?_
      · cases d <;> rfl
      · simpa [List.reverse_cons] using bad
      · simp only [List.length_cons]; omega
    · cases d <;> cases e
      · contradiction
      · refine (Run.trans (tick rfl ?_) (clearing i u)).le ?_
        · rfl
        · simp; omega
      · refine (Run.trans (tick rfl ?_) (ih _ _ h.mark ?_)).le ?_
        · rfl
        · simpa [List.reverse_cons] using bad
        · simp only [List.length_cons]; omega
      · contradiction

def input (s : W) := scanning s []
def sortTime (n : ℕ) := 6 * n + 6 + n * passCost n

theorem launch (l : W) (ds : List W) :
    Run (.scan true) (input (stream (l :: ds))) .read
      (ready (queue ds (dbl l).reverse) []) ((stream (l :: ds)).length + 2) := by
  have h := scanStream (l :: ds) []
  rw [List.append_nil, stream_cons, List.reverse_append, word, List.reverse_append, queue_rev] at h
  exact h.trans (tick rfl rfl)

theorem runOrdered (l : W) (ds : List W) :
    Run (.scan true) (input (stream (l :: ds))) .double
      (ready [] (l :: ds.insertionSort rel)) (sortTime (stream (l :: ds)).length) := by
  let N := (stream (l :: ds)).length
  have size : (dbl l).reverse.length + (stream ds).length ≤ N := by
    unfold N
    rw [List.length_reverse, dbl_len, stream_cons, List.length_append, word_len]; omega
  have h := (launch l ds).trans (sortRun N ds (dbl l).reverse size)
  refine (h.trans (readLast l (stream (ds.insertionSort rel)))).le ?_
  have hc := stream_count ds
  rw [List.length_reverse, dbl_len] at size
  have hb := Nat.mul_le_mul_right (passCost N) (show ds.length ≤ N by omega)
  change N + 2 + ds.length * passCost N + (3 * l.length + 3) ≤ 6 * N + 6 + N * passCost N
  omega

/-! ## Subtraction on little-endian words -/

-- Keep exactly the header width, even on inputs outside the promise.
-- The second word is zero-extended or truncated as needed.
def subBits : W → W → Bool → W
  | [], _, _ => []
  | a :: x, y, r =>
    let d := y.head?.getD false
    digit a d r :: subBits x y.tail (borrow a d r)

theorem subBits_length (x y : W) (r : Bool) :
    (subBits x y r).length = x.length := by
  induction x generalizing y r with
  | nil => rfl
  | cons a x ih => rw [subBits, List.length_cons, List.length_cons, ih]

theorem digit_eq (a d r : Bool) :
    a.toNat + 2 * (borrow a d r).toNat =
      d.toNat + r.toNat + (digit a d r).toNat := by
  cases a <;> cases d <;> cases r <;> rfl

theorem value_decomp (y : W) :
    value y = (y.head?.getD false).toNat + 2 * value y.tail := by
  cases y <;> rfl

theorem subBits_value (x y : W) (r : Bool) (h : value y + r.toNat ≤ value x) :
    value (subBits x y r) + (value y + r.toNat) = value x := by
  induction x generalizing y r with
  | nil => simpa only [subBits, value, Nat.zero_add] using Nat.eq_zero_of_le_zero h
  | cons a x ih =>
    rw [value] at h
    rw [subBits, value, value]
    have hd := value_decomp y
    have he := digit_eq a (y.head?.getD false) r
    have hb := Bool.toNat_le (digit a (y.head?.getD false) r)
    have ht := ih y.tail (borrow a (y.head?.getD false) r) (by omega)
    omega

def reflected (x y : W) : W := (value (subBits x y false)).bits

theorem reflected_bits {n d : ℕ} (h : d ≤ 2 * n) :
    reflected (false :: n.bits) d.bits = (2 * n - d).bits := by
  have he : value (false :: n.bits) = 2 * n := by simp [value, value_bits]
  have hv := subBits_value (false :: n.bits) d.bits false (by simpa [he, value_bits])
  rw [he, value_bits, Bool.toNat_false, Nat.add_zero] at hv
  unfold reflected
  exact congrArg Nat.bits (by omega)

/- The backward pass starts with an empty number. When the high
part n is zero, a further zero must leave the representation empty. -/
theorem normStep (d : Bool) (n : ℕ) :
    decide (d.toNat + 2 * n ≠ 0) = (decide (n ≠ 0) || d) ∧
    (d.toNat + 2 * n).bits = (if decide (n ≠ 0) || d then d :: n.bits else n.bits) := by
  cases d with
  | false =>
    by_cases h : n = 0
    · subst n; exact ⟨rfl,rfl⟩
    · simp [h, Nat.bit0_bits]
  | true =>
    simp
    rw [Nat.add_comm, Nat.bit1_bits]

-- The pairs stored on b are popped from most to least significant.
def pairs : W → W → W → W
  | a :: x, e :: y, b => pairs x y (a :: e :: b)
  | _, _, b => b

theorem padRun (x : W) (r : Bool) (i u b t : W) :
    Run (.pad r) ⟨i,u,x,b,t⟩ (.back false)
      ⟨i,u,[],pairs x (subBits x [] r) b,t⟩ (x.length + 1) := by
  induction x generalizing r b with
  | nil => exact tick rfl rfl
  | cons a x ih =>
    rw [subBits, pairs]
    refine (Run.trans (tick rfl ?_)
      (ih (borrow a false r) (a :: digit a false r :: b))).le ?_
    · rfl
    · simp [Nat.add_comm]

theorem subRun (x y : W) (r : Bool) (i u b t : W) :
    Run (.sub r) ⟨i,u,x,b,word y ++ t⟩ (.back false)
      ⟨i,(word y).reverse ++ u,[],pairs x (subBits x y r) b,t⟩
      (x.length + y.length + 2) := by
  induction y generalizing x r u b with
  | nil =>
    refine (Run.trans (tick rfl ?_) (padRun x r i (tag.reverse ++ u) b t)).le ?_
    · rfl
    · simp only [List.length_nil]; omega
  | cons d y ih =>
    have he : word (d :: y) = d :: d :: word y := rfl
    rw [he, List.reverse_cons, List.reverse_cons, List.append_assoc, List.append_assoc]
    cases x with
    | nil =>
      refine (Run.trans (tick rfl ?_) (ih [] r (d :: d :: u) b)).le ?_
      · cases d <;> rfl
      · simp only [List.length_nil, List.length_cons]; omega
    | cons a x =>
      rw [subBits, pairs]
      refine (Run.trans (tick rfl ?_)
        (ih x (borrow a d r) (d :: d :: u) (a :: digit a d r :: b))).le ?_
      · cases d <;> rfl
      · simp only [List.length_cons]; omega

theorem backRun (x y i u a b t : W) (len : y.length = x.length) :
    Run (.back false) ⟨i,u,a,pairs x y b,t⟩ (.back (decide (value y ≠ 0)))
      ⟨dbl (value y).bits ++ i,u,x ++ a,b,t⟩ x.length := by
  induction x generalizing y b with
  | nil =>
    cases y with
    | nil => exact same
    | cons _ _ => simp at len
  | cons v x ih =>
    cases y with
    | nil => simp at len
    | cons d y =>
      rw [pairs, List.length_cons]
      refine (ih y (v :: d :: b) (Nat.succ.inj len)).trans (tick rfl ?_)
      rw [value, (normStep d (value y)).1, (normStep d (value y)).2]
      cases decide (value y ≠ 0) <;> cases d <;> rfl

theorem visitWord (x y i u t : W) :
    Run .visit ⟨i,u,x,[],word y ++ t⟩ .visit
      ⟨word (reflected x y) ++ i,(word y).reverse ++ u,x,[],t⟩
      (2 * x.length + y.length + 4) := by
  have h := subRun x y false (tag ++ i) u [] t
  have g := backRun x (subBits x y false) (tag ++ i) ((word y).reverse ++ u)
    [] [] t (subBits_length _ _ _)
  rw [List.append_nil, ← List.append_assoc] at g
  have h₀ : Run .visit ⟨i,u,x,[],word y ++ t⟩ (.sub false)
      ⟨tag ++ i,u,x,[],word y ++ t⟩ 1 := by
    apply tick rfl
    cases y <;> rfl
  refine (((h₀.trans h).trans g).trans (tick rfl ?_)).le ?_
  · rfl
  · omega

/-! ## From the sorted stream to the final output -/

theorem headerBits (l u b t : W) :
    Run .header ⟨[],u,[],b,word l ++ t⟩ .flipHeader
      ⟨[],(word l).reverse ++ u,[],l.reverse ++ b,t⟩ (l.length + 1) := by
  induction l generalizing u b with
  | nil => exact tick rfl rfl
  | cons d l ih =>
    have he : word (d :: l) = d :: d :: word l := rfl
    rw [he, List.reverse_cons, List.reverse_cons, List.reverse_cons]
    simp only [List.append_assoc, List.singleton_append]
    refine (Run.trans (tick rfl ?_) (ih (d :: d :: u) (d :: b))).le ?_
    · cases d <;> rfl
    · simp [Nat.add_comm]

theorem flipRun (b u a t : W) :
    Run .flipHeader ⟨[],u,a,b,t⟩ .visit
      ⟨[],u,b.reverse ++ a,[],t⟩ (b.length + 1) := by
  induction b generalizing a with
  | nil => exact tick rfl rfl
  | cons d b ih =>
    rw [List.reverse_cons, List.append_assoc]
    refine (Run.trans (tick rfl ?_) (ih (d :: a))).le ?_
    · rfl
    · simp [Nat.add_comm]

theorem prepareRun (l t : W) :
    Run .double ⟨[],[],[],[],word l ++ t⟩ .visit
      ⟨[],(word (false :: l)).reverse,false :: l,[],t⟩ (2 * l.length + 4) := by
  have h := headerBits l [false,false] [false] t
  have g := flipRun (false :: l).reverse (word (false :: l)).reverse [] t
  rw [List.reverse_reverse, List.append_nil, List.length_reverse] at g
  have e : (word (false :: l)).reverse = (word l).reverse ++ [false,false] := by
    change (false :: false :: word l).reverse = _
    rw [List.reverse_cons, List.reverse_cons, List.append_assoc]
    rfl
  rw [e, List.reverse_cons] at g
  have h₀ : Run .double ⟨[],[],[],[],word l ++ t⟩ .header
      ⟨[],[false,false],[],[false],word l ++ t⟩ 1 := tick rfl rfl
  rw [e]
  refine ((h₀.trans h).trans g).le ?_
  simp only [List.length_cons]; omega

theorem stream_append (xs ys : List W) :
    stream (xs ++ ys) = stream xs ++ stream ys := List.flatMap_append

theorem visitRun (x : W) (ds : List W) (i u : W) :
    Run .visit ⟨i,u,x,[],stream ds⟩ .visit
      ⟨stream (ds.reverse.map (reflected x)) ++ i,(stream ds).reverse ++ u,x,[],[]⟩
      (ds.length * (2 * x.length + 4) + (stream ds).length) := by
  induction ds generalizing i u with
  | nil =>
    rw [List.length_nil, zero_mul, stream_nil, List.length_nil, zero_add]
    exact same
  | cons y ds ih =>
    rw [stream_cons, List.reverse_cons, List.map_append, stream_append, List.map_singleton,
      stream_cons, stream_nil, List.append_nil, List.append_assoc, List.reverse_append,
      List.append_assoc]
    refine ((visitWord x y i u (stream ds)).trans (ih _ _)).le ?_
    rw [List.length_cons, Nat.add_mul ds.length 1, one_mul, List.length_append, word_len]
    omega

theorem eraseRun (x i u : W) :
    Run .erase ⟨i,u,x,[],[]⟩ .copyOut ⟨i,u,[],[],[]⟩ (x.length + 1) := by
  induction x with
  | nil => exact tick rfl rfl
  | cons d x ih =>
    refine (Run.trans (tick rfl ?_) ih).le ?_
    · rfl
    · simp [Nat.add_comm]

theorem copyRun (u i : W) :
    Run .copyOut ⟨i,u,[],[],[]⟩ .done (input (u.reverse ++ i)) (u.length + 1) := by
  induction u generalizing i with
  | nil => exact tick rfl rfl
  | cons d u ih =>
    rw [List.reverse_cons, List.append_assoc]
    refine (Run.trans (tick rfl ?_) (ih (d :: i))).le ?_
    · rfl
    · simp [Nat.add_comm]

theorem finishRun (x i u : W) :
    Run .visit ⟨i,u.reverse,x,[],[]⟩ .done (input (u ++ i))
      (x.length + u.length + 3) := by
  have h := copyRun u.reverse i
  rw [List.reverse_reverse, List.length_reverse] at h
  refine ((Run.trans (tick rfl ?_) (eraseRun x i u.reverse)).trans h).le ?_
  · rfl
  · omega

def expand (l : W) (ds : List W) : W :=
  stream ((false :: l) :: (ds ++ ds.reverse.map (reflected (false :: l))))

def reflectTime (n : ℕ) := n * (n + 4) + 4 * n + 10

theorem reflectRun (l : W) (ds : List W) :
    Run .double (ready [] (l :: ds)) .done (input (expand l ds))
      (reflectTime (stream (l :: ds)).length) := by
  let x := false :: l
  have h := (prepareRun l (stream ds)).trans (visitRun x ds [] (word x).reverse)
  rw [List.append_nil, ← List.reverse_append] at h
  have g := h.trans (finishRun x (stream (ds.reverse.map (reflected x))) (word x ++ stream ds))
  unfold expand
  rw [stream_cons, stream_append, ← List.append_assoc]
  refine g.le ?_
  have hc := stream_count ds
  simp only [x, reflectTime, stream_cons, List.length_append, word_len, List.length_cons]
  have hb := Nat.mul_le_mul
    (show ds.length ≤ 2 * l.length + 2 + (stream ds).length by omega)
    (show 2 * (l.length + 1) + 4 ≤ 2 * l.length + 2 + (stream ds).length + 4 by omega)
  omega

/-! ## Totality and time bound on arbitrary binary strings -/

theorem stream_injective : Function.Injective stream := by
  intro xs
  induction xs with
  | nil =>
    intro ys h
    cases ys with
    | nil => rfl
    | cons y ys =>
      have e := congrArg List.length h
      simp [stream_cons] at e
      omega
  | cons x xs ih =>
    intro ys h
    cases ys with
    | nil =>
      have e := congrArg List.length h
      simp [stream_cons] at e
    | cons y ys =>
      obtain ⟨rfl, he⟩ := OMA.R_beltway_ring_distances_polynomial_time_R1_H1_R1.frame
        x y (stream xs) (stream ys) h
      rw [ih he]

def transform : List W → W
  | [] => []
  | l :: ds => expand l (ds.insertionSort rel)

-- On an incomplete or malformed stream the scanner clears both stacks.
noncomputable def post : W → W := Function.extend stream transform (fun _ => [])

theorem post_stream (ds : List W) : post (stream ds) = transform ds :=
  stream_injective.extend_apply _ _ _

def time (n : ℕ) := sortTime n + reflectTime n

theorem runPost (s : W) :
    Run (.scan true) (input s) .done (input (post s)) (time s.length) := by
  by_cases h : Chunked s
  · obtain ⟨ds,rfl⟩ := h
    rw [post_stream]
    cases ds with
    | nil =>
      have h₀ : Run (.scan true) (input []) .start empty 1 := tick rfl rfl
      exact (h₀.trans (tick rfl rfl)).le (by change 2 ≤ time 0; decide)
    | cons l ds =>
      have g := reflectRun l (ds.insertionSort rel)
      have e : (stream (l :: ds.insertionSort rel)).length = (stream (l :: ds)).length := by
        rw [stream_cons, stream_cons, List.length_append, List.length_append, sortLength]
      rw [e] at g
      exact (runOrdered l ds).trans g
  · have hi : ¬∃ ds, stream ds = s := fun ⟨ds,he⟩ => h ⟨ds,he.symm⟩
    rw [post, Function.extend_apply' _ _ _ hi]
    have hs : Seen [] true := ⟨[],[],rfl,fun _ => rfl⟩
    exact (badScan s [] true hs h).le (by unfold time sortTime; simp only [List.length_nil]; omega)

open Polynomial

noncomputable def timer : Polynomial ℕ :=
  (C 6 * X + C 6 + X * ((X + C 2) * (C 6 * X + C 10))) +
    (X * (X + C 4) + C 4 * X + C 10)

theorem timer_eq (n : ℕ) : timer.eval n = time n := by
  simp only [timer, eval_add, eval_mul, eval_C, eval_X, time, sortTime, passCost, budget,
    reflectTime]

theorem init_eq (s : W) :
    initList machine s = pack (.scan true) (input s) := by
  change TM2.Cfg.mk _ _ _ = TM2.Cfg.mk _ _ _
  congr 1
  funext k
  cases k <;> rfl

theorem halt_eq (s : W) :
    haltList machine s = pack .done (input s) := by
  change TM2.Cfg.mk _ _ _ = TM2.Cfg.mk _ _ _
  congr 1
  funext k
  cases k <;> rfl

theorem polynomial :
    Nonempty (TM2ComputableInPolyTime (id : W → W) (id : W → W) post) := by
  refine ⟨{ tm := machine
            inputAlphabet := Equiv.refl Bool
            outputAlphabet := Equiv.refl Bool
            time := timer
            outputsFun := ?_ }⟩
  intro s
  change EvalsToInTime machine.step (initList machine (s.map id))
    (some (haltList machine ((post s).map id))) (timer.eval s.length)
  erw [List.map_id, List.map_id, init_eq, halt_eq, timer_eq]
  exact Classical.choice (runPost s)

/-! ## Correctness on the promised inputs -/

theorem instance_stream (n : ℕ) (D : List ℕ) :
    encInstance n D = stream (n.bits :: D.map Nat.bits) := by
  rw [stream_cons]
  unfold stream
  rw [List.flatMap_map]
  rfl

-- Reversal and reflection each reverse the weak order. Every original
-- distance precedes every reflected distance. The permutation proves
-- that no multiplicities are lost in either half of the output.
theorem sorted_reflection (n : ℕ) (D : List ℕ) (hd : ∀ d ∈ D, d < n) :
    let S := D.insertionSort (· ≤ ·)
    S ++ S.reverse.map (fun d => 2 * n - d) =
      ((D : Multiset ℕ) + (D : Multiset ℕ).map (fun d => 2 * n - d)).sort (· ≤ ·) := by
  intro S
  let f := fun d : ℕ => 2 * n - d
  let M := (D : Multiset ℕ) + (D : Multiset ℕ).map f
  have hp : S.Perm D := List.perm_insertionSort _ _
  have hs : S.Pairwise (· ≤ ·) := List.pairwise_insertionSort _ _
  have hv (d : ℕ) (h : d ∈ S) : d < n := hd d (hp.mem_iff.mp h)
  have hr : (S.reverse.map f).Pairwise (· ≤ ·) := by
    rw [List.pairwise_map, List.pairwise_reverse]
    exact hs.imp fun {a b} h => by dsimp [f]; omega
  have sorted : (S ++ S.reverse.map f).Pairwise (· ≤ ·) := by
    refine List.pairwise_append.mpr ⟨hs,hr,?_⟩
    intro a ha b hb
    obtain ⟨d,hd',rfl⟩ := List.mem_map.mp hb
    have := hv a ha
    have := hv d (List.mem_reverse.mp hd')
    dsimp [f]
    omega
  have perm : ((S ++ S.reverse.map f : List ℕ) : Multiset ℕ) = M :=
    Multiset.coe_eq_coe.mpr (hp.append ((S.reverse_perm.trans hp).map f))
  exact List.Perm.eq_of_pairwise' sorted (M.pairwise_sort (· ≤ ·))
    (Multiset.coe_eq_coe.mp (perm.trans (M.sort_eq (· ≤ ·)).symm))

theorem post_spec (n : ℕ) (D : List ℕ) (hn : n ≠ 0) (hd : ∀ d ∈ D, d < n) :
    post (encInstance n D) = encInstance (2 * n)
      (((D : Multiset ℕ) + (D : Multiset ℕ).map (fun d => 2 * n - d)).sort (· ≤ ·)) := by
  let S := D.insertionSort (· ≤ ·)
  have hs : (D.map Nat.bits).insertionSort rel = S.map Nat.bits :=
    (List.map_insertionSort (· ≤ ·) rel Nat.bits D
      (fun a _ b _ => by simp only [rel, value_bits])).symm
  have hr : (S.map Nat.bits).reverse.map (reflected (false :: n.bits)) =
      (S.reverse.map (fun d => 2 * n - d)).map Nat.bits := by
    rw [← List.map_reverse, List.map_map, List.map_map]
    apply List.map_congr_left
    intro d h
    have hp : S.Perm D := List.perm_insertionSort _ _
    have hv := hd d (hp.mem_iff.mp (List.mem_reverse.mp h))
    exact reflected_bits (by omega)
  rw [instance_stream, post_stream, transform, hs, expand, hr,
    ← sorted_reflection n D hd, instance_stream, Nat.bit0_bits n hn, List.map_append]

end BeltReflect

theorem OMA.solution : OMA.R_beltway_ring_distances_polynomial_time_R1_H1_R1.H2 := by
  rintro g ⟨hg⟩
  obtain ⟨hp⟩ := BeltReflect.polynomial
  refine ⟨BeltReflect.post ∘ g, BeltReflect.Chain.compose hg hp, ?_⟩
  intro s n W hn _ hw he
  rw [Function.comp_apply, he]
  exact BeltReflect.post_spec n W (by omega) (fun d hd => (hw d hd).2)
