import OMAReductions.R_beltway_ring_distances_polynomial_time_R1
-- Credit: @longvvy

namespace BeltwayComp

open Turing Turing.TM2 Function Polynomial

noncomputable section

-- Only successful runs matter. A run of positive length ends with a successful step.
private def Runs {X : Type} (f : X → Option X) (n : ℕ) (x y : X) : Prop :=
  (flip bind f : Option X → Option X)^[n] (some x) = some y

private theorem mapRuns {X Y : Type} {f : X → Option X} {g : Y → Option Y} (u : X → Y)
    (hs : ∀ x y, f x = some y → g (u x) = some (u y))
    {n : ℕ} {x y : X} (h : Runs f n x y) : Runs g n (u x) (u y) := by
  induction n generalizing y with
  | zero => cases h; rfl
  | succ n ih =>
    simp only [Runs, iterate_succ_apply'] at h ⊢
    obtain ⟨z, hz, h⟩ := Option.bind_eq_some_iff.1 h
    rw [ih hz]
    exact hs z y h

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
  | push i f q ih | pop i f q ih =>
    refine (ih _ _).trans ?_
    rcases eq_or_ne k i with rfl | h <;> simp [*, pushes] <;> omega
  | branch f q r ih jh =>
    have := ih v S
    have := jh v S
    rw [stepAux, pushes]
    cases f v <;> simp <;> omega
  | _ => simp [stepAux, pushes, *]

private def rate (A : FinTM2) : ℕ := A.ΛFin.elems.sup fun l => pushes (A.m l)

private theorem boundRun (A : FinTM2) (k : A.K) {n : ℕ} {x y : A.Cfg}
    (h : Runs (step A.m) n x y) :
    (y.stk k).length ≤ (x.stk k).length + rate A * n := by
  induction n generalizing y with
  | zero =>
    cases h
    exact le_rfl
  | succ n ih =>
    simp only [Runs, iterate_succ_apply'] at h
    obtain ⟨⟨_ | l, v, S⟩, hz, ⟨⟩⟩ := Option.bind_eq_some_iff.1 h
    have : pushes (A.m l) ≤ rate A :=
      Finset.le_sup (f := fun j => pushes (A.m j)) (A.ΛFin.complete l)
    exact (boundAux _ _ _ k).trans ((Nat.add_le_add (ih hz) this).trans (Nat.add_assoc _ _ _).le)

-- A phase puts a machine's stacks into a larger family, translating each alphabet separately.
-- Each phase has its own labels and a retract of the combined finite state.
-- The first phase replaces halt by a jump to the second entry point.
private structure Phase (A : FinTM2) {I : Type} (D : I → Type) (L V : Type) where
  key : A.K → I
  inj : Injective key
  code : ∀ k, A.Γ k ≃ D (key k)
  tag : A.Λ → L
  stop : Option L
  put : A.σ → V
  get : V → A.σ
  retract : LeftInverse get put

-- The stacks of `initList` and `haltList`: everything is empty except stack `k`.
private def single {I : Type} {D : I → Type} [DecidableEq I] (k : I) (s : List (D k)) (i : I) :
    List (D i) := if h : i = k then by rw [h]; exact s else []

private theorem singleLe {I : Type} {D : I → Type} [DecidableEq I] (k i : I) (s : List (D k)) :
    (single k s i).length ≤ s.length := by
  unfold single
  split_ifs with h
  · subst h; rfl
  · exact Nat.zero_le _

namespace Phase

variable {A : FinTM2} {I L V : Type} {D : I → Type} (P : Phase A D L V)

open Classical in
private def liftMem (S : ∀ k, List (A.Γ k)) (i : I) : List (D i) :=
  if h : ∃ k, P.key k = i then h.choose_spec ▸ (S h.choose).map (P.code h.choose) else []

private theorem read (S : ∀ k, List (A.Γ k)) (k : A.K) :
    P.liftMem S (P.key k) = (S k).map (P.code k) := by
  have h : ∃ j, P.key j = P.key k := ⟨k, rfl⟩
  rw [liftMem, dif_pos h]
  generalize_proofs p
  revert p
  rw [P.inj h.choose_spec]
  exact fun _ => rfl

private def compile : Stmt A.Γ A.Λ A.σ → Stmt D L V
  | .push k f q => .push (P.key k) (P.code k ∘ f ∘ P.get) (compile q)
  | .peek k f q =>
    .peek (P.key k) (fun v a => P.put (f (P.get v) (a.map (P.code k).symm))) (compile q)
  | .pop k f q =>
    .pop (P.key k) (fun v a => P.put (f (P.get v) (a.map (P.code k).symm))) (compile q)
  | .load f q => .load (P.put ∘ f ∘ P.get) (compile q)
  | .branch f q r => .branch (f ∘ P.get) (compile q) (compile r)
  | .goto f => .goto (P.tag ∘ f ∘ P.get)
  | .halt => P.stop.elim .halt fun l => .goto fun _ => l

private def liftCfg (c : A.Cfg) : Cfg D L V :=
  ⟨c.l.elim P.stop (some ∘ P.tag), P.put c.var, P.liftMem c.stk⟩

variable [DecidableEq I]

private theorem write (S : ∀ k, List (A.Γ k)) (k : A.K) (s : List (A.Γ k)) :
    P.liftMem (update S k s) = update (P.liftMem S) (P.key k) (s.map (P.code k)) := by
  refine eq_update_iff.2 ⟨by rw [P.read, update_self], fun i hi => ?_⟩
  by_cases h : ∃ j, P.key j = i
  · obtain ⟨j, rfl⟩ := h
    rw [P.read, P.read, update_of_ne (ne_of_apply_ne _ hi)]
  · simp only [liftMem, dif_neg h]

private theorem one (k : A.K) (s : List (A.Γ k)) :
    P.liftMem (single k s) = single (P.key k) (s.map (P.code k)) := by
  funext i
  by_cases h : ∃ j, P.key j = i
  · obtain ⟨j, rfl⟩ := h
    rw [P.read]
    rcases eq_or_ne j k with rfl | h
    · simp [single]
    · simp [single, h, P.inj.ne h]
  · simp [liftMem, single, h, show i ≠ P.key k from fun e => h ⟨k, e.symm⟩]

private theorem aux (q : Stmt A.Γ A.Λ A.σ) (v : A.σ) (S : ∀ k, List (A.Γ k)) :
    stepAux (P.compile q) (P.put v) (P.liftMem S) = P.liftCfg (stepAux q v S) := by
  induction q generalizing v S with
  | branch f q r ih jh =>
    simp only [compile, stepAux, comp_apply, P.retract v]
    cases f v <;> simp [*]
  | halt => cases h : P.stop <;> simp [compile, stepAux, liftCfg, h]
  | _ => simp [compile, stepAux, liftCfg, P.retract v, P.read, ← P.write, ← List.map_cons,
      ← List.map_tail, Function.comp_def, *]

private theorem simulate (M : L → Stmt D L V)
    (hM : ∀ l, M (P.tag l) = P.compile (A.m l)) {n : ℕ} {x y : A.Cfg}
    (h : Runs (step A.m) n x y) :
    Runs (step M) n (P.liftCfg x) (P.liftCfg y) := by
  apply mapRuns P.liftCfg _ h
  rintro ⟨_ | l, v, S⟩ z ⟨⟩
  exact congrArg some (hM l ▸ P.aux _ _ _)

end Phase

-- The first output stack doubles as the second input stack. Packaging the stack
-- index with its alphabet equivalence also covers machines whose input is their output.
private abbrev Letters (A B : FinTM2) : A.K ⊕ B.K → Type := Sum.rec A.Γ B.Γ

private def leftPhase (A B : FinTM2) : Phase A (Letters A B) (A.Λ ⊕ B.Λ) (A.σ × B.σ) :=
  ⟨.inl, Sum.inl_injective, fun _ => .refl _, .inl, some (.inr B.main), (·, B.initialState),
    Prod.fst, fun _ => rfl⟩

variable (A B : FinTM2) (e : A.Γ A.k₁ ≃ B.Γ B.k₀)

private def slot (k : B.K) : Σ i, B.Γ k ≃ Letters A B i :=
  if h : k = B.k₀ then ⟨.inl A.k₁, h.symm ▸ e.symm⟩ else ⟨.inr k, .refl _⟩

private def rightPhase : Phase B (Letters A B) (A.Λ ⊕ B.Λ) (A.σ × B.σ) :=
  ⟨fun k => (slot A B e k).1, fun i j => by simp only [slot]; split_ifs <;> simp [*],
    fun k => (slot A B e k).2, .inr, none, (A.initialState, ·), Prod.snd, fun _ => rfl⟩

private def combined : FinTM2 :=
  letI := A.kFin
  letI := B.kFin
  letI := A.ΛFin
  letI := B.ΛFin
  letI := A.σFin
  letI := B.σFin
  letI := A.Γk₀Fin
  ⟨.inl A.k₀, (rightPhase A B e).key B.k₁, Letters A B, A.Λ ⊕ B.Λ, .inl A.main, A.σ × B.σ,
    (A.initialState, B.initialState), Sum.elim (fun l => (leftPhase A B).compile (A.m l))
      fun l => (rightPhase A B e).compile (B.m l)⟩

private theorem startEq (s : List (A.Γ A.k₀)) :
    (leftPhase A B).liftCfg (initList A s) = initList (combined A B e) s :=
  congrArg (Cfg.mk _ _) (((leftPhase A B).one _ _).trans (congrArg (single _) (List.map_id s)))

private theorem bridgeEq (s : List (A.Γ A.k₁)) :
    (leftPhase A B).liftCfg (haltList A s) =
      (rightPhase A B e).liftCfg (initList B (s.map e)) := by
  have h : slot A B e B.k₀ = ⟨.inl A.k₁, e.symm⟩ := dif_pos rfl
  refine congrArg (Cfg.mk _ _) (((leftPhase A B).one _ _).trans
    (.trans ?_ ((rightPhase A B e).one _ _).symm))
  show single (D := Letters A B) _ _ =
    single (slot A B e B.k₀).1 ((s.map e).map (slot A B e B.k₀).2)
  rw [h]
  exact congrArg _ ((List.map_id s).trans (by simp))

private theorem finishEq (s : List (B.Γ B.k₁)) :
    (rightPhase A B e).liftCfg (haltList B s) =
      haltList (combined A B e) (s.map ((rightPhase A B e).code B.k₁)) :=
  congrArg (Cfg.mk _ _) ((rightPhase A B e).one _ _)

-- The second time bound is evaluated at an upper bound for the length of the
-- intermediate word. All coefficients are natural numbers.
private theorem compose {α β γ X₁ X₂ X₃ : Type} {ea : α → List X₁} {eb : β → List X₂}
    {ec : γ → List X₃} {f : α → β} {g : β → γ}
    (hf : TM2ComputableInPolyTime ea eb f) (hg : TM2ComputableInPolyTime eb ec g) :
    Nonempty (TM2ComputableInPolyTime ea ec (g ∘ f)) := by
  let e := hf.outputAlphabet.trans hg.inputAlphabet.symm
  refine ⟨⟨⟨combined hf.tm hg.tm e, hf.inputAlphabet,
    ((rightPhase hf.tm hg.tm e).code hg.tm.k₁).symm.trans hg.outputAlphabet⟩,
    hg.time.comp (X + C (rate hf.tm) * hf.time) + hf.time, fun a => ?_⟩⟩
  let t₁ := hf.outputsFun a
  let t₂ := hg.outputsFun (f a)
  refine ⟨⟨t₂.steps + t₁.steps, ?_⟩, ?_⟩
  · have h := (leftPhase hf.tm hg.tm).simulate (combined hf.tm hg.tm e).m (fun _ => rfl)
      t₁.evals_in_steps
    have j := (rightPhase hf.tm hg.tm e).simulate (combined hf.tm hg.tm e).m (fun _ => rfl)
      t₂.evals_in_steps
    rw [startEq _ _ e, bridgeEq _ _ e] at h
    erw [finishEq _ _ e, List.map_map] at j
    simp [e, Function.comp_def] at h
    exact (iterate_add_apply _ _ _ _).trans ((congrArg _ h).trans j)
  · simp [eval_comp]
    refine Nat.add_le_add (t₂.steps_le_m.trans ?_) t₁.steps_le_m
    rw [eval_eq_sum_range, eval_eq_sum_range]
    gcongr
    have b := boundRun hf.tm hf.tm.k₁ t₁.evals_in_steps
    simp [haltList] at b
    exact b.trans (Nat.add_le_add ((singleLe _ _ _).trans (by simp))
      (Nat.mul_le_mul_left _ t₁.steps_le_m))

end

end BeltwayComp

theorem OMA.solution : OMA.R_beltway_ring_distances_polynomial_time_R1.H2 := by
  constructor <;> rintro f g ⟨hf⟩ ⟨hg⟩ <;> exact BeltwayComp.compose hf hg
