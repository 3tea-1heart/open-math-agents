import FormalConjectures.ErdosProblems.«78»

/-!
构造思路参考 Chattopadhyay–Zuckerman 的双源提取方法和
Ben-Aroya–Doron–Ta-Shma 的采样与多数表决方法。
基础 TM2 闭包与二进制运算证明、中心二项式系数引理沿用
open-math-agents 的 Erdos78.erdos_78.variants.strongly_explicit.R1.H1.R2.H2。
-/
-- ===== part: H3 =====
section
/- Polynomial-time computable functions (FinTM2 model) are closed under pairing, composition
and precomposition with the first projection; the machines are built by hand. -/

open ComplexityTheory
open Turing Computability

namespace Erdos78Pair

/- Reachability of a configuration within a step budget, as a Prop. -/

def RIn {σ : Type} (f : σ → Option σ) (a : σ) (b : Option σ) (m : ℕ) : Prop :=
  ∃ n ≤ m, (flip bind f)^[n] (some a) = b

lemma RIn.single {σ : Type} {f : σ → Option σ} {a b : σ} (h : f a = some b) :
    RIn f a (some b) 1 :=
  ⟨1, le_rfl, h⟩

lemma RIn.trans {σ : Type} {f : σ → Option σ} {a b : σ} {c : Option σ} {m₁ m₂ : ℕ}
    (h₁ : RIn f a (some b) m₁) (h₂ : RIn f b c m₂) : RIn f a c (m₁ + m₂) := by
  obtain ⟨n₁, hn₁, e₁⟩ := h₁
  obtain ⟨n₂, hn₂, e₂⟩ := h₂
  refine ⟨n₂ + n₁, by omega, ?_⟩
  rw [Function.iterate_add_apply, e₁, e₂]

lemma RIn.mono {σ : Type} {f : σ → Option σ} {a : σ} {b : Option σ} {m m' : ℕ}
    (h : RIn f a b m) (hm : m ≤ m') : RIn f a b m' := by
  obtain ⟨n, hn, e⟩ := h
  exact ⟨n, hn.trans hm, e⟩

lemma eval_mono (q : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) : q.eval a ≤ q.eval b := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => simp only [Polynomial.eval_add]; exact Nat.add_le_add hp hq
  | monomial n c =>
    simp only [Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)

lemma iterate_none {σ : Type} (f : σ → Option σ) (n : ℕ) :
    (flip bind f)^[n] none = none := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply]; exact ih

/- Growth of stacks: one step pushes at most a bounded number of symbols. -/

def pushCount {K : Type} {Γ : K → Type} {Λ σ : Type} : TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => pushCount q + 1
  | .peek _ _ q => pushCount q
  | .pop _ _ q => pushCount q
  | .load _ q => pushCount q
  | .branch _ q₁ q₂ => pushCount q₁ + pushCount q₂
  | .goto _ => 0
  | .halt => 0

lemma stepAux_len {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) (k : K) :
    ((TM2.stepAux q v S).stk k).length ≤ (S k).length + pushCount q := by
  induction q generalizing v S with
  | push k' f q ih =>
    simp only [TM2.stepAux, pushCount]
    refine (ih _ _).trans ?_
    by_cases h : k = k'
    · subst h
      simp only [Function.update_self, List.length_cons]
      omega
    · rw [Function.update_of_ne h]
      omega
  | peek k' f q ih =>
    simp only [TM2.stepAux, pushCount]
    exact ih _ _
  | pop k' f q ih =>
    simp only [TM2.stepAux, pushCount]
    refine (ih _ _).trans ?_
    by_cases h : k = k'
    · subst h
      simp only [Function.update_self, List.length_tail]
      omega
    · rw [Function.update_of_ne h]
  | load a q ih =>
    simp only [TM2.stepAux, pushCount]
    exact ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [TM2.stepAux, pushCount]
    cases f v
    · exact (ih₂ v S).trans (by omega)
    · exact (ih₁ v S).trans (by omega)
  | goto f => simp [TM2.stepAux, pushCount]
  | halt => simp [TM2.stepAux, pushCount]

lemma exists_pushBound (M : FinTM2) : ∃ B : ℕ, ∀ l, pushCount (M.m l) ≤ B := by
  let _ : Fintype M.Λ := M.ΛFin
  exact ⟨Finset.univ.sup (fun l => pushCount (M.m l)),
    fun l => Finset.le_sup (f := fun l => pushCount (M.m l)) (Finset.mem_univ l)⟩

lemma step_len (M : FinTM2) {B : ℕ} (hB : ∀ l, pushCount (M.m l) ≤ B)
    {c c' : TM2.Cfg M.Γ M.Λ M.σ} (h : M.step c = some c') (k : M.K) :
    (c'.stk k).length ≤ (c.stk k).length + B := by
  rcases c with ⟨_ | l, v, S⟩
  · exact absurd h (by simp [FinTM2.step, TM2.step])
  · have h' : some (TM2.stepAux (M.m l) v S) = some c' := h
    injection h' with h'
    subst h'
    exact (stepAux_len (M.m l) v S k).trans (Nat.add_le_add_left (hB l) _)

lemma iterate_len (M : FinTM2) {B : ℕ} (hB : ∀ l, pushCount (M.m l) ≤ B) (n : ℕ)
    (c c' : TM2.Cfg M.Γ M.Λ M.σ) (h : (flip bind M.step)^[n] (some c) = some c') (k : M.K) :
    (c'.stk k).length ≤ (c.stk k).length + n * B := by
  induction n generalizing c with
  | zero =>
    have h' : some c = some c' := h
    injection h' with h'
    subst h'
    simp
  | succ n ih =>
    rw [Function.iterate_succ_apply] at h
    change (flip bind M.step)^[n] (M.step c) = some c' at h
    cases hs : M.step c with
    | none =>
      rw [hs, iterate_none] at h
      exact absurd h (by simp)
    | some c₁ =>
      rw [hs] at h
      have h1 := ih c₁ h
      have h2 := step_len M hB hs k
      rw [Nat.succ_mul]
      omega

lemma initList_stk_len (M : FinTM2) (s : List (M.Γ M.k₀)) (k : M.K) :
    ((initList M s).stk k).length ≤ s.length := by
  by_cases h : k = M.k₀
  · subst h
    simp [initList]
  · simp [initList, h]

lemma haltList_stk_self (M : FinTM2) (s : List (M.Γ M.k₁)) :
    (haltList M s).stk M.k₁ = s := by
  simp [haltList]

lemma haltList_stk_update (M : FinTM2) (s : List (M.Γ M.k₁)) :
    Function.update (haltList M s).stk M.k₁ [] = fun _ => [] := by
  funext k
  by_cases h : k = M.k₁
  · subst h
    simp
  · simp [haltList, h]

lemma out_len (M : FinTM2) {B : ℕ} (hB : ∀ l, pushCount (M.m l) ≤ B)
    {s : List (M.Γ M.k₀)} {out : List (M.Γ M.k₁)} {T : ℕ}
    (h : TM2OutputsInTime M s (some out) T) : out.length ≤ s.length + T * B := by
  obtain ⟨⟨n, hn⟩, hle⟩ := h
  have h1 := iterate_len M hB n (initList M s) (haltList M out) hn M.k₁
  rw [haltList_stk_self] at h1
  have h2 := initList_stk_len M s M.k₁
  have h3 : n * B ≤ T * B := Nat.mul_le_mul_right B hle
  omega

lemma initList_stk (M : FinTM2) (s : List (M.Γ M.k₀)) :
    (initList M s).stk = Function.update (fun _ => []) M.k₀ s := by
  funext k
  by_cases h : k = M.k₀
  · subst h
    simp [initList]
  · simp [initList, h]

lemma haltList_stk (M : FinTM2) (s : List (M.Γ M.k₁)) :
    (haltList M s).stk = Function.update (fun _ => []) M.k₁ s := by
  funext k
  by_cases h : k = M.k₁
  · subst h
    simp [haltList]
  · simp [haltList, h]

lemma initList_eq (M : FinTM2) (s : List (M.Γ M.k₀)) :
    (⟨some M.main, M.initialState, Function.update (fun _ => []) M.k₀ s⟩ :
      TM2.Cfg M.Γ M.Λ M.σ) = initList M s := by
  have : initList M s = ⟨some M.main, M.initialState, (initList M s).stk⟩ := rfl
  rw [this, initList_stk]

lemma foldl_delimit {Γ : Type} (e : Bool → Γ) (s t : List Bool) :
    s.reverse.foldl (fun acc b => e true :: e b :: acc) (e false :: t.map e) =
      (BitstringEncoding.delimit s ++ t).map e := by
  induction s with
  | nil => rfl
  | cons b s ih => simp [List.foldl_append, BitstringEncoding.delimit, ih]

/- The pairing machine. Stacks: inl false is the input stack, inl true a scratch stack,
then the stacks of M and the stacks of N. The output stack is the output stack of N. -/

namespace Pr

inductive Ph
  | a
  | b
  | c
  | d
  deriving DecidableEq

instance : Fintype Ph :=
  ⟨{Ph.a, Ph.b, Ph.c, Ph.d}, by intro x; cases x <;> simp⟩

variable (M N : FinTM2) (eMi : M.Γ M.k₀ ≃ Bool) (eMo : M.Γ M.k₁ ≃ Bool)
  (eNi : N.Γ N.k₀ ≃ Bool) (eNo : N.Γ N.k₁ ≃ Bool)

abbrev PK : Type := Bool ⊕ (M.K ⊕ N.K)

abbrev PL : Type := M.Λ ⊕ (N.Λ ⊕ Ph)

abbrev PV : Type := M.σ × N.σ × Option Bool

abbrev PG : PK M N → Type := fun k =>
  Sum.casesOn (motive := fun _ => Type) k (fun _ => Bool)
    (fun k' => Sum.casesOn (motive := fun _ => Type) k' M.Γ N.Γ)

def pliftM : TM2.Stmt M.Γ M.Λ M.σ → TM2.Stmt (PG M N) (PL M N) (PV M N)
  | .push k f q => .push (Sum.inr (Sum.inl k)) (fun v => f v.1) (pliftM q)
  | .peek k f q => .peek (Sum.inr (Sum.inl k)) (fun v o => (f v.1 o, v.2)) (pliftM q)
  | .pop k f q => .pop (Sum.inr (Sum.inl k)) (fun v o => (f v.1 o, v.2)) (pliftM q)
  | .load a q => .load (fun v => (a v.1, v.2)) (pliftM q)
  | .branch f q₁ q₂ => .branch (fun v => f v.1) (pliftM q₁) (pliftM q₂)
  | .goto f => .goto (fun v => Sum.inl (f v.1))
  | .halt => .goto (fun _ => Sum.inr (Sum.inl N.main))

def pliftN : TM2.Stmt N.Γ N.Λ N.σ → TM2.Stmt (PG M N) (PL M N) (PV M N)
  | .push k f q => .push (Sum.inr (Sum.inr k)) (fun v => f v.2.1) (pliftN q)
  | .peek k f q => .peek (Sum.inr (Sum.inr k)) (fun v o => (v.1, f v.2.1 o, v.2.2)) (pliftN q)
  | .pop k f q => .pop (Sum.inr (Sum.inr k)) (fun v o => (v.1, f v.2.1 o, v.2.2)) (pliftN q)
  | .load a q => .load (fun v => (v.1, a v.2.1, v.2.2)) (pliftN q)
  | .branch f q₁ q₂ => .branch (fun v => f v.2.1) (pliftN q₁) (pliftN q₂)
  | .goto f => .goto (fun v => Sum.inr (Sum.inl (f v.2.1)))
  | .halt => .goto (fun _ => Sum.inr (Sum.inr Ph.c))

def pprog : PL M N → TM2.Stmt (PG M N) (PL M N) (PV M N)
  | Sum.inl l => pliftM M N (M.m l)
  | Sum.inr (Sum.inl l) => pliftN M N (N.m l)
  | Sum.inr (Sum.inr Ph.a) =>
    .pop (Sum.inl false) (fun v (o : Option Bool) => (v.1, v.2.1, o)) <|
      .branch (fun v => v.2.2.isSome)
        (.push (Sum.inl true) (fun v => v.2.2.getD false) <|
          .goto fun _ => Sum.inr (Sum.inr Ph.a))
        (.goto fun _ => Sum.inr (Sum.inr Ph.b))
  | Sum.inr (Sum.inr Ph.b) =>
    .pop (Sum.inl true) (fun v (o : Option Bool) => (v.1, v.2.1, o)) <|
      .branch (fun v => v.2.2.isSome)
        (.push (Sum.inr (Sum.inl M.k₀)) (fun v => eMi.symm (v.2.2.getD false)) <|
          .push (Sum.inr (Sum.inr N.k₀)) (fun v => eNi.symm (v.2.2.getD false)) <|
          .goto fun _ => Sum.inr (Sum.inr Ph.b))
        (.goto fun _ => Sum.inl M.main)
  | Sum.inr (Sum.inr Ph.c) =>
    .pop (Sum.inr (Sum.inl M.k₁)) (fun v (o : Option (M.Γ M.k₁)) => (v.1, v.2.1, o.map eMo)) <|
      .branch (fun v => v.2.2.isSome)
        (.push (Sum.inl true) (fun v => v.2.2.getD false) <|
          .goto fun _ => Sum.inr (Sum.inr Ph.c))
        (.push (Sum.inr (Sum.inr N.k₁)) (fun _ => eNo.symm false) <|
          .goto fun _ => Sum.inr (Sum.inr Ph.d))
  | Sum.inr (Sum.inr Ph.d) =>
    .pop (Sum.inl true) (fun v (o : Option Bool) => (v.1, v.2.1, o)) <|
      .branch (fun v => v.2.2.isSome)
        (.push (Sum.inr (Sum.inr N.k₁)) (fun v => eNo.symm (v.2.2.getD false)) <|
          .push (Sum.inr (Sum.inr N.k₁)) (fun _ => eNo.symm true) <|
          .goto fun _ => Sum.inr (Sum.inr Ph.d))
        .halt

def PM : FinTM2 :=
  letI := M.kFin
  letI := N.kFin
  letI := M.ΛFin
  letI := N.ΛFin
  letI := M.σFin
  letI := N.σFin
  { K := PK M N
    k₀ := Sum.inl false
    k₁ := Sum.inr (Sum.inr N.k₁)
    Γ := PG M N
    Λ := PL M N
    main := Sum.inr (Sum.inr Ph.a)
    σ := PV M N
    initialState := (M.initialState, N.initialState, none)
    Γk₀Fin := inferInstanceAs (Fintype Bool)
    m := pprog M N eMi eMo eNi eNo }

def pmk (i z : List Bool) (SM : ∀ k, List (M.Γ k)) (SN : ∀ k, List (N.Γ k)) :
    ∀ k : PK M N, List (PG M N k)
  | Sum.inl false => i
  | Sum.inl true => z
  | Sum.inr (Sum.inl k) => SM k
  | Sum.inr (Sum.inr k) => SN k

def pliftCfgM (SN : ∀ k, List (N.Γ k)) (c : TM2.Cfg M.Γ M.Λ M.σ) :
    TM2.Cfg (PG M N) (PL M N) (PV M N) :=
  ⟨some (c.l.elim (Sum.inr (Sum.inl N.main)) Sum.inl), (c.var, N.initialState, none),
    pmk M N [] [] c.stk SN⟩

def pliftCfgN (SM : ∀ k, List (M.Γ k)) (c : TM2.Cfg N.Γ N.Λ N.σ) :
    TM2.Cfg (PG M N) (PL M N) (PV M N) :=
  ⟨some (c.l.elim (Sum.inr (Sum.inr Ph.c)) (fun l => Sum.inr (Sum.inl l))),
    (M.initialState, c.var, none), pmk M N [] [] SM c.stk⟩

def pcfg (p : Ph) (o : Option Bool) (i z : List Bool) (SM : ∀ k, List (M.Γ k))
    (SN : ∀ k, List (N.Γ k)) : TM2.Cfg (PG M N) (PL M N) (PV M N) :=
  ⟨some (Sum.inr (Sum.inr p)), (M.initialState, N.initialState, o), pmk M N i z SM SN⟩

def pfin (SM : ∀ k, List (M.Γ k)) (SN : ∀ k, List (N.Γ k)) :
    TM2.Cfg (PG M N) (PL M N) (PV M N) :=
  ⟨none, (M.initialState, N.initialState, none), pmk M N [] [] SM SN⟩

variable {M N} {eMi eMo eNi eNo}

lemma pupd_I (i z : List Bool) (i' : List (PG M N (Sum.inl false)))
    (SM : ∀ k, List (M.Γ k)) (SN : ∀ k, List (N.Γ k)) :
    Function.update (pmk M N i z SM SN) (Sum.inl false) i' = pmk M N i' z SM SN := by
  funext k
  rcases k with (_ | _) | k | k <;> simp [Function.update, pmk]

lemma pupd_Z (i z : List Bool) (z' : List (PG M N (Sum.inl true)))
    (SM : ∀ k, List (M.Γ k)) (SN : ∀ k, List (N.Γ k)) :
    Function.update (pmk M N i z SM SN) (Sum.inl true) z' = pmk M N i z' SM SN := by
  funext k
  rcases k with (_ | _) | k | k <;> simp [Function.update, pmk]

lemma pupd_M (i z : List Bool) (SM : ∀ k, List (M.Γ k)) (SN : ∀ k, List (N.Γ k)) (k : M.K)
    (v : List (PG M N (Sum.inr (Sum.inl k)))) :
    Function.update (pmk M N i z SM SN) (Sum.inr (Sum.inl k)) v =
      pmk M N i z (Function.update SM k v) SN := by
  funext k'
  rcases k' with (_ | _) | k' | k'
  · simp [Function.update, pmk]
  · simp [Function.update, pmk]
  · by_cases h : k' = k
    · subst h
      simp [Function.update, pmk]
    · simp [Function.update, pmk, h]
  · simp [Function.update, pmk]

lemma pupd_N (i z : List Bool) (SM : ∀ k, List (M.Γ k)) (SN : ∀ k, List (N.Γ k)) (k : N.K)
    (v : List (PG M N (Sum.inr (Sum.inr k)))) :
    Function.update (pmk M N i z SM SN) (Sum.inr (Sum.inr k)) v =
      pmk M N i z SM (Function.update SN k v) := by
  funext k'
  rcases k' with (_ | _) | k' | k'
  · simp [Function.update, pmk]
  · simp [Function.update, pmk]
  · simp [Function.update, pmk]
  · by_cases h : k' = k
    · subst h
      simp [Function.update, pmk]
    · simp [Function.update, pmk, h]

/- Simulation of the two machines inside the pairing machine. -/

lemma pstepAux_liftM (SN : ∀ k, List (N.Γ k)) (q : TM2.Stmt M.Γ M.Λ M.σ) (v : M.σ)
    (S : ∀ k, List (M.Γ k)) :
    TM2.stepAux (pliftM M N q) (v, N.initialState, none) (pmk M N [] [] S SN) =
      pliftCfgM M N SN (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push k f q ih =>
    simp only [pliftM, TM2.stepAux]
    rw [pupd_M]
    exact ih _ _
  | peek k f q ih =>
    simp only [pliftM, TM2.stepAux]
    exact ih _ _
  | pop k f q ih =>
    simp only [pliftM, TM2.stepAux]
    rw [pupd_M]
    exact ih _ _
  | load a q ih =>
    simp only [pliftM, TM2.stepAux]
    exact ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [pliftM, TM2.stepAux, ih₁, ih₂]
    cases f v <;> rfl
  | goto f => rfl
  | halt => rfl

lemma pstep_liftM (SN : ∀ k, List (N.Γ k)) {c c' : TM2.Cfg M.Γ M.Λ M.σ}
    (h : M.step c = some c') :
    (PM M N eMi eMo eNi eNo).step (pliftCfgM M N SN c) = some (pliftCfgM M N SN c') := by
  rcases c with ⟨_ | l, v, S⟩
  · exact absurd h (by simp [FinTM2.step, TM2.step])
  · have h' : some (TM2.stepAux (M.m l) v S) = some c' := h
    injection h' with h'
    subst h'
    show some (TM2.stepAux (pliftM M N (M.m l)) (v, N.initialState, none)
      (pmk M N [] [] S SN)) = _
    exact congrArg some (pstepAux_liftM SN (M.m l) v S)

lemma piterate_liftM (SN : ∀ k, List (N.Γ k)) (n : ℕ) (c c' : TM2.Cfg M.Γ M.Λ M.σ)
    (h : (flip bind M.step)^[n] (some c) = some c') :
    (flip bind (PM M N eMi eMo eNi eNo).step)^[n] (some (pliftCfgM M N SN c)) =
      some (pliftCfgM M N SN c') := by
  induction n generalizing c with
  | zero =>
    have h' : some c = some c' := h
    injection h' with h'
    subst h'
    rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply] at h ⊢
    change (flip bind M.step)^[n] (M.step c) = some c' at h
    change (flip bind (PM M N eMi eMo eNi eNo).step)^[n]
      ((PM M N eMi eMo eNi eNo).step (pliftCfgM M N SN c)) = _
    cases hs : M.step c with
    | none =>
      rw [hs, iterate_none] at h
      exact absurd h (by simp)
    | some c₁ =>
      rw [hs] at h
      rw [pstep_liftM SN hs]
      exact ih c₁ h

lemma pstepAux_liftN (SM : ∀ k, List (M.Γ k)) (q : TM2.Stmt N.Γ N.Λ N.σ) (v : N.σ)
    (S : ∀ k, List (N.Γ k)) :
    TM2.stepAux (pliftN M N q) (M.initialState, v, none) (pmk M N [] [] SM S) =
      pliftCfgN M N SM (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push k f q ih =>
    simp only [pliftN, TM2.stepAux]
    rw [pupd_N]
    exact ih _ _
  | peek k f q ih =>
    simp only [pliftN, TM2.stepAux]
    exact ih _ _
  | pop k f q ih =>
    simp only [pliftN, TM2.stepAux]
    rw [pupd_N]
    exact ih _ _
  | load a q ih =>
    simp only [pliftN, TM2.stepAux]
    exact ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [pliftN, TM2.stepAux, ih₁, ih₂]
    cases f v <;> rfl
  | goto f => rfl
  | halt => rfl

lemma pstep_liftN (SM : ∀ k, List (M.Γ k)) {c c' : TM2.Cfg N.Γ N.Λ N.σ}
    (h : N.step c = some c') :
    (PM M N eMi eMo eNi eNo).step (pliftCfgN M N SM c) = some (pliftCfgN M N SM c') := by
  rcases c with ⟨_ | l, v, S⟩
  · exact absurd h (by simp [FinTM2.step, TM2.step])
  · have h' : some (TM2.stepAux (N.m l) v S) = some c' := h
    injection h' with h'
    subst h'
    show some (TM2.stepAux (pliftN M N (N.m l)) (M.initialState, v, none)
      (pmk M N [] [] SM S)) = _
    exact congrArg some (pstepAux_liftN SM (N.m l) v S)

lemma piterate_liftN (SM : ∀ k, List (M.Γ k)) (n : ℕ) (c c' : TM2.Cfg N.Γ N.Λ N.σ)
    (h : (flip bind N.step)^[n] (some c) = some c') :
    (flip bind (PM M N eMi eMo eNi eNo).step)^[n] (some (pliftCfgN M N SM c)) =
      some (pliftCfgN M N SM c') := by
  induction n generalizing c with
  | zero =>
    have h' : some c = some c' := h
    injection h' with h'
    subst h'
    rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply] at h ⊢
    change (flip bind N.step)^[n] (N.step c) = some c' at h
    change (flip bind (PM M N eMi eMo eNi eNo).step)^[n]
      ((PM M N eMi eMo eNi eNo).step (pliftCfgN M N SM c)) = _
    cases hs : N.step c with
    | none =>
      rw [hs, iterate_none] at h
      exact absurd h (by simp)
    | some c₁ =>
      rw [hs] at h
      rw [pstep_liftN SM hs]
      exact ih c₁ h

lemma prun_M (SN : ∀ k, List (N.Γ k)) {s : List (M.Γ M.k₀)} {out : List (M.Γ M.k₁)} {T : ℕ}
    (h : TM2OutputsInTime M s (some out) T) :
    RIn (PM M N eMi eMo eNi eNo).step (pliftCfgM M N SN (initList M s))
      (some (pliftCfgM M N SN (haltList M out))) T := by
  obtain ⟨⟨n, hn⟩, hle⟩ := h
  exact ⟨n, hle, piterate_liftM SN n (initList M s) (haltList M out) hn⟩

lemma prun_N (SM : ∀ k, List (M.Γ k)) {s : List (N.Γ N.k₀)} {out : List (N.Γ N.k₁)} {T : ℕ}
    (h : TM2OutputsInTime N s (some out) T) :
    RIn (PM M N eMi eMo eNi eNo).step (pliftCfgN M N SM (initList N s))
      (some (pliftCfgN M N SM (haltList N out))) T := by
  obtain ⟨⟨n, hn⟩, hle⟩ := h
  exact ⟨n, hle, piterate_liftN SM n (initList N s) (haltList N out) hn⟩

/- One step of each phase. -/

lemma pstep_a_cons (o : Option Bool) (c : Bool) (i z : List Bool)
    (SM : ∀ k, List (M.Γ k)) (SN : ∀ k, List (N.Γ k)) :
    (PM M N eMi eMo eNi eNo).step (pcfg M N Ph.a o (c :: i) z SM SN) =
      some (pcfg M N Ph.a (some c) i (c :: z) SM SN) := by
  show some (TM2.stepAux (pprog M N eMi eMo eNi eNo (Sum.inr (Sum.inr Ph.a)))
    (M.initialState, N.initialState, o) (pmk M N (c :: i) z SM SN)) = _
  simp [pprog, TM2.stepAux, pmk, pupd_I, pupd_Z, pcfg]

lemma pstep_a_nil (o : Option Bool) (z : List Bool)
    (SM : ∀ k, List (M.Γ k)) (SN : ∀ k, List (N.Γ k)) :
    (PM M N eMi eMo eNi eNo).step (pcfg M N Ph.a o [] z SM SN) =
      some (pcfg M N Ph.b none [] z SM SN) := by
  show some (TM2.stepAux (pprog M N eMi eMo eNi eNo (Sum.inr (Sum.inr Ph.a)))
    (M.initialState, N.initialState, o) (pmk M N [] z SM SN)) = _
  simp [pprog, TM2.stepAux, pmk, pupd_I, pupd_Z, pcfg]

lemma pstep_b_cons (o : Option Bool) (c : Bool) (z : List Bool)
    (SM : ∀ k, List (M.Γ k)) (SN : ∀ k, List (N.Γ k)) :
    (PM M N eMi eMo eNi eNo).step (pcfg M N Ph.b o [] (c :: z) SM SN) =
      some (pcfg M N Ph.b (some c) [] z (Function.update SM M.k₀ (eMi.symm c :: SM M.k₀))
        (Function.update SN N.k₀ (eNi.symm c :: SN N.k₀))) := by
  show some (TM2.stepAux (pprog M N eMi eMo eNi eNo (Sum.inr (Sum.inr Ph.b)))
    (M.initialState, N.initialState, o) (pmk M N [] (c :: z) SM SN)) = _
  simp [pprog, TM2.stepAux, pmk, pupd_Z, pupd_M, pupd_N, pcfg]

lemma pstep_b_nil (o : Option Bool)
    (SM : ∀ k, List (M.Γ k)) (SN : ∀ k, List (N.Γ k)) :
    (PM M N eMi eMo eNi eNo).step (pcfg M N Ph.b o [] [] SM SN) =
      some (pliftCfgM M N SN ⟨some M.main, M.initialState, SM⟩) := by
  show some (TM2.stepAux (pprog M N eMi eMo eNi eNo (Sum.inr (Sum.inr Ph.b)))
    (M.initialState, N.initialState, o) (pmk M N [] [] SM SN)) = _
  simp [pprog, TM2.stepAux, pmk, pupd_Z, pupd_M, pupd_N, pliftCfgM]

lemma pstep_c_cons (o : Option Bool) (c : M.Γ M.k₁) (s : List (M.Γ M.k₁)) (z : List Bool)
    (SM : ∀ k, List (M.Γ k)) (SN : ∀ k, List (N.Γ k)) (h : SM M.k₁ = c :: s) :
    (PM M N eMi eMo eNi eNo).step (pcfg M N Ph.c o [] z SM SN) =
      some (pcfg M N Ph.c (some (eMo c)) [] (eMo c :: z) (Function.update SM M.k₁ s) SN) := by
  show some (TM2.stepAux (pprog M N eMi eMo eNi eNo (Sum.inr (Sum.inr Ph.c)))
    (M.initialState, N.initialState, o) (pmk M N [] z SM SN)) = _
  simp [pprog, TM2.stepAux, pmk, pupd_Z, pupd_M, pupd_N, pcfg, h]

lemma pstep_c_nil (o : Option Bool) (z : List Bool)
    (SM : ∀ k, List (M.Γ k)) (SN : ∀ k, List (N.Γ k)) (h : SM M.k₁ = []) :
    (PM M N eMi eMo eNi eNo).step (pcfg M N Ph.c o [] z SM SN) =
      some (pcfg M N Ph.d none [] z (Function.update SM M.k₁ [])
        (Function.update SN N.k₁ (eNo.symm false :: SN N.k₁))) := by
  show some (TM2.stepAux (pprog M N eMi eMo eNi eNo (Sum.inr (Sum.inr Ph.c)))
    (M.initialState, N.initialState, o) (pmk M N [] z SM SN)) = _
  simp [pprog, TM2.stepAux, pmk, pupd_Z, pupd_M, pupd_N, pcfg, h]

lemma pstep_d_cons (o : Option Bool) (c : Bool) (z : List Bool)
    (SM : ∀ k, List (M.Γ k)) (SN : ∀ k, List (N.Γ k)) :
    (PM M N eMi eMo eNi eNo).step (pcfg M N Ph.d o [] (c :: z) SM SN) =
      some (pcfg M N Ph.d (some c) [] z SM
        (Function.update SN N.k₁ (eNo.symm true :: eNo.symm c :: SN N.k₁))) := by
  show some (TM2.stepAux (pprog M N eMi eMo eNi eNo (Sum.inr (Sum.inr Ph.d)))
    (M.initialState, N.initialState, o) (pmk M N [] (c :: z) SM SN)) = _
  simp [pprog, TM2.stepAux, pmk, pupd_Z, pupd_N, pcfg]

lemma pstep_d_nil (o : Option Bool)
    (SM : ∀ k, List (M.Γ k)) (SN : ∀ k, List (N.Γ k)) :
    (PM M N eMi eMo eNi eNo).step (pcfg M N Ph.d o [] [] SM SN) =
      some (pfin M N SM SN) := by
  show some (TM2.stepAux (pprog M N eMi eMo eNi eNo (Sum.inr (Sum.inr Ph.d)))
    (M.initialState, N.initialState, o) (pmk M N [] [] SM SN)) = _
  simp [pprog, TM2.stepAux, pmk, pupd_Z, pupd_N, pfin]

/- The four phases. -/

lemma prun_a (i : List Bool) (o : Option Bool) (z : List Bool)
    (SM : ∀ k, List (M.Γ k)) (SN : ∀ k, List (N.Γ k)) :
    RIn (PM M N eMi eMo eNi eNo).step (pcfg M N Ph.a o i z SM SN)
      (some (pcfg M N Ph.b none [] (i.reverse ++ z) SM SN)) (i.length + 1) := by
  induction i generalizing o z with
  | nil => exact RIn.single (pstep_a_nil o z SM SN)
  | cons c i ih =>
    have h1 : RIn (PM M N eMi eMo eNi eNo).step _ _ 1 :=
      RIn.single (pstep_a_cons o c i z SM SN)
    have := RIn.trans h1 (ih (some c) (c :: z))
    simpa [List.reverse_cons, List.append_assoc, Nat.add_comm] using this

lemma prun_b (z : List Bool) (o : Option Bool)
    (SM : ∀ k, List (M.Γ k)) (SN : ∀ k, List (N.Γ k)) :
    RIn (PM M N eMi eMo eNi eNo).step (pcfg M N Ph.b o [] z SM SN)
      (some (pliftCfgM M N
        (Function.update SN N.k₀ ((z.map eNi.symm).reverse ++ SN N.k₀))
        ⟨some M.main, M.initialState,
          Function.update SM M.k₀ ((z.map eMi.symm).reverse ++ SM M.k₀)⟩))
      (z.length + 1) := by
  induction z generalizing o SM SN with
  | nil =>
    simp only [List.map_nil, List.reverse_nil, List.nil_append, Function.update_eq_self]
    exact RIn.single (pstep_b_nil o SM SN)
  | cons c z ih =>
    have h1 : RIn (PM M N eMi eMo eNi eNo).step _ _ 1 :=
      RIn.single (pstep_b_cons o c z SM SN)
    have := RIn.trans h1 (ih (some c) _ _)
    simp only [Function.update_self, Function.update_idem] at this
    simpa [List.reverse_cons, List.append_assoc, Nat.add_comm] using this

lemma prun_c (s : List (M.Γ M.k₁)) (o : Option Bool) (z : List Bool)
    (SM : ∀ k, List (M.Γ k)) (SN : ∀ k, List (N.Γ k)) (h : SM M.k₁ = s) :
    RIn (PM M N eMi eMo eNi eNo).step (pcfg M N Ph.c o [] z SM SN)
      (some (pcfg M N Ph.d none [] ((s.map eMo).reverse ++ z) (Function.update SM M.k₁ [])
        (Function.update SN N.k₁ (eNo.symm false :: SN N.k₁)))) (s.length + 1) := by
  induction s generalizing o z SM with
  | nil => exact RIn.single (pstep_c_nil o z SM SN h)
  | cons c s ih =>
    have h1 : RIn (PM M N eMi eMo eNi eNo).step _ _ 1 :=
      RIn.single (pstep_c_cons o c s z SM SN h)
    have h2 := ih (some (eMo c)) (eMo c :: z) (Function.update SM M.k₁ s)
      (Function.update_self _ _ _)
    have := RIn.trans h1 h2
    simp only [Function.update_idem] at this
    simpa [List.reverse_cons, List.append_assoc, Nat.add_comm] using this

lemma prun_d (z : List Bool) (o : Option Bool)
    (SM : ∀ k, List (M.Γ k)) (SN : ∀ k, List (N.Γ k)) :
    RIn (PM M N eMi eMo eNi eNo).step (pcfg M N Ph.d o [] z SM SN)
      (some (pfin M N SM (Function.update SN N.k₁
        (z.foldl (fun acc b => eNo.symm true :: eNo.symm b :: acc) (SN N.k₁)))))
      (z.length + 1) := by
  induction z generalizing o SN with
  | nil =>
    simp only [List.foldl_nil, Function.update_eq_self]
    exact RIn.single (pstep_d_nil o SM SN)
  | cons c z ih =>
    have h1 : RIn (PM M N eMi eMo eNi eNo).step _ _ 1 :=
      RIn.single (pstep_d_cons o c z SM SN)
    have := RIn.trans h1 (ih (some c) _)
    simp only [Function.update_self, Function.update_idem] at this
    simpa [Nat.add_comm] using this

/- Initial and final configurations. -/

lemma pinitList (x : List Bool) :
    initList (PM M N eMi eMo eNi eNo) x =
      pcfg M N Ph.a none x [] (fun _ => []) (fun _ => []) := by
  simp only [initList, pcfg]
  congr 1
  funext k
  rcases k with (_ | _) | k | k <;> rfl

lemma phaltList (w : List (N.Γ N.k₁)) :
    pfin M N (fun _ => []) (Function.update (fun _ => []) N.k₁ w) =
      haltList (PM M N eMi eMo eNi eNo) w := by
  simp only [pfin, haltList]
  congr 1
  funext k
  rcases k with (_ | _) | k | k
  · rfl
  · rfl
  · rfl
  · by_cases h : k = N.k₁
    · subst h
      simp [pmk]
      split
      · rfl
      · rename_i hne
        exact absurd rfl hne
    · simp [pmk, h]
      split
      · rename_i heq
        exact absurd (Sum.inr_injective (Sum.inr_injective
          (heq : (Sum.inr (Sum.inr k) : PK M N) = Sum.inr (Sum.inr N.k₁)))) h
      · rfl

/-- The pairing machine: on input x it runs M and N on x and outputs the delimited output of M
followed by the output of N. -/
lemma pair_run {x s t : List Bool} {T₁ T₂ : ℕ}
    (h₁ : TM2OutputsInTime M (List.map eMi.symm x) (some (List.map eMo.symm s)) T₁)
    (h₂ : TM2OutputsInTime N (List.map eNi.symm x) (some (List.map eNo.symm t)) T₂) :
    RIn (PM M N eMi eMo eNi eNo).step (initList (PM M N eMi eMo eNi eNo) x)
      (some (haltList (PM M N eMi eMo eNi eNo)
        (List.map eNo.symm (BitstringEncoding.delimit s ++ t))))
      ((x.length + 1) + (x.length + 1) + T₁ + T₂ + (s.length + 1) + (s.length + 1)) := by
  rw [pinitList]
  have a1 := prun_a (eMi := eMi) (eMo := eMo) (eNi := eNi) (eNo := eNo) x none []
    (fun _ => []) (fun _ => [])
  have a2 : RIn (PM M N eMi eMo eNi eNo).step
      (pcfg M N Ph.b none [] (x.reverse ++ []) (fun _ => []) (fun _ => []))
      (some (pliftCfgM M N (initList N (List.map eNi.symm x)).stk
        (initList M (List.map eMi.symm x)))) (x.length + 1) := by
    have := prun_b (eMi := eMi) (eMo := eMo) (eNi := eNi) (eNo := eNo) (x.reverse ++ []) none
      (fun _ => []) (fun _ => [])
    have e1 : (List.map eMi.symm (x.reverse ++ [])).reverse ++ [] = List.map eMi.symm x := by
      simp [List.map_reverse]
    have e2 : (List.map eNi.symm (x.reverse ++ [])).reverse ++ [] = List.map eNi.symm x := by
      simp [List.map_reverse]
    have e3 : (x.reverse ++ []).length = x.length := by simp
    rw [e1, e2, e3, initList_eq, ← initList_stk] at this
    exact this
  have a3 := prun_M (eMi := eMi) (eMo := eMo) (eNi := eNi) (eNo := eNo)
    (initList N (List.map eNi.symm x)).stk h₁
  have a4 : RIn (PM M N eMi eMo eNi eNo).step
      (pliftCfgM M N (initList N (List.map eNi.symm x)).stk (haltList M (List.map eMo.symm s)))
      (some (pcfg M N Ph.c none [] [] (haltList M (List.map eMo.symm s)).stk
        (haltList N (List.map eNo.symm t)).stk)) T₂ :=
    prun_N (eMi := eMi) (eMo := eMo) (eNi := eNi) (eNo := eNo)
      (haltList M (List.map eMo.symm s)).stk h₂
  have a5 : RIn (PM M N eMi eMo eNi eNo).step
      (pcfg M N Ph.c none [] [] (haltList M (List.map eMo.symm s)).stk
        (haltList N (List.map eNo.symm t)).stk)
      (some (pcfg M N Ph.d none [] s.reverse (fun _ => [])
        (Function.update (fun _ => []) N.k₁ (eNo.symm false :: List.map eNo.symm t))))
      (s.length + 1) := by
    have := prun_c (eMi := eMi) (eMo := eMo) (eNi := eNi) (eNo := eNo) (List.map eMo.symm s)
      none [] (haltList M (List.map eMo.symm s)).stk (haltList N (List.map eNo.symm t)).stk
      (haltList_stk_self M _)
    have e1 : (List.map eMo (List.map eMo.symm s)).reverse ++ [] = s.reverse := by simp
    have e2 : (List.map eMo.symm s).length = s.length := by simp
    rw [e1, e2, haltList_stk_update, haltList_stk_self, haltList_stk N, Function.update_idem]
      at this
    rw [haltList_stk N]
    exact this
  have a6 : RIn (PM M N eMi eMo eNi eNo).step
      (pcfg M N Ph.d none [] s.reverse (fun _ => [])
        (Function.update (fun _ => []) N.k₁ (eNo.symm false :: List.map eNo.symm t)))
      (some (haltList (PM M N eMi eMo eNi eNo)
        (List.map eNo.symm (BitstringEncoding.delimit s ++ t)))) (s.length + 1) := by
    have := prun_d (eMi := eMi) (eMo := eMo) (eNi := eNi) (eNo := eNo) s.reverse none
      (fun _ => [])
      (Function.update (fun _ => []) N.k₁ (eNo.symm false :: List.map eNo.symm t))
    have e1 : s.reverse.length = s.length := by simp
    rw [Function.update_self, Function.update_idem, foldl_delimit, e1, phaltList] at this
    exact this
  exact ((((a1.trans a2).trans a3).trans a4).trans a5).trans a6

end Pr

open Pr in
/-- Polynomial-time computable functions are closed under pairing. -/
theorem pair_polyTime {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β]
    [BitstringEncoding γ] (f : α → β) (g : α → γ) (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun a : α => (f a, g a)) := by
  obtain ⟨M⟩ := hf
  obtain ⟨N⟩ := hg
  obtain ⟨B, hB⟩ := exists_pushBound M.tm
  refine ⟨{ tm := PM M.tm N.tm M.inputAlphabet M.outputAlphabet N.inputAlphabet N.outputAlphabet
            inputAlphabet := Equiv.refl Bool
            outputAlphabet := N.outputAlphabet
            time := Polynomial.C 2 * (Polynomial.X + 1) + M.time + N.time +
              Polynomial.C 2 * (Polynomial.X + M.time * Polynomial.C B + 1)
            outputsFun := fun a => ?_ }⟩
  have hM := M.outputsFun a
  have hN := N.outputsFun a
  set x := (BitstringEncoding.toEncoding (α := α)).encode a with hx
  set s := (BitstringEncoding.toEncoding (α := β)).encode (f a) with hs
  set t := (BitstringEncoding.toEncoding (α := γ)).encode (g a) with ht
  have henc : (BitstringEncoding.toEncoding (α := β × γ)).encode (f a, g a) =
      BitstringEncoding.delimit s ++ t := rfl
  have hlen : s.length ≤ x.length + M.time.eval x.length * B := by
    have := out_len M.tm hB hM
    simpa using this
  have hrun := pair_run (M := M.tm) (N := N.tm) (eMi := M.inputAlphabet)
    (eMo := M.outputAlphabet) (eNi := N.inputAlphabet) (eNo := N.outputAlphabet)
    (x := x) (s := s) (t := t) hM hN
  have hb : (x.length + 1) + (x.length + 1) + M.time.eval x.length + N.time.eval x.length +
      (s.length + 1) + (s.length + 1) ≤
      (Polynomial.C 2 * (Polynomial.X + 1) + M.time + N.time +
        Polynomial.C 2 * (Polynomial.X + M.time * Polynomial.C B + 1)).eval x.length := by
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_one]
    generalize M.time.eval x.length * B = W at *
    omega
  have hin : List.map ((Equiv.refl Bool :
      (PM M.tm N.tm M.inputAlphabet M.outputAlphabet N.inputAlphabet N.outputAlphabet).Γ
        (PM M.tm N.tm M.inputAlphabet M.outputAlphabet N.inputAlphabet N.outputAlphabet).k₀ ≃
      Bool).invFun) x = x := List.map_id _
  have key : ∀ l : List Bool, l = x →
      TM2OutputsInTime
        (PM M.tm N.tm M.inputAlphabet M.outputAlphabet N.inputAlphabet N.outputAlphabet) l
        (some (List.map N.outputAlphabet.invFun
          ((BitstringEncoding.toEncoding (α := β × γ)).encode (f a, g a))))
        ((Polynomial.C 2 * (Polynomial.X + 1) + M.time + N.time +
          Polynomial.C 2 * (Polynomial.X + M.time * Polynomial.C B + 1)).eval x.length) := by
    rintro l rfl
    rw [henc]
    exact Classical.choice (by
      obtain ⟨n, hle, he⟩ := hrun.mono hb
      exact ⟨⟨⟨n, he⟩, hle⟩⟩)
  exact key _ hin

/- The composition machine. -/

namespace Cm

/- The composed machine. Stacks: the stacks of M, the stacks of N and one helper stack. -/

variable (M N : FinTM2) (eo : M.Γ M.k₁ ≃ Bool) (ei : N.Γ N.k₀ ≃ Bool)

abbrev KK : Type := M.K ⊕ (N.K ⊕ Unit)

abbrev LL : Type := M.Λ ⊕ (N.Λ ⊕ Bool)

abbrev VV : Type := M.σ × N.σ × Option Bool

abbrev GG : KK M N → Type := fun k =>
  Sum.casesOn (motive := fun _ => Type) k M.Γ
    (fun k' => Sum.casesOn (motive := fun _ => Type) k' N.Γ (fun _ => Bool))

def liftM : TM2.Stmt M.Γ M.Λ M.σ → TM2.Stmt (GG M N) (LL M N) (VV M N)
  | .push k f q => .push (Sum.inl k) (fun v => f v.1) (liftM q)
  | .peek k f q => .peek (Sum.inl k) (fun v o => (f v.1 o, v.2)) (liftM q)
  | .pop k f q => .pop (Sum.inl k) (fun v o => (f v.1 o, v.2)) (liftM q)
  | .load a q => .load (fun v => (a v.1, v.2)) (liftM q)
  | .branch f q₁ q₂ => .branch (fun v => f v.1) (liftM q₁) (liftM q₂)
  | .goto f => .goto (fun v => Sum.inl (f v.1))
  | .halt => .goto (fun _ => Sum.inr (Sum.inr false))

def liftN : TM2.Stmt N.Γ N.Λ N.σ → TM2.Stmt (GG M N) (LL M N) (VV M N)
  | .push k f q => .push (Sum.inr (Sum.inl k)) (fun v => f v.2.1) (liftN q)
  | .peek k f q => .peek (Sum.inr (Sum.inl k)) (fun v o => (v.1, f v.2.1 o, v.2.2)) (liftN q)
  | .pop k f q => .pop (Sum.inr (Sum.inl k)) (fun v o => (v.1, f v.2.1 o, v.2.2)) (liftN q)
  | .load a q => .load (fun v => (v.1, a v.2.1, v.2.2)) (liftN q)
  | .branch f q₁ q₂ => .branch (fun v => f v.2.1) (liftN q₁) (liftN q₂)
  | .goto f => .goto (fun v => Sum.inr (Sum.inl (f v.2.1)))
  | .halt => .halt

def prog : LL M N → TM2.Stmt (GG M N) (LL M N) (VV M N)
  | Sum.inl l => liftM M N (M.m l)
  | Sum.inr (Sum.inl l) => liftN M N (N.m l)
  | Sum.inr (Sum.inr false) =>
    .pop (Sum.inl M.k₁) (fun v (o : Option (M.Γ M.k₁)) => (v.1, v.2.1, o.map eo)) <|
      .branch (fun v => v.2.2.isSome)
        (.push (Sum.inr (Sum.inr ())) (fun v => v.2.2.getD false) <|
          .goto fun _ => Sum.inr (Sum.inr false))
        (.goto fun _ => Sum.inr (Sum.inr true))
  | Sum.inr (Sum.inr true) =>
    .pop (Sum.inr (Sum.inr ())) (fun v (o : Option Bool) => (v.1, v.2.1, o)) <|
      .branch (fun v => v.2.2.isSome)
        (.push (Sum.inr (Sum.inl N.k₀)) (fun v => ei.symm (v.2.2.getD false)) <|
          .goto fun _ => Sum.inr (Sum.inr true))
        (.goto fun _ => Sum.inr (Sum.inl N.main))

def Cmp : FinTM2 :=
  letI := M.kFin
  letI := N.kFin
  letI := M.ΛFin
  letI := N.ΛFin
  letI := M.σFin
  letI := N.σFin
  { K := KK M N
    k₀ := Sum.inl M.k₀
    k₁ := Sum.inr (Sum.inl N.k₁)
    Γ := GG M N
    Λ := LL M N
    main := Sum.inl M.main
    σ := VV M N
    initialState := (M.initialState, N.initialState, none)
    Γk₀Fin := M.Γk₀Fin
    m := prog M N eo ei }

def mk (SM : ∀ k, List (M.Γ k)) (SN : ∀ k, List (N.Γ k)) (a : List Bool) :
    ∀ k : KK M N, List (GG M N k)
  | Sum.inl k => SM k
  | Sum.inr (Sum.inl k) => SN k
  | Sum.inr (Sum.inr _) => a

variable {M N} {eo} {ei}

lemma upd_M (SM : ∀ k, List (M.Γ k)) (SN : ∀ k, List (N.Γ k)) (a : List Bool) (k : M.K)
    (v : List (GG M N (Sum.inl k))) :
    Function.update (mk M N SM SN a) (Sum.inl k) v = mk M N (Function.update SM k v) SN a := by
  funext k'
  rcases k' with k' | k' | k'
  · by_cases h : k' = k
    · subst h
      simp [Function.update, mk]
    · simp [Function.update, mk, h]
  · simp [Function.update, mk]
  · simp [Function.update, mk]

lemma upd_N (SM : ∀ k, List (M.Γ k)) (SN : ∀ k, List (N.Γ k)) (a : List Bool) (k : N.K)
    (v : List (GG M N (Sum.inr (Sum.inl k)))) :
    Function.update (mk M N SM SN a) (Sum.inr (Sum.inl k)) v =
      mk M N SM (Function.update SN k v) a := by
  funext k'
  rcases k' with k' | k' | k'
  · simp [Function.update, mk]
  · by_cases h : k' = k
    · subst h
      simp [Function.update, mk]
    · simp [Function.update, mk, h]
  · simp [Function.update, mk]

lemma upd_A (SM : ∀ k, List (M.Γ k)) (SN : ∀ k, List (N.Γ k)) (a : List Bool)
    (v : List (GG M N (Sum.inr (Sum.inr ())))) :
    Function.update (mk M N SM SN a) (Sum.inr (Sum.inr ())) v = mk M N SM SN v := by
  funext k'
  rcases k' with k' | k' | k'
  · simp [Function.update, mk]
  · simp [Function.update, mk]
  · simp [Function.update, mk]

lemma mk_nil : mk M N (fun _ => []) (fun _ => []) [] = fun _ => [] := by
  funext k
  rcases k with k | k | k <;> rfl

def liftCfgM (c : TM2.Cfg M.Γ M.Λ M.σ) : (Cmp M N eo ei).Cfg :=
  ⟨some (c.l.elim (Sum.inr (Sum.inr false)) Sum.inl), (c.var, N.initialState, none),
    mk M N c.stk (fun _ => []) []⟩

def liftCfgN (c : TM2.Cfg N.Γ N.Λ N.σ) : (Cmp M N eo ei).Cfg :=
  ⟨c.l.map (fun l => Sum.inr (Sum.inl l)), (M.initialState, c.var, none),
    mk M N (fun _ => []) c.stk []⟩

def cfg (b : Bool) (o : Option Bool) (SM : ∀ k, List (M.Γ k)) (SN : ∀ k, List (N.Γ k))
    (a : List Bool) : (Cmp M N eo ei).Cfg :=
  ⟨some (Sum.inr (Sum.inr b)), (M.initialState, N.initialState, o), mk M N SM SN a⟩

/- Simulation of the first machine. -/

lemma stepAux_liftM (q : TM2.Stmt M.Γ M.Λ M.σ) (v : M.σ) (S : ∀ k, List (M.Γ k)) :
    TM2.stepAux (liftM M N q) (v, N.initialState, none) (mk M N S (fun _ => []) []) =
      liftCfgM (eo := eo) (ei := ei) (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push k f q ih =>
    simp only [liftM, TM2.stepAux]
    rw [upd_M]
    exact ih _ _
  | peek k f q ih =>
    simp only [liftM, TM2.stepAux]
    exact ih _ _
  | pop k f q ih =>
    simp only [liftM, TM2.stepAux]
    rw [upd_M]
    exact ih _ _
  | load a q ih =>
    simp only [liftM, TM2.stepAux]
    exact ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [liftM, TM2.stepAux, ih₁, ih₂]
    cases f v <;> rfl
  | goto f => rfl
  | halt => rfl

lemma step_liftM {c c' : TM2.Cfg M.Γ M.Λ M.σ} (h : M.step c = some c') :
    (Cmp M N eo ei).step (liftCfgM c) = some (liftCfgM c') := by
  rcases c with ⟨_ | l, v, S⟩
  · exact absurd h (by simp [FinTM2.step, TM2.step])
  · have h' : some (TM2.stepAux (M.m l) v S) = some c' := h
    injection h' with h'
    subst h'
    show some (TM2.stepAux (liftM M N (M.m l)) (v, N.initialState, none)
      (mk M N S (fun _ => []) [])) = _
    exact congrArg some (stepAux_liftM (eo := eo) (ei := ei) (M.m l) v S)

lemma iterate_liftM (n : ℕ) (c c' : TM2.Cfg M.Γ M.Λ M.σ)
    (h : (flip bind M.step)^[n] (some c) = some c') :
    (flip bind (Cmp M N eo ei).step)^[n] (some (liftCfgM c)) = some (liftCfgM c') := by
  induction n generalizing c with
  | zero =>
    have h' : some c = some c' := h
    injection h' with h'
    subst h'
    rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply] at h ⊢
    change (flip bind M.step)^[n] (M.step c) = some c' at h
    change (flip bind (Cmp M N eo ei).step)^[n] ((Cmp M N eo ei).step (liftCfgM c)) = _
    cases hs : M.step c with
    | none =>
      rw [hs, iterate_none] at h
      exact absurd h (by simp)
    | some c₁ =>
      rw [hs] at h
      rw [step_liftM hs]
      exact ih c₁ h

/- Simulation of the second machine. -/

lemma stepAux_liftN (q : TM2.Stmt N.Γ N.Λ N.σ) (v : N.σ) (S : ∀ k, List (N.Γ k)) :
    TM2.stepAux (liftN M N q) (M.initialState, v, none) (mk M N (fun _ => []) S []) =
      liftCfgN (eo := eo) (ei := ei) (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push k f q ih =>
    simp only [liftN, TM2.stepAux]
    rw [upd_N]
    exact ih _ _
  | peek k f q ih =>
    simp only [liftN, TM2.stepAux]
    exact ih _ _
  | pop k f q ih =>
    simp only [liftN, TM2.stepAux]
    rw [upd_N]
    exact ih _ _
  | load a q ih =>
    simp only [liftN, TM2.stepAux]
    exact ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [liftN, TM2.stepAux, ih₁, ih₂]
    cases f v <;> rfl
  | goto f => rfl
  | halt => rfl

lemma step_liftN (c : TM2.Cfg N.Γ N.Λ N.σ) :
    (Cmp M N eo ei).step (liftCfgN c) = (N.step c).map liftCfgN := by
  rcases c with ⟨_ | l, v, S⟩
  · rfl
  · show some (TM2.stepAux (liftN M N (N.m l)) (M.initialState, v, none)
      (mk M N (fun _ => []) S [])) = _
    rw [stepAux_liftN]
    rfl

lemma iterate_liftN (n : ℕ) (o : Option (TM2.Cfg N.Γ N.Λ N.σ)) :
    (flip bind (Cmp M N eo ei).step)^[n] (o.map liftCfgN) =
      ((flip bind N.step)^[n] o).map liftCfgN := by
  have hs : Function.Semiconj (Option.map (liftCfgN (M := M) (N := N) (eo := eo) (ei := ei)))
      (flip bind N.step) (flip bind (Cmp M N eo ei).step) := by
    intro o
    rcases o with _ | c
    · rfl
    · show (N.step c).map liftCfgN = (Cmp M N eo ei).step (liftCfgN c)
      rw [step_liftN]
  exact ((hs.iterate_right n) o).symm

/- One step of each transfer phase. -/

lemma step_mv1_cons (o : Option Bool) (c : M.Γ M.k₁) (s : List (M.Γ M.k₁))
    (SM : ∀ k, List (M.Γ k)) (SN : ∀ k, List (N.Γ k)) (a : List Bool)
    (h : SM M.k₁ = c :: s) :
    (Cmp M N eo ei).step (cfg false o SM SN a) =
      some (cfg false (some (eo c)) (Function.update SM M.k₁ s) SN (eo c :: a)) := by
  show some (TM2.stepAux (prog M N eo ei (Sum.inr (Sum.inr false)))
    (M.initialState, N.initialState, o) (mk M N SM SN a)) = _
  simp [prog, TM2.stepAux, mk, upd_M, upd_A, cfg, h]
  rfl

lemma step_mv1_nil (o : Option Bool)
    (SM : ∀ k, List (M.Γ k)) (SN : ∀ k, List (N.Γ k)) (a : List Bool)
    (h : SM M.k₁ = []) :
    (Cmp M N eo ei).step (cfg false o SM SN a) =
      some (cfg true none (Function.update SM M.k₁ []) SN a) := by
  show some (TM2.stepAux (prog M N eo ei (Sum.inr (Sum.inr false)))
    (M.initialState, N.initialState, o) (mk M N SM SN a)) = _
  simp [prog, TM2.stepAux, mk, upd_M, upd_A, cfg, h]
  rfl

lemma step_mv2_cons (o : Option Bool) (c : Bool)
    (SM : ∀ k, List (M.Γ k)) (SN : ∀ k, List (N.Γ k)) (a : List Bool) :
    (Cmp M N eo ei).step (cfg true o SM SN (c :: a)) =
      some (cfg true (some c) SM (Function.update SN N.k₀ (ei.symm c :: SN N.k₀)) a) := by
  show some (TM2.stepAux (prog M N eo ei (Sum.inr (Sum.inr true)))
    (M.initialState, N.initialState, o) (mk M N SM SN (c :: a))) = _
  simp [prog, TM2.stepAux, mk, upd_N, upd_A, cfg]
  rfl

lemma step_mv2_nil (o : Option Bool) (SN : ∀ k, List (N.Γ k)) :
    (Cmp M N eo ei).step (cfg true o (fun _ => []) SN []) =
      some (liftCfgN ⟨some N.main, N.initialState, SN⟩) := by
  show some (TM2.stepAux (prog M N eo ei (Sum.inr (Sum.inr true)))
    (M.initialState, N.initialState, o) (mk M N (fun _ => []) SN [])) = _
  simp [prog, TM2.stepAux, mk, upd_N, upd_A, liftCfgN]
  rfl

/- The two transfer phases. -/

lemma mv1_run (s : List (M.Γ M.k₁)) (o : Option Bool)
    (SM : ∀ k, List (M.Γ k)) (SN : ∀ k, List (N.Γ k)) (a : List Bool) (h : SM M.k₁ = s) :
    RIn (Cmp M N eo ei).step (cfg false o SM SN a)
      (some (cfg true none (Function.update SM M.k₁ []) SN ((s.map eo).reverse ++ a)))
      (s.length + 1) := by
  induction s generalizing o SM a with
  | nil => exact RIn.single (step_mv1_nil o SM SN a h)
  | cons c s ih =>
    have h1 := RIn.single (step_mv1_cons (eo := eo) (ei := ei) o c s SM SN a h)
    have h2 := ih (some (eo c)) (Function.update SM M.k₁ s) (eo c :: a)
      (Function.update_self _ _ _)
    have := RIn.trans h1 h2
    simp only [Function.update_idem] at this
    simpa [List.reverse_cons, List.append_assoc, Nat.add_comm] using this

lemma mv2_run (a : List Bool) (o : Option Bool) (SN : ∀ k, List (N.Γ k)) :
    RIn (Cmp M N eo ei).step (cfg true o (fun _ => []) SN a)
      (some (liftCfgN ⟨some N.main, N.initialState,
        Function.update SN N.k₀ ((a.map ei.symm).reverse ++ SN N.k₀)⟩))
      (a.length + 1) := by
  induction a generalizing o SN with
  | nil =>
    simp only [List.map_nil, List.reverse_nil, List.nil_append, Function.update_eq_self]
    exact RIn.single (step_mv2_nil o SN)
  | cons c a ih =>
    have := RIn.trans (RIn.single (step_mv2_cons (eo := eo) (ei := ei) o c (fun _ => []) SN a))
      (ih (some c) _)
    simp only [Function.update_self, Function.update_idem] at this
    simpa [List.reverse_cons, List.append_assoc, Nat.add_comm] using this

/- Initial and final configurations. -/

lemma initList_Cmp (s : List (M.Γ M.k₀)) :
    initList (Cmp M N eo ei) s = liftCfgM (initList M s) := by
  simp only [initList, liftCfgM]
  congr 1
  funext k
  rcases k with k | k | k
  · by_cases h : k = M.k₀
    · subst h
      simp [mk]
      split
      · rfl
      · rename_i hne
        exact absurd rfl hne
    · simp [mk, h]
      split
      · rename_i heq
        exact absurd (Sum.inl_injective (heq : (Sum.inl k : KK M N) = Sum.inl M.k₀)) h
      · rfl
  · rfl
  · rfl

lemma initList_N (s : List (N.Γ N.k₀)) :
    liftCfgN (eo := eo) (ei := ei)
      ⟨some N.main, N.initialState, Function.update (fun _ => []) N.k₀ s⟩ =
      liftCfgN (eo := eo) (ei := ei) (initList N s) := by
  have : (initList N s) = ⟨some N.main, N.initialState, (initList N s).stk⟩ := rfl
  rw [this, initList_stk]

lemma haltList_Cmp (s : List (N.Γ N.k₁)) :
    liftCfgN (eo := eo) (ei := ei) (haltList N s) = haltList (Cmp M N eo ei) s := by
  simp only [liftCfgN, haltList]
  congr 1
  funext k
  rcases k with k | k | k
  · rfl
  · by_cases h : k = N.k₁
    · subst h
      simp [mk]
      split
      · rfl
      · rename_i hne
        exact absurd rfl hne
    · simp [mk, h]
      split
      · rename_i heq
        exact absurd (Sum.inl_injective (Sum.inr_injective
          (heq : (Sum.inr (Sum.inl k) : KK M N) = Sum.inr (Sum.inl N.k₁)))) h
      · rfl
  · rfl

lemma run_M {s : List (M.Γ M.k₀)} {out : List (M.Γ M.k₁)} {T : ℕ}
    (h : TM2OutputsInTime M s (some out) T) :
    RIn (Cmp M N eo ei).step (initList (Cmp M N eo ei) s)
      (some (cfg false none (haltList M out).stk (fun _ => []) [])) T := by
  obtain ⟨⟨n, hn⟩, hle⟩ := h
  refine ⟨n, hle, ?_⟩
  rw [initList_Cmp]
  exact iterate_liftM n (initList M s) (haltList M out) hn

lemma run_N {s : List (N.Γ N.k₀)} {out : List (N.Γ N.k₁)} {T : ℕ}
    (h : TM2OutputsInTime N s (some out) T) :
    RIn (Cmp M N eo ei).step (liftCfgN (initList N s))
      (some (haltList (Cmp M N eo ei) out)) T := by
  obtain ⟨⟨n, hn⟩, hle⟩ := h
  refine ⟨n, hle, ?_⟩
  have := iterate_liftN (M := M) (N := N) (eo := eo) (ei := ei) n (some (initList N s))
  change (flip bind (Cmp M N eo ei).step)^[n] (Option.map liftCfgN (some (initList N s))) = _
  rw [this]
  refine (congrArg (Option.map liftCfgN) hn).trans ?_
  show some (liftCfgN (haltList N out)) = _
  rw [haltList_Cmp]

lemma transfer_run (out : List (M.Γ M.k₁)) :
    RIn (Cmp M N eo ei).step (cfg false none (haltList M out).stk (fun _ => []) [])
      (some (liftCfgN (initList N (List.map ei.symm (List.map eo out)))))
      ((out.length + 1) + (out.length + 1)) := by
  have h2 := mv1_run (eo := eo) (ei := ei) out none (haltList M out).stk (fun _ => []) []
    (haltList_stk_self M out)
  rw [haltList_stk_update] at h2
  have h3 := mv2_run (M := M) (eo := eo) (ei := ei) ((out.map eo).reverse ++ []) none
    (fun _ => [])
  have hcfg : (List.map ei.symm ((out.map eo).reverse ++ [])).reverse ++ [] =
      List.map ei.symm (List.map eo out) := by
    simp [List.map_reverse]
  rw [hcfg, initList_N] at h3
  have hlen : ((out.map eo).reverse ++ []).length = out.length := by simp
  rw [hlen] at h3
  exact h2.trans h3

/-- Composition of two machines: the composed machine computes the composite within the
sum of the time budgets. -/
lemma comp_run {s : List (M.Γ M.k₀)} {mid : List Bool} {out : List (N.Γ N.k₁)} {T₁ T₂ : ℕ}
    (h₁ : TM2OutputsInTime M s (some (List.map eo.symm mid)) T₁)
    (h₂ : TM2OutputsInTime N (List.map ei.symm mid) (some out) T₂) :
    RIn (Cmp M N eo ei).step (initList (Cmp M N eo ei) s)
      (some (haltList (Cmp M N eo ei) out))
      (T₁ + ((mid.length + 1) + (mid.length + 1)) + T₂) := by
  have a1 := run_M (N := N) (eo := eo) (ei := ei) h₁
  have a2 := transfer_run (M := M) (N := N) (eo := eo) (ei := ei) (List.map eo.symm mid)
  have a3 := run_N (M := M) (eo := eo) (ei := ei) h₂
  have hmid : List.map eo (List.map eo.symm mid) = mid := by simp
  have hlen : (List.map eo.symm mid).length = mid.length := by simp
  rw [hmid, hlen] at a2
  exact (a1.trans a2).trans a3

end Cm

open Cm in
/-- Polynomial-time computable functions are closed under composition. -/
theorem comp_polyTime {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β]
    [BitstringEncoding γ] (f : α → β) (g : β → γ) (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (g ∘ f) := by
  obtain ⟨M⟩ := hf
  obtain ⟨N⟩ := hg
  obtain ⟨B, hB⟩ := exists_pushBound M.tm
  refine ⟨{ tm := Cmp M.tm N.tm M.outputAlphabet N.inputAlphabet
            inputAlphabet := M.inputAlphabet
            outputAlphabet := N.outputAlphabet
            time := M.time + Polynomial.C 2 * (Polynomial.X + M.time * Polynomial.C B + 1) +
              N.time.comp (Polynomial.X + M.time * Polynomial.C B)
            outputsFun := fun a => ?_ }⟩
  have hM := M.outputsFun a
  have hN := N.outputsFun (f a)
  set x := (BitstringEncoding.toEncoding (α := α)).encode a with hx
  set y := (BitstringEncoding.toEncoding (α := β)).encode (f a) with hy
  have hlen : y.length ≤ x.length + M.time.eval x.length * B := by
    have := out_len M.tm hB hM
    simpa using this
  have hrun := comp_run (M := M.tm) (N := N.tm) (eo := M.outputAlphabet)
    (ei := N.inputAlphabet) (mid := y) hM hN
  have hb : M.time.eval x.length + ((y.length + 1) + (y.length + 1)) + N.time.eval y.length ≤
      (M.time + Polynomial.C 2 * (Polynomial.X + M.time * Polynomial.C B + 1) +
        N.time.comp (Polynomial.X + M.time * Polynomial.C B)).eval x.length := by
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_one, Polynomial.eval_comp]
    have := eval_mono N.time hlen
    generalize M.time.eval x.length * B = W at *
    omega
  exact Classical.choice (by
    obtain ⟨n, hle, he⟩ := hrun.mono hb
    exact ⟨⟨⟨n, he⟩, hle⟩⟩)


/- The first-projection machine: parse the first block of a pair, erase the rest, run M. -/

namespace Fs

/- The new machine. Stacks: `inl false` is the new input stack, `inl true` an auxiliary
stack, `inr k` the stack `k` of the simulated decider. -/

inductive Ph
  | parse
  | erase
  | move
  deriving DecidableEq

instance : Fintype Ph :=
  ⟨{Ph.parse, Ph.erase, Ph.move}, by intro x; cases x <;> simp⟩

variable (M : FinTM2) (e : M.Γ M.k₀ ≃ Bool)

abbrev G : Bool ⊕ M.K → Type := fun k => Sum.casesOn (motive := fun _ => Type) k (fun _ => Bool) M.Γ

def liftStmt : TM2.Stmt M.Γ M.Λ M.σ → TM2.Stmt (G M) (M.Λ ⊕ Ph) (M.σ × Option Bool)
  | .push k f q => .push (Sum.inr k) (fun v => f v.1) (liftStmt q)
  | .peek k f q => .peek (Sum.inr k) (fun v o => (f v.1 o, v.2)) (liftStmt q)
  | .pop k f q => .pop (Sum.inr k) (fun v o => (f v.1 o, v.2)) (liftStmt q)
  | .load a q => .load (fun v => (a v.1, v.2)) (liftStmt q)
  | .branch f q₁ q₂ => .branch (fun v => f v.1) (liftStmt q₁) (liftStmt q₂)
  | .goto f => .goto (fun v => Sum.inl (f v.1))
  | .halt => .halt

def prog : M.Λ ⊕ Ph → TM2.Stmt (G M) (M.Λ ⊕ Ph) (M.σ × Option Bool)
  | Sum.inl l => liftStmt M (M.m l)
  | Sum.inr .parse =>
    .pop (Sum.inl false) (fun v o => (v.1, o)) <|
      .branch (fun v => v.2 == some true)
        (.pop (Sum.inl false) (fun v o => (v.1, o)) <|
          .push (Sum.inl true) (fun v => v.2.getD false) <| .goto fun _ => Sum.inr .parse)
        (.goto fun _ => Sum.inr .erase)
  | Sum.inr .erase =>
    .pop (Sum.inl false) (fun v o => (v.1, o)) <|
      .branch (fun v => v.2.isSome) (.goto fun _ => Sum.inr .erase)
        (.goto fun _ => Sum.inr .move)
  | Sum.inr .move =>
    .pop (Sum.inl true) (fun v o => (v.1, o)) <|
      .branch (fun v => v.2.isSome)
        (.push (Sum.inr M.k₀) (fun v => e.symm (v.2.getD false)) <|
          .goto fun _ => Sum.inr .move)
        (.goto fun _ => Sum.inl M.main)

def N : FinTM2 :=
  letI := M.kFin
  letI := M.ΛFin
  letI := M.σFin
  { K := Bool ⊕ M.K
    k₀ := Sum.inl false
    k₁ := Sum.inr M.k₁
    Γ := G M
    Λ := M.Λ ⊕ Ph
    main := Sum.inr .parse
    σ := M.σ × Option Bool
    initialState := (M.initialState, none)
    Γk₀Fin := inferInstanceAs (Fintype Bool)
    m := prog M e }

def mk (i a : List Bool) (S : ∀ k, List (M.Γ k)) : ∀ k : Bool ⊕ M.K, List (G M k)
  | Sum.inl false => i
  | Sum.inl true => a
  | Sum.inr k => S k

variable {M} {e}

lemma upd_inp (i a : List Bool) (i' : List (G M (Sum.inl false))) (S : ∀ k, List (M.Γ k)) :
    Function.update (mk M i a S) (Sum.inl false) i' = mk M i' a S := by
  funext k
  rcases k with (_ | _) | k <;> simp [Function.update, mk]

lemma upd_aux (i a : List Bool) (a' : List (G M (Sum.inl true))) (S : ∀ k, List (M.Γ k)) :
    Function.update (mk M i a S) (Sum.inl true) a' = mk M i a' S := by
  funext k
  rcases k with (_ | _) | k <;> simp [Function.update, mk]

lemma upd_inr (i a : List Bool) (S : ∀ k, List (M.Γ k)) (k : M.K) (v : List (G M (Sum.inr k))) :
    Function.update (mk M i a S) (Sum.inr k) v = mk M i a (Function.update S k v) := by
  funext k'
  rcases k' with (_ | _) | k'
  · simp [Function.update, mk]
  · simp [Function.update, mk]
  · by_cases h : k' = k
    · subst h
      simp [Function.update, mk]
    · simp [Function.update, mk, h]

def liftCfg (c : TM2.Cfg M.Γ M.Λ M.σ) : (N M e).Cfg :=
  ⟨c.l.map Sum.inl, (c.var, none), mk M [] [] c.stk⟩

def cfg (l : Ph) (o : Option Bool) (i a : List Bool) (S : ∀ k, List (M.Γ k)) : (N M e).Cfg :=
  ⟨some (Sum.inr l), (M.initialState, o), mk M i a S⟩

lemma stepAux_lift (q : TM2.Stmt M.Γ M.Λ M.σ) (v : M.σ) (S : ∀ k, List (M.Γ k)) :
    TM2.stepAux (liftStmt M q) (v, none) (mk M [] [] S) = liftCfg (e := e) (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push k f q ih =>
    simp only [liftStmt, TM2.stepAux]
    rw [upd_inr]
    exact ih _ _
  | peek k f q ih =>
    simp only [liftStmt, TM2.stepAux]
    exact ih _ _
  | pop k f q ih =>
    simp only [liftStmt, TM2.stepAux]
    rw [upd_inr]
    exact ih _ _
  | load a q ih =>
    simp only [liftStmt, TM2.stepAux]
    exact ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [liftStmt, TM2.stepAux, ih₁, ih₂]
    cases f v <;> rfl
  | goto f => rfl
  | halt => rfl

lemma step_lift (c : TM2.Cfg M.Γ M.Λ M.σ) :
    (N M e).step (liftCfg c) = (M.step c).map liftCfg := by
  rcases c with ⟨_ | l, v, S⟩
  · rfl
  · show some (TM2.stepAux (liftStmt M (M.m l)) (v, none) (mk M [] [] S)) = _
    rw [stepAux_lift]
    rfl

lemma iterate_lift (n : ℕ) (o : Option (TM2.Cfg M.Γ M.Λ M.σ)) :
    (flip bind (N M e).step)^[n] (o.map liftCfg) = ((flip bind M.step)^[n] o).map liftCfg := by
  have hs : Function.Semiconj (Option.map (liftCfg (M := M) (e := e))) (flip bind M.step)
      (flip bind (N M e).step) := by
    intro o
    rcases o with _ | c
    · rfl
    · show (M.step c).map liftCfg = (N M e).step (liftCfg c)
      rw [step_lift]
  exact ((hs.iterate_right n) o).symm

/- One step of each phase. -/

lemma step_parse_false (o : Option Bool) (rest a : List Bool) (S : ∀ k, List (M.Γ k)) :
    (N M e).step (cfg .parse o (false :: rest) a S) = some (cfg .erase (some false) rest a S) := by
  show some (TM2.stepAux (prog M e (Sum.inr .parse)) (M.initialState, o)
    (mk M (false :: rest) a S)) = _
  simp [prog, TM2.stepAux, mk, upd_inp, upd_aux, upd_inr, cfg, liftCfg]
  rfl

lemma step_parse_true (o : Option Bool) (c : Bool) (rest a : List Bool)
    (S : ∀ k, List (M.Γ k)) :
    (N M e).step (cfg .parse o (true :: c :: rest) a S) =
      some (cfg .parse (some c) rest (c :: a) S) := by
  show some (TM2.stepAux (prog M e (Sum.inr .parse)) (M.initialState, o)
    (mk M (true :: c :: rest) a S)) = _
  simp [prog, TM2.stepAux, mk, upd_inp, upd_aux, upd_inr, cfg, liftCfg]
  rfl

lemma step_erase_cons (o : Option Bool) (b : Bool) (t a : List Bool) (S : ∀ k, List (M.Γ k)) :
    (N M e).step (cfg .erase o (b :: t) a S) = some (cfg .erase (some b) t a S) := by
  show some (TM2.stepAux (prog M e (Sum.inr .erase)) (M.initialState, o)
    (mk M (b :: t) a S)) = _
  simp [prog, TM2.stepAux, mk, upd_inp, upd_aux, upd_inr, cfg, liftCfg]
  rfl

lemma step_erase_nil (o : Option Bool) (a : List Bool) (S : ∀ k, List (M.Γ k)) :
    (N M e).step (cfg .erase o [] a S) = some (cfg .move none [] a S) := by
  show some (TM2.stepAux (prog M e (Sum.inr .erase)) (M.initialState, o) (mk M [] a S)) = _
  simp [prog, TM2.stepAux, mk, upd_inp, upd_aux, upd_inr, cfg, liftCfg]
  rfl

lemma step_move_cons (o : Option Bool) (c : Bool) (a : List Bool) (S : ∀ k, List (M.Γ k)) :
    (N M e).step (cfg .move o [] (c :: a) S) =
      some (cfg .move (some c) [] a
        (Function.update S M.k₀ (e.symm c :: S M.k₀))) := by
  show some (TM2.stepAux (prog M e (Sum.inr .move)) (M.initialState, o) (mk M [] (c :: a) S)) = _
  simp [prog, TM2.stepAux, mk, upd_inp, upd_aux, upd_inr, cfg, liftCfg]
  rfl

lemma step_move_nil (o : Option Bool) (S : ∀ k, List (M.Γ k)) :
    (N M e).step (cfg .move o [] [] S) = some (liftCfg ⟨some M.main, M.initialState, S⟩) := by
  show some (TM2.stepAux (prog M e (Sum.inr .move)) (M.initialState, o) (mk M [] [] S)) = _
  simp [prog, TM2.stepAux, mk, upd_inp, upd_aux, upd_inr, cfg, liftCfg]
  rfl

/- The three phases. -/

lemma parse_run (s : List Bool) (rest : List Bool) (a : List Bool) (o : Option Bool)
    (S : ∀ k, List (M.Γ k)) :
    RIn (N M e).step (cfg .parse o (BitstringEncoding.delimit s ++ rest) a S)
      (some (cfg .erase (some false) rest (s.reverse ++ a) S)) (s.length + 1) := by
  induction s generalizing a o with
  | nil => exact RIn.single (step_parse_false o rest a S)
  | cons c s ih =>
    have h1 := RIn.single (step_parse_true (M := M) (e := e) o c (BitstringEncoding.delimit s ++ rest) a S)
    have h2 := ih (c :: a) (some c)
    have := RIn.trans h1 h2
    simpa [BitstringEncoding.delimit, List.reverse_cons, List.append_assoc, Nat.add_comm] using this

lemma erase_run (t a : List Bool) (o : Option Bool) (S : ∀ k, List (M.Γ k)) :
    RIn (N M e).step (cfg .erase o t a S) (some (cfg .move none [] a S)) (t.length + 1) := by
  induction t generalizing o with
  | nil => exact RIn.single (step_erase_nil o a S)
  | cons b t ih =>
    have := RIn.trans (RIn.single (step_erase_cons (M := M) (e := e) o b t a S)) (ih (some b))
    simpa [Nat.add_comm] using this

lemma move_run (a : List Bool) (o : Option Bool) (S : ∀ k, List (M.Γ k)) :
    RIn (N M e).step (cfg .move o [] a S)
      (some (liftCfg ⟨some M.main, M.initialState,
        Function.update S M.k₀ ((a.map e.symm).reverse ++ S M.k₀)⟩))
      (a.length + 1) := by
  induction a generalizing o S with
  | nil =>
    simp only [List.map_nil, List.reverse_nil, List.nil_append, Function.update_eq_self]
    exact RIn.single (step_move_nil o S)
  | cons c a ih =>
    have := RIn.trans (RIn.single (step_move_cons (M := M) (e := e) o c a S)) (ih (some c) _)
    simp only [Function.update_self, Function.update_idem] at this
    simpa [List.reverse_cons, List.append_assoc, Nat.add_comm] using this

/- Initial and final configurations. -/

lemma initList_N (l : List Bool) :
    initList (N M e) l = cfg .parse none l [] (fun _ => []) := by
  simp only [initList, cfg]
  congr 1
  funext k
  rcases k with (_ | _) | k
  · rfl
  · rfl
  · rfl

lemma initList_M (s : List (M.Γ M.k₀)) :
    liftCfg (e := e) ⟨some M.main, M.initialState, Function.update (fun _ => []) M.k₀ s⟩ =
      liftCfg (e := e) (initList M s) := by
  simp only [initList]
  congr 3
  funext k
  by_cases h : k = M.k₀
  · subst h
    simp
  · rw [Function.update_of_ne h, dif_neg h]

lemma haltList_lift (s : List (M.Γ M.k₁)) : liftCfg (e := e) (haltList M s) = haltList (N M e) s := by
  simp only [liftCfg, haltList]
  congr 1
  funext k
  rcases k with (_ | _) | k
  · rfl
  · rfl
  · by_cases h : k = M.k₁
    · subst h
      simp only [mk]
      split
      · split
        · rfl
        · rename_i hne
          exact absurd rfl hne
      · rename_i hne
        exact absurd trivial hne
    · simp only [mk, dif_neg h]
      split
      · rename_i heq
        exact absurd (Sum.inr_injective (heq : (Sum.inr k : Bool ⊕ M.K) = Sum.inr M.k₁)) h
      · rfl

variable (M e) in
lemma run_M {s : List (M.Γ M.k₀)} {out : List (M.Γ M.k₁)} {T : ℕ}
    (h : TM2OutputsInTime M s (some out) T) :
    RIn (N M e).step (liftCfg (e := e) (initList M s)) (some (haltList (N M e) out)) T := by
  obtain ⟨⟨n, hn⟩, hle⟩ := h
  refine ⟨n, hle, ?_⟩
  have := iterate_lift (M := M) (e := e) n (some (initList M s))
  change (flip bind (N M e).step)^[n] (Option.map liftCfg (some (initList M s))) = _
  rw [this]
  refine (congrArg (Option.map liftCfg) hn).trans ?_
  show some (liftCfg (haltList M out)) = _
  rw [haltList_lift]

end Fs

open Fs in
/-- If f is computable in polynomial time, then so is the map sending a pair p to f p.1. -/
theorem comp_fst {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β]
    [BitstringEncoding γ] (f : α → β) (hf : IsPolyTime f) :
    IsPolyTime (fun p : α × γ => f p.1) := by
  obtain ⟨M⟩ := hf
  refine ⟨{ tm := N M.tm M.inputAlphabet
            inputAlphabet := Equiv.refl Bool
            outputAlphabet := M.outputAlphabet
            time := Polynomial.X + 2 + M.time
            outputsFun := fun p => ?_ }⟩
  set s := BitstringEncoding.bitEncode p.1 with hs
  set t := BitstringEncoding.bitEncode p.2 with ht
  have henc : (BitstringEncoding.toEncoding (α := α × γ)).encode p =
      BitstringEncoding.delimit s ++ t := rfl
  have hin : List.map ((Equiv.refl Bool : (N M.tm M.inputAlphabet).Γ (N M.tm M.inputAlphabet).k₀ ≃
      Bool).invFun) ((BitstringEncoding.toEncoding (α := α × γ)).encode p) =
      BitstringEncoding.delimit s ++ t := by
    rw [henc]; exact List.map_id _
  have hrun : RIn (N M.tm M.inputAlphabet).step (initList (N M.tm M.inputAlphabet) (BitstringEncoding.delimit s ++ t))
      (some (haltList (N M.tm M.inputAlphabet) (List.map M.outputAlphabet.invFun
        ((BitstringEncoding.toEncoding (α := β)).encode (f p.1)))))
      ((s.length + 1) + (t.length + 1) + (s.length + 1) + M.time.eval s.length) := by
    rw [initList_N]
    have h1 := parse_run (M := M.tm) (e := M.inputAlphabet) s t [] none (fun _ => [])
    have h2 := erase_run (M := M.tm) (e := M.inputAlphabet) t (s.reverse ++ []) (some false) (fun _ => [])
    have h3 := move_run (M := M.tm) (e := M.inputAlphabet) (s.reverse ++ []) none (fun _ => [])
    have h4 := run_M M.tm M.inputAlphabet (M.outputsFun p.1)
    have hcfg : (List.map M.inputAlphabet.symm (s.reverse ++ [])).reverse ++ [] =
        List.map M.inputAlphabet.invFun s := by
      simp [List.map_reverse]
    rw [hcfg, initList_M] at h3
    have hlen : (s.reverse ++ []).length = s.length := by simp
    rw [hlen] at h3
    exact ((h1.trans h2).trans h3).trans h4
  have hn : ((BitstringEncoding.toEncoding (α := α × γ)).encode p).length =
      2 * s.length + 1 + t.length := by
    rw [henc]; simp [BitstringEncoding.length_delimit]
  have hb : (s.length + 1) + (t.length + 1) + (s.length + 1) + M.time.eval s.length ≤
      (Polynomial.X + 2 + M.time).eval
        ((BitstringEncoding.toEncoding (α := α × γ)).encode p).length := by
    rw [hn]
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_ofNat]
    have := eval_mono M.time (show s.length ≤ 2 * s.length + 1 + t.length by omega)
    omega
  have key : ∀ l : List Bool, l = BitstringEncoding.delimit s ++ t →
      TM2OutputsInTime (N M.tm M.inputAlphabet) l
        (some (List.map M.outputAlphabet.invFun
          ((BitstringEncoding.toEncoding (α := β)).encode (f p.1))))
        ((Polynomial.X + 2 + M.time).eval
          ((BitstringEncoding.toEncoding (α := α × γ)).encode p).length) := by
    rintro l rfl
    exact Classical.choice (by
      obtain ⟨n, hle, he⟩ := hrun.mono hb
      exact ⟨⟨⟨n, he⟩, hle⟩⟩)
  exact key _ hin


end Erdos78Pair

end

-- ===== part: While =====
section
open ComplexityTheory
open Turing Computability

namespace Erdos78While

-- Reachability of a configuration within a step budget, as a Prop.

def RIn {σ : Type} (f : σ → Option σ) (a : σ) (b : Option σ) (m : ℕ) : Prop :=
  ∃ n ≤ m, (flip bind f)^[n] (some a) = b

lemma RIn.single {σ : Type} {f : σ → Option σ} {a b : σ} (h : f a = some b) :
    RIn f a (some b) 1 :=
  ⟨1, le_rfl, h⟩

lemma RIn.trans {σ : Type} {f : σ → Option σ} {a b : σ} {c : Option σ} {m₁ m₂ : ℕ}
    (h₁ : RIn f a (some b) m₁) (h₂ : RIn f b c m₂) : RIn f a c (m₁ + m₂) := by
  obtain ⟨n₁, hn₁, e₁⟩ := h₁
  obtain ⟨n₂, hn₂, e₂⟩ := h₂
  refine ⟨n₂ + n₁, by omega, ?_⟩
  rw [Function.iterate_add_apply, e₁, e₂]

lemma RIn.mono {σ : Type} {f : σ → Option σ} {a : σ} {b : Option σ} {m m' : ℕ}
    (h : RIn f a b m) (hm : m ≤ m') : RIn f a b m' := by
  obtain ⟨n, hn, e⟩ := h
  exact ⟨n, hn.trans hm, e⟩

lemma eval_mono (q : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) : q.eval a ≤ q.eval b := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => simp only [Polynomial.eval_add]; exact Nat.add_le_add hp hq
  | monomial n c =>
    simp only [Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)

lemma iterate_none {σ : Type} (f : σ → Option σ) (n : ℕ) :
    (flip bind f)^[n] none = none := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply]; exact ih

-- The encoding of a pair (flag, state).

lemma enc_pair {α : Type} [BitstringEncoding α] (p : Bool × α) :
    (BitstringEncoding.toEncoding (α := Bool × α)).encode p =
      true :: p.1 :: false :: BitstringEncoding.bitEncode p.2 := rfl

-- The looping machine. Stacks: the stacks of M and one helper stack.
-- Labels: the labels of M, then: none = read the header of the output of M,
-- some false = move the output stack of M to the helper stack,
-- some true = move the helper stack to the input stack of M.

variable (M : FinTM2) (eo : M.Γ M.k₁ ≃ Bool) (ei : M.Γ M.k₀ ≃ Bool)

abbrev KK : Type := M.K ⊕ Unit

abbrev LL : Type := M.Λ ⊕ Option Bool

abbrev VV : Type := M.σ × Option Bool

abbrev GG : KK M → Type := fun k =>
  Sum.casesOn (motive := fun _ => Type) k M.Γ (fun _ => Bool)

def liftM : TM2.Stmt M.Γ M.Λ M.σ → TM2.Stmt (GG M) (LL M) (VV M)
  | .push k f q => .push (Sum.inl k) (fun v => f v.1) (liftM q)
  | .peek k f q => .peek (Sum.inl k) (fun v o => (f v.1 o, v.2)) (liftM q)
  | .pop k f q => .pop (Sum.inl k) (fun v o => (f v.1 o, v.2)) (liftM q)
  | .load a q => .load (fun v => (a v.1, v.2)) (liftM q)
  | .branch f q₁ q₂ => .branch (fun v => f v.1) (liftM q₁) (liftM q₂)
  | .goto f => .goto (fun v => Sum.inl (f v.1))
  | .halt => .goto (fun _ => Sum.inr none)

def prog : LL M → TM2.Stmt (GG M) (LL M) (VV M)
  | Sum.inl l => liftM M (M.m l)
  | Sum.inr none =>
    .pop (Sum.inl M.k₁) (fun v (_ : Option (M.Γ M.k₁)) => v) <|
    .pop (Sum.inl M.k₁) (fun v (o : Option (M.Γ M.k₁)) => (v.1, o.map eo)) <|
    .pop (Sum.inl M.k₁) (fun v (_ : Option (M.Γ M.k₁)) => v) <|
      .branch (fun v => v.2 == some true)
        (.load (fun v => (v.1, none)) .halt)
        (.goto fun _ => Sum.inr (some false))
  | Sum.inr (some false) =>
    .pop (Sum.inl M.k₁) (fun v (o : Option (M.Γ M.k₁)) => (v.1, o.map eo)) <|
      .branch (fun v => v.2.isSome)
        (.push (Sum.inr ()) (fun v => v.2.getD false) <|
          .goto fun _ => Sum.inr (some false))
        (.goto fun _ => Sum.inr (some true))
  | Sum.inr (some true) =>
    .pop (Sum.inr ()) (fun v (o : Option Bool) => (v.1, o)) <|
      .branch (fun v => v.2.isSome)
        (.push (Sum.inl M.k₀) (fun v => ei.symm (v.2.getD false)) <|
          .goto fun _ => Sum.inr (some true))
        (.goto fun _ => Sum.inl M.main)

def Wh : FinTM2 :=
  letI := M.kFin
  letI := M.ΛFin
  letI := M.σFin
  { K := KK M
    k₀ := Sum.inl M.k₀
    k₁ := Sum.inl M.k₁
    Γ := GG M
    Λ := LL M
    main := Sum.inl M.main
    σ := VV M
    initialState := (M.initialState, none)
    Γk₀Fin := M.Γk₀Fin
    m := prog M eo ei }

def mk (SM : ∀ k, List (M.Γ k)) (a : List Bool) : ∀ k : KK M, List (GG M k)
  | Sum.inl k => SM k
  | Sum.inr _ => a

variable {M} {eo} {ei}

lemma upd_M (SM : ∀ k, List (M.Γ k)) (a : List Bool) (k : M.K)
    (v : List (GG M (Sum.inl k))) :
    Function.update (mk M SM a) (Sum.inl k) v = mk M (Function.update SM k v) a := by
  funext k'
  rcases k' with k' | k'
  · by_cases h : k' = k
    · subst h
      simp [Function.update, mk]
    · simp [Function.update, mk, h]
  · simp [Function.update, mk]

lemma upd_A (SM : ∀ k, List (M.Γ k)) (a : List Bool)
    (v : List (GG M (Sum.inr ()))) :
    Function.update (mk M SM a) (Sum.inr ()) v = mk M SM v := by
  funext k'
  rcases k' with k' | k'
  · simp [Function.update, mk]
  · simp [Function.update, mk]

-- Lifted configuration of M (helper stack empty, flag register empty).
def liftCfgM (c : TM2.Cfg M.Γ M.Λ M.σ) : (Wh M eo ei).Cfg :=
  ⟨some (c.l.elim (Sum.inr none) Sum.inl), (c.var, none), mk M c.stk []⟩

-- Configuration of the two transfer phases.
def cfg (b : Bool) (o : Option Bool) (SM : ∀ k, List (M.Γ k)) (a : List Bool) :
    (Wh M eo ei).Cfg :=
  ⟨some (Sum.inr (some b)), (M.initialState, o), mk M SM a⟩

-- Configuration just after M halted.
def post (SM : ∀ k, List (M.Γ k)) : (Wh M eo ei).Cfg :=
  ⟨some (Sum.inr none), (M.initialState, none), mk M SM []⟩

-- Halted configuration of the looping machine.
def fin (SM : ∀ k, List (M.Γ k)) : (Wh M eo ei).Cfg :=
  ⟨none, (M.initialState, none), mk M SM []⟩

-- Simulation of M.

lemma stepAux_liftM (q : TM2.Stmt M.Γ M.Λ M.σ) (v : M.σ) (S : ∀ k, List (M.Γ k)) :
    TM2.stepAux (liftM M q) (v, none) (mk M S []) =
      liftCfgM (eo := eo) (ei := ei) (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push k f q ih =>
    simp only [liftM, TM2.stepAux]
    rw [upd_M]
    exact ih _ _
  | peek k f q ih =>
    simp only [liftM, TM2.stepAux]
    exact ih _ _
  | pop k f q ih =>
    simp only [liftM, TM2.stepAux]
    rw [upd_M]
    exact ih _ _
  | load a q ih =>
    simp only [liftM, TM2.stepAux]
    exact ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [liftM, TM2.stepAux, ih₁, ih₂]
    cases f v <;> rfl
  | goto f => rfl
  | halt => rfl

lemma step_liftM {c c' : TM2.Cfg M.Γ M.Λ M.σ} (h : M.step c = some c') :
    (Wh M eo ei).step (liftCfgM c) = some (liftCfgM c') := by
  rcases c with ⟨_ | l, v, S⟩
  · exact absurd h (by simp [FinTM2.step, TM2.step])
  · have h' : some (TM2.stepAux (M.m l) v S) = some c' := h
    injection h' with h'
    subst h'
    show some (TM2.stepAux (liftM M (M.m l)) (v, none) (mk M S [])) = _
    exact congrArg some (stepAux_liftM (eo := eo) (ei := ei) (M.m l) v S)

lemma iterate_liftM (n : ℕ) (c c' : TM2.Cfg M.Γ M.Λ M.σ)
    (h : (flip bind M.step)^[n] (some c) = some c') :
    (flip bind (Wh M eo ei).step)^[n] (some (liftCfgM c)) = some (liftCfgM c') := by
  induction n generalizing c with
  | zero =>
    have h' : some c = some c' := h
    injection h' with h'
    subst h'
    rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply] at h ⊢
    change (flip bind M.step)^[n] (M.step c) = some c' at h
    change (flip bind (Wh M eo ei).step)^[n] ((Wh M eo ei).step (liftCfgM c)) = _
    cases hs : M.step c with
    | none =>
      rw [hs, iterate_none] at h
      exact absurd h (by simp)
    | some c₁ =>
      rw [hs] at h
      rw [step_liftM hs]
      exact ih c₁ h

-- The header-reading step.

lemma step_post_true (c1 c2 c3 : M.Γ M.k₁) (s : List (M.Γ M.k₁))
    (SM : ∀ k, List (M.Γ k)) (h : SM M.k₁ = c1 :: c2 :: c3 :: s) (hc : eo c2 = true) :
    (Wh M eo ei).step (post SM) = some (fin (Function.update SM M.k₁ s)) := by
  show some (TM2.stepAux (prog M eo ei (Sum.inr none)) (M.initialState, none)
    (mk M SM [])) = _
  simp [prog, TM2.stepAux, mk, upd_M, fin, h, hc]
  rfl

lemma step_post_false (c1 c2 c3 : M.Γ M.k₁) (s : List (M.Γ M.k₁))
    (SM : ∀ k, List (M.Γ k)) (h : SM M.k₁ = c1 :: c2 :: c3 :: s) (hc : eo c2 = false) :
    (Wh M eo ei).step (post SM) =
      some (cfg false (some false) (Function.update SM M.k₁ s) []) := by
  show some (TM2.stepAux (prog M eo ei (Sum.inr none)) (M.initialState, none)
    (mk M SM [])) = _
  simp [prog, TM2.stepAux, mk, upd_M, cfg, h, hc]
  rfl

-- One step of each transfer phase.

lemma step_mv1_cons (o : Option Bool) (c : M.Γ M.k₁) (s : List (M.Γ M.k₁))
    (SM : ∀ k, List (M.Γ k)) (a : List Bool) (h : SM M.k₁ = c :: s) :
    (Wh M eo ei).step (cfg false o SM a) =
      some (cfg false (some (eo c)) (Function.update SM M.k₁ s) (eo c :: a)) := by
  show some (TM2.stepAux (prog M eo ei (Sum.inr (some false)))
    (M.initialState, o) (mk M SM a)) = _
  simp [prog, TM2.stepAux, mk, upd_M, upd_A, cfg, h]
  rfl

lemma step_mv1_nil (o : Option Bool) (SM : ∀ k, List (M.Γ k)) (a : List Bool)
    (h : SM M.k₁ = []) :
    (Wh M eo ei).step (cfg false o SM a) =
      some (cfg true none (Function.update SM M.k₁ []) a) := by
  show some (TM2.stepAux (prog M eo ei (Sum.inr (some false)))
    (M.initialState, o) (mk M SM a)) = _
  simp [prog, TM2.stepAux, mk, upd_M, upd_A, cfg, h]
  rfl

lemma step_mv2_cons (o : Option Bool) (c : Bool) (SM : ∀ k, List (M.Γ k)) (a : List Bool) :
    (Wh M eo ei).step (cfg true o SM (c :: a)) =
      some (cfg true (some c) (Function.update SM M.k₀ (ei.symm c :: SM M.k₀)) a) := by
  show some (TM2.stepAux (prog M eo ei (Sum.inr (some true)))
    (M.initialState, o) (mk M SM (c :: a))) = _
  simp [prog, TM2.stepAux, mk, upd_M, upd_A, cfg]
  rfl

lemma step_mv2_nil (o : Option Bool) (SM : ∀ k, List (M.Γ k)) :
    (Wh M eo ei).step (cfg true o SM []) =
      some (liftCfgM ⟨some M.main, M.initialState, SM⟩) := by
  show some (TM2.stepAux (prog M eo ei (Sum.inr (some true)))
    (M.initialState, o) (mk M SM [])) = _
  simp [prog, TM2.stepAux, mk, upd_M, upd_A, liftCfgM]
  rfl

-- The two transfer phases.

lemma mv1_run (s : List (M.Γ M.k₁)) (o : Option Bool)
    (SM : ∀ k, List (M.Γ k)) (a : List Bool) (h : SM M.k₁ = s) :
    RIn (Wh M eo ei).step (cfg false o SM a)
      (some (cfg true none (Function.update SM M.k₁ []) ((s.map eo).reverse ++ a)))
      (s.length + 1) := by
  induction s generalizing o SM a with
  | nil => exact RIn.single (step_mv1_nil o SM a h)
  | cons c s ih =>
    have h1 := RIn.single (step_mv1_cons (eo := eo) (ei := ei) o c s SM a h)
    have h2 := ih (some (eo c)) (Function.update SM M.k₁ s) (eo c :: a)
      (Function.update_self _ _ _)
    have := RIn.trans h1 h2
    simp only [Function.update_idem] at this
    simpa [List.reverse_cons, List.append_assoc, Nat.add_comm] using this

lemma mv2_run (a : List Bool) (o : Option Bool) (SM : ∀ k, List (M.Γ k)) :
    RIn (Wh M eo ei).step (cfg true o SM a)
      (some (liftCfgM ⟨some M.main, M.initialState,
        Function.update SM M.k₀ ((a.map ei.symm).reverse ++ SM M.k₀)⟩))
      (a.length + 1) := by
  induction a generalizing o SM with
  | nil =>
    simp only [List.map_nil, List.reverse_nil, List.nil_append, Function.update_eq_self]
    exact RIn.single (step_mv2_nil o SM)
  | cons c a ih =>
    have := RIn.trans (RIn.single (step_mv2_cons (eo := eo) (ei := ei) o c SM a))
      (ih (some c) _)
    simp only [Function.update_self, Function.update_idem] at this
    simpa [List.reverse_cons, List.append_assoc, Nat.add_comm] using this

-- Initial and final configurations.

lemma initList_stk (M : FinTM2) (s : List (M.Γ M.k₀)) :
    (initList M s).stk = Function.update (fun _ => []) M.k₀ s := by
  funext k
  by_cases h : k = M.k₀
  · subst h
    simp [initList]
  · simp [initList, h]

lemma haltList_stk_self (M : FinTM2) (s : List (M.Γ M.k₁)) :
    (haltList M s).stk M.k₁ = s := by
  simp [haltList]

lemma haltList_stk_update (M : FinTM2) (s : List (M.Γ M.k₁)) :
    Function.update (haltList M s).stk M.k₁ [] = fun _ => [] := by
  funext k
  by_cases h : k = M.k₁
  · subst h
    simp
  · simp [haltList, h]

lemma haltList_stk_upd (M : FinTM2) (s t : List (M.Γ M.k₁)) :
    Function.update (haltList M s).stk M.k₁ t = (haltList M t).stk := by
  funext k
  by_cases h : k = M.k₁
  · subst h
    simp [haltList]
  · simp [haltList, h]

lemma initList_Wh (s : List (M.Γ M.k₀)) :
    initList (Wh M eo ei) s = liftCfgM (initList M s) := by
  simp only [initList, liftCfgM]
  congr 1
  funext k
  rcases k with k | k
  · by_cases h : k = M.k₀
    · subst h
      simp [mk]
      split
      · rfl
      · rename_i hne
        exact absurd rfl hne
    · simp [mk, h]
      split
      · rename_i heq
        exact absurd (Sum.inl_injective (heq : (Sum.inl k : KK M) = Sum.inl M.k₀)) h
      · rfl
  · rfl

lemma fin_haltList (s : List (M.Γ M.k₁)) :
    fin (eo := eo) (ei := ei) (haltList M s).stk = haltList (Wh M eo ei) s := by
  simp only [fin, haltList]
  congr 1
  funext k
  rcases k with k | k
  · by_cases h : k = M.k₁
    · subst h
      simp [mk]
      split
      · rfl
      · rename_i hne
        exact absurd rfl hne
    · simp [mk, h]
      split
      · rename_i heq
        exact absurd (Sum.inl_injective (heq : (Sum.inl k : KK M) = Sum.inl M.k₁)) h
      · rfl
  · rfl

-- One round of the loop.

lemma run_M {s : List (M.Γ M.k₀)} {out : List (M.Γ M.k₁)} {T : ℕ}
    (h : TM2OutputsInTime M s (some out) T) :
    RIn (Wh M eo ei).step (liftCfgM (initList M s))
      (some (post (haltList M out).stk)) T := by
  obtain ⟨⟨n, hn⟩, hle⟩ := h
  exact ⟨n, hle, iterate_liftM n (initList M s) (haltList M out) hn⟩

lemma round_true {s : List (M.Γ M.k₀)} {r : List Bool} {T : ℕ}
    (h : TM2OutputsInTime M s (some (List.map eo.symm (true :: true :: false :: r))) T) :
    RIn (Wh M eo ei).step (liftCfgM (initList M s))
      (some (haltList (Wh M eo ei) (List.map eo.symm r))) (T + 1) := by
  have a1 := run_M (eo := eo) (ei := ei) h
  have hs : (haltList M (List.map eo.symm (true :: true :: false :: r))).stk M.k₁ =
      eo.symm true :: eo.symm true :: eo.symm false :: List.map eo.symm r := by
    rw [haltList_stk_self]
    rfl
  have a2 := RIn.single (step_post_true (eo := eo) (ei := ei) _ _ _ _ _ hs (by simp))
  rw [haltList_stk_upd, fin_haltList] at a2
  exact a1.trans a2

lemma round_false {s : List (M.Γ M.k₀)} {r : List Bool} {T : ℕ}
    (h : TM2OutputsInTime M s (some (List.map eo.symm (true :: false :: false :: r))) T) :
    RIn (Wh M eo ei).step (liftCfgM (initList M s))
      (some (liftCfgM (initList M (List.map ei.symm r))))
      (T + 1 + ((r.length + 1) + (r.length + 1))) := by
  have a1 := run_M (eo := eo) (ei := ei) h
  have hs : (haltList M (List.map eo.symm (true :: false :: false :: r))).stk M.k₁ =
      eo.symm true :: eo.symm false :: eo.symm false :: List.map eo.symm r := by
    rw [haltList_stk_self]
    rfl
  have a2 := RIn.single (step_post_false (eo := eo) (ei := ei) _ _ _ _ _ hs (by simp))
  rw [haltList_stk_upd] at a2
  have a3 := mv1_run (eo := eo) (ei := ei) (List.map eo.symm r) (some false)
    (haltList M (List.map eo.symm r)).stk [] (haltList_stk_self M _)
  rw [haltList_stk_update] at a3
  have a4 := mv2_run (eo := eo) (ei := ei) ((List.map eo (List.map eo.symm r)).reverse ++ [])
    none (fun _ => [])
  have hcfg : (List.map ei.symm ((List.map eo (List.map eo.symm r)).reverse ++ [])).reverse ++ [] =
      List.map ei.symm r := by
    simp [List.map_reverse]
  have hinit : (⟨some M.main, M.initialState,
      Function.update (fun _ => []) M.k₀ (List.map ei.symm r)⟩ : TM2.Cfg M.Γ M.Λ M.σ) =
      initList M (List.map ei.symm r) := by
    have : initList M (List.map ei.symm r) =
        ⟨some M.main, M.initialState, (initList M (List.map ei.symm r)).stk⟩ := rfl
    rw [this, initList_stk]
  rw [hcfg, hinit] at a4
  have hlen1 : (List.map eo.symm r).length = r.length := by simp
  have hlen2 : ((List.map eo (List.map eo.symm r)).reverse ++ []).length = r.length := by simp
  rw [hlen1] at a3
  rw [hlen2] at a4
  exact (a1.trans a2).trans (a3.trans a4)

-- The whole loop, by induction on the number of rounds.

lemma loop_run {α : Type} [BitstringEncoding α] (F : α → Bool × α)
    (Mc : TM2ComputableInPolyTime (BitstringEncoding.toEncoding (α := α)).encode
      (BitstringEncoding.toEncoding (α := Bool × α)).encode F) (L : ℕ) (n : ℕ) :
    ∀ a : α,
      (∀ i ≤ n, (BitstringEncoding.bitEncode ((fun a => (F a).2)^[i] a)).length ≤ L) →
      (∀ i < n, (F ((fun a => (F a).2)^[i] a)).1 = false) →
      (F ((fun a => (F a).2)^[n] a)).1 = true →
      RIn (Wh Mc.tm Mc.outputAlphabet Mc.inputAlphabet).step
        (liftCfgM (initList Mc.tm
          (List.map Mc.inputAlphabet.symm (BitstringEncoding.bitEncode a))))
        (some (haltList (Wh Mc.tm Mc.outputAlphabet Mc.inputAlphabet)
          (List.map Mc.outputAlphabet.symm
            (BitstringEncoding.bitEncode (F ((fun a => (F a).2)^[n] a)).2))))
        ((n + 1) * (Mc.time.eval L + 2 * L + 3)) := by
  induction n with
  | zero =>
    intro a hL _ htrue
    have h0 : (F a).1 = true := htrue
    have hlen : (BitstringEncoding.bitEncode a).length ≤ L := hL 0 le_rfl
    have hM : TM2OutputsInTime Mc.tm
        (List.map Mc.inputAlphabet.symm (BitstringEncoding.bitEncode a))
        (some (List.map Mc.outputAlphabet.symm
          (true :: true :: false :: BitstringEncoding.bitEncode (F a).2)))
        (Mc.time.eval (BitstringEncoding.bitEncode a).length) := by
      have := Mc.outputsFun a
      rw [enc_pair, h0] at this
      exact this
    have hr := round_true (ei := Mc.inputAlphabet) hM
    have ht := eval_mono Mc.time hlen
    exact hr.mono (by omega)
  | succ n ih =>
    intro a hL hfalse htrue
    have h0 : (F a).1 = false := hfalse 0 (by omega)
    have hlen : (BitstringEncoding.bitEncode a).length ≤ L := hL 0 (by omega)
    have hlen' : (BitstringEncoding.bitEncode (F a).2).length ≤ L := hL 1 (by omega)
    have hM : TM2OutputsInTime Mc.tm
        (List.map Mc.inputAlphabet.symm (BitstringEncoding.bitEncode a))
        (some (List.map Mc.outputAlphabet.symm
          (true :: false :: false :: BitstringEncoding.bitEncode (F a).2)))
        (Mc.time.eval (BitstringEncoding.bitEncode a).length) := by
      have := Mc.outputsFun a
      rw [enc_pair, h0] at this
      exact this
    have hr := round_false (ei := Mc.inputAlphabet) hM
    have hi := ih (F a).2 (fun i hi => hL (i + 1) (by omega))
      (fun i hi => hfalse (i + 1) (by omega)) htrue
    have ht := eval_mono Mc.time hlen
    have hmul : (n + 1 + 1) * (Mc.time.eval L + 2 * L + 3) =
        (n + 1) * (Mc.time.eval L + 2 * L + 3) + (Mc.time.eval L + 2 * L + 3) := by ring
    refine (hr.trans hi).mono ?_
    rw [hmul]
    generalize (n + 1) * (Mc.time.eval L + 2 * L + 3) = Y
    omega

end Erdos78While

open Erdos78While

-- Polynomial-time computable functions are closed under polynomially bounded
-- WHILE-iteration.
theorem Erdos78While.while_polyTime {α : Type} [BitstringEncoding α] (F : α → Bool × α)
    (hF : IsPolyTime F) (pT pB : Polynomial ℕ) (G : α → α)
    (hG : ∀ x : α, ∃ n : ℕ, n ≤ pT.eval (BitstringEncoding.bitEncode x).length ∧
      (∀ i ≤ n, (BitstringEncoding.bitEncode ((fun a => (F a).2)^[i] x)).length ≤
        pB.eval (BitstringEncoding.bitEncode x).length) ∧
      (∀ i < n, (F ((fun a => (F a).2)^[i] x)).1 = false) ∧
      (F ((fun a => (F a).2)^[n] x)).1 = true ∧
      G x = (F ((fun a => (F a).2)^[n] x)).2) :
    IsPolyTime G := by
  obtain ⟨Mc⟩ := hF
  refine ⟨{ tm := Wh Mc.tm Mc.outputAlphabet Mc.inputAlphabet
            inputAlphabet := Mc.inputAlphabet
            outputAlphabet := Mc.outputAlphabet
            time := (pT + 1) * (Mc.time.comp pB + Polynomial.C 2 * pB + Polynomial.C 3)
            outputsFun := fun x => ?_ }⟩
  exact Classical.choice (by
    obtain ⟨n, hn, hB, hfl, htr, hGx⟩ := hG x
    have hrun := loop_run F Mc (pB.eval (BitstringEncoding.bitEncode x).length) n x hB hfl htr
    rw [← initList_Wh, ← hGx] at hrun
    have hb : (n + 1) * (Mc.time.eval (pB.eval (BitstringEncoding.bitEncode x).length) +
        2 * pB.eval (BitstringEncoding.bitEncode x).length + 3) ≤
        ((pT + 1) * (Mc.time.comp pB + Polynomial.C 2 * pB + Polynomial.C 3)).eval
          (BitstringEncoding.bitEncode x).length := by
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_one, Polynomial.eval_comp]
      exact Nat.mul_le_mul_right _ (by omega)
    obtain ⟨m, hle, he⟩ := hrun.mono hb
    exact ⟨⟨⟨m, he⟩, hle⟩⟩)
end

-- ===== part: Prim1 =====
section
open ComplexityTheory
open Turing Computability

-- Toolkit facts on polynomial-time computability in the FinTM2 model:
-- second projection, constant functions and selection by a Boolean flag.
-- Mathlib has no closure lemmas for poly-time machines, so each machine is built by hand.
-- All machines have two stacks of bits: stack false is the main stack (input and output),
-- stack true is a scratch stack. The finite state is the last popped symbol.

namespace Erdos78Prim1

-- Reachability of a configuration within a step budget, as a Prop.

def RIn {σ : Type} (f : σ → Option σ) (a : σ) (b : Option σ) (m : ℕ) : Prop :=
  ∃ n ≤ m, (flip bind f)^[n] (some a) = b

lemma RIn.single {σ : Type} {f : σ → Option σ} {a b : σ} (h : f a = some b) :
    RIn f a (some b) 1 :=
  ⟨1, le_rfl, h⟩

lemma RIn.trans {σ : Type} {f : σ → Option σ} {a b : σ} {c : Option σ} {m₁ m₂ : ℕ}
    (h₁ : RIn f a (some b) m₁) (h₂ : RIn f b c m₂) : RIn f a c (m₁ + m₂) := by
  obtain ⟨n₁, hn₁, e₁⟩ := h₁
  obtain ⟨n₂, hn₂, e₂⟩ := h₂
  refine ⟨n₂ + n₁, by omega, ?_⟩
  rw [Function.iterate_add_apply, e₁, e₂]

lemma RIn.mono {σ : Type} {f : σ → Option σ} {a : σ} {b : Option σ} {m m' : ℕ}
    (h : RIn f a b m) (hm : m ≤ m') : RIn f a b m' := by
  obtain ⟨n, hn, e⟩ := h
  exact ⟨n, hn.trans hm, e⟩

-- A two-stack machine over bits with label type L.

def mach (L : Type) [Fintype L] (main : L)
    (prog : L → TM2.Stmt (fun _ : Bool => Bool) L (Option Bool)) : FinTM2 :=
  { K := Bool
    k₀ := false
    k₁ := false
    Γ := fun _ => Bool
    Λ := L
    main := main
    σ := Option Bool
    initialState := none
    Γk₀Fin := inferInstanceAs (Fintype Bool)
    m := prog }

def mk (i a : List Bool) : ∀ k : Bool, List ((fun _ : Bool => Bool) k)
  | false => i
  | true => a

lemma upd_main (i a : List Bool) (i' : List Bool) :
    Function.update (mk i a) false i' = mk i' a := by
  funext k
  cases k <;> simp [Function.update, mk]

lemma upd_aux (i a : List Bool) (a' : List Bool) :
    Function.update (mk i a) true a' = mk i a' := by
  funext k
  cases k <;> simp [Function.update, mk]

def cfg {L : Type} (l : Option L) (o : Option Bool) (i a : List Bool) :
    TM2.Cfg (fun _ : Bool => Bool) L (Option Bool) :=
  ⟨l, o, mk i a⟩

/-- The step function of a program, with the configuration type spelled out. -/
def stp {L : Type} (prog : L → TM2.Stmt (fun _ : Bool => Bool) L (Option Bool)) :
    TM2.Cfg (fun _ : Bool => Bool) L (Option Bool) →
      Option (TM2.Cfg (fun _ : Bool => Bool) L (Option Bool)) :=
  TM2.step prog

section generic

variable {L : Type} [Fintype L] (main : L)
  (prog : L → TM2.Stmt (fun _ : Bool => Bool) L (Option Bool))

lemma initList_mach (l : List Bool) :
    initList (mach L main prog) l = cfg (some main) none l [] := by
  simp only [initList, cfg]
  congr 1
  funext k
  cases k <;> rfl

lemma haltList_mach (l : List Bool) :
    haltList (mach L main prog) l = cfg none none l [] := by
  simp only [haltList, cfg]
  congr 1
  funext k
  cases k <;> rfl

/-- A machine mapping encodings to encodings within a polynomial step budget gives IsPolyTime. -/
lemma polyTime_of_run {α β : Type} [BitstringEncoding α] [BitstringEncoding β] (f : α → β)
    (p : Polynomial ℕ)
    (h : ∀ x : α, RIn (stp prog)
      (cfg (some main) none (BitstringEncoding.bitEncode x) [])
      (some (cfg none none (BitstringEncoding.bitEncode (f x)) []))
      (p.eval (BitstringEncoding.bitEncode x).length)) :
    IsPolyTime f := by
  refine ⟨{ tm := mach L main prog
            inputAlphabet := Equiv.refl Bool
            outputAlphabet := Equiv.refl Bool
            time := p
            outputsFun := fun x => ?_ }⟩
  have key : ∀ l l' : List Bool, l = BitstringEncoding.bitEncode x →
      l' = BitstringEncoding.bitEncode (f x) →
      TM2OutputsInTime (mach L main prog) l (some l')
        (p.eval (BitstringEncoding.bitEncode x).length) := by
    rintro l l' rfl rfl
    exact Classical.choice (by
      have h' : RIn (mach L main prog).step
          (initList (mach L main prog) (BitstringEncoding.bitEncode x))
          (some (haltList (mach L main prog) (BitstringEncoding.bitEncode (f x))))
          (p.eval (BitstringEncoding.bitEncode x).length) := by
        rw [initList_mach, haltList_mach]
        exact h x
      obtain ⟨n, hle, he⟩ := h'
      exact ⟨⟨⟨n, he⟩, hle⟩⟩)
  exact key _ _ (List.map_id _) (List.map_id _)

end generic

lemma eval_X_add_one (n : ℕ) : (Polynomial.X + 1 : Polynomial ℕ).eval n = n + 1 := by
  simp

-- Second projection: pop the first self-delimiting block, keep the rest.

def progSnd : Unit → TM2.Stmt (fun _ : Bool => Bool) Unit (Option Bool)
  | _ =>
    .pop false (fun _ o => o) <|
      .branch (fun v => v == some true)
        (.pop false (fun _ o => o) <| .goto fun _ => ())
        (.load (fun _ => none) <| .halt)

lemma step_snd_true (o : Option Bool) (c : Bool) (rest a : List Bool) :
    (stp progSnd) (cfg (some ()) o (true :: c :: rest) a) =
      some (cfg (some ()) (some c) rest a) := by
  show some (TM2.stepAux (progSnd ()) o (mk (true :: c :: rest) a)) = _
  simp [progSnd, TM2.stepAux, mk, upd_main, cfg]

lemma step_snd_false (o : Option Bool) (rest a : List Bool) :
    (stp progSnd) (cfg (some ()) o (false :: rest) a) =
      some (cfg none none rest a) := by
  show some (TM2.stepAux (progSnd ()) o (mk (false :: rest) a)) = _
  simp [progSnd, TM2.stepAux, mk, upd_main, cfg]

lemma snd_run (s rest a : List Bool) (o : Option Bool) :
    RIn (stp progSnd) (cfg (some ()) o (BitstringEncoding.delimit s ++ rest) a)
      (some (cfg none none rest a)) (s.length + 1) := by
  induction s generalizing o with
  | nil =>
    have := RIn.single (step_snd_false o rest a)
    simpa [BitstringEncoding.delimit] using this
  | cons c s ih =>
    have h1 := RIn.single (step_snd_true o c (BitstringEncoding.delimit s ++ rest) a)
    have h2 := ih (some c)
    have := RIn.trans h1 h2
    simpa [BitstringEncoding.delimit, Nat.add_comm] using this

/-- The second projection of a pair is computable in polynomial time. -/
theorem snd_polyTime {α β : Type} [BitstringEncoding α] [BitstringEncoding β] :
    IsPolyTime (Prod.snd : α × β → β) := by
  refine polyTime_of_run () progSnd _ (Polynomial.X + 1) fun x => ?_
  have henc : BitstringEncoding.bitEncode x =
      BitstringEncoding.delimit (BitstringEncoding.bitEncode x.1) ++
        BitstringEncoding.bitEncode x.2 := rfl
  rw [henc, eval_X_add_one]
  refine (snd_run _ _ [] none).mono ?_
  simp only [List.length_append, BitstringEncoding.length_delimit]
  omega

-- Selection: the input is a flag and two blocks, the output is one of the blocks.
-- Labels: none reads the header; some (false, false) skips the first block and halts;
-- some (false, true) moves the payload of the first block to the scratch stack;
-- some (true, false) erases the rest of the input; some (true, true) pours the scratch
-- stack back on the main stack.

def progSel : Option (Bool × Bool) → TM2.Stmt (fun _ : Bool => Bool) (Option (Bool × Bool))
    (Option Bool)
  | none =>
    .pop false (fun _ o => o) <|
      .pop false (fun _ o => o) <|
        .branch (fun v => v == some true)
          (.pop false (fun v _ => v) <| .goto fun _ => some (false, true))
          (.pop false (fun v _ => v) <| .goto fun _ => some (false, false))
  | some (false, false) =>
    .pop false (fun _ o => o) <|
      .branch (fun v => v == some true)
        (.pop false (fun _ o => o) <| .goto fun _ => some (false, false))
        (.load (fun _ => none) <| .halt)
  | some (false, true) =>
    .pop false (fun _ o => o) <|
      .branch (fun v => v == some true)
        (.pop false (fun _ o => o) <|
          .push true (fun v => v.getD false) <| .goto fun _ => some (false, true))
        (.goto fun _ => some (true, false))
  | some (true, false) =>
    .pop false (fun _ o => o) <|
      .branch (fun v => v.isSome)
        (.goto fun _ => some (true, false))
        (.goto fun _ => some (true, true))
  | some (true, true) =>
    .pop true (fun _ o => o) <|
      .branch (fun v => v.isSome)
        (.push false (fun v => v.getD false) <| .goto fun _ => some (true, true))
        (.load (fun _ => none) <| .halt)

lemma step_sel_hdr_true (o : Option Bool) (rest a : List Bool) :
    (stp progSel) (cfg (some none) o (true :: true :: false :: rest) a) =
      some (cfg (some (some (false, true))) (some true) rest a) := by
  show some (TM2.stepAux (progSel none) o (mk (true :: true :: false :: rest) a)) = _
  simp [progSel, TM2.stepAux, mk, upd_main, cfg]

lemma step_sel_hdr_false (o : Option Bool) (rest a : List Bool) :
    (stp progSel) (cfg (some none) o (true :: false :: false :: rest) a) =
      some (cfg (some (some (false, false))) (some false) rest a) := by
  show some (TM2.stepAux (progSel none) o (mk (true :: false :: false :: rest) a)) = _
  simp [progSel, TM2.stepAux, mk, upd_main, cfg]

lemma step_sel_skip_true (o : Option Bool) (c : Bool) (rest a : List Bool) :
    (stp progSel) (cfg (some (some (false, false))) o (true :: c :: rest) a) =
      some (cfg (some (some (false, false))) (some c) rest a) := by
  show some (TM2.stepAux (progSel (some (false, false))) o (mk (true :: c :: rest) a)) = _
  simp [progSel, TM2.stepAux, mk, upd_main, cfg]

lemma step_sel_skip_false (o : Option Bool) (rest a : List Bool) :
    (stp progSel) (cfg (some (some (false, false))) o (false :: rest) a) =
      some (cfg none none rest a) := by
  show some (TM2.stepAux (progSel (some (false, false))) o (mk (false :: rest) a)) = _
  simp [progSel, TM2.stepAux, mk, upd_main, cfg]

lemma step_sel_parse_true (o : Option Bool) (c : Bool) (rest a : List Bool) :
    (stp progSel) (cfg (some (some (false, true))) o (true :: c :: rest) a) =
      some (cfg (some (some (false, true))) (some c) rest (c :: a)) := by
  show some (TM2.stepAux (progSel (some (false, true))) o (mk (true :: c :: rest) a)) = _
  simp [progSel, TM2.stepAux, mk, upd_main, upd_aux, cfg]

lemma step_sel_parse_false (o : Option Bool) (rest a : List Bool) :
    (stp progSel) (cfg (some (some (false, true))) o (false :: rest) a) =
      some (cfg (some (some (true, false))) (some false) rest a) := by
  show some (TM2.stepAux (progSel (some (false, true))) o (mk (false :: rest) a)) = _
  simp [progSel, TM2.stepAux, mk, upd_main, upd_aux, cfg]

lemma step_sel_erase_cons (o : Option Bool) (c : Bool) (i a : List Bool) :
    (stp progSel) (cfg (some (some (true, false))) o (c :: i) a) =
      some (cfg (some (some (true, false))) (some c) i a) := by
  show some (TM2.stepAux (progSel (some (true, false))) o (mk (c :: i) a)) = _
  simp [progSel, TM2.stepAux, mk, upd_main, cfg]

lemma step_sel_erase_nil (o : Option Bool) (a : List Bool) :
    (stp progSel) (cfg (some (some (true, false))) o [] a) =
      some (cfg (some (some (true, true))) none [] a) := by
  show some (TM2.stepAux (progSel (some (true, false))) o (mk [] a)) = _
  simp [progSel, TM2.stepAux, mk, upd_main, cfg]

lemma step_sel_pour_cons (o : Option Bool) (c : Bool) (i a : List Bool) :
    (stp progSel) (cfg (some (some (true, true))) o i (c :: a)) =
      some (cfg (some (some (true, true))) (some c) (c :: i) a) := by
  show some (TM2.stepAux (progSel (some (true, true))) o (mk i (c :: a))) = _
  simp [progSel, TM2.stepAux, mk, upd_main, upd_aux, cfg]

lemma step_sel_pour_nil (o : Option Bool) (i : List Bool) :
    (stp progSel) (cfg (some (some (true, true))) o i []) =
      some (cfg none none i []) := by
  show some (TM2.stepAux (progSel (some (true, true))) o (mk i [])) = _
  simp [progSel, TM2.stepAux, mk, upd_main, upd_aux, cfg]

lemma sel_skip_run (s rest a : List Bool) (o : Option Bool) :
    RIn (stp progSel)
      (cfg (some (some (false, false))) o (BitstringEncoding.delimit s ++ rest) a)
      (some (cfg none none rest a)) (s.length + 1) := by
  induction s generalizing o with
  | nil =>
    have := RIn.single (step_sel_skip_false o rest a)
    simpa [BitstringEncoding.delimit] using this
  | cons c s ih =>
    have h1 := RIn.single (step_sel_skip_true o c (BitstringEncoding.delimit s ++ rest) a)
    have h2 := ih (some c)
    have := RIn.trans h1 h2
    simpa [BitstringEncoding.delimit, Nat.add_comm] using this

lemma sel_parse_run (s rest a : List Bool) (o : Option Bool) :
    RIn (stp progSel)
      (cfg (some (some (false, true))) o (BitstringEncoding.delimit s ++ rest) a)
      (some (cfg (some (some (true, false))) (some false) rest (s.reverse ++ a)))
      (s.length + 1) := by
  induction s generalizing a o with
  | nil =>
    have := RIn.single (step_sel_parse_false o rest a)
    simpa [BitstringEncoding.delimit] using this
  | cons c s ih =>
    have h1 := RIn.single (step_sel_parse_true o c (BitstringEncoding.delimit s ++ rest) a)
    have h2 := ih (c :: a) (some c)
    have := RIn.trans h1 h2
    simpa [BitstringEncoding.delimit, List.reverse_cons, List.append_assoc, Nat.add_comm]
      using this

lemma sel_erase_run (i a : List Bool) (o : Option Bool) :
    RIn (stp progSel) (cfg (some (some (true, false))) o i a)
      (some (cfg (some (some (true, true))) none [] a)) (i.length + 1) := by
  induction i generalizing o with
  | nil => exact RIn.single (step_sel_erase_nil o a)
  | cons c i ih =>
    have := RIn.trans (RIn.single (step_sel_erase_cons o c i a)) (ih (some c))
    simpa [Nat.add_comm] using this

lemma sel_pour_run (i a : List Bool) (o : Option Bool) :
    RIn (stp progSel) (cfg (some (some (true, true))) o i a)
      (some (cfg none none (a.reverse ++ i) [])) (a.length + 1) := by
  induction a generalizing o i with
  | nil => exact RIn.single (step_sel_pour_nil o i)
  | cons c a ih =>
    have := RIn.trans (RIn.single (step_sel_pour_cons o c i a)) (ih (c :: i) (some c))
    simpa [List.reverse_cons, List.append_assoc, Nat.add_comm] using this

lemma sel_run_true (s t : List Bool) :
    RIn (stp progSel)
      (cfg (some none) none (true :: true :: false :: (BitstringEncoding.delimit s ++ t)) [])
      (some (cfg none none s [])) (2 * s.length + t.length + 4) := by
  have h1 := RIn.single (step_sel_hdr_true none (BitstringEncoding.delimit s ++ t) [])
  have h2 := sel_parse_run s t [] (some true)
  have h3 := sel_erase_run t (s.reverse ++ []) (some false)
  have h4 := sel_pour_run [] (s.reverse ++ []) none
  have h := ((h1.trans h2).trans h3).trans h4
  simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at h
  exact h.mono (by omega)

lemma sel_run_false (s t : List Bool) :
    RIn (stp progSel)
      (cfg (some none) none (true :: false :: false :: (BitstringEncoding.delimit s ++ t)) [])
      (some (cfg none none t [])) (s.length + 2) := by
  have h1 := RIn.single (step_sel_hdr_false none (BitstringEncoding.delimit s ++ t) [])
  have h2 := sel_skip_run s t [] (some false)
  exact (h1.trans h2).mono (by omega)

/-- Selecting one of two values by a Boolean flag is computable in polynomial time. -/
theorem sel_polyTime {β : Type} [BitstringEncoding β] :
    IsPolyTime (fun p : Bool × β × β => if p.1 then p.2.1 else p.2.2) := by
  refine polyTime_of_run none progSel _ (Polynomial.X + 1) fun x => ?_
  obtain ⟨flag, y, z⟩ := x
  have henc : BitstringEncoding.bitEncode (flag, y, z) =
      true :: flag :: false :: (BitstringEncoding.delimit (BitstringEncoding.bitEncode y) ++
        BitstringEncoding.bitEncode z) := rfl
  rw [henc, eval_X_add_one]
  cases flag
  · refine (sel_run_false _ _).mono ?_
    simp only [List.length_cons, List.length_append, BitstringEncoding.length_delimit]
    omega
  · refine (sel_run_true _ _).mono ?_
    simp only [List.length_cons, List.length_append, BitstringEncoding.length_delimit]
    omega

-- Constant functions: erase the input, then push the fixed output in one step.

def pushAll {L : Type} : List Bool → TM2.Stmt (fun _ : Bool => Bool) L (Option Bool) →
    TM2.Stmt (fun _ : Bool => Bool) L (Option Bool)
  | [], q => q
  | b :: l, q => .push false (fun _ => b) (pushAll l q)

lemma stepAux_pushAll {L : Type} (w : List Bool)
    (q : TM2.Stmt (fun _ : Bool => Bool) L (Option Bool)) (v : Option Bool) (i a : List Bool) :
    TM2.stepAux (pushAll w q) v (mk i a) = TM2.stepAux q v (mk (w.reverse ++ i) a) := by
  induction w generalizing i with
  | nil => rfl
  | cons b w ih =>
    have h : TM2.stepAux (pushAll (b :: w) q) v (mk i a) =
        TM2.stepAux (pushAll w q) v (mk (b :: i) a) := by
      simp [pushAll, TM2.stepAux, mk, upd_main]
    rw [h, ih]
    simp [List.reverse_cons, List.append_assoc]

def progConst (w : List Bool) : Unit → TM2.Stmt (fun _ : Bool => Bool) Unit (Option Bool)
  | _ =>
    .pop false (fun _ o => o) <|
      .branch (fun v => v.isSome)
        (.goto fun _ => ())
        (pushAll w (.load (fun _ => none) <| .halt))

lemma step_const_cons (w : List Bool) (o : Option Bool) (c : Bool) (i a : List Bool) :
    (stp (progConst w)) (cfg (some ()) o (c :: i) a) =
      some (cfg (some ()) (some c) i a) := by
  show some (TM2.stepAux (progConst w ()) o (mk (c :: i) a)) = _
  simp [progConst, TM2.stepAux, mk, upd_main, cfg]

lemma step_const_nil (w : List Bool) (o : Option Bool) (a : List Bool) :
    (stp (progConst w)) (cfg (some ()) o [] a) =
      some (cfg none none w.reverse a) := by
  show some (TM2.stepAux (progConst w ()) o (mk [] a)) = _
  have h : TM2.stepAux (progConst w ()) o (mk [] a) =
      TM2.stepAux (pushAll w (.load (fun _ => none) <| .halt)) none (mk [] a) := by
    simp [progConst, TM2.stepAux, mk, upd_main]
  rw [h, stepAux_pushAll]
  simp [TM2.stepAux, cfg]

lemma const_run (w i a : List Bool) (o : Option Bool) :
    RIn (stp (progConst w)) (cfg (some ()) o i a)
      (some (cfg none none w.reverse a)) (i.length + 1) := by
  induction i generalizing o with
  | nil => exact RIn.single (step_const_nil w o a)
  | cons c i ih =>
    have := RIn.trans (RIn.single (step_const_cons w o c i a)) (ih (some c))
    simpa [Nat.add_comm] using this

/-- Constant functions are computable in polynomial time. -/
theorem const_polyTime {α β : Type} [BitstringEncoding α] [BitstringEncoding β] (c : β) :
    IsPolyTime (fun _ : α => c) := by
  refine polyTime_of_run () (progConst (BitstringEncoding.bitEncode c).reverse) _
    (Polynomial.X + 1) fun x => ?_
  rw [eval_X_add_one]
  have h := const_run (BitstringEncoding.bitEncode c).reverse (BitstringEncoding.bitEncode x)
    [] none
  rw [List.reverse_reverse] at h
  exact h

end Erdos78Prim1
end

-- ===== part: Prim2 =====
section
open ComplexityTheory
open Turing Computability

-- Toolkit: five basic bit operations on natural numbers are computable in polynomial time
-- (doubling, doubling plus one, halving, parity test, zero test).
-- Mathlib has no such lemmas, so one small generic machine is built by hand and used five times.
-- Two stacks: the main stack (input and output) and a scratch stack.
-- The machine pops the first input symbol and emits a short fixed list that depends on it.
-- In keep mode the rest of the input stays where it is and the run takes one step.
-- In drop mode the rest of the input is erased, and the emitted list (first written on the
-- scratch stack) is poured back on the main stack.

namespace Erdos78Prim2

-- Reachability of a configuration within a step budget, as a Prop.

def RIn {σ : Type} (f : σ → Option σ) (a : σ) (b : Option σ) (m : ℕ) : Prop :=
  ∃ n ≤ m, (flip bind f)^[n] (some a) = b

lemma RIn.single {σ : Type} {f : σ → Option σ} {a b : σ} (h : f a = some b) :
    RIn f a (some b) 1 :=
  ⟨1, le_rfl, h⟩

lemma RIn.trans {σ : Type} {f : σ → Option σ} {a b : σ} {c : Option σ} {m₁ m₂ : ℕ}
    (h₁ : RIn f a (some b) m₁) (h₂ : RIn f b c m₂) : RIn f a c (m₁ + m₂) := by
  obtain ⟨n₁, hn₁, e₁⟩ := h₁
  obtain ⟨n₂, hn₂, e₂⟩ := h₂
  refine ⟨n₂ + n₁, by omega, ?_⟩
  rw [Function.iterate_add_apply, e₁, e₂]

lemma RIn.mono {σ : Type} {f : σ → Option σ} {a : σ} {b : Option σ} {m m' : ℕ}
    (h : RIn f a b m) (hm : m ≤ m') : RIn f a b m' := by
  obtain ⟨n, hn, e⟩ := h
  exact ⟨n, hn.trans hm, e⟩

-- The binary encoding of a natural number is its list of bits.

lemma encodePosNum_eq_bits (p : PosNum) : encodePosNum p = Nat.bits (p : ℕ) := by
  induction p with
  | one => simp [encodePosNum]
  | bit1 p ih =>
    rw [encodePosNum, ih, PosNum.cast_bit1, ← two_mul, Nat.bit1_bits]
  | bit0 p ih =>
    rw [encodePosNum, ih, PosNum.cast_bit0, ← two_mul,
      Nat.bit0_bits _ (PosNum.to_nat_pos p).ne']

lemma encodeNum_eq_bits (q : Num) : encodeNum q = Nat.bits (q : ℕ) := by
  cases q with
  | zero => simp [encodeNum]
  | pos p => simpa [encodeNum] using encodePosNum_eq_bits p

lemma encodeNat_eq_bits (n : ℕ) : encodeNat n = Nat.bits n := by
  rw [encodeNat, encodeNum_eq_bits, Num.to_of_nat]

lemma bits_eq_nil_iff (n : ℕ) : Nat.bits n = [] ↔ n = 0 := by
  constructor
  · intro h
    have h1 := Nat.size_eq_bits_len n
    rw [h] at h1
    exact Nat.size_eq_zero.mp h1.symm
  · rintro rfl
    simp

-- The machine. Stack false is the main stack, stack true the scratch stack.
-- Label none is the start, label some false the erase loop, label some true the pour loop.

abbrev St : Type := TM2.Stmt (fun _ : Bool => Bool) (Option Bool) (Option Bool)

/-- Push a fixed list on stack k, first element first. -/
def emit (k : Bool) : List Bool → St → St
  | [], q => q
  | b :: l, q => .push k (fun _ => b) (emit k l q)

/-- Run the statement selected by the current value of the register. -/
def onHead (body : Option Bool → St) : St :=
  .branch (fun v => v == none) (body none)
    (.branch (fun v => v == some true) (body (some true)) (body (some false)))

def prog (hd : Option Bool → List Bool) (keep : Bool) : Option Bool → St
  | none =>
    .pop false (fun _ o => o) <| onHead fun v =>
      cond keep (emit false (hd v).reverse (.load (fun _ => none) .halt))
        (emit true (hd v) (.goto fun _ => some false))
  | some false =>
    .pop false (fun _ o => o) <|
      .branch (fun v => v.isSome) (.goto fun _ => some false)
        (.load (fun _ => none) <| .goto fun _ => some true)
  | some true =>
    .pop true (fun _ o => o) <|
      .branch (fun v => v.isSome)
        (.push false (fun v => v.getD false) <| .goto fun _ => some true)
        (.load (fun _ => none) <| .halt)

def N (hd : Option Bool → List Bool) (keep : Bool) : FinTM2 :=
  { K := Bool
    k₀ := false
    k₁ := false
    Γ := fun _ => Bool
    Λ := Option Bool
    main := none
    σ := Option Bool
    initialState := none
    Γk₀Fin := inferInstanceAs (Fintype Bool)
    m := prog hd keep }

def mk (i a : List Bool) : ∀ k : Bool, List ((fun _ : Bool => Bool) k)
  | false => i
  | true => a

lemma upd_main (i a : List Bool) (i' : List Bool) :
    Function.update (mk i a) false i' = mk i' a := by
  funext k
  cases k <;> simp [Function.update, mk]

lemma upd_aux (i a : List Bool) (a' : List Bool) :
    Function.update (mk i a) true a' = mk i a' := by
  funext k
  cases k <;> simp [Function.update, mk]

def cfg {hd : Option Bool → List Bool} {keep : Bool} (l : Option (Option Bool))
    (o : Option Bool) (i a : List Bool) : (N hd keep).Cfg :=
  ⟨l, o, mk i a⟩

lemma stepAux_emit_main (l : List Bool) (q : St) (v : Option Bool) (i a : List Bool) :
    TM2.stepAux (emit false l q) v (mk i a) = TM2.stepAux q v (mk (l.reverse ++ i) a) := by
  induction l generalizing i with
  | nil => rfl
  | cons b l ih =>
    simp only [emit, TM2.stepAux]
    rw [upd_main, ih]
    simp [mk]

lemma stepAux_emit_aux (l : List Bool) (q : St) (v : Option Bool) (i a : List Bool) :
    TM2.stepAux (emit true l q) v (mk i a) = TM2.stepAux q v (mk i (l.reverse ++ a)) := by
  induction l generalizing a with
  | nil => rfl
  | cons b l ih =>
    simp only [emit, TM2.stepAux]
    rw [upd_aux, ih]
    simp [mk]

lemma stepAux_onHead (body : Option Bool → St) (v : Option Bool)
    (S : ∀ k : Bool, List ((fun _ : Bool => Bool) k)) :
    TM2.stepAux (onHead body) v S = TM2.stepAux (body v) v S := by
  rcases v with _ | _ | _ <;> simp [onHead, TM2.stepAux]

variable (hd : Option Bool → List Bool) (keep : Bool)

-- One step from each label.

lemma step_start_keep (o : Option Bool) (l a : List Bool) :
    (N hd true).step (cfg (some none) o l a) =
      some (cfg none none (hd l.head? ++ l.tail) a) := by
  show some (TM2.stepAux (prog hd true none) o (mk l a)) = _
  simp only [prog, TM2.stepAux, stepAux_onHead, cond_true]
  rw [upd_main, stepAux_emit_main]
  simp [TM2.stepAux, cfg, mk]
  rfl

lemma step_start_drop (o : Option Bool) (l a : List Bool) :
    (N hd false).step (cfg (some none) o l a) =
      some (cfg (some (some false)) l.head? l.tail ((hd l.head?).reverse ++ a)) := by
  show some (TM2.stepAux (prog hd false none) o (mk l a)) = _
  simp only [prog, TM2.stepAux, stepAux_onHead, cond_false]
  rw [upd_main, stepAux_emit_aux]
  simp [TM2.stepAux, cfg, mk]
  rfl

lemma step_erase_cons (o : Option Bool) (c : Bool) (i a : List Bool) :
    (N hd keep).step (cfg (some (some false)) o (c :: i) a) =
      some (cfg (some (some false)) (some c) i a) := by
  show some (TM2.stepAux (prog hd keep (some false)) o (mk (c :: i) a)) = _
  simp [prog, TM2.stepAux, mk, upd_main, cfg]
  rfl

lemma step_erase_nil (o : Option Bool) (a : List Bool) :
    (N hd keep).step (cfg (some (some false)) o [] a) =
      some (cfg (some (some true)) none [] a) := by
  show some (TM2.stepAux (prog hd keep (some false)) o (mk [] a)) = _
  simp [prog, TM2.stepAux, mk, upd_main, cfg]
  rfl

lemma step_pour_cons (o : Option Bool) (c : Bool) (i a : List Bool) :
    (N hd keep).step (cfg (some (some true)) o i (c :: a)) =
      some (cfg (some (some true)) (some c) (c :: i) a) := by
  show some (TM2.stepAux (prog hd keep (some true)) o (mk i (c :: a))) = _
  simp [prog, TM2.stepAux, mk, upd_main, upd_aux, cfg]
  rfl

lemma step_pour_nil (o : Option Bool) (i : List Bool) :
    (N hd keep).step (cfg (some (some true)) o i []) = some (cfg none none i []) := by
  show some (TM2.stepAux (prog hd keep (some true)) o (mk i [])) = _
  simp [prog, TM2.stepAux, mk, upd_main, upd_aux, cfg]
  rfl

-- The two loops.

lemma erase_run (i a : List Bool) (o : Option Bool) :
    RIn (N hd keep).step (cfg (some (some false)) o i a)
      (some (cfg (some (some true)) none [] a)) (i.length + 1) := by
  induction i generalizing o with
  | nil => exact RIn.single (step_erase_nil hd keep o a)
  | cons c i ih =>
    have := RIn.trans (RIn.single (step_erase_cons hd keep o c i a)) (ih (some c))
    simpa [Nat.add_comm] using this

lemma pour_run (i a : List Bool) (o : Option Bool) :
    RIn (N hd keep).step (cfg (some (some true)) o i a)
      (some (cfg none none (a.reverse ++ i) [])) (a.length + 1) := by
  induction a generalizing o i with
  | nil => exact RIn.single (step_pour_nil hd keep o i)
  | cons c a ih =>
    have := RIn.trans (RIn.single (step_pour_cons hd keep o c i a)) (ih (c :: i) (some c))
    simpa [List.reverse_cons, List.append_assoc, Nat.add_comm] using this

-- Initial and final configurations.

lemma initList_N (l : List Bool) :
    initList (N hd keep) l = cfg (some none) none l [] := by
  simp only [initList, cfg]
  congr 1
  funext k
  cases k <;> rfl

lemma haltList_N (l : List Bool) : haltList (N hd keep) l = cfg none none l [] := by
  simp only [haltList, cfg]
  congr 1
  funext k
  cases k <;> rfl

/-- The list function computed by the machine. -/
def phi (hd : Option Bool → List Bool) (keep : Bool) (l : List Bool) : List Bool :=
  hd l.head? ++ cond keep l.tail []

/-- The whole run of the machine, with a linear step budget. -/
lemma full_run (l : List Bool) :
    RIn (N hd keep).step (initList (N hd keep) l)
      (some (haltList (N hd keep) (phi hd keep l)))
      (l.length + (hd l.head?).length + 3) := by
  rw [initList_N, haltList_N]
  cases keep with
  | true =>
    exact (RIn.single (step_start_keep hd none l [])).mono (by omega)
  | false =>
    have h1 := RIn.single (step_start_drop hd none l [])
    have h2 := erase_run hd false l.tail ((hd l.head?).reverse ++ []) l.head?
    have h3 := pour_run hd false [] ((hd l.head?).reverse ++ []) none
    have h := (h1.trans h2).trans h3
    simp only [List.append_nil, List.reverse_reverse] at h
    have h' : RIn (N hd false).step (cfg (some none) none l [])
        (some (cfg none none (phi hd false l) []))
        (1 + (l.tail.length + 1) + ((hd l.head?).reverse.length + 1)) := by
      simpa [phi] using h
    refine h'.mono ?_
    simp only [List.length_reverse, List.length_tail]
    omega

/-- A constant bounding the length of the emitted list. -/
def hdBound (hd : Option Bool → List Bool) : ℕ :=
  (hd none).length + (hd (some true)).length + (hd (some false)).length

lemma hd_le (o : Option Bool) : (hd o).length ≤ hdBound hd := by
  rcases o with _ | _ | _ <;> simp only [hdBound] <;> omega

/-- Any function that acts on encodings as phi does is computable in polynomial time. -/
theorem polyTime_of_phi {α β : Type} [BitstringEncoding α] [BitstringEncoding β] (f : α → β)
    (hd : Option Bool → List Bool) (keep : Bool)
    (h : ∀ a, (BitstringEncoding.toEncoding (α := β)).encode (f a) =
      phi hd keep ((BitstringEncoding.toEncoding (α := α)).encode a)) :
    IsPolyTime f := by
  refine ⟨{ tm := N hd keep
            inputAlphabet := Equiv.refl Bool
            outputAlphabet := Equiv.refl Bool
            time := Polynomial.X + Polynomial.C (hdBound hd + 3)
            outputsFun := fun x => ?_ }⟩
  have hin : List.map ((Equiv.refl Bool : (N hd keep).Γ (N hd keep).k₀ ≃ Bool).invFun)
      ((BitstringEncoding.toEncoding (α := α)).encode x) =
      (BitstringEncoding.toEncoding (α := α)).encode x := List.map_id _
  have hout : List.map ((Equiv.refl Bool : (N hd keep).Γ (N hd keep).k₁ ≃ Bool).invFun)
      ((BitstringEncoding.toEncoding (α := β)).encode (f x)) =
      phi hd keep ((BitstringEncoding.toEncoding (α := α)).encode x) := by
    rw [h]; exact List.map_id _
  have hb : ((BitstringEncoding.toEncoding (α := α)).encode x).length +
      (hd ((BitstringEncoding.toEncoding (α := α)).encode x).head?).length + 3 ≤
      (Polynomial.X + Polynomial.C (hdBound hd + 3) : Polynomial ℕ).eval
        ((BitstringEncoding.toEncoding (α := α)).encode x).length := by
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    have := hd_le hd ((BitstringEncoding.toEncoding (α := α)).encode x).head?
    omega
  have key : ∀ l l' : List Bool, l = (BitstringEncoding.toEncoding (α := α)).encode x →
      l' = phi hd keep ((BitstringEncoding.toEncoding (α := α)).encode x) →
      TM2OutputsInTime (N hd keep) l (some l')
        ((Polynomial.X + Polynomial.C (hdBound hd + 3) : Polynomial ℕ).eval
          ((BitstringEncoding.toEncoding (α := α)).encode x).length) := by
    rintro l l' rfl rfl
    exact Classical.choice (by
      obtain ⟨n, hle, he⟩ := (full_run hd keep _).mono hb
      exact ⟨⟨⟨n, he⟩, hle⟩⟩)
  exact key _ _ hin hout

-- The five bit operations.

/-- Doubling is computable in polynomial time. -/
theorem double_polyTime : IsPolyTime (fun n : ℕ => 2 * n) := by
  refine polyTime_of_phi _ (fun o => o.elim [] (fun b => [false, b])) true (fun n => ?_)
  show encodeNat (2 * n) = phi _ true (encodeNat n)
  rw [encodeNat_eq_bits, encodeNat_eq_bits]
  by_cases hn : n = 0
  · subst hn
    simp [phi]
  · rw [Nat.bit0_bits n hn]
    cases h : Nat.bits n with
    | nil => exact absurd ((bits_eq_nil_iff n).mp h) hn
    | cons b t => simp [phi]

/-- Doubling plus one is computable in polynomial time. -/
theorem doubleSucc_polyTime : IsPolyTime (fun n : ℕ => 2 * n + 1) := by
  refine polyTime_of_phi _ (fun o => o.elim [true] (fun b => [true, b])) true (fun n => ?_)
  show encodeNat (2 * n + 1) = phi _ true (encodeNat n)
  rw [encodeNat_eq_bits, encodeNat_eq_bits, Nat.bit1_bits]
  cases Nat.bits n <;> simp [phi]

/-- Halving (rounded down) is computable in polynomial time. -/
theorem half_polyTime : IsPolyTime (fun n : ℕ => n / 2) := by
  refine polyTime_of_phi _ (fun _ => []) true (fun n => ?_)
  show encodeNat (n / 2) = phi _ true (encodeNat n)
  rw [encodeNat_eq_bits, encodeNat_eq_bits, ← Nat.div2_val, Nat.div2_bits_eq_tail]
  simp [phi]

/-- The parity test is computable in polynomial time. -/
theorem odd_polyTime : IsPolyTime (fun n : ℕ => decide (n % 2 = 1)) := by
  refine polyTime_of_phi _ (fun o => [o.getD false]) false (fun n => ?_)
  show [decide (n % 2 = 1)] = phi _ false (encodeNat n)
  rw [encodeNat_eq_bits]
  have h1 : decide (n % 2 = 1) = n.bodd := by
    rw [Nat.mod_two_of_bodd]
    cases n.bodd <;> simp
  have h2 : (Nat.bits n).head?.getD false = n.bodd := by
    rw [Nat.bodd_eq_bits_head]
    cases Nat.bits n <;> rfl
  simp [phi, h1, h2]

/-- The zero test is computable in polynomial time. -/
theorem isZero_polyTime : IsPolyTime (fun n : ℕ => decide (n = 0)) := by
  refine polyTime_of_phi _ (fun o => [o.isNone]) false (fun n => ?_)
  show [decide (n = 0)] = phi _ false (encodeNat n)
  rw [encodeNat_eq_bits]
  by_cases hn : n = 0
  · subst hn
    simp [phi]
  · cases h : Nat.bits n with
    | nil => exact absurd ((bits_eq_nil_iff n).mp h) hn
    | cons b t => simp [phi, hn]

end Erdos78Prim2
end

-- ===== part: Toolkit =====
section
open ComplexityTheory

/- Uniform names for the polynomial-time toolkit (all proved by hand-built machines). -/
namespace PT

variable {α β γ δ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]
  [BitstringEncoding δ]

theorem id' : IsPolyTime (fun a : α => a) := isPolyTime_id

theorem comp {g : β → γ} {f : α → β} (hg : IsPolyTime g) (hf : IsPolyTime f) :
    IsPolyTime (fun a => g (f a)) :=
  Erdos78Pair.comp_polyTime f g hf hg

theorem pair {f : α → β} {g : α → γ} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun a => (f a, g a)) :=
  Erdos78Pair.pair_polyTime f g hf hg

theorem fst : IsPolyTime (Prod.fst : α × β → α) :=
  Erdos78Pair.comp_fst (fun a : α => a) isPolyTime_id

theorem snd : IsPolyTime (Prod.snd : α × β → β) := Erdos78Prim1.snd_polyTime

theorem const (c : β) : IsPolyTime (fun _ : α => c) := Erdos78Prim1.const_polyTime c

theorem ite {c : α → Bool} {f g : α → β} (hc : IsPolyTime c) (hf : IsPolyTime f)
    (hg : IsPolyTime g) : IsPolyTime (fun a => if c a then f a else g a) :=
  comp (g := fun p : Bool × β × β => if p.1 then p.2.1 else p.2.2) Erdos78Prim1.sel_polyTime
    (pair hc (pair hf hg))

theorem double : IsPolyTime (fun n : ℕ => 2 * n) := Erdos78Prim2.double_polyTime
theorem doubleSucc : IsPolyTime (fun n : ℕ => 2 * n + 1) := Erdos78Prim2.doubleSucc_polyTime
theorem half : IsPolyTime (fun n : ℕ => n / 2) := Erdos78Prim2.half_polyTime
theorem odd : IsPolyTime (fun n : ℕ => decide (n % 2 = 1)) := Erdos78Prim2.odd_polyTime
theorem isZero : IsPolyTime (fun n : ℕ => decide (n = 0)) := Erdos78Prim2.isZero_polyTime

/-- Raw while-iteration closure. -/
theorem whileRaw (F : α → Bool × α) (hF : IsPolyTime F) (pT pB : Polynomial ℕ) (G : α → α)
    (hG : ∀ x : α, ∃ n : ℕ, n ≤ pT.eval (BitstringEncoding.bitEncode x).length ∧
      (∀ i ≤ n, (BitstringEncoding.bitEncode ((fun a => (F a).2)^[i] x)).length ≤
        pB.eval (BitstringEncoding.bitEncode x).length) ∧
      (∀ i < n, (F ((fun a => (F a).2)^[i] x)).1 = false) ∧
      (F ((fun a => (F a).2)^[n] x)).1 = true ∧
      G x = (F ((fun a => (F a).2)^[n] x)).2) :
    IsPolyTime G :=
  Erdos78While.while_polyTime F hF pT pB G hG

/-- While-loop closure in cond/step form: repeat step while cond holds. -/
theorem loop (cond : α → Bool) (step : α → α) (hc : IsPolyTime cond) (hs : IsPolyTime step)
    (pT pB : Polynomial ℕ) (G : α → α)
    (hG : ∀ x : α, ∃ n : ℕ, n ≤ pT.eval (BitstringEncoding.bitEncode x).length ∧
      (∀ i ≤ n, (BitstringEncoding.bitEncode (step^[i] x)).length ≤
        pB.eval (BitstringEncoding.bitEncode x).length) ∧
      (∀ i < n, cond (step^[i] x) = true) ∧ cond (step^[n] x) = false ∧ G x = step^[n] x) :
    IsPolyTime G := by
  have hF : IsPolyTime (fun a : α => (!cond a, if cond a then step a else a)) :=
    pair (comp (g := fun b : Bool => !b)
      (ite (c := fun b : Bool => b) (f := fun _ => false) (g := fun _ => true) id' (const false)
        (const true) |> fun h => by simpa using h) hc) (ite hc hs id')
  refine whileRaw (fun a : α => (!cond a, if cond a then step a else a)) hF pT pB G ?_
  intro x
  obtain ⟨n, hn, hsz, hct, hcf, hGx⟩ := hG x
  have hit : ∀ i ≤ n, (fun a : α => if cond a then step a else a)^[i] x = step^[i] x := by
    intro i
    induction i with
    | zero => intro _; rfl
    | succ i ih =>
      intro hi
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (by omega)]
      simp [hct i (by omega)]
  refine ⟨n, hn, ?_, ?_, ?_, ?_⟩
  · intro i hi
    have := hit i hi
    simp only at this ⊢
    rw [this]
    exact hsz i hi
  · intro i hi
    have := hit i hi.le
    simp only at this ⊢
    rw [this]
    simp [hct i hi]
  · have := hit n le_rfl
    simp only at this ⊢
    rw [this]
    simp [hcf]
  · have := hit n le_rfl
    simp only at this ⊢
    rw [this]
    simp [hcf, hGx]

/-- The binary arithmetic facts used by the programs (proved in Erdos78_avoid_Arith). -/
structure ArithFacts : Prop where
  add : IsPolyTime (fun p : ℕ × ℕ => p.1 + p.2)
  sub : IsPolyTime (fun p : ℕ × ℕ => p.1 - p.2)
  mul : IsPolyTime (fun p : ℕ × ℕ => p.1 * p.2)
  div : IsPolyTime (fun p : ℕ × ℕ => p.1 / p.2)
  mod : IsPolyTime (fun p : ℕ × ℕ => p.1 % p.2)
  lt : IsPolyTime (fun p : ℕ × ℕ => decide (p.1 < p.2))
  eq : IsPolyTime (fun p : ℕ × ℕ => decide (p.1 = p.2))
  log2 : IsPolyTime (fun n : ℕ => Nat.log2 n)
  testBit : IsPolyTime (fun p : ℕ × ℕ => p.1.testBit p.2)
  shiftRight : IsPolyTime (fun p : ℕ × ℕ => p.1 / 2 ^ p.2)
  lowBits : IsPolyTime (fun p : ℕ × ℕ => p.1 % 2 ^ p.2)

end PT
end

-- ===== part: Arith1 =====
section
open ComplexityTheory

-- Binary arithmetic on natural numbers is polynomial-time computable.
-- Everything is functional programming on top of the toolkit: four while-loops
-- (pour, bit-serial, bit count, shift) plus invariants and size bounds.
namespace Erdos78Arith1

open BitstringEncoding

-- Fuel-driven while loops

/-- Repeat step while cond holds, at most the given number of times. -/
def whileFuel {α : Type} (cond : α → Bool) (step : α → α) : ℕ → α → α
  | 0, x => x
  | k + 1, x => if cond x then whileFuel cond step k (step x) else x

/-- The while loop, with the measure as fuel. -/
def W {α : Type} (cond : α → Bool) (step : α → α) (μ : α → ℕ) (x : α) : α := whileFuel cond step (μ x) x

section loops

variable {α : Type} {cond : α → Bool} {step : α → α} {μ : α → ℕ}

theorem whileFuel_succ_eq (hμ : ∀ a, cond a = true → μ (step a) < μ a) :
    ∀ k x, μ x ≤ k → whileFuel cond step (k + 1) x = whileFuel cond step k x := by
  intro k
  induction k with
  | zero =>
    intro x hx
    have hc : ¬ cond x = true := by
      intro h
      have := hμ x h
      omega
    simp [whileFuel, hc]
  | succ k ih =>
    intro x hx
    by_cases hc : cond x = true
    · have := hμ x hc
      show (if cond x then whileFuel cond step (k + 1) (step x) else x)
        = (if cond x then whileFuel cond step k (step x) else x)
      rw [ih (step x) (by omega)]
    · simp [whileFuel, hc]

theorem whileFuel_eq (hμ : ∀ a, cond a = true → μ (step a) < μ a) :
    ∀ k x, μ x ≤ k → whileFuel cond step k x = whileFuel cond step (μ x) x := by
  intro k x hx
  induction k, hx using Nat.le_induction with
  | base => rfl
  | succ k hk ih => rw [whileFuel_succ_eq hμ k x hk, ih]

theorem W_unfold (hμ : ∀ a, cond a = true → μ (step a) < μ a) (x : α) :
    W cond step μ x = if cond x then W cond step μ (step x) else x := by
  unfold W
  by_cases hc : cond x = true
  · have h1 := hμ x hc
    obtain ⟨m, hm⟩ : ∃ m, μ x = m + 1 := ⟨μ x - 1, by omega⟩
    rw [hm]
    show (if cond x then whileFuel cond step m (step x) else x) = _
    rw [if_pos hc, if_pos hc, whileFuel_eq hμ m (step x) (by omega)]
  · rw [if_neg hc]
    cases μ x with
    | zero => rfl
    | succ m =>
      show (if cond x then whileFuel cond step m (step x) else x) = x
      rw [if_neg hc]

theorem W_induction (hμ : ∀ a, cond a = true → μ (step a) < μ a) {motive : α → Prop}
    (h : ∀ x, (cond x = true → motive (step x)) → motive x) (x : α) : motive x := by
  induction hn : μ x using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    exact h x (fun hc => ih (μ (step x)) (by have := hμ x hc; omega) (step x) rfl)

theorem W_iter (hμ : ∀ a, cond a = true → μ (step a) < μ a) (x : α) :
    ∃ n, n ≤ μ x ∧ (∀ i < n, cond (step^[i] x) = true) ∧ cond (step^[n] x) = false ∧
      W cond step μ x = step^[n] x := by
  refine W_induction (μ := μ) hμ (motive := fun x => ∃ n, n ≤ μ x ∧
    (∀ i < n, cond (step^[i] x) = true) ∧ cond (step^[n] x) = false ∧
      W cond step μ x = step^[n] x) ?_ x
  intro x ih
  by_cases hc : cond x = true
  · obtain ⟨n, hn, h1, h2, h3⟩ := ih hc
    refine ⟨n + 1, by have := hμ x hc; omega, ?_, ?_, ?_⟩
    · intro i hi
      cases i with
      | zero => exact hc
      | succ i =>
        rw [Function.iterate_succ_apply]
        exact h1 i (by omega)
    · rw [Function.iterate_succ_apply]
      exact h2
    · rw [W_unfold hμ, if_pos hc, Function.iterate_succ_apply]
      exact h3
  · refine ⟨0, Nat.zero_le _, by intro i hi; omega, by simpa using hc, ?_⟩
    rw [W_unfold hμ, if_neg hc]
    rfl

end loops

variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

-- Encoding lengths

/-- Encoding length. -/
def len (a : α) : ℕ := (bitEncode a).length

theorem len_nat (n : ℕ) : len n = Nat.size n := by
  show (Computability.encodeNat n).length = _
  rw [Erdos78Prim2.encodeNat_eq_bits, Nat.size_eq_bits_len]

theorem len_bool (b : Bool) : len b = 1 := rfl

theorem len_pair (a : α) (b : β) : len (a, b) = 2 * len a + 1 + len b := by
  show (delimit (bitEncode a) ++ bitEncode b).length = _
  simp [len, length_delimit]

theorem size_half {n : ℕ} (h : n ≠ 0) : Nat.size (n / 2) + 1 = Nat.size n := by
  have h1 := Nat.size_bit (b := n.bodd) (n := n.div2) (by rw [Nat.bit_bodd_div2]; exact h)
  rw [Nat.bit_bodd_div2, Nat.div2_val] at h1
  omega

theorem size_half_le (n : ℕ) : Nat.size (n / 2) ≤ Nat.size n :=
  Nat.size_le_size (Nat.div_le_self n 2)

theorem size_le_succ {m n : ℕ} (h : m ≤ 2 * n + 1) : Nat.size m ≤ Nat.size n + 1 := by
  rw [Nat.size_le, pow_succ]
  have := Nat.lt_size_self n
  omega

-- Generic helpers

theorem of_eq {f g : α → β} (hf : IsPolyTime f) (h : ∀ a, f a = g a) : IsPolyTime g := by
  have e : f = g := funext h
  rw [← e]
  exact hf

theorem bool3 (g : Bool → Bool → Bool → Bool) {x y z : α → Bool} (hx : IsPolyTime x)
    (hy : IsPolyTime y) (hz : IsPolyTime z) : IsPolyTime (fun a => g (x a) (y a) (z a)) := by
  refine of_eq (PT.ite hx
    (PT.ite hy
      (PT.ite hz (PT.const (g true true true)) (PT.const (g true true false)))
      (PT.ite hz (PT.const (g true false true)) (PT.const (g true false false))))
    (PT.ite hy
      (PT.ite hz (PT.const (g false true true)) (PT.const (g false true false)))
      (PT.ite hz (PT.const (g false false true)) (PT.const (g false false false))))) ?_
  intro a
  cases x a <;> cases y a <;> cases z a <;> simp

theorem bool2 (g : Bool → Bool → Bool) {x y : α → Bool} (hx : IsPolyTime x)
    (hy : IsPolyTime y) : IsPolyTime (fun a => g (x a) (y a)) :=
  bool3 (fun a b _ => g a b) hx hy (PT.const true)

theorem bool1 (g : Bool → Bool) {x : α → Bool} (hx : IsPolyTime x) :
    IsPolyTime (fun a => g (x a)) :=
  bool3 (fun a _ _ => g a) hx (PT.const true) (PT.const true)

-- The loop closure

/-- The loop closure in the form used below: a measure bounded by the encoding length that
  drops each round, and a state that grows by at most a constant each round. -/
theorem loopW (cond : α → Bool) (step : α → α) (hc : IsPolyTime cond) (hs : IsPolyTime step)
    (μ : α → ℕ) (c : ℕ) (hμ : ∀ a, cond a = true → μ (step a) < μ a)
    (hT : ∀ x, μ x ≤ len x) (hlen : ∀ a, cond a = true → len (step a) ≤ len a + c) :
    IsPolyTime (W cond step μ) := by
  refine PT.loop cond step hc hs Polynomial.X (Polynomial.C (c + 1) * Polynomial.X) _ ?_
  intro x
  obtain ⟨n, hn, h1, h2, h3⟩ := W_iter hμ x
  have hnx : n ≤ len x := hn.trans (hT x)
  refine ⟨n, by simpa [len] using hnx, ?_, h1, h2, h3⟩
  have key : ∀ i ≤ n, len (step^[i] x) ≤ len x + c * i := by
    intro i
    induction i with
    | zero => intro _; simp
    | succ i ih =>
      intro hi
      rw [Function.iterate_succ_apply']
      have h5 := hlen _ (h1 i (by omega))
      have h6 := ih (by omega)
      rw [Nat.mul_succ]
      omega
  intro i hi
  have h7 := key i hi
  have h4 : c * i ≤ c * len x := Nat.mul_le_mul_left _ (hi.trans hnx)
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  show len (step^[i] x) ≤ (c + 1) * len x
  rw [Nat.succ_mul]
  omega

-- Pushing a bit on a number, and pouring a sentinel stack into an accumulator

/-- Append a bit at the low end. -/
def push (b : Bool) (s : ℕ) : ℕ := if b then 2 * s + 1 else 2 * s

theorem push_pt {b : α → Bool} {s : α → ℕ} (hb : IsPolyTime b) (hs : IsPolyTime s) :
    IsPolyTime (fun a => push (b a) (s a)) :=
  PT.ite hb (PT.comp (g := fun n : ℕ => 2 * n + 1) PT.doubleSucc hs)
    (PT.comp (g := fun n : ℕ => 2 * n) PT.double hs)

theorem push_eq (b : Bool) (s : ℕ) : push b s = 2 * s + b.toNat := by
  cases b <;> simp [push]

theorem push_div (b : Bool) (s : ℕ) : push b s / 2 = s := by
  cases b <;> simp [push]
  omega

theorem push_odd (b : Bool) (s : ℕ) : decide (push b s % 2 = 1) = b := by
  cases b <;> simp [push]

theorem push_ne_zero (b : Bool) {s : ℕ} (h : s ≠ 0) : push b s ≠ 0 := by
  rw [push_eq]
  omega

theorem size_push_le (b : Bool) (s : ℕ) : Nat.size (push b s) ≤ Nat.size s + 1 := by
  apply size_le_succ
  rw [push_eq]
  cases b <;> simp

/-- Pour loop guard: the stack still has a bit above the sentinel. -/
def pcond (x : ℕ × ℕ) : Bool := !decide (x.2 / 2 = 0)

/-- Pour loop body: move the low bit of the stack to the low end of the accumulator. -/
def pstep (x : ℕ × ℕ) : ℕ × ℕ := (push (decide (x.2 % 2 = 1)) x.1, x.2 / 2)

/-- Pour loop measure. -/
def pmu (x : ℕ × ℕ) : ℕ := Nat.size x.2

theorem pour_dec : ∀ a, pcond a = true → pmu (pstep a) < pmu a := by
  rintro ⟨r, s⟩ h
  have hs : s ≠ 0 := by
    rintro rfl
    simp [pcond] at h
  have := size_half hs
  show Nat.size (s / 2) < Nat.size s
  omega

/-- The pour loop. -/
def pourW : ℕ × ℕ → ℕ × ℕ := W pcond pstep pmu

theorem pour_pt : IsPolyTime pourW := by
  refine loopW pcond pstep ?_ ?_ pmu 2 pour_dec ?_ ?_
  · exact bool1 (fun b => !b) (PT.comp PT.isZero (PT.comp PT.half PT.snd))
  · exact PT.pair (push_pt (PT.comp PT.odd PT.snd) PT.fst) (PT.comp PT.half PT.snd)
  · rintro ⟨r, s⟩
    rw [len_pair, len_nat, len_nat]
    show Nat.size s ≤ _
    omega
  · rintro ⟨r, s⟩ _
    show len (push (decide (s % 2 = 1)) r, s / 2) ≤ len (r, s) + 2
    rw [len_pair, len_pair, len_nat, len_nat, len_nat, len_nat]
    have h1 := size_push_le (decide (s % 2 = 1)) r
    have h2 := size_half_le s
    omega

/-- Pour the stack s (sentinel on top) into the accumulator r. -/
def P (r s : ℕ) : ℕ := (pourW (r, s)).1

theorem P_pt {r s : α → ℕ} (hr : IsPolyTime r) (hs : IsPolyTime s) :
    IsPolyTime (fun a => P (r a) (s a)) :=
  PT.comp PT.fst (PT.comp pour_pt (PT.pair hr hs))

theorem P_one (r : ℕ) : P r 1 = r := by
  unfold P pourW
  rw [W_unfold pour_dec]
  simp [pcond]

theorem P_push (r : ℕ) (b : Bool) {s : ℕ} (h : s ≠ 0) : P r (push b s) = P (push b r) s := by
  unfold P pourW
  rw [W_unfold pour_dec]
  have hc : pcond (r, push b s) = true := by simp [pcond, push_div, h]
  rw [if_pos hc]
  simp [pstep, push_div, push_odd]

-- The bit-serial loop

/-- Guard: one of the two numbers still has bits. -/
def scond (x : (ℕ × ℕ) × (Bool × ℕ)) : Bool := !(decide (x.1.1 = 0) && decide (x.1.2 = 0))

/-- Body: consume the low bits of both numbers, update the carry, push the output bit. -/
def sstep (out next : Bool → Bool → Bool → Bool) (x : (ℕ × ℕ) × (Bool × ℕ)) :
    (ℕ × ℕ) × (Bool × ℕ) :=
  ((x.1.1 / 2, x.1.2 / 2),
    (next (decide (x.1.1 % 2 = 1)) (decide (x.1.2 % 2 = 1)) x.2.1,
      push (out (decide (x.1.1 % 2 = 1)) (decide (x.1.2 % 2 = 1)) x.2.1) x.2.2))

/-- Measure: total number of bits left. -/
def smu (x : (ℕ × ℕ) × (Bool × ℕ)) : ℕ := Nat.size x.1.1 + Nat.size x.1.2

theorem ser_dec (out next : Bool → Bool → Bool → Bool) :
    ∀ a, scond a = true → smu (sstep out next a) < smu a := by
  rintro ⟨⟨a, b⟩, c, s⟩ h
  show Nat.size (a / 2) + Nat.size (b / 2) < Nat.size a + Nat.size b
  have h1 := size_half_le a
  have h2 := size_half_le b
  by_cases ha : a = 0
  · have hb : b ≠ 0 := by
      rintro rfl
      simp [scond, ha] at h
    have := size_half hb
    omega
  · have := size_half ha
    omega

/-- The bit-serial loop. -/
def serW (out next : Bool → Bool → Bool → Bool) : (ℕ × ℕ) × (Bool × ℕ) → (ℕ × ℕ) × (Bool × ℕ) :=
  W scond (sstep out next) smu

theorem ser_pt (out next : Bool → Bool → Bool → Bool) : IsPolyTime (serW out next) := by
  have ha : IsPolyTime (fun x : (ℕ × ℕ) × (Bool × ℕ) => x.1.1) := PT.comp PT.fst PT.fst
  have hb : IsPolyTime (fun x : (ℕ × ℕ) × (Bool × ℕ) => x.1.2) := PT.comp PT.snd PT.fst
  have hc : IsPolyTime (fun x : (ℕ × ℕ) × (Bool × ℕ) => x.2.1) := PT.comp PT.fst PT.snd
  have hs : IsPolyTime (fun x : (ℕ × ℕ) × (Bool × ℕ) => x.2.2) := PT.comp PT.snd PT.snd
  refine loopW scond (sstep out next) ?_ ?_ smu 1 (ser_dec out next) ?_ ?_
  · exact bool2 (fun p q => !(p && q)) (PT.comp PT.isZero ha) (PT.comp PT.isZero hb)
  · exact PT.pair (PT.pair (PT.comp PT.half ha) (PT.comp PT.half hb))
      (PT.pair (bool3 next (PT.comp PT.odd ha) (PT.comp PT.odd hb) hc)
        (push_pt (bool3 out (PT.comp PT.odd ha) (PT.comp PT.odd hb) hc) hs))
  · rintro ⟨⟨a, b⟩, c, s⟩
    rw [len_pair, len_pair, len_nat, len_nat]
    show Nat.size a + Nat.size b ≤ _
    omega
  · rintro ⟨⟨a, b⟩, c, s⟩ _
    show len ((a / 2, b / 2), (next (decide (a % 2 = 1)) (decide (b % 2 = 1)) c,
      push (out (decide (a % 2 = 1)) (decide (b % 2 = 1)) c) s)) ≤ len ((a, b), (c, s)) + 1
    simp only [len_pair, len_nat, len_bool]
    have h1 := size_push_le (out (decide (a % 2 = 1)) (decide (b % 2 = 1)) c) s
    have h2 := size_half_le a
    have h3 := size_half_le b
    omega

-- Addition

/-- Sum bit. -/
def bxor3 (a b c : Bool) : Bool := Bool.xor (Bool.xor a b) c

/-- Carry out of a full adder. -/
def bmaj (a b c : Bool) : Bool := (a && b) || (a && c) || (b && c)

/-- Borrow out of a full subtractor. -/
def bbor (a b c : Bool) : Bool := (!a && (b || c)) || (b && c)

theorem add_spec : ∀ x : (ℕ × ℕ) × (Bool × ℕ), x.2.2 ≠ 0 →
    (serW bxor3 bmaj x).2.2 ≠ 0 ∧
      P 0 (push (serW bxor3 bmaj x).2.1 (serW bxor3 bmaj x).2.2)
        = P (x.1.1 + x.1.2 + x.2.1.toNat) x.2.2 := by
  intro x
  refine W_induction (ser_dec bxor3 bmaj) (motive := fun x => x.2.2 ≠ 0 →
    (serW bxor3 bmaj x).2.2 ≠ 0 ∧
      P 0 (push (serW bxor3 bmaj x).2.1 (serW bxor3 bmaj x).2.2)
        = P (x.1.1 + x.1.2 + x.2.1.toNat) x.2.2) ?_ x
  rintro ⟨⟨a, b⟩, c, s⟩ ih hs
  have hs' : s ≠ 0 := hs
  unfold serW at ih ⊢
  rw [W_unfold (ser_dec bxor3 bmaj)]
  by_cases hc : scond ((a, b), (c, s)) = true
  · rw [if_pos hc]
    obtain ⟨h1, h2⟩ := ih hc (push_ne_zero _ hs')
    refine ⟨h1, h2.trans ?_⟩
    show P (a / 2 + b / 2 + (bmaj (decide (a % 2 = 1)) (decide (b % 2 = 1)) c).toNat)
      (push (bxor3 (decide (a % 2 = 1)) (decide (b % 2 = 1)) c) s) = P (a + b + c.toNat) s
    rw [P_push _ _ hs']
    congr 1
    rw [push_eq]
    have ea := Nat.div_add_mod a 2
    have eb := Nat.div_add_mod b 2
    rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
      rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;>
      cases c <;> simp [ha, hb, bxor3, bmaj] <;> omega
  · rw [if_neg hc]
    have hab : a = 0 ∧ b = 0 := by simpa [scond] using hc
    obtain ⟨rfl, rfl⟩ := hab
    refine ⟨hs', ?_⟩
    show P 0 (push c s) = P (0 + 0 + c.toNat) s
    rw [P_push _ _ hs', push_eq]

theorem add_polyTime : IsPolyTime (fun p : ℕ × ℕ => p.1 + p.2) := by
  have h1 : IsPolyTime (fun p : ℕ × ℕ => serW bxor3 bmaj (p, (false, 1))) :=
    PT.comp (ser_pt bxor3 bmaj) (PT.pair PT.id' (PT.const (false, 1)))
  have h2 : IsPolyTime (fun p : ℕ × ℕ => P 0 (push (serW bxor3 bmaj (p, (false, 1))).2.1
      (serW bxor3 bmaj (p, (false, 1))).2.2)) :=
    P_pt (PT.const 0) (push_pt (PT.comp PT.fst (PT.comp PT.snd h1))
      (PT.comp PT.snd (PT.comp PT.snd h1)))
  refine of_eq h2 ?_
  intro p
  have := (add_spec (p, (false, 1)) (by simp)).2
  rw [this, P_one]
  simp

theorem succ_pt : IsPolyTime (fun n : ℕ => n + 1) :=
  PT.comp (g := fun p : ℕ × ℕ => p.1 + p.2) add_polyTime (PT.pair PT.id' (PT.const 1))

-- Comparison and truncated subtraction

theorem lt_spec : ∀ x : (ℕ × ℕ) × (Bool × ℕ),
    (serW bxor3 bbor x).2.1 = decide (x.1.1 < x.1.2 + x.2.1.toNat) := by
  intro x
  refine W_induction (ser_dec bxor3 bbor) (motive := fun x =>
    (serW bxor3 bbor x).2.1 = decide (x.1.1 < x.1.2 + x.2.1.toNat)) ?_ x
  rintro ⟨⟨a, b⟩, c, s⟩ ih
  unfold serW at ih ⊢
  rw [W_unfold (ser_dec bxor3 bbor)]
  by_cases hc : scond ((a, b), (c, s)) = true
  · rw [if_pos hc, ih hc]
    show decide (a / 2 < b / 2 + (bbor (decide (a % 2 = 1)) (decide (b % 2 = 1)) c).toNat)
      = decide (a < b + c.toNat)
    have ea := Nat.div_add_mod a 2
    have eb := Nat.div_add_mod b 2
    rw [decide_eq_decide]
    rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
      rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;>
      cases c <;> simp [ha, hb, bbor] <;> omega
  · rw [if_neg hc]
    have hab : a = 0 ∧ b = 0 := by simpa [scond] using hc
    obtain ⟨rfl, rfl⟩ := hab
    show c = decide (0 < 0 + c.toNat)
    cases c <;> simp

theorem sub_spec : ∀ x : (ℕ × ℕ) × (Bool × ℕ), x.2.2 ≠ 0 → x.1.2 + x.2.1.toNat ≤ x.1.1 →
    (serW bxor3 bbor x).2.2 ≠ 0 ∧
      P 0 (serW bxor3 bbor x).2.2 = P (x.1.1 - x.1.2 - x.2.1.toNat) x.2.2 := by
  intro x
  refine W_induction (ser_dec bxor3 bbor) (motive := fun x => x.2.2 ≠ 0 →
    x.1.2 + x.2.1.toNat ≤ x.1.1 → (serW bxor3 bbor x).2.2 ≠ 0 ∧
      P 0 (serW bxor3 bbor x).2.2 = P (x.1.1 - x.1.2 - x.2.1.toNat) x.2.2) ?_ x
  rintro ⟨⟨a, b⟩, c, s⟩ ih hs hle
  have hs' : s ≠ 0 := hs
  have hle' : b + c.toNat ≤ a := hle
  unfold serW at ih ⊢
  rw [W_unfold (ser_dec bxor3 bbor)]
  have ea := Nat.div_add_mod a 2
  have eb := Nat.div_add_mod b 2
  by_cases hc : scond ((a, b), (c, s)) = true
  · rw [if_pos hc]
    have hle2 : b / 2 + (bbor (decide (a % 2 = 1)) (decide (b % 2 = 1)) c).toNat ≤ a / 2 := by
      revert hle'
      rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
        rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;>
        cases c <;> simp [ha, hb, bbor] <;> omega
    obtain ⟨h1, h2⟩ := ih hc (push_ne_zero _ hs') hle2
    refine ⟨h1, h2.trans ?_⟩
    show P (a / 2 - b / 2 - (bbor (decide (a % 2 = 1)) (decide (b % 2 = 1)) c).toNat)
      (push (bxor3 (decide (a % 2 = 1)) (decide (b % 2 = 1)) c) s) = P (a - b - c.toNat) s
    rw [P_push _ _ hs']
    congr 1
    rw [push_eq]
    revert hle' hle2
    rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
      rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;>
      cases c <;> simp [ha, hb, bxor3, bbor] <;> omega
  · rw [if_neg hc]
    have hab : a = 0 ∧ b = 0 := by simpa [scond] using hc
    obtain ⟨rfl, rfl⟩ := hab
    refine ⟨hs', ?_⟩
    have hc0 : c = false := by
      revert hle'
      cases c <;> simp
    subst hc0
    rfl

theorem lt_polyTime : IsPolyTime (fun p : ℕ × ℕ => decide (p.1 < p.2)) := by
  have h1 : IsPolyTime (fun p : ℕ × ℕ => serW bxor3 bbor (p, (false, 1))) :=
    PT.comp (ser_pt bxor3 bbor) (PT.pair PT.id' (PT.const (false, 1)))
  have h2 : IsPolyTime (fun p : ℕ × ℕ => (serW bxor3 bbor (p, (false, 1))).2.1) :=
    PT.comp PT.fst (PT.comp PT.snd h1)
  refine of_eq h2 ?_
  intro p
  rw [lt_spec]
  simp

theorem sub_polyTime : IsPolyTime (fun p : ℕ × ℕ => p.1 - p.2) := by
  have h1 : IsPolyTime (fun p : ℕ × ℕ => serW bxor3 bbor (p, (false, 1))) :=
    PT.comp (ser_pt bxor3 bbor) (PT.pair PT.id' (PT.const (false, 1)))
  have h2 : IsPolyTime (fun p : ℕ × ℕ => P 0 (serW bxor3 bbor (p, (false, 1))).2.2) :=
    P_pt (PT.const 0) (PT.comp PT.snd (PT.comp PT.snd h1))
  have h3 : IsPolyTime (fun p : ℕ × ℕ => if decide (p.1 < p.2) then 0
      else P 0 (serW bxor3 bbor (p, (false, 1))).2.2) :=
    PT.ite lt_polyTime (PT.const 0) h2
  refine of_eq h3 ?_
  intro p
  by_cases h : p.1 < p.2
  · simp [h]
    omega
  · have := (sub_spec (p, (false, 1)) (by simp) (by simp; omega)).2
    simp only [h, decide_false, Bool.false_eq_true, if_false]
    rw [this, P_one]
    simp

theorem eq_polyTime : IsPolyTime (fun p : ℕ × ℕ => decide (p.1 = p.2)) := by
  have hswap : IsPolyTime (fun p : ℕ × ℕ => decide (p.2 < p.1)) :=
    PT.comp (g := fun p : ℕ × ℕ => decide (p.1 < p.2)) lt_polyTime (PT.pair PT.snd PT.fst)
  refine of_eq (bool2 (fun x y => !x && !y) lt_polyTime hswap) ?_
  intro p
  rcases lt_trichotomy p.1 p.2 with h | h | h
  · have h2 : ¬ p.2 < p.1 := by omega
    have h3 : p.1 ≠ p.2 := by omega
    simp [h, h3]
  · simp [h]
  · have h2 : ¬ p.1 < p.2 := by omega
    have h3 : p.1 ≠ p.2 := by omega
    simp [h, h3]

theorem pred_pt : IsPolyTime (fun n : ℕ => n - 1) :=
  PT.comp (g := fun p : ℕ × ℕ => p.1 - p.2) sub_polyTime (PT.pair PT.id' (PT.const 1))

-- Bit length and binary logarithm

/-- Guard of the counting loop. -/
def zcond (x : ℕ × ℕ) : Bool := !decide (x.1 = 0)

/-- Body of the counting loop: halve and count. -/
def zstep (x : ℕ × ℕ) : ℕ × ℕ := (x.1 / 2, x.2 + 1)

/-- Measure of the counting loop. -/
def zmu (x : ℕ × ℕ) : ℕ := Nat.size x.1

theorem z_dec : ∀ a, zcond a = true → zmu (zstep a) < zmu a := by
  rintro ⟨n, k⟩ h
  have hn : n ≠ 0 := by simpa [zcond] using h
  have := size_half hn
  show Nat.size (n / 2) < Nat.size n
  omega

theorem z_pt : IsPolyTime (W zcond zstep zmu) := by
  refine loopW zcond zstep ?_ ?_ zmu 1 z_dec ?_ ?_
  · exact bool1 (fun b => !b) (PT.comp PT.isZero PT.fst)
  · exact PT.pair (PT.comp PT.half PT.fst) (PT.comp (g := fun n : ℕ => n + 1) succ_pt PT.snd)
  · rintro ⟨n, k⟩
    rw [len_pair, len_nat, len_nat]
    show Nat.size n ≤ _
    omega
  · rintro ⟨n, k⟩ _
    show len (n / 2, k + 1) ≤ len (n, k) + 1
    simp only [len_pair, len_nat]
    have h1 := size_half_le n
    have h2 : Nat.size (k + 1) ≤ Nat.size k + 1 := size_le_succ (by omega)
    omega

theorem z_spec : ∀ x : ℕ × ℕ, (W zcond zstep zmu x).2 = x.2 + Nat.size x.1 := by
  intro x
  refine W_induction z_dec (motive := fun x =>
    (W zcond zstep zmu x).2 = x.2 + Nat.size x.1) ?_ x
  rintro ⟨n, k⟩ ih
  rw [W_unfold z_dec]
  by_cases hc : zcond (n, k) = true
  · rw [if_pos hc, ih hc]
    have hn : n ≠ 0 := by simpa [zcond] using hc
    have := size_half hn
    show k + 1 + Nat.size (n / 2) = k + Nat.size n
    omega
  · rw [if_neg hc]
    have hn : n = 0 := by simpa [zcond] using hc
    subst hn
    simp

theorem size_pt : IsPolyTime (fun n : ℕ => Nat.size n) := by
  have h : IsPolyTime (fun n : ℕ => (W zcond zstep zmu (n, 0)).2) :=
    PT.comp PT.snd (PT.comp z_pt (PT.pair PT.id' (PT.const 0)))
  refine of_eq h ?_
  intro n
  rw [z_spec]
  simp

theorem log2_eq (n : ℕ) : Nat.log2 n = Nat.size n - 1 := by
  by_cases hn : n = 0
  · subst hn
    simp
  · rw [Nat.log2_eq_log_two]
    have h1 : Nat.size n ≤ Nat.log 2 n + 1 := by
      rw [Nat.size_le]
      exact Nat.lt_pow_succ_log_self (by norm_num) n
    have h2 : Nat.log 2 n < Nat.size n := by
      rw [Nat.lt_size]
      exact Nat.pow_log_le_self 2 hn
    omega

theorem log2_polyTime : IsPolyTime (fun n : ℕ => Nat.log2 n) := by
  refine of_eq (PT.comp (g := fun n : ℕ => n - 1) pred_pt size_pt) ?_
  intro n
  rw [log2_eq]

-- Shifts, bit tests and low bits

/-- Guard of the shift loop: bits left and shift count left. -/
def hcond (x : (ℕ × ℕ) × ℕ) : Bool := !(decide (x.1.1 = 0) || decide (x.1.2 = 0))

/-- Body of the shift loop: drop the low bit, count down, remember the bit. -/
def hstep (x : (ℕ × ℕ) × ℕ) : (ℕ × ℕ) × ℕ :=
  ((x.1.1 / 2, x.1.2 - 1), push (decide (x.1.1 % 2 = 1)) x.2)

/-- Measure of the shift loop. -/
def hmu (x : (ℕ × ℕ) × ℕ) : ℕ := Nat.size x.1.1

theorem h_dec : ∀ a, hcond a = true → hmu (hstep a) < hmu a := by
  rintro ⟨⟨n, i⟩, s⟩ h
  have hn : n ≠ 0 := by
    rintro rfl
    simp [hcond] at h
  have := size_half hn
  show Nat.size (n / 2) < Nat.size n
  omega

theorem h_pt : IsPolyTime (W hcond hstep hmu) := by
  have hn : IsPolyTime (fun x : (ℕ × ℕ) × ℕ => x.1.1) := PT.comp PT.fst PT.fst
  have hi : IsPolyTime (fun x : (ℕ × ℕ) × ℕ => x.1.2) := PT.comp PT.snd PT.fst
  refine loopW hcond hstep ?_ ?_ hmu 1 h_dec ?_ ?_
  · exact bool2 (fun p q => !(p || q)) (PT.comp PT.isZero hn) (PT.comp PT.isZero hi)
  · exact PT.pair (PT.pair (PT.comp PT.half hn) (PT.comp (g := fun n : ℕ => n - 1) pred_pt hi))
      (push_pt (PT.comp PT.odd hn) PT.snd)
  · rintro ⟨⟨n, i⟩, s⟩
    rw [len_pair, len_pair, len_nat]
    show Nat.size n ≤ _
    omega
  · rintro ⟨⟨n, i⟩, s⟩ _
    show len ((n / 2, i - 1), push (decide (n % 2 = 1)) s) ≤ len ((n, i), s) + 1
    simp only [len_pair, len_nat]
    have h1 := size_half_le n
    have h2 : Nat.size (i - 1) ≤ Nat.size i := Nat.size_le_size (Nat.sub_le i 1)
    have h3 := size_push_le (decide (n % 2 = 1)) s
    omega

theorem h_spec : ∀ x : (ℕ × ℕ) × ℕ, (W hcond hstep hmu x).1.1 = x.1.1 / 2 ^ x.1.2 ∧
    (x.2 ≠ 0 → (W hcond hstep hmu x).2 ≠ 0 ∧
      P 0 (W hcond hstep hmu x).2 = P (x.1.1 % 2 ^ x.1.2) x.2) := by
  intro x
  refine W_induction h_dec (motive := fun x =>
    (W hcond hstep hmu x).1.1 = x.1.1 / 2 ^ x.1.2 ∧
    (x.2 ≠ 0 → (W hcond hstep hmu x).2 ≠ 0 ∧
      P 0 (W hcond hstep hmu x).2 = P (x.1.1 % 2 ^ x.1.2) x.2)) ?_ x
  rintro ⟨⟨n, i⟩, s⟩ ih
  rw [W_unfold h_dec]
  by_cases hc : hcond ((n, i), s) = true
  · rw [if_pos hc]
    obtain ⟨h1, h2⟩ := ih hc
    have hni : n ≠ 0 ∧ i ≠ 0 := by simpa [hcond] using hc
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    have e1 : n / 2 / 2 ^ j = n / 2 ^ (j + 1) := by
      rw [Nat.div_div_eq_div_mul, pow_succ']
    have e2 : push (decide (n % 2 = 1)) (n / 2 % 2 ^ j) = n % 2 ^ (j + 1) := by
      rw [push_eq, pow_succ', Nat.mod_mul]
      have hbit : (decide (n % 2 = 1)).toNat = n % 2 := by
        rcases Nat.mod_two_eq_zero_or_one n with hn | hn <;> simp [hn]
      omega
    refine ⟨h1.trans e1, ?_⟩
    intro hs
    have hs' : s ≠ 0 := hs
    obtain ⟨h3, h4⟩ := h2 (push_ne_zero _ hs')
    refine ⟨h3, h4.trans ?_⟩
    show P (n / 2 % 2 ^ j) (push (decide (n % 2 = 1)) s) = P (n % 2 ^ (j + 1)) s
    rw [P_push _ _ hs', e2]
  · rw [if_neg hc]
    have hni : n = 0 ∨ i = 0 := by
      by_contra hcon
      rw [not_or] at hcon
      exact hc (by simp [hcond, hcon.1, hcon.2])
    rcases hni with rfl | rfl
    · simp
    · simp [Nat.mod_one]

theorem shiftRight_polyTime : IsPolyTime (fun p : ℕ × ℕ => p.1 / 2 ^ p.2) := by
  have h : IsPolyTime (fun p : ℕ × ℕ => (W hcond hstep hmu (p, 1)).1.1) :=
    PT.comp PT.fst (PT.comp PT.fst (PT.comp h_pt (PT.pair PT.id' (PT.const 1))))
  refine of_eq h ?_
  intro p
  exact (h_spec (p, 1)).1

theorem testBit_polyTime : IsPolyTime (fun p : ℕ × ℕ => p.1.testBit p.2) := by
  refine of_eq (PT.comp (g := fun n : ℕ => decide (n % 2 = 1)) PT.odd shiftRight_polyTime) ?_
  intro p
  rw [Nat.testBit_eq_decide_div_mod_eq]

theorem lowBits_polyTime : IsPolyTime (fun p : ℕ × ℕ => p.1 % 2 ^ p.2) := by
  have h : IsPolyTime (fun p : ℕ × ℕ => P 0 (W hcond hstep hmu (p, 1)).2) :=
    P_pt (PT.const 0) (PT.comp PT.snd (PT.comp h_pt (PT.pair PT.id' (PT.const 1))))
  refine of_eq h ?_
  intro p
  have := ((h_spec (p, 1)).2 (by simp)).2
  rw [this, P_one]

end Erdos78Arith1
end

-- ===== part: Arith2 =====
section
open ComplexityTheory

/- Multiplication, division and remainder of binary naturals are polynomial-time computable,
  given addition, subtraction and comparison. Pure functional programming over the toolkit. -/
namespace Erdos78Arith2

/- Size bookkeeping. -/

theorem len_nat (n : ℕ) : (BitstringEncoding.bitEncode n).length = Nat.size n := by
  show (Computability.encodeNat n).length = _
  rw [Erdos78Prim2.encodeNat_eq_bits, Nat.size_eq_bits_len]

theorem len_pair {α β : Type} [BitstringEncoding α] [BitstringEncoding β] (a : α) (b : β) :
    (BitstringEncoding.bitEncode (a, b)).length =
      2 * (BitstringEncoding.bitEncode a).length + 1 + (BitstringEncoding.bitEncode b).length := by
  show (BitstringEncoding.delimit (BitstringEncoding.bitEncode a) ++
    BitstringEncoding.bitEncode b).length = _
  simp [BitstringEncoding.length_delimit]

theorem size_mul_pow (a i : ℕ) : Nat.size (a * 2 ^ i) ≤ Nat.size a + i := by
  rw [Nat.size_le, pow_add]
  exact Nat.mul_lt_mul_of_pos_right (Nat.lt_size_self a) (by positivity)

theorem size_div_pow (b i : ℕ) : Nat.size (b / 2 ^ i) ≤ Nat.size b :=
  Nat.size_le_size (Nat.div_le_self _ _)

/- A loop driven by a counter that is halved every round: it runs exactly as many rounds as the
  counter has bits. -/
theorem counterLoop {α : Type} [BitstringEncoding α] (step : α → α) (cnt : α → ℕ)
    (hs : IsPolyTime step) (hc : IsPolyTime cnt) (hcnt : ∀ x, cnt (step x) = cnt x / 2)
    (pB : Polynomial ℕ)
    (hT : ∀ x, Nat.size (cnt x) ≤ (BitstringEncoding.bitEncode x).length)
    (hB : ∀ x i, i ≤ Nat.size (cnt x) →
      (BitstringEncoding.bitEncode (step^[i] x)).length ≤
        pB.eval (BitstringEncoding.bitEncode x).length) :
    IsPolyTime (fun x => step^[Nat.size (cnt x)] x) := by
  have hiter : ∀ x i, cnt (step^[i] x) = cnt x / 2 ^ i := by
    intro x i
    induction i with
    | zero => simp
    | succ i ih => rw [Function.iterate_succ_apply', hcnt, ih, Nat.div_div_eq_div_mul, pow_succ]
  have hcond : IsPolyTime (fun x : α => if decide (cnt x = 0) then false else true) :=
    PT.ite (PT.comp PT.isZero hc) (PT.const false) (PT.const true)
  refine PT.loop _ step hcond hs Polynomial.X pB _ ?_
  intro x
  refine ⟨Nat.size (cnt x), ?_, hB x, ?_, ?_, rfl⟩
  · simpa using hT x
  · intro i hi
    have h2 : 2 ^ i ≤ cnt x := Nat.lt_size.1 hi
    have h3 : cnt x / 2 ^ i ≠ 0 := (Nat.div_pos h2 (by positivity)).ne'
    simp [hiter, h3]
  · have h3 : cnt x / 2 ^ Nat.size (cnt x) = 0 := Nat.div_eq_of_lt (Nat.lt_size_self _)
    simp [hiter, h3]

/- Multiplication by shift-and-add. State (a, b, acc). -/

def mulStep (s : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  (2 * s.1, s.2.1 / 2, if decide (s.2.1 % 2 = 1) then s.2.2 + s.1 else s.2.2)

theorem mulStep_polyTime (hadd : IsPolyTime (fun p : ℕ × ℕ => p.1 + p.2)) :
    IsPolyTime mulStep :=
  PT.pair (PT.comp PT.double PT.fst)
    (PT.pair (PT.comp PT.half (PT.comp PT.fst PT.snd))
      (PT.ite (PT.comp PT.odd (PT.comp PT.fst PT.snd))
        (PT.comp hadd (PT.pair (PT.comp PT.snd PT.snd) PT.fst)) (PT.comp PT.snd PT.snd)))

theorem mulStep_iter (a b acc i : ℕ) :
    mulStep^[i] (a, b, acc) = (a * 2 ^ i, b / 2 ^ i, acc + a * (b % 2 ^ i)) := by
  induction i with
  | zero => simp [Nat.mod_one]
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih]
    have h1 : 2 * (a * 2 ^ i) = a * 2 ^ (i + 1) := by ring
    have h2 : b / 2 ^ i / 2 = b / 2 ^ (i + 1) := by rw [Nat.div_div_eq_div_mul, pow_succ]
    have h3 : b % 2 ^ (i + 1) = b % 2 ^ i + 2 ^ i * (b / 2 ^ i % 2) := Nat.mod_pow_succ
    have h4 : b / 2 ^ i % 2 = 0 ∨ b / 2 ^ i % 2 = 1 := by omega
    simp only [mulStep, h1, h2, h3]
    rcases h4 with h | h
    · simp [h]
    · simp [h]; ring

theorem mulLoop_polyTime (hadd : IsPolyTime (fun p : ℕ × ℕ => p.1 + p.2)) :
    IsPolyTime (fun s : ℕ × ℕ × ℕ => mulStep^[Nat.size s.2.1] s) := by
  refine counterLoop mulStep (fun s => s.2.1) (mulStep_polyTime hadd) (PT.comp PT.fst PT.snd)
    (fun _ => rfl) (Polynomial.C 5 * Polynomial.X + Polynomial.C 5) ?_ ?_
  · rintro ⟨a, b, acc⟩
    simp only [len_pair, len_nat]
    omega
  · rintro ⟨a, b, acc⟩ i hi
    rw [mulStep_iter]
    simp only [len_pair, len_nat, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X]
    have h1 := size_mul_pow a i
    have h2 := size_div_pow b i
    have h3 : Nat.size (acc + a * (b % 2 ^ i)) ≤ Nat.size acc + Nat.size a + i + 1 := by
      rw [Nat.size_le]
      have e1 : acc < 2 ^ Nat.size acc := Nat.lt_size_self acc
      have e2 : a * (b % 2 ^ i) < 2 ^ Nat.size a * 2 ^ i :=
        Nat.mul_lt_mul'' (Nat.lt_size_self a) (Nat.mod_lt _ (by positivity))
      have e3 : 2 ^ Nat.size acc ≤ 2 ^ (Nat.size acc + Nat.size a + i) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      have e4 : 2 ^ Nat.size a * 2 ^ i ≤ 2 ^ (Nat.size acc + Nat.size a + i) := by
        rw [← pow_add]
        exact Nat.pow_le_pow_right (by norm_num) (by omega)
      have e5 : 2 ^ (Nat.size acc + Nat.size a + i + 1) =
          2 * 2 ^ (Nat.size acc + Nat.size a + i) := by ring
      omega
    simp only at hi
    omega

theorem mulLoop_val (a b : ℕ) :
    mulStep^[Nat.size b] (a, b, 0) = (a * 2 ^ Nat.size b, 0, a * b) := by
  rw [mulStep_iter, Nat.div_eq_of_lt (Nat.lt_size_self b), Nat.mod_eq_of_lt (Nat.lt_size_self b),
    zero_add]

theorem mul_polyTime (hadd : IsPolyTime (fun p : ℕ × ℕ => p.1 + p.2)) :
    IsPolyTime (fun p : ℕ × ℕ => p.1 * p.2) := by
  have h := PT.comp (PT.comp PT.snd PT.snd)
    (PT.comp (mulLoop_polyTime hadd) (PT.pair PT.fst (PT.pair PT.snd (PT.const 0))))
  have e : (fun p : ℕ × ℕ => p.1 * p.2) =
      (fun p : ℕ × ℕ => (mulStep^[Nat.size p.2] (p.1, p.2, 0)).2.2) := by
    funext p
    rw [mulLoop_val]
  rw [e]
  exact h

/-- Shifting up: the second argument times two to the bit length of the first. -/
theorem shiftUp_polyTime (hadd : IsPolyTime (fun p : ℕ × ℕ => p.1 + p.2)) :
    IsPolyTime (fun p : ℕ × ℕ => p.2 * 2 ^ Nat.size p.1) := by
  have h := PT.comp PT.fst
    (PT.comp (mulLoop_polyTime hadd) (PT.pair PT.snd (PT.pair PT.fst (PT.const 0))))
  have e : (fun p : ℕ × ℕ => p.2 * 2 ^ Nat.size p.1) =
      (fun p : ℕ × ℕ => (mulStep^[Nat.size p.1] (p.2, p.1, 0)).1) := by
    funext p
    rw [mulLoop_val]
  rw [e]
  exact h

/- Division with remainder by shift-and-subtract. State (r, d, q, c): remainder so far, the
  shifted divisor, quotient so far, and a counter. -/

def divStep (s : ℕ × ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ × ℕ :=
  (if decide (s.1 < s.2.1) then s.1 else s.1 - s.2.1, s.2.1 / 2,
    if decide (s.1 < s.2.1) then 2 * s.2.2.1 else 2 * s.2.2.1 + 1, s.2.2.2 / 2)

theorem divStep_polyTime (hsub : IsPolyTime (fun p : ℕ × ℕ => p.1 - p.2))
    (hlt : IsPolyTime (fun p : ℕ × ℕ => decide (p.1 < p.2))) : IsPolyTime divStep :=
  have hc : IsPolyTime (fun s : ℕ × ℕ × ℕ × ℕ => decide (s.1 < s.2.1)) :=
    PT.comp hlt (PT.pair PT.fst (PT.comp PT.fst PT.snd))
  have hq : IsPolyTime (fun s : ℕ × ℕ × ℕ × ℕ => s.2.2.1) :=
    PT.comp PT.fst (PT.comp PT.snd PT.snd)
  PT.pair (PT.ite hc PT.fst (PT.comp hsub (PT.pair PT.fst (PT.comp PT.fst PT.snd))))
    (PT.pair (PT.comp PT.half (PT.comp PT.fst PT.snd))
      (PT.pair (PT.ite hc (PT.comp (g := fun n : ℕ => 2 * n) PT.double hq)
        (PT.comp (g := fun n : ℕ => 2 * n + 1) PT.doubleSucc hq))
        (PT.comp PT.half (PT.comp PT.snd (PT.comp PT.snd PT.snd)))))

theorem divStep_bound (r d q c i : ℕ) :
    (divStep^[i] (r, d, q, c)).1 ≤ r ∧ (divStep^[i] (r, d, q, c)).2.1 ≤ d ∧
      (divStep^[i] (r, d, q, c)).2.2.1 + 1 ≤ (q + 1) * 2 ^ i ∧
      (divStep^[i] (r, d, q, c)).2.2.2 ≤ c := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    generalize divStep^[i] (r, d, q, c) = s at ih
    obtain ⟨r', d', q', c'⟩ := s
    obtain ⟨h1, h2, h3, h4⟩ := ih
    simp only at h1 h2 h3 h4
    have e : (q + 1) * 2 ^ (i + 1) = 2 * ((q + 1) * 2 ^ i) := by ring
    simp only [divStep, e]
    refine ⟨?_, ?_, ?_, ?_⟩
    · split <;> omega
    · omega
    · split <;> omega
    · omega

theorem divLoop_polyTime (hsub : IsPolyTime (fun p : ℕ × ℕ => p.1 - p.2))
    (hlt : IsPolyTime (fun p : ℕ × ℕ => decide (p.1 < p.2))) :
    IsPolyTime (fun s : ℕ × ℕ × ℕ × ℕ => divStep^[Nat.size s.2.2.2] s) := by
  refine counterLoop divStep (fun s => s.2.2.2) (divStep_polyTime hsub hlt)
    (PT.comp PT.snd (PT.comp PT.snd PT.snd))
    (fun _ => rfl) (Polynomial.C 5 * Polynomial.X + Polynomial.C 5) ?_ ?_
  · rintro ⟨r, d, q, c⟩
    simp only [len_pair, len_nat]
    omega
  · rintro ⟨r, d, q, c⟩ i hi
    obtain ⟨h1, h2, h3, h4⟩ := divStep_bound r d q c i
    generalize divStep^[i] (r, d, q, c) = s at h1 h2 h3 h4
    obtain ⟨r', d', q', c'⟩ := s
    simp only at h1 h2 h3 h4 hi
    simp only [len_pair, len_nat, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X]
    have g1 := Nat.size_le_size h1
    have g2 := Nat.size_le_size h2
    have g4 := Nat.size_le_size h4
    have g3 : Nat.size q' ≤ Nat.size q + i := by
      rw [Nat.size_le, pow_add]
      have e1 : q + 1 ≤ 2 ^ Nat.size q := Nat.lt_size_self q
      have e2 : (q + 1) * 2 ^ i ≤ 2 ^ Nat.size q * 2 ^ i := Nat.mul_le_mul_right _ e1
      omega
    omega

/-- Correctness of the division loop: started with the divisor shifted up by j places and a
  remainder below twice that, j + 1 rounds leave a remainder below the divisor and preserve
  quotient times divisor plus remainder. -/
theorem divStep_run (b : ℕ) : ∀ j r q c : ℕ, r < b * 2 ^ (j + 1) →
    (divStep^[j + 1] (r, b * 2 ^ j, q, c)).1 < b ∧
      q * (b * 2 ^ (j + 1)) + r =
        (divStep^[j + 1] (r, b * 2 ^ j, q, c)).2.2.1 * b + (divStep^[j + 1] (r, b * 2 ^ j, q, c)).1 := by
  intro j
  induction j with
  | zero =>
    intro r q c hr
    simp only [zero_add, pow_one, pow_zero, mul_one, Function.iterate_one] at hr ⊢
    by_cases h : r < b
    · have e : divStep (r, b, q, c) = (r, b / 2, 2 * q, c / 2) := by simp [divStep, h]
      rw [e]
      exact ⟨h, by ring⟩
    · have e : divStep (r, b, q, c) = (r - b, b / 2, 2 * q + 1, c / 2) := by simp [divStep, h]
      rw [e]
      have e3 : (2 * q + 1) * b = q * (b * 2) + b := by ring
      simp only [e3]
      constructor <;> omega
  | succ j ih =>
    intro r q c hr
    rw [Function.iterate_succ_apply]
    have hd : b * 2 ^ (j + 1) / 2 = b * 2 ^ j := by
      rw [pow_succ, ← mul_assoc]
      exact Nat.mul_div_cancel _ (by norm_num)
    have e2 : b * 2 ^ (j + 1 + 1) = 2 * (b * 2 ^ (j + 1)) := by ring
    by_cases h : r < b * 2 ^ (j + 1)
    · have e : divStep (r, b * 2 ^ (j + 1), q, c) = (r, b * 2 ^ j, 2 * q, c / 2) := by
        simp [divStep, h, hd]
      rw [e]
      obtain ⟨h1, h2⟩ := ih r (2 * q) (c / 2) h
      refine ⟨h1, ?_⟩
      rw [← h2]
      ring
    · have e : divStep (r, b * 2 ^ (j + 1), q, c) =
          (r - b * 2 ^ (j + 1), b * 2 ^ j, 2 * q + 1, c / 2) := by
        simp [divStep, h, hd]
      rw [e]
      obtain ⟨h1, h2⟩ := ih (r - b * 2 ^ (j + 1)) (2 * q + 1) (c / 2) (by omega)
      refine ⟨h1, ?_⟩
      rw [← h2]
      have e3 : (2 * q + 1) * (b * 2 ^ (j + 1)) = q * (2 * (b * 2 ^ (j + 1))) + b * 2 ^ (j + 1) := by
        ring
      rw [e2, e3]
      omega

/-- The start state of the division loop. -/
def divInit (p : ℕ × ℕ) : ℕ × ℕ × ℕ × ℕ :=
  (p.1, p.2 * 2 ^ Nat.size p.1, 0, 1 * 2 ^ Nat.size p.1)

theorem divInit_polyTime (hadd : IsPolyTime (fun p : ℕ × ℕ => p.1 + p.2)) : IsPolyTime divInit :=
  PT.pair PT.fst (PT.pair (shiftUp_polyTime hadd)
    (PT.pair (PT.const 0) (PT.comp (g := fun p : ℕ × ℕ => p.2 * 2 ^ Nat.size p.1)
      (shiftUp_polyTime hadd) (PT.pair PT.fst (PT.const 1)))))

theorem divLoop_val (a b : ℕ) (hb : 0 < b) :
    (divStep^[Nat.size (divInit (a, b)).2.2.2] (divInit (a, b))).2.2.1 = a / b ∧
      (divStep^[Nat.size (divInit (a, b)).2.2.2] (divInit (a, b))).1 = a % b := by
  have hsz : Nat.size (divInit (a, b)).2.2.2 = Nat.size a + 1 := by
    simp only [divInit, one_mul]
    exact Nat.size_pow
  rw [hsz]
  have hr : a < b * 2 ^ (Nat.size a + 1) := by
    have e1 : a < 2 ^ Nat.size a := Nat.lt_size_self a
    have e2 : 2 ^ Nat.size a ≤ b * 2 ^ Nat.size a := Nat.le_mul_of_pos_left _ hb
    have e3 : b * 2 ^ (Nat.size a + 1) = 2 * (b * 2 ^ Nat.size a) := by ring
    omega
  obtain ⟨h1, h2⟩ := divStep_run b (Nat.size a) a 0 (1 * 2 ^ Nat.size a) hr
  simp only [divInit]
  generalize divStep^[Nat.size a + 1] (a, b * 2 ^ Nat.size a, 0, 1 * 2 ^ Nat.size a) = s
    at h1 h2 ⊢
  rw [zero_mul, zero_add] at h2
  have hc := Nat.mul_comm b s.2.2.1
  have key := (Nat.div_mod_unique hb).2 ⟨(by omega : s.1 + b * s.2.2.1 = a), h1⟩
  exact ⟨key.1.symm, key.2.symm⟩

theorem divMod_polyTime (hadd : IsPolyTime (fun p : ℕ × ℕ => p.1 + p.2))
    (hsub : IsPolyTime (fun p : ℕ × ℕ => p.1 - p.2))
    (hlt : IsPolyTime (fun p : ℕ × ℕ => decide (p.1 < p.2))) :
    IsPolyTime (fun p : ℕ × ℕ => p.1 / p.2) ∧ IsPolyTime (fun p : ℕ × ℕ => p.1 % p.2) := by
  have hrun : IsPolyTime (fun p : ℕ × ℕ => divStep^[Nat.size (divInit p).2.2.2] (divInit p)) :=
    PT.comp (divLoop_polyTime hsub hlt) (divInit_polyTime hadd)
  have hz : IsPolyTime (fun p : ℕ × ℕ => decide (p.2 = 0)) := PT.comp PT.isZero PT.snd
  have hq := PT.ite hz (PT.const 0) (PT.comp (PT.comp PT.fst (PT.comp PT.snd PT.snd)) hrun)
  have hr := PT.ite hz PT.fst (PT.comp PT.fst hrun)
  have eq : (fun p : ℕ × ℕ => p.1 / p.2) = (fun p : ℕ × ℕ => if decide (p.2 = 0) then 0 else
      (divStep^[Nat.size (divInit p).2.2.2] (divInit p)).2.2.1) := by
    funext p
    obtain ⟨a, b⟩ := p
    by_cases hb : b = 0
    · simp [hb]
    · simp only [hb, decide_false, Bool.false_eq_true, if_false]
      exact (divLoop_val a b (Nat.pos_of_ne_zero hb)).1.symm
  have er : (fun p : ℕ × ℕ => p.1 % p.2) = (fun p : ℕ × ℕ => if decide (p.2 = 0) then p.1 else
      (divStep^[Nat.size (divInit p).2.2.2] (divInit p)).1) := by
    funext p
    obtain ⟨a, b⟩ := p
    by_cases hb : b = 0
    · simp [hb]
    · simp only [hb, decide_false, Bool.false_eq_true, if_false]
      exact (divLoop_val a b (Nat.pos_of_ne_zero hb)).2.symm
  rw [eq, er]
  exact ⟨hq, hr⟩

end Erdos78Arith2
end
section
open ComplexityTheory

namespace Erdos78Arith

theorem arithFacts : PT.ArithFacts where
  add := Erdos78Arith1.add_polyTime
  sub := Erdos78Arith1.sub_polyTime
  mul := Erdos78Arith2.mul_polyTime Erdos78Arith1.add_polyTime
  div := (Erdos78Arith2.divMod_polyTime Erdos78Arith1.add_polyTime Erdos78Arith1.sub_polyTime
    Erdos78Arith1.lt_polyTime).1
  mod := (Erdos78Arith2.divMod_polyTime Erdos78Arith1.add_polyTime Erdos78Arith1.sub_polyTime
    Erdos78Arith1.lt_polyTime).2
  lt := Erdos78Arith1.lt_polyTime
  eq := Erdos78Arith1.eq_polyTime
  log2 := Erdos78Arith1.log2_polyTime
  testBit := Erdos78Arith1.testBit_polyTime
  shiftRight := Erdos78Arith1.shiftRight_polyTime
  lowBits := Erdos78Arith1.lowBits_polyTime

end Erdos78Arith
end

-- ===== part: NT =====
section
/-
Elementary number theory: a positive integer smaller than 4^n / (2n+1) cannot be
divisible by every q in 1..2n (otherwise the central binomial coefficient divides it).
-/

namespace Erdos78AvoidNT

theorem exists_not_dvd (n D : ℕ) (hD : 0 < D) (h : D * (2 * n + 1) < 4 ^ n) :
    ∃ q, 1 ≤ q ∧ q ≤ 2 * n ∧ ¬ q ∣ D := by
  by_contra hc
  push Not at hc
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp at h
    omega
  have h2n : 2 * n ≠ 0 := by omega
  have hdvd : (2 * n).choose n ∣ D := by
    rw [← Nat.factorization_prime_le_iff_dvd (Nat.choose_pos (by omega)).ne' hD.ne']
    intro p hp
    have hq := Nat.pow_log_le_self p h2n
    have hq1 : 1 ≤ p ^ Nat.log p (2 * n) := Nat.one_le_pow _ _ hp.pos
    have hpd := hc _ hq1 hq
    rw [hp.pow_dvd_iff_le_factorization hD.ne'] at hpd
    exact Nat.factorization_choose_le_log.trans hpd
  have hle := Nat.le_of_dvd hD hdvd
  have h4 := Nat.four_pow_le_two_mul_add_one_mul_central_binom n
  have hm := Nat.mul_le_mul_left (2 * n + 1) hle
  rw [Nat.mul_comm] at h
  omega

end Erdos78AvoidNT
end

/-! 用三阶矩将少量坏行与多数表决分开。 -/

open Filter Real Erdos78 ComplexityTheory
open Finset
namespace Cohen
noncomputable section

variable {α ι : Type}

lemma third_moment {A : Finset α} {G : Finset ι} {Z : ι → α → ℝ} {B ε : ℝ}
    (ne : A.Nonempty) (hb : 1 ≤ B) (hg : 8 * B ^ 2 ≤ G.card)
    (he : 0 ≤ ε) (he' : G.card ^ 2 * ε ≤ 1 / 4)
    (hs : ∀ i ∈ G, ∀ x ∈ A, Z i x ^ 2 = 1)
    (hp : ∀ i ∈ G, ∀ j ∈ G, i ≠ j →
      |∑ x ∈ A, Z i x * Z j x| ≤ ε * A.card)
    (ht : ∀ i ∈ G, ∀ j ∈ G, ∀ k ∈ G,
      |∑ x ∈ A, Z i x * Z j x * Z k x| ≤ ε * A.card) :
    ∃ x ∈ A, (∑ i ∈ G, Z i x) < -B := by
  classical
  let S (x : α) := ∑ i ∈ G, Z i x
  have ha : (0 : ℝ) < A.card := by exact_mod_cast card_pos.mpr ne
  have hG : (1 : ℝ) ≤ G.card := by nlinarith
  have hε : G.card * ε ≤ 1 / 4 := by
    exact le_trans (mul_le_mul_of_nonneg_right (by nlinarith : (G.card : ℝ) ≤ G.card ^ 2) he) he'
  have h2 : (G.card : ℝ) * A.card / 2 ≤ ∑ x ∈ A, S x ^ 2 := by
    simp only [S, sq, sum_mul, mul_sum]
    rw [sum_comm]
    calc
      _ ≤ ∑ _i ∈ G, ((A.card : ℝ) - G.card * (ε * A.card)) := by
        simp only [sum_const, nsmul_eq_mul]
        nlinarith only [mul_le_mul_of_nonneg_right hε (show 0 ≤ (G.card : ℝ) * A.card by positivity)]
      _ ≤ _ := by
        apply sum_le_sum
        intro i hi
        rw [sum_comm]
        calc
          _ = ∑ j ∈ G, ((if i = j then (A.card : ℝ) else 0) - ε * A.card) := by
            rw [sum_sub_distrib]
            simp [hi]
          _ ≤ _ := by
            apply sum_le_sum
            intro j hj
            split
            · next hij =>
                subst j
                rw [sum_congr rfl (g := fun _ => (1 : ℝ)) (fun x hx => by
                  simpa only [sq] using hs i hi x hx)]
                simp
                positivity
            · next hij =>
                rw [zero_sub]
                exact (abs_le.mp (hp j hj i hi (Ne.symm hij))).1
  have h3 : (∑ x ∈ A, S x ^ 3) ≤ (G.card : ℝ) * A.card / 4 := by
    simp only [S, pow_succ, pow_zero, one_mul, sum_mul, mul_sum]
    rw [sum_comm]
    calc
      _ ≤ ∑ _i ∈ G, ∑ _j ∈ G, ∑ _k ∈ G, ε * A.card := by
        apply sum_le_sum
        intro i hi
        rw [sum_comm]
        apply sum_le_sum
        intro j hj
        rw [sum_comm]
        exact sum_le_sum fun k hk => (abs_le.mp (ht k hk j hj i hi)).2
      _ ≤ _ := by
        simp only [sum_const, nsmul_eq_mul]
        nlinarith only [mul_le_mul_of_nonneg_right he' (show 0 ≤ (G.card : ℝ) * A.card by positivity)]
  by_contra! h
  have h0 : (0 : ℝ) ≤ ∑ x ∈ A, (S x ^ 3 - 3 * B * S x ^ 2 + 4 * B ^ 3) := by
    apply sum_nonneg
    intro x hx
    have hx' : -B ≤ S x := h x hx
    nlinarith only [mul_nonneg (show 0 ≤ S x + B by linarith) (sq_nonneg (S x - 2 * B))]
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul] at h0
  have hb' : 0 ≤ B := by linarith
  nlinarith only [h0, h3, mul_le_mul_of_nonneg_left h2 hb',
    mul_le_mul_of_nonneg_right hg (show 0 ≤ B * A.card by positivity),
    mul_le_mul_of_nonneg_right hb (show 0 ≤ (G.card : ℝ) * A.card by positivity),
    show 0 < (G.card : ℝ) * A.card by positivity]


lemma majority {A : Finset α} {I G : Finset ι} {Z : ι → α → ℝ} {B ε : ℝ}
    (ne : A.Nonempty) (sub : G ⊆ I) (bad : (I.card : ℝ) - G.card ≤ B)
    (hb : 1 ≤ B) (hg : 8 * B ^ 2 ≤ G.card)
    (he : 0 ≤ ε) (he' : (G.card : ℝ) ^ 2 * ε ≤ 1 / 4)
    (hs : ∀ i ∈ I, ∀ x ∈ A, Z i x ^ 2 = 1)
    (hp : ∀ i ∈ G, ∀ j ∈ G, i ≠ j →
      |∑ x ∈ A, Z i x * Z j x| ≤ ε * A.card)
    (ht : ∀ i ∈ G, ∀ j ∈ G, ∀ k ∈ G,
      |∑ x ∈ A, Z i x * Z j x * Z k x| ≤ ε * A.card) (b : Bool) :
    ∃ x ∈ A, decide (0 < ∑ i ∈ I, Z i x) = b := by
  classical
  let c : ℝ := if b then -1 else 1
  have hc : c ^ 2 = 1 := by cases b <;> norm_num [c]
  have ha : |c| = 1 := by cases b <;> norm_num [c]
  have h1 : ∃ x ∈ A, (∑ i ∈ G, c * Z i x) < -B := by
    apply third_moment (Z := fun i x => c * Z i x) ne hb hg he he'
    · intro i hi x hx
      rw [mul_pow, hc, hs i (sub hi) x hx, one_mul]
    · intro i hi j hj hij
      simp_rw [show ∀ x, c * Z i x * (c * Z j x) = Z i x * Z j x from fun x => by
        rw [mul_mul_mul_comm, ← sq, hc, one_mul]]
      exact hp i hi j hj hij
    · intro i hi j hj k hk
      simp_rw [show ∀ x, c * Z i x * (c * Z j x) * (c * Z k x) =
          c * (Z i x * Z j x * Z k x) from fun x => by
        rw [mul_mul_mul_comm c (Z i x), ← sq, hc, one_mul]; ring]
      rw [← mul_sum, abs_mul, ha, one_mul]
      exact ht i hi j hj k hk
  obtain ⟨x,hx,hlt⟩ := h1
  have h2 : (∑ i ∈ I \ G, c * Z i x) ≤ B := by
    calc
      _ ≤ ∑ _i ∈ I \ G, (1 : ℝ) := by
        apply sum_le_sum
        intro i hi
        have e := hs i (mem_sdiff.mp hi).1 x hx
        nlinarith [show (c * Z i x) ^ 2 = 1 by rw [mul_pow, hc, e, one_mul]]
      _ ≤ B := by
        rw [sum_const, nsmul_eq_mul, mul_one, card_sdiff_of_subset sub,
          Nat.cast_sub (card_le_card sub)]
        exact bad
  have h3 : c * (∑ i ∈ I, Z i x) < 0 := by
    rw [mul_sum, ← sum_sdiff sub]
    linarith
  refine ⟨x, hx, ?_⟩
  cases b <;> simp [c] at h3 ⊢ <;> linarith


/-- 从两个各含 k 个点的集合中取颜色，可排除含 2k 个点的齐次集。 -/
lemma split {n k m : ℕ} (s : Finset (Fin n)) (hs : s.card = m)
    (hm : 2 * k ≤ m) :
    ∃ A B : Finset ℕ, A.card = k ∧ B.card = k ∧
      (∀ x ∈ A, x < n) ∧ (∀ y ∈ B, y < n) ∧
      ∀ x ∈ A, ∀ y ∈ B, ∃ u ∈ s, ∃ v ∈ s, u < v ∧ u.val = x ∧ v.val = y := by
  let e := s.orderEmbOfFin hs
  let l : Fin k ↪ Fin m :=
    ⟨fun i => ⟨i.val, by omega⟩, fun i j hij => Fin.ext (congrArg (@Fin.val m) hij)⟩
  let r : Fin k ↪ Fin m :=
    ⟨fun i => ⟨k + i.val, by omega⟩,
      fun i j hij => Fin.ext (Nat.add_left_cancel (congrArg (@Fin.val m) hij))⟩
  let f := e.toEmbedding.trans Fin.valEmbedding
  refine ⟨univ.map (l.trans f), univ.map (r.trans f), by simp, by simp, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨i,_,rfl⟩ := mem_map.mp hx
    exact (e (l i)).isLt
  · intro x hx
    obtain ⟨i,_,rfl⟩ := mem_map.mp hx
    exact (e (r i)).isLt
  · intro x hx y hy
    obtain ⟨i,_,rfl⟩ := mem_map.mp hx
    obtain ⟨j,_,rfl⟩ := mem_map.mp hy
    refine ⟨_, s.orderEmbOfFin_mem hs (l i), _, s.orderEmbOfFin_mem hs (r j), e.strictMono ?_, rfl, rfl⟩
    change i.val < k + j.val
    omega

def hits (f : ℕ → ℕ → Bool) (n k : ℕ) : Prop :=
  ∀ A B : Finset ℕ, A.card = k → B.card = k →
    (∀ x ∈ A, x < n) → (∀ y ∈ B, y < n) →
    ∀ b : Bool, ∃ x ∈ A, ∃ y ∈ B, f x y = b

def readEdge (f : ℕ → ℕ → ℕ → Bool) (p : List Bool × ℕ × ℕ) : Bool :=
  decide (p.2.1 < p.2.2) && f p.1.length p.2.1 p.2.2

lemma graph_of_hits {n k m : ℕ} (f : ℕ → ℕ → ℕ → Bool) (h : hits (f n) n k)
    (hm : 2 * k ≤ m) : NoHomogeneousSet (explicitGraph (readEdge f) n) m := by
  have he (u v : Fin n) (hu : u < v) :
      (explicitGraph (readEdge f) n).Adj u v ↔ f n u v = true := by
    simp [explicitGraph, readEdge, SimpleGraph.fromRel_adj, hu.ne, hu, hu.not_gt]
  have hw (s : Finset (Fin n)) (hs : s.card = m) (b : Bool) :
      ∃ u ∈ s, ∃ v ∈ s, u < v ∧ f n u v = b := by
    obtain ⟨A,B,hA,hB,h₁,h₂,h₃⟩ := split s hs hm
    obtain ⟨x,hx,y,hy,hc⟩ := h A B hA hB h₁ h₂ b
    obtain ⟨u,hu,v,hv,hlt,rfl,rfl⟩ := h₃ x hx y hy
    exact ⟨u,hu,v,hv,hlt,hc⟩
  constructor
  · intro s hs
    obtain ⟨u,hu,v,hv,hlt,hf⟩ := hw s hs.card_eq false
    exact Bool.false_ne_true (hf.symm.trans ((he u v hlt).mp (hs.isClique hu hv hlt.ne)))
  · intro s hs
    obtain ⟨u,hu,v,hv,hlt,hf⟩ := hw s hs.card_eq true
    exact (hs.isClique hu hv hlt.ne).2 ((he u v hlt).mpr hf)


end

def vote (m : ℕ) (z : ℕ → Bool) : Bool :=
  decide (m < 2 * ((range m).filter fun i => z i).card)

noncomputable section

def signBit (b : Bool) : ℝ := if b then 1 else -1

lemma vote_eq (m : ℕ) (z : ℕ → Bool) :
    vote m z = decide (0 < ∑ i ∈ range m, signBit (z i)) := by
  have h : (∑ i ∈ range m, signBit (z i)) =
      2 * (((range m).filter fun i => z i).card : ℝ) - m := by
    simp_rw [show ∀ b, signBit b = (if b then (2 : ℝ) else 0) - 1 from
      fun b => by cases b <;> norm_num [signBit]]
    rw [sum_sub_distrib, ← sum_filter]
    simp [mul_comm]
  unfold vote
  rw [h]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, sub_pos]
  norm_cast

/-- 每个矩形只需有一列满足下面的矩条件。 -/
def Moments (m : ℕ) (A : Finset ℕ) (z : ℕ → ℕ → Bool) : Prop :=
  ∃ G ⊆ range m, ∃ B ε : ℝ, (m : ℝ) - G.card ≤ B ∧ 1 ≤ B ∧
    8 * B ^ 2 ≤ G.card ∧ 0 ≤ ε ∧ (G.card : ℝ) ^ 2 * ε ≤ 1 / 4 ∧
    (∀ i ∈ G, ∀ j ∈ G, i ≠ j →
      |∑ x ∈ A, signBit (z i x) * signBit (z j x)| ≤ ε * A.card) ∧
    (∀ i ∈ G, ∀ j ∈ G, ∀ k ∈ G,
      |∑ x ∈ A, signBit (z i x) * signBit (z j x) * signBit (z k x)| ≤ ε * A.card)

lemma hits_of_moments {m n k : ℕ} (hk : 0 < k) (z : ℕ → ℕ → ℕ → Bool)
    (h : ∀ A B : Finset ℕ, A.card = k → B.card = k →
      (∀ x ∈ A, x < n) → (∀ y ∈ B, y < n) →
      ∃ y ∈ B, Moments m A (fun i x => z i x y)) :
    hits (fun x y => vote m (fun i => z i x y)) n k := by
  intro A B hA hB ha hb b
  obtain ⟨y, hy, G, hG, w, ε, hw, hw₁, hw₂, hε, hε', hp, ht⟩ := h A B hA hB ha hb
  have ne : A.Nonempty := card_pos.mp (by omega)
  have hs : ∀ i ∈ range m, ∀ x ∈ A, signBit (z i x y) ^ 2 = 1 := by
    intro i _ x _
    cases z i x y <;> norm_num [signBit]
  obtain ⟨x,hx,he⟩ := majority (Z := fun i x => signBit (z i x y)) ne hG
    (by simpa only [card_range] using hw) hw₁ hw₂ hε hε' hs hp ht b
  exact ⟨x,hx,y,hy,(vote_eq m _).trans he⟩


/-- 判定某行是否能与至多两条别的行出现明显相关。
在三阶项中允许另外两行相同，以包含一阶项。 -/
def Bad (A : Finset ℕ) (z : ℕ → ℕ → ℝ) (ε : ℝ) (i j k : ℕ) (b : Bool) : Prop :=
  i ≠ j ∧ i ≠ k ∧
  ε * A.card < |∑ x ∈ A, z i x * z j x * (if b then z k x else 1)|

lemma moments_of_few_bad {m d : ℕ} {A : Finset ℕ} {ε : ℝ} {z : ℕ → ℕ → Bool}
    (hd : 1 ≤ d) (hm : 8 * d ^ 2 + d ≤ m)
    (hε : 0 ≤ ε) (hε' : (m : ℝ) ^ 2 * ε ≤ 1 / 4)
    (D : Finset ℕ) (hD : D.card ≤ d)
    (h : ∀ i ∈ range m, ∀ j ∈ range m, ∀ k ∈ range m, ∀ b,
       Bad A (fun r x => signBit (z r x)) ε i j k b → i ∈ D) :
    Moments m A z := by
  classical
  let G := range m \ D
  have hG : G ⊆ range m := sdiff_subset
  have h1 : m ≤ G.card + d := by
    have := card_le_card_sdiff_add_card (s := range m) (t := D)
    rw [card_range] at this
    unfold G
    omega
  have h2 : G.card ≤ m := by simpa using card_le_card hG
  have h3 : 8 * d ^ 2 ≤ G.card := by omega
  have h4 (i : ℕ) (hi : i ∈ G) (j : ℕ) (hj : j ∈ G) (k : ℕ) (hk : k ∈ G)
      (b : Bool) (hij : i ≠ j) (hik : i ≠ k) :
      |∑ x ∈ A, signBit (z i x) * signBit (z j x) * (if b then signBit (z k x) else 1)| ≤
        ε * A.card :=
    le_of_not_gt (fun hh => (mem_sdiff.mp hi).2
      (h i (hG hi) j (hG hj) k (hG hk) b ⟨hij,hik,hh⟩))
  have h5 (i : ℕ) (hi : i ∈ G) : |∑ x ∈ A, signBit (z i x)| ≤ ε * A.card := by
    obtain ⟨j, hj, hji⟩ := exists_mem_ne (show 1 < G.card by nlinarith) i
    have := h4 i hi j hj j hj true hji.symm hji.symm
    simp_rw [if_true, mul_assoc, ← sq, show ∀ b, signBit b ^ 2 = 1 from
      fun b => by cases b <;> norm_num [signBit], mul_one] at this
    exact this
  refine ⟨G,hG,d,ε,?_,?_,?_,hε,?_,?_,?_⟩
  · rw [sub_le_iff_le_add]
    exact_mod_cast (show m ≤ d + G.card by omega)
  · exact_mod_cast hd
  · exact_mod_cast h3
  · exact le_trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (by exact_mod_cast h2 : (G.card : ℝ) ≤ m) 2) hε) hε'
  · intro i hi j hj hij
    simpa using h4 i hi j hj j hj false hij hij
  · intro i hi j hj k hk
    by_cases hij : i = j
    · subst j
      simp_rw [← sq, show ∀ b, signBit b ^ 2 = 1 from
        fun b => by cases b <;> norm_num [signBit], one_mul]
      exact h5 k hk
    by_cases hik : i = k
    · subst k
      simp_rw [mul_right_comm (signBit (z i _)) (signBit (z j _)) (signBit (z i _)),
        ← sq, show ∀ b, signBit b ^ 2 = 1 from
          fun b => by cases b <;> norm_num [signBit], one_mul]
      exact h5 j hj
    simpa using h4 i hi j hj k hk true hij hik


/-- 采样表的每一行给出 a 个候选种子。至多 d 行会全部落在指定的小集合中。 -/
def Escapes (P m a d : ℕ) (S : ℕ → ℕ → ℕ) : Prop :=
  (∀ i < m, ∀ j < a, S i j < P) ∧
  ∀ T ⊆ range P, 2 * T.card ≤ P →
    ∃ D : Finset ℕ, D.card ≤ d ∧ ∀ i < m, i ∉ D → ∃ j < a, S i j ∉ T

def heavy (Y : Finset ℕ) (E : ℕ → ℕ → ℕ) (Q s : ℕ) : Finset ℕ :=
  (range Q).filter (fun w => 2 * Y.card < Q * (Y.filter fun y => E s y = w).card)

def marked (P Q : ℕ) (Y : Finset ℕ) (E : ℕ → ℕ → ℕ) (y : ℕ) : Finset ℕ :=
  (range P).filter fun s => E s y ∈ heavy Y E Q s

/-- 重纤维之外的每个值只出现有限次。 -/
lemma light_bound {Y : Finset ℕ} {E : ℕ → ℕ → ℕ} {Q P s : ℕ}
    (hr : ∀ y ∈ Y, E s y < Q) (hs : s < P)
    (V : Finset ℕ) (hV : V ⊆ Y)
    (hl : ∀ y ∈ V, s ∉ marked P Q Y E y) (w : ℕ) :
    Q * (V.filter fun y => E s y = w).card ≤ 2 * Y.card := by
  by_cases h : (V.filter fun y => E s y = w).Nonempty
  · obtain ⟨y,hy⟩ := h
    obtain ⟨hyV, rfl⟩ := mem_filter.mp hy
    have h' : Q * (Y.filter fun u => E s u = E s y).card ≤ 2 * Y.card := by
      by_contra! hc
      exact hl y hyV (mem_filter.mpr ⟨mem_range.mpr hs, mem_filter.mpr ⟨mem_range.mpr
        (hr y (hV hyV)), hc⟩⟩)
    exact (Nat.mul_le_mul_left _ (card_le_card (filter_subset_filter _ hV))).trans h'
  · simp [not_nonempty_iff_eq_empty.mp h]

/-- 只要每个坏事件在轻纤维上的质量足够小，就存在一列，所有未完全命中重纤维的行都可用。 -/
lemma pick_column {Y : Finset ℕ} {m a d P Q L : ℕ} {S E : ℕ → ℕ → ℕ}
    (sam : Escapes P m a d S) (hr : ∀ s < P, ∀ y ∈ Y, E s y < Q)
    (light : 2 * (Y.filter (fun y => 2 * (marked P Q Y E y).card ≤ P)).card ≥ Y.card)
    (size : 4 * m * m * m * a * L < Y.card)
    (F : ℕ → ℕ → ℕ → Bool → ℕ → Prop)
    (rare : ∀ i < m, ∀ j < m, ∀ k < m, ∀ b : Bool, ∀ t < a,
      ∀ V ⊆ Y, (∀ y ∈ V, F i j k b y) →
      (∀ w, Q * (V.filter fun y => E (S i t) y = w).card ≤ 2 * Y.card) → V.card ≤ L) :
    ∃ y ∈ Y, ∃ D : Finset ℕ, D.card ≤ d ∧
      ∀ i < m, ∀ j < m, ∀ k < m, ∀ b, F i j k b y → i ∈ D := by
  classical
  let R := range m ×ˢ range m ×ˢ range m ×ˢ (univ : Finset Bool) ×ˢ range a
  let V (r : ℕ × ℕ × ℕ × Bool × ℕ) := Y.filter fun y =>
    F r.1 r.2.1 r.2.2.1 r.2.2.2.1 y ∧ S r.1 r.2.2.2.2 ∉ marked P Q Y E y
  have vsmall : ∀ r ∈ R, (V r).card ≤ L := by
    rintro ⟨i,j,k,b,t⟩ h
    simp only [R, mem_product, mem_range, mem_univ, true_and] at h
    obtain ⟨hi,hj,hk,ht⟩ := h
    have hs := sam.1 i hi t ht
    apply rare i hi j hj k hk b t ht _ (filter_subset _ _)
    · exact fun y hy => (mem_filter.mp hy).2.1
    · exact light_bound (hr _ hs) hs _ (filter_subset _ _) (fun y hy => (mem_filter.mp hy).2.2)
  have hc : (R.biUnion V).card ≤ R.card * L := by
    refine card_biUnion_le.trans ?_
    simpa using (sum_le_sum vsmall)
  have hc' : 2 * (R.biUnion V).card < Y.card := by
    apply lt_of_le_of_lt (Nat.mul_le_mul_left 2 hc)
    simp only [R, card_product, card_range, card_univ, Fintype.card_bool]
    exact lt_of_eq_of_lt (by ring) size
  obtain ⟨y,hy,hout⟩ := exists_mem_notMem_of_card_lt_card
    (show (R.biUnion V).card < (Y.filter (fun y => 2 * (marked P Q Y E y).card ≤ P)).card by omega)
  obtain ⟨hy,hcY⟩ := mem_filter.mp hy
  obtain ⟨D,hD,houtD⟩ := sam.2 (marked P Q Y E y) (filter_subset _ _) hcY
  refine ⟨y,hy,D,hD,?_⟩
  intro i hi j hj k hk b hb
  by_contra hn
  obtain ⟨t,ht,hnt⟩ := houtD i hi hn
  exact hout (mem_biUnion.mpr ⟨(i,j,k,b,t), by simp [R,hi,hj,hk,ht],
    mem_filter.mpr ⟨hy,hb,hnt⟩⟩)


/-- 均匀分布与直方图的 L¹ 距离，乘以样本量。 -/
def err (Q : ℕ) (X : Finset ℕ) (f : ℕ → ℕ) : ℝ :=
  ∑ w ∈ range Q, |((X.filter fun x => f x = w).card : ℝ) - X.card / (Q : ℝ)|

structure Extracts (n P Q : ℕ) (E : ℕ → ℕ → ℕ) (δ K : ℝ) : Prop where
  seed : 0 < P
  out : 0 < Q
  maps : ∀ s < P, ∀ x < n, E s x < Q
  bound : ∀ X ⊆ range n, ∑ s ∈ range P, err Q X (E s) ≤ P * (δ * X.card + K)

lemma err_test {Q : ℕ} (X : Finset ℕ) (f : ℕ → ℕ)
    {T : Finset ℕ} (h : T ⊆ range Q) :
    ((X.filter fun x => f x ∈ T).card : ℝ) - T.card * (X.card / (Q : ℝ)) ≤ err Q X f := by
  rw [← sum_card_fiberwise_eq_card_filter, Nat.cast_sum, ← nsmul_eq_mul,
    ← sum_const, ← sum_sub_distrib]
  exact (sum_le_sum fun _ _ => le_abs_self _).trans
    (sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => abs_nonneg _))

lemma escapes_of_extractor {P m a d : ℕ} {E : ℕ → ℕ → ℕ} {δ K : ℝ}
    (he : Extracts m a P E δ K) (hδ : δ ≤ 1 / 4) (hK : 4 * K ≤ d) :
    Escapes P m a d (fun i j => E j i) := by
  classical
  refine ⟨fun i hi j hj => he.maps j hj i hi, ?_⟩
  intro T hT hsmall
  let D := (range m).filter fun i => ∀ j < a, E j i ∈ T
  have hp : (0 : ℝ) < P := by exact_mod_cast he.out
  have ha : (0 : ℝ) < a := by exact_mod_cast he.seed
  have hT' : 2 * (T.card : ℝ) ≤ P := by exact_mod_cast hsmall
  have lb : (a : ℝ) * (D.card / 2 : ℝ) ≤ ∑ j ∈ range a, err P D (E j) := by
    rw [← card_range a, ← nsmul_eq_mul, ← sum_const, card_range]
    apply sum_le_sum
    intro j hj
    have h := err_test D (E j) hT
    have eq : D.filter (fun i => E j i ∈ T) = D := filter_true_of_mem fun i hi =>
      (mem_filter.mp hi).2 j (mem_range.mp hj)
    rw [eq] at h
    refine le_trans ?_ h
    rw [← mul_div_assoc]
    have := (div_le_iff₀ hp).mpr (show (T.card : ℝ) * D.card ≤ (D.card / 2 : ℝ) * P by
      nlinarith only [mul_le_mul_of_nonneg_right hT' (Nat.cast_nonneg (α := ℝ) D.card)])
    linarith
  have b := le_of_mul_le_mul_left (lb.trans (he.bound D (filter_subset _ _))) ha
  refine ⟨D,?_,?_⟩
  · exact_mod_cast (show (D.card : ℝ) ≤ d by
      nlinarith only [b,hK,mul_le_mul_of_nonneg_right hδ (Nat.cast_nonneg (α := ℝ) D.card)])
  · intro i hi hn
    by_contra! ht
    exact hn (mem_filter.mpr ⟨mem_range.mpr hi, ht⟩)

lemma heavy_mass (Y : Finset ℕ) (E : ℕ → ℕ → ℕ) {Q : ℕ} (hq : 0 < Q) (s : ℕ) :
    ((Y.filter fun y => E s y ∈ heavy Y E Q s).card : ℝ) ≤ 2 * err Q Y (E s) := by
  have hT : heavy Y E Q s ⊆ range Q := filter_subset _ _
  have h := err_test Y (E s) hT
  have hle : (heavy Y E Q s).card * (Y.card / (Q : ℝ)) ≤
      ((Y.filter fun y => E s y ∈ heavy Y E Q s).card : ℝ) / 2 := by
    rw [← sum_card_fiberwise_eq_card_filter, Nat.cast_sum, ← nsmul_eq_mul,
      ← sum_const, sum_div]
    apply sum_le_sum
    intro w hw
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have hd := (mem_filter.mp hw).2.le
    rw [mul_comm, mul_comm _ (Q : ℝ)]
    exact_mod_cast hd
  linarith


lemma light_of_extractor {n P Q : ℕ} {E : ℕ → ℕ → ℕ} {δ K : ℝ}
    (he : Extracts n P Q E δ K) {Y : Finset ℕ} (hy : Y ⊆ range n)
    (hs : 8 * (δ * Y.card + K) ≤ Y.card) :
    2 * (Y.filter (fun y => 2 * (marked P Q Y E y).card ≤ P)).card ≥ Y.card := by
  let H := Y.filter fun y => P < 2 * (marked P Q Y E y).card
  have heq : ∑ y ∈ Y, (marked P Q Y E y).card =
      ∑ s ∈ range P, (Y.filter fun y => E s y ∈ heavy Y E Q s).card := by
    simp only [marked, card_filter]
    exact sum_comm
  have h1 : H.card * P ≤ 2 * ∑ y ∈ Y, (marked P Q Y E y).card := by
    calc
      _ = ∑ _y ∈ H, P := by simp
      _ ≤ ∑ y ∈ H, 2 * (marked P Q Y E y).card :=
        sum_le_sum fun y hy => (mem_filter.mp hy).2.le
      _ ≤ _ := by
        rw [← mul_sum]
        exact Nat.mul_le_mul_left 2 (sum_le_sum_of_subset (filter_subset _ _))
  rw [heq] at h1
  have h2 : (H.card : ℝ) * P ≤ 2 *
      ∑ s ∈ range P, ((Y.filter fun y => E s y ∈ heavy Y E Q s).card : ℝ) := by
    exact_mod_cast h1
  have h3 := sum_le_sum (s := range P) (fun s _ => heavy_mass Y E he.out s)
  rw [← mul_sum] at h3
  have hp : (0 : ℝ) < P := by exact_mod_cast he.seed
  have h4 : 2 * H.card ≤ Y.card := by
    suffices 2 * (H.card : ℝ) ≤ Y.card by exact_mod_cast this
    apply le_of_mul_le_mul_right _ hp
    nlinarith only [h2,h3,he.bound Y hy,mul_le_mul_of_nonneg_right hs hp.le]
  have h5 := card_filter_add_card_filter_not (s := Y)
    (fun y => 2 * (marked P Q Y E y).card ≤ P)
  simp only [not_le] at h5
  unfold H at h4
  omega


/- 单比特提取器。先取素数模，再用 Hadamard 码作内码。 -/
lemma sum_blocks (m n : ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ range (m * n), f i =
      ∑ i ∈ range m, ∑ j ∈ range n, f (i * n + j) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]

lemma sum_pairs (m : ℕ) (f : ℕ → ℝ) : ∑ v ∈ range (m * 2), f v =
    ∑ i ∈ range m, (f (2 * i) + f (2 * i + 1)) := by
  simp [sum_blocks, sum_range_succ, mul_comm]

end

def had : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | w + 1, u, x => (had w (u / 2) (x / 2)) ^^ decide (u % 2 = 1 ∧ x % 2 = 1)

noncomputable section

lemma sign_xor (x y : Bool) : signBit (x ^^ y) = -(signBit x * signBit y) := by
  cases x <;> cases y <;> norm_num [signBit]

lemma had_orthogonal (w x y : ℕ) (hx : x < 2 ^ w) (hy : y < 2 ^ w) :
    ∑ u ∈ range (2 ^ w), signBit (had w u x) * signBit (had w u y) =
      if x = y then (2 : ℝ) ^ w else 0 := by
  induction w generalizing x y with
  | zero =>
    simp only [pow_zero] at hx hy
    simp [show x = 0 by omega, show y = 0 by omega, had, signBit]
  | succ w ih =>
    rw [pow_succ] at hx hy
    rw [pow_succ, sum_pairs]
    have h := ih (x / 2) (y / 2) (by omega) (by omega)
    have hstep (i : ℕ) (a : ℕ) :
        signBit (had (w + 1) (2 * i + 1) a) =
          if a % 2 = 1 then -signBit (had w i (a / 2)) else signBit (had w i (a / 2)) := by
      rw [had, show (2 * i + 1) / 2 = i by omega, show (2 * i + 1) % 2 = 1 by omega]
      cases e : had w i (a / 2) <;> by_cases ha : a % 2 = 1 <;> simp [ha, signBit]
    have heven (i a : ℕ) : had (w + 1) (2 * i) a = had w i (a / 2) := by
      simp [had]
    simp_rw [hstep, heven]
    by_cases e : x % 2 = y % 2
    · simp_rw [e]
      have eq : x / 2 = y / 2 ↔ x = y := by omega
      simp only [eq] at h
      by_cases he : y % 2 = 1 <;>
        simp only [he, if_true, if_false, neg_mul_neg, sum_add_distrib, h, pow_succ] <;>
        split <;> ring
    · have ne : x ≠ y := by omega
      by_cases he : y % 2 = 1
      · simp [he, ne, show x % 2 ≠ 1 by omega]
      · simp [he, ne, show x % 2 = 1 by omega]

def code (l : ℕ) (p : ℕ → ℕ) (s x : ℕ) :=
  had l (s % 2 ^ l) (x % p (s / 2 ^ l))

lemma code_sum (l T : ℕ) (p : ℕ → ℕ) (h : ∀ i < T, 0 < p i ∧ p i ≤ 2 ^ l)
    (x y : ℕ) :
    ∑ s ∈ range (T * 2 ^ l), signBit (code l p s x) * signBit (code l p s y) =
      (((range T).filter fun i => x % p i = y % p i).card : ℝ) * 2 ^ l := by
  rw [sum_blocks, ← nsmul_eq_mul, ← sum_const, sum_filter]
  apply sum_congr rfl
  intro i hi
  obtain ⟨hp,hq⟩ := h i (mem_range.mp hi)
  refine Eq.trans ?_ (had_orthogonal l (x % p i) (y % p i)
    ((Nat.mod_lt _ hp).trans_le hq) ((Nat.mod_lt _ hp).trans_le hq))
  apply sum_congr rfl
  intro j hj
  have hj' := mem_range.mp hj
  have hv : (i * 2 ^ l + j) / 2 ^ l = i := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hj', zero_add]
  have hu : (i * 2 ^ l + j) % 2 ^ l = j := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj']
  simp only [code,hu,hv]


lemma collision_bound {p : ℕ → ℕ} (inj : Function.Injective p)
    (pr : ∀ i, Nat.Prime (p i)) (T d : ℕ) {x y : ℕ} (hx : x < 2 ^ d) (hy : y < 2 ^ d)
    (hne : x ≠ y) : ((range T).filter fun i => x % p i = y % p i).card ≤ d := by
  let D := x - y + (y - x)
  have hpos : 0 < D := by unfold D; omega
  have hlt : D < 2 ^ d := by unfold D; omega
  have h : ((range T).filter fun i => x % p i = y % p i).image p ⊆ D.primeFactors := by
    intro q hq
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hq
    have hi' : x % p i = y % p i := (mem_filter.mp hi).2
    have hxy := Nat.mod_add_div x (p i)
    rw [hi'] at hxy
    have hy' := Nat.mod_add_div y (p i)
    have hdvd : p i ∣ D := by
      have he : D = (y % p i + p i * (x / p i) - (y % p i + p i * (y / p i))) +
          (y % p i + p i * (y / p i) - (y % p i + p i * (x / p i))) := by
        unfold D
        omega
      rw [he, Nat.add_sub_add_left, Nat.add_sub_add_left, ← Nat.mul_sub, ← Nat.mul_sub]
      exact dvd_add (dvd_mul_right _ _) (dvd_mul_right _ _)
    exact Nat.mem_primeFactors.mpr ⟨pr i,hdvd,hpos.ne'⟩
  rw [← card_image_of_injective _ inj]
  apply (card_le_card h).trans
  have hp : 2 ^ D.primeFactors.card ≤ D := by
    calc
      _ = ∏ _i ∈ D.primeFactors, 2 := by simp
      _ ≤ ∏ i ∈ D.primeFactors, i :=
        prod_le_prod (fun _ _ => by decide) (fun i hi => (Nat.prime_of_mem_primeFactors hi).two_le)
      _ ≤ D := Nat.le_of_dvd hpos (Nat.prod_primeFactors_dvd _)
  by_contra! hc
  exact (hp.trans_lt hlt).not_ge (Nat.pow_le_pow_right (by decide) hc.le)

/-- 用相关性上界估计一个种子在所有输入上的偏差。 -/
lemma bias_bound {N : ℕ} {X : Finset ℕ} {f : ℕ → ℕ → ℝ} {δ K : ℝ}
    (hd : 0 ≤ δ) (hk : 1 ≤ δ * K) (hk' : 0 ≤ K)
    (h : ∀ x ∈ X, ∀ y ∈ X, (∑ s ∈ range N, f s x * f s y) ≤
      (if x = y then (N : ℝ) else 0) + N * δ ^ 2) :
    ∑ s ∈ range N, |∑ x ∈ X, f s x| ≤ N * (δ * X.card + K) := by
  have h1 : ∑ s ∈ range N, (∑ x ∈ X, f s x) ^ 2 ≤
      X.card * ((N : ℝ) + X.card * (N * δ ^ 2)) := by
    simp only [sq, sum_mul, mul_sum]
    rw [sum_comm]
    calc
      _ ≤ ∑ x ∈ X, ∑ y ∈ X, ((if x = y then (N : ℝ) else 0) + N * δ ^ 2) := by
        apply sum_le_sum
        intro x hx
        rw [sum_comm]
        exact sum_le_sum (fun y hy => (h y hy x hx).trans (by simp only [@eq_comm ℕ y x, le_refl]))
      _ = _ := by
        rw [← nsmul_eq_mul X.card, ← sum_const]
        apply sum_congr rfl
        intro x hx
        simp [sum_add_distrib, hx, sq]
  have h2 := sum_mul_sq_le_sq_mul_sq (range N) (fun _ => (1 : ℝ)) (fun s => |∑ x ∈ X, f s x|)
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, card_range, sq_abs] at h2
  apply le_of_sq_le_sq _ (by positivity)
  refine h2.trans ((mul_le_mul_of_nonneg_left h1 (by positivity)).trans ?_)
  nlinarith only [mul_le_mul_of_nonneg_right hk (show 0 ≤ (N : ℝ)^2 * X.card by positivity),
    show 0 ≤ (N : ℝ)^2 * X.card by positivity, show 0 ≤ (N : ℝ)^2 * K^2 by positivity]

lemma code_bias {l T d : ℕ} {p : ℕ → ℕ} (inj : Function.Injective p)
    (pr : ∀ i, Nat.Prime (p i)) (small : ∀ i < T, p i ≤ 2 ^ l)
    (X : Finset ℕ) (hX : X ⊆ range (2 ^ d)) {δ K : ℝ}
    (hd : 0 ≤ δ) (hk : 1 ≤ δ * K) (hk' : 0 ≤ K) (ht : d ≤ T * δ ^ 2) :
    ∑ s ∈ range (T * 2 ^ l), |∑ x ∈ X, signBit (code l p s x)| ≤
      ((T * 2 ^ l : ℕ) : ℝ) * (δ * X.card + K) := by
  apply bias_bound hd hk hk'
  intro x hx y hy
  rw [code_sum l T p (fun i hi => ⟨(pr i).pos,small i hi⟩)]
  split
  · next h =>
      subst y
      simp only [filter_true, card_range, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      exact le_add_of_nonneg_right (by positivity)
  · next h =>
      have hc := collision_bound inj pr T d (mem_range.mp (hX hx)) (mem_range.mp (hX hy)) h
      rw [zero_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_right_comm (T : ℝ)]
      exact mul_le_mul_of_nonneg_right (le_trans (by exact_mod_cast hc) ht) (by positivity)


lemma err_next {Q : ℕ} (X : Finset ℕ) (f : ℕ → ℕ) (b : ℕ → Bool) :
    err (Q * 2) X (fun x => 2 * f x + (b x).toNat) ≤
      err Q X f + ∑ i ∈ range Q, |∑ x ∈ X.filter (fun x => f x = i), signBit (b x)| := by
  unfold err
  rw [sum_pairs, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  let S := X.filter fun x => f x = i
  let T := S.filter fun x => b x = true
  let F := S.filter fun x => ¬ b x = true
  have h0 : (X.filter fun x => 2 * f x + (b x).toNat = 2 * i) = F := by
    ext x
    simp only [F,S,mem_filter]
    cases b x <;> simp <;> omega
  have h1 : (X.filter fun x => 2 * f x + (b x).toNat = 2 * i + 1) = T := by
    ext x
    simp only [T,S,mem_filter]
    cases b x <;> simp <;> omega
  have hc : (S.card : ℝ) = T.card + (F.card : ℝ) := by
    exact_mod_cast (card_filter_add_card_filter_not (s := S) fun x => b x = true).symm
  have hz : (∑ x ∈ S, signBit (b x)) = (T.card : ℝ) - F.card := by
    rw [← sum_filter_add_sum_filter_not S (fun x => b x = true)]
    have ht : ∀ x ∈ T, signBit (b x) = 1 := fun x hx => if_pos (mem_filter.mp hx).2
    have hf : ∀ x ∈ F, signBit (b x) = -1 := fun x hx => if_neg (mem_filter.mp hx).2
    rw [sum_congr (rfl : T = T) ht, sum_congr (rfl : F = F) hf]
    simp [sub_eq_add_neg]
  rw [h0,h1,hz,hc, Nat.cast_mul, Nat.cast_ofNat, div_mul_eq_div_div]
  generalize (X.card : ℝ) / Q = u
  rw [abs_eq_max_neg, abs_eq_max_neg, abs_eq_max_neg, abs_eq_max_neg]
  simp only [max_def]
  split_ifs <;> linarith

lemma err_zero (X : Finset ℕ) : err 1 X (fun _ => 0) = 0 := by
  simp [err]

/-- 若先前输出可由一段短描述确定，固定这段描述即可求和。 -/
lemma split_bias {A : Type} [Fintype A] [DecidableEq A] (X : Finset ℕ) (a : ℕ → A)
    (g : A → ℕ) (f : ℕ → ℝ) (Q : ℕ) :
    (∑ i ∈ range Q, |∑ x ∈ X.filter (fun x => g (a x) = i), f x|) ≤
      ∑ u : A, |∑ x ∈ X.filter (fun x => a x = u), f x| := by
  let h (u : A) := ∑ x ∈ X.filter (fun x => a x = u), f x
  have eq (i : ℕ) : (∑ x ∈ X.filter (fun x => g (a x) = i), f x) =
      ∑ u ∈ univ.filter (fun u => g u = i), h u := by
    unfold h
    rw [sum_fiberwise_eq_sum_filter]
    simp
  simp_rw [eq]
  refine (sum_le_sum fun i _ => abs_sum_le_sum_abs _ _).trans ?_
  rw [sum_fiberwise_eq_sum_filter]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => abs_nonneg _)


lemma avg_shadow {w q : ℕ} (u : Fin w → Fin q) :
    ∑ v : Fin w → Fin q, (2 : ℕ) ^ (univ.filter fun i => v i = u i).card =
      (q + 1) ^ w := by
  classical
  let F (i : Fin w) (j : Fin q) := if j = u i then 2 else (1 : ℕ)
  have H (i : Fin w) : (∑ j, F i j) = q + 1 := by
    have he : ∀ j, F i j = 1 + if j = u i then 1 else 0 := by
      intro j
      unfold F
      split <;> rfl
    simp [he, sum_add_distrib]
  calc
    _ = ∑ v : Fin w → Fin q, ∏ i, F i (v i) := by
      apply sum_congr rfl
      intro v _
      simp [F, ← prod_filter]
    _ = ∏ i : Fin w, ∑ j, F i j := by rw [Fintype.prod_sum]
    _ = _ := by simp [H]

def loadAt {w q : ℕ} (U : ℕ → Fin w → Fin q) (n : ℕ) (v : Fin w → Fin q) :=
  ∑ i ∈ range n, (2 : ℕ) ^ (univ.filter fun j => v j = U i j).card

lemma design_exists {w q L m : ℕ} (hq : 0 < q) (hl : m * (q + 1) ^ w ≤ q ^ w * L) :
    ∃ U : ℕ → Fin w → Fin q, ∀ i < m, loadAt U i (U i) ≤ L := by
  classical
  induction m with
  | zero => exact ⟨fun _ _ => ⟨0,hq⟩, by simp⟩
  | succ m ih =>
    obtain ⟨U,hU⟩ := ih ((Nat.mul_le_mul_right _ (Nat.le_succ m)).trans hl)
    have hsum : ∑ v : Fin w → Fin q, loadAt U m v = m * (q + 1) ^ w := by
      unfold loadAt
      rw [sum_comm]
      simp [avg_shadow]
    have h : ∃ v, loadAt U m v ≤ L := by
      by_contra! hc
      letI : NeZero q := ⟨hq.ne'⟩
      have lt := sum_lt_sum_of_nonempty (univ_nonempty : (univ : Finset (Fin w → Fin q)).Nonempty)
        (fun v _ => hc v)
      rw [hsum] at lt
      simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, smul_eq_mul] at lt
      exact lt.not_ge ((Nat.mul_le_mul_right _ (Nat.le_succ m)).trans hl)
    obtain ⟨v,hv⟩ := h
    let V := Function.update U m v
    have e (i : ℕ) (hi : i ≤ m) (z : Fin w → Fin q) : loadAt V i z = loadAt U i z := by
      apply sum_congr rfl
      intro j hj
      have hj' := mem_range.mp hj
      rw [show V j = U j from Function.update_of_ne (by omega) _ _]
    refine ⟨V,?_⟩
    intro i hi
    rw [e _ (by omega)]
    by_cases h : i = m
    · subst i
      simpa [V] using hv
    · rw [show V i = U i from Function.update_of_ne h _ _]
      exact hU i (by omega)

abbrev Tape (w q : ℕ) := Fin w → Fin q → Bool

def readBits {w q : ℕ} (u : Fin w → Fin q) (s : Tape w q) : Fin w → Bool :=
  fun j => s j (u j)

def overwrite {w q : ℕ} (u : Fin w → Fin q) (s : Tape w q) (v : Fin w → Bool) :
    Tape w q := fun j => Function.update (s j) (u j) (v j)

@[simp] lemma read_overwrite {w q : ℕ} (u : Fin w → Fin q) (s : Tape w q) (v : Fin w → Bool) :
    readBits u (overwrite u s v) = v := by
  ext
  simp [readBits,overwrite]

lemma average_overwrite {w q : ℕ} (u : Fin w → Fin q) (f : Tape w q → ℝ) :
    (2 : ℝ) ^ w * ∑ s, f s = ∑ s, ∑ v, f (overwrite u s v) := by
  classical
  let e (z : Tape w q × (Fin w → Bool)) := (overwrite u z.1 z.2, readBits u z.1)
  have inv : Function.Involutive e := by
    rintro ⟨s,v⟩
    simp only [e, read_overwrite, Prod.mk.injEq, and_true]
    funext i j
    by_cases h : j = u i <;> simp [overwrite,readBits,h]
  have h := Equiv.sum_comp (Function.Involutive.toPerm e inv)
    (fun z : Tape w q × (Fin w → Bool) => f z.1)
  simp only [Fintype.sum_prod_type] at h
  change _ = ∑ s, ∑ v : Fin w → Bool, f s at h
  rw [show (∑ s, ∑ v, f (overwrite u s v)) = ∑ s, ∑ _v : Fin w → Bool, f s from h]
  simp [← mul_sum]


variable {w q : ℕ}

def tre (U : ℕ → Fin w → Fin q) (C : ℕ → ℕ → Bool) (s : Tape w q) (x : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => 2 * tre U C s x i + (C (Nat.ofBits (readBits (U i) s)) x).toNat

lemma tre_lt (U : ℕ → Fin w → Fin q) (C : ℕ → ℕ → Bool) (s : Tape w q)
    (x i : ℕ) : tre U C s x i < 2 ^ i := by
  induction i with
  | zero => simp [tre]
  | succ i ih =>
    rw [tre, pow_succ]
    cases C (Nat.ofBits (readBits (U i) s)) x <;> simp <;> omega

def overlap (U : ℕ → Fin w → Fin q) (i j : ℕ) :=
  univ.filter (fun k => U i k = U j k)

abbrev Hist (U : ℕ → Fin w → Fin q) (i : ℕ) :=
  ∀ j : Fin i, (↥(overlap U i j.val) → Bool) → Bool

lemma hist_card (U : ℕ → Fin w → Fin q) (i : ℕ) :
    Fintype.card (Hist U i) = 2 ^ loadAt U i (U i) := by
  unfold Hist loadAt
  rw [Fintype.card_pi, ← Fin.sum_univ_eq_sum_range, ← Finset.prod_pow_eq_pow_sum]
  apply prod_congr rfl
  intro j _
  simp [overlap,Fintype.card_subtype]

def hist (U : ℕ → Fin w → Fin q) (C : ℕ → ℕ → Bool) (i : ℕ) (s : Tape w q)
    (x : ℕ) : Hist U i :=
  fun j a => C (Nat.ofBits (fun k => if h : k ∈ overlap U i j.val then
    a ⟨k,h⟩ else s k (U j.val k))) x

lemma hist_eq (U : ℕ → Fin w → Fin q) (C : ℕ → ℕ → Bool) (i : ℕ) (s : Tape w q)
    (v : Fin w → Bool) {x y : ℕ} (h : hist U C i s x = hist U C i s y) :
    tre U C (overwrite (U i) s v) x i = tre U C (overwrite (U i) s v) y i := by
  suffices hh : ∀ t ≤ i, tre U C (overwrite (U i) s v) x t =
      tre U C (overwrite (U i) s v) y t from hh i le_rfl
  intro t
  induction t with
  | zero => simp [tre]
  | succ j ih =>
    intro hj
    have e := congrFun (congrFun h ⟨j,hj⟩) (fun k => v k)
    have ev : readBits (U j) (overwrite (U i) s v) =
        (fun k => if h : k ∈ overlap U i j then v k else s k (U j k)) := by
      funext k
      by_cases he : U i k = U j k
      · simp [readBits,overwrite,overlap,he]
      · simp [readBits,overwrite,overlap,he,Ne.symm he]
    rw [tre, tre, ih (by omega), ev]
    exact congrArg (fun z : Bool => 2 * tre U C (overwrite (U i) s v) y j + z.toNat) e

lemma sum_bits (w : ℕ) (f : ℕ → ℝ) :
    ∑ v : Fin w → Bool, f (Nat.ofBits v) = ∑ i ∈ range (2 ^ w), f i := by
  let e : (Fin w → Bool) ≃ Fin (2 ^ w) :=
    { toFun := fun v => ⟨Nat.ofBits v, Nat.ofBits_lt_two_pow _⟩
      invFun := fun i j => i.val.testBit j.val
      left_inv := fun v => by
        funext j
        exact Nat.testBit_ofBits_lt v j.val j.isLt
      right_inv := fun i => by
        apply Fin.ext
        exact (Nat.ofBits_testBit _ _).trans (Nat.mod_eq_of_lt i.isLt) }
  rw [← Fin.sum_univ_eq_sum_range]
  exact Equiv.sum_comp e (fun i => f i.val)


lemma tre_cost {U : ℕ → Fin w → Fin q} {C : ℕ → ℕ → Bool} {i L n : ℕ}
    {δ K : ℝ} (hk : 0 ≤ K)
    (hc : ∀ X ⊆ range n, ∑ s ∈ range (2 ^ w), |∑ x ∈ X, signBit (C s x)| ≤
      (2 : ℝ) ^ w * (δ * X.card + K))
    (hU : loadAt U i (U i) ≤ L) (X : Finset ℕ) (hx : X ⊆ range n) (s : Tape w q) :
    ∑ v : Fin w → Bool, ∑ j ∈ range (2 ^ i),
        |∑ x ∈ X.filter (fun x => tre U C (overwrite (U i) s v) x i = j),
          signBit (C (Nat.ofBits v) x)| ≤
      (2 : ℝ) ^ w * (δ * X.card + 2 ^ L * K) := by
  classical
  let a := hist U C i s
  calc
    _ ≤ ∑ v : Fin w → Bool, ∑ u : Hist U i,
        |∑ x ∈ X.filter (fun x => a x = u), signBit (C (Nat.ofBits v) x)| := by
      apply sum_le_sum
      intro v _
      let t (x : ℕ) := tre U C (overwrite (U i) s v) x i
      let g := Function.extend a t (fun _ => 0)
      have e (x : ℕ) : g (a x) = t x := by
        unfold g Function.extend
        split
        · next h => exact hist_eq U C i s v (Classical.choose_spec h)
        · next h => exact (h ⟨x,rfl⟩).elim
      simpa only [e,t] using split_bias X a g (fun x => signBit (C (Nat.ofBits v) x)) (2 ^ i)
    _ ≤ ∑ u : Hist U i, (2 : ℝ) ^ w * (δ * (X.filter (fun x => a x = u)).card + K) := by
      rw [sum_comm]
      apply sum_le_sum
      intro u _
      rw [sum_bits w (fun t => |∑ x ∈ X.filter (fun x => a x = u), signBit (C t x)|)]
      exact hc _ ((filter_subset _ _).trans hx)
    _ ≤ _ := by
      have eq : ∑ u : Hist U i, (X.filter (fun x => a x = u)).card = X.card := by
        rw [sum_card_fiberwise_eq_card_filter]
        simp
      rw [← mul_sum, sum_add_distrib, ← mul_sum, ← Nat.cast_sum, eq, sum_const, nsmul_eq_mul,
        card_univ, hist_card, Nat.cast_pow, Nat.cast_ofNat]
      gcongr
      norm_num

lemma tre_err {U : ℕ → Fin w → Fin q} {C : ℕ → ℕ → Bool} {L n m : ℕ}
    {δ K : ℝ} (hk : 0 ≤ K)
    (hc : ∀ X ⊆ range n, ∑ s ∈ range (2 ^ w), |∑ x ∈ X, signBit (C s x)| ≤
      (2 : ℝ) ^ w * (δ * X.card + K))
    (hU : ∀ i < m, loadAt U i (U i) ≤ L) (X : Finset ℕ) (hx : X ⊆ range n) :
    ∑ s : Tape w q, err (2 ^ m) X (fun x => tre U C s x m) ≤
      Fintype.card (Tape w q) * (m * (δ * X.card + (2 : ℝ) ^ L * K)) := by
  induction m with
  | zero => simp [tre, err_zero]
  | succ i ih =>
    let b (s : Tape w q) (x : ℕ) := C (Nat.ofBits (readBits (U i) s)) x
    let t (s : Tape w q) (x : ℕ) := tre U C s x i
    let cost (s : Tape w q) := ∑ j ∈ range (2 ^ i),
      |∑ x ∈ X.filter (fun x => t s x = j), signBit (b s x)|
    have cc : (∑ s, cost s) ≤
        Fintype.card (Tape w q) * (δ * X.card + (2 : ℝ)^L * K) := by
      apply le_of_mul_le_mul_left _ (show (0 : ℝ) < 2 ^ w by positivity)
      rw [average_overwrite (U i) cost, mul_left_comm, ← card_univ, ← nsmul_eq_mul, ← sum_const]
      apply sum_le_sum
      intro s _
      simp only [cost, b, t, read_overwrite]
      exact tre_cost hk hc (hU i (by omega)) X hx s
    have h := sum_le_sum (s := (univ : Finset (Tape w q))) (fun s _ => err_next
      (Q := 2 ^ i) X (t s) (b s))
    rw [sum_add_distrib] at h
    simp only [pow_succ,tre]
    refine h.trans ?_
    have ih' := ih (fun j hj => hU _ (by omega))
    rw [Nat.cast_succ, add_mul, one_mul, mul_add (Fintype.card (Tape w q) : ℝ)]
    exact add_le_add ih' cc


/- 交替提取过程中，按另一方已经发送的信息分组。 -/
lemma err_apply {Q : ℕ} (X : Finset ℕ) (f : ℕ → ℕ) (hf : ∀ x ∈ X, f x < Q)
    (g : ℕ → ℝ) {M A : ℝ} (hg : ∀ u < Q, |g u| ≤ M) (hq : 0 < Q)
    (ha : (∑ u ∈ range Q, g u) ≤ Q * A) :
    (∑ x ∈ X, g (f x)) ≤ M * err Q X f + X.card * A := by
  have eq : ∑ x ∈ X, g (f x) = ∑ u ∈ range Q, ((X.filter fun x => f x = u).card : ℝ) * g u := by
    rw [← sum_fiberwise_of_maps_to (s := X) (t := range Q) (g := f)
      (fun x hx => mem_range.mpr (hf x hx))]
    apply sum_congr rfl
    intro u _
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_congr rfl fun x hx => congrArg g (mem_filter.mp hx).2
  rw [eq]
  have hp : (0 : ℝ) < Q := by exact_mod_cast hq
  let R := (X.card : ℝ) / Q
  have hmean : R * (∑ u ∈ range Q, g u) ≤ X.card * A := by
    apply (mul_le_mul_of_nonneg_left ha (show 0 ≤ R by unfold R; positivity)).trans
    unfold R
    rw [← mul_assoc,div_mul_cancel₀ _ hp.ne']
  apply le_trans _ (add_le_add le_rfl hmean)
  unfold err
  rw [mul_sum,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro u hu
  let v : ℝ := (X.filter fun x => f x = u).card
  change v * g u ≤ M * |v - R| + R * g u
  have h1 : g u * (v - R) ≤ M * |v - R| := by
    apply le_trans (le_abs_self _)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hg u (mem_range.mp hu)) (abs_nonneg _)
  linarith

variable {τ : Type} [Fintype τ] [DecidableEq τ]

def cost (Q : ℕ) (X : Finset ℕ) (f : ℕ → ℕ) (a : ℕ → τ) :=
  ∑ r : τ, err Q (X.filter fun x => a x = r) f

lemma cost_nonneg (Q : ℕ) (X : Finset ℕ) (f : ℕ → ℕ) (a : ℕ → τ) :
    0 ≤ cost Q X f a :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _

lemma cost_bound {P Q n : ℕ} {δ K : ℝ} {E : ℕ → ℕ → ℕ}
    (h : Extracts n P Q E δ K) (X : Finset ℕ) (hx : X ⊆ range n) (a : ℕ → τ) :
    ∑ s ∈ range P, cost Q X (E s) a ≤ P * (δ * X.card + Fintype.card τ * K) := by
  unfold cost
  rw [sum_comm]
  refine (sum_le_sum (s := univ) (fun r _ =>
    h.bound (X.filter fun x => a x = r) ((filter_subset _ _).trans hx))).trans ?_
  have eq : ∑ r : τ, (X.filter (fun x => a x = r)).card = X.card := by
    rw [sum_card_fiberwise_eq_card_filter]
    simp
  rw [← mul_sum, sum_add_distrib, ← mul_sum, ← Nat.cast_sum, eq, sum_const, nsmul_eq_mul,card_univ]

lemma cost_apply {Q : ℕ} (X : Finset ℕ) (f : ℕ → ℕ) (hf : ∀ x ∈ X, f x < Q)
    (a : ℕ → τ) (g : ℕ → τ → ℝ) {M A : ℝ} (hg : ∀ u < Q, ∀ r, |g u r| ≤ M) (hq : 0 < Q)
    (ha : ∀ r, (∑ u ∈ range Q, g u r) ≤ Q * A) :
    (∑ x ∈ X, g (f x) (a x)) ≤ M * cost Q X f a + X.card * A := by
  have eq : (X.card : ℝ) = ∑ r : τ, ((X.filter fun x => a x = r).card : ℝ) := by
    rw [← Nat.cast_sum, sum_card_fiberwise_eq_card_filter]
    simp
  rw [← sum_fiberwise_of_maps_to (s := X) (t := univ) (g := a) (fun _ _ => mem_univ _), eq]
  unfold cost
  rw [mul_sum,sum_mul, ← sum_add_distrib]
  apply sum_le_sum
  intro r _
  refine le_trans (le_of_eq ?_) (err_apply _ f (fun x hx => hf x (mem_filter.mp hx).1)
    (fun u => g u r) (fun u hu => hg u hu r) hq (ha r))
  exact sum_congr rfl fun x hx => congrArg (g (f x)) (mem_filter.mp hx).2


/-- 游戏从 X 方接收种子、读出一位。W 控制每个种子造成的偏差；
v 指定对其余种子可见的信息。 -/
def Game {ρ : Type} (n P : ℕ) (v : τ → ρ) (F : ℕ → ℕ → ℕ → τ → ℝ)
    (δ K a b : ℝ) : Prop :=
  ∀ X ⊆ range n, ∃ W : ℕ → ρ → ℝ,
    (∀ s < P, ∀ r, 0 ≤ W s r ∧ |W s r| ≤ X.card) ∧
    (∀ r, (∑ s ∈ range P, W s r) ≤ P * (δ * X.card + K)) ∧
    ∀ Y ⊆ range n, ∀ (p : ℕ → ℕ) (t : ℕ → τ), (∀ y ∈ Y, p y < P) →
      (∑ y ∈ Y, ∑ x ∈ X, F x y (p y) (t y)) ≤
        a * X.card * Y.card + b * (X.card + Y.card : ℝ) + ∑ y ∈ Y, W (p y) (v (t y))

lemma game_last {n P Q : ℕ} {δ K : ℝ} {E : ℕ → ℕ → ℕ}
    (he : Extracts n P Q E δ K) (D : τ → ℕ → τ) (g : ℕ → τ → ℝ)
    (hg : ∀ u < Q, ∀ r, |g u r| ≤ 1) (hg' : ∀ r, ∑ u ∈ range Q, g u r = 0) :
    Game n P id (fun x _ s t => g (E s x) (D t x)) δ (Fintype.card τ * K) 0 0 := by
  intro X hx
  refine ⟨fun s t => max 0 (∑ x ∈ X, g (E s x) (D t x)), ?_, ?_, ?_⟩
  · intro s hs t
    refine ⟨le_max_left _ _, ?_⟩
    rw [abs_of_nonneg (le_max_left _ _)]
    refine max_le (Nat.cast_nonneg _) ((le_abs_self _).trans ((abs_sum_le_sum_abs _ _).trans ?_))
    simpa using (sum_le_sum (s := X) fun x h => hg _ (he.maps _ hs _ (mem_range.mp (hx h))) (D t x))
  · intro t
    apply le_trans _ (cost_bound he X hx (D t))
    apply sum_le_sum
    intro s hs
    have h := cost_apply X (E s) (fun x h => he.maps s (mem_range.mp hs) x
      (mem_range.mp (hx h))) (D t) g hg he.out (A := 0) (by simp [hg'])
    exact max_le (cost_nonneg _ _ _ _) (by simpa using h)
  · intro Y _ p t _
    simp only [id_eq,zero_mul,add_zero, zero_add]
    exact sum_le_sum fun _ _ => le_max_right _ _

lemma sum_fiber_bound {σ : Type} [DecidableEq σ]
    (Y : Finset ℕ) (r : ℕ → σ) (R : Finset σ) (h : ∀ y ∈ Y, r y ∈ R)
    (f : ℕ → ℝ) (g : σ → ℝ) (a b : ℝ)
    (hb : ∀ u ∈ R, let Z := Y.filter fun y => r y = u; (∑ y ∈ Z, f y) ≤ a * Z.card + b + Z.card * g u) :
    (∑ y ∈ Y, f y) ≤ a * Y.card + R.card * b + ∑ y ∈ Y, g (r y) := by
  have hcard : ∑ u ∈ R, (((Y.filter fun y => r y = u).card : ℕ) : ℝ) = Y.card := by
    rw [← Nat.cast_sum, sum_card_fiberwise_eq_card_filter, filter_true_of_mem h]
  have hg : (∑ u ∈ R, ((Y.filter fun y => r y = u).card : ℝ) * g u) = ∑ y ∈ Y, g (r y) := by
    simp_rw [← nsmul_eq_mul, ← sum_const]
    exact sum_fiberwise_of_maps_to' h g
  have b' := sum_le_sum hb
  rw [sum_fiberwise_of_maps_to h, sum_add_distrib, sum_add_distrib, ← mul_sum, hcard,
    sum_const, nsmul_eq_mul, hg] at b'
  exact b'

lemma game_step {ρ σ : Type} [Fintype σ] [DecidableEq σ]
    {n P Q : ℕ} {E : ℕ → ℕ → ℕ} {v : τ → ρ} {u : τ → σ} {δ K η L a b : ℝ}
    {F : ℕ → ℕ → ℕ → τ → ℝ} (hf : Game n Q u F η L a b)
    (he : Extracts n P Q E δ K) (D : τ → ℕ → τ) (d : ρ → ℕ → σ)
    (hd : ∀ t x, u (D t x) = d (v t) x)
    (hF : ∀ x < n, ∀ y < n, ∀ s < Q, ∀ t, F x y s t ≤ 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hη : 0 ≤ η) (hL : 0 ≤ L) :
    Game n P v (fun x y s t => F y x (E s x) (D t x)) δ (Fintype.card σ * K)
      (a + η) ((P * Fintype.card τ : ℝ) * (b + L) + b) := by
  classical
  intro X hx
  let W (s : ℕ) (r : ρ) := min (X.card : ℝ) (cost Q X (E s) (d r))
  refine ⟨W,?_,?_,?_⟩
  · intro s hs r
    refine ⟨le_min (Nat.cast_nonneg _) (cost_nonneg _ _ _ _),?_⟩
    rw [abs_of_nonneg (le_min (Nat.cast_nonneg _) (cost_nonneg _ _ _ _))]
    exact min_le_left _ _
  · intro r
    exact (sum_le_sum fun s _ => min_le_right _ _).trans (cost_bound he X hx (d r))
  intro Y hy p t hp
  let R := range P ×ˢ (univ : Finset τ)
  let r := fun y => (p y,t y)
  have hr (y : ℕ) (h : y ∈ Y) : r y ∈ R :=
    mem_product.mpr ⟨mem_range.mpr (hp y h), mem_univ _⟩
  have hbound := sum_fiber_bound Y r R hr
    (fun y => ∑ x ∈ X, F y x (E (p y) x) (D (t y) x))
    (fun e => W e.1 (v e.2)) ((a+η) * X.card + b) ((b+L) * X.card)
  refine le_trans (hbound ?_) ?_
  · rintro ⟨s,z⟩ hz
    have hs : s < P := mem_range.mp (mem_product.mp hz).1
    let Z := Y.filter fun y => r y = (s,z)
    have hZ : Z ⊆ range n := (filter_subset _ _).trans hy
    have hE : ∀ x ∈ X, E s x < Q := fun x h => he.maps _ hs _ (mem_range.mp (hx h))
    change (∑ y ∈ Z, ∑ x ∈ X, F y x (E (p y) x) (D (t y) x)) ≤
      ((a+η) * X.card + b) * Z.card + (b+L) * X.card + Z.card * W s (v z)
    have eq : (∑ y ∈ Z, ∑ x ∈ X, F y x (E (p y) x) (D (t y) x)) =
        ∑ x ∈ X, ∑ y ∈ Z, F y x (E s x) (D z x) := by
      rw [sum_comm]
      apply sum_congr rfl
      intro x _
      apply sum_congr rfl
      intro y h
      have e : (p y,t y) = (s,z) := (mem_filter.mp h).2
      rw [(Prod.mk.inj e).1, (Prod.mk.inj e).2]
    rw [eq]
    by_cases hsmall : cost Q X (E s) (d (v z)) ≤ (X.card : ℝ)
    · obtain ⟨V,hV,hμ,hrec⟩ := hf Z hZ
      have h₁ := hrec X hx (E s) (D z) hE
      simp_rw [hd] at h₁
      have h₂ := cost_apply X (E s) hE (d (v z)) V (fun s hs r => (hV s hs r).2) he.out hμ
      unfold W
      rw [min_eq_right hsmall]
      linarith only [h₁,h₂]
    · unfold W
      rw [min_eq_left (le_of_not_ge hsmall)]
      calc
        _ ≤ ∑ _x ∈ X, ∑ _y ∈ Z, (1 : ℝ) := sum_le_sum fun x h => sum_le_sum fun y k =>
          hF _ (mem_range.mp (hZ k)) _ (mem_range.mp (hx h)) _ (hE x h) _
        _ ≤ _ := by
          simp only [sum_const,nsmul_eq_mul,mul_one]
          rw [mul_comm (X.card : ℝ) (Z.card : ℝ)]
          exact le_add_of_nonneg_left (by positivity)
  · simp only [R, card_product, card_range, card_univ, Nat.cast_mul, r]
    nlinarith only [show 0 ≤ (P : ℝ) * Fintype.card τ * (b + L) * Y.card by positivity,
      show 0 ≤ b * X.card by positivity]


lemma game_hide {ρ : Type} [Fintype ρ] {n P : ℕ} {v : τ → ρ}
    {F : ℕ → ℕ → ℕ → τ → ℝ} {δ K a b : ℝ} (h : Game n P v F δ K a b) :
    Game n P (fun _ => ()) F (Fintype.card ρ * δ) (Fintype.card ρ * K) a b := by
  classical
  intro X hx
  obtain ⟨W,h₁,h₂,h₃⟩ := h X hx
  refine ⟨fun s _ => min (X.card : ℝ) (∑ r, W s r), ?_, ?_, ?_⟩
  · intro s hs r
    have h' := le_min (Nat.cast_nonneg (α := ℝ) X.card)
      (sum_nonneg (s := univ) (fun i _ => (h₁ s hs i).1))
    exact ⟨h',by rw [abs_of_nonneg h']; exact min_le_left _ _⟩
  · intro _
    refine (sum_le_sum fun s _ => min_le_right _ _).trans ?_
    rw [sum_comm]
    refine (sum_le_sum (s := univ) (fun i _ => h₂ i)).trans ?_
    rw [sum_const, nsmul_eq_mul, card_univ]
    exact le_of_eq (by ring)
  · intro Y hy p t hp
    apply (h₃ Y hy p t hp).trans
    apply add_le_add_right
    apply sum_le_sum
    intro y hy'
    exact le_min (le_trans (le_abs_self _) (h₁ _ (hp _ hy') _).2)
      (single_le_sum (f := W (p y)) (fun i _ => (h₁ _ (hp _ hy') i).1) (mem_univ _))

lemma game_mono {ρ : Type} {n P : ℕ} {v : τ → ρ}
    {F : ℕ → ℕ → ℕ → τ → ℝ} {δ K a b δ' K' a' b' : ℝ} (h : Game n P v F δ K a b)
    (hd : δ ≤ δ') (hK : K ≤ K') (ha : a ≤ a') (hb : b ≤ b') :
    Game n P v F δ' K' a' b' := by
  intro X hx
  obtain ⟨W,h₁,h₂,h₃⟩ := h X hx
  refine ⟨W,h₁,?_,?_⟩
  · intro r
    exact (h₂ r).trans (by gcongr)
  · intro Y hy p t hp
    exact (h₃ Y hy p t hp).trans (by gcongr)

lemma game_start {n P : ℕ} {F : ℕ → ℕ → ℕ → τ → ℝ} {δ K a b : ℝ}
    (h : Game n P (fun _ => ()) F δ K a b) (hp : 0 < P)
    {X Y : Finset ℕ} (hx : X ⊆ range n) (hy : Y ⊆ range n)
    (p : ℕ → ℕ) (t : ℕ → τ) (hr : ∀ y ∈ Y, p y < P)
    {M : ℕ} (hf : ∀ w, P * (Y.filter fun y => p y = w).card ≤ M) :
    (∑ y ∈ Y, ∑ x ∈ X, F x y (p y) (t y)) ≤
      a * X.card * Y.card + b * (X.card + Y.card : ℝ) + M * (δ * X.card + K) := by
  obtain ⟨W,h₁,h₂,h₃⟩ := h X hx
  apply (h₃ Y hy p t hr).trans
  apply add_le_add_right
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < P by positivity)
  rw [← sum_fiberwise_of_maps_to' (s := Y) (t := range P) (g := p)
      (fun y hy' => mem_range.mpr (hr y hy')) (fun s => W s ()), mul_sum, mul_left_comm]
  apply le_trans _ (mul_le_mul_of_nonneg_left (h₂ ()) (by positivity : (0 : ℝ) ≤ M))
  rw [mul_sum]
  apply sum_le_sum
  intro s hs
  rw [sum_const,nsmul_eq_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hf s) (h₁ _ (mem_range.mp hs) ()).1


/-- 每个标签对应一个交替提取过程，最后返回种子最低位。 -/
def play (step : ℕ → ℕ → ℕ → ℕ → ℕ) (l : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, s => s
  | r + 1, x, y, s => play step l r y x (step r l s x)

abbrev Seeds (ι : Type) (Q : ℕ) := ι → Fin Q

variable [Fintype ι] [DecidableEq ι]

def payoff (step : ℕ → ℕ → ℕ → ℕ → ℕ) (l : ℕ) (ls : ι → ℕ)
    (g : ℕ → (ι → ℕ) → ℝ) {Q : ℕ} (r x y s : ℕ) (t : Seeds ι Q) :=
  g (play step l r x y s) (fun i => play step (ls i) r x y (t i))

def budget (A M : ℝ) : ℕ → ℝ
  | 0 => 0
  | r + 1 => A * (budget A M r + M) + budget A M r

lemma budget_nonneg {A M : ℝ} (ha : 0 ≤ A) (hm : 0 ≤ M) (r : ℕ) : 0 ≤ budget A M r := by
  induction r with
  | zero => simp [budget]
  | succ r ih => rw [budget]; positivity

lemma budget_succ {A M : ℝ} (ha : 0 ≤ A) (hm : 0 ≤ M) (r : ℕ) :
    budget A M r ≤ budget A M (r+1) := by
  rw [budget]
  exact le_add_of_nonneg_left (mul_nonneg ha (add_nonneg (budget_nonneg ha hm _) hm))

structure Plan (n Q p : ℕ) (step : ℕ → ℕ → ℕ → ℕ → ℕ)
    (flag : ℕ → ℕ → Bool) (δ η K : ℝ) : Prop where
  qpos : 0 < Q
  ppos : 0 < p
  nonneg : 0 ≤ δ
  loss : 0 ≤ K
  full : ∀ r l, Extracts n Q Q (step r l) δ K
  sharp : ∀ r l, flag r l = true → Extracts n Q Q (step r l) η K
  short : ∀ r l, flag r l = false → ∀ s x, step r l s x = step r l (s % p) x
  rng : ∀ r l s x, step r l s x < Q

namespace Plan
variable {n Q p : ℕ} {step : ℕ → ℕ → ℕ → ℕ → ℕ} {flag : ℕ → ℕ → Bool} {δ η K : ℝ}
variable (H : Plan n Q p step flag δ η K)
include H

def advance (ls : ι → ℕ) (r : ℕ) (v : ι → ℕ) (x : ℕ) : Seeds ι Q :=
  fun i => ⟨step r (ls i) (v i) x, H.rng _ _ _ _⟩

def move (ls : ι → ℕ) (r : ℕ) (t : Seeds ι Q) := H.advance ls r (fun i => t i)

lemma payoff_succ (l : ℕ) (ls : ι → ℕ) (g : ℕ → (ι → ℕ) → ℝ) (r : ℕ) :
    payoff step l ls g (Q := Q) (r+1) =
    fun x y s t => payoff step l ls g r y x (step r l s x) (H.move ls r t x) := by
  funext x y s t
  simp only [payoff, play, move, advance]

lemma visible (l : ℕ) (ls : ι → ℕ) (g : ℕ → (ι → ℕ) → ℝ)
    (hg : ∀ s v, |g s v| ≤ 1) (hg' : ∀ v, ∑ s ∈ range Q, g s v = 0)
    (r : ℕ) :
    let M := (Fintype.card (Seeds ι Q) : ℝ) * K
    let A := (Q : ℝ) * Fintype.card (Seeds ι Q)
    Game n Q id (payoff step l ls g (Q := Q) (r+1)) δ M (r * δ) (budget A M r) := by
  dsimp only
  let M := (Fintype.card (Seeds ι Q) : ℝ) * K
  let A := (Q : ℝ) * Fintype.card (Seeds ι Q)
  have hM : 0 ≤ M := mul_nonneg (by positivity) H.loss
  have hδ := H.nonneg
  have hA : 0 ≤ A := by unfold A; positivity
  induction r with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, budget]
    rw [H.payoff_succ]
    exact game_last (H.full 0 l) (H.move ls 0)
      (fun s t => g s (fun i => t i)) (fun s _ t => hg _ _) (fun t => hg' _)
  | succ r ih =>
    rw [H.payoff_succ, Nat.cast_succ, add_mul, one_mul]
    exact game_step ih (H.full (r+1) l) (H.move ls (r+1)) (H.move ls (r+1))
      (fun _ _ => rfl) (fun _ _ _ _ _ _ _ => (le_abs_self _).trans (hg _ _))
      (by positivity) (budget_nonneg hA hM _) hδ hM

def low (t : Seeds ι Q) : Seeds ι p := fun i => ⟨(t i).val % p, Nat.mod_lt _ H.ppos⟩

lemma break_at (l : ℕ) (ls : ι → ℕ) (g : ℕ → (ι → ℕ) → ℝ)
    (hg : ∀ s v, |g s v| ≤ 1) (hg' : ∀ v, ∑ s ∈ range Q, g s v = 0)
    (r : ℕ) (hl : flag (r+1) l = true) (hls : ∀ i, flag (r+1) (ls i) = false) :
    let M := (Fintype.card (Seeds ι Q) : ℝ) * K
    let A := (Q : ℝ) * Fintype.card (Seeds ι Q)
    Game n Q (fun _ => ()) (payoff step l ls g (Q := Q) (r+2))
      (Fintype.card (Seeds ι p) * η) (Fintype.card (Seeds ι p) * M)
      ((r+1 : ℕ) * δ) (budget A M (r+1)) := by
  dsimp only
  let M := (Fintype.card (Seeds ι Q) : ℝ) * K
  let A := (Q : ℝ) * Fintype.card (Seeds ι Q)
  have hM : 0 ≤ M := mul_nonneg (by positivity) H.loss
  have hδ := H.nonneg
  have hA : 0 ≤ A := by unfold A; positivity
  rw [H.payoff_succ, Nat.cast_succ, add_mul, one_mul]
  apply game_hide (v := H.low)
  apply game_step (H.visible l ls g hg hg' r) (H.sharp _ l hl) (H.move ls (r+1))
    (fun t : Seeds ι p => H.advance ls (r+1) (fun i => t i))
  · intro t x
    funext i
    apply Fin.ext
    exact H.short _ _ (hls i) _ _
  · exact fun _ _ _ _ _ _ _ => (le_abs_self _).trans (hg _ _)
  · positivity
  · exact budget_nonneg hA hM _
  · exact hδ
  · exact hM


lemma hidden (l : ℕ) (ls : ι → ℕ) (g : ℕ → (ι → ℕ) → ℝ)
    (hg : ∀ s v, |g s v| ≤ 1) (hg' : ∀ v, ∑ s ∈ range Q, g s v = 0)
    (hr : Fintype.card (Seeds ι p) * η ≤ δ)
    (r : ℕ) (hsep : ∃ j < r, flag (j+1) l = true ∧ ∀ i, flag (j+1) (ls i) = false) :
    let M := (Fintype.card (Seeds ι p) : ℝ) * (Fintype.card (Seeds ι Q) * K)
    let A := (Q : ℝ) * Fintype.card (Seeds ι Q)
    Game n Q (fun _ => ()) (payoff step l ls g (Q := Q) (r+1)) δ M (r * δ) (budget A M r) := by
  dsimp only
  let M := (Fintype.card (Seeds ι p) : ℝ) * (Fintype.card (Seeds ι Q) * K)
  let A := (Q : ℝ) * Fintype.card (Seeds ι Q)
  have hp := H.ppos
  have hq := H.qpos
  have hp' : 1 ≤ (Fintype.card (Seeds ι p) : ℝ) := by
    simp only [Seeds, Fintype.card_fun,Fintype.card_fin, Nat.cast_pow]
    exact one_le_pow₀ (by exact_mod_cast hp)
  have hq' : 1 ≤ (Fintype.card (Seeds ι Q) : ℝ) := by
    simp only [Seeds, Fintype.card_fun,Fintype.card_fin, Nat.cast_pow]
    exact one_le_pow₀ (by exact_mod_cast hq)
  have hk := H.loss
  have hK : Fintype.card (Seeds ι Q) * K ≤ M :=
    le_mul_of_one_le_left (by positivity) hp'
  have hM : 0 ≤ M := by unfold M; positivity
  have hδ := H.nonneg
  have hA : 0 ≤ A := by unfold A; positivity
  have hmono : ∀ j, budget A (Fintype.card (Seeds ι Q) * K) j ≤ budget A M j := by
    intro j
    induction j with
    | zero => exact le_rfl
    | succ j ih =>
      rw [budget,budget]
      exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add ih hK) hA) ih
  induction r with
  | zero => simp at hsep
  | succ r ih =>
    obtain ⟨j,hj,htrue,hfalse⟩ := hsep
    by_cases e : j = r
    · subst j
      exact game_mono (H.break_at l ls g hg hg' r htrue hfalse) hr le_rfl le_rfl (hmono _)
    · have h := ih ⟨j,by omega,htrue,hfalse⟩
      rw [H.payoff_succ, Nat.cast_succ, add_mul, one_mul]
      have h' := game_step (v := fun _ => ()) h (H.full (r+1) l) (H.move ls (r+1))
        (fun _ _ => ()) (fun _ _ => rfl) (fun _ _ _ _ _ _ _ => (le_abs_self _).trans (hg _ _))
        (by positivity) (budget_nonneg hA hM _) hδ hM
      apply game_mono h' le_rfl _ le_rfl le_rfl
      simpa [M] using (le_mul_of_one_le_left hk hq').trans hK

end Plan

lemma signBit_mod (Q : ℕ) (hQ : Even Q) :
    ∑ s ∈ range Q, signBit (decide (s % 2 = 1)) = 0 := by
  obtain ⟨a,rfl⟩ := hQ
  rw [← mul_two, sum_pairs]
  simp [signBit]

/-- 利用同余类标签，轮数只依赖于标签位数及同时考虑的标签个数。 -/
def tagFlag (W r l : ℕ) : Bool := decide (l % ((r - 1) / W + 1) = (r - 1) % W)

lemma tag_select {J : Type} [Fintype J] {l b N : ℕ} (ls : J → ℕ)
    (h : l < 2 ^ b) (h' : ∀ i, ls i < 2 ^ b) (hne : ∀ i, ls i ≠ l)
    (hN : b * Fintype.card J < N) (hlarge : 2 * N + 1 ≤ 2 ^ N)
    (avoid : ∀ D : ℕ, 0 < D → D * (2 * N + 1) < 4 ^ N → ∃ q, 1 ≤ q ∧ q ≤ 2 * N ∧ ¬ q ∣ D) :
    ∃ j < (2 * N) ^ 2, tagFlag (2*N) (j+1) l = true ∧
      ∀ i, tagFlag (2*N) (j+1) (ls i) = false := by
  classical
  let diff (i : J) := (l - ls i) + (ls i - l)
  let D := ∏ i, diff i
  have hd (i : J) : 0 < diff i := by have := hne i; unfold diff; omega
  have hb (i : J) : diff i ≤ 2 ^ b := by have := h' i; unfold diff; omega
  have hpos : 0 < D := prod_pos fun i _ => hd i
  have hu : D < 2 ^ N := calc
    _ ≤ ∏ _i : J, 2 ^ b := prod_le_prod (fun i _ => (hd i).le) fun i _ => hb i
    _ = 2 ^ (b * Fintype.card J) := by rw [prod_const,card_univ,pow_mul]
    _ < _ := Nat.pow_lt_pow_right (by decide) hN
  have hD : D * (2 * N + 1) < 4 ^ N := by
    rw [show 4 = 2 * (2 : ℕ) by decide, mul_pow]
    exact Nat.mul_lt_mul_of_lt_of_le hu hlarge (by omega)
  obtain ⟨q,hq,hqn,hn⟩ := avoid _ hpos hD
  let j := (q-1) * (2*N) + l % q
  have hlq := Nat.mod_lt l hq
  have he : j < q * (2*N) := by
    unfold j
    rw [Nat.sub_mul, Nat.one_mul]
    have := Nat.mul_le_mul_right (2*N) hq
    omega
  have e1 : j / (2*N) + 1 = q := by
    unfold j
    rw [Nat.add_comm _ (l % q), Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega)]
    omega
  have e2 : j % (2*N) = l % q := by
    unfold j
    rw [Nat.add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (by omega)]
  refine ⟨j,he.trans_le (by rw [sq]; exact Nat.mul_le_mul_right _ hqn), by simp [tagFlag,e1,e2],?_⟩
  intro i
  simp only [tagFlag,Nat.add_sub_cancel,e1,e2,decide_eq_false_iff_not]
  intro hh
  apply hn
  apply dvd_trans _ (dvd_prod_of_mem diff (mem_univ i))
  have h₁ := Nat.mod_add_div (ls i) q
  rw [hh] at h₁
  have h₂ := Nat.mod_add_div l q
  have hdiff : diff i = (l % q + q * (l / q) - (l % q + q * (ls i / q))) +
      (l % q + q * (ls i / q) - (l % q + q * (l / q))) := by unfold diff; omega
  rw [hdiff,Nat.add_sub_add_left,Nat.add_sub_add_left,← Nat.mul_sub,← Nat.mul_sub]
  exact dvd_add (dvd_mul_right _ _) (dvd_mul_right _ _)


lemma signs_of_rows {a : ℕ} (f : Fin a → Bool) :
    signBit (decide (Even ((univ.filter fun i => f i = false).card))) =
    ∏ i, signBit (f i) := by
  have he (i : Fin a) : signBit (f i) = if f i = false then (-1 : ℝ) else 1 := by
    cases f i <;> simp [signBit]
  simp_rw [he]
  rw [← prod_filter,prod_const,neg_one_pow_eq_ite]
  simp [signBit]

def leaf (s : ℕ) := decide (s % 2 = 1)

def row (step : ℕ → ℕ → ℕ → ℕ → ℕ) (init : ℕ → ℕ → ℕ → ℕ) (a r i x y : ℕ) : Bool :=
  decide (Even ((univ.filter fun t : Fin a =>
    leaf (play step (i * a + t.val) (r+1) x y (init i t y)) = false).card))

abbrev Other {a : ℕ} (t : Fin a) := {v : Fin a // v ≠ t} ⊕ Fin a ⊕ Fin a

def other {a : ℕ} (t : Fin a) (i j k : ℕ) (f : ℕ → Fin a → ℕ) : Other t → ℕ
  | .inl v => f i v.1
  | .inr (.inl v) => f j v
  | .inr (.inr v) => f k v

lemma other_card {a : ℕ} (t : Fin a) : Fintype.card (Other t) ≤ 3 * a := by
  have h := Fintype.card_le_of_injective (fun v : {v : Fin a // v ≠ t} => v.val)
    Subtype.val_injective
  simp only [Other,Fintype.card_sum,Fintype.card_fin] at h ⊢
  omega

def score {a : ℕ} (t : Fin a) (c : ℝ) (b : Bool) (s : ℕ) (u : Other t → ℕ) : ℝ :=
  c * (signBit (leaf s) *
    (∏ v : {v : Fin a // v ≠ t}, signBit (leaf (u (.inl v)))) *
    (∏ v : Fin a, signBit (leaf (u (.inr (.inl v))))) *
    (if b then ∏ v : Fin a, signBit (leaf (u (.inr (.inr v)))) else 1))

lemma sign_abs (b : Bool) : |signBit b| = 1 := by cases b <;> norm_num [signBit]

lemma score_abs {a : ℕ} (t : Fin a) (c : ℝ) (hc : |c| = 1) (b : Bool) (s : ℕ) (u : Other t → ℕ) :
    |score t c b s u| ≤ 1 := by
  cases b <;> simp [score,abs_mul, abs_prod,sign_abs,hc]

lemma score_zero {Q a : ℕ} (t : Fin a) (c : ℝ) (b : Bool) (u : Other t → ℕ) (hq : Even Q) :
    ∑ s ∈ range Q, score t c b s u = 0 := by
  unfold score leaf
  rw [← mul_sum,← sum_mul,← sum_mul,← sum_mul,signBit_mod _ hq]
  ring

def otherSeeds {Q a : ℕ} (t : Fin a) (i j k : ℕ) (init : ℕ → ℕ → ℕ → ℕ)
    (hinit : ∀ i j y, init i j y < Q) (y : ℕ) : Seeds (Other t) Q :=
  fun v => ⟨other t i j k (fun z u => init z u y) v, by
    rcases v with v | v | v <;> exact hinit _ _ _⟩

lemma score_eval {Q a : ℕ} (t : Fin a) (c : ℝ) (b : Bool)
    (step : ℕ → ℕ → ℕ → ℕ → ℕ) (init : ℕ → ℕ → ℕ → ℕ)
    (hinit : ∀ i j y, init i j y < Q)
    (r i j k x y : ℕ) :
    payoff step (i * a + t.val) (other t i j k (fun h v => h * a + v.val))
      (score t c b) (r+1) x y (init i t y)
      (otherSeeds t i j k init hinit y) =
    c * (signBit (row step init a r i x y) * signBit (row step init a r j x y) *
      (if b then signBit (row step init a r k x y) else 1)) := by
  let Z (v : Fin a) := signBit (leaf (play step (i * a + v.val) (r+1) x y (init i v y)))
  have h : (∏ v : Fin a, Z v) = Z t * ∏ v : {v : Fin a // v ≠ t}, Z v.val := by
    rw [← mul_prod_erase univ Z (mem_univ t)]
    congr 1
    symm
    exact prod_bij (fun v _ => v.val) (fun v _ => mem_erase.mpr ⟨v.property, mem_univ _⟩)
      (fun _ _ _ _ e => Subtype.ext e)
      (fun v hv => ⟨⟨v,(mem_erase.mp hv).1⟩,mem_univ _,rfl⟩)
      (fun _ _ => rfl)
  simp only [row, signs_of_rows]
  rw [h]
  rfl


lemma subset_side (V : Finset ℕ) (e : ℝ) (z : ℕ → ℝ) (h : ∀ y ∈ V, e < |z y|) :
    ∃ c : ℝ, |c| = 1 ∧ ∃ Y ⊆ V, V.card ≤ 2 * Y.card ∧
      e * Y.card ≤ ∑ y ∈ Y, c * z y := by
  let Y := V.filter (fun y => 0 ≤ z y)
  let Z := V.filter (fun y => ¬ 0 ≤ z y)
  have hs : Y.card + Z.card = V.card := card_filter_add_card_filter_not ..
  by_cases hc : V.card ≤ 2 * Y.card
  · refine ⟨1,abs_one, Y,filter_subset _ _,hc,?_⟩
    rw [mul_comm, ← nsmul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro y hy
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hy
    simpa [abs_of_nonneg h₂] using (h y h₁).le
  · refine ⟨-1,by norm_num,Z,filter_subset _ _,by omega,?_⟩
    rw [mul_comm, ← nsmul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro y hy
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hy
    simpa [abs_of_neg (lt_of_not_ge h₂)] using (h y h₁).le

lemma budget_mono {A B M N : ℝ} (ha : 0 ≤ A) (hm : 0 ≤ M)
    (hab : A ≤ B) (hmn : M ≤ N) (i : ℕ) :
    budget A M i ≤ budget B N i := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    rw [budget,budget]
    exact add_le_add (mul_le_mul hab (add_le_add ih hmn)
      (add_nonneg (budget_nonneg ha hm _) hm) (ha.trans hab)) ih

/-- 参数只在少数整系数不等式中出现。 -/
structure Config (n m a N Q p k L : ℕ) (step : ℕ → ℕ → ℕ → ℕ → ℕ)
    (δ η K ε : ℝ) : Prop where
  plan : Plan n Q p step (tagFlag (2*N)) δ η K
  even : Even Q
  tag : ∃ b : ℕ, m * a ≤ 2 ^ b ∧ b * (3 * a) < N
  Nlarge : 2 * N + 1 ≤ 2 ^ N
  leak : (p : ℝ) ^ (3 * a) * η ≤ δ
  hη : 0 ≤ η
  hε : 0 < ε
  size : 4 * m * m * m * a * L < k
  finalBound :
    let r : ℕ := (2 * N)^2
    let M := (p : ℝ)^(3*a) * ((Q : ℝ)^(3*a) * K)
    let A := (Q : ℝ) * (Q : ℝ)^(3*a)
    2 * ((r : ℝ) * δ * k + 2 * budget A M r + 2 * (δ * k + M)) ≤ ε * L

lemma rare_of_game {n m a N Q p k L : ℕ} {step : ℕ → ℕ → ℕ → ℕ → ℕ}
    {δ η K ε : ℝ} (h : Config n m a N Q p k L step δ η K ε)
    (avoid : ∀ D : ℕ, 0 < D → D * (2 * N + 1) < 4 ^ N → ∃ q, 1 ≤ q ∧ q ≤ 2 * N ∧ ¬ q ∣ D)
    (init : ℕ → ℕ → ℕ → ℕ) (hinit : ∀ i j y, init i j y < Q)
    (X V : Finset ℕ) (hx : X ⊆ range n) (hy : V ⊆ range n)
    (hX : X.card = k) (hV : V.card ≤ k)
    (i j l : ℕ) (hi : i < m) (hj : j < m) (hl : l < m) (b : Bool)
    (hf : ∀ y ∈ V, Bad X (fun u x => signBit (row step init a ((2*N)^2) u x y)) ε i j l b)
    (t : Fin a) (hlight : ∀ w, Q * (V.filter fun y => init i t y = w).card ≤ 2 * k) :
    V.card ≤ L := by
  classical
  by_cases hv : V.Nonempty
  case neg => simp [not_nonempty_iff_eq_empty.mp hv]
  obtain ⟨y₀,hy₀⟩ := hv
  obtain ⟨hij, hil, _⟩ := hf y₀ hy₀
  let r := (2*N)^2
  let z (u x y : ℕ) := signBit (row step init a r u x y)
  let f (x y : ℕ) := z i x y * z j x y * (if b then z l x y else 1)
  obtain ⟨c,hc,Y,hY,hyc,hval⟩ := subset_side V (ε * X.card)
    (fun y => ∑ x ∈ X, f x y) (fun y h => (hf y h).2.2)
  let u := i * a + t.val
  let U := other t i j l (fun d v => d * a + v.val)
  obtain ⟨d,hda,hdN⟩ := h.tag
  have label (e : ℕ) (he : e < m) (v : Fin a) : e * a + v.val < 2 ^ d := by
    have h1 := Nat.mul_le_mul_right a (show e + 1 ≤ m by omega)
    rw [Nat.succ_mul] at h1
    omega
  have hb (v : Other t) : U v < 2 ^ d := by
    rcases v with v | v | v
    · exact label _ hi v.val
    · exact label _ hj v
    · exact label _ hl v
  have hn (e : ℕ) (he : e ≠ i) (v : Fin a) : e * a + v.val ≠ u := by
    unfold u
    rcases lt_or_gt_of_ne he with h' | h'
    · have hh := Nat.mul_le_mul_right a (show e + 1 ≤ i by omega)
      rw [Nat.succ_mul] at hh
      omega
    · have hh := Nat.mul_le_mul_right a (show i + 1 ≤ e by omega)
      rw [Nat.succ_mul] at hh
      omega
  have hne (v : Other t) : U v ≠ u := by
    rcases v with v | v | v
    · exact fun he => v.property (Fin.ext (Nat.add_left_cancel he))
    · exact hn j (Ne.symm hij) v
    · exact hn l (Ne.symm hil) v
  have hsep := tag_select U (label _ hi t) hb hne
    ((Nat.mul_le_mul_left d (other_card t)).trans_lt hdN) h.Nlarge avoid
  have cards (q : ℕ) (hq : 0 < q) :
      (Fintype.card (Seeds (Other t) q) : ℝ) ≤ (q : ℝ) ^ (3*a) := by
    simp only [Seeds, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
    exact pow_le_pow_right₀ (by exact_mod_cast hq) (other_card t)
  have hq := h.plan.qpos
  have hp := h.plan.ppos
  have hr := (mul_le_mul_of_nonneg_right (cards p hp) h.hη).trans h.leak
  have H := h.plan.hidden u U (score t c b) (score_abs t c hc b)
    (fun v => score_zero t c b v h.even) hr r hsep
  have hl' (w : ℕ) : Q * (Y.filter fun y => init i t y = w).card ≤ 2 * k :=
    (Nat.mul_le_mul_left Q (card_le_card (filter_subset_filter _ hY))).trans (hlight w)
  have hgame := game_start H hq hx (hY.trans hy) (init i t) (otherSeeds t i j l init hinit)
    (fun y _ => hinit _ _ _) hl'
  let A := (Q : ℝ) * (Q : ℝ)^(3*a)
  let M := (p : ℝ)^(3*a) * ((Q : ℝ)^(3*a) * K)
  have hM := h.plan.loss
  have hB := budget_mono (by positivity) (by positivity)
    (mul_le_mul_of_nonneg_left (cards Q hq) (by positivity : (0 : ℝ) ≤ Q))
    (mul_le_mul (cards p hp) (mul_le_mul_of_nonneg_right (cards Q hq) hM)
      (by positivity) (by positivity)) r
  have hYk : (Y.card : ℝ) ≤ k := by exact_mod_cast (card_le_card hY).trans hV
  have hδ := h.plan.nonneg
  have hA : 0 ≤ A := by unfold A; positivity
  have hm : 0 ≤ M := by unfold M; positivity
  have hsum : ε * k * Y.card ≤ (r * δ * k + 2 * budget A M r + 2 * (δ * k + M)) * k := by
    rw [hX] at hval hgame
    simp_rw [mul_sum] at hval
    refine hval.trans (le_trans ?_ (hgame.trans ?_))
    · exact le_of_eq (sum_congr rfl fun y _ => sum_congr rfl fun x _ =>
        (score_eval t c b step init hinit r i j l x y).symm)
    · push_cast
      have hB' := budget_nonneg hA hm r
      calc
        _ ≤ r * δ * (k : ℝ) * k + budget A M r * (k + (k : ℝ)) + 2 * (k : ℝ) * (δ * k + M) := by
          unfold M A
          gcongr
          · exact cards p hp
          · exact cards Q hq
        _ = _ := by ring
  have hk : 0 < (k : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt h.size)
  have hlt : (V.card : ℝ) ≤ 2 * (Y.card : ℝ) := by exact_mod_cast hyc
  have hcalc := h.finalBound
  change 2 * ((r : ℝ) * δ * k + 2 * budget A M r + 2 * (δ * k + M)) ≤ ε * L at hcalc
  suffices (V.card : ℝ) ≤ L by exact_mod_cast this
  apply le_of_mul_le_mul_left _ (mul_pos h.hε hk)
  nlinarith only [hsum,mul_le_mul_of_nonneg_right hcalc hk.le,
    mul_le_mul_of_nonneg_left hlt (mul_pos h.hε hk).le]


def matrix (step : ℕ → ℕ → ℕ → ℕ → ℕ) (S E : ℕ → ℕ → ℕ) (m a N x y : ℕ) :=
  vote m (fun i => row step (fun i j y => E (S j i) y) a ((2*N)^2) i x y)

lemma build {n m a N Q p k L d P : ℕ} {step : ℕ → ℕ → ℕ → ℕ → ℕ}
    {δ η K ε δe Ke : ℝ} {S E : ℕ → ℕ → ℕ}
    (h : Config n m a N Q p k L step δ η K ε)
    (avoid : ∀ D : ℕ, 0 < D → D * (2 * N + 1) < 4 ^ N → ∃ q, 1 ≤ q ∧ q ≤ 2 * N ∧ ¬ q ∣ D)
    (hd : 1 ≤ d) (hm : 8 * d ^ 2 + d ≤ m) (hε : (m : ℝ) ^ 2 * ε ≤ 1 / 4)
    (hs : Escapes P m a d (fun i j => S j i))
    (he : Extracts n P Q E δe Ke) (hK : 8 * (δe * k + Ke) ≤ k)
    (he' : ∀ s y, E s y < Q) :
    hits (matrix step S E m a N) n k := by
  let init i j y := E (S j i) y
  let z := row step init a ((2*N)^2)
  apply hits_of_moments (m := m) (n := n) (Nat.zero_lt_of_lt h.size) z
  intro X Y hx hy hx' hy'
  have hX : X ⊆ range n := fun _ h => mem_range.mpr (hx' _ h)
  have hY : Y ⊆ range n := fun _ h => mem_range.mpr (hy' _ h)
  let F := fun i j k b y => Bad X (fun u x => signBit (z u x y)) ε i j k b
  have rare (i : ℕ) (hi : i < m) (j : ℕ) (hj : j < m) (l : ℕ) (hl : l < m) (b : Bool)
      (t : ℕ) (ht : t < a) (V : Finset ℕ) (hv : V ⊆ Y) (hf : ∀ y ∈ V, F i j l b y)
      (hlgt : ∀ w, Q * (V.filter fun y => E (S t i) y = w).card ≤ 2 * Y.card) :
      V.card ≤ L := by
    rw [hy] at hlgt
    exact rare_of_game h avoid init (fun _ _ _ => he' _ _) X V hX (hv.trans hY)
      hx ((card_le_card hv).trans_eq hy) i j l hi hj hl b hf ⟨t,ht⟩ hlgt
  obtain ⟨y,hYy,D,hD,hf⟩ := pick_column hs
    (fun s h y hy => he.maps _ h _ (hy' y hy))
    (light_of_extractor he hY (by rw [hy]; exact hK)) (by rw [hy]; exact h.size) F rare
  refine ⟨y,hYy,moments_of_few_bad hd hm h.hε.le hε D hD ?_⟩
  exact fun i hi j hj l hl => hf i (mem_range.mp hi) j (mem_range.mp hj) l (mem_range.mp hl)


lemma nth_bound (b : ℕ) (hb : 6 ≤ b) (i : ℕ) (hi : i < 2 ^ b) :
    Nat.nth Nat.Prime i ≤ 2 ^ (2*b) := by
  have hu : 4*b+2 ≤ 2 ^ b := by
    clear hi
    induction b, hb using Nat.le_induction with
    | base => norm_num
    | succ n h ih => rw [pow_succ]; omega
  have hb' : (0 : ℝ) < b := by positivity
  have hn : (0 : ℝ) < log 2 := log_pos (by norm_num)
  have hmul : 2*b+1 + 2*b*2^b ≤ 2^(2*b) := by
    rw [two_mul, pow_add]
    nlinarith
  have hle : 2 ^ b ≤ Nat.primeCounting (2 ^ (2*b)) := by
    suffices (2 : ℝ) ^ b ≤ Nat.primeCounting (2^(2*b)) by exact_mod_cast this
    apply le_trans _ (Chebyshev.pi_ge _)
    push_cast
    have hl : log ((2 : ℝ) ^ (2*b) + 1) ≤ ((2*b+1 : ℕ) : ℝ) * log 2 := by
      rw [← Real.log_pow]
      apply log_le_log (by positivity)
      rw [pow_succ]
      linarith [show (1 : ℝ) ≤ 2^(2*b) from one_le_pow₀ (by norm_num)]
    have hreal : ((2*b+1 : ℕ) : ℝ) + 2*b*2^b ≤ (2 : ℝ)^(2*b) := by exact_mod_cast hmul
    rw [Real.log_pow, le_div_iff₀ (by positivity)]
    push_cast at *
    nlinarith only [hl,mul_le_mul_of_nonneg_right hreal hn.le]
  exact Nat.le_of_lt_succ (Nat.nth_lt_of_lt_count (p := Nat.Prime) (hi.trans_le hle))

def tapeEquiv (w q : ℕ) : (Fin (w*q) → Bool) ≃ Tape w q where
  toFun v i j := v (finProdFinEquiv (i,j))
  invFun f k := f (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
  left_inv v := by funext i; exact congrArg v (finProdFinEquiv.apply_symm_apply i)
  right_inv f := by funext i j; simp

def multi {b q : ℕ} (U : ℕ → Fin (3*b) → Fin q) (m s x : ℕ) : ℕ :=
  tre U (code (2*b) (Nat.nth Nat.Prime)) (tapeEquiv (3*b) q (fun i => s.testBit i)) x m

lemma multi_extract {b m n d L : ℕ} {U : ℕ → Fin (3*b) → Fin q}
    (hb : 6 ≤ b) (hn : n ≤ 2 ^ d) (hl : ∀ i < m, loadAt U i (U i) ≤ L)
    {δ K : ℝ} (hd : 0 ≤ δ) (hk : 1 ≤ δ * K) (hk' : 0 ≤ K)
    (ht : d ≤ (2 : ℝ) ^ b * δ ^ 2) :
    Extracts n (2 ^ (3*b*q)) (2 ^ m) (multi U m) (m * δ) (m * (2 ^ L * K)) := by
  refine ⟨by positivity, by positivity, fun s _ x _ => tre_lt _ _ _ _ _, ?_⟩
  intro X hX
  let C := code (2*b) (Nat.nth Nat.Prime)
  have h : ∀ Y ⊆ range n, ∑ s ∈ range (2 ^ (3*b)), |∑ x ∈ Y, signBit (C s x)| ≤
      (2 : ℝ) ^ (3*b) * (δ * Y.card + K) := by
    intro Y hy
    have hc := code_bias (Nat.nth_injective Nat.infinite_setOfPred_prime)
      (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime) (nth_bound b hb)
      Y (hy.trans (range_mono hn)) hd hk hk' (by push_cast; exact ht)
    rw [show 3*b = b + 2*b by omega, pow_add, pow_add]
    simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using hc
  let f := fun s : Tape (3*b) q => err (2 ^ m) X (fun x => tre U C s x m)
  have hc := tre_err hk' h hl X hX
  have hs : ∑ s ∈ range (2^(3*b*q)), err (2^m) X (multi U m s) = ∑ t, f t := by
    rw [← sum_bits, ← Equiv.sum_comp (tapeEquiv (3*b) q) f]
    apply sum_congr rfl
    intro v _
    have e : (fun i : Fin (3*b*q) => (Nat.ofBits v).testBit i.val) = v :=
      funext fun i => Nat.testBit_ofBits_lt v _ i.isLt
    unfold f
    congr 1
    funext x
    simp only [multi,e,C]
  rw [hs]
  refine hc.trans (le_of_eq ?_)
  rw [← Fintype.card_congr (tapeEquiv (3*b) q), Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin]
  ring


/-- 表项以 q 进制逐行存放。搜索范围只取决于提取器参数。 -/
def entry (w q h i j : ℕ) := (h / q ^ (i * w + j)) % q

def loadNum (w q h i : ℕ) :=
  ∑ j ∈ range i, 2 ^ ((range w).filter (fun k => entry w q h i k = entry w q h j k)).card

def valid (w q m L h : ℕ) : Prop := ∀ i ∈ range m, loadNum w q h i ≤ L

instance (w q m L h : ℕ) : Decidable (valid w q m L h) := by unfold valid; infer_instance

def findTable (w q m L : ℕ) := Nat.find (show ∃ h, h = q^(m*w) ∨ valid w q m L h from
  ⟨q^(m*w),Or.inl rfl⟩)

def unpack (w q : ℕ) (hq : 0 < q) (h : ℕ) (i : ℕ) (k : Fin w) : Fin q :=
  ⟨entry w q h i k, Nat.mod_lt _ hq⟩

lemma encode_aux (q : ℕ) (hq : 0 < q) (n : ℕ) (f : ℕ → Fin q) :
    ∃ s < q ^ n, ∀ i < n, (s / q ^ i) % q = f i := by
  induction n generalizing f with
  | zero => exact ⟨0, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨s,hs,hf⟩ := ih (fun i => f (i+1))
    refine ⟨f 0 + q * s,?_,?_⟩
    · have h := Nat.mul_le_mul_left q hs
      rw [pow_succ']
      rw [Nat.mul_succ] at h
      omega
    · rintro (_ | i) hi
      · simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (f 0).isLt]
      · rw [pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hq,
          Nat.div_eq_of_lt (f 0).isLt, zero_add]
        exact hf i (by omega)

lemma load_unpack (w q : ℕ) (hq : 0 < q) (h i : ℕ) :
    loadAt (unpack w q hq h) i (unpack w q hq h i) = loadNum w q h i := by
  unfold loadAt loadNum
  apply sum_congr rfl
  intro j _
  congr 1
  symm
  rw [card_filter, ← Fin.sum_univ_eq_sum_range, card_filter]
  simp [unpack,Fin.ext_iff]

lemma table_ok {w q m L : ℕ} (hw : 0 < w) (hq : 0 < q)
    (hl : m * (q + 1) ^ w ≤ q ^ w * L) :
    let U := unpack w q hq (findTable w q m L)
    ∀ i < m, loadAt U i (U i) ≤ L := by
  obtain ⟨U,hU⟩ := design_exists hq hl
  obtain ⟨s,hs,h⟩ := encode_aux q hq (m*w) (fun t => U (t/w) ⟨t%w,Nat.mod_lt _ hw⟩)
  have e (i : ℕ) (hi : i < m) : unpack w q hq s i = U i := by
    funext k
    apply Fin.ext
    have h1 := Nat.mul_le_mul_right w hi
    rw [Nat.succ_mul] at h1
    have hh := h (i*w+k.val) (by omega)
    have e1 : (i*w+k.val)/w = i := by
      rw [Nat.add_comm,Nat.add_mul_div_right _ _ hw,Nat.div_eq_of_lt k.isLt,zero_add]
    have e2 : (i*w+k.val)%w = k.val := by
      rw [Nat.add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt k.isLt]
    apply hh.trans
    rw [e1]
    exact congrArg (fun a => (U i a).val) (Fin.ext e2)
  have hv : valid w q m L s := by
    intro i hi
    have hi' := mem_range.mp hi
    rw [← load_unpack w q hq, e i hi']
    apply le_trans (le_of_eq ?_) (hU i hi')
    unfold loadAt
    apply sum_congr rfl
    intro j hj
    rw [e j ((mem_range.mp hj).trans hi')]
  have ex : ∃ h, h = q^(m*w) ∨ valid w q m L h := ⟨s,Or.inr hv⟩
  have hlt : findTable w q m L < q^(m*w) :=
    lt_of_le_of_lt (Nat.find_min' ex (Or.inr hv)) hs
  have hvalid : valid w q m L (findTable w q m L) :=
    (Nat.find_spec ex).resolve_left hlt.ne
  dsimp only
  intro i hi
  exact (load_unpack _ _ hq _ _).trans_le (hvalid i (mem_range.mpr hi))

def extFn (b q m L s x : ℕ) :=
  if h : 0 < q then multi (unpack (3*b) q h (findTable (3*b) q m L)) m s x else 0

lemma ext_lim (b q m L s x : ℕ) : extFn b q m L s x < 2 ^ m := by
  unfold extFn
  split
  · exact tre_lt _ _ _ _ _
  · positivity

lemma ext_good {b q m L n d t : ℕ} (hb : 6 ≤ b) (hq : 0 < q)
    (hn : n ≤ 2 ^ d) (hl : m * (q+1)^(3*b) ≤ q^(3*b)*L) (ht : d * 2^(2*t) ≤ 2^b) :
    Extracts n (2^(3*b*q)) (2^m) (extFn b q m L)
      (m * ((2:ℝ)^t)⁻¹) (m * (2 ^ L * 2 ^ t)) := by
  have h1 : extFn b q m L = multi (unpack (3*b) q hq (findTable (3*b) q m L)) m := by
    funext s x
    simp [extFn,hq]
  rw [h1]
  apply multi_extract hb hn (table_ok (by omega) hq hl) (by positivity) _ (by positivity)
  · rw [inv_pow, ← pow_mul, ← div_eq_mul_inv, le_div_iff₀ (by positivity),Nat.mul_comm t 2]
    exact_mod_cast ht
  · rw [inv_mul_cancel₀ (by positivity)]


lemma ext_mono {n P Q : ℕ} {E : ℕ → ℕ → ℕ} {δ δ' K K' : ℝ}
    (h : Extracts n P Q E δ K) (hd : δ ≤ δ') (hk : K ≤ K') : Extracts n P Q E δ' K' :=
  ⟨h.seed,h.out,h.maps,fun X hx => (h.bound X hx).trans (by gcongr)⟩

lemma pad_seed {n P Q B : ℕ} {E : ℕ → ℕ → ℕ} {δ K : ℝ}
    (he : Extracts n P Q E δ K) (hB : P ∣ B) (hb : 0 < B) :
    Extracts n B Q (fun s => E (s % P)) δ K := by
  refine ⟨hb,he.out,fun s _ => he.maps _ (Nat.mod_lt _ he.seed),?_⟩
  intro X hx
  obtain ⟨a,rfl⟩ := hB
  rw [Nat.mul_comm P a,sum_blocks]
  have eq (i : ℕ) : ∑ j ∈ range P, err Q X (E ((i * P + j) % P)) =
      ∑ j ∈ range P, err Q X (E j) := by
    apply sum_congr rfl
    intro j hj
    rw [Nat.add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (mem_range.mp hj)]
  simp_rw [eq]
  rw [sum_const,nsmul_eq_mul,card_range,Nat.cast_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (he.bound X hx) (by positivity)

lemma overlap_load (q : ℕ) (hq : 0 < q) :
    (q+1)^q ≤ q^q * 3 := by
  have hp : (0 : ℝ) < q := by exact_mod_cast hq
  have he := (Real.one_add_inv_pow_le_exp (n := q)).trans Real.exp_one_lt_three.le
  have h := mul_le_mul_of_nonneg_left he (show 0 ≤ (q : ℝ)^q by positivity)
  rw [← mul_pow,mul_add,mul_one,mul_inv_cancel₀ hp.ne'] at h
  exact_mod_cast h

def width (u : ℕ) := 3 * (6*u) * (3 * (6*u))
def space (u : ℕ) := 2 ^ width u
def basic (u h : ℕ) := extFn (6*u) (3*(6*u)) h (h*3)
def rate (u : ℕ) := ((2 : ℝ) ^ u)⁻¹
def loss (h : ℕ) := (2 : ℝ) ^ (6*h)

lemma basic_lim (u h s x : ℕ) : basic u h s x < 2 ^ h := ext_lim .. 

lemma basic_ext {u h n : ℕ} (hu : 1 ≤ u) (hn : n ≤ 2 ^ 2 ^ u)
    (hh : h ≤ 2 ^ u) (hu' : u ≤ h) :
    Extracts n (space u) (2 ^ h) (basic u h) (rate u) (loss h) := by
  have hq : 0 < 3 * (6*u) := by omega
  have hd : 2 ^ u * 2^(2*(2*u)) ≤ 2^(6*u) := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hl : h * (3*(6*u)+1)^(3*(6*u)) ≤ (3*(6*u))^(3*(6*u)) * (h*3) := by
    refine (Nat.mul_le_mul_left h (overlap_load _ hq)).trans (le_of_eq ?_)
    ring
  apply ext_mono (ext_good (by omega) hq hn hl hd)
  · have hh' : (h : ℝ) ≤ 2^u := by exact_mod_cast hh
    unfold rate
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity), two_mul u,pow_add,← mul_assoc,
      inv_mul_cancel₀ (by positivity),one_mul]
    exact hh'
  · unfold loss
    have hh' : (h : ℝ) ≤ 2^u := by exact_mod_cast hh
    refine (mul_le_mul_of_nonneg_right hh' (by positivity)).trans ?_
    rw [← pow_add, ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)

def action (N s B : ℕ) (r l v x : ℕ) : ℕ :=
  if tagFlag (2*N) r l then basic B (width B) v x
  else basic s (width B) (v % space s) x

lemma width_mono : Monotone width := by
  intro a b h
  unfold width
  gcongr

lemma rate_anti : Antitone rate := by
  intro a b h
  unfold rate
  gcongr
  norm_num

lemma make_plan {u s B n N : ℕ} (hu : 1 ≤ u) (hus : u ≤ s) (hsB : s ≤ B)
    (hn : n ≤ 2 ^ 2 ^ u) (hB : width B ≤ 2 ^ u) :
    Plan n (space B) (space s) (action N s B) (tagFlag (2*N)) (rate s) (rate B) (loss (width B)) := by
  have h (z : ℕ) (hz : u ≤ z) (hz' : z ≤ B) :
      Extracts n (space z) (space B) (basic z (width B)) (rate z) (loss (width B)) := by
    apply basic_ext (hu.trans hz)
    · exact hn.trans (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) hz))
    · exact hB.trans (Nat.pow_le_pow_right (by decide) hz)
    · unfold width
      nlinarith
  have hb := h B (hus.trans hsB) le_rfl
  have hs := pad_seed (h s hus hsB) (pow_dvd_pow 2 (width_mono hsB)) (by positivity)
  refine ⟨by unfold space; positivity, by unfold space; positivity, by unfold rate; positivity,
    by unfold loss; positivity, ?_,?_,?_,?_⟩
  · intro r l
    by_cases e : tagFlag (2*N) r l = true
    · simpa only [show action N s B r l = basic B (width B) by funext v x; simp [action,e]]
        using ext_mono hb (rate_anti hsB) le_rfl
    · rw [show action N s B r l = fun v => basic s (width B) (v % space s) by
        funext v x; simp [action,e]]
      exact hs
  · intro r l e
    rw [show action N s B r l = basic B (width B) by funext v x; simp [action,e]]
    exact hb
  · intro r l e v x
    simp [action,e]
  · intro r l v x
    unfold action
    split <;> exact basic_lim ..


def mult (m a : ℕ) := 4 * m * m * m * a + 1
def reserve (Q p a H : ℕ) := p^(3*a) * (Q^(3*a) * 2^(6*H))
def fund (Q a : ℕ) := Q * Q^(3*a)
def limit (m A M r : ℕ) := 32 * m^2 * (M * (2*A+2)^r + M + 1)
def tol (m : ℕ) := ((4 : ℝ) * m^2)⁻¹

lemma budget_le {A M : ℝ} (ha : 0 ≤ A) (hm : 0 ≤ M) (r : ℕ) :
    budget A M r ≤ M * (2*A+2)^r := by
  induction r with
  | zero => simp [budget,hm]
  | succ r ih =>
    rw [budget,pow_succ]
    have hu : M ≤ M * (2*A+2)^r :=
      le_mul_of_one_le_right hm (one_le_pow₀ (by linarith))
    nlinarith only [ih, mul_le_mul_of_nonneg_left ih ha,
      mul_le_mul_of_nonneg_left hu ha,show 0 ≤ M*(2*A+2)^r by positivity]

lemma final_est {m a A M r : ℕ} (hm : 0 < m) {δ : ℝ}
    (hd : 16 * (m : ℝ)^2 * (r+2) * mult m a * δ ≤ 1) :
    let L := limit m A M r
    let k := mult m a * L
    2 * ((r : ℝ) * δ * k + 2 * budget A M r + 2 * (δ*k+M)) ≤ tol m * L := by
  dsimp only
  have h := mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg (α := ℝ) (limit m A M r))
  have hb := budget_le (Nat.cast_nonneg (α := ℝ) A) (Nat.cast_nonneg (α := ℝ) M) r
  have hu : 32 * (m : ℝ)^2 * (budget A M r + M) ≤ limit m A M r := by
    unfold limit
    push_cast
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  unfold tol
  rw [inv_mul_eq_div, le_div_iff₀ (by positivity), Nat.cast_mul]
  linarith only [h,hu]

lemma leak_est (s a : ℕ) :
    (space s : ℝ) ^ (3 * a) * rate (s + width s * (3*a)) ≤ rate s := by
  unfold space rate
  push_cast
  rw [← pow_mul,pow_add,mul_inv, mul_left_comm,mul_inv_cancel₀ (by positivity),mul_one]

lemma bound_scale {m a N s R J : ℕ} (hm : m = 2^R) (ha : a = 2^J)
    (hs : 16 * (R+J+N+10) ≤ s) :
    16 * (m : ℝ)^2 * (((2*N)^2 : ℕ) + (2 : ℝ)) * mult m a * rate s ≤ 1 := by
  have h1 : (2*N)^2 + 2 ≤ 2^(2*N+4) := by
    have hu := Nat.lt_two_pow_self (n := N)
    rw [pow_add, two_mul N,pow_add]
    nlinarith
  have h2 : mult m a ≤ 2^(3*R+J+3) := by
    unfold mult
    rw [hm,ha,pow_add,pow_add, mul_comm 3 R, pow_mul]
    nlinarith [show 0 < ((2:ℕ)^R)^3 * 2^J by positivity]
  unfold rate
  rw [← div_eq_mul_inv,div_le_iff₀ (by positivity),one_mul]
  suffices 16 * m^2 * ((2*N)^2+2) * mult m a ≤ 2^s by exact_mod_cast this
  calc
    _ ≤ 16 * m^2 * 2^(2*N+4) * 2^(3*R+J+3) := by gcongr
    _ = 2^(4+R*2+(2*N+4)+(3*R+J+3)) := by
      rw [hm,← pow_mul,pow_add _ (4+R*2+(2*N+4)),pow_add _ (4+R*2),pow_add _ 4,
        show (2 : ℕ)^4 = 16 by decide]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

lemma make_config {m a N s u n R J : ℕ} (hm : m = 2^R) (ha : a = 2^J)
    (hs : 16 * (R+J+N+10) ≤ s) (hu : 1 ≤ u) (hus : u ≤ s)
    (hn : n ≤ 2 ^ 2 ^ u) (hN : (R+J)*(3*a) < N) (hN' : 4 ≤ N)
    (hB : width (s + width s * (3*a)) ≤ 2 ^ u) :
    let B := s + width s * (3*a)
    let Q := space B
    let p := space s
    let L := limit m (fund Q a) (reserve Q p a (width B)) ((2*N)^2)
    Config n m a N Q p (mult m a * L) L (action N s B)
      (rate s) (rate B) (loss (width B)) (tol m) := by
  let B := s + width s * (3*a)
  have hm' : 0 < m := by rw [hm]; positivity
  have hb : 0 < B := by unfold B; omega
  refine ⟨make_plan hu hus (by omega) hn hB,?_,
    ⟨R+J,by rw [hm,ha,pow_add],hN⟩,?_,leak_est s a,by unfold rate; positivity,
    by unfold tol; positivity,?_,?_⟩
  · unfold space
    exact Even.pow_of_ne_zero (by decide : Even (2:ℕ)) (by unfold width; positivity)
  · clear hN hs
    induction N, hN' using Nat.le_induction with
    | base => norm_num
    | succ n h ih => rw [pow_succ]; omega
  · unfold mult
    rw [add_mul,one_mul]
    exact Nat.lt_add_of_pos_right (by unfold limit; positivity)
  · have h := final_est (A := fund (space B) a)
      (M := reserve (space B) (space s) a (width B)) hm' (bound_scale hm ha hs)
    dsimp only at h ⊢
    simp only [fund,reserve,loss,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at h ⊢
    exact h


def rowBits (u : ℕ) := u^16
def badCap (u : ℕ) := 2^(u^8)
def countBits (z : ℕ) := 3 * (32*z) * 96
def batch (z : ℕ) := 2 ^ countBits z
def sample (z : ℕ) :=
  extFn (32*z) 96 (width (2^z)) (width (2^z) * (2^z)^2)
def sepN (z : ℕ) := (rowBits (2^z) + countBits z) * (3 * batch z) + 4
def shortSize (z : ℕ) := 2^z + 16 * (rowBits (2^z) + countBits z + sepN z + 10)
def longSize (z : ℕ) := shortSize z + width (shortSize z) * (3 * batch z)
def runs (z : ℕ) := (2 * sepN z)^2
def numRows (z : ℕ) := 2 ^ rowBits (2^z)
def cap (z : ℕ) := limit (numRows z) (fund (space (longSize z)) (batch z))
    (reserve (space (longSize z)) (space (shortSize z)) (batch z) (width (longSize z))) (runs z)
def block (z : ℕ) := mult (numRows z) (batch z) * cap z
def paint (z : ℕ) := matrix (action (sepN z) (shortSize z) (longSize z))
    (sample z) (basic (2^z) (width (longSize z))) (numRows z) (batch z) (sepN z)


lemma cap_est (u : ℕ) (hu : 8 ≤ u) : 8 * badCap u ^ 2 + badCap u ≤ 2 ^ rowBits u := by
  unfold rowBits badCap
  have h : 2 * u^8 + 4 ≤ u^16 := by
    have he := Nat.pow_le_pow_left hu 8
    rw [show 16 = 8 * 2 by rfl, pow_mul]
    nlinarith
  apply le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 2) h)
  rw [pow_add, mul_comm 2 (u^8),pow_mul]
  nlinarith [show 0 < (2 : ℕ)^(u^8) by positivity]

lemma sampler_est {z : ℕ} (hz : 3 ≤ z) :
    Escapes (space (2^z)) (numRows z) (batch z) (badCap (2^z))
      (fun i j => sample z j i) := by
  let u := 2^z
  have hu : 8 ≤ u := Nat.pow_le_pow_right (by decide : 0 < 2) hz
  have hw : width u ≤ u^5 := by
    unfold width
    have hu3 := Nat.pow_le_pow_left hu 3
    nlinarith only [Nat.mul_le_mul_right (u^2) hu3,show 0 ≤ u^2 by omega]
  have ht : rowBits u * 2^(2*(8*z)) ≤ 2^(32*z) := by
    unfold rowBits u
    rw [← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hl : width u * (96+1)^(3*(32*z)) ≤ 96^(3*(32*z)) * (width u*u^2) := by
    have hc := Nat.pow_le_pow_left (overlap_load 96 (by decide)) z
    rw [← pow_mul, mul_pow, ← pow_mul] at hc
    rw [show 3*(32*z) = 96*z by ring]
    have h3 : 3^z ≤ u^2 := by
      unfold u
      rw [← pow_mul, Nat.mul_comm, pow_mul]
      exact Nat.pow_le_pow_left (by decide) _
    exact (Nat.mul_le_mul_left _ (hc.trans (Nat.mul_le_mul_left _ h3))).trans (le_of_eq (by ring))
  have he := ext_good (by omega : 6 ≤ 32*z) (by decide : 0 < 96)
    (le_rfl : numRows z ≤ 2^rowBits u) hl ht
  apply escapes_of_extractor he
  · have h1 : 4 * width u ≤ 2^(8*z) := by
      rw [Nat.mul_comm 8 z,pow_mul]
      change _ ≤ u^8
      apply (Nat.mul_le_mul_left 4 hw).trans
      have he3 := Nat.pow_le_pow_left hu 3
      exact le_trans (Nat.mul_le_mul_right _ (le_trans (by decide) he3)) (by rw [← pow_add])
    rw [← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by norm_num), one_mul, mul_comm]
    exact_mod_cast h1
  · suffices 4 * (width u * (2^(width u*u^2) * 2^(8*z))) ≤ badCap u by exact_mod_cast this
    have h1 : width u ≤ 2^(5*z) := by
      rw [Nat.mul_comm 5 z,pow_mul]
      exact hw
    apply (Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right _ h1)).trans
    change 2^2 * (2^(5*z) * (2^(width u*u^2) * 2^(8*z))) ≤ 2^(u^8)
    simp only [← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    have hz' : z < u := Nat.lt_two_pow_self
    have hu' : 8^6 * u ≤ u^7 := by
      rw [pow_succ u 6]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hu 6)
    have h2 := Nat.mul_le_mul_right (u^2) hw
    have h3 := Nat.mul_le_mul_right (u^7) hu
    nlinarith only [h2,h3,hu',hu,hz']


lemma enough (z : ℕ) :
    16 * (2 : ℝ)^(6*width (longSize z)) ≤ block z := by
  suffices 16 * 2^(6*width (longSize z)) ≤ block z by exact_mod_cast this
  have h1 (m a Q p r h : ℕ) (hm : 0 < m) (hq : 0 < Q) (hp : 0 < p) :
      16 * 2^(6*h) ≤ mult m a * limit m (fund Q a) (reserve Q p a h) r := by
    have hM : 2^(6*h) ≤ reserve Q p a h := by
      unfold reserve
      exact le_trans (Nat.le_mul_of_pos_left _ (by positivity)) (Nat.le_mul_of_pos_left _ (by positivity))
    apply le_trans _ (Nat.le_mul_of_pos_left _ (by unfold mult; positivity))
    unfold limit
    apply Nat.mul_le_mul
    · exact le_trans (by decide : 16 ≤ 32) (Nat.le_mul_of_pos_right _ (by positivity))
    · omega
  exact h1 _ _ _ _ _ _ (by unfold numRows; positivity) (by unfold space; positivity)
    (by unfold space; positivity)

lemma paint_hits {z n : ℕ} (hz : 3 ≤ z) (hn : n ≤ 2 ^ 2 ^ 2 ^ z)
    (hB : width (longSize z) ≤ 2 ^ 2 ^ z)
    (avoid : ∀ N D : ℕ, 0 < D → D * (2 * N + 1) < 4 ^ N →
      ∃ q, 1 ≤ q ∧ q ≤ 2 * N ∧ ¬ q ∣ D) :
    hits (paint z) n (block z) := by
  have hu : 8 ≤ 2^z := Nat.pow_le_pow_right (by decide : 0 < 2) hz
  have hs : 2^z ≤ shortSize z := Nat.le_add_right _ _
  have hb : shortSize z ≤ longSize z := Nat.le_add_right _ _
  have hu' : 2^z ≤ width (longSize z) := by
    apply (hs.trans hb).trans
    unfold width
    nlinarith
  have hcfg := make_config (n := n) (s := shortSize z) (u := 2^z) (N := sepN z)
    (rfl : numRows z = 2 ^ rowBits (2^z)) (rfl : batch z = 2 ^ countBits z)
    (Nat.le_add_left _ _) (by omega) hs hn (by unfold sepN; omega) (by unfold sepN; omega) hB
  have hbasic := basic_ext (by omega) hn hB hu'
  refine build hcfg (avoid _) (d := badCap (2^z)) (by unfold badCap; exact Nat.one_le_pow _ _ (by decide))
    (cap_est _ hu) ?_ (sampler_est hz) hbasic ?_ (basic_lim _ _)
  · have hr : (0 : ℝ) < numRows z := by unfold numRows; positivity
    unfold tol
    rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by norm_num)]
    exact le_of_eq (by ring)
  · have hr : rate (2^z) ≤ 1 / 16 := by
      apply (rate_anti (show 4 ≤ 2^z by omega)).trans
      norm_num [rate]
    unfold loss
    nlinarith only [enough z, mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg (α := ℝ) (block z))]


/- 以 z 为三重对数尺度。Tiny 为 2^z 的多项式界，Small 的对数满足此界。 -/
def Tiny (f : ℕ → ℕ) : Prop := ∃ d : ℕ, ∀ᶠ z in atTop, f z ≤ 2^(d*z)
def Small (f : ℕ → ℕ) : Prop :=
  ∃ g, Tiny g ∧ ∀ᶠ z in atTop, f z ≤ 2^g z

variable {f g : ℕ → ℕ}

theorem Tiny.var : Tiny (fun z => z) :=
  ⟨1,Eventually.of_forall fun z => by simpa using (Nat.lt_two_pow_self (n := z)).le⟩

lemma Tiny.const (c : ℕ) : Tiny (fun _ => c) := by
  refine ⟨1,?_⟩
  filter_upwards [eventually_ge_atTop c] with z hz
  simpa using hz.trans (Nat.lt_two_pow_self (n := z)).le

lemma Tiny.exp : Tiny (fun z => 2^z) := ⟨1,Eventually.of_forall fun _ => by simp⟩

lemma Tiny.mul (hf : Tiny f) (hg : Tiny g) : Tiny fun z => f z * g z := by
  obtain ⟨d,h⟩ := hf
  obtain ⟨e,h'⟩ := hg
  refine ⟨d+e,?_⟩
  filter_upwards [h,h'] with z h₁ h₂
  simpa only [add_mul,pow_add] using Nat.mul_le_mul h₁ h₂

lemma addpow (i j : ℕ) : 2^i + 2^j ≤ (2 : ℕ)^(i+j+1) := by
  rw [pow_succ,mul_two]
  exact Nat.add_le_add (Nat.pow_le_pow_right (by decide) (by omega))
    (Nat.pow_le_pow_right (by decide) (by omega))

lemma Tiny.add (hf : Tiny f) (hg : Tiny g) : Tiny fun z => f z + g z := by
  obtain ⟨d,h⟩ := hf
  obtain ⟨e,h'⟩ := hg
  refine ⟨d+e+1,?_⟩
  filter_upwards [h,h',eventually_ge_atTop 1] with z h₁ h₂ hz
  refine ((Nat.add_le_add h₁ h₂).trans (addpow ..)).trans ?_
  rw [add_mul,add_mul,one_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

lemma Tiny.pow (hf : Tiny f) (k : ℕ) : Tiny fun z => (f z)^k := by
  induction k with
  | zero => simpa using Tiny.const 1
  | succ k ih => simpa only [pow_succ] using ih.mul hf

lemma Tiny.small (hf : Tiny f) : Small f :=
  ⟨f,hf,Eventually.of_forall fun z => (Nat.lt_two_pow_self).le⟩

lemma Tiny.pow2 (hf : Tiny f) : Small fun z => 2^f z :=
  ⟨f,hf,Eventually.of_forall fun _ => le_rfl⟩

lemma Small.add (hf : Small f) (hg : Small g) : Small fun z => f z + g z := by
  obtain ⟨i,hi,hi'⟩ := hf
  obtain ⟨j,hj,hj'⟩ := hg
  refine ⟨_,(hi.add hj).add (Tiny.const 1),?_⟩
  filter_upwards [hi',hj'] with z hz hz'
  exact (Nat.add_le_add hz hz').trans (addpow ..)

lemma Small.mul (hf : Small f) (hg : Small g) : Small fun z => f z * g z := by
  obtain ⟨i,hi,hi'⟩ := hf
  obtain ⟨j,hj,hj'⟩ := hg
  refine ⟨_,hi.add hj,?_⟩
  filter_upwards [hi',hj'] with z hz hz'
  exact (Nat.mul_le_mul hz hz').trans (pow_add ..).ge

lemma Small.pow (hf : Small f) (hg : Tiny g) : Small fun z => (f z)^(g z) := by
  obtain ⟨i,hi,hi'⟩ := hf
  refine ⟨_,hi.mul hg,?_⟩
  filter_upwards [hi'] with z hz
  exact (Nat.pow_le_pow_left hz _).trans (pow_mul ..).ge

lemma Tiny.scale (hf : Tiny f) : ∀ᶠ z in atTop, f z ≤ 2 ^ 2 ^ z := by
  obtain ⟨d,h⟩ := hf
  have ht : Tendsto (fun z : ℕ => (d : ℝ) * ((z : ℝ) ^ 1 / 2 ^ z)) atTop (nhds 0) := by
    simpa using (tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1:ℝ) < 2)).const_mul (d : ℝ)
  filter_upwards [h, ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1))] with z hz h'
  apply hz.trans
  apply Nat.pow_le_pow_right (by decide)
  rw [pow_one,← mul_div_assoc,div_lt_iff₀ (by positivity),one_mul] at h'
  exact_mod_cast h'.le

lemma Tiny.width' (h : Tiny f) : Tiny fun z => width (f z) :=
  ((Tiny.const 3).mul ((Tiny.const 6).mul h)).mul ((Tiny.const 3).mul ((Tiny.const 6).mul h))

lemma tiny_row : Tiny (fun z => rowBits (2^z)) := Tiny.exp.pow 16
lemma tiny_count : Tiny countBits := ((Tiny.const 3).mul ((Tiny.const 32).mul Tiny.var)).mul (Tiny.const 96)
lemma tiny_batch : Tiny batch := by
  refine ⟨3*32*96,Eventually.of_forall fun z => le_of_eq ?_⟩
  unfold batch countBits
  congr 1
  ring
lemma tiny_sep : Tiny sepN :=
  ((tiny_row.add tiny_count).mul ((Tiny.const 3).mul tiny_batch)).add (Tiny.const 4)
lemma tiny_runs : Tiny runs := ((Tiny.const 2).mul tiny_sep).pow 2
lemma tiny_short : Tiny shortSize :=
  Tiny.exp.add ((Tiny.const 16).mul (((tiny_row.add tiny_count).add tiny_sep).add (Tiny.const 10)))
lemma tiny_long : Tiny longSize :=
  tiny_short.add (tiny_short.width'.mul ((Tiny.const 3).mul tiny_batch))
lemma small_rows : Small numRows := tiny_row.pow2

lemma small_block : Small block := by
  have m := small_rows
  have a := tiny_batch
  have b := (Tiny.const 3).mul a
  have Q := tiny_long.width'.pow2
  have p := tiny_short.width'.pow2
  have M := (p.pow b).mul ((Q.pow b).mul ((Tiny.const 6).mul tiny_long.width').pow2)
  have A := Q.mul (Q.pow b)
  have D := (((((Tiny.const 4).small.mul m).mul m).mul m).mul a.small).add (Tiny.const 1).small
  exact D.mul (((Tiny.const 32).small.mul (m.pow (Tiny.const 2))).mul
    (((M.mul ((((Tiny.const 2).small.mul A).add (Tiny.const 2).small).pow tiny_runs)).add M).add
      (Tiny.const 1).small))


def scale (n : ℕ) := n.size.size.size

lemma tendsto_size : Tendsto Nat.size atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop (2^b)] with n hn
  exact (Nat.lt_size.mpr hn).le

lemma tendsto_scale : Tendsto scale atTop atTop :=
  tendsto_size.comp (tendsto_size.comp tendsto_size)

lemma scale_upper (n : ℕ) : n ≤ 2 ^ 2 ^ 2 ^ scale n := by
  refine (Nat.lt_size_self n).le.trans (Nat.pow_le_pow_right (by decide) ?_)
  exact (Nat.lt_size_self _).le.trans
    (Nat.pow_le_pow_right (by decide) (Nat.lt_size_self _).le)

lemma scale_lower {n : ℕ} (hn : 0 < n) : 2 ^ scale n ≤ 2 * n.size.size := by
  have h : 0 < scale n := Nat.size_pos.mpr (Nat.size_pos.mpr (Nat.size_pos.mpr hn))
  have e : 2^(scale n - 1) ≤ n.size.size := Nat.lt_size.mp (show scale n - 1 < scale n by omega)
  calc
    _ = 2 * 2^(scale n - 1) := by rw [← pow_succ',Nat.sub_add_cancel h]
    _ ≤ _ := Nat.mul_le_mul_left 2 e

lemma Small.fits (hf : Small f) : ∀ᶠ n in atTop, f (scale n) ≤ n := by
  obtain ⟨_,⟨d,hg⟩,hf'⟩ := hf
  have ht : Tendsto (fun z : ℕ => ((2*d+2 : ℕ) : ℝ) * ((z : ℝ)^1 / 2^z)) atTop (nhds 0) := by
    simpa using (tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1:ℝ) < 2)).const_mul
      ((2*d+2 : ℕ) : ℝ)
  filter_upwards [tendsto_scale.eventually hg,tendsto_scale.eventually hf',
    tendsto_scale.eventually (ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1))),
    eventually_ge_atTop 1] with n h₁ h₂ h₃ hn
  rw [pow_one,← mul_div_assoc,div_lt_iff₀ (by positivity),one_mul] at h₃
  have h4 : (2*d+2)*scale n < 2^scale n := by exact_mod_cast h₃
  have h5 := scale_lower hn
  have h6 : d * scale n + 1 < n.size.size := by
    have hpos : 0 < scale n := Nat.size_pos.mpr (Nat.size_pos.mpr (Nat.size_pos.mpr hn))
    rw [add_mul,mul_assoc] at h4
    omega
  have h7 := Nat.lt_size.mp h6
  rw [pow_succ] at h7
  have h8 := Nat.one_le_pow (d * scale n) 2 (by decide : 0 < (2:ℕ))
  exact h₂.trans (Nat.lt_size.mp (by omega))

lemma size_log : ∀ᶠ n : ℕ in atTop, (n.size : ℝ) ≤ 4 * log n := by
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hs := Nat.size_pos.mpr (show 0 < n by omega)
  have hp : 2 ^ (n.size - 1) ≤ n := Nat.lt_size.mp (by omega)
  have he : ((n.size - 1 : ℕ) : ℝ) * log 2 ≤ log n := by
    rw [← log_pow]
    exact log_le_log (by positivity) (by exact_mod_cast hp)
  rw [Nat.cast_sub (by omega), Nat.cast_one] at he
  have h2 : log 2 ≤ log n := log_le_log (by norm_num) (by exact_mod_cast hn)
  nlinarith [log_two_gt_d9, Nat.cast_nonneg (α := ℝ) n.size]

lemma scale_log : ∀ᶠ n : ℕ in atTop, (2 : ℝ) ^ scale n ≤ log (log n) ^ 2 := by
  have hlog : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hloglog : Tendsto (fun n : ℕ => log (log n)) atTop atTop :=
    tendsto_log_atTop.comp hlog
  filter_upwards [eventually_ge_atTop 2, size_log, tendsto_size.eventually size_log,
    hloglog.eventually_ge_atTop 32] with n hn h₁ h₂ h₃
  have h4 : (2 : ℝ)^scale n ≤ 2 * (n.size.size : ℝ) := by exact_mod_cast scale_lower (by omega : 0 < n)
  have h5 : 0 < (n.size : ℝ) := by exact_mod_cast Nat.size_pos.mpr (show 0 < n by omega)
  have h6 := log_le_log h5 h₁
  have h7 : 0 < log n := log_pos (by exact_mod_cast (show 1 < n by omega))
  rw [log_mul (by norm_num) h7.ne'] at h6
  change 32 ≤ log (log (n : ℝ)) at h₃
  nlinarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)]

lemma Small.threshold (hf : Small f) :
    ∃ C > (0 : ℝ), ∀ᶠ n : ℕ in atTop, f (scale n) ≤ ⌈(2:ℝ) ^ (log (log n)) ^ C⌉₊ := by
  obtain ⟨g,⟨d,hg⟩,hf'⟩ := hf
  have hlog : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hloglog : Tendsto (fun n : ℕ => log (log n)) atTop atTop :=
    tendsto_log_atTop.comp hlog
  refine ⟨((2*d+1 : ℕ) : ℝ),by positivity,?_⟩
  filter_upwards [tendsto_scale.eventually hg,tendsto_scale.eventually hf',scale_log,
    hloglog.eventually_ge_atTop 1] with n h₁ h₂ h₃ h₄
  apply h₂.trans
  apply (Nat.cast_le (α := ℝ)).mp
  refine le_trans ?_ (Nat.le_ceil _)
  push_cast only [Nat.cast_pow,Nat.cast_ofNat]
  rw [← Real.rpow_natCast,Real.rpow_natCast (log (log n))]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have hg' : (g (scale n) : ℝ) ≤ 2 ^ (d * scale n) := by exact_mod_cast h₁
  rw [Nat.mul_comm,pow_mul] at hg'
  apply hg'.trans
  rw [pow_succ,pow_mul]
  exact (pow_le_pow_left₀ (by positivity) h₃ d).trans
    (le_mul_of_one_le_right (by positivity) h₄)


end
end Cohen

open Filter ComplexityTheory Erdos78Arith1 Erdos78Arith BitstringEncoding Finset
namespace CohenPT

structure Raw where
  val : List Bool

instance : BitstringEncoding Raw where
  encode w := w.val
  decode v := some ⟨v⟩
  decode_encode _ := rfl

variable {A B C X : Type} [BitstringEncoding A] [BitstringEncoding B] [BitstringEncoding C]

lemma raw_pt : IsPolyTime (fun x : A => Raw.mk (bitEncode x)) := by
  refine Erdos78Prim2.polyTime_of_phi _ (fun b => b.toList) true ?_
  intro x
  change bitEncode x = Erdos78Prim2.phi _ _ (bitEncode x)
  cases bitEncode x <;> rfl

lemma tail_pt : IsPolyTime (fun x : Raw => Raw.mk x.val.tail) := by
  refine Erdos78Prim2.polyTime_of_phi _ (fun _ => []) true ?_
  intro x
  rfl

lemma nonempty_pt : IsPolyTime (fun x : Raw => !x.val.isEmpty) := by
  refine Erdos78Prim2.polyTime_of_phi _ (fun b => [b.isSome]) false ?_
  rintro ⟨_ | ⟨_,_⟩⟩ <;> rfl

lemma length_pt : IsPolyTime (fun x : A => len x) := by
  let c (z : Raw × ℕ) := !z.1.val.isEmpty
  let d (z : Raw × ℕ) := (Raw.mk z.1.val.tail,z.2+1)
  let m (z : Raw × ℕ) := z.1.val.length
  have hc : IsPolyTime c := PT.comp (g := fun x : Raw => !x.val.isEmpty) nonempty_pt PT.fst
  have hd : IsPolyTime d := PT.pair
    (PT.comp (g := fun x : Raw => Raw.mk x.val.tail) tail_pt PT.fst)
    (PT.comp (g := fun n : ℕ => n + 1) succ_pt PT.snd)
  have hm : ∀ z, c z = true → m (d z) < m z := by
    rintro ⟨⟨_ | ⟨_,_⟩⟩,k⟩ <;> simp [c,m,d]
  have hl (r : Raw) : len r = r.val.length := rfl
  have hp := loopW c d hc hd m 1 hm
    (by rintro ⟨v,k⟩; simp only [m,len_pair,hl]; omega)
    (by
      rintro ⟨v,k⟩ _
      have := size_le_succ (show k+1 ≤ 2*k+1 by omega)
      simp only [d,len_pair,hl,len_nat,List.length_tail]
      omega)
  have spec (z : Raw × ℕ) : (W c d m z).2 = m z + z.2 := by
    refine W_induction hm (motive := fun z => (W c d m z).2 = m z + z.2) ?_ z
    intro a ih
    rw [W_unfold hm]
    by_cases h : c a = true
    · rw [if_pos h,ih h]
      have := hm a h
      simp only [d,m,List.length_tail] at *
      omega
    · rw [if_neg h]
      have e : a.1.val = [] := by simpa [c] using h
      simp [m,e]
  refine of_eq (PT.comp PT.snd (PT.comp hp (PT.pair raw_pt (PT.const 0)))) ?_
  intro x
  exact (spec _).trans (Nat.add_zero _)

lemma len_list (s : List Bool) : len s = 3*s.length := by
  change (((s.map bitEncode).map delimit).flatten).length = 3 * s.length
  induction s with
  | nil => rfl
  | cons b s ih =>
    simp only [List.map_cons,List.flatten_cons,List.length_append,List.length_cons]
    rw [ih,show (delimit (bitEncode b)).length = 3 from rfl]
    omega

lemma unary_pt : IsPolyTime (fun x : List Bool => x.length) := by
  refine of_eq (PT.comp arithFacts.div (PT.pair length_pt (PT.const 3))) ?_
  intro x
  simp [len_list]

/-- 在参数化输入上实现函数。只使用所给类型原有的二进制编码。 -/
def Runs (e : X → A) (f : X → B) : Prop := ∃ g : A → B, IsPolyTime g ∧ ∀ x, g (e x) = f x

variable {e : X → A}

namespace Runs

theorem self (e : X → A) : Runs e e := ⟨_,PT.id',fun _ => rfl⟩

theorem const (c : B) : Runs e (fun _ => c) := ⟨_,PT.const c,fun _ => rfl⟩

theorem comp {f : X → B} (h : Runs e f) {g : B → C} (hg : IsPolyTime g) :
    Runs e (fun x => g (f x)) := by
  obtain ⟨p,hp,he⟩ := h
  exact ⟨_,PT.comp hg hp,fun x => congrArg g (he x)⟩

theorem pair {f : X → B} {g : X → C} (h : Runs e f) (k : Runs e g) :
    Runs e (fun x => (f x,g x)) := by
  obtain ⟨p,hp,he⟩ := h
  obtain ⟨q,hq,hf⟩ := k
  exact ⟨_,PT.pair hp hq,fun x => Prod.ext (he x) (hf x)⟩

theorem eqv {f g : X → B} (h : Runs e f) (hg : ∀ x, f x = g x) : Runs e g := by
  rw [← funext hg]; exact h

theorem branch {b : X → Bool} {f g : X → B} (hb : Runs e b) (hf : Runs e f) (hg : Runs e g) :
    Runs e (fun x => if b x then f x else g x) := by
  obtain ⟨p,hp,h₁⟩ := hb
  obtain ⟨q,hq,h₂⟩ := hf
  obtain ⟨r,hr,h₃⟩ := hg
  refine ⟨_,PT.ite hp hq hr,?_⟩
  intro x
  simp only [h₁,h₂,h₃]

variable {f g : X → ℕ}
theorem add (hf : Runs e f) (hg : Runs e g) : Runs e (fun x => f x + g x) :=
  (hf.pair hg).comp arithFacts.add

theorem sub (hf : Runs e f) (hg : Runs e g) : Runs e (fun x => f x - g x) :=
  (hf.pair hg).comp arithFacts.sub

theorem mul (hf : Runs e f) (hg : Runs e g) : Runs e (fun x => f x * g x) :=
  (hf.pair hg).comp arithFacts.mul

theorem div (hf : Runs e f) (hg : Runs e g) : Runs e (fun x => f x / g x) :=
  (hf.pair hg).comp arithFacts.div

theorem mod (hf : Runs e f) (hg : Runs e g) : Runs e (fun x => f x % g x) :=
  (hf.pair hg).comp arithFacts.mod

theorem lt (hf : Runs e f) (hg : Runs e g) : Runs e (fun x => decide (f x < g x)) :=
  (hf.pair hg).comp arithFacts.lt

theorem eq (hf : Runs e f) (hg : Runs e g) : Runs e (fun x => decide (f x = g x)) :=
  (hf.pair hg).comp arithFacts.eq

theorem bit (hf : Runs e f) (hg : Runs e g) : Runs e (fun x => (f x).testBit (g x)) :=
  (hf.pair hg).comp arithFacts.testBit

theorem size (hf : Runs e f) : Runs e (fun x => (f x).size) := hf.comp size_pt

theorem pow_const (hf : Runs e f) (k : ℕ) : Runs e (fun x => f x ^ k) := by
  induction k with
  | zero => simpa using const (e := e) (1 : ℕ)
  | succ k ih => simpa only [pow_succ] using ih.mul hf

theorem bin (g : Bool → Bool → Bool) {u v : X → Bool} (h : Runs e u) (k : Runs e v) :
    Runs e (fun x => g (u x) (v x)) :=
  (h.pair k).comp (bool2 g PT.fst PT.snd)

theorem notB {b : X → Bool} (h : Runs e b) : Runs e (fun x => !b x) :=
  h.comp (bool1 _ PT.id')

theorem num {b : X → Bool} (h : Runs e b) : Runs e (fun x => (b x).toNat) := by
  refine (h.branch (const 1) (const 0)).eqv ?_
  intro x
  cases b x <;> rfl

end Runs


/- 寄存器依次保存原输入、迭代次数和当前值。限制当前值的位数，
   使循环在所有输入上都满足多项式时间界。 -/
abbrev State (A : Type) := A × ℕ × ℕ
def bound (l : ℕ) := (l+1)^2+2

def step (F : State A → ℕ) (s : State A) : State A :=
  (s.1, s.2.1 + 1, F s % 2 ^ bound (len s.1))

lemma get_bound : IsPolyTime (fun x : A => bound (len x)) := by
  have h : IsPolyTime (fun x : A => len x + 1) := PT.comp succ_pt length_pt
  have h' := PT.comp arithFacts.mul (PT.pair h h)
  have b := PT.comp arithFacts.add (PT.pair h' (PT.const 2))
  simpa only [bound,sq] using b

lemma step_pt {F : State A → ℕ} (hf : IsPolyTime F) : IsPolyTime (step F) :=
  PT.pair PT.fst (PT.pair (PT.comp succ_pt (PT.comp PT.fst PT.snd))
    (PT.comp arithFacts.lowBits (PT.pair hf (PT.comp get_bound PT.fst))))

lemma walk (F : State A → ℕ) (x : State A) (i : ℕ) :
    ((step F)^[i] x).1 = x.1 ∧ ((step F)^[i] x).2.1 = x.2.1 + i ∧
    len ((step F)^[i] x).2.2 ≤ len x.2.2 + bound (len x.1) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    simp only [step,ih.1,ih.2.1,true_and,Nat.add_assoc]
    apply le_trans _ (Nat.le_add_left ..)
    rw [len_nat,Nat.size_le]
    exact Nat.mod_lt _ (by positivity)

lemma iter_pt (L : A → ℕ) (hL : IsPolyTime L) (F : State A → ℕ) (hf : IsPolyTime F) :
    IsPolyTime (fun s : State A => (step F)^[min (L s.1) (len s.1) - s.2.1] s) := by
  let b x := min (L x) (len x)
  let c (s : State A) := decide (s.2.1 < b s.1)
  have hb : IsPolyTime b := by
    let h := PT.comp arithFacts.lt (PT.pair hL length_pt)
    exact of_eq (PT.ite h hL length_pt) (fun a => by
      simp only [b,decide_eq_true_eq]; split <;> omega)
  have hc : IsPolyTime c :=
    PT.comp arithFacts.lt (PT.pair (PT.comp PT.fst PT.snd) (PT.comp hb PT.fst))
  refine PT.loop c (step F) hc (step_pt hf) Polynomial.X
    (Polynomial.C 8 * (Polynomial.X + 2)^2) _ ?_
  intro x
  have hl : len x.1 ≤ len x := by
    rw [show len x = 2 * len x.1 + 1 + len x.2 from len_pair ..]
    omega
  have h1 : b x.1 ≤ len x.1 := min_le_right ..
  refine ⟨b x.1 - x.2.1, ?_, ?_, ?_, ?_,rfl⟩
  · rw [Polynomial.eval_X]
    exact le_trans (Nat.sub_le _ _) (h1.trans hl)
  · intro i hi
    obtain ⟨hfst,hidx,hval⟩ := walk F x i
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_ofNat]
    change len ((step F)^[i] x) ≤ 8 * (len x + 2)^2
    let y := (step F)^[i] x
    have hlen (s : State A) :
        len s = 2 * len s.1 + 1 + (2 * Nat.size s.2.1 + 1 + len s.2.2) := by
      rcases s with ⟨u,v,w⟩
      simp only [len_pair,len_nat]
    have hidx' : Nat.size (x.2.1+i) ≤ Nat.size x.2.1 + i := by
      clear hi hfst hidx hval y
      induction i with
      | zero => simp
      | succ i ih =>
        have he := size_le_succ (show x.2.1+i+1 ≤ 2*(x.2.1+i)+1 by omega)
        change Nat.size (x.2.1+i+1) ≤ Nat.size x.2.1 + i + 1
        omega
    have ha : i ≤ len x := by omega
    have hh := hlen x
    rw [hlen,hfst,hidx]
    have hh' : bound (len x.1) ≤ (len x+1)^2+2 := by unfold bound; gcongr
    have hx : 2*len x.1 + 1 + (2*(x.2.1+i).size + 1 + len ((step F)^[i] x).2.2) ≤
        3*len x + ((len x+1)^2+2) := by omega
    exact hx.trans (by nlinarith)
  · intro i hi
    have h := walk F x i
    simp only [c,h.1,h.2.1,decide_eq_true_eq]
    omega
  · have h := walk F x (b x.1 - x.2.1)
    simp only [c,h.1,h.2.1,decide_eq_false_iff_not]
    omega

abbrev Domain (N : X → ℕ) := Σ x, Fin (N x)
def extend (e : X → A) (N : X → ℕ) (f : X → ℕ → ℕ) (t : Domain N) : State A :=
  (e t.1, t.2.val, f t.1 t.2.val)

variable {N : X → ℕ} {F : X → ℕ → ℕ}

lemma Runs.up {f : X → B} (h : Runs e f) (N : X → ℕ) (F : X → ℕ → ℕ) :
    Runs (extend e N F) (fun t => f t.1) := by
  obtain ⟨p,hp,he⟩ := h
  exact ⟨_,PT.comp hp PT.fst,fun t => he _⟩

lemma axis : Runs (extend e N F) (fun t => t.2.val) := ⟨_,PT.comp PT.fst PT.snd,fun _ => rfl⟩
lemma acc : Runs (extend e N F) (fun t => F t.1 t.2.val) := ⟨_,PT.comp PT.snd PT.snd,fun _ => rfl⟩

lemma extlen (e : X → A) (N : X → ℕ) (F : X → ℕ → ℕ) (t : Domain N) :
    len (e t.1) ≤ len (extend e N F t) := by
  simp only [extend,len_pair]
  omega

lemma Runs.loop {f : X → ℕ → ℕ} (hN : Runs e N) (h : ∀ x, N x ≤ len (e x))
    (h0 : Runs e (fun x => f x 0))
    (hs : Runs (extend e N f) (fun t => f t.1 (t.2.val+1)))
    (hb : ∀ x i, i < N x → f x (i+1) < 2^bound (len (e x))) :
    Runs e (fun x => f x (N x)) := by
  obtain ⟨l,hl,hL⟩ := hN
  obtain ⟨a,ha,hh⟩ := h0
  obtain ⟨p,hp,he⟩ := hs
  have hi := PT.comp (iter_pt l hl p hp) (PT.pair PT.id' (PT.pair (PT.const 0) ha))
  refine ⟨_,PT.comp PT.snd (PT.comp PT.snd hi),?_⟩
  intro x
  have key (i : ℕ) (hi : i ≤ N x) :
      (step p)^[i] (e x,0,a (e x)) = (e x,i,f x i) := by
    induction i with
    | zero => simp [hh]
    | succ i ih =>
      rw [Function.iterate_succ_apply',ih (by omega)]
      have eq : p (e x,i,f x i) = f x (i+1) := he ⟨x,i,hi⟩
      simp only [step,eq,Nat.mod_eq_of_lt (hb x i hi)]
  change ((step p)^[min (l (e x)) (len (e x)) - 0] (e x,0,a (e x))).2.2 = f x (N x)
  rw [hL,min_eq_left (h x),Nat.sub_zero,key _ le_rfl]


def index (e : X → A) (N : X → ℕ) (t : Domain N) := (e t.1,t.2.val)
lemma Runs.weaken {f : X → B} (h : Runs e f) (N : X → ℕ) :
    Runs (index e N) (fun t => f t.1) := by
  obtain ⟨p,hp,he⟩ := h
  exact ⟨_,PT.comp hp PT.fst,fun t => he _⟩

lemma ix : Runs (index e N) (fun t => t.2.val) := ⟨_,PT.snd,fun _ => rfl⟩

lemma indlen (e : X → A) (N : X → ℕ) (t : Domain N) :
    len (e t.1) ≤ len (index e N t) := by
  simp only [index,len_pair]
  omega

lemma Runs.extendIndex {f : Domain N → B} (h : Runs (index e N) f) (F : X → ℕ → ℕ) :
    Runs (extend e N F) f := by
  obtain ⟨p,hp,he⟩ := h
  exact ⟨_,PT.comp hp (PT.pair PT.fst (PT.comp PT.fst PT.snd)),fun t => he _⟩

lemma bound_large (n : ℕ) : n^2 + 2*n + 2 ≤ bound n := by unfold bound; nlinarith

lemma bound_two (n : ℕ) : 2^(2*n) < 2^bound n := by
  exact Nat.pow_lt_pow_right (by decide) (by have := bound_large n; omega)

lemma bound_self (n : ℕ) : n < 2^bound n :=
  (Nat.lt_two_pow_self (n := n)).trans_le (Nat.pow_le_pow_right (by decide)
    (by have := bound_large n; omega))

lemma Runs.pow {a : X → ℕ} (ha : Runs e a) (hn : Runs e N)
    (h : ∀ x, N x ≤ len (e x)) (h' : ∀ x, a x ≤ 2^len (e x)) :
    Runs e (fun x => a x ^ N x) := by
  apply Runs.loop (f := fun x i => a x ^ i) hn h
  · simp only [pow_zero]; exact const _
  · simp only [pow_succ]
    exact (acc (F := fun x i => a x ^ i)).mul (ha.up _ _)
  · intro x i hi
    apply lt_of_le_of_lt (Nat.pow_le_pow_left (h' x) (i+1))
    rw [← pow_mul]
    apply Nat.pow_lt_pow_right (by decide)
    have he := Nat.mul_le_mul_left (len (e x)) (show i+1 ≤ len (e x) by have := h x; omega)
    have := bound_large (len (e x))
    rw [sq] at this
    omega

lemma Runs.two (hn : Runs e N) (h : ∀ x, N x ≤ len (e x)) (hp : ∀ x, 0 < len (e x)) :
    Runs e (fun x => 2^N x) :=
  (Runs.const 2).pow hn h (fun x => Nat.pow_le_pow_right (by decide : 0 < 2) (hp x))

lemma Runs.sum (hn : Runs e N) (h : ∀ x, N x ≤ len (e x))
    {g : X → ℕ → ℕ} (hg : Runs (index e N) (fun t => g t.1 t.2.val))
    (hb : ∀ x i, i < N x → g x i ≤ 2^len (e x)) :
    Runs e (fun x => ∑ i ∈ range (N x), g x i) := by
  let f (x : X) (j : ℕ) := ∑ i ∈ range j, g x i
  apply Runs.loop (f := f) hn h
  · simpa [f] using const (e := e) (0:ℕ)
  · refine ((acc (F := f)).add (hg.extendIndex f)).eqv ?_
    intro t
    exact (sum_range_succ _ _).symm
  · intro x i hi
    have h' := h x
    calc
      _ ≤ ∑ _j ∈ range (i+1), 2^len (e x) :=
        sum_le_sum (fun j hj => hb x j (by have := mem_range.mp hj; omega))
      _ = (i+1) * 2^len (e x) := by simp
      _ ≤ 2^len (e x) * 2^len (e x) :=
        Nat.mul_le_mul_right _ (by have := Nat.lt_two_pow_self (n := len (e x)); omega)
      _ < _ := by rw [← pow_add,← two_mul]; exact bound_two _

lemma Runs.count (hn : Runs e N) (h : ∀ x, N x ≤ len (e x))
    {g : X → ℕ → Prop} [∀ x, DecidablePred (g x)]
    (hg : Runs (index e N) (fun t => decide (g t.1 t.2.val))) :
    Runs e (fun x => ((range (N x)).filter (g x)).card) := by
  refine (Runs.sum (g := fun x i => (decide (g x i)).toNat) hn h hg.num ?_).eqv ?_
  · intro x i _
    exact (Bool.toNat_le _).trans (Nat.one_le_pow _ _ (by decide))
  · intro x
    rw [card_filter]
    apply sum_congr rfl
    intro i _
    by_cases hh : g x i <;> simp [hh]

lemma Runs.all (hn : Runs e N) (h : ∀ x, N x ≤ len (e x))
    {g : X → ℕ → Prop} [∀ x, DecidablePred (g x)]
    (hg : Runs (index e N) (fun t => decide (g t.1 t.2.val))) :
    Runs e (fun x => decide (∀ i ∈ range (N x), g x i)) := by
  refine ((hn.count h hg).eq hn).eqv ?_
  intro x
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  have hh := card_filter_eq_iff (s := range (N x)) (p := g x)
  simpa using hh

lemma Runs.find (hn : Runs e N) (h : ∀ x, N x ≤ len (e x))
    {v : X → ℕ} (hv : ∀ x, v x ≤ N x) {g : X → ℕ → Prop} [∀ x, DecidablePred (g x)]
    (hg : Runs (index e N) (fun t => decide (g t.1 t.2.val)))
    (hmin : ∀ x i, i < N x → i ≤ v x → (g x i ↔ v x = i)) : Runs e v := by
  let f (x : X) (j : ℕ) := min (v x) j
  suffices Runs e (fun x => f x (N x)) from this.eqv (fun x => min_eq_left (hv x))
  apply Runs.loop (f := f) hn h
  · simpa [f] using const (e := e) (0:ℕ)
  · have a := acc (e := e) (N := N) (F := f)
    have b := axis (e := e) (N := N) (F := f)
    refine ((a.lt b).branch a ((hg.extendIndex f).branch a (b.add (const 1)))).eqv ?_
    rintro ⟨x,i⟩
    simp only [f,decide_eq_true_eq]
    by_cases hi : i.val ≤ v x
    · simp only [hmin _ _ i.isLt hi]
      split_ifs <;> omega
    · split_ifs <;> omega
  · intro x i hi
    exact lt_of_le_of_lt ((min_le_left _ _).trans ((hv x).trans (h x))) (bound_self _)


namespace Runs
variable {u v : X → ℕ}

lemma prime (h : Runs e u) (hb : ∀ x, u x ≤ len (e x)) :
    Runs e (fun x => decide (u x).Prime) := by
  let g (x : X) (i : ℕ) := (u x % i ≠ 0 ∨ i = 1)
  have hg : Runs (index e u) (fun t => decide (g t.1 t.2)) := by
    have j := ix (N := u) (e := e)
    refine (bin Bool.or ((((h.weaken u).mod j).eq (const 0)).notB) (j.eq (const 1))).eqv ?_
    intro t
    simp [g]
  refine (bin Bool.and ((const 1).lt h) (Runs.all (g := g) h hb hg)).eqv ?_
  intro x
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,decide_eq_true_eq, Nat.prime_def_lt, mem_range,g]
  simp only [Nat.dvd_iff_mod_eq_zero,imp_iff_not_or]
  grind

lemma nthPrime (h : Runs e u) (hN : Runs e N) (hb : ∀ x, N x ≤ len (e x))
    (hu : ∀ x, Nat.nth Nat.Prime (u x) ≤ N x) :
    Runs e (fun x => Nat.nth Nat.Prime (u x)) := by
  let g (x : X) (j : ℕ) := j.Prime ∧ Nat.count Nat.Prime j = u x
  apply hN.find (g := g) hb hu
  · have j := ix (N := N) (e := e)
    have hj (t : Domain N) : t.2.val ≤ len (index e N t) :=
      t.2.isLt.le.trans ((hb t.1).trans (indlen _ _ _))
    have hp := j.prime hj
    have c := j.count (g := fun _ i => i.Prime) hj
      (ix.prime fun t => t.2.isLt.le.trans ((hj t.1).trans (indlen _ _ _)))
    refine (bin Bool.and hp (c.eq (h.weaken N))).eqv ?_
    intro x
    simp [g,Nat.count_eq_card_filter_range]
  · intro x i _ _
    constructor
    · rintro ⟨pi,hi⟩
      rw [← hi,Nat.nth_count pi]
    · intro eq
      subst i
      exact ⟨Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _,
        Nat.primeCounting'_nth_eq _⟩

lemma even (h : Runs e u) : Runs e (fun x => decide (Even (u x))) := by
  refine ((h.mod (const 2)).eq (const 0)).eqv ?_
  intro x
  simp [Nat.even_iff]

lemma parity (h : Runs e u) (hb : ∀ x, u x ≤ len (e x))
    {g : X → ℕ → Bool} (hg : Runs (index e u) (fun t => g t.1 t.2)) :
    Runs e (fun x => decide (Even ((univ.filter fun i : Fin (u x) => g x i = false).card))) := by
  have p : Runs (index e u) (fun t => decide (g t.1 t.2.val = false)) :=
    hg.notB.eqv (by intro t; simp)
  refine ((h.count (g := fun x i => g x i = false) hb p).even).eqv ?_
  intro x
  rw [card_filter,← Fin.sum_univ_eq_sum_range,card_filter]

lemma takeBits (h : Runs e u) (hb : ∀ x, u x ≤ len (e x))
    {g : X → ℕ → Bool} (hg : Runs (index e u) (fun t => g t.1 t.2)) :
    Runs e (fun x => Nat.ofBits (fun i : Fin (u x) => g x i)) := by
  let f (x : X) (i : ℕ) := (g x i).toNat * (2^i)
  have h2 : Runs (index e u) (fun t => 2^t.2.val) :=
    ix.two (fun t => t.2.isLt.le.trans ((hb _).trans (indlen _ _ _)))
      (by intro t; simp only [index,len_pair]; omega)
  refine (h.sum (g := f) hb (hg.num.mul h2) ?_).eqv ?_
  · intro x i hi
    unfold f
    cases g x i <;> simp
    exact Nat.pow_le_pow_right (by decide) (hi.le.trans (hb _))
  · intro x
    unfold f
    rw [← Fin.sum_univ_eq_sum_range]
    suffices ∀ (n : ℕ) (b : Fin n → Bool),
        (∑ i, (b i).toNat * 2^i.val) = Nat.ofBits b from this _ _
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro b
      rw [Fin.sum_univ_succ,Nat.ofBits_succ,← ih]
      simp only [Fin.val_zero,Fin.val_succ, pow_zero,mul_one,Function.comp_apply,
        pow_succ',mul_left_comm _ 2, ← mul_sum, add_comm]

end Runs


open Cohen
noncomputable section

variable {w q m b u v i j l y z : X → ℕ}

lemma Runs.entryRun (hw : Runs e w) (hq : Runs e q) (hu : Runs e u)
    (hi : Runs e i) (hj : Runs e j)
    (hb : ∀ x, i x * w x + j x ≤ len (e x)) (hq' : ∀ x, q x ≤ len (e x)) :
    Runs e (fun x => entry (w x) (q x) (u x) (i x) (j x)) :=
  (hu.div (hq.pow ((hi.mul hw).add hj) hb
    (fun x => (hq' x).trans (Nat.lt_two_pow_self.le)))).mod hq

lemma Runs.loadRun (hw : Runs e w) (hq : Runs e q) (hu : Runs e u) (hi : Runs e i)
    (hwb : ∀ x, w x ≤ len (e x)) (hqb : ∀ x, q x ≤ len (e x))
    (hib : ∀ x, i x ≤ len (e x)) (hc : ∀ x, (i x+1)*w x ≤ len (e x)) :
    Runs e (fun x => loadNum (w x) (q x) (u x) (i x)) := by
  let P (x : X) (j k : ℕ) := entry (w x) (q x) (u x) (i x) k = entry (w x) (q x) (u x) j k
  let c x j := ((range (w x)).filter (P x j)).card
  have hb (t : Domain i) : w t.1 ≤ len (index e i t) := (hwb _).trans (indlen _ _ _)
  have hcount : Runs (index e i) (fun t => c t.1 t.2) := by
    apply Runs.count (g := fun t k => P t.1 t.2 k) (hw.weaken i) hb
    let M : Domain i → ℕ := fun t => w t.1
    let a := index (index e i) M
    have hbound (t : Domain M) : i t.1.1 * w t.1.1 + t.2.val ≤ len (a t) := by
      apply le_trans _ ((hc _).trans ((indlen e i t.1).trans (indlen _ _ _)))
      rw [Nat.succ_mul]
      exact Nat.add_le_add_left t.2.isLt.le _
    have hq₀ (t : Domain M) : q t.1.1 ≤ len (a t) :=
      (hqb _).trans ((indlen _ _ _).trans (indlen _ _ _))
    have hw' := (hw.weaken i).weaken M
    have hq' := (hq.weaken i).weaken M
    have hu' := (hu.weaken i).weaken M
    exact (hw'.entryRun hq' hu' ((hi.weaken i).weaken M) ix hbound hq₀).eq
      (hw'.entryRun hq' hu' ((ix (e := e) (N := i)).weaken M) ix
        (fun t => le_trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ t.1.2.isLt.le) _) (hbound t)) hq₀)
  have boundc (x : X) (j : ℕ) : c x j ≤ len (e x) :=
    (card_filter_le _ _).trans ((card_range _).le.trans (hwb x))
  exact hi.sum (g := fun x j => 2^c x j) hib
    (hcount.two (fun t => (boundc _ _).trans (indlen _ _ _))
      (fun t => by simp only [index,len_pair]; omega))
    (fun _ _ _ => Nat.pow_le_pow_right (by decide) (boundc _ _))

lemma Runs.table (hw : Runs e w) (hq : Runs e q) (hm : Runs e m) (hl : Runs e l)
    (hwb : ∀ x, w x ≤ len (e x)) (hqb : ∀ x, q x ≤ len (e x))
    (hmb : ∀ x, m x ≤ len (e x)) (hb : ∀ x, m x * w x ≤ len (e x))
    (ht : ∀ x, q x ^ (m x * w x) ≤ len (e x)) :
    Runs e (fun x => findTable (w x) (q x) (m x) (l x)) := by
  let T x := q x ^ (m x*w x)
  have hT : Runs e T := hq.pow (hm.mul hw) hb (fun x => (hqb _).trans Nat.lt_two_pow_self.le)
  let V x u := valid (w x) (q x) (m x) (l x) u
  have ex (x : X) : ∃ h, h = T x ∨ V x h := ⟨_,Or.inl rfl⟩
  have hk (x : X) : findTable (w x) (q x) (m x) (l x) ≤ T x := Nat.find_min' (ex x) (Or.inl rfl)
  apply hT.find (g := V) ht hk
  · apply Runs.all (g := fun t j => loadNum (w t.1) (q t.1) t.2 j ≤ l t.1)
      (hm.weaken T) (fun t => (hmb _).trans (indlen _ _ _))
    let M : Domain T → ℕ := fun t => m t.1
    have B (t : Domain M) : len (e t.1.1) ≤ len (index (index e T) M t) :=
      (indlen _ _ _).trans (indlen _ _ _)
    have c := ((hw.weaken T).weaken M).loadRun ((hq.weaken T).weaken M)
      ((ix (e := e) (N := T)).weaken M) ix (fun t => (hwb _).trans (B t))
      (fun t => (hqb _).trans (B t)) (fun t => t.2.isLt.le.trans ((hmb _).trans (B t)))
      (fun t => (Nat.mul_le_mul_right _ t.2.isLt).trans ((hb _).trans (B t)))
    refine (((hl.weaken T).weaken M).lt c).notB.eqv ?_
    intro t
    apply Bool.eq_iff_iff.mpr
    simp
  · intro x i hi hi'
    constructor
    · intro h
      exact le_antisymm (Nat.find_min' (ex x) (Or.inr h)) hi'
    · intro h
      rw [← h] at hi ⊢
      exact (Nat.find_spec (ex x)).resolve_left hi.ne

def phase (l a b i : ℕ) := had i (a / 2^(l-i)) (b / 2^(l-i))

lemma phase_succ (l a b i : ℕ) (hi : i < l) :
    phase l a b (i+1) = (phase l a b i ^^ (a.testBit (l-(i+1)) && b.testBit (l-(i+1)))) := by
  unfold phase
  rw [had, Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, ← pow_succ,
    show l-(i+1)+1 = l-i by omega]
  simp [Nat.testBit_eq_decide_div_mod_eq]

lemma Runs.hadRun (hl : Runs e l) (hu : Runs e u) (hv : Runs e v)
    (hb : ∀ x, l x ≤ len (e x)) : Runs e (fun x => had (l x) (u x) (v x)) := by
  let f x i := (phase (l x) (u x) (v x) i).toNat
  suffices he : Runs e (fun x => f x (l x)) by
    refine (he.eq (const 1)).eqv ?_
    intro x
    simp [f,phase]
  apply Runs.loop (f := f) hl hb
  · exact const 1
  · have j := axis (N := l) (F := f) (e := e)
    have k := (hl.up l f).sub (j.add (const 1))
    have h := (acc (e := e) (N := l) (F := f)).eq (const 1)
    refine (bin Bool.xor h (bin Bool.and ((hu.up l f).bit k) ((hv.up l f).bit k))).num.eqv ?_
    intro t
    unfold f
    rw [phase_succ _ _ _ _ t.2.isLt]
    simp
  · intro x i _
    have := bound_large (len (e x))
    exact lt_of_lt_of_le (Bool.toNat_lt _) (Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ bound (len (e x)) by omega))

lemma Runs.codeRun (hb : Runs e b) (hu : Runs e u) (hv : Runs e v)
    (hc : ∀ x, 6 ≤ b x) (hw : ∀ x, 3*b x ≤ len (e x))
    (ht : ∀ x, 2^(2*b x) ≤ len (e x)) (hs : ∀ x, u x < 2^(3*b x)) :
    Runs e (fun x => code (2*b x) (Nat.nth Nat.Prime) (u x) (v x)) := by
  have hh := (Runs.const 2).mul hb
  have h (x : X) : 2*b x ≤ len (e x) := by have := hw x; omega
  have hm := hh.two h fun x => by have := hw x; have := hc x; omega
  have hp := (hu.div hm).nthPrime hm ht fun x =>
    nth_bound (b x) (hc x) _ (by
      rw [Nat.div_lt_iff_lt_mul (by positivity),← pow_add,show b x + 2*b x = 3*b x by omega]
      exact hs x)
  exact hh.hadRun (hu.mod hm) (hv.mod hp) h


def eCost (b q m : ℕ) :=
  3*b + q + m + m*(3*b) + q^(m*(3*b)) + 2^(2*b) + 1

lemma Runs.extract (hb : Runs e b) (hq : Runs e q) (hm : Runs e m) (hl : Runs e l)
    (hu : Runs e u) (hv : Runs e v)
    (hc : ∀ x, 6 ≤ b x) (hp : ∀ x, 0 < q x)
    (hcost : ∀ x, eCost (b x) (q x) (m x) ≤ len (e x)) :
    Runs e (fun x => extFn (b x) (q x) (m x) (l x) (u x) (v x)) := by
  unfold eCost at hcost
  let w x := 3 * b x
  have hw : Runs e w := (Runs.const 3).mul hb
  have parts (x) : w x + q x + m x + m x * w x + q x ^ (m x * w x) ≤ len (e x) :=
    (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans (hcost x))
  have htab (x) : q x^(m x * w x) ≤ len (e x) := (Nat.le_add_left _ _).trans (parts x)
  have hp₁ (x) : w x + q x + m x + m x * w x ≤ len (e x) :=
    (Nat.le_add_right _ _).trans (parts x)
  have hmw (x) : m x * w x ≤ len (e x) := (Nat.le_add_left _ _).trans (hp₁ x)
  have hp₂ (x) : w x + q x + m x ≤ len (e x) := (Nat.le_add_right _ _).trans (hp₁ x)
  have hmb (x) : m x ≤ len (e x) := (Nat.le_add_left _ _).trans (hp₂ x)
  have hp₃ (x) : w x + q x ≤ len (e x) := (Nat.le_add_right _ _).trans (hp₂ x)
  have hwb (x) : w x ≤ len (e x) := (Nat.le_add_right _ _).trans (hp₃ x)
  have hqb (x) : q x ≤ len (e x) := (Nat.le_add_left _ _).trans (hp₃ x)
  have ht := hw.table hq hm hl hwb hqb hmb hmw htab
  let U x := unpack (w x) (q x) (hp x) (findTable (w x) (q x) (m x) (l x))
  let C x := code (2*b x) (Nat.nth Nat.Prime)
  let s x := tapeEquiv (w x) (q x) (fun i => (u x).testBit i.val)
  let f x := tre (U x) (C x) (s x) (v x)
  suffices Runs e (fun x => f x (m x)) by
    refine this.eqv ?_
    intro x
    rw [extFn,dif_pos (hp x)]
    rfl
  apply Runs.loop (f := f) hm hmb
  · exact Runs.const 0
  · let a := extend e m f
    let W : Domain m → ℕ := fun t => w t.1
    have hc' (t : Domain m) : W t ≤ len (a t) := (hwb _).trans (extlen e m f t)
    let B (t : Domain m) (k : ℕ) := (u t.1).testBit
      (entry (w t.1) (q t.1) (findTable (w t.1) (q t.1) (m t.1) (l t.1)) t.2.val k + q t.1 * k)
    have hread : Runs (index a W) (fun t => B t.1 t.2) := by
      have he (t : Domain W) : len (e t.1.1) ≤ len (index a W t) :=
        (extlen e m f t.1).trans (indlen _ _ _)
      have he' (t : Domain W) : t.1.2.val * w t.1.1 + t.2.val ≤ len (index a W t) := by
        apply le_trans _ ((hmw _).trans (he t))
        have := Nat.mul_le_mul_right (w t.1.1) t.1.2.isLt
        rw [Nat.succ_mul] at this
        exact (Nat.add_le_add_left t.2.isLt.le _).trans this
      have hq₁ := (hq.up m f).weaken W
      have hi := (axis (e := e) (N := m) (F := f)).weaken W
      have hentry := ((hw.up m f).weaken W).entryRun hq₁ ((ht.up m f).weaken W) hi ix
        he' (fun t => (hqb _).trans (he t))
      exact ((hu.up m f).weaken W).bit (hentry.add (hq₁.mul ix))
    have hsd := (hw.up m f).takeBits (g := B) hc' hread
    have hc₁ := (hb.up m f).codeRun hsd (hv.up m f) (fun t => hc _) hc'
      (fun t => le_trans (by have := hcost t.1; omega) (extlen e m f t))
      (fun t => Nat.ofBits_lt_two_pow _)
    exact ((Runs.const 2).mul (acc (e := e) (F := f) (N := m))).add hc₁.num
  · intro x i hi
    exact (tre_lt _ _ _ _ _).trans_le (Nat.pow_le_pow_right (by decide)
      (by have := hmb x; have := bound_large (len (e x)); omega))

lemma Runs.widthRun (hu : Runs e u) : Runs e (fun x => width (u x)) :=
  let r := (Runs.const 3).mul ((Runs.const 6).mul hu)
  r.mul r

def bCost (u m : ℕ) := eCost (6*u) (3*(6*u)) m

lemma Runs.basicRun (hu : Runs e u) (hm : Runs e m) (hi : Runs e i) (hv : Runs e v)
    (hpos : ∀ x, 1 ≤ u x) (hc : ∀ x, bCost (u x) (m x) ≤ len (e x)) :
    Runs e (fun x => basic (u x) (m x) (i x) (v x)) := by
  have r := (Runs.const 6).mul hu
  exact r.extract ((Runs.const 3).mul r) hm (hm.mul (Runs.const 3)) hi hv
    (fun x => by have := hpos x; omega) (fun x => by have := hpos x; omega) hc


/- 只需在足够大的输入上实现指定的着色。以下各界覆盖表搜索、
   枚举素数、提取、交替轮数以及最终多数表决所需的循环。 -/
structure Enough (z n : ℕ) : Prop where
  large : 3 ≤ z
  pos : 0 < n
  zle : z ≤ n
  bits : countBits z ≤ n
  cols : batch z ≤ n
  rows : numRows z ≤ n
  rounds : runs z + 1 ≤ n
  ws : width (shortSize z) ≤ n
  wl : width (longSize z) ≤ n
  sampler : eCost (32*z) 96 (width (2^z)) ≤ n
  initial : bCost (2^z) (width (longSize z)) ≤ n
  small : bCost (shortSize z) (width (longSize z)) ≤ n
  big : bCost (longSize z) (width (longSize z)) ≤ n

lemma Enough.mono {z n n' : ℕ} (h : Enough z n) (hle : n ≤ n') : Enough z n' :=
  ⟨h.large,h.pos.trans_le hle,h.zle.trans hle,h.bits.trans hle,h.cols.trans hle,
    h.rows.trans hle,h.rounds.trans hle,h.ws.trans hle,h.wl.trans hle,h.sampler.trans hle,
    h.initial.trans hle,h.small.trans hle,h.big.trans hle⟩

structure Params (e : X → A) (z : X → ℕ) : Prop where
  scaleRun : Runs e z
  sizeRun : Runs e (fun x => 2 ^ z x)
  cols : Runs e (fun x => batch (z x))
  rows : Runs e (fun x => numRows (z x))
  sep : Runs e (fun x => sepN (z x))
  short : Runs e (fun x => shortSize (z x))
  long : Runs e (fun x => longSize (z x))
  rounds : Runs e (fun x => runs (z x) + 1)

lemma params (hz : Runs e z) (E : ∀ x, Enough (z x) (len (e x))) : Params e z := by
  have hu := hz.two (fun x => (E x).zle) (fun x => (E x).pos)
  have hr : Runs e (fun x => rowBits (2^z x)) := hu.pow_const 16
  have hj : Runs e (fun x => countBits (z x)) :=
    ((Runs.const 3).mul ((Runs.const 32).mul hz)).mul (Runs.const 96)
  have ha := hj.two (fun x => (E x).bits) (fun x => (E x).pos)
  have hm := hr.two (fun x => Nat.lt_two_pow_self.le.trans (E x).rows) (fun x => (E x).pos)
  have ht := (Runs.const 3).mul ha
  have hN : Runs e (fun x => sepN (z x)) := ((hr.add hj).mul ht).add (Runs.const 4)
  have hs : Runs e (fun x => shortSize (z x)) :=
    hu.add ((Runs.const 16).mul (((hr.add hj).add hN).add (Runs.const 10)))
  exact ⟨hz,hu,ha,hm,hN,hs,hs.add (hs.widthRun.mul ht),
    (((Runs.const 2).mul hN).pow_const 2).add (Runs.const 1)⟩

lemma Runs.act (hz : Runs e z) (E : ∀ x, Enough (z x) (len (e x)))
    (hr : Runs e i) (hl : Runs e l) (hv : Runs e v) (hu : Runs e u) :
    Runs e (fun x => action (sepN (z x)) (shortSize (z x)) (longSize (z x))
      (i x) (l x) (v x) (u x)) := by
  have p := params hz E
  have d := hr.sub (Runs.const 1)
  have W := (Runs.const 2).mul p.sep
  have flag := (hl.mod ((d.div W).add (Runs.const 1))).eq (d.mod W)
  have powS := p.short.widthRun.two (fun x => (E x).ws) (fun x => (E x).pos)
  have h (x) : 1 ≤ shortSize (z x) :=
    (Nat.one_le_pow _ _ (by decide : 0 < 2)).trans (Nat.le_add_right _ _)
  exact flag.branch
    (p.long.basicRun p.long.widthRun hv hu (fun x => (h x).trans (Nat.le_add_right _ _))
      (fun x => (E x).big))
    (p.short.basicRun p.long.widthRun (hv.mod powS) hu h (fun x => (E x).small))

lemma Runs.initSeed (hz : Runs e z) (E : ∀ x, Enough (z x) (len (e x)))
    (hi : Runs e i) (hj : Runs e j) (hy : Runs e y) :
    Runs e (fun x => basic (2^z x) (width (longSize (z x))) (sample (z x) (j x) (i x)) (y x)) := by
  have p := params hz E
  have a := p.sizeRun.widthRun
  have b := ((Runs.const 32).mul hz).extract (Runs.const 96) a
    (a.mul (p.sizeRun.pow_const 2)) hj hi
    (fun x => by have := (E x).large; omega) (fun x => by decide) (fun x => (E x).sampler)
  exact p.sizeRun.basicRun p.long.widthRun b hy (fun x => Nat.one_le_pow _ _ (by decide))
    (fun x => (E x).initial)

/- play 逐轮交换两个输入。spin 按已完成的轮数迭代，只保存最新种子。 -/
def spin (d : ℕ → ℕ → ℕ → ℕ → ℕ) (l n x y s : ℕ) : ℕ → ℕ
  | 0 => s
  | i+1 => d (n-(i+1)) l (spin d l n x y s i) (if i % 2 = 0 then x else y)

lemma play_spin (d : ℕ → ℕ → ℕ → ℕ → ℕ) (l n x y s : ℕ) :
    play d l n x y s = spin d l n x y s n := by
  have h (i : ℕ) (hi : i ≤ n) : play d l n x y s =
      play d l (n-i) (if i % 2 = 0 then x else y) (if i % 2 = 0 then y else x)
        (spin d l n x y s i) := by
    induction i with
    | zero => simp [spin]
    | succ i ih =>
      rw [ih (by omega), show n-i = n-(i+1)+1 by omega,play,spin]
      by_cases he : i % 2 = 0
      · simp [he,show (i+1)%2 ≠ 0 by omega]
      · simp [he,show (i+1)%2 = 0 by omega]
  simpa [play] using h n le_rfl


abbrev update (z : ℕ) := action (sepN z) (shortSize z) (longSize z)

lemma Runs.playRun (hz : Runs e z) (E : ∀ x, Enough (z x) (len (e x)))
    (hl : Runs e l) (hu : Runs e u) (hy : Runs e y) (hv : Runs e v) :
    Runs e (fun x => play (update (z x)) (l x) (runs (z x)+1) (u x) (y x) (v x)) := by
  let n x := runs (z x)+1
  let f x := spin (update (z x)) (l x) (n x) (u x) (y x) (v x)
  suffices H : Runs e (fun x => f x (n x)) from H.eqv (fun x => (play_spin ..).symm)
  have hN : Runs e n := (params hz E).rounds
  apply Runs.loop (f := f) hN (fun x => (E x).rounds)
  · exact hv
  · have hj := axis (e := e) (F := f) (N := n)
    have ht := (hN.up n f).sub (hj.add (Runs.const 1))
    have hsrc := ((hj.mod (Runs.const 2)).eq (Runs.const 0)).branch (hu.up n f) (hy.up n f)
    have H := (hz.up n f).act (fun t => (E t.1).mono (extlen e n f t)) ht (hl.up n f) acc hsrc
    refine H.eqv ?_
    intro t
    simp only [f,spin,decide_eq_true_eq]
  · intro x j _
    have hl' : width (longSize (z x)) ≤ bound (len (e x)) :=
      (E x).wl.trans (by have := bound_large (len (e x)); omega)
    apply lt_of_lt_of_le _ (Nat.pow_le_pow_right (by decide : 0 < 2) hl')
    unfold f
    rw [spin]
    unfold update action
    split <;> exact ext_lim ..

abbrev start (z i j y : ℕ) := basic (2^z) (width (longSize z)) (sample z j i) y

lemma Runs.rowRun (hz : Runs e z) (E : ∀ x, Enough (z x) (len (e x)))
    (hi : Runs e i) (hu : Runs e u) (hy : Runs e y) :
    Runs e (fun x => row (update (z x)) (start (z x)) (batch (z x))
      (runs (z x)) (i x) (u x) (y x)) := by
  let a x := batch (z x)
  have ha : Runs e a := (params hz E).cols
  let g x t := leaf (play (update (z x)) (i x * a x + t)
    (runs (z x)+1) (u x) (y x) (start (z x) (i x) t (y x)))
  apply ha.parity (g := g) (fun x => (E x).cols)
  have H (t : Domain a) : Enough (z t.1) (len (index e a t)) := (E t.1).mono (indlen _ _ _)
  have h₁ := (hz.weaken a).initSeed H (hi.weaken a) ix (hy.weaken a)
  have h₂ := (hz.weaken a).playRun H (((hi.mul ha).weaken a).add ix)
    (hu.weaken a) (hy.weaken a) h₁
  exact (h₂.mod (Runs.const 2)).eq (Runs.const 1)

lemma Runs.paintRun (hz : Runs e z) (E : ∀ x, Enough (z x) (len (e x)))
    (hu : Runs e u) (hy : Runs e y) : Runs e (fun x => paint (z x) (u x) (y x)) := by
  let a x := numRows (z x)
  have ha : Runs e a := (params hz E).rows
  let G x i := row (update (z x)) (start (z x)) (batch (z x)) (runs (z x)) i (u x) (y x)
  have h₁ := (hz.weaken a).rowRun (fun t => (E t.1).mono (indlen _ _ _))
    ix (hu.weaken a) (hy.weaken a)
  have hc := ha.count (g := fun x i => G x i = true) (fun x => (E x).rows)
    (h₁.eqv (by intro t; simp [G]))
  exact ha.lt ((Runs.const 2).mul hc)


lemma costSmall {f g h : ℕ → ℕ} (hf : Tiny f) (hg : Tiny g) (hh : Tiny h) :
    Cohen.Small (fun z => eCost (f z) (g z) (h z)) := by
  have a := (Tiny.const 3).mul hf
  have b := hh.mul a
  have c := (((a.add hg).add hh).add b).small
  exact (((c.add (hg.small.pow b)).add ((Tiny.const 2).mul hf).pow2).add (Tiny.const 1).small)

lemma basicSmall {f h : ℕ → ℕ} (hf : Tiny f) (hh : Tiny h) :
    Cohen.Small (fun z => bCost (f z) (h z)) :=
  costSmall ((Tiny.const 6).mul hf) ((Tiny.const 3).mul ((Tiny.const 6).mul hf)) hh

lemma eventuallyEnough : ∀ᶠ n : ℕ in atTop, Enough (scale n) n := by
  have h := tiny_long.width'
  have k := costSmall ((Tiny.const 32).mul Tiny.var) (Tiny.const 96) Tiny.exp.width'
  filter_upwards [tendsto_scale.eventually (eventually_ge_atTop 3),eventually_gt_atTop 0,
    Tiny.var.small.fits,tiny_count.small.fits,tiny_batch.small.fits,small_rows.fits,
    (tiny_runs.add (Tiny.const 1)).small.fits,tiny_short.width'.small.fits,h.small.fits,
    k.fits,(basicSmall Tiny.exp h).fits,(basicSmall tiny_short h).fits,(basicSmall tiny_long h).fits]
    with n a b c d j f g h₁ h₂ h₃ h₄ h₅ h₆
  exact ⟨a,b,c,d,j,f,g,h₁,h₂,h₃,h₄,h₅,h₆⟩

abbrev Input := List Bool × ℕ × ℕ

def coloring (n : ℕ) := paint (scale n)

lemma computed : ∃ adj : Input → Bool, IsPolyTime adj ∧
    ∀ᶠ n : ℕ in atTop, explicitGraph adj n = explicitGraph (readEdge coloring) n := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 eventuallyEnough
  let D := {p : Input // N ≤ p.1.length}
  let enc : D → Input := Subtype.val
  have E (x : D) : Enough (scale (enc x).1.length) (len (enc x)) := by
    apply (hN _ x.property).mono
    change (enc x).1.length ≤ len ((enc x).1,(enc x).2)
    rw [len_pair,len_list]
    omega
  have h := Runs.self enc
  have hz := ((h.comp PT.fst).comp unary_pt).size.size.size
  have hu := (h.comp PT.snd).comp PT.fst
  have hv := (h.comp PT.snd).comp PT.snd
  have he : Runs enc (fun x => readEdge coloring (enc x)) :=
    Runs.bin Bool.and (hu.lt hv) (hz.paintRun E hu hv)
  obtain ⟨adj,hpt,ha⟩ := he
  refine ⟨adj,hpt,?_⟩
  filter_upwards [eventually_ge_atTop N] with n hn
  unfold explicitGraph
  apply congrArg (SimpleGraph.fromRel (V := Fin n))
  funext u v
  exact congrArg (fun b : Bool => b = true) (ha ⟨(List.replicate n true,u.val,v.val),by simpa using hn⟩)

end
end CohenPT

open Cohen

theorem OMA.solution : type_of% @Erdos78.erdos_78.variants.cohen := by
  obtain ⟨C,hC,hsize⟩ := ((Tiny.const 2).small.mul small_block).threshold
  obtain ⟨adj,htime,heq⟩ := CohenPT.computed
  refine ⟨C,hC,adj,htime,?_⟩
  filter_upwards [heq,hsize,tendsto_scale.eventually (eventually_ge_atTop 3),
    tendsto_scale.eventually tiny_long.width'.scale] with n he hk hz hb
  rw [he]
  exact graph_of_hits CohenPT.coloring
    (paint_hits hz (scale_upper n) hb Erdos78AvoidNT.exists_not_dvd) hk

