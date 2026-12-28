import OMAReductions.R_cfg_multiplicity_equivalence_R1
import Mathlib

-- Proof of cfg-multiplicity-equivalence.R1.H1
-- A primitive recursive decider for bounded-prefix multiplicity equivalence of
-- finitely ambiguous context-free grammars via parse-tree pumping bounds.

namespace OMA.CFGMultiplicityR1H1

open OMA.S_cfg_multiplicity_equivalence

/-! ### Part 1: Deterministic Leftmost-Step Simulator and Derivation Counter -/

private def splitFirstNT : List EncSym → Option (List ℕ × ℕ × List EncSym)
  | [] => none
  | s :: rest =>
    Sum.casesOn s
      (fun t => Option.casesOn (splitFirstNT rest) none
        (fun p => some (t :: p.1, p.2.1, p.2.2)))
      (fun A => some ([], A, rest))

private lemma splitFirstNT_eq_list_rec (u : List EncSym) :
    splitFirstNT u =
      List.recOn (motive := fun _ => Option (List ℕ × ℕ × List EncSym)) u none (fun s rest ih =>
        Sum.casesOn s
          (fun t => Option.casesOn ih none (fun p => some (t :: p.1, p.2.1, p.2.2)))
          (fun A => some ([], A, rest))) := by
  induction u with
  | nil => rfl
  | cons s rest ih =>
    cases s with
    | inl t => simp [splitFirstNT, ih]
    | inr A => simp [splitFirstNT]

private lemma primrec_splitFirstNT : Primrec splitFirstNT := by
  have hrec : Primrec (fun u : List EncSym =>
      List.recOn (motive := fun _ => Option (List ℕ × ℕ × List EncSym)) u none (fun s rest ih =>
        Sum.casesOn (motive := fun _ => Option (List ℕ × ℕ × List EncSym)) s
          (fun t => Option.casesOn (motive := fun _ => Option (List ℕ × ℕ × List EncSym)) ih none
            (fun p => some (t :: p.1, p.2.1, p.2.2)))
          (fun A => some ([], A, rest)))) := by
    let Y := List EncSym × EncSym × List EncSym × Option (List ℕ × ℕ × List EncSym)
    have h_some : Primrec₂ (fun (z : Y × ℕ) (p : List ℕ × ℕ × List EncSym) =>
        (some (z.2 :: p.1, p.2.1, p.2.2) : Option (List ℕ × ℕ × List EncSym))) :=
      Primrec.option_some.comp
        (Primrec.pair
          (Primrec.list_cons.comp (Primrec.snd.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
          (Primrec.pair
            (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
            (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
    have h_inl : Primrec₂ (fun (y : Y) (t : ℕ) =>
        Option.casesOn (motive := fun _ => Option (List ℕ × ℕ × List EncSym)) y.2.2.2 none
          (fun p => some (t :: p.1, p.2.1, p.2.2))) :=
      Primrec.option_casesOn
        (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
        (Primrec.const none)
        h_some
    have h_inr : Primrec₂ (fun (y : Y) (A : ℕ) =>
        (some ([], A, y.2.2.1) : Option (List ℕ × ℕ × List EncSym))) :=
      Primrec.option_some.comp
        (Primrec.pair (Primrec.const ([] : List ℕ))
          (Primrec.pair Primrec.snd
            (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))))
    have hstep : Primrec₂ (fun (_ : List EncSym)
        (x : EncSym × List EncSym × Option (List ℕ × ℕ × List EncSym)) =>
        Sum.casesOn (motive := fun _ => Option (List ℕ × ℕ × List EncSym)) x.1
          (fun t => Option.casesOn (motive := fun _ => Option (List ℕ × ℕ × List EncSym)) x.2.2 none
            (fun p => some (t :: p.1, p.2.1, p.2.2)))
          (fun A => some ([], A, x.2.1))) :=
      Primrec.sumCasesOn (Primrec.fst.comp Primrec.snd) h_inl h_inr
    exact Primrec.list_rec Primrec.id (Primrec.const none) hstep
  exact hrec.of_eq fun u => (splitFirstNT_eq_list_rec u).symm

private lemma splitFirstNT_eq_some (u : List EncSym) (pre : List ℕ) (A : ℕ) (rest : List EncSym) :
    splitFirstNT u = some (pre, A, rest) ↔
      u = pre.map Sum.inl ++ Sum.inr A :: rest := by
  constructor
  · intro h
    induction u generalizing pre with
    | nil => simp [splitFirstNT] at h
    | cons s tl ih =>
      cases s with
      | inl t =>
        simp only [splitFirstNT] at h
        cases htl : splitFirstNT tl with
        | none => rw [htl] at h; simp at h
        | some p =>
          rw [htl] at h
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl, rfl⟩
          have hsub := ih p.1 htl
          simp [hsub]
      | inr B =>
        simp only [splitFirstNT, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl⟩
        simp
  · intro h
    subst h
    induction pre with
    | nil => simp [splitFirstNT]
    | cons t pre ih => simp [splitFirstNT, ih]

private def stepOne (rules : List EncRule) (u : List EncSym) (rIdx : ℕ) : Option (List EncSym) :=
  Option.casesOn (splitFirstNT u) none fun p =>
    Option.casesOn (rules[rIdx]?) none fun rule =>
      if rule.1 = p.2.1 then some (p.1.map Sum.inl ++ rule.2 ++ p.2.2) else none

private lemma primrec_stepOne :
    Primrec (fun x : List EncRule × List EncSym × ℕ => stepOne x.1 x.2.1 x.2.2) := by
  unfold stepOne
  refine Primrec.option_casesOn
    (primrec_splitFirstNT.comp (Primrec.fst.comp Primrec.snd))
    (Primrec.const none) ?_
  refine Primrec.option_casesOn
    (Primrec.list_getElem?.comp
      (Primrec.fst.comp Primrec.fst)
      (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
    (Primrec.const none) ?_
  refine Primrec.ite
    (Primrec.eq.comp
      (Primrec.fst.comp Primrec.snd)
      (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))
    ?_ (Primrec.const none)
  refine Primrec.option_some.comp ?_
  refine Primrec.list_append.comp ?_ (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
  refine Primrec.list_append.comp ?_ (Primrec.snd.comp Primrec.snd)
  exact Primrec.list_map
    (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
    (Primrec.sumInl.comp Primrec.snd)

private lemma stepOne_eq_some (rules : List EncRule) (u : List EncSym) (rIdx : ℕ)
    (v : List EncSym) :
    stepOne rules u rIdx = some v ↔ LeftmostStep rules u rIdx v := by
  constructor
  · intro h
    unfold stepOne at h
    cases hs : splitFirstNT u with
    | none => rw [hs] at h; simp at h
    | some p =>
      rw [hs] at h
      cases hr : rules[rIdx]? with
      | none => rw [hr] at h; simp at h
      | some rule =>
        rw [hr] at h
        simp only at h
        split_ifs at h with hEq
        simp only [Option.some.injEq] at h
        rcases List.getElem?_eq_some_iff.mp hr with ⟨hlt, hget⟩
        have hu := (splitFirstNT_eq_some u p.1 p.2.1 p.2.2).mp hs
        rw [hu, ← h, ← hEq, ← hget]
        exact LeftmostStep.apply p.1 rIdx hlt p.2.2
  · intro h
    cases h with
    | apply pre rIdx hr rest =>
      unfold stepOne
      have hs := (splitFirstNT_eq_some _ pre (rules[rIdx]).1 rest).mpr rfl
      rw [hs, List.getElem?_eq_getElem hr]
      simp

private def simDeriv (rules : List EncRule) (ds : List ℕ) (u : List EncSym) :
    Option (List EncSym) :=
  ds.foldl (fun acc rIdx => acc.bind (fun cur => stepOne rules cur rIdx)) (some u)

private lemma primrec_simDeriv :
    Primrec (fun x : List EncRule × List ℕ × List EncSym => simDeriv x.1 x.2.1 x.2.2) := by
  unfold simDeriv
  have hstep : Primrec₂ (fun (x : List EncRule × List ℕ × List EncSym)
      (s : Option (List EncSym) × ℕ) => s.1.bind (fun cur => stepOne x.1 cur s.2)) := by
    refine Primrec.option_bind (Primrec.fst.comp Primrec.snd) ?_
    exact primrec_stepOne.comp
      (Primrec.pair
        (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
        (Primrec.pair Primrec.snd (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))
  exact Primrec.list_foldl
    (Primrec.fst.comp Primrec.snd)
    (Primrec.option_some.comp (Primrec.snd.comp Primrec.snd))
    hstep

private lemma foldl_bind_none (rules : List EncRule) (ds : List ℕ) :
    ds.foldl (fun acc rIdx => acc.bind (fun cur => stepOne rules cur rIdx)) none = none := by
  induction ds with
  | nil => rfl
  | cons rIdx ds ih => exact ih

private lemma simDeriv_eq_some (rules : List EncRule) (ds : List ℕ)
    (u z : List EncSym) :
    simDeriv rules ds u = some z ↔ IsLeftmostDeriv rules ds u z := by
  induction ds generalizing u with
  | nil =>
    simp only [simDeriv, List.foldl_nil, Option.some.injEq]
    constructor
    · intro h; subst h; exact IsLeftmostDeriv.nil u
    · intro h; cases h; rfl
  | cons rIdx ds ih =>
    simp only [simDeriv, List.foldl_cons, Option.bind_some]
    cases hs : stepOne rules u rIdx with
    | none =>
      rw [foldl_bind_none]
      simp only [reduceCtorEq, false_iff]
      intro h
      cases h with
      | cons _ _ _ v _ hstep _ =>
        have hv := (stepOne_eq_some rules u rIdx v).mpr hstep
        rw [hs] at hv
        cases hv
    | some v =>
      change simDeriv rules ds v = some z ↔ IsLeftmostDeriv rules (rIdx :: ds) u z
      rw [ih v]
      have hstep : LeftmostStep rules u rIdx v := (stepOne_eq_some rules u rIdx v).mp hs
      constructor
      · intro hrest
        exact IsLeftmostDeriv.cons rIdx ds u v z hstep hrest
      · intro hderiv
        cases hderiv with
        | cons _ _ _ v' _ hstep' hrest' =>
          have hv' := (stepOne_eq_some rules u rIdx v').mpr hstep'
          rw [hs] at hv'
          cases hv'
          exact hrest'

/-! ### Part 2: Primitive Recursive Bounds and Derivation Enumeration -/

private def maxRhs (rules : List EncRule) : ℕ :=
  rules.foldl (fun acc r => max acc r.2.length) 0

private lemma primrec_maxRhs : Primrec maxRhs := by
  unfold maxRhs
  have hstep : Primrec₂ (fun (_ : List EncRule) (s : ℕ × EncRule) => max s.1 s.2.2.length) :=
    Primrec.nat_max.comp
      (Primrec.fst.comp Primrec.snd)
      (Primrec.list_length.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  exact Primrec.list_foldl Primrec.id (Primrec.const 0) hstep

private lemma maxRhs_foldl_ge (rules : List EncRule) (acc : ℕ) :
    acc ≤ rules.foldl (fun a r => max a r.2.length) acc := by
  induction rules generalizing acc with
  | nil => exact le_rfl
  | cons r rs ih =>
    simp only [List.foldl_cons]
    exact le_trans (le_max_left _ _) (ih (max acc r.2.length))

private lemma length_le_maxRhs {rules : List EncRule} {r : EncRule} (hr : r ∈ rules) :
    r.2.length ≤ maxRhs rules := by
  unfold maxRhs
  have aux : ∀ (ls : List EncRule) (acc : ℕ), r ∈ ls →
      r.2.length ≤ ls.foldl (fun a x => max a x.2.length) acc := by
    intro ls
    induction ls with
    | nil => intro _ h; cases h
    | cons x xs ih =>
      intro acc hmem
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp hmem with rfl | htail
      · exact le_trans (le_max_right acc r.2.length) (maxRhs_foldl_ge xs _)
      · exact ih (max acc x.2.length) htail
  exact aux rules 0 hr

private def sizeBound (K : ℕ) : ℕ → ℕ
  | 0 => 0
  | h + 1 => 1 + K * sizeBound K h

private lemma sizeBound_mono {K a b : ℕ} (hab : a ≤ b) : sizeBound K a ≤ sizeBound K b := by
  induction hab with
  | refl => exact le_rfl
  | @step m _ ih =>
    have hstep : ∀ n, sizeBound K n ≤ sizeBound K (n + 1) := by
      intro n
      induction n with
      | zero => simp [sizeBound]
      | succ k ihk =>
        simp only [sizeBound]
        exact Nat.add_le_add_left (Nat.mul_le_mul_left K ihk) 1
    exact le_trans ih (hstep m)

private lemma primrec_sizeBound : Primrec₂ sizeBound := by
  have hstep : Primrec₂ (fun (K : ℕ) (s : ℕ × ℕ) => 1 + K * s.2) :=
    Primrec.nat_add.comp (Primrec.const 1)
      (Primrec.nat_mul.comp Primrec.fst (Primrec.snd.comp Primrec.snd))
  have hrec : Primrec₂ (fun (K n : ℕ) =>
      n.rec (motive := fun _ => ℕ) 0 (fun _ ih => 1 + K * ih)) :=
    Primrec.nat_rec (Primrec.const 0) hstep
  exact hrec.of_eq fun K n => by
    induction n with
    | zero => rfl
    | succ m ih => simp [sizeBound, ih]

private def heightBound (G : EncCFG) (w : List ℕ) : ℕ :=
  G.numN * (w.length + 1) * (w.length + 1)

private lemma primrec_heightBound : Primrec₂ heightBound := by
  unfold heightBound EncCFG.numN
  have hlen : Primrec (fun p : EncCFG × List ℕ => p.2.length + 1) :=
    Primrec.nat_add.comp (Primrec.list_length.comp Primrec.snd) (Primrec.const 1)
  have hnumN : Primrec (fun p : EncCFG × List ℕ => p.1.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  exact Primrec.nat_mul.comp (Primrec.nat_mul.comp hnumN hlen) hlen

private def maxSteps (G : EncCFG) (w : List ℕ) : ℕ :=
  sizeBound (maxRhs G.rules) (heightBound G w)

private lemma primrec_maxSteps : Primrec₂ maxSteps := by
  unfold maxSteps EncCFG.rules
  exact primrec_sizeBound.comp
    (primrec_maxRhs.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))
    primrec_heightBound

private def allLists (R : ℕ) : ℕ → List (List ℕ)
  | 0 => [[]]
  | m + 1 =>
    let prev := allLists R m
    [] :: (List.range R).flatMap (fun a => prev.map (fun l => a :: l))

private lemma primrec_allLists : Primrec₂ allLists := by
  have hstep : Primrec₂ (fun (R : ℕ) (s : ℕ × List (List ℕ)) =>
      [] :: (List.range R).flatMap (fun a => s.2.map (fun l => a :: l))) := by
    refine Primrec.list_cons.comp (Primrec.const []) ?_
    have hinner : Primrec₂ (fun (x : ℕ × (ℕ × List (List ℕ))) (a : ℕ) =>
        x.2.2.map (fun l => a :: l)) := by
      refine Primrec.list_map (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)) ?_
      exact Primrec.list_cons.comp (Primrec.snd.comp Primrec.fst) Primrec.snd
    exact Primrec.list_flatMap (Primrec.list_range.comp Primrec.fst) hinner
  have hrec : Primrec₂ (fun (R m : ℕ) =>
      m.rec (motive := fun _ => List (List ℕ)) [[]]
        (fun _ prev => [] :: (List.range R).flatMap (fun a => prev.map (fun l => a :: l)))) :=
    Primrec.nat_rec (Primrec.const [[]]) hstep
  exact hrec.of_eq fun R m => by
    induction m with
    | zero => rfl
    | succ k ih => simp [allLists, ih]

private lemma mem_allLists (R m : ℕ) (ds : List ℕ) :
    ds ∈ allLists R m ↔ ds.length ≤ m ∧ ∀ a ∈ ds, a < R := by
  induction m generalizing ds with
  | zero =>
    simp only [allLists, List.mem_singleton, Nat.le_zero, List.length_eq_zero_iff]
    constructor
    · intro h; subst h; exact ⟨rfl, by simp⟩
    · intro h; exact h.1
  | succ m ih =>
    simp only [allLists, List.mem_cons, List.mem_flatMap, List.mem_range, List.mem_map]
    cases ds with
    | nil => simp
    | cons a tl =>
      simp only [reduceCtorEq, false_or, List.cons.injEq, List.length_cons,
        Nat.succ_le_succ_iff, List.mem_cons, forall_eq_or_imp]
      constructor
      · rintro ⟨a', ha', l, hl, rfl, rfl⟩
        have htl := (ih l).mp hl
        exact ⟨htl.1, ha', htl.2⟩
      · rintro ⟨hlen, ha, htl⟩
        exact ⟨a, ha, tl, (ih tl).mpr ⟨hlen, htl⟩, rfl, rfl⟩

private lemma nodup_allLists (R m : ℕ) : (allLists R m).Nodup := by
  induction m with
  | zero => simp [allLists]
  | succ m ih =>
    simp only [allLists, List.nodup_cons]
    constructor
    · simp only [List.mem_flatMap, List.mem_map, not_exists, not_and]
      intro a _ l _ h
      cases h
    · rw [List.nodup_flatMap]
      refine ⟨fun a _ => ih.map (fun _ _ h => (List.cons.inj h).2), ?_⟩
      refine List.Pairwise.imp_of_mem ?_ List.nodup_range
      intro a b _ _ hab x hx1 hx2
      simp only [List.mem_map] at hx1 hx2
      rcases hx1 with ⟨l1, _, rfl⟩
      rcases hx2 with ⟨l2, _, hEq⟩
      exact hab (List.cons.inj hEq).1.symm

private def isDerivStep (x : (List EncRule × ℕ × List ℕ) × List ℕ) : Bool :=
  decide (simDeriv x.1.1 x.2 ([Sum.inr x.1.2.1] : List EncSym) =
    some (x.1.2.2.map (Sum.inl : ℕ → EncSym)))

private lemma primrec_isDerivStep : Primrec isDerivStep := by
  have hrules : Primrec (fun x : (List EncRule × ℕ × List ℕ) × List ℕ => x.1.1) :=
    Primrec.fst.comp Primrec.fst
  have hstart : Primrec (fun x : (List EncRule × ℕ × List ℕ) × List ℕ =>
      ([Sum.inr x.1.2.1] : List EncSym)) :=
    Primrec.list_cons.comp
      ((Primrec.sumInr (α := ℕ) (β := ℕ)).comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)))
      (Primrec.const ([] : List EncSym))
  have hword : Primrec (fun x : (List EncRule × ℕ × List ℕ) × List ℕ =>
      some (x.1.2.2.map (Sum.inl : ℕ → EncSym))) :=
    Primrec.option_some.comp
      (Primrec.list_map (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
        ((Primrec.sumInl (α := ℕ) (β := ℕ)).comp Primrec.snd))
  have hsim : Primrec (fun x : (List EncRule × ℕ × List ℕ) × List ℕ =>
      simDeriv x.1.1 x.2 ([Sum.inr x.1.2.1] : List EncSym)) :=
    primrec_simDeriv.comp (Primrec.pair hrules (Primrec.pair Primrec.snd hstart))
  exact (Primrec.ite (Primrec.eq.comp hsim hword) (Primrec.const true) (Primrec.const false)).of_eq
    fun x => by
      unfold isDerivStep
      by_cases h : simDeriv x.1.1 x.2 ([Sum.inr x.1.2.1] : List EncSym) =
          some (x.1.2.2.map (Sum.inl : ℕ → EncSym)) <;> simp [h]

private def countDerivs (G : EncCFG) (w : List ℕ) : ℕ :=
  (allLists G.rules.length (maxSteps G w)).foldl
    (fun acc ds => bif isDerivStep ((G.rules, G.start, w), ds) then acc + 1 else acc) 0

private lemma primrec_countDerivs : Primrec₂ countDerivs := by
  have hlist : Primrec (fun p : EncCFG × List ℕ => allLists p.1.rules.length (maxSteps p.1 p.2)) :=
    (primrec_allLists.comp
      (Primrec.list_length.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))
      primrec_maxSteps).of_eq fun _ => rfl
  have harg : Primrec (fun x : (EncCFG × List ℕ) × ℕ × List ℕ =>
      ((x.1.1.rules, x.1.1.start, x.1.2), x.2.2)) :=
    (Primrec.pair
      (Primrec.pair
        (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))))
        (Primrec.pair
          (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))))
          (Primrec.snd.comp Primrec.fst)))
      (Primrec.snd.comp Primrec.snd)).of_eq fun _ => rfl
  have hstep : Primrec₂ (fun (p : EncCFG × List ℕ) (s : ℕ × List ℕ) =>
      bif isDerivStep ((p.1.rules, p.1.start, p.2), s.2) then s.1 + 1 else s.1) :=
    Primrec.cond
      (primrec_isDerivStep.comp harg)
      (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 1))
      (Primrec.fst.comp Primrec.snd)
  exact (Primrec.list_foldl hlist (Primrec.const 0) hstep).of_eq fun _ => rfl

private lemma foldl_count_bool {α : Type*} (p : α → Bool) (L : List α) (n : ℕ) :
    L.foldl (fun acc x => bif p x then acc + 1 else acc) n = n + (L.filter p).length := by
  induction L generalizing n with
  | nil => simp
  | cons a tl ih =>
    simp only [List.foldl_cons, List.filter_cons]
    cases h : p a with
    | true => simp [ih (n + 1)]; omega
    | false => simp [ih n]

private def decodeWord (i : ℕ) : List ℕ :=
  (Encodable.decode (α := List ℕ) i).getD []

private lemma primrec_decodeWord : Primrec decodeWord := by
  unfold decodeWord
  exact Primrec.option_getD.comp Primrec.decode (Primrec.const [])

private def testFn (x : (EncCFG × EncCFG) × ℕ) : Bool :=
  (List.range x.2).foldl
    (fun acc i =>
      acc && decide (countDerivs x.1.1 (decodeWord i) = countDerivs x.1.2 (decodeWord i)))
    true

private lemma primrec_testFn : Primrec testFn := by
  have hlist : Primrec (fun x : (EncCFG × EncCFG) × ℕ => List.range x.2) :=
    Primrec.list_range.comp Primrec.snd
  have hc1 : Primrec (fun p : ((EncCFG × EncCFG) × ℕ) × Bool × ℕ =>
      countDerivs p.1.1.1 (decodeWord p.2.2)) :=
    primrec_countDerivs.comp
      (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
      (primrec_decodeWord.comp (Primrec.snd.comp Primrec.snd))
  have hc2 : Primrec (fun p : ((EncCFG × EncCFG) × ℕ) × Bool × ℕ =>
      countDerivs p.1.1.2 (decodeWord p.2.2)) :=
    primrec_countDerivs.comp
      (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
      (primrec_decodeWord.comp (Primrec.snd.comp Primrec.snd))
  have heqB : Primrec (fun p : ((EncCFG × EncCFG) × ℕ) × Bool × ℕ =>
      decide (countDerivs p.1.1.1 (decodeWord p.2.2) = countDerivs p.1.1.2 (decodeWord p.2.2))) :=
    (Primrec.ite (Primrec.eq.comp hc1 hc2) (Primrec.const true) (Primrec.const false)).of_eq
      fun p => by
        by_cases h : countDerivs p.1.1.1 (decodeWord p.2.2) = countDerivs p.1.1.2 (decodeWord p.2.2) <;>
          simp [h]
  have hstep : Primrec₂ (fun (x : (EncCFG × EncCFG) × ℕ) (s : Bool × ℕ) =>
      s.1 && decide (countDerivs x.1.1 (decodeWord s.2) = countDerivs x.1.2 (decodeWord s.2))) :=
    Primrec.and.comp (Primrec.fst.comp Primrec.snd) heqB
  exact (Primrec.list_foldl hlist (Primrec.const true) hstep).of_eq fun _ => rfl

private lemma computable_testFn : Computable testFn :=
  primrec_testFn.to_comp

private lemma foldl_and_eq_true {α : Type*} (f : α → Bool) (L : List α) (b : Bool) :
    L.foldl (fun acc x => acc && f x) b = true ↔ b = true ∧ ∀ x ∈ L, f x = true := by
  induction L generalizing b with
  | nil => simp
  | cons a tl ih =>
    simp only [List.foldl_cons, ih, Bool.and_eq_true, List.mem_cons, forall_eq_or_imp]
    tauto

private lemma testFn_eq_true (G J : EncCFG) (k : ℕ) :
    testFn ((G, J), k) = true ↔
      ∀ i < k, countDerivs G (decodeWord i) = countDerivs J (decodeWord i) := by
  unfold testFn
  rw [foldl_and_eq_true]
  simp only [true_and, List.mem_range, decide_eq_true_eq]

/-! ### Part 3: Parse Trees, Bijection with Leftmost Derivations, and Pumping -/

private inductive PTree where
  | term (t : ℕ) : PTree
  | node (rIdx : ℕ) (lhs : ℕ) (children : List PTree) : PTree

private lemma PTree.ind {P : PTree → Prop}
    (hterm : ∀ t, P (.term t))
    (hnode : ∀ rIdx lhs cs, (∀ c ∈ cs, P c) → P (.node rIdx lhs cs)) :
    ∀ t, P t
  | .term t => hterm t
  | .node rIdx lhs cs =>
    hnode rIdx lhs cs (fun c hc =>
      have : sizeOf c < sizeOf (PTree.node rIdx lhs cs) := by
        have h1 : sizeOf c < sizeOf cs := List.sizeOf_lt_of_mem hc
        simp only [PTree.node.sizeOf_spec]
        omega
      PTree.ind hterm hnode c)
termination_by t => sizeOf t

private def PTree.sym : PTree → EncSym
  | .term t => Sum.inl t
  | .node _ A _ => Sum.inr A

mutual
  private def PTree.yield : PTree → List ℕ
    | .term t => [t]
    | .node _ _ cs => PTree.yieldList cs

  private def PTree.yieldList : List PTree → List ℕ
    | [] => []
    | c :: cs => c.yield ++ PTree.yieldList cs
end

mutual
  private def PTree.deriv : PTree → List ℕ
    | .term _ => []
    | .node rIdx _ cs => rIdx :: PTree.derivList cs

  private def PTree.derivList : List PTree → List ℕ
    | [] => []
    | c :: cs => c.deriv ++ PTree.derivList cs
end

mutual
  private def PTree.height : PTree → ℕ
    | .term _ => 0
    | .node _ _ cs => 1 + PTree.heightList cs

  private def PTree.heightList : List PTree → ℕ
    | [] => 0
    | c :: cs => max c.height (PTree.heightList cs)
end

mutual
  private def PTree.size : PTree → ℕ
    | .term _ => 0
    | .node _ _ cs => 1 + PTree.sizeList cs

  private def PTree.sizeList : List PTree → ℕ
    | [] => 0
    | c :: cs => c.size + PTree.sizeList cs
end

mutual
  private def PTree.Valid (rules : List EncRule) : PTree → Prop
    | .term _ => True
    | .node rIdx A cs =>
      ∃ hr : rIdx < rules.length,
        (rules[rIdx]).1 = A ∧ cs.map PTree.sym = (rules[rIdx]).2 ∧ PTree.ValidList rules cs

  private def PTree.ValidList (rules : List EncRule) : List PTree → Prop
    | [] => True
    | c :: cs => c.Valid rules ∧ PTree.ValidList rules cs
end

mutual
  private def PTree.Appears : PTree → ℕ → List ℕ → Prop
    | .term _, _, _ => False
    | .node _ B cs, A, u => (B = A ∧ PTree.yieldList cs = u) ∨ PTree.AppearsList cs A u

  private def PTree.AppearsList : List PTree → ℕ → List ℕ → Prop
    | [], _, _ => False
    | c :: cs, A, u => c.Appears A u ∨ PTree.AppearsList cs A u
end

private lemma PTree.yieldList_append (l1 l2 : List PTree) :
    PTree.yieldList (l1 ++ l2) = PTree.yieldList l1 ++ PTree.yieldList l2 := by
  induction l1 with
  | nil => rfl
  | cons c cs ih => simp [PTree.yieldList, ih, List.append_assoc]

private lemma PTree.derivList_append (l1 l2 : List PTree) :
    PTree.derivList (l1 ++ l2) = PTree.derivList l1 ++ PTree.derivList l2 := by
  induction l1 with
  | nil => rfl
  | cons c cs ih => simp [PTree.derivList, ih, List.append_assoc]

private lemma PTree.sizeList_append (l1 l2 : List PTree) :
    PTree.sizeList (l1 ++ l2) = PTree.sizeList l1 + PTree.sizeList l2 := by
  induction l1 with
  | nil => simp [PTree.sizeList]
  | cons c cs ih => simp [PTree.sizeList, ih, Nat.add_assoc]

private lemma PTree.validList_iff (rules : List EncRule) (cs : List PTree) :
    PTree.ValidList rules cs ↔ ∀ c ∈ cs, c.Valid rules := by
  induction cs with
  | nil => simp [PTree.ValidList]
  | cons c cs ih => simp [PTree.ValidList, ih]

private lemma PTree.appearsList_iff (cs : List PTree) (A : ℕ) (u : List ℕ) :
    PTree.AppearsList cs A u ↔ ∃ c ∈ cs, c.Appears A u := by
  induction cs with
  | nil => simp [PTree.AppearsList]
  | cons c cs ih => simp [PTree.AppearsList, ih]

private lemma PTree.height_le_heightList {c : PTree} {cs : List PTree} (hc : c ∈ cs) :
    c.height ≤ PTree.heightList cs := by
  induction cs with
  | nil => cases hc
  | cons x xs ih =>
    simp only [PTree.heightList]
    rcases List.mem_cons.mp hc with rfl | htl
    · exact le_max_left _ _
    · exact le_trans (ih htl) (le_max_right _ _)

private lemma PTree.heightList_le {cs : List PTree} {h : ℕ} (hall : ∀ c ∈ cs, c.height ≤ h) :
    PTree.heightList cs ≤ h := by
  induction cs with
  | nil => simp [PTree.heightList]
  | cons x xs ih =>
    simp only [PTree.heightList]
    exact max_le (hall x (List.mem_cons_self ..)) (ih fun c hc => hall c (List.mem_cons_of_mem _ hc))

private lemma PTree.deriv_length (t : PTree) : t.deriv.length = t.size := by
  induction t using PTree.ind with
  | hterm _ => rfl
  | hnode rIdx lhs cs ih =>
    simp only [PTree.deriv, PTree.size, List.length_cons]
    have hlist : (PTree.derivList cs).length = PTree.sizeList cs := by
      induction cs with
      | nil => rfl
      | cons c rest ihr =>
        simp only [PTree.derivList, PTree.sizeList, List.length_append]
        rw [ih c (List.mem_cons_self ..), ihr (fun x hx => ih x (List.mem_cons_of_mem _ hx))]
    omega

private lemma PTree.valid_deriv_lt (rules : List EncRule) (t : PTree) (ht : t.Valid rules) :
    ∀ r ∈ t.deriv, r < rules.length := by
  induction t using PTree.ind with
  | hterm _ => simp [PTree.deriv]
  | hnode rIdx lhs cs ih =>
    rcases ht with ⟨hr, _, _, hvcs⟩
    rw [PTree.validList_iff] at hvcs
    intro r hmem
    simp only [PTree.deriv, List.mem_cons] at hmem
    rcases hmem with rfl | hrest
    · exact hr
    · have hlist : ∀ l : List PTree, (∀ c ∈ l, ∀ x ∈ c.deriv, x < rules.length) →
          ∀ x ∈ PTree.derivList l, x < rules.length := by
        intro l
        induction l with
        | nil => intro _ x hx; cases hx
        | cons c rest ihr =>
          intro hall x hx
          simp only [PTree.derivList, List.mem_append] at hx
          rcases hx with hx1 | hx2
          · exact hall c (List.mem_cons_self ..) x hx1
          · exact ihr (fun y hy => hall y (List.mem_cons_of_mem _ hy)) x hx2
      exact hlist cs (fun c hc => ih c hc (hvcs c hc)) r hrest

private lemma PTree.size_le_sizeBound (rules : List EncRule) (t : PTree) (ht : t.Valid rules) :
    t.size ≤ sizeBound (maxRhs rules) t.height := by
  induction t using PTree.ind with
  | hterm _ => simp [PTree.size, PTree.height, sizeBound]
  | hnode rIdx lhs cs ih =>
    rcases ht with ⟨hr, _, hmap, hvcs⟩
    rw [PTree.validList_iff] at hvcs
    simp only [PTree.size, PTree.height]
    have hlen : cs.length ≤ maxRhs rules := by
      have h1 : cs.length = (rules[rIdx]).2.length := by
        have := congrArg List.length hmap
        simpa using this
      rw [h1]
      exact length_le_maxRhs (List.getElem_mem hr)
    have hsum : PTree.sizeList cs ≤ cs.length * sizeBound (maxRhs rules) (PTree.heightList cs) := by
      have aux : ∀ l : List PTree,
          (∀ c ∈ l, c.size ≤ sizeBound (maxRhs rules) (PTree.heightList cs)) →
          PTree.sizeList l ≤ l.length * sizeBound (maxRhs rules) (PTree.heightList cs) := by
        intro l
        induction l with
        | nil => intro _; simp [PTree.sizeList]
        | cons c rest ihr =>
          intro hall
          simp only [PTree.sizeList, List.length_cons, Nat.succ_mul]
          have hc := hall c (List.mem_cons_self ..)
          have hrest := ihr (fun x hx => hall x (List.mem_cons_of_mem _ hx))
          omega
      exact aux cs fun c hc =>
        le_trans (ih c hc (hvcs c hc)) (sizeBound_mono (PTree.height_le_heightList hc))
    have hmul := Nat.mul_le_mul_right (sizeBound (maxRhs rules) (PTree.heightList cs)) hlen
    have hsb : sizeBound (maxRhs rules) (1 + PTree.heightList cs) =
        1 + maxRhs rules * sizeBound (maxRhs rules) (PTree.heightList cs) := by
      rw [Nat.add_comm]
      rfl
    omega

/-! ### Leftmost Derivation Soundness and Completeness for Parse Trees -/

private lemma leftmostStep_append_right {rules : List EncRule} {u v tail : List EncSym} {rIdx : ℕ}
    (h : LeftmostStep rules u rIdx v) :
    LeftmostStep rules (u ++ tail) rIdx (v ++ tail) := by
  cases h with
  | apply pre rIdx hr rest =>
    simpa [List.append_assoc] using LeftmostStep.apply pre rIdx hr (rest ++ tail)

private lemma leftmostStep_append_left_term {rules : List EncRule} {w : List ℕ}
    {u v : List EncSym} {rIdx : ℕ} (h : LeftmostStep rules u rIdx v) :
    LeftmostStep rules (w.map Sum.inl ++ u) rIdx (w.map Sum.inl ++ v) := by
  cases h with
  | apply pre rIdx hr rest =>
    have h1 : w.map Sum.inl ++ (pre.map Sum.inl ++ Sum.inr (rules[rIdx]).1 :: rest) =
        (w ++ pre).map Sum.inl ++ Sum.inr (rules[rIdx]).1 :: rest := by
      simp [List.map_append, List.append_assoc]
    have h2 : w.map Sum.inl ++ (pre.map Sum.inl ++ (rules[rIdx]).2 ++ rest) =
        (w ++ pre).map Sum.inl ++ (rules[rIdx]).2 ++ rest := by
      simp [List.map_append, List.append_assoc]
    rw [h1, h2]
    exact LeftmostStep.apply (w ++ pre) rIdx hr rest

private lemma isLeftmostDeriv_trans {rules : List EncRule} {ds1 ds2 : List ℕ}
    {u v z : List EncSym}
    (h1 : IsLeftmostDeriv rules ds1 u v) (h2 : IsLeftmostDeriv rules ds2 v z) :
    IsLeftmostDeriv rules (ds1 ++ ds2) u z := by
  induction h1 with
  | nil _ => simpa using h2
  | cons rIdx ds u v w hstep _ ih =>
    exact IsLeftmostDeriv.cons rIdx (ds ++ ds2) u v z hstep (ih h2)

private lemma isLeftmostDeriv_append_right {rules : List EncRule} {ds : List ℕ}
    {u v tail : List EncSym} (h : IsLeftmostDeriv rules ds u v) :
    IsLeftmostDeriv rules ds (u ++ tail) (v ++ tail) := by
  induction h with
  | nil _ => exact IsLeftmostDeriv.nil _
  | cons rIdx ds u v z hstep _ ih =>
    exact IsLeftmostDeriv.cons rIdx ds _ _ _ (leftmostStep_append_right hstep) ih

private lemma isLeftmostDeriv_append_left_term {rules : List EncRule} {w : List ℕ}
    {ds : List ℕ} {u v : List EncSym} (h : IsLeftmostDeriv rules ds u v) :
    IsLeftmostDeriv rules ds (w.map Sum.inl ++ u) (w.map Sum.inl ++ v) := by
  induction h with
  | nil _ => exact IsLeftmostDeriv.nil _
  | cons rIdx ds u v z hstep _ ih =>
    exact IsLeftmostDeriv.cons rIdx ds _ _ _ (leftmostStep_append_left_term hstep) ih

private lemma PTree.valid_to_deriv (rules : List EncRule) (t : PTree) (ht : t.Valid rules) :
    IsLeftmostDeriv rules t.deriv [t.sym] (t.yield.map Sum.inl) := by
  induction t using PTree.ind with
  | hterm x =>
    simpa [PTree.deriv, PTree.sym, PTree.yield] using IsLeftmostDeriv.nil [Sum.inl x]
  | hnode rIdx lhs cs ih =>
    rcases ht with ⟨hr, hlhs, hmap, hvcs⟩
    rw [PTree.validList_iff] at hvcs
    have hfirst : LeftmostStep rules [Sum.inr lhs] rIdx (cs.map PTree.sym) := by
      rw [hmap, ← hlhs]
      simpa using LeftmostStep.apply [] rIdx hr []
    have hrest : ∀ l : List PTree,
        (∀ c ∈ l, IsLeftmostDeriv rules c.deriv [c.sym] (c.yield.map Sum.inl)) →
        IsLeftmostDeriv rules (PTree.derivList l) (l.map PTree.sym)
          ((PTree.yieldList l).map Sum.inl) := by
      intro l
      induction l with
      | nil => intro _; exact IsLeftmostDeriv.nil []
      | cons c rest ihr =>
        intro hall
        simp only [PTree.derivList, List.map_cons, PTree.yieldList, List.map_append]
        have hc := hall c (List.mem_cons_self ..)
        have htl := ihr (fun x hx => hall x (List.mem_cons_of_mem _ hx))
        have h1 : IsLeftmostDeriv rules c.deriv ([c.sym] ++ rest.map PTree.sym)
            (c.yield.map Sum.inl ++ rest.map PTree.sym) :=
          isLeftmostDeriv_append_right hc
        have h2 : IsLeftmostDeriv rules (PTree.derivList rest)
            (c.yield.map Sum.inl ++ rest.map PTree.sym)
            (c.yield.map Sum.inl ++ (PTree.yieldList rest).map Sum.inl) :=
          isLeftmostDeriv_append_left_term htl
        simpa using isLeftmostDeriv_trans h1 h2
    exact IsLeftmostDeriv.cons rIdx (PTree.derivList cs) [Sum.inr lhs] (cs.map PTree.sym)
      ((PTree.yieldList cs).map Sum.inl) hfirst (hrest cs fun c hc => ih c hc (hvcs c hc))

private lemma split_map_append {α β : Type*} {f : α → β} {l : List α} {b1 b2 : List β}
    (h : l.map f = b1 ++ b2) :
    ∃ l1 l2, l = l1 ++ l2 ∧ l1.map f = b1 ∧ l2.map f = b2 := by
  refine ⟨l.take b1.length, l.drop b1.length, (List.take_append_drop _ _).symm, ?_, ?_⟩
  · rw [List.map_take, h, List.take_left]
  · rw [List.map_drop, h, List.drop_left]

private lemma derivList_eq_nil_of_map_sym_inl {cs : List PTree} {pre : List ℕ}
    (h : cs.map PTree.sym = pre.map Sum.inl) : PTree.derivList cs = [] := by
  induction cs generalizing pre with
  | nil => rfl
  | cons c rest ih =>
    cases pre with
    | nil => simp at h
    | cons t tl =>
      simp only [List.map_cons, List.cons.injEq] at h
      have hc : c.deriv = [] := by
        cases c with
        | term _ => rfl
        | node _ _ _ => simp [PTree.sym] at h
      simp [PTree.derivList, hc, ih h.2]

private lemma deriv_to_ptreeList (rules : List EncRule) (ds : List ℕ) (u : List EncSym)
    (w : List ℕ) (h : IsLeftmostDeriv rules ds u (w.map Sum.inl)) :
    ∃ cs : List PTree,
      cs.map PTree.sym = u ∧
      PTree.yieldList cs = w ∧
      PTree.derivList cs = ds ∧
      PTree.ValidList rules cs := by
  generalize hz : w.map Sum.inl = z at h
  induction h generalizing w with
  | nil _ =>
    subst hz
    refine ⟨w.map PTree.term, ?_, ?_, ?_, ?_⟩
    · simp [PTree.sym]
    · induction w with
      | nil => rfl
      | cons t tl ihw => simp [PTree.yieldList, PTree.yield, ihw]
    · induction w with
      | nil => rfl
      | cons t tl ihw => simp [PTree.derivList, PTree.deriv, ihw]
    · rw [PTree.validList_iff]
      intro c hc
      simp only [List.mem_map] at hc
      rcases hc with ⟨t, _, rfl⟩
      trivial
  | cons rIdx ds u v z hstep hrest ih =>
    rcases ih w hz with ⟨cs, hcs_sym, hcs_yield, hcs_deriv, hcs_valid⟩
    cases hstep with
    | apply pre rIdx hr rest =>
      rw [List.append_assoc] at hcs_sym
      rcases split_map_append hcs_sym with ⟨cs1, cs23, hcs123, hsym1, hsym23⟩
      rcases split_map_append hsym23 with ⟨cs2, cs3, hcs23, hsym2, hsym3⟩
      subst hcs23
      subst hcs123
      rw [PTree.validList_iff] at hcs_valid
      have hnode_valid : (PTree.node rIdx (rules[rIdx]).1 cs2).Valid rules := by
        refine ⟨hr, rfl, hsym2, ?_⟩
        rw [PTree.validList_iff]
        intro c hc
        exact hcs_valid c (List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inl hc))))
      refine ⟨cs1 ++ PTree.node rIdx (rules[rIdx]).1 cs2 :: cs3, ?_, ?_, ?_, ?_⟩
      · simp [hsym1, hsym3, PTree.sym]
      · simp only [PTree.yieldList_append, PTree.yieldList, PTree.yield] at hcs_yield ⊢
        simpa [List.append_assoc] using hcs_yield
      · have hnil1 := derivList_eq_nil_of_map_sym_inl hsym1
        simp only [PTree.derivList_append, PTree.derivList, PTree.deriv, hnil1, List.nil_append] at hcs_deriv ⊢
        rw [← hcs_deriv]
        rfl
      · rw [PTree.validList_iff]
        intro c hc
        simp only [List.mem_append, List.mem_cons] at hc
        rcases hc with hc1 | rfl | hc3
        · exact hcs_valid c (List.mem_append.mpr (Or.inl hc1))
        · exact hnode_valid
        · exact hcs_valid c (List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inr hc3))))

private lemma deriv_to_ptree (G : EncCFG) (w ds : List ℕ) (h : ds ∈ leftmostDerivs G w) :
    ∃ t : PTree,
      t.Valid G.rules ∧ t.sym = Sum.inr G.start ∧ t.yield = w ∧ t.deriv = ds := by
  rcases deriv_to_ptreeList G.rules ds [Sum.inr G.start] w h with
    ⟨cs, hsym, hyield, hderiv, hvalid⟩
  cases cs with
  | nil => simp at hsym
  | cons t rest =>
    cases rest with
    | nil =>
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hsym
      simp only [PTree.yieldList, List.append_nil] at hyield
      simp only [PTree.derivList, List.append_nil] at hderiv
      exact ⟨t, hvalid.1, hsym, hyield, hderiv⟩
    | cons _ _ => simp at hsym

/-! ### Part 4: Pumping Lemma and Height Bound -/

private def HasHole (rules : List EncRule) (t : PTree) (A : ℕ) (u : List ℕ) : Prop :=
  ∀ x : PTree, x.Valid rules → x.sym = Sum.inr A → x.yield = u →
    ∃ t' : PTree, t'.Valid rules ∧ t'.sym = t.sym ∧ t'.yield = t.yield ∧ x.size ≤ t'.size

private def Pumpable (rules : List EncRule) (t : PTree) : Prop :=
  ∀ n : ℕ, ∃ t' : PTree, t'.Valid rules ∧ t'.sym = t.sym ∧ t'.yield = t.yield ∧ n ≤ t'.size

private lemma replace_child (rules : List EncRule) (rIdx B : ℕ) (cs : List PTree)
    (ht : (PTree.node rIdx B cs).Valid rules) {c c' : PTree} (hc : c ∈ cs)
    (hc'_valid : c'.Valid rules) (hc'_sym : c'.sym = c.sym) (hc'_yield : c'.yield = c.yield) :
    ∃ t' : PTree,
      t'.Valid rules ∧
      t'.sym = Sum.inr B ∧
      t'.yield = (PTree.node rIdx B cs).yield ∧
      1 + c'.size ≤ t'.size := by
  rcases List.append_of_mem hc with ⟨l1, l2, rfl⟩
  rcases ht with ⟨hr, hB, hmap, hvcs⟩
  rw [PTree.validList_iff] at hvcs
  refine ⟨PTree.node rIdx B (l1 ++ c' :: l2), ?_, rfl, ?_, ?_⟩
  · refine ⟨hr, hB, ?_, ?_⟩
    · simp only [List.map_append, List.map_cons, hc'_sym]
      simpa [List.map_append, List.map_cons] using hmap
    · rw [PTree.validList_iff]
      intro x hx
      simp only [List.mem_append, List.mem_cons] at hx
      rcases hx with h1 | rfl | h2
      · exact hvcs x (List.mem_append.mpr (Or.inl h1))
      · exact hc'_valid
      · exact hvcs x (List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ h2)))
  · simp [PTree.yield, PTree.yieldList_append, PTree.yieldList, hc'_yield]
  · simp only [PTree.size, PTree.sizeList_append, PTree.sizeList]
    omega

private lemma hasHole_of_appears (rules : List EncRule) (t : PTree) (ht : t.Valid rules)
    (A : ℕ) (u : List ℕ) (happ : t.Appears A u) : HasHole rules t A u := by
  induction t using PTree.ind with
  | hterm _ => cases happ
  | hnode rIdx B cs ih =>
    rcases happ with ⟨rfl, hyield⟩ | hlist
    · intro x hx hsym hxy
      exact ⟨x, hx, hsym, by simpa [PTree.yield] using hxy.trans hyield.symm, le_rfl⟩
    · rw [PTree.appearsList_iff] at hlist
      rcases hlist with ⟨c, hc, happc⟩
      have hvc : c.Valid rules := (PTree.validList_iff rules cs).mp ht.2.2.2 c hc
      have hholec := ih c hc hvc happc
      intro x hx hsym hxy
      rcases hholec x hx hsym hxy with ⟨c', hc'v, hc's, hc'y, hc'sz⟩
      rcases replace_child rules rIdx B cs ht hc hc'v hc's hc'y with ⟨t', ht'v, ht's, ht'y, ht'sz⟩
      exact ⟨t', ht'v, ht's, ht'y, by omega⟩

private lemma pumpable_of_child (rules : List EncRule) (rIdx B : ℕ) (cs : List PTree)
    (ht : (PTree.node rIdx B cs).Valid rules) {c : PTree} (hc : c ∈ cs)
    (hp : Pumpable rules c) : Pumpable rules (PTree.node rIdx B cs) := by
  intro n
  rcases hp n with ⟨c', hc'v, hc's, hc'y, hc'sz⟩
  rcases replace_child rules rIdx B cs ht hc hc'v hc's hc'y with ⟨t', ht'v, ht's, ht'y, ht'sz⟩
  exact ⟨t', ht'v, ht's, ht'y, by omega⟩

private lemma pumpable_of_self_child (rules : List EncRule) (rIdx A : ℕ) (cs : List PTree)
    (ht : (PTree.node rIdx A cs).Valid rules) {c : PTree} (hc : c ∈ cs)
    (hhole : HasHole rules c A (PTree.node rIdx A cs).yield) :
    Pumpable rules (PTree.node rIdx A cs) := by
  intro n
  induction n with
  | zero => exact ⟨PTree.node rIdx A cs, ht, rfl, rfl, Nat.zero_le _⟩
  | succ k ih =>
    rcases ih with ⟨x, hxv, hxs, hxy, hxsz⟩
    rcases hhole x hxv hxs hxy with ⟨c', hc'v, hc's, hc'y, hc'sz⟩
    rcases replace_child rules rIdx A cs ht hc hc'v hc's hc'y with ⟨t', ht'v, ht's, ht'y, ht'sz⟩
    exact ⟨t', ht'v, ht's, ht'y, by omega⟩

private lemma height_le_or_pumpable (rules : List EncRule) (t : PTree) (ht : t.Valid rules) :
    ∀ S : Finset (ℕ × List ℕ),
      (∀ A u, t.Appears A u → (A, u) ∈ S) →
      t.height ≤ S.card ∨ Pumpable rules t := by
  induction t using PTree.ind with
  | hterm _ =>
    intro S _
    left
    exact Nat.zero_le _
  | hnode rIdx A cs ih =>
    intro S hS
    by_cases hrep : ∃ c ∈ cs, c.Appears A (PTree.yieldList cs)
    · right
      rcases hrep with ⟨c, hc, happc⟩
      have hvc : c.Valid rules := (PTree.validList_iff rules cs).mp ht.2.2.2 c hc
      exact pumpable_of_self_child rules rIdx A cs ht hc
        (hasHole_of_appears rules c hvc A (PTree.yieldList cs) happc)
    · push Not at hrep
      have hmemS : (A, PTree.yieldList cs) ∈ S :=
        hS A (PTree.yieldList cs) (Or.inl ⟨rfl, rfl⟩)
      have hcard_pos : 1 ≤ S.card := Finset.one_le_card.mpr ⟨_, hmemS⟩
      let S' := S.erase (A, PTree.yieldList cs)
      have hS'_card : S'.card = S.card - 1 := Finset.card_erase_of_mem hmemS
      by_cases hchild_pump : ∃ c ∈ cs, Pumpable rules c
      · right
        rcases hchild_pump with ⟨c, hc, hpc⟩
        exact pumpable_of_child rules rIdx A cs ht hc hpc
      · push Not at hchild_pump
        left
        have hch : ∀ c ∈ cs, c.height ≤ S'.card := by
          intro c hc
          have hvc : c.Valid rules := (PTree.validList_iff rules cs).mp ht.2.2.2 c hc
          have hsub : ∀ B u, c.Appears B u → (B, u) ∈ S' := by
            intro B u hBu
            refine Finset.mem_erase.mpr ⟨?_, hS B u (Or.inr ((PTree.appearsList_iff cs B u).mpr ⟨c, hc, hBu⟩))⟩
            intro hEq
            rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
            exact hrep c hc hBu
          rcases ih c hc hvc S' hsub with hle | hp
          · exact hle
          · exact (hchild_pump c hc hp).elim
        have hmax : PTree.heightList cs ≤ S'.card := PTree.heightList_le hch
        simp only [PTree.height]
        omega

private lemma yield_infix_yieldList {c : PTree} {cs : List PTree} (hc : c ∈ cs) :
    c.yield <:+: PTree.yieldList cs := by
  rcases List.append_of_mem hc with ⟨l1, l2, rfl⟩
  refine ⟨PTree.yieldList l1, PTree.yieldList l2, ?_⟩
  simp [PTree.yieldList_append, PTree.yieldList, List.append_assoc]

private lemma appears_mem_bounds (G : EncCFG) (hG : ValidCFG G) (t : PTree)
    (ht : t.Valid G.rules) :
    ∀ A u, t.Appears A u → A < G.numN ∧ u <:+: t.yield := by
  induction t using PTree.ind with
  | hterm _ => intro A u h; cases h
  | hnode rIdx B cs ih =>
    intro A u happ
    rcases ht with ⟨hr, hB, _, hvcs⟩
    rw [PTree.validList_iff] at hvcs
    rcases happ with ⟨rfl, rfl⟩ | hlist
    · refine ⟨?_, List.infix_refl _⟩
      have hrule := hG.2.2 (G.rules[rIdx]) (List.getElem_mem hr)
      rw [← hB]
      exact hrule.1
    · rw [PTree.appearsList_iff] at hlist
      rcases hlist with ⟨c, hc, hcu⟩
      rcases ih c hc (hvcs c hc) A u hcu with ⟨hA, hinf⟩
      exact ⟨hA, hinf.trans (yield_infix_yieldList hc)⟩

private def infixesFinset (w : List ℕ) : Finset (List ℕ) :=
  ((Finset.range (w.length + 1)) ×ˢ (Finset.range (w.length + 1))).image
    (fun p => (w.drop p.1).take p.2)

private lemma mem_infixesFinset {w u : List ℕ} (h : u <:+: w) : u ∈ infixesFinset w := by
  rcases h with ⟨p, q, hpq⟩
  unfold infixesFinset
  rw [Finset.mem_image]
  refine ⟨(p.length, u.length), ?_, ?_⟩
  · rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
    have hlen : w.length = p.length + u.length + q.length := by
      rw [← hpq]; simp [Nat.add_assoc]
    omega
  · rw [← hpq, List.append_assoc, List.drop_left, List.take_left]

private lemma card_infixesFinset_le (w : List ℕ) :
    (infixesFinset w).card ≤ (w.length + 1) * (w.length + 1) := by
  unfold infixesFinset
  calc ((Finset.range (w.length + 1) ×ˢ Finset.range (w.length + 1)).image _).card
      ≤ (Finset.range (w.length + 1) ×ˢ Finset.range (w.length + 1)).card := Finset.card_image_le
    _ = (w.length + 1) * (w.length + 1) := by simp

private lemma not_pumpable_of_finite (G : EncCFG) (hf : FiniteAmbiguity G) (w : List ℕ)
    (t : PTree) (hsym : t.sym = Sum.inr G.start) (hyield : t.yield = w) :
    ¬ Pumpable G.rules t := by
  intro hp
  have hfin := hf w
  let M : ℕ := hfin.toFinset.sup List.length
  rcases hp (M + 1) with ⟨t', ht'v, ht's, ht'y, ht'sz⟩
  have hmem : t'.deriv ∈ leftmostDerivs G w := by
    have hd := PTree.valid_to_deriv G.rules t' ht'v
    rw [ht's, hsym, ht'y, hyield] at hd
    exact hd
  have hle : t'.deriv.length ≤ M :=
    Finset.le_sup (f := List.length) (hfin.mem_toFinset.mpr hmem)
  rw [PTree.deriv_length] at hle
  omega

private lemma deriv_length_le_maxSteps (G : EncCFG) (hG : ValidCFG G) (hf : FiniteAmbiguity G)
    (w ds : List ℕ) (h : ds ∈ leftmostDerivs G w) :
    ds.length ≤ maxSteps G w ∧ ∀ r ∈ ds, r < G.rules.length := by
  rcases deriv_to_ptree G w ds h with ⟨t, htv, hts, hty, rfl⟩
  refine ⟨?_, PTree.valid_deriv_lt G.rules t htv⟩
  let S : Finset (ℕ × List ℕ) := (Finset.range G.numN) ×ˢ (infixesFinset w)
  have hS_mem : ∀ A u, t.Appears A u → (A, u) ∈ S := by
    intro A u happ
    rcases appears_mem_bounds G hG t htv A u happ with ⟨hA, hinf⟩
    rw [hty] at hinf
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr hA, mem_infixesFinset hinf⟩
  have hheight : t.height ≤ S.card := by
    rcases height_le_or_pumpable G.rules t htv S hS_mem with hle | hp
    · exact hle
    · exact (not_pumpable_of_finite G hf w t hts hty hp).elim
  have hScard : S.card ≤ heightBound G w := by
    unfold S heightBound
    rw [Finset.card_product, Finset.card_range]
    calc G.numN * (infixesFinset w).card
        ≤ G.numN * ((w.length + 1) * (w.length + 1)) :=
          Nat.mul_le_mul_left G.numN (card_infixesFinset_le w)
      _ = G.numN * (w.length + 1) * (w.length + 1) := by ring
  rw [PTree.deriv_length]
  exact le_trans (PTree.size_le_sizeBound G.rules t htv)
    (sizeBound_mono (le_trans hheight hScard))

private lemma countDerivs_eq_ncard (G : EncCFG) (hG : ValidCFG G) (hf : FiniteAmbiguity G)
    (w : List ℕ) :
    countDerivs G w = (leftmostDerivs G w).ncard := by
  let L := allLists G.rules.length (maxSteps G w)
  let F := L.filter (fun ds => isDerivStep ((G.rules, G.start, w), ds))
  have hcount : countDerivs G w = F.length := by
    unfold countDerivs
    simpa [L, F] using
      foldl_count_bool (fun ds => isDerivStep ((G.rules, G.start, w), ds)) L 0
  have hF_nodup : F.Nodup := (nodup_allLists G.rules.length (maxSteps G w)).filter _
  have hset : leftmostDerivs G w = (F.toFinset : Set (List ℕ)) := by
    ext ds
    simp only [Finset.mem_coe, List.mem_toFinset, F, List.mem_filter, isDerivStep,
      decide_eq_true_eq, simDeriv_eq_some]
    constructor
    · intro hmem
      exact ⟨(mem_allLists G.rules.length (maxSteps G w) ds).mpr
        (deriv_length_le_maxSteps G hG hf w ds hmem), hmem⟩
    · intro h
      exact h.2
  rw [hcount, hset, Set.ncard_coe_finset, List.toFinset_card_of_nodup hF_nodup]

end OMA.CFGMultiplicityR1H1

theorem OMA.solution : OMA.R_cfg_multiplicity_equivalence_R1.H1 := by
  refine ⟨OMA.CFGMultiplicityR1H1.testFn, OMA.CFGMultiplicityR1H1.computable_testFn, ?_⟩
  intro G J hG hJ fG fJ k
  dsimp only
  rw [OMA.R_cfg_multiplicity_equivalence_R1.collisions, OMA.CFGMultiplicityR1H1.testFn_eq_true]
  constructor
  · intro h i hi
    have heq := h i hi
    rw [OMA.CFGMultiplicityR1H1.countDerivs_eq_ncard G hG fG,
      OMA.CFGMultiplicityR1H1.countDerivs_eq_ncard J hJ fJ] at heq
    exact_mod_cast heq
  · intro h i hi
    rw [OMA.CFGMultiplicityR1H1.countDerivs_eq_ncard G hG fG,
      OMA.CFGMultiplicityR1H1.countDerivs_eq_ncard J hJ fJ]
    exact_mod_cast h i hi
