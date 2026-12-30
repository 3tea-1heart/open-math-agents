import OMAReductions.R_mo_408178_R1

-- Step mo-408178.R1.H2: hypothesis H2 of reduction mo-408178.R1
-- Credit: @ordinarybob
-- Transfinite back-and-forth of length omega_1 using countable partial elementary
-- extension: index steps by WithBot (aleph_1.ord.ToType x_lex Bool), build an
-- elementary correspondence G : J -> N x N by well-founded recursion, and extract
-- an L-automorphism sigma : N ≃[L] N mapping a to b.

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure Cardinal Ordinal

private lemma restrict_elem_iff {L : FirstOrder.Language.{0, 0}} {N : Type} [L.Structure N]
    {α β : Type} [DecidableEq α] (φ : L.Formula α) (f : φ.freeVarFinset → β)
    (u₁ u₂ : α → N) (v₁ v₂ : β → N)
    (h1 : ∀ x : φ.freeVarFinset, v₁ (f x) = u₁ x.1)
    (h2 : ∀ x : φ.freeVarFinset, v₂ (f x) = u₂ x.1)
    (heq : Formula.Realize (φ.restrictFreeVar f : L.Formula β) v₁ ↔
      Formula.Realize (φ.restrictFreeVar f : L.Formula β) v₂) :
    φ.Realize u₁ ↔ φ.Realize u₂ := by
  have r1 : Formula.Realize (φ.restrictFreeVar f : L.Formula β) v₁ ↔ φ.Realize u₁ :=
    BoundedFormula.realize_restrictFreeVar u₁ h1
  have r2 : Formula.Realize (φ.restrictFreeVar f : L.Formula β) v₂ ↔ φ.Realize u₂ :=
    BoundedFormula.realize_restrictFreeVar u₂ h2
  exact r1.symm.trans (heq.trans r2)

theorem OMA.solution : OMA.R_mo_408178_R1.H2 := by
  intro L N _ hcard hext a b hab
  classical
  have : Nonempty N := ⟨a⟩
  let α := (Cardinal.aleph.{0} 1).ord.ToType
  have hα_card : Cardinal.mk α = Cardinal.aleph.{0} 1 := Cardinal.mk_ord_toType _
  have hIio_countable : ∀ x : α, Countable {y : α // y < x} := by
    intro x
    have hlt : Cardinal.mk (Set.Iio x) < Order.succ ℵ₀ :=
      (Cardinal.mk_Iio_lt x (by simp [α])).trans_eq (by
        rw [hα_card, ← Cardinal.aleph_zero, Cardinal.succ_aleph, zero_add])
    exact Cardinal.mk_le_aleph0_iff.mp (Order.lt_succ_iff.mp hlt)
  have hle : Cardinal.mk N ≤ Cardinal.mk α := by
    rw [hα_card]
    exact hcard
  obtain ⟨inj⟩ : Nonempty (N ↪ α) := hle
  let enum : α → N := Function.invFun inj
  have henum : Function.Surjective enum := fun x =>
    ⟨inj x, Function.leftInverse_invFun inj.injective x⟩
  let J := WithBot (α ×ₗ Bool)
  have hJ_countable : ∀ j : J, Countable {i : J // i < j} := by
    intro j
    induction j using WithBot.recBotCoe with
    | bot =>
      have : IsEmpty {i : J // i < (⊥ : J)} := ⟨fun ⟨_, hi⟩ => not_lt_bot hi⟩
      infer_instance
    | coe p =>
      let x : α := (ofLex p).1
      have : Countable {y : α // y < x} := hIio_countable x
      let enc : {i : J // i < (p : J)} → Option (Option {y : α // y < x} × Bool) := fun i =>
        match i.1 with
        | none => none
        | some q =>
          if hlt : (ofLex q).1 < x then
            some (some ⟨(ofLex q).1, hlt⟩, (ofLex q).2)
          else
            some (none, (ofLex q).2)
      have henc_inj : Function.Injective enc := by
        rintro ⟨i₁, hi₁⟩ ⟨i₂, hi₂⟩ hEq
        apply Subtype.ext
        cases i₁ with
        | none =>
          cases i₂ with
          | none => rfl
          | some q₂ =>
            dsimp only [enc] at hEq
            split_ifs at hEq <;> cases hEq
        | some q₁ =>
          cases i₂ with
          | none =>
            dsimp only [enc] at hEq
            split_ifs at hEq <;> cases hEq
          | some q₂ =>
            have hle₁ : (ofLex q₁).1 ≤ x := by
              have hlt₁ : q₁ < p := WithBot.coe_lt_coe.mp hi₁
              rcases Prod.Lex.lt_iff.mp hlt₁ with h | ⟨h, _⟩
              · exact le_of_lt h
              · exact le_of_eq h
            have hle₂ : (ofLex q₂).1 ≤ x := by
              have hlt₂ : q₂ < p := WithBot.coe_lt_coe.mp hi₂
              rcases Prod.Lex.lt_iff.mp hlt₂ with h | ⟨h, _⟩
              · exact le_of_lt h
              · exact le_of_eq h
            dsimp only [enc] at hEq
            split_ifs at hEq with h₁ h₂ h₂
            · simp only [Option.some.injEq, Prod.mk.injEq, Subtype.mk.injEq] at hEq
              have hfst : (ofLex q₁).1 = (ofLex q₂).1 := hEq.1
              have hsnd : (ofLex q₁).2 = (ofLex q₂).2 := hEq.2
              exact congrArg Option.some (ofLex.injective (Prod.ext hfst hsnd))
            · simp at hEq
            · simp at hEq
            · simp only [Option.some.injEq, Prod.mk.injEq] at hEq
              have hx₁ : (ofLex q₁).1 = x := le_antisymm hle₁ (not_lt.mp h₁)
              have hx₂ : (ofLex q₂).1 = x := le_antisymm hle₂ (not_lt.mp h₂)
              exact congrArg Option.some (ofLex.injective (Prod.ext (hx₁.trans hx₂.symm) hEq.2))
      exact henc_inj.countable
  let IsElemLt (j : J) (H : ∀ i : J, i < j → N × N) : Prop :=
    ∀ φ : L.Formula {i : J // i < j},
      φ.Realize (fun i => (H i.1 i.2).1) ↔ φ.Realize (fun i => (H i.1 i.2).2)
  let step : ∀ j : J, (∀ i : J, i < j → N × N) → N × N :=
    WithBot.recBotCoe (fun _ => (a, b)) fun p H =>
      if hH : IsElemLt (p : J) H then
        letI : Countable {i : J // i < (p : J)} := hJ_countable (p : J)
        match (ofLex p).2 with
        | false =>
          (enum (ofLex p).1,
            Classical.choose (hext {i : J // i < (p : J)}
              (fun i => (H i.1 i.2).1) (fun i => (H i.1 i.2).2) hH (enum (ofLex p).1)))
        | true =>
          (Classical.choose (hext {i : J // i < (p : J)}
              (fun i => (H i.1 i.2).2) (fun i => (H i.1 i.2).1) (fun φ => (hH φ).symm)
              (enum (ofLex p).1)),
            enum (ofLex p).1)
      else (a, b)
  let G : J → N × N := wellFounded_lt.fix step
  have hG : ∀ j : J, G j = step j (fun i _ => G i) := wellFounded_lt.fix_eq step
  have hElem : ∀ j : J,
      IsElemLt j (fun i _ => G i) ∧
      ∀ φ : L.Formula {i : J // i ≤ j},
        φ.Realize (fun i => (G i.1).1) ↔ φ.Realize (fun i => (G i.1).2) := by
    intro j
    refine wellFounded_lt.induction
      (C := fun j => IsElemLt j (fun i _ => G i) ∧
        ∀ φ : L.Formula {i : J // i ≤ j},
          φ.Realize (fun i => (G i.1).1) ↔ φ.Realize (fun i => (G i.1).2)) j fun j ih => ?_
    have hLt : IsElemLt j (fun i _ => G i) := by
      intro φ
      by_cases hS : φ.freeVarFinset.Nonempty
      · let m : {i : J // i < j} := φ.freeVarFinset.max' hS
        let f : φ.freeVarFinset → {i : J // i ≤ m.1} := fun x =>
          ⟨x.1.1, Finset.le_max' φ.freeVarFinset x.1 x.2⟩
        exact restrict_elem_iff φ f _ _ _ _ (fun _ => rfl) (fun _ => rfl)
          ((ih m.1 m.2).2 (φ.restrictFreeVar f))
      · let f : φ.freeVarFinset → Unit := fun _ => ()
        exact restrict_elem_iff φ f _ _ (fun _ => a) (fun _ => b)
          (fun x => False.elim (hS ⟨x.1, x.2⟩))
          (fun x => False.elim (hS ⟨x.1, x.2⟩))
          (hab (φ.restrictFreeVar f))
    refine ⟨hLt, ?_⟩
    intro φ
    cases j using WithBot.recBotCoe with
    | bot =>
      have hbot : G (⊥ : J) = (a, b) := hG ⊥
      have h1 : (fun i : {i : J // i ≤ (⊥ : J)} => (G i.1).1) = (fun _ : Unit => a) ∘ fun _ => () := by
        funext ⟨i, hi⟩
        have : i = ⊥ := le_bot_iff.mp hi
        subst this
        simp [hbot]
      have h2 : (fun i : {i : J // i ≤ (⊥ : J)} => (G i.1).2) = (fun _ : Unit => b) ∘ fun _ => () := by
        funext ⟨i, hi⟩
        have : i = ⊥ := le_bot_iff.mp hi
        subst this
        simp [hbot]
      rw [h1, h2, ← Formula.realize_relabel, ← Formula.realize_relabel]
      exact hab (φ.relabel fun _ => ())
    | coe p =>
      let e : {i : J // i ≤ (p : J)} → {i : J // i < (p : J)} ⊕ Unit := fun i =>
        if h : i.1 < (p : J) then Sum.inl ⟨i.1, h⟩ else Sum.inr ()
      have h1 : (fun i : {i : J // i ≤ (p : J)} => (G i.1).1) =
          Sum.elim (fun i : {i : J // i < (p : J)} => (G i.1).1) (fun _ => (G (p : J)).1) ∘ e := by
        funext ⟨i, hi⟩
        dsimp only [Function.comp_apply, e]
        split_ifs with hlt
        · rfl
        · have heq : i = (p : J) := le_antisymm hi (not_lt.mp hlt)
          subst heq
          rfl
      have h2 : (fun i : {i : J // i ≤ (p : J)} => (G i.1).2) =
          Sum.elim (fun i : {i : J // i < (p : J)} => (G i.1).2) (fun _ => (G (p : J)).2) ∘ e := by
        funext ⟨i, hi⟩
        dsimp only [Function.comp_apply, e]
        split_ifs with hlt
        · rfl
        · have heq : i = (p : J) := le_antisymm hi (not_lt.mp hlt)
          subst heq
          rfl
      rw [h1, h2, ← Formula.realize_relabel, ← Formula.realize_relabel]
      let ψ := φ.relabel e
      have hGp := hG (p : J)
      simp only [step, WithBot.recBotCoe_coe] at hGp
      rw [dif_pos hLt] at hGp
      cases hbool : (ofLex p).2
      · rw [hbool] at hGp
        dsimp only at hGp
        have hspec := Classical.choose_spec (hext {i : J // i < (p : J)}
          (fun i => (G i.1).1) (fun i => (G i.1).2) hLt (enum (ofLex p).1))
        rw [hGp]
        exact hspec ψ
      · rw [hbool] at hGp
        dsimp only at hGp
        have hspec := Classical.choose_spec (hext {i : J // i < (p : J)}
          (fun i => (G i.1).2) (fun i => (G i.1).1) (fun χ => (hLt χ).symm) (enum (ofLex p).1))
        rw [hGp]
        exact (hspec ψ).symm
  have hElemAll : ∀ φ : L.Formula J,
      φ.Realize (fun j => (G j).1) ↔ φ.Realize (fun j => (G j).2) := by
    intro φ
    by_cases hS : φ.freeVarFinset.Nonempty
    · let m : J := φ.freeVarFinset.max' hS
      let f : φ.freeVarFinset → {i : J // i ≤ m} := fun x =>
        ⟨x.1, Finset.le_max' φ.freeVarFinset x.1 x.2⟩
      exact restrict_elem_iff φ f _ _ _ _ (fun _ => rfl) (fun _ => rfl)
        ((hElem m).2 (φ.restrictFreeVar f))
    · let f : φ.freeVarFinset → Unit := fun _ => ()
      exact restrict_elem_iff φ f _ _ (fun _ => a) (fun _ => b)
        (fun x => False.elim (hS ⟨x.1, x.2⟩))
        (fun x => False.elim (hS ⟨x.1, x.2⟩))
        (hab (φ.restrictFreeVar f))
  have hSurj1 : Function.Surjective (fun j => (G j).1) := by
    intro y
    obtain ⟨x, rfl⟩ := henum y
    let p : α ×ₗ Bool := toLex (x, false)
    refine ⟨(p : J), ?_⟩
    have hGp := hG (p : J)
    simp only [step, WithBot.recBotCoe_coe] at hGp
    rw [dif_pos (hElem (p : J)).1] at hGp
    simp [p, hGp]
  have hSurj2 : Function.Surjective (fun j => (G j).2) := by
    intro y
    obtain ⟨x, rfl⟩ := henum y
    let p : α ×ₗ Bool := toLex (x, true)
    refine ⟨(p : J), ?_⟩
    have hGp := hG (p : J)
    simp only [step, WithBot.recBotCoe_coe] at hGp
    rw [dif_pos (hElem (p : J)).1] at hGp
    simp [p, hGp]
  have hEqIff : ∀ i j : J, (G i).1 = (G j).1 ↔ (G i).2 = (G j).2 := by
    intro i j
    simpa [Formula.realize_equal, Term.realize_var] using
      hElemAll ((Term.var i).equal (Term.var j))
  let toFun : N → N := fun x => (G (Classical.choose (hSurj1 x))).2
  let invFun : N → N := fun y => (G (Classical.choose (hSurj2 y))).1
  have htoFun : ∀ j : J, toFun (G j).1 = (G j).2 := fun j =>
    (hEqIff _ _).mp (Classical.choose_spec (hSurj1 (G j).1))
  have hinvFun : ∀ j : J, invFun (G j).2 = (G j).1 := fun j =>
    (hEqIff _ _).mpr (Classical.choose_spec (hSurj2 (G j).2))
  refine ⟨{
    toFun := toFun
    invFun := invFun
    left_inv := fun x => by
      obtain ⟨j, rfl⟩ := hSurj1 x
      rw [htoFun, hinvFun]
    right_inv := fun y => by
      obtain ⟨j, rfl⟩ := hSurj2 y
      rw [hinvFun, htoFun]
    map_fun' := fun {n} f xs => by
      choose js hjs using fun k : Fin n => hSurj1 (xs k)
      obtain ⟨j0, hj0⟩ := hSurj1 (funMap f xs)
      have h1 : funMap f (fun k => (G (js k)).1) = (G j0).1 := by
        simp [hjs, hj0]
      have h2 : funMap f (fun k => (G (js k)).2) = (G j0).2 := by
        have hform := hElemAll ((Term.func f (fun k => Term.var (js k))).equal (Term.var j0))
        simpa [Formula.realize_equal, Term.realize_func, Term.realize_var] using hform.mp h1
      rw [← hj0, htoFun j0, ← h2]
      congr 1
      funext k
      simp only [Function.comp_apply, ← hjs k, htoFun (js k)]
    map_rel' := fun {n} R xs => by
      choose js hjs using fun k : Fin n => hSurj1 (xs k)
      have hform := hElemAll (R.formula (fun k => Term.var (js k)))
      simp only [Formula.realize_rel, Term.realize_var] at hform
      have h1 : (fun k => (G (js k)).1) = xs := funext hjs
      have h2 : (fun k => (G (js k)).2) = toFun ∘ xs := by
        funext k
        simp only [Function.comp_apply, ← hjs k, htoFun (js k)]
      rw [h1, h2] at hform
      exact hform.symm
  }, ?_⟩
  have hbot : G (⊥ : J) = (a, b) := hG ⊥
  change toFun a = b
  rw [← show (G (⊥ : J)).1 = a from congrArg Prod.fst hbot, htoFun ⊥, hbot]
