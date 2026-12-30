import OMAStatements.S_arxiv_2504_16663

open OMA.S_arxiv_2504_16663

lemma cell_disj' {B : Type} [BooleanAlgebra B] {n : ℕ} (a : Fin (n + 1) → B)
    (ε ε' : Fin (n + 1) → Bool) (h : ε ≠ ε') : Disjoint (cell a ε) (cell a ε') := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  have h1 : cell a ε ≤ (if ε i then a i else (a i)ᶜ) := Finset.inf_le (f := fun i => if ε i then a i else (a i)ᶜ) (Finset.mem_univ i)
  have h2 : cell a ε' ≤ (if ε' i then a i else (a i)ᶜ) := Finset.inf_le (f := fun i => if ε' i then a i else (a i)ᶜ) (Finset.mem_univ i)
  refine Disjoint.mono h1 h2 ?_
  cases h3 : ε i <;> cases h4 : ε' i <;> simp_all [disjoint_compl_left, disjoint_compl_right]

lemma sup_disj' {B : Type} [BooleanAlgebra B] {n : ℕ} (a : Fin (n + 1) → B)
    (s t : Finset (Fin (n + 1) → Bool)) (h : Disjoint s t) :
    Disjoint (s.sup (cell a)) (t.sup (cell a)) := by
  rw [Finset.disjoint_sup_left]
  intro i hi
  rw [Finset.disjoint_sup_right]
  intro j hj
  exact cell_disj' a i j (fun e => Finset.disjoint_left.mp h hi (e ▸ hj))

lemma cover' {B : Type} [BooleanAlgebra B] {n : ℕ} (a : Fin (n + 1) → B) :
    (Finset.univ : Finset (Fin (n + 1) → Bool)).sup (cell a) = ⊤ := by
  apply top_unique
  have h1 : (Finset.univ : Finset (Fin (n + 1))).inf (fun i => (Finset.univ : Finset Bool).sup
      (fun b => if b then a i else (a i)ᶜ)) = ⊤ := by
    apply top_unique
    apply Finset.le_inf
    intro i _
    simp
  rw [← h1, Finset.inf_sup]
  apply Finset.sup_le
  intro g _
  rw [Finset.inf_attach (Finset.univ : Finset (Fin (n+1))) (fun i => if g i (Finset.mem_univ i) then a i else (a i)ᶜ)]
  exact Finset.le_sup (f := cell a) (b := fun i => g i (Finset.mem_univ i)) (Finset.mem_univ _)

lemma cell_mem' {B : Type} [BooleanAlgebra B] {n : ℕ} (a : Fin (n + 1) → B)
    (ε : Fin (n + 1) → Bool) : cell a ε ∈ BooleanSubalgebra.closure (Set.range a) := by
  unfold cell
  refine Finset.inf_mem (BooleanSubalgebra.closure (Set.range a) : Set B) BooleanSubalgebra.top_mem
    (fun x hx y hy => BooleanSubalgebra.inf_mem hx hy) _ _ ?_
  intro i _
  split_ifs
  · exact BooleanSubalgebra.subset_closure ⟨i, rfl⟩
  · exact BooleanSubalgebra.compl_mem (BooleanSubalgebra.subset_closure ⟨i, rfl⟩)

theorem OMA.solution : type_of% @OMA.S_arxiv_2504_16663.main := by
  intro B _ n a x
  constructor
  · intro hx
    induction hx using BooleanSubalgebra.closure_bot_sup_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      refine ⟨Finset.univ.filter (fun ε => ε i = true), ?_⟩
      have : a i = a i ⊓ (Finset.univ : Finset (Fin (n + 1) → Bool)).sup (cell a) := by
        rw [cover']; simp
      rw [this, Finset.sup_inf_distrib_left]
      have hf : ∀ g : (Fin (n + 1) → Bool) → B, (Finset.univ.filter (fun ε : Fin (n + 1) → Bool => ε i = true)).sup g
          = Finset.univ.sup (fun ε => if ε i = true then g ε else ⊥) := by
        intro g
        have := Finset.sup_ite (s := (Finset.univ : Finset (Fin (n + 1) → Bool))) (p := fun ε => ε i = true) (f := g) (g := fun _ => (⊥ : B))
        rw [this]
        simp
      rw [hf]
      apply Finset.sup_congr rfl
      intro ε _
      by_cases h : ε i = true
      · have : cell a ε ≤ a i := by
          have := Finset.inf_le (f := fun i => if ε i then a i else (a i)ᶜ) (Finset.mem_univ i)
          exact le_of_le_of_eq this (by simp [h])
        simp [h, inf_eq_right.mpr this]
      · have h' : ε i = false := by simpa using h
        have : cell a ε ≤ (a i)ᶜ := by
          unfold cell
          have := Finset.inf_le (f := fun i => if ε i then a i else (a i)ᶜ) (Finset.mem_univ i)
          exact le_of_le_of_eq this (by simp [h'])
        have : Disjoint (a i) (cell a ε) := (disjoint_compl_right.mono_right this)
        simp [h, this.eq_bot]
    | bot => exact ⟨∅, by simp⟩
    | sup x _ y _ hx hy =>
      obtain ⟨s, rfl⟩ := hx
      obtain ⟨t, rfl⟩ := hy
      exact ⟨s ∪ t, by rw [Finset.sup_union]⟩
    | compl x _ hx =>
      obtain ⟨s, rfl⟩ := hx
      refine ⟨Finset.univ \ s, ?_⟩
      refine IsCompl.compl_eq ?_
      constructor
      · exact sup_disj' a _ _ Finset.sdiff_disjoint.symm
      · rw [codisjoint_iff, ← Finset.sup_union, Finset.union_sdiff_of_subset (Finset.subset_univ _), cover']
  · rintro ⟨s, rfl⟩
    exact Finset.sup_mem (BooleanSubalgebra.closure (Set.range a) : Set B) BooleanSubalgebra.bot_mem
      (fun x hx y hy => BooleanSubalgebra.sup_mem hx hy) _ _ (fun ε _ => cell_mem' a ε)
