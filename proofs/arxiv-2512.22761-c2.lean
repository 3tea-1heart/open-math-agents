import OMAStatements.S_arxiv_2512_22761_c2
namespace OMA.P_arxiv_2512_22761_c2

/-- `T` forces the valid permutation `σ`. -/
def Forces {A : Type} (E : A → A → Prop) (σ : Equiv.Perm A) (T : Finset A) : Prop :=
  ∀ τ : Equiv.Perm A, (∀ a, E a (τ a)) → (∀ a ∈ T, τ a = σ a) → τ = σ

lemma exists_sink {A : Type} [Fintype A] [DecidableEq A] (E : A → A → Prop) (hE : ∀ a, E a a)
    (S : Finset A) (hS : Forces E 1 S) (X : Finset A) (hX : X.Nonempty) (hd : ∀ a ∈ X, a ∉ S) :
    ∃ a ∈ X, ∀ b ∈ X, b ≠ a → ¬ E a b := by
  classical
  by_contra hcon
  push Not at hcon
  choose! f hfX hfne hfE using hcon
  let g : X → X := fun a => ⟨f a, hfX a a.2⟩
  obtain ⟨x0, hx0⟩ := hX
  obtain ⟨p, hp⟩ : (Function.periodicPts g).Nonempty := by
    obtain ⟨m, l, hne, hml⟩ := Finite.exists_ne_map_eq_of_infinite (fun m : ℕ => g^[m] ⟨x0, hx0⟩)
    wlog h : m < l generalizing m l
    · exact this l m hne.symm hml.symm (by omega)
    refine ⟨g^[m] ⟨x0, hx0⟩, Function.mk_mem_periodicPts (n := l - m) (by omega) ?_⟩
    change g^[l - m] (g^[m] _) = _
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel h.le]
    exact hml.symm
  have hb := Function.bijOn_periodicPts (f := g)
  let h : A → A := fun a => if ha : ∃ hx : a ∈ X, (⟨a, hx⟩ : X) ∈ Function.periodicPts g then f a else a
  have hinj : Function.Injective h := by
    intro a b hab
    by_cases ha : ∃ hx : a ∈ X, (⟨a, hx⟩ : X) ∈ Function.periodicPts g <;>
    by_cases hb' : ∃ hx : b ∈ X, (⟨b, hx⟩ : X) ∈ Function.periodicPts g
    · simp only [h, dif_pos ha, dif_pos hb'] at hab
      obtain ⟨hx, hx'⟩ := ha
      obtain ⟨hy, hy'⟩ := hb'
      have := hb.injOn hx' hy' (Subtype.ext hab)
      exact congrArg Subtype.val this
    · simp only [h, dif_pos ha, dif_neg hb'] at hab
      obtain ⟨hx, hx'⟩ := ha
      have hbX : b ∈ X := by rw [← hab]; exact hfX a hx
      have e : (⟨b, hbX⟩ : X) = g ⟨a, hx⟩ := Subtype.ext hab.symm
      exact absurd ⟨hbX, by rw [e]; exact hb.mapsTo hx'⟩ hb'
    · simp only [h, dif_neg ha, dif_pos hb'] at hab
      obtain ⟨hx, hx'⟩ := hb'
      have haX : a ∈ X := by rw [hab]; exact hfX b hx
      have e : (⟨a, haX⟩ : X) = g ⟨b, hx⟩ := Subtype.ext hab
      exact absurd ⟨haX, by rw [e]; exact hb.mapsTo hx'⟩ ha
    · simpa only [h, dif_neg ha, dif_neg hb'] using hab
  let τ : Equiv.Perm A := Equiv.ofBijective h (Finite.injective_iff_bijective.mp hinj)
  have hτ : τ = 1 := by
    apply hS
    · intro a
      change E a (h a)
      by_cases ha : ∃ hx : a ∈ X, (⟨a, hx⟩ : X) ∈ Function.periodicPts g
      · simp only [h, dif_pos ha]; exact hfE a ha.1
      · simp only [h, dif_neg ha]; exact hE a
    · intro a haS
      change h a = a
      have ha : ¬ ∃ hx : a ∈ X, (⟨a, hx⟩ : X) ∈ Function.periodicPts g := fun ha => hd a ha.1 haS
      simp only [h, dif_neg ha]
  have h1 : h p = p := by
    have := congrArg (fun e : Equiv.Perm A => e p) hτ
    exact this
  have h2 : ∃ hx : (p : A) ∈ X, (⟨p, hx⟩ : X) ∈ Function.periodicPts g := ⟨p.2, hp⟩
  simp only [h, dif_pos h2] at h1
  exact hfne p p.2 h1

lemma exists_rank {A : Type} [DecidableEq A] (E : A → A → Prop) (X : Finset A)
    (h : ∀ Y ⊆ X, Y.Nonempty → ∃ a ∈ Y, ∀ b ∈ Y, b ≠ a → ¬ E a b) :
    ∃ r : A → ℕ, (∀ a ∈ X, 1 ≤ r a) ∧ Set.InjOn r X ∧ ∀ a ∈ X, ∀ b ∈ X, r a < r b → ¬ E a b := by
  induction X using Finset.strongInduction with
  | H X ih =>
    rcases X.eq_empty_or_nonempty with rfl | hne
    · exact ⟨fun _ => 1, by simp, by simp, by simp⟩
    obtain ⟨a, haX, ha⟩ := h X subset_rfl hne
    obtain ⟨r, h1, h2, h3⟩ := ih (X.erase a) (Finset.erase_ssubset haX)
      (fun Y hY => h Y (hY.trans (Finset.erase_subset _ _)))
    refine ⟨fun x => if x = a then 1 else r x + 1, ?_, ?_, ?_⟩
    · intro x _; dsimp only; split_ifs <;> omega
    · intro x hx y hy hxy
      dsimp only at hxy
      by_cases hxa : x = a <;> by_cases hya : y = a
      · rw [hxa, hya]
      · have := h1 y (Finset.mem_erase.2 ⟨hya, hy⟩)
        simp only [hxa, hya, if_true, if_false] at hxy; omega
      · have := h1 x (Finset.mem_erase.2 ⟨hxa, hx⟩)
        simp only [hxa, hya, if_true, if_false] at hxy; omega
      · simp only [hxa, hya, if_false] at hxy
        exact h2 (Finset.mem_erase.2 ⟨hxa, hx⟩) (Finset.mem_erase.2 ⟨hya, hy⟩) (by omega)
    · intro x hx y hy hxy
      dsimp only at hxy
      by_cases hxa : x = a <;> by_cases hya : y = a
      · simp [hxa, hya] at hxy
      · rw [hxa]; exact ha y hy hya
      · simp only [hxa, hya, if_true, if_false] at hxy; omega
      · simp only [hxa, hya, if_false] at hxy
        exact h3 x (Finset.mem_erase.2 ⟨hxa, hx⟩) y (Finset.mem_erase.2 ⟨hya, hy⟩) (by omega)

/-- Greedy choice of disjoint intervals. -/
lemma greedy {A : Type} [DecidableEq A] (L R : A → ℕ) (hLR : ∀ a, L a ≤ R a) (c : ℕ) (X : Finset A)
    (hc : ∀ x ∈ X, (X.filter (fun a => L a ≤ R x ∧ R x ≤ R a)).card ≤ c) :
    ∃ C ⊆ X, X.card ≤ c * C.card ∧ ∀ a ∈ C, ∀ b ∈ C, a ≠ b → R a < L b ∨ R b < L a := by
  induction X using Finset.strongInduction with
  | H X ih =>
    rcases X.eq_empty_or_nonempty with rfl | hne
    · exact ⟨∅, by simp, by simp, by simp⟩
    obtain ⟨x, hx, hmin⟩ := X.exists_min_image R hne
    have hsub : X.filter (fun a => R x < L a) ⊂ X := by
      refine Finset.filter_ssubset.2 ⟨x, hx, ?_⟩
      have := hLR x; omega
    obtain ⟨C, hCX, hcard, hdis⟩ := ih _ hsub (fun y hy => by
      refine (Finset.card_le_card ?_).trans (hc y (Finset.mem_filter.1 hy).1)
      exact Finset.filter_subset_filter _ (Finset.filter_subset _ _))
    have hxC : x ∉ C := fun h => by
      have := (Finset.mem_filter.1 (hCX h)).2
      have := hLR x; omega
    refine ⟨insert x C, ?_, ?_, ?_⟩
    · intro a ha
      rcases Finset.mem_insert.1 ha with rfl | ha
      · exact hx
      · exact (Finset.mem_filter.1 (hCX ha)).1
    · rw [Finset.card_insert_of_notMem hxC]
      have h1 := Finset.card_filter_add_card_filter_not (s := X) (fun a => R x < L a)
      have h2 : (X.filter (fun a => ¬ R x < L a)).card ≤ c := by
        refine (Finset.card_le_card ?_).trans (hc x hx)
        intro a ha
        rw [Finset.mem_filter] at ha ⊢
        exact ⟨ha.1, by omega, hmin a ha.1⟩
      rw [mul_add, mul_one]; omega
    · intro a ha b hb hab
      rcases Finset.mem_insert.1 ha with ha' | ha' <;> rcases Finset.mem_insert.1 hb with hb' | hb'
      · exact absurd (ha'.trans hb'.symm) hab
      · rw [ha']; exact Or.inl (Finset.mem_filter.1 (hCX hb')).2
      · rw [hb']; exact Or.inr (Finset.mem_filter.1 (hCX ha')).2
      · exact hdis a ha' b hb' hab

lemma core {A : Type} [Fintype A] [DecidableEq A] (E : A → A → Prop) (hE : ∀ a, E a a)
    (S : Finset A) (hS : Forces E 1 S) (σ : Equiv.Perm A) (hσ : ∀ a, E a (σ a)) :
    ∃ C : Finset A, Fintype.card A ≤ (S.card + 1) * C.card ∧ Forces E σ Cᶜ := by
  classical
  obtain ⟨r, h1, h2, h3⟩ := exists_rank E Sᶜ (fun Y hY hne =>
    exists_sink E hE S hS Y hne (fun a ha => Finset.mem_compl.1 (hY ha)))
  let Z := ∑ a, r a + 1
  have hZ : ∀ a, r a < Z := fun a =>
    Nat.lt_succ_of_le (Finset.single_le_sum (f := r) (fun _ _ => Nat.zero_le _) (Finset.mem_univ a))
  let R : A → ℕ := fun a => if a ∈ S then Z else r a
  let L : A → ℕ := fun a => if σ a ∈ S then 0 else r (σ a)
  have hRL : ∀ a b, R a < L b → ¬ E a (σ b) := by
    intro a b hab
    by_cases ha : a ∈ S <;> by_cases hb : σ b ∈ S
    · simp [R, L, ha, hb] at hab
    · simp only [R, L, ha, hb, if_true, if_false] at hab
      have := hZ (σ b); omega
    · simp [L, hb] at hab
    · simp only [R, L, ha, hb, if_false] at hab
      exact h3 _ (Finset.mem_compl.2 ha) _ (Finset.mem_compl.2 hb) hab
  have hLR : ∀ a, L a ≤ R a := fun a => by
    by_contra h
    exact hRL a a (by omega) (hσ a)
  obtain ⟨C, -, hcard, hdis⟩ := greedy L R hLR (S.card + 1) Finset.univ (by
    intro x _
    set t := R x
    let P := Finset.univ.filter (fun a => R a < t)
    let Q := Finset.univ.filter (fun a => t < L a)
    let W := Finset.univ.filter (fun a => L a ≤ t ∧ t ≤ R a)
    have hPQ : Disjoint P Q := by
      rw [Finset.disjoint_left]
      intro a ha hb
      have := (Finset.mem_filter.1 ha).2
      have := (Finset.mem_filter.1 hb).2
      have := hLR a; omega
    have hW : Disjoint W (P ∪ Q) := by
      rw [Finset.disjoint_left]
      intro a ha hb
      have := (Finset.mem_filter.1 ha).2
      rcases Finset.mem_union.1 hb with hb | hb
      · have := (Finset.mem_filter.1 hb).2; omega
      · have := (Finset.mem_filter.1 hb).2; omega
    have htot : W.card + (P.card + Q.card) ≤ Fintype.card A := by
      rw [← Finset.card_union_of_disjoint hPQ, ← Finset.card_union_of_disjoint hW]
      exact Finset.card_le_univ _
    have hQ : (Q.map σ.toEmbedding).card = Q.card := Finset.card_map _
    have hcov : (Sᶜ : Finset A) ⊆ (P ∪ Q.map σ.toEmbedding) ∪ Sᶜ.filter (fun a => r a = t) := by
      intro a ha
      have haS := Finset.mem_compl.1 ha
      rcases lt_trichotomy (r a) t with h | h | h
      · refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
        simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, R, haS, if_false]
        exact h
      · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨ha, h⟩)
      · refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
        refine Finset.mem_map.2 ⟨σ.symm a, ?_, by simp⟩
        simp only [Q, Finset.mem_filter, Finset.mem_univ, true_and, L, Equiv.apply_symm_apply, haS,
          if_false]
        exact h
    have hone : (Sᶜ.filter (fun a => r a = t)).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro a ha b hb
      rw [Finset.mem_filter] at ha hb
      exact h2 ha.1 hb.1 (ha.2.trans hb.2.symm)
    have c1 := Finset.card_le_card hcov
    have c2 := Finset.card_union_le (P ∪ Q.map σ.toEmbedding) (Sᶜ.filter (fun a => r a = t))
    have c3 := Finset.card_union_le P (Q.map σ.toEmbedding)
    have c4 := Finset.card_compl_add_card S
    change W.card ≤ _
    omega)
  refine ⟨C, by simpa using hcard, ?_⟩
  intro τ hτ hτσ
  by_contra hne
  have hD : (Finset.univ.filter (fun a => τ a ≠ σ a)).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at h
    exact hne (Equiv.ext fun a => not_not.1 (h (Finset.mem_univ a)))
  obtain ⟨a, ha, hmin⟩ := Finset.exists_min_image _ R hD
  have ha' : τ a ≠ σ a := (Finset.mem_filter.1 ha).2
  have key : ∀ x, τ x ≠ σ x → x ∈ C := fun x hx => by
    by_contra h
    exact hx (hτσ x (Finset.mem_compl.2 h))
  set b := σ.symm (τ a) with hb
  have hσb : σ b = τ a := by simp [hb]
  have hab : a ≠ b := fun h => ha' (by rw [← hσb, ← h])
  have hbne : τ b ≠ σ b := fun h => hab (τ.injective (by rw [h, hσb]))
  rcases hdis a (key a ha') b (key b hbne) hab with h | h
  · exact hRL a b h (hσb ▸ hτ a)
  · have := hmin b (Finset.mem_filter.2 ⟨Finset.mem_univ _, hbne⟩)
    have := hLR a; omega

end OMA.P_arxiv_2512_22761_c2

namespace OMA.P_arxiv_2512_22761_c2
open OMA.S_arxiv_2512_22761_c2

lemma partner {V : Type} {G : SimpleGraph V} (M : G.Subgraph) (h : M.IsPerfectMatching) :
    ∃ μ : V → V, ∀ v w, M.Adj v w ↔ μ v = w := by
  rw [SimpleGraph.Subgraph.isPerfectMatching_iff] at h
  choose μ h1 h2 using h
  exact ⟨μ, fun v w => ⟨fun hw => (h2 v w hw).symm, fun hw => hw ▸ h1 v⟩⟩

lemma bridge {V : Type} [Fintype V] (G : SimpleGraph V) (n : ℕ) (hG : G.IsBipartite)
    (hn : Fintype.card V = 2 * n) (N M : G.Subgraph) (hN : N.IsPerfectMatching)
    (hM : M.IsPerfectMatching) (S : Finset (Sym2 V)) (hS : IsForcingSet G N S) :
    ∃ (T : Finset (Sym2 V)) (c : ℕ), IsForcingSet G M T ∧ T.card + c ≤ n ∧ n ≤ (S.card + 1) * c := by
  classical
  obtain ⟨col⟩ := hG
  let p : V → Prop := fun v => col v = 0
  have hp : ∀ u v, G.Adj u v → (p u ↔ ¬ p v) := by
    intro u v huv
    have := col.valid huv
    change col u = 0 ↔ ¬ col v = 0
    generalize col u = x at *
    generalize col v = y at *
    revert x y; decide
  obtain ⟨ν, hν⟩ := partner N hN
  obtain ⟨μ, hμ⟩ := partner M hM
  have inv : ∀ (K : G.Subgraph) (f : V → V), (∀ v w, K.Adj v w ↔ f v = w) → ∀ v, f (f v) = v :=
    fun K f hf v => (hf _ _).1 ((hf _ _).2 rfl).symm
  have hsw : ∀ (K : G.Subgraph) (f : V → V), (∀ v w, K.Adj v w ↔ f v = w) → ∀ v, (p v ↔ ¬ p (f v)) :=
    fun K f hf v => hp _ _ ((hf v (f v)).2 rfl).adj_sub
  have hνν := inv N ν hν
  have hνp := hsw N ν hν
  let A := {v : V // p v}
  let perm : ∀ (K : G.Subgraph) (f : V → V), (∀ v w, K.Adj v w ↔ f v = w) → Equiv.Perm A :=
    fun K f hf =>
    { toFun := fun a => ⟨ν (f a), by
        have := hsw K f hf a; have := hνp (f a); have := a.2; tauto⟩
      invFun := fun a => ⟨f (ν a), by
        have := hsw K f hf (ν a); have := hνp a; have := a.2; tauto⟩
      left_inv := fun a => Subtype.ext (by simp [hνν, inv K f hf])
      right_inv := fun a => Subtype.ext (by simp [hνν, inv K f hf]) }
  have hperm : ∀ K f hf (a : A), ν (perm K f hf a : V) = f a := fun K f hf a => hνν _
  let E : A → A → Prop := fun a b => G.Adj a (ν b)
  have hE : ∀ a, E a a := fun a => ((hν a (ν a)).2 rfl).adj_sub
  have hEp : ∀ K f hf a, E a (perm K f hf a) := fun K f hf a => by
    change G.Adj a (ν _)
    rw [hperm K f hf]
    exact ((hf a (f a)).2 rfl).adj_sub
  have hcA : Fintype.card A = n := by
    have h1 : Fintype.card A = Fintype.card {v : V // ¬ p v} := by
      refine Fintype.card_congr ⟨fun a => ⟨ν a, (hνp a).1 a.2⟩, fun b => ⟨ν b, ?_⟩, ?_, ?_⟩
      · have := hνp b; have := b.2; tauto
      · intro a; exact Subtype.ext (hνν _)
      · intro a; exact Subtype.ext (hνν _)
    have h2 := Fintype.card_subtype_compl p
    have h3 := Fintype.card_subtype_le p
    change Fintype.card {v : V // p v} = n
    change Fintype.card {v : V // p v} = _ at h1
    omega
  let SA : Finset A := Finset.univ.filter (fun a => s((a : V), ν a) ∈ S)
  have hinj : ∀ (K : G.Subgraph) (f : V → V), (∀ v w, K.Adj v w ↔ f v = w) →
      Function.Injective (fun a : A => s((a : V), f a)) := by
    intro K f hf a b hab
    rcases Sym2.eq_iff.1 hab with h | h
    · exact Subtype.ext h.1
    · have := hsw K f hf b
      have h1 := a.2
      have h2 := b.2
      rw [h.1] at h1
      tauto
  have hSA : SA.card ≤ S.card :=
    Finset.card_le_card_of_injOn (fun a : A => s((a : V), ν a))
      (fun a ha => (Finset.mem_filter.1 ha).2) (hinj N ν hν).injOn
  have hF : Forces E 1 SA := by
    intro τ hτ hτS
    let K : G.Subgraph :=
      { verts := Set.univ
        Adj := fun u v => (∃ a : A, u = a ∧ v = ν (τ a)) ∨ (∃ a : A, v = a ∧ u = ν (τ a))
        adj_sub := @fun u v h => by
          rcases h with ⟨a, rfl, rfl⟩ | ⟨a, rfl, rfl⟩
          · exact hτ a
          · exact (hτ a).symm
        edge_vert := fun _ => Set.mem_univ _
        symm := ⟨fun u v h => h.symm⟩ }
    have hK : K.IsPerfectMatching := by
      rw [SimpleGraph.Subgraph.isPerfectMatching_iff]
      intro u
      by_cases hu : p u
      · refine ⟨ν (τ ⟨u, hu⟩), Or.inl ⟨⟨u, hu⟩, rfl, rfl⟩, ?_⟩
        rintro v (⟨a, h1, h2⟩ | ⟨a, h1, h2⟩)
        · have : a = ⟨u, hu⟩ := Subtype.ext h1.symm
          rw [h2, this]
        · exact absurd (h2 ▸ hu) ((hνp _).1 (τ a).2)
      · have hu' : p (ν u) := by have := hνp u; tauto
        refine ⟨τ.symm ⟨ν u, hu'⟩, Or.inr ⟨_, rfl, by simp [hνν]⟩, ?_⟩
        rintro v (⟨a, h1, h2⟩ | ⟨a, h1, h2⟩)
        · exact absurd (h1 ▸ a.2) hu
        · have : τ a = ⟨ν u, hu'⟩ := Subtype.ext (by
            change ((τ a : A) : V) = ν u
            rw [h2, hνν])
          rw [h1, ← this, Equiv.symm_apply_apply]
    have hSK : (S : Set (Sym2 V)) ⊆ K.edgeSet := by
      intro e he
      have heN := hS.1 he
      induction e using Sym2.ind with
      | _ u v =>
        rw [SimpleGraph.Subgraph.mem_edgeSet] at heN ⊢
        have key : ∀ x y : V, p x → s(x, y) ∈ S → ν x = y → K.Adj x y := by
          intro x y hx hxy hxν
          have h1 : (⟨x, hx⟩ : A) ∈ SA := Finset.mem_filter.2 ⟨Finset.mem_univ _, by
            change s(x, ν x) ∈ S; rw [hxν]; exact hxy⟩
          have h2 := hτS _ h1
          refine Or.inl ⟨⟨x, hx⟩, rfl, ?_⟩
          rw [h2]; exact hxν.symm
        by_cases hu : p u
        · exact key u v hu he ((hν u v).1 heN)
        · have hv : p v := by have := hp u v heN.adj_sub; tauto
          exact (key v u hv (by rw [Sym2.eq_swap]; exact he) ((hν v u).1 heN.symm)).symm
    have hKN := hS.2 K hK hSK
    refine Equiv.ext fun a => Subtype.ext ?_
    have h1 : K.Adj a (ν (τ a)) := Or.inl ⟨a, rfl, rfl⟩
    rw [hKN] at h1
    have h2 := congrArg ν ((hν _ _).1 h1)
    rw [hνν, hνν] at h2
    exact h2.symm
  obtain ⟨C, hC, hCF⟩ := core E hE SA hF (perm M μ hμ) (hEp M μ hμ)
  refine ⟨Cᶜ.image (fun a : A => s((a : V), μ a)), C.card, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro e he
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 he)
    exact SimpleGraph.Subgraph.mem_edgeSet.2 ((hμ _ _).2 rfl)
  · intro K hK hTK
    obtain ⟨f, hf⟩ := partner K hK
    have h1 := hCF (perm K f hf) (hEp K f hf) (fun a ha => Subtype.ext (by
      have h2 : s((a : V), μ a) ∈ K.edgeSet :=
        hTK (Finset.mem_coe.2 (Finset.mem_image.2 ⟨a, ha, rfl⟩))
      have h3 := (hf _ _).1 (SimpleGraph.Subgraph.mem_edgeSet.1 h2)
      change ν (f a) = ν (μ a)
      rw [h3]))
    have h2 : ∀ x, p x → f x = μ x := fun x hx => by
      have := congrArg (fun e : Equiv.Perm A => ν (e ⟨x, hx⟩)) h1
      simpa only [hperm] using this
    have h3 : f = μ := by
      funext x
      by_cases hx : p x
      · exact h2 x hx
      · have hx' : p (f x) := by have := hsw K f hf x; tauto
        have h4 := h2 _ hx'
        rw [inv K f hf] at h4
        have h5 := congrArg μ h4
        rw [inv M μ hμ] at h5
        exact h5.symm
    refine SimpleGraph.Subgraph.ext ?_ ?_
    · rw [hK.2.verts_eq_univ, hM.2.verts_eq_univ]
    · funext x y
      exact propext (by rw [hf, hμ, h3])
  · have h1 : (Cᶜ.image (fun a : A => s((a : V), μ a))).card ≤ Cᶜ.card := Finset.card_image_le
    have h2 := Finset.card_compl_add_card C
    omega
  · rw [← hcA]
    exact hC.trans (Nat.mul_le_mul_right _ (by omega))

lemma self_forcing {V : Type} [Fintype V] (G : SimpleGraph V) (M : G.Subgraph)
    (hM : M.IsPerfectMatching) : ∃ S : Finset (Sym2 V), IsForcingSet G M S := by
  classical
  refine ⟨M.edgeSet.toFinite.toFinset, by simp, ?_⟩
  intro K hK h
  obtain ⟨μ, hμ⟩ := partner M hM
  obtain ⟨f, hf⟩ := partner K hK
  have h3 : f = μ := by
    funext x
    have h1 : s(x, μ x) ∈ M.edgeSet := SimpleGraph.Subgraph.mem_edgeSet.2 ((hμ _ _).2 rfl)
    exact (hf _ _).1 (SimpleGraph.Subgraph.mem_edgeSet.1 (h (by simpa using h1)))
  refine SimpleGraph.Subgraph.ext ?_ ?_
  · rw [hK.2.verts_eq_univ, hM.2.verts_eq_univ]
  · funext x y
    exact propext (by rw [hf, hμ, h3])

end OMA.P_arxiv_2512_22761_c2

open OMA.S_arxiv_2512_22761_c2 OMA.P_arxiv_2512_22761_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2512_22761_c2.main := by
  classical
  intro V _ G n k hG hn hex hk1 hk2 hF
  obtain ⟨N, hN, hNf⟩ : minForcingNumber G ∈
      {m : ℕ | ∃ M : G.Subgraph, M.IsPerfectMatching ∧ forcingNumber G M = m} := by
    obtain ⟨M, hM⟩ := hex
    have h : Set.Nonempty {m : ℕ | ∃ M : G.Subgraph, M.IsPerfectMatching ∧ forcingNumber G M = m} :=
      ⟨_, M, hM, rfl⟩
    exact Nat.sInf_mem h
  obtain ⟨S, hS, hSc⟩ : forcingNumber G N ∈
      {m : ℕ | ∃ S : Finset (Sym2 V), IsForcingSet G N S ∧ S.card = m} := by
    obtain ⟨S, hS⟩ := self_forcing G N hN
    have h : Set.Nonempty {m : ℕ | ∃ S : Finset (Sym2 V), IsForcingSet G N S ∧ S.card = m} :=
      ⟨_, S, hS, rfl⟩
    exact Nat.sInf_mem h
  obtain ⟨M, hM, hMF⟩ : maxForcingNumber G ∈
      {m : ℕ | ∃ M : G.Subgraph, M.IsPerfectMatching ∧ forcingNumber G M = m} := by
    refine Nat.sSup_mem (s := {m : ℕ | ∃ M : G.Subgraph, M.IsPerfectMatching ∧ forcingNumber G M = m})
      ?_ ?_
    · obtain ⟨M, hM⟩ := hex
      exact ⟨_, M, hM, rfl⟩
    · refine ⟨Fintype.card (Sym2 V), ?_⟩
      rintro m ⟨M, hM, rfl⟩
      obtain ⟨S, hS⟩ := self_forcing G M hM
      have h : forcingNumber G M ≤ S.card := Nat.sInf_le ⟨S, hS, rfl⟩
      exact h.trans (Finset.card_le_univ S)
  obtain ⟨T, c, hT, hTc, hnc⟩ := bridge G n hG hn N M hN hM S hS
  have h1 : forcingNumber G M ≤ T.card := Nat.sInf_le ⟨T, hT, rfl⟩
  have hck : c ≤ k := by omega
  have h2 : n ≤ (minForcingNumber G + 1) * k := by
    rw [← hNf, ← hSc]
    exact hnc.trans (Nat.mul_le_mul_left _ hck)
  have hk0 : (0 : ℚ) < k := by exact_mod_cast hk1
  have h3 : ⌈(n : ℚ) / (k : ℚ)⌉ ≤ (minForcingNumber G : ℤ) + 1 := by
    rw [Int.ceil_le, div_le_iff₀ hk0]
    exact_mod_cast h2
  omega
