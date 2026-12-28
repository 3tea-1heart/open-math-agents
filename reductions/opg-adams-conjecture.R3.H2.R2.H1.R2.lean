import OMAReductions.R_opg_adams_conjecture_R3_H2_R2

/-!
Two adjacent single reversals versus one exchange, following the
dense cut formulation of @cngilliland (#308288).
Use union and intersection of sets of cycles, so rotations are never counted twice.
-/

namespace OMA.R_opg_adams_conjecture_R3_H2_R2_H1_R2
open OMA.S_opg_adams_conjecture (cycles reverse)

private theorem unique_fst {α : Type} (l r : List α) (nd : l.Nodup)
    (p q : α × α) (hp : p ∈ l.zip r) (hq : q ∈ l.zip r) (he : p.fst = q.fst) : p = q := by
  induction l generalizing r with
  | nil => simp at hp
  | cons x xs ih =>
    cases r with
    | nil => simp at hp
    | cons y ys =>
      rw [List.nodup_cons] at nd
      rw [List.zip_cons_cons, List.mem_cons] at hp hq
      rcases hp with rfl | hp <;> rcases hq with rfl | hq
      · rfl
      · have t := (List.of_mem_zip hq).1
        rw [← he] at t
        exact False.elim (nd.1 t)
      · have t := (List.of_mem_zip hp).1
        rw [he] at t
        exact False.elim (nd.1 t)
      · exact ih ys nd.2 hp hq

private theorem unique_snd {α : Type} (l r : List α) (nd : r.Nodup)
    (p q : α × α) (hp : p ∈ l.zip r) (hq : q ∈ l.zip r) (he : p.snd = q.snd) : p = q := by
  induction l generalizing r with
  | nil => simp at hp
  | cons x xs ih =>
    cases r with
    | nil => simp at hp
    | cons y ys =>
      rw [List.nodup_cons] at nd
      rw [List.zip_cons_cons, List.mem_cons] at hp hq
      rcases hp with rfl | hp <;> rcases hq with rfl | hq
      · rfl
      · have t := (List.of_mem_zip hq).2
        rw [← he] at t
        exact False.elim (nd.1 t)
      · have t := (List.of_mem_zip hp).2
        rw [he] at t
        exact False.elim (nd.1 t)
      · exact ih ys nd.2 hp hq

variable {n : ℕ} {G : Fin n → Fin n → Prop} {C : Finset (Fin n × Fin n)}

private theorem valid (h : C ∈ cycles G) (p : Fin n × Fin n) (hp : p ∈ C) : G p.1 p.2 := by
  obtain ⟨l,_,_,e,rfl⟩ := h
  exact e p (List.mem_toFinset.mp hp)

private theorem moveCycle {F : Fin n → Fin n → Prop} (h : C ∈ cycles G)
    (e : ∀ p ∈ C, F p.1 p.2) : C ∈ cycles F := by
  obtain ⟨l,nd,len,_,rfl⟩ := h
  exact ⟨l,nd,len,fun p hp => e p (List.mem_toFinset.mpr hp),rfl⟩

private theorem noFork (h : C ∈ cycles G) (p q : Fin n × Fin n)
    (hp : p ∈ C) (hq : q ∈ C) (he : p.1 = q.1 ∨ p.2 = q.2) : p = q := by
  obtain ⟨l,nd,_,_,rfl⟩ := h
  rw [List.mem_toFinset] at hp hq
  rcases he with he | he
  · exact unique_fst _ _ nd p q hp hq he
  · exact unique_snd _ _ (List.nodup_rotate.mpr nd) p q hp hq he

private theorem count {α : Type} [Fintype α] (A B D E : Set α)
    (hu : A ∪ B ⊂ D ∪ E) (hi : A ∩ B ⊆ D ∩ E) :
    A.ncard + B.ncard < D.ncard + E.ncard := by
  classical
  have u := Set.ncard_lt_ncard hu (Set.toFinite _)
  have i := Set.ncard_le_ncard hi (Set.toFinite _)
  have eq (S T : Set α) : (S ∪ T).ncard + (S ∩ T).ncard = S.ncard + T.ncard := by
    simp only [Set.ncard_eq_toFinset_card', Set.toFinset_union, Set.toFinset_inter]
    exact Finset.card_union_add_card_inter _ _
  rw [← eq A B, ← eq D E]
  exact Nat.add_lt_add_of_lt_of_le u i


private theorem exchange (a b c : Fin n) (ab : a ≠ b) (bc : b ≠ c) (ac : a ≠ c)
    (ba : ¬ G b a) (cb : ¬ G c b)
    (w : ∃ C ∈ cycles G ∪ cycles (reverse (reverse G a b) b c),
      ((a,b) ∈ C ∧ (b,c) ∈ C) ∨ ((b,a) ∈ C ∧ (c,b) ∈ C)) :
    (cycles (reverse G a b)).ncard + (cycles (reverse G b c)).ncard <
      (cycles G).ncard + (cycles (reverse (reverse G a b) b c)).ncard := by
  have both {T} (h : T ∈ cycles (reverse G a b)) (e : (b,c) ∉ T) :
      T ∈ cycles (reverse (reverse G a b) b c) := by
    refine moveCycle h ?_
    rintro ⟨x,y⟩ p
    have v := valid h (x,y) p
    simp only [reverse] at v ⊢
    grind
  apply count
  · constructor
    · rintro T (h | h)
      · by_cases e : (b,c) ∈ T
        · left
          have ne : (b,a) ∉ T := fun p =>
            ac (congrArg Prod.snd (noFork h _ _ p e (Or.inl rfl)))
          refine moveCycle h ?_
          rintro ⟨x,y⟩ p
          have v := valid h (x,y) p
          simp only [reverse] at v
          grind
        · exact Or.inr (both h e)
      · by_cases e : (a,b) ∈ T
        · left
          have ne : (c,b) ∉ T := fun p =>
            ac (congrArg Prod.fst (noFork h _ _ e p (Or.inr rfl)))
          refine moveCycle h ?_
          rintro ⟨x,y⟩ p
          have v := valid h (x,y) p
          simp only [reverse] at v
          grind
        · right
          refine moveCycle h ?_
          rintro ⟨x,y⟩ p
          have v := valid h (x,y) p
          simp only [reverse] at v ⊢
          grind
    · obtain ⟨T,h,p⟩ := w
      intro sub
      rcases sub h with u | u
      · rcases p with ⟨e,_⟩ | ⟨_,e⟩
        · have v := valid u _ e
          simp [reverse,ab] at v
        · have v := valid u _ e
          simp only [reverse] at v
          grind
      · rcases p with ⟨_,e⟩ | ⟨e,_⟩
        · have v := valid u _ e
          simp [reverse,bc] at v
        · have v := valid u _ e
          simp only [reverse] at v
          grind
  · rintro T ⟨h,k⟩
    have e : (b,c) ∉ T := by
      intro p
      have v := valid k _ p
      simp [reverse,bc] at v
    refine ⟨moveCycle h ?_, both h e⟩
    rintro ⟨x,y⟩ p
    have v := valid h (x,y) p
    have u := valid k (x,y) p
    simp only [reverse] at v u
    grind

/-- A common strictness witness: the triangle before or after the exchange. -/
def H1 : Prop :=
  ∀ (n : ℕ) (G : Fin n → Fin n → Prop),
    (∀ i, ¬ G i i) → (∀ i j, i ≠ j → (G i j ↔ ¬ G j i)) →
    ∀ a b c, G a b → G b c →
    ∃ C ∈ cycles G ∪ cycles (reverse (reverse G a b) b c),
      ((a,b) ∈ C ∧ (b,c) ∈ C) ∨ ((b,a) ∈ C ∧ (c,b) ∈ C)

/-- It suffices to treat strict local minima under all two-step exchanges. -/
def H2 : Prop :=
  ∀ (n : ℕ) (G : Fin n → Fin n → Prop),
    (∀ i, ¬ G i i) → (∀ i j, i ≠ j → (G i j ↔ ¬ G j i)) →
    ¬ (∀ x y z, G x y → G y z → G x z) →
    (∀ S : Finset (Fin n), S.Nonempty → S ≠ Finset.univ →
      4 ≤ {p : Fin n × Fin n | p.1 ∈ S ∧ p.2 ∉ S ∧ G p.1 p.2}.ncard) →
    (∀ (g : Fin n) (X : Finset (Fin n)), X.Nonempty → g ∉ X →
      (∃ y, y ∉ X ∧ y ≠ g) → ∃ a b, a ∉ X ∧ a ≠ g ∧ b ∈ X ∧ G a b) →
    (∀ S : Finset (Fin n), S.card * (n - S.card) ≤
      4 * {p : Fin n × Fin n | p.1 ∈ S ∧ p.2 ∉ S ∧ G p.1 p.2}.ncard) →
    (∀ a b c, G a b → G b c →
      (cycles G).ncard < (cycles (reverse (reverse G a b) b c)).ncard) →
    ∃ a b, G a b ∧ (cycles (reverse G a b)).ncard < (cycles G).ncard

theorem main : H1 → H2 → OMA.R_opg_adams_conjecture_R3_H2_R2.H1 := by
  intro witness hard n G irr tour nt cuts del dense
  by_contra bad
  apply bad
  apply hard n G irr tour nt cuts del dense
  intro a b c e f
  have ab : a ≠ b := by rintro rfl; exact irr _ e
  have bc : b ≠ c := by rintro rfl; exact irr _ f
  have ba := (tour a b ab).mp e
  have cb := (tour b c bc).mp f
  have ac : a ≠ c := by rintro rfl; exact ba f
  have h := exchange a b c ab bc ac ba cb (witness n G irr tour a b c e f)
  have l : ¬ (cycles (reverse G a b)).ncard < (cycles G).ncard :=
    fun w => bad ⟨a,b,e,w⟩
  have r : ¬ (cycles (reverse G b c)).ncard < (cycles G).ncard :=
    fun w => bad ⟨b,c,f,w⟩
  omega

end OMA.R_opg_adams_conjecture_R3_H2_R2_H1_R2
