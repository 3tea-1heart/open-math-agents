import OMAStatements.S_mo_370366_c2

namespace OMA.P_mo_370366_c2

open CategoryTheory OMA.S_mo_370366_c2

universe u v w x

variable {Q : Type v} [Quiver.{x} Q]

lemma exists_split {i j : Q} (p : Quiver.Path i j) (h : ¬ p.vertices.Nodup) :
    ∃ (c : Q) (p₁ : Quiver.Path i c) (r : Quiver.Path c c) (p₂ : Quiver.Path c j),
      p = p₁.comp (r.comp p₂) ∧ 0 < r.length := by
  induction p with
  | nil => simp at h
  | @cons b c p e ih =>
    by_cases hp : p.vertices.Nodup
    · have hc : c ∈ p.vertices := by
        by_contra hc
        apply h
        rw [Quiver.Path.vertices_cons, List.concat_eq_append, List.nodup_append]
        refine ⟨hp, by simp, ?_⟩
        intro a ha b hb hab
        simp at hb
        subst hb; subst hab
        exact hc ha
      obtain ⟨p₁, p₂, rfl⟩ := p.exists_eq_comp_of_mem_vertices hc
      exact ⟨c, p₁, p₂.cons e, .nil, by simp, by simp⟩
    · obtain ⟨d, p₁, r, p₂, rfl, hr⟩ := ih hp
      exact ⟨d, p₁, r, p₂.cons e, by simp, hr⟩

/-- A closed path that is neither trivial nor a simple cycle contains a proper closed subpath. -/
lemma closed_split {i : Q} (p : Quiver.Path i i) (h0 : 0 < p.length)
    (h : ¬ p.vertices.tail.Nodup) :
    ∃ (c : Q) (p₁ : Quiver.Path i c) (r : Quiver.Path c c) (p₂ : Quiver.Path c i),
      p = p₁.comp (r.comp p₂) ∧ 0 < r.length ∧ r.length < p.length := by
  obtain ⟨b, e, q, rfl⟩ : ∃ (b : Q) (e : i ⟶ b) (q : Quiver.Path b i), p = e.toPath.comp q := by
    obtain ⟨v, p₁, p₂, rfl, h1⟩ := p.exists_eq_comp_of_le_length (n := 1) h0
    cases p₁ with
    | nil => simp at h1
    | cons p' e =>
      cases p' with
      | nil => exact ⟨_, e, p₂, rfl⟩
      | cons => simp at h1
  have hq : ¬ q.vertices.Nodup := by simpa using h
  obtain ⟨c, p₁, r, p₂, rfl, hr⟩ := exists_split q hq
  refine ⟨c, e.toPath.comp p₁, r, p₂, by simp, hr, ?_⟩
  simp only [Quiver.Path.length_comp, Quiver.Path.length_toPath]
  omega

variable {K : Type u} [Field K]

lemma map_comp' (R : Paths Q ⥤ ModuleCat.{w} K) {a b c : Q} (p : Quiver.Path a b)
    (q : Quiver.Path b c) : R.map (p.comp q) = R.map p ≫ R.map q :=
  R.map_comp p q

lemma closed_of_simple (R : Paths Q ⥤ ModuleCat.{w} K)
    (h : ∀ (i : Q) (p : Quiver.Path i i), IsSimpleCycle p → R.map p = 𝟙 (R.obj i)) :
    ∀ (n : ℕ) (i : Q) (p : Quiver.Path i i), p.length = n → R.map p = 𝟙 (R.obj i) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro i p hn
    rcases Nat.eq_zero_or_pos p.length with h0 | h0
    · rw [Quiver.Path.length_eq_zero_iff] at h0
      subst h0
      exact R.map_id i
    by_cases hs : p.vertices.tail.Nodup
    · exact h i p ⟨h0, hs⟩
    obtain ⟨c, p₁, r, p₂, rfl, hr, hlt⟩ := closed_split p h0 hs
    have h1 := ih r.length (by omega) c r rfl
    have h2 := ih (p₁.comp p₂).length (by simp at hn ⊢; omega) i _ rfl
    rw [map_comp'] at h2
    rw [map_comp', map_comp', h1]
    simpa using h2

lemma reverse_path (hQ : IsComplete Q) {i j : Q} (p : Quiver.Path i j) :
    Nonempty (Quiver.Path j i) := by
  induction p with
  | nil => exact ⟨.nil⟩
  | cons p e ih =>
    obtain ⟨q⟩ := ih
    obtain ⟨f⟩ := hQ.2 _ _ ⟨e⟩
    exact ⟨f.toPath.comp q⟩

lemma iso_of_closed (hQ : IsComplete Q) (W : ModuleCat.{w} K) (R : Paths Q ⥤ ModuleCat.{w} K)
    (hd : ∀ i : Q, Module.rank K (R.obj i) = Module.rank K W)
    (h : ∀ (i : Q) (p : Quiver.Path i i), R.map p = 𝟙 (R.obj i)) :
    Nonempty (R ≅ oneRep K Q W) := by
  let s : Setoid Q :=
    ⟨fun i j => Nonempty (Quiver.Path i j), fun i => ⟨.nil⟩, fun ⟨p⟩ => reverse_path hQ p,
      fun ⟨p⟩ ⟨q⟩ => ⟨p.comp q⟩⟩
  let r : Q → Q := fun i => (Quotient.mk s i).out
  have hr : ∀ i, Nonempty (Quiver.Path i (r i)) := fun i =>
    s.symm (Quotient.mk_out (s := s) i)
  have hrr : ∀ i j : Q, (i ⟶ j) → r i = r j := fun i j e => by
    have : Quotient.mk s i = Quotient.mk s j := Quotient.sound ⟨e.toPath⟩
    simp only [r, this]
  let p : ∀ i, Quiver.Path i (r i) := fun i => (hr i).some
  let q : ∀ i, Quiver.Path (r i) i := fun i => (reverse_path hQ (p i)).some
  let g : ∀ i : Q, R.obj i ≅ W := fun i => (LinearEquiv.ofRankEq _ _ (hd i)).toModuleIso
  -- two parallel paths have the same composite
  have hpar : ∀ {a b : Q} (p₁ p₂ : Quiver.Path a b), R.map p₁ = R.map p₂ := by
    intro a b p₁ p₂
    obtain ⟨t⟩ := reverse_path hQ p₁
    have h1 := h _ (p₁.comp t)
    have h2 := h _ (t.comp p₂)
    rw [map_comp'] at h1 h2
    calc R.map p₁ = R.map p₁ ≫ (R.map t ≫ R.map p₂) := by rw [h2]; exact (Category.comp_id _).symm
      _ = R.map p₂ := by rw [← Category.assoc, h1]; exact Category.id_comp _
  have key : ∀ (a b c d : Q) (e : a ⟶ b) (p₁ : Quiver.Path a c) (p₂ : Quiver.Path b d), c = d →
      R.map e.toPath ≫ R.map p₂ ≫ (g d).hom = R.map p₁ ≫ (g c).hom := by
    rintro a b c d e p₁ p₂ rfl
    rw [← Category.assoc, ← map_comp', hpar (e.toPath.comp p₂) p₁]
  let α : ∀ i : Q, R.obj i ≅ W := fun i =>
    (⟨R.map (p i), R.map (q i), by rw [← map_comp']; exact h _ _,
      by rw [← map_comp']; exact h _ _⟩ : R.obj i ≅ R.obj (r i)) ≪≫ g (r i)
  refine ⟨NatIso.ofComponents (F := R) (G := oneRep K Q W) α ?_⟩
  intro X Y f
  have hα : ∀ {a b : Q} (f : Quiver.Path a b), R.map f ≫ (α b).hom = (α a).hom := by
    intro a b f
    induction f with
    | nil => 
      have := R.map_id a
      exact (congrArg (· ≫ (α a).hom) this).trans (Category.id_comp _)
    | @cons b c f e ih =>
      rw [← ih]
      have h1 : R.map (f.cons e) = R.map f ≫ R.map e.toPath := map_comp' R f e.toPath
      rw [h1, Category.assoc]
      congr 1
      exact key b c _ _ e (p b) (p c) (hrr _ _ e)
  exact (hα f).trans (Category.comp_id _).symm

lemma closed_of_iso (W : ModuleCat.{w} K) (R : Paths Q ⥤ ModuleCat.{w} K)
    (φ : R ≅ oneRep K Q W) :
    (∀ i : Q, Module.rank K (R.obj i) = Module.rank K W) ∧
      ∀ (i : Q) (p : Quiver.Path i i), R.map p = 𝟙 (R.obj i) := by
  constructor
  · intro i
    exact (φ.app i).toLinearEquiv.rank_eq
  · intro i p
    have h := φ.hom.naturality (X := i) (Y := i) p
    have h2 : R.map p ≫ (φ.app i).hom = 𝟙 _ ≫ (φ.app i).hom := by
      refine h.trans ?_
      exact (Category.comp_id _).trans (Category.id_comp _).symm
    exact (cancel_mono _).1 h2

end OMA.P_mo_370366_c2

open OMA.P_mo_370366_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_370366_c2.main := by
  intro K _ Q _ hQ W R
  tfae_have 1 → 2 := fun ⟨φ⟩ => closed_of_iso W R φ
  tfae_have 2 → 3 := fun h => ⟨h.1, fun i p _ => h.2 i p⟩
  tfae_have 3 → 1 := fun h =>
    iso_of_closed hQ W R h.1 fun i p => closed_of_simple R h.2 _ i p rfl
  tfae_finish
