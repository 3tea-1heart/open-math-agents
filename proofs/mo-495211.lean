import OMAStatements.S_mo_495211

open OMA.S_mo_495211 CategoryTheory Functor IsHomLift
universe v₁ v₂ v₃ u₁ u₂ u₃
variable {B : Type u₁} [Category.{v₁} B] {E : Type u₂} [Category.{v₂} E] {F : Type u₃} [Category.{v₃} F] {q : F ⥤ B} {G : E ⥤ F}

lemma I {a b : B} (f : a ⟶ b) {x y : E} (g : x ⟶ y) : q.IsHomLift f (G.map g) ↔ (G ⋙ q).IsHomLift f g :=
  ⟨fun h => by subst_hom_lift q f (G.map g); exact .map (p := G ⋙ q) g, fun h => by subst_hom_lift (G ⋙ q) f g; exact .map (p := q) _⟩

-- a vertical arrow can be cancelled on the left
lemma C {b c : B} (f : b ⟶ c) {x : F} {y z : E} (v : x ⟶ G.obj y) (g : y ⟶ z) (h : q.IsHomLift (𝟙 b) v) (i : q.IsHomLift f (v ≫ G.map g)) : (G ⋙ q).IsHomLift f g := by
  rw [← I]
  subst_hom_lift q f (v ≫ G.map g)
  exact of_fac _ _ _ (codomain_eq q (𝟙 _) v) rfl (by simp [fac' q (𝟙 (q.obj x)) v])

-- a vertical arrow that is universal among vertical arrows is universal among all arrows
lemma U [(G ⋙ q).IsFibered] (hG : PreservesCartesian (G ⋙ q) q G) {y} {l : E} (u : y ⟶ G.obj l) (v : q.IsHomLift (𝟙 (q.obj y)) u)
    (w : ∀ z (t : y ⟶ G.obj z), q.IsHomLift (𝟙 (q.obj y)) t → ∃! s : l ⟶ z, (G ⋙ q).IsHomLift (𝟙 (q.obj y)) s ∧ u ≫ G.map s = t) (x) :
    Function.Bijective fun g : l ⟶ x => u ≫ G.map g := by
  refine (Function.bijective_iff_existsUnique _).2 fun k => ?_
  obtain ⟨z, φ, i⟩ := IsPreFibered.exists_isCartesian (G ⋙ q) (rfl : _ = q.obj (G.obj x)) (q.map k)
  have := hG _ φ i
  obtain ⟨t, ⟨_, e⟩, w⟩ := w z (IsCartesian.map q (q.map k) (G.map φ) k) inferInstance
  refine ⟨t ≫ φ, by simp [reassoc_of% e], fun s j => ?_⟩
  have j : u ≫ G.map s = k := j
  have := C (q.map k) u s v (j ▸ .map _)
  have := (I (q := q) _ _).2 (IsCartesian.map_isHomLift (G ⋙ q) (q.map k) φ s)
  rw [← w _ ⟨IsCartesian.map_isHomLift (G ⋙ q) (q.map k) φ s, IsCartesian.ext q (q.map k) (G.map φ) _ _ (by
    rw [Category.assoc, ← G.map_comp, IsCartesian.fac, j, IsCartesian.fac])⟩, IsCartesian.fac]

theorem OMA.solution : type_of% @OMA.S_mo_495211.main := by
  rintro B _ E _ F _ _ q _ _ G rfl hG
  refine ⟨fun H => ?_, fun H => ?_⟩
  · have : ∀ y, ∃ (l : E) (u : y ⟶ G.obj l), q.IsHomLift (𝟙 (q.obj y)) u ∧ ∀ z (t : y ⟶ G.obj z), q.IsHomLift (𝟙 (q.obj y)) t →
        ∃! s : l ⟶ z, (G ⋙ q).IsHomLift (𝟙 (q.obj y)) s ∧ u ≫ G.map s = t := fun y => by
      let a := Adjunction.ofIsRightAdjoint (onFiber (G ⋙ q) q G rfl (q.obj y))
      refine ⟨_, (a.unit.app ⟨y, rfl⟩).1, (a.unit.app ⟨y, rfl⟩).2, fun z t h => ?_⟩
      obtain ⟨s, e, w⟩ := (a.homEquiv ⟨y, rfl⟩ ⟨z, codomain_eq q (𝟙 _) t⟩).bijective.existsUnique ⟨t, h⟩
      exact ⟨s.1, ⟨s.2, congrArg Subtype.val e⟩, fun r i => congrArg Subtype.val (w ⟨r, i.1⟩ (Subtype.ext i.2))⟩
    choose l u v w using this
    let e y x := Equiv.ofBijective _ (U hG (u y) (v y) (w y) x)
    have n y x z (g : x ⟶ z) k : e y z (k ≫ g) = e y x k ≫ G.map g := by simp [e]
    let P := Adjunction.leftAdjointOfEquiv e n
    let adj : P ⊣ G := Adjunction.adjunctionOfEquivLeft e n
    have v y : q.IsHomLift (𝟙 (q.obj y)) (adj.unit.app y) := by
      have : adj.unit.app y = e y _ (𝟙 _) := by simp [adj]
      simpa [this, e] using v y
    have h : P ⋙ G ⋙ q = q := CategoryTheory.Functor.ext (fun y => codomain_eq q (𝟙 (q.obj y)) (u y)) fun y z f => by
      have := v z
      have := C (G := G) (q.map f) (adj.unit.app y) (P.map f) (v y) ((adj.unit.naturality f : f ≫ _ = _) ▸ comp_lift_id_right q (q.map f) f (adj.unit.app z))
      exact fac' (G ⋙ q) (q.map f) _
    refine ⟨_, adj, h, v, fun b => ⟨?_⟩, fun _ a => ⟨a.leftAdjointUniq adj⟩⟩
    exact {
      unit := ⟨fun y => ⟨adj.unit.app y.1, by obtain ⟨y, rfl⟩ := y; exact v y⟩, fun _ _ f => Subtype.ext (adj.unit.naturality f.1)⟩
      counit := ⟨fun x => ⟨adj.counit.app x.1, by
        obtain ⟨x, rfl⟩ := x
        exact C (G := G) _ (adj.unit.app (G.obj x)) (adj.counit.app x : l _ ⟶ x) (v _) (by rw [adj.right_triangle_components]; exact IsHomLift.id rfl)⟩, fun _ _ f => Subtype.ext (adj.counit.naturality f.1)⟩
      left_triangle_components := fun y => Subtype.ext (adj.left_triangle_components y.1)
      right_triangle_components := fun x => Subtype.ext (adj.right_triangle_components x.1) }
  · have V x z : Function.Bijective (G.map : (x ⟶ z) → _) := by
      convert U hG (𝟙 (G.obj x)) (IsHomLift.id rfl) (fun z t h => ?_) z
      · simp
      · obtain ⟨s, e, w⟩ := ((FullyFaithful.ofFullyFaithful (onFiber (G ⋙ q) q G rfl (q.obj (G.obj x)))).map_bijective ⟨x, rfl⟩ ⟨z, codomain_eq q (𝟙 _) t⟩).existsUnique ⟨t, h⟩
        exact ⟨s.1, ⟨s.2, (Category.id_comp _).trans (congrArg Subtype.val e)⟩, fun r i => congrArg Subtype.val (w ⟨r, i.1⟩ (Subtype.ext ((Category.id_comp _).symm.trans i.2)))⟩
    exact { faithful := ⟨fun h => (V _ _).1 h⟩, full := ⟨(V _ _).2⟩, essSurj := ⟨fun y => ⟨_, ⟨Fiber.fiberInclusion.mapIso ((onFiber (G ⋙ q) q G rfl (q.obj y)).objObjPreimageIso ⟨y, rfl⟩)⟩⟩⟩ }
