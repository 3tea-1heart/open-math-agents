import OMAStatements.S_mo_330956

section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated OMA.S_mo_330956

namespace OMA.P330956

variable {C : Type 1} [Category.{0} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] {X Y Z W : C}
  {f : X ⟶ Y} {g : Y ⟶ Z} {h : Z ⟶ W}

lemma mor3 {K X' Y' K' : C} {i : Y ⟶ K} {q} {f' : X' ⟶ Y'} {i' : Y' ⟶ K'} {q'}
    (hK : Triangle.mk f i q ∈ distTriang C) (hK' : Triangle.mk f' i' q' ∈ distTriang C) (a b)
    (h : f ≫ b = a ≫ f') : ∃ c : K ⟶ K', i ≫ c = b ≫ i' ∧ q ≫ a⟦1⟧' = c ≫ q' :=
  complete_distinguished_triangle_morphism _ _ hK hK' a b h

lemma value_of_toda {K : C} {i : Y ⟶ K} {q} (hK : Triangle.mk f i q ∈ distTriang C) {β}
    (hβ : β ∈ Toda f g h) : ValueOn f g h i q β := by
  obtain ⟨K', i', q', hK', u, hu, hu'⟩ := hβ
  obtain ⟨c, h1, h2⟩ := mor3 hK hK' (𝟙 X) (𝟙 Y) (by simp)
  simp at h1 h2
  exact ⟨hK, c ≫ u, by simp [reassoc_of% h1, hu], by simp [hu', ← reassoc_of% h2]⟩

lemma toda_nonempty : (Toda f g h).Nonempty ↔ f ≫ g = 0 ∧ g ≫ h = 0 := by
  constructor
  · rintro ⟨β, K, i, q, hK, u, rfl, hu'⟩
    simp [hu', reassoc_of% (show f ≫ i = 0 from comp_distTriang_mor_zero₁₂ _ hK),
      reassoc_of% (show i ≫ q = 0 from comp_distTriang_mor_zero₂₃ _ hK)]
  · rintro ⟨h1, h2⟩
    obtain ⟨K, i, q, hK⟩ := distinguished_cocone_triangle f
    obtain ⟨u, rfl⟩ := Triangle.yoneda_exact₂ _ hK g h1
    obtain ⟨β, hβ⟩ := Triangle.yoneda_exact₃ _ hK (u ≫ h) (by rwa [← Category.assoc])
    exact ⟨β, K, i, q, hK, u, rfl, hβ⟩

lemma toda_coset (β₀) (h0 : β₀ ∈ Toda f g h) (β) : β ∈ Toda f g h ↔
    ∃ a b, β = β₀ + a ≫ h + f⟦1⟧' ≫ b := by
  obtain ⟨K, i, q, hK, u, hu, hu'⟩ := h0
  constructor
  · intro hβ
    obtain ⟨-, v, hv, hv'⟩ := value_of_toda hK hβ
    obtain ⟨a, ha⟩ : ∃ a, v - u = q ≫ a :=
      Triangle.yoneda_exact₃ _ hK _ (show i ≫ (v - u) = 0 by simp [hv, hu])
    obtain ⟨b, hb⟩ : ∃ b, β₀ + a ≫ h - β = (-(f⟦1⟧')) ≫ b :=
      Triangle.yoneda_exact₃ _ (rot_of_distTriang _ hK) _
        (show q ≫ (β₀ + a ≫ h - β) = 0 by simp [← hv', ← hu', ← reassoc_of% ha])
    exact ⟨a, b, by linear_combination (norm := simp) -hb⟩
  · rintro ⟨a, b, rfl⟩
    have h2 : i ≫ q = 0 := comp_distTriang_mor_zero₂₃ _ hK
    have h3 : q ≫ f⟦1⟧' = 0 := comp_distTriang_mor_zero₃₁ _ hK
    exact ⟨K, i, q, hK, u + q ≫ a, by simp [hu, reassoc_of% h2], by simp [hu', reassoc_of% h3]⟩

lemma toda_zero {K : C} {i : Y ⟶ K} {q} (hK : Triangle.mk f i q ∈ distTriang C) :
    0 ∉ Toda f g h ↔ ∀ u : K ⟶ Z, i ≫ u = g → u ≫ h ≠ 0 := by
  refine ⟨fun h0 u hu hu' => h0 ⟨K, i, q, hK, u, hu, by simp [hu']⟩, fun H h0 => ?_⟩
  obtain ⟨-, u, hu, hu'⟩ := value_of_toda hK h0
  exact H u hu (by simp [hu'])

variable (T : Tower C) (s : ℕ)

lemma pδ : T.p s ≫ T.j s = 0 := comp_distTriang_mor_zero₁₂ _ (T.dist s)
lemma jδ : T.j s ≫ T.δ s = 0 := comp_distTriang_mor_zero₂₃ _ (T.dist s)
lemma δp : T.δ s ≫ (T.p s)⟦1⟧' = 0 := comp_distTriang_mor_zero₃₁ _ (T.dist s)

/-- lifting along the shifted map p. -/
lemma lift_j1 (a : X ⟶ (T.Y s)⟦(1 : ℤ)⟧) (ha : a ≫ (T.j s)⟦1⟧' = 0) :
    ∃ b, b ≫ (T.p s)⟦1⟧' = a := by
  obtain ⟨b, hb⟩ : ∃ b, a = b ≫ (-(T.p s)⟦1⟧') :=
    Triangle.coyoneda_exact₁ _ (rot_of_distTriang _ (T.dist s)) a ha
  exact ⟨-b, by simp [hb]⟩

lemma lift_mem (b : X ⟶ T.Y (s + 1)) :
    (b ≫ T.j (s + 1))⟦1⟧' ∈ Toda (b ≫ T.p s) (T.j s) (T.d s) := by
  obtain ⟨K, i, q, hK⟩ := distinguished_cocone_triangle (b ≫ T.p s)
  obtain ⟨u, h1, h2⟩ := mor3 hK (T.dist s) b (𝟙 _) (by simp)
  simp at h1 h2
  exact ⟨K, i, q, hK, u, h1, by simp [Tower.d, ← reassoc_of% h2]⟩

lemma toda_lift (a : X ⟶ T.Y s) (ha : a ≫ T.j s = 0) (x : X ⟶ T.I (s + 1))
    (hx : x⟦1⟧' ∈ Toda a (T.j s) (T.d s)) :
    ∃ b : X ⟶ T.Y (s + 1), b ≫ T.p s = a ∧ b ≫ T.j (s + 1) = x := by
  obtain ⟨b, rfl⟩ : ∃ b, a = b ≫ T.p s := Triangle.coyoneda_exact₂ _ (T.dist s) a ha
  obtain ⟨c, e, h⟩ := (toda_coset _ (lift_mem T s b) _).1 hx
  obtain ⟨e, rfl⟩ := (shiftFunctor C _).map_surjective e
  obtain ⟨d, rfl⟩ := T.factor _ _ e
  simp [← Functor.map_comp, reassoc_of% pδ T s] at h
  refine ⟨b + (shiftFunctor C _).preimage (c ≫ T.δ s), ?_, ?_⟩ <;>
    apply (shiftFunctor C (1 : ℤ)).map_injective <;> simp [h, Tower.d, δp]

lemma d2_mem (x : X ⟶ T.I s) (y) (h : T.IsD2 s x y) :
    -(y⟦1⟧') ∈ Toda x (T.d s) ((T.d (s + 1))⟦1⟧') := by
  obtain ⟨w, hw, rfl⟩ := h
  obtain ⟨K, i, q, hK⟩ := distinguished_cocone_triangle x
  obtain ⟨u, h1, h2⟩ := mor3 hK (show Triangle.mk (-(T.p (s + 1))⟦1⟧') (-(T.j (s + 1))⟦1⟧')
    (-(T.δ (s + 1))⟦1⟧') ∈ distTriang C
    from rot_of_distTriang _ (rot_of_distTriang _ (rot_of_distTriang _ (T.dist _))))
    (-w) (T.δ s) (by simp [hw])
  simp at h1 h2
  exact ⟨K, i, q, hK, -u, by simp [h1, Tower.d], by simp [Tower.d, ← reassoc_of% h2]⟩

lemma d2_ne (x : X ⟶ T.I s) : (∃ y, T.IsD2 s x y) ↔ x ≫ T.d s = 0 := by
  constructor
  · rintro ⟨y, w, hw, -⟩
    simp [Tower.d, ← reassoc_of% hw, ← Functor.map_comp, pδ]
  · intro h
    obtain ⟨w, hw⟩ := lift_j1 T (s + 1) (x ≫ T.δ s) (by simpa [Tower.d] using h)
    exact ⟨_, w, hw, rfl⟩

lemma d2_add (x : X ⟶ T.I s) (y) (h : T.IsD2 s x y) (a : X ⟶ T.I (s + 1)) :
    T.IsD2 s x (y + a ≫ T.d (s + 1)) := by
  obtain ⟨w, hw, rfl⟩ := h
  exact ⟨w + a ≫ T.δ (s + 1), by simp [hw, δp], by simp [Tower.d]⟩

lemma e3 (x : X ⟶ T.I s) : T.SurvivesToE3 s x ↔ T.IsD2 s x 0 := by
  refine ⟨fun ⟨z, hz⟩ => ⟨z ≫ (T.p (s + 2))⟦(1 : ℤ)⟧', by simp [hz],
    by simp [← Functor.map_comp, pδ]⟩, fun ⟨w, hw, h0⟩ => ?_⟩
  obtain ⟨z, hz⟩ := lift_j1 T (s + 2) w h0
  exact ⟨z, by simp [reassoc_of% hz, hw]⟩

end OMA.P330956

open OMA.P330956

theorem OMA.solution : type_of% @OMA.S_mo_330956.main := by
  intro C _ _ _ _ _ _
  refine ⟨fun X Y Z W f g h => ⟨toda_nonempty, toda_coset, fun K i q hK =>
    ⟨fun β => ⟨value_of_toda hK, fun hv => ⟨K, i, q, hv⟩⟩, toda_zero hK⟩⟩,
    fun T s X => ?_, fun T s X x => ?_⟩
  · have key (x : X ⟶ T.I (s + 1)) :
        x ≫ T.δ (s + 1) = 0 ↔ ∃ a : X ⟶ T.Y (s + 1), a ≫ T.j (s + 1) = x :=
      ⟨fun hx => (Triangle.coyoneda_exact₃ _ (T.dist _) x hx).imp fun _ => Eq.symm,
        by rintro ⟨a, rfl⟩; simp [jδ]⟩
    refine ⟨fun x => ⟨key x, (key x).trans ⟨?_, fun ⟨a, ha, h⟩ =>
      (toda_lift T s a ha x h).imp fun _ => And.right⟩⟩,
      fun a ha => ⟨fun H K i q hK u hu hu' => H ?_, fun H ⟨b, hb⟩ => ?_⟩⟩
    · rintro ⟨b, rfl⟩
      exact ⟨b ≫ T.p s, by simp [pδ], lift_mem T s b⟩
    · obtain ⟨b, hb, hb'⟩ := toda_lift T s a ha 0 ⟨K, i, q, hK, u, hu, by simp [hu']⟩
      obtain ⟨c, rfl⟩ : ∃ c, b = c ≫ T.p (s + 1) := Triangle.coyoneda_exact₂ _ (T.dist _) b hb'
      exact ⟨c, by simpa using hb⟩
    · obtain ⟨K, i, q, hK⟩ := distinguished_cocone_triangle a
      exact (toda_zero hK).2 (H K i q hK) (by simpa [hb, pδ] using lift_mem T s (b ≫ T.p (s + 1)))
  · refine ⟨d2_ne T s x, d2_mem T s x, e3 T s x,
      fun h0 h => h0 (by simpa using d2_mem T s x 0 ((e3 T s x).1 h)), fun h0 => ?_, fun hx H => ?_⟩
    · obtain ⟨y, hy⟩ := (d2_ne T s x).2 (toda_nonempty.1 ⟨0, h0⟩).1
      obtain ⟨a, b, hab⟩ := (toda_coset _ (d2_mem T s x y hy) 0).1 h0
      obtain ⟨a, rfl⟩ := (shiftFunctor C _).map_surjective a
      obtain ⟨b, rfl⟩ := (shiftFunctor C _).map_surjective b
      refine ⟨b, ?_⟩
      convert d2_add T s x y hy (-a) using 1
      apply (shiftFunctor C (1 : ℤ)).map_injective
      linear_combination (norm := (simp; abel)) -hab
    · obtain ⟨y, hy⟩ := (d2_ne T s x).2 hx
      obtain ⟨a, ha⟩ := H _ (d2_mem T s x y hy)
      refine (e3 T s x).2 ?_
      convert d2_add T s x y hy a using 1
      apply (shiftFunctor C (1 : ℤ)).map_injective
      rw [Functor.map_add, ← ha]
      simp

end
