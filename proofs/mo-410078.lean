import OMAStatements.S_mo_410078

/-!
A topological criterion for MO 410078. A meet gives the common initial
part of two branches. The corresponding distance satisfies the four-point
inequality. We derive both parametrization and comparison directly.
Credit: @fallen-blossom
-/

namespace HeightMetric

open OMA.S_mo_410078

variable {X : Type*}

private def Four (d : X → X → ℝ) : Prop :=
  ∀ p q x y, d p q + d x y ≤ d p x + d q y ∨ d p q + d x y ≤ d p y + d q x

section

variable [SemilatticeInf X] (h : X → ℝ) (hs : StrictMono h)
  (chain : ∀ a b c : X, a ≤ c → b ≤ c → a ≤ b ∨ b ≤ a)

include hs chain in
private theorem fork (p q x : X) :
    h (p ⊓ x) ≤ h (p ⊓ q) ∨ h (q ⊓ x) ≤ h (p ⊓ q) :=
  (chain (p ⊓ x) (q ⊓ x) x inf_le_right inf_le_right).imp
    (fun w => hs.monotone (le_inf inf_le_left (w.trans inf_le_left)))
    (fun w => hs.monotone (le_inf (w.trans inf_le_left) inf_le_left))

private noncomputable def len (x y : X) : ℝ := h x + h y - 2 * h (x ⊓ y)

private theorem len_comm (x y : X) : len h x y = len h y x := by
  simp only [len, inf_comm, add_comm]

include hs chain in
private theorem four : Four (len h) := by
  intro p q x y
  have := fork h hs chain p q x
  have := fork h hs chain p q y
  have := fork h hs chain x y p
  have := fork h hs chain x y q
  grind [len, inf_comm]

private noncomputable abbrev metric : MetricSpace X where
  dist := len h
  dist_self x := by simp [len, two_mul]
  dist_comm := len_comm h
  dist_triangle x y z := by
    have := four h hs chain x z y y
    grind [len, inf_idem, inf_comm]
  eq_of_dist_eq_zero {x y} (w : len h x y = 0) := by
    unfold len at w
    have := hs.monotone (inf_le_left : x ⊓ y ≤ x)
    have := hs.monotone (inf_le_right : x ⊓ y ≤ y)
    exact le_antisymm (by_contra fun k => by linarith [hs (inf_lt_left.2 k)])
      (by_contra fun k => by linarith [hs (inf_lt_right.2 k)])

variable [TopologicalSpace X] [ConnectedSpace X] [ContinuousInf X] (hh : Continuous h)

include hs hh chain in
private theorem fill (x y : X) (r : ℝ) (hr : r ∈ Set.Icc 0 (len h x y)) :
    ∃ p, len h x p = r ∧ len h p y = len h x y - r := by
  wlog ht : r ≤ h x - h (x ⊓ y) generalizing x y r
  · obtain ⟨p, _⟩ := this y x (len h x y - r) (by simp [len_comm h y, hr.1, hr.2])
      (by grind [len, inf_comm])
    exact ⟨p, by grind [len_comm], by grind [len_comm]⟩
  obtain ⟨z, hz : h (x ⊓ z) = h x - r⟩ := intermediate_value_univ y x
    (f := fun z => h (x ⊓ z)) (by fun_prop) (show h x - r ∈ _ by simp [hr.1]; linarith)
  have m : x ⊓ y ≤ x ⊓ z := (chain _ _ x inf_le_left inf_le_left).elim id fun w =>
    (w.eq_of_not_lt fun l => by linarith [hs l]).ge
  have e : x ⊓ z ⊓ y = x ⊓ y :=
    (inf_le_inf_right y inf_le_left).antisymm (le_inf m inf_le_right)
  refine ⟨x ⊓ z, ?_, ?_⟩ <;> simp only [len, e, inf_left_idem] <;> linarith

end

variable [MetricSpace X]

private theorem segments (hf : Four (dist : X → X → ℝ))
    (hi : ∀ x y : X, ∀ r ∈ Set.Icc 0 (dist x y), ∃ p, dist x p = r ∧ dist p y = dist x y - r) :
    Segments X := by
  intro x y
  have : Nonempty X := ⟨x⟩
  choose! γ hγ using hi x y
  refine ⟨γ, (dist_eq_zero.1 (hγ 0 ⟨le_rfl, dist_nonneg⟩).1).symm,
    dist_eq_zero.1 ((hγ _ ⟨dist_nonneg, le_rfl⟩).2.trans (sub_self _)), fun s hs t ht => ?_⟩
  have := hγ s hs
  have := hγ t ht
  have := hf (γ s) (γ t) x y
  have := dist_triangle x (γ t) (γ s)
  have := dist_triangle x (γ s) (γ t)
  grind [dist_comm]

private theorem compare (hf : Four (dist : X → X → ℝ))
    {Y : Type} [MetricSpace Y] (x y z : X) (u v w : Y)
    (_ : dist u v = dist x y) (_ : dist u w = dist x z)
    (_ : dist v w = dist y z) : Thin x y z u v w := by
  intro p q a b _ _ _ _ _ _
  have := hf p q x y
  have := hf q y x z
  have := dist_triangle u a b
  have := dist_triangle u b a
  have := dist_triangle v a w
  have := dist_triangle a b w
  grind [dist_comm]

private theorem allModels (hf : Four (dist : X → X → ℝ)) : Comparison X := by
  refine ⟨fun _ _ => compare hf, fun κ Y _ hY x y z h => ?_⟩
  have ⟨u, v, w, h₁, h₂, h₃⟩ := hY.2 _ _ _ dist_nonneg dist_nonneg dist_nonneg
    (dist_triangle_right x y z) (dist_triangle x y z) (dist_triangle_left y z x) h
  exact ⟨u, v, w, h₁, h₂, h₃, compare hf x y z u v w h₁ h₂ h₃⟩

end HeightMetric

open HeightMetric in
theorem OMA.solution : type_of% @OMA.S_mo_410078.main := by
  intro X T _ _ _ _ h hh hs chain
  let m := metric h hs chain
  obtain ⟨⟨⟨e⟩, _⟩, _⟩ := @Continuous.isClosedEmbedding X X T (_) _ _ id
    ((continuous_iff_continuous_dist (f := id)).2
      (show Continuous fun p : X × X => len h p.1 p.2 by unfold len; fun_prop))
    Function.injective_id
  cases e.trans induced_fun_id
  exact ⟨m, rfl, fun _ _ => rfl, inferInstance,
    segments (four h hs chain) (fill h hs chain hh), allModels (four h hs chain)⟩
