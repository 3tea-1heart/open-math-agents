import OMAStatements.S_wp_problem_of_finding_the_ultimate_core_model_one_that_contains_all_large_cardinals

open OMA.S_wp_problem_of_finding_the_ultimate_core_model_one_that_contains_all_large_cardinals

private lemma ultimate_unique {α : Type} (Core : (α → Prop) → Prop)
    (LargeCard : (α → Prop) → Prop) (M₁ M₂ : α → Prop)
    (h₁ : IsUltimateCoreModel Core LargeCard M₁)
    (h₂ : IsUltimateCoreModel Core LargeCard M₂) :
    ∀ x, M₁ x ↔ M₂ x := by
  intro x
  exact ⟨fun hx => h₁.2.2 M₂ h₂.1 h₂.2.1 x hx, fun hx => h₂.2.2 M₁ h₁.1 h₁.2.1 x hx⟩

private lemma ultimate_eq_intersection {α : Type} (Core : (α → Prop) → Prop)
    (LargeCard : (α → Prop) → Prop) (M : α → Prop)
    (h : IsUltimateCoreModel Core LargeCard M) :
    ∀ x, M x ↔ CoreIntersection Core LargeCard x := by
  intro x
  constructor
  · intro hx N hN hNL
    exact h.2.2 N hN hNL x hx
  · intro hx
    exact hx M h.1 h.2.1

private lemma ultimate_mono {α : Type} (Core : (α → Prop) → Prop)
    (LC₁ LC₂ : (α → Prop) → Prop) (M₁ M₂ : α → Prop)
    (hsub : ∀ C, LC₁ C → LC₂ C)
    (h₁ : IsUltimateCoreModel Core LC₁ M₁)
    (h₂ : IsUltimateCoreModel Core LC₂ M₂) :
    ∀ x, M₁ x → M₂ x := by
  intro x hx
  apply h₁.2.2 M₂ h₂.1
  · intro C hC y hy
    exact h₂.2.1 C (hsub C hC) y hy
  · exact hx

theorem OMA.solution : type_of% @OMA.S_wp_problem_of_finding_the_ultimate_core_model_one_that_contains_all_large_cardinals.main :=
  ⟨ultimate_unique, ultimate_eq_intersection, ultimate_mono⟩
