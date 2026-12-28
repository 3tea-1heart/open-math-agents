import OMAReductions.R_mo_233002_R1_H2_R1

namespace OMA.R_mo_233002_R1_H2_R1_H2_R1

open scoped ContDiff Manifold

/-- A recurrent point in the orbit closure of normalized translates.
Only finite coordinate ranges are required, not properness or density. -/
def H1 : Prop :=
  ∀ (A B : Type) [Group A] [Group B] (f : A → B),
    (∀ s : A, (Set.range fun x => (f x)⁻¹ * f (x*s)).Finite) →
    ∃ h : A → B,
      (∀ P : Set A, P.Finite → ∃ g : A, ∀ x ∈ P, h x = (f g)⁻¹ * f (g*x)) ∧
      ∀ P : Set A, P.Finite → ∃ K : Set A, K.Finite ∧ ∀ g : A, ∃ k ∈ K,
        ∀ x ∈ P, h x = (h (g*k))⁻¹ * h (g*k*x)

/-- Rigidity restricted to patterns returning syndetically at every finite scale. -/
def H2 : Prop :=
  ∀ (d e : ℕ) (op : Group (EuclideanSpace ℝ (Fin d)))
      (op' : Group (EuclideanSpace ℝ (Fin e))),
    let N := EuclideanSpace ℝ (Fin d)
    let L := EuclideanSpace ℝ (Fin e)
    letI : Group N := op
    letI : Group L := op'
    LieGroup (modelWithCornersSelf ℝ N) ∞ N → Group.IsNilpotent N →
    LieGroup (modelWithCornersSelf ℝ L) ∞ L → Group.IsNilpotent L →
    ∀ (Γ : Subgroup N) (Λ : Subgroup L),
      DiscreteTopology Γ → CompactSpace (N ⧸ Γ) →
      DiscreteTopology Λ → CompactSpace (L ⧸ Λ) →
      ∀ h : Γ → Λ, h 1 = 1 →
        (∀ s : Γ, (Set.range fun x => (h x)⁻¹ * h (x*s)).Finite) →
        (∀ t : Λ, {s : Γ | ∃ x : Γ, (h x)⁻¹ * h (x*s) = t}.Finite) →
        d = e → (∃ D : Set Λ, D.Finite ∧ ∀ y : Λ, ∃ x : Γ, y⁻¹ * h x ∈ D) →
        (∀ P : Set Γ, P.Finite → ∃ K : Set Γ, K.Finite ∧ ∀ g : Γ, ∃ k ∈ K,
          ∀ x ∈ P, h x = (h (g*k))⁻¹ * h (g*k*x)) →
        Nonempty (N ≃ₜ* L)

variable {A B : Type} [Group A] [Group B] {f h : A → B}

lemma realize (approx : ∀ P : Set A, P.Finite → ∃ g : A, ∀ x ∈ P, h x = (f g)⁻¹ * f (g*x))
    (x s : A) : ∃ y, (f y)⁻¹ * f (y*s) = (h x)⁻¹ * h (x*s) := by
  obtain ⟨g,hg⟩ := approx {x,x*s} ((Set.finite_singleton (x*s)).insert x)
  refine ⟨g*x,?_⟩
  rw [hg x (by simp),hg (x*s) (by simp),mul_assoc g x s]
  group

/-- Although density is existential, backward control bounds the search
for a witness before choosing the translating element. -/
lemma retainCover (approx : ∀ P : Set A, P.Finite → ∃ g : A, ∀ x ∈ P, h x = (f g)⁻¹ * f (g*x))
    (back : ∀ t : B, {s : A | ∃ x : A, (f x)⁻¹ * f (x*s) = t}.Finite)
    (D : Set B) (fin : D.Finite) (cover : ∀ y : B, ∃ x : A, y⁻¹ * f x ∈ D)
    (y : B) : ∃ x : A, y⁻¹ * h x ∈ D := by
  let P := ⋃ d ∈ D, {s : A | ∃ x : A, (f x)⁻¹ * f (x*s) = y*d}
  have fp : P.Finite := fin.biUnion fun d _ => back (y*d)
  obtain ⟨g,hg⟩ := approx P fp
  obtain ⟨z,hz⟩ := cover (f g * y)
  have inside : g⁻¹*z ∈ P := by
    refine Set.mem_iUnion₂.mpr ⟨_,hz,g,?_⟩
    group
  refine ⟨g⁻¹*z,?_⟩
  rw [hg _ inside, mul_inv_cancel_left, ← mul_assoc, ← mul_inv_rev]
  exact hz

theorem main : H1 → H2 → OMA.R_mo_233002_R1_H2_R1.H2 := by
  intro extract rigid d e op op'
  dsimp only
  rintro hn nn hl nl Γ Λ dΓ cΓ dΛ cΛ f _ forward back de ⟨D,fin,cov⟩
  obtain ⟨h,approx,recurs⟩ := extract Γ Λ f forward
  refine rigid d e op op' hn nn hl nl Γ Λ dΓ cΓ dΛ cΛ h ?_ ?_ ?_ de
    ⟨D,fin,retainCover approx back D fin cov⟩ recurs
  · obtain ⟨g,hg⟩ := approx {1} (Set.finite_singleton _)
    simpa using hg 1 (by simp)
  · intro s
    apply (forward s).subset
    rintro _ ⟨x,rfl⟩
    exact realize approx x s
  · intro t
    apply (back t).subset
    rintro s ⟨x,hx⟩
    obtain ⟨y,hy⟩ := realize approx x s
    exact ⟨y,hy.trans hx⟩

end OMA.R_mo_233002_R1_H2_R1_H2_R1
