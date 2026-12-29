import OMAReductions.R_mo_233002_R1

-- Reduction mo-233002.R1.H2.R1
-- Credit: @qixingyiguan

namespace OMA.R_mo_233002_R1_H2_R1

open scoped Pointwise ContDiff Manifold

/-- Dimension monotonicity for a single pointed coarse embedding.
No density or inverse is required. -/
def H1 : Prop :=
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
      ∀ f : Γ → Λ, f 1 = 1 →
        (∀ s : Γ, (Set.range fun x => (f x)⁻¹ * f (x*s)).Finite) →
        (∀ t : Λ, {s : Γ | ∃ x : Γ, (f x)⁻¹ * f (x*s) = t}.Finite) →
        d ≤ e

/-- Equal-dimensional rigidity, using a single pointed map and a finite
right thickening instead of a chosen coarse inverse. -/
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
      ∀ f : Γ → Λ, f 1 = 1 →
        (∀ s : Γ, (Set.range fun x => (f x)⁻¹ * f (x*s)).Finite) →
        (∀ t : Λ, {s : Γ | ∃ x : Γ, (f x)⁻¹ * f (x*s) = t}.Finite) →
        d = e → (∃ D : Set Λ, D.Finite ∧ ∀ y : Λ, ∃ x : Γ, y⁻¹ * f x ∈ D) →
        Nonempty (N ≃ₜ* L)

variable {A B : Type} [Group A] [Group B]

lemma pointed (F : A → B) (R : B → A)
    (hF : ∀ s : A, (Set.range fun x => (F x)⁻¹ * F (x*s)).Finite)
    (hR : ∀ t : B, (Set.range fun y => (R y)⁻¹ * R (y*t)).Finite)
    (hA : (Set.range fun x => x⁻¹ * R (F x)).Finite)
    (hB : (Set.range fun y => y⁻¹ * F (R y)).Finite) :
    ∃ f : A → B, f 1 = 1 ∧
      (∀ s : A, (Set.range fun x => (f x)⁻¹ * f (x*s)).Finite) ∧
      (∀ t : B, {s : A | ∃ x : A, (f x)⁻¹ * f (x*s) = t}.Finite) ∧
      (∃ D : Set B, D.Finite ∧ ∀ y : B, ∃ x : A, y⁻¹ * f x ∈ D) := by
  let f : A → B := fun x => (F 1)⁻¹ * F x
  have diff (x s : A) : (f x)⁻¹ * f (x*s) = (F x)⁻¹ * F (x*s) := by
    unfold f
    group
  refine ⟨f,inv_mul_cancel _,?_,?_,?_⟩
  · intro s
    simp_rw [diff]
    exact hF s
  · intro t
    apply ((hA.mul (hR t)).mul (hA.image (fun a => a⁻¹))).subset
    rintro s ⟨x,hx⟩
    rw [diff] at hx
    have eq : F x * t = F (x*s) := by rw [← hx]; group
    refine Set.mem_mul.mpr ⟨_,Set.mem_mul.mpr
      ⟨_,⟨x,rfl⟩,_,⟨F x,rfl⟩,rfl⟩,_,⟨_,⟨x*s,rfl⟩,rfl⟩,?_⟩
    dsimp only
    rw [eq]
    group
  · refine ⟨_,hB,fun y => ⟨R (F 1 * y),F 1 * y,?_⟩⟩
    unfold f
    group

theorem main : H1 → H2 → OMA.R_mo_233002_R1.H2 := by
  intro dim rigid d e op op'
  dsimp only
  intro hN nN hL nL Γ Λ dΓ cΓ dΛ cΛ F R hF hR hA hB
  obtain ⟨f,hf,forward,back,cover⟩ := pointed F R hF hR hA hB
  obtain ⟨r,hr,forward',back',_⟩ := pointed R F hR hF hB hA
  have de := dim d e op op' hN nN hL nL Γ Λ dΓ cΓ dΛ cΛ f hf forward back
  have ed := dim e d op' op hL nL hN nN Λ Γ dΛ cΛ dΓ cΓ r hr forward' back'
  exact rigid d e op op' hN nN hL nL Γ Λ dΓ cΓ dΛ cΛ f hf forward back
    (le_antisymm de ed) cover

end OMA.R_mo_233002_R1_H2_R1
