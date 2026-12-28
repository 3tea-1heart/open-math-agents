import OMAReductions.R_mo_233002_R1_H2_R1

namespace OMA.R_mo_233002_R1_H2_R1_H1_R1
open scoped ContDiff Manifold

/-- Upper bound for asymptotic dimension in the finite-step formulation. -/
def H1 : Prop :=
  ∀ (d : ℕ) (op : Group (EuclideanSpace ℝ (Fin d))),
    let N := EuclideanSpace ℝ (Fin d)
    letI : Group N := op
    LieGroup (modelWithCornersSelf ℝ N) ∞ N → Group.IsNilpotent N →
    ∀ Γ : Subgroup N, DiscreteTopology Γ → CompactSpace (N ⧸ Γ) →
      ∀ D : Set Γ, D.Finite → ∃ (c : Γ → Fin (d+1)) (K : Set Γ), K.Finite ∧
        ∀ x y : Γ, Relation.ReflTransGen
          (fun a b => c a = c b ∧ a⁻¹ * b ∈ D) x y → x⁻¹ * y ∈ K

/-- Converse for one cocompact subgroup, independent of any embedding. -/
def H2 : Prop :=
  ∀ (d : ℕ) (op : Group (EuclideanSpace ℝ (Fin d))),
    let N := EuclideanSpace ℝ (Fin d)
    letI : Group N := op
    LieGroup (modelWithCornersSelf ℝ N) ∞ N → Group.IsNilpotent N →
    ∀ Γ : Subgroup N, DiscreteTopology Γ → CompactSpace (N ⧸ Γ) →
      ∀ n : ℕ, (∀ D : Set Γ, D.Finite → ∃ (c : Γ → Fin (n+1)) (K : Set Γ), K.Finite ∧
        ∀ x y : Γ, Relation.ReflTransGen
          (fun a b => c a = c b ∧ a⁻¹ * b ∈ D) x y → x⁻¹ * y ∈ K) → d ≤ n

/-- Pull back a colouring at a scale adapted to the finite increments.
The backward condition bounds endpoint differences independently of chain length. -/
lemma pull {A B : Type} [Group A] [Group B] (f : A → B)
    (forward : ∀ s : A, (Set.range fun x => (f x)⁻¹ * f (x*s)).Finite)
    (back : ∀ t : B, {s : A | ∃ x : A, (f x)⁻¹ * f (x*s) = t}.Finite)
    {n : ℕ}
    (paint : ∀ D : Set B, D.Finite → ∃ (c : B → Fin (n+1)) (K : Set B), K.Finite ∧
      ∀ x y : B, Relation.ReflTransGen
        (fun a b => c a = c b ∧ a⁻¹ * b ∈ D) x y → x⁻¹ * y ∈ K)
    (D : Set A) (hD : D.Finite) :
    ∃ (c : A → Fin (n+1)) (K : Set A), K.Finite ∧
      ∀ x y : A, Relation.ReflTransGen
        (fun a b => c a = c b ∧ a⁻¹ * b ∈ D) x y → x⁻¹ * y ∈ K := by
  let T := ⋃ s ∈ D, Set.range fun x => (f x)⁻¹ * f (x*s)
  have hT : T.Finite := hD.biUnion fun s _ => forward s
  obtain ⟨c,K,hK,chains⟩ := paint T hT
  let U := ⋃ t ∈ K, {s : A | ∃ x : A, (f x)⁻¹ * f (x*s) = t}
  have hU : U.Finite := hK.biUnion fun t _ => back t
  refine ⟨fun x => c (f x),U,hU,?_⟩
  intro x y path
  have img : Relation.ReflTransGen
      (fun a b => c a = c b ∧ a⁻¹ * b ∈ T) (f x) (f y) := by
    refine Relation.ReflTransGen.lift
      (r := fun a b => c (f a) = c (f b) ∧ a⁻¹ * b ∈ D)
      (p := fun a b => c a = c b ∧ a⁻¹ * b ∈ T) f ?_ x y path
    intro a b h
    exact ⟨h.1, Set.mem_iUnion₂.mpr ⟨a⁻¹ * b,h.2,a,by simp⟩⟩
  exact Set.mem_iUnion₂.mpr ⟨_,chains _ _ img,x,by simp⟩

theorem main : H1 → H2 → OMA.R_mo_233002_R1_H2_R1.H1 := by
  intro upper lower d e op op'
  dsimp only
  intro hN nN hL nL Γ Λ dΓ cΓ dΛ cΛ f _ forward back
  exact lower d op hN nN Γ dΓ cΓ e (pull f forward back (upper e op' hL nL Λ dΛ cΛ))

end OMA.R_mo_233002_R1_H2_R1_H1_R1
