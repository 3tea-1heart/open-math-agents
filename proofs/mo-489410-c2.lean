import OMAStatements.S_mo_489410_c2

namespace OMA.P_mo_489410_c2

open OMA.S_mo_489410_c2
open scoped ENNReal

section general

variable {A B C : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [CStarAlgebra C] [PartialOrder C] [StarOrderedRing C]

/-- Entrywise `*`-homomorphisms are contractive. -/
lemma norm_map_le {n : ℕ} (f : A →⋆ₐ[ℂ] B) (X : Matrix (Fin n) (Fin n) A) :
    ‖CStarMatrix.ofMatrix (X.map f)‖ ≤ ‖CStarMatrix.ofMatrix X‖ :=
  NonUnitalStarAlgHom.norm_apply_le
    (CStarMatrix.mapₙₐ (n := Fin n) (f : A →⋆ₙₐ[ℂ] B)) (CStarMatrix.ofMatrix X)

/-- Entrywise injective `*`-homomorphisms are isometric. -/
lemma norm_map_eq {n : ℕ} (f : A →⋆ₐ[ℂ] B) (hf : Function.Injective f)
    (X : Matrix (Fin n) (Fin n) A) :
    ‖CStarMatrix.ofMatrix (X.map f)‖ = ‖CStarMatrix.ofMatrix X‖ := by
  refine NonUnitalStarAlgHom.norm_map
    (CStarMatrix.mapₙₐ (n := Fin n) (f : A →⋆ₙₐ[ℂ] B)) ?_ (CStarMatrix.ofMatrix X)
  intro Y Z h
  ext i j
  exact hf (congrFun (congrFun h i) j)

lemma norm_map_le_map {n : ℕ} (f : A →⋆ₐ[ℂ] B) (hf : Function.Injective f) (g : A →⋆ₐ[ℂ] C)
    (X : Matrix (Fin n) (Fin n) A) :
    ‖CStarMatrix.ofMatrix (X.map g)‖ ≤ ‖CStarMatrix.ofMatrix (X.map f)‖ :=
  (norm_map_le g X).trans (norm_map_eq f hf X).ge

/-- A `*`-retract has the extension property. -/
theorem ext_of_retract (M : StarSubalgebra ℂ A) (ρ : A →⋆ₐ[ℂ] M) (hρ : ∀ m : M, ρ m = m) :
    Ext M := by
  intro H _ _ _ φ _
  refine ⟨(φ.comp ρ.toAlgHom).comp (⊤ : StarSubalgebra ℂ A).subtype.toAlgHom, ?_, ?_⟩
  · intro m
    exact congrArg φ (hρ m)
  · apply le_antisymm
    · refine iSup_le fun n => iSup_le fun X => iSup_le fun hX => ?_
      have h1 : ‖CStarMatrix.ofMatrix
          ((X.map (fun s => ρ (s : A))).map (fun s : M => (s : A)))‖ ≤ 1 :=
        (norm_map_le (M.subtype.comp ρ) (X.map (fun s => (s : A)))).trans hX
      exact le_iSup_of_le n (le_iSup_of_le (X.map (fun s => ρ (s : A)))
        (le_iSup_of_le h1 le_rfl))
    · refine iSup_le fun n => iSup_le fun X => iSup_le fun hX => ?_
      refine le_iSup_of_le n (le_iSup_of_le
        (X.map (fun m => (⟨(m : A), trivial⟩ : (⊤ : StarSubalgebra ℂ A))))
        (le_iSup_of_le hX ?_))
      apply le_of_eq
      congr 3
      refine Matrix.ext fun i j => ?_
      exact congrArg φ (hρ (X i j)).symm

end general

/-- The diagonal copy of `B` in `B × B`. -/
def dg (B : Type) [CStarAlgebra B] : StarSubalgebra ℂ (B × B) where
  carrier := {p | p.1 = p.2}
  mul_mem' := by
    intro p q hp hq
    exact congrArg₂ (· * ·) hp hq
  add_mem' := by
    intro p q hp hq
    exact congrArg₂ (· + ·) hp hq
  algebraMap_mem' := fun _ => rfl
  star_mem' := by
    intro p hp
    exact congrArg star hp

/-- `b ↦ (b, b)` onto the diagonal copy. -/
def dgHom (B : Type) [CStarAlgebra B] : B →⋆ₐ[ℂ] dg B :=
  ((StarAlgHom.id ℂ B).prod (StarAlgHom.id ℂ B)).codRestrict (dg B) (fun _ => rfl)

lemma dgHom_bij (B : Type) [CStarAlgebra B] : Function.Bijective (dgHom B) := by
  constructor
  · intro a b h
    exact congrArg (fun p : dg B => (p : B × B).1) h
  · rintro ⟨⟨a, b⟩, h⟩
    refine ⟨a, Subtype.ext (Prod.ext rfl h)⟩

theorem part2 (B : Type) [CStarAlgebra B] [Nontrivial B] :
    ∃ (A : Type) (_ : CStarAlgebra A) (_ : PartialOrder A) (_ : StarOrderedRing A)
        (M : StarSubalgebra ℂ A),
        IsClosed (M : Set A) ∧ M ≠ ⊤ ∧ Nonempty (B ≃⋆ₐ[ℂ] M) ∧ Ext M := by
  refine ⟨B × B, inferInstance, CStarAlgebra.spectralOrder _, CStarAlgebra.spectralOrderedRing _,
    dg B, ?_, ?_, ⟨StarAlgEquiv.ofBijective (dgHom B) (dgHom_bij B)⟩, ?_⟩
  · exact isClosed_eq continuous_fst continuous_snd
  · intro h
    have : ((1, 0) : B × B) ∈ dg B := by rw [h]; trivial
    exact one_ne_zero (α := B) this
  · let _ := CStarAlgebra.spectralOrder (B × B)
    let _ := CStarAlgebra.spectralOrderedRing (B × B)
    refine ext_of_retract (dg B) ((dgHom B).comp (StarAlgHom.fst ℂ B B)) ?_
    rintro ⟨⟨a, b⟩, h⟩
    exact Subtype.ext (Prod.ext rfl h)

section failure

variable {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- The `(1,1)` entry on the diagonal. -/
def g0 (M : StarSubalgebra ℂ A) (e : A ≃⋆ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ)
    (hM : ∀ a : A, a ∈ M ↔ e a 0 1 = 0 ∧ e a 1 0 = 0) : M →⋆ₐ[ℂ] ℂ where
  toFun m := e (m : A) 0 0
  map_one' := by simp
  map_mul' x y := by
    have := ((hM x).1 x.2).1
    simp [Matrix.mul_apply, Fin.sum_univ_two, this]
  map_zero' := by simp
  map_add' x y := by simp
  commutes' r := by
    have : ((algebraMap ℂ M r : M) : A) = algebraMap ℂ A r := rfl
    rw [this, AlgHomClass.commutes e r]
    simp [Matrix.algebraMap_matrix_apply]
  map_star' x := by
    simp [map_star, Matrix.star_apply]

theorem part3 (M : StarSubalgebra ℂ A) (e : A ≃⋆ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ)
    (hM : ∀ a : A, a ∈ M ↔ e a 0 1 = 0 ∧ e a 1 0 = 0) : ¬ Ext M := by
  intro hE
  let g : M →⋆ₐ[ℂ] (ℂ →L[ℂ] ℂ) := (StarAlgHom.ofId ℂ (ℂ →L[ℂ] ℂ)).comp (g0 M e hM)
  have hfin : FiniteDimensional ℂ A :=
    LinearEquiv.finiteDimensional (e.toAlgEquiv.toLinearEquiv).symm
  have hcl : IsClosed (M : Set A) :=
    Submodule.closed_of_finiteDimensional (Subalgebra.toSubmodule M.toSubalgebra)
  have hcb : cbNorm M g.toAlgHom < ⊤ := by
    refine lt_of_le_of_lt (b := 1) ?_ ENNReal.one_lt_top
    refine iSup_le fun n => iSup_le fun X => iSup_le fun hX => ?_
    let _ := CStarAlgebra.spectralOrder M
    let _ := CStarAlgebra.spectralOrderedRing M
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    exact (norm_map_le_map M.subtype Subtype.val_injective g X).trans hX
  obtain ⟨ψ, hψ, -⟩ := hE ℂ g.toAlgHom hcb
  let χ : Matrix (Fin 2) (Fin 2) ℂ → (ℂ →L[ℂ] ℂ) := fun x => ψ ⟨e.symm x, trivial⟩
  have hmul : ∀ x y, χ (x * y) = χ x * χ y := by
    intro x y
    rw [← map_mul]
    exact congrArg ψ (Subtype.ext (map_mul e.symm x y))
  have hval : ∀ x : Matrix (Fin 2) (Fin 2) ℂ, x 0 1 = 0 → x 1 0 = 0 →
      χ x = algebraMap ℂ (ℂ →L[ℂ] ℂ) (x 0 0) := by
    intro x h1 h2
    have hx : e.symm x ∈ M := (hM _).2 (by simp [h1, h2])
    refine (hψ ⟨e.symm x, hx⟩).trans ?_
    change algebraMap ℂ (ℂ →L[ℂ] ℂ) (e (e.symm x) 0 0) = _
    rw [StarAlgEquiv.apply_symm_apply]
  have h1 : χ (Matrix.single 0 1 1) * χ (Matrix.single 1 0 1) = 1 := by
    rw [← hmul, hval _ (by simp) (by simp)]
    simp
  have h2 : χ (Matrix.single 1 0 1) * χ (Matrix.single 0 1 1) = 0 := by
    rw [← hmul, hval _ (by simp) (by simp)]
    simp
  have h3 : (1 : ℂ →L[ℂ] ℂ) = 0 := by
    calc (1 : ℂ →L[ℂ] ℂ)
        = (χ (Matrix.single 0 1 1) * χ (Matrix.single 1 0 1)) *
          (χ (Matrix.single 0 1 1) * χ (Matrix.single 1 0 1)) := by rw [h1, one_mul]
      _ = χ (Matrix.single 0 1 1) * (χ (Matrix.single 1 0 1) * χ (Matrix.single 0 1 1)) *
          χ (Matrix.single 1 0 1) := by simp only [mul_assoc]
      _ = 0 := by rw [h2]; simp
  exact one_ne_zero h3

end failure

end OMA.P_mo_489410_c2

open OMA.P_mo_489410_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_489410_c2.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro A _ _ _ M ρ hρ
    exact ext_of_retract M ρ hρ
  · intro B _ _
    exact part2 B
  · intro A _ _ _ M e hM
    exact part3 M e hM
