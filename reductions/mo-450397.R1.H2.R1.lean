import OMAReductions.R_mo_450397_R1
import Mathlib

-- Credit: @kumagi
/-!
# Local fixed points on terminal number fields

The action on the top field is tested on finite residue rings and infinite places.
The tower condition only asks for an absolute embedding in a Galois overfield.
-/

namespace OMA.R_mo_450397_R1_H2_R1

open scoped NumberField
open OMA.S_mo_450397

variable {F L : Type} [Field F] [Field L] [NumberField F] [NumberField L] [Algebra F L]
lemma finite_free [IsGalois F L] (hu : EverywhereUnramified F L) (P : Ideal (𝓞 L)) [hp : P.IsPrime]
    (hne : P ≠ ⊥) : Ideal.inertia (L ≃ₐ[F] L) P = ⊥ := by
  let p := P.under (𝓞 F)
  have hpm : p.IsMaximal := (inferInstance : p.IsPrime).isMaximal (Ideal.under_ne_bot _ hne)
  have hperf : PerfectField p.ResidueField := by infer_instance
  apply Subgroup.card_eq_one.mp
  rw [Ideal.card_inertia_eq_ramificationIdxIn (G := L ≃ₐ[F] L) p P,
    Ideal.ramificationIdxIn_eq_ramificationIdx p P (L ≃ₐ[F] L)]
  exact hu.1 P hp hne

lemma infinite_free (hu : EverywhereUnramified F L) (w : NumberField.InfinitePlace L) :
    MulAction.stabilizer (L ≃ₐ[F] L) w = ⊥ :=
  (hu.2.isUnramified w).stabilizer_eq_bot

lemma transport_finite (P : Ideal (𝓞 L)) (σ : L ≃ₐ[F] L)
    (h : σ.restrictScalars ℚ ∈ Ideal.inertia (L ≃ₐ[ℚ] L) P) :
    σ ∈ Ideal.inertia (L ≃ₐ[F] L) P := h

lemma transport_infinite (w : NumberField.InfinitePlace L) (σ : L ≃ₐ[F] L)
    (h : σ.restrictScalars ℚ ∈ MulAction.stabilizer (L ≃ₐ[ℚ] L) w) :
    σ ∈ MulAction.stabilizer (L ≃ₐ[F] L) w := h

lemma degree_bound {A B : Type} [Field A] [Field B] [NumberField A] [NumberField B]
    (i : A →+* B) : Module.finrank ℚ A ≤ Module.finrank ℚ B :=
  LinearMap.finrank_le_finrank_of_injective
    (f := i.toRatAlgHom.toLinearMap) i.injective

/-- Maximality over F and domination of towers force terminality over L. -/
lemma terminal
    (cover : ∀ (E : Type) [Field E] [NumberField E] [Algebra L E],
      IsGalois L E → EverywhereUnramified L E →
      ∃ (M : Type) (_ : Field M) (_ : NumberField M) (_ : Algebra F M),
        IsGalois F M ∧ EverywhereUnramified F M ∧ Nonempty (E →+* M))
    (maximal : ∀ (M : Type) [Field M] [NumberField M] [Algebra F M],
      IsGalois F M → EverywhereUnramified F M → Nonempty (M →ₐ[F] L))
    (E : Type) [Field E] [NumberField E] [Algebra L E]
    (hG : IsGalois L E) (hu : EverywhereUnramified L E) : Module.finrank L E = 1 := by
  obtain ⟨M, _, _, _, hM, hU, ⟨i⟩⟩ := cover E hG hu
  obtain ⟨j⟩ := maximal M hM hU
  have h := degree_bound (j.toRingHom.comp i)
  rw [← Module.finrank_mul_finrank ℚ L E] at h
  have hpos := Module.finrank_pos (R := ℚ) (M := L)
  have hle : Module.finrank L E ≤ 1 := by
    exact le_of_mul_le_mul_left (by simpa using h) hpos
  exact le_antisymm hle (Module.finrank_pos (R := L) (M := E))

/-- Local freeness for absolute automorphisms yields an everywhere
unramified extension of the fixed field, including at real places. -/
lemma fixed_free {T : Type} [Field T] [NumberField T]
    (H : Subgroup (T ≃ₐ[ℚ] T))
    (hf : ∀ (σ : T ≃ₐ[ℚ] T), σ ∈ H → ∀ P : Ideal (𝓞 T), P.IsPrime → P ≠ ⊥ →
      σ ∈ Ideal.inertia (T ≃ₐ[ℚ] T) P → σ = 1)
    (hi : ∀ (σ : T ≃ₐ[ℚ] T), σ ∈ H → ∀ w : NumberField.InfinitePlace T,
      σ ∈ MulAction.stabilizer (T ≃ₐ[ℚ] T) w → σ = 1) :
    IsGalois (IntermediateField.fixedField H) T ∧
      EverywhereUnramified (IntermediateField.fixedField H) T := by
  let K := IntermediateField.fixedField H
  have hG : IsGalois K T := by
    apply IsGalois.of_card_aut_eq_finrank
    rw [IntermediateField.finrank_fixedField_eq_card]
    exact Nat.card_congr (IntermediateField.subgroupEquivAlgEquiv H).symm.toEquiv
  have hmem (σ : T ≃ₐ[K] T) : σ.restrictScalars ℚ ∈ H := by
    have hm : σ.restrictScalars ℚ ∈ K.fixingSubgroup :=
      (K.fixingSubgroupEquiv.symm σ).property
    rwa [IntermediateField.fixingSubgroup_fixedField H] at hm
  refine ⟨hG, ?_, ⟨?_⟩⟩
  · intro P hp hn
    let p := P.under (𝓞 K)
    have hpm : p.IsMaximal := (inferInstance : p.IsPrime).isMaximal (Ideal.under_ne_bot _ hn)
    have hperf : PerfectField p.ResidueField := by infer_instance
    change P.ramificationIdx (𝓞 K) = 1
    rw [← Ideal.ramificationIdxIn_eq_ramificationIdx p P (T ≃ₐ[K] T),
      ← Ideal.card_inertia_eq_ramificationIdxIn (G := T ≃ₐ[K] T) p P, Subgroup.card_eq_one]
    apply (Subgroup.eq_bot_iff_forall _).mpr
    intro σ hσ
    apply AlgEquiv.restrictScalars_injective ℚ
    exact hf _ (hmem σ) P hp hn hσ
  · intro w
    change NumberField.InfinitePlace.IsUnramified K w
    rw [NumberField.InfinitePlace.isUnramified_iff_stabilizer_eq_bot]
    apply (Subgroup.eq_bot_iff_forall _).mpr
    intro σ hσ
    apply AlgEquiv.restrictScalars_injective ℚ
    exact hi _ (hmem σ) w hσ

/-- The converse uses only unramified base change: one can embed any
other unramified Galois extension into an unramified Galois extension
of the proposed top field. This extra assumption is only for the converse. -/
lemma maximal_of_terminal
    (baseChange : ∀ (A : Type) [Field A] [NumberField A] [Algebra F A],
      IsGalois F A → EverywhereUnramified F A →
      ∃ (M : Type) (_ : Field M) (_ : NumberField M) (_ : Algebra L M) (_ : Algebra F M)
        (_ : IsScalarTower F L M), IsGalois L M ∧ EverywhereUnramified L M ∧
        Nonempty (A →ₐ[F] M))
    (ht : ∀ (M : Type) [Field M] [NumberField M] [Algebra L M],
      IsGalois L M → EverywhereUnramified L M → Module.finrank L M = 1)
    (A : Type) [Field A] [NumberField A] [Algebra F A]
    (hA : IsGalois F A) (hu : EverywhereUnramified F A) : Nonempty (A →ₐ[F] L) := by
  obtain ⟨M, _, _, _, _, _, hg, hm, ⟨j⟩⟩ := baseChange A hA hu
  have hbij := Algebra.finrank_eq_one_iff_bijective_algebraMap.mp (ht M hg hm)
  let e := AlgEquiv.ofBijective (IsScalarTower.toAlgHom F L M) hbij
  exact ⟨e.symm.toAlgHom.comp j⟩

/-- Cayley's embedding with at least two letters even for the trivial group. -/
lemma cayley (G : Type) [Group G] [Finite G] :
    ∃ n : ℕ, 2 ≤ n ∧ ∃ j : G →* Equiv.Perm (Fin n), Function.Injective j := by
  classical
  let _ := Fintype.ofFinite G
  by_cases h : Nontrivial G
  · let n := Fintype.card G
    let e := (Fintype.equivFin G).permCongrHom
    exact ⟨n, Fintype.one_lt_card, e.toMonoidHom.comp (MulAction.toPermHom G G),
      e.injective.comp MulAction.toPerm_injective⟩
  · have := not_nontrivial_iff_subsingleton.mp h
    exact ⟨2, le_rfl, 1, fun x y _ => Subsingleton.elim x y⟩

/-- Sharpness of the obstruction under unramified base change. If fixed-point-free
actions exist at every size, taking subgroups gives every finite group. -/
lemma realize_of_actions
    (bc : ∀ (K T : Type) [Field K] [Field T] [NumberField K] [NumberField T] [Algebra K T],
      IsGalois K T → EverywhereUnramified K T →
      ∀ (A : Type) [Field A] [NumberField A] [Algebra K A],
        IsGalois K A → EverywhereUnramified K A →
        ∃ (M : Type) (_ : Field M) (_ : NumberField M) (_ : Algebra T M) (_ : Algebra K M)
          (_ : IsScalarTower K T M), IsGalois T M ∧ EverywhereUnramified T M ∧
          Nonempty (A →ₐ[K] M))
    (actions : ∀ n : ℕ, 2 ≤ n →
      ∃ (T : Type) (_ : Field T) (_ : NumberField T),
        (∀ (E : Type) [Field E] [NumberField E] [Algebra T E],
          IsGalois T E → EverywhereUnramified T E → Module.finrank T E = 1) ∧
        ∃ ρ : Equiv.Perm (Fin n) →* (T ≃ₐ[ℚ] T), Function.Injective ρ ∧
          ∀ g, g ≠ 1 →
            ¬ ((∃ P : Ideal (𝓞 T), P.IsPrime ∧ P ≠ ⊥ ∧ ρ g ∈ Ideal.inertia (T ≃ₐ[ℚ] T) P) ∨
              (∃ w : NumberField.InfinitePlace T, ρ g ∈ MulAction.stabilizer (T ≃ₐ[ℚ] T) w)))
    (G : Type) [Group G] [Finite G] : IsMaximalUnramifiedRealization G := by
  obtain ⟨n, hn, j, hj⟩ := cayley G
  obtain ⟨T, _, _, ht, ρ, hi, free⟩ := actions n hn
  let f := ρ.comp j
  let H := f.range
  let K := IntermediateField.fixedField H
  have hloc (σ : T ≃ₐ[ℚ] T) (hs : σ ∈ H)
      (h : (∃ P : Ideal (𝓞 T), P.IsPrime ∧ P ≠ ⊥ ∧ σ ∈ Ideal.inertia (T ≃ₐ[ℚ] T) P) ∨
        (∃ w : NumberField.InfinitePlace T, σ ∈ MulAction.stabilizer (T ≃ₐ[ℚ] T) w)) :
      σ = 1 := by
    obtain ⟨g, rfl⟩ := hs
    have he : j g = 1 := Classical.byContradiction fun hn' => free (j g) hn' h
    change ρ (j g) = 1
    rw [he, map_one]
  obtain ⟨hg, hu⟩ := fixed_free H
    (fun σ hs P hp hn hm => hloc σ hs (.inl ⟨P, hp, hn, hm⟩))
    (fun σ hs w hw => hloc σ hs (.inr ⟨w, hw⟩))
  let e : G ≃* H := MonoidHom.ofInjective (f := f) (hi.comp hj)
  refine ⟨K, T, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    hg, hu, ⟨(e.trans (IntermediateField.subgroupEquivAlgEquiv H)).symm⟩, ?_⟩
  intro A _ _ _ hA ha
  exact maximal_of_terminal (bc K T hg hu) ht A hA ha

/-- Normal closure of an unramified tower, in the weak form needed for degrees. -/
def H1 : Prop :=
  ∀ (K T : Type) [Field K] [Field T] [NumberField K] [NumberField T] [Algebra K T],
    IsGalois K T → EverywhereUnramified K T →
    ∀ (E : Type) [Field E] [NumberField E] [Algebra T E],
      IsGalois T E → EverywhereUnramified T E →
      ∃ (M : Type) (_ : Field M) (_ : NumberField M) (_ : Algebra K M),
        IsGalois K M ∧ EverywhereUnramified K M ∧ Nonempty (E →+* M)

/-- Uniform local obstruction on fields with no proper unramified Galois extension. -/
def H2 : Prop :=
  ∃ n : ℕ, 2 ≤ n ∧
    ∀ (T : Type) [Field T] [NumberField T],
      (∀ (E : Type) [Field E] [NumberField E] [Algebra T E],
        IsGalois T E → EverywhereUnramified T E → Module.finrank T E = 1) →
      ∀ ρ : Equiv.Perm (Fin n) →* (T ≃ₐ[ℚ] T), Function.Injective ρ →
        ∃ g, g ≠ 1 ∧
          ((∃ P : Ideal (𝓞 T), P.IsPrime ∧ P ≠ ⊥ ∧ ρ g ∈ Ideal.inertia (T ≃ₐ[ℚ] T) P) ∨
           (∃ w : NumberField.InfinitePlace T, ρ g ∈ MulAction.stabilizer (T ≃ₐ[ℚ] T) w))

theorem main : H1 → H2 → OMA.R_mo_450397_R1.H2 := by
  rintro cover ⟨n, _, bound⟩
  let S := Equiv.Perm (Fin n)
  refine ⟨Fintype.card S, S, inferInstance, Fintype.card_pos, ⟨Fintype.equivFin S⟩, ?_⟩
  rintro ⟨K, T, _, _, _, _, _, hgal, hu, ⟨e⟩, hmax⟩
  let ρ : S →* (T ≃ₐ[ℚ] T) :=
    (AlgEquiv.restrictScalarsHom ℚ).comp e.symm.toMonoidHom
  have hi : Function.Injective ρ :=
    (AlgEquiv.restrictScalars_injective ℚ).comp e.symm.injective
  have ht := terminal (cover K T hgal hu) (fun M _ _ _ => hmax M _ _ _)
  obtain ⟨g, hg, hloc⟩ := bound T ht ρ hi
  apply hg
  apply e.symm.injective
  rw [map_one]
  rcases hloc with ⟨P, hp, hn, hm⟩ | ⟨w, hm⟩
  · have hx := transport_finite P (e.symm g) hm
    rwa [finite_free hu P hn, Subgroup.mem_bot] at hx
  · have hx := transport_infinite w (e.symm g) hm
    rwa [infinite_free hu w, Subgroup.mem_bot] at hx

end OMA.R_mo_450397_R1_H2_R1
