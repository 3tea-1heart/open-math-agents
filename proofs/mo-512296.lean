import OMAStatements.S_mo_512296

open CategoryTheory CategoryTheory.Limits

namespace OMA.S_mo_512296

variable {R A : Type} [CommRing R] [Ring A] [Algebra R A]

-- 全性迫使每个底环线性泛函与单位映射的复合都是左 A-线性的。
private theorem scalar_linear (h : (ModuleCat.restrictScalars.{0} (algebraMap R A)).Full)
    (φ : A →ₗ[R] R) (a x : A) :
    algebraMap R A (φ (a * x)) = a * algebraMap R A (φ x) := by
  let U := ModuleCat.restrictScalars.{0} (algebraMap R A)
  let B := ModuleCat.of A A
  let f : U.obj B →ₗ[R] U.obj B :=
    { toFun := fun y => algebraMap R A (φ y)
      map_add' := fun y z =>
        (congrArg (algebraMap R A) (φ.map_add y z)).trans (map_add _ _ _)
      map_smul' := fun r y => by
        let v : A := y
        change algebraMap R A (φ (algebraMap R A r * v)) =
          algebraMap R A r * algebraMap R A (φ v)
        rw [← Algebra.smul_def, map_smul, smul_eq_mul, map_mul] }
  obtain ⟨g, hg⟩ := U.map_surjective (X := B) (Y := B)
    (ModuleCat.ofHom (X := U.obj B) (Y := U.obj B) f)
  have hg' (y : A) : g.hom y = algebraMap R A (φ y) :=
    DFunLike.congr_fun (congrArg ModuleCat.Hom.hom hg) y
  rw [← hg', ← hg']
  exact g.hom.map_smul a x

-- 取自由模满射的截面，把每个 x 展成有限和。每个坐标项都落在单位映射的像中。
private theorem unit_surjective [proj : Module.Projective R A]
    (h : (ModuleCat.restrictScalars.{0} (algebraMap R A)).Full) :
    Function.Surjective (algebraMap R A) := by
  obtain ⟨s, hs⟩ := proj.out
  intro x
  refine ⟨∑ a ∈ (s x).support, s (a * x) a, ?_⟩
  rw [map_sum]
  calc
    _ = ∑ a ∈ (s x).support, (s x a) • a := by
      refine Finset.sum_congr rfl fun a _ => ?_
      have ha := scalar_linear h ((Finsupp.lapply a).comp s) a x
      change algebraMap R A (s (a * x) a) = a * algebraMap R A (s x a) at ha
      rw [ha, Algebra.smul_def, Algebra.commutes]
    _ = x := hs x

-- 线性截面将 1 提到幂等元。它保乘，但在底环上未必保单位。
private theorem section_mul (s : A →ₗ[R] R)
    (hs : ∀ a, algebraMap R A (s a) = a) (a b : A) :
    s (a * b) = s a * s b := by
  have h := s.map_smul (s a) b
  rwa [Algebra.smul_def, hs, smul_eq_mul] at h

private theorem image_iff (s : A →ₗ[R] R) (hs : ∀ a, algebraMap R A (s a) = a)
    (M : ModuleCat.{0} R) :
    (ModuleCat.restrictScalars.{0} (algebraMap R A)).essImage M ↔
      ∀ m : M, s 1 • m = m := by
  let U := ModuleCat.restrictScalars.{0} (algebraMap R A)
  constructor
  · rintro ⟨N, ⟨i⟩⟩ m
    obtain ⟨x, rfl⟩ := i.toLinearEquiv.surjective m
    rw [← i.toLinearEquiv.map_smul]
    have hx : s 1 • x = x := by
      change algebraMap R A (s 1) • (x : N) = (x : N)
      rw [hs, one_smul]
    rw [hx]
  · intro hm
    let : Module A M :=
      { smul := fun a m => s a • m
        one_smul := hm
        mul_smul := fun a b m => by
          change s (a * b) • m = s a • s b • m
          rw [section_mul s hs, mul_smul]
        smul_zero := fun a => smul_zero (s a)
        smul_add := fun a => smul_add (s a)
        add_smul := fun a b m => by
          change s (a + b) • m = s a • m + s b • m
          rw [map_add, add_smul]
        zero_smul := fun m => by
          change s 0 • m = 0
          rw [map_zero, zero_smul] }
    let N := ModuleCat.of A M
    let i : U.obj N ≃ₗ[R] M :=
      { toFun := fun m => m
        invFun := fun m => m
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun r m => by
          let x : M := m
          change s (algebraMap R A r) • x = r • x
          rw [Algebra.algebraMap_eq_smul_one, map_smul, smul_eq_mul, mul_smul, hm] }
    exact ⟨N, ⟨i.toModuleIso⟩⟩

-- 在素理想的商整环中，幂等元只能取 0 或 1。
private theorem quotient_test (e : R) (he : IsIdempotentElem e) (p : PrimeSpectrum R) :
    (∀ m : R ⧸ p.asIdeal, e • m = m) ↔ p ∈ PrimeSpectrum.basicOpen e := by
  let q := Ideal.Quotient.mk p.asIdeal
  have hq : IsIdempotentElem (q e) := by
    change q e * q e = q e
    rw [← map_mul, he.eq]
  rw [PrimeSpectrum.mem_basicOpen, ← Ideal.Quotient.eq_zero_iff_mem]
  change _ ↔ q e ≠ 0
  constructor
  · intro h
    have h1 := h 1
    rw [← Algebra.algebraMap_eq_smul_one] at h1
    change q e = 1 at h1
    exact h1 ▸ one_ne_zero
  · intro hn m
    have h1 := (IsIdempotentElem.iff_eq_zero_or_one.mp hq).resolve_left hn
    rw [Algebra.smul_def]
    change q e * m = m
    rw [h1, one_mul]

private theorem connected_dichotomy [PreconnectedSpace (PrimeSpectrum R)]
    (s : A →ₗ[R] R) (hs : ∀ a, algebraMap R A (s a) = a)
    (he : IsIdempotentElem (s 1))
    (hc : IsClopen (PrimeSpectrum.basicOpen (s 1) : Set (PrimeSpectrum R))) :
    (Subsingleton A ∧ ∀ N : ModuleCat.{0} A, IsZero N) ∨
    (Function.Bijective (algebraMap R A) ∧
      (ModuleCat.restrictScalars.{0} (algebraMap R A)).IsEquivalence) := by
  rcases isClopen_iff.mp hc with h0 | h1
  · have hz : s 1 = 0 := by
      apply PrimeSpectrum.basicOpen_injOn_isIdempotentElem he IsIdempotentElem.zero
      rw [PrimeSpectrum.basicOpen_zero]
      exact SetLike.ext' h0
    have h := hs 1
    rw [hz, map_zero] at h
    have : Subsingleton A := subsingleton_of_zero_eq_one h
    exact Or.inl ⟨inferInstance, fun N =>
      ModuleCat.isZero_iff_subsingleton.mpr (Module.subsingleton A N)⟩
  · have hu : s 1 = 1 := by
      apply PrimeSpectrum.basicOpen_injOn_isIdempotentElem he IsIdempotentElem.one
      rw [PrimeSpectrum.basicOpen_one]
      exact SetLike.ext' h1
    have hi : Function.LeftInverse s (algebraMap R A) := by
      intro r
      rw [Algebra.algebraMap_eq_smul_one, map_smul, hu, smul_eq_mul, mul_one]
    have hb : Function.Bijective (algebraMap R A) :=
      ⟨hi.injective, fun a => ⟨s a, hs a⟩⟩
    exact Or.inr ⟨hb, ModuleCat.restrictScalars_isEquivalence_of_ringEquiv
      (RingEquiv.ofBijective (algebraMap R A) hb)⟩

end OMA.S_mo_512296

open OMA.S_mo_512296

theorem OMA.solution : type_of% @OMA.S_mo_512296.main := by
  intro R A _ _ _ _ U h
  have hsurj : Function.Surjective (Algebra.linearMap R A) := unit_surjective h
  obtain ⟨s, hsec⟩ := (Algebra.linearMap R A).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr hsurj)
  have hs (a : A) : algebraMap R A (s a) = a := DFunLike.congr_fun hsec a
  have he : IsIdempotentElem (s 1) := by
    change s 1 * s 1 = s 1
    rw [← section_mul s hs, one_mul]
  have hc : IsClopen (PrimeSpectrum.basicOpen (s 1) : Set (PrimeSpectrum R)) :=
    PrimeSpectrum.isClopen_iff.mpr ⟨s 1, he, rfl⟩
  refine ⟨⟨s 1, he, hc, image_iff s hs, fun p => ?_⟩, fun _ =>
    connected_dichotomy s hs he hc⟩
  exact (image_iff s hs _).trans (quotient_test (s 1) he p)
