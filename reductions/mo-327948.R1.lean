import OMAStatements.S_mo_327948
import Mathlib

-- Reduction mo-327948.R1
-- Credit: @TheBeems
-- Use the Selmer cubic and its Jacobian. See Ciperiani and Stix,
-- arXiv:1106.4255, section 8, equation (8.1) and Remark 25.
-- H3 compares finite etale covers: the torsor and its Jacobian have split
-- arithmetic fundamental group extensions with the same Tate module.
-- For the K(pi,1) bridge see Schmidt and Stix, arXiv:1504.01068, Lemma 2.7(a).
-- The bridge to the particular rigid diagrams here remains part of H2.

namespace OMA.R_mo_327948_R1
open CategoryTheory AlgebraicGeometry OMA.S_mo_327948

def H1 : Prop :=
  let A := MvPolynomial.homogeneousSubmodule (Fin 3) ℚ
  letI : GradedAlgebra A := MvPolynomial.gradedAlgebra
  let model := fun (a b c : ℚ) (T : Over Base) =>
    Smooth T.hom ∧ ∃ i : T ⟶ projectiveSpace 2, IsClosedImmersion i.left ∧
      Set.range (fun t : T.left => (show ProjectiveSpectrum A from i.left t)) =
        ProjectiveSpectrum.zeroLocus A
          {MvPolynomial.C a * MvPolynomial.X (0 : Fin 3) ^ 3 +
           MvPolynomial.C b * MvPolynomial.X (1 : Fin 3) ^ 3 +
           MvPolynomial.C c * MvPolynomial.X (2 : Fin 3) ^ 3}
  ∀ a b c : ℚ, a ≠ 0 → b ≠ 0 → c ≠ 0 →
    ∃ T : Over Base, model a b c T ∧
      (RationalPoint T ↔ ∃ x y z : ℚ, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧
        a * x^3 + b * y^3 + c * z^3 = 0)

def H2 : Prop :=
  let A := MvPolynomial.homogeneousSubmodule (Fin 3) ℚ
  letI : GradedAlgebra A := MvPolynomial.gradedAlgebra
  let model := fun (a b c : ℚ) (T : Over Base) =>
    Smooth T.hom ∧ ∃ i : T ⟶ projectiveSpace 2, IsClosedImmersion i.left ∧
      Set.range (fun t : T.left => (show ProjectiveSpectrum A from i.left t)) =
        ProjectiveSpectrum.zeroLocus A
          {MvPolynomial.C a * MvPolynomial.X (0 : Fin 3) ^ 3 +
           MvPolynomial.C b * MvPolynomial.X (1 : Fin 3) ^ 3 +
           MvPolynomial.C c * MvPolynomial.X (2 : Fin 3) ^ 3}
  let covers := fun (T : Over Base) =>
    ObjectProperty.FullSubcategory
      (fun U : Over T.left => AlgebraicGeometry.IsFinite U.hom ∧ Etale U.hom)
  ∀ a b c d e f : ℚ, a ≠ 0 → b ≠ 0 → c ≠ 0 → d ≠ 0 → e ≠ 0 → f ≠ 0 →
    ∀ X Y : Over Base, model a b c X → model d e f Y →
      Nonempty (covers X ≌ covers Y) →
      Relation.EqvGen weakStep (etaleType X) (etaleType Y)

def H3 : Prop :=
  let A := MvPolynomial.homogeneousSubmodule (Fin 3) ℚ
  letI : GradedAlgebra A := MvPolynomial.gradedAlgebra
  let model := fun (a b c : ℚ) (T : Over Base) =>
    Smooth T.hom ∧ ∃ i : T ⟶ projectiveSpace 2, IsClosedImmersion i.left ∧
      Set.range (fun t : T.left => (show ProjectiveSpectrum A from i.left t)) =
        ProjectiveSpectrum.zeroLocus A
          {MvPolynomial.C a * MvPolynomial.X (0 : Fin 3) ^ 3 +
           MvPolynomial.C b * MvPolynomial.X (1 : Fin 3) ^ 3 +
           MvPolynomial.C c * MvPolynomial.X (2 : Fin 3) ^ 3}
  let covers := fun (T : Over Base) =>
    ObjectProperty.FullSubcategory
      (fun U : Over T.left => AlgebraicGeometry.IsFinite U.hom ∧ Etale U.hom)
  ∀ X Y : Over Base, model 1 1 60 X → model 3 4 5 Y →
    Nonempty (covers X ≌ covers Y)

def H4 : Prop :=
  ∀ x y z : ℚ, 3 * x^3 + 4 * y^3 + 5 * z^3 = 0 → x = 0 ∧ y = 0 ∧ z = 0

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_327948.main := by
  intro build compareTypes compareCovers selmer
  obtain ⟨X, hx, px⟩ := build 1 1 60 (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨Y, hy, py⟩ := build 3 4 5 (by norm_num) (by norm_num) (by norm_num)
  have eqv := compareTypes 1 1 60 3 4 5 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) X Y hx hy (compareCovers X Y hx hy)
  obtain ⟨sx, i, ci, _⟩ := hx
  obtain ⟨sy, j, cj, _⟩ := hy
  refine ⟨X, Y, ⟨sx, 2, i, ci⟩, ⟨sy, 2, j, cj⟩, eqv, ?_, ?_⟩
  · exact px.mpr ⟨1, -1, 0, Or.inl one_ne_zero, by norm_num⟩
  · intro point
    obtain ⟨x, y, z, nz, h⟩ := py.mp point
    obtain ⟨ex, ey, ez⟩ := selmer x y z h
    exact nz.elim (fun n => n ex) (fun h' => h'.elim (fun n => n ey) (fun n => n ez))

end OMA.R_mo_327948_R1
