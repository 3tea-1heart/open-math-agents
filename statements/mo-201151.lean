import Mathlib

/-!
# Non-embeddable varieties

Source: https://mathoverflow.net/questions/201151
Credit: @SirMacke

`V` is a complete discrete valuation ring of characteristic `0` whose residue field `k` is perfect of characteristic
`p > 0`. The question asks for a `k`-variety that is not embeddable, in the weak or in the strong sense.
`main` says that for every such `V` there is a `k`-variety embeddable in neither sense.

Conventions, as in the asker's papers (Lazda and Pal, arXiv:1411.7000, notation section): a variety is a separated
scheme of finite type, and formal schemes over `V` are separated, adic and topologically of finite type.

* A smooth separated formal `V`-scheme topologically of finite type is the same as a system of smooth, separated,
  quasi-compact schemes `Y n` over `V / 𝔪 ^ (n + 1)` whose transition maps are base changes (EGA I, 10.12).
* A `k`-scheme immersed in the formal scheme over `V` is one immersed in its special fibre `Y 0`.
* The closure of `X` is the scheme-theoretic image of the immersion.

The further question of the source (what is known over isometric extensions of the fraction field) asks for a survey,
not for the truth of a statement, and is not part of `main`.
-/

namespace OMA.S_mo_201151

open AlgebraicGeometry CategoryTheory IsLocalRing

/-- `Spec` of the truncation `V / 𝔪 ^ (n + 1)`. -/
noncomputable abbrev specTrunc (V : Type) [CommRing V] [IsLocalRing V] (n : ℕ) : Scheme.{0} :=
  Spec (.of (V ⧸ maximalIdeal V ^ (n + 1)))

/-- The closed immersion `Spec (V / 𝔪 ^ (n + 1)) ⟶ Spec (V / 𝔪 ^ (n + 2))`. -/
noncomputable abbrev specTruncSucc (V : Type) [CommRing V] [IsLocalRing V] (n : ℕ) :
    specTrunc V n ⟶ specTrunc V (n + 1) :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_succ (n + 1)))))

/-- The closed immersion `Spec (V / 𝔪 ^ (n + 1)) ⟶ Spec V`. -/
noncomputable abbrev specTruncι (V : Type) [CommRing V] [IsLocalRing V] (n : ℕ) :
    specTrunc V n ⟶ Spec (.of V) :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (maximalIdeal V ^ (n + 1))))

/-- The closed point `Spec k ⟶ Spec V`, where `k` is the residue field of `V`. -/
noncomputable abbrev specResidue (V : Type) [CommRing V] [IsLocalRing V] :
    Spec (.of (ResidueField V)) ⟶ Spec (.of V) :=
  Spec.map (CommRingCat.ofHom (residue V))

/-- Weak sense: `X` has a locally closed immersion into a smooth formal `V`-scheme, with closure proper over `k`. -/
def WeaklyEmbeddable (V : Type) [CommRing V] [IsLocalRing V]
    (X : Scheme.{0}) (x : X ⟶ Spec (.of (ResidueField V))) : Prop :=
  ∃ (Y : ℕ → Scheme.{0}) (y : ∀ n, Y n ⟶ specTrunc V n) (t : ∀ n, Y n ⟶ Y (n + 1)),
    (∀ n, Smooth (y n) ∧ QuasiCompact (y n) ∧ IsSeparated (y n)) ∧
    (∀ n, IsPullback (t n) (y n) (y (n + 1)) (specTruncSucc V n)) ∧
    ∃ i : X ⟶ Y 0, IsImmersion i ∧ i ≫ y 0 ≫ specTruncι V 0 = x ≫ specResidue V ∧
      IsProper (i.imageι ≫ y 0)

/-- Strong sense: `X` has a locally closed immersion into a smooth and proper `V`-scheme. -/
def StronglyEmbeddable (V : Type) [CommRing V] [IsLocalRing V]
    (X : Scheme.{0}) (x : X ⟶ Spec (.of (ResidueField V))) : Prop :=
  ∃ (Y : Scheme.{0}) (y : Y ⟶ Spec (.of V)), Smooth y ∧ IsProper y ∧
    ∃ i : X ⟶ Y, IsImmersion i ∧ i ≫ y = x ≫ specResidue V

theorem main :
    ∀ (p : ℕ) [Fact p.Prime] (V : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
      [IsAdicComplete (maximalIdeal V) V] [CharZero V]
      [CharP (ResidueField V) p] [PerfectField (ResidueField V)],
      ∃ (X : Scheme.{0}) (x : X ⟶ Spec (.of (ResidueField V))),
        IsSeparated x ∧ LocallyOfFiniteType x ∧ QuasiCompact x ∧
          ¬ WeaklyEmbeddable V X x ∧ ¬ StronglyEmbeddable V X x := by
  sorry

end OMA.S_mo_201151
