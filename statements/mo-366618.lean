import Mathlib

namespace OMA.S_mo_366618

/-- 有限自由覆盖若在泛点处 étale，则其非 étale 纤维恰好位于有限个余维一闭子集的并上。
因此在高度至少为二的点，不能仿照 Parshin 的构造只在该点分支。 -/
theorem main :
    ∀ (R S : Type) [CommRing R] [IsDomain R] [IsNoetherianRing R]
      [CommRing S] [Algebra R S] [Module.Finite R S] [Module.Free R S],
      Algebra.Etale (⊥ : Ideal R).ResidueField ((⊥ : Ideal R).Fiber S) →
      ∃ D : Set (Ideal R), D.Finite ∧
        (∀ q ∈ D, q.IsPrime ∧ q.height = 1) ∧
        ∀ (p : Ideal R) [p.IsPrime],
          ¬ Algebra.Etale p.ResidueField (p.Fiber S) ↔ ∃ q ∈ D, q ≤ p := by sorry

end OMA.S_mo_366618
