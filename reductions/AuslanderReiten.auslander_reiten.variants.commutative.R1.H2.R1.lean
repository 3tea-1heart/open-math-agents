import OMAReductions.R_AuslanderReiten_auslander_reiten_variants_commutative_R1

/-!
Split H2 by Finite A vs ¬ Finite A.
-/

namespace OMA.R_AuslanderReiten_auslander_reiten_variants_commutative_R1_H2_R1

open CategoryTheory Limits TensorProduct IsLocalRing

def H1 : Prop :=
  ∀ (A : Type) [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [Countable A], Finite A → Subsingleton (Abelian.Ext (ModuleCat.of A (ResidueField A)) (ModuleCat.of A A) 0) →
    ¬ Subsingleton (Abelian.Ext (ModuleCat.of A (ResidueField A)) (ModuleCat.of A A) 1) →
    ∀ (N : ModuleCat A) [Module.Finite A N],
      (∀ q : PrimeSpectrum A, q.asIdeal ≠ maximalIdeal A → q ∈ Module.freeLocus A N) →
      (∀ n : ℕ, Subsingleton (Abelian.Ext N (ModuleCat.of A A) (n + 1))) →
      (∀ n : ℕ, Subsingleton (Abelian.Ext N N (n + 1))) → Module.Free A N

def H2 : Prop :=
  ∀ (A : Type) [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [Countable A], ¬ Finite A → Subsingleton (Abelian.Ext (ModuleCat.of A (ResidueField A)) (ModuleCat.of A A) 0) →
    ¬ Subsingleton (Abelian.Ext (ModuleCat.of A (ResidueField A)) (ModuleCat.of A A) 1) →
    ∀ (N : ModuleCat A) [Module.Finite A N],
      (∀ q : PrimeSpectrum A, q.asIdeal ≠ maximalIdeal A → q ∈ Module.freeLocus A N) →
      (∀ n : ℕ, Subsingleton (Abelian.Ext N (ModuleCat.of A A) (n + 1))) →
      (∀ n : ℕ, Subsingleton (Abelian.Ext N N (n + 1))) → Module.Free A N

theorem main : H1 → H2 → OMA.R_AuslanderReiten_auslander_reiten_variants_commutative_R1.H2 := by
  intro h1 h2 A _ _ _ _
  by_cases h : Finite A
  · exact h1 A h
  · exact h2 A (h)

end OMA.R_AuslanderReiten_auslander_reiten_variants_commutative_R1_H2_R1
