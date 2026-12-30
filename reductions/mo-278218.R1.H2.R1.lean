import OMAReductions.R_mo_278218_R1

/-!
# Semidirect Overgroup Orders and Lagrange Divisibility in mo-278218.R1.H2

For any cross-prime candidate `(L', M')` with `M' ≃* (ℤ/rℤ) ⋊ (ℤ/sℤ)` alongside `Config G p q L M`,
one has `Nat.card M = p * q`, `Nat.card M' = r * s`, `p * q ∣ Nat.card G`, and `r * s ∣ Nat.card G`.
-/

namespace OMA.R_mo_278218_R1_H2_R1

open OMA.S_mo_278218 (Config)

/-- Exact orders `p * q` and `r * s` of `M` and `M'` and divisibility into `Nat.card G`. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (p q r s : ℕ) (L M M' : Subgroup G),
    Config G p q L M →
    (∃ φ : Multiplicative (ZMod s) →* MulAut (Multiplicative (ZMod r)),
      Nonempty (M' ≃* SemidirectProduct (Multiplicative (ZMod r))
        (Multiplicative (ZMod s)) φ)) →
    Nat.card M = p * q ∧ Nat.card M' = r * s ∧
      p * q ∣ Nat.card G ∧ r * s ∣ Nat.card G

/-- Cross-prime additional-overgroup existence equipped with order and Lagrange divisibility data. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Finite G], IsSimpleGroup G →
    ∀ (p q r s : ℕ) (L M L' M' : Subgroup G),
      Config G p q L M → p ≠ r → r.Prime → s.Prime → Nat.card L' = r →
      Nat.card M = p * q → Nat.card M' = r * s →
      p * q ∣ Nat.card G → r * s ∣ Nat.card G →
      IsCoatom M' →
      (∃ φ : Multiplicative (ZMod s) →* MulAut (Multiplicative (ZMod r)),
        Nonempty (M' ≃* SemidirectProduct (Multiplicative (ZMod r))
          (Multiplicative (ZMod s)) φ)) →
      L' < M' → ∃ K : Subgroup G, L' < K ∧ K ≠ ⊤ ∧ K ≠ M'

theorem main : H1 → H2 → OMA.R_mo_278218_R1.H2 := by
  intro h1 h2 G _ _ hSimple p q r s L M L' M' hcfg hne hr hs hL' hcoat hsd hlt
  obtain ⟨hcM, hcM', hdM, hdM'⟩ := h1 G p q r s L M M' hcfg hsd
  exact h2 G hSimple p q r s L M L' M' hcfg hne hr hs hL' hcM hcM' hdM hdM' hcoat hsd hlt

end OMA.R_mo_278218_R1_H2_R1
