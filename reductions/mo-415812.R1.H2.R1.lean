import OMAReductions.R_mo_415812_R1

/-!
Split H2 at u = 0.
-/

namespace OMA.R_mo_415812_R1_H2_R1

def H1 : Prop :=
  ∀ (u w : ℤ), u ≤ 0 → ∀ (v : ℕ), 0 < v → 0 < w →
    IsCoprime u (v:ℤ) → IsCoprime w (v:ℤ) → IsCoprime u w →
    w^3 = u^4 + u*(v:ℤ)^9 + (v:ℤ)^12 → u ≠ 0 → u ≠ -(v:ℤ)^3 →
    ¬ 5 ∣ v ∧ ∀ X Y : ZMod 125, X*(v:ZMod 125)^3 = u → Y*(v:ZMod 125)^4 = w →
      ∃ z : ZMod 25,
        (X = 2+5*(z.val:ZMod 125) ∧ 13+21*z+15*z^2 = 0) ∨
        (Y = 5*(z.val:ZMod 125) ∧ z ≠ 0 ∧ 12*z+16*z^2 = 0) ∨
        (X = 1+5*(z.val:ZMod 125) ∧ 24+4*z+5*z^2 = 0)

def H2 : Prop :=
  ∀ (u w : ℤ), 0 < u → ∀ (v : ℕ), 0 < v → 0 < w →
    IsCoprime u (v:ℤ) → IsCoprime w (v:ℤ) → IsCoprime u w →
    w^3 = u^4 + u*(v:ℤ)^9 + (v:ℤ)^12 → u ≠ 0 → u ≠ -(v:ℤ)^3 →
    ¬ 5 ∣ v ∧ ∀ X Y : ZMod 125, X*(v:ZMod 125)^3 = u → Y*(v:ZMod 125)^4 = w →
      ∃ z : ZMod 25,
        (X = 2+5*(z.val:ZMod 125) ∧ 13+21*z+15*z^2 = 0) ∨
        (Y = 5*(z.val:ZMod 125) ∧ z ≠ 0 ∧ 12*z+16*z^2 = 0) ∨
        (X = 1+5*(z.val:ZMod 125) ∧ 24+4*z+5*z^2 = 0)

theorem main : H1 → H2 → OMA.R_mo_415812_R1.H2 := by
  intro h1 h2 u w
  rcases le_or_gt u 0 with hle | hgt
  · exact h1 u w hle
  · exact h2 u w hgt

end OMA.R_mo_415812_R1_H2_R1
