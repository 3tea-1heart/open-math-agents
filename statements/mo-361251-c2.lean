-- corrects: mo-361251
import Mathlib

/-!
# Discriminants modulo 8 of monic integer polynomials congruent modulo 2

Source: https://mathoverflow.net/questions/361251
Credit: @yhay81

The source takes monic `f, g ∈ ℤ[X]` of the same degree `n` with `f = g` in `𝔽₂[X]` and `Δ_f` odd,
and asks for an elementary way to see that `Δ_f ≡ Δ_g` mod 8. The statement below is this congruence
for every degree `n`. The former edition treated only `n = 2`.

The word `elementary` concerns the proof and is not part of the formal statement. The source derives
the congruence from a theorem of Stickelberger; that theorem is not stated here.

Conventions: the discriminant is Mathlib's `Polynomial.discr`; equality in `𝔽₂[X]` is equality of the
images under the coefficient map `ℤ → ZMod 2`.
-/

namespace OMA.S_mo_361251_c2

open Polynomial

theorem main : ∀ (n : ℕ) (f g : ℤ[X]), f.Monic → g.Monic → f.natDegree = n → g.natDegree = n →
    f.map (Int.castRingHom (ZMod 2)) = g.map (Int.castRingHom (ZMod 2)) →
    Odd f.discr → f.discr ≡ g.discr [ZMOD 8] := by
  sorry

end OMA.S_mo_361251_c2
