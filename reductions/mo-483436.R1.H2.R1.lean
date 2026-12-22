import OMAReductions.R_mo_483436_R1

/-!
# Positive Output-Word Length Normalization for mo-483436.R1.H2

Any non-empty ternary output code `∀ y, output y ≠ []` satisfies `∀ y, 1 ≤ (output y).length`,
guaranteeing a well-defined initial symbol `(output y)[0]` in spacetime readout checks.
-/

namespace OMA.R_mo_483436_R1_H2_R1

open OMA.S_mo_483436 Turing Turing.PartrecToTM2 StateTransition

/-- Characterization of non-empty ternary output codes via `1 ≤ (output y).length`. -/
def H1 : Prop :=
  ∀ output : ℕ → List Letter,
    (∀ y, output y ≠ []) ↔ (∀ y, 1 ≤ (output y).length)

/-- Four-stack cellular-automaton simulation equipped with positive output-word lengths `1 ≤ (output y).length`. -/
def H2 : Prop :=
  ∀ c : ToPartrec.Code, ∃ (f : Rule)
    (prepare : ℕ × ℕ → Seed) (output : ℕ → List Letter) (decode : (ℤ → Letter) → Cfg'),
    Computable prepare ∧ Computable output ∧ (∀ y, 1 ≤ (output y).length) ∧
    ∀ e n : ℕ, let q := fun t => decode (cell f (prepare (e, n)) t)
      q 0 = init c [e, n] ∧
      (∀ t, q (t + 1) = q t ∨ q (t + 1) ∈ TM2.step tr (q t)) ∧
      (∀ t b, b ∈ TM2.step tr (q t) → ∃ k > t, q k = b) ∧
      ∀ t y, (∃ i : ℤ, ∀ j : Fin (output y).length,
        cell f (prepare (e, n)) t (i + j.val) = (output y)[j]) ↔ q t = halt [y]

theorem main : H1 → H2 → OMA.R_mo_483436_R1.H2 := by
  intro h1 h2 c
  obtain ⟨f, prep, out, dec, hp, ho, hlen, hsim⟩ := h2 c
  exact ⟨f, prep, out, dec, hp, ho, (h1 out).mpr hlen, hsim⟩

end OMA.R_mo_483436_R1_H2_R1
