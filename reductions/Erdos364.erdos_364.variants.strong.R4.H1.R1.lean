import OMAReductions.R_Erdos364_erdos_364_variants_strong_R4
/-!
Reduction R1 of `Erdos364.erdos_364.variants.strong.R4.H1`: split the uniform effective
Granville radical inequality into the diagonal crossing obstruction (`H1`, pure Mathlib
statement of `OAI.NumberTheory.Transcendence.Tensor.Diagonal.NoCrossing`) and the
implication from `H1` to the Granville inequality (`H2`).

The combined proof exceeds the 4,096 KiB single-file limit once custom tactics (`Scl`,
`diag_bound`) are replaced by elementary tactics; isolating `NoCrossing` keeps both
step proofs cleanly under 4,096 KiB (`~1.05 MiB` and `~3.25 MiB`).

Attribution:
- Adapted from `saasom/effective-granville-ridout-roth` and
  `PalomarArchive/saasom--erdos-364-strong--e734fdb2ded1`, Copyright Sigurd Høystad
  and collaborators, licensed under Apache-2.0.
- Transitively adapts Apache-2.0 modules from `openai/math`
  (`0a7d702ba75db81ba09de7600adeefcd637588c1`).
- Problem definitions and statement adapted from `google-deepmind/formal-conjectures`,
  Copyright 2025 The Formal Conjectures Authors, licensed under Apache-2.0.
- Credit: @wojcik-kacper
-/

namespace OMA.R_Erdos364_erdos_364_variants_strong_R4_H1_R1

/-- Failure of the asymptotic four-terminal modular crossing rule (`¬ CrossingRule`). -/
def H1 : Prop :=
  ¬ ∀ A D : ℕ, 0 < D → ∃ C : ℕ, ∀ᶠ w : ℕ in Filter.atTop,
    ∃ (r : ℕ) (u v : Fin r → ℕ)
      (t₁ t₂ t₃ t₄ : ∀ i : Fin r, Fin (2^w) → Fin (2^(u i)) → Fin (2^(v i)) → ℤ)
      (e : Fin r → ℤ),
      r ≤ 2^(w/D) ∧ (∀ i, u i + v i ≤ w ∧ |e i| ≤ (C*w : ℕ) ∧
        (∀ x j a, |t₁ i x j a| ≤ 2^(C*w)) ∧ (∀ x j a, |t₂ i x j a| ≤ 2^(C*w)) ∧
        (∀ x j a, |t₃ i x j a| ≤ 2^(C*w)) ∧ (∀ x j a, |t₄ i x j a| ≤ 2^(C*w))) ∧
      ∀ x₁ x₂ x₃ x₄ : Fin (2^w), ∃ z : ℤ,
        |(if x₁ = x₃ ∧ x₂ = x₄ then (1:ℝ) else 0)
          - (∑ i, (2:ℝ)^(e i) * ↑(∑ j, ∑ k, ∑ a, ∑ b, t₁ i x₁ j b * t₂ i x₂ j a * t₃ i x₃ k a * t₄ i x₄ k b))
          - 2^(A*w) * z| ≤ (2^(A*w))⁻¹

/-- Effective Granville radical inequality assuming `¬ CrossingRule`. -/
def H2 : Prop :=
  (¬ ∀ A D : ℕ, 0 < D → ∃ C : ℕ, ∀ᶠ w : ℕ in Filter.atTop,
    ∃ (r : ℕ) (u v : Fin r → ℕ)
      (t₁ t₂ t₃ t₄ : ∀ i : Fin r, Fin (2^w) → Fin (2^(u i)) → Fin (2^(v i)) → ℤ)
      (e : Fin r → ℤ),
      r ≤ 2^(w/D) ∧ (∀ i, u i + v i ≤ w ∧ |e i| ≤ (C*w : ℕ) ∧
        (∀ x j a, |t₁ i x j a| ≤ 2^(C*w)) ∧ (∀ x j a, |t₂ i x j a| ≤ 2^(C*w)) ∧
        (∀ x j a, |t₃ i x j a| ≤ 2^(C*w)) ∧ (∀ x j a, |t₄ i x j a| ≤ 2^(C*w))) ∧
      ∀ x₁ x₂ x₃ x₄ : Fin (2^w), ∃ z : ℤ,
        |(if x₁ = x₃ ∧ x₂ = x₄ then (1:ℝ) else 0)
          - (∑ i, (2:ℝ)^(e i) * ↑(∑ j, ∑ k, ∑ a, ∑ b, t₁ i x₁ j b * t₂ i x₂ j a * t₃ i x₃ k a * t₄ i x₄ k b))
          - 2^(A*w) * z| ≤ (2^(A*w))⁻¹) →
  (∃ G : ℕ → ℕ → ℝ, (∀ d m : ℕ, 1 < G d m) ∧
    ∀ (f : Polynomial ℤ) (d : ℕ), f.IsPrimitive → (f.map (Int.castRingHom ℚ)).Separable →
      f.natDegree ≤ d → d ≤ f.natDegree + 1 → 2 ≤ d →
      ∀ (m : ℕ), 1 ≤ m → ∀ (a q : ℤ), IsCoprime a q →
        (∑ i ∈ f.support, f.coeff i * a ^ i * q ^ (d - i)) ≠ 0 →
        (1 + Real.log (∑ i ∈ f.support, |(f.coeff i : ℝ)|)) * G d m <
          Real.log (max |(a : ℝ)| |(q : ℝ)|) →
        (d : ℝ) * Real.log (max |(a : ℝ)| |(q : ℝ)|) -
          Real.log (∏ p ∈ (∑ i ∈ f.support, f.coeff i * a ^ i * q ^ (d - i)).natAbs.primeFactors,
            (p : ℝ)) <
          (2 + 1 / (m : ℝ) / 2) * Real.log (max |(a : ℝ)| |(q : ℝ)|))

theorem main : H1 → H2 → OMA.R_Erdos364_erdos_364_variants_strong_R4.H1 :=
  fun h1 h2 => h2 h1

end OMA.R_Erdos364_erdos_364_variants_strong_R4_H1_R1
