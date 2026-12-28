import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1
import Mathlib

-- Credit: @drdedge

/-!
# From weak weight-one eigenforms to full eigenforms

Subtract the average over translations by multiples of 1/p. This raises
the level to M p² and removes all coefficients with index divisible by p.
Doing this at each prime dividing the level or the exceptional set gives
a form with zero bad-prime eigenvalues. Its coefficients at large primes
are unchanged.
-/

namespace OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1

open UpperHalfPlane CongruenceSubgroup Matrix.SpecialLinearGroup NumberField
open scoped Classical ModularForm MatrixGroups

def H1 : Prop :=
  ∀ M : ℕ, 0 < M → 3 ∣ M →
    ∀ f : CuspForm ((Gamma1 M).map (mapGL ℝ)) 1,
    (∀ γ ∈ Gamma0 M,
      (f : ℍ → ℂ) ∣[(1 : ℤ)] (mapGL ℝ γ) =
        (if (γ 1 1 : ZMod 3) = 1 then (1 : ℂ) else -1) • (f : ℍ → ℂ)) →
    (qExpansion 1 f).coeff 1 = 1 →
    (∀ p : ℕ, p.Prime → ∀ n : ℕ,
      if p ∣ M then (qExpansion 1 f).coeff (p*n) = 0 else
      (qExpansion 1 f).coeff (p*n) +
        (if p % 3 = 1 then (1 : ℂ) else -1) *
          (if p ∣ n then (qExpansion 1 f).coeff (n / p) else 0) =
        (qExpansion 1 f).coeff p * (qExpansion 1 f).coeff n) →
    ∃ (A : Subring ℂ) (a : ℕ → A) (U : ℕ),
    (∀ p : ℕ, p.Prime → U < p → (a p : ℂ) = (qExpansion 1 f).coeff p) ∧
    ∀ b : A, b ≠ 0 → ∀ X : ℕ,
    ∃ (k : Type) (_ : Field k) (φ : A →+* k), φ b ≠ 0 ∧
    ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : IsGalois ℚ E)
      (V : ℕ) (R : Gal(E/ℚ) →* Matrix (Fin 2) (Fin 2) k),
      ∀ p : ℕ, p.Prime → U < p → p ≤ X ∨ V < p → ∀ Q : Ideal (𝓞 E),
        Q.IsMaximal → Q.LiesOver (Ideal.span {(p : ℤ)}) →
        ∀ σ : Gal(E/ℚ), IsArithFrobAt ℤ σ Q →
          (R σ).trace = φ (a p) ∧
          (R σ).det = if p % 3 = 1 then (1 : k) else -1

def H2 : Prop :=
  ∀ (M p : ℕ) [NeZero p], 0 < M → 3 ∣ M →
    ∀ f : CuspForm ((Gamma1 M).map (mapGL ℝ)) 1,
    (∀ γ ∈ Gamma0 M,
      (f : ℍ → ℂ) ∣[(1 : ℤ)] (mapGL ℝ γ) =
        (if (γ 1 1 : ZMod 3) = 1 then (1 : ℂ) else -1) • (f : ℍ → ℂ)) →
    ∃ F : CuspForm ((Gamma1 (M*p^2)).map (mapGL ℝ)) 1,
      (∀ γ ∈ Gamma0 (M*p^2),
      (F : ℍ → ℂ) ∣[(1 : ℤ)] (mapGL ℝ γ) =
        (if (γ 1 1 : ZMod 3) = 1 then (1 : ℂ) else -1) • (F : ℍ → ℂ)) ∧
      ∀ z : ℍ, F z = f z - (p : ℂ)⁻¹ *
        ∑ j : ZMod p, f (((j.val : ℝ) / (p : ℝ)) +ᵥ z)

def H3 : Prop :=
  ∀ (M p : ℕ) [NeZero p], 0 < M →
    ∀ (f : CuspForm ((Gamma1 M).map (mapGL ℝ)) 1)
      (F : CuspForm ((Gamma1 (M*p^2)).map (mapGL ℝ)) 1),
    (∀ z : ℍ, F z = f z - (p : ℂ)⁻¹ *
        ∑ j : ZMod p, f (((j.val : ℝ) / (p : ℝ)) +ᵥ z)) →
    ∀ n : ℕ, (qExpansion 1 F).coeff n = if p ∣ n then 0 else (qExpansion 1 f).coeff n

def H4 : Prop :=
  ∀ Φ : ℕ → (ℕ → ℂ) → Prop,
    (∀ (M p : ℕ), 0 < M → 3 ∣ M → p.Prime → ∀ a, Φ M a →
      Φ (M*p^2) (fun n => if p ∣ n then 0 else a n)) →
    ∀ M T : ℕ, 0 < M → 3 ∣ M → 0 < T → ∀ a, Φ M a → a 1 = 1 →
    (∀ p : ℕ, p.Prime → ¬ p ∣ T → ∀ n : ℕ,
      a (p*n) + (if p % 3 = 1 then (1 : ℂ) else -1) *
        (if p ∣ n then a (n / p) else 0) = a p * a n) →
    ∃ (N : ℕ) (b : ℕ → ℂ), 0 < N ∧ 3 ∣ N ∧ Φ N b ∧ b 1 = 1 ∧
      (∀ p : ℕ, p.Prime → ∀ n : ℕ, if p ∣ N then b (p*n) = 0 else
        b (p*n) + (if p % 3 = 1 then (1 : ℂ) else -1) *
          (if p ∣ n then b (n / p) else 0) = b p * b n) ∧
      ∀ p : ℕ, p.Prime → M*T < p → b p = a p

theorem main : H1 → H2 → H3 → H4 → OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
  intro attach average project close M T hM h3 hT f hf hnorm hrec
  let Φ := fun (N : ℕ) (a : ℕ → ℂ) =>
    ∃ F : CuspForm ((Gamma1 N).map (mapGL ℝ)) 1,
      (∀ γ ∈ Gamma0 N,
      (F : ℍ → ℂ) ∣[(1 : ℤ)] (mapGL ℝ γ) =
        (if (γ 1 1 : ZMod 3) = 1 then (1 : ℂ) else -1) • (F : ℍ → ℂ)) ∧
      a = fun n => (qExpansion 1 F).coeff n
  have step (N p : ℕ) (hN : 0 < N) (hN3 : 3 ∣ N) (hp : p.Prime)
      (a : ℕ → ℂ) (ha : Φ N a) :
      Φ (N*p^2) (fun n => if p ∣ n then 0 else a n) := by
    letI : NeZero p := ⟨hp.ne_zero⟩
    obtain ⟨g, hg, rfl⟩ := ha
    obtain ⟨F, hF, he⟩ := average N p hN hN3 g hg
    exact ⟨F, hF, funext fun n => (project N p hN g F he n).symm⟩
  obtain ⟨N, b, hN, hN3, hb, hb1, hbrec, hbp⟩ :=
    close Φ step M T hM h3 hT (fun n => (qExpansion 1 f).coeff n)
      ⟨f, hf, rfl⟩ hnorm hrec
  obtain ⟨F, hF, rfl⟩ := hb
  obtain ⟨A,a,U,ha,hr⟩ := attach N hN hN3 F hF hb1 hbrec
  refine ⟨A,a,U+M*T,?_,?_⟩
  · intro p hp hpU
    exact (ha p hp (by omega)).trans (hbp p hp (by omega))
  · intro y hy X
    obtain ⟨k,_,φ,hφ,E,_,_,_,V,R,hR⟩ := hr y hy X
    refine ⟨k,inferInstance,φ,hφ,E,inferInstance,inferInstance,inferInstance,V,R,?_⟩
    intro p hp hpU hi
    exact hR p hp (by omega) hi

end OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1
