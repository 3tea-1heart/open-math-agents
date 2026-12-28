import OMAReductions.R_Exponentials_two_pow_three_pow_transcendental_R1

/-!
# Gauge Normalization (`x 0 = 1`) and Algebraic vs. Transcendental Ratio Split for the Four Exponentials Conjecture (`R1.H1`)

Unconditionally proves that for any `ℚ`-linearly independent pairs `x, y : Fin 2 → ℂ`:
1. `x 0 ≠ 0` (since a `ℚ`-linearly independent family has no zero entries).
2. Rescaling `x' i = (x 0)⁻¹ * x i` and `y' j = x 0 * y j` preserves both `ℚ`-linear independence
   of each pair and every product `x' i * y' j = x i * y j`, normalizing `x' = ![1, α]` with
   `α = (x 0)⁻¹ * x 1`.

Splits the Four Exponentials Conjecture (`Exponentials.two_pow_three_pow_transcendental.R1.H1`)
cleanly into:
- `H1`: algebraic ratio `IsAlgebraic ℚ α` (`x' = ![1, α]` with `α` algebraic irrational);
- `H2`: transcendental ratio `Transcendental ℚ α` (`x' = ![1, α]` with `α` transcendental).
-/

namespace OMA.R_Exponentials_two_pow_three_pow_transcendental_R1_H1_R1

private lemma linearIndependent_mul_left {ι : Type*} (v : ι → ℂ) {c : ℂ} (hc : c ≠ 0)
    (hv : LinearIndependent ℚ v) : LinearIndependent ℚ (fun i => c * v i) := by
  let f : ℂ →ₗ[ℚ] ℂ :=
    { toFun := fun z => c * z
      map_add' := fun a b => mul_add c a b
      map_smul' := fun q z => by
        simp only [Rat.smul_def, RingHom.id_apply]
        ring }
  have hker : LinearMap.ker f = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro z hz
    have hcz : c * z = 0 := hz
    exact (mul_eq_zero.mp hcz).resolve_left hc
  exact hv.map' f hker

/-- Four Exponentials Conjecture with normalized `x = ![1, α]` and algebraic irrational `α`. -/
def H1 : Prop :=
  ∀ (α : ℂ) (y : Fin 2 → ℂ),
    LinearIndependent ℚ ![1, α] → LinearIndependent ℚ y →
    IsAlgebraic ℚ α →
    ∃ i j : Fin 2, Transcendental ℚ (Complex.exp ((![1, α] i) * y j))

/-- Four Exponentials Conjecture with normalized `x = ![1, α]` and transcendental `α`. -/
def H2 : Prop :=
  ∀ (α : ℂ) (y : Fin 2 → ℂ),
    LinearIndependent ℚ ![1, α] → LinearIndependent ℚ y →
    Transcendental ℚ α →
    ∃ i j : Fin 2, Transcendental ℚ (Complex.exp ((![1, α] i) * y j))

theorem main : H1 → H2 → OMA.R_Exponentials_two_pow_three_pow_transcendental_R1.H1 := by
  intro halg htr x y hx hy
  have hx0 : x 0 ≠ 0 := hx.ne_zero 0
  let α : ℂ := (x 0)⁻¹ * x 1
  let y' : Fin 2 → ℂ := fun j => x 0 * y j
  have hx'_eq : (fun i : Fin 2 => (x 0)⁻¹ * x i) = ![1, α] := by
    funext i
    fin_cases i
    · simp [inv_mul_cancel₀ hx0]
    · rfl
  have hx' : LinearIndependent ℚ ![1, α] := by
    rw [← hx'_eq]
    exact linearIndependent_mul_left x (inv_ne_zero hx0) hx
  have hy' : LinearIndependent ℚ y' := linearIndependent_mul_left y hx0 hy
  have hprod : ∀ i j : Fin 2, (![1, α] i) * y' j = x i * y j := by
    intro i j
    have hxi : (![1, α] i) = (x 0)⁻¹ * x i := (congrFun hx'_eq i).symm
    rw [hxi]
    dsimp only [y']
    calc (x 0)⁻¹ * x i * (x 0 * y j) = ((x 0)⁻¹ * x 0) * (x i * y j) := by ring
      _ = 1 * (x i * y j) := by rw [inv_mul_cancel₀ hx0]
      _ = x i * y j := one_mul _
  have hres : ∃ i j : Fin 2, Transcendental ℚ (Complex.exp ((![1, α] i) * y' j)) := by
    by_cases hA : IsAlgebraic ℚ α
    · exact halg α y' hx' hy' hA
    · exact htr α y' hx' hy' hA
  obtain ⟨i, j, hij⟩ := hres
  exact ⟨i, j, by rwa [← hprod i j]⟩

end OMA.R_Exponentials_two_pow_three_pow_transcendental_R1_H1_R1
