import OMAReductions.R_mo_107817_R1

-- Reduction mo-107817.R1.H2.R1
-- Credit: @qixingyiguan

namespace OMA.R_mo_107817_R1_H2_R1

open OMA.S_mo_107817
open scoped RealInnerProductSpace

/-- Finite-dimensional Hilbert-Schmidt estimate for symmetric maps.
Symmetry against arbitrary test vectors already implies linearity. -/
def H1 : Prop :=
  ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (b : OrthonormalBasis (Fin (Module.finrank ℝ V)) ℝ V) (A : V → V),
    (∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫) →
    ∀ x, ‖A x‖ ^ 2 ≤ (∑ j, ‖A (b j)‖ ^ 2) * ‖x‖ ^ 2

/-- For each representation only one dyadic moment is requested.
The iterate length and the orthonormal basis need not be uniform. -/
def H2 : Prop :=
  ∀ (S : Finset ℕ), (∀ p ∈ S, Nat.Prime p) → ∀ k : ℕ,
    ∃ (d : ℕ) (r : ℝ), 0 ≤ r ∧ r < 2 * (k : ℝ) + 1 ∧
    ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K],
      IsUnramifiedOutside S K → IsTamelyRamifiedAt S K →
      ∀ g : Fin k → Gal(K/ℚ), Subgroup.closure (Set.range g) = ⊤ →
      ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
        [FiniteDimensional ℝ V], d < Module.finrank ℝ V →
        ∀ ρ : Gal(K/ℚ) →* (V ≃ₗᵢ[ℝ] V), Function.Injective ρ →
          (∀ W : Submodule ℝ V, (∀ a, ∀ w ∈ W, ρ a w ∈ W) → W = ⊥ ∨ W = ⊤) →
          let T := fun v : V => v + ∑ i, (ρ (g i) v + ρ (g i)⁻¹ v)
          ∃ (n : ℕ) (b : OrthonormalBasis (Fin (Module.finrank ℝ V)) ℝ V),
            (∑ j, ‖T^[2^n] (b j)‖ ^ 2) ≤ (r ^ (2^n : ℕ)) ^ 2

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

lemma sym_iter (T : V → V) (sym : ∀ x y, ⟪T x,y⟫ = ⟪x,T y⟫) (m : ℕ) :
    ∀ x y, ⟪T^[m] x,y⟫ = ⟪x,T^[m] y⟫ := by
  induction m with
  | zero => exact fun _ _ => rfl
  | succ m ih =>
    intro x y
    rw [Function.iterate_succ_apply, ih, sym, Function.iterate_succ_apply']

lemma amplify (T : V → V) (sym : ∀ x y, ⟪T x,y⟫ = ⟪x,T y⟫)
    (r : ℝ) (hr : 0 ≤ r) (v : V) (h : r * ‖v‖ ^ 2 < ⟪T v,v⟫) (n : ℕ) :
    r ^ (2^n : ℕ) * ‖v‖ < ‖T^[2^n] v‖ := by
  induction n with
  | zero =>
    simp only [pow_zero,pow_one,Function.iterate_one]
    by_contra! le
    have bad := (real_inner_le_norm (T v) v).trans (mul_le_mul_of_nonneg_right le (norm_nonneg v))
    rw [mul_assoc,← sq] at bad
    exact h.not_ge bad
  | succ n ih =>
    let m := 2^n
    have lower := pow_lt_pow_left₀ ih (by positivity) (show (2 : ℕ) ≠ 0 by decide)
    have upper : ‖T^[m] v‖^2 ≤ ‖T^[m+m] v‖ * ‖v‖ := by
      rw [← real_inner_self_eq_norm_sq, Function.iterate_add_apply,
        ← sym_iter T sym m (T^[m] v) v]
      exact real_inner_le_norm _ _
    rw [pow_succ, mul_two]
    change r ^ (m+m) * ‖v‖ < ‖T^[m+m] v‖
    by_contra! le
    have bad := upper.trans (mul_le_mul_of_nonneg_right le (norm_nonneg v))
    rw [pow_add,← sq,mul_assoc,← sq,← mul_pow] at bad
    exact lower.not_ge bad

theorem main : H1 → H2 → OMA.R_mo_107817_R1.H2 := by
  intro hs moments S hS k
  obtain ⟨d,r,hr,strict,hm⟩ := moments S hS k
  refine ⟨d,2 * (k : ℝ) + 1 - r, sub_pos.mpr strict, ?_⟩
  intro K _ _ _ unram tame g gen V _ _ _ dim ρ faith irr v
  let T := fun v : V => v + ∑ i, (ρ (g i) v + ρ (g i)⁻¹ v)
  have adj (a : Gal(K/ℚ)) (x y : V) : ⟪ρ a x,y⟫ = ⟪x,ρ a⁻¹ y⟫ := by
    have e := (ρ a).inner_map_map x (ρ a⁻¹ y)
    rw [← OMA.R_mo_107817_R1.act_mul, mul_inv_cancel, OMA.R_mo_107817_R1.act_one] at e
    exact e
  have sym : ∀ x y, ⟪T x,y⟫ = ⟪x,T y⟫ := by
    intro x y
    unfold T
    rw [inner_add_left,inner_add_right,sum_inner,inner_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [inner_add_left,inner_add_right,adj,adj,inv_inv,add_comm]
  have energy : ⟪T v,v⟫ = (2 * (k : ℝ) + 1) * ‖v‖^2 - ∑ i, ‖ρ (g i) v - v‖^2 := by
    have pair (i : Fin k) :
        ⟪ρ (g i) v + ρ (g i)⁻¹ v,v⟫ = 2 * ‖v‖^2 - ‖ρ (g i) v - v‖^2 := by
      rw [inner_add_left,adj (g i)⁻¹,inv_inv,real_inner_comm (ρ (g i) v) v,
        norm_sub_sq_real,LinearIsometryEquiv.norm_map]
      ring
    unfold T
    rw [inner_add_left,real_inner_self_eq_norm_sq,sum_inner]
    simp_rw [pair]
    rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    ring
  obtain ⟨n,b,bound⟩ := hm K unram tame g gen V dim ρ faith irr
  have upper := (hs V b (T^[2^n]) (sym_iter T sym _) v).trans
    (mul_le_mul_of_nonneg_right bound (sq_nonneg ‖v‖))
  by_contra! small
  have h : r * ‖v‖^2 < ⟪T v,v⟫ := by rw [energy]; linarith
  have lower := amplify T sym r hr v h n
  rw [← mul_pow] at upper
  exact (pow_lt_pow_left₀ lower (by positivity) (show (2 : ℕ) ≠ 0 by decide)).not_ge upper

end OMA.R_mo_107817_R1_H2_R1
