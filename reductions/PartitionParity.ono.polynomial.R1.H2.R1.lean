import OMAReductions.R_PartitionParity_ono_polynomial_R1
import Mathlib

/-!
The identity P(q) = T(q) P(q⁴) over the two-element field, with T supported
on triangular numbers, determines each initial segment from finitely many
layers. The remaining question asks for just one nonzero coefficient along
each polynomial with strictly positive integer coefficients. Translating
past an arbitrary bound and dilating the variable recovers infinitely many
indices for the original integer-valued polynomial.
-/

namespace OMA.R_PartitionParity_ono_polynomial_R1_H2_R1

open Filter Polynomial
open scoped PowerSeries Classical

private theorem stable (T : (ZMod 2)⟦X⟧)
    (h : let P : (ZMod 2)⟦X⟧ := PowerSeries.mk fun n => (Nat.partitionNumber n : ZMod 2)
         P = T * PowerSeries.expand 4 (by decide) P)
    (d m : ℕ) (hm : m < 4 ^ d) :
    let L : ℕ → (ZMod 2)⟦X⟧ := Nat.rec 1 fun _ f => T * PowerSeries.expand 4 (by decide) f
    PowerSeries.coeff m (L d) = (Nat.partitionNumber m : ZMod 2) := by
  let L : ℕ → (ZMod 2)⟦X⟧ := Nat.rec 1 fun _ f => T * PowerSeries.expand 4 (by decide) f
  change PowerSeries.coeff m (L d) = _
  let P : (ZMod 2)⟦X⟧ := PowerSeries.mk fun n => (Nat.partitionNumber n : ZMod 2)
  change P = T * PowerSeries.expand 4 (by decide) P at h
  have hp (k : ℕ) : PowerSeries.coeff k P = (Nat.partitionNumber k : ZMod 2) :=
    PowerSeries.coeff_mk _ _
  induction d generalizing m with
  | zero =>
    rw [pow_zero] at hm
    have : m = 0 := by omega
    simp [this, L, Nat.partitionNumber_zero]
  | succ d ih =>
    rw [pow_succ] at hm
    have hL : L (d + 1) = T * PowerSeries.expand 4 (by decide) (L d) := rfl
    rw [← hp m, h, hL, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl ?_
    intro p hmem
    have hsum : p.1 + p.2 = m := by simpa using hmem
    rw [PowerSeries.coeff_expand, PowerSeries.coeff_expand]
    by_cases hd : 4 ∣ p.2
    · rw [if_pos hd, if_pos hd, ih _ (by omega), hp]
    · rw [if_neg hd, if_neg hd]

private theorem shift_pos (g : ℚ[X]) (hg : 0 < g.natDegree)
    (hpos : ∀ᶠ n : ℕ in atTop, 0 < g.eval (n : ℚ)) :
    ∀ᶠ b : ℕ in atTop, ∀ i ∈ Finset.range (g.natDegree + 1),
      0 < (taylor (b : ℚ) g).coeff i := by
  have hl : 0 < g.leadingCoeff := by
    by_contra! hn
    have ht := (g.tendsto_atBot_of_leadingCoeff_nonpos
      (natDegree_pos_iff_degree_pos.mp hg) hn).comp
        (tendsto_natCast_atTop_atTop (R := ℚ))
    obtain ⟨n, h₁, h₂⟩ := (hpos.and (ht.eventually (eventually_le_atBot 0))).exists
    exact (not_lt_of_ge h₂) h₁
  apply (eventually_all_finset _).mpr
  intro i hi
  have hi' : i ≤ g.natDegree := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have hc : 0 < (hasseDeriv i g).leadingCoeff := by
    rw [← coeff_natDegree, natDegree_hasseDeriv, hasseDeriv_coeff, Nat.sub_add_cancel hi',
      coeff_natDegree]
    exact mul_pos (by exact_mod_cast Nat.choose_pos hi') hl
  simp only [taylor_coeff]
  by_cases hz : (hasseDeriv i g).natDegree = 0
  · obtain ⟨x, hx⟩ := natDegree_eq_zero.mp hz
    rw [← hx, leadingCoeff_C] at hc
    simp [← hx, hc]
  · have ht := ((hasseDeriv i g).tendsto_atTop_of_leadingCoeff_nonneg
      (natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero hz)) hc.le).comp
        (tendsto_natCast_atTop_atTop (R := ℚ))
    exact ht.eventually (eventually_gt_atTop 0)

private theorem normalize (g : ℚ[X]) (hg : 0 < g.natDegree)
    (hint : ∀ n : ℕ, ∃ k : ℤ, g.eval (n : ℚ) = k)
    (hpos : ∀ᶠ n : ℕ in atTop, 0 < g.eval (n : ℚ)) (B : ℕ) :
    ∃ b D : ℕ, B < b ∧ 0 < D ∧ ∃ a : ℕ → ℕ, (∀ i ≤ g.natDegree, 0 < a i) ∧
      ∀ n : ℕ, g.eval ((↑(b + D * n)) : ℚ) =
        ((∑ i ∈ Finset.range (g.natDegree + 1), a i * n ^ i : ℕ) : ℚ) := by
  obtain ⟨b, hb, hc⟩ := ((eventually_gt_atTop B).and (shift_pos g hg hpos)).exists
  let f := taylor (b : ℚ) g
  let s := Finset.range (g.natDegree + 1)
  let D := ∏ i ∈ s, (f.coeff i).den
  have hD : 0 < D := Finset.prod_pos fun _ _ => Rat.den_pos _
  have integral (i : ℕ) (hi : i ∈ s) : ∃ z : ℤ, f.coeff i * (D : ℚ) ^ i = z := by
    by_cases h : i = 0
    · simpa only [h, f, taylor_coeff_zero, pow_zero, mul_one] using hint b
    have hd : (f.coeff i).den ∣ D :=
      Finset.dvd_prod_of_mem (fun j => (f.coeff j).den) hi
    obtain ⟨u, hu⟩ := hd.trans (dvd_pow_self D h)
    refine ⟨(f.coeff i).num * u, ?_⟩
    rw [← Nat.cast_pow, hu, Nat.cast_mul, ← mul_assoc, mul_comm (f.coeff i),
      Rat.den_mul_eq_num, Int.cast_mul, Int.cast_natCast]
  have coeffs (i : ℕ) (hi : i ∈ s) : ∃ a : ℕ,
      0 < a ∧ f.coeff i * (D : ℚ) ^ i = a := by
    obtain ⟨z, hz⟩ := integral i hi
    have hq : (0 : ℚ) < z := hz ▸ mul_pos (hc i hi) (pow_pos (Nat.cast_pos.mpr hD) i)
    have hz' : 0 < z := by exact_mod_cast hq
    refine ⟨z.toNat, by omega, ?_⟩
    rw [hz, ← Int.cast_natCast, Int.toNat_of_nonneg hz'.le]
  choose! a ha using coeffs
  refine ⟨b, D, hb, hD, a, fun i hi => (ha i (Finset.mem_range.mpr (by omega))).1, ?_⟩
  intro n
  have he : g.eval ((↑(b + D * n)) : ℚ) = f.eval ((D : ℚ) * n) := by
    simp [f, taylor_apply, eval_comp, add_comm]
  rw [he, eval_eq_sum_range, show f.natDegree = g.natDegree from natDegree_taylor _ _,
    Nat.cast_sum]
  refine Finset.sum_congr rfl ?_
  intro i hi
  rw [mul_pow, ← mul_assoc, (ha i hi).2, Nat.cast_mul, Nat.cast_pow]

/-- The mod-two triangular series identity for partitions. -/
def H1 : Prop :=
  let T : (ZMod 2)⟦X⟧ := PowerSeries.mk fun m =>
    if ∃ j : ℕ, j * (j + 1) = 2 * m then 1 else 0
  let P : (ZMod 2)⟦X⟧ := PowerSeries.mk fun n => (Nat.partitionNumber n : ZMod 2)
  P = T * PowerSeries.expand 4 (by decide) P

/-- A finite product test for polynomials with positive coefficients. -/
def H2 : Prop :=
  let T : (ZMod 2)⟦X⟧ := PowerSeries.mk fun m =>
    if ∃ j : ℕ, j * (j + 1) = 2 * m then 1 else 0
  let L : ℕ → (ZMod 2)⟦X⟧ := Nat.rec 1 fun _ f => T * PowerSeries.expand 4 (by decide) f
  ∀ r : ℕ, 0 < r → ∀ a : ℕ → ℕ, (∀ i ≤ r, 0 < a i) →
    ∃ n d : ℕ, let m := ∑ i ∈ Finset.range (r + 1), a i * n ^ i
               m < 4 ^ d ∧ PowerSeries.coeff m (L d) ≠ 0

theorem main : H1 → H2 → OMA.R_PartitionParity_ono_polynomial_R1.H2 := by
  intro h₁ h₂ g hg hint hpos
  let T : (ZMod 2)⟦X⟧ := PowerSeries.mk fun m =>
    if ∃ j : ℕ, j * (j + 1) = 2 * m then 1 else 0
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨b, D, hb, _, a, ha, he⟩ := normalize g hg hint hpos B
  obtain ⟨n, d, hm, hz⟩ := h₂ _ hg a ha
  refine ⟨b + D * n, ?_, by omega⟩
  change Odd (Nat.partitionNumber ⌊g.eval ((↑(b + D * n)) : ℚ)⌋₊)
  rw [he n, Nat.floor_natCast, ← Nat.not_even_iff_odd, even_iff_two_dvd, ← ZMod.natCast_eq_zero_iff,
    ← stable T h₁ d _ hm]
  exact hz

end OMA.R_PartitionParity_ono_polynomial_R1_H2_R1
