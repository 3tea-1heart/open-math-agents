import OMAReductions.R_mo_338748_R1
import Mathlib

-- Credit: @ordinarybob

-- Credit: @bigdegenenergy

namespace OMA.P_mo_338748_R1_H2

open Finset OMA.S_mo_338748

def V (p : ℕ) (z : ZMod p) : ℤ := (z.val : ℤ)

def DZ (p : ℕ) [NeZero p] (c : ZMod p) : ℤ :=
  ∑ z : ZMod p, V p z * V p (c * z⁻¹)

lemma V_zero (p : ℕ) [NeZero p] : V p 0 = 0 := by
  simp [V]

lemma DZ_eq_sum_erase (p : ℕ) [NeZero p] (c : ZMod p) :
    DZ p c = ∑ z ∈ Finset.univ.erase (0 : ZMod p), V p z * V p (c * z⁻¹) := by
  unfold DZ
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod p))]
  simp [V_zero]

lemma sum_range_eq_sum_zmod (p : ℕ) [NeZero p] (f : ℕ → ℤ) :
    (∑ i ∈ Finset.range p, f i) = ∑ z : ZMod p, f z.val := by
  refine Finset.sum_bij' (fun (i : ℕ) _ => (i : ZMod p)) (fun (z : ZMod p) _ => z.val) ?_ ?_ ?_ ?_ ?_
  · intro i _; exact Finset.mem_univ _
  · intro z _; exact Finset.mem_range.mpr (ZMod.val_lt z)
  · intro i hi; exact ZMod.val_natCast_of_lt (Finset.mem_range.mp hi)
  · intro z _; exact ZMod.natCast_zmod_val z
  · intro i hi; rw [ZMod.val_natCast_of_lt (Finset.mem_range.mp hi)]

lemma sum_Ico_eq_sum_erase (p : ℕ) [NeZero p] (f : ℕ → ℤ) :
    (∑ t ∈ Finset.Ico 1 p, f t) = ∑ z ∈ Finset.univ.erase (0 : ZMod p), f z.val := by
  refine Finset.sum_bij' (fun (t : ℕ) _ => (t : ZMod p)) (fun (z : ZMod p) _ => z.val) ?_ ?_ ?_ ?_ ?_
  · intro t ht
    rw [Finset.mem_Ico] at ht
    rw [Finset.mem_erase]
    refine ⟨?_, Finset.mem_univ _⟩
    intro h0
    have hval : ((t : ZMod p)).val = 0 := by simp [h0]
    rw [ZMod.val_natCast_of_lt ht.2] at hval
    omega
  · intro z hz
    rw [Finset.mem_erase] at hz
    rw [Finset.mem_Ico]
    have hne : z.val ≠ 0 := by simpa [ZMod.val_eq_zero] using hz.1
    exact ⟨Nat.pos_of_ne_zero hne, ZMod.val_lt z⟩
  · intro t ht
    rw [Finset.mem_Ico] at ht
    exact ZMod.val_natCast_of_lt ht.2
  · intro z _; exact ZMod.natCast_zmod_val z
  · intro t ht
    rw [Finset.mem_Ico] at ht
    rw [ZMod.val_natCast_of_lt ht.2]

lemma inv_val (p : ℕ) [NeZero p] (z : ZMod p) : inv p z.val = (z⁻¹).val := by
  unfold inv
  rw [ZMod.natCast_zmod_val]

lemma d_val (p : ℕ) [NeZero p] (x y : ZMod p) :
    (x.val : ℤ) - y.val + (if x.val < y.val then (p : ℤ) else 0) = V p (x - y) := by
  have hx : x.val < p := ZMod.val_lt x
  have hy : y.val < p := ZMod.val_lt y
  let r : ℕ := if x.val < y.val then x.val + p - y.val else x.val - y.val
  have hr_lt : r < p := by dsimp only [r]; split_ifs <;> omega
  have hr_int : (r : ℤ) = (x.val : ℤ) - y.val + (if x.val < y.val then (p : ℤ) else 0) := by
    dsimp only [r]; split_ifs <;> omega
  have hr_zmod : (r : ZMod p) = x - y := by
    apply eq_sub_of_add_eq
    dsimp only [r]
    split_ifs
    · have hnat : x.val + p - y.val + y.val = x.val + p := by omega
      calc
        ((x.val + p - y.val : ℕ) : ZMod p) + y
            = ((x.val + p - y.val : ℕ) : ZMod p) + (y.val : ZMod p) := by
                rw [ZMod.natCast_zmod_val]
        _ = ((x.val + p - y.val + y.val : ℕ) : ZMod p) := by rw [← Nat.cast_add]
        _ = ((x.val + p : ℕ) : ZMod p) := by rw [hnat]
        _ = (x.val : ZMod p) + (p : ZMod p) := by rw [Nat.cast_add]
        _ = x := by rw [ZMod.natCast_zmod_val, ZMod.natCast_self, add_zero]
    · have hnat : x.val - y.val + y.val = x.val := by omega
      calc
        ((x.val - y.val : ℕ) : ZMod p) + y
            = ((x.val - y.val : ℕ) : ZMod p) + (y.val : ZMod p) := by
                rw [ZMod.natCast_zmod_val]
        _ = ((x.val - y.val + y.val : ℕ) : ZMod p) := by rw [← Nat.cast_add]
        _ = (x.val : ZMod p) := by rw [hnat]
        _ = x := by rw [ZMod.natCast_zmod_val]
  unfold V
  rw [← hr_zmod, ZMod.val_natCast_of_lt hr_lt]
  exact hr_int.symm

lemma D_eq_DZ (p : ℕ) [NeZero p] (a : ℤ) :
    (∑ x ∈ Finset.range p, (x : ℤ) * ((a * (inv p x : ℤ)) % (p : ℤ))) =
      DZ p (a : ZMod p) := by
  rw [sum_range_eq_sum_zmod]
  unfold DZ V
  apply Finset.sum_congr rfl
  intro z _
  congr 1
  rw [inv_val, ← ZMod.val_intCast]
  congr 2
  push_cast
  rw [ZMod.natCast_zmod_val]

lemma zmod_identity (p : ℕ) [Fact p.Prime] :
    (∑ x : ZMod p, ∑ y : ZMod p, V p (x - y) * V p (y⁻¹ - x⁻¹)) =
      2 * DZ p (-1) + ∑ τ ∈ Finset.univ.erase (0 : ZMod p), DZ p (τ + τ⁻¹ - 2) := by
  let U : Finset (ZMod p) := Finset.univ.erase 0
  have h_outer :
      (∑ x : ZMod p, ∑ y : ZMod p, V p (x - y) * V p (y⁻¹ - x⁻¹)) =
        (∑ y : ZMod p, V p (0 - y) * V p (y⁻¹ - (0 : ZMod p)⁻¹)) +
          ∑ x ∈ U, ∑ y : ZMod p, V p (x - y) * V p (y⁻¹ - x⁻¹) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod p))]
  have h_axis1 :
      (∑ y : ZMod p, V p (0 - y) * V p (y⁻¹ - (0 : ZMod p)⁻¹)) = DZ p (-1) := by
    unfold DZ
    refine Finset.sum_bij' (fun (y : ZMod p) _ => -y) (fun (z : ZMod p) _ => -z) ?_ ?_ ?_ ?_ ?_
    · intro y _; exact Finset.mem_univ _
    · intro z _; exact Finset.mem_univ _
    · intro y _; exact neg_neg y
    · intro z _; exact neg_neg z
    · intro y _; simp
  have h_inner :
      (∑ x ∈ U, ∑ y : ZMod p, V p (x - y) * V p (y⁻¹ - x⁻¹)) =
        (∑ x ∈ U, V p (x - 0) * V p ((0 : ZMod p)⁻¹ - x⁻¹)) +
          ∑ x ∈ U, ∑ y ∈ U, V p (x - y) * V p (y⁻¹ - x⁻¹) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod p))]
  have h_axis2 :
      (∑ x ∈ U, V p (x - 0) * V p ((0 : ZMod p)⁻¹ - x⁻¹)) = DZ p (-1) := by
    rw [DZ_eq_sum_erase]
    apply Finset.sum_congr rfl
    intro x _
    simp
  have h_core :
      (∑ x ∈ U, ∑ y ∈ U, V p (x - y) * V p (y⁻¹ - x⁻¹)) =
        ∑ τ ∈ U, DZ p (τ + τ⁻¹ - 2) := by
    rw [Finset.sum_comm]
    have h_re1 :
        (∑ y ∈ U, ∑ x ∈ U, V p (x - y) * V p (y⁻¹ - x⁻¹)) =
          ∑ y ∈ U, ∑ τ ∈ U, V p (τ * y - y) * V p (y⁻¹ - (τ * y)⁻¹) := by
      apply Finset.sum_congr rfl
      intro y hy
      have hy0 : y ≠ 0 := (Finset.mem_erase.mp hy).1
      refine Finset.sum_bij' (fun (x : ZMod p) _ => x * y⁻¹) (fun (τ : ZMod p) _ => τ * y) ?_ ?_ ?_ ?_ ?_
      · intro x hx
        have hx0 : x ≠ 0 := (Finset.mem_erase.mp hx).1
        exact Finset.mem_erase.mpr ⟨mul_ne_zero hx0 (inv_ne_zero hy0), Finset.mem_univ _⟩
      · intro τ hτ
        have hτ0 : τ ≠ 0 := (Finset.mem_erase.mp hτ).1
        exact Finset.mem_erase.mpr ⟨mul_ne_zero hτ0 hy0, Finset.mem_univ _⟩
      · intro x _; field_simp
      · intro τ _; field_simp
      · intro x _
        have hxy : x * y⁻¹ * y = x := by field_simp
        rw [hxy]
    rw [h_re1, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro τ hτ
    have hτ0 : τ ≠ 0 := (Finset.mem_erase.mp hτ).1
    rw [DZ_eq_sum_erase]
    by_cases hτ1 : τ = 1
    · subst hτ1
      have h0 : (1 : ZMod p) + 1⁻¹ - 2 = 0 := by norm_num
      rw [h0]
      simp [V_zero]
    · have hτm1 : τ - 1 ≠ 0 := sub_ne_zero.mpr hτ1
      refine Finset.sum_bij' (fun (y : ZMod p) _ => (τ - 1) * y) (fun (z : ZMod p) _ => (τ - 1)⁻¹ * z) ?_ ?_ ?_ ?_ ?_
      · intro y hy
        have hy0 : y ≠ 0 := (Finset.mem_erase.mp hy).1
        exact Finset.mem_erase.mpr ⟨mul_ne_zero hτm1 hy0, Finset.mem_univ _⟩
      · intro z hz
        have hz0 : z ≠ 0 := (Finset.mem_erase.mp hz).1
        exact Finset.mem_erase.mpr ⟨mul_ne_zero (inv_ne_zero hτm1) hz0, Finset.mem_univ _⟩
      · intro y _; field_simp
      · intro z _; field_simp
      · intro y hy
        have hy0 : y ≠ 0 := (Finset.mem_erase.mp hy).1
        have h1 : τ * y - y = (τ - 1) * y := by ring
        have h2 : y⁻¹ - (τ * y)⁻¹ = (τ + τ⁻¹ - 2) * ((τ - 1) * y)⁻¹ := by
          field_simp
          ring
        rw [h1, h2]
  rw [h_outer, h_axis1, h_inner, h_axis2, h_core]
  ring

theorem h2_of_prime (p : ℕ) [Fact p.Prime] :
    let u := inv p
    let s := range p
    let d := fun i j : ℕ => (i : ℤ) - j + (if i < j then (p : ℤ) else 0)
    let D := fun a : ℤ => ∑ x ∈ s, (x : ℤ) * ((a * u x) % (p : ℤ))
    (∑ i ∈ s, ∑ j ∈ s, d i j * d (u j) (u i)) =
      2 * D (-1) + ∑ t ∈ Ico 1 p, D ((t : ℤ) + u t - 2) := by
  dsimp only
  have hlhs :
      (∑ i ∈ range p, ∑ j ∈ range p,
        ((i : ℤ) - j + (if i < j then (p : ℤ) else 0)) *
          ((inv p j : ℤ) - inv p i +
            (if inv p j < inv p i then (p : ℤ) else 0))) =
        ∑ x : ZMod p, ∑ y : ZMod p, V p (x - y) * V p (y⁻¹ - x⁻¹) := by
    rw [sum_range_eq_sum_zmod]
    apply Finset.sum_congr rfl
    intro x _
    rw [sum_range_eq_sum_zmod]
    apply Finset.sum_congr rfl
    intro y _
    rw [d_val, inv_val, inv_val, d_val]
  have hrhs1 :
      (∑ x ∈ range p, (x : ℤ) * (((-1 : ℤ) * (inv p x : ℤ)) % (p : ℤ))) =
        DZ p (-1) := by
    simpa using D_eq_DZ p (-1)
  have hrhs2 :
      (∑ t ∈ Ico 1 p,
        ∑ x ∈ range p,
          (x : ℤ) * ((((t : ℤ) + (inv p t : ℤ) - 2) * (inv p x : ℤ)) % (p : ℤ))) =
        ∑ τ ∈ Finset.univ.erase (0 : ZMod p), DZ p (τ + τ⁻¹ - 2) := by
    rw [sum_Ico_eq_sum_erase]
    apply Finset.sum_congr rfl
    intro τ _
    rw [D_eq_DZ]
    congr 1
    rw [inv_val]
    push_cast
    simp
  rw [hlhs, hrhs1, hrhs2]
  exact zmod_identity p

end OMA.P_mo_338748_R1_H2

theorem OMA.solution : OMA.R_mo_338748_R1.H2 := by
  intro p hp _h5
  exact @OMA.P_mo_338748_R1_H2.h2_of_prime p ⟨hp⟩
