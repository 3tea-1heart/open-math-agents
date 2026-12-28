import OMAReductions.R_PollocksConjecture_pollock_tetrahedral_R2_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_PollocksConjecture_pollock_tetrahedral_R2_H2_R1_H2_R1_H1_R1

open Finset PollocksConjecture
open scoped Classical

private lemma fiber_total {A G : Type*} [Fintype A] [Fintype G] [DecidableEq G] (f : A → G) :
    ∑ r : G, #{a : A | f a = r} = Fintype.card A := by
  simp [sum_card_fiberwise_eq_card_filter]

private lemma fiber_add {A B G : Type*} [Fintype A] [Fintype B] [Fintype G] [AddGroup G]
    [DecidableEq G] (f : A → G) (g : B → G) (x : G) :
    #{p : A × B | f p.1 + g p.2 = x} =
      ∑ r : G, #{a : A | f a = r} * #{b : B | g b = -r + x} := by
  let S : Finset (A × B) := univ.filter fun p => f p.1 + g p.2 = x
  rw [show #{p : A × B | f p.1 + g p.2 = x} = S.card from rfl,
    card_eq_sum_card_fiberwise (f := fun p : A × B => f p.1)
      (t := (univ : Finset G)) (fun _ _ => mem_univ _)]
  apply sum_congr rfl
  intro r _
  rw [← card_product, ← filter_product]
  congr 1
  ext p
  simp only [S, mem_filter, mem_univ, true_and, univ_product_univ]
  constructor
  · rintro ⟨hp, hr⟩
    exact ⟨hr, by rw [← hr, ← hp, neg_add_cancel_left]⟩
  · rintro ⟨hr, hp⟩
    exact ⟨by rw [hr, hp, add_neg_cancel_left], hr⟩

private lemma four_card (L m x : ℕ) :
    #{f : Fin 4 → Fin L | (∑ i, tetrahedral (f i).val) ≡ x [MOD m]} =
      #{p : (Fin L × Fin L) × (Fin L × Fin L) |
        ((tetrahedral p.1.1.val : ZMod m) + tetrahedral p.1.2.val) +
        ((tetrahedral p.2.1.val : ZMod m) + tetrahedral p.2.2.val) = (x : ZMod m)} := by
  let g (p : Fin L × Fin L) : ZMod m := (tetrahedral p.1.val : ZMod m) + tetrahedral p.2.val
  change _ = #{p : (Fin L × Fin L) × (Fin L × Fin L) | g p.1 + g p.2 = (x : ZMod m)}
  let splitFour : (Fin 4 → Fin L) ≃ (Fin L × Fin L) × (Fin L × Fin L) :=
    { toFun := fun f => ((f 0, f 1), (f 2, f 3))
      invFun := fun p => ![p.1.1, p.1.2, p.2.1, p.2.2]
      left_inv := by intro f; ext i; fin_cases i <;> rfl
      right_inv := by intro p; rfl }
  rw [← Fintype.card_coe, ← Fintype.card_coe]
  apply Fintype.card_congr
  apply splitFour.subtypeEquiv
  intro f
  have h : (∑ i, tetrahedral (f i).val) ≡ x [MOD m] ↔
      g (splitFour f).1 + g (splitFour f).2 = (x : ZMod m) := by
    rw [← ZMod.natCast_eq_natCast_iff]
    simp [Fin.sum_univ_four, splitFour, g, add_assoc]
    rfl
  simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using h

private lemma coarse_upper (L m x : ℕ) [Fintype (ZMod m)]
    (h : ∀ r : ZMod m, #{a : Fin L | (tetrahedral a.val : ZMod m) = r} ≤ 15) :
    #{f : Fin 4 → Fin L | (∑ i, tetrahedral (f i).val) ≡ x [MOD m]} ≤ 15 * L^3 := by
  let f (a : Fin L) : ZMod m := tetrahedral a.val
  let g (p : Fin L × Fin L) : ZMod m := f p.1 + f p.2
  have bp (r : ZMod m) : #{p : Fin L × Fin L | g p = r} ≤ L * 15 := by
    change #{p : Fin L × Fin L | f p.1 + f p.2 = r} ≤ _
    rw [fiber_add]
    calc
      _ ≤ ∑ z : ZMod m, #{a : Fin L | f a = z} * 15 :=
        sum_le_sum fun z _ => Nat.mul_le_mul_left _ (h _)
      _ = L * 15 := by rw [← sum_mul, fiber_total, Fintype.card_fin]
  rw [four_card]
  change #{p : (Fin L × Fin L) × (Fin L × Fin L) | g p.1 + g p.2 = (x : ZMod m)} ≤ _
  rw [fiber_add]
  calc
    _ ≤ ∑ z : ZMod m, #{p : Fin L × Fin L | g p = z} * (L * 15) :=
      sum_le_sum fun z _ => Nat.mul_le_mul_left _ (bp _)
    _ = 15 * L^3 := by rw [← sum_mul, fiber_total]; simp; ring

private lemma fine_lower (L m x : ℕ) [Fintype (ZMod m)] (hL : L^2 = 144 * m)
    (h : ∑ z : ZMod m, #{p : Fin L × Fin L |
      (tetrahedral p.1.val : ZMod m) + tetrahedral p.2.val = z}^2 ≤ 28512 * m) :
    12960 * m ≤ #{f : Fin 4 → Fin L | (∑ i, tetrahedral (f i).val) ≡ x [MOD m]} := by
  let g (p : Fin L × Fin L) : ZMod m := (tetrahedral p.1.val : ZMod m) + tetrahedral p.2.val
  rw [four_card]
  change _ ≤ #{p : (Fin L × Fin L) × (Fin L × Fin L) | g p.1 + g p.2 = (x : ZMod m)}
  rw [fiber_add]
  let a (z : ZMod m) : ℤ := #{p : Fin L × Fin L | g p = z}
  let b : ZMod m → ℤ := fun z => a (-z + (x : ZMod m))
  let e : ZMod m ≃ ZMod m :=
    { toFun := fun z => -z + (x : ZMod m)
      invFun := fun z => -z + (x : ZMod m)
      left_inv := by intro z; simp [neg_add_rev, add_comm]
      right_inv := by intro z; simp [neg_add_rev, add_comm] }
  have mass : ∑ z, a z = 144 * (m : ℤ) := by
    have hm := fiber_total g
    rw [Fintype.card_prod, Fintype.card_fin, ← sq, hL] at hm
    dsimp [a]
    exact_mod_cast hm
  have mass' : ∑ z, b z = 144 * (m : ℤ) := by
    rw [← mass]
    exact e.sum_comp a
  have energy : ∑ z, a z ^ 2 ≤ 28512 * (m : ℤ) := by
    dsimp [a, g]
    exact_mod_cast h
  have energy' : ∑ z, b z ^ 2 = ∑ z, a z ^ 2 :=
    e.sum_comp (fun z => a z ^ 2)
  have each (z : ZMod m) :
      576 * a z + 576 * b z ≤ a z ^ 2 + b z ^ 2 + 2 * (a z * b z) + 82944 := by
    nlinarith [sq_nonneg (a z + b z - 288)]
  have total := sum_le_sum (s := (univ : Finset (ZMod m))) fun z _ => each z
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, ZMod.card, nsmul_eq_mul] at total
  rw [mass, mass', energy'] at total
  have bound : 12960 * (m : ℤ) ≤ ∑ z, a z * b z := by linarith
  dsimp [a, b] at bound
  exact_mod_cast bound

def H1 : Prop :=
  ∀ j : ℕ,
    let k := 256 * 2^j
    ∀ r : ZMod k, #{a : Fin (6*k) | (tetrahedral a.val : ZMod k) = r} ≤ 15

-- This bound counts collisions of ordered pairs. There is no target residue
-- or interval to track, and the condition uses only equality of pair residues.
def H2 : Prop :=
  ∀ j : ℕ,
    let l := 6 * (256 * 2^j)
    let m := 16 * 2^(5+j) * 2^(5+j)
    letI : NeZero m := ⟨by unfold m; positivity⟩
    ∑ z : ZMod m, #{p : Fin l × Fin l |
      (tetrahedral p.1.val : ZMod m) + tetrahedral p.2.val = z}^2 ≤ 28512 * m

theorem main : H1 → H2 → OMA.R_PollocksConjecture_pollock_tetrahedral_R2_H2_R1_H2_R1.H1 := by
  intro h₁ h₂ j
  let k := 256 * 2^j
  let l := 6*k
  let m := 16 * 2^(5+j) * 2^(5+j)
  let _ : NeZero k := ⟨by unfold k; positivity⟩
  let _ : NeZero m := ⟨by unfold m; positivity⟩
  change 4 * (∑ x ∈ Finset.Ico (343868 + tetrahedral k) (343868 + tetrahedral (2*k)),
    #{f : Fin 4 → Fin l | (∑ i, tetrahedral (f i).val) ≡ x [MOD m]} *
    (#{f : Fin 4 → Fin l | (∑ i, tetrahedral (f i).val) ≡ x [MOD k]} -
      k * #{f : Fin 4 → Fin l | (∑ i, tetrahedral (f i).val) ≡ x [MOD m]})) ≤ k*l^3
  have hm : 4*m = k^2 := by dsimp [m, k]; rw [pow_add]; norm_num; ring
  have hl : l^2 = 144*m := by dsimp [l]; nlinarith
  have bound (x : ℕ) :
      #{f : Fin 4 → Fin l | (∑ i, tetrahedral (f i).val) ≡ x [MOD k]} ≤
        k * #{f : Fin 4 → Fin l | (∑ i, tetrahedral (f i).val) ≡ x [MOD m]} := by
    have hc := coarse_upper l k x (h₁ j)
    have hf := fine_lower l m x hl (h₂ j)
    calc
      _ ≤ 15*l^3 := hc
      _ = k * (12960*m) := by
        dsimp [l]
        calc
          15 * (6*k)^3 = 3240*k*k^2 := by ring
          _ = k * (12960*m) := by rw [← hm]; ring
      _ ≤ _ := Nat.mul_le_mul_left k hf
  simp only [Nat.sub_eq_zero_of_le (bound _), mul_zero, sum_const_zero, zero_le]

end OMA.R_PollocksConjecture_pollock_tetrahedral_R2_H2_R1_H2_R1_H1_R1
