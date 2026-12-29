import OMAReductions.R_CollatzConjecture_collatz_conjecture_R3_H1_R4_H2_R2_H2_R1

/-!
# Transfer of bad-basin harmonic mass into the residue-three slice

A finite mass-transfer estimate is enough to remove the class one modulo
six from the lower logarithmic density problem. The estimate is motivated
by the injective basin-preserving map `n ↦ 16*n+5`; no assumption on the
Collatz conjecture is used in that finite estimate's separate proof.
The second hypothesis is the remaining lower-log-density statement only
for residue three. This is a reduction, not a proof of zero density.
-/
-- Credit: @TheBeems
namespace OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R4_H2_R2_H2_R1_H2_R1
open CollatzConjecture
open Classical

def H1 : Prop := ∀ Y : ℕ,
  (∑ m ∈ @Finset.filter ℕ
      (fun m => 13 ≤ m ∧ (m % 6 = 1 ∨ m % 6 = 3) ∧
        ¬ ∃ t : ℕ, collatzStep^[t] m = 1)
      (fun _ => Classical.propDecidable _) (Finset.range Y), (1 : ℚ) / m) ≤
  22 * ∑ m ∈ @Finset.filter ℕ
      (fun m => 13 ≤ m ∧ m % 6 = 3 ∧
        ¬ ∃ t : ℕ, collatzStep^[t] m = 1)
      (fun _ => Classical.propDecidable _) (Finset.range (21 * Y)), (1 : ℚ) / m

def H2 : Prop := ∀ d M : ℕ, 300 < d → 0 < d → ∃ k : ℕ, M ≤ k ∧
    (d : ℚ) * ∑ m ∈ @Finset.filter ℕ
      (fun m => 13 ≤ m ∧ m % 6 = 3 ∧
        ¬ ∃ t : ℕ, collatzStep^[t] m = 1)
      (fun _ => Classical.propDecidable _) (Finset.range (3 ^ k)),
      (1 : ℚ) / m ≤ (k : ℚ)

theorem main : H1 → H2 → OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R4_H2_R2_H2_R1.H2 := by
  intro h1 h2 d M hd hd0
  obtain ⟨k,hk,hs⟩ := h2 (44*d) (max (M+3) 6) (by omega) (by omega)
  let j := k-3
  have hkM : M+3 ≤ k := (le_max_left _ _).trans hk
  have hk6 : 6 ≤ k := (le_max_right _ _).trans hk
  have he : k = j+3 := by dsimp [j]; omega
  have hY : 21*3^j ≤ 3^k := by rw [he,pow_add]; norm_num; omega
  have hmass := h1 (3^j)
  have hmono :
    (∑ m ∈ @Finset.filter ℕ
      (fun m => 13 ≤ m ∧ m % 6 = 3 ∧
        ¬ ∃ t : ℕ, collatzStep^[t] m = 1)
      (fun _ => Classical.propDecidable _) (Finset.range (21*3^j)), (1 : ℚ) / m) ≤
    (∑ m ∈ @Finset.filter ℕ
      (fun m => 13 ≤ m ∧ m % 6 = 3 ∧
        ¬ ∃ t : ℕ, collatzStep^[t] m = 1)
      (fun _ => Classical.propDecidable _) (Finset.range (3^k)), (1 : ℚ) / m) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro m hm
      let P : ℕ → Prop := fun m => 13 ≤ m ∧ m % 6 = 3 ∧
        ¬ ∃ t : ℕ, collatzStep^[t] m = 1
      have hh := (@Finset.mem_filter ℕ P (fun _ => Classical.propDecidable _)
        (Finset.range (21*3^j)) m).mp hm
      exact (@Finset.mem_filter ℕ P (fun _ => Classical.propDecidable _)
        (Finset.range (3^k)) m).mpr
        ⟨Finset.mem_range.mpr ((Finset.mem_range.mp hh.1).trans_le hY),hh.2⟩
    · intro m _ _; positivity
  have hbound := hmass.trans (mul_le_mul_of_nonneg_left hmono (by norm_num : (0:ℚ) ≤ 22))
  have hweighted := mul_le_mul_of_nonneg_left hbound (by positivity : (0:ℚ) ≤ d)
  push_cast at hs
  have hjk : (k:ℚ) ≤ 2*(j:ℚ) := by exact_mod_cast (show k ≤ 2*j by dsimp [j]; omega)
  refine ⟨j,by dsimp [j]; omega,?_⟩
  nlinarith

end OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R4_H2_R2_H2_R1_H2_R1
