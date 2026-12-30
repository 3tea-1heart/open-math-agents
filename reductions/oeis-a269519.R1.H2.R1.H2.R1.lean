import OMAReductions.R_oeis_a269519_R1_H2_R1
import Mathlib

/-!
# Record production via squared jumps of the running maximum
Credit: @Zihanbubu. Source: https://oeis.org/A269519.
See also Kourbatov, https://arxiv.org/abs/1709.05508.
The height and jump-energy assumptions below are conjectural.
-/
namespace OMA.R_oeis_a269519_R1_H2_R1_H2_R1
open Finset Filter OMA.S_oeis_a269519
open scoped Classical

def H1 : Prop :=
  let M := fun Q : ℕ => (range Q).sup fun q =>
    (range q).sup fun p => if Adjacent p q then q-p else 0
  ∃ A : ℕ, ∀ᶠ j : ℕ in atTop, j^2 ≤ A * M (2^j)

def H2 : Prop :=
  let M := fun Q : ℕ => (range Q).sup fun q =>
    (range q).sup fun p => if Adjacent p q then q-p else 0
  ∃ B : ℕ, ∀ᶠ j : ℕ in atTop, (∑ q ∈ range (2^j), (M (q+1)-M q)^2) ≤ B*j^3

theorem main : H1 → H2 → OMA.R_oeis_a269519_R1_H2_R1.H2 := by
  let g := fun q : ℕ => (range q).sup fun p => if Adjacent p q then q-p else 0
  let M := fun Q : ℕ => (range Q).sup g
  let w := fun q : ℕ => M (q+1)-M q
  let S := fun Q : ℕ => (range Q).filter RecordEnding
  have eq (q : ℕ) : M (q+1) = g q ⊔ M q := by simp only [M,range_add_one,sup_insert]
  have slow (q : ℕ) (hn : ¬ RecordEnding q) : g q ≤ M q := by
    apply Finset.sup_le
    intro p _
    split_ifs with hp
    · by_contra! gt
      apply hn
      refine ⟨p,hp,?_⟩
      intro u v hv hu
      have hv' : g v ≤ M q := le_sup (f:=g) (mem_range.mpr hv)
      have hu' : v-u ≤ g v := by
        have h := Finset.le_sup
          (f:=fun r => if Adjacent r v then v-r else 0)
          (mem_range.mpr hu.2.2.1)
        simpa only [if_pos hu] using h
      exact lt_of_le_of_lt (hu'.trans hv') gt
    · exact Nat.zero_le _
  have mass (Q : ℕ) : (∑ q ∈ S Q, w q) = M Q := by
    unfold S
    rw [sum_filter]
    induction Q with
    | zero => simp [M]
    | succ q ih =>
      rw [sum_range_succ,ih]
      have h : M q ≤ M (q+1) := (le_sup_right : M q ≤ g q ⊔ M q).trans_eq (eq q).symm
      by_cases hr : RecordEnding q
      · rw [if_pos hr]
        exact Nat.add_sub_of_le h
      · rw [if_neg hr,add_zero,eq q,sup_eq_right.mpr (slow q hr)]
  have cs (Q : ℕ) : M Q ^ 2 ≤ Nat.count RecordEnding Q *
      (∑ q ∈ range Q, w q ^ 2) := by
    have h : (∑ q ∈ S Q, w q)^2 ≤ (S Q).card * ∑ q ∈ S Q, w q ^ 2 :=
      sq_sum_le_card_mul_sum_sq
    rw [mass] at h
    rw [Nat.count_eq_card_filter_range]
    exact h.trans (Nat.mul_le_mul_left _ (sum_le_sum_of_subset (filter_subset _ _)))
  rintro ⟨A,hA⟩ ⟨B,hB⟩
  let c := A^2*B+1
  have cp : 0<c := Nat.succ_pos _
  refine ⟨c,cp,?_⟩
  have lim : Tendsto (fun n : ℕ => c*n) atTop atTop := by
    apply tendsto_atTop_mono (f:=id) _ tendsto_id
    intro n
    exact Nat.le_mul_of_pos_left n cp
  filter_upwards [lim.eventually hA,lim.eventually hB,eventually_gt_atTop 0] with n hi hj hn
  let j := c*n
  let R := Nat.count RecordEnding (2^j)
  have pos : 0 < j := Nat.mul_pos cp hn
  have h : j * j^3 ≤ (c * R) * j^3 := by
    calc
      _ = (j^2)^2 := by ring
      _ ≤ (A*M (2^j))^2 := Nat.pow_le_pow_left hi _
      _ = A^2*M (2^j)^2 := by rw [mul_pow]
      _ ≤ A^2*(R*(B*j^3)) :=
        Nat.mul_le_mul_left _ ((cs _).trans (Nat.mul_le_mul_left _ hj))
      _ = ((A^2*B)*R)*j^3 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_succ _))
  exact Nat.le_of_mul_le_mul_left (Nat.le_of_mul_le_mul_right h (pow_pos pos 3)) cp

end OMA.R_oeis_a269519_R1_H2_R1_H2_R1
