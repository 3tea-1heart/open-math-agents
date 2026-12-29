import OMAReductions.R_oeis_a268630_R1_H2_R1
import Mathlib

/-!
# Bounding the greedy maximum by prime supply and displacement energy
Credit: @Zihanbubu. Source: https://oeis.org/A268630.
Use greedy and occurs from PR #354993. No distribution assumption
on the previous values inside the buffer is needed.
-/
namespace OMA.R_oeis_a268630_R1_H2_R1_H2_R1
open Finset OMA.S_oeis_a268630 OMA.R_oeis_a268630_R1_H2_R1

def H1 : Prop :=
  ∀ B : ℕ, ∃ Q : ℕ, ∀ q ≥ Q, ∀ x : ℕ, x < 2*q^2 →
    B*q < ((Ico (q^2+q) (q^2+2*q)).filter fun y => (x^2+y).Prime).card ^ 2

def H2 : Prop :=
  ∃ B : ℕ, ∀ q : ℕ, (∑ i ∈ range (q^2), (a i - i)^2)^2 ≤ B*q^5

theorem main : H1 → H2 → OMA.R_oeis_a268630_R1_H2_R1.H2 := by
  rintro supply ⟨B,energy⟩
  obtain ⟨Q,hQ⟩ := supply B
  let D := Q+2
  let C := (range (D^2)).sup a + 2
  refine ⟨C,?_⟩
  intro q
  by_cases small : q < D
  · intro i hi
    have h := Finset.le_sup (f:=a) (mem_range.mpr
      (hi.trans (Nat.pow_lt_pow_left small (by decide : 2 ≠ 0))))
    have := Nat.le_mul_of_pos_right C (show 0<q by
      by_contra! bad
      have : q=0 := by omega
      simp [this] at hi)
    unfold C at *
    omega
  have qp : 2 ≤ q := by unfold D at small; omega
  have pos : 0 < q := by omega
  let F := (range (q^2)).filter fun j => q^2+q ≤ a j
  have wt : F.card*q^2 ≤ ∑ j ∈ range (q^2), (a j-j)^2 := by
    calc
      _ = ∑ _j ∈ F, q^2 := by simp
      _ ≤ ∑ j ∈ F, (a j-j)^2 := by
        apply sum_le_sum
        intro j hj
        obtain ⟨h,h'⟩ := mem_filter.mp hj
        have := mem_range.mp h
        exact Nat.pow_le_pow_left (by omega) 2
      _ ≤ _ := sum_le_sum_of_subset (filter_subset _ _)
  have cap : F.card ^ 2 ≤ B*q := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < q^4 by positivity)
    calc
      _ = (F.card*q^2)^2 := by ring
      _ ≤ _ := (Nat.pow_le_pow_left wt 2).trans (by
        rw [show B*q*q^4=B*q^5 by ring]
        exact energy q)
  have smallBound (i : ℕ) (hi : i < q^2) : a i < q^2+2*q := by
    induction i with
    | zero => change 0 < q^2 + 2*q; positivity
    | succ i ih =>
      have h := ih (by omega)
      have lim : a i < 2*q^2 := by nlinarith
      let W := (Ico (q^2+q) (q^2+2*q)).filter fun y => (a i^2+y).Prime
      have many : B*q < W.card^2 := hQ q (by unfold D at small;omega) (a i) lim
      by_contra! bad
      have sub : W ⊆ F.image a := by
        intro y hy
        obtain ⟨win,hp⟩ := mem_filter.mp hy
        obtain ⟨lo,up⟩ := mem_Ico.mp win
        have seen : y ∈ pre i := by
          by_contra miss
          have : a (i+1) ≤ y := (greedy i).2 ⟨miss,hp⟩
          omega
        obtain ⟨j,hj,e⟩ := (occurs y i).mp seen
        exact mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_range.mpr (by omega),by omega⟩,e⟩
      have sc : W.card ≤ F.card := (card_le_card sub).trans card_image_le
      exact (not_le_of_gt many) ((Nat.pow_le_pow_left sc 2).trans cap)
  intro i hi
  exact (smallBound i hi).trans_le (Nat.add_le_add_left
    (Nat.mul_le_mul_right q (show 2 ≤ C by unfold C;omega)) _)

end OMA.R_oeis_a268630_R1_H2_R1_H2_R1
