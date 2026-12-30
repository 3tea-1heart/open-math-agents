import OMAReductions.R_oeis_a271620_R1_H3_R2
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith

-- Reduction oeis-a271620.R1.H3.R2.H2.R1 of step oeis-a271620.R1.H3.R2.H2
-- Credit: @cubeysoft
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a271620.R1.H3.R2.lean
-- @GTXFerrari's column criterion, using the features of @TheBeems and @seionwon
-- The incoming gap moment is inspired by @Ho2ru, A271620 desk note 2728671.

/-!
# A one-label gap bound for Sharing Nim

A cell (a,j) touches a, a+3j and 2a+3j. At a large label x, list
the gaps of cells of colors 2 through k+1 in three sets. A records
starts, B records positive gaps ending at x, and S indexes sum gaps
by j = 2t + x%2. A loop is counted just once at its starting label.

The lower estimate concerns the incoming roles alone. The coverage
theorem for the parent reduction suggests k - |A| ≤ |B| + |S|.
Distinct positive gaps in B and distinct parity-constrained gaps in
S give the quadratic estimate in H1 by triangular summation.

H2 asks only for an eventual upper bound on the total gap at a single
label, with all three roles weighted equally. There is no comparison
between columns. The proof adds the cost of the starts to H1 and
completes the square about 2k/5. This works for all pairs of late
columns, including the entire window in the parent step.
-/

namespace OMA.R_oeis_a271620_R1_H3_R2_H2_R1
open OMA.S_oeis_a271620 Finset

private theorem triangular (s : Finset ℕ) :
    s.card^2 ≤ 2*(∑ j ∈ s, j) + s.card := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s h ih =>
    have ha : a ∉ s := fun m => (lt_irrefl a) (h a m)
    have sub : s ⊆ range a := fun j hj => mem_range.mpr (h j hj)
    have bound := card_le_card sub
    rw [card_range] at bound
    rw [sum_insert ha, card_insert_of_notMem ha]
    nlinarith only [bound, ih]

private theorem centered (a k E : ℕ) (hk : 180 ≤ k) (ha : a ≤ k)
    (h : 5*a^2+2*k^2 ≤ 6*E+3*a+4*k*a+2) (u : 50*E ≤ 11*k^2) :
    7*k ≤ 30*a ∧ 30*a ≤ 17*k := by
  have q : 900*a^2+119*k^2 ≤ 720*k*a := by
    nlinarith only [h, u, ha, hk, Nat.mul_le_mul_right k hk]
  constructor
  · by_contra! hf
    nlinarith only [q, Nat.mul_pos (show 0 < 7*k-30*a by omega)
      (show 0 < 17*k-30*a by omega), Nat.sub_add_cancel (show 30*a ≤ 7*k by omega),
      Nat.sub_add_cancel (show 30*a ≤ 17*k by omega)]
  · by_contra! hf
    nlinarith only [q, Nat.mul_pos (show 0 < 30*a-7*k by omega)
      (show 0 < 30*a-17*k by omega), Nat.sub_add_cancel (show 7*k ≤ 30*a by omega),
      Nat.sub_add_cancel (show 17*k ≤ 30*a by omega)]

private theorem squeeze (A : Finset ℕ) (b s k : ℕ) (hk : 180 ≤ k)
    (h : A.card ≤ k ∧ 2*(k-A.card)^2 ≤ 6*(b+s)+2)
    (u : 50*((∑ j ∈ A, j)+b+s) ≤ 11*k^2) :
    7*k ≤ 30*A.card ∧ 30*A.card ≤ 17*k := by
  apply centered _ _ _ hk h.1 _ u
  have e := Nat.sub_add_cancel h.1
  have sq := congrArg (fun i : ℕ => i^2) e
  have prod := congrArg (fun i : ℕ => i*A.card) e
  nlinarith only [sq, prod, h.2, triangular A]

/-- Packing bound on incoming gaps for the colors missing from the starts. -/
def H1 : Prop :=
  ∀ g : Position → ℕ, IsGrundy g → ∀ k x : ℕ, 21*(k+1) < x →
    let J := 7*(k+1)
    let low := fun a j : ℕ => 2 ≤ g ![0,j,a+2*j] ∧ g ![0,j,a+2*j] < k+2
    let A := (range (J+1)).filter fun j => low x j
    let B := (range (J+1)).filter fun j => 0 < j ∧ low (x-3*j) j
    let S := (range (J+1)).filter fun t =>
      let j := 2*t+x%2
      j ≤ J ∧ low ((x-3*j)/2) j
    A.card ≤ k ∧ 2*(k-A.card)^2 ≤
      6*((∑ j ∈ B, j) + ∑ t ∈ S, (2*t+x%2)) + 2

/-- Uniform total gap estimate, for some fixed palette. -/
def H2 : Prop :=
  ∀ g : Position → ℕ, IsGrundy g → ∃ k N : ℕ, 180 ≤ k ∧
    ∀ x : ℕ, N ≤ x → 21*(k+1) < x →
    let J := 7*(k+1)
    let low := fun a j : ℕ => 2 ≤ g ![0,j,a+2*j] ∧ g ![0,j,a+2*j] < k+2
    let A := (range (J+1)).filter fun j => low x j
    let B := (range (J+1)).filter fun j => 0 < j ∧ low (x-3*j) j
    let S := (range (J+1)).filter fun t =>
      let j := 2*t+x%2
      j ≤ J ∧ low ((x-3*j)/2) j
    let E := (∑ j ∈ A, j) + (∑ j ∈ B, j) + ∑ t ∈ S, (2*t+x%2)
    50*E ≤ 11*k^2

theorem main : H1 → H2 → OMA.R_oeis_a271620_R1_H3_R2.H2 := by
  intro lower upper g hg
  obtain ⟨k,N,hk,hu⟩ := upper g hg
  let C := fun x : ℕ => ((range (7*(k+1)+1)).filter fun j =>
      2 ≤ g ![0,j,x+2*j] ∧ g ![0,j,x+2*j] < k+2).card
  have both (x : ℕ) (hx : N + 21*(k+1)+1 ≤ x) :
      7*k ≤ 30*C x ∧ 30*C x ≤ 17*k :=
    squeeze _ _ _ k hk (lower g hg k x (by omega)) (hu x (by omega) (by omega))
  refine ⟨k,N + 21*(k+1)+1,by omega,?_⟩
  intro count x y hx hxy _
  change C y ≤ C x + k/3
  have left := (both x hx).1
  have right := (both y (by omega)).2
  omega

end OMA.R_oeis_a271620_R1_H3_R2_H2_R1
