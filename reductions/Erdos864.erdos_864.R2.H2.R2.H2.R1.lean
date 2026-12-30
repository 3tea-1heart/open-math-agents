import OMAReductions.R_Erdos864_erdos_864_R2_H2_R2

/-!
Refine H2 at k = 10.
-/

namespace OMA.R_Erdos864_erdos_864_R2_H2_R2_H2_R1

open scoped Classical
open Finset Filter

def H1 : Prop :=
  ∀ k : ℕ, 0 < k → k ≤ 10 → ∃ u₀ : ℕ, ∀ (L J : ℕ) (X Y : Finset ℕ),
  let u := X.card+Y.card
  let N := L+J
  let B := X ∩ Y
  let Q := 100000*k^2
  let m := 6*k*(u+1)
  let edge (x y : ℕ) := (x ∈ X ∧ y ∈ X) ∨ (x ∈ Y ∧ y ∈ Y)
  let width (Z : Finset ℕ) :=
    ((Z ×ˢ range m).image (fun p => p.1+p.2)).card
  let support (V W : Finset ℕ) (q : ℕ) :=
    ((V.image (fun x => (L-x)%q)) ∪ (W.image (fun y => (L+y)%q))).card
  let seen (i j : ℕ) : ℕ :=
    if i≠j ∧ ((B ×ˢ B).filter (fun p => p.1+i=p.2+j)).Nonempty then 1 else 0
  X ⊆ Icc 1 L → Y ⊆ Icc 1 J →
  ((∀ x y z w : ℕ, x<y → edge x y → edge z w → x+w=y+z → x=z) ∧
    (∀ x y : ℕ, edge x y → ∀ z ∈ X, ∀ w ∈ Y, x+z+w ≠ y)) →
  u₀ ≤ u → 2*u < 9*B.card → u < 48*k*(u-2*B.card) →
  ((∀ a d : ℕ, 6*d ≤ N → u < 24*k*(B \ Icc a (a+d)).card) ∧
    (∀ a b d e : ℕ, 3*(d+e) ≤ 2*N →
      u < 24*k*((X \ Icc a (a+d)).card+(Y \ Icc b (b+e)).card))) →
  (∀ q : ℕ, 0<q → 1000*(2*k)^2*q+1 ≤ u →
    4*q < 3*(support X Y q + support B B q)) →
  (N+6*m < 6*width B ∧ 4*N+12*m < 3*(width X + width Y + 2*width B)) →
  (∀ t : ℕ, 12*k*(u+1) ≤ t → 25000*k^2*t ≤ u^2 →
    t^2 < 3*(∑ i ∈ range t, ∑ j ∈ range t, seen i j)) →
  (∀ a d : ℕ, B ⊆ Icc a (a+d) → (4*Q+1)*B.card^2 ≤ 4*Q*d) →
  6*k*u^2 ≤ (8*k+1)*N

def H2 : Prop :=
  ∀ k : ℕ, 10 < k → ∃ u₀ : ℕ, ∀ (L J : ℕ) (X Y : Finset ℕ),
  let u := X.card+Y.card
  let N := L+J
  let B := X ∩ Y
  let Q := 100000*k^2
  let m := 6*k*(u+1)
  let edge (x y : ℕ) := (x ∈ X ∧ y ∈ X) ∨ (x ∈ Y ∧ y ∈ Y)
  let width (Z : Finset ℕ) :=
    ((Z ×ˢ range m).image (fun p => p.1+p.2)).card
  let support (V W : Finset ℕ) (q : ℕ) :=
    ((V.image (fun x => (L-x)%q)) ∪ (W.image (fun y => (L+y)%q))).card
  let seen (i j : ℕ) : ℕ :=
    if i≠j ∧ ((B ×ˢ B).filter (fun p => p.1+i=p.2+j)).Nonempty then 1 else 0
  X ⊆ Icc 1 L → Y ⊆ Icc 1 J →
  ((∀ x y z w : ℕ, x<y → edge x y → edge z w → x+w=y+z → x=z) ∧
    (∀ x y : ℕ, edge x y → ∀ z ∈ X, ∀ w ∈ Y, x+z+w ≠ y)) →
  u₀ ≤ u → 2*u < 9*B.card → u < 48*k*(u-2*B.card) →
  ((∀ a d : ℕ, 6*d ≤ N → u < 24*k*(B \ Icc a (a+d)).card) ∧
    (∀ a b d e : ℕ, 3*(d+e) ≤ 2*N →
      u < 24*k*((X \ Icc a (a+d)).card+(Y \ Icc b (b+e)).card))) →
  (∀ q : ℕ, 0<q → 1000*(2*k)^2*q+1 ≤ u →
    4*q < 3*(support X Y q + support B B q)) →
  (N+6*m < 6*width B ∧ 4*N+12*m < 3*(width X + width Y + 2*width B)) →
  (∀ t : ℕ, 12*k*(u+1) ≤ t → 25000*k^2*t ≤ u^2 →
    t^2 < 3*(∑ i ∈ range t, ∑ j ∈ range t, seen i j)) →
  (∀ a d : ℕ, B ⊆ Icc a (a+d) → (4*Q+1)*B.card^2 ≤ 4*Q*d) →
  6*k*u^2 ≤ (8*k+1)*N

theorem main : H1 → H2 → OMA.R_Erdos864_erdos_864_R2_H2_R2.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 10
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_Erdos864_erdos_864_R2_H2_R2_H2_R1
