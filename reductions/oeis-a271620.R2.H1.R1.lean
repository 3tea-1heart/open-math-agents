import OMAReductions.R_oeis_a271620_R2
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Prod

-- Credit: @PeteZahut068

/-!
# The ordinary component by two counts of departures from a prefix

Write p=(a,d) for the pair a,a+d in ordinary coordinates. Its three
labels are a,a+d,2a+d. For a palette of t colors the set V t x contains
the earlier hits at x. Thus R t x counts the colors left at x before
its diagonal, which are the colors that start there.

For the starts of earlier hits at n in six blocks of m colors, H counts
missing cells among the first R slots in the four-block palette. In each
of the palettes with four, five or six blocks, E adds the lengths by
which the actual low hits at n overshoot the end of their R slots.

The first step projects a hit at n onto earlier labels and estimates the
cost using these two counts. The next two steps divide the available
bound equally. The second can use a subsequence of palette sizes.
-/

open Finset OMA.S_oeis_a271620
namespace OMA.R_oeis_a271620_R2_H1_R1

/-- A two-sided estimate at every cutoff from the combined bound. -/
def H1 : Prop :=
  ∀ g : Position → ℕ, IsGrundy g → ∀ m L : ℕ, 0 < m →
    (∀ n ≥ L, 4 ≤ g ![0,0,3*n] →
    let f := fun p : ℕ × ℕ => g ![0,p.2,3*p.1+2*p.2]
    let V := fun t x : ℕ =>
      let z := 2*x+16*t+1
      let pairs := ((range z) ×ˢ (range (16*t+1))).filter
        (fun p => 0 < p.1 ∧ 2*p.1+p.2 < z ∧ f p < t)
      (pairs.filter (fun p => x=p.1 ∨ x=p.1+p.2 ∨ x=2*p.1+p.2)).filter
        (fun p => p.1 < x)
    let R := fun t x : ℕ => t - (V t x).card
    let H := ∑ p ∈ V (6*m) n, ((range (R (4*m) p.1)).filter
      (fun j => 4*m ≤ f (p.1,j))).card
    let E := fun t : ℕ => ∑ p ∈ V (6*m) n,
      if f p < t then p.2+1-R t p.1 else 0
    11*(H+E (4*m)+E (5*m)+E (6*m)) < (m+1)^2) →
    ∃ C : ℕ, ∀ t : ℕ,
      let S := (((range (3*t)) ×ˢ (range (32*m+1))).filter
        (fun p => 0 < p.1 ∧ p.1 % 3 = 0 ∧ 2*p.1+3*p.2 < 3*t ∧
          g ![0,p.2,p.1+2*p.2] < 6*m)).card
      (6*m+1)*t ≤ 5*S + C ∧ 5*S ≤ (6*m+1)*t + C

/-- Missing cells before the end of a prefix. -/
def H2 : Prop :=
  ∀ g : Position → ℕ, IsGrundy g → ∀ M : ℕ, ∃ m L : ℕ, M ≤ m ∧
    ∀ n ≥ L, 4 ≤ g ![0,0,3*n] →
    let f := fun p : ℕ × ℕ => g ![0,p.2,3*p.1+2*p.2]
    let V := fun t x : ℕ =>
      let z := 2*x+16*t+1
      let pairs := ((range z) ×ˢ (range (16*t+1))).filter
        (fun p => 0 < p.1 ∧ 2*p.1+p.2 < z ∧ f p < t)
      (pairs.filter (fun p => x=p.1 ∨ x=p.1+p.2 ∨ x=2*p.1+p.2)).filter
        (fun p => p.1 < x)
    let R := fun t x : ℕ => t - (V t x).card
    let H := ∑ p ∈ V (6*m) n, ((range (R (4*m) p.1)).filter
      (fun j => 4*m ≤ f (p.1,j))).card
    22*H < (m+1)^2

/-- Displacements of individual hits outside their prefix. -/
def H3 : Prop :=
  ∀ g : Position → ℕ, IsGrundy g → ∃ M : ℕ, ∀ m ≥ M, ∃ L : ℕ,
    ∀ n ≥ L, 4 ≤ g ![0,0,3*n] →
    let f := fun p : ℕ × ℕ => g ![0,p.2,3*p.1+2*p.2]
    let V := fun t x : ℕ =>
      let z := 2*x+16*t+1
      let pairs := ((range z) ×ˢ (range (16*t+1))).filter
        (fun p => 0 < p.1 ∧ 2*p.1+p.2 < z ∧ f p < t)
      (pairs.filter (fun p => x=p.1 ∨ x=p.1+p.2 ∨ x=2*p.1+p.2)).filter
        (fun p => p.1 < x)
    let R := fun t x : ℕ => t - (V t x).card
    let E := fun t : ℕ => ∑ p ∈ V (6*m) n,
      if f p < t then p.2+1-R t p.1 else 0
    22*(E (4*m)+E (5*m)+E (6*m)) < (m+1)^2

theorem main : H1 → H2 → H3 → OMA.R_oeis_a271620_R2.H1 := by
  intro h₁ h₂ h₃ g hg
  obtain ⟨M, hw⟩ := h₃ g hg
  obtain ⟨m,L,hm,hh⟩ := h₂ g hg (M+1)
  obtain ⟨J,hj⟩ := hw m (by omega)
  have combine (h a b c : ℕ) (ha : 22*h < (m+1)^2)
      (hb : 22*(a+b+c) < (m+1)^2) : 11*(h+a+b+c) < (m+1)^2 := by omega
  have h := h₁ g hg m (max L J) (by omega) (by
    intro n hn hn4 f V R H E
    exact combine H (E (4*m)) (E (5*m)) (E (6*m))
      (hh n (by omega) hn4) (hj n (by omega) hn4))
  obtain ⟨C,hC⟩ := h
  exact ⟨6*m,32*m,C,fun N => ⟨N,le_rfl,(hC N).1⟩⟩

end OMA.R_oeis_a271620_R2_H1_R1

