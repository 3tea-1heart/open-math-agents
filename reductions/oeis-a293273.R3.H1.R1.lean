import OMAReductions.R_oeis_a293273_R3
import Mathlib

/-!
# Subquadratic growth from one-sided counts at sparse times

Credit: @Zihanbubu. Source: https://oeis.org/A293273. We use the jump law of
@dchaplinsky in R3. The link between subtraction frequency and growth is
due to Clément Chardine, "Recamán's sequence at high altitude",
https://arxiv.org/abs/2612.03291. Here only upper bounds on unweighted
up-step counts at the sparse times 2s² are needed. No interpolation of the
positions is assumed: unlike those positions, prefix counts are monotone.
-/

namespace OMA.R_oeis_a293273_R3_H1_R1

open Finset OMA.S_oeis_a293273

def H1 : Prop :=
  ∀ f : ℕ → ℕ, f 0 = 0 →
    (∀ i, f (i+1) = f i + (i+1) ∨ f (i+1) + (i+1) = f i) →
    ∀ t : ℕ, f t + t*t ≤ 2*t * ((range t).filter (fun i => f i < f (i+1))).card

def H2 : Prop :=
  ∀ D : ℕ, ∃ B : ℕ, ∀ s ≥ B,
    D * ((range (2*(s*s))).filter (fun i => recaman i < recaman (i+1))).card ≤
      (D+1) * (s*s)

theorem main : H1 → H2 → OMA.R_oeis_a293273_R3.H1 := by
  intro walk samples C
  let D := 8*C
  obtain ⟨B, hb⟩ := samples D
  let M := B + 3*(D+1)
  refine ⟨M*M, ?_⟩
  intro n hn
  let s := Nat.sqrt n
  have lo : s*s ≤ n := Nat.sqrt_le n
  have hi : n < (s+1)*(s+1) := Nat.lt_succ_sqrt n
  have hM : M ≤ s := by
    by_contra! h
    exact (not_lt_of_ge ((Nat.mul_le_mul h h).trans hn)) hi
  have hs : 3*(D+1) ≤ s := by unfold M at hM; omega
  have short : (D+1) * ((s+1)*(s+1)) ≤ (D+2)*n := by
    have h1 := Nat.mul_le_mul_right s hs
    have h2 := Nat.mul_le_mul_left (D+1) lo
    have h3 := Nat.mul_le_mul_left (D+1) (show 2*s+1 ≤ 3*s by omega)
    nlinarith only [h1, h2, h3, lo]
  let U := fun t : ℕ => ((range t).filter (fun i => recaman i < recaman (i+1))).card
  have mono : U (2*n) ≤ U (2*((s+1)*(s+1))) :=
    card_le_card (filter_subset_filter _ (range_mono (Nat.mul_le_mul_left 2 hi.le)))
  have bound : D * U (2*n) ≤ (D+2)*n :=
    (Nat.mul_le_mul_left D mono).trans
      ((hb (s+1) (by unfold M at hM; omega)).trans short)
  have ht : recaman (2*n) + 2*n*(2*n) ≤ 2*(2*n)*U (2*n) :=
    walk recaman OMA.R_oeis_a293273_R3.zero OMA.R_oeis_a293273_R3.jump (2*n)
  have h1 := Nat.mul_le_mul_left (4*n) bound
  have h2 := Nat.mul_le_mul_left D ht
  unfold D at h1 h2
  nlinarith only [h1, h2]

end OMA.R_oeis_a293273_R3_H1_R1
