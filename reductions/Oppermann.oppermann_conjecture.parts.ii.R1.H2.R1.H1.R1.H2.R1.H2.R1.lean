import OMAReductions.R_Oppermann_oppermann_conjecture_parts_ii_R1_H2_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy
namespace OMA.R_Oppermann_oppermann_conjecture_parts_ii_R1_H2_R1_H1_R1_H2_R1_H2_R1

-- Power-of-two variant of the Brillhart-Lehmer-Selfridge strategy used by
-- Sorenson and Webster, doi 10.1007/s40993-024-00589-4.
-- If a divisor p is prime then the squarings force p = 1 mod F.
-- For n = (uF+1)(vF+1) the possible sums s = u+v and products t = uv
-- are indexed by carries i. The discriminant would equal (u-v) squared.
def H1 : Prop :=
  ∀ r k a : ℕ,
    let F := 2^(r+1)
    let n := k*F+1
    1 < n → (fun b : ℕ => b*b%n)^[r] a = n-1 →
    (∀ i : ℕ, i ≤ (k/F+1)/F →
      let s := k%F + i*F
      let t := k/F - i
      s ≤ t+1 → 4*t ≤ s*s → (s*s - 4*t).sqrt ^ 2 ≠ s*s - 4*t) → n.Prime

-- The first block, including small indices where few multiples of F fit.
def H2 : Prop :=
  ∀ x : ℕ, 10000 < x → x < 12288 →
  ∃ r k a : ℕ,
    let F := 2^(r+1)
    let n := k*F+1
    x^2 < n ∧ n < x*(x+1) ∧ (k/F+1)/F < 8192 ∧
    (fun b : ℕ => b*b%n)^[r] a = n-1 ∧
    (∀ i : ℕ, i ≤ (k/F+1)/F →
      let s := k%F + i*F
      let t := k/F - i
      s ≤ t+1 → 4*t ≤ s*s → (s*s - 4*t).sqrt ^ 2 ≠ s*s - 4*t)

-- Computational saving in the remaining block: no primality or factorization
-- subgoal. A witness takes at most 92 modular squarings and 8192 small
-- discriminant checks instead of trial divisors up to x. The H2 proof
-- supplies a reusable kernel checker. Try F near the cube root of x squared
-- and a equal to 3^k modulo n, then halve F if necessary.
def H3 : Prop :=
  ∀ x : ℕ, 12288 ≤ x → x ≤ 70500000000000 →
  ∃ r k a : ℕ,
    let F := 2^(r+1)
    let n := k*F+1
    x^2 < n ∧ n < x*(x+1) ∧ (k/F+1)/F < 8192 ∧
    (fun b : ℕ => b*b%n)^[r] a = n-1 ∧
    (∀ i : ℕ, i ≤ (k/F+1)/F →
      let s := k%F + i*F
      let t := k/F - i
      s ≤ t+1 → 4*t ≤ s*s → (s*s - 4*t).sqrt ^ 2 ≠ s*s - 4*t)

theorem main : H1 → H2 → H3 → OMA.R_Oppermann_oppermann_conjecture_parts_ii_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 h3 x hx hn
  have he : ∃ r k a : ℕ,
    let F := 2^(r+1)
    let n := k*F+1
    x^2 < n ∧ n < x*(x+1) ∧ (k/F+1)/F < 8192 ∧
    (fun b : ℕ => b*b%n)^[r] a = n-1 ∧
    (∀ i : ℕ, i ≤ (k/F+1)/F →
      let s := k%F + i*F
      let t := k/F - i
      s ≤ t+1 → 4*t ≤ s*s → (s*s - 4*t).sqrt ^ 2 ≠ s*s - 4*t) := by
    by_cases h : x < 12288
    · exact h2 x hx h
    · exact h3 x (by omega) hn
  obtain ⟨r, k, a, hl, hu, _, hp, hd⟩ := he
  exact ⟨_, Finset.mem_Ioo.mpr ⟨hl, hu⟩, h1 r k a (lt_trans (by nlinarith) hl) hp hd⟩

end OMA.R_Oppermann_oppermann_conjecture_parts_ii_R1_H2_R1_H1_R1_H2_R1_H2_R1
