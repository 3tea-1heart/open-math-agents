import OMAReductions.R_OeisA239957_conjecture_R1_H2_R1
import Mathlib

/-!
# Primitive roots from two short interval counts

For p - 1 = 2^(r+1) q with q an odd prime, a nonsquare which fails
to generate has order exactly 2^(r+1). Its 2^r-th power is therefore
-1. On the interval 1 ≤ k ≤ ⌊√(p-2)⌋ the values k² + 1 are distinct
modulo p. The exceptional values lie among the roots of X^(2^r) + 1,
so the second estimate is needed only when ⌊√(p-2)⌋ ≤ 3 · 2^r.
-/

namespace OMA.R_OeisA239957_conjecture_R1_H2_R1_H1_R1

open Finset Polynomial
open scoped Classical

private lemma value_lt {p k : ℕ} (hp : 2 ≤ p) (hk : k ≤ (p-2).sqrt) :
    k^2 + 1 < p := by
  have h := (Nat.mul_le_mul hk hk).trans (Nat.sqrt_le (p-2))
  rw [sq]
  omega

private lemma root_bound {p : ℕ} (hp : p.Prime) (d : ℕ) (hd : 0 < d) :
    ((Icc 1 (p-2).sqrt).filter fun k : ℕ =>
      ((k : ZMod p)^2 + 1) ^ d = -1).card ≤ d := by
  let : Fact p.Prime := ⟨hp⟩
  let S := (Icc 1 (p-2).sqrt).filter fun k : ℕ => ((k : ZMod p)^2 + 1) ^ d = -1
  let f (k : ℕ) : ZMod p := (k : ZMod p)^2 + 1
  have bound (k : ℕ) (hk : k ∈ S) : k^2 + 1 < p :=
    value_lt hp.two_le (mem_Icc.mp (mem_filter.mp hk).1).2
  have inj : Set.InjOn f ↑S := by
    intro x hx y hy he
    have eq : ((x^2 + 1 : ℕ) : ZMod p) = ((y^2 + 1 : ℕ) : ZMod p) := by
      push_cast
      exact he
    have hh := ((ZMod.natCast_eq_natCast_iff _ _ _).mp eq).eq_of_lt_of_lt
      (bound x hx) (bound y hy)
    nlinarith
  let P : (ZMod p)[X] := X ^ d + C 1
  have hP : P ≠ 0 := by
    intro he
    have h := congrArg (eval (0 : ZMod p)) he
    simp [P, hd.ne'] at h
  change S.card ≤ d
  rw [← card_image_of_injOn inj]
  refine (card_le_degree_of_subset_roots (p := P) ?_).trans
    (le_of_eq natDegree_X_pow_add_C)
  intro x hx
  change x ∈ S.image f at hx
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hx
  apply (mem_roots hP).mpr
  change eval (f k) P = 0
  simp only [P, eval_add, eval_X_pow, eval_C, f, (mem_filter.mp hk).2, neg_add_cancel]

private lemma exceptional {p q r : ℕ} (hp : p.Prime) (hq : q.Prime)
    (he : p = 2^(r+1)*q+1) (g : ZMod p) (h : ¬ IsSquare g)
    (hbad : orderOf g ≠ p-1) : g ^ (2^r : ℕ) = -1 := by
  let : Fact p.Prime := ⟨hp⟩
  have hg : g ≠ 0 := fun e => h (by rw [e]; exact ⟨0, by simp⟩)
  have hn := mt (ZMod.euler_criterion p hg).mpr h
  have size : p-1 = 2^(r+1)*q := by omega
  have half : p/2 = 2^r*q := by
    rw [pow_succ, mul_right_comm] at he
    omega
  rw [half, pow_mul] at hn
  have hd := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hg)
  rw [size] at hd hbad
  obtain ⟨a,b,ha,hb,hab⟩ := Nat.dvd_mul.mp hd
  obtain ⟨s,hs,rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp ha
  have hs' : s = r+1 := by
    by_contra hne
    apply hn
    rw [← pow_mul, ← orderOf_dvd_iff_pow_eq_one, ← hab]
    exact Nat.mul_dvd_mul (pow_dvd_pow _ (by omega)) hb
  subst s
  have hb' : b = 1 := ((Nat.dvd_prime hq).mp hb).resolve_right
    (fun e => hbad (by rw [← hab, e]))
  have hh : (g ^ (2^r : ℕ)) ^ 2 = 1 := by
    rw [← pow_mul, ← pow_succ, ← orderOf_dvd_iff_pow_eq_one, ← hab, hb', mul_one]
  exact (sq_eq_one_iff.mp hh).resolve_left (fun e => hn (by rw [e, one_pow]))

/-- At least a third of the short interval gives quadratic nonresidues. -/
def H1 : Prop :=
  ∀ p r q : ℕ, p.Prime → 17 ≤ p → q.Prime → Odd q → p = 2^(r+1)*q+1 →
    (p-2).sqrt ≤ 3 * ((Icc 1 (p-2).sqrt).filter fun k : ℕ =>
      ¬ IsSquare ((k : ZMod p)^2 + 1)).card

/-- In the range where the polynomial degree alone is too large, fewer than
a third of the values lie in the indicated coset of the roots of unity. -/
def H2 : Prop :=
  ∀ p r q : ℕ, p.Prime → 17 ≤ p → q.Prime → Odd q → p = 2^(r+1)*q+1 →
    (p-2).sqrt ≤ 3 * 2^r →
    3 * ((Icc 1 (p-2).sqrt).filter fun k : ℕ =>
      ((k : ZMod p)^2 + 1) ^ (2^r : ℕ) = -1).card < (p-2).sqrt

theorem main : H1 → H2 → OMA.R_OeisA239957_conjecture_R1_H2_R1.H1 := by
  intro lower upper p r q hp hq ho he hr hs _
  have hq3 : 3 ≤ q := by
    have := hq.two_le
    have := Nat.odd_iff.mp ho
    omega
  have h17 : 17 ≤ p := by
    by_cases hr0 : r = 0
    · have hs0 := hs hr0
      have he' : p = 2*q+1 := by simpa [hr0] using he
      have hodd := Nat.odd_iff.mp ho
      have hn : p ≠ 15 := fun h => (by decide : ¬ Nat.Prime 15) (h ▸ hp)
      omega
    · have h8 : 8 ≤ (2 : ℕ)^(r+1) :=
        Nat.pow_le_pow_right (by decide : 0 < 2) (show 3 ≤ r+1 by omega)
      have := Nat.mul_le_mul h8 hq3
      omega
  let S := (Icc 1 (p-2).sqrt).filter fun k : ℕ => ¬ IsSquare ((k : ZMod p)^2 + 1)
  let T := (Icc 1 (p-2).sqrt).filter fun k : ℕ =>
    ((k : ZMod p)^2 + 1) ^ (2^r : ℕ) = -1
  have hl : (p-2).sqrt ≤ 3 * S.card := lower p r q hp h17 hq ho he
  have hu : 3 * T.card < (p-2).sqrt := by
    by_cases h : (p-2).sqrt ≤ 3 * 2^r
    · exact upper p r q hp h17 hq ho he h
    · have : T.card ≤ 2^r := root_bound hp _ (by positivity)
      omega
  have hnot : ¬ S ⊆ T := fun h => by have := card_le_card h; omega
  obtain ⟨k,hk,ht⟩ := not_subset.mp hnot
  obtain ⟨hi,hn⟩ := mem_filter.mp hk
  refine ⟨(k : ℤ), ?_, ?_⟩
  · exact_mod_cast value_lt hp.two_le (mem_Icc.mp hi).2
  · push_cast
    by_contra hbad
    exact ht (mem_filter.mpr ⟨hi, exceptional hp hq he _ hn hbad⟩)

end OMA.R_OeisA239957_conjecture_R1_H2_R1_H1_R1
