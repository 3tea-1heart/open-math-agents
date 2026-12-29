import OMAReductions.R_oeis_a205510_R2
import Mathlib

-- Reduction oeis-a205510.R2.H1.R1 of step oeis-a205510.R2.H1
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a205510_R2_H1_R1

/-!
Two sufficient sieve estimates for the pair 4m+1 and 4m+3.

Write p = 4m+1, q = p+2, and X = 4N+3. Take the primes p
with m < N for which q has no prime divisor at most X^(1/5).
In this sifted set S, let A(d) count the primes p for which
d divides p+2.

H1 asks for an unbounded surplus of 4 times the size of S
over a weighted first moment of A(d) and A(d²) for prime
d at most the square root of X. H2 asks for a one-sided
upper bound on the sum of 5 times the Möbius function of q
minus one on S. Both estimates remain conjectural.

For squarefree q with at least three prime factors, summing
the positive parts of 1 - 2 log d / log X over its divisors
d that are prime gives at least 1. This follows by adding
the logarithms before discarding the negative terms.
If q has a repeated prime factor, the square correction
alone accounts for it. If q has Möbius value 1, no penalty
is needed. Consequently the difference of the two scores
is at most ten times the number of actual prime pairs.
-/

open Finset
open ArithmeticFunction
def H1 : Prop := by
  classical
  let S (N : ℕ) := (range N).filter fun m => (4*m+1).Prime ∧
    ∀ r : ℕ, r.Prime → r^5 ≤ 4*N+3 → ¬ r ∣ 4*m+3
  let D (N : ℕ) := (range (4*N+4)).filter fun d => d.Prime ∧ d^2 ≤ 4*N+3
  let A (N d : ℕ) := ((S N).filter (fun m => d ∣ 4*m+3)).card
  exact ∀ C : ℝ, ∃ N : ℕ,
    C < 4 * ((S N).card:ℝ) -
      10 * (∑ d ∈ D N, (A N d:ℝ) * max 0 (1 - 2 * Real.log d / Real.log (4*N+3:ℕ))) -
      5 * (∑ d ∈ D N, (A N (d*d):ℝ))

def H2 : Prop := by
  classical
  let S (N : ℕ) := (range N).filter fun m => (4*m+1).Prime ∧
    ∀ r : ℕ, r.Prime → r^5 ≤ 4*N+3 → ¬ r ∣ 4*m+3
  exact ∃ B : ℤ, ∀ N : ℕ,
    5 * (∑ m ∈ S N, moebius (4*m+3)) - ((S N).card:ℤ) ≤ B

lemma cost_lower (x : ℝ) (l : List ℕ) (h : l.prod ≠ 0) :
    (l.length:ℝ) - 2 * Real.log l.prod / x ≤
      (l.map (fun d : ℕ => max 0 (1 - 2 * Real.log d / x))).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.prod_cons] at h
    obtain ⟨ha,hl⟩ := mul_ne_zero_iff.mp h
    rw [List.map_cons,List.sum_cons,List.length_cons,List.prod_cons,Nat.cast_mul,
      Nat.cast_succ,Real.log_mul (by exact_mod_cast ha) (by exact_mod_cast hl)]
    apply le_trans _ (add_le_add (le_max_right _ _) (ih hl))
    exact le_of_eq (by ring)

lemma one_factor {q : ℕ} (hq : 1 < q) (h : q.primeFactorsList.length = 1) :
    Nat.Prime q := by
  obtain ⟨d,hd⟩ := List.length_eq_one_iff.mp h
  have hp := Nat.prod_primeFactorsList (show q ≠ 0 by omega)
  have hz : d.Prime := Nat.prime_of_mem_primeFactorsList (n:=q) (by simp [hd])
  simp [hd] at hp
  rwa [← hp]

lemma majorant_three {q X : ℕ} (hq : 1 < q) (hX : q ≤ X)
    (hs : Squarefree q) (h3 : 3 ≤ q.primeFactorsList.length)
    (D : Finset ℕ) (hD : ∀ d : ℕ, d.Prime → d^2 ≤ X → d ∈ D) :
    1 ≤ ∑ d ∈ D, (if d ∣ q then max 0 (1 - 2 * Real.log d / Real.log X) else (0:ℝ)) := by
  have hp : (1:ℝ) < q := by exact_mod_cast hq
  have he : (q:ℝ) ≤ X := by exact_mod_cast hX
  have hx := Real.log_pos (hp.trans_le he)
  have hg := Real.log_le_log (by linarith : (0:ℝ)<q) he
  have hz : 2*Real.log q / Real.log X ≤ 2 := (div_le_iff₀ hx).mpr (by linarith)
  have hd : (3:ℝ) ≤ q.primeFactorsList.length := by exact_mod_cast h3
  have hq0 : q ≠ 0 := by omega
  have hprod := Nat.prod_primeFactorsList hq0
  have hc := cost_lower (Real.log X) q.primeFactorsList (by rw [hprod]; exact hq0)
  rw [hprod, ← List.sum_toFinset _ ((Nat.squarefree_iff_nodup_primeFactorsList hq0).mp hs)] at hc
  refine le_trans (by linarith : (1:ℝ) ≤ (q.primeFactorsList.length:ℝ) -
      2 * Real.log q / Real.log X) (hc.trans ?_)
  let T := q.primeFactorsList.toFinset
  have hsub : T ∩ D ⊆ T := inter_subset_left
  rw [← sum_subset hsub]
  · calc
      _ = ∑ d ∈ T ∩ D, (if d ∣ q then max 0 (1 - 2 * Real.log d / Real.log X) else (0:ℝ)) := by
        apply sum_congr rfl
        intro d hd'
        have hmem := List.mem_toFinset.mp (mem_inter.mp hd').1
        rw [if_pos ((Nat.mem_primeFactorsList hq0).mp hmem).2]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg inter_subset_right fun i _ _ => by
        split <;> positivity
  · intro d hd' hnot
    have hpr := Nat.prime_of_mem_primeFactorsList (List.mem_toFinset.mp hd')
    have hh : X < d^2 :=
      lt_of_not_ge fun h => hnot (mem_inter.mpr ⟨hd',hD d hpr h⟩)
    have hr : (X:ℝ) ≤ (d:ℝ)^2 := by exact_mod_cast hh.le
    have hl := Real.log_le_log (by linarith : (0:ℝ)<X) hr
    rw [Real.log_pow] at hl
    push_cast at hl
    exact max_eq_left (sub_nonpos.mpr ((one_le_div hx).mpr hl))

lemma mark_point {q X : ℕ} (hq : 1 < q) (hX : q ≤ X)
    (D : Finset ℕ) (hD : ∀ d : ℕ, d.Prime → d^2 ≤ X → d ∈ D) :
    1 - (moebius q : ℝ) ≤
      2 * (∑ d ∈ D, if d ∣ q then max 0 (1 - 2 * Real.log d / Real.log X) else (0:ℝ)) +
      (∑ d ∈ D, if d*d ∣ q then (1:ℝ) else 0) +
      (if q.Prime then 2 else 0) := by
  have ha : 0 ≤ ∑ d ∈ D, if d ∣ q then max 0 (1 - 2 * Real.log d / Real.log X) else (0:ℝ) :=
    sum_nonneg fun _ _ => by split <;> positivity
  have hb : 0 ≤ ∑ d ∈ D, if d*d ∣ q then (1:ℝ) else 0 :=
    sum_nonneg fun _ _ => by split <;> positivity
  by_cases hs : Squarefree q
  · rw [moebius_apply_of_squarefree hs]
    change 1 - (((-1:ℤ)^q.primeFactorsList.length:ℤ):ℝ) ≤ _
    push_cast
    rcases Nat.even_or_odd q.primeFactorsList.length with he|ho
    · rw [he.neg_one_pow]
      split <;> linarith
    · rw [ho.neg_one_pow]
      split
      · linarith
      · rename_i hnp
        have hne : q.primeFactorsList.length ≠ 1 := fun h => hnp (one_factor hq h)
        obtain ⟨k,hk⟩ := ho
        have hh := majorant_three hq hX hs (by omega) D hD
        linarith
  · rw [moebius_eq_zero_of_not_squarefree hs, Int.cast_zero]
    rw [Nat.squarefree_iff_prime_squarefree] at hs
    push Not at hs
    obtain ⟨d,hd,hdiv⟩ := hs
    have hh := (Nat.le_of_dvd (by omega : 0 < q) hdiv).trans hX
    have hm := hD d hd (by simpa only [sq] using hh)
    have h1 := Finset.single_le_sum (f:=fun r => if r*r ∣ q then (1:ℝ) else 0)
      (fun _ (_ : _ ∈ D) => by split <;> norm_num) hm
    rw [if_pos hdiv] at h1
    split <;> linarith

lemma exchange (X : ℕ) (S D : Finset ℕ) (hS : ∀ m ∈ S, 4*m+3 ≤ X)
    (hD : ∀ d : ℕ, d.Prime → d^2 ≤ X → d ∈ D) :
    (S.card:ℝ) - (∑ m ∈ S, (moebius (4*m+3) : ℝ)) ≤
      2 * (∑ d ∈ D, (((S.filter fun m => d ∣ 4*m+3).card:ℝ) *
        max 0 (1 - 2 * Real.log d / Real.log X))) +
      (∑ d ∈ D, ((S.filter fun m => d*d ∣ 4*m+3).card:ℝ)) +
      2 * (((S.filter fun m => (4*m+3).Prime).card):ℝ) := by
  have h := sum_le_sum (s:=S) fun m hm =>
    mark_point (q:=4*m+3) (by omega) (hS m hm) D hD
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one, sum_add_distrib,
    sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm, Finset.sum_comm (s:=S) (t:=D)] at h
  simp_rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one] at h
  rw [mul_comm 2 (((S.filter fun m => (4*m+3).Prime).card):ℝ)]
  exact h

theorem main : H1 → H2 → OMA.R_oeis_a205510_R2.H1 := by
  classical
  intro hu hb
  change {m : ℕ | (4*m+1).Prime ∧ (4*m+3).Prime}.Infinite
  intro h
  let S (N : ℕ) := (range N).filter fun m => (4*m+1).Prime ∧
    ∀ r : ℕ, r.Prime → r^5 ≤ 4*N+3 → ¬ r ∣ 4*m+3
  let D (N : ℕ) := (range (4*N+4)).filter fun d => d.Prime ∧ d^2 ≤ 4*N+3
  let A (N d : ℕ) := ((S N).filter (fun m => d ∣ 4*m+3)).card
  obtain ⟨B,hB⟩ := hb
  obtain ⟨N,hN⟩ := hu ((B:ℝ) + 10 * h.toFinset.card)
  have hs : ∀ m ∈ S N, 4*m+3 ≤ 4*N+3 := by
    intro m hm
    have hl := mem_range.mp (mem_filter.mp hm).1
    omega
  have hd : ∀ d : ℕ, d.Prime → d^2 ≤ 4*N+3 → d ∈ D N := by
    intro d hp he
    exact mem_filter.mpr ⟨mem_range.mpr (by nlinarith [hp.two_le]),hp,he⟩
  have hbnd := exchange (4*N+3) (S N) (D N) hs hd
  have ht : ((S N).filter (fun m => (4*m+3).Prime)).card ≤ h.toFinset.card := by
    apply card_le_card
    intro m hm
    obtain ⟨hm,hq⟩ := mem_filter.mp hm
    exact h.mem_toFinset.mpr ⟨(mem_filter.mp hm).2.1,hq⟩
  have ht' : (((S N).filter (fun m => (4*m+3).Prime)).card:ℝ) ≤ h.toFinset.card :=
    Nat.cast_le.mpr ht
  have hb' : 5 * (∑ m ∈ S N, (moebius (4*m+3):ℝ)) - ((S N).card:ℝ) ≤ B := by
    exact_mod_cast hB N
  change (B:ℝ) + 10 * h.toFinset.card < 4 * ((S N).card:ℝ) -
    10 * (∑ d ∈ D N, (A N d:ℝ) * max 0 (1 - 2 * Real.log d / Real.log (4*N+3:ℕ))) -
    5 * (∑ d ∈ D N, (A N (d*d):ℝ)) at hN
  unfold A at hN
  linarith only [hN,ht',hb',hbnd]

end OMA.R_oeis_a205510_R2_H1_R1
