import OMAReductions.R_Green58_green_58_R1
import Mathlib

/-!
# A stability estimate for the larger sieve

After trimming both sets to size M above M, a prime sum cannot vanish
modulo any prime up to M. The two residue supports, one reflected, are
therefore disjoint. Expanding the squares on the occupied classes gives
a joint error bound around the level 2M/p. The upper bound on collisions
comes from the product of distinct prime divisors of each difference.

The remaining assumptions separate a prime sum estimate, a one-set inverse
problem for this squared error, and a sum problem on quadratic images.
-/

namespace OMA.R_Green58_green_58_R1_H2_R1

noncomputable section

open Finset Filter
open scoped Pointwise

private def primesTo (M : ℕ) := (Icc 1 M).filter Nat.Prime

private def supp (S : Finset ℕ) (p : ℕ) := S.image (fun x : ℕ => (x : ZMod p))

private def mass (S : Finset ℕ) (p : ℕ) (r : ZMod p) : ℝ :=
  ((S.filter fun x : ℕ => (x : ZMod p) = r).card : ℝ)

private def errorAt (S : Finset ℕ) (p : ℕ) : ℝ :=
  ∑ r ∈ supp S p, (mass S p r - 2 * (S.card : ℝ) / p) ^ 2

private def errorSum (S : Finset ℕ) : ℝ :=
  ∑ p ∈ primesTo S.card, Real.log p * errorAt S p

private def quadraticImage (N : ℕ) (S : Finset ℕ) : Prop :=
  ∃ a b c : ℚ, a ≠ 0 ∧ ∀ x ∈ S, ∃ t : ℕ, t ≤ N ∧
    (x : ℚ) = a * (t : ℚ)^2 + b * t + c

private lemma log_pos' {p M : ℕ} (hp : p ∈ primesTo M) : 0 ≤ Real.log p :=
  Real.log_nonneg (by exact_mod_cast (mem_filter.mp hp).2.one_le)

private lemma pair_bound {N x y : ℕ} (hx : x ≤ N) (hy : y ≤ N)
    (hne : x ≠ y) (M : ℕ) :
    (∑ p ∈ primesTo M, if (x : ZMod p) = (y : ZMod p) then Real.log p else 0)
      ≤ Real.log N := by
  let D := max x y - min x y
  have hd : 0 < D := by unfold D; omega
  have hu : D ≤ N := by unfold D; omega
  let P := (primesTo M).filter fun p => (x : ZMod p) = (y : ZMod p)
  have hs : P ⊆ D.primeFactors := by
    intro p hp
    obtain ⟨hp, he⟩ := mem_filter.mp hp
    refine Nat.mem_primeFactors.mpr ⟨(mem_filter.mp hp).2, ?_, hd.ne'⟩
    have h := (ZMod.natCast_eq_natCast_iff x y p).mp he
    unfold D
    rcases le_total x y with hxy | hyx
    · rw [max_eq_right hxy, min_eq_left hxy]
      exact (Nat.modEq_iff_dvd' hxy).mp h
    · rw [max_eq_left hyx, min_eq_right hyx]
      exact (Nat.modEq_iff_dvd' hyx).mp h.symm
  have dvd : (∏ p ∈ P, p) ∣ D :=
    (prod_dvd_prod_of_subset P D.primeFactors (fun p => p) hs).trans
      (Nat.prod_primeFactors_dvd D)
  have pos : ∀ p ∈ P, 0 < (p : ℝ) := fun p hp => by
    exact_mod_cast (Nat.prime_of_mem_primeFactors (hs hp)).pos
  rw [← sum_filter, ← Real.log_prod (fun p hp => (pos p hp).ne')]
  apply Real.log_le_log (prod_pos pos)
  rw [← Nat.cast_prod]
  exact_mod_cast (Nat.le_of_dvd hd dvd).trans hu

private def energy (S : Finset ℕ) (p : ℕ) :=
  ∑ r ∈ supp S p, (mass S p r)^2

private lemma mass_sum (S : Finset ℕ) (p : ℕ) :
    ∑ r ∈ supp S p, mass S p r = (S.card : ℝ) := by
  have h : ∀ x ∈ S, (x : ZMod p) ∈ supp S p := fun x hx => mem_image_of_mem _ hx
  simpa [mass] using sum_fiberwise_of_maps_to h (fun _ => (1 : ℝ))

private lemma energy_eq (S : Finset ℕ) (p : ℕ) :
    energy S p = ∑ x ∈ S, ∑ y ∈ S, if (y : ZMod p) = (x : ZMod p) then (1 : ℝ) else 0 := by
  have h : ∀ x ∈ S, (x : ZMod p) ∈ supp S p := fun x hx => mem_image_of_mem _ hx
  simp only [sum_boole]
  change energy S p = ∑ x ∈ S, mass S p (x : ZMod p)
  rw [← sum_fiberwise_of_maps_to h]
  refine sum_congr rfl fun r _ => ?_
  rw [sum_congr rfl (g := fun _ => mass S p r) (fun x hx => by
    rw [(mem_filter.mp hx).2]), sum_const, nsmul_eq_mul, sq]
  rfl

private lemma collision_bound {N : ℕ} {S : Finset ℕ} (hs : S ⊆ Icc 1 N) :
    (∑ p ∈ primesTo S.card, Real.log p * energy S p) ≤
      (S.card : ℝ)^2 * Real.log N + S.card * ∑ p ∈ primesTo S.card, Real.log p := by
  let P := primesTo S.card
  have hxy (x : ℕ) (hx : x ∈ S) (y : ℕ) (hy : y ∈ S) :
      (∑ p ∈ P, if (y : ZMod p) = (x : ZMod p) then Real.log p else 0) ≤
        Real.log N + if y = x then ∑ p ∈ P, Real.log p else 0 := by
    have ax := mem_Icc.mp (hs hx)
    have ay := mem_Icc.mp (hs hy)
    by_cases h : y = x
    · subst y
      simpa using (show (0 : ℝ) ≤ Real.log N from
        Real.log_nonneg (by exact_mod_cast ax.1.trans ax.2))
    · rw [if_neg h, add_zero]
      exact pair_bound ay.2 ax.2 h S.card
  simp only [energy_eq, mul_sum, mul_ite, mul_one, mul_zero]
  rw [sum_comm]
  calc
    _ ≤ ∑ x ∈ S, ((S.card : ℝ) * Real.log N + ∑ p ∈ P, Real.log p) := by
      refine sum_le_sum fun x hx => ?_
      rw [sum_comm]
      simpa only [sum_add_distrib, sum_const, nsmul_eq_mul, sum_ite_eq', if_pos hx]
        using sum_le_sum (hxy x hx)
    _ = _ := by rw [sum_const, nsmul_eq_mul]; unfold P; rw [← mul_sum]; ring

private lemma expand_error (S : Finset ℕ) (p : ℕ) :
    errorAt S p = energy S p - 2 * (2 * (S.card : ℝ) / p) * S.card +
      (supp S p).card * (2 * (S.card : ℝ) / p)^2 := by
  unfold errorAt energy
  simp_rw [sub_sq, show ∀ r, 2 * mass S p r * (2 * (S.card : ℝ) / p) =
      2 * (2 * (S.card : ℝ) / p) * mass S p r by intro r; ring]
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, mass_sum, sum_const, nsmul_eq_mul]

private lemma joint {M p : ℕ} {A B : Finset ℕ}
    (ha : A.card = M) (hb : B.card = M) (hp : p.Prime)
    (sep : ∀ a ∈ A, ∀ b ∈ B, ¬ p ∣ a+b) :
    errorAt A p + errorAt B p + 4 * (M : ℝ)^2 / p ≤ energy A p + energy B p := by
  let : NeZero p := ⟨hp.ne_zero⟩
  have dis : Disjoint (supp A p) ((supp B p).image Neg.neg) := by
    rw [disjoint_left]
    intro r hr hs
    obtain ⟨a, hA, rfl⟩ := mem_image.mp hr
    obtain ⟨s, hs, he⟩ := mem_image.mp hs
    obtain ⟨b, hB, rfl⟩ := mem_image.mp hs
    apply sep a hA b hB
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, ← he, neg_add_cancel]
  have card := card_le_univ (supp A p ∪ (supp B p).image Neg.neg)
  rw [card_union_of_disjoint dis, card_image_of_injective _ neg_injective, ZMod.card] at card
  have hc : ((supp A p).card : ℝ) + (supp B p).card ≤ (p : ℝ) := by exact_mod_cast card
  have ht : (p : ℝ) * (2 * (M : ℝ) / p)^2 = 4 * (M : ℝ)^2 / p := by
    have h : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
    field_simp
    ring
  rw [expand_error, expand_error, ha, hb]
  have cross : 2 * (2 * (M : ℝ) / p) * M = 4 * (M : ℝ)^2 / p := by ring
  have bound := mul_le_mul_of_nonneg_right hc (sq_nonneg (2 * (M : ℝ) / p))
  rw [ht, add_mul] at bound
  rw [cross]
  linarith only [bound]

private lemma err_nonneg (S : Finset ℕ) : 0 ≤ errorSum S :=
  sum_nonneg fun _ hp => mul_nonneg (log_pos' hp) (sum_nonneg fun _ _ => sq_nonneg _)

private lemma stability {N M : ℕ} {A B : Finset ℕ}
    (ha : A.card = M) (hb : B.card = M) (hA : A ⊆ Icc 1 N) (hB : B ⊆ Icc 1 N)
    (sep : ∀ p ∈ primesTo M, ∀ a ∈ A, ∀ b ∈ B, ¬ p ∣ a+b)
    (lower : 19 / 20 * (M : ℝ)^2 * Real.log N ≤
      ∑ p ∈ primesTo M, Real.log p * (2 * (M : ℝ)^2 / p - M)) :
    errorSum A + errorSum B ≤ (M : ℝ)^2 * Real.log N / 10 := by
  have h := sum_le_sum (s := primesTo M) (fun p hp =>
    mul_le_mul_of_nonneg_left (joint ha hb (mem_filter.mp hp).2 (sep p hp)) (log_pos' hp))
  simp only [mul_add, sum_add_distrib] at h
  have a := collision_bound hA
  have b := collision_bound hB
  rw [ha] at a
  rw [hb] at b
  have he : (∑ p ∈ primesTo M, Real.log p * (4 * (M : ℝ)^2 / p)) =
      2 * (∑ p ∈ primesTo M, Real.log p * (2 * (M : ℝ)^2 / p - M)) +
      2 * M * ∑ p ∈ primesTo M, Real.log p := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun p _ => by ring
  unfold errorSum
  rw [ha, hb]
  linarith only [a, b, lower, h, he]

private lemma trim {M N : ℕ} {S : Finset ℕ} (h : S ⊆ Icc 1 N) (hm : 2*M ≤ S.card) :
    ∃ T ⊆ S, T.card = M ∧ ∀ x ∈ T, M < x := by
  have lower := le_card_sdiff (Icc 1 M) S
  rw [Nat.card_Icc] at lower
  obtain ⟨T, ht, hc⟩ := exists_subset_card_eq (show M ≤ (S \ Icc 1 M).card by omega)
  refine ⟨T, ht.trans sdiff_subset, hc, fun x hx => ?_⟩
  obtain ⟨hs, hn⟩ := mem_sdiff.mp (ht hx)
  exact lt_of_not_ge fun hle => hn (mem_Icc.mpr ⟨(mem_Icc.mp (h hs)).1, hle⟩)

/-- Weighted prime sum with the cost of the diagonal removed. -/
def H1 : Prop :=
  ∀ᶠ N : ℕ in atTop, ∀ M : ℕ, N^49 ≤ (2*M+1)^100 → M ≤ N →
    19 / 20 * (M : ℝ)^2 * Real.log N ≤
      ∑ p ∈ primesTo M, Real.log p * (2 * (M : ℝ)^2 / p - M)

/-- An inverse sieve statement involving only one set and its residue counts. -/
def H2 : Prop :=
  ∀ᶠ N : ℕ in atTop, ∀ S : Finset ℕ, S ⊆ Icc 1 N →
    N^49 ≤ (2*S.card+1)^100 →
    errorSum S ≤ (S.card : ℝ)^2 * Real.log N / 10 →
    ∃ T ⊆ S, S.card^9 ≤ T.card^10 ∧ quadraticImage N T

/-- The sum problem restricted to two subsets of quadratic images. -/
def H3 : Prop :=
  ∀ᶠ N : ℕ in atTop, ∀ M : ℕ, N^49 ≤ (2*M+1)^100 →
    ∀ U V : Finset ℕ, U ⊆ Icc 1 N → V ⊆ Icc 1 N →
    M^9 ≤ U.card^10 → M^9 ≤ V.card^10 →
    quadraticImage N U → quadraticImage N V →
    ∃ u ∈ U, ∃ v ∈ V, (u+v).Composite

theorem main : H1 → H2 → H3 → OMA.R_Green58_green_58_R1.H2 := by
  intro primeSum inverse quad
  unfold H1 at primeSum
  unfold H2 at inverse
  unfold H3 at quad
  filter_upwards [primeSum, inverse, quad] with N hl hi hq A hA B hB hna hnb
  let M := min A.card B.card / 2
  have hn : N^49 ≤ (2*M+1)^100 := by
    rcases le_total A.card B.card with h | h
    · exact hna.trans (Nat.pow_le_pow_left (by unfold M; omega) 100)
    · exact hnb.trans (Nat.pow_le_pow_left (by unfold M; omega) 100)
  obtain ⟨X, hx, cx, lx⟩ := trim hA (show 2*M ≤ A.card by unfold M; omega)
  obtain ⟨Y, hy, cy, _⟩ := trim hB (show 2*M ≤ B.card by unfold M; omega)
  have sx := hx.trans hA
  have sy := hy.trans hB
  have mn : M ≤ N := by
    have h := card_le_card sx
    rw [cx, Nat.card_Icc] at h
    omega
  by_contra none
  have sep : ∀ p ∈ primesTo M, ∀ x ∈ X, ∀ y ∈ Y, ¬ p ∣ x+y := by
    intro p hp x hxx y hyy hd
    obtain ⟨hpM, hpp⟩ := mem_filter.mp hp
    have lo := hpp.one_lt
    have up := (mem_Icc.mp hpM).2
    have lt := lx x hxx
    apply none
    refine ⟨x+y, mem_add.mpr ⟨x, hx hxx, y, hy hyy, rfl⟩, by omega, ?_⟩
    intro pr
    rcases pr.eq_one_or_self_of_dvd p hd with he | he <;> omega
  have bound := stability cx cy sx sy sep (hl M hn mn)
  have ex : errorSum X ≤ (M : ℝ)^2 * Real.log N / 10 :=
    (le_add_of_nonneg_right (err_nonneg Y)).trans bound
  have ey : errorSum Y ≤ (M : ℝ)^2 * Real.log N / 10 :=
    (le_add_of_nonneg_left (err_nonneg X)).trans bound
  obtain ⟨U, hu, cu, qu⟩ := hi X sx (by rw [cx]; exact hn) (by rw [cx]; exact ex)
  obtain ⟨V, hv, cv, qv⟩ := hi Y sy (by rw [cy]; exact hn) (by rw [cy]; exact ey)
  rw [cx] at cu
  rw [cy] at cv
  obtain ⟨u, hU, v, hV, hc⟩ := hq M hn U V (hu.trans sx) (hv.trans sy) cu cv qu qv
  exact none ⟨u+v, mem_add.mpr ⟨u, hx (hu hU), v, hy (hv hV), rfl⟩, hc⟩

end

end OMA.R_Green58_green_58_R1_H2_R1
