import OMAReductions.R_mo_243771_R1_H2_R1
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

-- Reduction mo-243771.R1.H2.R1.H1.R2 of step mo-243771.R1.H2.R1.H1
-- Credit: @winsid96
-- Source: https://mathoverflow.net/questions/243771

/-!
For a prime modulus p, a set U of residues, and any W > 0, the number N
of indices m < p with m! mod p in U satisfies

    W N ≤ (p + W) |U| + (W³ - W)/6.

For a gap t the equal pairs are roots of a monic polynomial of degree t.
Each costs at most W-t endpoints, summed over all starting indices and
all residues together. Apply this to the higher odd powers of primes.
It suffices to count visits to odd powers including exponent one.
The finite range is separated for a short search at either endpoint.
-/

namespace OMA.R_mo_243771_R1_H2_R1_H1_R2

open Finset
section

open Polynomial

/-- All equal factorial pairs at one fixed forward distance, with starting
index in A. The endpoint need not belong to A. -/
theorem card_repeats {p : ℕ} (hp : p.Prime) (A : Finset ℕ)
    (ha : ∀ m ∈ A, m < p) (t : ℕ) :
    (A.filter fun m => 0 < t ∧ m.factorial % p = (m + t).factorial % p).card ≤ t := by
  classical
  by_cases ht : 0 < t
  · let _ : Fact p.Prime := ⟨hp⟩
    let F : (ZMod p)[X] := (∏ i ∈ range t, (X + C ((1 : ZMod p) + i))) - C 1
    have deg : F.natDegree = t := by
      unfold F
      rw [natDegree_sub_C, natDegree_prod_of_monic (range t)
        (fun i => X + C ((1 : ZMod p) + (i : ℕ))) (fun _ _ => monic_X_add_C _)]
      simp only [natDegree_X_add_C, sum_const, card_range, smul_eq_mul, mul_one]
    have nz : F ≠ 0 := by
      intro h
      rw [h, natDegree_zero] at deg
      omega
    have root : ∀ m ∈
        (A.filter fun m => 0 < t ∧ m.factorial % p = (m + t).factorial % p),
        (m : ZMod p) ∈ F.roots.toFinset := by
      intro m hm
      obtain ⟨hm', _, he⟩ := mem_filter.mp hm
      have h0 : (m.factorial : ZMod p) ≠ 0 := by
        rw [Ne, ZMod.natCast_eq_zero_iff, hp.dvd_factorial]
        exact not_le.mpr (ha m hm')
      have eq := congrArg (fun n : ℕ => (n : ZMod p)) he
      simp only [ZMod.natCast_mod] at eq
      have heval : ((m + 1).ascFactorial t : ZMod p) = 1 := by
        apply mul_left_cancel₀ h0
        rw [← Nat.cast_mul, Nat.factorial_mul_ascFactorial, mul_one, eq]
      rw [Multiset.mem_toFinset, mem_roots nz, IsRoot.def]
      unfold F
      rw [eval_sub, eval_prod, eval_C, sub_eq_zero]
      rw [Nat.ascFactorial_eq_prod_range, Nat.cast_prod] at heval
      simpa only [eval_add, eval_X, eval_C, Nat.cast_add, Nat.cast_one, add_assoc] using heval
    refine le_trans (card_le_card_of_injOn (fun n : ℕ => (n : ZMod p)) root ?_) ?_
    · intro i hi j hj h
      have hval := congrArg ZMod.val h
      simpa only [ZMod.val_natCast_of_lt (ha i (mem_filter.mp hi).1),
        ZMod.val_natCast_of_lt (ha j (mem_filter.mp hj).1)] using hval
    · exact (Multiset.toFinset_card_le _).trans ((card_roots' F).trans_eq deg)
  · simp [ht]

end

section

/-- Total cost of overlapping equal pairs under the degree bound. -/
theorem overlap_sum (W : ℕ) :
    6 * (∑ t ∈ range W, t * (W - t)) + W = W ^ 3 := by
  induction W with
  | zero => simp
  | succ W ih =>
    have hstep : (∑ t ∈ range (W + 1), t * (W + 1 - t)) =
        (∑ t ∈ range W, t * (W - t)) + (∑ t ∈ range W, t) + W := by
      rw [sum_range_succ, ← sum_add_distrib]
      congr 1
      · refine sum_congr rfl fun t ht => ?_
        have h := mem_range.mp ht
        rw [show W + 1 - t = W - t + 1 by omega, mul_add, mul_one]
      · simp
    rw [hstep]
    have hsum := sum_range_id_mul_two W
    have hh : W * (W - 1) + W = W * W := by
      cases W with
      | zero => simp
      | succ w => simp only [Nat.add_sub_cancel]; ring
    nlinarith only [ih, hsum, hh]

/-- (m,i) is discarded if another copy of m! mod p occurs by m+i. -/
theorem discarded_le {p : ℕ} (hp : p.Prime) (W : ℕ) (A : Finset ℕ)
    (ha : ∀ m ∈ A, m < p) :
    ((range W).biUnion fun t =>
      (A.filter fun m => 0 < t ∧ m.factorial % p = (m + t).factorial % p) ×ˢ Ico t W).card ≤ ∑ t ∈ range W, t * (W - t) := by
  refine card_biUnion_le.trans (sum_le_sum fun t _ => ?_)
  rw [card_product, Nat.card_Ico]
  exact Nat.mul_le_mul_right _ (card_repeats hp A ha t)

theorem discard_earlier {p W : ℕ} {A : Finset ℕ} {m n i j : ℕ}
    (hm : m ∈ A) (hi : i < W) (hlt : m < n)
    (he : m + i = n + j) (hr : m.factorial % p = n.factorial % p) :
    (m, i) ∈ ((range W).biUnion fun t =>
      (A.filter fun m => 0 < t ∧ m.factorial % p = (m + t).factorial % p) ×ˢ Ico t W) := by
  refine mem_biUnion.mpr ⟨n - m, mem_range.mpr (by omega),
    mem_product.mpr ⟨mem_filter.mpr ⟨hm, by omega, ?_⟩, mem_Ico.mpr ⟨by omega, hi⟩⟩⟩
  rwa [Nat.add_sub_of_le hlt.le]

/-- Uniform visit bound for any set U of factorial residues.
For each index m count all W endpoints m+i with 0 ≤ i < W,
retaining only the last occurrence of the residue for each endpoint. -/
theorem factorial_visits_le {p : ℕ} (hp : p.Prime) (W : ℕ) (A U : Finset ℕ)
    (ha : ∀ m ∈ A, m < p ∧ m.factorial % p ∈ U) :
    6 * W * A.card + W ≤ 6 * (p + W) * U.card + W ^ 3 := by
  let D := ((range W).biUnion fun t =>
      (A.filter fun m => 0 < t ∧ m.factorial % p = (m + t).factorial % p) ×ˢ Ico t W)
  have keep : ((A ×ˢ range W) \ D).card ≤ ((range (p + W)) ×ˢ U).card := by
    apply card_le_card_of_injOn (fun x : ℕ × ℕ => (x.1 + x.2, x.1.factorial % p))
    · rintro ⟨m, i⟩ hx
      obtain ⟨hm, hi⟩ := mem_product.mp (mem_sdiff.mp hx).1
      exact mem_product.mpr ⟨mem_range.mpr (Nat.add_lt_add (ha m hm).1 (mem_range.mp hi)),
        (ha m hm).2⟩
    · rintro ⟨m, i⟩ hx ⟨n, j⟩ hy he
      simp only [Finset.mem_coe, mem_sdiff, mem_product, mem_range] at hx hy
      obtain ⟨hs, hr⟩ := Prod.mk.inj he
      rcases lt_trichotomy m n with h|h|h
      · exact (hx.2 (discard_earlier hx.1.1 hx.1.2 h hs hr)).elim
      · exact Prod.ext h (show i = j by omega)
      · exact (hy.2 (discard_earlier hy.1.1 hy.1.2 h hs.symm hr.symm)).elim
  have h := (card_le_card_sdiff_add_card (s := A ×ˢ range W) (t := D)).trans
    (Nat.add_le_add keep (discarded_le hp W A fun m hm => (ha m hm).1))
  rw [card_product, card_range, card_product, card_range] at h
  nlinarith only [h, overlap_sum W]

end

section

open scoped Classical

theorem higher_of_visit {p m : ℕ} (hp : p.Prime)
    (hm : m ∈
      ((Ico 3 p).filter fun m => ∃ q e : ℕ, q.Prime ∧ Odd e ∧ q ^ e = m.factorial % p) \
      ((Ico 3 p).filter fun m => (m.factorial % p).Prime)) :
    m < p ∧ m.factorial % p ∈
      ((range p).filter fun r => ∃ q e : ℕ, q.Prime ∧ Odd e ∧ 3 ≤ e ∧ q ^ e = r) := by
  obtain ⟨ho, hn⟩ := mem_sdiff.mp hm
  obtain ⟨hb, q, e, hq, he, hr⟩ := mem_filter.mp ho
  refine ⟨(mem_Ico.mp hb).2, mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hp.pos),
    q, e, hq, he, ?_, hr⟩⟩
  by_contra h
  obtain ⟨k, hk⟩ := he
  have heq : e = 1 := by omega
  rw [heq, pow_one] at hr
  exact hn (mem_filter.mpr ⟨hb, hr ▸ hq⟩)

/-- Subtracting the possible contribution of higher powers gives a
lower bound for the number of prime visits, for every prime modulus. -/
theorem prime_visits_bound {p : ℕ} (hp : p.Prime) (W : ℕ) :
    let A := ((Ico 3 p).filter fun m => ∃ q e : ℕ, q.Prime ∧ Odd e ∧ q ^ e = m.factorial % p)
    let U := ((range p).filter fun r => ∃ q e : ℕ, q.Prime ∧ Odd e ∧ 3 ≤ e ∧ q ^ e = r)
    let B := ((Ico 3 p).filter fun m => (m.factorial % p).Prime)
    6 * W * A.card + W ≤ 6 * W * B.card + 6 * (p + W) * U.card + W ^ 3 := by
  intro A U B
  have h := factorial_visits_le hp W (A \ B) U
    (fun _ hm => higher_of_visit hp hm)
  have hc := Nat.mul_le_mul_left (6 * W)
    (card_le_card_sdiff_add_card (s := A) (t := B))
  nlinarith only [h, hc]

end

open scoped Classical

/-- Finite short-offset certificate. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 5 < p → p % 4 = 3 → p < 2 ^ 28 →
    ∃ m : ℕ, 2 < m ∧ m < p ∧ (m ≤ 182 ∨ p - 1 - m ≤ 182) ∧ (m.factorial % p).Prime

/-- A counts indices, U counts distinct higher powers. One may choose W
near the cube root of 3 p |U|. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → p % 4 = 3 → 2 ^ 28 ≤ p →
    let A := ((Ico 3 p).filter fun m => ∃ q e : ℕ, q.Prime ∧ Odd e ∧ q ^ e = m.factorial % p)
    let U := ((range p).filter fun r => ∃ q e : ℕ, q.Prime ∧ Odd e ∧ 3 ≤ e ∧ q ^ e = r)
    ∃ W : ℕ, 6 * (p + W) * U.card + W ^ 3 < 6 * W * A.card + W

theorem main : H1 → H2 → OMA.R_mo_243771_R1_H2_R1.H1 := by
  intro hs hl p hp h5 h4
  have goal : ∃ m : ℕ, 2 < m ∧ m < p ∧ (m.factorial % p).Prime := by
    rcases lt_or_ge p (2 ^ 28) with h|h
    · obtain ⟨m, hm, hmp, _, hq⟩ := hs p hp h5 h4 h
      exact ⟨m, hm, hmp, hq⟩
    · obtain ⟨W, hw⟩ := hl p hp h4 h
      let B := ((Ico 3 p).filter fun m => (m.factorial % p).Prime)
      have hpos : 0 < B.card := by
        by_contra hn
        have hb : B.card = 0 := by omega
        have hbound := prime_visits_bound hp W
        dsimp only at hbound
        unfold B at hb
        rw [hb, mul_zero, zero_add] at hbound
        exact hw.not_ge hbound
      obtain ⟨m, hm⟩ := card_pos.mp hpos
      obtain ⟨hi, hq⟩ := mem_filter.mp hm
      exact ⟨m, (mem_Ico.mp hi).1, (mem_Ico.mp hi).2, hq⟩
  obtain ⟨m, hm, hmp, hq⟩ := goal
  exact ⟨_, m, hq, Nat.mod_lt _ hp.pos, hm, hmp, Nat.mod_mod _ _⟩

end OMA.R_mo_243771_R1_H2_R1_H1_R2
