import OMAReductions.R_oeis_a100351_R1_H1_R1_H1_R1

-- Reduction oeis-a100351.R1.H1.R1.H1.R1.H2.R1 of step oeis-a100351.R1.H1.R1.H1.R1.H2
-- Credit: @GTXFerrari
-- Source: https://oeis.org/A100351

/-!
# Incidence bounds for patterns of semiprime differences

At scale r use the 4r shifts with exponents 2 through 4r+1. Count
r-subsets of successful shifts, separately for the two residue classes
of both prime factors modulo four. The hypotheses on the totals over
the entire interval are conjectural. Neither tests all shifts together.

For any qualifying center congruent to one modulo four, one class
covers at least 2r shifts. Even a single such center therefore costs
at least the central binomial coefficient. The proof gives a counting
inequality before using the conjectural estimates.
-/

namespace OMA.R_oeis_a100351_R1_H1_R1_H1_R1_H2_R1

open Finset OMA.S_oeis_a100351
open scoped Classical

/-- Count each r-subset of successful shifts of type 1 once at its center. -/
def H1 : Prop :=
  ∃ R : ℕ, ∀ r : ℕ, R ≤ r →
    (∑ n ∈ Ico (2^(4*r+2)) (2^(4*(r+1)+2) : ℕ),
      ((range (4*r)).filter fun k => ∃ p q : ℕ, p.Prime ∧ q.Prime ∧
        p % 4 = 1 ∧ q % 4 = 1 ∧ n = 2^(k+2) + p*q).card.choose r) ≤ 3^r

/-- Count each r-subset of successful shifts of type 3 once at its center. -/
def H2 : Prop :=
  ∃ R : ℕ, ∀ r : ℕ, R ≤ r →
    (∑ n ∈ Ico (2^(4*r+2)) (2^(4*(r+1)+2) : ℕ),
      ((range (4*r)).filter fun k => ∃ p q : ℕ, p.Prime ∧ q.Prime ∧
        p % 4 = 3 ∧ q % 4 = 3 ∧ n = 2^(k+2) + p*q).card.choose r) ≤ 3^r

lemma pair_residues (p q : ℕ) (h : p*q % 4 = 1) :
    (p%4=1 ∧ q%4=1) ∨ (p%4=3 ∧ q%4=3) := by
  rw [Nat.mul_mod] at h
  have hp : p%4 < 4 := Nat.mod_lt _ (by decide)
  have hq : q%4 < 4 := Nat.mod_lt _ (by decide)
  generalize p % 4 = a at *
  generalize q % 4 = b at *
  interval_cases a <;> interval_cases b <;> norm_num at *

lemma patterns (r : ℕ) (hr : 9 ≤ r) : 2 * 3^r < r.centralBinom := by
  induction r, hr using Nat.le_induction with
  | base => norm_num [Nat.centralBinom, Nat.choose]
  | succ r hr ih =>
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le (r+1))
    rw [Nat.succ_mul_centralBinom_succ]
    calc
      (r+1) * (2 * 3^(r+1)) = ((r+1)*3) * (2*3^r) := by ring
      _ < ((r+1)*3) * r.centralBinom := Nat.mul_lt_mul_of_pos_left ih (by omega)
      _ ≤ 2*(2*r+1) * r.centralBinom := Nat.mul_le_mul_right _ (by omega)

lemma cover_cost {r : ℕ} {s t : Finset ℕ} (hc : range (4*r) ⊆ s ∪ t) :
    r.centralBinom ≤ s.card.choose r + t.card.choose r := by
  have h := (card_le_card hc).trans (card_union_le s t)
  rw [card_range] at h
  rw [Nat.centralBinom_eq_two_mul_choose]
  rcases (show 2*r ≤ s.card ∨ 2*r ≤ t.card by omega) with hs | ht
  · exact (Nat.choose_le_choose r hs).trans (Nat.le_add_right _ _)
  · exact (Nat.choose_le_choose r ht).trans (Nat.le_add_left _ _)

/-- A quantitative bound for any set of centers, with no disjointness assumption. -/
lemma count_centers {r : ℕ} {s w : Finset ℕ} (f g : ℕ → Finset ℕ) (hw : w ⊆ s)
    (hc : ∀ n ∈ w, range (4*r) ⊆ f n ∪ g n) :
    w.card * r.centralBinom ≤
      (∑ n ∈ s, (f n).card.choose r) + ∑ n ∈ s, (g n).card.choose r := by
  rw [← Finset.sum_add_distrib]
  calc
    _ = ∑ _n ∈ w, r.centralBinom := by simp
    _ ≤ ∑ n ∈ w, ((f n).card.choose r + (g n).card.choose r) :=
      Finset.sum_le_sum fun n hn => cover_cost (hc n hn)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hw (fun _ _ _ => Nat.zero_le _)

lemma classify {n k : ℕ} (h4 : n % 4 = 1) (hk : 2^(k+2) < n)
    (hs : IsSemiprime (n - 2^(k+2))) :
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p%4=1 ∧ q%4=1 ∧ n = 2^(k+2) + p*q) ∨
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p%4=3 ∧ q%4=3 ∧ n = 2^(k+2) + p*q) := by
  obtain ⟨p, q, hp, hq, h⟩ := hs
  have he : n = 2^(k+2) + p*q := by omega
  have hm : 2^(k+2) % 4 = 0 := by rw [pow_add]; exact Nat.mul_mod_left _ _
  rw [he, Nat.add_mod, hm, zero_add, Nat.mod_mod] at h4
  rcases pair_residues p q h4 with h1 | h3
  · exact Or.inl ⟨p, q, hp, hq, h1.1, h1.2, he⟩
  · exact Or.inr ⟨p, q, hp, hq, h3.1, h3.2, he⟩

lemma shell {n R : ℕ} (hn : 2^(4*R+2) ≤ n) :
    ∃ r : ℕ, R ≤ r ∧ n ∈ Ico (2^(4*r+2)) (2^(4*(r+1)+2)) := by
  have hn0 : n ≠ 0 := ne_of_gt (lt_of_lt_of_le (by positivity) hn)
  have hl := (Nat.le_log_iff_pow_le (by decide : 1 < 2) hn0).mpr hn
  let r := (Nat.log 2 n - 2) / 4
  refine ⟨r, by dsimp [r]; omega, mem_Ico.mpr ⟨?_, ?_⟩⟩
  · apply (Nat.le_log_iff_pow_le (by decide : 1 < 2) hn0).mp
    dsimp [r]
    omega
  · exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).trans_le
      (Nat.pow_le_pow_right (by decide) (by dsimp [r]; omega))

/-- The extra restrictions on n and the least divisor of n−2 can all be dropped. -/
lemma finite_of_incidence (h1 : H1) (h3 : H2) :
    {n : ℕ | n % 4 = 1 ∧ ∀ k : ℕ, 0 < k → 2^k < n → IsSemiprime (n-2^k)}.Finite := by
  obtain ⟨R₁, h₁⟩ := h1
  obtain ⟨R₃, h₃⟩ := h3
  let R := max 9 (max R₁ R₃)
  apply (Set.finite_Iio (2^(4*R+2) : ℕ)).subset
  rintro n ⟨h4, hs⟩
  change n < 2^(4*R+2)
  by_contra! hn
  obtain ⟨r, hr, hn'⟩ := shell hn
  let s := Ico (2^(4*r+2)) (2^(4*(r+1)+2) : ℕ)
  let f : ℕ → ℕ → Finset ℕ := fun c m => (range (4*r)).filter fun k =>
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p%4=c ∧ q%4=c ∧ m = 2^(k+2) + p*q
  have cover : ∀ m ∈ ({n} : Finset ℕ), range (4*r) ⊆ f 1 m ∪ f 3 m := by
    intro m hm k hk
    obtain rfl := mem_singleton.mp hm
    have hl := (mem_Ico.mp hn').1
    have he : 2^(k+2) < m := by
      apply lt_of_lt_of_le _ hl
      exact pow_lt_pow_right₀ (by decide : 1 < (2:ℕ)) (by have := mem_range.mp hk; omega)
    apply mem_union.mpr
    rcases classify h4 he (hs _ (by omega) he) with h | h
    · exact Or.inl (mem_filter.mpr ⟨hk,h⟩)
    · exact Or.inr (mem_filter.mpr ⟨hk,h⟩)
  have hw : ({n} : Finset ℕ) ⊆ s := singleton_subset_iff.mpr hn'
  have cost := count_centers (f 1) (f 3) hw cover
  rw [card_singleton, one_mul] at cost
  have upper : r.centralBinom ≤ 3^r + 3^r :=
    cost.trans (Nat.add_le_add (h₁ r (by dsimp [R] at hr; omega))
      (h₃ r (by dsimp [R] at hr; omega)))
  rw [← two_mul] at upper
  exact (patterns r (by dsimp [R] at hr; omega)).not_ge upper

theorem main : H1 → H2 → OMA.R_oeis_a100351_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2
  apply (finite_of_incidence h1 h2).subset
  rintro n ⟨hs, h4, _⟩
  exact ⟨h4, hs⟩

end OMA.R_oeis_a100351_R1_H1_R1_H1_R1_H2_R1
