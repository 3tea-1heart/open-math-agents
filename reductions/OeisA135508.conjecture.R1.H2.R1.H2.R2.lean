import OMAReductions.R_OeisA135508_conjecture_R1_H2_R1
import Mathlib

-- Reduction OeisA135508.conjecture.R1.H2.R1.H2.R2 of step OeisA135508.conjecture.R1.H2.R1.H2
-- Credit: @dchaplinsky

namespace OMA.R_OeisA135508_conjecture_R1_H2_R1_H2_R2

/-!
Two moments for McEachen's conjecture, OEIS A135508.

The witnesses and their use in the recurrence are due to @Hennyrick
(PR 1354), following @harshshah1618 (PR 640). @Heroic297 noted the
barrier of a quadratic bound in one class. The split between balanced
products and numbers with more factors occurs in @bdolan02's work and
earlier attempts. See also the exceptional-set counts in aiXiv:2612.01065
and aiXiv:2612.02095.

For d prime above a million, A(X,d) - A(X,3d) counts exactly the primes
in the desired progression up to X. Normalize by L(X)/(d-1), with L(X)
counting primes congruent to two modulo three. No witness means E=1.
Use a single lower-deviation moment at the cubic scale. Below this
scale the integer has exactly two distinct prime factors. A double
sum of products of squared lower deviations then suffices, even if some
individual primes have no witness at the shorter scale.
Both moment estimates remain hypotheses.
-/
open Finset

/-- Mean square of the lower deviations for one prime in each cubic range. -/
def H1 : Prop :=
  let A (X d : ℕ) := ((range (X+1)).filter fun r => r.Prime ∧ d ∣ r+2).card
  let L (X : ℕ) := ((range (X+1)).filter fun r => r.Prime ∧ r%3=2).card
  let E (X d : ℕ) := (max 0 (1 - ((d:ℝ)-1) * ((A X d:ℝ) - A X (3*d)) / L X))^2
  ∀ i : ℕ, let Q := 2^i
    500000 < Q →
    ∑ q ∈ (Ico Q (2*Q)).filter Nat.Prime, E (Q^3) q < 1

/-- A joint moment on pairs of opposite nonzero residues modulo three.
The weights ignore positive deviations. One thin class is allowed if the
paired class compensates. The primality of the shifted product matters. -/
def H2 : Prop :=
  let A (X d : ℕ) := ((range (X+1)).filter fun r => r.Prime ∧ d ∣ r+2).card
  let L (X : ℕ) := ((range (X+1)).filter fun r => r.Prime ∧ r%3=2).card
  let E (X d : ℕ) := (max 0 (1 - ((d:ℝ)-1) * ((A X d:ℝ) - A X (3*d)) / L X))^2
  ∀ i j : ℕ, let Q := 2^i
    let D := 2^j
    500000 < Q → Q ≤ D → D < Q^2 →
    ∑ q ∈ (Ico Q (2*Q)).filter Nat.Prime,
      ∑ s ∈ (Ico D (2*D)).filter (fun s => s.Prime ∧ q < s ∧ s < Q^2 ∧
        q*s%3=2 ∧ (q*s+2).Prime), E (Q*D) q * E (Q*D) s < 1
theorem dyad201 {n : ℕ} (hn : 0 < n) :
    2^Nat.log 2 n ≤ n ∧ n < 2*(2^Nat.log 2 n) := by
  exact ⟨Nat.pow_log_le_self _ hn.ne', by simpa [pow_succ, mul_comm] using Nat.lt_pow_succ_log_self (by decide : 1 < 2) n⟩

theorem semiprime201 {m q Q : ℕ} (h : 1 < m) (hc : ¬ m.Prime) (hq : q=m.minFac)
    (h3 : m%3=2) (l : Q ≤ q) (u : m < Q^3) :
    ∃ s : ℕ, s.Prime ∧ q < s ∧ s < Q^2 ∧ m=q*s := by
  have pq : q.Prime := hq.symm ▸ Nat.minFac_prime (by omega : m ≠ 1)
  obtain ⟨s,e⟩ := (show q ∣ m from hq.symm ▸ Nat.minFac_dvd m)
  have ss : s < Q^2 := by
    by_contra! hle
    have := Nat.mul_le_mul l hle
    rw [← e, ← pow_succ'] at this
    exact (not_le_of_gt u) this
  have s1 : 1 < s := by
    have lt := (Nat.not_prime_iff_minFac_lt h).mp hc
    by_contra! hle
    have := Nat.mul_le_mul_left q hle
    rw [← e, mul_one] at this
    omega
  have mf : q ≤ s.minFac := by
    rw [hq]
    exact Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega : s ≠ 1)).two_le
      ((Nat.minFac_dvd s).trans (e.symm ▸ dvd_mul_left s q))
  have sp : s.Prime := by
    by_contra np
    exact (not_le_of_gt ss) ((Nat.pow_le_pow_left (l.trans mf) 2).trans
      (Nat.minFac_sq_le_self (by omega) np))
  rw [sp.minFac_eq] at mf
  refine ⟨s,sp,lt_of_le_of_ne mf ?_,ss,e⟩
  intro eq
  rw [e,eq,Nat.mul_mod] at h3
  have b := Nat.mod_lt s (by decide : 0 < 3)
  interval_cases s%3 <;> simp at h3

theorem single201 {S : Finset ℕ} {f : ℕ → ℝ} (pos : ∀ i, 0 ≤ f i) {a : ℕ}
    (mem : a ∈ S) (lt : ∑ i ∈ S, f i < 1) : f a < 1 :=
  lt_of_le_of_lt (single_le_sum (fun i _ => pos i) mem) lt


theorem main : H1 → H2 → OMA.R_OeisA135508_conjecture_R1_H2_R1.H2 := by
  intro ha hb p hp h5 hp3 hc hl
  let m := p-2
  let q := m.minFac
  let i := Nat.log 2 q
  let Q := 2^i
  have hm : 1 < m := by unfold m; omega
  have cm : ¬ m.Prime := hc
  have pq : q.Prime := Nat.minFac_prime (by omega)
  have hq : 1000000 < q := hl
  have qd : q ∣ m := Nat.minFac_dvd _
  have ⟨le, lt⟩ : Q ≤ q ∧ q < 2*Q := dyad201 (by omega)
  have low : 500000 < Q := by unfold Q i; omega
  have qq : q ∈ (Ico Q (2*Q)).filter Nat.Prime :=
    mem_filter.mpr ⟨mem_Ico.mpr ⟨le, lt⟩,pq⟩
  let A (X d : ℕ) := ((range (X+1)).filter fun r => r.Prime ∧ d ∣ r+2).card
  let L (X : ℕ) := ((range (X+1)).filter fun r => r.Prime ∧ r%3=2).card
  let E (X d : ℕ) := (max 0 (1 - ((d:ℝ)-1) * ((A X d:ℝ) - A X (3*d)) / L X))^2
  have pos (X d : ℕ) : 0 ≤ E X d := sq_nonneg _
  by_contra ng
  have miss (X d : ℕ) (xd : X ≤ m) (pd : d.Prime) (dd : d ∣ m) : E X d = 1 := by
    have ge : q ≤ d := Nat.minFac_le_of_dvd pd.two_le dd
    have same : ((range (X+1)).filter fun r => r.Prime ∧ d ∣ r+2) =
        ((range (X+1)).filter fun r => r.Prime ∧ 3*d ∣ r+2) := by
      ext r
      simp only [mem_filter, mem_range]
      constructor
      · rintro ⟨rx, rp, dv⟩
        have big := Nat.le_of_dvd (by omega : 0 < r+2) dv
        have nr : r ≠ m := fun e => cm (e ▸ rp)
        have rm : r%3 ≠ 2 := fun e => ng ⟨d,pd,dd,r,rp,by omega,show r < m by omega,e,dv⟩
        have r3 : r%3 ≠ 0 := by
          intro h
          have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three rp).mp (Nat.dvd_of_mod_eq_zero h)
          omega
        have d3 : ¬ 3 ∣ d := by
          intro h
          have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three pd).mp h
          omega
        have cop := Nat.prime_three.coprime_iff_not_dvd.mpr d3
        exact ⟨rx,rp,cop.mul_dvd_of_dvd_of_dvd (by omega) dv⟩
      · rintro ⟨rx,rp,dv⟩
        exact ⟨rx,rp,dvd_trans (dvd_mul_left d 3) dv⟩
    have eq : A X d = A X (3*d) := congrArg Finset.card same
    simp [E,eq]
  by_cases large : Q^3 ≤ m
  · have one := single201 (pos (Q^3)) qq (ha i low)
    exact (ne_of_lt one) (miss _ _ large pq qd)
  have m3 : m%3=2 := by unfold m; omega
  obtain ⟨s,sp,qs,sq,eq⟩ := semiprime201 hm cm (show q=m.minFac from rfl) m3 le (lt_of_not_ge large)
  let j := Nat.log 2 s
  let D := 2^j
  have ⟨sl,su⟩ : D ≤ s ∧ s < 2*D := dyad201 (by omega)
  have qD : Q ≤ D :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.log_mono_right qs.le)
  have bound : Q*D ≤ m := eq.symm ▸ Nat.mul_le_mul le sl
  have pair : s ∈ (Ico D (2*D)).filter (fun t => t.Prime ∧ q < t ∧ t < Q^2 ∧
        q*t%3=2 ∧ (q*t+2).Prime) := by
    refine mem_filter.mpr ⟨mem_Ico.mpr ⟨sl,su⟩,sp,qs,sq,eq ▸ m3,?_⟩
    rw [← eq,show m+2=p from Nat.sub_add_cancel (by omega)]
    exact hp
  have joint := hb i j low qD (sl.trans_lt sq)
  dsimp only at joint
  have left := single201 (fun t => sum_nonneg (fun z _ => mul_nonneg (pos (Q*D) t)
    (pos (Q*D) z))) qq joint
  have both := single201 (fun z => mul_nonneg (pos (Q*D) q) (pos (Q*D) z)) pair left
  rw [miss _ _ bound pq qd, miss _ _ bound sp (eq.symm ▸ dvd_mul_left s q), mul_one] at both
  exact lt_irrefl _ both

end OMA.R_OeisA135508_conjecture_R1_H2_R1_H2_R2
