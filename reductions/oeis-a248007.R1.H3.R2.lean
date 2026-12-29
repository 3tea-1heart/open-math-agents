import OMAReductions.R_oeis_a248007_R1

-- Reduction oeis-a248007.R1.H3.R2 of step oeis-a248007.R1.H3
-- Credit: @czm111111
-- Source: https://oeis.org/A248007
-- Parent reduction by @perturbedmuffin. See also Salvo Tringali's scaling
-- observation at https://mathoverflow.net/questions/303516.

/-!
For a prime p dividing d try m = p^(k+1) x at n = p^(k+1) d. This works
whenever x+d divides p^k φ(px) φ(d). Two different uses of the criterion:

* Find x+d among the divisors of p^k (p-1) φ(d). Even if (p-1) φ(d) ≤ d,
  the first k which crosses d has enough factors of two to hit (d,2d].
  Failure forces the odd part of (p-1) φ(d) to exceed 2d.
* Use x+d = 2^(s+1) φ(d), where s is the exponent of two in p-1.
  If this is above d, it is at most 2d unless a smaller multiplier already
  works. The part of x coprime to p supplies the extra two unless it is
  1 or 2.

The two remaining cases have no cutoff in d.
-/

namespace OMA.R_oeis_a248007_R1_H3_R2

/-- Low totient ratio (at most 1/4), with the odd part of (p-1)φ(d) already
larger than 2d and the small dyadic multipliers from common factors exhausted. -/
def H1 : Prop :=
  ∀ d p s : ℕ, 290 < d → Squarefree d → p.Prime → p ∣ d →
    (∃ k : ℕ, 0 < k ∧ k < p ∧ k ∣ p * (p - 1) ∧
      ∀ c : ℕ, c ∣ p * (p - 1) → k < c → 2 * k < c) →
    (∀ m : ℕ, 0 < m → m ≤ d → ¬ m + d ∣ m.totient * d.totient) →
    0 < s → 2 ^ s ∣ p - 1 → ¬ 2 ^ (s + 1) ∣ p - 1 →
    (∀ b : ℕ, 2 ^ b ∣ (p - 1) * d.totient → 2 ^ (b + 1) * d < (p - 1) * d.totient) →
    (∀ j : ℕ, 2 ^ j ∣ (p * d.gcd d.totient).totient → 2 ^ j * d.totient ≤ d) →
    2 ^ (s + 1) * d.totient ≤ d →
    ∃ e m : ℕ, 0 < m ∧ m ≤ d * p ^ e ∧ m + d * p ^ e ∣ m.totient * (d * p ^ e).totient

/-- The remaining higher-ratio case has a Diophantine restriction: the next
dyadic multiple of φ(d) exceeds d by a p-power or twice a p-power. -/
def H2 : Prop :=
  ∀ d p s : ℕ, 290 < d → Squarefree d → p.Prime → p ∣ d →
    (∃ k : ℕ, 0 < k ∧ k < p ∧ k ∣ p * (p - 1) ∧
      ∀ c : ℕ, c ∣ p * (p - 1) → k < c → 2 * k < c) →
    (∀ m : ℕ, 0 < m → m ≤ d → ¬ m + d ∣ m.totient * d.totient) →
    0 < s → 2 ^ s ∣ p - 1 → ¬ 2 ^ (s + 1) ∣ p - 1 →
    (∀ b : ℕ, 2 ^ b ∣ (p - 1) * d.totient → 2 ^ (b + 1) * d < (p - 1) * d.totient) →
    (∀ j : ℕ, 2 ^ j ∣ (p * d.gcd d.totient).totient → 2 ^ j * d.totient ≤ d) →
    (∃ a : ℕ, d + p ^ a = 2 ^ (s + 1) * d.totient ∨
              d + 2 * p ^ a = 2 ^ (s + 1) * d.totient) →
    ∃ e m : ℕ, 0 < m ∧ m ≤ d * p ^ e ∧ m + d * p ^ e ∣ m.totient * (d * p ^ e).totient

lemma totient_scale {p n : ℕ} (hp : p.Prime) (hd : p ∣ n) (k : ℕ) :
    (p ^ k * n).totient = p ^ k * n.totient := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc, Nat.totient_mul_of_prime_of_dvd hp (dvd_mul_of_dvd_right hd _),
      ih, mul_assoc]

/-- Strip the common power of p from the required divisibility. The extra p
in the first totient allows a new factor p-1 even when p does not divide x. -/
lemma scaledWitness {d p x k : ℕ} (hp : p.Prime) (hpd : p ∣ d) (hx : 0 < x)
    (hxd : x ≤ d) (h : x + d ∣ p ^ k * (p * x).totient * d.totient) :
    ∃ e m : ℕ, 0 < m ∧ m ≤ d * p ^ e ∧
      m + d * p ^ e ∣ m.totient * (d * p ^ e).totient := by
  refine ⟨k + 1, p ^ (k + 1) * x, mul_pos (pow_pos hp.pos _) hx, ?_, ?_⟩
  · rw [mul_comm d]
    exact Nat.mul_le_mul_left _ hxd
  rw [mul_comm d, ← mul_add, totient_scale hp hpd]
  have he : (p ^ (k + 1) * x).totient = p ^ k * (p * x).totient := by
    rw [pow_succ, mul_assoc, totient_scale hp (dvd_mul_right p x)]
  rw [he]
  simpa only [mul_assoc, mul_left_comm, mul_comm] using Nat.mul_dvd_mul_left (p ^ (k + 1)) h

/-- A divisor in (d,2d] gives an explicit solution, with no restriction on
the factorization of w-d. -/
lemma divisorWitness {d p w k : ℕ} (hp : p.Prime) (hpd : p ∣ d)
    (hw : w ∣ p ^ k * ((p - 1) * d.totient)) (hl : d < w) (hu : w ≤ 2 * d) :
    ∃ e m : ℕ, 0 < m ∧ m ≤ d * p ^ e ∧
      m + d * p ^ e ∣ m.totient * (d * p ^ e).totient := by
  apply scaledWitness (x := w - d) (k := k) hp hpd (by omega) (by omega)
  rw [Nat.sub_add_cancel hl.le]
  have hφ := Nat.totient_dvd_of_dvd (dvd_mul_right p (w - d))
  rw [Nat.totient_prime hp] at hφ
  rw [mul_assoc]
  exact hw.trans (Nat.mul_dvd_mul_left _ (Nat.mul_dvd_mul_right hφ _))

/-- Dyadic interpolation inside the divisors of u. -/
lemma interpolate {d u b : ℕ} (hb : 2 ^ b ∣ u) (hl : d < u) (hu : u ≤ 2 ^ (b + 1) * d) :
    ∃ w : ℕ, w ∣ u ∧ d < w ∧ w ≤ 2 * d := by
  induction b generalizing u with
  | zero => exact ⟨u, dvd_refl _, hl, by simpa using hu⟩
  | succ b ih =>
    by_cases h : u ≤ 2 * d
    · exact ⟨u, dvd_refl _, hl, h⟩
    rw [pow_succ'] at hb
    obtain ⟨v, rfl⟩ := hb
    rw [mul_assoc] at hl hu h ⊢
    rw [pow_succ' _ (b + 1), mul_assoc] at hu
    obtain ⟨w, hw, hw₁, hw₂⟩ := ih (u := 2 ^ b * v) (dvd_mul_right _ _) (by omega) (by omega)
    exact ⟨w, dvd_mul_of_dvd_right hw _, hw₁, hw₂⟩

/-- Each new odd prime costs at most a factor two in the ratio n/φ(n)
and supplies at least one factor two in φ(n). -/
lemma ratioBound : ∀ n : ℕ, ∃ b : ℕ, 2 ^ b ∣ n.totient ∧
    n ≤ 2 * (2 ^ b * n.totient) ∧ (¬ 2 ∣ n → n ≤ 2 ^ b * n.totient) := by
  apply induction_on_primes
  · exact ⟨0, by simp⟩
  · exact ⟨0, by simp⟩
  rintro p a hp ⟨b, hb, h, ho⟩
  by_cases hd : p ∣ a
  · rw [Nat.totient_mul_of_prime_of_dvd hp hd]
    refine ⟨b, dvd_mul_of_dvd_right hb _, ?_, ?_⟩
    · simpa only [mul_comm, mul_left_comm, mul_assoc] using Nat.mul_le_mul_left p h
    · intro ht
      have ha : ¬ 2 ∣ a := fun H => ht (dvd_mul_of_dvd_right H p)
      simpa only [mul_comm, mul_left_comm, mul_assoc] using Nat.mul_le_mul_left p (ho ha)
  rw [Nat.totient_mul_of_prime_of_not_dvd hp hd]
  by_cases he : p = 2
  · subst p
    refine ⟨b, by simpa using hb, ?_, fun hn => False.elim (hn (dvd_mul_right _ _))⟩
    simpa using Nat.mul_le_mul_left 2 (ho hd)
  have hp2 : 2 < p := lt_of_le_of_ne hp.two_le (Ne.symm he)
  have heven : 2 ∣ p - 1 := by
    rw [← Nat.totient_prime hp]
    exact even_iff_two_dvd.mp (Nat.totient_even hp2)
  refine ⟨b + 1, by rw [pow_succ']; exact mul_dvd_mul heven hb, ?_, ?_⟩
  · have hle := Nat.mul_le_mul (show p ≤ 2 * (p - 1) by omega) h
    simpa only [pow_succ', mul_comm, mul_left_comm, mul_assoc] using hle
  · intro ht
    have ha : ¬ 2 ∣ a := fun H => ht (dvd_mul_of_dvd_right H p)
    have hle := Nat.mul_le_mul (show p ≤ 2 * (p - 1) by omega) (ho ha)
    simpa only [pow_succ', mul_comm, mul_left_comm, mul_assoc] using hle

/-- If no window divisor exists, the odd part of (p-1)φ(d) alone exceeds
2d. In particular a large power of two in φ(d) forces p to be large. -/
lemma forceGap {d p : ℕ} (hp : p.Prime) (ho : 2 < p) (hd : 0 < d)
    (gap : ∀ k w : ℕ, w ∣ p ^ k * ((p - 1) * d.totient) → d < w → 2 * d < w) :
    ∀ b : ℕ, 2 ^ b ∣ (p - 1) * d.totient → 2 ^ (b + 1) * d < (p - 1) * d.totient := by
  let A := (p - 1) * d.totient
  have skip (b k : ℕ) (hb : 2 ^ b ∣ A) (hk : d < p ^ k * A) :
      2 ^ (b + 1) * d < p ^ k * A := by
    by_contra! h
    obtain ⟨w, hw, hl, hu⟩ := interpolate (dvd_mul_of_dvd_right hb _) hk h
    exact (not_lt_of_ge hu) (gap k w hw hl)
  have start : d < A := by
    by_contra! h
    obtain ⟨b, hb, hratio, _⟩ := ratioBound d
    have hf := Nat.totient_pos.mpr hd
    have small : p - 1 ≤ 2 * 2 ^ b := by
      apply (Nat.le_of_mul_le_mul_right _ hf)
      rw [mul_assoc]
      exact h.trans hratio
    have hpow : 2 ^ (b + 1) ∣ A := by
      rw [pow_succ']
      have he := even_iff_two_dvd.mp (Nat.totient_even ho)
      rw [Nat.totient_prime hp] at he
      exact mul_dvd_mul he hb
    have hpos : 0 < A := mul_pos (by omega : 0 < p - 1) hf
    have ex : ∃ k : ℕ, d < p ^ k * A := by
      refine ⟨d, ?_⟩
      have ht : d < p ^ d := Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hp.two_le _)
      exact ht.trans_le (Nat.le_mul_of_pos_right _ hpos)
    let k := Nat.find ex
    have hk : d < p ^ k * A := Nat.find_spec ex
    cases he : k with
    | zero => simp [he, Nat.not_lt.mpr h] at hk
    | succ j =>
      have hj := Nat.find_min ex (show j < Nat.find ex by change j < k; omega)
      have hprev : p ^ j * A ≤ d := le_of_not_gt hj
      rw [he] at hk
      have hskip := skip (b + 1) (j + 1) hpow hk
      have ple : p ≤ 2 ^ (b + 1 + 1) := by
        have htwo : 0 < (2 : ℕ) ^ b := pow_pos (by decide) b
        rw [pow_succ', pow_succ']
        omega
      rw [pow_succ' p j, mul_assoc p] at hskip
      exact (not_lt_of_ge (Nat.mul_le_mul ple hprev)) hskip
  intro b hb
  simpa only [pow_zero, one_mul] using skip b 0 hb (by simpa using start)

/-- Remove all powers of p from the difference. If its remaining factor
is greater than two, its totient supplies one more factor two. -/
lemma exceptionalShape {p x s : ℕ} (hp : p.Prime) (hs : 2 ^ s ∣ p - 1) (hx : 0 < x)
    (h : ¬ 2 ^ (s + 1) ∣ (p * x).totient) :
    ∃ a : ℕ, x = p ^ a ∨ x = 2 * p ^ a := by
  obtain ⟨a, y, hy, hxy⟩ := Nat.exists_eq_pow_mul_and_not_dvd hx.ne' p hp.ne_one
  have hypos : 0 < y := by
    by_contra! hzero
    simp [hxy, Nat.eq_zero_of_le_zero hzero] at hx
  refine ⟨a, ?_⟩
  by_cases hyt : 2 < y
  · exfalso
    apply h
    have hd : p * y ∣ p * x := Nat.mul_dvd_mul_left p (by rw [hxy]; exact dvd_mul_left _ _)
    apply Dvd.dvd.trans _ (Nat.totient_dvd_of_dvd hd)
    rw [Nat.totient_mul_of_prime_of_not_dvd hp hy, pow_succ]
    exact mul_dvd_mul hs (even_iff_two_dvd.mp (Nat.totient_even hyt))
  rcases (show y = 1 ∨ y = 2 by omega) with rfl | rfl
  · exact Or.inl (by simpa using hxy)
  · exact Or.inr (by rwa [mul_comm 2])

/-- Common factors of d and φ(d) survive in any difference t φ(d) - d.
The first crossing by a power of two therefore gives another test. -/
lemma commonBound {p d : ℕ} (hp : p.Prime) (hpd : p ∣ d)
    (hfail : ¬ ∃ e m : ℕ, 0 < m ∧ m ≤ d * p ^ e ∧
      m + d * p ^ e ∣ m.totient * (d * p ^ e).totient) :
    ∀ j : ℕ, 2 ^ j ∣ (p * d.gcd d.totient).totient → 2 ^ j * d.totient ≤ d := by
  intro j
  induction j with
  | zero => exact fun _ => by simpa using d.totient_le
  | succ j ih =>
    intro hj
    have prev := ih ((pow_dvd_pow 2 (Nat.le_succ j)).trans hj)
    by_contra! hl
    apply hfail
    let x := 2 ^ (j + 1) * d.totient - d
    have hx : x + d = 2 ^ (j + 1) * d.totient := Nat.sub_add_cancel hl.le
    have hxd : x ≤ d := by
      rw [pow_succ', mul_assoc] at hx
      omega
    have hg : d.gcd d.totient ∣ x :=
      Nat.dvd_sub (dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) _) (Nat.gcd_dvd_left _ _)
    apply scaledWitness (x := x) (k := 0) hp hpd (by omega) hxd
    rw [hx, pow_zero, one_mul]
    exact Nat.mul_dvd_mul_right (hj.trans (Nat.totient_dvd_of_dvd (Nat.mul_dvd_mul_left p hg))) _

theorem main : H1 → H2 → OMA.R_oeis_a248007_R1.H3 := by
  intro low special d p hd hsf hp hpd hgap hroot
  have ho : 2 < p := by
    by_contra! h
    have he : p = 2 := le_antisymm h hp.two_le
    subst p
    obtain ⟨k, hk, hkp, _, hstep⟩ := hgap
    have := hstep 2 (by decide) hkp
    omega
  have heven := even_iff_two_dvd.mp (Nat.totient_even ho)
  rw [Nat.totient_prime hp] at heven
  let s := (p - 1).factorization 2
  have hs : 2 ^ s ∣ p - 1 := Nat.ordProj_dvd _ _
  have hmax : ¬ 2 ^ (s + 1) ∣ p - 1 := Nat.pow_succ_factorization_not_dvd (by omega) Nat.prime_two
  have hpos : 0 < s := by
    by_contra! h
    have he : s = 0 := by omega
    exact hmax (by simpa [he] using heven)
  by_contra hfail
  have miss (k w : ℕ) (hw : w ∣ p ^ k * ((p - 1) * d.totient)) (hl : d < w) : 2 * d < w := by
    by_contra! hu
    exact hfail (divisorWitness hp hpd hw hl hu)
  have large := forceGap hp ho (by omega : 0 < d) miss
  have common := commonBound hp hpd hfail
  by_cases hsmall : 2 ^ (s + 1) * d.totient ≤ d
  · exact hfail (low d p s hd hsf hp hpd hgap hroot hpos hs hmax large common hsmall)
  have hbase : 2 ^ s * d.totient ≤ d := by
    apply common
    rw [← Nat.totient_prime hp] at hs
    exact hs.trans (Nat.totient_dvd_of_dvd (dvd_mul_right _ _))
  let x := 2 ^ (s + 1) * d.totient - d
  have hx : x + d = 2 ^ (s + 1) * d.totient := Nat.sub_add_cancel (le_of_not_ge hsmall)
  have hxp : 0 < x := by omega
  have hxd : x ≤ d := by
    rw [pow_succ', mul_assoc] at hx
    omega
  have hbad : ¬ 2 ^ (s + 1) ∣ (p * x).totient := by
    intro h
    apply hfail
    apply scaledWitness (x := x) (k := 0) hp hpd hxp hxd
    rw [hx, pow_zero, one_mul]
    exact Nat.mul_dvd_mul_right h _
  apply hfail
  apply special d p s hd hsf hp hpd hgap hroot hpos hs hmax large common
  obtain ⟨a, ha⟩ := exceptionalShape hp hs hxp hbad
  exact ⟨a, by omega⟩

end OMA.R_oeis_a248007_R1_H3_R2
