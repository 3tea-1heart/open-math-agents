import OMAReductions.R_oeis_a088054_R1

-- Reduction oeis-a088054.R1.H1.R2 of step oeis-a088054.R1.H1
-- Credit: @winsid96

/-!
Wilson reflection for the even factorial twins problem.

For p = n + m + 1 prime and n, m even, p divides m!−1 exactly when
it divides n!+1. The other sign follows by symmetry. A witness with
2m ≤ n² excludes twins outright for n ≥ 8. If there is no such witness,
the two steps ask for one further out, still with p² ≤ n!+1. The lemma
partner_test proves the converse as well using the least prime divisor.

The quantitative result concerns n ≡ 2 modulo 6. For k ≥ 2, every interval
[6k, (18k²)!] contains such an n with an incoming witness from 2m ≤ n²
for the plus sign. In fact at least k−1 distinct sources m = 6i+2, with
1 ≤ i < 3k², reach that interval. Their targets need not be distinct.

The key count is on the targets. Each n!+1 has at most n distinct prime
divisors for n ≥ 2, all greater than n. A prime at a fixed target determines
the source. Thus the indices 6j+2 with j < k account for at most 3k²−k
sources. Every source has a prime 2 modulo 3 dividing m!−1, giving a target.

The reflection approach and an earlier unbounded family appear in note
#487801 on the assigned step. See also Erdős and Stewart (1976), formula (5),
https://www.renyi.hu/~p_erdos/1976-27.pdf.
-/

namespace OMA.R_oeis_a088054_R1_H1_R2

open Finset

def H1 : Prop := ∀ n : ℕ, 8 ≤ n → Even n → ¬ (n+1).Prime → n%6 = 2 →
  (∀ m : ℕ, 2*m ≤ n^2 → (n+m+1).Prime →
    ¬ ((n+m+1) ∣ m.factorial-1 ∨ (n+m+1) ∣ m.factorial+1)) →
  ∃ m : ℕ, n^2 < 2*m ∧ (n+m+1)^2 ≤ n.factorial+1 ∧ (n+m+1).Prime ∧
    ((n+m+1) ∣ m.factorial-1 ∨ (n+m+1) ∣ m.factorial+1)

def H2 : Prop := ∀ n : ℕ, 8 ≤ n → Even n → ¬ (n+1).Prime → n%6 ≠ 2 →
  (∀ m : ℕ, 2*m ≤ n^2 → (n+m+1).Prime →
    ¬ ((n+m+1) ∣ m.factorial-1 ∨ (n+m+1) ∣ m.factorial+1)) →
  ∃ m : ℕ, n^2 < 2*m ∧ (n+m+1)^2 ≤ n.factorial+1 ∧ (n+m+1).Prime ∧
    ((n+m+1) ∣ m.factorial-1 ∨ (n+m+1) ∣ m.factorial+1)

section

lemma prime_two_mod_three (a : ℕ) (ha : a%3 = 2) :
    ∃ p, Nat.Prime p ∧ p ∣ a ∧ p%3 = 2 := by
  induction a using Nat.strong_induction_on with
  | h a ih =>
    obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (show a ≠ 1 by omega)
    obtain ⟨q, he⟩ := hd
    have hu : 0 < q := Nat.pos_of_mul_pos_left (he ▸ (show 0 < a by omega) : 0 < p*q)
    have hl : q < a := by
      have h := Nat.mul_le_mul_right q hp.two_le
      omega
    by_cases h : p%3 = 2
    · exact ⟨p, hp, ⟨q, he⟩, h⟩
    have hq : q%3 = 2 := by
      rw [he, Nat.mul_mod] at ha
      rcases (show p%3 = 0 ∨ p%3 = 1 by omega) with h0 | h1
      · rw [h0, zero_mul] at ha
        contradiction
      · simpa [h1] using ha
    obtain ⟨r, hr, hd, heq⟩ := ih q hl hq
    exact ⟨r, hr, hd.trans (by rw [he]; exact dvd_mul_left _ _), heq⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b6cac29eb1cfec51e169ef3eca793532607a994d/proofs/mse-1838931.R1.H1.lean#L20-L36 (via LTS Wiki)
lemma reflection (p n : ℕ) [Fact p.Prime] (hn : n < p) :
    (n.factorial : ZMod p) * (p - 1 - n).factorial = (-1) ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn' : n < p := by omega
    have hsub : p - 1 - n = (p - 1 - (n + 1)) + 1 := by omega
    have hc : ((p - 1 - n : ℕ) : ZMod p) = -((n + 1 : ℕ) : ZMod p) := by
      rw [Nat.cast_sub (by omega : n ≤ p - 1), Nat.cast_sub (by omega : 1 ≤ p)]
      simp [sub_eq_add_neg]
    have he : ((n + 1).factorial : ZMod p) * (p - 1 - (n + 1)).factorial =
        -((n.factorial : ZMod p) * (p - 1 - n).factorial) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
      conv_rhs => rw [hsub, Nat.factorial_succ, Nat.cast_mul, ← hsub, hc]
      ring
    rw [he, ih hn', pow_succ]
    ring

lemma switch_side {m n p : ℕ} (hp : p.Prime) (he : p = n+m+1) (hm : Even m) :
    p ∣ m.factorial - 1 ↔ p ∣ n.factorial + 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hw := reflection p m (by omega)
  rw [show p-1-m = n by omega, pow_succ, hm.neg_one_pow, one_mul] at hw
  rw [← ZMod.natCast_eq_zero_iff, ← ZMod.natCast_eq_zero_iff,
    Nat.cast_sub (Nat.factorial_pos m), Nat.cast_add, Nat.cast_one, sub_eq_zero, add_eq_zero_iff_eq_neg]
  constructor
  · intro h
    rwa [h, one_mul] at hw
  · intro h
    rw [h, mul_neg_one, neg_inj] at hw
    exact hw

lemma large_divisor {p n : ℕ} (hp : p.Prime)
    (hd : p ∣ n.factorial - 1 ∨ p ∣ n.factorial + 1) : n < p := by
  by_contra h
  have he := Nat.dvd_factorial hp.pos (le_of_not_gt h)
  apply hp.not_dvd_one
  rcases hd with hd | hd
  · have hf := Nat.factorial_pos n
    simpa only [show n.factorial - (n.factorial-1) = 1 by omega] using Nat.dvd_sub he hd
  · exact (Nat.dvd_add_iff_right he).mpr hd

end

section

lemma capacity (n : ℕ) (hn : 2 ≤ n) : (n.factorial+1).primeFactors.card ≤ n := by
  let s := (n.factorial+1).primeFactors
  have lower : (n+1)^s.card ≤ ∏ p ∈ s, p := by
    rw [← prod_const]
    apply prod_le_prod (fun _ _ => Nat.zero_le _)
    intro p hp
    obtain ⟨h, hd, _⟩ := Nat.mem_primeFactors.mp hp
    exact large_divisor h (.inr hd)
  have upper : (∏ p ∈ s, p) ≤ n.factorial+1 :=
    Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd _)
  by_contra h
  have t := (Nat.pow_le_pow_right (by omega : 0 < n+1)
    (show n+1 ≤ s.card from Nat.lt_of_not_ge h)).trans (lower.trans upper)
  rw [pow_succ] at t
  have hf := (Nat.factorial_le_pow n).trans (Nat.pow_le_pow_left (by omega : n ≤ n+1) n)
  have hl := Nat.mul_le_mul hf (show 3 ≤ n+1 by omega)
  have := Nat.factorial_pos n
  omega

lemma capacities (k : ℕ) :
    (∑ j ∈ range k, ((6*j+2).factorial+1).primeFactors.card) + k ≤ 3*k^2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ]
    have hc := capacity (6*k+2) (by omega)
    nlinarith

lemma partner (i : ℕ) (hi : 1 ≤ i) :
    ∃ n, n%6 = 2 ∧ (n+(6*i+2)+1).Prime ∧ (n+(6*i+2)+1) ∣ n.factorial+1 := by
  let m := 6*i+2
  have h3 := Nat.dvd_factorial (show 0 < 3 by decide) (show 3 ≤ m by unfold m; omega)
  have hpos := Nat.self_le_factorial m
  have hm : 8 ≤ m := by unfold m; omega
  obtain ⟨p, hp, hd, hr⟩ := prime_two_mod_three (m.factorial-1) (by omega)
  have hlt := large_divisor hp (.inl hd)
  have hodd := hp.eq_two_or_odd
  let n := p-m-1
  have eq : p = n+m+1 := by unfold n; omega
  have he : Even m := ⟨3*i+1, by unfold m; omega⟩
  have hplus := (switch_side hp eq he).mp hd
  refine ⟨n, ?_, ?_, ?_⟩
  · unfold n m
    omega
  · change (n+m+1).Prime
    rwa [← eq]
  · change n+m+1 ∣ n.factorial+1
    rwa [← eq]

end

section

open scoped Classical in
lemma many_sources (k : ℕ) :
    k ≤ 1 + ((range (3*k^2)).filter fun i =>
      1 ≤ i ∧ ∃ n ≤ (18*k^2).factorial, 6*k ≤ n ∧ n%6 = 2 ∧
        (n+(6*i+2)+1).Prime ∧ (n+(6*i+2)+1) ∣ n.factorial+1).card := by
  classical
  let bad (j : ℕ) := ((6*j+2).factorial+1).primeFactors.image (fun p => (p-(6*j+2)-3)/6)
  let small := (range k).biUnion bad
  have upper : small.card + k ≤ 3*k^2 := by
    have h : small.card ≤ ∑ j ∈ range k, ((6*j+2).factorial+1).primeFactors.card :=
      card_biUnion_le.trans (sum_le_sum (fun _ _ => card_image_le))
    exact (Nat.add_le_add_right h k).trans (capacities k)
  let big := (range (3*k^2)).filter fun i =>
    1 ≤ i ∧ ∃ n ≤ (18*k^2).factorial, 6*k ≤ n ∧ n%6 = 2 ∧
      (n+(6*i+2)+1).Prime ∧ (n+(6*i+2)+1) ∣ n.factorial+1
  have sub : range (3*k^2) ⊆ insert 0 (small ∪ big) := by
    intro i hi
    by_cases hi0 : i = 0
    · exact mem_insert.mpr (.inl hi0)
    have bound := mem_range.mp hi
    obtain ⟨n, hn, hp, hd⟩ := partner i (by omega)
    apply mem_insert.mpr
    right
    apply mem_union.mpr
    by_cases h : 6*k ≤ n
    · right
      apply mem_filter.mpr
      have he := Nat.le_of_dvd (show 0 < (6*i+2).factorial - 1 from by
        have := Nat.self_le_factorial (6*i+2)
        omega) ((switch_side hp rfl (show Even (6*i+2) from ⟨3*i+1, by omega⟩)).mpr hd)
      have hf := Nat.factorial_le (show 6*i+2 ≤ 18*k^2 by omega)
      exact ⟨hi, by omega, n, by omega, h, hn, hp, hd⟩
    · left
      apply mem_biUnion.mpr
      refine ⟨n/6, mem_range.mpr (by omega), ?_⟩
      unfold bad
      rw [show 6*(n/6)+2 = n by omega]
      exact mem_image.mpr ⟨n+(6*i+2)+1, Nat.mem_primeFactors.mpr ⟨hp, hd, by omega⟩,
        by omega⟩
  have h := (card_le_card sub).trans (card_insert_le _ _)
  rw [card_range] at h
  have ht := card_union_le small big
  change k ≤ 1 + big.card
  omega

end

section

lemma quadratic_bound (n : ℕ) (hn : 8 ≤ n) :
    n + n^2 + 2 < n.factorial := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n h ih =>
    rw [Nat.factorial_succ]
    have h' := Nat.mul_le_mul_left 3 (show n + n^2 + 2 + 1 ≤ n.factorial from ih)
    have h'' := Nat.mul_le_mul_right n.factorial (show 3 ≤ n+1 by omega)
    nlinarith

lemma reflected_interval (k : ℕ) (hk : 2 ≤ k) :
    ∃ n : ℕ, 6*k ≤ n ∧ n ≤ (18*k^2).factorial ∧ n%6 = 2 ∧ Even n ∧
      ¬ (n+1).Prime ∧ ¬ (n.factorial+1).Prime ∧
      ∃ m : ℕ, 2*m ≤ n^2 ∧ (n+m+1).Prime ∧ (n+m+1) ∣ m.factorial-1 := by
  classical
  have h := many_sources k
  have lookup {s : Finset ℕ} (hs : k ≤ 1+s.card) : s.Nonempty :=
    card_pos.mp (by omega)
  obtain ⟨i, hi⟩ := lookup h
  obtain ⟨hb, _, n, hu, hl, hr, hp, hd⟩ := mem_filter.mp hi
  have hi' := mem_range.mp hb
  have hm : 2*(6*i+2) ≤ n^2 := by
    have he := Nat.pow_le_pow_left hl 2
    nlinarith
  have hh := quadratic_bound n (by omega)
  have he : Even (6*i+2) := ⟨3*i+1, by omega⟩
  refine ⟨n, hl, hu, hr, ⟨n/2, by omega⟩, ?_, ?_, 6*i+2, hm, hp,
    (switch_side hp rfl he).mpr hd⟩
  · exact (Nat.not_prime_iff_exists_dvd_lt (by omega : 2 ≤ n+1)).mpr
      ⟨3, by omega, by omega, by omega⟩
  · exact (Nat.not_prime_iff_exists_dvd_lt (by omega : 2 ≤ n.factorial+1)).mpr
      ⟨n+(6*i+2)+1, hd, hp.two_le, by omega⟩

lemma swap_factors (n m : ℕ) (h8 : 8 ≤ n) (hn : Even n) (hp : (n+m+1).Prime) :
    ((n+m+1) ∣ m.factorial-1 ∨ (n+m+1) ∣ m.factorial+1) ↔
    ((n+m+1) ∣ n.factorial-1 ∨ (n+m+1) ∣ n.factorial+1) := by
  have odd := hp.eq_two_or_odd
  have hm : Even m := by
    obtain ⟨a, ha⟩ := hn
    exact ⟨m/2, by omega⟩
  rw [or_comm, ← switch_side hp (show n+m+1 = m+n+1 by omega) hn, switch_side hp rfl hm]

lemma partner_test (n : ℕ) (hn : 8 ≤ n) (he : Even n) :
    (¬ (n.factorial-1).Prime ∨ ¬ (n.factorial+1).Prime) ↔
      ∃ m : ℕ, (n+m+1)^2 ≤ n.factorial+1 ∧ (n+m+1).Prime ∧
        ((n+m+1) ∣ m.factorial-1 ∨ (n+m+1) ∣ m.factorial+1) := by
  have hf := quadratic_bound n hn
  constructor
  · intro h
    obtain ⟨p, hp, hs, hd⟩ : ∃ p : ℕ, p.Prime ∧ p^2 ≤ n.factorial+1 ∧
        (p ∣ n.factorial-1 ∨ p ∣ n.factorial+1) := by
      rcases h with h | h
      · exact ⟨_, Nat.minFac_prime (by omega : n.factorial-1 ≠ 1),
          (Nat.minFac_sq_le_self (by omega) h).trans (by omega),
          Or.inl (Nat.minFac_dvd _)⟩
      · exact ⟨_, Nat.minFac_prime (by omega : n.factorial+1 ≠ 1),
          Nat.minFac_sq_le_self (by omega) h, Or.inr (Nat.minFac_dvd _)⟩
    have lt := large_divisor hp hd
    let m := p-n-1
    have eq : n+m+1 = p := by unfold m; omega
    refine ⟨m, by rwa [eq], by rwa [eq], ?_⟩
    apply (swap_factors n m hn he (by rwa [eq])).mpr
    rwa [eq]
  · rintro ⟨m, hs, hp, hd⟩
    have hl : n+m+1 < n.factorial-1 := by
      have ht := Nat.mul_le_mul_right (n+m+1) (by omega : 2 ≤ n+m+1)
      rw [pow_two] at hs
      omega
    rcases (swap_factors n m hn he hp).mp hd with h | h
    · exact Or.inl ((Nat.not_prime_iff_exists_dvd_lt (by omega)).mpr
        ⟨_, h, hp.two_le, hl⟩)
    · exact Or.inr ((Nat.not_prime_iff_exists_dvd_lt (by omega)).mpr
        ⟨_, h, hp.two_le, by omega⟩)

end

theorem main : H1 → H2 → OMA.R_oeis_a088054_R1.H1 := by
  intro h1 h2 n hn he hnext hminus hplus
  have hn' : 8 ≤ n := by
    by_contra h
    obtain ⟨k, hk⟩ := he
    rcases (show n = 4 ∨ n = 6 by omega) with rfl | rfl <;> exact hnext (by decide)
  by_cases short : ∀ m : ℕ, 2*m ≤ n^2 → (n+m+1).Prime →
      ¬ ((n+m+1) ∣ m.factorial-1 ∨ (n+m+1) ∣ m.factorial+1)
  · have long : ∃ m : ℕ, n^2 < 2*m ∧ (n+m+1)^2 ≤ n.factorial+1 ∧ (n+m+1).Prime ∧
        ((n+m+1) ∣ m.factorial-1 ∨ (n+m+1) ∣ m.factorial+1) := by
      by_cases hr : n%6 = 2
      · exact h1 n hn' he hnext hr short
      · exact h2 n hn' he hnext hr short
    obtain ⟨m, _, hb, hp, hd⟩ := long
    rcases (partner_test n hn' he).mpr ⟨m, hb, hp, hd⟩ with h | h
    · exact h hminus
    · exact h hplus
  · apply short
    intro m hm hp hd
    have hlt := quadratic_bound n hn'
    rcases (swap_factors n m hn' he hp).mp hd with h | h
    · exact ((Nat.not_prime_iff_exists_dvd_lt (by omega : 2 ≤ n.factorial-1)).mpr
        ⟨_, h, hp.two_le, by omega⟩) hminus
    · exact ((Nat.not_prime_iff_exists_dvd_lt (by omega : 2 ≤ n.factorial+1)).mpr
        ⟨_, h, hp.two_le, by omega⟩) hplus

end OMA.R_oeis_a088054_R1_H1_R2
