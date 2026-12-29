import OMAStatements.S_wp_are_there_infinitely_many_prime_quadruplets

/-!
# A two-moment sieve for four shifts

Keep entries whose least prime factor exceeds the two-fifths power of
the common upper endpoint. A composite entry then has exactly one
prime divisor up to its square root, including in the square case.
Consequently a row has at most four such incidences. On the nonzero
part of this support, twice the first moment dominates twice the mass
plus the second binomial moment. Pair incidences thus give a saving
over simply discarding each row once for every divisor found.
-/

namespace OMA.R_wp_are_there_infinitely_many_prime_quadruplets_R2

open Finset Filter

private theorem cube_bound {m U : ℕ} (hm : 2 ≤ m) (hu : m ≤ U)
    (h : U ^ 2 < m.minFac ^ 5) : m < m.minFac ^ 3 := by
  have hp := (Nat.minFac_prime (show m ≠ 1 by omega)).two_le
  by_contra! hle
  have hpow : m.minFac ^ 5 ≤ U ^ 2 := by
    calc
      _ ≤ m.minFac ^ 6 := Nat.pow_le_pow_right (by omega) (by decide)
      _ = (m.minFac ^ 3) ^ 2 := by rw [← pow_mul]
      _ ≤ U ^ 2 := Nat.pow_le_pow_left (hle.trans hu) 2
  omega

private theorem classify {m U : ℕ} (hm : 2 ≤ m) (hu : m ≤ U)
    (h : U ^ 2 < m.minFac ^ 5) :
    let hits := fun m : ℕ =>
      ((Icc 2 m.sqrt).filter fun q => q.Prime ∧ q ∣ m).card
    hits m ≤ 1 ∧ (hits m = 0 → m.Prime) := by
  intro hits
  have hp := Nat.minFac_prime (show m ≠ 1 by omega)
  have hc := cube_bound hm hu h
  have hd := Nat.minFac_dvd m
  constructor
  · have unique (q : ℕ) (hq : q ∈ (Icc 2 m.sqrt).filter fun q => q.Prime ∧ q ∣ m) :
        q = m.minFac := by
      obtain ⟨hqI, hqp, hqd⟩ := mem_filter.mp hq
      obtain ⟨hq2, hqs⟩ := mem_Icc.mp hqI
      obtain ⟨r, hr⟩ := hqd
      have hqr : q ≤ r := by
        apply Nat.le_of_mul_le_mul_left _ hqp.pos
        rw [← hr]
        exact Nat.le_sqrt.mp hqs
      have hr2 : 2 ≤ r := hq2.trans hqr
      have hrp : r.Prime := by
        by_contra hn
        have hmin : m.minFac ≤ r.minFac :=
          Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega : r ≠ 1)).two_le
            ((Nat.minFac_dvd r).trans (by rw [hr]; exact Nat.dvd_mul_left _ _))
        apply hc.not_ge
        calc
          m.minFac ^ 3 = m.minFac * m.minFac ^ 2 := by ring
          _ ≤ q * r := Nat.mul_le_mul (Nat.minFac_le_of_dvd hq2 ⟨r, hr⟩)
            ((Nat.pow_le_pow_left hmin 2).trans (Nat.minFac_sq_le_self (by omega) hn))
          _ = m := hr.symm
      have hprod : m.minFac ∣ q * r := by rw [← hr]; exact hd
      rcases hp.dvd_mul.mp hprod with hq' | hr'
      · exact ((Nat.dvd_prime hqp).mp hq' |>.resolve_left hp.ne_one).symm
      · have he := (Nat.dvd_prime hrp).mp hr' |>.resolve_left hp.ne_one
        exact le_antisymm (hqr.trans he.ge) (Nat.minFac_le_of_dvd hq2 ⟨r, hr⟩)
    exact card_le_one.mpr fun a ha b hb => (unique a ha).trans (unique b hb).symm
  · intro hz
    by_contra hn
    have hs : m.minFac ≤ m.sqrt := Nat.le_sqrt.mpr (by
      rw [← pow_two]
      exact Nat.minFac_sq_le_self (by omega) hn)
    have hpos : 0 < hits m :=
      card_pos.mpr ⟨m.minFac, mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.two_le, hs⟩, hp, hd⟩⟩
    exact hpos.ne' hz

private theorem row_bound {X n : ℕ} (hx : 2 ≤ X) (hn : n ∈ ((Ioc X (2 * X)).filter fun n =>
      (2 * X + 8) ^ 2 < n.minFac ^ 5 ∧
      (2 * X + 8) ^ 2 < (n + 2).minFac ^ 5 ∧
      (2 * X + 8) ^ 2 < (n + 6).minFac ^ 5 ∧
      (2 * X + 8) ^ 2 < (n + 8).minFac ^ 5))
    (bad : ¬ (n.Prime ∧ (n + 2).Prime ∧ (n + 6).Prime ∧ (n + 8).Prime)) :
    let hits := fun m : ℕ =>
      ((Icc 2 m.sqrt).filter fun q => q.Prime ∧ q ∣ m).card
    let countHits := fun n : ℕ => hits n + hits (n + 2) + hits (n + 6) + hits (n + 8)
    2 + (countHits n).choose 2 ≤ 2 * countHits n := by
  intro hits countHits
  have localBound {m U : ℕ} (hm : 2 ≤ m) (hu : m ≤ U) (h : U ^ 2 < m.minFac ^ 5) :
      hits m ≤ 1 ∧ (hits m = 0 → m.Prime) := classify hm hu h
  obtain ⟨hi, h₀, h₂, h₆, h₈⟩ := mem_filter.mp hn
  obtain ⟨hl, hu⟩ := mem_Ioc.mp hi
  obtain ⟨b₀, p₀⟩ := localBound (by omega) (by omega) h₀
  obtain ⟨b₂, p₂⟩ := localBound (by omega) (by omega) h₂
  obtain ⟨b₆, p₆⟩ := localBound (by omega) (by omega) h₆
  obtain ⟨b₈, p₈⟩ := localBound (by omega) (by omega) h₈
  have lower : 1 ≤ countHits n := by
    unfold countHits
    by_contra! h
    exact bad ⟨p₀ (by omega), p₂ (by omega), p₆ (by omega), p₈ (by omega)⟩
  have upper : countHits n ≤ 4 := by unfold countHits; omega
  have aux (d : ℕ) (lo : 1 ≤ d) (hi : d ≤ 4) : 2 + d.choose 2 ≤ 2 * d := by
    interval_cases d <;> decide
  exact aux _ lower upper

/-- Simultaneous roughness occurs in arbitrarily late dyadic intervals. -/
def H1 : Prop :=
  ∀ B : ℕ, ∃ X ≥ B,
    let pool := (Ioc X (2 * X)).filter fun n =>
      (2 * X + 8) ^ 2 < n.minFac ^ 5 ∧
      (2 * X + 8) ^ 2 < (n + 2).minFac ^ 5 ∧
      (2 * X + 8) ^ 2 < (n + 6).minFac ^ 5 ∧
      (2 * X + 8) ^ 2 < (n + 8).minFac ^ 5
    pool.Nonempty

/-- At most six divisor incidences per five rows on average. -/
def H2 : Prop :=
  ∀ᶠ X : ℕ in atTop,
    let pool := (Ioc X (2 * X)).filter fun n =>
      (2 * X + 8) ^ 2 < n.minFac ^ 5 ∧
      (2 * X + 8) ^ 2 < (n + 2).minFac ^ 5 ∧
      (2 * X + 8) ^ 2 < (n + 6).minFac ^ 5 ∧
      (2 * X + 8) ^ 2 < (n + 8).minFac ^ 5
    let hits := fun m : ℕ =>
      ((Icc 2 m.sqrt).filter fun q => q.Prime ∧ q ∣ m).card
    let countHits := fun n : ℕ => hits n + hits (n + 2) + hits (n + 6) + hits (n + 8)
    5 * (∑ n ∈ pool, countHits n) ≤ 6 * pool.card

/-- At least nine unordered pairs of incidences per twenty rows on average. -/
def H3 : Prop :=
  ∀ᶠ X : ℕ in atTop,
    let pool := (Ioc X (2 * X)).filter fun n =>
      (2 * X + 8) ^ 2 < n.minFac ^ 5 ∧
      (2 * X + 8) ^ 2 < (n + 2).minFac ^ 5 ∧
      (2 * X + 8) ^ 2 < (n + 6).minFac ^ 5 ∧
      (2 * X + 8) ^ 2 < (n + 8).minFac ^ 5
    let hits := fun m : ℕ =>
      ((Icc 2 m.sqrt).filter fun q => q.Prime ∧ q ∣ m).card
    let countHits := fun n : ℕ => hits n + hits (n + 2) + hits (n + 6) + hits (n + 8)
    9 * pool.card ≤ 20 * (∑ n ∈ pool, (countHits n).choose 2)

theorem main : H1 → H2 → H3 →
    type_of% @OMA.S_wp_are_there_infinitely_many_prime_quadruplets.main := by
  intro supply single pairs
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨L, hL⟩ := eventually_atTop.mp (single.and pairs)
  obtain ⟨X, hX, hne⟩ := supply (max B (max L 2))
  let pool := (Ioc X (2 * X)).filter fun n =>
      (2 * X + 8) ^ 2 < n.minFac ^ 5 ∧
      (2 * X + 8) ^ 2 < (n + 2).minFac ^ 5 ∧
      (2 * X + 8) ^ 2 < (n + 6).minFac ^ 5 ∧
      (2 * X + 8) ^ 2 < (n + 8).minFac ^ 5
  let hits := fun m : ℕ =>
      ((Icc 2 m.sqrt).filter fun q => q.Prime ∧ q ∣ m).card
  let countHits := fun n : ℕ => hits n + hits (n + 2) + hits (n + 6) + hits (n + 8)
  obtain ⟨h₁, h₂⟩ := hL X (by omega)
  change 5 * (∑ n ∈ pool, countHits n) ≤ 6 * pool.card at h₁
  change 9 * pool.card ≤ 20 * (∑ n ∈ pool, (countHits n).choose 2) at h₂
  have hpos : 0 < pool.card := card_pos.mpr hne
  by_contra noRow
  have total : 2 * pool.card + (∑ n ∈ pool, (countHits n).choose 2) ≤
      2 * (∑ n ∈ pool, countHits n) := by
    have ht := sum_le_sum (s := pool) fun n hn => row_bound (by omega) hn (by
      intro good
      have hgt := (mem_Ioc.mp (mem_filter.mp hn).1).1
      exact noRow ⟨n, good, by omega⟩)
    rw [sum_add_distrib, sum_const, smul_eq_mul, mul_comm pool.card, ← mul_sum] at ht
    exact ht
  omega

end OMA.R_wp_are_there_infinitely_many_prime_quadruplets_R2
