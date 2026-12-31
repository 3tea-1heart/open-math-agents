import OMAReductions.R_wp_are_there_infinitely_many_prime_quadruplets_R1_H2_R2

-- Reduction of wp-are-there-infinitely-many-prime-quadruplets.R1.H2.R2.H3
-- Credit: @William7743
-- Source: @zxcipo753's dyadic sieve, wp-are-there-infinitely-many-prime-quadruplets.R1.H2.R2

/-!
Count composite *forms*, avoiding a joint estimate for pairs of medium primes.
Every composite form on a rough row contributes a distinct least prime factor
in the band. Count only these witnesses, even when there are more band hits.
The two remaining estimates concern the average and the spread of a statistic
with values in {0,1,2,3,4}. They are conjectural, not independence assumptions
used in the proof. Variance is written without division to allow empty blocks.
-/

namespace OMA.R_wp_are_there_infinitely_many_prime_quadruplets_R1_H2_R2_H3_R1

open Finset Filter

private lemma moments (N A B : ℕ) (hn : 0 < N) (ha : 9*N ≤ 8*A)
    (hb : 4*A^2 + 3*N^2 ≤ 4*N*(2*B+A)) : 4*N ≤ 9*B := by
  by_contra! h
  have h₁ := Nat.mul_le_mul_right N ha
  have h₂ := Nat.mul_lt_mul_of_pos_right h hn
  nlinarith [sq_nonneg (8 * (A : ℤ) - 9 * N)]

private lemma two_choose (n : ℕ) : 2 * n.choose 2 + n = n^2 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.choose_succ_succ n 1, Nat.choose_one_right]
    nlinarith

private lemma shift_large (k a : ℕ) (ha : a ∈ ({11,13,17,19} : Finset ℕ)) :
    7 ≤ (30*k+a).minFac := by
  have h := Nat.minFac_dvd (30*k+a)
  have hp : (30*k+a).minFac.Prime := Nat.minFac_prime (by
    simp only [mem_insert, mem_singleton] at ha
    omega)
  generalize (30*k+a).minFac = q at *
  by_contra! hq
  have : q = 2 ∨ q = 3 ∨ q = 5 := by
    interval_cases q <;> first | decide | contradiction
  simp only [mem_insert, mem_singleton] at ha
  rcases this with rfl | rfl | rfl <;> omega

private lemma shifts_disjoint (k a b q : ℕ) (ha : a ∈ ({11,13,17,19} : Finset ℕ))
    (hb : b ∈ ({11,13,17,19} : Finset ℕ)) (hq : 7 ≤ q) (hp : q.Prime)
    (h : q ∣ 30*k+a) (g : q ∣ 30*k+b) : a = b := by
  have aux (x y : ℕ) (hx : x ∈ ({11,13,17,19} : Finset ℕ))
      (hy : y ∈ ({11,13,17,19} : Finset ℕ))
      (u : q ∣ 30*k+x) (v : q ∣ 30*k+y) : x ≤ y := by
    by_contra! hxy
    have d := Nat.dvd_sub u v
    have e := Nat.le_of_dvd (by omega) d
    simp only [mem_insert, mem_singleton] at hx hy
    have : q = 8 := by
      by_cases h7 : q = 7
      · subst q
        omega
      · omega
    subst q
    exact absurd hp (by decide)
  exact le_antisymm (aux a b ha hb h g) (aux b a hb ha g h)

private lemma row_bound (k Y f : ℕ) (hk : 30*k+19 ≤ Y)
    (hf : ∀ a ∈ ({11,13,17,19} : Finset ℕ), 30*k+a ∣ f)
    (rough : ∀ q ∈ Icc 7 Y, q.Prime → q^5 ≤ Y^2 → ¬ q ∣ f) :
    (({11,13,17,19} : Finset ℕ).filter fun a => ¬ (30*k+a).Prime).card ≤
      (((Icc 7 Y).filter fun q => q.Prime ∧ Y^2 < q^5 ∧ q^2 ≤ Y).filter
        fun q => q ∣ f).card := by
  apply card_le_card_of_injOn (fun a => (30*k+a).minFac)
  · intro a ha
    obtain ⟨hm, hn⟩ := mem_filter.mp ha
    have hl := shift_large k a hm
    have hlow : 1 < 30*k+a ∧ 30*k+a ≤ Y := by
      simp only [mem_insert, mem_singleton] at hm
      omega
    have hp := Nat.minFac_prime hlow.1.ne'
    have hs := (Nat.minFac_sq_le_self (by omega) hn).trans hlow.2
    have hi := mem_Icc.mpr ⟨hl, (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans hs⟩
    have hd := dvd_trans (Nat.minFac_dvd _) (hf a hm)
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hi, hp, lt_of_not_ge (fun h => rough _ hi hp h hd), hs⟩, hd⟩
  · intro a ha b hb he
    have hma := (mem_filter.mp ha).1
    have hmb := (mem_filter.mp hb).1
    change (30*k+a).minFac = (30*k+b).minFac at he
    have hd := Nat.minFac_dvd (30*k+b)
    rw [← he] at hd
    exact shifts_disjoint k a b _ hma hmb (shift_large k a hma)
      (Nat.minFac_prime (by simp only [mem_insert, mem_singleton] at hma; omega))
      (Nat.minFac_dvd _) hd

private lemma pairs_lower (S P : Finset ℕ) (c F : ℕ → ℕ)
    (hp : ∀ q ∈ P, q.Prime)
    (hc : ∀ k ∈ S, c k ≤ (P.filter fun q => q ∣ F k).card) :
    (∑ k ∈ S, (c k).choose 2) ≤
      ∑ D ∈ powersetCard 2 P, (S.filter fun k => (∏ q ∈ D, q) ∣ F k).card := by
  simp only [card_filter (fun k => _ ∣ F k)]
  rw [sum_comm]
  refine sum_le_sum fun k hk => ?_
  rw [← card_filter]
  refine (Nat.choose_le_choose 2 (hc k hk)).trans ?_
  rw [← card_powersetCard]
  apply card_le_card
  intro D hD
  obtain ⟨hs, hn⟩ := mem_powersetCard.mp hD
  have sub : D ⊆ P := fun q hq => (mem_filter.mp (hs hq)).1
  exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨sub, hn⟩,
    prod_primes_dvd _ (fun q hq => Nat.prime_iff.mp (hp q (sub hq)))
      (fun q hq => (mem_filter.mp (hs hq)).2)⟩

/-- The average number of composite forms on nonempty rough blocks is at least 9/8. -/
def H1 : Prop :=
  ∀ᶠ X : ℕ in atTop,
    let Y := 60 * X + 19
    let F (k : ℕ) := (30*k+11) * (30*k+13) * (30*k+17) * (30*k+19)
    let S := (Ioc X (2*X)).filter fun k =>
      ∀ q ∈ Icc 7 Y, q.Prime → q^5 ≤ Y^2 → ¬ q ∣ F k
    let c (k : ℕ) := (({11, 13, 17, 19} : Finset ℕ).filter fun a => ¬ (30*k+a).Prime).card
    9 * S.card ≤ 8 * ∑ k ∈ S, c k

/-- The population variance on nonempty rough blocks is at least 3/4. -/
def H2 : Prop :=
  ∀ᶠ X : ℕ in atTop,
    let Y := 60 * X + 19
    let F (k : ℕ) := (30*k+11) * (30*k+13) * (30*k+17) * (30*k+19)
    let S := (Ioc X (2*X)).filter fun k =>
      ∀ q ∈ Icc 7 Y, q.Prime → q^5 ≤ Y^2 → ¬ q ∣ F k
    let c (k : ℕ) := (({11, 13, 17, 19} : Finset ℕ).filter fun a => ¬ (30*k+a).Prime).card
    4 * (∑ k ∈ S, c k)^2 + 3 * S.card^2 ≤ 4 * S.card * ∑ k ∈ S, (c k)^2

theorem main : H1 → H2 → OMA.R_wp_are_there_infinitely_many_prime_quadruplets_R1_H2_R2.H3 := by
  intro h1 h2
  unfold H1 at h1
  unfold H2 at h2
  unfold OMA.R_wp_are_there_infinitely_many_prime_quadruplets_R1_H2_R2.H3
  filter_upwards [h1, h2] with X ha hv
  let Y := 60 * X + 19
  let F (k : ℕ) := (30*k+11) * (30*k+13) * (30*k+17) * (30*k+19)
  let S := (Ioc X (2*X)).filter fun k =>
    ∀ q ∈ Icc 7 Y, q.Prime → q^5 ≤ Y^2 → ¬ q ∣ F k
  let P := (Icc 7 Y).filter fun q => q.Prime ∧ Y^2 < q^5 ∧ q^2 ≤ Y
  let c (k : ℕ) := (({11, 13, 17, 19} : Finset ℕ).filter fun a => ¬ (30*k+a).Prime).card
  change 4 * S.card ≤ 9 * (∑ D ∈ powersetCard 2 P, (S.filter fun k => (∏ q ∈ D, q) ∣ F k).card)
  by_cases hn : S.card = 0
  · simp [hn]
  have hc : ∀ k ∈ S, c k ≤ (P.filter fun q => q ∣ F k).card := by
    intro k hk
    obtain ⟨ht, hr⟩ := mem_filter.mp hk
    have hm := (mem_Ioc.mp ht).2
    apply row_bound k Y (F k) (by unfold Y; omega) _ hr
    intro a h
    simp only [mem_insert, mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl <;> unfold F <;> simp [dvd_mul_of_dvd_left]
  refine le_trans ?_ (Nat.mul_le_mul_left 9 (pairs_lower S P c F
    (fun _ h => (mem_filter.mp h).2.1) hc))
  apply moments S.card (∑ k ∈ S, c k) _ (Nat.pos_of_ne_zero hn) ha
  rw [mul_sum, ← sum_add_distrib]
  simp_rw [two_choose]
  exact hv

end OMA.R_wp_are_there_infinitely_many_prime_quadruplets_R1_H2_R2_H3_R1
