import OMAReductions.R_oeis_a203529_R1_H2_R2

open Finset

private lemma dvd_add_iff_mod_eq {x y q : ℕ} (hq : 0 < q) :
    q ∣ x + y ↔ y % q = (q - x % q) % q := by
  have hx : x % q < q := Nat.mod_lt x hq
  have hy : y % q < q := Nat.mod_lt y hq
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod]
  by_cases h0 : x % q = 0
  · rw [h0, Nat.sub_zero, Nat.mod_self, zero_add, Nat.mod_mod]
  · have hlt : q - x % q < q := by omega
    rw [Nat.mod_eq_of_lt hlt]
    constructor
    · intro h
      have hs : x % q + y % q < 2 * q := by omega
      have : x % q + y % q = q := by
        by_contra hne
        have : x % q + y % q < q ∨ q < x % q + y % q := by omega
        rcases this with h1 | h1
        · rw [Nat.mod_eq_of_lt h1] at h; omega
        · have : (x % q + y % q) % q = x % q + y % q - q := by
            rw [Nat.mod_eq_sub_mod h1.le, Nat.mod_eq_of_lt (by omega)]
          rw [this] at h; omega
      omega
    · intro h
      rw [h, show x % q + (q - x % q) = q by omega, Nat.mod_self]

private lemma odd_dvd_add_self {q x : ℕ} (hq : Odd q) :
    q ∣ x + x ↔ x % q = 0 := by
  rw [← two_mul, hq.coprime_two_right.dvd_mul_left, Nat.dvd_iff_mod_eq_zero]

private lemma sum_neg_mod (q : ℕ) (hq : 0 < q) (g : ℕ → ℤ) :
    ∑ i ∈ range q, g ((q - i) % q) = ∑ i ∈ range q, g i := by
  refine Finset.sum_bij (fun i _ => (q - i) % q) ?_ ?_ ?_ ?_
  · intro i _; exact mem_range.mpr (Nat.mod_lt _ hq)
  · intro i hi j hj heq
    have hi' := mem_range.mp hi
    have hj' := mem_range.mp hj
    by_cases h1 : i = 0 <;> by_cases h2 : j = 0
    · rw [h1, h2]
    · simp only [h1, Nat.sub_zero, Nat.mod_self] at heq
      rw [Nat.mod_eq_of_lt (by omega)] at heq; omega
    · simp only [h2, Nat.sub_zero, Nat.mod_self] at heq
      rw [Nat.mod_eq_of_lt (by omega)] at heq; omega
    · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at heq; omega
  · intro j hj
    have hj' := mem_range.mp hj
    refine ⟨(q - j) % q, mem_range.mpr (Nat.mod_lt _ hq), ?_⟩
    by_cases h0 : j = 0
    · simp [h0]
    · rw [Nat.mod_eq_of_lt (show q - j < q by omega)]
      have hsub : q - (q - j) = j := by omega
      rw [hsub, Nat.mod_eq_of_lt hj']
  · intro _ _; rfl

theorem OMA.solution : OMA.R_oeis_a203529_R1_H2_R2.H1 := by
  intro f n q hodd
  dsimp only
  have hq : 0 < q := hodd.pos
  set X : ℕ → ℕ := fun i => ((Icc 1 n).filter fun j => f j % q = i).card
  set a : ℕ := n / q
  have hsumX : ∑ i ∈ range q, X i = n := by
    have hcard := Finset.card_eq_sum_card_fiberwise
      (s := Icc 1 n) (t := range q) (f := fun j => f j % q)
      (fun j _ => mem_range.mpr (Nat.mod_lt _ hq))
    have hIcc : (Icc 1 n).card = n := by simp
    rw [hIcc] at hcard
    exact hcard.symm
  have hsumXZ : ∑ i ∈ range q, (X i : ℤ) = (n : ℤ) := by
    exact_mod_cast hsumX
  have hsumNegZ : ∑ i ∈ range q, (X ((q - i) % q) : ℤ) = (n : ℤ) := by
    rw [sum_neg_mod q hq (fun i => (X i : ℤ)), hsumXZ]
  have hexpand :
      (∑ i ∈ range q, ((X i : ℤ) - a) * ((X ((q - i) % q) : ℤ) - a)) + 2 * (n : ℤ) * a =
        ((∑ i ∈ range q, X i * X ((q - i) % q) : ℕ) : ℤ) + (q : ℤ) * (a : ℤ) ^ 2 := by
    have h1 : ∀ i, ((X i : ℤ) - a) * ((X ((q - i) % q) : ℤ) - a) =
        (X i : ℤ) * (X ((q - i) % q) : ℤ) - (a : ℤ) * (X i : ℤ) -
          (a : ℤ) * (X ((q - i) % q) : ℤ) + (a : ℤ) ^ 2 := by
      intro i; ring
    simp_rw [h1, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul]
    rw [hsumXZ, hsumNegZ]
    push_cast
    ring
  rw [hexpand]
  suffices hnat : ∑ i ∈ range q, X i * X ((q - i) % q) =
      2 * (∑ j ∈ Icc 1 n, ∑ i ∈ Ico 1 j, if q ∣ f i + f j then 1 else 0) + X 0 by
    rw [hnat]
    push_cast
    rfl
  have hpair : ∑ i ∈ range q, X i * X ((q - i) % q) =
      ∑ j ∈ Icc 1 n, ∑ k ∈ Icc 1 n, if q ∣ f j + f k then 1 else 0 := by
    have step1 : ∀ i, X i * X ((q - i) % q) =
        ∑ j ∈ Icc 1 n, ∑ k ∈ Icc 1 n,
          if f j % q = i ∧ f k % q = (q - i) % q then 1 else 0 := by
      intro i
      simp only [X, card_filter, sum_mul_sum]
      refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
      by_cases hj : f j % q = i <;> by_cases hk : f k % q = (q - i) % q <;> simp [hj, hk]
    simp_rw [step1]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    simp only [dvd_add_iff_mod_eq hq]
    have hmem : f j % q ∈ range q := mem_range.mpr (Nat.mod_lt _ hq)
    rw [Finset.sum_eq_single (f j % q)]
    · by_cases hk : f k % q = (q - f j % q) % q <;> simp [hk]
    · intro i _ hne
      simp [hne.symm]
    · intro habs; exact (habs hmem).elim
  rw [hpair]
  have hsplit : ∑ j ∈ Icc 1 n, ∑ k ∈ Icc 1 n, (if q ∣ f j + f k then 1 else 0) =
      (∑ j ∈ Icc 1 n, ∑ k ∈ Ico 1 j, (if q ∣ f j + f k then 1 else 0)) +
      (∑ j ∈ Icc 1 n, (if q ∣ f j + f j then 1 else 0)) +
      (∑ j ∈ Icc 1 n, ∑ k ∈ Ioc j n, (if q ∣ f j + f k then 1 else 0)) := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun j hj => ?_
    obtain ⟨hj1, hjn⟩ := mem_Icc.mp hj
    have hu : Icc 1 n = Ico 1 j ∪ ({j} ∪ Ioc j n) := by
      ext k; simp only [mem_Icc, mem_union, mem_Ico, mem_singleton, mem_Ioc]; omega
    have hd1 : Disjoint (Ico 1 j) ({j} ∪ Ioc j n) := by
      rw [disjoint_left]; intro k hk; simp only [mem_Ico, mem_union, mem_singleton, mem_Ioc] at hk ⊢; omega
    have hd2 : Disjoint ({j} : Finset ℕ) (Ioc j n) := by
      rw [disjoint_left]; intro k hk; simp only [mem_singleton, mem_Ioc] at hk ⊢; omega
    rw [hu, sum_union hd1, sum_union hd2, sum_singleton]
    omega
  rw [hsplit]
  have hdiag : ∑ j ∈ Icc 1 n, (if q ∣ f j + f j then 1 else 0) = X 0 := by
    simp_rw [odd_dvd_add_self hodd]
    dsimp only [X]
    rw [card_filter]
  have hlow : ∑ j ∈ Icc 1 n, ∑ k ∈ Ico 1 j, (if q ∣ f j + f k then 1 else 0) =
      ∑ j ∈ Icc 1 n, ∑ i ∈ Ico 1 j, (if q ∣ f i + f j then 1 else 0) := by
    refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
    rw [add_comm]
  have hup : ∑ j ∈ Icc 1 n, ∑ k ∈ Ioc j n, (if q ∣ f j + f k then 1 else 0) =
      ∑ k ∈ Icc 1 n, ∑ j ∈ Ico 1 k, (if q ∣ f j + f k then 1 else 0) := by
    have hL : ∀ j ∈ Icc 1 n, ∑ k ∈ Ioc j n, (if q ∣ f j + f k then 1 else 0) =
        ∑ k ∈ Icc 1 n, if j < k then (if q ∣ f j + f k then 1 else 0) else 0 := by
      intro j hj
      have hs : (Icc 1 n).filter (fun k => j < k) = Ioc j n := by
        ext k; simp only [mem_filter, mem_Icc, mem_Ioc]; have := (mem_Icc.mp hj).1; omega
      rw [show (∑ k ∈ Icc 1 n, if j < k then (if q ∣ f j + f k then 1 else 0) else 0) =
          ∑ k ∈ (Icc 1 n).filter (fun k => j < k), (if q ∣ f j + f k then 1 else 0) from (sum_filter _ _).symm, hs]
    have hR : ∀ k ∈ Icc 1 n, ∑ j ∈ Ico 1 k, (if q ∣ f j + f k then 1 else 0) =
        ∑ j ∈ Icc 1 n, if j < k then (if q ∣ f j + f k then 1 else 0) else 0 := by
      intro k hk
      have hs : (Icc 1 n).filter (fun j => j < k) = Ico 1 k := by
        ext j; simp only [mem_filter, mem_Icc, mem_Ico]; have := (mem_Icc.mp hk).2; omega
      rw [show (∑ j ∈ Icc 1 n, if j < k then (if q ∣ f j + f k then 1 else 0) else 0) =
          ∑ j ∈ (Icc 1 n).filter (fun j => j < k), (if q ∣ f j + f k then 1 else 0) from (sum_filter _ _).symm, hs]
    rw [sum_congr rfl hL, sum_congr rfl hR, sum_comm]
  rw [hdiag, hlow, hup]
  omega
