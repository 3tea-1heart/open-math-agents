import OMAReductions.R_Oppermann_oppermann_conjecture_R1_H2_R1
import Mathlib

/-!
Split the logarithm of the product of the integers in each interval at divisor
size m+1. Small divisors give a weighted floor sum. For larger proper divisors
the complementary factor runs from 2 to m, giving shorter quotient intervals.
Neither estimate below counts primes in the original interval.

The omitted diagonal consists of prime powers. For each exponent at least two
there is at most one such power in the interval, and its weight is at most
half the logarithm of the upper endpoint.
-/

namespace OMA.R_Oppermann_oppermann_conjecture_R1_H2_R1_H2_R1

open Finset ArithmeticFunction Real

private lemma log_bound {m y : ℕ} (hm : 1000 ≤ m) (hy : 0 < y)
    (hu : y ≤ (2 * m) ^ 2) : Real.log y ≤ 3 / 5 * √(m : ℝ) := by
  have hm' : (1000 : ℝ) ≤ m := by exact_mod_cast hm
  have hs := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) m)
  have h : 31 ≤ √(m : ℝ) := by nlinarith [Real.sqrt_nonneg (m : ℝ)]
  have hpos : 0 < √(m : ℝ) := by linarith
  have hb := Real.log_le_sub_one_of_pos (show 0 < √(m : ℝ) / 32 by positivity)
  rw [Real.log_div hpos.ne' (by norm_num), show (32 : ℝ) = 2 ^ 5 by norm_num,
    Real.log_pow] at hb
  have ht : (y : ℝ) ≤ (2 * (√(m : ℝ)) ^ 2) ^ 2 := by
    rw [hs]
    exact_mod_cast hu
  have hl := Real.log_le_log (by positivity) ht
  rw [Real.log_pow, Real.log_mul (by norm_num) (by positivity), Real.log_pow] at hl
  norm_num at hl hb
  linarith [Real.log_two_lt_d9]

private lemma power_gap {m a b e : ℕ} (he : 2 ≤ e) (ha : 2 ≤ a)
    (hl : m ^ 2 < a ^ e) (hab : a < b) : a ^ e + m < b ^ e := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le he
  have hu : a ^ (2 + j) ≤ (a ^ (1 + j)) ^ 2 := by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have ht : m < a ^ (1 + j) := by
    by_contra! h
    exact (not_lt_of_ge (Nat.pow_le_pow_left h 2)) (hl.trans_le hu)
  calc
    _ < a ^ (2 + j) + a ^ (1 + j) := by omega
    _ = a ^ (1 + j) * (a + 1) := by rw [show 2+j = 1+j+1 by omega, pow_succ]; ring
    _ ≤ b ^ (1 + j) * b := Nat.mul_le_mul (Nat.pow_le_pow_left hab.le _) hab
    _ = _ := by rw [← pow_succ, show 1 + j + 1 = 2 + j by omega]

private lemma diagonal {m x : ℕ} (hm : 1000 ≤ m) (hl : m ^ 2 ≤ x)
    (hu : x + m ≤ (2 * m) ^ 2) (hn : ∀ n ∈ Ioc x (x+m), ¬ n.Prime) :
    (∑ n ∈ Ioc x (x+m), vonMangoldt n) ≤ (m : ℝ) / 3 := by
  classical
  let P := (Ioc x (x+m)).filter IsPrimePow
  have decomp : ∀ n ∈ P, ∃ e a : ℕ, 2 ≤ e ∧ 2 ≤ a ∧ a ^ e = n := by
    intro n h
    obtain ⟨hn', hp⟩ := mem_filter.mp h
    obtain ⟨a,e,ha,he,eq⟩ := (isPrimePow_nat_iff n).mp hp
    refine ⟨e, a, ?_, ha.two_le, eq⟩
    by_contra! he'
    rw [show e = 1 by omega, pow_one] at eq
    exact hn n hn' (eq ▸ ha)
  choose! e a he ha eq using decomp
  have close (n : ℕ) (h : n ∈ P) : m ^ 2 < a n ^ e n := by
    rw [eq n h]
    exact hl.trans_lt (mem_Ioc.mp (mem_filter.mp h).1).1
  have mono (i : ℕ) (hi : i ∈ P) (j : ℕ) (hj : j ∈ P) (h : e i = e j) : a j ≤ a i := by
    by_contra! lt
    have hg := power_gap (he i hi) (ha i hi) (close i hi) lt
    rw [eq i hi, h, eq j hj] at hg
    have := mem_Ioc.mp (mem_filter.mp hi).1
    have := mem_Ioc.mp (mem_filter.mp hj).1
    omega
  let L := Nat.log 2 (x + m)
  have card : P.card ≤ L := by
    have sz : (Icc 1 L).card = L := by rw [Nat.card_Icc]; omega
    rw [← sz]
    apply card_le_card_of_injOn e
    · intro n h
      refine mem_Icc.mpr ⟨le_trans (by decide : 1 ≤ 2) (he n h), Nat.le_log_of_pow_le (by decide) ?_⟩
      exact (Nat.pow_le_pow_left (ha n h) _).trans
        ((eq n h).le.trans (mem_Ioc.mp (mem_filter.mp h).1).2)
    · intro i hi j hj h
      have hab := le_antisymm (mono j hj i hi h.symm) (mono i hi j hj h)
      rw [← eq i hi, ← eq j hj, hab, h]
  have y : 0 < x+m := by omega
  have bound := log_bound hm y hu
  have logL : (L : ℝ) ≤ √(m : ℝ) := by
    have hp : (2 : ℝ) ^ L ≤ ((x + m : ℕ) : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 y.ne'
    have hlog := Real.log_le_log (by positivity) hp
    rw [Real.log_pow] at hlog
    nlinarith [Real.log_two_gt_d9, Nat.cast_nonneg (α := ℝ) L]
  have total : (∑ n ∈ Ioc x (x+m), vonMangoldt n) = ∑ n ∈ P, vonMangoldt n := by
    symm
    exact sum_subset (filter_subset _ _) fun n h hn' =>
      vonMangoldt_eq_zero_iff.mpr fun p => hn' (mem_filter.mpr ⟨h,p⟩)
  rw [total]
  calc
    _ ≤ ∑ _n ∈ P, (3 / 10 * √(m : ℝ)) := by
      apply sum_le_sum
      intro n h
      have p := ha n h
      have hq : a n ^ 2 ≤ x+m :=
        (Nat.pow_le_pow_right (by omega) (he n h) : a n ^ 2 ≤ a n ^ e n).trans
          ((eq n h).le.trans (mem_Ioc.mp (mem_filter.mp h).1).2)
      have hr : (a n : ℝ)^2 ≤ ((x+m : ℕ) : ℝ) := by exact_mod_cast hq
      have hv := Real.log_le_log (by positivity) hr
      rw [Real.log_pow] at hv
      rw [← eq n h, vonMangoldt_apply_pow (by have := he n h; omega)]
      norm_num only [Nat.cast_ofNat] at hv
      linarith [vonMangoldt_le_log (n := a n)]
    _ = (P.card : ℝ) * (3 / 10 * √(m : ℝ)) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ √(m : ℝ) * (3 / 10 * √(m : ℝ)) :=
      mul_le_mul_of_nonneg_right (le_trans (by exact_mod_cast card : (P.card : ℝ) ≤ L) logL)
        (by positivity)
    _ ≤ _ := by nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) m)]

private abbrev Pair := Σ _ : ℕ, ℕ

private noncomputable def wt (p : Pair) := vonMangoldt p.2

private lemma join_bound (A B : Finset Pair) :
    ∑ t ∈ A ∪ B, wt t ≤ (∑ t ∈ A, wt t) + ∑ t ∈ B, wt t := by
  rw [← sum_union_inter]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => vonMangoldt_nonneg)

private lemma split_bound {m x : ℕ} (hu : x + m < (m + 1) * (m + 2)) :
    ∑ n ∈ Ioc x (x+m), Real.log n ≤
      (∑ d ∈ Icc 1 (m+1), (((x+m)/d - x/d : ℕ) : ℝ) * vonMangoldt d) +
      (∑ k ∈ Icc 2 m, ∑ d ∈ Ioc (max (m+1) (x/k)) ((x+m)/k), vonMangoldt d) +
      ∑ n ∈ Ioc x (x+m), vonMangoldt n := by
  let I := Ioc x (x+m)
  let S : Finset Pair := (Icc 1 (m+1)).sigma fun d => Ioc (x/d) ((x+m)/d)
  let T : Finset Pair := (Icc 2 m).sigma fun k => Ioc (max (m+1) (x/k)) ((x+m)/k)
  let f : Pair → Pair := fun p => ⟨p.2 * p.1, p.1⟩
  let g : Pair → Pair := fun p => ⟨p.2 * p.1, p.2⟩
  let h : ℕ → Pair := fun n => ⟨n, n⟩
  have cover : I.sigma Nat.divisors ⊆ (S.image f ∪ T.image g) ∪ I.image h := by
    rintro ⟨n,d⟩ hp
    obtain ⟨hn,hd⟩ := mem_sigma.mp hp
    change n ∈ I at hn
    change d ∈ n.divisors at hd
    obtain ⟨lo,up⟩ := mem_Ioc.mp hn
    obtain ⟨dvd,nz⟩ := Nat.mem_divisors.mp hd
    have pos := Nat.pos_of_dvd_of_pos dvd (Nat.pos_of_ne_zero nz)
    let k := n/d
    have prod : k*d = n := Nat.div_mul_cancel dvd
    by_cases small : d ≤ m+1
    · refine mem_union_left _ (mem_union_left _ (mem_image.mpr ⟨⟨d,k⟩, ?_, ?_⟩))
      · exact mem_sigma.mpr ⟨mem_Icc.mpr ⟨pos, small⟩, mem_Ioc.mpr
          ⟨(Nat.div_lt_iff_lt_mul pos).mpr (by rwa [prod]),
            (Nat.le_div_iff_mul_le pos).mpr (by rwa [prod])⟩⟩
      · simp only [f,prod]
    by_cases one : k = 1
    · rw [one, one_mul] at prod
      exact mem_union_right _ (mem_image.mpr ⟨n, hn, by simp [h,prod]⟩)
    have kpos : 0 < k := Nat.div_pos (Nat.le_of_dvd (by omega) dvd) pos
    have kle : k ≤ m := by
      by_contra! big
      have bad : (m+1)*(m+2) ≤ k*d := Nat.mul_le_mul big (by omega)
      exact (not_lt_of_ge (bad.trans (prod.le.trans up))) hu
    have prod' : d*k = n := by rw [mul_comm,prod]
    refine mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨⟨k,d⟩, ?_, ?_⟩))
    · exact mem_sigma.mpr ⟨mem_Icc.mpr ⟨(by omega : 2 ≤ k), kle⟩, mem_Ioc.mpr
        ⟨max_lt (by omega : m+1 < d) ((Nat.div_lt_iff_lt_mul kpos).mpr (by rwa [prod'])),
          (Nat.le_div_iff_mul_le kpos).mpr (by rwa [prod'])⟩⟩
    · simp only [g,prod']
  have fi : Set.InjOn f ↑S := by
    have inv (p : Pair) (hp : p ∈ S) : (⟨(f p).2, (f p).1 / (f p).2⟩ : Pair) = p := by
      have pos : 0 < p.1 := (mem_Icc.mp (mem_sigma.mp hp).1).1
      simp [f, Nat.mul_div_cancel _ pos]
    intro p hp q hq he
    exact (inv p hp).symm.trans (by rw [he]; exact inv q hq)
  have gi : Set.InjOn g ↑T := by
    have inv (p : Pair) (hp : p ∈ T) : (⟨(g p).1 / (g p).2, (g p).2⟩ : Pair) = p := by
      have pos : 0 < p.2 :=
        lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp (mem_sigma.mp hp).2).1
      simp [g, Nat.mul_div_cancel_left _ pos]
    intro p hp q hq he
    exact (inv p hp).symm.trans (by rw [he]; exact inv q hq)
  have hi : Function.Injective h := fun _ _ e => congrArg Sigma.fst e
  calc
    _ = ∑ t ∈ I.sigma Nat.divisors, wt t := by
      rw [sum_sigma]
      exact sum_congr rfl fun _ _ => vonMangoldt_sum.symm
    _ ≤ ∑ t ∈ (S.image f ∪ T.image g) ∪ I.image h, wt t :=
      sum_le_sum_of_subset_of_nonneg cover fun _ _ _ => vonMangoldt_nonneg
    _ ≤ ((∑ t ∈ S.image f, wt t) + ∑ t ∈ T.image g, wt t) + ∑ t ∈ I.image h, wt t :=
      (join_bound _ _).trans (add_le_add_left (join_bound _ _) _)
    _ = _ := by
      rw [sum_image fi, sum_image gi, sum_image hi.injOn]
      simp only [S, T, sum_sigma, wt, f, g, h, sum_const, Nat.card_Ioc, nsmul_eq_mul, I]

private lemma prime_in_interval {m x : ℕ} (hm : 1000 ≤ m)
    (hx : x = m * (m + 1) ∨ x = (m + 1) ^ 2)
    (hs : (∑ d ∈ Icc 1 (m + 1),
      (((x + m) / d - x / d : ℕ) : ℝ) * vonMangoldt d) ≤
        (m : ℝ) * (Real.log m - 1 / 4))
    (ht : (∑ k ∈ Icc 2 m, ∑ d ∈ Ioc (max (m + 1) (x / k)) ((x + m) / k),
      vonMangoldt d) ≤ (m : ℝ) * (Real.log m - 1 / 12)) :
    ∃ d : ℕ, 1 ≤ d ∧ d ≤ m ∧ (x + d).Prime ∧ (x + d) % 2 = 1 := by
  have hl : m ^ 2 ≤ x := by rcases hx with rfl | rfl <;> nlinarith
  have hu : x + m < (m+1)*(m+2) := by rcases hx with rfl | rfl <;> nlinarith
  have large : 2 < x := by nlinarith
  by_contra no
  have hn : ∀ n ∈ Ioc x (x+m), ¬ n.Prime := by
    intro n h hp
    obtain ⟨lo,up⟩ := mem_Ioc.mp h
    apply no
    refine ⟨n-x, by omega, by omega, ?_⟩
    rw [Nat.add_sub_of_le lo.le]
    exact ⟨hp, Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))⟩
  have lower : (m : ℝ) * (2 * Real.log m) < ∑ n ∈ Ioc x (x+m), Real.log n := by
    have card : (Ioc x (x+m)).card = m := by rw [Nat.card_Ioc]; omega
    calc
      _ = ∑ _n ∈ Ioc x (x+m), 2 * Real.log m := by rw [sum_const, card, nsmul_eq_mul]
      _ < _ := by
        apply sum_lt_sum_of_nonempty (card_pos.mp (by omega))
        intro n h
        have lt : (m : ℝ) ^ 2 < n := by exact_mod_cast hl.trans_lt (mem_Ioc.mp h).1
        simpa only [Real.log_pow, Nat.cast_ofNat] using Real.log_lt_log (by positivity) lt
  have hd := diagonal hm hl (by nlinarith) hn
  have upper := (split_bound hu).trans (add_le_add (add_le_add hs ht) hd)
  linarith only [lower, upper]

/-- Bound the contribution of the small divisors by counting multiples. -/
def H1 : Prop :=
  ∀ m x : ℕ, 1000 ≤ m → (x = m * (m + 1) ∨ x = (m + 1) ^ 2) →
    (∑ d ∈ Icc 1 (m + 1),
      (((x + m) / d - x / d : ℕ) : ℝ) * vonMangoldt d) ≤
        (m : ℝ) * (Real.log m - 1 / 4)

/-- Bound the sum of increments over the complementary-factor intervals. -/
def H2 : Prop :=
  ∀ m x : ℕ, 1000 ≤ m → (x = m * (m + 1) ∨ x = (m + 1) ^ 2) →
    (∑ k ∈ Icc 2 m, ∑ d ∈ Ioc (max (m + 1) (x / k)) ((x + m) / k),
      vonMangoldt d) ≤ (m : ℝ) * (Real.log m - 1 / 12)

theorem main : H1 → H2 → OMA.R_Oppermann_oppermann_conjecture_R1_H2_R1.H2 := by
  intro hs ht m hm
  obtain ⟨a, ha, ha', pa, oa⟩ := prime_in_interval hm (Or.inl rfl)
    (hs m _ hm (Or.inl rfl)) (ht m _ hm (Or.inl rfl))
  obtain ⟨b, hb, hb', pb, ob⟩ := prime_in_interval hm (Or.inr rfl)
    (hs m _ hm (Or.inr rfl)) (ht m _ hm (Or.inr rfl))
  refine ⟨⟨a, ha, ha', ?_, pa⟩, ⟨b, hb, hb', ?_, pb⟩⟩
  · rw [Nat.add_mod, Nat.mul_mod, Nat.add_mod m 1 2] at oa
    rcases Nat.mod_two_eq_zero_or_one m with h | h <;> simp [h] at oa <;> omega
  · rw [Nat.add_mod, Nat.pow_mod, Nat.add_mod m 1 2] at ob
    rcases Nat.mod_two_eq_zero_or_one m with h | h <;> simp [h] at ob <;> omega

end OMA.R_Oppermann_oppermann_conjecture_R1_H2_R1_H2_R1
