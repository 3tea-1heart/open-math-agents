import OMAStatements.S_mo_351287_c2
import Mathlib
namespace OMA.P_mo_351287_c2

lemma binet {R : Type*} [CommRing R] (a : R) (h : a ^ 2 = a + 1) (n : ℕ) :
    a ^ n - (1 - a) ^ n = (Nat.fib n : R) * (a - (1 - a)) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n h1 h2 =>
    rw [Nat.fib_add_two]
    push_cast
    have e1 : a ^ (n + 2) = a ^ n + a ^ (n + 1) := by
      rw [pow_add, h]; ring
    have e2 : (1 - a) ^ (n + 2) = (1 - a) ^ n + (1 - a) ^ (n + 1) := by
      have : (1 - a) ^ 2 = (1 - a) + 1 := by linear_combination h
      rw [pow_add, this]; ring
    rw [e1, e2]
    linear_combination h1 + h2

lemma lift (p m k : ℕ) (h : p ∣ Nat.fib m) : p ^ (k + 1) ∣ Nat.fib (m * p ^ k) := by
  let a : QuadraticAlgebra ℤ 1 1 := ⟨0, 1⟩
  have ha : a ^ 2 = a + 1 := by
    rw [pow_two]; ext <;> simp [a, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  have h1 : (p : QuadraticAlgebra ℤ 1 1) ∣ a ^ m - (1 - a) ^ m := by
    rw [binet a ha]
    exact Dvd.dvd.mul_right (by exact_mod_cast (Nat.cast_dvd_cast h)) _
  have h2 := dvd_sub_pow_of_dvd_sub h1 k
  rw [← pow_mul, ← pow_mul, binet a ha] at h2
  obtain ⟨c, hc⟩ := h2
  have e : ((p : QuadraticAlgebra ℤ 1 1) ^ (k + 1)) = (((p : ℤ) ^ (k + 1) : ℤ) : QuadraticAlgebra ℤ 1 1) := by
    push_cast; rfl
  rw [e] at hc
  have hD : ((p ^ (k + 1) : ℕ) : ℤ) = (p : ℤ) ^ (k + 1) := by push_cast; rfl
  rw [← hD] at hc
  generalize p ^ (k + 1) = D at hc ⊢
  have h3 := congrArg QuadraticAlgebra.re hc
  simp [a, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one] at h3
  have : (D : ℤ) ∣ (Nat.fib (m * p ^ k) : ℤ) :=
    ⟨-c.re, by linarith⟩
  exact_mod_cast this

lemma rank_prime (p : ℕ) (hp : p.Prime) (h5 : p ≠ 5) :
    p ∣ Nat.fib (p - 1) ∨ p ∣ Nat.fib (p + 1) := by
  have := Fact.mk hp
  let K := AlgebraicClosure (ZMod p)
  have : CharP K p := inferInstance
  obtain ⟨a, ha⟩ : ∃ a : K, a ^ 2 = a + 1 := by
    have hd : (Polynomial.X ^ 2 - Polynomial.X - 1 : Polynomial K).degree = 2 := by
      compute_degree!
    obtain ⟨a, ha⟩ := IsAlgClosed.exists_root (Polynomial.X ^ 2 - Polynomial.X - 1 : Polynomial K)
      (by rw [hd]; norm_num)
    refine ⟨a, ?_⟩
    simp [Polynomial.IsRoot] at ha
    linear_combination ha
  have hne : a - (1 - a) ≠ 0 := by
    intro h
    have h5' : ((5 : ℕ) : K) = 0 := by
      push_cast
      linear_combination (2 * a - 1) * h - 4 * ha
    rw [CharP.cast_eq_zero_iff K p] at h5'
    exact h5 ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).1 h5')
  have key : ∀ n : ℕ, a ^ n = (1 - a) ^ n → p ∣ Nat.fib n := by
    intro n hn
    have := binet a ha n
    rw [hn, sub_self] at this
    rw [← CharP.cast_eq_zero_iff K p]
    exact (mul_eq_zero.1 this.symm).resolve_right hne
  have hab : a * (1 - a) = -1 := by linear_combination -ha
  have ha0 : a ≠ 0 := by rintro h; rw [h] at hab; simp at hab
  have hb0 : (1 - a) ≠ 0 := by rintro h; rw [h] at hab; simp at hab
  have hf : (1 - a) ^ p = 1 - a ^ p := by rw [sub_pow_char, one_pow]
  have hq : (a ^ p - a) * (a ^ p - (1 - a)) = 0 := by
    have : (a ^ p) ^ 2 = a ^ p + 1 := by
      rw [← pow_mul, mul_comm, pow_mul, ha, add_pow_char, one_pow]
    linear_combination this - ha
  have hps : p - 1 + 1 = p := Nat.sub_add_cancel hp.one_lt.le
  rcases mul_eq_zero.1 hq with h | h
  · left
    apply key
    have h1 : a ^ (p - 1) = 1 := by
      apply mul_right_cancel₀ ha0
      rw [← pow_succ, hps]; linear_combination h
    have h2 : (1 - a) ^ (p - 1) = 1 := by
      apply mul_right_cancel₀ hb0
      rw [← pow_succ, hps, hf]; linear_combination -h
    rw [h1, h2]
  · right
    apply key
    rw [pow_succ, pow_succ, hf]
    linear_combination h

noncomputable def c (p : ℕ) : ℝ := if p = 2 then 3 / 2 else if p = 5 then 1 else 2 / 3

lemma c_pos (p : ℕ) : 0 < c p := by unfold c; split_ifs <;> norm_num

lemma pp (p k : ℕ) (hp : p.Prime) :
    ∃ m : ℕ, 0 < m ∧ p ^ (k + 1) ∣ Nat.fib (2 * m) ∧ (m : ℝ) ≤ c p * (p : ℝ) ^ (k + 1) := by
  have hpk : 0 < p ^ k := pow_pos hp.pos k
  have hpk' : (0 : ℝ) < (p : ℝ) ^ k := by exact_mod_cast hpk
  by_cases h2 : p = 2
  · subst h2
    refine ⟨3 * 2 ^ k, by positivity, ?_, ?_⟩
    · exact (lift 2 3 k (by decide)).trans (Nat.fib_dvd _ _ ⟨2, by ring⟩)
    · simp [c]; rw [pow_succ]; linarith
  by_cases h5 : p = 5
  · subst h5
    refine ⟨5 * 5 ^ k, by positivity, ?_, ?_⟩
    · exact (lift 5 5 k (by decide)).trans (Nat.fib_dvd _ _ ⟨2, by ring⟩)
    · simp [c]; rw [pow_succ]; linarith
  have hodd := hp.odd_of_ne_two h2
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  obtain ⟨j, hj⟩ := hodd
  have hp3' : (3 : ℝ) ≤ p := by exact_mod_cast hp3
  have hj' : (p : ℝ) = 2 * j + 1 := by exact_mod_cast hj
  have hc : c p = 2 / 3 := by simp [c, h2, h5]
  rw [hc]
  rcases rank_prime p hp h5 with h | h
  · refine ⟨j * p ^ k, by have : 0 < j := by omega
                          positivity, ?_, ?_⟩
    · have := lift p _ k h
      rwa [show p - 1 = 2 * j by omega, mul_assoc] at this
    · push_cast; rw [pow_succ]
      nlinarith
  · refine ⟨(j + 1) * p ^ k, by positivity, ?_, ?_⟩
    · have := lift p _ k h
      rwa [show p + 1 = 2 * (j + 1) by omega, mul_assoc] at this
    · push_cast; rw [pow_succ]
      nlinarith

lemma all (n : ℕ) (hn : n ≠ 0) :
    ∃ m : ℕ, 0 < m ∧ n ∣ Nat.fib (2 * m) ∧ (m : ℝ) ≤ (∏ p ∈ n.primeFactors, c p) * n := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => exact absurd rfl hn
  | one => exact ⟨1, by norm_num, by simp, by simp⟩
  | prime_pow p k hp hk =>
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    obtain ⟨m, h1, h2, h3⟩ := pp p j hp
    refine ⟨m, h1, h2, ?_⟩
    rw [Nat.primeFactors_prime_pow (by omega) hp]
    simpa using h3
  | coprime a b ha hb hab iha ihb =>
    obtain ⟨m, h1, h2, h3⟩ := iha (by omega)
    obtain ⟨l, g1, g2, g3⟩ := ihb (by omega)
    refine ⟨m * l, by positivity, ?_, ?_⟩
    · exact hab.mul_dvd_of_dvd_of_dvd (h2.trans (Nat.fib_dvd _ _ ⟨l, by ring⟩))
        (g2.trans (Nat.fib_dvd _ _ ⟨m, by ring⟩))
    · rw [hab.primeFactors_mul, Finset.prod_union hab.disjoint_primeFactors]
      push_cast
      calc (m : ℝ) * l ≤ _ := mul_le_mul h3 g3 (by positivity) (le_trans (by positivity) h3)
        _ = _ := by ring

lemma prod_c (s : Finset ℕ) (hs : 9 ≤ s.card) : ∏ p ∈ s, c p ≤ 1 / 8 := by
  let e : ℕ → ℝ := fun p => if p = 2 then 9 / 4 else if p = 5 then 3 / 2 else 1
  have h1 : ∀ p, c p = 2 / 3 * e p := by
    intro p; simp only [c, e]; split_ifs <;> norm_num
  have he : ∀ p, 1 ≤ e p := by intro p; simp only [e]; split_ifs <;> norm_num
  have h2 : ∏ p ∈ s, e p ≤ 27 / 8 := by
    calc ∏ p ∈ s, e p ≤ ∏ p ∈ s ∪ {2, 5}, e p :=
          Finset.prod_le_prod_of_subset_of_one_le Finset.subset_union_left
            (fun p _ => (zero_le_one.trans (he p))) (fun p _ _ => he p)
      _ = ∏ p ∈ ({2, 5} : Finset ℕ), e p := by
          symm
          apply Finset.prod_subset Finset.subset_union_right
          intro p _ hp
          simp at hp
          simp [e, hp.1, hp.2]
      _ = 27 / 8 := by norm_num [e]
  simp_rw [h1]
  rw [Finset.prod_mul_distrib, Finset.prod_const]
  have h3 : (2 / 3 : ℝ) ^ s.card ≤ (2 / 3) ^ 9 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hs
  have h4 : 0 ≤ ∏ p ∈ s, e p := Finset.prod_nonneg fun p _ => zero_le_one.trans (he p)
  calc _ ≤ (2 / 3 : ℝ) ^ 9 * (27 / 8) := mul_le_mul h3 h2 h4 (by norm_num)
    _ ≤ _ := by norm_num

lemma turan (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (x : ℕ) (μ : ℝ) (hμ : μ = ∑ p ∈ P, (1 / p : ℝ))
    (h16 : 16 ≤ μ) (hx : P.card ≤ x) (S : Finset ℕ) (hS : S ⊆ Finset.Ioc 0 x)
    (hS8 : ∀ n ∈ S, (P.filter (· ∣ n)).card ≤ 8) : (S.card : ℝ) * μ ≤ 12 * x := by
  let X : ℕ → ℝ := fun n => ∑ p ∈ P, if p ∣ n then 1 else 0
  have cnt : ∀ d : ℕ, ∑ n ∈ Finset.Ioc 0 x, (if d ∣ n then (1 : ℝ) else 0) = ((x / d : ℕ) : ℝ) := by
    intro d
    rw [Finset.sum_boole, Nat.Ioc_filter_dvd_card_eq_div]
  have s1 : x * μ - P.card ≤ ∑ n ∈ Finset.Ioc 0 x, X n := by
    simp only [X]
    rw [Finset.sum_comm]
    simp_rw [cnt]
    have : (x : ℝ) * μ - P.card = ∑ p ∈ P, ((x : ℝ) / p - 1) := by
      rw [Finset.sum_sub_distrib, hμ, Finset.mul_sum]; simp [div_eq_mul_inv]
    rw [this]
    apply Finset.sum_le_sum
    intro p hp
    have := Nat.lt_floor_add_one ((x : ℝ) / p)
    rw [Nat.floor_div_eq_div] at this
    linarith
  have s2 : ∑ n ∈ Finset.Ioc 0 x, X n ^ 2 ≤ x * μ ^ 2 + x * μ := by
    have e : ∀ n, X n ^ 2 = ∑ p ∈ P, ∑ q ∈ P, if p ∣ n ∧ q ∣ n then (1 : ℝ) else 0 := by
      intro n
      simp only [X, pow_two, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
      split_ifs <;> simp_all
    simp_rw [e]
    rw [Finset.sum_comm]
    have : (x : ℝ) * μ ^ 2 + x * μ =
        ∑ p ∈ P, ∑ q ∈ P, ((x : ℝ) * ((1 / p) * (1 / q)) + if p = q then (x : ℝ) * (1 / p) else 0) := by
      simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq]
      rw [← Finset.sum_mul, ← hμ, hμ, Finset.mul_sum (s := P) (a := (x : ℝ)), pow_two]
      congr 1
      exact Finset.sum_congr rfl fun p hp => by simp [hp]
    rw [this]
    refine Finset.sum_le_sum fun p hp => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun q hq => ?_
    by_cases hpq : p = q
    · subst hpq
      simp only [and_self, cnt, if_true]
      have := Nat.cast_div_le (α := ℝ) (m := x) (n := p)
      have h0 : (0 : ℝ) ≤ (x : ℝ) * ((1 / p) * (1 / p)) := by positivity
      rw [mul_one_div (x : ℝ) (p : ℝ)]
      linarith
    · have hc : Nat.Coprime p q := (Nat.coprime_primes (hP p hp) (hP q hq)).2 hpq
      have : ∀ n, (p ∣ n ∧ q ∣ n) ↔ p * q ∣ n := fun n =>
        ⟨fun h => hc.mul_dvd_of_dvd_of_dvd h.1 h.2,
          fun h => ⟨(Dvd.intro _ rfl).trans h, (Dvd.intro_left _ rfl).trans h⟩⟩
      simp only [this, cnt, hpq, if_false, add_zero]
      have := Nat.cast_div_le (α := ℝ) (m := x) (n := p * q)
      refine this.trans (le_of_eq ?_)
      push_cast
      rw [div_mul_div_comm, one_mul, mul_one_div]
  have hx' : (P.card : ℝ) ≤ x := by exact_mod_cast hx
  have s3 : ∑ n ∈ Finset.Ioc 0 x, (X n - μ) ^ 2 ≤ 3 * x * μ := by
    have : ∑ n ∈ Finset.Ioc 0 x, (X n - μ) ^ 2 =
        ∑ n ∈ Finset.Ioc 0 x, X n ^ 2 - 2 * μ * ∑ n ∈ Finset.Ioc 0 x, X n + x * μ ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      have : (x : ℝ) * μ ^ 2 = ∑ n ∈ Finset.Ioc 0 x, μ ^ 2 := by simp
      rw [this, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun n _ => by ring
    rw [this]
    nlinarith [mul_le_mul_of_nonneg_left s1 (by linarith : (0 : ℝ) ≤ 2 * μ),
      mul_le_mul_of_nonneg_left hx' (by linarith : (0 : ℝ) ≤ 2 * μ)]
  have s4 : (S.card : ℝ) * (μ ^ 2 / 4) ≤ ∑ n ∈ Finset.Ioc 0 x, (X n - μ) ^ 2 := by
    calc (S.card : ℝ) * (μ ^ 2 / 4) = ∑ n ∈ S, μ ^ 2 / 4 := by simp
      _ ≤ ∑ n ∈ S, (X n - μ) ^ 2 := by
          refine Finset.sum_le_sum fun n hn => ?_
          have : X n ≤ 8 := by
            simp only [X, Finset.sum_boole]
            exact_mod_cast hS8 n hn
          nlinarith
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hS fun _ _ _ => sq_nonneg _
  have : ((S.card : ℝ) * μ) * μ ≤ (12 * x) * μ := by nlinarith
  exact le_of_mul_le_mul_right this (by linarith)

lemma exP (M : ℝ) : ∃ P : Finset ℕ, (∀ p ∈ P, p.Prime) ∧ M ≤ ∑ p ∈ P, (1 / p : ℝ) := by
  by_contra! h
  apply Nat.Primes.not_summable_one_div
  refine summable_of_sum_le (c := M) (fun _ => by positivity) fun u => ?_
  have := h (u.map ⟨Subtype.val, Subtype.val_injective⟩) (by
    intro p hp
    obtain ⟨q, _, rfl⟩ := Finset.mem_map.1 hp
    exact q.2)
  erw [Finset.sum_map] at this
  exact this.le

lemma count (S : Set ℕ) (hS : ∀ n ∈ S, n ≠ 0 ∧ n.primeFactors.card ≤ 8) :
    Filter.Tendsto (fun x : ℕ => ((S ∩ Set.Icc 1 x).ncard : ℝ) / (x : ℝ)) Filter.atTop (nhds 0) := by
  classical
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨P, hP, hM⟩ := exP (max 16 (13 / ε))
  refine ⟨P.card + 1, fun x hx => ?_⟩
  have hx0 : (0 : ℝ) < x := by exact_mod_cast (by omega : 0 < x)
  have hμ : 16 ≤ ∑ p ∈ P, (1 / p : ℝ) := (le_max_left _ _).trans hM
  have hμ' : 13 / ε ≤ ∑ p ∈ P, (1 / p : ℝ) := (le_max_right _ _).trans hM
  have ht := turan P hP x _ rfl hμ (by omega) ((Finset.Ioc 0 x).filter (· ∈ S))
    (Finset.filter_subset _ _) (by
      intro n hn
      have hn' := hS n (Finset.mem_filter.1 hn).2
      refine (Finset.card_le_card ?_).trans hn'.2
      intro p hp
      rw [Finset.mem_filter] at hp
      exact Nat.mem_primeFactors.2 ⟨hP p hp.1, hp.2, hn'.1⟩)
  have hc : (S ∩ Set.Icc 1 x).ncard = ((Finset.Ioc 0 x).filter (· ∈ S)).card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext n
    simp only [Set.mem_inter_iff, Set.mem_Icc, Finset.coe_filter, Finset.mem_Ioc, Set.mem_ofPred_eq,
      Nat.succ_le_iff]
    tauto
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), hc, div_lt_iff₀ hx0]
  set N : ℝ := (((Finset.Ioc 0 x).filter (· ∈ S)).card : ℝ)
  have hN : 0 ≤ N := by positivity
  have h1 : N * (13 / ε) ≤ 12 * x := (mul_le_mul_of_nonneg_left hμ' hN).trans ht
  rw [mul_div_assoc', div_le_iff₀ hε] at h1
  nlinarith [mul_pos hε hx0]

end OMA.P_mo_351287_c2

open OMA.S_mo_351287_c2 OMA.P_mo_351287_c2 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_351287_c2.main) := by
  have h := count A (by
    rintro n ⟨h1, h2⟩
    have hn : n ≠ 0 := by omega
    refine ⟨hn, ?_⟩
    by_contra! hc
    obtain ⟨m, hm, hd, hb⟩ := all n hn
    have hz : z n ≤ 2 * m := Nat.sInf_le ⟨by omega, hd⟩
    have hz' : (z n : ℝ) ≤ 2 * m := by exact_mod_cast hz
    have hp := prod_c n.primeFactors hc
    have hn0 : (0 : ℝ) ≤ n := by positivity
    have := mul_le_mul_of_nonneg_right hp hn0
    linarith)
  intro h0
  rw [h.limsup_eq] at h0
  exact lt_irrefl _ h0
