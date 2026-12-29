import OMAStatements.S_mo_408961_c2
import Mathlib
namespace OMA.P_mo_408961_c2
open Finset

noncomputable def S (N : ℕ) : ℝ := ∑ p ∈ (N+1).primesBelow, (1:ℝ)/p
def w (N n : ℕ) : ℕ := #{p ∈ (N+1).primesBelow | p ∣ n}

lemma tele (N : ℕ) : ∑ k ∈ Finset.range N, (if 2 ≤ k then (1:ℝ)/((k-1)*k) else 0) ≤ 1 - (if 2 ≤ N then 1/((N:ℝ)-1) else 0) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    rcases Nat.lt_or_ge n 2 with h | h
    · interval_cases n <;> norm_num [Finset.sum_range_succ]
    · have h2 : (2:ℝ) ≤ n := by exact_mod_cast h
      have h3 : 2 ≤ n + 1 := by omega
      simp only [h, h3, if_true] at ih ⊢
      have : (1:ℝ)/((n-1)*n) = 1/((n:ℝ)-1) - 1/(((n+1:ℕ):ℝ)-1) := by
        have e1 : (n:ℝ) - 1 ≠ 0 := by linarith
        have e2 : (n:ℝ) ≠ 0 := by linarith
        rw [show ((n+1:ℕ):ℝ) - 1 = n by push_cast; ring, div_sub_div _ _ e1 e2]
        congr 1
        ring
      linarith

lemma mertens (N : ℕ) (hN : 1 ≤ N) : Real.log (Real.log N) ≤ S N + 1 := by
  let f : ℕ →* ℝ :=
    { toFun := fun n => ((n:ℝ))⁻¹
      map_one' := by simp
      map_mul' := by intro a b; push_cast; rw [mul_inv] }
  have hf : ∀ {p : ℕ}, p.Prime → ‖f p‖ < 1 := by
    intro p hp
    have : (1:ℝ) < p := by exact_mod_cast hp.one_lt
    show ‖((p:ℝ))⁻¹‖ < 1
    rw [Real.norm_of_nonneg (by positivity)]
    exact inv_lt_one_of_one_lt₀ this
  obtain ⟨h1, h2⟩ := EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric hf (N+1)
  have hH : Real.log N ≤ ∏ p ∈ (N+1).primesBelow, (1 - f p)⁻¹ := by
    have h3 := log_add_one_le_harmonic N
    have h4 : Real.log N ≤ Real.log (N+1) := by
      apply Real.log_le_log <;> [(exact_mod_cast hN); linarith]
    have h5 : (harmonic N : ℝ) ≤ ∏ p ∈ (N+1).primesBelow, (1 - f p)⁻¹ := by
      rw [← h2.tsum_eq, harmonic_eq_sum_Icc]
      push_cast
      let g : ℕ → ℝ := fun n => (n:ℝ)⁻¹
      have hs : Summable (fun m : Nat.smoothNumbers (N+1) => g m) := h2.summable
      have : ∑ i ∈ Icc 1 N, (i:ℝ)⁻¹ = ∑ m ∈ (Icc 1 N).subtype (· ∈ Nat.smoothNumbers (N+1)), g m := by
        rw [Finset.sum_subtype_of_mem (f := g)]
        intro i hi
        rw [mem_Icc] at hi
        rw [Nat.mem_smoothNumbers]
        exact ⟨by omega, fun p hp => by
          have := Nat.le_of_mem_primeFactorsList hp
          omega⟩
      rw [this]
      exact hs.sum_le_tsum _ (fun i _ => by positivity)
    push_cast at h3
    linarith
  rcases (Real.log_natCast_nonneg N).eq_or_lt with h0 | h0
  · rw [← h0, Real.log_zero]
    have : 0 ≤ S N := Finset.sum_nonneg (fun i _ => by positivity)
    linarith
  have h6 := Real.log_le_log h0 hH
  rw [Real.log_prod] at h6
  · refine h6.trans ?_
    have h7 : ∀ p ∈ (N+1).primesBelow, Real.log ((1 - f p)⁻¹) ≤ 1/(p:ℝ) + (if 2 ≤ p then (1:ℝ)/((p-1)*p) else 0) := by
      intro p hp
      have hp2 := (Nat.prime_of_mem_primesBelow hp).two_le
      have hp3 : (2:ℝ) ≤ p := by exact_mod_cast hp2
      rw [if_pos hp2]
      have e : (1 - f p)⁻¹ = 1 + 1/((p:ℝ)-1) := by
        show (1 - ((p:ℝ))⁻¹)⁻¹ = _
        have : (p:ℝ) - 1 ≠ 0 := by linarith
        have : (p:ℝ) ≠ 0 := by linarith
        field_simp
        ring
      rw [e]
      have h8 : 0 < 1/((p:ℝ)-1) := by apply one_div_pos.mpr; linarith
      have h9 := Real.log_le_sub_one_of_pos (show 0 < 1 + 1/((p:ℝ)-1) by linarith)
      have : 1/(p:ℝ) + 1/((p-1)*p) = 1/((p:ℝ)-1) := by
        have : (p:ℝ) - 1 ≠ 0 := by linarith
        have : (p:ℝ) ≠ 0 := by linarith
        field_simp
        ring
      linarith
    refine (Finset.sum_le_sum h7).trans ?_
    rw [Finset.sum_add_distrib]
    have h10 : ∑ p ∈ (N+1).primesBelow, (if 2 ≤ p then (1:ℝ)/((p-1)*p) else 0) ≤ ∑ p ∈ range (N+1), (if 2 ≤ p then (1:ℝ)/((p-1)*p) else 0) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · exact Finset.filter_subset _ _
      · intro i _ _
        split_ifs with h
        · have : (2:ℝ) ≤ i := by exact_mod_cast h
          have : (0:ℝ) ≤ i - 1 := by linarith
          positivity
        · exact le_rfl
    have h11 := tele (N+1)
    have h12 : (0:ℝ) ≤ (if 2 ≤ N+1 then 1/(((N+1:ℕ):ℝ)-1) else 0) := by
      split_ifs
      · push_cast; simp
      · exact le_rfl
    unfold S
    linarith
  · intro p hp h
    have hp3 : (1:ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primesBelow hp).one_lt
    have := inv_eq_zero.mp h
    have h9 : ((p:ℝ))⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp3
    change 1 - ((p:ℝ))⁻¹ = 0 at this
    linarith

lemma cnt (N d : ℕ) : ∑ n ∈ Icc 1 N, (if d ∣ n then (1:ℝ) else 0) = ((N / d : ℕ) : ℝ) := by
  rw [Finset.sum_boole]
  congr 1
  rw [← Nat.card_multiples' N d]
  congr 1
  ext k
  simp only [mem_filter, mem_Icc, mem_range]
  constructor
  · rintro ⟨⟨a, b⟩, c⟩; exact ⟨by omega, by omega, c⟩
  · rintro ⟨a, b, c⟩; exact ⟨⟨by omega, by omega⟩, c⟩

lemma w_eq (N n : ℕ) : (w N n : ℝ) = ∑ p ∈ (N+1).primesBelow, (if p ∣ n then (1:ℝ) else 0) := by
  rw [Finset.sum_boole]; rfl

lemma turan (N : ℕ) : ∑ n ∈ Icc 1 N, ((w N n : ℝ) - S N)^2 ≤ 3 * N * S N := by
  have hS : 0 ≤ S N := Finset.sum_nonneg (fun i _ => by positivity)
  have h1 : N * S N - N ≤ ∑ n ∈ Icc 1 N, (w N n : ℝ) := by
    simp_rw [w_eq]
    rw [Finset.sum_comm]
    simp_rw [cnt]
    have : ∀ p ∈ (N+1).primesBelow, (N:ℝ) * (1/p) - 1 ≤ ((N / p : ℕ) : ℝ) := by
      intro p hp
      have h := Nat.lt_div_mul_add (a := N) (Nat.prime_of_mem_primesBelow hp).pos
      have hp3 : (0:ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primesBelow hp).pos
      have h' : (N:ℝ) < ((N/p : ℕ):ℝ) * p + p := by exact_mod_cast h
      rw [mul_one_div, sub_le_iff_le_add, div_le_iff₀ hp3]
      linarith
    have h2 := Finset.sum_le_sum this
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at h2
    have h3 : ((N+1).primesBelow).card ≤ N := by
      have : (N+1).primesBelow ⊆ Icc 1 N := by
        intro p hp
        have := Nat.lt_of_mem_primesBelow hp
        have := (Nat.prime_of_mem_primesBelow hp).pos
        rw [mem_Icc]; omega
      simpa using Finset.card_le_card this
    have h3' : (((N+1).primesBelow).card : ℝ) ≤ N := by exact_mod_cast h3
    simp only [sum_const, nsmul_eq_mul, mul_one] at h2
    unfold S
    linarith
  have h2 : ∑ n ∈ Icc 1 N, (w N n : ℝ)^2 ≤ N * S N ^2 + N * S N := by
    simp_rw [w_eq, sq, Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    have : ∀ p ∈ (N+1).primesBelow, ∑ n ∈ Icc 1 N, ∑ q ∈ (N+1).primesBelow, ((if p ∣ n then (1:ℝ) else 0) * (if q ∣ n then (1:ℝ) else 0)) ≤ ∑ q ∈ (N+1).primesBelow, ((N:ℝ) * ((1/p) * (1/q)) + if p = q then (N:ℝ) * (1/p) else 0) := by
      intro p hp
      have pp := Nat.prime_of_mem_primesBelow hp
      rw [Finset.sum_comm]
      apply Finset.sum_le_sum
      intro q hq
      have pq := Nat.prime_of_mem_primesBelow hq
      by_cases h : p = q
      · subst h
        rw [if_pos rfl]
        have : ∀ n ∈ Icc 1 N, ((if p ∣ n then (1:ℝ) else 0) * (if p ∣ n then (1:ℝ) else 0)) = (if p ∣ n then (1:ℝ) else 0) := by
          intro n _; split_ifs <;> simp
        rw [Finset.sum_congr rfl this, cnt]
        have := @Nat.cast_div_le ℝ _ _ _ N p
        have h0 : (0:ℝ) ≤ N * ((1/p) * (1/p)) := by positivity
        have h9 : (N:ℝ) * (1/p) = N / p := by rw [mul_one_div]
        rw [h9]
        linarith
      · rw [if_neg h, add_zero]
        have : ∀ n ∈ Icc 1 N, ((if p ∣ n then (1:ℝ) else 0) * (if q ∣ n then (1:ℝ) else 0)) = (if p * q ∣ n then (1:ℝ) else 0) := by
          intro n _
          have : p * q ∣ n ↔ p ∣ n ∧ q ∣ n := by
            constructor
            · intro h; exact ⟨(Dvd.intro _ rfl).trans h, (Dvd.intro_left _ rfl).trans h⟩
            · intro h; exact Nat.Coprime.mul_dvd_of_dvd_of_dvd ((Nat.coprime_primes pp pq).mpr ‹_›) h.1 h.2
          simp only [this]
          split_ifs <;> simp_all
        rw [Finset.sum_congr rfl this, cnt]
        have := @Nat.cast_div_le ℝ _ _ _ N (p*q)
        refine this.trans (le_of_eq ?_)
        push_cast
        rw [one_div_mul_one_div, mul_one_div]
    refine (Finset.sum_le_sum this).trans (le_of_eq ?_)
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [← Finset.sum_mul]
    congr 1
    unfold S
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p hp
    rw [Finset.sum_ite_eq, if_pos hp]
  have h3 : ∑ n ∈ Icc 1 N, ((w N n : ℝ) - S N)^2 = ∑ n ∈ Icc 1 N, (w N n : ℝ)^2 - 2 * S N * ∑ n ∈ Icc 1 N, (w N n : ℝ) + N * S N ^2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    have : (N:ℝ) * S N ^2 = ∑ n ∈ Icc 1 N, S N ^2 := by simp
    rw [this, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro n _; ring
  rw [h3]
  nlinarith

lemma dlow (N n : ℕ) (hn : n ≠ 0) : 2 ^ w N n ≤ n.divisors.card := by
  rw [Nat.card_divisors hn]
  have h1 : w N n ≤ n.primeFactors.card := by
    apply Finset.card_le_card
    intro p hp
    rw [mem_filter] at hp
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primesBelow hp.1, hp.2, hn⟩
  calc 2 ^ w N n ≤ 2 ^ n.primeFactors.card := Nat.pow_le_pow_right (by norm_num) h1
    _ = ∏ p ∈ n.primeFactors, 2 := by simp
    _ ≤ _ := by
      apply Finset.prod_le_prod' 
      intro p hp
      have : n.factorization p ≠ 0 := by
        rw [← Finsupp.mem_support_iff]; exact hp
      omega

lemma badcount (N : ℕ) (d L : ℝ) (hd : 0 < d) (hd1 : d ≤ 1) (hL : L ≤ S N + 1) (hS : 2 / d ≤ S N) :
    ((#{n ∈ Icc 1 N | (w N n : ℝ) < (1 - d) * L} : ℕ) : ℝ) * (d^2 * S N) ≤ 12 * N := by
  have hSpos : 0 < S N := lt_of_lt_of_le (by positivity) hS
  have h2 : 2 ≤ d * S N := by rw [div_le_iff₀ hd] at hS; linarith
  have h1 : ((#{n ∈ Icc 1 N | (w N n : ℝ) < (1 - d) * L} : ℕ) : ℝ) * (d * S N / 2)^2 ≤ 3 * N * S N := by
    refine le_trans ?_ (turan N)
    rw [← nsmul_eq_mul]
    refine le_trans (Finset.card_nsmul_le_sum _ (fun n => ((w N n : ℝ) - S N)^2) _ ?_) ?_
    · intro n hn
      rw [mem_filter] at hn
      have h3 := hn.2
      have h4 : (1 - d) * L ≤ (1 - d) * (S N + 1) := mul_le_mul_of_nonneg_left hL (by linarith)
      have h5 : d * S N / 2 ≤ S N - w N n := by nlinarith
      have : ((w N n : ℝ) - S N)^2 = (S N - w N n)^2 := by ring
      show _ ≤ ((w N n : ℝ) - S N)^2
      rw [this]
      exact pow_le_pow_left₀ (by positivity) h5 2
    · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun i _ _ => sq_nonneg _)
  have h6 : (((#{n ∈ Icc 1 N | (w N n : ℝ) < (1 - d) * L} : ℕ) : ℝ) * (d^2 * S N)) * S N ≤ (12 * N) * S N := by
    nlinarith
  exact le_of_mul_le_mul_right h6 hSpos

lemma smallcount (N : ℕ) : #{n ∈ Icc 1 N | n * n < N} ≤ Nat.sqrt N := by
  have : {n ∈ Icc 1 N | n * n < N} ⊆ Icc 1 (Nat.sqrt N) := by
    intro n hn
    rw [mem_filter, mem_Icc] at hn
    rw [mem_Icc]
    exact ⟨hn.1.1, Nat.le_sqrt.mpr hn.2.le⟩
  simpa using Finset.card_le_card this

lemma pointwise (N n : ℕ) (d δ : ℝ) (hdδ : d ≤ δ / 2) (hd : 0 < d) (hn : 1 ≤ n) (hl : 4 ≤ Real.log N)
    (h1 : (1 - d) * Real.log (Real.log N) ≤ w N n) (h2 : N ≤ n * n) :
    (Real.log N) ^ (Real.log 2 - δ / 2) ≤
      min (n.divisors.card : ℝ) ((Real.log n) ^ (2 * Real.log 2)) := by
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have l21 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have hLL : 0 ≤ Real.log (Real.log N) := Real.log_nonneg (by linarith)
  have hpos : 0 < Real.log N := by linarith
  apply le_min
  · have h3 : ((2:ℝ) ^ w N n) ≤ n.divisors.card := by exact_mod_cast dlow N n (by omega)
    refine le_trans ?_ h3
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hpos, Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2)]
    apply Real.exp_le_exp.mpr
    have h4 : Real.log 2 * ((1 - d) * Real.log (Real.log N)) ≤ Real.log 2 * w N n :=
      mul_le_mul_of_nonneg_left h1 l2.le
    have h5 : Real.log 2 - δ/2 ≤ Real.log 2 * (1 - d) := by nlinarith
    have h6 := mul_le_mul_of_nonneg_left h5 hLL
    linarith
  · have hNpos : (0:ℝ) < N := by
      rcases Nat.eq_zero_or_pos N with h | h
      · subst h; norm_num at hl
      · exact_mod_cast h
    have hnpos : (0:ℝ) < n := by exact_mod_cast hn
    have h3 : Real.log N ≤ 2 * Real.log n := by
      have : Real.log N ≤ Real.log ((n:ℝ) * n) := Real.log_le_log hNpos (by exact_mod_cast h2)
      rw [Real.log_mul hnpos.ne' hnpos.ne'] at this
      linarith
    have h4 : Real.log N ≤ (Real.log n) ^ (2:ℝ) := by
      rw [Real.rpow_two]; nlinarith
    rw [Real.rpow_mul (by linarith)]
    calc (Real.log N) ^ (Real.log 2 - δ / 2) ≤ (Real.log N) ^ (Real.log 2) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ ≤ _ := Real.rpow_le_rpow hpos.le h4 l2.le

lemma key (c a δ : ℝ) (hc : 0 < c) (ha : 0 < a) (hδ : 0 < δ) :
    ∃ X : ℕ, ∀ x : ℕ, X ≤ x → ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 x → c * (x : ℝ) ≤ (A.card : ℝ) →
      (A.card : ℝ) * (Real.log x) ^ (a * (Real.log 2 - δ)) ≤
          ∑ n ∈ A, (min (n.divisors.card : ℝ) ((Real.log n) ^ (2 * Real.log 2))) ^ a := by
  obtain ⟨d, hd, hd1, hdδ⟩ : ∃ d : ℝ, 0 < d ∧ d ≤ 1 ∧ d ≤ δ/2 :=
    ⟨min 1 (δ/2), by positivity, min_le_left _ _, min_le_right _ _⟩
  have t0 : Filter.Tendsto (fun x : ℕ => (x:ℝ)) Filter.atTop Filter.atTop := tendsto_natCast_atTop_atTop
  have t1 := Real.tendsto_log_atTop.comp t0
  have t2 := Real.tendsto_log_atTop.comp t1
  have t3 := (tendsto_rpow_atTop (show 0 < a * (δ/2) by positivity)).comp t1
  have ev := (t0.eventually_ge_atTop ((4/c)^2)).and ((t1.eventually_ge_atTop 4).and
    ((t2.eventually_ge_atTop (2/d + 48/(c*d^2) + 1)).and ((t3.eventually_ge_atTop 2).and
      (Filter.eventually_ge_atTop 1))))
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.mp ev
  refine ⟨X, fun x hx A hA hcard => ?_⟩
  obtain ⟨e1, e2, e3, e4, e5⟩ := hX x hx
  simp only [Function.comp_apply] at e2 e3 e4
  have hxpos : (0:ℝ) < x := by exact_mod_cast e5
  have hpos : 0 < Real.log x := by linarith
  have hm := mertens x e5
  have q1 : 0 < 2/d := by positivity
  have q2 : 0 < 48/(c*d^2) := by positivity
  have hb := badcount x d (Real.log (Real.log x)) hd hd1 hm (by linarith)
  have hs := smallcount x
  set B1 := {n ∈ Icc 1 x | (w x n : ℝ) < (1 - d) * Real.log (Real.log x)}
  set B2 := {n ∈ Icc 1 x | n * n < x}
  have hb1 : (B1.card : ℝ) ≤ c * x / 4 := by
    have h1 : 48/(c*d^2) ≤ S x := by linarith
    rw [div_le_iff₀ (by positivity)] at h1
    have h2 : 48 / c ≤ d^2 * S x := by
      rw [div_le_iff₀ hc]; linarith
    have h3 : (B1.card : ℝ) * (48 / c) ≤ 12 * x := le_trans (mul_le_mul_of_nonneg_left h2 (by positivity)) hb
    rw [mul_div_assoc', div_le_iff₀ hc] at h3
    linarith
  have hb2 : (B2.card : ℝ) ≤ c * x / 4 := by
    have h1 : (B2.card : ℝ) ≤ Real.sqrt x := (Nat.cast_le.mpr hs).trans Real.nat_sqrt_le_real_sqrt
    have h2 : 4/c ≤ Real.sqrt x := Real.le_sqrt_of_sq_le e1
    rw [div_le_iff₀ hc] at h2
    have h3 := Real.mul_self_sqrt hxpos.le
    have h4 := Real.sqrt_nonneg (x:ℝ)
    nlinarith
  have hG : (A.card : ℝ) / 2 ≤ ((A \ (B1 ∪ B2)).card : ℝ) := by
    have h1 : A.card ≤ (A \ (B1 ∪ B2)).card + (B1 ∪ B2).card := by
      have := Finset.le_card_sdiff (B1 ∪ B2) A
      omega
    have h2 := Finset.card_union_le B1 B2
    have h3 : (A.card : ℝ) ≤ (A \ (B1 ∪ B2)).card + (B1.card + B2.card) := by exact_mod_cast h1.trans (by omega)
    linarith
  have hnn : ∀ n : ℕ, (0:ℝ) ≤ min (n.divisors.card : ℝ) ((Real.log n) ^ (2 * Real.log 2)) := fun n =>
    le_min (by positivity) (Real.rpow_nonneg (Real.log_natCast_nonneg n) _)
  calc (A.card : ℝ) * (Real.log x) ^ (a * (Real.log 2 - δ))
      ≤ ((A.card : ℝ) / 2) * ((Real.log x) ^ (Real.log 2 - δ/2)) ^ a := by
        rw [← Real.rpow_mul hpos.le,
          show (Real.log 2 - δ/2) * a = a * (Real.log 2 - δ) + a * (δ/2) by ring, Real.rpow_add hpos]
        have : 0 < (Real.log x) ^ (a * (Real.log 2 - δ)) := Real.rpow_pos_of_pos hpos _
        have h7 := mul_le_mul_of_nonneg_left e4 (show 0 ≤ (A.card:ℝ)/2 * (Real.log x) ^ (a * (Real.log 2 - δ)) by positivity)
        linarith
    _ ≤ ((A \ (B1 ∪ B2)).card : ℝ) * ((Real.log x) ^ (Real.log 2 - δ/2)) ^ a :=
        mul_le_mul_of_nonneg_right hG (by positivity)
    _ ≤ ∑ n ∈ A \ (B1 ∪ B2), (min (n.divisors.card : ℝ) ((Real.log n) ^ (2 * Real.log 2))) ^ a := by
        rw [← nsmul_eq_mul]
        apply Finset.card_nsmul_le_sum
        intro n hn
        rw [mem_sdiff, mem_union, not_or] at hn
        obtain ⟨hnA, hn1, hn2⟩ := hn
        have hnI := hA hnA
        have h8 : (1 - d) * Real.log (Real.log x) ≤ w x n := by
          by_contra h
          exact hn1 (mem_filter.mpr ⟨hnI, not_le.mp h⟩)
        have h9 : x ≤ n * n := by
          by_contra h
          exact hn2 (mem_filter.mpr ⟨hnI, not_le.mp h⟩)
        exact Real.rpow_le_rpow (by positivity) (pointwise x n d δ hdδ hd (mem_Icc.mp hnI).1 e2 h8 h9) ha.le
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
        (fun n _ _ => Real.rpow_nonneg (hnn n) _)

end OMA.P_mo_408961_c2

theorem OMA.solution : type_of% @OMA.S_mo_408961_c2.main := by
  intro c a δ hc ha hδ
  obtain ⟨X, hX⟩ := OMA.P_mo_408961_c2.key c a δ hc ha hδ
  refine ⟨X, fun x hx A hA hcard => ⟨hX x hx A hA hcard, (hX x hx A hA hcard).trans ?_⟩⟩
  apply Finset.sum_le_sum
  intro n _
  exact Real.rpow_le_rpow (le_min (by positivity) (Real.rpow_nonneg (Real.log_natCast_nonneg n) _))
    min_le_max ha.le
