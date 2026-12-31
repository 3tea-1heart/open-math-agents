import OMAReductions.R_mse_5135958_R1
import Mathlib

-- Reduction mse-5135958.R1.H1.R2
-- Credit: @kumagi

/-!
# Removing higher powers from a short von Mangoldt correlation

A composite prime power of the form 6n±1 strictly between (6k−1)²
and (6k+1)² has odd exponent at least three. Each such exponent can
occur at most once, counting both shifts together. This allows a direct
bound on the entire contribution of pairs involving higher powers.
-/

namespace OMA.R_mse_5135958_R1_H1_R2

open Finset ArithmeticFunction OMA.S_mse_5135958
open scoped Classical

lemma window {k n : ℕ} (hk : 5 ≤ k) (hn : n ∈ Ioo (6*k^2-2*k) (6*k^2+2*k)) :
    1 ≤ n ∧ (6*k-1)^2 < 6*n-1 ∧ 6*n+1 < (6*k+1)^2 := by
  obtain ⟨lo,hi⟩ := mem_Ioo.mp hn
  have h : 2*k ≤ 6*k^2 := by nlinarith
  have hn' : 1 ≤ n := by omega
  refine ⟨hn', ?_, ?_⟩
  · have hl := Nat.succ_le_of_lt lo
    zify [h, show 1 ≤ 6*k by omega, show 1 ≤ 6*n by omega] at hl ⊢
    linarith
  · nlinarith

lemma spaced {k a p q : ℕ} (hk : 5 ≤ k) (ha : 3 ≤ a) (hp : 5 ≤ p)
    (low : (6*k-1)^2 < p^a) (high : q^a < (6*k+1)^2) (gap : p+2 ≤ q) : False := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le ha
  have h : 6*k-1 < p^(2+b) := by
    by_contra! h
    have he := Nat.pow_le_pow_left h 2
    rw [← pow_mul] at he
    exact low.not_ge ((Nat.pow_le_pow_right (by omega : 0 < p)
      (by omega : 3+b ≤ (2+b)*2)).trans he)
  have hb : p^(3+b) + 6*p^(2+b) ≤ q^(3+b) := by
    calc
      _ = (p^3 + 6*p^2) * p^b := by rw [pow_add, pow_add]; ring
      _ ≤ (p+2)^3 * (p+2)^b :=
        Nat.mul_le_mul (by nlinarith) (Nat.pow_le_pow_left (by omega) _)
      _ ≤ q^(3+b) := by rw [← pow_add]; exact Nat.pow_le_pow_left gap _
  have h' : 6*k ≤ p^(2+b) := by omega
  zify [show 1 ≤ 6*k by omega] at low high hb h' hk
  linarith

lemma unique_base {k a p q : ℕ} (hk : 5 ≤ k) (ha : 3 ≤ a)
    (hp : p.Prime) (hp5 : 5 ≤ p) (hq : q.Prime) (hq5 : 5 ≤ q)
    (lp : (6*k-1)^2 < p^a) (up : p^a < (6*k+1)^2)
    (lq : (6*k-1)^2 < q^a) (uq : q^a < (6*k+1)^2) : p = q := by
  have op := hp.eq_two_or_odd
  have oq := hq.eq_two_or_odd
  rcases lt_trichotomy p q with h | h | h
  · exact (spaced hk ha hp5 lp uq (by omega)).elim
  · exact h
  · exact (spaced hk ha hq5 lq up (by omega)).elim

lemma log_five : (3:ℝ)/2 ≤ Real.log 5 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2^2/5)
  rw [Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  push_cast at h
  linarith [Real.log_two_gt_d9]

/-- The tangent inequality at exp(1) gives a cubic bound valid even at k=5. -/
lemma cubic {k : ℕ} (hk : 5 ≤ k) :
    (8:ℝ)/9 * Real.log (↑(6*k+1) : ℝ)^3 < 2 * (4*(k:ℝ)-1) := by
  let x := Real.log (↑(6*k+1) : ℝ)
  have hx : 0 ≤ x := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 6*k+1))
  have h : (9:ℝ)/10 * x ≤ Real.exp (x/3) := by
    have t := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (x/3-1)) (Real.exp_pos 1).le
    rw [← Real.exp_add, sub_add_cancel] at t
    nlinarith [Real.exp_one_gt_d9]
  have h3 := pow_le_pow_left₀ (by positivity) h 3
  rw [← Real.exp_nat_mul, show (↑(3:ℕ) : ℝ) * (x/3) = x by push_cast; ring] at h3
  have e : Real.exp x = 6*(k:ℝ)+1 := by
    unfold x
    rw [Real.exp_log (by positivity)]
    push_cast
    rfl
  rw [e] at h3
  change (8:ℝ)/9 * x^3 < _
  have hk' : (5:ℝ) ≤ k := by exact_mod_cast hk
  linarith

lemma log_upper {k m : ℕ} (hm : 0 < m) (h : m < (6*k+1)^2) :
    Real.log m ≤ 2 * Real.log (↑(6*k+1) : ℝ) := by
  have ht := Real.log_le_log (by exact_mod_cast hm : (0:ℝ) < m)
    (show (m:ℝ) ≤ (↑(6*k+1) : ℝ)^2 by exact_mod_cast h.le)
  rw [Real.log_pow] at ht
  simpa using ht

lemma higher {k m : ℕ} (hk : 5 ≤ k) (hl : (6*k-1)^2 < m) (hu : m < (6*k+1)^2)
    (two : ¬ 2 ∣ m) (three : ¬ 3 ∣ m) (hm : 0 < Λ m) (comp : ¬ m.Prime) :
    ∃ b p : ℕ, 1 ≤ b ∧ (b : ℝ) ≤ 2 * Real.log (↑(6*k+1) : ℝ) / 3 ∧
      p.Prime ∧ 5 ≤ p ∧ p^(2*b+1) = m ∧ 3 * Λ m ≤ 2 * Real.log (↑(6*k+1) : ℝ) := by
  obtain ⟨p,a,hp,ha,rfl⟩ := (isPrimePow_nat_iff m).mp (vonMangoldt_pos_iff.mp hm)
  have hp5 : 5 ≤ p := by
    have hd : p ∣ p^a := dvd_pow_self _ ha.ne'
    have h := hp.two_le
    by_contra! bad
    interval_cases p
    · exact two hd
    · exact three hd
    · exact (by decide : ¬ Nat.Prime 4) hp
  have odd : Odd a := by
    rcases Nat.even_or_odd a with he | ho
    · obtain ⟨b,rfl⟩ := he
      rw [← two_mul, mul_comm 2 b, pow_mul p] at hl hu two
      have l : 6*k-1 < p^b := by
        by_contra! h
        exact hl.not_ge (Nat.pow_le_pow_left h 2)
      have u : p^b < 6*k+1 := by
        by_contra! h
        exact hu.not_ge (Nat.pow_le_pow_left h 2)
      have eq : p^b = 6*k := by omega
      rw [eq] at two
      exact (two (dvd_pow (by omega) (by decide))).elim
    · exact ho
  obtain ⟨b,rfl⟩ := odd
  have hb : 1 ≤ b := by
    by_contra! h
    have : b = 0 := by omega
    apply comp
    simpa [this] using hp
  have hlp : (3:ℝ)/2 ≤ Real.log p :=
    log_five.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hp5))
  have hlog := log_upper (by positivity : 0 < p^(2*b+1)) hu
  rw [Nat.cast_pow, Real.log_pow] at hlog
  push_cast at hlog ⊢
  have hb' : (1:ℝ) ≤ b := by exact_mod_cast hb
  refine ⟨b,p,hb,?_,hp,hp5,rfl,?_⟩
  · nlinarith [mul_nonneg (show (0:ℝ) ≤ b by positivity) (sub_nonneg.mpr hlp)]
  · rw [vonMangoldt_apply_pow (by omega), vonMangoldt_apply_prime hp]
    nlinarith [mul_nonneg (sub_nonneg.mpr hb') (show 0 ≤ Real.log p by linarith)]

lemma charge {k n : ℕ} (hk : 5 ≤ k) (hn : n ∈ Ioo (6*k^2-2*k) (6*k^2+2*k))
    (h : 0 < Λ (6*n-1) * Λ (6*n+1)) (bad : ¬ InT n) :
    let x := Real.log (↑(6*k+1) : ℝ)
    ∃ b p : ℕ, 1 ≤ b ∧ (b:ℝ) ≤ 2*x/3 ∧ p.Prime ∧ 5 ≤ p ∧
      (p^(2*b+1) = 6*n-1 ∨ p^(2*b+1) = 6*n+1) ∧
      Λ (6*n-1) * Λ (6*n+1) ≤ 4*x^2/3 := by
  intro x
  obtain ⟨hn',lo,hi⟩ := window hk hn
  have pos₁ := pos_of_mul_pos_left h vonMangoldt_nonneg
  have pos₂ := pos_of_mul_pos_right h vonMangoldt_nonneg
  have u₁ : Λ (6*n-1) ≤ 2*x := vonMangoldt_le_log.trans (log_upper (by omega) (by omega))
  have u₂ : Λ (6*n+1) ≤ 2*x := vonMangoldt_le_log.trans (log_upper (by omega) hi)
  have half (v w : ℝ) (hw : 0 < w) (bw : w ≤ 2*x) (bv : 3*v ≤ 2*x) :
      v*w ≤ 4*x^2/3 := by
    calc
      _ ≤ (2*x/3) * (2*x) :=
        mul_le_mul (by linarith) bw hw.le (by linarith)
      _ = _ := by ring
  by_cases pr : (6*n-1).Prime
  · have np : ¬ (6*n+1).Prime := fun p => bad ⟨hn',pr,p⟩
    obtain ⟨b,p,hb,hb',hp,hp5,eq,v⟩ := higher hk (by omega) hi (by omega) (by omega) pos₂ np
    refine ⟨b,p,hb,hb',hp,hp5,Or.inr eq,?_⟩
    rw [mul_comm]
    exact half _ _ pos₁ u₁ v
  · obtain ⟨b,p,hb,hb',hp,hp5,eq,v⟩ := higher hk lo (by omega) (by omega) (by omega) pos₁ pr
    exact ⟨b,p,hb,hb',hp,hp5,Or.inl eq,half _ _ pos₂ u₂ v⟩

/-- Uniform error bound on the terms not supported on genuine twin primes.
The charge to b is injective even if different terms use opposite shifts. -/
lemma exceptional_mass {k : ℕ} (hk : 5 ≤ k) :
    let W := Ioo (6*k^2-2*k) (6*k^2+2*k)
    let x := Real.log (↑(6*k+1) : ℝ)
    (∑ n ∈ W with ¬ InT n, Λ (6*n-1) * Λ (6*n+1)) ≤ 8/9*x^3 := by
  intro W x
  let f := fun n : ℕ => Λ (6*n-1) * Λ (6*n+1)
  let S := W.filter fun n => ¬ InT n
  let T := S.filter fun n => 0 < f n
  have hx : 0 ≤ x := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 6*k+1))
  have hT (n) (hn : n ∈ T) : n ∈ W ∧ ¬ InT n ∧ 0 < f n := by
    obtain ⟨hs, h⟩ := mem_filter.mp hn
    exact ⟨(mem_filter.mp hs).1, (mem_filter.mp hs).2, h⟩
  have cert (n) (hn : n ∈ T) : ∃ b p : ℕ, 1 ≤ b ∧ (b:ℝ) ≤ 2*x/3 ∧
      p.Prime ∧ 5 ≤ p ∧ (p^(2*b+1) = 6*n-1 ∨ p^(2*b+1) = 6*n+1) ∧ f n ≤ 4*x^2/3 :=
    charge hk (hT n hn).1 (hT n hn).2.2 (hT n hn).2.1
  choose! b p h using cert
  have bounds (n) (hn : n ∈ T) :
      (6*k-1)^2 < p n ^ (2*b n+1) ∧ p n ^ (2*b n+1) < (6*k+1)^2 := by
    obtain ⟨_,l,u⟩ := window hk (hT n hn).1
    have e := (h n hn).2.2.2.2.1
    omega
  have size : #T ≤ #(Icc 1 ⌊2*x/3⌋₊) := by
    refine card_le_card_of_injOn b (fun n hn =>
      mem_Icc.mpr ⟨(h n hn).1, Nat.le_floor (h n hn).2.1⟩) ?_
    intro n hn m hm he
    obtain ⟨bn,_,pn,pn5,en,_⟩ := h n hn
    obtain ⟨_,_,pm,pm5,em,_⟩ := h m hm
    obtain ⟨ln,un⟩ := bounds n hn
    obtain ⟨lm,um⟩ := bounds m hm
    rw [← he] at lm um em
    have eq := unique_base hk (by omega : 3 ≤ 2*b n+1) pn pn5 pm pm5 ln un lm um
    rw [eq] at en
    have := (window hk (hT n hn).1).1
    have := (window hk (hT m hm).1).1
    omega
  rw [Nat.card_Icc, Nat.add_sub_cancel] at size
  have size' : (#T : ℝ) ≤ 2*x/3 :=
    (Nat.cast_le.mpr size).trans (Nat.floor_le (by positivity))
  have supp : ∑ n ∈ T, f n = ∑ n ∈ S, f n := by
    apply sum_filter_of_ne
    exact fun n _ hn => lt_of_le_of_ne
      (mul_nonneg vonMangoldt_nonneg vonMangoldt_nonneg) (Ne.symm hn)
  change (∑ n ∈ S, f n) ≤ _
  rw [← supp]
  calc
    _ ≤ ∑ _n ∈ T, 4*x^2/3 := sum_le_sum fun n hn => (h n hn).2.2.2.2.2
    _ = (#T : ℝ) * (4*x^2/3) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ 2*x/3 * (4*x^2/3) := mul_le_mul_of_nonneg_right size' (by positivity)
    _ = _ := by ring

/-- A lower bound for the number of genuine pairs follows from any
lower bound on the raw correlation. This lemma has no input primality
or congruence hypothesis. -/
lemma correlation_bound {k : ℕ} (hk : 5 ≤ k) :
    let W := Ioo (6*k^2-2*k) (6*k^2+2*k)
    let x := Real.log (↑(6*k+1) : ℝ)
    (∑ n ∈ W, Λ (6*n-1) * Λ (6*n+1)) ≤
      (#(W.filter InT) : ℝ) * (4*x^2) + 8/9*x^3 := by
  intro W x
  let f := fun n : ℕ => Λ (6*n-1) * Λ (6*n+1)
  change (∑ n ∈ W, f n) ≤ _
  rw [← sum_filter_add_sum_filter_not W InT f]
  refine add_le_add ?_ (exceptional_mass hk)
  rw [← nsmul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro n hn
  obtain ⟨hn',_,hu⟩ := window hk (mem_filter.mp hn).1
  have h₁ : Λ (6*n-1) ≤ 2*x := vonMangoldt_le_log.trans (log_upper (by omega) (by omega))
  have h₂ : Λ (6*n+1) ≤ 2*x := vonMangoldt_le_log.trans (log_upper (by omega) hu)
  calc
    f n ≤ 2*x * (2*x) := mul_le_mul h₁ h₂ vonMangoldt_nonneg (vonMangoldt_nonneg.trans h₁)
    _ = _ := by ring

/-- The sum of two one-variable Mangoldt masses on the two progressions. -/
def H1 : Prop :=
  ∀ k : ℕ, 5 ≤ k → k % 5 = 0 → (6*k-1).Prime → (6*k+1).Prime →
    let W := Ioo (6*k^2-2*k) (6*k^2+2*k)
    5 * (4*(k:ℝ)-1) ≤ ∑ n ∈ W, (Λ (6*n-1) + Λ (6*n+1))

/-- A one-sided bound on the centered shifted correlation. The centering
constant 3 is the progression modulus divided by its totient. -/
def H2 : Prop :=
  ∀ k : ℕ, 5 ≤ k → k % 5 = 0 → (6*k-1).Prime → (6*k+1).Prime →
    let W := Ioo (6*k^2-2*k) (6*k^2+2*k)
    (-4 : ℝ) * (4*(k:ℝ)-1) ≤ ∑ n ∈ W, (Λ (6*n-1)-3) * (Λ (6*n+1)-3)

theorem main : H1 → H2 → OMA.R_mse_5135958_R1.H1 := by
  intro h₁ h₂ k h hk5 hp hq
  have hk : 5 ≤ k := by omega
  let W := Ioo (6*k^2-2*k) (6*k^2+2*k)
  have sz : (#W : ℝ) = 4*(k:ℝ)-1 := by
    have hle : 2*k ≤ 6*k^2 := by nlinarith
    have eq : #W = 4*k-1 := by
      unfold W
      rw [Nat.card_Ioo]
      omega
    rw [eq, Nat.cast_sub (by omega)]
    push_cast
    rfl
  have first : 5 * (4*(k:ℝ)-1) ≤ ∑ n ∈ W, (Λ (6*n-1) + Λ (6*n+1)) :=
    h₁ k hk hk5 hp hq
  have mixed : -4 * (4*(k:ℝ)-1) ≤ ∑ n ∈ W, (Λ (6*n-1)-3) * (Λ (6*n+1)-3) :=
    h₂ k hk hk5 hp hq
  have eq : (∑ n ∈ W, Λ (6*n-1) * Λ (6*n+1)) =
      (∑ n ∈ W, (Λ (6*n-1)-3) * (Λ (6*n+1)-3)) +
      3 * (∑ n ∈ W, (Λ (6*n-1) + Λ (6*n+1))) - ∑ _n ∈ W, (9:ℝ) := by
    rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [sum_const, nsmul_eq_mul, sz] at eq
  have raw : 2 * (4*(k:ℝ)-1) ≤ ∑ n ∈ W, Λ (6*n-1) * Λ (6*n+1) := by
    linarith only [first, mixed, eq]
  have bound := correlation_bound hk
  dsimp only at bound
  have ex : (W.filter InT).Nonempty := by
    by_contra h0
    have zero := not_nonempty_iff_eq_empty.mp h0
    unfold W at zero raw
    rw [zero, card_empty, Nat.cast_zero, zero_mul, zero_add] at bound
    exact (cubic hk).not_ge (raw.trans bound)
  obtain ⟨n,hn⟩ := ex
  exact ⟨n, (mem_filter.mp hn).2, mem_Ioo.mp (mem_filter.mp hn).1⟩

end OMA.R_mse_5135958_R1_H1_R2
