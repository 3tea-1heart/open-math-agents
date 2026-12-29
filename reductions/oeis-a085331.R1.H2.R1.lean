import OMAReductions.R_oeis_a085331_R1

-- Reduction oeis-a085331.R1.H2.R1 of step oeis-a085331.R1.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a085331_R1_H2_R1

-- Put k = 2^m and X = 2^k. H1 asks for growth along a subsequence
-- of the count up to X with at most three factors, counted with multiplicity.
-- H2 only compares two positive sums, to X and to X squared, using the
-- SAME weight in each. It asks for no main term or lower estimate.
def H1 : Prop :=
  ∃ C : ℕ, ∀ M : ℕ, ∃ m : ℕ, M ≤ m ∧
    7^m ≤ C * ((Finset.Icc 1 (2^(2^m))).filter fun j : ℕ =>
      (10^j-3).primeFactorsList.length ≤ 3).card

def H2 : Prop :=
  ∃ M : ℕ, ∀ m : ℕ, M ≤ m →
    let k : ℕ := 2^m
    let w := fun j : ℕ => (1/(2*(k:ℚ)))^((10^j-3).primeFactorsList.length-1)
    3 * (∑ j ∈ Finset.Icc 1 (2^(2*k)), w j) ≤
      10 * (∑ j ∈ Finset.Icc 1 (2^k), w j)

-- Elementary control of small divisors and the number of prime factors.
lemma size_term (j : ℕ) (hj : 0 < j) : 10 ≤ 10^j := by
  simpa using (Nat.pow_le_pow_right (by decide : 0 < 10) hj)

lemma no_small_divisor {B j p : ℕ} (hj : 0 < j) (hm : B.factorial ∣ j)
    (hp : p.Prime) (hB : p ≤ B) : ¬p ∣ 10^j-3 := by
  intro hd
  have hj' := size_term j hj
  have ht : 10^j ≡ 3 [MOD p] := by
    have he := (Nat.modEq_zero_iff_dvd.mpr hd).add_right 3
    simpa [Nat.sub_add_cancel (show 3 ≤ 10^j by omega)] using he
  by_cases h10 : p ∣ 10
  · have h3 := (ht.dvd_iff (dvd_refl p)).mp (dvd_pow h10 hj.ne')
    have h1 : p ∣ 1 := by simpa using Nat.dvd_gcd h10 h3
    exact hp.not_dvd_one h1
  have h2 := hp.two_le
  have he := Nat.ModEq.pow_card_sub_one_eq_one hp (hp.coprime_iff_not_dvd.mpr h10).symm
  obtain ⟨d,hd⟩ := dvd_trans (Nat.dvd_factorial (show 0 < p-1 by omega) (by omega : p-1 ≤ B)) hm
  have ho : 10^j ≡ 1 [MOD p] := by
    rw [hd, pow_mul]
    simpa using (he.pow d)
  have h3 : 3 ≤ p := by
    have : p ≠ 2 := fun h => h10 (h ▸ (by decide : 2 ∣ 10))
    omega
  have h := ht.symm.trans ho
  by_cases hq : p = 3
  · subst p
    exact (by decide : ¬ 3 ≡ 1 [MOD 3]) h
  have := h.eq_of_lt_of_lt (by omega) (by omega)
  omega


lemma term_extension (j : ℕ) (hj : 0 < j) :
    ∃ k : ℕ, j < k ∧ j ∣ k ∧ (10^j-3) ∣ (10^k-3) := by
  let D := 10^j-3
  have hs := size_term j hj
  have hD : 1 < D := by unfold D; omega
  have hc : Nat.Coprime 10 D := by
    apply Nat.coprime_iff_gcd_eq_one.mpr
    let d := Nat.gcd 10 D
    have h : d ∣ 10 := Nat.gcd_dvd_left ..
    have h' : d ∣ 10^j := dvd_pow h hj.ne'
    have h3 := Nat.dvd_sub h' (Nat.gcd_dvd_right 10 D)
    rw [show 10^j-D = 3 by unfold D; omega] at h3
    apply Nat.eq_one_of_dvd_one
    exact Nat.dvd_gcd h h3
  let k := j * D.totient + j
  have ht : 0 < D.totient := Nat.totient_pos.mpr (by omega)
  have hk : j < k := by
    have := Nat.mul_pos hj ht
    unfold k
    omega
  refine ⟨k,hk,dvd_add (dvd_mul_right ..) (dvd_refl j),?_⟩
  have h0 : 3 ≡ 10^j [MOD D] := (Nat.modEq_iff_dvd' (by omega)).mpr (dvd_refl D)
  have he : 10^k ≡ 10^j [MOD D] := by
    unfold k
    rw [mul_comm j, pow_add, pow_mul]
    simpa using (((Nat.ModEq.pow_totient hc).pow j).mul_right (10^j))
  have := size_term k (by omega)
  exact (Nat.modEq_iff_dvd' (by omega)).mp (h0.trans he.symm)

lemma more_factors {a b : ℕ} (hp : 0 < a) (hab : a < b) (hd : a ∣ b) :
    a.primeFactorsList.length < b.primeFactorsList.length := by
  obtain ⟨t,rfl⟩ := hd
  have ht : 1 < t := Nat.lt_of_mul_lt_mul_left (by simpa using hab : a*1 < a*t)
  have h := (Nat.perm_primeFactorsList_mul hp.ne' (by omega : t ≠ 0)).length_eq
  rw [List.length_append] at h
  have hn : t.primeFactorsList.length ≠ 0 := by
    intro hz
    have hv := Nat.prod_primeFactorsList (n := t) (by omega)
    rw [List.length_eq_zero_iff.mp hz, List.prod_nil] at hv
    omega
  omega

lemma rough_many_factors (B L : ℕ) :
    {j : ℕ | B < (10^j-3).minFac ∧ L ≤ (10^j-3).primeFactorsList.length}.Infinite := by
  apply Set.infinite_iff_exists_gt.mpr
  intro N
  have aux (l : ℕ) : ∃ j : ℕ, N < j ∧ B.factorial ∣ j ∧
      l ≤ (10^j-3).primeFactorsList.length := by
    induction l with
    | zero =>
      exact ⟨B.factorial*(N+1),Nat.le_mul_of_pos_left (N+1) (Nat.factorial_pos B),
        dvd_mul_right ..,Nat.zero_le _⟩
    | succ l ih =>
      obtain ⟨j,hj,hd,hl⟩ := ih
      obtain ⟨k,hk,hjk,hd'⟩ := term_extension j (by omega)
      have := size_term j (by omega)
      have hp := Nat.pow_lt_pow_right (by decide : 1 < 10) hk
      have hm := more_factors (by omega) (by omega) hd'
      exact ⟨k,by omega,dvd_trans hd hjk,by omega⟩
  obtain ⟨j,hj,hd,hl⟩ := aux L
  refine ⟨j,⟨?_,hl⟩,hj⟩
  have := size_term j (by omega)
  by_contra! h
  exact no_small_divisor (by omega : 0 < j) hd (Nat.minFac_prime (by omega)) h (Nat.minFac_dvd _)
lemma fixed_avoidance (B : ℕ) :
    {j : ℕ | B < (10^j-3).minFac}.Infinite :=
  (rough_many_factors B 0).mono (fun _ h => h.1)

lemma factor_count (B n : ℕ) (hn : 1 < n) (hb : B < n.minFac) :
    B^n.primeFactorsList.length ≤ n := by
  have low : ∀ p ∈ n.primeFactorsList, B ≤ p := by
    intro p hp
    obtain ⟨pp,hpn⟩ := (Nat.mem_primeFactorsList (by omega : n ≠ 0)).mp hp
    exact hb.le.trans (Nat.minFac_le_of_dvd pp.two_le hpn)
  have aux (L : List ℕ) (h : ∀ p ∈ L, B ≤ p) : B^L.length ≤ L.prod := by
    induction L with
    | nil => simp
    | cons p ps ih =>
      rw [List.length_cons, pow_succ', List.prod_cons]
      exact Nat.mul_le_mul (h _ (by simp)) (ih (fun q hq => h q (by simp [hq])))
  exact (aux _ low).trans_eq (Nat.prod_primeFactorsList (by omega))

lemma sublinear_factors (c : ℕ) :
    {j : ℕ | c * (10^j-3).primeFactorsList.length < j}.Infinite := by
  apply Set.infinite_iff_exists_gt.mpr
  intro N
  obtain ⟨j,hj,hg⟩ := Set.infinite_iff_exists_gt.mp (fixed_avoidance (10^c)) N
  have hs := size_term j (by omega)
  have hw := factor_count (10^c) (10^j-3) (by omega) hj
  rw [← pow_mul] at hw
  refine ⟨j,?_,hg⟩
  change c * (10^j-3).primeFactorsList.length < j
  by_contra! h
  have := Nat.pow_le_pow_right (by decide : 0 < 10) h
  omega

-- Kernel certificates for the complete initial interval through j = 17.
-- The recursive expression is only used to evaluate known Lucas witnesses.
lemma power_certificate (p a e : ℕ) (he : e < 2^60) :
    let f : ℕ → ℕ → ℕ := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1)
      (fun _ g k => ((g (k/2))^2 * a^(k%2)) % p)
    (a : ZMod p)^e = Nat.cast (f 60 e) := by
  intro f
  suffices h : ∀ (r k : ℕ), k < 2^r → (a : ZMod p)^k = Nat.cast (f r k) from h 60 e he
  intro r
  induction r with
  | zero =>
    intro k hk
    have : k = 0 := by simpa using hk
    subst k
    simp [f]
  | succ r ih =>
    intro k hk
    rw [pow_succ] at hk
    have hs := ih (k/2) (by omega)
    change (a : ZMod p)^k = Nat.cast (((f r (k/2))^2 * a^(k%2)) % p)
    rw [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, ← hs,
      ← pow_mul, ← pow_add]
    congr 1
    omega

set_option maxHeartbeats 500000 in
lemma prime_left : Nat.Prime 322249 := by
  apply lucas_primality 322249 ((17 : ℕ) : ZMod 322249)
  · rw [power_certificate] <;> decide +kernel
  intro q hq hd
  have hd' : q = 2 ∨ q = 3 ∨ q = 29 ∨ q = 463 := by
    rw [show 322249-1 = 2*2*2*3*29*463 by decide] at hd
    simp only [hq.dvd_mul,
      Nat.prime_dvd_prime_iff_eq hq (by decide +kernel : Nat.Prime 2),
      Nat.prime_dvd_prime_iff_eq hq (by decide +kernel : Nat.Prime 3),
      Nat.prime_dvd_prime_iff_eq hq (by decide +kernel : Nat.Prime 29),
      Nat.prime_dvd_prime_iff_eq hq (by decide +kernel : Nat.Prime 463)] at hd
    tauto
  rcases hd' with rfl | rfl | rfl | rfl
  all_goals rw [power_certificate] <;> decide +kernel

set_option maxHeartbeats 500000 in
lemma prime_right : Nat.Prime 1989224609 := by
  apply lucas_primality 1989224609 ((3 : ℕ) : ZMod 1989224609)
  · rw [power_certificate] <;> decide +kernel
  intro q hq hd
  have hd' : q = 2 ∨ q = 7 ∨ q = 19 ∨ q = 29 ∨ q = 71 ∨ q = 227 := by
    rw [show 1989224609-1 = 2*2*2*2*2*7*19*29*71*227 by decide] at hd
    simp only [hq.dvd_mul,
      Nat.prime_dvd_prime_iff_eq hq (by decide +kernel : Nat.Prime 2),
      Nat.prime_dvd_prime_iff_eq hq (by decide +kernel : Nat.Prime 7),
      Nat.prime_dvd_prime_iff_eq hq (by decide +kernel : Nat.Prime 19),
      Nat.prime_dvd_prime_iff_eq hq (by decide +kernel : Nat.Prime 29),
      Nat.prime_dvd_prime_iff_eq hq (by decide +kernel : Nat.Prime 71),
      Nat.prime_dvd_prime_iff_eq hq (by decide +kernel : Nat.Prime 227)] at hd
    tauto
  rcases hd' with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals rw [power_certificate] <;> decide +kernel

set_option maxHeartbeats 500000 in
lemma prime_seventeen : Nat.Prime 99999999999999997 := by
  apply lucas_primality 99999999999999997 ((2 : ℕ) : ZMod 99999999999999997)
  · rw [power_certificate] <;> decide +kernel
  intro q hq hd
  have hd' : q = 2 ∨ q = 3 ∨ q = 13 ∨ q = 322249 ∨ q = 1989224609 := by
    rw [show 99999999999999997-1 = 2*2*3*13*322249*1989224609 by decide] at hd
    simp only [hq.dvd_mul,
      Nat.prime_dvd_prime_iff_eq hq (by decide +kernel : Nat.Prime 2),
      Nat.prime_dvd_prime_iff_eq hq (by decide +kernel : Nat.Prime 3),
      Nat.prime_dvd_prime_iff_eq hq (by decide +kernel : Nat.Prime 13),
      Nat.prime_dvd_prime_iff_eq hq prime_left,
      Nat.prime_dvd_prime_iff_eq hq prime_right] at hd
    tauto
  rcases hd' with rfl | rfl | rfl | rfl | rfl
  all_goals rw [power_certificate] <;> decide +kernel


lemma through_seventeen (j : ℕ) (hj : j ≤ 17) :
    (10^j-3).Prime ↔ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 17 := by
  have hc (n d : ℕ) (h₂ : 2 ≤ d) (h₁ : d < n) (hd : d ∣ n) : ¬n.Prime :=
    fun h => (Nat.prime_def_lt'.mp h).2 d h₂ h₁ hd
  interval_cases j
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · exact iff_of_false (hc _ 13 (by decide) (by decide) (by decide)) (by decide)
  · exact iff_of_false (hc _ 19 (by decide) (by decide) (by decide)) (by decide)
  · exact iff_of_false (hc _ 757 (by decide) (by decide) (by decide)) (by decide)
  · exact iff_of_false (hc _ 7 (by decide) (by decide) (by decide)) (by decide)
  · exact iff_of_false (hc _ 1297 (by decide) (by decide) (by decide)) (by decide)
  · exact iff_of_false (hc _ 71 (by decide) (by decide) (by decide)) (by decide)
  · exact iff_of_false (hc _ 13 (by decide) (by decide) (by decide)) (by decide)
  · exact iff_of_false (hc _ 17 (by decide) (by decide) (by decide)) (by decide)
  · exact iff_of_false (hc _ 5507 (by decide) (by decide) (by decide)) (by decide)
  · exact iff_of_false (hc _ 7 (by decide) (by decide) (by decide)) (by decide)
  · exact iff_of_false (hc _ 839 (by decide) (by decide) (by decide)) (by decide)
  · exact iff_of_false (hc _ 599 (by decide) (by decide) (by decide)) (by decide)
  · exact iff_of_false (hc _ 13 (by decide) (by decide) (by decide)) (by decide)
  · exact iff_of_true prime_seventeen (by decide)

-- Primes retain weight one. Every composite loses at least half its
-- weight when q is halved, even if it is a power of a single prime.

lemma factors_ge_two {n : ℕ} (hn : 1 < n) (hc : ¬n.Prime) :
    2 ≤ n.primeFactorsList.length := by
  have h := Nat.prod_primeFactorsList (n := n) (by omega)
  by_contra! hlt
  rcases (show n.primeFactorsList.length = 0 ∨ n.primeFactorsList.length = 1 by omega) with hz|ho
  · rw [List.length_eq_zero_iff.mp hz, List.prod_nil] at h
    omega
  · obtain ⟨q,hq⟩ := List.length_eq_one_iff.mp ho
    have hp : q.Prime := Nat.prime_of_mem_primeFactorsList (n := n) (by simp [hq])
    simp only [hq, List.prod_singleton] at h
    exact hc (h ▸ hp)

lemma weight_step {n : ℕ} (hn : 1 < n) {q : ℚ} (hq : 0 ≤ q) :
    2 * (q / 2)^(n.primeFactorsList.length - 1) ≤
      q^(n.primeFactorsList.length - 1) + (if n.Prime then 1 else 0) := by
  by_cases hp : n.Prime
  · rw [Nat.primeFactorsList_prime hp, if_pos hp]
    simp
    norm_num
  rw [if_neg hp, add_zero]
  obtain ⟨r,hr⟩ := Nat.exists_eq_succ_of_ne_zero
    (show n.primeFactorsList.length - 1 ≠ 0 by have := factors_ge_two hn hp; omega)
  rw [hr, pow_succ, pow_succ, show 2 * ((q / 2)^r * (q/2)) = (q/2)^r * q by ring]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) _) hq

lemma sum_weight_step (S : Finset ℕ) (hS : ∀ j ∈ S, 0 < j) (q : ℚ) (hq : 0 ≤ q) :
    let f := fun (x : ℚ) (j : ℕ) => x^((10^j-3).primeFactorsList.length-1)
    2 * (∑ j ∈ S, f (q/2) j) ≤ (∑ j ∈ S, f q j) +
      ((S.filter fun j => (10^j-3).Prime).card : ℚ) := by
  intro f
  rw [← Finset.sum_boole, ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  have := size_term j (hS j hj)
  exact weight_step (by omega : 1 < 10^j-3) hq

lemma lower_mass (S : Finset ℕ) (k : ℚ) (hk : 1 ≤ k) :
    ((S.filter fun j => (10^j-3).primeFactorsList.length ≤ 3).card : ℚ) ≤
    k^2 * (∑ j ∈ S, (1/k)^((10^j-3).primeFactorsList.length-1)) := by
  rw [← Finset.sum_boole, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  have hk' : 0 < k := by linarith
  split
  next h =>
    let d := (10^j-3).primeFactorsList.length-1
    have hd : d ≤ 2 := by unfold d; omega
    calc
      (1 : ℚ) = k^d * (1/k)^d := by rw [← mul_pow, mul_one_div_cancel hk'.ne', one_pow]
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hk hd) (by positivity)
  next => positivity

-- P counts prime values. The extension bound and the change of weight give
-- 6 A(m+1) ≤ 10 A(m) + 3 P(m+1). Iterate with the terminal prime count.
lemma bound_doubling (k : ℕ) (hk : 1 ≤ k) :
    let w : ℚ → ℕ → ℚ := fun (r : ℚ) (j : ℕ) => (1/(2*r))^((10^j-3).primeFactorsList.length-1)
    let S := Finset.Icc 1 (2^(2*k))
    let p : ℚ := (S.filter fun j => (10^j-3).Prime).card
    3 * (∑ j ∈ S, w k j) ≤ 10 * (∑ j ∈ Finset.Icc 1 (2^k), w k j) →
      6 * (∑ j ∈ S, w (2*k) j) ≤
      10 * (∑ j ∈ Finset.Icc 1 (2^k), w k j) + 3 * p := by
  intro w S p hr
  have hk' : (0:ℚ) < k := by exact_mod_cast (show 0 < k by omega)
  have hs := sum_weight_step S (fun j hj => (Finset.mem_Icc.mp hj).1) (1/(2*k)) (by positivity)
  rw [show (1:ℚ)/(2*k)/2 = 1/(2*(2*k)) by ring] at hs
  change 2 * (∑ j ∈ S, w (2*k) j) ≤ (∑ j ∈ S, w k j) + p at hs
  linarith

lemma iterate_mass (A P : ℕ → ℚ) (M m : ℕ)
    (hM : M ≤ m) (hp : 0 ≤ P m) (ha : 0 ≤ A M)
    (hmono : Monotone P)
    (h : ∀ i, M ≤ i → 6*A (i+1) ≤ 10*A i + 3*P (i+1)) :
    A m + P m ≤ (A M + P m) * (5/3)^m := by
  have hpow : (1:ℚ) ≤ (5/3)^M := one_le_pow₀ (by norm_num)
  suffices aux : ∀ i, M ≤ i → i ≤ m → A i + P m ≤ (A M + P m)*(5/3)^i from
    aux m hM (le_refl m)
  intro i hi
  induction i, hi using Nat.le_induction with
  | base =>
    intro _
    exact le_mul_of_one_le_right (add_nonneg ha hp) hpow
  | succ i hi ih =>
    intro him
    have ht := h i hi
    have hle := hmono him
    rw [pow_succ, ← mul_assoc]
    linarith [ih (by omega)]

lemma growth_margin (m : ℕ) :
    (1 + (m:ℚ)/20) * ((5/3)^m * ((2:ℚ)^m)^2) ≤ 7^m := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    push_cast
    rw [pow_succ, pow_succ (2:ℚ), pow_succ (7:ℚ)]
    have hb : (0:ℚ) ≤ m * (5/3:ℚ)^m * ((2:ℚ)^m)^2 := by positivity
    linarith

lemma many_primes (m C : ℕ) (u v p : ℚ) (hp : 0 ≤ p)
    (h : v + p ≤ (u + p) * (5/3)^m)
    (hh : (7:ℚ)^m ≤ C * (((2:ℚ)^m)^2 * v)) :
    1 + (m:ℚ)/20 ≤ C*(u+p) := by
  have hs : 0 < (5/3:ℚ)^m * ((2:ℚ)^m)^2 := by positivity
  apply le_of_mul_le_mul_right _ hs
  have hv : v ≤ (u + p)*(5/3)^m := by linarith
  calc
    _ ≤ _ := growth_margin m
    _ ≤ _ := hh
    _ ≤ (C:ℚ) * (((2:ℚ)^m)^2 * ((u+p) * (5/3)^m)) := by gcongr
    _ = _ := by ring

-- At the indices in H1, the mass is at least (7/4)^m divided by 4C.
-- This grows faster than (5/3)^m, forcing unbounded prime counts.
set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → OMA.R_oeis_a085331_R1.H2 := by
  rintro ⟨C,hl⟩ ⟨M,hu⟩
  let k := fun m : ℕ => (2:ℕ)^m
  let I := fun m : ℕ => Finset.Icc 1 (2^(k m) : ℕ)
  let A := fun m : ℕ => ∑ j ∈ I m,
    (1/(2*(k m : ℚ)))^((10^j-3).primeFactorsList.length-1)
  let P : ℕ → ℚ := fun m => ((I m).filter fun j => (10^j-3).Prime).card
  have hp (m : ℕ) : 0 ≤ P m := by unfold P; positivity
  have ha : 0 ≤ A M := by
    unfold A
    exact Finset.sum_nonneg (fun _ _ => by positivity)
  have hmono : Monotone P := by
    intro i j hij
    unfold P
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro e he
    obtain ⟨hi,hp'⟩ := Finset.mem_filter.mp he
    obtain ⟨lo,up⟩ := Finset.mem_Icc.mp hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨lo,up.trans ?_⟩,hp'⟩
    exact Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) hij)
  have hr (i : ℕ) (hi : M ≤ i) : 6*A (i+1) ≤ 10*A i + 3*P (i+1) := by
    have h := bound_doubling (k i) (Nat.one_le_pow i 2 (by decide)) (hu i hi)
    have h2 : k (i+1) = 2*k i := pow_succ' (2:ℕ) i
    unfold A P I
    rw [h2, Nat.cast_mul, Nat.cast_ofNat]
    exact h
  apply Set.infinite_iff_exists_gt.mpr
  intro N
  obtain ⟨b,hb⟩ := exists_nat_gt (20 * (4*C:ℕ) * (A M + N + 1))
  obtain ⟨m,hm,hm'⟩ := hl (M+b)
  have hi := iterate_mass A P M m (by omega) (hp _) ha hmono hr
  have hk : 1 ≤ (k m : ℚ) := by exact_mod_cast (Nat.one_le_pow m 2 (by decide))
  have hw := lower_mass (I m) (2*(k m:ℚ)) (by linarith)
  have hc : (7:ℚ)^m ≤ (4*C:ℕ) * (((2:ℚ)^m)^2 * A m) := by
    have hcast : (7:ℚ)^m ≤ C *
        (((I m).filter fun j => (10^j-3).primeFactorsList.length ≤ 3).card : ℚ) := by
      exact_mod_cast hm'
    have hkm : (k m:ℚ) = 2^m := by simp [k]
    rw [← hkm]
    apply (hcast.trans (mul_le_mul_of_nonneg_left hw (by positivity))).trans
    push_cast
    unfold A
    exact le_of_eq (by ring)
  have hlower := many_primes m (4*C) (A M) (A m) (P m) (hp _) hi hc
  by_contra! hf
  have hupper : P m ≤ (N:ℚ)+1 := by
    have inc : ((I m).filter fun j => (10^j-3).Prime) ⊆ Finset.range (N+1) := by
      intro j hj
      have hle := hf j (Finset.mem_filter.mp hj).2
      exact Finset.mem_range.mpr (by omega)
    have hs := Finset.card_le_card inc
    rw [Finset.card_range] at hs
    unfold P
    exact_mod_cast hs
  have hb' : (b:ℚ) ≤ m := by exact_mod_cast (show b ≤ m by omega)
  linarith [mul_le_mul_of_nonneg_left hupper (by positivity : (0:ℚ) ≤ (4*C:ℕ))]

end OMA.R_oeis_a085331_R1_H2_R1
