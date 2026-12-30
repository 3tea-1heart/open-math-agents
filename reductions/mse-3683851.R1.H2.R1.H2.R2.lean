import OMAReductions.R_mse_3683851_R1_H2_R1

-- Reduction mse-3683851.R1.H2.R1.H2.R2 of step mse-3683851.R1.H2.R1.H2
-- Credit: @winsid96

/-!
Write K = k−1 and L = lcm(1,...,K). For k ≥ 12 and n > k², the lemma
cutoff proves the weak Grimm bound for (Q+1)n > L whenever Q = 1, or
K ≥ 4096 and 2Q² ≤ K. Thus the parent cutoff L falls to L/2 in general
and to L/(1+⌊√(K/2)⌋) for long runs. Compositeness is unnecessary here.

Assign to each term an odd prime whose full power there exceeds K, if
possible. Such primes cannot repeat. Since 2 is available, failure leaves
two terms x,y with odd parts dividing L. The one with smaller 2-adic
valuation divides L, say L = qx. Then q ≤ Q. Two divisors would force
n² ≤ KL, so y = 2^b u with u odd and 2^b > K.

Let r be their distance and t = 2^a the largest power of two up to K.
Then qr = tz for some z < 2q. Because qz ≤ K, z divides x. Also u divides
qr, hence z and x, so u divides r. Since r divides tx and therefore ty,
r/u divides 2^(a+b). This forces y = r 2^d and L = tz(2^d ± 1).

Modulo 3 and 5 only the minus sign is possible. For K ≥ 23 the periods
modulo 17 and 23 imply 88 ∣ d. Lifting the exponent at 3 and 5 gives
K² < 3zd. This contradicts 2^d ≤ L ≤ K^K, using z = 1 or the estimate
3z(⌊log₂ K⌋+1) ≤ K for K ≥ 4096 and z² ≤ 2K. Smaller K use a common
multiple up to 22. H1 and H2 separate the two possible divisor counts
in the remaining composite runs.
-/

namespace OMA.R_mse_3683851_R1_H2_R1_H2_R2

open Finset

def H1 : Prop :=
  ∀ n k : ℕ, (∀ i < k, 1 < n+i ∧ ¬ (n+i).Prime) → k^2 < n → 12 ≤ k →
    let L := (Icc 1 (k-1)).lcm id
    2*n ≤ L → n^2 ≤ (k-1)*L →
    ∀ i j : ℕ, i < k → j < k → i ≠ j → n+i ∣ L → n+j ∣ L →
    k ≤ (∏ a ∈ range k, (n+a)).primeFactors.card

def H2 : Prop :=
  ∀ n k : ℕ, (∀ i < k, 1 < n+i ∧ ¬ (n+i).Prime) → k^2 < n → 12 ≤ k →
    let L := (Icc 1 (k-1)).lcm id
    2*n ≤ L →
    ∀ i j b u q r : ℕ, i < k → j < k → i ≠ j →
    L = q*(n+i) → (∀ t < k, n+t ∣ L → t = i) →
    n+j = 2^b*u → Odd u → u ∣ L → k ≤ 2^b →
    0 < r → r < k → ((n+i)+r = 2^b*u ∨ 2^b*u+r = n+i) →
    (4096 ≤ k-1 → k-1 < 2*q^2) → u ∣ q*r → n^2 ≤ 2^b * (k-1)*L →
    k ≤ (∏ a ∈ range k, (n+a)).primeFactors.card

section

lemma lift15 {p u d z : ℕ} [Fact p.Prime] (hp : Odd p)
    (hp15 : p ∣ 15) (hp16 : ¬ p ∣ 16) (hd : 0 < d)
    (hz : 0 < z) (he : z * 2^d ≡ z [MOD p^u]) : p^u ∣ z*(15*d) := by
  have hm : z * 16^d ≡ z [MOD p^u] := by
    rw [show 16 = 2^4 by decide, ← pow_mul, Nat.mul_comm 4 d, pow_mul]
    have hs (a : ℕ) : z*(2^d)^a ≡ z [MOD p^u] := by
      induction a with
      | zero => simp only [pow_zero, mul_one]; rfl
      | succ a ih =>
        rw [pow_succ, ← Nat.mul_assoc]
        exact (ih.mul_right _).trans he
    exact hs 4
  have hg : 1^d < 16^d := Nat.pow_lt_pow_left (by decide) hd.ne'
  have hv : u ≤ padicValNat p (z*(16^d - 1^d)) := by
    apply (padicValNat_dvd_iff_le (Nat.mul_ne_zero hz.ne' (Nat.sub_ne_zero_of_lt hg))).mp
    rw [Nat.mul_sub, one_pow, mul_one]
    exact hm.symm.dvd'
  rw [padicValNat.mul hz.ne' (Nat.sub_ne_zero_of_lt hg), padicValNat.pow_sub_pow hp (by decide : 1 < 16) hp15 hp16 hd.ne'] at hv
  have hn : 15*d ≠ 0 := by omega
  rw [padicValNat_dvd_iff_le (Nat.mul_ne_zero hz.ne' hn), padicValNat.mul hz.ne' hn,
    padicValNat.mul (by decide) hd.ne']
  exact hv

lemma period88 (d : ℕ) (h17 : 2^d ≡ 1 [MOD 17]) (h23 : 2^d ≡ 1 [MOD 23]) :
    88 ∣ d := by
  have aux (r e : ℕ) (he : 0 < e) (h : 2^e ≡ 1 [MOD r])
      (hmin : ∀ t : Fin e, 2^t.val % r = 1 → t.val = 0)
      (hr : 1 < r) (hd : 2^d ≡ 1 [MOD r]) : e ∣ d := by
    have hm : 2^d ≡ 2^(d%e) [MOD r] := by
      calc
        2^d = (2^e)^(d/e) * 2^(d%e) := by rw [← pow_mul, ← pow_add, Nat.div_add_mod]
        _ ≡ 1^(d/e) * 2^(d%e) [MOD r] := (h.pow _).mul_right _
        _ = _ := by simp
    apply Nat.dvd_of_mod_eq_zero
    apply hmin ⟨d%e, Nat.mod_lt _ he⟩
    exact Eq.trans (hm.symm.trans hd) (Nat.mod_eq_of_lt hr)
  exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 8 11)
    (aux 17 8 (by decide) (by decide) (by decide) (by decide) h17)
    (aux 23 11 (by decide) (by decide) (by decide) (by decide) h23)

end

section

lemma cube_bound (K : ℕ) (hK : 11 ≤ K) : K^3 ≤ 2^K := by
  induction K, hK using Nat.le_induction with
  | base => decide
  | succ K h ih =>
    rw [pow_succ (2 : ℕ)]
    have h1 := Nat.mul_le_mul_right (K^2) h
    nlinarith [show 11*K ≤ K*K from Nat.mul_le_mul_right K h]

lemma exponent_lower {K d z : ℕ} (hK : 23 ≤ K) (hz : 0 < z) (hd : 0 < d)
    (ho : ∀ q : ℕ, 1 ≤ q → q ≤ K → Odd q → z*2^d ≡ z [MOD q])
    (h17 : 2^d ≡ 1 [MOD 17]) (h23 : 2^d ≡ 1 [MOD 23]) :
    K^2 < 3*z*d := by
  let u := Nat.log 3 K
  let v := Nat.log 5 K
  have hu : 3^u ∣ z*(15*d) := by
    have : Fact (Nat.Prime 3) := ⟨by decide⟩
    exact lift15 (by decide : Odd 3) (by decide) (by decide) hd hz
      (ho _ (Nat.one_le_pow _ _ (by decide)) (Nat.pow_log_le_self 3 (by omega))
        (by decide : Odd 3).pow)
  have hv : 5^v ∣ z*(15*d) := by
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    exact lift15 (by decide : Odd 5) (by decide) (by decide) hd hz
      (ho _ (Nat.one_le_pow _ _ (by decide)) (Nat.pow_log_le_self 5 (by omega))
        (by decide : Odd 5).pow)
  have hw : 88 ∣ d := period88 d h17 h23
  have hc : Nat.Coprime (3^u) (5^v) :=
    ((by decide : Nat.Coprime 3 5).pow_left _).pow_right _
  have hc' : Nat.Coprime 88 (3^u * 5^v) := Nat.coprime_mul_iff_right.mpr
    ⟨(by decide : Nat.Coprime 88 3).pow_right _, (by decide : Nat.Coprime 88 5).pow_right _⟩
  have le := Nat.le_of_dvd (Nat.mul_pos hz (show 0 < 15*d by omega))
    (hc'.mul_dvd_of_dvd_of_dvd (hw.trans ((dvd_mul_left _ 15).trans (dvd_mul_left _ z)))
      (hc.mul_dvd_of_dvd_of_dvd hu hv))
  have lt : K*K < 3^u * 3 * (5^v * 5) := by
    rw [← pow_succ, ← pow_succ]
    exact Nat.mul_lt_mul_of_lt_of_lt (Nat.lt_pow_succ_log_self (by decide : 1 < 3) K)
      (Nat.lt_pow_succ_log_self (by decide : 1 < 5) K)
  linarith only [le, lt, Nat.zero_le (z*d)]

end

section

lemma log_bound {K z : ℕ} (hK : 4096 ≤ K) (hz : z^2 ≤ 2*K) :
    3*z*(Nat.log 2 K + 1) ≤ K ∧ 23*z ≤ K := by
  have haux (a : ℕ) (ha : 12 ≤ a) : 18*(a+1)^2 ≤ 2^a := by
    induction a, ha using Nat.le_induction with
    | base => decide
    | succ a ha ih =>
      rw [pow_succ (2 : ℕ)]
      nlinarith
  let c := Nat.log 2 K + 1
  have hc : 12 ≤ Nat.log 2 K :=
    Nat.le_log_of_pow_le (by decide) (show 2^12 ≤ K by exact hK)
  have h1 : 18*c^2 ≤ K :=
    (haux _ hc).trans (Nat.pow_log_le_self 2 (by omega))
  have h2 : (3*z*c)^2 ≤ K^2 := by
    have h3 := Nat.mul_le_mul_right (9*c^2) hz
    have h4 := Nat.mul_le_mul_left K h1
    linarith only [h3, h4]
  have h3 : 3*z*c ≤ K := by
    by_contra h
    exact h2.not_gt (Nat.pow_lt_pow_left (by omega) (by decide))
  exact ⟨h3, le_trans (by unfold c; nlinarith) h3⟩

lemma scaled_upper {K d z : ℕ} (hK : 4096 ≤ K) (hz : z^2 ≤ 2*K)
    (hp : 2^d ≤ K^K) : 3*z*d ≤ K^2 := by
  have h := (log_bound hK hz).1
  have hd : d ≤ (Nat.log 2 K + 1)*K := by
    have hh : 2^d ≤ 2^((Nat.log 2 K + 1)*K) := by
      rw [pow_mul]
      exact hp.trans (Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide) K).le _)
    by_contra hn
    exact hh.not_gt (Nat.pow_lt_pow_right (by decide) (by omega))
  calc
    3*z*d ≤ 3*z*((Nat.log 2 K + 1)*K) := Nat.mul_le_mul_left _ hd
    _ ≤ K^2 := by rw [← Nat.mul_assoc, pow_two]; exact Nat.mul_le_mul_right _ h

end

section

lemma period_bound {K d L z : ℕ} (hz : 0 < z)
    (hz' : z = 1 ∨ (4096 ≤ K ∧ z^2 ≤ 2*K)) (hK : 11 ≤ K) (hd : 0 < d)
    (hdiv : ∀ N : ℕ, (∀ i : ℕ, 1 ≤ i → i ≤ K → i ∣ N) → L ∣ N)
    (hpow : 2^d ≤ L)
    (ho : ∀ q : ℕ, 1 ≤ q → q ≤ K → Odd q → z*2^d ≡ z [MOD q])
    (hs : ∀ q : ℕ, 1 ≤ q → q*z ≤ K → Odd q → 2^d ≡ 1 [MOD q]) : False := by
  by_cases hk : 23 ≤ K
  · have hz23 : 23*z ≤ K := by
      rcases hz' with he | ⟨hg, hq⟩
      · omega
      · exact (log_bound hg hq).2
    have hd' := exponent_lower hk hz hd ho (hs 17 (by decide) (by omega) (by decide))
      (hs 23 (by decide) hz23 (by decide))
    have hf : L ≤ K.factorial :=
      Nat.le_of_dvd (Nat.factorial_pos K) (hdiv _ (fun _ hi hu => Nat.dvd_factorial hi hu))
    rcases hz'.symm with ⟨hg, hq⟩ | he
    · exact hd'.not_ge (scaled_upper hg hq (hpow.trans (hf.trans (Nat.factorial_le_pow K))))
    subst z
    rw [mul_one] at hd'
    have he : 2^(3*d) ≤ 2^(K^2) := by
      rw [Nat.mul_comm 3 d, pow_mul, pow_two, pow_mul]
      calc
        (2^d)^3 ≤ (K^K)^3 := Nat.pow_le_pow_left
          (hpow.trans (hf.trans (Nat.factorial_le_pow K))) _
        _ = (K^3)^K := by rw [← pow_mul, ← pow_mul, Nat.mul_comm K 3]
        _ ≤ (2^K)^K := Nat.pow_le_pow_left (cube_bound K hK) K
    exact (Nat.pow_lt_pow_right (by decide : 1 < 2) hd').not_ge he
  have ez : z = 1 := by omega
  subst z
  have hsmall : L ≤ 232792560 := by
    have table : ∀ i : Fin 23, 1 ≤ i.val → i.val ∣ 232792560 := by decide
    exact Nat.le_of_dvd (by decide) (hdiv _ (fun i hi hu => table ⟨i, by omega⟩ hi))
  have hd' : d < 28 := by
    by_contra h
    have h1 := (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 28 ≤ d)).trans hpow
    norm_num at h1
    omega
  have tab : ∀ t : Fin 28, 0 < t.val → 2^t.val % 5 = 1 →
      2^t.val % 9 = 1 → 2^t.val % 11 ≠ 1 := by decide
  have aux (q : ℕ) (hq : 1 < q) (h : q ≤ K) (odd : Odd q) : 2^d % q = 1 :=
    Eq.trans (hs q (by omega) (by omega) odd) (Nat.mod_eq_of_lt hq)
  exact tab ⟨d, hd'⟩ hd (aux 5 (by omega) (by omega) (by decide))
    (aux 9 (by omega) (by omega) (by decide)) (aux 11 (by omega) (by omega) (by decide))

end

section

lemma no_scaled_neighbor {K L a d z : ℕ} (hK : 11 ≤ K)
    (hdiv : ∀ N : ℕ, (∀ i : ℕ, 1 ≤ i → i ≤ K → i ∣ N) → L ∣ N)
    (hall : ∀ q : ℕ, 1 ≤ q → q ≤ K → q ∣ L)
    (ht : 2 ≤ 2^a) (hd : 0 < d) (hz : 0 < z)
    (hz' : z = 1 ∨ (4096 ≤ K ∧ z^2 ≤ 2*K))
    (he : L = 2^a*z*(2^d-1) ∨ L = 2^a*z*(2^d+1)) : False := by
  have aux (w : ℕ) (heq : L = 2^a*z*w) (q : ℕ) (hq : 1 ≤ q)
      (hle : q*z ≤ K) (ho : Odd q) : q ∣ w := by
    have hh := hall (q*z) (Nat.mul_pos hq hz) hle
    rw [heq, Nat.mul_right_comm] at hh
    exact ((Nat.coprime_two_right.mpr ho).pow_right a).dvd_mul_left.mp
      (Nat.dvd_of_mul_dvd_mul_right hz hh)
  rcases he with he | he
  · have hd' : 2 ≤ 2^d := Nat.pow_le_pow_right (by decide : 0 < 2) hd
    have ht' : 2 ≤ 2^a*z := ht.trans (Nat.le_mul_of_pos_right _ hz)
    have hpow : 2^d ≤ L := by
      rw [he]
      have := Nat.mul_le_mul_right (2^d-1) ht'
      omega
    apply period_bound hz hz' hK hd hdiv hpow
    · intro q hq hle hodd
      have hh := hall q hq hle
      rw [he, Nat.mul_assoc] at hh
      have hv := ((Nat.coprime_two_right.mpr hodd).pow_right a).dvd_mul_left.mp hh
      symm
      apply Nat.modEq_of_dvd' (Nat.le_mul_of_pos_right _ (by omega))
      rwa [Nat.mul_sub, mul_one] at hv
    · intro q hq hle hodd
      exact (Nat.modEq_of_dvd' (by omega) (aux _ he q hq hle hodd)).symm
  · have h5 : 5*z ≤ K := by
      rcases hz' with e | ⟨hg, hb⟩
      · omega
      · have := (log_bound hg hb).2
        omega
    have h15 := (by decide : Nat.Coprime 3 5).mul_dvd_of_dvd_of_dvd
      (aux _ he 3 (by decide) (by omega) (by decide)) (aux _ he 5 (by decide) h5 (by decide))
    have hm : 2^d ≡ 2^(d%4) [MOD 15] := by
      calc
        2^d = (2^4)^(d/4) * 2^(d%4) := by rw [← pow_mul, ← pow_add, Nat.div_add_mod]
        _ ≡ 1^(d/4) * 2^(d%4) [MOD 15] :=
          ((by decide : 2^4 ≡ 1 [MOD 15]).pow _).mul_right _
        _ = _ := by simp
    have bad : ∀ r : Fin 4, ¬ 15 ∣ 2^r.val+1 := by decide
    apply bad ⟨d%4, Nat.mod_lt _ (by decide)⟩
    exact Nat.modEq_zero_iff_dvd.mp
      ((hm.symm.add_right 1).trans (Nat.modEq_zero_iff_dvd.mpr h15))

end

section

lemma odd_part {K L x : ℕ} (hx : x ≠ 0) (hL : L ≠ 0)
    (hall : ∀ q : ℕ, 1 ≤ q → q ≤ K → q ∣ L)
    (h : ¬ ∃ p : ℕ, p.Prime ∧ p ∣ x ∧ p ≠ 2 ∧ K < p^x.factorization p) :
    ∃ b u : ℕ, x = 2^b * u ∧ Odd u ∧ u ∣ L := by
  let u := x / 2^x.factorization 2
  have hu : u ∣ x := Nat.ordCompl_dvd x 2
  have hu2 : ¬ 2 ∣ u := Nat.not_dvd_ordCompl Nat.prime_two hx
  have hu0 : u ≠ 0 := by omega
  refine ⟨x.factorization 2, u, (Nat.ordProj_mul_ordCompl_eq_self x 2).symm,
    Nat.odd_iff.mpr (by omega), ?_⟩
  rw [← Nat.factorization_prime_le_iff_dvd hu0 hL]
  intro p hp
  by_cases hpu : p ∣ u
  · have he : p ≠ 2 := fun e => hu2 (e ▸ hpu)
    have hb : p^x.factorization p ≤ K :=
      le_of_not_gt fun ht => h ⟨p, hp, hpu.trans hu, he, ht⟩
    have hle := (Nat.factorization_prime_le_iff_dvd hu0 hx).mpr hu p hp
    exact hle.trans ((hp.pow_dvd_iff_le_factorization hL).mp
      (hall _ (Nat.one_le_pow _ _ hp.pos) hb))
  · rw [Nat.factorization_eq_zero_of_not_dvd hpu]
    exact Nat.zero_le _


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/911085011af6f57b8a88e5d0ebeab0af5e7651fc/reductions/mse-3683851.R1.lean#L26-L38 (via LTS Wiki)
lemma shared {n i j k q : ℕ} (hi : i < k) (hj : j < k) (hij : i ≠ j)
    (h₁ : q ∣ n+i) (h₂ : q ∣ n+j) : q ≤ k-1 := by
  rcases lt_or_gt_of_ne hij with h | h
  · have := Nat.le_of_dvd (by omega : 0 < n+j-(n+i)) (Nat.dvd_sub h₂ h₁)
    omega
  · have := Nat.le_of_dvd (by omega : 0 < n+i-(n+j)) (Nat.dvd_sub h₁ h₂)
    omega

lemma two_misses {n k : ℕ} (hn : k^2 < n) (hk : 12 ≤ k)
    (bad : (∏ i ∈ range k, (n+i)).primeFactors.card < k) :
    ∃ i < k, ∃ j < k, i ≠ j ∧
      (¬ ∃ p : ℕ, p.Prime ∧ p ∣ n+i ∧ p ≠ 2 ∧ k-1 < p^(n+i).factorization p) ∧
      (¬ ∃ p : ℕ, p.Prime ∧ p ∣ n+j ∧ p ≠ 2 ∧ k-1 < p^(n+j).factorization p) := by
  classical
  let H (i p : ℕ) := p.Prime ∧ p ∣ n+i ∧ p ≠ 2 ∧ k-1 < p^(n+i).factorization p
  let S := (∏ i ∈ range k, (n+i)).primeFactors
  have h0 : 0 < n := by omega
  have nz : (∏ i ∈ range k, (n+i)) ≠ 0 := prod_ne_zero_iff.mpr fun _ _ => by omega
  have h2 : 2 ∈ S := by
    apply Nat.mem_primeFactors.mpr
    refine ⟨Nat.prime_two, ?_, nz⟩
    by_cases h : 2 ∣ n
    · exact (show 2 ∣ n+0 by omega).trans
        (dvd_prod_of_mem (fun i => n+i) (mem_range.mpr (by omega : 0 < k)))
    · exact (show 2 ∣ n+1 by omega).trans
        (dvd_prod_of_mem (fun i => n+i) (mem_range.mpr (by omega : 1 < k)))
  have chooseP (i) : ∃ p, H i p ∨ (p = 2 ∧ ¬ ∃ q, H i q) := by
    by_cases h : ∃ p, H i p
    · obtain ⟨p, hp⟩ := h
      exact ⟨p, Or.inl hp⟩
    · exact ⟨2, Or.inr ⟨rfl, h⟩⟩
  choose P hP using chooseP
  have mem (i) (hi : i ∈ range k) : P i ∈ S := by
    rcases hP i with ⟨hp, hd, _⟩ | ⟨he, _⟩
    · exact Nat.mem_primeFactors.mpr
        ⟨hp, hd.trans (dvd_prod_of_mem (fun i => n+i) hi), nz⟩
    · rwa [he]
  have coll : ¬ Set.InjOn P ↑(range k) := by
    intro h
    have := card_le_card_of_injOn P mem h
    rw [card_range] at this
    exact bad.not_ge this
  unfold Set.InjOn at coll
  push Not at coll
  obtain ⟨i, hi, j, hj, he, hij⟩ := coll
  have hi' := mem_range.mp hi
  have hj' := mem_range.mp hj
  refine ⟨i, hi', j, hj', hij, ?_⟩
  rcases hP i with ⟨_, _, hni, hli⟩ | ⟨hei, hmi⟩ <;>
    rcases hP j with ⟨_, _, hnj, hlj⟩ | ⟨hej, hmj⟩
  · rw [he] at hli
    have hq (r : ℕ) : (P j)^(n+r).factorization (P j) ∣ n+r := Nat.ordProj_dvd _ _
    rcases le_total ((n+i).factorization (P j)) ((n+j).factorization (P j)) with le | le
    · exact False.elim (hli.not_ge (shared hi' hj' hij (hq i)
        ((Nat.pow_dvd_pow _ le).trans (hq j))))
    · exact False.elim (hlj.not_ge (shared hi' hj' hij
        ((Nat.pow_dvd_pow _ le).trans (hq i)) (hq j)))
  · exact False.elim (hni (he.trans hej))
  · exact False.elim (hnj (he.symm.trans hei))
  · exact ⟨hmi, hmj⟩


lemma small_part {K L a u : ℕ} (hall : ∀ q : ℕ, 1 ≤ q → q ≤ K → q ∣ L)
    (ha : 2^a ≤ K) (hu : Odd u) (hd : u ∣ L) : 2^a * u ∣ L :=
  ((Nat.coprime_two_left.mpr hu).pow_left a).mul_dvd_of_dvd_of_dvd
    (hall _ (Nat.one_le_pow _ _ (by decide)) ha) hd

lemma missing_pair {n k L : ℕ} (hn : k^2 < n) (hk : 12 ≤ k)
    (hall : ∀ q : ℕ, 1 ≤ q → q ≤ k-1 → q ∣ L) (hL : L ≠ 0)
    (bad : (∏ i ∈ range k, (n+i)).primeFactors.card < k) :
    ∃ i < k, ∃ j < k, i ≠ j ∧ n+i ∣ L ∧
      ∃ b u : ℕ, n+j = 2^b*u ∧ Odd u ∧ u ∣ L := by
  obtain ⟨i, hi, j, hj, hij, hx, hy⟩ := two_misses hn hk bad
  obtain ⟨a, u, ex, ou, du⟩ := odd_part (by omega : n+i ≠ 0) hL hall hx
  obtain ⟨b, v, ey, ov, dv⟩ := odd_part (by omega : n+j ≠ 0) hL hall hy
  have dx : 2^a ∣ n+i := ⟨u, ex⟩
  have dy : 2^b ∣ n+j := ⟨v, ey⟩
  rcases le_total a b with le | le
  · have ha := shared hi hj hij dx ((Nat.pow_dvd_pow 2 le).trans dy)
    exact ⟨i, hi, j, hj, hij, by rw [ex]; exact small_part hall ha ou du, b, v, ey, ov, dv⟩
  · have hb := shared hi hj hij ((Nat.pow_dvd_pow 2 le).trans dx) dy
    exact ⟨j, hj, i, hi, hij.symm, by rw [ey]; exact small_part hall hb ov dv, a, u, ex, ou, du⟩


lemma two_divisors {n k L i j : ℕ} (hL : L ≠ 0) (hi : i < k) (hj : j < k)
    (hne : i ≠ j) (hx : n+i ∣ L) (hy : n+j ∣ L) : n^2 ≤ (k-1)*L := by
  have hg := shared hi hj hne (Nat.gcd_dvd_left (n+i) (n+j)) (Nat.gcd_dvd_right _ _)
  have hl := Nat.le_of_dvd (Nat.pos_of_ne_zero hL) (Nat.lcm_dvd hx hy)
  calc
    n^2 ≤ (n+i)*(n+j) := by rw [pow_two]; exact Nat.mul_le_mul (by omega) (by omega)
    _ = Nat.gcd (n+i) (n+j) * Nat.lcm (n+i) (n+j) := (Nat.gcd_mul_lcm _ _).symm
    _ ≤ (k-1)*L := Nat.mul_le_mul hg hl

lemma narrow_pair {n k L i j b u : ℕ} (hL : L ≠ 0)
    (hi : i < k) (hj : j < k) (hne : i ≠ j)
    (hx : n+i ∣ L) (hy : n+j = 2^b*u) (hu : u ∣ L) :
    ∃ q r : ℕ, L = q*(n+i) ∧ 0 < r ∧ r < k ∧
      ((n+i)+r = 2^b*u ∨ 2^b*u+r = n+i) ∧ u ∣ q*r ∧ n^2 ≤ 2^b * (k-1)*L := by
  obtain ⟨q, eq⟩ := hx
  have he : L = q*(n+i) := by rw [Nat.mul_comm]; exact eq
  have hq : 0 < q := by
    by_contra h
    rw [show q = 0 by omega, zero_mul] at he
    exact hL he
  have h1 : u ∣ q*(n+i) := he ▸ hu
  have h2 : u ∣ q*(2^b*u) := (dvd_mul_left _ _).trans (dvd_mul_left _ _)
  obtain ⟨r, hr, hkr, hd⟩ : ∃ r : ℕ, 0 < r ∧ r < k ∧
      ((n+i)+r = 2^b*u ∨ 2^b*u+r = n+i) := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨j-i, by omega, by omega, Or.inl (by omega)⟩
    · exact ⟨i-j, by omega, by omega, Or.inr (by omega)⟩
  have hv : u ∣ q*r := by
    rcases hd with h | h
    · rw [← h, Nat.mul_add] at h2
      exact (Nat.dvd_add_iff_right h1).mpr h2
    · rw [← h, Nat.mul_add] at h1
      exact (Nat.dvd_add_iff_right h2).mpr h1
  refine ⟨q, r, he, hr, hkr, hd, hv, ?_⟩
  have hle := Nat.le_of_dvd (Nat.mul_pos hq hr) hv
  calc
    n^2 ≤ (n+j)*(n+i) := by rw [pow_two]; exact Nat.mul_le_mul (by omega) (by omega)
    _ = 2^b*u*(n+i) := by rw [hy]
    _ ≤ 2^b*(q*r)*(n+i) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hle)
    _ = 2^b*r*L := by rw [he]; ring
    _ ≤ 2^b*(k-1)*L := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))

end

section

lemma power_ratio {a b u r : ℕ} (hu : 0 < u) (hur : u ∣ r)
    (hr : r ∣ 2^a*(2^b*u)) (hlt : r < 2^b*u) :
    ∃ d : ℕ, 0 < d ∧ 2^b*u = r*2^d := by
  obtain ⟨c, hc⟩ := hur
  rw [hc, Nat.mul_comm u c, ← Nat.mul_assoc, ← pow_add] at hr
  obtain ⟨e, _, he⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
    (Nat.dvd_of_mul_dvd_mul_right hu hr)
  rw [he, Nat.mul_comm] at hc
  have heb : e < b := by
    by_contra h
    have := Nat.mul_le_mul_right u (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : b ≤ e))
    omega
  refine ⟨b-e, by omega, ?_⟩
  rw [hc, Nat.mul_right_comm, ← pow_add, Nat.add_sub_of_le heb.le]

lemma ratio_from_gap {a b u r x q z : ℕ} (hu : Odd u)
    (hd : u ∣ q*r) (he : q*r = 2^a*z) (hx : z ∣ x)
    (h : x+r = 2^b*u ∨ 2^b*u+r = x) (hlt : r < 2^b*u) :
    ∃ d : ℕ, 0 < d ∧ 2^b*u = r*2^d := by
  have hu0 : 0 < u := by
    by_contra hh
    rw [show u = 0 by omega, mul_zero] at hlt
    omega
  rw [he] at hd
  have hux := (((Nat.coprime_two_right.mpr hu).pow_right a).dvd_mul_left.mp hd).trans hx
  have huy : u ∣ 2^b*u := dvd_mul_left _ _
  have hur : u ∣ r := by
    rcases h with h | h
    · exact (Nat.dvd_add_iff_right hux).mpr (h.symm ▸ huy : u ∣ x+r)
    · exact (Nat.dvd_add_iff_right huy).mpr (h.symm ▸ hux : u ∣ 2^b*u+r)
  refine power_ratio (a := a) hu0 hur ?_ hlt
  have hrx : r ∣ 2^a*x := by
    apply dvd_trans _ (Nat.mul_dvd_mul_left (2^a) hx)
    rw [← he]
    exact dvd_mul_left _ _
  have hrr : r ∣ 2^a*r := dvd_mul_left _ _
  rcases h with h | h
  · rw [← h, Nat.mul_add]
    exact dvd_add hrx hrr
  · rw [← h, Nat.mul_add] at hrx
    exact (Nat.dvd_add_iff_left hrr).mpr hrx

end

section

lemma exclude_gap {K L x q b u r : ℕ} (hK : 11 ≤ K)
    (hdiv : ∀ N : ℕ, (∀ i : ℕ, 1 ≤ i → i ≤ K → i ∣ N) → L ∣ N)
    (hall : ∀ i : ℕ, 1 ≤ i → i ≤ K → i ∣ L)
    (he : L = q*x) (hq : 0 < q) (hq' : q = 1 ∨ (4096 ≤ K ∧ 2*q^2 ≤ K))
    (hb : K < 2^b) (hu : Odd u) (hd : u ∣ q*r) (hr : 0 < r) (hle : r ≤ K)
    (h : x+r = 2^b*u ∨ 2^b*u+r = x) (hlt : r < 2^b*u) : False := by
  let a := Nat.log 2 K
  have ht : 2^a ≤ K := Nat.pow_log_le_self 2 (by omega)
  have ha : K < 2*2^a := by
    rw [← pow_succ']
    exact Nat.lt_pow_succ_log_self (by decide) _
  have hl := hall _ (show 1 ≤ 2^a from Nat.one_le_pow _ _ (by decide)) ht
  have hab : a ≤ b := by
    by_contra h'
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : b ≤ a)
    omega
  have hy : 2^a ∣ q*(2^b*u) :=
    ((Nat.pow_dvd_pow 2 hab).trans (dvd_mul_right _ _)).trans (dvd_mul_left _ _)
  rw [he] at hl
  have htr : 2^a ∣ q*r := by
    rcases h with h | h
    · rw [← h, Nat.mul_add] at hy
      exact (Nat.dvd_add_iff_right hl).mpr hy
    · rw [← h, Nat.mul_add] at hl
      exact (Nat.dvd_add_iff_right hy).mpr hl
  obtain ⟨z, hz⟩ := htr
  have hz0 : 0 < z := by
    have hp := Nat.mul_pos hq hr
    by_contra hn
    rw [show z = 0 by omega, mul_zero] at hz
    omega
  have hz2 : z < 2*q := by
    by_contra hn
    have h1 := Nat.mul_le_mul_left (2^a) (by omega : 2*q ≤ z)
    have h2 := Nat.mul_lt_mul_of_pos_left (hle.trans_lt ha) hq
    linarith only [h1, h2, hz]
  have hbound : 2*q^2 ≤ K := by
    rcases hq' with e | hq'
    · subst q
      simpa using (show 2 ≤ K by omega)
    · exact hq'.2
  have hqz : q*z ≤ K := by
    linarith only [Nat.mul_le_mul_left q hz2.le, hbound]
  have hx : z ∣ x := by
    have hh := hall _ (Nat.mul_pos hq hz0) hqz
    rw [he] at hh
    exact Nat.dvd_of_mul_dvd_mul_left hq hh
  have hz' : z = 1 ∨ (4096 ≤ K ∧ z^2 ≤ 2*K) := by
    rcases hq' with e | ⟨hg, hq'⟩
    · left
      omega
    · exact Or.inr ⟨hg, by nlinarith only [Nat.pow_le_pow_left hz2.le 2, hq']⟩
  obtain ⟨d, hd0, hy'⟩ := ratio_from_gap hu hd hz hx h hlt
  apply no_scaled_neighbor hK hdiv hall (show 2 ≤ 2^a by omega) hd0 hz0 hz'
  rw [← hz, he]
  rcases h with h | h
  · left
    rw [Nat.mul_assoc, Nat.mul_sub, mul_one]
    have hxr : x = r*2^d-r := by omega
    rw [← hxr]
  · right
    rw [Nat.mul_assoc, Nat.mul_add, mul_one, ← hy', h]

end

section

lemma cutoff {n k L Q : ℕ} (hn : k^2 < n) (hk : 12 ≤ k)
    (hall : ∀ q : ℕ, 1 ≤ q → q ≤ k-1 → q ∣ L) (hL : L ≠ 0)
    (hdiv : ∀ N : ℕ, (∀ i : ℕ, 1 ≤ i → i ≤ k-1 → i ∣ N) → L ∣ N)
    (hQ : Q = 1 ∨ 4096 ≤ k-1) (hbound : 2*Q^2 ≤ k-1)
    (large : L < (Q+1)*n) : k ≤ (∏ i ∈ range k, (n+i)).primeFactors.card := by
  by_contra h
  obtain ⟨i, hi, j, hj, hij, hx, b, u, hy, hu, hd⟩ :=
    missing_pair hn hk hall hL (Nat.lt_of_not_ge h)
  obtain ⟨q, r, he, hr, hrk, gap, hv, _⟩ := narrow_pair hL hi hj hij hx hy hd
  have hq : 0 < q := by
    by_contra hh
    rw [show q = 0 by omega, zero_mul] at he
    exact hL he
  have hqQ : q ≤ Q := by
    by_contra hh
    have := Nat.mul_le_mul (by omega : Q+1 ≤ q) (by omega : n ≤ n+i)
    omega
  have hq' : q = 1 ∨ (4096 ≤ k-1 ∧ 2*q^2 ≤ k-1) := by
    rcases hQ with e | hg
    · left
      omega
    · exact Or.inr ⟨hg, (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hqQ 2)).trans hbound⟩
  have hkn : k ≤ n := by nlinarith
  have hb : k-1 < 2^b := by
    by_contra hle
    have hjL : n+j ∣ L := by rw [hy]; exact small_part hall (by omega) hu hd
    have htwo := two_divisors hL hi hj hij hx hjL
    have hQk : Q+1 ≤ k := by
      have hsq : Q ≤ Q^2 := by
        simpa only [mul_one, pow_two] using Nat.mul_le_mul_left Q (show 1 ≤ Q by omega)
      omega
    have h3 : n^2 < n^2 := calc
      n^2 ≤ (k-1)*L := htwo
      _ ≤ k*((Q+1)*n) := Nat.mul_le_mul (by omega) large.le
      _ ≤ k*(k*n) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hQk)
      _ < n^2 := by
        rw [← Nat.mul_assoc, ← pow_two, pow_two n]
        exact Nat.mul_lt_mul_of_pos_right hn (by omega)
    exact h3.false
  exact exclude_gap (by omega) hdiv hall he hq hq' hb hu hv hr (by omega) gap (by omega)

end

theorem main : H1 → H2 → OMA.R_mse_3683851_R1_H2_R1.H2 := by
  intro h1 h2 n k run hn _ hk
  let L := (Icc 1 (k-1)).lcm id
  have hL : L ≠ 0 := OMA.R_mse_3683851_R1_H2_R1.lcm_ne_zero k
  have hall (q : ℕ) (hq : 1 ≤ q) (hu : q ≤ k-1) : q ∣ L :=
    Finset.dvd_lcm (f := id) (mem_Icc.mpr ⟨hq, hu⟩)
  have hdiv (N : ℕ) (h : ∀ i : ℕ, 1 ≤ i → i ≤ k-1 → i ∣ N) : L ∣ N := by
    apply Finset.lcm_dvd
    intro i hi
    exact h i (mem_Icc.mp hi).1 (mem_Icc.mp hi).2
  by_cases large : L < 2*n
  · exact cutoff (Q := 1) hn hk hall hL hdiv (Or.inl rfl) (by norm_num; omega) large
  have low : 2*n ≤ L := le_of_not_gt large
  by_contra bad
  obtain ⟨i, hi, j, hj, hij, hx, b, u, hy, hu, hd⟩ :=
    missing_pair hn hk hall hL (Nat.lt_of_not_ge bad)
  have unique (t : ℕ) (ht : t < k) (h : n+t ∣ L) : t = i := by
    by_contra hne
    exact bad (h1 n k run hn hk low (two_divisors hL hi ht (Ne.symm hne) hx h)
      i t hi ht (Ne.symm hne) hx h)
  have hb : k ≤ 2^b := by
    by_contra h
    exact hij (unique j hj (by rw [hy]; exact small_part hall (by omega) hu hd)).symm
  obtain ⟨q, r, he, hr, hrk, gap, hv, bound⟩ := narrow_pair hL hi hj hij hx hy hd
  have large_q (hg : 4096 ≤ k-1) : k-1 < 2*q^2 := by
    by_contra hh
    have hp : 0 < q := by
      by_contra hz
      rw [show q = 0 by omega, zero_mul] at he
      exact hL he
    have hkn : k ≤ n := by nlinarith
    exact exclude_gap (by omega) hdiv hall he hp (Or.inr ⟨hg, by omega⟩)
      (by omega) hu hv hr (by omega) gap (by omega)
  exact bad (h2 n k run hn hk low i j b u q r hi hj hij he unique hy hu hd hb
    hr hrk gap large_q hv bound)

end OMA.R_mse_3683851_R1_H2_R1_H2_R2
