import OMAReductions.R_OeisA212844_conjecture_R2
import Mathlib

/-!
# Prime lifting for half-remainders of A212844

Credit: @retiredrats
Source: https://oeis.org/A212844
The starting point is the stable-base method of @GonShiba-sketch
(parent discussion #3175468). Here an elementary lifting argument
works even when the prime divides the base. We prove two infinite
families and reduce the remaining problem to a cofactor search.
-/
namespace OMA.R_OeisA212844_conjecture_R2_H2_R2
open OeisA212844

/-- Peeling one copy of p off an index preserves its power residue
modulo the entire p-primary component, including repeated primes. -/
theorem peel {p : ℕ} (hp : p.Prime) (ho : Odd p) (e t : ℕ) :
    2^(p^(e+1)*t+2) ≡ 2^(p^e*t+2) [MOD p^(e+1)] := by
  have phi := Nat.ModEq.pow_totient (ho.coprime_two_left.pow_right (e+1))
  rw [Nat.totient_prime_pow_succ hp] at phi
  have add : p^(e+1)*t+2 = p^e*t+2 + p^e*(p-1)*t := by
    have q := hp.one_lt
    calc
      _ = p^e*((p-1)+1)*t+2 := by rw [Nat.sub_add_cancel q.le, pow_succ]
      _ = _ := by ring
  rw [add, pow_add 2 (p^e*t+2), pow_mul 2 (p^e*(p-1))]
  simpa only [one_pow, mul_one] using (phi.pow t).mul_left (2^(p^e*t+2))

/-- A residue stable at the third multiple is stable at every odd
multiple, still modulo the original index. -/
theorem stable {m : ℕ} (hs : 2^(3*m+2) ≡ 2^(m+2) [MOD m]) (j : ℕ) :
    2^((2*j+1)*m+2) ≡ 2^(m+2) [MOD m] := by
  induction j with
  | zero => simp [Nat.ModEq]
  | succ j ih =>
    rw [show (2*(j+1)+1)*m+2 = 2*m+((2*j+1)*m+2) by ring, pow_add]
    apply (ih.mul_left (2^(2*m))).trans
    rw [← pow_add, show 2*m+(m+2) = 3*m+2 by ring]
    exact hs

/-- The new prime need not be coprime to the old modulus. -/
theorem transfer {m p : ℕ} (hm : 0 < m) (hs : 2^(3*m+2) ≡ 2^(m+2) [MOD m])
    (hp : p.Prime) (ho : Odd p) :
    2^(m*p+2) ≡ 2^(m+2) [MOD m*p] := by
  have base : 2^(m*p+2) ≡ 2^(m+2) [MOD m] := by
    obtain ⟨j,hj⟩ := ho
    rw [mul_comm m p,hj]
    exact stable hs j
  obtain ⟨e,t,ht,he⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm.ne' p hp.ne_one
  have prod : m*p = p^(e+1)*t := by rw [he,pow_succ]; ring
  rw [prod]
  apply (Nat.modEq_and_modEq_iff_modEq_mul ((hp.coprime_iff_not_dvd.mpr ht).pow_left _)).mp
  constructor
  · rw [he]
    exact peel hp ho e t
  · rw [← prod]
    exact base.of_dvd (he.symm ▸ dvd_mul_left _ _ : t ∣ m)

theorem lift_prime {m p k : ℕ} (hm : 0 < m) (hs : 2^(3*m+2) ≡ 2^(m+2) [MOD m])
    (hp : p.Prime) (ho : Odd p) (lt : k < m*p)
    (cong : 2^(m+2) ≡ k [MOD m*p]) : a (m*p) = k :=
  Nat.mod_eq_of_modEq ((transfer hm hs hp ho).trans cong) lt

/-- A Novák number gives an extra factor of three in the quotient. -/
theorem extra_three {m : ℕ} (hm : 0 < m) (hd : m ∣ 2^m+1) :
    3*m ∣ 2^m+1 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have odd : Odd m :=
    (show Even (2^m : ℕ) from even_two.pow_of_ne_zero hm.ne').add_one.of_dvd_nat hd
  have hv := padicValNat.pow_add_pow (p:=3) (x:=2) (y:=1)
    (by decide) (by decide) (by decide) odd
  rw [one_pow, show 2+1 = 3 by rfl, padicValNat.self (by decide : 1 < 3)] at hv
  obtain ⟨b,hb⟩ := hd
  have bn : b ≠ 0 := by intro h; rw [h,mul_zero] at hb; exact Nat.succ_ne_zero _ hb
  rw [hb,padicValNat.mul hm.ne' bn] at hv
  have db : 3 ∣ b := (dvd_iff_padicValNat_ne_zero bn).mpr (by omega)
  rw [hb, mul_comm 3 m]
  exact Nat.mul_dvd_mul_left _ db

theorem odd_family {m k : ℕ} (hm : 0 < m) (hd : m ∣ 2^m+1) (hk : k+4 = 5*m) :
    ∃ s, 0 < s ∧ a s = k := by
  obtain ⟨b,hb⟩ := extra_three hm hd
  have bp : 1 ≤ b := by
    by_contra! h
    rw [show b = 0 by omega,mul_zero] at hb
    exact Nat.succ_ne_zero _ hb
  obtain ⟨p,hp,dp⟩ := Nat.exists_prime_and_dvd (show 12*b-5 ≠ 1 by omega)
  have big : 5 ≤ p := by
    have := hp.two_le
    have ho : Odd p := (Nat.odd_iff.mpr (by omega : (12*b-5)%2=1)).of_dvd_nat dp
    rw [Nat.odd_iff] at ho
    by_contra! h
    rw [show p = 3 by omega] at dp
    omega
  have hs : 2^(3*m+2) ≡ 2^(m+2) [MOD m] := by
    have he : 2^(2*m) ≡ 1 [MOD m] := by
      rw [mul_comm 2 m, pow_mul]
      apply Nat.ModEq.add_right_cancel' (2 * 2^m)
      have h := (Nat.modEq_zero_iff_dvd.mpr hd).pow 2
      have e1 : (2^m+1)^2 = (2^m)^2 + 2*2^m + 1 := by ring
      rw [e1, zero_pow (by decide : (2:ℕ) ≠ 0)] at h
      apply Nat.ModEq.add_right_cancel' 1
      exact h.trans (by
        rw [show 1 + 2*2^m + 1 = 2 * (2^m+1) by ring]
        exact (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hd 2)).symm)
    rw [show 3*m+2 = 2*m+(m+2) by ring,pow_add]
    simpa using he.mul_right (2^(m+2))
  refine ⟨m*p, Nat.mul_pos hm hp.pos, lift_prime hm hs hp (hp.odd_of_ne_two (by omega)) ?_ ?_⟩
  · have le : 5*m ≤ p*m := Nat.mul_le_mul_right _ big
    rw [mul_comm]
    omega
  · have eq : 2^(m+2) = k + m*(12*b-5) := by
      rw [pow_add, Nat.mul_sub]
      have h1 : m*5 ≤ m*(12*b) := Nat.mul_le_mul_left _ (by omega)
      apply (add_left_inj (m*5)).mp
      rw [add_assoc k, Nat.sub_add_cancel h1]
      nlinarith
    rw [eq]
    exact Nat.add_modEq_left_iff.mpr (Nat.mul_dvd_mul_left m dp)

/-- If m divides 4^m - 1 then the even value 2m + 4 occurs. -/
theorem even_family {m : ℕ} (hm : 1 < m) (hd : m ∣ 4^m-1) :
    ∃ s, 0 < s ∧ a s = 2*m+4 := by
  have hm2 : 2*m < 4^m := by
    have he : 4^m = 2^m * 2^m := by rw [← mul_pow]; rfl
    have h := Nat.lt_two_pow_self (n := m)
    rw [he]
    nlinarith
  obtain ⟨b,hb⟩ := hd
  have hb' : 4^m = m*b+1 := by omega
  have hb2 : 2 ≤ b := by
    by_contra! bad
    have := Nat.mul_le_mul_left m (show b ≤ 1 by omega)
    nlinarith
  obtain ⟨p,hp,dp⟩ := Nat.exists_prime_and_dvd (show 2*b-1 ≠ 1 by omega)
  have ho : Odd p := (Nat.odd_iff.mpr (by omega : (2*b-1)%2=1)).of_dvd_nat dp
  have hp3 : 3 ≤ p := by have := hp.two_le; rw [Nat.odd_iff] at ho; omega
  have hpow : 2^(2*m) = m*b+1 := by rw [pow_mul]; exact hb'
  have hs : 2^(3*(2*m)+2) ≡ 2^(2*m+2) [MOD 2*m] := by
    rw [pow_add, pow_add 2 (2*m) 2, mul_comm 3 (2*m), pow_mul 2 (2*m), hpow]
    rw [show (m*b+1)^3*2^2 = (m*b+1)*2^2 + 2*m*(2*b*(m*b+1)*(m*b+2)) by ring]
    exact Nat.add_modEq_left_iff.mpr (dvd_mul_right _ _)
  refine ⟨2*m*p, by positivity, lift_prime (by omega) hs hp ho ?_ ?_⟩
  · have h3 : 2 < m := by
      by_contra! h
      have eq : m = 2 := by omega
      rw [eq] at hb'
      norm_num at hb'
      omega
    nlinarith
  · have eq : 2^(2*m+2) = 2*m+4 + 2*m*(2*b-1) := by
      rw [pow_add,hpow,Nat.mul_sub]
      have hx := Nat.mul_le_mul_left (2*m) (show 1 ≤ 2*b by omega)
      apply (add_left_inj (2*m*1)).mp
      rw [add_assoc (2*m+4),Nat.sub_add_cancel hx]
      ring
    rw [eq]
    exact Nat.add_modEq_left_iff.mpr (Nat.mul_dvd_mul_left _ dp)

/-- An exact test at a prescribed cofactor. The p-primary test only
needs the exponent before extension, and the complementary test only
uses the part of the index prime to p. -/
theorem cofactor_iff {p : ℕ} (hp : p.Prime) (ho : Odd p)
    (e t k : ℕ) (ht : ¬ p ∣ t) (lt : k < p^(e+1)*t) :
    a (p^(e+1)*t) = k ↔
    2^(p^e*t+2) ≡ k [MOD p^(e+1)] ∧ 2^(p^(e+1)*t+2) ≡ k [MOD t] := by
  have cp := (hp.coprime_iff_not_dvd.mpr ht).pow_left (e+1)
  constructor
  · intro h
    have c : 2^(p^(e+1)*t+2) ≡ k [MOD p^(e+1)*t] := by
      unfold a at h
      exact h.trans (Nat.mod_eq_of_lt lt).symm
    obtain ⟨u,v⟩ := (Nat.modEq_and_modEq_iff_modEq_mul cp).mpr c
    exact ⟨(peel hp ho e t).symm.trans u,v⟩
  · rintro ⟨u,v⟩
    exact Nat.mod_eq_of_modEq ((Nat.modEq_and_modEq_iff_modEq_mul cp).mp
      ⟨(peel hp ho e t).trans u,v⟩) lt

/-- Odd half-targets left after removing the 5m−4 family. -/
def H1 : Prop := ∀ k : ℕ, Odd k → (∃ n : ℕ, 0 < n ∧ a n = 2*k) →
  (∀ m : ℕ, 0 < m → m ∣ 2^m+1 → k+4 ≠ 5*m) →
  ∃ p e t : ℕ, p.Prime ∧ Odd p ∧ ¬ p ∣ t ∧ k < p^(e+1)*t ∧
    2^(p^e*t+2) ≡ k [MOD p^(e+1)] ∧ 2^(p^(e+1)*t+2) ≡ k [MOD t]

/-- Positive even half-targets left after removing the 2m+4 family. -/
def H2 : Prop := ∀ k : ℕ, Even k → 0 < k → (∃ n : ℕ, 0 < n ∧ a n = 2*k) →
  (∀ m : ℕ, 1 < m → m ∣ 4^m-1 → k ≠ 2*m+4) →
  ∃ p e t : ℕ, p.Prime ∧ Odd p ∧ ¬ p ∣ t ∧ k < p^(e+1)*t ∧
    2^(p^e*t+2) ≡ k [MOD p^(e+1)] ∧ 2^(p^(e+1)*t+2) ≡ k [MOD t]

theorem main : H1 → H2 → OMA.R_OeisA212844_conjecture_R2.H2 := by
  intro odd even n hn he _
  obtain ⟨k,hk⟩ := even_iff_two_dvd.mp he
  rw [hk,Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  have src : ∃ j, 0 < j ∧ a j = 2*k := ⟨n,by omega,hk⟩
  by_cases z : k = 0
  · exact ⟨1, by decide, a_1.trans z.symm⟩
  have finish : (∃ p e t : ℕ, p.Prime ∧ Odd p ∧ ¬ p ∣ t ∧ k < p^(e+1)*t ∧
      2^(p^e*t+2) ≡ k [MOD p^(e+1)] ∧ 2^(p^(e+1)*t+2) ≡ k [MOD t]) →
      ∃ s : ℕ, 0 < s ∧ a s = k := by
    rintro ⟨p,e,t,hp,ho,ht,lt,tests⟩
    exact ⟨_,lt_of_le_of_lt (Nat.zero_le _) lt,(cofactor_iff hp ho e t k ht lt).mpr tests⟩
  rcases Nat.even_or_odd k with h|h
  · by_cases small : ∃ m : ℕ, 1 < m ∧ m ∣ 4^m-1 ∧ k = 2*m+4
    · obtain ⟨m,hm,hd,rfl⟩ := small
      exact even_family hm hd
    · exact finish (even k h (Nat.pos_of_ne_zero z) src fun m hm hd e =>
        small ⟨m,hm,hd,e⟩)
  · by_cases small : ∃ m : ℕ, 0 < m ∧ m ∣ 2^m+1 ∧ k+4 = 5*m
    · obtain ⟨m,hm,hd,hk'⟩ := small
      exact odd_family hm hd hk'
    · exact finish (odd k h src fun m hm hd e => small ⟨m,hm,hd,e⟩)
end OMA.R_OeisA212844_conjecture_R2_H2_R2
