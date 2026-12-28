import OMAReductions.R_mo_487119_R2_H2_R2

-- Credit: @Falcury
-- Prime-input direction for the excess recurrence of @TheBeems, after @bigdegenenergy.
/-!
The gcd tests against 2k−1 cover odd arguments from 1 to k.
For 3k−2 only odd arguments strictly between k and 2k−1 are available.
A proper factor p of 3k−2 need not be in that interval, but an odd multiple
of p within p/2 of (3k−2)/2 always is. The cofactor is at least five.
-/

namespace PrimeDrift

/-- Only the update at the odd argument k can add excess. -/
lemma drift {k : ℕ} (odd : k % 2 = 1) (pk : k.Prime)
    {d : ℕ → ℕ} (h0 : d 0 = 0)
    (step : ∀ j < k-1, d (j+1) + 1 = d j + Nat.gcd k (d j + 2*j + 1))
    (j : ℕ) (hj : j ≤ k - 1) :
    d j = if 2*j ≤ k then 0 else k - 1 := by
  induction j with
  | zero => simpa using h0
  | succ j ih =>
    have h := step j hj
    specialize ih (by omega)
    rw [ih] at h
    split at h
    next small =>
      by_cases hit : 2*j+1 = k
      · rw [Nat.zero_add, Nat.zero_add, hit, Nat.gcd_self] at h
        rw [if_neg (by omega)]
        omega
      · have g : Nat.gcd k (0 + 2*j + 1) = 1 :=
          pk.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
        rw [g] at h
        rw [if_pos (by omega)]
        omega
    next big =>
      have g : Nat.gcd k (k-1 + 2*j + 1) = 1 := by
        apply pk.coprime_iff_not_dvd.mpr
        intro hd
        have sub := Nat.dvd_sub hd (show k ∣ 2*k from dvd_mul_left _ _)
        exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) sub
      rw [g] at h
      rw [if_neg (by omega)]
      omega

lemma oddFactors {a b : ℕ} (h : a*b % 2 = 1) : a % 2 = 1 ∧ b % 2 = 1 := by
  rw [Nat.mul_mod] at h
  have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
  have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> simp_all

lemma composite {n : ℕ} (hn : 2 ≤ n) (ho : n % 2 = 1) (np : ¬ n.Prime) :
    ∃ p q, 2 ≤ p ∧ 2 ≤ q ∧ p % 2 = 1 ∧ q % 2 = 1 ∧ p*q = n := by
  obtain ⟨p,hp,p2,pl⟩ := (Nat.not_prime_iff_exists_dvd_lt hn).mp np
  obtain ⟨q,rfl⟩ := hp
  have q2 : 2 ≤ q := by
    by_contra h
    have := Nat.mul_le_mul_left p (show q ≤ 1 by omega)
    omega
  exact ⟨p,q,p2,q2,(oddFactors ho).1,(oddFactors ho).2,rfl⟩

/-- For an odd factorization of 3k−2, multiply p by the odd integer nearest q/2.
The resulting odd number lies in the *second* range of tested arguments. -/
lemma middle {k p q : ℕ} (hk : 3 ≤ k) (p2 : 2 ≤ p) (q2 : 2 ≤ q)
    (op : p % 2 = 1) (oq : q % 2 = 1) (he : p*q = 3*k-2) :
    ∃ w, k < w ∧ w < 2*k-1 ∧ w % 2 = 1 ∧ p ∣ w := by
  have nq : q ≠ 3 := by
    intro h
    rw [h] at he
    omega
  have q5 : 5 ≤ q := by omega
  have p3 : 3 ≤ p := by omega
  have pl := Nat.mul_le_mul_left p q5
  let t := 2*(q/4)+1
  have ht : 2*t ≤ q+1 ∧ q ≤ 2*t+1 := by unfold t; omega
  have a := Nat.mul_le_mul_left p ht.1
  have b := Nat.mul_le_mul_left p ht.2
  rw [Nat.mul_left_comm p 2 t, Nat.mul_add p q 1, Nat.mul_one] at a
  rw [Nat.mul_add p (2*t) 1, Nat.mul_left_comm p 2 t, Nat.mul_one] at b
  refine ⟨p*t, by omega, by omega, ?_, dvd_mul_right _ _⟩
  rw [Nat.mul_mod, op, show t % 2 = 1 by unfold t; omega]

theorem guard_primes {k : ℕ} (odd : k % 2 = 1) (pk : k.Prime)
    {d : ℕ → ℕ} (h0 : d 0 = 0)
    (step : ∀ j < k-1, d (j+1) + 1 = d j + Nat.gcd k (d j + 2*j + 1))
    (guardEq : ∀ j < k-1, Nat.gcd (2*k + d j - 1) (2*j+1) = 1) :
    (2*k-1).Prime ∧ (3*k-2).Prime := by
  have hk : 3 ≤ k := by have := pk.two_le; omega
  have test (w : ℕ) (hw : w % 2 = 1) (hl : w < 2*k-1) :
      Nat.gcd (if w ≤ k then 2*k-1 else 3*k-2) w = 1 := by
    let j := w / 2
    have eq : 2*j+1 = w := by unfold j; omega
    have hj : j < k-1 := by omega
    have h := guardEq j hj
    rw [eq, drift odd pk h0 step j hj.le] at h
    convert h using 2
    split <;> split <;> omega
  constructor
  · by_contra np
    obtain ⟨p,q,p2,q2,op,_,he⟩ := composite (by omega) (by omega) np
    have := Nat.mul_le_mul_left p q2
    have h := test p op (by omega)
    rw [if_pos (by omega), ← he] at h
    have hd := Nat.dvd_gcd (dvd_mul_right p q) (dvd_refl p)
    rw [h] at hd
    exact (by omega : p ≠ 1) (Nat.eq_one_of_dvd_one hd)
  · by_contra np
    obtain ⟨p,q,p2,q2,op,oq,he⟩ := composite (by omega) (by omega) np
    obtain ⟨w,lo,hi,ow,dv⟩ := middle hk p2 q2 op oq he
    have h := test w ow hi
    rw [if_neg (by omega), ← he] at h
    have hd := Nat.dvd_gcd (dvd_mul_right p q) dv
    rw [h] at hd
    exact (by omega : p ≠ 1) (Nat.eq_one_of_dvd_one hd)

end PrimeDrift

theorem OMA.solution : OMA.R_mo_487119_R2_H2_R2.H2 := by
  intro k odd _ pk d h0 step guardEq
  exact PrimeDrift.guard_primes odd pk h0 step guardEq
