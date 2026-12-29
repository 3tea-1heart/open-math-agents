import OMAReductions.R_oeis_a092984_R1

-- Step oeis-a092984.R1.H1: hypothesis H1 of reduction oeis-a092984.R1
-- Credit: @prodypanda

private lemma factorial_reflect_zmod (p : ℕ) [Fact p.Prime] :
    ∀ r n : ℕ, n + r + 1 = p →
      (n.factorial : ZMod p) * (r.factorial : ZMod p) = (-1 : ZMod p) ^ (r + 1) := by
  intro r
  induction r with
  | zero =>
    intro n hn
    have hnp : n = p - 1 := by omega
    rw [hnp, Nat.factorial_zero, Nat.cast_one, mul_one, zero_add, pow_one]
    exact ZMod.wilsons_lemma p
  | succ r ih =>
    intro n hn
    have hih := ih (n + 1) (by omega)
    have hsum : ((n + 1 : ℕ) : ZMod p) + ((r + 1 : ℕ) : ZMod p) = 0 := by
      have heq : (n + 1) + (r + 1) = p := by omega
      rw [← Nat.cast_add, heq, ZMod.natCast_self]
    have hrneg : ((r + 1 : ℕ) : ZMod p) = -((n + 1 : ℕ) : ZMod p) :=
      eq_neg_of_add_eq_zero_right hsum
    have hfac : ((n + 1).factorial : ZMod p) = ((n + 1 : ℕ) : ZMod p) * (n.factorial : ZMod p) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
    have hrfac : ((r + 1).factorial : ZMod p) = ((r + 1 : ℕ) : ZMod p) * (r.factorial : ZMod p) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
    rw [hrfac, hrneg, pow_succ]
    calc
      (n.factorial : ZMod p) * (-((n + 1 : ℕ) : ZMod p) * (r.factorial : ZMod p))
          = -((((n + 1 : ℕ) : ZMod p) * (n.factorial : ZMod p)) * (r.factorial : ZMod p)) := by ring
      _ = -(((n + 1).factorial : ZMod p) * (r.factorial : ZMod p)) := by rw [← hfac]
      _ = -((-1 : ZMod p) ^ (r + 1)) := by rw [hih]
      _ = (-1 : ZMod p) ^ (r + 1) * (-1) := by ring

theorem OMA.solution : OMA.R_oeis_a092984_R1.H1 := by
  intro p n r k hp hnr hk2 hkr hdvd
  haveI : Fact p.Prime := ⟨hp⟩
  have hrefl : (n.factorial : ZMod p) * (r.factorial : ZMod p) = (-1 : ZMod p) ^ (r + 1) :=
    factorial_reflect_zmod p r n hnr
  have hnk : ((n.factorial + k : ℕ) : ZMod p) = 0 :=
    (ZMod.natCast_eq_zero_iff (n.factorial + k) p).mpr hdvd
  have hnf : (n.factorial : ZMod p) = -(k : ZMod p) := by
    rw [Nat.cast_add] at hnk
    exact eq_neg_of_add_eq_zero_left hnk
  have hkz : (k : ZMod p) * (r.factorial : ZMod p) = (-1 : ZMod p) ^ r := by
    rw [hnf, neg_mul, pow_succ, mul_neg_one] at hrefl
    exact neg_inj.mp hrefl
  have h2sq : (-1 : ZMod p) ^ 2 = 1 := by ring
  rcases Nat.even_or_odd r with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hpow : (-1 : ZMod p) ^ (m + m) = 1 := by
      rw [← two_mul, pow_mul, h2sq, one_pow]
    rw [hpow] at hkz
    have hge2 : 2 ≤ k * (m + m).factorial := by
      simpa using Nat.mul_le_mul hk2 (Nat.factorial_pos (m + m))
    have hle1 : 1 ≤ k * (m + m).factorial := by omega
    have hzero : ((k * (m + m).factorial - 1 : ℕ) : ZMod p) = 0 := by
      rw [Nat.cast_sub hle1, Nat.cast_mul, Nat.cast_one, hkz, sub_self]
    have hdiv : p ∣ k * (m + m).factorial - 1 :=
      (ZMod.natCast_eq_zero_iff (k * (m + m).factorial - 1) p).mp hzero
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) hdiv
  · have hpow : (-1 : ZMod p) ^ (2 * m + 1) = -1 := by
      rw [pow_succ, pow_mul, h2sq, one_pow, one_mul]
    rw [hpow] at hkz
    have hzero : ((k * (2 * m + 1).factorial + 1 : ℕ) : ZMod p) = 0 := by
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_one, hkz, neg_add_cancel]
    have hdiv : p ∣ k * (2 * m + 1).factorial + 1 :=
      (ZMod.natCast_eq_zero_iff (k * (2 * m + 1).factorial + 1) p).mp hzero
    exact Nat.not_dvd_of_pos_of_lt (by omega) hkr hdiv
