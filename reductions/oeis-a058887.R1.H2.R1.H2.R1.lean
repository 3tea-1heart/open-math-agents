import OMAReductions.R_oeis_a058887_R1_H2_R1

-- Reduction oeis-a058887.R1.H2.R1.H2.R1 of step oeis-a058887.R1.H2.R1.H2
-- Credit: @Daikine-yurp

namespace OMA.R_oeis_a058887_R1_H2_R1_H2_R1

/- A base-three test for the odd-exponent branch of OEIS A058887.
   The cutoff 512 = 2^9 is where the usual Proth size condition ceases
   to be automatic. No bound on the exponent of a witness is assumed.
   For a prime candidate the base is natural: the candidate is 5 mod 12.
   Below we prove sufficiency even outside the usual Proth range. -/

/- The entire exceptional range is small enough for kernel evaluation. -/
private theorem small_table (k t : ℕ) (hk : 9 ≤ k) (hu : k ≤ 17)
    (ho : Odd k) (ht : 1 ≤ t) (hb : t ≤ 23) :
    (3 : ZMod (t * 2^k + 1)) ^ (2^(k-1) : ℕ) ≠ -1 := by
  have finite : ∀ i : Fin 5, ∀ s : Fin 23,
      let e := 9 + 2 * i.val
      let m := (s.val + 1) * 2 ^ e
      3 ^ (2 ^ (e - 1) : ℕ) % (m + 1) ≠ m := by decide +kernel
  obtain ⟨i, hi⟩ := ho
  have h := finite ⟨i - 4, by omega⟩ ⟨t - 1, by omega⟩
  dsimp only at h
  rw [show 9 + 2 * (i - 4) = k by omega, show t - 1 + 1 = t by omega] at h
  intro he
  apply h
  have hcast := congrArg ZMod.val he
  rw [ZMod.val_neg_one] at hcast
  rw [← ZMod.val_natCast, Nat.cast_pow, Nat.cast_ofNat]
  exact hcast

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6c6f8a26a2e79b8f10b841f4933d09e28f841db7/proofs/oeis-a182750.R1.H3.lean#L12149-L12210 (via LTS Wiki)
-- Credit: @titoreinaldo
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/050d4cc40dd69b748ac87dd79357b1cd3cd579ba/proofs/oeis-a182749.R3.H2.lean (via LTS Wiki)
-- Credit: @xor2k. The order argument below adapts the Proth certificate.
private theorem order_bound {p k q : ℕ} (hk : 0 < k)
    [Fact q.Prime] [Fact (2 < q)]
    (h : (3 : ZMod q) ^ (p * 2^(k-1)) = -1) : 2^k ∣ q-1 := by
  let u := (3 : ZMod q) ^ p
  have hhalf : u ^ (2^(k-1) : ℕ) = -1 := by rwa [← pow_mul]
  have hd : 2^k = (2:ℕ)^(k-1) * 2 := by rw [← pow_succ, Nat.sub_add_cancel hk]
  have hwhole : u ^ (2^k : ℕ) = 1 := by rw [hd, pow_mul, hhalf]; simp
  have hu : u ≠ 0 := by
    intro he
    rw [he, zero_pow (by positivity : (2 : ℕ)^k ≠ 0)] at hwhole
    exact zero_ne_one hwhole
  obtain ⟨i, hi, horder⟩ :=
    (Nat.dvd_prime_pow Nat.prime_two).mp (orderOf_dvd_of_pow_eq_one hwhole)
  have hik : i = k := by
    by_contra hne
    have he : u ^ (2^(k-1) : ℕ) = 1 :=
      orderOf_dvd_iff_pow_eq_one.mp (by rw [horder]; exact Nat.pow_dvd_pow _ (by omega))
    exact ZMod.neg_one_ne_one (hhalf.symm.trans he)
  simpa only [horder, hik] using ZMod.orderOf_dvd_card_sub_one hu

/- The smaller divisor has q-1 = t * 2^k. Since t and p are coprime,
   Fermat's theorem removes the odd prime multiplier from the exponent. -/
private theorem remove_multiplier {p k q t : ℕ} [Fact q.Prime]
    (hk : 0 < k) (hp : Odd p) (hc : p.Coprime t) (hqt : q-1 = t * 2^k)
    (h : (3 : ZMod q) ^ (p * 2^(k-1)) = -1) :
    (3 : ZMod q) ^ (2^(k-1) : ℕ) = -1 := by
  have hd : 2^k = (2:ℕ)^(k-1) * 2 := by rw [← pow_succ, Nat.sub_add_cancel hk]
  have he : (3 : ZMod q) ^ (p * 2^k) = 1 := by
    rw [hd, ← Nat.mul_assoc, pow_mul, h]
    simp
  have nz : (3 : ZMod q) ≠ 0 := by
    have pos := hp.pos
    intro hz
    rw [hz, zero_pow (by positivity : p * 2^k ≠ 0)] at he
    exact zero_ne_one he
  have ht := ZMod.orderOf_dvd_card_sub_one nz
  rw [hqt] at ht
  have hg := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one he) ht
  rw [Nat.gcd_mul_right, hc.gcd_eq_one, one_mul] at hg
  have hs := orderOf_dvd_iff_pow_eq_one.mp hg
  rw [hd, pow_mul] at hs
  obtain ⟨j, hj⟩ := hp
  rw [mul_comm p, pow_mul, hj, pow_succ, pow_mul, hs, one_pow, one_mul] at h
  exact h

theorem prime_of_test {p k : ℕ} (hlo : 37 ≤ p) (hhi : p < 271129) (hp : p.Prime)
    (hk : 9 ≤ k) (hodd : Odd k)
    (hmod : 3 ^ (p * 2^(k-1)) % (p * 2^k + 1) = p * 2^k) :
    (p * 2^k + 1).Prime := by
  let n := p * 2^k + 1
  change n.Prime
  have hx : 512 ≤ (2:ℕ)^k := Nat.pow_le_pow_right (by decide : (0:ℕ) < 2) hk
  have hn : 1 < n := by
    have : 0 < p * 2^k := by positivity
    dsimp [n]; omega
  by_contra hcom
  let q := n.minFac
  have hprime : q.Prime := Nat.minFac_prime (by omega : n ≠ 1)
  have hdiv : q ∣ n := Nat.minFac_dvd n
  have hlarge : 2 < q := by
    have := hprime.two_le
    by_contra! h
    rw [show q = 2 by omega] at hdiv
    have en : n = p * 2^(k-1) * 2 + 1 := by
      dsimp [n]; rw [Nat.mul_assoc, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ k)]
    omega
  let : Fact q.Prime := ⟨hprime⟩
  let : Fact (2 < q) := ⟨hlarge⟩
  have hneg : (3 : ZMod q) ^ (p * 2^(k-1)) = -1 := by
    have cast : ((3 ^ (p * 2^(k-1)) : ℕ) : ZMod q) = ((p * 2^k : ℕ) : ZMod q) :=
      (ZMod.natCast_eq_natCast_iff' _ _ _).mpr
        (by rw [← Nat.mod_mod_of_dvd _ hdiv]; change _ % (p * 2^k + 1) % q = _; rw [hmod])
    rw [Nat.cast_pow, Nat.cast_ofNat] at cast
    rw [cast]
    apply eq_neg_of_add_eq_zero_left
    rw [← Nat.cast_one (R := ZMod q), ← Nat.cast_add]
    exact (ZMod.natCast_eq_zero_iff n q).mpr hdiv
  obtain ⟨t, hqt⟩ := order_bound (by omega) hneg
  rw [mul_comm] at hqt
  have eq : q = t * 2^k + 1 := by omega
  have ht : 1 ≤ t := by
    by_contra! he
    rw [show t = 0 by omega, zero_mul] at eq
    omega
  have hs : (t * 2^k + 1)^2 ≤ p * 2^k + 1 := by
    rw [← eq]
    exact Nat.minFac_sq_le_self (by omega : 0 < n) hcom
  have bound : t^2 * 2^k < p := by
    apply (Nat.mul_lt_mul_right (show 0 < (2:ℕ)^k by positivity)).mp
    rw [show t^2 * 2^k * 2^k = (t * 2^k)^2 by ring]
    nlinarith [show 0 < t * 2^k by positivity]
  have tbound : t ≤ 23 := by
    by_contra! he
    have hm := Nat.mul_le_mul (Nat.pow_le_pow_left (show 24 ≤ t by omega) 2) hx
    omega
  have kbound : k ≤ 17 := by
    by_contra! he
    have hm := Nat.mul_le_mul (Nat.pow_le_pow_left ht 2)
      (Nat.pow_le_pow_right (by decide : (0:ℕ) < 2) (show 19 ≤ k by obtain ⟨z,hz⟩ := hodd; omega))
    omega
  have cop : p.Coprime t := hp.coprime_iff_not_dvd.mpr (fun h => by
    have := Nat.le_of_dvd ht h; omega)
  have hsmall := remove_multiplier (by omega) (hp.odd_of_ne_two (by omega)) cop hqt hneg
  have blocked := small_table k t hk kbound hodd ht tbound
  rw [← eq] at blocked
  exact blocked hsmall

def H1 : Prop :=
  ∀ p : ℕ, 37 ≤ p → p < 512 → p.Prime → p % 3 = 2 →
    (∀ j : ℕ, 1 ≤ j → j ≤ 8 → ¬ (p * 2^j + 1).Prime) →
    ∃ k : ℕ, 9 ≤ k ∧ Odd k ∧ 3 ^ (p * 2^(k-1)) % (p * 2^k + 1) = p * 2^k

def H2 : Prop :=
  ∀ p : ℕ, 512 ≤ p → p < 271129 → p.Prime → p % 3 = 2 →
    (∀ j : ℕ, 1 ≤ j → j ≤ 8 → ¬ (p * 2^j + 1).Prime) →
    ∃ k : ℕ, 9 ≤ k ∧ Odd k ∧ 3 ^ (p * 2^(k-1)) % (p * 2^k + 1) = p * 2^k

theorem main : H1 → H2 → OMA.R_oeis_a058887_R1_H2_R1.H2 := by
  intro small large p lo hi hp res fail
  have witness : ∃ k : ℕ, 9 ≤ k ∧ Odd k ∧ 3 ^ (p * 2^(k-1)) % (p * 2^k + 1) = p * 2^k := by
    by_cases hs : p < 512
    · exact small p lo hs hp res fail
    · exact large p (by omega) hi hp res fail
  obtain ⟨k,hk,ho,cert⟩ := witness
  exact ⟨k,hk,ho,prime_of_test lo hi hp hk ho cert⟩

end OMA.R_oeis_a058887_R1_H2_R1_H2_R1
