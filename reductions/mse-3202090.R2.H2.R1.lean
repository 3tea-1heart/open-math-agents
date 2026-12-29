import OMAReductions.R_mse_3202090_R2

-- Reduction mse-3202090.R2.H2.R1 of step mse-3202090.R2.H2
-- Credit: @xterLeVrai
-- Parent reduction and square-root formulation: @science-prince (PR 294676).
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/294676
-- Original problem: https://math.stackexchange.com/questions/3202090

/- Write N = p ((p²)^s - 1). For a counterexample N + q = (q^k)².
Every divisor of N (p-q) s must be a square modulo q, including the
divisors of the exponent s. For a prime r | s, put x = (p²)^(s/r).
If x = 1 mod q, the geometric sum of length r is a divisor of N and
reduces to r. Otherwise r is the order of x and divides q-1.

The remaining cases are different: at the roots ±1 a first-order lift
forces a progression for the quotient (p ∓ 1)/q. Away from those roots,
the order of p² divides both s and (q-1)/4 and is strictly larger than 1.
Neither of the two residual exclusions is asserted here. -/

namespace OMA.R_mse_3202090_R2_H2_R1

/-- The two lifted progressions at the roots of X² = 1 modulo q. -/
def H1 : Prop :=
  ∀ p q s k h : ℕ, p.Prime → Odd p → q.Prime → q < p → q % 8 = 1 →
    0 < s → s+1 < k → (p = q*h+1 ∨ p+1 = q*h) → q ∣ 2*s*h+1 →
    2*(p-q) ∣ q^(k*2-(2*s+1))-1 →
    (∀ d : ℕ, d ∣ p*((p^2)^s-1)*(p-q)*s → IsSquare (d : ZMod q)) →
    p*((p^2)^s-1) + q ≠ (q^k)^2

/-- The higher-order case. In particular this cannot occur if
`s` and `(q-1)/4` are coprime. -/
def H2 : Prop :=
  ∀ p q s k : ℕ, p.Prime → Odd p → q.Prime → q < p → q % 8 = 1 →
    0 < s → s < k →
    let e := orderOf ((p : ZMod q)^2)
    1 < e → e ∣ s → e ∣ (q-1)/4 → 2*(p-q) ∣ q^(k*2-(2*s+1))-1 →
    (∀ d : ℕ, d ∣ p*((p^2)^s-1)*(p-q)*s → IsSquare (d : ZMod q)) →
    p*((p^2)^s-1) + q ≠ (q^k)^2

theorem squares_of_prime_factors {q n : ℕ}
    (H : ∀ r : ℕ, r.Prime → r ∣ n → IsSquare (r : ZMod q)) :
    ∀ d : ℕ, d ∣ n → IsSquare (d : ZMod q) := by
  intro d
  induction d using induction_on_primes with
  | zero => intro _; simp
  | one => intro _; simp
  | prime_mul r a hr ih =>
    intro hd
    rw [Nat.cast_mul]
    exact (H r hr (dvd_trans (dvd_mul_right r a) hd)).mul
      (ih (dvd_trans (dvd_mul_left a r) hd))

theorem reverse_square {q r : ℕ} (hq : q.Prime) (h8 : q % 8 = 1)
    (hr : r.Prime) (h : IsSquare (q : ZMod r)) : IsSquare (r : ZMod q) := by
  letI : Fact q.Prime := ⟨hq⟩
  letI : Fact r.Prime := ⟨hr⟩
  by_cases h2 : r = 2
  · subst r
    rw [Nat.cast_two]
    exact (ZMod.exists_sq_eq_two_iff (by omega : q ≠ 2)).mpr (.inl h8)
  exact (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one
    (by omega : q % 4 = 1) h2).mpr h

/-- The residue test for the common value and also for the gap p-q. -/
theorem value_gap {p q s y : ℕ} (hq : q.Prime) (h8 : q % 8 = 1)
    (hp : 0 < p) (hqp : q < p) (E : p*((p^2)^s-1)+q = y^2) :
    ∀ d : ℕ, d ∣ p*((p^2)^s-1)*(p-q) → IsSquare (d : ZMod q) := by
  apply squares_of_prime_factors
  intro r hr hd
  letI : Fact r.Prime := ⟨hr⟩
  apply reverse_square hq h8 hr
  have h := congrArg (Nat.cast : ℕ → ZMod r) E
  rw [Nat.cast_add, Nat.cast_pow] at h
  rcases hr.dvd_mul.mp hd with hv | hg
  · rw [(ZMod.natCast_eq_zero_iff _ _).mpr hv, zero_add] at h
    exact ⟨y, by simpa only [pow_two] using h⟩
  · have he := (ZMod.natCast_eq_zero_iff _ _).mpr hg
    rw [Nat.cast_sub hqp.le, sub_eq_zero] at he
    have hpos : 1 ≤ (p^2)^s := Nat.one_le_pow _ _ (by positivity)
    rw [Nat.cast_mul, Nat.cast_sub hpos, Nat.cast_one, Nat.cast_pow,
      Nat.cast_pow, he, mul_sub, mul_one, sub_add_cancel] at h
    by_cases h0 : (q : ZMod r) = 0
    · rw [h0]; exact IsSquare.zero
    refine ⟨(y : ZMod r) / (q : ZMod r)^s, ?_⟩
    rw [← sq, div_pow, ← h, ← pow_mul, Nat.mul_comm 2, pow_mul]
    exact (mul_div_cancel_right₀ _ (by positivity)).symm

/-- The divisor sieve also controls the exponent, not just the bases. -/
theorem exponent_sieve {p q s y : ℕ} (hq : q.Prime) (h8 : q % 8 = 1)
    (hp : 0 < p) (hqp : q < p) (E : p*((p^2)^s-1)+q = y^2)
    (hsq : ((p : ZMod q)^2)^s = 1) :
    ∀ d : ℕ, d ∣ p*((p^2)^s-1)*(p-q)*s → IsSquare (d : ZMod q) := by
  letI : Fact q.Prime := ⟨hq⟩
  have base := value_gap hq h8 hp hqp E
  apply squares_of_prime_factors
  intro r hr hd
  rcases hr.dvd_mul.mp hd with hd | hd
  · exact base r hd
  obtain ⟨a, ha⟩ := hd
  have hs : s = a*r := ha.trans (Nat.mul_comm _ _)
  let x := (p^2)^a
  have hx : (x : ZMod q)^r = 1 := by
    dsimp [x]
    rw [Nat.cast_pow, Nat.cast_pow, ← pow_mul, ← hs, hsq]
  by_cases hx1 : (x : ZMod q) = 1
  · let G := ∑ i ∈ Finset.range r, x^i
    have hG : G ∣ (p^2)^s-1 := by
      rw [hs, pow_mul]
      have xpos : 1 ≤ x := Nat.one_le_pow a (p^2) (by positivity)
      exact ⟨x-1, (geom_sum_mul_of_one_le xpos r).symm⟩
    have hcast : (G : ZMod q) = r := by
      dsimp only [G]
      rw [Nat.cast_sum]
      simp [hx1]
    rw [← hcast]
    exact base G (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hG p) (p-q))
  · have hn : (x : ZMod q) ≠ 0 := by
      intro hz
      rw [hz, zero_pow hr.ne_zero] at hx
      exact zero_ne_one hx
    have ho : orderOf (x : ZMod q) = r :=
      ((Nat.dvd_prime hr).mp (orderOf_dvd_of_pow_eq_one hx)).resolve_left
        (mt orderOf_eq_one_iff.mp hx1)
    have hdq := ZMod.orderOf_dvd_card_sub_one hn
    rw [ho] at hdq
    apply reverse_square hq h8 hr
    have h1 := (ZMod.natCast_eq_zero_iff _ _).mpr hdq
    rw [Nat.cast_sub hq.one_lt.le, Nat.cast_one, sub_eq_zero] at h1
    rw [h1]
    exact IsSquare.one

/-- Lifting the two linear factors of p²-1 gives the same congruence
for the quotient in both signs. -/
theorem lift_at_roots {p q s y : ℕ} (hq : q.Prime) (hp : 0 < p)
    (E : p*((p^2)^s-1)+q = y^2) (hy : q ∣ y) (hr : (p : ZMod q)^2 = 1) :
    ∃ h : ℕ, (p = q*h+1 ∨ p+1 = q*h) ∧ q ∣ 2*s*h+1 := by
  letI : Fact q.Prime := ⟨hq⟩
  have aux (h w : ℕ) (hf : p^2-1 = q*h*w) (hw : (p : ZMod q)*w = 2) :
      q ∣ 2*s*h+1 := by
    let G := ∑ i ∈ Finset.range s, (p^2)^i
    have hc : (G : ZMod q) = s := by
      dsimp only [G]
      rw [Nat.cast_sum]
      simp [hr]
    have hf' : q*(p*w*G*h+1) = y^2 := by
      rw [← E, ← geom_sum_mul_of_one_le (Nat.one_le_pow 2 p hp) s, hf]
      dsimp only [G]
      ring
    have hv : q ∣ p*w*G*h+1 := by
      apply (Nat.mul_dvd_mul_iff_left hq.pos).mp
      rw [hf', ← sq]
      exact pow_dvd_pow_of_dvd hy 2
    have hc' := (ZMod.natCast_eq_zero_iff _ _).mpr hv
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, hw, hc] at hc'
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using hc'
  have fact : p^2-1 = (p-1)*(p+1) := by
    rw [Nat.sub_mul, one_mul, Nat.mul_add, mul_one, sq]
    omega
  rcases sq_eq_one_iff.mp hr with u | u
  · have hv : q ∣ p-1 := by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hp, Nat.cast_one, u, sub_self]
    obtain ⟨h, hh⟩ := hv
    refine ⟨h, Or.inl (by omega), aux h (p+1) (by rw [fact, hh]) ?_⟩
    rw [Nat.cast_add, Nat.cast_one, u]
    ring
  · have hv : q ∣ p+1 := by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_one, u, neg_add_cancel]
    obtain ⟨h, hh⟩ := hv
    refine ⟨h, Or.inr hh, aux h (p-1) (by rw [fact, hh, mul_comm]) ?_⟩
    rw [Nat.cast_sub hp, Nat.cast_one, u]
    ring

/-- Doubling the usual gap modulus works because the odd bases have the
same square modulo 2(p-q), and q^(2s)-1 is even. -/
theorem double_gap {p q s k : ℕ} (hp : p.Prime) (ho : Odd p) (hq : q.Prime)
    (oq : Odd q) (hqp : q < p) (hk : s < k) (E : p*((p^2)^s-1)+q = (q^k)^2) :
    2*(p-q) ∣ q^(k*2-(2*s+1))-1 := by
  let m := 2*(p-q)
  have vanish (x : ℕ) (hx : 2 ∣ x) : ((p : ZMod m)-q)*x = 0 := by
    rw [← Nat.cast_sub hqp.le, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
    change 2*(p-q) ∣ (p-q)*x
    rw [mul_comm 2]
    exact Nat.mul_dvd_mul_left _ hx
  have same : (p : ZMod m)^2 = (q : ZMod m)^2 := by
    rw [← sub_eq_zero, sq_sub_sq, mul_comm, ← Nat.cast_add]
    exact vanish (p+q) (by obtain ⟨a, ha⟩ := ho; obtain ⟨b, hb⟩ := oq; omega)
  have evenq : 2 ∣ (q^2)^s-1 := by
    obtain ⟨a, ha⟩ := (show Odd ((q^2)^s) from oq.pow.pow)
    omega
  have hz := vanish _ evenq
  have pq : 1 ≤ (q^2)^s := Nat.one_le_pow s _ (pow_pos hq.pos 2)
  have pp : 1 ≤ (p^2)^s := Nat.one_le_pow s _ (pow_pos hp.pos 2)
  rw [Nat.cast_sub pq, Nat.cast_pow, Nat.cast_pow, Nat.cast_one] at hz
  have he := congrArg (Nat.cast : ℕ → ZMod m) E
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub pp, Nat.cast_pow, Nat.cast_pow, same,
    Nat.cast_one, Nat.cast_pow, Nat.cast_pow] at he
  have cop : m.Coprime q := by
    have hd : (p-q).Coprime q := (Nat.coprime_sub_self_left hqp.le).mpr
      (hp.coprime_iff_not_dvd.mpr (by rw [Nat.prime_dvd_prime_iff_eq hp hq]; omega))
    exact (Nat.coprime_two_left.mpr oq).mul_left hd
  apply (cop.pow_right (2*s+1)).dvd_of_dvd_mul_left
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_sub (Nat.one_le_pow _ q hq.pos), Nat.cast_pow, Nat.cast_one,
    mul_sub, mul_one, ← pow_add, Nat.add_sub_of_le (by omega : 2*s+1 ≤ k*2),
    pow_mul, ← he, pow_succ (q : ZMod m) (2*s), pow_mul (q : ZMod m) 2 s]
  linear_combination hz

/-- In the lifted progressions, consecutive exponents would force
2(p-q) ≤ q-1 and p ≥ 2q-1 simultaneously. -/
theorem separated {p q s k h : ℕ} (ho : Odd p) (hq : q.Prime) (hqp : q < p)
    (h8 : q % 8 = 1) (hk : s < k) (sgn : p = q*h+1 ∨ p+1 = q*h)
    (gap : 2*(p-q) ∣ q^(k*2-(2*s+1))-1) : s+1 < k := by
  have q1 := hq.one_lt
  have hh : 2 ≤ h := by
    obtain ⟨a, ha⟩ := ho
    by_contra bad
    rcases (show h = 0 ∨ h = 1 by omega) with rfl | rfl <;> simp only [mul_zero, mul_one] at sgn <;> omega
  have lower := Nat.mul_le_mul_left q hh
  by_contra bad
  rw [show k*2-(2*s+1) = 1 by omega, pow_one] at gap
  have := Nat.le_of_dvd (by omega : 0 < q-1) gap
  omega

theorem sieve_cases (h1 : H1) (h2 : H2) {p q s k : ℕ}
    (hp : p.Prime) (ho : Odd p) (hq : q.Prime) (hqp : q < p) (h8 : q % 8 = 1)
    (hs : 0 < s) (hk : s < k) (E : p*((p^2)^s-1)+q = (q^k)^2) : False := by
  letI : Fact q.Prime := ⟨hq⟩
  have hn : (p : ZMod q) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff, Nat.prime_dvd_prime_iff_eq hq hp]
    exact ne_of_lt hqp
  have hy : q ∣ q^k := dvd_pow_self q (by omega : k ≠ 0)
  have hs1 : ((p : ZMod q)^2)^s = 1 := by
    have H := congrArg (Nat.cast : ℕ → ZMod q) E
    have pos : 1 ≤ (p^2)^s := Nat.one_le_pow s _ (by have := hp.pos; positivity)
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub pos, Nat.cast_pow, Nat.cast_pow,
      Nat.cast_one, ZMod.natCast_self, add_zero, Nat.cast_pow,
      (ZMod.natCast_eq_zero_iff _ _).mpr hy, zero_pow (by decide : 2 ≠ 0)] at H
    exact sub_eq_zero.mp ((mul_eq_zero.mp H).resolve_left hn)
  have test := exponent_sieve hq h8 hp.pos hqp E hs1
  have gap := double_gap hp ho hq (Nat.odd_iff.mpr (by omega)) hqp hk E
  by_cases root : (p : ZMod q)^2 = 1
  · obtain ⟨h, hsign, hcong⟩ := lift_at_roots hq hp.pos E hy root
    have hsep := separated ho hq hqp h8 hk hsign gap
    exact h1 p q s k h hp ho hq hqp h8 hs hsep hsign hcong gap test E
  · have hd := orderOf_dvd_of_pow_eq_one hs1
    have hpos := Nat.pos_of_dvd_of_pos hd hs
    have hne := mt orderOf_eq_one_iff.mp root
    have h4 : orderOf ((p : ZMod q)^2) ∣ (q-1)/4 := by
      obtain ⟨u, hu⟩ := test p (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _)
      have un : u ≠ 0 := by intro z; rw [hu, z, zero_mul] at hn; exact hn rfl
      apply orderOf_dvd_of_pow_eq_one
      rw [hu, ← sq, ← pow_mul, ← pow_mul, show 2 * (2 * ((q-1)/4)) = q-1 by omega]
      exact ZMod.pow_card_sub_one_eq_one un
    exact h2 p q s k hp ho hq hqp h8 hs hk (by omega) hd h4 gap test E

theorem main : H1 → H2 → OMA.R_mse_3202090_R2.H2 := by
  intro h1 h2 p s hp ho hs t q hq hqp h8 hd
  have hlo : t^2 ≤ p^(2*s+1) := by rw [sq]; exact Nat.sqrt_le _
  have hdef : q = p - (p^(2*s+1) - t^2) := rfl
  have qp := hq.pos
  have e : p^(2*s+1)+q = t^2+p := by omega
  have tp : t ≠ 0 := by
    intro z
    have := Nat.le_self_pow (n := 2*s+1) (by omega) p
    rw [z, zero_pow (by decide : 2 ≠ 0)] at e
    omega
  by_contra h
  have single : ∀ {r : ℕ}, r.Prime → r ∣ t → r = q := by
    intro r hr ht
    apply (Nat.prime_dvd_prime_iff_eq hr hq).mp
    by_contra hn
    exact h ⟨r, hr, ht, hn⟩
  let k := t.primeFactorsList.length
  have ht : t = q^k := Nat.eq_prime_pow_of_unique_prime_dvd tp single
  have hk : 1 < k := by
    by_contra hle
    have tq : t ≤ q := ht.le.trans (by simpa using Nat.pow_le_pow_right qp (show k ≤ 1 by omega))
    have hqt := Nat.le_of_dvd (Nat.pos_of_ne_zero tp) hd
    have hq1 := hq.one_lt
    rw [sq] at hqt
    nlinarith
  have e' : p^(2*s+1)-p = q^(k*2)-q := by
    rw [pow_mul, ← ht]
    omega
  have hq1 := hq.one_lt
  have lt := (OMA.R_mse_3202090_R2.sweep (by omega : 3 ≤ q) hqp
    (by omega : 1 < 2*s+1) (by omega : 1 < k*2) e').2
  apply sieve_cases h1 h2 hp ho hq hqp h8 hs (by omega : s < k)
  rw [Nat.mul_sub, mul_one, ← pow_mul, mul_comm p, ← pow_succ, e',
    Nat.sub_add_cancel (Nat.le_self_pow (n := k*2) (by omega) q), pow_mul]

end OMA.R_mse_3202090_R2_H2_R1
