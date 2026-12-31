import OMAStatements.S_mo_201935_c2

namespace OMA.P_mo_201935_c2

lemma lift (N : ℤ) (hN : Odd N) (x : ℤ) (h : N ∣ x ^ 2 - 2) : ∃ y : ℤ, N ^ 2 ∣ y ^ 2 - 2 := by
  obtain ⟨m, hm⟩ := hN
  obtain ⟨t, ht⟩ := h
  refine ⟨x - N * (t * x * (m + 1) ^ 2),
    (t * x * (m + 1) ^ 2) ^ 2 - 2 * t ^ 2 * (m + 1) ^ 2 - t * (N + 2), ?_⟩
  have hq : 4 * (m + 1) ^ 2 = (N + 1) ^ 2 := by rw [hm]; ring
  linear_combination (1 - 2 * N * t * (m + 1) ^ 2) * ht - N * t * hq

lemma sq_iff (n m : ℕ) : IsSquare ((n : ℕ) : ZMod m) ↔ ∃ y : ℤ, (m : ℤ) ∣ y ^ 2 - n := by
  constructor
  · rintro ⟨r, hr⟩
    obtain ⟨y, rfl⟩ := ZMod.intCast_surjective r
    refine ⟨y, (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 ?_⟩
    push_cast
    rw [hr]; ring
  · rintro ⟨y, hy⟩
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hy
    push_cast at h
    exact ⟨y, by linear_combination -h⟩

lemma odd_of (N : ℕ) (h : ∀ p : ℕ, p.Prime → p ∣ N → p % 8 = 1) : Odd (N : ℤ) := by
  rw [Int.odd_coe_nat, ← Nat.not_even_iff_odd, even_iff_two_dvd]
  intro h2
  have := h 2 Nat.prime_two h2
  omega

lemma two_sq (N : ℕ) : (∀ p : ℕ, p.Prime → p ∣ N → p % 8 = 1) → ∃ x : ℤ, (N : ℤ) ∣ x ^ 2 - 2 := by
  induction N using induction_on_primes with
  | zero => intro h; have := h 2 Nat.prime_two (by simp); omega
  | one => intro _; exact ⟨0, by simp⟩
  | prime_mul p M hp ih =>
    intro h
    obtain ⟨x, hx⟩ := ih fun q hq hqM => h q hq (hqM.mul_left p)
    have hodd := odd_of M fun q hq hqM => h q hq (hqM.mul_left p)
    by_cases hpM : p ∣ M
    · obtain ⟨y, hy⟩ := lift M hodd x hx
      refine ⟨y, dvd_trans ?_ hy⟩
      push_cast
      rw [sq]
      exact mul_dvd_mul_right (Int.natCast_dvd_natCast.2 hpM) _
    · have h8 := h p hp (dvd_mul_right p M)
      have := Fact.mk hp
      have h2 : IsSquare ((2 : ℕ) : ZMod p) := by
        have := (ZMod.exists_sq_eq_two_iff (p := p) (by rintro rfl; omega)).2 (Or.inl h8)
        exact_mod_cast this
      obtain ⟨z, hz⟩ := (sq_iff 2 p).1 h2
      have hc : IsCoprime (p : ℤ) (M : ℤ) :=
        Nat.isCoprime_iff_coprime.2 ((Nat.Prime.coprime_iff_not_dvd hp).2 hpM)
      have hc' := hc
      obtain ⟨u, v, huv⟩ := hc
      refine ⟨z * (v * M) + x * (u * p), ?_⟩
      push_cast at hz ⊢
      refine hc'.mul_dvd ?_ ?_
      · obtain ⟨k, hk⟩ := hz
        have e : v * (M : ℤ) = 1 - u * p := by linear_combination huv
        rw [e]
        exact ⟨k + (x - z) * u * (2 * z + (x - z) * u * p), by linear_combination hk⟩
      · obtain ⟨k, hk⟩ := hx
        have e : u * (p : ℤ) = 1 - v * M := by linear_combination huv
        rw [e]
        exact ⟨k + (z - x) * v * (2 * x + (z - x) * v * M), by linear_combination hk⟩

lemma prim (a b c : ℕ) (hab : Nat.Coprime a b) (h : a ^ 2 + b ^ 2 = c ^ 2) :
    (∃ y : ℤ, ((c ^ 2 : ℕ) : ℤ) ∣ y ^ 2 - (a * b : ℕ)) ↔
      ∀ p : ℕ, p.Prime → p ∣ c → p % 8 = 1 := by
  have hZ : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 = (c : ℤ) ^ 2 := by exact_mod_cast h
  constructor
  · rintro ⟨y, hy⟩ p hp hpc
    have := Fact.mk hp
    have hc0 : (c : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hpc
    have hs : (a : ZMod p) ^ 2 + (b : ZMod p) ^ 2 = 0 := by
      have : ((a ^ 2 + b ^ 2 : ℕ) : ZMod p) = ((c ^ 2 : ℕ) : ZMod p) := by rw [h]
      push_cast at this
      rw [this, hc0]; ring
    have hb : (b : ZMod p) ≠ 0 := by
      intro hb
      have ha : (a : ZMod p) = 0 := by
        rw [hb] at hs
        exact pow_eq_zero_iff (two_ne_zero) |>.1 (by linear_combination hs)
      exact Nat.not_coprime_of_dvd_of_dvd hp.one_lt ((ZMod.natCast_eq_zero_iff _ _).1 ha)
        ((ZMod.natCast_eq_zero_iff _ _).1 hb) hab
    have ha : (a : ZMod p) ≠ 0 := by
      intro ha
      rw [ha] at hs
      exact hb (pow_eq_zero_iff (two_ne_zero) |>.1 (by linear_combination hs))
    have hp2 : p ≠ 2 := by
      rintro rfl
      have h2a : a % 2 = 1 := by
        by_contra h'
        exact ha ((ZMod.natCast_eq_zero_iff _ _).2 (by omega))
      have h2b : b % 2 = 1 := by
        by_contra h'
        exact hb ((ZMod.natCast_eq_zero_iff _ _).2 (by omega))
      obtain ⟨k, rfl⟩ := hpc
      obtain ⟨i, hi⟩ : ∃ i, a = 2 * i + 1 := ⟨a / 2, by omega⟩
      obtain ⟨j, hj⟩ : ∃ j, b = 2 * j + 1 := ⟨b / 2, by omega⟩
      subst hi hj
      ring_nf at h
      omega
    have hy' : (y : ZMod p) ^ 2 = a * b := by
      have h1 : (p : ℤ) ∣ y ^ 2 - (a * b : ℕ) := by
        refine dvd_trans ?_ hy
        exact Int.natCast_dvd_natCast.2 (hpc.trans (dvd_pow_self c two_ne_zero))
      have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 h1
      push_cast at this
      linear_combination this
    have hy0 : (y : ZMod p) ≠ 0 := by
      intro h0
      rw [h0] at hy'
      exact mul_ne_zero ha hb (by linear_combination -hy')
    have h2 : IsSquare (2 : ZMod p) := by
      refine ⟨(a + b) / y, ?_⟩
      field_simp
      linear_combination 2 * hy' - hs
    have h4 : p % 4 ≠ 3 :=
      ZMod.mod_four_ne_three_of_sq_eq_neg_sq' (x := (b : ZMod p)) (y := (a : ZMod p)) ha
        (by linear_combination hs)
    have := (ZMod.exists_sq_eq_two_iff hp2).1 h2
    omega
  · intro hp
    obtain ⟨x, hx⟩ := two_sq c hp
    have ho := odd_of c hp
    obtain ⟨s, k, hk⟩ := lift c ho x hx
    obtain ⟨m, hm⟩ := ho.pow (n := 2)
    refine ⟨(a + b) * s * (m + 1), ?_⟩
    push_cast
    have e : (2 * (m + 1)) = (c : ℤ) ^ 2 + 1 := by linear_combination -hm
    -- 4 (m+1)^2 = (c^2+1)^2, (a+b)^2 = c^2 + 2ab, s^2 = 2 + c^2 k
    refine ⟨s ^ 2 * (m + 1) ^ 2 + 2 * a * b * k * (m + 1) ^ 2 + a * b * ((c : ℤ) ^ 2 + 2), ?_⟩
    linear_combination (s ^ 2 * (m + 1) ^ 2) * hZ + (2 * a * b * (m + 1) ^ 2) * hk
      + (a * b * (2 * (m + 1) + (c : ℤ) ^ 2 + 1)) * e

end OMA.P_mo_201935_c2

open OMA.P_mo_201935_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_201935_c2.main := by
  intro a b c hc h
  rw [sq_iff]
  obtain ⟨a', b', hcop, ha, hb⟩ := Nat.exists_coprime a b
  have hg : 0 < Nat.gcd a b := by
    rcases Nat.eq_zero_or_pos (Nat.gcd a b) with h0 | h0
    · rw [Nat.gcd_eq_zero_iff] at h0
      obtain ⟨rfl, rfl⟩ := h0
      have : 0 < c ^ 2 := by positivity
      omega
    · exact h0
  generalize Nat.gcd a b = g at *
  subst ha hb
  have hgc : g ∣ c := by
    rw [← Nat.pow_dvd_pow_iff two_ne_zero, ← h]
    exact ⟨a' ^ 2 + b' ^ 2, by ring⟩
  obtain ⟨d, rfl⟩ := hgc
  rw [Nat.mul_div_cancel_left _ hg]
  have hg2 : 0 < g ^ 2 := by positivity
  have h' : a' ^ 2 + b' ^ 2 = d ^ 2 := by
    apply Nat.eq_of_mul_eq_mul_left hg2
    linear_combination h
  rw [← prim a' b' d hcop h']
  have hgz : (g : ℤ) ^ 2 ≠ 0 := by positivity
  constructor
  · rintro ⟨y, k, hk⟩
    push_cast at hk
    have : (g : ℤ) ∣ y := by
      rw [← Int.pow_dvd_pow_iff two_ne_zero]
      exact ⟨d ^ 2 * k + a' * b', by linear_combination hk⟩
    obtain ⟨z, rfl⟩ := this
    refine ⟨z, k, ?_⟩
    push_cast
    apply mul_left_cancel₀ hgz
    linear_combination hk
  · rintro ⟨y, k, hk⟩
    push_cast at hk
    refine ⟨g * y, k, ?_⟩
    push_cast
    linear_combination (g : ℤ) ^ 2 * hk
