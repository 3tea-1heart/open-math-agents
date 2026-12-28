import OMAStatements.S_mo_201935_c2

namespace OMA.P_mo_201935_c2

theorem square_iff_dvd (n : ℕ) (a : ℤ) :
    IsSquare (a : ZMod n) ↔ ∃ x : ℤ, (n : ℤ) ∣ x ^ 2 - a := by
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨x.cast, (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp ?_⟩
    simpa only [Int.cast_pow, Int.cast_mul, ZMod.intCast_zmod_cast, pow_two] using hx
  · rintro ⟨x, hx⟩
    refine ⟨(x : ZMod n), ?_⟩
    simpa only [Int.cast_pow, Int.cast_mul, pow_two] using
      (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr hx

theorem scale_square (d c : ℕ) (hd : d ≠ 0) (a : ℤ) :
    IsSquare (((d : ℤ) ^ 2 * a : ℤ) : ZMod ((d * c) ^ 2)) ↔
      IsSquare (a : ZMod (c ^ 2)) := by
  rw [square_iff_dvd, square_iff_dvd]
  push_cast
  have hd' : (d : ℤ) ^ 2 ≠ 0 := pow_ne_zero _ (by exact_mod_cast hd)
  have cancel (x : ℤ) :
      ((d : ℤ) * c) ^ 2 ∣ ((d : ℤ) * x) ^ 2 - (d : ℤ) ^ 2 * a ↔
        (c : ℤ) ^ 2 ∣ x ^ 2 - a := by
    rw [mul_pow, mul_pow, ← mul_sub, mul_dvd_mul_iff_left hd']
  constructor
  · rintro ⟨x, hx⟩
    have hdiv : (d : ℤ) ^ 2 ∣ x ^ 2 := by
      have hsub := (pow_dvd_pow_of_dvd (dvd_mul_right (d : ℤ) (c : ℤ)) 2).trans hx
      simpa using dvd_add hsub (dvd_mul_right ((d : ℤ) ^ 2) a)
    obtain ⟨y, rfl⟩ := (Int.pow_dvd_pow_iff two_ne_zero).mp hdiv
    exact ⟨y, (cancel y).mp hx⟩
  · rintro ⟨x, hx⟩
    exact ⟨(d : ℤ) * x, (cancel x).mpr hx⟩

theorem square_two_prime_power {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hs : IsSquare (2 : ZMod p)) (k : ℕ) : IsSquare (2 : ZMod (p ^ (k + 1))) := by
  letI : Fact p.Prime := ⟨hp⟩
  have htwo : (2 : ZMod p) ≠ 0 := by
    exact (ZMod.isUnit_prime_of_not_dvd Nat.prime_two
      (fun h => hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h).symm)).ne_zero
  have hc : ∀ k : ℕ, ∃ x : ℤ, (p : ℤ) ^ (k + 1) ∣ x ^ 2 - 2 := by
    intro k
    induction k with
    | zero =>
      simpa using (square_iff_dvd p 2).mp (by simpa using hs)
    | succ k ih =>
      obtain ⟨x, t, ht⟩ := ih
      have hx : (x : ZMod p) ^ 2 = 2 := by
        have h := congrArg (fun a : ℤ => (a : ZMod p)) ht
        exact sub_eq_zero.mp (by simpa using h)
      have hx0 : (x : ZMod p) ≠ 0 := by
        intro h
        exact htwo (by simpa [h] using hx.symm)
      let z : ZMod p := -(t : ZMod p) / (2 * x)
      let y : ℤ := z.cast
      have hy : (y : ZMod p) = z := ZMod.intCast_zmod_cast z
      have hd : (p : ℤ) ∣ t + 2 * x * y + (p : ℤ) ^ (k + 1) * y ^ 2 := by
        apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
        push_cast
        rw [hy, ZMod.natCast_self, zero_pow (by omega : k + 1 ≠ 0), zero_mul, add_zero]
        rw [mul_comm (2 * (x : ZMod p)), show z * (2 * (x : ZMod p)) = -(t : ZMod p) from
          div_mul_cancel₀ _ (mul_ne_zero htwo hx0), add_neg_cancel]
      refine ⟨x + (p : ℤ) ^ (k + 1) * y, ?_⟩
      rw [show (x + (p : ℤ) ^ (k + 1) * y) ^ 2 - 2 =
        (p : ℤ) ^ (k + 1) * (t + 2 * x * y + (p : ℤ) ^ (k + 1) * y ^ 2) by
          linear_combination ht, pow_succ]
      exact mul_dvd_mul_left _ hd
  simpa using (square_iff_dvd (p ^ (k + 1)) 2).mpr (by push_cast; exact hc k)

theorem square_two_of_factors (n : ℕ) (hn : n ≠ 0)
    (h : ∀ p : ℕ, p.Prime → p ∣ n → p % 8 = 1) : IsSquare (2 : ZMod n) := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => contradiction
  | one => exact ⟨0, Subsingleton.elim _ _⟩
  | prime_pow p k hp hk =>
    letI : Fact p.Prime := ⟨hp⟩
    have hm := h p hp (dvd_pow_self p hk.ne')
    have hp2 : p ≠ 2 := by omega
    obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = j + 1 := ⟨k - 1, by omega⟩
    exact square_two_prime_power hp hp2 ((ZMod.exists_sq_eq_two_iff hp2).mpr (Or.inl hm)) j
  | coprime a b ha hb hab iha ihb =>
    obtain ⟨x, hx⟩ := iha (by omega) (fun p hp hpa => h p hp (hpa.trans (dvd_mul_right a b)))
    obtain ⟨y, hy⟩ := ihb (by omega) (fun p hp hpb => h p hp (hpb.trans (dvd_mul_left b a)))
    have hs : IsSquare (2 : ZMod a × ZMod b) := ⟨(x, y), Prod.ext hx hy⟩
    simpa only [map_ofNat] using hs.map (ZMod.chineseRemainder hab).symm

theorem square_cancel {R : Type*} [CommRing R] {a b : R} (hu : IsUnit a)
    (ha : IsSquare a) (hab : IsSquare (a * b)) : IsSquare b := by
  obtain ⟨v, hv⟩ := hu.exists_right_inv
  have ⟨w, hw⟩ := ha.mul hab
  refine ⟨v * w, ?_⟩
  calc
    b = (a * v) * (a * v) * b := by rw [hv, one_mul, one_mul]
    _ = v * v * (a * (a * b)) := by ring
    _ = (v * w) * (v * w) := by rw [hw]; ring

theorem primitive {a b c : ℕ} (hc : c ≠ 0) (hab : a.Coprime b)
    (ht : PythagoreanTriple (a : ℤ) b c) :
    IsSquare ((a * b : ℕ) : ZMod (c ^ 2)) ↔
      ∀ p : ℕ, p.Prime → p ∣ c → p % 8 = 1 := by
  have hg : Int.gcd (a : ℤ) b = 1 := by simpa using hab
  have ht' : a ^ 2 + b ^ 2 = c ^ 2 := by exact_mod_cast (show
    (a : ℤ) ^ 2 + (b : ℤ) ^ 2 = (c : ℤ) ^ 2 by simpa only [pow_two] using ht.eq)
  have hodd : ¬ 2 ∣ c := by
    intro h
    have hz : (c : ℤ) % 2 = 0 := Int.emod_eq_zero_of_dvd (by exact_mod_cast h)
    have he := congrArg (fun x : ℤ => x % 2) ht.eq
    rcases ht.even_odd_of_coprime hg with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
      norm_num [Int.add_emod, Int.mul_emod, ha, hb, hz] at he
  have hs : IsSquare (2 * ((a * b : ℕ) : ZMod (c ^ 2))) := by
    have he := congrArg (fun x : ℕ => (x : ZMod (c ^ 2))) ht'
    push_cast at he
    have hz : ((c : ZMod (c ^ 2)) ^ 2) = 0 := by
      rw [← Nat.cast_pow, ZMod.natCast_self]
    rw [hz] at he
    refine ⟨(a : ZMod (c ^ 2)) + b, ?_⟩
    push_cast
    linear_combination -he
  constructor
  · intro h p hp hpc
    letI : Fact p.Prime := ⟨hp⟩
    let f := ZMod.castHom (hpc.trans (dvd_pow_self c two_ne_zero)) (ZMod p)
    have ha : a.Coprime c := by simpa using ht.symm.coprime_of_coprime (by simpa [Int.gcd_comm] using hg)
    have hb : b.Coprime c := by simpa using ht.coprime_of_coprime hg
    have hu : IsUnit ((a * b : ℕ) : ZMod p) :=
      (ZMod.isUnit_iff_coprime _ _).mpr ((ha.mul_left hb).of_dvd_right hpc)
    have hp2 : p ≠ 2 := fun e => hodd (e ▸ hpc)
    have h₂ : IsSquare (2 : ZMod p) := square_cancel hu
      (by simpa only [map_natCast] using h.map f)
      (by simpa only [map_mul, map_ofNat, map_natCast, mul_comm] using hs.map f)
    have hm := (ZMod.exists_sq_eq_two_iff hp2).mp h₂
    have hn := ZMod.isSquare_neg_one_of_eq_sq_add_sq_of_coprime ht'.symm hab
    have h4 := Nat.mod_four_ne_three_of_mem_primeFactors_of_isSquare_neg_one
      (Nat.mem_primeFactors.mpr ⟨hp, hpc.trans (dvd_pow_self c two_ne_zero), pow_ne_zero _ hc⟩) hn
    omega
  · intro h
    have hu : IsUnit (2 : ZMod (c ^ 2)) :=
      ZMod.isUnit_prime_of_not_dvd Nat.prime_two (fun h => hodd (Nat.prime_two.dvd_of_dvd_pow h))
    exact square_cancel hu (square_two_of_factors _ (pow_ne_zero _ hc)
      (fun p hp hpc => h p hp (hp.dvd_of_dvd_pow hpc))) hs

end OMA.P_mo_201935_c2

open OMA.P_mo_201935_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_201935_c2.main := by
  intro a b c hc h
  have ht : PythagoreanTriple (a : ℤ) b c := by
    unfold PythagoreanTriple
    exact_mod_cast (by simpa only [pow_two] using h : a * a + b * b = c * c)
  have hd : a.gcd b ≠ 0 := by
    intro he
    obtain ⟨rfl, rfl⟩ := Nat.gcd_eq_zero_iff.mp he
    exact (pow_ne_zero 2 hc.ne') (by simpa using h.symm)
  let d := a.gcd b
  have hdc : d ∣ c := by exact_mod_cast ht.gcd_dvd
  have ha : d * (a / d) = a := Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)
  have hb : d * (b / d) = b := Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)
  have hc' : d * (c / d) = c := Nat.mul_div_cancel' hdc
  have hcn : c / d ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hc'
    omega
  have htn : PythagoreanTriple ((a / d : ℕ) : ℤ) (↑(b / d : ℕ)) (↑(c / d : ℕ)) := by
    apply (PythagoreanTriple.mul_iff (d : ℤ) (by exact_mod_cast hd)).mp
    simpa only [← Nat.cast_mul, ha, hb, hc'] using ht
  have hco : (a / d).Coprime (b / d) := Nat.coprime_div_gcd_div_gcd (Nat.pos_of_ne_zero hd)
  have hmod : IsSquare ((a * b : ℕ) : ZMod (c ^ 2)) ↔
      IsSquare ((a / d * (b / d) : ℕ) : ZMod ((c / d) ^ 2)) := by
    have hprod : d ^ 2 * (a / d * (b / d)) = a * b := by
      calc
        _ = (d * (a / d)) * (d * (b / d)) := by ring
        _ = _ := by rw [ha, hb]
    have hprod' : (d : ℤ) ^ 2 * ((a / d * (b / d) : ℕ) : ℤ) = ((a * b : ℕ) : ℤ) := by
      exact_mod_cast hprod
    have hs := scale_square d (c / d) hd (((a / d * (b / d) : ℕ) : ℤ))
    rw [hc', hprod'] at hs
    simpa only [Int.cast_natCast] using hs
  exact hmod.trans (primitive hcn hco htn)
