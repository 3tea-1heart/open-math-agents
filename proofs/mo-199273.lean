import OMAStatements.S_mo_199273

open OMA.S_mo_199273 Polynomial

namespace OMA.S_mo_199273

private def sectionPoint {R : Type} [CommRing R] (x z y : R)
    (h : IsUnit x ∨ IsUnit z) (e : y ^ 2 = F x z * G x z) : Point R :=
  ⟨x, z, y, 0, 1, 0, h, e, Or.inr (Or.inl isUnit_one), by simp⟩

private theorem atReal :
    Nonempty (Point ℝ) ∧ ∀ P : Point ℝ, splitsAt P := by
  constructor
  · exact ⟨sectionPoint 1 0 (Real.sqrt 60) (Or.inl isUnit_one)
      (by rw [Real.sq_sqrt (by norm_num)]; norm_num [F, G])⟩
  · intro P
    have hf : 0 < F P.x P.z := by
      unfold F
      rcases P.base with h | h <;> have := h.ne_zero <;> positivity
    left
    refine ⟨hf.ne', ?_⟩
    refine ⟨Real.sqrt (F P.x P.z), 0, 1, Or.inr (Or.inr isUnit_one), ?_⟩
    rw [Real.sq_sqrt hf.le]
    ring

variable {p : ℕ} [Fact p.Prime]

private theorem unit_iff_res (a : ℤ_[p]) : IsUnit a ↔ PadicInt.toZMod a ≠ 0 := by
  rw [Ne, ← RingHom.mem_ker, PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal]
  exact not_not.symm

private theorem henselSq {d a : ℤ_[p]} (h : ‖a ^ 2 - d‖ < ‖2 * a‖ ^ 2) :
    ∃ y : ℤ_[p], y ^ 2 = d := by
  let f : Polynomial ℤ_[p] := X ^ 2 - C d
  have hf : ‖f.aeval a‖ < ‖f.derivative.aeval a‖ ^ 2 := by
    simpa [f, derivative_X_pow, one_add_one_eq_two] using h
  obtain ⟨y, hy, _⟩ := hensels_lemma hf
  exact ⟨y, sub_eq_zero.mp (by simpa [f] using hy : y ^ 2 - d = 0)⟩

private theorem liftSq (hp : p ≠ 2) (d : ℤ_[p]) (a : ZMod p)
    (ha : a ≠ 0) (he : a ^ 2 = PadicInt.toZMod d) : ∃ y : ℤ_[p], y ^ 2 = d := by
  have htwo : (2 : ZMod p) ≠ 0 := by
    change ((2 : ℕ) : ZMod p) ≠ 0
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun h => hp ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) Nat.prime_two).mp h)
  have hred : PadicInt.toZMod (a.val : ℤ_[p]) = a := by simp
  apply henselSq (a := (a.val : ℤ_[p]))
  have hu : IsUnit (2 * (a.val : ℤ_[p])) := by
    rw [unit_iff_res, map_mul, hred, map_ofNat]
    exact mul_ne_zero htwo ha
  rw [PadicInt.isUnit_iff.mp hu, one_pow, ← PadicInt.not_isUnit_iff, unit_iff_res]
  simp [he]

private theorem atTwoRoot : ∃ y : ℤ_[2], y ^ 2 = 385 := by
  apply henselSq (a := 1)
  have hn : ‖(2 : ℤ_[2])‖ = (2 : ℝ)⁻¹ := by
    simpa using (PadicInt.norm_p (p := 2))
  rw [show (1 : ℤ_[2]) ^ 2 - 385 = 2 ^ 3 * (-48) by ring, norm_mul, norm_pow,
    mul_one, hn]
  nlinarith [PadicInt.norm_le_one (-48 : ℤ_[2])]

private def good {q : ℕ} (d : ZMod q) := ∃ a : ZMod q, a ≠ 0 ∧ a ^ 2 = d

private theorem badChar {d : ZMod p} (hd : d ≠ 0) (h : ¬good d) :
    quadraticChar (ZMod p) d = -1 := by
  apply quadraticChar_neg_one_iff_not_isSquare.mpr
  intro hs
  obtain ⟨a, rfl⟩ := hs.exists_sq
  exact h ⟨a, fun ha => hd (by simp [ha]), rfl⟩

private theorem exceptional :
    good (385 : ZMod 3) ∧ good (924 : ZMod 5) ∧ good (60 : ZMod 7) ∧ good (60 : ZMod 11) :=
  ⟨⟨1, by decide, by decide⟩, ⟨2, by decide, by decide⟩,
   ⟨2, by decide, by decide⟩, ⟨4, by decide, by decide⟩⟩

private theorem goodChoice (hp : p ≠ 2) :
    good (60 : ZMod p) ∨ good (385 : ZMod p) ∨ good (924 : ZMod p) := by
  by_cases h3 : p = 3
  · subst p; exact Or.inr (Or.inl exceptional.1)
  by_cases h5 : p = 5
  · subst p; exact Or.inr (Or.inr exceptional.2.1)
  by_cases h7 : p = 7
  · subst p; exact Or.inl exceptional.2.2.1
  by_cases h11 : p = 11
  · subst p; exact Or.inl exceptional.2.2.2
  have hn : (4620 : ZMod p) ≠ 0 := by
    have hpr : p.Prime := Fact.out
    have hh : ¬p ∣ 4620 := by
      rw [show 4620 = 2 * 2 * 3 * 5 * 7 * 11 by decide]
      simp only [hpr.dvd_mul, Nat.prime_dvd_prime_iff_eq hpr (by decide : Nat.Prime 2),
        Nat.prime_dvd_prime_iff_eq hpr (by decide : Nat.Prime 3),
        Nat.prime_dvd_prime_iff_eq hpr (by decide : Nat.Prime 5),
        Nat.prime_dvd_prime_iff_eq hpr (by decide : Nat.Prime 7),
        Nat.prime_dvd_prime_iff_eq hpr (by decide : Nat.Prime 11)]
      tauto
    simpa using mt (ZMod.natCast_eq_zero_iff 4620 p).mp hh
  have he : (60 : ZMod p) * 385 * 924 = 4620 ^ 2 := by ring
  have hprod : (60 : ZMod p) * 385 * 924 ≠ 0 := he.symm ▸ pow_ne_zero 2 hn
  rw [mul_ne_zero_iff, mul_ne_zero_iff] at hprod
  by_contra! hb
  have hc := quadraticChar_sq_one' hn
  rw [← he, map_mul, map_mul, badChar hprod.1.1 hb.1, badChar hprod.1.2 hb.2.1,
    badChar hprod.2 hb.2.2] at hc
  norm_num at hc

private theorem localExists (p : ℕ) [Fact p.Prime] : Nonempty (Point ℤ_[p]) := by
  by_cases hp : p = 2
  · subst p
    obtain ⟨y, hy⟩ := atTwoRoot
    exact ⟨sectionPoint 0 1 y (Or.inr isUnit_one) (by norm_num [F, G]; exact hy)⟩
  rcases goodChoice hp with ⟨a, ha, he⟩ | ⟨a, ha, he⟩ | ⟨a, ha, he⟩
  · obtain ⟨y, hy⟩ := liftSq hp 60 a ha (by rw [map_ofNat]; exact he)
    exact ⟨sectionPoint 1 0 y (Or.inl isUnit_one) (by norm_num [F, G]; exact hy)⟩
  · obtain ⟨y, hy⟩ := liftSq hp 385 a ha (by rw [map_ofNat]; exact he)
    exact ⟨sectionPoint 0 1 y (Or.inr isUnit_one) (by norm_num [F, G]; exact hy)⟩
  · obtain ⟨y, hy⟩ := liftSq hp 924 a ha (by rw [map_ofNat]; exact he)
    exact ⟨sectionPoint 1 1 y (Or.inl isUnit_one) (by norm_num [F, G]; exact hy)⟩

private theorem eliminate {R : Type} [CommRing R] {x z : R}
    (hf : F x z = 0) (hg : G x z = 0) : (17218 : R) * z ^ 6 = 0 := by
  unfold F at hf
  unfold G at hg
  linear_combination 363 * z ^ 2 * hf - (33 * x ^ 2 + 115 * z ^ 2) * (3 * hg - 20 * hf)

private theorem otherChart (P : Point ℤ_[p]) (hf : F P.x P.z = 0) : G P.x P.z ≠ 0 := by
  intro hg
  have hz : P.z = 0 := by
    by_contra h
    exact mul_ne_zero (by norm_num : (17218 : ℤ_[p]) ≠ 0) (pow_ne_zero 6 h) (eliminate hf hg)
  have hx := (P.base.resolve_right (by simp [hz])).ne_zero
  norm_num [F, hz, hx] at hf

-- 两个四次式在惰性素数处没有共同的射影零点。
private theorem separated (hp : p % 4 = 3) (x z : ZMod p) (hxz : x ≠ 0 ∨ z ≠ 0)
    (hf : F x z = 0) : G x z ≠ 0 := by
  intro hg
  have hd := eliminate hf hg
  unfold F at hf
  unfold G at hg
  by_cases hz : z = 0
  · subst z
    have hx : x ≠ 0 := hxz.resolve_right (not_not.mpr rfl)
    apply pow_ne_zero 4 hx
    linear_combination 7 * hf - hg
  have hd' := (mul_eq_zero.mp hd).resolve_right (pow_ne_zero 6 hz)
  have hh : (33 : ZMod p) ^ 2 = -127 ^ 2 := by linear_combination hd'
  have h33 : (33 : ZMod p) = 0 := by
    by_contra hn
    exact ZMod.mod_four_ne_three_of_sq_eq_neg_sq hn hh hp
  have h127 : (127 : ZMod p) = 0 := by
    by_contra hn
    exact ZMod.mod_four_ne_three_of_sq_eq_neg_sq' hn hh hp
  apply (one_ne_zero : (1 : ZMod p) ≠ 0)
  linear_combination -50 * h33 + 13 * h127

private theorem unitSumSq (hp : p ≠ 2) (d : ℤ_[p]) (hu : IsUnit d) :
    ∃ a b : ℤ_[p], a ^ 2 + b ^ 2 = d := by
  obtain ⟨r, s, hrs⟩ := ZMod.sq_add_sq p (PadicInt.toZMod d)
  by_cases hr : r = 0
  · rw [hr, zero_pow (by decide : 2 ≠ 0), zero_add] at hrs
    have hs : s ≠ 0 := fun h => (unit_iff_res d).mp hu (by simp [← hrs, h])
    obtain ⟨b, hb⟩ := liftSq hp d s hs hrs
    exact ⟨0, b, by simp [hb]⟩
  · have he : r ^ 2 = PadicInt.toZMod (d - (s.val : ℤ_[p]) ^ 2) := by
      rw [map_sub, map_pow, map_natCast, ZMod.natCast_zmod_val, ← hrs, add_sub_cancel_right]
    obtain ⟨a, ha⟩ := liftSq hp _ r hr he
    exact ⟨a, s.val, by rw [ha, sub_add_cancel]⟩

private theorem atOdd (hp : p ≠ 2) (P : Point ℤ_[p]) : splitsAt P := by
  by_cases h4 : p % 4 = 3
  · by_cases hu : IsUnit (F P.x P.z)
    · obtain ⟨a, b, hab⟩ := unitSumSq hp _ hu
      exact Or.inl ⟨hu.ne_zero, a, b, 1, Or.inr (Or.inr isUnit_one), by simp [hab]⟩
    · have hg : IsUnit (G P.x P.z) := by
        rw [unit_iff_res] at hu ⊢
        push Not at hu
        simp only [F, G, map_add, map_mul, map_ofNat, map_pow] at hu ⊢
        exact separated h4 _ _ (P.base.imp (unit_iff_res _).mp (unit_iff_res _).mp) hu
      obtain ⟨a, b, hab⟩ := unitSumSq hp _ hg
      by_cases hf : F P.x P.z = 0
      · exact Or.inr ⟨hf, hg.ne_zero, a, b, 1, Or.inr (Or.inr isUnit_one), by simp [hab]⟩
      left
      refine ⟨hf, P.y * a, P.y * b, G P.x P.z, Or.inr (Or.inr hg), ?_⟩
      rw [mul_pow, mul_pow, ← mul_add, hab, P.cover]
      ring
  · obtain ⟨r, hr⟩ := (ZMod.exists_sq_eq_neg_one_iff.mpr h4).exists_sq
    have hn : r ≠ 0 := by intro h; simp [h] at hr
    obtain ⟨a, ha⟩ := liftSq hp (-1) r hn (by simp [← hr])
    have hall : ∀ d : ℤ_[p], normConic d :=
      fun d => ⟨a, 1, 0, Or.inr (Or.inl isUnit_one), by simp [ha]⟩
    by_cases hf : F P.x P.z = 0
    · exact Or.inr ⟨hf, otherChart P hf, hall _⟩
    · exact Or.inl ⟨hf, hall _⟩

private theorem unit8 (x : ZMod 8) (h : IsUnit x) : x ^ 2 = 1 := by
  obtain ⟨y, hy⟩ := isUnit_iff_dvd_one.mp h
  exact (by decide : ∀ a b : ZMod 8, 1 = a * b → a ^ 2 = 1) x y hy

private theorem F8 (x z : ZMod 8) (h : IsUnit x ∨ IsUnit z) :
    F x z = 3 ∨ F x z = 6 := by
  have he : ∀ a : ZMod 8, 3 + 11 * a ^ 4 = 3 ∨ 3 + 11 * a ^ 4 = 6 := by decide
  have he' : ∀ a : ZMod 8, 3 * a ^ 4 + 11 = 3 ∨ 3 * a ^ 4 + 11 = 6 := by decide
  unfold F
  rcases h with h | h
  · rw [show x ^ 4 = 1 by rw [show 4 = 2 * 2 by decide, pow_mul, unit8 x h, one_pow], mul_one]
    exact he z
  · rw [show z ^ 4 = 1 by rw [show 4 = 2 * 2 by decide, pow_mul, unit8 z h, one_pow], mul_one]
    exact he' x

private theorem noSum8 (a b : ZMod 8) : a ^ 2 + b ^ 2 ≠ 3 ∧ a ^ 2 + b ^ 2 ≠ 6 := by
  decide +revert

private theorem noConic8 {d : ZMod 8} (hd : d = 3 ∨ d = 6) : ¬normConic d := by
  rintro ⟨a, b, t, h, he⟩
  have h1 : ∀ r s : ZMod 8, 1 + r ^ 2 ≠ 3 * s ^ 2 ∧ 1 + r ^ 2 ≠ 6 * s ^ 2 := by decide
  rcases h with h | h | h
  · rw [unit8 a h] at he
    rcases hd with rfl | rfl
    · exact (h1 b t).1 he
    · exact (h1 b t).2 he
  · rw [add_comm, unit8 b h] at he
    rcases hd with rfl | rfl
    · exact (h1 a t).1 he
    · exact (h1 a t).2 he
  · rw [unit8 t h, mul_one] at he
    exact hd.elim (fun e => (noSum8 a b).1 (he.trans e)) (fun e => (noSum8 a b).2 (he.trans e))

private theorem atTwo (P : Point ℤ_[2]) : ¬normConic (F P.x P.z) := by
  let f : ℤ_[2] →+* ZMod 8 := PadicInt.toZModPow 3
  have h := F8 (f P.x) (f P.z) (P.base.imp (·.map f) (·.map f))
  rintro ⟨a, b, t, hab, he⟩
  apply noConic8 h
  refine ⟨f a, f b, f t, hab.imp (·.map f) (Or.imp (·.map f) (·.map f)), ?_⟩
  simpa only [F, map_add, map_mul, map_pow, map_ofNat] using congrArg f he

-- 对有理点，奇素数处的条件迫使 F 为两个整数的平方和。
private theorem primitive {x z : ℕ} (hc : x.Coprime z) {q : ℕ} (hq : q.Prime) :
    ¬q ∣ x ∨ ¬q ∣ z := by
  by_contra! h
  exact hq.ne_one (Nat.eq_one_of_dvd_coprimes hc h.1 h.2)

private theorem natObstruction {x z : ℕ} (hc : x.Coprime z) :
    ¬IsSquare (F x z * G x z) := by
  intro h
  obtain ⟨y, hy⟩ := h.exists_sq
  have hs : ∃ a b : ℕ, F x z = a ^ 2 + b ^ 2 := by
    apply Nat.eq_sq_add_sq_iff.mpr
    intro q hq h4
    have hpr := Nat.prime_of_mem_primeFactors hq
    have : Fact q.Prime := ⟨hpr⟩
    have hf : F (x : ZMod q) z = 0 := by
      have hd := (ZMod.natCast_eq_zero_iff _ q).mpr (Nat.dvd_of_mem_primeFactors hq)
      simpa only [F, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hd
    have hxz : (x : ZMod q) ≠ 0 ∨ (z : ZMod q) ≠ 0 := by
      simp only [Ne, ZMod.natCast_eq_zero_iff]
      exact primitive hc hpr
    have hg : ¬q ∣ G x z := by
      intro hd
      apply separated h4 _ _ hxz hf
      simpa only [G, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using
        (ZMod.natCast_eq_zero_iff _ q).mpr hd
    have hfn : F x z ≠ 0 := (Nat.mem_primeFactors.mp hq).2.2
    have hgn : G x z ≠ 0 := fun he => hg (by rw [he]; exact dvd_zero q)
    have he := congrArg (padicValNat q) hy
    rw [padicValNat.mul hfn hgn, padicValNat.eq_zero_of_not_dvd hg, add_zero,
      padicValNat.pow] at he
    exact ⟨padicValNat q y, he.trans (two_mul _)⟩
  obtain ⟨a, b, hab⟩ := hs
  have hxz : IsUnit (x : ZMod 8) ∨ IsUnit (z : ZMod 8) := by
    exact (primitive hc Nat.prime_two).imp
      (ZMod.isUnit_natCast_iff_not_dvd_pow Nat.prime_two (by decide : 0 < 3)).mpr
      (ZMod.isUnit_natCast_iff_not_dvd_pow Nat.prime_two (by decide : 0 < 3)).mpr
  have he : F (x : ZMod 8) z = (a : ZMod 8) ^ 2 + (b : ZMod 8) ^ 2 := by
    simpa only [F, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using
      congrArg (fun n : ℕ => (n : ZMod 8)) hab
  have hd := F8 _ _ hxz
  rw [he] at hd
  exact hd.elim (noSum8 a b).1 (noSum8 a b).2

private theorem scaled (P : Point ℚ) (k : ℚ) :
    F (P.x * k) (P.z * k) * G (P.x * k) (P.z * k) = (P.y * k ^ 4) ^ 2 := by
  rw [mul_pow P.y, P.cover]
  unfold F G
  ring

private theorem noRational (P : Point ℚ) : False := by
  by_cases hz : P.z = 0
  · have hx := (P.base.resolve_right (by simp [hz])).ne_zero
    have he := scaled P P.x⁻¹
    rw [hz, zero_mul, mul_inv_cancel₀ hx] at he
    apply natObstruction (show Nat.Coprime 1 0 by decide)
    apply Rat.isSquare_natCast_iff.mp
    rw [isSquare_iff_exists_sq]
    exact ⟨P.y * (P.x⁻¹) ^ 4, by norm_num [F, G] at he ⊢; exact he⟩
  let r : ℚ := P.x / P.z
  let k : ℚ := r.den / P.z
  have hx : P.x * k = r.num := by
    calc
      P.x * k = r * r.den := by unfold k r; ring
      _ = r.num := (eq_div_iff (show (r.den : ℚ) ≠ 0 by exact_mod_cast r.den_ne_zero)).mp
        r.num_div_den.symm
  have hz' : P.z * k = r.den := by unfold k; field_simp
  have he := scaled P k
  rw [hx, hz'] at he
  apply natObstruction r.reduced
  apply Rat.isSquare_natCast_iff.mp
  refine (isSquare_iff_exists_sq _).mpr ⟨P.y * k ^ 4, ?_⟩
  unfold F G at he ⊢
  push_cast
  rw [Nat.cast_natAbs, Int.cast_abs, (show Even 4 by decide).pow_abs, sq_abs]
  exact he

end OMA.S_mo_199273

theorem OMA.solution : type_of% @OMA.S_mo_199273.main := by
  refine ⟨atReal, ?_, ⟨noRational⟩⟩
  intro p hp
  refine ⟨localExists p, fun P => ⟨?_, fun h => atOdd h P⟩⟩
  intro h he
  subst p
  apply atTwo P
  rcases h with h | h
  · exact h.2
  · rw [h.1]
    exact ⟨0, 0, 1, Or.inr (Or.inr isUnit_one), by simp⟩
