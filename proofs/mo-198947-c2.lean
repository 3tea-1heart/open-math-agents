import OMAStatements.S_mo_198947_c2

namespace OMA.P_mo_198947_c2
open OMA.S_mo_198947_c2

lemma mem_R {x : ℚ} : x ∈ R ↔ ∀ p : ℕ, IsTwin p → ¬ p ∣ x.den := Iff.rfl

lemma inv_mem {n : ℕ} (hn : n ≠ 0) (h : ∀ p : ℕ, IsTwin p → ¬ p ∣ n) : ((n : ℚ))⁻¹ ∈ R := by
  rw [mem_R]
  have : ((n : ℚ)⁻¹).den = n := by
    rw [Rat.inv_natCast_den, if_neg hn]
  rwa [this]

lemma isUnit_cast {n : ℕ} (hn : n ≠ 0) (h : ∀ p : ℕ, IsTwin p → ¬ p ∣ n) :
    IsUnit ((n : ℕ) : R) := by
  refine IsUnit.of_mul_eq_one ⟨_, inv_mem hn h⟩ ?_
  apply Subtype.ext
  have : (n : ℚ) ≠ 0 := by exact_mod_cast hn
  simp [this]

lemma dvd_iff {p : ℕ} (hp : IsTwin p) (x : R) :
    ((p : ℕ) : R) ∣ x ↔ (p : ℤ) ∣ (x : ℚ).num := by
  have hpi : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp.1
  constructor
  · rintro ⟨c, hc⟩
    have h1 : (x : ℚ) = p * (c : ℚ) := by rw [hc]; simp
    have h2 : ((x : ℚ).num : ℚ) * (c : ℚ).den = p * (c : ℚ).num * (x : ℚ).den := by
      have hx := Rat.mul_den_eq_num (x : ℚ)
      have hc' := Rat.mul_den_eq_num (c : ℚ)
      rw [← hx, ← hc', h1]; ring
    have h3 : (x : ℚ).num * ((c : ℚ).den : ℤ) = p * (c : ℚ).num * ((x : ℚ).den : ℤ) := by
      exact_mod_cast h2
    have h4 : (p : ℤ) ∣ (x : ℚ).num * ((c : ℚ).den : ℤ) := by
      rw [h3, mul_assoc]; exact dvd_mul_right _ _
    rcases hpi.dvd_or_dvd h4 with h | h
    · exact h
    · exact absurd (Int.natCast_dvd_natCast.1 h) (c.2 p hp)
  · rintro ⟨k, hk⟩
    refine ⟨((k : ℤ) : R) * ⟨_, inv_mem (x : ℚ).den_ne_zero x.2⟩, ?_⟩
    apply Subtype.ext
    have h1 : (x : ℚ) = ((x : ℚ).num : ℚ) / (x : ℚ).den := (Rat.num_div_den _).symm
    rw [hk] at h1
    refine h1.trans ?_
    push_cast
    rw [div_eq_mul_inv, mul_assoc]

lemma prime_cast {p : ℕ} (hp : IsTwin p) : Prime ((p : ℕ) : R) := by
  have hpi : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp.1
  refine ⟨by exact_mod_cast hp.1.ne_zero, ?_, ?_⟩
  · intro h
    have := (dvd_iff hp 1).1 h.dvd
    simp at this
    exact hpi.not_isUnit (isUnit_of_dvd_one this)
  · intro a b h
    rw [dvd_iff hp] at h ⊢
    rw [dvd_iff hp]
    apply hpi.dvd_or_dvd
    have h1 := Rat.mul_num_den' (a : ℚ) (b : ℚ)
    have h2 : (p : ℤ) ∣ (a : ℚ).num * (b : ℚ).num * (((a : ℚ) * (b : ℚ)).den : ℤ) := by
      rw [← h1, mul_assoc]; exact Dvd.dvd.mul_right h _
    rcases hpi.dvd_or_dvd h2 with h | h
    · exact h
    · exact absurd (Int.natCast_dvd_natCast.1 h) ((a * b).2 p hp)

lemma exists_prime_factor {x : R} (hx : Prime x) (n : ℕ) :
    n ≠ 0 → x ∣ ((n : ℕ) : R) → ∃ q : ℕ, q.Prime ∧ x ∣ ((q : ℕ) : R) := by
  induction n using induction_on_primes with
  | zero => intro h; exact absurd rfl h
  | one => intro _ h; exact absurd (isUnit_of_dvd_one (by simpa using h)) hx.not_isUnit
  | prime_mul p a hp ih =>
    intro h0 h
    rw [Nat.cast_mul] at h
    rcases hx.dvd_or_dvd h with h | h
    · exact ⟨p, hp, h⟩
    · exact ih (right_ne_zero_of_mul h0) h

lemma exists_twin {x : R} (hx : Prime x) : ∃ p : ℕ, IsTwin p ∧ Associated ((p : ℕ) : R) x := by
  have h1 : x ∣ (((x : ℚ).num : ℤ) : R) := by
    refine ⟨(((x : ℚ).den : ℕ) : R), Subtype.ext ?_⟩
    have := Rat.mul_den_eq_num (x : ℚ)
    push_cast
    exact this.symm
  have h2 : x ∣ (((x : ℚ).num.natAbs : ℕ) : R) := by
    rcases Int.natAbs_eq (x : ℚ).num with h | h
    · rw [h, Int.cast_natCast] at h1; exact h1
    · rw [h, Int.cast_neg, dvd_neg, Int.cast_natCast] at h1; exact h1
  have h0 : (x : ℚ).num.natAbs ≠ 0 := by
    intro h
    apply hx.ne_zero
    apply Subtype.ext
    simpa using h
  obtain ⟨q, hq, hxq⟩ := exists_prime_factor hx _ h0 h2
  have ht : IsTwin q := by
    by_contra hn
    refine hx.not_isUnit (isUnit_of_dvd_unit hxq (isUnit_cast hq.ne_zero ?_))
    intro p hp hd
    rw [(Nat.prime_dvd_prime_iff_eq hp.1 hq).1 hd] at hp
    exact hn hp
  exact ⟨q, ht, (hx.associated_of_dvd (prime_cast ht) hxq).symm⟩

lemma image_eq : Associates.mk '' {x : R | Prime x} =
    (fun p : ℕ => Associates.mk ((p : ℕ) : R)) '' {p | IsTwin p} := by
  ext a
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨p, hp, h⟩ := exists_twin hx
    exact ⟨p, hp, Associates.mk_eq_mk_iff_associated.2 h⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨_, prime_cast hp, rfl⟩

lemma injOn : Set.InjOn (fun p : ℕ => Associates.mk ((p : ℕ) : R)) {p | IsTwin p} := by
  intro p hp q hq h
  have h1 := (Associates.mk_eq_mk_iff_associated.1 h).dvd
  rw [dvd_iff hp] at h1
  have h2 : (p : ℤ) ∣ (q : ℤ) := by simpa using h1
  exact (Nat.prime_dvd_prime_iff_eq hp.1 hq.1).1 (Int.natCast_dvd_natCast.1 h2)

lemma twin_infinite : {p | IsTwin p}.Infinite ↔ {p : ℕ | p.Prime ∧ (p + 2).Prime}.Infinite := by
  constructor
  · intro h
    by_contra hf
    rw [Set.not_infinite] at hf
    refine h ((hf.union (hf.image (· + 2))).subset ?_)
    rintro p ⟨hp, q, hq, rfl | rfl⟩
    · exact Or.inl ⟨hp, hq⟩
    · exact Or.inr ⟨q, ⟨hq, hp⟩, rfl⟩
  · intro h
    exact h.mono fun p hp => ⟨hp.1, p + 2, hp.2, Or.inl rfl⟩

end OMA.P_mo_198947_c2

theorem OMA.solution : type_of% @OMA.S_mo_198947_c2.main := by
  refine ⟨inferInstance, ?_⟩
  rw [OMA.P_mo_198947_c2.image_eq, Set.infinite_image_iff OMA.P_mo_198947_c2.injOn]
  exact OMA.P_mo_198947_c2.twin_infinite
