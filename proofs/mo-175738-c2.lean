import OMAStatements.S_mo_175738_c2
import Mathlib
namespace OMA.P_mo_175738_c2

abbrev C (m n : ℕ) := ZMod (2 ^ m) × ZMod (2 ^ n)

lemma mkHom {A : Type*} [AddCommGroup A] (m n : ℕ) (p q : A)
    (hp : (2 ^ m : ℤ) • p = 0) (hq : (2 ^ n : ℤ) • q = 0) :
    ∃ N : C m n →+ A, ∀ x y : ℤ, N ((x : ZMod (2 ^ m)), (y : ZMod (2 ^ n))) = x • p + y • q := by
  let f : ZMod (2 ^ m) →+ A := ZMod.lift (2 ^ m) ⟨zmultiplesHom A p, by simpa using hp⟩
  let g : ZMod (2 ^ n) →+ A := ZMod.lift (2 ^ n) ⟨zmultiplesHom A q, by simpa using hq⟩
  refine ⟨f.coprod g, fun x y => ?_⟩
  simp [f, g]

lemma surjC {m n : ℕ} (g : C m n) : ∃ x y : ℤ, g = ((x : ZMod (2 ^ m)), (y : ZMod (2 ^ n))) := by
  obtain ⟨a, b⟩ := g
  obtain ⟨x, rfl⟩ := ZMod.intCast_surjective a
  obtain ⟨y, rfl⟩ := ZMod.intCast_surjective b
  exact ⟨x, y, rfl⟩

lemma zeroC {m n : ℕ} (x y : ℤ) :
    (((x : ZMod (2 ^ m)), (y : ZMod (2 ^ n))) : C m n) = 0 ↔ (2 ^ m : ℤ) ∣ x ∧ (2 ^ n : ℤ) ∣ y := by
  rw [Prod.mk_eq_zero, ZMod.intCast_zmod_eq_zero_iff_dvd, ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast; rfl

lemma twoPow {m n : ℕ} (hnm : n ≤ m) (g : C m n) : (2 ^ m : ℤ) • g = 0 := by
  obtain ⟨x, y, rfl⟩ := surjC g
  have : (2 ^ m : ℤ) • (((x : ZMod (2 ^ m)), (y : ZMod (2 ^ n))) : C m n)
      = (((2 ^ m * x : ℤ) : ZMod (2 ^ m)), ((2 ^ m * y : ℤ) : ZMod (2 ^ n))) := by
    ext <;> simp
  rw [this, zeroC]
  exact ⟨dvd_mul_right _ _, (pow_dvd_pow 2 hnm).mul_right _⟩

/-- `1 + N` is an automorphism when `N ∘ N` maps into the doubles. -/
lemma mkAut {m n : ℕ} (hnm : n ≤ m) (N : C m n →+ C m n) (hN : ∀ x, ∃ z, N (N x) = (2 : ℤ) • z) :
    ∃ φ : C m n ≃+ C m n, ∀ x, φ x = x ↔ N x = 0 := by
  let f : C m n →+ C m n := AddMonoidHom.id _ + N
  have hf : ∀ x, f x = x + N x := fun x => rfl
  have inj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    rw [hf] at hx
    have h1 : N x = -x := by rw [eq_neg_iff_add_eq_zero, add_comm]; exact hx
    have h2 : N (N x) = x := by rw [h1, map_neg, h1, neg_neg]
    have h3 : ∀ k : ℕ, ∃ z, x = (2 ^ k : ℤ) • z := by
      intro k
      induction k with
      | zero => exact ⟨x, by simp⟩
      | succ k ih =>
        obtain ⟨z, hz⟩ := ih
        obtain ⟨w, hw⟩ := hN z
        refine ⟨w, ?_⟩
        rw [← h2, hz, map_zsmul, map_zsmul, hw, smul_smul, pow_succ]
    obtain ⟨z, hz⟩ := h3 m
    rw [hz, twoPow hnm]
  have bij : Function.Bijective f := Finite.injective_iff_bijective.mp inj
  refine ⟨AddEquiv.ofBijective f bij, fun x => ?_⟩
  rw [AddEquiv.ofBijective_apply, hf]
  simp

/-- the working form of `mkHom` with values in `C m n` -/
lemma mkAut' {m n : ℕ} (hnm : n ≤ m) (p₁ p₂ q₁ q₂ : ℤ)
    (h1 : (2 ^ m : ℤ) ∣ 2 ^ n * q₁)
    (hN : ∀ x y : ℤ, ∃ u v : ℤ,
      (x * p₁ + y * q₁) * p₁ + (x * p₂ + y * q₂) * q₁ = 2 * u ∧
      (x * p₁ + y * q₁) * p₂ + (x * p₂ + y * q₂) * q₂ = 2 * v) :
    ∃ φ : C m n ≃+ C m n, ∀ x y : ℤ,
      φ ((x : ZMod (2 ^ m)), (y : ZMod (2 ^ n))) = ((x : ZMod (2 ^ m)), (y : ZMod (2 ^ n))) ↔
        (2 ^ m : ℤ) ∣ x * p₁ + y * q₁ ∧ (2 ^ n : ℤ) ∣ x * p₂ + y * q₂ := by
  obtain ⟨N, hN'⟩ := mkHom (A := C m n) m n ((p₁ : ZMod (2 ^ m)), (p₂ : ZMod (2 ^ n)))
    ((q₁ : ZMod (2 ^ m)), (q₂ : ZMod (2 ^ n))) (twoPow hnm _) (by
      have : (2 ^ n : ℤ) • (((q₁ : ZMod (2 ^ m)), (q₂ : ZMod (2 ^ n))) : C m n)
        = (((2 ^ n * q₁ : ℤ) : ZMod (2 ^ m)), ((2 ^ n * q₂ : ℤ) : ZMod (2 ^ n))) := by
        ext <;> simp
      rw [this, zeroC]
      exact ⟨h1, dvd_mul_right _ _⟩)
  have key : ∀ x y : ℤ, N ((x : ZMod (2 ^ m)), (y : ZMod (2 ^ n))) =
      (((x * p₁ + y * q₁ : ℤ) : ZMod (2 ^ m)), ((x * p₂ + y * q₂ : ℤ) : ZMod (2 ^ n))) := by
    intro x y
    rw [hN']
    ext <;> simp
  obtain ⟨φ, hφ⟩ := mkAut hnm N (by
    intro g
    obtain ⟨x, y, rfl⟩ := surjC g
    obtain ⟨u, v, hu, hv⟩ := hN x y
    refine ⟨((u : ZMod (2 ^ m)), (v : ZMod (2 ^ n))), ?_⟩
    rw [key, key, hu, hv]
    ext <;> simp)
  exact ⟨φ, fun x y => by rw [hφ, key, zeroC]⟩

lemma subZ (A : AddSubgroup ℤ) (M : ℕ) (h : (2 ^ M : ℤ) ∈ A) :
    ∃ r ≤ M, ∀ x : ℤ, x ∈ A ↔ (2 ^ r : ℤ) ∣ x := by
  obtain ⟨a, ha⟩ := Int.subgroup_cyclic A
  rw [← AddSubgroup.zmultiples_eq_closure] at ha
  have hx : ∀ x : ℤ, x ∈ A ↔ a ∣ x := fun x => by rw [ha, Int.mem_zmultiples_iff]
  have h2 := (hx _).1 h
  have h3 : a.natAbs ∣ 2 ^ M := by
    have := Int.natAbs_dvd_natAbs.2 h2
    simpa [Int.natAbs_pow] using this
  obtain ⟨r, hr, hr'⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 h3
  refine ⟨r, hr, fun x => ?_⟩
  rw [hx, ← Int.natAbs_dvd, hr']
  push_cast; rfl

lemma structH {m n : ℕ} (hnm : n < m) (H : AddSubgroup (C m n))
    (hH : (((2 ^ (m - 1) : ℤ) : ZMod (2 ^ m)), ((0 : ℤ) : ZMod (2 ^ n))) ∈ H) :
    ∃ r j : ℕ, ∃ c : ℤ, r ≤ m - 1 ∧ j ≤ n ∧ (2 ^ r : ℤ) ∣ 2 ^ (n - j) * c ∧
      ∀ x y : ℤ, (((x : ZMod (2 ^ m)), (y : ZMod (2 ^ n))) ∈ H ↔
        ∃ t, y = 2 ^ j * t ∧ (2 ^ r : ℤ) ∣ x - c * t) := by
  let ι : ℤ × ℤ →+ C m n := (Int.castAddHom _).prodMap (Int.castAddHom _)
  have hι : ∀ x y : ℤ, ι (x, y) = ((x : ZMod (2 ^ m)), (y : ZMod (2 ^ n))) := fun x y => rfl
  let K := H.comap ι
  have hK : ∀ x y : ℤ, (x, y) ∈ K ↔ ((x : ZMod (2 ^ m)), (y : ZMod (2 ^ n))) ∈ H :=
    fun x y => Iff.rfl
  obtain ⟨r, hr, hr'⟩ := subZ (K.comap (AddMonoidHom.inl ℤ ℤ)) (m - 1) hH
  obtain ⟨j, hj, hj'⟩ := subZ (K.map (AddMonoidHom.snd ℤ ℤ)) n (by
    refine ⟨(0, 2 ^ n), ?_, rfl⟩
    show (0, 2 ^ n) ∈ K
    rw [hK, (zeroC _ _).2 ⟨dvd_zero _, dvd_rfl⟩]
    exact H.zero_mem)
  obtain ⟨⟨c, z⟩, hc, hz⟩ := (hj' _).2 dvd_rfl
  simp only [AddMonoidHom.coe_snd] at hz
  subst hz
  replace hc : (c, (2 ^ j : ℤ)) ∈ K := hc
  have hr2 : ∀ x : ℤ, (x, (0 : ℤ)) ∈ K ↔ (2 ^ r : ℤ) ∣ x := hr'
  have hn0 : ∀ y : ℤ, ((0 : ℤ), 2 ^ n * y) ∈ K := by
    intro y
    rw [hK, (zeroC _ _).2 ⟨dvd_zero _, dvd_mul_right _ _⟩]
    exact H.zero_mem
  have hs : ∀ x t : ℤ, (x, 2 ^ j * t) ∈ K ↔ (2 ^ r : ℤ) ∣ x - c * t := by
    intro x t
    rw [← hr2, ← K.add_mem_cancel_right (K.zsmul_mem hc t) (y := (x - c * t, 0))]
    have : (x - c * t, (0 : ℤ)) + t • (c, (2 ^ j : ℤ)) = (x, 2 ^ j * t) := by
      ext <;> simp <;> ring
    rw [this]
  refine ⟨r, j, c, hr, hj, ?_, fun x y => ?_⟩
  · have h1 := (hs 0 (2 ^ (n - j))).1 (by
      have := hn0 1
      have e : (2 : ℤ) ^ n * 1 = 2 ^ j * 2 ^ (n - j) := by
        rw [mul_one, ← pow_add, Nat.add_sub_cancel' hj]
      rwa [e] at this)
    rwa [zero_sub, dvd_neg, mul_comm] at h1
  · rw [← hK]
    constructor
    · intro h
      obtain ⟨t, rfl⟩ := (hj' y).1 ⟨_, h, rfl⟩
      exact ⟨t, rfl, (hs _ _).1 h⟩
    · rintro ⟨t, rfl, h⟩
      exact (hs _ _).2 h

lemma oddpart (c : ℤ) (hc : c ≠ 0) : ∃ (v : ℕ) (k : ℤ), c = 2 ^ v * (2 * k + 1) := by
  obtain ⟨u, hu, h⟩ := FiniteMultiplicity.exists_eq_pow_mul_and_not_dvd (a := (2 : ℤ)) (b := c)
    (Int.finiteMultiplicity_iff.2 ⟨by norm_num, hc⟩)
  rcases Int.even_or_odd' u with ⟨k, rfl | rfl⟩
  · exact absurd (dvd_mul_right _ _) h
  · exact ⟨_, k, hu⟩

lemma pdvd (a b : ℕ) (x : ℤ) : (2 ^ (a + b) : ℤ) ∣ 2 ^ a * x ↔ (2 ^ b : ℤ) ∣ x := by
  rw [pow_add]; exact mul_dvd_mul_iff_left (by positivity)

lemma podd (a : ℕ) (k x : ℤ) (h : (2 ^ a : ℤ) ∣ (2 * k + 1) * x) : (2 ^ a : ℤ) ∣ x := by
  refine IsCoprime.dvd_of_dvd_mul_left ?_ h
  exact IsCoprime.pow_left ⟨-k, 1, by ring⟩

lemma suff {m n : ℕ} (hn : 0 < n) (hnm : n < m) (H : AddSubgroup (C m n)) (r j : ℕ) (c : ℤ)
    (hr : r ≤ m - 1) (hj : j ≤ n) (hc : (2 ^ r : ℤ) ∣ 2 ^ (n - j) * c)
    (hH : ∀ x y : ℤ, (((x : ZMod (2 ^ m)), (y : ZMod (2 ^ n))) ∈ H ↔
        ∃ t, y = 2 ^ j * t ∧ (2 ^ r : ℤ) ∣ x - c * t))
    (hjn : j = n → r ≤ n) : ∃ φ : C m n ≃+ C m n, ∀ g, φ g = g ↔ g ∈ H := by
  suffices h : ∃ φ : C m n ≃+ C m n, ∀ x y : ℤ,
      φ ((x : ZMod (2 ^ m)), (y : ZMod (2 ^ n))) = ((x : ZMod (2 ^ m)), (y : ZMod (2 ^ n))) ↔
        ∃ t, y = 2 ^ j * t ∧ (2 ^ r : ℤ) ∣ x - c * t by
    obtain ⟨φ, hφ⟩ := h
    refine ⟨φ, fun g => ?_⟩
    obtain ⟨x, y, rfl⟩ := surjC g
    rw [hφ, hH]
  by_cases hjn' : j = n
  · subst hjn'
    have hrn := hjn rfl
    rw [Nat.sub_self, pow_zero, one_mul] at hc
    obtain ⟨w, rfl⟩ := Nat.exists_eq_add_of_le hrn
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hnm
    obtain ⟨φ, hφ⟩ := mkAut' hnm.le 0 (2 ^ w) (2 ^ (d + 1)) 0
      (by rw [← pow_add, add_assoc])
      (fun x y => ⟨x * 2 ^ w * 2 ^ d, y * 2 ^ d * 2 ^ w, by ring, by ring⟩)
    refine ⟨φ, fun x y => ?_⟩
    rw [hφ]
    have e1 : (2 ^ (r + w + d + 1) : ℤ) ∣ x * 0 + y * 2 ^ (d + 1) ↔ (2 ^ (r + w) : ℤ) ∣ y := by
      rw [← pdvd (d + 1) (r + w), show d + 1 + (r + w) = r + w + d + 1 by ring,
        show x * 0 + y * 2 ^ (d + 1) = 2 ^ (d + 1) * y by ring]
    have e2 : (2 ^ (r + w) : ℤ) ∣ x * 2 ^ w + y * 0 ↔ (2 ^ r : ℤ) ∣ x := by
      rw [← pdvd w r, add_comm w r, show x * 2 ^ w + y * 0 = 2 ^ w * x by ring]
    rw [e1, e2]
    constructor
    · rintro ⟨⟨t, rfl⟩, h⟩
      exact ⟨t, rfl, dvd_sub h (hc.mul_right _)⟩
    · rintro ⟨t, rfl, h⟩
      exact ⟨dvd_mul_right _ _, by simpa using dvd_add h (hc.mul_right t)⟩
  have hjlt : j < n := lt_of_le_of_ne hj hjn'
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_lt hjlt
  obtain ⟨s, rfl⟩ : ∃ s, m = r + s + 1 := ⟨m - 1 - r, by omega⟩
  rw [show j + i + 1 - j = i + 1 by omega] at hc
  by_cases hA : ∃ e : ℤ, (2 ^ r : ℤ) ∣ c - 2 ^ j * e
  · obtain ⟨e, he⟩ := hA
    have he' : (2 ^ r : ℤ) ∣ 2 ^ (j + i + 1) * e := by
      have := dvd_sub hc (he.mul_left (2 ^ (i + 1)))
      obtain ⟨w, hw⟩ := this
      exact ⟨w, by linear_combination hw⟩
    obtain ⟨φ, hφ⟩ := mkAut' hnm.le (2 ^ (s + 1)) 0 (2 ^ (s + 1) * -e) (2 ^ (i + 1))
      (by
        rw [show r + s + 1 = s + 1 + r by ring,
          show (2 : ℤ) ^ (j + i + 1) * (2 ^ (s + 1) * -e) = 2 ^ (s + 1) * -(2 ^ (j + i + 1) * e) by ring,
          pdvd, dvd_neg]
        exact he')
      (fun x y => ⟨(x * 2 ^ (s + 1) + y * (2 ^ (s + 1) * -e)) * 2 ^ s
        + (y * 2 ^ (i + 1)) * (2 ^ s * -e), (y * 2 ^ (i + 1)) * 2 ^ i, by ring, by ring⟩)
    refine ⟨φ, fun x y => ?_⟩
    rw [hφ]
    have e1 : (2 ^ (r + s + 1) : ℤ) ∣ x * 2 ^ (s + 1) + y * (2 ^ (s + 1) * -e) ↔
        (2 ^ r : ℤ) ∣ x - e * y := by
      rw [← pdvd (s + 1) r, show s + 1 + r = r + s + 1 by ring,
        show x * 2 ^ (s + 1) + y * (2 ^ (s + 1) * -e) = 2 ^ (s + 1) * (x - e * y) by ring]
    have e2 : (2 ^ (j + i + 1) : ℤ) ∣ x * 0 + y * 2 ^ (i + 1) ↔ (2 ^ j : ℤ) ∣ y := by
      rw [← pdvd (i + 1) j, show i + 1 + j = j + i + 1 by ring,
        show x * 0 + y * 2 ^ (i + 1) = 2 ^ (i + 1) * y by ring]
    rw [e1, e2]
    constructor
    · rintro ⟨h, ⟨t, rfl⟩⟩
      refine ⟨t, rfl, ?_⟩
      have := dvd_sub h (he.mul_right t)
      obtain ⟨w, hw⟩ := this
      exact ⟨w, by linear_combination hw⟩
    · rintro ⟨t, rfl, h⟩
      refine ⟨?_, dvd_mul_right _ _⟩
      have := dvd_add h (he.mul_right t)
      obtain ⟨w, hw⟩ := this
      exact ⟨w, by linear_combination hw⟩
  · have hc0 : c ≠ 0 := by
      rintro rfl
      exact hA ⟨0, by simp⟩
    obtain ⟨v, k, rfl⟩ := oddpart c hc0
    have hvj : v < j := by
      by_contra h
      obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 h)
      exact hA ⟨2 ^ q * (2 * k + 1), by rw [pow_add]; ring_nf; simp⟩
    have hvr : v < r := by
      by_contra h
      obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 h)
      exact hA ⟨0, by rw [pow_add]; exact ⟨2 ^ q * (2 * k + 1), by ring⟩⟩
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_lt hvj
    obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_lt hvr
    have hpi : p ≤ i := by
      rw [show v + p + 1 = v + (p + 1) by ring,
        show (2 : ℤ) ^ (i + 1) * (2 ^ v * (2 * k + 1)) = 2 ^ v * ((2 * k + 1) * 2 ^ (i + 1)) by ring,
        pdvd] at hc
      have := podd _ _ _ hc
      have h2 := (Nat.pow_dvd_pow_iff_le_right (x := 2) (by norm_num)).1 (by exact_mod_cast this)
      omega
    have hls : l + 1 ≤ s := by omega
    obtain ⟨z, rfl⟩ := Nat.exists_eq_add_of_le hls
    obtain ⟨φ, hφ⟩ := mkAut' hnm.le (-2 ^ (l + 1 + z + 1)) (2 ^ (l + 1 + i + 1))
      (2 ^ (z + 1) * (2 * k + 1)) 0
      (by
        obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hpi
        exact ⟨2 ^ i * (2 * k + 1), by ring⟩)
      (fun x y => ⟨(x * -2 ^ (l + 1 + z + 1) + y * (2 ^ (z + 1) * (2 * k + 1))) * -2 ^ (l + 1 + z)
        + (x * 2 ^ (l + 1 + i + 1)) * (2 ^ z * (2 * k + 1)),
        (x * -2 ^ (l + 1 + z + 1) + y * (2 ^ (z + 1) * (2 * k + 1))) * 2 ^ (l + 1 + i),
        by ring, by ring⟩)
    refine ⟨φ, fun x y => ?_⟩
    rw [hφ]
    have e1 : (2 ^ (v + p + 1 + (l + 1 + z) + 1) : ℤ) ∣
        x * -2 ^ (l + 1 + z + 1) + y * (2 ^ (z + 1) * (2 * k + 1)) ↔
        (2 ^ (v + p + 1 + (l + 1)) : ℤ) ∣ (2 * k + 1) * y - 2 ^ (l + 1) * x := by
      rw [← pdvd (z + 1) (v + p + 1 + (l + 1)), show z + 1 + (v + p + 1 + (l + 1)) = v + p + 1 + (l + 1 + z) + 1 by ring]
      apply Eq.to_iff; congr 1; ring
    have e2 : (2 ^ (v + l + 1 + i + 1) : ℤ) ∣ x * 2 ^ (l + 1 + i + 1) + y * 0 ↔
        (2 ^ v : ℤ) ∣ x := by
      rw [← pdvd (l + 1 + i + 1) v, show l + 1 + i + 1 + v = v + l + 1 + i + 1 by ring]
      apply Eq.to_iff; congr 1; ring
    rw [e1, e2]
    constructor
    · rintro ⟨⟨w, h⟩, ⟨x', rfl⟩⟩
      obtain ⟨t, rfl⟩ : (2 ^ (v + l + 1) : ℤ) ∣ y := by
        apply podd _ k
        exact ⟨2 ^ (p + 1) * w + x', by linear_combination h⟩
      refine ⟨t, rfl, -w, ?_⟩
      have h3 : (2 ^ (l + 1) : ℤ) ≠ 0 := by positivity
      apply mul_left_cancel₀ h3
      linear_combination -h
    · rintro ⟨t, rfl, ⟨w, h⟩⟩
      have hx : x = 2 ^ v * (2 * k + 1) * t + 2 ^ (v + p + 1) * w := by linear_combination h
      subst hx
      exact ⟨⟨-w, by ring⟩, ⟨(2 * k + 1) * t + 2 ^ (p + 1) * w, by ring⟩⟩

lemma nec {m n : ℕ} (hn : 0 < n) (hnm : n < m) (φ : C m n ≃+ C m n) (H : AddSubgroup (C m n))
    (hφ : ∀ g, φ g = g ↔ g ∈ H) :
    (((2 ^ (m - 1) : ℤ) : ZMod (2 ^ m)), ((0 : ℤ) : ZMod (2 ^ n))) ∈ H ∧
    ((∀ x y : ℤ, ((x : ZMod (2 ^ m)), (y : ZMod (2 ^ n))) ∈ H → (2 ^ n : ℤ) ∣ y) →
      (((2 ^ n : ℤ) : ZMod (2 ^ m)), ((0 : ℤ) : ZMod (2 ^ n))) ∈ H) := by
  obtain ⟨α, γ, h1⟩ := surjC (φ (((1 : ℤ) : ZMod (2 ^ m)), ((0 : ℤ) : ZMod (2 ^ n))))
  obtain ⟨β, δ, h2⟩ := surjC (φ (((0 : ℤ) : ZMod (2 ^ m)), ((1 : ℤ) : ZMod (2 ^ n))))
  have key : ∀ x y : ℤ, φ ((x : ZMod (2 ^ m)), (y : ZMod (2 ^ n))) =
      (((x * α + y * β : ℤ) : ZMod (2 ^ m)), ((x * γ + y * δ : ℤ) : ZMod (2 ^ n))) := by
    intro x y
    have : (((x : ZMod (2 ^ m)), (y : ZMod (2 ^ n))) : C m n) =
      x • (((1 : ℤ) : ZMod (2 ^ m)), ((0 : ℤ) : ZMod (2 ^ n))) +
      y • (((0 : ℤ) : ZMod (2 ^ m)), ((1 : ℤ) : ZMod (2 ^ n))) := by ext <;> simp
    rw [this, map_add, map_zsmul, map_zsmul, h1, h2]
    ext <;> simp
  have inj : ∀ x y : ℤ, (2 ^ m : ℤ) ∣ x * α + y * β → (2 ^ n : ℤ) ∣ x * γ + y * δ →
      (2 ^ m : ℤ) ∣ x ∧ (2 ^ n : ℤ) ∣ y := by
    intro x y ha hb
    rw [← zeroC, ← φ.map_eq_zero_iff, key, zeroC]
    exact ⟨ha, hb⟩
  have fixH : ∀ x y : ℤ, ((x : ZMod (2 ^ m)), (y : ZMod (2 ^ n))) ∈ H ↔
      (2 ^ m : ℤ) ∣ x * (α - 1) + y * β ∧ (2 ^ n : ℤ) ∣ x * γ + y * (δ - 1) := by
    intro x y
    rw [← hφ, key, ← sub_eq_zero, ← zeroC]
    apply Eq.to_iff; congr 1
    ext <;> simp <;> ring
  have hβ : (2 ^ m : ℤ) ∣ 2 ^ n * β := by
    have h0 : φ (((0 : ℤ) : ZMod (2 ^ m)), ((2 ^ n : ℤ) : ZMod (2 ^ n))) = 0 := by
      rw [(zeroC 0 (2 ^ n)).2 ⟨dvd_zero _, dvd_rfl⟩, map_zero]
    rw [key, zeroC] at h0
    simpa using h0.1
  clear key h1 h2 hφ
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt hn
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hnm
  simp only [zero_add] at *
  rw [add_assoc, pdvd] at hβ
  obtain ⟨β, rfl⟩ := hβ
  have two : ∀ a : ℕ, ¬ (2 ^ (a + 1) : ℤ) ∣ 2 ^ a := by
    intro a h
    have := (Nat.pow_dvd_pow_iff_le_right (x := 2) (by norm_num)).1 (by exact_mod_cast h)
    omega
  have hα : ∃ k, α = 2 * k + 1 := by
    rcases Int.even_or_odd' α with ⟨k, rfl | rfl⟩
    · exfalso
      exact two _ (inj (2 ^ (n + 1 + d)) 0 ⟨k, by ring⟩ ⟨2 ^ d * γ, by ring⟩).1
    · exact ⟨k, rfl⟩
  have hδ : ∃ k, δ = 2 * k + 1 := by
    rcases Int.even_or_odd' δ with ⟨k, rfl | rfl⟩
    · exfalso
      obtain ⟨a, rfl⟩ := hα
      exact two _ (inj (2 ^ (n + 1 + d) * β) (2 ^ n) ⟨β * (a + 1), by ring⟩
        ⟨2 ^ d * β * γ + k, by ring⟩).2
    · exact ⟨k, rfl⟩
  obtain ⟨a, rfl⟩ := hα
  obtain ⟨b, rfl⟩ := hδ
  constructor
  · rw [show n + 1 + d + 1 - 1 = n + 1 + d by omega, fixH]
    exact ⟨⟨a, by ring⟩, ⟨2 ^ d * γ, by ring⟩⟩
  · intro hL
    have hβ : ∃ k, β = 2 * k + 1 := by
      rcases Int.even_or_odd' β with ⟨k, rfl | rfl⟩
      · exfalso
        refine two _ (hL 0 (2 ^ n) ?_)
        rw [fixH]
        exact ⟨⟨k, by ring⟩, ⟨b, by ring⟩⟩
      · exact ⟨k, rfl⟩
    obtain ⟨k, rfl⟩ := hβ
    by_contra hcon
    rw [fixH] at hcon
    have ha0 : a ≠ 0 := by
      rintro rfl
      exact hcon ⟨by simp, ⟨γ, by ring⟩⟩
    obtain ⟨v, u, rfl⟩ := oddpart a ha0
    have hv : v < d := by
      by_contra h
      obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 h)
      exact hcon ⟨⟨2 ^ q * (2 * u + 1), by ring⟩, ⟨γ, by ring⟩⟩
    obtain ⟨w, rfl⟩ := Nat.exists_eq_add_of_lt hv
    refine two _ (hL (2 ^ (n + 1 + w)) (2 ^ n) ?_)
    rw [fixH]
    exact ⟨⟨u + k + 1, by ring⟩, ⟨2 ^ w * γ + b, by ring⟩⟩

lemma coord {m n : ℕ} (hn : 0 < n) (hnm : n < m) (H : AddSubgroup (C m n)) :
    (∃ φ : C m n ≃+ C m n, ∀ g, φ g = g ↔ g ∈ H) ↔
    ((((2 ^ (m - 1) : ℤ) : ZMod (2 ^ m)), ((0 : ℤ) : ZMod (2 ^ n))) ∈ H ∧
    (¬ (∀ x y : ℤ, ((x : ZMod (2 ^ m)), (y : ZMod (2 ^ n))) ∈ H → (2 ^ n : ℤ) ∣ y) ∨
      2 ^ (m - n) ≤ Nat.card H)) := by
  have smul0 : ∀ (k : ℕ) (x : ℤ), k • ((((x : ℤ) : ZMod (2 ^ m)), ((0 : ℤ) : ZMod (2 ^ n))) : C m n)
      = (((k * x : ℤ) : ZMod (2 ^ m)), ((0 : ℤ) : ZMod (2 ^ n))) := by
    intro k x; ext <;> simp
  constructor
  · rintro ⟨φ, hφ⟩
    obtain ⟨h1, h2⟩ := nec hn hnm φ H hφ
    refine ⟨h1, ?_⟩
    by_cases hL : ∀ x y : ℤ, ((x : ZMod (2 ^ m)), (y : ZMod (2 ^ n))) ∈ H → (2 ^ n : ℤ) ∣ y
    · right
      have h3 := h2 hL
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hnm
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      have ho : addOrderOf ((((2 ^ n : ℤ) : ZMod (2 ^ (n + d + 1))), ((0 : ℤ) : ZMod (2 ^ n))) :
          C (n + d + 1) n) = 2 ^ (d + 1) := by
        apply addOrderOf_eq_prime_pow
        · rw [smul0, zeroC]
          rintro ⟨h, -⟩
          rw [show (((2 ^ d : ℕ) : ℤ) * 2 ^ n) = 2 ^ (n + d) by push_cast; ring] at h
          have := (Nat.pow_dvd_pow_iff_le_right (x := 2) (by norm_num)).1 (by exact_mod_cast h)
          omega
        · rw [smul0, zeroC]
          exact ⟨⟨1, by push_cast; ring⟩, dvd_zero _⟩
      rw [show n + d + 1 - n = d + 1 by omega, ← ho, ← Nat.card_zmultiples]
      exact AddSubgroup.card_le_of_le ((AddSubgroup.zmultiples_le).2 h3)
    · exact Or.inl hL
  · rintro ⟨h1, h2⟩
    obtain ⟨r, j, c, hr, hj, hc, hH⟩ := structH hnm H h1
    refine suff hn hnm H r j c hr hj hc hH ?_
    rintro rfl
    rw [Nat.sub_self, pow_zero, one_mul] at hc
    have h3 := h2.resolve_left (by
      intro h; apply h
      intro x y hxy
      obtain ⟨t, rfl, -⟩ := (hH x y).1 hxy
      exact dvd_mul_right _ _)
    by_contra hcon
    have hle : H ≤ AddSubgroup.zmultiples
        ((((2 ^ r : ℤ) : ZMod (2 ^ m)), ((0 : ℤ) : ZMod (2 ^ j))) : C m j) := by
      intro g hg
      obtain ⟨x, y, rfl⟩ := surjC g
      obtain ⟨t, rfl, h⟩ := (hH x y).1 hg
      obtain ⟨w, hw⟩ : (2 ^ r : ℤ) ∣ x := by simpa using dvd_add h (hc.mul_right t)
      refine AddSubgroup.mem_zmultiples_iff.2 ⟨w, ?_⟩
      subst hw
      have h0 : ((2 ^ j * t : ℤ) : ZMod (2 ^ j)) = 0 := by
        rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; exact dvd_mul_right _ _
      rw [h0]
      ext <;> simp [mul_comm]
    have h4 := AddSubgroup.card_le_of_le hle
    rw [Nat.card_zmultiples] at h4
    have h5 : addOrderOf ((((2 ^ r : ℤ) : ZMod (2 ^ m)), ((0 : ℤ) : ZMod (2 ^ j))) : C m j)
        ≤ 2 ^ (m - r) := by
      apply addOrderOf_le_of_nsmul_eq_zero (by positivity)
      rw [smul0, zeroC]
      refine ⟨⟨1, ?_⟩, dvd_zero _⟩
      push_cast
      rw [← pow_add, mul_one]; congr 1; omega
    have h6 : 2 ^ (m - r) < 2 ^ (m - j) := Nat.pow_lt_pow_right (by norm_num) (by omega)
    omega

theorem final (k₁ k₂ : ℕ) (h0 : 0 < k₂) (h1 : k₂ < k₁) (G : Type) [CommGroup G] (a₁ a₂ : G)
    (o1 : orderOf a₁ = 2 ^ k₁) (o2 : orderOf a₂ = 2 ^ k₂)
    (hc : IsCompl (Subgroup.zpowers a₁) (Subgroup.zpowers a₂)) (H : Subgroup G) :
    (∃ φ : G ≃* G, ∀ g : G, φ g = g ↔ g ∈ H) ↔
          (a₁ ^ 2 ^ (k₁ - 1) ∈ H ∧
            (¬ H ≤ Subgroup.zpowers a₁ ∨ 2 ^ (k₁ - k₂) ≤ Nat.card H)) := by
  have d1 : ∀ x : ℤ, a₁ ^ x = 1 ↔ (2 ^ k₁ : ℤ) ∣ x := fun x => by
    rw [← orderOf_dvd_iff_zpow_eq_one, o1]; push_cast; rfl
  have d2 : ∀ x : ℤ, a₂ ^ x = 1 ↔ (2 ^ k₂ : ℤ) ∣ x := fun x => by
    rw [← orderOf_dvd_iff_zpow_eq_one, o2]; push_cast; rfl
  have dis : ∀ x y : ℤ, a₁ ^ x * a₂ ^ y = 1 → a₁ ^ x = 1 ∧ a₂ ^ y = 1 := by
    intro x y h
    have hx : a₁ ^ x = 1 := by
      apply Subgroup.disjoint_def.1 hc.disjoint (Subgroup.zpow_mem_zpowers _ _)
      rw [eq_inv_of_mul_eq_one_left h]
      exact Subgroup.inv_mem _ (Subgroup.zpow_mem_zpowers _ _)
    exact ⟨hx, by simpa [hx] using h⟩
  obtain ⟨N, hN⟩ := mkHom (A := Additive G) k₁ k₂ (Additive.ofMul a₁) (Additive.ofMul a₂)
    (by rw [← ofMul_zpow, (d1 _).2 dvd_rfl]; rfl) (by rw [← ofMul_zpow, (d2 _).2 dvd_rfl]; rfl)
  have hN' : ∀ x y : ℤ, N ((x : ZMod (2 ^ k₁)), (y : ZMod (2 ^ k₂))) =
      Additive.ofMul (a₁ ^ x * a₂ ^ y) := fun x y => by
    rw [hN, ofMul_mul, ofMul_zpow, ofMul_zpow]
  have bij : Function.Bijective N := by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro g hg
      obtain ⟨x, y, rfl⟩ := surjC g
      rw [hN'] at hg
      obtain ⟨hx, hy⟩ := dis x y hg
      exact (zeroC _ _).2 ⟨(d1 _).1 hx, (d2 _).1 hy⟩
    · intro g
      have : Additive.toMul g ∈ Subgroup.zpowers a₁ ⊔ Subgroup.zpowers a₂ := by
        rw [hc.sup_eq_top]; trivial
      obtain ⟨u, ⟨x, rfl⟩, w, ⟨y, rfl⟩, h⟩ := Subgroup.mem_sup.1 this
      exact ⟨((x : ZMod (2 ^ k₁)), (y : ZMod (2 ^ k₂))), by rw [hN']; exact congrArg _ h⟩
  let e : C k₁ k₂ ≃+ Additive G := AddEquiv.ofBijective N bij
  have he : ∀ x y : ℤ, e ((x : ZMod (2 ^ k₁)), (y : ZMod (2 ^ k₂))) =
      Additive.ofMul (a₁ ^ x * a₂ ^ y) := hN'
  let K : AddSubgroup (C k₁ k₂) := (Subgroup.toAddSubgroup H).comap e.toAddMonoidHom
  have hK : ∀ g, g ∈ K ↔ Additive.toMul (e g) ∈ H := fun g => Iff.rfl
  have cardK : Nat.card K = Nat.card H := by
    refine Nat.card_congr (Equiv.subtypeEquiv (e.toEquiv.trans Additive.toMul) fun g => ?_)
    exact hK g
  have L : H ≤ Subgroup.zpowers a₁ ↔
      ∀ x y : ℤ, ((x : ZMod (2 ^ k₁)), (y : ZMod (2 ^ k₂))) ∈ K → (2 ^ k₂ : ℤ) ∣ y := by
    constructor
    · intro h x y hxy
      rw [hK, he] at hxy
      obtain ⟨z, hz⟩ := h hxy
      have hz' : a₁ ^ z = a₁ ^ x * a₂ ^ y := hz
      rw [← d2]
      refine (dis (x - z) y ?_).2
      rw [zpow_sub, hz', mul_right_comm, mul_inv_cancel]
    · intro h g hg
      obtain ⟨c, hc'⟩ := e.surjective (Additive.ofMul g)
      obtain ⟨x, y, rfl⟩ := surjC c
      have h2 := h x y (by rw [hK, hc']; exact hg)
      rw [he, (d2 y).2 h2, mul_one] at hc'
      exact ⟨x, hc'⟩
  have M : a₁ ^ 2 ^ (k₁ - 1) ∈ H ↔
      (((2 ^ (k₁ - 1) : ℤ) : ZMod (2 ^ k₁)), ((0 : ℤ) : ZMod (2 ^ k₂))) ∈ K := by
    rw [hK, he, zpow_zero, mul_one]
    rw [show (2 ^ (k₁ - 1) : ℤ) = ((2 ^ (k₁ - 1) : ℕ) : ℤ) by push_cast; rfl, zpow_natCast]
    rfl
  rw [L, M, ← cardK, ← coord h0 h1 K]
  constructor
  · rintro ⟨φ, hφ⟩
    refine ⟨(e.trans (MulEquiv.toAdditive φ)).trans e.symm, fun g => ?_⟩
    rw [hK, ← hφ]
    show e.symm _ = g ↔ _
    rw [AddEquiv.symm_apply_eq]
    rfl
  · rintro ⟨ψ, hψ⟩
    refine ⟨MulEquiv.toAdditive.symm ((e.symm.trans ψ).trans e), fun g => ?_⟩
    have h := hψ (e.symm (Additive.ofMul g))
    rw [hK, e.apply_symm_apply] at h
    rw [show (g ∈ H) = (Additive.toMul (Additive.ofMul g) ∈ H) from rfl, ← h,
      ← AddEquiv.apply_eq_iff_eq e, e.apply_symm_apply]
    rfl

end OMA.P_mo_175738_c2

theorem OMA.solution : type_of% @OMA.S_mo_175738_c2.main := by
  intro k₁ k₂ h0 h1 G _ a₁ a₂ o1 o2 hc H
  exact OMA.P_mo_175738_c2.final k₁ k₂ h0 h1 G a₁ a₂ o1 o2 hc H
