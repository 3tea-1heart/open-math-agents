import OMAStatements.S_mo_352808_c2

namespace OMA.P_mo_352808_c2

open OMA.S_mo_352808_c2

/-- strong pi-regularity of a finite-dimensional algebra. -/
theorem pireg {K B : Type*} [Field K] [Ring B] [Algebra K B] [FiniteDimensional K B] (x : B) :
    ∃ (m : ℕ) (z : B), x * z = z * x ∧ (x * z) * (x * z) = x * z ∧ x ^ m = x ^ m * (x * z) := by
  classical
  have hint : IsIntegral K x := Algebra.IsIntegral.isIntegral x
  have hp : minpoly K x ≠ 0 := minpoly.ne_zero hint
  obtain ⟨q, hq, hdvd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd
    (minpoly K x) hp 0
  set m := Polynomial.rootMultiplicity 0 (minpoly K x)
  rw [Polynomial.C_0, sub_zero] at hq hdvd
  have hcop : IsCoprime (Polynomial.X ^ (m + 1) : Polynomial K) q :=
    ((Polynomial.irreducible_X.coprime_iff_not_dvd).2 hdvd).pow_left
  obtain ⟨a, b, hab⟩ := hcop
  have hx0 : x ^ m * Polynomial.aeval x q = 0 := by
    have := minpoly.aeval K x
    rw [hq] at this
    simpa using this
  have h1 : Polynomial.aeval x a * x ^ (m + 1) + Polynomial.aeval x b * Polynomial.aeval x q = 1 := by
    have := congrArg (Polynomial.aeval x) hab
    simpa using this
  have cqx : ∀ r s : Polynomial K, Polynomial.aeval x r * Polynomial.aeval x s
      = Polynomial.aeval x s * Polynomial.aeval x r := fun r s => by
    rw [← map_mul, ← map_mul, mul_comm]
  have cx : ∀ r : Polynomial K, x * Polynomial.aeval x r = Polynomial.aeval x r * x := fun r => by
    simpa using cqx Polynomial.X r
  have cxm : ∀ r : Polynomial K, x ^ m * Polynomial.aeval x r = Polynomial.aeval x r * x ^ m :=
    fun r => by simpa using cqx (Polynomial.X ^ m) r
  have e1 : x * (Polynomial.aeval x a * x ^ m) = Polynomial.aeval x a * x ^ (m + 1) := by
    rw [← mul_assoc, cx, mul_assoc, ← pow_succ']
  have e2 : x * (Polynomial.aeval x a * x ^ m) = 1 - Polynomial.aeval x b * Polynomial.aeval x q := by
    rw [e1, ← h1]; abel
  have e3 : x ^ m * (x * (Polynomial.aeval x a * x ^ m)) = x ^ m := by
    rw [e2, mul_sub, mul_one, cqx b q, ← mul_assoc, hx0, zero_mul, sub_zero]
  refine ⟨m, Polynomial.aeval x a * x ^ m, ?_, ?_, e3.symm⟩
  · rw [e1, mul_assoc, ← pow_succ]
  · have e4 : x * (Polynomial.aeval x a * x ^ m) = (x * Polynomial.aeval x a) * x ^ m := by
      rw [mul_assoc]
    calc _ = (x * Polynomial.aeval x a) * (x ^ m * (x * (Polynomial.aeval x a * x ^ m))) := by
            rw [← mul_assoc _ (x ^ m), ← e4]
      _ = _ := by rw [e3, ← e4]

theorem prim_dich {K B : Type*} [Field K] [Ring B] [Algebra K B] [FiniteDimensional K B] {e : B}
    (he : IsPrimitive e) (x : B) (h1 : e * x = x) (h2 : x * e = x) :
    IsNilpotent x ∨ ∃ y, e * y = y ∧ y * e = y ∧ y * x = e := by
  obtain ⟨m, z, hc, hi, hm⟩ := pireg (K := K) x
  obtain ⟨hee, -, hp⟩ := he
  have hee' : e * e = e := hee
  have f1 : e * (x * z) = x * z := by rw [← mul_assoc, h1]
  have f2 : (x * z) * e = x * z := by rw [hc, mul_assoc, h2]
  rcases hp (x * z) (e - x * z) hi
    (by change _ * _ = _; rw [mul_sub, sub_mul, sub_mul, hee', f1, f2, hi]; abel)
    (by rw [mul_sub, f2, hi, sub_self]) (by rw [sub_mul, f1, hi, sub_self]) (by abel) with h | h
  · left; exact ⟨m, by rw [hm, h, mul_zero]⟩
  · right
    have h' : x * z = e := (sub_eq_zero.1 h).symm
    refine ⟨e * z * e, ?_, ?_, ?_⟩
    · rw [← mul_assoc, ← mul_assoc, hee']
    · rw [mul_assoc, hee']
    · rw [mul_assoc, h1, mul_assoc, ← hc, h', hee']

theorem prim_sum {K B ι : Type*} [Field K] [Ring B] [Algebra K B] [FiniteDimensional K B] {e : B}
    (he : IsPrimitive e) (x : ι → B) (h1 : ∀ i, e * x i = x i) (h2 : ∀ i, x i * e = x i)
    (T : Finset ι) : ∀ z, e * z = z → z * e = z → z * ∑ i ∈ T, x i = e →
      ∃ i ∈ T, ∃ y, e * y = y ∧ y * e = y ∧ y * x i = e := by
  classical
  have hee : e * e = e := he.1
  induction T using Finset.induction_on with
  | empty => intro z _ _ h; exact absurd (by simpa using h.symm) he.2.1
  | insert a T ha ih =>
    intro z z1 z2 h
    rw [Finset.sum_insert ha, mul_add] at h
    rcases prim_dich (K := K) he (z * x a) (by rw [← mul_assoc, z1]) (by rw [mul_assoc, h2]) with hn | ⟨y, y1, y2, y3⟩
    · obtain ⟨u, hu⟩ := hn.isUnit_one_sub
      have hw1 : e * (z * x a) = z * x a := by rw [← mul_assoc, z1]
      have hw2 : (z * x a) * e = z * x a := by rw [mul_assoc, h2]
      have k1 : e * (u : B) = u * e := by rw [hu, mul_sub, sub_mul, hw1, hw2, mul_one, one_mul]
      have k2 : (↑u⁻¹ : B) * e = e * ↑u⁻¹ := by
        have : (↑u⁻¹ : B) * (e * u) * ↑u⁻¹ = ↑u⁻¹ * (u * e) * ↑u⁻¹ := by rw [k1]
        simpa [mul_assoc] using this
      have k3 : z * ∑ i ∈ T, x i = (u : B) * e := by
        rw [hu, sub_mul, one_mul, hw2, ← h]; abel
      obtain ⟨i, hi, y, hy⟩ := ih ((↑u⁻¹ : B) * z) (by rw [← mul_assoc, ← k2, mul_assoc, z1])
        (by rw [mul_assoc, z2]) (by rw [mul_assoc, k3, ← mul_assoc, Units.inv_mul, one_mul])
      exact ⟨i, Finset.mem_insert_of_mem hi, y, hy⟩
    · exact ⟨a, Finset.mem_insert_self _ _, y * z, by rw [← mul_assoc, y1],
        by rw [mul_assoc, z2], by rw [mul_assoc, y3]⟩

theorem prim_iso {K B ι : Type*} [Field K] [Ring B] [Algebra K B] [FiniteDimensional K B]
    [Fintype ι] (E : ι → B) (hE : ∀ i, IsPrimitive (E i)) (hs : ∑ i, E i = 1) {e : B}
    (he : IsPrimitive e) : ∃ i, Isomorphic e (E i) := by
  have hee : e * e = e := he.1
  obtain ⟨i, -, y, y1, y2, y3⟩ := prim_sum (K := K) he (fun i => e * E i * e)
    (fun i => by rw [← mul_assoc, ← mul_assoc, hee]) (fun i => by rw [mul_assoc, hee]) Finset.univ
    e hee hee (by rw [← Finset.sum_mul, ← Finset.mul_sum, hs, mul_one, hee, hee])
  have hEi : E i * E i = E i := (hE i).1
  have hab : (y * E i) * (E i * e) = e := by
    rw [mul_assoc, ← mul_assoc (E i), hEi]
    calc y * (E i * e) = (y * e) * (E i * e) := by rw [y2]
      _ = e := by
        have h := y3
        simp only [mul_assoc] at h ⊢
        exact h
  refine ⟨i, y * E i, E i * e, hab, ?_⟩
  set a := y * E i with ha
  set b := E i * e with hb
  have ea : e * a = a := by rw [ha, ← mul_assoc, y1]
  have idem : (b * a) * (b * a) = b * a := by
    rw [mul_assoc, ← mul_assoc a, hab, ea]
  have g1 : E i * (b * a) = b * a := by rw [hb]; simp only [← mul_assoc]; rw [hEi]
  have g2 : (b * a) * E i = b * a := by rw [ha]; simp only [mul_assoc]; rw [hEi]
  rcases (hE i).2.2 (b * a) (E i - b * a) idem
    (by change _ * _ = _; rw [mul_sub, sub_mul, sub_mul, hEi, g1, g2, idem]; abel)
    (by rw [mul_sub, g2, idem, sub_self]) (by rw [sub_mul, g1, idem, sub_self]) (by abel) with h | h
  · exfalso
    apply he.2.1
    calc e = (a * b) * (a * b) := by rw [hab, hee]
      _ = a * (b * a) * b := by simp only [mul_assoc]
      _ = 0 := by rw [h, mul_zero, zero_mul]
  · exact (sub_eq_zero.1 h).symm

theorem prim_of_nil {K B : Type*} [Field K] [Ring B] [Algebra K B] {E : B}
    (h0 : IsIdempotentElem E) (h1 : E ≠ 0)
    (h : ∀ b, ∃ c : K, IsNilpotent (E * b * E - c • E)) : IsPrimitive E := by
  refine ⟨h0, h1, ?_⟩
  intro f g hf hg hfg hgf he
  have hf' : f * f = f := hf
  have hg' : g * g = g := hg
  have a1 : E * f = f := by rw [he, add_mul, hf', hgf, add_zero]
  have a2 : f * E = f := by rw [he, mul_add, hf', hfg, add_zero]
  have b1 : E * g = g := by rw [he, add_mul, hg', hfg, zero_add]
  have b2 : g * E = g := by rw [he, mul_add, hg', hgf, zero_add]
  obtain ⟨c, hc⟩ := h f
  rw [a1, a2] at hc
  have key : ∀ (p : B) (d : K), IsIdempotentElem p → p * (f - c • E) = d • p →
      (f - c • E) * p = d • p → p ≠ 0 → d = 0 := by
    intro p d hp k1 k2 hp0
    obtain ⟨m, hm⟩ := hc
    have : ∀ m : ℕ, p * (f - c • E) ^ m = d ^ m • p := by
      intro m
      induction m with
      | zero => simp
      | succ m ih => rw [pow_succ, ← mul_assoc, ih, smul_mul_assoc, k1, smul_smul, pow_succ]
    have h2 := this m
    rw [hm, mul_zero] at h2
    rcases smul_eq_zero.1 h2.symm with h | h
    · exact IsNilpotent.eq_zero ⟨m, h⟩
    · exact absurd h hp0
  by_contra hcon
  push Not at hcon
  have c1 := key f (1 - c) hf (by rw [mul_sub, hf', mul_smul_comm, a2, sub_smul, one_smul])
    (by rw [sub_mul, hf', smul_mul_assoc, a1, sub_smul, one_smul]) hcon.1
  have c2 := key g (- c) hg (by rw [mul_sub, hgf, mul_smul_comm, b2, neg_smul, zero_sub])
    (by rw [sub_mul, hfg, smul_mul_assoc, b1, neg_smul, zero_sub]) hcon.2
  have : c = 0 := by simpa using c2
  rw [this] at c1; simp at c1

theorem iso_trans {B : Type*} [Ring B] {e f g : B} (he : IsIdempotentElem e)
    (hg : IsIdempotentElem g) (h1 : Isomorphic e f) (h2 : Isomorphic f g) : Isomorphic e g := by
  obtain ⟨a, b, h1, h1'⟩ := h1
  obtain ⟨c, d, h2, h2'⟩ := h2
  have he' : e * e = e := he
  have hg' : g * g = g := hg
  refine ⟨a * c, d * b, ?_, ?_⟩
  · calc a * c * (d * b) = a * (c * d) * b := by simp only [mul_assoc]
      _ = (a * b) * (a * b) := by rw [h2, ← h1']; simp only [mul_assoc]
      _ = e := by rw [h1, he']
  · calc d * b * (a * c) = d * (b * a) * c := by simp only [mul_assoc]
      _ = (d * c) * (d * c) := by rw [h1', ← h2]; simp only [mul_assoc]
      _ = g := by rw [h2', hg']

theorem iso_symm {B : Type*} [Ring B] {e f : B} (h1 : Isomorphic e f) : Isomorphic f e := by
  obtain ⟨a, b, h1, h1'⟩ := h1
  exact ⟨b, a, h1', h1⟩

/-- the dimension of `e B f`. -/
noncomputable def dm (K : Type*) {B : Type*} [Field K] [Ring B] [Algebra K B] (e f : B) : ℕ :=
  Module.finrank K (LinearMap.range (LinearMap.mulLeftRight K (e, f)))

theorem dm_le {K B : Type*} [Field K] [Ring B] [Algebra K B] [FiniteDimensional K B]
    {e e' f f' : B} (he : IsIdempotentElem e) (hf : IsIdempotentElem f)
    (h1 : Isomorphic e e') (h2 : Isomorphic f f') : dm K e f ≤ dm K e' f' := by
  obtain ⟨a, b, h1, h1'⟩ := h1
  obtain ⟨c, d, h2, h2'⟩ := h2
  have he' : e * e = e := he
  have hf' : f * f = f := hf
  have hmem : ∀ x ∈ LinearMap.range (LinearMap.mulLeftRight K (e, f)),
      LinearMap.mulLeftRight K (b, c) x ∈ LinearMap.range (LinearMap.mulLeftRight K (e', f')) := by
    rintro _ ⟨x, rfl⟩
    refine ⟨b * x * c, ?_⟩
    simp only [LinearMap.mulLeftRight_apply]
    rw [← h1, ← h2, ← h1', ← h2']; simp only [mul_assoc]
  refine LinearMap.finrank_le_finrank_of_injective
    (f := (LinearMap.mulLeftRight K (b, c)).restrict hmem) ?_
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  rintro ⟨_, x, rfl⟩ hx
  have hx' := congrArg Subtype.val hx
  simp only [LinearMap.restrict_apply, LinearMap.mulLeftRight_apply] at hx'
  apply Subtype.ext
  simp only [LinearMap.mulLeftRight_apply]
  calc e * x * f = (a * b) * (e * x * f) * (c * d) := by
        rw [h1, h2, ← mul_assoc, ← mul_assoc, he', mul_assoc _ f f, hf']
    _ = a * (b * (e * x * f) * c) * d := by simp only [mul_assoc]
    _ = 0 := by rw [hx']; simp

theorem dm_eq {K B : Type*} [Field K] [Ring B] [Algebra K B] [FiniteDimensional K B]
    {e e' f f' : B} (he : IsIdempotentElem e) (hf : IsIdempotentElem f)
    (he' : IsIdempotentElem e') (hf' : IsIdempotentElem f')
    (h1 : Isomorphic e e') (h2 : Isomorphic f f') : dm K e f = dm K e' f' :=
  le_antisymm (dm_le he hf h1 h2) (dm_le he' hf' (iso_symm h1) (iso_symm h2))

/-- Reduction to one explicit family. -/
theorem hasMag {K B ι X : Type*} [Field K] [Ring B] [Algebra K B] [FiniteDimensional K B]
    [Fintype ι] [Fintype X] [DecidableEq X] (E : ι → B) (hE : ∀ i, IsPrimitive (E i))
    (hs : ∑ i, E i = 1) (g : X → ι) (hg : ∀ i, ∃ x, Isomorphic (E i) (E (g x)))
    (C : Matrix X X ℚ) (hC : ∀ x y, C x y = (dm K (E (g x)) (E (g y)) : ℚ)) (hu : IsUnit C)
    (q : ℚ) (hq : ∑ x, ∑ y, C⁻¹ x y = q) : HasMagnitude K B q := by
  classical
  have hid : ∀ i, IsIdempotentElem (E i) := fun i => (hE i).1
  have hinj : ∀ x y, Isomorphic (E (g x)) (E (g y)) → x = y := by
    intro x y h
    by_contra hne
    have hdet : C.det = 0 := by
      refine Matrix.det_zero_of_row_eq hne ?_
      funext z
      rw [hC, hC, dm_eq (hid _) (hid _) (hid _) (hid _) h ⟨E (g z), E (g z), hid _, hid _⟩]
    have := (Matrix.isUnit_iff_isUnit_det _).1 hu
    rw [hdet] at this; simp at this
  have hall : ∀ f : B, IsPrimitive f → ∃ x, Isomorphic f (E (g x)) := by
    intro f hf
    obtain ⟨i, hi⟩ := prim_iso (K := K) E hE hs hf
    obtain ⟨x, hx⟩ := hg i
    exact ⟨x, iso_trans hf.1 (hid _) hi hx⟩
  constructor
  · refine ⟨Fintype.card X, fun k => E (g ((Fintype.equivFin X).symm k)), fun k => hE _, ?_, ?_⟩
    · intro x y h
      exact (Fintype.equivFin X).symm.injective (hinj _ _ h)
    · intro f hf
      obtain ⟨x, hx⟩ := hall f hf
      exact ⟨Fintype.equivFin X x, by simpa using hx⟩
  · intro r e he
    obtain ⟨h1, h2, h3⟩ := he
    choose p hp using fun x => hall (e x) (h1 x)
    have pinj : Function.Injective p := fun x y h => h2 x y
      (iso_trans (h1 _).1 (h1 _).1 (hp x) (h ▸ iso_symm (hp y)))
    have psurj : Function.Surjective p := by
      intro x
      obtain ⟨k, hk⟩ := h3 (E (g x)) (hE _)
      exact ⟨k, (hinj _ _ (iso_trans (hid _) (hid _) hk (hp k))).symm⟩
    let P : Fin r ≃ X := Equiv.ofBijective p ⟨pinj, psurj⟩
    have hCe : cartan K e = C.submatrix P P := by
      ext x y
      rw [Matrix.submatrix_apply, hC]
      exact congrArg Nat.cast (dm_eq (h1 x).1 (h1 y).1 (hid _) (hid _) (hp x) (hp y))
    rw [hCe]
    refine ⟨(Matrix.isUnit_submatrix_equiv P P).2 hu, ?_⟩
    rw [Matrix.inv_submatrix_equiv, ← hq, ← P.sum_comp]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← P.sum_comp]; rfl

section part2

variable {K A : Type} [Field K] [Ring A] [Algebra K A]

structure Dat (K : Type) {A : Type} [Field K] [Ring A] [Algebra K A] (J : Ideal A) (n N : ℕ) where
  ε : Fin n → A
  χ : Fin n → A →ₐ[K] K
  hε : CompleteOrthogonalIdempotents ε
  hχ : ∀ i j, χ i (ε j) = if i = j then 1 else 0
  hJ : ∀ c, c ∈ J ↔ ∀ i, χ i c = 0
  hN : J ^ (N + 1) = ⊥

/-- right multiplication by `c`. -/
def rm (I I' : Ideal A) (c : A) (h : ∀ a ∈ I, a * c ∈ I') : (A ⧸ I) →ₗ[A] (A ⧸ I') :=
  Submodule.mapQ I I' (LinearMap.toSpanSingleton A A c) h

theorem rm_mk (I I' : Ideal A) (c : A) (h : ∀ a ∈ I, a * c ∈ I') (a : A) :
    rm I I' c h (Submodule.Quotient.mk a) = Submodule.Quotient.mk (a * c) := rfl

theorem rm_eq (I I' : Ideal A) (c : A) (h : ∀ a ∈ I, a * c ∈ I') (a : A) :
    rm I I' c h (Submodule.Quotient.mk a) = a • (Submodule.Quotient.mk c : A ⧸ I') := rfl

theorem rmem {I : Ideal A} [I.IsTwoSided] (c : A) : ∀ a ∈ I, a * c ∈ I :=
  fun _ ha => Ideal.mul_mem_right _ _ ha

variable {J : Ideal A} [J.IsTwoSided] {n N : ℕ}

theorem ee (D : Dat K J n N) (i : Fin n) : D.ε i * D.ε i = D.ε i := D.hε.idem i

/-- `ε_j Hom(-, A/J^(k+1)) ε_i` killed by `J^m`. -/
def W (D : Dat K J n N) (k : ℕ) (i j : Fin n) (m : ℕ) : Submodule K (A ⧸ J ^ (k + 1)) where
  carrier := {y | rm (J ^ (k + 1)) (J ^ (k + 1)) (D.ε i) (rmem _) y = y ∧ D.ε j • y = y ∧
    ∀ a ∈ J ^ m, a • y = 0}
  add_mem' := by
    rintro a b ⟨h1, h2, h3⟩ ⟨h1', h2', h3'⟩
    exact ⟨by rw [map_add, h1, h1'], by rw [smul_add, h2, h2'],
      fun a ha => by rw [smul_add, h3 a ha, h3' a ha, add_zero]⟩
  zero_mem' := ⟨map_zero _, smul_zero _, fun _ _ => smul_zero _⟩
  smul_mem' := by
    rintro c b ⟨h1, h2, h3⟩
    exact ⟨by rw [LinearMap.map_smul_of_tower, h1], by rw [smul_comm, h2],
      fun a ha => by rw [smul_comm, h3 a ha, smul_zero]⟩

theorem W_zero (D : Dat K J n N) (k : ℕ) (i j : Fin n) : W D k i j 0 = ⊥ := by
  rw [eq_bot_iff]
  rintro y ⟨-, -, h⟩
  have := h 1 (by rw [Submodule.pow_zero, Ideal.one_eq_top]; trivial)
  simpa using this

theorem kill (k m : ℕ) (hm : k + 1 ≤ m) (y : A ⧸ J ^ (k + 1)) (a : A) (ha : a ∈ J ^ m) :
    a • y = 0 := by
  obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
  exact Ideal.mul_mem_right _ _ (Ideal.pow_le_pow_right hm ha)

theorem W_top (D : Dat K J n N) (k : ℕ) (i j : Fin n) (m : ℕ) (hm : k + 1 ≤ m) :
    W D k i j m = W D k i j (k + 1) := by
  ext y
  exact ⟨fun h => ⟨h.1, h.2.1, fun a ha => kill k _ le_rfl y a ha⟩,
    fun h => ⟨h.1, h.2.1, fun a ha => kill k _ hm y a ha⟩⟩

theorem W_mono (D : Dat K J n N) (k : ℕ) (i j : Fin n) : W D k i j k ≤ W D k i j (k + 1) :=
  fun _ h => ⟨h.1, h.2.1, fun a ha => h.2.2 a (Ideal.pow_le_pow_right (Nat.le_succ k) ha)⟩

theorem sandwich (D : Dat K J n N) (i j : Fin n) (c : A) :
    D.ε j * c * D.ε i - (if i = j then D.χ i c else 0) • D.ε i ∈ J := by
  rw [D.hJ]
  intro l
  rw [map_sub, map_smul, map_mul, map_mul, D.hχ, D.hχ]
  by_cases h1 : l = i
  · subst h1
    by_cases h2 : l = j <;> simp [h2]
  · simp [h1]

theorem killJ (k : ℕ) (c a : A) (hc : c ∈ J) (ha : a ∈ J ^ k) :
    a • (Submodule.Quotient.mk c : A ⧸ J ^ (k + 1)) = 0 := by
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, Submodule.pow_succ J]
  exact Ideal.mul_mem_mul ha hc

theorem W_rep (D : Dat K J n N) (k : ℕ) (i j : Fin n) (m : ℕ) (y : A ⧸ J ^ (k + 1))
    (hy : y ∈ W D k i j m) : ∃ c, y = Submodule.Quotient.mk (D.ε j * c * D.ε i) := by
  obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  refine ⟨c, ?_⟩
  obtain ⟨h1, h2, -⟩ := hy
  rw [← h1, ← h2, ← Submodule.Quotient.mk_smul, rm_mk]
  rfl

theorem stab (D : Dat K J n N) (k : ℕ) (i : Fin n) (h : ∀ a ∈ J ^ k, a * D.ε i ∈ J ^ (k + 1)) :
    ∀ a ∈ J ^ k, a * D.ε i = 0 := by
  have hQ : ∀ t, ∀ a ∈ J ^ (k + t), a * D.ε i ∈ J ^ (k + t + 1) := by
    intro t
    induction t with
    | zero => simpa using h
    | succ t ih =>
      intro a ha
      rw [← add_assoc, Ideal.IsTwoSided.pow_succ] at ha
      rw [← add_assoc]
      refine Submodule.mul_induction_on ha ?_ ?_
      · intro r hr b hb
        rw [mul_assoc]
        have := Ideal.mul_mem_mul hr (ih b hb)
        rwa [← Ideal.IsTwoSided.pow_succ] at this
      · intro x y hx hy
        rw [add_mul]
        exact Ideal.add_mem _ hx hy
  have hR : ∀ t, ∀ a ∈ J ^ k, a * D.ε i ∈ J ^ (k + t) := by
    intro t
    induction t with
    | zero => intro a ha; exact rmem _ a ha
    | succ t ih =>
      intro a ha
      have := hQ t _ (ih a ha)
      rwa [mul_assoc, ee] at this
  intro a ha
  have h1 := Ideal.pow_le_pow_right (show N + 1 ≤ k + (N + 1) by omega) (hR (N + 1) a ha)
  rw [D.hN] at h1
  simpa using h1

theorem W_step [FiniteDimensional K A] (D : Dat K J n N) (k : ℕ) (i j : Fin n) (hX : ∃ a ∈ J ^ k, a * D.ε i ≠ 0) :
    Module.finrank K (W D k i j (k + 1)) =
      Module.finrank K (W D k i j k) + if i = j then 1 else 0 := by
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl]
    have h0 : (Submodule.Quotient.mk (D.ε i) : A ⧸ J ^ (k + 1)) ∉ W D k i i k := by
      rintro ⟨-, -, h⟩
      obtain ⟨a, ha, hne⟩ := hX
      refine hne (stab D k i (fun b hb => ?_) a ha)
      have := h b hb
      rwa [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at this
    have h1 : (Submodule.Quotient.mk (D.ε i) : A ⧸ J ^ (k + 1)) ∈ W D k i i (k + 1) :=
      ⟨by rw [rm_mk, ee], by rw [← Submodule.Quotient.mk_smul, smul_eq_mul, ee],
        fun a ha => kill k _ le_rfl _ a ha⟩
    rw [← Submodule.finrank_sup_span_singleton h0]
    have hW : W D k i i (k + 1) = W D k i i k ⊔
        Submodule.span K {(Submodule.Quotient.mk (D.ε i) : A ⧸ J ^ (k + 1))} := by
     apply le_antisymm
     · intro y hy
       obtain ⟨c, hc⟩ := W_rep D k i i _ y hy
       have hs := sandwich D i i c
       rw [if_pos rfl] at hs
       have e : y = Submodule.Quotient.mk (D.ε i * c * D.ε i - D.χ i c • D.ε i)
           + D.χ i c • (Submodule.Quotient.mk (D.ε i) : A ⧸ J ^ (k + 1)) := by
         rw [hc, ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_add, sub_add_cancel]
       rw [e]
       refine Submodule.add_mem_sup ?_ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
       have h2 : Submodule.Quotient.mk (D.ε i * c * D.ε i - D.χ i c • D.ε i) ∈ W D k i i (k + 1) := by
         rw [← sub_eq_iff_eq_add] at e
         rw [← e]
         exact sub_mem hy (Submodule.smul_mem _ _ h1)
       exact ⟨h2.1, h2.2.1, fun a ha => killJ k _ a hs ha⟩
     · refine sup_le (W_mono D k i i) ?_
       rw [Submodule.span_le, Set.singleton_subset_iff]
       exact h1
    rw [hW]
  · rw [if_neg hij, add_zero]
    suffices hW : W D k i j (k + 1) = W D k i j k by rw [hW]
    apply le_antisymm _ (W_mono D k i j)
    intro y hy
    obtain ⟨c, hc⟩ := W_rep D k i j _ y hy
    have hs := sandwich D i j c
    rw [if_neg hij, zero_smul, sub_zero] at hs
    refine ⟨hy.1, hy.2.1, fun a ha => ?_⟩
    rw [hc]
    exact killJ k _ a hs ha

noncomputable def rk (D : Dat K J n N) (k : ℕ) (i j : Fin n) (m : ℕ) : ℕ :=
  Module.finrank K (W D k i j m)

theorem rk_zero (D : Dat K J n N) (k : ℕ) (i j : Fin n) : rk D k i j 0 = 0 := by
  rw [rk, W_zero, finrank_bot]

theorem rk_top (D : Dat K J n N) (k : ℕ) (i j : Fin n) (m : ℕ) (hm : k + 1 ≤ m) :
    rk D k i j m = rk D k i j (k + 1) := by
  rw [rk, W_top D k i j m hm, rk]

theorem rk_step [FiniteDimensional K A] (D : Dat K J n N) (k : ℕ) (i j : Fin n)
    (hX : ∃ a ∈ J ^ k, a * D.ε i ≠ 0) :
    rk D k i j (k + 1) = rk D k i j k + if i = j then 1 else 0 := W_step D k i j hX

/-- The nonredundant indices. -/
abbrev XX (D : Dat K J n N) : Type :=
  {s : Fin n × Fin (N + 1) // ∃ a ∈ J ^ s.2.val, a * D.ε s.1 ≠ 0}

noncomputable def CC (D : Dat K J n N) : Matrix (XX D) (XX D) ℚ :=
  fun x y => (rk D x.1.2 x.1.1 y.1.1 (y.1.2 + 1) : ℚ)

theorem eps_ne (D : Dat K J n N) (i : Fin n) : D.ε i ≠ 0 := by
  intro h
  have := D.hχ i i
  rw [h, map_zero, if_pos rfl] at this
  exact zero_ne_one this

theorem X0 (D : Dat K J n N) (i : Fin n) : ∃ a ∈ J ^ 0, a * D.ε i ≠ 0 :=
  ⟨1, by rw [Submodule.pow_zero, Ideal.one_eq_top]; trivial, by rw [one_mul]; exact eps_ne D i⟩

theorem CC_unit [FiniteDimensional K A] (D : Dat K J n N) [Fintype (XX D)] [DecidableEq (XX D)] : IsUnit (CC D) := by
  rw [← Matrix.vecMul_injective_iff_isUnit]
  rw [← Matrix.coe_vecMulLinear, ← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro w hw
  by_contra hne
  obtain ⟨x1, hx1⟩ := Function.ne_iff.1 hne
  obtain ⟨x0, hx0, hmax⟩ := Finset.exists_max_image
    (Finset.univ.filter fun x : XX D => w x ≠ 0) (fun x => x.1.2) ⟨x1, by simpa using hx1⟩
  have hx0' : w x0 ≠ 0 := (Finset.mem_filter.1 hx0).2
  have hmax' : ∀ x, x0.1.2 < x.1.2 → w x = 0 := by
    intro x hx
    by_contra h
    exact absurd (hmax x (by simpa using h)) (not_le.2 hx)
  have hf : ∀ y : XX D, ∑ x, w x * (rk D x.1.2 x.1.1 y.1.1 (y.1.2 + 1) : ℚ) = 0 :=
    fun y => congrFun hw y
  have hf' : ∑ x, w x * (rk D x.1.2 x.1.1 x0.1.1 x0.1.2 : ℚ) = 0 := by
    obtain ⟨⟨i, l, hl⟩, a, ha, hne⟩ := x0
    cases l with
    | zero => simp [rk_zero]
    | succ l =>
      exact hf ⟨(i, ⟨l, by omega⟩), a, Ideal.pow_le_pow_right (Nat.le_succ l) ha, hne⟩
  have hd := hf x0
  rw [← sub_zero (Finset.sum _ _), ← hf', ← Finset.sum_sub_distrib, Finset.sum_eq_single x0] at hd
  · rw [rk_step D _ _ _ x0.2, if_pos rfl] at hd
    apply hx0'
    push_cast at hd
    linarith
  · intro x _ hx
    rcases lt_trichotomy x.1.2.val x0.1.2.val with h | h | h
    · rw [rk_top D _ _ _ (x0.1.2 + 1) (by omega), rk_top D _ _ _ x0.1.2 (by omega), sub_self]
    · have hi : x.1.1 ≠ x0.1.1 := fun h' => hx (Subtype.ext (Prod.ext h' (Fin.ext h)))
      have := rk_step D _ _ x0.1.1 x.2
      rw [if_neg hi, add_zero] at this
      rw [← h, this, sub_self]
    · rw [hmax' x h]; simp
  · intro h; exact absurd (Finset.mem_univ _) h

theorem CC_sum [FiniteDimensional K A] (D : Dat K J n N) [Fintype (XX D)] [DecidableEq (XX D)] :
    ∑ x, ∑ y, (CC D)⁻¹ x y = (n : ℚ) := by
  classical
  let u : XX D → ℚ := fun x => if x.1.2 = 0 then 1 else 0
  have hu : Matrix.vecMul u (CC D) = fun _ => 1 := by
    funext y
    change ∑ x, u x * CC D x y = 1
    rw [Finset.sum_eq_single (⟨(y.1.1, 0), X0 D _⟩ : XX D)]
    · have := rk_step D 0 y.1.1 y.1.1 (X0 D _)
      rw [rk_zero, if_pos rfl] at this
      simp only [u, if_true, one_mul]
      change (rk D 0 y.1.1 y.1.1 (y.1.2 + 1) : ℚ) = 1
      rw [rk_top D _ _ _ _ (by omega), this]; norm_num
    · rintro ⟨⟨i, k⟩, hx⟩ _ hne
      by_cases hk : k = 0
      · subst hk
        have hi : i ≠ y.1.1 := fun h => hne (Subtype.ext (Prod.ext h rfl))
        have := rk_step D 0 i y.1.1 (X0 D _)
        rw [rk_zero, if_neg hi] at this
        simp only [u, if_true, one_mul]
        change (rk D 0 i y.1.1 (y.1.2 + 1) : ℚ) = 0
        rw [rk_top D _ _ _ _ (by omega), this]; norm_num
      · simp [u, hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hdet : IsUnit (CC D).det := (Matrix.isUnit_iff_isUnit_det _).1 (CC_unit D)
  have hu' : u = Matrix.vecMul (fun _ => 1) (CC D)⁻¹ := by
    rw [← hu, Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hdet, Matrix.vecMul_one]
  refine (Finset.sum_comm (f := fun x y => (CC D)⁻¹ x y)).trans ?_
  have h1 : ∀ y, ∑ x, (CC D)⁻¹ x y = u y := by
    intro y
    rw [hu']
    simp [Matrix.vecMul, dotProduct]
  simp_rw [h1]
  have h2 : ∑ _i : Fin n, (1 : ℚ) = ∑ x, u x := by
    refine Fintype.sum_of_injective (fun i => (⟨(i, 0), X0 D i⟩ : XX D)) ?_ _ _ ?_ ?_
    · intro i j h
      exact congrArg (fun z : XX D => z.1.1) h
    · rintro ⟨⟨i, k⟩, hx⟩ hn
      simp only [u]
      rw [if_neg]
      rintro rfl
      exact hn ⟨i, rfl⟩
    · intro i; simp [u]
  rw [← h2]; simp

end part2

section part3

variable {K A : Type} [Field K] [Ring A] [Algebra K A]
variable {J : Ideal A} [J.IsTwoSided] {n N : ℕ}

/-- `M` is the direct sum of the modules `A/J^(k+1)`, `k ≤ N`. -/
structure Spl (J : Ideal A) (N : ℕ) (M : Type) [AddCommGroup M] [Module A M] where
  ι : (k : Fin (N + 1)) → (A ⧸ J ^ (k.val + 1)) →ₗ[A] M
  π : (k : Fin (N + 1)) → M →ₗ[A] (A ⧸ J ^ (k.val + 1))
  same : ∀ k v, π k (ι k v) = v
  diff : ∀ k l v, k ≠ l → π l (ι k v) = 0
  sum : ∀ v, ∑ k, ι k (π k v) = v

variable {M : Type} [AddCommGroup M] [Module A M]

def T (P : Spl J N M) (k l : Fin (N + 1)) (c : A)
    (h : ∀ a ∈ J ^ (k.val + 1), a * c ∈ J ^ (l.val + 1)) : Module.End A M :=
  P.ι l ∘ₗ rm _ _ c h ∘ₗ P.π k

theorem T_apply (P : Spl J N M) (k l : Fin (N + 1)) (c : A)
    (h : ∀ a ∈ J ^ (k.val + 1), a * c ∈ J ^ (l.val + 1)) (v : M) (a : A)
    (hv : P.π k v = Submodule.Quotient.mk a) :
    T P k l c h v = P.ι l (Submodule.Quotient.mk (a * c)) := by
  change P.ι l (rm _ _ c h (P.π k v)) = _
  rw [hv, rm_mk]

theorem T_mul (P : Spl J N M) (k l m : Fin (N + 1)) (c d : A)
    (h : ∀ a ∈ J ^ (k.val + 1), a * c ∈ J ^ (l.val + 1))
    (h' : ∀ a ∈ J ^ (l.val + 1), a * d ∈ J ^ (m.val + 1)) :
    T P l m d h' * T P k l c h
      = T P k m (c * d) (fun a ha => by rw [← mul_assoc]; exact h' _ (h _ ha)) := by
  ext v
  obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective _ (P.π k v)
  rw [Module.End.mul_apply, T_apply P k l c h v a ha.symm, T_apply P k m _ _ v a ha.symm,
    T_apply P l m d h' _ _ (P.same l _), mul_assoc]

theorem T_congr (P : Spl J N M) (k l : Fin (N + 1)) (c d : A) (hcd : c = d)
    (h : ∀ a ∈ J ^ (k.val + 1), a * c ∈ J ^ (l.val + 1)) :
    T P k l c h = T P k l d (hcd ▸ h) := by subst hcd; rfl

theorem T_of (P : Spl J N M) (k l : Fin (N + 1)) (b : Module.End A M) :
    ∃ c h, P.ι l ∘ₗ (P.π l ∘ₗ b ∘ₗ P.ι k) ∘ₗ P.π k = T P k l c h := by
  obtain ⟨c, hc⟩ := Submodule.Quotient.mk_surjective _ (P.π l (b (P.ι k (Submodule.Quotient.mk 1))))
  have key : ∀ a : A, P.π l (b (P.ι k (Submodule.Quotient.mk a))) = Submodule.Quotient.mk (a * c) := by
    intro a
    have h1 : (Submodule.Quotient.mk a : A ⧸ J ^ (k.val + 1)) = a • Submodule.Quotient.mk 1 := by
      rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
    rw [h1, map_smul, map_smul, map_smul, ← hc, ← Submodule.Quotient.mk_smul, smul_eq_mul]
  refine ⟨c, fun a ha => ?_, ?_⟩
  · rw [← Submodule.Quotient.mk_eq_zero, ← key, (Submodule.Quotient.mk_eq_zero _).2 ha]
    simp
  · ext v
    obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective _ (P.π k v)
    rw [T_apply P k l c _ v a ha.symm]
    change P.ι l (P.π l (b (P.ι k (P.π k v)))) = _
    rw [← ha, key]

/-- The idempotent of `P_i / J^(k+1) P_i`. -/
def EE (D : Dat K J n N) (P : Spl J N M) (s : Fin n × Fin (N + 1)) : Module.End A M :=
  T P s.2 s.2 (D.ε s.1) (rmem _)

theorem EE_idem (D : Dat K J n N) (P : Spl J N M) (s : Fin n × Fin (N + 1)) :
    EE D P s * EE D P s = EE D P s := by
  rw [EE, T_mul]; exact T_congr _ _ _ _ _ (ee D _) _

theorem EE_ne (D : Dat K J n N) (P : Spl J N M) (s : Fin n × Fin (N + 1)) : EE D P s ≠ 0 := by
  intro h
  have h1 := T_apply P s.2 s.2 (D.ε s.1) (rmem _) (P.ι s.2 (Submodule.Quotient.mk 1)) 1 (P.same _ _)
  change EE D P s _ = _ at h1
  rw [h, LinearMap.zero_apply, one_mul] at h1
  have h2 := congrArg (P.π s.2) h1
  rw [map_zero, P.same] at h2
  have h3 := (Submodule.Quotient.mk_eq_zero _).1 h2.symm
  have h4 : D.ε s.1 ∈ J := by
    have := Ideal.pow_le_pow_right (show 1 ≤ s.2.val + 1 by omega) h3
    rwa [Submodule.pow_one] at this
  have h5 := (D.hJ _).1 h4 s.1
  rw [D.hχ, if_pos rfl] at h5
  exact one_ne_zero h5

theorem EE_sum (D : Dat K J n N) (P : Spl J N M) : ∑ s, EE D P s = 1 := by
  ext v
  rw [LinearMap.sum_apply, Fintype.sum_prod_type_right, Module.End.one_apply]
  conv_rhs => rw [← P.sum v]
  refine Finset.sum_congr rfl fun k _ => ?_
  obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective _ (P.π k v)
  have : ∀ i, EE D P (i, k) v = P.ι k (Submodule.Quotient.mk (a * D.ε i)) :=
    fun i => T_apply P k k _ _ v a ha.symm
  simp_rw [this]
  rw [← map_sum, ← ha]
  congr 1
  have h2 : ∑ i, (Submodule.Quotient.mk (a * D.ε i) : A ⧸ J ^ (k.val + 1))
      = Submodule.Quotient.mk (∑ i, a * D.ε i) :=
    (map_sum (Submodule.mkQ (J ^ (k.val + 1))) _ _).symm
  rw [h2, ← Finset.mul_sum, D.hε.complete, mul_one]

theorem EE_sand (D : Dat K J n N) (P : Spl J N M) (s t : Fin n × Fin (N + 1))
    (b : Module.End A M) : ∃ c h, EE D P s * b * EE D P t =
      T P t.2 s.2 (D.ε t.1 * c * D.ε s.1) h := by
  obtain ⟨c, h, hc⟩ := T_of P t.2 s.2 b
  refine ⟨c, fun a ha => ?_, ?_⟩
  · rw [← mul_assoc, ← mul_assoc]
    exact rmem _ _ (h _ (rmem _ _ ha))
  · have e1 : EE D P s * b * EE D P t = EE D P s * T P t.2 s.2 c h * EE D P t := by
      rw [← hc]
      ext v
      change P.ι s.2 (rm _ _ (D.ε s.1) (rmem _) (P.π s.2 (b (P.ι t.2
          (rm _ _ (D.ε t.1) (rmem _) (P.π t.2 v)))))) =
        P.ι s.2 (rm _ _ (D.ε s.1) (rmem _) (P.π s.2 (P.ι s.2 (P.π s.2 (b (P.ι t.2 (P.π t.2 (P.ι t.2
          (rm _ _ (D.ε t.1) (rmem _) (P.π t.2 v))))))))))
      rw [P.same, P.same]
    rw [e1, EE, EE, T_mul, T_mul]
    exact T_congr _ _ _ _ _ (by rw [mul_assoc]) _

theorem T_pow (P : Spl J N M) (k : Fin (N + 1)) (c : A) (m : ℕ) :
    T P k k c (rmem _) ^ (m + 1) = T P k k (c ^ (m + 1)) (rmem _) := by
  induction m with
  | zero => rw [pow_one]; exact T_congr _ _ _ _ _ (pow_one _).symm _
  | succ m ih =>
    rw [pow_succ, ih, T_mul]; exact T_congr _ _ _ _ _ (pow_succ' _ _).symm _

variable [Module K M] [IsScalarTower K A M] [SMulCommClass A K M]

theorem EE_prim (D : Dat K J n N) (P : Spl J N M) [FiniteDimensional K (Module.End A M)]
    (s : Fin n × Fin (N + 1)) : IsPrimitive (EE D P s) := by
  refine prim_of_nil (K := K) (EE_idem D P s) (EE_ne D P s) fun b => ?_
  obtain ⟨c, h, hc⟩ := EE_sand D P s s b
  have hs := sandwich D s.1 s.1 c
  rw [if_pos rfl] at hs
  refine ⟨D.χ s.1 c, ?_⟩
  have e : EE D P s * b * EE D P s - D.χ s.1 c • EE D P s =
      T P s.2 s.2 (D.ε s.1 * c * D.ε s.1 - D.χ s.1 c • D.ε s.1) (rmem _) := by
    rw [hc]
    ext v
    obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective _ (P.π s.2 v)
    rw [LinearMap.sub_apply, LinearMap.smul_apply, EE, T_apply P _ _ _ _ v a ha.symm,
      T_apply P _ _ _ _ v a ha.symm, T_apply P _ _ _ _ v a ha.symm,
      ← LinearMap.map_smul_of_tower, ← map_sub, ← Submodule.Quotient.mk_smul,
      ← Submodule.Quotient.mk_sub, mul_sub, mul_smul_comm]
  rw [e]
  refine ⟨N + 1, ?_⟩
  rw [T_pow]
  have h0 := Ideal.pow_mem_pow hs (N + 1)
  rw [D.hN] at h0
  rw [T_congr P _ _ _ _ ((Submodule.mem_bot A).1 h0)]
  ext v
  obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective _ (P.π s.2 v)
  rw [T_apply P _ _ _ _ v a ha.symm, mul_zero, Submodule.Quotient.mk_zero, map_zero]; rfl

theorem EE_collapse (D : Dat K J n N) (P : Spl J N M) (i : Fin n) : ∀ (k : ℕ) (hk : k < N + 1),
    ∃ x : XX D, Isomorphic (EE D P (i, ⟨k, hk⟩)) (EE D P x.1) := by
  intro k
  induction k with
  | zero => intro hk; exact ⟨⟨(i, ⟨0, hk⟩), X0 D i⟩, _, _, EE_idem D P _, EE_idem D P _⟩
  | succ k ih =>
    intro hk
    by_cases hX : ∃ a ∈ J ^ (k + 1), a * D.ε i ≠ 0
    · exact ⟨⟨(i, ⟨k + 1, hk⟩), hX⟩, _, _, EE_idem D P _, EE_idem D P _⟩
    · push Not at hX
      obtain ⟨x, hx⟩ := ih (by omega)
      refine ⟨x, iso_trans (EE_idem D P _) (EE_idem D P _) ?_ hx⟩
      refine ⟨T P ⟨k, by omega⟩ ⟨k + 1, hk⟩ (D.ε i) (fun a ha => by rw [hX a ha]; exact zero_mem _),
        T P ⟨k + 1, hk⟩ ⟨k, by omega⟩ (D.ε i)
          (fun a ha => rmem _ _ (Ideal.pow_le_pow_right (Nat.le_succ _) ha)), ?_, ?_⟩
      · rw [T_mul]; exact T_congr _ _ _ _ _ (ee D _) _
      · rw [T_mul]; exact T_congr _ _ _ _ _ (ee D _) _

/-- Evaluation at the generator. -/
def ev (P : Spl J N M) (k l : Fin (N + 1)) : Module.End A M →ₗ[K] (A ⧸ J ^ (k.val + 1)) where
  toFun b := P.π k (b (P.ι l (Submodule.Quotient.mk 1)))
  map_add' b c := by rw [LinearMap.add_apply, map_add]
  map_smul' r b := by rw [LinearMap.smul_apply, LinearMap.map_smul_of_tower]; rfl

theorem dm_EE (D : Dat K J n N) (P : Spl J N M) (s t : Fin n × Fin (N + 1)) :
    dm K (EE D P s) (EE D P t) = rk D s.2 s.1 t.1 (t.2 + 1) := by
  have evT : ∀ c h, ev (K := K) P s.2 t.2 (T P t.2 s.2 c h) = Submodule.Quotient.mk c := by
    intro c h
    change P.π _ (T P t.2 s.2 c h _) = _
    rw [T_apply P _ _ _ _ _ 1 (P.same _ _), P.same, one_mul]
  have hmem : ∀ x ∈ LinearMap.range (LinearMap.mulLeftRight K (EE D P s, EE D P t)),
      ev (K := K) P s.2 t.2 x ∈ W D s.2 s.1 t.1 (t.2 + 1) := by
    rintro _ ⟨b, rfl⟩
    rw [LinearMap.mulLeftRight_apply]
    obtain ⟨c, h, hc⟩ := EE_sand D P s t b
    rw [hc, evT]
    refine ⟨?_, ?_, fun a ha => ?_⟩
    · rw [rm_mk, mul_assoc, ee]
    · rw [← Submodule.Quotient.mk_smul, smul_eq_mul, ← mul_assoc, ← mul_assoc, ee]
    · rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]; exact h a ha
  refine LinearEquiv.finrank_eq (LinearEquiv.ofBijective ((ev (K := K) P s.2 t.2).restrict hmem) ⟨?_, ?_⟩)
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨_, b, rfl⟩ hx
    have hx' := congrArg Subtype.val hx
    simp only [LinearMap.restrict_apply, LinearMap.mulLeftRight_apply] at hx'
    apply Subtype.ext
    simp only [LinearMap.mulLeftRight_apply]
    obtain ⟨c, h, hc⟩ := EE_sand D P s t b
    rw [hc, evT] at hx'
    rw [hc]
    have hx2 := (Submodule.Quotient.mk_eq_zero _).1 hx'
    ext v
    obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective _ (P.π t.2 v)
    rw [T_apply P _ _ _ _ v a ha.symm, (Submodule.Quotient.mk_eq_zero _).2 (Ideal.mul_mem_left _ a hx2),
      map_zero]; rfl
  · rintro ⟨y, hy⟩
    obtain ⟨c, hc⟩ := W_rep D _ _ _ _ y hy
    have h : ∀ a ∈ J ^ (t.2.val + 1), a * (D.ε t.1 * c * D.ε s.1) ∈ J ^ (s.2.val + 1) := by
      intro a ha
      have := hy.2.2 a ha
      rwa [hc, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at this
    refine ⟨⟨T P t.2 s.2 _ h, T P t.2 s.2 _ h, ?_⟩, ?_⟩
    · rw [LinearMap.mulLeftRight_apply, EE, EE, T_mul, T_mul]
      refine T_congr _ _ _ _ _ ?_ _
      rw [mul_assoc _ (D.ε s.1), ee, ← mul_assoc, ← mul_assoc, ee]
    · apply Subtype.ext
      rw [LinearMap.restrict_apply]
      change ev (K := K) P s.2 t.2 (T P t.2 s.2 _ h) = y
      rw [evT, hc]

theorem final [FiniteDimensional K A] [FiniteDimensional K (Module.End A M)] (D : Dat K J n N)
    (P : Spl J N M) : HasMagnitude K (Module.End A M) (n : ℚ) := by
  classical
  exact hasMag (EE D P) (EE_prim D P) (EE_sum D P) (fun x : XX D => x.1)
    (fun s => EE_collapse D P s.1 s.2.1 s.2.2) (CC D)
    (fun x y => by rw [dm_EE]; rfl) (CC_unit D) _ (CC_sum D)

end part3

section part4

variable {K A : Type} [Field K] [Ring A] [Algebra K A]

theorem mkDat (n N : ℕ) (φ : (A ⧸ Ring.jacobson A) ≃ₐ[K] (Fin n → K))
    (hN : Ring.jacobson A ^ (N + 1) = ⊥) : Nonempty (Dat K (Ring.jacobson A) n N) := by
  classical
  let g : A →ₐ[K] (Fin n → K) := φ.toAlgHom.comp (Ideal.Quotient.mkₐ K (Ring.jacobson A))
  have hg : ∀ c, g c = φ (Ideal.Quotient.mk (Ring.jacobson A) c) := fun c => rfl
  have hker : ∀ c, c ∈ Ring.jacobson A ↔ g c = 0 := by
    intro c
    rw [hg, map_eq_zero_iff φ φ.injective, Ideal.Quotient.eq_zero_iff_mem]
  obtain ⟨ε, hε, hε'⟩ := CompleteOrthogonalIdempotents.lift_of_isNilpotent_ker g.toRingHom
    (fun x hx => ⟨N + 1, by
      have h0 := Ideal.pow_mem_pow ((hker x).2 hx) (N + 1)
      rw [hN] at h0
      exact (Submodule.mem_bot A).1 h0⟩)
    (CompleteOrthogonalIdempotents.single (fun _ : Fin n => K))
    (fun i => by
      obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (φ.symm (Pi.single i 1))
      exact ⟨a, by change g a = _; rw [hg, ha, AlgEquiv.apply_symm_apply]⟩)
  refine ⟨⟨ε, fun i => (Pi.evalAlgHom K (fun _ => K) i).comp g, hε, ?_, ?_, hN⟩⟩
  · intro i j
    have := congrFun (congrFun hε' j) i
    change g (ε j) i = _
    change g (ε j) i = _ at this
    rw [this, Pi.single_apply]
  · intro c
    rw [hker]
    exact ⟨fun h i => congrFun h i, fun h => funext h⟩

theorem mkSpl (J : Ideal A) (N : ℕ) (hN : J ^ (N + 1) = ⊥) :
    Nonempty (Spl J N (A × ((k : Fin N) → A ⧸ (J ^ (k.val + 1))))) := by
  classical
  let MM := A × ((k : Fin N) → A ⧸ (J ^ (k.val + 1)))
  let q : (A ⧸ J ^ (N + 1)) →ₗ[A] A := Submodule.liftQ _ LinearMap.id (by rw [hN]; exact bot_le)
  let π : (k : Fin (N + 1)) → MM →ₗ[A] (A ⧸ J ^ (k.val + 1)) := fun k =>
    Fin.lastCases (motive := fun k => MM →ₗ[A] (A ⧸ J ^ (k.val + 1)))
      ((Submodule.mkQ (J ^ (N + 1))) ∘ₗ LinearMap.fst A _ _)
      (fun k => LinearMap.proj k ∘ₗ LinearMap.snd A _ _) k
  let ι : (k : Fin (N + 1)) → (A ⧸ J ^ (k.val + 1)) →ₗ[A] MM := fun k =>
    Fin.lastCases (motive := fun k => (A ⧸ J ^ (k.val + 1)) →ₗ[A] MM)
      (LinearMap.inl A _ _ ∘ₗ q)
      (fun k => LinearMap.inr A _ _ ∘ₗ LinearMap.single A (fun k : Fin N => A ⧸ (J ^ (k.val + 1))) k) k
  have π1 : ∀ v : MM, π (Fin.last N) v = Submodule.Quotient.mk v.1 := fun v => by
    simp only [π, Fin.lastCases_last]; rfl
  have π2 : ∀ (k : Fin N) (v : MM), π k.castSucc v = v.2 k := fun k v => by
    simp only [π, Fin.lastCases_castSucc]; rfl
  have ι1 : ∀ v, ι (Fin.last N) v = (q v, 0) := fun v => by
    simp only [ι, Fin.lastCases_last]; rfl
  have ι2 : ∀ (k : Fin N) v, ι k.castSucc v =
      (0, Pi.single (M := fun k : Fin N => A ⧸ (J ^ (k.val + 1))) k v) := fun k v => by
    simp only [ι, Fin.lastCases_castSucc]; rfl
  have q1 : ∀ v, Submodule.Quotient.mk (q v) = v := by
    intro v
    obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ v
    rfl
  refine ⟨⟨ι, π, ?_, ?_, ?_⟩⟩
  · intro k
    refine Fin.lastCases ?_ ?_ k
    · intro v; rw [ι1, π1]; exact q1 v
    · intro k v; rw [ι2, π2]; exact Pi.single_eq_same _ _
  · intro k l
    refine Fin.lastCases ?_ ?_ k
    · refine Fin.lastCases ?_ ?_ l
      · intro v h; exact absurd rfl h
      · intro l v h; rw [ι1, π2]; rfl
    · intro k
      refine Fin.lastCases ?_ ?_ l
      · intro v h; rw [ι2, π1]; rfl
      · intro l v h
        rw [ι2, π2]
        exact Pi.single_eq_of_ne (fun h' => h (by rw [h'])) _
  · intro v
    rw [Fin.sum_univ_castSucc, ι1, π1]
    simp_rw [ι2, π2]
    apply Prod.ext
    · rw [Prod.fst_add, Prod.fst_sum]
      simp only [Finset.sum_const_zero, zero_add]
      rfl
    · rw [Prod.snd_add, Prod.snd_sum]
      simp only [add_zero]
      exact Finset.univ_sum_single v.2

theorem endFin [FiniteDimensional K A] (M : Type) [AddCommGroup M] [Module A M] [Module K M]
    [IsScalarTower K A M] [SMulCommClass A K M] [FiniteDimensional K M] :
    FiniteDimensional K (Module.End A M) := by
  let f : Module.End A M →ₗ[K] (M →ₗ[K] M) :=
    { toFun := fun b => b.restrictScalars K
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact FiniteDimensional.of_injective f (fun a b h => by
    ext v; exact congrArg (fun z : M →ₗ[K] M => z v) h)

end part4

end OMA.P_mo_352808_c2

open OMA.P_mo_352808_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_352808_c2.main := by
  intro K A _ _ _ _ n N hφ hN
  obtain ⟨φ⟩ := hφ
  obtain ⟨D⟩ := mkDat n N φ hN.1
  obtain ⟨P⟩ := mkSpl (Ring.jacobson A) N hN.1
  have := endFin (K := K) (A := A) (A × ((k : Fin N) → A ⧸ (Ring.jacobson A ^ (k.val + 1))))
  exact final D P
