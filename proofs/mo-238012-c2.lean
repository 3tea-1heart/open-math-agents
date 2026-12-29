import OMAStatements.S_mo_238012_c2

namespace OMA.P_mo_238012_c2

open Matrix

def Good {F ι : Type*} [CommRing F] [Fintype ι] [DecidableEq ι] (A : Matrix ι ι F) : Prop :=
  ∃ B C D : Matrix ι ι F, B.det = 1 ∧ C.det = 1 ∧ D.det = 1 ∧ B ≠ C ∧ B ≠ D ∧ C ≠ D ∧
    A = B + C + D

theorem Good.reindex {F ι κ : Type*} [CommRing F] [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (e : ι ≃ κ) {A : Matrix ι ι F} (h : Good A) :
    Good (Matrix.reindex e e A) := by
  obtain ⟨B, C, D, hB, hC, hD, h1, h2, h3, rfl⟩ := h
  refine ⟨Matrix.reindex e e B, Matrix.reindex e e C, Matrix.reindex e e D, ?_, ?_, ?_,
    fun h => h1 ((Matrix.reindex e e).injective h), fun h => h2 ((Matrix.reindex e e).injective h),
    fun h => h3 ((Matrix.reindex e e).injective h), ?_⟩
  · rw [det_reindex_self, hB]
  · rw [det_reindex_self, hC]
  · rw [det_reindex_self, hD]
  · ext i j; simp

theorem Good.map {R S ι : Type*} [CommRing R] [CommRing S] [Fintype ι] [DecidableEq ι]
    (f : R →+* S) (hf : Function.Injective f) {A : Matrix ι ι R} (h : Good A) :
    Good (A.map f) := by
  obtain ⟨B, C, D, hB, hC, hD, h1, h2, h3, rfl⟩ := h
  have hi := Matrix.map_injective (m := ι) (n := ι) hf
  have hd : ∀ M : Matrix ι ι R, M.det = 1 → (M.map f).det = 1 := by
    intro M hM
    have := RingHom.map_det f M
    rw [hM, map_one] at this
    exact this.symm
  refine ⟨B.map f, C.map f, D.map f, hd B hB, hd C hC, hd D hD, fun h => h1 (hi h),
    fun h => h2 (hi h), fun h => h3 (hi h), ?_⟩
  ext i j; simp

theorem Good.mul {F ι : Type*} [Field F] [Fintype ι] [DecidableEq ι] {A P Q : Matrix ι ι F}
    (hP : P.det = 1) (hQ : Q.det = 1) (h : Good A) : Good (P * A * Q) := by
  obtain ⟨B, C, D, hB, hC, hD, h1, h2, h3, rfl⟩ := h
  have uP : IsUnit P := (Matrix.isUnit_iff_isUnit_det P).2 (by rw [hP]; exact isUnit_one)
  have uQ : IsUnit Q := (Matrix.isUnit_iff_isUnit_det Q).2 (by rw [hQ]; exact isUnit_one)
  have hi : ∀ X Y : Matrix ι ι F, P * X * Q = P * Y * Q → X = Y := fun X Y h =>
    uP.mul_left_cancel (uQ.mul_right_cancel h)
  refine ⟨P * B * Q, P * C * Q, P * D * Q, by simp [hP, hQ, hB], by simp [hP, hQ, hC],
    by simp [hP, hQ, hD], fun h => h1 (hi _ _ h), fun h => h2 (hi _ _ h),
    fun h => h3 (hi _ _ h), ?_⟩
  simp only [Matrix.mul_add, Matrix.add_mul]

theorem good_of_diag {F ι : Type*} [Field F] [Fintype ι] [DecidableEq ι]
    (h : ∀ d : ι → F, Good (diagonal d)) (A : Matrix ι ι F) : Good A := by
  obtain ⟨L, L', d, rfl⟩ := Matrix.Pivot.exists_list_transvec_mul_diagonal_mul_list_transvec A
  exact (h d).mul (TransvectionStruct.det_toMatrix_prod L) (TransvectionStruct.det_toMatrix_prod L')

theorem step {F ι : Type*} [Field F] [Fintype ι] [DecidableEq ι] (i0 : ι) {A : Matrix ι ι F}
    (h : Good A) (a : F) :
    Good (fromBlocks A 0 0 (diagonal fun _ : Fin 1 => a)) := by
  obtain ⟨B, C, D, hB, hC, hD, h1, h2, h3, rfl⟩ := h
  let E : Matrix ι (Fin 1) F := Matrix.of fun i _ => if i = i0 then 1 else 0
  let Y : Matrix (Fin 1) ι F := Matrix.of fun _ j => if j = i0 then a - 3 else 0
  have hYE : Y * E + 1 + 1 + 1 = diagonal fun _ : Fin 1 => a := by
    ext i j
    have hi : i = 0 := Subsingleton.elim _ _
    have hj : j = 0 := Subsingleton.elim _ _
    subst hi; subst hj
    simp [Y, E, Matrix.mul_apply]
    ring
  refine ⟨fromBlocks B 0 Y 1 * fromBlocks 1 E 0 1, fromBlocks C (-(B * E)) 0 1,
    fromBlocks D 0 (-Y) 1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [hB]
  · simp [hC]
  · simp [hD]
  · intro h; rw [fromBlocks_multiply, fromBlocks_inj] at h; exact h1 (by simpa using h.1)
  · intro h; rw [fromBlocks_multiply, fromBlocks_inj] at h; exact h2 (by simpa using h.1)
  · intro h; rw [fromBlocks_inj] at h; exact h3 h.1
  · rw [fromBlocks_multiply, fromBlocks_add, fromBlocks_add, fromBlocks_inj]
    refine ⟨by simp, by simp, by simp, ?_⟩
    rw [← hYE]; simp

theorem diag_step {F : Type*} [Field F] (n : ℕ)
    (h : ∀ d : Fin (n + 1) → F, Good (diagonal d)) (d : Fin (n + 1 + 1) → F) :
    Good (diagonal d) := by
  have := (step (0 : Fin (n + 1)) (h fun i => d (Fin.castAdd 1 i))
    (d (Fin.natAdd (n + 1) (0 : Fin 1)))).reindex finSumFinEquiv
  convert this using 1
  ext i j
  obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
    Equiv.symm_apply_apply]
  rcases i with i | i <;> rcases j with j | j
  · simp [diagonal_apply]
  · have hne : Fin.castAdd 1 i ≠ Fin.natAdd (n + 1) j := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    simp [hne]
  · have hne : Fin.natAdd (n + 1) i ≠ Fin.castAdd 1 j := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    simp [hne]
  · have hi : i = 0 := Subsingleton.elim _ _
    have hj : j = 0 := Subsingleton.elim _ _
    subst hi; subst hj
    simp

theorem diag_from {F : Type*} [Field F] (k : ℕ)
    (h : ∀ d : Fin (k + 1) → F, Good (diagonal d)) (n : ℕ) (hn : k + 1 ≤ n) :
    ∀ d : Fin n → F, Good (diagonal d) := by
  induction n, hn using Nat.le_induction with
  | base => exact h
  | succ m hm ih =>
    obtain ⟨p, rfl⟩ : ∃ p, m = p + 1 := ⟨m - 1, by omega⟩
    exact diag_step p ih

theorem base_two {F : Type*} [Field F] (h3 : ∀ u v : F, ∃ w, w ≠ u ∧ w ≠ v)
    (d : Fin 2 → F) : Good (diagonal d) := by
  obtain ⟨b1, h10, h1a⟩ := h3 0 (d 0)
  obtain ⟨b2, h20, h2a⟩ := h3 0 (d 0 - b1)
  obtain ⟨b3, hb3⟩ : ∃ b3, b3 = d 0 - b1 - b2 := ⟨_, rfl⟩
  have h30 : b3 ≠ 0 := by
    rw [hb3]; intro h; exact h2a (sub_eq_zero.1 h).symm
  obtain ⟨e, he⟩ : ∃ e, e = d 1 - (1 / b1 + 1 / b2 + 1 / b3) := ⟨_, rfl⟩
  have key : ∀ x1 x2 x3 y1 y2 y3 : F, x1 + x2 + x3 = 0 → y1 + y2 + y3 = 0 →
      x1 * y1 / b1 + x2 * y2 / b2 + x3 * y3 / b3 = e →
      (x1 ≠ x2 ∨ y1 ≠ y2) → (x1 ≠ x3 ∨ y1 ≠ y3) → (x2 ≠ x3 ∨ y2 ≠ y3) →
      Good (diagonal d) := by
    intro x1 x2 x3 y1 y2 y3 hx hy hxy n1 n2 n3
    have hne : ∀ (b b' x x' y y' z z' : F), (x ≠ x' ∨ y ≠ y') →
        !![b, x; y, z] ≠ !![b', x'; y', z'] := by
      intro b b' x x' y y' z z' h hh
      have e1 := congrFun (congrFun hh 0) 1
      have e2 := congrFun (congrFun hh 1) 0
      simp at e1 e2
      tauto
    refine ⟨!![b1, x1; y1, (1 + x1 * y1) / b1], !![b2, x2; y2, (1 + x2 * y2) / b2],
      !![b3, x3; y3, (1 + x3 * y3) / b3], ?_, ?_, ?_, hne _ _ _ _ _ _ _ _ n1,
      hne _ _ _ _ _ _ _ _ n2, hne _ _ _ _ _ _ _ _ n3, ?_⟩
    · rw [det_fin_two_of]; field_simp; ring
    · rw [det_fin_two_of]; field_simp; ring
    · rw [det_fin_two_of]; field_simp; ring
    · ext i j
      fin_cases i <;> fin_cases j
      · simp [hb3]
      · simpa using hx.symm
      · simpa using hy.symm
      · have : d 1 = e + (1 / b1 + 1 / b2 + 1 / b3) := by rw [he]; ring
        simp [this, ← hxy]
        ring
  by_cases h2 : (2 : F) = 0
  · by_cases hE : e = 0
    · obtain ⟨s, hs0, hs1⟩ := h3 0 1
      refine key 1 s (1 + s) 0 0 0 (by linear_combination (1 + s) * h2) (by ring)
        (by simp [hE]) (Or.inl hs1.symm) (Or.inl ?_) (Or.inl ?_)
      · intro h; exact hs0 (by linear_combination -h)
      · intro h; exact one_ne_zero (α := F) (by linear_combination -h)
    · refine key 1 1 0 (e * b1) 0 (-(e * b1)) (by linear_combination h2) (by ring)
        (by field_simp; ring) (Or.inr (mul_ne_zero hE h10)) (Or.inl one_ne_zero)
        (Or.inl one_ne_zero)
  · refine key 1 (-1) 0 (e * b1) 0 (-(e * b1)) (by ring) (by ring) (by field_simp; ring)
      (Or.inl ?_) (Or.inl one_ne_zero) (Or.inl (neg_ne_zero.2 one_ne_zero))
    intro h; exact h2 (by linear_combination h)

theorem base_three_aux : ∀ a b c : ZMod 2, Good !![a, 0, 0; 0, b, 0; 0, 0, c] := by
  intro a b c
  fin_cases a <;> fin_cases b <;> fin_cases c
  · exact ⟨!![0, 0, 1; 0, 1, 0; 1, 0, 0], !![0, 1, 0; 1, 0, 0; 0, 1, 1],
      !![0, 1, 1; 1, 1, 0; 1, 1, 1], by decide, by decide, by decide, by decide, by decide,
      by decide, by decide⟩
  · exact ⟨!![0, 0, 1; 0, 1, 0; 1, 0, 0], !![0, 1, 0; 1, 0, 0; 0, 0, 1],
      !![0, 1, 1; 1, 1, 0; 1, 0, 0], by decide, by decide, by decide, by decide, by decide,
      by decide, by decide⟩
  · exact ⟨!![0, 0, 1; 0, 1, 0; 1, 0, 0], !![0, 1, 0; 1, 0, 0; 0, 0, 1],
      !![0, 1, 1; 1, 0, 0; 1, 0, 1], by decide, by decide, by decide, by decide, by decide,
      by decide, by decide⟩
  · exact ⟨!![0, 0, 1; 0, 1, 0; 1, 0, 0], !![0, 1, 0; 1, 0, 0; 0, 1, 1],
      !![0, 1, 1; 1, 0, 0; 1, 1, 0], by decide, by decide, by decide, by decide, by decide,
      by decide, by decide⟩
  · exact ⟨!![0, 0, 1; 0, 1, 0; 1, 0, 0], !![0, 0, 1; 0, 1, 1; 1, 1, 0],
      !![1, 0, 0; 0, 0, 1; 0, 1, 0], by decide, by decide, by decide, by decide, by decide,
      by decide, by decide⟩
  · exact ⟨!![0, 0, 1; 0, 1, 0; 1, 0, 0], !![0, 0, 1; 0, 1, 1; 1, 1, 0],
      !![1, 0, 0; 0, 0, 1; 0, 1, 1], by decide, by decide, by decide, by decide, by decide,
      by decide, by decide⟩
  · exact ⟨!![0, 0, 1; 0, 1, 0; 1, 0, 0], !![0, 0, 1; 0, 1, 0; 1, 0, 1],
      !![1, 0, 0; 0, 1, 0; 0, 0, 1], by decide, by decide, by decide, by decide, by decide,
      by decide, by decide⟩
  · exact ⟨!![0, 0, 1; 0, 1, 0; 1, 0, 0], !![0, 0, 1; 0, 1, 0; 1, 1, 0],
      !![1, 0, 0; 0, 1, 0; 0, 1, 1], by decide, by decide, by decide, by decide, by decide,
      by decide, by decide⟩

theorem exists_third {F : Type*} [Field F] (h : Nat.card F ≠ 2) (u v : F) :
    ∃ w, w ≠ u ∧ w ≠ v := by
  by_contra hc
  push Not at hc
  have hs : Function.Surjective (![u, v] : Fin 2 → F) := by
    intro w
    by_cases hw : w = u
    · exact ⟨0, by simp [hw]⟩
    · exact ⟨1, by simp [hc w hw]⟩
  have : Finite F := Finite.of_surjective _ hs
  have h1 := Nat.card_le_card_of_surjective _ hs
  have h2 : 1 < Nat.card F := Finite.one_lt_card
  simp at h1
  omega

set_option synthInstance.maxHeartbeats 1000000 in
set_option synthInstance.maxSize 4096 in
theorem two_fwd : ∀ b1 b2 b3 b4 : ZMod 2, b1 * b4 - b2 * b3 = 1 →
    ∀ c1 c2 c3 c4 : ZMod 2, c1 * c4 - c2 * c3 = 1 →
    ¬ (b1 = c1 ∧ b2 = c2 ∧ b3 = c3 ∧ b4 = c4) →
    ∀ d1 d2 d3 d4 : ZMod 2, d1 * d4 - d2 * d3 = 1 →
    ¬ (b1 = d1 ∧ b2 = d2 ∧ b3 = d3 ∧ b4 = d4) →
    ¬ (c1 = d1 ∧ c2 = d2 ∧ c3 = d3 ∧ c4 = d4) →
    (b1 + c1 + d1) * (b4 + c4 + d4) - (b2 + c2 + d2) * (b3 + c3 + d3) = 0 := by
  decide +kernel

set_option synthInstance.maxHeartbeats 1000000 in
set_option synthInstance.maxSize 4096 in
theorem two_bwd : ∀ a1 a2 a3 a4 : ZMod 2, a1 * a4 - a2 * a3 = 0 →
    ∃ b1 b2 b3 b4 : ZMod 2, b1 * b4 - b2 * b3 = 1 ∧
    ∃ c1 c2 c3 c4 : ZMod 2, c1 * c4 - c2 * c3 = 1 ∧
    ¬ (b1 = c1 ∧ b2 = c2 ∧ b3 = c3 ∧ b4 = c4) ∧
    (a1 - b1 - c1) * (a4 - b4 - c4) - (a2 - b2 - c2) * (a3 - b3 - c3) = 1 ∧
    ¬ (b1 = a1 - b1 - c1 ∧ b2 = a2 - b2 - c2 ∧ b3 = a3 - b3 - c3 ∧ b4 = a4 - b4 - c4) ∧
    ¬ (c1 = a1 - b1 - c1 ∧ c2 = a2 - b2 - c2 ∧ c3 = a3 - b3 - c3 ∧ c4 = a4 - b4 - c4) := by
  decide +kernel

theorem two_iff_aux : ∀ A : Matrix (Fin 2) (Fin 2) (ZMod 2), Good A ↔ A.det = 0 := by
  intro A
  constructor
  · rintro ⟨B, C, D, hB, hC, hD, h1, h2, h3, rfl⟩
    have hne : ∀ X Y : Matrix (Fin 2) (Fin 2) (ZMod 2), X ≠ Y →
        ¬ (X 0 0 = Y 0 0 ∧ X 0 1 = Y 0 1 ∧ X 1 0 = Y 1 0 ∧ X 1 1 = Y 1 1) := by
      rintro X Y h ⟨a, b, c, d⟩
      apply h
      ext i j
      fin_cases i <;> fin_cases j <;> assumption
    rw [det_fin_two] at hB hC hD ⊢
    exact two_fwd _ _ _ _ hB _ _ _ _ hC (hne _ _ h1) _ _ _ _ hD (hne _ _ h2) (hne _ _ h3)
  · intro h
    rw [det_fin_two] at h
    obtain ⟨b1, b2, b3, b4, hb, c1, c2, c3, c4, hc, h1, hd, h2, h3⟩ := two_bwd _ _ _ _ h
    have hne : ∀ x1 x2 x3 x4 y1 y2 y3 y4 : ZMod 2,
        ¬ (x1 = y1 ∧ x2 = y2 ∧ x3 = y3 ∧ x4 = y4) → !![x1, x2; x3, x4] ≠ !![y1, y2; y3, y4] := by
      intro x1 x2 x3 x4 y1 y2 y3 y4 h hh
      have e1 := congrFun (congrFun hh 0) 0
      have e2 := congrFun (congrFun hh 0) 1
      have e3 := congrFun (congrFun hh 1) 0
      have e4 := congrFun (congrFun hh 1) 1
      exact h ⟨e1, e2, e3, e4⟩
    refine ⟨!![b1, b2; b3, b4], !![c1, c2; c3, c4],
      !![A 0 0 - b1 - c1, A 0 1 - b2 - c2; A 1 0 - b3 - c3, A 1 1 - b4 - c4],
      by rw [det_fin_two_of]; exact hb, by rw [det_fin_two_of]; exact hc,
      by rw [det_fin_two_of]; exact hd, hne _ _ _ _ _ _ _ _ h1, hne _ _ _ _ _ _ _ _ h2,
      hne _ _ _ _ _ _ _ _ h3, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp

theorem exists_equiv {F : Type*} [Field F] (h : Nat.card F = 2) : Nonempty (ZMod 2 ≃+* F) := by
  have : Finite F := Nat.finite_of_card_ne_zero (by omega)
  have := Fintype.ofFinite F
  exact ⟨ZMod.ringEquivOfPrime F Nat.prime_two (by rw [← Nat.card_eq_fintype_card, h])⟩

theorem two_iff {F : Type*} [Field F] (h : Nat.card F = 2) (A : Matrix (Fin 2) (Fin 2) F) :
    Good A ↔ A.det = 0 := by
  obtain ⟨e⟩ := exists_equiv h
  have hA : (A.map (e.symm : F →+* ZMod 2)).map (e : ZMod 2 →+* F) = A := by
    ext i j; simp
  have hd : (A.map (e.symm : F →+* ZMod 2)).det = e.symm A.det :=
    (RingHom.map_det (e.symm : F →+* ZMod 2) A).symm
  have h1 := two_iff_aux (A.map (e.symm : F →+* ZMod 2))
  rw [hd, map_eq_zero_iff _ e.symm.injective] at h1
  rw [← h1]
  constructor
  · exact fun hg => hg.map _ e.symm.injective
  · intro hg
    have := hg.map (e : ZMod 2 →+* F) e.injective
    rwa [hA] at this

theorem base_three {F : Type*} [Field F] (h : Nat.card F = 2) (d : Fin 3 → F) :
    Good (diagonal d) := by
  obtain ⟨e⟩ := exists_equiv h
  have := (base_three_aux (e.symm (d 0)) (e.symm (d 1)) (e.symm (d 2))).map
    (e : ZMod 2 →+* F) e.injective
  convert this using 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem good_iff {F : Type*} [Field F] (n : ℕ) (A : Matrix (Fin n) (Fin n) F) :
    (∃ B C D : Matrix.SpecialLinearGroup (Fin n) F, B ≠ C ∧ B ≠ D ∧ C ≠ D ∧
        A = (B : Matrix (Fin n) (Fin n) F) + (C : Matrix (Fin n) (Fin n) F)
          + (D : Matrix (Fin n) (Fin n) F)) ↔ Good A := by
  constructor
  · rintro ⟨B, C, D, h1, h2, h3, h⟩
    exact ⟨B, C, D, B.2, C.2, D.2, fun h => h1 (Subtype.ext h), fun h => h2 (Subtype.ext h),
      fun h => h3 (Subtype.ext h), h⟩
  · rintro ⟨B, C, D, hB, hC, hD, h1, h2, h3, h⟩
    exact ⟨⟨B, hB⟩, ⟨C, hC⟩, ⟨D, hD⟩, fun h => h1 (congrArg Subtype.val h),
      fun h => h2 (congrArg Subtype.val h), fun h => h3 (congrArg Subtype.val h), h⟩

theorem final {F : Type*} [Field F] (n : ℕ) (A : Matrix (Fin n) (Fin n) F) :
    (¬ ∃ B C D : Matrix.SpecialLinearGroup (Fin n) F, B ≠ C ∧ B ≠ D ∧ C ≠ D ∧
        A = (B : Matrix (Fin n) (Fin n) F) + (C : Matrix (Fin n) (Fin n) F)
          + (D : Matrix (Fin n) (Fin n) F)) ↔
      (n ≤ 1 ∨ (n = 2 ∧ Nat.card F = 2 ∧ A.det ≠ 0)) := by
  rw [good_iff]
  constructor
  · intro hng
    by_contra hc
    push Not at hc
    obtain ⟨hn, hc⟩ := hc
    apply hng
    by_cases h2 : Nat.card F = 2
    · by_cases hn2 : n = 2
      · subst hn2
        exact (two_iff h2 A).2 (hc rfl h2)
      · exact good_of_diag (diag_from 2 (base_three h2) n (by omega)) A
    · exact good_of_diag (diag_from 1 (base_two (exists_third h2)) n (by omega)) A
  · rintro (hn | ⟨rfl, h2, hA⟩)
    · rintro ⟨B, C, D, hB, hC, -, h1, -⟩
      apply h1
      interval_cases n
      · exact Subsingleton.elim _ _
      · rw [det_fin_one] at hB hC
        ext i j
        rw [Subsingleton.elim i 0, Subsingleton.elim j 0, hB, hC]
    · rw [two_iff h2 A]; exact hA

end OMA.P_mo_238012_c2

theorem OMA.solution : type_of% @OMA.S_mo_238012_c2.main := by
  intro F _ n A
  exact OMA.P_mo_238012_c2.final n A
