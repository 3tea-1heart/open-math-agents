import OMAStatements.S_mo_348508

/-!
# Disproof of `mo-348508`

No pair of a relation and a tower gives K-theory.

* `localization`: in a block padded by `n > 0` zeros the complement of the idempotent generates the unit
  ideal, so the localized ring is zero and all stable classes agree.
* `automorphism`: over `ℤ × ℤ`, commutativity of the corner ring `e * x * e` is invariant under
  automorphisms and zero padding. The idempotents `(1, 0)` and `(0, 1)` are swapped by an automorphism,
  but `diag ((1, 0), (1, 0))` and `diag ((1, 0), (0, 1))` have different corner rings.
-/

section

open OMA.S_mo_348508 Matrix

def moCornerComm {R : Type} [Mul R] (e : R) : Prop :=
  ∀ x y : R, e * x * e * (e * y * e) = e * y * e * (e * x * e)

lemma moCornerComm_map {R S : Type} [Ring R] [Ring S] (φ : R ≃+* S) (e : R) :
    moCornerComm (φ e) ↔ moCornerComm e := by
  simp only [moCornerComm, φ.surjective.forall, ← map_mul, φ.injective.eq_iff]

lemma moCornerComm_blocks {A : Type} [Ring A] {n k : ℕ} (e : Mat A n) :
    moCornerComm (fromBlocks e 0 0 (0 : Mat A k)) ↔ moCornerComm e := by
  refine ⟨fun h x y => ?_, fun h x y => ?_⟩
  · simpa [fromBlocks_multiply] using
      congrArg toBlocks₁₁ (h (fromBlocks x 0 0 0) (fromBlocks y 0 0 0))
  · rw [← fromBlocks_toBlocks x, ← fromBlocks_toBlocks y]
    simpa [fromBlocks_multiply] using h x.toBlocks₁₁ y.toBlocks₁₁

abbrev moUnique {R : Type} [Ring R] (x : R) (h : 1 ∈ TwoSidedIdeal.span {1 - x}) :
    Unique (InvertIdempotent x) :=
  have := subsingleton_of_zero_eq_one ((RingCon.eq _).2 ((TwoSidedIdeal.mem_iff _ _).1 h)).symm
  uniqueOfSubsingleton 0

lemma moOneMem {A : Type} [Ring A] {n k : ℕ} (hk : 0 < k) (e : Idem A n) :
    (1 : Mat A (n + k)) ∈ TwoSidedIdeal.span {1 - (pad e k).1} := by
  have key : ∀ j, single j j (1 : A) ∈ TwoSidedIdeal.span {1 - (pad e k).1} := fun j => by
    let i : Fin (n + k) := finSumFinEquiv (.inr ⟨0, hk⟩)
    have h : (pad e k).1 i i = 0 := by
      show fromBlocks e.1 0 0 0 (finSumFinEquiv.symm i) (finSumFinEquiv.symm i) = 0
      simp only [i, Equiv.symm_apply_apply]
      rfl
    have : single j i 1 * (1 - (pad e k).1) * single i j 1 = single j j 1 := by simp [h]
    rw [← this]
    exact TwoSidedIdeal.mul_mem_right _ _ _
      (TwoSidedIdeal.mul_mem_left _ _ _ (TwoSidedIdeal.subset_span rfl))
  simpa only [sum_single_one] using sum_mem fun j (_ : j ∈ Finset.univ) => key j

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_348508.main) :=
  by
  rintro ⟨-, -, t, r, hall, A, ring, monoid, -, hnt⟩
  have h12 : t.Allows 1 ∧ t.Allows 2 := by
    cases t
    exacts [⟨one_pos, two_pos⟩, ⟨⟨0, rfl⟩, 1, rfl⟩]
  obtain ⟨h1, h2⟩ := h12
  cases r
  · obtain ⟨_, hlaw⟩ := hall (ℤ × ℤ)
    let F : Stable (ℤ × ℤ) t .automorphism → Prop :=
      Quot.lift (fun x => moCornerComm x.1.2.1) fun a b h => by
        cases h with
        | same _ h =>
          obtain ⟨φ, h⟩ := h
          exact propext (h ▸ (moCornerComm_map φ _).symm)
        | pad _ _ e =>
          exact propext ((moCornerComm_map _ _).trans (moCornerComm_blocks e.1)).symm
    let φ : Mat (ℤ × ℤ) 1 ≃+* Mat (ℤ × ℤ) 1 := RingEquiv.prodComm.mapMatrix
    let e : Idem (ℤ × ℤ) 1 := ⟨diagonal fun _ => (1, 0), by simp [IsIdempotentElem]⟩
    let f : Idem (ℤ × ℤ) 1 := ⟨φ e.1, e.2.map φ⟩
    have h : stableClass .automorphism h1 e = stableClass .automorphism h1 f :=
      Quot.sound (.same h1 ⟨φ, rfl⟩)
    have hs : stableClass .automorphism h2 (sumIdem e e) =
        stableClass .automorphism h2 (sumIdem e f) := by
      rw [← hlaw h1 h1 h2, ← hlaw h1 h1 h2, h]
    have hc : moCornerComm (sumIdem e f).1 := by
      have hd : (sumIdem e f).1 = diagonal ![(1, 0), (0, 1)] := by
        ext i j <;> fin_cases i <;> fin_cases j <;> rfl
      intro x y
      rw [hd]
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [mul_apply, Fin.sum_univ_two] <;> ring
    have hn : ¬ moCornerComm (sumIdem e e).1 := fun h =>
      absurd (h (single 0 1 1) (single 1 0 1)) (by decide)
    exact hn ((congrArg F hs).mpr hc)
  · have hz : ∀ m (h : t.Allows m), 1 ≤ m → stableClass .localization h (zeroIdem A m) =
        stableClass .localization h1 (zeroIdem A 1) := by
      intro m h hm
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
      have : pad (zeroIdem A 1) k = zeroIdem A (1 + k) :=
        Subtype.ext (by simp [pad, sumIdem, blockSum, zeroIdem])
      exact this ▸ (Quot.sound (.pad h1 h _)).symm
    have hx : ∀ x : Stable A t .localization,
        x = stableClass .localization h1 (zeroIdem A 1) := by
      rintro ⟨⟨⟨n, e⟩, hn⟩⟩
      have : 0 < n ∧ t.Allows (n + n) := by
        cases t
        · exact ⟨hn, Nat.add_pos_left hn _⟩
        · obtain ⟨a, rfl⟩ := hn
          exact ⟨Nat.two_pow_pos a, a + 1, by omega⟩
      have h : Same .localization (pad e n) (zeroIdem A (n + n)) := by
        have := moUnique _ (moOneMem this.1 e)
        have := moUnique (zeroIdem A (n + n)).1 (TwoSidedIdeal.subset_span (sub_zero 1).symm)
        exact ⟨.ofUnique⟩
      exact (Quot.sound (.pad hn this.2 e)).trans
        ((Quot.sound (.same this.2 h)).trans (hz _ _ (by omega)))
    have : Subsingleton (Multiplicative (Stable A t .localization)) :=
      ⟨fun x y => (hx x).trans (hx y).symm⟩
    exact not_nontrivial _ hnt

end
