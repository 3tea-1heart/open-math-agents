import OMAReductions.R_opg_the_permanent_conjecture_R2_H2_R1

-- Reduction opg-the-permanent-conjecture.R2.H2.R1.H1.R1 of step opg-the-permanent-conjecture.R2.H2.R1.H1
-- Credit: @qixingyiguan

namespace OMA.R_opg_the_permanent_conjecture_R2_H2_R1_H1_R1
open MvPolynomial

private theorem restrict_mem {F E J K : Type} [Field F]
    [Fintype E] [Fintype J] [Fintype K] (A : E → J → F)
    (a : K → J) (ha : Function.Injective a)
    (h : (∏ i, ∑ j, A i j • (X j : MvPolynomial J F)) ∈
      Ideal.span (Set.range fun j : J => (X j : MvPolynomial J F) ^ 3)) :
    (∏ i, ∑ k, A i (a k) • (X k : MvPolynomial K F)) ∈
      Ideal.span (Set.range fun k : K => (X k : MvPolynomial K F) ^ 3) := by
  classical
  let z : J → MvPolynomial K F := Function.extend a X (fun _ => 0)
  have onImage (k : K) : z (a k) = X k := ha.extend_apply _ _ k
  have offImage (j : J) (hj : ¬ ∃ k, a k = j) : z j = 0 :=
    Function.extend_apply' _ _ _ hj
  let φ : MvPolynomial J F →ₐ[F] MvPolynomial K F := aeval z
  let I := Ideal.span (Set.range fun k : K => (X k : MvPolynomial K F) ^ 3)
  have le : Ideal.span (Set.range fun j : J => (X j : MvPolynomial J F) ^ 3) ≤
      Ideal.comap φ.toRingHom I := by
    apply Ideal.span_le.mpr
    rintro _ ⟨j, rfl⟩
    change φ ((X j)^3) ∈ I
    rw [map_pow, show φ (X j) = z j from aeval_X z j]
    by_cases hj : ∃ k, a k = j
    · obtain ⟨k, rfl⟩ := hj
      rw [onImage]
      exact Ideal.subset_span ⟨k, rfl⟩
    · rw [offImage j hj, zero_pow (by decide : 3 ≠ 0)]
      exact I.zero_mem
  have row (i : E) : φ (∑ j, A i j • X j) = ∑ k, A i (a k) • X k := by
    simp only [φ, map_sum, map_smul, aeval_X]
    have hz : ∀ j ∈ (Finset.univ : Finset J), j ∉ Finset.univ.image a →
        A i j • z j = 0 := by
      intro j _ hj
      rw [offImage j (fun ⟨k, hk⟩ => hj (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, hk⟩)),
        smul_zero]
    rw [← Finset.sum_subset (Finset.subset_univ _) hz, Finset.sum_image ha.injOn]
    simp only [onImage]
  have hm : φ (∏ i, ∑ j, A i j • X j) ∈ I := le h
  rw [map_prod] at hm
  simp only [row] at hm
  exact hm

/-- Square column bases with no zero entries. -/
def H1 : Prop :=
  ∀ (F : Type) [Field F] [IsAlgClosed F], CharZero F →
    ∀ (E K : Type) [Fintype E] [Fintype K] (B : E → K → F),
      4 ≤ Fintype.card E → Fintype.card E = Fintype.card K →
      LinearIndependent F (fun k i => B i k) →
      (∀ k, 4 ≤ Nat.card {i // B i k ≠ 0}) →
      (∀ i k, B i k ≠ 0) →
      (∏ i, ∑ k, B i k • (X k : MvPolynomial K F)) ∉
        Ideal.span (Set.range fun k : K => (X k : MvPolynomial K F) ^ 3)

/-- Square column bases with at least one zero entry. -/
def H2 : Prop :=
  ∀ (F : Type) [Field F] [IsAlgClosed F], CharZero F →
    ∀ (E K : Type) [Fintype E] [Fintype K] (B : E → K → F),
      4 ≤ Fintype.card E → Fintype.card E = Fintype.card K →
      LinearIndependent F (fun k i => B i k) →
      (∀ k, 4 ≤ Nat.card {i // B i k ≠ 0}) →
      (∃ i k, B i k = 0) →
      (∏ i, ∑ k, B i k • (X k : MvPolynomial K F)) ∉
        Ideal.span (Set.range fun k : K => (X k : MvPolynomial K F) ^ 3)

theorem main : H1 → H2 → OMA.R_opg_the_permanent_conjecture_R2_H2_R1.H1 := by
  classical
  intro full sparse F _ _ hc E J _ _ A he _ hl hs h
  let M : Matrix E J F := Matrix.of A
  have hr : LinearIndependent F M.row := hl
  obtain ⟨K, a, ha, hspan, hli⟩ := exists_linearIndependent' F M.col
  let _ : Fintype K := Fintype.ofInjective a ha
  have hcard : Fintype.card E = Fintype.card K := by
    rw [← hr.rank_matrix, Matrix.rank_eq_finrank_span_cols, ← hspan]
    exact finrank_span_eq_card hli
  let B : E → K → F := fun i k => A i (a k)
  have cols : LinearIndependent F (fun k i => B i k) := hli
  have hd (k : K) : 4 ≤ Nat.card {i // B i k ≠ 0} := by
    rcases hs (a k) with hz | h4
    · rw [Nat.card_eq_fintype_card] at hz
      have hem := Fintype.card_eq_zero_iff.mp hz
      exact False.elim (cols.ne_zero k (funext fun i =>
        show A i (a k) = 0 from Classical.byContradiction fun hn => hem.false ⟨i, hn⟩))
    · exact h4
  have mem := restrict_mem A a ha h
  by_cases hx : ∃ i k, B i k = 0
  · exact sparse F hc E K B he hcard cols hd hx mem
  · exact full F hc E K B he hcard cols hd (fun i k hk => hx ⟨i,k,hk⟩) mem

end OMA.R_opg_the_permanent_conjecture_R2_H2_R1_H1_R1
