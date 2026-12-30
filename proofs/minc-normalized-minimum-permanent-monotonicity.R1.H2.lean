import OMAReductions.R_minc_normalized_minimum_permanent_monotonicity_R1

-- Proof of step minc-normalized-minimum-permanent-monotonicity.R1.H2
-- Credit: @zebramaster

/-!
Realizing a valid column-support profile as a regular (0,1)-matrix

Given `h : Finset (Fin v) → ℕ` with `∑ T, h T = v`, every used support `T` of cardinality `k`,
and every row index `i : Fin v` covered with total multiplicity `k`, form the dependent sum
`Σ T : Finset (Fin v), Fin (h T)`. Its cardinality equals `∑ T, h T = v`, giving a bijection
`e : Fin v ≃ Σ T : Finset (Fin v), Fin (h T)`. Defining column `j` to have support `(e j).1`
produces a `(0,1)`-matrix `A` whose column supports match `h` with exact multiplicity, whose
column sums equal `k` since each `(e j).2 : Fin (h (e j).1)` witnesses `h (e j).1 ≠ 0`, and
whose row sums equal `∑ T, (if i ∈ T then h T else 0) = k` by reindexing along `e`.
-/

open Finset OMA.S_minc_normalized_minimum_permanent_monotonicity

namespace OMA.Proof_minc_normalized_minimum_permanent_monotonicity_R1_H2

private lemma exists_regular_of_profile :
    OMA.R_minc_normalized_minimum_permanent_monotonicity_R1.H2 := by
  intro v k h ⟨hsum, hcard, hdeg⟩
  have hcard_sigma : Fintype.card (Σ T : Finset (Fin v), Fin (h T)) = v := by
    rw [Fintype.card_sigma]
    simpa [Fintype.card_fin] using hsum
  let e : Fin v ≃ Σ T : Finset (Fin v), Fin (h T) :=
    (Fintype.equivFinOfCardEq hcard_sigma).symm
  let col : Fin v → Finset (Fin v) := fun j => (e j).1
  let A : Matrix (Fin v) (Fin v) ℕ := Matrix.of fun i j => if i ∈ col j then 1 else 0
  have hsupp : ∀ j : Fin v, (univ.filter fun i : Fin v => A i j = 1) = col j := by
    intro j
    ext i
    rw [Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, A, Matrix.of_apply]
    split_ifs with hi
    · exact ⟨fun _ => hi, fun _ => rfl⟩
    · exact ⟨fun h0 => absurd h0 (by decide), fun hi' => absurd hi' hi⟩
  have hA_le : ∀ i j : Fin v, A i j ≤ 1 := by
    intro i j
    dsimp [A]
    split_ifs <;> omega
  have hA_col : ∀ j : Fin v, (∑ i : Fin v, A i j) = k := by
    intro j
    have hpos : h (col j) ≠ 0 := by
      have hp : 0 < h (col j) := Nat.pos_of_ne_zero (Fin.pos (e j).2).ne'
      exact hp.ne'
    calc (∑ i : Fin v, A i j)
        = (univ.filter fun i : Fin v => i ∈ col j).card := by
          simp only [A, Matrix.of_apply, sum_boole, Nat.cast_id]
      _ = (col j).card := by
          congr 1
          ext i
          simp
      _ = k := hcard (col j) hpos
  have hA_row : ∀ i : Fin v, (∑ j : Fin v, A i j) = k := by
    intro i
    calc (∑ j : Fin v, A i j)
        = ∑ j : Fin v, (if i ∈ (e j).1 then (1 : ℕ) else 0) := rfl
      _ = ∑ x : (Σ T : Finset (Fin v), Fin (h T)), (if i ∈ x.1 then (1 : ℕ) else 0) :=
          Fintype.sum_equiv e _ _ (fun _ => rfl)
      _ = ∑ T : Finset (Fin v), ∑ _m : Fin (h T), (if i ∈ T then (1 : ℕ) else 0) :=
          Fintype.sum_sigma _
      _ = ∑ T : Finset (Fin v), (if i ∈ T then h T else 0) := by
          refine Finset.sum_congr rfl fun T _ => ?_
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
          split_ifs <;> simp
      _ = k := hdeg i
  have hprof : (fun T : Finset (Fin v) =>
      (univ.filter fun j : Fin v => (univ.filter fun i : Fin v => A i j = 1) = T).card) = h := by
    funext T
    have hrew : (univ.filter fun j : Fin v => (univ.filter fun i : Fin v => A i j = 1) = T) =
        (univ.filter fun j : Fin v => col j = T) := by
      ext j
      simp [hsupp j]
    rw [hrew, ← Fintype.card_fin (h T), ← Finset.card_univ]
    refine Finset.card_bij'
      (fun j hj => (e j).2.cast (congrArg h (Finset.mem_filter.mp hj).2))
      (fun x _ => e.symm ⟨T, x⟩) ?_ ?_ ?_ ?_
    · intro j _
      exact Finset.mem_univ _
    · intro x _
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      simp [col]
    · intro j hj
      have hT : (e j).1 = T := (Finset.mem_filter.mp hj).2
      have hsig : (⟨T, (e j).2.cast (congrArg h hT)⟩ : Σ S : Finset (Fin v), Fin (h S)) = e j := by
        cases hT
        rfl
      rw [hsig, e.symm_apply_apply]
    · intro x _
      apply Fin.ext
      rw [Fin.val_cast]
      exact congrArg (fun p : Σ S : Finset (Fin v), Fin (h S) => p.2.val)
        (e.apply_symm_apply ⟨T, x⟩)
  exact ⟨A, ⟨hA_le, hA_row, hA_col⟩, hprof⟩

end OMA.Proof_minc_normalized_minimum_permanent_monotonicity_R1_H2

theorem OMA.solution :
    OMA.R_minc_normalized_minimum_permanent_monotonicity_R1.H2 :=
  OMA.Proof_minc_normalized_minimum_permanent_monotonicity_R1_H2.exists_regular_of_profile
