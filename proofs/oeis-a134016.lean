import OMAStatements.S_oeis_a134016

open OMA.S_oeis_a134016 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a134016.main := by
  have hrec (k : ℕ) : a (k + 5) = 4 * a (k + 3) + a (k + 1) := by
    simp [a, Fin.sum_univ_four, v, Matrix.mulVec, dotProduct, M, p]; ring
  constructor
  · intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    simpa only [Nat.reduceSubDiff] using hrec k
  · ring_nf
    ext (_ | _ | _ | _ | _ | k) <;>
      simp (disch := omega) [← map_ofNat C, coeff_mul_X_pow', coeff_X_pow, coeff_succ_mul_X,
        coeff_X, Nat.reduceSubDiff] <;> try decide +kernel
    have h := hrec k
    qify at h
    linarith
