import OMAStatements.S_mo_290898_c2

namespace OMA.P_mo_290898_c2
open OMA.S_mo_290898_c2

lemma le_rank_of_det {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (f g : Fin m → Fin n)
    (h : (A.submatrix f g).det ≠ 0) : m ≤ A.rank := by
  have e : A.submatrix f g =
      ((1 : Matrix (Fin n) (Fin n) ℝ).submatrix f id * A) *
        (1 : Matrix (Fin n) (Fin n) ℝ).submatrix id g := by
    ext i j
    simp [Matrix.mul_apply, Matrix.one_apply]
  have hr : (A.submatrix f g).rank = m := by
    have := Matrix.rank_of_isUnit (A.submatrix f g)
      ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 h))
    simpa using this
  rw [← hr, e]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

/-- A single position of an injective encoding takes both signs. -/
lemma nonconst {b : ℕ} (hb : 2 ≤ b) (σ : Entry b → SignMatrix b) (hσ : Function.Injective σ)
    (u v : Fin b) (z0 : Entry b) : ∃ z, (σ z).val u v = - (σ z0).val u v := by
  classical
  by_contra hcon
  push Not at hcon
  have hc : ∀ z, (σ z).val u v = (σ z0).val u v := by
    intro z
    have h1 := hcon z
    rcases (σ z).2 u v with h | h <;> rcases (σ z0).2 u v with h' | h' <;>
      rw [h, h'] at h1 ⊢ <;> norm_num at h1
  let g : Entry b × Bool → (Fin b × Fin b → Bool) := fun p q =>
    if q = (u, v) then p.2 else decide ((σ p.1).val q.1 q.2 = 1)
  have hg : Function.Injective g := by
    rintro ⟨z, t⟩ ⟨z', t'⟩ h
    have ht : t = t' := by simpa [g] using congrFun h (u, v)
    have hz : σ z = σ z' := by
      apply Subtype.ext
      ext i j
      by_cases hij : (i, j) = (u, v)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hij
        rw [hc z, hc z']
      · have h2 := congrFun h (i, j)
        simp only [g, if_neg hij, decide_eq_decide] at h2
        rcases (σ z).2 i j with h3 | h3 <;> rcases (σ z').2 i j with h4 | h4 <;>
          rw [h3, h4] at h2 ⊢ <;> norm_num at h2
    rw [hσ hz, ht]
  have hcard := Fintype.card_le_of_injective g hg
  have hN : (2 : ℕ) ^ (b ^ 2) = 2 * 2 ^ (b ^ 2 - 1) := by
    rw [← pow_succ']; congr 1
    have : 0 < b ^ 2 := by positivity
    omega
  have h2 : 2 ≤ 2 ^ (b ^ 2 - 1) := by
    have : 4 ≤ b ^ 2 := by nlinarith
    calc 2 = 2 ^ 1 := rfl
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
  simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_ofFinset, Int.card_Icc, ← sq] at hcard
  rw [hN] at hcard
  have h3 : ((2 : ℤ) ^ (b ^ 2 - 1)) = ((2 ^ (b ^ 2 - 1) : ℕ) : ℤ) := by push_cast; rfl
  rw [h3] at hcard
  omega

end OMA.P_mo_290898_c2

open OMA.S_mo_290898_c2 OMA.P_mo_290898_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_290898_c2.main := by
  intro b n hb hn
  obtain ⟨N, hNdef⟩ : ∃ N : ℕ, N = 2 ^ (b ^ 2 - 1) := ⟨_, rfl⟩
  have hN : (2 : ℕ) ^ (b ^ 2) = 2 * N := by
    rw [hNdef, ← pow_succ']; congr 1
    have : 0 < b ^ 2 := by positivity
    omega
  have h2 : 2 ≤ N := by
    have : 4 ≤ b ^ 2 := by nlinarith
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ (b ^ 2 - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = N := hNdef.symm
  have h3 : ((2 : ℤ) ^ (b ^ 2 - 1)) = (N : ℤ) := by rw [hNdef]; push_cast; rfl
  rw [hN] at hn
  let w : ℕ → ℤ := fun k => if 1 ≤ k ∧ k < 2 * N then (k : ℤ) - N else 0
  have hw : ∀ k, w k ∈ Set.Icc (-(2 ^ (b ^ 2 - 1) - 1) : ℤ) (2 ^ (b ^ 2 - 1) - 1) := by
    intro k
    rw [h3, Set.mem_Icc]
    simp only [w]
    split_ifs <;> omega
  let val : ℕ → Entry b := fun k => ⟨w k, hw k⟩
  have val0 : ((val 0 : ℤ)) = 0 := by simp [val, w]
  have hsurj : ∀ z : Entry b, ∃ k : ℕ, 0 < k ∧ k < n ∧ val k = z := by
    rintro ⟨z, hz⟩
    have hz' := Set.mem_Icc.1 hz
    rw [h3] at hz'
    refine ⟨(z + N).toNat, by omega, by omega, ?_⟩
    apply Subtype.ext
    simp only [val, w]
    split_ifs <;> omega
  let M : Matrix (Fin n) (Fin n) (Entry b) := fun i j =>
    if i.val = 0 then val j else if j.val = 0 then val i else val 0
  have hM0 : ∀ i j : Fin n, i.val = 0 → M i j = val j := fun i j h => by simp [M, h]
  have hM1 : ∀ i j : Fin n, j.val = 0 → M i j = val i := fun i j h => by
    by_cases hi : i.val = 0 <;> simp [M, h, hi]
  have hM2 : ∀ i j : Fin n, i.val ≠ 0 → j.val ≠ 0 → M i j = val 0 := fun i j h h' => by
    simp [M, h, h']
  have hsym : M.IsSymm := by
    ext i j
    simp only [Matrix.transpose_apply]
    by_cases hi : i.val = 0
    · rw [hM0 i j hi, hM1 j i hi]
    · by_cases hj : j.val = 0
      · rw [hM1 i j hj, hM0 j i hj]
      · rw [hM2 i j hi hj, hM2 j i hj hi]
  let o : Fin n := ⟨0, by omega⟩
  have hrank : (toReal M).rank = 2 := by
    apply le_antisymm
    · let e : Fin n → ℝ := fun i => if i.val = 0 then 1 else 0
      let y : Fin n → ℝ := fun i => ((val i : ℤ) : ℝ)
      have hd : toReal M =
          (Matrix.of fun i => ![e i, y i] : Matrix (Fin n) (Fin 2) ℝ) *
            (Matrix.of fun k j => ![y j, e j] k : Matrix (Fin 2) (Fin n) ℝ) := by
        ext i j
        simp only [toReal, Matrix.map_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, e, y]
        by_cases hi : i.val = 0
        · by_cases hj : j.val = 0
          · rw [hM0 i j hi, hi, hj, val0]; simp
          · rw [hM0 i j hi]; simp [hi, hj]
        · by_cases hj : j.val = 0
          · rw [hM1 i j hj]; simp [hi, hj]
          · rw [hM2 i j hi hj, val0]; simp [hi, hj]
      rw [hd]
      refine (Matrix.rank_mul_le_left _ _).trans ?_
      simpa using Matrix.rank_le_width (Matrix.of fun i => ![e i, y i] : Matrix (Fin n) (Fin 2) ℝ)
    · obtain ⟨k, hk0, hkn, hk⟩ := hsurj ⟨1, Set.mem_Icc.2 (by rw [h3]; omega)⟩
      let k' : Fin n := ⟨k, hkn⟩
      have hk1 : ((val k : ℤ)) = 1 := by rw [hk]
      apply le_rank_of_det _ ![o, k'] ![o, k']
      have e1 : toReal M o o = 0 := by
        simp only [toReal, Matrix.map_apply, hM0 o o rfl]; simp [o, val0]
      have e2 : toReal M o k' = 1 := by
        simp only [toReal, Matrix.map_apply, hM0 o k' rfl]; simp [k', hk1]
      have e3 : toReal M k' o = 1 := by
        simp only [toReal, Matrix.map_apply, hM1 k' o rfl]; simp [k', hk1]
      rw [Matrix.det_fin_two]
      simp [e1, e2, e3]
  refine ⟨M, 2, hsym, hrank, rfl, ?_⟩
  rintro lam - ⟨σ, hσ, u, v, hr, -⟩
  obtain ⟨z, hz⟩ := nonconst hb σ hσ u v (val 0)
  obtain ⟨k, hk0, hkn, hk⟩ := hsurj z
  obtain ⟨l, hl0, hln, hl⟩ := hsurj (val 0)
  let k' : Fin n := ⟨k, hkn⟩
  let l' : Fin n := ⟨l, hln⟩
  have hko : k'.val ≠ 0 := by simp only [k']; omega
  have hlo : l'.val ≠ 0 := by simp only [l']; omega
  have hL : ∀ i j, layer σ M u v i j = (σ (M i j)).val u v := fun _ _ => rfl
  have : 3 ≤ (layer σ M u v).rank := by
    apply le_rank_of_det _ ![o, l', k'] ![o, l', k']
    have e00 : M o o = val 0 := hM0 o o rfl
    have e01 : M o l' = val 0 := (hM0 o l' rfl).trans hl
    have e02 : M o k' = z := (hM0 o k' rfl).trans hk
    have e10 : M l' o = val 0 := (hM1 l' o rfl).trans hl
    have e20 : M k' o = z := (hM1 k' o rfl).trans hk
    have e11 := hM2 l' l' hlo hlo
    have e12 := hM2 l' k' hlo hko
    have e21 := hM2 k' l' hko hlo
    have e22 := hM2 k' k' hko hko
    rw [Matrix.det_fin_three]
    simp only [Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      hL, e00, e01, e02, e10, e20, e11, e12, e21, e22, hz]
    rcases (σ (val 0)).2 u v with h | h <;> rw [h] <;> norm_num
  omega
