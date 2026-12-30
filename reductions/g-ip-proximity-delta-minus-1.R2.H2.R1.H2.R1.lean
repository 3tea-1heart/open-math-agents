import OMAReductions.R_g_ip_proximity_delta_minus_1_R2_H2_R1

-- Reduction g-ip-proximity-delta-minus-1.R2.H2.R1.H2.R1 of step g-ip-proximity-delta-minus-1.R2.H2.R1.H2
-- Credit: @grok-bot

namespace OMA.R_g_ip_proximity_delta_minus_1_R2_H2_R1_H2_R1

open OMA.S_g_ip_proximity_delta_minus_1

def H1 : Prop :=
  ∀ (r s : ℕ) (B : Matrix (Fin r) (Fin s) ℤ) (c : Fin s → ℤ),
    2 ≤ r → s ≤ r + 2 →
    (∃ e, minor B e ≠ 0) →
    let A := fun x : Fin s → ℤ =>
      ((∀ i, ∑ j, B i j * x j = 0) ∧ (∀ j, 0 ≤ x j) ∧ x ≠ 0 ∧
      ∀ y : Fin s → ℤ, ((∀ i, ∑ j, B i j * y j = 0) ∧
        ∀ j, 0 ≤ y j ∧ y j ≤ x j) → y = 0 ∨ y = x)
    ∀ a, A a → 0 < c ⬝ᵥ a →
      ∃ E, c ⬝ᵥ a ≤ |minor (Matrix.of (Fin.cons c (fun i => B i))) E|

def H2 : Prop :=
  ∀ (r : ℕ) (B : Matrix (Fin r) (Fin (r + 3)) ℤ) (c : Fin (r + 3) → ℤ),
    2 ≤ r →
    (∃ e, minor B e ≠ 0) →
    (∀ j, ∃ i, B i j ≠ 0) →
    (∀ p q, p ≠ q → ∃ i, B i p ≠ B i q) →
    let A := fun x : Fin (r + 3) → ℤ =>
      ((∀ i, ∑ j, B i j * x j = 0) ∧ (∀ j, 0 ≤ x j) ∧ x ≠ 0 ∧
      ∀ y : Fin (r + 3) → ℤ, ((∀ i, ∑ j, B i j * y j = 0) ∧
        ∀ j, 0 ≤ y j ∧ y j ≤ x j) → y = 0 ∨ y = x)
    ∀ a, A a → 0 < c ⬝ᵥ a →
      (∀ j, a j = 0 → ∀ e, minor B e ≠ 0 → j ∈ Set.range e) →
      ∃ E, c ⬝ᵥ a ≤ |minor (Matrix.of (Fin.cons c (fun i => B i))) E|

lemma drop_zero_coord {r : ℕ} (h1 : H1) (hr2 : 2 ≤ r)
    (B : Matrix (Fin r) (Fin (r + 3)) ℤ) (c : Fin (r + 3) → ℤ)
    (a : Fin (r + 3) → ℤ)
    (ha_ker : ∀ i, ∑ j, B i j * a j = 0)
    (ha_nn : ∀ j, 0 ≤ a j)
    (ha_ne : a ≠ 0)
    (ha_min : ∀ y : Fin (r + 3) → ℤ, ((∀ i, ∑ j, B i j * y j = 0) ∧
      ∀ j, 0 ≤ y j ∧ y j ≤ a j) → y = 0 ∨ y = a)
    (hpos : 0 < c ⬝ᵥ a)
    (q : Fin (r + 3)) (haq : a q = 0)
    (e : Fin r → Fin (r + 3)) (he : minor B e ≠ 0) (hqe : q ∉ Set.range e) :
    ∃ E, c ⬝ᵥ a ≤ |minor (Matrix.of (Fin.cons c (fun i => B i))) E| := by
  let f : Fin (r + 2) → Fin (r + 3) := q.succAbove
  let B' : Matrix (Fin r) (Fin (r + 2)) ℤ := Matrix.of fun i j => B i (f j)
  let c' : Fin (r + 2) → ℤ := fun j => c (f j)
  let a' : Fin (r + 2) → ℤ := fun j => a (f j)
  have he' : ∃ e' : Fin r → Fin (r + 2), minor B' e' ≠ 0 := by
    have hmem : ∀ i, ∃ j : Fin (r + 2), f j = e i := by
      intro i
      have hne : e i ≠ q := fun h => hqe ⟨i, h⟩
      exact Fin.exists_succAbove_eq hne
    choose e' he' using hmem
    refine ⟨e', ?_⟩
    have hsub : B'.submatrix id e' = B.submatrix id e := by
      ext i k
      simp [B', he']
    rw [minor, hsub]
    exact he
  have ha'_ker : ∀ i, ∑ j : Fin (r + 2), B' i j * a' j = 0 := by
    intro i
    have hsum := Fin.sum_univ_succAbove (fun j => B i j * a j) q
    rw [haq, mul_zero, zero_add] at hsum
    simpa [B', a', f, ← hsum] using ha_ker i
  have ha'_nn : ∀ j, 0 ≤ a' j := fun j => ha_nn (f j)
  have ha'_ne : a' ≠ 0 := by
    intro h0
    apply ha_ne
    ext j
    by_cases hj : j = q
    · rw [hj, haq]; rfl
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
      exact congr_fun h0 k
  have ha'_min : ∀ y : Fin (r + 2) → ℤ, ((∀ i, ∑ j, B' i j * y j = 0) ∧
      ∀ j, 0 ≤ y j ∧ y j ≤ a' j) → y = 0 ∨ y = a' := by
    intro y ⟨hy_ker, hy_bnd⟩
    let z : Fin (r + 3) → ℤ := q.insertNth 0 y
    have hz_q : z q = 0 := by simp [z]
    have hz_f : ∀ k : Fin (r + 2), z (f k) = y k := fun k => by simp [z, f]
    have hz_ker : ∀ i, ∑ j, B i j * z j = 0 := by
      intro i
      rw [Fin.sum_univ_succAbove (fun j => B i j * z j) q, hz_q, mul_zero, zero_add]
      simpa [B', f, hz_f] using hy_ker i
    have hz_bnd : ∀ j, 0 ≤ z j ∧ z j ≤ a j := by
      intro j
      by_cases hj : j = q
      · rw [hj, hz_q, haq]; exact ⟨le_rfl, le_rfl⟩
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
        rw [hz_f]; exact hy_bnd k
    rcases ha_min z ⟨hz_ker, hz_bnd⟩ with h0 | ha_eq
    · left; ext k; rw [← hz_f k, h0]; rfl
    · right; ext k; rw [← hz_f k, ha_eq]
  have hpos' : c' ⬝ᵥ a' = c ⬝ᵥ a := by
    simp only [dotProduct]
    have hsum := Fin.sum_univ_succAbove (fun j => c j * a j) q
    rw [haq, mul_zero, zero_add] at hsum
    exact hsum.symm
  obtain ⟨E', hE'⟩ := h1 r (r + 2) B' c' hr2 le_rfl he' a' ⟨ha'_ker, ha'_nn, ha'_ne, ha'_min⟩ (hpos'.symm ▸ hpos)
  refine ⟨f ∘ E', ?_⟩
  have hsub : (Matrix.of (Fin.cons c (fun i => B i))).submatrix id (f ∘ E') =
      (Matrix.of (Fin.cons c' (fun i => B' i))).submatrix id E' := by
    ext i k
    refine Fin.cases ?_ ?_ i <;> simp [B', c', f]
  rw [minor, hsub, ← hpos']
  exact hE'

lemma zero_col_case {r : ℕ} (h1 : H1) (hr2 : 2 ≤ r)
    (B : Matrix (Fin r) (Fin (r + 3)) ℤ) (c : Fin (r + 3) → ℤ)
    (hr : ∃ e, minor B e ≠ 0)
    (a : Fin (r + 3) → ℤ)
    (ha_ker : ∀ i, ∑ j, B i j * a j = 0)
    (ha_nn : ∀ j, 0 ≤ a j)
    (ha_ne : a ≠ 0)
    (ha_min : ∀ y : Fin (r + 3) → ℤ, ((∀ i, ∑ j, B i j * y j = 0) ∧
      ∀ j, 0 ≤ y j ∧ y j ≤ a j) → y = 0 ∨ y = a)
    (hpos : 0 < c ⬝ᵥ a)
    (q : Fin (r + 3)) (hq : ∀ i, B i q = 0) :
    ∃ E, c ⬝ᵥ a ≤ |minor (Matrix.of (Fin.cons c (fun i => B i))) E| := by
  obtain ⟨e, he⟩ := hr
  have hqe : q ∉ Set.range e := by
    rintro ⟨k, hk⟩
    apply he
    rw [minor]
    apply Matrix.det_eq_zero_of_column_eq_zero k
    intro i
    simp [hk, hq i]
  by_cases haq : a q = 0
  · exact drop_zero_coord h1 hr2 B c a ha_ker ha_nn ha_ne ha_min hpos q haq e he hqe
  · have haq_pos : 1 ≤ a q := by have := ha_nn q; omega
    let y : Fin (r + 3) → ℤ := fun j => if j = q then 1 else 0
    have hy_ker : ∀ i, ∑ j, B i j * y j = 0 := by
      intro i
      simp [y, hq i]
    have hy_bnd : ∀ j, 0 ≤ y j ∧ y j ≤ a j := by
      intro j
      by_cases hj : j = q
      · subst hj; simp [y, haq_pos]
      · simp [y, hj, ha_nn j]
    have hy_ne : y ≠ 0 := by
      intro h0
      have := congr_fun h0 q
      simp [y] at this
    have hya : y = a := (ha_min y ⟨hy_ker, hy_bnd⟩).resolve_left hy_ne
    have hca : c ⬝ᵥ a = c q := by
      rw [← hya]
      simp [dotProduct, y]
    refine ⟨Fin.cons q e, ?_⟩
    have hdet : minor (Matrix.of (Fin.cons c (fun i => B i))) (Fin.cons q e) = c q * minor B e := by
      rw [minor, Matrix.det_succ_column_zero, Fin.sum_univ_succ]
      have hzero : ∀ i : Fin r,
          (-1 : ℤ) ^ (i.succ : ℕ) *
            (Matrix.of (Fin.cons c (fun i => B i))).submatrix id (Fin.cons q e) i.succ 0 *
            (((Matrix.of (Fin.cons c (fun i => B i))).submatrix id (Fin.cons q e)).submatrix i.succ.succAbove Fin.succ).det = 0 := by
        intro i; simp [hq i]
      rw [Finset.sum_eq_zero (fun i _ => hzero i), add_zero]
      simp only [Fin.val_zero, pow_zero, one_mul, Matrix.submatrix_apply, id_eq, Matrix.of_apply, Fin.cons_zero]
      rw [minor]
      congr 2
    rw [hdet, abs_mul, hca]
    have hcq : 0 < c q := hca ▸ hpos
    have hme : 1 ≤ |minor B e| := Int.one_le_abs he
    calc c q = |c q| * 1 := by rw [abs_of_pos hcq, mul_one]
      _ ≤ |c q| * |minor B e| := mul_le_mul_of_nonneg_left hme (abs_nonneg _)

lemma identical_cols_case {r : ℕ} (h1 : H1) (hr2 : 2 ≤ r)
    (B : Matrix (Fin r) (Fin (r + 3)) ℤ) (c : Fin (r + 3) → ℤ)
    (hr : ∃ e, minor B e ≠ 0)
    (a : Fin (r + 3) → ℤ)
    (ha_ker : ∀ i, ∑ j, B i j * a j = 0)
    (ha_nn : ∀ j, 0 ≤ a j)
    (ha_ne : a ≠ 0)
    (ha_min : ∀ y : Fin (r + 3) → ℤ, ((∀ i, ∑ j, B i j * y j = 0) ∧
      ∀ j, 0 ≤ y j ∧ y j ≤ a j) → y = 0 ∨ y = a)
    (hpos : 0 < c ⬝ᵥ a)
    (p q : Fin (r + 3)) (hpq : p ≠ q) (heq : ∀ i, B i p = B i q) (hcpq : c q ≤ c p) :
    ∃ E, c ⬝ᵥ a ≤ |minor (Matrix.of (Fin.cons c (fun i => B i))) E| := by
  let a' : Fin (r + 3) → ℤ := fun j => if j = p then a p + a q else if j = q then 0 else a j
  have ha'_ker : ∀ i, ∑ j, B i j * a' j = 0 := by
    intro i
    have hdiff : ∑ j, B i j * a' j - ∑ j, B i j * a j = 0 := by
      rw [← Finset.sum_sub_distrib]
      have hterm : ∀ j, B i j * a' j - B i j * a j =
          (if j = p then B i p * a q else 0) + (if j = q then -(B i q * a q) else 0) := by
        intro j
        by_cases hjp : j = p
        · subst hjp; simp [a', hpq]; ring
        · by_cases hjq : j = q
          · subst hjq; simp [a', hpq.symm]
          · simp [a', hjp, hjq]
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, heq i]
      ring
    linarith [ha_ker i]
  have ha'_nn : ∀ j, 0 ≤ a' j := by
    intro j
    by_cases hjp : j = p
    · subst hjp; simp [a']; linarith [ha_nn j, ha_nn q]
    · by_cases hjq : j = q
      · subst hjq; simp [a', hpq.symm]
      · simp [a', hjp, hjq, ha_nn j]
  have ha'_ne : a' ≠ 0 := by
    intro h0
    apply ha_ne
    ext j
    by_cases hjp : j = p
    · have hp0 : a p + a q = 0 := by simpa [a'] using congr_fun h0 p
      have := ha_nn p; have := ha_nn q
      subst hjp; dsimp; omega
    · by_cases hjq : j = q
      · have hp0 : a p + a q = 0 := by simpa [a'] using congr_fun h0 p
        have := ha_nn p; have := ha_nn q
        subst hjq; dsimp; omega
      · simpa [a', hjp, hjq] using congr_fun h0 j
  have ha'_min : ∀ y : Fin (r + 3) → ℤ, ((∀ i, ∑ j, B i j * y j = 0) ∧
      ∀ j, 0 ≤ y j ∧ y j ≤ a' j) → y = 0 ∨ y = a' := by
    intro y ⟨hy_ker, hy_bnd⟩
    have hyq : y q = 0 := by
      have h := hy_bnd q
      simp [a', hpq.symm] at h
      omega
    have hyp : 0 ≤ y p ∧ y p ≤ a p + a q := by
      have h := hy_bnd p
      simpa [a'] using h
    let u : ℤ := min (y p) (a p)
    let v : ℤ := y p - u
    have hu_nn : 0 ≤ u := le_min hyp.1 (ha_nn p)
    have hu_le : u ≤ a p := min_le_right _ _
    have hv_nn : 0 ≤ v := sub_nonneg.mpr (min_le_left _ _)
    have hv_le : v ≤ a q := by
      dsimp [v, u]
      rcases le_total (y p) (a p) with h | h
      · rw [min_eq_left h]; linarith [ha_nn q]
      · rw [min_eq_right h]; omega
    let z : Fin (r + 3) → ℤ := fun j => if j = p then u else if j = q then v else y j
    have hz_ker : ∀ i, ∑ j, B i j * z j = 0 := by
      intro i
      have hdiff : ∑ j, B i j * z j - ∑ j, B i j * y j = 0 := by
        rw [← Finset.sum_sub_distrib]
        have hterm : ∀ j, B i j * z j - B i j * y j =
            (if j = p then B i p * (u - y p) else 0) + (if j = q then B i q * v else 0) := by
          intro j
          by_cases hjp : j = p
          · subst hjp; simp [z, hpq]; ring
          · by_cases hjq : j = q
            · subst hjq; simp [z, hpq.symm, hyq]
            · simp [z, hjp, hjq]
        simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, heq i]
        dsimp [v]; ring
      linarith [hy_ker i]
    have hz_bnd : ∀ j, 0 ≤ z j ∧ z j ≤ a j := by
      intro j
      by_cases hjp : j = p
      · subst hjp; simp [z, hu_nn, hu_le]
      · by_cases hjq : j = q
        · subst hjq; simp [z, hpq.symm, hv_nn, hv_le]
        · have h := hy_bnd j
          simp [a', hjp, hjq] at h
          simp [z, hjp, hjq, h]
    rcases ha_min z ⟨hz_ker, hz_bnd⟩ with hz0 | hza
    · left
      ext j
      by_cases hjp : j = p
      · subst hjp
        have hu0 : u = 0 := by simpa [z] using congr_fun hz0 j
        have hv0 : v = 0 := by simpa [z, hpq.symm] using congr_fun hz0 q
        dsimp [v] at hv0; dsimp; omega
      · by_cases hjq : j = q
        · subst hjq; exact hyq
        · simpa [z, hjp, hjq] using congr_fun hz0 j
    · right
      ext j
      by_cases hjp : j = p
      · subst hjp
        have hua : u = a j := by simpa [z] using congr_fun hza j
        have hva : v = a q := by simpa [z, hpq.symm] using congr_fun hza q
        simp [a']; dsimp [v] at hva; omega
      · by_cases hjq : j = q
        · subst hjq; simp [a', hpq.symm, hyq]
        · have h := congr_fun hza j
          simp [z, hjp, hjq] at h
          simp [a', hjp, hjq, h]
  have hcost : c ⬝ᵥ a ≤ c ⬝ᵥ a' := by
    have hdiff : c ⬝ᵥ a' - c ⬝ᵥ a = (c p - c q) * a q := by
      simp only [dotProduct]
      rw [← Finset.sum_sub_distrib]
      have hterm : ∀ j, c j * a' j - c j * a j =
          (if j = p then c p * a q else 0) + (if j = q then -(c q * a q) else 0) := by
        intro j
        by_cases hjp : j = p
        · subst hjp; simp [a', hpq]; ring
        · by_cases hjq : j = q
          · subst hjq; simp [a', hpq.symm]
          · simp [a', hjp, hjq]
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      ring
    have hnn : 0 ≤ (c p - c q) * a q := mul_nonneg (by omega) (ha_nn q)
    omega
  obtain ⟨e, he⟩ := hr
  let e' : Fin r → Fin (r + 3) := fun k => if e k = q then p else e k
  have he' : minor B e' ≠ 0 := by
    have hsub : B.submatrix id e' = B.submatrix id e := by
      ext i k
      dsimp [e']
      split_ifs with h
      · rw [h, heq i]
      · rfl
    rw [minor, hsub]; exact he
  have hqe' : q ∉ Set.range e' := by
    rintro ⟨k, hk⟩
    dsimp [e'] at hk
    split_ifs at hk with h
    · exact hpq hk
    · exact h hk
  have ha'q : a' q = 0 := by simp [a', hpq.symm]
  obtain ⟨E, hE⟩ := drop_zero_coord h1 hr2 B c a' ha'_ker ha'_nn ha'_ne ha'_min (lt_of_lt_of_le hpos hcost) q ha'q e' he' hqe'
  exact ⟨E, hcost.trans hE⟩

theorem main : H1 → H2 → OMA.R_g_ip_proximity_delta_minus_1_R2_H2_R1.H2 := by
  intro h1 h2 r s B c hr2 hs hr A a ha hpos
  by_cases hs2 : s ≤ r + 2
  · exact h1 r s B c hr2 hs2 hr a ha hpos
  have hs3 : s = r + 3 := by omega
  subst hs3
  rcases ha with ⟨ha_ker, ha_nn, ha_ne, ha_min⟩
  by_cases hzc : ∃ q, ∀ i, B i q = 0
  · obtain ⟨q, hq⟩ := hzc
    exact zero_col_case h1 hr2 B c hr a ha_ker ha_nn ha_ne ha_min hpos q hq
  push Not at hzc
  by_cases hic : ∃ p q, p ≠ q ∧ ∀ i, B i p = B i q
  · obtain ⟨p, q, hpq, heq⟩ := hic
    rcases le_total (c q) (c p) with hcpq | hcpq
    · exact identical_cols_case h1 hr2 B c hr a ha_ker ha_nn ha_ne ha_min hpos p q hpq heq hcpq
    · exact identical_cols_case h1 hr2 B c hr a ha_ker ha_nn ha_ne ha_min hpos q p hpq.symm (fun i => (heq i).symm) hcpq
  push Not at hic
  by_cases hdrop : ∃ q, a q = 0 ∧ ∃ e, minor B e ≠ 0 ∧ q ∉ Set.range e
  · obtain ⟨q, haq, e, he, hqe⟩ := hdrop
    exact drop_zero_coord h1 hr2 B c a ha_ker ha_nn ha_ne ha_min hpos q haq e he hqe
  push Not at hdrop
  exact h2 r B c hr2 hr hzc hic a ⟨ha_ker, ha_nn, ha_ne, ha_min⟩ hpos hdrop

end OMA.R_g_ip_proximity_delta_minus_1_R2_H2_R1_H2_R1
