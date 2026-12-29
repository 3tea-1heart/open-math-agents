import OMAReductions.R_minc_wang_nonsingular_sign_matrices_per_eq_det_R1_H3_R2_H2_R1_H3_R1

open Finset Matrix

private lemma subset_sum_of_no_gap {α : Type*} [DecidableEq α] :
    ∀ (k : ℕ) (s : Finset α) (w : α → ℕ),
      s.card = k →
      (∀ j ∈ s, w j ≤ 1 + ∑ i ∈ s.filter (fun i => w i < w j), w i) →
      ∀ target : ℕ, target ≤ ∑ i ∈ s, w i →
        ∃ U ⊆ s, ∑ i ∈ U, w i = target := by
  intro k
  induction k with
  | zero =>
    intro s w hk _ target ht
    rw [Finset.card_eq_zero.mp hk] at ht ⊢
    simp at ht
    exact ⟨∅, subset_rfl, by simp [ht]⟩
  | succ k ih =>
    intro s w hk hgap target ht
    have hs : s.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image s w hs
    let s' := s.erase j
    have hs'_card : s'.card = k := by
      rw [Finset.card_erase_of_mem hj, hk]
      rfl
    have hgap' : ∀ x ∈ s', w x ≤ 1 + ∑ i ∈ s'.filter (fun i => w i < w x), w i := by
      intro x hx
      have hxs : x ∈ s := Finset.mem_of_mem_erase hx
      have hfilt : s'.filter (fun i => w i < w x) = s.filter (fun i => w i < w x) := by
        ext i
        simp only [Finset.mem_filter, s', Finset.mem_erase]
        constructor
        · rintro ⟨⟨_, hi⟩, hlt⟩; exact ⟨hi, hlt⟩
        · rintro ⟨hi, hlt⟩
          refine ⟨⟨?_, hi⟩, hlt⟩
          intro hij
          subst hij
          have := hmax x hxs
          omega
      rw [hfilt]
      exact hgap x hxs
    have hsum_split : ∑ i ∈ s, w i = w j + ∑ i ∈ s', w i :=
      (Finset.add_sum_erase s w hj).symm
    have hwj_le : w j ≤ 1 + ∑ i ∈ s', w i := by
      have hsub : s.filter (fun i => w i < w j) ⊆ s' := by
        intro i hi
        obtain ⟨his, hlt⟩ := Finset.mem_filter.mp hi
        exact Finset.mem_erase.mpr ⟨by intro h; subst h; omega, his⟩
      calc w j ≤ 1 + ∑ i ∈ s.filter (fun i => w i < w j), w i := hgap j hj
        _ ≤ 1 + ∑ i ∈ s', w i := Nat.add_le_add_left (Finset.sum_le_sum_of_subset hsub) 1
    by_cases hle : target ≤ ∑ i ∈ s', w i
    · obtain ⟨U, hUs', hUsum⟩ := ih s' w hs'_card hgap' target hle
      exact ⟨U, hUs'.trans (Finset.erase_subset j s), hUsum⟩
    · have hwj_target : w j ≤ target := by omega
      have ht' : target - w j ≤ ∑ i ∈ s', w i := by omega
      obtain ⟨U', hU's', hU'sum⟩ := ih s' w hs'_card hgap' (target - w j) ht'
      have hjU' : j ∉ U' := fun h => (Finset.mem_erase.mp (hU's' h)).1 rfl
      refine ⟨insert j U', Finset.insert_subset hj (hU's'.trans (Finset.erase_subset j s)), ?_⟩
      rw [Finset.sum_insert hjU', hU'sum]
      omega

theorem OMA.solution :
    OMA.R_minc_wang_nonsingular_sign_matrices_per_eq_det_R1_H3_R2_H2_R1_H3_R1.H1 := by
  intro m N t e he hrow0 c hdvd hgap ht hpar
  have hc_nonneg : ∀ j, 0 ≤ c j := by
    intro j
    dsimp [c]
    split_ifs
    · exact abs_nonneg _
    · exact le_rfl
  let w : Fin (m + 1) → ℕ := fun j => (c j / e).toNat
  have hw_eq : ∀ j, (e : ℤ) * (w j : ℤ) = c j := by
    intro j
    have hnn : 0 ≤ c j / e := Int.ediv_nonneg (hc_nonneg j) (le_of_lt he)
    dsimp [w]
    rw [Int.toNat_of_nonneg hnn]
    exact Int.mul_ediv_cancel' (hdvd j)
  have hw_lt_iff : ∀ i j, w i < w j ↔ c i < c j := by
    intro i j
    have hi := hw_eq i
    have hj := hw_eq j
    constructor
    · intro h
      have h' : (w i : ℤ) < (w j : ℤ) := by exact_mod_cast h
      nlinarith
    · intro h
      have h' : (w i : ℤ) < (w j : ℤ) := by nlinarith
      exact_mod_cast h'
  have hw_gap : ∀ j ∈ (Finset.univ : Finset (Fin (m + 1))),
      w j ≤ 1 + ∑ i ∈ Finset.univ.filter (fun i => w i < w j), w i := by
    intro j _
    have hg := hgap j
    have hfilt : Finset.univ.filter (fun i => w i < w j) =
        Finset.univ.filter (fun i => c i < c j) := by
      ext i
      simp [hw_lt_iff]
    rw [hfilt]
    have hsum_cast : e * ((1 + ∑ i ∈ Finset.univ.filter (fun i => c i < c j), w i : ℕ) : ℤ) =
        e + ∑ i ∈ Finset.univ.filter (fun i => c i < c j), c i := by
      push_cast
      rw [mul_add, mul_one, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => hw_eq i
    have hj_cast := hw_eq j
    have hle_z : (w j : ℤ) ≤ ((1 + ∑ i ∈ Finset.univ.filter (fun i => c i < c j), w i : ℕ) : ℤ) := by
      nlinarith
    exact_mod_cast hle_z
  have hsum_c : ∑ j : Fin (m + 1), c j = e * ((∑ j : Fin (m + 1), w j : ℕ) : ℤ) := by
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => (hw_eq j).symm
  have h2e_pos : (0 : ℤ) < 2 * e := by omega
  obtain ⟨q, hq⟩ := hpar
  have ht_abs := abs_le.mp ht
  have hq_nonneg : 0 ≤ q := by nlinarith
  let target : ℕ := q.toNat
  have htarget_eq : (target : ℤ) = q := Int.toNat_of_nonneg hq_nonneg
  have htarget_le : target ≤ ∑ j : Fin (m + 1), w j := by
    have hle_z : (target : ℤ) ≤ ((∑ j : Fin (m + 1), w j : ℕ) : ℤ) := by nlinarith
    exact_mod_cast hle_z
  obtain ⟨U, _, hUsum⟩ := subset_sum_of_no_gap (Finset.univ.card) Finset.univ w rfl hw_gap target htarget_le
  let σ : Fin (m + 1) → ℤ := fun j => if j ∈ U then -1 else 1
  let cof : Fin (m + 1) → ℤ := fun j => (N.submatrix Fin.succ j.succAbove).det
  let sgn : Fin (m + 1) → ℤ := fun j =>
    σ j * (if 0 ≤ (-1 : ℤ) ^ j.val * cof j then 1 else -1)
  let A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ := fun i j =>
    if i = 0 then (if N 0 j = 0 then sgn j else N 0 j) else N i j
  refine ⟨A, ?_, ?_, ?_⟩
  · intro i j hi
    simp [A, hi]
  · intro j
    simp only [A, ↓reduceIte]
    by_cases h0 : N 0 j = 0
    · simp only [h0, ↓reduceIte, sgn, σ]
      split_ifs <;> decide
    · simp only [h0, ↓reduceIte]
      rcases hrow0 j with h | h | h
      · exact (h0 h).elim
      · exact Or.inl h
      · exact Or.inr h
  · rw [Matrix.det_succ_row_zero A, Matrix.det_succ_row_zero N]
    have hsub_eq : ∀ j : Fin (m + 1),
        A.submatrix Fin.succ j.succAbove = N.submatrix Fin.succ j.succAbove := by
      intro j
      ext i k
      change A i.succ (j.succAbove k) = N i.succ (j.succAbove k)
      simp [A, Fin.succ_ne_zero]
    have hterm : ∀ j : Fin (m + 1),
        (-1 : ℤ) ^ (j : ℕ) * A 0 j * (A.submatrix Fin.succ j.succAbove).det -
        (-1 : ℤ) ^ (j : ℕ) * N 0 j * (N.submatrix Fin.succ j.succAbove).det =
        σ j * c j := by
      intro j
      rw [hsub_eq j]
      simp only [A, ↓reduceIte, c]
      by_cases h0 : N 0 j = 0
      · simp only [h0, ↓reduceIte, sgn]
        change (-1 : ℤ) ^ (j : ℕ) * (σ j * (if 0 ≤ (-1 : ℤ) ^ (j : ℕ) * cof j then 1 else -1)) * cof j -
          (-1 : ℤ) ^ (j : ℕ) * 0 * cof j = σ j * |cof j|
        have habs_sign : (-1 : ℤ) ^ (j : ℕ) * (if 0 ≤ (-1 : ℤ) ^ (j : ℕ) * cof j then 1 else -1) * cof j =
            |cof j| := by
          have habs1 : |(-1 : ℤ) ^ (j : ℕ) * cof j| = |cof j| := by
            rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
          rw [← habs1]
          split_ifs with hnn
          · rw [abs_of_nonneg hnn]; ring
          · rw [abs_of_neg (lt_of_not_ge hnn)]; ring
        calc (-1 : ℤ) ^ (j : ℕ) * (σ j * (if 0 ≤ (-1 : ℤ) ^ (j : ℕ) * cof j then 1 else -1)) * cof j -
              (-1 : ℤ) ^ (j : ℕ) * 0 * cof j
            = σ j * ((-1 : ℤ) ^ (j : ℕ) * (if 0 ≤ (-1 : ℤ) ^ (j : ℕ) * cof j then 1 else -1) * cof j) := by ring
          _ = σ j * |cof j| := by rw [habs_sign]
      · simp only [h0, ↓reduceIte]
        ring
    have hdiff : (∑ j : Fin (m + 1), (-1 : ℤ) ^ (j : ℕ) * A 0 j * (A.submatrix Fin.succ j.succAbove).det) -
        (∑ j : Fin (m + 1), (-1 : ℤ) ^ (j : ℕ) * N 0 j * (N.submatrix Fin.succ j.succAbove).det) =
        ∑ j : Fin (m + 1), σ j * c j := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => hterm j
    have hsum_sigma : ∑ j : Fin (m + 1), σ j * c j = t := by
      have hterm2 : ∀ j : Fin (m + 1), σ j * c j = c j - 2 * (if j ∈ U then c j else 0) := by
        intro j
        dsimp [σ]
        split_ifs <;> ring
      calc ∑ j : Fin (m + 1), σ j * c j
          = ∑ j : Fin (m + 1), (c j - 2 * (if j ∈ U then c j else 0)) :=
              Finset.sum_congr rfl fun j _ => hterm2 j
        _ = (∑ j : Fin (m + 1), c j) - 2 * (∑ j : Fin (m + 1), if j ∈ U then c j else 0) := by
              rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
        _ = (∑ j : Fin (m + 1), c j) - 2 * (∑ j ∈ U, c j) := by
              rw [Finset.sum_ite_mem, Finset.univ_inter]
        _ = (∑ j : Fin (m + 1), c j) - 2 * (e * ((∑ j ∈ U, w j : ℕ) : ℤ)) := by
              congr 2
              push_cast
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun j _ => (hw_eq j).symm
        _ = (∑ j : Fin (m + 1), c j) - 2 * (e * q) := by
              rw [hUsum, htarget_eq]
        _ = t := by linarith
    linarith
