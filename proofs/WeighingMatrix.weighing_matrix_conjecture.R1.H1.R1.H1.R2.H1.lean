import OMAReductions.R_WeighingMatrix_weighing_matrix_conjecture_R1_H1_R1_H1_R2

-- Step WeighingMatrix.weighing_matrix_conjecture.R1.H1.R1.H1.R2.H1: hypothesis H1 of reduction WeighingMatrix.weighing_matrix_conjecture.R1.H1.R1.H1.R2
-- Credit: @benfavre

open Matrix Finset
open scoped BigOperators

section Helpers

private def signTab : Fin 3 → Fin 4 → ℤ
  | 0, 0 => 1 | 0, 1 => 1 | 0, 2 => -1 | 0, 3 => -1
  | 1, 0 => 1 | 1, 1 => -1 | 1, 2 => 1 | 1, 3 => -1
  | 2, 0 => 1 | 2, 1 => -1 | 2, 2 => -1 | 2, 3 => 1

private lemma signTab_pm (i : Fin 3) (c : Fin 4) : signTab i c = 1 ∨ signTab i c = -1 := by
  fin_cases i <;> fin_cases c <;> simp [signTab]

private lemma signTab_col_dot (c₁ c₂ : Fin 4) :
    (∑ i : Fin 3, signTab i c₁ * signTab i c₂) = if c₁ = c₂ then 3 else -1 := by
  fin_cases c₁ <;> fin_cases c₂ <;> decide

private lemma signTab_row_dot (i₁ i₂ : Fin 3) :
    (∑ c : Fin 4, signTab i₁ c * signTab i₂ c) = if i₁ = i₂ then 4 else 0 := by
  fin_cases i₁ <;> fin_cases i₂ <;> decide

end Helpers

theorem OMA.solution : OMA.R_WeighingMatrix_weighing_matrix_conjecture_R1_H1_R1_H1_R2.H1 := by
  intro m hm A hA hAAt hcol
  let N : ℕ := 4 * m
  let M : Matrix (Fin N) (Fin N) ℤ := (N : ℤ) • (1 : Matrix (Fin N) (Fin N) ℤ) - Aᵀ * A
  have hM_symm : ∀ j k : Fin N, M j k = M k j := by
    intro j k
    have hT : Mᵀ = M := by
      dsimp [M]
      rw [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one,
        Matrix.transpose_mul, Matrix.transpose_transpose]
    exact congrFun (congrFun hT k) j
  have hAM : A * M = 0 := by
    dsimp [M]
    rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, ← Matrix.mul_assoc, hAAt,
      Matrix.smul_mul, Matrix.one_mul, sub_self]
  have hMM : M * M = (N : ℤ) • M := by
    dsimp [M]
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
      Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.one_mul]
    have h4 : Aᵀ * A * (Aᵀ * A) = (N : ℤ) • (Aᵀ * A) := by
      calc Aᵀ * A * (Aᵀ * A) = Aᵀ * (A * Aᵀ) * A := by simp [Matrix.mul_assoc]
        _ = Aᵀ * ((N : ℤ) • (1 : Matrix (Fin (4 * m - 3)) (Fin (4 * m - 3)) ℤ)) * A := by rw [hAAt]
        _ = (N : ℤ) • (Aᵀ * A) := by rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
    rw [h4, smul_sub]
    ext j k
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hM_dot : ∀ j k : Fin N, (∑ l : Fin N, M j l * M k l) = (N : ℤ) * M j k := by
    intro j k
    have hjk := congrFun (congrFun hMM j) k
    simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul] at hjk
    have hcongr : (∑ l : Fin N, M j l * M k l) = ∑ l : Fin N, M j l * M l k :=
      Finset.sum_congr rfl fun l _ => by rw [hM_symm k l]
    rw [hcongr, hjk]
  have hM_diag : ∀ j : Fin N, M j j = 3 := by
    intro j
    have hsum : (Aᵀ * A) j j = ((4 * m - 3 : ℕ) : ℤ) := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      have h1 : ∀ i : Fin (4 * m - 3), A i j * A i j = 1 := fun i => by
        rcases hA i j with h | h <;> simp [h]
      simp [h1]
    dsimp [M]
    simp only [Matrix.one_apply_eq, mul_one, hsum]
    omega
  have hM_cs : ∀ j k : Fin N,
      (∑ l : Fin N, (M j k * M j l - 3 * M k l) ^ 2) = 3 * (N : ℤ) * (9 - M j k ^ 2) := by
    intro j k
    have hexp : ∀ l : Fin N, (M j k * M j l - 3 * M k l) ^ 2 =
        M j k ^ 2 * (M j l * M j l) - 6 * M j k * (M j l * M k l) + 9 * (M k l * M k l) := by
      intro l
      ring
    simp_rw [hexp]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum, hM_dot j j, hM_dot j k, hM_dot k k, hM_diag j, hM_diag k]
    ring
  have hM_sq_le : ∀ j k : Fin N, M j k ^ 2 ≤ 9 := by
    intro j k
    have hnn : 0 ≤ ∑ l : Fin N, (M j k * M j l - 3 * M k l) ^ 2 :=
      Finset.sum_nonneg fun l _ => sq_nonneg _
    rw [hM_cs j k] at hnn
    have hNpos : (0 : ℤ) < 3 * (N : ℤ) := by omega
    nlinarith
  have hM_eq_of_three : ∀ j k : Fin N, M j k = 3 → ∀ l : Fin N, M j l = M k l := by
    intro j k hjk l
    have hzero : (∑ r : Fin N, (M j k * M j r - 3 * M k r) ^ 2) = 0 := by
      rw [hM_cs j k, hjk]
      ring
    have hterm : (M j k * M j l - 3 * M k l) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun r _ => sq_nonneg _).mp hzero l (Finset.mem_univ l)
    have hdiff : M j k * M j l - 3 * M k l = 0 := sq_eq_zero_iff.mp hterm
    rw [hjk] at hdiff
    omega
  have hM_mod4 : ∀ j k : Fin N, M j k % 4 = 3 := by
    intro j k
    by_cases hjk : j = k
    · subst hjk
      rw [hM_diag j]
      decide
    · have hmul_id : ∀ i : Fin (4 * m - 3),
          A i j * A i k = A i j + A i k - 1 + (A i j - 1) * (A i k - 1) := by
        intro i
        ring
      have hdiv4 : ∀ i : Fin (4 * m - 3), 4 ∣ (A i j - 1) * (A i k - 1) := by
        intro i
        rcases hA i j with hj | hj <;> rcases hA i k with hk | hk <;> simp [hj, hk]
      have hsum_div4 : 4 ∣ ∑ i : Fin (4 * m - 3), (A i j - 1) * (A i k - 1) :=
        Finset.dvd_sum fun i _ => hdiv4 i
      have hAtA : (Aᵀ * A) j k = (∑ i, A i j) + (∑ i, A i k) - ((4 * m - 3 : ℕ) : ℤ) +
          ∑ i, (A i j - 1) * (A i k - 1) := by
        simp only [Matrix.mul_apply, Matrix.transpose_apply]
        simp_rw [hmul_id]
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib]
        simp
      have hMjk : M j k = -(Aᵀ * A) j k := by
        dsimp [M]
        simp [Matrix.one_apply_ne hjk]
      obtain ⟨q, hq⟩ := hsum_div4
      rw [hMjk, hAtA, hq]
      have h1 := hcol j
      have h2 := hcol k
      omega
  have hM_vals : ∀ j k : Fin N, M j k = 3 ∨ M j k = -1 := by
    intro j k
    have hsq := hM_sq_le j k
    have hmod := hM_mod4 j k
    have hlo : -3 ≤ M j k := by nlinarith
    have hhi : M j k ≤ 3 := by nlinarith
    omega
  let C : Fin N → Finset (Fin N) := fun j => Finset.univ.filter (fun l => M j l = 3)
  have hC_card : ∀ j : Fin N, (C j).card = m := by
    intro j
    have hdot := hM_dot j j
    rw [hM_diag j] at hdot
    have hsq_split : (∑ l : Fin N, M j l * M j l) =
        ∑ l : Fin N, (if M j l = 3 then (9 : ℤ) else 1) := by
      refine Finset.sum_congr rfl fun l _ => ?_
      rcases hM_vals j l with h | h <;> simp [h]
    rw [hsq_split, Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul] at hdot
    have hcompl_card : (Finset.univ.filter (fun l : Fin N => ¬ M j l = 3)).card = N - (C j).card := by
      have heq : Finset.univ.filter (fun l : Fin N => ¬ M j l = 3) = Finset.univ \ C j := by
        ext l
        simp [C]
      rw [heq, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    change ((C j).card : ℤ) * 9 + ((Finset.univ.filter (fun l : Fin N => ¬ M j l = 3)).card : ℤ) * 1 =
      (N : ℤ) * 3 at hdot
    rw [hcompl_card] at hdot
    have hCle : (C j).card ≤ N := by
      simpa using Finset.card_le_univ (C j)
    omega
  have hC_self : ∀ j : Fin N, j ∈ C j := fun j => by
    simp [C, hM_diag j]
  have hC_eq_or_disj : ∀ j k : Fin N, M j k = 3 → C j = C k := by
    intro j k hjk
    ext l
    simp only [C, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hM_eq_of_three j k hjk l]
  have hC_disj : ∀ j k : Fin N, k ∉ C j → Disjoint (C j) (C k) := by
    intro j k hnot
    rw [Finset.disjoint_left]
    intro l hlj hlk
    apply hnot
    simp only [C, Finset.mem_filter, Finset.mem_univ, true_and] at hlj hlk ⊢
    have h1 := hM_eq_of_three j l hlj k
    rw [h1, hM_symm l k]
    exact hlk
  have hN_pos : 0 < N := by omega
  let r0 : Fin N := ⟨0, hN_pos⟩
  have hex1 : ∃ r1 : Fin N, r1 ∉ C r0 := by
    by_contra hall
    push Not at hall
    have hsub : (Finset.univ : Finset (Fin N)) ⊆ C r0 := fun x _ => hall x
    have hle := Finset.card_le_card hsub
    rw [Finset.card_univ, Fintype.card_fin, hC_card r0] at hle
    omega
  obtain ⟨r1, hr1⟩ := hex1
  have hdisj01 : Disjoint (C r0) (C r1) := hC_disj r0 r1 hr1
  have hex2 : ∃ r2 : Fin N, r2 ∉ C r0 ∪ C r1 := by
    by_contra hall
    push Not at hall
    have hsub : (Finset.univ : Finset (Fin N)) ⊆ C r0 ∪ C r1 := fun x _ => hall x
    have hle := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj01, Finset.card_univ, Fintype.card_fin,
      hC_card r0, hC_card r1] at hle
    omega
  obtain ⟨r2, hr2⟩ := hex2
  have hr20 : r2 ∉ C r0 := fun h => hr2 (Finset.mem_union_left _ h)
  have hr21 : r2 ∉ C r1 := fun h => hr2 (Finset.mem_union_right _ h)
  have hdisj02 : Disjoint (C r0) (C r2) := hC_disj r0 r2 hr20
  have hdisj12 : Disjoint (C r1) (C r2) := hC_disj r1 r2 hr21
  have hdisj01_2 : Disjoint (C r0 ∪ C r1) (C r2) := Finset.disjoint_union_left.mpr ⟨hdisj02, hdisj12⟩
  have hex3 : ∃ r3 : Fin N, r3 ∉ (C r0 ∪ C r1) ∪ C r2 := by
    by_contra hall
    push Not at hall
    have hsub : (Finset.univ : Finset (Fin N)) ⊆ (C r0 ∪ C r1) ∪ C r2 := fun x _ => hall x
    have hle := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj01_2, Finset.card_union_of_disjoint hdisj01,
      Finset.card_univ, Fintype.card_fin, hC_card r0, hC_card r1, hC_card r2] at hle
    omega
  obtain ⟨r3, hr3⟩ := hex3
  have hr30 : r3 ∉ C r0 := fun h => hr3 (Finset.mem_union_left _ (Finset.mem_union_left _ h))
  have hr31 : r3 ∉ C r1 := fun h => hr3 (Finset.mem_union_left _ (Finset.mem_union_right _ h))
  have hr32 : r3 ∉ C r2 := fun h => hr3 (Finset.mem_union_right _ h)
  have hdisj03 : Disjoint (C r0) (C r3) := hC_disj r0 r3 hr30
  have hdisj13 : Disjoint (C r1) (C r3) := hC_disj r1 r3 hr31
  have hdisj23 : Disjoint (C r2) (C r3) := hC_disj r2 r3 hr32
  have hdisj012_3 : Disjoint ((C r0 ∪ C r1) ∪ C r2) (C r3) :=
    Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hdisj03, hdisj13⟩, hdisj23⟩
  have huniv : ((C r0 ∪ C r1) ∪ C r2) ∪ C r3 = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_union_of_disjoint hdisj012_3, Finset.card_union_of_disjoint hdisj01_2,
      Finset.card_union_of_disjoint hdisj01, hC_card r0, hC_card r1, hC_card r2, hC_card r3,
      Fintype.card_fin]
    omega
  let cls : Fin N → Fin 4 := fun j =>
    if j ∈ C r0 then 0 else if j ∈ C r1 then 1 else if j ∈ C r2 then 2 else 3
  have hcls_iff : ∀ j : Fin N,
      (cls j = 0 ↔ j ∈ C r0) ∧
      (cls j = 1 ↔ j ∈ C r1) ∧
      (cls j = 2 ↔ j ∈ C r2) ∧
      (cls j = 3 ↔ j ∈ C r3) := by
    intro j
    have hj_mem : j ∈ ((C r0 ∪ C r1) ∪ C r2) ∪ C r3 := by
      rw [huniv]
      exact Finset.mem_univ j
    simp only [Finset.mem_union] at hj_mem
    have h01 := Finset.disjoint_left.mp hdisj01
    have h02 := Finset.disjoint_left.mp hdisj02
    have h03 := Finset.disjoint_left.mp hdisj03
    have h12 := Finset.disjoint_left.mp hdisj12
    have h13 := Finset.disjoint_left.mp hdisj13
    have h23 := Finset.disjoint_left.mp hdisj23
    dsimp [cls]
    by_cases h0 : j ∈ C r0
    · simp [h0, h01 h0, h02 h0, h03 h0]
    · by_cases h1 : j ∈ C r1
      · simp [h0, h1, h12 h1, h13 h1]
      · by_cases h2 : j ∈ C r2
        · simp [h0, h1, h2, h23 h2]
        · have h3 : j ∈ C r3 := by tauto
          simp [h0, h1, h2, h3]
  have hcls_card : ∀ c : Fin 4, (Finset.univ.filter (fun j : Fin N => cls j = c)).card = m := by
    intro c
    fin_cases c
    · change (Finset.univ.filter (fun j : Fin N => cls j = 0)).card = m
      have : Finset.univ.filter (fun j : Fin N => cls j = 0) = C r0 := by
        ext j; simp [(hcls_iff j).1]
      rw [this, hC_card r0]
    · change (Finset.univ.filter (fun j : Fin N => cls j = 1)).card = m
      have : Finset.univ.filter (fun j : Fin N => cls j = 1) = C r1 := by
        ext j; simp [(hcls_iff j).2.1]
      rw [this, hC_card r1]
    · change (Finset.univ.filter (fun j : Fin N => cls j = 2)).card = m
      have : Finset.univ.filter (fun j : Fin N => cls j = 2) = C r2 := by
        ext j; simp [(hcls_iff j).2.2.1]
      rw [this, hC_card r2]
    · change (Finset.univ.filter (fun j : Fin N => cls j = 3)).card = m
      have : Finset.univ.filter (fun j : Fin N => cls j = 3) = C r3 := by
        ext j; simp [(hcls_iff j).2.2.2]
      rw [this, hC_card r3]
  have hcls_eq_iff : ∀ j k : Fin N, cls j = cls k ↔ M j k = 3 := by
    intro j k
    constructor
    · intro heq
      have hsame : ∀ r : Fin N, j ∈ C r → k ∈ C r → M j k = 3 := by
        intro r hj hk
        simp only [C, Finset.mem_filter, Finset.mem_univ, true_and] at hj hk
        have h1 := hM_eq_of_three r j hj k
        rw [← h1]
        exact hk
      rcases Fin.eq_zero_or_eq_succ (cls j) with h0 | ⟨c', hc'⟩
      · exact hsame r0 ((hcls_iff j).1.mp h0) ((hcls_iff k).1.mp (heq ▸ h0))
      · rcases Fin.eq_zero_or_eq_succ c' with h1 | ⟨c'', hc''⟩
        · have hj1 : cls j = 1 := by rw [hc', h1]; rfl
          exact hsame r1 ((hcls_iff j).2.1.mp hj1) ((hcls_iff k).2.1.mp (heq ▸ hj1))
        · rcases Fin.eq_zero_or_eq_succ c'' with h2 | ⟨c''', hc'''⟩
          · have hj2 : cls j = 2 := by rw [hc', hc'', h2]; rfl
            exact hsame r2 ((hcls_iff j).2.2.1.mp hj2) ((hcls_iff k).2.2.1.mp (heq ▸ hj2))
          · have h3 : c''' = 0 := Fin.eq_zero c'''
            have hj3 : cls j = 3 := by rw [hc', hc'', hc''', h3]; rfl
            exact hsame r3 ((hcls_iff j).2.2.2.mp hj3) ((hcls_iff k).2.2.2.mp (heq ▸ hj3))
    · intro hMjk
      have hCeq : C j = C k := hC_eq_or_disj j k hMjk
      have hmem_iff : ∀ r : Fin N, j ∈ C r ↔ k ∈ C r := by
        intro r
        simp only [C, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hM_symm r j, hM_symm r k, hM_eq_of_three j k hMjk r]
      dsimp [cls]
      simp [hmem_iff r0, hmem_iff r1, hmem_iff r2]
  let B : Matrix (Fin 3) (Fin N) ℤ := Matrix.of fun i j => signTab i (cls j)
  have hBtB : Bᵀ * B = M := by
    ext j k
    simp only [B, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, signTab_col_dot]
    by_cases hjk : cls j = cls k
    · rw [if_pos hjk, (hcls_eq_iff j k).mp hjk]
    · rw [if_neg hjk]
      rcases hM_vals j k with h3 | hm1
      · exact absurd ((hcls_eq_iff j k).mpr h3) hjk
      · exact hm1.symm
  have hABt : A * Bᵀ = 0 := by
    let X : Matrix (Fin (4 * m - 3)) (Fin 3) ℤ := A * Bᵀ
    have hsq0 : X * Xᵀ = 0 := by
      dsimp [X]
      calc (A * Bᵀ) * (A * Bᵀ)ᵀ = A * (Bᵀ * B) * Aᵀ := by
            rw [Matrix.transpose_mul, Matrix.transpose_transpose]
            simp [Matrix.mul_assoc]
        _ = (A * M) * Aᵀ := by rw [hBtB]
        _ = 0 := by rw [hAM, Matrix.zero_mul]
    ext i a
    have hdiag := congrFun (congrFun hsq0 i) i
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply] at hdiag
    have hsum_sq : (∑ b : Fin 3, X i b ^ 2) = 0 := by
      simpa [sq] using hdiag
    have ha_sq : X i a ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun b _ => sq_nonneg _).mp hsum_sq a (Finset.mem_univ a)
    exact sq_eq_zero_iff.mp ha_sq
  have hBBt : B * Bᵀ = (N : ℤ) • (1 : Matrix (Fin 3) (Fin 3) ℤ) := by
    ext i₁ i₂
    simp only [B, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul]
    have hpart : (∑ j : Fin N, signTab i₁ (cls j) * signTab i₂ (cls j)) =
        ∑ c : Fin 4, ∑ j ∈ Finset.univ.filter (fun j : Fin N => cls j = c),
          signTab i₁ (cls j) * signTab i₂ (cls j) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := cls) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    rw [hpart]
    have hconst : ∀ c : Fin 4,
        (∑ j ∈ Finset.univ.filter (fun j : Fin N => cls j = c),
          signTab i₁ (cls j) * signTab i₂ (cls j)) =
        (m : ℤ) * (signTab i₁ c * signTab i₂ c) := by
      intro c
      have hcongr : (∑ j ∈ Finset.univ.filter (fun j : Fin N => cls j = c),
          signTab i₁ (cls j) * signTab i₂ (cls j)) =
        ∑ _j ∈ Finset.univ.filter (fun j : Fin N => cls j = c),
          signTab i₁ c * signTab i₂ c :=
        Finset.sum_congr rfl fun j hj => by
          have hc : cls j = c := (Finset.mem_filter.mp hj).2
          rw [hc]
      rw [hcongr, Finset.sum_const, hcls_card c, nsmul_eq_mul]
    simp_rw [hconst, ← Finset.mul_sum, signTab_row_dot]
    split_ifs <;> omega
  refine ⟨B, fun i j => signTab_pm i (cls j), hABt, hBBt⟩
