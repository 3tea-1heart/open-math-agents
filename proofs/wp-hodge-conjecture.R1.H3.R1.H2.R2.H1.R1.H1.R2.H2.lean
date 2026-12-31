import OMAReductions.R_wp_hodge_conjecture_R1_H3_R1_H2_R2_H1_R1_H1_R2

-- Step wp-hodge-conjecture.R1.H3.R1.H2.R2.H1.R1.H1.R2.H2: hypothesis H2 of reduction wp-hodge-conjecture.R1.H3.R1.H2.R2.H1.R1.H1.R2
-- Credit: @benfavre

section Helpers

open Matrix Finset Module
open scoped BigOperators

private lemma norm_det_le_rows {L : ℕ} (C : Matrix (Fin L) (Fin L) ℂ) (r : Fin L → ℝ)
    (hr : ∀ i, 0 ≤ r i) (hC : ∀ i j, ‖C i j‖ ≤ r i) :
    ‖C.det‖ ≤ (L.factorial : ℝ) * ∏ i : Fin L, r i := by
  rw [← Matrix.det_transpose, Matrix.det_apply]
  calc ‖∑ π : Equiv.Perm (Fin L), (Equiv.Perm.sign π : ℤ) • ∏ i : Fin L, Cᵀ (π i) i‖
      ≤ ∑ π : Equiv.Perm (Fin L), ‖(Equiv.Perm.sign π : ℤ) • ∏ i : Fin L, Cᵀ (π i) i‖ :=
        norm_sum_le _ _
    _ = ∑ π : Equiv.Perm (Fin L), ∏ i : Fin L, ‖C i (π i)‖ := by
        refine Finset.sum_congr rfl fun π _ => ?_
        have hsign : ‖((Equiv.Perm.sign π : ℤ) • ∏ i : Fin L, Cᵀ (π i) i : ℂ)‖ =
            ‖∏ i : Fin L, Cᵀ (π i) i‖ := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h]
        rw [hsign, norm_prod]
        rfl
    _ ≤ ∑ _π : Equiv.Perm (Fin L), ∏ i : Fin L, r i := by
        refine Finset.sum_le_sum fun π _ => ?_
        exact Finset.prod_le_prod (fun i _ => norm_nonneg _) (fun i _ => hC i (π i))
    _ = (L.factorial : ℝ) * ∏ i : Fin L, r i := by
        simp [Finset.sum_const, Fintype.card_perm]

private lemma det_add_eq_sum_rows {L : ℕ} (B E : Matrix (Fin L) (Fin L) ℂ) :
    (B + E).det = ∑ S : Finset (Fin L),
      (Matrix.of fun i j => if i ∈ S then B i j else E i j).det := by
  rw [← Matrix.det_transpose, Matrix.det_apply]
  have h1 : ∀ π : Equiv.Perm (Fin L),
      ∏ i : Fin L, (B + E)ᵀ (π i) i =
        ∑ S : Finset (Fin L), ∏ i : Fin L, (if i ∈ S then B i (π i) else E i (π i)) := by
    intro π
    have hprod : ∏ i : Fin L, (B + E)ᵀ (π i) i = ∏ i ∈ (Finset.univ : Finset (Fin L)), (B i (π i) + E i (π i)) := rfl
    rw [hprod, Finset.prod_add]
    have hpow : (Finset.univ : Finset (Fin L)).powerset = Finset.univ := by
      ext S
      simp
    rw [hpow]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.prod_ite]
    have hf1 : Finset.univ.filter (fun i : Fin L => i ∈ S) = S := by
      ext i
      simp
    have hf2 : Finset.univ.filter (fun i : Fin L => i ∉ S) = Finset.univ \ S := by
      ext i
      simp
    rw [hf1, hf2]
  simp_rw [h1, smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [← Matrix.det_transpose, Matrix.det_apply]
  rfl

private lemma det_eq_zero_of_rank_lt_card {L : ℕ} (B E : Matrix (Fin L) (Fin L) ℂ)
    (S : Finset (Fin L)) (hcard : B.rank < S.card) :
    (Matrix.of fun i j => if i ∈ S then B i j else E i j).det = 0 := by
  set C : Matrix (Fin L) (Fin L) ℂ := Matrix.of fun i j => if i ∈ S then B i j else E i j
  let W := LinearMap.range Bᵀ.mulVecLin
  have hrank : Module.finrank ℂ W = B.rank := by
    rw [← Matrix.rank_transpose]
    rfl
  have hmem : ∀ i : Fin L, B i ∈ W := by
    intro i
    refine ⟨Pi.single i (1 : ℂ), ?_⟩
    ext j
    simp
  let φ : (S → ℂ) →ₗ[ℂ] W :=
    { toFun := fun c => ⟨∑ i : S, c i • B i.1, Submodule.sum_mem W fun i _ => Submodule.smul_mem W (c i) (hmem i.1)⟩
      map_add' := fun c₁ c₂ => by
        ext j
        simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun a c => by
        ext j
        simp [Finset.smul_sum, smul_smul] }
  have hlt : Module.finrank ℂ W < Module.finrank ℂ (S → ℂ) := by
    rw [hrank, Module.finrank_pi, Fintype.card_coe]
    exact hcard
  have hker : LinearMap.ker φ ≠ ⊥ := by
    intro hbot
    have hinj : Function.Injective φ := LinearMap.ker_eq_bot.mp hbot
    have hle : Module.finrank ℂ (S → ℂ) ≤ Module.finrank ℂ W :=
      LinearMap.finrank_le_finrank_of_injective hinj
    omega
  obtain ⟨c, hc_mem, hc_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have hc_zero : (∑ i : S, c i • B i.1) = 0 := by
    have := congrArg Subtype.val (LinearMap.mem_ker.mp hc_mem)
    exact this
  let w : Fin L → ℂ := fun i => if h : i ∈ S then c ⟨i, h⟩ else 0
  have hw_ne : w ≠ 0 := by
    intro hw0
    apply hc_ne
    ext ⟨i, hi⟩
    have := congrFun hw0 i
    simpa [w, hi] using this
  have hmul : Cᵀ.mulVec w = 0 := by
    ext j
    have hsum : (Cᵀ.mulVec w) j = ∑ i : Fin L, (if i ∈ S then B i j else E i j) * w i := by
      simp [C, Matrix.mulVec, dotProduct]
    rw [hsum]
    have hsum2 : ∑ i : Fin L, (if i ∈ S then B i j else E i j) * w i =
        ∑ i : S, c i * B i.1 j := by
      have hsub : ∑ i : Fin L, (if i ∈ S then B i j else E i j) * w i =
          ∑ i ∈ S, (if i ∈ S then B i j else E i j) * w i := by
        symm
        apply Finset.sum_subset (Finset.subset_univ S)
        intro i _ hi
        simp [w, hi]
      rw [hsub, ← Finset.sum_attach S]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [w, i.2, mul_comm]
    rw [hsum2]
    have hj := congrFun hc_zero j
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hj
  rw [← Matrix.det_transpose]
  exact Matrix.exists_mulVec_eq_zero_iff.mp ⟨w, hw_ne, hmul⟩

private lemma pow_inv_bound {H : ℝ} (hH1 : 1 < H) {a b : ℕ} (hab : a ≤ b) :
    H ^ a * (H⁻¹) ^ b ≤ (H⁻¹) ^ (b - a) := by
  have hH0 : 0 < H := by linarith
  have hHne : H ≠ 0 := ne_of_gt hH0
  have hb : b = a + (b - a) := by omega
  conv_lhs => rw [hb, pow_add]
  rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hHne, one_pow, one_mul]

private lemma inv_pow_le_one {H : ℝ} (hH1 : 1 < H) (k : ℕ) : (H⁻¹) ^ k ≤ 1 := by
  have hH0 : 0 < H := by linarith
  have hinv_nonneg : 0 ≤ H⁻¹ := inv_nonneg.mpr (le_of_lt hH0)
  have hinv_le : H⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (le_of_lt hH1)
  exact pow_le_one₀ hinv_nonneg hinv_le

end Helpers

theorem OMA.solution : OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R2_H1_R1_H1_R2.H2 := by
  intro A L m s σ τ H hs hL hH hprod M hσ hτ
  by_contra hdet
  have hH1 : 1 < H := by
    have h2L : (2 : ℝ) ≤ (2 : ℝ) ^ L := by
      have : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ L := pow_le_pow_right₀ (by norm_num) hL
      simpa using this
    have hfac : (1 : ℝ) ≤ (L.factorial : ℝ) := by
      exact_mod_cast Nat.factorial_pos L
    have hfac2 : (1 : ℝ) ≤ (L.factorial : ℝ) ^ 2 := by nlinarith
    have hmul : (2 : ℝ) ≤ (2 : ℝ) ^ L * (L.factorial : ℝ) ^ 2 := by nlinarith
    linarith
  have hH0 : 0 < H := by linarith
  have hHne : H ≠ 0 := ne_of_gt hH0
  have h1le : (1 : ℝ) ≤ ∏ v : Fin s, ‖σ v M.det‖ * ‖τ v M.det‖ := hprod M.det hdet
  have hv_lt : ∀ v : Fin s, ‖σ v M.det‖ * ‖τ v M.det‖ < 1 := by
    intro v
    have hσ_det : ‖σ v M.det‖ ≤ (L.factorial : ℝ) * H ^ (m * L) := by
      rw [RingHom.map_det]
      have hb := norm_det_le_rows (M.map (σ v)) (fun _ => H ^ m)
        (fun _ => pow_nonneg (le_of_lt hH0) m) (fun i j => hσ v i j)
      simpa [Finset.prod_const, pow_mul] using hb
    obtain ⟨B, hBrank, hB⟩ := hτ v
    set T : Matrix (Fin L) (Fin L) ℂ := M.map (τ v)
    set E : Matrix (Fin L) (Fin L) ℂ := T - B
    have hTE : T = B + E := by
      ext i j
      simp [E]
    have hτ_det : ‖τ v M.det‖ ≤ (2 : ℝ) ^ L * (L.factorial : ℝ) * (H⁻¹) ^ ((m + 1) * (3 * L)) := by
      rw [RingHom.map_det]
      change ‖T.det‖ ≤ _
      rw [hTE, det_add_eq_sum_rows]
      calc ‖∑ S : Finset (Fin L), (Matrix.of fun i j => if i ∈ S then B i j else E i j).det‖
          ≤ ∑ S : Finset (Fin L), ‖(Matrix.of fun i j => if i ∈ S then B i j else E i j).det‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _S : Finset (Fin L), (L.factorial : ℝ) * (H⁻¹) ^ ((m + 1) * (3 * L)) := by
            refine Finset.sum_le_sum fun S _ => ?_
            by_cases hcard : B.rank < S.card
            · rw [det_eq_zero_of_rank_lt_card B E S hcard, norm_zero]
              positivity
            · push Not at hcard
              set r : Fin L → ℝ := fun i => if i ∈ S then H ^ (m + 1) else (H⁻¹) ^ (7 * (m + 1))
              have hr : ∀ i, 0 ≤ r i := by
                intro i
                dsimp [r]
                split_ifs <;> positivity
              have hC : ∀ i j, ‖(Matrix.of fun i j => if i ∈ S then B i j else E i j) i j‖ ≤ r i := by
                intro i j
                dsimp [r]
                split_ifs
                · exact (hB i j).1
                · exact (hB i j).2
              have hdetS := norm_det_le_rows (Matrix.of fun i j => if i ∈ S then B i j else E i j) r hr hC
              refine hdetS.trans ?_
              gcongr
              have hprod_r : ∏ i : Fin L, r i =
                  H ^ ((m + 1) * S.card) * (H⁻¹) ^ ((m + 1) * (7 * (L - S.card))) := by
                dsimp [r]
                rw [Finset.prod_ite]
                have hf1 : (Finset.univ.filter (fun i : Fin L => i ∈ S)).card = S.card := by
                  have : Finset.univ.filter (fun i : Fin L => i ∈ S) = S := by ext i; simp
                  rw [this]
                have hf2 : (Finset.univ.filter (fun i : Fin L => i ∉ S)).card = L - S.card := by
                  have : Finset.univ.filter (fun i : Fin L => i ∉ S) = Finset.univ \ S := by ext i; simp
                  rw [this, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
                rw [Finset.prod_const, Finset.prod_const, hf1, hf2, ← pow_mul, ← pow_mul]
                ring_nf
              rw [hprod_r]
              have hS_le : S.card ≤ L := by
                simpa using Finset.card_le_univ S
              have h2S : 2 * S.card ≤ L := by omega
              have hineq : S.card + 3 * L ≤ 7 * (L - S.card) := by omega
              have hab : (m + 1) * S.card ≤ (m + 1) * (7 * (L - S.card)) := by nlinarith
              have hstep := pow_inv_bound hH1 hab
              refine hstep.trans ?_
              have hdiff : (m + 1) * (3 * L) ≤ (m + 1) * (7 * (L - S.card)) - (m + 1) * S.card := by
                have : (m + 1) * S.card + (m + 1) * (3 * L) ≤ (m + 1) * (7 * (L - S.card)) := by
                  calc (m + 1) * S.card + (m + 1) * (3 * L)
                      = (m + 1) * (S.card + 3 * L) := by ring
                    _ ≤ (m + 1) * (7 * (L - S.card)) := Nat.mul_le_mul_left (m + 1) hineq
                omega
              have hsplit : (m + 1) * (7 * (L - S.card)) - (m + 1) * S.card =
                  (m + 1) * (3 * L) + ((m + 1) * (7 * (L - S.card)) - (m + 1) * S.card - (m + 1) * (3 * L)) := by
                omega
              rw [hsplit, pow_add]
              have hle1 := inv_pow_le_one hH1 ((m + 1) * (7 * (L - S.card)) - (m + 1) * S.card - (m + 1) * (3 * L))
              have hnn : 0 ≤ (H⁻¹) ^ ((m + 1) * (3 * L)) := by positivity
              nlinarith
        _ = (2 : ℝ) ^ L * (L.factorial : ℝ) * (H⁻¹) ^ ((m + 1) * (3 * L)) := by
            simp [Finset.sum_const, Fintype.card_finset, mul_assoc]
    have hmul_le : ‖σ v M.det‖ * ‖τ v M.det‖ ≤
        ((2 : ℝ) ^ L * (L.factorial : ℝ) ^ 2) * (H ^ (m * L) * (H⁻¹) ^ ((m + 1) * (3 * L))) := by
      have h1 := mul_le_mul hσ_det hτ_det (norm_nonneg _) (by positivity)
      linarith
    have hpos : 0 < H ^ (m * L) * (H⁻¹) ^ ((m + 1) * (3 * L)) := by positivity
    have hstrict : ((2 : ℝ) ^ L * (L.factorial : ℝ) ^ 2) * (H ^ (m * L) * (H⁻¹) ^ ((m + 1) * (3 * L))) <
        H * (H ^ (m * L) * (H⁻¹) ^ ((m + 1) * (3 * L))) :=
      mul_lt_mul_of_pos_right hH hpos
    have hbound1 : H * (H ^ (m * L) * (H⁻¹) ^ ((m + 1) * (3 * L))) ≤ 1 := by
      have hexp : m * L + 1 ≤ (m + 1) * (3 * L) := by nlinarith
      have hrew : H * (H ^ (m * L) * (H⁻¹) ^ ((m + 1) * (3 * L))) =
          H ^ (m * L + 1) * (H⁻¹) ^ ((m + 1) * (3 * L)) := by
        rw [pow_succ]
        ring
      rw [hrew]
      exact (pow_inv_bound hH1 hexp).trans (inv_pow_le_one hH1 _)
    linarith
  by_cases hzero : ∃ v : Fin s, ‖σ v M.det‖ * ‖τ v M.det‖ = 0
  · obtain ⟨v, hv0⟩ := hzero
    have hpeq : (∏ w : Fin s, ‖σ w M.det‖ * ‖τ w M.det‖) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ v) hv0
    linarith
  · push Not at hzero
    have hpos_all : ∀ v ∈ (Finset.univ : Finset (Fin s)), 0 < ‖σ v M.det‖ * ‖τ v M.det‖ := by
      intro v _
      exact lt_of_le_of_ne (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (Ne.symm (hzero v))
    have hne : (Finset.univ : Finset (Fin s)).Nonempty := ⟨⟨0, hs⟩, Finset.mem_univ _⟩
    have hprod_lt : ∏ v : Fin s, (‖σ v M.det‖ * ‖τ v M.det‖) < ∏ _v : Fin s, (1 : ℝ) :=
      Finset.prod_lt_prod_of_nonempty hpos_all (fun v _ => hv_lt v) hne
    rw [Finset.prod_const_one] at hprod_lt
    linarith
