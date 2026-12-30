import OMAReductions.R_g_p_matrix_lcp_poly_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @GusEllerm

namespace OMA.Proof_g_p_matrix_lcp_poly_R1_H2_R1_H3_R1_H1

open Finset Matrix OMA.S_g_p_matrix_lcp_poly

private lemma one_add_sum_le_prod {α : Type*} (s : Finset α) (f : α → ℚ)
    (hf : ∀ a ∈ s, 0 ≤ f a) :
    1 + ∑ a ∈ s, f a ≤ ∏ a ∈ s, (1 + f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.prod_insert hx]
    have hfx : 0 ≤ f x := hf x (mem_insert_self x s)
    have hfs : ∀ a ∈ s, 0 ≤ f a := fun a ha => hf a (mem_insert_of_mem ha)
    have hih := ih hfs
    have hsum_nn : 0 ≤ ∑ a ∈ s, f a := Finset.sum_nonneg hfs
    nlinarith

private lemma det_eq_row_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℚ) :
    X.det = ∑ σ : Equiv.Perm ι, ((Equiv.Perm.sign σ : ℤ) : ℚ) * ∏ i : ι, X i (σ i) := by
  rw [← Matrix.det_transpose, Matrix.det_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp [Units.smul_def, zsmul_eq_mul]

private lemma abs_det_le_prod_row_sum {n : ℕ} (X : Matrix (Fin n) (Fin n) ℚ) :
    |X.det| ≤ ∏ i : Fin n, ∑ j : Fin n, |X i j| := by
  classical
  rw [det_eq_row_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h1 : (∑ σ : Equiv.Perm (Fin n),
      |((Equiv.Perm.sign σ : ℤ) : ℚ) * ∏ i : Fin n, X i (σ i)|) =
      ∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, |X i (σ i)| := by
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [abs_mul, Finset.abs_prod]
    have hsn : |((Equiv.Perm.sign σ : ℤ) : ℚ)| = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [hsn, one_mul]
  rw [h1]
  have h2 : (∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, |X i (σ i)|) ≤
      ∑ f : Fin n → Fin n, ∏ i : Fin n, |X i (f i)| := by
    have hinj : Function.Injective (fun σ : Equiv.Perm (Fin n) => (σ : Fin n → Fin n)) :=
      fun σ₁ σ₂ h => Equiv.coe_fn_injective h
    rw [← Finset.sum_image (f := fun f : Fin n → Fin n => ∏ i : Fin n, |X i (f i)|)
      (g := fun σ : Equiv.Perm (Fin n) => (σ : Fin n → Fin n))
      (fun _ _ _ _ h => hinj h)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun f _ _ => Finset.prod_nonneg fun i _ => abs_nonneg _)
  exact h2.trans (le_of_eq (Fintype.prod_sum (fun i j => |X i j|)).symm)

private lemma perm_fix_compl_sum {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ) (S : Finset (Fin n)) :
    (∑ σ : Equiv.Perm (Fin n),
      ((Equiv.Perm.sign σ : ℤ) : ℚ) *
        ((∏ i ∈ univ \ S, if i = σ i then (1 : ℚ) else 0) *
         (∏ i ∈ S, M i (σ i)))) =
      (M.submatrix (fun i : S => (i : Fin n)) (fun i : S => (i : Fin n))).det := by
  classical
  let F : Finset (Equiv.Perm (Fin n)) := univ.filter fun σ => ∀ i ∈ univ \ S, i = σ i
  have hzero : ∀ σ ∈ (univ : Finset (Equiv.Perm (Fin n))), σ ∉ F →
      ((Equiv.Perm.sign σ : ℤ) : ℚ) *
        ((∏ i ∈ univ \ S, if i = σ i then (1 : ℚ) else 0) *
         (∏ i ∈ S, M i (σ i))) = 0 := by
    intro σ _ hσ
    have hnot : ¬ ∀ i ∈ univ \ S, i = σ i := by
      simpa [F] using hσ
    push Not at hnot
    obtain ⟨i₀, hi₀, hne⟩ := hnot
    have hp0 : (∏ i ∈ univ \ S, if i = σ i then (1 : ℚ) else 0) = 0 :=
      Finset.prod_eq_zero hi₀ (if_neg hne)
    simp [hp0]
  rw [← Finset.sum_subset (Finset.subset_univ F) hzero]
  let emb : Equiv.Perm S → Equiv.Perm (Fin n) := Equiv.Perm.ofSubtype
  have hemb_inj : Function.Injective emb := Equiv.Perm.ofSubtype_injective
  have hF_eq : F = (univ : Finset (Equiv.Perm S)).image emb := by
    ext σ
    simp only [F, mem_filter, mem_univ, true_and, mem_image]
    constructor
    · intro hfix
      have hmemS : ∀ i : Fin n, i ∈ S ↔ σ i ∈ S := by
        intro i
        constructor
        · intro hi
          by_contra hnot
          have h1 : σ i = σ (σ i) := hfix (σ i) (mem_sdiff.mpr ⟨mem_univ _, hnot⟩)
          have h2 : i = σ i := σ.injective h1
          exact hnot (h2 ▸ hi)
        · intro hsi
          by_contra hnot
          have h1 : i = σ i := hfix i (mem_sdiff.mpr ⟨mem_univ _, hnot⟩)
          exact hnot (h1 ▸ hsi)
      refine ⟨Equiv.Perm.subtypePerm σ (fun i => (hmemS i).symm), ?_⟩
      exact Equiv.ext fun i => by
        by_cases hi : i ∈ S
        · simp [emb, Equiv.Perm.ofSubtype_apply_of_mem _ hi]
        · simp only [emb, Equiv.Perm.ofSubtype_apply_of_not_mem _ hi]
          exact hfix i (mem_sdiff.mpr ⟨mem_univ _, hi⟩)
    · rintro ⟨τ, rfl⟩ i hi
      have hni : i ∉ S := (mem_sdiff.mp hi).2
      simp [emb, Equiv.Perm.ofSubtype_apply_of_not_mem _ hni]
  rw [hF_eq, Finset.sum_image (fun _ _ _ _ h => hemb_inj h), det_eq_row_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  have hsign : Equiv.Perm.sign (emb τ) = Equiv.Perm.sign τ := Equiv.Perm.sign_ofSubtype τ
  have hones : (∏ i ∈ univ \ S, if i = emb τ i then (1 : ℚ) else 0) = 1 := by
    refine Finset.prod_eq_one fun i hi => ?_
    have hni : i ∉ S := (mem_sdiff.mp hi).2
    simp [emb, Equiv.Perm.ofSubtype_apply_of_not_mem _ hni]
  have hprod : (∏ i ∈ S, M i (emb τ i)) = ∏ i : S, M i (τ i) := by
    rw [← Finset.prod_attach S (fun i => M i (emb τ i))]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [emb, Equiv.Perm.ofSubtype_apply_of_mem _ i.2]
  rw [hsign, hones, one_mul, hprod]
  rfl

private lemma det_convex_rows {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ) (d : Fin n → ℚ) :
    (Matrix.of fun i => (1 - d i) • (1 : Matrix (Fin n) (Fin n) ℚ) i + d i • M i).det =
      ∑ S : Finset (Fin n),
        (∏ i ∈ S, d i) * (∏ i ∈ univ \ S, (1 - d i)) *
          (M.submatrix (fun i : S => (i : Fin n)) (fun i : S => (i : Fin n))).det := by
  classical
  let J : Matrix (Fin n) (Fin n) ℚ :=
    Matrix.of fun i => (1 - d i) • (1 : Matrix (Fin n) (Fin n) ℚ) i + d i • M i
  change J.det = _
  rw [det_eq_row_sum]
  have hexp : ∀ σ : Equiv.Perm (Fin n),
      (∏ i : Fin n, J i (σ i)) =
        ∑ S : Finset (Fin n),
          ((∏ i ∈ S, d i) * (∏ i ∈ univ \ S, (1 - d i))) *
            ((∏ i ∈ univ \ S, if i = σ i then (1 : ℚ) else 0) * (∏ i ∈ S, M i (σ i))) := by
    intro σ
    have hpt : ∀ i : Fin n, J i (σ i) =
        d i * M i (σ i) + (1 - d i) * (if i = σ i then (1 : ℚ) else 0) := by
      intro i
      simp only [J, Matrix.of_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.one_apply]
      ring
    simp_rw [hpt]
    rw [Finset.prod_add]
    rw [show (univ : Finset (Fin n)).powerset = (univ : Finset (Finset (Fin n))) by
      ext S; simp]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    ring
  simp_rw [hexp, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => ?_
  have hpull : (∑ σ : Equiv.Perm (Fin n),
      ((Equiv.Perm.sign σ : ℤ) : ℚ) *
        (((∏ i ∈ S, d i) * (∏ i ∈ univ \ S, (1 - d i))) *
          ((∏ i ∈ univ \ S, if i = σ i then (1 : ℚ) else 0) * (∏ i ∈ S, M i (σ i))))) =
      ((∏ i ∈ S, d i) * (∏ i ∈ univ \ S, (1 - d i))) *
        ∑ σ : Equiv.Perm (Fin n),
          ((Equiv.Perm.sign σ : ℤ) : ℚ) *
            ((∏ i ∈ univ \ S, if i = σ i then (1 : ℚ) else 0) * (∏ i ∈ S, M i (σ i))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => by ring
  rw [hpull, perm_fix_compl_sum]

private lemma det_principal_lower_bound {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ)
    (hP : IsPMatrix M) (S : Finset (Fin n)) :
    (1 : ℚ) / (((∏ i : Fin n, ∏ j : Fin n, (M i j).den : ℕ) : ℚ)) ≤
      (M.submatrix (fun i : S => (i : Fin n)) (fun i : S => (i : Fin n))).det := by
  classical
  let D : ℕ := ∏ i : Fin n, ∏ j : Fin n, (M i j).den
  have hD_pos : 0 < D := Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => (M i j).den_pos
  have hD_posQ : (0 : ℚ) < (D : ℚ) := by exact_mod_cast hD_pos
  have hdet_pos : 0 < (M.submatrix (fun i : S => (i : Fin n)) (fun i : S => (i : Fin n))).det :=
    hP S
  have hint : ∃ k : ℤ,
      (D : ℚ) * (M.submatrix (fun i : S => (i : Fin n)) (fun i : S => (i : Fin n))).det = (k : ℚ) := by
    rw [det_eq_row_sum, Finset.mul_sum]
    have hterm : ∀ τ : Equiv.Perm S, ∃ k : ℤ,
        (D : ℚ) * (((Equiv.Perm.sign τ : ℤ) : ℚ) * ∏ i : S, M i (τ i)) = (k : ℚ) := by
      intro τ
      let P_set : Finset (Fin n × Fin n) := (univ : Finset S).image fun i => (i.1, (τ i).1)
      have hinj : Function.Injective (fun i : S => (i.1, (τ i).1)) := fun a b h =>
        Subtype.ext (congrArg Prod.fst h)
      have hdvd : (∏ i : S, (M i (τ i)).den) ∣ D := by
        have hD_prod : D = ∏ p : Fin n × Fin n, (M p.1 p.2).den :=
          (Fintype.prod_prod_type (fun p : Fin n × Fin n => (M p.1 p.2).den)).symm
        rw [hD_prod]
        have heq : (∏ i : S, (M i (τ i)).den) = ∏ p ∈ P_set, (M p.1 p.2).den :=
          (Finset.prod_image (f := fun p : Fin n × Fin n => (M p.1 p.2).den)
            (g := fun i : S => (i.1, (τ i).1)) (fun _ _ _ _ h => hinj h)).symm
        rw [heq]
        exact Finset.prod_dvd_prod_of_subset P_set univ (fun p => (M p.1 p.2).den) (Finset.subset_univ _)
      obtain ⟨q, hq⟩ := hdvd
      refine ⟨(q : ℤ) * (Equiv.Perm.sign τ : ℤ) * (∏ i : S, (M i (τ i)).num), ?_⟩
      have hmul_num : ((∏ i : S, (M i (τ i)).den : ℕ) : ℚ) * (∏ i : S, M i (τ i)) =
          ((∏ i : S, (M i (τ i)).num : ℤ) : ℚ) := by
        push_cast
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [mul_comm]
        exact Rat.mul_den_eq_num (M i (τ i))
      have hDq : (D : ℚ) = ((∏ i : S, (M i (τ i)).den : ℕ) : ℚ) * (q : ℚ) := by
        exact_mod_cast hq
      rw [hDq]
      calc (((∏ i : S, (M i (τ i)).den : ℕ) : ℚ) * (q : ℚ)) *
              (((Equiv.Perm.sign τ : ℤ) : ℚ) * ∏ i : S, M i (τ i))
          = (q : ℚ) * ((Equiv.Perm.sign τ : ℤ) : ℚ) *
              (((∏ i : S, (M i (τ i)).den : ℕ) : ℚ) * ∏ i : S, M i (τ i)) := by ring
        _ = (q : ℚ) * ((Equiv.Perm.sign τ : ℤ) : ℚ) * ((∏ i : S, (M i (τ i)).num : ℤ) : ℚ) := by
              rw [hmul_num]
        _ = _ := by push_cast; ring
    choose k hk using hterm
    refine ⟨∑ τ : Equiv.Perm S, k τ, ?_⟩
    push_cast
    exact Finset.sum_congr rfl fun τ _ => hk τ
  obtain ⟨k, hk⟩ := hint
  have hk_pos : (0 : ℚ) < (k : ℚ) := by rw [← hk]; exact mul_pos hD_posQ hdet_pos
  have hk_int : (0 : ℤ) < k := by exact_mod_cast hk_pos
  have hk_ge1 : (1 : ℚ) ≤ (k : ℚ) := by exact_mod_cast (show (1 : ℤ) ≤ k by omega)
  rw [div_le_iff₀ hD_posQ, mul_comm]
  linarith

private lemma nat_lt_two_pow_bits (k : ℕ) : k < 2 ^ (Nat.bits k).length := by
  induction k using Nat.binaryRec with
  | zero => simp
  | bit b n ih =>
    by_cases h0 : n = 0 ∧ b = false
    · rcases h0 with ⟨rfl, rfl⟩; simp
    · have hlen : (Nat.bits (Nat.bit b n)).length = (Nat.bits n).length + 1 := by
        rw [Nat.bits_append_bit n b (fun hn => by
          subst hn
          cases b
          · exact (h0 ⟨rfl, rfl⟩).elim
          · simp)]
        simp
      rw [hlen, pow_succ]
      cases b <;> simp only [Nat.bit_false, Nat.bit_true] <;> omega

private lemma encodeNat_bound (k : ℕ) :
    ((k + 1 : ℕ) : ℚ) ≤ (2 : ℚ) ^ (encodeNat k).length := by
  have h1 : k + 1 ≤ 2 ^ (Nat.bits k).length := nat_lt_two_pow_bits k
  have hlen : (encodeNat k).length = 2 * (Nat.bits k).length + 2 := by
    simp [encodeNat, List.length_flatMap]; omega
  have h2 : 2 ^ (Nat.bits k).length ≤ 2 ^ (encodeNat k).length :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  exact_mod_cast h1.trans h2

private lemma encodeRat_bound (x : ℚ) :
    (1 + |x|) * (x.den : ℚ) ≤ (2 : ℚ) ^ (encodeRat x).length := by
  have hden_pos : (0 : ℚ) < (x.den : ℚ) := by exact_mod_cast x.den_pos
  have habs_mul : |x| * (x.den : ℚ) = (x.num.natAbs : ℚ) := by
    have h := Rat.mul_den_eq_num x
    have ha := congrArg abs h
    rw [abs_mul, abs_of_pos hden_pos] at ha
    rw [ha, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have h1 : (1 + |x|) * (x.den : ℚ) = (x.den : ℚ) + (x.num.natAbs : ℚ) := by
    rw [add_mul, one_mul, habs_mul]
  have h2 : (x.den : ℚ) + (x.num.natAbs : ℚ) ≤
      2 * ((x.num.natAbs + 1 : ℕ) : ℚ) * ((x.den + 1 : ℕ) : ℚ) := by
    have ha : (0 : ℚ) ≤ (x.num.natAbs : ℚ) := by positivity
    have hb : (0 : ℚ) ≤ (x.den : ℚ) := by positivity
    push_cast
    nlinarith
  have hlen : (encodeRat x).length =
      1 + (encodeNat x.num.natAbs).length + (encodeNat x.den).length := by
    simp [encodeRat, encodeInt]
    omega
  rw [h1, hlen, pow_add, pow_add, pow_one]
  have hb1 := encodeNat_bound x.num.natAbs
  have hb2 := encodeNat_bound x.den
  have hnn1 : (0 : ℚ) ≤ ((x.num.natAbs + 1 : ℕ) : ℚ) := by positivity
  have hnn2 : (0 : ℚ) ≤ ((x.den + 1 : ℕ) : ℚ) := by positivity
  have hmul : ((x.num.natAbs + 1 : ℕ) : ℚ) * ((x.den + 1 : ℕ) : ℚ) ≤
      (2 : ℚ) ^ (encodeNat x.num.natAbs).length * (2 : ℚ) ^ (encodeNat x.den).length :=
    mul_le_mul hb1 hb2 hnn2 (by positivity)
  linarith

private lemma encodeVec_len {n : ℕ} (v : Fin n → ℚ) :
    (encodeVec v).length = ∑ i : Fin n, (encodeRat (v i)).length := by
  simp only [encodeVec, List.length_flatMap]
  rw [← Fin.sum_univ_def]

lemma h1_core (n : ℕ) (M : Matrix (Fin n) (Fin n) ℚ) (q : Fin n → ℚ) (hP : IsPMatrix M)
    (d : Fin n → ℚ) (hd : ∀ i, 0 ≤ d i ∧ d i ≤ 1) :
    let J : Matrix (Fin n) (Fin n) ℚ := Matrix.of fun i =>
      (1 - d i) • (1 : Matrix (Fin n) (Fin n) ℚ) i + d i • M i
    ∀ v : Fin n → ℚ, ∑ i, |v i| ≤
      (2 : ℚ) ^ (encodeInstance n M q).length * ∑ i, |Jᵀ.mulVec v i| := by
  intro J v
  let D : ℕ := ∏ i : Fin n, ∏ j : Fin n, (M i j).den
  have hD_pos : 0 < D := Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => (M i j).den_pos
  have hD_posQ : (0 : ℚ) < (D : ℚ) := by exact_mod_cast hD_pos
  -- Step 1: Lower bound J.det ≥ 1 / D
  have hdet_lb : (1 : ℚ) / (D : ℚ) ≤ J.det := by
    rw [det_convex_rows M d]
    have hw_nn : ∀ S : Finset (Fin n),
        0 ≤ (∏ i ∈ S, d i) * (∏ i ∈ univ \ S, (1 - d i)) := fun S =>
      mul_nonneg (Finset.prod_nonneg fun i _ => (hd i).1)
        (Finset.prod_nonneg fun i _ => by linarith [(hd i).2])
    have hw_sum : (∑ S : Finset (Fin n), (∏ i ∈ S, d i) * (∏ i ∈ univ \ S, (1 - d i))) = 1 := by
      have h := Finset.prod_add d (fun i => 1 - d i) (univ : Finset (Fin n))
      have h1 : (∏ i : Fin n, (d i + (1 - d i))) = 1 := by
        refine Finset.prod_eq_one fun i _ => by ring
      rw [h1] at h
      rw [show (univ : Finset (Fin n)).powerset = (univ : Finset (Finset (Fin n))) by
        ext S; simp] at h
      exact h.symm
    calc (1 : ℚ) / (D : ℚ)
        = (∑ S : Finset (Fin n), (∏ i ∈ S, d i) * (∏ i ∈ univ \ S, (1 - d i))) *
            ((1 : ℚ) / (D : ℚ)) := by rw [hw_sum, one_mul]
      _ = ∑ S : Finset (Fin n),
            ((∏ i ∈ S, d i) * (∏ i ∈ univ \ S, (1 - d i))) * ((1 : ℚ) / (D : ℚ)) :=
          Finset.sum_mul _ _ _
      _ ≤ ∑ S : Finset (Fin n),
            ((∏ i ∈ S, d i) * (∏ i ∈ univ \ S, (1 - d i))) *
              (M.submatrix (fun i : S => (i : Fin n)) (fun i : S => (i : Fin n))).det :=
          Finset.sum_le_sum fun S _ =>
            mul_le_mul_of_nonneg_left (det_principal_lower_bound M hP S) (hw_nn S)
  have hdet_pos : 0 < J.det := lt_of_lt_of_le (div_pos one_pos hD_posQ) hdet_lb
  -- Step 2: Upper bound every entry of J.adjugate
  let B : ℚ := ∏ r : Fin n, ∏ c : Fin n, (1 + |M r c|)
  have hB_nn : 0 ≤ B := Finset.prod_nonneg fun r _ => Finset.prod_nonneg fun c _ => by positivity
  have hadj_le : ∀ j i : Fin n, |J.adjugate j i| ≤ B := by
    intro j i
    rw [Matrix.adjugate_apply]
    refine (abs_det_le_prod_row_sum _).trans ?_
    refine Finset.prod_le_prod (fun r _ => Finset.sum_nonneg fun c _ => abs_nonneg _) fun r _ => ?_
    have hrow_le : (∑ c : Fin n, |(J.updateRow i (Pi.single j (1 : ℚ))) r c|) ≤
        1 + ∑ c : Fin n, |M r c| := by
      by_cases hr : r = i
      · subst hr
        have h1 : (∑ c : Fin n, |(J.updateRow r (Pi.single j (1 : ℚ))) r c|) = 1 := by
          have hpt : ∀ c : Fin n, |(J.updateRow r (Pi.single j (1 : ℚ))) r c| =
              if c = j then 1 else 0 := by
            intro c
            by_cases hc : c = j <;> simp [Matrix.updateRow_self, hc]
          simp_rw [hpt]
          simp
        rw [h1]
        linarith [Finset.sum_nonneg (s := (univ : Finset (Fin n))) (f := fun c => |M r c|)
          (fun c _ => abs_nonneg _)]
      · have hpt : ∀ c : Fin n, |(J.updateRow i (Pi.single j (1 : ℚ))) r c| ≤
            (1 - d r) * (if r = c then (1 : ℚ) else 0) + d r * |M r c| := by
          intro c
          rw [Matrix.updateRow_ne hr]
          simp only [J, Matrix.of_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.one_apply]
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul, abs_of_nonneg (by linarith [(hd r).2]), abs_of_nonneg (hd r).1]
          have h1 : |(if r = c then (1 : ℚ) else 0)| = if r = c then (1 : ℚ) else 0 := by
            split_ifs <;> norm_num
          rw [h1]
        refine (Finset.sum_le_sum fun c _ => hpt c).trans ?_
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        have hone : (∑ c : Fin n, if r = c then (1 : ℚ) else 0) = 1 := by simp
        rw [hone, mul_one]
        have hsum_nn : 0 ≤ ∑ c : Fin n, |M r c| := Finset.sum_nonneg fun c _ => abs_nonneg _
        nlinarith [(hd r).1, (hd r).2]
    exact hrow_le.trans (one_add_sum_le_prod univ (fun c => |M r c|) (fun c _ => abs_nonneg _))
  -- Step 3: Cramer's rule on Jᵀ
  have hcramer : J.det • v = Jᵀ.adjugate.mulVec (Jᵀ.mulVec v) := by
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.det_transpose, Matrix.smul_mulVec,
      Matrix.one_mulVec]
  have hscaled : J.det * ∑ i : Fin n, |v i| ≤ (n : ℚ) * B * ∑ j : Fin n, |Jᵀ.mulVec v j| := by
    have hL : J.det * ∑ i : Fin n, |v i| = ∑ i : Fin n, |(J.det • v) i| := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [abs_mul, abs_of_pos hdet_pos]
    rw [hL, hcramer]
    calc ∑ i : Fin n, |(Jᵀ.adjugate.mulVec (Jᵀ.mulVec v)) i|
        ≤ ∑ i : Fin n, ∑ j : Fin n, |Jᵀ.adjugate i j| * |Jᵀ.mulVec v j| := by
          refine Finset.sum_le_sum fun i _ => ?_
          simp only [Matrix.mulVec, dotProduct]
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          exact Finset.sum_le_sum fun j _ => by rw [abs_mul]
      _ ≤ ∑ i : Fin n, ∑ j : Fin n, B * |Jᵀ.mulVec v j| := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          have heq : Jᵀ.adjugate i j = J.adjugate j i := by
            rw [← Matrix.adjugate_transpose]; rfl
          rw [heq]
          exact mul_le_mul_of_nonneg_right (hadj_le j i) (abs_nonneg _)
      _ = (n : ℚ) * B * ∑ j : Fin n, |Jᵀ.mulVec v j| := by
          simp_rw [← Finset.mul_sum]
          simp [mul_assoc]; ring
  -- Step 4: Combine with bit-length bound
  have hbudget : (D : ℚ) * ((n : ℚ) * B) ≤ (2 : ℚ) ^ (encodeInstance n M q).length := by
    have hlen : (encodeNat n).length + (∑ r : Fin n, ∑ c : Fin n, (encodeRat (M r c)).length) ≤
        (encodeInstance n M q).length := by
      have hMlen : ((List.finRange n).flatMap (fun i => encodeVec (M i))).length =
          ∑ r : Fin n, ∑ c : Fin n, (encodeRat (M r c)).length := by
        rw [List.length_flatMap, ← Fin.sum_univ_def]
        exact Finset.sum_congr rfl fun r _ => encodeVec_len (M r)
      simp only [encodeInstance, List.length_append, hMlen]
      omega
    have hpow : (2 : ℚ) ^ ((encodeNat n).length +
          ∑ r : Fin n, ∑ c : Fin n, (encodeRat (M r c)).length) ≤
        (2 : ℚ) ^ (encodeInstance n M q).length :=
      pow_le_pow_right₀ (by norm_num) hlen
    refine le_trans ?_ hpow
    rw [pow_add]
    have hprod_pow' : (∏ r : Fin n, ∏ c : Fin n, (2 : ℚ) ^ (encodeRat (M r c)).length) =
        (2 : ℚ) ^ (∑ r : Fin n, ∑ c : Fin n, (encodeRat (M r c)).length) := by
      simp_rw [Finset.prod_pow_eq_pow_sum]
    rw [← hprod_pow']
    have hDB : (D : ℚ) * B = ∏ r : Fin n, ∏ c : Fin n, ((1 + |M r c|) * (M r c).den) := by
      dsimp [D, B]
      push_cast
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun r _ => ?_
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun c _ => by ring
    have hn_le : (n : ℚ) ≤ (2 : ℚ) ^ (encodeNat n).length := by
      have := encodeNat_bound n
      push_cast at this
      linarith
    have hDB_le : (D : ℚ) * B ≤
        ∏ r : Fin n, ∏ c : Fin n, (2 : ℚ) ^ (encodeRat (M r c)).length := by
      rw [hDB]
      refine Finset.prod_le_prod (fun r _ => Finset.prod_nonneg fun c _ => by positivity) fun r _ =>
        Finset.prod_le_prod (fun c _ => by positivity) fun c _ => encodeRat_bound (M r c)
    calc (D : ℚ) * ((n : ℚ) * B) = (n : ℚ) * ((D : ℚ) * B) := by ring
      _ ≤ (2 : ℚ) ^ (encodeNat n).length *
            ∏ r : Fin n, ∏ c : Fin n, (2 : ℚ) ^ (encodeRat (M r c)).length :=
          mul_le_mul hn_le hDB_le (mul_nonneg hD_posQ.le hB_nn) (by positivity)
  have hS_nn : 0 ≤ ∑ j : Fin n, |Jᵀ.mulVec v j| := Finset.sum_nonneg fun j _ => abs_nonneg _
  have hV_nn : 0 ≤ ∑ i : Fin n, |v i| := Finset.sum_nonneg fun i _ => abs_nonneg _
  have h1 : (1 : ℚ) / (D : ℚ) * ∑ i : Fin n, |v i| ≤ (n : ℚ) * B * ∑ j : Fin n, |Jᵀ.mulVec v j| :=
    (mul_le_mul_of_nonneg_right hdet_lb hV_nn).trans hscaled
  have h2 : ∑ i : Fin n, |v i| ≤ (D : ℚ) * ((n : ℚ) * B) * ∑ j : Fin n, |Jᵀ.mulVec v j| := by
    have hmul := mul_le_mul_of_nonneg_left h1 hD_posQ.le
    have hcancel : (D : ℚ) * ((1 : ℚ) / (D : ℚ) * ∑ i : Fin n, |v i|) = ∑ i : Fin n, |v i| := by
      field_simp [hD_posQ.ne']
    linarith
  exact h2.trans (mul_le_mul_of_nonneg_right hbudget hS_nn)

end OMA.Proof_g_p_matrix_lcp_poly_R1_H2_R1_H3_R1_H1

theorem OMA.solution :
    OMA.R_g_p_matrix_lcp_poly_R1_H2_R1_H3_R1.H1 :=
  OMA.Proof_g_p_matrix_lcp_poly_R1_H2_R1_H3_R1_H1.h1_core
