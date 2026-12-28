import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1

open Finset OMA.S_g_gasca_maeztu_7
open scoped Classical

namespace OMA.ProofGM7H2

private noncomputable def linPoly (u : ℝ × ℝ × ℝ) : MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.C u.1 * MvPolynomial.X 0 +
  MvPolynomial.C u.2.1 * MvPolynomial.X 1 +
  MvPolynomial.C u.2.2

private noncomputable def evalPt (p : ℝ × ℝ) : MvPolynomial (Fin 2) ℝ →+* ℝ :=
  MvPolynomial.eval ![p.1, p.2]

private lemma evalPt_linPoly (p : ℝ × ℝ) (u : ℝ × ℝ × ℝ) :
    evalPt p (linPoly u) = u.1 * p.1 + u.2.1 * p.2 + u.2.2 := by
  simp [evalPt, linPoly]

private lemma linPoly_totalDegree_le (u : ℝ × ℝ × ℝ) : (linPoly u).totalDegree ≤ 1 := by
  unfold linPoly
  have h1 : (MvPolynomial.C u.1 * MvPolynomial.X (0 : Fin 2)).totalDegree ≤ 1 := by
    calc (MvPolynomial.C u.1 * MvPolynomial.X (0 : Fin 2)).totalDegree
        ≤ (MvPolynomial.C u.1 : MvPolynomial (Fin 2) ℝ).totalDegree +
          (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ).totalDegree :=
          MvPolynomial.totalDegree_mul _ _
      _ ≤ 0 + 1 := by simp [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]
      _ = 1 := by omega
  have h2 : (MvPolynomial.C u.2.1 * MvPolynomial.X (1 : Fin 2)).totalDegree ≤ 1 := by
    calc (MvPolynomial.C u.2.1 * MvPolynomial.X (1 : Fin 2)).totalDegree
        ≤ (MvPolynomial.C u.2.1 : MvPolynomial (Fin 2) ℝ).totalDegree +
          (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℝ).totalDegree :=
          MvPolynomial.totalDegree_mul _ _
      _ ≤ 0 + 1 := by simp [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]
      _ = 1 := by omega
  have h3 : (MvPolynomial.C u.2.2 : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 := by
    simp [MvPolynomial.totalDegree_C]
  exact (MvPolynomial.totalDegree_add _ _).trans (max_le ((MvPolynomial.totalDegree_add _ _).trans (max_le h1 h2)) h3)

private lemma C_mul_totalDegree_le (a : ℝ) (f : MvPolynomial (Fin 2) ℝ) :
    (MvPolynomial.C a * f).totalDegree ≤ f.totalDegree := by
  calc (MvPolynomial.C a * f).totalDegree
      ≤ (MvPolynomial.C a : MvPolynomial (Fin 2) ℝ).totalDegree + f.totalDegree :=
        MvPolynomial.totalDegree_mul _ _
    _ = f.totalDegree := by simp [MvPolynomial.totalDegree_C]

private lemma prod_totalDegree_le {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial (Fin 2) ℝ) (hf : ∀ i ∈ s, (f i).totalDegree ≤ 1) :
    (∏ i ∈ s, f i).totalDegree ≤ s.card := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    have ha1 := hf a (Finset.mem_insert_self a s)
    have ih' := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    calc (f a * ∏ i ∈ s, f i).totalDegree
        ≤ (f a).totalDegree + (∏ i ∈ s, f i).totalDegree := MvPolynomial.totalDegree_mul _ _
      _ ≤ 1 + s.card := Nat.add_le_add ha1 ih'
      _ = s.card + 1 := by omega

private lemma sum_totalDegree_le {ι : Type*} (s : Finset ι) (n : ℕ)
    (f : ι → MvPolynomial (Fin 2) ℝ) (hf : ∀ i ∈ s, (f i).totalDegree ≤ n) :
    (∑ i ∈ s, f i).totalDegree ≤ n := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have ha1 := hf a (Finset.mem_insert_self a s)
    have ih' := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    exact (MvPolynomial.totalDegree_add _ _).trans (max_le ha1 ih')

private def monIdx (n : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter (fun ij => ij.1 + ij.2 ≤ n)

private lemma monIdx_card_two : (monIdx 2).card = 6 := by decide
private lemma monIdx_card_seven : (monIdx 7).card = 36 := by decide

private noncomputable def monExp (ij : ℕ × ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 ij.1 + Finsupp.single 1 ij.2

private lemma monExp_zero (ij : ℕ × ℕ) : monExp ij 0 = ij.1 := by
  simp [monExp]

private lemma monExp_one (ij : ℕ × ℕ) : monExp ij 1 = ij.2 := by
  simp [monExp]

private lemma monExp_inj : Function.Injective monExp := by
  intro a b h
  have h0 := congrArg (fun g => g 0) h
  have h1 := congrArg (fun g => g 1) h
  simp only [monExp_zero, monExp_one] at h0 h1
  exact Prod.ext h0 h1

private lemma monExp_surj (d : Fin 2 →₀ ℕ) : monExp (d 0, d 1) = d := by
  ext i
  fin_cases i <;> simp [monExp]

private lemma fin2_finsupp_sum (d : Fin 2 →₀ ℕ) : d.sum (fun _ e => e) = d 0 + d 1 := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]

private noncomputable def fromCoeffs (n : ℕ) :
    (monIdx n → ℝ) →ₗ[ℝ] MvPolynomial (Fin 2) ℝ where
  toFun c := ∑ ij : monIdx n, MvPolynomial.monomial (monExp ij.1) (c ij)
  map_add' c₁ c₂ := by
    simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
  map_smul' a c := by
    simp only [RingHom.id_apply, Pi.smul_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun ij _ => ?_
    rw [MvPolynomial.smul_monomial]

private lemma fromCoeffs_toCoeffs (n : ℕ) (f : MvPolynomial (Fin 2) ℝ)
    (hf : f.totalDegree ≤ n) :
    fromCoeffs n (fun ij => f.coeff (monExp ij.1)) = f := by
  ext d
  simp only [fromCoeffs, LinearMap.coe_mk, AddHom.coe_mk,
    MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  by_cases hd : d 0 + d 1 ≤ n
  · have hmem : (d 0, d 1) ∈ monIdx n := by
      simp only [monIdx, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      omega
    rw [Finset.sum_eq_single (⟨(d 0, d 1), hmem⟩ : monIdx n)]
    · rw [if_pos (monExp_surj d), monExp_surj]
    · intro b _ hne
      rw [if_neg]
      intro heq
      apply hne
      apply Subtype.ext
      exact monExp_inj (heq.trans (monExp_surj d).symm)
    · intro hnot
      exact (hnot (Finset.mem_univ _)).elim
  · symm
    have hzero : f.coeff d = 0 := by
      by_contra hne
      have hmem : d ∈ f.support := MvPolynomial.mem_support_iff.mpr hne
      have hle : d.sum (fun _ e => e) ≤ f.totalDegree :=
        Finset.le_sup (f := fun s : Fin 2 →₀ ℕ => s.sum fun _ e => e) hmem
      rw [fin2_finsupp_sum] at hle
      omega
    rw [hzero]
    symm
    apply Finset.sum_eq_zero
    intro b _
    rw [if_neg]
    intro heq
    have hb : b.1.1 + b.1.2 ≤ n := (Finset.mem_filter.mp b.2).2
    have h0 := congrArg (fun g => g 0) heq
    have h1 := congrArg (fun g => g 1) heq
    simp only [monExp_zero, monExp_one] at h0 h1
    omega

private noncomputable def evalMap (X : Finset (ℝ × ℝ)) (n : ℕ) :
    (monIdx n → ℝ) →ₗ[ℝ] (X → ℝ) where
  toFun c x := evalPt x.1 (fromCoeffs n c)
  map_add' c₁ c₂ := by
    ext x
    simp [map_add]
  map_smul' a c := by
    ext x
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [LinearMap.map_smul, Algebra.smul_def, map_mul, MvPolynomial.algebraMap_eq]
    simp [evalPt]

private lemma exists_lagrange_of_isGC {n : ℕ} {X : Finset (ℝ × ℝ)}
    (hGC : IsGC n X) (x : ℝ × ℝ) (hx : x ∈ X) :
    ∃ f : MvPolynomial (Fin 2) ℝ, f.totalDegree ≤ n ∧
      evalPt x f = 1 ∧ ∀ y ∈ X, y ≠ x → evalPt y f = 0 := by
  obtain ⟨L, _, hL⟩ := hGC.2 x hx
  let P : MvPolynomial (Fin 2) ℝ := ∏ i : Fin n, linPoly (L i)
  have hPdeg : P.totalDegree ≤ n := by
    have h := prod_totalDegree_le (Finset.univ : Finset (Fin n))
      (fun i => linPoly (L i)) (fun i _ => linPoly_totalDegree_le (L i))
    simpa using h
  have hPx : evalPt x P ≠ 0 := by
    intro h0
    have hprod : ∏ i : Fin n, evalPt x (linPoly (L i)) = 0 := by
      simpa [P, map_prod] using h0
    obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp hprod
    rw [evalPt_linPoly] at hi
    exact ((hL x hx).mp ⟨i, hi⟩) rfl
  refine ⟨MvPolynomial.C (evalPt x P)⁻¹ * P,
    (C_mul_totalDegree_le _ _).trans hPdeg, ?_, ?_⟩
  · rw [map_mul, show evalPt x (MvPolynomial.C (evalPt x P)⁻¹) = (evalPt x P)⁻¹ by simp [evalPt]]
    exact inv_mul_cancel₀ hPx
  · intro y hy hyx
    obtain ⟨i, hi⟩ := (hL y hy).mpr hyx
    have hPy : evalPt y P = 0 := by
      have : ∏ j : Fin n, evalPt y (linPoly (L j)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (by rw [evalPt_linPoly]; exact hi)
      simpa [P, map_prod] using this
    simp [map_mul, hPy]

private lemma eq_of_eval_eq_of_isGC {n : ℕ} {X : Finset (ℝ × ℝ)}
    (hGC : IsGC n X) (hcard : (monIdx n).card = X.card)
    {f g : MvPolynomial (Fin 2) ℝ} (hf : f.totalDegree ≤ n) (hg : g.totalDegree ≤ n)
    (heq : ∀ x ∈ X, evalPt x f = evalPt x g) : f = g := by
  have hsurj : Function.Surjective (evalMap X n) := by
    intro φ
    have hlag : ∀ x : X, ∃ Lx : MvPolynomial (Fin 2) ℝ, Lx.totalDegree ≤ n ∧
        evalPt x.1 Lx = 1 ∧ ∀ y ∈ X, y ≠ x.1 → evalPt y Lx = 0 :=
      fun x => exists_lagrange_of_isGC hGC x.1 x.2
    let L : X → MvPolynomial (Fin 2) ℝ := fun x => Classical.choose (hlag x)
    have hLdeg : ∀ x : X, (L x).totalDegree ≤ n := fun x => (Classical.choose_spec (hlag x)).1
    have hL1 : ∀ x : X, evalPt x.1 (L x) = 1 := fun x => (Classical.choose_spec (hlag x)).2.1
    have hL0 : ∀ x : X, ∀ y ∈ X, y ≠ x.1 → evalPt y (L x) = 0 :=
      fun x => (Classical.choose_spec (hlag x)).2.2
    let F : MvPolynomial (Fin 2) ℝ := ∑ x : X, MvPolynomial.C (φ x) * L x
    have hFdeg : F.totalDegree ≤ n :=
      sum_totalDegree_le Finset.univ n _ (fun x _ => (C_mul_totalDegree_le _ _).trans (hLdeg x))
    refine ⟨fun ij => F.coeff (monExp ij.1), ?_⟩
    ext y
    change evalPt y.1 (fromCoeffs n (fun ij => F.coeff (monExp ij.1))) = φ y
    rw [fromCoeffs_toCoeffs n F hFdeg]
    simp only [F, map_sum, map_mul, evalPt, MvPolynomial.eval_C]
    rw [Finset.sum_eq_single y]
    · rw [show MvPolynomial.eval ![y.1.1, y.1.2] (L y) = 1 from hL1 y, mul_one]
    · intro x _ hxy
      have hne : y.1 ≠ x.1 := fun h => hxy (Subtype.ext h.symm)
      rw [show MvPolynomial.eval ![y.1.1, y.1.2] (L x) = 0 from hL0 x y.1 y.2 hne, mul_zero]
    · intro hnot
      exact (hnot (Finset.mem_univ y)).elim
  have hrank : Module.finrank ℝ (monIdx n → ℝ) = Module.finrank ℝ (X → ℝ) := by
    rw [Module.finrank_pi, Module.finrank_pi, Fintype.card_coe, Fintype.card_coe, hcard]
  have hinj : Function.Injective (evalMap X n) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrank).mpr hsurj
  have hfg : evalMap X n (fun ij => f.coeff (monExp ij.1)) =
      evalMap X n (fun ij => g.coeff (monExp ij.1)) := by
    ext x
    change evalPt x.1 (fromCoeffs n (fun ij => f.coeff (monExp ij.1))) =
      evalPt x.1 (fromCoeffs n (fun ij => g.coeff (monExp ij.1)))
    rw [fromCoeffs_toCoeffs n f hf, fromCoeffs_toCoeffs n g hg]
    exact heq x.1 x.2
  have hc := hinj hfg
  rw [← fromCoeffs_toCoeffs n f hf, ← fromCoeffs_toCoeffs n g hg, hc]

private lemma dvd_prod_linPoly {ι : Type*} (u : ℝ × ℝ × ℝ) (hu : u.1 ≠ 0 ∨ u.2.1 ≠ 0)
    (s : Finset ι) (v : ι → ℝ × ℝ × ℝ) (hv : ∀ i ∈ s, (v i).1 ≠ 0 ∨ (v i).2.1 ≠ 0)
    (hdvd : linPoly u ∣ ∏ i ∈ s, linPoly (v i)) :
    ∃ i ∈ s, ∀ p : ℝ × ℝ,
      (v i).1 * p.1 + (v i).2.1 * p.2 + (v i).2.2 = 0 ↔
      u.1 * p.1 + u.2.1 * p.2 + u.2.2 = 0 := by
  rcases hu with ha | hb
  · let ψ : MvPolynomial (Fin 2) ℝ →+* Polynomial ℝ :=
      MvPolynomial.eval₂Hom Polynomial.C
        ![-(Polynomial.C (u.2.1 / u.1) * Polynomial.X + Polynomial.C (u.2.2 / u.1)), Polynomial.X]
    have hψu : ψ (linPoly u) = 0 := by
      apply Polynomial.funext
      intro t
      simp only [ψ, linPoly, map_add, map_mul, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X',
        Matrix.cons_val_zero, Matrix.cons_val_one,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_neg,
        Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero]
      field_simp [ha]
      ring
    obtain ⟨q, hq⟩ := hdvd
    have hψprod : ∏ i ∈ s, ψ (linPoly (v i)) = 0 := by
      rw [← map_prod, hq, map_mul, hψu, zero_mul]
    obtain ⟨i, hi, hψi⟩ := Finset.prod_eq_zero_iff.mp hψprod
    have h0 := congrArg (Polynomial.eval 0) hψi
    have h1 := congrArg (Polynomial.eval 1) hψi
    simp only [ψ, linPoly, map_add, map_mul, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X',
      Matrix.cons_val_zero, Matrix.cons_val_one,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_neg,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero, mul_zero, zero_add, mul_one] at h0 h1
    have hv22 : (v i).2.2 = ((v i).1 / u.1) * u.2.2 := by
      have : (v i).2.2 = (v i).1 * (u.2.2 / u.1) := by linarith
      rw [this]; ring
    have hv21 : (v i).2.1 = ((v i).1 / u.1) * u.2.1 := by
      have : (v i).2.1 = (v i).1 * (u.2.1 / u.1) := by linarith
      rw [this]; ring
    have hvi1 : (v i).1 ≠ 0 := by
      intro hzero
      rw [hzero, zero_div, zero_mul] at hv21
      rcases hv i hi with h | h
      · exact h hzero
      · exact h hv21
    have hratio : (v i).1 / u.1 ≠ 0 := div_ne_zero hvi1 ha
    refine ⟨i, hi, fun p => ?_⟩
    have hscaled : (v i).1 * p.1 + (v i).2.1 * p.2 + (v i).2.2 =
        ((v i).1 / u.1) * (u.1 * p.1 + u.2.1 * p.2 + u.2.2) := by
      rw [hv21, hv22]
      field_simp [ha]
    rw [hscaled, mul_eq_zero, or_iff_right hratio]
  · let ψ : MvPolynomial (Fin 2) ℝ →+* Polynomial ℝ :=
      MvPolynomial.eval₂Hom Polynomial.C
        ![Polynomial.X, -(Polynomial.C (u.1 / u.2.1) * Polynomial.X + Polynomial.C (u.2.2 / u.2.1))]
    have hψu : ψ (linPoly u) = 0 := by
      apply Polynomial.funext
      intro t
      simp only [ψ, linPoly, map_add, map_mul, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X',
        Matrix.cons_val_zero, Matrix.cons_val_one,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_neg,
        Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero]
      field_simp [hb]
      ring
    obtain ⟨q, hq⟩ := hdvd
    have hψprod : ∏ i ∈ s, ψ (linPoly (v i)) = 0 := by
      rw [← map_prod, hq, map_mul, hψu, zero_mul]
    obtain ⟨i, hi, hψi⟩ := Finset.prod_eq_zero_iff.mp hψprod
    have h0 := congrArg (Polynomial.eval 0) hψi
    have h1 := congrArg (Polynomial.eval 1) hψi
    simp only [ψ, linPoly, map_add, map_mul, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X',
      Matrix.cons_val_zero, Matrix.cons_val_one,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_neg,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero, mul_zero, zero_add, mul_one] at h0 h1
    have hv22 : (v i).2.2 = ((v i).2.1 / u.2.1) * u.2.2 := by
      have : (v i).2.2 = (v i).2.1 * (u.2.2 / u.2.1) := by linarith
      rw [this]; ring
    have hv1 : (v i).1 = ((v i).2.1 / u.2.1) * u.1 := by
      have : (v i).1 = (v i).2.1 * (u.1 / u.2.1) := by linarith
      rw [this]; ring
    have hvi2 : (v i).2.1 ≠ 0 := by
      intro hzero
      rw [hzero, zero_div, zero_mul] at hv1
      rcases hv i hi with h | h
      · exact h hv1
      · exact h hzero
    have hratio : (v i).2.1 / u.2.1 ≠ 0 := div_ne_zero hvi2 hb
    refine ⟨i, hi, fun p => ?_⟩
    have hscaled : (v i).1 * p.1 + (v i).2.1 * p.2 + (v i).2.2 =
        ((v i).2.1 / u.2.1) * (u.1 * p.1 + u.2.1 * p.2 + u.2.2) := by
      rw [hv1, hv22]
      field_simp [hb]
    rw [hscaled, mul_eq_zero, or_iff_right hratio]

end OMA.ProofGM7H2

open OMA.ProofGM7H2

theorem OMA.solution :
    OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1.H2 := by
  unfold OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1.H2
  dsimp only
  intro X hGC7 R hRL hR5 hGC2 C hCR D hDR hDC hBadCard y0 hy0B T0 hT0
  by_contra hC_not_T0
  let L : Finset (ℝ × ℝ) → Prop := fun l =>
    ∃ u : ℝ × ℝ × ℝ, (u.1 ≠ 0 ∨ u.2.1 ≠ 0) ∧
      l = X.filter fun p => u.1 * p.1 + u.2.1 * p.2 + u.2.2 = 0
  let U : Finset (Finset (ℝ × ℝ)) → Finset (ℝ × ℝ) := fun F => F.biUnion id
  let c : (ℝ × ℝ) → Finset (Finset (ℝ × ℝ)) → Prop := fun y T =>
    T.card = 7 ∧ (∀ l ∈ T, L l) ∧ U T = X.erase y
  let B : Finset (ℝ × ℝ) := D \ U (R.erase D)
  let M : Finset (ℝ × ℝ) := X \ U R
  have hXcard : (monIdx 7).card = X.card := by
    rw [monIdx_card_seven, hGC7.1]
  have hMcard : (monIdx 2).card = M.card := by
    rw [monIdx_card_two, hGC2.1]
  -- Canonical line equation for each line finset
  let lineOf : Finset (ℝ × ℝ) → ℝ × ℝ × ℝ := fun l =>
    if h : L l then Classical.choose h else (1, 0, 0)
  have hline_nz : ∀ l, L l → (lineOf l).1 ≠ 0 ∨ (lineOf l).2.1 ≠ 0 := by
    intro l hl
    simp only [lineOf, dif_pos hl]
    exact (Classical.choose_spec hl).1
  have hline_eq : ∀ l, L l →
      l = X.filter (fun p => evalPt p (linPoly (lineOf l)) = 0) := by
    intro l hl
    simp only [lineOf, dif_pos hl, evalPt_linPoly]
    exact (Classical.choose_spec hl).2
  have hline_sub : ∀ l, L l → l ⊆ X := by
    intro l hl
    rw [hline_eq l hl]
    exact Finset.filter_subset _ _
  have hmem_line_iff : ∀ l, L l → ∀ p ∈ X,
      p ∈ l ↔ evalPt p (linPoly (lineOf l)) = 0 := by
    intro l hl p hp
    conv_lhs => rw [hline_eq l hl]
    simp [hp]
  -- Product polynomial of a cover T
  let P_of : Finset (Finset (ℝ × ℝ)) → MvPolynomial (Fin 2) ℝ :=
    fun T => ∏ m ∈ T, linPoly (lineOf m)
  have hP_deg : ∀ y T, c y T → (P_of T).totalDegree ≤ 7 := by
    intro y T hT
    change (∏ m ∈ T, linPoly (lineOf m)).totalDegree ≤ 7
    rw [← hT.1]
    exact prod_totalDegree_le T (fun m => linPoly (lineOf m))
      (fun m _ => linPoly_totalDegree_le _)
  have hP_eval_zero_iff : ∀ y ∈ X, ∀ T, c y T → ∀ z ∈ X,
      evalPt z (P_of T) = 0 ↔ z ≠ y := by
    intro y hy T hT z hz
    simp only [P_of, map_prod, Finset.prod_eq_zero_iff]
    constructor
    · rintro ⟨m, hmT, hm0⟩
      have hzm : z ∈ m := (hmem_line_iff m (hT.2.1 m hmT) z hz).mpr hm0
      have hzUT : z ∈ U T := Finset.mem_biUnion.mpr ⟨m, hmT, hzm⟩
      rw [hT.2.2] at hzUT
      exact (Finset.mem_erase.mp hzUT).1
    · intro hzy
      have hzUT : z ∈ U T := by
        rw [hT.2.2]
        exact Finset.mem_erase.mpr ⟨hzy, hz⟩
      obtain ⟨m, hmT, hzm⟩ := Finset.mem_biUnion.mp hzUT
      exact ⟨m, hmT, (hmem_line_iff m (hT.2.1 m hmT) z hz).mp hzm⟩
  have hP_self_ne : ∀ y ∈ X, ∀ T, c y T → evalPt y (P_of T) ≠ 0 := by
    intro y hy T hT h0
    exact ((hP_eval_zero_iff y hy T hT y hy).mp h0) rfl
  let L_poly : (ℝ × ℝ) → Finset (Finset (ℝ × ℝ)) → MvPolynomial (Fin 2) ℝ :=
    fun y T => MvPolynomial.C (evalPt y (P_of T))⁻¹ * P_of T
  have hLpoly_deg : ∀ y T, c y T → (L_poly y T).totalDegree ≤ 7 := by
    intro y T hT
    exact (C_mul_totalDegree_le _ _).trans (hP_deg y T hT)
  have hLpoly_eval : ∀ y ∈ X, ∀ T, c y T → ∀ z ∈ X,
      evalPt z (L_poly y T) = if z = y then 1 else 0 := by
    intro y hy T hT z hz
    by_cases hzy : z = y
    · subst hzy
      simp only [L_poly, map_mul, evalPt, MvPolynomial.eval_C, if_true]
      exact inv_mul_cancel₀ (hP_self_ne z hz T hT)
    · simp only [L_poly, map_mul, if_neg hzy]
      rw [(hP_eval_zero_iff y hy T hT z hz).mpr hzy, mul_zero]
  have hC_dvd_P_imp : ∀ T, (∀ m ∈ T, L m) → linPoly (lineOf C) ∣ P_of T → C ∈ T := by
    intro T hTL hdvd
    obtain ⟨m, hmT, hiff⟩ := dvd_prod_linPoly (lineOf C) (hline_nz C (hRL C hCR))
      T (fun m => lineOf m) (fun m hm => hline_nz m (hTL m hm)) hdvd
    have hmC : m = C := by
      rw [hline_eq m (hTL m hmT), hline_eq C (hRL C hCR)]
      ext p
      simp only [Finset.mem_filter, evalPt_linPoly]
      exact and_congr_right fun _ => hiff p
    rwa [← hmC]
  -- Basic memberships for y0
  have hB_sub_D : B ⊆ D := Finset.sdiff_subset
  have hD_sub_X : D ⊆ X := hline_sub D (hRL D hDR)
  have hy0D : y0 ∈ D := hB_sub_D hy0B
  have hy0X : y0 ∈ X := hD_sub_X hy0D
  have hy0UR : y0 ∈ U R := Finset.mem_biUnion.mpr ⟨D, hDR, hy0D⟩
  have hy0_not_M : y0 ∉ M := by
    intro hm
    exact (Finset.mem_sdiff.mp hm).2 hy0UR
  -- Show y0 is in the bad filter
  have hy0_bad : y0 ∈ B.filter (fun y => ∀ T, c y T → C ∉ T) := by
    rw [Finset.mem_filter]
    refine ⟨hy0B, fun T' hT' hCT' => hC_not_T0 ?_⟩
    have hdvdT' : linPoly (lineOf C) ∣ P_of T' := Finset.dvd_prod_of_mem _ hCT'
    have hLeq : L_poly y0 T' = L_poly y0 T0 := by
      apply eq_of_eval_eq_of_isGC hGC7 hXcard (hLpoly_deg y0 T' hT') (hLpoly_deg y0 T0 hT0)
      intro z hz
      rw [hLpoly_eval y0 hy0X T' hT' z hz, hLpoly_eval y0 hy0X T0 hT0 z hz]
    have hdvdL : linPoly (lineOf C) ∣ L_poly y0 T0 := by
      rw [← hLeq]
      exact dvd_mul_of_dvd_right hdvdT' _
    have hP0_eq : P_of T0 = MvPolynomial.C (evalPt y0 (P_of T0)) * L_poly y0 T0 := by
      simp only [L_poly, ← mul_assoc, ← map_mul, mul_inv_cancel₀ (hP_self_ne y0 hy0X T0 hT0),
        map_one, one_mul]
    exact hC_dvd_P_imp T0 hT0.2.1 (by rw [hP0_eq]; exact dvd_mul_of_dvd_right hdvdL _)
  -- Every other y ∈ B.erase y0 has a cover containing C
  have hgood_exists : ∀ y ∈ B.erase y0, ∃ T, c y T ∧ C ∈ T := by
    intro y hy
    have hne : y ≠ y0 := (Finset.mem_erase.mp hy).1
    have hyB : y ∈ B := (Finset.mem_erase.mp hy).2
    have hnotbad : y ∉ B.filter (fun z => ∀ T, c z T → C ∉ T) := by
      intro hmem
      have hpair : ({y, y0} : Finset (ℝ × ℝ)) ⊆ B.filter (fun z => ∀ T, c z T → C ∉ T) := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      have h2 : 2 ≤ (B.filter (fun z => ∀ T, c z T → C ∉ T)).card := by
        calc 2 = ({y, y0} : Finset (ℝ × ℝ)).card := (Finset.card_pair hne).symm
          _ ≤ (B.filter (fun z => ∀ T, c z T → C ∉ T)).card := Finset.card_le_card hpair
      have hBad : (B.filter (fun z => ∀ T, c z T → C ∉ T)).card ≤ 1 := hBadCard
      omega
    simp only [Finset.mem_filter, not_and, not_forall, Classical.not_not] at hnotbad
    obtain ⟨T, hT, hCT⟩ := hnotbad hyB
    exact ⟨T, hT, hCT⟩
  -- Build a cubic H vanishing on M with evalPt y0 H ≠ 0 using IsGC 2 M
  have hlagM : ∀ m : M, ∃ q : MvPolynomial (Fin 2) ℝ, q.totalDegree ≤ 2 ∧
      evalPt m.1 q = 1 ∧ ∀ z ∈ M, z ≠ m.1 → evalPt z q = 0 :=
    fun m => exists_lagrange_of_isGC hGC2 m.1 m.2
  let qM : M → MvPolynomial (Fin 2) ℝ := fun m => Classical.choose (hlagM m)
  have hqM_deg : ∀ m : M, (qM m).totalDegree ≤ 2 := fun m => (Classical.choose_spec (hlagM m)).1
  have hqM_1 : ∀ m : M, evalPt m.1 (qM m) = 1 := fun m => (Classical.choose_spec (hlagM m)).2.1
  have hqM_0 : ∀ m : M, ∀ z ∈ M, z ≠ m.1 → evalPt z (qM m) = 0 :=
    fun m => (Classical.choose_spec (hlagM m)).2.2
  have hsum_qM : (∑ m : M, qM m) = 1 := by
    apply eq_of_eval_eq_of_isGC hGC2 hMcard
      (sum_totalDegree_le Finset.univ 2 qM (fun m _ => hqM_deg m))
      (by simp)
    intro z hz
    simp only [map_sum, map_one]
    rw [Finset.sum_eq_single (⟨z, hz⟩ : M)]
    · exact hqM_1 ⟨z, hz⟩
    · intro m _ hmz
      have hne : z ≠ m.1 := fun h => hmz (Subtype.ext h.symm)
      exact hqM_0 m z hz hne
    · intro hnot
      exact (hnot (Finset.mem_univ _)).elim
  have hex_m0 : ∃ m0 : M, evalPt y0 (qM m0) ≠ 0 := by
    by_contra hall
    push Not at hall
    have h1 : evalPt y0 (1 : MvPolynomial (Fin 2) ℝ) = 1 := map_one _
    rw [← hsum_qM, map_sum] at h1
    have h0 : ∑ m : M, evalPt y0 (qM m) = 0 := Finset.sum_eq_zero (fun m _ => hall m)
    linarith
  obtain ⟨m0, hm0_ne⟩ := hex_m0
  have hm0_ne_y0 : m0.1 ≠ y0 := fun h => hy0_not_M (h ▸ m0.2)
  let l3 : MvPolynomial (Fin 2) ℝ :=
    linPoly (y0.1 - m0.1.1, y0.2 - m0.1.2,
      -(m0.1.1 * (y0.1 - m0.1.1) + m0.1.2 * (y0.2 - m0.1.2)))
  have hl3_m0 : evalPt m0.1 l3 = 0 := by
    simp only [l3, evalPt_linPoly]
    ring
  have hl3_y0 : evalPt y0 l3 ≠ 0 := by
    simp only [l3, evalPt_linPoly]
    intro h0
    have hsq : (y0.1 - m0.1.1) ^ 2 + (y0.2 - m0.1.2) ^ 2 = 0 := by linarith
    have h1 : y0.1 - m0.1.1 = 0 := by nlinarith
    have h2 : y0.2 - m0.1.2 = 0 := by nlinarith
    exact hm0_ne_y0 (Prod.ext (by linarith) (by linarith))
  let H : MvPolynomial (Fin 2) ℝ := l3 * qM m0
  have hH_deg : H.totalDegree ≤ 3 := by
    calc H.totalDegree ≤ l3.totalDegree + (qM m0).totalDegree := MvPolynomial.totalDegree_mul _ _
      _ ≤ 1 + 2 := Nat.add_le_add (linPoly_totalDegree_le _) (hqM_deg m0)
      _ = 3 := by omega
  have hH_M : ∀ z ∈ M, evalPt z H = 0 := by
    intro z hz
    by_cases hzm : z = m0.1
    · rw [hzm, map_mul, hl3_m0, zero_mul]
    · rw [map_mul, hqM_0 m0 z hz hzm, mul_zero]
  have hH_y0 : evalPt y0 H ≠ 0 := by
    change evalPt y0 (l3 * qM m0) ≠ 0
    rw [map_mul]
    exact mul_ne_zero hl3_y0 hm0_ne
  -- Q = product of the 4 lines in R.erase D
  let Q : MvPolynomial (Fin 2) ℝ := ∏ l ∈ R.erase D, linPoly (lineOf l)
  have hQ_deg : Q.totalDegree ≤ 4 := by
    change (∏ l ∈ R.erase D, linPoly (lineOf l)).totalDegree ≤ 4
    have hcard : (R.erase D).card = 4 := by rw [Finset.card_erase_of_mem hDR, hR5]
    rw [← hcard]
    exact prod_totalDegree_le (R.erase D) (fun l => linPoly (lineOf l))
      (fun l _ => linPoly_totalDegree_le _)
  have hC_dvd_Q : linPoly (lineOf C) ∣ Q :=
    Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr ⟨hDC.symm, hCR⟩)
  have hQ_y0 : evalPt y0 Q ≠ 0 := by
    simp only [Q, map_prod, Finset.prod_ne_zero_iff]
    intro l hl h0
    have hlR : l ∈ R := Finset.mem_of_mem_erase hl
    have hy0l : y0 ∈ l := (hmem_line_iff l (hRL l hlR) y0 hy0X).mpr h0
    have hy0U : y0 ∈ U (R.erase D) := Finset.mem_biUnion.mpr ⟨l, hl, hy0l⟩
    exact (Finset.mem_sdiff.mp hy0B).2 hy0U
  have hQ_URD : ∀ z ∈ U (R.erase D), evalPt z Q = 0 := by
    intro z hz
    obtain ⟨l, hl, hzl⟩ := Finset.mem_biUnion.mp hz
    have hlR : l ∈ R := Finset.mem_of_mem_erase hl
    have hzX : z ∈ X := hline_sub l (hRL l hlR) hzl
    simp only [Q, map_prod]
    exact Finset.prod_eq_zero hl ((hmem_line_iff l (hRL l hlR) z hzX).mp hzl)
  -- Compare QH and Lagrange expansion over B
  let QH : MvPolynomial (Fin 2) ℝ := Q * H
  have hQH_deg : QH.totalDegree ≤ 7 := by
    calc QH.totalDegree ≤ Q.totalDegree + H.totalDegree := MvPolynomial.totalDegree_mul _ _
      _ ≤ 4 + 3 := Nat.add_le_add hQ_deg hH_deg
      _ = 7 := by omega
  have hQH_y0 : evalPt y0 QH ≠ 0 := by
    change evalPt y0 (Q * H) ≠ 0
    rw [map_mul]
    exact mul_ne_zero hQ_y0 hH_y0
  let Ly : (ℝ × ℝ) → MvPolynomial (Fin 2) ℝ := fun y =>
    if h : y ∈ B.erase y0 then L_poly y (Classical.choose (hgood_exists y h)) else 0
  have hLy_deg : ∀ y ∈ B.erase y0, (Ly y).totalDegree ≤ 7 := by
    intro y hy
    simp only [Ly, dif_pos hy]
    exact hLpoly_deg y _ (Classical.choose_spec (hgood_exists y hy)).1
  have hLy_eval : ∀ y ∈ B.erase y0, ∀ z ∈ X,
      evalPt z (Ly y) = if z = y then 1 else 0 := by
    intro y hy z hz
    simp only [Ly, dif_pos hy]
    have hyX : y ∈ X := hD_sub_X (hB_sub_D (Finset.mem_of_mem_erase hy))
    exact hLpoly_eval y hyX _ (Classical.choose_spec (hgood_exists y hy)).1 z hz
  have hC_dvd_Ly : ∀ y ∈ B.erase y0, linPoly (lineOf C) ∣ Ly y := by
    intro y hy
    simp only [Ly, dif_pos hy, L_poly]
    have hCT := (Classical.choose_spec (hgood_exists y hy)).2
    exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hCT) _
  let sumRest : MvPolynomial (Fin 2) ℝ :=
    ∑ y ∈ B.erase y0, MvPolynomial.C (evalPt y QH) * Ly y
  let RHS : MvPolynomial (Fin 2) ℝ :=
    MvPolynomial.C (evalPt y0 QH) * L_poly y0 T0 + sumRest
  have hRHS_deg : RHS.totalDegree ≤ 7 := by
    have h1 : (MvPolynomial.C (evalPt y0 QH) * L_poly y0 T0).totalDegree ≤ 7 :=
      (C_mul_totalDegree_le _ _).trans (hLpoly_deg y0 T0 hT0)
    have h2 : sumRest.totalDegree ≤ 7 :=
      sum_totalDegree_le (B.erase y0) 7 _
        (fun y hy => (C_mul_totalDegree_le _ _).trans (hLy_deg y hy))
    exact (MvPolynomial.totalDegree_add _ _).trans (max_le h1 h2)
  have hQH_eq_RHS : QH = RHS := by
    apply eq_of_eval_eq_of_isGC hGC7 hXcard hQH_deg hRHS_deg
    intro z hz
    simp only [RHS, sumRest, map_add, map_sum, map_mul, evalPt, MvPolynomial.eval_C]
    change evalPt z QH =
      evalPt y0 QH * evalPt z (L_poly y0 T0) +
        ∑ y ∈ B.erase y0, evalPt y QH * evalPt z (Ly y)
    rw [hLpoly_eval y0 hy0X T0 hT0 z hz]
    by_cases hzy0 : z = y0
    · subst hzy0
      have hrest : ∑ y ∈ B.erase z, evalPt y QH * evalPt z (Ly y) = 0 := by
        apply Finset.sum_eq_zero
        intro y hy
        rw [hLy_eval y hy z hz, if_neg (Finset.mem_erase.mp hy).1.symm, mul_zero]
      rw [if_pos rfl, mul_one, hrest, add_zero]
    · rw [if_neg hzy0, mul_zero, zero_add]
      by_cases hzB : z ∈ B
      · have hzBe : z ∈ B.erase y0 := Finset.mem_erase.mpr ⟨hzy0, hzB⟩
        rw [Finset.sum_eq_single z]
        · rw [hLy_eval z hzBe z hz, if_pos rfl, mul_one]
        · intro y hy hyz
          rw [hLy_eval y hy z hz, if_neg hyz.symm, mul_zero]
        · intro hnot
          exact (hnot hzBe).elim
      · have hrest : ∑ y ∈ B.erase y0, evalPt y QH * evalPt z (Ly y) = 0 := by
          apply Finset.sum_eq_zero
          intro y hy
          have hzy : z ≠ y := fun h => hzB (h ▸ Finset.mem_of_mem_erase hy)
          rw [hLy_eval y hy z hz, if_neg hzy, mul_zero]
        rw [hrest]
        by_cases hzUR : z ∈ U R
        · obtain ⟨l, hlR, hzl⟩ := Finset.mem_biUnion.mp hzUR
          by_cases hlD : l = D
          · subst hlD
            have hzURD : z ∈ U (R.erase l) := by
              by_contra hnot
              exact hzB (Finset.mem_sdiff.mpr ⟨hzl, hnot⟩)
            rw [map_mul, hQ_URD z hzURD, zero_mul]
          · have hzURD : z ∈ U (R.erase D) :=
              Finset.mem_biUnion.mpr ⟨l, Finset.mem_erase.mpr ⟨hlD, hlR⟩, hzl⟩
            rw [map_mul, hQ_URD z hzURD, zero_mul]
        · have hzM : z ∈ M := Finset.mem_sdiff.mpr ⟨hz, hzUR⟩
          rw [map_mul, hH_M z hzM, mul_zero]
  -- Extract divisibility linPoly (lineOf C) ∣ P_of T0
  have hdvd_QH : linPoly (lineOf C) ∣ QH := dvd_mul_of_dvd_left hC_dvd_Q H
  have hdvd_rest : linPoly (lineOf C) ∣ sumRest := by
    apply Finset.dvd_sum
    intro y hy
    exact dvd_mul_of_dvd_right (hC_dvd_Ly y hy) _
  have hdvd_term : linPoly (lineOf C) ∣ MvPolynomial.C (evalPt y0 QH) * L_poly y0 T0 := by
    have hsub : MvPolynomial.C (evalPt y0 QH) * L_poly y0 T0 = QH - sumRest :=
      eq_sub_of_add_eq hQH_eq_RHS.symm
    rw [hsub]
    exact dvd_sub hdvd_QH hdvd_rest
  have hdvd_P0 : linPoly (lineOf C) ∣ P_of T0 := by
    have hscale : P_of T0 =
        MvPolynomial.C (evalPt y0 (P_of T0) * (evalPt y0 QH)⁻¹) *
          (MvPolynomial.C (evalPt y0 QH) * L_poly y0 T0) := by
      simp only [L_poly, ← mul_assoc, ← map_mul]
      have h1 : evalPt y0 (P_of T0) * (evalPt y0 QH)⁻¹ * evalPt y0 QH *
          (evalPt y0 (P_of T0))⁻¹ = 1 := by
        field_simp [hQH_y0, hP_self_ne y0 hy0X T0 hT0]
      rw [h1, map_one, one_mul]
    rw [hscale]
    exact dvd_mul_of_dvd_right hdvd_term _
  exact hC_not_T0 (hC_dvd_P_imp T0 hT0.2.1 hdvd_P0)
