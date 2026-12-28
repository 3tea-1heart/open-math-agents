import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1

open Finset MvPolynomial

private lemma natDegree_aeval_line (c b : ℝ) (F : MvPolynomial (Fin 2) ℝ) :
    (MvPolynomial.aeval ![Polynomial.C c * Polynomial.X + Polynomial.C b, Polynomial.X] F).natDegree ≤
      F.totalDegree := by
  classical
  conv_lhs => rw [F.as_sum, map_sum]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro s hs
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  have h1 : (Polynomial.C c * Polynomial.X + Polynomial.C b).natDegree ≤ 1 := by
    refine (Polynomial.natDegree_add_le _ _).trans ?_
    simp only [Polynomial.natDegree_C, max_le_iff, zero_le, and_true]
    exact (Polynomial.natDegree_C_mul_le c Polynomial.X).trans Polynomial.natDegree_X_le
  have hdeg :
      ((Polynomial.C (MvPolynomial.coeff s F) : Polynomial ℝ) *
        ((Polynomial.C c * Polynomial.X + Polynomial.C b) ^ s 0 * Polynomial.X ^ s 1)).natDegree ≤
        s 0 + s 1 := by
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    refine (Polynomial.natDegree_mul_le).trans ?_
    have hp1 : ((Polynomial.C c * Polynomial.X + Polynomial.C b) ^ s 0).natDegree ≤ s 0 := by
      simpa using (Polynomial.natDegree_pow_le (p := Polynomial.C c * Polynomial.X + Polynomial.C b) (n := s 0)).trans
        (Nat.mul_le_mul_left (s 0) h1)
    have hp2 : (Polynomial.X ^ s 1 : Polynomial ℝ).natDegree ≤ s 1 := by
      simpa using (Polynomial.natDegree_pow_le (p := (Polynomial.X : Polynomial ℝ)) (n := s 1)).trans
        (Nat.mul_le_mul_left (s 1) Polynomial.natDegree_X_le)
    omega
  have hsum_le : s 0 + s 1 ≤ F.totalDegree := by
    have hle := MvPolynomial.le_totalDegree hs
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at hle
    exact hle
  simpa [mul_assoc] using hdeg.trans hsum_le

private lemma totalDegree_add_one_le_mul_linear_x (u1 u2 u3 : ℝ) (hu1 : u1 ≠ 0)
    (G : MvPolynomial (Fin 2) ℝ) (hG : G ≠ 0) :
    G.totalDegree + 1 ≤
      ((C u1 * X 0 + C u2 * X 1 + C u3) * G).totalDegree := by
  classical
  have hne : G.support.Nonempty := MvPolynomial.support_nonempty.mpr hG
  let top := G.support.filter fun m => m 0 + m 1 = G.totalDegree
  have htop_ne : top.Nonempty := by
    have hmem : G.totalDegree ∈ G.support.image (fun m : Fin 2 →₀ ℕ => m.sum fun _ k => k) := by
      have : G.totalDegree = G.support.sup (fun m : Fin 2 →₀ ℕ => m.sum fun _ k => k) := rfl
      obtain ⟨m, hm, hmeq⟩ := Finset.exists_mem_eq_sup G.support hne (fun m : Fin 2 →₀ ℕ => m.sum fun _ k => k)
      exact mem_image.mpr ⟨m, hm, hmeq.symm⟩
    obtain ⟨m, hm, hmeq⟩ := mem_image.mp hmem
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at hmeq
    exact ⟨m, mem_filter.mpr ⟨hm, hmeq⟩⟩
  obtain ⟨m, hm_top, hm_max⟩ := Finset.exists_max_image top (fun m => m 0) htop_ne
  have hm_supp : m ∈ G.support := (mem_filter.mp hm_top).1
  have hm_deg : m 0 + m 1 = G.totalDegree := (mem_filter.mp hm_top).2
  let m' : Fin 2 →₀ ℕ := m + Finsupp.single 0 1
  have hm'_deg : m' 0 + m' 1 = G.totalDegree + 1 := by
    simp only [m', Finsupp.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0)]
    omega
  have hcoeff_m' : coeff m' G = 0 := by
    by_contra hne0
    have hle := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hne0)
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at hle
    omega
  have hcoeff_X0 : coeff m' (X 0 * G) = coeff m G := by
    rw [show m' = Finsupp.single 0 1 + m by simp [m', add_comm], MvPolynomial.coeff_X_mul]
  have hcoeff_X1 : coeff m' (X 1 * G) = 0 := by
    by_cases h1 : 1 ≤ m 1
    · let m'' : Fin 2 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![m 0 + 1, m 1 - 1]
      have hm'_eq : m' = m'' + Finsupp.single 1 1 := by
        ext i
        fin_cases i
        · simp [m', m'']
        · simp [m', m'']; omega
      rw [hm'_eq, add_comm m'' (Finsupp.single 1 1), MvPolynomial.coeff_X_mul]
      by_contra hne0
      have hm''_supp : m'' ∈ G.support := MvPolynomial.mem_support_iff.mpr hne0
      have hm''_deg : m'' 0 + m'' 1 = G.totalDegree := by
        simp [m'']; omega
      have hle := hm_max m'' (mem_filter.mpr ⟨hm''_supp, hm''_deg⟩)
      simp [m''] at hle
    · rw [MvPolynomial.coeff_mul]
      apply Finset.sum_eq_zero
      intro x hx
      simp at hx
      by_cases hx1 : x.1 = Finsupp.single 1 1
      · exfalso
        have h := congrArg (fun f : Fin 2 →₀ ℕ => f 1) hx
        simp only [hx1, m', Finsupp.add_apply, Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0)] at h
        omega
      · rw [MvPolynomial.coeff_X, if_neg (Ne.symm hx1), zero_mul]
  have hcoeff_prod : coeff m' ((C u1 * X 0 + C u2 * X 1 + C u3) * G) = u1 * coeff m G := by
    rw [add_mul, add_mul, MvPolynomial.coeff_add, MvPolynomial.coeff_add, mul_assoc, mul_assoc,
      MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul,
      hcoeff_X0, hcoeff_X1, hcoeff_m']
    ring
  have hm'_supp : m' ∈ ((C u1 * X 0 + C u2 * X 1 + C u3) * G).support := by
    rw [MvPolynomial.mem_support_iff, hcoeff_prod]
    exact mul_ne_zero hu1 (MvPolynomial.mem_support_iff.mp hm_supp)
  have hle := MvPolynomial.le_totalDegree hm'_supp
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at hle
  omega

private lemma factor_line_x (u1 u2 u3 : ℝ) (hu1 : u1 ≠ 0)
    (F : MvPolynomial (Fin 2) ℝ) (S : Finset (ℝ × ℝ))
    (hS_line : ∀ p ∈ S, u1 * p.1 + u2 * p.2 + u3 = 0)
    (hS_zero : ∀ p ∈ S, MvPolynomial.aeval ![p.1, p.2] F = 0)
    (hS_card : F.totalDegree < S.card) :
    ∃ G : MvPolynomial (Fin 2) ℝ,
      F = (C u1 * X 0 + C u2 * X 1 + C u3) * G := by
  classical
  let c : ℝ := -u2 / u1
  let b : ℝ := -u3 / u1
  let q : MvPolynomial (Fin 1) ℝ := C c * X 0 + C b
  let P : Polynomial (MvPolynomial (Fin 1) ℝ) := MvPolynomial.finSuccEquiv ℝ 1 F
  let toPoly : MvPolynomial (Fin 1) ℝ →ₐ[ℝ] Polynomial ℝ :=
    MvPolynomial.aeval (fun _ : Fin 1 => (Polynomial.X : Polynomial ℝ))
  let g : Polynomial ℝ := toPoly (Polynomial.eval q P)
  have hg_eq : g = MvPolynomial.aeval ![Polynomial.C c * Polynomial.X + Polynomial.C b, Polynomial.X] F := by
    let φ₁ : MvPolynomial (Fin 2) ℝ →+* Polynomial ℝ :=
      toPoly.toRingHom.comp ((Polynomial.evalRingHom q).comp (MvPolynomial.finSuccEquiv ℝ 1).toRingHom)
    let φ₂ : MvPolynomial (Fin 2) ℝ →+* Polynomial ℝ :=
      (MvPolynomial.aeval ![Polynomial.C c * Polynomial.X + Polynomial.C b, Polynomial.X]).toRingHom
    change φ₁ F = φ₂ F
    have hφ : φ₁ = φ₂ := by
      apply MvPolynomial.ringHom_ext
      · intro r
        simp only [φ₁, φ₂, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          RingEquiv.toRingHom_eq_coe, AlgEquiv.coe_ringEquiv, Polynomial.coe_evalRingHom,
          MvPolynomial.aeval_C]
        have hCr : MvPolynomial.finSuccEquiv ℝ 1 (C r) = Polynomial.C (C r) :=
          (MvPolynomial.finSuccEquiv ℝ 1).commutes r
        rw [hCr, Polynomial.eval_C]
        simp [toPoly, Polynomial.algebraMap_eq]
      · intro i
        fin_cases i
        · simp only [φ₁, φ₂, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
            RingEquiv.toRingHom_eq_coe, AlgEquiv.coe_ringEquiv, Polynomial.coe_evalRingHom,
            MvPolynomial.aeval_X, Fin.zero_eta, Matrix.cons_val_zero]
          rw [MvPolynomial.finSuccEquiv_X_zero, Polynomial.eval_X]
          simp [toPoly, q]
        · simp only [φ₁, φ₂, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
            RingEquiv.toRingHom_eq_coe, AlgEquiv.coe_ringEquiv, Polynomial.coe_evalRingHom,
            MvPolynomial.aeval_X, Fin.mk_one, Matrix.cons_val_one]
          have hX1 : MvPolynomial.finSuccEquiv ℝ 1 (X (1 : Fin 2)) = Polynomial.C (X (0 : Fin 1)) :=
            MvPolynomial.finSuccEquiv_X_succ (j := (0 : Fin 1))
          rw [hX1, Polynomial.eval_C]
          simp [toPoly]
    exact RingHom.congr_fun hφ F
  have hg_eval : ∀ t : ℝ, g.eval t = MvPolynomial.aeval ![c * t + b, t] F := by
    intro t
    rw [hg_eq]
    let ψ₁ : MvPolynomial (Fin 2) ℝ →ₐ[ℝ] ℝ :=
      (Polynomial.aeval t).comp
        (MvPolynomial.aeval ![Polynomial.C c * Polynomial.X + Polynomial.C b, Polynomial.X])
    let ψ₂ : MvPolynomial (Fin 2) ℝ →ₐ[ℝ] ℝ := MvPolynomial.aeval ![c * t + b, t]
    change ψ₁ F = ψ₂ F
    congr 1
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [ψ₁, ψ₂]
  have hg_zero : g = 0 := by
    by_contra hg_ne
    have hp1 : ∀ p ∈ S, p.1 = c * p.2 + b := by
      intro p hp
      have hl := hS_line p hp
      dsimp [c, b]
      field_simp [hu1]
      linarith
    have hinj : Set.InjOn Prod.snd (S : Set (ℝ × ℝ)) := by
      intro p₁ hp₁ p₂ hp₂ heq
      ext
      · rw [hp1 p₁ hp₁, hp1 p₂ hp₂, heq]
      · exact heq
    have hsub : S.image Prod.snd ⊆ g.roots.toFinset := by
      intro t ht
      obtain ⟨p, hp, rfl⟩ := mem_image.mp ht
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hg_ne, Polynomial.IsRoot.def, hg_eval]
      rw [← hp1 p hp]
      exact hS_zero p hp
    have hcard_le : S.card ≤ g.natDegree := by
      calc S.card = (S.image Prod.snd).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ g.roots.toFinset.card := Finset.card_le_card hsub
        _ ≤ g.roots.card := Multiset.toFinset_card_le g.roots
        _ ≤ g.natDegree := Polynomial.card_roots' g
    have hdeg_le : g.natDegree ≤ F.totalDegree := by
      rw [hg_eq]
      exact natDegree_aeval_line c b F
    omega
  have hroot : Polynomial.eval q P = 0 := by
    have hinv : Polynomial.aeval (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℝ) g =
        Polynomial.eval q P := by
      let idHom : MvPolynomial (Fin 1) ℝ →ₐ[ℝ] MvPolynomial (Fin 1) ℝ :=
        (Polynomial.aeval (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℝ)).comp toPoly
      have hid : idHom = AlgHom.id ℝ (MvPolynomial (Fin 1) ℝ) := by
        apply MvPolynomial.algHom_ext
        intro i
        fin_cases i
        simp [idHom, toPoly]
      exact AlgHom.congr_fun hid (Polynomial.eval q P)
    rw [← hinv, hg_zero, map_zero]
  have hdvd : Polynomial.X - Polynomial.C q ∣ P :=
    Polynomial.dvd_iff_isRoot.mpr hroot
  obtain ⟨Q, hQ⟩ := hdvd
  let G' : MvPolynomial (Fin 2) ℝ := (MvPolynomial.finSuccEquiv ℝ 1).symm Q
  have hF_eq : F = (X 0 - (C c * X 1 + C b)) * G' := by
    apply (MvPolynomial.finSuccEquiv ℝ 1).injective
    rw [map_mul]
    have hlin : MvPolynomial.finSuccEquiv ℝ 1 (X 0 - (C c * X 1 + C b)) =
        Polynomial.X - Polynomial.C q := by
      have hX1 : MvPolynomial.finSuccEquiv ℝ 1 (X (1 : Fin 2)) = Polynomial.C (X (0 : Fin 1)) :=
        MvPolynomial.finSuccEquiv_X_succ (j := (0 : Fin 1))
      have hC : ∀ r : ℝ, MvPolynomial.finSuccEquiv ℝ 1 (C r) = Polynomial.C (C r) := fun r =>
        (MvPolynomial.finSuccEquiv ℝ 1).commutes r
      simp only [map_sub, map_add, map_mul, MvPolynomial.finSuccEquiv_X_zero, hC, hX1, q]
    rw [hlin, AlgEquiv.apply_symm_apply]
    exact hQ
  refine ⟨C u1⁻¹ * G', ?_⟩
  have hlin_eq : (C u1 * X 0 + C u2 * X 1 + C u3 : MvPolynomial (Fin 2) ℝ) =
      C u1 * (X 0 - (C c * X 1 + C b)) := by
    have hc : u1 * c = -u2 := by dsimp [c]; field_simp [hu1]
    have hb : u1 * b = -u3 := by dsimp [b]; field_simp [hu1]
    calc (C u1 * X (0 : Fin 2) + C u2 * X (1 : Fin 2) + C u3 : MvPolynomial (Fin 2) ℝ)
        = C u1 * X 0 - C (u1 * c) * X 1 - C (u1 * b) := by
            rw [hc, hb]; simp [map_neg, sub_eq_add_neg]
      _ = C u1 * (X 0 - (C c * X 1 + C b)) := by
            rw [map_mul, map_mul]; ring
  rw [hlin_eq]
  calc F = (X 0 - (C c * X 1 + C b)) * G' := hF_eq
    _ = C (u1 * u1⁻¹) * ((X 0 - (C c * X 1 + C b)) * G') := by
          rw [mul_inv_cancel₀ hu1, map_one, one_mul]
    _ = C u1 * (X 0 - (C c * X 1 + C b)) * (C u1⁻¹ * G') := by
          rw [map_mul]; ring

private lemma factor_line (u1 u2 u3 : ℝ) (hu : u1 ≠ 0 ∨ u2 ≠ 0)
    (F : MvPolynomial (Fin 2) ℝ) (S : Finset (ℝ × ℝ))
    (hS_line : ∀ p ∈ S, u1 * p.1 + u2 * p.2 + u3 = 0)
    (hS_zero : ∀ p ∈ S, MvPolynomial.aeval ![p.1, p.2] F = 0)
    (hS_card : F.totalDegree < S.card) :
    ∃ G : MvPolynomial (Fin 2) ℝ,
      F = (C u1 * X 0 + C u2 * X 1 + C u3) * G ∧
      (G ≠ 0 → G.totalDegree + 1 ≤ F.totalDegree) := by
  classical
  rcases hu with hu1 | hu2
  · obtain ⟨G, hG⟩ := factor_line_x u1 u2 u3 hu1 F S hS_line hS_zero hS_card
    refine ⟨G, hG, fun hGne => ?_⟩
    rw [hG]
    exact totalDegree_add_one_le_mul_linear_x u1 u2 u3 hu1 G hGne
  · let sw : Equiv.Perm (Fin 2) := Equiv.swap 0 1
    let swAlg : MvPolynomial (Fin 2) ℝ ≃ₐ[ℝ] MvPolynomial (Fin 2) ℝ :=
      MvPolynomial.renameEquiv ℝ sw
    have hdeg_sw : ∀ P : MvPolynomial (Fin 2) ℝ, (swAlg P).totalDegree = P.totalDegree := by
      intro P
      exact MvPolynomial.totalDegree_renameEquiv sw P
    let F' := swAlg F
    let S' := S.image Prod.swap
    have hS'_card : F'.totalDegree < S'.card := by
      rw [hdeg_sw]
      have hinj : Function.Injective (Prod.swap : ℝ × ℝ → ℝ × ℝ) := Prod.swap_injective
      rw [Finset.card_image_of_injective S hinj]
      exact hS_card
    have hS'_line : ∀ p ∈ S', u2 * p.1 + u1 * p.2 + u3 = 0 := by
      intro p hp
      obtain ⟨q, hq, rfl⟩ := mem_image.mp hp
      have := hS_line q hq
      simp only [Prod.fst_swap, Prod.snd_swap]
      linarith
    have hS'_zero : ∀ p ∈ S', MvPolynomial.aeval ![p.1, p.2] F' = 0 := by
      intro p hp
      obtain ⟨q, hq, rfl⟩ := mem_image.mp hp
      have hev : MvPolynomial.aeval ![q.2, q.1] (swAlg F) = MvPolynomial.aeval ![q.1, q.2] F := by
        change MvPolynomial.aeval ![q.2, q.1] (MvPolynomial.rename sw F) = MvPolynomial.aeval ![q.1, q.2] F
        rw [MvPolynomial.aeval_rename]
        congr 2
        funext i
        fin_cases i <;> simp [sw]
      simpa [F'] using hev.trans (hS_zero q hq)
    obtain ⟨G', hG'⟩ := factor_line_x u2 u1 u3 hu2 F' S' hS'_line hS'_zero hS'_card
    let G := swAlg G'
    have hsw_inv : ∀ P, swAlg (swAlg P) = P := by
      intro P
      dsimp [swAlg]
      rw [MvPolynomial.renameEquiv_apply, MvPolynomial.renameEquiv_apply,
        MvPolynomial.rename_rename]
      have hcomp : (sw : Fin 2 → Fin 2) ∘ sw = id := by
        funext i; fin_cases i <;> simp [sw]
      rw [hcomp, MvPolynomial.rename_id]; rfl
    have hlin_sw : swAlg (C u2 * X 0 + C u1 * X 1 + C u3) = C u1 * X 0 + C u2 * X 1 + C u3 := by
      simp [swAlg, sw]
      ring
    have hF_eq : F = (C u1 * X 0 + C u2 * X 1 + C u3) * G := by
      have h1 := congrArg swAlg hG'
      rw [hsw_inv, map_mul, hlin_sw] at h1
      exact h1
    refine ⟨G, hF_eq, fun hGne => ?_⟩
    have hG'ne : G' ≠ 0 := by
      intro h0
      apply hGne
      simp [G, h0]
    have hdeg := totalDegree_add_one_le_mul_linear_x u2 u1 u3 hu2 G' hG'ne
    rw [← hG', hdeg_sw, ← hdeg_sw G'] at hdeg
    exact hdeg

theorem OMA.solution : OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1.H2 := by
  classical
  unfold OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1.H2
  dsimp only
  intro X N hNX y z I hIL hyI hzI d F hdeg hyF hzF hNF
  let L : Finset (ℝ × ℝ) → Prop := fun l => ∃ u : ℝ × ℝ × ℝ,
    (u.1 ≠ 0 ∨ u.2.1 ≠ 0) ∧ l = X.filter fun p => u.1 * p.1 + u.2.1 * p.2 + u.2.2 = 0
  let ev : ℝ × ℝ → MvPolynomial (Fin 2) ℝ →ₐ[ℝ] ℝ := fun p => MvPolynomial.aeval ![p.1, p.2]
  have aux : ∀ k : ℕ, ∀ (I : Finset (Finset (ℝ × ℝ))) (F : MvPolynomial (Fin 2) ℝ),
      F.totalDegree ≤ k →
      (∀ l ∈ I, L l) → y ∉ I.biUnion id → z ∉ I.biUnion id →
      F.totalDegree + I.card ≤ d →
      ev y F ≠ 0 → ev z F ≠ 0 → (∀ p ∈ N \ I.biUnion id, ev p F = 0) →
      ∃ J, I ⊆ J ∧ J.card ≤ d ∧ y ∉ J.biUnion id ∧ z ∉ J.biUnion id ∧
        (∀ l ∈ J, L l) ∧ ∀ l, L l → (l ∩ (N \ J.biUnion id)).card + J.card ≤ d := by
    intro k
    induction k with
    | zero =>
      intro I F hFk hIL' hyI' hzI' hdeg' hyF' hzF' hNF'
      have hF0 : F.totalDegree = 0 := Nat.eq_zero_of_le_zero hFk
      by_cases hex : ∃ l, L l ∧ d < (l ∩ (N \ I.biUnion id)).card + I.card
      · obtain ⟨l, ⟨u, hu, hl_eq⟩, hlt⟩ := hex
        let S := l ∩ (N \ I.biUnion id)
        have hScard : F.totalDegree < S.card := by dsimp only [S]; omega
        have hS_line : ∀ p ∈ S, u.1 * p.1 + u.2.1 * p.2 + u.2.2 = 0 := by
          intro p hp
          have hpl : p ∈ l := (mem_inter.mp hp).1
          rw [hl_eq, mem_filter] at hpl
          exact hpl.2
        have hS_zero : ∀ p ∈ S, ev p F = 0 := fun p hp => hNF' p (mem_inter.mp hp).2
        obtain ⟨G, hFG, hGdeg⟩ := factor_line u.1 u.2.1 u.2.2 hu F S hS_line hS_zero hScard
        have hGne : G ≠ 0 := by
          intro h0; subst h0; simp at hFG; subst hFG; simp at hyF'
        have := hGdeg hGne
        omega
      · push Not at hex
        exact ⟨I, Subset.rfl, by omega, hyI', hzI', hIL', hex⟩
    | succ k ih =>
      intro I F hFk hIL' hyI' hzI' hdeg' hyF' hzF' hNF'
      by_cases hex : ∃ l, L l ∧ d < (l ∩ (N \ I.biUnion id)).card + I.card
      · obtain ⟨l, hLl, hlt⟩ := hex
        obtain ⟨u, hu, hl_eq⟩ := hLl
        let S := l ∩ (N \ I.biUnion id)
        have hScard : F.totalDegree < S.card := by dsimp only [S]; omega
        have hS_line : ∀ p ∈ S, u.1 * p.1 + u.2.1 * p.2 + u.2.2 = 0 := by
          intro p hp
          have hpl : p ∈ l := (mem_inter.mp hp).1
          rw [hl_eq, mem_filter] at hpl
          exact hpl.2
        have hS_zero : ∀ p ∈ S, ev p F = 0 := fun p hp => hNF' p (mem_inter.mp hp).2
        obtain ⟨G, hFG, hGdeg⟩ := factor_line u.1 u.2.1 u.2.2 hu F S hS_line hS_zero hScard
        let ℓ : MvPolynomial (Fin 2) ℝ := C u.1 * MvPolynomial.X 0 + C u.2.1 * MvPolynomial.X 1 + C u.2.2
        have hev_l : ∀ p : ℝ × ℝ, ev p ℓ = u.1 * p.1 + u.2.1 * p.2 + u.2.2 := by
          intro p; simp [ev, ℓ]
        have hy_prod : ev y ℓ * ev y G ≠ 0 := by
          rw [← map_mul, ← hFG]; exact hyF'
        have hz_prod : ev z ℓ * ev z G ≠ 0 := by
          rw [← map_mul, ← hFG]; exact hzF'
        have hy_l : ev y ℓ ≠ 0 := left_ne_zero_of_mul hy_prod
        have hyG : ev y G ≠ 0 := right_ne_zero_of_mul hy_prod
        have hz_l : ev z ℓ ≠ 0 := left_ne_zero_of_mul hz_prod
        have hzG : ev z G ≠ 0 := right_ne_zero_of_mul hz_prod
        have hGne : G ≠ 0 := by
          intro h0; subst h0; simp at hyG
        have hG_le : G.totalDegree + 1 ≤ F.totalDegree := hGdeg hGne
        have hl_not_mem : l ∉ I := by
          intro hlI
          have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
          obtain ⟨p, hp⟩ := hSne
          have hpl : p ∈ l := (mem_inter.mp hp).1
          have hpnot : p ∉ I.biUnion id := (mem_sdiff.mp (mem_inter.mp hp).2).2
          exact hpnot (mem_biUnion.mpr ⟨l, hlI, hpl⟩)
        let I' := insert l I
        have hI'card : I'.card = I.card + 1 := Finset.card_insert_of_notMem hl_not_mem
        have hI'L : ∀ l' ∈ I', L l' := by
          intro l' hl'
          rcases mem_insert.mp hl' with rfl | hl'I
          · exact ⟨u, hu, hl_eq⟩
          · exact hIL' l' hl'I
        have hyI'2 : y ∉ I'.biUnion id := by
          rw [biUnion_insert, mem_union]
          rintro (hyl | hyI'')
          · dsimp only [id] at hyl; rw [hl_eq, mem_filter] at hyl
            exact hy_l (by rw [hev_l]; exact hyl.2)
          · exact hyI' hyI''
        have hzI'2 : z ∉ I'.biUnion id := by
          rw [biUnion_insert, mem_union]
          rintro (hzl | hzI'')
          · dsimp only [id] at hzl; rw [hl_eq, mem_filter] at hzl
            exact hz_l (by rw [hev_l]; exact hzl.2)
          · exact hzI' hzI''
        have hNG : ∀ p ∈ N \ I'.biUnion id, ev p G = 0 := by
          intro p hp
          rw [mem_sdiff, biUnion_insert, mem_union, not_or] at hp
          have hpF : ev p F = 0 := hNF' p (mem_sdiff.mpr ⟨hp.1, hp.2.2⟩)
          have hpl_ne : ev p ℓ ≠ 0 := by
            intro h0
            apply hp.2.1
            dsimp only [id]
            rw [hl_eq, mem_filter]
            exact ⟨hNX hp.1, by rw [← hev_l]; exact h0⟩
          rw [hFG, map_mul] at hpF
          exact (mul_eq_zero.mp hpF).resolve_left hpl_ne
        obtain ⟨J, hI'J, hJd, hyJ, hzJ, hJL, hJbound⟩ :=
          ih I' G (by omega) hI'L hyI'2 hzI'2 (by omega) hyG hzG hNG
        exact ⟨J, (subset_insert l I).trans hI'J, hJd, hyJ, hzJ, hJL, hJbound⟩
      · push Not at hex
        exact ⟨I, Subset.rfl, by omega, hyI', hzI', hIL', hex⟩
  exact aux F.totalDegree I F le_rfl hIL hyI hzI hdeg hyF hzF hNF
