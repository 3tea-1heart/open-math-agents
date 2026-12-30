import OMAReductions.R_mo_199606_R2

-- Step mo-199606.R2.H1: hypothesis H1 of reduction mo-199606.R2
-- Credit: @ordinarybob
-- Exactness of the Hopf C*-bundle on pi_1:
--   1 -> <gamma> -> pi_1(C^n \ X, v) -> pi_1(CP^{n-1} \ X*, [v]) -> 1.
-- Proved directly via explicit affine coordinate sections, Lebesgue-grid path and
-- homotopy lifting, fiber-edge rescaling via Circle.isCoveringMap_exp, and winding
-- number on Circle.

namespace OMA.H1_mo_199606_R2

open MvPolynomial Topology unitInterval
open OMA.S_mo_199606 (zeroSet projImage)

/-! ### Part 1: Cone invariance and canonical projection -/

private lemma homogeneous_eval_smul {n d : ℕ} {f : MvPolynomial (Fin n) ℂ}
    (hf : f.IsHomogeneous d) (a : ℂ) (x : Fin n → ℂ) :
    eval (a • x) f = a ^ d * eval x f := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  have hd : m.degree = d := by
    rw [Finsupp.degree_eq_weight_one]
    exact hf (mem_support_iff.mp hm)
  calc
    _ = f.coeff m * ((∏ i ∈ m.support, a ^ m i) * ∏ i ∈ m.support, x i ^ m i) := by
      simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib]
    _ = _ := by
      rw [Finset.prod_pow_eq_pow_sum, ← Finsupp.degree_apply, hd]
      ring

private lemma degree_pos_of_irreducible {n d : ℕ} {f : MvPolynomial (Fin n) ℂ}
    (hi : Irreducible f) (hf : f.IsHomogeneous d) : 0 < d := by
  by_contra h
  have hd0 : d = 0 := by omega
  have hdeg : f.totalDegree = 0 := Nat.eq_zero_of_le_zero (hd0 ▸ hf.totalDegree_le)
  have hC := totalDegree_eq_zero_iff_eq_C.mp hdeg
  have ha : f.coeff 0 ≠ 0 := fun h0 => hi.ne_zero (by simpa [h0] using hC)
  exact hi.not_isUnit (hC.symm ▸ (isUnit_iff_ne_zero.mpr ha).map C)

private lemma ne_zero_of_mem_compl {n d : ℕ} {f : MvPolynomial (Fin n) ℂ}
    (hi : Irreducible f) (hf : f.IsHomogeneous d) {x : Fin n → ℂ} (hx : x ∈ (zeroSet f)ᶜ) :
    x ≠ 0 := by
  have hd : d ≠ 0 := (degree_pos_of_irreducible hi hf).ne'
  rintro rfl
  apply hx
  change eval (0 : Fin n → ℂ) f = 0
  simpa [zero_pow hd] using homogeneous_eval_smul hf 0 (0 : Fin n → ℂ)

private lemma smul_mem_compl {n d : ℕ} {f : MvPolynomial (Fin n) ℂ}
    (hf : f.IsHomogeneous d) {a : ℂ} (ha : a ≠ 0) {x : Fin n → ℂ} (hx : x ∈ (zeroSet f)ᶜ) :
    a • x ∈ (zeroSet f)ᶜ := by
  change eval (a • x) f ≠ 0
  rw [homogeneous_eval_smul hf]
  exact mul_ne_zero (pow_ne_zero d ha) hx

private lemma proj_mem_compl {n d : ℕ} {f : MvPolynomial (Fin n) ℂ}
    (hf : f.IsHomogeneous d) {x : Fin n → ℂ} (hx : x ∈ (zeroSet f)ᶜ) (hx0 : x ≠ 0) :
    Projectivization.mk ℂ x hx0 ∈ (projImage (zeroSet f))ᶜ := by
  rintro ⟨w, hw, hw0, heq⟩
  obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' ℂ x w hx0 hw0).mp heq
  apply hx
  change eval x f = 0
  rw [← ha, homogeneous_eval_smul hf, show eval w f = 0 from hw, mul_zero]

private noncomputable def projMap {n d : ℕ} {f : MvPolynomial (Fin n) ℂ}
    (hi : Irreducible f) (hf : f.IsHomogeneous d) :
    C(↥(zeroSet f)ᶜ, ↥(projImage (zeroSet f))ᶜ) where
  toFun x :=
    ⟨Projectivization.mk ℂ x.1 (ne_zero_of_mem_compl hi hf x.2),
      proj_mem_compl hf x.2 (ne_zero_of_mem_compl hi hf x.2)⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    let inc : ↥(zeroSet f)ᶜ → {w : Fin n → ℂ // w ≠ 0} :=
      fun x => ⟨x.1, ne_zero_of_mem_compl hi hf x.2⟩
    have hinc : Continuous inc := continuous_subtype_val.subtype_mk _
    exact isQuotientMap_quotient_mk'.continuous.comp hinc

private lemma projMap_smul {n d : ℕ} {f : MvPolynomial (Fin n) ℂ}
    (hi : Irreducible f) (hf : f.IsHomogeneous d)
    {a : ℂ} (ha : a ≠ 0) (x : ↥(zeroSet f)ᶜ) :
    projMap hi hf ⟨a • x.1, smul_mem_compl hf ha x.2⟩ = projMap hi hf x := by
  apply Subtype.ext
  exact (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨a, rfl⟩

/-! ### Part 2: Affine charts and continuous local sections -/

private def chartOpen {n : ℕ} (i : Fin n) : Set (Projectivization ℂ (Fin n → ℂ)) :=
  {P | ∀ (w : Fin n → ℂ) (hw : w ≠ 0), P = Projectivization.mk ℂ w hw → w i ≠ 0}

private lemma mem_chartOpen_mk {n : ℕ} {i : Fin n} {w : Fin n → ℂ} (hw : w ≠ 0) :
    Projectivization.mk ℂ w hw ∈ chartOpen i ↔ w i ≠ 0 := by
  constructor
  · intro h
    exact h w hw rfl
  · intro hwi w' hw' heq
    obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' ℂ w w' hw hw').mp heq
    have ha0 : a ≠ 0 := by
      intro h0
      apply hw
      rw [← ha, h0, zero_smul]
    have h1 : w i = a * w' i := by
      have := congrFun ha i
      simpa using this.symm
    intro h0
    rw [h0, mul_zero] at h1
    exact hwi h1

private lemma isOpen_chartOpen {n : ℕ} (i : Fin n) : IsOpen (chartOpen i) := by
  change IsOpen ((fun w : {v : Fin n → ℂ // v ≠ 0} => Projectivization.mk ℂ w.1 w.2) ⁻¹' chartOpen i)
  have hpre : (fun w : {v : Fin n → ℂ // v ≠ 0} => Projectivization.mk ℂ w.1 w.2) ⁻¹'
      chartOpen i = {w : {v : Fin n → ℂ // v ≠ 0} | w.1 i ≠ 0} := by
    ext w
    exact mem_chartOpen_mk w.2
  rw [hpre]
  exact isOpen_ne.preimage ((continuous_apply i).comp continuous_subtype_val)

private lemma exists_chartOpen {n : ℕ} (P : Projectivization ℂ (Fin n → ℂ)) :
    ∃ i : Fin n, P ∈ chartOpen i := by
  induction P using Projectivization.ind with
  | h w hw =>
    have hne : ∃ i : Fin n, w i ≠ 0 := by
      by_contra h
      push Not at h
      exact hw (funext h)
    obtain ⟨i, hi⟩ := hne
    exact ⟨i, (mem_chartOpen_mk hw).mpr hi⟩

private noncomputable def secVec {n : ℕ} (i : Fin n) :
    Projectivization ℂ (Fin n → ℂ) → (Fin n → ℂ) :=
  Quotient.lift (fun w : {v : Fin n → ℂ // v ≠ 0} => (w.1 i)⁻¹ • w.1) (by
    intro w₁ w₂ hrel
    obtain ⟨a, ha⟩ := hrel
    have h1 : w₁.1 = (a : ℂ) • w₂.1 := ha.symm
    have h1i : w₁.1 i = (a : ℂ) * w₂.1 i := by
      have := congrFun h1 i
      simpa using this
    ext j
    simp only [Pi.smul_apply, smul_eq_mul, h1, h1i]
    by_cases h0 : w₂.1 i = 0
    · simp [h0]
    · have ha0 : (a : ℂ) ≠ 0 := a.ne_zero
      field_simp)

private lemma secVec_mk {n : ℕ} (i : Fin n) {w : Fin n → ℂ} (hw : w ≠ 0) :
    secVec i (Projectivization.mk ℂ w hw) = (w i)⁻¹ • w := rfl

private lemma continuousOn_secVec {n : ℕ} (i : Fin n) :
    ContinuousOn (secVec i) (chartOpen i) := by
  rw [continuousOn_open_iff (isOpen_chartOpen i)]
  intro W hW
  change IsOpen ((fun w : {v : Fin n → ℂ // v ≠ 0} => Projectivization.mk ℂ w.1 w.2) ⁻¹'
    (chartOpen i ∩ secVec i ⁻¹' W))
  have hpre : (fun w : {v : Fin n → ℂ // v ≠ 0} => Projectivization.mk ℂ w.1 w.2) ⁻¹'
      (chartOpen i ∩ secVec i ⁻¹' W) =
      {w : {v : Fin n → ℂ // v ≠ 0} | w.1 i ≠ 0} ∩
        (fun w : {v : Fin n → ℂ // v ≠ 0} => (w.1 i)⁻¹ • w.1) ⁻¹' W := by
    ext w
    simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact and_congr (mem_chartOpen_mk w.2) Iff.rfl
  rw [hpre]
  have hopen : IsOpen {w : {v : Fin n → ℂ // v ≠ 0} | w.1 i ≠ 0} :=
    isOpen_ne.preimage ((continuous_apply i).comp continuous_subtype_val)
  have hcont : ContinuousOn (fun w : {v : Fin n → ℂ // v ≠ 0} => (w.1 i)⁻¹ • w.1)
      {w : {v : Fin n → ℂ // v ≠ 0} | w.1 i ≠ 0} := by
    have h1 : ContinuousOn (fun w : {v : Fin n → ℂ // v ≠ 0} => (w.1 i)⁻¹)
        {w : {v : Fin n → ℂ // v ≠ 0} | w.1 i ≠ 0} :=
      ((continuous_apply i).comp continuous_subtype_val).continuousOn.inv₀ (fun _ hw => hw)
    have h2 : ContinuousOn (fun w : {v : Fin n → ℂ // v ≠ 0} => w.1)
        {w : {v : Fin n → ℂ // v ≠ 0} | w.1 i ≠ 0} :=
      continuous_subtype_val.continuousOn
    exact h1.smul h2
  exact (continuousOn_open_iff hopen).mp hcont W hW

private lemma secVec_mem_compl {n d : ℕ} {f : MvPolynomial (Fin n) ℂ}
    (hf : f.IsHomogeneous d) {i : Fin n}
    {q : ↥(projImage (zeroSet f))ᶜ} (hq : q.1 ∈ chartOpen i) :
    secVec i q.1 ∈ (zeroSet f)ᶜ := by
  rcases q with ⟨P, hP⟩
  induction P using Projectivization.ind with
  | h w hw =>
    have hwi : w i ≠ 0 := (mem_chartOpen_mk hw).mp hq
    have hw_compl : w ∈ (zeroSet f)ᶜ := fun hw0 => hP ⟨w, hw0, hw, rfl⟩
    rw [secVec_mk]
    exact smul_mem_compl hf (inv_ne_zero hwi) hw_compl

private lemma projMap_secVec {n d : ℕ} {f : MvPolynomial (Fin n) ℂ}
    (hi : Irreducible f) (hf : f.IsHomogeneous d) {i : Fin n}
    {q : ↥(projImage (zeroSet f))ᶜ} (hq : q.1 ∈ chartOpen i) :
    projMap hi hf ⟨secVec i q.1, secVec_mem_compl hf hq⟩ = q := by
  rcases q with ⟨P, hP⟩
  apply Subtype.ext
  induction P using Projectivization.ind with
  | h w hw =>
    have hwi : w i ≠ 0 := (mem_chartOpen_mk hw).mp hq
    exact (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨(w i)⁻¹, rfl⟩

private lemma coord_smul_secVec {n d : ℕ} {f : MvPolynomial (Fin n) ℂ}
    (hi : Irreducible f) (hf : f.IsHomogeneous d) {i : Fin n}
    (u : ↥(zeroSet f)ᶜ) (hu : (projMap hi hf u).1 ∈ chartOpen i) :
    u.1 i ≠ 0 ∧ (u.1 i) • secVec i (projMap hi hf u).1 = u.1 := by
  have hne : u.1 i ≠ 0 := (mem_chartOpen_mk (ne_zero_of_mem_compl hi hf u.2)).mp hu
  refine ⟨hne, ?_⟩
  change (u.1 i) • secVec i (Projectivization.mk ℂ u.1 _) = u.1
  rw [secVec_mk, smul_smul, mul_inv_cancel₀ hne, one_smul]

/-! ### Part 3: Closed-cover pasting helper -/

private lemma continuousOn_union_if {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {A B : Set X} (hA : IsClosed A) (hB : IsClosed B)
    {f g : X → Y} [∀ x, Decidable (x ∈ A)]
    (hf : ContinuousOn f A) (hg : ContinuousOn g B)
    (hfg : ∀ x ∈ A ∩ B, f x = g x) :
    ContinuousOn (fun x => if x ∈ A then f x else g x) (A ∪ B) := by
  let h : X → Y := fun x => if x ∈ A then f x else g x
  have hhA : ContinuousOn h A := hf.congr fun x hx => if_pos hx
  have hhB : ContinuousOn h B := hg.congr fun x hx => by
    by_cases hxA : x ∈ A
    · simp only [h, if_pos hxA]
      exact hfg x ⟨hxA, hx⟩
    · simp only [h, if_neg hxA]
  rw [continuousOn_iff_isClosed] at hhA hhB ⊢
  intro K hK
  obtain ⟨FA, hFA, hFAeq⟩ := hhA K hK
  obtain ⟨FB, hFB, hFBeq⟩ := hhB K hK
  refine ⟨(FA ∩ A) ∪ (FB ∩ B), (hFA.inter hA).union (hFB.inter hB), ?_⟩
  rw [Set.inter_union_distrib_left, hFAeq, hFBeq]
  ext x
  simp only [Set.mem_union, Set.mem_inter_iff]
  tauto

/-! ### Part 4: Path lifting (surjectivity of psi) -/

private lemma exists_path_lift {n d : ℕ} {f : MvPolynomial (Fin n) ℂ}
    (hi : Irreducible f) (hf : f.IsHomogeneous d)
    (v : ↥(zeroSet f)ᶜ) (α : I → ↥(projImage (zeroSet f))ᶜ)
    (hα : Continuous α) (hα0 : α 0 = projMap hi hf v) :
    ∃ g : I → ↥(zeroSet f)ᶜ, Continuous g ∧ g 0 = v ∧ ∀ t : I, projMap hi hf (g t) = α t := by
  classical
  have hcov : (Set.univ : Set I) ⊆ ⋃ i : Fin n, (fun t : I => (α t).1) ⁻¹' chartOpen i := by
    intro t _
    obtain ⟨i, hi'⟩ := exists_chartOpen (α t).1
    exact Set.mem_iUnion.mpr ⟨i, hi'⟩
  have hopen : ∀ i : Fin n, IsOpen ((fun t : I => (α t).1) ⁻¹' chartOpen i) :=
    fun i => (isOpen_chartOpen i).preimage (continuous_subtype_val.comp hα)
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric isCompact_univ hopen hcov
  obtain ⟨N, hN_pos, hN⟩ : ∃ N : ℕ, 0 < N ∧ (1 : ℝ) / N < δ := by
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
    exact ⟨N + 1, Nat.succ_pos N, by simpa using hN⟩
  have hN_posR : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  have hcell : ∀ k : ℕ, k < N →
      ∃ i : Fin n, ∀ t : I, (k : ℝ) / N ≤ (t : ℝ) → (t : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / N →
        (α t).1 ∈ chartOpen i := by
    intro k hk
    have hk0 : (0 : ℝ) ≤ (k : ℝ) / N := div_nonneg (Nat.cast_nonneg k) hN_posR.le
    have hk1 : (k : ℝ) / N ≤ 1 := (div_le_one hN_posR).mpr (by exact_mod_cast hk.le)
    let xk : I := ⟨(k : ℝ) / N, hk0, hk1⟩
    obtain ⟨i, hi_ball⟩ := hleb xk (Set.mem_univ xk)
    refine ⟨i, fun t ht1 ht2 => hi_ball ?_⟩
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht1)]
    have hdiff : (t : ℝ) - (k : ℝ) / N ≤ (1 : ℝ) / N := by
      have : ((k + 1 : ℕ) : ℝ) / N - (k : ℝ) / N = (1 : ℝ) / N := by
        push_cast; ring
      linarith
    exact lt_of_le_of_lt hdiff hN
  have hind : ∀ k : ℕ, k ≤ N →
      ∃ g : I → ↥(zeroSet f)ᶜ,
        ContinuousOn g {t : I | (t : ℝ) ≤ (k : ℝ) / N} ∧
        g 0 = v ∧
        ∀ t : I, (t : ℝ) ≤ (k : ℝ) / N → projMap hi hf (g t) = α t := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨fun _ => v, continuousOn_const, rfl, fun t ht => ?_⟩
      have ht0 : t = 0 := Subtype.ext (le_antisymm (by simpa using ht) t.2.1)
      rw [ht0, hα0]
    | succ k ih =>
      intro hkN
      obtain ⟨g, hg_cont, hg0, hg_proj⟩ := ih (Nat.le_of_succ_le hkN)
      obtain ⟨i, hi_cell⟩ := hcell k (Nat.lt_of_succ_le hkN)
      have hk0 : (0 : ℝ) ≤ (k : ℝ) / N := div_nonneg (Nat.cast_nonneg k) hN_posR.le
      have hk1 : (k : ℝ) / N ≤ 1 := (div_le_one hN_posR).mpr (by exact_mod_cast (Nat.le_of_succ_le hkN))
      let tk : I := ⟨(k : ℝ) / N, hk0, hk1⟩
      have htk_proj : projMap hi hf (g tk) = α tk := hg_proj tk le_rfl
      have htk_chart : (projMap hi hf (g tk)).1 ∈ chartOpen i := by
        rw [htk_proj]
        apply hi_cell tk le_rfl
        have : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
        exact div_le_div_of_nonneg_right this hN_posR.le
      obtain ⟨hlam_ne, hlam_eq⟩ := coord_smul_secVec hi hf (g tk) htk_chart
      let lam : ℂ := (g tk).1 i
      let A : Set I := {t : I | (t : ℝ) ≤ (k : ℝ) / N}
      let B : Set I := {t : I | (k : ℝ) / N ≤ (t : ℝ) ∧ (t : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / N}
      let gB : I → ↥(zeroSet f)ᶜ := fun t =>
        if ht : (α t).1 ∈ chartOpen i then
          ⟨lam • secVec i (α t).1, smul_mem_compl hf hlam_ne (secVec_mem_compl hf ht)⟩
        else v
      have hgB_eq : ∀ t ∈ B, (gB t).1 = lam • secVec i (α t).1 := fun t ht => by
        simp only [gB, dif_pos (hi_cell t ht.1 ht.2)]
      have hgB_cont : ContinuousOn gB B := by
        have hval : ContinuousOn (fun t : I => lam • secVec i (α t).1) B :=
          ((continuousOn_secVec i).comp (continuous_subtype_val.comp hα).continuousOn
            (fun t ht => hi_cell t ht.1 ht.2)).const_smul lam
        have hval' : ContinuousOn (fun t : I => (gB t).1) B := hval.congr hgB_eq
        exact continuousOn_iff_continuous_domRestrict.mpr
          ((continuousOn_iff_continuous_domRestrict.mp hval').subtype_mk _)
      have hA_cl : IsClosed A := isClosed_le continuous_subtype_val continuous_const
      have hB_cl : IsClosed B :=
        (isClosed_le continuous_const continuous_subtype_val).inter
          (isClosed_le continuous_subtype_val continuous_const)
      have hagree : ∀ t ∈ A ∩ B, g t = gB t := by
        intro t ⟨htA, htB⟩
        have htt : t = tk := Subtype.ext (le_antisymm htA htB.1)
        subst htt
        apply Subtype.ext
        rw [hgB_eq tk htB, ← htk_proj]
        exact hlam_eq.symm
      have hunion : A ∪ B = {t : I | (t : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / N} := by
        ext t
        simp only [Set.mem_union, Set.mem_ofPred_eq, A, B]
        have hle : (k : ℝ) / N ≤ ((k + 1 : ℕ) : ℝ) / N :=
          div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hN_posR.le
        constructor
        · rintro (h | ⟨_, h⟩) <;> linarith
        · intro h
          rcases le_total (t : ℝ) ((k : ℝ) / N) with h1 | h1
          · exact Or.inl h1
          · exact Or.inr ⟨h1, h⟩
      refine ⟨fun t => if t ∈ A then g t else gB t, ?_, ?_, ?_⟩
      · rw [← hunion]
        exact continuousOn_union_if hA_cl hB_cl hg_cont hgB_cont hagree
      · have h0A : (0 : I) ∈ A := hk0
        dsimp only
        rw [if_pos h0A, hg0]
      · intro t ht
        dsimp only
        by_cases htA : t ∈ A
        · rw [if_pos htA]
          exact hg_proj t htA
        · rw [if_neg htA]
          have htB : t ∈ B := ⟨le_of_not_ge htA, ht⟩
          have hch : (α t).1 ∈ chartOpen i := hi_cell t htB.1 htB.2
          simp only [gB, dif_pos hch]
          exact (projMap_smul hi hf hlam_ne ⟨secVec i (α t).1, secVec_mem_compl hf hch⟩).trans
            (projMap_secVec hi hf hch)
  obtain ⟨g, hg_cont, hg0, hg_proj⟩ := hind N le_rfl
  have huniv : {t : I | (t : ℝ) ≤ (N : ℝ) / N} = Set.univ := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    rw [div_self hN_posR.ne']
    exact t.2.2
  rw [huniv, continuousOn_univ] at hg_cont
  exact ⟨g, hg_cont, hg0, fun t => hg_proj t (by rw [div_self hN_posR.ne']; exact t.2.2)⟩

/-! ### Part 5: 2D Homotopy lifting on I x I -/

private lemma exists_homotopy_lift {n d : ℕ} {f : MvPolynomial (Fin n) ℂ}
    (hi : Irreducible f) (hf : f.IsHomogeneous d)
    (v : ↥(zeroSet f)ᶜ) (β : Path v v)
    (H : I × I → ↥(projImage (zeroSet f))ᶜ) (hH : Continuous H)
    (hH0 : ∀ t : I, H (0, t) = projMap hi hf (β t))
    (hHs0 : ∀ s : I, H (s, 0) = projMap hi hf v) :
    ∃ G : I × I → ↥(zeroSet f)ᶜ,
      Continuous G ∧
      (∀ t : I, G (0, t) = β t) ∧
      (∀ s : I, G (s, 0) = v) ∧
      ∀ p : I × I, projMap hi hf (G p) = H p := by
  classical
  have hcov : (Set.univ : Set (I × I)) ⊆ ⋃ i : Fin n, (fun p : I × I => (H p).1) ⁻¹' chartOpen i := by
    intro p _
    obtain ⟨i, hi'⟩ := exists_chartOpen (H p).1
    exact Set.mem_iUnion.mpr ⟨i, hi'⟩
  have hopen : ∀ i : Fin n, IsOpen ((fun p : I × I => (H p).1) ⁻¹' chartOpen i) :=
    fun i => (isOpen_chartOpen i).preimage (continuous_subtype_val.comp hH)
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric isCompact_univ hopen hcov
  obtain ⟨M, hM_pos, hM⟩ : ∃ M : ℕ, 0 < M ∧ (1 : ℝ) / M < δ := by
    obtain ⟨M, hM⟩ := exists_nat_one_div_lt hδ
    exact ⟨M + 1, Nat.succ_pos M, by simpa using hM⟩
  have hM_posR : (0 : ℝ) < M := Nat.cast_pos.mpr hM_pos
  have hcell : ∀ a b : ℕ, a < M → b < M →
      ∃ i : Fin n, ∀ p : I × I,
        (a : ℝ) / M ≤ (p.1 : ℝ) → (p.1 : ℝ) ≤ ((a + 1 : ℕ) : ℝ) / M →
        (b : ℝ) / M ≤ (p.2 : ℝ) → (p.2 : ℝ) ≤ ((b + 1 : ℕ) : ℝ) / M →
        (H p).1 ∈ chartOpen i := by
    intro a b ha hb
    let pa : I := ⟨(a : ℝ) / M, div_nonneg (Nat.cast_nonneg a) hM_posR.le,
      (div_le_one hM_posR).mpr (by exact_mod_cast ha.le)⟩
    let pb : I := ⟨(b : ℝ) / M, div_nonneg (Nat.cast_nonneg b) hM_posR.le,
      (div_le_one hM_posR).mpr (by exact_mod_cast hb.le)⟩
    obtain ⟨i, hi_ball⟩ := hleb (pa, pb) (Set.mem_univ _)
    refine ⟨i, fun p hs1 hs2 ht1 ht2 => hi_ball ?_⟩
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    constructor
    · rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs1)]
      have : ((a + 1 : ℕ) : ℝ) / M - (a : ℝ) / M = (1 : ℝ) / M := by push_cast; ring
      linarith
    · rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht1)]
      have : ((b + 1 : ℕ) : ℝ) / M - (b : ℝ) / M = (1 : ℝ) / M := by push_cast; ring
      linarith
  let D : ℕ → ℕ → Set (I × I) := fun a b =>
    {p : I × I | (p.1 : ℝ) ≤ (a : ℝ) / M ∨ (p.2 : ℝ) = 0 ∨
      ((p.1 : ℝ) ≤ ((a + 1 : ℕ) : ℝ) / M ∧ (p.2 : ℝ) ≤ (b : ℝ) / M)}
  have hD_cl : ∀ a b, IsClosed (D a b) := fun a b =>
    (isClosed_le (continuous_subtype_val.comp continuous_fst) continuous_const).union
      ((isClosed_eq (continuous_subtype_val.comp continuous_snd) continuous_const).union
        ((isClosed_le (continuous_subtype_val.comp continuous_fst) continuous_const).inter
          (isClosed_le (continuous_subtype_val.comp continuous_snd) continuous_const)))
  have hstep : ∀ (a b : ℕ), a < M → b < M →
      ∀ (G : I × I → ↥(zeroSet f)ᶜ),
        ContinuousOn G (D a b) →
        (∀ t : I, G (0, t) = β t) →
        (∀ s : I, G (s, 0) = v) →
        (∀ p ∈ D a b, projMap hi hf (G p) = H p) →
        ∃ G' : I × I → ↥(zeroSet f)ᶜ,
          ContinuousOn G' (D a (b + 1)) ∧
          (∀ t : I, G' (0, t) = β t) ∧
          (∀ s : I, G' (s, 0) = v) ∧
          (∀ p ∈ D a (b + 1), projMap hi hf (G' p) = H p) := by
    intro a b ha hb G hG_cont hG0 hGs0 hG_proj
    obtain ⟨i, hi_cell⟩ := hcell a b ha hb
    let S : Set (I × I) :=
      {p : I × I | (a : ℝ) / M ≤ (p.1 : ℝ) ∧ (p.1 : ℝ) ≤ ((a + 1 : ℕ) : ℝ) / M ∧
                   (b : ℝ) / M ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ ((b + 1 : ℕ) : ℝ) / M}
    have hS_cl : IsClosed S :=
      (isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst)).inter
        ((isClosed_le (continuous_subtype_val.comp continuous_fst) continuous_const).inter
          ((isClosed_le continuous_const (continuous_subtype_val.comp continuous_snd)).inter
            (isClosed_le (continuous_subtype_val.comp continuous_snd) continuous_const)))
    let rFun : I × I → I × I := fun p =>
      let m : ℝ := min ((p.1 : ℝ) - (a : ℝ) / M) ((p.2 : ℝ) - (b : ℝ) / M)
      if h : 0 ≤ (p.1 : ℝ) - m ∧ (p.1 : ℝ) - m ≤ 1 ∧ 0 ≤ (p.2 : ℝ) - m ∧ (p.2 : ℝ) - m ≤ 1 then
        (⟨(p.1 : ℝ) - m, h.1, h.2.1⟩, ⟨(p.2 : ℝ) - m, h.2.2.1, h.2.2.2⟩)
      else p
    have hr_mem_ok : ∀ p ∈ S,
        let m : ℝ := min ((p.1 : ℝ) - (a : ℝ) / M) ((p.2 : ℝ) - (b : ℝ) / M)
        0 ≤ (p.1 : ℝ) - m ∧ (p.1 : ℝ) - m ≤ 1 ∧ 0 ≤ (p.2 : ℝ) - m ∧ (p.2 : ℝ) - m ≤ 1 := by
      intro p ⟨hs1, hs2, ht1, ht2⟩
      dsimp only
      have hm0 : 0 ≤ min ((p.1 : ℝ) - (a : ℝ) / M) ((p.2 : ℝ) - (b : ℝ) / M) :=
        le_min (sub_nonneg.mpr hs1) (sub_nonneg.mpr ht1)
      have hm1 : min ((p.1 : ℝ) - (a : ℝ) / M) ((p.2 : ℝ) - (b : ℝ) / M) ≤ (p.1 : ℝ) - (a : ℝ) / M :=
        min_le_left _ _
      have hm2 : min ((p.1 : ℝ) - (a : ℝ) / M) ((p.2 : ℝ) - (b : ℝ) / M) ≤ (p.2 : ℝ) - (b : ℝ) / M :=
        min_le_right _ _
      have ha0 : (0 : ℝ) ≤ (a : ℝ) / M := div_nonneg (Nat.cast_nonneg a) hM_posR.le
      have hb0 : (0 : ℝ) ≤ (b : ℝ) / M := div_nonneg (Nat.cast_nonneg b) hM_posR.le
      exact ⟨by linarith, by linarith [p.1.2.2], by linarith, by linarith [p.2.2.2]⟩
    have hr_in_S : ∀ p ∈ S, rFun p ∈ S := by
      intro p hp
      have hok := hr_mem_ok p hp
      rcases hp with ⟨hs1, hs2, ht1, ht2⟩
      simp only [rFun, dif_pos hok, S, Set.mem_ofPred_eq]
      have hm0 : 0 ≤ min ((p.1 : ℝ) - (a : ℝ) / M) ((p.2 : ℝ) - (b : ℝ) / M) :=
        le_min (sub_nonneg.mpr hs1) (sub_nonneg.mpr ht1)
      have hm1 := min_le_left ((p.1 : ℝ) - (a : ℝ) / M) ((p.2 : ℝ) - (b : ℝ) / M)
      have hm2 := min_le_right ((p.1 : ℝ) - (a : ℝ) / M) ((p.2 : ℝ) - (b : ℝ) / M)
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    have hr_in_D : ∀ p ∈ S, rFun p ∈ D a b := by
      intro p hp
      have hok := hr_mem_ok p hp
      rcases hp with ⟨hs1, hs2, ht1, ht2⟩
      simp only [rFun, dif_pos hok, D, Set.mem_ofPred_eq]
      rcases le_total ((p.1 : ℝ) - (a : ℝ) / M) ((p.2 : ℝ) - (b : ℝ) / M) with hle | hle
      · left
        rw [min_eq_left hle]
        linarith
      · right; right
        rw [min_eq_right hle]
        have hm0 : 0 ≤ (p.2 : ℝ) - (b : ℝ) / M := sub_nonneg.mpr ht1
        exact ⟨by linarith, by linarith⟩
    have hr_fix : ∀ p ∈ D a b ∩ S, rFun p = p := by
      intro p ⟨hpD, hpS⟩
      have hok := hr_mem_ok p hpS
      rcases hpS with ⟨hs1, hs2, ht1, ht2⟩
      have hm_zero : min ((p.1 : ℝ) - (a : ℝ) / M) ((p.2 : ℝ) - (b : ℝ) / M) = 0 := by
        have hm0 : 0 ≤ min ((p.1 : ℝ) - (a : ℝ) / M) ((p.2 : ℝ) - (b : ℝ) / M) :=
          le_min (sub_nonneg.mpr hs1) (sub_nonneg.mpr ht1)
        rcases hpD with h1 | h2 | ⟨_, h3⟩
        · exact le_antisymm ((min_le_left _ _).trans (by linarith)) hm0
        · have hb0 : (0 : ℝ) ≤ (b : ℝ) / M := div_nonneg (Nat.cast_nonneg b) hM_posR.le
          exact le_antisymm ((min_le_right _ _).trans (by linarith)) hm0
        · exact le_antisymm ((min_le_right _ _).trans (by linarith)) hm0
      simp only [rFun, dif_pos hok, hm_zero, sub_zero]
    have hr_cont : ContinuousOn rFun S := by
      have hm_cont : Continuous (fun p : I × I =>
          min ((p.1 : ℝ) - (a : ℝ) / M) ((p.2 : ℝ) - (b : ℝ) / M)) :=
        ((continuous_subtype_val.comp continuous_fst).sub continuous_const).min
          ((continuous_subtype_val.comp continuous_snd).sub continuous_const)
      have h1 : ContinuousOn (fun p : I × I => ((rFun p).1 : ℝ)) S := by
        refine ((continuous_subtype_val.comp continuous_fst).sub hm_cont).continuousOn.congr ?_
        intro p hp
        dsimp only [rFun]
        rw [dif_pos (hr_mem_ok p hp)]
        rfl
      have h2 : ContinuousOn (fun p : I × I => ((rFun p).2 : ℝ)) S := by
        refine ((continuous_subtype_val.comp continuous_snd).sub hm_cont).continuousOn.congr ?_
        intro p hp
        dsimp only [rFun]
        rw [dif_pos (hr_mem_ok p hp)]
        rfl
      have h1' : ContinuousOn (fun p : I × I => (rFun p).1) S :=
        continuousOn_iff_continuous_domRestrict.mpr
          ((continuousOn_iff_continuous_domRestrict.mp h1).subtype_mk _)
      have h2' : ContinuousOn (fun p : I × I => (rFun p).2) S :=
        continuousOn_iff_continuous_domRestrict.mpr
          ((continuousOn_iff_continuous_domRestrict.mp h2).subtype_mk _)
      exact h1'.prodMk h2'
    have hlam_ne : ∀ p ∈ S, (G (rFun p)).1 i ≠ 0 := by
      intro p hp
      have hrS := hr_in_S p hp
      have hrD := hr_in_D p hp
      have hch : (projMap hi hf (G (rFun p))).1 ∈ chartOpen i := by
        rw [hG_proj (rFun p) hrD]
        exact hi_cell (rFun p) hrS.1 hrS.2.1 hrS.2.2.1 hrS.2.2.2
      exact (coord_smul_secVec hi hf (G (rFun p)) hch).1
    let gS : I × I → ↥(zeroSet f)ᶜ := fun p =>
      if hp : p ∈ S then
        ⟨((G (rFun p)).1 i) • secVec i (H p).1,
          smul_mem_compl hf (hlam_ne p hp)
            (secVec_mem_compl hf (hi_cell p hp.1 hp.2.1 hp.2.2.1 hp.2.2.2))⟩
      else v
    have hgS_eq : ∀ p ∈ S, (gS p).1 = ((G (rFun p)).1 i) • secVec i (H p).1 :=
      fun p hp => by simp only [gS, dif_pos hp]
    have hgS_cont : ContinuousOn gS S := by
      have hlam_cont : ContinuousOn (fun p : I × I => (G (rFun p)).1 i) S :=
        ((continuous_apply i).comp continuous_subtype_val).continuousOn.comp
          (hG_cont.comp hr_cont hr_in_D) (fun _ _ => Set.mem_univ _)
      have hsec_cont : ContinuousOn (fun p : I × I => secVec i (H p).1) S :=
        (continuousOn_secVec i).comp (continuous_subtype_val.comp hH).continuousOn
          (fun p hp => hi_cell p hp.1 hp.2.1 hp.2.2.1 hp.2.2.2)
      have hval : ContinuousOn (fun p : I × I => (gS p).1) S :=
        (hlam_cont.smul hsec_cont).congr hgS_eq
      exact continuousOn_iff_continuous_domRestrict.mpr
        ((continuousOn_iff_continuous_domRestrict.mp hval).subtype_mk _)
    have hagree : ∀ p ∈ D a b ∩ S, G p = gS p := by
      intro p hp
      apply Subtype.ext
      rw [hgS_eq p hp.2, hr_fix p hp, ← hG_proj p hp.1]
      have hch : (projMap hi hf (G p)).1 ∈ chartOpen i := by
        rw [hG_proj p hp.1]
        exact hi_cell p hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2
      exact (coord_smul_secVec hi hf (G p) hch).2.symm
    have hunion : D a b ∪ S = D a (b + 1) := by
      ext p
      simp only [Set.mem_union, Set.mem_ofPred_eq, D, S]
      have hble : (b : ℝ) / M ≤ ((b + 1 : ℕ) : ℝ) / M :=
        div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ b) hM_posR.le
      constructor
      · rintro ((h1 | h2 | ⟨h3, h4⟩) | ⟨_, h2, _, h4⟩)
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr ⟨h3, h4.trans hble⟩)
        · exact Or.inr (Or.inr ⟨h2, h4⟩)
      · rintro (h1 | h2 | ⟨h3, h4⟩)
        · exact Or.inl (Or.inl h1)
        · exact Or.inl (Or.inr (Or.inl h2))
        · rcases le_total (p.1 : ℝ) ((a : ℝ) / M) with ha1 | ha1
          · exact Or.inl (Or.inl ha1)
          · rcases le_total (p.2 : ℝ) ((b : ℝ) / M) with hb1 | hb1
            · exact Or.inl (Or.inr (Or.inr ⟨h3, hb1⟩))
            · exact Or.inr ⟨ha1, h3, hb1, h4⟩
    refine ⟨fun p => if p ∈ D a b then G p else gS p, ?_, ?_, ?_, ?_⟩
    · rw [← hunion]
      exact continuousOn_union_if (hD_cl a b) hS_cl hG_cont hgS_cont hagree
    · intro t
      have h0D : ((0 : I), t) ∈ D a b := Or.inl (div_nonneg (Nat.cast_nonneg a) hM_posR.le)
      dsimp only
      rw [if_pos h0D, hG0 t]
    · intro s
      have hsD : (s, (0 : I)) ∈ D a b := Or.inr (Or.inl rfl)
      dsimp only
      rw [if_pos hsD, hGs0 s]
    · intro p hp
      dsimp only
      by_cases hpD : p ∈ D a b
      · rw [if_pos hpD]
        exact hG_proj p hpD
      · rw [if_neg hpD]
        have hpS : p ∈ S := by
          rw [← hunion] at hp
          exact hp.resolve_left hpD
        simp only [gS, dif_pos hpS]
        have hch : (H p).1 ∈ chartOpen i := hi_cell p hpS.1 hpS.2.1 hpS.2.2.1 hpS.2.2.2
        exact (projMap_smul hi hf (hlam_ne p hpS) ⟨secVec i (H p).1, secVec_mem_compl hf hch⟩).trans
          (projMap_secVec hi hf hch)
  have hrow : ∀ a : ℕ, a ≤ M →
      ∃ G : I × I → ↥(zeroSet f)ᶜ,
        ContinuousOn G (D a 0) ∧
        (∀ t : I, G (0, t) = β t) ∧
        (∀ s : I, G (s, 0) = v) ∧
        (∀ p ∈ D a 0, projMap hi hf (G p) = H p) := by
    intro a
    induction a with
    | zero =>
      intro _
      refine ⟨fun p => β p.2, (β.continuous.comp continuous_snd).continuousOn,
        fun _ => rfl, fun _ => β.source, fun p hp => ?_⟩
      rcases hp with h1 | h2 | ⟨_, h3⟩
      · have hs0 : p.1 = 0 := Subtype.ext (le_antisymm (by simpa using h1) p.1.2.1)
        have hp' : p = (0, p.2) := Prod.ext hs0 rfl
        rw [hp', hH0]
      · have ht0 : p.2 = 0 := Subtype.ext h2
        have hp' : p = (p.1, 0) := Prod.ext rfl ht0
        rw [hp']
        dsimp only
        rw [β.source, hHs0]
      · have ht0 : p.2 = 0 := Subtype.ext (le_antisymm (by simpa using h3) p.2.2.1)
        have hp' : p = (p.1, 0) := Prod.ext rfl ht0
        rw [hp']
        dsimp only
        rw [β.source, hHs0]
    | succ a ih =>
      intro haM
      obtain ⟨G0, hG0_cont, hG0_0, hG0_s0, hG0_proj⟩ := ih (Nat.le_of_succ_le haM)
      have hcol : ∀ b : ℕ, b ≤ M →
          ∃ G : I × I → ↥(zeroSet f)ᶜ,
            ContinuousOn G (D a b) ∧
            (∀ t : I, G (0, t) = β t) ∧
            (∀ s : I, G (s, 0) = v) ∧
            (∀ p ∈ D a b, projMap hi hf (G p) = H p) := by
        intro b
        induction b with
        | zero => intro _; exact ⟨G0, hG0_cont, hG0_0, hG0_s0, hG0_proj⟩
        | succ b ihb =>
          intro hbM
          obtain ⟨Gb, h1, h2, h3, h4⟩ := ihb (Nat.le_of_succ_le hbM)
          exact hstep a b (Nat.lt_of_succ_le haM) (Nat.lt_of_succ_le hbM) Gb h1 h2 h3 h4
      obtain ⟨GM, h1, h2, h3, h4⟩ := hcol M le_rfl
      have hsub : D (a + 1) 0 ⊆ D a M := by
        intro p hp
        rcases hp with h1' | h2' | ⟨_, h3'⟩
        · exact Or.inr (Or.inr ⟨h1', by rw [div_self hM_posR.ne']; exact p.2.2.2⟩)
        · exact Or.inr (Or.inl h2')
        · exact Or.inr (Or.inl (le_antisymm (by simpa using h3') p.2.2.1))
      exact ⟨GM, h1.mono hsub, h2, h3, fun p hp => h4 p (hsub hp)⟩
  obtain ⟨G, hG_cont, hG0, hGs0, hG_proj⟩ := hrow M le_rfl
  have huniv : D M 0 = Set.univ := by
    ext p
    simp only [D, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    left
    rw [div_self hM_posR.ne']
    exact p.1.2.2
  rw [huniv, continuousOn_univ] at hG_cont
  exact ⟨G, hG_cont, hG0, hGs0, fun p => hG_proj p (by rw [huniv]; trivial)⟩

/-! ### Part 6: Exponential lifting and winding number on Circle -/

private lemma exists_exp_lift (c : I → ℂ) (hc : Continuous c)
    (hne : ∀ t : I, c t ≠ 0) (h0 : c 0 = 1) :
    ∃ L : I → ℂ, Continuous L ∧ L 0 = 0 ∧ ∀ t : I, Complex.exp (L t) = c t := by
  have hnorm_pos : ∀ t : I, 0 < ‖c t‖ := fun t => norm_pos_iff.mpr (hne t)
  let uFun : I → ℂ := fun t => c t / (‖c t‖ : ℂ)
  have hu_mem : ∀ t : I, uFun t ∈ Metric.sphere (0 : ℂ) 1 := by
    intro t
    rw [mem_sphere_zero_iff_norm]
    simp only [uFun, norm_div, Complex.norm_real, Real.norm_of_nonneg (hnorm_pos t).le]
    exact div_self (hnorm_pos t).ne'
  have hu_cont : Continuous uFun :=
    hc.div (Complex.continuous_ofReal.comp hc.norm) (fun t => Complex.ofReal_ne_zero.mpr (hnorm_pos t).ne')
  let u : C(I, Circle) := ⟨fun t => ⟨uFun t, hu_mem t⟩, hu_cont.subtype_mk hu_mem⟩
  have hstart : u 0 = Circle.exp (0 : ℝ) := by
    apply Subtype.ext
    change uFun 0 = (Circle.exp (0 : ℝ) : ℂ)
    simp [uFun, h0]
  let θ : I → ℝ := Circle.isCoveringMap_exp.liftPath u 0 hstart
  obtain ⟨hθ_cont, hθ_comp, hθ0⟩ := (Circle.isCoveringMap_exp.eq_liftPath_iff hstart).mp rfl
  have hθ_exp : ∀ t : I, Circle.exp (θ t) = u t := fun t => congrFun hθ_comp t
  let L : I → ℂ := fun t => (Real.log ‖c t‖ : ℂ) + (θ t : ℂ) * Complex.I
  refine ⟨L, ?_, ?_, ?_⟩
  · exact (Complex.continuous_ofReal.comp (hc.norm.log (fun t => (hnorm_pos t).ne'))).add
      ((Complex.continuous_ofReal.comp hθ_cont).mul continuous_const)
  · dsimp only [L]
    rw [h0, norm_one, Real.log_one, show θ 0 = 0 from hθ0]
    simp
  · intro t
    simp only [L]
    rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (hnorm_pos t)]
    have hexp : Complex.exp ((θ t : ℂ) * Complex.I) = uFun t :=
      (Circle.coe_exp (θ t)).symm.trans (congrArg Subtype.val (hθ_exp t))
    rw [hexp]
    simp only [uFun]
    exact mul_div_cancel₀ (c t) (Complex.ofReal_ne_zero.mpr (hnorm_pos t).ne')

private lemma circle_exp_homotopic {p₁ p₂ : Path (1 : Circle) 1}
    (α β : I → ℝ) (hα : Continuous α) (hβ : Continuous β)
    (hp₁ : ∀ t : I, p₁ t = Circle.exp (α t))
    (hp₂ : ∀ t : I, p₂ t = Circle.exp (β t))
    (h0 : α 0 = β 0) (h1 : α 1 = β 1) :
    p₁.Homotopic p₂ := by
  refine ⟨{
    toFun := fun q => Circle.exp ((1 - (q.1 : ℝ)) * α q.2 + (q.1 : ℝ) * β q.2)
    continuous_toFun := by
      have h1s : Continuous (fun q : I × I => (1 : ℝ) - (q.1 : ℝ)) :=
        continuous_const.sub (continuous_subtype_val.comp continuous_fst)
      have hs : Continuous (fun q : I × I => (q.1 : ℝ)) :=
        continuous_subtype_val.comp continuous_fst
      exact Circle.isCoveringMap_exp.continuous.comp
        ((h1s.mul (hα.comp continuous_snd)).add (hs.mul (hβ.comp continuous_snd)))
    map_zero_left := fun t => by
      change Circle.exp ((1 - (0 : ℝ)) * α t + (0 : ℝ) * β t) = p₁ t
      rw [hp₁ t]; congr 1; ring
    map_one_left := fun t => by
      change Circle.exp ((1 - (1 : ℝ)) * α t + (1 : ℝ) * β t) = p₂ t
      rw [hp₂ t]; congr 1; ring
    prop' := fun s t ht => by
      rcases ht with rfl | rfl
      · change Circle.exp ((1 - (s : ℝ)) * α 0 + (s : ℝ) * β 0) = p₁ 0
        rw [← h0, show (1 - (s : ℝ)) * α 0 + (s : ℝ) * α 0 = α 0 by ring, ← hp₁ 0]
      · change Circle.exp ((1 - (s : ℝ)) * α 1 + (s : ℝ) * β 1) = p₁ 1
        rw [← h1, show (1 - (s : ℝ)) * α 1 + (s : ℝ) * α 1 = α 1 by ring, ← hp₁ 1] }⟩

private lemma circle_exp_int_two_pi (m : ℤ) : Circle.exp ((m : ℝ) * (2 * Real.pi)) = 1 := by
  apply Subtype.ext
  rw [Circle.coe_exp]
  rw [show ((((m : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) =
      (m : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I m

private noncomputable def turnLoop (m : ℤ) : Path (1 : Circle) 1 where
  toFun t := Circle.exp ((m : ℝ) * (2 * Real.pi) * (t : ℝ))
  continuous_toFun :=
    Circle.isCoveringMap_exp.continuous.comp (continuous_const.mul continuous_subtype_val)
  source' := by simp
  target' := by
    change Circle.exp ((m : ℝ) * (2 * Real.pi) * (1 : ℝ)) = 1
    rw [mul_one]
    exact circle_exp_int_two_pi m

private lemma turnLoop_trans_homotopic (a b : ℤ) :
    ((turnLoop a).trans (turnLoop b)).Homotopic (turnLoop (a + b)) := by
  let α : I → ℝ := fun t =>
    if (t : ℝ) ≤ 1 / 2 then (a : ℝ) * (2 * Real.pi) * (2 * (t : ℝ))
    else (a : ℝ) * (2 * Real.pi) + (b : ℝ) * (2 * Real.pi) * (2 * (t : ℝ) - 1)
  have hα_cont : Continuous α := by
    apply Continuous.if_le
    · exact continuous_const.mul (continuous_const.mul continuous_subtype_val)
    · exact continuous_const.add
        (continuous_const.mul ((continuous_const.mul continuous_subtype_val).sub continuous_const))
    · exact continuous_subtype_val
    · exact continuous_const
    · intro t ht; rw [ht]; ring
  have hα_exp : ∀ t : I, ((turnLoop a).trans (turnLoop b)) t = Circle.exp (α t) := by
    intro t
    rw [Path.trans_apply]
    by_cases ht : (t : ℝ) ≤ 1 / 2
    · simp only [α, if_pos ht, turnLoop, Path.coe_mk_mk]
      exact dif_pos ht
    · simp only [α, if_neg ht, turnLoop, Path.coe_mk_mk]
      rw [Circle.exp_add, circle_exp_int_two_pi a, one_mul]
      exact dif_neg ht
  apply circle_exp_homotopic α (fun t => ((a + b : ℤ) : ℝ) * (2 * Real.pi) * (t : ℝ)) hα_cont
    (continuous_const.mul continuous_subtype_val) hα_exp (fun _ => rfl)
  · simp [α]
  · have h1 : ¬ ((1 : I) : ℝ) ≤ 1 / 2 := by norm_num
    simp only [α, if_neg h1, Set.Icc.coe_one]
    push_cast
    ring

private lemma turnLoop_class_eq_zpow (k : ℤ) :
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (turnLoop k)) =
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (turnLoop 1))) ^ k := by
  let φ : Multiplicative ℤ →* FundamentalGroup Circle 1 :=
    { toFun := fun m =>
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (turnLoop (Multiplicative.toAdd m)))
      map_one' := by
        change FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (turnLoop 0)) =
          FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (Path.refl 1))
        congr 1
        apply Quotient.sound
        apply circle_exp_homotopic (fun _ => 0) (fun _ => 0) continuous_const continuous_const
        · intro t; simp [turnLoop]
        · intro t; simp
        · rfl
        · rfl
      map_mul' := fun x y => by
        rw [toAdd_mul, add_comm]
        change FundamentalGroup.fromPath
            (Path.Homotopic.Quotient.mk (turnLoop (Multiplicative.toAdd y + Multiplicative.toAdd x))) =
          FundamentalGroup.fromPath
            (Path.Homotopic.Quotient.mk ((turnLoop (Multiplicative.toAdd y)).trans
              (turnLoop (Multiplicative.toAdd x))))
        congr 1
        exact (Quotient.sound (turnLoop_trans_homotopic _ _)).symm }
  have hzpow : Multiplicative.ofAdd k = (Multiplicative.ofAdd (1 : ℤ)) ^ k := by
    rw [← ofAdd_zsmul]
    simp
  calc
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (turnLoop k))
        = φ (Multiplicative.ofAdd k) := rfl
    _ = φ ((Multiplicative.ofAdd (1 : ℤ)) ^ k) := by rw [hzpow]
    _ = (φ (Multiplicative.ofAdd (1 : ℤ))) ^ k := map_zpow φ _ k
    _ = (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (turnLoop 1))) ^ k := rfl

end OMA.H1_mo_199606_R2

open MvPolynomial Topology unitInterval
open OMA.S_mo_199606 (zeroSet projImage)
open OMA.H1_mo_199606_R2

theorem OMA.solution : OMA.R_mo_199606_R2.H1 := by
  intro n d f _ hi hf v γ hγ hv0 hp
  let pMap := projMap hi hf
  have hpv : pMap v = ⟨Projectivization.mk ℂ v.1 hv0, hp⟩ := rfl
  let ψ : FundamentalGroup ↥(zeroSet f)ᶜ v →*
      FundamentalGroup ↥(projImage (zeroSet f))ᶜ ⟨Projectivization.mk ℂ v.1 hv0, hp⟩ :=
    FundamentalGroup.mapOfEq pMap hpv
  have hψ_apply : ∀ (l : Path v v),
      ψ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l)) =
        FundamentalGroup.fromPath
          (Path.Homotopic.Quotient.mk ((l.map pMap.continuous).cast hpv hpv)) := by
    intro l
    change FundamentalGroup.mapOfEq pMap hpv _ = _
    rw [FundamentalGroup.mapOfEq_apply, ← Path.Homotopic.Quotient.mk_map,
      ← Path.Homotopic.Quotient.mk_cast]
    rfl
  refine ⟨ψ, ?_, ?_⟩
  · -- Surjectivity of psi via path lifting
    intro g
    obtain ⟨α, hα⟩ := Quotient.exists_rep (FundamentalGroup.toPath g)
    have hα0 : α 0 = pMap v := by
      rw [α.source, hpv]
    obtain ⟨lift, hlift_cont, hlift0, hlift_proj⟩ :=
      exists_path_lift hi hf v α α.continuous hα0
    have hlift1_proj : pMap (lift 1) = pMap v := by
      rw [hlift_proj 1, α.target, hpv]
    have hmk_eq : Projectivization.mk ℂ (lift 1).1 (ne_zero_of_mem_compl hi hf (lift 1).2) =
        Projectivization.mk ℂ v.1 hv0 := congrArg Subtype.val hlift1_proj
    obtain ⟨μ, hμ⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mp hmk_eq
    have hμ0 : μ ≠ 0 := by
      intro h0
      apply ne_zero_of_mem_compl hi hf (lift 1).2
      rw [← hμ, h0, zero_smul]
    let scale : I → ℂ := fun t => Complex.exp (-(t : ℂ) * Complex.log μ)
    have hscale_cont : Continuous scale :=
      Complex.continuous_exp.comp
        (((Complex.continuous_ofReal.comp continuous_subtype_val).neg).mul continuous_const)
    have hscale_ne : ∀ t : I, scale t ≠ 0 := fun t => Complex.exp_ne_zero _
    let β : Path v v :=
      { toFun := fun t => ⟨scale t • (lift t).1, smul_mem_compl hf (hscale_ne t) (lift t).2⟩
        continuous_toFun :=
          (hscale_cont.smul (continuous_subtype_val.comp hlift_cont)).subtype_mk _
        source' := by
          apply Subtype.ext
          simp only [scale, Set.Icc.coe_zero, Complex.ofReal_zero, neg_zero, zero_mul,
            Complex.exp_zero, one_smul, hlift0]
        target' := by
          apply Subtype.ext
          simp only [scale, Set.Icc.coe_one, Complex.ofReal_one, neg_mul, one_mul,
            Complex.exp_neg, Complex.exp_log hμ0]
          rw [← hμ, smul_smul, inv_mul_cancel₀ hμ0, one_smul] }
    refine ⟨FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk β), ?_⟩
    rw [hψ_apply β]
    have hmap_eq : (β.map pMap.continuous).cast hpv hpv = α := by
      ext t
      change (pMap ⟨scale t • (lift t).1, _⟩).1 = (α t).1
      rw [projMap_smul hi hf (hscale_ne t) (lift t), hlift_proj t]
    rw [hmap_eq]
    have hg : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk α) = g := by
      change FundamentalGroup.fromPath ⟦α⟧ = g
      rw [hα]
    exact hg
  · -- Exactness: ker psi = zpowers [gamma]
    apply le_antisymm
    · -- ker psi <= zpowers [gamma]
      intro g hg
      rw [MonoidHom.mem_ker] at hg
      obtain ⟨β, hβ⟩ := Quotient.exists_rep (FundamentalGroup.toPath g)
      have hg_eq : g = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk β) := by
        change g = FundamentalGroup.fromPath ⟦β⟧
        rw [hβ]
      rw [hg_eq, hψ_apply β] at hg
      let vB : ↥(projImage (zeroSet f))ᶜ := ⟨Projectivization.mk ℂ v.1 hv0, hp⟩
      have hq_eq : Path.Homotopic.Quotient.mk ((β.map pMap.continuous).cast hpv hpv) =
          Path.Homotopic.Quotient.mk (Path.refl vB) := hg
      have hhom : ((β.map pMap.continuous).cast hpv hpv).Homotopic
          (Path.refl vB) := Quotient.exact hq_eq
      obtain ⟨H⟩ := hhom
      obtain ⟨G, hG_cont, hG0, hGs0, hG_proj⟩ := exists_homotopy_lift hi hf v β H H.continuous
        (fun t => H.map_zero_left t)
        (fun s => (H.prop s 0 (Or.inl rfl)).trans (((β.map pMap.continuous).cast hpv hpv).source.trans hpv.symm))
      -- Pick a nonzero coordinate of v to read fiber coordinates on the top & right edges
      have hv_coord : ∃ i₀ : Fin n, v.1 i₀ ≠ 0 := by
        by_contra h
        push Not at h
        exact hv0 (funext h)
      obtain ⟨i₀, hi₀⟩ := hv_coord
      have hfib : ∀ u : ↥(zeroSet f)ᶜ, pMap u = pMap v →
          u.1 i₀ / v.1 i₀ ≠ 0 ∧ (u.1 i₀ / v.1 i₀) • v.1 = u.1 := by
        intro u hu
        have hmk := congrArg Subtype.val hu
        obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mp hmk
        have ha0 : a ≠ 0 := by
          intro h0
          apply ne_zero_of_mem_compl hi hf u.2
          rw [← ha, h0, zero_smul]
        have hau : u.1 i₀ / v.1 i₀ = a := by
          have := congrFun ha i₀
          simp only [Pi.smul_apply, smul_eq_mul] at this
          rw [← this, mul_div_cancel_right₀ a hi₀]
        rw [hau]
        exact ⟨ha0, ha⟩
      let cR : I → ℂ := fun s => (G (s, 1)).1 i₀ / v.1 i₀
      have hcR_cont : Continuous cR :=
        (((continuous_apply i₀).comp continuous_subtype_val).comp
          (hG_cont.comp (continuous_id.prodMk continuous_const))).div_const (v.1 i₀)
      have hR_proj : ∀ s : I, pMap (G (s, 1)) = pMap v := fun s => by
        rw [hG_proj (s, 1)]
        exact (H.prop s 1 (Or.inr rfl)).trans (((β.map pMap.continuous).cast hpv hpv).target.trans hpv.symm)
      have hcR_ne : ∀ s : I, cR s ≠ 0 := fun s => (hfib (G (s, 1)) (hR_proj s)).1
      have hcR_eq : ∀ s : I, cR s • v.1 = (G (s, 1)).1 := fun s => (hfib (G (s, 1)) (hR_proj s)).2
      have hcR0 : cR 0 = 1 := by
        simp only [cR, hG0 1, β.target, div_self hi₀]
      obtain ⟨LR, hLR_cont, hLR0, hLR_exp⟩ := exists_exp_lift cR hcR_cont hcR_ne hcR0
      let cT : I → ℂ := fun t => (G (1, t)).1 i₀ / v.1 i₀
      have hcT_cont : Continuous cT :=
        (((continuous_apply i₀).comp continuous_subtype_val).comp
          (hG_cont.comp (continuous_const.prodMk continuous_id))).div_const (v.1 i₀)
      have hT_proj : ∀ t : I, pMap (G (1, t)) = pMap v := fun t => by
        rw [hG_proj (1, t)]
        exact (H.map_one_left t).trans hpv.symm
      have hcT_ne : ∀ t : I, cT t ≠ 0 := fun t => (hfib (G (1, t)) (hT_proj t)).1
      have hcT_eq : ∀ t : I, cT t • v.1 = (G (1, t)).1 := fun t => (hfib (G (1, t)) (hT_proj t)).2
      have hcT0 : cT 0 = 1 := by
        simp only [cT, hGs0 1, div_self hi₀]
      have hcT1 : cT 1 = cR 1 := rfl
      -- Fiber loop c(t) = exp(-t * LR 1) * cT t
      let c : I → ℂ := fun t => Complex.exp (-(t : ℂ) * LR 1) * cT t
      have hc_cont : Continuous c :=
        (Complex.continuous_exp.comp
          (((Complex.continuous_ofReal.comp continuous_subtype_val).neg).mul continuous_const)).mul
            hcT_cont
      have hc_ne : ∀ t : I, c t ≠ 0 := fun t => mul_ne_zero (Complex.exp_ne_zero _) (hcT_ne t)
      have hc0 : c 0 = 1 := by simp [c, hcT0]
      have hc1 : c 1 = 1 := by
        simp only [c, Set.Icc.coe_one, Complex.ofReal_one, neg_mul, one_mul,
          Complex.exp_neg, hcT1, hLR_exp 1]
        exact inv_mul_cancel₀ (hcR_ne 1)
      let δ : Path v v :=
        { toFun := fun t => ⟨c t • v.1, smul_mem_compl hf (hc_ne t) v.2⟩
          continuous_toFun := (hc_cont.smul continuous_const).subtype_mk _
          source' := by apply Subtype.ext; simp [hc0]
          target' := by apply Subtype.ext; simp [hc1] }
      -- Rescaled homotopy Hhat : β.Homotopy δ
      have hβδ : β.Homotopic δ := by
        refine ⟨{
          toFun := fun q =>
            ⟨Complex.exp (-(q.2 : ℂ) * LR q.1) • (G q).1,
              smul_mem_compl hf (Complex.exp_ne_zero _) (G q).2⟩
          continuous_toFun := by
            have hexp_cont : Continuous (fun q : I × I => Complex.exp (-(q.2 : ℂ) * LR q.1)) :=
              Complex.continuous_exp.comp
                (((Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_snd)).neg).mul
                  (hLR_cont.comp continuous_fst))
            exact (hexp_cont.smul (continuous_subtype_val.comp hG_cont)).subtype_mk _
          map_zero_left := fun t => by
            apply Subtype.ext
            simp [hLR0, hG0 t]
          map_one_left := fun t => by
            apply Subtype.ext
            change Complex.exp (-(t : ℂ) * LR 1) • (G (1, t)).1 = c t • v.1
            rw [← hcT_eq t, smul_smul]
          prop' := fun s t ht => by
            rcases ht with rfl | rfl
            · apply Subtype.ext
              simp [hGs0 s]
            · apply Subtype.ext
              change Complex.exp (-((1 : I) : ℂ) * LR s) • (G (s, 1)).1 = (β 1).1
              rw [β.target, Set.Icc.coe_one, Complex.ofReal_one, neg_mul, one_mul,
                Complex.exp_neg, hLR_exp s, ← hcR_eq s, smul_smul,
                inv_mul_cancel₀ (hcR_ne s), one_smul] }⟩
      -- Radially shrink δ to a Circle loop pushed forward along fibMap
      have hnorm_pos : ∀ t : I, 0 < ‖c t‖ := fun t => norm_pos_iff.mpr (hc_ne t)
      let uFun : I → ℂ := fun t => c t / (‖c t‖ : ℂ)
      have hu_mem : ∀ t : I, uFun t ∈ Metric.sphere (0 : ℂ) 1 := fun t => by
        rw [mem_sphere_zero_iff_norm]
        simp only [uFun, norm_div, Complex.norm_real, Real.norm_of_nonneg (hnorm_pos t).le]
        exact div_self (hnorm_pos t).ne'
      have hu_cont : Continuous uFun :=
        hc_cont.div (Complex.continuous_ofReal.comp hc_cont.norm)
          (fun t => Complex.ofReal_ne_zero.mpr (hnorm_pos t).ne')
      let uPath : Path (1 : Circle) 1 :=
        { toFun := fun t => ⟨uFun t, hu_mem t⟩
          continuous_toFun := hu_cont.subtype_mk hu_mem
          source' := by apply Subtype.ext; simp [uFun, hc0]
          target' := by apply Subtype.ext; simp [uFun, hc1] }
      let fibMap : C(Circle, ↥(zeroSet f)ᶜ) :=
        { toFun := fun z => ⟨(z : ℂ) • v.1, smul_mem_compl hf (Circle.coe_ne_zero z) v.2⟩
          continuous_toFun :=
            ((continuous_subtype_val).smul continuous_const).subtype_mk _ }
      have hfib1 : fibMap 1 = v := Subtype.ext (by change ((1 : Circle) : ℂ) • v.1 = v.1; simp)
      have hδu : δ.Homotopic ((uPath.map fibMap.continuous).cast hfib1.symm hfib1.symm) := by
        have hpos_mix : ∀ (s t : I), (0 : ℝ) < (1 - (s : ℝ)) * ‖c t‖ + (s : ℝ) := fun s t => by
          have hs0 : (0 : ℝ) ≤ s := s.2.1
          have hs1 : (s : ℝ) ≤ 1 := s.2.2
          have hn : 0 < ‖c t‖ := hnorm_pos t
          by_cases h1 : (s : ℝ) = 1
          · rw [h1]; linarith
          · have hs_lt : (s : ℝ) < 1 := lt_of_le_of_ne hs1 h1
            have : 0 < (1 - (s : ℝ)) * ‖c t‖ := mul_pos (by linarith) hn
            linarith
        refine ⟨{
          toFun := fun q =>
            ⟨((((1 - (q.1 : ℝ)) * ‖c q.2‖ + (q.1 : ℝ) : ℝ) : ℂ) * uFun q.2) • v.1,
              smul_mem_compl hf
                (mul_ne_zero (Complex.ofReal_ne_zero.mpr (hpos_mix q.1 q.2).ne')
                  (div_ne_zero (hc_ne q.2) (Complex.ofReal_ne_zero.mpr (hnorm_pos q.2).ne')))
                v.2⟩
          continuous_toFun := by
            have hr : Continuous (fun q : I × I =>
                (((1 - (q.1 : ℝ)) * ‖c q.2‖ + (q.1 : ℝ) : ℝ) : ℂ)) :=
              Complex.continuous_ofReal.comp
                (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
                  (hc_cont.norm.comp continuous_snd)).add
                    (continuous_subtype_val.comp continuous_fst))
            exact ((hr.mul (hu_cont.comp continuous_snd)).smul continuous_const).subtype_mk _
          map_zero_left := fun t => by
            apply Subtype.ext
            change ((((1 - (0 : ℝ)) * ‖c t‖ + (0 : ℝ) : ℝ) : ℂ) * (c t / (‖c t‖ : ℂ))) • v.1 = c t • v.1
            rw [sub_zero, one_mul, add_zero,
              mul_div_cancel₀ (c t) (Complex.ofReal_ne_zero.mpr (hnorm_pos t).ne')]
          map_one_left := fun t => by
            apply Subtype.ext
            change ((((1 - (1 : ℝ)) * ‖c t‖ + (1 : ℝ) : ℝ) : ℂ) * uFun t) • v.1 = uFun t • v.1
            simp
          prop' := fun s t ht => by
            rcases ht with rfl | rfl
            · apply Subtype.ext
              change ((((1 - (s : ℝ)) * ‖c 0‖ + (s : ℝ) : ℝ) : ℂ) * uFun 0) • v.1 = (δ 0).1
              simp [δ, uFun, hc0]
            · apply Subtype.ext
              change ((((1 - (s : ℝ)) * ‖c 1‖ + (s : ℝ) : ℝ) : ℂ) * uFun 1) • v.1 = (δ 1).1
              simp [δ, uFun, hc1] }⟩
      -- Lift uPath on Circle to find winding number k : ℤ
      have hustart : uPath 0 = Circle.exp (0 : ℝ) := by rw [uPath.source, Circle.exp_zero]
      let θu : I → ℝ := Circle.isCoveringMap_exp.liftPath uPath.toContinuousMap 0 hustart
      obtain ⟨hθu_cont, hθu_comp, hθu0⟩ := (Circle.isCoveringMap_exp.eq_liftPath_iff hustart).mp rfl
      have hθu_exp : ∀ t : I, uPath t = Circle.exp (θu t) := fun t => (congrFun hθu_comp t).symm
      have hθu1_one : Complex.exp ((θu 1 : ℂ) * Complex.I) = 1 := by
        have h1 : Circle.exp (θu 1) = 1 := (hθu_exp 1).symm.trans uPath.target
        simpa [Circle.coe_exp] using congrArg Subtype.val h1
      obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hθu1_one
      have hθu1 : θu 1 = (k : ℝ) * (2 * Real.pi) := by
        have hk' : ((θu 1 : ℝ) : ℂ) * Complex.I = (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
          rw [hk]; push_cast; ring
        exact Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero hk')
      have hu_turn : (turnLoop k).Homotopic uPath :=
        circle_exp_homotopic (fun t => (k : ℝ) * (2 * Real.pi) * (t : ℝ)) θu
          (continuous_const.mul continuous_subtype_val) hθu_cont
          (fun _ => rfl) hθu_exp
          (by change (k : ℝ) * (2 * Real.pi) * (0 : ℝ) = θu 0; rw [mul_zero]; exact hθu0.symm)
          (by change (k : ℝ) * (2 * Real.pi) * (1 : ℝ) = θu 1; rw [mul_one, hθu1])
      -- Push along FundamentalGroup.mapOfEq fibMap hfib1
      let φfib := FundamentalGroup.mapOfEq fibMap hfib1
      have hφfib_apply : ∀ (l : Path (1 : Circle) 1),
          φfib (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l)) =
            FundamentalGroup.fromPath
              (Path.Homotopic.Quotient.mk ((l.map fibMap.continuous).cast hfib1.symm hfib1.symm)) := by
        intro l
        change FundamentalGroup.mapOfEq fibMap hfib1 _ = _
        rw [FundamentalGroup.mapOfEq_apply, ← Path.Homotopic.Quotient.mk_map,
          ← Path.Homotopic.Quotient.mk_cast]
      have hturn1 : φfib (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (turnLoop 1))) =
          FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) := by
        rw [hφfib_apply (turnLoop 1)]
        congr 1
        apply congrArg Path.Homotopic.Quotient.mk
        apply Path.ext
        funext t
        apply Subtype.ext
        rw [hγ t]
        change (Circle.exp ((1 : ℤ) * (2 * Real.pi) * (t : ℝ)) : ℂ) • v.1 = _
        rw [Circle.coe_exp]
        congr 1
        congr 1
        push_cast
        ring
      rw [Subgroup.mem_zpowers_iff]
      refine ⟨k, ?_⟩
      calc
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) ^ k
            = (φfib (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (turnLoop 1)))) ^ k := by
              rw [hturn1]
        _ = φfib ((FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (turnLoop 1))) ^ k) :=
              (map_zpow φfib _ k).symm
        _ = φfib (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (turnLoop k))) := by
              rw [← turnLoop_class_eq_zpow k]
        _ = φfib (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk uPath)) := by
              exact congrArg (fun x => φfib (FundamentalGroup.fromPath x)) (Quotient.sound hu_turn)
        _ = FundamentalGroup.fromPath
              (Path.Homotopic.Quotient.mk ((uPath.map fibMap.continuous).cast hfib1.symm hfib1.symm)) :=
              hφfib_apply uPath
        _ = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk δ) := by
              exact congrArg FundamentalGroup.fromPath (Quotient.sound hδu).symm
        _ = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk β) := by
              exact congrArg FundamentalGroup.fromPath (Quotient.sound hβδ).symm
        _ = g := hg_eq.symm
    · -- zpowers [gamma] <= ker psi
      rw [Subgroup.zpowers_le, MonoidHom.mem_ker]
      change ψ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) = 1
      rw [hψ_apply γ]
      have hconst : (γ.map pMap.continuous).cast hpv hpv =
          Path.refl (⟨Projectivization.mk ℂ v.1 hv0, hp⟩ : ↥(projImage (zeroSet f))ᶜ) := by
        ext t
        change (pMap (γ t)).1 = Projectivization.mk ℂ v.1 hv0
        have hγt : γ t = ⟨Complex.exp (2 * Real.pi * Complex.I * (t : ℂ)) • v.1,
            smul_mem_compl hf (Complex.exp_ne_zero _) v.2⟩ := Subtype.ext (hγ t)
        rw [hγt, projMap_smul hi hf (Complex.exp_ne_zero _) v]
        rfl
      rw [hconst]
      rfl
