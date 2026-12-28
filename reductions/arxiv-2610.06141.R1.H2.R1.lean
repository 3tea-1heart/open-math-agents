import OMAReductions.R_arxiv_2610_06141_R1

-- Reduction arxiv-2610.06141.R1.H2.R1 of step arxiv-2610.06141.R1.H2
-- Credit: @PythonProgrammer77

/-!
Combine singleton columns with a truncated system of unit vectors on their
complement. The high-diagonal count of Deregowska and Lewandowska,
arXiv:2610.06141 Lemma 2.2, is proved below by a direct test-vector argument.
H1 is a packing problem in at most six active coordinates, with a
computer-assisted paper proof in LTS notes 3280808 and 3280900.
H2 is the higher-codimension case.
The truncation adapts Proposition 2.1 of arXiv:2612.13590.
-/

namespace OMA.R_arxiv_2610_06141_R1_H2_R1

open OMA.S_arxiv_2610_06141

def H1 : Prop :=
  ∀ (N r : ℕ) (W : Submodule ℝ (Fin N → ℝ)), r ≤ 3 → r ≤ Module.finrank ℝ W →
    ∀ B : Finset (Fin N), B.card ≤ 6 → (∀ w : W, ∀ l ∉ B, w.val l = 0) →
    ∃ v : Fin r → W, (∀ i, ‖v i‖ = 1) ∧
      ∀ i j, i ≠ j → ∀ l, |(v i).val l| + |(v j).val l| ≤ 3/2

def H2 : Prop :=
  ∀ (N : ℕ) (V : Submodule ℝ (Fin N → ℝ)), V ≠ ⊥ → Module.finrank ℝ V + 4 ≤ N →
    let L := projectionConstant V
    L < 4/3 → distanceToSupSpace V ≤ L / (4 - 3 * L)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/dcfe141c8897b0b456e80c13107083f7f7d132e2/reductions/arxiv-2610.06141.R1.lean (via LTS Wiki)
-- Credit: @dynamicwebpaige
lemma projection_set_nonempty {N : ℕ} (V : Submodule ℝ (Fin N → ℝ)) :
    {r : ℝ | ∃ P : (Fin N → ℝ) →L[ℝ] V,
      (∀ v : V, P (v : Fin N → ℝ) = v) ∧ ‖P‖ = r}.Nonempty := by
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl V
  let p : (Fin N → ℝ) →ₗ[ℝ] V := V.projectionOnto W hW
  let P : (Fin N → ℝ) →L[ℝ] V := p.toContinuousLinearMap
  refine ⟨‖P‖, P, fun v => ?_, rfl⟩
  exact Submodule.projectionOnto_apply_left hW v

private lemma one_le_projection_norm {N : ℕ} {V : Submodule ℝ (Fin N → ℝ)} (hV : V ≠ ⊥)
    (P : (Fin N → ℝ) →L[ℝ] V) (hP : ∀ v : V, P (v : Fin N → ℝ) = v) :
    1 ≤ ‖P‖ := by
  have hex : ∃ x ∈ V, x ≠ 0 := by
    by_contra h
    push Not at h
    apply hV
    rw [Submodule.eq_bot_iff]
    exact h
  obtain ⟨x, hxV, hx0⟩ := hex
  let v : V := ⟨x, hxV⟩
  have hv0 : v ≠ 0 := fun h => hx0 (congrArg Subtype.val h)
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  have h1 : ‖v‖ ≤ ‖P‖ * ‖v‖ := by
    calc ‖v‖ = ‖P (v : Fin N → ℝ)‖ := by rw [hP v]
      _ ≤ ‖P‖ * ‖(v : Fin N → ℝ)‖ := P.le_opNorm (v : Fin N → ℝ)
      _ = ‖P‖ * ‖v‖ := rfl
  nlinarith

private lemma one_le_projectionConstant {N : ℕ} {V : Submodule ℝ (Fin N → ℝ)} (hV : V ≠ ⊥) :
    1 ≤ OMA.S_arxiv_2610_06141.projectionConstant V := by
  unfold OMA.S_arxiv_2610_06141.projectionConstant
  refine le_csInf (projection_set_nonempty V) ?_
  rintro r ⟨P, hP, rfl⟩
  exact one_le_projection_norm hV P hP

/-- Each input column has disjoint support from the others. It admits
a test vector w whose image dominates the approximation error. -/
private lemma mixed {N : ℕ} (V : Submodule ℝ (Fin N → ℝ)) (hV : V ≠ ⊥)
    (P : (Fin N → ℝ) →L[ℝ] V) (hl : ‖P‖ < 4/3)
    (X : Fin (Module.finrank ℝ V) → Fin N → ℝ)
    (hx : ∀ i l, |X i l| ≤ 1)
    (hd : ∀ i j, i ≠ j → ∀ l, X i l = 0 ∨ X j l = 0)
    (ht : ∀ i, ∃ w : Fin N → ℝ, ∃ b : ℝ, 0 ≤ b ∧
      4 - 3 * ‖P‖ + ‖P‖ * b ≤ ‖P w‖ ∧
      (∀ l, |w l - X i l| ≤ b) ∧
      (∀ j, i ≠ j → ∀ l, X j l ≠ 0 → |w l| + |X j l| ≤ b)) :
    distanceToSupSpace V ≤ ‖P‖ / (4 - 3 * ‖P‖) := by
  classical
  let d := Module.finrank ℝ V
  have hd_pos : 0 < d := Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr hV)
  have hdenom_pos : 0 < 4 - 3 * ‖P‖ := by linarith
  let Z : (Fin d → ℝ) →ₗ[ℝ] (Fin N → ℝ) :=
    { toFun := fun u => ∑ i, u i • X i
      map_add' := by intro x y; simp [add_smul, Finset.sum_add_distrib]
      map_smul' := by intro c x; simp [mul_smul, Finset.smul_sum] }
  have entry (u : Fin d → ℝ) (l : Fin N) (k : Fin d) :
      ∃ j, Z u l = u j * X j l ∧ (k ≠ j → X j l ≠ 0) := by
    change ∃ j, (∑ i, u i • X i) l = u j * X j l ∧ (k ≠ j → X j l ≠ 0)
    rw [Finset.sum_apply]
    by_cases h : ∃ i, X i l ≠ 0
    · obtain ⟨i,hi⟩ := h
      refine ⟨i, ?_, fun _ => hi⟩
      rw [Finset.sum_eq_single i]
      · rfl
      · intro j _ hji
        simp [(hd i j hji.symm l).resolve_left hi]
      · simp
    · push Not at h
      refine ⟨k, ?_, by simp⟩
      simp [Pi.smul_apply, h]
  have scalar (u : Fin d → ℝ) (i) : |u i| ≤ ‖u‖ := by
    simpa only [Real.norm_eq_abs] using norm_le_pi_norm u i
  have hZ (u : Fin d → ℝ) : ‖Z u‖ ≤ ‖u‖ := by
    rw [pi_norm_le_iff_of_nonneg (norm_nonneg u)]
    intro l
    obtain ⟨j,hj,_⟩ := entry u l ⟨0,hd_pos⟩
    rw [Real.norm_eq_abs, hj, abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hx _ _)).trans (scalar u j)
  let S : (Fin d → ℝ) →L[ℝ] V := (P.toLinearMap.comp Z).toContinuousLinearMap
  have hS_apply (u) : S u = P (Z u) := rfl
  have hS_norm : ‖S‖ ≤ ‖P‖ := by
    refine ContinuousLinearMap.opNorm_le_bound S (norm_nonneg P) fun u => ?_
    exact (P.le_opNorm (Z u)).trans (mul_le_mul_of_nonneg_left (hZ u) (norm_nonneg P))
  have hS_lower (u : Fin d → ℝ) : (4 - 3 * ‖P‖) * ‖u‖ ≤ ‖S u‖ := by
    obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun j => |u j|)
      (show (Finset.univ : Finset (Fin d)).Nonempty from ⟨⟨0,hd_pos⟩, Finset.mem_univ _⟩)
    have eq : ‖u‖ = |u i| := by
      refine le_antisymm ?_ (scalar u i)
      rw [pi_norm_le_iff_of_nonneg (abs_nonneg _)]
      intro j
      rw [Real.norm_eq_abs]
      exact hi j (Finset.mem_univ j)
    obtain ⟨w,b,hb,hw,err,rest⟩ := ht i
    have herror : ‖u i • w - Z u‖ ≤ ‖u‖ * b := by
      rw [pi_norm_le_iff_of_nonneg (mul_nonneg (norm_nonneg u) hb)]
      intro l
      obtain ⟨j,hj,hne⟩ := entry u l i
      rw [Real.norm_eq_abs, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hj]
      by_cases h : i = j
      · subst j
        rw [← mul_sub, abs_mul]
        exact mul_le_mul (scalar u i) (err l) (abs_nonneg _) (norm_nonneg _)
      · refine (abs_sub _ _).trans ?_
        rw [abs_mul, abs_mul]
        calc
          _ ≤ ‖u‖ * |w l| + ‖u‖ * |X j l| :=
            add_le_add (mul_le_mul_of_nonneg_right (scalar u i) (abs_nonneg _))
              (mul_le_mul_of_nonneg_right (scalar u j) (abs_nonneg _))
          _ ≤ ‖u‖ * b := by
            rw [← mul_add]
            exact mul_le_mul_of_nonneg_left (rest j h l (hne h)) (norm_nonneg _)
    have h1 := (P.le_opNorm (u i • w - Z u)).trans
      (mul_le_mul_of_nonneg_left herror (norm_nonneg P))
    rw [map_sub, map_smul, ← hS_apply] at h1
    have h2 := norm_le_norm_sub_add (u i • P w) (S u)
    rw [norm_smul, Real.norm_eq_abs, ← eq] at h2
    linarith only [h1,h2,mul_le_mul_of_nonneg_left hw (norm_nonneg u)]
  -- The inverse-norm argument follows the same source as above.
  have hS_inj : Function.Injective S.toLinearMap := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    have h0 : (4 - 3 * ‖P‖) * ‖u‖ ≤ 0 := by
      calc (4 - 3 * ‖P‖) * ‖u‖ ≤ ‖S u‖ := hS_lower u
        _ = 0 := by rw [show S u = 0 from hu, norm_zero]
    have hnorm0 : ‖u‖ ≤ 0 := nonpos_of_mul_nonpos_right h0 hdenom_pos
    exact norm_eq_zero.mp (le_antisymm hnorm0 (norm_nonneg u))
  have hS_bij : Function.Bijective S.toLinearMap := by
    refine ⟨hS_inj, ?_⟩
    rw [← LinearMap.injective_iff_surjective_of_finrank_eq_finrank]
    · exact hS_inj
    · simp [d]
  let e_lin : (Fin d → ℝ) ≃ₗ[ℝ] V := LinearEquiv.ofBijective S.toLinearMap hS_bij
  let T : V ≃L[ℝ] (Fin d → ℝ) :=
    { e_lin.symm with
      continuous_toFun := LinearMap.continuous_of_finiteDimensional e_lin.symm.toLinearMap
      continuous_invFun := LinearMap.continuous_of_finiteDimensional e_lin.toLinearMap }
  have hTsymm : T.symm.toContinuousLinearMap = S := by
    ext u i
    rfl
  have hT_norm : ‖T.toContinuousLinearMap‖ ≤ (4 - 3 * ‖P‖)⁻¹ := by
    refine ContinuousLinearMap.opNorm_le_bound T.toContinuousLinearMap
      (inv_nonneg.mpr hdenom_pos.le) fun y => ?_
    have hST : S (T y) = y := e_lin.apply_symm_apply y
    have hlow := hS_lower (T y)
    rw [hST] at hlow
    change ‖T y‖ ≤ (4 - 3 * ‖P‖)⁻¹ * ‖y‖
    rw [inv_mul_eq_div, le_div_iff₀' hdenom_pos]
    exact hlow
  have hprod : ‖T.toContinuousLinearMap‖ * ‖T.symm.toContinuousLinearMap‖ ≤
      ‖P‖ / (4 - 3 * ‖P‖) := by
    rw [hTsymm, div_eq_inv_mul]
    exact mul_le_mul hT_norm hS_norm (norm_nonneg S) (inv_nonneg.mpr hdenom_pos.le)
  unfold OMA.S_arxiv_2610_06141.distanceToSupSpace
  refine le_trans (csInf_le ?_ ?_) hprod
  · refine ⟨0, ?_⟩
    rintro r ⟨U, rfl⟩
    exact mul_nonneg (norm_nonneg U.toContinuousLinearMap)
      (norm_nonneg U.symm.toContinuousLinearMap)
  · exact ⟨T, rfl⟩

/-- Truncate at three quarters and rescale the excess. -/
private lemma cut_columns {N r s : ℕ} (V : Submodule ℝ (Fin N → ℝ))
    (v : Fin r → V) (hv : ∀ i, ‖v i‖ = 1)
    (hp : ∀ i j, i ≠ j → ∀ l, |(v i).val l| + |(v j).val l| ≤ 3/2)
    (g : Fin s ↪ Fin N) (hz : ∀ i j, (v i).val (g j) = 0)
    (P : (Fin N → ℝ) →L[ℝ] V) (hP : ∀ x : V, P x.val = x)
    (hg : ∀ j, 2 - ‖P‖ ≤ |(P (Pi.single (g j) (1 : ℝ))).val (g j)|) :
    ∃ X : (Fin r ⊕ Fin s) → Fin N → ℝ, (∀ i l, |X i l| ≤ 1) ∧
      (∀ i j, i ≠ j → ∀ l, X i l = 0 ∨ X j l = 0) ∧
      ∀ i, ∃ w : Fin N → ℝ, ∃ b : ℝ, 0 ≤ b ∧
        4 - 3 * ‖P‖ + ‖P‖ * b ≤ ‖P w‖ ∧
        (∀ l, |w l - X i l| ≤ b) ∧
        (∀ j, i ≠ j → ∀ l, X j l ≠ 0 → |w l| + |X j l| ≤ b) := by
  let f (x : ℝ) := if 3 < 4*x then 4*x-3 else if 4*x < -3 then 4*x+3 else 0
  have fa (x : ℝ) : |f x| = max 0 (4*|x|-3) := by
    dsimp only [f]
    split_ifs with hp hn
    · rw [abs_of_pos (by linarith : 0 < x), abs_of_pos (by linarith : 0 < 4*x-3),
          max_eq_right (by linarith)]
    · rw [abs_of_neg (by linarith : x < 0), abs_of_neg (by linarith : 4*x+3 < 0),
          max_eq_right (by linarith)]
      ring
    · rw [abs_zero, max_eq_left (by rw [abs_eq_max_neg, max_def]; split_ifs <;> linarith)]
  have fb (x : ℝ) : |4*x-f x| ≤ 3 := by
    dsimp only [f]
    rw [abs_le]
    split_ifs <;> constructor <;> linarith
  have f0 : f 0 = 0 := by norm_num [f]
  have bounds (i : Fin r) (l : Fin N) : |(v i).val l| ≤ 1 := by
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm (v i).val l).trans (hv i).le
  have clear (x : ℝ) (h : f x ≠ 0) : 3 < 4*|x| := by
    have z := abs_pos.mpr h
    rw [fa, lt_max_iff] at z
    rcases z with z | z <;> linarith
  let X : (Fin r ⊕ Fin s) → Fin N → ℝ :=
    Sum.elim (fun i l => f ((v i).val l)) (fun j => Pi.single (g j) 1)
  have bound (i) (l) : |X i l| ≤ 1 := by
    cases i with
    | inl i =>
        change |f _| ≤ 1
        rw [fa, max_le_iff]
        exact ⟨by norm_num, by linarith [bounds i l]⟩
    | inr i =>
        simp only [X, Sum.elim_inr, Pi.single_apply]
        split_ifs <;> norm_num
  have disj (i j) (ne : i ≠ j) (l) : X i l = 0 ∨ X j l = 0 := by
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        simp only [X, Sum.elim_inl]
        by_contra! bad
        linarith [clear _ bad.1, clear _ bad.2, hp i j (by simpa using ne) l]
      | inr j =>
        by_cases e : l = g j
        · left; simp [X,e,hz,f0]
        · right; simp [X,e]
    | inr i =>
      by_cases e : l = g i
      · right
        cases j with
        | inl j => simp [X,e,hz,f0]
        | inr j =>
            have hne : g i ≠ g j := g.injective.ne (by simpa using ne)
            simp [X,e,hne]
      · left; simp [X,e]
  refine ⟨X,bound,disj,?_⟩
  rintro (i | i)
  · refine ⟨(4:ℝ) • (v i).val, 3, by norm_num, ?_, fun l => fb _, ?_⟩
    · rw [map_smul, hP, norm_smul, hv]
      norm_num; linarith
    rintro (j|j) hne l hactive
    · have hact : f ((v j).val l) ≠ 0 := hactive
      have act := clear _ hact
      simp only [Pi.smul_apply, smul_eq_mul, X, Sum.elim_inl, abs_mul, fa,
        abs_of_pos (by norm_num : (0:ℝ)<4),
        max_eq_right (by linarith : 0 ≤ 4*|(v j).val l|-3)]
      linarith [hp i j (by simpa using hne) l]
    · by_cases e : l = g j
      · simp [X,e,hz]
      · exact False.elim (hactive (by simp [X,e]))
  · let u : Fin N → ℝ := Pi.single (g i) 1
    refine ⟨(2:ℝ) • u, 1, by norm_num, ?_, ?_, ?_⟩
    · have hi : 2 - ‖P‖ ≤ ‖P u‖ :=
        (hg i).trans (by
          rw [← Real.norm_eq_abs]
          exact norm_le_pi_norm (P u).val (g i))
      rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ)<2)]
      linarith
    · intro l
      change |2*u l-u l| ≤ 1
      rw [show 2*u l-u l = u l by ring]
      exact bound (.inr i) l
    · intro j hne l hactive
      have he : u l = 0 := (disj (.inr i) j hne l).resolve_right hactive
      change |2*u l| + |X j l| ≤ 1
      simpa [he] using bound j l

/-- Choose a largest coordinate minor. Its cardinal vectors lie in the unit ball. -/
private lemma pivots {N : ℕ} (V : Submodule ℝ (Fin N → ℝ)) :
    ∃ A : Finset (Fin N), A.card = Module.finrank ℝ V ∧
      ∀ i ∈ A, ∃ x : V, x.val i = 1 ∧ (∀ l, |x.val l| ≤ 1) ∧
        ∀ j ∈ A, j ≠ i → x.val j = 0 := by
  classical
  let f : Fin N → Module.Dual ℝ V := fun i => (LinearMap.proj i).comp V.subtype
  have hall : Submodule.span ℝ (Set.range f) = ⊤ := by
    apply Submodule.span_eq_top_of_ne_zero
    intro z hz
    by_contra! hn
    apply hz
    ext l
    exact hn (f l) ⟨l, rfl⟩
  obtain ⟨κ,a,ha,hs,hi⟩ := exists_linearIndependent' ℝ f
  rw [hall] at hs
  let e := Module.Basis.mk hi hs.ge
  let := Fintype.ofInjective a ha
  obtain ⟨g,_,hg⟩ := Finset.exists_max_image Finset.univ
    (fun t : κ → Fin N => |e.det (f ∘ t)|) ⟨a,Finset.mem_univ _⟩
  have hpos : 0 < |e.det (f ∘ g)| := by
    refine lt_of_lt_of_le ?_ (hg a (Finset.mem_univ _))
    exact abs_pos.mpr ((e.is_basis_iff_det).mp ⟨hi,hs⟩).ne_zero
  obtain ⟨hli,hsp⟩ := e.is_basis_iff_det.mpr (isUnit_iff_ne_zero.mpr (abs_pos.mp hpos))
  let b := Module.Basis.mk hli hsp.ge
  have ginj : Function.Injective g := fun i j h => hli.injective (congrArg f h)
  refine ⟨Finset.univ.image g, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ ginj, Finset.card_univ,
        (Module.evalEquiv ℝ V).finrank_eq, Module.finrank_eq_card_basis b.dualBasis]
  intro i hmem
  obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hmem
  let x := (Module.evalEquiv ℝ V).symm (b.coord k)
  have hx (l : Fin N) : x.val l = b.coord k (f l) :=
    Module.apply_evalEquiv_symm_apply ℝ V (f l) (b.coord k)
  refine ⟨x, (hx _).trans (Module.Basis.mk_coord_apply_eq k), ?_, ?_⟩
  · intro l
    rw [hx, ← mul_le_mul_iff_right₀ hpos, mul_one, ← abs_mul]
    have heq := DFunLike.congr_fun (e.det_smul_mk_coord_eq_det_update hli hsp.ge k) (f l)
    change e.det (f ∘ g) * b.coord k (f l) = e.det (Function.update (f ∘ g) k (f l)) at heq
    rw [heq, ← Function.comp_update]
    exact hg _ (Finset.mem_univ _)
  · intro j hj hne
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hj
    rw [hx]
    exact Module.Basis.mk_coord_apply_ne (show u ≠ k from fun h => hne (congrArg g h))

/-- A direct test-vector proof of the high-diagonal count of arXiv:2610.06141,
Lemma 2.2. The complement of the pivot set together with all good indices
determines every vector of V. -/
private lemma good_indices {N : ℕ} (V : Submodule ℝ (Fin N → ℝ))
    (P : (Fin N → ℝ) →L[ℝ] V) (hP : ∀ x : V, P x.val = x) :
    ∃ g : Fin (Module.finrank ℝ V - (N - Module.finrank ℝ V)) ↪ Fin N,
      ∀ j, 2 - ‖P‖ ≤ |(P (Pi.single (g j) (1 : ℝ))).val (g j)| := by
  classical
  obtain ⟨A,ha,hpivot⟩ := pivots V
  let G := Finset.univ.filter fun i : Fin N =>
    2 - ‖P‖ ≤ |(P (Pi.single i (1 : ℝ))).val i|
  let C := Aᶜ ∪ G
  let F : V →ₗ[ℝ] (C → ℝ) :=
    { toFun := fun x j => x.val j.val
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hinj : Function.Injective F := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro z hz
    by_contra hne
    have hex : ∃ i, z.val i ≠ 0 := by
      by_contra! h
      apply hne
      ext i
      exact h i
    obtain ⟨k,hk⟩ := hex
    obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun j => |z.val j|)
      ⟨k, Finset.mem_univ _⟩
    have hpos : 0 < |z.val i| := lt_of_lt_of_le (abs_pos.mpr hk) (hi k (Finset.mem_univ _))
    have hzero (j) (hj : j ∈ C) : z.val j = 0 := congrFun hz ⟨j,hj⟩
    have hout : i ∉ C := fun h => abs_pos.mp hpos (hzero i h)
    have hia : i ∈ A := by
      by_contra h
      exact hout (Finset.mem_union_left _ (Finset.mem_compl.mpr h))
    obtain ⟨x,hxi,hx,hxj⟩ := hpivot i hia
    let y : V := (z.val i)⁻¹ • z
    have hyi : y.val i = 1 := inv_mul_cancel₀ (abs_pos.mp hpos)
    have hy (j) : |y.val j| ≤ 1 := by
      change |(z.val i)⁻¹ * z.val j| ≤ 1
      rw [abs_mul, abs_inv, inv_mul_le_iff₀ hpos, mul_one]
      exact hi j (Finset.mem_univ _)
    let u : Fin N → ℝ := Pi.single i (1 : ℝ)
    have hu : ‖x.val + y.val - u‖ ≤ 1 := by
      rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro l
      rw [Real.norm_eq_abs, Pi.sub_apply, Pi.add_apply]
      by_cases he : l = i
      · subst l
        simp [u,hxi,hyi]
      have hul : u l = 0 := by simp [u,he]
      rw [hul, sub_zero]
      by_cases hl : l ∈ A
      · rw [hxj l hl he, zero_add]
        exact hy l
      · have hyl : y.val l = 0 := by
          change (z.val i)⁻¹ * z.val l = 0
          rw [hzero l (Finset.mem_union_left _ (Finset.mem_compl.mpr hl)), mul_zero]
        rw [hyl, add_zero]
        exact hx l
    have hb := (P.le_opNorm _).trans
      (mul_le_of_le_one_right (norm_nonneg P) hu)
    rw [map_sub,map_add,hP,hP] at hb
    have hdiag : x.val i + y.val i - (P u).val i ≤ ‖P‖ := by
      refine (le_abs_self _).trans ?_
      rw [← Real.norm_eq_abs]
      exact (norm_le_pi_norm (x + y - P u).val i).trans hb
    apply hout
    apply Finset.mem_union_right
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    change 2 - ‖P‖ ≤ |(P u).val i|
    linarith [le_abs_self ((P u).val i)]
  have hdim : Module.finrank ℝ V ≤ C.card := by
    simpa using LinearMap.finrank_le_finrank_of_injective hinj
  have hcard := Finset.card_union_le Aᶜ G
  change C.card ≤ _ at hcard
  rw [Finset.card_compl, ha, Fintype.card_fin] at hcard
  obtain ⟨e⟩ : Nonempty (Fin (Module.finrank ℝ V - (N - Module.finrank ℝ V)) ↪ G) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin, Fintype.card_coe]; omega)
  exact ⟨e.trans (Function.Embedding.subtype _), fun j => (Finset.mem_filter.mp (e j).property).2⟩

private lemma lift_packing (h1 : H1) {N r s : ℕ} (V : Submodule ℝ (Fin N → ℝ))
    (hr : r ≤ 3) (hs : r+s = Module.finrank ℝ V) (hN : N ≤ s+6)
    (g : Fin s ↪ Fin N) :
    ∃ v : Fin r → V, (∀ i, ‖v i‖ = 1) ∧
      (∀ i j, i ≠ j → ∀ l, |(v i).val l| + |(v j).val l| ≤ 3/2) ∧
      ∀ i j, (v i).val (g j) = 0 := by
  classical
  let F : V →ₗ[ℝ] (Fin s → ℝ) :=
    { toFun := fun x j => x.val (g j)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  let A := V.subtype.comp F.ker.subtype
  let W := LinearMap.range A
  have hd : r ≤ Module.finrank ℝ W := by
    have h := (LinearEquiv.ofInjective A
      (V.subtype_injective.comp F.ker.subtype_injective)).finrank_eq
    change Module.finrank ℝ F.ker = Module.finrank ℝ W at h
    have hk := F.finrank_range_add_finrank_ker
    have he : Module.finrank ℝ F.range ≤ s := by
      simpa using F.range.finrank_le
    omega
  let B := (Finset.univ.image g)ᶜ
  have hb : B.card ≤ 6 := by
    unfold B
    rw [Finset.card_compl, Finset.card_image_of_injective _ g.injective]
    simp only [Finset.card_fin, Fintype.card_fin]
    omega
  have hw (w : W) (j : Fin s) : w.val (g j) = 0 := by
    obtain ⟨x,hx⟩ := w.property
    rw [← hx]
    exact congrFun (LinearMap.mem_ker.mp x.property) j
  have hsupp (w : W) (l : Fin N) (hl : l ∉ B) : w.val l = 0 := by
    simp only [B, Finset.mem_compl, not_not] at hl
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hl
    exact hw w j
  obtain ⟨v,hv,hp⟩ := h1 N r W hr hd B hb hsupp
  have hWV : W ≤ V := by
    rintro _ ⟨y,rfl⟩
    exact y.val.property
  exact ⟨fun i => ⟨(v i).val, hWV (v i).property⟩, hv, hp, fun i => hw (v i)⟩

private lemma assemble (h1 : H1) {N : ℕ} (V : Submodule ℝ (Fin N → ℝ))
    (hV : V ≠ ⊥) (hc : Module.finrank ℝ V + 3 = N)
    (P : (Fin N → ℝ) →L[ℝ] V) (hP : ∀ x : V, P x.val = x) (hl : ‖P‖ < 4/3) :
    distanceToSupSpace V ≤ ‖P‖ / (4 - 3 * ‖P‖) := by
  classical
  let d := Module.finrank ℝ V
  let r := min 3 d
  let s := d - 3
  have h := good_indices V P hP
  rw [show N - Module.finrank ℝ V = 3 by omega] at h
  obtain ⟨g,hg⟩ := h
  obtain ⟨v,hv,hp,hz⟩ := lift_packing (r := r) h1 V (min_le_left _ _) (by omega)
    (by omega) g
  obtain ⟨X,hx,hd,ht⟩ := cut_columns V v hv hp g hz P hP hg
  let e : Fin d ≃ Fin r ⊕ Fin s := Fintype.equivOfCardEq (by simp; omega)
  apply mixed V hV P hl (fun i => X (e i)) (fun i => hx (e i))
    (fun i j hij => hd (e i) (e j) (e.injective.ne hij))
  intro i
  obtain ⟨w,b,hb,hw,err,rest⟩ := ht (e i)
  exact ⟨w,b,hb,hw,err,fun j hij => rest (e j) (e.injective.ne hij)⟩

-- The passage to the infimum follows the same source as above.
theorem main : H1 → H2 → OMA.R_arxiv_2610_06141_R1.H2 := by
  intro h1 h2 N V hV hc
  by_cases hcod : Module.finrank ℝ V + 3 = N
  swap
  · exact h2 N V hV (by omega)
  dsimp only
  intro hlam
  set lam := OMA.S_arxiv_2610_06141.projectionConstant V
  set D := OMA.S_arxiv_2610_06141.distanceToSupSpace V
  have hlam_ge : 1 ≤ lam := one_le_projectionConstant hV
  have hden_pos : 0 < 4 - 3 * lam := by linarith
  by_contra hlt
  push Not at hlt
  have hD_pos : 0 < D := by
    have hfrac_pos : 0 < lam / (4 - 3 * lam) := div_pos (by linarith) hden_pos
    linarith
  have h13D_pos : 0 < 1 + 3 * D := by linarith
  have hlam_lt : lam < 4 * D / (1 + 3 * D) := by
    rw [lt_div_iff₀ h13D_pos]
    have hmul : lam < D * (4 - 3 * lam) := (div_lt_iff₀ hden_pos).mp hlt
    linarith
  have hbound_lt : 4 * D / (1 + 3 * D) < 4 / 3 := by
    rw [div_lt_div_iff₀ h13D_pos (by norm_num : (0 : ℝ) < 3)]
    linarith
  let r₀ : ℝ := (lam + 4 * D / (1 + 3 * D)) / 2
  have hr₀_gt : lam < r₀ := by simp only [r₀]; linarith
  have hr₀_lt : r₀ < 4 * D / (1 + 3 * D) := by simp only [r₀]; linarith
  obtain ⟨r, ⟨P, hP, rfl⟩, hPr⟩ :=
    exists_lt_of_csInf_lt (projection_set_nonempty V) hr₀_gt
  have hP_lt43 : ‖P‖ < 4 / 3 := by linarith
  have hD_le : D ≤ ‖P‖ / (4 - 3 * ‖P‖) :=
    assemble h1 V hV hcod P hP hP_lt43
  have hP_den_pos : 0 < 4 - 3 * ‖P‖ := by linarith
  have hP_lt : ‖P‖ < 4 * D / (1 + 3 * D) := by linarith
  have hmul1 : ‖P‖ * (1 + 3 * D) < 4 * D := (lt_div_iff₀ h13D_pos).mp hP_lt
  have hfrac_lt : ‖P‖ / (4 - 3 * ‖P‖) < D := by
    rw [div_lt_iff₀ hP_den_pos]
    linarith
  linarith


end OMA.R_arxiv_2610_06141_R1_H2_R1
