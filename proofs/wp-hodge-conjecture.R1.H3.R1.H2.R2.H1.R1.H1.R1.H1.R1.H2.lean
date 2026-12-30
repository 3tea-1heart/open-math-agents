import OMAReductions.R_wp_hodge_conjecture_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Analysis.Calculus.Deriv.Inv

open OMA.S_wp_hodge_conjecture
open scoped BigOperators

namespace OMA.P_hodge_segre_H2

private lemma sum_mul_star_ne_zero {m : ℕ} {z : Fin (m + 1) → ℂ} (hz : z ≠ 0) :
    (∑ j : Fin (m + 1), z j * star (z j)) ≠ 0 := by
  have hne : ∃ j₀, z j₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact hz (funext h)
  rcases hne with ⟨j₀, hj₀⟩
  intro hsum
  have hre : (∑ j : Fin (m + 1), z j * star (z j)).re = 0 := by
    rw [hsum]; simp
  rw [Complex.re_sum] at hre
  have hterm : ∀ j, (z j * star (z j)).re = Complex.normSq (z j) := fun j => by
    simp [Complex.mul_conj, Complex.ofReal_re]
  simp_rw [hterm] at hre
  have hpos : 0 < ∑ j : Fin (m + 1), Complex.normSq (z j) :=
    Finset.sum_pos' (fun j _ => Complex.normSq_nonneg (z j))
      ⟨j₀, Finset.mem_univ j₀, Complex.normSq_pos.mpr hj₀⟩
  linarith

private lemma sum_diag_projPt {m : ℕ} {z : Fin (m + 1) → ℂ} (hz : z ≠ 0) :
    (∑ j : Fin (m + 1), projPt z (j, j)) = 1 := by
  simp only [projPt, ← Finset.sum_div]
  exact div_self (sum_mul_star_ne_zero hz)

private lemma projPt_smul {m : ℕ} {c : ℂ} (hc : c ≠ 0) (z : Fin (m + 1) → ℂ) :
    projPt (c • z) = projPt z := by
  funext ij
  simp only [projPt, Pi.smul_apply, smul_eq_mul, star_mul']
  have hcs : c * star c ≠ 0 := mul_ne_zero hc (star_ne_zero.mpr hc)
  have hnum : c * z ij.1 * (star c * star (z ij.2)) = (c * star c) * (z ij.1 * star (z ij.2)) := by
    ring
  have hden : (∑ j, c * z j * (star c * star (z j))) = (c * star c) * (∑ j, z j * star (z j)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hnum, hden, mul_div_mul_left _ _ hcs]

private lemma projPt_segre {n N r : ℕ} (e : Fin (n + 1) × Fin (r + 1) ≃ Fin (N + 1))
    (u : Fin (n + 1) → ℂ) (v : Fin (r + 1) → ℂ) :
    let w : Fin (N + 1) → ℂ := fun a => u (e.symm a).1 * v (e.symm a).2
    ∀ i j k l, projPt w (e (i, j), e (k, l)) = projPt u (i, k) * projPt v (j, l) := by
  intro w i j k l
  simp only [projPt, w, Equiv.symm_apply_apply]
  have hden : (∑ a : Fin (N + 1),
      u (e.symm a).1 * v (e.symm a).2 * star (u (e.symm a).1 * v (e.symm a).2)) =
      (∑ a : Fin (n + 1), u a * star (u a)) * (∑ b : Fin (r + 1), v b * star (v b)) := by
    rw [← Equiv.sum_comp e]
    simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [star_mul']
    ring
  rw [hden, div_mul_div_comm]
  congr 1
  simp only [star_mul']
  ring

private lemma projPt_continuousOn {m : ℕ} :
    ContinuousOn (projPt (n := m)) {z : Fin (m + 1) → ℂ | z ≠ 0} := by
  refine continuousOn_pi.mpr fun ij => ?_
  refine ContinuousOn.div ?_ ?_ (fun z hz => sum_mul_star_ne_zero hz)
  · exact ((continuous_apply ij.1).mul (continuous_star.comp (continuous_apply ij.2))).continuousOn
  · exact (continuous_finsetSum _ fun j _ =>
      (continuous_apply j).mul (continuous_star.comp (continuous_apply j))).continuousOn

private lemma differentiableAt_div_complex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℂ} {x : E} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (hg0 : g x ≠ 0) : DifferentiableAt ℝ (fun y => f y / g y) x := by
  have hinv : DifferentiableAt ℝ (fun y => (g y)⁻¹) x :=
    ((differentiableAt_inv (𝕜 := ℂ) hg0).restrictScalars ℝ).comp x hg
  simpa only [div_eq_mul_inv] using hf.fun_mul hinv

private lemma projPt_differentiableAt {m : ℕ} {z : Fin (m + 1) → ℂ} (hz : z ≠ 0) :
    DifferentiableAt ℝ (projPt (n := m)) z := by
  rw [differentiableAt_pi]
  intro ij
  refine differentiableAt_div_complex ?_ ?_ (sum_mul_star_ne_zero hz)
  · exact ((differentiableAt_apply ij.1 z).mul
      ((Complex.conjCLE.differentiableAt).comp z (differentiableAt_apply ij.2 z)))
  · exact DifferentiableAt.fun_sum fun j _ =>
      (differentiableAt_apply j z).mul
        ((Complex.conjCLE.differentiableAt).comp z (differentiableAt_apply j z))

private lemma isConnected_compl_zero (r : ℕ) :
    IsConnected {v : Fin (r + 1) → ℂ | v ≠ 0} := by
  let v₀ : Fin (r + 1) → ℂ := fun _ => 1
  have hv₀ : v₀ ∈ {v : Fin (r + 1) → ℂ | v ≠ 0} := fun h => by
    have := congrFun h 0
    simp [v₀] at this
  have hpc : IsPathConnected {v : Fin (r + 1) → ℂ | v ≠ 0} := by
    refine ⟨v₀, hv₀, fun w hw => ?_⟩
    by_cases hprop : ∃ c : ℂ, w = c • v₀
    · rcases hprop with ⟨c, rfl⟩
      have hc : c ≠ 0 := by
        intro h0
        apply hw
        simp [h0]
      refine ⟨{
        toFun := fun t => Complex.exp (((t : ℝ) : ℂ) * Complex.log c) • v₀
        continuous_toFun := by
          fun_prop
        source' := by simp
        target' := by simp [Complex.exp_log hc]
      }, fun t => ?_⟩
      change Complex.exp (((t : ℝ) : ℂ) * Complex.log c) • v₀ ≠ 0
      intro h0
      have := congrFun h0 0
      simp [v₀, Complex.exp_ne_zero] at this
    · push Not at hprop
      refine ⟨{
        toFun := fun t => ((1 - (t : ℝ) : ℝ) : ℂ) • v₀ + ((t : ℝ) : ℂ) • w
        continuous_toFun := by
          fun_prop
        source' := by simp
        target' := by simp
      }, fun t => ?_⟩
      change ((1 - (t : ℝ) : ℝ) : ℂ) • v₀ + ((t : ℝ) : ℂ) • w ≠ 0
      intro h0
      by_cases ht : (t : ℝ) = 0
      · simp [ht] at h0
        exact hv₀ h0
      · have htc : ((t : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
        have hw' : w = (-(1 - (t : ℝ) : ℝ) / (t : ℝ) : ℂ) • v₀ := by
          funext j
          have hj := congrFun h0 j
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj ⊢
          have : ((t : ℝ) : ℂ) * w j = -(((1 - (t : ℝ) : ℝ) : ℂ) * v₀ j) := eq_neg_of_add_eq_zero_right hj
          calc w j = ((t : ℝ) : ℂ)⁻¹ * (((t : ℝ) : ℂ) * w j) := by
                rw [inv_mul_cancel_left₀ htc]
            _ = ((t : ℝ) : ℂ)⁻¹ * -(((1 - (t : ℝ) : ℝ) : ℂ) * v₀ j) := by rw [this]
            _ = (-(1 - (t : ℝ) : ℝ) / (t : ℝ) : ℂ) * v₀ j := by ring
        exact hprop (-(1 - (t : ℝ) : ℝ) / (t : ℝ) : ℂ) hw'
  exact hpc.isConnected

private lemma segre_projAlg {n N r : ℕ} {X : Set (HSpace n)} (hX : ProjAlg n X)
    (e : Fin (n + 1) × Fin (r + 1) ≃ Fin (N + 1)) {Y : Set (HSpace N)}
    (hY : ∀ y, y ∈ Y ↔ ∃ x ∈ X, ∃ v : Fin (r + 1) → ℂ, v ≠ 0 ∧
      ∀ i j k l, y (e (i, j), e (k, l)) = x (i, k) * projPt v (j, l)) :
    ProjAlg N Y := by
  rcases hX with ⟨eqs, heqs_hom, hX_eq⟩
  let minors : Set (MvPolynomial (Fin (N + 1)) ℂ) :=
    { f | ∃ (i₁ i₂ : Fin (n + 1)) (j₁ j₂ : Fin (r + 1)),
        f = MvPolynomial.X (e (i₁, j₁)) * MvPolynomial.X (e (i₂, j₂)) -
            MvPolynomial.X (e (i₁, j₂)) * MvPolynomial.X (e (i₂, j₁)) }
  let lifted : Set (MvPolynomial (Fin (N + 1)) ℂ) :=
    { f | ∃ g ∈ eqs, ∃ j : Fin (r + 1), f = MvPolynomial.rename (fun i => e (i, j)) g }
  refine ⟨minors ∪ lifted, ?_, ?_⟩
  · intro f hf
    rcases hf with ⟨i₁, i₂, j₁, j₂, rfl⟩ | ⟨g, hg, j, rfl⟩
    · refine ⟨2, ?_⟩
      exact ((MvPolynomial.isHomogeneous_X ℂ (e (i₁, j₁))).mul
        (MvPolynomial.isHomogeneous_X ℂ (e (i₂, j₂)))).sub
        ((MvPolynomial.isHomogeneous_X ℂ (e (i₁, j₂))).mul
        (MvPolynomial.isHomogeneous_X ℂ (e (i₂, j₁))))
    · rcases heqs_hom g hg with ⟨deg, hdeg⟩
      refine ⟨deg, ?_⟩
      rw [MvPolynomial.as_sum g, map_sum]
      refine MvPolynomial.IsHomogeneous.sum _ _ _ fun d hd => ?_
      rw [MvPolynomial.rename_monomial]
      have hwd : (Finsupp.weight 1) d = deg := hdeg (MvPolynomial.mem_support_iff.mp hd)
      intro s hs
      rw [MvPolynomial.coeff_monomial] at hs
      split_ifs at hs with heq
      · subst heq
        rw [Finsupp.weight_apply, Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by simp)]
        simpa [Finsupp.weight_apply] using hwd
      · exact absurd rfl hs
  · intro y
    constructor
    · intro hy
      rcases (hY y).mp hy with ⟨x, hx, v, hv, hxy⟩
      rcases (hX_eq x).mp hx with ⟨u, hu, hux, hu_eq⟩
      let w : Fin (N + 1) → ℂ := fun a => u (e.symm a).1 * v (e.symm a).2
      have hw : w ≠ 0 := by
        have hu' : ∃ i₀, u i₀ ≠ 0 := by
          by_contra h; push Not at h; exact hu (funext h)
        have hv' : ∃ j₀, v j₀ ≠ 0 := by
          by_contra h; push Not at h; exact hv (funext h)
        rcases hu' with ⟨i₀, hi₀⟩
        rcases hv' with ⟨j₀, hj₀⟩
        intro h0
        have := congrFun h0 (e (i₀, j₀))
        simp [w] at this
        rcases this with h1 | h2
        · exact hi₀ h1
        · exact hj₀ h2
      refine ⟨w, hw, ?_, ?_⟩
      · funext ⟨a, b⟩
        have ha : a = e (e.symm a) := (e.apply_symm_apply a).symm
        have hb : b = e (e.symm b) := (e.apply_symm_apply b).symm
        rw [ha, hb]
        rw [projPt_segre e u v (e.symm a).1 (e.symm a).2 (e.symm b).1 (e.symm b).2]
        rw [hux, hxy]
      · intro f hf
        rcases hf with ⟨i₁, i₂, j₁, j₂, rfl⟩ | ⟨g, hg, j, rfl⟩
        · simp [w]
          ring
        · rw [MvPolynomial.eval_rename]
          rcases heqs_hom g hg with ⟨deg, hdeg⟩
          have hcomp : w ∘ (fun i => e (i, j)) = v j • u := by
            funext i
            simp [w, mul_comm]
          rw [hcomp]
          have heval : MvPolynomial.eval (v j • u) g = (v j) ^ deg * MvPolynomial.eval u g := by
            rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
            refine Finset.sum_congr rfl fun d hd => ?_
            have hwd : (Finsupp.weight 1) d = deg := hdeg (MvPolynomial.mem_support_iff.mp hd)
            simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib]
            have hpow : (∏ i : Fin (n + 1), v j ^ d i) = v j ^ deg := by
              rw [Finset.prod_pow_eq_pow_sum]
              congr 1
              rw [← hwd, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]
              simp
            rw [hpow]
            ring
          rw [heval, hu_eq g hg, mul_zero]
    · rintro ⟨w, hw, rfl, hw_eq⟩
      have hw' : ∃ a₀, w a₀ ≠ 0 := by
        by_contra h; push Not at h; exact hw (funext h)
      rcases hw' with ⟨a₀, ha₀⟩
      let i₀ := (e.symm a₀).1
      let j₀ := (e.symm a₀).2
      have h00 : w (e (i₀, j₀)) ≠ 0 := by
        simpa [i₀, j₀] using ha₀
      let u : Fin (n + 1) → ℂ := fun i => w (e (i, j₀))
      let v : Fin (r + 1) → ℂ := fun j => w (e (i₀, j)) / w (e (i₀, j₀))
      have hu : u ≠ 0 := by
        intro h
        exact h00 (congrFun h i₀)
      have hv : v ≠ 0 := by
        intro h
        have := congrFun h j₀
        simp [v, div_self h00] at this
      have hw_fac : ∀ a, w a = u (e.symm a).1 * v (e.symm a).2 := by
        intro a
        have hm := hw_eq _ (Or.inl ⟨(e.symm a).1, i₀, (e.symm a).2, j₀, rfl⟩)
        simp only [map_sub, map_mul, MvPolynomial.eval_X] at hm
        rw [show ((e.symm a).1, (e.symm a).2) = e.symm a from rfl, e.apply_symm_apply] at hm
        have hmul : w a * w (e (i₀, j₀)) = w (e ((e.symm a).1, j₀)) * w (e (i₀, (e.symm a).2)) :=
          sub_eq_zero.mp hm
        simp only [u, v]
        rw [mul_div_assoc', ← hmul, mul_div_cancel_right₀ _ h00]
      have hx : projPt u ∈ X := by
        rw [hX_eq]
        refine ⟨u, hu, rfl, fun g hg => ?_⟩
        have hlg := hw_eq _ (Or.inr ⟨g, hg, j₀, rfl⟩)
        rw [MvPolynomial.eval_rename] at hlg
        exact hlg
      rw [hY]
      refine ⟨projPt u, hx, v, hv, fun i j k l => ?_⟩
      have hw_eq_fun : w = fun a => u (e.symm a).1 * v (e.symm a).2 := funext hw_fac
      rw [hw_eq_fun]
      exact projPt_segre e u v i j k l

private lemma segre_isConnected {n N r : ℕ} {X : Set (HSpace n)} (hX : IsConnected X)
    (e : Fin (n + 1) × Fin (r + 1) ≃ Fin (N + 1)) {Y : Set (HSpace N)}
    (hY : ∀ y, y ∈ Y ↔ ∃ x ∈ X, ∃ v : Fin (r + 1) → ℂ, v ≠ 0 ∧
      ∀ i j k l, y (e (i, j), e (k, l)) = x (i, k) * projPt v (j, l)) :
    IsConnected Y := by
  let P : Set (HSpace r) := projPt '' {v : Fin (r + 1) → ℂ | v ≠ 0}
  have hP : IsConnected P :=
    (isConnected_compl_zero r).image projPt projPt_continuousOn
  let segreMap : HSpace n × HSpace r → HSpace N :=
    fun xp ab => xp.1 ((e.symm ab.1).1, (e.symm ab.2).1) * xp.2 ((e.symm ab.1).2, (e.symm ab.2).2)
  have hcont : Continuous segreMap := by
    refine continuous_pi fun ab => ?_
    exact ((continuous_apply _).comp continuous_fst).mul ((continuous_apply _).comp continuous_snd)
  have himg : segreMap '' (X ×ˢ P) = Y := by
    ext y
    constructor
    · rintro ⟨⟨x, p⟩, ⟨hx, ⟨v, hv, rfl⟩⟩, rfl⟩
      rw [hY]
      refine ⟨x, hx, v, hv, fun i j k l => ?_⟩
      simp [segreMap]
    · intro hy
      rcases (hY y).mp hy with ⟨x, hx, v, hv, hxy⟩
      refine ⟨⟨x, projPt v⟩, ⟨hx, ⟨v, hv, rfl⟩⟩, ?_⟩
      funext ⟨a, b⟩
      have ha : a = e ((e.symm a).1, (e.symm a).2) := (e.apply_symm_apply a).symm
      have hb : b = e ((e.symm b).1, (e.symm b).2) := (e.apply_symm_apply b).symm
      conv_rhs => rw [ha, hb]
      rw [hxy]
  rw [← himg]
  exact (hX.prod hP).image segreMap hcont.continuousOn

private noncomputable def tr1 {n N r : ℕ} (e : Fin (n + 1) × Fin (r + 1) ≃ Fin (N + 1)) :
    HSpace N →L[ℝ] HSpace n :=
  ContinuousLinearMap.pi fun ik =>
    ∑ j : Fin (r + 1), ContinuousLinearMap.proj (R := ℝ) (e (ik.1, j), e (ik.2, j))

private noncomputable def tr2 {n N r : ℕ} (e : Fin (n + 1) × Fin (r + 1) ≃ Fin (N + 1)) :
    HSpace N →L[ℝ] HSpace r :=
  ContinuousLinearMap.pi fun jl =>
    ∑ i : Fin (n + 1), ContinuousLinearMap.proj (R := ℝ) (e (i, jl.1), e (i, jl.2))

private lemma tr1_apply {n N r : ℕ} (e : Fin (n + 1) × Fin (r + 1) ≃ Fin (N + 1))
    (y : HSpace N) (ik : Fin (n + 1) × Fin (n + 1)) :
    tr1 e y ik = ∑ j : Fin (r + 1), y (e (ik.1, j), e (ik.2, j)) := by
  simp [tr1]

private lemma tr2_apply {n N r : ℕ} (e : Fin (n + 1) × Fin (r + 1) ≃ Fin (N + 1))
    (y : HSpace N) (jl : Fin (r + 1) × Fin (r + 1)) :
    tr2 e y jl = ∑ i : Fin (n + 1), y (e (i, jl.1), e (i, jl.2)) := by
  simp [tr2]

private lemma tr1_segre {n N r : ℕ} (e : Fin (n + 1) × Fin (r + 1) ≃ Fin (N + 1))
    {y : HSpace N} {x : HSpace n} {v : Fin (r + 1) → ℂ} (hv : v ≠ 0)
    (hxy : ∀ i j k l, y (e (i, j), e (k, l)) = x (i, k) * projPt v (j, l)) :
    tr1 e y = x := by
  funext ⟨i, k⟩
  rw [tr1_apply]
  simp_rw [hxy]
  rw [← Finset.mul_sum, sum_diag_projPt hv, mul_one]

private lemma tr2_segre {n N r : ℕ} (e : Fin (n + 1) × Fin (r + 1) ≃ Fin (N + 1))
    {y : HSpace N} {u : Fin (n + 1) → ℂ} (hu : u ≠ 0) {v : Fin (r + 1) → ℂ}
    (hxy : ∀ i j k l, y (e (i, j), e (k, l)) = projPt u (i, k) * projPt v (j, l)) :
    tr2 e y = projPt v := by
  funext ⟨j, l⟩
  rw [tr2_apply]
  simp_rw [hxy]
  rw [← Finset.sum_mul, sum_diag_projPt hu, one_mul]

private noncomputable def splitXC (d r : ℕ) : HChartSpace (d + r) →L[ℂ] HChartSpace d :=
  ContinuousLinearMap.pi fun a => ContinuousLinearMap.proj (R := ℂ) (Fin.castAdd r a)

private noncomputable def splitPC (d r : ℕ) : HChartSpace (d + r) →L[ℂ] HChartSpace r :=
  ContinuousLinearMap.pi fun b => ContinuousLinearMap.proj (R := ℂ) (Fin.natAdd d b)

private noncomputable def splitXR (d r : ℕ) : HChartSpace (d + r) →L[ℝ] HChartSpace d :=
  (splitXC d r).restrictScalars ℝ

private noncomputable def splitPR (d r : ℕ) : HChartSpace (d + r) →L[ℝ] HChartSpace r :=
  (splitPC d r).restrictScalars ℝ

private lemma split_eq_zero {d r : ℕ} {v : HChartSpace (d + r)}
    (hx : splitXR d r v = 0) (hp : splitPR d r v = 0) : v = 0 := by
  funext k
  refine Fin.addCases ?_ ?_ k
  · intro a
    have := congrFun hx a
    simpa [splitXR, splitXC] using this
  · intro b
    have := congrFun hp b
    simpa [splitPR, splitPC] using this

end OMA.P_hodge_segre_H2

open OMA.P_hodge_segre_H2 in
theorem OMA.solution : OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.H2 := by
  intro n N d r X hX e Y hY
  refine ⟨segre_projAlg hX.1 e hY, segre_isConnected hX.2.1 e hY, ?_⟩
  intro y₀ hy₀
  rcases (hY y₀).mp hy₀ with ⟨x₀, hx₀, v₀, hv₀, hy₀_eq⟩
  rcases hX.2.2 x₀ hx₀ with
    ⟨U_X, V_X, g_X, h_X, hHolX, hVX_open, hx₀_VX, hUX_img, hhX_cont, hhX_inv, hUX_inj⟩
  have hv₀' : ∃ j₀, v₀ j₀ ≠ 0 := by
    by_contra h; push Not at h; exact hv₀ (funext h)
  rcases hv₀' with ⟨j₀, hj₀⟩
  let g_P : HChartSpace r → (Fin (r + 1) → ℂ) := fun w => j₀.insertNth 1 w
  let h_P : HSpace r → HChartSpace r := fun p m => p (j₀.succAbove m, j₀) / p (j₀, j₀)
  let V_P : Set (HSpace r) := {p | p (j₀, j₀) ≠ 0}
  have hgP_j0 : ∀ w, g_P w j₀ = 1 := fun w => by simp [g_P]
  have hgP_ne : ∀ w, g_P w ≠ 0 := fun w h => by
    have := congrFun h j₀
    rw [hgP_j0] at this
    exact one_ne_zero this
  have hgP_diff : Differentiable ℂ g_P := by
    rw [differentiable_pi]
    intro j
    refine Fin.succAboveCases j₀ ?_ ?_ j
    · simp only [g_P, Fin.insertNth_apply_same]
      exact differentiable_const 1
    · intro m
      simp only [g_P, Fin.insertNth_apply_succAbove]
      exact differentiable_apply m
  have hhP_inv : ∀ w, h_P (projPt (g_P w)) = w := by
    intro w
    funext m
    have hden : (∑ j, g_P w j * star (g_P w j)) ≠ 0 := sum_mul_star_ne_zero (hgP_ne w)
    simp only [h_P, projPt, hgP_j0, star_one, mul_one, g_P, Fin.insertNth_apply_succAbove]
    rw [div_div_div_cancel_right₀ hden, div_one]
  have hhP_diffAt : ∀ p ∈ V_P, DifferentiableAt ℝ h_P p := by
    intro p hp
    rw [differentiableAt_pi]
    intro m
    exact differentiableAt_div_complex
      (differentiableAt_apply (j₀.succAbove m, j₀) p)
      (differentiableAt_apply (j₀, j₀) p) hp
  have hhP_cont : ContinuousOn h_P V_P :=
    fun p hp => (hhP_diffAt p hp).continuousAt.continuousWithinAt
  have hVP_open : IsOpen V_P :=
    isOpen_ne.preimage (continuous_apply (j₀, j₀))
  have hgP_in_VP : ∀ w, projPt (g_P w) ∈ V_P := by
    intro w
    change projPt (g_P w) (j₀, j₀) ≠ 0
    simp only [projPt, hgP_j0, star_one, mul_one]
    exact one_div_ne_zero (sum_mul_star_ne_zero (hgP_ne w))
  let U : Set (HChartSpace (d + r)) := splitXR d r ⁻¹' U_X
  let V : Set (HSpace N) := tr1 e ⁻¹' V_X ∩ tr2 e ⁻¹' V_P
  let g : HChartSpace (d + r) → (Fin (N + 1) → ℂ) :=
    fun t a => g_X (splitXC d r t) (e.symm a).1 * g_P (splitPC d r t) (e.symm a).2
  let h : HSpace N → HChartSpace (d + r) :=
    fun y => Fin.append (h_X (tr1 e y)) (h_P (tr2 e y))
  have hU_open : IsOpen U := hHolX.1.preimage (splitXR d r).continuous
  have hg_diff : DifferentiableOn ℂ g U := by
    rw [differentiableOn_pi]
    intro a
    have h1 : DifferentiableOn ℂ (fun t => g_X (splitXC d r t) (e.symm a).1) U := by
      have hcomp : DifferentiableOn ℂ (fun t => g_X (splitXC d r t)) U :=
        hHolX.2.1.comp (splitXC d r).differentiable.differentiableOn (fun t ht => ht)
      exact (differentiableOn_pi.mp hcomp) (e.symm a).1
    have h2 : DifferentiableOn ℂ (fun t => g_P (splitPC d r t) (e.symm a).2) U :=
      ((differentiable_pi.mp (hgP_diff.comp (splitPC d r).differentiable)) (e.symm a).2).differentiableOn
    exact h1.mul h2
  have hg_ne : ∀ t ∈ U, g t ≠ 0 := by
    intro t ht
    have hgx : g_X (splitXC d r t) ≠ 0 := (hHolX.2.2 (splitXR d r t) ht).1
    have hgx' : ∃ i, g_X (splitXC d r t) i ≠ 0 := by
      by_contra h0; push Not at h0; exact hgx (funext h0)
    rcases hgx' with ⟨i, hi⟩
    intro h0
    have := congrFun h0 (e (i, j₀))
    simp [g, hgP_j0] at this
    exact hi this
  have hpg_segre : ∀ t i j k l,
      projPt (g t) (e (i, j), e (k, l)) =
        projPt (g_X (splitXC d r t)) (i, k) * projPt (g_P (splitPC d r t)) (j, l) :=
    fun t => projPt_segre e (g_X (splitXC d r t)) (g_P (splitPC d r t))
  have hpg_Y : ∀ t ∈ U, projPt (g t) ∈ Y := by
    intro t ht
    rw [hY]
    exact ⟨projPt (g_X (splitXC d r t)), (hHolX.2.2 (splitXR d r t) ht).2,
      g_P (splitPC d r t), hgP_ne _, hpg_segre t⟩
  have hHolY : HolLiftInto Y U g := ⟨hU_open, hg_diff, fun t ht => ⟨hg_ne t ht, hpg_Y t ht⟩⟩
  have hV_open : IsOpen V :=
    (hVX_open.preimage (tr1 e).continuous).inter (hVP_open.preimage (tr2 e).continuous)
  have hy₀_V : y₀ ∈ V := by
    refine ⟨?_, ?_⟩
    · change tr1 e y₀ ∈ V_X
      rw [tr1_segre e hv₀ hy₀_eq]
      exact hx₀_VX
    · change tr2 e y₀ ∈ V_P
      rcases hX.1 with ⟨_, _, hX_eq⟩
      rcases (hX_eq x₀).mp hx₀ with ⟨u₀, hu₀, rfl, _⟩
      rw [tr2_segre e hu₀ hy₀_eq]
      change projPt v₀ (j₀, j₀) ≠ 0
      simp only [projPt]
      exact div_ne_zero (mul_ne_zero hj₀ (star_ne_zero.mpr hj₀)) (sum_mul_star_ne_zero hv₀)
  have htr1_pg : ∀ t, tr1 e (projPt (g t)) = projPt (g_X (splitXC d r t)) :=
    fun t => tr1_segre e (hgP_ne _) (hpg_segre t)
  have htr2_pg : ∀ t ∈ U, tr2 e (projPt (g t)) = projPt (g_P (splitPC d r t)) :=
    fun t ht => tr2_segre e (hHolX.2.2 (splitXR d r t) ht).1 (hpg_segre t)
  have himg : (fun t => projPt (g t)) '' U = Y ∩ V := by
    ext y
    constructor
    · rintro ⟨t, ht, rfl⟩
      refine ⟨hpg_Y t ht, ?_, ?_⟩
      · change tr1 e (projPt (g t)) ∈ V_X
        rw [htr1_pg t]
        have hxmem : projPt (g_X (splitXR d r t)) ∈ X ∩ V_X := by
          rw [← hUX_img]
          exact ⟨splitXR d r t, ht, rfl⟩
        exact hxmem.2
      · change tr2 e (projPt (g t)) ∈ V_P
        rw [htr2_pg t ht]
        exact hgP_in_VP _
    · rintro ⟨hy, hyV1, hyV2⟩
      rcases (hY y).mp hy with ⟨x, hx, v, hv, hxy⟩
      have hxV : x ∈ X ∩ V_X := ⟨hx, by rwa [← tr1_segre e hv hxy]⟩
      rw [← hUX_img] at hxV
      rcases hxV with ⟨u, huU, hxu⟩
      have hv_j0 : v j₀ ≠ 0 := by
        rcases hX.1 with ⟨_, _, hX_eq⟩
        rcases (hX_eq x).mp hx with ⟨u', hu', rfl, _⟩
        have htr2 : tr2 e y = projPt v := tr2_segre e hu' hxy
        have hvp : projPt v (j₀, j₀) ≠ 0 := by
          simpa [V_P, htr2] using hyV2
        intro h0
        simp [projPt, h0] at hvp
      let w : HChartSpace r := fun m => v (j₀.succAbove m) / v j₀
      have hgp_eq : g_P w = (v j₀)⁻¹ • v := by
        funext j
        refine Fin.succAboveCases j₀ ?_ ?_ j
        · simp [g_P, inv_mul_cancel₀ hv_j0]
        · intro m
          simp [g_P, w, div_eq_inv_mul]
      have hpgP : projPt (g_P w) = projPt v := by
        rw [hgp_eq, projPt_smul (inv_ne_zero hv_j0)]
      let t : HChartSpace (d + r) := Fin.append u w
      have htX : splitXC d r t = u := by
        funext a
        simp [splitXC, t, Fin.append_left]
      have htP : splitPC d r t = w := by
        funext b
        simp [splitPC, t, Fin.append_right]
      have htU : t ∈ U := by
        change splitXR d r t ∈ U_X
        simpa [splitXR, htX] using huU
      refine ⟨t, htU, ?_⟩
      funext ⟨a, b⟩
      have ha : a = e ((e.symm a).1, (e.symm a).2) := (e.apply_symm_apply a).symm
      have hb : b = e ((e.symm b).1, (e.symm b).2) := (e.apply_symm_apply b).symm
      rw [ha, hb]
      change projPt (g t) (e ((e.symm a).1, (e.symm a).2), e ((e.symm b).1, (e.symm b).2)) = _
      rw [hpg_segre t, htX, htP, hpgP, hxy]
      exact congrArg (· * _) (congrFun hxu _)
  have hh_cont : ContinuousOn h (Y ∩ V) := by
    have htr1_maps : Set.MapsTo (tr1 e) (Y ∩ V) (X ∩ V_X) := by
      rintro y ⟨hy, hyV1, _⟩
      rcases (hY y).mp hy with ⟨x, hx, v, hv, hxy⟩
      rw [tr1_segre e hv hxy]
      exact ⟨hx, by rwa [← tr1_segre e hv hxy]⟩
    have h1 : ContinuousOn (fun y => h_X (tr1 e y)) (Y ∩ V) :=
      hhX_cont.comp (tr1 e).continuous.continuousOn htr1_maps
    have h2 : ContinuousOn (fun y => h_P (tr2 e y)) (Y ∩ V) :=
      hhP_cont.comp (tr2 e).continuous.continuousOn (fun y hy => hy.2.2)
    refine continuousOn_pi.mpr fun k => ?_
    refine Fin.addCases ?_ ?_ k
    · intro a
      simpa [h, Fin.append_left] using (continuousOn_pi.mp h1) a
    · intro b
      simpa [h, Fin.append_right] using (continuousOn_pi.mp h2) b
  have hh_inv : ∀ t ∈ U, h (projPt (g t)) = t := by
    intro t ht
    funext k
    refine Fin.addCases ?_ ?_ k
    · intro a
      simp only [h, Fin.append_left, htr1_pg t]
      change h_X (projPt (g_X (splitXR d r t))) a = t (Fin.castAdd r a)
      rw [hhX_inv (splitXR d r t) ht]
      rfl
    · intro b
      simp only [h, Fin.append_right, htr2_pg t ht, hhP_inv (splitPC d r t)]
      rfl
  have hfderiv_inj : ∀ t ∈ U, Function.Injective (fderiv ℝ (fun s => projPt (g s)) t) := by
    intro t ht
    have hF_diff : DifferentiableAt ℝ (fun s => projPt (g s)) t :=
      (projPt_differentiableAt (hg_ne t ht)).comp t
        ((hg_diff.differentiableAt (hU_open.mem_nhds ht)).restrictScalars ℝ)
    have hX_diff : DifferentiableAt ℝ (fun u => projPt (g_X u)) (splitXR d r t) :=
      (projPt_differentiableAt (hHolX.2.2 (splitXR d r t) ht).1).comp (splitXR d r t)
        ((hHolX.2.1.differentiableAt (hHolX.1.mem_nhds ht)).restrictScalars ℝ)
    have hP_diff : DifferentiableAt ℝ (fun w => projPt (g_P w)) (splitPR d r t) :=
      (projPt_differentiableAt (hgP_ne _)).comp (splitPR d r t)
        (hgP_diff.differentiableAt.restrictScalars ℝ)
    have hL1 : (tr1 e).comp (fderiv ℝ (fun s => projPt (g s)) t) =
        (fderiv ℝ (fun u => projPt (g_X u)) (splitXR d r t)).comp (splitXR d r) := by
      have h1 : HasFDerivAt (fun s => tr1 e (projPt (g s)))
          ((tr1 e).comp (fderiv ℝ (fun s => projPt (g s)) t)) t :=
        (tr1 e).hasFDerivAt.comp t hF_diff.hasFDerivAt
      have h2 : HasFDerivAt (fun s => projPt (g_X (splitXR d r s)))
          ((fderiv ℝ (fun u => projPt (g_X u)) (splitXR d r t)).comp (splitXR d r)) t :=
        hX_diff.hasFDerivAt.comp t (splitXR d r).hasFDerivAt
      have heq : (fun s => tr1 e (projPt (g s))) = (fun s => projPt (g_X (splitXR d r s))) :=
        funext htr1_pg
      rw [heq] at h1
      exact h1.unique h2
    have hL2 : (tr2 e).comp (fderiv ℝ (fun s => projPt (g s)) t) =
        (fderiv ℝ (fun w => projPt (g_P w)) (splitPR d r t)).comp (splitPR d r) := by
      have h1 : HasFDerivAt (fun s => tr2 e (projPt (g s)))
          ((tr2 e).comp (fderiv ℝ (fun s => projPt (g s)) t)) t :=
        (tr2 e).hasFDerivAt.comp t hF_diff.hasFDerivAt
      have h2 : HasFDerivAt (fun s => projPt (g_P (splitPR d r s)))
          ((fderiv ℝ (fun w => projPt (g_P w)) (splitPR d r t)).comp (splitPR d r)) t :=
        hP_diff.hasFDerivAt.comp t (splitPR d r).hasFDerivAt
      have hev : (fun s => tr2 e (projPt (g s))) =ᶠ[nhds t]
          (fun s => projPt (g_P (splitPR d r s))) :=
        Filter.eventually_of_mem (hU_open.mem_nhds ht) htr2_pg
      exact (h1.congr_of_eventuallyEq hev.symm).unique h2
    have hP_inj : Function.Injective (fderiv ℝ (fun w => projPt (g_P w)) (splitPR d r t)) := by
      have hcomp := (hhP_diffAt (projPt (g_P (splitPR d r t))) (hgP_in_VP (splitPR d r t))).hasFDerivAt.comp
        (splitPR d r t) hP_diff.hasFDerivAt
      have hid : (h_P ∘ fun w => projPt (g_P w)) = id := funext hhP_inv
      rw [hid] at hcomp
      have heq := hcomp.unique (hasFDerivAt_id (splitPR d r t))
      intro w₁ w₂ hw
      have h1 := congrArg (fun L : HChartSpace r →L[ℝ] HChartSpace r => L w₁) heq
      have h2 := congrArg (fun L : HChartSpace r →L[ℝ] HChartSpace r => L w₂) heq
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2
      rw [← h1, ← h2, hw]
    intro v₁ v₂ hv
    have hv1 := congrArg (fun L : HChartSpace (d + r) →L[ℝ] HSpace n => L v₁ - L v₂) hL1
    simp only [ContinuousLinearMap.comp_apply, hv, sub_self, ← map_sub] at hv1
    have hvX : splitXR d r (v₁ - v₂) = 0 := by
      have := hUX_inj (splitXR d r t) ht
      apply this
      simpa using hv1.symm
    have hv2 := congrArg (fun L : HChartSpace (d + r) →L[ℝ] HSpace r => L v₁ - L v₂) hL2
    simp only [ContinuousLinearMap.comp_apply, hv, sub_self, ← map_sub] at hv2
    have hvP : splitPR d r (v₁ - v₂) = 0 := by
      apply hP_inj
      simpa using hv2.symm
    exact sub_eq_zero.mp (split_eq_zero hvX hvP)
  exact ⟨U, V, g, h, hHolY, hV_open, hy₀_V, himg, hh_cont, hh_inv, hfderiv_inj⟩
