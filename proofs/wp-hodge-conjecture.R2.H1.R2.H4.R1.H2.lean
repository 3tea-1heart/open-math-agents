import OMAReductions.R_wp_hodge_conjecture_R2_H1_R2_H4_R1
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Topology
import Mathlib.MeasureTheory.Measure.Prod

open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2 Set MeasureTheory Filter
open scoped Topology

/-!
# Avoiding a proper projective subset by a complementary linear space

Credit: @William7743. The pivot-column argument adapts the top-case
proof by @Baseball6438 as ported by @matthewalbert-tech in R2.
The equal-dimension argument uses complex lines and Fubini on the
space of matrices. The projective-scaling lemmas retain their sources
below. The proof applies to all proper closed algebraic subsets, including singular ones.
-/

namespace ProperDrop

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] {U : Set E} {F : E → ℂ}

lemma ray_convex (cu : Convex ℝ U) (a y : E) :
    Convex ℝ {z : ℂ | a + z • (y - a) ∈ U} := by
  intro u hu v hv r s hr hs e
  change a + (r • u + s • v) • (y - a) ∈ U
  have l : a + (r • u + s • v) • (y - a) =
      r • (a + u • (y-a)) + s • (a + v • (y-a)) := by
    rw [add_smul,smul_assoc,smul_assoc,smul_add,smul_add,add_add_add_comm,
      ← add_smul,e,one_smul]
  rw [l]
  exact cu hu hv hr hs e

lemma ray_null (op : IsOpen U) (cu : Convex ℝ U) (hf : DifferentiableOn ℂ F U)
    {a : E} (ha : a ∈ U) (ne : F a ≠ 0) (y : E) :
    ∀ᵐ z : ℂ ∂Measure.addHaar, a + z • (y-a) ∉ {x ∈ U | F x = 0} := by
  let f := fun z : ℂ => a + z • (y-a)
  have df : Differentiable ℂ f := by unfold f; fun_prop
  let S := f ⁻¹' U
  have os : IsOpen S := op.preimage df.continuous
  have dh : DifferentiableOn ℂ (F ∘ f) S := hf.comp df.differentiableOn (fun _ h => h)
  have an : AnalyticOnNhd ℂ (F ∘ f) S := fun z h => dh.analyticAt (os.mem_nhds h)
  obtain left | right := an.eqOn_zero_or_eventually_ne_zero_of_preconnected
    (ray_convex cu a y).isPreconnected
  · have h := left (show (0:ℂ) ∈ S by simpa [S,f] using ha)
    exact (ne (by simpa [f] using h)).elim
  have h : ∀ᵐ z ∂(Measure.addHaar.restrict S), (F ∘ f) z ≠ 0 :=
    ae_restrict_le_codiscreteWithin os.measurableSet right
  filter_upwards [(ae_restrict_iff' os.measurableSet).mp h] with z hz
  exact fun g => hz g.1 g.2

lemma analytic_null [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (op : IsOpen U) (cu : Convex ℝ U) (hf : DifferentiableOn ℂ F U)
    {a : E} (ha : a ∈ U) (ne : F a ≠ 0) :
    Measure.addHaar {x ∈ U | F x = 0} = 0 := by
  let T := {x ∈ U | F x = 0}
  have os : IsOpen {x ∈ U | F x ≠ 0} := by
    refine isOpen_iff_mem_nhds.mpr ?_
    intro x hx
    have c := hf.continuousOn.continuousAt (op.mem_nhds hx.1)
    exact inter_mem (op.mem_nhds hx.1) (c.eventually_ne hx.2)
  have mt : MeasurableSet T := by
    rw [show T = U \ {x ∈ U | F x ≠ 0} by ext x; simp [T]]
    exact op.measurableSet.diff os.measurableSet
  let f := fun v : E × ℂ => a + v.2 • (v.1-a)
  have cf : Continuous f := by unfold f; fun_prop
  have eq : ∀ᵐ z : ℂ ∂Measure.addHaar, ∀ᵐ y : E ∂Measure.addHaar,
      a + z • (y-a) ∉ T :=
    (Measure.ae_ae_comm (p := fun y z => a + z • (y-a) ∉ T)
      (mt.preimage cf.measurable).compl).mp (Eventually.of_forall (ray_null op cu hf ha ne))
  obtain ⟨z,zero,hz⟩ := ((show ∀ᵐ z : ℂ ∂Measure.addHaar, z ≠ 0 from
    by rw [ae_iff]; simp).and eq).exists
  let D := {y : E | a + z • (y-a) ∈ T}
  have nd : Measure.addHaar D = 0 := by simpa [ae_iff,D] using hz
  let g := fun u : E => a + z • (u-a)
  have dg : Differentiable ℝ g := by unfold g; fun_prop
  apply measure_mono_null _ (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero
    Measure.addHaar dg.differentiableOn nd)
  intro y hy
  refine ⟨a + z⁻¹ • (y-a),?_,?_⟩
  · simpa [D,T,smul_inv_smul₀ zero] using hy
  · simp [g,smul_inv_smul₀ zero]

end

section

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/076d4e34604bfb386f38f62706b7ad88852ce350/proofs/wp-hodge-conjecture.R2.H2.lean (via LTS Wiki)
theorem eval_smul {ι : Type*} {p : MvPolynomial ι ℂ} {d : ℕ}
    (hp : p.IsHomogeneous d) (c : ℂ) (z : ι → ℂ) :
    MvPolynomial.eval (c • z) p = c ^ d * MvPolynomial.eval z p := by
  classical
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, ← hp.degree_eq_sum_deg_support he]
  ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/wp-hodge-conjecture.R2.H3.R1.lean
lemma exists_smul_of_projPt_eq {n : ℕ} {z w : Fin (n + 1) → ℂ}
    (hz : z ≠ 0) (hw : w ≠ 0) (hp : projPt z = projPt w) :
    ∃ c : ℂ, c ≠ 0 ∧ z = c • w := by
  obtain ⟨t, ht⟩ : ∃ t : Fin (n + 1), w t ≠ 0 := by
    by_contra h
    push Not at h
    exact hw (funext h)
  have hrel : ∀ i : Fin (n + 1), z i = (z t / w t) * w i := by
    intro i
    have hLw : ∑ l : Fin (n + 1),
        ((if l = i then w t else 0) - (if l = t then w i else 0)) * w l = 0 := by
      simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
      ring
    have hLz : ∑ l : Fin (n + 1),
        ((if l = i then w t else 0) - (if l = t then w i else 0)) * z l = 0 :=
      OMA.R_wp_hodge_conjecture_R2.dot_eq_zero_of_projPt_eq hz hp.symm _ hLw
    simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte] at hLz
    rw [div_mul_eq_mul_div, eq_div_iff ht]
    linear_combination hLz
  have hsmul : z = (z t / w t) • w := funext fun i => by
    rw [Pi.smul_apply, smul_eq_mul, hrel i]
  refine ⟨z t / w t, ?_, hsmul⟩
  intro h0
  apply hz
  rw [hsmul, h0, zero_smul]


lemma smooth_eval {ι : Type} [Fintype ι] (p : MvPolynomial ι ℂ) :
    Differentiable ℂ (fun z : ι → ℂ => MvPolynomial.eval z p) := by
  induction p using MvPolynomial.induction_on with
  | C x => simp only [MvPolynomial.eval_C]; exact differentiable_const _
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul,MvPolynomial.eval_X]
    exact hp.mul (differentiable_apply i)

variable {n d : ℕ} {X T : Set (HSpace n)} {U : Set (HChartSpace d)}
  {g : HChartSpace d → Fin (n+1) → ℂ}

lemma separating_equation (hg : HolLiftInto X U g) (ht : ProjAlg n T)
    {a : HChartSpace d} (ha : a ∈ U) (ne : projPt (g a) ∉ T) :
    ∃ F : HChartSpace d → ℂ, DifferentiableOn ℂ F U ∧ F a ≠ 0 ∧
      ∀ u ∈ U, projPt (g u) ∈ T → F u = 0 := by
  obtain ⟨A,hom,eq⟩ := ht
  obtain ⟨p,hp,np⟩ : ∃ p ∈ A, MvPolynomial.eval (g a) p ≠ 0 := by
    by_contra! h
    exact ne ((eq _).mpr ⟨_,(hg.2.2 _ ha).1,rfl,h⟩)
  refine ⟨(fun z => MvPolynomial.eval z p) ∘ g,
    (smooth_eval p).comp_differentiableOn hg.2.1,np,?_⟩
  intro u hu htu
  obtain ⟨w,nw,ew,z⟩ := (eq _).mp htu
  obtain ⟨t,_,et⟩ := exists_smul_of_projPt_eq (hg.2.2 _ hu).1 nw ew.symm
  obtain ⟨l,hl⟩ := hom p hp
  change MvPolynomial.eval (g u) p = 0
  rw [et,eval_smul hl,z p hp,mul_zero]

lemma convex_patch (hx : SmoothProj n d X) (x : HSpace n) (h : x ∈ X) :
    ∃ (U : Set (HChartSpace d)) (V : Set (HSpace n)) (g : HChartSpace d → Fin (n+1) → ℂ),
      HolLiftInto X U g ∧ Convex ℝ U ∧ IsOpen V ∧ x ∈ V ∧
      (fun u => projPt (g u)) '' U = X ∩ V := by
  obtain ⟨D,W,f,b,hf,ow,xw,im,hb,inv,_⟩ := hx.2.2 x h
  obtain ⟨a,ha,ea⟩ := (show x ∈ (fun u => projPt (f u)) '' D from im.symm ▸ ⟨h,xw⟩)
  change projPt (f a) = x at ea
  obtain ⟨r,pos,sub⟩ := Metric.isOpen_iff.mp hf.1 a ha
  let B := Metric.ball a r
  have cb := continuousOn_iff_continuous_domRestrict.mp hb
  obtain ⟨V,ov,e⟩ := isOpen_induced_iff.mp (Metric.isOpen_ball.preimage cb :
    IsOpen (((X ∩ W).domRestrict b) ⁻¹' B))
  have test (y) (hy : y ∈ X ∩ W) : y ∈ V ↔ b y ∈ B := by
    change (⟨y,hy⟩ : ↥(X ∩ W)) ∈ Subtype.val ⁻¹' V ↔ _
    rw [e]
    rfl
  refine ⟨B,W ∩ V,f,⟨Metric.isOpen_ball,hf.2.1.mono sub,
    fun _ hu => hf.2.2 _ (sub hu)⟩,convex_ball _ _,ow.inter ov,
    ⟨xw,(test x ⟨h,xw⟩).mpr ?_⟩,?_⟩
  · rw [← ea,inv a ha]
    exact Metric.mem_ball_self pos
  · ext y
    constructor
    · rintro ⟨u,hu,rfl⟩
      have m : projPt (f u) ∈ X ∩ W := im ▸ mem_image_of_mem (fun u => projPt (f u)) (sub hu)
      exact ⟨m.1,m.2,(test _ m).mpr (by rwa [inv u (sub hu)])⟩
    · intro hy
      have yw : y ∈ X ∩ W := ⟨hy.1,hy.2.1⟩
      have yb := (test y yw).mp hy.2.2
      rw [← im] at yw
      obtain ⟨u,hu,rfl⟩ := yw
      refine ⟨u,?_,rfl⟩
      exact (inv u hu) ▸ yb

end

section

variable {n d : ℕ} {X T : Set (HSpace n)} {U : Set (HChartSpace d)}
  {g : HChartSpace d → Fin (n+1) → ℂ}

lemma projective_cont {z : Fin (n+1) → ℂ} (hz : z ≠ 0) :
    ContinuousAt projPt z := by
  apply continuousAt_pi.mpr
  intro ij
  exact ((continuous_apply ij.1).mul (continuous_apply ij.2).star).continuousAt.div
    (continuous_finsetSum _ (fun i _ => (continuous_apply i).mul (continuous_apply i).star)).continuousAt
    (normSum_ne_zero' hz)

lemma full_patch (hg : HolLiftInto X U g) (cu : Convex ℝ U) (ht : ProjAlg n T)
    {a : HChartSpace d} (ha : a ∈ U) (ne : projPt (g a) ∉ T) :
    (fun u => projPt (g u)) '' U ⊆ closure (X \ T) := by
  obtain ⟨F,dF,nF,van⟩ := separating_equation hg ht ha ne
  have null := analytic_null hg.1 cu dF ha nF
  rintro _ ⟨u,hu,rfl⟩
  apply mem_closure_iff.mpr
  intro O op hit
  have atU : U ∈ 𝓝 u := hg.1.mem_nhds hu
  have cp : ContinuousAt (fun t => projPt (g t)) u :=
    (projective_cont (hg.2.2 u hu).1).comp (hg.2.1.continuousOn.continuousAt atU)
  have pos := Measure.measure_pos_of_mem_nhds Measure.addHaar
    (inter_mem atU (cp.preimage_mem_nhds (op.mem_nhds hit)))
  by_contra bad
  refine pos.ne' (measure_mono_null ?_ null)
  rintro v ⟨hv,hO⟩
  refine ⟨hv,van v hv ?_⟩
  by_contra nv
  exact bad ⟨_,hO,(hg.2.2 _ hv).2,nv⟩

lemma dense_open_part (hx : SmoothProj n d X) (ht : ProjAlg n T)
    (hn : (X \ T).Nonempty) : X ⊆ closure (X \ T) := by
  let A := closure (X \ T)
  let G := interior (Xᶜ ∪ A)
  have loc (x) (inX : x ∈ X) (mem : x ∈ A) : x ∈ G := by
    obtain ⟨D,V,f,hf,cv,ov,xv,im⟩ := convex_patch hx x inX
    obtain ⟨z,zV,zX,nz⟩ := mem_closure_iff.mp mem V ov xv
    have zIn : z ∈ X ∩ V := ⟨zX,zV⟩
    rw [← im] at zIn
    obtain ⟨a,ha,rfl⟩ := zIn
    have dense := full_patch hf cv ht ha nz
    rw [im] at dense
    refine mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (ov.mem_nhds xv) ?_)
    intro y hy
    by_cases h : y ∈ X
    · exact Or.inr (dense ⟨h,hy⟩)
    · exact Or.inl h
  obtain ⟨y,hy⟩ := hn
  have left : (X ∩ G).Nonempty := ⟨y,hy.1,loc y hy.1 (subset_closure hy)⟩
  have cover : X ⊆ G ∪ Aᶜ := by
    intro z hz
    exact or_iff_not_imp_right.mpr fun h => loc z hz (not_not.mp h)
  intro z hz
  by_contra ne
  obtain ⟨w,hw,wg,wn⟩ := hx.2.1.isPreconnected G Aᶜ isOpen_interior
    isClosed_closure.isOpen_compl cover left ⟨z,hz,ne⟩
  exact wn ((show w ∈ Xᶜ ∪ A from interior_subset wg).resolve_left fun h => h hw)

end

section

variable {n d : ℕ} {X T : Set (HSpace n)} {U : Set (HChartSpace d)}
  {g : HChartSpace d → Fin (n+1) → ℂ}

lemma pullcolumn_null (hg : HolLiftInto X U g) (cu : Convex ℝ U) (ht : ProjAlg n T)
    {a : HChartSpace d} (ha : a ∈ U) (ne : projPt (g a) ∉ T)
    (i : Fin (n+1)) :
    Measure.addHaar {M : Fin d → Fin (n+1) → ℂ |
      (fun j => M j i) ∈ U ∧ projPt (g (fun j => M j i)) ∈ T ∧
      g (fun j => M j i) i ≠ 0} = 0 := by
  let P := fun (M : Fin d → Fin (n+1) → ℂ) (j : Fin d) => M j i
  let c := fun (j : Fin d) (_ : Fin (n+1)) => a j
  have pc : P c ∈ U := ha
  have dp : Differentiable ℂ P := by unfold P; fun_prop
  have cp : Convex ℝ (P ⁻¹' U) := by
    intro u hu v hv r s hr hs e
    exact cu (show P u ∈ U from hu) (show P v ∈ U from hv) hr hs e
  obtain ⟨F,dF,nF,van⟩ := separating_equation hg ht ha ne
  have d := dF.comp dp.differentiableOn (show MapsTo P (P ⁻¹' U) U from fun _ h => h)
  have null := analytic_null (hg.1.preimage dp.continuous) cp d pc nF
  refine measure_mono_null ?_ null
  intro M h
  exact ⟨h.1,van _ h.1 h.2.1⟩

lemma drop_image_null (hg : HolLiftInto X U g) (cu : Convex ℝ U) (ht : ProjAlg n T)
    {a : HChartSpace d} (ha : a ∈ U) (ne : projPt (g a) ∉ T) (i : Fin (n + 1)) :
    Measure.addHaar ((fun (M : Fin d → Fin (n + 1) → ℂ) (j : Fin d) (l : Fin (n + 1)) =>
        if l = i then
          -(∑ b : Fin n, M j (i.succAbove b) * g (fun a : Fin d => M a i) (i.succAbove b)) /
            g (fun a : Fin d => M a i) i
        else M j l) ''
      {M : Fin d → Fin (n + 1) → ℂ | (fun a : Fin d => M a i) ∈ U ∧
        projPt (g (fun a : Fin d => M a i)) ∈ T ∧ g (fun a : Fin d => M a i) i ≠ 0}) = 0 := by
  apply addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero Measure.addHaar _
    (pullcolumn_null hg cu ht ha ne i)
  intro M hM
  apply DifferentiableAt.differentiableWithinAt
  have hp : DifferentiableAt ℝ (fun A : Fin d → Fin (n + 1) → ℂ =>
      (fun a : Fin d => A a i)) M := by fun_prop
  have hlift := ((hg.2.1.restrictScalars ℝ _ hM.1).differentiableAt (hg.1.mem_nhds hM.1)).comp M hp
  have hc (t : Fin (n + 1)) : DifferentiableAt ℝ
      (fun A : Fin d → Fin (n + 1) → ℂ => g (fun a : Fin d => A a i) t) M :=
    differentiableAt_pi.mp hlift t
  apply differentiableAt_pi.mpr
  intro j
  apply differentiableAt_pi.mpr
  intro l
  by_cases h : l = i
  · subst l
    simp only [↓reduceIte, div_eq_mul_inv]
    apply DifferentiableAt.fun_mul _ ((hc i).inv hM.2.2)
    apply DifferentiableAt.neg
    apply DifferentiableAt.fun_sum
    intro b _
    exact DifferentiableAt.mul (by fun_prop) (hc (i.succAbove b))
  · simp only [if_neg h]
    fun_prop

lemma row_at_zero {u : HChartSpace d} (hu : u ∈ U) (htu : projPt (g u) ∈ T)
    (i : Fin (n + 1)) (hi : g u i ≠ 0) (L : Fin d → Fin (n + 1) → ℂ)
    (hL : ∀ j, ∑ l, L j l * g u l = 0) :
    L ∈ (fun (M : Fin d → Fin (n + 1) → ℂ) (j : Fin d) (l : Fin (n + 1)) =>
        if l = i then
          -(∑ b : Fin n, M j (i.succAbove b) * g (fun a : Fin d => M a i) (i.succAbove b)) /
            g (fun a : Fin d => M a i) i
        else M j l) ''
      {M : Fin d → Fin (n + 1) → ℂ | (fun a : Fin d => M a i) ∈ U ∧
        projPt (g (fun a : Fin d => M a i)) ∈ T ∧ g (fun a : Fin d => M a i) i ≠ 0} := by
  let M : Fin d → Fin (n + 1) → ℂ := fun j l =>
    if l = i then u j else L j l
  have hp : (fun a : Fin d => M a i) = u := by
    funext a
    simp [M]
  have hM : ∀ j b, M j (i.succAbove b) = L j (i.succAbove b) := by
    intro j b
    simp [M, Fin.succAbove_ne]
  refine ⟨M, ⟨by rwa [hp],by rwa [hp],by rwa [hp]⟩, ?_⟩
  funext j l
  try dsimp only
  by_cases h : l = i
  · subst l
    rw [if_pos rfl, hp]
    simp only [hM]
    rw [div_eq_iff hi]
    have hs := hL j
    rw [Fin.sum_univ_succAbove _ i] at hs
    linear_combination -hs
  · rw [if_neg h]
    simp [M, h]

end

section

lemma proper_avoids {n d : ℕ} {X Y : Set (HSpace n)}
    (hX : SmoothProj n d X) (hy : Y ⊆ X) (hn : (X \ Y).Nonempty) (hAlg : ProjAlg n Y) :
    ∃ L : Fin d → Fin (n+1) → ℂ, ∀ z : Fin (n+1) → ℂ, z ≠ 0 → projPt z ∈ Y →
      ∃ j, (∑ i, L j i * z i) ≠ 0 := by
  classical
  choose U V g hu cu hv hxV himg using fun x : X => convex_patch hX x x.property
  have dense := dense_open_part hX hAlg hn
  have good (x : X) : ∃ u ∈ U x, projPt (g x u) ∉ Y := by
    obtain ⟨y,hyV,hyX,ny⟩ := mem_closure_iff.mp (dense x.property) _ (hv x) (hxV x)
    have m : y ∈ X ∩ V x := ⟨hyX,hyV⟩
    rw [← himg x] at m
    obtain ⟨u,hu,rfl⟩ := m
    exact ⟨u,hu,ny⟩
  obtain ⟨T, hT, hcov⟩ := TopologicalSpace.isOpen_iUnion_countable V hv
  let bad : Set (Fin d → Fin (n + 1) → ℂ) := ⋃ x ∈ T, ⋃ i : Fin (n + 1),
    (fun (M : Fin d → Fin (n + 1) → ℂ) (j : Fin d) (l : Fin (n + 1)) =>
        if l = i then
          -(∑ b : Fin n, M j (i.succAbove b) * g x (fun a : Fin d => M a i) (i.succAbove b)) /
            g x (fun a : Fin d => M a i) i
        else M j l) ''
      {M : Fin d → Fin (n + 1) → ℂ | (fun a : Fin d => M a i) ∈ U x ∧
        projPt (g x (fun a : Fin d => M a i)) ∈ Y ∧ g x (fun a : Fin d => M a i) i ≠ 0}
  have hbad : Measure.addHaar bad = 0 := by
    apply (measure_biUnion_null_iff hT).mpr
    intro x _
    apply measure_iUnion_null
    intro i
    obtain ⟨a,ha,ne⟩ := good x
    exact drop_image_null (hu x) (cu x) hAlg ha ne i
  have hproper : bad ≠ univ := by
    intro he
    rw [he] at hbad
    exact (NeZero.ne (Measure.addHaar (univ : Set (Fin d → Fin (n + 1) → ℂ)))) hbad
  obtain ⟨L, hL⟩ := Set.nonempty_compl.mpr hproper
  refine ⟨L, ?_⟩
  intro z hz hzY
  have hzX := hy hzY
  by_contra! hzero
  have hall : projPt z ∈ ⋃ x, V x := mem_iUnion.mpr ⟨⟨_, hzX⟩, hxV ⟨_, hzX⟩⟩
  rw [← hcov] at hall
  obtain ⟨x, hx, hvz⟩ := mem_iUnion₂.mp hall
  obtain ⟨u, huu, he⟩ : ∃ u ∈ U x, projPt (g x u) = projPt z := by
    have hz' : projPt z ∈ X ∩ V x := ⟨hzX, hvz⟩
    rw [← himg x] at hz'
    exact hz'
  have hw := ((hu x).2.2 u huu).1
  obtain ⟨i, hi⟩ : ∃ i, g x u i ≠ 0 := by
    by_contra! ha
    exact hw (funext ha)
  apply hL
  exact mem_iUnion₂.mpr ⟨x, hx, mem_iUnion.mpr ⟨i, row_at_zero huu (he.symm ▸ hzY) i hi L
    (fun j => dot_eq_zero_of_projPt_eq hw he.symm (L j) (hzero j))⟩⟩

theorem proper_support : OMA.R_wp_hodge_conjecture_R2_H1_R2_H4_R1.H2 := by
  intro n k X hX T sub hn ht
  exact ⟨ht,proper_avoids hX sub hn ht⟩

end

end ProperDrop

theorem OMA.solution : OMA.R_wp_hodge_conjecture_R2_H1_R2_H4_R1.H2 := by
  exact ProperDrop.proper_support
