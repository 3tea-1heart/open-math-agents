import OMAReductions.R_mo_346737_R2
import Mathlib

/-!
# Detecting symbolic thresholds by single equations

Credit: @PythonProgrammer77.
H1 is a separation theorem for one bounded degree hypersurface,
suggested by Nadel vanishing and Castelnuovo-Mumford regularity.
H2 is the remaining local approximation problem. At a fixed point
and each nearby point, any strict lower test can be matched either
at the first point with a linear degree bound or at the nearby
point with unrestricted degree. Both tests use single equations.
-/

namespace OMA.R_mo_346737_R2_H3_R1
open OMA.S_mo_346737 MvPolynomial Set Filter
open OMA.R_mo_346737_R2 (chart_transfer level_le negative_power)
open scoped ENNReal

def H1 : Prop :=
  ∀ (N n : ℕ) (I : Equations N), ProjectiveIntegral I n →
    (∀ j : Fin N, ∀ x ∈ zeroLocus ℂ (patch I j),
      ∃ U φ, Coordinates (patch I j) x n U φ) →
    ∀ j : Fin N,
    let J := patch I j
    ∀ C : ℕ, ∃ D : ℕ, ∀ m : ℕ, 0 < m → ∀ f : Forms N,
      f.totalDegree ≤ C*m → ∀ s : ℝ, 0 < s → m*s ≤ 1 →
      ∀ x ∈ zeroLocus ℂ J, IntegrableAt n J x (fun _ : Fin 1 => f) s →
        ∃ p : Forms N, p.totalDegree ≤ D ∧ eval x p ≠ 0 ∧ ∀ y ∈ zeroLocus ℂ J, eval y p ≠ 0 →
          IntegrableAt n J y (fun _ : Fin 1 => f) s

def H2 : Prop :=
  ∀ (N n c : ℕ) (I Y : Equations N), 4 ≤ n → c ≤ n →
    ProjectiveIntegral I n → ProjectiveIntegral Y (n - c) → I ≤ Y →
    (∀ j : Fin N, ∀ x ∈ zeroLocus ℂ (patch I j),
      ∃ U φ, Coordinates (patch I j) x n U φ) →
    ∀ j : Fin N,
    let J := patch I j
    let P := patch Y j
    2 ≤ c → ∀ x ∈ zeroLocus ℂ J ∩ zeroLocus ℂ P,
      ∃ C : ℕ, ∃ p : Forms N, eval x p ≠ 0 ∧
      ∀ y ∈ zeroLocus ℂ J ∩ zeroLocus ℂ P, eval y p ≠ 0 →
      ∀ (m : ℕ) (f : Forms N) (s b : ℝ), 0 < m → 0 < s → b < m*s → m*s < ((c:ℝ)-1)/c →
        Symbolic J P (c*m) f → IntegrableAt n J x (fun _ : Fin 1 => f) s →
        ∃ (l : ℕ) (g : Forms N) (t : ℝ), 0 < l ∧ 0 < t ∧ l*t ≤ 1 ∧ Symbolic J P (c*l) g ∧
          (g.totalDegree ≤ C*l ∧ IntegrableAt n J x (fun _ : Fin 1 => g) t ∨
            IntegrableAt n J y (fun _ : Fin 1 => g) t) ∧ b < l*t

section
open MvPolynomial OMA.S_mo_346737 Filter Set
open scoped ENNReal

/-- For fixed degree, a finite prefix imposes all the vanishing conditions. -/
lemma finite_prefix {N : ℕ} (D : ℕ) (u : ℕ → Coord N) :
    ∃ k : ℕ, ∀ p : Forms N, p.totalDegree ≤ D →
      (∀ i ≤ k, (eval ∘ u) i p = 0) → ∀ j, (eval ∘ u) j p = 0 := by
  let V := restrictTotalDegree (Fin N) ℂ D
  let e : ℕ → V →ₗ[ℂ] ℂ := fun i => ((aeval (u i) :
    Forms N →ₐ[ℂ] ℂ).toLinearMap).comp V.subtype
  let W (i : ℕ) := ⨅ j, ⨅ _ : j ≤ i, LinearMap.ker (e j)
  have ha : Antitone W := by
    intro a b h
    exact le_iInf fun j => le_iInf fun hj =>
      iInf₂_le_of_le j (hj.trans h) le_rfl
  obtain ⟨w,⟨k,rfl⟩,hw⟩ := (wellFounded_lt (α := Submodule ℂ V)).has_min
    (Set.range W) (range_nonempty _)
  refine ⟨k,?_⟩
  intro p hp he j
  let z : V := ⟨p,(mem_restrictTotalDegree _ _ _).mpr hp⟩
  have h : z ∈ W k := by
    exact (Submodule.mem_iInf _).mpr fun i => (Submodule.mem_iInf _).mpr fun hi => he i hi
  have eq : W (max k j) = W k :=
    (ha (le_max_left _ _)).eq_or_lt.resolve_right (hw _ (mem_range_self _))
  rw [← eq] at h
  exact ((Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp h j) (le_max_right _ _))
end

section
open MvPolynomial OMA.S_mo_346737 Filter Set
open scoped ENNReal
variable {N n c r m : ℕ} {J P : Equations N} {S : Set (Coord N)}
  {F : Fin r → Forms N} {x : Coord N}

lemma subsystem_bound (hm : 0 < m)
    (he : ∃ t : ℕ, ∃ G : Fin t → Forms N,
      ∀ f, f ∈ Ideal.span (range G) ↔ Symbolic J P (c*m) f)
    (hf : ∀ i, Symbolic J P (c*m) (F i)) {s : ℝ} (hs : 0 < s) (hi : IntegrableAt n J x F s) :
    ENNReal.ofReal (m*s) ≤ Threshold n c J P x := by
  obtain ⟨t,G,hG⟩ := he
  have hh (i : Fin r) : ∃ g : Forms N, eval x g ≠ 0 ∧
      g * (F i)^1 ∈ J ⊔ Ideal.span (range G)^1 := by
    refine ⟨1,by simp,?_⟩
    rw [pow_one,pow_one,one_mul]
    exact Ideal.mem_sup_right ((hG _).mpr (hf i))
  have hh' : IntegrableAt n J x G s := by simpa using chart_transfer one_pos hs hh hi
  exact le_trans (le_sSup (s := {a : ℝ≥0∞ | ∃ z : ℝ, 0 < z ∧ IntegrableAt n J x G z ∧
    a = ENNReal.ofReal (m*z)}) ⟨s,hs,hh',rfl⟩) (level_le hm hG)
end

section
open OMA.S_mo_346737 MvPolynomial Set
open scoped ENNReal
variable {N n c r : ℕ} {J P : Equations N} {x : Coord N}

lemma symbolic_generators (hp : P = ⊤ ∨ P.IsPrime) (J : Equations N) (k : ℕ) :
    ∃ r : ℕ, ∃ F : Fin r → Forms N, ∀ f, f ∈ Ideal.span (range F) ↔ Symbolic J P k f := by
  let K := J ⊔ P^k
  have hz : Symbolic J P k 0 := by
    rcases hp with h|h
    · exact Or.inl h
    exact Or.inr ⟨1,mt (Ideal.eq_top_iff_one _).mpr h.ne_top,by simp⟩
  have ha : ∀ {x y}, Symbolic J P k x → Symbolic J P k y → Symbolic J P k (x+y) := by
    intro x y hx hy
    rcases hp with h|h
    · exact Or.inl h
    obtain ⟨a,ha,ha'⟩ := hx.resolve_left h.ne_top
    obtain ⟨b,hb,hb'⟩ := hy.resolve_left h.ne_top
    refine Or.inr ⟨a*b,fun e => (h.mem_or_mem e).elim ha hb,?_⟩
    rw [show a*b*(x+y) = b*(a*x)+a*(b*y) by ring]
    exact K.add_mem (K.mul_mem_left _ ha') (K.mul_mem_left _ hb')
  have hm : ∀ (a : Forms N) {x}, Symbolic J P k x → Symbolic J P k (a*x) := by
    intro a x hx
    rcases hx with h|⟨g,hg,he⟩
    · exact Or.inl h
    exact Or.inr ⟨g,hg,by rw [mul_left_comm]; exact K.mul_mem_left _ he⟩
  let I : Equations N := {
    carrier := {p | Symbolic J P k p}
    add_mem' := ha
    zero_mem' := hz
    smul_mem' := fun a _ h => hm a h }
  obtain ⟨r,F,hF⟩ := Submodule.fg_iff_exists_fin_generating_family.mp I.fg_of_isNoetherianRing
  refine ⟨r,F,fun f => ?_⟩
  rw [show Ideal.span (range F) = I from hF]
  rfl
end

section
open OMA.S_mo_346737 MvPolynomial Set
variable {N d m : ℕ} {I : Equations N}

-- Scaling proof adapted from my https://github.com/lefttosolve2/open-math-agents/pull/381666
lemma eval_scale {p : Forms N} (hp : p.IsHomogeneous m) (x : Coord N) (t : ℂ) :
    (eval ∘ fun a : ℂ => a • x) t p = t^m * eval x p := by
  simp only [Function.comp_apply]
  induction hp using IsWeightedHomogeneous.induction_on with
  | zero => simp
  | add p q _ _ h k => rw [map_add,h,k,map_add,mul_add]
  | monomial e c hc =>
    have he : e.degree = m := by rw [Finsupp.degree_eq_weight_one];exact hc
    simp only [eval_monomial,Pi.smul_apply,smul_eq_mul,mul_pow,Finsupp.prod,
      Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,← he,Finsupp.degree_apply]
    ring

lemma lift_chart (I : Equations N) (i : Fin N) (p : Forms N) :
    ∃ k : ℕ, ∃ q : Forms N, q.IsHomogeneous k ∧
      Ideal.Quotient.mk (patch I i) q = Ideal.Quotient.mk (patch I i) p := by
  have hi : Ideal.Quotient.mk (patch I i) (X i) = 1 := by
    rw [← map_one (Ideal.Quotient.mk (patch I i)), Ideal.Quotient.eq]
    exact Ideal.mem_sup_right (Ideal.subset_span (mem_singleton _))
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨0,_,isHomogeneous_C _ a,rfl⟩
  | mul_X p j hp =>
    obtain ⟨k,q,hq,he⟩ := hp
    exact ⟨k+1,_,hq.mul (isHomogeneous_X ℂ j),by rw [map_mul,he,map_mul]⟩
  | add p q hp hq =>
    obtain ⟨k,a,ha,hap⟩ := hp
    obtain ⟨l,b,hb,hbq⟩ := hq
    have hab : (b * X i ^ k).IsHomogeneous (k+l) := by
      rw [add_comm]
      exact hb.mul (isHomogeneous_X_pow i k)
    refine ⟨k+l,_,(ha.mul (isHomogeneous_X_pow i l)).add hab,?_⟩
    simp only [map_add,map_mul,map_pow,hi,one_pow,mul_one,hap,hbq]

lemma contract_chart (h : ProjectiveIntegral I d) (i : Fin N)
    {f : Forms N} (hf : f.IsHomogeneous m) (hm : f ∈ patch I i) :
    X i * f ∈ I := by
  have hI := h.1
  rw [← MvPolynomial.IsPrime.vanishingIdeal_zeroLocus (K := ℂ) I,mem_vanishingIdeal_iff]
  intro z hz
  rw [aeval_eq_eval,map_mul,eval_X]
  by_cases hi : z i = 0
  · rw [hi,zero_mul]
  let t := (z i)⁻¹
  let y := t • z
  have hs {k : ℕ} {p : Forms N} (hp : p.IsHomogeneous k) :
      eval y p = t^k * eval z p := eval_scale hp z t
  have he : patch I i ≤ RingHom.ker (eval y) := by
    apply sup_le
    · intro p hp
      rw [RingHom.mem_ker,← sum_homogeneousComponent p,map_sum]
      apply Finset.sum_eq_zero
      intro k _
      have hz' := mem_zeroLocus_iff.mp hz _ (h.2.1 p hp k)
      rw [aeval_eq_eval] at hz'
      rw [hs (homogeneousComponent_isHomogeneous k p),hz',mul_zero]
    · rw [Ideal.span_singleton_le_iff_mem,RingHom.mem_ker,map_sub,eval_X,map_one]
      exact sub_eq_zero.mpr (inv_mul_cancel₀ hi)
  have ha := RingHom.mem_ker.mp (he hm)
  rw [hs hf] at ha
  rw [(mul_eq_zero.mp ha).resolve_left (pow_ne_zero _ (inv_ne_zero hi)),mul_zero]

theorem patch_prime (h : ProjectiveIntegral I d) (i : Fin N) :
    patch I i = ⊤ ∨ (patch I i).IsPrime := by
  by_cases ht : patch I i = ⊤
  · exact Or.inl ht
  refine Or.inr ⟨ht,?_⟩
  intro p q hpq
  have hi : X i ∉ I := by
    intro hi
    apply ht
    rw [Ideal.eq_top_iff_one]
    have hz : X i - 1 ∈ patch I i := Ideal.mem_sup_right (Ideal.subset_span (mem_singleton _))
    simpa using (patch I i).sub_mem (Ideal.mem_sup_left hi) hz
  obtain ⟨a,f,hf,he⟩ := lift_chart I i p
  obtain ⟨b,g,hg,he'⟩ := lift_chart I i q
  have hfg : f*g ∈ patch I i := by
    rw [← Ideal.Quotient.eq_zero_iff_mem,map_mul,he,he',← map_mul,
      Ideal.Quotient.eq_zero_iff_mem]
    exact hpq
  have h' := (h.1.mem_or_mem (contract_chart h i (hf.mul hg) hfg)).resolve_left hi
  rw [← Ideal.Quotient.eq_zero_iff_mem,← he,Ideal.Quotient.eq_zero_iff_mem,
    ← Ideal.Quotient.eq_zero_iff_mem (a := q),← he',Ideal.Quotient.eq_zero_iff_mem]
  exact (h.1.mem_or_mem h').imp (fun h => Ideal.mem_sup_left h) (fun h => Ideal.mem_sup_left h)
end

section
open MeasureTheory Set Metric
open scoped ENNReal

lemma disk_finite {s : ℝ} (hs : s < 1) :
    (∫⁻ z : ℂ in ball 0 1, (ENNReal.ofReal (‖z‖^2))^(-s)) < ∞ := by
  have hi : IntegrableOn (fun z : ℂ => ‖z‖ ^ (-(2*s))) (ball 0 1) := by
    apply integrableOn_ball_of_norm_le_rpow (C := 1) (α := 2*s) (by simp)
    · simpa using hs
    · filter_upwards with z
      rw [Real.norm_eq_abs,abs_of_nonneg (by positivity),one_mul]
    · apply Measurable.aestronglyMeasurable; fun_prop
  apply lt_of_eq_of_lt _ (Integrable.lintegral_lt_top hi)
  apply lintegral_congr_ae
  apply ae_restrict_of_ae
  have hn : ∀ᵐ z : ℂ, z ≠ 0 := by
    rw [ae_iff]
    simp
  filter_upwards [hn] with z hz
  rw [ENNReal.ofReal_rpow_of_pos (by positivity),← Real.rpow_natCast_mul (norm_nonneg _)]
  simp

lemma translate_disk {s : ℝ} (hs : 0 < s) (ht : s < 1) :
    ∃ B : ℝ≥0∞, B < ∞ ∧ ∀ u : ℂ,
      (∫⁻ z : ℂ in ball 0 1, (ENNReal.ofReal (‖z+u‖^2))^(-s)) ≤ B := by
  let S := ball (0:ℂ) 1
  let f := fun z : ℂ => (ENNReal.ofReal (‖z‖^2))^(-s)
  refine ⟨volume S + ∫⁻ z in S, f z, ENNReal.add_lt_top.mpr
    ⟨measure_ball_lt_top,disk_finite ht⟩,?_⟩
  intro u
  have h (z : ℂ) : f z ≤ 1 + S.indicator f z := by
    by_cases hz : z ∈ S
    · rw [indicator_of_mem hz]
      exact le_add_self
    have hp : 1 ≤ ‖z‖ := le_of_not_gt fun h => hz (mem_ball_zero_iff.mpr h)
    apply le_add_right
    unfold f
    rw [ENNReal.rpow_neg]
    exact ENNReal.inv_le_one.mpr (ENNReal.one_le_rpow
      (by simpa using ENNReal.ofReal_le_ofReal (one_le_pow₀ hp (n := 2))) hs)
  apply (lintegral_mono (μ := volume.restrict S) fun z => h (z+u)).trans
  rw [lintegral_add_left measurable_const,lintegral_const,one_mul,Measure.restrict_apply_univ]
  refine add_le_add le_rfl ((lintegral_mono_set (subset_univ S)).trans ?_)
  rw [setLIntegral_univ,lintegral_add_right_eq_self (S.indicator f),lintegral_indicator measurableSet_ball]
end

section
open MeasureTheory Set Metric
open scoped ENNReal

lemma slice_integral (r : ℕ) (hr : 0 < r) {s : ℝ} (hs : 0 < s) (ht : s < 1) :
    ∃ B : ℝ≥0∞, B < ∞ ∧ ∀ (a b : ℂ) (w : ℝ), 0 ≤ w → w ≤ r * ‖a‖^2 → a ≠ 0 →
      (∫⁻ z : ℂ in ball 0 1, (ENNReal.ofReal (‖z*a+b‖^2))^(-s)) ≤
        B * (ENNReal.ofReal w)^(-s) := by
  obtain ⟨C,hC,h⟩ := translate_disk hs ht
  let R := ENNReal.ofReal r
  refine ⟨R ^ s * C, ENNReal.mul_lt_top
    (ENNReal.rpow_lt_top_of_nonneg hs.le ENNReal.ofReal_ne_top) hC,?_⟩
  intro a b w hw ha hn
  have hw' := negative_power hw (sq_nonneg ‖a‖) (C := r) (by positivity)
    (l := 1) (k := 1) one_pos hs (by simpa using ha)
  simp only [Nat.cast_one,one_mul,div_one] at hw'
  let A := (ENNReal.ofReal (‖a‖ ^ 2)) ^ (-s)
  calc
    _ = A * ∫⁻ z : ℂ in ball 0 1, (ENNReal.ofReal (‖z+b/a‖^2))^(-s) := by
      rw [← lintegral_const_mul _ (by fun_prop)]
      apply lintegral_congr
      intro z
      dsimp only [A]
      rw [show z*a+b = a*(z+b/a) by field_simp,norm_mul,mul_pow,
        ENNReal.ofReal_mul (sq_nonneg _),ENNReal.mul_rpow_of_ne_top
          ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top]
    _ ≤ R^s * (ENNReal.ofReal w)^(-s) * C := mul_le_mul' hw' (h _)
    _ = _ := by rw [mul_right_comm]
end

section
open MeasureTheory Set Metric
open scoped ENNReal

theorem average_inverse (r : ℕ) {s : ℝ} (hs : 0 < s) (ht : s < 1) :
    ∃ μ : Measure (Fin r → ℂ), IsFiniteMeasure μ ∧ μ ≠ 0 ∧
    ∃ B : ℝ≥0∞, B < ∞ ∧ ∀ a : Fin r → ℂ,
      (∫⁻ z, (ENNReal.ofReal (‖∑ i, z i * a i‖^2))^(-s) ∂μ) ≤
        B * (ENNReal.ofReal (∑ i, ‖a i‖^2))^(-s) := by
  cases r with
  | zero =>
    refine ⟨Measure.dirac 0, inferInstance, by simp,1,ENNReal.one_lt_top,fun a => ?_⟩
    simp
  | succ r =>
    let m := volume.restrict (ball (0:ℂ) 1)
    have hfm : IsFiniteMeasure m := by
      unfold m
      exact isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
    let μ := Measure.pi (fun _ : Fin (r+1) => m)
    let ν := Measure.pi (fun _ : Fin r => m)
    have hn : μ ≠ 0 := by
      apply Measure.measure_univ_ne_zero.mp
      have hm : m univ ≠ 0 := by
        rw [show m = _ from rfl,Measure.restrict_apply_univ]
        exact (measure_ball_pos volume 0 one_pos).ne'
      simp [μ,Measure.pi_univ,hm]
    obtain ⟨B,hB,h⟩ := slice_integral (r+1) (by omega) hs ht
    have hfin : B * ν univ < ∞ := ENNReal.mul_lt_top hB (measure_lt_top _ _)
    refine ⟨μ,inferInstance,hn,1+B*ν univ,
      ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top,hfin⟩,fun a => ?_⟩
    let w := ∑ i, ‖a i‖^2
    obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ
      (fun j => ‖a j‖^2) Finset.univ_nonempty
    have hw : w ≤ ((r+1:ℕ):ℝ) * ‖a i‖^2 := by simpa using Finset.sum_le_sum hi
    have hw0 : 0 ≤ w := Finset.sum_nonneg fun _ _ => sq_nonneg _
    by_cases hz : a i = 0
    · rw [hz,norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero] at hw
      rw [show ∑ i, ‖a i‖^2 = 0 from le_antisymm hw hw0,ENNReal.ofReal_zero,
        ENNReal.zero_rpow_of_neg (neg_lt_zero.mpr hs),ENNReal.mul_top (by positivity)]
      exact le_top
    let e := MeasurableEquiv.piFinSuccAbove (fun _ => ℂ) i
    have he : MeasurePreserving e.symm (m.prod ν) μ :=
      (measurePreserving_piFinSuccAbove (fun _ => m) i).symm _
    let f := fun z : Fin (r+1) → ℂ => (ENNReal.ofReal (‖∑ j, z j*a j‖^2))^(-s)
    change (∫⁻ z, f z ∂μ) ≤ _
    rw [← he.lintegral_comp_emb e.symm.measurableEmbedding f,
      lintegral_prod_symm _ (by apply Measurable.aemeasurable; unfold f; fun_prop)]
    apply le_trans (b := ∫⁻ _y, B * (ENNReal.ofReal w)^(-s) ∂ν)
    · apply lintegral_mono
      intro y
      apply le_trans _ (h (a i) (∑ j, y j * a (i.succAbove j)) w hw0 hw hz)
      apply le_of_eq
      apply lintegral_congr
      intro t
      dsimp only [f]
      rw [Fin.sum_univ_succAbove _ i]
      simp [e]
    · rw [lintegral_const,mul_right_comm]
      exact mul_le_mul_left le_add_self _
end

section
open MeasureTheory Set Metric OMA.S_mo_346737 MvPolynomial
open scoped ENNReal
variable {N n r : ℕ}

theorem choose_coeffs {X : Type*} [MeasurableSpace X] {ν : Measure X} [SFinite ν]
    (a : X → Coord r) (ha : AEMeasurable a ν)
    {s : ℝ} (hs : 0 < s) (ht : s < 1)
    (hf : (∫⁻ x, (ENNReal.ofReal (∑ i, ‖a x i‖^2))^(-s) ∂ν) < ∞) :
    ∃ t : Coord r, (∫⁻ x, (ENNReal.ofReal (‖∑ i, t i * a x i‖ ^ 2))^(-s) ∂ν) < ∞ := by
  obtain ⟨μ,hμ,hμ',B,hB,h⟩ := average_inverse r hs ht
  let H := fun p : Coord r × Coord r => (ENNReal.ofReal (‖∑ i, p.1 i * p.2 i‖ ^ 2))^(-s)
  let f := fun t : Coord r => fun x : X => H (t,a x)
  have hmeas : AEMeasurable (Function.uncurry f) (μ.prod ν) := by
    have hm : Measurable H := by unfold H; fun_prop
    have hm2 : AEMeasurable (fun z : Coord r × X => (z.1,a z.2)) (μ.prod ν) :=
      measurable_fst.aemeasurable.prodMk (ha.comp_snd (μ := μ))
    change AEMeasurable (H ∘ fun p : Coord r × X => (p.1,a p.2)) (μ.prod ν)
    exact hm.comp_aemeasurable hm2
  have hlt : (∫⁻ t, ∫⁻ x, f t x ∂ν ∂μ) < ∞ := by
    rw [lintegral_lintegral_swap hmeas]
    refine lt_of_le_of_lt (lintegral_mono (μ := ν) fun x => h (a x)) ?_
    rw [lintegral_const_mul' _ _ hB.ne]
    exact ENNReal.mul_lt_top hB hf
  have hm0 : NeZero μ := ⟨hμ'⟩
  obtain ⟨t,ht⟩ := (ae_lt_top' (AEMeasurable.lintegral_prod_right (f := f) hmeas) hlt.ne).exists
  exact ⟨t,ht⟩

theorem choose_polynomial {J : Equations N} {x : Coord N}
    {F : Fin r → Forms N} {s : ℝ} (hs : 0 < s) (ht : s < 1)
    (hi : IntegrableAt n J x F s) :
    ∃ t : Coord r,
      IntegrableAt n J x (fun _ : Fin 1 => ∑ i, C (t i) * F i) s := by
  obtain ⟨U,φ,hu,hf⟩ := hi
  let a := fun z : Coord n => fun i => (eval ∘ φ) z (F i)
  have ha : AEMeasurable a (volume.restrict U) := by
    apply ContinuousOn.aemeasurable _ hu.1.measurableSet
    exact continuousOn_pi.mpr fun i => (continuous_eval (F i)).comp_continuousOn
      hu.2.2.2.1.continuousOn
  obtain ⟨t,h⟩ := choose_coeffs a ha hs ht hf
  refine ⟨t,U,φ,hu,?_⟩
  simpa only [a,Function.comp_apply,Fin.sum_univ_one,map_sum,map_mul,eval_C] using h
end

section
open MvPolynomial Cardinal Filter Set
variable {σ : Type} [Countable σ]

lemma lift_small (K : Type) [Field K] [Algebra ℂ K] (hr : Module.rank ℂ K ≤ ℵ₀) :
    Nonempty (K →ₐ[ℂ] ℂ) := by
  have ha : Algebra.IsAlgebraic ℂ K := by
    by_contra h
    have ht := Algebra.transcendental_iff_not_isAlgebraic.mpr h
    rw [Algebra.Transcendental.rank_eq_cardinalMk] at hr
    exact (aleph0_lt_mk (α := ℝ)).not_ge ((mk_le_of_injective Complex.ofReal_injective).trans
      ((mk_le_of_injective (algebraMap ℂ K).injective).trans hr))
  exact ⟨IsAlgClosed.lift⟩

lemma countable_nullstellensatz (I : Ideal (MvPolynomial σ ℂ)) (hi : I ≠ ⊤) :
    ∃ z : σ → ℂ, ∀ p ∈ I, eval z p = 0 := by
  obtain ⟨M,hM,he⟩ := I.exists_le_maximal hi
  let K := MvPolynomial σ ℂ ⧸ M
  let inst : Field K := Ideal.Quotient.field M
  let q : MvPolynomial σ ℂ →ₐ[ℂ] K := Ideal.Quotient.mkₐ ℂ M
  have hr : Module.rank ℂ K ≤ ℵ₀ := by
    apply le_trans (LinearMap.rank_le_of_surjective q.toLinearMap
      (Ideal.Quotient.mkₐ_surjective ℂ M))
    have h := (basisMonomials σ ℂ).mk_eq_rank
    simp only [lift_id] at h
    exact h.ge.trans (mk_le_aleph0 (α := σ →₀ ℕ))
  obtain ⟨l⟩ := lift_small K hr
  let φ := l.comp q
  refine ⟨φ ∘ X, fun p hp => ?_⟩
  have hz : q p = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (he hp)
  change aeval _ p = 0
  rw [← aeval_unique φ,show φ p = l (q p) from rfl,hz,map_zero]

theorem realize_eventual (v : ℕ → σ → ℂ) :
    ∃ y : σ → ℂ, ∀ p : MvPolynomial σ ℂ,
      (∀ᶠ j in atTop, (eval ∘ v) j p = 0) → eval y p = 0 := by
  let I : Ideal (MvPolynomial σ ℂ) := {
    carrier := {p | ∀ᶠ j in atTop, (eval ∘ v) j p = 0}
    zero_mem' := by simp
    add_mem' := by
      intro a b ha hb
      filter_upwards [ha,hb] with j h₁ h₂
      rw [map_add,h₁,h₂,zero_add]
    smul_mem' := by
      intro a b hb
      filter_upwards [hb] with j h
      rw [smul_eq_mul,map_mul,h,mul_zero] }
  have hi : I ≠ ⊤ := by
    intro h
    have hv : ∀ᶠ j in atTop, (eval ∘ v) j 1 = 0 := (Ideal.eq_top_iff_one I).mp h
    obtain ⟨j,hj⟩ := hv.exists
    simp at hj
  exact countable_nullstellensatz I hi
end

section
open OMA.S_mo_346737 MvPolynomial Filter Set

theorem avoid_countably {N : ℕ} (u : ℕ → Coord N) (p : ℕ → Forms N)
    (hp : ∀ i, ∀ᶠ j in atTop, (eval ∘ u) j (p i) ≠ 0) :
    ∃ x ∈ zeroLocus ℂ (vanishingIdeal ℂ (range u)), ∀ i, eval x (p i) ≠ 0 := by
  let v : ℕ → Fin N ⊕ ℕ → ℂ := fun j =>
    Sum.elim (u j) (fun i => ((eval ∘ u) j (p i))⁻¹)
  obtain ⟨y,hy⟩ := realize_eventual v
  have e (j : ℕ) : v j ∘ Sum.inl = u j := rfl
  refine ⟨y ∘ Sum.inl,?_,?_⟩
  · intro f hf
    rw [aeval_eq_eval,← eval_rename]
    apply hy
    filter_upwards with j
    rw [Function.comp_apply,eval_rename,e]
    exact mem_vanishingIdeal_iff.mp hf _ (mem_range_self j)
  intro i hi
  have hz : eval y (rename Sum.inl (p i) * X (Sum.inr i) - 1) = 0 := by
    apply hy
    filter_upwards [hp i] with j hj
    rw [Function.comp_apply,map_sub,map_one,map_mul,eval_X,eval_rename,e]
    exact sub_eq_zero.mpr (mul_inv_cancel₀ hj)
  rw [map_sub,map_one,map_mul,eval_rename,hi,zero_mul,zero_sub] at hz
  exact neg_ne_zero.mpr one_ne_zero hz

lemma extend_zeros {N : ℕ} {J : Equations N} {u : ℕ → Coord N}
    (h : ∀ i, u i ∈ zeroLocus ℂ J) :
    zeroLocus ℂ (vanishingIdeal ℂ (range u)) ⊆ zeroLocus ℂ J := by
  intro x hx f hf
  apply hx f
  rintro _ ⟨j,rfl⟩
  exact h j f hf
end

section
open OMA.S_mo_346737 MvPolynomial Filter Set
open scoped ENNReal
variable {N n c : ℕ} {J P : Equations N} {x : Coord N}

lemma hypersurface_le (hp : P = ⊤ ∨ P.IsPrime)
    {m : ℕ} (hm : 0 < m) {f : Forms N} (hf : Symbolic J P (c*m) f)
    {s : ℝ} (hs : 0 < s) (hi : IntegrableAt n J x (fun _ : Fin 1 => f) s) :
    ENNReal.ofReal (m*s) ≤ Threshold n c J P x :=
  subsystem_bound hm (symbolic_generators hp J _) (fun _ => hf) hs hi

theorem hypersurface_witness {b : ℝ≥0∞} {a : ℝ} (ha : a ≤ 1)
    (h : b < Threshold n c J P x) (ht : Threshold n c J P x < ENNReal.ofReal a) :
    ∃ (m : ℕ) (f : Forms N) (s : ℝ), 0 < m ∧ 0 < s ∧ (m:ℝ)*s < a ∧
      Symbolic J P (c*m) f ∧ IntegrableAt n J x (fun _ : Fin 1 => f) s ∧
      b < ENNReal.ofReal (m*s) := by
  unfold Threshold at h
  obtain ⟨v,hv,hb⟩ := lt_sSup_iff.mp h
  have hv' := lt_of_le_of_lt (le_sSup hv) ht
  obtain ⟨m,r,F,s,hm,hs,hF,hi,rfl⟩ := hv
  have hms : (m:ℝ)*s < a :=
    lt_of_not_ge fun he => hv'.not_ge (ENNReal.ofReal_le_ofReal he)
  have hs' : s < 1 := by
    have h1 : (1:ℝ) ≤ m := by exact_mod_cast hm
    exact lt_of_le_of_lt (le_mul_of_one_le_left hs.le h1) (hms.trans_le ha)
  obtain ⟨t,ht⟩ := choose_polynomial hs hs' hi
  refine ⟨m,_,s,hm,hs,hms,(hF _).mp ?_,ht,hb⟩
  exact Ideal.sum_mem _ (fun i _ => Ideal.mul_mem_left _ _
    (Ideal.subset_span (mem_range_self i)))

lemma cutoff_le (hc : 2 ≤ c) : ((c:ℝ)-1)/c ≤ 1 := by
  have hc' : (0:ℝ) < c := by exact_mod_cast (by omega : 0 < c)
  rw [div_le_iff₀ hc']
  linarith
end

section
open OMA.S_mo_346737 MvPolynomial Filter Set
open scoped ENNReal
variable {N n c : ℕ} {J P : Equations N} {S : Set (Coord N)}
  {u : ℕ → Coord N} {a : ℝ}

theorem common_point
    (sep : ∀ m : ℕ, 0 < m → ∀ f : Forms N, ∀ s : ℝ, 0 < s → m*s ≤ 1 →
      ∀ x ∈ S, IntegrableAt n J x (fun _ : Fin 1 => f) s →
        ∃ p : Forms N, eval x p ≠ 0 ∧ ∀ y ∈ S, eval y p ≠ 0 →
          IntegrableAt n J y (fun _ : Fin 1 => f) s)
    (hu : ∀ i, u i ∈ S) (hz : zeroLocus ℂ (vanishingIdeal ℂ (range u)) ⊆ S)
    (hr : StrictMono (fun i => Threshold n c J P (u i)))
    (hg : ∀ p : Forms N, ∀ i, (eval ∘ u) i p ≠ 0 →
      ∀ᶠ j in atTop, (eval ∘ u) j p ≠ 0)
    (ha : a ≤ 1) (ht : ∀ i, Threshold n c J P (u i) < ENNReal.ofReal a) :
    ∃ x ∈ zeroLocus ℂ (vanishingIdeal ℂ (range u)), ∀ i : ℕ,
    ∃ (m : ℕ) (f : Forms N) (s : ℝ), 0 < m ∧ 0 < s ∧ (m:ℝ)*s < a ∧
      Symbolic J P (c*m) f ∧ IntegrableAt n J x (fun _ : Fin 1 => f) s ∧
      Threshold n c J P (u i) < ENNReal.ofReal (m*s) := by
  choose m f s hm hs hms hf hi hb using fun i =>
    hypersurface_witness ha (hr (Nat.lt_succ_self i)) (ht (i+1))
  choose p hp hp' using fun i => sep _ (hm i) _ _ (hs i) ((hms i).le.trans ha)
    _ (hu (i+1)) (hi i)
  obtain ⟨x,hx,hp''⟩ := avoid_countably u p fun i => hg _ _ (hp i)
  exact ⟨x,hx,fun i => ⟨m i,f i,s i,hm i,hs i,hms i,hf i,
    hp' i x (hz hx) (hp'' i),hb i⟩⟩

theorem hypersurface_gap (hp : P = ⊤ ∨ P.IsPrime) {C D : ℕ}
    (sep : ∀ m : ℕ, 0 < m → ∀ f : Forms N,
      f.totalDegree ≤ C*m → ∀ s : ℝ, 0 < s → m*s ≤ 1 →
      ∀ x ∈ S, IntegrableAt n J x (fun _ : Fin 1 => f) s →
        ∃ p : Forms N, p.totalDegree ≤ D ∧ eval x p ≠ 0 ∧ ∀ y ∈ S, eval y p ≠ 0 →
          IntegrableAt n J y (fun _ : Fin 1 => f) s)
    (hu : ∀ i, u i ∈ S) (hr : StrictMono (fun i => Threshold n c J P (u i))) :
    ∃ k : ℕ, ∀ (m : ℕ), 0 < m → ∀ f : Forms N, Symbolic J P (c*m) f →
      f.totalDegree ≤ C*m → ∀ s : ℝ, 0 < s → m*s ≤ 1 →
      ∀ x ∈ S ∩ zeroLocus ℂ (vanishingIdeal ℂ (range u)),
        IntegrableAt n J x (fun _ : Fin 1 => f) s →
        ENNReal.ofReal (m*s) ≤ Threshold n c J P (u k) := by
  obtain ⟨k,hk⟩ := finite_prefix D u
  refine ⟨k,?_⟩
  rintro m hm f hf hd s hs hs' x ⟨hx,hx'⟩ hi
  by_contra! h
  obtain ⟨p,hpd,hn,hz⟩ := sep m hm f hd s hs hs' x hx hi
  have hzero (i : ℕ) (hik : i ≤ k) : (eval ∘ u) i p = 0 := by
    by_contra hne
    exact h.not_ge ((hypersurface_le hp hm hf hs (hz _ (hu i) hne)).trans (hr.monotone hik))
  apply hn
  apply hx' p
  rintro _ ⟨j,rfl⟩
  exact hk p hpd hzero j
end

section
open OMA.S_mo_346737 MvPolynomial Filter Set
open scoped ENNReal
variable {N n c : ℕ} {J P : Equations N} {u : ℕ → Coord N} {a : ℝ}

/-- Single-equation obstruction with one fixed point and two independent gaps. -/
theorem local_gap (hp : P = ⊤ ∨ P.IsPrime)
    (sep : ∀ C : ℕ, ∃ D : ℕ, ∀ m : ℕ, 0 < m → ∀ f : Forms N,
      f.totalDegree ≤ C*m → ∀ s : ℝ, 0 < s → m*s ≤ 1 →
      ∀ x ∈ zeroLocus ℂ J, IntegrableAt n J x (fun _ : Fin 1 => f) s →
        ∃ p : Forms N, p.totalDegree ≤ D ∧ eval x p ≠ 0 ∧ ∀ y ∈ zeroLocus ℂ J, eval y p ≠ 0 →
          IntegrableAt n J y (fun _ : Fin 1 => f) s)
    (hu : ∀ i, u i ∈ zeroLocus ℂ J ∩ zeroLocus ℂ P)
    (hr : StrictMono (fun i => Threshold n c J P (u i)))
    (hg : ∀ p : Forms N, ∀ i, (eval ∘ u) i p ≠ 0 →
      ∀ᶠ j in atTop, (eval ∘ u) j p ≠ 0)
    (ha : a ≤ 1) (ht : ∀ i, Threshold n c J P (u i) < ENNReal.ofReal a) :
    ∃ x ∈ zeroLocus ℂ J ∩ zeroLocus ℂ P, ∀ C : ℕ, ∀ p : Forms N, eval x p ≠ 0 →
      ∃ y ∈ zeroLocus ℂ J ∩ zeroLocus ℂ P, eval y p ≠ 0 ∧
      ∃ (m : ℕ) (f : Forms N) (s b : ℝ), 0 < m ∧ 0 < s ∧ b < m*s ∧ m*s < a ∧
        Symbolic J P (c*m) f ∧ IntegrableAt n J x (fun _ : Fin 1 => f) s ∧
        ∀ (l : ℕ) (g : Forms N) (t : ℝ), 0 < l → 0 < t → l*t ≤ 1 → Symbolic J P (c*l) g →
          (g.totalDegree ≤ C*l ∧ IntegrableAt n J x (fun _ : Fin 1 => g) t ∨
            IntegrableAt n J y (fun _ : Fin 1 => g) t) → l*t ≤ b := by
  have huJ := fun i => (hu i).1
  have hZ := extend_zeros huJ
  have ho : ∀ m : ℕ, 0 < m → ∀ f : Forms N, ∀ s : ℝ, 0 < s → m*s ≤ 1 →
      ∀ x ∈ zeroLocus ℂ J, IntegrableAt n J x (fun _ : Fin 1 => f) s →
        ∃ p : Forms N, eval x p ≠ 0 ∧ ∀ y ∈ zeroLocus ℂ J, eval y p ≠ 0 →
          IntegrableAt n J y (fun _ : Fin 1 => f) s := by
    intro m hm f s hs hms x hx hi
    obtain ⟨_,he⟩ := sep f.totalDegree
    obtain ⟨p,_,hn,h⟩ := he _ hm f (Nat.le_mul_of_pos_right _ hm) s hs hms x hx hi
    exact ⟨p,hn,h⟩
  obtain ⟨x,hx,h⟩ := common_point ho huJ hZ hr hg ha ht
  refine ⟨x,⟨hZ hx,extend_zeros (fun i => (hu i).2) hx⟩,?_⟩
  intro C p hn
  obtain ⟨_,hD⟩ := sep C
  obtain ⟨k,hk⟩ := hypersurface_gap hp hD huJ hr
  have hex : ∃ j, (eval ∘ u) j p ≠ 0 := by
    by_contra! he
    apply hn
    apply hx p
    rintro _ ⟨j,rfl⟩
    exact he j
  obtain ⟨j,hj⟩ := hex
  obtain ⟨i,hi,hle⟩ := ((hg p j hj).and (eventually_ge_atTop k)).exists
  obtain ⟨m,f,s,hm,hs,hms,hf,hi',hb⟩ := h i
  have hbt := (hb.trans_le le_top).ne
  have hlt := (ENNReal.toReal_lt_toReal hbt ENNReal.ofReal_ne_top).mpr hb
  rw [ENNReal.toReal_ofReal (by positivity : 0 ≤ (m:ℝ)*s)] at hlt
  refine ⟨u i,hu i,hi,m,f,s,_,hm,hs,hlt,hms,hf,hi',?_⟩
  intro l g t hl ht' hlt' hgs hgt
  have hle' : ENNReal.ofReal (l*t) ≤ Threshold n c J P (u i) := by
    rcases hgt with ⟨hd,hint⟩|hint
    · exact (hk l hl g hgs hd t ht' hlt' x ⟨hZ hx,hx⟩ hint).trans (hr.monotone hle)
    exact hypersurface_le hp hl hgs ht' hint
  simpa only [ENNReal.toReal_ofReal (by positivity : 0 ≤ (l:ℝ)*t)]
    using ENNReal.toReal_mono hbt hle'
end

theorem main : H1 → H2 → OMA.R_mo_346737_R2.H3 := by
  intro sep detect N n c I Y hn hc hI hY hle hsm j J P S h2
  rintro ⟨u,hu,hr,hg,_,ht⟩
  obtain ⟨x,hx,hgap⟩ := local_gap (patch_prime hY j) (sep N n I hI hsm j)
    hu hr hg (cutoff_le h2) ht
  obtain ⟨C,p,hp,h⟩ := detect N n c I Y hn hc hI hY hle hsm j h2 x hx
  obtain ⟨y,hy,hpy,m,f,s,b,hm,hs,hb,hms,hf,hi,he⟩ := hgap C p hp
  obtain ⟨l,g,t,hl,ht',hlt,hgs,hgt,hb'⟩ := h y hy hpy m f s b hm hs hb hms hf hi
  exact hb'.not_ge (he l g t hl ht' hlt hgs hgt)

end OMA.R_mo_346737_R2_H3_R1
