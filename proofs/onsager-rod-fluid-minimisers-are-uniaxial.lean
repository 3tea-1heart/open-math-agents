import OMAStatements.S_onsager_rod_fluid_minimisers_are_uniaxial

/-!
# Axisymmetry of global minimizers for the Onsager rod kernel

Source: Ball, https://arxiv.org/abs/2008.04009, end of section 3 (global case)
Credit: @Cameron-Lyons

We first obtain the positive continuous Gibbs representative. In any
orthonormal frame, split it into the four characters of coordinate sign
changes modulo antipodes. Align the signs of all three nonconstant
characters simultaneously. This lowers entropy weakly. Strict convexity
of the negative rod kernel gives a pointwise comparison of interactions.
Equality at a minimizer forces a zero off-diagonal second moment to kill
the corresponding character. The Gibbs relation then kills one more
mixed moment (Stable.propagate). A second-moment tensor with three
distinct eigenvalues fails this test (Stable.repeated). Finally reflect
across planes containing the remaining axis.
-/

/-! ## 1. The negative kernel and its bilinear form -/

open Set Metric MeasureTheory Filter Topology
open scoped RealInnerProductSpace
open OMA.S_onsager_rod_fluid_minimisers_are_uniaxial

noncomputable section
namespace Rod

/- We use the negative of the physical kernel, so maximizing its quadratic
form at fixed entropy lowers free energy. -/
instance : IsFiniteMeasure area := by unfold area; infer_instance
instance : area.IsOpenPosMeasure := by unfold area; infer_instance
instance : CompactSpace S2 := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)

def ent (s : ℝ) := s * Real.log s

def ker (p q : S2) := -Real.sqrt (1 - ⟪(p : E3), (q : E3)⟫ ^ 2)

def fieldOf (f : S2 → ℝ) (p : S2) :=
  ∫ q, ker p q * f q ∂area

def form (f g : S2 → ℝ) :=
  ∫ p, f p * fieldOf g p ∂area

def value (t : ℝ) (f : S2 → ℝ) :=
  t * (∫ p, ent (f p) ∂area) - form f f / 2

lemma unitN (p : S2) : ‖(p : E3)‖ = 1 := by
  simpa only [mem_sphere,dist_zero_right] using p.property

lemma ker_symm (p q : S2) : ker p q = ker q p := by
  unfold ker
  rw [real_inner_comm]

lemma ker_cont : Continuous (fun z : S2 × S2 => ker z.1 z.2) := by
  unfold ker
  fun_prop

lemma ker_bound (p q : S2) : |ker p q| ≤ 1 := by
  rw [ker, abs_neg, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact (Real.sqrt_le_iff.mpr ⟨by norm_num, by nlinarith [sq_nonneg ⟪(p : E3), (q : E3)⟫]⟩)

lemma intCont {f : S2 → ℝ} (h : Continuous f) : Integrable f area :=
  h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

variable {f g h : S2 → ℝ} {t : ℝ}

lemma krow (p : S2) : Continuous (ker p) := by
  unfold ker
  fun_prop

lemma row_bound (p q : S2) : ‖ker p q * f q‖ ≤ ‖f q‖ := by
  rw [norm_mul, Real.norm_eq_abs (ker _ _)]
  exact mul_le_of_le_one_left (norm_nonneg _) (ker_bound p q)

lemma row_int (p : S2) (hf : Integrable f area) :
    Integrable (fun q => ker p q * f q) area :=
  hf.norm.mono' ((krow p).aestronglyMeasurable.mul hf.aestronglyMeasurable)
    (ae_of_all _ (row_bound p))

lemma field_ct (hf : Integrable f area) : Continuous (fieldOf f) := by
  apply continuous_of_dominated (bound := fun q => ‖f q‖)
  · exact fun p => (row_int p hf).aestronglyMeasurable
  · exact fun p => ae_of_all _ (row_bound p)
  · exact hf.norm
  · exact ae_of_all _ fun q => by unfold ker; fun_prop

lemma fmul (hf : Integrable f area) (hg : Continuous g) :
    Integrable (fun p => f p * g p) area := by
  obtain ⟨c,hc⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
  apply (hf.norm.mul_const c).mono' (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable)
  exact ae_of_all _ fun p => by
    change ‖f p * g p‖ ≤ ‖f p‖ * c
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hc p (mem_univ p)) (norm_nonneg _)

lemma form_symm (hf : Integrable f area) (hg : Integrable g area) :
    form f g = form g f := by
  let J (p q : S2) := f p * (ker p q * g q)
  have hi : Integrable (Function.uncurry J) (area.prod area) := by
    apply (hf.norm.mul_prod hg.norm).mono'
    · exact (hf.aemeasurable.comp_fst.aestronglyMeasurable).mul
        (ker_cont.aestronglyMeasurable.mul hg.aemeasurable.comp_snd.aestronglyMeasurable)
    · exact ae_of_all _ fun p => by
        change ‖f p.1 * (ker p.1 p.2 * g p.2)‖ ≤ ‖f p.1‖ * ‖g p.2‖
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (row_bound _ _) (norm_nonneg _)
  unfold form fieldOf
  simp_rw [← integral_const_mul]
  rw [integral_integral_swap hi]
  exact integral_congr_ae (ae_of_all _ fun p => integral_congr_ae (ae_of_all _ fun q =>
    by dsimp [J]; rw [ker_symm]; ring))

lemma field_lin (hf : Integrable f area) (hg : Integrable g area) (a b : ℝ) (p : S2) :
    fieldOf (fun q => a*f q + b*g q) p = a*fieldOf f p + b*fieldOf g p := by
  unfold fieldOf
  simp_rw [show ∀ q, ker p q * (a*f q+b*g q) = a*(ker p q * f q) + b*(ker p q * g q)
    from fun _ => by ring]
  rw [integral_add ((row_int p hf).const_mul a) ((row_int p hg).const_mul b),
    integral_const_mul, integral_const_mul]

lemma form_lin (hf : Integrable f area) (hg : Integrable g area)
    (hh : Integrable h area) (a b : ℝ) :
    form (fun p => a*f p + b*g p) h = a*form f h + b*form g h := by
  unfold form
  simp_rw [show ∀ p, (a*f p+b*g p) * fieldOf h p =
    a*(f p*fieldOf h p) + b*(g p*fieldOf h p) from fun _ => by ring]
  rw [integral_add ((fmul hf (field_ct hh)).const_mul a)
    ((fmul hg (field_ct hh)).const_mul b),integral_const_mul,integral_const_mul]

lemma form_quad (hf : Integrable f area) (hg : Integrable g area)
    (a b : ℝ) :
    form (fun p => a*f p + b*g p) (fun p => a*f p + b*g p) =
    a^2*form f f + 2*a*b*form g f + b^2*form g g := by
  have hm : Integrable (fun p => a*f p + b*g p) area := (hf.const_mul a).add (hg.const_mul b)
  rw [form_lin hf hg hm, form_symm hf hm, form_symm hg hm, form_lin hf hg hf,
    form_lin hf hg hg, form_symm hf hg]
  ring

lemma free_eq (_hf : Integrable f area) (hh : Integrable (fun p => ent (f p)) area) :
    freeEnergy t f = (value t f : EReal) := by
  have hi : ∀ p : S2, (∫ q, Real.sqrt (1 - ⟪(p : E3), (q : E3)⟫^2) * f p * f q ∂area) =
      -(f p * fieldOf f p) := by
    intro p
    rw [fieldOf, ← integral_const_mul, ← integral_neg]
    apply integral_congr_ae
    exact ae_of_all _ fun q => by unfold ker; ring
  unfold freeEnergy
  unfold ent at hh
  rw [if_pos hh]
  simp_rw [hi]
  rw [integral_neg]
  unfold value form ent
  congr 1
  ring

lemma dens_ct (hg : Continuous g) (hp : ∀ p, 0 < g p) (hm : ∫ p, g p ∂area = 1) :
    IsDensity g :=
  ⟨hg.measurable,fun p => (hp p).le,intCont hg,hm⟩

lemma ent_ct (hg : Continuous g) : Continuous fun p => ent (g p) :=
  Real.continuous_mul_log.comp hg

lemma eq_of_avg {f : S2 → ℝ} (h : Continuous f) (hn : ∀ p, 0 ≤ f p)
    (hz : ∫ p, f p ∂area = 0) : ∀ p, f p = 0 := by
  have e := (integral_eq_zero_iff_of_nonneg hn (intCont h)).mp hz
  exact congrFun (h.ae_eq_iff_eq area continuous_const |>.mp e)

end Rod
end

/-! ## 2. The Gibbs representative by first variation -/

noncomputable section
namespace Rod

abbrev OK (f : S2 → ℝ) := Integrable (fun p => ent (f p)) area

abbrev massH (f : S2 → ℝ) := ∫ p, ent (f p) ∂area

abbrev Best (t : ℝ) (f : S2 → ℝ) :=
  ∀ g : S2 → ℝ, IsDensity g → freeEnergy t f ≤ freeEnergy t g

variable {f g h : S2 → ℝ} {a b t : ℝ}

lemma finite_of_best (_hf : IsDensity f) (hm : Best t f)
    (hg : IsDensity g) (he : OK g) : OK f := by
  have x := hm g hg
  rw [free_eq hg.2.2.1 he] at x
  by_contra h
  unfold freeEnergy at x
  unfold OK ent at h
  rw [if_neg h] at x
  exact (EReal.coe_lt_top _).not_ge x

lemma compare (hf : IsDensity f) (hm : Best t f) (hg : IsDensity g) (he : OK g) :
    value t f ≤ value t g := by
  have x := hm g hg
  rw [free_eq hf.2.2.1 (finite_of_best hf hm hg he),free_eq hg.2.2.1 he] at x
  exact EReal.coe_le_coe_iff.mp x

def blend (a b : ℝ) (f g : S2 → ℝ) (p : S2) := a * f p + b * g p

lemma blend_dens (hf : IsDensity f) (hg : IsDensity g) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a+b=1) : IsDensity (blend a b f g) := by
  unfold blend
  obtain ⟨fm, fp, fi, fnm⟩ := hf
  obtain ⟨gm, gp, gi, gnm⟩ := hg
  refine ⟨by fun_prop, fun p => add_nonneg (mul_nonneg ha (fp p)) (mul_nonneg hb (gp p)),
    (fi.const_mul a).add (gi.const_mul b), ?_⟩
  rw [integral_add (fi.const_mul a) (gi.const_mul b), integral_const_mul,
      integral_const_mul,fnm,gnm,mul_one,mul_one,hab]

lemma blend_ent (hf : IsDensity f) (hg : IsDensity g) (ef : OK f) (eg : OK g)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1) :
    OK (blend a b f g) ∧
    massH (blend a b f g) ≤ a * massH f + b * massH g := by
  let F := blend a b f g
  let U (p : S2) := a*ent (f p)+b*ent (g p)
  have H := blend_dens hf hg ha hb hab
  have hi : Integrable U area := (ef.const_mul a).add (eg.const_mul b)
  have hle (p : S2) : ent (F p) ≤ U p :=
    Real.convexOn_mul_log.2 (show f p ∈ Ici (0:ℝ) from hf.2.1 p)
      (show g p ∈ Ici (0:ℝ) from hg.2.1 p) ha hb hab
  have hh : OK F := by
    have hc : Continuous ent := Real.continuous_mul_log
    refine (hi.abs.add (integrable_const (1:ℝ))).mono'
      (hc.measurable.comp H.1).aestronglyMeasurable (ae_of_all _ ?_)
    intro p
    change ‖ent (F p)‖ ≤ |U p| + 1
    rw [Real.norm_eq_abs]
    refine abs_le.mpr ⟨?_,by linarith [hle p,le_abs_self (U p)]⟩
    have h0 : F p - 1 ≤ ent (F p) := Real.self_sub_one_le_mul_log (H.2.1 p)
    linarith [show 0 ≤ F p from H.2.1 p,abs_nonneg (U p)]
  refine ⟨hh,(integral_mono hh hi hle).trans_eq ?_⟩
  unfold U massH
  rw [integral_add (ef.const_mul a) (eg.const_mul b),integral_const_mul,integral_const_mul]

lemma linear_best (ht : 0 < t) (hf : IsDensity f) (hm : Best t f)
    (hg : IsDensity g) (eg : OK g) :
    t * massH f - form f f ≤ t * massH g - form g f := by
  have ef := finite_of_best hf hm hg eg
  let C := form g f - (form f f + form g g)/2
  let L := t * massH g - form g f - (t * massH f - form f f)
  have aux (s : ℝ) (hs : 0 < s) (hs' : s < 1) : 0 ≤ L + s*C := by
    have ha : 0 ≤ 1-s := by linarith
    have E := blend_ent hf hg ef eg ha hs.le (by ring)
    have V := compare hf hm (blend_dens hf hg ha hs.le (by ring)) E.1
    have Q : form (blend (1-s) s f g) (blend (1-s) s f g) =
        (1-s)^2*form f f + 2*(1-s)*s*form g f + s^2*form g g :=
      form_quad hf.2.2.1 hg.2.2.1 (1-s) s
    unfold value at V
    rw [Q] at V
    have H := mul_le_mul_of_nonneg_left E.2 ht.le
    apply nonneg_of_mul_nonneg_right _ hs
    unfold L C massH at *
    linarith
  have HC : Continuous (fun s : ℝ => L+s*C) := by fun_prop
  have h0 : 0 ≤ L+(0:ℝ)*C :=
    le_of_tendsto_of_tendsto (tendsto_const_nhds (x := (0:ℝ)))
      (HC.continuousWithinAt (x := 0) (s := Ioi 0))
      (by filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with s hs hs' using aux s hs hs')
  simpa only [L, zero_mul, add_zero, sub_nonneg] using h0

lemma gap_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    0 ≤ ent x - ent y - (Real.log y+1)*(x-y) ∧
      (ent x - ent y - (Real.log y+1)*(x-y) = 0 → x = y) := by
  rcases hx.eq_or_lt with hz|hp
  · subst x
    unfold ent
    constructor <;> intros <;> nlinarith
  have E : ent x - ent y - (Real.log y+1)*(x-y) =
      y*((x/y)*Real.log (x/y) - (x/y-1)) := by
    unfold ent
    rw [Real.log_div hp.ne' hy.ne']
    field_simp
    ring
  rw [E]
  have hn := (div_pos hp hy).le
  refine ⟨mul_nonneg hy.le (sub_nonneg.mpr (Real.self_sub_one_le_mul_log hn)),?_⟩
  intro hz
  by_contra h
  exact (mul_pos hy (sub_pos.mpr (Real.self_sub_one_lt_mul_log hn
    (mt (div_eq_one_iff_eq hy.ne').mp h)))).ne' hz

def wt (t : ℝ) (f : S2 → ℝ) (p : S2) := Real.exp (fieldOf f p / t)
def part (t : ℝ) (f : S2 → ℝ) := ∫ p, wt t f p ∂area
def gibbs (t : ℝ) (f : S2 → ℝ) (p : S2) := wt t f p / part t f

lemma wt_ct (t : ℝ) (hf : Integrable f area) : Continuous (wt t f) :=
  ((field_ct hf).div_const _).rexp

lemma gibbs_ct (t : ℝ) (hf : Integrable f area) :
    Continuous (gibbs t f) := (wt_ct t hf).div_const _

lemma part_pos (t : ℝ) (hf : IsDensity f) : 0 < part t f := by
  have hn (p : S2) : 0 < wt t f p := Real.exp_pos _
  refine lt_of_le_of_ne (integral_nonneg fun p => (hn p).le) ?_
  intro h
  have h0 := eq_of_avg (wt_ct t hf.2.2.1) (fun p => (hn p).le) h.symm
  have hz : f = fun _ => 0 := funext fun p => False.elim ((hn p).ne' (h0 p))
  have := hf.2.2.2
  rw [hz,integral_zero] at this
  exact zero_ne_one this

lemma gibbs_pos (t : ℝ) (hf : IsDensity f) (p : S2) : 0 < gibbs t f p :=
  div_pos (Real.exp_pos _) (part_pos t hf)

lemma gibbs_dens (t : ℝ) (hf : IsDensity f) : IsDensity (gibbs t f) := by
  apply dens_ct (gibbs_ct t hf.2.2.1) (gibbs_pos t hf)
  unfold gibbs
  rw [integral_div]
  exact div_self (part_pos t hf).ne'

def tangent (t c : ℝ) (f g : S2 → ℝ) (p : S2) :=
  t*ent (g p) - g p * fieldOf f p - c*g p

lemma tangent_integral (t c : ℝ) (hf : IsDensity f) (hg : IsDensity g) (eg : OK g) :
    Integrable (tangent t c f g) area ∧
    (∫ p, tangent t c f g p ∂area) = t * massH g - form g f - c := by
  have i := fmul hg.2.2.1 (field_ct hf.2.2.1)
  refine ⟨((eg.const_mul t).sub i).sub (hg.2.2.1.const_mul c), ?_⟩
  unfold tangent
  have j : Integrable (fun p => t * ent (g p) - g p * fieldOf f p) area := (eg.const_mul t).sub i
  rw [integral_sub j (hg.2.2.1.const_mul c),
      integral_sub (eg.const_mul t) i,integral_const_mul,integral_const_mul,hg.2.2.2,mul_one]
  rfl

lemma gibbs_ae (ht : 0 < t) (hf : IsDensity f) (hm : Best t f) :
    f =ᵐ[area] gibbs t f := by
  let g := gibbs t f
  let c := t*(1 - Real.log (part t f))
  have hg : IsDensity g := gibbs_dens t hf
  have eg : OK g := intCont (ent_ct (gibbs_ct _ hf.2.2.1))
  have ef := finite_of_best hf hm hg eg
  have A := tangent_integral t c hf hf ef
  have B := tangent_integral t c hf hg eg
  let d (p : S2) := tangent t c f f p - tangent t c f g p
  have hi : Integrable d area := A.1.sub B.1
  have aux (p : S2) : 0 ≤ d p ∧ (d p = 0 → f p = g p) := by
    have H : t*(Real.log (g p)+1) = fieldOf f p + c := by
      unfold g gibbs wt c
      rw [Real.log_div (Real.exp_pos _).ne' (part_pos t hf).ne',Real.log_exp]
      field_simp
      ring
    have E : d p = t*(ent (f p) - ent (g p) - (Real.log (g p)+1)*(f p-g p)) := by
      dsimp only [d,tangent]
      linear_combination (f p-g p)*H
    rw [E]
    have q := gap_nonneg (hf.2.1 p) (gibbs_pos t hf p)
    exact ⟨mul_nonneg ht.le q.1, fun hz => q.2 ((mul_eq_zero.mp hz).resolve_left ht.ne')⟩
  have hn : 0 ≤ d := fun p => (aux p).1
  have E : ∫ p, d p ∂area = 0 := by
    refine le_antisymm ?_ (integral_nonneg hn)
    unfold d
    rw [integral_sub A.1 B.1,A.2,B.2]
    linarith [linear_best ht hf hm hg eg]
  exact ((integral_eq_zero_iff_of_nonneg hn hi).mp E).mono fun p hp => (aux p).2 hp

lemma field_congr (e : f =ᵐ[area] g) (p : S2) : fieldOf f p = fieldOf g p := by
  apply integral_congr_ae
  exact e.mono fun q hq => by dsimp; rw [hq]

lemma form_congr (e : f =ᵐ[area] g) : form f f = form g g := by
  apply integral_congr_ae
  exact e.mono fun p hp => by dsimp; rw [hp,field_congr e p]

lemma best_gibbs (ht : 0 < t) (hf : IsDensity f) (hm : Best t f) :
    Best t (gibbs t f) := by
  have E := gibbs_ae ht hf hm
  have hg := gibbs_dens t hf
  have eg := intCont (ent_ct (gibbs_ct t hf.2.2.1))
  have EH : (∫ p, ent (f p) ∂area) = ∫ p, ent (gibbs t f p) ∂area :=
    integral_congr_ae (E.mono fun p hp => congrArg ent hp)
  intro s hs
  refine le_trans (le_of_eq ?_) (hm s hs)
  rw [free_eq hf.2.2.1 (finite_of_best hf hm hg eg),free_eq hg.2.2.1 eg]
  unfold value
  rw [EH,form_congr E]

end Rod
end

/-! ## 3. Entropy comparison for the four sign choices -/

noncomputable section
namespace Rod

-- The entropy inequality on a four-point orbit.
def quad (m a b c : ℝ) :=
  ent (m+a+b+c) + ent (m+a-b-c) + ent (m-a+b-c) + ent (m-a-b+c)

def good (m a b c : ℝ) :=
  0 < m+a+b+c ∧ 0 < m+a-b-c ∧ 0 < m-a+b-c ∧ 0 < m-a-b+c

def crossH (m a b t : ℝ) :=
  ent (m+a+b+t) + ent (m-a-b+t) - (ent (m+a-b+t) + ent (m-a+b+t))

lemma ent_shift (x s : ℝ) (h : 0 < x+s) :
    HasDerivAt (fun t => ent (x+t)) (Real.log (x+s)+1) s := by
  exact (show (Real.log (x+s)+1)*1 = Real.log (x+s)+1 by ring) ▸
    ((Real.hasDerivAt_mul_log h.ne').comp s ((hasDerivAt_id' s).const_add x))

lemma quad_compare {m a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hm : a+b+c < m) : quad m a b c ≤ quad m a b (-c) := by
  have hd (s : ℝ) (hs : s ∈ Icc (-c) c) :
      ∃ d, HasDerivAt (crossH m a b) d s ∧ d ≤ 0 := by
    have h₁ : 0 < m+a+b+s := by linarith [hs.1]
    have h₂ : 0 < m-a-b+s := by linarith [hs.1]
    have h₃ : 0 < m+a-b+s := by linarith [hs.1]
    have h₄ : 0 < m-a+b+s := by linarith [hs.1]
    refine ⟨_,((ent_shift _ _ h₁).add (ent_shift _ _ h₂)).sub
      ((ent_shift _ _ h₃).add (ent_shift _ _ h₄)),?_⟩
    have hh : (m+a+b+s)*(m-a-b+s) ≤ (m+a-b+s)*(m-a+b+s) := by
      nlinarith [mul_nonneg ha hb]
    have hl := Real.log_le_log (mul_pos h₁ h₂) hh
    rw [Real.log_mul h₁.ne' h₂.ne',Real.log_mul h₃.ne' h₄.ne'] at hl
    linarith
  have hanti : AntitoneOn (crossH m a b) (Icc (-c) c) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · exact fun s hs => (hd s hs).choose_spec.1.continuousAt.continuousWithinAt
    · exact fun s hs => (hd s (interior_subset hs)).choose_spec.1.differentiableAt.differentiableWithinAt
    · intro s hs
      obtain ⟨d,he,hle⟩ := hd s (interior_subset hs)
      rwa [he.deriv]
  have hle : -c ≤ c := by linarith
  have h := hanti (left_mem_Icc.mpr hle) (right_mem_Icc.mpr hle) hle
  unfold crossH at h
  unfold quad
  simp only [sub_neg_eq_add,← sub_eq_add_neg] at h ⊢
  linarith

lemma good_ac (m a b c : ℝ) : good m (-a) b (-c) ↔ good m a b c := by
  unfold good
  simp only [← sub_eq_add_neg,sub_neg_eq_add]
  tauto

lemma good_bc (m a b c : ℝ) : good m a (-b) (-c) ↔ good m a b c := by
  unfold good
  simp only [← sub_eq_add_neg,sub_neg_eq_add]
  tauto

lemma quad_ac (m a b c : ℝ) : quad m (-a) b (-c) = quad m a b c := by
  unfold quad
  simp only [← sub_eq_add_neg,sub_neg_eq_add]
  ring

lemma quad_bc (m a b c : ℝ) : quad m a (-b) (-c) = quad m a b c := by
  unfold quad
  simp only [← sub_eq_add_neg,sub_neg_eq_add]
  ring

lemma abs_base {m a b c : ℝ} (h : good m a b c) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    good m a b |c| ∧ quad m a b |c| ≤ quad m a b c := by
  rcases le_total 0 c with hc|hc
  · rw [abs_of_nonneg hc]
    exact ⟨h,le_rfl⟩
  rw [abs_of_nonpos hc]
  have H : a+b+ -c < m := by linarith [h.2.2.2]
  refine ⟨?_,by simpa using quad_compare ha hb (neg_nonneg.mpr hc) H⟩
  unfold good
  constructor <;> [linarith; constructor <;> [linarith; constructor <;> linarith]]

lemma abs_b {m a b c : ℝ} (h : good m a b c) (ha : 0 ≤ a) :
    good m a |b| |c| ∧ quad m a |b| |c| ≤ quad m a b c := by
  rcases le_total 0 b with hb|hb
  · rw [abs_of_nonneg hb]
    exact abs_base h ha hb
  rw [abs_of_nonpos hb]
  simpa only [abs_neg,quad_bc] using
    abs_base ((good_bc _ _ _ _).mpr h) ha (neg_nonneg.mpr hb)

lemma abs_quad {m a b c : ℝ} (h : good m a b c) :
    good m |a| |b| |c| ∧ quad m |a| |b| |c| ≤ quad m a b c := by
  rcases le_total 0 a with ha|ha
  · rw [abs_of_nonneg ha]
    exact abs_b h ha
  rw [abs_of_nonpos ha]
  simpa only [abs_neg,quad_ac] using
    abs_b ((good_ac _ _ _ _).mpr h) (neg_nonneg.mpr ha)

end Rod
end

/-! ## 4. Sign of the projected kernel -/

noncomputable section
namespace Rod

-- The projected kernel has the sign of the paired coordinate product.
def rad (t : ℝ) := Real.sqrt (1-t^2)

def dd (a b d : ℝ) :=
  (rad (d+(a-b)) + rad (d-(a-b)) - (rad (d+(a+b)) + rad (d-(a+b))))/4

lemma pair_strict {d s r : ℝ} (h₁ : (d+s)^2 ≤ 1) (h₂ : (d-s)^2 ≤ 1)
    (h₃ : (d+r)^2 ≤ 1) (h₄ : (d-r)^2 ≤ 1) (h : r^2 < s^2) :
    rad (d+s) + rad (d-s) < rad (d+r) + rad (d-r) := by
  have a : 0 ≤ 1-d^2-s^2 := by nlinarith
  have b : 1-d^2-s^2 ≤ 1-d^2-r^2 := by linarith
  have c := pow_le_pow_left₀ a b 2
  have e := mul_le_mul_of_nonneg_left h.le (sq_nonneg d)
  have t : (1-(d+s)^2)*(1-(d-s)^2) ≤ (1-(d+r)^2)*(1-(d-r)^2) := by
    linarith
  have u := Real.sqrt_le_sqrt t
  rw [Real.sqrt_mul (sub_nonneg.mpr h₁),Real.sqrt_mul (sub_nonneg.mpr h₃)] at u
  unfold rad
  apply (sq_lt_sq₀ (by positivity) (by positivity)).mp
  rw [add_sq,add_sq (Real.sqrt (1 - (d+r)^2)) (Real.sqrt (1 - (d-r)^2)),
      Real.sq_sqrt (sub_nonneg.mpr h₁),Real.sq_sqrt (sub_nonneg.mpr h₂),
      Real.sq_sqrt (sub_nonneg.mpr h₃),Real.sq_sqrt (sub_nonneg.mpr h₄)]
  nlinarith

lemma dd_sign (a b d : ℝ) (h₁ : (d+(a+b))^2 ≤ 1) (h₂ : (d-(a+b))^2 ≤ 1)
    (h₃ : (d+(a-b))^2 ≤ 1) (h₄ : (d-(a-b))^2 ≤ 1) :
    (0 < a*b → 0 < dd a b d) ∧ (a*b < 0 → dd a b d < 0) ∧
    (a*b = 0 → dd a b d = 0) := by
  unfold dd
  refine ⟨fun h => ?_,fun h => ?_,fun h => ?_⟩
  · linarith [pair_strict h₁ h₂ h₃ h₄ (by nlinarith : (a-b)^2 < (a+b)^2)]
  · linarith [pair_strict h₃ h₄ h₁ h₂ (by nlinarith : (a+b)^2 < (a-b)^2)]
  · rcases mul_eq_zero.mp h with h|h
    · subst a
      simp only [zero_add,zero_sub,sub_neg_eq_add,← sub_eq_add_neg]
      ring
    · subst b
      simp

end Rod
end

/-! ## 5. Reflections, measure invariance and frames -/

noncomputable section
namespace Rod

open scoped Pointwise
abbrev Iso := E3 ≃ₗᵢ[ℝ] E3

def turn (A : Iso) (p : S2) : S2 :=
  ⟨A p, by rw [mem_sphere,dist_zero_right,A.norm_map,unitN]⟩

lemma turn_ct (A : Iso) : Continuous (turn A) :=
  (A.continuous.comp continuous_subtype_val).subtype_mk _

lemma turn_inv (A : Iso) (p : S2) : turn A.symm (turn A p) = p :=
  Subtype.ext (A.symm_apply_apply p)

def turnEq (A : Iso) : S2 ≃ᵐ S2 where
  toFun := turn A
  invFun := turn A.symm
  left_inv := turn_inv A
  right_inv p := Subtype.ext (A.apply_symm_apply p)
  measurable_toFun := (turn_ct A).measurable
  measurable_invFun := (turn_ct _).measurable

lemma turn_measure (A : Iso) : MeasurePreserving (turn A) area area := by
  have h := (turn_ct A).measurable
  refine ⟨h,?_⟩
  ext s hs
  rw [Measure.map_apply h hs]
  unfold area
  rw [Measure.toSphere_apply' _ (h hs),Measure.toSphere_apply' _ hs]
  have H : Ioo (0:ℝ) 1 • (Subtype.val '' (turn A ⁻¹' s)) =
      A ⁻¹' (Ioo (0:ℝ) 1 • (Subtype.val '' s)) := by
    ext x
    simp only [mem_preimage,Set.mem_smul,mem_image,exists_exists_and_eq_and]
    constructor
    · rintro ⟨r,hr,p,hp,rfl⟩
      exact ⟨r,hr,turn A p,hp,(map_smul A r (p:E3)).symm⟩
    · rintro ⟨r,hr,p,hp,he⟩
      refine ⟨r,hr,turn A.symm p,?_,?_⟩
      · rwa [show turn A (turn A.symm p) = p from Subtype.ext (A.apply_symm_apply p)]
      · apply A.injective
        rw [map_smul,← he]
        exact congrArg (r • ·) (A.apply_symm_apply p)
  rw [H, A.measurePreserving.measure_preimage_emb A.toHomeomorph.measurableEmbedding]

def axis (a : E3) : Iso := (ℝ ∙ a)ᗮ.reflection
def flipA (a : E3) := turn (axis a)

lemma flip_apply (a : E3) (ha : ‖a‖ = 1) (p : S2) :
    (flipA a p : E3) = (p : E3) - (2 * ⟪a,(p : E3)⟫) • a := by
  change (ℝ ∙ a)ᗮ.reflection (p : E3) = _
  rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply, ha]
  simp [two_smul,mul_smul]

lemma flip_ct (a : E3) : Continuous (flipA a) := turn_ct _

lemma flip_flip (a : E3) (p : S2) : flipA a (flipA a p) = p :=
  Subtype.ext (Submodule.reflection_reflection (ℝ ∙ a)ᗮ (p : E3))

lemma flip_int (a : E3) (g : S2 → ℝ) :
    (∫ p, g (flipA a p) ∂area) = ∫ p, g p ∂area :=
  (turn_measure (axis a)).integral_comp (turnEq _).measurableEmbedding _

lemma ker_flip (a : E3) (p q : S2) : ker (flipA a p) (flipA a q) = ker p q := by
  unfold ker
  rw [show ⟪(flipA a p : E3), (flipA a q : E3)⟫ = _ from (axis a).inner_map_map (p:E3) (q:E3)]

lemma field_flip (a : E3) (f : S2 → ℝ) (p : S2) :
    fieldOf f (flipA a p) = fieldOf (fun q => f (flipA a q)) p := by
  unfold fieldOf
  rw [← flip_int a (fun q => ker (flipA a p) q * f q)]
  simp only [ker_flip]

def coord (u : E3) (p : S2) := ⟪u,(p:E3)⟫

lemma coord_ct (u : E3) : Continuous (coord u) := by
  unfold coord
  fun_prop

def opp (p : S2) : S2 := ⟨-(p:E3), by rw [mem_sphere,dist_zero_right,norm_neg, unitN]⟩

def Sym (f : S2 → ℝ) := ∀ p, f (opp p) = f p

lemma Sym.gibbs_eq (t : ℝ) (f : S2 → ℝ) : Sym (gibbs t f) := by
  have e (p q : S2) : ker (opp p) q = ker p q := by
    simp only [ker,opp,inner_neg_left,neg_sq]
  intro p
  simp only [gibbs,wt,fieldOf,e]

variable {u v w : E3}

lemma flip_coord (hu : ‖u‖ = 1) (p : S2) : coord u (flipA u p) = -coord u p := by
  unfold coord
  rw [flip_apply u hu,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hu]
  ring

lemma flip_other (hu : ‖u‖ = 1) (huv : ⟪u,v⟫ = 0) (p : S2) :
    coord v (flipA u p) = coord v p := by
  unfold coord
  rw [flip_apply u hu,inner_sub_right,real_inner_smul_right,real_inner_comm u v,huv,mul_zero,sub_zero]

lemma flip_fixed (hu : ‖u‖ = 1) {p : S2} (hp : coord u p = 0) : flipA u p = p := by
  apply Subtype.ext
  rw [flip_apply u hu,show ⟪u, (p : E3)⟫ = 0 from hp,mul_zero,zero_smul,sub_zero]

structure Frame (u v w : E3) : Prop where
  a : ‖u‖ = 1
  b : ‖v‖ = 1
  c : ‖w‖ = 1
  ab : ⟪u,v⟫ = 0
  ac : ⟪u,w⟫ = 0
  bc : ⟪v,w⟫ = 0

lemma Frame.rot (h : Frame u v w) : Frame v w u :=
  ⟨h.b,h.c,h.a,h.bc,by rw [real_inner_comm,h.ab],by rw [real_inner_comm,h.ac]⟩

lemma Frame.swap (h : Frame u v w) : Frame v u w :=
  ⟨h.b,h.a,h.c,by rw [real_inner_comm,h.ab],h.bc,h.ac⟩

lemma Frame.expand (h : Frame u v w) (x : E3) :
    ⟪u,x⟫ • u + ⟪v,x⟫ • v + ⟪w,x⟫ • w = x := by
  have onb : Orthonormal ℝ ![u,v,w] := by
    rw [orthonormal_iff_ite]
    intro i j
    have ba := h.swap.ab
    have ca := h.rot.bc
    have cb := h.rot.swap.ab
    fin_cases i <;> fin_cases j <;>
      simp [h.a,h.b,h.c,h.ab,h.ac,h.bc,ba,ca,cb]
  have hs := onb.linearIndependent.span_eq_top_of_card_eq_finrank
    (by simp [E3,finrank_euclideanSpace])
  let B := OrthonormalBasis.mk onb hs.ge
  have e := B.sum_repr x
  simp only [OrthonormalBasis.repr_apply_apply] at e
  simpa [B,OrthonormalBasis.coe_mk,Fin.sum_univ_succ,add_assoc] using e

lemma Frame.flip_pair (h : Frame u v w) (p : S2) :
    flipA u (flipA v p) = opp (flipA w p) := by
  apply Subtype.ext
  change (flipA u (flipA v p) : E3) = -(flipA w p : E3)
  rw [flip_apply u h.a,show ⟪u,(flipA v p:E3)⟫ = ⟪u,(p:E3)⟫ from
    flip_other h.b h.swap.ab p,flip_apply v h.b,flip_apply w h.c]
  have e := h.expand (p:E3)
  rw [mul_smul,mul_smul,mul_smul]
  simp only [two_smul]
  generalize ⟪u,(p:E3)⟫ • u = A, ⟪v,(p:E3)⟫ • v = B,
    ⟪w,(p:E3)⟫ • w = C at e ⊢
  rw [← e]
  abel

end Rod
end

/-! ## 6. Parity components and alignment -/

noncomputable section
namespace Rod

variable {u v w : E3} {f g : S2 → ℝ}

def fixed (u : E3) (f : S2 → ℝ) := ∀ p, f (flipA u p) = f p
def changes (u : E3) (f : S2 → ℝ) := ∀ p, f (flipA u p) = -f p

structure Mode (u v w : E3) (f : S2 → ℝ) : Prop where
  ct : Continuous f
  left : changes u f
  right : changes v f
  last : fixed w f

def middle (u v w : E3) (f : S2 → ℝ) (p : S2) :=
  (f p + f (flipA u p) + f (flipA v p) + f (flipA w p))/4

def wave (u v w : E3) (f : S2 → ℝ) (p : S2) :=
  (f p - f (flipA u p) - f (flipA v p) + f (flipA w p))/4

lemma Frame.pair (h : Frame u v w) (e : Sym f) (p : S2) :
    f (flipA u (flipA v p)) = f (flipA w p) := by
  rw [h.flip_pair, e]

lemma Frame.middle_fixed (h : Frame u v w) (e : Sym f) : fixed u (middle u v w f) := by
  intro p
  unfold middle
  rw [flip_flip,h.swap.pair e,h.rot.rot.pair e]
  ring

lemma middle_rot (u v w : E3) (f : S2 → ℝ) :
    middle v w u f = middle u v w f := by
  funext p
  unfold middle
  ring

lemma Frame.wave_mode (h : Frame u v w) (hf : Continuous f) (e : Sym f) :
    Mode u v w (wave u v w f) := by
  constructor
  · exact (((hf.sub (hf.comp (flip_ct u))).sub (hf.comp (flip_ct v))).add
      (hf.comp (flip_ct w))).div_const 4
  · intro p
    unfold wave
    rw [flip_flip,h.swap.pair e,h.rot.rot.pair e]
    ring
  · intro p
    unfold wave
    rw [h.pair e,flip_flip,h.rot.swap.pair e]
    ring
  · intro p
    unfold wave
    rw [h.rot.rot.swap.pair e,h.rot.pair e,flip_flip]
    ring

lemma middle_ct (hf : Continuous f) (u v w : E3) :
    Continuous (middle u v w f) :=
  (((hf.add (hf.comp (flip_ct u))).add (hf.comp (flip_ct v))).add
    (hf.comp (flip_ct w))).div_const 4

def loc (u v : E3) (p : S2) := coord u p * coord v p

def adj (b a : ℝ) := if 0 ≤ b then |a| else -|a|
def aligned (u v : E3) (f : S2 → ℝ) (p : S2) := adj (loc u v p) (f p)

lemma loc_ct (u v : E3) : Continuous (loc u v) :=
  (coord_ct u).mul (coord_ct v)

lemma Frame.loc_l (h : Frame u v w) : changes u (loc u v) := by
  intro p
  unfold loc
  rw [flip_coord h.a,flip_other h.a h.ab,neg_mul]

lemma Frame.loc_r (h : Frame u v w) : changes v (loc u v) := by
  intro p
  unfold loc
  rw [flip_coord h.b,flip_other h.b h.swap.ab,mul_neg]

lemma Frame.loc_t (h : Frame u v w) : fixed w (loc u v) := by
  intro p
  unfold loc
  rw [flip_other h.c h.rot.bc,flip_other h.c h.rot.swap.ab]

lemma Mode.on_wall (e : Mode u v w f) (h : Frame u v w) (p : S2) (hp : loc u v p = 0) :
    f p = 0 := by
  rcases mul_eq_zero.mp hp with h0|h0
  · have E := e.left p
    rw [flip_fixed h.a h0] at E
    linarith
  · have E := e.right p
    rw [flip_fixed h.b h0] at E
    linarith

lemma adj_odd (x y : ℝ) (h : x = 0 → y = 0) : adj (-x) (-y) = -adj x y := by
  rcases lt_trichotomy x 0 with hx|hx|hx
  · simp [adj, hx.not_ge, (neg_pos.mpr hx).le]
  · simp [adj, hx, h hx]
  · simp [adj, hx.le,(neg_neg_of_pos hx).not_ge]

lemma Mode.align (e : Mode u v w f) (h : Frame u v w) : Mode u v w (aligned u v f) := by
  constructor
  · apply Continuous.if_le e.ct.abs e.ct.abs.neg continuous_const (loc_ct u v)
    intro p hp
    simp [e.on_wall h p hp.symm]
  · intro p
    unfold aligned
    rw [h.loc_l,e.left,adj_odd _ _ (e.on_wall h p)]
  · intro p
    unfold aligned
    rw [h.loc_r,e.right,adj_odd _ _ (e.on_wall h p)]
  · intro p
    unfold aligned
    rw [h.loc_t,e.last]

lemma Mode.zero_avg (e : Mode u v w f) : ∫ p, f p ∂area = 0 := by
  have h := flip_int u f
  have e1 := e.left
  unfold changes at e1
  simp_rw [e1,integral_neg] at h
  linarith

lemma fixed.field {a : E3} (h : fixed a f) : fixed a (fieldOf f) := by
  intro p
  rw [field_flip]
  unfold fixed at h
  simp_rw [h]

lemma changes.field {a : E3} (h : changes a f) : changes a (fieldOf f) := by
  intro p
  rw [field_flip]
  unfold fieldOf
  unfold changes at h
  simp_rw [h,mul_neg,integral_neg]

lemma Mode.field (e : Mode u v w f) : Mode u v w (fieldOf f) :=
  ⟨field_ct (intCont e.ct),e.left.field,e.right.field,e.last.field⟩

lemma vanish_pair {a : E3} (hf : fixed a f) (hg : changes a g) :
    (∫ p, f p * g p ∂area) = 0 := by
  have h := flip_int a (fun p => f p * g p)
  unfold fixed at hf
  unfold changes at hg
  simp_rw [hf,hg,mul_neg,integral_neg] at h
  linarith

lemma zero_form {a : E3} (hf : fixed a f) (hg : changes a g) :
    form f g = 0 := vanish_pair hf hg.field

end Rod
end

/-! ## 7. Preservation of mass and comparison of the entropy -/

noncomputable section
namespace Rod

variable {u v w : E3} {m a b c f : S2 → ℝ}

def join4 (m a b c : S2 → ℝ) (p : S2) := m p+a p+b p+c p

structure Pieces (u v w : E3) (m a b c : S2 → ℝ) : Prop where
  base : Continuous m
  m1 : fixed u m
  m2 : fixed v m
  m3 : fixed w m
  ca : Mode v w u a
  cb : Mode w u v b
  cc : Mode u v w c

lemma Frame.pieces (e : Frame u v w) (hf : Continuous f) (he : Sym f) :
    Pieces u v w (middle u v w f) (wave v w u f) (wave w u v f) (wave u v w f) := by
  refine ⟨middle_ct hf _ _ _,e.middle_fixed he,?_,?_,e.rot.wave_mode hf he,
    e.rot.rot.wave_mode hf he, e.wave_mode hf he⟩
  · rw [← middle_rot u v w]
    exact e.rot.middle_fixed he
  · rw [← middle_rot u v w,← middle_rot v w u]
    exact e.rot.rot.middle_fixed he

lemma split_fun (u v w : E3) (f : S2 → ℝ) :
    join4 (middle u v w f) (wave v w u f) (wave w u v f) (wave u v w f) = f := by
  funext p
  unfold join4 middle wave
  ring

lemma Pieces.ct (P : Pieces u v w m a b c) : Continuous (join4 m a b c) :=
  ((P.base.add P.ca.ct).add P.cb.ct).add P.cc.ct

lemma Pieces.one (P : Pieces u v w m a b c) (p : S2) :
    join4 m a b c (flipA u p) = m p+a p-b p-c p := by
  unfold join4
  rw [P.m1,P.ca.last,P.cb.right,P.cc.left]
  ring

lemma Pieces.two (P : Pieces u v w m a b c) (p : S2) :
    join4 m a b c (flipA v p) = m p-a p+b p-c p := by
  unfold join4
  rw [P.m2,P.ca.left,P.cb.last,P.cc.right]
  ring

lemma Pieces.three (P : Pieces u v w m a b c) (p : S2) :
    join4 m a b c (flipA w p) = m p-a p-b p+c p := by
  unfold join4
  rw [P.m3,P.ca.right,P.cb.left,P.cc.last]
  ring

lemma Pieces.pos (P : Pieces u v w m a b c) (h : ∀ p, 0 < join4 m a b c p) (p : S2) :
    good (m p) (a p) (b p) (c p) :=
  ⟨h p,by rw [← P.one]; apply h,by rw [← P.two]; apply h,by rw [← P.three]; apply h⟩

lemma Pieces.align (P : Pieces u v w m a b c) (e : Frame u v w) :
    Pieces u v w m (aligned v w a) (aligned w u b) (aligned u v c) :=
  ⟨P.base,P.m1,P.m2,P.m3,P.ca.align e.rot,P.cb.align e.rot.rot,P.cc.align e⟩

lemma Pieces.mass (P : Pieces u v w m a b c) :
    (∫ p, join4 m a b c p ∂area) = ∫ p, m p ∂area := by
  have hm := intCont P.base
  have ha := intCont P.ca.ct
  have hb := intCont P.cb.ct
  have hc := intCont P.cc.ct
  change (∫ p, (m+a+b) p + c p ∂area) = _
  rw [integral_add ((hm.add ha).add hb) hc,P.cc.zero_avg,add_zero]
  rw [integral_add' (hm.add ha) hb,P.cb.zero_avg,add_zero,integral_add' hm ha,P.ca.zero_avg,add_zero]

lemma Pieces.entropy (P : Pieces u v w m a b c) :
    Integrable (fun p => quad (m p) (a p) (b p) (c p)) area ∧
    (∫ p, quad (m p) (a p) (b p) (c p) ∂area) = 4 * massH (join4 m a b c) := by
  let h (p : S2) := ent (join4 m a b c p)
  have hi : Continuous h := ent_ct P.ct
  have e : (fun p => quad (m p) (a p) (b p) (c p)) =
    h + (h ∘ flipA u) + (h ∘ flipA v) + (h ∘ flipA w) := by
    funext p
    simp only [quad,Pi.add_apply,Function.comp_apply,h,P.one,P.two,P.three]
    rfl
  rw [e]
  have i := intCont hi
  have j := intCont (hi.comp (flip_ct u))
  have k := intCont (hi.comp (flip_ct v))
  have l := intCont (hi.comp (flip_ct w))
  refine ⟨((i.add j).add k).add l,?_⟩
  rw [integral_add' ((i.add j).add k) l,integral_add' (i.add j) k,integral_add' i j]
  change (∫ p, h p ∂area) + (∫ p, h (flipA u p) ∂area) + (∫ p, h (flipA v p) ∂area) +
    (∫ p, h (flipA w p) ∂area) = 4 * (∫ p, h p ∂area)
  rw [flip_int, flip_int, flip_int]
  ring

lemma adj_pair (x y a : ℝ) (hz : x*y=0 → a=0) :
    adj (x*y) a = if 0 ≤ x then (if 0 ≤ y then |a| else -|a|)
      else (if 0 ≤ y then -|a| else |a|) := by
  by_cases h : x*y=0
  · simp [hz h,adj]
  unfold adj
  split_ifs <;> first | rfl | exfalso; apply h; nlinarith

lemma align4 {m a b c x y z : ℝ} (h : good m a b c)
    (ha : y*z=0 → a=0) (hb : z*x=0 → b=0) (hc : x*y=0 → c=0) :
    good m (adj (y*z) a) (adj (z*x) b) (adj (x*y) c) ∧
    quad m (adj (y*z) a) (adj (z*x) b) (adj (x*y) c) ≤ quad m a b c := by
  have H := abs_quad h
  have H1 : ∀ A B C, good m A B C → quad m A B C ≤ quad m a b c →
      good m (-A) (-B) C ∧ quad m (-A) (-B) C ≤ quad m a b c := by
    intro A B C hp hq
    rw [← neg_neg C, good_ac,quad_ac,good_bc,quad_bc]
    exact ⟨hp,hq⟩
  rw [adj_pair _ _ _ ha,adj_pair _ _ _ hb,adj_pair _ _ _ hc]
  split_ifs <;> first | exact H | exact H1 _ _ _ H.1 H.2 |
    simpa only [good_ac,good_bc,quad_ac,quad_bc] using H

lemma Pieces.ent_cmp (P : Pieces u v w m a b c) (h : Frame u v w)
    (hp : ∀ p, 0 < join4 m a b c p) :
    let g := join4 m (aligned v w a) (aligned w u b) (aligned u v c)
    (∀ p, 0 < g p) ∧ massH g ≤ massH (join4 m a b c) := by
  have E (p : S2) := align4 (x := coord u p) (y := coord v p) (z := coord w p)
    (P.pos hp p) (P.ca.on_wall h.rot p) (P.cb.on_wall h.rot.rot p) (P.cc.on_wall h p)
  refine ⟨fun p => (E p).1.1,?_⟩
  have L := integral_mono (P.align h).entropy.1 P.entropy.1 (fun p => (E p).2)
  rw [(P.align h).entropy.2,P.entropy.2] at L
  exact le_of_mul_le_mul_left L (by norm_num)

lemma form_add (hf : Continuous f) (ha : Continuous a) (hb : Continuous b) :
    form (f+a) b = form f b + form a b := by
  have E := form_lin (intCont hf) (intCont ha) (intCont hb) 1 1
  simp only [one_mul] at E
  exact E

lemma form_plus (hf : Continuous f) (ha : Continuous a) (h : form f a = 0) :
    form (f+a) (f+a) = form f f + form a a := by
  have E := form_quad (intCont hf) (intCont ha) 1 1
  rw [form_symm (intCont ha) (intCont hf), h] at E
  simp only [one_pow,one_mul,mul_zero,add_zero] at E
  exact E

lemma Pieces.energy (P : Pieces u v w m a b c) :
    form (join4 m a b c) (join4 m a b c) =
    form m m + form a a + form b b + form c c := by
  have ha : form m a = 0 := zero_form P.m2 P.ca.left
  have hb : form (m+a) b = 0 := by
    rw [form_add P.base P.ca.ct P.cb.ct, zero_form P.m1 P.cb.right,
      zero_form P.ca.last P.cb.right, add_zero]
  have hc : form (m+a+b) c = 0 := by
    rw [form_add (P.base.add P.ca.ct) P.cb.ct P.cc.ct, form_add P.base P.ca.ct P.cc.ct,
      zero_form P.m1 P.cc.left, zero_form P.ca.last P.cc.left, zero_form P.cb.last P.cc.right,
      add_zero,add_zero]
  change form (m+a+b+c) (m+a+b+c) = _
  rw [form_plus ((P.base.add P.ca.ct).add P.cb.ct) P.cc.ct hc,
     form_plus (P.base.add P.ca.ct) P.cb.ct hb, form_plus P.base P.ca.ct ha]

end Rod
end

/-! ## 8. Interaction comparison and equality -/

noncomputable section
namespace Rod

variable {u v w : E3} {f g : S2 → ℝ}

lemma wave_cont (h : Continuous f) (u v w : E3) :
    Continuous (wave u v w f) :=
  (((h.sub (h.comp (flip_ct u))).sub (h.comp (flip_ct v))).add
    (h.comp (flip_ct w))).div_const _

lemma Mode.pairing (P : Mode u v w f) (h : Continuous g) :
    (∫ p, wave u v w g p * f p ∂area) = ∫ p, g p * f p ∂area := by
  let F (a : E3) (p : S2) := g (flipA a p) * f p
  have hi (a : E3) : Integrable (F a) area :=
    intCont ((h.comp (flip_ct a)).mul P.ct)
  have hm (a : E3) (ha : changes a f) :
      (∫ p, F a p ∂area) = -(∫ p, g p * f p ∂area) := by
    rw [← flip_int a (F a)]
    unfold F
    unfold changes at ha
    simp_rw [flip_flip,ha,mul_neg,integral_neg]
  have hw : (∫ p, F w p ∂area) = ∫ p, g p * f p ∂area := by
    rw [← flip_int w (F w)]
    have hx := P.last
    unfold F
    unfold fixed at hx
    simp_rw [flip_flip,hx]
  let G (p : S2) := g p * f p
  have i : Integrable G area := intCont (h.mul P.ct)
  have E (p : S2) :
      wave u v w g p * f p = (G - F u - F v + F w) p / 4 := by
    simp only [wave, Pi.add_apply,Pi.sub_apply,G,F]
    ring
  simp_rw [E]
  rw [integral_div,integral_add' ((i.sub (hi u)).sub (hi v)) (hi w),
    integral_sub' (i.sub (hi u)) (hi v),integral_sub' i (hi u),hm u P.left,hm v P.right,hw]
  unfold G
  ring

def PosLike (x a : ℝ) : Prop :=
  (0 < x → 0 < a) ∧ (x < 0 → a < 0) ∧ (x = 0 → a = 0)

def projK (u v w : E3) (p q : S2) := wave u v w (ker p) q

lemma ip_sq (p q : S2) : ⟪(p : E3), (q : E3)⟫ ^ 2 ≤ 1 := by
  have e := abs_real_inner_le_norm (p:E3) (q:E3)
  rw [unitN,unitN,one_mul] at e
  simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) e 2

lemma Frame.proj_sign (e : Frame u v w) (p q : S2) :
    PosLike (loc u v p * loc u v q) (projK u v w p q) := by
  let a := coord u p * coord u q
  let b := coord v p * coord v q
  let d := coord w p * coord w q
  have h (x : S2) : ⟪(p:E3),(x:E3)⟫ =
      coord u p * coord u x + coord v p * coord v x + coord w p * coord w x := by
    conv_lhs => rw [← e.expand (p:E3)]
    rw [inner_add_left,inner_add_left,real_inner_smul_left,real_inner_smul_left,
      real_inner_smul_left]
    rfl
  have h₀ : ⟪(p:E3),(q:E3)⟫ = d+(a+b) := by rw [h]; unfold a b d; ring
  have h₁ : ⟪(p:E3),(flipA u q:E3)⟫ = d-(a-b) := by
    rw [h,flip_coord e.a,flip_other e.a e.ab,flip_other e.a e.ac]
    unfold a b d
    ring
  have h₂ : ⟪(p:E3),(flipA v q:E3)⟫ = d+(a-b) := by
    rw [h,flip_coord e.b,flip_other e.b e.swap.ab,flip_other e.b e.bc]
    unfold a b d
    ring
  have h₃ : ⟪(p:E3),(flipA w q:E3)⟫ = -(d-(a+b)) := by
    rw [h,flip_coord e.c,flip_other e.c e.rot.bc,flip_other e.c e.rot.swap.ab]
    unfold a b d
    ring
  have H : projK u v w p q = dd a b d := by
    unfold projK wave ker dd rad
    rw [h₀,h₁,h₂,h₃,neg_sq]
    ring
  have h' := ip_sq p (flipA w q)
  rw [h₃,neg_sq] at h'
  rw [H,show loc u v p*loc u v q = a*b by unfold a b loc; ring]
  exact dd_sign a b d (h₀ ▸ ip_sq p q) h' (h₂ ▸ ip_sq p (flipA v q)) (h₁ ▸ ip_sq p (flipA u q))

lemma PosLike.eq_adj {s t k : ℝ} (e : PosLike (s*t) k) (x y : ℝ) :
    adj s x * (k * adj t y) = |x * (k*y)| := by
  rw [abs_mul, abs_mul k]
  rcases lt_trichotomy s 0 with a|a|a <;> rcases lt_trichotomy t 0 with b|b|b
  · rw [abs_of_pos (e.1 (mul_pos_of_neg_of_neg a b))]
    simp [adj,a.not_ge,b.not_ge]
  · rw [e.2.2 (by simp [b])]
    simp
  · rw [abs_of_neg (e.2.1 (mul_neg_of_neg_of_pos a b))]
    simp [adj,a.not_ge,b.le]
  · rw [e.2.2 (by simp [a])]
    simp
  · rw [e.2.2 (by simp [a])]
    simp
  · rw [e.2.2 (by simp [a])]
    simp
  · rw [abs_of_neg (e.2.1 (mul_neg_of_pos_of_neg a b))]
    simp [adj,a.le,b.not_ge]
  · rw [e.2.2 (by simp [b])]
    simp
  · rw [abs_of_pos (e.1 (mul_pos a b))]
    simp [adj,a.le,b.le]

lemma PosLike.same {s k : ℝ} (e : PosLike s k) (x : ℝ) :
    0 ≤ s*x ↔ 0 ≤ k*x := by
  rcases lt_trichotomy s 0 with a|a|a
  · rw [← neg_mul_neg s x,← neg_mul_neg k x,mul_nonneg_iff_of_pos_left (neg_pos.mpr a),
      mul_nonneg_iff_of_pos_left (neg_pos.mpr (e.2.1 a))]
  · simp [a,e.2.2 a]
  · rw [mul_nonneg_iff_of_pos_left a, mul_nonneg_iff_of_pos_left (e.1 a)]

lemma PosLike.nz {s k : ℝ} (e : PosLike s k) (h : s ≠ 0) : k ≠ 0 := by
  rcases h.lt_or_gt with a|a
  · exact (e.2.1 a).ne
  · exact (e.1 a).ne'

lemma pk_ct (u v w : E3) (p : S2) : Continuous (projK u v w p) :=
  wave_cont (krow p) _ _ _

lemma Mode.proj (P : Mode u v w f) (p : S2) :
    (∫ q, projK u v w p q * f q ∂area) = fieldOf f p :=
  P.pairing (krow p)

def gain (u v w : E3) (f : S2 → ℝ) (p q : S2) :=
  |f p * (projK u v w p q * f q)| - f p * (projK u v w p q * f q)

lemma gain_ct (hf : Continuous f) (u v w : E3) (p : S2) :
    Continuous (gain u v w f p) := by
  have e := (continuous_const (y := f p)).mul ((pk_ct u v w p).mul hf)
  exact e.abs.sub e

def better (u v : E3) (f : S2 → ℝ) (p : S2) :=
  aligned u v f p * fieldOf (aligned u v f) p - f p * fieldOf f p

lemma Mode.integrate_gain (P : Mode u v w f) (e : Frame u v w) (p : S2) :
    (∫ q, gain u v w f p q ∂area) = better u v f p := by
  have i : Integrable (fun q => projK u v w p q * f q) area := intCont ((pk_ct u v w p).mul P.ct)
  have E (q : S2) :
      |f p * (projK u v w p q * f q)| =
      aligned u v f p * (projK u v w p q * aligned u v f q) :=
    ((e.proj_sign p q).eq_adj (f p) (f q)).symm
  unfold gain better
  rw [integral_sub (i.const_mul (f p)).abs (i.const_mul (f p))]
  simp_rw [E,integral_const_mul,(P.align e).proj p,P.proj p]

lemma Mode.improve (P : Mode u v w f) (e : Frame u v w) :
    form f f ≤ form (aligned u v f) (aligned u v f) ∧
    (form (aligned u v f) (aligned u v f) ≤ form f f →
      ∀ p q, 0 ≤ (loc u v p * f p) * (loc u v q * f q)) := by
  have a := (P.align e).ct
  have ca := a.mul (field_ct (intCont a))
  have cf := P.ct.mul (field_ct (intCont P.ct))
  have h : Continuous (better u v f) := ca.sub cf
  have E : (∫ p, better u v f p ∂area) =
      form (aligned u v f) (aligned u v f) - form f f :=
    integral_sub (intCont ca) (intCont cf)
  have hn (p q : S2) : 0 ≤ gain u v w f p q := sub_nonneg.mpr (le_abs_self _)
  have h0 (p : S2) : 0 ≤ better u v f p := by
    rw [← P.integrate_gain e p]
    exact integral_nonneg (hn p)
  have A : 0 ≤ ∫ p, better u v f p ∂area := integral_nonneg h0
  rw [E] at A
  refine ⟨sub_nonneg.mp A,?_⟩
  intro ha p q
  have Y : (∫ p, better u v f p ∂area) = 0 := E.trans (by linarith)
  have Z := eq_of_avg h h0 Y
  have B := eq_of_avg (gain_ct P.ct u v w p) (hn p) ((P.integrate_gain e p).trans (Z p)) q
  unfold gain at B
  have N := (abs_nonneg (f p * (projK u v w p q * f q))).trans_eq (sub_eq_zero.mp B)
  rw [show loc u v p * f p * (loc u v q * f q) =
    (loc u v p*loc u v q)*(f p * f q) by ring,(e.proj_sign p q).same]
  rwa [show projK u v w p q * (f p * f q) = f p * (projK u v w p q * f q) by ring]

end Rod
end

/-! ## 9. Vanishing mixed moments and strictness away from coordinate planes -/

noncomputable section
namespace Rod

variable {u v w : E3} {f a b c m : S2 → ℝ} {t : ℝ}

def Coherent (u v : E3) (f : S2 → ℝ) :=
  ∀ p q, 0 ≤ (loc u v p * f p) * (loc u v q * f q)

lemma Pieces.coherent (P : Pieces u v w m a b c) (F : Frame u v w) (ht : 0 < t)
    (hf : IsDensity (join4 m a b c)) (hp : ∀ p, 0 < join4 m a b c p)
    (hm : Best t (join4 m a b c)) : Coherent u v c := by
  have Q := P.align F
  have E := P.ent_cmp F hp
  have d := dens_ct Q.ct E.1 (Q.mass.trans (P.mass.symm.trans hf.2.2.2))
  have L := compare hf hm d (intCont (ent_ct Q.ct))
  unfold value at L
  rw [P.energy,Q.energy] at L
  have A := P.ca.improve F.rot
  have B := P.cb.improve F.rot.rot
  have C := P.cc.improve F
  apply C.2
  have h := mul_le_mul_of_nonneg_left E.2 ht.le
  unfold massH at h
  linarith only [L, A.1, B.1, h]

structure Stable (t : ℝ) (f : S2 → ℝ) : Prop where
  ct : Continuous f
  ev : Sym f
  dens : IsDensity f
  pos : ∀ p, 0 < f p
  temp : 0 < t
  best : Best t f

lemma Stable.coherent (H : Stable t f) (F : Frame u v w) :
    Coherent u v (wave u v w f) := by
  apply (F.pieces H.ct H.ev).coherent F H.temp
  · rw [split_fun]
    exact H.dens
  · rw [split_fun]
    exact H.pos
  · rw [split_fun]
    exact H.best

def mom (f : S2 → ℝ) (u v : E3) := ∫ p, loc u v p * f p ∂area

lemma Frame.mom_wave (F : Frame u v w) (hc : Continuous f) :
    mom (wave u v w f) u v = mom f u v := by
  have M : Mode u v w (loc u v) := ⟨loc_ct u v, F.loc_l, F.loc_r, F.loc_t⟩
  unfold mom
  simp_rw [mul_comm (loc u v _)]
  exact M.pairing hc

lemma Stable.zero (H : Stable t f) (F : Frame u v w) (hz : mom f u v = 0)
    (p : S2) : wave u v w f p = 0 := by
  have C := H.coherent F
  have P := F.wave_mode H.ct H.ev
  let g (q : S2) := loc u v q * wave u v w f q
  have D : Continuous g := (loc_ct u v).mul P.ct
  have I : (∫ q, g q ∂area) = 0 := (F.mom_wave H.ct).trans hz
  have J : (∫ q, g p * g q ∂area) = 0 := by rw [integral_const_mul,I,mul_zero]
  have L : Continuous (fun q => g p * g q) := continuous_const.mul D
  have A := eq_of_avg L (C p) J p
  have B : loc u v p * wave u v w f p = 0 := (mul_eq_zero.mp A).elim id id
  exact (mul_eq_zero.mp B).elim (P.on_wall F p) id

lemma Coherent.trivial_of_field (C : Coherent u v f) (P : Mode u v w f) (F : Frame u v w)
    {p : S2} (hp : loc u v p ≠ 0) (hz : fieldOf f p = 0) (r : S2) : f r = 0 := by
  by_cases hr : loc u v r = 0
  · exact P.on_wall F r hr
  let s := loc u v p * (loc u v r * f r)
  have hn (q : S2) : 0 ≤ s * (projK u v w p q * f q) := by
    rw [mul_left_comm,← (F.proj_sign p q).same]
    rw [show loc u v p * loc u v q * (s * f q) =
      loc u v p ^ 2 * ((loc u v r * f r) * (loc u v q * f q)) by unfold s; ring]
    exact mul_nonneg (sq_nonneg _) (C r q)
  have I : (∫ q, s * (projK u v w p q * f q) ∂area) = 0 := by
    rw [integral_const_mul,P.proj p,hz,mul_zero]
  have L : Continuous (fun q => s * (projK u v w p q * f q)) :=
    continuous_const.mul ((pk_ct u v w p).mul P.ct)
  have B := eq_of_avg L hn I r
  by_contra hb
  exact mul_ne_zero (mul_ne_zero hp (mul_ne_zero hr hb))
    (mul_ne_zero ((F.proj_sign p r).nz (mul_ne_zero hp hr)) hb) B

lemma Stable.mom_of_field (H : Stable t f) (F : Frame u v w)
    {p : S2} (hp : loc u v p ≠ 0) (hz : fieldOf (wave u v w f) p = 0) : mom f u v = 0 := by
  have B := (H.coherent F).trivial_of_field (F.wave_mode H.ct H.ev) F hp hz
  rw [← F.mom_wave H.ct]
  simp [mom, B]

end Rod
end

/-! ## 10. Propagation by the Gibbs equation -/

noncomputable section
namespace Rod

variable {u v w : E3} {f : S2 → ℝ} {t : ℝ}

lemma wave_field (hc : Continuous f) (u v w : E3) (p : S2) :
    fieldOf (wave u v w f) p = wave u v w (fieldOf f) p := by
  let F (a : E3) (q : S2) := ker p q * f (flipA a q)
  have hi (a : E3) : Integrable (F a) area :=
    intCont ((krow p).mul (hc.comp (flip_ct a)))
  let G (q : S2) := ker p q * f q
  have i : Integrable G area := intCont ((krow p).mul hc)
  have E (q : S2) :
      ker p q * wave u v w f q = (G - F u - F v + F w) q / 4 := by
    simp only [wave, Pi.add_apply, Pi.sub_apply, G, F]
    ring
  unfold wave
  simp only [field_flip]
  change (∫ q, ker p q * wave u v w f q ∂area) = _
  simp_rw [E]
  rw [integral_div,integral_add' ((i.sub (hi u)).sub (hi v)) (hi w),
    integral_sub' (i.sub (hi u)) (hi v),integral_sub' i (hi u)]
  rfl

lemma Stable.point (H : Stable t f) (p : S2) :
    f p = Real.exp (fieldOf f p / t) / part t f := by
  have eg := (H.ct.ae_eq_iff_eq area (gibbs_ct t H.dens.2.2.1)).mp
    (gibbs_ae H.temp H.dens H.best)
  exact congrFun eg p

lemma Stable.inj (H : Stable t f) {p q : S2} (h : f p = f q) :
    fieldOf f p = fieldOf f q := by
  rw [H.point p,H.point q] at h
  apply (div_left_inj' H.temp.ne').mp
  apply Real.exp_injective
  exact (div_left_inj' (part_pos t H.dens).ne').mp h

lemma Stable.factor (H : Stable t f) (p q r s : S2)
    (a : f p - f q - f r + f s = 0)
    (b : fieldOf f p - fieldOf f q - fieldOf f r + fieldOf f s = 0) :
    fieldOf f p = fieldOf f q ∨ fieldOf f p = fieldOf f r := by
  have c : f p * f s = f q * f r := by
    rw [H.point p,H.point q,H.point r,H.point s,div_mul_div_comm,div_mul_div_comm,
      ← Real.exp_add,← Real.exp_add,← add_div,← add_div,
      show fieldOf f p + fieldOf f s = fieldOf f q + fieldOf f r by linarith]
  have d : (f p - f q) * (f p - f r) = 0 := by
    linear_combination f p * a - c
  exact (mul_eq_zero.mp d).imp (fun h => H.inj (sub_eq_zero.mp h))
    (fun h => H.inj (sub_eq_zero.mp h))

def dir (x : E3) := ‖x‖⁻¹ • x

lemma dir_norm {x : E3} (h : x ≠ 0) : ‖dir x‖ = 1 := by
  rw [dir,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)

lemma Frame.full (F : Frame u v w) :
    ∃ p : S2, coord u p ≠ 0 ∧ coord v p ≠ 0 ∧ coord w p ≠ 0 := by
  let x := u + v + w
  have a : ⟪u,x⟫ = 1 := by simp [x,inner_add_right,F.ab,F.ac,F.a]
  have b : ⟪v,x⟫ = 1 := by simp [x,inner_add_right,F.swap.ab,F.bc,F.b]
  have c : ⟪w,x⟫ = 1 := by
    simp [x,inner_add_right,F.rot.bc,F.rot.swap.ab,F.c]
  have hx : x ≠ 0 := by intro h; simp [h] at a
  refine ⟨⟨dir x,by rw [mem_sphere,dist_zero_right,dir_norm hx]⟩,?_⟩
  simp [coord,dir,real_inner_smul_right,a,b,c,hx]

lemma Stable.propagate (H : Stable t f) (F : Frame u v w) (hz : mom f u v = 0) :
    mom f v w = 0 ∨ mom f w u = 0 := by
  obtain ⟨p,hu,hv,hw⟩ := F.full
  have a := H.zero F hz p
  have b : wave u v w (fieldOf f) p = 0 := by
    rw [← wave_field H.ct]
    simp [fieldOf,H.zero F hz]
  unfold wave at a b
  have a' := (div_eq_zero_iff.mp a).resolve_right (by norm_num)
  have b' := (div_eq_zero_iff.mp b).resolve_right (by norm_num)
  rcases H.factor p (flipA u p) (flipA v p) (flipA w p) a' b' with e|e
  · right
    apply H.mom_of_field F.rot.rot (p := p) (mul_ne_zero hw hu)
    rw [wave_field H.ct]
    unfold wave
    linarith only [e,b']
  · left
    apply H.mom_of_field F.rot (p := p) (mul_ne_zero hv hw)
    rw [wave_field H.ct]
    unfold wave
    linarith only [e,b']

end Rod
end

/-! ## 11. The second-moment tensor and a test in each frame -/

noncomputable section
namespace Rod

variable {u v w : E3} {f : S2 → ℝ} {t : ℝ}

def column (f : S2 → ℝ) (x : E3) (p : S2) : E3 :=
  (coord x p * f p) • (p : E3)

lemma column_int (hc : Continuous f) (x : E3) : Integrable (column f x) area := by
  have c : Continuous (column f x) := ((coord_ct x).mul hc).smul continuous_subtype_val
  exact c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

def tensor (hc : Continuous f) : E3 →ₗ[ℝ] E3 where
  toFun x := ∫ p, column f x p ∂area
  map_add' x y := by
    have e : column f (x + y) = column f x + column f y := by
      funext p
      simp only [column,coord,inner_add_left,add_mul,add_smul,Pi.add_apply]
    rw [e,integral_add' (column_int hc x) (column_int hc y)]
  map_smul' a x := by
    have e : column f (a • x) = a • column f x := by
      funext p
      simp only [column,coord,real_inner_smul_left,mul_assoc,mul_smul,Pi.smul_apply]
    simp only [e,Pi.smul_apply,integral_smul,RingHom.id_apply]

lemma tensor_mom (hc : Continuous f) (u v : E3) :
    ⟪u,tensor hc v⟫ = mom f u v := by
  change (innerSL ℝ u) (∫ p, column f v p ∂area) = _
  rw [← (innerSL ℝ u).integral_comp_comm (column_int hc v)]
  apply integral_congr_ae
  filter_upwards with p
  simp only [column,innerSL_apply_apply,loc,coord,real_inner_smul_right]
  ring

lemma mom_comm (f : S2 → ℝ) (u v : E3) : mom f u v = mom f v u := by
  unfold mom loc
  simp_rw [mul_comm (coord u _) (coord v _)]

lemma tensor_symm (hc : Continuous f) : (tensor hc).IsSymmetric := by
  intro x y
  rw [real_inner_comm y (tensor hc x),tensor_mom,tensor_mom,mom_comm]

lemma dim3 : Module.finrank ℝ E3 = 3 := by simp [E3,finrank_euclideanSpace]

lemma complete_frame (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (h : ⟪u,v⟫ = 0) :
    ∃ w, Frame u v w := by
  classical
  let S : Finset E3 := {u,v}
  let K := Submodule.span ℝ (↑S : Set E3)
  have d : Module.finrank ℝ K ≤ 2 := by
    have e : S.card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
    exact (finrank_span_finset_le_card S).trans e
  have e := K.finrank_add_finrank_orthogonal
  rw [dim3] at e
  have k : Kᗮ ≠ ⊥ := by
    intro h0
    rw [h0] at e
    simp at e
    omega
  obtain ⟨x,hx,h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot k
  have cx := (K.mem_orthogonal x).mp hx
  refine ⟨dir x,hu,hv,dir_norm h0,h,?_,?_⟩
  · rw [dir,real_inner_smul_right,cx u (Submodule.subset_span (by simp [S])), mul_zero]
  · rw [dir,real_inner_smul_right,cx v (Submodule.subset_span (by simp [S])), mul_zero]

def Along (T : E3 →ₗ[ℝ] E3) (x : E3) := ∃ a : ℝ, T x = a • x

lemma Frame.along (F : Frame u v w) (hc : Continuous f)
    (h : mom f u v = 0) (k : mom f w u = 0) : Along (tensor hc) u := by
  have e := F.expand (tensor hc u)
  rw [tensor_mom,tensor_mom,tensor_mom,mom_comm f v u,h,k,zero_smul,zero_smul,
    add_zero,add_zero] at e
  exact ⟨_,e.symm⟩

lemma Stable.dichotomy (H : Stable t f) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (h : ⟪u,v⟫ = 0) (k : ⟪u, tensor H.ct v⟫ = 0) :
    Along (tensor H.ct) u ∨ Along (tensor H.ct) v := by
  obtain ⟨w,F⟩ := complete_frame hu hv h
  rw [tensor_mom] at k
  rcases H.propagate F k with h'|h'
  · right
    apply F.rot.along H.ct h' k
  · left
    exact F.along H.ct k h'

lemma exists_diag (hc : Continuous f) :
    ∃ (u v w : E3) (a b c : ℝ), Frame u v w ∧ tensor hc u = a • u ∧
      tensor hc v = b • v ∧ tensor hc w = c • w := by
  let H := tensor_symm hc
  let B := H.eigenvectorBasis dim3
  let l := H.eigenvalues dim3
  refine ⟨B 0,B 1,B 2,l 0,l 1,l 2,?_,?_,?_,?_⟩
  · have O := B.orthonormal
    refine ⟨O.1 _,O.1 _,O.1 _,O.2 ?_,O.2 ?_,O.2 ?_⟩ <;> decide
  · simp [B,l]
  · simp [B,l]
  · simp [B,l]

end Rod
end

/-! ## 12. The repeated eigenvalue -/

noncomputable section
namespace Rod

variable {u v w x y : E3} {a b c : ℝ} {f : S2 → ℝ} {t : ℝ} {T : E3 →ₗ[ℝ] E3}

lemma Along.agree (h : Along T x) (hs : T.IsSymmetric) (hu : T u = a • u)
    (hv : T v = b • v) (hx : ⟪u,x⟫ ≠ 0) (hy : ⟪v,x⟫ ≠ 0) : a = b := by
  obtain ⟨d,hd⟩ := h
  have U := hs u x
  have V := hs v x
  rw [hu,hd,real_inner_smul_left,real_inner_smul_right] at U
  rw [hv,hd,real_inner_smul_left,real_inner_smul_right] at V
  exact (mul_right_cancel₀ hx U).trans (mul_right_cancel₀ hy V).symm

lemma Along.unscale (h : Along T (dir x)) (hx : x ≠ 0) : Along T x := by
  obtain ⟨d,hd⟩ := h
  refine ⟨d,?_⟩
  rw [dir,map_smul,smul_comm d] at hd
  exact smul_right_injective _ (inv_ne_zero (norm_ne_zero_iff.mpr hx)) hd

lemma Stable.crossed (H : Stable t f) (hx : x ≠ 0) (hy : y ≠ 0) (h : ⟪x,y⟫ = 0)
    (k : ⟪x, tensor H.ct y⟫ = 0) : Along (tensor H.ct) x ∨ Along (tensor H.ct) y := by
  have U : ⟪dir x,dir y⟫ = 0 := by
    rw [dir,dir,real_inner_smul_left,real_inner_smul_right,h,mul_zero,mul_zero]
  have V : ⟪dir x,tensor H.ct (dir y)⟫ = 0 := by
    rw [dir,dir,map_smul,real_inner_smul_left,real_inner_smul_right,k,mul_zero,mul_zero]
  exact (H.dichotomy (dir_norm hx) (dir_norm hy) U V).imp
    (fun e => e.unscale hx) (fun e => e.unscale hy)

lemma Frame.entries (F : Frame u v w) (a b c : ℝ) :
    let y := a • u + b • v + c • w
    ⟪u,y⟫ = a ∧ ⟪v,y⟫ = b ∧ ⟪w,y⟫ = c := by
  simp [inner_add_right,real_inner_smul_right,F.a,F.b,F.c,F.ab,F.ac,F.bc,
    F.swap.ab,F.rot.bc,F.rot.swap.ab]

lemma Stable.repeated (H : Stable t f) (F : Frame u v w)
    (hu : tensor H.ct u = a • u) (hv : tensor H.ct v = b • v)
    (hw : tensor H.ct w = c • w) : a = b ∨ b = c ∨ c = a := by
  by_cases hbc : b = c
  · exact Or.inr (Or.inl hbc)
  by_cases hca : c = a
  · exact Or.inr (Or.inr hca)
  let x := (1 : ℝ) • u + (1 : ℝ) • v + (1 : ℝ) • w
  let y := (b-c) • u + (c-a) • v + (a-b) • w
  obtain ⟨xu,xv,xw⟩ := F.entries 1 1 1
  obtain ⟨yu,yv,yw⟩ := F.entries (b-c) (c-a) (a-b)
  have xu' : ⟪u,x⟫ ≠ 0 := xu.trans_ne one_ne_zero
  have xv' : ⟪v,x⟫ ≠ 0 := xv.trans_ne one_ne_zero
  have yu' : ⟪u,y⟫ ≠ 0 := yu.trans_ne (sub_ne_zero.mpr hbc)
  have yv' : ⟪v,y⟫ ≠ 0 := yv.trans_ne (sub_ne_zero.mpr hca)
  have hx : x ≠ 0 := by intro he; apply xu'; rw [he,inner_zero_right]
  have hy : y ≠ 0 := by intro he; apply yu'; rw [he,inner_zero_right]
  have h : ⟪x,y⟫ = 0 := by
    unfold x y
    rw [inner_add_left,inner_add_left,real_inner_smul_left,real_inner_smul_left,
      real_inner_smul_left,yu,yv,yw]
    ring
  have k : ⟪x, tensor H.ct y⟫ = 0 := by
    rw [← tensor_symm H.ct x y]
    unfold x y
    simp only [one_smul,map_add,hu,hv,hw,inner_add_left,real_inner_smul_left,yu,yv,yw]
    ring
  left
  rcases H.crossed hx hy h k with A|A
  · exact A.agree (tensor_symm H.ct) hu hv xu' xv'
  · exact A.agree (tensor_symm H.ct) hu hv yu' yv'

lemma eigenspace (F : Frame u v w) (hu : T u = a • u) (hv : T v = a • v)
    (x : E3) (h : ⟪w,x⟫ = 0) : Along T x := by
  have e := F.expand x
  rw [h,zero_smul,add_zero] at e
  refine ⟨a,?_⟩
  rw [← e,map_add,map_smul,map_smul,hu,hv,smul_add,smul_comm a,smul_comm a ⟪v,x⟫]

lemma Stable.axis (H : Stable t f) :
    ∃ e : E3, ‖e‖ = 1 ∧ ∀ x : E3, ⟪e,x⟫ = 0 → Along (tensor H.ct) x := by
  obtain ⟨u,v,w,a,b,c,F,hu,hv,hw⟩ := exists_diag H.ct
  rcases H.repeated F hu hv hw with e|e|e
  · exact ⟨w,F.c,eigenspace F hu (e.symm ▸ hv)⟩
  · exact ⟨u,F.a,eigenspace F.rot hv (e.symm ▸ hw)⟩
  · exact ⟨v,F.b,eigenspace F.rot.rot hw (e.symm ▸ hu)⟩

end Rod
end

/-! ## 13. Reflection symmetry and the original density -/

noncomputable section
namespace Rod

variable {u v w x : E3} {f : S2 → ℝ} {t : ℝ}

lemma Stable.fixed (H : Stable t f) (F : Frame u v w) (h : Along (tensor H.ct) u) :
    fixed u f := by
  obtain ⟨d,hd⟩ := h
  have a : mom f u v = 0 := by
    rw [mom_comm,← tensor_mom H.ct,hd,real_inner_smul_right,F.swap.ab,mul_zero]
  have b : mom f w u = 0 := by
    rw [← tensor_mom H.ct,hd,real_inner_smul_right,F.rot.bc,mul_zero]
  intro p
  have A := H.zero F a p
  have B := H.zero F.rot.rot b p
  unfold wave at A B
  linarith only [A,B]

lemma reflect_between {p q : S2} (h : p ≠ q) :
    flipA (dir ((p:E3) - (q:E3))) p = q := by
  let x := (p:E3) - (q:E3)
  have hx : x ≠ 0 := sub_ne_zero.mpr fun e => h (Subtype.ext e)
  have hn := norm_ne_zero_iff.mpr hx
  have e : 2 * ⟪x,(p:E3)⟫ = ‖x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [x,inner_sub_right,inner_sub_left,real_inner_self_eq_norm_sq,unitN,
      real_inner_comm (p:E3) (q:E3)]
    ring
  have A : 2 * ⟪dir x,(p:E3)⟫ * ‖x‖⁻¹ = 1 := by
    rw [dir,real_inner_smul_left]
    field_simp
    linarith only [e]
  apply Subtype.ext
  rw [flip_apply _ (dir_norm hx)]
  rw [show (2 * ⟪dir x,(p:E3)⟫) • dir x = x by
    change (2 * ⟪dir x,(p:E3)⟫) • (‖x‖⁻¹ • x) = x
    rw [← mul_smul,A,one_smul]]
  exact sub_sub_cancel _ _

lemma Stable.fibers (H : Stable t f) :
    ∃ e : S2, ∀ p q : S2, ⟪(p:E3),(e:E3)⟫ = ⟪(q:E3),(e:E3)⟫ → f p = f q := by
  obtain ⟨e,he,K⟩ := H.axis
  refine ⟨⟨e,by rw [mem_sphere,dist_zero_right,he]⟩,?_⟩
  intro p q hp
  change ⟪(p:E3),e⟫ = ⟪(q:E3),e⟫ at hp
  by_cases h : p = q
  · rw [h]
  let x := (p:E3) - (q:E3)
  have hx : x ≠ 0 := sub_ne_zero.mpr fun g => h (Subtype.ext g)
  have B : ⟪dir x,e⟫ = 0 := by
    rw [dir,real_inner_smul_left,show ⟪x,e⟫ = 0 by
      unfold x; rw [inner_sub_left,hp,sub_self],mul_zero]
  obtain ⟨z,F⟩ := complete_frame (dir_norm hx) he B
  have A := H.fixed F (K (dir x) (by rw [real_inner_comm,B])) p
  rw [reflect_between h] at A
  exact A.symm

lemma Stable.uniaxial (H : Stable t f) :
    ∃ (e : S2) (g : ℝ → ℝ), ∀ p : S2, f p = g ⟪(p:E3),(e:E3)⟫ := by
  classical
  obtain ⟨e,E⟩ := H.fibers
  let Q (a : ℝ) (q : S2) := ⟪(q:E3),(e:E3)⟫ = a
  let g (a : ℝ) := if h : ∃ q, Q a q then f h.choose else 0
  refine ⟨e,g,?_⟩
  intro p
  have h : ∃ q, Q ⟪(p:E3),(e:E3)⟫ q := ⟨p,rfl⟩
  unfold g
  rw [dif_pos h]
  exact E _ _ h.choose_spec.symm

lemma result (ht : 0 < t) (hf : IsDensity f) (hm : Best t f) : IsAxisymmetric f := by
  have H : Stable t (gibbs t f) :=
    ⟨gibbs_ct t hf.2.2.1, Sym.gibbs_eq t f, gibbs_dens t hf, gibbs_pos t hf, ht,
      best_gibbs ht hf hm⟩
  obtain ⟨e,g,E⟩ := H.uniaxial
  refine ⟨e,g,?_⟩
  filter_upwards [gibbs_ae ht hf hm] with p hp
  exact hp.trans (E p)

end Rod
end

theorem OMA.solution : type_of% @OMA.S_onsager_rod_fluid_minimisers_are_uniaxial.main := by
  intro τ ht ρ hf hm
  exact Rod.result ht hf hm
