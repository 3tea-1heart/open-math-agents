import OMAStatements.S_mo_346737
import Mathlib

/-!
# The low-threshold obstruction for symbolic powers

Credit: @PythonProgrammer77.
H1 is the fixed ideal theorem on a smooth complex affine chart.
H2 asks for local power containments above the discrepancy cutoff,
inspired by the extraction argument in Proposition 5.11 by C. Xu
in Z. Li, arXiv:2003.11717.
H3 excludes a sequence in the low range where every stalk fails
power control and every polynomial is zero everywhere or nonzero
on a tail. This is the remaining geometric difficulty.
-/

namespace OMA.R_mo_346737_R2

open OMA.S_mo_346737 MvPolynomial Set Filter Topology MeasureTheory
open scoped ENNReal

def H1 : Prop :=
  ∀ (N n : ℕ) (J : Equations N),
    (∀ x ∈ zeroLocus ℂ J, ∃ U φ, Coordinates J x n U φ) →
    ∀ (m r : ℕ) (F : Fin r → Forms N), 0 < m →
    let S := zeroLocus ℂ J
    let v := fun x => sSup {a : ℝ≥0∞ | ∃ s : ℝ, 0 < s ∧ IntegrableAt n J x F s ∧
      a = ENNReal.ofReal (m*s)}
    (v '' S).Finite ∧ ∀ b, ∀ x ∈ S, b < v x → ∃ p : Forms N, eval x p ≠ 0 ∧
      ∀ y ∈ S, v y ≤ b → eval y p = 0

def H2 : Prop :=
  ∀ (N n c : ℕ) (I Y : Equations N), 4 ≤ n → c ≤ n →
    ProjectiveIntegral I n → ProjectiveIntegral Y (n - c) → I ≤ Y →
    (∀ j : Fin N, ∀ x ∈ zeroLocus ℂ (patch I j),
      ∃ U φ, Coordinates (patch I j) x n U φ) →
    ∀ j : Fin N,
    let J := patch I j
    let P := patch Y j
    let S := zeroLocus ℂ J
    0 < c → ∀ x ∈ S ∩ zeroLocus ℂ P,
      ENNReal.ofReal (((c:ℝ)-1)/c) < Threshold n c J P x →
      ∃ (d r : ℕ) (F : Fin r → Forms N), 0 < d ∧
        (∀ f, f ∈ Ideal.span (range F) ↔ Symbolic J P (c*d) f) ∧
        ∀ m : ℕ, 0 < m → ∀ f, Symbolic J P (c*m) f →
          ∃ g : Forms N, eval x g ≠ 0 ∧ g * f^d ∈ J ⊔ Ideal.span (range F) ^ m

def H3 : Prop :=
  ∀ (N n c : ℕ) (I Y : Equations N), 4 ≤ n → c ≤ n →
    ProjectiveIntegral I n → ProjectiveIntegral Y (n - c) → I ≤ Y →
    (∀ j : Fin N, ∀ x ∈ zeroLocus ℂ (patch I j),
      ∃ U φ, Coordinates (patch I j) x n U φ) →
    ∀ j : Fin N,
    let J := patch I j
    let P := patch Y j
    let S := zeroLocus ℂ J
    2 ≤ c → ¬ ∃ u : ℕ → Coord N, (∀ i, u i ∈ S ∩ zeroLocus ℂ P) ∧
      StrictMono (fun i => Threshold n c J P (u i)) ∧
      (∀ p : Forms N, ∀ i, ((fun x => eval x p) ∘ u) i ≠ 0 →
        ∀ᶠ j in atTop, ((fun x => eval x p) ∘ u) j ≠ 0) ∧
      (∀ i, ∀ (d r : ℕ) (F : Fin r → Forms N), 0 < d →
        (∀ f, f ∈ Ideal.span (range F) ↔ Symbolic J P (c*d) f) →
        ¬ ∀ m : ℕ, 0 < m → ∀ f, Symbolic J P (c*m) f →
          ∃ g : Forms N, (eval ∘ u) i g ≠ 0 ∧ g * f^d ∈ J ⊔ Ideal.span (range F) ^ m) ∧
      (∀ i, Threshold n c J P (u i) < ENNReal.ofReal (((c:ℝ)-1)/c))

section
variable {N r : ℕ} {F : Fin r → Forms N} {x : Coord N}

lemma bounded_add {g : Coord N → ℝ} {a b : Forms N}
    (ha : ∃ C : ℝ, 0 < C ∧ ∀ᶠ y in 𝓝 x, ‖eval y a‖^2 ≤ C*g y)
    (hb : ∃ C : ℝ, 0 < C ∧ ∀ᶠ y in 𝓝 x, ‖eval y b‖^2 ≤ C*g y) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ y in 𝓝 x, ‖eval y (a+b)‖^2 ≤ C*g y := by
  obtain ⟨A,hA,ha⟩ := ha
  obtain ⟨B,hB,hb⟩ := hb
  refine ⟨2*(A+B),by positivity,?_⟩
  filter_upwards [ha,hb] with y hy hz
  rw [map_add]
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans
  nlinarith [sq_nonneg (‖eval y a‖-‖eval y b‖)]

lemma bounded_eval (a : Forms N) (x : Coord N) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ y in 𝓝 x, ‖eval y a‖^2 ≤ C := by
  refine ⟨‖eval x a‖^2+1,by positivity,?_⟩
  exact (((continuous_eval a).norm.pow 2).continuousAt.eventually_lt continuousAt_const
    (by exact lt_add_one _)).mono (fun _ h => h.le)

lemma bounded_ideal {a : Forms N} (ha : a ∈ Ideal.span (range F)) (x : Coord N) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ y in 𝓝 x,
      ‖eval y a‖^2 ≤ C*(∑ j, ‖eval y (F j)‖^2) := by
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨i,rfl⟩ := ha
    refine ⟨1,one_pos,Eventually.of_forall fun y => ?_⟩
    rw [one_mul]
    exact Finset.single_le_sum (f := fun j => ‖eval y (F j)‖^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  | zero => exact ⟨1,one_pos,Eventually.of_forall fun y => by simp; positivity⟩
  | add _ _ _ _ ha hb => exact bounded_add ha hb
  | smul b a _ ha =>
    obtain ⟨A,hA,ha⟩ := ha
    obtain ⟨B,hB,hb⟩ := bounded_eval b x
    refine ⟨B*A,by positivity,?_⟩
    filter_upwards [ha,hb] with y hy hz
    rw [smul_eq_mul,map_mul,norm_mul,mul_pow,mul_assoc]
    exact mul_le_mul hz hy (sq_nonneg _) hB.le

lemma bounded_power (k : ℕ) {a : Forms N} (ha : a ∈ Ideal.span (range F) ^ k) (x : Coord N) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ y in 𝓝 x,
      ‖eval y a‖^2 ≤ C*(∑ j, ‖eval y (F j)‖^2)^k := by
  induction k generalizing a with
  | zero => simpa using bounded_eval a x
  | succ k ih =>
    rw [pow_succ] at ha
    refine Submodule.mul_induction_on ha ?_ (fun _ _ h₁ h₂ => bounded_add h₁ h₂)
    intro p hp q hq
    obtain ⟨A,hA,ha⟩ := ih hp
    obtain ⟨B,hB,hb⟩ := bounded_ideal hq x
    refine ⟨A*B,by positivity,?_⟩
    filter_upwards [ha,hb] with y hy hz
    rw [map_mul,norm_mul,mul_pow,pow_succ _ k,mul_mul_mul_comm A B]
    exact mul_le_mul hy hz (sq_nonneg _) (by positivity)
end

section
variable {N r t : ℕ} {F : Fin r → Forms N} {x : Coord N} {G : Fin t → Forms N}

lemma negative_power {a b C : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 < C)
    {l k : ℕ} (hl : 0 < l) {s : ℝ} (hs : 0 < s) (h : a^l ≤ C*b^k) :
    (ENNReal.ofReal b)^(-((k:ℝ)*s/l)) ≤
      (ENNReal.ofReal C)^(s/l) * (ENNReal.ofReal a)^(-s) := by
  have e := ENNReal.ofReal_le_ofReal h
  rw [ENNReal.ofReal_pow ha, ENNReal.ofReal_mul hc.le, ENNReal.ofReal_pow hb] at e
  have hp : 0 < s/l := by positivity
  have h' := ENNReal.rpow_le_rpow e hp.le
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le, ← ENNReal.rpow_natCast,
    ← ENNReal.rpow_natCast,← ENNReal.rpow_mul,← ENNReal.rpow_mul,
    show (l:ℝ)*(s/l)=s by field_simp,← mul_div_assoc] at h'
  rw [ENNReal.rpow_neg, ENNReal.rpow_neg]
  let D := (ENNReal.ofReal C)^(s/l)
  have hd : D ≠ 0 :=
    (ENNReal.rpow_pos_of_nonneg (ENNReal.ofReal_pos.mpr hc) hp.le).ne'
  have ht : D ≠ ⊤ := (ENNReal.rpow_lt_top_of_nonneg hp.le ENNReal.ofReal_ne_top).ne
  have hinv := ENNReal.inv_le_inv.mpr h'
  have hv := mul_le_mul_right hinv D
  rw [ENNReal.mul_inv (Or.inl hd) (Or.inl ht),← mul_assoc,ENNReal.mul_inv_cancel hd ht,one_mul] at hv
  exact hv
end

section
variable {N n r t : ℕ} {F : Fin r → Forms N} {x : Coord N} {G : Fin t → Forms N}
  {J : Equations N}

lemma cut_chart {U : Set (Coord n)} {φ : Coord n → Coord N}
    (h : Coordinates J x n U φ) {W : Set (Coord N)} (hw : IsOpen W) (hx : x ∈ W) :
    Coordinates J x n (U ∩ φ ⁻¹' W) φ := by
  obtain ⟨hu,h0,hφ,ha,V,ψ,hv,hb,hc,hd⟩ := h
  refine ⟨ha.continuousOn.isOpen_inter_preimage hu hw,⟨h0,by simpa [hφ]⟩,hφ,
    ha.mono inter_subset_left,V ∩ W,ψ,hv.inter hw,hb.mono inter_subset_left,?_,
    hd.mono inter_subset_left⟩
  rw [inter_right_comm V]
  exact hc.inter_mapsTo (mapsTo_preimage _ _) inter_subset_right
end

section
variable {N n r t : ℕ} {F : Fin r → Forms N} {x : Coord N} {G : Fin t → Forms N}
  {J : Equations N}

lemma chart_bound {a : Forms N} {l k : ℕ} (h : ∃ g : Forms N, eval x g ≠ 0 ∧
    g * a ^ l ∈ J ⊔ Ideal.span (range F) ^ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ y in 𝓝 x, y ∈ zeroLocus ℂ J →
      (‖eval y a‖^2)^l ≤ C*(∑ j, ‖eval y (F j)‖^2)^k := by
  obtain ⟨g,hg,h⟩ := h
  obtain ⟨a₀,ha₀,p,hb,heq⟩ := Submodule.mem_sup.mp h
  obtain ⟨A,hA,ha⟩ := bounded_power k hb x
  let b := ‖eval x g‖^2/2
  have hp : 0 < b := by dsimp [b];positivity
  have he : ∀ᶠ y in 𝓝 x, b < ‖eval y g‖^2 :=
    continuousAt_const.eventually_lt ((continuous_eval g).norm.pow 2).continuousAt (by
      change b < ‖eval x g‖^2
      unfold b at *
      linarith)
  refine ⟨A/b,by positivity,?_⟩
  filter_upwards [ha,he] with y hy hz
  intro hyJ
  have hz0 : eval y a₀ = 0 := (mem_zeroLocus_iff.mp hyJ) _ ha₀
  have he' : eval y p = eval y (g * a^l) := by rw [← heq,map_add,hz0,zero_add]
  rw [he',map_mul,map_pow,norm_mul,norm_pow,mul_pow,pow_right_comm] at hy
  rw [div_mul_eq_mul_div,le_div_iff₀ hp,mul_comm]
  exact (mul_le_mul_of_nonneg_right hz.le (by positivity)).trans hy

lemma chart_sum {l k : ℕ} (hl : 0 < l)
    (h : ∀ i, ∃ g : Forms N, eval x g ≠ 0 ∧
      g * (G i) ^ l ∈ J ⊔ Ideal.span (range F) ^ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ y in 𝓝 x, y ∈ zeroLocus ℂ J →
      (∑ i, ‖eval y (G i)‖^2)^l ≤ C*(∑ j, ‖eval y (F j)‖^2)^k := by
  choose A hA ha using fun i => chart_bound (h i)
  by_cases ht : t = 0
  · subst t
    refine ⟨1,one_pos,Eventually.of_forall fun y _ => ?_⟩
    simp only [Finset.univ_eq_empty,Finset.sum_empty,zero_pow hl.ne']
    positivity
  have : NeZero t := ⟨ht⟩
  have htpos : 0 < (t:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero ht
  have hsum : 0 < ∑ i, A i := Finset.sum_pos (fun i _ => hA i) Finset.univ_nonempty
  refine ⟨(t:ℝ)^l * (∑ i, A i),by positivity,?_⟩
  filter_upwards [eventually_all.mpr ha] with y hy
  intro hyJ
  obtain ⟨i,hi,hm⟩ := Finset.exists_max_image Finset.univ
    (fun j => ‖eval y (G j)‖^2) Finset.univ_nonempty
  have hz : (∑ j, ‖eval y (G j)‖^2) ≤ (t:ℝ)*‖eval y (G i)‖^2 := by
    simpa using Finset.sum_le_sum hm
  apply (pow_le_pow_left₀ (by positivity) hz l).trans
  rw [mul_pow,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((hy i hyJ).trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (f := A) (fun j _ => (hA j).le) hi) (by positivity))) (by positivity)

lemma chart_transfer {l k : ℕ} (hl : 0 < l) {s : ℝ} (hs : 0 < s)
    (h : ∀ i, ∃ g : Forms N, eval x g ≠ 0 ∧
      g * (G i) ^ l ∈ J ⊔ Ideal.span (range F) ^ k)
    (hi : IntegrableAt n J x G s) : IntegrableAt n J x F (k*s/l) := by
  obtain ⟨U,φ,hu,hfin⟩ := hi
  obtain ⟨C,hc,hC⟩ := chart_sum hl h
  obtain ⟨W,hw,hop,hx⟩ := mem_nhds_iff.mp hC
  have hchart := cut_chart hu hop hx
  refine ⟨U ∩ φ ⁻¹' W,φ,hchart,?_⟩
  let sumNorm := fun y => ∑ i, ‖eval y (G i)‖^2
  let f := fun z => (ENNReal.ofReal (sumNorm (φ z)))^(-s)
  let D := (ENNReal.ofReal C)^(s/l)
  have hd : D ≠ ∞ :=
    (ENNReal.rpow_lt_top_of_nonneg (by positivity : 0 ≤ s/l) ENNReal.ofReal_ne_top).ne
  apply lt_of_le_of_lt (b := ∫⁻ z in U ∩ φ ⁻¹' W, D * f z)
  · obtain ⟨_,_,_,_,V,ψ,_,_,hbij,_⟩ := hu
    exact setLIntegral_mono' hchart.1.measurableSet (fun z hz =>
      negative_power (by positivity) (by positivity) hc hl hs (hw hz.2 (hbij.mapsTo hz.1).2))
  rw [lintegral_const_mul' _ _ hd]
  exact ENNReal.mul_lt_top hd.lt_top ((lintegral_mono_set inter_subset_left).trans_lt hfin)
end

section
variable {N n c r d : ℕ} {F : Fin r → Forms N} {x : Coord N} {J P : Equations N}

lemma level_le (hd : 0 < d)
    (hF : ∀ f, f ∈ Ideal.span (range F) ↔ Symbolic J P (c*d) f) :
    sSup {b : ℝ≥0∞ | ∃ s : ℝ, 0 < s ∧ IntegrableAt n J x F s ∧ b = ENNReal.ofReal (d * s)}
      ≤ Threshold n c J P x := by
  apply sSup_le
  rintro b ⟨s,hs,hb,rfl⟩
  exact le_sSup (s := {b : ℝ≥0∞ | ∃ (m r : ℕ) (F : Fin r → Forms N) (s : ℝ),
    0 < m ∧ 0 < s ∧
    (∀ f, f ∈ Ideal.span (range F) ↔ Symbolic J P (c*m) f) ∧
    IntegrableAt n J x F s ∧ b = ENNReal.ofReal (m * s)}) ⟨d,r,F,s,hd,hs,hF,hb,rfl⟩
end

section
variable {N : ℕ} {S : Set (Coord N)} {t : Coord N → ℝ≥0∞}

lemma cut_by_polynomial
    (ho : ∀ a, ∀ x ∈ S, a < t x → ∃ p : Forms N, eval x p ≠ 0 ∧
      ∀ y ∈ S, t y ≤ a → eval y p = 0)
    (a : ℝ≥0∞) (x : Coord N) (hx : x ∈ S) :
    x ∈ zeroLocus ℂ (vanishingIdeal ℂ {y ∈ S | t y ≤ a}) ↔ t x ≤ a := by
  constructor
  · intro hm
    by_contra! hh
    obtain ⟨p,hp,h⟩ := ho a x hx hh
    exact hp (hm p fun y hy => h y hy.1 hy.2)
  intro ha
  exact fun _ hp => hp x ⟨hx,ha⟩

lemma strict_cut
    (ho : ∀ a, ∀ x ∈ S, a < t x → ∃ p : Forms N, eval x p ≠ 0 ∧
      ∀ y ∈ S, t y ≤ a → eval y p = 0)
    (hf : (t '' S).Finite) (a : ℝ≥0∞) (x : Coord N) (hx : x ∈ S) :
    x ∈ zeroLocus ℂ (vanishingIdeal ℂ {y ∈ S | t y < a}) ↔ t x < a := by
  constructor
  · intro hm
    let T := (t '' S) ∩ Iio a
    have ht : T.Finite := hf.inter_of_left _
    have hn : T.Nonempty := by
      by_contra h
      have he : {y ∈ S | t y < a} = ∅ := Set.eq_empty_of_forall_notMem fun y hy =>
        h ⟨t y,⟨y,hy.1,rfl⟩,hy.2⟩
      rw [he,vanishingIdeal_empty,zeroLocus_top] at hm
      exact hm
    obtain ⟨b,hb,hmax⟩ := Set.exists_max_image T id ht hn
    apply lt_of_le_of_lt _ (show b < a from hb.2)
    apply (cut_by_polynomial ho b x hx).mp
    refine zeroLocus_anti_mono (vanishingIdeal_anti_mono (A := {y ∈ S | t y < a}) ?_) hm
    intro y hy
    exact ⟨hy.1,hmax (t y) ⟨⟨y,hy.1,rfl⟩,hy.2⟩⟩
  intro ha
  exact fun _ hp => hp x ⟨hx,ha⟩

lemma finite_constructible
    (ho : ∀ a, ∀ x ∈ S, a < t x → ∃ p : Forms N, eval x p ≠ 0 ∧
      ∀ y ∈ S, t y ≤ a → eval y p = 0)
    (hf : (t '' S).Finite) : ConstructibleOn S t := by
  classical
  let _ := hf.fintype
  let e := (Fintype.equivFin (↥(t '' S))).symm
  refine ⟨_,fun i => vanishingIdeal ℂ {y ∈ S | t y ≤ (e i).val},
    fun i => vanishingIdeal ℂ {y ∈ S | t y < (e i).val},fun i => (e i).val,?_,?_⟩
  · intro x hx
    obtain ⟨i,hi⟩ := e.surjective ⟨t x,mem_image_of_mem _ hx⟩
    refine ⟨i,?_⟩
    dsimp only
    rw [hi,Set.mem_sdiff,cut_by_polynomial ho _ x hx,strict_cut ho hf _ x hx]
    exact ⟨le_rfl,lt_irrefl _⟩
  · rintro j y ⟨hy,h1,h2⟩
    exact le_antisymm ((cut_by_polynomial ho _ y hy).mp h1)
      (not_lt.mp fun h => h2 ((strict_cut ho hf _ y hy).mpr h))
end

section
variable {N : ℕ} {S : Set (Coord N)} {t : Coord N → ℝ≥0∞}

lemma minimal_locus (h : (t '' S).Infinite) :
    ∃ T ⊆ S, (t '' T).Infinite ∧ ∀ p : Forms N, ∀ x ∈ T, eval x p ≠ 0 →
      (t '' {y ∈ T | eval y p = 0}).Finite := by
  suffices hI : ∀ I : Equations N, ∀ B ⊆ S, vanishingIdeal ℂ B = I → (t '' B).Infinite →
      ∃ T ⊆ S, (t '' T).Infinite ∧ ∀ p : Forms N, ∀ x ∈ T, eval x p ≠ 0 →
        (t '' {y ∈ T | eval y p = 0}).Finite from hI _ S (Subset.refl _) rfl h
  intro I
  induction I using WellFoundedGT.induction with
  | ind I ih =>
    intro B hB hI hi
    by_cases hf : ∀ p : Forms N, ∀ x ∈ B, eval x p ≠ 0 →
        (t '' {y ∈ B | eval y p = 0}).Finite
    · exact ⟨B,hB,hi,hf⟩
    push Not at hf
    obtain ⟨p,x,hx,hp,he⟩ := hf
    let D := {y ∈ B | eval y p = 0}
    have hd : D ⊆ B := fun _ hy => hy.1
    have hlt : I < vanishingIdeal ℂ D := by
      rw [← hI]
      refine lt_of_le_not_ge (vanishingIdeal_anti_mono hd) ?_
      intro hle
      have hm : p ∈ vanishingIdeal ℂ D := fun _ hy => hy.2
      exact hp (hle hm x hx)
    exact ih _ hlt D (hd.trans hB) rfl he

lemma rising_points
    (ho : ∀ a, ∀ x ∈ S, a < t x → ∃ p : Forms N, eval x p ≠ 0 ∧
      ∀ y ∈ S, t y ≤ a → eval y p = 0)
    (h : ¬ ConstructibleOn S t) :
    ∃ u : ℕ → Coord N, (∀ i, u i ∈ S) ∧ StrictMono (fun i => t (u i)) ∧
      ∀ p : Forms N, ∀ i, ((fun x => eval x p) ∘ u) i ≠ 0 → ∀ᶠ j in atTop, ((fun x => eval x p) ∘ u) j ≠ 0 := by
  obtain ⟨T,hT,hi,hf⟩ := minimal_locus (show (t '' S).Infinite from fun h' =>
    h (finite_constructible ho h'))
  let _ := hi.to_subtype
  obtain ⟨v,hv⟩ := Infinite.exists_strictMono_or_strictAnti (↥(t '' T))
  choose u hu he using fun i => (v i).property
  have hinj : Function.Injective (fun i => t (u i)) := by
    intro i j e
    change t (u i) = t (u j) at e
    rw [he,he] at e
    exact (hv.elim StrictMono.injective StrictAnti.injective) (Subtype.ext e)
  have hevent (p : Forms N) (i : ℕ) (hp : ((fun x => eval x p) ∘ u) i ≠ 0) :
      ∀ᶠ j in atTop, ((fun x => eval x p) ∘ u) j ≠ 0 := by
    have hh := (hf p (u i) (hu i) hp).preimage hinj.injOn
    rw [← Nat.cofinite_eq_atTop]
    filter_upwards [hh.eventually_cofinite_notMem] with j hj
    exact fun h0 => hj ⟨u j,⟨hu j,h0⟩,rfl⟩
  refine ⟨u,fun i => hT (hu i),?_,hevent⟩
  rcases hv with hv|hv
  · intro i j hij
    simp only [he]
    exact hv hij
  have ha : StrictAnti (fun i => t (u i)) := by
    intro i j hij
    simp only [he]
    exact hv hij
  obtain ⟨p,hp,hp'⟩ := ho _ (u 0) (hT (hu 0)) (ha (Nat.zero_lt_one))
  obtain ⟨j,hj,hj'⟩ := ((hevent p 0 hp).and (eventually_ge_atTop 1)).exists
  exact (hj (hp' _ (hT (hu j)) (ha.antitone hj'))).elim
end

section
variable {N n c d m r l : ℕ} {J P : Equations N} {S : Set (Coord N)}
  {F : Fin r → Forms N} {G : Fin l → Forms N} {x : Coord N}

lemma high_level {b : ℝ≥0∞} (h : b < Threshold n c J P x) :
    ∃ (m r : ℕ) (F : Fin r → Forms N), 0 < m ∧
      (∀ f, f ∈ Ideal.span (range F) ↔ Symbolic J P (c*m) f) ∧
      b < sSup {a : ℝ≥0∞ | ∃ s : ℝ, 0 < s ∧ IntegrableAt n J x F s ∧ a = ENNReal.ofReal (m*s)} := by
  unfold Threshold at h
  obtain ⟨a,⟨m,r,F,s,hm,hs,hF,hi,he⟩,ha⟩ := lt_sSup_iff.mp h
  exact ⟨m,r,F,hm,hF,lt_sSup_iff.mpr ⟨a,⟨s,hs,hi,he⟩,ha⟩⟩

lemma spread
    (ho : ∀ (m r : ℕ) (F : Fin r → Forms N), 0 < m →
      (∀ f, f ∈ Ideal.span (range F) ↔ Symbolic J P (c*m) f) →
      let v := fun x => sSup {a : ℝ≥0∞ | ∃ s : ℝ, 0 < s ∧ IntegrableAt n J x F s ∧
        a = ENNReal.ofReal (m*s)}
      (v '' S).Finite ∧ ∀ b, ∀ x ∈ S, b < v x → ∃ p : Forms N, eval x p ≠ 0 ∧
        ∀ y ∈ S, v y ≤ b → eval y p = 0) :
    ∀ b, ∀ x ∈ S, b < Threshold n c J P x → ∃ p : Forms N, eval x p ≠ 0 ∧
      ∀ y ∈ S, Threshold n c J P y ≤ b → eval y p = 0 := by
  intro b x hx h
  obtain ⟨m,r,F,hm,hF,ha⟩ := high_level h
  obtain ⟨p,hp,hh⟩ := (ho m r F hm hF).2 b x hx ha
  exact ⟨p,hp,fun y hy he => hh y hy ((level_le hm hF).trans he)⟩

lemma level_compare (hd : 0 < d) (hm : 0 < m)
    (h : ∀ i, ∃ g : Forms N, eval x g ≠ 0 ∧ g * G i ^ d ∈ J ⊔ Ideal.span (range F) ^ m) :
    sSup {a : ℝ≥0∞ | ∃ s : ℝ, 0 < s ∧ IntegrableAt n J x G s ∧ a = ENNReal.ofReal (m*s)} ≤
    sSup {a : ℝ≥0∞ | ∃ s : ℝ, 0 < s ∧ IntegrableAt n J x F s ∧ a = ENNReal.ofReal (d*s)} := by
  apply sSup_le_sSup
  rintro a ⟨s,hs,hi,rfl⟩
  exact ⟨m*s/d,by positivity,chart_transfer hd hs h hi,by congr 1; field_simp⟩
end

section
variable {N n c d m r l : ℕ} {J P : Equations N} {S : Set (Coord N)}
  {F : Fin r → Forms N} {G : Fin l → Forms N} {x : Coord N}

theorem no_local_control
    (ho : ∀ (m r : ℕ) (F : Fin r → Forms N), 0 < m →
      (∀ f, f ∈ Ideal.span (range F) ↔ Symbolic J P (c*m) f) →
      let v := fun x => sSup {a : ℝ≥0∞ | ∃ s : ℝ, 0 < s ∧ IntegrableAt n J x F s ∧
        a = ENNReal.ofReal (m*s)}
      (v '' S).Finite ∧ ∀ b, ∀ x ∈ S, b < v x → ∃ p : Forms N, eval x p ≠ 0 ∧
        ∀ y ∈ S, v y ≤ b → eval y p = 0)
    (u : ℕ → Coord N) (hu : ∀ i, u i ∈ S)
    (hr : StrictMono (fun i => Threshold n c J P (u i)))
    (hg : ∀ p : Forms N, ∀ i, ((fun x => eval x p) ∘ u) i ≠ 0 →
      ∀ᶠ j in atTop, ((fun x => eval x p) ∘ u) j ≠ 0)
    (i : ℕ) (hd : 0 < d)
    (hF : ∀ f, f ∈ Ideal.span (range F) ↔ Symbolic J P (c*d) f) :
    ¬ ∀ m : ℕ, 0 < m → ∀ f, Symbolic J P (c*m) f →
      ∃ g : Forms N, (eval ∘ u) i g ≠ 0 ∧ g * f^d ∈ J ⊔ Ideal.span (range F) ^ m := by
  intro h
  let v (x : Coord N) := sSup {a : ℝ≥0∞ | ∃ s : ℝ, 0 < s ∧
    IntegrableAt n J x F s ∧ a = ENNReal.ofReal (d*s)}
  have hf : (v '' range u).Finite :=
    (ho d r F hd hF).1.subset (Set.image_mono (range_subset_iff.mpr hu))
  obtain ⟨b,⟨_,⟨j,rfl⟩,rfl⟩,hmax⟩ :=
    Set.exists_max_image _ id hf ((range_nonempty _).image v)
  have he : v (u j) < Threshold n c J P (u (j+1)) :=
    lt_of_le_of_lt (level_le hd hF) (hr (Nat.lt_succ_self j))
  obtain ⟨m,k,G,hm,hG,hb⟩ := high_level he
  obtain ⟨p,hp,hp'⟩ := (ho m k G hm hG).2 _ _ (hu (j+1)) hb
  choose g h0 hmem using fun a => h m hm (G a)
    ((hG _).mp (Ideal.subset_span (mem_range_self a)))
  obtain ⟨z,hz,hz'⟩ := ((hg p _ hp).and
    (eventually_all.mpr fun a => hg (g a) i (h0 a))).exists
  apply hz
  apply hp' _ (hu z)
  exact (level_compare hd hm (fun a => ⟨g a,hz' a,hmem a⟩)).trans
    (hmax _ (mem_image_of_mem v (mem_range_self z)))
end

section
variable {N n c d r : ℕ} {J P : Equations N} {S : Set (Coord N)}
  {F : Fin r → Forms N} {x : Coord N}

lemma symbolic_power (p : Forms N) (hp : p ∈ P) (k : ℕ) :
    Symbolic J P k (p^k) := by
  by_cases h : P = ⊤
  · exact Or.inl h
  exact Or.inr ⟨1,mt (Ideal.eq_top_iff_one _).mpr h,by
    rw [one_mul]; exact Ideal.mem_sup_right (Ideal.pow_mem_pow hp _)⟩

lemma on_center
    (hF : ∀ f, f ∈ Ideal.span (range F) ↔ Symbolic J P (c*d) f)
    (h : ¬ ∀ m : ℕ, 0 < m → ∀ f, Symbolic J P (c*m) f →
      ∃ g : Forms N, eval x g ≠ 0 ∧ g * f^d ∈ J ⊔ Ideal.span (range F) ^ m) :
    x ∈ zeroLocus ℂ P ∧ 0 < c := by
  have hz (p : Forms N) (hp : p ∈ P) : eval x (p^(c*d)) = 0 := by
    by_contra hn
    have hf := (hF _).mpr (symbolic_power p hp (c*d))
    exact h fun m _ f _ => ⟨(p^(c*d))^m,by rw [map_pow]; exact pow_ne_zero _ hn,
      Ideal.mem_sup_right (Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hf _))⟩
  constructor
  · intro p hp
    apply by_contradiction
    intro hn
    have e := hz p hp
    rw [map_pow] at e
    exact pow_ne_zero _ (show eval x p ≠ 0 from hn) e
  by_contra! hc
  have h0 := hz 0 (Ideal.zero_mem P)
  simp [Nat.eq_zero_of_le_zero hc] at h0
end

section
variable {N n c d m r l : ℕ} {J P : Equations N} {S : Set (Coord N)}
  {F : Fin r → Forms N} {G : Fin l → Forms N} {x : Coord N}

theorem obstruction
    (ho : ∀ (m r : ℕ) (F : Fin r → Forms N), 0 < m →
      (∀ f, f ∈ Ideal.span (range F) ↔ Symbolic J P (c*m) f) →
      let v := fun x => sSup {a : ℝ≥0∞ | ∃ s : ℝ, 0 < s ∧ IntegrableAt n J x F s ∧
        a = ENNReal.ofReal (m*s)}
      (v '' S).Finite ∧ ∀ b, ∀ x ∈ S, b < v x → ∃ p : Forms N, eval x p ≠ 0 ∧
        ∀ y ∈ S, v y ≤ b → eval y p = 0)
    (h : ¬ ConstructibleOn S (Threshold n c J P)) :
    0 < c ∧ ∃ u : ℕ → Coord N, (∀ i, u i ∈ S ∩ zeroLocus ℂ P) ∧
      StrictMono (fun i => Threshold n c J P (u i)) ∧
      (∀ p : Forms N, ∀ i, ((fun x => eval x p) ∘ u) i ≠ 0 →
        ∀ᶠ j in atTop, ((fun x => eval x p) ∘ u) j ≠ 0) ∧
      (∀ i, ∀ (d r : ℕ) (F : Fin r → Forms N), 0 < d →
        (∀ f, f ∈ Ideal.span (range F) ↔ Symbolic J P (c*d) f) →
        ¬ ∀ m : ℕ, 0 < m → ∀ f, Symbolic J P (c*m) f →
          ∃ g : Forms N, (eval ∘ u) i g ≠ 0 ∧ g * f^d ∈ J ⊔ Ideal.span (range F) ^ m) := by
  obtain ⟨u,hu,hr,hg⟩ := rising_points (spread ho) h
  obtain ⟨d,r,F,hd,hF,_⟩ := high_level (hr Nat.zero_lt_one)
  have hx (i : ℕ) : u i ∈ zeroLocus ℂ P ∧ 0 < c := on_center hF (no_local_control ho u hu hr hg i hd hF)
  exact ⟨(hx 0).2,u,fun i => ⟨hu i,(hx i).1⟩,hr,hg,fun i _ _ _ hd hF => no_local_control ho u hu hr hg i hd hF⟩

theorem low_obstruction
    (ho : ∀ (m r : ℕ) (F : Fin r → Forms N), 0 < m →
      (∀ f, f ∈ Ideal.span (range F) ↔ Symbolic J P (c*m) f) →
      let v := fun x => sSup {a : ℝ≥0∞ | ∃ s : ℝ, 0 < s ∧ IntegrableAt n J x F s ∧
        a = ENNReal.ofReal (m*s)}
      (v '' S).Finite ∧ ∀ b, ∀ x ∈ S, b < v x → ∃ p : Forms N, eval x p ≠ 0 ∧
        ∀ y ∈ S, v y ≤ b → eval y p = 0)
    (hex : 0 < c → ∀ x ∈ S ∩ zeroLocus ℂ P,
      ENNReal.ofReal (((c:ℝ)-1)/c) < Threshold n c J P x →
      ∃ (d r : ℕ) (F : Fin r → Forms N), 0 < d ∧
        (∀ f, f ∈ Ideal.span (range F) ↔ Symbolic J P (c*d) f) ∧
        ∀ m : ℕ, 0 < m → ∀ f, Symbolic J P (c*m) f →
          ∃ g : Forms N, eval x g ≠ 0 ∧ g * f^d ∈ J ⊔ Ideal.span (range F) ^ m)
    (h : ¬ ConstructibleOn S (Threshold n c J P)) :
    2 ≤ c ∧ ∃ u : ℕ → Coord N, (∀ i, u i ∈ S ∩ zeroLocus ℂ P) ∧
      StrictMono (fun i => Threshold n c J P (u i)) ∧
      (∀ p : Forms N, ∀ i, ((fun x => eval x p) ∘ u) i ≠ 0 →
        ∀ᶠ j in atTop, ((fun x => eval x p) ∘ u) j ≠ 0) ∧
      (∀ i, ∀ (d r : ℕ) (F : Fin r → Forms N), 0 < d →
        (∀ f, f ∈ Ideal.span (range F) ↔ Symbolic J P (c*d) f) →
        ¬ ∀ m : ℕ, 0 < m → ∀ f, Symbolic J P (c*m) f →
          ∃ g : Forms N, (eval ∘ u) i g ≠ 0 ∧ g * f^d ∈ J ⊔ Ideal.span (range F) ^ m) ∧
      (∀ i, Threshold n c J P (u i) < ENNReal.ofReal (((c:ℝ)-1)/c)) := by
  obtain ⟨hc,u,hu,hr,hg,hnc⟩ := obstruction ho h
  have hl (i : ℕ) : Threshold n c J P (u i) < ENNReal.ofReal (((c:ℝ)-1)/c) := by
    apply lt_of_lt_of_le (hr (Nat.lt_succ_self i))
    by_contra! h'
    obtain ⟨d,r,F,hd,hF,hm⟩ := hex hc _ (hu (i+1)) h'
    exact hnc (i+1) d r F hd hF hm
  refine ⟨?_,u,hu,hr,hg,hnc,hl⟩
  by_contra! he
  have eq : c = 1 := by omega
  simpa [eq] using hl 0
end

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_346737.main := by
  intro fixed extraction low N n c I Y hn hc hI hY hle hsm j
  by_contra h
  obtain ⟨h2,u⟩ := low_obstruction (fun m r F hm _ => fixed N n _ (hsm j) m r F hm)
    (extraction N n c I Y hn hc hI hY hle hsm j) h
  exact low N n c I Y hn hc hI hY hle hsm j h2 u

end OMA.R_mo_346737_R2
