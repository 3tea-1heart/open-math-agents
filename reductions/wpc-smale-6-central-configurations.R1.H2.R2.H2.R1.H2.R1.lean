import OMAReductions.R_wpc_smale_6_central_configurations_R1_H2_R2_H2_R1
import Mathlib

/-!
# Smale 6, the local problem at singular configurations

Use a labelled pair realizing the diameter and move it to 0 and 1. The
acceleration difference at these two labels recovers the multiplier.
The residual R keeps both pins and all the force equations.

We prove compactness in each such chart, including for the noncollinear
locus on its own. This is a quantitative cut argument for the compactness
phenomenon of Shub. Write M for total mass and K for minus the multiplier
divided by M. Among n+1 equal open subintervals of [0,1] there is a gap
in the real coordinates. Testing the balanced equations on the resulting
cut gives K ≤ (n+1)^3. Testing on both coordinates instead gives the
virial identity, hence distance(i,j) ≥ m_i m_j / ((n+1)^3 M^2).

To exclude collinear limits, suppose every chord is closer to horizontal
than vertical. Subtract the least secant slope times the first coordinate
from the second. The resulting heights are monotone, with two equal.
Project the two force equations to this height. Every other height
contributes with the same weak sign, strictly so if different. This forces
all heights to agree. The two pins then force every imaginary part to vanish.

Finally, an injective real differential admits a linear left inverse.
The inverse function theorem applied after that projection isolates the
zero. Only singular zeros remain, split by real kernel dimension one or
at least two. Both local isolation assertions remain open.
-/

open Filter Finset OMA.S_wpc_smale_6_central_configurations
open scoped Topology

namespace OMA.R_wpc_smale_6_central_configurations_R1_H2_R2_H2_R1_H2_R1

variable {n : ℕ} {m : Fin n → ℝ} {q : Fin n → ℂ}


def H1 : Prop :=
  ∀ (n : ℕ), 300 < n → ∀ (m : Fin n → ℝ), (∀ i, 0 < m i) →
  ∀ u v : Fin n,
  let F := fun (p : Fin n → ℂ) (i : Fin n) =>
    ∑ j ∈ univ.erase i, (m j / ‖p j - p i‖^3) • (p j - p i)
  let R := fun p : Fin n → ℂ =>
    (p u, p v - 1, fun i => F p i - (F p v - F p u).re • (p i - centreOfMass m p))
  ∀ q : Fin n → ℂ, Function.Injective q → R q = 0 →
    (∀ i j, ‖q j - q i‖ ≤ 1) → (∃ i, (q i).im ≠ 0) →
    Module.finrank ℝ (LinearMap.ker (fderiv ℝ R q).toLinearMap) = 1 →
    ∀ᶠ p in 𝓝 q, R p = 0 → p = q

def H2 : Prop :=
  ∀ (n : ℕ), 300 < n → ∀ (m : Fin n → ℝ), (∀ i, 0 < m i) →
  ∀ u v : Fin n,
  let F := fun (p : Fin n → ℂ) (i : Fin n) =>
    ∑ j ∈ univ.erase i, (m j / ‖p j - p i‖^3) • (p j - p i)
  let R := fun p : Fin n → ℂ =>
    (p u, p v - 1, fun i => F p i - (F p v - F p u).re • (p i - centreOfMass m p))
  ∀ q : Fin n → ℂ, Function.Injective q → R q = 0 →
    (∀ i j, ‖q j - q i‖ ≤ 1) → (∃ i, (q i).im ≠ 0) →
    2 ≤ Module.finrank ℝ (LinearMap.ker (fderiv ℝ R q).toLinearMap) →
    ∀ᶠ p in 𝓝 q, R p = 0 → p = q

theorem gap (x : Fin n → ℝ) :
    ∃ c : ℝ, 0 ≤ c ∧ c < 1 ∧ ∀ i, x i ≤ c ∨ c + 1/((n:ℝ)+1) ≤ x i := by
  let N := (n:ℝ)+1
  have hN : 0 < N := by unfold N; positivity
  by_contra! bad
  have sel (k : Fin (n+1)) : ∃ i, (k.val:ℝ) < x i * N ∧ x i * N < k.val+1 := by
    have hk : (k.val:ℝ) < N := by unfold N; exact_mod_cast k.isLt
    obtain ⟨i,h1,h2⟩ := bad (k.val/N) (by positivity) ((div_lt_one hN).mpr hk)
    refine ⟨i,(div_lt_iff₀ hN).mp h1,?_⟩
    change x i < k.val/N + 1/N at h2
    rw [← add_div] at h2
    exact (lt_div_iff₀ hN).mp h2
  choose f hf using sel
  have aux (i j : Fin (n+1)) (h : f i = f j) : i.val ≤ j.val := by
    have h1 := (hf i).1
    rw [h] at h1
    have e : (i.val:ℝ) < (j.val:ℝ)+1 := h1.trans (hf j).2
    have : i.val < j.val+1 := by exact_mod_cast e
    omega
  have h := Fintype.card_le_of_injective f (fun i j h => Fin.ext (le_antisymm (aux i j h) (aux j i h.symm)))
  simp at h

theorem balanced (hm : ∀ i, 0 < m i) (hq : IsCentralConfiguration m q) :
    ∃ K : ℝ, ∀ i, ∑ j, (m j * (1 / ‖q j - q i‖^3 - K)) • (q j - q i) = 0 := by
  obtain ⟨_,l,hl⟩ := hq
  let M := ∑ j, m j
  refine ⟨-l/M,fun i => ?_⟩
  have hM : M ≠ 0 := (sum_pos (fun j _ => hm j) ⟨i,mem_univ _⟩).ne'
  have hh : ∑ j, (m j / ‖q j-q i‖^3) • (q j-q i) =
      l • (q i-centreOfMass m q) := by
    simpa [sum_erase_eq_sub (mem_univ i)] using hl i
  simp_rw [mul_sub,← mul_div_assoc _ (1:ℝ),mul_one,sub_smul]
  rw [sum_sub_distrib,hh]
  simp_rw [mul_comm (m _) (-l/M),mul_smul,← Finset.smul_sum]
  simp_rw [smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul]
  change l • q i - l • (M⁻¹ • ∑ j, m j • q j) - (-l/M) • ((∑ j, m j • q j)- M • q i) = 0
  rw [smul_sub,smul_smul,smul_smul]
  rw [show -l/M*M = -l by field_simp,show -l/M = -(l*M⁻¹) by ring]
  simp only [neg_smul]
  abel

theorem moment {K : ℝ}
    (h : ∀ i, ∑ j, (m j * (1 / ‖q j - q i‖^3 - K)) • (q j - q i) = 0)
    (L : ℂ →ₗ[ℝ] ℝ) (w : Fin n → ℝ) :
    ∑ i, ∑ j, m i * m j * (1 / ‖q j-q i‖^3 - K) *
      (L (q j) - L (q i)) * (w j - w i) = 0 := by
  let a := fun i j => m i*m j*(1/‖q j-q i‖^3-K)*(L (q j)-L (q i))
  have row (i) : ∑ j, a i j = 0 := by
    have hi := congrArg L (h i)
    simp only [map_sum,map_smul,map_sub,map_zero,smul_eq_mul] at hi
    convert congrArg (fun r => m i*r) hi using 1
    · rw [mul_sum]
      apply sum_congr rfl
      intro j _
      unfold a
      ring
    · simp
  have col (j) : ∑ i, a i j = 0 := by
    have hs (i) : a i j = -a j i := by unfold a; rw [norm_sub_rev (q j)];ring
    simp_rw [hs,sum_neg_distrib,row,neg_zero]
  change ∑ i, ∑ j, a i j * (w j - w i) = 0
  simp_rw [mul_sub,sum_sub_distrib,← sum_mul,row,zero_mul,sum_const_zero,sub_zero]
  rw [sum_comm]
  simp_rw [← sum_mul,col,zero_mul,sum_const_zero]

theorem cap (hm : ∀ i, 0 < m i) {K : ℝ}
    (h : ∀ i, ∑ j, (m j * (1 / ‖q j - q i‖^3 - K)) • (q j - q i) = 0)
    {u v : Fin n} (hu : q u = 0) (hv : q v = 1) : K ≤ ((n:ℝ)+1)^3 := by
  obtain ⟨c,hc,hc',hg⟩ := gap (fun i => (q i).re)
  let N := (n:ℝ)+1
  have hn : 1 ≤ N := by unfold N; simp
  have hN : 0 < N := by linarith
  let w := fun i => if (q i).re ≤ c then (0:ℝ) else 1
  let A := fun i j => m i*m j*(1/‖q j-q i‖^3-K)*((q j).re-(q i).re)*(w j-w i)
  have zero : ∑ i, ∑ j, A i j = 0 := moment h Complex.reLm w
  by_contra! hb
  change N^3 < K at hb
  have neg (i j : Fin n) (hi : (q i).re ≤ c) (hj : ¬ (q j).re ≤ c) : A i j < 0 := by
    have d : 1/N ≤ (q j).re - (q i).re := by
      have h1 : c+1/N ≤ (q j).re := (hg j).resolve_left hj
      linarith
    have e : 1/N ≤ ‖q j-q i‖ := d.trans (by
      simpa using (le_abs_self (q j-q i).re).trans (Complex.abs_re_le_norm _))
    have hpos : 0 < 1/N := by positivity
    have le : 1/‖q j-q i‖^3 ≤ N^3 := by
      calc
        _ ≤ 1/(1/N)^3 := one_div_le_one_div_of_le (pow_pos hpos _) (pow_le_pow_left₀ hpos.le e 3)
        _ = _ := by simp [one_div]
    have hn' := sub_neg.mpr (le.trans_lt hb)
    unfold A w
    rw [if_pos hi, if_neg hj,sub_zero,mul_one]
    exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (mul_pos (hm i) (hm j)) hn') (hpos.trans_le d)
  have nonpos (i j) : A i j ≤ 0 := by
    by_cases hi : (q i).re ≤ c <;> by_cases hj : (q j).re ≤ c
    · simp [A,w,hi,hj]
    · exact (neg i j hi hj).le
    · have eq : A i j = A j i := by unfold A; rw [norm_sub_rev (q j)]; ring
      rw [eq]
      exact (neg j i hj hi).le
    · simp [A,w,hi,hj]
  have z := (sum_eq_zero_iff_of_nonpos (fun i _ => sum_nonpos (fun j _ => nonpos i j))).mp zero u (mem_univ _)
  have z' := (sum_eq_zero_iff_of_nonpos (fun j _ => nonpos u j)).mp z v (mem_univ _)
  exact (neg u v (by simpa [hu] using hc) (by simpa [hv] using not_le.mpr hc')).ne z'

theorem separation (hm : ∀ i, 0 < m i) (hq : IsCentralConfiguration m q)
    {u v : Fin n} (hu : q u = 0) (hv : q v = 1)
    (hd : ∀ i j, ‖q j-q i‖ ≤ 1) (i j : Fin n) (hne : i ≠ j) :
    m i*m j ≤ (((n:ℝ)+1)^3 * (∑ t, m t)^2) * ‖q j-q i‖ := by
  obtain ⟨K,h⟩ := balanced hm hq
  have hc := cap hm h hu hv
  let B := ((n:ℝ)+1)^3
  have hb : 0 < B := by unfold B; positivity
  have vir : ∑ a, ∑ b, (m a * m b / ‖q b-q a‖ - K * (m a * m b) * ‖q b-q a‖^2) = 0 := by
    have e := congrArg₂ (· + ·) (moment h Complex.reLm (fun x => (q x).re))
      (moment h Complex.imLm (fun x => (q x).im))
    rw [zero_add,← sum_add_distrib] at e
    refine Eq.trans (sum_congr rfl (fun a _ => ?_)) e
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro b _
    have hn : ‖q b-q a‖^2 = ((q b).re-(q a).re)^2 + ((q b).im-(q a).im)^2 := by
      rw [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im]
      ring
    have h0 : m a*m b / ‖q b-q a‖ =
        m a*m b*(1/‖q b-q a‖^3)*‖q b-q a‖^2 := by
      by_cases h' : ‖q b-q a‖ = 0
      · simp [h']
      · field_simp
    rw [h0,hn]
    simp only [show ∀ z, Complex.reLm z = z.re from fun _ => rfl,
      show ∀ z, Complex.imLm z = z.im from fun _ => rfl]
    ring
  simp_rw [sum_sub_distrib] at vir
  have hp (a b) : 0 ≤ m a*m b / ‖q b-q a‖ := div_nonneg (mul_pos (hm a) (hm b)).le (norm_nonneg _)
  have hnorm := norm_pos_iff.mpr (sub_ne_zero.mpr (hq.1.ne hne.symm))
  apply (div_le_iff₀ hnorm).mp
  calc
    _ ≤ ∑ b, m i*m b / ‖q b-q i‖ := single_le_sum (fun b _ => hp i b) (mem_univ j)
    _ ≤ ∑ a, ∑ b, m a*m b / ‖q b-q a‖ :=
      single_le_sum (fun a _ => sum_nonneg (fun b _ => hp a b)) (mem_univ i)
    _ = _ := sub_eq_zero.mp vir
    _ ≤ ∑ a, ∑ b, B * (m a*m b) := by
      apply sum_le_sum
      intro a _
      apply sum_le_sum
      intro b _
      have hm' := mul_pos (hm a) (hm b)
      have he : ‖q b-q a‖^2 ≤ 1 := by simpa using pow_le_pow_left₀ (norm_nonneg _) (hd a b) 2
      calc
        _ ≤ B*(m a*m b)*‖q b-q a‖^2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hm'.le) (sq_nonneg _)
        _ ≤ _ := mul_le_of_le_one_right (mul_pos hb hm').le he
    _ = _ := by rw [sq (∑ t, m t),sum_mul];simp_rw [mul_sum];rfl

theorem longer (x y z : ℂ) (hxy : |y.im-x.im| < y.re-x.re)
    (hyz : |z.im-y.im| < z.re-y.re) : ‖y-x‖ < ‖z-x‖ ∧ ‖z-y‖ < ‖z-x‖ := by
  have hd : 0 < (y.re-x.re)*(z.re-y.re) + (y.im-x.im)*(z.im-y.im) := by
    have e := mul_lt_mul_of_le_of_lt_of_nonneg_of_pos hxy.le hyz (abs_nonneg _) ((abs_nonneg _).trans_lt hxy)
    rw [← abs_mul, abs_lt] at e
    linarith
  have hn (a b : ℂ) : ‖a-b‖^2 = (a.re-b.re)^2 + (a.im-b.im)^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im]
    ring
  have hh : ‖y-x‖^2 + ‖z-y‖^2 < ‖z-x‖^2 := by
    rw [hn,hn,hn]
    linarith
  constructor <;> nlinarith [sq_nonneg ‖y-x‖,sq_nonneg ‖z-y‖,norm_nonneg (z-x)]

theorem no_strip (hm : ∀ i, 0 < m i) (hq : IsCentralConfiguration m q)
    {u v : Fin n} (hu : q u = 0) (hv : q v = 1)
    (hf : ∀ i j, i ≠ j → |(q j).im-(q i).im| < |(q j).re-(q i).re|) :
    ∀ i, (q i).im = 0 := by
  let x := fun i => (q i).re
  let y := fun i => (q i).im
  have flat (i j) (h : x i < x j) : |(q j).im-(q i).im| < (q j).re-(q i).re := by
    have ne : i ≠ j := by rintro rfl; exact lt_irrefl _ h
    simpa only [abs_of_pos (sub_pos.mpr h : 0 < (q j).re-(q i).re)] using hf i j ne
  let S := (univ : Finset (Fin n × Fin n)).filter (fun z => x z.1 < x z.2)
  let slope := fun z : Fin n × Fin n => (y z.2-y z.1) / (x z.2-x z.1)
  have hS : S.Nonempty := ⟨(u,v),by simp [S,x,hu,hv]⟩
  obtain ⟨⟨a,b⟩,hab,hmin⟩ := S.exists_min_image slope hS
  have hxy : x a < x b := (mem_filter.mp hab).2
  let t := slope (a,b)
  let w := fun i => y i - t*x i
  have he : w a = w b := by
    have ht : t * (x b-x a) = y b-y a := div_mul_cancel₀ _ (sub_ne_zero.mpr hxy.ne')
    unfold w
    linarith
  have mono (i j) (h : x i ≤ x j) : w i ≤ w j := by
    rcases h.eq_or_lt with h|h
    · by_cases e : i=j
      · simp [e]
      have e' := hf i j e
      change |y j-y i| < |x j-x i| at e'
      rw [h,sub_self,abs_zero] at e'
      exact ((abs_nonneg _).not_gt e').elim
    · have r : t ≤ (y j-y i)/(x j-x i) := hmin (i,j) (mem_filter.mpr ⟨mem_univ _,h⟩)
      have hh := (le_div_iff₀ (sub_pos.mpr h)).mp r
      unfold w
      linarith
  obtain ⟨K,hK⟩ := balanced hm hq
  let L := Complex.imLm - t • Complex.reLm
  have force (i) : ∑ j, m j * (1 / ‖q j-q i‖^3-K) * (w j-w i) = 0 := by
    have r := congrArg L (hK i)
    simp only [map_sum,map_smul,map_sub,map_zero,smul_eq_mul] at r
    exact r
  let F := fun j => m j * (1 / ‖q j-q a‖^3 - 1 / ‖q j-q b‖^3) * (w j-w a)
  have zero : ∑ j, F j = 0 := by
    rw [← sub_self (0:ℝ),← force a]
    conv_rhs => rhs; rw [force a,← force b]
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    unfold F
    rw [he]
    ring
  have strict (j) (hne : w j ≠ w a) : F j < 0 := by
    rcases lt_or_gt_of_ne hne with hj|hj
    · have h : x j < x a := lt_of_not_ge (fun e => hj.not_ge (mono a j e))
      have le := (longer (q j) (q a) (q b) (flat _ _ h) (flat _ _ hxy)).1
      rw [norm_sub_rev (q a),norm_sub_rev (q b)] at le
      have hn : 0 < ‖q j-q a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hq.1.ne (by rintro rfl; exact lt_irrefl _ h)))
      have c := one_div_lt_one_div_of_lt (pow_pos hn 3) (pow_lt_pow_left₀ le hn.le (by decide : 3 ≠ 0))
      exact mul_neg_of_pos_of_neg (mul_pos (hm j) (sub_pos.mpr c)) (sub_neg.mpr hj)
    · rw [he] at hj
      have h : x b < x j := lt_of_not_ge (fun e => hj.not_ge (mono j b e))
      have le := (longer (q a) (q b) (q j) (flat _ _ hxy) (flat _ _ h)).2
      have hn : 0 < ‖q j-q b‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hq.1.ne (by rintro rfl; exact lt_irrefl _ h)))
      have c := one_div_lt_one_div_of_lt (pow_pos hn 3) (pow_lt_pow_left₀ le hn.le (by decide : 3 ≠ 0))
      unfold F
      rw [he]
      exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (hm j) (sub_neg.mpr c)) (sub_pos.mpr hj)
  have same (j) : w j = w a := by
    by_contra h
    refine (sum_neg' (f:=F) (fun i _ => ?_) ⟨j,mem_univ _,strict j h⟩).ne zero
    by_cases e : w i = w a
    · simp [F,e]
    exact (strict i e).le
  have wa : w a = 0 := by rw [← same u]; simp [w,y,x,hu]
  have ht : t = 0 := by simpa [w,x,y,hv] using (same v).trans wa
  intro i
  simpa [w,y,ht] using (same i).trans wa

theorem regular_point {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    {f : V → W} {x : V} (hf : ContDiffAt ℝ 1 f x)
    (hker : Module.finrank ℝ (LinearMap.ker (fderiv ℝ f x).toLinearMap) = 0) :
    ∀ᶠ y in 𝓝 x, f y = f x → y = x := by
  have h0 : LinearMap.ker (fderiv ℝ f x).toLinearMap = ⊥ :=
    Submodule.finrank_eq_zero.mp hker
  obtain ⟨L,hL⟩ := LinearMap.exists_leftInverse_of_injective _ h0
  let A : W →L[ℝ] V := L.toContinuousLinearMap
  have eq : A.comp (fderiv ℝ f x) = (ContinuousLinearEquiv.refl ℝ V : V →L[ℝ] V) := by
    ext v
    exact DFunLike.congr_fun hL v
  have hh := A.hasStrictFDerivAt.comp x (hf.hasStrictFDerivAt one_ne_zero)
  rw [eq] at hh
  let e := hh.toOpenPartialHomeomorph (A ∘ f)
  have hx : x ∈ e.source := hh.mem_toOpenPartialHomeomorph_source
  filter_upwards [e.open_source.mem_nhds hx] with y hy h
  exact e.injOn hy hx (congrArg A h)

theorem smooth (m : Fin n → ℝ) (u v : Fin n) (hq : Function.Injective q) :
  let F := fun (p : Fin n → ℂ) (i : Fin n) =>
    ∑ j ∈ univ.erase i, (m j / ‖p j - p i‖^3) • (p j - p i)
  let R := fun p : Fin n → ℂ =>
    (p u, p v - 1, fun i => F p i - (F p v - F p u).re • (p i - centreOfMass m p))
  ContDiffAt ℝ 1 R q := by
  intro F R
  have force (i : Fin n) : ContDiffAt ℝ 1 (fun p => F p i) q := by
    apply ContDiffAt.sum
    intro j hj
    have ne : q j - q i ≠ 0 := sub_ne_zero.mpr (hq.ne (mem_erase.mp hj).1)
    have hh : ContDiffAt ℝ 1 (fun p : Fin n → ℂ => p j - p i) q := by fun_prop
    exact (contDiffAt_const.div ((hh.norm ℝ ne).pow 3)
      (pow_ne_zero 3 (norm_ne_zero_iff.mpr ne))).smul hh
  have mult : ContDiffAt ℝ 1 (fun p => (F p v - F p u).re) q :=
    Complex.reCLM.contDiff.contDiffAt.comp q ((force v).sub (force u))
  have cm : ContDiffAt ℝ 1 (centreOfMass m) q := by
    unfold centreOfMass
    fun_prop
  apply ContDiffAt.prodMk (by fun_prop : ContDiffAt ℝ 1 (fun p : Fin n → ℂ => p u) q)
  apply ContDiffAt.prodMk (by fun_prop : ContDiffAt ℝ 1 (fun p : Fin n → ℂ => p v - 1) q)
  apply contDiffAt_pi.mpr
  intro i
  exact (force i).sub (mult.smul ((by fun_prop : ContDiffAt ℝ 1 (fun p : Fin n → ℂ => p i) q).sub cm))

theorem residual_zero (hq : IsCentralConfiguration m q) {u v : Fin n}
    (hu : q u = 0) (hv : q v = 1) :
  let F := fun (p : Fin n → ℂ) (i : Fin n) =>
    ∑ j ∈ univ.erase i, (m j / ‖p j - p i‖^3) • (p j - p i)
  let R := fun p : Fin n → ℂ =>
    (p u, p v - 1, fun i => F p i - (F p v - F p u).re • (p i - centreOfMass m p))
  R q = 0 := by
  intro F R
  obtain ⟨_,l,hl⟩ := hq
  have he (i) : F q i = l • (q i - centreOfMass m q) := hl i
  have h : (F q v - F q u).re = l := by
    rw [he,he,hv,hu,← smul_sub]
    simp
  unfold R
  rw [hu,hv,h,sub_self]
  simp [he]
  rfl

set_option maxHeartbeats 1200000 in
theorem compact_shapes (hm : ∀ i, 0 < m i) (u v : Fin n) :
    IsCompact {p : Fin n → ℂ | IsCentralConfiguration m p ∧ p u = 0 ∧ p v = 1 ∧
    (∀ i j, ‖p j - p i‖ ≤ 1) ∧ ∃ i, (p i).im ≠ 0} := by
  let S := {p : Fin n → ℂ | IsCentralConfiguration m p ∧ p u = 0 ∧ p v = 1 ∧
    (∀ i j, ‖p j - p i‖ ≤ 1) ∧ ∃ i, (p i).im ≠ 0}
  apply (isCompact_closedBall (0 : Fin n → ℂ) 1).of_isClosed_subset
  · change IsClosed S
    apply isClosed_of_closure_subset
    intro p hp
    have often := mem_closure_iff_frequently.mp hp
    have rel {T : Set (Fin n → ℂ)} (hT : IsClosed T) (h : S ⊆ T) : p ∈ T :=
      closure_minimal h hT hp
    have hu : p u = 0 := rel (isClosed_eq (continuous_apply u) continuous_const)
      (fun _ h => h.2.1)
    have hv : p v = 1 := rel (isClosed_eq (continuous_apply v) continuous_const)
      (fun _ h => h.2.2.1)
    have hd (i j) : ‖p j - p i‖ ≤ 1 :=
      rel (isClosed_le ((continuous_apply j).sub (continuous_apply i)).norm continuous_const)
        (fun _ h => h.2.2.2.1 i j)
    have hinj : Function.Injective p := by
      intro i j hij
      by_contra hne
      let C := (((n:ℝ)+1)^3 * (∑ t, m t)^2)
      have he : m i*m j ≤ C*‖p j-p i‖ :=
        rel (isClosed_le continuous_const
          (continuous_const.mul ((continuous_apply j).sub (continuous_apply i)).norm))
          (fun z h => separation hm h.1 h.2.1 h.2.2.1 h.2.2.2.1 i j hne)
      rw [hij,sub_self,norm_zero,mul_zero] at he
      exact (mul_pos (hm i) (hm j)).not_ge he
    refine ⟨?_,hu,hv,hd,?_⟩
    · let F := fun (p : Fin n → ℂ) (i : Fin n) =>
        ∑ j ∈ univ.erase i, (m j / ‖p j - p i‖^3) • (p j - p i)
      let R := fun p : Fin n → ℂ =>
        (p u, p v - 1, fun i => F p i - (F p v - F p u).re • (p i - centreOfMass m p))
      have cont : ContinuousAt R p := (smooth m u v hinj).continuousAt
      have hz : R p ∈ ({0} : Set (ℂ × ℂ × (Fin n → ℂ))) :=
        isClosed_singleton.mem_of_frequently_of_tendsto
          (often.mono (fun z h => residual_zero h.1 h.2.1 h.2.2.1)) cont
      change R p = 0 at hz
      refine ⟨hinj,(F p v - F p u).re,fun i => sub_eq_zero.mp ?_⟩
      exact congrFun (congrArg (fun z => z.2.2) hz) i
    · by_contra! real
      have strip : ∀ᶠ z in 𝓝 p, ∀ i j, i ≠ j →
          |(z j).im-(z i).im| < |(z j).re-(z i).re| := by
        apply eventually_all.mpr
        intro i
        apply eventually_all.mpr
        intro j
        by_cases e : i = j
        · simp [e]
        have he : (p j).re ≠ (p i).re := fun h => e (hinj (Complex.ext h.symm (by rw [real,real])))
        have lt : |(p j).im-(p i).im| < |(p j).re-(p i).re| := by
          rw [real,real,sub_self,abs_zero]
          exact abs_pos.mpr (sub_ne_zero.mpr he)
        have ho : IsOpen {z : Fin n → ℂ | |(z j).im-(z i).im| < |(z j).re-(z i).re|} :=
          isOpen_lt (by fun_prop) (by fun_prop)
        filter_upwards [ho.mem_nhds lt] with z hz _
        exact hz
      obtain ⟨z,hs,hz⟩ := (often.and_eventually strip).exists
      obtain ⟨i,hi⟩ := hs.2.2.2.2
      exact hi (no_strip hm hs.1 hs.2.1 hs.2.2.1 hz i)
  · intro p h
    rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1)]
    intro i
    simpa [h.2.1] using h.2.2.2.1 u i

theorem height (hm : ∀ i, 0 < m i) (hq : IsCentralConfiguration m q)
    {u v : Fin n} (hu : q u = 0) (hv : q v = 1)
    (hd : ∀ i j, ‖q j-q i‖ ≤ 1) (hy : ∃ i, (q i).im ≠ 0) :
    ∃ i j, i ≠ j ∧ m i*m j ≤ (((n:ℝ)+1)^3 * (∑ t, m t)^2) *
      (2 * |(q j).im - (q i).im|) := by
  have h : ¬ ∀ i j, i ≠ j → |(q j).im-(q i).im| < |(q j).re-(q i).re| := by
    obtain ⟨i,hi⟩ := hy
    exact fun hf => hi (no_strip hm hq hu hv hf i)
  push Not at h
  obtain ⟨i,j,ne,e⟩ := h
  refine ⟨i,j,ne,(separation hm hq hu hv hd i j ne).trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have he := pow_le_pow_left₀ (abs_nonneg _) e 2
  rw [sq_abs,sq_abs] at he
  have he' : ‖q j-q i‖^2 = ((q j).re-(q i).re)^2 + ((q j).im-(q i).im)^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im]
    ring
  have hnn := abs_nonneg ((q j).im - (q i).im)
  nlinarith [sq_abs ((q j).im - (q i).im)]

/- Local isolation is also necessary. Even though the local problem tests
all nearby zeros, a finite list of representatives already suffices to
exclude those zeros. No diameter condition is needed in this direction. -/
set_option maxHeartbeats 800000 in
theorem converse (m : Fin n → ℝ) (u v : Fin n) (T : Finset (Fin n → ℂ))
    (cover : ∀ p, IsCentralConfiguration m p →
      ¬ (∃ a b : ℂ, a ≠ 0 ∧ ∀ i, ∃ t : ℝ, p i = a * (t : ℂ) + b) →
      ∃ r ∈ T, ∃ a b : ℂ, a ≠ 0 ∧ ∀ i, p i = a * r i + b) :
  let F := fun (p : Fin n → ℂ) (i : Fin n) =>
    ∑ j ∈ univ.erase i, (m j / ‖p j - p i‖^3) • (p j - p i)
  let R := fun p : Fin n → ℂ =>
    (p u, p v - 1, fun i => F p i - (F p v - F p u).re • (p i - centreOfMass m p))
  ∀ q : Fin n → ℂ, Function.Injective q → (∃ i, (q i).im ≠ 0) →
    ∀ᶠ p in 𝓝 q, R p = 0 → p = q := by
  intro F R q hq hy
  obtain ⟨k,hk⟩ := hy
  have inj : ∀ᶠ p in 𝓝 q, Function.Injective p := by
    have hh : ∀ᶠ p in 𝓝 q, ∀ i j, i ≠ j → p i ≠ p j := by
      apply eventually_all.mpr
      intro i
      apply eventually_all.mpr
      intro j
      by_cases e : i=j
      · simp [e]
      have ho : IsOpen {p : Fin n → ℂ | p i ≠ p j} :=
        (isClosed_eq (continuous_apply i) (continuous_apply j)).isOpen_compl
      filter_upwards [ho.mem_nhds (hq.ne e)] with p hp _
      exact hp
    filter_upwards [hh] with p h i j he
    exact Classical.byContradiction (fun hn => h i j hn he)
  have hY : IsOpen {p : Fin n → ℂ | (p k).im ≠ 0} :=
    (isClosed_eq (Complex.continuous_im.comp (continuous_apply k)) continuous_const).isOpen_compl
  let rep := fun (r : Fin n → ℂ) i => (r i - r u) / (r v-r u)
  classical
  let S := (T.image rep : Finset (Fin n → ℂ))
  have havoid : ((↑S : Set (Fin n → ℂ)) \ {q})ᶜ ∈ 𝓝 q :=
    ((S.finite_toSet.sdiff).isClosed.isOpen_compl).mem_nhds (by simp)
  filter_upwards [inj,hY.mem_nhds hk,havoid] with p hi him hnh hz
  have hu : p u = 0 := congrArg Prod.fst hz
  have hv : p v = 1 := sub_eq_zero.mp (congrArg (fun z => z.2.1) hz)
  have hc : IsCentralConfiguration m p := by
    refine ⟨hi,(F p v-F p u).re,fun i => sub_eq_zero.mp ?_⟩
    exact congrFun (congrArg (fun z => z.2.2) hz) i
  have hnc : ¬ (∃ a b : ℂ, a ≠ 0 ∧ ∀ i, ∃ t : ℝ, p i = a * (t : ℂ) + b) := by
    rintro ⟨a,b,_,h⟩
    obtain ⟨r,hr⟩ := h u
    obtain ⟨s,hs⟩ := h v
    obtain ⟨t,ht⟩ := h k
    rw [hu] at hr
    rw [hv] at hs
    have h1 : a * ((s:ℂ)-r) = 1 := by linear_combination hr - hs
    have h2 : a * ((t:ℂ)-r) = p k := by linear_combination hr - ht
    have h3 : p k * ((s:ℂ)-r) = (t:ℂ)-r := by
      rw [← h2,mul_right_comm,h1,one_mul]
    have h4 := congrArg Complex.im h3
    simp at h4
    have hn : s-r ≠ 0 := by
      intro he
      rw [sub_eq_zero.mp he,sub_self,mul_zero] at h1
      exact zero_ne_one h1
    exact h4.elim (fun e => him e) hn
  obtain ⟨r,hr,a,b,_,he⟩ := cover p hc hnc
  have h1 : a * (r v-r u) = 1 := by rw [mul_sub]; linear_combination he u - he v - hu + hv
  have hrep : rep r = p := by
    funext i
    have hne : r v-r u ≠ 0 := fun e => by simp [e] at h1
    apply (div_eq_iff hne).mpr
    have hh : p i = a*(r i-r u) := by rw [mul_sub]; linear_combination he i - he u + hu
    rw [hh,mul_right_comm,h1,one_mul]
  by_contra hn
  exact hnh ⟨mem_image.mpr ⟨r,hr,hrep⟩,hn⟩

theorem finite_shapes (one : H1) (many : H2) (hn : 300 < n) (hm : ∀ i, 0 < m i)
    (u v : Fin n) :
    Set.Finite {p : Fin n → ℂ | IsCentralConfiguration m p ∧ p u = 0 ∧ p v = 1 ∧
    (∀ i j, ‖p j - p i‖ ≤ 1) ∧ ∃ i, (p i).im ≠ 0} := by
  apply (compact_shapes hm u v).finite
  apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
  intro q hq
  let F := fun (p : Fin n → ℂ) (i : Fin n) =>
    ∑ j ∈ univ.erase i, (m j / ‖p j - p i‖^3) • (p j - p i)
  let R := fun p : Fin n → ℂ =>
    (p u, p v - 1, fun i => F p i - (F p v - F p u).re • (p i - centreOfMass m p))
  have hz : R q = 0 := residual_zero hq.1 hq.2.1 hq.2.2.1
  let d := Module.finrank ℝ (LinearMap.ker (fderiv ℝ R q).toLinearMap)
  have iso : ∀ᶠ p in 𝓝 q, R p = 0 → p = q := by
    rcases (show d=0 ∨ d=1 ∨ 2 ≤ d by omega) with h|h|h
    · rw [← hz]
      exact regular_point (smooth m u v hq.1.1) h
    · exact one _ hn m hm u v q hq.1.1 hz hq.2.2.2.1 hq.2.2.2.2 h
    · exact many _ hn m hm u v q hq.1.1 hz hq.2.2.2.1 hq.2.2.2.2 h
  obtain ⟨U,hsub,ho,hU⟩ := mem_nhds_iff.mp iso
  refine ⟨U,ho,Set.eq_singleton_iff_unique_mem.mpr ⟨⟨hU,hq⟩,?_⟩⟩
  rintro p ⟨hp,hs⟩
  exact hsub hp (residual_zero hs.1 hs.2.1 hs.2.2.1)

theorem main : H1 → H2 → OMA.R_wpc_smale_6_central_configurations_R1_H2_R2_H2_R1.H2 := by
  intro one many n hn m hm _
  have allfin := Set.finite_iUnion (fun u => Set.finite_iUnion (fun v => finite_shapes one many hn hm u v))
  refine ⟨allfin.toFinset,?_⟩
  intro q hq nc
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,by omega⟩
  have hne : i ≠ j := by simp [i,j]
  let len := fun z : Fin n × Fin n => ‖q z.2 - q z.1‖
  obtain ⟨⟨u,v⟩,_,hmx⟩ := univ.exists_max_image len ⟨(i,j),mem_univ _⟩
  let a := q v-q u
  have ha : a ≠ 0 := norm_pos_iff.mp ((norm_pos_iff.mpr
    (sub_ne_zero.mpr (hq.1.ne hne.symm))).trans_le (hmx (i,j) (mem_univ _)))
  let p := fun t => a⁻¹ * q t + (-(a⁻¹ * q u))
  have cent : IsCentralConfiguration m p :=
    OMA.R_wpc_smale_6_central_configurations_R1_H2_R2.similarity_invariant
      n m q a⁻¹ (-(a⁻¹*q u)) hm (inv_ne_zero ha) hq
  have hu : p u = 0 := by unfold p;ring
  have hv : p v = 1 := by
    change a⁻¹ * q v + (-(a⁻¹ * q u)) = 1
    rw [← sub_eq_add_neg,← mul_sub,inv_mul_cancel₀ ha]
  have rep (t) : q t = a*p t + q u := by unfold p;field_simp [ha];ring
  refine ⟨p,allfin.mem_toFinset.mpr ?_,a,q u,ha,rep⟩
  apply Set.mem_iUnion.mpr
  refine ⟨u, Set.mem_iUnion.mpr ⟨v,cent,hu,hv,?_,?_⟩⟩
  · intro r s
    have he : p s-p r = a⁻¹ * (q s-q r) := by unfold p;ring
    rw [he,norm_mul,norm_inv,← div_eq_inv_mul]
    exact (div_le_one (norm_pos_iff.mpr ha)).mpr (hmx (r,s) (mem_univ _))
  · by_contra! real
    apply nc
    refine ⟨a,q u,ha,fun t => ⟨(p t).re,?_⟩⟩
    have hreal : ((p t).re : ℂ) = p t := Complex.ext rfl (by simp [real t])
    rw [hreal]
    exact rep t

end OMA.R_wpc_smale_6_central_configurations_R1_H2_R2_H2_R1_H2_R1

