import OMAStatements.S_oeis_a172164
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

namespace SpiralProof

open OMA.S_oeis_a172164

-- Both the angle and the adjusted radial increment lie between the
-- same two rational functions. Their gap is at most z^5/30.
noncomputable def L (w : ℝ) := (6+w)/(6+3*w)
noncomputable def U (w : ℝ) := (15+4*w)/(15+9*w)

lemma angle {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1) :
    z*L (z^2) ≤ Real.arctan z ∧ Real.arctan z ≤ z*U (z^2) := by
  have dl (x : ℝ) : HasDerivAt (fun y => Real.arctan y-y*L (y^2))
      (x^4*(6-3*x^2)/((1+x^2)*(6+3*x^2)^2)) x := by
    have d := hasDerivAt_pow 2 x
    convert (Real.hasDerivAt_arctan x).sub ((hasDerivAt_id' x).mul
      ((d.const_add 6).div ((d.const_mul 3).const_add 6) (by positivity))) using 1 <;>
      first | rfl | (norm_num; field_simp; ring)
  have du (x : ℝ) : HasDerivAt (fun y => y*U (y^2)-Real.arctan y)
      (36*x^6/((1+x^2)*(15+9*x^2)^2)) x := by
    have d := hasDerivAt_pow 2 x
    convert ((hasDerivAt_id' x).mul (((d.const_mul 4).const_add 15).div
      ((d.const_mul 9).const_add 15) (by positivity))).sub (Real.hasDerivAt_arctan x) using 1 <;>
      first | rfl | (norm_num; field_simp; ring)
  have a : MonotoneOn (fun y => Real.arctan y-y*L (y^2)) (Set.Icc 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun x _ => (dl x).continuousAt.continuousWithinAt)
      (fun x _ => (dl x).differentiableAt.differentiableWithinAt)
    intro x hx
    obtain ⟨h,k⟩ := interior_subset hx
    have : 0 ≤ 6-3*x^2 := by nlinarith
    rw [(dl x).deriv]
    positivity
  have b := monotone_of_hasDerivAt_nonneg du (fun x => by positivity)
  exact ⟨by simpa [sub_nonneg] using a (Set.left_mem_Icc.mpr zero_le_one) ⟨hz,hz'⟩ hz,
    by simpa [sub_nonneg] using b hz⟩

lemma radial {p q w : ℝ} (hp : 0 < p) (hq : 0 < q)
    (ep : p^2=1+7*w/6) (eq : q^2=1+w/6) (hw : 0 ≤ w) (h : w ≤ 1) :
    L w ≤ 2/(p+q) ∧ 2/(p+q) ≤ U w := by
  have t : (p+q)^2 = 4+8*w/3-(p-q)^2 := by linarith
  have s : (p+q)^2*(p-q)^2 = w^2 := by
    rw [←mul_pow,show (p+q)*(p-q)=w by linarith]
  have hs : 4 ≤ (p+q)^2 := by
    have : 1 ≤ p := by nlinarith
    have : 1 ≤ q := by nlinarith
    nlinarith
  have d : 4+8*w/3-w^2/4 ≤ (p+q)^2 := by
    linarith [mul_le_mul_of_nonneg_right hs (sq_nonneg (p-q))]
  have e : (p+q)^2 ≤ 4+8*w/3-w^2/9 := by
    have v : (p+q)^2 ≤ 9 := by linarith [sq_nonneg (p-q)]
    linarith [mul_le_mul_of_nonneg_right v (sq_nonneg (p-q))]
  unfold L U
  constructor <;> rw [div_le_div_iff₀ (by positivity) (by positivity),
    ←sq_le_sq₀ (by positivity) (by positivity),mul_pow,mul_pow]
  · linarith only [mul_le_mul_of_nonneg_right e (sq_nonneg (6+w)),sq_nonneg w,
      pow_nonneg hw 3,sq_nonneg (w^2),mul_le_mul_of_nonneg_right h (sq_nonneg w)]
  · linarith only [mul_le_mul_of_nonneg_right d (sq_nonneg (15+4*w)),sq_nonneg w,
      pow_nonneg hw 3,mul_le_mul_of_nonneg_right h (pow_nonneg hw 3)]

/-- The shift makes the cubic term of the square-root increment agree with
the cubic term of the triangle angle. -/
noncomputable def residual (n : ℕ) : ℝ := swept n - 2*Real.sqrt ((n:ℝ)+7/6)

/-- Each residual increment has absolute value bounded by the gap above. -/
theorem residual_step (n : ℕ) :
    |residual (n+1)-residual n| ≤ (1/Real.sqrt ((n:ℝ)+1))^5/30 := by
  let t := (n:ℝ)+1
  let r := Real.sqrt t
  let z := 1/r
  let p := Real.sqrt (1+7*z^2/6)
  let q := Real.sqrt (1+z^2/6)
  have ht : 0 < t := by dsimp [t]; positivity
  have hr : 0 < r := Real.sqrt_pos.mpr ht
  have hr2 : r^2=t := Real.sq_sqrt ht.le
  have hz : 0 ≤ z := by dsimp [z]; positivity
  have hrz : r*z=1 := by dsimp [z]; field_simp
  have ppos : 0 < p := Real.sqrt_pos.mpr (by positivity)
  have qpos : 0 < q := Real.sqrt_pos.mpr (by positivity)
  have p2 : p^2=1+7*z^2/6 := Real.sq_sqrt (by positivity)
  have q2 : q^2=1+z^2/6 := Real.sq_sqrt (by positivity)
  have rp : Real.sqrt (t+7/6)=r*p := by
    have a : (r*p)^2=t+7/6 := by rw [mul_pow,p2]; nlinarith [congrArg (fun x : ℝ => x^2) hrz]
    rw [← a,Real.sqrt_sq (by positivity)]
  have rq : Real.sqrt ((n:ℝ)+7/6)=r*q := by
    have a : (r*q)^2=(n:ℝ)+7/6 := by
      rw [mul_pow,q2]; dsimp [t] at hr2; nlinarith [congrArg (fun x : ℝ => x^2) hrz]
    rw [← a,Real.sqrt_sq (by positivity)]
  have diff : 2*(r*p-r*q)=z*(2/(p+q)) := by
    field_simp
    nlinarith [congrArg (fun x : ℝ => x*z) hrz, congrArg (fun x : ℝ => r*x) p2,
      congrArg (fun x : ℝ => r*x) q2]
  have hz' : z ≤ 1 := by
    rw [show z=1/r by rfl, div_le_iff₀ hr,one_mul]
    exact Real.one_le_sqrt.mpr (by dsimp [t]; simp)
  have a := angle hz hz'
  have b := radial ppos qpos p2 q2 (sq_nonneg z) (by nlinarith)
  have gap : z*U (z^2)-z*L (z^2) ≤ z^5/30 := by
    unfold U L
    field_simp
    linarith only [pow_nonneg hz 7,pow_nonneg hz 9]
  have inc : residual (n+1)-residual n = Real.arctan z-z*(2/(p+q)) := by
    unfold residual swept
    rw [Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]
    change _ + Real.arctan z - 2*Real.sqrt (t+7/6) - (_ - 2*Real.sqrt ((n:ℝ)+7/6)) = _
    rw [rp,rq]
    linarith
  rw [inc]
  change |Real.arctan z - z*(2/(p+q))| ≤ z^5/30
  rw [abs_le]
  constructor <;> linarith only [a.1,a.2,mul_le_mul_of_nonneg_left b.1 hz,
    mul_le_mul_of_nonneg_left b.2 hz,gap]

noncomputable def errorBound (k : ℕ) : ℝ := 1 / ((k:ℝ)*Real.sqrt k)/30

private theorem step_le_budget {k : ℕ} (hk : 0 < k) :
    (1/Real.sqrt ((k:ℝ)+1))^5/30 ≤ errorBound k - errorBound (k+1) := by
  let a := (k:ℝ)
  let r := Real.sqrt (a+1)
  have ha : 0<a := by dsimp [a]; exact_mod_cast hk
  have hs : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  have hr : 0 < r := Real.sqrt_pos.mpr (by linarith)
  have r2 : r^2=a+1 := Real.sq_sqrt (by linarith)
  have hh : Real.sqrt a ≤ r := Real.sqrt_le_sqrt (by linarith)
  have hsub : 1/(a*r) ≤ 1/(a*Real.sqrt a) := by
    apply one_div_le_one_div_of_le (by positivity)
    exact mul_le_mul_of_nonneg_left hh ha.le
  have hmain : (1/r)^5 ≤ 1/(a*r)-1/((a+1)*r) := by
    have aux : (1/r)^5 = 1 / ((a+1)^2*r) := by rw [← r2]; field_simp
    rw [aux]
    have pos : 0 < a+1 := by linarith
    apply (le_of_eq_of_le (b:=1/((a+1)*(a+1)*r)) (by ring_nf))
    calc
      _ ≤ 1/(a*(a+1)*r) := by
        apply one_div_le_one_div_of_le (by positivity)
        gcongr
        linarith
      _ = _ := by field_simp; ring
  unfold errorBound
  push_cast
  linarith only [hmain,hsub]

theorem residual_budget {k M : ℕ} (hk : 0 < k) (hkm : k ≤ M) :
    |residual M - residual k| ≤ errorBound k := by
  have h : |residual M-residual k| ≤ errorBound k-errorBound M := by
    induction M, hkm using Nat.le_induction with
    | base => simp
    | succ n hkn ih =>
      have triangle := abs_sub_le (residual (n+1)) (residual n) (residual k)
      have step := (residual_step n).trans (step_le_budget (hk.trans_le hkn))
      linarith
  have : 0 ≤ errorBound M := by unfold errorBound; positivity
  linarith

theorem swept_mono : Monotone swept := by
  apply monotone_nat_of_le_succ
  intro k
  simp only [swept, Finset.sum_range_succ, le_add_iff_nonneg_right]
  exact Real.arctan_nonneg.mpr (by positivity)

theorem exists_cross (j : ℕ) : ∃ k : ℕ, 2*Real.pi*j < swept k := by
  obtain ⟨u, hu⟩ := exists_nat_gt (2*Real.pi*j - residual 1 + errorBound 1)
  let k := (u+1)^2
  have hk : 1 ≤ k := by change 0 < (u+1)^2; positivity
  have lb := (abs_le.mp (residual_budget Nat.one_pos hk)).1
  have hroot : (u:ℝ)+1 ≤ Real.sqrt ((k:ℝ)+7/6) := by
    apply (Real.le_sqrt (by positivity) (by positivity)).mpr
    dsimp [k]; push_cast; nlinarith
  refine ⟨k, ?_⟩
  change -(errorBound 1) ≤ (swept k - 2*Real.sqrt ((k:ℝ)+7/6)) - residual 1 at lb
  linarith [Nat.cast_nonneg (α:=ℝ) u]

theorem crossing_spec {j : ℕ} (hj : 0 < j) : 2*Real.pi*j < swept (crossing j) := by
  rw [crossing, if_neg hj.ne']
  exact Nat.sInf_mem (exists_cross j)

theorem crossing_min {j k : ℕ} (hj : 0 < j) (hk : 2*Real.pi*j < swept k) :
    crossing j ≤ k := by
  rw [crossing, if_neg hj.ne']
  exact Nat.sInf_le hk

theorem crossing_mono : Monotone crossing := by
  intro i j hij
  by_cases i0 : i = 0
  · simp [i0,crossing]
  · have jp : 0 < j := by omega
    apply crossing_min (Nat.pos_of_ne_zero i0)
    apply lt_of_le_of_lt _ (crossing_spec jp)
    gcongr

lemma crossing_ge_two {j : ℕ} (hj : 0 < j) : 2 ≤ crossing j := by
  refine le_trans ?_ (crossing_mono (show 1 ≤ j from hj))
  by_contra! h
  have b := (crossing_spec Nat.one_pos).trans_le (swept_mono (show crossing 1 ≤ 1 by omega))
  norm_num [swept,Real.arctan_one] at b
  linarith [Real.pi_pos]

private theorem budget_sizes {n : ℕ} (h : 1 ≤ n) :
    0 ≤ errorBound n ∧ errorBound n ≤ 1/30 ∧
    1 ≤ Real.sqrt ((n:ℝ)+7/6) ∧
    Real.sqrt ((n:ℝ)+7/6)*errorBound n ≤ 1/20 := by
  have hnr : (1:ℝ) ≤ n := by exact_mod_cast h
  have hn : 0 < (n:ℝ) := by linarith
  have hs : 1 ≤ Real.sqrt (n:ℝ) := Real.one_le_sqrt.mpr (by linarith)
  have hr : 1 ≤ Real.sqrt ((n:ℝ)+7/6) := Real.one_le_sqrt.mpr (by linarith)
  have hspos : 0 < Real.sqrt (n:ℝ) := by linarith
  have hroot : Real.sqrt ((n:ℝ)+7/6) ≤ 3/2*Real.sqrt (n:ℝ) := by
    apply (Real.sqrt_le_iff).mpr
    exact ⟨by positivity, by nlinarith [Real.sq_sqrt hn.le]⟩
  have hsprod := mul_le_mul_of_nonneg_left hs hn.le
  unfold errorBound
  refine ⟨by positivity, ?_, hr, ?_⟩
  · rw [div_le_iff₀ (by norm_num),div_le_iff₀ (by positivity)]
    nlinarith
  · rw [← mul_div_assoc, div_le_iff₀ (by norm_num),←mul_div_assoc, mul_one, div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hnr hspos.le]

private theorem crossing_quadratic {j M : ℕ} (hm : 1 ≤ M) (hM : crossing j ≤ M) :
    let X := Real.pi*(j:ℝ) - residual M/2
    X^2 - 7/6 - 3/50 ≤ crossing j ∧ (crossing j : ℝ) ≤ X^2 - 7/6 + 1 + 3/50 := by
  intro X
  rcases Nat.eq_zero_or_pos j with rfl|hj
  · have b := abs_le.mp (residual_budget Nat.one_pos hm)
    have r : Real.sqrt (1+7/6 : ℝ) ≤ 1.475 := by
      rw [Real.sqrt_le_iff]; norm_num
    have l := Real.one_le_sqrt.mpr (by norm_num : (1:ℝ) ≤ 1+7/6)
    have a : residual 1 = Real.pi/4-2*Real.sqrt (1+7/6) := by
      norm_num [residual,swept,Real.arctan_one]
    have e : errorBound 1 = 1/30 := by norm_num [errorBound]
    have t : 1/2 ≤ X ∧ X ≤ 1.1 := by
      dsimp [X]; norm_num; constructor <;> linarith [b.1,b.2,Real.pi_gt_d4,Real.pi_lt_d4]
    rw [show crossing 0=0 by simp [crossing],Nat.cast_zero]
    constructor <;> nlinarith [t.1,t.2]
  have hlarge := crossing_ge_two hj
  obtain ⟨k,hk⟩ : ∃ k, crossing j = k+1 := ⟨crossing j-1, by omega⟩
  have hpos : 1 ≤ k := by omega
  have sk := crossing_spec hj
  rw [hk] at sk
  have prev : swept k ≤ 2*Real.pi*j := by
    by_contra! bad
    have c := crossing_min hj bad
    omega
  have a := abs_le.mp (residual_budget (k:=k) (M:=M) (by omega) (by omega))
  have b := abs_le.mp (residual_budget (k:=k+1) (M:=M) (by omega) (by omega))
  have asz := budget_sizes hpos
  have bsz := budget_sizes (n:=k+1) (by omega)
  let r := Real.sqrt ((k:ℝ)+7/6)
  let s := Real.sqrt (((k+1:ℕ):ℝ)+7/6)
  have rsq : r^2 = (k:ℝ)+7/6 := Real.sq_sqrt (by positivity)
  have ssq : s^2 = ((k+1:ℕ):ℝ)+7/6 := Real.sq_sqrt (by positivity)
  change -errorBound k ≤ residual M - (swept k - 2*r) ∧
    residual M - (swept k - 2*r) ≤ errorBound k at a
  change -errorBound (k+1) ≤ residual M - (swept (k+1) - 2*s) ∧
    residual M - (swept (k+1) - 2*s) ≤ errorBound (k+1) at b
  have lo : r-errorBound k/2 ≤ X := by
    dsimp only [X]; linarith [a.2]
  have hi : X ≤ s+errorBound (k+1)/2 := by
    dsimp only [X]; linarith [b.1]
  have pr : 0 ≤ r-errorBound k/2 := by change _ ≤ _; dsimp [r]; linarith [asz.2.1,asz.2.2.1]
  have px : 0 ≤ X := pr.trans lo
  have ls := mul_self_le_mul_self pr lo
  have us := mul_self_le_mul_self px hi
  have rr : r*errorBound k ≤ 1/20 := asz.2.2.2
  have e := sq_nonneg (errorBound k)
  have e' := mul_self_le_mul_self bsz.1 bsz.2.1
  have sr : s*errorBound (k+1) ≤ 1/20 := bsz.2.2.2
  rw [hk]
  push_cast at ssq ⊢
  constructor <;> nlinarith

end SpiralProof

open SpiralProof OMA.S_oeis_a172164

theorem OMA.solution : type_of% @OMA.S_oeis_a172164.main := by
  intro j
  let M := crossing (j+2)
  have hm : 1 ≤ M := le_trans (by decide : 1 ≤ 2) (crossing_ge_two (by omega))
  have h₀ := crossing_quadratic hm (crossing_mono (by omega : j ≤ j+2))
  have h₁ := crossing_quadratic hm (crossing_mono (by omega : j+1 ≤ j+2))
  have h₂ := crossing_quadratic (j:=j+2) hm le_rfl
  dsimp only at h₀ h₁ h₂
  push_cast at h₀ h₁ h₂
  set t := residual M/2
  have pid : 19.7 < 2*Real.pi^2 := by nlinarith [Real.pi_gt_d4, sq_nonneg (Real.pi-3.1415)]
  have piu : 2*Real.pi^2 < 19.75 := by
    have a := mul_self_lt_mul_self Real.pi_pos.le Real.pi_lt_d4
    nlinarith
  have polynomial : (Real.pi*((j:ℝ)+2)-t)^2 - 2*(Real.pi*((j:ℝ)+1)-t)^2
      +(Real.pi*(j:ℝ)-t)^2 = 2*Real.pi^2 := by ring
  have exactlow : (17:ℝ) < (crossing (j+2):ℝ)-2*(crossing (j+1):ℝ)+(crossing j:ℝ) := by
    linarith only [h₀.1,h₁.2,h₂.1,polynomial,pid]
  have exacthigh : (crossing (j+2):ℝ)-2*(crossing (j+1):ℝ)+(crossing j:ℝ) < 22 := by
    linarith only [h₀.2,h₁.1,h₂.2,polynomial,piu]
  have low : (17:ℤ) < (crossing (j+2):ℤ)-2*crossing (j+1)+crossing j := by exact_mod_cast exactlow
  have high : (crossing (j+2):ℤ)-2*crossing (j+1)+crossing j < 22 := by exact_mod_cast exacthigh
  simp only [Finset.mem_insert,Finset.mem_singleton]
  omega

