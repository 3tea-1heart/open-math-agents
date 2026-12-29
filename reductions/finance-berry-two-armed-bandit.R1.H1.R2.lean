import OMAReductions.R_finance_berry_two_armed_bandit_R1
import Mathlib

-- Credit: @Magicalliuning (Liuning Peng), with OpenAI Codex.
-- Source: https://www.dpmms.cam.ac.uk/~rrw1/research/unsolved.html
-- Equal means by @survexman. The large-scale bound is from @JasonZhu314 in R3.
-- Small-scale proof: https://github.com/Magicalliuning/math-research-supplements/tree/d094b9fb3af658af8e8dbae6e0f5c5e8f3473169/increments/berry/mass

namespace OMA.R_finance_berry_two_armed_bandit_R1_H1_R2
open OMA.S_finance_berry_two_armed_bandit
open Set Filter Topology

/-- The two end regions on a ray of fixed mean p and mass ratio r.
The horizon is n+1, and the two masses are s and r*s. -/
def H1 : Prop :=
  ∀ (n : ℕ) (p r s : ℝ), 0 < p → p < 1 → 1 ≤ r → 0 < s →
    (r = 1 ∨ 2*(n:ℝ)*s ≤ 1 ∨ s+n ≤ r*s+4) →
    pullSecond n (p*s) ((1-p)*s) (p*(r*s)) ((1-p)*(r*s)) ≤
      pullFirst n (p*s) ((1-p)*s) (p*(r*s)) ((1-p)*(r*s))

/-- Midpoint of two exact ties. Only rational ray parameters are needed.
The two scales are real. All shorter horizons on the same ray are available. -/
def H2 : Prop :=
  ∀ (n : ℕ) (p r : ℚ), 4 < n → 0 < (p:ℝ) → (p:ℝ) < 1 → 1 < (r:ℝ) →
    let g := fun (k : ℕ) (s : ℝ) =>
      pullFirst k (p*s) ((1-(p:ℝ))*s) (p*(r*s)) ((1-(p:ℝ))*(r*s)) -
      pullSecond k (p*s) ((1-(p:ℝ))*s) (p*(r*s)) ((1-(p:ℝ))*(r*s))
    (∀ k < n, ∀ s : ℝ, 0 < s → 0 ≤ g k s) →
    ∀ u v : ℝ, 0 < u → u < v → 1 ≤ 2*(n:ℝ)*u → r*v+4 ≤ v+n →
      g n u = 0 → g n v = 0 → 0 ≤ g n ((u+v)/2)

lemma between_zeros (f : ℝ → ℝ) (hf : Continuous f) {a x b : ℝ}
    (ax : a ≤ x) (xb : x ≤ b) (ha : 0 ≤ f a) (hx : f x < 0) (hb : 0 ≤ f b) :
    ∃ u v : ℝ, a ≤ u ∧ u < x ∧ x < v ∧ v ≤ b ∧ f u = 0 ∧ f v = 0 ∧
      ∀ w ∈ Ioo u v, f w < 0 := by
  have cl : IsClosed {z | 0 ≤ f z} := isClosed_le continuous_const hf
  obtain ⟨u,⟨⟨au,ux⟩,hu⟩,left⟩ := (isCompact_Icc.inter_right cl).exists_isMaxOn
    (show (Icc a x ∩ {z | 0 ≤ f z}).Nonempty from ⟨a,⟨le_rfl,ax⟩,ha⟩)
    (continuousOn_id (s := Icc a x ∩ {z | 0 ≤ f z}))
  obtain ⟨v,⟨⟨xv,vb⟩,hv⟩,right⟩ := (isCompact_Icc.inter_right cl).exists_isMinOn
    (show (Icc x b ∩ {z | 0 ≤ f z}).Nonempty from ⟨b,⟨xb,le_rfl⟩,hb⟩)
    (continuousOn_id (s := Icc x b ∩ {z | 0 ≤ f z}))
  change 0 ≤ f u at hu
  change 0 ≤ f v at hv
  have hleft (z : ℝ) (az : a ≤ z) (zx : z ≤ x) (f0 : 0 ≤ f z) : z ≤ u :=
    left (show z ∈ Icc a x ∩ {w | 0 ≤ f w} from ⟨⟨az,zx⟩,f0⟩)
  have hright (z : ℝ) (xz : x ≤ z) (zb : z ≤ b) (f0 : 0 ≤ f z) : v ≤ z :=
    right (show z ∈ Icc x b ∩ {w | 0 ≤ f w} from ⟨⟨xz,zb⟩,f0⟩)
  have l : u < x := lt_of_le_of_ne ux (by rintro rfl; linarith)
  have r : x < v := lt_of_le_of_ne xv (by rintro rfl; linarith)
  refine ⟨u,v,au,l,r,vb,?_,?_,?_⟩
  · obtain ⟨z,⟨uz,zx⟩,hz⟩ := intermediate_value_Icc' ux hf.continuousOn (show 0 ∈ Icc _ _ from ⟨hx.le,hu⟩)
    rwa [le_antisymm (hleft z (au.trans uz) zx hz.ge) uz] at hz
  · obtain ⟨z,⟨xz,zv⟩,hz⟩ := intermediate_value_Icc xv hf.continuousOn (show 0 ∈ Icc _ _ from ⟨hx.le,hv⟩)
    rwa [le_antisymm zv (hright z xz (zv.trans vb) hz.ge)] at hz
  intro w hw
  by_contra! h
  rcases le_total w x with wx | xw
  · exact hw.1.not_ge (hleft w (au.trans hw.1.le) wx h)
  exact hw.2.not_ge (hright w xw (hw.2.le.trans vb) h)

lemma val_cont (n : ℕ) (a b c d : ℝ → ℝ) (x : ℝ)
    (ha : ContinuousAt a x) (hb : ContinuousAt b x)
    (hc : ContinuousAt c x) (hd : ContinuousAt d x)
    (h₁ : 0 < a x) (h₂ : 0 < b x) (h₃ : 0 < c x) (h₄ : 0 < d x) :
    ContinuousAt (fun y => value n (a y) (b y) (c y) (d y)) x := by
  induction n generalizing a b c d with
  | zero => simp only [value]; exact continuousAt_const
  | succ n ih =>
    have u := ih (fun y => a y+1) b c d (ha.add continuousAt_const) hb hc hd
      (by simpa using add_pos h₁ one_pos) h₂ h₃ h₄
    have v := ih a (fun y => b y+1) c d ha (hb.add continuousAt_const) hc hd h₁
      (by simpa using add_pos h₂ one_pos) h₃ h₄
    have w := ih a b (fun y => c y+1) d ha hb (hc.add continuousAt_const) hd h₁ h₂
      (by simpa using add_pos h₃ one_pos) h₄
    have z := ih a b c (fun y => d y+1) ha hb hc (hd.add continuousAt_const) h₁ h₂ h₃
      (by simpa using add_pos h₄ one_pos)
    have A := (add_pos h₁ h₂).ne'
    have C := (add_pos h₃ h₄).ne'
    simp only [value]
    exact (((ha.div (ha.add hb) A).mul (continuousAt_const.add u)).add
      ((hb.div (ha.add hb) A).mul v)).max (((hc.div (hc.add hd) C).mul (continuousAt_const.add w)).add
      ((hd.div (hc.add hd) C).mul z))

lemma gap_cont (n : ℕ) (a b c d : ℝ → ℝ) (x : ℝ)
    (ha : ContinuousAt a x) (hb : ContinuousAt b x)
    (hc : ContinuousAt c x) (hd : ContinuousAt d x)
    (h₁ : 0 < a x) (h₂ : 0 < b x) (h₃ : 0 < c x) (h₄ : 0 < d x) :
    ContinuousAt (fun y => pullFirst n (a y) (b y) (c y) (d y) -
      pullSecond n (a y) (b y) (c y) (d y)) x := by
  have u := val_cont n (fun y => a y+1) b c d x (ha.add continuousAt_const) hb hc hd
    (by simpa using add_pos h₁ one_pos) h₂ h₃ h₄
  have v := val_cont n a (fun y => b y+1) c d x ha (hb.add continuousAt_const) hc hd h₁
    (by simpa using add_pos h₂ one_pos) h₃ h₄
  have w := val_cont n a b (fun y => c y+1) d x ha hb (hc.add continuousAt_const) hd h₁ h₂
    (by simpa using add_pos h₃ one_pos) h₄
  have z := val_cont n a b c (fun y => d y+1) x ha hb hc (hd.add continuousAt_const) h₁ h₂ h₃
    (by simpa using add_pos h₄ one_pos)
  have A := (add_pos h₁ h₂).ne'
  have C := (add_pos h₃ h₄).ne'
  exact (((ha.div (ha.add hb) A).mul (continuousAt_const.add u)).add
    ((hb.div (ha.add hb) A).mul v)).sub (((hc.div (hc.add hd) C).mul (continuousAt_const.add w)).add
    ((hd.div (hc.add hd) C).mul z))

lemma nearby (f : ℝ → ℝ) (x b : ℝ) (h : x < b) (hf : ContinuousAt f x) (hx : f x < 0) :
    ∃ q : ℚ, x < q ∧ (q:ℝ) < b ∧ f q < 0 := by
  obtain ⟨ε,he,w⟩ := Metric.eventually_nhds_iff.mp (hf.eventually (gt_mem_nhds hx))
  obtain ⟨q,l,u⟩ := exists_rat_btwn (show x < min b (x+ε) from lt_min h (by linarith))
  refine ⟨q,l,(lt_min_iff.mp u).1,w ?_⟩
  rw [Real.dist_eq,abs_of_pos (sub_pos.mpr l)]
  linarith [(lt_min_iff.mp u).2]

lemma rational_ray (closed : H1) (mid : H2) (p r : ℚ)
    (hp : 0 < (p:ℝ)) (hp1 : (p:ℝ) < 1) (hr : 1 < (r:ℝ)) (n : ℕ) :
    ∀ s : ℝ, 0 < s → pullSecond n (p*s) ((1-(p:ℝ))*s) (p*(r*s)) ((1-(p:ℝ))*(r*s)) ≤
      pullFirst n (p*s) ((1-(p:ℝ))*s) (p*(r*s)) ((1-(p:ℝ))*(r*s)) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro s hs
    by_contra! bad
    have e : 1 < 2*(n:ℝ)*s := lt_of_not_ge (fun h =>
      bad.not_ge (closed n p r s hp hp1 hr.le hs (Or.inr (Or.inl h))))
    have b : (r:ℝ)*s+4 < s+n := lt_of_not_ge (fun h =>
      bad.not_ge (closed n p r s hp hp1 hr.le hs (Or.inr (Or.inr h))))
    have hn : (4:ℝ) < n := by nlinarith
    have hn4 : 4 < n := by exact_mod_cast hn
    have hn0 : 0 < (n:ℝ) := by linarith
    have hr1 := sub_pos.mpr hr
    have hq := sub_pos.mpr hp1
    have rp : 0 < (r:ℝ) := by linarith
    let L := 1/(2*(n:ℝ))
    let U := ((n:ℝ)-4)/((r:ℝ)-1)
    have hl : 0 < L := by unfold L; positivity
    have ls : L < s := (div_lt_iff₀ (by positivity)).mpr (by linarith only [e])
    have su : s < U := (lt_div_iff₀ hr1).mpr (by linarith only [b])
    have hu := hs.trans su
    have low : 2*(n:ℝ)*L = 1 := mul_div_cancel₀ _ (by positivity)
    have high : (r:ℝ)*U+4 = U+n := by
      have hU : U*((r:ℝ)-1) = n-4 := div_mul_cancel₀ _ hr1.ne'
      linarith only [hU]
    let g := fun z : ℝ =>
      pullFirst n (p*z) ((1-(p:ℝ))*z) (p*(r*z)) ((1-(p:ℝ))*(r*z)) -
      pullSecond n (p*z) ((1-(p:ℝ))*z) (p*(r*z)) ((1-(p:ℝ))*(r*z))
    let f := fun z => g (max L z)
    have cf : Continuous f := by
      apply continuous_iff_continuousAt.mpr
      intro z
      have hm : 0 < max L z := hl.trans_le (le_max_left _ _)
      exact gap_cont n (fun w => p*max L w) (fun w => (1-(p:ℝ))*max L w)
        (fun w => p*(r*max L w)) (fun w => (1-(p:ℝ))*(r*max L w)) z
        (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
        (mul_pos hp hm) (mul_pos hq hm) (mul_pos hp (mul_pos rp hm)) (mul_pos hq (mul_pos rp hm))
    have atL : 0 ≤ f L := by
      unfold f g
      rw [max_self]
      exact sub_nonneg.mpr (closed n p r L hp hp1 hr.le hl (Or.inr (Or.inl low.le)))
    have atU : 0 ≤ f U := by
      unfold f g
      rw [max_eq_right (ls.trans su).le]
      exact sub_nonneg.mpr (closed n p r U hp hp1 hr.le hu (Or.inr (Or.inr high.ge)))
    have atS : f s < 0 := by unfold f g; rw [max_eq_right ls.le]; exact sub_neg.mpr bad
    obtain ⟨u,v,lu,us,sv,vu,zu,zv,no⟩ := between_zeros f cf ls.le su.le atL atS atU
    have uv := us.trans sv
    have u0 := hl.trans_le lu
    have lt : 1 ≤ 2*(n:ℝ)*u := low.ge.trans (mul_le_mul_of_nonneg_left lu (by positivity))
    have rt : (r:ℝ)*v+4 ≤ v+n := by
      linarith only [high,mul_le_mul_of_nonneg_left vu hr1.le]
    have fg (z : ℝ) (h : L ≤ z) : f z = g z := by unfold f; rw [max_eq_right h]
    rw [fg u lu] at zu
    rw [fg v (lu.trans uv.le)] at zv
    have neg := no ((u+v)/2) ⟨by linarith,by linarith⟩
    rw [fg _ (by linarith)] at neg
    exact neg.not_ge (mid n p r hn4 hp hp1 hr
      (fun m mn z hz => sub_nonneg.mpr (ih m mn z hz)) u v u0 uv lt rt zu zv)

lemma ray (closed : H1) (mid : H2) (n : ℕ) (p r s : ℝ)
    (hp : 0 < p) (hp1 : p < 1) (hr : 1 < r) (hs : 0 < s) :
    pullSecond n (p*s) ((1-p)*s) (p*(r*s)) ((1-p)*(r*s)) ≤
      pullFirst n (p*s) ((1-p)*s) (p*(r*s)) ((1-p)*(r*s)) := by
  have hq := sub_pos.mpr hp1
  have rp : 0 < r := by linarith
  let G := fun q t : ℝ =>
    pullFirst n (q*s) ((1-q)*s) (q*(t*s)) ((1-q)*(t*s)) -
    pullSecond n (q*s) ((1-q)*s) (q*(t*s)) ((1-q)*(t*s))
  by_contra! bad
  obtain ⟨q,pq,q1,bq⟩ := nearby (fun y => G y r) p 1 hp1
    (gap_cont n (fun y => y*s) (fun y => (1-y)*s) (fun y => y*(r*s)) (fun y => (1-y)*(r*s)) p
      (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
      (mul_pos hp hs) (mul_pos hq hs) (mul_pos hp (mul_pos rp hs)) (mul_pos hq (mul_pos rp hs)))
    (sub_neg.mpr bad)
  have q0 := hp.trans pq
  have nq := sub_pos.mpr q1
  obtain ⟨t,rt,_,bt⟩ := nearby (G q) r (r+1) (by linarith)
    (gap_cont n (fun _ => q*s) (fun _ => (1-(q:ℝ))*s) (fun y => q*(y*s)) (fun y => (1-(q:ℝ))*(y*s)) r
      (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
      (mul_pos q0 hs) (mul_pos nq hs) (mul_pos q0 (mul_pos rp hs)) (mul_pos nq (mul_pos rp hs))) bq
  exact bt.not_ge (sub_nonneg.mpr (rational_ray closed mid q t q0 q1 (hr.trans rt) n s hs))

theorem main : H1 → H2 → OMA.R_finance_berry_two_armed_bandit_R1.H1 := by
  intro closed mid n a b c d ha hb hc hd hm he
  let p := a/(a+b)
  let r := (c+d)/(a+b)
  have hs := add_pos ha hb
  have ht := add_pos hc hd
  have hp : 0 < p := div_pos ha hs
  have hp1 : p < 1 := (div_lt_one hs).mpr (by linarith)
  have hr : 1 ≤ r := (le_div_iff₀ hs).mpr (by linarith)
  have xa : p*(a+b) = a := div_mul_cancel₀ _ hs.ne'
  have xb : (1-p)*(a+b) = b := by linarith only [xa]
  have rt : r*(a+b) = c+d := div_mul_cancel₀ _ hs.ne'
  have yc : p*(c+d) = c := by unfold p; rw [he,div_mul_cancel₀ _ ht.ne']
  have yd : (1-p)*(c+d) = d := by linarith only [yc]
  have ans : pullSecond n (p*(a+b)) ((1-p)*(a+b)) (p*(r*(a+b))) ((1-p)*(r*(a+b))) ≤
      pullFirst n (p*(a+b)) ((1-p)*(a+b)) (p*(r*(a+b))) ((1-p)*(r*(a+b))) := by
    rcases hr.eq_or_lt with e|e
    · exact closed n p r _ hp hp1 hr hs (Or.inl e.symm)
    exact ray closed mid n p r _ hp hp1 e hs
  rwa [xa,xb,rt,yc,yd] at ans

end OMA.R_finance_berry_two_armed_bandit_R1_H1_R2
