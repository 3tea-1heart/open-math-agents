import OMAReductions.R_finance_berry_two_armed_bandit_R3
import Mathlib

-- Credit: @Magicalliuning (Liuning Peng), with OpenAI Codex.
-- Source: https://www.dpmms.cam.ac.uk/~rrw1/research/unsolved.html
-- The exchange identity and coordinate order come from R3 by @JasonZhu314
-- after @TommyMaHaoKun. The integer recurrence and density proof are adapted from
-- https://github.com/Magicalliuning/math-research-supplements/tree/6ec3fc81cf1eefcfd75326b89de05860677bcf45/increments/berry
-- The update size w is arbitrary. The input parameters are the numerators
-- divided by w. All arithmetic in the two steps is in the natural numbers.

namespace OMA.R_finance_berry_two_armed_bandit_R3_H2_R3
open OMA.S_finance_berry_two_armed_bandit
open OMA.R_finance_berry_two_armed_bandit_R3 (exchange monotone_gap swap_gap equal_actions finite_range)
open Filter Topology

/-- A failure erases any advantage. Only the two success terms remain. -/
def H1 : Prop :=
  ∀ (w : ℕ) (F : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ × ℕ), 0 < w →
    (∀ a b c d : ℕ, F 0 a b c d = (a*(c+d),c*(a+b))) →
    (∀ n a b c d : ℕ,
      let U := F n (a+w) b c d
      let V := F n a (b+w) c d
      let W := F n a b (c+w) d
      let Z := F n a b c (d+w)
      F (n+1) a b c d =
        ((c+d+(n+1)*w)*(a*(U.1-U.2)+b*(V.1-V.2)),
         (a+b+(n+1)*w)*(c*(W.2-W.1)+d*(Z.2-Z.1)))) →
    ∀ n a b c d : ℕ, 0 < a → 0 < b → 0 < c → 0 < d →
      a+b < c+d → a*d=c*b → c+d+4*w < a+b+(n+1)*w →
      (F n a b c d).2 ≤ (F n a b c d).1 →
      let U := F n (a+w) b c d
      let V := F n a (b+w) c d
      let W := F n a b (c+w) d
      V.1 ≤ V.2 →
      (a+b+(n+1)*w)*(c*(W.2-W.1)) ≤ (c+d+(n+1)*w)*(a*(U.1-U.2))

/-- Continuing on the first arm is strictly preferable even after a failure.
Only concentration differences greater than one observation matter here. -/
def H2 : Prop :=
  ∀ (w : ℕ) (F : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ × ℕ), 0 < w →
    (∀ a b c d : ℕ, F 0 a b c d = (a*(c+d),c*(a+b))) →
    (∀ n a b c d : ℕ,
      let U := F n (a+w) b c d
      let V := F n a (b+w) c d
      let W := F n a b (c+w) d
      let Z := F n a b c (d+w)
      F (n+1) a b c d =
        ((c+d+(n+1)*w)*(a*(U.1-U.2)+b*(V.1-V.2)),
         (a+b+(n+1)*w)*(c*(W.2-W.1)+d*(Z.2-Z.1)))) →
    ∀ n a b c d : ℕ, 0 < a → 0 < b → 0 < c → 0 < d →
      a+b < c+d → a*d=c*b → c+d+4*w < a+b+(n+1)*w →
      (F n a b c d).2 ≤ (F n a b c d).1 →
      let U := F n (a+w) b c d
      let V := F n a (b+w) c d
      let W := F n a b (c+w) d
      V.2 < V.1 → a+b+w < c+d →
      (a+b+(n+1)*w)*(c*(W.2-W.1)) ≤ (c+d+(n+1)*w)*(a*(U.1-U.2)+b*(V.1-V.2))

/-- Exhibit the unique natural-number recursion without assuming its existence. -/
lemma recurrence (w : ℕ) :
    ∃ F : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ × ℕ,
    (∀ a b c d : ℕ, F 0 a b c d = (a*(c+d),c*(a+b))) ∧
    (∀ n a b c d : ℕ,
      let U := F n (a+w) b c d
      let V := F n a (b+w) c d
      let W := F n a b (c+w) d
      let Z := F n a b c (d+w)
      F (n+1) a b c d =
        ((c+d+(n+1)*w)*(a*(U.1-U.2)+b*(V.1-V.2)),
         (a+b+(n+1)*w)*(c*(W.2-W.1)+d*(Z.2-Z.1)))) := by
  let F := Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → ℕ × ℕ)
    (fun a b c d => (a*(c+d),c*(a+b)))
    (fun n f a b c d =>
      let U := f (a+w) b c d
      let V := f a (b+w) c d
      let W := f a b (c+w) d
      let Z := f a b c (d+w)
      ((c+d+(n+1)*w)*(a*(U.1-U.2)+b*(V.1-V.2)),
       (a+b+(n+1)*w)*(c*(W.2-W.1)+d*(Z.2-Z.1))))
  exact ⟨F,fun _ _ _ _ => rfl,fun _ _ _ _ _ => rfl⟩

lemma rising_end (n : ℕ) (w x : ℝ) :
    (∏ i ∈ Finset.range (n+1), (x+i*w)) = (x+n*w)*∏ i ∈ Finset.range n, (x+i*w) := by
  rw [Finset.prod_range_succ,mul_comm]

lemma rising_start (n : ℕ) (w x : ℝ) :
    (∏ i ∈ Finset.range (n+1), (x+i*w)) = x*∏ i ∈ Finset.range n, (x+w+i*w) := by
  rw [Finset.prod_range_succ',mul_comm]
  simp only [Nat.cast_zero,zero_mul,add_zero,Nat.cast_succ]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  ring

lemma scale_pos (n w a b c d : ℕ) (hw : 0 < w)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    0 < (∏ i ∈ Finset.range (n+1), ((a:ℝ)+b+i*w)) *
        (∏ i ∈ Finset.range (n+1), ((c:ℝ)+d+i*w)) := by
  exact mul_pos (Finset.prod_pos (fun _ _ => by positivity)) (Finset.prod_pos (fun _ _ => by positivity))

lemma clip {u v : ℕ} {S z : ℝ} (hs : 0 ≤ S) (h : (u:ℝ)-v=S*z) :
    ((u-v : ℕ):ℝ) = S*max z 0 := by
  rw [mul_max_of_nonneg _ _ hs,mul_zero,← h]
  rcases le_total v u with hv|hu
  · rw [Nat.cast_sub hv, max_eq_left (sub_nonneg.mpr (by exact_mod_cast hv))]
  rw [Nat.sub_eq_zero_of_le hu,Nat.cast_zero,max_eq_right (sub_nonpos.mpr (by exact_mod_cast hu))]

lemma ratio (a b w : ℕ) (hw : 0 < w) :
    ((a:ℝ)/w)/(a/w+(b:ℝ)/w) = (a:ℝ)/(a+b) := by
  rw [← add_div,div_div_div_cancel_right₀ (by positivity)]

lemma shift (a w : ℕ) (hw : 0 < w) :
    (a:ℝ)/w + 1 = ((a+w:ℕ):ℝ)/w := by
  rw [Nat.cast_add,add_div,div_self (by positivity)]

/-- Multiplication by the two rising products exactly clears all denominators. -/
lemma grid (F : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ × ℕ) (w : ℕ)
    (start : ∀ a b c d : ℕ, F 0 a b c d = (a*(c+d),c*(a+b)))
    (nextF : ∀ n a b c d : ℕ,
      let U := F n (a+w) b c d
      let V := F n a (b+w) c d
      let W := F n a b (c+w) d
      let Z := F n a b c (d+w)
      F (n+1) a b c d =
        ((c+d+(n+1)*w)*(a*(U.1-U.2)+b*(V.1-V.2)),
         (a+b+(n+1)*w)*(c*(W.2-W.1)+d*(Z.2-Z.1))))
    (hw : 0 < w) :
    let g := (fun (n w a b c d : ℕ) =>
      pullFirst n ((a:ℝ)/w) ((b:ℝ)/w) ((c:ℝ)/w) ((d:ℝ)/w) -
      pullSecond n ((a:ℝ)/w) ((b:ℝ)/w) ((c:ℝ)/w) ((d:ℝ)/w))
    let scale := fun (n w a b c d : ℕ) =>
      (∏ i ∈ Finset.range (n+1), ((a:ℝ)+b+i*w)) * (∏ i ∈ Finset.range (n+1), ((c:ℝ)+d+i*w))
    let signed := fun z : ℕ × ℕ => (z.1:ℝ)-z.2
    ∀ n a b c d : ℕ, 0 < a → 0 < b → 0 < c → 0 < d →
    signed (F n a b c d) = scale n w a b c d * g n w a b c d := by
  intro g scale signed
  let rising := fun (w : ℝ) (n : ℕ) (s : ℝ) => ∏ i ∈ Finset.range n, (s+i*w)
  have g_step (n w a b c d : ℕ) (hw : 0 < w)
      (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
      g (n+1) w a b c d =
        a/((a:ℝ)+b) * max (g n w (a+w) b c d) 0 +
        b/((a:ℝ)+b) * max (g n w a (b+w) c d) 0 -
        (c/((c:ℝ)+d) * max (-g n w a b (c+w) d) 0 +
         d/((c:ℝ)+d) * max (-g n w a b c (d+w)) 0) := by
    dsimp only [g]
    rw [exchange n _ _ _ _ (by positivity) (by positivity)]
    dsimp only
    rw [ratio a b w hw, ratio c d w hw, shift a w hw, shift b w hw,shift c w hw,shift d w hw]
    rw [← add_div,← add_div,
      div_div_div_cancel_right₀ (by positivity),div_div_div_cancel_right₀ (by positivity)]

  have times_block (n : ℕ) (w a b c d u v : ℝ) (ha : 0 < a) (hb : 0 < b) :
      (c+d+(n+1:ℝ)*w) *
        (a*(rising w (n+1) (a+w+b)*rising w (n+1) (c+d)*u)
         + b*(rising w (n+1) (a+(b+w))*rising w (n+1) (c+d)*v)) =
      rising w (n+2) (a+b)*rising w (n+2) (c+d)*(a/(a+b)*u+b/(a+b)*v) := by
    have α : rising w (n+2) (c+d) = (c+d+((n+1:ℕ):ℝ)*w)*rising w (n+1) (c+d) := rising_end ..
    have β : rising w (n+2) (a+b) = (a+b)*rising w (n+1) (a+b+w) := rising_start ..
    rw [α,Nat.cast_succ,β,
      show a+w+b = a+b+w by ring,show a+(b+w)=a+b+w by ring]
    field_simp

  intro n a b c d ha hb hc hd
  induction n generalizing a b c d with
  | zero =>
    simp only [signed,start,scale,g,Finset.prod_range_succ,Finset.prod_range_zero,one_mul,Nat.cast_zero,zero_mul,pullFirst,pullSecond,value,
      Nat.cast_mul,Nat.cast_add,mul_one,add_zero,mul_zero,ratio a b w hw,ratio c d w hw]
    field_simp
  | succ n ih =>
    have h1 := clip (scale_pos n w (a+w) b c d hw (by omega) hb hc hd).le
      (ih _ _ _ _ (by omega) hb hc hd)
    have h2 := clip (scale_pos n w a (b+w) c d hw ha (by omega) hc hd).le
      (ih _ _ _ _ ha (by omega) hc hd)
    have z3 := ih a b (c+w) d ha hb (by omega) hd
    have z4 := ih a b c (d+w) ha hb hc (by omega)
    have h3 := clip (u:=(F n a b (c+w) d).2) (v:=(F n a b (c+w) d).1)
      (z:= -g n w a b (c+w) d) (scale_pos n w a b (c+w) d hw ha hb (by omega) hd).le
      (by unfold signed at z3; linarith only [z3])
    have h4 := clip (u:=(F n a b c (d+w)).2) (v:=(F n a b c (d+w)).1)
      (z:= -g n w a b c (d+w)) (scale_pos n w a b c (d+w) hw ha hb hc (by omega)).le
      (by unfold signed at z4; linarith only [z4])
    rw [g_step n w a b c d hw ha hb hc hd,mul_sub]
    rw [nextF]
    simp only [signed,Nat.cast_mul,Nat.cast_add,Nat.cast_one,h1,h2,h3,h4,scale]
    change _ = rising w (n+2) ((a:ℝ)+b) * rising w (n+2) ((c:ℝ)+d) * _ -
      rising w (n+2) ((a:ℝ)+b) * rising w (n+2) ((c:ℝ)+d) * _
    congr 1
    · exact times_block n _ _ _ _ _ _ _ (by positivity) (by positivity)
    · dsimp only [rising] at times_block ⊢
      have eq := times_block n w c d a b (max (-g n w a b (c+w) d) 0)
        (max (-g n w a b c (d+w)) 0) (by positivity) (by positivity)
      linarith only [eq]

lemma order_iff (F : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ × ℕ) (w : ℕ)
    (start : ∀ a b c d : ℕ, F 0 a b c d = (a*(c+d),c*(a+b)))
    (nextF : ∀ n a b c d : ℕ,
      let U := F n (a+w) b c d
      let V := F n a (b+w) c d
      let W := F n a b (c+w) d
      let Z := F n a b c (d+w)
      F (n+1) a b c d =
        ((c+d+(n+1)*w)*(a*(U.1-U.2)+b*(V.1-V.2)),
         (a+b+(n+1)*w)*(c*(W.2-W.1)+d*(Z.2-Z.1))))
    (hw : 0 < w) (n a b c d : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    pullSecond n ((a:ℝ)/w) ((b:ℝ)/w) ((c:ℝ)/w) ((d:ℝ)/w) ≤
    pullFirst n ((a:ℝ)/w) ((b:ℝ)/w) ((c:ℝ)/w) ((d:ℝ)/w) ↔
    (F n a b c d).2 ≤ (F n a b c d).1 := by
  have h := grid F w start nextF hw n a b c d ha hb hc hd
  dsimp only at h
  rw [← sub_nonneg,← mul_nonneg_iff_of_pos_left (scale_pos n w a b c d hw ha hb hc hd), ← h, sub_nonneg]
  exact Nat.cast_le

lemma cont (n : ℕ) (a b c d : ℝ → ℝ) (x : ℝ)
    (ha : ContinuousAt a x) (hb : ContinuousAt b x)
    (hc : ContinuousAt c x) (hd : ContinuousAt d x)
    (h₁ : 0 < a x) (h₂ : 0 < b x) (h₃ : 0 < c x) (h₄ : 0 < d x) :
    ContinuousAt (fun y => pullFirst n (a y) (b y) (c y) (d y) -
       pullSecond n (a y) (b y) (c y) (d y)) x := by
  induction n generalizing a b c d with
  | zero =>
    simp only [pullFirst,pullSecond,value,mul_zero,add_zero,mul_one]
    exact (ha.div (ha.add hb) (add_pos h₁ h₂).ne').sub (hc.div (hc.add hd) (add_pos h₃ h₄).ne')
  | succ n ih =>
    have u := ih (fun y => a y+1) b c d (ha.add continuousAt_const) hb hc hd
      (by simpa using add_pos h₁ one_pos) h₂ h₃ h₄
    have v := ih a (fun y => b y+1) c d ha (hb.add continuousAt_const) hc hd h₁
      (by simpa using add_pos h₂ one_pos) h₃ h₄
    have w := ih a b (fun y => c y+1) d ha hb (hc.add continuousAt_const) hd h₁ h₂
      (by simpa using add_pos h₃ one_pos) h₄
    have z := ih a b c (fun y => d y+1) ha hb hc (hd.add continuousAt_const) h₁ h₂ h₃
      (by simpa using add_pos h₄ one_pos)
    have abc := ha.add hb
    have cdc := hc.add hd
    have ap := (add_pos h₁ h₂).ne'
    have cp := (add_pos h₃ h₄).ne'
    let adv := fun a b c d => pullFirst n a b c d - pullSecond n a b c d
    have e : ContinuousAt (fun y =>
      a y/(a y+b y)*max (adv (a y+1) (b y) (c y) (d y)) 0 +
      b y/(a y+b y)*max (adv (a y) (b y+1) (c y) (d y)) 0 -
      (c y/(c y+d y)*max (-adv (a y) (b y) (c y+1) (d y)) 0 +
       d y/(c y+d y)*max (-adv (a y) (b y) (c y) (d y+1)) 0)) x :=
      (((ha.div abc ap).mul (u.max continuousAt_const)).add
        ((hb.div abc ap).mul (v.max continuousAt_const))).sub
        (((hc.div cdc cp).mul (w.neg.max continuousAt_const)).add
          ((hd.div cdc cp).mul (z.neg.max continuousAt_const)))
    apply e.congr
    filter_upwards [abc.eventually (lt_mem_nhds (add_pos h₁ h₂)),
      cdc.eventually (lt_mem_nhds (add_pos h₃ h₄))] with y h₅ h₆
    exact (exchange n (a y) (b y) (c y) (d y) h₅ h₆).symm

lemma nearby (f : ℝ → ℝ) (x z : ℝ) (hx : 0 < x) (hu : x < z)
    (hc : ContinuousAt f x) (hn : f x < 0) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ x < (a:ℝ)/b ∧ (a:ℝ)/b < z ∧ f ((a:ℝ)/b) < 0 := by
  have v : ∀ᶠ y in 𝓝 x, f y < 0 := hc.eventually (gt_mem_nhds hn)
  obtain ⟨ε,hε,w⟩ := Metric.eventually_nhds_iff.mp v
  obtain ⟨q,lo,hi⟩ := exists_rat_btwn (show x < min z (x+ε) from lt_min hu (by linarith))
  have nq : 0 < q := by exact_mod_cast (hx.trans lo)
  have num : 0 < q.num := Rat.num_pos.mpr nq
  have hd : 0 < q.den := q.den_pos
  have he : (q.num.toNat:ℝ) / q.den = (q:ℝ) := by
    rw [Rat.cast_def]
    have hn' : (q.num.toNat:ℝ) = (q.num:ℝ) := by exact_mod_cast Int.toNat_of_nonneg num.le
    rw [hn']
  refine ⟨q.num.toNat,q.den,by omega,hd,?_,?_,?_⟩
  · rwa [he]
  · rw [he]; exact (lt_min_iff.mp hi).1
  rw [he]
  apply w
  rw [Real.dist_eq,abs_of_pos (sub_pos.mpr lo)]
  linarith [(lt_min_iff.mp hi).2]

lemma rational (n : ℕ) (h : ∀ w a b c d : ℕ, 0 < w → 0 < a → 0 < b → 0 < c → 0 < d →
      a+b<c+d → a*d=c*b →
      pullSecond n ((a:ℝ)/w) ((b:ℝ)/w) ((c:ℝ)/w) ((d:ℝ)/w) ≤
      pullFirst n ((a:ℝ)/w) ((b:ℝ)/w) ((c:ℝ)/w) ((d:ℝ)/w)) (i j s u t v : ℕ)
    (hi : 0 < i) (hj : i < j) (hs : 0 < s) (hu : 0 < u) (ht : 0 < t) (hv : 0 < v)
    (hst : (s:ℝ)/u < (t:ℝ)/v) :
    let p := (i:ℝ)/j
    0 ≤ pullFirst n (p*((s:ℝ)/u)) ((1-p)*((s:ℝ)/u)) (p*((t:ℝ)/v)) ((1-p)*((t:ℝ)/v)) -
        pullSecond n (p*((s:ℝ)/u)) ((1-p)*((s:ℝ)/u)) (p*((t:ℝ)/v)) ((1-p)*((t:ℝ)/v)) := by
  have hj' : 0 < j := hi.trans hj
  have hp : 0 < j-i := Nat.sub_pos_of_lt hj
  have st : s*v < t*u := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)] at hst
    exact_mod_cast hst
  have lo : i*s*v + (j-i)*s*v < i*t*u + (j-i)*t*u := by
    rw [← add_mul,← add_mul,← add_mul,← add_mul,add_tsub_cancel_of_le hj.le]
    rw [mul_assoc,mul_assoc]
    exact Nat.mul_lt_mul_of_pos_left st hj'
  have claim := sub_nonneg.mpr (h (j*u*v) (i*s*v) ((j-i)*s*v) (i*t*u) ((j-i)*t*u)
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    lo (by ring))
  dsimp only
  convert claim using 3 <;> push_cast [Nat.cast_sub hj.le] <;> field_simp

/-- A strict violation persists while approximating the common mean and both masses. -/
lemma real_priors (n : ℕ) (h : ∀ w a b c d : ℕ, 0 < w → 0 < a → 0 < b → 0 < c → 0 < d →
      a+b<c+d → a*d=c*b →
      pullSecond n ((a:ℝ)/w) ((b:ℝ)/w) ((c:ℝ)/w) ((d:ℝ)/w) ≤
      pullFirst n ((a:ℝ)/w) ((b:ℝ)/w) ((c:ℝ)/w) ((d:ℝ)/w)) (p s t : ℝ)
    (hp : 0 < p) (hp1 : p < 1) (hs : 0 < s) (hst : s < t) :
    0 ≤ pullFirst n (p*s) ((1-p)*s) (p*t) ((1-p)*t) -
        pullSecond n (p*s) ((1-p)*s) (p*t) ((1-p)*t) := by
  have ht := hs.trans hst
  have hf := sub_pos.mpr hp1
  let F := fun q r v => pullFirst n (q*r) ((1-q)*r) (q*v) ((1-q)*v) -
    pullSecond n (q*r) ((1-q)*r) (q*v) ((1-q)*v)
  by_contra! bad
  obtain ⟨i,j,hi,hj,_,hl,x⟩ := nearby (fun q => F q s t) p 1 hp hp1
    (cont n (fun q => q*s) (fun q => (1-q)*s) (fun q => q*t) (fun q => (1-q)*t) p
      (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
      (by simpa using mul_pos hp hs) (by simpa using mul_pos hf hs)
      (by simpa using mul_pos hp ht) (by simpa using mul_pos hf ht)) bad
  let q := (i:ℝ)/j
  have hq : 0 < q := by unfold q; positivity
  have hq1 : 0 < 1-q := sub_pos.mpr hl
  obtain ⟨r,u,hr,hu,_,hrt,y⟩ := nearby (fun w => F q w t) s t hs hst
    (cont n (fun w => q*w) (fun w => (1-q)*w) (fun _ => q*t) (fun _ => (1-q)*t) s
      (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
      (mul_pos hq hs) (mul_pos hq1 hs) (mul_pos hq ht) (mul_pos hq1 ht)) x
  have hru : 0 < (r:ℝ)/u := by positivity
  obtain ⟨w,v,hw,hv,htw,_,z⟩ := nearby (F q ((r:ℝ)/u)) t (t+1) ht (by linarith)
    (cont n (fun _ => q*((r:ℝ)/u)) (fun _ => (1-q)*((r:ℝ)/u)) (fun w => q*w)
      (fun w => (1-q)*w) t (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
      (mul_pos hq hru) (mul_pos hq1 hru) (mul_pos hq ht) (mul_pos hq1 ht)) y
  have hij : i < j := by
    have ho := (div_lt_one (by positivity : 0 < (j:ℝ))).mp hl
    exact_mod_cast ho
  exact z.not_ge (rational n h i j r u w v hi hij hr hu hw hv (hrt.trans htw))

lemma extend (n : ℕ)
    (ih : ∀ (a b c d : ℝ), 0 < a → 0 < b → 0 < c → 0 < d →
      a+b ≤ c+d → a/(a+b)=c/(c+d) → pullSecond n a b c d ≤ pullFirst n a b c d)
    (a b c d : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hm : a+b ≤ c+d) (he : c/(c+d) ≤ a/(a+b)) :
    pullSecond n a b c d ≤ pullFirst n a b c d := by
  let p := c/(c+d)
  have hp : 0 < p := by unfold p; positivity
  have hf : 0 < 1-p := sub_pos.mpr ((div_lt_one (by positivity)).mpr (by linarith))
  have eq : p*(a+b)+(1-p)*(a+b)=a+b := by ring
  have key := ih (p*(a+b)) ((1-p)*(a+b)) c d (by positivity) (by positivity) hc hd
    (by rwa [eq]) (by rw [eq,mul_div_cancel_right₀ _ (by positivity)])
  have le : p*(a+b) ≤ a := (le_div_iff₀ (by positivity)).mp he
  exact sub_nonneg.mp ((sub_nonneg.mpr key).trans
    (monotone_gap n _ _ a b c d (by positivity) hb hc hd le (by linarith)))

lemma integer_step (step₁ : H1) (step₂ : H2) (n : ℕ)
    (ih : ∀ (a b c d : ℝ), 0 < a → 0 < b → 0 < c → 0 < d →
      a+b ≤ c+d → a/(a+b)=c/(c+d) → pullSecond n a b c d ≤ pullFirst n a b c d)
    (w a b c d : ℕ) (hw : 0 < w) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) (hs : a+b<c+d) (he : a*d=c*b) :
    pullSecond (n+1) ((a:ℝ)/w) ((b:ℝ)/w) ((c:ℝ)/w) ((d:ℝ)/w) ≤
      pullFirst (n+1) ((a:ℝ)/w) ((b:ℝ)/w) ((c:ℝ)/w) ((d:ℝ)/w) := by
  have hW : (0:ℝ) < w := by positivity
  let A := (a:ℝ)/w
  let B := (b:ℝ)/w
  let C := (c:ℝ)/w
  let D := (d:ℝ)/w
  have hA : 0 < A := by unfold A; positivity
  have hB : 0 < B := by unfold B; positivity
  have hC : 0 < C := by unfold C; positivity
  have hD : 0 < D := by unfold D; positivity
  have hm : A+B ≤ C+D := by
    unfold A B C D
    rw [← add_div,← add_div,div_le_div_iff_of_pos_right hW]
    exact_mod_cast hs.le
  have hmean : A/(A+B)=C/(C+D) := by
    unfold A B C D
    rw [ratio a b w hw,ratio c d w hw,div_eq_div_iff (by positivity) (by positivity)]
    have u : (a:ℝ)*d = (c:ℝ)*b := by exact_mod_cast he
    linarith
  by_cases short : a+b+(n+1)*w ≤ c+d+4*w
  · apply finite_range _ _ _ _ _ hA hB hC hD hm hmean.ge
    unfold A B C D
    have h : (a:ℝ)+b+(n+1:ℝ)*w ≤ c+d+4*(w:ℝ) := by exact_mod_cast short
    field_simp
    push_cast
    linarith
  have long := lt_of_not_ge short
  obtain ⟨F,z,recF⟩ := recurrence w
  have link := order_iff F w z recF hw
  have root := ih A B C D hA hB hC hD hm hmean
  have prev := (link n a b c d ha hb hc hd).mp root
  have opp := monotone_gap n C (D+1) C D A B hC hD hA hB le_rfl (by linarith)
  rw [swap_gap n C D A B] at opp
  have Z : (F n a b c (d+w)).2 ≤ (F n a b c (d+w)).1 := by
    apply (link n a b c _ ha hb hc (by omega)).mp
    rw [← shift d w hw]
    change pullSecond n A B C (D+1) ≤ pullFirst n A B C (D+1)
    apply sub_nonneg.mp
    rw [swap_gap]
    linarith
  apply (link (n+1) a b c d ha hb hc hd).mpr
  rw [recF n a b c d]
  dsimp only
  rw [Nat.sub_eq_zero_of_le Z,mul_zero,add_zero]
  rcases le_or_gt (F n a (b+w) c d).1 (F n a (b+w) c d).2 with lose | win
  · rw [Nat.sub_eq_zero_of_le lose,mul_zero,add_zero]
    exact step₁ w F hw z recF n a b c d ha hb hc hd hs he long prev lose
  have room : a+b+w < c+d := by
    by_contra! not_room
    have bound : C+D ≤ A+(B+1) := by
      unfold A B C D
      rw [← add_div,← add_assoc,← add_div]
      have h : (c:ℝ)+d ≤ a+b+(w:ℝ) := by exact_mod_cast not_room
      field_simp
      linarith
    have below : A/(A+(B+1)) ≤ C/(C+D) := by
      rw [← hmean]
      exact div_le_div_of_nonneg_left hA.le (by positivity) (by linarith)
    have claim := extend n ih C D A (B+1) hC hD hA (by positivity) bound below
    have inv : pullFirst n A (B+1) C D ≤ pullSecond n A (B+1) C D := by
      apply sub_nonpos.mp
      rw [swap_gap]
      linarith
    have strong : pullSecond n A (B+1) C D < pullFirst n A (B+1) C D := by
      have v := grid F w z recF hw n a (b+w) c d ha (by omega) hc hd
      dsimp only at v
      rw [← shift b w hw] at v
      apply sub_pos.mp
      apply pos_of_mul_pos_right _ (scale_pos n w a (b+w) c d hw ha (by omega) hc hd).le
      rw [← v]
      exact sub_pos.mpr (Nat.cast_lt.mpr win)
    exact strong.not_ge inv
  exact step₂ w F hw z recF n a b c d ha hb hc hd hs he long prev win room

lemma all_equal (step₁ : H1) (step₂ : H2) (n : ℕ) :
    ∀ (a b c d : ℝ), 0 < a → 0 < b → 0 < c → 0 < d →
      a+b ≤ c+d → a/(a+b)=c/(c+d) → pullSecond n a b c d ≤ pullFirst n a b c d := by
  induction n with
  | zero =>
    intro a b c d _ _ _ _ _ he
    simpa [pullFirst,pullSecond,value] using he.ge
  | succ n ih =>
    intro a b c d ha hb hc hd he hm
    rcases he.eq_or_lt with same | lt
    · rw [same] at hm
      have eq := (div_left_inj' (by positivity : c+d ≠ 0)).mp hm
      subst c
      rw [show d = b by linarith,equal_actions]
    let p := c/(c+d)
    have hp : 0 < p := by unfold p; positivity
    have hp1 : p < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    have key := real_priors (n+1) (integer_step step₁ step₂ n ih) p (a+b) (c+d) hp hp1
      (add_pos ha hb) lt
    have x : p*(a+b)=a := by unfold p; rw [←hm,div_mul_cancel₀ _ (by positivity)]
    have y : p*(c+d)=c := div_mul_cancel₀ _ (by positivity)
    rw [x,y,show (1-p)*(a+b)=b by linarith,show (1-p)*(c+d)=d by linarith] at key
    exact sub_nonneg.mp key

theorem main : H1 → H2 → OMA.R_finance_berry_two_armed_bandit_R3.H2 := by
  intro h₁ h₂ n a b c d ha hb hc hd he ht _ _
  exact all_equal h₁ h₂ n a b c d ha hb hc hd ht.le he

end OMA.R_finance_berry_two_armed_bandit_R3_H2_R3
