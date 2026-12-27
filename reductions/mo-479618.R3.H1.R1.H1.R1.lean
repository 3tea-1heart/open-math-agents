import OMAReductions.R_mo_479618_R3_H1_R1

-- Reduction mo-479618.R3.H1.R1.H1.R1 of step mo-479618.R3.H1.R1.H1
-- Credit: @czm111111

namespace OMA.R_mo_479618_R3_H1_R1_H1_R1

open Finset PascalPeaks

/-!
A seven-entry test for the stopping problem. After seeing the six tosses
we may stop or take a second generation of five independent tosses.
We show that the option is profitable for every normalized peak when
9/40 ≤ p ≤ 1. No condition on the tails of the row is needed in this range.

For 0 < p < 9/40 a one-generation test bounds the ratio of the two
neighbours in any putative counterexample. A peak with zero neighbours
can be replaced by a pair of adjacent peaks in the difference row.
The remaining cases are a pair of peaks with constrained flanks (H1)
and a strict local peak with nonzero, comparable neighbours (H2).

We use the window recurrence, Bernoulli marginals and the drift and
energy estimates of @0thomas in reductions/mo-479618.R3.lean.
-/

private theorem toss (p : ℝ) {n : ℕ} (f : (Fin (n+1) → Bool) → ℝ) :
    (∑ e : Fin (n+1) → Bool, (∏ i, if e i then p else 1-p) * f e) =
      p * (∑ e : Fin n → Bool, (∏ i, if e i then p else 1-p) * f (Fin.cons true e)) +
      (1-p) * (∑ e : Fin n → Bool, (∏ i, if e i then p else 1-p) * f (Fin.cons false e)) := by
  let E := Fin.consEquiv (fun _ : Fin (n+1) => Bool)
  rw [← Equiv.sum_comp E, Fintype.sum_prod_type, Fintype.sum_bool, mul_sum, mul_sum]
  congr 1 <;> refine sum_congr rfl fun e _ => ?_ <;>
    rw [Fin.prod_univ_succ, mul_assoc] <;> rfl

private theorem toss_mono {p r : ℝ} (hp : 0 ≤ p) (hr : r ≤ 1) (h : p ≤ r)
    {n : ℕ} (f : (Fin n → Bool) → ℝ) (mon : Monotone f) :
    (∑ e, (∏ i, if e i then p else 1-p) * f e) ≤
      ∑ e, (∏ i, if e i then r else 1-r) * f e := by
  induction n with
  | zero => simp
  | succ n ih =>
    have m (b : Bool) : Monotone (fun e : Fin n → Bool => f (Fin.cons b e)) := by
      intro u v huv
      apply mon
      intro i
      cases i using Fin.cases with
      | zero => simp
      | succ i => simpa using huv i
    rw [toss p, toss r]
    refine le_trans (add_le_add (mul_le_mul_of_nonneg_left (ih _ (m true)) hp)
      (mul_le_mul_of_nonneg_left (ih _ (m false)) (by linarith : 0 ≤ 1-p))) ?_
    have diff : (∑ e : Fin n → Bool, (∏ i, if e i then r else 1-r) * f (Fin.cons false e)) ≤
        ∑ e : Fin n → Bool, (∏ i, if e i then r else 1-r) * f (Fin.cons true e) := by
      refine sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (mon ?_) (prob_nonneg (hp.trans h) hr e)
      intro i
      cases i using Fin.cases <;> simp
    nlinarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr diff)]

/-- Separate out the middle toss, its two neighbours and the two ends. -/
private theorem toss_five (p : ℝ) (f : (Fin 5 → Bool) → ℝ) :
    let b := fun i : Bool => if i then p else 1-p
    (∑ e, (∏ i, b (e i)) * f e) =
      ∑ m : Bool, b m * ∑ a : Bool, b a * ∑ c : Bool, b c *
        ∑ l : Bool, b l * ∑ r : Bool, b r * f ![l,a,m,c,r] := by
  intro b
  let E : (Fin 5 → Bool) ≃ Bool × Bool × Bool × Bool × Bool :=
    { toFun := fun e => (e 2,e 1,e 3,e 0,e 4)
      invFun := fun t => ![t.2.2.2.1,t.2.1,t.1,t.2.2.1,t.2.2.2.2]
      left_inv := by intro e; funext i; fin_cases i <;> rfl
      right_inv := by rintro ⟨m,a,c,l,r⟩; rfl }
  rw [← Equiv.sum_comp E.symm]
  simp only [Fintype.sum_prod_type,mul_sum]
  refine sum_congr rfl fun m _ => sum_congr rfl fun a _ => sum_congr rfl fun c _ =>
    sum_congr rfl fun l _ => sum_congr rfl fun r _ => ?_
  rw [Fin.prod_univ_succ, Fin.prod_univ_four]
  change b l * (b a * b m * b c * b r) * f ![l,a,m,c,r] = _
  ring

private theorem avg_lb {f : Bool → ℝ} {m : ℝ} (hf : ∀ i, m ≤ f i) :
    m ≤ ∑ i : Bool, (if i then (9/40 : ℝ) else 1-9/40) * f i := by
  simp only [Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte]
  linarith [hf true, hf false]

/-- Two outer edges, with a competing floor from the interior.
If an outer edge fires we can use its sum, and if both fail we can
also use the average of the two differences. -/
private theorem end_pair (L U V R h w D : ℝ) (hw : 2*w=U+V) (hd : 0 ≤ D)
    (f : Bool → Bool → ℝ) (floor : ∀ i j, h-w+D ≤ f i j)
    (left : ∀ i j, (if i then L+U else |L-U|) ≤ f i j)
    (right : ∀ i j, (if j then V+R else |V-R|) ≤ f i j) :
    let b := fun i : Bool => if i then (9/40 : ℝ) else 1-9/40
    h-w + 2*(1-(31/40)^2)*max (2*w-h) 0 + (2*(31/40)^2-1)*D ≤
      ∑ i : Bool, b i * ∑ j : Bool, b j * f i j := by
  intro b
  rcases le_total (2*w-h) 0 with a|a
  · rw [max_eq_right a]
    refine le_trans (b := h-w+D) (by linarith) ?_
    exact avg_lb (fun i => avg_lb (floor i))
  · rw [max_eq_left a]
    have l1 : L+U ≤ f true true := left true true
    have l2 : L+U ≤ f true false := left true false
    have r1 : V+R ≤ f true true := right true true
    have r2 : V+R ≤ f false true := right false true
    have l0 : |L-U| ≤ f false false := left false false
    have r0 : |V-R| ≤ f false false := right false false
    have k := floor false false
    simp only [b,Fintype.sum_bool,Bool.false_eq_true,↓reduceIte]
    linarith only [hw,l1,l2,r1,r2,l0,r0,k,neg_le_abs (L-U),le_abs_self (V-R)]

private theorem inner_pair (U X Y V h w D E : ℝ) (hh : 2*h=X+Y) (hw : 2*w=U+V)
    (he : 2*E = |U+X-(Y+V)|)
    (f : Bool → Bool → ℝ)
    (l : ∀ j, U+X ≤ f true j) (r : ∀ i, Y+V ≤ f i true)
    (floor : h-w + 2*(1-(31/40)^2)*max (2*w-h) 0 + (2*(31/40)^2-1)*D ≤ f false false) :
    let b := fun i : Bool => if i then (9/40 : ℝ) else 1-9/40
    (1+9/40)*h - (31/40)*(2*(31/40)^2-1)*w +
      (31/40)^3*2*(1-(31/40)^2)*max (2*w-h) 0 +
      (31/40)^3*(2*(31/40)^2-1)*D + (31/40)*(9/40)^2*E ≤
      9/40 * (2*h) + (1-9/40) * ∑ i : Bool, b i * ∑ j : Bool, b j * f i j := by
  intro b
  have H : h+w+E ≤ f true true := by
    rcases le_total 0 (U+X-(Y+V)) with e|e
    · rw [abs_of_nonneg e] at he
      linarith [l true]
    · rw [abs_of_nonpos e] at he
      linarith [r true]
  simp only [b,Fintype.sum_bool,Bool.false_eq_true,↓reduceIte]
  linarith only [H, l false, r false, hh, hw, floor]

/-- A lower bound for the second layer using priority from the centre
outwards. Two separate terms measure imbalance on the inner pair. -/
theorem second_bound (z : Fin 6 → ℝ)
    (h w D E : ℝ) (hh : 2*h=z 2+z 3) (hw : 2*w=z 1+z 4)
    (hd : 2*D = |z 2-z 1-(z 3-z 4)|) (he : 2*E = |z 1+z 2-(z 3+z 4)|) :
    (1+9/40)*h - (31/40)*(2*(31/40)^2-1)*w +
      (31/40)^3*2*(1-(31/40)^2)*max (2*w-h) 0 +
      (31/40)^3*(2*(31/40)^2-1)*D + (31/40)*(9/40)^2*E ≤
      ∑ e : Fin 5 → Bool, (∏ i, if e i then (9/40 : ℝ) else 1-9/40) *
        (univ.sup' univ_nonempty (fun i =>
          if e i then z i.castSucc + z i.succ else |z i.castSucc - z i.succ|)) := by
  let b := fun i : Bool => if i then (9/40 : ℝ) else 1-9/40
  let F (e : Fin 5 → Bool) := univ.sup' univ_nonempty (fun i =>
    if e i then z i.castSucc + z i.succ else |z i.castSucc - z i.succ|)
  have ge (e : Fin 5 → Bool) (i : Fin 5) :
      (if e i then z i.castSucc + z i.succ else |z i.castSucc - z i.succ|) ≤ F e :=
    le_sup' (fun j : Fin 5 => if e j then z j.castSucc + z j.succ else |z j.castSucc - z j.succ|)
      (mem_univ i)
  let f := fun m a c : Bool =>
    ∑ l : Bool, b l * ∑ r : Bool, b r * F ![l,a,m,c,r]
  have center (a c : Bool) : 2*h ≤ f true a c := by
    rw [hh]
    exact avg_lb (fun l => avg_lb (fun r => ge ![l,a,true,c,r] 2))
  have midL (c : Bool) : z 1 + z 2 ≤ f false true c :=
    avg_lb (fun l => avg_lb (fun r => ge ![l,true,false,c,r] 1))
  have midR (a : Bool) : z 3 + z 4 ≤ f false a true :=
    avg_lb (fun l => avg_lb (fun r => ge ![l,a,false,true,r] 3))
  have no (l r : Bool) : h-w+D ≤ F ![l,false,false,false,r] := by
    have x : |z 1-z 2| ≤ F ![l,false,false,false,r] := ge ![l,false,false,false,r] 1
    have y : |z 3-z 4| ≤ F ![l,false,false,false,r] := ge ![l,false,false,false,r] 3
    rcases le_total 0 (z 2-z 1-(z 3-z 4)) with e|e
    · rw [abs_of_nonneg e] at hd
      linarith [neg_le_abs (z 1-z 2)]
    · rw [abs_of_nonpos e] at hd
      linarith [le_abs_self (z 3-z 4)]
  have outer := end_pair (z 0) (z 1) (z 4) (z 5) h w D hw
    (by linarith [abs_nonneg (z 2-z 1-(z 3-z 4))])
    (fun l r => F ![l,false,false,false,r]) no
    (fun l r => ge ![l,false,false,false,r] 0)
    (fun l r => ge ![l,false,false,false,r] 4)
  refine le_trans (inner_pair (z 1) (z 2) (z 3) (z 4) h w D E hh hw he (f false)
    midL midR outer) ?_
  rw [toss_five (9/40) F]
  conv => rhs; rw [Fintype.sum_bool]
  exact add_le_add (mul_le_mul_of_nonneg_left
    (avg_lb (fun a => avg_lb (center a))) (by norm_num)) le_rfl

private theorem stop {p : ℝ} {W : (d : ℕ) → (Fin (d+1) → ℝ) → ℝ}
    (recW : ∀ d z, W (d+1) z = max (univ.sup' univ_nonempty z)
      (∑ e : Fin (d+1) → Bool, (∏ i, if e i then p else 1-p) *
        W d (fun i => if e i then z i.castSucc + z i.succ else |z i.castSucc - z i.succ|)))
    {d : ℕ} (z : Fin (d+2) → ℝ) (i : Fin (d+2)) :
    z i ≤ W (d+1) z := by
  rw [recW]
  exact le_trans (le_sup' z (mem_univ i)) (le_max_left ..)

/-- Only the last maximum is compared by monotonicity in p. The
stopping value itself need not be monotone in the coordinates. -/
theorem wait_one {p : ℝ} {W : (d : ℕ) → (Fin (d+1) → ℝ) → ℝ}
    (recW : ∀ d z, W (d+1) z = max (univ.sup' univ_nonempty z)
      (∑ e : Fin (d+1) → Bool, (∏ i, if e i then p else 1-p) *
        W d (fun i => if e i then z i.castSucc + z i.succ else |z i.castSucc - z i.succ|)))
    (hp : 9/40 ≤ p) (hp' : p ≤ 1)
    (z : Fin 6 → ℝ) (hz : ∀ i, 0 ≤ z i)
    (h w D E : ℝ) (hh : 2*h=z 2+z 3) (hw : 2*w=z 1+z 4)
    (hd : 2*D = |z 2-z 1-(z 3-z 4)|) (he : 2*E = |z 1+z 2-(z 3+z 4)|) :
    (1+9/40)*h - (31/40)*(2*(31/40)^2-1)*w +
      (31/40)^3*2*(1-(31/40)^2)*max (2*w-h) 0 +
      (31/40)^3*(2*(31/40)^2-1)*D + (31/40)*(9/40)^2*E ≤ W 5 z := by
  let T (e : Fin 5 → Bool) := fun i => if e i then z i.castSucc + z i.succ
    else |z i.castSucc - z i.succ|
  let F (e : Fin 5 → Bool) := univ.sup' univ_nonempty (T e)
  have mon : Monotone F := by
    intro a b ab
    refine sup'_le _ _ fun i _ => le_trans ?_ (le_sup' (T b) (mem_univ i))
    have h := ab i
    have x := hz i.castSucc
    have y := hz i.succ
    unfold T
    cases ha : a i <;> cases hb : b i <;> simp [ha,hb] at h ⊢
    · exact abs_le.mpr ⟨by linarith,by linarith⟩
    · exact ((by decide : ¬ (true ≤ false)) h).elim
  have bound (e : Fin 5 → Bool) : F e ≤ W 4 (T e) := by
    apply sup'_le
    intro i _
    exact stop recW (d := 3) (T e) i
  refine le_trans (second_bound z h w D E hh hw hd he)
    (le_trans (toss_mono (by norm_num) hp' hp F mon) ?_)
  rw [recW 4]
  refine le_trans ?_ (le_max_right ..)
  exact sum_le_sum fun e _ =>
    mul_le_mul_of_nonneg_left (bound e) (prob_nonneg (by linarith) hp' e)
/-- The averaged inner cases reduce to three bounds on the excess K
and one each on the two imbalances D and E. All coefficients in the
critical estimate at p = 9/40 are rational. -/
private theorem bias_certificate {p t w K D E : ℝ} (hp : 9/40 ≤ p) (hq : p ≤ 1)
    (ht : 0 ≤ t) (hw : w ≤ 1+t)
    (k0 : 0 ≤ K) (k1 : 2*w-(1-t) ≤ K) (k2 : 2*(9/40)*(3*t-1) ≤ K)
    (hd : (9/40)*(31/40)*(t-w) ≤ (1/2-9/40)*D)
    (he : (9/40)*(31/40)*(t-w) ≤ (1/2-9/40)*E) :
    let H := (1+9/40)*(1+t) - (31/40)*(2*(31/40)^2-1)*w
    let T := (1+9/40)*(1-t) - (31/40)*(2*(31/40)^2-1)*w +
      (31/40)^3*2*(1-(31/40)^2)*K +
      (31/40)^3*(2*(31/40)^2-1)*D + (31/40)*(9/40)^2*E
    1 < p^2 * H + p*(1-p)*(2*(1+t)) + (1-p)^2 * T := by
  intro H T
  have gt : 1+t < H := by unfold H; linarith only [hw,ht]
  have base : 1 < (9/40)^2*H + (9/40)*(31/40)*(2*(1+t)) + (31/40)^2*T := by
    unfold H T
    linarith only [ht,k0,k1,k2,hd,he]
  rcases le_total (1+t) T with lo|lo
  · have pos : 0 < p := by linarith
    have a : 0 < p^2 := by positivity
    nlinarith only [ht,mul_pos a (sub_pos.mpr gt),mul_nonneg (sq_nonneg (1-p)) (sub_nonneg.mpr lo)]
  · have a : 0 ≤ p^2-(9/40)^2 := by nlinarith
    have b : 0 ≤ (31/40)^2-(1-p)^2 := by nlinarith
    nlinarith only [base,mul_nonneg a (sub_nonneg.mpr gt.le),mul_nonneg b (sub_nonneg.mpr lo)]

private theorem avg_positive {p : ℝ} (avg : (Bool → Bool → ℝ) → ℝ)
    (law : ∀ f, avg f = p^2*f true true + p*(1-p)*(f true false + f false true) +
      (1-p)^2*f false false)
    (hp : 9/40 ≤ p) (hq : p ≤ 1)
    (g : Bool → Bool → ℝ) (pos : ∀ i j, 0 ≤ g i j) :
    0 ≤ avg g := by
  have : 0 ≤ p := by linarith
  have : 0 ≤ 1-p := by linarith
  rw [law]
  exact add_nonneg (add_nonneg (mul_nonneg (sq_nonneg _) (pos true true))
    (mul_nonneg (by positivity) (add_nonneg (pos true false) (pos false true))))
    (mul_nonneg (sq_nonneg _) (pos false false))

/-- The two mixed tosses detect the total change in the two outer
entries. This works for either of the two imbalances. -/
private theorem avg_spread {p : ℝ} (avg : (Bool → Bool → ℝ) → ℝ)
    (law : ∀ f, avg f = p^2*f true true + p*(1-p)*(f true false + f false true) +
      (1-p)^2*f false false)
    (hp : 9/40 ≤ p) (hq : p ≤ 1)
    {t w r : ℝ} (hr : 0 ≤ r) (bound : t-w ≤ (1/2-p)*r)
    (g : Bool → Bool → ℝ) (pos : ∀ i j, 0 ≤ g i j) (mix : r ≤ g true false + g false true) :
    (9/40)*(31/40)*(t-w) ≤ (1/2-9/40)*avg g := by
  have nn := avg_positive avg law hp hq g pos
  rcases le_total p (1/2) with small|large
  · have pp : 9/40*(31/40) ≤ p*(1-p) := by nlinarith
    have gh : 9/40*(31/40)*r ≤ avg g := by
      rw [law]
      have m := mul_le_mul mix pp (by norm_num : (0:ℝ) ≤ 9/40*(31/40))
        (add_nonneg (pos true false) (pos false true))
      nlinarith only [m, mul_nonneg (sq_nonneg p) (pos true true),
        mul_nonneg (sq_nonneg (1-p)) (pos false false)]
    nlinarith only [gh,bound,mul_nonneg (sub_nonneg.mpr hp) hr]
  · nlinarith only [bound,nn,mul_nonneg (sub_nonneg.mpr large) hr]

/-- An extra bound for the positive part: when p is at most one half,
keep equal mass p² from both equal-toss outcomes, and keep both mixed
outcomes in full. This cancels the adverse changes of the outer average. -/
private theorem avg_excess {p : ℝ} (avg : (Bool → Bool → ℝ) → ℝ)
    (law : ∀ f, avg f = p^2*f true true + p*(1-p)*(f true false + f false true) +
      (1-p)^2*f false false)
    (hp : 9/40 ≤ p) (hq : p ≤ 1)
    {t : ℝ} (w : Bool → Bool → ℝ)
    (large : 1/2 ≤ p → t ≤ avg w)
    (diag : 2*t ≤ w true true + w false false)
    (off : 2*t ≤ w true false + w false true) :
    let K := fun i j => max (2*w i j-(1-t)) 0
    0 ≤ avg K ∧ 2*avg w-(1-t) ≤ avg K ∧ 2*(9/40)*(3*t-1) ≤ avg K := by
  intro K
  have kk (i j : Bool) : 0 ≤ K i j := le_max_right .. 
  have lower (i j : Bool) : 2*w i j-(1-t) ≤ K i j := le_max_left ..
  have nn := avg_positive avg law hp hq K kk
  have shift : 2*avg w-(1-t) ≤ avg K := by
    have h := avg_positive avg law hp hq (fun i j => K i j-(2*w i j-(1-t)))
      (fun i j => sub_nonneg.mpr (lower i j))
    rw [law] at h
    rw [law K,law w]
    linarith only [h]
  refine ⟨nn,shift,?_⟩
  by_cases s : 3*t-1 ≤ 0
  · linarith
  rcases le_total p (1/2) with a|a
  · have b : 2*(3*t-1) ≤ K true true + K false false := by
      linarith only [lower true true,lower false false,diag]
    have c : 2*(3*t-1) ≤ K true false + K false true := by
      linarith only [lower true false, lower false true,off]
    have cmp : 0 ≤ (1-p)^2-p^2 := by nlinarith
    have pp : 0 ≤ p*(1-p) := mul_nonneg (by linarith) (by linarith)
    rw [law K]
    nlinarith only [mul_le_mul_of_nonneg_left b (sq_nonneg p), mul_le_mul_of_nonneg_left c pp,
      mul_nonneg cmp (kk false false),mul_nonneg (sub_nonneg.mpr hp) (le_of_not_ge s)]
  · linarith only [large a,s,shift]

theorem outer_bounds {p : ℝ} (avg : (Bool → Bool → ℝ) → ℝ)
    (law : ∀ f, avg f = p^2*f true true + p*(1-p)*(f true false + f false true) +
      (1-p)^2*f false false)
    (hp : 9/40 ≤ p) (hq : p ≤ 1)
    {a b c d t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : c ∈ Set.Icc (0:ℝ) 1) (hd : d ∈ Set.Icc (0:ℝ) 1) (ht : 2*t=a+b) :
    let u := fun l : Bool => if l then c+a else |c-a|
    let v := fun r : Bool => if r then b+d else |b-d|
    let w := fun l r => (u l+v r)/2
    let D := fun l r => |1-a-u l-(1-b-v r)|/2
    let E := fun l r => |u l+(1-a)-(1-b+v r)|/2
    let K := fun l r => max (2*w l r-(1-t)) 0
    avg w ≤ 1+t ∧
    (0 ≤ avg K ∧ 2*avg w-(1-t) ≤ avg K ∧ 2*(9/40)*(3*t-1) ≤ avg K) ∧
    (9/40)*(31/40)*(t-avg w) ≤ (1/2-9/40)*avg D ∧
    (9/40)*(31/40)*(t-avg w) ≤ (1/2-9/40)*avg E := by
  intro u v w D E K
  obtain ⟨c0,c1⟩ := hc
  obtain ⟨d0,d1⟩ := hd
  let r := (u true-u false+ (v true-v false))/2
  have eu : u true = c+a := rfl
  have ev : v true = b+d := rfl
  have u1 : a-c ≤ u false := by change a-c ≤ |c-a|; simpa using neg_le_abs (c-a)
  have v1 : b-d ≤ v false := le_abs_self _
  have u2 : u false ≤ u true := by
    rw [eu]
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have v2 : v false ≤ v true := by
    rw [ev]
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have r0 : 0 ≤ r := by unfold r; linarith
  have rs : r ≤ c+d := by unfold r; linarith
  have mean : avg w = t+(c+d)/2-(1-p)*r := by
    rw [law w,show t=(a+b)/2 by linarith]
    unfold w r
    rw [eu,ev]
    ring
  have bound : t-avg w ≤ (1/2-p)*r := by nlinarith only [mean,rs]
  refine ⟨?_,avg_excess avg law hp hq w ?_ ?_ ?_,?_,?_⟩
  · nlinarith only [mean, c1,d1,mul_nonneg (sub_nonneg.mpr hq) r0]
  · intro h
    nlinarith only [bound,mul_nonneg (sub_nonneg.mpr h) r0]
  · unfold w; linarith
  · unfold w; linarith
  · apply avg_spread avg law hp hq r0 bound D (fun _ _ => by unfold D; positivity)
    unfold D r
    linarith only [neg_le_abs (1-a-u true-(1-b-v false)),le_abs_self (1-a-u false-(1-b-v true))]
  · apply avg_spread avg law hp hq r0 bound E (fun _ _ => by unfold E; positivity)
    unfold E r
    linarith only [le_abs_self (u true+(1-a)-(1-b+v false)),neg_le_abs (u false+(1-a)-(1-b+v true))]
/-- Sum over the outer two tosses last. -/
private theorem weight4 (p : ℝ) (f : (Fin 4 → Bool) → ℝ) :
    (∑ e : Fin 4 → Bool, (∏ i, if e i then p else 1-p) * f e) =
      ∑ l : Bool, ∑ r : Bool, ((if l then p else 1-p) * (if r then p else 1-p)) *
        (p^2 * f ![l,true,true,r] + p*(1-p) * (f ![l,true,false,r] + f ![l,false,true,r]) +
          (1-p)^2 * f ![l,false,false,r]) := by
  let E : (Fin 4 → Bool) ≃ Bool × Bool × Bool × Bool :=
    { toFun := fun e => (e 0,e 3,e 1,e 2)
      invFun := fun t => ![t.1,t.2.2.1,t.2.2.2,t.2.1]
      left_inv := by intro e; funext i; fin_cases i <;> rfl
      right_inv := by rintro ⟨l,r,a,b⟩; rfl }
  rw [← Equiv.sum_comp E.symm, Fintype.sum_prod_type]
  refine sum_congr rfl fun l _ => ?_
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun r _ => ?_
  rw [Fintype.sum_prod_type]
  have hw (a b : Bool) :
      (∏ i, if E.symm (l,r,a,b) i then p else 1-p) =
        (if l then p else 1-p) * (if r then p else 1-p) *
        (if a then p else 1-p) * (if b then p else 1-p) := by
    rw [Fin.prod_univ_four]
    change (if l then p else 1-p) * (if a then p else 1-p) *
        (if b then p else 1-p) * (if r then p else 1-p) = _
    ring
  have he (a b : Bool) : E.symm (l,r,a,b) = ![l,a,b,r] := rfl
  simp only [Fintype.sum_bool,hw,Bool.false_eq_true,↓reduceIte]
  simp only [he]
  ring

set_option maxHeartbeats 1000000 in
/-- Average the strategy on the inner four tosses. The two further
tosses beyond these four may be arbitrary. -/
private theorem strategy {p a b c d : ℝ} (hp : 9/40 ≤ p) (hq : p ≤ 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : c ∈ Set.Icc (0:ℝ) 1) (hd : d ∈ Set.Icc (0:ℝ) 1) :
    let t := (a+b)/2
    let u := fun l : Bool => if l then c+a else |c-a|
    let v := fun r : Bool => if r then b+d else |b-d|
    let w := fun l r => (u l+v r)/2
    let D := fun l r => |1-a-u l-(1-b-v r)|/2
    let E := fun l r => |u l+(1-a)-(1-b+v r)|/2
    let K := fun l r => max (2*w l r-(1-t)) 0
    let H := fun l r => (1+9/40)*(1+t) - (31/40)*(2*(31/40)^2-1)*w l r
    let T := fun l r => (1+9/40)*(1-t) - (31/40)*(2*(31/40)^2-1)*w l r +
      (31/40)^3*2*(1-(31/40)^2)*K l r +
      (31/40)^3*(2*(31/40)^2-1)*D l r + (31/40)*(9/40)^2*E l r
    let F := fun e : Fin 4 → Bool =>
      if e 1 then (if e 2 then H (e 0) (e 3) else 1+a)
      else (if e 2 then 1+b else T (e 0) (e 3))
    1 < ∑ e, (∏ i, if e i then p else 1-p) * F e := by
  intro t u v w D E K H T F
  let avg := fun f : Bool → Bool → ℝ =>
    ∑ l : Bool, ∑ r : Bool, ((if l then p else 1-p)*(if r then p else 1-p))*f l r
  have law (f) : avg f = p^2*f true true + p*(1-p)*(f true false + f false true) +
      (1-p)^2*f false false := by
    simp only [avg, Fintype.sum_bool,Bool.false_eq_true,↓reduceIte]
    ring
  have ht : 2*t = a+b := by unfold t; ring
  obtain ⟨wb,⟨k0,k1,k2⟩,dd,ee⟩ := outer_bounds avg law hp hq ha hb hc hd ht
  have cert := bias_certificate hp hq (by unfold t; positivity : 0 ≤ t) wb k0 k1 k2 dd ee
  rw [weight4]
  change 1 < avg (fun l r => p^2*H l r + p*(1-p)*(1+a+(1+b)) + (1-p)^2*T l r)
  have norm : 1+a+(1+b) = 2*(1+t) := by linarith
  rw [norm]
  let A := fun (x y z j : ℝ) =>
    p^2*((1+9/40)*(1+t) - (31/40)*(2*(31/40)^2-1)*x) + p*(1-p)*(2*(1+t)) +
      (1-p)^2*((1+9/40)*(1-t) - (31/40)*(2*(31/40)^2-1)*x +
        (31/40)^3*2*(1-(31/40)^2)*y +
        (31/40)^3*(2*(31/40)^2-1)*z + (31/40)*(9/40)^2*j)
  change 1 < A (avg w) (avg K) (avg D) (avg E) at cert
  change 1 < avg (fun l r => A (w l r) (K l r) (D l r) (E l r))
  refine lt_of_lt_of_eq cert ?_
  rw [law w,law K,law D,law E,law]
  unfold A
  ring

set_option maxHeartbeats 800000 in
/-- Stop on a mixed central outcome, and let the other two central
outcomes continue for one generation. -/
private theorem policy {p : ℝ} {W : (d : ℕ) → (Fin (d+1) → ℝ) → ℝ}
    (recW : ∀ d z, W (d+1) z = max (univ.sup' univ_nonempty z)
      (∑ e : Fin (d+1) → Bool, (∏ i, if e i then p else 1-p) *
        W d (fun i => if e i then z i.castSucc + z i.succ else |z i.castSucc - z i.succ|)))
    (hp : 9/40 ≤ p) (hq : p ≤ 1)
    {a b u v : ℝ}
    (i j : Bool) (z : Fin 6 → ℝ) (hz : ∀ k, 0 ≤ z k)
    (zu : z 1 = u) (zv : z 4 = v)
    (zx : z 2 = if i then 1+a else 1-a)
    (zy : z 3 = if j then 1+b else 1-b) :
    let t := (a+b)/2
    let w := (u+v)/2
    let D := |1-a-u-(1-b-v)|/2
    let E := |u+(1-a)-(1-b+v)|/2
    let K := max (2*w-(1-t)) 0
    let H := (1+9/40)*(1+t) - (31/40)*(2*(31/40)^2-1)*w
    let T := (1+9/40)*(1-t) - (31/40)*(2*(31/40)^2-1)*w +
      (31/40)^3*2*(1-(31/40)^2)*K +
      (31/40)^3*(2*(31/40)^2-1)*D + (31/40)*(9/40)^2*E
    (if i then (if j then H else 1+a)
      else (if j then 1+b else T)) ≤ W 5 z := by
  intro t w D E K H T
  have hw : 2*w=z 1+z 4 := by rw [zu,zv]; unfold w; ring
  cases i <;> cases j <;> simp only [Bool.false_eq_true,↓reduceIte] at zx zy ⊢
  · refine wait_one recW hp hq z hz (1-t) w D E ?_ hw ?_ ?_
    · rw [zx,zy]; unfold t; ring
    · rw [zx,zy,zu,zv]; unfold D; ring
    · rw [zx,zy,zu,zv]; unfold E; ring
  · exact zy.symm.le.trans (stop recW (d := 4) z 3)
  · exact zx.symm.le.trans (stop recW (d := 4) z 2)
  · let A := |z 2-z 1-(z 3-z 4)|/2
    let B := |z 1+z 2-(z 3+z 4)|/2
    have nA : 0 ≤ A := by unfold A; positivity
    have nB : 0 ≤ B := by unfold B; positivity
    have mid : 2*(1+t)=z 2+z 3 := by rw [zx,zy]; unfold t; ring
    refine le_trans ?_ (wait_one recW hp hq z hz (1+t) w A B mid hw
      (by unfold A; ring) (by unfold B; ring))
    unfold H
    linarith only [nA,nB, le_max_right (2*w-(1+t)) 0]

set_option maxHeartbeats 1000000 in
/-- A normalized peak pays strictly more than one in a length-seven
window. The outermost tosses have no effect on the lower bound. -/
theorem seven_entries {p : ℝ} {W : (d : ℕ) → (Fin (d+1) → ℝ) → ℝ}
    (recW : ∀ d z, W (d+1) z = max (univ.sup' univ_nonempty z)
      (∑ e : Fin (d+1) → Bool, (∏ i, if e i then p else 1-p) *
        W d (fun i => if e i then z i.castSucc + z i.succ else |z i.castSucc - z i.succ|)))
    (hp : 9/40 ≤ p) (hq : p ≤ 1) (z : Fin 7 → ℝ)
    (hz : ∀ i, z i ∈ Set.Icc (0:ℝ) 1) (peak : z 3 = 1) : 1 < W 6 z := by
  let a := z 2
  let b := z 4
  let t := (a+b)/2
  let u := fun l : Bool => if l then z 1+a else |z 1-a|
  let v := fun r : Bool => if r then b+z 5 else |b-z 5|
  let w := fun l r => (u l+v r)/2
  let D := fun l r => |1-a-u l-(1-b-v r)|/2
  let E := fun l r => |u l+(1-a)-(1-b+v r)|/2
  let K := fun l r => max (2*w l r-(1-t)) 0
  let H := fun l r => (1+9/40)*(1+t) - (31/40)*(2*(31/40)^2-1)*w l r
  let T := fun l r => (1+9/40)*(1-t) - (31/40)*(2*(31/40)^2-1)*w l r +
    (31/40)^3*2*(1-(31/40)^2)*K l r +
    (31/40)^3*(2*(31/40)^2-1)*D l r + (31/40)*(9/40)^2*E l r
  let F := fun e : Fin 4 → Bool =>
    if e 1 then (if e 2 then H (e 0) (e 3) else 1+a)
    else (if e 2 then 1+b else T (e 0) (e 3))
  let inc := fun i : Fin 4 => (⟨i.val+1,by omega⟩ : Fin 6)
  have inj : Function.Injective inc := by
    intro i j h
    apply Fin.ext
    exact Nat.succ.inj (congrArg Fin.val h)
  have gain : 1 < ∑ e, (∏ i, if e i then p else 1-p) * F e :=
    strategy hp hq (hz 2).1 (hz 4).1 (hz 1) (hz 5)
  rw [← marginal p inc inj F] at gain
  rw [recW 5]
  refine lt_of_lt_of_le gain (le_trans ?_ (le_max_right ..))
  refine sum_le_sum fun e _ => mul_le_mul_of_nonneg_left ?_
    (prob_nonneg (by linarith) hq e)
  let row := fun i : Fin 6 => if e i then z i.castSucc + z i.succ else |z i.castSucc - z i.succ|
  have nonneg (i : Fin 6) : 0 ≤ row i := by
    unfold row
    split
    · exact add_nonneg (hz _).1 (hz _).1
    · exact abs_nonneg _
  have x : row 2 = if e 2 then 1+a else 1-a := by
    change (if e 2 then z 2 + z 3 else |z 2-z 3|) = _
    rw [peak,add_comm,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (hz 2).2)]
  have y : row 3 = if e 3 then 1+b else 1-b := by
    change (if e 3 then z 3 + z 4 else |z 3-z 4|) = _
    rw [peak,abs_of_nonneg (sub_nonneg.mpr (hz 4).2)]
  exact policy recW hp hq (a := a) (b := b) (e 2) (e 3) row nonneg
    (show row 1 = u (e 1) from rfl) (show row 4 = v (e 4) from rfl) x y
/-- The unconditional range of the window criterion. -/
theorem gain {p : ℝ} (hp : 9/40 ≤ p) (hq : p ≤ 1)
    (W : (d : ℕ) → (Fin (d+1) → ℝ) → ℝ)
    (_h0 : ∀ x, W 0 x = x 0)
    (recW : ∀ d x, W (d+1) x = max (univ.sup' univ_nonempty x)
      (∑ e : Fin (d+1) → Bool, (∏ i, if e i then p else 1-p) *
        W d (fun i => if e i then x i.castSucc + x i.succ else |x i.castSucc - x i.succ|)))
    (x : ℤ → ℝ) (hx : x 0 = 1) (xb : ∀ i, 0 ≤ x i ∧ x i ≤ 1) :
    ∃ n : ℕ, 1 < W (n+n) (fun i => x ((i.val:ℤ)-n)) := by
  refine ⟨3,seven_entries recW hp hq (fun i => x ((i.val:ℤ)-3)) (fun _ => xb _) ?_⟩
  exact hx

open Filter MeasureTheory ProbabilityTheory OMA.S_mo_479618

/-- Consequence for the actual triangle. The drift and integration
lemmas are due to @0thomas in the parent reduction. -/
theorem divergence_of_nine_fortieths
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (p : ℝ) (C : ℕ × ℕ → Ω → Bool) (hp : 9/40 ≤ p) (hq : p ≤ 1)
    (hm : ∀ i, Measurable (C i)) (hi : iIndepFun C μ)
    (h : ∀ i, μ {ω | C i ω = true} = ENNReal.ofReal p) :
    Tendsto (fun N : ℕ => ∫ ω, mean (fun i => C i ω) N ∂μ) atTop atTop := by
  have p0 : 0 ≤ p := by linarith
  obtain ⟨c,B,G,hc,hB,start,bound,step⟩ := drift_of_windows p0 hq (gain hp hq)
  exact growth_of_drift μ p p0 hq C hm hi h c B G hc hB start bound step

private theorem weight3 (p : ℝ) (f : (Fin 3 → Bool) → ℝ) :
    (∑ e : Fin 3 → Bool, (∏ i, if e i then p else 1-p) * f e) =
      ∑ l : Bool, ∑ m : Bool, ∑ r : Bool,
        ((if l then p else 1-p) * (if m then p else 1-p) *
         (if r then p else 1-p)) * f ![l,m,r] := by
  let E : (Fin 3 → Bool) ≃ Bool × Bool × Bool :=
    { toFun := fun e => (e 0,e 1,e 2)
      invFun := fun t => ![t.1,t.2.1,t.2.2]
      left_inv := by intro e; funext i; fin_cases i <;> rfl
      right_inv := by rintro ⟨l,m,r⟩; rfl }
  rw [← Equiv.sum_comp E.symm, Fintype.sum_prod_type]
  refine sum_congr rfl fun l _ => ?_
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun m _ => sum_congr rfl fun r _ => ?_
  change (∏ i : Fin 3, if (![l,m,r] : Fin 3 → Bool) i then p else 1-p) * _ = _
  rw [Fin.prod_univ_three]
  rfl

/-!
For smaller biases one can still rule out badly unbalanced neighbours.
If both neighbours vanish, one may pass to the row of absolute differences:
each branch keeps a unit entry, so a gain on even one branch suffices.
Only a finite all-tails cylinder is used in this argument.
-/

/-- Ignoring the last coordinate loses at most the extra option. -/
private theorem extend_right {p : ℝ} {W : (d : ℕ) → (Fin (d+1) → ℝ) → ℝ}
    (recW : ∀ d z, W (d+1) z = max (univ.sup' univ_nonempty z)
      (∑ e : Fin (d+1) → Bool, (∏ i, if e i then p else 1-p) *
        W d (fun i => if e i then z i.castSucc + z i.succ else |z i.castSucc - z i.succ|)))
    (hp : 0 ≤ p) (hq : p ≤ 1) (h0 : ∀ z, W 0 z = z 0)
    (d : ℕ) (z : Fin (d+2) → ℝ) :
    W d (fun i => z i.castSucc) ≤ W (d+1) z := by
  induction d with
  | zero =>
    rw [h0]
    exact stop recW (d := 0) z 0
  | succ d ih =>
    rw [recW (d+1) z, recW d]
    apply max_le_max
    · exact sup'_le _ _ fun i _ => le_sup' z (mem_univ i.castSucc)
    · let f := fun e : Fin (d+1) → Bool => W d (fun i =>
        if e i then z i.castSucc.castSucc + z i.succ.castSucc
        else |z i.castSucc.castSucc - z i.succ.castSucc|)
      rw [← marginal p Fin.castSucc (Fin.castSucc_injective _) f (J := Fin (d+2))]
      exact sum_le_sum fun e _ => mul_le_mul_of_nonneg_left
        (ih (fun i => if e i then z i.castSucc + z i.succ
          else |z i.castSucc - z i.succ|)) (prob_nonneg hp hq e)

private theorem pass_to_differences {p : ℝ} {W : (d : ℕ) → (Fin (d+1) → ℝ) → ℝ}
    (recW : ∀ d z, W (d+1) z = max (univ.sup' univ_nonempty z)
      (∑ e : Fin (d+1) → Bool, (∏ i, if e i then p else 1-p) *
        W d (fun i => if e i then z i.castSucc + z i.succ else |z i.castSucc - z i.succ|)))
    (hp : 0 < p) (hq : p < 1)
    (h0 : ∀ z, W 0 z = z 0)
    (x : ℤ → ℝ) (hx : x 0 = 1) (ha : x (-1) = 0)
    (fail : ∀ n : ℕ, W (n+n) (fun i => x ((i.val:ℤ)-n)) ≤ 1) :
    let y := fun j : ℤ => |x (j-1)-x j|
    ∀ n : ℕ, W (n+n) (fun i => y ((i.val:ℤ)-n)) ≤ 1 := by
  intro y n
  let z := fun i : Fin (n+n+3) => x ((i.val:ℤ) - ↑(n+1 : ℕ))
  let T := fun (e : Fin (n+n+2) → Bool) (i : Fin (n+n+2)) =>
    if e i then z i.castSucc + z i.succ else |z i.castSucc - z i.succ|
  let b := fun e : Fin (n+n+2) → Bool => ∏ i, if e i then p else 1-p
  have ceiling : W (n+n+2) z ≤ 1 := by
    have u := fail (n+1)
    rw [show n+1+(n+1) = n+n+2 by omega] at u
    exact u
  rw [recW (n+n+1)] at ceiling
  have bound : ∑ e, b e * W (n+n+1) (T e) ≤ 1 := (max_le_iff.mp ceiling).2
  have ge (e) : 1 ≤ W (n+n+1) (T e) := by
    let k : Fin (n+n+2) := ⟨n, by omega⟩
    have hl : z k.castSucc = 0 := by
      change x ((n:ℤ) - ↑(n+1 : ℕ)) = 0
      convert ha using 2
      omega
    have hr : z k.succ = 1 := by
      change x (↑(n+1 : ℕ) - ↑(n+1 : ℕ)) = 1
      simpa using hx
    refine le_trans ?_ (stop recW (d := n+n) (T e) k)
    simp [T,hl,hr]
  let t := fun _ : Fin (n+n+2) => false
  have cap : W (n+n+1) (T t) ≤ 1 := by
    by_contra! bad
    have positive : 0 < b t := by
      apply prod_pos
      intro i _
      exact sub_pos.mpr hq
    have lt : (∑ e, b e) < ∑ e, b e * W (n+n+1) (T e) := by
      refine sum_lt_sum (fun e _ => le_mul_of_one_le_right (prob_nonneg hp.le hq.le e) (ge e))
        ⟨t,mem_univ _,?_⟩
      exact lt_mul_of_one_lt_right positive bad
    exact (not_lt_of_ge bound) ((prob_total p (Fin (n+n+2))).symm.trans_lt lt)
  refine le_trans ?_ ((extend_right recW hp.le hq.le h0 (n+n) (T t)).trans cap)
  apply le_of_eq
  apply congrArg (W (n+n))
  funext i
  change |x ((i.val:ℤ) - n - 1) - x ((i.val:ℤ)-n)| =
    |x ((i.val:ℤ)-↑(n+1 : ℕ)) - x (↑(i.val+1 : ℕ)-↑(n+1 : ℕ))|
  rw [show (i.val:ℤ)-↑(n+1 : ℕ) = i.val-n-1 by omega,
      show (↑(i.val+1 : ℕ):ℤ)-↑(n+1 : ℕ) = i.val-n by omega]
/-- With one peak, take the left sum if possible, otherwise the
right child. With a pair, give the central sum priority over both.
One may exchange the two exterior choices. -/
private theorem first_test {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1)
    (F : (Fin 4 → Bool) → ℝ)
    (ceiling : ∑ e, (∏ i, if e i then p else 1-p) * F e ≤ 1)
    (twin : Bool) (i j k : Fin 4) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (a b : ℝ) (hi : ∀ e, (if e i then 1+a else 1-a) ≤ F e)
    (hj : ∀ e, (if e j then 1+b else 1-b) ≤ F e)
    (hk : ∀ e, twin = true → e k = true → 2 ≤ F e) :
    (if twin then p + (1-p)*(p*a - (1-p)*(1-2*p)*b)
      else p*a - (1-p)*(1-2*p)*b) ≤ 0 := by
  let u : Fin 3 → Fin 4 := ![i,j,k]
  have inj : Function.Injective u := by
    intro s t h
    fin_cases s <;> fin_cases t <;>
      simp [u,ij,ik,jk,Ne.symm ij,Ne.symm ik,Ne.symm jk] at h ⊢
  let f := fun e : Fin 3 → Bool => if twin && e 2 then (2:ℝ)
    else if e 0 then 1+a else if e 1 then 1+b else 1-b
  have low (e : Fin 4 → Bool) : f (e ∘ u) ≤ F e := by
    change (if twin && e k then 2 else if e i then 1+a else if e j then 1+b else 1-b) ≤ F e
    split
    · rename_i h
      exact hk e (Bool.and_eq_true_iff.mp h).1 (Bool.and_eq_true_iff.mp h).2
    · by_cases hit : e i = true
      · simpa [hit] using hi e
      · simpa [hit] using hj e
  have bound : ∑ e, (∏ l, if e l then p else 1-p) * f e ≤ 1 := by
    rw [← marginal p u inj f]
    exact le_trans (sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (low e)
      (prob_nonneg hp hq e)) ceiling
  rw [weight3] at bound
  cases twin <;> simp [f] at bound ⊢ <;> linarith only [bound]

private theorem neighbour_test {p : ℝ} {W : (d : ℕ) → (Fin (d+1) → ℝ) → ℝ}
    (recW : ∀ d z, W (d+1) z = max (univ.sup' univ_nonempty z)
      (∑ e : Fin (d+1) → Bool, (∏ i, if e i then p else 1-p) *
        W d (fun i => if e i then z i.castSucc + z i.succ else |z i.castSucc - z i.succ|)))
    (hp : 0 ≤ p) (hq : p ≤ 1)
    (x : ℤ → ℝ) (hx : x 0 = 1)
    (fail : ∀ n : ℕ, W (n+n) (fun i => x ((i.val:ℤ)-n)) ≤ 1) :
    (p*x (-1) ≤ (1-p)*(1-2*p)*x 1 ∧ p*x 1 ≤ (1-p)*(1-2*p)*x (-1)) ∧
    ∀ j : ℤ, (j = -1 ∨ j = 0) → x j = 1 → x (j+1) = 1 →
      p + (1-p)*(p*x (j-1) - (1-p)*(1-2*p)*x (j+2)) ≤ 0 ∧
      p + (1-p)*(p*x (j+2) - (1-p)*(1-2*p)*x (j-1)) ≤ 0 := by
  let z := fun i : Fin 5 => x ((i.val:ℤ)-2)
  let T := fun (e : Fin 4 → Bool) (i : Fin 4) =>
    if e i then z i.castSucc + z i.succ else |z i.castSucc - z i.succ|
  let F := fun e => W 3 (T e)
  have cap : W 4 z ≤ 1 := fail 2
  rw [recW 3] at cap
  have avg : ∑ e, (∏ i, if e i then p else 1-p) * F e ≤ 1 := (max_le_iff.mp cap).2
  have left (i : Fin 4) (a : ℝ) (ha : z i.castSucc = a) (h : z i.succ = 1)
      (e : Fin 4 → Bool) : (if e i then 1+a else 1-a) ≤ F e := by
    refine le_trans ?_ (stop recW (d := 2) (T e) i)
    unfold T
    rw [ha,h]
    split
    · exact (add_comm ..).le
    · rw [abs_sub_comm]; exact le_abs_self _
  have right (i : Fin 4) (b : ℝ) (hb : z i.succ = b) (h : z i.castSucc = 1)
      (e : Fin 4 → Bool) : (if e i then 1+b else 1-b) ≤ F e := by
    refine le_trans ?_ (stop recW (d := 2) (T e) i)
    unfold T
    rw [hb,h]
    split
    · exact le_rfl
    · exact le_abs_self _
  have mid (i : Fin 4) (ha : z i.castSucc = 1) (hb : z i.succ = 1)
      (e : Fin 4 → Bool) (_ : true = true) (h : e i = true) : 2 ≤ F e := by
    refine le_trans ?_ (stop recW (d := 2) (T e) i)
    norm_num [T,ha,hb,h]
  have single := first_test hp hq F avg false
  have pair := first_test hp hq F avg true
  have L := left 1 (x (-1)) rfl hx
  have R := right 2 (x 1) rfl hx
  constructor
  · constructor
    · exact sub_nonpos.mp (single 1 2 0 (by decide) (by decide) (by decide)
        _ _ L R (by simp))
    · exact sub_nonpos.mp (single 2 1 0 (by decide) (by decide) (by decide)
        _ _ R L (by simp))
  · rintro j (rfl|rfl) hj hk
    · have A := left 0 (x (-2)) rfl hj
      have B := mid 1 hj hx
      exact ⟨pair 0 2 1 (by decide) (by decide) (by decide) _ _ A R B,
        pair 2 0 1 (by decide) (by decide) (by decide) _ _ R A B⟩
    · have A := right 3 (x 2) rfl hk
      have B := mid 2 hx hk
      exact ⟨pair 1 3 2 (by decide) (by decide) (by decide) _ _ L A B,
        pair 3 1 2 (by decide) (by decide) (by decide) _ _ A L B⟩
/-- A pair of neighbouring unit peaks with restricted flanks. -/
def H1 : Prop :=
  ∀ (p : ℝ), 0 < p → p < 9/40 →
    ∀ (x : ℤ → ℝ), x 0 = 1 → (∀ i, 0 ≤ x i ∧ x i ≤ 1) →
    ∀ j : ℤ, (j = -1 ∨ j = 0) → x j = 1 → x (j+1) = 1 →
    p + (1-p)*(p*x (j-1) - (1-p)*(1-2*p)*x (j+2)) ≤ 0 →
    p + (1-p)*(p*x (j+2) - (1-p)*(1-2*p)*x (j-1)) ≤ 0 →
    (∀ (s : Finset ℤ) (k : ℕ),
      (∀ a ∈ s, ∀ b ∈ s, a ≠ b → a+2 ≤ b ∨ b+2 ≤ a) →
      1 < 2^k * p^2 * (2-p) →
      (2^k * p^2 * (2-p) - 1) * (∑ a ∈ s, x a^k) ≤ 2*8^k) →
    (∀ (a : ℤ) (K m : ℕ) (s : ℝ), 0 ≤ s →
      ((∀ j : ℤ, j < a → a ≤ j+↑(m*K) → x j ≤ s) ∨
       (∀ j : ℤ, a < j → j ≤ a+↑(m*K) → x j ≤ s)) →
      (K:ℝ)*(x a-(2^(m*K)-1)*s)*(1-(1-p^K)^m) ≤ 1) →
    ∀ W : (d : ℕ) → (Fin (d+1) → ℝ) → ℝ,
      (∀ z, W 0 z = z 0) →
      (∀ d z, W (d+1) z = max (univ.sup' univ_nonempty z)
        (∑ e : Fin (d+1) → Bool, (∏ i, if e i then p else 1-p) *
          W d (fun i => if e i then z i.castSucc + z i.succ else |z i.castSucc - z i.succ|))) →
      ∃ n : ℕ, 1 < W (n+n) (fun i => x ((i.val:ℤ)-n))

/-- A strict local peak with positive, comparable neighbours. -/
def H2 : Prop :=
  ∀ (p : ℝ), 0 < p → p < 9/40 →
    ∀ (x : ℤ → ℝ), x 0 = 1 → (∀ i, 0 ≤ x i ∧ x i ≤ 1) →
    0 < x (-1) → x (-1) < 1 → 0 < x 1 → x 1 < 1 →
    p*x (-1) ≤ (1-p)*(1-2*p)*x 1 →
    p*x 1 ≤ (1-p)*(1-2*p)*x (-1) →
    (∀ (s : Finset ℤ) (k : ℤ → ℕ),
      (∀ a ∈ s, ∀ b ∈ s, a ≠ b → a+2 ≤ b ∨ b+2 ≤ a) →
      (∀ a ∈ s, 2 ≤ (2:ℝ)^(k a) * x a) →
      1/2 ≤ ∏ a ∈ s, (1-p^(2*k a))) →
    (∀ (s : Finset ℤ) (k : ℕ),
      (∀ a ∈ s, ∀ b ∈ s, a ≠ b → a+2 ≤ b ∨ b+2 ≤ a) →
      1 < 2^k * p^2 * (2-p) →
      (2^k * p^2 * (2-p) - 1) * (∑ a ∈ s, x a^k) ≤ 2*8^k) →
    (∀ (a : ℤ) (K m : ℕ) (s : ℝ), 0 ≤ s →
      ((∀ j : ℤ, j < a → a ≤ j+↑(m*K) → x j ≤ s) ∨
       (∀ j : ℤ, a < j → j ≤ a+↑(m*K) → x j ≤ s)) →
      (K:ℝ)*(x a-(2^(m*K)-1)*s)*(1-(1-p^K)^m) ≤ 1) →
    ∀ W : (d : ℕ) → (Fin (d+1) → ℝ) → ℝ,
      (∀ z, W 0 z = z 0) →
      (∀ d z, W (d+1) z = max (univ.sup' univ_nonempty z)
        (∑ e : Fin (d+1) → Bool, (∏ i, if e i then p else 1-p) *
          W d (fun i => if e i then z i.castSucc + z i.succ else |z i.castSucc - z i.succ|))) →
      ∃ n : ℕ, 1 < W (n+n) (fun i => x ((i.val:ℤ)-n))

theorem main : H1 → H2 → OMA.R_mo_479618_R3_H1_R1.H1 := by
  intro pair strict p hq hp _ x hx xb products powers sides W h0 recW
  by_cases large : 9/40 ≤ p
  · exact gain large hq W h0 recW x hx xb
  have small := lt_of_not_ge large
  have no_pair (y : ℤ → ℝ) (hy : y 0 = 1) (yb : ∀ i, 0 ≤ y i ∧ y i ≤ 1)
      (lim : ∀ n : ℕ, W (n+n) (fun i => y ((i.val:ℤ)-n)) ≤ 1)
      (j : ℤ) (hj : j = -1 ∨ j = 0) (ha : y j = 1) (hb : y (j+1) = 1) : False := by
    have h := (neighbour_test recW hp.le hq y hy lim).2 j hj ha hb
    obtain ⟨n,hn⟩ := pair p hp small y hy yb j hj ha hb h.1 h.2
      (PascalEnergy.power_sum_bound hp.le hq h0 recW y (fun i => (yb i).1) lim)
      (PascalEdge.two_sides hp.le hq h0 recW y (fun i => (yb i).1) lim) W h0 recW
    exact (lim n).not_gt hn
  by_contra bad
  have cap : ∀ n : ℕ, W (n+n) (fun i => x ((i.val:ℤ)-n)) ≤ 1 :=
    fun n => le_of_not_gt fun hn => bad ⟨n,hn⟩
  have a : x (-1) < 1 := lt_of_le_of_ne (xb _).2 fun h =>
    no_pair x hx xb cap (-1) (Or.inl rfl) h hx
  have b : x 1 < 1 := lt_of_le_of_ne (xb _).2 fun h =>
    no_pair x hx xb cap 0 (Or.inr rfl) hx h
  have bal := (neighbour_test recW hp.le hq x hx cap).1
  have ap : 0 < x (-1) := by
    by_contra! hn
    have z := le_antisymm hn (xb _).1
    let y := fun j : ℤ => |x (j-1)-x j|
    have yz : y 0 = 1 := by simp [y,z,hx]
    have yb (j) : 0 ≤ y j ∧ y j ≤ 1 := by
      exact ⟨abs_nonneg _, abs_sub_le_iff.mpr
        ⟨by linarith [(xb (j-1)),xb j],by linarith [(xb (j-1)),xb j]⟩⟩
    exact no_pair y yz yb
      (pass_to_differences recW hp (by linarith) h0 x hx z cap) 0 (Or.inr rfl) yz
      (by
        have e := bal.2
        rw [z,mul_zero] at e
        have u : x 1 = 0 := le_antisymm (nonpos_of_mul_nonpos_right e hp) (xb _).1
        norm_num [y,hx,u])
  have bp : 0 < x 1 := by
    by_contra! hn
    have e := bal.1
    rw [le_antisymm hn (xb _).1,mul_zero] at e
    exact (not_lt_of_ge e) (mul_pos hp ap)
  exact bad (strict p hp small x hx xb ap a bp b bal.1 bal.2 products powers sides W h0 recW)

end OMA.R_mo_479618_R3_H1_R1_H1_R1
