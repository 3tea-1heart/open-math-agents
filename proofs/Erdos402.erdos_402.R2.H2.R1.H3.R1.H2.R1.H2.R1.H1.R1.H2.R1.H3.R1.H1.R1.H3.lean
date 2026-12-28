import OMAReductions.R_Erdos402_erdos_402_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1

-- Step Erdos402.erdos_402.R2.H2.R1.H3.R1.H2.R1.H2.R1.H1.R1.H2.R1.H3.R1.H1.R1.H3: hypothesis H3 of reduction Erdos402.erdos_402.R2.H2.R1.H3.R1.H2.R1.H2.R1.H1.R1.H2.R1.H3.R1.H1.R1
-- Credit: @MonMothma1ABY

/-!
## Finite moments at height 3000175332800

The two geometric weights have opposite monotonicity as functions
of the index. We use summation by parts in opposite directions. Subtract a
payment of 0.7 at index 2 and 0.3 at index 3 from the first sum and restore
0.75 at index 20. A 0.0001 initial allowance pays for the rounding at 1.
The segment certificate proves nonnegativity of the adjusted running sums
starting at the left, and of the second running sums starting at the right
with a 2.5 allowance. At the middle the first total covers this allowance
because r(691008) ≥ s(691008). The three payments suffice for all 96 powers.

For an interval starting at l, write log n as log l plus log(n/l). The former
uses a dyadic rescaling and 24 terms in the odd logarithm series. The latter
needs only four terms since (n-l)/(n+l) ≤ 1/128. Fold the resulting angles
into a half turn, bound cosine there by a degree 12 polynomial with an explicit
tail, and approximate the reciprocal square root by
    (n+3l) / ((3n+l) √l).
The identity n(n+3l)² - l(3n+l)² = (n-l)³ controls its error.

Each row gives the endpoints of a half-open interval, two pairs of running
bounds in millionths, a dyadic exponent, and a reciprocal square root scaled
by 10^12. The kernel checks the integer inequalities, including interval
widths to control every interior index. Joining the segments checks that
their endpoints agree and that the intervals cover exactly 1 through 691008.
-/


open Real Finset
namespace FiniteHeight
noncomputable section

def T : ℝ := 3000175332800
def Q : ℝ := T / (2*π)
def L : ℝ := log Q
def phase : ℝ := T*(1-L)+π/4
def a (n : ℕ) := sin (-T * log n) / √(n:ℝ)
def b (n : ℕ) := sin (phase + T * log n) / √(n:ℝ)
def r (n : ℕ) := 1-log n/27
def s (n : ℕ) := 1-(L-log n)/27

def pay (n : ℕ) : ℝ :=
  (if n=2 then 0.7 else 0) + (if n=3 then 0.3 else 0) -
    (if n=20 then 0.75 else 0)
def adj (n : ℕ) : ℝ := a n - pay n
def val (u : ℕ) : ℝ := u / 1000000

structure Segment (l h u v U V : ℕ) : Prop where
  le : l ≤ h
  left : val U ≤ val u + ∑ n ∈ Ico l h, adj n
  right : val v ≤ val V + ∑ n ∈ Ico l h, b n
  left₀ : ∀ j, l ≤ j → j ≤ h → 0 ≤ val u + ∑ n ∈ Ico l j, adj n
  right₀ : ∀ j, l ≤ j → j ≤ h → 0 ≤ val V + ∑ n ∈ Ico j h, b n

lemma join {l m h u v c d U V : ℕ} (x : Segment l m u v c d) (y : Segment m h c d U V) :
    Segment l h u v U V := by
  refine ⟨x.le.trans y.le, ?_, ?_, ?_, ?_⟩
  · rw [← sum_Ico_consecutive _ x.le y.le]
    linarith [x.left, y.left]
  · rw [← sum_Ico_consecutive _ x.le y.le]
    linarith [x.right, y.right]
  · intro j hj hk
    rcases le_total j m with hjm|hmj
    · exact x.left₀ j hj hjm
    rw [← sum_Ico_consecutive _ x.le hmj]
    linarith [x.left, y.left₀ j hmj hk]
  · intro j hj hk
    rcases le_total m j with hmj|hjm
    · exact y.right₀ j hmj hk
    rw [← sum_Ico_consecutive _ hjm y.le]
    linarith [x.right₀ j hj hjm, y.right]

lemma decreasing_sum (f g : ℕ → ℝ) {p : ℝ} {l m : ℕ} (hm : l ≤ m)
    (hp : ∀ j, l ≤ j → j ≤ m+1 → 0 ≤ p + ∑ n ∈ Ico l j, g n)
    (hf : ∀ j, l ≤ j → j < m → f (j+1) ≤ f j) :
    (p + ∑ n ∈ Ico l (m+1), g n) * f m ≤
      p * f l + ∑ n ∈ Ico l (m+1), g n * f n := by
  induction m, hm using Nat.le_induction with
  | base =>
    rw [sum_Ico_succ_top le_rfl, sum_Ico_succ_top le_rfl]
    simp [add_mul]
  | succ m hm ih =>
    have h := ih (fun j hj hk => hp j hj (by omega))
      (fun j hj hk => hf j hj (by omega))
    have hh := mul_le_mul_of_nonneg_left (hf m hm (by omega)) (hp (m+1) (by omega) (by omega))
    rw [sum_Ico_succ_top (show l ≤ m+1 by omega),sum_Ico_succ_top (show l ≤ m+1 by omega)]
    linarith

lemma increasing_sum (f g : ℕ → ℝ) {p : ℝ} {l m : ℕ} (hm : l ≤ m)
    (hp : ∀ j, l ≤ j → j ≤ m+1 → 0 ≤ p + ∑ n ∈ Ico j (m+1), g n)
    (hf : ∀ j, l ≤ j → j < m → f j ≤ f (j+1)) :
    (p + ∑ n ∈ Ico l (m+1), g n) * f l ≤
      p * f m + ∑ n ∈ Ico l (m+1), g n * f n := by
  induction hm using Nat.decreasingInduction with
  | self =>
    rw [sum_Ico_succ_top le_rfl, sum_Ico_succ_top le_rfl]
    simp [add_mul]
  | of_succ l hl ih =>
    have h := ih (fun j hj hk => hp j (by omega) hk)
      (fun j hj hk => hf j (by omega) hk)
    have hh := mul_le_mul_of_nonneg_left (hf l le_rfl hl)
      (hp (l+1) (by omega) (by omega))
    have eq (g : ℕ → ℝ) : ∑ n ∈ Ico l (m+1), g n =
        g l + ∑ n ∈ Ico (l+1) (m+1), g n := by
      rw [← sum_Ico_consecutive _ (Nat.le_succ l) (by omega : l+1 ≤ m+1),
        sum_Ico_succ_top le_rfl, Ico_self, sum_empty, zero_add]
    rw [eq,eq (fun n => g n * f n)]
    linarith

lemma r_nonneg {n : ℕ} (hn : n ≤ 691008) (hp : 1 ≤ n) : 0 ≤ r n := by
  have h : (n:ℝ) ≤ (2:ℝ)^20 := by
    have : (n:ℝ) ≤ 691008 := by exact_mod_cast hn
    linarith
  have hl := log_le_log (by exact_mod_cast (show 0 < n from hp) : (0:ℝ) < n) h
  rw [log_pow] at hl
  norm_num at hl
  unfold r
  linarith [Real.log_two_lt_d9]

lemma r_dec {m n : ℕ} (hm : 1 ≤ m) (hn : m ≤ n) : r n ≤ r m := by
  have hp : (0:ℝ) < m := by exact_mod_cast (show 0 < m from hm)
  unfold r
  have := log_le_log hp (show (m:ℝ) ≤ n by exact_mod_cast hn)
  linarith

lemma s_inc {m n : ℕ} (hm : 1 ≤ m) (hn : m ≤ n) : s m ≤ s n := by
  have hp : (0:ℝ) < m := by exact_mod_cast (show 0 < m from hm)
  unfold s
  have := log_le_log hp (show (m:ℝ) ≤ n by exact_mod_cast hn)
  linarith

lemma middle : s 691008 ≤ r 691008 := by
  have h : (691008:ℝ)^2 ≤ Q := by
    rw [Q,T, le_div_iff₀ (by positivity)]
    linarith [Real.pi_lt_d20]
  have hs := log_le_log (by positivity) h
  rw [log_pow] at hs
  norm_num at hs
  norm_num [s,r,L]
  linarith

lemma weight_lb (k : ℕ) (hk : k < 96) :
    (0.0601:ℝ) ≤ 0.7*r 2^k + 0.3*r 3^k - 0.75*r 20^k := by
  have h2 : 0.974 ≤ r 2 := by norm_num [r]; linarith [Real.log_two_lt_d9]
  have h3 : 0.959 ≤ r 3 := by
    have he := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3^12 / 2^19)
    rw [log_div (by norm_num) (by norm_num),log_pow,log_pow] at he
    norm_num at he
    norm_num [r]
    linarith [Real.log_two_lt_d9]
  have h20 : r 20 ≤ 0.89 := by
    have he := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<16/20)
    rw [log_div (by norm_num) (by norm_num), show (16:ℝ) = 2^4 by norm_num,log_pow] at he
    norm_num at he
    norm_num [r]
    linarith [Real.log_two_gt_d9]
  have hm := r_nonneg (n:=20) (by decide) (by decide)
  by_cases hl : k ≤ 52
  · have h := (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 0.974) (by norm_num) hl).trans
      (pow_le_pow_left₀ (by norm_num) h2 k)
    have h23 := pow_le_pow_left₀ hm (r_dec (by decide : 1≤3) (by decide : 3≤20)) k
    have h22 := pow_le_pow_left₀ hm (r_dec (by decide : 1≤2) (by decide : 2≤20)) k
    have hc : (0.0601:ℝ) ≤ 0.25 * 0.974^52 := by norm_num
    linarith
  · have h := (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 0.974) (by norm_num)
        (by omega : k ≤ 95)).trans (pow_le_pow_left₀ (by norm_num) h2 k)
    have g := (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 0.959) (by norm_num)
        (by omega : k ≤ 95)).trans (pow_le_pow_left₀ (by norm_num) h3 k)
    have j := (pow_le_pow_left₀ hm h20 k).trans
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : 52 ≤ k))
    have hc : (0.0601:ℝ) ≤ 0.7*0.974^95+0.3*0.959^95-0.75*0.89^52 := by norm_num
    linarith

lemma Tpos : 0 < T := by norm_num [T]
lemma Qpos : 0 < Q := div_pos Tpos (by positivity)

lemma s_pos : 0 ≤ s 1 := by
  have hq : Q ≤ 480000000000 := by
    rw [Q,T,div_le_iff₀ (by positivity)]
    linarith [Real.pi_gt_d20]
  have hQ := Qpos
  have h := Real.log_le_sub_one_of_pos (by positivity : 0 < Q/2^39)
  rw [log_div hQ.ne' (by norm_num), log_pow] at h
  norm_num at h
  norm_num [s,L]
  linarith [Real.log_two_lt_d9]

lemma pay_total (f : ℕ → ℝ) (m : ℕ) (hm : 20 < m) :
    ∑ n ∈ Ico 1 m, pay n * f n = 0.7 * f 2 + 0.3 * f 3 - 0.75 * f 20 := by
  simp only [pay,sub_mul,add_mul,ite_mul,zero_mul,sum_sub_distrib,sum_add_distrib,
    Finset.sum_ite_eq',mem_Ico]
  rw [if_pos (by omega),if_pos (by omega),if_pos (by omega)]

lemma via_segment (H : Segment 1 691009 100 0 2500000 2500000)
    (k : ℕ) (hk : k < 96) :
    0.06 ≤ ∑ n ∈ Icc 1 691008, (a n * r n^k + b n * s n^k) := by
  have hs (i : ℕ) (hi : 1 ≤ i) : 0 ≤ s i := s_pos.trans (s_inc le_rfl hi)
  have h1 := decreasing_sum (fun n => r n^k) adj (m:=691008) (by decide : 1≤691008)
    H.left₀ (fun i hi hj => pow_le_pow_left₀ (r_nonneg hj (by omega))
      (r_dec hi (Nat.le_succ _)) k)
  have h2 := increasing_sum (fun n => s n^k) b (m:=691008) (by decide : 1≤691008)
    H.right₀ (fun i hi _ => pow_le_pow_left₀ (hs _ hi) (s_inc hi (Nat.le_succ _)) k)
  have ha := (mul_le_mul_of_nonneg_right H.left
    (pow_nonneg (r_nonneg le_rfl (by decide : 1≤691008)) k)).trans h1
  have hb := (mul_le_mul_of_nonneg_right H.right (pow_nonneg s_pos k)).trans h2
  have hc := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (hs _ (by decide : 1≤691008)) middle k)
    (by norm_num [val] : 0 ≤ val 2500000)
  have he : r 1 = 1 := by simp [r]
  rw [he, one_pow, mul_one] at ha
  simp only [adj, sub_mul, sum_sub_distrib] at ha
  rw [pay_total (fun n => r n^k) _ (by decide)] at ha
  have hi : Icc 1 691008 = Ico 1 (691008+1 : ℕ) := by
    ext n
    simp only [mem_Icc,mem_Ico,Nat.lt_succ_iff]
  rw [hi,sum_add_distrib]
  have he0 : val 0 = 0 := by norm_num [val]
  have he1 : val 100 = 0.0001 := by norm_num [val]
  rw [he0,zero_mul] at hb
  rw [he1] at ha
  linarith only [ha,hb,hc,weight_lb k hk]

def p : ℕ := 1000000000000000000000000
def q : ℕ := 1000000000000
def piQ : ℕ := 3141592653589793238460000

def piece (x y k : ℕ) : ℕ :=
  let j := Nat.add (Nat.mul 2 k) 1
  Nat.div (Nat.mul (2*p) (Nat.pow x j)) (Nat.mul j (Nat.pow y j))

def logsum (x y : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => Nat.add (logsum x y k) (piece x y k)

def term (t : ℝ) (k : ℕ) := 2 * (1 / (2 * (k:ℝ) + 1)) * t ^ (2*k+1)

lemma pval : (p:ℝ) = 10^24 := by norm_num [p]
lemma ppos : (0:ℝ) < p := by rw [pval]; norm_num
lemma floor_est {a b : ℕ} (hb : 0 < b) :
    (↑(a/b:ℕ):ℝ) ≤ (a:ℝ)/b ∧ (a:ℝ)/b ≤ ↑(a/b:ℕ)+1 := by
  refine ⟨Nat.cast_div_le, ?_⟩
  rw [div_le_iff₀ (by positivity),mul_comm]
  exact_mod_cast (Nat.lt_mul_div_succ a hb).le

lemma piece_est {x y : ℕ} (hy : 0 < y) (k : ℕ) :
    |(piece x y k:ℝ) - (p:ℝ)*term (x/y) k| ≤ 1 := by
  have h := floor_est (a:=2*p*x^(2*k+1)) (by positivity : 0 < (2*k+1)*y^(2*k+1))
  have he : ((↑(2*p*x^(2*k+1):ℕ):ℝ)/↑((2*k+1)*y^(2*k+1):ℕ)) =
      (p:ℝ)*term (x/y) k := by
    unfold term
    push_cast
    rw [div_pow]
    field_simp
  rw [he] at h
  change |(↑(2*p*x^(2*k+1)/((2*k+1)*y^(2*k+1)):ℕ):ℝ) - _| ≤ 1
  exact abs_le.mpr ⟨by linarith,by linarith⟩

lemma sum_est {x y : ℕ} (hy : 0 < y) (k : ℕ) :
    |(logsum x y k:ℝ) - p * ∑ i ∈ range k, term (x/y) i| ≤ k := by
  induction k with
  | zero => simp [logsum]
  | succ k ih =>
    change |(↑(logsum x y k + piece x y k:ℕ):ℝ) - _| ≤ _
    rw [sum_range_succ, Nat.cast_add, Nat.cast_succ, mul_add, add_sub_add_comm]
    exact (abs_add_le _ _).trans (add_le_add ih (piece_est hy k))

lemma log_tail {a t : ℝ} (ha : 0 ≤ a) (he : t = a/(a+2)) (ht : t ≤ 1/3) (k : ℕ) :
    |(∑ i ∈ range k, term t i) - log (1+a)| ≤ 3*t^(2*k+1) := by
  have hp : 0 ≤ t := by rw [he]; positivity
  have h : HasSum (term t) (log (1+a)) := by
    rw [he]
    exact Real.hasSum_log_one_add ha
  have h1 : HasSum (fun i => term t (i+k))
      (log (1+a) - ∑ i ∈ range k, term t i) := (hasSum_nat_add_iff' k).mpr h
  have h2 := hasSum_geometric_of_lt_one (sq_nonneg t) (by nlinarith : t^2 < 1)
  have hu := h2.mul_left (2*t^(2*k+1))
  rw [abs_sub_comm,← h1.tsum_eq, abs_of_nonneg (tsum_nonneg (fun i => by unfold term; positivity)),h1.tsum_eq]
  refine (hasSum_le (fun i => ?_) h1 hu).trans ?_
  · rw [term,show 2*(i+k)+1 = 2*i + (2*k+1) by omega,pow_add,pow_mul]
    have hn : 1/(2*↑(i+k:ℕ)+1:ℝ) ≤ 1 :=
      (div_le_one (by positivity)).mpr (by norm_cast; omega)
    calc
      _ ≤ 2*1*((t^2)^i*t^(2*k+1)) := by gcongr
      _ = _ := by ring
  · rw [← div_eq_mul_inv,div_le_iff₀ (by nlinarith)]
    rw [mul_right_comm (3:ℝ)]
    exact mul_le_mul_of_nonneg_right (by nlinarith : 2 ≤ 3 * (1-t^2)) (by positivity)

lemma log_est {x y : ℕ} (hy : 0 < y) (hx : y ≤ x) {r : ℝ} (hr : r ≤ 1/3)
    (hu : ((x:ℝ)-y)/(x+y) ≤ r) (k : ℕ) :
    |(logsum (x-y) (x+y) k:ℝ) / p - log ((x:ℝ)/y)| ≤ k / (p:ℝ) + 3*r^(2*k+1) := by
  have h := sum_est (x:=x-y) (y:=x+y) (by omega) k
  rw [Nat.cast_add,Nat.cast_sub hx] at h
  have hxy : (y:ℝ) ≤ x := by exact_mod_cast hx
  have hpos : (0:ℝ) < y := by positivity
  have ha : 0 ≤ (x:ℝ)/y - 1 := sub_nonneg.mpr ((one_le_div hpos).mpr hxy)
  have he : ((x:ℝ)-y)/(x+y) = ((x:ℝ)/y-1)/((x:ℝ)/y-1+2) := by
    have h1 : 0 < (x:ℝ)/y-1+2 := by linarith
    rw [div_eq_div_iff (by positivity : (x:ℝ)+y ≠ 0) h1.ne']
    field_simp
    <;> ring
  have ht := log_tail ha he (hu.trans hr) k
  rw [add_sub_cancel] at ht
  have hp := ppos
  refine (abs_sub_le _ (∑ i ∈ range k, term (((x:ℝ)-y)/(x+y)) i) _).trans (add_le_add ?_ ?_)
  · rw [div_sub' hp.ne', abs_div,abs_of_pos hp]
    exact div_le_div_of_nonneg_right h hp.le
  · exact ht.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (div_nonneg (sub_nonneg.mpr hxy) (by positivity)) hu _) (by norm_num))

def logbase (x y : ℕ) := logsum (x-y) (x+y) 24
def logscale (x y d : ℕ) := d*logbase 2 1 + logbase x (2^d*y)

lemma base_est {x y : ℕ} (hy : 0 < y) (hx : y ≤ x) (hb : x ≤ 2*y) :
    |(logbase x y:ℝ)/p - log ((x:ℝ)/y)| ≤ 1/10^22 := by
  have hr : ((x:ℝ)-y)/(x+y) ≤ 1/3 := by
    rw [div_le_iff₀ (by positivity)]
    linarith [show (x:ℝ) ≤ 2*y by exact_mod_cast hb]
  refine (log_est hy hx le_rfl hr 24).trans ?_
  norm_num [pval]

lemma scale_est {x y d : ℕ} (hy : 0 < y) (hd : d ≤ 40)
    (hl : 2^d*y ≤ x) (hu : x ≤ 2*(2^d*y)) :
    |(logscale x y d:ℝ)/p - log ((x:ℝ)/y)| ≤ 1/10^20 := by
  have hz : 0 < 2^d*y := by positivity
  have hx := hz.trans_le hl
  have h1 := base_est hz hl hu
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
    log_div (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow] at h1
  have h2 := base_est (x:=2) (y:=1) (by decide) (by decide) (by decide)
  rw [Nat.cast_ofNat,Nat.cast_one,div_one] at h2
  have h3 := mul_le_mul_of_nonneg_left h2 (show (0:ℝ) ≤ d by positivity)
  rw [← abs_of_nonneg (by positivity : (0:ℝ) ≤ d), ← abs_mul] at h3
  rw [abs_of_nonneg (by positivity : (0:ℝ) ≤ d)] at h3
  rw [logscale,Nat.cast_add,Nat.cast_mul,log_div (by positivity) (by positivity)]
  have h4 : (d:ℝ) ≤ 40 := by exact_mod_cast hd
  obtain ⟨h5,h6⟩ := abs_le.mp h3
  obtain ⟨h7,h8⟩ := abs_le.mp h1
  rw [add_div,mul_div_assoc]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

def angleN (l d n : ℕ) : ℕ :=
  Nat.mul 3000175332800 (Nat.add (logscale l 1 d) (logsum (Nat.sub n l) (Nat.add n l) 4))

lemma angle_approx {l d n : ℕ} (hl : 0 < l) (hd : d ≤ 40) (h1 : 2^d ≤ l)
    (h2 : l ≤ 2*2^d) (hn : l ≤ n) (hu : 64*n ≤ 65*l) :
    |(angleN l d n : ℝ)/p - T * log n| ≤ 0.000002 := by
  have h := scale_est (x:=l) (y:=1) (by decide) hd (by simpa) (by simpa)
  rw [Nat.cast_one,div_one] at h
  have h3 : ((n:ℝ)-l)/(n+l) ≤ 1/128 := by
    rw [div_le_iff₀ (by positivity)]
    have hg : (l:ℝ) ≤ n := by exact_mod_cast hn
    linarith [show 64*(n:ℝ) ≤ 65*l by exact_mod_cast hu]
  have h4 := log_est hl hn (by norm_num) h3 4
  have h5 := hl.trans_le hn
  rw [log_div (by positivity) (by positivity)] at h4
  have h6 : |(logsum (n-l) (n+l) 4 : ℝ) / p - (log n-log l)| ≤ 4/10^19 := by
    apply h4.trans
    norm_num [pval]
  change |(↑(3000175332800 * (logscale l 1 d + logsum (n-l) (n+l) 4) : ℕ) : ℝ)/p - _| ≤ _
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,mul_div_assoc,add_div,T]
  obtain ⟨ha,hb⟩ := abs_le.mp h
  obtain ⟨hc,he⟩ := abs_le.mp h6
  exact abs_le.mpr ⟨by linarith,by linarith⟩

def c : ℕ := 5659089885522560258730768
def turns : ℕ := 12363153437137
lemma approx_L :
    |26891814780746179470021081 / 10^24 - L| ≤ 3 / 10^20 := by
  let y : ℝ := (3141592653589793238462642:ℝ)/10^24
  have hy : 3 < y := by norm_num [y]
  have hy0 : 0 < y := by linarith
  have hp := Real.pi_pos
  have hg := log_le_sub_one_of_pos (div_pos hy0 hp)
  rw [log_div hy0.ne' hp.ne'] at hg
  have hh := log_le_sub_one_of_pos (div_pos hp hy0)
  rw [log_div hp.ne' hy0.ne'] at hh
  have he1 : y/π ≤ 1+1/10^20 := by
    rw [div_le_iff₀ hp]; unfold y; linarith [Real.pi_gt_d20]
  have he2 : π/y ≤ 1+1/10^20 := by
    rw [div_le_iff₀ hy0]; unfold y; linarith [Real.pi_lt_d20]
  have ht := Tpos
  have ha := scale_est (x:=3000175332800*p) (y:=2*3141592653589793238462642) (d:=38)
    (by decide) (by decide) (by decide) (by decide)
  have hn : logscale (3000175332800*p) (2*3141592653589793238462642) 38 = 26891814780746179470021081 := by
    decide +kernel
  have he : (↑(3000175332800*p:ℕ):ℝ)/↑(2*3141592653589793238462642:ℕ) = T/(2*y) := by norm_num [T,p,piQ,y]
  rw [hn, he, pval, Nat.cast_ofNat,log_div ht.ne' (by positivity),
    log_mul (by positivity) hy0.ne'] at ha
  rw [L,Q, log_div ht.ne' (by positivity),log_mul (by positivity) hp.ne']
  obtain ⟨ha1,ha2⟩ := abs_le.mp ha
  exact abs_le.mpr ⟨by linarith,by linarith⟩

lemma approx_c : |(c:ℝ) / p - (phase + turns * (2*π))| ≤ 0.000001 := by
  obtain ⟨hl,hu⟩ := abs_le.mp approx_L
  rw [abs_le]
  norm_num [c,p,phase,T,turns]
  constructor <;> linarith [Real.pi_gt_d20,Real.pi_lt_d20]

def poly (x : ℝ) : ℝ :=
  1 - x^2/2 + x^4/24 - x^6/720 + x^8/40320 - x^10/3628800 + x^12/479001600

lemma tail_step {x : ℝ} (hx : |x| ≤ 1.6) (n : ℕ) :
    ‖(-1:ℝ)^(n+7)*x^(2*(n+7))/↑(2*(n+7)).factorial‖ ≤ 0.0000001*(1/2)^n := by
  simp only [Real.norm_eq_abs,abs_div,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,
    Nat.abs_cast]
  induction n with
  | zero =>
    apply (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (abs_nonneg _) hx _) (by positivity)).trans
    norm_num [Nat.factorial]
  | succ n ih =>
    let m := 2*(n+7)
    have hm : (14:ℝ) ≤ m := by exact_mod_cast (by unfold m; omega : 14 ≤ m)
    rw [show 2*(n+1+7) = m+1+1 by unfold m; omega,Nat.factorial_succ,Nat.factorial_succ,
      Nat.cast_mul,Nat.cast_mul,Nat.cast_add,Nat.cast_add,Nat.cast_one,
      pow_succ,pow_succ,pow_succ]
    have h1 : |x|^2 ≤ ((m:ℝ)+1+1)*(m+1)*(1/2) := by nlinarith [abs_nonneg x]
    calc
      _ = |x|^m / m.factorial * (|x|^2 / (((m:ℝ)+1+1)*(m+1))) := by field_simp
      _ ≤ 0.0000001*(1/2)^n*(1/2) := by
        apply mul_le_mul ih _ (by positivity) (by positivity)
        rw [div_le_iff₀ (by positivity)]
        linarith
      _ = _ := mul_assoc _ _ _

lemma poly_est {x : ℝ} (hx : |x| ≤ 1.6) : |cos x - poly x| ≤ 0.0000002 := by
  have h := (hasSum_nat_add_iff' 7).mpr (Real.hasSum_cos x)
  have hh := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_left
    (0.0000001:ℝ)
  have hi := h.norm_le_of_bounded hh (tail_step hx)
  have he : ∑ n ∈ range 7, (-1:ℝ)^n*x^(2*n)/↑(2*n).factorial = poly x := by
    norm_num [sum_range_succ,Nat.factorial,poly]
    <;> ring
  rw [Real.norm_eq_abs, he] at hi
  exact hi.trans (by norm_num)

def den : ℕ := 479001600*p^12
def upper (x : ℕ) : ℕ :=
  let u := Nat.mul x x
  let v := Nat.mul u u
  Nat.add den (Nat.mul v (Nat.add (19958400*p^8) (Nat.mul v (Nat.add (11880*p^4) v))))
def lower (x : ℕ) : ℕ :=
  let u := Nat.mul x x
  let v := Nat.mul u u
  Nat.mul u (Nat.add (239500800*p^10) (Nat.mul v (Nat.add (665280*p^6) (Nat.mul v (132*p^2)))))
def num (x : ℕ) := Nat.sub (upper x) (lower x)
lemma denpos : (0:ℝ) < den := by exact_mod_cast (by decide : 0 < den)
lemma eval_poly (x : ℕ) :
    (num x:ℝ)/den = max (poly (x/p)) 0 := by
  have hp := ppos
  have he : poly (x/p) = ((upper x:ℝ)-lower x)/den := by
    simp only [poly,upper,lower,den,Nat.add_eq,Nat.mul_eq,Nat.cast_add,Nat.cast_mul,
      Nat.cast_pow,Nat.cast_ofNat]
    field_simp
    ring
  rw [he,num,Nat.sub_eq]
  rcases le_total (lower x) (upper x) with a|a
  · rw [Nat.cast_sub a,max_eq_left (div_nonneg (sub_nonneg.mpr (by exact_mod_cast a)) denpos.le)]
  · rw [Nat.sub_eq_zero_of_le a,Nat.cast_zero,zero_div,
      max_eq_right (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (by exact_mod_cast a)) denpos.le)]

def foldArg (y : ℕ) := Nat.add (Nat.sub y (piQ/2)) (Nat.sub (piQ/2) y)
def mag (x : ℕ) := num (foldArg (Nat.mod x piQ))
def wave (x : ℕ) : ℝ := (-1:ℝ)^(x/piQ)*(mag x:ℝ)/den
lemma pi_err : |(piQ:ℝ)/p - π| ≤ 1/10^20 := by
  norm_num [p,piQ,abs_le]
  constructor <;> linarith [Real.pi_gt_d20,Real.pi_lt_d20]

lemma fold_real (x : ℕ) :
    (foldArg x:ℝ)/p = |(↑(piQ/2:ℕ):ℝ)/p - x/p| := by
  rw [foldArg, Nat.add_eq, Nat.sub_eq, Nat.sub_eq, ← sub_div,abs_div,abs_of_pos ppos]
  rcases le_total x (piQ/2) with h|h
  · rw [Nat.sub_eq_zero_of_le h, zero_add, Nat.cast_sub h,
      abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]
  · rw [Nat.sub_eq_zero_of_le h, add_zero, Nat.cast_sub h,
      abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast h)), neg_sub]

lemma small_sine {y : ℕ} (hy : y < piQ) :
    |(num (foldArg y):ℝ)/den - sin (y/p)| ≤ 0.0000003 := by
  have hp := ppos
  have hpi : (y:ℝ)/p ≤ π := by
    have h : (y:ℝ) ≤ (piQ:ℝ) := by exact_mod_cast hy.le
    apply (div_le_div_of_nonneg_right h hp.le).trans
    norm_num [piQ,p]
    linarith [Real.pi_gt_d20]
  have hy0 : (0:ℝ) ≤ y/p := by positivity
  have ht : 1.57 ≤ (↑(piQ/2:ℕ):ℝ)/p ∧ (↑(piQ/2:ℕ):ℝ)/p ≤ 1.58 := by norm_num [piQ,p]
  have hc : |(foldArg y:ℝ)/p| ≤ 1.6 := by
    rw [fold_real,abs_abs,abs_le]
    constructor <;> linarith [Real.pi_lt_d20]
  have h1 := poly_est hc
  have h2 := Real.abs_sin_sub_sin_le (π/2-((↑(piQ/2:ℕ):ℝ)/p-y/p)) (y/p)
  rw [Real.sin_pi_div_two_sub] at h2
  have h3 : |π/2-((↑(piQ/2:ℕ):ℝ)/p-y/p)-y/p| ≤ 1/10^20 := by
    rw [abs_le]
    norm_num [piQ,p]
    constructor <;> linarith [Real.pi_gt_d20,Real.pi_lt_d20]
  have hh := h2.trans h3
  have hz := sin_nonneg_of_nonneg_of_le_pi hy0 hpi
  rw [eval_poly,fold_real]
  rw [fold_real,cos_abs] at h1
  obtain ⟨h4,h5⟩ := abs_le.mp h1
  obtain ⟨h6,h7⟩ := abs_le.mp hh
  rw [abs_le, max_def]
  split <;> constructor <;> linarith

lemma wave_est {x : ℕ} (hx : (x:ℝ)/p ≤ 10^14) :
    |wave x - sin (x/p)| ≤ 0.000002 := by
  let i := x/piQ
  let y := x%piQ
  have he : (x:ℝ)/p = (y:ℝ)/p + (i:ℝ)*((piQ:ℝ)/p) := by
    rw [← mul_div_assoc, ← add_div]
    congr 1
    have hh : y + i*piQ = x := by rw [mul_comm];exact Nat.mod_add_div x piQ
    exact_mod_cast hh.symm
  have hv := small_sine (show y < piQ from Nat.mod_lt _ (by decide))
  have hy : (0:ℝ) ≤ y/p := div_nonneg (by positivity) ppos.le
  have hi : (i:ℝ) ≤ 10^14 := by
    have h : (1:ℝ) ≤ (piQ:ℝ)/p := by norm_num [piQ,p]
    linarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) i)]
  have hh := Real.abs_sin_sub_sin_le ((y:ℝ)/p+i*π) (x/p)
  have he' : |(y:ℝ)/p+i*π-x/p| ≤ 0.000001 := by
    rw [he, show (y:ℝ)/p+i*π-(y/p+i*((piQ:ℝ)/p)) =
        -((i:ℝ)*((piQ:ℝ)/p-π)) by ring,abs_neg,abs_mul,Nat.abs_cast]
    apply (mul_le_mul hi pi_err (abs_nonneg _) (by norm_num)).trans
    norm_num
  have ha := hh.trans he'
  rw [Real.sin_add_nat_mul_pi] at ha
  have hb : |wave x - (-1)^i * sin (y/p)| ≤ 0.0000003 := by
    rw [wave,mul_div_assoc,← mul_sub,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
    exact hv
  apply (abs_sub_le _ _ _).trans
  exact (add_le_add hb ha).trans (by norm_num)

lemma angle_mag {l d n : ℕ} (hl : 0 < l) (hd : d ≤ 40) (h1 : 2^d ≤ l)
    (h2 : l ≤ 2*2^d) (hn : l ≤ n) (hu : 64*n ≤ 65*l) (hm : n ≤ 691008) :
    |(-wave (angleN l d n)) - sin (-T * log n)| ≤ 0.000005 ∧
    |wave (angleN l d n+c) - sin (phase + T*log n)| ≤ 0.000005 := by
  have h := angle_approx hl hd h1 h2 hn hu
  have hle : T*log n ≤ 9*10^13 := by
    have hr := r_nonneg hm (hl.trans_le hn)
    unfold r at hr
    unfold T
    linarith
  have ha : (angleN l d n:ℝ)/p ≤ 9*10^13+1 := by linarith [(abs_le.mp h).2]
  have hc : (c:ℝ)/p ≤ 6 := by norm_num [p,c]
  constructor
  · rw [neg_mul,Real.sin_neg,neg_sub_neg,abs_sub_comm]
    exact (abs_sub_le _ (sin ((angleN l d n:ℝ)/p)) _).trans
      ((add_le_add (wave_est (by linarith))
        ((Real.abs_sin_sub_sin_le _ _).trans h)).trans (by norm_num))
  · have hw : (↑(angleN l d n+c:ℕ):ℝ)/p ≤ 10^14 := by
      rw [Nat.cast_add,add_div]; linarith
    have hw' : |(↑(angleN l d n+c:ℕ):ℝ)/p -
        (phase+T*log n + turns*(2*π))| ≤ 0.000003 := by
      rw [Nat.cast_add,add_div,abs_le]
      obtain ⟨ha1,ha2⟩ := abs_le.mp h
      obtain ⟨hc1,hc2⟩ := abs_le.mp approx_c
      constructor <;> linarith
    have he := (Real.abs_sin_sub_sin_le _ _).trans hw'
    rw [Real.sin_add_nat_mul_two_pi] at he
    exact (abs_sub_le _ _ _).trans ((add_le_add (wave_est hw) he).trans (by norm_num))

def rat (l n : ℕ) : ℝ := ((n:ℝ)+3*l)/(3*n+l)
def cap (w : ℕ) : ℝ := (w+1:ℝ)/q
def scale (l n w : ℕ) : ℝ := (w:ℝ)/q * rat l n
lemma qpos : (0:ℝ) < q := by norm_num [q]

lemma rat_bounds {l n : ℕ} (hl : 0 < l) (hn : l ≤ n) (hu : 64*n ≤ 65*l) :
    0 ≤ rat l n ∧ rat l n ≤ 1 ∧
    √(l:ℝ) ≤ rat l n * √(n:ℝ) ∧ rat l n * √(n:ℝ) ≤ 1.000001 * √(l:ℝ) := by
  have h : (l:ℝ) ≤ n := by exact_mod_cast hn
  have hr : 64*(n:ℝ) ≤ 65*l := by exact_mod_cast hu
  have hp : (0:ℝ) < l := by positivity
  have he : 0 ≤ (n:ℝ)-l := by linarith
  have hd : 0 < 3*(n:ℝ)+l := by positivity
  unfold rat
  refine ⟨by positivity,(div_le_one hd).mpr (by linarith),?_,?_⟩
  · rw [div_mul_eq_mul_div, le_div_iff₀ hd]
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
    linarith [pow_nonneg he 3]
  · rw [div_mul_eq_mul_div, div_le_iff₀ hd]
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
    have h1 := pow_le_pow_left₀ he (show (n:ℝ)-l ≤ l/64 by linarith) 3
    have h2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ 4*l)
        (by linarith : 4*(l:ℝ) ≤ 3*n+l) 2) hp.le
    linarith [pow_nonneg hp.le 3]

lemma cap_bound {l w : ℕ} (hh : q^2 ≤ (w+1)^2*l) : 1 ≤ cap w * √(l:ℝ) := by
  unfold cap
  rw [div_mul_eq_mul_div, le_div_iff₀ qpos,one_mul]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  exact_mod_cast hh

lemma scale_estimate {l n w : ℕ} (hl : 0 < l) (hn : l ≤ n) (hu : 64*n ≤ 65*l)
    (hw : 10^9 ≤ w) (hw' : w^2*l ≤ q^2) (hh : q^2 ≤ (w+1)^2*l) :
    0 ≤ scale l n w ∧ scale l n w ≤ cap w ∧
      |scale l n w - 1/√(n:ℝ)| ≤ 0.000001 * cap w := by
  have hp := qpos
  have hn' := hl.trans_le hn
  have hs : 0 < √(n:ℝ) := by positivity
  have ht : 0 < √(l:ℝ) := by positivity
  have hj : (10:ℝ)^9 ≤ w := by exact_mod_cast hw
  obtain ⟨hr,hr',h1,h2⟩ := rat_bounds hl hn hu
  have h3 := cap_bound hh
  have h4 : (w:ℝ)/q * √(l:ℝ) ≤ 1 := by
    rw [div_mul_eq_mul_div,div_le_one hp]
    apply le_of_sq_le_sq _ hp.le
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    exact_mod_cast hw'
  have h5 : (w:ℝ)/q ≤ cap w := by unfold cap; gcongr; linarith
  have h6 : cap w * rat l n ≤ scale l n w + 0.000001 * cap w := by
    unfold cap scale
    field_simp
    linarith
  have h7 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ cap w by unfold cap;positivity)
  have h8 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ (w:ℝ)/q by positivity)
  have h9 : (w:ℝ)/q ≤ 1 / √(l:ℝ) := (le_div_iff₀ ht).mpr h4
  have h10 : 1/√(n:ℝ) ≤ cap w := (div_le_iff₀ hs).mpr
    (h3.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by exact_mod_cast hn))
      (by unfold cap;positivity)))
  refine ⟨by unfold scale; positivity,?_,abs_le.mpr ⟨?_,?_⟩⟩
  · exact (mul_le_of_le_one_right (by positivity : (0:ℝ) ≤ w/q) hr').trans h5
  · have h11 : 1/√(n:ℝ) ≤ cap w * rat l n :=
      (div_le_iff₀ hs).mpr (by linarith)
    linarith
  · have h11 : scale l n w ≤ 1.000001 / √(n:ℝ) := by
      rw [le_div_iff₀ hs,scale]
      linarith
    rw [show 1.000001 / √(n:ℝ) = 1.000001 * (1 / √(n:ℝ)) by ring] at h11
    linarith

def unitVal (l n w x : ℕ) : ℕ :=
  Nat.div (Nat.mul (mag x) (Nat.mul w (Nat.add n (Nat.mul 3 l))))
    (Nat.mul den (Nat.add (Nat.mul 3 n) l))

def trig (l n w x e : ℕ) : ℕ :=
  let value := unitVal l n w x
  cond (Nat.beq (Nat.mod (Nat.div x piQ) 2) e) (Nat.add (2*q) value) (Nat.sub (2*q) value)

lemma cap_pos (w : ℕ) : 0 < cap w := by have := qpos; unfold cap;positivity

lemma unitVal_error {l n : ℕ} (hl : 0 < l) (w x : ℕ) :
    |(unitVal l n w x:ℝ)/q - (mag x:ℝ)/den * scale l n w| ≤ 1/q := by
  have hden := denpos
  have hdn : 0 < den := by decide
  have h := floor_est (a:=mag x*(w*(n+3*l))) (by positivity : 0 < den*(3*n+l))
  have h1 : |(unitVal l n w x:ℝ) - (mag x:ℝ)*(w*(n+3*l))/(den*(3*n+l))| ≤ 1 := by
    change |(↑(mag x*(w*(n+3*l))/(den*(3*n+l)):ℕ):ℝ) - _| ≤ _
    push_cast at h
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have hp := qpos
  rw [show (mag x:ℝ)/den * scale l n w =
      ((mag x:ℝ)*(w*(n+3*l))/(den*(3*n+l)))/q by unfold scale rat; field_simp,
    ← sub_div,abs_div,abs_of_pos hp]
  exact div_le_div_of_nonneg_right h1 hp.le

lemma signs (i e : ℕ) (he : e ≤ 1) (u : ℝ) :
    (-1:ℝ)^e * ((-1)^i * u) = (if i%2=e then u else -u) := by
  have hh : (-1:ℝ)^i = (-1:ℝ)^(i%2) := by
    conv_lhs => rw [← Nat.mod_add_div i 2, pow_add,pow_mul]
    norm_num
  rw [hh]
  rcases (by omega : i%2 = 0 ∨ i%2 = 1) with h|h <;>
    rw [h] <;> interval_cases e <;> norm_num

lemma code_eq (i e k : ℕ) (hv : k ≤ 2*q) :
    (↑(cond (Nat.beq i e) (2*q+k) (2*q-k)) : ℝ)/q - 2 =
      (if i=e then (k:ℝ)/q else -((k:ℝ)/q)) := by
  have hp := qpos
  by_cases h : i=e
  · rw [if_pos h, show Nat.beq i e = true from Nat.beq_eq.mpr h]
    simp only [cond_true,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    field_simp
    <;> ring
  · have hd' : Nat.beq i e = false := by
      exact Bool.eq_false_iff.mpr (fun h0 => h (Nat.beq_eq.mp h0))
    rw [if_neg h,hd']
    simp only [cond_false,Nat.cast_sub hv,Nat.cast_mul,Nat.cast_ofNat]
    field_simp
    <;> ring

lemma trig_est {l n w x e : ℕ} (hl : 0 < l) (he : e ≤ 1) (hw : 10^9 ≤ w)
    (hs : 0 ≤ scale l n w) (hs' : scale l n w ≤ cap w) (hcap : cap w ≤ 1.1)
    {y : ℝ} (ha : |(-1:ℝ)^e * wave x - sin y| ≤ 0.000005)
    (hb : |scale l n w - 1/√(n:ℝ)| ≤ 0.000001 * cap w) :
    (trig l n w x e:ℝ)/q - 2 - 0.00001*cap w ≤ sin y / √(n:ℝ) := by
  have hp := qpos
  have hd := denpos
  have hf := unitVal_error (n:=n) hl w x
  let u : ℝ := (mag x:ℝ)/den
  let v : ℝ := (unitVal l n w x:ℝ)/q
  have heq : (-1:ℝ)^e * wave x = (if x/piQ%2=e then u else -u) := by
    rw [wave,mul_div_assoc]
    exact signs _ _ he u
  rw [heq] at ha
  have hu : u ≤ 1.1 := by
    obtain ⟨h1,h2⟩ := abs_le.mp ha
    by_cases h : x/piQ%2=e <;> simp only [h, if_true, if_false] at h1 h2 <;> linarith [Real.sin_le_one y, Real.neg_one_le_sin y]
  have hq : 1/(q:ℝ) ≤ 0.000001 * cap w := by
    unfold cap
    have : (10:ℝ)^9 ≤ w := by exact_mod_cast hw
    field_simp
    linarith
  have hv : unitVal l n w x ≤ 2*q := by
    have h : v ≤ 2 := by
      have h1 := mul_le_mul hu (hs'.trans hcap) hs (by norm_num)
      have h2 : v - u * scale l n w ≤ 1/q := (abs_le.mp hf).2
      linarith
    have h' := (div_le_iff₀ hp).mp h
    exact_mod_cast h'
  have hcode : (trig l n w x e:ℝ)/q - 2 = (if x/piQ%2=e then v else -v) := by
    exact code_eq (x/piQ%2) e _ hv
  have hsin : |sin y * (scale l n w - 1/√(n:ℝ))| ≤ 0.000001 * cap w := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (abs_sin_le_one y)).trans hb
  have hmul := mul_le_mul_of_nonneg_right (abs_le.mp ha).2 hs
  rw [hcode]
  have hf' : |v-u*scale l n w| ≤ 1/q := hf
  obtain ⟨h1,h2⟩ := abs_le.mp hf'
  have h3 := (abs_le.mp hsin).2
  rw [mul_sub,mul_one_div] at h3
  by_cases h : x/piQ%2=e <;> simp only [h, if_true, if_false] at hmul ⊢ <;> linarith only [h1,h2,h3,hmul,hq,hs',hs]

def ra (l d w n : ℕ) := trig l n w (angleN l d n) 1
def rb (l d w n : ℕ) := trig l n w (Nat.add (angleN l d n) c) 0

lemma ab_est {l n w d : ℕ} (hl : 0 < l) (hd : d ≤ 40)
    (h1 : 2^d ≤ l) (h2 : l ≤ 2*2^d) (hn : l ≤ n) (hu : 64*n ≤ 65*l)
    (hm : n ≤ 691008) (hw : 10^9 ≤ w) (hw' : w^2*l ≤ q^2)
    (hh : q^2 ≤ (w+1)^2*l) (hwq : w ≤ q) :
    (ra l d w n:ℝ)/q - 2 - 0.00001*cap w ≤ a n ∧
    (rb l d w n:ℝ)/q - 2 - 0.00001*cap w ≤ b n := by
  obtain ⟨ha,hb⟩ := angle_mag hl hd h1 h2 hn hu hm
  obtain ⟨hs,ht,hv⟩ := scale_estimate hl hn hu hw hw' hh
  have hc : cap w ≤ 1.1 := by
    rw [cap,div_le_iff₀ qpos]
    have h : (w:ℝ) ≤ q := by exact_mod_cast hwq
    have h' : (100:ℝ) ≤ q := by norm_num [q]
    linarith only [h,h']
  constructor
  · exact trig_est hl (e:=1) le_rfl hw hs ht hc (by simpa using ha) hv
  · exact trig_est hl (x:=angleN l d n+c) (e:=0) (by decide) hw hs ht hc (by simpa using hb) hv


def roll (f : ℕ → ℕ) (l : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => Nat.add (roll f l j) (f (Nat.add l j))

def debit (l : ℕ) : ℕ := if l=2 then 700000 else if l=3 then 300000 else 0
def credit (l : ℕ) : ℕ := if l=20 then 750000 else 0

def budget (u v m w x : ℕ) : Bool :=
  Nat.ble (100000*(v*1000000+2*q*m)+m*(w+1)) (100000*(u*1000000+x))
def width (u m w : ℕ) : Bool := Nat.ble (m*(w+1)) (2000000*u)

def testBlock (l h u v U V d w : ℕ) : Bool :=
  let m := h-l
  Nat.ble 1 l && Nat.ble (l+1) h && Nat.ble h 691009 &&
  Nat.ble d 40 && Nat.ble (2^d) l && Nat.ble l (2*2^d) &&
  Nat.ble (64*(h-1)) (65*l) &&
  Nat.ble (10^9) w && Nat.ble w q && Nat.ble (w^2*l) (q^2) && Nat.ble (q^2) ((w+1)^2*l) &&
  (Nat.ble m 1 || (Nat.ble 21 l && width u m w && width U m w && width v m w && width V m w)) &&
  budget (u+credit l) (U+debit l) m w (roll (ra l d w) l m) &&
  budget V v m w (roll (rb l d w) l m)

lemma roll_sum (f : ℕ → ℕ) (l m : ℕ) :
    (roll f l m:ℝ) = ∑ n ∈ Ico l (l+m), (f n:ℝ) := by
  induction m with
  | zero => simp [roll]
  | succ m ih =>
    rw [roll,Nat.add_eq,Nat.add_eq,Nat.cast_add,ih,← Nat.add_assoc,
      sum_Ico_succ_top (Nat.le_add_right l m)]

lemma width_val {x l h w : ℕ} (hh : l ≤ h) (hx : width x (h-l) w = true) :
    ((h:ℝ)-l) * cap w ≤ 2 * val x := by
  rw [width,Nat.ble_eq] at hx
  have h1 : (↑(h-l:ℕ):ℝ) * ((w:ℝ)+1) ≤ 2000000 * x := by exact_mod_cast hx
  rw [Nat.cast_sub hh] at h1
  unfold cap val
  rw [show (q:ℝ) = 1000000000000 by norm_num [q]]
  linarith

lemma budget_val (f : ℕ → ℕ) (g : ℕ → ℝ) {l h u v w : ℕ} (hh : l ≤ h)
    (hg : ∀ n ∈ Ico l h, (f n:ℝ)/q - 2 - 0.00001*cap w ≤ g n)
    (hb : budget u v (h-l) w (roll f l (h-l)) = true) :
    val v ≤ val u + ∑ n ∈ Ico l h, g n := by
  rw [budget, Nat.ble_eq] at hb
  have h1 : 100000*((v:ℝ)*1000000+2*q*↑(h-l:ℕ))+↑(h-l:ℕ)*((w:ℝ)+1) ≤
      100000*((u:ℝ)*1000000+↑(roll f l (h-l))) := by exact_mod_cast hb
  rw [roll_sum,Nat.add_sub_of_le hh] at h1
  have h2 := Finset.sum_le_sum hg
  rw [sum_sub_distrib,sum_sub_distrib,← Finset.sum_div,sum_const,sum_const,Nat.card_Ico,
    nsmul_eq_mul,nsmul_eq_mul] at h2
  unfold cap at h2
  have hq : (q:ℝ)=1000000000000 := by norm_num [q]
  rw [hq] at h1
  rw [hq] at h2
  unfold val
  linarith only [h1,h2]

lemma norm_term (w : ℕ) {l n : ℕ} (hh : q^2 ≤ (w+1)^2*l) (hl : 0 < l) (hn : l ≤ n)
    (x : ℝ) : |sin x/√(n:ℝ)| ≤ cap w := by
  have hp := hl.trans_le hn
  rw [abs_div,abs_of_nonneg (Real.sqrt_nonneg _),div_le_iff₀ (by positivity)]
  exact (abs_sin_le_one x).trans ((cap_bound hh).trans
    (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (by exact_mod_cast hn)) (cap_pos w).le))

lemma span (g : ℕ → ℝ) {l h : ℕ} (hh : l ≤ h) {x : ℝ}
    (hg : ∀ n ∈ Ico l h, |g n| ≤ x) :
    |∑ n ∈ Ico l h, g n| ≤ ((h:ℝ)-l)*x := by
  refine (abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hg).trans_eq ?_)
  rw [Finset.sum_const,Nat.card_Ico,nsmul_eq_mul,Nat.cast_sub hh]

lemma inside {u v w : ℕ} {l j h : ℕ} (hj : l ≤ j) (hk : j ≤ h)
    (hu : width u (h-l) w = true) (hv : width v (h-l) w = true)
    {x y : ℝ} (he : val v ≤ val u + (x+y)) (hx : |x| ≤ ((j:ℝ)-l)*cap w)
    (hy : |y| ≤ ((h:ℝ)-j)*cap w) :
    0 ≤ val u + x := by
  have ha := width_val (hj.trans hk) hu
  have hb := width_val (hj.trans hk) hv
  linarith only [ha,hb,he,(abs_le.mp hx).1,(abs_le.mp hy).2]

lemma inside' {u v w : ℕ} {l j h : ℕ} (hj : l ≤ j) (hk : j ≤ h)
    (hu : width u (h-l) w = true) (hv : width v (h-l) w = true)
    {x y : ℝ} (he : val v ≤ val u + (x+y)) (hx : |x| ≤ ((j:ℝ)-l)*cap w)
    (hy : |y| ≤ ((h:ℝ)-j)*cap w) :
    0 ≤ val u + y := by
  have ha := width_val (hj.trans hk) hu
  have hb := width_val (hj.trans hk) hv
  linarith only [ha,hb,he,(abs_le.mp hx).2,(abs_le.mp hy).1]

lemma pay_zero {l : ℕ} (hl : 21 ≤ l) : pay l = 0 := by
  simp [pay,show l ≠ 2 by omega,show l ≠ 3 by omega,show l ≠ 20 by omega]
lemma delta_val (l : ℕ) : pay l = val (debit l) - val (credit l) := by
  unfold pay val debit credit
  split_ifs <;> norm_num <;> omega

lemma patch {l h : ℕ} (hl : l < h) (hw : h-l ≤ 1 ∨ 21 ≤ l) :
    ∑ n ∈ Ico l h, pay n = val (debit l) - val (credit l) := by
  rcases hw with hw|hw
  · rw [show h=l+1 by omega,sum_Ico_succ_top le_rfl,Ico_self,sum_empty,zero_add,delta_val]
  · rw [← delta_val,pay_zero hw]
    exact sum_eq_zero (fun n hn => pay_zero (hw.trans (mem_Ico.mp hn).1))

lemma val_add (u v : ℕ) : val (u+v) = val u + val v := by
  simp [val,add_div]

lemma block {l h u v U V d w : ℕ} (ht : testBlock l h u v U V d w = true) :
    Segment l h u v U V := by
  simp only [testBlock,Bool.and_eq_true,Bool.or_eq_true,Nat.ble_eq,and_assoc] at ht
  obtain ⟨hl,hh,hm,hd,h1,h2,hu,hw,hwq,hw',hq,hwidth,ha,hb⟩ := ht
  have hlh : l < h := hh
  have bounds (n : ℕ) (hn : n ∈ Ico l h) :=
    ab_est (l:=l) (w:=w) (d:=d) (n:=n) hl hd h1 h2 (mem_Ico.mp hn).1
      (by have := (mem_Ico.mp hn).2; omega) (by have := (mem_Ico.mp hn).2; omega)
      hw hw' hq hwq
  have hL : val U ≤ val u + ∑ n ∈ Ico l h, adj n := by
    have he := budget_val (ra l d w) a hlh.le (fun n hn => (bounds n hn).1) ha
    rw [val_add,val_add] at he
    simp only [adj,sum_sub_distrib,patch hlh (hwidth.imp_right (fun x => x.1))]
    linarith only [he]
  have hR := budget_val (rb l d w) b hlh.le (fun n hn => (bounds n hn).2) hb
  have vn (n : ℕ) : 0 ≤ val n := by unfold val; positivity
  refine ⟨hlh.le,hL,hR,?_,?_⟩
  · intro j hj hk
    rcases hwidth with h'|⟨hl',hu,hU,-,-⟩
    · rcases (by omega : j=l ∨ j=h) with rfl|rfl
      · simpa using vn u
      · exact (vn U).trans hL
    have hs (i k : ℕ) (hi : l ≤ i) (hik : i ≤ k) :
        |∑ n ∈ Ico i k, adj n| ≤ ((k:ℝ)-i)*cap w := by
      refine span _ hik ?_
      intro n hn
      have hy := hi.trans (mem_Ico.mp hn).1
      rw [adj,pay_zero (hl'.trans hy),sub_zero]
      exact norm_term _ hq hl hy _
    rw [← sum_Ico_consecutive _ hj hk] at hL
    exact inside hj hk hu hU hL (hs _ _ le_rfl hj) (hs _ _ hj hk)
  · intro j hj hk
    rcases hwidth with h'|⟨-,-,-,hv,hV⟩
    · rcases (by omega : j=l ∨ j=h) with rfl|rfl
      · exact (vn v).trans hR
      · simpa using vn V
    rw [← sum_Ico_consecutive _ hj hk] at hR
    exact inside' hj hk hV hv hR
      (span b hj (fun n hn => norm_term _ hq hl (mem_Ico.mp hn).1 _))
      (span b hk (fun n hn => norm_term _ hq hl (hj.trans (mem_Ico.mp hn).1) _))


-- Kernel reduction checks the eight natural numbers indexing each interval.
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 14000 in
lemma group0 : Segment 1 49 100 0 555178 651220 := by
  have w0 : testBlock 1 2 100 0 89 584374 0 1000000000000 = true := by decide +kernel
  have w1 : testBlock 2 3 89 584374 6891 1169926 1 707106781186 = true := by decide +kernel
  have w2 : testBlock 3 4 6891 1169926 106884 1737819 1 577350269189 = true := by decide +kernel
  have w3 : testBlock 4 5 106884 1737819 135844 1469638 2 500000000000 = true := by decide +kernel
  have w4 : testBlock 5 6 135844 1469638 578550 1865889 2 447213595499 = true := by decide +kernel
  have w5 : testBlock 6 7 578550 1865889 881010 1951113 2 408248290463 = true := by decide +kernel
  have w6 : testBlock 7 8 881010 1951113 692031 1606485 2 377964473009 = true := by decide +kernel
  have w7 : testBlock 8 9 692031 1606485 339809 1302727 3 353553390593 = true := by decide +kernel
  have w8 : testBlock 9 10 339809 1302727 672872 1580804 3 333333333333 = true := by decide +kernel
  have w9 : testBlock 10 11 672872 1580804 726679 1442377 3 316227766016 = true := by decide +kernel
  have w10 : testBlock 11 12 726679 1442377 547188 1155156 3 301511344577 = true := by decide +kernel
  have w11 : testBlock 12 13 547188 1155156 359580 874708 3 288675134594 = true := by decide +kernel
  have w12 : testBlock 13 14 359580 874708 622402 1139754 3 277350098112 = true := by decide +kernel
  have w13 : testBlock 14 15 622402 1139754 387166 1023001 3 267261241912 = true := by decide +kernel
  have w14 : testBlock 15 16 387166 1023001 596798 1105039 3 258198889747 = true := by decide +kernel
  have w15 : testBlock 16 17 596798 1105039 567879 1226687 4 250000000000 = true := by decide +kernel
  have w16 : testBlock 17 18 567879 1226687 623450 1133830 4 242535625036 = true := by decide +kernel
  have w17 : testBlock 18 19 623450 1133830 639697 1009611 4 235702260395 = true := by decide +kernel
  have w18 : testBlock 19 20 639697 1009611 687603 1179598 4 229415733870 = true := by decide +kernel
  have w19 : testBlock 20 21 687603 1179598 1218450 975805 4 223606797749 = true := by decide +kernel
  have w20 : testBlock 21 22 1218450 975805 1008838 770247 4 218217890235 = true := by decide +kernel
  have w21 : testBlock 22 23 1008838 770247 833921 699541 4 213200716355 = true := by decide +kernel
  have w22 : testBlock 23 24 833921 699541 700397 684782 4 208514414057 = true := by decide +kernel
  have w23 : testBlock 24 25 700397 684782 541474 630682 4 204124145231 = true := by decide +kernel
  have w24 : testBlock 25 26 541474 630682 597516 563974 4 200000000000 = true := by decide +kernel
  have w25 : testBlock 26 27 597516 563974 665507 511658 4 196116135138 = true := by decide +kernel
  have w26 : testBlock 27 28 665507 511658 809505 553907 4 192450089729 = true := by decide +kernel
  have w27 : testBlock 28 29 809505 553907 894350 721441 4 188982236504 = true := by decide +kernel
  have w28 : testBlock 29 30 894350 721441 1061111 904505 4 185695338177 = true := by decide +kernel
  have w29 : testBlock 30 31 1061111 904505 958866 733147 4 182574185835 = true := by decide +kernel
  have w30 : testBlock 31 32 958866 733147 779291 585441 4 179605302026 = true := by decide +kernel
  have w31 : testBlock 32 33 779291 585441 954213 742309 5 176776695296 = true := by decide +kernel
  have w32 : testBlock 33 34 954213 742309 782577 586045 5 174077655955 = true := by decide +kernel
  have w33 : testBlock 34 35 782577 586045 616848 425780 5 171498585142 = true := by decide +kernel
  have w34 : testBlock 35 36 616848 425780 459971 335261 5 169030850945 = true := by decide +kernel
  have w35 : testBlock 36 37 459971 335261 294101 191136 5 166666666666 = true := by decide +kernel
  have w36 : testBlock 37 38 294101 191136 355858 330287 5 164398987305 = true := by decide +kernel
  have w37 : testBlock 38 39 355858 330287 515416 442669 5 162221421130 = true := by decide +kernel
  have w38 : testBlock 39 40 515416 442669 660268 520335 5 160128153805 = true := by decide +kernel
  have w39 : testBlock 40 41 660268 520335 624380 581201 5 158113883008 = true := by decide +kernel
  have w40 : testBlock 41 42 624380 581201 468348 458504 5 156173761888 = true := by decide +kernel
  have w41 : testBlock 42 43 468348 458504 421155 506060 5 154303349962 = true := by decide +kernel
  have w42 : testBlock 43 44 421155 506060 269336 391282 5 152498570332 = true := by decide +kernel
  have w43 : testBlock 44 45 269336 391282 351910 531999 5 150755672288 = true := by decide +kernel
  have w44 : testBlock 45 46 351910 531999 378894 468227 5 149071198499 = true := by decide +kernel
  have w45 : testBlock 46 47 378894 468227 489357 614937 5 147441956154 = true := by decide +kernel
  have w46 : testBlock 47 48 489357 614937 467890 513210 5 145864991497 = true := by decide +kernel
  have w47 : testBlock 48 49 467890 513210 555178 651220 5 144337567297 = true := by decide +kernel
  exact (join (join (join (join (join (block w0) (join (block w1) (block w2))) (join (block w3) (join (block w4) (block w5)))) (join (join (block w6) (join (block w7) (block w8))) (join (block w9) (join (block w10) (block w11))))) (join (join (join (block w12) (join (block w13) (block w14))) (join (block w15) (join (block w16) (block w17)))) (join (join (block w18) (join (block w19) (block w20))) (join (block w21) (join (block w22) (block w23)))))) (join (join (join (join (block w24) (join (block w25) (block w26))) (join (block w27) (join (block w28) (block w29)))) (join (join (block w30) (join (block w31) (block w32))) (join (block w33) (join (block w34) (block w35))))) (join (join (join (block w36) (join (block w37) (block w38))) (join (block w39) (join (block w40) (block w41)))) (join (join (block w42) (join (block w43) (block w44))) (join (block w45) (join (block w46) (block w47)))))))
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 14000 in
lemma group48 : Segment 49 97 555178 651220 1016283 1131175 := by
  have w48 : testBlock 49 50 555178 651220 678891 793359 5 142857142857 = true := by decide +kernel
  have w49 : testBlock 50 51 678891 793359 544339 658728 5 141421356237 = true := by decide +kernel
  have w50 : testBlock 51 52 544339 658728 473042 530447 5 140028008402 = true := by decide +kernel
  have w51 : testBlock 52 53 473042 530447 344414 395784 5 138675049056 = true := by decide +kernel
  have w52 : testBlock 53 54 344414 395784 295857 281298 5 137360563948 = true := by decide +kernel
  have w53 : testBlock 54 55 295857 281298 208564 149458 5 136082763487 = true := by decide +kernel
  have w54 : testBlock 55 56 208564 149458 89947 90677 5 134839972492 = true := by decide +kernel
  have w55 : testBlock 56 57 89947 90677 211039 155922 5 133630620956 = true := by decide +kernel
  have w56 : testBlock 57 58 211039 155922 320726 288321 5 132453235706 = true := by decide +kernel
  have w57 : testBlock 58 59 320726 288321 381878 270048 5 131306432859 = true := by decide +kernel
  have w58 : testBlock 59 60 381878 270048 459222 271619 5 130188910980 = true := by decide +kernel
  have w59 : testBlock 60 61 459222 271619 350213 223581 5 129099444873 = true := by decide +kernel
  have w60 : testBlock 61 62 350213 223581 446691 351063 5 128036879932 = true := by decide +kernel
  have w61 : testBlock 62 63 446691 351063 440607 420259 5 127000127000 = true := by decide +kernel
  have w62 : testBlock 63 64 440607 420259 329062 363975 5 125988157669 = true := by decide +kernel
  have w63 : testBlock 64 65 329062 363975 350687 309583 6 125000000000 = true := by decide +kernel
  have w64 : testBlock 65 66 350687 309583 406536 290190 6 124034734589 = true := by decide +kernel
  have w65 : testBlock 66 67 406536 290190 382471 341207 6 123091490979 = true := by decide +kernel
  have w66 : testBlock 67 68 382471 341207 504468 443978 6 122169444356 = true := by decide +kernel
  have w67 : testBlock 68 69 504468 443978 469888 483842 6 121267812518 = true := by decide +kernel
  have w68 : testBlock 69 70 469888 483842 478359 560894 6 120385853085 = true := by decide +kernel
  have w69 : testBlock 70 71 478359 560894 519631 659937 6 119522860933 = true := by decide +kernel
  have w70 : testBlock 71 72 519631 659937 440519 647436 6 118678165819 = true := by decide +kernel
  have w71 : testBlock 72 73 440519 647436 425595 703642 6 117851130197 = true := by decide +kernel
  have w72 : testBlock 73 74 425595 703642 514377 820256 6 117041147196 = true := by decide +kernel
  have w73 : testBlock 74 75 514377 820256 623329 884988 6 116247638743 = true := by decide +kernel
  have w74 : testBlock 75 76 623329 884988 569866 781798 6 115470053837 = true := by decide +kernel
  have w75 : testBlock 76 77 569866 781798 552449 701413 6 114707866935 = true := by decide +kernel
  have w76 : testBlock 77 78 552449 701413 656982 812763 6 113960576459 = true := by decide +kernel
  have w77 : testBlock 78 79 656982 812763 611708 715379 6 113227703414 = true := by decide +kernel
  have w78 : testBlock 79 80 611708 715379 646443 806103 6 112508790092 = true := by decide +kernel
  have w79 : testBlock 80 81 646443 806103 754546 910497 6 111803398874 = true := by decide +kernel
  have w80 : testBlock 81 82 754546 910497 763427 852985 6 111111111111 = true := by decide +kernel
  have w81 : testBlock 82 83 763427 852985 764967 918764 6 110431526074 = true := by decide +kernel
  have w82 : testBlock 83 84 764967 918764 872797 994286 6 109764259989 = true := by decide +kernel
  have w83 : testBlock 84 85 872797 994286 975666 1099017 6 109108945117 = true := by decide +kernel
  have w84 : testBlock 85 86 975666 1099017 874666 993949 6 108465228909 = true := by decide +kernel
  have w85 : testBlock 86 87 874666 993949 881735 1062567 6 107832773203 = true := by decide +kernel
  have w86 : testBlock 87 88 881735 1062567 983837 1126318 6 107211253483 = true := by decide +kernel
  have w87 : testBlock 88 89 983837 1126318 1074677 1167440 6 106600358177 = true := by decide +kernel
  have w88 : testBlock 89 90 1074677 1167440 1143989 1270553 6 105999788000 = true := by decide +kernel
  have w89 : testBlock 90 91 1143989 1270553 1040916 1174012 6 105409255338 = true := by decide +kernel
  have w90 : testBlock 91 92 1040916 1174012 938145 1102697 6 104828483672 = true := by decide +kernel
  have w91 : testBlock 92 93 938145 1102697 1009431 1116091 6 104257207028 = true := by decide +kernel
  have w92 : testBlock 93 94 1009431 1116091 933308 1095468 6 103695169473 = true := by decide +kernel
  have w93 : testBlock 94 95 933308 1095468 830890 1019498 6 103142124625 = true := by decide +kernel
  have w94 : testBlock 95 96 830890 1019498 933247 1098467 6 102597835208 = true := by decide +kernel
  have w95 : testBlock 96 97 933247 1098467 1016283 1131175 6 102062072615 = true := by decide +kernel
  exact (join (join (join (join (join (block w48) (join (block w49) (block w50))) (join (block w51) (join (block w52) (block w53)))) (join (join (block w54) (join (block w55) (block w56))) (join (block w57) (join (block w58) (block w59))))) (join (join (join (block w60) (join (block w61) (block w62))) (join (block w63) (join (block w64) (block w65)))) (join (join (block w66) (join (block w67) (block w68))) (join (block w69) (join (block w70) (block w71)))))) (join (join (join (join (block w72) (join (block w73) (block w74))) (join (block w75) (join (block w76) (block w77)))) (join (join (block w78) (join (block w79) (block w80))) (join (block w81) (join (block w82) (block w83))))) (join (join (join (block w84) (join (block w85) (block w86))) (join (block w87) (join (block w88) (block w89)))) (join (join (block w90) (join (block w91) (block w92))) (join (block w93) (join (block w94) (block w95)))))))
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 14000 in
lemma group96 : Segment 97 230 1016283 1131175 1397798 1220065 := by
  have w96 : testBlock 97 98 1016283 1131175 1108488 1230844 6 101534616513 = true := by decide +kernel
  have w97 : testBlock 98 99 1108488 1230844 1161512 1223632 6 101015254455 = true := by decide +kernel
  have w98 : testBlock 99 100 1161512 1223632 1078426 1189257 6 100503781525 = true := by decide +kernel
  have w99 : testBlock 100 102 1078426 1189257 1105688 1312465 6 100000000000 = true := by decide +kernel
  have w100 : testBlock 102 104 1105688 1312465 1113096 1329325 6 99014754297 = true := by decide +kernel
  have w101 : testBlock 104 106 1113096 1329325 1033690 1369381 6 98058067569 = true := by decide +kernel
  have w102 : testBlock 106 108 1033690 1369381 1038543 1391351 6 97128586235 = true := by decide +kernel
  have w103 : testBlock 108 110 1038543 1391351 1048610 1459388 6 96225044864 = true := by decide +kernel
  have w104 : testBlock 110 112 1048610 1459388 1178157 1636910 6 95346258924 = true := by decide +kernel
  have w105 : testBlock 112 114 1178157 1636910 1046686 1477499 6 94491118252 = true := by decide +kernel
  have w106 : testBlock 114 116 1046686 1477499 1163860 1568639 6 93658581158 = true := by decide +kernel
  have w107 : testBlock 116 118 1163860 1568639 1115989 1452683 6 92847669088 = true := by decide +kernel
  have w108 : testBlock 118 120 1115989 1452683 1069975 1433442 6 92057461789 = true := by decide +kernel
  have w109 : testBlock 120 122 1069975 1433442 1203595 1603202 6 91287092917 = true := by decide +kernel
  have w110 : testBlock 122 124 1203595 1603202 1202785 1601810 6 90535746042 = true := by decide +kernel
  have w111 : testBlock 124 126 1202785 1601810 1210873 1590808 6 89802651013 = true := by decide +kernel
  have w112 : testBlock 126 128 1210873 1590808 1183789 1581075 6 89087080637 = true := by decide +kernel
  have w113 : testBlock 128 131 1183789 1581075 962632 1405803 7 88388347648 = true := by decide +kernel
  have w114 : testBlock 131 134 962632 1405803 1058164 1425611 7 87370405666 = true := by decide +kernel
  have w115 : testBlock 134 137 1058164 1425611 1099256 1382348 7 86386842558 = true := by decide +kernel
  have w116 : testBlock 137 140 1099256 1382348 1053930 1280425 7 85435765771 = true := by decide +kernel
  have w117 : testBlock 140 143 1053930 1280425 1128315 1328740 7 84515425472 = true := by decide +kernel
  have w118 : testBlock 143 146 1128315 1328740 1177781 1351355 7 83624201000 = true := by decide +kernel
  have w119 : testBlock 146 149 1177781 1351355 1287167 1347343 7 82760588860 = true := by decide +kernel
  have w120 : testBlock 149 152 1287167 1347343 1214315 1309343 7 81923192051 = true := by decide +kernel
  have w121 : testBlock 152 155 1214315 1309343 1090147 1159134 7 81110710565 = true := by decide +kernel
  have w122 : testBlock 155 158 1090147 1159134 942670 1072713 7 80321932890 = true := by decide +kernel
  have w123 : testBlock 158 161 942670 1072713 969777 1017428 7 79555728417 = true := by decide +kernel
  have w124 : testBlock 161 164 969777 1017428 826816 852294 7 78811040623 = true := by decide +kernel
  have w125 : testBlock 164 167 826816 852294 868872 885656 7 78086880944 = true := by decide +kernel
  have w126 : testBlock 167 170 868872 885656 989569 869551 7 77382323253 = true := by decide +kernel
  have w127 : testBlock 170 173 989569 869551 1111108 1000218 7 76696498884 = true := by decide +kernel
  have w128 : testBlock 173 176 1111108 1000218 1032921 944041 7 76028592126 = true := by decide +kernel
  have w129 : testBlock 176 179 1032921 944041 1043770 843436 7 75377836144 = true := by decide +kernel
  have w130 : testBlock 179 182 1043770 843436 933044 784032 7 74743509275 = true := by decide +kernel
  have w131 : testBlock 182 185 933044 784032 967073 821918 7 74124931666 = true := by decide +kernel
  have w132 : testBlock 185 188 967073 821918 1115549 1003604 7 73521462209 = true := by decide +kernel
  have w133 : testBlock 188 191 1115549 1003604 1096217 1028331 7 72932495748 = true := by decide +kernel
  have w134 : testBlock 191 194 1096217 1028331 1007937 898006 7 72357460529 = true := by decide +kernel
  have w135 : testBlock 194 198 1007937 898006 1026849 825810 7 71795815861 = true := by decide +kernel
  have w136 : testBlock 198 202 1026849 825810 1144024 909874 7 71066905451 = true := by decide +kernel
  have w137 : testBlock 202 206 1144024 909874 1156105 975279 7 70359754473 = true := by decide +kernel
  have w138 : testBlock 206 210 1156105 975279 1199663 989225 7 69673301429 = true := by decide +kernel
  have w139 : testBlock 210 214 1199663 989225 1334508 1222371 7 69006555934 = true := by decide +kernel
  have w140 : testBlock 214 218 1334508 1222371 1432633 1314624 7 68358592702 = true := by decide +kernel
  have w141 : testBlock 218 222 1432633 1314624 1536104 1324083 7 67728546147 = true := by decide +kernel
  have w142 : testBlock 222 226 1536104 1324083 1389259 1197183 7 67115605521 = true := by decide +kernel
  have w143 : testBlock 226 230 1389259 1197183 1397798 1220065 7 66519010523 = true := by decide +kernel
  exact (join (join (join (join (join (block w96) (join (block w97) (block w98))) (join (block w99) (join (block w100) (block w101)))) (join (join (block w102) (join (block w103) (block w104))) (join (block w105) (join (block w106) (block w107))))) (join (join (join (block w108) (join (block w109) (block w110))) (join (block w111) (join (block w112) (block w113)))) (join (join (block w114) (join (block w115) (block w116))) (join (block w117) (join (block w118) (block w119)))))) (join (join (join (join (block w120) (join (block w121) (block w122))) (join (block w123) (join (block w124) (block w125)))) (join (join (block w126) (join (block w127) (block w128))) (join (block w129) (join (block w130) (block w131))))) (join (join (join (block w132) (join (block w133) (block w134))) (join (block w135) (join (block w136) (block w137)))) (join (join (block w138) (join (block w139) (block w140))) (join (block w141) (join (block w142) (block w143)))))))
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 14000 in
lemma group144 : Segment 230 516 1397798 1220065 1154298 756790 := by
  have w144 : testBlock 230 234 1397798 1220065 1506688 1336696 7 65938047339 = true := by decide +kernel
  have w145 : testBlock 234 238 1506688 1336696 1396717 1280164 7 65372045046 = true := by decide +kernel
  have w146 : testBlock 238 242 1396717 1280164 1530254 1429958 7 64820372355 = true := by decide +kernel
  have w147 : testBlock 242 246 1530254 1429958 1503878 1288385 7 64282434653 = true := by decide +kernel
  have w148 : testBlock 246 250 1503878 1288385 1655296 1374930 7 63757671306 = true := by decide +kernel
  have w149 : testBlock 250 254 1655296 1374930 1745091 1412820 7 63245553203 = true := by decide +kernel
  have w150 : testBlock 254 258 1745091 1412820 1588704 1334630 7 62745580513 = true := by decide +kernel
  have w151 : testBlock 258 263 1588704 1334630 1547353 1273766 8 62257280636 = true := by decide +kernel
  have w152 : testBlock 263 268 1547353 1273766 1573895 1280760 8 61662641597 = true := by decide +kernel
  have w153 : testBlock 268 273 1573895 1280760 1429964 1147694 8 61084722178 = true := by decide +kernel
  have w154 : testBlock 273 278 1429964 1147694 1428643 1207516 8 60522753266 = true := by decide +kernel
  have w155 : testBlock 278 283 1428643 1207516 1336930 1155340 8 59976014390 = true := by decide +kernel
  have w156 : testBlock 283 288 1336930 1155340 1540497 1272447 8 59443829827 = true := by decide +kernel
  have w157 : testBlock 288 293 1540497 1272447 1490802 1173967 8 58925565098 = true := by decide +kernel
  have w158 : testBlock 293 298 1490802 1173967 1338296 1065043 8 58420623783 = true := by decide +kernel
  have w159 : testBlock 298 303 1338296 1065043 1439576 1187035 8 57928444636 = true := by decide +kernel
  have w160 : testBlock 303 308 1439576 1187035 1512617 1262624 8 57448498962 = true := by decide +kernel
  have w161 : testBlock 308 313 1512617 1262624 1509165 1260161 8 56980288229 = true := by decide +kernel
  have w162 : testBlock 313 318 1509165 1260161 1571746 1360364 8 56523341894 = true := by decide +kernel
  have w163 : testBlock 318 323 1571746 1360364 1423293 1235569 8 56077215409 = true := by decide +kernel
  have w164 : testBlock 323 329 1423293 1235569 1426454 1209788 8 55641488407 = true := by decide +kernel
  have w165 : testBlock 329 335 1426454 1209788 1510129 1267187 8 55131784641 = true := by decide +kernel
  have w166 : testBlock 335 341 1510129 1267187 1386791 1125247 8 54635836470 = true := by decide +kernel
  have w167 : testBlock 341 347 1386791 1125247 1429403 1112099 8 54153036107 = true := by decide +kernel
  have w168 : testBlock 347 353 1429403 1112099 1350755 1062769 8 53682812709 = true := by decide +kernel
  have w169 : testBlock 353 359 1350755 1062769 1389037 1166544 8 53224629541 = true := by decide +kernel
  have w170 : testBlock 359 365 1389037 1166544 1538039 1345802 8 52777981396 = true := by decide +kernel
  have w171 : testBlock 365 371 1538039 1345802 1531070 1341627 8 52342392259 = true := by decide +kernel
  have w172 : testBlock 371 377 1531070 1341627 1648437 1463101 8 51917413165 = true := by decide +kernel
  have w173 : testBlock 377 383 1648437 1463101 1623565 1435147 8 51502620262 = true := by decide +kernel
  have w174 : testBlock 383 389 1623565 1435147 1545510 1394169 8 51097613030 = true := by decide +kernel
  have w175 : testBlock 389 396 1545510 1394169 1531570 1338928 8 50702012656 = true := by decide +kernel
  have w176 : testBlock 396 403 1531570 1338928 1441832 1229325 8 50251890762 = true := by decide +kernel
  have w177 : testBlock 403 410 1441832 1229325 1362029 1191335 8 49813548138 = true := by decide +kernel
  have w178 : testBlock 410 417 1362029 1191335 1362330 1154916 8 49386479832 = true := by decide +kernel
  have w179 : testBlock 417 424 1362330 1154916 1205177 1000308 8 48970210687 = true := by decide +kernel
  have w180 : testBlock 424 431 1205177 1000308 1205944 1037891 8 48564293117 = true := by decide +kernel
  have w181 : testBlock 431 438 1205944 1037891 1171889 974023 8 48168305085 = true := by decide +kernel
  have w182 : testBlock 438 445 1171889 974023 1149988 929233 8 47781848256 = true := by decide +kernel
  have w183 : testBlock 445 452 1149988 929233 1335281 1150776 8 47404546313 = true := by decide +kernel
  have w184 : testBlock 452 460 1335281 1150776 1280731 1154978 8 47036043419 = true := by decide +kernel
  have w185 : testBlock 460 468 1280731 1154978 1378557 1176483 8 46625240412 = true := by decide +kernel
  have w186 : testBlock 468 476 1378557 1176483 1366256 1181522 8 46225016352 = true := by decide +kernel
  have w187 : testBlock 476 484 1366256 1181522 1397345 1110583 8 45834924851 = true := by decide +kernel
  have w188 : testBlock 484 492 1397345 1110583 1215223 1017295 8 45454545454 = true := by decide +kernel
  have w189 : testBlock 492 500 1215223 1017295 1146035 856485 8 45083481733 = true := by decide +kernel
  have w190 : testBlock 500 508 1146035 856485 1089196 706146 8 44721359549 = true := by decide +kernel
  have w191 : testBlock 508 516 1089196 706146 1154298 756790 8 44367825470 = true := by decide +kernel
  exact (join (join (join (join (join (block w144) (join (block w145) (block w146))) (join (block w147) (join (block w148) (block w149)))) (join (join (block w150) (join (block w151) (block w152))) (join (block w153) (join (block w154) (block w155))))) (join (join (join (block w156) (join (block w157) (block w158))) (join (block w159) (join (block w160) (block w161)))) (join (join (block w162) (join (block w163) (block w164))) (join (block w165) (join (block w166) (block w167)))))) (join (join (join (join (block w168) (join (block w169) (block w170))) (join (block w171) (join (block w172) (block w173)))) (join (join (block w174) (join (block w175) (block w176))) (join (block w177) (join (block w178) (block w179))))) (join (join (join (block w180) (join (block w181) (block w182))) (join (block w183) (join (block w184) (block w185)))) (join (join (block w186) (join (block w187) (block w188))) (join (block w189) (join (block w190) (block w191)))))))
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 14000 in
lemma group192 : Segment 516 1122 1154298 756790 1091214 815994 := by
  have w192 : testBlock 516 525 1154298 756790 1203392 874189 9 44022545316 = true := by decide +kernel
  have w193 : testBlock 525 534 1203392 874189 1171450 895101 9 43643578047 = true := by decide +kernel
  have w194 : testBlock 534 543 1171450 895101 1167172 914433 9 43274232240 = true := by decide +kernel
  have w195 : testBlock 543 552 1167172 914433 1243073 945802 9 42914107542 = true := by decide +kernel
  have w196 : testBlock 552 561 1243073 945802 1233874 899608 9 42562826537 = true := by decide +kernel
  have w197 : testBlock 561 570 1233874 899608 1230554 975338 9 42220033092 = true := by decide +kernel
  have w198 : testBlock 570 579 1230554 975338 1282717 986932 9 41885390829 = true := by decide +kernel
  have w199 : testBlock 579 589 1282717 986932 1179632 910377 9 41558581746 = true := by decide +kernel
  have w200 : testBlock 589 599 1179632 910377 1244600 936847 9 41204282171 = true := by decide +kernel
  have w201 : testBlock 599 609 1244600 936847 1359457 936055 9 40858892322 = true := by decide +kernel
  have w202 : testBlock 609 619 1359457 936055 1185578 797254 9 40522044923 = true := by decide +kernel
  have w203 : testBlock 619 629 1185578 797254 1218600 845372 9 40193393552 = true := by decide +kernel
  have w204 : testBlock 629 639 1218600 845372 1345128 958928 9 39872611141 = true := by decide +kernel
  have w205 : testBlock 639 649 1345128 958928 1367485 1047755 9 39559388606 = true := by decide +kernel
  have w206 : testBlock 649 660 1367485 1047755 1319536 979764 9 39253433598 = true := by decide +kernel
  have w207 : testBlock 660 671 1319536 979764 1142776 871289 9 38924947208 = true := by decide +kernel
  have w208 : testBlock 671 682 1142776 871289 1055957 876374 9 38604571824 = true := by decide +kernel
  have w209 : testBlock 682 693 1055957 876374 923531 702095 9 38291979053 = true := by decide +kernel
  have w210 : testBlock 693 704 923531 702095 974103 791474 9 37986858819 = true := by decide +kernel
  have w211 : testBlock 704 716 974103 791474 972576 802058 9 37688918072 = true := by decide +kernel
  have w212 : testBlock 716 728 972576 802058 1127569 918947 9 37371754637 = true := by decide +kernel
  have w213 : testBlock 728 740 1127569 918947 1135496 860733 9 37062465833 = true := by decide +kernel
  have w214 : testBlock 740 752 1135496 860733 1170834 842880 9 36760731104 = true := by decide +kernel
  have w215 : testBlock 752 764 1170834 842880 1092137 767685 9 36466247874 = true := by decide +kernel
  have w216 : testBlock 764 776 1092137 767685 1109748 762528 9 36178730264 = true := by decide +kernel
  have w217 : testBlock 776 789 1109748 762528 973650 668980 9 35897907930 = true := by decide +kernel
  have w218 : testBlock 789 802 973650 668980 1015454 679742 9 35600942725 = true := by decide +kernel
  have w219 : testBlock 802 815 1015454 679742 908452 688001 9 35311227577 = true := by decide +kernel
  have w220 : testBlock 815 828 908452 688001 957355 732181 9 35028472205 = true := by decide +kernel
  have w221 : testBlock 828 841 957355 732181 934652 734331 9 34752402342 = true := by decide +kernel
  have w222 : testBlock 841 855 934652 734331 848272 658474 9 34482758620 = true := by decide +kernel
  have w223 : testBlock 855 869 848272 658474 931914 734977 9 34199278402 = true := by decide +kernel
  have w224 : testBlock 869 883 931914 734977 866285 660132 9 33922676577 = true := by decide +kernel
  have w225 : testBlock 883 897 866285 660132 1020019 768119 9 33652679406 = true := by decide +kernel
  have w226 : testBlock 897 912 1020019 768119 1059881 768969 9 33389028164 = true := by decide +kernel
  have w227 : testBlock 912 927 1059881 768969 934243 745612 9 33113308926 = true := by decide +kernel
  have w228 : testBlock 927 942 934243 745612 1127786 848625 9 32844309272 = true := by decide +kernel
  have w229 : testBlock 942 957 1127786 848625 1048132 785426 9 32581760622 = true := by decide +kernel
  have w230 : testBlock 957 972 1048132 785426 879322 625393 9 32325409191 = true := by decide +kernel
  have w231 : testBlock 972 988 879322 625393 1012808 754847 9 32075014954 = true := by decide +kernel
  have w232 : testBlock 988 1004 1012808 754847 857107 636531 9 31814238148 = true := by decide +kernel
  have w233 : testBlock 1004 1020 857107 636531 652778 483394 9 31559720154 = true := by decide +kernel
  have w234 : testBlock 1020 1036 652778 483394 702984 469894 9 31311214554 = true := by decide +kernel
  have w235 : testBlock 1036 1053 702984 469894 713016 490978 10 31068488300 = true := by decide +kernel
  have w236 : testBlock 1053 1070 713016 490978 836184 623252 10 30816677568 = true := by decide +kernel
  have w237 : testBlock 1070 1087 836184 623252 1039694 772654 10 30570892025 = true := by decide +kernel
  have w238 : testBlock 1087 1104 1039694 772654 1123849 806360 10 30330895164 = true := by decide +kernel
  have w239 : testBlock 1104 1122 1123849 806360 1091214 815994 10 30096463271 = true := by decide +kernel
  exact (join (join (join (join (join (block w192) (join (block w193) (block w194))) (join (block w195) (join (block w196) (block w197)))) (join (join (block w198) (join (block w199) (block w200))) (join (block w201) (join (block w202) (block w203))))) (join (join (join (block w204) (join (block w205) (block w206))) (join (block w207) (join (block w208) (block w209)))) (join (join (block w210) (join (block w211) (block w212))) (join (block w213) (join (block w214) (block w215)))))) (join (join (join (join (block w216) (join (block w217) (block w218))) (join (block w219) (join (block w220) (block w221)))) (join (join (block w222) (join (block w223) (block w224))) (join (block w225) (join (block w226) (block w227))))) (join (join (join (block w228) (join (block w229) (block w230))) (join (block w231) (join (block w232) (block w233)))) (join (join (block w234) (join (block w235) (block w236))) (join (block w237) (join (block w238) (block w239)))))))
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 14000 in
lemma group240 : Segment 1122 2398 1091214 815994 866009 1009496 := by
  have w240 : testBlock 1122 1140 1091214 815994 1128242 895153 10 29854071701 = true := by decide +kernel
  have w241 : testBlock 1140 1158 1128242 895153 1142600 854899 10 29617443887 = true := by decide +kernel
  have w242 : testBlock 1158 1177 1142600 854899 1163213 959666 10 29386354969 = true := by decide +kernel
  have w243 : testBlock 1177 1196 1163213 959666 1058350 890113 10 29148201866 = true := by decide +kernel
  have w244 : testBlock 1196 1215 1058350 890113 945723 756662 10 28915746598 = true := by decide +kernel
  have w245 : testBlock 1215 1234 945723 756662 900679 762992 10 28688765527 = true := by decide +kernel
  have w246 : testBlock 1234 1254 900679 762992 831172 716393 10 28467047115 = true := by decide +kernel
  have w247 : testBlock 1254 1274 831172 716393 804808 642842 10 28239124736 = true := by decide +kernel
  have w248 : testBlock 1274 1294 804808 642842 874645 747577 10 28016590734 = true := by decide +kernel
  have w249 : testBlock 1294 1315 874645 747577 808928 690868 10 27799236087 = true := by decide +kernel
  have w250 : testBlock 1315 1336 808928 690868 823038 715968 10 27576371656 = true := by decide +kernel
  have w251 : testBlock 1336 1357 823038 715968 1030382 932656 10 27358782758 = true := by decide +kernel
  have w252 : testBlock 1357 1379 1030382 932656 1061359 1033124 10 27146264489 = true := by decide +kernel
  have w253 : testBlock 1379 1401 1061359 1033124 1099128 1019763 10 26928853702 = true := by decide +kernel
  have w254 : testBlock 1401 1423 1099128 1019763 1131898 1048624 10 26716584257 = true := by decide +kernel
  have w255 : testBlock 1423 1446 1131898 1048624 1002720 896208 10 26509256660 = true := by decide +kernel
  have w256 : testBlock 1446 1469 1002720 896208 1053628 949024 10 26297584151 = true := by decide +kernel
  have w257 : testBlock 1469 1492 1053628 949024 835189 798929 10 26090902514 = true := by decide +kernel
  have w258 : testBlock 1492 1516 835189 798929 766771 693290 10 25889018653 = true := by decide +kernel
  have w259 : testBlock 1516 1540 766771 693290 691925 582277 10 25683274846 = true := by decide +kernel
  have w260 : testBlock 1540 1565 691925 582277 773262 699008 10 25482359571 = true := by decide +kernel
  have w261 : testBlock 1565 1590 773262 699008 734746 655012 10 25278006958 = true := by decide +kernel
  have w262 : testBlock 1590 1615 734746 655012 761569 727106 10 25078493128 = true := by decide +kernel
  have w263 : testBlock 1615 1641 761569 727106 691226 706295 10 24883630089 = true := by decide +kernel
  have w264 : testBlock 1641 1667 691226 706295 668554 663644 10 24685714930 = true := by decide +kernel
  have w265 : testBlock 1667 1694 668554 663644 707958 735300 10 24492448305 = true := by decide +kernel
  have w266 : testBlock 1694 1721 707958 735300 772946 772460 10 24296476537 = true := by decide +kernel
  have w267 : testBlock 1721 1748 772946 772460 698175 708701 10 24105134820 = true := by decide +kernel
  have w268 : testBlock 1748 1776 698175 708701 716042 685429 10 23918243661 = true := by decide +kernel
  have w269 : testBlock 1776 1804 716042 685429 804409 662936 10 23728949893 = true := by decide +kernel
  have w270 : testBlock 1804 1833 804409 662936 728827 600561 10 23544080467 = true := by decide +kernel
  have w271 : testBlock 1833 1862 728827 600561 711052 640049 10 23357091793 = true := by decide +kernel
  have w272 : testBlock 1862 1892 711052 640049 590380 501822 10 23174488732 = true := by decide +kernel
  have w273 : testBlock 1892 1922 590380 501822 783132 742955 10 22990024493 = true := by decide +kernel
  have w274 : testBlock 1922 1953 783132 742955 828603 796525 10 22809896167 = true := by decide +kernel
  have w275 : testBlock 1953 1984 828603 796525 728086 688610 10 22628141110 = true := by decide +kernel
  have w276 : testBlock 1984 2016 728086 688610 792783 915141 10 22450662753 = true := by decide +kernel
  have w277 : testBlock 2016 2048 792783 915141 844700 1029128 10 22271770159 = true := by decide +kernel
  have w278 : testBlock 2048 2081 844700 1029128 725831 928241 11 22097086912 = true := by decide +kernel
  have w279 : testBlock 2081 2114 725831 928241 793793 1038950 11 21921181601 = true := by decide +kernel
  have w280 : testBlock 2114 2148 793793 1038950 844100 1058599 11 21749411414 = true := by decide +kernel
  have w281 : testBlock 2148 2182 844100 1058599 881363 1027838 11 21576592600 = true := by decide +kernel
  have w282 : testBlock 2182 2217 881363 1027838 980631 1032699 11 21407828990 = true := by decide +kernel
  have w283 : testBlock 2217 2252 980631 1032699 930979 960795 11 21238172967 = true := by decide +kernel
  have w284 : testBlock 2252 2288 930979 960795 970348 990706 11 21072487598 = true := by decide +kernel
  have w285 : testBlock 2288 2324 970348 990706 870364 951264 11 20906050250 = true := by decide +kernel
  have w286 : testBlock 2324 2361 870364 951264 910165 1010558 11 20743495341 = true := by decide +kernel
  have w287 : testBlock 2361 2398 910165 1010558 866009 1009496 11 20580314465 = true := by decide +kernel
  exact (join (join (join (join (join (block w240) (join (block w241) (block w242))) (join (block w243) (join (block w244) (block w245)))) (join (join (block w246) (join (block w247) (block w248))) (join (block w249) (join (block w250) (block w251))))) (join (join (join (block w252) (join (block w253) (block w254))) (join (block w255) (join (block w256) (block w257)))) (join (join (block w258) (join (block w259) (block w260))) (join (block w261) (join (block w262) (block w263)))))) (join (join (join (join (block w264) (join (block w265) (block w266))) (join (block w267) (join (block w268) (block w269)))) (join (join (block w270) (join (block w271) (block w272))) (join (block w273) (join (block w274) (block w275))))) (join (join (join (block w276) (join (block w277) (block w278))) (join (block w279) (join (block w280) (block w281)))) (join (join (block w282) (join (block w283) (block w284))) (join (block w285) (join (block w286) (block w287)))))))
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 14000 in
lemma group288 : Segment 2398 5080 866009 1009496 1027156 1339449 := by
  have w288 : testBlock 2398 2436 866009 1009496 832787 1022619 11 20420925015 = true := by decide +kernel
  have w289 : testBlock 2436 2475 832787 1022619 868294 1051049 11 20261022461 = true := by decide +kernel
  have w290 : testBlock 2475 2514 868294 1051049 792592 1000633 11 20100756305 = true := by decide +kernel
  have w291 : testBlock 2514 2554 792592 1000633 678427 893014 11 19944234107 = true := by decide +kernel
  have w292 : testBlock 2554 2594 678427 893014 725022 883244 11 19787437382 = true := by decide +kernel
  have w293 : testBlock 2594 2635 725022 883244 658226 812817 11 19634281539 = true := by decide +kernel
  have w294 : testBlock 2635 2677 658226 812817 750207 909336 11 19480930197 = true := by decide +kernel
  have w295 : testBlock 2677 2719 750207 909336 821588 954339 11 19327505895 = true := by decide +kernel
  have w296 : testBlock 2719 2762 821588 954339 886782 1063911 11 19177650348 = true := by decide +kernel
  have w297 : testBlock 2762 2806 886782 1063911 907124 1035713 11 19027781815 = true := by decide +kernel
  have w298 : testBlock 2806 2850 907124 1035713 1047673 1189415 11 18878008037 = true := by decide +kernel
  have w299 : testBlock 2850 2895 1047673 1189415 930038 1122855 11 18731716231 = true := by decide +kernel
  have w300 : testBlock 2895 2941 930038 1122855 1007522 1183394 11 18585562766 = true := by decide +kernel
  have w301 : testBlock 2941 2987 1007522 1183394 1026324 1207729 11 18439642112 = true := by decide +kernel
  have w302 : testBlock 2987 3034 1026324 1207729 983409 1212970 11 18297105352 = true := by decide +kernel
  have w303 : testBlock 3034 3082 983409 1212970 928863 1174225 11 18154831053 = true := by decide +kernel
  have w304 : testBlock 3082 3131 928863 1174225 873543 1125722 11 18012901858 = true := by decide +kernel
  have w305 : testBlock 3131 3180 873543 1125722 911709 1206550 11 17871395507 = true := by decide +kernel
  have w306 : testBlock 3180 3230 911709 1206550 1065282 1249363 11 17733172553 = true := by decide +kernel
  have w307 : testBlock 3230 3281 1065282 1249363 1068962 1272230 11 17595383576 = true := by decide +kernel
  have w308 : testBlock 3281 3333 1068962 1272230 1064455 1325310 11 17458096301 = true := by decide +kernel
  have w309 : testBlock 3333 3386 1064455 1325310 1161804 1417758 11 17321374166 = true := by decide +kernel
  have w310 : testBlock 3386 3439 1161804 1417758 1088600 1331575 11 17185276463 = true := by decide +kernel
  have w311 : testBlock 3439 3493 1088600 1331575 1116452 1394815 11 17052337204 = true := by decide +kernel
  have w312 : testBlock 3493 3548 1116452 1394815 1045551 1385361 11 16920013576 = true := by decide +kernel
  have w313 : testBlock 3548 3604 1045551 1385361 890894 1233450 11 16788356946 = true := by decide +kernel
  have w314 : testBlock 3604 3661 890894 1233450 836092 1259535 11 16657415116 = true := by decide +kernel
  have w315 : testBlock 3661 3719 836092 1259535 887668 1284155 11 16527232458 = true := by decide +kernel
  have w316 : testBlock 3719 3778 887668 1284155 856396 1298587 11 16397850054 = true := by decide +kernel
  have w317 : testBlock 3778 3838 856396 1298587 932737 1331694 11 16269305834 = true := by decide +kernel
  have w318 : testBlock 3838 3898 932737 1331694 986705 1378430 11 16141634707 = true := by decide +kernel
  have w319 : testBlock 3898 3959 986705 1378430 822188 1229081 11 16016922810 = true := by decide +kernel
  have w320 : testBlock 3959 4021 822188 1229081 898600 1251095 11 15893049979 = true := by decide +kernel
  have w321 : testBlock 4021 4084 898600 1251095 1078559 1401205 11 15770046120 = true := by decide +kernel
  have w322 : testBlock 4084 4148 1078559 1401205 1085747 1400034 11 15647938598 = true := by decide +kernel
  have w323 : testBlock 4148 4213 1085747 1400034 1141016 1404696 12 15526752351 = true := by decide +kernel
  have w324 : testBlock 4213 4279 1141016 1404696 1092148 1391921 12 15406510009 = true := by decide +kernel
  have w325 : testBlock 4279 4346 1092148 1391921 1050318 1334362 12 15287232008 = true := by decide +kernel
  have w326 : testBlock 4346 4414 1050318 1334362 941376 1260009 12 15168936699 = true := by decide +kernel
  have w327 : testBlock 4414 4483 941376 1260009 901005 1229510 12 15051640454 = true := by decide +kernel
  have w328 : testBlock 4483 4554 901005 1229510 852880 1188426 12 14935357775 = true := by decide +kernel
  have w329 : testBlock 4554 4626 852880 1188426 921654 1253284 12 14818474149 = true := by decide +kernel
  have w330 : testBlock 4626 4699 921654 1253284 1008529 1269362 12 14702703046 = true := by decide +kernel
  have w331 : testBlock 4699 4773 1008529 1269362 1036928 1248344 12 14588051152 = true := by decide +kernel
  have w332 : testBlock 4773 4848 1036928 1248344 978644 1268058 12 14474523737 = true := by decide +kernel
  have w333 : testBlock 4848 4924 978644 1268058 978134 1278035 12 14362124740 = true := by decide +kernel
  have w334 : testBlock 4924 5001 978134 1278035 979270 1265180 12 14250856858 = true := by decide +kernel
  have w335 : testBlock 5001 5080 979270 1265180 1027156 1339449 12 14140721622 = true := by decide +kernel
  exact (join (join (join (join (join (block w288) (join (block w289) (block w290))) (join (block w291) (join (block w292) (block w293)))) (join (join (block w294) (join (block w295) (block w296))) (join (block w297) (join (block w298) (block w299))))) (join (join (join (block w300) (join (block w301) (block w302))) (join (block w303) (join (block w304) (block w305)))) (join (join (block w306) (join (block w307) (block w308))) (join (block w309) (join (block w310) (block w311)))))) (join (join (join (join (block w312) (join (block w313) (block w314))) (join (block w315) (join (block w316) (block w317)))) (join (join (block w318) (join (block w319) (block w320))) (join (block w321) (join (block w322) (block w323))))) (join (join (join (block w324) (join (block w325) (block w326))) (join (block w327) (join (block w328) (block w329)))) (join (join (block w330) (join (block w331) (block w332))) (join (block w333) (join (block w334) (block w335)))))))
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 14000 in
lemma group336 : Segment 5080 10726 1027156 1339449 2434372 2545459 := by
  have w336 : testBlock 5080 5160 1027156 1339449 890358 1242922 12 14030338331 = true := by decide +kernel
  have w337 : testBlock 5160 5241 890358 1242922 781415 1297612 12 13921151159 = true := by decide +kernel
  have w338 : testBlock 5241 5323 781415 1297612 804911 1256702 12 13813156113 = true := by decide +kernel
  have w339 : testBlock 5323 5407 804911 1256702 803096 1135775 12 13706348400 = true := by decide +kernel
  have w340 : testBlock 5407 5492 803096 1135775 815465 1224094 12 13599464735 = true := by decide +kernel
  have w341 : testBlock 5492 5578 815465 1224094 852751 1269468 12 13493814503 = true := by decide +kernel
  have w342 : testBlock 5578 5666 852751 1269468 887692 1284998 12 13389388562 = true := by decide +kernel
  have w343 : testBlock 5666 5755 887692 1284998 1003742 1407526 12 13285004776 = true := by decide +kernel
  have w344 : testBlock 5755 5845 1003742 1407526 1058935 1441853 12 13181879461 = true := by decide +kernel
  have w345 : testBlock 5845 5937 1058935 1441853 1034155 1376276 12 13079999947 = true := by decide +kernel
  have w346 : testBlock 5937 6030 1034155 1376276 1245751 1641449 12 12978260155 = true := by decide +kernel
  have w347 : testBlock 6030 6125 1245751 1641449 1336348 1806233 12 12877790154 = true := by decide +kernel
  have w348 : testBlock 6125 6221 1336348 1806233 1368684 1770307 12 12777531299 = true := by decide +kernel
  have w349 : testBlock 6221 6319 1368684 1770307 1428286 1841053 12 12678559097 = true := by decide +kernel
  have w350 : testBlock 6319 6418 1428286 1841053 1431203 1813257 12 12579860417 = true := by decide +kernel
  have w351 : testBlock 6418 6519 1431203 1813257 1441649 1710407 12 12482458867 = true := by decide +kernel
  have w352 : testBlock 6519 6621 1441649 1710407 1548670 1802886 12 12385384951 = true := by decide +kernel
  have w353 : testBlock 6621 6725 1548670 1802886 1527691 1739320 12 12289612968 = true := by decide +kernel
  have w354 : testBlock 6725 6831 1527691 1739320 1657116 1813844 12 12194215216 = true := by decide +kernel
  have w355 : testBlock 6831 6938 1657116 1813844 1750874 1914661 12 12099233477 = true := by decide +kernel
  have w356 : testBlock 6938 7047 1750874 1914661 1817496 1935846 12 12005571878 = true := by decide +kernel
  have w357 : testBlock 7047 7158 1817496 1935846 1897184 2075631 12 11912361498 = true := by decide +kernel
  have w358 : testBlock 7158 7270 1897184 2075631 1855875 2031372 12 11819637383 = true := by decide +kernel
  have w359 : testBlock 7270 7384 1855875 2031372 1969030 2125006 12 11728238650 = true := by decide +kernel
  have w360 : testBlock 7384 7500 1969030 2125006 1956915 2126727 12 11637351602 = true := by decide +kernel
  have w361 : testBlock 7500 7618 1956915 2126727 2031418 2170923 12 11547005383 = true := by decide +kernel
  have w362 : testBlock 7618 7738 2031418 2170923 1956685 2043306 12 11457226948 = true := by decide +kernel
  have w363 : testBlock 7738 7859 1956685 2043306 1950537 2090444 12 11368041158 = true := by decide +kernel
  have w364 : testBlock 7859 7982 1950537 2090444 1892288 2052232 12 11280188461 = true := by decide +kernel
  have w365 : testBlock 7982 8107 1892288 2052232 1888508 2043965 12 11192939034 = true := by decide +kernel
  have w366 : testBlock 8107 8234 1888508 2043965 1869985 2005805 12 11106313123 = true := by decide +kernel
  have w367 : testBlock 8234 8363 1869985 2005805 1951935 2045324 13 11020329217 = true := by decide +kernel
  have w368 : testBlock 8363 8494 1951935 2045324 2107240 2194148 13 10935004135 = true := by decide +kernel
  have w369 : testBlock 8494 8627 2107240 2194148 2130623 2305608 13 10850353103 = true := by decide +kernel
  have w370 : testBlock 8627 8762 2130623 2305608 2148874 2341932 13 10766389836 = true := by decide +kernel
  have w371 : testBlock 8762 8899 2148874 2341932 2196165 2310387 13 10683126613 = true := by decide +kernel
  have w372 : testBlock 8899 9039 2196165 2310387 2124165 2296429 13 10600574354 = true := by decide +kernel
  have w373 : testBlock 9039 9181 2124165 2296429 2182590 2311219 13 10518160820 = true := by decide +kernel
  have w374 : testBlock 9181 9325 2182590 2311219 2067154 2193139 13 10436503096 = true := by decide +kernel
  have w375 : testBlock 9325 9471 2067154 2193139 2009800 2258597 13 10355607461 = true := by decide +kernel
  have w376 : testBlock 9471 9619 2009800 2258597 2016953 2171255 13 10275479134 = true := by decide +kernel
  have w377 : testBlock 9619 9770 2016953 2171255 2084784 2107188 13 10196122336 = true := by decide +kernel
  have w378 : testBlock 9770 9923 2084784 2107188 1971261 2050314 13 10117022553 = true := by decide +kernel
  have w379 : testBlock 9923 10079 1971261 2050314 2059619 2074448 13 10038723773 = true := by decide +kernel
  have w380 : testBlock 10079 10237 2059619 2074448 2140732 2196825 13 9960732507 = true := by decide +kernel
  have w381 : testBlock 10237 10397 2140732 2196825 2193934 2310266 13 9883565582 = true := by decide +kernel
  have w382 : testBlock 10397 10560 2193934 2310266 2439567 2515355 13 9807221362 = true := by decide +kernel
  have w383 : testBlock 10560 10726 2439567 2515355 2434372 2545459 13 9731236802 = true := by decide +kernel
  exact (join (join (join (join (join (block w336) (join (block w337) (block w338))) (join (block w339) (join (block w340) (block w341)))) (join (join (block w342) (join (block w343) (block w344))) (join (block w345) (join (block w346) (block w347))))) (join (join (join (block w348) (join (block w349) (block w350))) (join (block w351) (join (block w352) (block w353)))) (join (join (block w354) (join (block w355) (block w356))) (join (block w357) (join (block w358) (block w359)))))) (join (join (join (join (block w360) (join (block w361) (block w362))) (join (block w363) (join (block w364) (block w365)))) (join (join (block w366) (join (block w367) (block w368))) (join (block w369) (join (block w370) (block w371))))) (join (join (join (block w372) (join (block w373) (block w374))) (join (block w375) (join (block w376) (block w377)))) (join (join (block w378) (join (block w379) (block w380))) (join (block w381) (join (block w382) (block w383)))))))
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 14000 in
lemma group384 : Segment 10726 22071 2434372 2545459 2581894 2151575 := by
  have w384 : testBlock 10726 10894 2434372 2545459 2371077 2481583 13 9655640855 = true := by decide +kernel
  have w385 : testBlock 10894 11065 2371077 2481583 2283884 2325435 13 9580900160 = true := by decide +kernel
  have w386 : testBlock 11065 11238 2283884 2325435 2301386 2312513 13 9506579641 = true := by decide +kernel
  have w387 : testBlock 11238 11414 2301386 2312513 2398082 2360511 13 9433122756 = true := by decide +kernel
  have w388 : testBlock 11414 11593 2398082 2360511 2581318 2436146 13 9360112441 = true := by decide +kernel
  have w389 : testBlock 11593 11775 2581318 2436146 2521407 2437666 13 9287569615 = true := by decide +kernel
  have w390 : testBlock 11775 11959 2521407 2437666 2516704 2407831 13 9215513551 = true := by decide +kernel
  have w391 : testBlock 11959 12146 2516704 2407831 2581465 2460959 13 9144344246 = true := by decide +kernel
  have w392 : testBlock 12146 12336 2581465 2460959 2673198 2497862 13 9073677965 = true := by decide +kernel
  have w393 : testBlock 12336 12529 2673198 2497862 2596392 2421200 13 9003530075 = true := by decide +kernel
  have w394 : testBlock 12529 12725 2596392 2421200 2525376 2360493 13 8933914572 = true := by decide +kernel
  have w395 : testBlock 12725 12924 2525376 2360493 2404473 2285537 13 8864844143 = true := by decide +kernel
  have w396 : testBlock 12924 13126 2404473 2285537 2357880 2166068 13 8796330232 = true := by decide +kernel
  have w397 : testBlock 13126 13332 2357880 2166068 2369368 2204260 13 8728383105 = true := by decide +kernel
  have w398 : testBlock 13332 13541 2369368 2204260 2269345 2105312 13 8660687083 = true := by decide +kernel
  have w399 : testBlock 13541 13753 2269345 2105312 2295181 2178317 13 8593590025 = true := by decide +kernel
  have w400 : testBlock 13753 13968 2295181 2178317 2373912 2189870 13 8527098476 = true := by decide +kernel
  have w401 : testBlock 13968 14187 2373912 2189870 2302812 2010149 13 8461218042 = true := by decide +kernel
  have w402 : testBlock 14187 14409 2302812 2010149 2446183 2192088 13 8395657545 = true := by decide +kernel
  have w403 : testBlock 14409 14635 2446183 2192088 2417480 2106308 13 8330730386 = true := by decide +kernel
  have w404 : testBlock 14635 14864 2417480 2106308 2324378 2042248 13 8266156752 = true := by decide +kernel
  have w405 : testBlock 14864 15097 2324378 2042248 2192046 1935869 13 8202233936 = true := by decide +kernel
  have w406 : testBlock 15097 15333 2192046 1935869 2177476 1934205 13 8138693107 = true := by decide +kernel
  have w407 : testBlock 15333 15573 2177476 1934205 2089838 1968833 13 8075816311 = true := by decide +kernel
  have w408 : testBlock 15573 15817 2089838 1968833 2242189 2153907 13 8013345319 = true := by decide +kernel
  have w409 : testBlock 15817 16065 2242189 2153907 2231061 2109244 13 7951296395 = true := by decide +kernel
  have w410 : testBlock 16065 16317 2231061 2109244 2180785 2026921 13 7889684472 = true := by decide +kernel
  have w411 : testBlock 16317 16571 2180785 2026921 2344406 2181078 13 7828523205 = true := by decide +kernel
  have w412 : testBlock 16571 16827 2344406 2181078 2239443 2079830 14 7768293781 = true := by decide +kernel
  have w413 : testBlock 16827 17085 2239443 2079830 2465774 2147421 14 7708975272 = true := by decide +kernel
  have w414 : testBlock 17085 17345 2465774 2147421 2502947 2141545 14 7650547368 = true := by decide +kernel
  have w415 : testBlock 17345 17607 2502947 2141545 2514929 2153789 14 7592990349 = true := by decide +kernel
  have w416 : testBlock 17607 17871 2514929 2153789 2524036 2175935 14 7536285070 = true := by decide +kernel
  have w417 : testBlock 17871 18137 2524036 2175935 2509928 2173351 14 7480412936 = true := by decide +kernel
  have w418 : testBlock 18137 18405 2509928 2173351 2568284 2266962 14 7425355884 = true := by decide +kernel
  have w419 : testBlock 18405 18675 2568284 2266962 2492909 2223256 14 7371096368 = true := by decide +kernel
  have w420 : testBlock 18675 18947 2492909 2223256 2610658 2322670 14 7317617332 = true := by decide +kernel
  have w421 : testBlock 18947 19221 2610658 2322670 2554734 2280050 14 7264902203 = true := by decide +kernel
  have w422 : testBlock 19221 19497 2554734 2280050 2480467 2162394 14 7212934869 = true := by decide +kernel
  have w423 : testBlock 19497 19775 2480467 2162394 2497689 2320401 14 7161699661 = true := by decide +kernel
  have w424 : testBlock 19775 20055 2497689 2320401 2362242 2162003 14 7111181345 = true := by decide +kernel
  have w425 : testBlock 20055 20337 2362242 2162003 2400838 2119717 14 7061365100 = true := by decide +kernel
  have w426 : testBlock 20337 20621 2400838 2119717 2566446 2255278 14 7012236510 = true := by decide +kernel
  have w427 : testBlock 20621 20907 2566446 2255278 2588778 2221198 14 6963781546 = true := by decide +kernel
  have w428 : testBlock 20907 21195 2588778 2221198 2583480 2133646 14 6915986556 = true := by decide +kernel
  have w429 : testBlock 21195 21485 2583480 2133646 2655651 2236332 14 6868838249 = true := by decide +kernel
  have w430 : testBlock 21485 21777 2655651 2236332 2519019 2084431 14 6822323690 = true := by decide +kernel
  have w431 : testBlock 21777 22071 2519019 2084431 2581894 2151575 14 6776430280 = true := by decide +kernel
  exact (join (join (join (join (join (block w384) (join (block w385) (block w386))) (join (block w387) (join (block w388) (block w389)))) (join (join (block w390) (join (block w391) (block w392))) (join (block w393) (join (block w394) (block w395))))) (join (join (join (block w396) (join (block w397) (block w398))) (join (block w399) (join (block w400) (block w401)))) (join (join (block w402) (join (block w403) (block w404))) (join (block w405) (join (block w406) (block w407)))))) (join (join (join (join (block w408) (join (block w409) (block w410))) (join (block w411) (join (block w412) (block w413)))) (join (join (block w414) (join (block w415) (block w416))) (join (block w417) (join (block w418) (block w419))))) (join (join (join (block w420) (join (block w421) (block w422))) (join (block w423) (join (block w424) (block w425)))) (join (join (block w426) (join (block w427) (block w428))) (join (block w429) (join (block w430) (block w431)))))))
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 14000 in
lemma group432 : Segment 22071 38535 2581894 2151575 2327792 1486715 := by
  have w432 : testBlock 22071 22367 2581894 2151575 2458720 2008612 14 6731145752 = true := by decide +kernel
  have w433 : testBlock 22367 22665 2458720 2008612 2359158 1926832 14 6686458155 = true := by decide +kernel
  have w434 : testBlock 22665 22965 2359158 1926832 2263920 1780009 14 6642355850 = true := by decide +kernel
  have w435 : testBlock 22965 23267 2263920 1780009 2202245 1645081 14 6598827492 = true := by decide +kernel
  have w436 : testBlock 23267 23571 2202245 1645081 2268277 1720364 14 6555862029 = true := by decide +kernel
  have w437 : testBlock 23571 23877 2268277 1720364 2158741 1614526 14 6513448686 = true := by decide +kernel
  have w438 : testBlock 23877 24185 2158741 1614526 2169230 1649546 14 6471576961 = true := by decide +kernel
  have w439 : testBlock 24185 24495 2169230 1649546 2280542 1725659 14 6430236616 = true := by decide +kernel
  have w440 : testBlock 24495 24807 2280542 1725659 2241159 1725155 14 6389417664 = true := by decide +kernel
  have w441 : testBlock 24807 25121 2241159 1725155 2366253 1777048 14 6349110369 = true := by decide +kernel
  have w442 : testBlock 25121 25437 2366253 1777048 2366751 1768799 14 6309305232 = true := by decide +kernel
  have w443 : testBlock 25437 25755 2366751 1768799 2500501 1921171 14 6269992986 = true := by decide +kernel
  have w444 : testBlock 25755 26075 2500501 1921171 2556315 2056026 14 6231164590 = true := by decide +kernel
  have w445 : testBlock 26075 26397 2556315 2056026 2614986 2081130 14 6192811222 = true := by decide +kernel
  have w446 : testBlock 26397 26721 2614986 2081130 2546761 2040505 14 6154924270 = true := by decide +kernel
  have w447 : testBlock 26721 27047 2546761 2040505 2544492 2044943 14 6117495329 = true := by decide +kernel
  have w448 : testBlock 27047 27375 2544492 2044943 2660347 2158242 14 6080516194 = true := by decide +kernel
  have w449 : testBlock 27375 27705 2660347 2158242 2610842 2066105 14 6043978852 = true := by decide +kernel
  have w450 : testBlock 27705 28037 2610842 2066105 2557460 2053701 14 6007875478 = true := by decide +kernel
  have w451 : testBlock 28037 28371 2557460 2053701 2503972 1989901 14 5972198432 = true := by decide +kernel
  have w452 : testBlock 28371 28707 2503972 1989901 2441396 1855782 14 5936940249 = true := by decide +kernel
  have w453 : testBlock 28707 29045 2441396 1855782 2528647 1870570 14 5902093637 = true := by decide +kernel
  have w454 : testBlock 29045 29385 2528647 1870570 2425705 1789637 14 5867651471 = true := by decide +kernel
  have w455 : testBlock 29385 29727 2425705 1789637 2419438 1790834 14 5833606790 = true := by decide +kernel
  have w456 : testBlock 29727 30071 2419438 1790834 2419825 1815808 14 5799952788 = true := by decide +kernel
  have w457 : testBlock 30071 30417 2419825 1815808 2375724 1795263 14 5766682816 = true := by decide +kernel
  have w458 : testBlock 30417 30765 2375724 1795263 2454499 1883310 14 5733790372 = true := by decide +kernel
  have w459 : testBlock 30765 31115 2454499 1883310 2458207 1864640 14 5701269101 = true := by decide +kernel
  have w460 : testBlock 31115 31467 2458207 1864640 2430566 1746850 14 5669112786 = true := by decide +kernel
  have w461 : testBlock 31467 31821 2430566 1746850 2587146 1907840 14 5637315351 = true := by decide +kernel
  have w462 : testBlock 31821 32177 2587146 1907840 2660354 2040763 14 5605870851 = true := by decide +kernel
  have w463 : testBlock 32177 32535 2660354 2040763 2567340 1947109 14 5574773471 = true := by decide +kernel
  have w464 : testBlock 32535 32895 2567340 1947109 2584049 1964709 14 5544017525 = true := by decide +kernel
  have w465 : testBlock 32895 33257 2584049 1964709 2419671 1778251 15 5513597446 = true := by decide +kernel
  have w466 : testBlock 33257 33621 2419671 1778251 2359541 1697587 15 5483507790 = true := by decide +kernel
  have w467 : testBlock 33621 33987 2359541 1697587 2278764 1565354 15 5453743227 = true := by decide +kernel
  have w468 : testBlock 33987 34355 2278764 1565354 2220107 1495536 15 5424298542 = true := by decide +kernel
  have w469 : testBlock 34355 34725 2220107 1495536 2200234 1472592 15 5395168631 = true := by decide +kernel
  have w470 : testBlock 34725 35097 2200234 1472592 2206784 1466049 15 5366348496 = true := by decide +kernel
  have w471 : testBlock 35097 35471 2206784 1466049 2269764 1543771 15 5337833244 = true := by decide +kernel
  have w472 : testBlock 35471 35847 2269764 1543771 2308336 1579619 15 5309618084 = true := by decide +kernel
  have w473 : testBlock 35847 36225 2308336 1579619 2376543 1634788 15 5281698326 = true := by decide +kernel
  have w474 : testBlock 36225 36605 2376543 1634788 2397996 1534360 15 5254069374 = true := by decide +kernel
  have w475 : testBlock 36605 36987 2397996 1534360 2446931 1552229 15 5226726730 = true := by decide +kernel
  have w476 : testBlock 36987 37371 2446931 1552229 2442709 1576039 15 5199665984 = true := by decide +kernel
  have w477 : testBlock 37371 37757 2442709 1576039 2342932 1518432 15 5172882818 = true := by decide +kernel
  have w478 : testBlock 37757 38145 2342932 1518432 2353491 1495775 15 5146373001 = true := by decide +kernel
  have w479 : testBlock 38145 38535 2353491 1495775 2327792 1486715 15 5120132387 = true := by decide +kernel
  exact (join (join (join (join (join (block w432) (join (block w433) (block w434))) (join (block w435) (join (block w436) (block w437)))) (join (join (block w438) (join (block w439) (block w440))) (join (block w441) (join (block w442) (block w443))))) (join (join (join (block w444) (join (block w445) (block w446))) (join (block w447) (join (block w448) (block w449)))) (join (join (block w450) (join (block w451) (block w452))) (join (block w453) (join (block w454) (block w455)))))) (join (join (join (join (block w456) (join (block w457) (block w458))) (join (block w459) (join (block w460) (block w461)))) (join (join (block w462) (join (block w463) (block w464))) (join (block w465) (join (block w466) (block w467))))) (join (join (join (block w468) (join (block w469) (block w470))) (join (block w471) (join (block w472) (block w473)))) (join (join (block w474) (join (block w475) (block w476))) (join (block w477) (join (block w478) (block w479)))))))
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 14000 in
lemma group480 : Segment 38535 58795 2327792 1486715 1606439 879672 := by
  have w480 : testBlock 38535 38927 2327792 1486715 2285013 1488183 15 5094156914 = true := by decide +kernel
  have w481 : testBlock 38927 39321 2285013 1488183 2389259 1594863 15 5068442599 = true := by decide +kernel
  have w482 : testBlock 39321 39717 2389259 1594863 2392393 1614988 15 5042985540 = true := by decide +kernel
  have w483 : testBlock 39717 40115 2392393 1614988 2406333 1666666 15 5017781911 = true := by decide +kernel
  have w484 : testBlock 40115 40515 2406333 1666666 2342538 1599555 15 4992827961 = true := by decide +kernel
  have w485 : testBlock 40515 40917 2342538 1599555 2343462 1605752 15 4968120012 = true := by decide +kernel
  have w486 : testBlock 40917 41321 2343462 1605752 2393295 1613865 15 4943654461 = true := by decide +kernel
  have w487 : testBlock 41321 41727 2393295 1613865 2324015 1542916 15 4919427770 = true := by decide +kernel
  have w488 : testBlock 41727 42135 2324015 1542916 2207038 1400578 15 4895436471 = true := by decide +kernel
  have w489 : testBlock 42135 42545 2207038 1400578 2152061 1326493 15 4871677165 = true := by decide +kernel
  have w490 : testBlock 42545 42957 2152061 1326493 2228579 1356412 15 4848146513 = true := by decide +kernel
  have w491 : testBlock 42957 43371 2228579 1356412 2188075 1391231 15 4824841245 = true := by decide +kernel
  have w492 : testBlock 43371 43787 2188075 1391231 2171310 1361782 15 4801758149 = true := by decide +kernel
  have w493 : testBlock 43787 44205 2171310 1361782 2203568 1454911 15 4778894074 = true := by decide +kernel
  have w494 : testBlock 44205 44625 2203568 1454911 2061568 1358230 15 4756245930 = true := by decide +kernel
  have w495 : testBlock 44625 45047 2061568 1358230 2079801 1412453 15 4733810683 = true := by decide +kernel
  have w496 : testBlock 45047 45471 2079801 1412453 2050954 1415057 15 4711585355 = true := by decide +kernel
  have w497 : testBlock 45471 45897 2050954 1415057 1907027 1326272 15 4689567024 = true := by decide +kernel
  have w498 : testBlock 45897 46325 1907027 1326272 1819849 1389580 15 4667752823 = true := by decide +kernel
  have w499 : testBlock 46325 46755 1819849 1389580 1811494 1428292 15 4646139935 = true := by decide +kernel
  have w500 : testBlock 46755 47187 1811494 1428292 1928976 1467164 15 4624725595 = true := by decide +kernel
  have w501 : testBlock 47187 47621 1928976 1467164 1916235 1541326 15 4603507090 = true := by decide +kernel
  have w502 : testBlock 47621 48057 1916235 1541326 1867532 1426205 15 4582481755 = true := by decide +kernel
  have w503 : testBlock 48057 48495 1867532 1426205 1793101 1331018 15 4561646971 = true := by decide +kernel
  have w504 : testBlock 48495 48935 1793101 1331018 1742419 1279341 15 4541000170 = true := by decide +kernel
  have w505 : testBlock 48935 49377 1742419 1279341 1769737 1298885 15 4520538826 = true := by decide +kernel
  have w506 : testBlock 49377 49821 1769737 1298885 1712649 1164119 15 4500260460 = true := by decide +kernel
  have w507 : testBlock 49821 50267 1712649 1164119 1679104 1138138 15 4480162636 = true := by decide +kernel
  have w508 : testBlock 50267 50715 1679104 1138138 1642038 1130829 15 4460242962 = true := by decide +kernel
  have w509 : testBlock 50715 51165 1642038 1130829 1641130 1118583 15 4440499086 = true := by decide +kernel
  have w510 : testBlock 51165 51617 1641130 1118583 1587835 1027505 15 4420928700 = true := by decide +kernel
  have w511 : testBlock 51617 52071 1587835 1027505 1638570 1086978 15 4401529533 = true := by decide +kernel
  have w512 : testBlock 52071 52527 1638570 1086978 1641414 1096533 15 4382299355 = true := by decide +kernel
  have w513 : testBlock 52527 52985 1641414 1096533 1738565 1122811 15 4363235973 = true := by decide +kernel
  have w514 : testBlock 52985 53445 1738565 1122811 1728363 1129583 15 4344337235 = true := by decide +kernel
  have w515 : testBlock 53445 53907 1728363 1129583 1807331 1130697 15 4325601023 = true := by decide +kernel
  have w516 : testBlock 53907 54371 1807331 1130697 1825437 1193861 15 4307025254 = true := by decide +kernel
  have w517 : testBlock 54371 54837 1825437 1193861 1793139 1115170 15 4288607884 = true := by decide +kernel
  have w518 : testBlock 54837 55305 1793139 1115170 1748893 1133830 15 4270346900 = true := by decide +kernel
  have w519 : testBlock 55305 55775 1748893 1133830 1783201 1097304 15 4252240324 = true := by decide +kernel
  have w520 : testBlock 55775 56247 1783201 1097304 1732478 1098555 15 4234286213 = true := by decide +kernel
  have w521 : testBlock 56247 56721 1732478 1098555 1727015 1031494 15 4216482654 = true := by decide +kernel
  have w522 : testBlock 56721 57197 1727015 1031494 1649222 1016083 15 4198827766 = true := by decide +kernel
  have w523 : testBlock 57197 57515 1649222 1016083 1633645 960880 15 4181319701 = true := by decide +kernel
  have w524 : testBlock 57515 57833 1633645 960880 1648993 922500 15 4169744436 = true := by decide +kernel
  have w525 : testBlock 57833 58153 1648993 922500 1613342 893358 15 4158264775 = true := by decide +kernel
  have w526 : testBlock 58153 58474 1613342 893358 1543686 880826 15 4146808098 = true := by decide +kernel
  have w527 : testBlock 58474 58795 1543686 880826 1606439 879672 15 4135410235 = true := by decide +kernel
  exact (join (join (join (join (join (block w480) (join (block w481) (block w482))) (join (block w483) (join (block w484) (block w485)))) (join (join (block w486) (join (block w487) (block w488))) (join (block w489) (join (block w490) (block w491))))) (join (join (join (block w492) (join (block w493) (block w494))) (join (block w495) (join (block w496) (block w497)))) (join (join (block w498) (join (block w499) (block w500))) (join (block w501) (join (block w502) (block w503)))))) (join (join (join (join (block w504) (join (block w505) (block w506))) (join (block w507) (join (block w508) (block w509)))) (join (join (block w510) (join (block w511) (block w512))) (join (block w513) (join (block w514) (block w515))))) (join (join (join (block w516) (join (block w517) (block w518))) (join (block w519) (join (block w520) (block w521)))) (join (join (block w522) (join (block w523) (block w524))) (join (block w525) (join (block w526) (block w527)))))))
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 14000 in
lemma group528 : Segment 58795 75020 1606439 879672 1292843 797682 := by
  have w528 : testBlock 58795 59117 1606439 879672 1675130 953680 15 4124105842 = true := by decide +kernel
  have w529 : testBlock 59117 59441 1675130 953680 1603265 944163 15 4112858863 = true := by decide +kernel
  have w530 : testBlock 59441 59765 1603265 944163 1571543 879966 15 4101634396 = true := by decide +kernel
  have w531 : testBlock 59765 60090 1571543 879966 1637449 958266 15 4090501328 = true := by decide +kernel
  have w532 : testBlock 60090 60416 1637449 958266 1688375 1004305 15 4079424482 = true := by decide +kernel
  have w533 : testBlock 60416 60742 1688375 1004305 1682034 986892 15 4068403468 = true := by decide +kernel
  have w534 : testBlock 60742 61070 1682034 986892 1628004 961757 15 4057471297 = true := by decide +kernel
  have w535 : testBlock 61070 61399 1628004 961757 1691823 1003338 15 4046560519 = true := by decide +kernel
  have w536 : testBlock 61399 61728 1691823 1003338 1647776 956130 15 4035704425 = true := by decide +kernel
  have w537 : testBlock 61728 62058 1647776 956130 1608759 897229 15 4024935239 = true := by decide +kernel
  have w538 : testBlock 62058 62390 1608759 897229 1627356 945034 15 4014219464 = true := by decide +kernel
  have w539 : testBlock 62390 62722 1627356 945034 1586859 908318 15 4003524653 = true := by decide +kernel
  have w540 : testBlock 62722 63055 1586859 908318 1614197 934905 15 3992914869 = true := by decide +kernel
  have w541 : testBlock 63055 63389 1614197 934905 1600439 881653 15 3982357413 = true := by decide +kernel
  have w542 : testBlock 63389 63723 1600439 881653 1569603 850344 15 3971851930 = true := by decide +kernel
  have w543 : testBlock 63723 64059 1569603 850344 1550200 792073 15 3961429151 = true := by decide +kernel
  have w544 : testBlock 64059 64396 1550200 792073 1621627 872856 15 3951026318 = true := by decide +kernel
  have w545 : testBlock 64396 64733 1621627 872856 1602859 863910 15 3940674414 = true := by decide +kernel
  have w546 : testBlock 64733 65071 1602859 863910 1508711 773430 15 3930403453 = true := by decide +kernel
  have w547 : testBlock 65071 65411 1508711 773430 1451230 723665 15 3920182264 = true := by decide +kernel
  have w548 : testBlock 65411 65751 1451230 723665 1478779 725313 15 3909980627 = true := by decide +kernel
  have w549 : testBlock 65751 66092 1478779 725313 1438863 672057 16 3899858223 = true := by decide +kernel
  have w550 : testBlock 66092 66320 1438863 672057 1376159 636046 16 3889784602 = true := by decide +kernel
  have w551 : testBlock 66320 66548 1376159 636046 1382218 667028 16 3883092545 = true := by decide +kernel
  have w552 : testBlock 66548 66890 1382218 667028 1407491 717854 16 3876434909 = true := by decide +kernel
  have w553 : testBlock 66890 67234 1407491 717854 1389673 735337 16 3866512352 = true := by decide +kernel
  have w554 : testBlock 67234 67579 1389673 735337 1367428 745784 16 3856608242 = true := by decide +kernel
  have w555 : testBlock 67579 67924 1367428 745784 1356051 773897 16 3846751390 = true := by decide +kernel
  have w556 : testBlock 67924 68270 1356051 773897 1377038 861012 16 3836969732 = true := by decide +kernel
  have w557 : testBlock 68270 68618 1377038 861012 1377552 865939 16 3827234285 = true := by decide +kernel
  have w558 : testBlock 68618 68966 1377552 865939 1334025 805409 16 3817516934 = true := by decide +kernel
  have w559 : testBlock 68966 69315 1334025 805409 1321813 828398 16 3807873225 = true := by decide +kernel
  have w560 : testBlock 69315 69665 1321813 828398 1304354 799541 16 3798274835 = true := by decide +kernel
  have w561 : testBlock 69665 70015 1304354 799541 1299236 815360 16 3788721472 = true := by decide +kernel
  have w562 : testBlock 70015 70367 1299236 815360 1270922 818332 16 3779239833 = true := by decide +kernel
  have w563 : testBlock 70367 70720 1270922 818332 1327537 832389 16 3769775451 = true := by decide +kernel
  have w564 : testBlock 70720 71073 1327537 832389 1400290 894978 16 3760355234 = true := by decide +kernel
  have w565 : testBlock 71073 71427 1400290 894978 1286206 810125 16 3751005286 = true := by decide +kernel
  have w566 : testBlock 71427 71783 1286206 810125 1217289 738731 16 3741698545 = true := by decide +kernel
  have w567 : testBlock 71783 72139 1217289 738731 1273382 783169 16 3732408739 = true := by decide +kernel
  have w568 : testBlock 72139 72496 1273382 783169 1322133 847063 16 3723187784 = true := by decide +kernel
  have w569 : testBlock 72496 72854 1322133 847063 1263814 796312 16 3714009220 = true := by decide +kernel
  have w570 : testBlock 72854 73212 1263814 796312 1185774 719786 16 3704872778 = true := by decide +kernel
  have w571 : testBlock 73212 73572 1185774 719786 1231361 770586 16 3695803432 = true := by decide +kernel
  have w572 : testBlock 73572 73933 1231361 770586 1207190 765130 16 3686750254 = true := by decide +kernel
  have w573 : testBlock 73933 74294 1207190 765130 1237467 764181 16 3677738409 = true := by decide +kernel
  have w574 : testBlock 74294 74656 1237467 764181 1261621 808479 16 3668792328 = true := by decide +kernel
  have w575 : testBlock 74656 75020 1261621 808479 1292843 797682 16 3659886703 = true := by decide +kernel
  exact (join (join (join (join (join (block w528) (join (block w529) (block w530))) (join (block w531) (join (block w532) (block w533)))) (join (join (block w534) (join (block w535) (block w536))) (join (block w537) (join (block w538) (block w539))))) (join (join (join (block w540) (join (block w541) (block w542))) (join (block w543) (join (block w544) (block w545)))) (join (join (block w546) (join (block w547) (block w548))) (join (block w549) (join (block w550) (block w551)))))) (join (join (join (join (block w552) (join (block w553) (block w554))) (join (block w555) (join (block w556) (block w557)))) (join (join (block w558) (join (block w559) (block w560))) (join (block w561) (join (block w562) (block w563))))) (join (join (join (block w564) (join (block w565) (block w566))) (join (block w567) (join (block w568) (block w569)))) (join (join (block w570) (join (block w571) (block w572))) (join (block w573) (join (block w574) (block w575)))))))
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 14000 in
lemma group576 : Segment 75020 94317 1292843 797682 1395128 1028429 := by
  have w576 : testBlock 75020 75384 1292843 797682 1230862 743916 16 3650996949 = true := by decide +kernel
  have w577 : testBlock 75384 75749 1230862 743916 1207336 681599 16 3642171661 = true := by decide +kernel
  have w578 : testBlock 75749 76115 1207336 681599 1251665 728507 16 3633386080 = true := by decide +kernel
  have w579 : testBlock 76115 76481 1251665 728507 1292615 795742 16 3624639960 = true := by decide +kernel
  have w580 : testBlock 76481 76849 1292615 795742 1370837 841784 16 3615956698 = true := by decide +kernel
  have w581 : testBlock 76849 77218 1370837 841784 1448079 926380 16 3607288603 = true := by decide +kernel
  have w582 : testBlock 77218 77587 1448079 926380 1490386 945385 16 3598659245 = true := by decide +kernel
  have w583 : testBlock 77587 77957 1490386 945385 1511834 990755 16 3590091522 = true := by decide +kernel
  have w584 : testBlock 77957 78329 1511834 990755 1565445 1024748 16 3581561731 = true := by decide +kernel
  have w585 : testBlock 78329 78701 1565445 1024748 1584680 985247 16 3573046835 = true := by decide +kernel
  have w586 : testBlock 78701 79074 1584680 985247 1592397 970739 16 3564592382 = true := by decide +kernel
  have w587 : testBlock 79074 79448 1592397 970739 1607300 1013115 16 3556175174 = true := by decide +kernel
  have w588 : testBlock 79448 79822 1607300 1013115 1590586 971571 16 3547794985 = true := by decide +kernel
  have w589 : testBlock 79822 80198 1590586 971571 1570209 979014 16 3539473763 = true := by decide +kernel
  have w590 : testBlock 80198 80575 1570209 979014 1576796 996553 16 3531166787 = true := by decide +kernel
  have w591 : testBlock 80575 80952 1576796 996553 1559680 994871 16 3522896165 = true := by decide +kernel
  have w592 : testBlock 80952 81330 1559680 994871 1535402 972923 16 3514683386 = true := by decide +kernel
  have w593 : testBlock 81330 81710 1535402 972923 1529240 939550 16 3506506221 = true := by decide +kernel
  have w594 : testBlock 81710 82090 1529240 939550 1535127 945954 16 3498343052 = true := by decide +kernel
  have w595 : testBlock 82090 82471 1535127 945954 1543669 920631 16 3490236630 = true := by decide +kernel
  have w596 : testBlock 82471 82853 1543669 920631 1537829 888320 16 3482165189 = true := by decide +kernel
  have w597 : testBlock 82853 83235 1537829 888320 1532756 934847 16 3474128523 = true := by decide +kernel
  have w598 : testBlock 83235 83619 1532756 934847 1517285 954746 16 3466147245 = true := by decide +kernel
  have w599 : testBlock 83619 84004 1517285 954746 1477442 969152 16 3458179366 = true := by decide +kernel
  have w600 : testBlock 84004 84389 1477442 969152 1424747 954486 16 3450245648 = true := by decide +kernel
  have w601 : testBlock 84389 84775 1424747 954486 1404811 940343 16 3442366286 = true := by decide +kernel
  have w602 : testBlock 84775 85163 1404811 940343 1378136 886692 16 3434520403 = true := by decide +kernel
  have w603 : testBlock 85163 85551 1378136 886692 1346896 856397 16 3426687687 = true := by decide +kernel
  have w604 : testBlock 85551 85940 1346896 856397 1258041 770580 16 3418908317 = true := by decide +kernel
  have w605 : testBlock 85940 86330 1258041 770580 1232979 795750 16 3411161845 = true := by decide +kernel
  have w606 : testBlock 86330 86720 1232979 795750 1263619 776785 16 3403448078 = true := by decide +kernel
  have w607 : testBlock 86720 87112 1263619 776785 1273922 802942 16 3395786405 = true := by decide +kernel
  have w608 : testBlock 87112 87505 1273922 802942 1248845 821810 16 3388137349 = true := by decide +kernel
  have w609 : testBlock 87505 87898 1248845 821810 1223265 769565 16 3380520433 = true := by decide +kernel
  have w610 : testBlock 87898 88292 1223265 769565 1259032 765233 16 3372954659 = true := by decide +kernel
  have w611 : testBlock 88292 88688 1259032 765233 1325072 838700 16 3365420398 = true := by decide +kernel
  have w612 : testBlock 88688 89084 1325072 838700 1295804 828124 16 3357898537 = true := by decide +kernel
  have w613 : testBlock 89084 89481 1295804 828124 1346214 828102 16 3350426888 = true := by decide +kernel
  have w614 : testBlock 89481 89879 1346214 828102 1342075 835098 16 3342986213 = true := by decide +kernel
  have w615 : testBlock 89879 90277 1342075 835098 1316321 870108 16 3335576336 = true := by decide +kernel
  have w616 : testBlock 90277 90677 1316321 870108 1338555 901079 16 3328215514 = true := by decide +kernel
  have w617 : testBlock 90677 91078 1338555 901079 1397560 944614 16 3320866585 = true := by decide +kernel
  have w618 : testBlock 91078 91479 1397560 944614 1372152 929923 16 3313547932 = true := by decide +kernel
  have w619 : testBlock 91479 91881 1372152 929923 1432816 1015872 16 3306277455 = true := by decide +kernel
  have w620 : testBlock 91881 92487 1432816 1015872 1491120 1093216 16 3299036673 = true := by decide +kernel
  have w621 : testBlock 92487 93095 1491120 1093216 1495965 1109211 16 3288210817 = true := by decide +kernel
  have w622 : testBlock 93095 93705 1495965 1109211 1490602 1122378 16 3277455636 = true := by decide +kernel
  have w623 : testBlock 93705 94317 1490602 1122378 1395128 1028429 16 3266770442 = true := by decide +kernel
  exact (join (join (join (join (join (block w576) (join (block w577) (block w578))) (join (block w579) (join (block w580) (block w581)))) (join (join (block w582) (join (block w583) (block w584))) (join (block w585) (join (block w586) (block w587))))) (join (join (join (block w588) (join (block w589) (block w590))) (join (block w591) (join (block w592) (block w593)))) (join (join (block w594) (join (block w595) (block w596))) (join (block w597) (join (block w598) (block w599)))))) (join (join (join (join (block w600) (join (block w601) (block w602))) (join (block w603) (join (block w604) (block w605)))) (join (join (block w606) (join (block w607) (block w608))) (join (block w609) (join (block w610) (block w611))))) (join (join (join (block w612) (join (block w613) (block w614))) (join (block w615) (join (block w616) (block w617)))) (join (join (block w618) (join (block w619) (block w620))) (join (block w621) (join (block w622) (block w623)))))))
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 14000 in
lemma group624 : Segment 94317 117203 1395128 1028429 948862 855833 := by
  have w624 : testBlock 94317 94931 1395128 1028429 1529020 1023468 16 3256154555 = true := by decide +kernel
  have w625 : testBlock 94931 95547 1529020 1023468 1535857 1091117 16 3245607304 = true := by decide +kernel
  have w626 : testBlock 95547 96165 1535857 1091117 1488339 1024893 16 3235128027 = true := by decide +kernel
  have w627 : testBlock 96165 96785 1488339 1024893 1494630 1023824 16 3224716071 = true := by decide +kernel
  have w628 : testBlock 96785 97407 1494630 1023824 1422375 1008847 16 3214370789 = true := by decide +kernel
  have w629 : testBlock 97407 98031 1422375 1008847 1420656 1038994 16 3204091545 = true := by decide +kernel
  have w630 : testBlock 98031 98657 1420656 1038994 1512529 1138207 16 3193877710 = true := by decide +kernel
  have w631 : testBlock 98657 99285 1512529 1138207 1409764 1067157 16 3183728663 = true := by decide +kernel
  have w632 : testBlock 99285 99915 1409764 1067157 1379244 1088923 16 3173643790 = true := by decide +kernel
  have w633 : testBlock 99915 100547 1379244 1088923 1323449 1051081 16 3163622485 = true := by decide +kernel
  have w634 : testBlock 100547 100969 1323449 1051081 1274577 1019076 16 3153664151 = true := by decide +kernel
  have w635 : testBlock 100969 101391 1274577 1019076 1217262 914292 16 3147066880 = true := by decide +kernel
  have w636 : testBlock 101391 101815 1217262 914292 1214802 915905 16 3140510839 = true := by decide +kernel
  have w637 : testBlock 101815 102240 1214802 915905 1213765 921884 16 3133964821 = true := by decide +kernel
  have w638 : testBlock 102240 102665 1213765 921884 1194027 909809 16 3127444271 = true := by decide +kernel
  have w639 : testBlock 102665 103091 1194027 909809 1209910 909433 16 3120964252 = true := by decide +kernel
  have w640 : testBlock 103091 103519 1209910 909433 1243938 956772 16 3114509241 = true := by decide +kernel
  have w641 : testBlock 103519 103947 1243938 956772 1229834 935286 16 3108064092 = true := by decide +kernel
  have w642 : testBlock 103947 104376 1229834 935286 1230605 943049 16 3101658791 = true := by decide +kernel
  have w643 : testBlock 104376 104806 1230605 943049 1224606 945830 16 3095278102 = true := by decide +kernel
  have w644 : testBlock 104806 105236 1224606 945830 1244605 968291 16 3088921894 = true := by decide +kernel
  have w645 : testBlock 105236 105668 1244605 968291 1225776 911629 16 3082604683 = true := by decide +kernel
  have w646 : testBlock 105668 106101 1225776 911629 1287180 946246 16 3076296959 = true := by decide +kernel
  have w647 : testBlock 106101 106534 1287180 946246 1261635 951378 16 3070013331 = true := by decide +kernel
  have w648 : testBlock 106534 106968 1261635 951378 1282187 960195 16 3063768052 = true := by decide +kernel
  have w649 : testBlock 106968 107404 1282187 960195 1303216 1000503 16 3057546439 = true := by decide +kernel
  have w650 : testBlock 107404 107840 1303216 1000503 1244217 946054 16 3051334167 = true := by decide +kernel
  have w651 : testBlock 107840 108277 1244217 946054 1232100 909138 16 3045159607 = true := by decide +kernel
  have w652 : testBlock 108277 108715 1232100 909138 1287750 932603 16 3039008346 = true := by decide +kernel
  have w653 : testBlock 108715 109153 1287750 932603 1229869 873463 16 3032880263 = true := by decide +kernel
  have w654 : testBlock 109153 109593 1229869 873463 1208245 838809 16 3026789102 = true := by decide +kernel
  have w655 : testBlock 109593 110034 1208245 838809 1178457 853195 16 3020706932 = true := by decide +kernel
  have w656 : testBlock 110034 110475 1178457 853195 1216276 903897 16 3014647581 = true := by decide +kernel
  have w657 : testBlock 110475 110917 1216276 903897 1215703 872664 16 3008624549 = true := by decide +kernel
  have w658 : testBlock 110917 111361 1215703 872664 1169781 828860 16 3002623938 = true := by decide +kernel
  have w659 : testBlock 111361 111805 1169781 828860 1224807 876541 16 2996632179 = true := by decide +kernel
  have w660 : testBlock 111805 112250 1224807 876541 1230641 914164 16 2990676147 = true := by decide +kernel
  have w661 : testBlock 112250 112696 1230641 914164 1210535 898893 16 2984742194 = true := by decide +kernel
  have w662 : testBlock 112696 113142 1210535 898893 1202560 928872 16 2978830207 = true := by decide +kernel
  have w663 : testBlock 113142 113590 1202560 928872 1215665 922382 16 2972953211 = true := by decide +kernel
  have w664 : testBlock 113590 114039 1215665 922382 1176223 906421 16 2967084741 = true := by decide +kernel
  have w665 : testBlock 114039 114488 1176223 906421 1182957 929825 16 2961237904 = true := by decide +kernel
  have w666 : testBlock 114488 114938 1182957 929825 1053642 843173 16 2955425496 = true := by decide +kernel
  have w667 : testBlock 114938 115390 1053642 843173 1009101 834745 16 2949634349 = true := by decide +kernel
  have w668 : testBlock 115390 115842 1009101 834745 949701 814932 16 2943851599 = true := by decide +kernel
  have w669 : testBlock 115842 116295 949701 814932 930417 816876 16 2938102728 = true := by decide +kernel
  have w670 : testBlock 116295 116749 930417 816876 979902 884645 16 2932374798 = true := by decide +kernel
  have w671 : testBlock 116749 117203 979902 884645 948862 855833 16 2926667705 = true := by decide +kernel
  exact (join (join (join (join (join (block w624) (join (block w625) (block w626))) (join (block w627) (join (block w628) (block w629)))) (join (join (block w630) (join (block w631) (block w632))) (join (block w633) (join (block w634) (block w635))))) (join (join (join (block w636) (join (block w637) (block w638))) (join (block w639) (join (block w640) (block w641)))) (join (join (block w642) (join (block w643) (block w644))) (join (block w645) (join (block w646) (block w647)))))) (join (join (join (join (block w648) (join (block w649) (block w650))) (join (block w651) (join (block w652) (block w653)))) (join (join (block w654) (join (block w655) (block w656))) (join (block w657) (join (block w658) (block w659))))) (join (join (join (block w660) (join (block w661) (block w662))) (join (block w663) (join (block w664) (block w665)))) (join (join (block w666) (join (block w667) (block w668))) (join (block w669) (join (block w670) (block w671)))))))
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 14000 in
lemma group672 : Segment 117203 143071 948862 855833 1206593 1197682 := by
  have w672 : testBlock 117203 117659 948862 855833 963029 866776 16 2920993804 = true := by decide +kernel
  have w673 : testBlock 117659 118116 963029 866776 955320 823370 16 2915327998 = true := by decide +kernel
  have w674 : testBlock 118116 118573 955320 823370 1033844 870119 16 2909682716 = true := by decide +kernel
  have w675 : testBlock 118573 119031 1033844 870119 1048722 912994 16 2904070103 = true := by decide +kernel
  have w676 : testBlock 119031 119491 1048722 912994 967066 847442 16 2898477670 = true := by decide +kernel
  have w677 : testBlock 119491 119951 967066 847442 986784 879126 16 2892893210 = true := by decide +kernel
  have w678 : testBlock 119951 120412 986784 879126 1029694 919979 16 2887340904 = true := by decide +kernel
  have w679 : testBlock 120412 120874 1029694 919979 1064717 952743 16 2881808480 = true := by decide +kernel
  have w680 : testBlock 120874 121336 1064717 952743 1033528 922997 16 2876295838 = true := by decide +kernel
  have w681 : testBlock 121336 121800 1033528 922997 1057882 965802 16 2870814711 = true := by decide +kernel
  have w682 : testBlock 121800 122264 1057882 965802 1088523 970192 16 2865341275 = true := by decide +kernel
  have w683 : testBlock 122264 122729 1088523 970192 1157596 1028862 16 2859899026 = true := by decide +kernel
  have w684 : testBlock 122729 123429 1157596 1028862 1161994 1040805 16 2854476041 = true := by decide +kernel
  have w685 : testBlock 123429 123897 1161994 1040805 1086969 980496 16 2846370271 = true := by decide +kernel
  have w686 : testBlock 123897 124365 1086969 980496 1136726 1030304 16 2840989343 = true := by decide +kernel
  have w687 : testBlock 124365 124834 1136726 1030304 1110569 1001853 16 2835638817 = true := by decide +kernel
  have w688 : testBlock 124834 125304 1110569 1001853 1057982 970912 16 2830307072 = true := by decide +kernel
  have w689 : testBlock 125304 125774 1057982 970912 1014749 931124 16 2824994018 = true := by decide +kernel
  have w690 : testBlock 125774 126246 1014749 931124 997992 877247 16 2819710772 = true := by decide +kernel
  have w691 : testBlock 126246 126719 997992 877247 954915 833398 16 2814434764 = true := by decide +kernel
  have w692 : testBlock 126719 127192 954915 833398 867051 804429 16 2809177177 = true := by decide +kernel
  have w693 : testBlock 127192 127666 867051 804429 841034 794312 16 2803948946 = true := by decide +kernel
  have w694 : testBlock 127666 128142 841034 794312 847714 796761 16 2798738836 = true := by decide +kernel
  have w695 : testBlock 128142 128618 847714 796761 839943 770627 16 2793535861 = true := by decide +kernel
  have w696 : testBlock 128618 129095 839943 770627 882324 807866 16 2788361797 = true := by decide +kernel
  have w697 : testBlock 129095 129573 882324 807866 851303 794941 16 2783205596 = true := by decide +kernel
  have w698 : testBlock 129573 130051 851303 794941 878225 879979 16 2778067174 = true := by decide +kernel
  have w699 : testBlock 130051 130531 878225 879979 928982 949687 16 2772957108 = true := by decide +kernel
  have w700 : testBlock 130531 131012 928982 949687 910740 946505 16 2767853932 = true := by decide +kernel
  have w701 : testBlock 131012 131493 910740 946505 915144 913289 16 2762768283 = true := by decide +kernel
  have w702 : testBlock 131493 131975 915144 913289 865007 903922 17 2757710565 = true := by decide +kernel
  have w703 : testBlock 131975 132459 865007 903922 925437 960014 17 2752670094 = true := by decide +kernel
  have w704 : testBlock 132459 132943 925437 960014 920150 959213 17 2747636417 = true := by decide +kernel
  have w705 : testBlock 132943 133428 920150 959213 940467 969594 17 2742630255 = true := by decide +kernel
  have w706 : testBlock 133428 133914 940467 969594 1011914 1014550 17 2737641097 = true := by decide +kernel
  have w707 : testBlock 133914 134400 1011914 1014550 1008454 1004870 17 2732668865 = true := by decide +kernel
  have w708 : testBlock 134400 135132 1008454 1004870 1001801 1019838 17 2727723627 = true := by decide +kernel
  have w709 : testBlock 135132 135621 1001801 1019838 1007532 1018772 17 2720325657 = true := by decide +kernel
  have w710 : testBlock 135621 136357 1007532 1018772 1084281 1053489 17 2715416976 = true := by decide +kernel
  have w711 : testBlock 136357 137095 1084281 1053489 1107263 1058536 17 2708078698 = true := by decide +kernel
  have w712 : testBlock 137095 137835 1107263 1058536 1055630 1063297 17 2700779895 = true := by decide +kernel
  have w713 : testBlock 137835 138577 1055630 1063297 1150670 1131251 17 2693520248 = true := by decide +kernel
  have w714 : testBlock 138577 139321 1150670 1131251 1158617 1165357 17 2686299445 = true := by decide +kernel
  have w715 : testBlock 139321 140067 1158617 1165357 1220731 1232483 17 2679117174 = true := by decide +kernel
  have w716 : testBlock 140067 140815 1220731 1232483 1260878 1261093 17 2671973130 = true := by decide +kernel
  have w717 : testBlock 140815 141565 1260878 1261093 1235709 1174801 17 2664867008 = true := by decide +kernel
  have w718 : testBlock 141565 142317 1235709 1174801 1264527 1152209 17 2657798508 = true := by decide +kernel
  have w719 : testBlock 142317 143071 1264527 1152209 1206593 1197682 17 2650767332 = true := by decide +kernel
  exact (join (join (join (join (join (block w672) (join (block w673) (block w674))) (join (block w675) (join (block w676) (block w677)))) (join (join (block w678) (join (block w679) (block w680))) (join (block w681) (join (block w682) (block w683))))) (join (join (join (block w684) (join (block w685) (block w686))) (join (block w687) (join (block w688) (block w689)))) (join (join (block w690) (join (block w691) (block w692))) (join (block w693) (join (block w694) (block w695)))))) (join (join (join (join (block w696) (join (block w697) (block w698))) (join (block w699) (join (block w700) (block w701)))) (join (join (block w702) (join (block w703) (block w704))) (join (block w705) (join (block w706) (block w707))))) (join (join (join (block w708) (join (block w709) (block w710))) (join (block w711) (join (block w712) (block w713)))) (join (join (block w714) (join (block w715) (block w716))) (join (block w717) (join (block w718) (block w719)))))))
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 14000 in
lemma group720 : Segment 143071 174290 1206593 1197682 1118549 1098946 := by
  have w720 : testBlock 143071 143827 1206593 1197682 1133085 1122956 17 2643773186 = true := by decide +kernel
  have w721 : testBlock 143827 144585 1133085 1122956 1171015 1132645 17 2636815780 = true := by decide +kernel
  have w722 : testBlock 144585 145345 1171015 1132645 1072938 1037867 17 2629894824 = true := by decide +kernel
  have w723 : testBlock 145345 146107 1072938 1037867 1039206 1095906 17 2623010033 = true := by decide +kernel
  have w724 : testBlock 146107 146871 1039206 1095906 1068528 1075918 17 2616161126 = true := by decide +kernel
  have w725 : testBlock 146871 147637 1068528 1075918 1042948 1054723 17 2609347824 = true := by decide +kernel
  have w726 : testBlock 147637 148405 1042948 1054723 1008229 1007506 17 2602569849 = true := by decide +kernel
  have w727 : testBlock 148405 148918 1008229 1007506 1019651 1021154 17 2595826928 = true := by decide +kernel
  have w728 : testBlock 148918 149431 1019651 1021154 958796 979514 17 2591351955 = true := by decide +kernel
  have w729 : testBlock 149431 149945 958796 979514 899676 902410 17 2586900046 = true := by decide +kernel
  have w730 : testBlock 149945 150461 899676 902410 899137 946297 17 2582462392 = true := by decide +kernel
  have w731 : testBlock 150461 150977 899137 946297 979388 1042065 17 2578030363 = true := by decide +kernel
  have w732 : testBlock 150977 151494 979388 1042065 920135 1015525 17 2573621074 = true := by decide +kernel
  have w733 : testBlock 151494 152012 920135 1015525 900234 965300 17 2569225853 = true := by decide +kernel
  have w734 : testBlock 152012 152530 900234 965300 929577 976583 17 2564844638 = true := by decide +kernel
  have w735 : testBlock 152530 153050 929577 976583 943660 971854 17 2560485759 = true := by decide +kernel
  have w736 : testBlock 153050 153571 943660 971854 938558 963559 17 2556132328 = true := by decide +kernel
  have w737 : testBlock 153571 154092 938558 963559 923274 953747 17 2551792718 = true := by decide +kernel
  have w738 : testBlock 154092 154614 923274 953747 876491 880188 17 2547475136 = true := by decide +kernel
  have w739 : testBlock 154614 155138 876491 880188 879494 877260 17 2543171172 = true := by decide +kernel
  have w740 : testBlock 155138 155662 879494 877260 895276 894909 17 2538872583 = true := by decide +kernel
  have w741 : testBlock 155662 156187 895276 894909 928073 922639 17 2534595718 = true := by decide +kernel
  have w742 : testBlock 156187 156713 928073 922639 884328 869878 17 2530332294 = true := by decide +kernel
  have w743 : testBlock 156713 157239 884328 869878 848648 851008 17 2526082253 = true := by decide +kernel
  have w744 : testBlock 157239 157767 848648 851008 859873 855329 17 2521853555 = true := by decide +kernel
  have w745 : testBlock 157767 158296 859873 855329 908505 854724 17 2517630065 = true := by decide +kernel
  have w746 : testBlock 158296 158825 908505 854724 929145 844924 17 2513419786 = true := by decide +kernel
  have w747 : testBlock 158825 159355 929145 844924 950933 840362 17 2509230558 = true := by decide +kernel
  have w748 : testBlock 159355 159887 950933 840362 947507 857974 17 2505054349 = true := by decide +kernel
  have w749 : testBlock 159887 160419 947507 857974 980611 885675 17 2500883280 = true := by decide +kernel
  have w750 : testBlock 160419 160952 980611 885675 1046725 960620 17 2496732977 = true := by decide +kernel
  have w751 : testBlock 160952 161486 1046725 960620 1095685 991017 17 2492595526 = true := by decide +kernel
  have w752 : testBlock 161486 162020 1095685 991017 1118400 1021214 17 2488470870 = true := by decide +kernel
  have w753 : testBlock 162020 162824 1118400 1021214 1094191 1037521 17 2484366623 = true := by decide +kernel
  have w754 : testBlock 162824 163630 1094191 1037521 1117477 1061675 17 2478225322 = true := by decide +kernel
  have w755 : testBlock 163630 164438 1117477 1061675 1107392 1055378 17 2472114231 = true := by decide +kernel
  have w756 : testBlock 164438 165248 1107392 1055378 1069233 1006647 17 2466033130 = true := by decide +kernel
  have w757 : testBlock 165248 166060 1069233 1006647 1084453 1018725 17 2459981800 = true := by decide +kernel
  have w758 : testBlock 166060 166874 1084453 1018725 1143165 1054771 17 2453960021 = true := by decide +kernel
  have w759 : testBlock 166874 167690 1143165 1054771 1174402 1130709 17 2447967580 = true := by decide +kernel
  have w760 : testBlock 167690 168508 1174402 1130709 1144803 1135278 17 2442004262 = true := by decide +kernel
  have w761 : testBlock 168508 169328 1144803 1135278 1143488 1116286 17 2436069856 = true := by decide +kernel
  have w762 : testBlock 169328 170150 1143488 1116286 1098805 1085180 17 2430164154 = true := by decide +kernel
  have w763 : testBlock 170150 170974 1098805 1085180 1087298 1114377 17 2424286947 = true := by decide +kernel
  have w764 : testBlock 170974 171800 1087298 1114377 1103664 1124775 17 2418438031 = true := by decide +kernel
  have w765 : testBlock 171800 172628 1103664 1124775 1183485 1203554 17 2412617203 = true := by decide +kernel
  have w766 : testBlock 172628 173458 1183485 1203554 1130602 1138252 17 2406824260 = true := by decide +kernel
  have w767 : testBlock 173458 174290 1130602 1138252 1118549 1098946 17 2401059004 = true := by decide +kernel
  exact (join (join (join (join (join (block w720) (join (block w721) (block w722))) (join (block w723) (join (block w724) (block w725)))) (join (join (block w726) (join (block w727) (block w728))) (join (block w729) (join (block w730) (block w731))))) (join (join (join (block w732) (join (block w733) (block w734))) (join (block w735) (join (block w736) (block w737)))) (join (join (block w738) (join (block w739) (block w740))) (join (block w741) (join (block w742) (block w743)))))) (join (join (join (join (block w744) (join (block w745) (block w746))) (join (block w747) (join (block w748) (block w749)))) (join (join (block w750) (join (block w751) (block w752))) (join (block w753) (join (block w754) (block w755))))) (join (join (join (block w756) (join (block w757) (block w758))) (join (block w759) (join (block w760) (block w761)))) (join (join (block w762) (join (block w763) (block w764))) (join (block w765) (join (block w766) (block w767)))))))
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 14000 in
lemma group768 : Segment 174290 211330 1118549 1098946 1377617 1413856 := by
  have w768 : testBlock 174290 175124 1118549 1098946 1177534 1190981 17 2395321237 = true := by decide +kernel
  have w769 : testBlock 175124 175960 1177534 1190981 1111019 1138148 17 2389610763 = true := by decide +kernel
  have w770 : testBlock 175960 176798 1111019 1138148 1093243 1087183 17 2383927389 = true := by decide +kernel
  have w771 : testBlock 176798 177638 1093243 1087183 1123842 1105430 17 2378270922 = true := by decide +kernel
  have w772 : testBlock 177638 178480 1123842 1105430 1083737 1076889 17 2372641173 = true := by decide +kernel
  have w773 : testBlock 178480 179324 1083737 1076889 1055559 1039020 17 2367037952 = true := by decide +kernel
  have w774 : testBlock 179324 180170 1055559 1039020 1055674 1006997 17 2361461074 = true := by decide +kernel
  have w775 : testBlock 180170 181018 1055674 1006997 1078010 1037805 17 2355910353 = true := by decide +kernel
  have w776 : testBlock 181018 181868 1078010 1037805 1072271 1029230 17 2350385606 = true := by decide +kernel
  have w777 : testBlock 181868 182720 1072271 1029230 1023196 1006215 17 2344886652 = true := by decide +kernel
  have w778 : testBlock 182720 183289 1023196 1006215 985824 955350 17 2339413311 = true := by decide +kernel
  have w779 : testBlock 183289 183859 985824 955350 1051602 972412 17 2335779266 = true := by decide +kernel
  have w780 : testBlock 183859 184429 1051602 972412 1098323 1020420 17 2332155762 = true := by decide +kernel
  have w781 : testBlock 184429 185001 1098323 1020420 1080920 963563 17 2328549069 = true := by decide +kernel
  have w782 : testBlock 185001 185574 1080920 963563 1093078 976871 17 2324946491 = true := by decide +kernel
  have w783 : testBlock 185574 186147 1093078 976871 1039298 939997 17 2321354327 = true := by decide +kernel
  have w784 : testBlock 186147 186721 1039298 939997 1090245 965690 17 2317778763 = true := by decide +kernel
  have w785 : testBlock 186721 187297 1090245 965690 1118096 1010759 17 2314213473 = true := by decide +kernel
  have w786 : testBlock 187297 188161 1118096 1010759 1130680 1057821 17 2310652248 = true := by decide +kernel
  have w787 : testBlock 188161 189027 1130680 1057821 1117412 1031849 17 2305341103 = true := by decide +kernel
  have w788 : testBlock 189027 189605 1117412 1031849 1050029 966435 17 2300054247 = true := by decide +kernel
  have w789 : testBlock 189605 190185 1050029 966435 998812 918998 17 2296545779 = true := by decide +kernel
  have w790 : testBlock 190185 190766 998812 918998 1021003 934659 17 2293041261 = true := by decide +kernel
  have w791 : testBlock 190766 191347 1021003 934659 1017913 936559 17 2289546736 = true := by decide +kernel
  have w792 : testBlock 191347 191929 1017913 936559 986322 924458 17 2286068140 = true := by decide +kernel
  have w793 : testBlock 191929 192513 986322 924458 993980 950234 17 2282599405 = true := by decide +kernel
  have w794 : testBlock 192513 193097 993980 950234 1030036 983960 17 2279134572 = true := by decide +kernel
  have w795 : testBlock 193097 193682 1030036 983960 997294 959744 17 2275685470 = true := by decide +kernel
  have w796 : testBlock 193682 194268 997294 959744 1029866 1004109 17 2272246114 = true := by decide +kernel
  have w797 : testBlock 194268 195148 1029866 1004109 1024756 1036361 17 2268816466 = true := by decide +kernel
  have w798 : testBlock 195148 196030 1024756 1036361 999700 1041609 17 2263695187 = true := by decide +kernel
  have w799 : testBlock 196030 196914 999700 1041609 1039380 1021858 17 2258596912 = true := by decide +kernel
  have w800 : testBlock 196914 197800 1039380 1021858 1061661 1021814 17 2253521484 = true := by decide +kernel
  have w801 : testBlock 197800 198688 1061661 1021814 1071158 1046882 17 2248468752 = true := by decide +kernel
  have w802 : testBlock 198688 199578 1071158 1046882 1120945 1140051 17 2243438563 = true := by decide +kernel
  have w803 : testBlock 199578 200470 1120945 1140051 1208733 1239313 17 2238430768 = true := by decide +kernel
  have w804 : testBlock 200470 201364 1208733 1239313 1246622 1295780 17 2233445219 = true := by decide +kernel
  have w805 : testBlock 201364 202260 1246622 1295780 1255248 1345116 17 2228481767 = true := by decide +kernel
  have w806 : testBlock 202260 203158 1255248 1345116 1225347 1310825 17 2223540266 = true := by decide +kernel
  have w807 : testBlock 203158 204058 1225347 1310825 1243688 1305543 17 2218620571 = true := by decide +kernel
  have w808 : testBlock 204058 204960 1243688 1305543 1320683 1379189 17 2213722540 = true := by decide +kernel
  have w809 : testBlock 204960 205864 1320683 1379189 1305142 1368719 17 2208846029 = true := by decide +kernel
  have w810 : testBlock 205864 206770 1305142 1368719 1320361 1368195 17 2203990897 = true := by decide +kernel
  have w811 : testBlock 206770 207678 1320361 1368195 1408080 1433604 17 2199157004 = true := by decide +kernel
  have w812 : testBlock 207678 208588 1408080 1433604 1389951 1416813 17 2194344212 = true := by decide +kernel
  have w813 : testBlock 208588 209500 1389951 1416813 1355624 1422310 17 2189552384 = true := by decide +kernel
  have w814 : testBlock 209500 210414 1355624 1422310 1392681 1451049 17 2184781382 = true := by decide +kernel
  have w815 : testBlock 210414 211330 1392681 1451049 1377617 1413856 17 2180031072 = true := by decide +kernel
  exact (join (join (join (join (join (block w768) (join (block w769) (block w770))) (join (block w771) (join (block w772) (block w773)))) (join (join (block w774) (join (block w775) (block w776))) (join (block w777) (join (block w778) (block w779))))) (join (join (join (block w780) (join (block w781) (block w782))) (join (block w783) (join (block w784) (block w785)))) (join (join (block w786) (join (block w787) (block w788))) (join (block w789) (join (block w790) (block w791)))))) (join (join (join (join (block w792) (join (block w793) (block w794))) (join (block w795) (join (block w796) (block w797)))) (join (join (block w798) (join (block w799) (block w800))) (join (block w801) (join (block w802) (block w803))))) (join (join (join (block w804) (join (block w805) (block w806))) (join (block w807) (join (block w808) (block w809)))) (join (join (block w810) (join (block w811) (block w812))) (join (block w813) (join (block w814) (block w815)))))))
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 14000 in
lemma group816 : Segment 211330 257650 1377617 1413856 1786271 1925864 := by
  have w816 : testBlock 211330 212248 1377617 1413856 1407919 1391760 17 2175301320 = true := by decide +kernel
  have w817 : testBlock 212248 213168 1407919 1391760 1348061 1357388 17 2170591993 = true := by decide +kernel
  have w818 : testBlock 213168 214090 1348061 1357388 1373439 1351555 17 2165902959 = true := by decide +kernel
  have w819 : testBlock 214090 215014 1373439 1351555 1374458 1374157 17 2161234088 = true := by decide +kernel
  have w820 : testBlock 215014 215940 1374458 1374157 1346712 1356577 17 2156585250 = true := by decide +kernel
  have w821 : testBlock 215940 216868 1346712 1356577 1368333 1397620 17 2151956318 = true := by decide +kernel
  have w822 : testBlock 216868 217798 1368333 1397620 1387632 1381230 17 2147347163 = true := by decide +kernel
  have w823 : testBlock 217798 218730 1387632 1381230 1362530 1364551 17 2142757659 = true := by decide +kernel
  have w824 : testBlock 218730 219664 1362530 1364551 1363040 1389895 17 2138187683 = true := by decide +kernel
  have w825 : testBlock 219664 220600 1363040 1389895 1437704 1439256 17 2133637109 = true := by decide +kernel
  have w826 : testBlock 220600 221538 1437704 1439256 1371833 1379694 17 2129105814 = true := by decide +kernel
  have w827 : testBlock 221538 222478 1371833 1379694 1375314 1399009 17 2124593677 = true := by decide +kernel
  have w828 : testBlock 222478 223420 1375314 1399009 1397927 1399279 17 2120100576 = true := by decide +kernel
  have w829 : testBlock 223420 224364 1397927 1399279 1363305 1356262 17 2115626392 = true := by decide +kernel
  have w830 : testBlock 224364 225310 1363305 1356262 1320072 1309204 17 2111171006 = true := by decide +kernel
  have w831 : testBlock 225310 226258 1320072 1309204 1366794 1348074 17 2106734300 = true := by decide +kernel
  have w832 : testBlock 226258 227208 1366794 1348074 1346048 1327608 17 2102316157 = true := by decide +kernel
  have w833 : testBlock 227208 228160 1346048 1327608 1386063 1356324 17 2097916460 = true := by decide +kernel
  have w834 : testBlock 228160 229114 1386063 1356324 1427957 1406891 17 2093535096 = true := by decide +kernel
  have w835 : testBlock 229114 230070 1427957 1406891 1448765 1430227 17 2089171950 = true := by decide +kernel
  have w836 : testBlock 230070 231028 1448765 1430227 1510127 1553400 17 2084826908 = true := by decide +kernel
  have w837 : testBlock 231028 231988 1510127 1553400 1623157 1639858 17 2080499859 = true := by decide +kernel
  have w838 : testBlock 231988 232950 1623157 1639858 1695540 1656764 17 2076190691 = true := by decide +kernel
  have w839 : testBlock 232950 233914 1695540 1656764 1731791 1681996 17 2071899294 = true := by decide +kernel
  have w840 : testBlock 233914 234880 1731791 1681996 1745639 1735696 17 2067625559 = true := by decide +kernel
  have w841 : testBlock 234880 235848 1745639 1735696 1668785 1667826 17 2063369377 = true := by decide +kernel
  have w842 : testBlock 235848 236818 1668785 1667826 1659507 1629321 17 2059130640 = true := by decide +kernel
  have w843 : testBlock 236818 237790 1659507 1629321 1713963 1664460 17 2054909242 = true := by decide +kernel
  have w844 : testBlock 237790 238764 1713963 1664460 1793178 1777374 17 2050705076 = true := by decide +kernel
  have w845 : testBlock 238764 239740 1793178 1777374 1802261 1809182 17 2046518038 = true := by decide +kernel
  have w846 : testBlock 239740 240718 1802261 1809182 1747595 1750622 17 2042348023 = true := by decide +kernel
  have w847 : testBlock 240718 241698 1747595 1750622 1745170 1734276 17 2038194929 = true := by decide +kernel
  have w848 : testBlock 241698 242680 1745170 1734276 1701530 1700701 17 2034058652 = true := by decide +kernel
  have w849 : testBlock 242680 243664 1701530 1700701 1724770 1724349 17 2029939090 = true := by decide +kernel
  have w850 : testBlock 243664 244650 1724770 1724349 1705273 1687220 17 2025836143 = true := by decide +kernel
  have w851 : testBlock 244650 245638 1705273 1687220 1736184 1682601 17 2021749712 = true := by decide +kernel
  have w852 : testBlock 245638 246628 1736184 1682601 1715166 1680561 17 2017679695 = true := by decide +kernel
  have w853 : testBlock 246628 247620 1715166 1680561 1649142 1645849 17 2013625996 = true := by decide +kernel
  have w854 : testBlock 247620 248614 1649142 1645849 1687058 1662489 17 2009588516 = true := by decide +kernel
  have w855 : testBlock 248614 249610 1687058 1662489 1710978 1698494 17 2005567158 = true := by decide +kernel
  have w856 : testBlock 249610 250608 1710978 1698494 1736597 1738823 17 2001561827 = true := by decide +kernel
  have w857 : testBlock 250608 251608 1736597 1738823 1740279 1770341 17 1997572426 = true := by decide +kernel
  have w858 : testBlock 251608 252610 1740279 1770341 1709325 1783488 17 1993598862 = true := by decide +kernel
  have w859 : testBlock 252610 253614 1709325 1783488 1720769 1812663 17 1989641040 = true := by decide +kernel
  have w860 : testBlock 253614 254620 1720769 1812663 1790615 1903597 17 1985698867 = true := by decide +kernel
  have w861 : testBlock 254620 255628 1790615 1903597 1836969 1958160 17 1981772251 = true := by decide +kernel
  have w862 : testBlock 255628 256638 1836969 1958160 1858379 1978465 17 1977861099 = true := by decide +kernel
  have w863 : testBlock 256638 257650 1858379 1978465 1786271 1925864 17 1973965322 = true := by decide +kernel
  exact (join (join (join (join (join (block w816) (join (block w817) (block w818))) (join (block w819) (join (block w820) (block w821)))) (join (join (block w822) (join (block w823) (block w824))) (join (block w825) (join (block w826) (block w827))))) (join (join (join (block w828) (join (block w829) (block w830))) (join (block w831) (join (block w832) (block w833)))) (join (join (block w834) (join (block w835) (block w836))) (join (block w837) (join (block w838) (block w839)))))) (join (join (join (join (block w840) (join (block w841) (block w842))) (join (block w843) (join (block w844) (block w845)))) (join (join (block w846) (join (block w847) (block w848))) (join (block w849) (join (block w850) (block w851))))) (join (join (join (block w852) (join (block w853) (block w854))) (join (block w855) (join (block w856) (block w857)))) (join (join (block w858) (join (block w859) (block w860))) (join (block w861) (join (block w862) (block w863)))))))
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 14000 in
lemma group864 : Segment 257650 308578 1786271 1925864 1824809 1985331 := by
  have w864 : testBlock 257650 258664 1786271 1925864 1805690 1973438 17 1970084828 = true := by decide +kernel
  have w865 : testBlock 258664 259680 1805690 1973438 1862789 2038471 17 1966219529 = true := by decide +kernel
  have w866 : testBlock 259680 260698 1862789 2038471 1919695 2093888 17 1962369335 = true := by decide +kernel
  have w867 : testBlock 260698 261718 1919695 2093888 1950783 2129909 17 1958534157 = true := by decide +kernel
  have w868 : testBlock 261718 262740 1950783 2129909 1930804 2100692 17 1954713910 = true := by decide +kernel
  have w869 : testBlock 262740 263764 1930804 2100692 1955336 2067184 18 1950908505 = true := by decide +kernel
  have w870 : testBlock 263764 264790 1955336 2067184 1956105 2074301 18 1947117857 = true := by decide +kernel
  have w871 : testBlock 264790 265818 1956105 2074301 1981188 2069157 18 1943341880 = true := by decide +kernel
  have w872 : testBlock 265818 266848 1981188 2069157 1946784 2030155 18 1939580490 = true := by decide +kernel
  have w873 : testBlock 266848 267880 1946784 2030155 1910219 1974183 18 1935833601 = true := by decide +kernel
  have w874 : testBlock 267880 268914 1910219 1974183 1915099 1991412 18 1932101131 = true := by decide +kernel
  have w875 : testBlock 268914 269950 1915099 1991412 1925301 1999534 18 1928382997 = true := by decide +kernel
  have w876 : testBlock 269950 270988 1925301 1999534 1923783 2048771 18 1924679116 = true := by decide +kernel
  have w877 : testBlock 270988 272028 1923783 2048771 1899895 2016323 18 1920989407 = true := by decide +kernel
  have w878 : testBlock 272028 273070 1899895 2016323 1870947 1953331 18 1917313789 = true := by decide +kernel
  have w879 : testBlock 273070 274114 1870947 1953331 1837512 1923152 18 1913652181 = true := by decide +kernel
  have w880 : testBlock 274114 275160 1837512 1923152 1864597 1959795 18 1910004504 = true := by decide +kernel
  have w881 : testBlock 275160 276208 1864597 1959795 1905266 1991540 18 1906370678 = true := by decide +kernel
  have w882 : testBlock 276208 277258 1905266 1991540 1882246 1948036 18 1902750625 = true := by decide +kernel
  have w883 : testBlock 277258 278310 1882246 1948036 1901929 1930700 18 1899144267 = true := by decide +kernel
  have w884 : testBlock 278310 279364 1901929 1930700 1880668 1935073 18 1895551526 = true := by decide +kernel
  have w885 : testBlock 279364 280420 1880668 1935073 1871447 1927414 18 1891972326 = true := by decide +kernel
  have w886 : testBlock 280420 281478 1871447 1927414 1886840 1953892 18 1888406590 = true := by decide +kernel
  have w887 : testBlock 281478 282538 1886840 1953892 1819851 1916719 18 1884854243 = true := by decide +kernel
  have w888 : testBlock 282538 283600 1819851 1916719 1733785 1805221 18 1881315210 = true := by decide +kernel
  have w889 : testBlock 283600 284664 1733785 1805221 1705426 1757538 18 1877789415 = true := by decide +kernel
  have w890 : testBlock 284664 285730 1705426 1757538 1819954 1828221 18 1874276785 = true := by decide +kernel
  have w891 : testBlock 285730 286798 1819954 1828221 1812075 1839782 18 1870777247 = true := by decide +kernel
  have w892 : testBlock 286798 287868 1812075 1839782 1790485 1832229 18 1867290728 = true := by decide +kernel
  have w893 : testBlock 287868 288940 1790485 1832229 1722285 1751883 18 1863817154 = true := by decide +kernel
  have w894 : testBlock 288940 290014 1722285 1751883 1697686 1749386 18 1860356456 = true := by decide +kernel
  have w895 : testBlock 290014 291090 1697686 1749386 1730262 1807717 18 1856908560 = true := by decide +kernel
  have w896 : testBlock 291090 292168 1730262 1807717 1755431 1870200 18 1853473396 = true := by decide +kernel
  have w897 : testBlock 292168 293248 1755431 1870200 1739460 1853403 18 1850050895 = true := by decide +kernel
  have w898 : testBlock 293248 294330 1739460 1853403 1724449 1844519 18 1846640986 = true := by decide +kernel
  have w899 : testBlock 294330 295414 1724449 1844519 1783956 1904449 18 1843243600 = true := by decide +kernel
  have w900 : testBlock 295414 296500 1783956 1904449 1808305 1955214 18 1839858668 = true := by decide +kernel
  have w901 : testBlock 296500 297588 1808305 1955214 1862891 2007366 18 1836486123 = true := by decide +kernel
  have w902 : testBlock 297588 298678 1862891 2007366 1865616 2047878 18 1833125896 = true := by decide +kernel
  have w903 : testBlock 298678 299770 1865616 2047878 1830329 2018995 18 1829777920 = true := by decide +kernel
  have w904 : testBlock 299770 300864 1830329 2018995 1854887 2045915 18 1826442128 = true := by decide +kernel
  have w905 : testBlock 300864 301960 1854887 2045915 1917799 2075995 18 1823118455 = true := by decide +kernel
  have w906 : testBlock 301960 303058 1917799 2075995 1881051 2058962 18 1819806834 = true := by decide +kernel
  have w907 : testBlock 303058 304158 1881051 2058962 1803756 1999908 18 1816507199 = true := by decide +kernel
  have w908 : testBlock 304158 305260 1803756 1999908 1812954 1986799 18 1813219487 = true := by decide +kernel
  have w909 : testBlock 305260 306364 1812954 1986799 1838101 1999564 18 1809943633 = true := by decide +kernel
  have w910 : testBlock 306364 307470 1838101 1999564 1898136 2041140 18 1806679573 = true := by decide +kernel
  have w911 : testBlock 307470 308578 1898136 2041140 1824809 1985331 18 1803427243 = true := by decide +kernel
  exact (join (join (join (join (join (block w864) (join (block w865) (block w866))) (join (block w867) (join (block w868) (block w869)))) (join (join (block w870) (join (block w871) (block w872))) (join (block w873) (join (block w874) (block w875))))) (join (join (join (block w876) (join (block w877) (block w878))) (join (block w879) (join (block w880) (block w881)))) (join (join (block w882) (join (block w883) (block w884))) (join (block w885) (join (block w886) (block w887)))))) (join (join (join (join (block w888) (join (block w889) (block w890))) (join (block w891) (join (block w892) (block w893)))) (join (join (block w894) (join (block w895) (block w896))) (join (block w897) (join (block w898) (block w899))))) (join (join (join (block w900) (join (block w901) (block w902))) (join (block w903) (join (block w904) (block w905)))) (join (join (block w906) (join (block w907) (block w908))) (join (block w909) (join (block w910) (block w911)))))))
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 14000 in
lemma group912 : Segment 308578 364114 1824809 1985331 2285559 2377912 := by
  have w912 : testBlock 308578 309688 1824809 1985331 1799167 1987880 18 1800186581 = true := by decide +kernel
  have w913 : testBlock 309688 310800 1799167 1987880 1848414 2023562 18 1796957523 = true := by decide +kernel
  have w914 : testBlock 310800 311914 1848414 2023562 1891661 2028925 18 1793740008 = true := by decide +kernel
  have w915 : testBlock 311914 313030 1891661 2028925 1933957 2083500 18 1790533974 = true := by decide +kernel
  have w916 : testBlock 313030 314148 1933957 2083500 1934066 2107936 18 1787339360 = true := by decide +kernel
  have w917 : testBlock 314148 315268 1934066 2107936 1946410 2105794 18 1784156105 = true := by decide +kernel
  have w918 : testBlock 315268 316390 1946410 2105794 1902021 2047165 18 1780984148 = true := by decide +kernel
  have w919 : testBlock 316390 317514 1902021 2047165 1887181 2009343 18 1777823431 = true := by decide +kernel
  have w920 : testBlock 317514 318640 1887181 2009343 1930969 2054562 18 1774673892 = true := by decide +kernel
  have w921 : testBlock 318640 319768 1930969 2054562 1932344 2084330 18 1771535474 = true := by decide +kernel
  have w922 : testBlock 319768 320898 1932344 2084330 1935530 2049815 18 1768408117 = true := by decide +kernel
  have w923 : testBlock 320898 322030 1935530 2049815 2029302 2096538 18 1765291763 = true := by decide +kernel
  have w924 : testBlock 322030 323164 2029302 2096538 1968776 1994054 18 1762186354 = true := by decide +kernel
  have w925 : testBlock 323164 324300 1968776 1994054 1968924 1965464 18 1759091833 = true := by decide +kernel
  have w926 : testBlock 324300 325438 1968924 1965464 1939282 1986191 18 1756008143 = true := by decide +kernel
  have w927 : testBlock 325438 326578 1939282 1986191 1962875 1976928 18 1752935227 = true := by decide +kernel
  have w928 : testBlock 326578 327720 1962875 1976928 1909955 1930792 18 1749873029 = true := by decide +kernel
  have w929 : testBlock 327720 328864 1909955 1930792 1932877 1940170 18 1746821493 = true := by decide +kernel
  have w930 : testBlock 328864 330010 1932877 1940170 1906842 1964641 18 1743780563 = true := by decide +kernel
  have w931 : testBlock 330010 331158 1906842 1964641 1901843 1988400 18 1740750184 = true := by decide +kernel
  have w932 : testBlock 331158 332308 1901843 1988400 1789553 1871363 18 1737730302 = true := by decide +kernel
  have w933 : testBlock 332308 333460 1789553 1871363 1825894 1874119 18 1734720863 = true := by decide +kernel
  have w934 : testBlock 333460 334614 1825894 1874119 1935071 1925336 18 1731721811 = true := by decide +kernel
  have w935 : testBlock 334614 335770 1935071 1925336 1987671 1942623 18 1728733094 = true := by decide +kernel
  have w936 : testBlock 335770 336928 1987671 1942623 2019805 1999980 18 1725754659 = true := by decide +kernel
  have w937 : testBlock 336928 338088 2019805 1999980 2079589 2065557 18 1722786452 = true := by decide +kernel
  have w938 : testBlock 338088 339250 2079589 2065557 2095315 2080139 18 1719828421 = true := by decide +kernel
  have w939 : testBlock 339250 340414 2095315 2080139 2130094 2102342 18 1716880515 = true := by decide +kernel
  have w940 : testBlock 340414 341580 2130094 2102342 2241251 2203843 18 1713942680 = true := by decide +kernel
  have w941 : testBlock 341580 342748 2241251 2203843 2234344 2188663 18 1711014866 = true := by decide +kernel
  have w942 : testBlock 342748 343918 2234344 2188663 2232304 2207808 18 1708097021 = true := by decide +kernel
  have w943 : testBlock 343918 345090 2232304 2207808 2206069 2222801 18 1705189095 = true := by decide +kernel
  have w944 : testBlock 345090 346264 2206069 2222801 2196360 2224344 18 1702291038 = true := by decide +kernel
  have w945 : testBlock 346264 347440 2196360 2224344 2161663 2186784 18 1699402798 = true := by decide +kernel
  have w946 : testBlock 347440 348618 2161663 2186784 2188837 2220512 18 1696524328 = true := by decide +kernel
  have w947 : testBlock 348618 349798 2188837 2220512 2224974 2236229 18 1693655576 = true := by decide +kernel
  have w948 : testBlock 349798 350980 2224974 2236229 2299185 2318509 18 1690796495 = true := by decide +kernel
  have w949 : testBlock 350980 352164 2299185 2318509 2314772 2341924 18 1687947035 = true := by decide +kernel
  have w950 : testBlock 352164 353350 2314772 2341924 2232019 2272515 18 1685107148 = true := by decide +kernel
  have w951 : testBlock 353350 354538 2232019 2272515 2274912 2303953 18 1682276786 = true := by decide +kernel
  have w952 : testBlock 354538 355728 2274912 2303953 2233538 2262750 18 1679455901 = true := by decide +kernel
  have w953 : testBlock 355728 356920 2233538 2262750 2184108 2254777 18 1676644446 = true := by decide +kernel
  have w954 : testBlock 356920 358114 2184108 2254777 2163527 2289436 18 1673842373 = true := by decide +kernel
  have w955 : testBlock 358114 359310 2163527 2289436 2214730 2329603 18 1671049636 = true := by decide +kernel
  have w956 : testBlock 359310 360508 2214730 2329603 2176742 2283896 18 1668266188 = true := by decide +kernel
  have w957 : testBlock 360508 361708 2176742 2283896 2213861 2300161 18 1665491983 = true := by decide +kernel
  have w958 : testBlock 361708 362910 2213861 2300161 2280590 2352776 18 1662726976 = true := by decide +kernel
  have w959 : testBlock 362910 364114 2280590 2352776 2285559 2377912 18 1659971120 = true := by decide +kernel
  exact (join (join (join (join (join (block w912) (join (block w913) (block w914))) (join (block w915) (join (block w916) (block w917)))) (join (join (block w918) (join (block w919) (block w920))) (join (block w921) (join (block w922) (block w923))))) (join (join (join (block w924) (join (block w925) (block w926))) (join (block w927) (join (block w928) (block w929)))) (join (join (block w930) (join (block w931) (block w932))) (join (block w933) (join (block w934) (block w935)))))) (join (join (join (join (block w936) (join (block w937) (block w938))) (join (block w939) (join (block w940) (block w941)))) (join (join (block w942) (join (block w943) (block w944))) (join (block w945) (join (block w946) (block w947))))) (join (join (join (block w948) (join (block w949) (block w950))) (join (block w951) (join (block w952) (block w953)))) (join (join (block w954) (join (block w955) (block w956))) (join (block w957) (join (block w958) (block w959)))))))
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 14000 in
lemma group960 : Segment 364114 424258 2285559 2377912 2298454 2237300 := by
  have w960 : testBlock 364114 365320 2285559 2377912 2301060 2399462 18 1657224370 = true := by decide +kernel
  have w961 : testBlock 365320 366528 2301060 2399462 2313255 2433405 18 1654486681 = true := by decide +kernel
  have w962 : testBlock 366528 367738 2313255 2433405 2299718 2394657 18 1651758009 = true := by decide +kernel
  have w963 : testBlock 367738 368950 2299718 2394657 2324429 2405371 18 1649038309 = true := by decide +kernel
  have w964 : testBlock 368950 370164 2324429 2405371 2279610 2390294 18 1646327538 = true := by decide +kernel
  have w965 : testBlock 370164 371380 2279610 2390294 2214141 2358809 18 1643625650 = true := by decide +kernel
  have w966 : testBlock 371380 372598 2214141 2358809 2226532 2411136 18 1640932603 = true := by decide +kernel
  have w967 : testBlock 372598 373818 2226532 2411136 2204864 2359351 18 1638248354 = true := by decide +kernel
  have w968 : testBlock 373818 375040 2204864 2359351 2211241 2347907 18 1635572859 = true := by decide +kernel
  have w969 : testBlock 375040 376264 2211241 2347907 2213392 2367357 18 1632906075 = true := by decide +kernel
  have w970 : testBlock 376264 377490 2213392 2367357 2221952 2403593 18 1630247961 = true := by decide +kernel
  have w971 : testBlock 377490 378718 2221952 2403593 2123295 2311985 18 1627598475 = true := by decide +kernel
  have w972 : testBlock 378718 379948 2123295 2311985 2129334 2332623 18 1624957573 = true := by decide +kernel
  have w973 : testBlock 379948 381180 2129334 2332623 2136456 2331585 18 1622325216 = true := by decide +kernel
  have w974 : testBlock 381180 382414 2136456 2331585 2154858 2340968 18 1619701361 = true := by decide +kernel
  have w975 : testBlock 382414 383650 2154858 2340968 2161586 2335713 18 1617085967 = true := by decide +kernel
  have w976 : testBlock 383650 384888 2161586 2335713 2227655 2372215 18 1614478993 = true := by decide +kernel
  have w977 : testBlock 384888 386128 2227655 2372215 2237042 2345828 18 1611880400 = true := by decide +kernel
  have w978 : testBlock 386128 387370 2237042 2345828 2190529 2315616 18 1609290146 = true := by decide +kernel
  have w979 : testBlock 387370 388614 2190529 2315616 2217472 2324071 18 1606708192 = true := by decide +kernel
  have w980 : testBlock 388614 389860 2217472 2324071 2284714 2388879 18 1604134498 = true := by decide +kernel
  have w981 : testBlock 389860 391108 2284714 2388879 2341127 2463714 18 1601569024 = true := by decide +kernel
  have w982 : testBlock 391108 392358 2341127 2463714 2323216 2441238 18 1599011732 = true := by decide +kernel
  have w983 : testBlock 392358 393610 2323216 2441238 2267279 2360268 18 1596462581 = true := by decide +kernel
  have w984 : testBlock 393610 394864 2267279 2360268 2199874 2313856 18 1593921534 = true := by decide +kernel
  have w985 : testBlock 394864 396120 2199874 2313856 2245736 2376853 18 1591388552 = true := by decide +kernel
  have w986 : testBlock 396120 397378 2245736 2376853 2277952 2387057 18 1588863596 = true := by decide +kernel
  have w987 : testBlock 397378 398638 2277952 2387057 2300005 2392674 18 1586346629 = true := by decide +kernel
  have w988 : testBlock 398638 399900 2300005 2392674 2289825 2373864 18 1583837612 = true := by decide +kernel
  have w989 : testBlock 399900 401164 2289825 2373864 2294527 2318053 18 1581336509 = true := by decide +kernel
  have w990 : testBlock 401164 402430 2294527 2318053 2326804 2343903 18 1578843281 = true := by decide +kernel
  have w991 : testBlock 402430 403698 2326804 2343903 2329927 2330529 18 1576357893 = true := by decide +kernel
  have w992 : testBlock 403698 404968 2329927 2330529 2440725 2482281 18 1573880306 = true := by decide +kernel
  have w993 : testBlock 404968 406240 2440725 2482281 2395033 2473600 18 1571410484 = true := by decide +kernel
  have w994 : testBlock 406240 407514 2395033 2473600 2331448 2397655 18 1568948391 = true := by decide +kernel
  have w995 : testBlock 407514 408790 2331448 2397655 2301135 2355261 18 1566493991 = true := by decide +kernel
  have w996 : testBlock 408790 410068 2301135 2355261 2331052 2367101 18 1564047247 = true := by decide +kernel
  have w997 : testBlock 410068 411348 2331052 2367101 2369771 2373382 18 1561608125 = true := by decide +kernel
  have w998 : testBlock 411348 412630 2369771 2373382 2364962 2345135 18 1559176588 = true := by decide +kernel
  have w999 : testBlock 412630 413914 2364962 2345135 2324308 2322155 18 1556752601 = true := by decide +kernel
  have w1000 : testBlock 413914 415200 2324308 2322155 2347654 2294884 18 1554336129 = true := by decide +kernel
  have w1001 : testBlock 415200 416488 2347654 2294884 2348695 2277948 18 1551927138 = true := by decide +kernel
  have w1002 : testBlock 416488 417778 2348695 2277948 2411680 2342011 18 1549525592 = true := by decide +kernel
  have w1003 : testBlock 417778 419070 2411680 2342011 2448415 2377827 18 1547131457 = true := by decide +kernel
  have w1004 : testBlock 419070 420364 2448415 2377827 2439824 2335407 18 1544744700 = true := by decide +kernel
  have w1005 : testBlock 420364 421660 2439824 2335407 2418494 2343302 18 1542365286 = true := by decide +kernel
  have w1006 : testBlock 421660 422958 2418494 2343302 2344226 2278785 18 1539993180 = true := by decide +kernel
  have w1007 : testBlock 422958 424258 2344226 2278785 2298454 2237300 18 1537628351 = true := by decide +kernel
  exact (join (join (join (join (join (block w960) (join (block w961) (block w962))) (join (block w963) (join (block w964) (block w965)))) (join (join (block w966) (join (block w967) (block w968))) (join (block w969) (join (block w970) (block w971))))) (join (join (join (block w972) (join (block w973) (block w974))) (join (block w975) (join (block w976) (block w977)))) (join (join (block w978) (join (block w979) (block w980))) (join (block w981) (join (block w982) (block w983)))))) (join (join (join (join (block w984) (join (block w985) (block w986))) (join (block w987) (join (block w988) (block w989)))) (join (join (block w990) (join (block w991) (block w992))) (join (block w993) (join (block w994) (block w995))))) (join (join (join (block w996) (join (block w997) (block w998))) (join (block w999) (join (block w1000) (block w1001)))) (join (join (block w1002) (join (block w1003) (block w1004))) (join (block w1005) (join (block w1006) (block w1007)))))))
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 14000 in
lemma group1008 : Segment 424258 489010 2298454 2237300 2307642 2146292 := by
  have w1008 : testBlock 424258 425560 2298454 2237300 2342572 2271787 18 1535270764 = true := by decide +kernel
  have w1009 : testBlock 425560 426864 2342572 2271787 2304064 2243466 18 1532920386 = true := by decide +kernel
  have w1010 : testBlock 426864 428170 2304064 2243466 2314451 2268308 18 1530577184 = true := by decide +kernel
  have w1011 : testBlock 428170 429478 2314451 2268308 2317781 2297944 18 1528241125 = true := by decide +kernel
  have w1012 : testBlock 429478 430788 2317781 2297944 2293813 2289791 18 1525912177 = true := by decide +kernel
  have w1013 : testBlock 430788 432100 2293813 2289791 2291585 2283424 18 1523590308 = true := by decide +kernel
  have w1014 : testBlock 432100 433414 2291585 2283424 2278963 2265569 18 1521275485 = true := by decide +kernel
  have w1015 : testBlock 433414 434730 2278963 2265569 2275033 2281666 18 1518967676 = true := by decide +kernel
  have w1016 : testBlock 434730 436048 2275033 2281666 2209229 2239578 18 1516666849 = true := by decide +kernel
  have w1017 : testBlock 436048 437368 2209229 2239578 2271677 2288996 18 1514372974 = true := by decide +kernel
  have w1018 : testBlock 437368 438690 2271677 2288996 2204529 2253917 18 1512086018 = true := by decide +kernel
  have w1019 : testBlock 438690 440014 2204529 2253917 2217491 2227997 18 1509805950 = true := by decide +kernel
  have w1020 : testBlock 440014 441340 2217491 2227997 2157073 2166913 18 1507532739 = true := by decide +kernel
  have w1021 : testBlock 441340 442668 2157073 2166913 2148799 2179475 18 1505266355 = true := by decide +kernel
  have w1022 : testBlock 442668 443998 2148799 2179475 2139085 2138574 18 1503006766 = true := by decide +kernel
  have w1023 : testBlock 443998 445330 2139085 2138574 2140250 2171134 18 1500753943 = true := by decide +kernel
  have w1024 : testBlock 445330 446664 2140250 2171134 2138692 2157942 18 1498507854 = true := by decide +kernel
  have w1025 : testBlock 446664 448000 2138692 2157942 2122593 2181242 18 1496268470 = true := by decide +kernel
  have w1026 : testBlock 448000 449338 2122593 2181242 2089239 2166694 18 1494035761 = true := by decide +kernel
  have w1027 : testBlock 449338 450678 2089239 2166694 2101972 2187626 18 1491809697 = true := by decide +kernel
  have w1028 : testBlock 450678 452020 2101972 2187626 2101265 2204285 18 1489590249 = true := by decide +kernel
  have w1029 : testBlock 452020 453364 2101265 2204285 2171356 2261188 18 1487377387 = true := by decide +kernel
  have w1030 : testBlock 453364 454710 2171356 2261188 2171883 2241653 18 1485171081 = true := by decide +kernel
  have w1031 : testBlock 454710 456058 2171883 2241653 2144656 2190386 18 1482971303 = true := by decide +kernel
  have w1032 : testBlock 456058 457408 2144656 2190386 2168671 2184338 18 1480778025 = true := by decide +kernel
  have w1033 : testBlock 457408 458760 2168671 2184338 2175120 2220655 18 1478591216 = true := by decide +kernel
  have w1034 : testBlock 458760 460114 2175120 2220655 2160784 2198277 18 1476410849 = true := by decide +kernel
  have w1035 : testBlock 460114 461470 2160784 2198277 2225910 2250352 18 1474236895 = true := by decide +kernel
  have w1036 : testBlock 461470 462828 2225910 2250352 2226234 2234272 18 1472069326 = true := by decide +kernel
  have w1037 : testBlock 462828 464188 2226234 2234272 2226961 2227575 18 1469908115 = true := by decide +kernel
  have w1038 : testBlock 464188 465550 2226961 2227575 2219446 2208440 18 1467753232 = true := by decide +kernel
  have w1039 : testBlock 465550 466914 2219446 2208440 2211670 2170213 18 1465604650 = true := by decide +kernel
  have w1040 : testBlock 466914 468280 2211670 2170213 2234046 2162224 18 1463462343 = true := by decide +kernel
  have w1041 : testBlock 468280 469648 2234046 2162224 2298607 2239569 18 1461326281 = true := by decide +kernel
  have w1042 : testBlock 469648 471018 2298607 2239569 2326789 2249782 18 1459196439 = true := by decide +kernel
  have w1043 : testBlock 471018 472390 2326789 2249782 2331126 2248613 18 1457072789 = true := by decide +kernel
  have w1044 : testBlock 472390 473764 2331126 2248613 2234182 2154325 18 1454955304 = true := by decide +kernel
  have w1045 : testBlock 473764 475140 2234182 2154325 2190340 2087469 18 1452843957 = true := by decide +kernel
  have w1046 : testBlock 475140 476518 2190340 2087469 2248196 2073888 18 1450738722 = true := by decide +kernel
  have w1047 : testBlock 476518 477898 2248196 2073888 2310825 2108095 18 1448639573 = true := by decide +kernel
  have w1048 : testBlock 477898 479280 2310825 2108095 2308077 2101207 18 1446546482 = true := by decide +kernel
  have w1049 : testBlock 479280 480664 2308077 2101207 2321126 2142271 18 1444459424 = true := by decide +kernel
  have w1050 : testBlock 480664 482050 2321126 2142271 2326633 2158236 18 1442378372 = true := by decide +kernel
  have w1051 : testBlock 482050 483438 2326633 2158236 2318512 2125034 18 1440303302 = true := by decide +kernel
  have w1052 : testBlock 483438 484828 2318512 2125034 2292044 2114592 18 1438234186 = true := by decide +kernel
  have w1053 : testBlock 484828 486220 2292044 2114592 2299992 2103126 18 1436171001 = true := by decide +kernel
  have w1054 : testBlock 486220 487614 2299992 2103126 2314418 2162895 18 1434113719 = true := by decide +kernel
  have w1055 : testBlock 487614 489010 2314418 2162895 2307642 2146292 18 1432062316 = true := by decide +kernel
  exact (join (join (join (join (join (block w1008) (join (block w1009) (block w1010))) (join (block w1011) (join (block w1012) (block w1013)))) (join (join (block w1014) (join (block w1015) (block w1016))) (join (block w1017) (join (block w1018) (block w1019))))) (join (join (join (block w1020) (join (block w1021) (block w1022))) (join (block w1023) (join (block w1024) (block w1025)))) (join (join (block w1026) (join (block w1027) (block w1028))) (join (block w1029) (join (block w1030) (block w1031)))))) (join (join (join (join (block w1032) (join (block w1033) (block w1034))) (join (block w1035) (join (block w1036) (block w1037)))) (join (join (block w1038) (join (block w1039) (block w1040))) (join (block w1041) (join (block w1042) (block w1043))))) (join (join (join (block w1044) (join (block w1045) (block w1046))) (join (block w1047) (join (block w1048) (block w1049)))) (join (join (block w1050) (join (block w1051) (block w1052))) (join (block w1053) (join (block w1054) (block w1055)))))))
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 14000 in
lemma group1056 : Segment 489010 558370 2307642 2146292 2401571 2141179 := by
  have w1056 : testBlock 489010 490408 2307642 2146292 2279478 2116499 18 1430016767 = true := by decide +kernel
  have w1057 : testBlock 490408 491808 2279478 2116499 2325263 2168153 18 1427977047 = true := by decide +kernel
  have w1058 : testBlock 491808 493210 2325263 2168153 2333465 2175538 18 1425943131 = true := by decide +kernel
  have w1059 : testBlock 493210 494614 2333465 2175538 2323444 2177973 18 1423914994 = true := by decide +kernel
  have w1060 : testBlock 494614 496020 2323444 2177973 2362803 2189337 18 1421892611 = true := by decide +kernel
  have w1061 : testBlock 496020 497428 2362803 2189337 2296661 2143140 18 1419875959 = true := by decide +kernel
  have w1062 : testBlock 497428 498838 2296661 2143140 2272868 2108975 18 1417865013 = true := by decide +kernel
  have w1063 : testBlock 498838 500250 2272868 2108975 2301188 2115704 18 1415859748 = true := by decide +kernel
  have w1064 : testBlock 500250 501664 2301188 2115704 2342516 2133947 18 1413860141 = true := by decide +kernel
  have w1065 : testBlock 501664 503080 2342516 2133947 2421671 2210133 18 1411866168 = true := by decide +kernel
  have w1066 : testBlock 503080 504498 2421671 2210133 2396112 2235209 18 1409877805 = true := by decide +kernel
  have w1067 : testBlock 504498 505918 2396112 2235209 2457607 2318661 18 1407895029 = true := by decide +kernel
  have w1068 : testBlock 505918 507340 2457607 2318661 2422484 2272763 18 1405917815 = true := by decide +kernel
  have w1069 : testBlock 507340 508764 2422484 2272763 2443062 2241538 18 1403946141 = true := by decide +kernel
  have w1070 : testBlock 508764 510190 2443062 2241538 2402241 2183980 18 1401979984 = true := by decide +kernel
  have w1071 : testBlock 510190 511618 2402241 2183980 2449918 2236267 18 1400019320 = true := by decide +kernel
  have w1072 : testBlock 511618 513048 2449918 2236267 2467424 2227153 18 1398064126 = true := by decide +kernel
  have w1073 : testBlock 513048 514480 2467424 2227153 2480035 2226354 18 1396114380 = true := by decide +kernel
  have w1074 : testBlock 514480 515914 2480035 2226354 2479151 2246040 18 1394170059 = true := by decide +kernel
  have w1075 : testBlock 515914 517350 2479151 2246040 2520592 2263629 18 1392231140 = true := by decide +kernel
  have w1076 : testBlock 517350 518788 2520592 2263629 2560101 2283299 18 1390297600 = true := by decide +kernel
  have w1077 : testBlock 518788 520228 2560101 2283299 2588822 2291773 18 1388369418 = true := by decide +kernel
  have w1078 : testBlock 520228 521670 2588822 2291773 2584570 2258685 18 1386446572 = true := by decide +kernel
  have w1079 : testBlock 521670 523114 2584570 2258685 2587468 2249381 18 1384529038 = true := by decide +kernel
  have w1080 : testBlock 523114 524560 2587468 2249381 2603279 2294286 18 1382616796 = true := by decide +kernel
  have w1081 : testBlock 524560 526008 2603279 2294286 2597329 2305825 19 1380709823 = true := by decide +kernel
  have w1082 : testBlock 526008 527458 2597329 2305825 2559945 2255925 19 1378808097 = true := by decide +kernel
  have w1083 : testBlock 527458 528910 2559945 2255925 2604128 2306131 19 1376911598 = true := by decide +kernel
  have w1084 : testBlock 528910 530364 2604128 2306131 2587135 2277453 19 1375020303 = true := by decide +kernel
  have w1085 : testBlock 530364 531820 2587135 2277453 2622920 2327891 19 1373134191 = true := by decide +kernel
  have w1086 : testBlock 531820 533278 2622920 2327891 2597276 2310541 19 1371253241 = true := by decide +kernel
  have w1087 : testBlock 533278 534738 2597276 2310541 2538704 2286852 19 1369377432 = true := by decide +kernel
  have w1088 : testBlock 534738 536200 2538704 2286852 2532754 2280800 19 1367506742 = true := by decide +kernel
  have w1089 : testBlock 536200 537664 2532754 2280800 2487578 2220800 19 1365641151 = true := by decide +kernel
  have w1090 : testBlock 537664 539130 2487578 2220800 2522509 2263921 19 1363780638 = true := by decide +kernel
  have w1091 : testBlock 539130 540598 2522509 2263921 2481135 2205809 19 1361925183 = true := by decide +kernel
  have w1092 : testBlock 540598 542068 2481135 2205809 2500289 2238037 19 1360074764 = true := by decide +kernel
  have w1093 : testBlock 542068 543540 2500289 2238037 2511836 2252338 19 1358229362 = true := by decide +kernel
  have w1094 : testBlock 543540 545014 2511836 2252338 2491357 2264571 19 1356388955 = true := by decide +kernel
  have w1095 : testBlock 545014 546490 2491357 2264571 2453054 2204037 19 1354553525 = true := by decide +kernel
  have w1096 : testBlock 546490 547968 2453054 2204037 2467411 2220140 19 1352723049 = true := by decide +kernel
  have w1097 : testBlock 547968 549448 2467411 2220140 2421712 2195767 19 1350897510 = true := by decide +kernel
  have w1098 : testBlock 549448 550930 2421712 2195767 2397003 2167951 19 1349076886 = true := by decide +kernel
  have w1099 : testBlock 550930 552414 2397003 2167951 2436701 2187597 19 1347261157 = true := by decide +kernel
  have w1100 : testBlock 552414 553900 2436701 2187597 2416874 2177073 19 1345450305 = true := by decide +kernel
  have w1101 : testBlock 553900 555388 2416874 2177073 2435710 2188278 19 1343644310 = true := by decide +kernel
  have w1102 : testBlock 555388 556878 2435710 2188278 2403220 2151503 19 1341843151 = true := by decide +kernel
  have w1103 : testBlock 556878 558370 2403220 2151503 2401571 2141179 19 1340046810 = true := by decide +kernel
  exact (join (join (join (join (join (block w1056) (join (block w1057) (block w1058))) (join (block w1059) (join (block w1060) (block w1061)))) (join (join (block w1062) (join (block w1063) (block w1064))) (join (block w1065) (join (block w1066) (block w1067))))) (join (join (join (block w1068) (join (block w1069) (block w1070))) (join (block w1071) (join (block w1072) (block w1073)))) (join (join (block w1074) (join (block w1075) (block w1076))) (join (block w1077) (join (block w1078) (block w1079)))))) (join (join (join (join (block w1080) (join (block w1081) (block w1082))) (join (block w1083) (join (block w1084) (block w1085)))) (join (join (block w1086) (join (block w1087) (block w1088))) (join (block w1089) (join (block w1090) (block w1091))))) (join (join (join (block w1092) (join (block w1093) (block w1094))) (join (block w1095) (join (block w1096) (block w1097)))) (join (join (block w1098) (join (block w1099) (block w1100))) (join (block w1101) (join (block w1102) (block w1103)))))))
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 14000 in
lemma group1104 : Segment 558370 632338 2401571 2141179 2874401 2560897 := by
  have w1104 : testBlock 558370 559864 2401571 2141179 2446910 2154717 19 1338255268 = true := by decide +kernel
  have w1105 : testBlock 559864 561360 2446910 2154717 2455259 2167578 19 1336468504 = true := by decide +kernel
  have w1106 : testBlock 561360 562858 2455259 2167578 2481838 2196071 19 1334686501 = true := by decide +kernel
  have w1107 : testBlock 562858 564358 2481838 2196071 2491085 2219668 19 1332909239 = true := by decide +kernel
  have w1108 : testBlock 564358 565860 2491085 2219668 2499748 2247398 19 1331136699 = true := by decide +kernel
  have w1109 : testBlock 565860 567364 2499748 2247398 2483906 2261514 19 1329368863 = true := by decide +kernel
  have w1110 : testBlock 567364 568870 2483906 2261514 2481508 2286569 19 1327605711 = true := by decide +kernel
  have w1111 : testBlock 568870 570378 2481508 2286569 2448182 2276877 19 1325847226 = true := by decide +kernel
  have w1112 : testBlock 570378 571888 2448182 2276877 2458643 2272238 19 1324093388 = true := by decide +kernel
  have w1113 : testBlock 571888 573400 2458643 2272238 2449391 2247493 19 1322344179 = true := by decide +kernel
  have w1114 : testBlock 573400 574914 2449391 2247493 2463335 2302639 19 1320599582 = true := by decide +kernel
  have w1115 : testBlock 574914 576430 2463335 2302639 2513645 2331016 19 1318859578 = true := by decide +kernel
  have w1116 : testBlock 576430 577948 2513645 2331016 2480627 2324416 19 1317124148 = true := by decide +kernel
  have w1117 : testBlock 577948 579468 2480627 2324416 2524098 2376562 19 1315393275 = true := by decide +kernel
  have w1118 : testBlock 579468 580990 2524098 2376562 2515937 2388115 19 1313666941 = true := by decide +kernel
  have w1119 : testBlock 580990 582514 2515937 2388115 2566851 2415251 19 1311945128 = true := by decide +kernel
  have w1120 : testBlock 582514 584040 2566851 2415251 2598730 2448449 19 1310227819 = true := by decide +kernel
  have w1121 : testBlock 584040 585568 2598730 2448449 2585705 2451819 19 1308514995 = true := by decide +kernel
  have w1122 : testBlock 585568 587098 2585705 2451819 2591374 2478867 19 1306806639 = true := by decide +kernel
  have w1123 : testBlock 587098 588630 2591374 2478867 2565370 2480696 19 1305102734 = true := by decide +kernel
  have w1124 : testBlock 588630 590164 2565370 2480696 2542239 2424612 19 1303403262 = true := by decide +kernel
  have w1125 : testBlock 590164 591700 2542239 2424612 2531521 2387541 19 1301708207 = true := by decide +kernel
  have w1126 : testBlock 591700 593238 2531521 2387541 2544211 2393717 19 1300017550 = true := by decide +kernel
  have w1127 : testBlock 593238 594778 2544211 2393717 2581336 2407181 19 1298331275 = true := by decide +kernel
  have w1128 : testBlock 594778 596320 2581336 2407181 2635315 2462839 19 1296649365 = true := by decide +kernel
  have w1129 : testBlock 596320 597864 2635315 2462839 2718165 2541443 19 1294971803 = true := by decide +kernel
  have w1130 : testBlock 597864 599410 2718165 2541443 2712903 2549565 19 1293298572 = true := by decide +kernel
  have w1131 : testBlock 599410 600958 2712903 2549565 2783455 2599750 19 1291629656 = true := by decide +kernel
  have w1132 : testBlock 600958 602508 2783455 2599750 2822287 2627537 19 1289965037 = true := by decide +kernel
  have w1133 : testBlock 602508 604060 2822287 2627537 2799359 2549519 19 1288304699 = true := by decide +kernel
  have w1134 : testBlock 604060 605614 2799359 2549519 2866742 2610535 19 1286648626 = true := by decide +kernel
  have w1135 : testBlock 605614 607170 2866742 2610535 2878964 2650088 19 1284996802 = true := by decide +kernel
  have w1136 : testBlock 607170 608728 2878964 2650088 2871425 2642798 19 1283349209 = true := by decide +kernel
  have w1137 : testBlock 608728 610288 2871425 2642798 2888666 2653185 19 1281705832 = true := by decide +kernel
  have w1138 : testBlock 610288 611850 2888666 2653185 2838970 2597585 19 1280066655 = true := by decide +kernel
  have w1139 : testBlock 611850 613414 2838970 2597585 2868341 2603717 19 1278431661 = true := by decide +kernel
  have w1140 : testBlock 613414 614980 2868341 2603717 2878151 2568230 19 1276800835 = true := by decide +kernel
  have w1141 : testBlock 614980 616548 2878151 2568230 2898167 2600332 19 1275174160 = true := by decide +kernel
  have w1142 : testBlock 616548 618118 2898167 2600332 2893888 2623608 19 1273551622 = true := by decide +kernel
  have w1143 : testBlock 618118 619690 2893888 2623608 2906631 2656890 19 1271933203 = true := by decide +kernel
  have w1144 : testBlock 619690 621264 2906631 2656890 2936689 2661885 19 1270318889 = true := by decide +kernel
  have w1145 : testBlock 621264 622840 2936689 2661885 2919859 2624609 19 1268708664 = true := by decide +kernel
  have w1146 : testBlock 622840 624418 2919859 2624609 2924291 2627109 19 1267102512 = true := by decide +kernel
  have w1147 : testBlock 624418 625998 2924291 2627109 2947702 2622461 19 1265500418 = true := by decide +kernel
  have w1148 : testBlock 625998 627580 2947702 2622461 2957160 2633054 19 1263902366 = true := by decide +kernel
  have w1149 : testBlock 627580 629164 2957160 2633054 2970179 2641223 19 1262308342 = true := by decide +kernel
  have w1150 : testBlock 629164 630750 2970179 2641223 2903152 2579345 19 1260718330 = true := by decide +kernel
  have w1151 : testBlock 630750 632338 2903152 2579345 2874401 2560897 19 1259132316 = true := by decide +kernel
  exact (join (join (join (join (join (block w1104) (join (block w1105) (block w1106))) (join (block w1107) (join (block w1108) (block w1109)))) (join (join (block w1110) (join (block w1111) (block w1112))) (join (block w1113) (join (block w1114) (block w1115))))) (join (join (join (block w1116) (join (block w1117) (block w1118))) (join (block w1119) (join (block w1120) (block w1121)))) (join (join (block w1122) (join (block w1123) (block w1124))) (join (block w1125) (join (block w1126) (block w1127)))))) (join (join (join (join (block w1128) (join (block w1129) (block w1130))) (join (block w1131) (join (block w1132) (block w1133)))) (join (join (block w1134) (join (block w1135) (block w1136))) (join (block w1137) (join (block w1138) (block w1139))))) (join (join (join (block w1140) (join (block w1141) (block w1142))) (join (block w1143) (join (block w1144) (block w1145)))) (join (join (block w1146) (join (block w1147) (block w1148))) (join (block w1149) (join (block w1150) (block w1151)))))))
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 14000 in
lemma group1152 : Segment 632338 691009 2874401 2560897 2500000 2500000 := by
  have w1152 : testBlock 632338 633928 2874401 2560897 2854774 2530830 19 1257550283 = true := by decide +kernel
  have w1153 : testBlock 633928 635520 2854774 2530830 2826423 2507691 19 1255972217 = true := by decide +kernel
  have w1154 : testBlock 635520 637114 2826423 2507691 2866010 2527978 19 1254398103 = true := by decide +kernel
  have w1155 : testBlock 637114 638710 2866010 2527978 2862183 2545532 19 1252827927 = true := by decide +kernel
  have w1156 : testBlock 638710 640308 2862183 2545532 2827824 2526254 19 1251261673 = true := by decide +kernel
  have w1157 : testBlock 640308 641908 2827824 2526254 2844659 2513110 19 1249699327 = true := by decide +kernel
  have w1158 : testBlock 641908 643510 2844659 2513110 2770178 2427804 19 1248140874 = true := by decide +kernel
  have w1159 : testBlock 643510 645114 2770178 2427804 2803210 2477199 19 1246586300 = true := by decide +kernel
  have w1160 : testBlock 645114 646720 2803210 2477199 2764205 2463562 19 1245035591 = true := by decide +kernel
  have w1161 : testBlock 646720 648328 2764205 2463562 2716174 2433595 19 1243488731 = true := by decide +kernel
  have w1162 : testBlock 648328 649938 2716174 2433595 2778722 2485525 19 1241945707 = true := by decide +kernel
  have w1163 : testBlock 649938 651550 2778722 2485525 2820693 2505918 19 1240406505 = true := by decide +kernel
  have w1164 : testBlock 651550 653164 2820693 2505918 2790161 2446799 19 1238871109 = true := by decide +kernel
  have w1165 : testBlock 653164 654780 2790161 2446799 2813452 2471359 19 1237339507 = true := by decide +kernel
  have w1166 : testBlock 654780 656398 2813452 2471359 2795523 2442091 19 1235811684 = true := by decide +kernel
  have w1167 : testBlock 656398 658018 2795523 2442091 2750925 2424936 19 1234287626 = true := by decide +kernel
  have w1168 : testBlock 658018 659640 2750925 2424936 2807876 2494351 19 1232767320 = true := by decide +kernel
  have w1169 : testBlock 659640 661264 2807876 2494351 2866149 2517936 19 1231250751 = true := by decide +kernel
  have w1170 : testBlock 661264 662890 2866149 2517936 2911636 2558449 19 1229737905 = true := by decide +kernel
  have w1171 : testBlock 662890 664518 2911636 2558449 2869607 2562167 19 1228228770 = true := by decide +kernel
  have w1172 : testBlock 664518 666148 2869607 2562167 2851744 2508211 19 1226723331 = true := by decide +kernel
  have w1173 : testBlock 666148 667780 2851744 2508211 2793094 2467454 19 1225221575 = true := by decide +kernel
  have w1174 : testBlock 667780 669414 2793094 2467454 2777588 2412319 19 1223723488 = true := by decide +kernel
  have w1175 : testBlock 669414 671050 2777588 2412319 2669337 2308662 19 1222229057 = true := by decide +kernel
  have w1176 : testBlock 671050 672688 2669337 2308662 2693977 2345946 19 1220738269 = true := by decide +kernel
  have w1177 : testBlock 672688 674328 2693977 2345946 2700031 2329322 19 1219251110 = true := by decide +kernel
  have w1178 : testBlock 674328 675970 2700031 2329322 2702316 2338816 19 1217767567 = true := by decide +kernel
  have w1179 : testBlock 675970 677614 2702316 2338816 2710621 2358668 19 1216287627 = true := by decide +kernel
  have w1180 : testBlock 677614 679260 2710621 2358668 2716969 2346128 19 1214811277 = true := by decide +kernel
  have w1181 : testBlock 679260 680908 2716969 2346128 2692030 2282688 19 1213338503 = true := by decide +kernel
  have w1182 : testBlock 680908 682558 2692030 2282688 2696861 2244639 19 1211869294 = true := by decide +kernel
  have w1183 : testBlock 682558 684210 2696861 2244639 2710467 2270940 19 1210403635 = true := by decide +kernel
  have w1184 : testBlock 684210 685864 2710467 2270940 2793952 2316561 19 1208941514 = true := by decide +kernel
  have w1185 : testBlock 685864 687520 2793952 2316561 2798656 2301625 19 1207482919 = true := by decide +kernel
  have w1186 : testBlock 687520 689178 2798656 2301625 2820221 2305418 19 1206027836 = true := by decide +kernel
  have w1187 : testBlock 689178 690838 2820221 2305418 2765113 2260066 19 1204576253 = true := by decide +kernel
  have w1188 : testBlock 690838 691009 2765113 2260066 2500000 2500000 19 1203128157 = true := by decide +kernel
  exact (join (join (join (join (join (block w1152) (block w1153)) (join (block w1154) (block w1155))) (join (join (block w1156) (block w1157)) (join (block w1158) (join (block w1159) (block w1160))))) (join (join (join (block w1161) (block w1162)) (join (block w1163) (block w1164))) (join (join (block w1165) (block w1166)) (join (block w1167) (join (block w1168) (block w1169)))))) (join (join (join (join (block w1170) (block w1171)) (join (block w1172) (block w1173))) (join (join (block w1174) (block w1175)) (join (block w1176) (join (block w1177) (block w1178))))) (join (join (join (block w1179) (block w1180)) (join (block w1181) (join (block w1182) (block w1183)))) (join (join (block w1184) (block w1185)) (join (block w1186) (join (block w1187) (block w1188)))))))
set_option maxHeartbeats 1000000 in
lemma certificate : Segment 1 691009 100 0 2500000 2500000 :=
  (join (join (join (join group0 (join group48 group96)) (join group144 (join group192 group240))) (join (join group288 (join group336 group384)) (join group432 (join group480 group528)))) (join (join (join group576 (join group624 group672)) (join group720 (join group768 group816))) (join (join group864 (join group912 group960)) (join (join group1008 group1056) (join group1104 group1152)))))

lemma result :
  let T : ℝ := 3000175332800
  let L := Real.log (T/(2*Real.pi))
  let a := fun n : ℕ => Real.sin (-T * Real.log n) / Real.sqrt n
  let b := fun n : ℕ => Real.sin (T*(1-L) + Real.pi/4 + T*Real.log n) / Real.sqrt n
  let r := fun n : ℕ => 1 - Real.log n / 27
  let s := fun n : ℕ => 1 - (L-Real.log n) / 27
  ∀ k : ℕ, k < 96 →
    0.06 ≤ ∑ n ∈ Finset.Icc 1 691008, (a n * r n^k + b n * s n^k) :=
  via_segment certificate
end
end FiniteHeight


theorem OMA.solution : OMA.R_Erdos402_erdos_402_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1.H3 := by
  exact FiniteHeight.result
