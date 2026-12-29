import OMAStatements.S_mo_470365

open Filter OMA.S_mo_470365
open scoped Topology unitInterval

namespace Sewing

noncomputable section

abbrev Inc := I → I → ℝ

def len (s t : I) : ℝ := (t : ℝ) - s

def mid (s t : I) : I :=
  ⟨((s : ℝ) + t) / 2, by
    constructor
    · linarith [s.2.1, t.2.1]
    · linarith [s.2.2, t.2.2]⟩

def ratio (γ : ℝ) : ℝ := (1 / 2 : ℝ) ^ γ

def Coherent (γ K : ℝ) (A : Inc) : Prop :=
  ∀ s u t : I, s ≤ u → u ≤ t →
    |A s t - A s u - A u t| ≤ K * len s t * len s t ^ γ

variable {γ K : ℝ} {A : Inc} {a b s t : I}

lemma len_nn (h : s ≤ t) : 0 ≤ len s t := sub_nonneg.mpr h

lemma mid_bounds (h : s ≤ t) : s ≤ mid s t ∧ mid s t ≤ t := by
  change (s : ℝ) ≤ t at h
  change (s : ℝ) ≤ ((s : ℝ) + t) / 2 ∧ ((s : ℝ) + t) / 2 ≤ (t : ℝ)
  constructor <;> linarith

lemma halves (s t : I) :
    len s (mid s t) = 1 / 2 * len s t ∧ len (mid s t) t = 1 / 2 * len s t := by
  simp only [len, mid]
  constructor <;> ring

lemma ratio_nn (γ : ℝ) : 0 ≤ ratio γ := Real.rpow_nonneg (by norm_num) _

lemma ratio_lt (hg : 0 < γ) : ratio γ < 1 :=
  Real.rpow_lt_one (by norm_num) (by norm_num) hg

lemma ratio_lim (hg : 0 < γ) :
    Tendsto (fun n : ℕ => ratio γ ^ n) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (ratio_nn γ) (ratio_lt hg)

lemma lengths (s t m : I) :
    len (min s m) (min t m) + len (max s m) (max t m) = len s t := by
  unfold len
  rcases le_total s m with hs | hs <;> rcases le_total t m with ht | ht <;>
    simp [hs, ht]

/-- 把 [s,t] 裁到 [a,b] 的两个半区间，在固定二进网格上逐层求和。 -/
def grid (A : Inc) : ℕ → I → I → Inc
  | 0, _, _, s, t => A s t
  | n + 1, a, b, s, t =>
    grid A n a (mid a b) (min s (mid a b)) (min t (mid a b)) +
    grid A n (mid a b) b (max s (mid a b)) (max t (mid a b))

lemma diag (h : Coherent γ K A) (s : I) : A s s = 0 := by
  have e := h s s s le_rfl le_rfl
  simpa [len] using e

lemma split_error (h : Coherent γ K A) (hst : s ≤ t) (m : I) :
    |A s t - (A (min s m) (min t m) + A (max s m) (max t m))| ≤
      K * len s t * len s t ^ γ := by
  rcases le_total s m with hs | hs
  · rcases le_total t m with ht | ht
    · rw [min_eq_left hs, min_eq_left ht, max_eq_right hs, max_eq_right ht,
        diag h, add_zero]
      simpa [diag h] using h s s t le_rfl hst
    · rw [min_eq_left hs, min_eq_right ht, max_eq_right hs, max_eq_left ht,
        ← sub_sub]
      exact h s m t hs ht
  · have ht := hs.trans hst
    rw [min_eq_right hs, min_eq_right ht, max_eq_left hs, max_eq_left ht,
        diag h, zero_add]
    simpa [diag h] using h s s t le_rfl hst

lemma join {x y q : ℝ} {m : I}
    (hx : |x| ≤ K * len (min s m) (min t m) * q)
    (hy : |y| ≤ K * len (max s m) (max t m) * q) :
    |x + y| ≤ K * len s t * q := by
  refine (abs_add_le x y).trans ((add_le_add hx hy).trans_eq ?_)
  rw [← add_mul, ← mul_add, lengths]

/-- q 可取查询区间的长度幂，也可取网格步长的幂。 -/
lemma grid_bound (hg : 0 < γ) (hk : 0 ≤ K) (h : Coherent γ K A)
    (n : ℕ) (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b) (q : ℝ)
    (hq : len s t ^ γ ≤ q ∨ len a b ^ γ * ratio γ ^ n ≤ q) :
    |grid A n a b s t - grid A (n+1) a b s t| ≤ K * len s t * q ∧
    ∀ u : I, s ≤ u → u ≤ t →
      |grid A n a b s t - grid A n a b s u - grid A n a b u t| ≤ K * len s t * q := by
  induction n generalizing a b s t with
  | zero =>
    have hl : len s t ≤ len a b := sub_le_sub htb has
    have hq' : len s t ^ γ ≤ q := hq.elim id fun h' =>
      (Real.rpow_le_rpow (len_nn hst) hl hg.le).trans (by simpa using h')
    have e := mul_le_mul_of_nonneg_left hq' (mul_nonneg hk (len_nn hst))
    constructor
    · exact (split_error h hst (mid a b)).trans e
    · exact fun u hsu hut => (h s u t hsu hut).trans e
  | succ n ih =>
    let m := mid a b
    obtain ⟨ham, hmb⟩ := mid_bounds (has.trans (hst.trans htb))
    have hl := min_le_min_right m hst
    have hr := max_le_max_right m hst
    have he := lengths s t m
    have hsmall : len (min s m) (min t m) ^ γ ≤ q ∧
        len (max s m) (max t m) ^ γ ≤ q ∨
        len a m ^ γ * ratio γ ^ n ≤ q ∧ len m b ^ γ * ratio γ ^ n ≤ q := by
      rcases hq with hq | hq
      · left
        exact ⟨(Real.rpow_le_rpow (len_nn hl) (by linarith [len_nn hr]) hg.le).trans hq,
          (Real.rpow_le_rpow (len_nn hr) (by linarith [len_nn hl]) hg.le).trans hq⟩
      · right
        dsimp [m]
        rw [(halves a b).1, (halves a b).2,
          Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 1/2) (len_nn (has.trans (hst.trans htb)))]
        rw [pow_succ] at hq
        unfold ratio at *
        constructor <;> linarith only [hq]
    have L := ih (le_min has ham) hl (min_le_right _ _) (hsmall.imp And.left And.left)
    have R := ih (le_max_right _ _) hr (max_le htb hmb) (hsmall.imp And.right And.right)
    constructor
    · have e := join L.1 R.1
      simp only [grid, m] at e ⊢
      convert e using 2
      ring
    · intro u hsu hut
      have e := join (L.2 (min u m) (min_le_min_right m hsu) (min_le_min_right m hut))
        (R.2 (max u m) (max_le_max_right m hsu) (max_le_max_right m hut))
      simp only [grid, m] at e ⊢
      convert e using 2
      ring

def approx (A : Inc) (s t : I) (n : ℕ) : ℝ := grid A n 0 1 s t

lemma fine (hg : 0 < γ) (hk : 0 ≤ K) (h : Coherent γ K A)
    (hst : s ≤ t) (n : ℕ) :
    dist (approx A s t n) (approx A s t (n+1)) ≤ K * len s t * ratio γ ^ n ∧
    ∀ u : I, s ≤ u → u ≤ t →
      |approx A s t n - approx A s u n - approx A u t n| ≤ K * len s t * ratio γ ^ n := by
  rw [Real.dist_eq]
  apply grid_bound hg hk h n unitInterval.nonneg' hst unitInterval.le_one'
  right
  have e : len 0 1 = 1 := by simp [len]
  simp [e]

lemma coarse (hg : 0 < γ) (hk : 0 ≤ K) (h : Coherent γ K A)
    (hst : s ≤ t) (n : ℕ) :
    |approx A s t n - A s t| ≤ n * K * len s t * len s t ^ γ := by
  induction n with
  | zero => simp [approx, grid]
  | succ n ih =>
    have e := (grid_bound hg hk h n unitInterval.nonneg' hst unitInterval.le_one'
      (len s t ^ γ) (Or.inl le_rfl)).1
    rw [abs_sub_comm] at e
    refine (abs_sub_le (approx A s t (n+1)) (approx A s t n) (A s t)).trans
      ((add_le_add e ih).trans_eq ?_)
    push_cast
    ring

def weight (γ : ℝ) (s t : I) : ℝ := len s t * len s t ^ γ

lemma weight_split (γ : ℝ) (hst : s ≤ t) :
    weight γ s (mid s t) + weight γ (mid s t) t = ratio γ * weight γ s t := by
  unfold weight ratio
  rw [(halves s t).1, (halves s t).2,
    Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 1/2) (len_nn hst)]
  ring

/-- 对半分次可加的误差，任意固定的高阶上界在反复二分后消失。
    只要求每个固定区间上的最终估计，不要求关于端点一致收敛。 -/
lemma shrink (hg : 0 < γ) (E : ℕ → Inc) (M : ℝ)
    (split : ∀ (n : ℕ) (s t : I), s ≤ t →
      E n s t ≤ E n s (mid s t) + E n (mid s t) t)
    (base : ∀ (s t : I), s ≤ t → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n in atTop, E n s t < M * weight γ s t + ε)
    (hst : s ≤ t) (ε : ℝ) (he : 0 < ε) : ∀ᶠ n in atTop, E n s t < ε := by
  have step : ∀ (k : ℕ) (u v : I), u ≤ v → ∀ δ : ℝ, 0 < δ →
      ∀ᶠ n in atTop, E n u v < M * ratio γ ^ k * weight γ u v + δ := by
    intro k
    induction k with
    | zero => simpa using base
    | succ k ih =>
      intro u v huv δ hd
      obtain ⟨hl, hr⟩ := mid_bounds huv
      filter_upwards [ih u _ hl (δ/2) (half_pos hd), ih _ v hr (δ/2) (half_pos hd)]
        with n h₁ h₂
      refine (split n u v huv).trans_lt ((add_lt_add h₁ h₂).trans_eq ?_)
      rw [add_add_add_comm, ← mul_add, weight_split γ huv, pow_succ]
      ring
  have lim : Tendsto (fun k : ℕ => M * ratio γ ^ k * weight γ s t) atTop (𝓝 0) := by
    simpa using ((ratio_lim hg).const_mul M).mul_const (weight γ s t)
  obtain ⟨k, hk⟩ := (lim.eventually (gt_mem_nhds (half_pos he))).exists
  filter_upwards [step k s t hst (ε/2) (half_pos he)] with n hn
  linarith

def integral (A : Inc) (s t : I) : ℝ := limUnder atTop (approx A s t)

lemma approx_lim (hg : 0 < γ) (hk : 0 ≤ K) (h : Coherent γ K A) (hst : s ≤ t) :
    Tendsto (approx A s t) atTop (𝓝 (integral A s t)) :=
  (cauchySeq_of_le_geometric (ratio γ) (K * len s t) (ratio_lt hg)
    (fun n => (fine hg hk h hst n).1)).tendsto_limUnder

lemma additive (hg : 0 < γ) (hk : 0 ≤ K) (h : Coherent γ K A)
    {u : I} (hsu : s ≤ u) (hut : u ≤ t) :
    integral A s t - integral A s u = integral A u t := by
  have hst := hsu.trans hut
  have hl := (((approx_lim hg hk h hst).sub
    (approx_lim hg hk h hsu)).sub (approx_lim hg hk h hut)).abs
  have e := le_of_tendsto_of_tendsto' hl ((ratio_lim hg).const_mul (K * len s t))
    (fun n => (fine hg hk h hst n).2 u hsu hut)
  simpa [sub_eq_zero] using e

def coeff (γ K : ℝ) : ℝ := K / (1 - ratio γ)

lemma local_bound (hg : 0 < γ) (hk : 0 ≤ K) (h : Coherent γ K A) (hst : s ≤ t) :
    |integral A s t - A s t| ≤ coeff γ K * weight γ s t := by
  let C := coeff γ K
  have hc : 0 ≤ C := div_nonneg hk (sub_pos.mpr (ratio_lt hg)).le
  have hC : K + C * ratio γ = C := by
    have eq : C * (1 - ratio γ) = K :=
      div_mul_cancel₀ K (sub_pos.mpr (ratio_lt hg)).ne'
    linarith
  let E : Inc := fun u v => |integral A u v - A u v| - C * weight γ u v
  have subadd (u v : I) (huv : u ≤ v) : E u v ≤ E u (mid u v) + E (mid u v) v := by
    let m := mid u v
    obtain ⟨hl, hr⟩ := mid_bounds huv
    have defect : |A u v - A u m - A m v| ≤ K * weight γ u v := by
      simpa only [weight, ← mul_assoc] using h u m v hl hr
    have iden : integral A u v - A u v =
        (integral A u m - A u m) + (integral A m v - A m v) -
        (A u v - A u m - A m v) := by
      linarith only [additive hg hk h hl hr]
    have balance : C * weight γ u m + C * weight γ m v + K * weight γ u v =
        C * weight γ u v := by
      rw [← mul_add, weight_split γ huv, ← mul_assoc, ← add_mul, add_comm _ K, hC]
    dsimp only [E]
    rw [iden]
    have tri := abs_sub (integral A u m - A u m + (integral A m v - A m v))
      (A u v - A u m - A m v)
    linarith only [balance, defect, tri, abs_add_le (integral A u m - A u m)
      (integral A m v - A m v)]
  have lim : Tendsto (fun k : ℕ => C * ratio γ ^ k * len s t) atTop (𝓝 0) := by
    simpa using ((ratio_lim hg).const_mul C).mul_const (len s t)
  suffices E s t ≤ 0 from sub_nonpos.mp this
  refine ge_of_tendsto' lim fun k => ?_
  let D := C * ratio γ ^ k
  let R : ℕ → Inc := fun _ u v => E u v - D * len u v
  have sp (n : ℕ) (u v : I) (huv : u ≤ v) :
      R n u v ≤ R n u (mid u v) + R n (mid u v) v := by
    dsimp only [R, len]
    linarith only [subadd u v huv]
  have bd (u v : I) (huv : u ≤ v) (ε : ℝ) (he : 0 < ε) :
      ∀ᶠ n in atTop, R n u v < k * K * weight γ u v + ε := by
    have tail := dist_le_of_le_geometric_of_tendsto (ratio γ) (K * len u v)
      (ratio_lt hg) (fun n => (fine hg hk h huv n).1) (approx_lim hg hk h huv) k
    rw [dist_comm, Real.dist_eq] at tail
    have dt : |integral A u v - approx A u v k| ≤ D * len u v := by
      refine tail.trans_eq ?_
      unfold D C coeff
      ring
    have pos := mul_nonneg hc (mul_nonneg (len_nn huv) (Real.rpow_nonneg (len_nn huv) γ))
    apply Eventually.of_forall
    intro n
    dsimp only [R, E, weight]
    linarith only [pos, he, dt, coarse hg hk h huv k,
      abs_sub_le (integral A u v) (approx A u v k) (A u v)]
  change E s t ≤ D * len s t
  by_contra! hlt
  obtain ⟨n, hn⟩ := (shrink hg R (k * K) sp bd hst _ (sub_pos.mpr hlt)).exists
  exact (lt_irrefl _ hn)

lemma reconstruct (hg : 0 < γ) (hk : 0 ≤ K) (h : Coherent γ K A) :
    ∃ F, Reconstructs γ K A F := by
  refine ⟨fun t => integral A 0 t, ?_, ?_⟩
  · have h0 := additive hg hk h (s := 0) (u := 0) (t := 0) le_rfl le_rfl
    simpa using h0.symm
  · intro s t hst
    rw [additive hg hk h unitInterval.nonneg' hst]
    have e := local_bound hg hk h hst
    rw [weight, ← mul_assoc] at e
    exact e

/-- 线性反项在三点拼接误差中恰好抵消。 -/
lemma limit_coherent {X : ℕ → Inc} {c : ℕ → ℝ} {B : Inc}
    (hx : ∀ n, Coherent γ K (X n))
    (conv : ∀ s t : I, s ≤ t →
      Tendsto (fun n => X n s t - c n * len s t) atTop (𝓝 (B s t))) :
    Coherent γ K B := by
  intro s u t hsu hut
  have lim := ((conv s t (hsu.trans hut)).sub (conv s u hsu)).sub (conv u t hut)
  refine le_of_tendsto' lim.abs fun n => ?_
  have eq : X n s t - c n * len s t - (X n s u - c n * len s u) -
      (X n u t - c n * len u t) = X n s t - X n s u - X n u t := by
    unfold len
    ring
  rw [eq]
  exact hx n s u t hsu hut

lemma rec_error {F : I → ℝ} (h : Reconstructs γ K A F) (hst : s ≤ t) :
    |F t - F s - A s t| ≤ coeff γ K * weight γ s t := by
  rw [weight, ← mul_assoc]
  exact h.2 s t hst

lemma stable (hg : 0 < γ) {X : ℕ → Inc} {c : ℕ → ℝ} {B : Inc}
    (conv : ∀ s t : I, s ≤ t →
      Tendsto (fun n => X n s t - c n * len s t) atTop (𝓝 (B s t)))
    {F : ℕ → I → ℝ} {G : I → ℝ}
    (hf : ∀ n, Reconstructs γ K (X n) (F n)) (hg' : Reconstructs γ K B G)
    (t : I) : Tendsto (fun n => F n t - c n * (t : ℝ)) atTop (𝓝 (G t)) := by
  let H : ℕ → I → ℝ := fun n u => F n u - c n * (u : ℝ) - G u
  let E : ℕ → Inc := fun n u v => |H n v - H n u|
  have sp (n : ℕ) (u v : I) (_ : u ≤ v) :
      E n u v ≤ E n u (mid u v) + E n (mid u v) v := by
    rw [add_comm]
    exact abs_sub_le (H n v) (H n (mid u v)) (H n u)
  have bd (u v : I) (huv : u ≤ v) (ε : ℝ) (he : 0 < ε) :
      ∀ᶠ n in atTop, E n u v < 2 * coeff γ K * weight γ u v + ε := by
    filter_upwards [Metric.tendsto_nhds.mp (conv u v huv) ε he] with n hn
    rw [Real.dist_eq] at hn
    have eq : H n v - H n u =
        ((F n v - F n u - X n u v) - (G v - G u - B u v)) +
        (X n u v - c n * len u v - B u v) := by
      unfold H len
      ring
    dsimp only [E]
    rw [eq]
    refine (abs_add_le _ _).trans_lt (add_lt_add_of_le_of_lt ?_ hn)
    refine (abs_sub _ _).trans ?_
    linarith only [rec_error (hf n) huv, rec_error hg' huv]
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [shrink hg E (2 * coeff γ K) sp bd
    (unitInterval.nonneg' (t := t)) ε he] with n hn
  have h0 : H n 0 = 0 := by simp [H, (hf n).1, hg'.1]
  change |H n t - H n 0| < ε at hn
  rw [h0, sub_zero] at hn
  rw [Real.dist_eq]
  exact hn

lemma unique_reconstruction (hg : 0 < γ) (hk : 0 ≤ K) (h : Coherent γ K A) :
    ∃! F, Reconstructs γ K A F := by
  obtain ⟨F, hf⟩ := reconstruct hg hk h
  refine ⟨F, hf, ?_⟩
  intro G hG
  funext t
  have lim : Tendsto (fun _ : ℕ => G t) atTop (𝓝 (F t)) := by
    simpa using stable hg (X := fun _ => A) (c := fun _ => 0)
      (F := fun _ => G) (fun s t _ => by simp) (fun _ => hG) hf t
  exact tendsto_nhds_unique tendsto_const_nhds lim

end
end Sewing

open Sewing

theorem OMA.solution : type_of% @OMA.S_mo_470365.main := by
  intro γ K hg hk A c B hA hlim
  have h : ∀ n, Coherent γ K (A n) := hA
  have hb := limit_coherent (c := c) (B := B) h hlim
  refine ⟨fun n => unique_reconstruction hg hk (h n), unique_reconstruction hg hk hb, ?_⟩
  intro F G hf hG
  exact stable hg (X := A) (c := c) hlim hf hG
