import FormalConjectures.Wikipedia.SquarePacking

/-!
用整点图生成二进制级数。每轮只需两个有限图的判定，系数为 0、2 或 4。
几何部分把任意等距变换化为圆心条件，并证明取整引起的半径损失至多为 2。
-/

namespace DiscDigits

abbrev E := EuclideanSpace ℝ (Fin 2)
abbrev Config := Fin 21 → Fin 2 → ℝ

noncomputable def pt (x : Fin 2 → ℝ) : E := WithLp.toLp 2 x

lemma d2 (p q : E) : dist p q ^ 2 = (p 0 - q 0)^2 + (p 1 - q 1)^2 := by
  simp [PiLp.dist_sq_eq_of_L2, Fin.sum_univ_two, Real.dist_eq, sq_abs]

def good (s r : ℝ) (f : Config) : Prop :=
  (∀ i k, r ≤ f i k ∧ f i k + r ≤ s) ∧ ∀ i j, i ≠ j → r + r ≤ dist (pt (f i)) (pt (f j))

lemma scale {s r a : ℝ} {f : Config} (h : good s r f) (ha : 0 < a) : good (a*s) (a*r) (a • f) := by
  refine ⟨fun i k => by simpa [← mul_add, ha] using h.1 i k, fun i j hij => ?_⟩
  change a*r + a*r ≤ dist (a • pt (f i)) (a • pt (f j))
  simpa [dist_smul₀, abs_of_pos ha, ← mul_add, ha] using h.2 i j hij

lemma image_disc (e : E ≃ᵢ E) : e '' SquarePacking.UnitCircle = Metric.ball (e 0) 1 := by
  rw [← e.image_ball]
  congr
  ext p
  simp [SquarePacking.UnitCircle, SquarePacking.Circle, EuclideanSpace.ball_zero_eq]

lemma inside {s : ℝ} (p : E) : Metric.ball p 1 ⊆ SquarePacking.Square s ↔ ∀ k, 1 ≤ p k ∧ p k + 1 ≤ s := by
  have mem (q : E) : q ∈ SquarePacking.Square s ↔ ∀ k, q k ∈ Set.Ioo 0 s := by
    simp [SquarePacking.Square, Fin.forall_fin_two, and_assoc]
  refine ⟨fun h k => ?_, fun h q hq => (mem q).2 fun k => ?_⟩
  · have : Set.Ioo (p k - 1) (p k + 1) ⊆ Set.Ioo 0 s := fun x hx => by
      simpa using (mem _).1 (h (show p + EuclideanSpace.single k (x - p k) ∈ Metric.ball p 1 by
        simpa [← Real.ball_eq_Ioo, Real.dist_eq] using hx)) k
    rw [Set.Ioo_subset_Ioo_iff (by linarith)] at this
    exact ⟨by linarith [this.1], this.2⟩
  · have := (PiLp.dist_apply_le q p k).trans_lt hq
    rw [Real.dist_eq, abs_lt] at this
    constructor <;> linarith [h k]

lemma good_closed : IsClosed {z : ℝ × Config | good 1 z.1 z.2} := by
  simp only [good, pt, Set.ofPred_and, Set.ofPred_forall]
  refine .inter (isClosed_iInter fun i => isClosed_iInter fun k => .inter ?_ ?_)
    (isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ => ?_)
  all_goals apply isClosed_le <;> fun_prop

lemma exists_best : ∃ r, 1/10 ≤ r ∧ IsGreatest {t | ∃ f, good 1 t f} r := by
  have mem {t f} (h : good 1 t f) (ht : 0 ≤ t) : (t,f) ∈ Set.Icc 0 1 ∩ {z : ℝ × Config | good 1 z.1 z.2} :=
    ⟨⟨⟨ht, fun i k => ht.trans (h.1 i k).1⟩, show t ≤ 1 by linarith [h.1 0 0], fun i k => show f i k ≤ 1 by linarith [h.1 i k]⟩, h⟩
  let g (i : Fin 21) : Fin 2 → Fin 5 := finFunctionFinEquiv.symm (i.castLE (by norm_num))
  have w : good 1 (1/10) fun i k => (2*(g i k:ℝ)+1)/10 := by
    refine ⟨fun i k => ?_, fun i j h => ?_⟩
    · have : (g i k:ℝ) ≤ 4 := by exact_mod_cast (g i k).is_le
      constructor <;> linarith
    · obtain ⟨k, hk⟩ := Function.ne_iff.1 (finFunctionFinEquiv.symm.injective.ne ((Fin.castLE_injective _).ne h) : g i ≠ g j)
      refine le_trans ?_ (PiLp.dist_apply_le _ _ k)
      have : 1 ≤ dist (g i k:ℕ) (g j k) := Nat.pairwise_one_le_dist (Fin.val_injective.ne hk)
      rw [Nat.dist_eq] at this
      simp [pt, Real.dist_eq, ← sub_div, ← mul_sub, abs_div, abs_mul]
      linarith
  obtain ⟨⟨r,f⟩,h,hm⟩ := (isCompact_Icc.inter_right good_closed).exists_isMaxOn ⟨_, mem w (by norm_num)⟩ continuous_fst.continuousOn
  refine ⟨r, hm (mem w (by norm_num)), ⟨f, h.2⟩, fun t ⟨a, ha⟩ => ?_⟩
  obtain ht | ht := le_total 0 t
  exacts [hm (mem ha ht), ht.trans h.1.1.1]

abbrev test (m a : ℕ) : Prop :=
  ∃ g : Fin 21 → Fin 2 → Fin (m+1), (∀ i k, a ≤ (g i k : ℕ) ∧ (g i k : ℕ) + a ≤ m) ∧
    ∀ i j, i ≠ j → ((a:ℤ) + a)^2 ≤ ((g i 0 : ℤ) - g j 0)^2 + ((g i 1 : ℤ) - g j 1)^2

lemma test_iff (m a : ℕ) : test m a ↔ ∃ g : Fin 21 → Fin 2 → Fin (m+1), good m a fun i k => (g i k : ℕ) := by
  refine exists_congr fun g => and_congr (forall₂_congr fun i k => by simp [← Nat.cast_add]) (forall₃_congr fun i j _ => ?_)
  rw [← sq_le_sq₀ (a := (a:ℝ)+a) (by positivity) dist_nonneg, d2]
  simp only [pt]
  norm_cast

lemma round_down {m a : ℕ} {t : ℝ} {f : Config} (h : good m t f) (ha : (a:ℝ) + 2 ≤ t) : test m a := by
  have ht : 0 ≤ t := by linarith [a.cast_nonneg (α := ℝ)]
  have hb i k := And.intro (Nat.floor_le (ht.trans (h.1 i k).1)) (Nat.lt_floor_add_one (f i k))
  have close i : dist (pt (f i)) (pt fun k => ⌊f i k⌋₊) ≤ 2 := by
    have e k : (f i k - ⌊f i k⌋₊)^2 ≤ 1 := by nlinarith [hb i k]
    have := (d2 (pt (f i)) (pt fun k => ⌊f i k⌋₊)).trans_le (add_le_add (e 0) (e 1))
    nlinarith
  refine (test_iff m a).2 ⟨fun i k => ⟨⌊f i k⌋₊, Nat.lt_succ_of_le (Nat.floor_le_of_le (by linarith [h.1 i k]))⟩, fun i k => ?_, fun i j hij => ?_⟩
  · constructor <;> linarith [h.1 i k, hb i k]
  · linarith [h.2 i j hij, close i, close j, dist_triangle4_right (pt (f i)) (pt (f j)) (pt fun k => ⌊f i k⌋₊) (pt fun k => ⌊f j k⌋₊)]

lemma le_mul {r s t : ℝ} {f} (h : IsGreatest {t | ∃ f, good 1 t f} r) (hf : good s t f) (hs : 0 < s) : t ≤ s * r := by
  have := scale hf (inv_pos.2 hs)
  rw [inv_mul_cancel₀ hs.ne'] at this
  exact (inv_mul_le_iff₀ hs).1 (h.2 ⟨_, this⟩)

def mesh (n : ℕ) : ℕ := 10 * 2^n

def digit (n b : ℕ) : ℕ :=
  if test (mesh (n+1)) (2*b+4) then 4 else if test (mesh (n+1)) (2*b+2) then 2 else 0

def prefixNum : ℕ → ℕ
  | 0 => 1
  | n+1 => 2 * prefixNum n + digit n (prefixNum n)

noncomputable def term (n : ℕ) : ℝ := digit n (prefixNum n) / mesh (n+1)

lemma partial_sum (n : ℕ) : ∑ i ∈ Finset.range n, term i = prefixNum n / mesh n - 1/10 := by
  induction n with
  | zero => norm_num [prefixNum, mesh]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    simp only [term, prefixNum, mesh, pow_succ]
    push_cast
    field_simp
    ring

lemma bounds {r : ℝ} (hr : 1/10 ≤ r) (h : IsGreatest {t | ∃ f, good 1 t f} r) (n : ℕ) :
    (prefixNum n:ℝ) ≤ mesh n * r ∧ mesh n * r ≤ prefixNum n + 4 := by
  induction n with
  | zero =>
    obtain ⟨f,hf⟩ := h.1
    norm_num [prefixNum, mesh]
    constructor <;> linarith [hf.1 0 0]
  | succ n ih =>
    have hm : (0:ℝ) < mesh (n+1) := by unfold mesh; positivity
    have up (a : ℕ) (ha : ¬test (mesh (n+1)) a) : mesh (n+1) * r < a + 2 := by
      obtain ⟨f,hf⟩ := h.1
      have := scale hf hm
      rw [mul_one] at this
      exact lt_of_not_ge fun hh => ha (round_down this hh)
    have lo (a : ℕ) (ha : test (mesh (n+1)) a) : a ≤ mesh (n+1) * r := by
      obtain ⟨g,hg⟩ := (test_iff _ a).1 ha
      exact le_mul h hg hm
    have e : mesh (n+1) * r = 2 * (mesh n * r) := by
      simp only [mesh, pow_succ]
      push_cast
      ring
    rw [prefixNum, digit]
    split_ifs with hp hq <;>
    [have := lo _ hp; (have := up _ hp; have := lo _ hq); (have := up _ hp; have := up _ hq)] <;>
    push_cast at * <;> constructor <;> linarith

lemma sum_value {r : ℝ} (hr : 1/10 ≤ r) (h : IsGreatest {t | ∃ f, good 1 t f} r) : 1/10 + ∑' n, term n = r := by
  have : HasSum term (r - 1/10) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun n => by unfold term; positivity)]
    simp only [partial_sum]
    refine (tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_)
      ((tendsto_const_nhds (x := (4:ℝ))).div_atTop (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℝ)))))).sub_const _
    have hm : (0:ℝ) < mesh n := by unfold mesh; positivity
    rw [Real.dist_eq, div_sub' hm.ne', abs_div, abs_of_pos hm]
    refine div_le_div₀ (by norm_num) (abs_le.2 ?_) (by positivity) (by simp [mesh])
    obtain ⟨hl,hu⟩ := bounds hr h n
    constructor <;> linarith
  rw [this.tsum_eq]
  ring

lemma optimum : IsLeast {x : ℝ | Nonempty (SquarePacking.Packing 21 SquarePacking.UnitCircle
    (SquarePacking.Square x))} (1/10 + ∑' n, term n)⁻¹ := by
  obtain ⟨r,h1,h⟩ := exists_best
  have hr : 0 < r := by linarith
  rw [sum_value h1 h]
  obtain ⟨f,hf⟩ := h.1
  have hg := scale hf (inv_pos.2 hr)
  rw [mul_one, inv_mul_cancel₀ hr.ne'] at hg
  refine ⟨⟨⟨fun i => IsometryEquiv.addRight (pt ((r⁻¹ • f) i)), fun i j hij => ?_, fun i => ?_⟩⟩, ?_⟩
  · simp only [image_disc, disjoint_ball_ball_iff one_pos one_pos]
    simpa using hg.2 i j hij
  · rw [image_disc, inside]
    simpa [pt] using hg.1 i
  · rintro s ⟨p, hd, hi⟩
    have hb i := (inside _).1 (image_disc (p i) ▸ hi i)
    have hf : good s 1 fun i => (p i 0).ofLp :=
      ⟨hb, fun i j hij => by simpa [pt, image_disc, disjoint_ball_ball_iff] using hd hij⟩
    exact (inv_le_iff_one_le_mul₀ hr).2 (le_mul h hf (by linarith [hb 0 0]))

end DiscDigits

/-- 各项仅需整数运算。设 b₀ = 1，第 n 轮在边长 10·2^(n+1) 的整点图中
依次测试 2bₙ+4 和 2bₙ+2 两个阈值，取相应增量 dₙ 为 4、2 或 0，
令 bₙ₊₁ = 2bₙ + dₙ。分母中级数的前 N 项误差不超过 4/(10·2^N)。 -/
noncomputable def OMA.answer : ℝ :=
  (1/10 + ∑' n : ℕ, DiscDigits.term n)⁻¹

theorem OMA.solution : SquarePacking.least_twenty_one_circle_packing_in_square.answer = OMA.answer → type_of% @SquarePacking.least_twenty_one_circle_packing_in_square := by
  exact fun h => h ▸ DiscDigits.optimum
