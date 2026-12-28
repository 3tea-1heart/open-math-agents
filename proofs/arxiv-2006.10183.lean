import OMAStatements.S_arxiv_2006_10183
/-!
# Young 图和 Schur 图的最大维数

以对角线格数编码 Young 图。把钩长对数写成离散二次型，在极限轮廓
附近展开。对每个固定窗口，整数约束给出锐利的分段线性下界。
用共同阈值取整构造面积恰好的路径，严格图用两条相同的半路径拼合。

数学思路参考 Aggarwal–Elboim (arXiv:2605.25995) 和 Left to Solve
题页 https://lefttosolve.com/p/arxiv-2006.10183/agent.txt 中 @yxchen-leo
的窗口估计与加倍图笔记。以下用离散核的线性插值
和圆平均直接处理平衡势。
-/

noncomputable section
namespace YD
open Finset Real Function Filter
open scoped Topology

def occ (v : ℤ → ℝ) (i : ℤ) : ℝ := v i - v (i+1) + if i < 0 then 1 else 0
def curv (v : ℤ → ℝ) (i : ℤ) : ℝ := occ v (i-1) - occ v i
def mass (v : ℤ → ℝ) : ℝ := ∑ᶠ i, v i
def hooks (v : ℤ → ℝ) : ℝ :=
  ∑ᶠ i : ℤ, ∑ᶠ j : ℤ, if i < j then (1 - occ v i) * occ v j * Real.log ((j:ℝ)-i) else 0
def Path (v : ℤ → ℝ) : Prop :=
  (Function.support v).Finite ∧ ∀ i, occ v i = 0 ∨ occ v i = 1
def ray (s : Finset ℕ) (i : ℕ) : ℝ := (s.filter (i < ·)).card
def dbl (s : Finset ℕ) (i : ℤ) : ℝ :=
  if i ≤ 0 then ray s i.natAbs else ray s (i-1).natAbs
def oh (n : ℕ) := Real.log (n.factorial : ℝ) - Real.log (OMA.S_arxiv_2006_10183.ordinaryMax n)
def sh (n : ℕ) := Real.log (n.factorial : ℝ) - Real.log (OMA.S_arxiv_2006_10183.strictMax n)
def barn (d : ℝ) := d^2 / 2 * Real.log d - 3*d^2/4
def kap (z : ℤ) : ℝ := (∑ k ∈ Finset.range z.natAbs, ((z.natAbs : ℝ) - k) * Real.log k) - Real.log (2 * Real.pi) / 2 * z.natAbs
def pair (v w : ℤ → ℝ) : ℝ := ∑ᶠ i : ℤ, curv v i * ∑ᶠ j : ℤ, curv w j * kap (i-j)
def cw (k : ℕ) : ℝ := if k = 1 then Real.log Real.pi else
  Real.log k * 2 - Real.log ((k:ℝ)-1) - Real.log ((k:ℝ)+1)
def win (v : ℤ → ℝ) (k : ℕ) : ℝ := ∑ᶠ i : ℤ, (v (i+k) - v i)^2
def en (v : ℤ → ℝ) : ℝ := ∑' k : ℕ, cw (k+1) * win v (k+1)
def avg (f : ℝ → ℝ) : ℝ := (∫ t in (0:ℝ)..Real.pi, f (2 * Real.cos t)) / Real.pi
def shape (L : ℝ) (x : ℝ) : ℝ := avg (fun u => max (L*u - |x|) 0)
def ref (L : ℝ) (i : ℤ) : ℝ := shape L i
def pot (L x : ℝ) := avg (fun u => barn (x-L*u))
def remP (L x : ℝ) := pot L x - ((x^2 / 2 + L^2) * Real.log L - L^2)
def field (L : ℝ) (i : ℤ) := ∑ᶠ j : ℤ, curv (ref L) j * kap (i-j)
def Width (v : ℤ → ℝ) (R : ℝ) := ∀ i : ℤ, R ≤ |(i:ℝ)| → v i = 0
def apr (x : ℝ) : ℝ := Int.fract x * (1 - Int.fract x)
def bias (L : ℝ) (k : ℕ) : ℝ := ∑ᶠ i : ℤ, apr (ref L (i+k) - ref L i)
def Good (L : ℝ) (v : ℤ → ℝ) : Prop :=
  Width v (2*L+3) ∧ (∀ i, |v i - ref L i| ≤ 4) ∧
    ∀ k : ℕ, ∃ S : Finset ℤ, S.card ≤ 10 * (k+1) ∧
      ∀ i : ℤ, i ∉ S → |(v (i+k) - ref L (i+k)) - (v i - ref L i)| < 1 ∨
        ∃ j : ℤ, |j-i| ≤ 2 ∧ |(v (i+k) - v i) - (ref L (j+k) - ref L j)| < 1
def RayOK (L : ℝ) (n : ℕ) (q : ℕ → ℕ) : Prop :=
  (∑ᶠ i, q i) = n ∧ (∀ i : ℕ, 2*L ≤ (i:ℝ) → q i = 0) ∧
  (∀ i, q (i+1) ≤ q i ∧ q i ≤ q (i+1)+1) ∧
  (∀ i, |(q i:ℝ) - ref L i| ≤ 2) ∧
  ∃ b : ℕ, ∀ i j : ℕ, (i < b ↔ j < b) → ∃ t : ℕ, t ≤ 1 ∧
    |((q i:ℝ) - q j) - (ref L (↑(i+t)) - ref L (↑(j+t)))| < 1

section

/- 普通分拆与有限支撑路径的双向转换。第 i 条对角线有 v i 个格子。 -/
def ordProd {n : ℕ} (h : Fin n → Fin (n+1)) : ℝ :=
  ∏ i : Fin n, ∏ j ∈ Finset.range (h i : ℕ),
    (OMA.S_arxiv_2006_10183.hook h i j : ℝ)

def ordCost {n : ℕ} (h : Fin n → Fin (n+1)) : ℝ :=
  ∑ i : Fin n, ∑ j ∈ Finset.range (h i : ℕ),
    Real.log (OMA.S_arxiv_2006_10183.hook h i j : ℝ)

theorem ord_shape_exists (n : ℕ) :
    ∃ h : Fin n → Fin (n+1), OMA.S_arxiv_2006_10183.IsShape h := by
  let h : Fin n → Fin (n+1) := fun i => ⟨1, by have := i.isLt; omega⟩
  refine ⟨h, ?_, ?_⟩
  · intro i j hij
    exact le_rfl
  · simp [h]

theorem ord_hook_pos {n : ℕ} (h : Fin n → Fin (n+1)) (i : Fin n)
    {j : ℕ} (hj : j < (h i : ℕ)) :
    0 < OMA.S_arxiv_2006_10183.hook h i j := by
  unfold OMA.S_arxiv_2006_10183.hook
  omega

theorem ord_prod_pos {n : ℕ} (h : Fin n → Fin (n+1)) : 0 < ordProd h := by
  apply Finset.prod_pos
  intro i hi
  apply Finset.prod_pos
  intro j hj
  exact_mod_cast ord_hook_pos h i (Finset.mem_range.mp hj)

theorem ord_cost_eq_log {n : ℕ} (h : Fin n → Fin (n+1)) :
    ordCost h = Real.log (ordProd h) := by
  unfold ordCost ordProd
  rw [Real.log_prod]
  · apply Finset.sum_congr rfl
    intro i hi
    rw [Real.log_prod]
    intro j hj
    exact ne_of_gt (by exact_mod_cast ord_hook_pos h i (Finset.mem_range.mp hj))
  · intro i hi
    apply ne_of_gt
    apply Finset.prod_pos
    intro j hj
    exact_mod_cast ord_hook_pos h i (Finset.mem_range.mp hj)

theorem ord_values_finite (n : ℕ) :
    {d : ℝ | ∃ h : Fin n → Fin (n+1), OMA.S_arxiv_2006_10183.IsShape h ∧
      d = (n.factorial : ℝ) / ordProd h}.Finite := by
  apply (Set.finite_range (fun h : Fin n → Fin (n+1) =>
    (n.factorial : ℝ) / ordProd h)).subset
  rintro d ⟨h, hh, rfl⟩
  exact ⟨h, rfl⟩

theorem ord_values_nonempty (n : ℕ) :
    {d : ℝ | ∃ h : Fin n → Fin (n+1), OMA.S_arxiv_2006_10183.IsShape h ∧
      d = (n.factorial : ℝ) / ordProd h}.Nonempty := by
  obtain ⟨h, hh⟩ := ord_shape_exists n
  exact ⟨_, h, hh, rfl⟩

theorem ord_max_attained (n : ℕ) :
    ∃ h : Fin n → Fin (n+1), OMA.S_arxiv_2006_10183.IsShape h ∧
      OMA.S_arxiv_2006_10183.ordinaryMax n = (n.factorial : ℝ) / ordProd h := by
  exact (ord_values_nonempty n).csSup_mem (ord_values_finite n)

theorem ord_max_pos (n : ℕ) : 0 < OMA.S_arxiv_2006_10183.ordinaryMax n := by
  obtain ⟨h, hh, he⟩ := ord_max_attained n
  rw [he]
  exact div_pos (by exact_mod_cast Nat.factorial_pos n) (ord_prod_pos h)

theorem ord_cost_min (n : ℕ) :
    (∃ h : Fin n → Fin (n+1), OMA.S_arxiv_2006_10183.IsShape h ∧ ordCost h = oh n) ∧
    ∀ h : Fin n → Fin (n+1), OMA.S_arxiv_2006_10183.IsShape h → oh n ≤ ordCost h := by
  have hn : (n.factorial : ℝ) ≠ 0 := by positivity
  constructor
  · obtain ⟨h, hh, he⟩ := ord_max_attained n
    refine ⟨h, hh, ?_⟩
    rw [ord_cost_eq_log, oh, he, Real.log_div hn (ne_of_gt (ord_prod_pos h))]
    ring
  · intro h hh
    have hle : (n.factorial : ℝ) / ordProd h ≤ OMA.S_arxiv_2006_10183.ordinaryMax n :=
      le_csSup (ord_values_finite n).bddAbove ⟨h, hh, rfl⟩
    have hp : 0 < (n.factorial : ℝ) / ordProd h :=
      div_pos (by positivity) (ord_prod_pos h)
    have hl := Real.log_le_log hp hle
    rw [Real.log_div hn (ne_of_gt (ord_prod_pos h))] at hl
    rw [oh, ord_cost_eq_log]
    linarith

theorem ord_min_of_correspondence
    (forward : ∀ n (h : Fin n → Fin (n+1)), OMA.S_arxiv_2006_10183.IsShape h →
      ∃ v, Path v ∧ mass v = n ∧ hooks v = ordCost h)
    (backward : ∀ (n : ℕ) (v : ℤ → ℝ), Path v → mass v = n →
      ∃ h : Fin n → Fin (n+1), OMA.S_arxiv_2006_10183.IsShape h ∧ ordCost h = hooks v)
    (n : ℕ) :
    (∃ v, Path v ∧ mass v = n ∧ hooks v = oh n) ∧
      ∀ v, Path v → mass v = n → oh n ≤ hooks v := by
  obtain ⟨⟨h, hh, hc⟩, hmin⟩ := ord_cost_min n
  constructor
  · obtain ⟨v, hv, hm, he⟩ := forward n h hh
    exact ⟨v, hv, hm, he.trans hc⟩
  · intro v hv hm
    obtain ⟨h, hh, he⟩ := backward n v hv hm
    rw [← he]
    exact hmin h hh

theorem ord_step_neg {v : ℤ → ℝ} (hv : Path v) {i : ℤ} (hi : i < 0) :
    v i ≤ v (i+1) ∧ v (i+1) ≤ v i + 1 := by
  have h := hv.2 i
  simp only [occ, if_pos hi] at h
  rcases h with h | h <;> constructor <;> linarith

theorem ord_step_nonneg {v : ℤ → ℝ} (hv : Path v) {i : ℤ} (hi : 0 ≤ i) :
    v (i+1) ≤ v i ∧ v i ≤ v (i+1) + 1 := by
  have h := hv.2 i
  simp only [occ, if_neg (not_lt.mpr hi), add_zero] at h
  rcases h with h | h <;> constructor <;> linarith

theorem ord_mono_neg {v : ℤ → ℝ} (hv : Path v) :
    MonotoneOn v (Set.Iic 0) := by
  apply monotoneOn_of_le_add_one (Set.ordConnected_Iic)
  intro i hmax hi hi1
  exact (ord_step_neg hv (by simp only [Set.mem_Iic] at hi1; omega)).1

theorem ord_anti_nonneg {v : ℤ → ℝ} (hv : Path v) :
    AntitoneOn v (Set.Ici 0) := by
  apply antitoneOn_of_add_one_le (Set.ordConnected_Ici)
  intro i hmax hi hi1
  exact (ord_step_nonneg hv hi).1

theorem ord_nonneg {v : ℤ → ℝ} (hv : Path v) (i : ℤ) : 0 ≤ v i := by
  by_cases hi : i ≤ 0
  · obtain ⟨a, ha⟩ := hv.1.bddBelow
    have hz : v (min a i - 1) = 0 := by
      by_contra h
      have := ha h
      have := min_le_left a i
      omega
    have hle := ord_mono_neg hv (show min a i - 1 ∈ Set.Iic 0 by
      simp only [Set.mem_Iic]; have := min_le_right a i; omega) hi
      (show min a i - 1 ≤ i by have := min_le_right a i; omega)
    rwa [hz] at hle
  · obtain ⟨a, ha⟩ := hv.1.bddAbove
    have hz : v (max a i + 1) = 0 := by
      by_contra h
      have := ha h
      have := le_max_left a i
      omega
    have hle := ord_anti_nonneg hv (show i ∈ Set.Ici 0 by
      simp only [Set.mem_Ici]; omega)
      (show max a i + 1 ∈ Set.Ici 0 by
        simp only [Set.mem_Ici]; have := le_max_right a i; omega)
      (show i ≤ max a i + 1 by have := le_max_right a i; omega)
    rwa [hz] at hle

theorem ord_integer {v : ℤ → ℝ} (hv : Path v) (i : ℤ) :
    ∃ z : ℤ, v i = z := by
  obtain ⟨a, ha⟩ := hv.1.bddAbove
  have hz : v (a+1) = 0 := by
    by_contra h
    have := ha h
    omega
  induction i using Int.inductionOn' (b := a+1) with
  | zero => exact ⟨0, by simpa using hz⟩
  | succ i hi ih =>
    obtain ⟨z, hz⟩ := ih
    have h := hv.2 i
    by_cases hi : i < 0
    · simp only [occ, if_pos hi] at h
      rcases h with h | h
      · exact ⟨z+1, by push_cast; linarith⟩
      · exact ⟨z, by linarith⟩
    · simp only [occ, if_neg hi, add_zero] at h
      rcases h with h | h
      · exact ⟨z, by linarith⟩
      · exact ⟨z-1, by push_cast; linarith⟩
  | pred i hi ih =>
    obtain ⟨z, hz⟩ := ih
    have h := hv.2 (i-1)
    have he : i-1+1 = i := by omega
    by_cases hi : i-1 < 0
    · simp only [occ, if_pos hi, he] at h
      rcases h with h | h
      · exact ⟨z-1, by push_cast; linarith⟩
      · exact ⟨z, by linarith⟩
    · simp only [occ, if_neg hi, add_zero, he] at h
      rcases h with h | h
      · exact ⟨z, by linarith⟩
      · exact ⟨z+1, by push_cast; linarith⟩

theorem ord_nat {v : ℤ → ℝ} (hv : Path v) (i : ℤ) :
    ∃ k : ℕ, v i = k := by
  obtain ⟨z, hz⟩ := ord_integer hv i
  have h := ord_nonneg hv i
  rw [hz] at h
  have hz0 : 0 ≤ z := by exact_mod_cast h
  exact ⟨z.toNat, by rw [hz, ← Int.cast_natCast, Int.toNat_of_nonneg hz0]⟩

theorem ord_one_le {v : ℤ → ℝ} (hv : Path v) {i : ℤ} (hi : v i ≠ 0) : 1 ≤ v i := by
  obtain ⟨k, hk⟩ := ord_nat hv i
  rw [hk] at hi ⊢
  have hk0 : k ≠ 0 := by exact_mod_cast hi
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk0

theorem ord_sum_le_mass {v : ℤ → ℝ} (hv : Path v) (s : Finset ℤ) :
    ∑ i ∈ s, v i ≤ mass v := by
  classical
  let t := hv.1.toFinset ∪ s
  have he : mass v = ∑ i ∈ t, v i := by
    apply finsum_eq_sum_of_support_subset
    intro i hi
    exact Finset.mem_union_left _ (hv.1.mem_toFinset.mpr hi)
  rw [he]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · exact Finset.subset_union_right
  · intro i hi hni
    exact ord_nonneg hv i

theorem ord_vanishing_right {n : ℕ} {v : ℤ → ℝ} (hv : Path v) (hm : mass v = n)
    {i : ℤ} (hi : (n : ℤ) ≤ i) : v i = 0 := by
  by_contra h
  have h1 := ord_one_le hv h
  have hs : (n : ℝ) + 1 ≤ ∑ j ∈ Finset.Icc (0 : ℤ) n, v j := by
    calc
      (n : ℝ) + 1 = ∑ j ∈ Finset.Icc (0 : ℤ) n, (1 : ℝ) := by simp
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro j hj
        obtain ⟨hj0, hjn⟩ := Finset.mem_Icc.mp hj
        exact h1.trans (ord_anti_nonneg hv hj0 (by change 0 ≤ i; omega) (by omega))
  have hmass := ord_sum_le_mass hv (Finset.Icc (0 : ℤ) n)
  rw [hm] at hmass
  linarith

theorem ord_vanishing_left {n : ℕ} {v : ℤ → ℝ} (hv : Path v) (hm : mass v = n)
    {i : ℤ} (hi : i ≤ -(n : ℤ)) : v i = 0 := by
  by_contra h
  have h1 := ord_one_le hv h
  have hs : (n : ℝ) + 1 ≤ ∑ j ∈ Finset.Icc (-(n : ℤ)) 0, v j := by
    calc
      (n : ℝ) + 1 = ∑ j ∈ Finset.Icc (-(n : ℤ)) 0, (1 : ℝ) := by simp [add_comm]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro j hj
        obtain ⟨hjn, hj0⟩ := Finset.mem_Icc.mp hj
        exact h1.trans (ord_mono_neg hv (by change i ≤ 0; omega) hj0 (by omega))
  have hmass := ord_sum_le_mass hv (Finset.Icc (-(n : ℤ)) 0)
  rw [hm] at hmass
  linarith

theorem ord_support_bound {n : ℕ} {v : ℤ → ℝ} (hv : Path v) (hm : mass v = n)
    (i : ℤ) (hi : (n : ℤ) ≤ |i|) : v i = 0 := by
  rcases le_abs.mp hi with hi | hi
  · exact ord_vanishing_right hv hm hi
  · exact ord_vanishing_left hv hm (by omega)

theorem ord_occ_right {n : ℕ} {v : ℤ → ℝ} (hv : Path v) (hm : mass v = n)
    {i : ℤ} (hi : (n : ℤ) ≤ i) : occ v i = 0 := by
  rw [occ, ord_vanishing_right hv hm hi,
    ord_vanishing_right hv hm (show (n : ℤ) ≤ i+1 by omega)]
  simp [show ¬i < 0 by omega]

theorem ord_occ_left {n : ℕ} {v : ℤ → ℝ} (hv : Path v) (hm : mass v = n)
    {i : ℤ} (hi : i < -(n : ℤ)) : occ v i = 1 := by
  rw [occ, ord_vanishing_left hv hm (show i ≤ -(n : ℤ) by omega),
    ord_vanishing_left hv hm (show i+1 ≤ -(n : ℤ) by omega)]
  simp [show i < 0 by omega]

def ordDiag {n : ℕ} (h : Fin n → Fin (n+1)) (i : ℤ) : ℝ :=
  ∑ k : Fin n, if -(k : ℤ) ≤ i ∧ i < (h k : ℤ) - k then 1 else 0

def ordEnd {n : ℕ} (h : Fin n → Fin (n+1)) (k : Fin n) : ℤ :=
  (h k : ℤ) - k - 1

theorem ord_diag_right {n : ℕ} (h : Fin n → Fin (n+1)) {i : ℤ}
    (hi : (n : ℤ) ≤ i) : ordDiag h i = 0 := by
  apply Finset.sum_eq_zero
  intro k hk
  have hh := (h k).isLt
  have hk0 := k.isLt
  have hneg : ¬ (-(k : ℤ) ≤ i ∧ i < (h k : ℤ) - k) := by
    push_cast
    omega
  exact if_neg hneg

theorem ord_diag_left {n : ℕ} (h : Fin n → Fin (n+1)) {i : ℤ}
    (hi : i ≤ -(n : ℤ)) : ordDiag h i = 0 := by
  apply Finset.sum_eq_zero
  intro k hk
  have hk0 := k.isLt
  have hneg : ¬ (-(k : ℤ) ≤ i ∧ i < (h k : ℤ) - k) := by
    push_cast
    omega
  exact if_neg hneg

theorem ord_diag_finite {n : ℕ} (h : Fin n → Fin (n+1)) :
    (Function.support (ordDiag h)).Finite := by
  apply (Set.finite_Icc (-(n : ℤ)) n).subset
  intro i hi
  have hne : ordDiag h i ≠ 0 := hi
  constructor
  · by_contra hlt
    exact hne (ord_diag_left h (by omega))
  · by_contra hgt
    exact hne (ord_diag_right h (by omega))

theorem ord_interval_diff (a b i : ℤ) (hab : a ≤ b) :
    ((if a ≤ i ∧ i < b then 1 else 0) : ℝ) -
      (if a ≤ i+1 ∧ i+1 < b then 1 else 0) =
      (if b-1 = i then 1 else 0) - (if a-1 = i then 1 else 0) := by
  split_ifs <;> norm_num <;> omega

theorem ord_end_strictAnti {n : ℕ} {h : Fin n → Fin (n+1)}
    (hh : Antitone h) : StrictAnti (ordEnd h) := by
  intro i j hij
  have hhij : (h j : ℕ) ≤ (h i : ℕ) := hh (le_of_lt hij)
  have hij' : (i : ℕ) < (j : ℕ) := hij
  unfold ordEnd
  push_cast
  omega

theorem ord_diag_diff {n : ℕ} (h : Fin n → Fin (n+1)) (i : ℤ) :
    ordDiag h i - ordDiag h (i+1) =
      (∑ k : Fin n, if ordEnd h k = i then (1 : ℝ) else 0) -
      (∑ k : Fin n, if -(k : ℤ)-1 = i then (1 : ℝ) else 0) := by
  simp only [ordDiag, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  exact ord_interval_diff _ _ _ (by have := (h k).isLt; push_cast; omega)

theorem ord_baseline_sum (n : ℕ) (i : ℤ) (hi : -(n : ℤ) ≤ i) :
    (∑ k : Fin n, if -(k : ℤ)-1 = i then (1 : ℝ) else 0) = if i < 0 then 1 else 0 := by
  by_cases hi0 : i < 0
  · rw [if_pos hi0]
    let k : Fin n := ⟨(-i-1).toNat, by omega⟩
    have hk : -(k : ℤ)-1 = i := by dsimp [k]; omega
    rw [Finset.sum_eq_single k]
    · exact if_pos hk
    · intro j hj hjk
      apply if_neg
      intro hj
      apply hjk
      apply Fin.ext
      have : (j : ℤ) = (k : ℤ) := by omega
      exact_mod_cast this
    · simp
  · rw [if_neg hi0]
    apply Finset.sum_eq_zero
    intro k hk
    apply if_neg
    have hk0 : 0 ≤ (k : ℤ) := by positivity
    omega

theorem ord_diag_occ {n : ℕ} (h : Fin n → Fin (n+1)) (i : ℤ)
    (hi : -(n : ℤ) ≤ i) :
    occ (ordDiag h) i = ∑ k : Fin n, if ordEnd h k = i then (1 : ℝ) else 0 := by
  rw [occ, ord_diag_diff, ord_baseline_sum n i hi]
  ring

theorem ord_diag_path {n : ℕ} {h : Fin n → Fin (n+1)} (hh : Antitone h) :
    Path (ordDiag h) := by
  classical
  refine ⟨ord_diag_finite h, ?_⟩
  intro i
  by_cases hi : i < -(n : ℤ)
  · right
    rw [occ, ord_diag_left h (by omega), ord_diag_left h (by omega)]
    simp [show i < 0 by omega]
  · rw [ord_diag_occ h i (by omega)]
    by_cases hex : ∃ k, ordEnd h k = i
    · obtain ⟨k, hk⟩ := hex
      right
      rw [Finset.sum_eq_single k]
      · exact if_pos hk
      · intro j hj hjk
        apply if_neg
        intro hj
        exact hjk ((ord_end_strictAnti hh).injective (hj.trans hk.symm))
      · simp
    · left
      apply Finset.sum_eq_zero
      intro k hk
      exact if_neg (fun hk => hex ⟨k, hk⟩)

theorem ord_interval_support (a b : ℤ) :
    (Function.support (fun i : ℤ => if a ≤ i ∧ i < b then (1 : ℝ) else 0)).Finite := by
  apply (Set.finite_Ico a b).subset
  intro i hi
  by_contra h
  exact hi (if_neg h)

theorem ord_interval_mass (a b : ℤ) (hab : a ≤ b) :
    (∑ᶠ i : ℤ, if a ≤ i ∧ i < b then (1 : ℝ) else 0) = (b-a : ℤ) := by
  rw [finsum_eq_sum_of_support_subset _ (s := Finset.Ico a b)]
  · simp only [Finset.sum_ite_of_true (fun i hi => Finset.mem_Ico.mp hi)]
    simp only [Finset.sum_const, Int.card_Ico, nsmul_eq_mul, mul_one]
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
  · intro i hi
    simp only [Finset.mem_coe, Finset.mem_Ico]
    by_contra h
    exact hi (if_neg h)

theorem ord_diag_mass {n : ℕ} (h : Fin n → Fin (n+1)) :
    mass (ordDiag h) = ∑ k : Fin n, (h k : ℝ) := by
  unfold mass ordDiag
  rw [finsum_sum_comm]
  · apply Finset.sum_congr rfl
    intro k hk
    rw [ord_interval_mass _ _ (by omega)]
    push_cast
    ring
  · intro k hk
    exact ord_interval_support _ _

theorem ord_diag_mass_shape {n : ℕ} {h : Fin n → Fin (n+1)}
    (hh : OMA.S_arxiv_2006_10183.IsShape h) : mass (ordDiag h) = n := by
  rw [ord_diag_mass]
  exact_mod_cast hh.2

theorem ord_occ_injective {v w : ℤ → ℝ}
    (hv : (Function.support v).Finite) (hw : (Function.support w).Finite)
    (he : ∀ i, occ v i = occ w i) : v = w := by
  obtain ⟨a, ha⟩ := (hv.union hw).bddAbove
  have hv0 : v (a+1) = 0 := by
    by_contra h
    have := ha (Or.inl h)
    omega
  have hw0 : w (a+1) = 0 := by
    by_contra h
    have := ha (Or.inr h)
    omega
  funext i
  induction i using Int.inductionOn' (b := a+1) with
  | zero => rw [hv0, hw0]
  | succ i hi ih =>
    have hh := he i
    unfold occ at hh
    linarith
  | pred i hi ih =>
    have hh := he (i-1)
    simp only [occ, show i-1+1 = i by omega] at hh
    linarith

def ordOccupied (n : ℕ) (v : ℤ → ℝ) : Finset ℤ :=
  (Finset.Ico (-(n : ℤ)) n).filter (fun i => occ v i = 1)

theorem ord_occupied_card {n : ℕ} {v : ℤ → ℝ} (hv : Path v) (hm : mass v = n) :
    (ordOccupied n v).card = n := by
  have hb : (Finset.Ico (-(n : ℤ)) n).filter (fun i => i < 0) =
      Finset.Ico (-(n : ℤ)) 0 := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_Ico]
    omega
  have hc : ((ordOccupied n v).card : ℝ) = n := calc
    ((ordOccupied n v).card : ℝ) =
        ∑ i ∈ Finset.Ico (-(n : ℤ)) n, if occ v i = 1 then (1 : ℝ) else 0 := by
      simp [ordOccupied]
    _ = ∑ i ∈ Finset.Ico (-(n : ℤ)) n, occ v i := by
      apply Finset.sum_congr rfl
      intro i hi
      rcases hv.2 i with h | h <;> simp [h]
    _ = n := by
      simp only [occ, Finset.sum_add_distrib]
      rw [Finset.sum_Ico_int_sub,
        ord_vanishing_left hv hm (by omega), ord_vanishing_right hv hm (by omega)]
      simp only [sub_self, zero_add, Finset.sum_boole, hb]
      simp
  exact_mod_cast hc

theorem ord_shape_of_positions {n : ℕ} (p : Fin n → ℤ) (hp : StrictAnti p)
    (hb : ∀ k, -(n : ℤ) ≤ p k ∧ p k < n) :
    ∃ h : Fin n → Fin (n+1), Antitone h ∧ ∀ k, ordEnd h k = p k := by
  have ha : Antitone (fun k : Fin n => p k + (k : ℤ) + 1) := by
    cases n with
    | zero => intro i; exact Fin.elim0 i
    | succ m =>
      apply Fin.antitone_iff_succ_le.mpr
      intro k
      have h := hp (show k.castSucc < k.succ from Fin.castSucc_lt_succ)
      simp only [Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
      omega
  have hl : ∀ k : Fin n, 0 ≤ p k + (k : ℤ) + 1 := by
    intro k
    let l : Fin n := ⟨n-1, by have := k.isLt; omega⟩
    have hkl : k ≤ l := by dsimp [l]; exact Nat.le_sub_one_of_lt k.isLt
    have h := ha hkl
    have hb' := (hb l).1
    dsimp [l] at h hb'
    have := k.isLt
    omega
  have hu : ∀ k : Fin n, p k + (k : ℤ) + 1 ≤ n := by
    intro k
    let z : Fin n := ⟨0, by have := k.isLt; omega⟩
    have hzk : z ≤ k := by change 0 ≤ (k : ℕ); omega
    have h := ha hzk
    have hb' := (hb z).2
    dsimp [z] at h hb'
    omega
  let h : Fin n → Fin (n+1) := fun k =>
    ⟨(p k + (k : ℤ) + 1).toNat, by have := hl k; have := hu k; omega⟩
  refine ⟨h, ?_, ?_⟩
  · intro i j hij
    change (p j + (j : ℤ) + 1).toNat ≤ (p i + (i : ℤ) + 1).toNat
    exact Int.toNat_le_toNat (ha hij)
  · intro k
    change ((p k + (k : ℤ) + 1).toNat : ℤ) - k - 1 = p k
    rw [Int.toNat_of_nonneg (hl k)]
    omega

theorem ord_path_representation {n : ℕ} {v : ℤ → ℝ} (hv : Path v) (hm : mass v = n) :
    ∃ h : Fin n → Fin (n+1), OMA.S_arxiv_2006_10183.IsShape h ∧ ordDiag h = v := by
  classical
  let s := ordOccupied n v
  have hc : s.card = n := ord_occupied_card hv hm
  let p : Fin n → ℤ := fun k => s.orderEmbOfFin hc k.rev
  have hp : StrictAnti p := by
    intro i j hij
    apply (s.orderEmbOfFin hc).strictMono
    exact Fin.rev_lt_rev.mpr hij
  have hmem : ∀ k, p k ∈ s := fun k => s.orderEmbOfFin_mem hc k.rev
  have hrange : ∀ i ∈ s, ∃ k, p k = i := by
    intro i hi
    let k := (s.orderIsoOfFin hc).symm ⟨i, hi⟩
    refine ⟨k.rev, ?_⟩
    change ↑(s.orderIsoOfFin hc k.rev.rev) = i
    simp [k]
  have hb : ∀ k, -(n : ℤ) ≤ p k ∧ p k < n := by
    intro k
    exact Finset.mem_Ico.mp (Finset.mem_filter.mp (hmem k)).1
  obtain ⟨h, hh, he⟩ := ord_shape_of_positions p hp hb
  have heq : ordDiag h = v := by
    apply ord_occ_injective (ord_diag_finite h) hv.1
    intro i
    by_cases hi : i < -(n : ℤ)
    · rw [ord_occ_left hv hm hi, occ,
        ord_diag_left h (by omega), ord_diag_left h (by omega)]
      simp [show i < 0 by omega]
    · by_cases hi' : (n : ℤ) ≤ i
      · rw [ord_occ_right hv hm hi', occ, ord_diag_right h hi', ord_diag_right h (by omega)]
        simp [show ¬i < 0 by omega]
      · rw [ord_diag_occ h i (by omega)]
        simp only [he]
        rcases hv.2 i with ho | ho
        · rw [ho]
          apply Finset.sum_eq_zero
          intro k hk
          apply if_neg
          intro hki
          have hk' := (Finset.mem_filter.mp (hmem k)).2
          rw [hki, ho] at hk'
          norm_num at hk'
        · have his : i ∈ s := Finset.mem_filter.mpr
            ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ho⟩
          obtain ⟨k, hk⟩ := hrange i his
          rw [ho, Finset.sum_eq_single k]
          · exact if_pos hk
          · intro j hj hjk
            exact if_neg (fun hj => hjk (hp.injective (hj.trans hk.symm)))
          · simp
  refine ⟨h, ⟨hh, ?_⟩, heq⟩
  have hmass : (∑ k : Fin n, (h k : ℝ)) = (n : ℝ) := by
    rw [← ord_diag_mass, heq, hm]
  exact_mod_cast hmass

def ordWidth {n : ℕ} (h : Fin n → Fin (n+1)) (j : ℕ) : ℕ :=
  (Finset.univ.filter (fun k : Fin n => j < (h k : ℕ))).card

def ordHole {n : ℕ} (h : Fin n → Fin (n+1)) (j : Fin n) : ℤ :=
  (j : ℤ) - ordWidth h j

theorem ord_width_le {n : ℕ} (h : Fin n → Fin (n+1)) (j : ℕ) : ordWidth h j ≤ n := by
  exact (Finset.card_filter_le _ _).trans_eq (by simp)

theorem ord_width_anti {n : ℕ} (h : Fin n → Fin (n+1)) : Antitone (ordWidth h) := by
  intro i j hij
  apply Finset.card_le_card
  intro k hk
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
  omega

theorem ord_hole_strictMono {n : ℕ} (h : Fin n → Fin (n+1)) : StrictMono (ordHole h) := by
  intro i j hij
  have hw := ord_width_anti h (show (i : ℕ) ≤ (j : ℕ) from le_of_lt hij)
  have hij' : (i : ℕ) < (j : ℕ) := hij
  unfold ordHole
  omega

theorem ord_end_bounds {n : ℕ} (h : Fin n → Fin (n+1)) (k : Fin n) :
    -(n : ℤ) ≤ ordEnd h k ∧ ordEnd h k < n := by
  have hk := k.isLt
  have hh := (h k).isLt
  unfold ordEnd
  omega

theorem ord_hole_bounds {n : ℕ} (h : Fin n → Fin (n+1)) (j : Fin n) :
    -(n : ℤ) ≤ ordHole h j ∧ ordHole h j < n := by
  have hj := j.isLt
  have hw := ord_width_le h j
  unfold ordHole
  omega

theorem ord_width_lower {n : ℕ} {h : Fin n → Fin (n+1)} (hh : Antitone h)
    (k : Fin n) {j : ℕ} (hj : j < (h k : ℕ)) : (k : ℕ)+1 ≤ ordWidth h j := by
  have hs : Finset.Iic k ⊆ Finset.univ.filter (fun l : Fin n => j < (h l : ℕ)) := by
    intro l hl
    have hkl : (h k : ℕ) ≤ (h l : ℕ) := hh (Finset.mem_Iic.mp hl)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  simpa [Fin.card_Iic, ordWidth] using Finset.card_le_card hs

theorem ord_width_upper {n : ℕ} {h : Fin n → Fin (n+1)} (hh : Antitone h)
    (k : Fin n) {j : ℕ} (hj : (h k : ℕ) ≤ j) : ordWidth h j ≤ (k : ℕ) := by
  have hs : Finset.univ.filter (fun l : Fin n => j < (h l : ℕ)) ⊆ Finset.Iio k := by
    intro l hl
    have hl' := (Finset.mem_filter.mp hl).2
    apply Finset.mem_Iio.mpr
    by_contra hkl
    have hkl' : (h l : ℕ) ≤ (h k : ℕ) := hh (le_of_not_gt hkl)
    omega
  simpa [Fin.card_Iio, ordWidth] using Finset.card_le_card hs

theorem ord_hole_lt_end {n : ℕ} {h : Fin n → Fin (n+1)} (hh : Antitone h)
    (k j : Fin n) : ordHole h j < ordEnd h k ↔ (j : ℕ) < (h k : ℕ) := by
  by_cases hj : (j : ℕ) < (h k : ℕ)
  · have hw := ord_width_lower hh k hj
    simp only [hj, iff_true, ordHole, ordEnd]
    omega
  · have hw := ord_width_upper hh k (j := (j : ℕ)) (by omega)
    simp only [hj, iff_false, ordHole, ordEnd]
    omega

theorem ord_hole_ne_end {n : ℕ} {h : Fin n → Fin (n+1)} (hh : Antitone h)
    (k j : Fin n) : ordHole h j ≠ ordEnd h k := by
  by_cases hj : (j : ℕ) < (h k : ℕ)
  · exact ne_of_lt ((ord_hole_lt_end hh k j).mpr hj)
  · have hw := ord_width_upper hh k (j := (j : ℕ)) (by omega)
    unfold ordHole ordEnd
    omega

theorem ord_hook_difference {n : ℕ} {h : Fin n → Fin (n+1)} (hh : Antitone h)
    (k j : Fin n) (hj : (j : ℕ) < (h k : ℕ)) :
    (OMA.S_arxiv_2006_10183.hook h k j : ℝ) = (ordEnd h k : ℝ) - ordHole h j := by
  classical
  let r := Finset.univ.filter (fun l : Fin n => k < l ∧ (j : ℕ) < (h l : ℕ))
  have hd : Disjoint (Finset.Iic k) r := by
    apply Finset.disjoint_left.mpr
    intro l hl hr
    have hle := Finset.mem_Iic.mp hl
    have hlt := (Finset.mem_filter.mp hr).2.1
    exact (not_lt_of_ge hle) hlt
  have hu : Finset.Iic k ∪ r = Finset.univ.filter (fun l : Fin n => (j : ℕ) < (h l : ℕ)) := by
    ext l
    simp only [Finset.mem_union, Finset.mem_Iic, r, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro (hle | ⟨hlt, hcell⟩)
      · have hh' : (h k : ℕ) ≤ (h l : ℕ) := hh hle
        omega
      · exact hcell
    · intro hcell
      by_cases hle : l ≤ k
      · exact Or.inl hle
      · exact Or.inr ⟨lt_of_not_ge hle, hcell⟩
  have hc : ordWidth h j = (k : ℕ)+1+r.card := by
    rw [ordWidth, ← hu, Finset.card_union_of_disjoint hd, Fin.card_Iic]
  have hc' : (ordWidth h j : ℤ) = (k : ℤ)+1+(r.card : ℤ) := by exact_mod_cast hc
  have he : (OMA.S_arxiv_2006_10183.hook h k j : ℤ) = ordEnd h k - ordHole h j := by
    unfold OMA.S_arxiv_2006_10183.hook ordEnd ordHole
    rw [Nat.cast_add, Nat.cast_sub (Nat.le_of_lt hj)]
    change (h k : ℤ) - (j : ℤ) + (r.card : ℤ) = (h k : ℤ) - (k : ℤ) - 1 - ((j : ℤ) - (ordWidth h j : ℤ))
    omega
  exact_mod_cast he

theorem ord_boundary_cover {n : ℕ} {h : Fin n → Fin (n+1)} (hh : Antitone h)
    {i : ℤ} (hi : -(n : ℤ) ≤ i ∧ i < n) :
    (∃ k, ordEnd h k = i) ∨ (∃ j, ordHole h j = i) := by
  classical
  let a := Finset.univ.image (ordEnd h)
  let b := Finset.univ.image (ordHole h)
  let c := Finset.Ico (-(n : ℤ)) n
  have ha : a.card = n := by
    rw [Finset.card_image_of_injective _ (ord_end_strictAnti hh).injective]
    simp
  have hb : b.card = n := by
    rw [Finset.card_image_of_injective _ (ord_hole_strictMono h).injective]
    simp
  have hc : c.card = n+n := by
    dsimp [c]
    rw [Int.card_Ico]
    omega
  have hd : Disjoint a b := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, hj, he⟩ := Finset.mem_image.mp hy
    exact ord_hole_ne_end hh k j he
  have hsub : a ∪ b ⊆ c := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_Ico.mpr (ord_end_bounds h k)
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_Ico.mpr (ord_hole_bounds h j)
  have he : a ∪ b = c := Finset.eq_of_subset_of_card_le hsub (by
    rw [Finset.card_union_of_disjoint hd, ha, hb, hc])
  have him : i ∈ a ∪ b := by rw [he]; exact Finset.mem_Ico.mpr hi
  simpa [a, b] using him

theorem ord_diag_occ_end {n : ℕ} {h : Fin n → Fin (n+1)} (hh : Antitone h)
    (k : Fin n) : occ (ordDiag h) (ordEnd h k) = 1 := by
  classical
  rw [ord_diag_occ h _ (ord_end_bounds h k).1, Finset.sum_eq_single k]
  · simp
  · intro l hl hlk
    exact if_neg (fun he => hlk ((ord_end_strictAnti hh).injective he))
  · simp

theorem ord_diag_occ_hole {n : ℕ} {h : Fin n → Fin (n+1)} (hh : Antitone h)
    (j : Fin n) : occ (ordDiag h) (ordHole h j) = 0 := by
  rw [ord_diag_occ h _ (ord_hole_bounds h j).1]
  apply Finset.sum_eq_zero
  intro k hk
  exact if_neg (ord_hole_ne_end hh k j).symm

theorem ord_diag_occ_left {n : ℕ} (h : Fin n → Fin (n+1)) {i : ℤ}
    (hi : i < -(n : ℤ)) : occ (ordDiag h) i = 1 := by
  rw [occ, ord_diag_left h (by omega), ord_diag_left h (by omega)]
  simp [show i < 0 by omega]

theorem ord_diag_occ_right {n : ℕ} (h : Fin n → Fin (n+1)) {i : ℤ}
    (hi : (n : ℤ) ≤ i) : occ (ordDiag h) i = 0 := by
  rw [occ, ord_diag_right h hi, ord_diag_right h (by omega)]
  simp [show ¬i < 0 by omega]

def ordTerm (v : ℤ → ℝ) (i j : ℤ) : ℝ :=
  if i < j then (1 - occ v i) * occ v j * Real.log ((j : ℝ)-i) else 0

theorem ord_term_zero_left {v : ℤ → ℝ} {i : ℤ} (hi : occ v i = 1) (j : ℤ) :
    ordTerm v i j = 0 := by simp [ordTerm, hi]

theorem ord_term_zero_right {v : ℤ → ℝ} (i : ℤ) {j : ℤ} (hj : occ v j = 0) :
    ordTerm v i j = 0 := by simp [ordTerm, hj]

theorem ord_term_zero_order (v : ℤ → ℝ) {i j : ℤ} (hij : j ≤ i) :
    ordTerm v i j = 0 := by simp [ordTerm, not_lt.mpr hij]

theorem ord_finsum_range {n : ℕ} (e : Fin n → ℤ) (he : Injective e) (f : ℤ → ℝ)
    (hz : ∀ i, (∀ k, e k ≠ i) → f i = 0) : (∑ᶠ i, f i) = ∑ k, f (e k) := by
  classical
  rw [finsum_eq_sum_of_support_subset f (s := Finset.univ.image e)]
  · exact Finset.sum_image (fun x hx y hy hxy => he hxy)
  · intro i hi
    simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and]
    by_contra hn
    apply hi
    apply hz i
    simpa using hn

theorem ord_diag_hooks {n : ℕ} {h : Fin n → Fin (n+1)} (hh : Antitone h) :
    hooks (ordDiag h) = ordCost h := by
  classical
  have hout : ∀ i, (∀ j, ordHole h j ≠ i) →
      (∑ᶠ l, ordTerm (ordDiag h) i l) = 0 := by
    intro i hi
    apply finsum_eq_zero_of_forall_eq_zero
    intro l
    by_cases hl : i < -(n : ℤ)
    · exact ord_term_zero_left (ord_diag_occ_left h hl) l
    · by_cases hr : (n : ℤ) ≤ i
      · by_cases hil : i < l
        · exact ord_term_zero_right i (ord_diag_occ_right h (by omega))
        · exact ord_term_zero_order _ (by omega)
      · rcases ord_boundary_cover hh (i := i) ⟨by omega, by omega⟩ with ⟨k, hk⟩ | ⟨j, hj⟩
        · rw [← hk]
          exact ord_term_zero_left (ord_diag_occ_end hh k) l
        · exact False.elim (hi j hj)
  have hin : ∀ j : Fin n, ∀ l, (∀ k, ordEnd h k ≠ l) →
      ordTerm (ordDiag h) (ordHole h j) l = 0 := by
    intro j l hl
    by_cases hlo : l < -(n : ℤ)
    · have hb := (ord_hole_bounds h j).1
      exact ord_term_zero_order _ (by omega)
    · apply ord_term_zero_right
      rw [ord_diag_occ h l (by omega)]
      apply Finset.sum_eq_zero
      intro k hk
      exact if_neg (hl k)
  have hterm : ∀ k j : Fin n,
      ordTerm (ordDiag h) (ordHole h j) (ordEnd h k) =
      if (j : ℕ) < (h k : ℕ) then Real.log (OMA.S_arxiv_2006_10183.hook h k j : ℝ) else 0 := by
    intro k j
    simp only [ordTerm, ord_diag_occ_hole hh, ord_diag_occ_end hh, sub_zero, one_mul]
    by_cases hj : (j : ℕ) < (h k : ℕ)
    · rw [if_pos ((ord_hole_lt_end hh k j).mpr hj), if_pos hj,
        ← ord_hook_difference hh k j hj]
    · rw [if_neg (fun he => hj ((ord_hole_lt_end hh k j).mp he)), if_neg hj]
  change (∑ᶠ i, ∑ᶠ l, ordTerm (ordDiag h) i l) = ordCost h
  rw [ord_finsum_range (ordHole h) (ord_hole_strictMono h).injective _ hout]
  have hre : ∀ j : Fin n, (∑ᶠ l, ordTerm (ordDiag h) (ordHole h j) l) =
      ∑ k : Fin n, ordTerm (ordDiag h) (ordHole h j) (ordEnd h k) := by
    intro j
    exact ord_finsum_range (ordEnd h) (ord_end_strictAnti hh).injective _ (hin j)
  simp_rw [hre, hterm]
  rw [Finset.sum_comm]
  unfold ordCost
  apply Finset.sum_congr rfl
  intro k hk
  rw [← Finset.sum_range (n := n) (fun j : ℕ =>
    if j < (h k : ℕ) then Real.log (OMA.S_arxiv_2006_10183.hook h k j : ℝ) else 0)]
  have hf : (Finset.range n).filter (fun j => j < (h k : ℕ)) = Finset.range (h k : ℕ) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    have := (h k).isLt
    omega
  rw [← Finset.sum_filter, hf]

theorem ord_min (n : ℕ) :
    (∃ v, Path v ∧ mass v = n ∧ hooks v = oh n) ∧
      ∀ v, Path v → mass v = n → oh n ≤ hooks v := by
  apply ord_min_of_correspondence ?_ ?_ n
  · intro n h hh
    exact ⟨ordDiag h, ord_diag_path hh.1, ord_diag_mass_shape hh, ord_diag_hooks hh.1⟩
  · intro n v hv hm
    obtain ⟨h, hh, he⟩ := ord_path_representation hv hm
    exact ⟨h, hh, by rw [← he, ord_diag_hooks hh.1]⟩

end

section

/- 严格分拆加倍后得到大小为 2n 的普通图。中心高度是严格分拆的列数。 -/
private def strict_cell (a : ℕ) (i : ℤ) : ℝ :=
  if -(a : ℤ) < i ∧ i ≤ a then 1 else 0

lemma strict_dbl_sum (s : Finset ℕ) (i : ℤ) :
    dbl s i = ∑ a ∈ s, strict_cell a i := by
  classical
  unfold dbl ray strict_cell
  simp only [Finset.sum_boole]
  split_ifs with hi
  · apply congrArg (fun t : Finset ℕ => (t.card : ℝ))
    ext a
    simp only [Finset.mem_filter]
    have hnat : (i.natAbs : ℤ) = -i := by omega
    constructor
    · rintro ⟨hm, hn⟩
      exact ⟨hm, by omega, by omega⟩
    · rintro ⟨hm, hl, hr⟩
      exact ⟨hm, by omega⟩
  · apply congrArg (fun t : Finset ℕ => (t.card : ℝ))
    ext a
    simp only [Finset.mem_filter]
    have hnat : ((i-1).natAbs : ℤ) = i-1 := by omega
    constructor
    · rintro ⟨hm, hn⟩
      exact ⟨hm, by omega, by omega⟩
    · rintro ⟨hm, hl, hr⟩
      exact ⟨hm, by omega⟩

lemma strict_cell_support (a : ℕ) : (Function.support (strict_cell a)).Finite := by
  apply (Finset.Ioc (-(a:ℤ)) a).finite_toSet.subset
  intro i hi
  simpa [strict_cell, Function.mem_support] using hi

lemma strict_dbl_support (s : Finset ℕ) : (Function.support (dbl s)).Finite := by
  classical
  have he : dbl s = fun i => ∑ a ∈ s, strict_cell a i := funext (strict_dbl_sum s)
  rw [he]
  exact HasFiniteSupport.sum (fun a => strict_cell_support a) s

lemma strict_cell_mass (a : ℕ) : (∑ᶠ i, strict_cell a i) = 2 * (a:ℝ) := by
  classical
  rw [finsum_eq_sum_of_support_subset (s := Finset.Ioc (-(a:ℤ)) a)]
  · have he : ∀ i ∈ Finset.Ioc (-(a:ℤ)) a, strict_cell a i = 1 := by
      intro i hi
      exact if_pos (Finset.mem_Ioc.mp hi)
    rw [Finset.sum_congr rfl he, Finset.sum_const, nsmul_eq_mul, mul_one, Int.card_Ioc]
    have hh : ((a:ℤ) - -(a:ℤ)).toNat = 2*a := by omega
    rw [hh]
    push_cast
    ring
  · intro i hi
    simpa [strict_cell, Function.mem_support] using hi

lemma strict_dbl_mass (s : Finset ℕ) : mass (dbl s) = 2 * ∑ a ∈ s, (a:ℝ) := by
  classical
  unfold mass
  simp_rw [strict_dbl_sum]
  rw [finsum_sum_comm _ _ (fun a _ => strict_cell_support a)]
  simp_rw [strict_cell_mass]
  rw [Finset.mul_sum]

lemma strict_ray_step (s : Finset ℕ) (a : ℕ) :
    ray s a - ray s (a+1) = if a+1 ∈ s then 1 else 0 := by
  classical
  have he : s.filter (a < ·) = s.filter (a+1 < ·) ∪ s.filter (· = a+1) := by
    apply Finset.ext
    intro b
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hm, hab⟩
      by_cases h : a+1 < b
      · exact Or.inl ⟨hm, h⟩
      · exact Or.inr ⟨hm, by omega⟩
    · rintro (⟨hm, h⟩ | ⟨hm, h⟩) <;> exact ⟨hm, by omega⟩
  have hd : Disjoint (s.filter (a+1 < ·)) (s.filter (· = a+1)) := by
    apply Finset.disjoint_left.mpr
    intro b hb hc
    simp only [Finset.mem_filter] at hb hc
    omega
  unfold ray
  rw [he, Finset.card_union_of_disjoint hd, Nat.cast_add]
  simp only [Finset.filter_eq', add_sub_cancel_left]
  split_ifs <;> simp

lemma strict_occ_pos (s : Finset ℕ) (a : ℕ) (ha : 0 < a) :
    occ (dbl s) a = if a ∈ s then 1 else 0 := by
  have h0 : ¬ (a:ℤ) ≤ 0 := by omega
  have h1 : ¬ (a:ℤ)+1 ≤ 0 := by omega
  have h2 : ((a:ℤ)-1).natAbs = a-1 := by omega
  have h3 : ((a:ℤ)+1-1).natAbs = a := by omega
  simpa [occ, dbl, h0, h1, h2, h3, Nat.ne_of_gt ha, show ¬(a:ℤ)<0 by omega,
    Nat.sub_add_cancel (by omega : 1 ≤ a)] using strict_ray_step s (a-1)

lemma strict_occ_zero (s : Finset ℕ) : occ (dbl s) 0 = 0 := by
  simp [occ, dbl]

lemma strict_occ_neg (s : Finset ℕ) (a : ℕ) (ha : 0 < a) :
    occ (dbl s) (-(a:ℤ)) = if a ∈ s then 0 else 1 := by
  have h0 : -(a:ℤ) ≤ 0 := by omega
  have h1 : -(a:ℤ)+1 ≤ 0 := by omega
  have h2 : (-(a:ℤ)+1).natAbs = a-1 := by omega
  have hh := strict_ray_step s (a-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ a)] at hh
  simp only [occ, dbl, if_pos h0, if_pos h1, Int.natAbs_neg, Int.natAbs_natCast,
    h2, if_pos (show -(a:ℤ)<0 by omega)]
  split_ifs at hh ⊢ <;> linarith

lemma strict_dbl_zero (s : Finset ℕ) (hs : ∀ a ∈ s, 0 < a) : dbl s 0 = s.card := by
  simp only [dbl, le_refl, if_true, Int.natAbs_zero, ray]
  rw [Finset.filter_true_of_mem hs]

theorem dbl_path (s : Finset ℕ) (hs : ∀ a ∈ s, 0 < a) :
    Path (dbl s) ∧ mass (dbl s) = 2 * (∑ a ∈ s, (a:ℝ)) ∧ dbl s 0 = s.card := by
  refine ⟨⟨strict_dbl_support s, ?_⟩, strict_dbl_mass s, strict_dbl_zero s hs⟩
  intro i
  rcases lt_trichotomy i 0 with hi | hi | hi
  · have he : i = -(i.natAbs:ℤ) := by omega
    rw [he, strict_occ_neg s _ (by omega)]
    split_ifs <;> simp
  · subst i
    exact Or.inl (strict_occ_zero s)
  · have he : i = (i.natAbs:ℤ) := by omega
    rw [he, strict_occ_pos s _ (by omega)]
    split_ifs <;> simp

def strict_dim (n : ℕ) (s : Finset ℕ) : ℝ :=
  (n.factorial : ℝ) / (∏ a ∈ s, (a.factorial : ℝ)) *
    (∏ a ∈ s, ∏ b ∈ s.filter (· < a), ((a : ℝ) - b) / ((a : ℝ) + b))

def strict_cost (s : Finset ℕ) : ℝ :=
  (∑ a ∈ s, Real.log (a.factorial : ℝ)) -
    ∑ a ∈ s, ∑ b ∈ s.filter (· < a),
      (Real.log ((a:ℝ)-b) - Real.log ((a:ℝ)+b))

lemma strict_dim_pos (n : ℕ) (s : Finset ℕ) (hs : ∀ a ∈ s, 0 < a) :
    0 < strict_dim n s := by
  unfold strict_dim
  apply mul_pos
  · apply div_pos
    · exact_mod_cast Nat.factorial_pos n
    · exact Finset.prod_pos fun a _ => by exact_mod_cast Nat.factorial_pos a
  · apply Finset.prod_pos
    intro a ha
    apply Finset.prod_pos
    intro b hb
    have hba := (Finset.mem_filter.mp hb).2
    apply div_pos
    · exact sub_pos.mpr (by exact_mod_cast hba)
    · have ha' : (0:ℝ) < a := by exact_mod_cast hs a ha
      positivity

lemma strict_log_dim (n : ℕ) (s : Finset ℕ) (hs : ∀ a ∈ s, 0 < a) :
    Real.log (strict_dim n s) = Real.log (n.factorial:ℝ) - strict_cost s := by
  have hf : ∀ a : ℕ, (a.factorial:ℝ) ≠ 0 := fun a => by exact_mod_cast Nat.factorial_ne_zero a
  have hp : ∀ a ∈ s, ∀ b ∈ s.filter (· < a), 0 < ((a:ℝ)-b)/((a:ℝ)+b) := by
    intro a ha b hb
    have hba := (Finset.mem_filter.mp hb).2
    have ha' : (0:ℝ) < a := by exact_mod_cast hs a ha
    apply div_pos
    · exact sub_pos.mpr (by exact_mod_cast hba)
    · positivity
  unfold strict_dim strict_cost
  rw [Real.log_mul (div_ne_zero (hf n) (Finset.prod_ne_zero_iff.mpr (fun a _ => hf a)))
    (Finset.prod_ne_zero_iff.mpr (fun a ha => Finset.prod_ne_zero_iff.mpr (fun b hb => ne_of_gt (hp a ha b hb)))),
    Real.log_div (hf n) (Finset.prod_ne_zero_iff.mpr (fun a _ => hf a)),
    Real.log_prod (fun a _ => hf a),
    Real.log_prod (fun a ha => Finset.prod_ne_zero_iff.mpr (fun b hb => ne_of_gt (hp a ha b hb)))]
  have hh : (∑ a ∈ s, Real.log (∏ b ∈ s.filter (· < a), ((a:ℝ)-b)/((a:ℝ)+b))) =
      ∑ a ∈ s, ∑ b ∈ s.filter (· < a), (Real.log ((a:ℝ)-b)-Real.log ((a:ℝ)+b)) := by
    apply Finset.sum_congr rfl
    intro a ha
    rw [Real.log_prod (fun b hb => ne_of_gt (hp a ha b hb))]
    apply Finset.sum_congr rfl
    intro b hb
    have hba : (b:ℝ) < a := by exact_mod_cast (Finset.mem_filter.mp hb).2
    have ha' : (0:ℝ) < a := by exact_mod_cast hs a ha
    exact Real.log_div (ne_of_gt (sub_pos.mpr hba)) (ne_of_gt (by positivity))
  rw [hh]
  ring

private def strict_parts (n : ℕ) : Finset (Finset ℕ) :=
  ((Finset.range (n+1)).powerset).filter (fun s => (∀ a ∈ s, 0 < a) ∧ ∑ a ∈ s, a = n)

lemma strict_mem_parts (n : ℕ) (s : Finset ℕ) :
    s ∈ strict_parts n ↔ (∀ a ∈ s, 0 < a) ∧ ∑ a ∈ s, a = n := by
  classical
  simp only [strict_parts, Finset.mem_filter, Finset.mem_powerset]
  constructor
  · exact And.right
  · intro hs
    refine ⟨?_, hs⟩
    intro a ha
    apply Finset.mem_range.mpr
    have hh : a ≤ ∑ b ∈ s, b := Finset.single_le_sum (fun b _ => Nat.zero_le b) ha
    omega

lemma strict_parts_nonempty (n : ℕ) : (strict_parts n).Nonempty := by
  classical
  by_cases hn : n = 0
  · subst n
    exact ⟨∅, (strict_mem_parts 0 ∅).mpr (by simp)⟩
  · refine ⟨{n}, (strict_mem_parts n {n}).mpr ?_⟩
    simp [Nat.pos_of_ne_zero hn]

lemma strict_max_attained (n : ℕ) :
    ∃ s : Finset ℕ, (∀ a ∈ s, 0 < a) ∧ (∑ a ∈ s, a) = n ∧
      OMA.S_arxiv_2006_10183.strictMax n = strict_dim n s ∧
      ∀ t : Finset ℕ, (∀ a ∈ t, 0 < a) → (∑ a ∈ t, a) = n →
        strict_dim n t ≤ strict_dim n s := by
  classical
  obtain ⟨s, hs, hmax⟩ := (strict_parts n).exists_max_image (strict_dim n) (strict_parts_nonempty n)
  obtain ⟨hspos, hsn⟩ := (strict_mem_parts n s).mp hs
  have hmax' : ∀ t : Finset ℕ, (∀ a ∈ t, 0 < a) → (∑ a ∈ t, a) = n →
      strict_dim n t ≤ strict_dim n s := by
    intro t ht htn
    exact hmax t ((strict_mem_parts n t).mpr ⟨ht, htn⟩)
  refine ⟨s, hspos, hsn, ?_, hmax'⟩
  unfold OMA.S_arxiv_2006_10183.strictMax
  apply le_antisymm
  · apply csSup_le
    · exact ⟨strict_dim n s, s, hspos, hsn, rfl⟩
    · rintro d ⟨t, ht, htn, rfl⟩
      exact hmax' t ht htn
  · apply le_csSup
    · refine ⟨strict_dim n s, ?_⟩
      rintro d ⟨t, ht, htn, rfl⟩
      exact hmax' t ht htn
    · exact ⟨s, hspos, hsn, rfl⟩

lemma strict_occ_nat (s : Finset ℕ) (hs : ∀ a ∈ s, 0 < a) (a : ℕ) :
    occ (dbl s) a = if a ∈ s then 1 else 0 := by
  by_cases ha : a = 0
  · subst a
    have hz : 0 ∉ s := fun h => Nat.lt_irrefl 0 (hs 0 h)
    simp [strict_occ_zero, hz]
  · exact strict_occ_pos s a (Nat.pos_of_ne_zero ha)

private def strict_atom (i j : ℤ) (x : ℝ) (p : ℤ × ℤ) : ℝ :=
  if p = (i,j) then x else 0

lemma strict_atom_support (i j : ℤ) (x : ℝ) :
    HasFiniteSupport (strict_atom i j x) := by
  apply (Set.finite_singleton (i,j)).subset
  intro p hp
  by_contra hn
  have he : p ≠ (i,j) := by simpa using hn
  exact hp (by simp [strict_atom, he])

lemma strict_atom_sum (i j : ℤ) (x : ℝ) : (∑ᶠ p, strict_atom i j x p) = x := by
  rw [finsum_eq_single _ (i,j) (fun p hp => by simp [strict_atom, hp])]
  simp [strict_atom]

private def strict_NN (s : Finset ℕ) (p : ℤ × ℤ) : ℝ :=
  ∑ a ∈ s, ∑ b ∈ (Finset.range a).filter (fun b => 0 < b ∧ b ∉ s),
    strict_atom (-(a:ℤ)) (-(b:ℤ)) (Real.log ((a:ℝ)-b)) p
private def strict_PP (s : Finset ℕ) (p : ℤ × ℤ) : ℝ :=
  ∑ a ∈ s, ∑ b ∈ (Finset.range a).filter (fun b => b ∉ s),
    strict_atom b a (Real.log ((a:ℝ)-b)) p
private def strict_NP (s : Finset ℕ) (p : ℤ × ℤ) : ℝ :=
  ∑ a ∈ s, ∑ b ∈ s,
    strict_atom (-(a:ℤ)) b (Real.log ((a:ℝ)+b)) p

lemma strict_NN_support (s : Finset ℕ) : HasFiniteSupport (strict_NN s) := by
  exact HasFiniteSupport.sum (fun a => HasFiniteSupport.sum
    (fun b => strict_atom_support _ _ _) _) _
lemma strict_PP_support (s : Finset ℕ) : HasFiniteSupport (strict_PP s) := by
  exact HasFiniteSupport.sum (fun a => HasFiniteSupport.sum
    (fun b => strict_atom_support _ _ _) _) _
lemma strict_NP_support (s : Finset ℕ) : HasFiniteSupport (strict_NP s) := by
  exact HasFiniteSupport.sum (fun a => HasFiniteSupport.sum
    (fun b => strict_atom_support _ _ _) _) _

lemma strict_NN_nat_left (s : Finset ℕ) (hs : ∀ a ∈ s, 0 < a) (u : ℕ) (j : ℤ) :
    strict_NN s (u,j) = 0 := by
  apply Finset.sum_eq_zero
  intro a ha
  apply Finset.sum_eq_zero
  intro b hb
  have hne : (u:ℤ) ≠ -(a:ℤ) := by have := hs a ha; omega
  simp [strict_atom, Prod.mk.injEq, hne]

lemma strict_NN_nat_right (s : Finset ℕ) (i : ℤ) (v : ℕ) :
    strict_NN s (i,v) = 0 := by
  apply Finset.sum_eq_zero
  intro a ha
  apply Finset.sum_eq_zero
  intro b hb
  have hbpos := (Finset.mem_filter.mp hb).2.1
  have hne : (v:ℤ) ≠ -(b:ℤ) := by omega
  simp [strict_atom, Prod.mk.injEq, hne]

lemma strict_PP_neg_left (s : Finset ℕ) (u : ℕ) (hu : 0 < u) (j : ℤ) :
    strict_PP s (-(u:ℤ),j) = 0 := by
  apply Finset.sum_eq_zero
  intro a ha
  apply Finset.sum_eq_zero
  intro b hb
  have hne : -(u:ℤ) ≠ (b:ℤ) := by omega
  simp [strict_atom, Prod.mk.injEq, hne]

lemma strict_PP_neg_right (s : Finset ℕ) (hs : ∀ a ∈ s, 0 < a) (i : ℤ) (v : ℕ) :
    strict_PP s (i,-(v:ℤ)) = 0 := by
  apply Finset.sum_eq_zero
  intro a ha
  apply Finset.sum_eq_zero
  intro b hb
  have hne : -(v:ℤ) ≠ (a:ℤ) := by have := hs a ha; omega
  simp [strict_atom, Prod.mk.injEq, hne]

lemma strict_NP_nat_left (s : Finset ℕ) (hs : ∀ a ∈ s, 0 < a) (u : ℕ) (j : ℤ) :
    strict_NP s (u,j) = 0 := by
  apply Finset.sum_eq_zero
  intro a ha
  apply Finset.sum_eq_zero
  intro b hb
  have hne : (u:ℤ) ≠ -(a:ℤ) := by have := hs a ha; omega
  simp [strict_atom, Prod.mk.injEq, hne]

lemma strict_NP_neg_right (s : Finset ℕ) (hs : ∀ a ∈ s, 0 < a) (i : ℤ) (v : ℕ) :
    strict_NP s (i,-(v:ℤ)) = 0 := by
  apply Finset.sum_eq_zero
  intro a ha
  apply Finset.sum_eq_zero
  intro b hb
  have hne : -(v:ℤ) ≠ (b:ℤ) := by have := hs b hb; omega
  simp [strict_atom, Prod.mk.injEq, hne]

lemma strict_NN_neg_neg (s : Finset ℕ) (u v : ℕ) :
    strict_NN s (-(u:ℤ),-(v:ℤ)) =
      if u ∈ s ∧ v < u ∧ 0 < v ∧ v ∉ s then Real.log ((u:ℝ)-v) else 0 := by
  classical
  simp [strict_NN, strict_atom, Prod.mk.injEq, ite_and, Finset.sum_ite_irrel]

lemma strict_PP_nat_nat (s : Finset ℕ) (u v : ℕ) :
    strict_PP s (u,v) =
      if v ∈ s ∧ u < v ∧ u ∉ s then Real.log ((v:ℝ)-u) else 0 := by
  classical
  simp only [strict_PP, strict_atom, Prod.mk.injEq, Nat.cast_inj]
  have he (a b : ℕ) : (u = b ∧ v = a) ↔ (v = a ∧ u = b) := and_comm
  simp_rw [he, ite_and, Finset.sum_ite_irrel]
  simp [ite_and]

lemma strict_NP_neg_nat (s : Finset ℕ) (u v : ℕ) :
    strict_NP s (-(u:ℤ),v) =
      if u ∈ s ∧ v ∈ s then Real.log ((u:ℝ)+v) else 0 := by
  classical
  simp [strict_NP, strict_atom, Prod.mk.injEq, ite_and, Finset.sum_ite_irrel]

lemma strict_kernel_decomp (s : Finset ℕ) (hs : ∀ a ∈ s, 0 < a) (i j : ℤ) :
    (if i < j then (1-occ (dbl s) i)*occ (dbl s) j*Real.log ((j:ℝ)-i) else 0) =
      strict_NN s (i,j) + strict_PP s (i,j) + strict_NP s (i,j) := by
  rcases le_or_gt 0 i with hi | hi
  · obtain ⟨u, rfl⟩ := Int.eq_ofNat_of_zero_le hi
    rw [strict_NN_nat_left s hs, strict_NP_nat_left s hs, zero_add, add_zero]
    rcases le_or_gt 0 j with hj | hj
    · obtain ⟨v, rfl⟩ := Int.eq_ofNat_of_zero_le hj
      rw [strict_PP_nat_nat, strict_occ_nat s hs, strict_occ_nat s hs]
      simp only [Int.cast_natCast, Nat.cast_lt]
      by_cases huv : u < v <;> by_cases hu : u ∈ s <;> by_cases hv : v ∈ s <;>
        simp [huv, hu, hv]
    · have he : j = -(j.natAbs:ℤ) := by omega
      rw [he, strict_PP_neg_right s hs]
      have hlt : ¬(u:ℤ) < -(j.natAbs:ℤ) := by omega
      simp only [if_neg hlt]
  · have he : i = -(i.natAbs:ℤ) := by omega
    have hu : 0 < i.natAbs := by omega
    rw [he, strict_PP_neg_left s _ hu, add_zero]
    rcases le_or_gt 0 j with hj | hj
    · obtain ⟨v, rfl⟩ := Int.eq_ofNat_of_zero_le hj
      rw [strict_NN_nat_right, strict_NP_neg_nat, zero_add,
        strict_occ_neg s _ hu, strict_occ_nat s hs]
      have hlt : -(i.natAbs:ℤ) < (v:ℤ) := by omega
      simp only [if_pos hlt, Int.cast_neg, Int.cast_natCast, sub_neg_eq_add]
      by_cases ha : i.natAbs ∈ s <;> by_cases hv : v ∈ s <;> simp [ha, hv, add_comm]
    · have he' : j = -(j.natAbs:ℤ) := by omega
      have hv : 0 < j.natAbs := by omega
      rw [he', strict_NN_neg_neg, strict_NP_neg_right s hs, add_zero,
        strict_occ_neg s _ hu, strict_occ_neg s _ hv]
      simp only [neg_lt_neg_iff, Nat.cast_lt, Int.cast_neg, Int.cast_natCast]
      rw [show -(j.natAbs:ℝ) - -(i.natAbs:ℝ) = (i.natAbs:ℝ)-j.natAbs by ring]
      by_cases huv : j.natAbs < i.natAbs <;> by_cases ha : i.natAbs ∈ s <;>
        by_cases hb : j.natAbs ∈ s <;> simp [huv, ha, hb, hv]

lemma strict_hooks_expansion (s : Finset ℕ) (hs : ∀ a ∈ s, 0 < a) :
    hooks (dbl s) =
      (∑ a ∈ s, ∑ b ∈ (Finset.range a).filter (fun b => 0 < b ∧ b ∉ s), Real.log ((a:ℝ)-b)) +
      (∑ a ∈ s, ∑ b ∈ (Finset.range a).filter (fun b => b ∉ s), Real.log ((a:ℝ)-b)) +
      (∑ a ∈ s, ∑ b ∈ s, Real.log ((a:ℝ)+b)) := by
  have hf : HasFiniteSupport (fun p => strict_NN s p + strict_PP s p + strict_NP s p) :=
    ((strict_NN_support s).add (strict_PP_support s)).add (strict_NP_support s)
  unfold hooks
  simp_rw [strict_kernel_decomp s hs]
  rw [← finsum_curry _ hf]
  have hadd := finsum_add_distrib ((strict_NN_support s).add (strict_PP_support s)) (strict_NP_support s)
  simp only [Pi.add_apply] at hadd
  rw [hadd, finsum_add_distrib (strict_NN_support s) (strict_PP_support s)]
  congr 2
  all_goals
    simp only [strict_NN, strict_PP, strict_NP]
    rw [finsum_sum_comm _ _ (fun a _ => HasFiniteSupport.sum (fun b => strict_atom_support _ _ _) _)]
    apply Finset.sum_congr rfl
    intro a ha
    rw [finsum_sum_comm _ _ (fun b _ => strict_atom_support _ _ _)]
    simp_rw [strict_atom_sum]

lemma strict_log_factorial (a : ℕ) :
    (∑ b ∈ Finset.range a, Real.log ((a:ℝ)-b)) = Real.log (a.factorial:ℝ) := by
  have he : (∑ b ∈ Finset.range a, Real.log ((a:ℝ)-b)) =
      ∑ b ∈ Finset.range a, Real.log (((a-1-b+1:ℕ):ℝ)) := by
    apply Finset.sum_congr rfl
    intro b hb
    have hb' := Finset.mem_range.mp hb
    congr 1
    have hn : a-1-b+1 = a-b := by omega
    rw [hn, Nat.cast_sub (by omega)]
  rw [he, Finset.sum_range_reflect (fun b => Real.log ((b+1:ℕ):ℝ)) a]
  rw [← Real.log_prod (fun b _ => by positivity : ∀ b ∈ Finset.range a, ((b+1:ℕ):ℝ) ≠ 0)]
  rw [← Nat.cast_prod, Finset.prod_range_add_one_eq_factorial]

lemma strict_PP_row (s : Finset ℕ) (a : ℕ) :
    (∑ b ∈ (Finset.range a).filter (fun b => b ∉ s), Real.log ((a:ℝ)-b)) =
      Real.log (a.factorial:ℝ) - ∑ b ∈ s.filter (· < a), Real.log ((a:ℝ)-b) := by
  classical
  have he : (Finset.range a).filter (fun b => b ∈ s) = s.filter (· < a) := by
    ext b
    simp [and_comm]
  have hh := Finset.sum_filter_add_sum_filter_not (Finset.range a) (fun b => b ∈ s)
    (fun b => Real.log ((a:ℝ)-b))
  rw [he, strict_log_factorial] at hh
  linarith

lemma strict_NN_row (s : Finset ℕ) (hs : ∀ a ∈ s, 0 < a) (a : ℕ) (ha : 0 < a) :
    (∑ b ∈ (Finset.range a).filter (fun b => 0 < b ∧ b ∉ s), Real.log ((a:ℝ)-b)) =
      Real.log (a.factorial:ℝ) -
        (∑ b ∈ s.filter (· < a), Real.log ((a:ℝ)-b)) - Real.log a := by
  classical
  have hz : 0 ∉ s := fun h => Nat.lt_irrefl 0 (hs 0 h)
  have he : (Finset.range a).filter (fun b => b ∉ s) =
      insert 0 ((Finset.range a).filter (fun b => 0 < b ∧ b ∉ s)) := by
    ext b
    by_cases hb : b = 0
    · subst b
      simp [ha, hz]
    · simp [hb, Nat.pos_of_ne_zero hb]
  have hn : 0 ∉ (Finset.range a).filter (fun b => 0 < b ∧ b ∉ s) := by simp
  have hh := strict_PP_row s a
  rw [he, Finset.sum_insert hn] at hh
  simp only [Nat.cast_zero, sub_zero] at hh
  linarith

lemma strict_symm_sum (s : Finset ℕ) (f : ℕ → ℕ → ℝ) (hf : ∀ a b, f a b = f b a) :
    (∑ a ∈ s, ∑ b ∈ s, f a b) =
      2 * (∑ a ∈ s, ∑ b ∈ s.filter (· < a), f a b) + ∑ a ∈ s, f a a := by
  classical
  have he : ∀ a b, f a b = (if b < a then f a b else 0) +
      (if a < b then f a b else 0) + (if b = a then f a b else 0) := by
    intro a b
    rcases lt_trichotomy a b with h | h | h
    · simp [h, ne_of_gt h, not_lt_of_ge (le_of_lt h)]
    · subst b; simp
    · simp [h, ne_of_lt h, not_lt_of_ge (le_of_lt h)]
  have hc : (∑ a ∈ s, ∑ b ∈ s, if a < b then f a b else 0) =
      ∑ a ∈ s, ∑ b ∈ s, if b < a then f a b else 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a ha
    apply Finset.sum_congr rfl
    intro b hb
    rw [hf b a]
  calc
    (∑ a ∈ s, ∑ b ∈ s, f a b) =
        (∑ a ∈ s, ∑ b ∈ s, if b < a then f a b else 0) +
        (∑ a ∈ s, ∑ b ∈ s, if a < b then f a b else 0) + (∑ a ∈ s, f a a) := by
      conv_lhs => arg 2; ext a; arg 2; ext b; rw [he a b]
      simp [Finset.sum_add_distrib]
    _ = _ := by rw [hc]; simp only [Finset.sum_filter]; ring

lemma strict_hooks_cost (s : Finset ℕ) (hs : ∀ a ∈ s, 0 < a) :
    hooks (dbl s) = 2 * strict_cost s + s.card * Real.log 2 := by
  classical
  rw [strict_hooks_expansion s hs]
  have hnn : (∑ a ∈ s, ∑ b ∈ (Finset.range a).filter (fun b => 0 < b ∧ b ∉ s), Real.log ((a:ℝ)-b)) =
      ∑ a ∈ s, (Real.log (a.factorial:ℝ) - (∑ b ∈ s.filter (· < a), Real.log ((a:ℝ)-b)) - Real.log a) := by
    exact Finset.sum_congr rfl fun a ha => strict_NN_row s hs a (hs a ha)
  rw [hnn]
  simp_rw [strict_PP_row]
  rw [strict_symm_sum s (fun a b => Real.log ((a:ℝ)+b)) (fun a b => by rw [add_comm])]
  have hd : (∑ a ∈ s, Real.log ((a:ℝ)+a)) = s.card * Real.log 2 + ∑ a ∈ s, Real.log a := by
    have he : ∀ a ∈ s, Real.log ((a:ℝ)+a) = Real.log 2 + Real.log a := by
      intro a ha
      rw [← two_mul, Real.log_mul (by norm_num) (by exact_mod_cast Nat.ne_of_gt (hs a ha))]
    rw [Finset.sum_congr rfl he, Finset.sum_add_distrib]
    simp
  rw [hd]
  unfold strict_cost
  simp_rw [Finset.sum_sub_distrib]
  ring

theorem strict_min (n : ℕ) :
    (∃ s : Finset ℕ, (∀ a ∈ s, 0 < a) ∧ (∑ a ∈ s, a) = n ∧
      hooks (dbl s) = 2 * sh n + s.card * Real.log 2) ∧
    ∀ s : Finset ℕ, (∀ a ∈ s, 0 < a) → (∑ a ∈ s, a) = n →
      2 * sh n + s.card * Real.log 2 ≤ hooks (dbl s) := by
  obtain ⟨t, ht, htn, hmax, hle⟩ := strict_max_attained n
  have he : sh n = strict_cost t := by
    unfold sh
    rw [hmax, strict_log_dim n t ht]
    ring
  refine ⟨⟨t, ht, htn, ?_⟩, ?_⟩
  · rw [he, strict_hooks_cost t ht]
  · intro s hs hsn
    have hlog := Real.log_le_log (strict_dim_pos n s hs) (hle s hs hsn)
    rw [strict_log_dim n s hs, strict_log_dim n t ht] at hlog
    rw [he, strict_hooks_cost s hs]
    linarith

end

section

/- 对数核的二阶离散原函数。线性校正消去 Stirling 展开中的常数项。 -/
theorem kap_neg (z : ℤ) : kap (-z) = kap z := by
  simp [kap]

private theorem kern_step (n : ℕ) :
    kap (n+1) - kap n = (∑ k ∈ range (n+1), Real.log k) - Real.log (2 * Real.pi) / 2 := by
  have hcast : (↑n + 1 : ℤ) = ↑(n+1) := by omega
  rw [hcast]
  simp only [kap, Int.natAbs_natCast]
  simp only [Nat.cast_add, Nat.cast_one, sum_range_succ]
  have hs : (∑ k ∈ range n, ((n : ℝ) + 1 - k) * Real.log k) =
      (∑ k ∈ range n, ((n : ℝ) - k) * Real.log k) + ∑ k ∈ range n, Real.log k := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro k hk
    ring
  rw [hs]
  ring

private theorem kern_sum_log_eq_log_factorial (n : ℕ) :
    (∑ k ∈ range (n+1), Real.log k) = Real.log (n.factorial : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, Nat.factorial_succ, Nat.cast_mul,
      Real.log_mul (by positivity) (by positivity)]
    ring

private theorem kern_step_factorial (n : ℕ) :
    kap ((n : ℤ)+1) - kap n = Real.log (n.factorial : ℝ) -
      Real.log (2 * Real.pi) / 2 := by
  rw [kern_step, kern_sum_log_eq_log_factorial]

private theorem kern_diff_nat (n : ℕ) :
    kap ((n : ℤ)+2) - 2*kap ((n : ℤ)+1) + kap n = Real.log (n+1 : ℕ) := by
  have h₁ := kern_step n
  have h₂ := kern_step (n+1)
  simp only [Nat.cast_add, Nat.cast_one, sum_range_succ] at h₁ h₂ ⊢
  have hc : (↑n + 1 + 1 : ℤ) = ↑n + 2 := by omega
  rw [hc] at h₂
  linarith

theorem kap_diff (z : ℤ) : kap (z+1) - 2*kap z + kap (z-1) =
    if z = 0 then - Real.log (2 * Real.pi) else Real.log z := by
  have hp (n : ℕ) : kap ((n : ℤ)+1+1) - 2*kap ((n : ℤ)+1) + kap ((n : ℤ)+1-1) =
      Real.log ((n : ℤ)+1) := by
    have hc : (n : ℤ)+1+1 = (n : ℤ)+2 := by omega
    simpa only [hc, add_sub_cancel_right, Nat.cast_add, Nat.cast_one,
      Int.cast_add, Int.cast_natCast, Int.cast_one] using kern_diff_nat n
  rcases z with n | n
  · cases n with
    | zero => norm_num [kap] <;> ring
    | succ n =>
      simp only [Int.ofNat_eq_natCast, Nat.cast_add, Nat.cast_one]
      rw [if_neg (by omega)]
      simpa only [Int.cast_add, Int.cast_natCast, Int.cast_one] using hp n
  · rw [if_neg (by omega)]
    have h₁ : (Int.negSucc n + 1) = -(n : ℤ) := by omega
    have h₂ : (Int.negSucc n - 1) = -((n : ℤ)+2) := by omega
    have h₃ : Int.negSucc n = -((n : ℤ)+1) := by omega
    rw [h₁, h₂, h₃, kap_neg, kap_neg, kap_neg, Int.cast_neg, Real.log_neg_eq_log]
    have h := kern_diff_nat n
    push_cast at h ⊢
    linarith

private theorem kern_stirling_bound (n : ℕ) (hn : n ≠ 0) :
    |Real.log (n.factorial : ℝ) - Real.log (2 * Real.pi) / 2 -
      (((n : ℝ) + 1/2) * Real.log n - n)| ≤ 1 / (n : ℝ) := by
  have hm : Monotone (fun k : ℕ => Real.log (Stirling.stirlingSeq (k+1)) - 1 / ((k:ℝ)+1)) := by
    apply monotone_nat_of_le_succ
    intro k
    have h := Stirling.log_stirlingSeq_sdiff_le (k+1)
    push_cast at h ⊢
    have hk : (0:ℝ) < k+1 := by positivity
    have hk' : (0:ℝ) < k+1+1 := by positivity
    have hb : 1 / (12 * ((k:ℝ)+1) * (k+1+1)) ≤
        1 / ((k:ℝ)+1) - 1 / (k+1+1) := by
      field_simp
      nlinarith
    linarith
  have ht : Tendsto (fun k : ℕ => Real.log (Stirling.stirlingSeq (k+1)) - 1 / ((k:ℝ)+1))
      atTop (𝓝 (Real.log (Real.sqrt Real.pi))) := by
    have h := (Real.continuousAt_log (by positivity : Real.sqrt Real.pi ≠ 0)).tendsto.comp
      (Stirling.tendsto_stirlingSeq_sqrt_pi.comp (tendsto_add_atTop_nat 1))
    simpa using h.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have hu := hm.ge_of_tendsto ht k
  have hl := Stirling.le_log_factorial_stirling (n := k+1) (by omega)
  rw [Stirling.log_stirlingSeq_formula] at hu
  rw [Real.log_mul (by norm_num) (by positivity),
    Real.log_div (by positivity) (by positivity), Real.log_exp,
    Real.log_sqrt (le_of_lt Real.pi_pos)] at hu
  rw [Real.log_mul (by norm_num) (ne_of_gt Real.pi_pos)] at hl ⊢
  push_cast at hu hl ⊢
  apply abs_le.mpr
  constructor <;> nlinarith [show (0:ℝ) ≤ 1 / ((k:ℝ)+1) by positivity]

private theorem kern_barn_deriv {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt barn (x * Real.log x - x) x := by
  unfold barn
  refine ((((hasDerivAt_id x).pow 2).div_const 2).mul (Real.hasDerivAt_log hx) |>.sub
    ((((hasDerivAt_id x).pow 2).const_mul 3).div_const 4)).congr_deriv ?_
  dsimp
  field_simp [hx] <;> ring

private theorem kern_barn_taylor (a x : ℝ) (ha : 2 ≤ a) (hx : x ∈ Set.Icc (a-1) (a+1)) :
    |barn x - (barn a + (a * Real.log a - a) * (x-a) + Real.log a / 2 * (x-a)^2)| ≤ 2/a := by
  let s := Set.Icc (a-1) (a+1)
  have ha0 : 0 < a := by linarith
  have has : a ∈ s := ⟨by linarith, by linarith⟩
  have hpos (y : ℝ) (hy : y ∈ s) : 0 < y := by dsimp [s] at hy; linarith [hy.1]
  have hdist (y : ℝ) (hy : y ∈ s) : |y-a| ≤ 1 := by
    dsimp [s] at hy
    exact abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hlog (y : ℝ) (hy : y ∈ s) : |Real.log y - Real.log a| ≤ 2/a := by
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := Real.log) (f' := fun z => z⁻¹) (C := 2/a)
      (fun z hz => (Real.hasDerivAt_log (ne_of_gt (hpos z hz))).hasDerivWithinAt)
      (fun z hz => show ‖z⁻¹‖ ≤ 2/a by
        rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hpos z hz))]
        rw [inv_eq_one_div]
        apply (div_le_div_iff₀ (hpos z hz) ha0).mpr
        dsimp [s] at hz
        nlinarith [hz.1])
      (convex_Icc (a-1) (a+1)) has hy
    simp only [Real.norm_eq_abs] at h
    exact h.trans (mul_le_of_le_one_right (by positivity) (hdist y hy))
  let g := fun y : ℝ => y * Real.log y - y - (a * Real.log a - a) - Real.log a * (y-a)
  have hg (y : ℝ) (hy : y ∈ s) : HasDerivAt g (Real.log y - Real.log a) y := by
    dsimp [g]
    refine (((((hasDerivAt_id y).mul (Real.hasDerivAt_log (ne_of_gt (hpos y hy)))).sub
      (hasDerivAt_id y)).sub_const (a * Real.log a - a)).sub
      (((hasDerivAt_id y).sub_const a).const_mul (Real.log a))).congr_deriv ?_
    dsimp
    field_simp [ne_of_gt (hpos y hy)] <;> ring
  have hgb (y : ℝ) (hy : y ∈ s) : |g y| ≤ 2/a := by
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z hz => (hg z hz).hasDerivWithinAt)
      (fun z hz => show ‖Real.log z - Real.log a‖ ≤ 2/a by simpa using hlog z hz)
      (convex_Icc (a-1) (a+1)) has hy
    have hg0 : g a = 0 := by dsimp [g]; ring
    rw [hg0, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at h
    exact h.trans (mul_le_of_le_one_right (by positivity) (hdist y hy))
  let f := fun y : ℝ => barn y - (barn a + (a * Real.log a - a) * (y-a) + Real.log a / 2 * (y-a)^2)
  have hf (y : ℝ) (hy : y ∈ s) : HasDerivAt f (g y) y := by
    dsimp [f]
    refine ((kern_barn_deriv (ne_of_gt (hpos y hy))).sub
      (((((hasDerivAt_id y).sub_const a).const_mul (a * Real.log a - a)).const_add (barn a)).add
        ((((hasDerivAt_id y).sub_const a).pow 2).const_mul (Real.log a / 2)))).congr_deriv ?_
    dsimp [g]
    ring
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z hz => (hf z hz).hasDerivWithinAt)
    (fun z hz => show ‖g z‖ ≤ 2/a by simpa using hgb z hz)
    (convex_Icc (a-1) (a+1)) has hx
  have hf0 : f a = 0 := by dsimp [f]; ring
  rw [hf0, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at h
  exact h.trans (mul_le_of_le_one_right (by positivity) (hdist x hx))

private def kern_error (z : ℤ) (t : ℝ) : ℝ :=
  (1-t)*(kap (z+1)-kap z)+t*(kap z-kap (z-1)) - (barn (z+1-t) - barn (z-t))

private theorem kern_approx_large (n : ℕ) (hn : 2 ≤ n) (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    |kern_error n t| ≤ 10 / (1 + (n : ℝ)) := by
  have hn0 : n ≠ 0 := by omega
  have hn2 : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0:ℝ) < n := by positivity
  have hd := kap_diff (n:ℤ)
  rw [if_neg (by exact_mod_cast hn0)] at hd
  simp only [Int.cast_natCast] at hd
  have hs := kern_stirling_bound n hn0
  have ha := kern_barn_taylor (n:ℝ) (n+1-t) hn2 ⟨by linarith, by linarith⟩
  have hb := kern_barn_taylor (n:ℝ) (n-t) hn2 ⟨by linarith, by linarith⟩
  have he : kern_error n t =
      (Real.log (n.factorial : ℝ) - Real.log (2 * Real.pi) / 2 -
        (((n:ℝ)+1/2)*Real.log n - n)) -
      (barn (n+1-t) - (barn n + (n*Real.log n-n)*(n+1-t-n) + Real.log n/2*(n+1-t-n)^2)) +
      (barn (n-t) - (barn n + (n*Real.log n-n)*(n-t-n) + Real.log n/2*(n-t-n)^2)) := by
    unfold kern_error
    simp only [Int.cast_natCast]
    have hstep := kern_step_factorial n
    linear_combination hstep - t * hd
  have hbound : |kern_error n t| ≤ 5 / (n:ℝ) := by
    rw [he]
    rw [show 5/(n:ℝ) = 1/(n:ℝ) + 2/(n:ℝ) + 2/(n:ℝ) by ring]
    have hs' := abs_le.mp hs
    have ha' := abs_le.mp ha
    have hb' := abs_le.mp hb
    apply abs_le.mpr
    constructor <;> linarith [hs'.1, hs'.2, ha'.1, ha'.2, hb'.1, hb'.2]
  refine hbound.trans ?_
  apply (div_le_div_iff₀ hnpos (by positivity : (0:ℝ) < 1+n)).mpr
  nlinarith

private theorem kern_barn_continuous : Continuous barn := by
  have h : barn = fun x : ℝ => x * (x * Real.log x) / 2 - 3*x^2/4 := by
    funext x
    unfold barn
    ring
  rw [h]
  exact ((continuous_id.mul Real.continuous_mul_log).div_const 2).sub
    (((continuous_id.pow 2).const_mul 3).div_const 4)

private theorem kern_small_bound (z : ℤ) : ∃ C : ℝ, ∀ t ∈ Set.Icc (0:ℝ) 1, |kern_error z t| ≤ C := by
  have h : Continuous (kern_error z) := by
    unfold kern_error
    exact (((continuous_const.sub continuous_id).mul continuous_const).add
      (continuous_id.mul continuous_const)).sub
      ((kern_barn_continuous.comp (continuous_const.sub continuous_id)).sub
        (kern_barn_continuous.comp (continuous_const.sub continuous_id)))
  simpa only [Real.norm_eq_abs] using isCompact_Icc.exists_bound_of_continuousOn h.continuousOn

private theorem kern_approx_nat : ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (t : ℝ),
    0 ≤ t → t ≤ 1 → |kern_error n t| ≤ C / (1 + (n:ℝ)) := by
  obtain ⟨A, hA⟩ := kern_small_bound 0
  obtain ⟨B, hB⟩ := kern_small_bound 1
  refine ⟨10 + 2*|A| + 2*|B|, by positivity, ?_⟩
  intro n t ht ht'
  rcases n with _ | n
  · simpa using (hA t ⟨ht, ht'⟩).trans (show A ≤ 10 + 2*|A| + 2*|B| by
      nlinarith [le_abs_self A, abs_nonneg A, abs_nonneg B])
  · rcases n with _ | n
    · norm_num only [Nat.cast_zero, Nat.cast_succ, zero_add]
      exact (hB t ⟨ht, ht'⟩).trans (show B ≤ (10 + 2*|A| + 2*|B|) / 2 by
        nlinarith [le_abs_self B, abs_nonneg A, abs_nonneg B])
    · exact (kern_approx_large (n+2) (by omega) t ht ht').trans
        (div_le_div_of_nonneg_right (by nlinarith [abs_nonneg A, abs_nonneg B]) (by positivity))

private theorem kern_barn_neg (x : ℝ) : barn (-x) = barn x := by
  simp [barn, Real.log_neg_eq_log]

private theorem kern_error_neg (z : ℤ) (t : ℝ) : kern_error (-z) t = -kern_error z (1-t) := by
  have h₁ : -z+1 = -(z-1) := by omega
  have h₂ : -z-1 = -(z+1) := by omega
  unfold kern_error
  rw [h₁, h₂, kap_neg, kap_neg, kap_neg, Int.cast_neg]
  have h₃ : -(z:ℝ)+1-t = -((z:ℝ)-(1-t)) := by ring
  have h₄ : -(z:ℝ)-t = -((z:ℝ)+1-(1-t)) := by ring
  rw [h₃, h₄, kern_barn_neg, kern_barn_neg]
  ring

theorem kap_approx : ∃ C : ℝ, 0 < C ∧ ∀ (z : ℤ) (t : ℝ), 0 ≤ t → t ≤ 1 →
    |(1-t)*(kap (z+1)-kap z)+t*(kap z-kap (z-1)) - (barn (z+1-t) - barn (z-t))| ≤
      C / (1 + |(z:ℝ)|) := by
  obtain ⟨C, hC, hc⟩ := kern_approx_nat
  refine ⟨C, hC, ?_⟩
  intro z t ht ht'
  change |kern_error z t| ≤ C / (1 + |(z:ℝ)|)
  rcases z with n | n
  · simpa only [Int.ofNat_eq_natCast, Int.cast_natCast, Nat.cast_nonneg, abs_of_nonneg] using hc n t ht ht'
  · have h : Int.negSucc n = -((n+1:ℕ):ℤ) := by omega
    simp only [h, kern_error_neg, abs_neg, Int.cast_neg, Int.cast_natCast,
      abs_of_nonneg (Nat.cast_nonneg (n+1) : (0:ℝ) ≤ ((n+1:ℕ):ℝ))]
    exact hc (n+1) (1-t) (by linarith) (by linarith)

end

section

/- 由路径的相反两类步组成钩子。对两个端点分别求和得到角点配对公式。 -/
def hookH (v : ℤ → ℝ) (p : ℤ × ℤ) : ℝ :=
  if p.1 < p.2 then (1 - occ v p.1) * occ v p.2 else 0

def hookD (H : ℤ × ℤ → ℝ) (p : ℤ × ℤ) : ℝ :=
  H p - H (p.1-1, p.2) - (H (p.1, p.2-1) - H (p.1-1, p.2-1))

lemma hook_binary {v : ℤ → ℝ} (hv : Path v) (i : ℤ) :
    (1 - occ v i) * occ v i = 0 := by
  rcases hv.2 i with h | h <;> simp [h]

lemma hook_H_le {v : ℤ → ℝ} (hv : Path v) {i j : ℤ} (h : i ≤ j) :
    hookH v (i,j) = (1 - occ v i) * occ v j := by
  rcases lt_or_eq_of_le h with h | rfl
  · simp [hookH, h]
  · simp [hookH, hook_binary hv]

lemma hook_H_finite {v : ℤ → ℝ} (hv : Path v) : HasFiniteSupport (hookH v) := by
  obtain ⟨a, ha⟩ := (hv.1.insert 0).bddBelow
  obtain ⟨b, hb⟩ := (hv.1.insert 0).bddAbove
  have ha0 : a ≤ 0 := ha (Set.mem_insert 0 _)
  have hb0 : 0 ≤ b := hb (Set.mem_insert 0 _)
  have left (i : ℤ) (hi : i < a - 1) : occ v i = 1 := by
    have h0 : v i = 0 := by
      by_contra h; have := ha (Set.mem_insert_of_mem 0 h); omega
    have h1 : v (i+1) = 0 := by
      by_contra h; have := ha (Set.mem_insert_of_mem 0 h); omega
    simp [occ, h0, h1, show i < 0 by omega]
  have right (j : ℤ) (hj : b < j) : occ v j = 0 := by
    have h0 : v j = 0 := by
      by_contra h; have := hb (Set.mem_insert_of_mem 0 h); omega
    have h1 : v (j+1) = 0 := by
      by_contra h; have := hb (Set.mem_insert_of_mem 0 h); omega
    simp [occ, h0, h1, show ¬j < 0 by omega]
  apply ((Set.finite_Icc (a-1) b).prod (Set.finite_Icc (a-1) b)).subset
  rintro ⟨i,j⟩ hp
  change hookH v (i,j) ≠ 0 at hp
  have hij : i < j := by by_contra h; simp [hookH, h] at hp
  have hi : a-1 ≤ i := by
    by_contra h
    simp [hookH, hij, left i (by omega)] at hp
  have hj : j ≤ b := by
    by_contra h
    simp [hookH, hij, right j (by omega)] at hp
  exact ⟨⟨hi, by omega⟩, ⟨by omega, hj⟩⟩

lemma hook_shift_bij (a b : ℤ) :
    Bijective (fun p : ℤ × ℤ => (p.1+a, p.2+b)) := by
  constructor
  · intro p q h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    apply Prod.ext <;> simp_all
  · rintro ⟨i,j⟩
    exact ⟨(i-a,j-b), by simp⟩

lemma hook_shift_finite {H : ℤ × ℤ → ℝ} (hH : HasFiniteSupport H) (a b : ℤ) :
    HasFiniteSupport (fun p : ℤ × ℤ => H (p.1+a,p.2+b)) :=
  hH.comp_of_injective (hook_shift_bij a b).1

lemma hook_D_finite {H : ℤ × ℤ → ℝ} (hH : HasFiniteSupport H) :
    HasFiniteSupport (hookD H) := by
  change HasFiniteSupport (fun p => H p - H (p.1-1,p.2) -
    (H (p.1,p.2-1) - H (p.1-1,p.2-1)))
  simpa only [Pi.sub_apply, add_zero, ← sub_eq_add_neg] using
    (hH.fun_sub (hook_shift_finite hH (-1) 0)).fun_sub
      ((hook_shift_finite hH 0 (-1)).fun_sub (hook_shift_finite hH (-1) (-1)))

lemma hook_finsum_prod {F : ℤ × ℤ → ℝ} (hF : HasFiniteSupport F) :
    (∑ᶠ p, F p) = ∑ᶠ i, ∑ᶠ j, F (i,j) := by
  have hf (i : ℤ) : HasFiniteSupport (fun j => F (i,j)) :=
    hF.comp_of_injective (by intro x y h; exact congrArg Prod.snd h)
  have ho : HasFiniteSupport (fun i => ∑ᶠ j, F (i,j)) := by
    apply (hF.image Prod.fst).subset
    intro i hi
    have hx : ∃ j, F (i,j) ≠ 0 := by
      by_contra! h
      exact hi (by simp [h])
    obtain ⟨j,hj⟩ := hx
    exact ⟨(i,j), hj, rfl⟩
  rw [← tsum_eq_finsum (L := .unconditional _) hF, (summable_of_hasFiniteSupport hF).tsum_prod]
  simp_rw [tsum_eq_finsum (hf _)]
  exact tsum_eq_finsum ho

lemma hook_shift_sum (H K : ℤ × ℤ → ℝ) (a b : ℤ) :
    (∑ᶠ p : ℤ × ℤ, H (p.1+a,p.2+b) * K p) =
    ∑ᶠ p : ℤ × ℤ, H p * K (p.1-a,p.2-b) := by
  apply finsum_eq_of_bijective _ (hook_shift_bij a b)
  intro p
  simp

lemma hook_ibp {H : ℤ × ℤ → ℝ} (hH : HasFiniteSupport H) (K : ℤ × ℤ → ℝ) :
    (∑ᶠ p, hookD H p * K p) =
    ∑ᶠ p : ℤ × ℤ, H p * (K p - K (p.1+1,p.2) -
      (K (p.1,p.2+1) - K (p.1+1,p.2+1))) := by
  have h0 : HasFiniteSupport (fun p => H p * K p) := hH.mul_left K
  have h1 : HasFiniteSupport (fun p => H (p.1-1,p.2) * K p) := by
    simpa only [add_zero, ← sub_eq_add_neg] using
      (hook_shift_finite hH (-1) 0).fun_mul_left K
  have h2 : HasFiniteSupport (fun p => H (p.1,p.2-1) * K p) := by
    simpa only [add_zero, ← sub_eq_add_neg] using
      (hook_shift_finite hH 0 (-1)).fun_mul_left K
  have h3 : HasFiniteSupport (fun p => H (p.1-1,p.2-1) * K p) := by
    simpa only [← sub_eq_add_neg] using
      (hook_shift_finite hH (-1) (-1)).fun_mul_left K
  have g1 : HasFiniteSupport (fun p => H p * K (p.1+1,p.2)) := hH.mul_left _
  have g2 : HasFiniteSupport (fun p => H p * K (p.1,p.2+1)) := hH.mul_left _
  have g3 : HasFiniteSupport (fun p => H p * K (p.1+1,p.2+1)) := hH.mul_left _
  simp only [hookD, sub_mul]
  rw [finsum_sub_distrib (h0.fun_sub h1) (h2.fun_sub h3),
    finsum_sub_distrib h0 h1, finsum_sub_distrib h2 h3]
  have s1 := hook_shift_sum H K (-1) 0
  have s2 := hook_shift_sum H K 0 (-1)
  have s3 := hook_shift_sum H K (-1) (-1)
  simp only [add_zero, sub_zero, sub_neg_eq_add, ← sub_eq_add_neg] at s1 s2 s3
  rw [s1, s2, s3]
  simp only [mul_sub]
  rw [finsum_sub_distrib (h0.fun_sub g1) (g2.fun_sub g3),
    finsum_sub_distrib h0 g1, finsum_sub_distrib g2 g3]

lemma hook_D_lt {v : ℤ → ℝ} (hv : Path v) {i j : ℤ} (hij : i < j) :
    hookD (hookH v) (i,j) = -(curv v i * curv v j) := by
  unfold hookD
  rw [hook_H_le hv (by omega : i ≤ j),
    hook_H_le hv (by omega : i-1 ≤ j),
    hook_H_le hv (by omega : i ≤ j-1),
    hook_H_le hv (by omega : i-1 ≤ j-1)]
  simp only [curv]
  ring

lemma hook_D_gt {v : ℤ → ℝ} {i j : ℤ} (hij : j < i) :
    hookD (hookH v) (i,j) = 0 := by
  simp [hookD, hookH, show ¬i < j by omega, show ¬i-1 < j by omega,
    show ¬i < j-1 by omega, show ¬i-1 < j-1 by omega]

section
variable (kap_diff : ∀ z : ℤ, kap (z+1) - 2*kap z + kap (z-1) =
    if z = 0 then - Real.log (2 * Real.pi) else Real.log z)
variable (kap_neg : ∀ z : ℤ, kap (-z) = kap z)

include kap_neg in
lemma hook_point {v : ℤ → ℝ} (hv : Path v) (i j : ℤ) :
    curv v i * curv v j * kap (i-j) =
    -(hookD (hookH v) (i,j) * kap (i-j) +
      hookD (hookH v) (j,i) * kap (j-i)) := by
  rcases lt_trichotomy i j with hij | rfl | hij
  · rw [hook_D_lt hv hij, hook_D_gt hij]
    ring
  · simp [kap]
  · rw [hook_D_gt hij, hook_D_lt hv hij]
    have hk : kap (j-i) = kap (i-j) := by
      simpa only [neg_sub] using kap_neg (i-j)
    rw [hk]
    ring

include kap_diff in
lemma hook_ibp_log {v : ℤ → ℝ} (hv : Path v) :
    (∑ᶠ p : ℤ × ℤ, hookD (hookH v) p * kap (p.1-p.2)) = -hooks v := by
  rw [hook_ibp (hook_H_finite hv)]
  have heq : (fun p : ℤ × ℤ => hookH v p *
      (kap (p.1-p.2) - kap (p.1+1-p.2) -
        (kap (p.1-(p.2+1)) - kap (p.1+1-(p.2+1))))) =
      (fun p : ℤ × ℤ => -(hookH v p * Real.log ((p.2:ℝ)-p.1))) := by
    funext p
    rcases p with ⟨i,j⟩
    by_cases hij : i < j
    · have hd := kap_diff (i-j)
      rw [if_neg (by omega : i-j ≠ 0)] at hd
      have hl : Real.log ((i-j : ℤ) : ℝ) = Real.log ((j:ℝ)-i) := by
        rw [Int.cast_sub, ← Real.log_neg_eq_log ((j:ℝ)-i)]
        congr 1
        ring
      rw [hl] at hd
      have h1 : i+1-j = i-j+1 := by omega
      have h2 : i-(j+1) = i-j-1 := by omega
      have h3 : i+1-(j+1) = i-j := by omega
      simp only [h1, h2, h3]
      linear_combination -(hookH v (i,j)) * hd
    · simp [hookH, hij]
  change (∑ᶠ p : ℤ × ℤ, hookH v p *
      (kap (p.1-p.2) - kap (p.1+1-p.2) -
        (kap (p.1-(p.2+1)) - kap (p.1+1-(p.2+1))))) = _
  rw [heq, finsum_neg_distrib, hook_finsum_prod
    ((hook_H_finite hv).fun_mul_left (fun p => Real.log ((p.2:ℝ)-p.1)))]
  congr 1
  apply finsum_congr
  intro i
  apply finsum_congr
  intro j
  by_cases h : i < j <;> simp [hookH, hooks, h]

include kap_diff kap_neg in
theorem hook_pair {v : ℤ → ℝ} (hv : Path v) : 2 * hooks v = pair v v := by
  let F : ℤ × ℤ → ℝ := fun p => hookD (hookH v) p * kap (p.1-p.2)
  have hF : HasFiniteSupport F := (hook_D_finite (hook_H_finite hv)).mul_left _
  have hS : HasFiniteSupport (fun p : ℤ × ℤ => F p.swap) :=
    hF.comp_of_injective Prod.swap_injective
  have hG : HasFiniteSupport (fun p : ℤ × ℤ =>
      curv v p.1 * curv v p.2 * kap (p.1-p.2)) := by
    have heq : (fun p : ℤ × ℤ => curv v p.1 * curv v p.2 * kap (p.1-p.2)) =
        (fun p => -(F p + F p.swap)) := by
      funext p
      exact hook_point kap_neg hv p.1 p.2
    rw [heq]
    exact (hF.add hS).neg
  have hswap : (∑ᶠ p : ℤ × ℤ, F p.swap) = ∑ᶠ p, F p :=
    finsum_comp_equiv (Equiv.prodComm ℤ ℤ)
  have hsum : (∑ᶠ p : ℤ × ℤ, curv v p.1 * curv v p.2 * kap (p.1-p.2)) =
      -2 * (∑ᶠ p, F p) := by
    simp_rw [hook_point kap_neg hv]
    change (∑ᶠ p : ℤ × ℤ, -(F p + F p.swap)) = _
    rw [finsum_neg_distrib, finsum_add_distrib hF hS, hswap]
    ring
  have hp : pair v v = ∑ᶠ p : ℤ × ℤ, curv v p.1 * curv v p.2 * kap (p.1-p.2) := by
    rw [hook_finsum_prod hG]
    unfold pair
    apply finsum_congr
    intro i
    rw [mul_finsum]
    apply finsum_congr
    intro j
    ring
  rw [hp, hsum]
  change 2 * hooks v = -2 * (∑ᶠ p : ℤ × ℤ, hookD (hookH v) p * kap (p.1-p.2))
  rw [hook_ibp_log kap_diff hv]
  ring
end

end

section

/- 对二次型作两次离散分部求和，将它化为各窗口长度的平方差加权和。 -/
theorem quad_cw_succ (k : ℕ) :
    cw (k+2) = 2 * Real.log ((k:ℝ)+2) - Real.log ((k:ℝ)+1) -
      Real.log ((k:ℝ)+3) := by
  simp [cw, show k+2 ≠ 1 by omega, Nat.cast_add, Nat.cast_ofNat]
  congr 2 <;> ring

theorem cw_pos (k : ℕ) : 1 / ((k:ℝ)+1)^2 ≤ cw (k+1) := by
  cases k with
  | zero =>
    simp only [Nat.cast_zero, zero_add, one_pow, div_one, cw, ↓reduceIte]
    exact (Real.le_log_iff_exp_le Real.pi_pos).2
      (le_of_lt (Real.exp_one_lt_three.trans Real.pi_gt_three))
  | succ k =>
    rw [show k.succ+1 = k+2 by omega, quad_cw_succ]
    push_cast
    let a : ℝ := (k:ℝ)+2
    have ha : 1 < a := by dsimp [a]; have := Nat.cast_nonneg (α := ℝ) k; linarith
    have hm : 0 < a-1 := by linarith
    have hp : 0 < a+1 := by linarith
    have ha0 : 0 < a := by linarith
    have ht := Real.log_le_sub_one_of_pos
      (div_pos (mul_pos hm hp) (sq_pos_of_pos ha0))
    have hl : Real.log ((a-1)*(a+1)/a^2) =
        Real.log (a-1) + Real.log (a+1) - 2*Real.log a := by
      rw [Real.log_div (ne_of_gt (mul_pos hm hp)) (ne_of_gt (sq_pos_of_pos ha0)),
        Real.log_mul (ne_of_gt hm) (ne_of_gt hp), Real.log_pow]
      norm_num
    rw [hl] at ht
    have he : (a-1)*(a+1)/a^2 - 1 = -(1/a^2) := by
      field_simp
      <;> ring
    rw [he] at ht
    have h1 : (k:ℝ)+1+1 = a := by dsimp [a]; ring
    have h2 : (k:ℝ)+1 = a-1 := by dsimp [a]; ring
    have h3 : (k:ℝ)+3 = a+1 := by dsimp [a]; ring
    rw [h1, h2, h3]
    linarith

theorem quad_cw_partial (n : ℕ) :
    ∑ k ∈ Finset.range (n+1), cw (k+1) =
      Real.log (2*Real.pi) + Real.log ((n:ℝ)+1) - Real.log ((n:ℝ)+2) := by
  induction n with
  | zero =>
    simp [cw, Real.log_mul (by norm_num : (2:ℝ) ≠ 0) Real.pi_ne_zero]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    rw [show n+1+1 = n+2 by omega, quad_cw_succ]
    push_cast
    have h : (n:ℝ)+1+1 = (n:ℝ)+2 := by ring
    have h' : (n:ℝ)+1+2 = (n:ℝ)+3 := by ring
    rw [h, h']
    ring

theorem cw_sum : HasSum (fun k : ℕ => cw (k+1)) (Real.log (2*Real.pi)) := by
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun k =>
    (by positivity : (0:ℝ) ≤ 1 / ((k:ℝ)+1)^2).trans (cw_pos k)) _).2
  have ht := Real.tendsto_log_nat_add_one_sub_log.comp (tendsto_add_atTop_nat 1)
  have hh : Tendsto (fun n : ℕ => ∑ k ∈ Finset.range (n+1), cw (k+1))
      atTop (𝓝 (Real.log (2*Real.pi))) := by
    dsimp only [Function.comp_def] at ht
    push_cast at ht
    have ht' : Tendsto (fun n : ℕ => Real.log (2*Real.pi) -
        (Real.log ((n:ℝ)+1+1) - Real.log ((n:ℝ)+1))) atTop
        (𝓝 (Real.log (2*Real.pi) - 0)) := tendsto_const_nhds.sub ht
    simp only [sub_zero] at ht'
    convert ht' using 1
    ext n
    rw [quad_cw_partial, show (n:ℝ)+1+1 = (n:ℝ)+2 by ring]
    ring
  exact (tendsto_add_atTop_iff_nat 1).1 hh

def quadD (f : ℤ → ℝ) (i : ℤ) : ℝ := f (i-1) - 2*f i + f (i+1)

theorem quad_finite_shift {f : ℤ → ℝ} (hf : HasFiniteSupport f) (c : ℤ) :
    HasFiniteSupport (fun i => f (i+c)) :=
  hf.comp_of_injective (add_left_injective c)

theorem quad_finite_D {f : ℤ → ℝ} (hf : HasFiniteSupport f) :
    HasFiniteSupport (quadD f) := by
  have hm := quad_finite_shift hf (-1)
  have hp := quad_finite_shift hf 1
  change HasFiniteSupport (fun i => f (i-1) - 2*f i + f (i+1))
  simpa only [Pi.add_def, Pi.sub_def, Pi.mul_def, sub_eq_add_neg, Pi.neg_apply] using
    (hm.sub (hf.mul_right (fun _ => 2))).add hp

theorem quad_curv (f : ℤ → ℝ) (i : ℤ) :
    curv f i = quadD f i + if i = 0 then 1 else 0 := by
  unfold curv occ quadD
  rw [show i-1+1 = i by omega]
  split_ifs <;> first | omega | ring

theorem quad_finite_curv {f : ℤ → ℝ} (hf : HasFiniteSupport f) :
    HasFiniteSupport (curv f) := by
  have hd : HasFiniteSupport (fun i : ℤ => if i = 0 then (1:ℝ) else 0) := by
    simp [HasFiniteSupport, Function.support]
  have he : curv f = quadD f + (fun i => if i = 0 then 1 else 0) :=
    funext (quad_curv f)
  rw [he]
  exact (quad_finite_D hf).add hd

theorem quad_shift (f a : ℤ → ℝ) (c : ℤ) :
    (∑ᶠ i, f (i+c) * a i) = ∑ᶠ i, f i * a (i-c) := by
  have h := finsum_comp (g := fun i => f i * a (i-c))
    (fun i : ℤ => i+c) (Equiv.addRight c).bijective
  simpa only [add_sub_cancel_right] using h

theorem quad_sbp {f : ℤ → ℝ} (hf : HasFiniteSupport f) (a : ℤ → ℝ) :
    (∑ᶠ i, quadD f i * a i) = ∑ᶠ i, f i * quadD a i := by
  have hm := (quad_finite_shift hf (-1)).mul_left a
  have hp := (quad_finite_shift hf 1).mul_left a
  have h0 := hf.mul_left a
  calc
    _ = (∑ᶠ i, f (i-1)*a i) - 2*(∑ᶠ i, f i*a i) +
        (∑ᶠ i, f (i+1)*a i) := by
      simp only [quadD, add_mul, sub_mul, mul_assoc]
      rw [finsum_add_distrib, finsum_sub_distrib, ← mul_finsum]
      · exact hm
      · exact h0.mul_right (fun _ => 2)
      · exact hm.sub (h0.mul_right (fun _ => 2))
      · exact hp
    _ = (∑ᶠ i, f i*a (i+1)) - 2*(∑ᶠ i, f i*a i) +
        (∑ᶠ i, f i*a (i-1)) := by
      rw [show (fun i => f (i-1)*a i) = (fun i => f (i+ -1)*a i) by rfl,
        quad_shift, quad_shift]
      simp
    _ = _ := by
      have he : (∑ᶠ i, f i * quadD a i) =
          (∑ᶠ i, f i*a (i-1)) - 2*(∑ᶠ i, f i*a i) +
          (∑ᶠ i, f i*a (i+1)) := by
        simp only [quadD, mul_add, mul_sub]
        simp_rw [show ∀ i, f i*(2*a i) = 2*(f i*a i) by intro i; ring]
        rw [finsum_add_distrib, finsum_sub_distrib, ← mul_finsum]
        · exact hf.mul_left (fun i => a (i-1))
        · exact h0.mul_right (fun _ => 2)
        · exact (hf.mul_left (fun i => a (i-1))).sub
            (h0.mul_right (fun _ => 2))
        · exact hf.mul_left (fun i => a (i+1))
      rw [he]
      ring

def quadB (K f g : ℤ → ℝ) : ℝ :=
  ∑ᶠ i, f i * ∑ᶠ j, g j * K (i-j)

theorem quad_Bsum (K : ℤ → ℝ) {f g : ℤ → ℝ}
    (hf : HasFiniteSupport f) (hg : HasFiniteSupport g) :
    quadB K f g = ∑ i ∈ hf.toFinset, ∑ j ∈ hg.toFinset, f i*g j*K (i-j) := by
  unfold quadB
  rw [finsum_eq_sum_of_support_subset_of_finite _ (support_mul_subset_left _ _) hf]
  apply Finset.sum_congr rfl
  intro i hi
  rw [finsum_eq_sum_of_support_subset_of_finite _ (support_mul_subset_left _ _) hg,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  ring

theorem quad_Bsymm (K : ℤ → ℝ) (hK : ∀ z, K (-z) = K z)
    {f g : ℤ → ℝ} (hf : HasFiniteSupport f) (hg : HasFiniteSupport g) :
    quadB K f g = quadB K g f := by
  rw [quad_Bsum K hf hg, quad_Bsum K hg hf, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  rw [show j-i = -(i-j) by ring, hK]
  ring

theorem quad_Bsub_left (K g : ℤ → ℝ) {f h : ℤ → ℝ}
    (hf : HasFiniteSupport f) (hh : HasFiniteSupport h) :
    quadB K (f-h) g = quadB K f g - quadB K h g := by
  unfold quadB
  simp only [Pi.sub_apply, sub_mul]
  exact finsum_sub_distrib (hf.mul_left _) (hh.mul_left _)

theorem quad_Bsub_right (K f : ℤ → ℝ) {g h : ℤ → ℝ}
    (hf : HasFiniteSupport f) (hg : HasFiniteSupport g) (hh : HasFiniteSupport h) :
    quadB K f (g-h) = quadB K f g - quadB K f h := by
  have hi (i : ℤ) : (∑ᶠ j, (g j-h j)*K (i-j)) =
      (∑ᶠ j, g j*K (i-j)) - ∑ᶠ j, h j*K (i-j) := by
    simp only [sub_mul]
    exact finsum_sub_distrib (hg.mul_left _) (hh.mul_left _)
  unfold quadB
  simp only [Pi.sub_apply, hi, mul_sub]
  exact finsum_sub_distrib (hf.mul_left _) (hf.mul_left _)

theorem quad_BD (K : ℤ → ℝ) {f g : ℤ → ℝ}
    (hf : HasFiniteSupport f) (hg : HasFiniteSupport g) :
    quadB K (quadD f) g = quadB (quadD K) f g := by
  unfold quadB
  rw [quad_sbp hf]
  apply finsum_congr
  intro i
  congr 1
  unfold quadD
  simp only
  symm
  simp only [mul_add, mul_sub]
  simp_rw [show ∀ j, g j*(2*K (i-j)) = 2*(g j*K (i-j)) by intro j; ring]
  rw [finsum_add_distrib, finsum_sub_distrib, ← mul_finsum]
  · simp_rw [show ∀ j : ℤ, i-j-1 = i-1-j by intro j; ring,
      show ∀ j : ℤ, i-j+1 = i+1-j by intro j; ring]
  · exact hg.mul_left (fun j => K (i-j-1))
  · exact (hg.mul_left (fun j => K (i-j))).mul_right (fun _ => 2)
  · exact (hg.mul_left (fun j => K (i-j-1))).sub
      ((hg.mul_left (fun j => K (i-j))).mul_right (fun _ => 2))
  · exact hg.mul_left (fun j => K (i-j+1))

theorem quad_even_D {K : ℤ → ℝ} (hK : ∀ z, K (-z) = K z) :
    ∀ z, quadD K (-z) = quadD K z := by
  intro z
  simp only [quadD, show -z-1 = -(z+1) by ring,
    show -z+1 = -(z-1) by ring, hK]
  ring

def quadC (z : ℤ) : ℝ := if z = 0 then 2*Real.log (2*Real.pi) else -cw z.natAbs

def quadCorr (f : ℤ → ℝ) (z : ℤ) : ℝ := ∑ᶠ i, f i * f (i+z)

theorem quad_corr_sum {f : ℤ → ℝ} (hf : HasFiniteSupport f) (z : ℤ) :
    quadCorr f z = ∑ i ∈ hf.toFinset, f i*f (i+z) := by
  exact finsum_eq_sum_of_support_subset_of_finite _ (support_mul_subset_left _ _) hf

theorem quad_corr_finite {f : ℤ → ℝ} (hf : HasFiniteSupport f) :
    HasFiniteSupport (quadCorr f) := by
  have he : quadCorr f = fun z => ∑ i ∈ hf.toFinset, f i*f (i+z) :=
    funext (quad_corr_sum hf)
  rw [he]
  apply HasFiniteSupport.sum
  intro i
  exact (hf.comp_of_injective (add_right_injective i)).mul_right (fun _ => f i)

theorem quad_corr_nat_finite {f : ℤ → ℝ} (hf : HasFiniteSupport f) :
    HasFiniteSupport (fun k : ℕ => quadCorr f ((k:ℤ)+1)) :=
  (quad_corr_finite hf).comp_of_injective
    (g := fun k : ℕ => (k:ℤ)+1) (by
      intro a b h
      have he : (a:ℤ) = (b:ℤ) := add_right_cancel h
      exact_mod_cast he)

theorem quad_corr_neg (f : ℤ → ℝ) (z : ℤ) : quadCorr f (-z) = quadCorr f z := by
  unfold quadCorr
  rw [show (fun i => f i*f (i+ -z)) = (fun i => f i*f (i-z)) by rfl,
    ← quad_shift f f z]
  apply finsum_congr
  intro i
  ring

theorem quad_win {f : ℤ → ℝ} (hf : HasFiniteSupport f) (k : ℕ) :
    win f k = 2*quadCorr f 0 - 2*quadCorr f k := by
  have hs := quad_finite_shift hf k
  have hs2 : HasFiniteSupport (fun i => f (i+k)^2) := hs.fun_comp (g := fun x : ℝ => x^2) (by norm_num)
  have h02 : HasFiniteSupport (fun i => f i^2) := hf.fun_comp (g := fun x : ℝ => x^2) (by norm_num)
  have hc : HasFiniteSupport (fun i => 2*(f i*f (i+k))) :=
    (hf.mul_left _).mul_right (fun _ => 2)
  have he : win f k = (∑ᶠ i, f (i+k)^2) - 2*(∑ᶠ i, f i*f (i+k)) +
      ∑ᶠ i, f i^2 := by
    unfold win
    rw [show (fun i => (f (i+k)-f i)^2) =
      (fun i => (f (i+k)^2-2*(f i*f (i+k))) + f i^2) by funext i; ring]
    have hd : HasFiniteSupport (fun i => f (i+k)^2 - 2*(f i*f (i+k))) := hs2.sub hc
    rw [finsum_add_distrib hd h02, finsum_sub_distrib hs2 hc,
      ← mul_finsum]
  have ht := finsum_comp (g := fun i => f i^2) (fun i : ℤ => i+k)
    (Equiv.addRight (k:ℤ)).bijective
  rw [he, ht]
  simp only [quadCorr, add_zero, pow_two]
  ring

theorem quad_en_corr {f : ℤ → ℝ} (hf : HasFiniteSupport f) :
    en f = 2*Real.log (2*Real.pi)*quadCorr f 0 -
      2*∑' k : ℕ, cw (k+1)*quadCorr f ((k:ℤ)+1) := by
  have hc : Summable (fun k : ℕ => cw (k+1)*quadCorr f ((k:ℤ)+1)) :=
    summable_of_hasFiniteSupport ((quad_corr_nat_finite hf).mul_right _)
  have h0 : Summable (fun k : ℕ => cw (k+1)*(2*quadCorr f 0)) :=
    cw_sum.summable.mul_right _
  unfold en
  simp_rw [quad_win hf, Nat.cast_add, Nat.cast_one, mul_sub,
    show ∀ k, cw (k+1)*(2*quadCorr f ((k:ℤ)+1)) =
      2*(cw (k+1)*quadCorr f ((k:ℤ)+1)) by intro k; ring]
  rw [h0.tsum_sub (hc.mul_left 2), tsum_mul_right, tsum_mul_left, cw_sum.tsum_eq]
  ring

theorem quad_Bcorr (K : ℤ → ℝ) (hK : ∀ z, K (-z) = K z)
    {f : ℤ → ℝ} (hf : HasFiniteSupport f) :
    quadB K f f = ∑ᶠ z, K z * quadCorr f z := by
  unfold quadB
  rw [finsum_eq_sum_of_support_subset_of_finite _ (support_mul_subset_left _ _) hf]
  calc
    _ = ∑ i ∈ hf.toFinset, ∑ᶠ z, K z*(f i*f (i+z)) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [mul_finsum]
      have he := finsum_comp (g := fun j => f i*(f j*K (i-j)))
        (fun z : ℤ => i+z) (Equiv.addLeft i).bijective
      rw [← he]
      apply finsum_congr
      intro z
      rw [show i-(i+z) = -z by ring, hK]
      ring
    _ = ∑ᶠ z, ∑ i ∈ hf.toFinset, K z*(f i*f (i+z)) := by
      apply sum_finsum_comm
      intro i hi
      exact ((hf.comp_of_injective (add_right_injective i)).mul_right
        (fun _ => f i)).mul_right K
    _ = _ := by
      apply finsum_congr
      intro z
      rw [← Finset.mul_sum, ← quad_corr_sum hf]

theorem quad_C_even (z : ℤ) : quadC (-z) = quadC z := by simp [quadC]

theorem quad_C_pos (k : ℕ) : quadC ((k:ℤ)+1) = -cw (k+1) := by
  simp [quadC, show (k:ℤ)+1 ≠ 0 by omega,
    show ((k:ℤ)+1).natAbs = k+1 by omega]

set_option maxHeartbeats 800000 in
theorem quad_C_energy {f : ℤ → ℝ} (hf : HasFiniteSupport f) :
    quadB quadC f f = en f := by
  rw [quad_Bcorr quadC quad_C_even hf, quad_en_corr hf]
  have hfin := (quad_corr_finite hf).mul_right quadC
  have ht : (∑' z, quadC z * quadCorr f z) = ∑ᶠ z, quadC z * quadCorr f z :=
    tsum_eq_finsum hfin
  rw [← ht]
  have hc : Summable (fun k : ℕ => cw (k+1)*quadCorr f ((k:ℤ)+1)) :=
    summable_of_hasFiniteSupport ((quad_corr_nat_finite hf).mul_right _)
  have hp : Summable (fun k : ℕ => quadC ((k:ℤ)+1)*quadCorr f ((k:ℤ)+1)) := by
    simpa only [quad_C_pos, neg_mul] using hc.neg
  have hn : Summable (fun k : ℕ => quadC (-((k:ℤ)+1))*quadCorr f (-((k:ℤ)+1))) := by
    simpa only [quad_C_even, quad_corr_neg] using hp
  rw [tsum_of_add_one_of_neg_add_one (f := fun z => quadC z*quadCorr f z) hp hn]
  simp_rw [quad_C_even, quad_corr_neg, quad_C_pos, neg_mul]
  rw [tsum_neg]
  simp [quadC]
  ring

section
variable (kap_diff : ∀ z : ℤ, kap (z+1) - 2*kap z + kap (z-1) =
  if z = 0 then - Real.log (2*Real.pi) else Real.log z)
variable (kap_neg : ∀ z : ℤ, kap (-z) = kap z)

include kap_diff in
theorem quad_Dkap (z : ℤ) : quadD kap z =
    if z = 0 then -Real.log (2*Real.pi) else Real.log z := by
  have h := kap_diff z
  dsimp [quadD]
  linarith

include kap_diff kap_neg in
theorem quad_kernel : quadD (quadD kap) = quadC := by
  have hpos : ∀ n : ℕ, quadD (quadD kap) n = quadC n := by
    intro n
    rw [quadD]
    simp only [quad_Dkap kap_diff]
    cases n with
    | zero => simp [quadC]
    | succ n =>
      cases n with
      | zero =>
        simp [quadC, cw,
          Real.log_mul (by norm_num : (2:ℝ) ≠ 0) Real.pi_ne_zero]
      | succ n =>
        have h0 : (n:ℤ)+1+1 ≠ 0 := by omega
        have hm : (n:ℤ)+1+1-1 ≠ 0 := by omega
        have hp : (n:ℤ)+1+1+1 ≠ 0 := by omega
        simp only [Nat.cast_succ, h0, hm, hp, ↓reduceIte, quadC]
        rw [show ((n:ℤ)+1+1).natAbs = n+2 by omega, quad_cw_succ]
        push_cast
        rw [show (n:ℝ)+1+1-1 = (n:ℝ)+1 by ring,
          show (n:ℝ)+1+1 = (n:ℝ)+2 by ring,
          show (n:ℝ)+2+1 = (n:ℝ)+3 by ring]
        ring
  funext z
  cases z with
  | ofNat n => exact hpos n
  | negSucc n =>
    rw [Int.negSucc_eq, quad_even_D (quad_even_D kap_neg), quad_C_even]
    simpa only [Nat.cast_add, Nat.cast_one] using hpos (n+1)

include kap_diff kap_neg in
theorem quad_pair_reduce {v w : ℤ → ℝ}
    (hv : HasFiniteSupport v) (hw : HasFiniteSupport w) :
    pair v v - 2*pair v w + pair w w = quadB quadC (v-w) (v-w) := by
  have hcv := quad_finite_curv hv
  have hcw := quad_finite_curv hw
  have hd := quad_finite_D (hv.sub hw)
  have hc : curv v - curv w = quadD (v-w) := by
    funext i
    simp only [Pi.sub_apply, quad_curv, quadD]
    ring
  have he : pair v v - 2*pair v w + pair w w =
      quadB kap (curv v-curv w) (curv v-curv w) := by
    rw [quad_Bsub_left kap _ hcv hcw,
      quad_Bsub_right kap _ hcv hcv hcw,
      quad_Bsub_right kap _ hcw hcv hcw,
      quad_Bsymm kap kap_neg hcw hcv]
    change quadB kap (curv v) (curv v) - 2*quadB kap (curv v) (curv w) +
      quadB kap (curv w) (curv w) = _
    ring
  rw [he, hc, quad_BD kap (hv.sub hw) hd,
    quad_Bsymm (quadD kap) (quad_even_D kap_neg) (hv.sub hw) hd,
    quad_BD (quadD kap) (hv.sub hw) (hv.sub hw), quad_kernel kap_diff kap_neg]

include kap_diff kap_neg in
theorem quad_en {v w : ℤ → ℝ} (hv : (Function.support v).Finite)
    (hw : (Function.support w).Finite) :
    pair v v - 2 * pair v w + pair w w = en (v-w) := by
  exact (quad_pair_reduce kap_diff kap_neg hv hw).trans
    (quad_C_energy (HasFiniteSupport.sub hv hw))

end

end
theorem path_pos {v : ℤ → ℝ} (hv : Path v) (i : ℤ) : 0 ≤ v i := ord_nonneg hv i
theorem path_int {v : ℤ → ℝ} (hv : Path v) (i : ℤ) : ∃ a : ℤ, v i = a :=
  ord_integer hv i

theorem path_width {v : ℤ → ℝ} (hv : Path v) : Width v (mass v) := by
  choose f hf using ord_nat hv
  let s := hv.1.toFinset
  have hm : mass v = ((∑ i ∈ s, f i : ℕ) : ℝ) := by
    rw [mass, finsum_eq_sum_of_support_subset _ (show support v ⊆ ↑s by simp [s]), Nat.cast_sum]
    exact Finset.sum_congr rfl fun i _ => hf i
  intro i hi
  rw [hm] at hi
  rcases le_abs.mp hi with h|h
  · apply ord_vanishing_right hv hm
    exact_mod_cast h
  · apply ord_vanishing_left hv hm
    exact_mod_cast (le_neg.mpr h)

theorem en_summable {a : ℤ → ℝ} (ha : (Function.support a).Finite) :
    Summable (fun k : ℕ => cw (k+1) * win a (k+1)) := by
  have hc : Summable (fun k : ℕ => cw (k+1)*quadCorr a ((k:ℤ)+1)) :=
    summable_of_hasFiniteSupport ((quad_corr_nat_finite ha).mul_right _)
  have h0 : Summable (fun k : ℕ => cw (k+1)*(2*quadCorr a 0)) :=
    cw_sum.summable.mul_right _
  simp_rw [quad_win ha, Nat.cast_add, Nat.cast_one, mul_sub,
    show ∀ k, cw (k+1)*(2*quadCorr a ((k:ℤ)+1)) =
      2*(cw (k+1)*quadCorr a ((k:ℤ)+1)) by intro k; ring]
  exact h0.sub (hc.mul_left 2)

section

/- 在单位圆上分解二次多项式，计算反正弦分布的对数势。 -/
open MeasureTheory Metric

lemma circle_roots (y : ℝ) : ∃ a b : ℂ, a + b = y ∧ a*b = 1 := by
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq ((y : ℂ)^2 - 4) (by decide : 0 < 2)
  refine ⟨((y : ℂ)+d)/2, ((y : ℂ)-d)/2, by ring, ?_⟩
  linear_combination -hd / 4

lemma circle_root_norm (y : ℝ) (hy : |y| ≤ 2) (a b : ℂ)
    (hs : a+b = y) (hp : a*b = 1) : ‖a‖ = 1 := by
  have hq : a^2 - (y : ℂ)*a + 1 = 0 := by rw [← hs, ← hp]; ring
  have hr := congrArg Complex.re hq
  have hi := congrArg Complex.im hq
  simp [pow_two, Complex.mul_re, Complex.mul_im] at hr hi
  have hy2 : y^2 ≤ 4 := by nlinarith [sq_le_sq₀ (abs_nonneg y) (by norm_num : (0:ℝ) ≤ 2) |>.mpr hy, sq_abs y]
  have hn : a.re^2 + a.im^2 = 1 := by
    by_cases ha : a.im = 0
    · rw [ha] at hr ⊢
      nlinarith [sq_nonneg (2*a.re-y)]
    · have h : 2*a.re-y = 0 := by
        have : (2*a.re-y)*a.im = 0 := by nlinarith [hi]
        exact (mul_eq_zero.mp this).resolve_right ha
      linear_combination a.re*h - hr
  have hnorm := Complex.normSq_eq_norm_sq a
  rw [Complex.normSq_apply] at hnorm
  nlinarith [norm_nonneg a]

lemma circle_poly_norm (L x : ℝ) (z : ℂ) (hz : ‖z‖ = 1) :
    ‖(L : ℂ)*z^2 - (x : ℂ)*z + L‖ = |x-L*(2*z.re)| := by
  have hc : z * (starRingEnd ℂ) z = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
    norm_num
  have he : (L : ℂ)*z^2 - (x : ℂ)*z + L = z * ((L*(2*z.re)-x : ℝ) : ℂ) := by
    have hs : z + (starRingEnd ℂ) z = 2*(z.re : ℂ) := by apply Complex.ext <;> simp <;> ring
    push_cast
    rw [← hs]
    linear_combination -(L : ℂ) * hc
  rw [he, norm_mul, hz, one_mul, Complex.norm_real, Real.norm_eq_abs]
  exact abs_sub_comm _ _

lemma circle_half (L x : ℝ)
    (h : CircleIntegrable (fun z : ℂ => Real.log (x-L*(2*z.re))) 0 1) :
    IntervalIntegrable (fun t => Real.log (x-L*(2*Real.cos t))) volume 0 Real.pi ∧
    avg (fun u => Real.log (x-L*u)) =
      circleAverage (fun z : ℂ => Real.log (x-L*(2*z.re))) 0 1 := by
  have hf : IntervalIntegrable (fun t => Real.log (x-L*(2*Real.cos t))) volume 0 (2*Real.pi) := by
    simpa [CircleIntegrable, circleMap_zero_re] using h
  have h₁ := hf.mono_set (show Set.uIcc 0 Real.pi ⊆ Set.uIcc 0 (2*Real.pi) by
    rw [Set.uIcc_of_le Real.pi_pos.le, Set.uIcc_of_le (by positivity)]
    intro t ht; exact ⟨ht.1, by linarith [ht.2, Real.pi_pos]⟩)
  have h₂ := hf.mono_set (show Set.uIcc Real.pi (2*Real.pi) ⊆ Set.uIcc 0 (2*Real.pi) by
    rw [Set.uIcc_of_le (by linarith [Real.pi_pos]), Set.uIcc_of_le (by positivity)]
    intro t ht; exact ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩)
  refine ⟨h₁, ?_⟩
  have he : (∫ t in Real.pi..2*Real.pi, Real.log (x-L*(2*Real.cos t))) =
      ∫ t in (0:ℝ)..Real.pi, Real.log (x-L*(2*Real.cos t)) := by
    have hh := intervalIntegral.integral_comp_sub_left
      (fun t => Real.log (x-L*(2*Real.cos t))) (a := Real.pi) (b := 2*Real.pi) (2*Real.pi)
    simpa [Real.cos_two_pi_sub, show 2*Real.pi-Real.pi = Real.pi by ring] using hh
  rw [avg, circleAverage_def]
  simp only [circleMap_zero_re, one_mul, smul_eq_mul]
  rw [← intervalIntegral.integral_add_adjacent_intervals h₁ h₂, he]
  field_simp
  <;> ring

lemma circle_formula (L x : ℝ) (hl : 0 < L) (a b : ℂ)
    (hs : a+b = (x/L : ℝ)) (hp : a*b = 1) :
    CircleIntegrable (fun z : ℂ => Real.log (x-L*(2*z.re))) 0 1 ∧
    circleAverage (fun z : ℂ => Real.log (x-L*(2*z.re))) 0 1 =
      Real.log L + Real.posLog ‖a‖ + Real.posLog ‖b‖ := by
  let f : ℂ → ℝ := fun z => Real.log ‖(L : ℂ)*z^2 - (x : ℂ)*z + L‖
  let g : ℂ → ℝ := fun z => Real.log L + Real.log ‖z-a‖ + Real.log ‖z-b‖
  have hfg : f =ᶠ[codiscreteWithin (sphere (0 : ℂ) |(1:ℝ)|)] g := by
    filter_upwards [compl_finite_mem_codiscreteWithin (Set.toFinite ({a,b} : Set ℂ))] with z hz
    have hza : z-a ≠ 0 := sub_ne_zero.mpr (by simpa using (show z ≠ a from by aesop))
    have hzb : z-b ≠ 0 := sub_ne_zero.mpr (by simpa using (show z ≠ b from by aesop))
    have hL : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hl.ne'
    have hxs : (L : ℂ)*(a+b) = x := by rw [hs]; push_cast; field_simp
    have he : (L : ℂ)*z^2 - (x : ℂ)*z + L = (L : ℂ)*(z-a)*(z-b) := by
      linear_combination z*hxs - (L : ℂ)*hp
    dsimp [f,g]
    rw [he]
    simp only [norm_mul]
    rw [Real.log_mul (mul_ne_zero (norm_ne_zero_iff.mpr hL)
      (norm_ne_zero_iff.mpr hza)) (norm_ne_zero_iff.mpr hzb),
      Real.log_mul (norm_ne_zero_iff.mpr hL) (norm_ne_zero_iff.mpr hza)]
    simp [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hl]
  have hg : CircleIntegrable g 0 1 :=
    ((circleIntegrable_const (Real.log L) 0 1).add (circleIntegrable_log_norm_sub_const 1)).add
      (circleIntegrable_log_norm_sub_const 1)
  have hf : CircleIntegrable f 0 1 := CircleIntegrable.congr_codiscreteWithin hfg.symm hg
  have he : Set.EqOn f (fun z : ℂ => Real.log (x-L*(2*z.re))) (sphere 0 |(1:ℝ)|) := by
    intro z hz
    have hn : ‖z‖ = 1 := by simpa [mem_sphere_iff_norm] using hz
    dsimp [f]
    rw [circle_poly_norm L x z hn, Real.log_abs]
  refine ⟨(circleIntegrable_congr he).mp hf, ?_⟩
  rw [← circleAverage_congr_sphere he, circleAverage_congr_codiscreteWithin hfg (by norm_num)]
  dsimp [g]
  have ha : CircleIntegrable (fun z : ℂ => Real.log ‖z-a‖) 0 1 := circleIntegrable_log_norm_sub_const 1
  have hb : CircleIntegrable (fun z : ℂ => Real.log ‖z-b‖) 0 1 := circleIntegrable_log_norm_sub_const 1
  have hc : CircleIntegrable (fun z : ℂ => Real.log L + Real.log ‖z-a‖) 0 1 :=
    (circleIntegrable_const (Real.log L) 0 1).add ha
  rw [circleAverage_fun_add hc hb,
    circleAverage_fun_add (circleIntegrable_const (Real.log L) 0 1) ha,
    circleAverage_const, circleAverage_log_norm_sub_const_eq_posLog,
    circleAverage_log_norm_sub_const_eq_posLog]

theorem avg_log (L x : ℝ) (hl : 0 < L) :
    IntervalIntegrable (fun t => Real.log (x-L*(2*Real.cos t))) volume 0 Real.pi ∧
    Real.log L ≤ avg (fun u => Real.log (x-L*u)) ∧
    (|x| ≤ 2*L → avg (fun u => Real.log (x-L*u)) = Real.log L) := by
  obtain ⟨a,b,hs,hp⟩ := circle_roots (x/L)
  obtain ⟨hi,he⟩ := circle_formula L x hl a b hs hp
  obtain ⟨hint,havg⟩ := circle_half L x hi
  rw [he] at havg
  refine ⟨hint, ?_, ?_⟩
  · rw [havg]
    linarith [Real.posLog_nonneg (x := ‖a‖), Real.posLog_nonneg (x := ‖b‖)]
  · intro hx
    have hy : |x/L| ≤ 2 := by rw [abs_div, abs_of_pos hl]; exact (div_le_iff₀ hl).mpr hx
    have ha := circle_root_norm (x/L) hy a b hs hp
    have hb := circle_root_norm (x/L) hy b a (by simpa [add_comm] using hs) (by simpa [mul_comm] using hp)
    simpa [ha,hb] using havg

end

section

/- 平衡势在原点的值。 -/
lemma zero_primitive_continuous (c : ℝ) (hc : c ≠ 0) :
    Continuous (fun t : ℝ => Real.sin t * Real.cos t * Real.log (c * Real.cos t)) := by
  have h := Real.continuous_sin.mul
    ((Real.continuous_cos.const_mul c).mul_log)
  have he : (fun t : ℝ => Real.sin t * Real.cos t * Real.log (c * Real.cos t)) =
      (fun t : ℝ => (Real.sin t * (c * Real.cos t * Real.log (c * Real.cos t))) / c) := by
    funext t
    field_simp
  rw [he]
  exact h.div_const c

lemma zero_primitive_deriv (c t : ℝ) (hc : c ≠ 0) (ht : Real.cos t ≠ 0) :
    HasDerivAt (fun t : ℝ => Real.sin t * Real.cos t * Real.log (c * Real.cos t))
      (2 * (Real.cos t ^ 2 * Real.log (c * Real.cos t)) -
        Real.log (c * Real.cos t) - Real.sin t ^ 2) t := by
  have h := ((Real.hasDerivAt_sin t).mul (Real.hasDerivAt_cos t)).mul
    (((Real.hasDerivAt_cos t).const_mul c).log (mul_ne_zero hc ht))
  apply h.congr_deriv
  simp only [Pi.mul_apply]
  field_simp
  ring_nf
  rw [show Real.sin t ^ 2 = 1 - Real.cos t ^ 2 by
    nlinarith [Real.sin_sq_add_cos_sq t]]
  ring

lemma zero_weighted_integral (c : ℝ) (hc : c ≠ 0)
    (hlog : IntervalIntegrable (fun t => Real.log (c * Real.cos t))
      MeasureTheory.volume 0 Real.pi) :
    (∫ t in (0 : ℝ)..Real.pi, Real.cos t ^ 2 * Real.log (c * Real.cos t)) =
      (∫ t in (0 : ℝ)..Real.pi, Real.log (c * Real.cos t)) / 2 + Real.pi / 4 := by
  let F := fun t : ℝ => Real.sin t * Real.cos t * Real.log (c * Real.cos t)
  let G := fun t : ℝ => 2 * (Real.cos t ^ 2 * Real.log (c * Real.cos t)) -
    Real.log (c * Real.cos t) - Real.sin t ^ 2
  have hw : IntervalIntegrable (fun t => Real.cos t ^ 2 * Real.log (c * Real.cos t))
      MeasureTheory.volume 0 Real.pi := by
    exact hlog.continuousOn_mul (Real.continuous_cos.pow 2).continuousOn
  have hs : IntervalIntegrable (fun t : ℝ => Real.sin t ^ 2)
      MeasureTheory.volume 0 Real.pi := (Real.continuous_sin.pow 2).intervalIntegrable _ _
  have hg : IntervalIntegrable G MeasureTheory.volume 0 Real.pi :=
    ((hw.const_mul 2).sub hlog).sub hs
  have hp := Real.pi_pos
  have hleft : IntervalIntegrable G MeasureTheory.volume 0 (Real.pi / 2) := by
    apply hg.mono_set
    rw [Set.uIcc_of_le (by positivity), Set.uIcc_of_le hp.le]
    intro x hx
    exact ⟨hx.1, by linarith [hx.2]⟩
  have hright : IntervalIntegrable G MeasureTheory.volume (Real.pi / 2) Real.pi := by
    apply hg.mono_set
    rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le hp.le]
    intro x hx
    exact ⟨by linarith [hx.1], hx.2⟩
  have hi₁ : (∫ t in (0 : ℝ)..(Real.pi / 2), G t) = F (Real.pi / 2) - F 0 := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by positivity)
      (zero_primitive_continuous c hc).continuousOn _ hleft
    intro t ht
    apply zero_primitive_deriv c t hc
    exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1], ht.2⟩).ne'
  have hi₂ : (∫ t in (Real.pi / 2)..Real.pi, G t) = F Real.pi - F (Real.pi / 2) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by linarith)
      (zero_primitive_continuous c hc).continuousOn _ hright
    intro t ht
    apply zero_primitive_deriv c t hc
    exact (Real.cos_neg_of_pi_div_two_lt_of_lt ht.1 (by linarith [ht.2])).ne
  have hi : (∫ t in (0 : ℝ)..Real.pi, G t) = 0 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hleft hright, hi₁, hi₂]
    simp [F]
  dsimp only [G] at hi
  rw [intervalIntegral.integral_sub ((hw.const_mul 2).sub hlog) hs,
    intervalIntegral.integral_sub (hw.const_mul 2) hlog,
    intervalIntegral.integral_const_mul, integral_sin_sq] at hi
  simp only [Real.sin_zero, Real.sin_pi, zero_mul, sub_zero, zero_add] at hi
  linarith

section
variable (avg_log : ∀ (L x : ℝ), 0 < L →
    IntervalIntegrable (fun t => Real.log (x - L*(2*Real.cos t))) MeasureTheory.volume 0 Real.pi ∧
    Real.log L ≤ avg (fun u => Real.log (x-L*u)) ∧
    (|x| ≤ 2*L → avg (fun u => Real.log (x-L*u)) = Real.log L))

include avg_log

theorem pot_zero (L : ℝ) (hl : 0 < L) : pot L 0 = L^2 * Real.log L - L^2 := by
  have hlog := (avg_log L 0 hl).1
  have hav := (avg_log L 0 hl).2.2 (by simpa using (mul_pos (by norm_num : (0:ℝ)<2) hl).le)
  have he : (fun t : ℝ => Real.log (0 - L * (2 * Real.cos t))) =
      (fun t : ℝ => Real.log ((-2 * L) * Real.cos t)) := by
    funext t
    congr 1
    ring
  rw [he] at hlog
  have hw := zero_weighted_integral (-2 * L) (by positivity) hlog
  have hc : IntervalIntegrable (fun t : ℝ => Real.cos t ^ 2)
      MeasureTheory.volume 0 Real.pi := (Real.continuous_cos.pow 2).intervalIntegrable _ _
  have hwl : IntervalIntegrable (fun t : ℝ => Real.cos t ^ 2 * Real.log ((-2 * L) * Real.cos t))
      MeasureTheory.volume 0 Real.pi := by
    exact hlog.continuousOn_mul (Real.continuous_cos.pow 2).continuousOn
  have hb : (fun t : ℝ => barn (0 - L * (2 * Real.cos t))) =
      (fun t : ℝ => (2 * L^2) * (Real.cos t ^ 2 * Real.log ((-2 * L) * Real.cos t)) -
        (3 * L^2) * Real.cos t ^ 2) := by
    funext t
    unfold barn
    rw [show 0 - L * (2 * Real.cos t) = (-2 * L) * Real.cos t by ring]
    ring
  unfold pot avg
  rw [hb, intervalIntegral.integral_sub (hwl.const_mul _) (hc.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hw, integral_cos_sq]
  unfold avg at hav
  rw [he] at hav
  have hp := Real.pi_ne_zero
  simp only [Real.sin_zero, Real.sin_pi, mul_zero, sub_zero, zero_add]
  field_simp at hav ⊢
  nlinarith [hav]
end

end

section

/- 势减去主项后是凸函数，并在极限轮廓的支撑区间上为零。 -/
open MeasureTheory Set intervalIntegral

-- 连续的一阶原函数。
def potG (x : ℝ) := x * Real.log x - x

lemma potG_cont : Continuous potG := Real.continuous_mul_log.sub continuous_id

lemma pot_barn_deriv (x : ℝ) : HasDerivAt barn (potG x) x := by
  by_cases hx : x = 0
  · subst x
    rw [hasDerivAt_iff_tendsto_slope]
    have hc : Continuous (fun x : ℝ => x * Real.log x / 2 - 3*x/4) :=
      (Real.continuous_mul_log.div_const 2).sub ((continuous_const.mul continuous_id).div_const 4)
    have he : slope barn 0 =ᶠ[𝓝[≠] 0] (fun x : ℝ => x * Real.log x / 2 - 3*x/4) := by
      filter_upwards [self_mem_nhdsWithin] with x hx
      have hx' : x ≠ 0 := hx
      dsimp [slope, barn]
      field_simp
      <;> ring
    apply Filter.Tendsto.congr' he.symm
    simpa [potG] using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  · convert! ((((hasDerivAt_id x).pow 2).div_const 2).mul (Real.hasDerivAt_log hx)).sub
      ((((hasDerivAt_id x).pow 2).const_mul 3).div_const 4) using 1
    <;> simp only [potG, Pi.pow_apply, id_eq]
    <;> field_simp
    <;> ring

lemma pot_barn_cont : Continuous barn := (show Differentiable ℝ barn from fun x => (pot_barn_deriv x).differentiableAt).continuous

lemma pot_avg_cont {f : ℝ → ℝ} (hf : Continuous f) (L : ℝ) :
    Continuous (fun x => avg (fun u => f (x-L*u))) := by
  unfold avg
  apply Continuous.div_const
  exact continuous_parametric_intervalIntegral_of_continuous' (by fun_prop) 0 Real.pi

lemma pot_cont_swap {f : ℝ → ℝ} (hf : Continuous f) (L a b : ℝ) :
    (∫ x in a..b, ∫ t in 0..Real.pi, f (x-L*(2*Real.cos t))) =
      ∫ t in 0..Real.pi, ∫ x in a..b, f (x-L*(2*Real.cos t)) := by
  apply intervalIntegral_intervalIntegral_swap
  have hc : Continuous (fun p : ℝ × ℝ => f (p.1-L*(2*Real.cos p.2))) := by fun_prop
  exact (hc.continuousOn.integrableOn_compact
    (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)

lemma pot_sub (L a b : ℝ) :
    pot L b - pot L a = ∫ x in a..b, avg (fun u => potG (x-L*u)) := by
  unfold pot avg
  rw [intervalIntegral.integral_div, pot_cont_swap potG_cont]
  have hb : IntervalIntegrable (fun t => barn (b-L*(2*Real.cos t))) volume 0 Real.pi :=
    (pot_barn_cont.comp (by fun_prop)).intervalIntegrable _ _
  have ha : IntervalIntegrable (fun t => barn (a-L*(2*Real.cos t))) volume 0 Real.pi :=
    (pot_barn_cont.comp (by fun_prop)).intervalIntegrable _ _
  rw [← sub_div, ← intervalIntegral.integral_sub hb ha]
  congr 1
  apply intervalIntegral.integral_congr
  intro t ht
  symm
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro x hx
    simpa using! (pot_barn_deriv (x-L*(2*Real.cos t))).comp x
      ((hasDerivAt_id x).sub_const (L*(2*Real.cos t)))
  · exact (potG_cont.comp (by fun_prop)).intervalIntegrable a b

lemma pot_deriv (L x : ℝ) : HasDerivAt (pot L) (avg (fun u => potG (x-L*u))) x := by
  have h := ((pot_avg_cont potG_cont L).integral_hasStrictDerivAt 0 x).hasDerivAt
  have he : pot L = fun y => (∫ z in 0..y, avg (fun u => potG (z-L*u))) + pot L 0 := by
    funext y
    rw [← pot_sub]
    ring
  rw [he]
  simpa using h.add_const (pot L 0)

lemma pot_log_shift_int (a b c : ℝ) :
    IntervalIntegrable (fun x => Real.log (x-c)) volume a b := by
  simpa using (intervalIntegral.intervalIntegrable_log' (a := a-c) (b := b-c)).comp_sub_right c

lemma potG_sub (a b c : ℝ) :
    potG (b-c) - potG (a-c) = ∫ x in a..b, Real.log (x-c) := by
  rw [intervalIntegral.integral_comp_sub_right, integral_log]
  unfold potG
  ring

lemma pot_log_prod (L a b : ℝ) (hL : 0 ≤ L) (hab : a ≤ b) :
    Integrable (fun p : ℝ × ℝ => Real.log (p.2-L*(2*Real.cos p.1)))
      ((volume.restrict (Ioc 0 Real.pi)).prod (volume.restrict (Ioc a b))) := by
  have hm : Measurable (fun p : ℝ × ℝ => Real.log (p.2-L*(2*Real.cos p.1))) := by
    exact Real.measurable_log.comp (by fun_prop)
  apply (integrable_prod_iff hm.aestronglyMeasurable).2
  refine ⟨ae_of_all _ (fun t => (pot_log_shift_int a b (L*(2*Real.cos t))).1), ?_⟩
  let M := ∫ x in (a-2*L)..(b+2*L), ‖Real.log x‖
  apply (integrable_const M).mono' hm.stronglyMeasurable.norm.integral_prod_right'.aestronglyMeasurable
  apply ae_of_all
  intro t
  rw [Real.norm_of_nonneg (MeasureTheory.integral_nonneg (fun x => norm_nonneg _)),
    ← intervalIntegral.integral_of_le hab]
  change (∫ x in a..b, ‖Real.log (x-L*(2*Real.cos t))‖) ≤ M
  rw [intervalIntegral.integral_comp_sub_right (fun x => ‖Real.log x‖)]
  apply intervalIntegral.integral_mono_interval
  · nlinarith [Real.cos_le_one t]
  · linarith
  · nlinarith [Real.neg_one_le_cos t]
  · exact ae_of_all _ (fun x => norm_nonneg _)
  · exact intervalIntegrable_log'.norm

lemma potG_avg_sub (L a b : ℝ) (hL : 0 ≤ L) (hab : a ≤ b) :
    avg (fun u => potG (b-L*u)) - avg (fun u => potG (a-L*u)) =
      ∫ x in a..b, avg (fun u => Real.log (x-L*u)) := by
  have hb : IntervalIntegrable (fun t => potG (b-L*(2*Real.cos t))) volume 0 Real.pi :=
    (potG_cont.comp (by fun_prop)).intervalIntegrable _ _
  have ha : IntervalIntegrable (fun t => potG (a-L*(2*Real.cos t))) volume 0 Real.pi :=
    (potG_cont.comp (by fun_prop)).intervalIntegrable _ _
  unfold avg
  rw [← sub_div, ← intervalIntegral.integral_sub hb ha, intervalIntegral.integral_div]
  congr 1
  simp_rw [potG_sub]
  simp_rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le Real.pi_pos.le]
  exact integral_integral_swap (pot_log_prod L a b hL hab)

lemma pot_log_avg_int (L a b : ℝ) (hL : 0 ≤ L) (hab : a ≤ b) :
    IntervalIntegrable (fun x => avg (fun u => Real.log (x-L*u))) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  have h := (pot_log_prod L a b hL hab).integral_prod_right.div_const Real.pi
  simpa only [avg, intervalIntegral.integral_of_le Real.pi_pos.le, IntegrableOn] using! h

lemma potG_neg (x : ℝ) : potG (-x) = -potG x := by
  simp only [potG, Real.log_neg_eq_log]
  ring

lemma potG_avg_zero (L : ℝ) : avg (fun u => potG (0-L*u)) = 0 := by
  have h := intervalIntegral.integral_comp_sub_left
    (fun t => potG (0-L*(2*Real.cos t))) Real.pi (a := 0) (b := Real.pi)
  simp only [sub_self, sub_zero] at h
  have he : (fun t => potG (0-L*(2*Real.cos (Real.pi-t)))) =
      (fun t => -potG (0-L*(2*Real.cos t))) := by
    funext t
    rw [Real.cos_pi_sub, ← potG_neg]
    congr 1
    ring
  rw [he, intervalIntegral.integral_neg] at h
  unfold avg
  have hi : (∫ t in 0..Real.pi, potG (0-L*(2*Real.cos t))) = 0 := by linarith
  rw [hi, zero_div]

lemma pot_rem_deriv (L x : ℝ) :
    HasDerivAt (remP L) (avg (fun u => potG (x-L*u)) - x*Real.log L) x := by
  convert! (pot_deriv L x).sub
    (((((hasDerivAt_id x).pow 2).div_const 2).add_const (L^2)).mul_const
      (Real.log L) |>.sub_const (L^2)) using 1 <;> simp only [remP, id_eq]
  ring

section
variable (pot_zero : ∀ (L : ℝ), 0 < L → pot L 0 = L^2 * Real.log L - L^2)
variable (avg_log : ∀ (L x : ℝ), 0 < L →
  IntervalIntegrable (fun t => Real.log (x-L*(2*Real.cos t))) volume 0 Real.pi ∧
  Real.log L ≤ avg (fun u => Real.log (x-L*u)) ∧
  (|x| ≤ 2*L → avg (fun u => Real.log (x-L*u)) = Real.log L))

include avg_log

lemma pot_rem_mono {L : ℝ} (hl : 0 < L) :
    Monotone (fun x => avg (fun u => potG (x-L*u)) - x*Real.log L) := by
  intro a b hab
  have hi := potG_avg_sub L a b hl.le hab
  have hle := intervalIntegral.integral_mono hab (intervalIntegrable_const)
    (pot_log_avg_int L a b hl.le hab) (fun x => (avg_log L x hl).2.1)
  simp only [intervalIntegral.integral_const, smul_eq_mul] at hle
  linarith

lemma potG_avg_band {L : ℝ} (hl : 0 < L) {x : ℝ} (hx : |x| ≤ 2*L) :
    avg (fun u => potG (x-L*u)) = x*Real.log L := by
  have hx' := abs_le.mp hx
  by_cases h0 : 0 ≤ x
  · have hi := potG_avg_sub L 0 x hl.le h0
    rw [potG_avg_zero] at hi
    have he : (∫ y in 0..x, avg (fun u => Real.log (y-L*u))) = x*Real.log L := by
      calc
        _ = ∫ y in 0..x, Real.log L := intervalIntegral.integral_congr (fun y hy =>
          (avg_log L y hl).2.2 (abs_le.mpr (by
            rw [uIcc_of_le h0] at hy
            constructor <;> linarith [hy.1, hy.2])))
        _ = _ := by simp
    linarith
  · have h0' : x ≤ 0 := le_of_not_ge h0
    have hi := potG_avg_sub L x 0 hl.le h0'
    rw [potG_avg_zero] at hi
    have he : (∫ y in x..0, avg (fun u => Real.log (y-L*u))) = -x*Real.log L := by
      calc
        _ = ∫ y in x..0, Real.log L := intervalIntegral.integral_congr (fun y hy =>
          (avg_log L y hl).2.2 (abs_le.mpr (by
            rw [uIcc_of_le h0'] at hy
            constructor <;> linarith [hy.1, hy.2])))
        _ = _ := by simp
    linarith

include pot_zero

theorem pot_rem {L : ℝ} (hl : 0 < L) :
    ConvexOn ℝ Set.univ (remP L) ∧ ∀ x, |x| ≤ 2*L → remP L x = 0 := by
  constructor
  · apply Monotone.convexOn_univ_of_deriv
      (fun x => (pot_rem_deriv L x).differentiableAt)
    have he : deriv (remP L) = fun x => avg (fun u => potG (x-L*u)) - x*Real.log L :=
      funext (fun x => (pot_rem_deriv L x).deriv)
    rw [he]
    exact pot_rem_mono avg_log hl
  · intro x hx
    have hb : ∀ y ∈ uIcc 0 x, |y| ≤ 2*L := by
      intro y hy
      have hsub : uIcc 0 x ⊆ Icc (-(2*L)) (2*L) :=
        Set.uIcc_subset_Icc (by constructor <;> linarith) (abs_le.mp hx)
      exact abs_le.mpr (hsub hy)
    have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := remP L) (f' := fun _ => (0 : ℝ)) (a := 0) (b := x)
      (fun y hy => by
        convert! pot_rem_deriv L y using 1
        rw [potG_avg_band avg_log hl (hb y hy), sub_self]) intervalIntegrable_const
    have hz : remP L 0 = 0 := by
      simp [remP, pot_zero L hl]
    simpa [hz] using hi.symm
end

end

section

/- 支撑区间边缘的余项估计。 -/
open MeasureTheory Set intervalIntegral

lemma edge_barn_cont : Continuous barn := by
  have h : barn = fun x : ℝ => x * (x * Real.log x) / 2 - 3*x^2/4 := by
    funext x
    unfold barn
    ring
  rw [h]
  exact ((continuous_id.mul Real.continuous_mul_log).div_const 2).sub
    ((continuous_const.mul (continuous_id.pow 2)).div_const 4)

lemma edge_barn_scale {L : ℝ} (hL : 0 < L) (z : ℝ) :
    barn (L*z) = L^2 * barn z + (L^2 / 2 * Real.log L) * z^2 := by
  by_cases hz : z = 0
  · simp [hz, barn]
  · unfold barn
    rw [Real.log_mul hL.ne' hz]
    ring

lemma edge_avg_sq (y : ℝ) : avg (fun u => (y-u)^2) = y^2 + 2 := by
  unfold avg
  have he : (fun t : ℝ => (y - 2*Real.cos t)^2) =
      (fun t => (y^2 - (4*y)*Real.cos t) + 4*(Real.cos t)^2) := by
    funext t
    ring
  rw [he, intervalIntegral.integral_add, intervalIntegral.integral_sub]
  · rw [intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_cos, integral_cos_sq]
    simp only [Real.sin_pi, Real.sin_zero, Real.cos_pi, Real.cos_zero, mul_zero,
      sub_zero, zero_add, smul_eq_mul]
    field_simp
    ring
  all_goals exact (by fun_prop : Continuous _).intervalIntegrable _ _

lemma edge_rem_scale {L : ℝ} (hL : 0 < L) (x : ℝ) :
    remP L x = L^2 * remP 1 (x/L) := by
  have he : pot L x = L^2 * pot 1 (x/L) +
      (L^2 / 2 * Real.log L) * ((x/L)^2+2) := by
    have hi : (fun t : ℝ => barn (x-L*(2*Real.cos t))) =
        (fun t => L^2 * barn (x/L-2*Real.cos t) +
          (L^2 / 2 * Real.log L) * (x/L-2*Real.cos t)^2) := by
      funext t
      rw [show x-L*(2*Real.cos t) = L*(x/L-2*Real.cos t) by field_simp]
      exact edge_barn_scale hL _
    unfold pot avg
    rw [hi, intervalIntegral.integral_add]
    · rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      have hs := edge_avg_sq (x/L)
      unfold avg at hs
      simp only [one_mul]
      rw [add_div, mul_div_assoc, mul_div_assoc, hs]
    · exact (continuous_const.mul (edge_barn_cont.comp (by fun_prop))).intervalIntegrable _ _
    · exact (by fun_prop : Continuous _).intervalIntegrable _ _
  unfold remP
  rw [he]
  simp only [Real.log_one, mul_zero, one_pow, zero_sub, sub_neg_eq_add]
  field_simp
  <;> ring

lemma edge_zero_deriv {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (hz : ∀ x, |x| ≤ 2 → f x = 0) {a : ℝ} (ha : a ∈ Icc (-2:ℝ) 2) :
    HasDerivAt f 0 a := by
  have hd : HasDerivWithinAt f 0 (Icc (-2:ℝ) 2) a :=
    (hasDerivWithinAt_const a (Icc (-2:ℝ) 2) (0:ℝ)).congr_of_mem
      (fun x hx => hz x (abs_le.mpr hx)) ha
  have he := hd.deriv_eq_zero (uniqueDiffOn_Icc (by norm_num : (-2:ℝ) < 2) a ha)
  simpa [he] using (hf a).hasDerivAt

lemma edge_local_bound {f : ℝ → ℝ} {a c : ℝ} (hd : HasDerivAt f 0 a)
    (hz : f a = 0) (hc : 0 < c) :
    ∃ δ > 0, ∀ y, |y-a| < δ → |f y| ≤ c * |y-a| := by
  have h := hd.isLittleO.def hc
  simp only [hz, sub_zero, smul_zero, Real.norm_eq_abs] at h
  obtain ⟨δ, hδ, hh⟩ := Metric.mem_nhds_iff.mp h
  refine ⟨δ, hδ, fun y hy => hh ?_⟩
  simpa only [Metric.mem_ball, Real.dist_eq] using hy

section
variable (pot_rem : ∀ {L : ℝ}, 0 < L →
  ConvexOn ℝ Set.univ (remP L) ∧ ∀ x, |x| ≤ 2*L → remP L x = 0)
variable (pot_differentiable : ∀ L : ℝ, Differentiable ℝ (remP L))
include pot_rem pot_differentiable

theorem edge_small (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ x : ℝ, |x| ≤ 2*L+5 → |remP L x| ≤ ε*L := by
  have hz : ∀ x, |x| ≤ 2 → remP 1 x = 0 := by
    simpa only [mul_one] using (pot_rem (L := 1) (by norm_num)).2
  obtain ⟨δp, hp, hbp⟩ := edge_local_bound
    (edge_zero_deriv (pot_differentiable 1) hz (a := 2) (by norm_num))
    (hz 2 (by norm_num)) (show 0 < ε/5 by positivity)
  obtain ⟨δn, hn, hbn⟩ := edge_local_bound
    (edge_zero_deriv (pot_differentiable 1) hz (a := -2) (by norm_num))
    (hz (-2) (by norm_num)) (show 0 < ε/5 by positivity)
  filter_upwards [eventually_ge_atTop (max 1 (max (10/δp) (10/δn)))] with L hL
  have hl : 0 < L := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1) ((le_max_left _ _).trans hL)
  have hLp : 10/δp ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans hL)
  have hLn : 10/δn ≤ L := (le_max_right _ _).trans ((le_max_right _ _).trans hL)
  have hdp : 5/L < δp := (div_lt_iff₀ hl).mpr (by
    have := (div_le_iff₀ hp).mp hLp
    nlinarith)
  have hdn : 5/L < δn := (div_lt_iff₀ hl).mpr (by
    have := (div_le_iff₀ hn).mp hLn
    nlinarith)
  intro x hx
  by_cases hi : |x| ≤ 2*L
  · rw [(pot_rem hl).2 x hi, abs_zero]
    positivity
  have hout : 2*L < |x| := lt_of_not_ge hi
  have hbound : |remP 1 (x/L)| ≤ ε/L := by
    by_cases hx0 : 0 ≤ x
    · have hx' : 2*L < x := by simpa [abs_of_nonneg hx0] using hout
      have hdist : |x/L-2| ≤ 5/L := by
        rw [abs_of_nonneg (by apply sub_nonneg.mpr; exact (le_div_iff₀ hl).mpr (by linarith))]
        apply (le_div_iff₀ hl).mpr
        have hxl : (x/L)*L = x := div_mul_cancel₀ x hl.ne'
        have hxx : x ≤ 2*L+5 := by simpa [abs_of_nonneg hx0] using hx
        nlinarith
      calc
        _ ≤ (ε/5)*|x/L-2| := hbp _ (hdist.trans_lt hdp)
        _ ≤ (ε/5)*(5/L) := mul_le_mul_of_nonneg_left hdist (by positivity)
        _ = ε/L := by ring
    · have hx0' : x < 0 := lt_of_not_ge hx0
      have hx' : x < -2*L := by rw [abs_of_neg hx0'] at hout; linarith
      have hdist : |x/L-(-2)| ≤ 5/L := by
        rw [abs_of_nonpos (by apply sub_nonpos.mpr; exact (div_le_iff₀ hl).mpr (by linarith))]
        apply (le_div_iff₀ hl).mpr
        have hxl : (x/L)*L = x := div_mul_cancel₀ x hl.ne'
        have hxx : -x ≤ 2*L+5 := by simpa [abs_of_neg hx0'] using hx
        nlinarith
      calc
        _ ≤ (ε/5)*|x/L-(-2)| := hbn _ (hdist.trans_lt hdn)
        _ ≤ (ε/5)*(5/L) := mul_le_mul_of_nonneg_left hdist (by positivity)
        _ = ε/L := by ring
  rw [edge_rem_scale hl, abs_mul, abs_of_nonneg (sq_nonneg L)]
  calc
    _ ≤ L^2*(ε/L) := mul_le_mul_of_nonneg_left hbound (sq_nonneg L)
    _ = ε*L := by field_simp
end

end

section

/- 由反正弦分布构造参考路径，并控制斜率和离散曲率。 -/
lemma profile_avg_const (c : ℝ) : avg (fun _ => c) = c := by
  simp [avg, Real.pi_ne_zero]

lemma profile_avg_sub {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    avg (fun u => f u - g u) = avg f - avg g := by
  have hfc : Continuous (fun t : ℝ => f (2 * Real.cos t)) :=
    hf.comp (continuous_const.mul Real.continuous_cos)
  have hgc : Continuous (fun t : ℝ => g (2 * Real.cos t)) :=
    hg.comp (continuous_const.mul Real.continuous_cos)
  unfold avg
  dsimp only
  rw [intervalIntegral.integral_sub (hfc.intervalIntegrable 0 Real.pi)
    (hgc.intervalIntegrable 0 Real.pi), sub_div]

lemma profile_avg_nonneg {f : ℝ → ℝ} (hf : ∀ u, 0 ≤ f u) : 0 ≤ avg f := by
  exact div_nonneg (intervalIntegral.integral_nonneg_of_forall Real.pi_pos.le
    (fun t => hf _)) Real.pi_pos.le

lemma profile_avg_mono {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ u, f u ≤ g u) : avg f ≤ avg g := by
  apply div_le_div_of_nonneg_right _ Real.pi_pos.le
  exact intervalIntegral.integral_mono_on Real.pi_pos.le
    ((hf.comp (continuous_const.mul Real.continuous_cos)).intervalIntegrable 0 Real.pi)
    ((hg.comp (continuous_const.mul Real.continuous_cos)).intervalIntegrable 0 Real.pi)
    (fun t _ => h _)

lemma profile_avg_neg (f : ℝ → ℝ) : avg (fun u => f (-u)) = avg f := by
  unfold avg
  congr 1
  calc
    (∫ t in (0:ℝ)..Real.pi, f (-(2 * Real.cos t))) =
        ∫ t in (0:ℝ)..Real.pi, f (2 * Real.cos (Real.pi - t)) := by
      apply intervalIntegral.integral_congr
      intro t _
      simp only [Real.cos_pi_sub, mul_neg]
    _ = _ := by
      simpa using intervalIntegral.integral_comp_sub_left
        (fun t => f (2 * Real.cos t)) (a := 0) (b := Real.pi) Real.pi

lemma profile_avg_linear (L : ℝ) : avg (fun u => L*u) = 0 := by
  unfold avg
  simp_rw [← mul_assoc]
  rw [intervalIntegral.integral_const_mul, integral_cos]
  simp

lemma profile_avg_affine (L x : ℝ) : avg (fun u => L*u-x) = -x := by
  rw [profile_avg_sub (by fun_prop) continuous_const, profile_avg_linear,
    profile_avg_const, zero_sub]

theorem ref_zero {L : ℝ} (hl : 0 < L) (i : ℤ) (hi : 2*L ≤ |(i:ℝ)|) :
    ref L i = 0 := by
  unfold ref shape avg
  have h : (fun t : ℝ => max (L * (2 * Real.cos t) - |(i:ℝ)|) 0) = fun _ => 0 := by
    funext t
    apply max_eq_right
    nlinarith [Real.cos_le_one t]
  rw [h]
  simp

theorem ref_finite {L : ℝ} (hl : 0 < L) : (Function.support (ref L)).Finite := by
  apply (Set.finite_Icc (-⌈2*L⌉ : ℤ) ⌈2*L⌉).subset
  intro i hi
  have h : |(i:ℝ)| < 2*L := by
    by_contra hn
    exact hi (ref_zero hl i (le_of_not_gt hn))
  have hb := Int.le_ceil (2*L)
  have hh := abs_lt.mp h
  constructor
  · have hleft : (-⌈2*L⌉ : ℤ) ≤ i := by
      apply (Int.cast_le (R := ℝ)).mp
      push_cast
      linarith
    exact hleft
  · exact (Int.cast_le (R := ℝ)).mp (by linarith : (i:ℝ) ≤ (⌈2*L⌉:ℝ))

theorem ref_pos {L : ℝ} (hl : 0 < L) (i : ℤ) : 0 ≤ ref L i := by
  unfold ref shape
  exact profile_avg_nonneg (fun _ => le_max_right _ _)

theorem ref_center {L : ℝ} (hl : 0 < L) : ref L 0 = 2*L/Real.pi := by
  have hc : Continuous (fun t : ℝ => max (L * (2 * Real.cos t)) 0) := by fun_prop
  have h₁ : (∫ t in (0:ℝ)..Real.pi/2, max (L*(2*Real.cos t)) 0) = 2*L := by
    calc
      _ = ∫ t in (0:ℝ)..Real.pi/2, (2*L)*Real.cos t := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [Set.uIcc_of_le (by positivity)] at ht
        dsimp only
        rw [max_eq_left (mul_nonneg hl.le (mul_nonneg (by norm_num)
          (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, ht.1], ht.2⟩)))]
        ring
      _ = _ := by rw [intervalIntegral.integral_const_mul, integral_cos]; simp
  have h₂ : (∫ t in Real.pi/2..Real.pi, max (L*(2*Real.cos t)) 0) = 0 := by
    calc
      _ = ∫ t in Real.pi/2..Real.pi, (0:ℝ) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at ht
        apply max_eq_right
        exact mul_nonpos_of_nonneg_of_nonpos hl.le
          (mul_nonpos_of_nonneg_of_nonpos (by norm_num)
            (Real.cos_nonpos_of_pi_div_two_le_of_le ht.1 (by linarith [ht.2, Real.pi_pos])))
      _ = _ := by simp
  unfold ref shape avg
  simp only [Int.cast_zero, abs_zero, sub_zero]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (a := 0) (b := Real.pi/2))
    (hc.intervalIntegrable (a := Real.pi/2) (b := Real.pi)), h₁, h₂, add_zero]

theorem ref_hinge {L : ℝ} (hl : 0 < L) (i : ℤ) :
    ref L i = avg (fun u => max (L*u - i) 0) - max (-(i:ℝ)) 0 := by
  unfold ref shape
  by_cases hi : 0 ≤ (i:ℝ)
  · rw [abs_of_nonneg hi, max_eq_right (neg_nonpos.mpr hi), sub_zero]
  · have hi' : (i:ℝ) ≤ 0 := le_of_not_ge hi
    rw [abs_of_nonpos hi', max_eq_left (neg_nonneg.mpr hi')]
    calc
      _ = avg (fun u => max (L*(-u) - -(i:ℝ)) 0) :=
        (profile_avg_neg (fun u => max (L*u - -(i:ℝ)) 0)).symm
      _ = avg (fun u => max (L*u - (i:ℝ)) 0 - (L*u - (i:ℝ))) := by
        congr 1
        funext u
        by_cases h : 0 ≤ L*u - (i:ℝ)
        · rw [max_eq_left h, max_eq_right (by nlinarith)]
          ring
        · rw [max_eq_right (le_of_not_ge h), max_eq_left (by nlinarith)]
          ring
      _ = _ := by
        rw [profile_avg_sub (by fun_prop) (by fun_prop), profile_avg_affine]

lemma profile_step (i : ℤ) :
    max (-(i:ℝ)) 0 - max (-((i+1:ℤ):ℝ)) 0 = if i < 0 then 1 else 0 := by
  by_cases hi : i < 0
  · have h₀ : (i:ℝ) ≤ -1 := by exact_mod_cast (show i ≤ -1 by omega)
    simp only [hi, if_true, Int.cast_add, Int.cast_one]
    rw [max_eq_left (by linarith), max_eq_left (by linarith)]
    ring
  · have h₀ : 0 ≤ (i:ℝ) := by exact_mod_cast (show 0 ≤ i by omega)
    simp only [hi, if_false, Int.cast_add, Int.cast_one]
    rw [max_eq_right (by linarith), max_eq_right (by linarith)]
    ring

lemma profile_occ {L : ℝ} (hl : 0 < L) (i : ℤ) :
    occ (ref L) i = avg (fun u => max (L*u-i) 0 - max (L*u-((i+1:ℤ):ℝ)) 0) := by
  rw [profile_avg_sub (by fun_prop) (by fun_prop)]
  unfold occ
  rw [ref_hinge hl, ref_hinge hl]
  have h := profile_step i
  linarith

lemma profile_triangle (x : ℝ) :
    (max (x+1) 0 - max x 0) - (max x 0 - max (x-1) 0) = max (1-|x|) 0 := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx, max_eq_left hx, max_eq_left (by linarith : 0 ≤ x+1)]
    by_cases h : x ≤ 1
    · rw [max_eq_right (by linarith : x-1 ≤ 0), max_eq_left (by linarith : 0 ≤ 1-x)]
      ring
    · rw [max_eq_left (by linarith : 0 ≤ x-1), max_eq_right (by linarith : 1-x ≤ 0)]
      ring
  · rw [abs_of_nonpos hx, max_eq_right hx, max_eq_right (by linarith : x-1 ≤ 0)]
    by_cases h : -1 ≤ x
    · rw [max_eq_left (by linarith : 0 ≤ x+1), max_eq_left (by linarith : 0 ≤ 1- -x)]
      ring
    · rw [max_eq_right (by linarith : x+1 ≤ 0), max_eq_right (by linarith : 1- -x ≤ 0)]
      ring

theorem ref_curv {L : ℝ} (hl : 0 < L) (i : ℤ) :
    curv (ref L) i = avg (fun u => max (1 - |L*u - i|) 0) := by
  unfold curv
  rw [profile_occ hl, profile_occ hl, ← profile_avg_sub (by fun_prop) (by fun_prop)]
  congr 1
  funext u
  simp only [Int.cast_add, Int.cast_sub, Int.cast_one]
  convert profile_triangle (L*u-(i:ℝ)) using 1 <;> ring_nf

lemma profile_slope_bounds (x : ℝ) : max x 0 - max (x-1) 0 ∈ Set.Icc (0:ℝ) 1 := by
  by_cases hx : x ≤ 0
  · rw [max_eq_right hx, max_eq_right (by linarith : x-1 ≤ 0)]
    norm_num
  · rw [max_eq_left (le_of_not_ge hx)]
    by_cases hx' : x ≤ 1
    · rw [max_eq_right (by linarith : x-1 ≤ 0)]
      constructor <;> linarith
    · rw [max_eq_left (by linarith : 0 ≤ x-1)]
      constructor <;> linarith

theorem ref_occ {L : ℝ} (hl : 0 < L) (i : ℤ) : occ (ref L) i ∈ Set.Icc (0:ℝ) 1 := by
  rw [profile_occ hl]
  have hb (u : ℝ) : max (L*u-i) 0 - max (L*u-((i+1:ℤ):ℝ)) 0 ∈ Set.Icc (0:ℝ) 1 := by
    simp only [Int.cast_add, Int.cast_one]
    rw [show L*u-((i:ℝ)+1) = (L*u-(i:ℝ))-1 by ring]
    exact profile_slope_bounds (L*u-(i:ℝ))
  constructor
  · exact profile_avg_nonneg (fun u => (hb u).1)
  · calc
      _ ≤ avg (fun _ => 1) := profile_avg_mono (by fun_prop) continuous_const (fun u => (hb u).2)
      _ = 1 := profile_avg_const 1

theorem ref_dec {L : ℝ} (hl : 0 < L) : Antitone (occ (ref L)) := by
  apply antitone_int_of_succ_le
  intro i
  have h : 0 ≤ curv (ref L) (i+1) := by
    rw [ref_curv hl]
    exact profile_avg_nonneg (fun _ => le_max_right _ _)
  simpa [curv] using (sub_nonneg.mp h)

end

section

/- 对帐篷函数逐点求和，控制参考路径的面积与两侧的面积。 -/
lemma mass_ref_symm (L : ℝ) (i : ℤ) : ref L (-i) = ref L i := by
  simp [ref, shape]

lemma mass_linear_sum (N : ℕ) (x : ℝ) :
    2 * (∑ k ∈ Finset.range N, (x - ((k:ℝ)+1))) =
      2 * N * x - N * (N+1) := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_range_succ]; push_cast; nlinarith

lemma mass_tent_bounds (N : ℕ) (x : ℝ) (hx : x ≤ N+1) :
    (max x 0)^2 ≤ max x 0 + 2 * ∑ k ∈ Finset.range N, max (x - ((k:ℝ)+1)) 0 ∧
    max x 0 + 2 * ∑ k ∈ Finset.range N, max (x - ((k:ℝ)+1)) 0 ≤ (max x 0)^2 + 1/4 := by
  induction N with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, mul_zero, add_zero, Nat.cast_zero,
      zero_add] at *
    by_cases h : x ≤ 0
    · simp [max_eq_right h]
    · rw [max_eq_left (le_of_not_ge h)]
      constructor <;> nlinarith [sq_nonneg (x-1/2)]
  | succ N ih =>
    by_cases h : x ≤ (N:ℝ)+1
    · have hz : max (x - ((N:ℝ)+1)) 0 = 0 := max_eq_right (by linarith)
      simpa [Finset.sum_range_succ, hz] using ih h
    · have hx0 : 0 ≤ x := by have := Nat.cast_nonneg (α := ℝ) N; linarith
      have he : (∑ k ∈ Finset.range (N+1), max (x - ((k:ℝ)+1)) 0) =
          ∑ k ∈ Finset.range (N+1), (x - ((k:ℝ)+1)) := by
        apply Finset.sum_congr rfl
        intro k hk
        apply max_eq_left
        have hk' : (k:ℝ)+1 ≤ (N:ℝ)+1 := by
          have : (k:ℝ) ≤ N := by exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hk)
          linarith
        linarith
      rw [he, max_eq_left hx0]
      have heq := mass_linear_sum (N+1) x
      push_cast at hx heq
      have hprod : 0 ≤ (x - (N+1)) * ((N+1)+1-x) := mul_nonneg (by linarith) (by linarith)
      constructor <;> nlinarith [sq_nonneg (x - (N+1) - 1/2)]

lemma mass_pos_cos_sq {L : ℝ} (hl : 0 < L) :
    avg (fun u => (max (L*u) 0)^2) = L^2 := by
  have hc : Continuous (fun t : ℝ => (max (L*(2*Real.cos t)) 0)^2) := by fun_prop
  have hleft : (∫ t in (0:ℝ)..Real.pi/2, (max (L*(2*Real.cos t)) 0)^2) =
      L^2 * Real.pi := by
    calc
      _ = ∫ t in (0:ℝ)..Real.pi/2, (4*L^2) * Real.cos t ^ 2 := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [Set.uIcc_of_le (by positivity : (0:ℝ) ≤ Real.pi/2)] at ht
        have hcos : 0 ≤ Real.cos t := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, ht.1], ht.2⟩
        dsimp only
        rw [max_eq_left (by positivity)]
        ring
      _ = _ := by rw [intervalIntegral.integral_const_mul, integral_cos_sq]; simp; ring
  have hright : (∫ t in Real.pi/2..Real.pi, (max (L*(2*Real.cos t)) 0)^2) = 0 := by
    calc
      _ = ∫ t in Real.pi/2..Real.pi, (0:ℝ) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [Set.uIcc_of_le (by linarith [Real.pi_pos] : Real.pi/2 ≤ Real.pi)] at ht
        have hcos := Real.cos_nonpos_of_pi_div_two_le_of_le ht.1 (by linarith [Real.pi_pos, ht.2] : t ≤ Real.pi + Real.pi/2)
        dsimp only
        rw [max_eq_right (mul_nonpos_of_nonneg_of_nonpos hl.le (by linarith)), zero_pow (by norm_num : (2:ℕ) ≠ 0)]
      _ = _ := by simp
  unfold avg
  dsimp only
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _), hleft, hright]
  field_simp
  ring

lemma mass_avg_add {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    avg (fun u => f u + g u) = avg f + avg g := by
  have hf' : IntervalIntegrable (fun t : ℝ => f (2 * Real.cos t)) MeasureTheory.volume 0 Real.pi :=
    (hf.comp (by fun_prop)).intervalIntegrable _ _
  have hg' : IntervalIntegrable (fun t : ℝ => g (2 * Real.cos t)) MeasureTheory.volume 0 Real.pi :=
    (hg.comp (by fun_prop)).intervalIntegrable _ _
  unfold avg
  dsimp only
  rw [intervalIntegral.integral_add hf' hg']
  ring

lemma mass_avg_mul (c : ℝ) (f : ℝ → ℝ) :
    avg (fun u => c * f u) = c * avg f := by
  unfold avg
  dsimp only
  rw [intervalIntegral.integral_const_mul]
  ring

lemma mass_avg_sum {N : ℕ} {f : ℕ → ℝ → ℝ} (hf : ∀ k, Continuous (f k)) :
    avg (fun u => ∑ k ∈ Finset.range N, f k u) = ∑ k ∈ Finset.range N, avg (f k) := by
  have hf' : ∀ k ∈ Finset.range N,
      IntervalIntegrable (fun t : ℝ => f k (2 * Real.cos t)) MeasureTheory.volume 0 Real.pi := by
    intro k hk
    exact ((hf k).comp (by fun_prop)).intervalIntegrable _ _
  unfold avg
  dsimp only
  rw [intervalIntegral.integral_finsetSum hf', Finset.sum_div]

lemma mass_avg_const (c : ℝ) : avg (fun _ => c) = c := by
  simp [avg, Real.pi_ne_zero]

lemma mass_avg_mono {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ u : ℝ, u ≤ 2 → f u ≤ g u) : avg f ≤ avg g := by
  unfold avg
  apply div_le_div_of_nonneg_right _ Real.pi_pos.le
  apply intervalIntegral.integral_mono_on Real.pi_pos.le
    ((hf.comp (show Continuous (fun t : ℝ => 2 * Real.cos t) by fun_prop)).intervalIntegrable _ _)
    ((hg.comp (show Continuous (fun t : ℝ => 2 * Real.cos t) by fun_prop)).intervalIntegrable _ _)
  intro t ht
  exact h _ (by nlinarith [Real.cos_le_one t])

section
variable (ref_finite : ∀ {L : ℝ}, 0 < L → (Function.support (ref L)).Finite)
variable (ref_zero : ∀ {L : ℝ}, 0 < L → ∀ i : ℤ, 2*L ≤ |(i:ℝ)| → ref L i = 0)
variable (ref_center : ∀ {L : ℝ}, 0 < L → ref L 0 = 2*L/Real.pi)

include ref_finite in
lemma mass_rays {L : ℝ} (hl : 0 < L) :
    mass (ref L) = ref L 0 + 2 * (∑ᶠ i : ℕ, ref L ((i:ℤ)+1)) ∧
    (∑ᶠ i : ℕ, ref L i) = ref L 0 + (∑ᶠ i : ℕ, ref L ((i:ℤ)+1)) := by
  have hf := ref_finite hl
  have hp : (Function.support (fun i : ℕ => ref L (i:ℤ))).Finite :=
    hf.preimage Nat.cast_injective.injOn
  have hq : (Function.support (fun i : ℕ => ref L ((i:ℤ)+1))).Finite :=
    hf.preimage (show Function.Injective (fun i : ℕ => (i:ℤ)+1) from
      fun a b h => Nat.cast_injective (add_right_cancel h)).injOn
  have hsp : Summable (fun i : ℕ => ref L (i:ℤ)) := summable_of_hasFiniteSupport hp
  have hsq : Summable (fun i : ℕ => ref L ((i:ℤ)+1)) := summable_of_hasFiniteSupport hq
  have hn : (fun i : ℕ => ref L (-((i:ℤ)+1))) = (fun i : ℕ => ref L ((i:ℤ)+1)) :=
    funext (fun i => mass_ref_symm L _)
  have hm := tsum_of_nat_of_neg_add_one hsp (hn.symm ▸ hsq)
  have ht := hsp.tsum_eq_zero_add
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero] at ht
  rw [hn] at hm
  rw [tsum_eq_finsum hp, tsum_eq_finsum hq] at ht
  rw [tsum_eq_finsum hf, tsum_eq_finsum hp, tsum_eq_finsum hq] at hm
  exact ⟨by unfold mass; linarith, ht⟩

include ref_finite ref_zero in
lemma mass_range {L : ℝ} (hl : 0 < L) {N : ℕ} (hN : 2*L ≤ N) :
    mass (ref L) = ref L 0 + 2 * ∑ k ∈ Finset.range N, ref L ((k:ℤ)+1) := by
  rw [(mass_rays ref_finite hl).1]
  congr 1
  congr 1
  apply finsum_eq_sum_of_support_subset _
  intro k hk
  by_contra hn
  have hkN : N ≤ k := Nat.le_of_not_gt (by simpa using hn)
  have hz := ref_zero hl ((k:ℤ)+1) (by
    simp only [Int.cast_add, Int.cast_natCast, Int.cast_one, abs_of_nonneg (by positivity : 0 ≤ (k:ℝ)+1)]
    have : (N:ℝ) ≤ k := by exact_mod_cast hkN
    linarith)
  exact hk hz

include ref_finite ref_zero in
lemma mass_avg_tent {L : ℝ} (hl : 0 < L) {N : ℕ} (hN : 2*L ≤ N) :
    mass (ref L) = avg (fun u => max (L*u) 0 +
      2 * ∑ k ∈ Finset.range N, max (L*u - ((k:ℝ)+1)) 0) := by
  rw [mass_avg_add (by fun_prop) (by fun_prop), mass_avg_mul,
    mass_avg_sum (by intro k; fun_prop), mass_range ref_finite ref_zero hl hN]
  congr 1
  · simp [ref, shape]
  · congr 1
    apply Finset.sum_congr rfl
    intro k hk
    simp [ref, shape, abs_of_nonneg (by positivity : 0 ≤ (k:ℝ)+1)]

include ref_finite ref_zero in
lemma mass_ref_sharp {L : ℝ} (hl : 0 < L) :
    L^2 ≤ mass (ref L) ∧ mass (ref L) ≤ L^2 + 1/4 := by
  obtain ⟨N, hN⟩ := exists_nat_ge (2*L)
  rw [mass_avg_tent ref_finite ref_zero hl hN, ← mass_pos_cos_sq hl]
  constructor
  · apply mass_avg_mono (by fun_prop) (by fun_prop)
    intro u hu
    exact (mass_tent_bounds N (L*u) (by nlinarith)).1
  · calc
      _ ≤ avg (fun u => (max (L*u) 0)^2 + 1/4) := by
        apply mass_avg_mono (by fun_prop) (by fun_prop)
        intro u hu
        exact (mass_tent_bounds N (L*u) (by nlinarith)).2
      _ = _ := by rw [mass_avg_add (by fun_prop) (by fun_prop), mass_avg_const]

include ref_finite ref_zero in
theorem ref_mass {L : ℝ} (hl : 0 < L) : L^2 ≤ mass (ref L) ∧ mass (ref L) ≤ L^2 + 1 := by
  have h := mass_ref_sharp ref_finite ref_zero hl
  exact ⟨h.1, by linarith [h.2]⟩

include ref_finite ref_zero ref_center in
theorem ref_ray {L : ℝ} (hl : 2 ≤ L) (n : ℕ) (hn : 2 * (n:ℝ) ≤ L^2)
    (hm : L^2 ≤ 2 * (n:ℝ)+1) :
    (∑ᶠ i : ℕ, ref L ((i:ℤ)+1)) ≤ n ∧ (n:ℝ) ≤ ∑ᶠ i : ℕ, ref L i := by
  have hl0 : 0 < L := by linarith
  have hmass := mass_ref_sharp ref_finite ref_zero hl0
  have hrays := mass_rays ref_finite hl0
  have hc : (5:ℝ)/4 ≤ ref L 0 := by
    rw [ref_center hl0, le_div_iff₀ Real.pi_pos]
    nlinarith [Real.pi_lt_d2]
  constructor <;> linarith [hmass.1, hmass.2, hrays.1, hrays.2]

end

end

section

/- 插值核与连续核的一阶差分误差，对每个锚点求和只损失对数项。 -/
set_option maxHeartbeats 800000 in
lemma field_barn_continuous : Continuous barn := by
  have h : Continuous (fun x : ℝ => x * (x * Real.log x) / 2 - 3*x^2/4) :=
    ((continuous_id.mul Real.continuous_mul_log).div_const 2).sub
      (((continuous_const.mul (continuous_id.pow 2))).div_const 4)
  convert h using 1
  funext x
  dsimp [barn]
  ring

set_option maxHeartbeats 800000 in
lemma field_avg_bound {f : ℝ → ℝ} {B : ℝ}
    (h : ∀ u ∈ Set.Icc (-2 : ℝ) 2, |f u| ≤ B) : |avg f| ≤ B := by
  have hi : |∫ t in (0:ℝ)..Real.pi, f (2 * Real.cos t)| ≤ B * Real.pi := by
    simpa only [Real.norm_eq_abs, sub_zero, abs_of_pos Real.pi_pos] using
      (intervalIntegral.norm_integral_le_of_norm_le_const
        (a := (0:ℝ)) (b := Real.pi) (f := fun t => f (2 * Real.cos t))
        (fun t _ => by
          rw [Real.norm_eq_abs]
          exact h _ ⟨by nlinarith [Real.neg_one_le_cos t],
            by nlinarith [Real.cos_le_one t]⟩))
  rw [avg, abs_div, abs_of_pos Real.pi_pos]
  exact (div_le_iff₀ Real.pi_pos).2 hi

set_option maxHeartbeats 800000 in
lemma field_avg_congr {f g : ℝ → ℝ}
    (h : ∀ u ∈ Set.Icc (-2 : ℝ) 2, f u = g u) : avg f = avg g := by
  unfold avg
  congr 1
  apply intervalIntegral.integral_congr
  intro t ht
  exact h _ ⟨by nlinarith [Real.neg_one_le_cos t],
    by nlinarith [Real.cos_le_one t]⟩

set_option maxHeartbeats 800000 in
lemma field_avg_sum {α : Type*} (s : Finset α) (f : α → ℝ → ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) :
    avg (fun u => ∑ i ∈ s, f i u) = ∑ i ∈ s, avg (f i) := by
  unfold avg
  rw [intervalIntegral.integral_finsetSum]
  · exact Finset.sum_div _ _ _
  · intro i hi
    exact ((hf i hi).comp (continuous_const.mul Real.continuous_cos)).intervalIntegrable _ _

set_option maxHeartbeats 800000 in
lemma field_avg_sub {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    avg (fun u => f u - g u) = avg f - avg g := by
  have hf' : IntervalIntegrable (fun t => f (2 * Real.cos t)) MeasureTheory.volume 0 Real.pi :=
    (hf.comp (continuous_const.mul Real.continuous_cos)).intervalIntegrable _ _
  have hg' : IntervalIntegrable (fun t => g (2 * Real.cos t)) MeasureTheory.volume 0 Real.pi :=
    (hg.comp (continuous_const.mul Real.continuous_cos)).intervalIntegrable _ _
  unfold avg
  rw [intervalIntegral.integral_sub hf' hg', sub_div]

set_option maxHeartbeats 800000 in
lemma field_avg_mul (c : ℝ) (f : ℝ → ℝ) :
    avg (fun u => c * f u) = c * avg f := by
  simp only [avg, intervalIntegral.integral_const_mul]
  ring

set_option maxHeartbeats 800000 in
lemma field_barn_bound : ∃ B : ℝ, 0 < B ∧ ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
    |(1-t) * kap 0 + t * kap (-1) - barn (-t)| ≤ B := by
  obtain ⟨M, hM⟩ := (isCompact_Icc : IsCompact (Set.Icc (-1:ℝ) 0)).exists_bound_of_continuousOn
    field_barn_continuous.continuousOn
  refine ⟨|kap 0| + |kap (-1)| + |M| + 1, by positivity, ?_⟩
  intro t ht ht'
  have hb : |barn (-t)| ≤ |M| := (hM _ ⟨by linarith, by linarith⟩).trans (le_abs_self M)
  calc
    _ ≤ |(1-t) * kap 0| + |t * kap (-1)| + |barn (-t)| :=
      (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ |kap 0| + |kap (-1)| + |M| := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1-t), abs_of_nonneg ht]
      nlinarith [abs_nonneg (kap 0), abs_nonneg (kap (-1))]
    _ ≤ _ := by linarith

set_option maxHeartbeats 800000 in
lemma field_step_diff (f i : ℤ) :
    (if i-1 < f then (1:ℝ) else 0) - (if i < f then (1:ℝ) else 0) =
      if i = f then 1 else 0 := by
  split_ifs <;> norm_num <;> omega

set_option maxHeartbeats 800000 in
lemma field_finite_shift {g : ℤ → ℝ} (hg : g.HasFiniteSupport) (a : ℤ) :
    (fun i => g (i-a)).HasFiniteSupport :=
  Function.HasFiniteSupport.comp_of_injective (g := fun i : ℤ => i-a)
    (by intro i j h; dsimp at h; omega) hg

set_option maxHeartbeats 800000 in
lemma field_parts {g : ℤ → ℝ} (hg : g.HasFiniteSupport) (e : ℤ → ℝ) :
    (∑ᶠ i, (g (i-1) - g i) * e i) = ∑ᶠ i, g i * (e (i+1) - e i) := by
  have h₁ : (fun i => g (i-1) * e i).HasFiniteSupport := (field_finite_shift hg 1).mul_left e
  have h₂ : (fun i => g i * e i).HasFiniteSupport := hg.mul_left e
  have h₃ : (fun i => g i * e (i+1)).HasFiniteSupport := hg.mul_left (fun i => e (i+1))
  simp_rw [sub_mul, mul_sub]
  rw [finsum_sub_distrib h₁ h₂, finsum_sub_distrib h₃ h₂]
  congr 1
  apply finsum_eq_of_bijective (fun i : ℤ => i-1)
    ⟨by intro i j h; dsimp at h; omega,
      by intro j; exact ⟨j+1, by dsimp; omega⟩⟩
  intro i
  simp

set_option maxHeartbeats 800000 in
lemma field_parts_anchor {v : ℤ → ℝ} (f : ℤ)
    (hg : (fun i => occ v i - if i < f then (1:ℝ) else 0).HasFiniteSupport)
    (e : ℤ → ℝ) :
    (∑ᶠ i, curv v i * e i) = e f +
      ∑ᶠ i, (occ v i - if i < f then (1:ℝ) else 0) * (e (i+1) - e i) := by
  let g : ℤ → ℝ := fun i => occ v i - if i < f then 1 else 0
  have hg' : g.HasFiniteSupport := hg
  have hpoint (i : ℤ) : curv v i * e i =
      (g (i-1) - g i) * e i + if i = f then e f else 0 := by
    have hs := field_step_diff f i
    dsimp [g, curv]
    split_ifs at hs ⊢ <;> simp_all <;> ring
  simp_rw [hpoint]
  have h₁ : (fun i => (g (i-1)-g i)*e i).HasFiniteSupport :=
    ((field_finite_shift hg' 1).sub hg').mul_left e
  have h₂ : (fun i : ℤ => if i = f then e f else 0).HasFiniteSupport := by
    apply (Set.finite_singleton f).subset
    intro i hi
    by_contra h
    simp only [Set.mem_singleton_iff] at h
    exact hi (by simp [h])
  rw [finsum_add_distrib h₁ h₂]
  rw [field_parts hg', finsum_eq_single (fun i : ℤ => if i = f then e f else 0) f
    (by intro i hi; simp [hi])]
  simp only [ite_true, eq_self]
  exact add_comm _ _

set_option maxHeartbeats 800000 in
lemma field_occ_coeff {v : ℤ → ℝ} (hv : ∀ i, occ v i ∈ Set.Icc (0:ℝ) 1)
    (f i : ℤ) : |occ v i - if i < f then (1:ℝ) else 0| ≤ 1 := by
  have h := hv i
  rw [abs_le]
  split_ifs <;> constructor <;> linarith [h.1, h.2]

set_option maxHeartbeats 800000 in
lemma field_curv_support {v : ℤ → ℝ} {R : ℝ} {n : ℕ}
    (hR : 0 ≤ R) (hv : Width v R) (hn : R+1 ≤ (n:ℝ)) :
    Function.support (curv v) ⊆ (Finset.Icc (-(n:ℤ)) n : Set ℤ) := by
  intro i hi
  by_contra hout
  have hout' : i < -(n:ℤ) ∨ (n:ℤ) < i := by
    simpa only [Finset.mem_coe, Finset.mem_Icc, not_and_or, not_le] using hout
  have hh : (n:ℝ) < |(i:ℝ)| := by
    rcases hout' with h | h
    · have h' : (i:ℝ) < -(n:ℝ) := by exact_mod_cast h
      rw [abs_of_neg (by linarith)]
      linarith
    · have h' : (n:ℝ) < (i:ℝ) := by exact_mod_cast h
      exact h'.trans_le (le_abs_self _)
  have hi0 : i ≠ 0 := by intro h; subst i; norm_num at hh; linarith
  have hz (j : ℤ) (hj : |((i-j:ℤ):ℝ)| ≤ 1) : v j = 0 := by
    apply hv
    have ht := abs_add_le ((i:ℝ)-(j:ℝ)) (j:ℝ)
    push_cast at hj
    simp only [sub_add_cancel] at ht
    linarith
  have h0 := hz i (by simp)
  have hm := hz (i-1) (by norm_num)
  have hp := hz (i+1) (by norm_num)
  apply hi
  simp only [curv, occ, hm, h0, hp, sub_add_cancel, sub_self, zero_add]
  split_ifs <;> norm_num <;> omega

set_option maxHeartbeats 800000 in
lemma field_coeff_support {v : ℤ → ℝ} {R : ℝ} {n : ℕ} (f : ℤ)
    (hv : Width v R) (hn : R+1 ≤ (n:ℝ)) (hf : |(f:ℝ)| ≤ n) :
    Function.support (fun i => occ v i - if i < f then (1:ℝ) else 0) ⊆
      (Finset.Icc (-(n:ℤ)) n : Set ℤ) := by
  intro i hi
  by_contra hout
  have hout' : i < -(n:ℤ) ∨ (n:ℤ) < i := by
    simpa only [Finset.mem_coe, Finset.mem_Icc, not_and_or, not_le] using hout
  obtain ⟨hfl, hfr⟩ := abs_le.mp hf
  rcases hout' with h | h
  · have h' : (i:ℝ) < -(n:ℝ) := by exact_mod_cast h
    have hi0 : i < 0 := by exact_mod_cast (show (i:ℝ) < 0 by linarith [Nat.cast_nonneg (α:=ℝ) n])
    have hif : i < f := by exact_mod_cast (show (i:ℝ) < f by linarith)
    have hvi : v i = 0 := hv i (by rw [abs_of_neg (by linarith)]; linarith)
    have hvi' : v (i+1) = 0 := hv (i+1) (by
      push_cast
      have := neg_le_abs ((i:ℝ)+1)
      linarith)
    exact hi (by simp [occ, hvi, hvi', hi0, hif])
  · have h' : (n:ℝ) < (i:ℝ) := by exact_mod_cast h
    have hi0 : ¬i < 0 := by omega
    have hif : ¬i < f := by exact_mod_cast (show ¬(i:ℝ) < f by linarith)
    have hvi : v i = 0 := hv i (by linarith [le_abs_self (i:ℝ)])
    have hvi' : v (i+1) = 0 := hv (i+1) (by
      push_cast
      linarith [le_abs_self ((i:ℝ)+1)])
    exact hi (by simp [occ, hvi, hvi', hi0, hif])

set_option maxHeartbeats 800000 in
lemma field_harmonic_bound (s : Finset ℤ) (f : ℤ) (n : ℕ)
    (hn : ∀ i ∈ s, |((i-f:ℤ):ℝ)| ≤ n) :
    (∑ i ∈ s, 1 / (1 + |((i-f:ℤ):ℝ)|)) ≤ 2 * (harmonic (n+1) : ℝ) := by
  classical
  let a : Finset ℤ := (Finset.range (n+1)).image (fun k : ℕ => f + k)
  let b : Finset ℤ := (Finset.range (n+1)).image (fun k : ℕ => f - k)
  let w : ℤ → ℝ := fun i => 1 / (1 + |((i-f:ℤ):ℝ)|)
  have hs : s ⊆ a ∪ b := by
    intro i hi
    have hk : (i-f).natAbs ≤ n := by
      exact_mod_cast (show ((i-f).natAbs:ℝ) ≤ n by simpa using hn i hi)
    have hr : (i-f).natAbs ∈ Finset.range (n+1) := Finset.mem_range.mpr (by omega)
    rcases le_total 0 (i-f) with h | h
    · apply Finset.mem_union_left
      apply Finset.mem_image.mpr
      refine ⟨(i-f).natAbs, hr, ?_⟩
      rw [Int.natCast_natAbs, abs_of_nonneg h]
      omega
    · apply Finset.mem_union_right
      apply Finset.mem_image.mpr
      refine ⟨(i-f).natAbs, hr, ?_⟩
      rw [Int.natCast_natAbs, abs_of_nonpos h]
      omega
  have ha : ∑ i ∈ a, w i = (harmonic (n+1) : ℝ) := by
    dsimp [a]
    rw [Finset.sum_image (by intro i hi j hj h; dsimp at h; omega)]
    simp [w, harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast,
      abs_of_nonneg, add_comm, one_div]
  have hb : ∑ i ∈ b, w i = (harmonic (n+1) : ℝ) := by
    dsimp [b]
    rw [Finset.sum_image (by intro i hi j hj h; dsimp at h; omega)]
    simp [w, harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast,
      abs_of_nonneg, add_comm, one_div]
  calc
    _ ≤ ∑ i ∈ a ∪ b, w i := Finset.sum_le_sum_of_subset_of_nonneg hs (by intros; dsimp [w]; positivity)
    _ ≤ (∑ i ∈ a, w i) + ∑ i ∈ b, w i := by
      have he := Finset.sum_union_inter (s₁ := a) (s₂ := b) (f := w)
      have hp : 0 ≤ ∑ i ∈ a ∩ b, w i := Finset.sum_nonneg (by intros; dsimp [w]; positivity)
      linarith
    _ = _ := by rw [ha, hb]; ring

set_option maxHeartbeats 800000 in
lemma field_weighted_bound {v : ℤ → ℝ} {R : ℝ} {n : ℕ} {f : ℤ}
    (hv : Width v R) (hn : R+1 ≤ (n:ℝ)) (hf : |(f:ℝ)| ≤ n)
    (ho : ∀ i, occ v i ∈ Set.Icc (0:ℝ) 1)
    (e : ℤ → ℝ) {B C : ℝ} (hC : 0 ≤ C) (hB : |e f| ≤ B)
    (he : ∀ i : ℤ, |e (i+1)-e i| ≤ C / (1+|((i-f:ℤ):ℝ)|)) :
    |∑ᶠ i, curv v i * e i| ≤ B + 2*C*(harmonic (2*n+1) : ℝ) := by
  classical
  let g : ℤ → ℝ := fun i => occ v i - if i < f then 1 else 0
  let S := Finset.Icc (-(n:ℤ)) n
  have hs : Function.support g ⊆ (S : Set ℤ) := field_coeff_support f hv hn hf
  have hg : g.HasFiniteSupport := S.finite_toSet.subset hs
  rw [field_parts_anchor f hg e]
  have hd : Function.support (fun i => g i * (e (i+1)-e i)) ⊆ (S : Set ℤ) := by
    intro i hi
    apply hs
    intro h
    exact hi (by simp [h])
  rw [finsum_eq_sum_of_support_subset _ hd]
  calc
    _ ≤ |e f| + |∑ i ∈ S, g i * (e (i+1)-e i)| := abs_add_le _ _
    _ ≤ B + ∑ i ∈ S, |g i * (e (i+1)-e i)| :=
      add_le_add hB (Finset.abs_sum_le_sum_abs _ _)
    _ ≤ B + ∑ i ∈ S, C / (1+|((i-f:ℤ):ℝ)|) := by
      gcongr with i hi
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_right (field_occ_coeff ho f i) (abs_nonneg _)).trans
        (by simpa using he i)
    _ = B + C * ∑ i ∈ S, 1 / (1+|((i-f:ℤ):ℝ)|) := by
      simp only [div_eq_mul_inv, one_mul, Finset.mul_sum]
    _ ≤ B + C * (2 * (harmonic (2*n+1) : ℝ)) := by
      gcongr
      apply field_harmonic_bound
      intro i hi
      have hi' := Finset.mem_Icc.mp hi
      have hil : -(n:ℝ) ≤ (i:ℝ) := by exact_mod_cast hi'.1
      have hir : (i:ℝ) ≤ n := by exact_mod_cast hi'.2
      obtain ⟨hfl,hfr⟩ := abs_le.mp hf
      push_cast
      rw [abs_le]
      constructor <;> linarith
    _ = _ := by ring

def field_interp (x : ℝ) (i : ℤ) : ℝ :=
  (1-Int.fract x) * kap (i-⌊x⌋) + Int.fract x * kap (i-⌊x⌋-1)

set_option maxHeartbeats 800000 in
lemma field_interp_diff {C : ℝ}
    (hk : ∀ (z : ℤ) (t : ℝ), 0 ≤ t → t ≤ 1 →
      |(1-t)*(kap (z+1)-kap z)+t*(kap z-kap (z-1)) -
        (barn (z+1-t) - barn (z-t))| ≤ C / (1 + |(z:ℝ)|))
    (x : ℝ) (i : ℤ) :
    |(field_interp x (i+1)-barn ((i+1:ℤ)-x)) -
      (field_interp x i-barn ((i:ℝ)-x))| ≤ C/(1+|((i-⌊x⌋:ℤ):ℝ)|) := by
  have h := hk (i-⌊x⌋) (Int.fract x) (Int.fract_nonneg x) (Int.fract_lt_one x).le
  have h₁ : (i+1:ℤ)-⌊x⌋ = (i-⌊x⌋)+1 := by omega
  have h₂ : (i+1:ℤ)-⌊x⌋-1 = i-⌊x⌋ := by omega
  have h₃ : ((i-⌊x⌋:ℤ):ℝ)+1-Int.fract x = ((i+1:ℤ):ℝ)-x := by
    push_cast
    rw [Int.fract]
    ring
  have h₄ : ((i-⌊x⌋:ℤ):ℝ)-Int.fract x = (i:ℝ)-x := by
    push_cast
    rw [Int.fract]
    ring
  rw [h₃,h₄] at h
  convert h using 1
  congr 1
  dsimp [field_interp]
  rw [h₂,h₁]
  ring

set_option maxHeartbeats 800000 in
lemma field_interp_anchor (x : ℝ) :
    field_interp x ⌊x⌋ - barn ((⌊x⌋:ℝ)-x) =
      (1-Int.fract x)*kap 0 + Int.fract x*kap (-1) - barn (-Int.fract x) := by
  have h : (⌊x⌋:ℝ)-x = -Int.fract x := by rw [Int.fract]; ring
  simp only [field_interp, sub_self, zero_sub]
  rw [h]

set_option maxHeartbeats 800000 in
lemma field_tent (x : ℝ) (j : ℤ) :
    max (1-|x-j|) 0 =
      if j = ⌊x⌋ then 1-Int.fract x else if j = ⌊x⌋+1 then Int.fract x else 0 := by
  have hl := Int.floor_le x
  have hr := Int.lt_floor_add_one x
  by_cases h₁ : j = ⌊x⌋
  · subst j
    simp only [ite_true, eq_self]
    rw [abs_of_nonneg (by linarith)]
    simp only [Int.fract]
    rw [max_eq_left (by linarith)]
  · by_cases h₂ : j = ⌊x⌋+1
    · subst j
      simp only [if_neg h₁, ite_true, eq_self, Int.cast_add, Int.cast_one]
      rw [abs_of_nonpos (by linarith)]
      simp only [Int.fract]
      rw [max_eq_left (by linarith)]
      ring
    · simp only [if_neg h₁, if_neg h₂]
      apply max_eq_right
      rcases lt_or_gt_of_ne h₁ with hj | hj
      · have hj' : (j:ℝ)+1 ≤ ⌊x⌋ := by exact_mod_cast (show j+1 ≤ ⌊x⌋ by omega)
        have ha := le_abs_self (x-(j:ℝ))
        linarith
      · have hj' : (⌊x⌋:ℝ)+2 ≤ j := by exact_mod_cast (show ⌊x⌋+2 ≤ j by omega)
        have ha := neg_le_abs (x-(j:ℝ))
        linarith

set_option maxHeartbeats 800000 in
lemma field_tent_sum (S : Finset ℤ) (x : ℝ) (i : ℤ)
    (h₁ : ⌊x⌋ ∈ S) (h₂ : ⌊x⌋+1 ∈ S) :
    (∑ j ∈ S, max (1-|x-j|) 0 * kap (i-j)) = field_interp x i := by
  classical
  simp_rw [field_tent]
  have he (j : ℤ) :
      (if j = ⌊x⌋ then 1-Int.fract x else if j = ⌊x⌋+1 then Int.fract x else 0) * kap (i-j) =
      (if j = ⌊x⌋ then (1-Int.fract x)*kap (i-⌊x⌋) else 0) +
      (if j = ⌊x⌋+1 then Int.fract x*kap (i-(⌊x⌋+1)) else 0) := by
    split_ifs <;> simp_all
  simp_rw [he]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', h₁, h₂, if_true, field_interp]
  congr 2
  congr 1
  omega

set_option maxHeartbeats 800000 in
lemma field_avg_mul_right (c : ℝ) (f : ℝ → ℝ) :
    avg (fun u => f u * c) = avg f * c := by
  simpa only [mul_comm] using field_avg_mul c f

set_option maxHeartbeats 800000 in
lemma field_tent_continuous (L : ℝ) (j : ℤ) :
    Continuous (fun u : ℝ => max (1-|L*u-j|) 0) := by fun_prop

set_option maxHeartbeats 800000 in
lemma field_pot_continuous (L : ℝ) (i : ℤ) :
    Continuous (fun u : ℝ => barn ((i:ℝ)-L*u)) :=
  field_barn_continuous.comp (by fun_prop)

section
variable
  (ref_zero : ∀ {L : ℝ}, 0 < L → ∀ i : ℤ, 2*L ≤ |(i:ℝ)| → ref L i = 0)
  (ref_curv : ∀ {L : ℝ}, 0 < L → ∀ i : ℤ,
    curv (ref L) i = avg (fun u => max (1-|L*u-i|) 0))
include ref_zero ref_curv

set_option maxHeartbeats 800000 in
lemma field_integral (L : ℝ) (hL : 0 < L) (n : ℕ)
    (hn : 2*L+1 ≤ (n:ℝ)) (i : ℤ) :
    field L i = avg (fun u => ∑ j ∈ Finset.Icc (-(n:ℤ)) n,
      max (1-|L*u-j|) 0 * kap (i-j)) := by
  classical
  have hs := field_curv_support (by positivity : 0 ≤ 2*L) (ref_zero hL) hn
  have hs' : Function.support (fun j => curv (ref L) j * kap (i-j)) ⊆
      (Finset.Icc (-(n:ℤ)) n : Set ℤ) := by
    intro j hj
    apply hs
    intro hz
    exact hj (by simp [hz])
  rw [field, finsum_eq_sum_of_support_subset _ hs', field_avg_sum]
  · apply Finset.sum_congr rfl
    intro j hj
    rw [ref_curv hL, field_avg_mul_right]
  · intro j hj
    exact (field_tent_continuous L j).mul continuous_const

set_option maxHeartbeats 800000 in
lemma field_close_finite {C B L R : ℝ} {n : ℕ}
    (hL : 0 < L) (hR : 0 ≤ R) (hn : R+1 ≤ (n:ℝ)) (hnL : 2*L+2 ≤ (n:ℝ))
    (hC : 0 ≤ C)
    (hk : ∀ (z : ℤ) (t : ℝ), 0 ≤ t → t ≤ 1 →
      |(1-t)*(kap (z+1)-kap z)+t*(kap z-kap (z-1)) -
        (barn (z+1-t) - barn (z-t))| ≤ C / (1 + |(z:ℝ)|))
    (hB : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      |(1-t)*kap 0+t*kap (-1)-barn (-t)| ≤ B)
    (v : ℤ → ℝ) (hv : Width v R) (ho : ∀ i, occ v i ∈ Set.Icc (0:ℝ) 1) :
    |pair v (ref L) - ∑ᶠ i, curv v i * pot L i| ≤
      B + 2*C*(harmonic (2*n+1) : ℝ) := by
  classical
  let S := Finset.Icc (-(n:ℤ)) n
  let K : ℝ → ℤ → ℝ := fun u i => ∑ j ∈ S, max (1-|L*u-j|) 0 * kap (i-j)
  let F : ℝ → ℝ := fun u => ∑ i ∈ S, curv v i * (K u i-barn ((i:ℝ)-L*u))
  have hc (i : ℤ) : Continuous (fun u => K u i) := by
    apply continuous_finsetSum
    intro j hj
    exact (field_tent_continuous L j).mul continuous_const
  have hs : Function.support (curv v) ⊆ (S : Set ℤ) := field_curv_support hR hv hn
  have hsum (q : ℤ → ℝ) : (∑ᶠ i, curv v i * q i) = ∑ i ∈ S, curv v i * q i := by
    apply finsum_eq_sum_of_support_subset
    intro i hi
    apply hs
    intro hz
    exact hi (by simp [hz])
  have havg : avg F = pair v (ref L) - ∑ᶠ i, curv v i * pot L i := by
    dsimp [F]
    rw [field_avg_sum]
    · simp_rw [field_avg_mul]
      have he (i : ℤ) : avg (fun u => K u i-barn ((i:ℝ)-L*u)) = field L i-pot L i := by
        rw [field_avg_sub (hc i) (field_pot_continuous L i)]
        rw [field_integral ref_zero ref_curv L hL n (by linarith)]
        rfl
      simp_rw [he, mul_sub]
      rw [Finset.sum_sub_distrib, show pair v (ref L) = ∑ᶠ i, curv v i * field L i from rfl,
        hsum, hsum]
    · intro i hi
      exact continuous_const.mul ((hc i).sub (field_pot_continuous L i))
  rw [← havg]
  apply field_avg_bound
  intro u hu
  let x := L*u
  let f : ℤ := ⌊x⌋
  have hx : -2*L ≤ x ∧ x ≤ 2*L := by
    dsimp [x]
    constructor <;> nlinarith [hu.1,hu.2]
  have hfl : (f:ℝ) ≤ x := Int.floor_le x
  have hfr : x < (f:ℝ)+1 := Int.lt_floor_add_one x
  have hf : |(f:ℝ)| ≤ n := by
    rw [abs_le]
    constructor <;> linarith [hx.1,hx.2]
  have hf₁ : f ∈ S := by
    apply Finset.mem_Icc.mpr
    constructor
    · exact_mod_cast (abs_le.mp hf).1
    · exact_mod_cast (abs_le.mp hf).2
  have hf₂ : f+1 ∈ S := by
    apply Finset.mem_Icc.mpr
    constructor
    · exact_mod_cast (show -(n:ℝ) ≤ (f:ℝ)+1 by linarith [(abs_le.mp hf).1])
    · exact_mod_cast (show (f:ℝ)+1 ≤ n by linarith [hx.2])
  let e : ℤ → ℝ := fun i => field_interp x i-barn ((i:ℝ)-x)
  have hb : |e f| ≤ B := by
    dsimp [e,f]
    rw [field_interp_anchor]
    exact hB _ (Int.fract_nonneg x) (Int.fract_lt_one x).le
  have he : ∀ i : ℤ, |e (i+1)-e i| ≤ C/(1+|((i-f:ℤ):ℝ)|) :=
    field_interp_diff hk x
  have hbnd := field_weighted_bound hv hn hf ho e hC hb he
  rw [hsum] at hbnd
  convert hbnd using 1
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  dsimp [F,e,K]
  rw [field_tent_sum S x i hf₁ hf₂]

variable
  (kap_approx : ∃ C : ℝ, 0 < C ∧ ∀ (z : ℤ) (t : ℝ), 0 ≤ t → t ≤ 1 →
    |(1-t)*(kap (z+1)-kap z)+t*(kap z-kap (z-1)) -
      (barn (z+1-t) - barn (z-t))| ≤ C / (1 + |(z:ℝ)|))
include kap_approx

set_option maxHeartbeats 800000 in
theorem field_close : ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 2 ≤ L → ∀ v : ℤ → ℝ,
    Width v (4 * L^2) → (∀ i, occ v i ∈ Set.Icc (0:ℝ) 1) →
    |pair v (ref L) - ∑ᶠ i, curv v i * pot L i| ≤ C * Real.log L := by
  obtain ⟨C,hC,hk⟩ := kap_approx
  obtain ⟨B,hB,hb⟩ := field_barn_bound
  let A : ℝ := B + 2*C*(1+Real.log 20)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog20 : 0 < Real.log 20 := Real.log_pos (by norm_num)
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨A / Real.log 2 + 4*C, by positivity, ?_⟩
  intro L hL v hv ho
  have hL0 : 0 < L := by linarith
  have hLsq : 4 ≤ L^2 := by nlinarith
  let n : ℕ := ⌈8*L^2⌉₊
  have hn : 8*L^2 ≤ (n:ℝ) := Nat.le_ceil _
  have hn' : (n:ℝ) < 8*L^2+1 := Nat.ceil_lt_add_one (by positivity)
  have hfinite := field_close_finite ref_zero ref_curv hL0 (by positivity : 0 ≤ 4*L^2)
    (show 4*L^2+1 ≤ (n:ℝ) by linarith)
    (show 2*L+2 ≤ (n:ℝ) by nlinarith) hC.le hk hb v hv ho
  have harg : (0:ℝ) < (2*n+1:ℕ) := by positivity
  have harg' : ((2*n+1:ℕ):ℝ) ≤ 20*L^2 := by push_cast; nlinarith
  have hlog : Real.log ((2*n+1:ℕ):ℝ) ≤ Real.log 20 + 2*Real.log L := by
    calc
      _ ≤ Real.log (20*L^2) := Real.log_le_log harg harg'
      _ = _ := by rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; norm_num
  have hh : (harmonic (2*n+1) : ℝ) ≤ 1+Real.log 20+2*Real.log L := by
    linarith [harmonic_le_one_add_log (2*n+1)]
  have hlogL : Real.log 2 ≤ Real.log L := Real.log_le_log (by norm_num) hL
  have hconst : A ≤ A / Real.log 2 * Real.log L := by
    calc
      A = A / Real.log 2 * Real.log 2 := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hlogL (by positivity)
  calc
    _ ≤ B + 2*C*(harmonic (2*n+1) : ℝ) := hfinite
    _ ≤ B + 2*C*(1+Real.log 20+2*Real.log L) := by gcongr
    _ = A + 4*C*Real.log L := by dsimp [A]; ring
    _ ≤ A / Real.log 2 * Real.log L + 4*C*Real.log L := by linarith
    _ = _ := by ring

end

end

section

/- 固定长度窗口的取整代价。缩放为阶梯函数积分后用控制收敛。 -/
open MeasureTheory

lemma bias_apr_zero : apr 0 = 0 := by simp [apr]

lemma bias_apr_bounds (x : ℝ) : 0 ≤ apr x ∧ apr x ≤ 1 := by
  have h₀ := Int.fract_nonneg x
  have h₁ := Int.fract_lt_one x
  constructor
  · exact mul_nonneg h₀ (sub_nonneg.mpr h₁.le)
  · dsimp [apr]
    nlinarith [sq_nonneg (Int.fract x)]

lemma bias_apr_continuous : Continuous apr := by
  exact ContinuousOn.comp_fract''
    (f := fun x : ℝ => x * (1-x))
    (continuous_id.mul (continuous_const.sub continuous_id)).continuousOn (by norm_num)

lemma bias_shape_scale {L : ℝ} (hL : 0 < L) (x : ℝ) :
    shape L x = L * shape 1 (x/L) := by
  unfold shape avg
  rw [← mul_div_assoc, ← intervalIntegral.integral_const_mul]
  congr 1
  apply intervalIntegral.integral_congr
  intro t ht
  dsimp only
  rw [mul_max_of_nonneg _ _ hL.le]
  simp only [mul_zero, one_mul, abs_div, abs_of_pos hL]
  congr 1
  field_simp

lemma bias_shape_lipschitz (L : ℝ) : LipschitzWith 1 (shape L) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [Real.dist_eq, NNReal.coe_one, one_mul]
  have hx : IntervalIntegrable (fun t : ℝ => max (L*(2*cos t)-|x|) 0) volume 0 Real.pi :=
    (by fun_prop : Continuous (fun t : ℝ => max (L*(2*cos t)-|x|) 0)).intervalIntegrable _ _
  have hy : IntervalIntegrable (fun t : ℝ => max (L*(2*cos t)-|y|) 0) volume 0 Real.pi :=
    (by fun_prop : Continuous (fun t : ℝ => max (L*(2*cos t)-|y|) 0)).intervalIntegrable _ _
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0:ℝ)) (b := Real.pi) (C := |x-y|)
    (f := fun t : ℝ => max (L*(2*cos t)-|x|) 0 - max (L*(2*cos t)-|y|) 0)
    (by
      intro t ht
      rw [Real.norm_eq_abs]
      calc
        _ ≤ |(L*(2*cos t)-|x|) - (L*(2*cos t)-|y|)| := abs_max_sub_max_le_abs _ _ _
        _ = |(|y| - |x|)| := by congr 1; ring
        _ ≤ |y-x| := abs_abs_sub_abs_le_abs_sub _ _
        _ = |x-y| := abs_sub_comm _ _)
  unfold shape avg
  rw [← sub_div, ← intervalIntegral.integral_sub hx hy, abs_div, abs_of_pos Real.pi_pos]
  apply (div_le_iff₀ Real.pi_pos).mpr
  simpa only [Real.norm_eq_abs, sub_zero, abs_of_pos Real.pi_pos] using hb

lemma bias_integral_floor {f : ℤ → ℝ} (hf : (Function.support f).Finite) :
    (∫ x : ℝ, f ⌊x⌋) = ∑ᶠ i, f i := by
  classical
  let s := hf.toFinset
  have heq : (fun x : ℝ => f ⌊x⌋) =
      fun x => ∑ i ∈ s, (Set.Ico (i:ℝ) ((i:ℝ)+1)).indicator (fun _ => f i) x := by
    funext x
    by_cases hx : ⌊x⌋ ∈ s
    · rw [Finset.sum_eq_single ⌊x⌋]
      · rw [Set.indicator_of_mem]
        exact ⟨Int.floor_le x, Int.lt_floor_add_one x⟩
      · intro b hb hbx
        rw [Set.indicator_of_notMem]
        intro h
        exact hbx (Int.floor_eq_iff.mpr h).symm
      · exact fun h => (h hx).elim
    · have hzero : f ⌊x⌋ = 0 := by simpa [s, Function.mem_support] using hx
      rw [hzero]
      symm
      apply Finset.sum_eq_zero
      intro i hi
      rw [Set.indicator_of_notMem]
      intro h
      exact hx ((Int.floor_eq_iff.mpr h) ▸ hi)
  rw [heq, integral_finsetSum]
  · rw [finsum_eq_sum _ hf]
    apply Finset.sum_congr rfl
    intro i hi
    simp [integral_indicator_const, measurableSet_Ico, Real.volume_real_Ico]
  · intro i hi
    exact (integrableOn_const (C := f i)
      (s := Set.Ico (i:ℝ) ((i:ℝ)+1)) (μ := volume)
      (measure_Ico_lt_top.ne)).integrable_indicator measurableSet_Ico

lemma bias_integral_floor_scale {f : ℤ → ℝ} (hf : (Function.support f).Finite)
    {L : ℝ} (hL : 0 < L) :
    (∫ x : ℝ, f ⌊L*x⌋) = (∑ᶠ i, f i) / L := by
  rw [Measure.integral_comp_mul_left (fun x : ℝ => f ⌊x⌋) L, bias_integral_floor hf]
  simp [abs_of_pos (inv_pos.mpr hL), smul_eq_mul, div_eq_mul_inv, mul_comm]

def bias_grid (L x j : ℝ) : ℝ := ((⌊L*x⌋ : ℤ) + j) / L

lemma bias_grid_error {L : ℝ} (hL : L ≠ 0) (x j : ℝ) :
    L * (bias_grid L x j - x) = j - Int.fract (L*x) := by
  unfold bias_grid Int.fract
  field_simp
  ring

lemma bias_fract_bound (x j : ℝ) : ‖j - Int.fract x‖ ≤ |j|+1 := by
  rw [Real.norm_eq_abs]
  calc
    _ ≤ |j| + |Int.fract x| := abs_sub _ _
    _ ≤ |j| + 1 := by rw [abs_of_nonneg (Int.fract_nonneg x)]; linarith [Int.fract_lt_one x]

lemma bias_grid_tendsto (x j : ℝ) : Tendsto (fun L : ℝ => bias_grid L x j) atTop (𝓝 x) := by
  have h : Tendsto (fun L : ℝ => (j - Int.fract (L*x)) * L⁻¹) atTop (𝓝 0) :=
    isBoundedUnder_le_mul_tendsto_zero
      (isBoundedUnder_of ⟨|j|+1, fun L => bias_fract_bound (L*x) j⟩)
      tendsto_inv_atTop_zero
  have ht : Tendsto (fun L : ℝ => x + (j-Int.fract (L*x))*L⁻¹) atTop (𝓝 (x+0)) :=
    tendsto_const_nhds.add h
  simp only [add_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with L hL
  change x + (j - Int.fract (L*x)) * L⁻¹ = bias_grid L x j
  rw [← bias_grid_error hL.ne' x j]
  field_simp [hL.ne']
  <;> ring

lemma bias_grid_remainder {f : ℝ → ℝ} {d x : ℝ} (hf : HasDerivAt f d x) (j : ℝ) :
    Tendsto (fun L : ℝ => L * (f (bias_grid L x j) - f x - d * (bias_grid L x j - x)))
      atTop (𝓝 0) := by
  classical
  let q : ℝ → ℝ := Function.update (fun y => (f y-f x)/(y-x)) x d
  have hq : Tendsto (fun L : ℝ => q (bias_grid L x j)-d) atTop (𝓝 0) := by
    have h := (hf.continuousAt_div.tendsto.comp (bias_grid_tendsto x j)).sub_const d
    simpa [q] using h
  have hb : IsBoundedUnder (· ≤ ·) atTop (fun L : ℝ => ‖L*(bias_grid L x j-x)‖) := by
    apply isBoundedUnder_of_eventually_le (a := |j|+1)
    filter_upwards [eventually_gt_atTop (0:ℝ)] with L hL
    rw [bias_grid_error hL.ne']
    exact bias_fract_bound (L*x) j
  have ht := hq.zero_mul_isBoundedUnder_le hb
  apply ht.congr'
  filter_upwards [] with L
  dsimp [q]
  by_cases h : bias_grid L x j = x
  · simp [h]
  · rw [Function.update_of_ne h]
    field_simp [sub_ne_zero.mpr h]

lemma bias_grid_difference {f : ℝ → ℝ} {d x : ℝ} (hf : HasDerivAt f d x) (k : ℕ) :
    Tendsto (fun L : ℝ => L * (f (bias_grid L x k)-f (bias_grid L x 0)))
      atTop (𝓝 ((k:ℝ)*d)) := by
  have ht := ((bias_grid_remainder hf k).sub (bias_grid_remainder hf 0)).add_const ((k:ℝ)*d)
  simp only [sub_zero, zero_add] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with L hL
  have h₁ := bias_grid_error hL.ne' x k
  have h₂ := bias_grid_error hL.ne' x 0
  linear_combination -d * h₁ + d * h₂

def bias_step (L : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  apr (ref L (⌊L*x⌋ + k) - ref L ⌊L*x⌋)

lemma bias_step_measurable (L : ℝ) (k : ℕ) : Measurable (bias_step L k) := by
  exact (measurable_of_countable (fun i : ℤ => apr (ref L (i+k)-ref L i))).comp
    (Int.measurable_floor.comp (measurable_const.mul measurable_id))

lemma bias_step_limit {x : ℝ} (hx : DifferentiableAt ℝ (shape 1) x) (k : ℕ) :
    Tendsto (fun L : ℝ => bias_step L k x) atTop (𝓝 (apr ((k:ℝ)*deriv (shape 1) x))) := by
  apply (bias_apr_continuous.continuousAt.tendsto.comp (bias_grid_difference hx.hasDerivAt k)).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with L hL
  change apr (L * (shape 1 (bias_grid L x k) - shape 1 (bias_grid L x 0))) =
    apr (shape L ((⌊L*x⌋+(k:ℤ) : ℤ) : ℝ) - shape L (⌊L*x⌋:ℝ))
  rw [bias_shape_scale hL, bias_shape_scale hL]
  apply congrArg apr
  simp only [Int.cast_add, Int.cast_natCast, bias_grid, add_zero]
  ring

section
variable
  (ref_zero : ∀ {L : ℝ}, 0 < L → ∀ i : ℤ, 2*L ≤ |(i:ℝ)| → ref L i = 0)
  (ref_finite : ∀ {L : ℝ}, 0 < L → (Function.support (ref L)).Finite)

include ref_finite in
lemma bias_support_finite {L : ℝ} (hL : 0 < L) (k : ℕ) :
    (Function.support (fun i : ℤ => apr (ref L (i+k)-ref L i))).Finite := by
  have hf := ref_finite hL
  apply ((hf.preimage (f := fun i : ℤ => i+k) (by intro a ha b hb h; exact add_right_cancel h)).union hf).subset
  intro i hi
  by_contra hn
  simp only [Set.mem_union, Set.mem_preimage, Function.mem_support, not_or, not_not] at hn
  exact hi (by simp [hn.1, hn.2, bias_apr_zero])

include ref_finite in
lemma bias_step_integral {L : ℝ} (hL : 0 < L) (k : ℕ) :
    (∫ x : ℝ, bias_step L k x) = bias L k / L := by
  exact bias_integral_floor_scale (bias_support_finite ref_finite hL k) hL

include ref_zero in
lemma bias_step_zero {L : ℝ} (hL : 1 ≤ L) (k : ℕ) (hk : (k:ℝ) ≤ L)
    {x : ℝ} (hx : x ∉ Set.Icc (-4:ℝ) 4) : bias_step L k x = 0 := by
  have hLp : 0 < L := by linarith
  have hlo := Int.floor_le (L*x)
  have hhi := Int.lt_floor_add_one (L*x)
  have hi : 2*L ≤ |(⌊L*x⌋:ℝ)| ∧ 2*L ≤ |((⌊L*x⌋+(k:ℤ) : ℤ) : ℝ)| := by
    simp only [Set.mem_Icc, not_and_or, not_le] at hx
    simp only [Int.cast_add, Int.cast_natCast]
    rcases hx with hx | hx
    · constructor
      · apply le_trans _ (neg_le_abs _); nlinarith
      · apply le_trans _ (neg_le_abs _); nlinarith
    · constructor
      · apply le_trans _ (le_abs_self _); nlinarith
      · apply le_trans _ (le_abs_self _); nlinarith [Nat.cast_nonneg (α := ℝ) k]
  unfold bias_step
  rw [ref_zero hLp _ hi.2, ref_zero hLp _ hi.1, sub_self, bias_apr_zero]

include ref_zero ref_finite in
theorem bias_limit (k : ℕ) : ∃ d : ℝ, Tendsto (fun L : ℝ => bias L k / L) atTop (𝓝 d) := by
  let μ := volume.restrict (Set.Icc (-4:ℝ) 4)
  refine ⟨∫ x, apr ((k:ℝ)*deriv (shape 1) x) ∂μ, ?_⟩
  have ht : Tendsto (fun L : ℝ => ∫ x, bias_step L k x ∂μ) atTop
      (𝓝 (∫ x, apr ((k:ℝ)*deriv (shape 1) x) ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ : ℝ => (1:ℝ))
    · exact Filter.Eventually.of_forall fun L => (bias_step_measurable L k).aestronglyMeasurable
    · apply Filter.Eventually.of_forall
      intro L
      apply Filter.Eventually.of_forall
      intro x
      dsimp only [bias_step]
      rw [Real.norm_eq_abs, abs_of_nonneg (bias_apr_bounds _).1]
      exact (bias_apr_bounds _).2
    · exact integrableOn_const isCompact_Icc.measure_lt_top.ne
    · filter_upwards [ae_restrict_of_ae (bias_shape_lipschitz 1).ae_differentiableAt_real] with x hx
      exact bias_step_limit hx k
  apply ht.congr'
  filter_upwards [eventually_ge_atTop (max 1 (k:ℝ))] with L hL
  have h₁ : 1 ≤ L := (le_max_left _ _).trans hL
  have hk : (k:ℝ) ≤ L := (le_max_right _ _).trans hL
  rw [show (∫ x, bias_step L k x ∂μ) = ∫ x, bias_step L k x from
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => bias_step_zero ref_zero h₁ k hk hx)]
  exact bias_step_integral ref_finite (by linarith) k
end

end

section

/- 用同一阈值取整。遇到相同的小数部分时按位置选取，使格数精确匹配。 -/
lemma round_finsum {M : Type*} [AddCommMonoid M] (f : ℕ → M) (N : ℕ)
    (h : ∀ i, N ≤ i → f i = 0) : (∑ᶠ i, f i) = ∑ i ∈ range N, f i := by
  apply finsum_eq_sum_of_support_subset
  intro i hi
  exact mem_range.mpr (lt_of_not_ge fun hn => hi (h i hn))

lemma round_floor_step {x y : ℝ} (hy : 0 ≤ y) (h : x ≤ y + 1) :
    ⌊x⌋₊ ≤ ⌊y⌋₊ + 1 := by
  have h' := Nat.floor_mono h
  simpa [Nat.floor_add_one hy] using h'

lemma round_floor_diff {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |((⌊x⌋₊ : ℝ) - ⌊y⌋₊) - (x-y)| < 1 := by
  have h1 := Nat.floor_le hx
  have h2 := Nat.floor_le hy
  have h3 := Nat.lt_floor_add_one x
  have h4 := Nat.lt_floor_add_one y
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

lemma round_discrete (f : ℕ → ℕ) (N n : ℕ)
    (hs : ∀ i, f i ≤ f (i+1)+1) (hN : f N ≤ n) (h0 : n ≤ f 0) :
    ∃ b, b ≤ N ∧ f b = n := by
  induction N with
  | zero => exact ⟨0, le_rfl, Nat.le_antisymm hN h0⟩
  | succ N ih =>
    by_cases h : f N ≤ n
    · obtain ⟨b, hb, he⟩ := ih h
      exact ⟨b, by omega, he⟩
    · exact ⟨N+1, le_rfl, by have := hs N; omega⟩

lemma round_prefix_sum (f : ℕ → ℕ) (N b : ℕ) (hb : b ≤ N) :
    (∑ i ∈ range N, if i < b then f (i+1) else f i) + f 0 =
      (∑ i ∈ range N, f i) + f b := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hb
  rw [sum_range_add, sum_range_add]
  have h₁ : (∑ i ∈ range b, if i < b then f (i+1) else f i) =
      ∑ i ∈ range b, f (i+1) := sum_congr rfl (by intro i hi; simp [mem_range.mp hi])
  have h₂ : (∑ i ∈ range k, if b+i < b then f (b+i+1) else f (b+i)) =
      ∑ i ∈ range k, f (b+i) := sum_congr rfl (by intro i hi; simp)
  rw [h₁, h₂]
  have h₃ := sum_range_succ' f b
  have h₄ := sum_range_succ f b
  omega

lemma round_cut {α : Type*} [LinearOrder α] (s : Finset α) (m : ℕ)
    (hm : 0 < m) (hs : m ≤ s.card) :
    ∃ a ∈ s, (s.filter (· ≤ a)).card = m := by
  classical
  let k : Fin s.card := ⟨m-1, by omega⟩
  let e := s.orderEmbOfFin rfl
  refine ⟨e k, s.orderEmbOfFin_mem rfl k, ?_⟩
  have he : s.filter (· ≤ e k) = (Iic k).map e.toEmbedding := by
    ext a
    simp only [mem_filter, Finset.mem_map, mem_Iic]
    constructor
    · rintro ⟨ha, hak⟩
      obtain ⟨j, hj⟩ := (s.orderIsoOfFin rfl).surjective ⟨a, ha⟩
      have hj' : e j = a := congrArg Subtype.val hj
      exact ⟨j, e.le_iff_le.mp (by simpa only [hj'] using hak), hj'⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨s.orderEmbOfFin_mem rfl j, e.monotone hj⟩
  rw [he, card_map, Fin.card_Iic]
  dsimp [k]
  omega

def roundOK (X : ℕ → ℝ) (n : ℕ) (q : ℕ → ℕ) : Prop :=
  (∑ᶠ i, q i) = n ∧ (∀ i, X i = 0 → q i = 0) ∧
  (∀ i, q (i+1) ≤ q i ∧ q i ≤ q (i+1)+1) ∧
  (∀ i, |(q i:ℝ) - X i| ≤ 2) ∧
  ∃ b : ℕ, ∀ i j : ℕ, (i < b ↔ j < b) → ∃ t : ℕ, t ≤ 1 ∧
    |((q i:ℝ) - q j) - (X (i+t) - X (j+t))| < 1

def roundFrac (X : ℕ → ℝ) (i : ℕ) : ℝ := X i - ⌊X i⌋₊
def roundPick (a : ℕ → ℝ) (θ : ℝ) (b i : ℕ) : Prop :=
  θ < a i ∨ θ = a i ∧ i < b

def roundUp (X : ℕ → ℝ) (θ : ℝ) (b i : ℕ) : ℕ := by
  classical
  exact ⌊X i⌋₊ + if roundPick (roundFrac X) θ b i then 1 else 0

lemma round_frac_bounds (X : ℕ → ℝ) (hp : ∀ i, 0 ≤ X i) (i : ℕ) :
    0 ≤ roundFrac X i ∧ roundFrac X i < 1 :=
  ⟨sub_nonneg.mpr (Nat.floor_le (hp i)), Nat.self_sub_floor_lt_one _⟩

lemma round_pick_le {a : ℕ → ℝ} {θ : ℝ} {b i : ℕ}
    (h : roundPick a θ b i) : θ ≤ a i := by
  rcases h with h | ⟨h, _⟩ <;> linarith

lemma round_notpick_le {a : ℕ → ℝ} {θ : ℝ} {b i : ℕ}
    (h : ¬ roundPick a θ b i) : a i ≤ θ := le_of_not_gt (fun h' => h (Or.inl h'))

lemma round_pick_mono {a : ℕ → ℝ} {θ : ℝ} {b i j : ℕ}
    (hij : i ≤ j) (ha : a j ≤ a i) (hj : roundPick a θ b j) :
    roundPick a θ b i := by
  rcases hj with hj | ⟨hj, hb⟩
  · exact Or.inl (hj.trans_le ha)
  · by_cases hi : θ < a i
    · exact Or.inl hi
    · exact Or.inr ⟨by linarith, by omega⟩

lemma round_pick_strict {a : ℕ → ℝ} {θ : ℝ} {b i j : ℕ}
    (hs : i < b ↔ j < b) (hi : roundPick a θ b i)
    (hj : ¬ roundPick a θ b j) : a j < a i := by
  have hi' := round_pick_le hi
  have hj' := round_notpick_le hj
  by_contra h
  have he : a i = θ := by linarith
  have he' : a j = θ := by linarith
  rcases hi with hi | ⟨_, hb⟩
  · linarith
  · exact hj (Or.inr ⟨he'.symm, hs.mp hb⟩)

lemma round_select (a : ℕ → ℝ) (N m : ℕ)
    (hm : 0 < m) (hc : m ≤ ((range N).filter (fun i => 0 < a i)).card) :
    ∃ θ : ℝ, ∃ b : ℕ, 0 < θ ∧
      (∑ i ∈ range N, @ite ℕ (roundPick a θ b i) (Classical.propDecidable _) 1 0) = m := by
  classical
  let s := (range N).filter (fun i => 0 < a i)
  let key : ℕ → ℝ ×ₗ ℕ := fun i => toLex (-a i, i)
  have hk : Function.Injective key := by
    intro i j h
    exact congrArg (fun p => (ofLex p).2) h
  have hcard : (s.image key).card = s.card := card_image_of_injective _ hk
  obtain ⟨c, hc', hcnt⟩ := round_cut (s.image key) m hm (by simpa [hcard] using hc)
  obtain ⟨j, hj, rfl⟩ := mem_image.mp hc'
  have hjpos : 0 < a j := (mem_filter.mp hj).2
  refine ⟨a j, j+1, hjpos, ?_⟩
  have he : (s.image key).filter (· ≤ key j) =
      ((range N).filter (roundPick a (a j) (j+1))).image key := by
    rw [filter_image]
    congr 1
    ext i
    simp only [s, mem_filter, mem_range, key, Prod.Lex.toLex_le_toLex, roundPick]
    constructor
    · rintro ⟨⟨hi, hp⟩, h⟩
      refine ⟨hi, ?_⟩
      rcases h with h | ⟨h, hij⟩
      · exact Or.inl (by linarith)
      · exact Or.inr ⟨by linarith, by omega⟩
    · rintro ⟨hi, h⟩
      rcases h with h | ⟨h, hij⟩
      · exact ⟨⟨hi, by linarith⟩, Or.inl (by linarith)⟩
      · exact ⟨⟨hi, by linarith⟩, Or.inr ⟨by linarith, by omega⟩⟩
  rw [he, card_image_of_injective _ hk] at hcnt
  simpa using hcnt

lemma round_up_step (X : ℕ → ℝ) (hp : ∀ i, 0 ≤ X i)
    (hd : ∀ i, 0 ≤ X i-X (i+1) ∧ X i-X (i+1) ≤ 1/2)
    (θ : ℝ) (b i : ℕ) :
    roundUp X θ b (i+1) ≤ roundUp X θ b i ∧
      roundUp X θ b i ≤ roundUp X θ b (i+1)+1 := by
  classical
  have hf := Nat.floor_mono (show X (i+1) ≤ X i by linarith [(hd i).1])
  have hg := round_floor_step (hp (i+1)) (show X i ≤ X (i+1)+1 by linarith [(hd i).2])
  by_cases hi : roundPick (roundFrac X) θ b i <;>
    by_cases hj : roundPick (roundFrac X) θ b (i+1)
  · simpa [roundUp, hi, hj] using And.intro hf hg
  · have ha := round_pick_le hi
    have hb := round_notpick_le hj
    have hr : (⌊X i⌋₊ : ℝ) < (⌊X (i+1)⌋₊ : ℝ)+1 := by
      dsimp [roundFrac] at ha hb
      linarith [(hd i).2]
    have hn : ⌊X i⌋₊ < ⌊X (i+1)⌋₊+1 := by exact_mod_cast hr
    simp only [roundUp, hi, hj, if_true, if_false, add_zero]
    omega
  · have hn : ⌊X (i+1)⌋₊ < ⌊X i⌋₊ := by
      by_contra h
      have he : ⌊X i⌋₊ = ⌊X (i+1)⌋₊ := by omega
      have ha : roundFrac X (i+1) ≤ roundFrac X i := by
        dsimp [roundFrac]
        rw [he]
        linarith [(hd i).1]
      exact hi (round_pick_mono (by omega) ha hj)
    simp only [roundUp, hi, hj, if_true, if_false, add_zero]
    omega
  · simpa [roundUp, hi, hj] using And.intro hf hg

lemma round_up_error (X : ℕ → ℝ) (hp : ∀ i, 0 ≤ X i)
    (θ : ℝ) (b i : ℕ) : |(roundUp X θ b i : ℝ)-X i| ≤ 2 := by
  classical
  have h₁ := Nat.floor_le (hp i)
  have h₂ := Nat.lt_floor_add_one (X i)
  unfold roundUp
  split_ifs <;> push_cast <;> exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma round_up_diff (X : ℕ → ℝ) (hp : ∀ i, 0 ≤ X i)
    (θ : ℝ) (b i j : ℕ) (hs : i < b ↔ j < b) :
    |((roundUp X θ b i : ℝ)-roundUp X θ b j)-(X i-X j)| < 1 := by
  classical
  have hi := round_frac_bounds X hp i
  have hj := round_frac_bounds X hp j
  by_cases hpi : roundPick (roundFrac X) θ b i <;>
    by_cases hpj : roundPick (roundFrac X) θ b j
  · simp only [roundUp, hpi, hpj, if_true, Nat.cast_add, Nat.cast_one]
    dsimp [roundFrac] at hi hj
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  · have hd := round_pick_strict hs hpi hpj
    simp only [roundUp, hpi, hpj, if_true, if_false, add_zero, Nat.cast_add, Nat.cast_one]
    dsimp [roundFrac] at hi hj hd
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  · have hd := round_pick_strict hs.symm hpj hpi
    simp only [roundUp, hpi, hpj, if_true, if_false, add_zero, Nat.cast_add, Nat.cast_one]
    dsimp [roundFrac] at hi hj hd
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  · simp only [roundUp, hpi, hpj, if_false, add_zero]
    dsimp [roundFrac] at hi hj
    exact abs_lt.mpr ⟨by linarith, by linarith⟩

lemma round_lower (X : ℕ → ℝ) (hp : ∀ i, 0 ≤ X i)
    (hd : ∀ i, 0 ≤ X i-X (i+1) ∧ X i-X (i+1) ≤ 1/2)
    (N n : ℕ) (hz : ∀ i, N ≤ i → X i = 0)
    (hmin : (∑ i ∈ range N, ⌊X (i+1)⌋₊) ≤ n)
    (hmax : n ≤ ∑ i ∈ range N, ⌊X i⌋₊) :
    ∃ q, roundOK X n q := by
  classical
  let A := ∑ i ∈ range N, ⌊X i⌋₊
  let B := ∑ i ∈ range N, ⌊X (i+1)⌋₊
  have hAB : A = B+⌊X 0⌋₊ := by
    have h₁ := sum_range_succ (fun i => ⌊X i⌋₊) N
    have h₂ := sum_range_succ' (fun i => ⌊X i⌋₊) N
    simp only [hz N le_rfl, Nat.floor_zero, add_zero] at h₁
    exact h₁.symm.trans h₂
  have hstep : ∀ i, ⌊X i⌋₊ ≤ ⌊X (i+1)⌋₊+1 := by
    intro i
    exact round_floor_step (hp (i+1)) (by linarith [(hd i).2])
  obtain ⟨b, hb, hfb⟩ := round_discrete (fun i => ⌊X i⌋₊) N (n-B) hstep
    (by simp [hz N le_rfl]) (by dsimp [A, B] at *; omega)
  let q : ℕ → ℕ := fun i => if i < b then ⌊X (i+1)⌋₊ else ⌊X i⌋₊
  have hqzero : ∀ i, X i = 0 → q i = 0 := by
    intro i hi
    have hs : X (i+1) = 0 := by linarith [(hp (i+1)), (hd i).1]
    simp [q, hi, hs]
  refine ⟨q, ?_, hqzero, ?_, ?_, b, ?_⟩
  · rw [round_finsum q N (fun i hi => hqzero i (hz i hi))]
    have he := round_prefix_sum (fun i => ⌊X i⌋₊) N b hb
    dsimp [A, B] at *
    change (∑ i ∈ range N, if i < b then ⌊X (i+1)⌋₊ else ⌊X i⌋₊) = n
    omega
  · intro i
    by_cases hi : i < b
    · by_cases hj : i+1 < b
      · simp only [q, hi, hj, if_true]
        exact ⟨Nat.floor_mono (by linarith [(hd (i+1)).1]), hstep (i+1)⟩
      · simp [q, hi, hj]
    · have hj : ¬ i+1 < b := by omega
      simp only [q, hi, hj, if_false]
      exact ⟨Nat.floor_mono (by linarith [(hd i).1]), hstep i⟩
  · intro i
    by_cases hi : i < b
    · simp only [q, hi, if_true]
      have h₁ := Nat.floor_le (hp (i+1))
      have h₂ := Nat.lt_floor_add_one (X (i+1))
      exact abs_le.mpr ⟨by linarith [(hd i).2], by linarith [(hd i).1]⟩
    · simp only [q, hi, if_false]
      have h₁ := Nat.floor_le (hp i)
      have h₂ := Nat.lt_floor_add_one (X i)
      exact abs_le.mpr ⟨by linarith, by linarith⟩
  · intro i j hs
    by_cases hi : i < b
    · have hj := hs.mp hi
      refine ⟨1, le_rfl, ?_⟩
      simpa [q, hi, hj] using round_floor_diff (hp (i+1)) (hp (j+1))
    · have hj : ¬ j < b := fun h => hi (hs.mpr h)
      refine ⟨0, by omega, ?_⟩
      simpa [q, hi, hj] using round_floor_diff (hp i) (hp j)

lemma round_upper (X : ℕ → ℝ) (hp : ∀ i, 0 ≤ X i)
    (hd : ∀ i, 0 ≤ X i-X (i+1) ∧ X i-X (i+1) ≤ 1/2)
    (N n : ℕ) (hz : ∀ i, N ≤ i → X i = 0)
    (hmin : (∑ i ∈ range N, ⌊X i⌋₊) < n)
    (hmax : (n:ℝ) ≤ ∑ i ∈ range N, X i) :
    ∃ q, roundOK X n q := by
  classical
  let A := ∑ i ∈ range N, ⌊X i⌋₊
  let s := (range N).filter (fun i => 0 < roundFrac X i)
  have hbound : ∀ i, X i ≤ (⌊X i⌋₊ +
      if 0 < roundFrac X i then 1 else 0 : ℕ) := by
    intro i
    by_cases h : 0 < roundFrac X i
    · simp only [h, if_true, Nat.cast_add, Nat.cast_one]
      exact (Nat.lt_floor_add_one _).le
    · have hf := (round_frac_bounds X hp i).1
      simp only [h, if_false, add_zero]
      dsimp [roundFrac] at h hf
      linarith
  have hsum : (∑ i ∈ range N, (⌊X i⌋₊ +
      if 0 < roundFrac X i then 1 else 0 : ℕ)) = A + s.card := by
    simp [A, s, sum_add_distrib]
  have hcard : n ≤ A+s.card := by
    have hr := hmax.trans (sum_le_sum (fun i _ => hbound i))
    rw [← Nat.cast_sum, hsum] at hr
    exact_mod_cast hr
  obtain ⟨θ, b, hθ, hcnt⟩ := round_select (roundFrac X) N (n-A)
    (by dsimp [A]; omega) (by change n-A ≤ s.card; omega)
  let q := roundUp X θ b
  have hqzero : ∀ i, X i = 0 → q i = 0 := by
    intro i hi
    simp [q, roundUp, roundPick, roundFrac, hi, not_lt.mpr hθ.le, ne_of_gt hθ]
  refine ⟨q, ?_, hqzero, round_up_step X hp hd θ b,
    round_up_error X hp θ b, b, ?_⟩
  · rw [round_finsum q N (fun i hi => hqzero i (hz i hi))]
    change (∑ i ∈ range N, (⌊X i⌋₊ + if roundPick (roundFrac X) θ b i then 1 else 0)) = n
    rw [sum_add_distrib, hcnt]
    dsimp [A] at *
    omega
  · intro i j hs
    exact ⟨0, by omega, by simpa [q] using round_up_diff X hp θ b i j hs⟩

section
variable
  (ref_occ : ∀ {L : ℝ}, 0 < L → ∀ i : ℤ, occ (ref L) i ∈ Set.Icc (0:ℝ) 1)
  (ref_dec : ∀ {L : ℝ}, 0 < L → Antitone (occ (ref L)))
include ref_occ ref_dec
lemma round_ref_step {L : ℝ} (hl : 0 < L) (i : ℕ) :
    0 ≤ ref L i - ref L (↑i+1) ∧ ref L i - ref L (↑i+1) ≤ 1/2 := by
  have hz := ref_occ hl (i:ℤ)
  have hi := ref_dec hl (show (0:ℤ) ≤ i by positivity)
  have hc := ref_dec hl (show (-1:ℤ) ≤ 0 by norm_num)
  have he : ref L (-1) = ref L 1 := by simp [ref, shape]
  norm_num [occ, he] at hc
  simp only [occ, not_lt.mpr (Int.natCast_nonneg i), if_false, add_zero] at hz hi
  norm_num [occ] at hi
  exact ⟨hz.1, by linarith⟩
variable
  (ref_zero : ∀ {L : ℝ}, 0 < L → ∀ i : ℤ, 2*L ≤ |(i:ℝ)| → ref L i = 0)
  (ref_pos : ∀ {L : ℝ}, 0 < L → ∀ i : ℤ, 0 ≤ ref L i)
  (ref_ray : ∀ {L : ℝ}, 2 ≤ L → ∀ n : ℕ, 2*(n:ℝ) ≤ L^2 →
    L^2 ≤ 2*(n:ℝ)+1 →
    (∑ᶠ i : ℕ, ref L ((i:ℤ)+1)) ≤ n ∧ (n:ℝ) ≤ ∑ᶠ i : ℕ, ref L i)
include ref_zero ref_pos ref_ray

theorem round_ray {L : ℝ} (hl : 2 ≤ L) (n : ℕ)
    (hn : 2*(n:ℝ) ≤ L^2) (hm : L^2 ≤ 2*(n:ℝ)+1) : ∃ q, RayOK L n q := by
  classical
  have hL : 0 < L := by linarith
  let X : ℕ → ℝ := fun i => ref L i
  have hp : ∀ i, 0 ≤ X i := fun i => ref_pos hL i
  have hd : ∀ i, 0 ≤ X i-X (i+1) ∧ X i-X (i+1) ≤ 1/2 := by
    intro i
    simpa [X] using round_ref_step ref_occ ref_dec hL i
  obtain ⟨N, hN⟩ := exists_nat_gt (2*L)
  have hz : ∀ i, N ≤ i → X i = 0 := by
    intro i hi
    apply ref_zero hL i
    have hni : (N:ℝ) ≤ i := by exact_mod_cast hi
    simpa only [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg i : (0:ℝ) ≤ (i:ℝ))] using (hN.le.trans hni)
  have hr := ref_ray hl n hn hm
  have hlow : (∑ᶠ i, X (i+1)) ≤ (n:ℝ) := by simpa [X] using hr.1
  have hupp : (n:ℝ) ≤ ∑ᶠ i, X i := hr.2
  rw [round_finsum X N hz] at hupp
  rw [round_finsum (fun i => X (i+1)) N (fun i hi => hz (i+1) (by omega))] at hlow
  have hq : ∃ q, roundOK X n q := by
    by_cases h : n ≤ ∑ i ∈ range N, ⌊X i⌋₊
    · apply round_lower X hp hd N n hz _ h
      have he : (∑ i ∈ range N, (⌊X (i+1)⌋₊ : ℝ)) ≤ n :=
        (sum_le_sum (fun i _ => Nat.floor_le (hp (i+1)))).trans hlow
      exact_mod_cast he
    · exact round_upper X hp hd N n hz (by omega) hupp
  rcases hq with ⟨q, hsum, hzero, hstep, herr, b, hpair⟩
  refine ⟨q, hsum, ?_, hstep, herr, b, ?_⟩
  · intro i hi
    apply hzero i
    apply ref_zero hL i
    simpa only [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg i : (0:ℝ) ≤ (i:ℝ))] using hi
  · intro i j hs
    exact hpair i j hs

end

end

section

/- 把半条路径拼成加倍图，并为奇数大小的普通图补上一个格子。 -/
lemma lift_ref_neg (L : ℝ) (i : ℤ) : ref L (-i) = ref L i := by
  simp [ref, shape]

lemma lift_ray_step (s : Finset ℕ) (i : ℕ) :
    (s.filter (i < ·)).card = (s.filter (i+1 < ·)).card +
      if i+1 ∈ s then 1 else 0 := by
  classical
  by_cases h : i+1 ∈ s
  · have he : s.filter (i < ·) = insert (i+1) (s.filter (i+1 < ·)) := by
      ext a
      simp only [mem_filter, mem_insert]
      constructor
      · intro ha
        by_cases he : a = i+1
        · exact Or.inl he
        · exact Or.inr ⟨ha.1, by omega⟩
      · rintro (rfl | ha)
        · exact ⟨h, by omega⟩
        · exact ⟨ha.1, by omega⟩
    rw [he, card_insert_of_notMem (by simp), if_pos h]
  · have he : s.filter (i < ·) = s.filter (i+1 < ·) := by
      ext a
      simp only [mem_filter]
      constructor <;> intro ha
      · refine ⟨ha.1, ?_⟩
        by_contra hh
        have he : a = i+1 := by omega
        exact h (he ▸ ha.1)
      · exact ⟨ha.1, by omega⟩
    rw [he, if_neg h, add_zero]

lemma lift_reconstruct {q : ℕ → ℕ} (hq : ∀ i, q (i+1) ≤ q i ∧ q i ≤ q (i+1)+1)
    {N : ℕ} (hN : q N = 0) :
    ∃ s : Finset ℕ, (∀ a ∈ s, 0 < a) ∧
      (∀ i, (s.filter (i < ·)).card = q i) ∧ (∑ a ∈ s, a) = ∑ᶠ i, q i := by
  classical
  let s := (range (N+1)).filter (fun a => 0 < a ∧ q a < q (a-1))
  have hanti : Antitone q := antitone_nat_of_succ_le (fun i => (hq i).1)
  have hz : ∀ i, N ≤ i → q i = 0 := fun i hi => Nat.eq_zero_of_le_zero (hN ▸ hanti hi)
  have hbound : ∀ a ∈ s, a ≤ N := by
    intro a ha
    exact Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp ha).1)
  have hcount : ∀ i, (s.filter (i < ·)).card = q i := by
    intro i
    by_cases hi : i ≤ N
    · induction hi using Nat.decreasingInduction with
      | self =>
        have he : s.filter (N < ·) = ∅ := by
          apply filter_eq_empty_iff.mpr
          intro a ha
          exact not_lt_of_ge (hbound a ha)
        simp [he, hN]
      | @of_succ i hi ih =>
        rw [lift_ray_step, ih]
        have hm : i+1 ∈ s ↔ q (i+1) < q i := by
          simp only [s, mem_filter, mem_range, Nat.add_sub_cancel]
          omega
        rw [if_congr hm rfl rfl]
        split_ifs <;> have hh := hq i <;> omega
    · have he : s.filter (i < ·) = ∅ := by
        apply filter_eq_empty_iff.mpr
        intro a ha
        have := hbound a ha
        omega
      simp [he, hz i (by omega)]
  refine ⟨s, ?_, hcount, ?_⟩
  · intro a ha
    exact (mem_filter.mp ha).2.1
  · have hsupp : Function.support q ⊆ (range N : Set ℕ) := by
      intro i hi
      simp only [mem_coe, mem_range]
      by_contra h
      exact hi (hz i (by omega))
    rw [finsum_eq_sum_of_support_subset _ hsupp]
    simp_rw [← hcount, card_eq_sum_ones, sum_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro a ha
    have he : (range N).filter (fun i => i < a) = range a := by
      ext i
      simp only [mem_filter, mem_range]
      have := hbound a ha
      omega
    rw [← sum_filter, ← card_eq_sum_ones, he, card_range]

lemma lift_window_card (c : ℤ) (k : ℕ) :
    (Icc (c-k) c).card = k+1 := by
  rw [Int.card_Icc]
  omega

lemma lift_windows {L : ℝ} {q : ℕ → ℕ} {v : ℤ → ℝ}
    (hv : ∀ i, v i = if i ≤ 0 then (q i.natAbs : ℝ) else (q (i-1).natAbs : ℝ))
    (hb : ∃ b : ℕ, ∀ i j : ℕ, (i < b ↔ j < b) → ∃ t : ℕ, t ≤ 1 ∧
      |((q i:ℝ) - q j) - (ref L (↑(i+t)) - ref L (↑(j+t)))| < 1)
    (k : ℕ) :
    ∃ S : Finset ℤ, S.card ≤ 3*(k+1) ∧ ∀ i : ℤ, i ∉ S →
      ∃ j : ℤ, |j-i| ≤ 2 ∧
        |(v (i+k) - v i) - (ref L (j+k) - ref L j)| < 1 := by
  classical
  obtain ⟨b, hb⟩ := hb
  let S := Icc (-(k:ℤ)) 0 ∪ Icc ((b:ℤ)+1-k) (b+1) ∪ Icc (-(b:ℤ)-k) (-b)
  refine ⟨S, ?_, ?_⟩
  · have h₁ := card_union_le (Icc (-(k:ℤ)) 0) (Icc ((b:ℤ)+1-k) (b+1))
    have h₂ := card_union_le (Icc (-(k:ℤ)) 0 ∪ Icc ((b:ℤ)+1-k) (b+1)) (Icc (-(b:ℤ)-k) (-b))
    have h₀ : (Icc (-(k:ℤ)) 0).card = k+1 := by simpa using lift_window_card 0 k
    have h₃ := lift_window_card ((b:ℤ)+1) k
    have h₄ := lift_window_card (-(b:ℤ)) k
    dsimp [S]
    omega
  · intro i hi
    have hi' : (¬ (-(k:ℤ) ≤ i ∧ i ≤ 0)) ∧
        (¬ ((b:ℤ)+1-k ≤ i ∧ i ≤ b+1)) ∧
        (¬ (-(b:ℤ)-k ≤ i ∧ i ≤ -b)) := by simpa [S, not_or, and_assoc] using hi
    obtain ⟨hi₀, hi₁, hi₂⟩ := hi' 
    by_cases hip : 0 < i
    · have hipk : 0 < i+(k:ℤ) := by omega
      have ha : (((i+(k:ℤ)-1).natAbs : ℕ) : ℤ) = i+k-1 := by omega
      have hc : (((i-1).natAbs : ℕ) : ℤ) = i-1 := by omega
      obtain ⟨t, ht, he⟩ := hb (i+(k:ℤ)-1).natAbs (i-1).natAbs (by omega)
      refine ⟨i-1+t, ?_, ?_⟩
      · rw [abs_le]
        omega
      · have he₁ : (((i+(k:ℤ)-1).natAbs+t : ℕ) : ℤ) = i-1+t+k := by rw [Nat.cast_add]; omega
        have he₂ : (((i-1).natAbs+t : ℕ) : ℤ) = i-1+t := by rw [Nat.cast_add]; omega
        simpa only [hv, if_neg (by omega : ¬ i+(k:ℤ) ≤ 0),
          if_neg (by omega : ¬ i ≤ 0), he₁, he₂] using he
    · have hink : i+(k:ℤ) < 0 := by omega
      have ha : (((i+(k:ℤ)).natAbs : ℕ) : ℤ) = -(i+k) := by omega
      have hc : ((i.natAbs : ℕ) : ℤ) = -i := by omega
      obtain ⟨t, ht, he⟩ := hb (i+(k:ℤ)).natAbs i.natAbs (by omega)
      refine ⟨i-t, ?_, ?_⟩
      · rw [abs_le]
        omega
      · have he₁ : (((i+(k:ℤ)).natAbs+t : ℕ) : ℤ) = -(i-t+k) := by rw [Nat.cast_add]; omega
        have he₂ : ((i.natAbs+t : ℕ) : ℤ) = -(i-t) := by rw [Nat.cast_add]; omega
        simpa only [hv, if_pos (by omega : i+(k:ℤ) ≤ 0),
          if_pos (by omega : i ≤ 0), he₁, he₂, lift_ref_neg] using he

lemma lift_tip {L : ℝ} (hl : 0 < L) {q : ℕ → ℕ} {v : ℤ → ℝ}
    (hv : ∀ i, v i = if i ≤ 0 then (q i.natAbs : ℝ) else (q (i-1).natAbs : ℝ))
    (hq : ∀ i, q (i+1) ≤ q i ∧ q i ≤ q (i+1)+1)
    (hz : ∀ i : ℕ, 2*L ≤ (i:ℝ) → q i = 0) :
    ∃ p : ℤ, |(p:ℝ)| < 2*L+3 ∧ occ v (p-1) = 1 ∧ occ v p = 0 := by
  have ha : Antitone q := antitone_nat_of_succ_le (fun i => (hq i).1)
  have hex : ∃ m, q m = 0 := by
    obtain ⟨m, hm⟩ := exists_nat_gt (2*L)
    exact ⟨m, hz m hm.le⟩
  let m := Nat.find hex
  have hm : q m = 0 := Nat.find_spec hex
  by_cases h0 : m = 0
  · have hall : ∀ i, q i = 0 := by
      intro i
      have h := ha (Nat.zero_le i)
      rw [← h0, hm] at h
      omega
    have hv0 : ∀ i, v i = 0 := by intro i; rw [hv]; simp [hall]
    refine ⟨0, ?_, ?_, ?_⟩
    · simp only [Int.cast_zero, abs_zero]
      linarith
    · norm_num [occ, hv0]
    · norm_num [occ, hv0]
  · have hmp : 0 < m := Nat.pos_of_ne_zero h0
    have hm1 : q (m-1) = 1 := by
      have hn : q (m-1) ≠ 0 := Nat.find_min hex (by omega)
      have h := hq (m-1)
      have he : m-1+1 = m := by omega
      rw [he, hm] at h
      omega
    have hm2 : q (m+1) = 0 := Nat.eq_zero_of_le_zero (hm ▸ ha (Nat.le_succ m))
    have hsmall : (m:ℝ)-1 < 2*L := by
      by_contra hn
      have he : ((m-1:ℕ):ℝ) = (m:ℝ)-1 := by rw [Nat.cast_sub (by omega)]; norm_num
      have hh := hz (m-1) (by rw [he]; linarith)
      omega
    have hv₁ : v (m:ℤ) = 1 := by
      rw [hv, if_neg (by omega)]
      have he : ((m:ℤ)-1).natAbs = m-1 := by omega
      simp [he, hm1]
    have hv₂ : v ((m:ℤ)+1) = 0 := by
      rw [hv, if_neg (by omega)]
      simp [hm]
    have hv₃ : v ((m:ℤ)+1+1) = 0 := by
      rw [hv, if_neg (by omega)]
      have he : ((m:ℤ)+1+1-1).natAbs = m+1 := by omega
      rw [he, hm2]
      norm_num
    refine ⟨(m:ℤ)+1, ?_, ?_, ?_⟩
    · rw [Int.cast_add, Int.cast_natCast, Int.cast_one, abs_of_nonneg (by positivity)]
      linarith
    · have he : (m:ℤ)+1-1 = m := by omega
      rw [he, occ, hv₁, hv₂, if_neg (by omega)]
      norm_num
    · rw [occ, hv₂, hv₃, if_neg (by omega)]
      norm_num

lemma lift_spike_path {v : ℤ → ℝ} (hv : Path v) (p : ℤ)
    (hprev : occ v (p-1) = 1) (hnext : occ v p = 0) :
    Path (fun i => v i + if i = p then 1 else 0) ∧
      mass (fun i => v i + if i = p then 1 else 0) = mass v + 1 := by
  classical
  have hfinite : (Function.support (fun i : ℤ => if i = p then (1:ℝ) else 0)).Finite := by
    refine (Set.finite_singleton p).subset ?_
    intro i hi
    by_cases h : i = p
    · simp [h]
    · exact False.elim (hi (by simp [h]))
  constructor
  · constructor
    · exact hv.1.union hfinite |>.subset (Function.support_add _ _)
    · intro i
      by_cases hi : i = p
      · subst i
        right
        simp only [occ, ite_true, if_neg (by omega : p+1 ≠ p), add_zero]
        dsimp only [occ] at hnext
        linarith
      · by_cases hip : i+1 = p
        · have he : i = p-1 := by omega
          left
          dsimp only [occ]
          simp only [if_neg hi, if_pos hip, add_zero]
          dsimp only [occ] at hprev
          rw [← he] at hprev
          linarith
        · simpa only [occ, if_neg hi, if_neg hip, add_zero] using hv.2 i
  · unfold mass
    rw [finsum_add_distrib hv.1 hfinite]
    congr 1
    rw [finsum_eq_single _ p (by intro i hi; simp [hi])]
    simp

section
variable (ref_occ : ∀ {L : ℝ}, 0 < L → ∀ i : ℤ, occ (ref L) i ∈ Set.Icc (0:ℝ) 1)
include ref_occ

lemma lift_close {L : ℝ} (hl : 0 < L) {q : ℕ → ℕ} {v : ℤ → ℝ}
    (hv : ∀ i, v i = if i ≤ 0 then (q i.natAbs : ℝ) else (q (i-1).natAbs : ℝ))
    (hq : ∀ i, |(q i:ℝ) - ref L i| ≤ 2) :
    ∀ i, |v i - ref L i| ≤ 3 := by
  intro i
  by_cases hi : i ≤ 0
  · have he : ((i.natAbs : ℕ) : ℤ) = -i := by omega
    have hh := hq i.natAbs
    rw [he, lift_ref_neg] at hh
    rw [hv, if_pos hi]
    exact hh.trans (by norm_num)
  · have he : (((i-1).natAbs : ℕ) : ℤ) = i-1 := by omega
    have hh := hq (i-1).natAbs
    rw [he, abs_le] at hh
    have ho := ref_occ hl (i-1)
    simp only [Set.mem_Icc, occ, if_neg (by omega : ¬ i-1 < 0)] at ho
    have hei : i-1+1 = i := by omega
    rw [hei] at ho
    rw [hv, if_neg hi, abs_le]
    constructor <;> linarith
end

lemma lift_width {L : ℝ} {q : ℕ → ℕ} {v : ℤ → ℝ}
    (hv : ∀ i, v i = if i ≤ 0 then (q i.natAbs : ℝ) else (q (i-1).natAbs : ℝ))
    (hz : ∀ i : ℕ, 2*L ≤ (i:ℝ) → q i = 0) : Width v (2*L+3) := by
  intro i hi
  by_cases hip : i ≤ 0
  · rw [hv, if_pos hip, hz]
    · norm_num
    · have he : (i.natAbs:ℝ) = |(i:ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
      rw [he]
      linarith
  · rw [hv, if_neg hip, hz]
    · norm_num
    · have he : (((i-1).natAbs : ℕ) : ℤ) = i-1 := by omega
      have he' : ((i-1).natAbs:ℝ) = (i:ℝ)-1 := by
        have hh := congrArg (fun z : ℤ => (z:ℝ)) he
        simpa only [Int.cast_natCast, Int.cast_sub, Int.cast_one] using hh
      rw [abs_of_nonneg (by exact_mod_cast (show 0 ≤ i by omega))] at hi
      rw [he']
      linarith

lemma lift_spike_good {L : ℝ} {v : ℤ → ℝ} (p : ℤ)
    (hp : |(p:ℝ)| < 2*L+3) (hw : Width v (2*L+3))
    (hc : ∀ i, |v i - ref L i| ≤ 3)
    (hwin : ∀ k : ℕ, ∃ S : Finset ℤ, S.card ≤ 3*(k+1) ∧ ∀ i : ℤ, i ∉ S →
      ∃ j : ℤ, |j-i| ≤ 2 ∧ |(v (i+k)-v i)-(ref L (j+k)-ref L j)| < 1) :
    Good L (fun i => v i + if i = p then 1 else 0) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    have hip : i ≠ p := by intro he; subst i; linarith
    simp [hw i hi, hip]
  · intro i
    by_cases hip : i = p
    · simp only [if_pos hip]
      have hh := hc i
      rw [abs_le] at hh ⊢
      constructor <;> linarith
    · simpa [hip] using (hc i).trans (by norm_num : (3:ℝ) ≤ 4)
  · intro k
    obtain ⟨S, hcard, hS⟩ := hwin k
    refine ⟨insert p (insert (p-k) S), ?_, ?_⟩
    · have h₁ := card_insert_le p (insert (p-k) S)
      have h₂ := card_insert_le (p-k) S
      omega
    · intro i hi
      simp only [mem_insert, not_or] at hi
      obtain ⟨hip, hik, hiS⟩ := hi
      obtain ⟨j, hj, he⟩ := hS i hiS
      right
      refine ⟨j, hj, ?_⟩
      have hik' : i+(k:ℤ) ≠ p := by omega
      simpa only [if_neg hip, if_neg hik', add_zero] using he

section
variable (ref_occ : ∀ {L : ℝ}, 0 < L → ∀ i : ℤ, occ (ref L) i ∈ Set.Icc (0:ℝ) 1)
variable (dbl_path : ∀ s : Finset ℕ, (∀ a ∈ s, 0 < a) →
  Path (dbl s) ∧ mass (dbl s) = 2 * (∑ a ∈ s, (a:ℝ)) ∧ dbl s 0 = s.card)
include ref_occ dbl_path

theorem lift_ray {L : ℝ} (hl : 2 ≤ L) {n : ℕ} {q : ℕ → ℕ} (hq : RayOK L n q) :
    ∃ s : Finset ℕ, (∀ a ∈ s, 0 < a) ∧ (∑ a ∈ s, a) = n ∧ Good L (dbl s) ∧
      ∃ v, Path v ∧ mass v = 2*(n:ℝ)+1 ∧ Good L v := by
  classical
  obtain ⟨hn, hz, hstep, hc, hpair⟩ := hq
  obtain ⟨N, hN⟩ := exists_nat_gt (2*L)
  obtain ⟨s, hs, hr, hsum⟩ := lift_reconstruct hstep (hz N hN.le)
  have hv : ∀ i, dbl s i = if i ≤ 0 then (q i.natAbs:ℝ) else (q (i-1).natAbs:ℝ) := by
    intro i
    simp only [dbl, ray, hr]
  have hwidth := lift_width hv hz
  have hclose := lift_close ref_occ (by linarith : 0 < L) hv hc
  have hwin := lift_windows hv hpair
  have hgood : Good L (dbl s) := by
    refine ⟨hwidth, fun i => (hclose i).trans (by norm_num), ?_⟩
    intro k
    obtain ⟨S, hcard, hS⟩ := hwin k
    exact ⟨S, by omega, fun i hi => Or.inr (hS i hi)⟩
  have hsn : (∑ a ∈ s, a) = n := hsum.trans hn
  obtain ⟨hp, hm, _⟩ := dbl_path s hs
  obtain ⟨p, hpbound, hp₁, hp₀⟩ := lift_tip (by linarith : 0 < L) hv hstep hz
  obtain ⟨hpath, hmass⟩ := lift_spike_path hp p hp₁ hp₀
  refine ⟨s, hs, hsn, hgood, (fun i => dbl s i + if i = p then 1 else 0), hpath, ?_,
    lift_spike_good p hpbound hwidth hclose hwin⟩
  rw [hmass, hm]
  have he : (∑ a ∈ s, (a:ℝ)) = (n:ℝ) := by rw [← Nat.cast_sum, hsn]
  rw [he]
end

end

section

/- 用相邻两个整数的线性插值控制每个窗口的代价。 -/
def windowZ (k : ℕ) (i : ℤ) : ℤ :=
  ∑ r ∈ Finset.range k, if i + (r : ℤ) < 0 then 1 else 0

def windowQ (v : ℤ → ℝ) (k : ℕ) (i : ℤ) : ℝ :=
  -∑ r ∈ Finset.range k, occ v (i+r)

def windowF (v : ℤ → ℝ) (k : ℕ) (i : ℤ) : ℝ :=
  windowQ v k i + (⌊windowQ v k i⌋ : ℝ) - windowZ k i

set_option maxHeartbeats 800000 in
theorem window_increment (v : ℤ → ℝ) (k : ℕ) (i : ℤ) :
    v (i+k) - v i = (windowZ k i : ℝ) + windowQ v k i := by
  induction k with
  | zero => simp [windowZ, windowQ]
  | succ k ih =>
    simp only [windowZ, windowQ, Finset.sum_range_succ, Int.cast_add,
      Int.cast_sum, Int.cast_ite, Int.cast_one, Int.cast_zero] at *
    rw [Nat.cast_add, Nat.cast_one, ← add_assoc]
    simp only [occ] at ih ⊢
    split_ifs <;> linarith

set_option maxHeartbeats 800000 in
theorem windowZ_bounds (k : ℕ) (i : ℤ) : 0 ≤ windowZ k i ∧ windowZ k i ≤ k := by
  constructor
  · exact Finset.sum_nonneg fun r hr => by split_ifs <;> norm_num
  · calc
      windowZ k i ≤ ∑ _r ∈ Finset.range k, (1 : ℤ) :=
        Finset.sum_le_sum fun r hr => by split_ifs <;> norm_num
      _ = k := by simp

set_option maxHeartbeats 800000 in
theorem windowZ_anti (k : ℕ) : Antitone (windowZ k) := by
  intro i j hij
  apply Finset.sum_le_sum
  intro r hr
  split_ifs <;> omega

set_option maxHeartbeats 800000 in
theorem windowQ_mono {v : ℤ → ℝ} (hv : Antitone (occ v)) (k : ℕ) :
    Monotone (windowQ v k) := by
  intro i j hij
  apply neg_le_neg
  apply Finset.sum_le_sum
  intro r hr
  exact hv (by omega)

set_option maxHeartbeats 800000 in
theorem windowQ_bounds {v : ℤ → ℝ} (hv : ∀ i, occ v i ∈ Set.Icc (0:ℝ) 1)
    (k : ℕ) (i : ℤ) : -(k:ℝ) ≤ windowQ v k i ∧ windowQ v k i ≤ 0 := by
  have h0 : 0 ≤ ∑ r ∈ Finset.range k, occ v (i+r) :=
    Finset.sum_nonneg fun r _ => (hv _).1
  have h1 : (∑ r ∈ Finset.range k, occ v (i+r)) ≤ (k:ℝ) := by
    calc
      _ ≤ ∑ _r ∈ Finset.range k, (1:ℝ) :=
        Finset.sum_le_sum fun r _ => (hv _).2
      _ = _ := by simp
  unfold windowQ
  constructor <;> linarith

set_option maxHeartbeats 800000 in
theorem windowF_mono {v : ℤ → ℝ} (hv : Antitone (occ v)) (k : ℕ) :
    Monotone (windowF v k) := by
  intro i j hij
  have hq := windowQ_mono hv k hij
  have hf : (⌊windowQ v k i⌋ : ℝ) ≤ ⌊windowQ v k j⌋ :=
    Int.cast_le.mpr (Int.floor_mono hq)
  have hz : (windowZ k j : ℝ) ≤ windowZ k i :=
    Int.cast_le.mpr (windowZ_anti k hij)
  unfold windowF
  linarith

set_option maxHeartbeats 800000 in
theorem windowF_bounds {v : ℤ → ℝ} (hv : ∀ i, occ v i ∈ Set.Icc (0:ℝ) 1)
    (k : ℕ) (i : ℤ) : -3*(k:ℝ) ≤ windowF v k i ∧ windowF v k i ≤ 0 := by
  obtain ⟨hq0,hq1⟩ := windowQ_bounds hv k i
  obtain ⟨hz0,hz1⟩ := windowZ_bounds k i
  have hz0' : (0:ℝ) ≤ windowZ k i := by exact_mod_cast hz0
  have hz1' : (windowZ k i:ℝ) ≤ k := by exact_mod_cast hz1
  have hf0 : -(k:ℝ) ≤ (⌊windowQ v k i⌋:ℝ) := by
    have hf : -(k:ℤ) ≤ ⌊windowQ v k i⌋ := Int.le_floor.mpr (by
      simpa only [Int.cast_neg, Int.cast_natCast] using hq0)
    exact_mod_cast hf
  have hf1 := (Int.floor_le (windowQ v k i)).trans hq1
  unfold windowF
  constructor <;> linarith

set_option maxHeartbeats 800000 in
theorem window_fract (v : ℤ → ℝ) (k : ℕ) (i : ℤ) :
    Int.fract (v (i+k)-v i) = Int.fract (windowQ v k i) := by
  rw [window_increment, Int.fract_intCast_add]

set_option maxHeartbeats 800000 in
theorem window_floor (v : ℤ → ℝ) (k : ℕ) (i : ℤ) :
    ⌊v (i+k)-v i⌋ = windowZ k i + ⌊windowQ v k i⌋ := by
  rw [window_increment, Int.floor_intCast_add]

set_option maxHeartbeats 800000 in
theorem window_control {v : ℤ → ℝ} (hv : Antitone (occ v)) (k : ℕ)
    (i j : ℤ) (hij : i ≤ j) :
    |(⌊v (j+k)-v j⌋ : ℝ) - ⌊v (i+k)-v i⌋| ≤ windowF v k j-windowF v k i ∧
    |(1-2*Int.fract (v (j+k)-v j))-(1-2*Int.fract (v (i+k)-v i))| ≤
      2*(windowF v k j-windowF v k i) := by
  have hq := windowQ_mono hv k hij
  have hf : (⌊windowQ v k i⌋ : ℝ) ≤ ⌊windowQ v k j⌋ :=
    Int.cast_le.mpr (Int.floor_mono hq)
  have hz : (windowZ k j : ℝ) ≤ windowZ k i :=
    Int.cast_le.mpr (windowZ_anti k hij)
  rw [window_floor, window_floor, window_fract, window_fract]
  simp only [Int.cast_add, Int.fract, windowF]
  constructor <;> apply abs_le.mpr <;> constructor <;> linarith

set_option maxHeartbeats 800000 in
theorem window_sum_step_aux (F : ℤ → ℝ) (hF : Monotone F) (lo : ℝ)
    (hlo : ∀ i, lo ≤ F i) (s : Finset ℤ) :
    ∀ u : ℤ, (∀ i ∈ s, i+1 ≤ u) →
      (∑ i ∈ s, (F (i+1)-F i)) ≤ F u-lo := by
  induction s using Finset.induction_on_max with
  | empty => intro u hu; simpa using sub_nonneg.mpr (hlo u)
  | insert a s ha ih =>
    intro u hu
    have han : a ∉ s := by intro h; exact (lt_irrefl a) (ha a h)
    rw [Finset.sum_insert han]
    have hsum := ih a (fun i hi => by have := ha i hi; omega)
    have hau : F (a+1) ≤ F u := hF (hu a (by simp))
    linarith

set_option maxHeartbeats 800000 in
theorem window_sum_step (F : ℤ → ℝ) (hF : Monotone F) (lo hi : ℝ)
    (hlo : ∀ i, lo ≤ F i) (hhi : ∀ i, F i ≤ hi) (s : Finset ℤ) :
    (∑ i ∈ s, (F (i+1)-F i)) ≤ hi-lo := by
  obtain ⟨u,hu⟩ := (s.finite_toSet.image (fun i : ℤ => i+1)).bddAbove
  have h := window_sum_step_aux F hF lo hlo s u (fun i hi => hu ⟨i,hi,rfl⟩)
  exact h.trans (sub_le_sub_right (hhi u) _)

set_option maxHeartbeats 800000 in
theorem window_sum_shift (F : ℤ → ℝ) (hF : Monotone F) (lo hi : ℝ)
    (hlo : ∀ i, lo ≤ F i) (hhi : ∀ i, F i ≤ hi) (s : Finset ℤ) (d : ℕ) :
    (∑ i ∈ s, (F (i+d)-F i)) ≤ (d:ℝ)*(hi-lo) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hs := window_sum_step (fun i => F (i+d))
      (fun i j hij => hF (by omega)) lo hi (fun i => hlo _) (fun i => hhi _) s
    have he : (∑ i ∈ s, (F (i+(d+1:ℕ))-F i)) =
        (∑ i ∈ s, (F ((i+1)+d)-F (i+d))) + ∑ i ∈ s, (F (i+d)-F i) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      simp only [Nat.cast_add, Nat.cast_one]
      rw [show i+((d:ℤ)+1) = (i+1)+d by omega]
      ring
    rw [he, Nat.cast_add, Nat.cast_one]
    nlinarith

set_option maxHeartbeats 800000 in
theorem window_interpolation (m : ℝ) (n : ℤ) :
    apr m + (1-2*Int.fract m)*((n:ℝ)-m) ≤ ((n:ℝ)-m)^2 := by
  have hint : (0:ℤ) ≤ (n-⌊m⌋)*(n-⌊m⌋-1) := by
    rcases le_or_gt (n-⌊m⌋) 0 with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos h (by omega)
    · exact mul_nonneg (by omega) (by omega)
  have hr : (0:ℝ) ≤ ((n:ℝ)-(⌊m⌋:ℝ))*((n:ℝ)-(⌊m⌋:ℝ)-1) := by
    exact_mod_cast hint
  unfold apr Int.fract
  nlinarith

set_option maxHeartbeats 800000 in
theorem window_interpolation_eq (m : ℝ) (n : ℤ) (h : |(n:ℝ)-m| < 1) :
    ((n:ℝ)-m)^2 = apr m + (1-2*Int.fract m)*((n:ℝ)-m) := by
  obtain ⟨h0,h1⟩ := abs_lt.mp h
  have hm0 := Int.floor_le m
  have hm1 := Int.lt_floor_add_one m
  have hn0 : ⌊m⌋ ≤ n := by
    have : (⌊m⌋:ℝ) < (n:ℝ)+1 := by linarith
    have hn : ⌊m⌋ < n+1 := by
      exact_mod_cast (show (⌊m⌋:ℝ) < ((n+1:ℤ):ℝ) by simpa using this)
    omega
  have hn1 : n ≤ ⌊m⌋+1 := by
    have : (n:ℝ) < ((⌊m⌋+2:ℤ):ℝ) := by push_cast; linarith
    have : n < ⌊m⌋+2 := by exact_mod_cast this
    omega
  have hn : n = ⌊m⌋ ∨ n = ⌊m⌋+1 := by omega
  rcases hn with rfl | rfl <;>
    simp only [apr, Int.fract, Int.cast_add, Int.cast_one] <;> ring

set_option maxHeartbeats 800000 in
theorem window_finite_shift {a : ℤ → ℝ} (ha : HasFiniteSupport a) (k : ℤ) :
    HasFiniteSupport (fun i => a (i+k)) :=
  ha.fun_comp_of_injective (fun i j h => by omega)

set_option maxHeartbeats 800000 in
theorem window_finite_diff {a : ℤ → ℝ} (ha : HasFiniteSupport a) (k : ℕ) :
    HasFiniteSupport (fun i => a (i+k)-a i) :=
  (window_finite_shift ha k).sub ha

set_option maxHeartbeats 800000 in
theorem window_parts {a : ℤ → ℝ} (ha : HasFiniteSupport a) (b : ℤ → ℝ) (k : ℕ) :
    (∑ᶠ i, b i*(a (i+k)-a i)) = ∑ᶠ i, (b (i-k)-b i)*a i := by
  have h1 := (window_finite_shift ha k).mul_right b
  have h2 := ha.mul_right b
  have h3 := ha.mul_right (fun i => b (i-k))
  have he : (∑ᶠ i, b i*a (i+k)) = ∑ᶠ i, b (i-k)*a i := by
    apply finsum_eq_of_bijective (fun i : ℤ => i+k)
      ⟨fun i j h => by dsimp at h; omega, fun j => ⟨j-k,by dsimp; omega⟩⟩
    intro i
    simp
  calc
    _ = ∑ᶠ i, (b i*a (i+k)-b i*a i) := finsum_congr fun i => mul_sub _ _ _
    _ = (∑ᶠ i, b i*a (i+k)) - ∑ᶠ i, b i*a i := finsum_sub_distrib h1 h2
    _ = (∑ᶠ i, b (i-k)*a i) - ∑ᶠ i, b i*a i := by rw [he]
    _ = ∑ᶠ i, (b (i-k)*a i-b i*a i) := (finsum_sub_distrib h3 h2).symm
    _ = _ := finsum_congr fun i => (sub_mul _ _ _).symm

set_option maxHeartbeats 800000 in
theorem window_linear_bound {a : ℤ → ℝ} (ha : HasFiniteSupport a)
    (b F : ℤ → ℝ) (hF : Monotone F) (lo hi : ℝ)
    (hlo : ∀ i, lo ≤ F i) (hhi : ∀ i, F i ≤ hi)
    (hb : ∀ i j, i ≤ j → |b j-b i| ≤ 2*(F j-F i))
    (k : ℕ) (B : ℝ) (hB : 0 ≤ B) (hab : ∀ i, |a i| ≤ B) :
    |∑ᶠ i, b i*(a (i+k)-a i)| ≤ 2*(k:ℝ)*(hi-lo)*B := by
  classical
  rw [window_parts ha]
  rw [finsum_eq_sum_of_support_subset _ (s := ha.toFinset) (by
    intro i hi
    apply ha.mem_toFinset.mpr
    contrapose! hi
    simp_all [Function.mem_support])]
  have hshift := window_sum_shift (fun i => F (i-k))
    (fun i j hij => hF (by omega)) lo hi (fun i => hlo _) (fun i => hhi _) ha.toFinset k
  simp only [add_sub_cancel_right] at hshift
  calc
    _ ≤ ∑ i ∈ ha.toFinset, |(b (i-k)-b i)*a i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ ha.toFinset, 2*(F i-F (i-k))*B := by
      apply Finset.sum_le_sum
      intro i hi
      rw [abs_mul, abs_sub_comm]
      exact mul_le_mul (hb (i-k) i (by omega)) (hab i) (abs_nonneg _)
        (by have := hF (show i-k ≤ i by omega); linarith)
    _ = 2*(∑ i ∈ ha.toFinset, (F i-F (i-k)))*B := by
      rw [← Finset.sum_mul, ← Finset.mul_sum]
    _ ≤ _ := by nlinarith

set_option maxHeartbeats 800000 in
theorem window_residual_bound (m : ℝ) (n : ℤ) (h : |(n:ℝ)-m| ≤ 8) :
    ((n:ℝ)-m)^2 - apr m - (1-2*Int.fract m)*((n:ℝ)-m) ≤ 80 := by
  have hf0 := Int.fract_nonneg m
  have hf1 := Int.fract_lt_one m
  have ha : 0 ≤ apr m := mul_nonneg hf0 (by linarith)
  have hb : |1-2*Int.fract m| ≤ 1 := abs_le.mpr ⟨by linarith,by linarith⟩
  have hp : |(1-2*Int.fract m)*((n:ℝ)-m)| ≤ 8 := by
    rw [abs_mul]
    nlinarith [mul_le_mul hb h (abs_nonneg ((n:ℝ)-m)) (by norm_num : (0:ℝ) ≤ 1)]
  obtain ⟨h0,h1⟩ := abs_le.mp h
  obtain ⟨hp0,hp1⟩ := abs_le.mp hp
  nlinarith [sq_nonneg ((n:ℝ)-m-8), mul_nonneg (by linarith : 0 ≤ 8-((n:ℝ)-m))
    (by linarith : 0 ≤ 8+((n:ℝ)-m))]

set_option maxHeartbeats 800000 in
theorem window_residual_near (m t : ℝ) (n : ℤ)
    (h : |(n:ℝ)-m| ≤ 8) (ht : |(n:ℝ)-t| < 1) :
    ((n:ℝ)-m)^2 - apr m - (1-2*Int.fract m)*((n:ℝ)-m) ≤
      80*|(⌊t⌋:ℝ)-⌊m⌋| := by
  by_cases he : ⌊m⌋ = ⌊t⌋
  · have ht' := window_interpolation_eq t n ht
    have hid : ((n:ℝ)-m)^2 - apr m - (1-2*Int.fract m)*((n:ℝ)-m) =
        ((n:ℝ)-t)^2 - apr t - (1-2*Int.fract t)*((n:ℝ)-t) := by
      unfold apr Int.fract
      rw [he]
      ring
    rw [hid]
    rw [he, sub_self, abs_zero, mul_zero]
    linarith
  · have hi : (1:ℤ) ≤ |⌊t⌋-⌊m⌋| := by
      have : ⌊t⌋-⌊m⌋ ≠ 0 := sub_ne_zero.mpr (Ne.symm he)
      have := abs_pos.mpr this
      omega
    have hi' : (1:ℝ) ≤ |(⌊t⌋:ℝ)-⌊m⌋| := by exact_mod_cast hi
    have := window_residual_bound m n h
    linarith

set_option maxHeartbeats 800000 in
theorem window_floor_near {v : ℤ → ℝ} (hv : Antitone (occ v)) (k : ℕ)
    (i j : ℤ) (hij : |j-i| ≤ 2) :
    |(⌊v (j+k)-v j⌋:ℝ)-⌊v (i+k)-v i⌋| ≤
      windowF v k (i+2)-windowF v k (i-2) := by
  obtain ⟨h0,h1⟩ := abs_le.mp hij
  have hF := windowF_mono hv k
  rcases le_total i j with h | h
  · have hc := (window_control hv k i j h).1
    have h2 := hF (show j ≤ i+2 by omega)
    have h3 := hF (show i-2 ≤ i by omega)
    linarith
  · rw [abs_sub_comm]
    have hc := (window_control hv k j i h).1
    have h2 := hF (show i ≤ i+2 by omega)
    have h3 := hF (show i-2 ≤ j by omega)
    linarith

section WindowBounds
variable
  (ref_finite : ∀ {L : ℝ}, 0 < L → (Function.support (ref L)).Finite)
  (ref_occ : ∀ {L : ℝ}, 0 < L → ∀ i, occ (ref L) i ∈ Set.Icc (0:ℝ) 1)
  (ref_dec : ∀ {L : ℝ}, 0 < L → Antitone (occ (ref L)))
  (path_int : ∀ {v : ℤ → ℝ}, Path v → ∀ i, ∃ a : ℤ, v i = a)

include ref_finite ref_occ ref_dec path_int in
set_option maxHeartbeats 800000 in
 theorem window_lower (k : ℕ) (L : ℝ) (hL : 0 < L) (v : ℤ → ℝ) (hv : Path v)
    (B : ℝ) (hB : 0 ≤ B) (hab : ∀ i, |v i-ref L i| ≤ B) :
    bias L k - (6*(k:ℝ)^2)*B ≤ win (v-ref L) k := by
  let a := v-ref L
  let m := fun i : ℤ => ref L (i+k)-ref L i
  let b := fun i : ℤ => 1-2*Int.fract (m i)
  have ha : HasFiniteSupport a := (show HasFiniteSupport v from hv.1).sub (show HasFiniteSupport (ref L) from ref_finite hL)
  have hd := window_finite_diff ha k
  have hm := window_finite_diff (ref_finite hL) k
  have hp : HasFiniteSupport (fun i => apr (m i)) := hm.fun_comp (by simp [apr])
  have hw : HasFiniteSupport (fun i => (a (i+k)-a i)^2) := hd.fun_comp (g := fun x : ℝ => x^2) (by norm_num)
  have hb : HasFiniteSupport (fun i => b i*(a (i+k)-a i)) := hd.mul_right b
  have hs : (∑ᶠ i, (apr (m i)+b i*(a (i+k)-a i))) ≤
      ∑ᶠ i, (a (i+k)-a i)^2 := by
    apply finsum_le_finsum' (hp.add hb) hw
    intro i
    obtain ⟨n,hn⟩ := path_int hv (i+k)
    obtain ⟨r,hr⟩ := path_int hv i
    have := window_interpolation (m i) (n-r)
    dsimp [a,b,m] at *
    simp only [Int.cast_sub] at *
    rw [hn,hr]
    nlinarith only [this]
  rw [finsum_add_distrib hp hb] at hs
  have hc := window_linear_bound ha b (windowF (ref L) k)
    (windowF_mono (ref_dec hL) k) (-3*(k:ℝ)) 0
    (fun i => (windowF_bounds (ref_occ hL) k i).1)
    (fun i => (windowF_bounds (ref_occ hL) k i).2)
    (fun i j hij => (window_control (ref_dec hL) k i j hij).2) k B hB hab
  obtain ⟨hc0,hc1⟩ := abs_le.mp hc
  change (∑ᶠ i, apr (m i)) - 6*(k:ℝ)^2*B ≤ ∑ᶠ i, (a (i+k)-a i)^2
  nlinarith

include ref_finite ref_occ ref_dec path_int in
set_option maxHeartbeats 800000 in
 theorem window_upper (k : ℕ) (L : ℝ) (hL : 0 < L) (v : ℤ → ℝ) (hv : Path v)
    (hg : Good L v) :
    win (v-ref L) k ≤ bias L k + 24*(k:ℝ)^2 + 1760*(k:ℝ)+800 := by
  classical
  let a := v-ref L
  let m := fun i : ℤ => ref L (i+k)-ref L i
  let b := fun i : ℤ => 1-2*Int.fract (m i)
  let F := windowF (ref L) k
  let R := fun i : ℤ => (a (i+k)-a i)^2 - apr (m i) - b i*(a (i+k)-a i)
  have ha : HasFiniteSupport a := (show HasFiniteSupport v from hv.1).sub (show HasFiniteSupport (ref L) from ref_finite hL)
  have hd := window_finite_diff ha k
  have hm := window_finite_diff (ref_finite hL) k
  have hp : HasFiniteSupport (fun i => apr (m i)) := hm.fun_comp (by simp [apr])
  have hw : HasFiniteSupport (fun i => (a (i+k)-a i)^2) := hd.fun_comp (g := fun x : ℝ => x^2) (by norm_num)
  have hb : HasFiniteSupport (fun i => b i*(a (i+k)-a i)) := hd.mul_right b
  have hwp : HasFiniteSupport (fun i : ℤ => (a (i+k)-a i)^2-apr (m i)) := hw.sub hp
  have hR : HasFiniteSupport R := hwp.sub hb
  have hF : Monotone F := windowF_mono (ref_dec hL) k
  have hab : ∀ i, |a i| ≤ 4 := hg.2.1
  have had : ∀ i, |a (i+k)-a i| ≤ 8 := by
    intro i
    calc
      _ ≤ |a (i+k)|+|a i| := abs_sub _ _
      _ ≤ 8 := by linarith [hab (i+k),hab i]
  have hnum : ∀ i : ℤ, ∃ n : ℤ, v (i+k)-v i = n := by
    intro i
    obtain ⟨n,hn⟩ := path_int hv (i+k)
    obtain ⟨r,hr⟩ := path_int hv i
    exact ⟨n-r,by simp [hn,hr]⟩
  obtain ⟨S,hSc,hS⟩ := hg.2.2 k
  have hpoint (i : ℤ) :
      R i ≤ 80*(if i ∈ S then (1:ℝ) else 0)+80*(F (i+2)-F (i-2)) := by
    obtain ⟨n,hn⟩ := hnum i
    have he : a (i+k)-a i = (n:ℝ)-m i := by
      dsimp [a,m]
      linarith
    have h8 : |(n:ℝ)-m i| ≤ 8 := by rw [← he]; exact had i
    have hFi : 0 ≤ F (i+2)-F (i-2) := sub_nonneg.mpr (hF (by omega))
    by_cases hi : i ∈ S
    · simp only [if_pos hi]
      have hr := window_residual_bound (m i) n h8
      change (a (i+k)-a i)^2-apr (m i)-b i*(a (i+k)-a i) ≤ _
      rw [he]
      dsimp [b]
      linarith
    · simp only [if_neg hi,mul_zero,zero_add]
      rcases hS i hi with hh | ⟨j,hj,hnear⟩
      · have hh' : |(n:ℝ)-m i| < 1 := by
          rw [← he]
          simpa only [a, Pi.sub_apply] using hh
        have hr := window_interpolation_eq (m i) n hh'
        change (a (i+k)-a i)^2-apr (m i)-b i*(a (i+k)-a i) ≤ _
        rw [he]
        dsimp [b]
        linarith
      · have hh' : |(n:ℝ)-m j| < 1 := by simpa only [hn] using hnear
        have hr := window_residual_near (m i) (m j) n h8 hh'
        have hc := window_floor_near (ref_dec hL) k i j hj
        change (a (i+k)-a i)^2-apr (m i)-b i*(a (i+k)-a i) ≤ _
        rw [he]
        dsimp [b]
        change |(⌊m j⌋:ℝ)-⌊m i⌋| ≤ F (i+2)-F (i-2) at hc
        linarith
  have hsum : (∑ᶠ i, R i) ≤ 1760*(k:ℝ)+800 := by
    let T := hR.toFinset
    rw [finsum_eq_sum_of_support_subset _ (s := T) (by
      intro i hi; exact hR.mem_toFinset.mpr hi)]
    have hcount : (∑ i ∈ T, if i ∈ S then (1:ℝ) else 0) ≤ (S.card:ℝ) := by
      have hc : (T.filter (· ∈ S)).card ≤ S.card :=
        Finset.card_le_card (fun i hi => (Finset.mem_filter.mp hi).2)
      have hc' : ((T.filter (· ∈ S)).card:ℝ) ≤ S.card := by exact_mod_cast hc
      simpa only [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one] using hc'
    have hshift := window_sum_shift (fun i => F (i-2))
      (fun i j hij => hF (by omega)) (-3*(k:ℝ)) 0
      (fun i => (windowF_bounds (ref_occ hL) k (i-2)).1)
      (fun i => (windowF_bounds (ref_occ hL) k (i-2)).2) T 4
    have hshift' : (∑ i ∈ T, (F (i+2)-F (i-2))) ≤ 12*(k:ℝ) := by
      convert hshift using 1 <;> norm_num <;> ring_nf
    have hSc' : (S.card:ℝ) ≤ 10*((k:ℝ)+1) := by exact_mod_cast hSc
    calc
      _ ≤ ∑ i ∈ T, (80*(if i ∈ S then (1:ℝ) else 0)+80*(F (i+2)-F (i-2))) :=
        Finset.sum_le_sum (fun i hi => hpoint i)
      _ = 80*(∑ i ∈ T, if i ∈ S then (1:ℝ) else 0) +
          80*(∑ i ∈ T, (F (i+2)-F (i-2))) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      _ ≤ _ := by linarith
  have hc := window_linear_bound ha b F hF (-3*(k:ℝ)) 0
    (fun i => (windowF_bounds (ref_occ hL) k i).1)
    (fun i => (windowF_bounds (ref_occ hL) k i).2)
    (fun i j hij => (window_control (ref_dec hL) k i j hij).2)
    k 4 (by norm_num) hab
  have hsum' : (∑ᶠ i, (a (i+k)-a i)^2) - (∑ᶠ i, apr (m i)) -
      (∑ᶠ i, b i*(a (i+k)-a i)) ≤ 1760*(k:ℝ)+800 := by
    change (∑ᶠ i, ((a (i+k)-a i)^2-apr (m i)-b i*(a (i+k)-a i))) ≤ _ at hsum
    rw [finsum_sub_distrib hwp hb, finsum_sub_distrib hw hp] at hsum
    exact hsum
  have hc1 := (abs_le.mp hc).2
  change (∑ᶠ i, (a (i+k)-a i)^2) ≤ (∑ᶠ i, apr (m i)) +24*(k:ℝ)^2+1760*(k:ℝ)+800
  nlinarith

include ref_finite ref_occ ref_dec path_int in
set_option maxHeartbeats 800000 in
 theorem window_bounds (k : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 2 ≤ L →
    ∀ v, Path v →
      (∀ B : ℝ, 0 ≤ B → (∀ i, |v i-ref L i| ≤ B) →
        bias L k-C*B ≤ win (v-ref L) k) ∧
      (Good L v → win (v-ref L) k ≤ bias L k+C) := by
  refine ⟨10000*((k:ℝ)+1)^2, by positivity, ?_⟩
  intro L hL v hv
  have hLp : 0 < L := by linarith
  have hk : (0:ℝ) ≤ k := Nat.cast_nonneg k
  constructor
  · intro B hB hab
    have h := window_lower ref_finite ref_occ ref_dec path_int k L hLp v hv B hB hab
    have hc : 6*(k:ℝ)^2 ≤ 10000*((k:ℝ)+1)^2 := by nlinarith [sq_nonneg (k:ℝ)]
    have := mul_le_mul_of_nonneg_right hc hB
    linarith
  · intro hg
    have h := window_upper ref_finite ref_occ ref_dec path_int k L hLp v hv hg
    nlinarith [sq_nonneg (k:ℝ)]

end WindowBounds

end

section

/- 能量为 O(L) 的路径在除以 L 后一致靠近参考路径。 -/
lemma close_fin_sub {f g : ℤ → ℝ} (hf : (support f).Finite)
    (hg : (support g).Finite) : (support (f - g)).Finite := by
  apply (hf.union hg).subset
  intro i hi
  simp only [mem_support, Pi.sub_apply, Set.mem_union] at *
  by_contra h
  push Not at h
  exact hi (by simp [h.1, h.2])

lemma close_fin_abs {a : ℤ → ℝ} (ha : (support a).Finite) :
    (support (fun i => |a i|)).Finite := by
  simpa only [support, abs_ne_zero] using ha

lemma close_fin_win {a : ℤ → ℝ} (ha : (support a).Finite) (k : ℕ) :
    (support (fun i : ℤ => (a (i+k) - a i)^2)).Finite := by
  have hs : (support (fun i : ℤ => a (i+k))).Finite :=
    Set.Finite.preimage (fun x _ y _ h => add_right_cancel h) ha
  simpa only [support, Pi.sub_apply, ne_eq, sq_eq_zero_iff] using close_fin_sub hs ha

lemma close_sum_le {g : ℤ → ℝ} (hg : (support g).Finite)
    (hp : ∀ i, 0 ≤ g i) (s : Finset ℕ) (f : ℕ → ℤ) (hf : Injective f) :
    (∑ n ∈ s, g (f n)) ≤ ∑ᶠ i, g i := by
  classical
  rw [← (show (∑' i, g i) = ∑ᶠ i, g i from tsum_eq_finsum hg)]
  have hsum : Summable g := summable_of_hasFiniteSupport hg
  have h := hsum.sum_le_tsum
    (s.image f) (fun i _ => hp i)
  rwa [Finset.sum_image (fun x _ y _ h => hf h)] at h

lemma close_point (x y h : ℝ) (hh : 0 ≤ h) (hx : h ≤ |x|) :
    h^2 ≤ 4*h*|y| + 4*(y-x)^2 := by
  have ht : h ≤ |y| + |y-x| := by
    calc
      h ≤ |x| := hx
      _ = |y - (y-x)| := by congr 1; ring
      _ ≤ |y| + |y-x| := abs_sub _ _
  by_cases hy : h / 2 ≤ |y|
  · nlinarith [sq_nonneg (y-x), mul_nonneg hh (show 0 ≤ |y|-h/2 by linarith)]
  · have hd : h/2 ≤ |y-x| := by linarith
    have hs := mul_self_le_mul_self (by positivity : 0 ≤ h/2) hd
    simp only [← sq, sq_abs] at hs
    nlinarith [mul_nonneg hh (abs_nonneg y)]

lemma close_step {a : ℤ → ℝ} (hs : ∀ i, |a (i+1)-a i| ≤ 2)
    (i : ℤ) (n : ℕ) : |a (i+n)-a i| ≤ 2*n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := hs (i+n)
    have ht := abs_add_le (a (i+(n:ℤ)+1)-a (i+n)) (a (i+n)-a i)
    have he : a (i+(n:ℤ)+1)-a (i+n) + (a (i+n)-a i) =
        a (i+(n:ℤ)+1)-a i := by ring
    rw [he] at ht
    simpa only [Nat.cast_add, Nat.cast_one, mul_add, mul_one,
      add_assoc, add_comm, add_left_comm] using (le_trans ht (add_le_add h ih))

section
variable (cw_pos : ∀ k : ℕ, 1 / ((k:ℝ)+1)^2 ≤ cw (k+1))
variable (en_summable : ∀ {a : ℤ → ℝ}, (support a).Finite →
  Summable (fun k : ℕ => cw (k+1) * win a (k+1)))
include cw_pos en_summable

lemma close_rectangle {a : ℤ → ℝ} (ha : (support a).Finite)
    (i : ℤ) (m N : ℕ) :
    (∑ k ∈ range N, ∑ n ∈ range m,
      (a (i+n+(k+1 : ℕ))-a (i+n))^2) ≤ (N:ℝ)^2 * en a := by
  have hw : ∀ k, 0 ≤ win a k := fun k => finsum_nonneg (fun j => sq_nonneg _)
  have hc : ∀ k, 0 ≤ cw (k+1) := fun k => le_trans (by positivity) (cw_pos k)
  have hs : ∀ k ∈ range N, (∑ n ∈ range m,
      (a (i+n+(k+1 : ℕ))-a (i+n))^2) ≤
      (N:ℝ)^2 * (cw (k+1) * win a (k+1)) := by
    intro k hk
    have hkn : (k:ℝ)+1 ≤ N := by exact_mod_cast (show k+1 ≤ N from mem_range.mp hk)
    have hkpos : 0 < (k:ℝ)+1 := by positivity
    have hc1 : 1 ≤ cw (k+1) * ((k:ℝ)+1)^2 :=
      (div_le_iff₀ (sq_pos_of_pos hkpos)).mp (cw_pos k)
    have hsq : ((k:ℝ)+1)^2 ≤ (N:ℝ)^2 := by nlinarith
    have hc2 : 1 ≤ (N:ℝ)^2 * cw (k+1) := by
      have ht := mul_le_mul_of_nonneg_left hsq (hc k)
      nlinarith
    calc
      _ ≤ win a (k+1) := close_sum_le (close_fin_win ha (k+1))
        (fun j => sq_nonneg _) (range m) (fun n => i+n)
        (fun x y h => Nat.cast_injective (add_left_cancel h))
      _ ≤ (N:ℝ)^2 * (cw (k+1) * win a (k+1)) := by
        nlinarith [mul_le_mul_of_nonneg_right hc2 (hw (k+1))]
  calc
    _ ≤ ∑ k ∈ range N, (N:ℝ)^2 * (cw (k+1) * win a (k+1)) :=
      Finset.sum_le_sum hs
    _ = (N:ℝ)^2 * ∑ k ∈ range N, cw (k+1) * win a (k+1) := by rw [mul_sum]
    _ ≤ (N:ℝ)^2 * en a := mul_le_mul_of_nonneg_left
      ((en_summable ha).sum_le_tsum (range N)
        (fun k _ => mul_nonneg (hc k) (hw (k+1)))) (sq_nonneg _)

lemma close_peak {a : ℤ → ℝ} (ha : (support a).Finite)
    (i : ℤ) (m N : ℕ) (h B : ℝ) (hh : 0 ≤ h) (hN : 0 < N)
    (hb : (∑ᶠ j, |a j|) ≤ B)
    (hbig : 8*B ≤ (N:ℝ)*h)
    (hp : ∀ n ∈ range m, h ≤ |a (i+n)|) :
    (m:ℝ)*h^2 ≤ 8*(N:ℝ)*en a := by
  have hrow : ∀ n ∈ range m,
      (N:ℝ)*h^2 ≤ 4*h*B + 4*∑ k ∈ range N,
        (a (i+n+(k+1 : ℕ))-a (i+n))^2 := by
    intro n hn
    have hs := Finset.sum_le_sum (s := range N) (fun k _ =>
      close_point (a (i+n)) (a (i+n+(k+1 : ℕ))) h hh (hp n hn))
    have hb' : (∑ k ∈ range N, |a (i+n+(k+1 : ℕ))|) ≤ B := by
      apply le_trans (close_sum_le (close_fin_abs ha) (fun j => abs_nonneg _)
        (range N) (fun k => i+n+(k+1 : ℕ)) ?_) hb
      intro x y hxy
      exact Nat.add_right_cancel (Nat.cast_injective (add_left_cancel hxy))
    simp only [sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul] at hs
    nlinarith [mul_le_mul_of_nonneg_left hb' (show 0 ≤ 4*h by positivity)]
  have ht := Finset.sum_le_sum hrow
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul] at ht
  have he := close_rectangle cw_pos en_summable ha i m N
  rw [Finset.sum_comm] at he
  have hmn : 0 ≤ (m:ℝ)*h := by positivity
  have hhalf := mul_le_mul_of_nonneg_left hbig hmn
  have hN' : 0 < (N:ℝ) := by exact_mod_cast hN
  have hmain : (N:ℝ) * ((m:ℝ)*h^2) ≤ (N:ℝ) * (8*(N:ℝ)*en a) := by
    nlinarith
  exact (mul_le_mul_iff_right₀ hN').mp hmain
end

section
variable (ref_finite : ∀ {L : ℝ}, 0 < L → (support (ref L)).Finite)
variable (ref_pos : ∀ {L : ℝ}, 0 < L → ∀ i : ℤ, 0 ≤ ref L i)
variable (ref_occ : ∀ {L : ℝ}, 0 < L → ∀ i : ℤ, occ (ref L) i ∈ Set.Icc (0:ℝ) 1)
variable (ref_mass : ∀ {L : ℝ}, 0 < L → L^2 ≤ mass (ref L) ∧ mass (ref L) ≤ L^2+1)
variable (path_pos : ∀ {v : ℤ → ℝ}, Path v → ∀ i : ℤ, 0 ≤ v i)
variable (cw_pos : ∀ k : ℕ, 1 / ((k:ℝ)+1)^2 ≤ cw (k+1))
variable (en_summable : ∀ {a : ℤ → ℝ}, (support a).Finite →
  Summable (fun k : ℕ => cw (k+1) * win a (k+1)))
include ref_finite ref_pos ref_occ ref_mass path_pos cw_pos en_summable

theorem close_path (C ε : ℝ) (hc : 0 < C) (he : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ v, Path v → mass v = L^2 →
      en (v - ref L) ≤ C*L → ∀ i, |v i - ref L i| ≤ ε * L := by
  let t : ℝ := ε/4
  have ht : 0 < t := by dsimp [t]; positivity
  let M : ℝ := 12/t + 1
  have hM : 0 < M := by dsimp [M]; positivity
  have hMt : 12 ≤ M*t := by
    dsimp [M]
    rw [add_mul, div_mul_cancel₀ _ (ne_of_gt ht)]
    linarith
  filter_upwards [eventually_ge_atTop (max 1 (2*(M+1)*C/t^3+1))] with L hL0
  have hL1 : 1 ≤ L := le_trans (le_max_left _ _) hL0
  have hL : 0 < L := by linarith
  have hlarge : 2*(M+1)*C < L*t^3 := by
    apply (div_lt_iff₀ (pow_pos ht 3)).mp
    have := le_trans (le_max_right _ _) hL0
    linarith
  intro v hv hm hen i
  let a : ℤ → ℝ := v - ref L
  have ha : (support a).Finite := close_fin_sub hv.1 (ref_finite hL)
  have habs : (∑ᶠ j, |a j|) ≤ 3*L^2 := by
    have hf : (support (fun j => v j + ref L j)).Finite :=
      (hv.1.union (ref_finite hL)).subset (Function.support_add _ _)
    have hb : (∑ᶠ j, |a j|) ≤ ∑ᶠ j, (v j + ref L j) :=
      finsum_le_finsum' (close_fin_abs ha) hf (fun j => by
        dsimp [a]
        simpa only [abs_of_nonneg (path_pos hv j), abs_of_nonneg (ref_pos hL j)]
          using abs_sub (v j) (ref L j))
    rw [finsum_add_distrib hv.1 (ref_finite hL)] at hb
    change (∑ᶠ j, |a j|) ≤ mass v + mass (ref L) at hb
    have hr := (ref_mass hL).2
    rw [hm] at hb
    nlinarith
  have hstep : ∀ j, |a (j+1)-a j| ≤ 2 := by
    intro j
    have hr := ref_occ hL j
    rcases hv.2 j with hj | hj <;>
      simp only [occ, Set.mem_Icc] at hr hj <;>
      dsimp [a] <;> apply abs_le.mpr <;> constructor <;> linarith [hr.1, hr.2]
  by_contra hi
  have hi' : 4*t*L < |a i| := by dsimp [a, t]; push Not at hi; linarith
  let m : ℕ := ⌊t*L⌋₊ + 1
  let N : ℕ := ⌈M*L⌉₊
  have hmlo : t*L ≤ (m:ℝ) := by
    have h := Nat.lt_floor_add_one (t*L)
    dsimp [m]
    push_cast
    exact h.le
  have hNlo : M*L ≤ (N:ℝ) := Nat.le_ceil _
  have hNhi : (N:ℝ) ≤ (M+1)*L := by
    have h := Nat.ceil_lt_add_one (le_of_lt (mul_pos hM hL))
    change (N:ℝ) < M*L+1 at h
    nlinarith
  have hN : 0 < N := by
    have : 0 < (N:ℝ) := lt_of_lt_of_le (mul_pos hM hL) hNlo
    exact_mod_cast this
  have hbig : 8*(3*L^2) ≤ (N:ℝ)*(2*t*L) := by
    have h₁ := mul_le_mul_of_nonneg_right hNlo (show 0 ≤ 2*t*L by positivity)
    have h₂ := mul_le_mul_of_nonneg_right hMt (show 0 ≤ 2*L^2 by positivity)
    nlinarith
  have hp : ∀ n ∈ range m, 2*t*L ≤ |a (i+n)| := by
    intro n hn
    have hn' : n ≤ ⌊t*L⌋₊ := by simpa [m] using mem_range.mp hn
    have hnr : (n:ℝ) ≤ t*L := le_trans (by exact_mod_cast hn')
      (Nat.floor_le (le_of_lt (mul_pos ht hL)))
    have hs := close_step hstep i n
    have hab := abs_sub_abs_le_abs_sub (a i) (a (i+n))
    rw [abs_sub_comm (a i)] at hab
    linarith
  have hpk := close_peak cw_pos en_summable ha i m N (2*t*L) (3*L^2)
    (by positivity) hN habs hbig hp
  have hfinal : (4*t^3*L)*L^2 ≤ (8*(M+1)*C)*L^2 := by
    calc
      (4*t^3*L)*L^2 = (t*L)*(2*t*L)^2 := by ring
      _ ≤ (m:ℝ)*(2*t*L)^2 := mul_le_mul_of_nonneg_right hmlo (sq_nonneg _)
      _ ≤ 8*(N:ℝ)*en a := hpk
      _ ≤ 8*(N:ℝ)*(C*L) := mul_le_mul_of_nonneg_left hen (by positivity)
      _ ≤ 8*((M+1)*L)*(C*L) := by gcongr
      _ = (8*(M+1)*C)*L^2 := by ring
  have hcancel := (mul_le_mul_iff_left₀ (sq_pos_of_pos hL)).mp hfinal
  nlinarith
end

end

section

/- 先截断窗口长度，再用可和的权重一致控制尾项。 -/
set_option maxHeartbeats 800000 in
lemma series_support_bound (R M : ℝ) (hR : 0 ≤ R) (hM : 0 ≤ M)
    (k : ℕ) (f : ℤ → ℝ) (hf : ∀ i, f i ≤ M)
    (hz : ∀ i : ℤ, R ≤ |(i:ℝ)| → R ≤ |((i+(k:ℤ) : ℤ):ℝ)| → f i = 0) :
    (∑ᶠ i, f i) ≤ (4*R+6)*M := by
  classical
  let n : ℤ := ⌈R⌉
  let S : Finset ℤ := Finset.Icc (-n) n
  let T := S ∪ S.image (fun i => i-(k:ℤ))
  have hn : 0 ≤ n := Int.ceil_nonneg hR
  have hnR : (n:ℝ) < R+1 := Int.ceil_lt_add_one R
  have houtside (i : ℤ) (hi : i ∉ S) : R ≤ |(i:ℝ)| := by
    have hnR' : R ≤ (n:ℝ) := Int.le_ceil R
    have hi' : i < -n ∨ n < i := by
      simp only [S, Finset.mem_Icc] at hi
      omega
    rcases hi' with hi' | hi'
    · have : (i:ℝ) < -(n:ℝ) := by exact_mod_cast hi'
      exact hnR'.trans (by linarith [neg_le_abs (i:ℝ)])
    · have : (n:ℝ) < (i:ℝ) := by exact_mod_cast hi'
      exact hnR'.trans (by linarith [le_abs_self (i:ℝ)])
  have hsupport : Function.support f ⊆ (T : Set ℤ) := by
    intro i hi
    by_contra ht
    have hti : i ∉ S := fun h => ht (Finset.mem_union_left _ h)
    have htik : i+(k:ℤ) ∉ S := by
      intro h
      apply ht
      apply Finset.mem_union_right
      exact Finset.mem_image.mpr ⟨i+(k:ℤ), h, by omega⟩
    exact hi (hz i (houtside i hti) (houtside _ htik))
  have hcardS : (S.card:ℝ) = 2*(n:ℝ)+1 := by
    have := Int.card_Icc_of_le (a := -n) (b := n) (by omega)
    have hh : (S.card:ℤ) = 2*n+1 := by dsimp [S]; omega
    exact_mod_cast hh
  have hcardT : (T.card:ℝ) ≤ 4*R+6 := by
    have hcard : T.card ≤ S.card + S.card :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_image_le) _)
    have : (T.card:ℝ) ≤ (S.card:ℝ)+(S.card:ℝ) := by exact_mod_cast hcard
    linarith
  rw [finsum_eq_sum_of_support_subset f hsupport]
  calc
    ∑ i ∈ T, f i ≤ ∑ _i ∈ T, M := Finset.sum_le_sum fun i _ => hf i
    _ = (T.card:ℝ)*M := by simp
    _ ≤ (4*R+6)*M := mul_le_mul_of_nonneg_right hcardT hM

set_option maxHeartbeats 800000 in
lemma series_apr_bounds (x : ℝ) : 0 ≤ apr x ∧ apr x ≤ 1 := by
  have h0 := Int.fract_nonneg x
  have h1 := Int.fract_lt_one x
  unfold apr
  constructor
  · positivity
  · nlinarith [sq_nonneg (Int.fract x)]

set_option maxHeartbeats 800000 in
lemma series_bias_nonneg (L : ℝ) (k : ℕ) : 0 ≤ bias L k :=
  finsum_nonneg fun _i => (series_apr_bounds _).1

set_option maxHeartbeats 800000 in
lemma series_win_nonneg (v : ℤ → ℝ) (k : ℕ) : 0 ≤ win v k :=
  finsum_nonneg fun _i => sq_nonneg _

section
variable (ref_ref_zero : ∀ {L : ℝ}, 0 < L → ∀ i : ℤ, 2*L ≤ |(i:ℝ)| → ref L i = 0)

include ref_ref_zero in
set_option maxHeartbeats 800000 in
lemma series_bias_bound (L : ℝ) (hL : 2 ≤ L) (k : ℕ) : bias L k ≤ 30*L := by
  have h := series_support_bound (2*L) 1 (by linarith) (by norm_num) k
    (fun i => apr (ref L (i+k)-ref L i)) (fun i => (series_apr_bounds _).2) (by
      intro i hi hj
      rw [ref_ref_zero (L := L) (by linarith) i hi, ref_ref_zero (L := L) (by linarith) (i+k) hj]
      simp [apr])
  dsimp [bias] at *
  linarith

include ref_ref_zero in
set_option maxHeartbeats 800000 in
lemma series_good_bound (L : ℝ) (hL : 2 ≤ L) (v : ℤ → ℝ) (hv : Good L v)
    (k : ℕ) : win (v-ref L) k ≤ 2000*L := by
  have hz (i : ℤ) (hi : 2*L+3 ≤ |(i:ℝ)|) : (v-ref L) i = 0 := by
    simp only [Pi.sub_apply, hv.1 i hi, ref_ref_zero (L := L) (by linarith) i (by linarith), sub_self]
  have h := series_support_bound (2*L+3) 64 (by linarith) (by norm_num) k
    (fun i => ((v-ref L) (i+k)-(v-ref L) i)^2) (by
      intro i
      obtain ⟨ha,hb⟩ := abs_le.mp (hv.2.1 (i+k))
      obtain ⟨hc,hd⟩ := abs_le.mp (hv.2.1 i)
      simp only [Pi.sub_apply]
      nlinarith [sq_nonneg ((v (i+k)-ref L (i+k))-(v i-ref L i)-8),
        sq_nonneg ((v (i+k)-ref L (i+k))-(v i-ref L i)+8)]) (by
      intro i hi hj
      rw [hz i hi, hz (i+k) hj]
      norm_num)
  dsimp [win] at *
  linarith
end

section
variable (ref_cw_pos : ∀ k : ℕ, 1 / ((k:ℝ)+1)^2 ≤ cw (k+1))
include ref_cw_pos in
set_option maxHeartbeats 800000 in
lemma series_cw_nonneg (k : ℕ) : 0 ≤ cw (k+1) :=
  le_trans (by positivity) (ref_cw_pos k)
end

def series_bias (L : ℝ) : ℝ := ∑' k : ℕ, cw (k+1) * (bias L (k+1) / L)

section
variable
  (ref_ref_zero : ∀ {L : ℝ}, 0 < L → ∀ i : ℤ, 2*L ≤ |(i:ℝ)| → ref L i = 0)
  (ref_cw_pos : ∀ k : ℕ, 1 / ((k:ℝ)+1)^2 ≤ cw (k+1))
  (ref_cw_sum : HasSum (fun k : ℕ => cw (k+1)) (Real.log (2*Real.pi)))

include ref_ref_zero ref_cw_pos in
set_option maxHeartbeats 800000 in
lemma series_bias_term (L : ℝ) (hL : 2 ≤ L) (k : ℕ) :
    0 ≤ cw (k+1) * (bias L (k+1) / L) ∧
    cw (k+1) * (bias L (k+1) / L) ≤ cw (k+1)*30 := by
  have hp := series_cw_nonneg ref_cw_pos k
  constructor
  · exact mul_nonneg hp (div_nonneg (series_bias_nonneg _ _) (by linarith))
  · apply mul_le_mul_of_nonneg_left _ hp
    apply (div_le_iff₀ (by linarith : 0 < L)).mpr
    exact series_bias_bound ref_ref_zero L hL (k+1)

include ref_ref_zero ref_cw_pos ref_cw_sum in
set_option maxHeartbeats 800000 in
lemma series_bias_summable (L : ℝ) (hL : 2 ≤ L) :
    Summable (fun k : ℕ => cw (k+1) * (bias L (k+1) / L)) :=
  Summable.of_nonneg_of_le (fun k => (series_bias_term ref_ref_zero ref_cw_pos L hL k).1)
    (fun k => (series_bias_term ref_ref_zero ref_cw_pos L hL k).2)
    (ref_cw_sum.summable.mul_right 30)

include ref_ref_zero ref_cw_pos ref_cw_sum in
set_option maxHeartbeats 800000 in
lemma series_bias_limit
    (ref_bias_limit : ∀ k : ℕ, ∃ d : ℝ,
      Tendsto (fun L : ℝ => bias L k / L) atTop (𝓝 d)) :
    ∃ d : ℝ, Tendsto series_bias atTop (𝓝 d) := by
  choose d hd using ref_bias_limit
  refine ⟨∑' k : ℕ, cw (k+1)*d (k+1), ?_⟩
  apply tendsto_tsum_of_dominated_convergence (ref_cw_sum.summable.mul_right 30)
  · intro k
    exact (hd (k+1)).const_mul _
  · filter_upwards [eventually_ge_atTop (2:ℝ)] with L hL k
    rw [Real.norm_eq_abs, abs_of_nonneg (series_bias_term ref_ref_zero ref_cw_pos L hL k).1]
    exact (series_bias_term ref_ref_zero ref_cw_pos L hL k).2

include ref_ref_zero ref_cw_pos ref_cw_sum in
set_option maxHeartbeats 800000 in
lemma series_bias_truncate (L : ℝ) (hL : 2 ≤ L) (s : Finset ℕ) :
    (∑ k ∈ s, cw (k+1)*(bias L (k+1)/L)) ≤ series_bias L ∧
    series_bias L ≤ (∑ k ∈ s, cw (k+1)*(bias L (k+1)/L)) +
      (∑' k : ↑(s : Set ℕ)ᶜ, cw (k.val+1))*30 := by
  have hs := series_bias_summable ref_ref_zero ref_cw_pos ref_cw_sum L hL
  constructor
  · exact hs.sum_le_tsum s (fun k _ => (series_bias_term ref_ref_zero ref_cw_pos L hL k).1)
  · have ht : (∑' k : ↑(s : Set ℕ)ᶜ, cw (k.val+1)*(bias L (k.val+1)/L)) ≤
        ∑' k : ↑(s : Set ℕ)ᶜ, cw (k.val+1)*30 := by
      apply (hs.subtype ((s : Set ℕ)ᶜ)).tsum_le_tsum
      · intro k
        exact (series_bias_term ref_ref_zero ref_cw_pos L hL k.val).2
      · exact (ref_cw_sum.summable.subtype ((s : Set ℕ)ᶜ)).mul_right 30
    rw [tsum_mul_right] at ht
    have he := hs.sum_add_tsum_compl (s := s)
    dsimp [series_bias]
    linarith
end

section
variable
  (ref_ref_zero : ∀ {L : ℝ}, 0 < L → ∀ i : ℤ, 2*L ≤ |(i:ℝ)| → ref L i = 0)
  (ref_ref_finite : ∀ {L : ℝ}, 0 < L → (Function.support (ref L)).Finite)
  (ref_cw_pos : ∀ k : ℕ, 1 / ((k:ℝ)+1)^2 ≤ cw (k+1))
  (ref_cw_sum : HasSum (fun k : ℕ => cw (k+1)) (Real.log (2*Real.pi)))
  (ref_en_summable : ∀ {a : ℤ → ℝ}, (Function.support a).Finite →
    Summable (fun k : ℕ => cw (k+1) * win a (k+1)))

include ref_ref_finite ref_en_summable in
set_option maxHeartbeats 800000 in
lemma series_en_summable {L : ℝ} (hL : 0 < L) {v : ℤ → ℝ} (hv : Path v) :
    Summable (fun k : ℕ => cw (k+1) * (win (v-ref L) (k+1)/L)) := by
  have hs : (Function.support (v-ref L)).Finite := by
    apply (hv.1.union (ref_ref_finite hL)).subset
    intro i hi
    by_contra h
    simp only [Set.mem_union, Function.mem_support, not_or, not_not] at h
    exact hi (by simp [Pi.sub_apply, h.1, h.2])
  simpa only [mul_div_assoc] using (ref_en_summable hs).div_const L

include ref_ref_zero ref_ref_finite ref_cw_pos ref_cw_sum ref_en_summable in
set_option maxHeartbeats 800000 in
lemma series_en_truncate (L : ℝ) (hL : 2 ≤ L) (v : ℤ → ℝ) (hv : Path v)
    (s : Finset ℕ) :
    (∑ k ∈ s, cw (k+1)*(win (v-ref L) (k+1)/L)) ≤ en (v-ref L)/L ∧
    (Good L v → en (v-ref L)/L ≤
      (∑ k ∈ s, cw (k+1)*(win (v-ref L) (k+1)/L)) +
        (∑' k : ↑(s : Set ℕ)ᶜ, cw (k.val+1))*2000) := by
  have hLp : 0 < L := by linarith
  have hs := series_en_summable ref_ref_finite ref_en_summable hLp hv
  have he : en (v-ref L)/L = ∑' k : ℕ, cw (k+1)*(win (v-ref L) (k+1)/L) := by
    simp only [en, ← mul_div_assoc, tsum_div_const]
  rw [he]
  constructor
  · exact hs.sum_le_tsum s (fun k _ => mul_nonneg (series_cw_nonneg ref_cw_pos k)
      (div_nonneg (series_win_nonneg _ _) hLp.le))
  · intro hg
    have ht : (∑' k : ↑(s : Set ℕ)ᶜ, cw (k.val+1)*(win (v-ref L) (k.val+1)/L)) ≤
        ∑' k : ↑(s : Set ℕ)ᶜ, cw (k.val+1)*2000 := by
      apply (hs.subtype ((s : Set ℕ)ᶜ)).tsum_le_tsum
      · intro k
        exact mul_le_mul_of_nonneg_left ((div_le_iff₀ hLp).mpr
          (series_good_bound ref_ref_zero L hL v hg (k.val+1)))
          (series_cw_nonneg ref_cw_pos k.val)
      · exact (ref_cw_sum.summable.subtype ((s : Set ℕ)ᶜ)).mul_right 2000
    rw [tsum_mul_right] at ht
    have he' := hs.sum_add_tsum_compl (s := s)
    linarith
end

section
variable
  (ref_cw_pos : ∀ k : ℕ, 1 / ((k:ℝ)+1)^2 ≤ cw (k+1))
  (ref_window_bounds : ∀ k : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 2 ≤ L →
    ∀ v, Path v →
      (∀ B : ℝ, 0 ≤ B → (∀ i, |v i-ref L i| ≤ B) →
        bias L k-C*B ≤ win (v-ref L) k) ∧
      (Good L v → win (v-ref L) k ≤ bias L k+C))

include ref_cw_pos ref_window_bounds in
set_option maxHeartbeats 800000 in
lemma series_window_sum (s : Finset ℕ) : ∃ D : ℝ, 0 ≤ D ∧
    ∀ L : ℝ, 2 ≤ L → ∀ v, Path v →
      (∀ B : ℝ, 0 ≤ B → (∀ i, |v i-ref L i| ≤ B) →
        (∑ k ∈ s, cw (k+1)*(bias L (k+1)/L))-D*(B/L) ≤
          ∑ k ∈ s, cw (k+1)*(win (v-ref L) (k+1)/L)) ∧
      (Good L v → (∑ k ∈ s, cw (k+1)*(win (v-ref L) (k+1)/L)) ≤
        (∑ k ∈ s, cw (k+1)*(bias L (k+1)/L))+D/L) := by
  choose K hK hwindow using ref_window_bounds
  let D : ℝ := ∑ k ∈ s, cw (k+1)*K (k+1)
  refine ⟨D, Finset.sum_nonneg (fun k _ =>
    mul_nonneg (series_cw_nonneg ref_cw_pos k) (hK (k+1)).le), ?_⟩
  intro L hL v hv
  have hp : 0 < L := by linarith
  constructor
  · intro B hB hclose
    calc
      _ = ∑ k ∈ s, cw (k+1)*((bias L (k+1)-K (k+1)*B)/L) := by
        simp only [sub_div, mul_sub, Finset.sum_sub_distrib]
        congr 1
        dsimp [D]
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro k hk
        ring
      _ ≤ _ := Finset.sum_le_sum fun k hk =>
        mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right ((hwindow (k+1) L hL v hv).1 B hB hclose) hp.le)
          (series_cw_nonneg ref_cw_pos k)
  · intro hg
    calc
      _ ≤ ∑ k ∈ s, cw (k+1)*((bias L (k+1)+K (k+1))/L) :=
        Finset.sum_le_sum fun k hk =>
          mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right ((hwindow (k+1) L hL v hv).2 hg) hp.le)
            (series_cw_nonneg ref_cw_pos k)
      _ = _ := by simp only [D, add_div, mul_add, Finset.sum_add_distrib,
        Finset.sum_div, mul_div_assoc]
end

section
variable
  (ref_ref_zero : ∀ {L : ℝ}, 0 < L → ∀ i : ℤ, 2*L ≤ |(i:ℝ)| → ref L i = 0)
  (ref_ref_finite : ∀ {L : ℝ}, 0 < L → (Function.support (ref L)).Finite)
  (ref_cw_pos : ∀ k : ℕ, 1 / ((k:ℝ)+1)^2 ≤ cw (k+1))
  (ref_cw_sum : HasSum (fun k : ℕ => cw (k+1)) (Real.log (2*Real.pi)))
  (ref_en_summable : ∀ {a : ℤ → ℝ}, (Function.support a).Finite →
    Summable (fun k : ℕ => cw (k+1) * win a (k+1)))
  (ref_window_bounds : ∀ k : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 2 ≤ L →
    ∀ v, Path v →
      (∀ B : ℝ, 0 ≤ B → (∀ i, |v i-ref L i| ≤ B) →
        bias L k-C*B ≤ win (v-ref L) k) ∧
      (Good L v → win (v-ref L) k ≤ bias L k+C))
  (ref_close_path : ∀ C ε : ℝ, 0 < C → 0 < ε →
    ∀ᶠ L : ℝ in atTop, ∀ v, Path v → mass v = L^2 →
      en (v-ref L) ≤ C*L → ∀ i, |v i-ref L i| ≤ ε*L)

include ref_ref_zero ref_ref_finite ref_cw_pos ref_cw_sum ref_en_summable
  ref_window_bounds ref_close_path in
set_option maxHeartbeats 800000 in
lemma series_energy_compare (C ε : ℝ) (hc : 0 < C) (he : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ v, Path v → mass v = L^2 →
      (en (v-ref L) ≤ C*L → series_bias L-ε ≤ en (v-ref L)/L) ∧
      (Good L v → en (v-ref L)/L ≤ series_bias L+ε) := by
  classical
  have hcwt : Tendsto (fun s : Finset ℕ => ∑ k ∈ s, cw (k+1)) atTop
      (𝓝 (Real.log (2*Real.pi))) := ref_cw_sum
  obtain ⟨s,hs⟩ := ((tendsto_order.1 hcwt).1
    (Real.log (2*Real.pi)-ε/8000) (by linarith)).exists
  have htail : (∑' k : ↑(s : Set ℕ)ᶜ, cw (k.val+1)) < ε/8000 := by
    have ht := ref_cw_sum.summable.sum_add_tsum_compl (s := s)
    rw [ref_cw_sum.tsum_eq] at ht
    linarith
  obtain ⟨D,hD,hwindow⟩ := series_window_sum ref_cw_pos ref_window_bounds s
  let δ := ε/(4*(D+1))
  have hd : 0 < δ := by dsimp [δ]; positivity
  have hde : D*δ < ε/4 := by
    have : D/(D+1) < (1:ℝ) := (div_lt_one (by linarith)).2 (by linarith)
    dsimp [δ]
    have := mul_lt_mul_of_pos_left this (by positivity : 0 < ε/4)
    nlinarith [show D*(ε/(4*(D+1))) = (ε/4)*(D/(D+1)) by
      field_simp]
  filter_upwards [eventually_ge_atTop (2:ℝ),
    eventually_ge_atTop (4*D/ε+1), ref_close_path C δ hc hd] with L hL hlarge hclose
  intro v hv hm
  have hp : 0 < L := by linarith
  have hDdiv : D/L < ε/4 := by
    apply (div_lt_iff₀ hp).2
    have ht := (div_le_iff₀ he).1 (show 4*D/ε ≤ L-1 by linarith)
    nlinarith
  obtain ⟨hb0,hb1⟩ := series_bias_truncate ref_ref_zero ref_cw_pos ref_cw_sum L hL s
  obtain ⟨hw0,hw1⟩ := series_en_truncate ref_ref_zero ref_ref_finite ref_cw_pos
    ref_cw_sum ref_en_summable L hL v hv s
  obtain ⟨hlow,hup⟩ := hwindow L hL v hv
  constructor
  · intro henergy
    have h := hlow (δ*L) (mul_nonneg hd.le hp.le) (hclose v hv hm henergy)
    have hcancel : δ*L/L = δ := mul_div_cancel_right₀ δ hp.ne'
    rw [hcancel] at h
    linarith
  · intro hg
    have h := hup hg
    have h' := hw1 hg
    linarith

include ref_ref_zero ref_ref_finite ref_cw_pos ref_cw_sum ref_en_summable
  ref_window_bounds ref_close_path in
set_option maxHeartbeats 800000 in
theorem energy_limit
    (ref_bias_limit : ∀ k : ℕ, ∃ d : ℝ,
      Tendsto (fun L : ℝ => bias L k / L) atTop (𝓝 d)) :
    ∃ d : ℝ, ∀ C ε : ℝ, 0 < C → 0 < ε →
      ∀ᶠ L : ℝ in atTop, ∀ v, Path v → mass v = L^2 →
        (en (v-ref L) ≤ C*L → (d-ε)*L ≤ en (v-ref L)) ∧
        (Good L v → en (v-ref L) ≤ (d+ε)*L) := by
  obtain ⟨d,hd⟩ := series_bias_limit ref_ref_zero ref_cw_pos ref_cw_sum ref_bias_limit
  refine ⟨d, ?_⟩
  intro C ε hc he
  have hε : 0 < ε/2 := by positivity
  have hl := (tendsto_order.1 hd).1 (d-ε/2) (by linarith)
  have hu := (tendsto_order.1 hd).2 (d+ε/2) (by linarith)
  filter_upwards [eventually_ge_atTop (2:ℝ), hl, hu,
    series_energy_compare ref_ref_zero ref_ref_finite ref_cw_pos ref_cw_sum
      ref_en_summable ref_window_bounds ref_close_path C (ε/2) hc hε] with L hL hlo hup hcomp
  intro v hv hm
  obtain ⟨hlow,hhigh⟩ := hcomp v hv hm
  have hp : 0 < L := by linarith
  constructor
  · intro hev
    apply (le_div_iff₀ hp).mp
    have := hlow hev
    linarith
  · intro hg
    apply (div_le_iff₀ hp).mp
    have := hhigh hg
    linarith
end

end

section

/- 把势函数估计与窗口能量合并，得到钩长对数的双边估计。 -/
def transferR (L : ℝ) (v : ℤ → ℝ) : ℝ := ∑ᶠ i, curv v i * remP L i

section
variable (quad_curv : ∀ (f : ℤ → ℝ) (i : ℤ),
  curv f i = quadD f i + if i = 0 then 1 else 0)
variable (quad_finite_D : ∀ {f : ℤ → ℝ}, HasFiniteSupport f → HasFiniteSupport (quadD f))
variable (quad_finite_curv : ∀ {f : ℤ → ℝ}, HasFiniteSupport f → HasFiniteSupport (curv f))
variable (quad_sbp : ∀ {f : ℤ → ℝ}, HasFiniteSupport f → ∀ a : ℤ → ℝ,
  (∑ᶠ i, quadD f i * a i) = ∑ᶠ i, f i * quadD a i)

include quad_curv quad_finite_D quad_sbp in
theorem transfer_sbp {v : ℤ → ℝ} (hv : HasFiniteSupport v) (a : ℤ → ℝ) :
    (∑ᶠ i, curv v i * a i) = (∑ᶠ i, v i * quadD a i) + a 0 := by
  have hd : HasFiniteSupport (fun i : ℤ => (if i = 0 then (1:ℝ) else 0) * a i) := by
    apply Set.Finite.subset (Set.finite_singleton 0)
    intro i hi
    by_contra h
    simp only [Set.mem_singleton_iff] at h
    simp [Function.mem_support, h] at hi
  simp_rw [quad_curv, add_mul]
  have hda : HasFiniteSupport (fun i => quadD v i * a i) := (quad_finite_D hv).mul_left a
  rw [finsum_add_distrib hda hd, quad_sbp hv]
  congr 1
  rw [finsum_eq_single _ 0 (by intro i hi; simp [hi])]
  simp

include quad_curv quad_finite_D quad_sbp quad_finite_curv in
theorem transfer_pot {v : ℤ → ℝ} (hv : HasFiniteSupport v) (L : ℝ) :
    (∑ᶠ i, curv v i * pot L i) =
      (mass v + L^2) * Real.log L - L^2 + transferR L v := by
  let a : ℤ → ℝ := fun i => (((i:ℝ)^2 / 2 + L^2) * Real.log L - L^2)
  have hd (i : ℤ) : quadD a i = Real.log L := by
    dsimp [quadD, a]
    push_cast
    ring
  have ha : a 0 = L^2 * Real.log L - L^2 := by simp [a]
  have hs := transfer_sbp quad_curv quad_finite_D quad_sbp hv a
  simp_rw [hd] at hs
  rw [← finsum_mul, ha] at hs
  have he (i : ℤ) : pot L i = a i + remP L i := by
    dsimp [a, remP]
    ring
  simp_rw [he, mul_add]
  have hca : HasFiniteSupport (fun i => curv v i * a i) := (quad_finite_curv hv).mul_left a
  have hcr : HasFiniteSupport (fun i => curv v i * remP L i) :=
    (quad_finite_curv hv).mul_left (fun i => remP L i)
  rw [finsum_add_distrib hca hcr, hs]
  dsimp [mass, transferR]
  ring

theorem transfer_convex_D {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f) (i : ℤ) :
    0 ≤ quadD (fun j : ℤ => f j) i := by
  have hc := hf.2
  have h := hc (x := (i:ℝ)-1) (Set.mem_univ _)
    (y := (i:ℝ)+1) (Set.mem_univ _)
    (a := (1/2:ℝ)) (b := (1/2:ℝ)) (by norm_num) (by norm_num) (by norm_num)
  simp only [smul_eq_mul] at h
  rw [show (1/2:ℝ)*((i:ℝ)-1)+(1/2:ℝ)*((i:ℝ)+1) = i by ring] at h
  dsimp [quadD]
  push_cast
  linarith

include quad_curv quad_finite_D quad_sbp in
theorem transfer_rem_nonneg {v : ℤ → ℝ} (hv : HasFiniteSupport v)
    (hp : ∀ i, 0 ≤ v i) {L : ℝ} (hl : 0 < L)
    (hc : ConvexOn ℝ Set.univ (remP L))
    (hz : ∀ x, |x| ≤ 2*L → remP L x = 0) : 0 ≤ transferR L v := by
  unfold transferR
  rw [transfer_sbp quad_curv quad_finite_D quad_sbp hv]
  have h0 : remP L 0 = 0 := hz 0 (by simpa using (by linarith : 0 ≤ 2*L))
  simp only [Int.cast_zero, h0, add_zero]
  exact finsum_nonneg (fun i => mul_nonneg (hp i) (transfer_convex_D hc i))

theorem transfer_path_occ {v : ℤ → ℝ} (hv : Path v) (i : ℤ) :
    occ v i ∈ Set.Icc (0:ℝ) 1 := by
  rcases hv.2 i with h | h <;> simp [h]

theorem transfer_curv_abs {v : ℤ → ℝ}
    (hv : ∀ i, occ v i ∈ Set.Icc (0:ℝ) 1) (i : ℤ) : |curv v i| ≤ 1 := by
  have h := hv i
  have h' := hv (i-1)
  rw [curv, abs_le]
  constructor <;> linarith [h.1, h.2, h'.1, h'.2]

include quad_curv in
theorem transfer_curv_zero {v : ℤ → ℝ} {R : ℝ} (hR : 0 < R)
    (hv : Width v R) (i : ℤ) (hi : R+1 ≤ |(i:ℝ)|) : curv v i = 0 := by
  have h0 : v i = 0 := hv i (by linarith)
  have hm : v (i-1) = 0 := by
    apply hv
    push_cast
    rcases le_total 0 (i:ℝ) with h | h
    · rw [abs_of_nonneg h] at hi
      rw [abs_of_nonneg (by linarith : 0 ≤ (i:ℝ)-1)]
      linarith
    · rw [abs_of_nonpos h] at hi
      rw [abs_of_nonpos (by linarith : (i:ℝ)-1 ≤ 0)]
      linarith
  have hp : v (i+1) = 0 := by
    apply hv
    push_cast
    rcases le_total 0 (i:ℝ) with h | h
    · rw [abs_of_nonneg h] at hi
      rw [abs_of_nonneg (by linarith : 0 ≤ (i:ℝ)+1)]
      linarith
    · rw [abs_of_nonpos h] at hi
      rw [abs_of_nonpos (by linarith : (i:ℝ)+1 ≤ 0)]
      linarith
  have hn : i ≠ 0 := by intro h; subst i; norm_num at hi; linarith
  simp [quad_curv, quadD, h0, hm, hp, hn]

def transferEdge (L : ℝ) : Finset ℤ :=
  Finset.Icc ⌊2*L⌋ (⌊2*L⌋+5) ∪ Finset.Icc (-⌊2*L⌋-5) (-⌊2*L⌋)

theorem transfer_edge_card (L : ℝ) : (transferEdge L).card ≤ 12 := by
  unfold transferEdge
  calc
    _ ≤ (Finset.Icc ⌊2*L⌋ (⌊2*L⌋+5)).card +
        (Finset.Icc (-⌊2*L⌋-5) (-⌊2*L⌋)).card := Finset.card_union_le _ _
    _ = 12 := by rw [Int.card_Icc, Int.card_Icc]; omega

theorem transfer_edge_mem {L : ℝ} {i : ℤ}
    (hi : 2*L < |(i:ℝ)|) (hj : |(i:ℝ)| < 2*L+4) : i ∈ transferEdge L := by
  have hf := Int.floor_le (2*L)
  have hg := Int.lt_floor_add_one (2*L)
  rw [transferEdge, Finset.mem_union, Finset.mem_Icc, Finset.mem_Icc]
  rcases le_total 0 (i:ℝ) with h | h
  · rw [abs_of_nonneg h] at hi hj
    left
    constructor
    · exact_mod_cast (show (⌊2*L⌋:ℝ) ≤ (i:ℝ) by linarith)
    · exact_mod_cast (show (i:ℝ) ≤ (⌊2*L⌋:ℝ)+5 by linarith)
  · rw [abs_of_nonpos h] at hi hj
    right
    constructor
    · exact_mod_cast (show -(⌊2*L⌋:ℝ)-5 ≤ (i:ℝ) by linarith)
    · exact_mod_cast (show (i:ℝ) ≤ -(⌊2*L⌋:ℝ) by linarith)

include quad_curv in
theorem transfer_rem_bound {v : ℤ → ℝ} {L d : ℝ} (hl : 2 ≤ L)
    (hv : Width v (2*L+3)) (ho : ∀ i, occ v i ∈ Set.Icc (0:ℝ) 1)
    (hd : 0 ≤ d) (hz : ∀ x, |x| ≤ 2*L → remP L x = 0)
    (he : ∀ x, |x| ≤ 2*L+5 → |remP L x| ≤ d*L) :
    |transferR L v| ≤ 12*d*L := by
  classical
  have hs : Function.support (fun i : ℤ => curv v i * remP L i) ⊆ transferEdge L := by
    intro i hi
    have hn : curv v i * remP L i ≠ 0 := hi
    apply transfer_edge_mem
    · by_contra h
      exact hn (by rw [hz i (le_of_not_gt h), mul_zero])
    · by_contra h
      have hc := transfer_curv_zero quad_curv (by linarith : 0 < 2*L+3) hv i
        (by linarith [le_of_not_gt h] : (2*L+3)+1 ≤ |(i:ℝ)|)
      exact hn (by rw [hc, zero_mul])
  unfold transferR
  rw [finsum_eq_sum_of_support_subset _ hs]
  calc
    _ ≤ ∑ i ∈ transferEdge L, |curv v i * remP L i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ transferEdge L, d*L := by
      apply Finset.sum_le_sum
      intro i hi
      by_cases hh : |(i:ℝ)| ≤ 2*L+5
      · rw [abs_mul]
        exact (mul_le_mul_of_nonneg_right (transfer_curv_abs ho i) (abs_nonneg _)).trans
          (by simpa using he i hh)
      · have hc := transfer_curv_zero quad_curv (by linarith : 0 < 2*L+3) hv i
          (by linarith [lt_of_not_ge hh] : (2*L+3)+1 ≤ |(i:ℝ)|)
        rw [hc, zero_mul, abs_zero]
        exact mul_nonneg hd (by linarith)
    _ ≤ 12*d*L := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      have hc : ((transferEdge L).card:ℝ) ≤ 12 := by exact_mod_cast transfer_edge_card L
      nlinarith [mul_nonneg hd (show 0 ≤ L by linarith)]

theorem transfer_log_small (C e : ℝ) (hC : 0 < C) (he : 0 < e) :
    ∀ᶠ L : ℝ in atTop, C * Real.log L ≤ e*L := by
  have hh := Real.isLittleO_log_id_atTop.bound (div_pos he hC)
  filter_upwards [hh, eventually_ge_atTop (2:ℝ)] with L h hL
  have hlog : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
  simp only [Real.norm_eq_abs, id_eq, abs_of_nonneg hlog,
    abs_of_nonneg (show 0 ≤ L by linarith)] at h
  calc
    C * Real.log L ≤ C * (e/C*L) := mul_le_mul_of_nonneg_left h hC.le
    _ = e*L := by field_simp

variable (field_close : ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 2 ≤ L → ∀ v : ℤ → ℝ,
  Width v (4 * L^2) → (∀ i, occ v i ∈ Set.Icc (0:ℝ) 1) →
  |pair v (ref L) - ∑ᶠ i, curv v i * pot L i| ≤ C * Real.log L)
variable (edge_small : ∀ ε : ℝ, 0 < ε → ∀ᶠ L : ℝ in atTop,
  ∀ x : ℝ, |x| ≤ 2*L+5 → |remP L x| ≤ ε*L)
variable (pot_rem : ∀ {L : ℝ}, 0 < L →
  ConvexOn ℝ Set.univ (remP L) ∧ ∀ x, |x| ≤ 2*L → remP L x = 0)
variable (hook_pair : ∀ {v : ℤ → ℝ}, Path v → 2 * hooks v = pair v v)
variable (quad_en : ∀ {v w : ℤ → ℝ}, (Function.support v).Finite →
  (Function.support w).Finite → pair v v - 2 * pair v w + pair w w = en (v-w))
variable (ref_zero : ∀ {L : ℝ}, 0 < L → ∀ i : ℤ, 2*L ≤ |(i:ℝ)| → ref L i = 0)
variable (ref_finite : ∀ {L : ℝ}, 0 < L → (Function.support (ref L)).Finite)
variable (ref_pos : ∀ {L : ℝ}, 0 < L → ∀ i : ℤ, 0 ≤ ref L i)
variable (ref_occ : ∀ {L : ℝ}, 0 < L → ∀ i : ℤ, occ (ref L) i ∈ Set.Icc (0:ℝ) 1)
variable (ref_mass : ∀ {L : ℝ}, 0 < L → L^2 ≤ mass (ref L) ∧ mass (ref L) ≤ L^2 + 1)
variable (path_pos : ∀ {v : ℤ → ℝ}, Path v → ∀ i : ℤ, 0 ≤ v i)
variable (path_width : ∀ {v : ℤ → ℝ}, Path v → Width v (mass v))

include quad_curv quad_finite_D quad_finite_curv quad_sbp
  field_close edge_small pot_rem hook_pair quad_en ref_zero ref_finite
  ref_pos ref_occ ref_mass path_pos path_width in
theorem hook_asymp (ε : ℝ) (he : 0 < ε) : ∀ᶠ L : ℝ in atTop,
    ∀ v, Path v → mass v = L^2 →
      en (v-ref L) - ε*L ≤ 2*hooks v - (2*L^2*Real.log L-L^2) ∧
      (Good L v → 2*hooks v - (2*L^2*Real.log L-L^2) ≤ en (v-ref L) + ε*L) := by
  obtain ⟨C, hC, hfield⟩ := field_close
  have hd : 0 < ε/100 := by positivity
  have hlogsmall := transfer_log_small (3*C+1) (ε/2) (by positivity) (by positivity)
  filter_upwards [eventually_ge_atTop (2:ℝ), edge_small (ε/100) hd, hlogsmall]
    with L hL hedge hsmall
  intro v hv hm
  have hl : 0 < L := by linarith
  have hlog : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
  have hrf := ref_finite hl
  have hrw : Width (ref L) (2*L+3) := by
    intro i hi
    exact ref_zero hl i (by linarith)
  have hrw4 : Width (ref L) (4*L^2) := by
    intro i hi
    apply ref_zero hl i
    nlinarith
  have hvw4 : Width v (4*L^2) := by
    intro i hi
    apply path_width hv i
    rw [hm]
    nlinarith [sq_nonneg L]
  have hvf := hfield L hL v hvw4 (transfer_path_occ hv)
  have hrrf := hfield L hL (ref L) hrw4 (ref_occ hl)
  have hpotv := transfer_pot quad_curv quad_finite_D quad_finite_curv quad_sbp hv.1 L
  have hpotr := transfer_pot quad_curv quad_finite_D quad_finite_curv quad_sbp hrf L
  rw [hpotv, hm] at hvf
  rw [hpotr] at hrrf
  have hrem := pot_rem hl
  have hrv := transfer_rem_nonneg quad_curv quad_finite_D quad_sbp hv.1
    (path_pos hv) hl hrem.1 hrem.2
  have hrr := transfer_rem_nonneg quad_curv quad_finite_D quad_sbp hrf
    (ref_pos hl) hl hrem.1 hrem.2
  have hrrb := transfer_rem_bound quad_curv hL hrw (ref_occ hl) hd.le hrem.2 hedge
  have hmass := ref_mass hl
  have hmass0 : 0 ≤ (mass (ref L)-L^2)*Real.log L :=
    mul_nonneg (by linarith [hmass.1]) hlog
  have hmass1 : (mass (ref L)-L^2)*Real.log L ≤ Real.log L := by
    nlinarith [mul_le_mul_of_nonneg_right (show mass (ref L)-L^2 ≤ 1 by linarith [hmass.2]) hlog]
  have hen := quad_en hv.1 hrf
  have hhook := hook_pair hv
  have hvlo := (abs_le.mp hvf).1
  have hvhi := (abs_le.mp hvf).2
  have hrlo := (abs_le.mp hrrf).1
  have hrhi := (abs_le.mp hrrf).2
  have hrrhi := (abs_le.mp hrrb).2
  constructor
  · nlinarith
  · intro hg
    have hrvb := transfer_rem_bound quad_curv hL hg.1 (transfer_path_occ hv)
      hd.le hrem.2 hedge
    have hrvhi := (abs_le.mp hrvb).2
    nlinarith

end

end

section

/- 按普通图和加倍图各自的归一化方式取极限。 -/
def leading (L : ℝ) := 2*L^2*Real.log L-L^2

theorem stir_err :
    Tendsto (fun n : ℕ => (Real.log (n.factorial : ℝ) - leading (√(n:ℝ))) / √(n:ℝ))
      atTop (𝓝 0) := by
  have hs : Tendsto (fun n : ℕ => √(n:ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hl : Tendsto (fun n : ℕ => log (√(n:ℝ)) / √(n:ℝ)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hs
  have h := (((Stirling.tendsto_stirlingSeq_sqrt_pi.log (by positivity)).add_const
    (Real.log 2 / 2)).div_atTop hs).add hl
  rw [add_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  dsimp [leading]
  rw [Stirling.log_stirlingSeq_formula, Real.log_div (by positivity) (by positivity),
    Real.log_exp, Real.log_mul (by norm_num) (by positivity), Real.sq_sqrt (by positivity),
    Real.log_sqrt (by positivity)]
  ring

theorem leading_double (n : ℕ) :
    leading (√(2*(n:ℝ))) = 2 * leading (√(n:ℝ)) + 2*n*log 2 := by
  rcases eq_or_ne n 0 with h|h
  · simp [h, leading]
  unfold leading
  rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
    Real.log_sqrt (by positivity), Real.log_sqrt (by positivity),
    Real.log_mul (by positivity) (by positivity)]
  ring

section
variable (ord_min : ∀ n : ℕ, (∃ v, Path v ∧ mass v = n ∧ hooks v = oh n) ∧ ∀ v, Path v → mass v = n → oh n ≤ hooks v)
variable (strict_min : ∀ n : ℕ, (∃ s : Finset ℕ, (∀ a ∈ s, 0 < a) ∧ (∑ a ∈ s, a) = n ∧ hooks (dbl s) = 2 * sh n + s.card * Real.log 2) ∧ ∀ s : Finset ℕ, (∀ a ∈ s, 0 < a) → (∑ a ∈ s, a) = n → 2 * sh n + s.card * Real.log 2 ≤ hooks (dbl s))
variable (dbl_path : ∀ (s : Finset ℕ), (∀ a ∈ s, 0 < a) → Path (dbl s) ∧ mass (dbl s) = 2 * (∑ a ∈ s, (a:ℝ)) ∧ dbl s 0 = s.card)
variable (ord_sum_le_mass : ∀ {v : ℤ → ℝ}, Path v → ∀ (s : Finset ℤ), ∑ i ∈ s, v i ≤ mass v)
variable (round_ray : ∀ {L : ℝ}, 2 ≤ L → ∀ n : ℕ, 2*(n:ℝ) ≤ L^2 → L^2 ≤ 2*(n:ℝ)+1 → ∃ q, RayOK L n q)
variable (lift_ray : ∀ {L : ℝ}, 2 ≤ L → ∀ {n : ℕ} {q : ℕ → ℕ}, RayOK L n q → ∃ s : Finset ℕ, (∀ a ∈ s, 0 < a) ∧ (∑ a ∈ s, a) = n ∧ Good L (dbl s) ∧ ∃ v, Path v ∧ mass v = 2*(n:ℝ)+1 ∧ Good L v)
variable (ref_center : ∀ {L : ℝ}, 0 < L → ref L 0 = 2*L/Real.pi)
variable (close_path : ∀ (C ε : ℝ), 0 < C → 0 < ε → ∀ᶠ L : ℝ in atTop, ∀ v, Path v → mass v = L^2 → en (v - ref L) ≤ C*L → ∀ i, |v i - ref L i| ≤ ε * L)
variable (hook_asymp : ∀ ε : ℝ, 0 < ε → ∀ᶠ L : ℝ in atTop, ∀ v, Path v → mass v = L^2 → 
  en (v-ref L) - ε*L ≤ 2*hooks v - (2*L^2*Real.log L-L^2) ∧ 
  (Good L v → 2*hooks v - (2*L^2*Real.log L-L^2) ≤ en (v-ref L) + ε*L))
variable (energy_limit : ∃ d : ℝ, ∀ C ε : ℝ, 0 < C → 0 < ε → ∀ᶠ L : ℝ in atTop, ∀ v, Path v → mass v = L^2 → 
   (en (v-ref L) ≤ C*L → (d-ε)*L ≤ en (v-ref L)) ∧ (Good L v → en (v-ref L) ≤ (d+ε)*L))
include ord_min strict_min dbl_path ord_sum_le_mass round_ray lift_ray ref_center close_path hook_asymp energy_limit

theorem finish_limits : type_of% @OMA.S_arxiv_2006_10183.main := by
  have center_bound {L : ℝ} (hl : 2 ≤ L) {v : ℤ → ℝ} (hv : Path v)
      (hm : mass v = L^2) : v 0 ≤ 2*L := by
    have hstep (i : ℕ) : v 0 - (i:ℝ) ≤ v i := by
      induction i with
      | zero => simp
      | succ i ih =>
        have ht := hv.2 i
        simp only [occ, not_lt.mpr
          (Int.natCast_nonneg i), ↓reduceIte] at ht
        push_cast
        rcases ht with ht|ht <;> linarith
    let s := Finset.Icc (0:ℤ) (⌊L⌋₊ : ℤ)
    have hc : (s.card:ℝ) = (⌊L⌋₊:ℝ) + 1 := by
      simp [s, Int.card_Icc]
    by_contra! h
    have h1 : (s.card:ℝ)*L ≤ mass v := by
      refine le_trans ?_ (ord_sum_le_mass hv s)
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun i hi => ?_
      obtain ⟨hi,hj⟩ := Finset.mem_Icc.mp hi
      have hk := hstep i.toNat
      rw [Int.toNat_of_nonneg hi] at hk
      have hji : (i.toNat:ℝ) ≤ (⌊L⌋₊:ℝ) := by
        exact_mod_cast (Int.toNat_le.mpr hj)
      linarith [Nat.floor_le (show 0 ≤ L by linarith)]
    rw [hc, hm] at h1
    nlinarith [Nat.lt_floor_add_one L]
  obtain ⟨d, hd⟩ := energy_limit
  have estimate (ε : ℝ) (he : 0 < ε) :
      ∀ᶠ L : ℝ in atTop, ∀ v, Path v → mass v = L^2 →
        ∀ b : ℝ, 0 ≤ b → b ≤ 2 →
          (d - b*(2/π) - ε)*L < 2 * hooks v - b*v 0 - leading L ∧
          (Good L v → 2 * hooks v - b*v 0 - leading L < (d - b*(2/π) + ε)*L) := by
    let C := |d|+10
    have hc : 0 < C := by unfold C; positivity
    have he' : 0 < ε/5 := by positivity
    filter_upwards [eventually_ge_atTop (2 : ℝ), eventually_ge_atTop (20/ε),
      hook_asymp _ he', hd C _ hc he', close_path C _ hc he'] with L hl hlarge hh hwin hclose
    intro v hv hm b hb hb'
    have hl' : 0 < L := by linarith
    have hel : 0 < ε * L := by positivity
    have hr : ref L 0 = 2/π * L := by rw [ref_center hl']; ring
    obtain ⟨hlow,hup⟩ := hh v hv hm
    obtain ⟨hen,hgood⟩ := hwin v hv hm
    unfold leading
    constructor
    · by_cases hE : en (v-ref L) ≤ C*L
      · have ht := (abs_le.mp (hclose v hv hm hE 0)).2
        rw [hr] at ht
        linarith only [hlow, hen hE, mul_le_mul_of_nonneg_left ht hb,
          mul_le_mul_of_nonneg_right hb' hel.le, hel]
      · have hc' : d + 10 ≤ C := by unfold C; linarith [le_abs_self d]
        have hbp : 0 ≤ b*(2/π)*L := by positivity
        linarith only [hlow, not_le.mp hE, mul_le_mul_of_nonneg_left (center_bound hl hv hm) hb,
          mul_le_mul_of_nonneg_right hb' hl'.le, mul_le_mul_of_nonneg_right hc' hl'.le,
          hl', hel, hbp]
    · intro hg
      have ht := (abs_le.mp (hg.2.1 0)).1
      rw [hr] at ht
      have hlarge' := (div_le_iff₀ he).mp hlarge
      linarith only [hup hg, hgood hg, mul_le_mul_of_nonneg_left ht hb, hb', hlarge', hel]
  have hs : Tendsto (fun n : ℕ => √(n:ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hs2 : Tendsto (fun n : ℕ => √(2*(n:ℝ))) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0:ℝ) < 2))
  have hOrd : Tendsto (fun n : ℕ => (2*oh n - leading (√(n:ℝ))) / √(n:ℝ))
      atTop (𝓝 d) := by
    rw [Metric.tendsto_nhds]
    intro ε he
    filter_upwards [hs.eventually (estimate ε he), hs.eventually (eventually_ge_atTop 2)] with n h hl
    let L := √(n:ℝ)
    change 2 ≤ L at hl
    have hL : 0 < L := by linarith
    have hLn : L^2 = n := Real.sq_sqrt (by positivity)
    obtain ⟨⟨v,hv,hm,hv'⟩, hm'⟩ := ord_min n
    have h1 := (h v hv (hm.trans hLn.symm) 0 le_rfl (by norm_num)).1
    obtain ⟨q,hq⟩ := round_ray hl (n/2)
      (by rw [hLn]; exact_mod_cast (show 2*(n/2) ≤ n by omega))
      (by rw [hLn]; exact_mod_cast (show n ≤ 2*(n/2)+1 by omega))
    obtain ⟨s,hs',hsn,hdg,w,hw,hwm,hwg⟩ := lift_ray hl hq
    have hg : ∃ z, Path z ∧ mass z = n ∧ Good L z := by
      rcases (show n = 2*(n/2) ∨ n = 2*(n/2)+1 by omega) with heven|hodd
      · obtain ⟨hp,hmass,_⟩ := dbl_path s hs'
        refine ⟨dbl s,hp,?_,hdg⟩
        rw [hmass, ← Nat.cast_sum, hsn]
        exact_mod_cast heven.symm
      · refine ⟨w,hw,hwm.trans ?_,hwg⟩
        exact_mod_cast hodd.symm
    obtain ⟨z,hz,hzm,hzg⟩ := hg
    have h2 := (h z hz (hzm.trans hLn.symm) 0 le_rfl (by norm_num)).2 hzg
    rw [Real.dist_eq, abs_lt, lt_sub_iff_add_lt, sub_lt_iff_lt_add,
      lt_div_iff₀ hL, div_lt_iff₀ hL]
    constructor <;> linarith [hm' z hz hzm]
  have hStr : Tendsto (fun n : ℕ => (4*sh n - leading (√(2*(n:ℝ)))) / √(2*(n:ℝ)))
      atTop (𝓝 (d-2*log 2*(2/π))) := by
    rw [Metric.tendsto_nhds]
    intro ε he
    filter_upwards [hs2.eventually (estimate ε he), hs2.eventually (eventually_ge_atTop 2)] with n h hl
    let L := √(2*(n:ℝ))
    change 2 ≤ L at hl
    have hL : 0 < L := by linarith
    have hLn : L^2 = 2*(n:ℝ) := Real.sq_sqrt (by positivity)
    have ha s (hp : ∀ a ∈ s, 0 < a) (hm : (∑ a ∈ s, a) = n) :
        Path (dbl s) ∧ mass (dbl s) = L^2 ∧ dbl s 0 = s.card := by
      obtain ⟨h1,h2,h3⟩ := dbl_path s hp
      rw [← Nat.cast_sum, hm] at h2
      exact ⟨h1,h2.trans hLn.symm,h3⟩
    have hb : 0 ≤ 2 * log 2 := by positivity
    have hb' : 2 * log 2 ≤ 2 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
    obtain ⟨⟨s,hp,hm,hv⟩, hmin⟩ := strict_min n
    obtain ⟨h1,h2,h3⟩ := ha s hp hm
    have hlo := (h _ h1 h2 _ hb hb').1
    rw [h3, hv] at hlo
    obtain ⟨q,hq⟩ := round_ray hl n hLn.ge (by linarith)
    obtain ⟨t,htp,htm,htg,_⟩ := lift_ray hl hq
    obtain ⟨ht1,ht2,ht3⟩ := ha t htp htm
    have hup := (h _ ht1 ht2 _ hb hb').2 htg
    rw [ht3] at hup
    rw [Real.dist_eq, abs_lt, lt_sub_iff_add_lt, sub_lt_iff_lt_add,
      lt_div_iff₀ hL, div_lt_iff₀ hL]
    constructor <;> linarith [hmin t htp htm]
  constructor
  · refine ⟨(d-0)/2, ?_⟩
    apply ((hOrd.sub stir_err).div_const 2).congr'
    filter_upwards with n
    dsimp [oh]
    ring
  · refine ⟨(d-2*log 2*(2/π)) * (√2/4) - 0/2, ?_⟩
    apply ((hStr.mul_const (√2/4)).sub (stir_err.div_const 2)).congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    dsimp [sh]
    rw [leading_double, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
    have h1 : √(n:ℝ) ≠ 0 := by positivity
    have h2 : √(2:ℝ) ≠ 0 := by positivity
    field_simp
    ring
end

end

end YD
end

open YD in
theorem OMA.solution : type_of% @OMA.S_arxiv_2006_10183.main := by
  have hpot := @pot_rem (pot_zero avg_log) avg_log
  have hedge := edge_small hpot (fun L x => (pot_rem_deriv L x).differentiableAt)
  have hmass := @ref_mass ref_finite ref_zero
  have hfield := field_close ref_zero ref_curv kap_approx
  have hh := hook_asymp quad_curv quad_finite_D quad_finite_curv quad_sbp
    hfield hedge hpot (@hook_pair kap_diff kap_neg) (@quad_en kap_diff kap_neg)
    ref_zero ref_finite ref_pos ref_occ hmass path_pos path_width
  have hc := close_path ref_finite ref_pos ref_occ hmass path_pos cw_pos en_summable
  have hw := window_bounds ref_finite ref_occ ref_dec path_int
  have he := energy_limit ref_zero ref_finite cw_pos cw_sum en_summable
    hw hc (bias_limit ref_zero ref_finite)
  have hr := @round_ray ref_occ ref_dec ref_zero ref_pos (@ref_ray ref_finite ref_zero ref_center)
  exact finish_limits ord_min strict_min dbl_path ord_sum_le_mass hr
    (@lift_ray ref_occ dbl_path) ref_center hc hh he
