import FormalConjectures.ErdosProblems.«687»
import Mathlib

/-!
# 用三对角矩阵估计 Erdős 687(i) 中的覆盖长度

令 P = x#，在 1 ≤ i ≤ P 上取三对角矩阵 A，主对角元为
2 + gcd(i,P)^(-6x)，两条相邻对角线的元素均为 -1。令 u = A⁻¹ 1。
比较函数 g 是向量 8u 的 ℓ^(x²) 范数的平方根。

对每个 x ≥ 2，下面证明 Y ≤ g ≤ (1 + 1/x)(Y + 5)，进而 g / Y → 1。
这个有限算术表达式仍需处理长度为 P 的线性系统，未解决第 iii 问的幂次上界。

证明思路是将 u 看作零边界离散 Poisson 方程的解。与 P 互素时权重为 1，
其余位置权重至多为 P⁻³。在两个互素位置之间用二次函数作上界，
在中国剩余定理给出的区间上用缩放后的二次函数作下界。
-/

open Finset Filter Asymptotics Matrix
noncomputable section

namespace ArithmeticTorsion

def weight (x i : ℕ) : ℝ := ((Nat.gcd i (primorial x) : ℝ) ^ (6 * x))⁻¹

def pad {N : ℕ} (v : Fin N → ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => if h : n < N then v ⟨n, h⟩ else 0

def op (x : ℕ) : (Fin (primorial x) → ℝ) →ₗ[ℝ] (Fin (primorial x) → ℝ) where
  toFun v i := (2 + weight x (i.val + 1)) * v i - pad v i.val - pad v (i.val + 2)
  map_add' v w := by
    have add (j : ℕ) : pad (v + w) j = pad v j + pad w j := by
      cases j <;> simp [pad]; split <;> simp
    funext i
    simp only [add, Pi.add_apply]
    ring
  map_smul' c v := by
    have smul (j : ℕ) : pad (c • v) j = c * pad v j := by
      cases j <;> simp [pad]
    funext i
    simp only [smul, RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
    ring

def A (x : ℕ) := LinearMap.toMatrix' (op x)

def u (x : ℕ) := pad ((A x)⁻¹ *ᵥ (fun _ => (1 : ℝ)))

end ArithmeticTorsion

noncomputable def OMA.answer : ℕ → ℝ := fun x =>
  (∑ i ∈ Icc 1 (primorial x), (8 * ArithmeticTorsion.u x i) ^ (x * x)) ^
    ((↑(2 * (x * x)) : ℝ)⁻¹)

namespace ArithmeticTorsion

lemma weight_pos (x i : ℕ) : 0 < weight x i := by
  have hp := primorial_pos x
  unfold weight
  positivity

lemma weight_small {x i : ℕ} (hi : ¬Nat.Coprime i (primorial x)) :
    weight x i * (primorial x : ℝ)^3 ≤ 1 := by
  have hd : 2 ≤ Nat.gcd i (primorial x) := by
    change Nat.gcd i (primorial x) ≠ 1 at hi
    have := Nat.gcd_pos_of_pos_right i (primorial_pos x)
    omega
  have hp : (primorial x : ℝ) ≤ 4 ^ x := by exact_mod_cast primorial_le_four_pow x
  unfold weight
  rw [inv_mul_le_iff₀ (by positivity : (0 : ℝ) < (Nat.gcd i (primorial x) : ℝ) ^ (6 * x)),
    mul_one]
  calc
    _ ≤ ((4 : ℝ)^x)^3 := by gcongr
    _ = (2 : ℝ)^(6*x) := by
      rw [show (4 : ℝ) = 2^2 by norm_num, ← pow_mul, ← pow_mul]
      ring_nf
    _ ≤ _ := by gcongr; exact_mod_cast hd

lemma pad_last {N : ℕ} (v : Fin N → ℝ) : pad v (N + 1) = 0 := by simp [pad]

lemma op_apply {x : ℕ} (v : Fin (primorial x) → ℝ) (i : Fin (primorial x)) :
    op x v i = (2 + weight x (i.val + 1)) * pad v (i.val + 1) -
      pad v i.val - pad v (i.val + 2) := by
  rw [show pad v (i.val + 1) = v i by simp [pad]]
  rfl

/-- 任意子区间上的 Dirichlet 比较原理。 -/
lemma compareOn {x a b : ℕ} (f g : ℕ → ℝ) (ha : f a ≤ g a) (hb : f b ≤ g b)
    (he : ∀ n, a ≤ n → n + 2 ≤ b →
      (2 + weight x (n+1)) * f (n+1) - f n - f (n+2) ≤
      (2 + weight x (n+1)) * g (n+1) - g n - g (n+2))
    {i : ℕ} (hia : a ≤ i) (hib : i ≤ b) : f i ≤ g i := by
  by_contra! hi
  obtain ⟨j, hj, hm⟩ := exists_max_image (Icc a b) (fun k => f k - g k)
    ⟨i, mem_Icc.mpr ⟨hia,hib⟩⟩
  obtain ⟨hja,hjb⟩ := mem_Icc.mp hj
  have hpos : 0 < f j - g j := lt_of_lt_of_le (sub_pos.mpr hi)
    (hm i (mem_Icc.mpr ⟨hia,hib⟩))
  have hne : j ≠ a := by rintro rfl; linarith
  have hne' : j ≠ b := by rintro rfl; linarith
  cases j with
  | zero => omega
  | succ n =>
    have h₁ := hm n (mem_Icc.mpr ⟨by omega, by omega⟩)
    have h₂ := hm (n+2) (mem_Icc.mpr ⟨by omega, by omega⟩)
    have h₃ := he n (by omega) (by omega)
    have h₄ := mul_pos (weight_pos x (n+1)) hpos
    change f n - g n ≤ f (n+1) - g (n+1) at h₁
    change f (n+2) - g (n+2) ≤ f (n+1) - g (n+1) at h₂
    linarith only [h₁, h₂, h₃, h₄]

lemma op_mono_inv {x : ℕ} {v w : Fin (primorial x) → ℝ} (h : op x v ≤ op x w) :
    v ≤ w := by
  intro i
  have ht := compareOn (x := x) (a := 0) (b := primorial x + 1) (pad v) (pad w)
    (by simp [pad]) (by simp [pad_last]) (by
      intro n _ hn
      have he := h ⟨n, by omega⟩
      rw [op_apply, op_apply] at he
      exact he) (i := i.val + 1) (by omega) (by omega)
  simpa [pad] using ht

lemma unit_A (x : ℕ) : IsUnit (A x) := by
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro v w h
  simp only [A, LinearMap.toMatrix'_mulVec] at h
  exact le_antisymm (op_mono_inv h.le) (op_mono_inv h.ge)

lemma system (x : ℕ) : op x ((A x)⁻¹ *ᵥ (fun _ => (1 : ℝ))) = fun _ => 1 := by
  rw [← LinearMap.toMatrix'_mulVec, show LinearMap.toMatrix' (op x) = A x from rfl,
    mulVec_mulVec, Matrix.mul_nonsing_inv _ ((A x).isUnit_iff_isUnit_det.mp (unit_A x)),
    one_mulVec]

lemma equation {x n : ℕ} (hn : n < primorial x) :
    (2 + weight x (n+1)) * u x (n+1) - u x n - u x (n+2) = 1 := by
  have h := congrFun (system x) ⟨n, hn⟩
  rw [op_apply] at h
  exact h

lemma u_nonneg (x i : ℕ) : 0 ≤ u x i := by
  have hv : 0 ≤ (A x)⁻¹ *ᵥ (fun _ => (1 : ℝ)) := by
    apply op_mono_inv (x := x)
    rw [map_zero, system]
    intro j
    exact zero_le_one
  cases i with
  | zero => exact le_rfl
  | succ n =>
    simp only [u, pad]
    split
    · exact hv _
    · exact le_rfl

@[simp] lemma u_zero (x : ℕ) : u x 0 = 0 := rfl
@[simp] lemma u_last (x : ℕ) : u x (primorial x + 1) = 0 := pad_last _

/- 用素数阶乘的素因子建立区间与剩余类覆盖的双向联系。 -/

lemma neg_residue (a : ℕ) {p : ℕ} (hp : 0 < p) : a + (p - a % p) ≡ 0 [MOD p] := by
  refine ((Nat.mod_modEq a p).symm.add_right _).trans ?_
  rw [Nat.add_sub_of_le (Nat.mod_lt _ hp).le]
  exact Nat.modulus_modEq_zero

lemma covered_le {x y : ℕ} (h : Green46.IsCoveredByResidues x y) : y ≤ Erdos687.Y x :=
  le_csSup (s := {k | Green46.IsCoveredByResidues x k})
    ⟨primorial x, fun _ hk => (Erdos687.lt_primorial_of_isCoveredByResidues hk).le⟩ h

lemma attained (x : ℕ) : Green46.IsCoveredByResidues x (Erdos687.Y x) := by
  apply Nat.sSup_mem (s := {k | Green46.IsCoveredByResidues x k})
  · exact ⟨0, fun _ => 0, by simp⟩
  · exact ⟨primorial x, fun _ hk => (Erdos687.lt_primorial_of_isCoveredByResidues hk).le⟩

lemma one_le_Y {x : ℕ} (hx : 2 ≤ x) : 1 ≤ Erdos687.Y x := by
  refine covered_le ⟨fun _ => 1, fun m hm => ⟨2, hx, Nat.prime_two, ?_⟩⟩
  have := mem_Icc.mp hm
  rw [show m = 1 by omega]

lemma gap_le {x a b : ℕ}
    (h : ∀ i, a < i → i < b → ¬Nat.Coprime i (primorial x)) :
    b ≤ a + Erdos687.Y x + 1 := by
  have ht : Green46.IsCoveredByResidues x (b - a - 1) := by
    refine ⟨fun p => p - a % p, ?_⟩
    intro m hm
    have := mem_Icc.mp hm
    obtain ⟨p, hp, hp₁, hp₂⟩ := Nat.Prime.not_coprime_iff_dvd.mp
      (h (a+m) (by omega) (by omega))
    exact ⟨p, hp.dvd_primorial_iff.mp hp₂, hp,
      Nat.ModEq.add_left_cancel' a (hp₁.modEq_zero_nat.trans (neg_residue a hp.pos).symm)⟩
  have := covered_le ht
  omega

/-- 由于 P+1 与 P 互素，达到最大覆盖长度的区间可以放在 [1,P] 中。 -/
lemma block (x : ℕ) : ∃ a, a + Erdos687.Y x ≤ primorial x ∧
    ∀ i, a < i → i ≤ a + Erdos687.Y x → ¬Nat.Coprime i (primorial x) := by
  obtain ⟨r, hr⟩ := attained x
  let s := x.primesLE
  have hs : ∀ p ∈ s, (fun p : ℕ => p) p ≠ 0 :=
    fun _ hp => (Nat.prime_of_mem_primesLE hp).ne_zero
  have hpair : Set.Pairwise (s : Set ℕ) (Function.onFun Nat.Coprime fun p : ℕ => p) :=
    fun _ hp _ hq hne =>
      (Nat.coprime_primes (Nat.prime_of_mem_primesLE hp) (Nat.prime_of_mem_primesLE hq)).2 hne
  let k := Nat.chineseRemainderOfFinset (fun p => p - r p % p) (fun p => p) s hs hpair
  have hk : k.val < primorial x := Nat.chineseRemainderOfFinset_lt_prod _ _ hs hpair
  have h : ∀ i, k.val < i → i ≤ k.val + Erdos687.Y x → ¬Nat.Coprime i (primorial x) := by
    intro i hi hiy
    obtain ⟨p, hpx, hp, he⟩ := hr (i - k.val) (mem_Icc.mpr ⟨by omega, by omega⟩)
    have h₁ := (he.add (k.property p (Nat.mem_primesLE.mpr ⟨hpx,hp⟩))).trans
      (neg_residue (r p) hp.pos)
    rw [Nat.sub_add_cancel hi.le] at h₁
    exact Nat.Prime.not_coprime_iff_dvd.mpr
      ⟨p, hp, Nat.modEq_zero_iff_dvd.mp h₁, hp.dvd_primorial_iff.mpr hpx⟩
  refine ⟨k.val, ?_, h⟩
  by_contra! hn
  exact h (primorial x + 1) (by omega) hn (Nat.coprime_self_add_left.mpr (by simp))

/- 离散 Poisson 方程的二次函数上下界。 -/

def arch (a b i : ℕ) : ℝ := ((i : ℝ) - a) * (b - (i : ℝ)) / 2

@[simp] lemma arch_left (a b : ℕ) : arch a b a = 0 := by simp [arch]
@[simp] lemma arch_right (a b : ℕ) : arch a b b = 0 := by simp [arch]

lemma arch_lap (a b n : ℕ) :
    2 * arch a b (n+1) - arch a b n - arch a b (n+2) = 1 := by
  unfold arch
  push_cast
  ring

lemma arch_nonneg {a b i : ℕ} (hl : a ≤ i) (hr : i ≤ b) : 0 ≤ arch a b i := by
  exact div_nonneg (mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hl))
    (sub_nonneg.mpr (Nat.cast_le.mpr hr))) (by norm_num)

lemma arch_top (a b i : ℕ) : 8 * arch a b i ≤ ((b : ℝ) - a)^2 := by
  unfold arch
  nlinarith [sq_nonneg (2 * (i : ℝ) - b - a)]

lemma lower_barrier {x a y : ℕ} (hay : a + y ≤ primorial x) (hyP : y + 1 ≤ primorial x)
    (h : ∀ i, a < i → i ≤ a + y → ¬Nat.Coprime i (primorial x))
    {i : ℕ} (hil : a ≤ i) (hir : i ≤ a + y + 1) :
    (y : ℝ) * arch a (a+y+1) i ≤ (y + 1 : ℝ) * u x i := by
  apply compareOn (x := x) (a := a) (b := a+y+1)
    (fun j => (y : ℝ) * arch a (a+y+1) j) (fun j => (y + 1 : ℝ) * u x j)
    _ _ _ hil hir
  · simp only [arch_left, mul_zero]
    exact mul_nonneg (by positivity) (u_nonneg _ _)
  · simp only [arch_right, mul_zero]
    exact mul_nonneg (by positivity) (u_nonneg _ _)
  intro n hna hnb
  have hn : n < primorial x := by omega
  have hw := weight_small (h (n+1) (by omega) (by omega))
  have hyP' : (y : ℝ) + 1 ≤ primorial x := by exact_mod_cast hyP
  have hq : arch a (a+y+1) (n+1) ≤ (primorial x : ℝ)^2 := by
    have hq' := arch_top a (a+y+1) (n+1)
    push_cast at hq'
    nlinarith [sq_le_sq₀ (by positivity : (0 : ℝ) ≤ y + 1)
      (by positivity : (0 : ℝ) ≤ primorial x) |>.2 hyP', sq_nonneg (primorial x : ℝ)]
  have he : weight x (n+1) * (y * arch a (a+y+1) (n+1)) ≤ 1 := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (weight_pos x _).le) hw
    rw [show (primorial x : ℝ)^3 = primorial x * (primorial x : ℝ)^2 by ring]
    exact mul_le_mul (by linarith) hq (arch_nonneg (by omega) (by omega)) (by positivity)
  have heq := equation hn
  have hqeq := arch_lap a (a+y+1) n
  linarith only [he, congrArg (fun t : ℝ => ((y : ℝ) + 1) * t) heq,
    congrArg (fun t : ℝ => (y : ℝ) * t) hqeq]

lemma lower_point {x : ℕ} (hx : 2 ≤ x) :
    ∃ i ∈ Icc 1 (primorial x), (Erdos687.Y x : ℝ)^2 ≤ 8 * u x i := by
  obtain ⟨a, ha, h⟩ := block x
  let y := Erdos687.Y x
  let t := (y+1)/2
  have hy : 1 ≤ y := one_le_Y hx
  change a + y ≤ primorial x at ha
  have ht : 1 ≤ t ∧ t ≤ y := by unfold t; omega
  refine ⟨a+t, mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
  have hm : (y : ℝ)^2 + 2*y ≤ 8 * arch a (a+y+1) (a+t) := by
    unfold arch
    push_cast
    have hl : (y : ℝ) ≤ 2 * t := by exact_mod_cast (show y ≤ 2*t by unfold t; omega)
    have hr : 2 * (t : ℝ) ≤ y + 1 := by exact_mod_cast (show 2*t ≤ y+1 by unfold t; omega)
    nlinarith [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hr)]
  have he := lower_barrier ha (Erdos687.lt_primorial_of_isCoveredByResidues (attained x))
    h (i := a+t) (by omega) (by omega)
  change (y : ℝ)^2 ≤ _
  apply le_of_mul_le_mul_left _ (by positivity : (0 : ℝ) < (y : ℝ) + 1)
  linarith only [he, mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α := ℝ) y),
    sq_nonneg (y : ℝ)]

/-- 两个端点处的解为零。此集合中其余位置的矩阵对角元均为 3。 -/
def pins (x : ℕ) : Finset ℕ :=
  (range (primorial x + 2)).filter fun j =>
    j = 0 ∨ j = primorial x + 1 ∨ Nat.Coprime j (primorial x)

lemma first_pin (x : ℕ) : 0 ∈ pins x := by simp [pins]
lemma last_pin (x : ℕ) : primorial x + 1 ∈ pins x := by simp [pins]

lemma upper_between {x i : ℕ} {B : ℝ} (hB : ∀ j ∈ pins x, u x j ≤ B)
    (hi : i ≤ primorial x + 1) :
    ∃ a b : ℕ, a ≤ i ∧ i ≤ b ∧ b ≤ a + Erdos687.Y x + 1 ∧
      (∀ k ∈ pins x, k ≤ i → k ≤ a) ∧ (∀ k ∈ pins x, i ≤ k → b ≤ k) ∧
      u x i ≤ B + arch a b i := by
  obtain ⟨a, ha, hl⟩ := exists_max_image ((pins x).filter (· ≤ i)) id
    ⟨0, mem_filter.mpr ⟨first_pin x, Nat.zero_le i⟩⟩
  obtain ⟨b, hb, hr⟩ := exists_min_image ((pins x).filter (i ≤ ·)) id
    ⟨primorial x + 1, mem_filter.mpr ⟨last_pin x, hi⟩⟩
  obtain ⟨hap, hai⟩ := mem_filter.mp ha
  obtain ⟨hbp, hib⟩ := mem_filter.mp hb
  have hleft : ∀ k ∈ pins x, k ≤ i → k ≤ a :=
    fun k hk hki => hl k (mem_filter.mpr ⟨hk, hki⟩)
  have hright : ∀ k ∈ pins x, i ≤ k → b ≤ k :=
    fun k hk hki => hr k (mem_filter.mpr ⟨hk, hki⟩)
  have hb' := hright _ (last_pin x) hi
  refine ⟨a, b, hai, hib, gap_le ?_, hleft, hright, ?_⟩
  · intro k hka hkb hcop
    have hk : k ∈ pins x :=
      mem_filter.mpr ⟨mem_range.mpr (by omega), Or.inr (Or.inr hcop)⟩
    rcases le_total k i with hki | hik
    · exact (not_le.mpr hka) (hleft k hk hki)
    · exact (not_le.mpr hkb) (hright k hk hik)
  apply compareOn (x := x) (a := a) (b := b) (u x) (fun j => B + arch a b j)
    _ _ _ hai hib
  · simpa using hB a hap
  · simpa using hB b hbp
  intro n hna hnb
  have hB0 : 0 ≤ B := (u_nonneg x a).trans (hB a hap)
  have hq := arch_nonneg (a := a) (b := b) (i := n+1) (by omega) (by omega)
  have he := equation (x := x) (n := n) (by omega)
  linarith only [he, arch_lap a b n, mul_nonneg (weight_pos x (n+1)).le (add_nonneg hB0 hq)]

lemma near_pin {x i k : ℕ} {B : ℝ} (hB : ∀ j ∈ pins x, u x j ≤ B)
    (hi : i ≤ primorial x + 1) (hk : k ∈ pins x) (hki : i = k+1 ∨ k = i+1) :
    u x i ≤ B + (Erdos687.Y x : ℝ) / 2 := by
  obtain ⟨a, b, hai, hib, hab, hl, hr, he⟩ := upper_between hB hi
  refine he.trans (add_le_add le_rfl ?_)
  unfold arch
  apply div_le_div_of_nonneg_right _ (by norm_num)
  rcases hki with hi' | hk'
  · have hka := hl k hk (by omega)
    by_cases hia : i = a
    · simp [hia]
    rw [show (i : ℝ) = (a : ℝ) + 1 by exact_mod_cast (show i = a+1 by omega),
      add_sub_cancel_left, one_mul]
    exact sub_le_iff_le_add.mpr (by exact_mod_cast (show b ≤ Erdos687.Y x + (a+1) by omega))
  · have hbk := hr k hk (by omega)
    by_cases hib' : i = b
    · simp [hib']
    rw [show (b : ℝ) = (i : ℝ) + 1 by exact_mod_cast (show b = i+1 by omega),
      add_sub_cancel_left, mul_one]
    exact sub_le_iff_le_add.mpr (by exact_mod_cast (show i ≤ Erdos687.Y x + a by omega))

/-- 用左右相邻两点的估计控制解在互素位置上的最大值。 -/
lemma pin_bound (x : ℕ) : ∀ j ∈ pins x, u x j ≤ (Erdos687.Y x : ℝ) + 1 := by
  obtain ⟨k, hk, hmax⟩ := exists_max_image (pins x) (u x) ⟨0, first_pin x⟩
  intro j hj
  refine (hmax j hj).trans ?_
  obtain ⟨hk', hk0 | hkl | hcop⟩ := mem_filter.mp hk
  · simp [hk0]; positivity
  · simp [hkl]; positivity
  rw [mem_range] at hk'
  cases k with
  | zero => simp; positivity
  | succ n =>
    by_cases hn : n = primorial x
    · simp [hn]; positivity
    have he := equation (x := x) (n := n) (by omega)
    have hw : weight x (n+1) = 1 := by
      change Nat.gcd (n+1) (primorial x) = 1 at hcop
      simp [weight, hcop]
    rw [hw] at he
    have hl := near_pin hmax (i := n) (by omega) hk (Or.inr rfl)
    have hr := near_pin hmax (i := n+2) (by omega) hk (Or.inl rfl)
    linarith

lemma upper_point {x i : ℕ} (hi : i ≤ primorial x) :
    8 * u x i ≤ ((Erdos687.Y x : ℝ) + 5)^2 := by
  obtain ⟨a, b, hai, hib, hab, _, _, he⟩ := upper_between (pin_bound x) (i := i) (by omega)
  have hd : (b : ℝ) - a ≤ (Erdos687.Y x : ℝ) + 1 :=
    sub_le_iff_le_add.mpr (by exact_mod_cast (show b ≤ Erdos687.Y x + 1 + a by omega))
  have hnn : 0 ≤ (b : ℝ) - a := sub_nonneg.mpr (Nat.cast_le.mpr (hai.trans hib))
  linarith only [he, arch_top a b i, pow_le_pow_left₀ hnn hd 2]

/- 由 P ≤ 4^x 和 Bernoulli 不等式，改用幂和引入的相对误差至多为 1/x。 -/

lemma cardinal_factor {x : ℕ} (hx : 2 ≤ x) :
    (primorial x : ℝ) ≤ (1 + 1 / (x : ℝ)) ^ (2 * (x * x)) := by
  have hx' : 0 < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
  have hb : (2 : ℝ) ≤ (1 + 1 / (x : ℝ)) ^ x := by
    have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ 1 / x by
      linarith [show (0 : ℝ) ≤ 1 / x by positivity]) x
    rwa [mul_one_div, div_self hx'.ne', one_add_one_eq_two] at h
  calc
    (primorial x : ℝ) ≤ 4 ^ x := by exact_mod_cast primorial_le_four_pow x
    _ = (2 : ℝ) ^ (2 * x) := by rw [pow_mul]; norm_num
    _ ≤ ((1 + 1 / (x : ℝ)) ^ x) ^ (2*x) := pow_le_pow_left₀ (by norm_num) hb _
    _ = _ := by rw [← pow_mul, show x * (2 * x) = 2 * (x * x) by ring]

lemma sum_nonneg_aux (x : ℕ) :
    0 ≤ ∑ i ∈ Icc 1 (primorial x), (8 * u x i) ^ (x * x) :=
  sum_nonneg fun i _ => pow_nonneg (mul_nonneg (by norm_num) (u_nonneg x i)) _

lemma estimate {x : ℕ} (hx : 2 ≤ x) :
    (Erdos687.Y x : ℝ) ≤ OMA.answer x ∧
      OMA.answer x ≤ (1 + 1 / (x : ℝ)) * ((Erdos687.Y x : ℝ) + 5) := by
  have hx' : 0 < x := by omega
  have hn : 2 * (x * x) ≠ 0 := by positivity
  have hs : 0 ≤ OMA.answer x := Real.rpow_nonneg (sum_nonneg_aux x) _
  have he : OMA.answer x ^ (2 * (x * x)) =
      ∑ i ∈ Icc 1 (primorial x), (8 * u x i) ^ (x * x) :=
    Real.rpow_inv_natCast_pow (sum_nonneg_aux x) hn
  constructor
  · obtain ⟨i, hi, hp⟩ := lower_point hx
    apply le_of_pow_le_pow_left₀ hn hs
    rw [he, pow_mul]
    refine (pow_le_pow_left₀ (sq_nonneg _) hp _).trans ?_
    exact single_le_sum (f := fun j => (8 * u x j) ^ (x * x))
      (fun j _ => pow_nonneg (mul_nonneg (by norm_num) (u_nonneg x j)) _) hi
  · apply le_of_pow_le_pow_left₀ hn (by positivity)
    rw [he, mul_pow]
    calc
      _ ≤ ∑ _i ∈ Icc 1 (primorial x), ((Erdos687.Y x : ℝ) + 5) ^ (2 * (x * x)) := by
        refine sum_le_sum fun i hi => ?_
        rw [pow_mul _ 2 (x * x)]
        exact pow_le_pow_left₀ (mul_nonneg (by norm_num) (u_nonneg _ _))
          (upper_point (mem_Icc.mp hi).2) _
      _ = (primorial x : ℝ) * ((Erdos687.Y x : ℝ) + 5) ^ (2 * (x * x)) := by
        simp [sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (cardinal_factor hx) (by positivity)

/-- [2,x] 内的每个整数都与 P 有公共素因子。 -/
lemma linear_lower (x : ℕ) : x ≤ Erdos687.Y x + 1 := by
  have h := gap_le (x := x) (a := 1) (b := x+1) (by
    intro i hi hix
    obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd hi.ne'
    exact Nat.Prime.not_coprime_iff_dvd.mpr
      ⟨p, hp, hd, hp.dvd_primorial_iff.mpr ((Nat.le_of_dvd (by omega) hd).trans (by omega))⟩)
  omega

open scoped Topology

/-- 对所有 x ≥ 2，相对误差均不超过 16/x。 -/
lemma equivalent : OMA.answer ~[atTop] (fun x : ℕ => (Erdos687.Y x : ℝ)) := by
  have ht : Tendsto (fun x : ℕ => 1 + 16 / (x : ℝ)) atTop (𝓝 1) := by
    have h : Tendsto (fun x : ℕ => 16 / (x : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa using h.const_add 1
  apply isEquivalent_of_tendsto_one
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with x hx
    have hy : (1 : ℝ) ≤ Erdos687.Y x := by exact_mod_cast one_le_Y hx
    exact (le_div_iff₀ (by linarith : (0 : ℝ) < Erdos687.Y x)).mpr
      (by rw [one_mul]; exact (estimate hx).1)
  · filter_upwards [eventually_ge_atTop 2] with x hx
    have hy : (1 : ℝ) ≤ Erdos687.Y x := by exact_mod_cast one_le_Y hx
    have hxy : (x : ℝ) ≤ (Erdos687.Y x : ℝ) + 1 := by exact_mod_cast linear_lower x
    have hx' : (0 : ℝ) < x := by exact_mod_cast (show 0 < x by omega)
    apply (div_le_iff₀ (by linarith : (0 : ℝ) < Erdos687.Y x)).mpr
    refine (estimate hx).2.trans ?_
    field_simp
    linarith

end ArithmeticTorsion

theorem OMA.solution : Erdos687.erdos_687.parts.i.answer = OMA.answer → type_of% @Erdos687.erdos_687.parts.i := by
  intro h
  rw [h]
  exact ArithmeticTorsion.equivalent.isTheta_symm
