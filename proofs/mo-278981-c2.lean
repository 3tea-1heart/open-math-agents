import OMAStatements.S_mo_278981_c2
import Mathlib

/-!
# 八元数 Hermitian 三阶行列式的对称矩阵表示障碍

首先固定两个对角元为 1、它们之间的非对角元为 0。另两个八元数构成
16 维参数 u。取最后一个对角元为 q(u) + t，所得矩阵为 A(u) + t C，
其行列式是 t⁸。对连续核向量 v，沿方向 h 比较相邻参数处的核等式，
得到 A p(h) = B(h) v 和 p(h)ᵀ A p(h) = q(h) vᵀ C v，其中 B 是切向变化。
当 v 非零时，h ↦ B(h) v 单射。若 vᵀ C v 为零，p 和 A p 的像便是两个
互相垂直的 16 维子空间，这在 24 维空间中不可能。

把这一结论用于 U = (A + C)⁻¹ A 的多项式所给的连续核向量，逐次消去
特征值 0 处的幂，得到 A 的核至少有 8 维。因此 A p 覆盖 A 的像，
上述二次型等式说明 A 半定。三个对角切片的符号相同，故单位元的像定号。

最后用单位元的像归一化。自伴幂零算子必为零，从而秩一元素的像满足
相应的二次方程。比较不同符号的秩一元素，得到单位八元数的矩阵乘法公式。
矩阵乘法的结合律随即与 (ij)ℓ = −i(jℓ) 矛盾。
-/

open OMA.S_mo_278981_c2 Matrix Module Filter Topology
noncomputable section
namespace CartanObstruction

abbrev V := Fin 24 → ℝ
abbrev M := Matrix (Fin 24) (Fin 24) ℝ
abbrev W := Oct × Oct

open scoped Quaternion

theorem dimW : finrank ℝ W = 16 := by
  simp [W, Oct, Module.finrank_prod, Quaternion.finrank_eq_four]

theorem dimV : finrank ℝ V = 24 := by simp [V]

theorem swap {A : M} (h : A.IsSymm) (v w : V) :
    v ⬝ᵥ (A *ᵥ w) = (A *ᵥ v) ⬝ᵥ w := by
  rw [dotProduct_mulVec, ← mulVec_transpose, h.eq]

theorem meet (p b : W →ₗ[ℝ] V) (hp : Function.Injective p) (hb : Function.Injective b) :
    ∃ x y, p x = b y ∧ p x ≠ 0 := by
  have hh : LinearMap.range p ⊓ LinearMap.range b ≠ ⊥ := by
    intro h
    have g := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range p) (LinearMap.range b)
    rw [h, finrank_bot, LinearMap.finrank_range_of_inj hp, LinearMap.finrank_range_of_inj hb,
      dimW] at g
    have u := (LinearMap.range p ⊔ LinearMap.range b).finrank_le
    rw [dimV] at u
    omega
  obtain ⟨z, ⟨⟨x, rfl⟩, ⟨y, hy⟩⟩, hz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hh
  exact ⟨x, y, hy.symm, hz⟩

structure Patch where
  A : W → M
  C : M
  B : W → W →ₗ[ℝ] M
  q : W → ℝ
  pos : ∀ h, h ≠ 0 → 0 < q h
  zero : q 0 = 0
  cont : Continuous A
  sym : ∀ u, (A u).IsSymm
  bs : ∀ u h, (B u h).IsSymm
  line : ∀ u h (t : ℝ), A (u + t • h) = A u + t • (B u h + (t * q h) • C)
  det : ∀ u (t : ℝ), (A u + t • C).det = t ^ 8

namespace Patch
variable (P : Patch)

theorem reg (u : W) {t : ℝ} (ht : t ≠ 0) : IsUnit (P.A u + t • P.C) := by
  rw [isUnit_iff_isUnit_det, P.det]
  exact isUnit_iff_ne_zero.mpr (pow_ne_zero _ ht)

theorem inj (u : W) {v : V} (hv : v ≠ 0) (ha : P.A u *ᵥ v = 0) :
    Function.Injective (fun h => P.B u h *ᵥ v) := by
  intro x y e
  dsimp only at e
  by_contra hn
  have b : P.B u (x-y) *ᵥ v = 0 := by rw [map_sub, sub_mulVec, e, sub_self]
  apply hv
  apply Matrix.mulVec_injective_of_isUnit (P.reg (u + (1:ℝ) • (x-y))
    (neg_ne_zero.mpr (P.pos _ (sub_ne_zero.mpr hn)).ne'))
  rw [mulVec_zero, P.line, one_smul, one_mul, neg_smul, add_assoc,
    add_neg_cancel_right, add_mulVec, ha, b, add_zero]

/-- 沿直线比较核向量，先将切向量送入像空间，再算出其原像上的二次型。 -/
theorem tangent {s : W → V} (hs : Continuous s) (hk : ∀ w, P.A w *ᵥ s w = 0)
    (u h : W) :
    (P.B u h *ᵥ s u ∈ LinearMap.range (P.A u).mulVecLin) ∧
    ∀ p : V, P.A u *ᵥ p = P.B u h *ᵥ s u →
      p ⬝ᵥ (P.A u *ᵥ p) = P.q h * (s u ⬝ᵥ (P.C *ᵥ s u)) := by
  let v : ℝ → V := fun t => s (u + t • h)
  let b : ℝ → V := fun t => (P.B u h + (t * P.q h) • P.C) *ᵥ v t
  have cv : Continuous v := hs.comp (by fun_prop : Continuous fun t : ℝ => u + t • h)
  have cb : Continuous b := Continuous.matrix_mulVec (by fun_prop) cv
  have v0 : v 0 = s u := by simp [v]
  have b0 : b 0 = P.B u h *ᵥ s u := by simp [b, v0]
  have e (t : ℝ) : P.A u *ᵥ v t + t • b t = 0 := by
    have a := hk (u + t • h)
    rw [P.line, add_mulVec, smul_mulVec] at a
    exact a
  constructor
  · rw [← b0]
    refine (LinearMap.range (P.A u).mulVecLin).closed_of_finiteDimensional.mem_of_tendsto
      (tendsto_nhdsWithin_of_tendsto_nhds (s := {0}ᶜ) (cb.tendsto 0)) ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    change t ≠ 0 at ht
    refine ⟨-(t⁻¹ • v t), ?_⟩
    change P.A u *ᵥ _ = _
    rw [mulVec_neg, mulVec_smul, eq_neg_of_add_eq_zero_left (e t), smul_neg,
      neg_neg, inv_smul_smul₀ ht]
  · intro p hp
    have f (t : ℝ) (ht : t ≠ 0) :
        p ⬝ᵥ b t = P.q h * (s u ⬝ᵥ (P.C *ᵥ v t)) := by
      have a := congrArg (fun x : V => s u ⬝ᵥ x) (e t)
      simp only [dotProduct_add, swap (P.sym u), hk, zero_dotProduct, zero_add,
        dotProduct_smul, smul_eq_mul, dotProduct_zero] at a
      have d := (mul_eq_zero.mp a).resolve_left ht
      change s u ⬝ᵥ ((P.B u h + (t * P.q h) • P.C) *ᵥ v t) = 0 at d
      rw [add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
        swap (P.bs u h), ← hp, ← swap (P.sym u), eq_neg_of_add_eq_zero_left (e t),
        dotProduct_neg, dotProduct_smul, smul_eq_mul] at d
      apply mul_left_cancel₀ ht
      linarith only [d]
    have c1 : Continuous fun t => p ⬝ᵥ b t := continuous_const.dotProduct cb
    have c2 : Continuous fun t => P.q h * (s u ⬝ᵥ (P.C *ᵥ v t)) :=
      continuous_const.mul (continuous_const.dotProduct (continuous_const.matrix_mulVec cv))
    have l : p ⬝ᵥ b 0 = P.q h * (s u ⬝ᵥ (P.C *ᵥ v 0)) :=
      tendsto_nhds_unique_of_eventuallyEq
        (tendsto_nhdsWithin_of_tendsto_nhds (s := {0}ᶜ) (c1.tendsto 0))
        (tendsto_nhdsWithin_of_tendsto_nhds (c2.tendsto 0))
        (by filter_upwards [self_mem_nhdsWithin] with t ht using f t ht)
    rwa [b0, ← hp, v0] at l

theorem liftSection {s : W → V} (hs : Continuous s) (hk : ∀ w, P.A w *ᵥ s w = 0)
    (u : W) (hn : s u ≠ 0) :
    ∃ p : W →ₗ[ℝ] V, Function.Injective ((P.A u).mulVecLin.comp p) ∧
      ∀ x, p x ⬝ᵥ (P.A u *ᵥ p x) = P.q x * (s u ⬝ᵥ (P.C *ᵥ s u)) := by
  let b : W →ₗ[ℝ] V := ((Matrix.mulVecBilin ℝ ℝ).flip (s u)).comp (P.B u)
  let a := (P.A u).mulVecLin
  let d := b.codRestrict (LinearMap.range a) fun h => (P.tangent hs hk u h).1
  obtain ⟨g, hg⟩ := LinearMap.exists_rightInverse_of_surjective a.rangeRestrict (by
    apply LinearMap.range_eq_top.mpr
    rintro ⟨v, x, rfl⟩
    exact ⟨x, rfl⟩)
  let p := g.comp d
  have hp (x) : P.A u *ᵥ p x = P.B u x *ᵥ s u := by
    exact congrArg Subtype.val (LinearMap.congr_fun hg (d x))
  refine ⟨p, ?_, fun x => (P.tangent hs hk u x).2 _ (hp x)⟩
  intro x y he
  apply P.inj u hn (hk u)
  dsimp only
  rw [← hp x, ← hp y]
  exact he

theorem nonnull {s : W → V} (hs : Continuous s) (hk : ∀ w, P.A w *ᵥ s w = 0)
    (u : W) (hn : s u ≠ 0) : s u ⬝ᵥ (P.C *ᵥ s u) ≠ 0 := by
  obtain ⟨p, hi, hp⟩ := P.liftSection hs hk u hn
  intro he
  have hj : Function.Injective p := fun _ _ e => hi (congrArg (P.A u).mulVecLin e)
  obtain ⟨x,y,hxy,hx⟩ := meet p _ hj hi
  change p x = P.A u *ᵥ p y at hxy
  have a := hp (x + y)
  rw [map_add, mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add,
    swap (P.sym u) (p y) (p x), dotProduct_comm (P.A u *ᵥ p y), hp x, hp y, he] at a
  apply hx
  apply dotProduct_self_eq_zero.mp
  rw [← hxy] at a
  linarith only [a]

end Patch

open Polynomial

theorem eval_normal {E T A : M} (h : E.det = 1) (e : E * T = A) (r : ℝ) :
    T.charpoly.eval r = (r • E - A).det := by
  rw [eval_charpoly, scalar_apply, ← smul_one_eq_diagonal, ← one_mul
    (det (r • (1:M) - T)), ← h, ← det_mul, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, e]

namespace Patch
variable (P : Patch)

def U (u : W) : M := (P.A u + P.C).adjugate * P.A u

theorem contU : Continuous P.U :=
  (P.cont.add continuous_const).matrix_adjugate.matrix_mul P.cont

theorem detOne (u : W) : (P.A u + P.C).det = 1 := by simpa using P.det u 1

theorem mulU (u : W) : (P.A u + P.C) * P.U u = P.A u := by
  rw [U, ← Matrix.mul_assoc, mul_adjugate, P.detOne, one_smul, Matrix.one_mul]

theorem charU (u : W) : (P.U u).charpoly = X ^ 8 * (X - 1) ^ 16 := by
  apply Polynomial.eq_of_infinite_eval_eq
  refine (Set.infinite_univ.sdiff (Set.finite_singleton (1:ℝ))).mono ?_
  rintro t ⟨_, ht⟩
  have e : t - 1 ≠ 0 := sub_ne_zero.mpr ht
  change Polynomial.eval t _ = Polynomial.eval t _
  have ef : t • (P.A u + P.C) - P.A u =
      (t-1) • (P.A u + (t / (t-1)) • P.C) := by
    rw [smul_add, smul_add, smul_smul, mul_div_cancel₀ _ e, sub_smul, one_smul]
    abel
  rw [eval_normal (P.detOne u) (P.mulU u), ef, det_smul, P.det, Fintype.card_fin]
  simp only [eval_mul, eval_pow, eval_X, eval_sub, eval_one]
  field_simp

theorem kerU (u : W) (w : V) : P.U u *ᵥ w = 0 ↔ P.A u *ᵥ w = 0 := by
  constructor
  · intro e
    rw [← P.mulU u, ← mulVec_mulVec, e, mulVec_zero]
  · intro e
    rw [U, ← mulVec_mulVec, e, mulVec_zero]

theorem dropPower (k : ℕ)
    (e : ∀ u, P.U u ^ (k+2) * (P.U u - 1)^16 = 0) :
    ∀ u, P.U u ^ (k+1) * (P.U u - 1)^16 = 0 := by
  intro u
  apply Matrix.mulVec_injective
  funext v
  rw [Matrix.zero_mulVec]
  let f := fun x => P.U x ^ k * (P.U x - 1)^16
  let s := fun x => P.U x *ᵥ (f x *ᵥ v)
  have cs : Continuous s := P.contU.matrix_mulVec
    (((P.contU.pow k).matrix_mul ((P.contU.sub continuous_const).pow 16)).matrix_mulVec
      continuous_const)
  have hs (x) : P.A x *ᵥ s x = 0 := by
    apply (P.kerU x _).mp
    simp only [s, f, mulVec_mulVec, ← Matrix.mul_assoc, ← pow_two,
      ← pow_add, Nat.add_comm 2 k, e, zero_mulVec]
  have sz : s u = 0 := by
    by_contra hn
    apply P.nonnull cs hs u hn
    have eq : P.C *ᵥ s u = P.A u *ᵥ (f u *ᵥ v) := by
      rw [← P.mulU u, ← mulVec_mulVec, add_mulVec]
      change _ = P.A u *ᵥ s u + P.C *ᵥ s u
      rw [hs, zero_add]
    rw [eq, swap (P.sym u), hs, zero_dotProduct]
  rw [pow_succ', Matrix.mul_assoc, ← mulVec_mulVec]
  exact sz

theorem simple : ∀ u, P.U u * (P.U u - 1)^16 = 0 := by
  have e (n : ℕ) (hn : n ≤ 7) : ∀ u, P.U u ^ (n+1) * (P.U u - 1)^16 = 0 := by
    induction hn using Nat.decreasingInduction with
    | self =>
      intro u
      have H := Matrix.aeval_self_charpoly (P.U u)
      rw [P.charU, map_mul, map_pow, map_pow, map_sub, map_one, aeval_X] at H
      exact H
    | of_succ n _ ih => exact P.dropPower n ih
  simpa using e 0 (by decide)

theorem fix (u : W) {v : V} (hv : P.U u *ᵥ v = 0) :
    (P.U u - 1)^16 *ᵥ v = v := by
  have h (n : ℕ) : (P.U u - 1)^(2*n) *ᵥ v = v := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.mul_succ, Nat.add_comm, pow_add, ← mulVec_mulVec, ih, pow_two,
        ← mulVec_mulVec, sub_mulVec _ _ v, hv, one_mulVec, zero_sub, mulVec_neg, sub_mulVec,
        hv, one_mulVec, zero_sub, neg_neg]
  exact h 8

theorem nullity (u : W) : 8 ≤ finrank ℝ (LinearMap.ker (P.A u).mulVecLin) := by
  let f := Matrix.toLin' (P.U u)
  have dim : finrank ℝ (Module.End.maxGenEigenspace f 0) = 8 := by
    have nc : Polynomial.constantCoeff ((X - 1 : ℝ[X]) ^ 16) ≠ 0 := by
      rw [map_pow, map_sub, map_one, show Polynomial.constantCoeff (X : ℝ[X]) = 0 by simp]
      norm_num
    rw [LinearMap.finrank_maxGenEigenspace_zero_eq, Matrix.charpoly_toLin', P.charU,
      natTrailingDegree_mul (by simp) (fun e => nc (by rw [e, map_zero])), natTrailingDegree_X_pow,
      natTrailingDegree_eq_zero_of_constantCoeff_ne_zero nc, add_zero]
  rw [← dim]
  apply Submodule.finrank_mono
  intro v hv
  obtain ⟨k, hk⟩ := (Module.End.mem_maxGenEigenspace f 0 v).mp hv
  simp only [zero_smul, sub_zero] at hk
  apply (P.kerU u v).mp
  change f v = 0
  clear hv
  induction k generalizing v with
  | zero =>
    simp only [pow_zero, Module.End.one_apply] at hk
    rw [hk, map_zero]
  | succ k ih =>
    rw [pow_succ, Module.End.mul_apply] at hk
    have h := P.fix u (v := f v) (ih hk)
    change (P.U u - 1)^16 *ᵥ (P.U u *ᵥ v) = f v at h
    have com : Commute (P.U u) ((P.U u - 1)^16) :=
      ((Commute.refl _).sub_right (Commute.one_right _)).pow_right _
    rw [mulVec_mulVec, ← com.eq, P.simple, zero_mulVec] at h
    exact h.symm

end Patch

def Signed (A : M) (r : ℝ) : Prop :=
  (r = 1 ∨ r = -1) ∧
  (∀ v : V, A *ᵥ v ≠ 0 → 0 < r * (v ⬝ᵥ (A *ᵥ v)))

theorem Signed.agree {A B : M} {r s : ℝ} (a : Signed A r) (b : Signed B s)
    (hm : (A-B).det = 0) (hp : (A+B).det ≠ 0) : r = s := by
  obtain ⟨v, hv, e⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hm
  rw [sub_mulVec, sub_eq_zero] at e
  have ha : A *ᵥ v ≠ 0 := by
    intro h
    exact hv (Matrix.eq_zero_of_mulVec_eq_zero hp (by rw [add_mulVec, ← e, h, add_zero]))
  have f := a.2 v ha
  have g := b.2 v (e ▸ ha)
  rw [← e] at g
  rcases a.1 with rfl|rfl <;> rcases b.1 with rfl|rfl <;> linarith

theorem Signed.nn {A : M} {r : ℝ} (a : Signed A r) (v : V) :
    0 ≤ r * (v ⬝ᵥ (A *ᵥ v)) := by
  by_cases h : A *ᵥ v = 0
  · simp [h]
  exact (a.2 _ h).le

theorem Patch.sign (P : Patch) (u : W) : ∃ r, Signed (P.A u) r := by
  have dim := P.nullity u
  have ne : LinearMap.ker (P.A u).mulVecLin ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at dim
    omega
  obtain ⟨v, hv, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
  let s := fun w => (P.U w - 1)^16 *ᵥ v
  have cs : Continuous s := ((P.contU.sub continuous_const).pow 16).matrix_mulVec continuous_const
  have hs (w) : P.A w *ᵥ s w = 0 := by
    apply (P.kerU w _).mp
    dsimp only [s]
    rw [ mulVec_mulVec, P.simple, zero_mulVec]
  have sn : s u ≠ 0 := by rwa [show s u = v from P.fix u ((P.kerU u _).mpr hv)]
  have nc := P.nonnull cs hs u sn
  obtain ⟨p, hi, hp⟩ := P.liftSection cs hs u sn
  let a := (P.A u).mulVecLin
  have eq : LinearMap.range (a.comp p) = LinearMap.range a := by
    refine Submodule.eq_of_le_of_finrank_le (by rintro _ ⟨x,rfl⟩; exact ⟨p x,rfl⟩) ?_
    rw [LinearMap.finrank_range_of_inj hi, dimW]
    have d := LinearMap.finrank_range_add_finrank_ker a
    rw [dimV] at d
    change 8 ≤ finrank ℝ (LinearMap.ker a) at dim
    omega
  obtain ⟨r, hr, hr'⟩ : ∃ r : ℝ, (r = 1 ∨ r = -1) ∧
      0 < r * (s u ⬝ᵥ (P.C *ᵥ s u)) := by
    rcases lt_or_gt_of_ne nc with h|h
    · exact ⟨-1, Or.inr rfl, by linarith⟩
    · exact ⟨1, Or.inl rfl, by linarith⟩
  refine ⟨r, hr, ?_⟩
  intro w hw
  obtain ⟨x, hx⟩ : a w ∈ LinearMap.range (a.comp p) := by rw [eq]; exact ⟨w, rfl⟩
  change P.A u *ᵥ p x = P.A u *ᵥ w at hx
  have nx : x ≠ 0 := by
    rintro rfl
    simp [← hx] at hw
  have hq : w ⬝ᵥ (P.A u *ᵥ w) = p x ⬝ᵥ (P.A u *ᵥ p x) := by
    rw [← hx, swap (P.sym u) w, ← hx, dotProduct_comm]
  rw [hq, hp, mul_left_comm]
  exact mul_pos (P.pos _ nx) hr'

theorem definite {A B C E : M} (ha : ∃ r, Signed A r) (hb : ∃ s, Signed B s)
    (hc : ∃ t, Signed C t)
    (h1m : (A-B).det = 0) (h1p : (A+B).det ≠ 0)
    (h2m : (A-C).det = 0) (h2p : (A+C).det ≠ 0) (he : A + B + C = (2:ℝ) • E) (hu : E.det = 1)
    (v : V) (hv : v ⬝ᵥ (E *ᵥ v) = 0) : v = 0 := by
  obtain ⟨r,a⟩ := ha
  obtain ⟨s,b⟩ := hb
  obtain ⟨t,c⟩ := hc
  have es := a.agree b h1m h1p
  subst s
  have et := a.agree c h2m h2p
  subst t
  have e := congrArg (fun F : M => r * (v ⬝ᵥ (F *ᵥ v))) he
  simp only [add_mulVec, dotProduct_add, smul_mulVec, dotProduct_smul, hv, smul_zero,
    mul_zero, mul_add] at e
  have h1 : A *ᵥ v = 0 := by by_contra h; linarith [a.2 _ h, b.nn v, c.nn v]
  have h2 : B *ᵥ v = 0 := by by_contra h; linarith [b.2 _ h, a.nn v, c.nn v]
  have h3 : C *ᵥ v = 0 := by by_contra h; linarith [c.2 _ h, a.nn v, b.nn v]
  apply Matrix.eq_zero_of_mulVec_eq_zero (M := E) (by simp [hu])
  have g := congrArg (fun F : M => F *ᵥ v) he
  simp only [add_mulVec, h1,h2,h3, add_zero, smul_mulVec] at g
  exact (smul_eq_zero.mp g.symm).resolve_left (by norm_num)

theorem normO (x : Oct) : onormSq x = Quaternion.normSq x.1 + Quaternion.normSq x.2 := by
  simp [onormSq, ore, omul, oconj, Quaternion.star_mul_self]

def Q (w : W) := onormSq w.1 + onormSq w.2

theorem Qpos (w : W) (h : w ≠ 0) : 0 < Q w := by
  simp only [Q, normO]
  have n (x : Quaternion ℝ) : 0 ≤ Quaternion.normSq x := Quaternion.normSq_nonneg
  refine lt_of_le_of_ne (add_nonneg (add_nonneg (n _) (n _)) (add_nonneg (n _) (n _))) ?_
  intro e
  symm at e
  rw [add_eq_zero_iff_of_nonneg (add_nonneg (n _) (n _)) (add_nonneg (n _) (n _)),
    add_eq_zero_iff_of_nonneg (n _) (n _), add_eq_zero_iff_of_nonneg (n _) (n _)] at e
  simp only [Quaternion.normSq_eq_zero] at e
  exact h (Prod.ext (Prod.ext e.1.1 e.1.2) (Prod.ext e.2.1 e.2.2))

def polar (u : W) : W →ₗ[ℝ] ℝ where
  toFun h := 2 * ((u.1.1 * star h.1.1).re + (u.1.2 * star h.1.2).re +
    (u.2.1 * star h.2.1).re + (u.2.2 * star h.2.2).re)
  map_add' := by intros; simp [mul_add]; ring
  map_smul' := by intros; simp [Quaternion.star_smul, Quaternion.re_smul]; ring

theorem Qline (u h : W) (t : ℝ) :
    Q (u + t • h) = Q u + t * (polar u h + t * Q h) := by
  simp [Q, normO, Quaternion.normSq_add, Quaternion.normSq_smul,
    Quaternion.star_smul, Quaternion.re_smul, polar]
  ring

theorem Qcont : Continuous Q := by
  unfold Q
  simp only [normO, Quaternion.normSq_eq_norm_mul_self]
  fun_prop

theorem sign_of_slice (D C : M) (L : W →ₗ[ℝ] M)
    (sd : D.IsSymm) (sc : C.IsSymm) (sl : ∀ u, (L u).IsSymm)
    (det : ∀ u (r : ℝ), (D + L u + r • C).det = (r - Q u)^8) :
    ∃ r, Signed D r := by
  let P : Patch := {
    A := fun w => D + L w + Q w • C
    C := C
    B := fun u => L + (polar u).smulRight C
    q := Q
    pos := Qpos
    zero := by simp [Q, normO]
    cont := (continuous_const.add L.continuous_of_finiteDimensional).add
      (Qcont.smul continuous_const)
    sym := fun u => (sd.add (sl u)).add (sc.smul _)
    bs := fun u h => (sl h).add (sc.smul _)
    line := by
      intro u h t
      simp only [map_add, map_smul, Qline, LinearMap.add_apply, LinearMap.smulRight_apply,
        add_smul, smul_add, mul_smul]
      abel
    det := by
      intro u t
      rw [add_assoc (D + L u), ← add_smul, det, add_sub_cancel_left]
  }
  simpa [P, Q, normO] using P.sign 0

def unitA : Alb := (1,1,1,0,0,0)
def diagA : Alb := (0,1,1,0,0,0)
def diagB : Alb := (1,0,1,0,0,0)
def diagC : Alb := (1,1,0,0,0,0)

def varyA : W →ₗ[ℝ] Alb where
  toFun w := (0,0,0,0,w.1,w.2)
  map_add' := by intros; simp; rfl
  map_smul' := by intros; simp; rfl

def varyB : W →ₗ[ℝ] Alb where
  toFun w := (0,0,0,w.1,0,w.2)
  map_add' := by intros; simp
  map_smul' := by intros; simp

def varyC : W →ₗ[ℝ] Alb where
  toFun w := (0,0,0,w.1,w.2,0)
  map_add' := by intros; simp
  map_smul' := by intros; simp

@[simp] theorem norm0 : onormSq 0 = 0 := by simp [normO]
@[simp] theorem re0 : ore 0 = 0 := rfl
@[simp] theorem mul0 (x) : omul x 0 = 0 := by simp [omul]
@[simp] theorem zeroMul (x) : omul 0 x = 0 := by simp [omul]

theorem anisotropic (L : Alb →ₗ[ℝ] M) (sym : ∀ x, (L x).IsSymm)
    (det : ∀ x, (L x).det = albDet x ^ 8)
    (v : V) (h : v ⬝ᵥ (L unitA *ᵥ v) = 0) : v = 0 := by
  refine definite (A := L diagA) (B := L diagB) (C := L diagC) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ v h
  · apply sign_of_slice _ (L (1,0,0,0,0,0)) (L.comp varyA) (sym _) (sym _) (fun _ => sym _)
    intro w r
    rw [LinearMap.comp_apply, ← map_smul, ← map_add, ← map_add, det]
    apply congrArg (fun v : ℝ => v ^ 8)
    simp [albDet, diagA, varyA, Q]
    ring
  · apply sign_of_slice _ (L (0,1,0,0,0,0)) (L.comp varyB) (sym _) (sym _) (fun _ => sym _)
    intro w r
    rw [LinearMap.comp_apply, ← map_smul, ← map_add, ← map_add, det]
    apply congrArg (fun v : ℝ => v ^ 8)
    simp [albDet, diagB, varyB, Q]
    ring
  · apply sign_of_slice _ (L (0,0,1,0,0,0)) (L.comp varyC) (sym _) (sym _) (fun _ => sym _)
    intro w r
    rw [LinearMap.comp_apply, ← map_smul, ← map_add, ← map_add, det]
    apply congrArg (fun v : ℝ => v ^ 8)
    simp [albDet, diagC, varyC, Q]
    ring
  · rw [← map_sub, det]; norm_num [albDet, diagA, diagB]
  · rw [← map_add, det]; norm_num [albDet, diagA, diagB]
  · rw [← map_sub, det]; norm_num [albDet, diagA, diagC]
  · rw [← map_add, det]; norm_num [albDet, diagA, diagC]
  · rw [← map_add, ← map_add, ← map_smul]
    congr 1
    norm_num [diagA, diagB, diagC, unitA]
  · rw [det]; norm_num [albDet, unitA]

/-- 定号型上的自伴幂零矩阵为零。 -/
theorem vanish {E N : M} (ha : ∀ v : V, v ⬝ᵥ (E *ᵥ v) = 0 → v = 0)
    (hs : Nᵀ * E = E * N) (hn : N ^ 16 = 0) : N = 0 := by
  have go (k : ℕ) (h : N ^ (2^k) = 0) : N = 0 := by
    induction k with
    | zero => simpa using h
    | succ k ih =>
      have eq (m : ℕ) : (N^m)ᵀ * E = E * N^m := by
        induction m with
        | zero => simp
        | succ m hm =>
          rw [pow_succ, transpose_mul, Matrix.mul_assoc, hm, ← Matrix.mul_assoc, hs,
            Matrix.mul_assoc, ← pow_succ', pow_succ]
      rw [pow_succ, pow_mul, pow_two] at h
      apply ih
      apply Matrix.mulVec_injective
      funext v
      rw [zero_mulVec]
      apply ha
      have move (A : M) (x y : V) : (A *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (Aᵀ *ᵥ y) := by
        rw [dotProduct_mulVec, vecMul_transpose]
      rw [move, mulVec_mulVec, eq, mulVec_mulVec,
        Matrix.mul_assoc, h, Matrix.mul_zero, zero_mulVec, dotProduct_zero]
  exact go 4 hn

def ScalarLaw (F : Alb →ₗ[ℝ] M) : Prop :=
  ∀ (x : Alb) (r : ℝ), (∀ t : ℝ, albDet (t • unitA - x) = t^2 * (t-r)) →
    F x * F x = r • F x

theorem normalize (L : Alb →ₗ[ℝ] M) (inj : Function.Injective L)
    (sym : ∀ x, (L x).IsSymm) (det : ∀ x, (L x).det = albDet x ^ 8) :
    ∃ F : Alb →ₗ[ℝ] M, Function.Injective F ∧ F unitA = 1 ∧ ScalarLaw F := by
  let E := L unitA
  have he : E.det = 1 := by
    rw [show E = L unitA from rfl, det]; norm_num [albDet, unitA]
  let F : Alb →ₗ[ℝ] M := (LinearMap.mulLeft ℝ E.adjugate).comp L
  have ef (x) : E * F x = L x := by
    change E * (E.adjugate * L x) = _
    rw [← Matrix.mul_assoc, mul_adjugate, he, one_smul, Matrix.one_mul]
  refine ⟨F, ?_, ?_, ?_⟩
  · intro x y h
    apply inj
    rw [← ef, ← ef y, h]
  · change E.adjugate * E = 1
    rw [adjugate_mul, he, one_smul]
  intro x r hr
  let T := F x
  let S := T - r • (1:M)
  have cp : T.charpoly = X^16 * (X - Polynomial.C r)^8 := by
    apply Polynomial.funext
    intro t
    rw [eval_normal he (ef x), show E = L unitA from rfl, ← map_smul, ← map_sub,
      det, hr, eval_mul, eval_pow, eval_X, eval_pow, eval_sub, eval_X, eval_C]
    ring
  have h := Matrix.aeval_self_charpoly T
  rw [cp, map_mul, map_pow, map_pow, map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one] at h
  have hs : Tᵀ * E = E * T := by
    have a := (sym x).eq
    rw [← ef x, transpose_mul, (sym unitA).eq] at a
    exact a
  have comm : Commute T S :=
    (Commute.refl T).sub_right ((Commute.one_right T).smul_right r)
  have ss : Sᵀ * E = E * S := by
    rw [show S = T - r • 1 from rfl, transpose_sub, transpose_smul, transpose_one,
      Matrix.sub_mul, Matrix.mul_sub, hs, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one]
  have z : T * S = 0 := by
    apply vanish (E := E) (anisotropic L sym det)
    · rw [transpose_mul, Matrix.mul_assoc, hs, ← Matrix.mul_assoc, ss, Matrix.mul_assoc, comm.eq]
    · rw [comm.mul_pow, show S^16 = S^8 * S^8 from pow_add S 8 8, ← Matrix.mul_assoc]
      change T^16 * S^8 = 0 at h
      rw [h, Matrix.zero_mul]
  rw [show S = T - r • 1 from rfl, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one,
    sub_eq_zero] at z
  exact z

/-- 三次型的特征多项式可直接由坐标展开。 -/
def tri (x y z : Oct) : ℝ := ore (omul (omul x y) z)

@[simp] theorem normNeg (x : Oct) : onormSq (-x) = onormSq x := by simp [normO, Quaternion.normSq_neg]
@[simp] theorem normSc (r : ℝ) (x : Oct) : onormSq (r • x) = r^2 * onormSq x := by
  simp [normO, Quaternion.normSq_smul, mul_add]
@[simp] theorem triNeg1 (x y z : Oct) : tri (-x) y z = -tri x y z := by
  have neg (a b) : omul (-a) b = -omul a b := by
    ext <;> simp [omul] <;> abel
  simp only [tri, neg, ore, Prod.fst_neg, Quaternion.re_neg]
@[simp] theorem triNeg2 (x y z : Oct) : tri x (-y) z = -tri x y z := by
  have neg (a b) : omul a (-b) = omul (-a) b := by simp [omul]
  rw [tri, neg, ← tri, triNeg1]
@[simp] theorem triNeg3 (x y z : Oct) : tri x y (-z) = -tri x y z := by
  simp [tri, ore, omul, Quaternion.re_sub]
  ring
@[simp] theorem tri0l (y z : Oct) : tri 0 y z = 0 := by simp [tri]
@[simp] theorem tri0r (x y : Oct) : tri x y 0 = 0 := by simp [tri]

theorem cubic (a b c : ℝ) (x y z : Oct) (t : ℝ) :
    albDet (t • unitA - (a,b,c,x,y,z)) =
      (t-a)*(t-b)*(t-c) - (t-a)*onormSq x - (t-b)*onormSq y - (t-c)*onormSq z -
        2*tri x y z := by
  simp [albDet, unitA]
  rw [← tri, triNeg1, triNeg2, triNeg3]
  ring

def dx (x : Oct) : Alb := (0,0,0,x,0,0)
def dy (x : Oct) : Alb := (0,0,0,0,x,0)
def dz (x : Oct) : Alb := (0,0,0,0,0,x)
def eb : Alb := (0,1,0,0,0,0)

theorem plusMinus {U X : M} {r : ℝ}
    (h : (U + X) * (U + X) = r • (U + X))
    (k : (U - X) * (U - X) = r • (U - X)) :
    (U * X + X * U = r • X) ∧ (U * U + X * X = r • U) := by
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub,
    smul_add, smul_sub] at h k
  constructor <;> ext i j <;>
    have u := congrArg (fun A : M => A i j) h <;>
    have v := congrArg (fun A : M => A i j) k <;>
    simp only [Matrix.add_apply, Matrix.sub_apply] at u v ⊢ <;> linarith only [u,v]

theorem annihilate {P Y : M} (hp : P * P = P)
    (hy : (1 - P) * Y + Y * (1 - P) = (2:ℝ) • Y) : P * Y = 0 := by
  have e : P * Y = -(Y * P) := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, two_smul] at hy
    exact eq_neg_of_add_eq_zero_left (by
      calc
        P * Y + Y * P = Y + Y - (Y - P * Y + (Y - Y * P)) := by abel
        _ = 0 := by rw [hy, sub_self])
  have g := congrArg (fun A => A * P) e
  have f := congrArg (fun A => P * A) e
  simp only [neg_mul, Matrix.mul_assoc, hp] at g
  simp only [mul_neg, ← Matrix.mul_assoc, hp] at f
  rw [← Matrix.mul_assoc] at g
  rw [g, neg_neg, ← neg_eq_iff_eq_neg.mpr e] at f
  ext i j
  have z := congrArg (fun A : M => A i j) f
  simp only [Matrix.neg_apply, Matrix.zero_apply] at z ⊢
  linarith

theorem corner {P X : M} (hp : P * P = P)
    (hx : P * X + X * P = X) : P * X * P = 0 := by
  have h := congrArg (fun Z => P * Z) hx
  simp only [Matrix.mul_add, ← Matrix.mul_assoc, hp] at h
  exact add_left_cancel (h.trans (add_zero _).symm)

theorem weighted {P D X : M} (h : D * X + X * D = (2:ℝ) • X)
    (hw : (D + (3:ℝ) • P) * ((2:ℝ) • X) + ((2:ℝ) • X) * (D + (3:ℝ) • P) =
          (5:ℝ) • ((2:ℝ) • X)) : P * X + X * P = X := by
  simp only [Matrix.add_mul, Matrix.mul_add, smul_mul_assoc, Matrix.mul_smul] at hw
  ext i j
  have a := congrArg (fun A : M => A i j) h
  have b := congrArg (fun A : M => A i j) hw
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at a b ⊢
  linarith only [a,b]

theorem cross {X Y Z : M}
    (h₁ : (1+X+Y+Z)*(1+X+Y+Z) = (3:ℝ) • (1+X+Y+Z))
    (h₂ : (1-X-Y+Z)*(1-X-Y+Z) = (3:ℝ) • (1-X-Y+Z))
    (h₃ : (1+X-Y-Z)*(1+X-Y-Z) = (3:ℝ) • (1+X-Y-Z))
    (h₄ : (1-X+Y-Z)*(1-X+Y-Z) = (3:ℝ) • (1-X+Y-Z)) :
    X * Y + Y * X = Z := by
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.one_mul, Matrix.mul_one] at h₁ h₂ h₃ h₄
  ext i j
  have a := congrArg (fun A : M => A i j) h₁
  have b := congrArg (fun A : M => A i j) h₂
  have c := congrArg (fun A : M => A i j) h₃
  have d := congrArg (fun A : M => A i j) h₄
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at a b c d ⊢
  linear_combination (a + b - c - d) / 4

structure Rep where
  F : Alb →ₗ[ℝ] M
  inj : Function.Injective F
  un : F unitA = 1
  law : ScalarLaw F

namespace Rep
variable (R : Rep)

def P := R.F eb
def D := R.F diagA
def xx (x) := R.F (dx x)
def yy (x) := R.F (dy x)
def zz (x) := R.F (dz x)

theorem pp : R.P * R.P = R.P := by
  have h := R.law eb 1 (by intro t; rw [eb, cubic]; simp; ring)
  simpa [P] using h

theorem dd : R.D * R.D = R.D := by
  have h := R.law (unitA - diagA) 1 (by
    intro t
    have e : unitA - diagA = ((1,0,0,0,0,0) : Alb) := by simp [unitA, diagA]; rfl
    rw [e, cubic]; simp; ring)
  rw [map_sub, R.un, one_smul, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one] at h
  change R.F diagA * R.F diagA = R.F diagA
  calc
    _ = (1 - R.F diagA - (R.F diagA - R.F diagA * R.F diagA)) -
          (1 - R.F diagA) + R.F diagA := by abel
    _ = _ := by rw [h]; abel

theorem xeqFull {x : Oct} (hx : onormSq x = 1) :
    (R.xx x * R.xx x = R.D ∧ R.P * R.xx x + R.xx x * R.P = R.xx x) ∧
    R.D * R.xx x + R.xx x * R.D = (2:ℝ) • R.xx x := by
  have g : R.D * R.xx x + R.xx x * R.D = (2:ℝ) • R.xx x ∧
      R.D * R.D + R.xx x * R.xx x = (2:ℝ) • R.D := by
    apply plusMinus
    · unfold D xx
      rw [← map_add]
      apply R.law
      intro t
      have e : diagA + dx x = ((0,1,1,x,0,0) : Alb) := by simp [diagA,dx]
      rw [e, cubic]; simp [hx]; ring
    · unfold D xx
      rw [← map_sub]
      apply R.law
      intro t
      have e : diagA - dx x = ((0,1,1,-x,0,0) : Alb) := by simp [diagA,dx]; rfl
      rw [e, cubic]; simp [hx]; ring
  refine ⟨?_,g.1⟩
  constructor
  · have k := g.2
    rw [R.dd, two_smul] at k
    exact add_left_cancel k
  apply weighted g.1
  apply And.left (plusMinus ?_ ?_)
  · unfold D P xx
    rw [← map_smul, ← map_smul, ← map_add, ← map_add]
    apply R.law
    intro t
    have e : diagA + (3:ℝ) • eb + (2:ℝ) • dx x = ((0,4,1,(2:ℝ) • x,0,0) : Alb) := by
      norm_num [diagA,eb,dx]
    rw [e, cubic]; norm_num [hx]; ring
  · unfold D P xx
    rw [← map_smul, ← map_smul, ← map_add, ← map_sub]
    apply R.law
    intro t
    have e : diagA + (3:ℝ) • eb - (2:ℝ) • dx x = ((0,4,1,-((2:ℝ) • x),0,0) : Alb) := by
      norm_num [diagA,eb,dx]; rfl
    rw [e, cubic]; norm_num [hx]; ring

theorem xeq {x : Oct} (hx : onormSq x = 1) :
    R.xx x * R.xx x = R.D ∧ R.P * R.xx x + R.xx x * R.P = R.xx x :=
  (R.xeqFull hx).1

theorem xd {x : Oct} (hx : onormSq x = 1) : R.xx x * R.D = R.xx x := by
  have e : R.D * R.xx x = R.xx x * R.D := by
    rw [← (R.xeq hx).1, Matrix.mul_assoc]
  have g := (R.xeqFull hx).2
  rw [e, two_smul] at g
  ext i j
  have a := congrArg (fun A : M => A i j) g
  simp only [Matrix.add_apply] at a
  linarith only [a]

theorem yeq {x : Oct} (hx : onormSq x = 1) :
    R.yy x * R.yy x = 1 - R.P ∧ R.P * R.yy x = 0 := by
  have g : (1 - R.P) * R.yy x + R.yy x * (1 - R.P) = (2:ℝ) • R.yy x ∧
      (1 - R.P) * (1 - R.P) + R.yy x * R.yy x = (2:ℝ) • (1 - R.P) := by
    apply plusMinus
    · unfold P yy
      rw [← R.un, ← map_sub, ← map_add]
      apply R.law
      intro t
      have e : unitA - eb + dy x = ((1,0,1,0,x,0) : Alb) := by simp [unitA,eb,dy]
      rw [e, cubic]; simp [hx]; ring
    · unfold P yy
      rw [← R.un, ← map_sub, ← map_sub]
      apply R.law
      intro t
      have e : unitA - eb - dy x = ((1,0,1,0,-x,0) : Alb) := by simp [unitA,eb,dy]
      rw [e, cubic]; simp [hx]; ring
  refine ⟨?_, annihilate R.pp g.1⟩
  have k := g.2
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, R.pp, sub_self,
    sub_zero, two_smul] at k
  exact add_left_cancel k

theorem triple {x y z : Oct} (hx : onormSq x = 1) (hy : onormSq y = 1)
    (hz : onormSq z = 1) (ht : tri x y z = 1) :
    R.P * R.xx x * R.yy y = R.P * R.zz z := by
  have e : R.xx x * R.yy y + R.yy y * R.xx x = R.zz z := by
    apply cross
    · unfold xx yy zz
      rw [← R.un, ← map_add, ← map_add, ← map_add]
      apply R.law
      intro t
      have e : unitA + dx x + dy y + dz z = ((1,1,1,x,y,z) : Alb) := by
        simp [unitA, dx, dy, dz]
      rw [e, cubic]; simp [hx,hy,hz,ht]; ring
    · unfold xx yy zz
      rw [← R.un, ← map_sub, ← map_sub, ← map_add]
      apply R.law
      intro t
      have e : unitA - dx x - dy y + dz z = ((1,1,1,-x,-y,z) : Alb) := by
        simp [unitA, dx, dy, dz]
      rw [e, cubic]; simp [hx,hy,hz,ht]; ring
    · unfold xx yy zz
      rw [← R.un, ← map_add, ← map_sub, ← map_sub]
      apply R.law
      intro t
      have e : unitA + dx x - dy y - dz z = ((1,1,1,x,-y,-z) : Alb) := by
        simp [unitA, dx, dy, dz]
      rw [e, cubic]; simp [hx,hy,hz,ht]; ring
    · unfold xx yy zz
      rw [← R.un, ← map_sub, ← map_add, ← map_sub]
      apply R.law
      intro t
      have e : unitA - dx x + dy y - dz z = ((1,1,1,-x,y,-z) : Alb) := by
        simp [unitA, dx, dy, dz]
      rw [e, cubic]; simp [hx,hy,hz,ht]; ring
  rw [← e, Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc R.P (R.yy y),
    (R.yeq hy).2, Matrix.zero_mul, add_zero]

def o : Oct := (1,0)

theorem no : onormSq o = 1 := by simp [normO, o]

theorem left (x : Oct) : omul o x = x := by simp [omul, o]
theorem right (x : Oct) : omul x o = x := by simp [omul, o]

theorem nc (x : Oct) : onormSq (oconj x) = onormSq x := by
  simp [normO, oconj, Quaternion.normSq_star, Quaternion.normSq_neg]

theorem tv {x y z : Oct} (e : omul x y = z) (h : onormSq z = 1) :
    tri x y (oconj z) = 1 := by
  rw [tri, e, ← h, normO]
  simp [ore, omul, oconj, Quaternion.star_mul_self, Quaternion.self_mul_star]

def row (x) := R.P * R.xx x

theorem rp {x : Oct} (h : onormSq x = 1) : R.row x * R.P = 0 :=
  corner R.pp (R.xeq h).2

theorem ryy {x : Oct} (h : onormSq x = 1) : R.row x * R.yy o * R.yy o = R.row x := by
  rw [Matrix.mul_assoc, (R.yeq no).1, Matrix.mul_sub, Matrix.mul_one, R.rp h, sub_zero]

theorem rxx {x : Oct} (h : onormSq x = 1) : R.row x * R.xx o * R.row o = R.row x := by
  have hx := (R.xeq no).2
  have k : R.row x * R.xx o * R.P = R.row x * R.xx o := by
    rw [Matrix.mul_assoc, eq_sub_of_add_eq' hx, Matrix.mul_sub,
      ← Matrix.mul_assoc (R.row x) R.P, R.rp h, Matrix.zero_mul, sub_zero]
  rw [show R.row o = R.P * R.xx o from rfl, ← Matrix.mul_assoc, k, Matrix.mul_assoc,
    (R.xeq no).1, row, Matrix.mul_assoc, R.xd h]

theorem prod {x y z : Oct} (hx : onormSq x = 1) (hy : onormSq y = 1)
    (hz : onormSq z = 1) (e : omul x y = z) :
    R.row z = R.row x * R.xx o * R.row y := by
  have k {a b c : Oct} (ha : onormSq a = 1) (hb : onormSq b = 1)
      (hc : onormSq c = 1) (he : omul a b = c) :
      R.row a * R.yy b = R.P * R.zz (oconj c) :=
    R.triple ha hb ((nc c).trans hc) (tv he hc)
  calc
    R.row z = R.row z * R.yy o * R.yy o := (R.ryy hz).symm
    _ = R.row x * R.yy y * R.yy o := by rw [k hz no hz (right z), k hx hy hz e]
    _ = R.row x * R.xx o * (R.row o * R.yy y) * R.yy o := by
      rw [← Matrix.mul_assoc, R.rxx hx]
    _ = R.row x * R.xx o * (R.row y * R.yy o) * R.yy o := by
      rw [k no hy hy (left y), k hy no hy (right y)]
    _ = R.row x * R.xx o * R.row y := by
      rw [Matrix.mul_assoc, R.ryy hy]

theorem nonzero {x : Oct} (hx : onormSq x = 1) : R.row x ≠ 0 := by
  intro e
  change R.P * R.xx x = 0 at e
  have g := (R.xeq hx).2
  rw [e, zero_add] at g
  have n : R.D = 0 := by
    calc
      _ = R.xx x * R.xx x := (R.xeq hx).1.symm
      _ = R.xx x * R.P * R.xx x := by rw [g]
      _ = 0 := by rw [Matrix.mul_assoc, e, Matrix.mul_zero]
  have h : diagA = 0 := R.inj (n.trans R.F.map_zero.symm)
  have m := congrArg (fun a : Alb => a.2.1) h
  norm_num [diagA] at m

/-- 矩阵乘法的结合律迫使 (ij)ℓ 和 i(jℓ) 具有相同的像。 -/
theorem bad (R : Rep) (i j k : Quaternion ℝ)
    (hi : Quaternion.normSq i = 1) (hj : Quaternion.normSq j = 1)
    (hk : Quaternion.normSq k = 1) (hij : i * j = k) (hji : j * i = -k) : False := by
  let a : Oct := (i,0)
  let b : Oct := (j,0)
  let c : Oct := (0,1)
  let d : Oct := (k,0)
  let e : Oct := (0,j)
  let f : Oct := (0,k)
  have ha : onormSq a = 1 := by simp [normO,a,hi]
  have hb : onormSq b = 1 := by simp [normO,b,hj]
  have hc : onormSq c = 1 := by simp [normO,c]
  have hd : onormSq d = 1 := by simp [normO,d,hk]
  have he : onormSq e = 1 := by simp [normO,e,hj]
  have hf : onormSq f = 1 := by simp [normO,f,hk]
  have ab : omul a b = d := by simp [omul,a,b,d,hij]
  have bc : omul b c = e := by simp [omul,b,c,e]
  have dc : omul d c = f := by simp [omul,d,c,f]
  have ae : omul a e = -f := by simp [omul,a,e,f,hji]
  have eq : R.row f = R.row (-f) := by
    rw [R.prod hd hc hf dc, R.prod ha hb hd ab, R.prod ha he ((normNeg f).trans hf) ae,
      R.prod hb hc he bc]
    simp only [Matrix.mul_assoc]
  have en : R.row (-f) = -R.row f := by
    have h : dx (-f) = -dx f := by simp [dx]
    rw [row, xx, h, map_neg, mul_neg]
    rfl
  rw [en] at eq
  apply R.nonzero hf
  ext m n
  have g := congrArg (fun A : M => A m n) eq
  simp only [Matrix.neg_apply, Matrix.zero_apply] at g ⊢
  linarith

theorem impossible (R : Rep) : False := by
  let i : Quaternion ℝ := ⟨0,1,0,0⟩
  let j : Quaternion ℝ := ⟨0,0,1,0⟩
  let k : Quaternion ℝ := ⟨0,0,0,1⟩
  apply R.bad i j k
  · rw [Quaternion.normSq_def']; norm_num [i]
  · rw [Quaternion.normSq_def']; norm_num [j]
  · rw [Quaternion.normSq_def']; norm_num [k]
  · apply Quaternion.ext <;>
      simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] <;>
      norm_num [i,j,k]
  · apply Quaternion.ext <;>
      simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
        Quaternion.re_neg, Quaternion.imI_neg, Quaternion.imJ_neg, Quaternion.imK_neg] <;>
      norm_num [i,j,k]

end Rep
end CartanObstruction

open CartanObstruction

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_278981_c2.main) := by
  rintro ⟨ι, hinj, hadd, hsmul, hs, hd⟩
  let L : Alb →ₗ[ℝ] M := { toFun := ι, map_add' := hadd, map_smul' := hsmul }
  obtain ⟨F, hi, hu, hl⟩ := normalize L hinj hs hd
  exact Rep.impossible ⟨F, hi, hu, hl⟩
