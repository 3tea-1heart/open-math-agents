import OMAStatements.S_mo_114830

open Module OMA.S_mo_114830
open scoped WithZero

namespace OMA.S_mo_114830

variable {K V X : Type} [Field K] [AddCommGroup V] [Module K V] {n : ℕ}

private lemma dual_det (b e : Basis (Fin n) K V) :
    e.dualBasis.det b.dualBasis = b.det e := by
  have h : e.dualBasis.toMatrix b.dualBasis = (b.toMatrix e).transpose := by
    ext i j
    rw [Basis.toMatrix_apply, Basis.dualBasis_repr, Basis.dualBasis_apply,
      Matrix.transpose_apply, Basis.toMatrix_apply]
  rw [Basis.det_apply, h, Matrix.det_transpose, Basis.det_apply]

-- 半线性映射在换基矩阵的右边引入 Frobenius 扭曲。
private lemma hasse_change (p : ℕ) [Fact p.Prime] [CharP K p]
    (F : V →ₛₗ[frobenius K p] V) (b e : Basis (Fin n) K V) :
    e.det (fun i => F (e i)) = b.det (fun i => F (b i)) * b.det e ^ (p - 1) := by
  have h : b.toMatrix e * e.toMatrix (fun i => F (e i)) =
      b.toMatrix (fun i => F (b i)) * (frobenius K p).mapMatrix (b.toMatrix e) := by
    rw [Basis.toMatrix_mul_toMatrix]
    ext i j
    simp only [Matrix.mul_apply, RingHom.mapMatrix_apply, Matrix.map_apply, Basis.toMatrix_apply]
    conv_lhs => rw [← b.sum_repr (e j)]
    simp only [map_sum, F.map_smulₛₗ, map_smul, Finset.sum_apply', Finsupp.smul_apply,
      smul_eq_mul]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  have hd := congrArg Matrix.det h
  rw [Matrix.det_mul, Matrix.det_mul, ← RingHom.map_det, frobenius_def] at hd
  change b.det e * e.det (fun i => F (e i)) = b.det (fun i => F (b i)) * b.det e ^ p at hd
  apply mul_left_cancel₀ (b.isUnit_det e).ne_zero
  rw [hd, mul_left_comm (b.det e), ← pow_succ',
    Nat.sub_add_cancel (Fact.out : Nat.Prime p).one_le]

private lemma integral_det (v : Valuation K ℤᵐ⁰) (M : Matrix (Fin n) (Fin n) K)
    (h : ∀ i j, v (M i j) ≤ 1) : v M.det ≤ 1 := by
  let N : Matrix (Fin n) (Fin n) v.integer :=
    Matrix.of fun i j => ⟨M i j, (v.mem_integer_iff _).mpr (h i j)⟩
  have he : v.integer.subtype.mapMatrix N = M := by ext i j; rfl
  rw [← he, ← RingHom.map_det]
  exact N.det.property

-- 将局部消失阶相加。主除子求和为零，局部行列式都正则。
private lemma sum_orders (v : X → Valuation K ℤᵐ⁰) (H : X → K)
    (r s : X → ℤ) (c : ℤ) (hc : 0 < c)
    (hr : Function.HasFiniteSupport r) (hs : Function.HasFiniteSupport s)
    (hr0 : (∑ᶠ x, r x) = 0) (hH : ∀ x, H x ≠ 0)
    (hint : ∀ x, v x (H x) ≤ 1)
    (hloc : ∀ x, ord (v x) (H x) = r x + c * s x) :
    0 ≤ (∑ᶠ x, s x) ∧
    c * (∑ᶠ x, s x) = ∑ᶠ x, ord (v x) (H x) ∧
    ((∑ᶠ x, s x) = 0 ↔ ∀ x, v x (H x) = 1) := by
  have hcs : Function.HasFiniteSupport (fun x => c * s x) :=
    Function.HasFiniteSupport.mul_right (fun _ => c) hs
  have hfinite : Function.HasFiniteSupport (fun x => ord (v x) (H x)) := by
    rw [funext hloc]
    exact hr.add hcs
  have heq : (∑ᶠ x, ord (v x) (H x)) = c * ∑ᶠ x, s x := by
    rw [finsum_congr hloc, finsum_add_distrib hr hcs, hr0, zero_add, mul_finsum]
  have hn (x : X) : v x (H x) ≠ 0 := (v x).ne_zero_iff.mpr (hH x)
  have hpos (x : X) : 0 ≤ ord (v x) (H x) := by
    rw [ord, neg_nonneg, WithZero.log_le_iff_le_exp (hn x), WithZero.exp_zero]
    exact hint x
  have hsum := finsum_nonneg hpos
  rw [heq] at hsum
  refine ⟨nonneg_of_mul_nonneg_right hsum hc, heq.symm, ?_⟩
  constructor
  · intro hz x
    by_contra hunit
    have hlt : 0 < ord (v x) (H x) := by
      rw [ord, neg_pos, WithZero.log_lt_iff_lt_exp (hn x), WithZero.exp_zero]
      exact lt_of_le_of_ne (hint x) hunit
    have hstrict := finsum_pos hpos ⟨x, hlt⟩ hfinite
    rw [heq, hz, mul_zero] at hstrict
    exact lt_irrefl _ hstrict
  · intro hall
    have hz : (∑ᶠ x, ord (v x) (H x)) = 0 := by
      simp [ord, hall]
    rw [heq] at hz
    exact (mul_eq_zero.mp hz).resolve_left hc.ne'

end OMA.S_mo_114830

theorem OMA.solution : type_of% @OMA.S_mo_114830.main := by
  intro p hp K _ _ X v hdiv A _ _ _ d n U D b a e R z ha hgen hfin hz hreg H deg
  -- 每个限制像都是子代数，故余边界空间在 p 次幂下稳定。
  have hD : D ≤ D.comap (LinearMap.frobenius K A p) := by
    refine iSup_le fun j t ht => ?_
    change t ^ p ∈ D
    exact (le_iSup (fun k => (U k).toSubmodule) j) ((U j).pow_mem ht p)
  let F := D.mapQ D (LinearMap.frobenius K A p) hD
  have hF (t : A) : F (D.mkQ t) = D.mkQ (t ^ p) := rfl
  let G := b.det (fun i => D.mkQ (a i ^ p))
  have hG : G ≠ 0 := hgen
  have hb : (fun i => F (b i)) = (fun i => D.mkQ (a i ^ p)) := by
    funext i
    rw [← ha i, hF]
  have hchange (x : X) : H x = G * b.det (e x) ^ (p - 1) := by
    have he : (fun i => F (e x i)) = (fun i => D.mkQ (z x i ^ p)) := by
      funext i
      rw [← (hz x i).2, hF]
    have h := hasse_change p F b (e x)
    rw [he, hb] at h
    exact h
  have hH (x : X) : H x ≠ 0 := by
    rw [hchange x]
    exact mul_ne_zero hG (pow_ne_zero _ (b.isUnit_det (e x)).ne_zero)
  have hint (x : X) : v x (H x) ≤ 1 := by
    apply integral_det (v x) ((e x).toMatrix (fun i => D.mkQ (z x i ^ p)))
    intro i j
    exact hreg x _ ((R x).pow_mem (hz x j).1 p) i
  let s := fun x => ord (v x) ((e x).dualBasis.det b.dualBasis)
  have hs : Function.HasFiniteSupport s := by
    apply hfin.subset
    intro x hx he
    change e x = b at he
    apply hx
    change ord (v x) ((e x).dualBasis.det b.dualBasis) = 0
    rw [dual_det, he, Basis.det_self, ord, map_one, WithZero.log_one, neg_zero]
  have hp1 : 1 < p := hp.out.one_lt
  obtain ⟨hr, hr0⟩ := hdiv G hG
  refine sum_orders v H (fun x => ord (v x) G) s ((p : ℤ) - 1)
    (by omega) hr hs hr0 hH hint ?_
  intro x
  have hgn := (v x).ne_zero_iff.mpr hG
  have hbn := (v x).ne_zero_iff.mpr (b.isUnit_det (e x)).ne_zero
  dsimp only [s, ord]
  rw [hchange x, dual_det, map_mul, map_pow, WithZero.log_mul hgn (pow_ne_zero _ hbn),
    WithZero.log_pow, nsmul_eq_mul, Nat.cast_sub hp1.le, Nat.cast_one]
  ring
