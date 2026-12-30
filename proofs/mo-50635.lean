import OMAStatements.S_mo_50635

open OMA.S_mo_50635 Filter Topology
open scoped ComplexOrder

namespace OMA

-- 利用曲率张量的对称性，把 Ricci 项与混合项合并成差平方。
private lemma curvature_nonneg {n : ℕ} (R : Fin n → Fin n → ℝ)
    (hs : ∀ i j, R i j = R j i) (a : Fin n → ℝ)
    (hq : 0 ≤ ∑ i, ∑ j, R i j * (a i - a j) ^ 2) :
    0 ≤ (∑ i, (∑ j, R i j) * a i ^ 2) - (∑ i, ∑ j, R i j * a i * a j) := by
  have swap : (∑ i, ∑ j, R i j * a j ^ 2) = ∑ i, ∑ j, R i j * a i ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hs j i]
  have expand : (∑ i, ∑ j, R i j * (a i - a j) ^ 2) =
      (∑ i, ∑ j, R i j * a i ^ 2) + (∑ i, ∑ j, R i j * a j ^ 2) -
        2 * (∑ i, ∑ j, R i j * a i * a j) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [expand, swap] at hq
  simp only [Finset.sum_mul]
  linarith only [hq]

private lemma trace_subharmonic {n : ℕ} {G : Matrix (Fin n) (Fin n) ℂ}
    {s l : ℝ} (data : TraceData G s l) : 0 ≤ l := by
  obtain ⟨hp, _, R, D, hs, hq, hl⟩ := data
  let a := fun i => (hp.isHermitian.eigenvalues i)⁻¹
  have ha (i) : 0 ≤ a i := (inv_pos.mpr (hp.eigenvalues_pos i)).le
  rw [hl]
  refine add_nonneg (curvature_nonneg R hs a (hq a)) ?_
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    Finset.sum_nonneg fun k _ => ?_
  exact mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (ha j)) (ha k)

-- 在开区间上对 u(t)/t 求导，避免在退化端点预设势函数的极限。
private lemma linear_in_time (u du : ℝ → ℝ)
    (hd : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt u (du t) t)
    (he : ∀ t ∈ Set.Ioo (0 : ℝ) 1, u t = t * du t)
    (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1) : u t = t * (2 * u (1/2)) := by
  have hz (s : ℝ) (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
      HasDerivAt (fun r => u r / r) 0 s := by
    have h := (hd s hs).fun_div (hasDerivAt_id' s) hs.1.ne'
    simpa only [he s hs, mul_one, mul_comm (du s) s, sub_self, zero_div] using h
  have eq : u t / t = u (1/2) / (1/2) :=
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun s hs => (hz s hs).differentiableAt.differentiableWithinAt)
      (fun s hs => (hz s hs).deriv) ht (by norm_num [Set.mem_Ioo])
  rw [div_eq_iff ht.1.ne'] at eq
  rw [eq]
  ring

open scoped MatrixOrder Matrix.Norms.L2Operator in
private lemma endpoint {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) (γ : ℝ → ℝ)
    (hc : ContinuousAt γ 1)
    (hf : ∀ t ∈ Set.Ioo (0 : ℝ) 1, (1 + t • A + t • B).PosDef ∧
      (1 + t • A + t • B).det = (γ t : ℂ)) :
    (1 + A + B).PosSemidef ∧ (1 + A + B).det = (γ 1 : ℂ) := by
  let F := fun t : ℝ => 1 + t • A + t • B
  have hF : Continuous F := by unfold F; fun_prop
  have h1 : F 1 = 1 + A + B := by simp [F]
  rw [← h1]
  have hint : ∀ᶠ t in 𝓝[<] (1 : ℝ), t ∈ Set.Ioo (0 : ℝ) 1 :=
    Ioo_mem_nhdsLT zero_lt_one
  constructor
  · apply Matrix.nonneg_iff_posSemidef.mp
    have hlim : Tendsto F (𝓝[<] (1 : ℝ)) (𝓝 (F 1)) := hF.continuousWithinAt
    exact ge_of_tendsto hlim (hint.mono fun t ht => (hf t ht).1.posSemidef.nonneg)
  · have hlim : Tendsto (fun t => (F t).det) (𝓝[<] (1 : ℝ)) (𝓝 (F 1).det) :=
      hF.matrix_det.continuousWithinAt
    have hg : Tendsto γ (𝓝[<] (1 : ℝ)) (𝓝 (γ 1)) := hc.continuousWithinAt
    have heq : (fun t => (F t).det) =ᶠ[𝓝[<] (1 : ℝ)] (fun t => (γ t : ℂ)) :=
      hint.mono fun t ht => (hf t ht).2
    exact tendsto_nhds_unique (hlim.congr' heq) hg.ofReal

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_50635.main := by
  intro X o n V Φ ddc L v dv S γ hc hmax hv hlin hpath
  -- 第一次使用最大值原理得到迹的空间常值性，第二次处理线性化方程。
  have ode (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1) : v t = t • dv t := by
    have hS := hmax t ht (S t) (fun x => trace_subharmonic (hpath t ht x).2)
    let w := v t - t • dv t
    have hL (x) : L t w x = L t w o := by
      unfold w
      rw [hlin t ht x, hlin t ht o, hS x]
    have hw (x) : w.val x = w.val o := by
      rcases le_total 0 (L t w o) with h | h
      · exact hmax t ht w (fun y => (hL y).symm ▸ h) x
      · have hn : 0 ≤ L t (-w) := by
          rw [map_neg]
          exact neg_nonneg.mpr (fun y => (hL y).symm ▸ h)
        exact neg_injective (hmax t ht (-w) hn x)
    have hdo : (dv t).val o = 0 := by
      apply ((hv t ht).2 o).unique
      apply (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs using (hv s hs).1
    have hzero : w = 0 := by
      apply Subtype.ext
      funext x
      change w.val x = 0
      rw [hw x]
      change (v t).val o - t * (dv t).val o = 0
      rw [(hv t ht).1, hdo, mul_zero, sub_zero]
    exact sub_eq_zero.mp hzero
  let h := (2 : ℝ) • v (1/2)
  have scale (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1) : v t = t • h := by
    apply Subtype.ext
    funext x
    exact linear_in_time (fun r => (v r).val x) (fun r => (dv r).val x)
      (fun r hr => (hv r hr).2 x)
      (fun r hr => congrArg (fun f : V => f.val x) (ode r hr)) t ht
  refine ⟨h, ?_, ?_⟩
  · intro t ht
    refine ⟨scale t ht, fun x => ?_⟩
    have he := hlin t ht x
    rw [ode t ht, sub_self, map_zero, Pi.zero_apply] at he
    exact (sub_eq_zero.mp he.symm).symm
  · intro x
    apply endpoint (Φ x) (ddc x h) γ hc
    intro t ht
    have hp := hpath t ht x
    dsimp only at hp
    rw [scale t ht, map_smul] at hp
    exact ⟨hp.2.choose, hp.1⟩
