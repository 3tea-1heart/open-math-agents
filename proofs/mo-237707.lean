import OMAStatements.S_mo_237707

open scoped unitInterval

namespace OMA.S_mo_237707

-- 平移中心并消去初值椭圆在第一坐标上的伸缩。
private noncomputable def signal (p : ℝ × ℝ) : ℂ :=
  ⟨(p.1 + 2 / 5) / 2, p.2 + 2 / 5⟩

private theorem signal_continuous : Continuous signal := by
  have h : signal = fun p : ℝ × ℝ =>
      (((p.1 + 2 / 5) / 2 : ℝ) : ℂ) + ((p.2 + 2 / 5 : ℝ) : ℂ) * Complex.I := by
    funext p
    apply Complex.ext <;> simp [signal]
  rw [h]
  fun_prop

private theorem signal_ne_zero {p : ℝ × ℝ} (hp : p ≠ (-2 / 5, -2 / 5)) :
    signal p ≠ 0 := by
  intro h
  apply hp
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  change (p.1 + 2 / 5) / 2 = 0 at hre
  change p.2 + 2 / 5 = 0 at him
  exact Prod.ext (by dsimp; linarith) (by dsimp; linarith)

-- 对一族避开零的闭路延拓初始对数。首尾之差的指数恒为 1，
-- 所以这个差始终留在指数映射的同一个离散纤维点上。
private theorem transport (f : I × I → ℂ) (hc : Continuous f)
    (hn : ∀ q, f q ≠ 0) (hloop : ∀ t : I, f (t, 0) = f (t, 1))
    (a : C(I, ℂ)) (ha : ∀ s : I, Complex.exp (a s) = f (0, s)) (t : I) :
    ∃ b : C(I, ℂ), (∀ s : I, Complex.exp (b s) = f (t, s)) ∧
      b 1 - b 0 = a 1 - a 0 := by
  let H : C(I × I, {z : ℂ // z ≠ 0}) :=
    ⟨fun q => ⟨f q, hn q⟩, hc.subtype_mk hn⟩
  have h0 : ∀ s : I, H (0, s) = (⟨_, Complex.exp_ne_zero (a s)⟩ : {z : ℂ // z ≠ 0}) :=
    fun s => Subtype.ext (ha s).symm
  let L := Complex.isCoveringMap_exp.liftHomotopy H a h0
  have hL (q : I × I) : Complex.exp (L q) = f q :=
    congrArg Subtype.val (congrFun (Complex.isCoveringMap_exp.liftHomotopy_lifts H a h0) q)
  have hstart (s : I) : L (0, s) = a s :=
    Complex.isCoveringMap_exp.liftHomotopy_zero H a h0 s
  have hd : Continuous fun r : I => L (r, 1) - L (r, 0) := by fun_prop
  have hexp (r : I) : Complex.exp (L (r, 1) - L (r, 0)) = 1 := by
    rw [Complex.exp_sub, hL, hL, ← hloop r, div_self (hn _)]
  refine ⟨⟨fun s => L (t, s), by fun_prop⟩, fun s => hL (t, s), ?_⟩
  change L (t, 1) - L (t, 0) = a 1 - a 0
  rw [← hstart 1, ← hstart 0]
  exact Complex.isCoveringMap_exp.const_of_comp hd
    (fun r r' => Subtype.ext ((hexp r).trans (hexp r').symm)) t 0

end OMA.S_mo_237707

open OMA.S_mo_237707

theorem OMA.solution : type_of% @OMA.S_mo_237707.main := by
  intro F m φ hm hinit hwind hc havoid t D hboundary hseam hcenter hD
  let a : C(I, ℂ) := ⟨fun s => (φ s : ℂ) * Complex.I, by fun_prop⟩
  let f := fun q : I × I => signal (F q.1 (m q))
  have ha (s : I) : Complex.exp (a s) = f (0, s) := by
    change Complex.exp ((φ s : ℂ) * Complex.I) = signal (F 0 (m (0, s)))
    rw [hinit s]
    apply Complex.ext
    · rw [Complex.exp_ofReal_mul_I_re]
      dsimp [signal]
      ring
    · rw [Complex.exp_ofReal_mul_I_im]
      dsimp [signal]
      ring
  have hloop (r : I) : f (r, 0) = f (r, 1) := by
    change signal (F r (m (r, 0))) = signal (F r (m (r, 1)))
    rw [hm r]
  obtain ⟨b, hb, hba⟩ := transport f (signal_continuous.comp hc)
    (fun q => signal_ne_zero (havoid q.1 q.2)) hloop a ha t
  by_contra hmiss
  let g := fun q : I × I => signal (F t (D q))
  have hn (q : I × I) : g q ≠ 0 := by
    apply signal_ne_zero
    rcases q with ⟨r, s⟩
    by_cases hr : r = 0
    · subst r
      rw [hboundary s]
      exact havoid t s
    · exact fun h => hmiss ⟨r, s, unitInterval.pos_iff_ne_zero.mpr hr, h⟩
  have hg (r : I) : g (r, 0) = g (r, 1) := by
    unfold g
    rw [hseam r]
  have hgb (s : I) : Complex.exp (b s) = g (0, s) := by
    rw [hb s]
    change signal (F t (m (t, s))) = signal (F t (D (0, s)))
    rw [hboundary s]
  obtain ⟨c, hc', hcb⟩ := transport g (signal_continuous.comp hD) hn hg b hgb 1
  have hconst : c 1 = c 0 := by
    apply Complex.isCoveringMap_exp.const_of_comp c.continuous
    intro s s'
    apply Subtype.ext
    change Complex.exp (c s) = Complex.exp (c s')
    rw [hc' s, hc' s']
    unfold g
    rw [hcenter s, hcenter s']
  have heq : a 1 = a 0 := sub_eq_zero.mp (by rw [← hba, ← hcb, hconst, sub_self])
  apply hwind
  simpa [a] using congrArg Complex.im heq
