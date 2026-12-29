import OMAStatements.S_mo_292150

/-!
# 由 SU(2) 轨道数据重构旗流形

* 用末行坐标计算旗流形的轨道空间，并将两个轨道空间的三个奇异点对齐。
* 在奇异点附近的三维球上，分别在两个闭半球构造截面。它们在去心赤道盘上
  的过渡函数由一个整数决定。利用避开奇异轨道的小圆盘证明该整数只能是 ±1。
* 逐点调整奇异轨道代表元，使过渡函数一致。最后在自由部分延拓等变同胚。
-/

open OMA.S_mo_292150 MulAction Filter Topology
namespace OrbitReconstruction

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Model M] [MulAction (SU 2) M]

theorem action_continuous (hs : smoothAction M) : ContinuousSMul (SU 2) M := by
  constructor
  rw [continuous_iff_continuousAt]
  rintro ⟨g,x⟩
  obtain ⟨U, F, ho, hu, hf, he⟩ := hs g x
  let i : SU 2 × M → Entries × M := fun p => (p.1.val, p.2)
  have hi : Continuous i := (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  have hc : ContinuousAt F (i (g,x)) := hf.continuousOn.continuousAt (ho.mem_nhds hu)
  apply (hc.comp (x := (g,x)) hi.continuousAt).congr
  filter_upwards [hi.continuousAt.preimage_mem_nhds (ho.mem_nhds hu)] with p hp
  exact he p.1 p.2 hp

omit [TopologicalSpace M] [ChartedSpace Model M] in
theorem singular_iff (x : M) :
    Quotient.mk _ x ∈ singularPoints M ↔ stabilizer (SU 2) x ≠ ⊥ := by
  constructor
  · rintro ⟨y, hy, h⟩
    obtain ⟨g, rfl⟩ := mem_orbit_iff.mp (orbitRel_apply.mp (Quotient.exact hy))
    intro hx
    apply h
    rw [stabilizer_smul_eq_stabilizer_map_conj, hx, Subgroup.map_bot]
  · exact fun h => ⟨x,rfl,h⟩

open scoped Matrix.Norms.Elementwise in
theorem compact_SU (n : ℕ) : CompactSpace (SU n) := by
  change CompactSpace ↥(Matrix.specialUnitaryGroup (Fin n) ℂ : Set (Matrix (Fin n) (Fin n) ℂ))
  apply isCompact_iff_compactSpace.mp
  have hd : IsClosed {a : Matrix (Fin n) (Fin n) ℂ | a.det = 1} :=
    isClosed_eq continuous_id.matrix_det continuous_const
  have hc : IsClosed (Matrix.specialUnitaryGroup (Fin n) ℂ : Set (Matrix (Fin n) (Fin n) ℂ)) :=
    isClosed_unitary.inter hd
  apply (isCompact_closedBall (0 : Matrix (Fin n) (Fin n) ℂ) 1).of_isClosed_subset hc
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  exact entrywise_sup_norm_bound_of_unitary (Matrix.mem_specialUnitaryGroup_iff.mp hx).1

theorem same_fibres {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [CompactSpace X] [T2Space Y] [T2Space Z]
    {f : X → Y} {g : X → Z} (hf : Continuous f) (hg : Continuous g)
    (sf : Function.Surjective f) (sg : Function.Surjective g)
    (he : ∀ x y, f x = f y ↔ g x = g y) : Nonempty (Y ≃ₜ Z) := by
  have eq : Setoid.ker f = Setoid.ker g := Setoid.ext he
  have h₁ : Quotient (Setoid.ker f) ≃ₜ Y :=
    IsQuotientMap.homeomorph (f := ⟨f, hf⟩) (IsQuotientMap.of_surjective_continuous sf hf)
  have h₂ : Quotient (Setoid.ker g) ≃ₜ Z :=
    IsQuotientMap.homeomorph (f := ⟨g, hg⟩) (IsQuotientMap.of_surjective_continuous sg hg)
  rw [eq] at h₁
  exact ⟨h₁.symm.trans h₂⟩

theorem diag_iff {n : ℕ} (g : SU n) : g ∈ diagonalTorus n ↔ g.val.IsDiag := by
  constructor
  · intro h
    refine Subgroup.closure_induction (p := fun a _ => a.val.IsDiag)
      ?_ Matrix.isDiag_one ?_ ?_ h
    · exact fun a ha i j hij => ha i j hij
    · intro a b _ _ ha hb i j hij
      change (a.val * b.val) i j = 0
      rw [Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro k _
      by_cases e : i = k
      · subst k
        rw [hb hij, mul_zero]
      · rw [ha e, zero_mul]
    · intro a _ ha
      exact ha.conjTranspose
  · exact fun h => Subgroup.subset_closure (fun i j hij => h hij)

theorem torus_closed (n : ℕ) : IsClosed (diagonalTorus n : Set (SU n)) := by
  have he : (diagonalTorus n : Set (SU n)) =
      ⋂ i : Fin n, ⋂ j : Fin n, ⋂ (_ : i ≠ j), {g : SU n | g.val i j = 0} := by
    ext g
    simp only [SetLike.mem_coe, diag_iff, Matrix.IsDiag, Pairwise, Set.mem_iInter, Set.mem_ofPred_eq]
  rw [he]
  refine isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun hij => ?_
  exact isClosed_eq (continuous_subtype_val.matrix_elem i j) continuous_const

theorem flag_t2 (n : ℕ) : T2Space (SU n ⧸ diagonalTorus n) := by
  let : IsClosed (diagonalTorus n : Set (SU n)) := torus_closed n
  let : ContinuousInv (SU n) := ⟨continuous_induced_rng.mpr continuous_subtype_val.star⟩
  let : IsTopologicalGroup (SU n) := {}
  infer_instance

open Set NormedSpace
open scoped ComplexConjugate Matrix
noncomputable section

abbrev V := EuclideanSpace ℂ (Fin 2)
abbrev E := EuclideanSpace ℝ (Fin 3)
abbrev G := SU 2

local instance : CompactSpace G := compact_SU 2
local instance : ContinuousInv G := ⟨continuous_induced_rng.mpr continuous_subtype_val.star⟩
local instance : IsTopologicalGroup G := {}

def col (g : G) : V := WithLp.toLp 2 (g.val.col 0)

theorem col_cont : Continuous col := by
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  exact fun i => continuous_subtype_val.matrix_elem i 0

theorem col_norm (g : G) : ‖col g‖ = 1 := by
  have h := (Matrix.mem_specialUnitaryGroup_iff.mp g.property).1.1
  have he := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => A 0 0) h
  change (g.valᴴ * g.val) 0 0 = (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 at he
  rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, Matrix.conjTranspose_apply,
    Matrix.one_apply_eq, Complex.star_def, mul_comm (conj (g.val 0 0)), mul_comm (conj (g.val 1 0)),
    Complex.mul_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at he
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_add, Complex.ofReal_one]
  exact he

theorem adj (a : G) : a.valᴴ = a.val.adjugate := by
    have h := Matrix.mem_specialUnitaryGroup_iff.mp a.property
    calc
      _ = a.valᴴ * (a.val * a.val.adjugate) := by rw [Matrix.mul_adjugate, h.2, one_smul, mul_one]
      _ = _ := by rw [← mul_assoc, show a.valᴴ * a.val = 1 from h.1.1, one_mul]

theorem col_inj : Function.Injective col := by
  intro g h e
  have e₀ (i : Fin 2) : g.val i 0 = h.val i 0 := congrArg (fun x : V => x i) e
  have e₁ (a : G) (j : Fin 2) := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => A 1 j) (adj a)
  apply Subtype.ext
  ext i j : 2
  fin_cases j
  · exact e₀ i
  · apply star_injective
    change g.valᴴ 1 i = h.valᴴ 1 i
    rw [e₁, e₁]
    fin_cases i <;> simp [Matrix.adjugate_fin_two, e₀]

theorem col_surj (v : V) (h : ‖v‖ = 1) : ∃ g, col g = v := by
  have s := congrArg (fun x : ℝ => x ^ 2) h
  simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, one_pow] at s
  have e : v 0 * conj (v 0) + v 1 * conj (v 1) = 1 := by
    rw [Complex.mul_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
    rw [← Complex.ofReal_add, s, Complex.ofReal_one]
  let A : Matrix (Fin 2) (Fin 2) ℂ := !![v 0, -conj (v 1); v 1, conj (v 0)]
  have ha : A ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
    apply Matrix.mem_specialUnitaryGroup_iff.mpr
    constructor
    · rw [Matrix.mem_unitaryGroup_iff]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [A, Matrix.mul_apply, Fin.sum_univ_two] <;> first | ring1 | linear_combination e
    · simp [A, Matrix.det_fin_two]
      linear_combination e
  refine ⟨⟨A,ha⟩, ?_⟩
  ext i
  fin_cases i <;> rfl

def unitOf (x : V) : G :=
  Function.invFun col (normalize x)

theorem unitOf_spec {x : V} (hx : x ≠ 0) : col (unitOf x) = normalize x :=
  Function.invFun_eq (col_surj _ (norm_normalize hx))

theorem unitOf_col (g : G) : unitOf (col g) = g := by
  apply col_inj
  rw [unitOf_spec (norm_ne_zero_iff.mp (by rw [col_norm]; exact one_ne_zero)),
    normalize_eq_self_of_norm_eq_one (col_norm g)]

theorem unitOf_cont : ContinuousOn unitOf {x : V | x ≠ 0} := by
  apply (col_cont.isClosedEmbedding col_inj).isInducing.continuousOn_iff.mpr
  have hn : ContinuousOn (normalize : V → V) {x | x ≠ 0} :=
    (continuous_norm.continuousOn.inv₀ (fun _ hx => norm_ne_zero_iff.mpr hx)).smul
      continuousOn_id
  exact hn.congr fun _ hx => unitOf_spec hx

/-- 三维欧氏空间闭集上的 SU(2) 值连续函数可以延拓到整个空间。 -/
theorem extend_G {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {i : X → E} (hi : Continuous i) (hin : Function.Injective i)
    {f : X → G} (hf : Continuous f) : ∃ u : E → G, Continuous u ∧ ∀ x, u (i x) = f x := by
  let : TietzeExtension.{0,0} V := TietzeExtension.of_tvs ℝ
  obtain ⟨F,hF⟩ := (⟨col ∘ f, col_cont.comp hf⟩ : C(X,V)).exists_extension'
    (hi.isClosedEmbedding hin)
  have he (x : X) : F (i x) = col (f x) := congrFun hF x
  obtain ⟨g,hg,hgf,-⟩ := F.continuous.exists_contDiff_approx 1
    (continuous_const (y := (1/8 : ℝ))) (fun _ => by norm_num)
  have hdim : Module.finrank ℝ E < Module.finrank ℝ V := by
    rw [← Module.finrank_mul_finrank ℝ ℂ V]
    simp [E, V, Complex.finrank_real_complex]
  obtain ⟨y,hy,hny⟩ := (hg.dense_compl_range_of_finrank_lt_finrank hdim).exists_dist_lt
    0 (show (0:ℝ) < 1/8 by norm_num)
  rw [dist_comm, dist_zero_right] at hny
  obtain ⟨w,hw₀,hw₁,hw⟩ := exists_continuous_zero_one_of_isClosed
    (isClosed_le (continuous_const (y := (1/2:ℝ))) F.continuous.norm)
    (isClosed_le F.continuous.norm (continuous_const (y := (1/4:ℝ))))
    (disjoint_left.mpr (fun x (h : 1/2 ≤ ‖F x‖) (k : ‖F x‖ ≤ 1/4) => by linarith))
  let u := fun x => F x + w x • (g x - F x - y)
  have hu : Continuous u := F.continuous.add
    (w.continuous.smul ((hg.continuous.sub F.continuous).sub continuous_const))
  have hn (x : E) : u x ≠ 0 := by
    by_cases h : ‖F x‖ ≤ 1/4
    · have hx : w x = 1 := hw₁ h
      have hux : u x = g x - y := by dsimp [u]; rw [hx,one_smul]; abel
      rw [hux]
      exact sub_ne_zero.mpr fun e => hy ⟨x,e⟩
    · have ha := hgf x
      rw [dist_eq_norm] at ha
      have hb : ‖w x • (g x - F x - y)‖ < 1/4 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw x).1]
        have := norm_sub_le (g x - F x) y
        exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (hw x).2) (by linarith)
      intro e
      rw [eq_neg_of_add_eq_zero_left (show w x • (g x - F x - y) + F x = 0 from
        (add_comm _ _).trans e), norm_neg] at hb
      exact h hb.le
  refine ⟨unitOf ∘ u, unitOf_cont.comp_continuous hu hn, fun x => ?_⟩
  have hx : w (i x) = 0 := hw₀ (show 1/2 ≤ ‖F (i x)‖ by rw [he, col_norm]; norm_num)
  simp [u,hx,he,unitOf_col]

def rho (g : G) : V →L[ℝ] V :=
  (Matrix.toEuclideanLin g.val).toContinuousLinearMap.restrictScalars ℝ

theorem rho_cont : Continuous (fun w : G × V => rho w.1 w.2) :=
  (PiLp.continuous_toLp 2 _).comp ((continuous_subtype_val.comp continuous_fst).matrix_mulVec
    ((PiLp.continuous_ofLp 2 _).comp continuous_snd))

theorem rho_col (g h : G) : rho g (col h) = col (g*h) := by
  ext i
  rfl

theorem rho_mul (g h : G) (x : V) : rho (g*h) x = rho g (rho h x) := by
  change WithLp.toLp 2 ((g.val * h.val) *ᵥ x.ofLp) =
    WithLp.toLp 2 (g.val *ᵥ h.val *ᵥ x.ofLp)
  rw [Matrix.mulVec_mulVec]

theorem rho_norm (g : G) (x : V) : ‖rho g x‖ = ‖x‖ := by
  by_cases h : x = 0
  · simp [h]
  have e : x = ‖x‖ • col (unitOf x) := by rw [unitOf_spec h, norm_smul_normalize]
  calc
    _ = ‖rho g (‖x‖ • col (unitOf x))‖ := congrArg (fun v => ‖rho g v‖) e
    _ = _ := by rw [map_smul, rho_col, norm_smul, col_norm, mul_one, norm_norm]

theorem unitOf_rho (g : G) {x : V} (h : x ≠ 0) : unitOf (rho g x) = g * unitOf x := by
  have hn : rho g x ≠ 0 := norm_ne_zero_iff.mp (by rw [rho_norm]; exact norm_ne_zero_iff.mpr h)
  apply col_inj
  rw [unitOf_spec hn, ← rho_col, unitOf_spec h, NormedSpace.normalize, NormedSpace.normalize, rho_norm, map_smul]

open MeasureTheory

section Action
variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [MulAction G X] [ContinuousSMul G X]

/-- 在一个轨道上指定等变映射，再对任意连续延拓作 Haar 平均。 -/
theorem average_orbit {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] (r : G → W →L[ℝ] W)
    (hc : Continuous (fun w : G × W => r w.1 w.2))
    (hm : ∀ g h v, r (g*h) v = r g (r h v))
    (x : X) (a : G → W) (ha : Continuous a)
    (he : ∀ g h, a (g*h) = r g (a h))
    (hs : ∀ g h : G, g • x = h • x → a g = a h) :
    ∃ F : X → W, Continuous F ∧ F x = a 1 ∧ ∀ g y, F (g • y) = r g (F y) := by
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  let μ : Measure G := Measure.haarMeasure ⊤
  have : IsProbabilityMeasure μ := ⟨Measure.haarMeasure_self (K₀ := ⊤)⟩
  let A := Set.range (fun g : G => g • x)
  have hA : IsCompact A := isCompact_range (continuous_id.smul continuous_const)
  let p : G → A := Set.rangeFactorization (fun g : G => g • x)
  have hp : IsQuotientMap p := .of_surjective_continuous Set.rangeFactorization_surjective
    ((continuous_id.smul continuous_const).subtype_mk _)
  let b : A → W := a ∘ Function.surjInv hp.surjective
  have hb (g : G) : b (p g) = a g := hs _ _ (congrArg Subtype.val
    (Function.surjInv_eq hp.surjective (p g)))
  have hbc : Continuous b := hp.continuous_iff.mpr (by rw [show b ∘ p = a from funext hb]; exact ha)
  have : TietzeExtension W := TietzeExtension.of_tvs ℝ
  obtain ⟨f,hf⟩ := (⟨b,hbc⟩ : C(A,W)).exists_restrict_eq hA.isClosed
  have hfx (g : G) : f (g • x) = a g := (DFunLike.congr_fun hf (p g)).trans (hb g)
  let k : X → G → W := fun y g => r g (f (g⁻¹ • y))
  have hk : Continuous k.uncurry :=
    hc.comp (continuous_snd.prodMk (f.continuous.comp (continuous_snd.inv.smul continuous_fst)))
  refine ⟨fun y => ∫ g, k y g ∂μ, ?_, ?_, ?_⟩
  · apply continuousOn_univ.mp
    exact continuousOn_integral_of_compact_support isCompact_univ hk.continuousOn
      (fun _ _ _ h => (h trivial).elim)
  · have h (g : G) : k x g = a 1 := by dsimp [k]; rw [hfx, ← he, mul_inv_cancel]
    simp [h]
  · intro g y
    have hi : Integrable (k y) μ :=
      (show Continuous (k y) from hk.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [← (r g).integral_comp_comm hi]
    exact (integral_mul_left_eq_self (μ := μ) (k (g • y)) g).symm.trans (by
      congr 1
      funext t
      dsimp [k]
      rw [hm, mul_inv_rev, mul_smul, inv_smul_smul])

theorem free_coordinate (x : X) (h : stabilizer G x = ⊥) :
    ∃ (U : Set X) (c : X → G), IsOpen U ∧ x ∈ U ∧ ContinuousOn c U ∧
      ∀ y ∈ U, ∀ g : G, g • y ∈ U ∧ c (g • y) = g * c y := by
  have inj (g k : G) (e : g • x = k • x) : col g = col k := by
    have hk : k⁻¹ * g ∈ stabilizer G x := by
      rw [mem_stabilizer_iff, mul_smul, e, inv_smul_smul]
    rw [h, Subgroup.mem_bot, inv_mul_eq_one] at hk
    rw [hk]
  obtain ⟨F,hc,hx,he⟩ := average_orbit rho rho_cont rho_mul x col col_cont
    (fun g h => (rho_col g h).symm) inj
  refine ⟨{y | F y ≠ 0}, unitOf ∘ F, isOpen_ne_fun hc continuous_const, ?_,
    unitOf_cont.comp hc.continuousOn (fun _ h => h), ?_⟩
  · exact norm_ne_zero_iff.mp (by rw [hx,col_norm]; exact one_ne_zero)
  · intro y hy g
    change F y ≠ 0 at hy
    change F (g • y) ≠ 0 ∧ unitOf (F (g • y)) = g * unitOf (F y)
    rw [he, unitOf_rho g hy]
    exact ⟨norm_ne_zero_iff.mp (by rw [rho_norm]; exact norm_ne_zero_iff.mpr hy),rfl⟩

end Action

section Base

variable {B X Y : Type*} [TopologicalSpace B] [TopologicalSpace X] [TopologicalSpace Y]
    [MulAction G X] [MulAction G Y]

structure Projection (p : X → B) : Prop where
  cont : Continuous p
  onto : Function.Surjective p
  fibre : ∀ x y, p x = p y ↔ ∃ g : G, g • x = y

variable {p : X → B} {q : Y → B} {s t : Set B}

theorem Projection.inv (P : Projection p) (g : G) (x : X) : p (g • x) = p x :=
  ((P.fibre _ _).mpr ⟨g,rfl⟩).symm

structure Gauge (p : X → B) (s : Set B) (c : X → G) : Prop where
  cont : ContinuousOn c (p ⁻¹' s)
  equiv : ∀ x, p x ∈ s → ∀ g : G, c (g • x) = g * c x

structure MatchOn (p : X → B) (q : Y → B) (s : Set B) (f : X → Y) : Prop where
  cont : ContinuousOn f (p ⁻¹' s)
  proj : ∀ x, p x ∈ s → q (f x) = p x
  equiv : ∀ x, p x ∈ s → ∀ g : G, f (g • x) = g • f x
  inj : InjOn f (p ⁻¹' s)

omit [TopologicalSpace B] in
theorem Gauge.mono {c : X → G} (h : Gauge p t c) (hst : s ⊆ t) : Gauge p s c :=
  ⟨h.cont.mono (preimage_mono hst), fun x hx => h.equiv x (hst hx)⟩

omit [TopologicalSpace B] in
theorem MatchOn.mono {f : X → Y} (h : MatchOn p q t f) (hst : s ⊆ t) : MatchOn p q s f :=
  ⟨h.cont.mono (preimage_mono hst), fun x hx => h.proj x (hst hx),
    fun x hx => h.equiv x (hst hx), h.inj.mono (preimage_mono hst)⟩

theorem MatchOn.congr (P : Projection p) {f f' : X → Y} (h : MatchOn p q s f)
    (e : EqOn f' f (p ⁻¹' s)) : MatchOn p q s f' := by
  refine ⟨h.cont.congr e, fun x hx => ?_, fun x hx g => ?_, ?_⟩
  · rw [e (show x ∈ p ⁻¹' s from hx), h.proj x hx]
  · have h' : g • x ∈ p ⁻¹' s := by rw [mem_preimage, P.inv]; exact hx
    rw [e h', e (show x ∈ p ⁻¹' s from hx), h.equiv x hx]
  · intro x hx y hy hxy
    exact h.inj hx hy ((e hx).symm.trans (hxy.trans (e hy)))

theorem join_match (P : Projection p) (hs : IsClosed s) (ht : IsClosed t)
    {f g : X → Y} (hf : MatchOn p q s f) (hg : MatchOn p q t g)
    (he : ∀ x, p x ∈ s → p x ∈ t → f x = g x) :
    ∃ u, MatchOn p q (s ∪ t) u ∧ EqOn u f (p ⁻¹' s) := by
  classical
  let u : X → Y := (p ⁻¹' s).piecewise f g
  have e : EqOn u f (p ⁻¹' s) := piecewise_eqOn _ _ _
  have a := hf.congr P e
  have b : MatchOn p q t u := by
    apply hg.congr P
    intro x hx
    by_cases h : x ∈ p ⁻¹' s
    · exact (e h).trans (he x h hx)
    · exact piecewise_eq_of_notMem _ _ _ h
  have h (x) (hx : p x ∈ s ∪ t) : q (u x) = p x := hx.elim (a.proj x) (b.proj x)
  refine ⟨u, ⟨a.cont.union_of_isClosed b.cont (hs.preimage P.cont) (ht.preimage P.cont), h,
    fun x hx => hx.elim (a.equiv x) (b.equiv x), ?_⟩, e⟩
  intro x hx y hy hxy
  have ep := (h x hx).symm.trans ((congrArg q hxy).trans (h y hy))
  exact Or.elim hx (fun h₁ => a.inj h₁ (show p y ∈ s from ep ▸ h₁) hxy)
    (fun h₁ => b.inj h₁ (show p y ∈ t from ep ▸ h₁) hxy)

variable [T2Space B] [CompactSpace X] [ContinuousSMul G X]

theorem Projection.gauge [T2Space X] (P : Projection p) {b : B}
    (hb : ∀ x, p x = b → stabilizer G x = ⊥) :
    ∃ s ∈ 𝓝 b, ∃ c, Gauge p s c := by
  obtain ⟨x,rfl⟩ := P.onto b
  obtain ⟨U,c,ho,hx,hc,he⟩ := free_coordinate x (hb x rfl)
  let s := (p '' Uᶜ)ᶜ
  have hsub : p ⁻¹' s ⊆ U := by
    intro z hz
    exact by_contra fun h => hz ⟨z,h,rfl⟩
  have hs : p x ∈ s := by
    rintro ⟨z,hz,h⟩
    obtain ⟨g,rfl⟩ := (P.fibre x z).mp h.symm
    exact hz (he x hx g).1
  exact ⟨s,(P.cont.isClosedMap _ ho.isClosed_compl).isOpen_compl.mem_nhds hs,
    c,hc.mono hsub, fun y hy g => (he y (hsub hy) g).2⟩

theorem Gauge.section_exists (P : Projection p) {c : X → G} (h : Gauge p s c) :
    ∃ a : B → X, ContinuousOn a s ∧ (∀ b, p (a b) = b) ∧ ∀ x, p x ∈ s → c x • a (p x) = x := by
  let r := Function.surjInv P.onto
  have hr (b) : p (r b) = b := Function.surjInv_eq _ _
  let a := fun b => (c (r b))⁻¹ • r b
  have ha (x) (hx : p x ∈ s) : a (p x) = (c x)⁻¹ • x := by
    obtain ⟨g,hg⟩ := (P.fibre x (r (p x))).mp (hr _).symm
    dsimp [a]
    rw [← hg,h.equiv x hx,mul_inv_rev,mul_smul,inv_smul_smul]
  refine ⟨a, ?_, fun b => (P.inv _ _).trans (hr b), fun x hx => by rw [ha x hx,smul_inv_smul]⟩
  have hp : IsQuotientMap (s.restrictPreimage p) :=
    (P.cont.isClosedMap.restrictPreimage s).isQuotientMap P.cont.restrictPreimage
      (P.onto.restrictPreimage _)
  rw [continuousOn_iff_continuous_domRestrict, hp.continuous_iff]
  have hh : ContinuousOn (a ∘ p) (p ⁻¹' s) :=
    (h.cont.inv.smul continuousOn_id).congr fun x hx => ha x hx
  exact continuousOn_iff_continuous_domRestrict.mp hh

variable [CompactSpace Y] [ContinuousSMul G Y]

theorem attach_free (P : Projection p) (Q : Projection q)
    (hs : IsClosed s) (ht : IsCompact t) {f : X → Y} (hf : MatchOn p q s f)
    {c : X → G} {d : Y → G} (hc : Gauge p t c) (hd : Gauge q t d)
    {i : B → E} (hi : ContinuousOn i t) (hin : InjOn i t) :
    ∃ u, MatchOn p q (s ∪ t) u ∧ EqOn u f (p ⁻¹' s) := by
  obtain ⟨a,ha,hpa,hca⟩ := hc.section_exists P
  obtain ⟨b,hb,hqb,hdb⟩ := hd.section_exists Q
  let w := d ∘ f ∘ a
  have hfa : MapsTo a (s ∩ t) (p ⁻¹' s) := fun x hx => by rw [mem_preimage,hpa]; exact hx.1
  have hw : ContinuousOn w (s ∩ t) := by
    apply hd.cont.comp (hf.cont.comp (ha.mono inter_subset_right) hfa)
    intro x hx
    rw [mem_preimage, Function.comp_apply, hf.proj _ (hfa hx), hpa]
    exact hx.2
  have : CompactSpace (s ∩ t : Set B) := isCompact_iff_compactSpace.mp (ht.inter_left hs)
  obtain ⟨v,hv,he⟩ := extend_G
    (continuousOn_iff_continuous_domRestrict.mp (hi.mono (show s ∩ t ⊆ t from inter_subset_right)))
    (fun x y e => Subtype.ext (hin x.prop.2 y.prop.2 e))
    (continuousOn_iff_continuous_domRestrict.mp hw)
  let g (x : X) := (c x * v (i (p x))) • b (p x)
  have hg : ∀ x, p x ∈ t → q (g x) = p x := fun x _ => (Q.inv _ _).trans (hqb _)
  have H : MatchOn p q t g := by
    refine ⟨?_, hg, ?_, ?_⟩
    · have hp : MapsTo p (p ⁻¹' t) t := fun _ h => h
      exact (hc.cont.mul (hv.comp_continuousOn (hi.comp P.cont.continuousOn hp))).smul
        (hb.comp P.cont.continuousOn hp)
    · intro x hx k
      dsimp [g]
      rw [P.inv, hc.equiv x hx, mul_assoc, mul_smul]
    · intro x hx y hy hxy
      have ep := (hg _ hx).symm.trans ((congrArg q hxy).trans (hg _ hy))
      have hbt : q (b (p y)) ∈ t := by rw [hqb]; exact hy
      dsimp [g] at hxy
      rw [ep] at hxy
      have hde := congrArg d hxy
      rw [hd.equiv _ hbt, hd.equiv _ hbt] at hde
      have e : c x = c y := mul_right_cancel (mul_right_cancel hde)
      exact (hca x hx).symm.trans (by rw [ep,e,hca y hy])
  apply join_match P hs ht.isClosed hf H
  intro x hx hy
  have hvx : v (i (p x)) = d (f (a (p x))) := he ⟨p x,hx,hy⟩
  have has : p (a (p x)) ∈ s := by rw [hpa]; exact hx
  have eq := (hf.proj _ has).trans (hpa _)
  have hat : q (f (a (p x))) ∈ t := eq.symm ▸ hy
  have eq' := hdb _ hat
  rw [eq] at eq'
  dsimp [g]
  rw [hvx,mul_smul,eq',← hf.equiv _ has,hca _ hy]

variable [CompactSpace B] [T2Space X] [T2Space Y]

/-- 有限覆盖归纳，每次保留已经在闭集上构造好的同构。 -/
theorem extend_regular [ChartedSpace E B] (P : Projection p) (Q : Projection q)
    (k : Set B) (hk : IsCompact k)
    (hx : ∀ x, p x ∈ k → stabilizer G x = ⊥)
    (hy : ∀ y, q y ∈ k → stabilizer G y = ⊥) :
    ∀ s, IsClosed s → ∀ f, MatchOn p q s f →
      ∃ t, IsClosed t ∧ s ∪ k ⊆ t ∧ ∃ u, MatchOn p q t u ∧ EqOn u f (p ⁻¹' s) := by
  let A := fun l : Set B => ∀ s, IsClosed s → ∀ f, MatchOn p q s f →
    ∃ t, IsClosed t ∧ s ∪ l ⊆ t ∧ ∃ u, MatchOn p q t u ∧ EqOn u f (p ⁻¹' s)
  apply hk.induction_on (p := A)
  · exact fun s hs f hf => ⟨s,hs,by simp,f,hf,fun _ _ => rfl⟩
  · intro l l' h h' s hs f hf
    obtain ⟨t,ht,hsub,u,hu,e⟩ := h' s hs f hf
    exact ⟨t,ht,(union_subset_union_right _ h).trans hsub,u,hu,e⟩
  · intro l l' h h' s hs f hf
    obtain ⟨t,ht,hsub,u,hu,e⟩ := h s hs f hf
    obtain ⟨t',ht',hsub',v,hv,e'⟩ := h' t ht u hu
    have hst : s ⊆ t := subset_union_left.trans hsub
    refine ⟨t',ht',?_,v,hv,(e'.mono (preimage_mono hst)).trans e⟩
    rw [← union_assoc]
    exact (union_subset_union_left _ hsub).trans hsub'
  · intro b hb
    obtain ⟨r,hr,c,hc⟩ := P.gauge (b := b) fun x e => hx x (e.symm ▸ hb)
    obtain ⟨r',hr',d,hd⟩ := Q.gauge (b := b) fun x e => hy x (e.symm ▸ hb)
    let i := chartAt E b
    obtain ⟨t,ht,htc,hts⟩ := exists_mem_nhds_isClosed_subset (inter_mem (inter_mem hr hr')
      (i.open_source.mem_nhds (mem_chart_source E b)))
    refine ⟨t,mem_nhdsWithin_of_mem_nhds ht,?_⟩
    intro s hs f hf
    obtain ⟨u,hu,e⟩ := attach_free P Q hs htc.isCompact hf
      (hc.mono (fun _ h => (hts h).1.1)) (hd.mono (fun _ h => (hts h).1.2))
      (i.continuousOn.mono (fun _ h => (hts h).2)) (i.injOn.mono (fun _ h => (hts h).2))
    exact ⟨s ∪ t,hs.union htc,Subset.rfl,u,hu,e⟩

omit [CompactSpace B] [CompactSpace X] [CompactSpace Y] [T2Space X] [T2Space Y]
    [ContinuousSMul G X] [ContinuousSMul G Y] in
theorem match_finite [RegularSpace B] [Nonempty Y] (P : Projection p)
    {D : Set B} (hD : D.Finite)
    (hl : ∀ b ∈ D, ∃ t ∈ 𝓝 b, ∃ f, MatchOn p q t f) :
    ∃ s, IsClosed s ∧ D ⊆ interior s ∧ ∃ f, MatchOn p q s f := by
  classical
  induction D, hD using Set.Finite.induction_on with
  | empty =>
    refine ⟨∅, isClosed_empty, empty_subset _, fun _ => Classical.arbitrary Y, ?_⟩
    constructor <;> simp
  | @insert b D hb hD ih =>
    obtain ⟨s,hs,hsub,f,hf⟩ := ih fun x hx => hl x (.inr hx)
    obtain ⟨t,ht,g,hg⟩ := hl b (mem_insert b _)
    obtain ⟨u,hu,huc,hu'⟩ := exists_mem_nhds_isClosed_subset
      (inter_mem ht (hD.isClosed.isOpen_compl.mem_nhds hb))
    let r := s ∩ (interior u)ᶜ
    have hr : IsClosed r := hs.inter isOpen_interior.isClosed_compl
    have hd : D ⊆ interior r := by
      intro x hx
      apply mem_interior_iff_mem_nhds.mpr
      exact inter_mem (mem_interior_iff_mem_nhds.mp (hsub hx))
        (mem_of_superset (huc.isOpen_compl.mem_nhds (show x ∉ u from fun e => (hu' e).2 hx))
          (compl_subset_compl.mpr interior_subset))
    obtain ⟨v,hv,hvc,hv'⟩ := exists_mem_nhds_isClosed_subset
      (show interior u ∈ 𝓝 b from interior_mem_nhds.mpr hu)
    obtain ⟨w,hw,-⟩ := join_match P hr hvc (hf.mono inter_subset_left)
      (hg.mono (fun _ h => (hu' (interior_subset (hv' h))).1))
      (fun _ h₁ h₂ => (h₁.2 (hv' h₂)).elim)
    exact ⟨r ∪ v,hr.union hvc,insert_subset
      (interior_mono subset_union_right (mem_interior_iff_mem_nhds.mpr hv))
      (hd.trans (interior_mono subset_union_left)),w,hw⟩

theorem compare_local [ChartedSpace E B] [Nonempty Y] (P : Projection p) (Q : Projection q)
    {D : Set B} (hD : D.Finite)
    (hx : ∀ x, p x ∉ D → stabilizer G x = ⊥)
    (hy : ∀ y, q y ∉ D → stabilizer G y = ⊥)
    (hl : ∀ b ∈ D, ∃ t ∈ 𝓝 b, ∃ f, MatchOn p q t f) :
    Nonempty (X ≃ₜ Y) := by
  obtain ⟨s,hs,hd,f,hf⟩ := match_finite P hD hl
  obtain ⟨t,-,ht,g,hg,-⟩ := extend_regular P Q (interior s)ᶜ
    isOpen_interior.isClosed_compl.isCompact
    (fun x h => hx x (fun e => h (hd e))) (fun y h => hy y (fun e => h (hd e))) s hs f hf
  have hu : ∀ b, b ∈ t := by
    intro b
    by_cases h : b ∈ interior s
    · exact ht (Or.inl (interior_subset h))
    · exact ht (Or.inr h)
  have hc : Continuous g := continuousOn_univ.mp (hg.cont.mono fun x _ => hu (p x))
  have hi : Function.Injective g := fun x y => hg.inj (hu (p x)) (hu (p y))
  have ho : Function.Surjective g := by
    intro y
    obtain ⟨x,h⟩ := P.onto (q y)
    obtain ⟨a,ha⟩ := (Q.fibre _ _).mp ((hg.proj x (hu _)).trans h)
    exact ⟨a • x,(hg.equiv x (hu _) a).trans ha⟩
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g ⟨hi,ho⟩) hc⟩

end Base

abbrev S := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
abbrev Flag := SU 3 ⧸ diagonalTorus 3

def orbitProjection (e : OrbitSpace M ≃ₜ S) (x : M) := e (Quotient.mk _ x)

omit [ChartedSpace Model M] in
theorem orbit_free (e : OrbitSpace M ≃ₜ S) (x : M)
    (h : orbitProjection e x ∉ e '' singularPoints M) : stabilizer G x = ⊥ := by
  by_contra hn
  exact h ⟨_,(singular_iff x).mpr hn,rfl⟩

omit [ChartedSpace Model M] in
theorem orbit_projection (e : OrbitSpace M ≃ₜ S) : Projection (orbitProjection e) := by
  refine ⟨e.continuous.comp continuous_quotient_mk', e.surjective.comp Quotient.mk_surjective, ?_⟩
  intro x y
  change e _ = e _ ↔ _
  rw [e.injective.eq_iff, eq_comm, Quotient.eq, orbitRel_apply, mem_orbit_iff]

theorem compare_flag [T2Space M] [CompactSpace M]
    (hs : smoothAction M) (e : OrbitSpace M ≃ₜ S)
    (h3 : (singularPoints M).encard = 3)
    [MulAction G Flag] [ContinuousSMul G Flag]
    {q : Flag → S} (Q : Projection q)
    (hf : ∀ y, q y ∉ e '' singularPoints M → stabilizer G y = ⊥)
    (hl : ∀ b ∈ e '' singularPoints M, ∃ t ∈ 𝓝 b, ∃ f, MatchOn (orbitProjection e) q t f) :
    Nonempty (M ≃ₜ Flag) := by
  have : ContinuousSMul G M := action_continuous hs
  have : T2Space Flag := flag_t2 3
  have : CompactSpace (SU 3) := compact_SU 3
  have : CompactSpace Flag := by unfold Flag; infer_instance
  have hfin : (singularPoints M).Finite := Set.encard_ne_top_iff.mp (by rw [h3]; simp)
  exact compare_local (orbit_projection e) Q (hfin.image e) (orbit_free e) hf hl

section BlockAction

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

def block (A : Mat 2) : Mat 3 :=
  !![A 0 0, A 0 1, 0; A 1 0, A 1 1, 0; 0, 0, 1]

theorem block_mul (a b : Mat 2) : block (a * b) = block a * block b := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [block, Matrix.mul_apply, Fin.sum_univ_succ]

theorem block_star (a : Mat 2) : block (star a) = star (block a) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [block]

theorem block_one : block 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [block]

theorem block_det (a : Mat 2) : (block a).det = a.det := by
  simp [block,Matrix.det_fin_three,Matrix.det_fin_two]

theorem block_inj : Function.Injective block := by
  intro A B e
  ext i j
  have h := congrArg (fun m : Mat 3 => m (Fin.castSucc i) (Fin.castSucc j)) e
  fin_cases i <;> fin_cases j <;> exact h

theorem block_su (a : Mat 2) :
    block a ∈ Matrix.specialUnitaryGroup _ ℂ ↔ a ∈ Matrix.specialUnitaryGroup _ ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff,Matrix.mem_specialUnitaryGroup_iff,
    Matrix.mem_unitaryGroup_iff, Matrix.mem_unitaryGroup_iff, ← block_star, ← block_mul,
    block_det, ← block_one, block_inj.eq_iff]

def inc : G →* SU 3 where
  toFun g := ⟨block g.val,(block_su _).mpr g.property⟩
  map_one' := Subtype.ext block_one
  map_mul' _ _ := Subtype.ext (block_mul _ _)

theorem inc_inj : Function.Injective inc := fun _ _ h =>
  Subtype.ext (block_inj (congrArg Subtype.val h))

theorem inc_cont : Continuous inc := by
  apply continuous_induced_rng.mpr
  change Continuous (fun g : G => block g.val)
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j <;> simp [block] <;>
    first | exact continuous_const | exact continuous_subtype_val.matrix_elem _ _

local instance blockAction : MulAction G Flag := MulAction.compHom Flag inc
local instance blockContinuous : ContinuousSMul G Flag := MulAction.continuousSMul_compHom inc_cont

def row (a : SU 3) : Fin 3 → ℂ := a.val 2

theorem row_action (g : G) (a : SU 3) : row (inc g * a) = row a := by
  ext i
  change (block g.val * a.val) 2 i = a.val 2 i
  simp [Matrix.mul_apply,Fin.sum_univ_succ,block]

theorem row_diag (a t : SU 3) (ht : t ∈ diagonalTorus 3) (i : Fin 3) :
    row (a*t) i = row a i * t.val i i := by
  change (a.val * t.val) 2 i = _
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · rfl
  · intro j _ h
    rw [(diag_iff _).mp ht h,mul_zero]
  · simp

theorem block_of_row (g : SU 3) (h : row g = row 1) : ∃ a, inc a = g := by
  have hl (i : Fin 3) : g.val 2 i = (1 : Mat 3) 2 i := congrFun h i
  have hr (i : Fin 3) : g.val i 2 = (1 : Mat 3) i 2 := by
    have e : g.val * g.valᴴ = 1 := (Matrix.mem_specialUnitaryGroup_iff.mp g.property).1.2
    have he := congrArg (fun a : Mat 3 => a i 2) e
    simpa [Matrix.mul_apply,Fin.sum_univ_three,hl] using he
  let a : Mat 2 := !![g.val 0 0,g.val 0 1; g.val 1 0,g.val 1 1]
  have ha : block a = g.val := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [block,a,hl,hr]
  exact ⟨⟨a,(block_su _).mp (ha.symm ▸ g.property)⟩,Subtype.ext ha⟩

theorem same_row (a b : SU 3) (h : row a = row b) : ∃ g, inc g * a = b := by
  have he : row (b*a⁻¹) = row (a*a⁻¹) := by
    ext j
    change (b.val * (a⁻¹ : SU 3).val) 2 j = (a.val * (a⁻¹ : SU 3).val) 2 j
    rw [Matrix.mul_apply,Matrix.mul_apply]
    exact Finset.sum_congr rfl fun i _ => congrArg (· * (a⁻¹ : SU 3).val i j) (congrFun h.symm i)
  rw [mul_inv_cancel] at he
  obtain ⟨g,hg⟩ := block_of_row _ he
  exact ⟨g,by rw [hg,inv_mul_cancel_right]⟩

theorem row_norm (a : SU 3) : ∑ i, ‖row a i‖ ^ 2 = 1 := by
  have e : a.val * a.valᴴ = 1 := (Matrix.mem_specialUnitaryGroup_iff.mp a.property).1.2
  have he := congrArg (fun A : Mat 3 => A 2 2) e
  apply Complex.ofReal_injective
  simpa [Matrix.mul_apply,Complex.mul_conj,Complex.normSq_eq_norm_sq,row] using he

theorem diag_prod {t : SU 3} (h : t ∈ diagonalTorus 3) :
    ∏ i, t.val i i = 1 := by
  have he := (Matrix.mem_specialUnitaryGroup_iff.mp t.property).2
  have e : t.val = Matrix.diagonal (fun i => t.val i i) := by
    ext i j
    by_cases hij : i = j
    · subst j; simp
    · rw [(diag_iff _).mp h hij, Matrix.diagonal_apply_ne _ hij]
  exact Matrix.det_diagonal.symm.trans ((congrArg Matrix.det e.symm).trans he)

theorem diag_norm {t : SU 3} (h : t ∈ diagonalTorus 3) (i : Fin 3) :
    ‖t.val i i‖ = 1 := by
  have e : t.val * t.valᴴ = 1 := (Matrix.mem_specialUnitaryGroup_iff.mp t.property).1.2
  have he := congrArg (fun A : Mat 3 => A i i) e
  change (t.val * t.valᴴ) i i = (1 : Mat 3) i i at he
  rw [Matrix.mul_apply,Finset.sum_eq_single i, Matrix.conjTranspose_apply, Complex.star_def,
    Complex.mul_conj,Complex.normSq_eq_norm_sq, Matrix.one_apply_eq] at he
  · rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow]
    exact Complex.ofReal_injective (he.trans Complex.ofReal_one.symm)
  · intro j _ hj; rw [(diag_iff _).mp h hj.symm,zero_mul]
  · simp

def tilt (r w : ℂ) : Mat 3 := !![1,0,0; 0,conj w,-conj r; 0,r,w]

theorem tilt_mem {r w : ℂ} (h : ‖r‖^2 + ‖w‖^2 = 1) :
    tilt r w ∈ Matrix.specialUnitaryGroup _ ℂ := by
  have e : r * conj r + w * conj w = 1 := by
    rw [Complex.mul_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq,
      ← Complex.ofReal_add, h, Complex.ofReal_one]
  rw [Matrix.mem_specialUnitaryGroup_iff,Matrix.mem_unitaryGroup_iff]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [tilt,Matrix.mul_apply,Fin.sum_univ_succ] <;>
      first | ring1 | linear_combination e
  · simp [tilt,Matrix.det_fin_three]
    linear_combination e

theorem row_exists (v : Fin 3 → ℂ) (hv : ∑ i, ‖v i‖^2 = 1) : ∃ a, row a = v := by
  let x : V := WithLp.toLp 2 ![v 0,conj (v 1)]
  have h : ‖(‖x‖ : ℂ)‖^2 + ‖v 2‖^2 = 1 := by
    simpa [x,EuclideanSpace.norm_sq_eq,Fin.sum_univ_succ,add_assoc] using hv
  let A : SU 3 := ⟨tilt ‖x‖ (v 2),tilt_mem h⟩
  by_cases hx : x = 0
  · have e₀ : v 0 = 0 := congrArg (fun z : V => z 0) hx
    have e₁ : conj (v 1) = 0 := congrArg (fun z : V => z 1) hx
    rw [map_eq_zero] at e₁
    refine ⟨A,?_⟩
    ext i
    fin_cases i <;> simp [A,tilt,row,hx,e₀,e₁]
  let u := normalize x
  let B : Mat 2 := !![u 1,-conj (u 0); u 0,conj (u 1)]
  have hu : ‖u‖ = 1 := norm_normalize hx
  have hh := congrArg (fun z : ℝ => z ^ 2) hu
  simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, one_pow] at hh
  have e : u 0 * conj (u 0) + u 1 * conj (u 1) = 1 := by
    rw [Complex.mul_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq,
      ← Complex.ofReal_add, hh, Complex.ofReal_one]
  have hm : B ∈ Matrix.specialUnitaryGroup _ ℂ := by
    rw [Matrix.mem_specialUnitaryGroup_iff,Matrix.mem_unitaryGroup_iff]
    constructor
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [B, Matrix.mul_apply, Fin.sum_univ_two] <;> first | ring1 | linear_combination e
    · simp [B, Matrix.det_fin_two]
      linear_combination e
  have e₀ : (‖x‖ : ℂ) * u 0 = v 0 := congrArg (fun z : V => z 0) (norm_smul_normalize x)
  have e₁ : (‖x‖ : ℂ) * u 1 = conj (v 1) := congrArg (fun z : V => z 1) (norm_smul_normalize x)
  have e₂ : (‖x‖ : ℂ) * conj (u 1) = v 1 := by simpa using congrArg (conj : ℂ → ℂ) e₁
  refine ⟨A * inc ⟨B,hm⟩,?_⟩
  ext i
  change (tilt ‖x‖ (v 2) * block B) 2 i = _
  fin_cases i <;> simp [Matrix.mul_apply,Fin.sum_univ_succ,tilt,block,B,e₀,e₂]

theorem phase_lift (a b : SU 3) (hn : ∀ i, ‖row a i‖ = ‖row b i‖)
    (he : ∏ i, row a i = ∏ i, row b i) :
    ∃ t ∈ diagonalTorus 3, row (a*t) = row b := by
  classical
  let d (i) := if row a i = 0 then (1:ℂ) else row b i / row a i
  have hdn (i) : ‖d i‖ = 1 := by
    dsimp [d]
    split
    · exact norm_one
    · next h => rw [norm_div, ← hn,div_self (norm_ne_zero_iff.mpr h)]
  have hde (i) : row a i * d i = row b i := by
    dsimp [d]
    split
    · next h =>
      have hb := hn i
      rw [h,norm_zero,eq_comm,norm_eq_zero] at hb
      simp [hb,h]
    · next h => exact mul_div_cancel₀ _ h
  let u := ∏ i, d i
  have hu : ‖u‖ = 1 := by simp [u, norm_prod, hdn]
  have ex : ∃ z : Fin 3 → ℂ, (∀ i, ‖z i‖ = 1) ∧ (∏ i, z i) = 1 ∧
      ∀ i, row a i * z i = row b i := by
    by_cases h : ∃ j, row a j = 0
    · obtain ⟨j,hj⟩ := h
      refine ⟨fun i => d i * (if j = i then u⁻¹ else 1),fun i => ?_,?_,fun i => ?_⟩
      · rw [norm_mul,hdn]; split <;> simp [hu]
      · rw [Finset.prod_mul_distrib,Finset.prod_ite_eq]
        simpa using mul_inv_cancel₀ (norm_ne_zero_iff.mp (hu ▸ one_ne_zero : ‖u‖ ≠ 0))
      · by_cases hh : j = i
        · subst i; rw [← hde j,hj]; simp
        · simp [hh,hde]
    · refine ⟨d,hdn,?_,hde⟩
      have hb : ∏ i, row a i ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ e => h ⟨i,e⟩
      apply mul_left_cancel₀ hb
      rw [← Finset.prod_mul_distrib,mul_one,he]
      exact Finset.prod_congr rfl fun i _ => hde i
  obtain ⟨z,hz,hp,hrow⟩ := ex
  have hmem : Matrix.diagonal z ∈ Matrix.specialUnitaryGroup _ ℂ := by
    rw [Matrix.mem_specialUnitaryGroup_iff,Matrix.mem_unitaryGroup_iff,Matrix.det_diagonal]
    refine ⟨?_,hp⟩
    have hd : star (Matrix.diagonal z) = Matrix.diagonal (fun i => conj (z i)) := by
      ext i j
      by_cases hij : i = j
      · subst j; simp
      · simp [Matrix.diagonal_apply_ne _ hij,Matrix.diagonal_apply_ne _ (Ne.symm hij)]
    rw [hd,Matrix.diagonal_mul_diagonal]
    simp [Complex.mul_conj,Complex.normSq_eq_norm_sq,hz]
  let t : SU 3 := ⟨Matrix.diagonal z,hmem⟩
  have ht : t ∈ diagonalTorus 3 := Subgroup.subset_closure (fun _ _ hij =>
    Matrix.diagonal_apply_ne z hij)
  refine ⟨t,ht,?_⟩
  funext i
  rw [row_diag _ _ ht]
  exact (congrArg (row a i * ·) (Matrix.diagonal_apply_eq z i)).trans (hrow i)

abbrev R4 := EuclideanSpace ℝ (Fin 4)
abbrev W := ℝ × ℝ × ℂ
def linear4 : W ≃L[ℝ] R4 :=
  ContinuousLinearEquiv.ofFinrankEq (by simp [W,R4,Module.finrank_prod,Complex.finrank_real_complex])

/-- 末行模长的立方差和三项乘积具有相同的齐次次数，故可一起沿射线归一化。 -/
def raw (v : Fin 3 → ℂ) : W :=
  (‖v 0‖^3 - ‖v 2‖^3, ‖v 1‖^3 - ‖v 2‖^3, ∏ i, v i)

theorem raw_cont : Continuous raw := by
  unfold raw
  fun_prop

theorem raw_ne {v : Fin 3 → ℂ} (h : ∑ i, ‖v i‖^2 = 1) : raw v ≠ 0 := by
  intro e
  have a : ‖v 0‖^3 - ‖v 2‖^3 = 0 := congrArg Prod.fst e
  have b : ‖v 1‖^3 - ‖v 2‖^3 = 0 := congrArg (fun x => x.2.1) e
  have c : ∏ i, v i = 0 := congrArg (fun x => x.2.2) e
  rw [Fin.prod_univ_three,mul_eq_zero,mul_eq_zero] at c
  have z : ‖v 2‖^3 = 0 := by
    rcases c with (h|h)|h
    · simpa [h] using (sub_eq_zero.mp a).symm
    · simpa [h] using (sub_eq_zero.mp b).symm
    · simp [h]
  have h0 := (sub_eq_zero.mp a).trans z
  have h1 := (sub_eq_zero.mp b).trans z
  simp only [pow_eq_zero_iff (by decide : 3 ≠ 0),norm_eq_zero] at z h0 h1
  simp [Fin.sum_univ_three,z,h0,h1] at h

theorem prod_cubes (v : Fin 3 → ℂ) : (∏ i, ‖v i‖^3) = ‖∏ i, v i‖^3 := by
  rw [norm_prod,Finset.prod_pow]

theorem offset_nonpos {x y : Fin 3 → ℝ} {c : ℝ}
    (hx : ∀ i, 0 ≤ x i) (he : ∀ i, y i = x i + c) (h : ∏ i, x i = ∏ i, y i) : c ≤ 0 := by
  by_contra! hc
  have h' : ∏ i, x i < ∏ i, y i := by
    have hy : ∀ i, x i < y i := fun i => by rw [he]; linarith
    rw [Fin.prod_univ_three,Fin.prod_univ_three]
    have h0 := hx 0
    have h1 := hx 1
    have h2 := hx 2
    have hy0 := h0.trans_lt (hy 0)
    have hy1 := h1.trans_lt (hy 1)
    have hy2 := h2.trans_lt (hy 2)
    exact lt_of_le_of_lt (mul_le_mul (mul_le_mul (hy 0).le (hy 1).le h1 hy0.le)
      le_rfl h2 (mul_nonneg hy0.le hy1.le)) (mul_lt_mul_of_pos_left (hy 2) (mul_pos hy0 hy1))
  exact h'.ne h

theorem raw_inj {v w : Fin 3 → ℂ} (h : raw v = raw w) :
    (∀ i, ‖v i‖ = ‖w i‖) ∧ ∏ i, v i = ∏ i, w i := by
  have a : ‖v 0‖^3 - ‖v 2‖^3 = ‖w 0‖^3 - ‖w 2‖^3 := congrArg Prod.fst h
  have b : ‖v 1‖^3 - ‖v 2‖^3 = ‖w 1‖^3 - ‖w 2‖^3 := congrArg (fun x => x.2.1) h
  have c : ∏ i, v i = ∏ i, w i := congrArg (fun x => x.2.2) h
  refine ⟨?_,c⟩
  have cp : (∏ i, ‖v i‖^3) = ∏ i, ‖w i‖^3 := by rw [prod_cubes,prod_cubes,c]
  have h₁ := offset_nonpos (c := ‖w 2‖^3 - ‖v 2‖^3) (fun i => pow_nonneg (norm_nonneg (v i)) 3)
    (y := fun i => ‖w i‖^3) (by intro i; fin_cases i <;> simp <;> linarith) cp
  have h₂ := offset_nonpos (c := ‖v 2‖^3 - ‖w 2‖^3) (fun i => pow_nonneg (norm_nonneg (w i)) 3)
    (y := fun i => ‖v i‖^3) (by intro i; fin_cases i <;> simp <;> linarith) cp.symm
  intro i
  apply (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (show 3 ≠ 0 by decide)).mp
  fin_cases i <;> linarith!

theorem raw_scale {r : ℝ} (hr : 0 ≤ r) (v : Fin 3 → ℂ) :
    raw (r • v) = (r^3) • raw v := by
  simp [raw,Real.norm_eq_abs,abs_of_nonneg hr,mul_pow,mul_sub,
    Fin.prod_univ_three,Complex.real_smul]
  ring

def pos (a : SU 3) : S :=
  ⟨NormedSpace.normalize (linear4 (raw (row a))), by
    rw [Metric.mem_sphere, dist_zero_right]
    exact norm_normalize (linear4.map_ne_zero_iff.mpr (raw_ne (row_norm a)))⟩

theorem pos_cont : Continuous pos := by
  have hr : Continuous row := continuous_pi fun i => continuous_subtype_val.matrix_elem 2 i
  have hc := linear4.continuous.comp (raw_cont.comp hr)
  exact ((hc.norm.inv₀ fun a => norm_ne_zero_iff.mpr
    (linear4.map_ne_zero_iff.mpr (raw_ne (row_norm a)))).smul hc).subtype_mk _

theorem pos_diag (a t : SU 3) (h : t ∈ diagonalTorus 3) : pos (a*t) = pos a := by
  have e : raw (row (a*t)) = raw (row a) := by
    simp [raw,row_diag _ _ h,diag_norm h,Finset.prod_mul_distrib,diag_prod h]
  exact Subtype.ext (congrArg (fun v => NormedSpace.normalize (linear4 v)) e)

theorem pos_eq (a b : SU 3) (he : pos a = pos b) :
    ∃ t ∈ diagonalTorus 3, row (a*t) = row b := by
  have hx := raw_ne (row_norm a)
  have hy := raw_ne (row_norm b)
  let x := linear4 (raw (row a))
  let y := linear4 (raw (row b))
  have nx : 0 < ‖x‖ := norm_pos_iff.mpr (linear4.map_ne_zero_iff.mpr hx)
  have ny : 0 < ‖y‖ := norm_pos_iff.mpr (linear4.map_ne_zero_iff.mpr hy)
  have hxy : NormedSpace.normalize x = NormedSpace.normalize y := congrArg Subtype.val he
  let r := (‖y‖ / ‖x‖) ^ ((3:ℝ)⁻¹)
  have hr : 0 < r := by dsimp [r]; positivity
  have hr3 : r^3 = ‖y‖ / ‖x‖ := by
    simpa [r] using Real.rpow_inv_natCast_pow (div_pos ny nx).le (show (3:ℕ) ≠ 0 by decide)
  have h : raw (r • row a) = raw (row b) := by
    rw [raw_scale hr.le,hr3]
    apply linear4.injective
    rw [map_smul]
    change (‖y‖ / ‖x‖) • x = y
    rw [div_eq_mul_inv, mul_smul]
    exact (congrArg (‖y‖ • ·) hxy).trans (norm_smul_normalize y)
  have hn (i) : r * ‖row a i‖ = ‖row b i‖ := by
    simpa [norm_smul,Real.norm_eq_abs,abs_of_pos hr] using (raw_inj h).1 i
  have hsum : r^2 = 1 := by
    calc
      _ = r^2 * ∑ i, ‖row a i‖^2 := by rw [row_norm,mul_one]
      _ = _ := by simp_rw [Finset.mul_sum, ← mul_pow, hn]; exact row_norm b
  have hr1 : r = 1 := by nlinarith
  rw [hr1,one_smul] at h
  exact phase_lift a b (raw_inj h).1 (raw_inj h).2

theorem shift_exists (x y : ℝ) (z : ℂ) :
    ∃ t : ℝ, 0 ≤ x+t ∧ 0 ≤ y+t ∧ 0 ≤ t ∧ (x+t)*(y+t)*t = ‖z‖^3 := by
  let a := max (max (-x) (-y)) 0
  let b := a + ‖z‖
  have h0 : 0 ≤ a := le_max_right _ _
  have h1 : -x ≤ a := (le_max_left _ _).trans (le_max_left _ _)
  have h2 : -y ≤ a := (le_max_right _ _).trans (le_max_left _ _)
  have he : (x+a)*(y+a)*a = 0 := by
    rcases max_choice (max (-x) (-y)) 0 with h|h
    · rcases max_choice (-x) (-y) with e|e <;> simp [a,h,e]
    · simp [a,h]
  have hu : ‖z‖^3 ≤ (x+b)*(y+b)*b := by
    have hx : ‖z‖ ≤ x+b := by dsimp [b]; linarith
    have hy : ‖z‖ ≤ y+b := by dsimp [b]; linarith
    have hb : ‖z‖ ≤ b := le_add_of_nonneg_left h0
    rw [pow_succ,sq]
    exact mul_le_mul (mul_le_mul hx hy (norm_nonneg _) ((norm_nonneg _).trans hx)) hb
      (norm_nonneg _) (mul_nonneg ((norm_nonneg _).trans hx) ((norm_nonneg _).trans hy))
  obtain ⟨t,ht,heq⟩ := intermediate_value_Icc (show a ≤ b from le_add_of_nonneg_right (norm_nonneg _))
    (f := fun t => (x+t)*(y+t)*t) (by fun_prop)
    (show ‖z‖^3 ∈ Icc ((x+a)*(y+a)*a) ((x+b)*(y+b)*b) from ⟨by rw [he]; positivity,hu⟩)
  exact ⟨t,by linarith [ht.1],by linarith [ht.1],h0.trans ht.1,heq⟩

theorem raw_surj : Function.Surjective raw := by
  rintro ⟨x,y,z⟩
  obtain ⟨t,hx,hy,ht,he⟩ := shift_exists x y z
  have root (r : ℝ) (h : 0 ≤ r) : ∃ a : ℝ, 0 ≤ a ∧ a^3 = r :=
    ⟨r ^ (((3 : ℕ) : ℝ)⁻¹),Real.rpow_nonneg h _,Real.rpow_inv_natCast_pow h (by decide)⟩
  obtain ⟨a,ha,ea⟩ := root _ hx
  obtain ⟨b,hb,eb⟩ := root _ hy
  obtain ⟨c,hc,ec⟩ := root _ ht
  have hp : a*b*c = ‖z‖ := by
    apply (pow_left_inj₀ (by positivity) (norm_nonneg _) (show 3 ≠ 0 by decide)).mp
    rw [mul_pow, mul_pow,ea,eb,ec,he]
  let u : ℂ := if z = 0 then 1 else z / ‖z‖
  have hu : ‖u‖ = 1 := by
    by_cases h : z = 0
    · simp [u,h]
    · simp [u,h]
  have hz : (‖z‖ : ℂ) * u = z := by
    by_cases h : z = 0
    · simp [u,h]
    · rw [show u = z / ‖z‖ from if_neg h, mul_div_cancel₀ _ (by simp [h])]
  refine ⟨![(a:ℂ)*u,(b:ℂ),(c:ℂ)],?_⟩
  simp [raw, Fin.prod_univ_three, hu, abs_of_nonneg ha, abs_of_nonneg hb,
    abs_of_nonneg hc,ea,eb,ec]
  calc
    _ = (↑(a*b*c) : ℂ)*u := by push_cast; ring
    _ = z := by rw [hp,hz]

theorem pos_surj : Function.Surjective pos := by
  intro w
  obtain ⟨v,hv⟩ := raw_surj (linear4.symm w.val)
  have h : linear4 (raw v) = w.val := by rw [hv,linear4.apply_symm_apply]
  have hw : ‖w.val‖ = 1 := mem_sphere_zero_iff_norm.mp w.property
  let z : EuclideanSpace ℂ (Fin 3) := WithLp.toLp 2 v
  have hz : z ≠ 0 := by
    intro e
    have h0 : v = 0 := congrArg WithLp.ofLp e
    rw [h0,show raw 0 = 0 by simp [raw],map_zero] at h
    simp [← h] at hw
  have he : ∑ i, ‖(‖z‖⁻¹ • v) i‖^2 = 1 := by
    rw [← show ‖NormedSpace.normalize z‖ ^ 2 = 1 by rw [norm_normalize hz,one_pow],
      EuclideanSpace.norm_sq_eq]
    rfl
  obtain ⟨a,ha⟩ := row_exists _ he
  refine ⟨a,Subtype.ext ?_⟩
  change NormedSpace.normalize (linear4 (raw (row a))) = w.val
  have hp := norm_pos_iff.mpr hz
  rw [ha,raw_scale (by positivity),map_smul,h,normalize_smul_of_pos (by positivity),
    normalize_eq_self_of_norm_eq_one hw]

def piFlag : Flag → S := pos ∘ Function.surjInv
  (QuotientGroup.mk_surjective (s := diagonalTorus 3))

theorem piFlag_mk (a : SU 3) : piFlag (a : Flag) = pos a := by
  let b := Function.surjInv (QuotientGroup.mk_surjective (s := diagonalTorus 3)) (a : Flag)
  have hb : (a : Flag) = (b : Flag) := (Function.surjInv_eq _ _).symm
  have h := pos_diag a _ (QuotientGroup.eq.mp hb)
  rw [mul_inv_cancel_left] at h
  exact h

theorem flag_projection : Projection piFlag := by
  constructor
  · rw [(QuotientGroup.isQuotientMap_mk _).continuous_iff]
    simpa only [Function.comp_def,piFlag_mk] using pos_cont
  · intro w
    obtain ⟨a,ha⟩ := pos_surj w
    exact ⟨a,(piFlag_mk a).trans ha⟩
  · intro u v
    obtain ⟨a,rfl⟩ := QuotientGroup.mk_surjective u
    obtain ⟨b,rfl⟩ := QuotientGroup.mk_surjective v
    rw [piFlag_mk,piFlag_mk]
    constructor
    · intro h
      obtain ⟨t,ht,he⟩ := pos_eq a b h
      obtain ⟨g,rfl⟩ := same_row _ _ he
      refine ⟨g,?_⟩
      rw [← mul_assoc,QuotientGroup.mk_mul_of_mem _ ht]
      rfl
    · rintro ⟨g,h⟩
      have e : pos (inc g * a) = pos b := by
        rw [← piFlag_mk,← piFlag_mk]
        exact congrArg piFlag h
      exact (Subtype.ext (congrArg (fun v => NormedSpace.normalize (linear4 (raw v)))
        (row_action g a).symm)).trans e

def vertex (i : Fin 3) : SU 3 :=
  (row_exists (Pi.single i 1) (by fin_cases i <;> simp [Pi.single_apply,Fin.sum_univ_three])).choose

theorem vertex_row (i : Fin 3) : row (vertex i) = Pi.single i 1 :=
  (row_exists (Pi.single i 1) (by fin_cases i <;> simp [Pi.single_apply,Fin.sum_univ_three])).choose_spec

def tip (i : Fin 3) := pos (vertex i)

theorem tip_inj : Function.Injective tip := by
  intro i j h
  obtain ⟨t,ht,he⟩ := pos_eq (vertex i) (vertex j) h
  by_contra hij
  have e := congrFun he j
  rw [row_diag _ _ ht,vertex_row,vertex_row,Pi.single_eq_of_ne (Ne.symm hij),
    Pi.single_eq_same,zero_mul] at e
  exact zero_ne_one e

theorem pos_of_axis {a : SU 3} {i : Fin 3} (h : ∀ j, j ≠ i → row a j = 0) :
    pos a = tip i := by
  have he (j : Fin 3) : ‖row a j‖ = ‖row (vertex i) j‖ := by
    rw [vertex_row]
    by_cases hj : j = i
    · subst j
      have e := row_norm a
      rw [Finset.sum_eq_single i] at e
      · rw [Pi.single_eq_same, norm_one]
        exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (e.trans (one_pow 2).symm)
      · intro j _ hj; simp [h j hj]
      · simp
    · rw [h j hj,Pi.single_eq_of_ne hj]
  have hp : (∏ j, row a j) = ∏ j, row (vertex i) j := by
    obtain ⟨j,hj⟩ := exists_ne i
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (h j hj),
      Finset.prod_eq_zero (Finset.mem_univ j) (show row (vertex i) j = 0 by
        rw [vertex_row, Pi.single_eq_of_ne hj])]
  have er : raw (row a) = raw (row (vertex i)) := by simp only [raw,he,hp]
  exact Subtype.ext (congrArg (fun v => NormedSpace.normalize (linear4 v)) er)

theorem two_coords {a : SU 3} (h : pos a ∉ range tip) :
    ∃ i j, i ≠ j ∧ row a i ≠ 0 ∧ row a j ≠ 0 := by
  by_contra! H
  have ex : ∃ i, row a i ≠ 0 := by
    by_contra! hh
    simpa [hh] using row_norm a
  obtain ⟨i,hi⟩ := ex
  exact h ⟨i,(pos_of_axis fun j hj => H i j (Ne.symm hj) hi).symm⟩

theorem diag_unique {t : SU 3} (ht : t ∈ diagonalTorus 3) (i j : Fin 3)
    (h : i ≠ j) (hi : t.val i i = 1) (hj : t.val j j = 1) : t = 1 := by
  have hp := diag_prod ht
  rw [Fin.prod_univ_three] at hp
  have he (k) : t.val k k = 1 := by
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all
  apply Subtype.ext
  change t.val = 1
  ext m n
  by_cases hm : m = n
  · subst n; simp [he]
  · rw [(diag_iff _).mp ht hm, Matrix.one_apply_ne hm]

theorem flag_free (x : Flag) (h : piFlag x ∉ range tip) : stabilizer G x = ⊥ := by
  obtain ⟨a,rfl⟩ := QuotientGroup.mk_surjective x
  rw [piFlag_mk] at h
  obtain ⟨i,j,hij,hi,hj⟩ := two_coords h
  apply bot_unique
  intro g hg
  have e : ((inc g * a : SU 3) : Flag) = (a : Flag) := mem_stabilizer_iff.mp hg
  let t := a⁻¹ * (inc g * a)
  have ht : t ∈ diagonalTorus 3 := QuotientGroup.eq.mp e.symm
  have ht' : a*t = inc g * a := mul_inv_cancel_left _ _
  have aux (k) (hk : row a k ≠ 0) : t.val k k = 1 := by
    apply mul_left_cancel₀ hk
    rw [← row_diag _ _ ht,ht',row_action,mul_one]
  rw [diag_unique ht i j hij (aux _ hi) (aux _ hj),mul_one] at ht'
  rw [Subgroup.mem_bot]
  apply inc_inj
  rw [map_one]
  exact mul_right_cancel (b := a) (ht'.symm.trans (one_mul a).symm)

theorem tip_card : (range tip).encard = 3 := by
  refine Set.encard_eq_three.mpr ⟨tip 0,tip 1,tip 2,tip_inj.ne (by decide),
    tip_inj.ne (by decide),tip_inj.ne (by decide),?_⟩
  ext x
  simp [Set.mem_range,Fin.exists_fin_succ,eq_comm]

open OnePoint
open scoped OnePoint InnerProductSpace

theorem pair_homeo (x y x' y' : E) (h : x ≠ y) (h' : x' ≠ y') :
    ∃ f : E ≃ₜ E, f x = x' ∧ f y = y' := by
  let u := y - x
  let v := y' - x'
  have hu : u ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
  have hv : v ≠ 0 := sub_ne_zero.mpr (Ne.symm h')
  let R := Submodule.reflection (ℝ ∙ (NormedSpace.normalize u - NormedSpace.normalize v))ᗮ
  have e : R (NormedSpace.normalize u) = NormedSpace.normalize v :=
    Submodule.reflection_sub ((norm_normalize hu).trans (norm_normalize hv).symm)
  let l := Homeomorph.smulOfNeZero (α := E) (‖u‖⁻¹) (inv_ne_zero (norm_ne_zero_iff.mpr hu))
  let r := Homeomorph.smulOfNeZero (α := E) ‖v‖ (norm_ne_zero_iff.mpr hv)
  refine ⟨((((Homeomorph.addRight (-x)).trans l).trans R.toHomeomorph).trans r).trans
    (Homeomorph.addRight x'),?_,?_⟩
  · change ‖v‖ • R (‖u‖⁻¹ • (x + -x)) + x' = x'
    simp
  · change ‖v‖ • R (‖u‖⁻¹ • (y + -x)) + x' = y'
    rw [← sub_eq_add_neg]
    change ‖v‖ • R (NormedSpace.normalize u) + x' = y'
    rw [e, norm_smul_normalize,sub_add_cancel]

theorem pole (a : S) : ∃ f : S ≃ₜ OnePoint E, f a = ∞ := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨by simp⟩
  let i := stereographic' 3 a
  have he : IsOpenEmbedding i.symm := i.symm.isOpenEmbedding (by simp [i])
  have hr : range i.symm = {a}ᶜ := by
    rw [← stereographic'_source (n := 3) a]
    refine le_antisymm ?_ i.symm.target_subset_range
    rintro _ ⟨y,rfl⟩
    exact i.map_target (by simp [i])
  let e := OnePoint.equivOfIsEmbeddingOfRangeEq _ _ he.toIsEmbedding hr
  exact ⟨e.symm, e.symm_apply_eq.mpr rfl⟩

theorem triple_homeo (a b c a' b' c' : S) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hab' : a' ≠ b') (hac' : a' ≠ c') (hbc' : b' ≠ c') :
    ∃ f : S ≃ₜ S, f a = a' ∧ f b = b' ∧ f c = c' := by
  obtain ⟨i,ha⟩ := pole a
  obtain ⟨j,ha'⟩ := pole a'
  obtain ⟨u,hu⟩ := OnePoint.ne_infty_iff_exists.mp
    (show i b ≠ ∞ from fun h => hab (i.injective (ha.trans h.symm)))
  obtain ⟨v,hv⟩ := OnePoint.ne_infty_iff_exists.mp
    (show i c ≠ ∞ from fun h => hac (i.injective (ha.trans h.symm)))
  obtain ⟨u',hu'⟩ := OnePoint.ne_infty_iff_exists.mp
    (show j b' ≠ ∞ from fun h => hab' (j.injective (ha'.trans h.symm)))
  obtain ⟨v',hv'⟩ := OnePoint.ne_infty_iff_exists.mp
    (show j c' ≠ ∞ from fun h => hac' (j.injective (ha'.trans h.symm)))
  obtain ⟨g,hg,hg'⟩ := pair_homeo u v u' v'
    (fun h => hbc (i.injective (hu.symm.trans (h ▸ hv))))
    (fun h => hbc' (j.injective (hu'.symm.trans (h ▸ hv'))))
  refine ⟨(i.trans g.onePointCongr).trans j.symm,?_,?_,?_⟩
  · apply j.symm_apply_eq.mpr; simp [ha,ha']
  · apply j.symm_apply_eq.mpr; simp [← hu,← hu',hg]
  · apply j.symm_apply_eq.mpr; simp [← hv,← hv',hg']

omit [ChartedSpace Model M] in
theorem align (e : OrbitSpace M ≃ₜ S) (h : (singularPoints M).encard = 3) :
    ∃ e' : OrbitSpace M ≃ₜ S, e' '' singularPoints M = range tip := by
  obtain ⟨a,b,c,hab,hac,hbc,he⟩ := Set.encard_eq_three.mp h
  obtain ⟨x,y,z,hxy,hxz,hyz,hr⟩ := Set.encard_eq_three.mp tip_card
  obtain ⟨f,h1,h2,h3⟩ := triple_homeo (e a) (e b) (e c) x y z
    (e.injective.ne hab) (e.injective.ne hac) (e.injective.ne hbc) hxy hxz hyz
  exact ⟨e.trans f,by simp [he,hr,image_insert_eq,h1,h2,h3]⟩

theorem local_to_global [T2Space M] [CompactSpace M]
    (hs : smoothAction M) (hq : Nonempty (OrbitSpace M ≃ₜ S))
    (h3 : (singularPoints M).encard = 3)
    (hl : ∀ e : OrbitSpace M ≃ₜ S, e '' singularPoints M = range tip →
      ∀ i, ∃ t ∈ 𝓝 (tip i), ∃ f, MatchOn (orbitProjection e) piFlag t f) :
    Nonempty (M ≃ₜ Flag) := by
  obtain ⟨e,he⟩ := align hq.some h3
  apply compare_flag hs e h3 flag_projection
  · rw [he]; exact flag_free
  · rw [he]
    rintro _ ⟨i,rfl⟩
    exact hl e he i

end BlockAction

section Bundle

variable {B X : Type*} [TopologicalSpace B] [T2Space B] [CompactSpace B] [ChartedSpace E B]
  [TopologicalSpace X] [CompactSpace X] [T2Space X] [MulAction G X] [ContinuousSMul G X]
  {p : X → B}

theorem gauge_extend (P : Projection p) {k : Set B} (hk : IsCompact k)
    (hx : ∀ x, p x ∈ k → stabilizer G x = ⊥)
    {s : Set B} (hs : IsClosed s) {c : X → G} (hc : Gauge p s c) :
    ∃ d, Gauge p k d ∧ EqOn d c (p ⁻¹' s) := by
  let q : B × G → B := Prod.fst
  let act : MulAction G (B × G) :=
    { smul := fun g y => (y.1,g*y.2)
      one_smul := fun y => Prod.ext rfl (one_mul _)
      mul_smul := fun g h y => Prod.ext rfl (mul_assoc _ _ _) }
  have : ContinuousSMul G (B × G) :=
    ⟨(continuous_snd.fst).prodMk (continuous_fst.mul continuous_snd.snd)⟩
  have Q : Projection q := by
    refine ⟨continuous_fst,fun b => ⟨(b,1),rfl⟩,?_⟩
    rintro ⟨b,g⟩ ⟨b',h⟩
    change b = b' ↔ ∃ a : G, (b,a*g) = (b',h)
    constructor
    · rintro rfl; exact ⟨h*g⁻¹,Prod.ext rfl (inv_mul_cancel_right _ _)⟩
    · rintro ⟨a,ha⟩; exact congrArg Prod.fst ha
  have hy (y) (_ : q y ∈ k) : stabilizer G y = ⊥ := by
    apply bot_unique
    intro g hg
    have e : g*y.2 = y.2 := congrArg Prod.snd (mem_stabilizer_iff.mp hg)
    exact mul_right_cancel (e.trans (one_mul _).symm)
  let f : X → B × G := fun x => (p x,c x)
  have hf : MatchOn p q s f := by
    refine ⟨P.cont.continuousOn.prodMk hc.cont,fun _ _ => rfl,
      fun x h g => Prod.ext (P.inv g x) (hc.equiv x h g),?_⟩
    intro x hx y hy e
    obtain ⟨g,rfl⟩ := (P.fibre x y).mp (congrArg Prod.fst e)
    have eg : c x = c (g • x) := congrArg Prod.snd e
    rw [hc.equiv x hx] at eg
    rw [show g = 1 from mul_right_cancel (eg.symm.trans (one_mul _).symm),one_smul]
  obtain ⟨t,-,ht,u,hu,e⟩ := extend_regular P Q k hk hx hy s hs f hf
  have hu' := hu.mono (subset_union_right.trans ht : k ⊆ t)
  exact ⟨Prod.snd ∘ u,⟨hu'.cont.snd,fun x hx g => congrArg Prod.snd (hu'.equiv x hx g)⟩,
    fun x hx => congrArg Prod.snd (e hx)⟩

/-- 逐层延拓，每个紧集上的值只改变有限次。 -/
theorem gauge_open [SecondCountableTopology B] (P : Projection p) {U : Set B}
    (ho : IsOpen U) (hx : ∀ x, p x ∈ U → stabilizer G x = ⊥) : ∃ c, Gauge p U c := by
  classical
  have := ho.locallyCompactSpace
  let K : CompactExhaustion U := (CompactExhaustion.choice U).shiftr
  let k := fun n => (Subtype.val : U → B) '' K n
  have hk (n) : IsCompact (k n) := (K.isCompact n).image continuous_subtype_val
  have hh (n : ℕ) (x) (h : p x ∈ k n) : stabilizer G x = ⊥ := by
    obtain ⟨u,_,hu⟩ := h
    exact hx x (hu ▸ u.prop)
  let A (n) := {c // Gauge p (k n) c}
  have hs (n) (c : A n) : ∃ d : A (n+1), EqOn d.val c.val (p ⁻¹' k n) := by
    obtain ⟨d,hd,e⟩ := gauge_extend P (hk (n+1)) (hh _) (hk n).isClosed c.prop
    exact ⟨⟨d,hd⟩,e⟩
  choose step hstep using hs
  have h0 : k 0 = ∅ := by
    change Subtype.val '' (∅ : Set U) = ∅
    simp
  let c₀ : A 0 := ⟨fun _ => 1,by rw [h0]; constructor <;> simp⟩
  let c : ∀ n, A n := Nat.rec c₀ step
  have hm (n m : ℕ) (h : n ≤ m) : EqOn (c m).val (c n).val (p ⁻¹' k n) := by
    induction m, h using Nat.le_induction with
    | base => exact fun _ _ => rfl
    | succ m h ih =>
      exact ((hstep m (c m)).mono (preimage_mono (image_mono (K.subset h)))).trans ih
  let f := fun x => if h : p x ∈ U then (c (K.find ⟨p x,h⟩)).val x else 1
  have he (n) : EqOn f (c n).val (p ⁻¹' k n) := by
    intro x hx
    obtain ⟨u,hu,hu'⟩ := hx
    have h : p x ∈ U := hu' ▸ u.prop
    have heq : (⟨p x,h⟩ : U) = u := Subtype.ext hu'.symm
    dsimp [f]
    rw [dif_pos h,heq]
    exact (hm _ n (K.mem_iff_find_le.mp hu) (show p x ∈ k (K.find u) from
      ⟨u,K.mem_find u,hu'⟩)).symm
  refine ⟨f,?_,?_⟩
  · intro x hx
    obtain ⟨n,hn⟩ := K.exists_mem_nhds ⟨p x,hx⟩
    have h : p ⁻¹' k n ∈ 𝓝 x := P.cont.continuousAt.preimage_mem_nhds
      (ho.isOpenMap_subtype_val.image_mem_nhds hn)
    exact ((c n).prop.cont.congr (he n) |>.continuousAt h).continuousWithinAt
  · intro x hx g
    obtain ⟨n,hn⟩ := K.exists_mem ⟨p x,hx⟩
    have h : p x ∈ k n := ⟨_,hn,rfl⟩
    have h' : p (g • x) ∈ k n := by rw [P.inv]; exact h
    rw [he n (show g • x ∈ p ⁻¹' k n from h'),he n (show x ∈ p ⁻¹' k n from h),
      (c n).prop.equiv _ h]

end Bundle

section Halves
variable {B X Y Z : Type*} [TopologicalSpace B] [T2Space B] [TopologicalSpace X] [T2Space X]
  [TopologicalSpace Y] [TopologicalSpace Z] [MulAction G X] [MulAction G Y]
  [ContinuousSMul G X] [ContinuousSMul G Y] {p : X → B} {q : Y → B}

omit [T2Space B] in
/-- 两个截面逐点具有相同的稳定子，因此给出由群作用生成的同构。 -/
theorem section_match [Nonempty Z] (P : Projection p) (Q : Projection q)
    {k : Set Z} (hk : IsCompact k) {i : Z → B} (_hi : Continuous i) (hin : Function.Injective i)
    {a : Z → X} {b : Z → Y} (ha : ContinuousOn a k) (hb : ContinuousOn b k)
    (pa : ∀ z ∈ k, p (a z) = i z) (qb : ∀ z ∈ k, q (b z) = i z)
    (hs : ∀ z ∈ k, stabilizer G (a z) = stabilizer G (b z)) :
    ∃ f, MatchOn p q (i '' k) f ∧ ∀ z ∈ k, ∀ g : G, f (g • a z) = g • b z := by
  classical
  have : CompactSpace k := isCompact_iff_compactSpace.mp hk
  let U := p ⁻¹' (i '' k)
  have hU (g : G) (z : k) : g • a z ∈ U :=
    ⟨z,z.prop,((P.inv g _).trans (pa _ z.prop)).symm⟩
  let u : G × k → U := fun w => ⟨_,hU w.1 w.2⟩
  let v : G × k → Y := fun w => w.1 • b w.2
  have hu : Continuous u :=
    (continuous_fst.smul (ha.domRestrict.comp continuous_snd)).subtype_mk _
  have hv : Continuous v := continuous_fst.smul (hb.domRestrict.comp continuous_snd)
  have onto : Function.Surjective u := by
    rintro ⟨x,z,hz,e⟩
    obtain ⟨g,hg⟩ := (P.fibre _ x).mp ((pa z hz).trans e)
    exact ⟨(g,⟨z,hz⟩),Subtype.ext hg⟩
  have eq (x y : G × k) : u x = u y ↔ v x = v y := by
    obtain ⟨g,z⟩ := x
    obtain ⟨h,w⟩ := y
    rw [Subtype.ext_iff]
    change g • a z = h • a w ↔ g • b z = h • b w
    by_cases e : z = w
    · subst w
      rw [← inv_smul_eq_iff, ← mul_smul, ← mem_stabilizer_iff,hs _ z.prop,
        mem_stabilizer_iff,mul_smul,inv_smul_eq_iff]
    · apply iff_of_false
      · intro h'
        apply e
        have eq := congrArg p h'
        rw [P.inv,P.inv,pa _ z.prop,pa _ w.prop] at eq
        exact Subtype.ext (hin eq)
      · intro h'
        apply e
        have eq := congrArg q h'
        rw [Q.inv,Q.inv,qb _ z.prop,qb _ w.prop] at eq
        exact Subtype.ext (hin eq)
  let f : X → Y := fun x => if hx : x ∈ U then v (Function.surjInv onto ⟨x,hx⟩) else b (Function.invFun i (p x))
  have fe (w : G × k) : f (u w) = v w := by
    dsimp only [f]
    rw [dif_pos (u w).prop]
    exact (eq _ _).mp (Function.surjInv_eq onto (u w))
  refine ⟨f,⟨?_,?_,?_,?_⟩, fun z hz g => fe (g,⟨z,hz⟩)⟩
  · rw [continuousOn_iff_continuous_domRestrict, (IsQuotientMap.of_surjective_continuous onto hu).continuous_iff]
    exact hv.congr (fun w => (fe w).symm)
  · intro x hx
    obtain ⟨w,hw⟩ := onto ⟨x,hx⟩
    have he : (u w).val = x := congrArg Subtype.val hw
    rw [← he, fe]
    exact (Q.inv _ _).trans ((qb _ w.2.prop).trans ((P.inv _ _).trans (pa _ w.2.prop)).symm)
  · intro x hx g
    obtain ⟨w,hw⟩ := onto ⟨x,hx⟩
    have he : (u w).val = x := congrArg Subtype.val hw
    rw [← he,fe]
    change f (g • w.1 • a w.2) = g • w.1 • b w.2
    rw [← mul_smul, ← mul_smul]
    exact fe (g*w.1,w.2)
  · intro x hx y hy e
    obtain ⟨w,hw⟩ := onto ⟨x,hx⟩
    obtain ⟨z,hz⟩ := onto ⟨y,hy⟩
    have ew : (u w).val = x := congrArg Subtype.val hw
    have ez : (u z).val = y := congrArg Subtype.val hz
    rw [← ew,← ez,fe,fe] at e
    exact ew.symm.trans ((congrArg Subtype.val ((eq w z).mpr e)).trans ez)

theorem join_sections [Nonempty Z] (P : Projection p) (Q : Projection q)
    {i : Z → B} (hi : Continuous i) (hin : Function.Injective i)
    {k l : Set Z} (hk : IsCompact k) (hl : IsCompact l)
    {a c : Z → X} {b d : Z → Y}
    (ha : ContinuousOn a k) (hb : ContinuousOn b k)
    (hc : ContinuousOn c l) (hd : ContinuousOn d l)
    (pa : ∀ z ∈ k, p (a z) = i z) (qb : ∀ z ∈ k, q (b z) = i z)
    (pc : ∀ z ∈ l, p (c z) = i z) (qd : ∀ z ∈ l, q (d z) = i z)
    (hs : ∀ z ∈ k, stabilizer G (a z) = stabilizer G (b z))
    (ht : ∀ z ∈ l, stabilizer G (c z) = stabilizer G (d z))
    (he : ∀ z ∈ k ∩ l, ∃ g : G, a z = g • c z ∧ b z = g • d z) :
    ∃ f, MatchOn p q (i '' (k ∪ l)) f := by
  obtain ⟨f,hf,ef⟩ := section_match P Q hk hi hin ha hb pa qb hs
  obtain ⟨g,hg,eg⟩ := section_match P Q hl hi hin hc hd pc qd ht
  rw [image_union]
  suffices hh : ∀ x, p x ∈ i '' k → p x ∈ i '' l → f x = g x by
    obtain ⟨u,hu,-⟩ := join_match P (hk.image hi).isClosed (hl.image hi).isClosed hf hg hh
    exact ⟨u,hu⟩
  rintro x ⟨z,hz,e⟩ ⟨w,hw,e'⟩
  obtain rfl := hin (e'.trans e.symm)
  obtain ⟨u,hu,hu'⟩ := he _ ⟨hz,hw⟩
  obtain ⟨t,rfl⟩ := (P.fibre _ x).mp ((pa _ hz).trans e)
  rw [ef _ hz,hu',hu,← mul_smul,← mul_smul,eg _ hw]

end Halves

open scoped unitInterval
section Transport

/-- 紧纤维上的闭条件给出沿区间移动时可用的连续正步长。 -/
theorem step_size {D H F : Type*} [MetricSpace D] [TopologicalSpace H]
    [TopologicalSpace F] [CompactSpace F]
    {f : D → I → H} (hf : Continuous f.uncurry)
    {A B : Set (H × F)} (ha : IsClosed A) (hb : IsOpen B) (hab : A ⊆ B) :
    ∃ δ : D → ℝ, Continuous δ ∧ (∀ x, 0 < δ x) ∧
      ∀ x s t v, |(t : I).val - (s : I).val| ≤ δ x → (f x s,v) ∈ A → (f x t,v) ∈ B := by
  let U := {w : (D × ℝ) × I × I × F | |w.2.2.1.val - w.2.1.val| ≤ w.1.2 ∧
    (f w.1.1 w.2.1,w.2.2.2) ∈ A ∧ (f w.1.1 w.2.2.1,w.2.2.2) ∈ Bᶜ}
  have hs : IsClosed {w : (D × ℝ) × I × I × F | |w.2.2.1.val - w.2.1.val| ≤ w.1.2} :=
    isClosed_le (by fun_prop) (by fun_prop)
  have hu : IsClosed U := hs.inter
    ((ha.preimage ((hf.comp (continuous_fst.fst.prodMk continuous_snd.fst)).prodMk
      continuous_snd.snd.snd)).inter (hb.isClosed_compl.preimage
      ((hf.comp (continuous_fst.fst.prodMk continuous_snd.snd.fst)).prodMk continuous_snd.snd.snd)))
  let T := Prod.fst '' U ∪ {w : D × ℝ | 1 ≤ w.2}
  have ht : IsClosed T := (isClosedMap_fst_of_compactSpace _ hu).union
    (isClosed_le continuous_const continuous_snd)
  let δ := fun x => Metric.infDist (x,(0:ℝ)) T / 2
  have hδ (x) : 0 < δ x := by
    have hh : (x,0) ∉ T := by
      rintro (⟨⟨⟨x₁,r⟩,s,t,v⟩,⟨h,hs,ht⟩,e⟩|h)
      · change (x₁,r) = (x,0) at e
        cases e
        have he : t = s := Subtype.ext (sub_eq_zero.mp (abs_nonpos_iff.mp h))
        subst t
        exact ht (hab hs)
      · exact not_le.mpr (zero_lt_one : (0:ℝ) < 1) h
    have ne : T.Nonempty := ⟨(x,1),Or.inr (show (1:ℝ) ≤ 1 from le_rfl)⟩
    exact half_pos ((ht.notMem_iff_infDist_pos ne).mp hh)
  refine ⟨δ,((Metric.continuous_infDist_pt T).comp (continuous_id.prodMk continuous_const)).div_const _,
    hδ,?_⟩
  intro x s t v h hs
  by_contra hn
  have e : (x,δ x) ∈ T := Or.inl ⟨((x,δ x),s,t,v),⟨h,hs,hn⟩,rfl⟩
  have hd := Metric.infDist_le_dist_of_mem (x := (x,(0:ℝ))) e
  rw [Prod.dist_eq,dist_self,dist_zero_left,max_eq_right (norm_nonneg _),
    Real.norm_eq_abs,abs_of_pos (hδ x)] at hd
  have hp := hδ x
  dsimp [δ] at hd hp
  linarith

/-- 在一族紧纤维中，利用连续的邻域收缩逐步提升同伦。 -/
theorem lift_end {D H F : Type*} [MetricSpace D] [TopologicalSpace H]
    [TopologicalSpace F] [CompactSpace F]
    {f : D → I → H} (hf : Continuous f.uncurry)
    {A B : Set (H × F)} (ha : IsClosed A) (hb : IsOpen B) (hab : A ⊆ B)
    (r : H × F → F) (hc : ContinuousOn r B) (hr : ∀ w ∈ B, (w.1,r w) ∈ A)
    (he : ∀ w ∈ A, r w = w.2)
    (v : F) (hv : ∀ x, (f x 0,v) ∈ A) :
    ∃ g : D → F, Continuous g ∧ ∀ x, (f x 1,g x) ∈ A := by
  classical
  obtain ⟨δ,hd,hp,hstep⟩ := step_size hf ha hb hab
  let t (n : ℕ) (x : D) : I := ⟨min ((n:ℝ)*δ x) 1,
    le_min (mul_nonneg (Nat.cast_nonneg _) (hp x).le) zero_le_one,min_le_right _ _⟩
  have tc (n) : Continuous (t n) :=
    ((continuous_const.mul hd).min continuous_const).subtype_mk _
  have ts (n : ℕ) (x) : |(t (n+1) x).val - (t n x).val| ≤ δ x := by
    dsimp [t]
    rw [Nat.cast_succ,add_mul,one_mul,abs_le]
    have := hp x
    simp only [min_def]
    split_ifs <;> constructor <;> linarith
  let u : ℕ → D → F := Nat.rec (fun _ => v)
    (fun n a x => r (f x (t (n+1) x),a x))
  have hu (n) : Continuous (u n) ∧ ∀ x, (f x (t n x),u n x) ∈ A := by
    induction n with
    | zero =>
      refine ⟨continuous_const,fun x => ?_⟩
      rw [show t 0 x = 0 from Subtype.ext (by simp [t])]
      exact hv x
    | succ n ih =>
      have h (x) := hstep x _ _ _ (ts n x) (ih.2 x)
      exact ⟨hc.comp_continuous ((hf.comp (continuous_id.prodMk (tc (n+1)))).prodMk ih.1) h,
        fun x => hr _ (h x)⟩
  have ht (x : D) (n : ℕ) (h : 1 < (n:ℝ)*δ x) : t n x = 1 :=
    Subtype.ext (min_eq_right h.le)
  have stable (x : D) (m n : ℕ) (h : 1 < (m:ℝ)*δ x) (hm : m ≤ n) : u n x = u m x := by
    induction n,hm using Nat.le_induction with
    | base => rfl
    | succ n hn ih =>
      have hh (k : ℕ) (hk : m ≤ k) := ht x k (h.trans_le
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) (hp x).le))
      have ha := (hu n).2 x
      rw [hh n hn] at ha
      change r (f x (t (n+1) x),u n x) = _
      rw [hh _ (Nat.le.step hn)]
      exact (he _ ha).trans ih
  have hn (x : D) : ∃ n : ℕ, 1 < (n:ℝ)*δ x := by
    obtain ⟨n,hn⟩ := exists_nat_gt (1 / δ x)
    exact ⟨n,(div_lt_iff₀ (hp x)).mp hn⟩
  choose N hN using hn
  refine ⟨fun x => u (N x) x,continuous_iff_continuousAt.mpr ?_,fun x => ?_⟩
  · intro x
    apply (hu (N x)).1.continuousAt.congr
    filter_upwards [(isOpen_lt (continuous_const (y := (1:ℝ)))
      ((continuous_const (y := ((N x):ℝ))).mul hd)).mem_nhds (hN x)] with y hy
    change 1 < (N x:ℝ)*δ y at hy
    rcases le_total (N y) (N x) with h|h
    · exact stable y _ _ (hN y) h
    · exact (stable y _ _ hy h).symm
  · simpa only [ht x _ (hN x)] using (hu (N x)).2 x

end Transport

section Hopf
abbrev H := ℂ × ℝ

def argUnit (z : ℂ) : Circle :=
  if h : z = 0 then 1 else ⟨NormedSpace.normalize z, mem_sphere_zero_iff_norm.mpr (norm_normalize h)⟩

theorem argUnit_coe {z : ℂ} (hz : z ≠ 0) :
    (argUnit z : ℂ) = z / ‖z‖ := by
  simp [argUnit,hz,NormedSpace.normalize,Complex.real_smul,div_eq_mul_inv,mul_comm]

theorem argUnit_cont : ContinuousOn argUnit {z | z ≠ 0} := by
  apply IsInducing.subtypeVal.continuousOn_iff.mpr
  exact (continuousOn_id.div (Complex.continuous_ofReal.comp continuous_norm).continuousOn
    (fun z hz => Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz))).congr
    (fun z hz => argUnit_coe hz)

theorem argUnit_mul (t : Circle) {z : ℂ} (h : z ≠ 0) :
    argUnit (z * t) = argUnit z * t := by
  apply Circle.ext
  rw [Circle.coe_mul,argUnit_coe (mul_ne_zero h t.coe_ne_zero),argUnit_coe h,
    norm_mul,Circle.norm_coe,mul_one,div_mul_eq_mul_div]

def dia (z : Circle) : G :=
  ⟨!![(z:ℂ),0;0,conj (z:ℂ)],by
    rw [Matrix.mem_specialUnitaryGroup_iff,Matrix.mem_unitaryGroup_iff]
    have h : (z : ℂ)*conj (z:ℂ) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq,z.norm_coe]; norm_num
    constructor
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two,h,mul_comm (conj (z:ℂ))]
    · simp [Matrix.det_fin_two,h]⟩

theorem dia_cont : Continuous dia := by
  apply continuous_induced_rng.mpr
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j <;> simp [dia] <;> fun_prop

theorem dia_inj : Function.Injective dia := fun _ _ h =>
  Circle.ext (congrArg (fun x : G => x.val 0 0) h)

theorem dia_mem (z : Circle) : dia z ∈ diagonalTorus 2 := by
  apply Subgroup.subset_closure
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | rfl | exact (hij rfl).elim

theorem entry_zero (g : G) : g.val 1 0 = 0 ↔ g ∈ diagonalTorus 2 := by
  refine ⟨fun e => ?_,fun hg => (diag_iff _).mp hg (by decide)⟩
  have h := congrArg (fun v : ℝ => v ^ 2) (col_norm g)
  rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two] at h
  change ‖g.val 0 0‖^2 + ‖g.val 1 0‖^2 = 1^2 at h
  rw [e,norm_zero,zero_pow (by decide : 2 ≠ 0),add_zero] at h
  let z : Circle := ⟨g.val 0 0, mem_sphere_zero_iff_norm.mpr
    ((sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp h)⟩
  have he : g = dia z := by
    apply col_inj
    ext i
    fin_cases i
    · rfl
    · exact e
  rw [he]; exact dia_mem _

theorem dia_eq (g : G) (h : g ∈ diagonalTorus 2) : dia (argUnit (g.val 0 0)) = g := by
  have e := (entry_zero g).mpr h
  have hn := congrArg (fun v : ℝ => v ^ 2) (col_norm g)
  rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two] at hn
  change ‖g.val 0 0‖^2 + ‖g.val 1 0‖^2 = 1^2 at hn
  rw [e,norm_zero,zero_pow (by decide : 2 ≠ 0),add_zero] at hn
  have ht := (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hn
  apply col_inj
  ext i
  fin_cases i
  · change (argUnit (g.val 0 0) : ℂ) = g.val 0 0
    rw [argUnit_coe (norm_ne_zero_iff.mp (by rw [ht]; exact one_ne_zero)),ht,Complex.ofReal_one,div_one]
  · exact e.symm

theorem right_col (g : G) (z : Circle) (i : Fin 2) :
    (g * dia z).val i 0 = g.val i 0 * (z:ℂ) := by
  change (g.val * (dia z).val) i 0 = _
  simp [Matrix.mul_apply,Fin.sum_univ_two,dia]

theorem left_entry (z : Circle) (g : G) : (dia z * g).val 0 0 = (z:ℂ) * g.val 0 0 := by
  change ((dia z).val * g.val) 0 0 = _
  simp [Matrix.mul_apply,Fin.sum_univ_two,dia]

theorem dia_mul (z w : Circle) : dia (z*w) = dia z * dia w := by
  apply col_inj
  ext i
  change (dia (z*w)).val i 0 = (dia z * dia w).val i 0
  rw [right_col]
  fin_cases i <;> simp [dia]

def hopf (g : G) : H :=
  (2 * g.val 1 0 * conj (g.val 0 0), ‖g.val 0 0‖^2 - ‖g.val 1 0‖^2)

theorem hopf_cont : Continuous hopf := by
  have h (i : Fin 2) : Continuous (fun g : G => g.val i 0) :=
    continuous_subtype_val.matrix_elem i _
  exact ((continuous_const.mul (h 1)).mul (h 0).star).prodMk
    (((h 0).norm.pow 2).sub ((h 1).norm.pow 2))

theorem hopf_right (g t : G) (ht : t ∈ diagonalTorus 2) : hopf (g*t) = hopf g := by
  let z := argUnit (t.val 0 0)
  have e : dia z = t := dia_eq t ht
  rw [← e]
  have h : (z:ℂ)*conj (z:ℂ) = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,z.norm_coe]; norm_num
  simp [hopf,right_col,Circle.norm_coe]
  linear_combination 2 * g.val 1 0 * conj (g.val 0 0) * h

def lengthH (p : H) : ℝ := Real.sqrt (p.2^2 + ‖p.1‖^2)
theorem lengthH_cont : Continuous lengthH := by unfold lengthH; fun_prop
theorem lengthH_nonneg (p) : 0 ≤ lengthH p := Real.sqrt_nonneg _
theorem lengthH_sq (p) : lengthH p ^ 2 = p.2^2 + ‖p.1‖^2 := Real.sq_sqrt (by positivity)
theorem lengthH_hopf (g : G) : lengthH (hopf g) = 1 := by
  have h := congrArg (fun v : ℝ => v ^ 2) (col_norm g)
  rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two] at h
  change ‖g.val 0 0‖^2 + ‖g.val 1 0‖^2 = 1^2 at h
  apply (sq_eq_sq₀ (lengthH_nonneg _) zero_le_one).mp
  rw [lengthH_sq]
  simp only [hopf,norm_mul,Complex.norm_ofNat,RCLike.norm_conj]
  linear_combination (‖g.val 0 0‖^2 + ‖g.val 1 0‖^2 + 1) * h

def projectV (p : H) (v : V) : V :=
  WithLp.toLp 2 ![((lengthH p : ℂ) + (p.2:ℂ)) * v 0 + conj p.1 * v 1,
    p.1 * v 0 + ((lengthH p : ℂ) - (p.2:ℂ)) * v 1]

theorem projectV_cont : Continuous (Function.uncurry projectV) := by
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro i
  fin_cases i <;> simp [lengthH] <;> fun_prop

theorem lengthH_mul (p : H) :
    (lengthH p : ℂ)^2 = (p.2 : ℂ)^2 + p.1 * conj p.1 := by
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,← Complex.ofReal_pow,
    lengthH_sq,Complex.ofReal_add,Complex.ofReal_pow]

theorem projectV_twice (p : H) (v : V) :
    projectV p (projectV p v) = (2 * lengthH p) • projectV p v := by
  ext i
  fin_cases i <;> simp [projectV,Complex.real_smul]
  · linear_combination -(v 0) * lengthH_mul p
  · linear_combination -(v 1) * lengthH_mul p

theorem projectV_scale (p : H) (r : ℝ) (v : V) :
    projectV p (r • v) = r • projectV p v := by
  ext i
  fin_cases i <;> simp [projectV,Complex.real_smul] <;> ring

def InLine (p : H) (g : G) : Prop := projectV p (col g) = (2 * lengthH p) • col g

theorem project_cont {D : Type*} [TopologicalSpace D] {p : D → H} {g : D → G}
    (hp : Continuous p) (hg : Continuous g) :
    Continuous (fun d => projectV (p d) (col (g d))) := by
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro i
  have hq (i : Fin 2) := (PiLp.continuous_apply 2 _ i).comp (col_cont.comp hg)
  have hl := Complex.continuous_ofReal.comp (lengthH_cont.comp hp)
  have ht := Complex.continuous_ofReal.comp hp.snd
  fin_cases i
  · exact ((hl.add ht).mul (hq 0)).add (hp.fst.star.mul (hq 1))
  · exact (hp.fst.mul (hq 0)).add ((hl.sub ht).mul (hq 1))

theorem inLine_closed : IsClosed {w : H × G | InLine w.1 w.2} := by
  unfold InLine
  apply isClosed_eq
  · exact project_cont continuous_fst continuous_snd
  · exact ((continuous_const.mul (lengthH_cont.comp continuous_fst))).smul (col_cont.comp continuous_snd)

theorem inLine_hopf (g : G) : InLine (hopf g) g := by
  have h := congrArg (fun v : ℝ => v ^ 2) (col_norm g)
  rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two] at h
  change ‖g.val 0 0‖^2 + ‖g.val 1 0‖^2 = 1^2 at h
  have hc : (‖g.val 0 0‖ : ℂ)^2 + (‖g.val 1 0‖ : ℂ)^2 = 1 := by
    simpa using congrArg Complex.ofReal h
  have hc' (x : ℂ) : x * conj x = (‖x‖ : ℂ)^2 := Complex.mul_conj' _
  unfold InLine projectV
  rw [lengthH_hopf]
  ext i
  fin_cases i <;> simp [col,hopf,Complex.real_smul,Matrix.col,show conj (2:ℂ) = 2 by rw [one_add_one_eq_two.symm,map_add,map_one]]
  · linear_combination g.val 0 0 * hc + 2 * g.val 0 0 * hc' (g.val 1 0)
  · linear_combination g.val 1 0 * hc + 2 * g.val 1 0 * hc' (g.val 0 0)

theorem projectV_det (p : H) (v w : V) :
    projectV p v 0 * projectV p w 1 - projectV p v 1 * projectV p w 0 = 0 := by
  simp [projectV]
  linear_combination (v 0 * w 1 - v 1 * w 0) * lengthH_mul p

theorem inLine_unique {p : H} (hp : 0 < lengthH p) {g h : G}
    (hg : InLine p g) (hh : InLine p h) : g⁻¹ * h ∈ diagonalTorus 2 := by
  have e := projectV_det p (col g) (col h)
  rw [hg,hh] at e
  have hn : ((2 * lengthH p : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  rw [← entry_zero]
  change (g.valᴴ * h.val) 1 0 = 0
  rw [adj,Matrix.mul_apply,Fin.sum_univ_two,Matrix.adjugate_fin_two]
  simp [col,Matrix.col,Complex.real_smul] at e ⊢
  apply mul_left_cancel₀ (pow_ne_zero 2 hn)
  push_cast
  linear_combination e

theorem projectV_line (p : H) (v : V) (h : projectV p v ≠ 0) :
    InLine p (unitOf (projectV p v)) := by
  unfold InLine
  rw [unitOf_spec h,NormedSpace.normalize,projectV_scale,projectV_twice,smul_comm]

theorem inLine_exists (p : H) (hp : 0 < lengthH p) : ∃ g, InLine p g := by
  suffices he : ∃ v, projectV p v ≠ 0 by
    obtain ⟨v,hv⟩ := he
    exact ⟨_,projectV_line p v hv⟩
  by_contra! e
  have e₀ := congrArg (fun v : V => v 0) (e (WithLp.toLp 2 ![1,0]))
  have e₁ := congrArg (fun v : V => v 1) (e (WithLp.toLp 2 ![0,1]))
  simp [projectV] at e₀ e₁
  have he : (lengthH p : ℂ) = 0 := by linear_combination e₀/2 + e₁/2
  exact (Complex.ofReal_ne_zero.mpr hp.ne') he

theorem inLine_lift {D : Type*} [MetricSpace D] {m : D → I → H}
    (hm : Continuous m.uncurry) (hp : ∀ x t, 0 < lengthH (m x t))
    (p : H) (h0 : 0 < lengthH p) (he : ∀ x, m x 0 = p) :
    ∃ g : D → G, Continuous g ∧ ∀ x, InLine (m x 1) (g x) := by
  let U := {q | 0 < lengthH q}
  let f (x : D) (t : I) : U := ⟨m x t,hp x t⟩
  let A := {w : U × G | InLine w.1.val w.2}
  let r (w : U × G) := projectV w.1.val (col w.2)
  let B := {w | r w ≠ 0}
  have hc : Continuous r := project_cont (continuous_subtype_val.comp continuous_fst) continuous_snd
  have hab : A ⊆ B := by
    rintro ⟨q,g⟩ (h : InLine q.val g)
    change projectV q.val (col g) ≠ 0
    have hq : 0 < lengthH q.val := q.prop
    rw [h]
    exact smul_ne_zero (by positivity) (norm_ne_zero_iff.mp (by rw [col_norm]; exact one_ne_zero))
  obtain ⟨v,hv⟩ := inLine_exists p h0
  refine lift_end (f := f) (A := A) (B := B) (hm.subtype_mk _)
    (inLine_closed.preimage ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))
    (isOpen_ne_fun hc continuous_const) hab (unitOf ∘ r) (unitOf_cont.comp hc.continuousOn (fun _ h => h))
    (fun w h => projectV_line w.1.val (col w.2) h) ?_ v (fun x => by
      change InLine (m x 0) v
      rwa [he])
  · rintro ⟨q,g⟩ (h : InLine q.val g)
    have hq : 0 < lengthH q.val := q.prop
    change unitOf (projectV q.val (col g)) = g
    apply col_inj
    rw [unitOf_spec (show projectV q.val (col g) ≠ 0 from hab (a := (q,g)) h),h,
      normalize_smul_of_pos (by positivity),normalize_eq_self_of_norm_eq_one (col_norm _)]

end Hopf

section Winding
open Real

theorem circle_split {f : Circle → Circle} (hf : Continuous f) :
    ∃ n : ℤ, ∃ L : Circle → ℝ, Continuous L ∧ ∀ z, f z / z^n = Circle.exp (L z) := by
  obtain ⟨r,hr⟩ := Circle.exp_surjective (f (Circle.exp 0))
  obtain ⟨a,⟨_,ha⟩,_⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    (⟨f ∘ Circle.exp,hf.comp Circle.exp.continuous⟩ : C(ℝ,Circle)) 0 r hr
  have he (t) : Circle.exp (a t) = f (Circle.exp t) := congrFun ha t
  obtain ⟨n,hn⟩ := Circle.exp_eq_exp.mp
    (show Circle.exp (a (0 + 2*π)) = Circle.exp (a 0) by rw [he,he,Circle.exp_add_two_pi])
  have hs : (fun x => a (x + 2*π)) = fun x => a x + n * (2*π) := by
    apply Circle.isCoveringMap_exp.eq_of_comp_eq (by fun_prop) (by fun_prop) _ 0 hn
    funext x
    simp only [Function.comp_apply,he,Circle.exp_two_pi,Circle.exp_add,
      Circle.exp_int_mul_two_pi,mul_one]
  let b : ℝ → ℝ := fun x => a x - n * x
  have hb : Function.Periodic b (2*π) := fun x => by
    dsimp [b]
    rw [congrFun hs x]
    ring
  let L := b ∘ Function.surjInv Circle.exp_surjective
  have hL (x : ℝ) : L (Circle.exp x) = b x := by
    obtain ⟨m,hm⟩ := Circle.exp_eq_exp.mp (Function.surjInv_eq Circle.exp_surjective (Circle.exp x))
    dsimp [L]
    rw [hm,← zsmul_eq_mul]
    exact hb.zsmul m x
  refine ⟨n,L,?_,?_⟩
  · apply (Circle.isCoveringMap_exp.isQuotientMap Circle.exp_surjective).continuous_iff.mpr
    rw [show L ∘ Circle.exp = b from funext hL]
    unfold b
    fun_prop
  · intro z
    obtain ⟨x,rfl⟩ := Circle.exp_surjective z
    rw [hL]
    simp only [b,Circle.exp_sub,Circle.exp_intCast_mul,he]

theorem unit_degree {n : ℤ} {f : Circle → Circle} (hf : Continuous f)
    {L : Circle → ℝ} (hl : Continuous L) (z : Circle)
    (he : ∀ t, t * z / (f t)^n = Circle.exp (L t)) : n = 1 ∨ n = -1 := by
  obtain ⟨m,a,ha,ea⟩ := circle_split hf
  obtain ⟨r,hr⟩ := Circle.exp_surjective z
  let b (t : ℝ) := L (Circle.exp t) + (n : ℝ) * a (Circle.exp t) - r
  have hb (t) : Circle.exp (b t) = Circle.exp (((1:ℝ) - m*n)*t) := by
    rw [sub_mul,one_mul,mul_comm (m:ℝ),mul_assoc]
    dsimp [b]
    rw [Circle.exp_sub,Circle.exp_add,← he,Circle.exp_intCast_mul,← ea,hr,
      Circle.exp_sub,Circle.exp_intCast_mul,Circle.exp_intCast_mul,div_zpow]
    simp only [div_eq_mul_inv]
    simp [mul_assoc,mul_comm,mul_left_comm]
  have h : b = fun x => ((1:ℝ) - m*n)*x + b 0 := by
    apply Circle.isCoveringMap_exp.eq_of_comp_eq (by unfold b; fun_prop) (by fun_prop) _ 0 (by simp)
    funext t
    simp only [Function.comp_apply,hb,Circle.exp_add,mul_zero,Circle.exp_zero,mul_one]
  have hp : b (2*π) = b 0 := by simp [b]
  have hn : (1:ℝ) - m*n = 0 := by
    have h' := congrFun h (2*π)
    exact (mul_eq_zero.mp (show (1 - (m:ℝ)*n) * (2*π) = 0 by linarith)).resolve_right
      (by positivity)
  have hmn : m*n = (1:ℤ) := by exact_mod_cast (sub_eq_zero.mp hn).symm
  exact Int.isUnit_iff.mp (isUnit_of_mul_isUnit_right (hmn ▸ isUnit_one : IsUnit (m*n)))
end Winding

section Disk
theorem homotopy_log {D : Type*} [TopologicalSpace D] {h : I × D → Circle}
    (hc : Continuous h) {l : D → ℝ} (hl : Continuous l)
    (he : ∀ x, h (0,x) = Circle.exp (l x)) :
    ∃ u : D → ℝ, Continuous u ∧ ∀ x, h (1,x) = Circle.exp (u x) := by
  let a := Circle.isCoveringMap_exp.liftHomotopy ⟨h,hc⟩ ⟨l,hl⟩ he
  exact ⟨fun x => a (1,x),a.continuous.comp (continuous_const.prodMk continuous_id),
    fun x => (congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts ⟨h,hc⟩ ⟨l,hl⟩ he) (1,x)).symm⟩

def punct (r : ℝ) := {z : ℂ | ‖z‖ ≤ r ∧ z ≠ 0}

theorem disk_split {r : ℝ} (hr : 0 < r) {u : ℂ → Circle} (hu : ContinuousOn u (punct r)) :
    ∃ n : ℤ, ∃ l : ℂ → ℝ, ContinuousOn l (punct r) ∧
      ∀ z ∈ punct r, u z / argUnit z ^ n = Circle.exp (l z) := by
  let polar (s : ℝ) (z : Circle) := s • (z:ℂ)
  have mem {s : ℝ} (hs : 0 < s) (hsr : s ≤ r) (z : Circle) : polar s z ∈ punct r := by
    have hn : ‖polar s z‖ = s := by
      rw [show polar s z = s • (z:ℂ) from rfl,norm_smul,z.norm_coe,mul_one,Real.norm_eq_abs,
        abs_of_pos hs]
    exact ⟨hn.le.trans hsr,norm_ne_zero_iff.mp (hn.symm ▸ hs.ne')⟩
  have pc : Continuous (polar r) := (continuous_const (y := r)).smul (show Continuous (fun z : Circle => (z:ℂ)) from continuous_subtype_val)
  obtain ⟨n,L,hL,e⟩ := circle_split (hu.comp_continuous pc (mem hr le_rfl))
  let d := fun w : I × punct r => (1-w.1.val)*r + w.1.val*‖w.2.val‖
  have hd : Continuous d := by unfold d; fun_prop
  have hm (w : I × punct r) : 0 < d w ∧ d w ≤ r := by
    have h := norm_pos_iff.mpr w.2.prop.2
    have h1 := w.1.prop.1
    have h2 := w.1.prop.2
    have h3 := w.2.prop.1
    dsimp [d]
    constructor <;> nlinarith
  let a := fun z : punct r => argUnit z.val
  have ha : Continuous a := argUnit_cont.comp_continuous continuous_subtype_val (fun z => z.prop.2)
  let v (w : I × punct r) := polar (d w) (a w.2)
  have hv : Continuous v := hd.smul (continuous_subtype_val.comp (ha.comp continuous_snd))
  have hc : Continuous (fun w : I × punct r => u (v w) / a w.2 ^ n) :=
    (hu.comp_continuous hv (fun w => mem (hm w).1 (hm w).2 _)).div' ((ha.comp continuous_snd).zpow _)
  have he (z : punct r) : u (v (0,z)) / a z ^ n = Circle.exp (L (a z)) := by
    simpa [v,d] using e (a z)
  obtain ⟨l,hl,el⟩ := homotopy_log hc (hL.comp ha) he
  classical
  let g := fun z => if h : z ∈ punct r then l ⟨z,h⟩ else 0
  refine ⟨n,g,continuousOn_iff_continuous_domRestrict.mpr (hl.congr ?_),?_⟩
  · intro z; simp [g,z.prop]
  · intro z hz
    have h : v (1,⟨z,hz⟩) = z := by
      simp [v,d,a,polar,argUnit,hz.2]
      exact norm_smul_normalize z
    have e' := el ⟨z,hz⟩
    simpa [h,g,hz,a] using e'
end Disk

theorem lengthH_pos {p : H} (h : p ≠ 0) : 0 < lengthH p := by
  apply Real.sqrt_pos.mpr
  by_cases hh : p.1 = 0
  · have h' : p.2 ≠ 0 := fun e => h (Prod.ext hh e)
    exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h') (sq_nonneg _)
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos (norm_pos_iff.mpr hh) _)

theorem line_up {p : H} (hp : 0 < lengthH p) (ht : 0 ≤ p.2) {g : G} (h : InLine p g) :
    g.val 0 0 ≠ 0 := by
  intro e
  have h1 := congrArg (fun v : V => v 1) h
  simp [projectV,col,Matrix.col,e,Complex.real_smul] at h1
  have hn : g.val 1 0 ≠ 0 := by
    intro e'
    have hc := congrArg (fun v : ℝ => v ^ 2) (col_norm g)
    simp [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two,col,Matrix.col,e,e'] at hc
  have he : ((lengthH p : ℂ) - p.2) = 2 * (lengthH p : ℂ) := h1.resolve_right hn
  have hr := congrArg Complex.re he
  simp at hr
  linarith

theorem line_down {p : H} (hp : 0 < lengthH p) (ht : p.2 ≤ 0) {g : G} (h : InLine p g) :
    g.val 1 0 ≠ 0 := by
  intro e
  have h1 := congrArg (fun v : V => v 0) h
  simp [projectV,col,Matrix.col,e,Complex.real_smul] at h1
  have hn : g.val 0 0 ≠ 0 := by
    intro e'
    have hc := congrArg (fun v : ℝ => v ^ 2) (col_norm g)
    simp [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two,col,Matrix.col,e,e'] at hc
  have he : ((lengthH p : ℂ) + p.2) = 2 * (lengthH p : ℂ) := h1.resolve_right hn
  have hr := congrArg Complex.re he
  simp at hr
  linarith

theorem line_belt {p : H} (hp : 0 < lengthH p) (ht : p.2 = 0) {g : G} (h : InLine p g) :
    argUnit (g.val 1 0) = argUnit p.1 * argUnit (g.val 0 0) := by
  have h0 := line_up hp ht.ge h
  have h1 := line_down hp ht.le h
  have he := congrArg (fun v : V => v 1) h
  simp [projectV,col,Matrix.col,ht,Complex.real_smul] at he
  have hz : ‖p.1‖ = lengthH p := by simp [lengthH,ht]
  have eq : p.1 * g.val 0 0 = (lengthH p : ℂ) * g.val 1 0 := by linear_combination he
  have hn : ‖g.val 0 0‖ = ‖g.val 1 0‖ := by
    have h' := congrArg norm eq
    simp only [norm_mul,hz,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp] at h'
    exact mul_left_cancel₀ hp.ne' h'
  have hn' : p.1 ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; exact hp.ne')
  apply Circle.ext
  rw [Circle.coe_mul,argUnit_coe h1,argUnit_coe hn',argUnit_coe h0,hz,hn,div_mul_div_comm,
    eq,mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr hp.ne')]

def north (p : H) : Prop := 0 ≤ p.2
def south (p : H) : Prop := p.2 ≤ 0

/-- 将两侧的相位分别除以 Hopf 提升相位的 n 次幂，得到全局圆值同伦。
边界圆的绕数为 1，因此 n 整除 1。 -/
theorem degree_of_cone (n : ℤ)
    (p : I × Circle → H) (hp : Continuous p) (h0 : ∀ w, p w ≠ 0)
    (p₀ : H) (hp₀ : ∀ z, p (0,z) = p₀)
    (a b : I × Circle → Circle)
    (ha : ContinuousOn a {w | north (p w)}) (hb : ContinuousOn b {w | south (p w)})
    (he : ∀ w, (p w).2 = 0 → b w = a w * (argUnit (p w).1)^n)
    (x y c : Circle) (ha₀ : ∀ z, a (0,z) = x) (hb₀ : ∀ z, b (0,z) = y)
    (final : (∀ z, north (p (1,z)) ∧ a (1,z) = z * c) ∨
      (∀ z, south (p (1,z)) ∧ b (1,z) = z * c)) : n = 1 ∨ n = -1 := by
  classical
  let m := fun (w : I × Circle) (t : I) => p (t*w.1,w.2)
  have hm : Continuous m.uncurry := hp.comp
    ((continuous_snd.mul continuous_fst.fst).prodMk continuous_fst.snd)
  obtain ⟨g,hg,hg'⟩ := inLine_lift hm (fun _ _ => lengthH_pos (h0 _)) p₀
    (by rw [← hp₀ 1]; exact lengthH_pos (h0 _)) (fun w => by simp [m,hp₀])
  have hh (w) : InLine (p w) (g w) := by simpa [m] using hg' w
  let N := {w | north (p w)}
  let J := {w | south (p w)}
  have hN : IsClosed N := isClosed_le continuous_const hp.snd
  have hJ : IsClosed J := isClosed_le hp.snd continuous_const
  let u := fun w => argUnit ((g w).val 0 0)
  let v := fun w => argUnit ((g w).val 1 0)
  have hu : ContinuousOn u N := argUnit_cont.comp
    ((continuous_subtype_val.comp hg).matrix_elem 0 0).continuousOn
    (fun w h => line_up (lengthH_pos (h0 w)) h (hh w))
  have hv : ContinuousOn v J := argUnit_cont.comp
    ((continuous_subtype_val.comp hg).matrix_elem 1 0).continuousOn
    (fun w h => line_down (lengthH_pos (h0 w)) h (hh w))
  let L := N.piecewise (fun w => a w / (u w)^n) (fun w => b w / (v w)^n)
  have eN {w} (h : w ∈ N) : L w = a w / u w^n := piecewise_eq_of_mem _ _ _ h
  have eJ {w} (h : w ∈ J) : L w = b w / v w^n := by
    by_cases h' : w ∈ N
    · have h₀ : (p w).2 = 0 := le_antisymm h h'
      have h₁ : v w = argUnit (p w).1 * u w :=
        line_belt (lengthH_pos (h0 w)) h₀ (hh _)
      rw [eN h',h₁,he w h₀,mul_zpow,mul_comm (a w),mul_div_mul_left_eq_div]
    · exact piecewise_eq_of_notMem _ _ _ h'
  have hL : Continuous L := by
    rw [← continuousOn_univ, show (univ : Set (I × Circle)) = N ∪ J from
      Set.ext fun w => iff_of_true trivial (le_total 0 (p w).2)]
    exact ((ha.div' (hu.zpow n)).congr (fun _ h => eN h)).union_of_isClosed
      ((hb.div' (hv.zpow n)).congr (fun _ h => eJ h)) hN hJ
  have start : ∃ d : Circle → Circle, Continuous d ∧ ∃ k, ∀ z, L (0,z) = k / (d z)^n := by
    rcases le_total 0 p₀.2 with h|h
    · have hs (z) : ((0:I),z) ∈ N := by change 0 ≤ (p (0,z)).2; rwa [hp₀]
      exact ⟨_,hu.comp_continuous (continuous_const.prodMk continuous_id) hs,x,
        fun z => by rw [eN (hs _),ha₀]; rfl⟩
    · have hs (z) : ((0:I),z) ∈ J := by change (p (0,z)).2 ≤ 0; rwa [hp₀]
      exact ⟨_,hv.comp_continuous (continuous_const.prodMk continuous_id) hs,y,
        fun z => by rw [eJ (hs _),hb₀]; rfl⟩
  obtain ⟨d,hd,k,ek⟩ := start
  obtain ⟨r,hr⟩ := Circle.exp_surjective k
  let K := fun w : I × Circle => L w * (d w.2)^n
  have hK : Continuous K := hL.mul ((hd.comp continuous_snd).zpow n)
  obtain ⟨l,hl,el⟩ := homotopy_log hK (continuous_const (y := r)) (by intro z; simp [K,ek,hr])
  have finish (j : Circle → Circle) (hj : Continuous j)
      (he : ∀ z, L (1,z) = z*c / j z^n) : n = 1 ∨ n = -1 := by
    apply unit_degree (hj.div' hd) hl c
    intro z
    rw [← el]
    change z*c / (j z/d z)^n = L (1,z) * d z^n
    rw [div_zpow,div_div_eq_mul_div,he,div_mul_eq_mul_div]
  rcases final with h|h
  · exact finish (fun z => u (1,z))
      (hu.comp_continuous (continuous_const.prodMk continuous_id) (fun z => (h z).1))
      (fun z => by rw [eN (h z).1,(h z).2])
  · exact finish (fun z => v (1,z))
      (hv.comp_continuous (continuous_const.prodMk continuous_id) (fun z => (h z).1))
      (fun z => by rw [eJ (h z).1,(h z).2])

/-- 在任意小的邻域内，找一个避开给定轨道的圆盘，其边界是对角圆群的轨道。 -/
def SmallCones {X : Type*} [TopologicalSpace X] [MulAction G X] (x : X) : Prop :=
  ∀ U ∈ 𝓝 x, ∃ (y : X) (γ : I × Circle → X), Continuous γ ∧
    (∀ w, γ w ∈ U ∧ γ w ∉ orbit G x) ∧ (∀ z, γ (0,z) = γ (0,1)) ∧
      ∀ z, γ (1,z) = dia z • y

section SmoothCones

open scoped Manifold ContDiff
open Metric

theorem small_image {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [FiniteDimensional ℝ D] (h : Module.finrank ℝ D < 6)
    {f : D → Model} {s : Set D}
    (h₁ : ∀ a ∈ s, ∃ g : D → Model, ContDiffAt ℝ 1 g a ∧ f =ᶠ[𝓝[s] a] g) :
    Dense (f '' s)ᶜ := by
  apply dense_compl_of_dimH_lt_finrank
  have e : dimH (f '' s) ≤ dimH s := by
    apply dimH_image_le_of_locally_lipschitzOn
    intro x hx
    obtain ⟨g,hg,he⟩ := h₁ x hx
    obtain ⟨C,t,ht,hc⟩ := hg.exists_lipschitzOnWith
    refine ⟨C,t ∩ {x | f x = g x}, inter_mem (mem_nhdsWithin_of_mem_nhds ht) he,?_⟩
    intro u hu v hv
    rw [show f u = g u from hu.2, show f v = g v from hv.2]
    exact hc hu.1 hv.1
  apply (e.trans (dimH_mono (subset_univ _))).trans_lt
  rw [Real.dimH_univ_eq_finrank]
  exact Nat.cast_lt.mpr (by simpa [Model] using h)

variable [IsManifold 𝓘(ℝ, Model) ∞ M]

theorem chart_orbit {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    (hs : smoothAction M) (x y : M) {s : Set D} {a : D} (ha : a ∈ s)
    {u : D → G} {v : D → Entries} (hv : ContDiff ℝ 1 v)
    (hd : ∀ z ∈ s, (u z).val = v z)
    (hm : u a • y ∈ (chartAt Model x).source) :
    ∃ f : D → Model, ContDiffAt ℝ 1 f a ∧
      (fun z => chartAt Model x (u z • y)) =ᶠ[𝓝[s] a] f := by
  obtain ⟨U,F,hU,hu,hF,he⟩ := hs (u a) y
  let k : D → Entries × M := fun z => (v z,y)
  have hk : ContMDiffAt 𝓘(ℝ,D) (𝓘(ℝ,Entries).prod 𝓘(ℝ,Model)) 1 k a :=
    hv.contDiffAt.contMDiffAt.prodMk contMDiffAt_const
  have hU' : U ∈ 𝓝 (k a) := hU.mem_nhds (by dsimp [k]; rw [← hd a ha]; exact hu)
  have hsrc : F (k a) ∈ (chartAt Model x).source := by
    dsimp [k]; rw [← hd a ha,he _ _ hu]; exact hm
  have hc : ContMDiffAt 𝓘(ℝ,Model) 𝓘(ℝ,Model) ∞ (extChartAt 𝓘(ℝ,Model) x) (F (k a)) :=
    contMDiffAt_extChartAt' hsrc
  refine ⟨extChartAt 𝓘(ℝ,Model) x ∘ F ∘ k,
    ((hc.of_le (by simp : (1:ℕ∞ω) ≤ ∞)).comp a
      (((hF.contMDiffAt hU').of_le (by simp)).comp a hk)).contDiffAt, ?_⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (hk.continuousAt.preimage_mem_nhds hU')] with z hz h
  change chartAt Model x (u z • y) = chartAt Model x (F (v z,y))
  rw [← hd z hz,he _ _ (by rw [hd z hz]; exact h)]

def inputVec (p : H) : V := WithLp.toLp 2 ![(p.2:ℂ),p.1]

def sliceMatrix (p : H) : Entries :=
  !![(p.2:ℂ),-conj p.1;p.1,(p.2:ℂ)]

theorem sliceMatrix_eq (p : H) (h : ‖inputVec p‖ = 1) :
    (unitOf (inputVec p)).val = sliceMatrix p := by
  let g := unitOf (inputVec p)
  have e : col g = inputVec p := (unitOf_spec
    (norm_ne_zero_iff.mp (by rw [h]; exact one_ne_zero))).trans (normalize_eq_self_of_norm_eq_one h)
  have h0 : g.val 0 0 = (p.2 : ℂ) := congrArg (fun v : V => v 0) e
  have h1 : g.val 1 0 = p.1 := congrArg (fun v : V => v 1) e
  have h2 := congrArg (fun A : Mat 2 => A 1 0) (adj g)
  have h3 := congrArg (fun A : Mat 2 => A 1 1) (adj g)
  simp [Matrix.adjugate_fin_two,h0,h1] at h2 h3
  change g.val = _
  funext i j
  fin_cases i <;> fin_cases j <;> simp [sliceMatrix,h0,h1]
  · apply star_injective; simpa using h2
  · apply star_injective; simpa using h3

omit [TopologicalSpace M] [ChartedSpace Model M] [IsManifold 𝓘(ℝ, Model) ∞ M] in
theorem slice_covers (x : M) (hx : stabilizer G x = diagonalTorus 2) (g : G) :
    ∃ p : H, ‖inputVec p‖ = 1 ∧ unitOf (inputVec p) • x = g • x := by
  obtain ⟨z,hz⟩ : ∃ z : Circle, g.val 0 0 * (z:ℂ) = ↑‖g.val 0 0‖ := by
    by_cases h : g.val 0 0 = 0
    · exact ⟨1,by simp [h]⟩
    refine ⟨(argUnit (g.val 0 0))⁻¹,?_⟩
    rw [Circle.coe_inv,argUnit_coe h,inv_div,mul_div_cancel₀ _ h]
  let p : H := (g.val 1 0 * (z:ℂ),‖g.val 0 0‖)
  have hp : inputVec p = col (g * dia z) := by
    ext i
    change inputVec p i = (g * dia z).val i 0
    rw [right_col]
    fin_cases i
    · exact hz.symm
    · rfl
  have hzx : dia z • x = x := mem_stabilizer_iff.mp (by rw [hx]; exact dia_mem z)
  exact ⟨p,by rw [hp,col_norm],by rw [hp,unitOf_col,mul_smul,hzx]⟩

abbrev Parameters := H × ℝ × ℝ

theorem slice_smooth : ContDiff ℝ 1 (fun w : Parameters => sliceMatrix w.1) := by
  apply contDiff_pi.mpr
  intro i
  apply contDiff_pi.mpr
  intro j
  fin_cases i <;> fin_cases j
  · exact Complex.ofRealCLM.contDiff.comp contDiff_fst.snd
  · exact (Complex.conjCLE.contDiff.comp contDiff_fst.fst).neg
  · exact contDiff_fst.fst
  · exact Complex.ofRealCLM.contDiff.comp contDiff_fst.snd

def loopMatrix (w : Parameters) : Entries := (dia (Circle.exp w.2.1)).val

theorem loop_smooth : ContDiff ℝ 1 loopMatrix := by
  apply contDiff_pi.mpr
  intro i
  apply contDiff_pi.mpr
  intro j
  have he : ContDiff ℝ 1 (fun w : Parameters => (Circle.exp w.2.1:ℂ)) :=
    ((Complex.ofRealCLM.contDiff.comp contDiff_snd.fst).mul contDiff_const).cexp
  fin_cases i <;> fin_cases j
  · exact he
  · exact contDiff_const
  · exact contDiff_const
  · exact Complex.conjCLE.contDiff.comp he

theorem avoid (hs : smoothAction M) (x y : M) (hx : stabilizer G x = diagonalTorus 2)
    (hy : ∀ z, dia z • y ∈ (chartAt Model x).source) :
    Dense {a : Model | ∀ m ∈ orbit G x, m ∈ (chartAt Model x).source →
      ∀ z : Circle, ∀ r : ℝ, a ≠ chartAt Model x m + r • (chartAt Model x m -
        chartAt Model x (dia z • y))} := by
  let e := chartAt Model x
  let s := {w : Parameters | ‖inputVec w.1‖ = 1 ∧ unitOf (inputVec w.1) • x ∈ e.source}
  let f := fun w : Parameters => e (unitOf (inputVec w.1) • x)
  let g := fun w : Parameters => e (dia (Circle.exp w.2.1) • y)
  let bad := fun w : Parameters => f w + w.2.2 • (f w - g w)
  have hd : Dense (bad '' s)ᶜ := by
    apply small_image (by simp [Parameters,H,Module.finrank_prod,Complex.finrank_real_complex])
    intro w hw
    obtain ⟨u,hu,he⟩ := chart_orbit hs x x hw (u := fun w => unitOf (inputVec w.1))
      slice_smooth (fun v h => sliceMatrix_eq _ h.1) hw.2
    obtain ⟨v,hv,hv'⟩ := chart_orbit hs x y hw (u := fun w => dia (Circle.exp w.2.1))
      loop_smooth (fun _ _ => rfl) (hy _)
    refine ⟨fun w => u w + w.2.2 • (u w - v w),
      hu.add (contDiffAt_snd.snd.smul (hu.sub hv)),?_⟩
    filter_upwards [he,hv'] with w hu' hv''
    change f w = u w at hu'
    change g w = v w at hv''
    simp only [bad,hu',hv'']
  apply hd.mono
  intro a ha m hm h z r h'
  obtain ⟨g₀,rfl⟩ := mem_orbit_iff.mp hm
  obtain ⟨p,hp,hq⟩ := slice_covers x hx g₀
  obtain ⟨t,rfl⟩ := Circle.exp_surjective z
  apply ha
  exact ⟨(p,t,r),⟨hp,by dsimp; rw [hq]; exact h⟩,by dsimp [bad,f,g]; rw [hq]; exact h'.symm⟩

/-- 在六维坐标球中选取锥顶。导致锥面碰到奇异轨道的锥顶落在至多五维的光滑像中。 -/
theorem smooth_cones (hs : smoothAction M) (x : M) (hx : stabilizer G x = diagonalTorus 2) :
    SmallCones x := by
  have : ContinuousSMul G M := action_continuous hs
  have fix (z) : dia z • x = x := mem_stabilizer_iff.mp (by rw [hx]; exact dia_mem z)
  let e := chartAt Model x
  have ex : x ∈ e.source := mem_chart_source _ _
  intro U hu
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp (e.image_mem_nhds ex
    (inter_mem hu (e.open_source.mem_nhds ex)))
  let B := ball (e x) r
  have hB (z) (hz : z ∈ B) : z ∈ e.target ∧ e.symm z ∈ U := by
    obtain ⟨w,⟨hw,hw'⟩,rfl⟩ := hr' hz
    exact ⟨e.map_source hw',by rw [e.left_inv hw']; exact hw⟩
  have hv : ∀ᶠ y in 𝓝 x, ∀ z, dia z • y ∈ e.source ∧ e (dia z • y) ∈ B := by
    let P (w : M × Circle) := dia w.2 • w.1 ∈ e.source ∧ e (dia w.2 • w.1) ∈ B
    have hh : ∀ w ∈ (Prod.fst : M × Circle → M) ⁻¹' {x}, ∀ᶠ u in 𝓝 w, P u := by
      rintro ⟨w,z⟩ (h : w = x)
      subst w
      have hc : Tendsto (fun w : M × Circle => dia w.2 • w.1) (𝓝 (x,z)) (𝓝 x) := by
        have H : Continuous (fun w : M × Circle => dia w.2 • w.1) :=
          (dia_cont.comp continuous_snd).smul continuous_fst
        have he : Tendsto (fun w : M × Circle => dia w.2 • w.1) (𝓝 (x,z)) (𝓝 (dia z • x)) :=
          H.continuousAt
        rwa [fix] at he
      exact hc.eventually (inter_mem (e.open_source.mem_nhds ex)
        ((e.continuousAt ex).preimage_mem_nhds (ball_mem_nhds _ hr)))
    filter_upwards [isClosedMap_fst_of_compactSpace.eventually_nhds_fiber (p := P) x hh]
      with y hy using fun z => hy (y,z) rfl
  have h₀ := avoid hs x x hx (fun z => by rw [fix]; exact ex)
  have hne : (e '' ({y | ∀ z, dia z • y ∈ e.source ∧ e (dia z • y) ∈ B} ∩ e.source)) ∈ 𝓝 (e x) :=
    e.image_mem_nhds ex (inter_mem hv (e.open_source.mem_nhds ex))
  have densePt {T V : Set Model} (hd : Dense T) (h : V ∈ 𝓝 (e x)) : ∃ a ∈ T, a ∈ V := by
    obtain ⟨ε,hε,hs⟩ := Metric.mem_nhds_iff.mp h
    obtain ⟨a,ha,hb⟩ := hd.exists_dist_lt (e x) hε
    exact ⟨a,ha,hs (by rw [Metric.mem_ball,dist_comm]; exact hb)⟩
  obtain ⟨b,hb,hb'⟩ := densePt h₀ hne
  obtain ⟨y,⟨hy,hys⟩,rfl⟩ := hb'
  have hy' : y ∉ orbit G x := fun h => hb y h hys 1 0 (by simp [e])
  obtain ⟨a,ha,ha'⟩ := densePt (avoid hs x y hx (fun z => (hy z).1))
    (ball_mem_nhds _ hr)
  let f (w : I × Circle) := (1-w.1.val) • a + w.1.val • e (dia w.2 • y)
  have hf (w) : f w ∈ B := convex_ball _ _ ha' (hy w.2).2
    (sub_nonneg.mpr w.1.prop.2) w.1.prop.1 (sub_add_cancel _ _)
  have hc : Continuous (fun w : I × Circle => e (dia w.2 • y)) :=
    e.continuousOn.comp_continuous ((dia_cont.comp continuous_snd).smul continuous_const)
      (fun w => (hy w.2).1)
  have hfc : Continuous f :=
    ((continuous_const.sub continuous_fst.subtype_val).smul continuous_const).add
      (continuous_fst.subtype_val.smul hc)
  have h1 (z) : e.symm (f (1,z)) = dia z • y := by simpa [f] using e.left_inv (hy z).1
  refine ⟨y,e.symm ∘ f,e.symm.continuousOn.comp_continuous hfc (fun w => (hB _ (hf w)).1),
    fun w => ⟨(hB _ (hf w)).2,?_⟩,fun z => by simp [f],h1⟩
  rintro hm
  obtain ⟨t,z⟩ := w
  by_cases ht : t = 1
  · subst t
    rw [Function.comp_apply,h1] at hm
    obtain ⟨g,hg⟩ := mem_orbit_iff.mp hm
    exact hy' (mem_orbit_iff.mpr ⟨(dia z)⁻¹ * g,by rw [mul_smul,hg,inv_smul_smul]⟩)
  have hn : 1 - t.val ≠ 0 := sub_ne_zero.mpr (fun h => ht (Subtype.ext h.symm))
  have Ht := (hB _ (hf (t,z))).1
  apply ha _ hm (e.map_target Ht) z (t.val / (1 - t.val))
  change a = e (e.symm (f (t,z))) + _ • (e (e.symm (f (t,z))) - _)
  rw [e.right_inv Ht]
  dsimp [f,e]
  apply (smul_right_injective _ hn)
  dsimp only
  rw [smul_add, smul_smul,mul_div_cancel₀ _ hn]
  module
end SmoothCones

section LocalModels
open Metric

def side (r : ℝ) (b : Bool) : Set H :=
  closedBall 0 r ∩ {v | if b = true then north v else south v}

theorem side_compact (r b) : IsCompact (side r b) := by
  apply (isCompact_closedBall _ _).inter_right
  cases b <;> simp only [Bool.false_eq_true,if_false,if_true,south,north]
  · exact isClosed_le continuous_snd continuous_const
  · exact isClosed_le continuous_const continuous_snd

theorem side_zero {r : ℝ} (hr : 0 < r) (b) : (0 : H) ∈ side r b := by
  refine ⟨mem_closedBall_self hr.le,?_⟩
  cases b <;> simp [north,south]

theorem side_union (r) : side r true ∪ side r false = closedBall 0 r := by
  ext x
  simp only [side,mem_union,mem_inter_iff,mem_ofPred_eq,north,south,Bool.false_eq_true,if_true,if_false]
  have := le_total 0 x.2
  tauto

def half (r : ℝ) (b : Bool) := side r b \ {0}

theorem half_lift {r : ℝ} (hr : 0 < r) (b : Bool) {m : H → H}
    (hm : ContinuousOn m (half r b)) (hp : ∀ z ∈ half r b, 0 < lengthH (m z)) :
    ∃ g : H → G, ContinuousOn g (half r b) ∧ ∀ z ∈ half r b, InLine (m z) (g z) := by
  classical
  let v : H := (0,if b = true then r else -r)
  have hv : v ∈ side r b := by
    cases b <;> simp [side,v,north,south,mem_closedBall,Prod.norm_def,abs_of_pos hr,hr.le]
  have hcv : Convex ℝ (side r b) := by
    apply (convex_closedBall _ _).inter
    intro x hx y hy s t hs ht _
    cases b <;> simp [north,south] at hx hy ⊢ <;> nlinarith
  let k (x : half r b) (t : I) := (1-t.val) • v + t.val • x.val
  have hmem (x : half r b) (t) : k x t ∈ half r b := by
    refine ⟨hcv hv x.prop.1 (sub_nonneg.mpr t.prop.2) t.prop.1 (sub_add_cancel _ _),?_⟩
    by_cases ht : t.val = 1
    · simpa [k,ht] using x.prop.2
    intro e
    have e' := congrArg Prod.snd (show k x t = 0 from e)
    have h := x.prop.1.2
    have ht' : 0 < 1 - t.val := sub_pos.mpr (lt_of_le_of_ne t.prop.2 ht)
    have hn := t.prop.1
    cases b <;> simp [k,v,north,south] at e' h <;> nlinarith
  have h0 (x : half r b) : k x 0 = v := by simp [k]
  have hn : v ∈ half r b := by
    refine ⟨hv,?_⟩
    cases b <;> simp [v,hr.ne']
  have hk : Continuous (Function.uncurry k) := by unfold k; fun_prop
  obtain ⟨u,hu,he⟩ := inLine_lift (m := fun x t => m (k x t))
    (hm.comp_continuous hk (fun w => hmem w.1 w.2)) (fun x t => hp _ (hmem x t))
    (m v) (hp _ hn) (fun x => by rw [h0])
  let g := fun x => if h : x ∈ half r b then u ⟨x,h⟩ else 1
  refine ⟨g, continuousOn_iff_continuous_domRestrict.mpr
    (hu.congr (fun z => by simp [g,z.prop])),fun x hx => ?_⟩
  simpa [k,g,hx] using he ⟨x,hx⟩

theorem equator_mem {r : ℝ} {z : ℂ} (hz : z ∈ punct r) (b : Bool) :
    (z,(0:ℝ)) ∈ half r b := by
  have h := hz.1
  have h' := hz.2
  cases b <;> simp [half,side,north,south,mem_closedBall,Prod.norm_def,h,h']

theorem diag_ne {g : G} (h : g ∈ diagonalTorus 2) : g.val 0 0 ≠ 0 := by
  have he : g.val 0 0 = (argUnit (g.val 0 0):ℂ) :=
    congrArg (fun a : G => a.val 0 0) (dia_eq g h).symm
  exact he.symm ▸ (argUnit (g.val 0 0)).coe_ne_zero

theorem inLine_right {p : H} {g : G} (hg : InLine p g) (u : Circle) :
    InLine p (g * dia u) := by
  have h0 := congrArg (fun a : V => a 0) hg
  have h1 := congrArg (fun a : V => a 1) hg
  simp [projectV,col,Matrix.col,Complex.real_smul] at h0 h1
  unfold InLine
  ext i
  have e (j) : col (g * dia u) j = g.val j 0 * (u:ℂ) := right_col _ _ _
  fin_cases i <;> simp [projectV,e,Complex.real_smul]
  · linear_combination (u:ℂ) * h0
  · linear_combination (u:ℂ) * h1

theorem extend_log {r : ℝ} {l : ℂ → ℝ} (hl : ContinuousOn l (punct r)) :
    ∃ L : H → ℝ, ContinuousOn L {p | p ≠ 0} ∧ ∀ z ∈ punct r, L (z,0) = l z := by
  classical
  let A := {p : H | p ≠ 0}
  let B := {w : A | ‖w.val.1‖ ≤ r ∧ w.val.2 = 0}
  have hB : IsClosed B := (isClosed_le continuous_subtype_val.fst.norm continuous_const).inter
    (isClosed_eq continuous_subtype_val.snd continuous_const)
  have hm (w : B) : w.val.val.1 ∈ punct r :=
    ⟨w.prop.1,fun e => w.val.prop (Prod.ext e w.prop.2)⟩
  let f : C(B,ℝ) := ⟨_,hl.comp_continuous (continuous_subtype_val.comp continuous_subtype_val).fst hm⟩
  obtain ⟨g,hg⟩ := f.exists_restrict_eq hB
  let L := fun p => if h : p ∈ A then g ⟨p,h⟩ else 0
  refine ⟨L,continuousOn_iff_continuous_domRestrict.mpr
    (g.continuous.congr (fun p => by simp [L,p.prop])),?_⟩
  intro z hz
  have h : (z,(0:ℝ)) ∈ A := fun e => hz.2 (congrArg Prod.fst e)
  dsimp [L]
  rw [dif_pos h]
  exact DFunLike.congr_fun hg ⟨⟨(z,0),h⟩,hz.1,rfl⟩

theorem pair_lift {r : ℝ} (hr : 0 < r) {m : H → H}
    (hm : ContinuousOn m (closedBall 0 r \ {0}))
    (hp : ∀ z ∈ closedBall 0 r \ {0}, 0 < lengthH (m z)) :
    ∃ (n : ℤ) (a b : H → G), ContinuousOn a (half r true) ∧ ContinuousOn b (half r false) ∧
      (∀ z ∈ half r true, InLine (m z) (a z)) ∧
      (∀ z ∈ half r false, InLine (m z) (b z)) ∧
      ∀ z ∈ punct r, b (z,0) = a (z,0) * dia (argUnit z ^ n) := by
  have sub (b) : half r b ⊆ closedBall 0 r \ {0} := fun _ h => ⟨h.1.1,h.2⟩
  obtain ⟨a,ha,ea⟩ := half_lift hr true (hm.mono (sub _)) (fun _ h => hp _ (sub _ h))
  obtain ⟨b,hb,eb⟩ := half_lift hr false (hm.mono (sub _)) (fun _ h => hp _ (sub _ h))
  let d := fun z : ℂ => (a (z,0))⁻¹ * b (z,0)
  have hd (z) (hz : z ∈ punct r) : d z ∈ diagonalTorus 2 :=
    inLine_unique (hp _ (sub true (equator_mem hz _))) (ea _ (equator_mem hz _))
      (eb _ (equator_mem hz _))
  have hc : ContinuousOn (fun z : ℂ => (z,(0:ℝ))) (punct r) :=
    (continuous_id.prodMk continuous_const).continuousOn
  have hd' : ContinuousOn d (punct r) :=
    (ha.comp hc (fun z hz => equator_mem hz true)).inv.mul (hb.comp hc (fun z hz => equator_mem hz false))
  let u := fun z => argUnit ((d z).val 0 0)
  have hu : ContinuousOn u (punct r) := argUnit_cont.comp
    ((show Continuous (fun x : G => x.val 0 0) from continuous_subtype_val.matrix_elem _ _).comp_continuousOn hd')
    (fun z hz => diag_ne (hd z hz))
  obtain ⟨n,l,hl,el⟩ := disk_split hr hu
  obtain ⟨L,hL,eL⟩ := extend_log hl
  refine ⟨n,fun z => a z * dia (Circle.exp (L z)),b,?_,hb,
    fun z h => inLine_right (ea z h) _,eb,?_⟩
  · exact ha.mul (dia_cont.comp_continuousOn (Circle.exp.continuous.comp_continuousOn
      (hL.mono (fun _ h => h.2))))
  · intro z hz
    have he : dia (u z) = d z := dia_eq _ (hd z hz)
    dsimp only
    rw [eL z hz,← el z hz,mul_assoc,← dia_mul,div_mul_cancel,he]
    exact (mul_inv_cancel_left _ _).symm

/-- 两张闭半球截面在球心取同一代表元，去心赤道盘上的过渡函数为圆周方向的 n 次幂。 -/
structure DiskPair {X : Type*} [TopologicalSpace X] [MulAction G X] (p : X → S)
    (x : X) (i : H → S) (r : ℝ) (n : ℤ) where
  a : Bool → H → X
  cont : ∀ b, ContinuousOn (a b) (side r b)
  proj : ∀ b, ∀ z ∈ side r b, p (a b z) = i z
  at_zero : ∀ b, a b 0 = x
  edge : ∀ z ∈ punct r, a true (z,0) = dia (argUnit z ^ n) • a false (z,0)

variable {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [MulAction G X] [ContinuousSMul G X] {p : X → S} {i : H → S}
    {x : X} {r : ℝ} {n : ℤ}

theorem extend_hopf (x : X) (hx : stabilizer G x = diagonalTorus 2) :
    ∃ F : X → H, Continuous F ∧ ∀ g : G, F (g • x) = hopf g := by
  let A := Set.range (fun g : G => g • x)
  have hA : IsCompact A := isCompact_range (continuous_id.smul continuous_const)
  let q : G → A := Set.rangeFactorization (fun g : G => g • x)
  have hq : IsQuotientMap q := .of_surjective_continuous Set.rangeFactorization_surjective
    ((continuous_id.smul continuous_const).subtype_mk _)
  let b : A → H := hopf ∘ Function.surjInv hq.surjective
  have hb (g : G) : b (q g) = hopf g := by
    let t := Function.surjInv hq.surjective (q g)
    have ht : t • x = g • x := congrArg Subtype.val (Function.surjInv_eq hq.surjective (q g))
    have h : g⁻¹ * t ∈ diagonalTorus 2 := by
      rw [← hx,mem_stabilizer_iff,mul_smul,ht,inv_smul_smul]
    change hopf t = hopf g
    simpa only [mul_inv_cancel_left] using hopf_right g _ h
  have hbc : Continuous b := hq.continuous_iff.mpr
    (by rw [show b ∘ q = hopf from funext hb]; exact hopf_cont)
  obtain ⟨f,hf⟩ := (⟨b,hbc⟩ : C(A,H)).exists_restrict_eq hA.isClosed
  exact ⟨f,f.continuous,fun g => (DFunLike.congr_fun hf (q g)).trans (hb g)⟩

theorem near_fibre {Y Z : Type*} [TopologicalSpace Y] [CompactSpace Y]
    [TopologicalSpace Z] [T2Space Z] {q : Y → Z} (hq : Continuous q)
    {A : Set Y} (ha : IsClosed A) {z : Z} {U : Set Y} (ho : IsOpen U)
    (h : ∀ y ∈ A, q y = z → y ∈ U) :
    ∀ᶠ w in 𝓝 z, ∀ y ∈ A, q y = w → y ∈ U := by
  have hh : z ∉ q '' (A ∩ Uᶜ) := by
    rintro ⟨y,⟨hy,hy'⟩,e⟩; exact hy' (h y hy e)
  filter_upwards [(hq.isClosedMap _ (ha.inter ho.isClosed_compl)).isOpen_compl.mem_nhds hh] with w hw
  exact fun y hy e => by_contra (fun hn => hw ⟨y,⟨hy,hn⟩,e⟩)

omit [T2Space X] in
theorem half_section (P : Projection p) (hx : stabilizer G x = diagonalTorus 2)
    (hi : Continuous i) (hi0 : i 0 = p x) {F : X → H}
    (hF : Continuous F) (eF : ∀ g : G, F (g • x) = hopf g)
    {b : Bool} {s : H → X} (hs : ContinuousOn s (half r b))
    (ps : ∀ z, p (s z) = i z)
    {a : H → G} (hc : ContinuousOn a (half r b))
    (ha : ∀ z ∈ half r b, InLine (F (s z)) (a z)) :
    ∃ u : H → X, ContinuousOn u (side r b) ∧ (∀ z, p (u z) = i z) ∧ u 0 = x ∧
      ∀ z, z ≠ 0 → u z = (a z)⁻¹ • s z := by
  classical
  let u (z : H) := if z = 0 then x else (a z)⁻¹ • s z
  refine ⟨u,?_,?_,by simp [u],fun z h => if_neg h⟩
  · intro z hz
    by_cases h : z = 0
    · subst z
      apply tendsto_def.mpr
      intro U hU
      simp only [u,if_true] at hU
      obtain ⟨V,hV,ho,hxV⟩ := mem_nhds_iff.mp hU
      let A := {w : X × G | InLine (F w.1) w.2}
      have hA : IsClosed A := inLine_closed.preimage
        ((hF.comp continuous_fst).prodMk continuous_snd)
      have e : ∀ w ∈ A, p w.1 = i 0 → w.2⁻¹ • w.1 ∈ V := by
        rintro ⟨y,g⟩ hy h
        obtain ⟨t,rfl⟩ := (P.fibre x y).mp (hi0.symm.trans h.symm)
        change InLine (F (t • x)) g at hy
        rw [eF] at hy
        have ht := inLine_unique (show 0 < lengthH (hopf t) by rw [lengthH_hopf]; norm_num)
          hy (inLine_hopf t)
        rw [← hx,mem_stabilizer_iff,mul_smul] at ht
        change g⁻¹ • t • x ∈ V
        rwa [ht]
      have hall := near_fibre (P.cont.comp (continuous_fst (Y := G))) hA
        (ho.preimage (continuous_snd.inv.smul continuous_fst)) e
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (hi.continuousAt.eventually hall)]
        with w hw hw'
      change u w ∈ U
      by_cases h : w = 0
      · simpa [u,h] using hV hxV
      rw [show u w = _ from if_neg h]
      exact hV (hw' (s w,a w) (ha w ⟨hw,h⟩) (ps w))
    · have hu : ContinuousOn u (half r b) :=
        (hc.inv.smul hs).congr (fun w hw => if_neg (show w ≠ 0 from hw.2))
      exact (hu z ⟨hz,h⟩).mono_of_mem_nhdsWithin
        (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
          (isClosed_singleton.isOpen_compl.mem_nhds h)))
  · intro z
    by_cases h : z = 0
    · simp [h,u,hi0]
    · simp [u,h,P.inv,ps]

omit [T2Space X] in
theorem make_pair (P : Projection p) (hx : stabilizer G x = diagonalTorus 2)
    (hi : Continuous i) (hi0 : i 0 = p x) (hr : 0 < r)
    {s : H → X} (hs : ContinuousOn s (closedBall 0 r \ {0})) (ps : ∀ z, p (s z) = i z)
    {F : X → H} (hF : Continuous F) (eF : ∀ g : G, F (g • x) = hopf g)
    (hl : ∀ z ∈ closedBall 0 r \ {0}, 0 < lengthH (F (s z))) :
    ∃ n, Nonempty (DiskPair p x i r n) := by
  obtain ⟨n,a,b,ha,hb,ea,eb,he⟩ := pair_lift hr (hF.comp_continuousOn hs) hl
  obtain ⟨u,hu,pu,u0,eu⟩ := half_section P hx hi hi0 hF eF
    (hs.mono (fun _ h => ⟨h.1.1,h.2⟩)) ps ha ea
  obtain ⟨v,hv,pv,v0,ev⟩ := half_section P hx hi hi0 hF eF
    (hs.mono (fun _ h => ⟨h.1.1,h.2⟩)) ps hb eb
  refine ⟨n,⟨⟨(fun d => if d = true then u else v),?_,?_,?_,?_⟩⟩⟩
  · rintro (_|_) <;> [exact hv;exact hu]
  · rintro (_|_) z _ <;> [exact pv z;exact pu z]
  · rintro (_|_) <;> [exact v0;exact u0]
  · intro z hz
    have h : (z,(0:ℝ)) ≠ 0 := fun e => hz.2 (congrArg Prod.fst e)
    change u (z,0) = _ • v (z,0)
    rw [eu _ h,ev _ h,he z hz,mul_inv_rev,mul_smul,smul_inv_smul]

omit [CompactSpace X] in
theorem DiskPair.near (d : DiskPair p x i r n) (P : Projection p)
    (hx : stabilizer G x = diagonalTorus 2) (hin : Function.Injective i) (hi0 : i 0 = p x)
    (b : Bool) :
    ∀ᶠ y in 𝓝 x, ∀ z ∈ side r b, ∀ g : G, g • d.a b z = y → g.val 0 0 ≠ 0 := by
  have : CompactSpace (side r b) := isCompact_iff_compactSpace.mp (side_compact _ _)
  let q (w : G × side r b) := w.1 • d.a b w.2
  have hq : Continuous q := continuous_fst.smul ((d.cont b).domRestrict.comp continuous_snd)
  have ho : IsOpen {w : G × side r b | w.1.val 0 0 ≠ 0} :=
    isOpen_ne_fun ((continuous_subtype_val.comp continuous_fst).matrix_elem _ _) continuous_const
  have hh : ∀ w ∈ (univ : Set (G × side r b)), q w = x → w.1.val 0 0 ≠ 0 := by
    rintro ⟨g,z⟩ _ (e : g • d.a b z = x)
    have h := congrArg p e
    rw [P.inv,d.proj b _ z.prop,← hi0] at h
    rw [hin h,d.at_zero] at e
    exact diag_ne (g := g) (by rw [← hx,mem_stabilizer_iff]; exact e)
  filter_upwards [near_fibre hq isClosed_univ ho hh] with y hy
  exact fun z hz g e => hy (g,⟨z,hz⟩) trivial e

omit [CompactSpace X] in
theorem DiskPair.degree (d : DiskPair p x i r n) (P : Projection p)
    (hx : stabilizer G x = diagonalTorus 2) (hi : IsOpenEmbedding i) (hi0 : i 0 = p x)
    (hr : 0 < r) (hc : SmallCones x)
    {c : X → G} {U : Set S} (hg : Gauge p U c)
    (hu : ∀ z ∈ closedBall 0 r \ {0}, i z ∈ U) : n = 1 ∨ n = -1 := by
  have hn := d.near P hx hi.injective hi0 true
  have hs := d.near P hx hi.injective hi0 false
  have hw : i '' closedBall 0 r ∈ 𝓝 (p x) := by
    rw [← hi0]
    exact hi.isOpenMap.image_mem_nhds (closedBall_mem_nhds _ hr)
  obtain ⟨y,γ,hγ,hv,e0,e1⟩ := hc _ (inter_mem (P.cont.continuousAt.preimage_mem_nhds hw)
    (inter_mem hn hs))
  have ex (w) : ∃ z ∈ closedBall 0 r, i z = p (γ w) := (hv w).1.1
  choose l hl el using ex
  have hcl : Continuous l := hi.isInducing.continuous_iff.mpr
    ((P.cont.comp hγ).congr (fun w => (el w).symm))
  have hne (w) : l w ≠ 0 := by
    intro h
    have e := (el w).symm
    rw [h,hi0] at e
    obtain ⟨g,he⟩ := (P.fibre _ _).mp e.symm
    exact (hv w).2 (mem_orbit_iff.mpr ⟨g,he⟩)
  have e₀ (z) : l (0,z) = l (0,1) := hi.injective (by rw [el,e0 z,el])
  have e₁ (z) : l (1,z) = l (1,1) := hi.injective (by rw [el,el,e1 z,e1 1,P.inv,P.inv])
  have hpu (w) : i (l w) ∈ U := hu _ ⟨hl w,hne w⟩
  have huv (w) : p (γ w) ∈ U := (el w) ▸ hpu w
  let A b := {w | l w ∈ side r b}
  let k b w := c (γ w) * (c (d.a b (l w)))⁻¹
  have hk (b) : ContinuousOn (k b) (A b) := by
    exact (hg.cont.comp hγ.continuousOn (fun w _ => huv w)).mul
      (hg.cont.comp ((d.cont b).comp hcl.continuousOn (fun _ h => h))
        (fun w h => by rw [mem_preimage,Function.comp_apply,d.proj b _ h]; exact hpu _)).inv
  have hek (b) (w) (h : w ∈ A b) : k b w • d.a b (l w) = γ w := by
    have e := (d.proj b _ h).trans (el w)
    obtain ⟨g,he⟩ := (P.fibre _ _).mp e
    have he' := hg.equiv _ (show p (d.a b (l w)) ∈ U by rw [e]; exact huv _) g
    rw [he] at he'
    simp [k,he',he]
  have hz (b) (w) (h : w ∈ A b) : (k b w).val 0 0 ≠ 0 := by
    cases b
    · exact (hv w).1.2.2 _ h _ (hek _ w h)
    · exact (hv w).1.2.1 _ h _ (hek _ w h)
  let a := fun b w => argUnit ((k b w).val 0 0)
  have ha (b) : ContinuousOn (a b) (A b) :=
    argUnit_cont.comp ((show Continuous fun g : G => g.val 0 0 from
      continuous_subtype_val.matrix_elem 0 0).comp_continuousOn (hk b)) (hz b)
  have edge (w) (h : (l w).2 = 0) :
      a false w = a true w * argUnit (l w).1 ^ n := by
    have he : ((l w).1,(0:ℝ)) = l w := Prod.ext rfl h.symm
    have hm : (l w).1 ∈ punct r := by
      refine ⟨(norm_fst_le _).trans (mem_closedBall_zero_iff.mp (hl w)),?_⟩
      exact fun e => hne w (Prod.ext e h)
    have et := d.edge _ hm
    rw [he] at et
    have hj : w ∈ A true := ⟨hl w,h.ge⟩
    have hj' : w ∈ A false := ⟨hl w,h.le⟩
    have heq : k false w = k true w * dia (argUnit (l w).1 ^ n) := by
      dsimp [k]
      rw [et,hg.equiv _ (by rw [d.proj false _ hj']; exact hpu _),mul_inv_rev,
        ← mul_assoc,mul_assoc _ (dia _)⁻¹,inv_mul_cancel,mul_one]
    dsimp [a]
    rw [heq,right_col,argUnit_mul _ (hz _ w hj)]
  have a0 (b) (z) : a b (0,z) = a b (0,1) := by dsimp [a,k]; rw [e0 z,e₀ z]
  have a1 (b) (h : (1,1) ∈ A b) : ∃ t, ∀ z, a b (1,z) = z * t := by
    let g := c y * (c (d.a b (l (1,1))))⁻¹
    have hy : p y ∈ U := by have h' := huv (1,1); rwa [e1,P.inv] at h'
    have eq (z) : k b (1,z) = dia z * g := by
      dsimp [k,g]
      rw [e1 z,e₁ z,hg.equiv _ hy,mul_assoc]
    have hne' := hz b (1,1) h
    rw [eq,left_entry,Circle.coe_one,one_mul] at hne'
    refine ⟨argUnit (g.val 0 0),fun z => ?_⟩
    dsimp [a]
    rw [eq,left_entry,mul_comm,argUnit_mul _ hne',mul_comm]
  have ht := (ha true).mono (show {w | north (l w)} ⊆ A true from fun w h => ⟨hl w,h⟩)
  have hf := (ha false).mono (show {w | south (l w)} ⊆ A false from fun w h => ⟨hl w,h⟩)
  rcases le_total 0 (l (1,1)).2 with h|h
  · obtain ⟨t,ht'⟩ := a1 true ⟨hl _,h⟩
    exact degree_of_cone n l hcl hne _ e₀ _ _ ht hf edge _ _ t (a0 true) (a0 false)
      (.inl fun z => ⟨by rw [e₁ z]; exact h,ht' z⟩)
  · obtain ⟨t,ht'⟩ := a1 false ⟨hl _,h⟩
    exact degree_of_cone n l hcl hne _ e₀ _ _ ht hf edge _ _ t (a0 true) (a0 false)
      (.inr fun z => ⟨by rw [e₁ z]; exact h,ht' z⟩)

def turn : G :=
  ⟨!![0,-1;1,0],by
    rw [Matrix.mem_specialUnitaryGroup_iff,Matrix.mem_unitaryGroup_iff]
    constructor
    · ext a b
      fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply,Fin.sum_univ_two]
    · simp [Matrix.det_fin_two]⟩

theorem turn_dia (z : Circle) : turn * dia z = dia z⁻¹ * turn := by
  apply col_inj
  ext a
  change (turn.val * (dia z).val) a 0 = ((dia z⁻¹).val * turn.val) a 0
  fin_cases a <;> simp [Matrix.mul_apply,Fin.sum_univ_two,dia,turn,-Circle.coe_inv,Circle.coe_inv_eq_conj]

omit [TopologicalSpace X] [T2Space X] [CompactSpace X] [ContinuousSMul G X] in
theorem turn_stab (hx : stabilizer G x = diagonalTorus 2) :
    stabilizer G (turn • x) = diagonalTorus 2 := by
  rw [stabilizer_smul_eq_stabilizer_map_conj,hx]
  ext g
  constructor
  · rintro ⟨t,ht,rfl⟩
    change turn * t * turn⁻¹ ∈ _
    rw [← dia_eq t ht,turn_dia,mul_inv_cancel_right]
    exact dia_mem _
  · intro hg
    let z := argUnit (g.val 0 0)
    refine ⟨dia z⁻¹,dia_mem _,?_⟩
    change turn * dia z⁻¹ * turn⁻¹ = g
    rw [turn_dia,inv_inv,mul_inv_cancel_right]
    exact dia_eq g hg

def DiskPair.flip (d : DiskPair p x i r (-1)) (P : Projection p) :
    DiskPair p (turn • x) i r 1 where
  a b z := turn • d.a b z
  cont b := continuousOn_const.smul (d.cont b)
  proj b z hz := (P.inv _ _).trans (d.proj b z hz)
  at_zero b := by rw [d.at_zero]
  edge z hz := by rw [d.edge z hz,zpow_neg_one,zpow_one,← mul_smul,turn_dia,inv_inv,mul_smul]

theorem canonical (P : Projection p) (hx : stabilizer G x = diagonalTorus 2)
    (hc : SmallCones x) (hi : IsOpenEmbedding i) (hi0 : i 0 = p x)
    {U : Set S} (ho : IsOpen U) (hu : ∀ y, p y ∈ U → stabilizer G y = ⊥)
    (hbase : ∀ᶠ z in 𝓝 (0 : H), z ≠ 0 → i z ∈ U) :
    ∃ R > 0, ∀ r > 0, r ≤ R →
      (∀ z ∈ closedBall 0 r \ {0}, i z ∈ U) ∧
      ∃ x', stabilizer G x' = diagonalTorus 2 ∧ Nonempty (DiskPair p x' i r 1) := by
  obtain ⟨F,hF,eF⟩ := extend_hopf x hx
  obtain ⟨c,hg⟩ := gauge_open P ho hu
  obtain ⟨s,hs,ps,-⟩ := hg.section_exists P
  have hn : ∀ᶠ w in 𝓝 (i 0), ∀ y ∈ (univ : Set X), p y = w → 0 < lengthH (F y) := by
    apply near_fibre P.cont isClosed_univ (isOpen_lt continuous_const (lengthH_cont.comp hF))
    intro y _ hy
    obtain ⟨t,rfl⟩ := (P.fibre x y).mp (hi0.symm.trans hy.symm)
    change 0 < lengthH (F (t • x))
    rw [eF,lengthH_hopf]; norm_num
  obtain ⟨R,hR,h⟩ := nhds_basis_closedBall.mem_iff.mp
    (hbase.and (hi.continuous.continuousAt.eventually hn))
  refine ⟨R,hR,fun r hr hrR => ?_⟩
  have hr' := closedBall_subset_closedBall (x := (0 : H)) hrR
  have hw : ∀ z ∈ closedBall 0 r \ {0}, i z ∈ U :=
    fun z hz => (h (hr' hz.1)).1 hz.2
  refine ⟨hw,?_⟩
  obtain ⟨n,⟨d⟩⟩ := make_pair P hx hi.continuous hi0 hr
    (hs.comp hi.continuous.continuousOn hw) (fun _ => ps _) hF eF
    (fun z hz => (h (hr' hz.1)).2 _ trivial (ps _))
  rcases d.degree P hx hi hi0 hr hc hg hw with rfl|rfl
  · exact ⟨x,hx,⟨d⟩⟩
  · exact ⟨_,turn_stab hx,⟨d.flip P⟩⟩

theorem base_chart (w : S) : ∃ j : H → S, IsOpenEmbedding j ∧ j 0 = w := by
  let f : OnePoint H ≃ₜ S := onePointEquivSphereOfFinrankEq (by
    simp [Module.finrank_prod,Complex.finrank_real_complex])
  obtain ⟨a,ha⟩ := pole (f ↑(0:H))
  obtain ⟨b,hb⟩ := pole w
  let k := (f.trans a).trans b.symm
  refine ⟨k ∘ ((↑) : H → OnePoint H),
    k.isOpenEmbedding.comp OnePoint.isOpenEmbedding_coe,?_⟩
  change b.symm (a (f ↑(0:H))) = w
  rw [ha,← hb,b.symm_apply_apply]

/-- 分别将两边的过渡函数化为绕数 1 的标准形式，再逐个轨道拼合。 -/
theorem match_near {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [MulAction G Y] [ContinuousSMul G Y] {q : Y → S} {y : Y}
    (P : Projection p) (Q : Projection q)
    (hx : stabilizer G x = diagonalTorus 2) (hy : stabilizer G y = diagonalTorus 2)
    (cx : SmallCones x) (cy : SmallCones y)
    (w : S) (ex : p x = w) (ey : q y = w)
    (hp : ∀ u, p u ∉ range tip → stabilizer G u = ⊥)
    (hq : ∀ v, q v ∉ range tip → stabilizer G v = ⊥) :
    ∃ t ∈ 𝓝 w, ∃ f, MatchOn p q t f := by
  obtain ⟨j,hj,hj0⟩ := base_chart w
  have ho := (finite_range tip).isClosed.isOpen_compl
  have ha : ∀ᶠ z in 𝓝 (0 : H), z ≠ 0 → j z ∈ (range tip)ᶜ := by
    have h : j 0 ∉ range tip \ {w} := by simp [hj0]
    have hfin : (range tip \ {w}).Finite := (finite_range tip).sdiff
    filter_upwards [hj.continuous.continuousAt.preimage_mem_nhds
      (hfin.isClosed.isOpen_compl.mem_nhds h)] with z hz
    exact fun hne ht => hz ⟨ht,fun e => hne (hj.injective ((show j z = w from e).trans hj0.symm))⟩
  obtain ⟨R,hR,Hx⟩ := canonical P hx cx hj (hj0.trans ex.symm) ho hp ha
  obtain ⟨T,hT,Hy⟩ := canonical Q hy cy hj (hj0.trans ey.symm) ho hq ha
  let ρ := min R T
  have hρ : 0 < ρ := lt_min hR hT
  obtain ⟨hu,x',hx',⟨a⟩⟩ := Hx ρ hρ (min_le_left _ _)
  obtain ⟨_,y',hy',⟨b⟩⟩ := Hy ρ hρ (min_le_right _ _)
  have eq (c) (z) (hz : z ∈ side ρ c) :
      stabilizer G (a.a c z) = stabilizer G (b.a c z) := by
    by_cases h : z = 0
    · rw [h,a.at_zero,b.at_zero,hx',hy']
    have hv := hu z ⟨hz.1,h⟩
    rw [hp _ (by rw [a.proj c _ hz]; exact hv),hq _ (by rw [b.proj c _ hz]; exact hv)]
  refine ⟨j '' (side ρ true ∪ side ρ false),?_,?_⟩
  · rw [side_union,← hj0]
    exact hj.isOpenMap.image_mem_nhds (closedBall_mem_nhds _ hρ)
  refine join_sections P Q hj.continuous hj.injective (side_compact _ _) (side_compact _ _)
    (a.cont true) (b.cont true) (a.cont false) (b.cont false)
    (a.proj _) (b.proj _) (a.proj _) (b.proj _) (eq _) (eq _) ?_
  intro z hz
  by_cases h : z = 0
  · exact ⟨1,by rw [h,a.at_zero,a.at_zero,one_smul],by rw [h,b.at_zero,b.at_zero,one_smul]⟩
  have ht : z.2 = 0 := le_antisymm hz.2.2 hz.1.2
  have hu' : z.1 ∈ punct ρ :=
    ⟨(norm_fst_le _).trans (mem_closedBall_zero_iff.mp hz.1.1),fun e => h (Prod.ext e ht)⟩
  have e : (z.1,(0:ℝ)) = z := Prod.ext rfl ht.symm
  refine ⟨dia (argUnit z.1 ^ (1 : ℤ)),?_⟩
  simpa only [e] using And.intro (a.edge _ hu') (b.edge _ hu')

end LocalModels

section FlagCones
local instance : MulAction G Flag := blockAction
local instance : ContinuousSMul G Flag := blockContinuous
open Metric

def perm : SU 3 :=
  ⟨!![0,1,0;0,0,1;1,0,0],by
    rw [Matrix.mem_specialUnitaryGroup_iff,Matrix.mem_unitaryGroup_iff]
    constructor
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_three]
    · simp [Matrix.det_fin_three]⟩

def Axis (a : SU 3) : Prop :=
  ∀ g : SU 3, a⁻¹ * (g * a) ∈ diagonalTorus 3 ↔ g ∈ diagonalTorus 3

theorem diag_three (m : Mat 3) :
    m.IsDiag ↔ m 0 1 = 0 ∧ m 0 2 = 0 ∧ m 1 0 = 0 ∧ m 1 2 = 0 ∧ m 2 0 = 0 ∧ m 2 1 = 0 := by
  constructor
  · intro h
    exact ⟨h (by decide),h (by decide),h (by decide),h (by decide),h (by decide),h (by decide)⟩
  · rintro ⟨a,b,c,d,e,f⟩ i j h
    fin_cases i <;> fin_cases j <;> first | exact (h rfl).elim | assumption

theorem perm_axis : Axis perm := by
  intro g
  rw [diag_iff,diag_iff]
  change (perm.valᴴ * (g.val * perm.val)).IsDiag ↔ g.val.IsDiag
  simp [diag_three,perm,Matrix.mul_apply,Fin.sum_univ_three]
  tauto

theorem find_axis (i : Fin 3) : ∃ a, Axis a ∧ piFlag (a : Flag) = tip i := by
  have h : Axis (perm * perm) := by
    intro g
    rw [mul_inv_rev,← mul_assoc g, mul_assoc,← mul_assoc perm⁻¹ (g * perm),perm_axis _,perm_axis _]
  fin_cases i
  · refine ⟨perm,perm_axis,(piFlag_mk _).trans (pos_of_axis ?_)⟩
    intro j hj; fin_cases j <;> first | exact (hj rfl).elim | rfl
  · refine ⟨perm * perm,h,(piFlag_mk _).trans (pos_of_axis ?_)⟩
    intro j hj
    change (perm.val * perm.val) 2 j = 0
    fin_cases j <;> first | exact (hj rfl).elim | simp [perm,Matrix.mul_apply,Fin.sum_univ_three]
  · refine ⟨1,by intro g; simp,(piFlag_mk _).trans (pos_of_axis ?_)⟩
    intro j hj
    exact Matrix.one_apply_ne hj.symm

theorem inc_diag (g : G) : inc g ∈ diagonalTorus 3 ↔ g ∈ diagonalTorus 2 := by
  rw [diag_iff]
  constructor
  · intro h
    exact (entry_zero g).mp (h (show (1:Fin 3) ≠ 0 by decide))
  · intro h
    have e := (diag_iff _).mp h
    have h01 := e (show (0 : Fin 2) ≠ 1 by decide)
    have h10 := e (show (1 : Fin 2) ≠ 0 by decide)
    change (block g.val).IsDiag
    simp [diag_three,block,h01,h10]

theorem axis_stab {a} (ha : Axis a) :
    stabilizer G (a : Flag) = diagonalTorus 2 := by
  ext g
  rw [mem_stabilizer_iff,eq_comm]
  change (a : Flag) = ((inc g * a : SU 3) : Flag) ↔ _
  rw [QuotientGroup.eq,ha _,inc_diag]

theorem fill_dia : ∃ h : I × Circle → G, Continuous h ∧
    (∀ z, h (0,z) = h (0,1)) ∧ (∀ z, h (1,z) = dia z) := by
  let v (w : I × Circle) : V :=
    WithLp.toLp 2 ![((w.1.val : ℂ) * w.2),1 - (w.1.val : ℂ)]
  have hc : Continuous v := by
    apply (PiLp.continuous_toLp 2 _).comp
    apply continuous_pi
    intro i
    fin_cases i <;> simp <;> fun_prop
  have hn (w) : v w ≠ 0 := by
    intro h
    have h₁ : 1 - (w.1.val : ℂ) = 0 := congrArg (fun u : V => u 1) h
    have h₀ : (w.1.val : ℂ) * w.2 = 0 := congrArg (fun u : V => u 0) h
    rw [← sub_eq_zero.mp h₁,one_mul] at h₀
    exact w.2.coe_ne_zero h₀
  refine ⟨unitOf ∘ v,unitOf_cont.comp_continuous hc hn,?_,?_⟩
  · intro z; simp [v]
  · intro z
    have e : v (1,z) = col (dia z) := by
      ext i; fin_cases i <;> simp [v,col,dia,Matrix.col]
    exact (congrArg unitOf e).trans (unitOf_col _)

def cost (t : I) := Real.sqrt (1 - t.val^2)

theorem cost_sq (t : I) : cost t ^ 2 = 1 - t.val^2 :=
  Real.sq_sqrt (by nlinarith [t.prop.1,t.prop.2])

def rot (t : I) : SU 3 :=
  ⟨tilt (t.val : ℂ) (cost t),tilt_mem (by
    simp only [Complex.norm_real, Real.norm_eq_abs,sq_abs,cost_sq]; ring)⟩

theorem rot_cont : Continuous rot := by
  apply continuous_induced_rng.mpr
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j <;> simp [rot,tilt,cost] <;> fun_prop

theorem rot_zero : rot 0 = 1 := by
  apply Subtype.ext
  change (rot 0).val = (1 : Mat 3)
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rot,tilt,cost]

/-- 先在后两个坐标平面内作小旋转，再用左上角的 SU(2) 共轭，构造旗流形中的小圆盘。 -/
def approach (a : SU 3) (w : I × G) : Flag :=
  ((inc w.2 * (rot w.1 * inc w.2⁻¹) * a : SU 3) : Flag)

theorem approach_cont (a : SU 3) : Continuous (approach a) :=
  (QuotientGroup.isQuotientMap_mk _).continuous.comp
    (((inc_cont.comp continuous_snd).mul
      ((rot_cont.comp continuous_fst).mul (inc_cont.comp continuous_snd.inv))).mul continuous_const)

theorem approach_zero (a : SU 3) (g : G) : approach a (0,g) = (a : Flag) := by
  simp [approach,rot_zero]

theorem approach_out {a : SU 3} (ha : Axis a) (t : I) (ht : 0 < t.val) (g : G) :
    approach a (t,g) ∉ orbit G (a : Flag) := by
  intro h
  obtain ⟨k,hk⟩ := mem_orbit_iff.mp h
  change ((inc k * a : SU 3) : Flag) = ((inc g * (rot t * inc g⁻¹) * a : SU 3) : Flag) at hk
  have he := QuotientGroup.eq.mp hk
  rw [mul_inv_rev,mul_assoc,← mul_assoc (inc k)⁻¹,ha _,← map_inv] at he
  have hl := diag_norm he 2
  change ‖row (inc k⁻¹ * (inc g * (rot t * inc g⁻¹))) 2‖ = 1 at hl
  rw [row_action,row_action] at hl
  change ‖(tilt t.val (cost t) * block (g⁻¹).val) 2 2‖ = 1 at hl
  simp [Matrix.mul_apply,Fin.sum_univ_three,tilt,block,Complex.norm_real,Real.norm_eq_abs] at hl
  have e := congrArg (fun u : ℝ => u ^ 2) hl
  simp only [sq_abs,cost_sq] at e
  nlinarith

theorem approach_end {a : SU 3} (ha : Axis a) (t : I) (z : Circle) :
    approach a (t,dia z) = dia z • approach a (t,1) := by
  have h : inc (dia z)⁻¹ ∈ diagonalTorus 3 :=
    (inc_diag _).mpr ((diagonalTorus 2).inv_mem (dia_mem z))
  have he : (((inc (dia z)⁻¹ * a) : SU 3) : Flag) = (a : Flag) :=
    (QuotientGroup.eq.mpr ((ha _).mpr h)).symm
  have hf := congrArg (fun x : Flag => (inc (dia z) * rot t) • x) he
  change (((inc (dia z) * rot t) * (inc (dia z)⁻¹ * a) : SU 3) : Flag) =
    (((inc (dia z) * rot t) * a : SU 3) : Flag) at hf
  change ((inc (dia z) * (rot t * inc (dia z)⁻¹) * a : SU 3) : Flag) =
    ((inc (dia z) * (inc 1 * (rot t * inc (1 : G)⁻¹) * a) : SU 3) : Flag)
  simpa only [mul_assoc,map_one,inv_one,one_mul,mul_one] using hf

theorem flag_cones {a : SU 3} (ha : Axis a) : SmallCones (a : Flag) := by
  intro U hU
  obtain ⟨W,hW,ho,hw⟩ := mem_nhds_iff.mp hU
  have h : ∀ᶠ t in 𝓝 (0 : I), ∀ w ∈ (univ : Set (I × G)), w.1 = t → approach a w ∈ W := by
    apply near_fibre continuous_fst isClosed_univ (ho.preimage (approach_cont a))
    rintro ⟨t,g⟩ _ (e : t = 0)
    change approach a (t,g) ∈ W
    rwa [e,approach_zero]
  obtain ⟨ε,hε,hε'⟩ := Metric.mem_nhds_iff.mp h
  let t : I := ⟨min (ε/2) 1,le_min (by positivity) zero_le_one,min_le_right _ _⟩
  have ht : 0 < t.val := lt_min (by positivity) zero_lt_one
  have ht' : t ∈ ball 0 ε := by
    rw [mem_ball,Subtype.dist_eq]
    change dist t.val 0 < ε
    rw [dist_zero_right,Real.norm_eq_abs,abs_of_pos ht]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  obtain ⟨k,hk,ek,ek'⟩ := fill_dia
  refine ⟨approach a (t,1),fun w => approach a (t,k w),
    (approach_cont a).comp (continuous_const.prodMk hk),?_,?_,?_⟩
  · exact fun w => ⟨hW (hε' ht' (t,k w) trivial rfl),approach_out ha t ht _⟩
  · exact fun z => congrArg (fun g => approach a (t,g)) (ek z)
  · exact fun z => (congrArg (fun g => approach a (t,g)) (ek' z)).trans (approach_end ha t z)

open scoped Manifold ContDiff in
theorem reconstruct [T2Space M] [CompactSpace M]
    [IsManifold 𝓘(ℝ, Model) ∞ M] (hs : smoothAction M)
    (hq : Nonempty (OrbitSpace M ≃ₜ S)) (h3 : (singularPoints M).encard = 3)
    (hstab : ∀ x : M, stabilizer G x = ⊥ ∨
      ∃ g : G, stabilizer G x = (diagonalTorus 2).map (MulAut.conj g).toMonoidHom) :
    Nonempty (M ≃ₜ Flag) := by
  have : ContinuousSMul G M := action_continuous hs
  have : T2Space Flag := flag_t2 3
  have : CompactSpace (SU 3) := compact_SU 3
  have : CompactSpace Flag := by unfold Flag; infer_instance
  apply local_to_global hs hq h3
  intro e he i
  obtain ⟨a,ha,ea⟩ := find_axis i
  have hi : tip i ∈ e '' singularPoints M := he.symm ▸ mem_range_self i
  obtain ⟨q,⟨y,rfl,hn⟩,eq⟩ := hi
  obtain ⟨g,hg⟩ := (hstab y).resolve_left hn
  have hx : stabilizer G (g⁻¹ • y) = diagonalTorus 2 := by
    apply Subgroup.map_injective (f := (MulAut.conj g).toMonoidHom) (MulAut.conj g).injective
    rw [← stabilizer_smul_eq_stabilizer_map_conj,smul_inv_smul,hg]
  refine match_near (orbit_projection e) flag_projection hx (axis_stab ha)
    (smooth_cones hs _ hx) (flag_cones ha) (tip i) ?_ ea ?_ flag_free
  · rw [(orbit_projection e).inv]; exact eq
  · rw [← he]; exact orbit_free e

end FlagCones

end
end OrbitReconstruction

theorem OMA.solution : type_of% @OMA.S_mo_292150.main := by
  intro M _ _ _ _ _ _ _ _ hs hq h3 hstab
  exact OrbitReconstruction.reconstruct hs hq h3 hstab
