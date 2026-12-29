import OMAStatements.S_mo_495676
import Mathlib

/-!
先在所有耦合中最小化平均距离，再在这些极小点中最小化平均的 −r log r。
近似对偶给出任意两个二级极小点共同满足的两点交换不等式。沿运输方向平移
可证明分叉起点集为零测集，从而由边缘测度唯一确定方案，包括对角线上的公共质量。
最后用幂代价的一阶展开证明每个聚点均为上述二级极小点。
-/

open MeasureTheory Filter Topology Set OMA.S_mo_495676
open scoped BoundedContinuousFunction ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace OT495676

open CompactlySupported

section Duality
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [MeasurableSpace X] [BorelSpace X]

lemma intC (P : Measure X) [IsFiniteMeasure P] {f : X → ℝ} (hf : Continuous f) :
    Integrable f P :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

def mean (f : X → ℝ) (P : ProbabilityMeasure X) := ∫ x, f x ∂(P : Measure X)

lemma cm {f : X → ℝ} (hf : Continuous f) : Continuous (mean f) :=
  ProbabilityMeasure.continuous_integral_continuousMap (⟨f, hf⟩ : C(X, ℝ))

lemma represent (F : StrongDual ℝ C(X, ℝ)) (hp : ∀ f : C(X, ℝ), 0 ≤ f → 0 ≤ F f)
    (ho : 0 < F 1) :
    ∃ P : ProbabilityMeasure X, ∀ f : C(X, ℝ), mean f P = F f / F 1 := by
  let G : C_c(X, ℝ) →ₚ[ℝ] ℝ :=
    { toFun := fun f => F f.toContinuousMap / F 1
      map_add' := by
        intro f g
        change F (f.toContinuousMap + g.toContinuousMap) / F 1 = _
        rw [map_add, add_div]
      map_smul' := by
        intro r f
        change F (r • f.toContinuousMap) / F 1 = _
        rw [map_smul, smul_eq_mul, mul_div_assoc]
        rfl
      monotone' := by
        intro f g h
        have h' := hp (g.toContinuousMap - f.toContinuousMap) (sub_nonneg.mpr h)
        rw [map_sub] at h'
        exact div_le_div_of_nonneg_right (sub_nonneg.mp h') ho.le }
  let M := RealRMK.rieszMeasure G
  have repr (f : C(X, ℝ)) : (∫ x, f x ∂M) = F f / F 1 :=
    RealRMK.integral_rieszMeasure G ⟨f, HasCompactSupport.of_compactSpace _⟩
  have h1 := repr 1
  simp only [ContinuousMap.one_apply, integral_const, smul_eq_mul, mul_one,
    div_self ho.ne'] at h1
  have : IsProbabilityMeasure M := ⟨by
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top M univ) ENNReal.one_ne_top).mp
      (by simpa [Measure.real] using h1)⟩
  exact ⟨⟨M, inferInstance⟩, repr⟩

lemma ray_nonneg {a b : ℝ} (h : ∀ t : ℝ, 0 ≤ t → a < t * b) : 0 ≤ b := by
  by_contra! hb
  exact (h (a / b) (div_nonneg_of_nonpos (h 0 le_rfl |>.le.trans (by simp)) hb.le)).ne
    (div_mul_cancel₀ a hb.ne).symm

set_option maxHeartbeats 800000 in
/-- 在紧空间上用分离定理构造近似对偶势。子空间 D 中的函数表示积分为零的线性约束。 -/
lemma dual (D : Submodule ℝ C(X, ℝ)) (c : C(X, ℝ)) (b : ℝ)
    (h : ∀ P : ProbabilityMeasure X, (∀ a ∈ D, mean a P = 0) → b < mean c P) :
    ∃ a ∈ D, ∀ x, b + a x < c x := by
  let U : Set C(X, ℝ) := {g | ∃ a ∈ D, ∀ x, b + a x < g x}
  have op : IsOpen U := by
    apply isOpen_iff_mem_nhds.mpr
    rintro g ⟨a, ha, hg⟩
    have o := (ContinuousMap.isOpen_setOfPred_mapsTo (X := X) isCompact_univ
      (isOpen_Ioi (a := b))).preimage (continuous_id.sub (continuous_const (y := a)))
    apply mem_of_superset (o.mem_nhds (x := g) (fun x _ => show b < g x - a x by
      linarith [hg x]))
    intro k hk
    exact ⟨a, ha, fun x => by
      have : b < k x - a x := hk (mem_univ x)
      linarith⟩
  have cv : Convex ℝ U := by
    rintro g ⟨a, ha, hg⟩ k ⟨e, he, hk⟩ r s hr hs hrs
    refine ⟨r • a + s • e, D.add_mem (D.smul_mem r ha) (D.smul_mem s he), fun x => ?_⟩
    simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul]
    have eq : b = r * b + s * b := by rw [← add_mul, hrs, one_mul]
    rcases hr.eq_or_lt with h0 | h0
    · have := mul_lt_mul_of_pos_left (hk x) (show 0 < s by linarith)
      subst r
      linarith
    · linarith [mul_lt_mul_of_pos_left (hg x) h0, mul_le_mul_of_nonneg_left (hk x).le hs]
  by_contra hn
  obtain ⟨F, hF⟩ := geometric_hahn_banach_point_open cv op (show c ∉ U from hn)
  have aux (f : C(X, ℝ)) (hf : ∃ a ∈ D, a ≤ f) : 0 ≤ F f := by
    obtain ⟨a, ha, haf⟩ := hf
    apply ray_nonneg (a := F c - (b + 1) * F 1)
    intro t ht
    have hh := hF ((b+1) • 1 + t • f) ⟨t • a, D.smul_mem t ha, by
      intro x
      simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, ContinuousMap.one_apply,
        smul_eq_mul, mul_one]
      linarith [mul_le_mul_of_nonneg_left (show a x ≤ f x from haf x) ht]⟩
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hh
    linarith
  have pos (f : C(X, ℝ)) (hf : 0 ≤ f) := aux f ⟨0, D.zero_mem, hf⟩
  have bound (r : ℝ) (hr : b < r) : F c < r * F 1 := by
    simpa only [map_smul, smul_eq_mul] using
      hF (r • 1) ⟨0, D.zero_mem, fun x => by simpa using hr⟩
  have ho : 0 < F 1 := by
    obtain ⟨m, hm⟩ := isCompact_univ.bddBelow_image c.continuous.continuousOn
    have h0 := pos (c - m • 1) (sub_nonneg.mpr (fun x => by
      simpa using (show m ≤ c x from hm (mem_image_of_mem _ (mem_univ x)))))
    rw [map_sub, map_smul, smul_eq_mul] at h0
    refine lt_of_le_of_ne (pos 1 zero_le_one) fun he => ?_
    have hh := bound (b+1) (by linarith)
    rw [← he] at hh h0
    linarith
  obtain ⟨P, hp⟩ := represent F pos ho
  have hh := h P (by
    intro a ha
    have h1 := aux a ⟨a, ha, le_rfl⟩
    have h2 := aux (-a) ⟨-a, D.neg_mem ha, le_rfl⟩
    rw [map_neg] at h2
    rw [hp, le_antisymm (neg_nonneg.mp h2) h1, zero_div])
  rw [hp] at hh
  exact (bound _ hh).ne (div_mul_cancel₀ _ ho.ne').symm

def LexMin {Y : Type} (S : Set Y) (A B : Y → ℝ) (P : Y) : Prop :=
  P ∈ S ∧ (∀ Q ∈ S, A P ≤ A Q) ∧ ∀ Q ∈ S, A Q = A P → B P ≤ B Q

lemma penalty {Y : Type} [TopologicalSpace Y] {S : Set Y} {A B : Y → ℝ} {P : Y}
    (hc : IsCompact S) (ha : Continuous A) (hb : Continuous B) (hp : LexMin S A B P)
    {ε : ℝ} (he : 0 < ε) (n : ℕ) :
    ∃ k : ℝ, (n : ℝ) ≤ k ∧ ∀ Q ∈ S, k * A P + B P - ε < k * A Q + B Q := by
  let T := S ∩ {Q | B Q ≤ B P - ε}
  have ht : IsCompact T := hc.inter_right (isClosed_le hb continuous_const)
  obtain ⟨a, ha', hq⟩ := ht.exists_forall_le' ha.continuousOn
    (a := A P) (by
      rintro Q ⟨hs, hq⟩
      exact (hp.2.1 Q hs).lt_of_ne fun eq =>
        (show B Q ≤ B P - ε from hq).not_gt (by linarith [hp.2.2 Q hs eq.symm]))
  obtain ⟨b, hmin⟩ := hc.bddBelow_image hb.continuousOn
  let k := max (n : ℝ) ((B P - b) / (a - A P))
  have hk : (n : ℝ) ≤ k := le_max_left ..
  have hk0 := (Nat.cast_nonneg n (α := ℝ)).trans hk
  refine ⟨k, hk, fun Q hs => ?_⟩
  by_cases h : B Q ≤ B P - ε
  · have h1 := (div_le_iff₀ (sub_pos.mpr ha')).mp (show (B P - b) / (a - A P) ≤ k
      from le_max_right ..)
    have h2 : b ≤ B Q := hmin (mem_image_of_mem B hs)
    linarith [mul_le_mul_of_nonneg_left (hq Q ⟨hs,h⟩) hk0]
  · linarith [mul_le_mul_of_nonneg_left (hp.2.1 Q hs) hk0]

lemma mean_add {f g : X → ℝ} (P : ProbabilityMeasure X) (hf : Continuous f) (hg : Continuous g) :
    mean (fun x => f x + g x) P = mean f P + mean g P :=
  integral_add (intC _ hf) (intC _ hg)

lemma mean_sub {f g : X → ℝ} (P : ProbabilityMeasure X) (hf : Continuous f) (hg : Continuous g) :
    mean (fun x => f x - g x) P = mean f P - mean g P :=
  integral_sub (intC _ hf) (intC _ hg)

lemma mean_mul (P : ProbabilityMeasure X) (k : ℝ) (f : X → ℝ) :
    mean (fun x => k * f x) P = k * mean f P := integral_const_mul k f

@[simp] lemma mean_const (P : ProbabilityMeasure X) (b : ℝ) : mean (fun _ => b) P = b := by
  simp [mean]

lemma slack_ae {M : Measure X} [IsFiniteMeasure M] (e : ℕ → X → ℝ)
    (he : ∀ n, Continuous (e n)) (hp : ∀ n x, 0 ≤ e n x)
    (hl : Tendsto (fun n => ∫ x, e n x ∂M) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ x ∂M, Tendsto (fun n => e (φ n) x) atTop (𝓝 0) := by
  have hh : TendstoInMeasure M e atTop (0 : X → ℝ) := by
    apply tendstoInMeasure_of_tendsto_eLpNorm (p := 1) one_ne_zero
      (fun n => (he n).aestronglyMeasurable) aestronglyMeasurable_zero
    have heq (n : ℕ) : eLpNorm (e n - (0 : X → ℝ)) 1 M =
        ENNReal.ofReal (∫ x, e n x ∂M) := by
      rw [sub_zero, eLpNorm_one_eq_lintegral_enorm, ofReal_integral_eq_lintegral_ofReal
        (intC M (he n)) (ae_of_all _ (hp n))]
      exact lintegral_congr fun x => by rw [Real.enorm_eq_ofReal (hp n x)]
    simp only [heq]
    simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto _).comp hl
  exact hh.exists_seq_tendsto_ae

set_option maxHeartbeats 800000 in
/-- 对两个二级极小化方案同时取子列，使对偶不等式的余量几乎处处趋于零。 -/
lemma slacks (D : Submodule ℝ C(X, ℝ)) {S : Set (ProbabilityMeasure X)}
    (hs : ∀ P, P ∈ S ↔ ∀ a ∈ D, mean a P = 0) (hc : IsCompact S)
    {A B : X → ℝ} (ha : Continuous A) (hb : Continuous B)
    {P Q : ProbabilityMeasure X} (hp : LexMin S (mean A) (mean B) P)
    (hq : LexMin S (mean A) (mean B) Q) :
    ∃ (k b : ℕ → ℝ) (f : ℕ → C(X, ℝ)) (e : ℕ → X → ℝ),
      Tendsto k atTop atTop ∧ (∀ n, f n ∈ D) ∧ (∀ n x, 0 ≤ e n x) ∧
      (∀ n x, e n x = k n * A x + B x - (b n + f n x)) ∧
      ∀ᵐ x ∂((P : Measure X) + (Q : Measure X)), Tendsto (fun n => e n x) atTop (𝓝 0) := by
  let ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  choose k hk hk' using fun n => penalty hc (cm ha) (cm hb) hp (ε := ε n)
    (by unfold ε; positivity) n
  let b := fun n => k n * mean A P + mean B P - ε n
  let c (n : ℕ) : C(X, ℝ) := ⟨fun x => k n * A x + B x, (continuous_const.mul ha).add hb⟩
  have mc (n : ℕ) (R : ProbabilityMeasure X) :
      mean (c n) R = k n * mean A R + mean B R :=
    (mean_add R (continuous_const.mul ha) hb).trans (congrArg (· + mean B R) (mean_mul R (k n) A))
  choose f hf hf' using fun n => dual D (c n) (b n) (by
    intro R hR
    rw [mc]
    exact hk' n R ((hs R).mpr hR))
  let e := fun n x => c n x - (b n + f n x)
  have he (n : ℕ) : Continuous (e n) := (c n).continuous.sub (continuous_const.add (f n).continuous)
  have hpos (n : ℕ) (x : X) : 0 ≤ e n x := (sub_pos.mpr (hf' n x)).le
  have E (n : ℕ) (R : ProbabilityMeasure X) (hr : LexMin S (mean A) (mean B) R) :
      mean (e n) R = ε n := by
    have ea := le_antisymm (hr.2.1 P hp.1) (hp.2.1 R hr.1)
    have eb := le_antisymm (hr.2.2 P hp.1 ea.symm) (hp.2.2 R hr.1 ea)
    unfold e
    rw [mean_sub (g := fun x => b n + f n x) R (c n).continuous (continuous_const.add (f n).continuous), mc,
      mean_add (f := fun _ => b n) R continuous_const (f n).continuous, mean_const, (hs R).mp hr.1 _ (hf n), ea, eb]
    unfold b
    ring
  have hlim : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨φ, hφ, hev⟩ := slack_ae (M := (P : Measure X) + (Q : Measure X)) e he hpos (by
    have hsum := hlim.add hlim
    rw [zero_add] at hsum
    refine hsum.congr (fun n => ?_)
    rw [integral_add_measure (intC _ (he n)) (intC _ (he n))]
    exact congrArg₂ (· + ·) (E n P hp).symm (E n Q hq).symm)
  exact ⟨k ∘ φ, b ∘ φ, f ∘ φ, e ∘ φ,
    (tendsto_atTop_mono hk tendsto_natCast_atTop_atTop).comp hφ.tendsto_atTop,
    fun n => hf _, fun n => hpos _, fun _ _ => rfl, hev⟩

end Duality

set_option maxHeartbeats 800000 in
/-- 总长度不变时，若交换前的两个长度严格介于交换后的两个长度之间，则交换严格降低二级代价。 -/
lemma spread {a b c d : ℝ} (hd : 0 ≤ d) (hs : a+b = c+d) (ha : a < c) (hb : b < c) :
    Real.negMulLog c + Real.negMulLog d < Real.negMulLog a + Real.negMulLog b := by
  let r := (a-d)/(c-d)
  let s := (b-d)/(c-d)
  have hcd : 0 < c-d := by linarith
  have hr : 0 < r := div_pos (by linarith) hcd
  have ht : 0 < s := div_pos (by linarith) hcd
  have er : r*(c-d) = a-d := div_mul_cancel₀ _ hcd.ne'
  have es : s*(c-d) = b-d := div_mul_cancel₀ _ hcd.ne'
  have hrs : r+s=1 := by
    apply mul_right_cancel₀ hcd.ne'
    rw [add_mul, er, es]
    linarith
  have h1 := Real.strictConcaveOn_negMulLog.2 (show c ∈ Ici (0 : ℝ) by
    exact mem_Ici.mpr (by linarith)) (mem_Ici.mpr hd) (by linarith) hr ht hrs
  have h2 := Real.strictConcaveOn_negMulLog.2 (mem_Ici.mpr hd) (show c ∈ Ici (0 : ℝ) by
    exact mem_Ici.mpr (by linarith)) (by linarith) hr ht hrs
  simp only [smul_eq_mul] at h1 h2
  rw [show r*c + s*d = a by linarith [congrArg (· * d) hrs]] at h1
  rw [show r*d + s*c = b by linarith [congrArg (· * d) hrs]] at h2
  linarith [congrArg (· * Real.negMulLog c) hrs, congrArg (· * Real.negMulLog d) hrs]

lemma two_cost {a b c d : ℝ} {k e : ℕ → ℝ} (hd : 0 ≤ d) (hk : Tendsto k atTop atTop)
    (he : Tendsto e atTop (𝓝 0))
    (h : ∀ n, k n * (a+b-c-d) + (Real.negMulLog a + Real.negMulLog b -
      (Real.negMulLog c + Real.negMulLog d)) ≤ e n) :
    a+b ≤ c+d ∧ (a+b = c+d → a < c → b < c → False) := by
  constructor
  · by_contra! hl
    have ht := hk.atTop_mul_const (show 0 < a+b-c-d by linarith)
    obtain ⟨n, hn, hn'⟩ := ((ht.eventually (eventually_gt_atTop
      (1 - (Real.negMulLog a + Real.negMulLog b - (Real.negMulLog c + Real.negMulLog d))))).and
      (he.eventually (gt_mem_nhds zero_lt_one))).exists
    change 1 - _ < k n * (a+b-c-d) at hn
    linarith [h n]
  · intro hs ha hb
    have hl := le_of_tendsto_of_tendsto' (tendsto_const_nhds (x :=
      Real.negMulLog a + Real.negMulLog b - (Real.negMulLog c + Real.negMulLog d))) he
      (fun n => by simpa [show a+b-c-d = 0 by linarith] using h n)
    exact (spread hd hs ha hb).not_ge (sub_nonpos.mp hl)

variable {d : ℕ}
abbrev Pair (d : ℕ) := E d × E d

def OrderedPairs (G : Set (Pair d)) : Prop :=
  ∀ z ∈ G, ∀ w ∈ G,
    dist z.1 z.2 + dist w.1 w.2 ≤ dist z.1 w.2 + dist w.1 z.2 ∧
    (dist z.1 z.2 + dist w.1 w.2 = dist z.1 w.2 + dist w.1 z.2 →
      dist z.1 z.2 < dist z.1 w.2 → dist w.1 w.2 < dist z.1 w.2 → False)

section CompactPlans
variable {K : Set (E d)}
abbrev Plans (K : Set (E d)) := ProbabilityMeasure (K × K)
def inc (z : K × K) : Pair d := (z.1, z.2)
lemma cinc : Continuous (inc (K := K)) := by unfold inc; fun_prop

def out (P : Plans K) : ProbabilityMeasure (Pair d) := P.map cinc.measurable.aemeasurable
lemma cout : Continuous (out (K := K)) := ProbabilityMeasure.continuous_map cinc

def len (x : K × K) := dist (x.1 : E d) (x.2 : E d)
def ent (x : K × K) := Real.negMulLog (len x)
lemma clen : Continuous (len (K := K)) := by unfold len; fun_prop
lemma cent : Continuous (ent (K := K)) := Real.continuous_negMulLog.comp clen

variable (μ ν : ProbabilityMeasure (E d))
def feasible (K : Set (E d)) : Set (Plans K) :=
  {P | IsCoupling (d := d) μ ν (out P)}

def constraints (K : Set (E d)) [CompactSpace K] : Submodule ℝ C(K × K, ℝ) where
  carrier := {a | (∀ P ∈ feasible μ ν K, mean a P = 0) ∧
    ∀ x y u v : K, a (x,y) + a (u,v) = a (x,v) + a (u,y)}
  zero_mem' := by simp [mean]
  add_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    constructor
    · intro P hP
      exact (mean_add P a.continuous b.continuous).trans (by rw [ha P hP, hb P hP, zero_add])
    · intro x y u v
      simp only [ContinuousMap.add_apply]
      linarith [ha' x y u v, hb' x y u v]
  smul_mem' := by
    rintro r a ⟨ha, ha'⟩
    constructor
    · intro P hP
      exact (mean_mul P r a).trans (by rw [ha P hP, mul_zero])
    · intro x y u v
      simp only [ContinuousMap.smul_apply, smul_eq_mul, ← mul_add, ha']

variable [CompactSpace K]
lemma test_mean (P : Plans K) (g : Pair d → E d) (hg : Continuous g) (f : E d →ᵇ ℝ) :
    mean (fun x => f (g (inc x))) P = ∫ y, f y ∂(out P : Measure (Pair d)).map g := by
  rw [integral_map hg.measurable.aemeasurable f.continuous.aestronglyMeasurable]
  exact (integral_map cinc.measurable.aemeasurable
    (f.continuous.comp hg).aestronglyMeasurable).symm

set_option maxHeartbeats 800000 in
lemma feasible_iff (P : Plans K) :
    P ∈ feasible μ ν K ↔ ∀ a ∈ constraints μ ν K, mean a P = 0 := by
  refine ⟨fun h a ha => ha.1 _ h, fun h => ?_⟩
  have marg (g : Pair d → E d) (hg : Continuous g)
      (hr : ∀ x y u v : K, g (inc (x,y)) = g (inc (x,v)) ∧
        g (inc (u,v)) = g (inc (u,y)) ∨ g (inc (x,y)) = g (inc (u,y)) ∧
        g (inc (u,v)) = g (inc (x,v)))
      (m : ProbabilityMeasure (E d))
      (hm : ∀ R ∈ feasible μ ν K, (out R : Measure (Pair d)).map g = m) :
      (out P : Measure (Pair d)).map g = m := by
    apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro f
    let b := ∫ y, f y ∂(m : Measure (E d))
    let a : C(K × K, ℝ) := ⟨fun z => f (g (inc z)) - b,
      (f.continuous.comp (hg.comp cinc)).sub continuous_const⟩
    have eq (R : Plans K) :
        mean a R = (∫ y, f y ∂(out R : Measure (Pair d)).map g) - b :=
      (mean_sub R (f.continuous.comp (hg.comp cinc)) (continuous_const (y := b))).trans
        (congrArg₂ (· - ·) (test_mean R g hg f) (mean_const R b))
    apply sub_eq_zero.mp
    rw [← eq]
    apply h
    constructor
    · intro R hR
      rw [eq, hm R hR, sub_self]
    · intro x y u v
      simp only [a, ContinuousMap.coe_mk]
      rcases hr x y u v with ⟨h1,h2⟩ | ⟨h1,h2⟩
      · rw [h1,h2]
      · rw [h1,h2,add_comm]
  exact ⟨marg Prod.fst continuous_fst (fun _ _ _ _ => .inl ⟨rfl,rfl⟩) μ (fun _ h => h.1),
    marg Prod.snd continuous_snd (fun _ _ _ _ => .inr ⟨rfl,rfl⟩) ν (fun _ h => h.2)⟩

lemma compact_feasible : IsCompact (feasible μ ν K) := by
  have eq : feasible μ ν K = ⋂ a ∈ constraints μ ν K, {P | mean a P = 0} := by
    ext P
    simp only [feasible_iff, mem_iInter, mem_ofPred_eq]
  rw [eq]
  exact (isClosed_iInter fun a => isClosed_iInter fun _ =>
    isClosed_eq (cm a.continuous) continuous_const).isCompact

def Best (P : Plans K) := LexMin (feasible μ ν K) (mean len) (mean ent) P

set_option maxHeartbeats 800000 in
lemma ordered (hK : IsCompact K) {P Q : Plans K} (hp : Best μ ν P) (hq : Best μ ν Q) :
    ∃ G : Set (Pair d), MeasurableSet G ∧
      (∀ᵐ z ∂(out P : Measure (Pair d)), z ∈ G) ∧
      (∀ᵐ z ∂(out Q : Measure (Pair d)), z ∈ G) ∧ OrderedPairs G := by
  obtain ⟨k,b,f,e,hk,hf,he,heq,hae⟩ :=
    slacks (constraints μ ν K) (feasible_iff μ ν) (compact_feasible μ ν) clen cent hp hq
  let T := {x | Tendsto (fun n => e n x) atTop (𝓝 0)}
  obtain ⟨N,hN,hm,h0⟩ := exists_measurable_superset_of_null (ae_iff.mp hae)
  have ht : Nᶜ ⊆ T := fun x hx => by
    by_contra hn
    exact hx (hN hn)
  have hi : MeasurableEmbedding (inc (K := K)) :=
    (MeasurableEmbedding.subtype_coe hK.measurableSet).prodMap
      (MeasurableEmbedding.subtype_coe hK.measurableSet)
  have hfull : ∀ᵐ x ∂((P : Measure (K × K)) + (Q : Measure (K × K))), x ∈ Nᶜ :=
    ae_iff.mpr (by simpa using h0)
  obtain ⟨h1,h2⟩ := ae_add_measure_iff.mp hfull
  refine ⟨inc '' Nᶜ, hi.measurableSet_image.mpr hm.compl,
    hi.ae_map_iff.mpr (h1.mono fun x hx => mem_image_of_mem _ hx),
    hi.ae_map_iff.mpr (h2.mono fun x hx => mem_image_of_mem _ hx), ?_⟩
  rintro _ ⟨⟨x,y⟩,hxy,rfl⟩ _ ⟨⟨u,v⟩,huv,rfl⟩
  have ht1 : Tendsto (fun n => e n (x,y) + e n (u,v)) atTop (𝓝 0) := by
    simpa only [add_zero] using Tendsto.add (ht hxy) (ht huv)
  apply two_cost dist_nonneg hk ht1
  intro n
  have g1 := he n (x,v)
  have g2 := he n (u,y)
  rw [heq] at g1 g2
  rw [heq,heq]
  simp only [ent,len,inc] at g1 g2 ⊢
  linarith only [g1,g2,(hf n).2 x y u v]

end CompactPlans

section Geometry

variable {G : Set (Pair d)}

def stepVec (t : ℝ) (z : Pair d) : E d := (t / dist z.1 z.2) • (z.2 - z.1)
def shift (t : ℝ) (z : Pair d) := z.1 + stepVec t z

lemma step_spec {t : ℝ} {z : Pair d} (ht : 0 < t) (hz : 2*t < dist z.1 z.2) :
    ‖stepVec t z‖ = t ∧ dist (shift t z) z.2 = dist z.1 z.2 - t ∧
    dist (shift t z + stepVec t z) z.2 = dist z.1 z.2 - 2*t := by
  have hp : 0 < dist z.1 z.2 := by linarith
  have calcNorm (r : ℝ) (hr : r ≤ dist z.1 z.2) :
      dist (z.1 + (r / dist z.1 z.2) • (z.2-z.1)) z.2 = dist z.1 z.2 - r := by
    rw [dist_comm,dist_eq_norm,show z.2 - (z.1 + (r / dist z.1 z.2) • (z.2-z.1)) =
      (1 - r / dist z.1 z.2) • (z.2-z.1) by rw [sub_smul,one_smul]; abel,
      norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ((div_le_one hp).mpr hr)),
      ← dist_eq_norm,dist_comm z.2 z.1,sub_mul,one_mul,div_mul_cancel₀ _ hp.ne']
  refine ⟨?_,calcNorm t (by linarith),?_⟩
  · rw [stepVec,norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos ht hp),
      ← dist_eq_norm,dist_comm z.2 z.1,div_mul_cancel₀ _ hp.ne']
  · unfold shift stepVec
    rw [add_assoc, ← add_smul, ← add_div, ← two_mul]
    exact calcNorm _ hz.le

set_option maxHeartbeats 800000 in
/-- 将两段路程各截取至平移距离的两倍，再使用平行四边形恒等式。 -/
lemma step_bound (hg : OrderedPairs G) {z w : Pair d} (hz : z ∈ G) (hw : w ∈ G)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (h1 : 2*s < dist z.1 z.2)
    (h2 : 2*t < dist w.1 w.2) :
    ‖stepVec s z - stepVec t w‖ ^ 2 ≤
      ‖shift s z - shift t w‖ ^ 2 + (s-t)^2 := by
  let a := stepVec s z
  let b := stepVec t w
  let h := shift s z - shift t w
  obtain ⟨e1,_,e2⟩ := step_spec hs h1
  obtain ⟨e3,_,e4⟩ := step_spec ht h2
  have d1 : dist z.1 (shift t w + b) = ‖h - (a+b)‖ := by
    rw [dist_eq_norm]; congr 1; unfold h shift a b; abel
  have d2 : dist w.1 (shift s z + a) = ‖h + (a+b)‖ := by
    rw [dist_comm,dist_eq_norm]; congr 1; unfold h shift a b; abel
  have hle : 2 * (s+t) ≤ ‖h + (a+b)‖ + ‖h - (a+b)‖ := by
    have l := dist_triangle z.1 (shift t w + b) w.2
    have r := dist_triangle w.1 (shift s z + a) z.2
    rw [d1] at l
    rw [d2] at r
    change dist (shift s z + a) z.2 = _ at e2
    change dist (shift t w + b) w.2 = _ at e4
    linarith only [l,r,e2,e4,(hg z hz w hw).1]
  have sq := pow_le_pow_left₀ (show 0 ≤ 2*(s+t) by positivity) hle 2
  have p := parallelogram_law_with_norm ℝ a b
  change ‖a‖ = s at e1
  change ‖b‖ = t at e3
  rw [e1,e3] at p
  change ‖a-b‖ ^ 2 ≤ ‖h‖ ^ 2 + (s-t)^2
  linarith only [sq, p, parallelogram_law_with_norm ℝ h (a+b),
    sq_nonneg (‖h + (a+b)‖ - ‖h - (a+b)‖)]

lemma inv_bound (hg : OrderedPairs G) {z w : Pair d} (hz : z ∈ G) (hw : w ∈ G)
    {t : ℝ} (ht : 0 < t) (h1 : 2*t < dist z.1 z.2) (h2 : 2*t < dist w.1 w.2) :
    dist z.1 w.1 ≤ 2 * dist (shift t z) (shift t w) := by
  have h := step_bound hg hz hw ht ht h1 h2
  rw [sub_self,zero_pow (by decide : 2 ≠ 0),add_zero] at h
  have h' := le_of_sq_le_sq h (norm_nonneg _)
  have l := norm_sub_le (shift t z - shift t w) (stepVec t z - stepVec t w)
  rw [show shift t z - shift t w - (stepVec t z - stepVec t w) = z.1-w.1 by
    unfold shift; abel] at l
  rw [dist_eq_norm,dist_eq_norm]
  linarith only [l,h']

lemma straight (hg : OrderedPairs G) {z w : Pair d} (hz : z ∈ G) (hw : w ∈ G)
    (h : dist z.1 w.1 + dist w.1 z.2 = dist z.1 z.2) :
    dist z.1 w.2 = dist z.1 w.1 + dist w.1 w.2 :=
  le_antisymm (dist_triangle ..) (by linarith only [h,(hg z hz w hw).1])

lemma no_chain (hg : OrderedPairs G) {z w : Pair d} (hz : z ∈ G) (hw : w ∈ G)
    (ha : z.1 ≠ z.2) (hb : w.1 ≠ w.2) : z.2 ≠ w.1 := by
  intro e
  have h := hg z hz w hw
  have l := dist_triangle z.1 w.1 w.2
  rw [← e] at l
  rw [← e, dist_self,add_zero] at h
  rw [← e] at hb
  exact h.2 (le_antisymm h.1 l) (by linarith [dist_pos.mpr hb]) (by linarith [dist_pos.mpr ha])

lemma unique_cont {x u v w : E d} (h : x ≠ u) (he : dist u v = dist u w)
    (hv : dist x v = dist x u + dist u v) (hw : dist x w = dist x u + dist u w) :
    v = w := by
  have aux (y : E d) (hy : dist x y = dist x u + dist u y) :
      dist u y • (x-u) = dist x u • (u-y) := by
    simp only [dist_eq_norm] at hy ⊢
    exact norm_add_eq_iff_real.mp (by rw [sub_add_sub_cancel,hy])
  have hv' := aux v hv
  rw [he, aux w hw] at hv'
  have h' : u-v = u-w := smul_right_injective _ (dist_ne_zero.mpr h) hv'.symm
  calc
    v = u - (u-v) := by abel
    _ = w := by rw [h']; abel

lemma earlier (hg : OrderedPairs G) {z w : Pair d} (hz : z ∈ G) (hw : w ∈ G)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (h1 : 2*s < dist z.1 z.2)
    (h2 : 2*t < dist w.1 w.2) (hst : t < s) (he : shift s z = shift t w) :
    z.1 ≠ w.1 ∧ dist z.1 w.1 + dist w.1 z.2 = dist z.1 z.2 := by
  have hl := step_bound hg hz hw hs ht h1 h2
  rw [he,sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0),zero_add] at hl
  have l := le_of_sq_le_sq hl (sub_nonneg.mpr hst.le)
  have eq : stepVec s z - stepVec t w = w.1 - z.1 := by
    unfold shift at he
    exact sub_eq_sub_iff_add_eq_add.mpr (by simpa [add_comm] using he)
  rw [eq,← dist_eq_norm,dist_comm] at l
  have ha : dist w.1 (shift s z) = t := by
    rw [he,dist_comm,dist_eq_norm,shift,add_sub_cancel_left,(step_spec ht h2).1]
  have hb := dist_triangle w.1 (shift s z) z.2
  rw [ha,(step_spec hs h1).2.1] at hb
  have hd := dist_triangle z.1 w.1 z.2
  exact ⟨dist_pos.mp (by linarith), by linarith⟩

lemma null_image {ι : Type} (C : Set ι) (f g : ι → E d)
    (hl : ∀ x ∈ C, ∀ y ∈ C, dist (g x) (g y) ≤ 2 * dist (f x) (f y))
    (h0 : volume (f '' C) = 0) : volume (g '' C) = 0 := by
  have hi (x : E d) (hx : x ∈ f '' C) : ∃ y ∈ C, f y = x := hx
  by_cases hne : Nonempty ι
  · choose! r hr hr' using hi
    have lips : LipschitzOnWith 2 (g ∘ r) (f '' C) := by
      apply LipschitzOnWith.of_dist_le_mul
      intro x hx y hy
      simpa [hr' x hx,hr' y hy] using hl _ (hr x hx) _ (hr y hy)
    have sub : g '' C ⊆ (g ∘ r) '' (f '' C) := by
      rintro _ ⟨x,hx,rfl⟩
      have h := mem_image_of_mem f hx
      refine ⟨f x,h,dist_le_zero.mp ?_⟩
      exact (hl _ (hr _ h) _ hx).trans (by rw [hr' _ h,dist_self,mul_zero])
    let H : Measure (E d) := μH[(Module.finrank ℝ (E d) : ℝ)]
    have hH : H (f '' C) = 0 := Measure.absolutelyContinuous_isAddHaarMeasure H volume h0
    apply Measure.absolutelyContinuous_isAddHaarMeasure volume H
    apply le_zero_iff.mp
    refine (measure_mono sub).trans ?_
    have h := lips.hausdorffMeasure_image_le (d := (Module.finrank ℝ (E d) : ℝ)) (by positivity)
    unfold H at hH ⊢
    rwa [hH,mul_zero] at h
  · have : C = ∅ := eq_empty_of_forall_notMem fun x _ => hne ⟨x⟩
    simp [this]

abbrev trip (z : Pair d) := dist z.1 z.2

lemma no_collision (hg : OrderedPairs G) {z w v : Pair d} (hz : z ∈ G)
    (hw : w ∈ G) (hv : v ∈ G) (hsame : v.1 = w.1) (hne : v.2 ≠ w.2)
    (hc : trip z ≤ trip v ∨ trip w = trip v)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (h1 : 2*s < dist z.1 z.2)
    (h2 : 2*t < dist w.1 w.2) (hst : t < s) : shift s z ≠ shift t w := by
  intro he
  obtain ⟨hn,hd⟩ := earlier hg hz hw hs ht h1 h2 hst he
  have hd' : dist z.1 v.1 + dist v.1 z.2 = dist z.1 z.2 := by rwa [hsame]
  have eq := straight hg hz hv hd'
  unfold trip at hc
  rcases hc with hc | hc
  · have hpos := dist_pos.mpr (show z.1 ≠ v.1 by rwa [hsame])
    exact (hg z hz v hv).2 (by linarith) (by linarith) (by linarith)
  · rw [hsame] at eq hc
    exact hne (unique_cont hn hc.symm eq (straight hg hz hw hd))

set_option maxHeartbeats 800000 in
/-- 若分叉起点集有正体积，沿较短分支平移不同距离会产生不可数多个互不相交的正体积集。 -/
lemma branch_null (hg : OrderedPairs G) {C : Set (Pair d × Pair d)} (hc : IsCompact C)
    (hC : ∀ p ∈ C, p.1 ∈ G ∧ p.2 ∈ G ∧ p.2.1 = p.1.1 ∧ p.2.2 ≠ p.1.2 ∧ 0 < trip p.1)
    (hsep : ∀ p ∈ C, ∀ q ∈ C, trip p.1 ≤ trip q.2 ∨ trip q.1 = trip q.2) :
    volume ((fun p => p.1.1) '' C) = 0 := by
  have hcont : Continuous (fun p : Pair d × Pair d => trip p.1) :=
    continuous_fst.fst.dist continuous_fst.snd
  have hpos : ∀ p ∈ C, (0:ℝ) < trip p.1 := fun p hp => (hC p hp).2.2.2.2
  obtain ⟨a, ha, hmin⟩ := hc.exists_forall_le' hcont.continuousOn hpos
  let I := Ioo 0 (a/2)
  let F := fun t : I => fun p : Pair d × Pair d => shift t p.1
  have lt (t : I) (p) (hp : p ∈ C) : 2*(t : ℝ) < dist p.1.1 p.1.2 := by
    have := hmin p hp
    unfold trip at this
    linarith [t.property.2]
  have hm (t : I) : MeasurableSet (F t '' C) := by
    apply IsCompact.measurableSet
    apply hc.image_of_continuousOn
    unfold F shift stepVec
    refine continuousOn_fst.fst.add ((continuousOn_const.div
      hcont.continuousOn ?_).smul
      (continuousOn_fst.snd.sub continuousOn_fst.fst))
    exact fun p hp => (hC p hp).2.2.2.2.ne'
  have dis (s t : I) (hst : (t : ℝ) < s) : Disjoint (F s '' C) (F t '' C) := by
    rw [disjoint_left]
    rintro _ ⟨p,hp,rfl⟩ ⟨q,hq,h⟩
    obtain ⟨hw,hv,hsame,hne,_⟩ := hC q hq
    exact no_collision hg (hC p hp).1 hw hv hsame hne (hsep _ hp _ hq)
      s.property.1 t.property.1 (lt s _ hp) (lt t _ hq) hst h.symm
  have count := Measure.countable_meas_pos_of_disjoint_iUnion (μ := volume) hm
    (fun s t hst => (lt_or_gt_of_ne hst).elim (fun h => (dis t s h).symm) (dis s t))
  have ex : ∃ t : I, volume (F t '' C) = 0 := by
    by_contra! h
    have h0 := (count.image Subtype.val).measure_zero volume
    have sub : I ⊆ Subtype.val '' {i : I | 0 < volume (F i '' C)} :=
      fun t ht => ⟨⟨t,ht⟩,pos_iff_ne_zero.mpr (h _),rfl⟩
    exact (isOpen_Ioo.measure_pos (μ := volume) (nonempty_Ioo.mpr
      (show (0:ℝ) < a/2 by linarith))).ne' (measure_mono_null sub h0)
  obtain ⟨t,ht⟩ := ex
  exact null_image C (F t) _ (fun p hp q hq =>
    inv_bound hg (hC p hp).1 (hC q hq).1 t.property.1 (lt t p hp) (lt t q hq)) ht

def off (d : ℕ) : Set (Pair d) := {z | z.1 ≠ z.2}
lemma moff : MeasurableSet (off d) :=
  (isClosed_eq continuous_fst continuous_snd).measurableSet.compl

set_option maxHeartbeats 800000 in
lemma branches_le (hg : OrderedPairs G) {A B : Set (Pair d)}
    (ha : IsCompact A) (hb : IsCompact B) (hA : A ⊆ G ∩ off d) (hB : B ⊆ G ∩ off d)
    (hd : Disjoint A B) :
    volume {x | ∃ z ∈ A, ∃ w ∈ B, z.1 = x ∧ w.1 = x ∧ trip z ≤ trip w} = 0 := by
  let C := (A ×ˢ B) ∩ {p : Pair d × Pair d | p.2.1 = p.1.1}
  have hc : IsCompact C := (ha.prod hb).inter_right
    (isClosed_eq continuous_snd.fst continuous_fst.fst)
  have hC (p) (hp : p ∈ C) : p.1 ∈ G ∧ p.2 ∈ G ∧ p.2.1 = p.1.1 ∧
      p.2.2 ≠ p.1.2 ∧ 0 < trip p.1 := by
    obtain ⟨⟨h1,h2⟩,h3⟩ := hp
    exact ⟨(hA h1).1,(hB h2).1,h3,fun he =>
      disjoint_left.mp hd h1 (Prod.ext h3 he ▸ h2),dist_pos.mpr (hA h1).2⟩
  let proj := fun p : Pair d × Pair d => p.1.1
  let D := C ∩ {p | trip p.1 = trip p.2}
  let J := fun r : ℚ => C ∩ {p | trip p.1 ≤ (r : ℝ) ∧ (r : ℝ) ≤ trip p.2}
  have ct : Continuous (fun p : Pair d × Pair d => trip p.1) :=
    continuous_fst.fst.dist continuous_fst.snd
  have ct' : Continuous (fun p : Pair d × Pair d => trip p.2) :=
    continuous_snd.fst.dist continuous_snd.snd
  have hD : volume (proj '' D) = 0 :=
    branch_null hg (hc.inter_right (isClosed_eq ct ct')) (fun p hp => hC p hp.1) (fun _ _ _ hq => .inr hq.2)
  have hJ (r : ℚ) : volume (proj '' J r) = 0 :=
    branch_null hg (hc.inter_right ((isClosed_le ct (continuous_const (y := (r : ℝ)))).inter
      (isClosed_le (continuous_const (y := (r : ℝ))) ct'))) (fun p hp => hC p hp.1)
      (fun _ hp _ hq => .inl (hp.2.1.trans hq.2.2))
  refine measure_mono_null ?_ (measure_union_null hD (measure_iUnion_null hJ))
  rintro _ ⟨z,hz,w,hw,rfl,hwz,hle⟩
  have hp : (z,w) ∈ C := ⟨⟨hz,hw⟩,hwz⟩
  rcases hle.eq_or_lt with h | h
  · exact .inl ⟨(z,w),⟨hp,h⟩,rfl⟩
  · obtain ⟨r,h1,h2⟩ := exists_rat_btwn h
    exact .inr (mem_iUnion.mpr ⟨r,(z,w),⟨hp,h1.le,h2.le⟩,rfl⟩)

lemma branches (hg : OrderedPairs G) {A B : Set (Pair d)}
    (ha : IsCompact A) (hb : IsCompact B) (hA : A ⊆ G ∩ off d) (hB : B ⊆ G ∩ off d)
    (hd : Disjoint A B) : volume ((Prod.fst '' A) ∩ (Prod.fst '' B)) = 0 := by
  refine measure_mono_null ?_ (measure_union_null (branches_le hg ha hb hA hB hd)
    (branches_le hg hb ha hB hA hd.symm))
  rintro x ⟨⟨z,hz,ez⟩,⟨w,hw,ew⟩⟩
  exact (le_total (trip z) (trip w)).imp
    (fun h => ⟨z,hz,w,hw,ez,ew,h⟩) (fun h => ⟨w,hw,z,hz,ew,ez,h⟩)

set_option maxHeartbeats 800000 in
/-- 对非对角紧集 A，其起点集 S 不能接收非零运输。排除分叉后，A 的质量恰为两边在 S 上的质量差。 -/
lemma mass_off {μ ν : Measure (E d)} {M : Measure (Pair d)} [IsFiniteMeasure M]
    (hm : IsCoupling μ ν M) (hμ : μ ≪ volume) (hg : OrderedPairs G)
    (hG : MeasurableSet G) (hfull : ∀ᵐ z ∂M, z ∈ G)
    {A : Set (Pair d)} (ha : IsCompact A) (hA : A ⊆ G ∩ off d) :
    M A = μ (Prod.fst '' A) - ν (Prod.fst '' A) := by
  let S := Prod.fst '' A
  have hs : MeasurableSet S := (ha.image continuous_fst).measurableSet
  let U : Set (Pair d) := Prod.fst ⁻¹' S
  let V : Set (Pair d) := Prod.snd ⁻¹' S
  have hu : MeasurableSet U := measurable_fst hs
  have hv : MeasurableSet V := measurable_snd hs
  have hdiag (z : Pair d) (hz : z ∈ G) (h : z ∈ V) : z.1 = z.2 := by
    obtain ⟨w,hw,he⟩ := (show z.2 ∈ S from h)
    exact Classical.byContradiction fun hne => no_chain hg hz (hA hw).1 hne (hA hw).2 he.symm
  have eq : M (U ∪ V) = M U := by
    apply measure_congr
    filter_upwards [hfull] with z hz
    exact propext ⟨fun h => h.elim id (fun h' =>
      show z.1 ∈ S by rw [hdiag z hz h']; exact h'), Or.inl⟩
  have hsub : A ⊆ U \ V := by
    intro z hz
    exact ⟨mem_image_of_mem _ hz,fun h => (hA hz).2 (hdiag z (hA hz).1 h)⟩
  have hn : M (((U \ V) \ A) ∩ G) = 0 := by
    by_contra! hn
    obtain ⟨B,hb,hc,hbpos⟩ := (((hu.diff hv).diff ha.measurableSet).inter hG).exists_lt_isCompact
      (pos_iff_ne_zero.mpr hn)
    have hB : B ⊆ G ∩ off d := by
      intro z hz
      obtain ⟨⟨⟨hu',hv'⟩,_⟩,hg'⟩ := hb hz
      refine ⟨hg',fun he => hv' (show z.2 ∈ S from ?_)⟩
      rwa [← he]
    have hd : Disjoint A B := disjoint_left.mpr fun _ hx hy => (hb hy).1.2 hx
    have h0 := hμ (branches hg ha hc hA hB hd)
    rw [← hm.1,Measure.map_apply measurable_fst (hs.inter (hc.image continuous_fst).measurableSet)]
      at h0
    have sub : B ⊆ (Prod.fst : Pair d → E d) ⁻¹' (S ∩ Prod.fst '' B) := by
      intro z hz
      exact ⟨(hb hz).1.1.1,mem_image_of_mem Prod.fst hz⟩
    exact hbpos.ne' (measure_mono_null sub h0)
  rw [inter_comm,Measure.measure_inter_eq_of_ae hfull] at hn
  have he : M A = M (U \ V) := le_antisymm (measure_mono hsub) (measure_mono_ae (ae_le_set.mpr hn))
  rw [he,measure_sdiff' U hv.nullMeasurableSet (measure_ne_top M V),eq,
    ← hm.1,← hm.2,Measure.map_apply measurable_fst hs,Measure.map_apply measurable_snd hs]

set_option maxHeartbeats 800000 in
lemma determine {μ ν : Measure (E d)} {M N : Measure (Pair d)}
    [IsFiniteMeasure M] [IsFiniteMeasure N] (hm : IsCoupling μ ν M) (hn : IsCoupling μ ν N)
    (hμ : μ ≪ volume) (hg : OrderedPairs G) (hG : MeasurableSet G)
    (hM : ∀ᵐ z ∂M, z ∈ G) (hN : ∀ᵐ z ∂N, z ∈ G) : M = N := by
  have le {M N : Measure (Pair d)} [IsFiniteMeasure M] [IsFiniteMeasure N]
      (hm : IsCoupling μ ν M) (hn : IsCoupling μ ν N)
      (hM : ∀ᵐ z ∂M, z ∈ G) (hN : ∀ᵐ z ∂N, z ∈ G)
      {A : Set (Pair d)} (ha : MeasurableSet A) (hA : A ⊆ off d) : M A ≤ N A := by
    by_contra! he
    rw [← Measure.measure_inter_eq_of_ae (s := A) hM,inter_comm G A] at he
    obtain ⟨B,hb,hc,hlt⟩ := (ha.inter hG).exists_lt_isCompact he
    have hs : B ⊆ G ∩ off d := fun _ h => ⟨(hb h).2,hA (hb h).1⟩
    rw [mass_off hm hμ hg hG hM hc hs,← mass_off hn hμ hg hG hN hc hs] at hlt
    exact hlt.not_ge (measure_mono (hb.trans inter_subset_left))
  have offEq (A : Set (Pair d)) (ha : MeasurableSet A) :
      M (A ∩ off d) = N (A ∩ off d) :=
    le_antisymm (le hm hn hM hN (ha.inter moff) inter_subset_right)
      (le hn hm hN hM (ha.inter moff) inter_subset_right)
  ext A ha
  let T := (fun x : E d => (x,x)) ⁻¹' A
  have ht : MeasurableSet T := (measurable_id.prodMk measurable_id) ha
  let U : Set (Pair d) := Prod.fst ⁻¹' T
  have e : A \ off d = U \ off d := by
    ext z
    by_cases h : z.1 = z.2
    · rcases z with ⟨x,y⟩
      change x = y at h
      subst y
      rfl
    · simp [show z ∈ off d from h]
  have eu : M U = N U := by
    have hh := congrArg (fun m : Measure (E d) => m T) (hm.1.trans hn.1.symm)
    simpa [Measure.map_apply measurable_fst ht] using hh
  have ed : M (U \ off d) = N (U \ off d) := by
    have s : U \ off d = U \ (U ∩ off d) := by ext; simp
    have hu : MeasurableSet U := measurable_fst ht
    rw [s,measure_sdiff inter_subset_left (hu.inter moff).nullMeasurableSet
      (measure_ne_top M _),measure_sdiff inter_subset_left (hu.inter moff).nullMeasurableSet
      (measure_ne_top N _),eu,offEq _ (measurable_fst ht)]
  rw [← measure_inter_add_sdiff (μ := M) A moff,← measure_inter_add_sdiff (μ := N) A moff,
    offEq A ha,e,ed]

end Geometry

section Asymptotic

def sec (p r : ℝ) := (r ^ p - r) / (1-p)

lemma bounds {p r : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) (hr : 0 ≤ r) :
    Real.negMulLog r ≤ sec p r ∧ sec p r ≤ 1 := by
  have hd := sub_pos.mpr hp.2
  unfold sec
  constructor
  · rw [le_div_iff₀ hd]
    rcases hr.eq_or_lt with h | h
    · subst r
      simp [Real.zero_rpow hp.1.ne']
    · have eq : r ^ p = r * Real.exp (Real.log r * (p-1)) := by
        rw [Real.rpow_def_of_pos h, mul_sub, mul_one,Real.exp_sub,Real.exp_log h]
        field_simp
      rw [eq,Real.negMulLog_def]
      linarith only [mul_le_mul_of_nonneg_left
        (Real.add_one_le_exp (Real.log r * (p-1))) hr]
  · rw [div_le_iff₀ hd]
    have hh := rpow_one_add_le_one_add_mul_self (s := r-1) (by linarith) hp.1.le hp.2.le
    rw [show 1+(r-1) = r by ring] at hh
    linarith [mul_nonneg hr hd.le]

lemma left_range : ∀ᶠ p in 𝓝[<] (1:ℝ), p ∈ Ioo (0:ℝ) 1 :=
  Ioo_mem_nhdsLT zero_lt_one

lemma sec_lim {r : ℝ} (hr : 0 ≤ r) :
    Tendsto (fun p => sec p r) (𝓝[<] 1) (𝓝 (Real.negMulLog r)) := by
  rcases hr.eq_or_lt with h | h
  · subst r
    apply tendsto_const_nhds.congr'
    filter_upwards [left_range] with p hp
    simp [sec,Real.zero_rpow hp.1.ne']
  · have hd : HasDerivAt (fun p : ℝ => r^p) (Real.log r * 1 * r^(1:ℝ)) 1 :=
      (hasDerivAt_id' (1 : ℝ)).const_rpow h
    have ht := (hasDerivAt_iff_tendsto_slope_left_right.mp hd).1.neg
    rw [Real.rpow_one, mul_one,show -(Real.log r * r) = Real.negMulLog r by
      unfold Real.negMulLog; ring] at ht
    refine ht.congr fun p => ?_
    simp only [slope_def_field,Real.rpow_one,sec,← div_neg,neg_sub]

variable {K : Set (E d)} [CompactSpace K]

def cp (p : ℝ) (z : K × K) := (len z)^p
def sp (p : ℝ) (z : K × K) := sec p (len z)

lemma ccp {p : ℝ} (hp : 0 < p) : Continuous (cp (K := K) p) :=
  clen.rpow_const (fun _ => Or.inr hp.le)
lemma csp {p : ℝ} (hp : 0 < p) : Continuous (sp (K := K) p) :=
  ((ccp hp).sub clen).div_const _

lemma sec_mean (Q : Plans K) : Tendsto (fun p => mean (sp p) Q) (𝓝[<] 1) (𝓝 (mean ent Q)) := by
  apply tendsto_integral_filter_of_dominated_convergence (F := fun p => sp p) (f := ent)
    (fun z => |ent z| + 1)
  · exact left_range.mono fun p hp => (csp hp.1).aestronglyMeasurable
  · apply left_range.mono
    intro p hp
    apply ae_of_all
    intro z
    have h : ent z ≤ sp p z ∧ sp p z ≤ 1 := bounds hp dist_nonneg
    rw [Real.norm_eq_abs,abs_le]
    constructor <;> linarith [neg_le_abs (ent z),abs_nonneg (ent z)]
  · exact intC _ (cent.abs.add continuous_const)
  · exact ae_of_all _ (fun _ => sec_lim dist_nonneg)

lemma expand (R : Plans K) {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) :
    mean (cp p) R = mean len R + (1-p) * mean (sp p) R := by
  rw [← mean_mul]
  have ct : Continuous (fun z : K × K => (1-p)*sp p z) := continuous_const.mul (csp hp.1)
  rw [← mean_add R clen ct]
  congr 1
  funext z
  unfold cp sp sec
  rw [mul_div_cancel₀ _ (sub_pos.mpr hp.2).ne']
  ring

lemma compare_cost {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) {P Q : Plans K}
    (h : mean (cp p) P ≤ mean (cp p) Q) :
    mean len P + (1-p)*mean ent P ≤ mean len Q + (1-p)*mean (sp p) Q := by
  rw [expand P hp,expand Q hp] at h
  have le : mean ent P ≤ mean (sp p) P :=
    integral_mono (intC _ cent) (intC _ (csp hp.1)) fun _ => (bounds hp dist_nonneg).1
  exact le_trans (add_le_add_right (mul_le_mul_of_nonneg_left le
    (sub_nonneg.mpr hp.2.le)) _) h

set_option maxHeartbeats 800000 in
/-- 一阶差商在变动方案上有统一下界，对固定竞争方案则可用控制收敛取极限。 -/
lemma limit_best {μ ν : ProbabilityMeasure (E d)} {R : ℝ → Plans K}
    (hr : ∀ᶠ p in 𝓝[<] (1:ℝ), R p ∈ feasible μ ν K ∧
      ∀ Q ∈ feasible μ ν K, mean (cp p) (R p) ≤ mean (cp p) Q)
    {P : Plans K} (hp : P ∈ feasible μ ν K) (hl : MapClusterPt P (𝓝[<] 1) R) :
    Best μ ν P := by
  obtain ⟨l,hle,ht⟩ := mapClusterPt_iff_ultrafilter.mp hl
  have he : Tendsto (fun p => 1-p) (l : Filter ℝ) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub
      (show Tendsto (fun p => p) (l : Filter ℝ) (𝓝 1) from hle.trans nhdsWithin_le_nhds)
  have ha := ((cm clen).tendsto P).comp ht
  have hb := ((cm cent).tendsto P).comp ht
  have ev := (hr.and left_range).filter_mono hle
  have minA (Q) (hq : Q ∈ feasible μ ν K) : mean len P ≤ mean len Q := by
    have h1 := ha.add (he.mul hb)
    have h2 := (tendsto_const_nhds (x := mean len Q)).add (he.mul ((sec_mean Q).mono_left hle))
    rw [zero_mul, add_zero] at h1 h2
    exact le_of_tendsto_of_tendsto h1 h2
      (ev.mono fun p h => compare_cost h.2 (h.1.2 _ hq))
  refine ⟨hp,minA, fun Q hq eq => le_of_tendsto_of_tendsto hb ((sec_mean Q).mono_left hle) ?_⟩
  filter_upwards [ev] with p h
  have h1 := compare_cost h.2 (h.1.2 _ hq)
  rw [eq] at h1
  change mean ent (R p) ≤ mean (sp p) Q
  exact le_of_mul_le_mul_left (by linarith only [h1,minA _ h.1.1]) (sub_pos.mpr h.2.2)

end Asymptotic

section Rays
lemma along {a b x y : E d} (hx : x ∈ segment ℝ a b) (hy : y ∈ segment ℝ a b)
    (h : ‖x-a‖ < ‖y-a‖) : dist x y = ‖y-a‖ - ‖x-a‖ := by
  rw [segment_eq_image_lineMap] at hx hy
  obtain ⟨s,hs,rfl⟩ := hx
  obtain ⟨t,ht,rfl⟩ := hy
  rw [← dist_eq_norm,← dist_eq_norm,dist_lineMap_left,dist_lineMap_left,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hs.1,abs_of_nonneg ht.1] at h
  have hst : s ≤ t := le_of_not_gt (fun hh => h.not_ge
    (mul_le_mul_of_nonneg_right hh.le dist_nonneg))
  rw [← dist_eq_norm,← dist_eq_norm,dist_lineMap_left,dist_lineMap_left,dist_lineMap_lineMap,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hs.1,abs_of_nonneg ht.1,
    Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hst)]
  ring

lemma no_cross {G : Set (Pair d)} (hg : OrderedPairs G) {z w : Pair d}
    (hz : z ∈ G) (hw : w ∈ G) {u : E d → ℝ} : ¬ CrossOnRay u z w := by
  rintro ⟨a,b,_,h1,h2,h3,h4,h⟩
  have aux (z w : Pair d) (hz : z ∈ G) (hw : w ∈ G)
      (h1 : z.1 ∈ segment ℝ a b) (h2 : z.2 ∈ segment ℝ a b)
      (h3 : w.1 ∈ segment ℝ a b) (h4 : w.2 ∈ segment ℝ a b)
      (h : ‖z.1-a‖ < ‖w.1-a‖ ∧ ‖w.1-a‖ < ‖z.2-a‖ ∧ ‖z.2-a‖ < ‖w.2-a‖) : False := by
    obtain ⟨l,m,r⟩ := h
    have hn := (hg z hz w hw).2
    rw [along h1 h2 (l.trans m),along h3 h4 (m.trans r),along h1 h4 (l.trans (m.trans r)),
      along h3 h2 m] at hn
    exact hn (by ring) (by linarith) (by linarith)
  exact h.elim (aux _ _ hz hw h1 h2 h3 h4) (aux _ _ hw hz h3 h4 h1 h2)
end Rays

section Finish

variable {K : Set (E d)} [CompactSpace K] {μ ν : ProbabilityMeasure (E d)}

lemma emb (hK : IsCompact K) : MeasurableEmbedding (inc (K := K)) :=
  (MeasurableEmbedding.subtype_coe hK.measurableSet).prodMap
    (MeasurableEmbedding.subtype_coe hK.measurableSet)

lemma lift_plan (hK : IsCompact K) (hμ : (μ : Measure (E d)) Kᶜ = 0)
    (hν : (ν : Measure (E d)) Kᶜ = 0) {M : Measure (Pair d)}
    (hm : IsCoupling (d := d) μ ν M) :
    ∃ P : Plans K, P ∈ feasible μ ν K ∧ (out P : Measure (Pair d)) = M := by
  have h1 : ∀ᵐ z ∂M, z.1 ∈ K := ae_of_ae_map measurable_fst.aemeasurable
    (p := fun x => x ∈ K) (by rw [hm.1]; exact mem_ae_iff.mpr hμ)
  have h2 : ∀ᵐ z ∂M, z.2 ∈ K := ae_of_ae_map measurable_snd.aemeasurable
    (p := fun x => x ∈ K) (by rw [hm.2]; exact mem_ae_iff.mpr hν)
  have h3 : ∀ᵐ z ∂M, z ∈ range (inc (K := K)) :=
    (h1.and h2).mono fun z hz => ⟨(⟨z.1,hz.1⟩,⟨z.2,hz.2⟩),rfl⟩
  have : IsProbabilityMeasure (M.map Prod.fst) := by rw [hm.1]; infer_instance
  have : IsProbabilityMeasure M := Measure.isProbabilityMeasure_of_map Prod.fst
  let P : Plans K := ⟨M.comap inc,(emb hK).isProbabilityMeasure_comap h3⟩
  have eq : (out P : Measure (Pair d)) = M :=
    ((emb hK).map_comap M).trans (Measure.restrict_eq_self_of_ae_mem h3)
  refine ⟨P,?_,eq⟩
  change IsCoupling (d := d) μ ν (out P)
  rwa [eq]

lemma nonneg_cp (p : ℝ) : 0 ≤ cp (K := K) p := by
  intro z
  exact Real.rpow_nonneg (show 0 ≤ len z from dist_nonneg) p

lemma cost_pow (P : Plans K) {p : ℝ} (hp : 0 < p) :
    planCost (powCost p) (out P : Measure (Pair d)) = ENNReal.ofReal (mean (cp p) P) := by
  have h : Continuous (fun z : Pair d => ENNReal.ofReal (powCost p z.1 z.2)) :=
    ENNReal.continuous_ofReal.comp ((continuous_fst.sub continuous_snd).norm.rpow_const
      (fun _ => Or.inr hp.le))
  unfold planCost mean
  have hnn : 0 ≤ᵐ[(P : Measure (K × K))] cp p := ae_of_all _ (nonneg_cp p)
  rw [ofReal_integral_eq_lintegral_ofReal (intC (P : Measure (K × K)) (ccp hp)) hnn]
  change (∫⁻ z, ENNReal.ofReal (powCost p z.1 z.2) ∂(P : Measure (K × K)).map inc) = _
  rw [lintegral_map h.measurable cinc.measurable]
  exact lintegral_congr fun x => by simp [cp,len,inc,powCost,dist_eq_norm]

lemma cost_len (P : Plans K) :
    planCost (fun x y => ‖x-y‖) (out P : Measure (Pair d)) = ENNReal.ofReal (mean len P) := by
  have eq := cost_pow P (p := 1) zero_lt_one
  rw [show powCost (d := d) 1 = (fun x y => ‖x-y‖) by funext x y; simp [powCost],
    show cp (K := K) 1 = len by funext z; simp [cp]] at eq
  exact eq

lemma exists_best (hK : IsCompact K) (hμ : (μ : Measure (E d)) Kᶜ = 0)
    (hν : (ν : Measure (E d)) Kᶜ = 0) : ∃ P : Plans K, Best μ ν P := by
  obtain ⟨R,hR,_⟩ := lift_plan hK hμ hν (M := (μ : Measure (E d)).prod ν) (by
    constructor <;> simp)
  have hc : IsCompact (feasible μ ν K) := compact_feasible μ ν
  obtain ⟨Q,hQ,hmin⟩ := hc.exists_isMinOn ⟨R,hR⟩ (cm clen).continuousOn
  obtain ⟨P,⟨hp,he⟩,hb⟩ := (hc.inter_right (isClosed_eq (cm clen) (continuous_const
    (y := mean len Q)))).exists_isMinOn ⟨Q,hQ,rfl⟩ (cm cent).continuousOn
  change mean len P = mean len Q at he
  exact ⟨P,hp,fun R hr => he.trans_le (hmin hr),fun R hr h => hb ⟨hr,h.trans he⟩⟩

lemma best_eq (hK : IsCompact K) (hac : (μ : Measure (E d)) ≪ volume)
    {P Q : Plans K} (hp : Best μ ν P) (hq : Best μ ν Q) : P = Q := by
  obtain ⟨G,hG,h1,h2,hg⟩ := ordered μ ν hK hp hq
  apply Subtype.ext
  apply (emb hK).map_injective
  exact determine (M := (out P : Measure (Pair d))) (N := (out Q : Measure (Pair d)))
    (ν := (ν : Measure (E d))) hp.1 hq.1 hac hg hG h1 h2

lemma best_w (hK : IsCompact K) (hμ : (μ : Measure (E d)) Kᶜ = 0)
    (hν : (ν : Measure (E d)) Kᶜ = 0) {P : Plans K} (hp : Best μ ν P) :
    W1 (d := d) μ ν = ENNReal.ofReal (mean len P) := by
  unfold W1
  apply le_antisymm
  · rw [← cost_len P]
    exact iInf₂_le (out P : Measure (Pair d)) hp.1
  apply le_iInf₂
  intro M hM
  obtain ⟨Q,hQ,eq⟩ := lift_plan hK hμ hν hM
  rw [← eq,cost_len]
  exact ENNReal.ofReal_le_ofReal (hp.2.1 Q hQ)

lemma marg_int (P : Plans K) (g : Pair d → E d) (hg : Continuous g) (u : E d → ℝ)
    (hu : Continuous u) :
    mean (fun z => u (g (inc z))) P = ∫ y, u y ∂(out P : Measure (Pair d)).map g := by
  rw [integral_map hg.measurable.aemeasurable hu.aestronglyMeasurable]
  exact (integral_map cinc.measurable.aemeasurable
    (hu.comp hg).aestronglyMeasurable).symm

set_option maxHeartbeats 800000 in
lemma on_rays (hK : IsCompact K) (hμ : (μ : Measure (E d)) Kᶜ = 0)
    (hν : (ν : Measure (E d)) Kᶜ = 0) {P : Plans K} (hp : Best μ ν P)
    {u : E d → ℝ} (hu : IsKantorovichPotential (d := d) μ ν u) :
    ∀ᵐ z ∂(out P : Measure (Pair d)), OnTransportRay u z := by
  have hc := hu.1.continuous
  apply (emb hK).ae_map_iff.mpr
  have hlen : 0 ≤ (len (K := K)) := fun _ => dist_nonneg
  have hnonneg : 0 ≤ mean len P := integral_nonneg hlen
  rcases hnonneg.eq_or_lt with hl | hl
  · have he := (integral_eq_zero_iff_of_nonneg hlen (intC (P : Measure (K × K)) clen)).mp hl.symm
    filter_upwards [he] with z hz
    have eq : (z.1 : E d) = (z.2 : E d) := dist_eq_zero.mp hz
    simp [OnTransportRay,IsTransportSegment,inc,eq]
  let f := fun z : K × K => u (inc z).1
  let g := fun z : K × K => u (inc z).2
  have cf : Continuous f := hc.comp cinc.fst
  have cg : Continuous g := hc.comp cinc.snd
  have eq : ENNReal.ofReal (mean f P - mean g P) = ENNReal.ofReal (mean len P) := by
    have m : IsCoupling (d := d) μ ν (out P) := hp.1
    unfold f g
    rw [marg_int P Prod.fst continuous_fst u hc,marg_int P Prod.snd continuous_snd u hc,
      m.1,m.2,hu.2,best_w hK hμ hν hp]
  have hp' : 0 < mean f P - mean g P :=
    ENNReal.ofReal_pos.mp (eq.symm ▸ ENNReal.ofReal_pos.mpr hl)
  have hfg := (ENNReal.ofReal_eq_ofReal_iff hp'.le hl.le).mp eq
  let gap := fun z : K × K => len z - (f z - g z)
  have pos : 0 ≤ gap := by
    intro z
    have h := hu.1.dist_le_mul (inc z).1 (inc z).2
    rw [Real.dist_eq,NNReal.coe_one,one_mul] at h
    exact sub_nonneg.mpr (le_trans (le_abs_self _) h)
  have hgap : mean gap P = 0 := by
    unfold gap
    rw [mean_sub (g := fun z => f z - g z) P clen (cf.sub cg),mean_sub P cf cg,hfg,sub_self]
  have he := (integral_eq_zero_iff_of_nonneg pos
    (intC (P : Measure (K × K)) (clen.sub (cf.sub cg)))).mp hgap
  filter_upwards [he] with z hz
  unfold OnTransportRay IsTransportSegment
  rw [← dist_eq_norm]
  exact (sub_eq_zero.mp hz).symm

lemma supported (hK : IsCompact K) (hμ : (μ : Measure (E d)) Kᶜ = 0)
    (hν : (ν : Measure (E d)) Kᶜ = 0) {P : Plans K} (hp : Best μ ν P)
    (u : E d → ℝ) (hu : IsKantorovichPotential (d := d) μ ν u) :
    SupportedOnRaysAntiMonotone u (out P : Measure (Pair d)) := by
  obtain ⟨G,hm,hfull,_,hg⟩ := ordered μ ν hK hp hp
  have he := hfull.and (on_rays hK hμ hν hp hu)
  obtain ⟨N,hN,hmN,h0⟩ := exists_measurable_superset_of_null (ae_iff.mp he)
  have sub (z) (hz : z ∈ Nᶜ) : z ∈ G ∧ OnTransportRay u z := by
    by_contra h
    exact hz (hN h)
  exact ⟨Nᶜ,hmN.compl,by simpa using h0,fun z hz => (sub z hz).2,
    fun z hz w hw => no_cross hg (sub z hz).1 (sub w hw).1⟩

set_option maxHeartbeats 800000 in
lemma convergence (hK : IsCompact K) (hμ : (μ : Measure (E d)) Kᶜ = 0)
    (hν : (ν : Measure (E d)) Kᶜ = 0) (hac : (μ : Measure (E d)) ≪ volume)
    {P : Plans K} (hp : Best μ ν P) (π : ℝ → ProbabilityMeasure (Pair d))
    (hπ : ∀ p ∈ Ioo (0:ℝ) 1, IsOptimalPlan (d := d) (powCost p) μ ν (π p)) :
    Tendsto π (𝓝[<] 1) (𝓝 (out P)) := by
  have : Nonempty (Plans K) := ⟨P⟩
  choose! R hr he using fun p h => lift_plan hK hμ hν (hπ p h).1
  have opt : ∀ᶠ p in 𝓝[<] (1:ℝ), R p ∈ feasible μ ν K ∧
      ∀ Q ∈ feasible μ ν K, mean (cp p) (R p) ≤ mean (cp p) Q := by
    filter_upwards [left_range] with p h
    refine ⟨hr p h,fun Q hq => ?_⟩
    have hl := (hπ p h).2 (out Q : Measure (Pair d)) hq
    rw [← he p h,cost_pow _ h.1,cost_pow _ h.1] at hl
    have hpos : 0 ≤ mean (cp p) Q := by
      exact integral_nonneg (nonneg_cp p)
    exact (ENNReal.ofReal_le_ofReal_iff hpos).mp hl
  have lim : Tendsto R (𝓝[<] 1) (𝓝 P) :=
    (compact_feasible μ ν).tendsto_nhds_of_unique_mapClusterPt
      (opt.mono fun _ h => h.1) (fun _ h hl => best_eq hK hac (limit_best opt h hl) hp)
  exact ((cout.tendsto P).comp lim).congr' (left_range.mono fun p h =>
    Subtype.ext (he p h))

end Finish
end OT495676

open OT495676

theorem OMA.solution : type_of% @OMA.S_mo_495676.main := by
  intro d _ μ ν hμ _ hK
  obtain ⟨K,hc,h1,h2⟩ := hK
  have : CompactSpace K := isCompact_iff_compactSpace.mp hc
  obtain ⟨P,hp⟩ := exists_best hc h1 h2
  exact ⟨out P,hp.1,convergence hc h1 h2 hμ hp,supported hc h1 h2 hp⟩

