import OMAStatements.S_mo_348290
import Mathlib

open OMA.S_mo_348290 Set MeasureTheory Manifold Bundle Filter Metric Real
open scoped Topology ENNReal NNReal Manifold ContDiff RealInnerProductSpace

noncomputable section
namespace BoundaryEstimate

/- 先比较任意三角形和它在顶点处截出的短三角形。
   然后在边界点的半切空间取极限，得到双曲余弦形式的角比较。
   最后的有限点集计数借鉴 Li–Naber (arXiv:1912.03615) 的切片思想。 -/

variable {X : Type} [MetricSpace X]

def Segments (X : Type) [MetricSpace X] : Prop :=
  ∀ p x : X, ∀ r : ℝ, 0 ≤ r → r ≤ dist p x →
    ∃ z, dist p z = r ∧ dist z x = dist p x - r

def law (a b k : ℝ) : ℝ := cosh a * cosh b - sinh a * sinh b * k

lemma law_comm (a b k : ℝ) : law a b k = law b a k := by unfold law; ring

lemma law_split (a b h k : ℝ) :
    sinh a * law h b k = sinh h * law a b k + sinh (a-h) * cosh b := by
  unfold law
  rw [sinh_sub]
  ring

lemma law_le {a b k : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hk : -1 ≤ k) :
    law a b k ≤ cosh (a+b) := by
  rw [cosh_add]
  unfold law
  linarith only [mul_le_mul_of_nonneg_left hk
    (mul_nonneg (sinh_nonneg_iff.mpr ha) (sinh_nonneg_iff.mpr hb))]

lemma law_angle {p x y : X} (hx : 0 < dist p x) (hy : 0 < dist p y) :
    ∃ k ∈ Icc (-1 : ℝ) 1, cosh (dist x y) = law (dist p x) (dist p y) k := by
  have h := mul_pos (sinh_pos_iff.mpr hx) (sinh_pos_iff.mpr hy)
  refine ⟨(cosh (dist p x) * cosh (dist p y) - cosh (dist x y)) /
    (sinh (dist p x) * sinh (dist p y)), ⟨(le_div_iff₀ h).2 ?_, (div_le_iff₀ h).2 ?_⟩, ?_⟩
  · have hh := cosh_strictMonoOn.monotoneOn (mem_Ici.mpr (dist_nonneg (x := x) (y := y)))
      (mem_Ici.mpr (add_nonneg hx.le hy.le)) (dist_triangle_left x y p)
    rw [cosh_add] at hh
    linarith
  · have hh : cosh (dist p x - dist p y) ≤ cosh (dist x y) := by
      rw [cosh_le_cosh, abs_of_nonneg dist_nonneg]
      simpa only [dist_comm _ p] using abs_dist_sub_le x y p
    rw [cosh_sub] at hh
    linarith
  · unfold law
    rw [mul_div_cancel₀ _ h.ne']
    ring

def Cut (p x u : X) (h : ℝ) : Prop :=
  dist p u = min h (dist p x) ∧ dist p u + dist u x = dist p x

lemma cut_exists (g : Segments X) (p x : X) {h : ℝ} (hh : 0 < h) :
    ∃ u, Cut p x u h := by
  obtain ⟨u,hu,hx⟩ := g p x _ (le_min hh.le dist_nonneg) (min_le_right h _)
  exact ⟨u, hu, by rw [hu,hx]; ring⟩

lemma Cut.pos {p x u : X} {h : ℝ} (c : Cut p x u h) (hh : 0 < h)
    (hx : 0 < dist p x) : 0 < dist p u := c.1.symm ▸ lt_min hh hx

def Short (X : Type) [MetricSpace X] (h : ℝ) : Prop :=
  ∀ p x y z : X, dist x z ≤ 6*h → dist y z ≤ 6*h → dist p z ≤ 6*h →
    dist x z + dist z y = dist x y → 0 < dist x y →
    sinh (dist z y) * cosh (dist p x) + sinh (dist x z) * cosh (dist p y)
      ≤ sinh (dist x y) * cosh (dist p z)

lemma short_exists [CompactSpace X] (c : CurvatureGEMinusOneAndConvexBdry (@dist X _)) :
    ∃ r > (0:ℝ), ∀ h, 0 < h → h ≤ r → Short X h := by
  choose U hU cmp using c
  obtain ⟨r,hr,hcov⟩ := lebesgue_number_lemma_of_metric (c := fun x => interior (U x))
    (isCompact_univ (X := X)) (fun _ => isOpen_interior)
    (fun x _ => mem_iUnion.mpr ⟨x, mem_interior_iff_mem_nhds.mpr (hU x)⟩)
  refine ⟨r/7,by positivity,?_⟩
  intro h _ hh p x y z hx hy hp
  obtain ⟨u,hu⟩ := hcov z (mem_univ _)
  have H : ∀ w, dist w z ≤ 6*h → w ∈ U u :=
    fun w hw => interior_subset (hu (mem_ball.mpr (by linarith)))
  exact cmp u p (H _ hp) x (H _ hx) y (H _ hy) z (H _ (by simpa using hx.trans' dist_nonneg))

def Compare (X : Type) [MetricSpace X] (h L : ℝ) : Prop :=
  ∀ p x y u v : X, ∀ k ∈ Icc (-1:ℝ) 1, dist p x + dist p y ≤ L →
    Cut p x u h → Cut p y v h → cosh (dist u v) = law (dist p u) (dist p v) k →
    cosh (dist x y) ≤ law (dist p x) (dist p y) k

lemma short_one {h : ℝ} (s : Short X h) {p x y u : X} {k : ℝ}
    (hx : 0 < dist p x) (hl : dist p x + dist p y ≤ 6*h) (cu : Cut p x u h)
    (hu : 0 < dist p u) (hk : cosh (dist u y) ≤ law (dist p u) (dist p y) k) :
    cosh (dist x y) ≤ law (dist p x) (dist p y) k := by
  have t := cu.2
  have C := s y p x u (by linarith [dist_nonneg (x:=p) (y:=y), dist_nonneg (x:=u) (y:=x)])
    (by rw [dist_comm]; linarith [dist_nonneg (x:=p) (y:=y)])
    (by linarith [dist_triangle y p u, dist_comm y p, dist_nonneg (x:=u) (y:=x)]) t hx
  rw [dist_comm y p, dist_comm y x, dist_comm y u, show dist u x = dist p x - dist p u by linarith] at C
  apply le_of_mul_le_mul_left _ (sinh_pos_iff.mpr hu)
  linarith only [C, mul_le_mul_of_nonneg_left hk (sinh_pos_iff.mpr hx).le,
    law_split (dist p x) (dist p y) (dist p u) k]

lemma short_compare {h : ℝ} (hh : 0 < h) (s : Short X h) : Compare X h (6*h) := by
  intro p x y u v k _ hl cu cv eq
  rcases dist_nonneg (x:=p) (y:=x) |>.eq_or_lt with e|hx
  · obtain rfl := dist_eq_zero.mp e.symm
    simp [law]
  rcases dist_nonneg (x:=p) (y:=y) |>.eq_or_lt with e|hy
  · obtain rfl := dist_eq_zero.mp e.symm
    simp [law, dist_comm]
  apply short_one s hx hl cu (cu.pos hh hx)
  rw [dist_comm,law_comm]
  apply short_one s hy (by linarith [cu.2, dist_nonneg (x:=u) (y:=x)]) cv (cv.pos hh hy)
  rw [dist_comm,law_comm,eq]

lemma law_join {a b h m k j : ℝ} (ha : h ≤ a) (hh : 0 < h)
    (hm : cosh m ≤ law h b k) (hb : cosh b ≤ law h m (-j)) :
    law (a-h) m j ≤ law a b k := by
  have id : sinh h * law (a-h) m j + sinh (a-h) * law h m (-j) = sinh a * cosh m := by
    conv_rhs => rw [show a = h + (a-h) by ring, sinh_add]
    unfold law
    ring
  apply le_of_mul_le_mul_left _ (sinh_pos_iff.mpr hh)
  linarith only [id, law_split a b h k,
    mul_le_mul_of_nonneg_left hb (sinh_nonneg_iff.mpr (sub_nonneg.mpr ha)),
    mul_le_mul_of_nonneg_left hm (sinh_nonneg_iff.mpr (hh.le.trans ha))]

-- 沿较长的边移动顶点，保留比较不等式的正误差，并严格减小两边长之和。
set_option maxHeartbeats 600000 in
lemma descend {h L : ℝ} (hh : 0 < h) (s : Short X h) (g : Segments X)
    (IH : Compare X h L) (hL : 6*h ≤ L) {p x y u v : X} {k : ℝ}
    (hk : k ∈ Icc (-1:ℝ) 1) (hl : L < dist p x + dist p y)
    (ht : dist p x + dist p y ≤ L+h) (hle : dist p y ≤ dist p x)
    (cu : Cut p x u h) (cv : Cut p y v h)
    (eq : cosh (dist u v) = law (dist p u) (dist p v) k)
    (bad : law (dist p x) (dist p y) k < cosh (dist x y)) :
    ∃ z w t : X, ∃ j ∈ Icc (-1:ℝ) 1, Cut z x w h ∧ Cut z y t h ∧
      cosh (dist w t) = law (dist z w) (dist z t) j ∧
      law (dist z x) (dist z y) j ≤ law (dist p x) (dist p y) k ∧
      dist z x + dist z y < dist p x + dist p y := by
  have hp : dist p u = h := cu.1.trans (min_eq_left (by linarith))
  have hx : dist u x = dist p x - h := by linarith [cu.2]
  have hpu : Cut p u u h := by simp [Cut,hp]
  have hm := IH p u y u v k hk (by linarith) hpu cv eq
  rw [hp] at hm
  have mlt : dist u y < h + dist p y := by
    apply lt_of_le_of_ne (by linarith [dist_triangle_left u y p])
    intro e
    rw [e,cosh_add] at hm
    have sa := sinh_pos_iff.mpr (show 0 < dist p x by linarith)
    have H := cosh_strictMonoOn.monotoneOn (mem_Ici.mpr (dist_nonneg (x:=x) (y:=y)))
      (mem_Ici.mpr (add_nonneg dist_nonneg dist_nonneg)) (dist_triangle_left x y p)
    rw [cosh_add] at H
    unfold law at bad hm
    linarith only [mul_lt_mul_of_pos_left (bad.trans_le H) (sinh_pos_iff.mpr hh),
      mul_le_mul_of_nonneg_left hm sa.le]
  have my : 0 < dist u y := by
    by_contra! he
    obtain rfl := dist_eq_zero.mp (le_antisymm he dist_nonneg)
    rw [dist_comm x u, hx, cosh_sub, hp] at bad
    unfold law at bad
    linarith only [bad, mul_le_mul_of_nonneg_left hk.2 (mul_nonneg
      (sinh_nonneg_iff.mpr (dist_nonneg (x:=p) (y:=x))) (sinh_pos_iff.mpr hh).le)]
  obtain ⟨w,cw⟩ := cut_exists g u x hh
  obtain ⟨t,ct⟩ := cut_exists g u y hh
  have hw : dist u w = h := cw.1.trans (min_eq_left (by linarith))
  have hup : dist u p = h := by rwa [dist_comm]
  obtain ⟨j,hj,ej⟩ := law_angle (hw.symm ▸ hh : 0 < dist u w) (ct.pos hh my)
  obtain ⟨i,hi,ei⟩ := law_angle (hup.symm ▸ hh : 0 < dist u p) (ct.pos hh my)
  have sw : dist p w = h + h := by linarith [dist_triangle p w x, cw.2, dist_triangle p u w]
  have S := s t p w u (by linarith) (by rw [dist_comm]; linarith)
    (by rw [dist_comm,ct.1]; linarith [min_le_left h (dist u y)]) (by linarith) (by linarith)
  rw [hp,hw,sw,sinh_add,dist_comm t p,dist_comm t w,dist_comm t u,ei,ej,hup,hw] at S
  have ij : 0 ≤ i+j := by
    have A := sinh_pos_iff.mpr hh
    have B := sinh_pos_iff.mpr (ct.pos hh my)
    apply nonneg_of_mul_nonneg_right _ (mul_pos A (mul_pos A B))
    unfold law at S
    linarith only [S]
  have cp : Cut u p p h := by simp [Cut,hup]
  have B := IH u p y p t i hi (by linarith) cp ct ei
  rw [hup] at B
  have B' : cosh (dist p y) ≤ law h (dist u y) (-j) := by
    unfold law at B ⊢
    linarith only [B,mul_nonneg (mul_pos (sinh_pos_iff.mpr hh) (sinh_pos_iff.mpr my)).le ij]
  exact ⟨u,w,t,j,hj,cw,ct,ej,by rw [hx]; exact law_join (by linarith) hh hm B',by linarith⟩

set_option maxHeartbeats 600000 in
lemma compare_step [CompactSpace X] {h L : ℝ} (hh : 0 < h) (s : Short X h) (g : Segments X)
    (IH : Compare X h L) (hL : 6*h ≤ L) : Compare X h (L+h) := by
  intro p x y u v k hk hl cu cv eq
  by_contra! bad
  let D := law (dist p x) (dist p y) k
  let A : Set (X × X × X × ℝ) := {q | q.2.2.2 ∈ Icc (-1:ℝ) 1 ∧
    Cut q.1 x q.2.1 h ∧ Cut q.1 y q.2.2.1 h ∧
    cosh (dist q.2.1 q.2.2.1) = law (dist q.1 q.2.1) (dist q.1 q.2.2.1) q.2.2.2 ∧
    law (dist q.1 x) (dist q.1 y) q.2.2.2 ≤ D}
  have ha : IsCompact A := by
    apply (isCompact_univ.prod (isCompact_univ.prod (isCompact_univ.prod
      (isCompact_Icc (a:=(-1:ℝ)) (b:=1))))).of_isClosed_subset
    · unfold A Cut law
      simp only [ofPred_and]
      refine IsClosed.inter (isClosed_Icc.preimage (show Continuous (fun q : X × X × X × ℝ => q.2.2.2) by fun_prop)) ?_
      repeat' first | apply IsClosed.inter
                    | exact isClosed_eq (by fun_prop) (by fun_prop)
                    | exact isClosed_le (by fun_prop) (by fun_prop)
    · exact fun q hq => ⟨trivial,trivial,trivial,hq.1⟩
  obtain ⟨⟨z,w,t,j⟩,⟨hj,cw,ct,ej,hjD⟩,hmin⟩ :=
    ha.exists_isMinOn (f := fun q => dist q.1 x + dist q.1 y)
      ⟨(p,u,v,k),hk,cu,cv,eq,le_rfl⟩ (by fun_prop)
  change law (dist z x) (dist z y) j ≤ D at hjD
  have htop : dist z x + dist z y ≤ L+h :=
    (hmin (show (p,u,v,k) ∈ A from ⟨hk,cu,cv,eq,le_rfl⟩)).trans hl
  have hbad := hjD.trans_lt bad
  have hlo : L < dist z x + dist z y :=
    lt_of_not_ge fun e => hbad.not_ge (IH z x y w t j hj e cw ct ej)
  rcases le_total (dist z y) (dist z x) with h|h
  · obtain ⟨a,b,c,i,hi,hb,hc,ei,hd,lt⟩ := descend hh s g IH hL hj hlo htop h cw ct ej hbad
    exact lt.not_ge (hmin (show (a,b,c,i) ∈ A from ⟨hi,hb,hc,ei,hd.trans hjD⟩))
  · obtain ⟨a,b,c,i,hi,hb,hc,ei,hd,lt⟩ := descend hh s g IH hL hj
      (by rwa [add_comm]) (by rwa [add_comm]) h ct cw
      (by rw [dist_comm,law_comm]; exact ej) (by rw [dist_comm y x,law_comm]; exact hbad)
    rw [add_comm,add_comm (dist z y)] at lt
    rw [law_comm, law_comm (dist z y)] at hd
    exact lt.not_ge (hmin (show (a,c,b,i) ∈ A from
      ⟨hi,hc,hb,by rw [dist_comm,law_comm]; exact ei,hd.trans hjD⟩))

lemma global_compare [CompactSpace X] {h : ℝ} (hh : 0 < h) (s : Short X h) (g : Segments X)
    (L : ℝ) : Compare X h L := by
  have aux : ∀ m : ℕ, Compare X h (6*h + m*h) := by
    intro m
    induction m with
    | zero => simpa using short_compare hh s
    | succ m ih =>
      rw [Nat.cast_succ,add_mul,one_mul,← add_assoc]
      exact compare_step hh s g ih (le_add_of_nonneg_right (by positivity))
  obtain ⟨m,hm⟩ := exists_nat_gt (L/h)
  intro p x y u v k hk hl
  exact aux m p x y u v k hk (by linarith [(div_lt_iff₀ hh).mp hm])


section Riem
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [ChartedSpace H X] [RiemannianBundle (fun x : X => TangentSpace I x)]
  [ri : IsRiemannianManifold I X]

open scoped Bundle

include ri
lemma segments_of_riem [CompactSpace X] : Segments X := by
  intro p x r hr hrx
  let A := sphere p r
  have approx : ∀ b : ℝ, dist p x < b → ∃ z ∈ A, dist p z + dist z x < b := by
    intro b hb
    have hh : riemannianEDist I p x < ENNReal.ofReal b := by
      rw [← IsRiemannianManifold.out, edist_dist]
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg dist_nonneg).mpr hb
    obtain ⟨γ,hp,hx,hsm,hlen,-⟩ :=
      exists_lt_locally_constant_of_riemannianEDist_lt hh (zero_lt_one (α := ℝ))
    obtain ⟨t,ht,he⟩ := intermediate_value_Icc zero_le_one
      (continuous_const.dist hsm.continuous).continuousOn
      (show r ∈ Icc (dist p (γ 0)) (dist p (γ 1)) by simpa [hp,hx] using And.intro hr hrx)
    refine ⟨γ t, mem_sphere.mpr ((dist_comm _ _).trans he), ?_⟩
    apply lt_of_not_ge
    intro h
    apply hlen.not_ge
    refine (ENNReal.ofReal_le_ofReal h).trans ?_
    rw [ENNReal.ofReal_add dist_nonneg dist_nonneg, ← edist_dist, ← edist_dist,
      IsRiemannianManifold.out (I:=I), IsRiemannianManifold.out (I:=I), ← pathELength_add ht.1 ht.2]
    exact add_le_add (riemannianEDist_le_pathELength hsm.contMDiffOn hp rfl ht.1)
      (riemannianEDist_le_pathELength hsm.contMDiffOn rfl hx ht.2)
  obtain ⟨z,hz,-⟩ := approx _ (lt_add_one (dist p x))
  obtain ⟨w,hw,hmin⟩ := (isCompact_sphere p r).exists_isMinOn ⟨z,hz⟩
    (show ContinuousOn (fun y => dist p y + dist y x) A by fun_prop)
  have e : dist p w = r := (dist_comm _ _).trans (mem_sphere.mp hw)
  refine ⟨w,e,?_⟩
  have l : dist p w + dist w x ≤ dist p x := by
    by_contra! bad
    obtain ⟨u,hu,hl⟩ := approx _ bad
    exact hl.not_ge (hmin hu)
  linarith [dist_triangle p w x]


variable [IsManifold I 1 X] [IsContinuousRiemannianBundle E (fun x : X => TangentSpace I x)]
local instance chartNorm (x : E) : NormedAddCommGroup (TangentSpace 𝓘(ℝ, E) x) :=
  normedAddCommGroupTangentSpaceVectorSpace x

local instance chartNormSpace (x : E) : NormedSpace ℝ (TangentSpace 𝓘(ℝ, E) x) :=
  normedSpaceTangentSpaceVectorSpace x


omit ri in
set_option maxHeartbeats 600000 in
lemma upper_diff (p : X) {C : ℝ} (hc : 1 < C) :
    ∀ᶠ z in 𝓝[range I] (extChartAt I p p), ∀ v : E,
      ‖mfderiv[range I] (extChartAt I p).symm z v‖ₑ ≤ ENNReal.ofReal C * ‖(trivializationAt E (fun x : X => TangentSpace I x) p).symmL ℝ p v‖ₑ := by
  have h : ∀ᶠ y in 𝓝 p, ∀ v : E,
      ‖mfderiv[range I] (extChartAt I p).symm (extChartAt I p y) v‖ₑ ≤
        ENNReal.ofReal C * ‖(trivializationAt E (fun x : X => TangentSpace I x) p).symmL ℝ p v‖ₑ := by
    filter_upwards [eventually_norm_symmL_trivializationAt_comp_self_lt E
      (fun x : X => TangentSpace I x) p hc, chart_source_mem_nhds H p] with y hy hs
    intro v
    have hb : p ∈ (trivializationAt E (fun x : X => TangentSpace I x) p).baseSet := FiberBundle.mem_baseSet_trivializationAt' p
    let T := ((trivializationAt E (fun x : X => TangentSpace I x) p).symmL ℝ y) ∘L ((trivializationAt E (fun x : X => TangentSpace I x) p).continuousLinearMapAt ℝ p)
    have A := T.le_opENorm ((trivializationAt E (fun x : X => TangentSpace I x) p).symmL ℝ p v)
    have B : ‖T‖ₑ ≤ ENNReal.ofReal C := by rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal hy.le
    refine le_trans ?_ (A.trans (mul_le_mul_of_nonneg_right B zero_le))
    simp only [T, ContinuousLinearMap.comp_apply, (trivializationAt E (fun x : X => TangentSpace I x) p).continuousLinearMapAt_symmL hb]
    rw [TangentBundle.symmL_trivializationAt hs]
    have eq : (extChartAt I p).symm (extChartAt I p y) = y :=
      (extChartAt I p).left_inv (by simpa using hs)
    let a : E := mfderiv[range I] (extChartAt I p).symm (extChartAt I p y) v
    exact (congrArg (fun z : X => ‖(show TangentSpace I z from a)‖ₑ) eq).le
  have e : 𝓝 p = 𝓝 ((extChartAt I p).symm (extChartAt I p p)) := by simp
  rw [e] at h
  have A : ContinuousAt (extChartAt I p).symm (extChartAt I p p) := continuousAt_extChartAt_symm _
  filter_upwards [nhdsWithin_le_nhds (A.preimage_mem_nhds h), extChartAt_target_mem_nhdsWithin p]
    with z hz ht
  simp only [mem_preimage, mem_ofPred_eq] at hz
  convert! hz using 3 <;> rw [(extChartAt I p).right_inv ht]

set_option maxHeartbeats 600000 in
lemma upper_dist (p : X) {C : ℝ} (hc : 1 < C) :
    ∃ U ∈ 𝓝 p, ∀ x ∈ U, ∀ y ∈ U,
      dist x y ≤ C * ‖(trivializationAt E (fun x : X => TangentSpace I x) p).symmL ℝ p (extChartAt I p y - extChartAt I p x)‖ := by
  have hC := upper_diff (I:=I) p hc
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhdsWithin_iff.mp
    (inter_mem (extChartAt_target_mem_nhdsWithin (I:=I) p) hC)
  have A : (extChartAt I p) ⁻¹' (ball (extChartAt I p p) r ∩ range I) ∈ 𝓝 p := by
    apply extChartAt_preimage_mem_nhds_of_mem_nhdsWithin (by simp)
    rw [inter_comm]
    exact inter_mem_nhdsWithin _ (ball_mem_nhds _ hr)
  refine ⟨_,inter_mem A (chart_source_mem_nhds H p),?_⟩
  rintro x ⟨hx,hxs⟩ y ⟨hy,hys⟩
  let η := ContinuousAffineMap.lineMap (R := ℝ) (extChartAt I p x) (extChartAt I p y)
  let γ := (extChartAt I p).symm ∘ η
  have he : MapsTo η (Icc 0 1) (ball (extChartAt I p p) r ∩ range I) := by
    simp only [mapsTo_iff_image_subset,η,ContinuousAffineMap.coe_lineMap_eq,← segment_eq_image_lineMap]
    exact ((convex_ball _ _).inter I.convex_range).segment_subset hx hy
  have hm : MapsTo η (Icc 0 1) (extChartAt I p).target := fun t ht => (hr' (he ht)).1
  have hs : CMDiff[Icc 0 1] 1 η := by
    apply ContMDiff.contMDiffOn
    rw [contMDiff_iff_contDiff]
    exact ContinuousAffineMap.contDiff _
  have hh : riemannianEDist I x y ≤ pathELength I γ 0 1 := by
    apply riemannianEDist_le_pathELength _ _ _ zero_le_one
    · exact (contMDiffOn_extChartAt_symm p).comp hs hm
    · simp [γ,η,ContinuousAffineMap.coe_lineMap_eq,hxs]
    · simp [γ,η,ContinuousAffineMap.coe_lineMap_eq,hys]
  have pc : 0 ≤ C := by linarith
  rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg pc (norm_nonneg _)), ← edist_dist,
    IsRiemannianManifold.out (I:=I), ENNReal.ofReal_mul pc,ofReal_norm]
  apply hh.trans
  rw [pathELength_eq_lintegral_mfderivWithin_Icc]
  refine le_trans (b := ∫⁻ _ : ℝ in Icc 0 1, ENNReal.ofReal C *
    ‖(trivializationAt E (fun x : X => TangentSpace I x) p).symmL ℝ p (extChartAt I p y - extChartAt I p x)‖ₑ) ?_ (by simp)
  apply setLIntegral_mono' measurableSet_Icc
  intro t ht
  have eq : mfderiv[Icc 0 1] γ t =
      (mfderiv[range I] (extChartAt I p).symm (η t)) ∘L (mfderiv[Icc 0 1] η t) := by
    apply mfderivWithin_comp
    · exact mdifferentiableWithinAt_extChartAt_symm (hm ht)
    · exact hs.mdifferentiableOn one_ne_zero t ht
    · exact hm.mono_right (extChartAt_target_subset_range p)
    · rw [uniqueMDiffWithinAt_iff_uniqueDiffWithinAt]
      exact uniqueDiffOn_Icc zero_lt_one t ht
  have dh : mfderiv[Icc 0 1] η t 1 = extChartAt I p y - extChartAt I p x := by
    rw [mfderivWithin_eq_fderivWithin, fderivWithin_eq_fderiv
      (uniqueDiffOn_Icc zero_lt_one _ ht) (ContinuousAffineMap.differentiableAt _)]
    change fderiv ℝ (ContinuousAffineMap.lineMap (R:=ℝ) (extChartAt I p x) (extChartAt I p y)) t (1:ℝ) = _
    simp
  have de : mfderiv[Icc 0 1] γ t 1 =
      (mfderiv[range I] (extChartAt I p).symm (η t)) (mfderiv[Icc 0 1] η t 1) := congr($eq 1)
  rw [de,dh]
  exact (hr' (he ht)).2 _

set_option maxHeartbeats 600000 in
lemma lower_dist (p : X) {C : ℝ} (hc : 1 < C) :
    ∀ᶠ y in 𝓝 p, ‖(trivializationAt E (fun x : X => TangentSpace I x) p).symmL ℝ p (extChartAt I p y - extChartAt I p p)‖ ≤ C * dist p y := by
  obtain ⟨r,hr,hU⟩ := Metric.mem_nhds_iff.mp (inter_mem
    (eventually_norm_symmL_trivializationAt_self_comp_lt E (fun x : X => TangentSpace I x) p hc)
    (chart_source_mem_nhds H p))
  filter_upwards [ball_mem_nhds p hr] with y hy
  rw [mem_ball, dist_comm] at hy
  have pc : 0 < C := by linarith
  apply le_of_forall_gt_imp_ge_of_dense
  intro b hb
  obtain ⟨a,ha,ha'⟩ := exists_between (lt_min hy ((lt_div_iff₀' pc).mpr hb))
  have he : riemannianEDist I p y < ENNReal.ofReal a := by
    rw [← IsRiemannianManifold.out,edist_dist]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg dist_nonneg).mpr ha
  obtain ⟨γ,hp,hx,hsm,hlen,-⟩ :=
    exists_lt_locally_constant_of_riemannianEDist_lt he (zero_lt_one (α:=ℝ))
  have hγ : ∀ t ∈ Icc (0:ℝ) 1, γ t ∈ ball p r := by
    intro t ht
    rw [mem_ball,dist_comm,← ENNReal.ofReal_lt_ofReal_iff hr,← edist_dist,
      IsRiemannianManifold.out (I:=I)]
    exact (riemannianEDist_le_pathELength hsm.contMDiffOn hp rfl ht.1).trans_lt
      ((pathELength_mono le_rfl ht.2).trans_lt (hlen.trans_le
        (ENNReal.ofReal_le_ofReal (le_of_lt (lt_min_iff.mp ha').1))))
  let f := (extChartAt I p) ∘ γ
  have hf : CMDiff[Icc 0 1] 1 f :=
    contMDiffOn_extChartAt.comp (I' := I) (t := (chartAt H p).source)
      hsm.contMDiffOn (fun t ht => (hU (hγ t ht)).2)
  have df := contMDiffOn_iff_contDiffOn.mp hf
  let T := (trivializationAt E (fun x : X => TangentSpace I x) p).symmL ℝ p
  have dt : ContDiffOn ℝ 1 (T ∘ f) (Icc 0 1) := T.contDiff.comp_contDiffOn df
  rw [← ENNReal.ofReal_le_ofReal_iff (by linarith [mul_nonneg pc.le (dist_nonneg (x:=p) (y:=y))] : 0 ≤ b),
    ofReal_norm]
  calc
    _ = ‖(T ∘ f) 1 - (T ∘ f) 0‖ₑ := by simp [T,f,hp,hx]
    _ ≤ ∫⁻ t in Icc 0 1, ‖derivWithin (T ∘ f) (Icc 0 1) t‖ₑ :=
      enorm_sub_le_lintegral_derivWithin_Icc_of_contDiffOn_Icc dt zero_le_one
    _ ≤ ENNReal.ofReal C * pathELength I γ 0 1 := by
      rw [pathELength_eq_lintegral_mfderivWithin_Icc, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      apply setLIntegral_mono' measurableSet_Icc
      intro t ht
      obtain ⟨htc,hts⟩ := hU (hγ t ht)
      have eq : mfderiv[Icc 0 1] f t =
          (mfderiv% (extChartAt I p) (γ t)) ∘L (mfderiv[Icc 0 1] γ t) := by
        apply mfderiv_comp_mfderivWithin
        · exact mdifferentiableAt_extChartAt hts
        · exact (hsm.mdifferentiable one_ne_zero).mdifferentiableOn _ ht
        · rw [uniqueMDiffWithinAt_iff_uniqueDiffWithinAt]
          exact uniqueDiffOn_Icc zero_lt_one _ ht
      rw [← fderivWithin_derivWithin, fderiv_comp_fderivWithin _ T.differentiableAt
        (df.differentiableOn one_ne_zero _ ht) (uniqueDiffOn_Icc zero_lt_one _ ht),
        T.fderiv, ← mfderivWithin_eq_fderivWithin,eq, ← TangentBundle.continuousLinearMapAt_trivializationAt hts]
      let D := T ∘L ((trivializationAt E (fun x : X => TangentSpace I x) p).continuousLinearMapAt ℝ (γ t))
      refine (D.le_opENorm (mfderiv[Icc 0 1] γ t 1)).trans ?_
      gcongr
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal htc.le
    _ ≤ ENNReal.ofReal C * ENNReal.ofReal a := by gcongr
    _ ≤ _ := by
      rw [← ENNReal.ofReal_mul pc.le]
      exact ENNReal.ofReal_le_ofReal ((lt_div_iff₀' pc).mp (lt_min_iff.mp ha').2).le

end Riem

abbrev V (n : ℕ) := EuclideanSpace ℝ (Fin n)
variable {n : ℕ}

lemma sinh_bnd {x : ℝ} (_hx : 0 ≤ x) : sinh x ≤ x * exp x := by
  have A := mul_le_mul_of_nonneg_right (add_one_le_exp (-x-x)) (exp_pos x).le
  rw [← exp_add,sub_add_cancel] at A
  rw [sinh_eq]
  linarith

lemma cosh_diff (a b : ℝ) :
    cosh a - cosh b = 2 * sinh ((a+b)/2) * sinh ((a-b)/2) := by
  have h := cosh_add ((a+b)/2) ((a-b)/2)
  have k := cosh_sub ((a+b)/2) ((a-b)/2)
  rw [show (a+b)/2 + (a-b)/2 = a by ring] at h
  rw [show (a+b)/2 - (a-b)/2 = b by ring] at k
  linarith

lemma cosh_gap {a b : ℝ} (hb : 0 ≤ b) (ha : b ≤ a) :
    (a+b) * (a-b) ≤ 2 * (cosh a - cosh b) := by
  rw [cosh_diff]
  linarith only [mul_le_mul (self_le_sinh_iff.mpr (show 0 ≤ (a+b)/2 by linarith))
    (self_le_sinh_iff.mpr (show 0 ≤ (a-b)/2 by linarith)) (by linarith)
    (sinh_nonneg_iff.mpr (by linarith))]

lemma cosh_gap' {a b : ℝ} (h : b ≤ a) (ha : a ≤ 4) (hb : 0 ≤ b) :
    2 * (cosh a - cosh b) ≤ (a+b)*(a-b)*exp 4 := by
  rw [cosh_diff]
  have e : exp ((a+b)/2) * exp ((a-b)/2) ≤ exp 4 := by
    rw [← exp_add,exp_le_exp]; linarith
  have t := mul_le_mul (sinh_bnd (show 0 ≤ (a+b)/2 by linarith))
    (sinh_bnd (show 0 ≤ (a-b)/2 by linarith)) (sinh_nonneg_iff.mpr (by linarith))
    (mul_nonneg (by linarith) (exp_pos _).le)
  linarith only [t, mul_le_mul_of_nonneg_left e (show 0 ≤ (a+b)*(a-b) from
    mul_nonneg (by linarith) (by linarith))]

lemma tiny_angle {h c D k : ℝ} (hh : 0 < h) (hc : 0 ≤ c) (hd : c ≤ h*D)
    (he : cosh c = law h h k) :
    1 - (D * exp (h*D/2))^2/2 ≤ k := by
  have hd' := nonneg_of_mul_nonneg_right (hc.trans hd) hh
  have hs := sinh_bnd (show 0 ≤ h*D/2 by positivity)
  have hl : cosh c ≤ cosh (h*D) :=
    cosh_strictMonoOn.monotoneOn hc (hc.trans hd) hd
  have t := cosh_diff (h*D) 0
  rw [add_zero,sub_zero,cosh_zero] at t
  have hh' := self_le_sinh_iff.mpr hh.le
  have ht := pow_le_pow_left₀ (sinh_nonneg_iff.mpr (show 0 ≤ h*D/2 by positivity)) hs 2
  unfold law at he
  apply le_of_mul_le_mul_left _ (pow_pos (sinh_pos_iff.mpr hh) 2)
  linarith only [t,hl,he,ht,cosh_sq h,
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hh.le hh' 2) (sq_nonneg (D * exp (h*D/2)))]

def Flat (p : X) (n : ℕ) : Prop :=
  ∃ (F : X → V n) (N : V n), ‖N‖ = 1 ∧ (∀ y, 0 ≤ ⟪N, F y⟫) ∧
    (∀ C : ℝ, 1 < C → ∀ᶠ y in 𝓝 p, ‖F y‖ ≤ C * dist p y) ∧
    ∀ C : ℝ, 1 < C → ∃ U ∈ 𝓝 p, ∀ x ∈ U, ∀ y ∈ U, dist x y ≤ C * ‖F y - F x‖

lemma normal_exists [NeZero n] (A : V n ≃L[ℝ] V n) :
    ∃ N : V n, ‖N‖ = 1 ∧ ∀ v : V n, 0 ≤ v (0 : Fin n) → 0 ≤ ⟪N, A v⟫ := by
  let f : V n →L[ℝ] ℝ := (EuclideanSpace.proj 0).comp A.symm.toContinuousLinearMap
  let w := (InnerProductSpace.toDual ℝ (V n)).symm f
  have e (v : V n) : ⟪w, A v⟫ = v 0 := by
    rw [← InnerProductSpace.toDual_apply_apply]
    simp [w,f]
  have hw : w ≠ 0 := by
    intro h
    have := e (EuclideanSpace.single 0 (1:ℝ))
    simp [h] at this
  refine ⟨‖w‖⁻¹ • w, by rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)],?_⟩
  intro v hv
  rw [real_inner_smul_left,e]
  exact mul_nonneg (by positivity) hv

set_option maxHeartbeats 600000 in
lemma flat_boundary [NeZero n] [ChartedSpace (EuclideanHalfSpace n) X]
    [RiemannianBundle (fun x : X => TangentSpace (𝓡∂ n) x)] [IsRiemannianManifold (𝓡∂ n) X]
    [IsManifold (𝓡∂ n) 1 X]
    [IsContinuousRiemannianBundle (V n) (fun x : X => TangentSpace (𝓡∂ n) x)]
    {p : X} (hp : p ∈ manifoldBoundary n X) : Flat p n := by
  let T := trivializationAt (V n) (fun x : X => TangentSpace (𝓡∂ n) x) p
  have hT : p ∈ T.baseSet := FiberBundle.mem_baseSet_trivializationAt' p
  let B := T.continuousLinearEquivAt ℝ p hT
  let : FiniteDimensional ℝ (TangentSpace (𝓡∂ n) p) := B.symm.toLinearEquiv.finiteDimensional
  have dim : Module.finrank ℝ (TangentSpace (𝓡∂ n) p) = n :=
    B.toLinearEquiv.finrank_eq.trans finrank_euclideanSpace_fin
  let J := ((stdOrthonormalBasis ℝ (TangentSpace (𝓡∂ n) p)).reindex (finCongr dim)).repr
  let A : V n ≃L[ℝ] V n := B.symm.trans J.toContinuousLinearEquiv
  have e (v : V n) : ‖A v‖ = ‖T.symmL ℝ p v‖ := by
    change ‖J (B.symm v)‖ = _
    rw [J.norm_map, T.symmL_apply hT]
    rfl
  obtain ⟨N,hN,hA⟩ := normal_exists A
  let f := extChartAt (𝓡∂ n) p
  refine ⟨fun y => A (f y - f p), N,hN,?_,?_,?_⟩
  · intro y
    apply hA
    change f p ∈ frontier (range (𝓡∂ n)) at hp
    rw [frontier_range_modelWithCornersEuclideanHalfSpace] at hp
    have hy : f y ∈ range (𝓡∂ n) := ⟨chartAt (EuclideanHalfSpace n) p y,rfl⟩
    rw [range_modelWithCornersEuclideanHalfSpace] at hy
    exact sub_nonneg.mpr ((show 0 = f p 0 from hp).symm.le.trans hy)
  · intro C hc
    simp only [e]
    exact lower_dist (I:=𝓡∂ n) p hc
  · intro C hc
    obtain ⟨U,hU,H⟩ := upper_dist (I:=𝓡∂ n) p hc
    refine ⟨U,hU,?_⟩
    intro x hx y hy
    rw [← map_sub,sub_sub_sub_cancel_right,e]
    exact H x hx y hy


def Hinge (p : X) (n : ℕ) : Prop :=
  ∃ (v : X → V n) (N : V n), ‖N‖ = 1 ∧ (∀ x, ‖v x‖ ≤ 1) ∧
    (∀ x, 0 ≤ ⟪N, v x⟫) ∧
    ∀ x y, cosh (dist x y) ≤ law (dist p x) (dist p y) (1 - ‖v y - v x‖^2/2)

set_option maxHeartbeats 600000 in
lemma make_hinge [CompactSpace X] (g : Segments X) (c : CurvatureGEMinusOneAndConvexBdry
    (@dist X _)) {p : X} (hf : Flat p n) : Hinge p n := by
  obtain ⟨F,N,hN,hF,lower,upper⟩ := hf
  obtain ⟨r,hr,hs⟩ := short_exists c
  let l := Ultrafilter.of (𝓝[>] (0:ℝ))
  let L : Filter ℝ := l
  have hl : L ≤ 𝓝[>] (0:ℝ) := Ultrafilter.of_le _
  have h0 : Tendsto (fun h => h) L (𝓝 (0:ℝ)) := hl.trans nhdsWithin_le_nhds
  have hp : ∀ᶠ h in L, 0 < h := hl self_mem_nhdsWithin
  have : L.NeBot := l.neBot
  have ce : ∀ (x : X) (h : ℝ), ∃ u, 0 < h → Cut p x u h := by
    intro x h
    by_cases hh : 0 < h
    · exact (cut_exists g p x hh).imp fun _ hu _ => hu
    · exact ⟨p,fun e => (hh e).elim⟩
  choose u hu using ce
  have tu (x : X) : Tendsto (u x) L (𝓝 p) := by
    rw [Metric.tendsto_nhds]
    intro ε he
    filter_upwards [hp,h0.eventually (gt_mem_nhds he)] with h hh he'
    rw [dist_comm,(hu x h hh).1]
    exact lt_of_le_of_lt (min_le_left _ _) he'
  let f (x : X) (h : ℝ) := h⁻¹ • F (u x h)
  have hb (x : X) (C : ℝ) (hc : 1 < C) : ∀ᶠ h in L, ‖f x h‖ ≤ C := by
    filter_upwards [hp,(tu x).eventually (lower C hc)] with h hh he
    dsimp only [f]
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hh),
      inv_mul_le_iff₀ hh,mul_comm]
    exact he.trans (mul_le_mul_of_nonneg_left
      ((hu x h hh).1.le.trans (min_le_left _ _)) (by linarith))
  have t (x : X) : ∃ w, Tendsto (f x) L (𝓝 w) := by
    have ht : ∀ᶠ h in L, f x h ∈ closedBall (0:V n) 2 := by
      simpa only [mem_closedBall,dist_zero_right] using hb x 2 one_lt_two
    obtain ⟨w,_,hw⟩ := (isCompact_closedBall (0:V n) 2).ultrafilter_le_nhds
      (l.map (f x)) (le_principal_iff.mpr ht)
    exact ⟨w,hw⟩
  choose v hv using t
  refine ⟨v,N,hN,?_,?_,?_⟩
  · intro x
    exact le_of_forall_gt_imp_ge_of_dense fun C hc =>
      le_of_tendsto (hv x).norm (hb x C hc)
  · intro x
    apply ge_of_tendsto ((tendsto_const_nhds (x:=N)).inner (𝕜:=ℝ) (hv x))
    filter_upwards [hp] with h hh
    dsimp [f]
    rw [real_inner_smul_right]
    exact mul_nonneg (inv_pos.mpr hh).le (hF _)
  intro x y
  rcases (dist_nonneg (x:=p) (y:=x)).eq_or_lt with e|hx
  · obtain rfl := dist_eq_zero.mp e.symm
    simp [law]
  rcases (dist_nonneg (x:=p) (y:=y)).eq_or_lt with e|hy
  · obtain rfl := dist_eq_zero.mp e.symm
    simp [law,dist_comm]
  suffices ∀ C : ℝ, 1 < C → cosh (dist x y) ≤
      law (dist p x) (dist p y) (1 - (C * ‖v y - v x‖)^2/2) by
    have H : Continuous (fun C : ℝ => law (dist p x) (dist p y)
        (1 - (C * ‖v y - v x‖)^2/2)) := by unfold law; fun_prop
    simpa only [one_mul] using ge_of_tendsto (H.continuousWithinAt (x:=1) (s:=Ioi 1))
      (eventually_mem_nhdsWithin.mono (fun C hC => this C hC))
  intro C hc
  obtain ⟨U,hU,h⟩ := upper C hc
  let D (a : ℝ) := C * ‖f y a - f x a‖
  have td : Tendsto D L (𝓝 (C * ‖v y - v x‖)) :=
    tendsto_const_nhds.mul ((hv y).sub (hv x)).norm
  have te : Tendsto (fun a => exp (a*D a/2)) L (𝓝 1) := by
    simpa using ((h0.mul td).div_const 2).rexp
  have tf : Tendsto (fun a => law (dist p x) (dist p y) (1 - (D a * exp (a*D a/2))^2/2)) L
      (𝓝 (law (dist p x) (dist p y) (1 - (C * ‖v y - v x‖)^2/2))) := by
    unfold law
    have A := (td.mul te).pow 2
    rw [mul_one] at A
    exact tendsto_const_nhds.sub (tendsto_const_nhds.mul (tendsto_const_nhds.sub (A.div_const 2)))
  apply ge_of_tendsto tf
  filter_upwards [hp,h0.eventually (gt_mem_nhds hr),h0.eventually (gt_mem_nhds hx),
    h0.eventually (gt_mem_nhds hy),(tu x) hU,(tu y) hU] with a ha har hax hay hux huy
  have cx := hu x a ha
  have cy := hu y a ha
  have ex := cx.1.trans (min_eq_left (le_of_lt hax))
  have ey := cy.1.trans (min_eq_left (le_of_lt hay))
  obtain ⟨k,hk,ek⟩ := law_angle (cx.pos ha hx) (cy.pos ha hy)
  refine (global_compare ha (hs a ha (le_of_lt har)) g _ p x y _ _ k hk le_rfl cx cy ek).trans ?_
  rw [ex,ey] at ek
  have hD : dist (u x a) (u y a) ≤ a * D a := by
    refine (h _ hux _ huy).trans_eq ?_
    dsimp [D,f]
    rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ha)]
    field_simp
  unfold law
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left (tiny_angle ha dist_nonneg hD ek)
    (mul_pos (sinh_pos_iff.mpr hx) (sinh_pos_iff.mpr hy)).le) _

lemma vector_limit {ι : Type} {l : Ultrafilter ι} (f : ι → V n)
    (hf : ∀ᶠ i in (l : Filter ι), ‖f i‖ ≤ 1) :
    ∃ w, ‖w‖ ≤ 1 ∧ Tendsto f l (𝓝 w) := by
  have ht : ∀ᶠ i in (l : Filter ι), f i ∈ closedBall (0:V n) 1 := by simpa using hf
  obtain ⟨w,h,hw⟩ := (isCompact_closedBall (0:V n) 1).ultrafilter_le_nhds
    (l.map f) (le_principal_iff.mpr ht)
  exact ⟨w,by simpa using h,hw⟩

def Frame (δ : ℝ) (u v : Fin n → V n) (N : V n) : Prop :=
  ‖N‖ = 1 ∧ (∀ i, ‖u i‖ ≤ 1 ∧ ‖v i‖ ≤ 1 ∧ 0 ≤ ⟪N,u i⟫ ∧ 0 ≤ ⟪N,v i⟫ ∧
    ⟪u i,v i⟫ ≤ -1 + δ) ∧
    ∀ i j, i < j → ⟪u j,u i⟫ ≤ δ ∧ ⟪u j,v i⟫ ≤ δ

set_option maxHeartbeats 600000 in
lemma no_frame (n : ℕ) : ∃ δ : ℝ, 0 < δ ∧ ∀ (u v : Fin n → V n) N, ¬ Frame δ u v N := by
  by_contra! contra
  let l := Ultrafilter.of (𝓝[>] (0:ℝ))
  have hl : (l : Filter ℝ) ≤ 𝓝[>] (0:ℝ) := Ultrafilter.of_le _
  have h0 : Tendsto (fun h => h) l (𝓝 (0:ℝ)) := hl.trans nhdsWithin_le_nhds
  have hp : ∀ᶠ h in (l : Filter ℝ), 0 < h := hl self_mem_nhdsWithin
  have A : ∀ h, ∃ u v : Fin n → V n, ∃ N, 0 < h → Frame h u v N := by
    intro h
    by_cases hh : 0 < h
    · obtain ⟨u,v,N,H⟩ := contra h hh
      exact ⟨u,v,N,fun _ => H⟩
    · exact ⟨0,0,0,fun h' => (hh h').elim⟩
  choose a b M H using A
  obtain ⟨N,_,tN⟩ := vector_limit M (hp.mono fun h hh => (H h hh).1.le)
  choose u hu tu using fun i => vector_limit (fun h => a h i)
    (hp.mono fun h hh => ((H h hh).2.1 i).1)
  choose v hv tv using fun i => vector_limit (fun h => b h i)
    (hp.mono fun h hh => ((H h hh).2.1 i).2.1)
  have hN : ‖N‖ = 1 := tendsto_nhds_unique tN.norm
    (tendsto_const_nhds.congr' (hp.mono fun h hh => (H h hh).1.symm))
  have norm (i) : ‖u i‖ = 1 ∧ v i = -u i := by
    have hi : ⟪u i,v i⟫ ≤ -1 + 0 := le_of_tendsto_of_tendsto
      ((tu i).inner (𝕜:=ℝ) (tv i)) (tendsto_const_nhds.add h0)
      (hp.mono fun h hh => ((H h hh).2.1 i).2.2.2.2)
    have he := (abs_le.mp (abs_real_inner_le_norm (u i) (v i))).1
    have eq : ‖u i‖ = 1 := by nlinarith [hu i,hv i,norm_nonneg (u i)]
    refine ⟨eq,?_⟩
    apply eq_neg_of_add_eq_zero_left
    rw [add_comm, ← norm_eq_zero]
    nlinarith [norm_add_sq_real (u i) (v i),hv i,norm_nonneg (v i)]
  have ort (i) (w : V n) (h : ⟪w,u i⟫ ≤ 0) (h' : ⟪w,v i⟫ ≤ 0) :
      ⟪w,u i⟫ = 0 := by
    rw [(norm i).2,inner_neg_right] at h'
    linarith
  have on (i) : ⟪N,u i⟫ = 0 := by
    have h : 0 ≤ ⟪N,u i⟫ := ge_of_tendsto (tN.inner (tu i))
      (hp.mono fun h hh => ((H h hh).2.1 i).2.2.1)
    have h' : 0 ≤ ⟪N,v i⟫ := ge_of_tendsto (tN.inner (tv i))
      (hp.mono fun h hh => ((H h hh).2.1 i).2.2.2.1)
    rw [(norm i).2,inner_neg_right] at h'
    linarith
  have ou (i j) (h : i < j) : ⟪u j,u i⟫ = 0 :=
    ort i _ (le_of_tendsto_of_tendsto ((tu j).inner (tu i)) h0
      (hp.mono fun d hd => ((H d hd).2.2 i j h).1))
      (le_of_tendsto_of_tendsto ((tu j).inner (tv i)) h0
      (hp.mono fun d hd => ((H d hd).2.2 i j h).2))
  have ho : Orthonormal ℝ (Fin.cons N u : Fin (n+1) → V n) := by
    constructor
    · intro i
      cases i using Fin.cases with
      | zero => exact hN
      | succ i => exact (norm i).1
    · intro i j hij
      cases i using Fin.cases <;> cases j using Fin.cases <;> simp at hij ⊢
      · exact on _
      · rw [real_inner_comm]; exact on _
      · rcases lt_or_gt_of_ne hij with h|h
        · rw [real_inner_comm]; exact ou _ _ h
        · exact ou _ _ h
  have h := ho.linearIndependent.fintype_card_le_finrank
  simp [V] at h


-- 将角比较转化为三角形余量与内积的定量估计。
lemma law_inner {a b c : ℝ} {u v : V n} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1)
    (h : cosh c ≤ law a b (1 - ‖v-u‖^2/2)) : cosh c ≤ law a b ⟪u,v⟫ := by
  have he : ⟪u,v⟫ ≤ 1 - ‖v-u‖^2/2 := by
    rw [norm_sub_sq_real, real_inner_comm v u]
    nlinarith [norm_nonneg u,norm_nonneg v]
  unfold law at *
  exact h.trans (sub_le_sub_left (mul_le_mul_of_nonneg_left he
    (mul_nonneg (sinh_nonneg_iff.mpr ha) (sinh_nonneg_iff.mpr hb))) _)

lemma small_angle {a b c τ t : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 2)
    (hc : b-a ≤ c) (ht : 0 < τ) (ht' : τ ≤ 1) (hn : 0 ≤ t) (he : exp 2 * t ≤ τ)
    (H : cosh c ≤ law a b (1 - t^2/2)) : c ≤ b-a + τ*a := by
  have h₁ : sinh a ≤ a*exp 2 := (sinh_bnd ha).trans
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (hab.trans hb)) ha)
  have h₂ : sinh b ≤ b*exp 2 := (sinh_bnd (ha.trans hab)).trans
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hb) (ha.trans hab))
  have h₃ := mul_le_mul h₁ h₂ (sinh_nonneg_iff.mpr (ha.trans hab)) (by positivity)
  have h₄ := cosh_gap (sub_nonneg.mpr hab) hc
  rw [cosh_sub] at h₄
  unfold law at H
  have h₅ : (c+(b-a))*(c-(b-a)) ≤ τ*b*(τ*a) := by
    linarith only [h₄,H,mul_le_mul_of_nonneg_right h₃ (sq_nonneg t),
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) he 2)
        (mul_nonneg ha (ha.trans hab))]
  by_contra! h
  have h₆ : τ*b ≤ c+(b-a) := by nlinarith
  apply h₅.not_gt
  exact (mul_le_mul_of_nonneg_right h₆ (mul_nonneg ht.le ha)).trans_lt
    (mul_lt_mul_of_pos_left (by linarith) (by nlinarith))

lemma opposite {a b c τ δ k : ℝ} (ha : 0 < a) (hb : a ≤ b) (hB : a+b ≤ 4)
    (hc : 0 ≤ c) (hc' : c ≤ a+b) (ht : 0 < τ) (he : 4*τ*exp 4 ≤ δ)
    (h : a+b-c ≤ 2*τ*a) (H : cosh c ≤ law a b k) : k ≤ -1 + δ := by
  have t := cosh_gap' hc' hB hc
  have m := mul_le_mul (show a+b+c ≤ 4*b by linarith) h (by linarith) (by linarith)
  rw [cosh_add] at t
  unfold law at H
  have h' : a*b ≤ sinh a * sinh b :=
    mul_le_mul (self_le_sinh_iff.mpr ha.le) (self_le_sinh_iff.mpr (ha.le.trans hb))
      (ha.le.trans hb) (sinh_pos_iff.mpr ha).le
  apply le_of_mul_le_mul_left _ (mul_pos (sinh_pos_iff.mpr ha) (sinh_pos_iff.mpr (ha.trans_le hb)))
  linarith only [t,H,mul_le_mul_of_nonneg_right m (exp_pos 4).le,
    mul_le_mul_of_nonneg_right he (mul_pos ha (ha.trans_le hb)).le,
    mul_le_mul_of_nonneg_right h' (show 0 ≤ δ from le_trans (by positivity) he)]

lemma transverse {a b c τ δ k : ℝ} (ha : 0 < a) (hb : 0 < b) (hB : a ≤ 2) (hm : b ≤ 2)
    (hc : 0 ≤ c) (ht : 0 < τ) (he : 4*τ*exp 4 ≤ δ)
    (hs : b ≤ τ*a) (h : a-c ≤ τ*b) (H : cosh c ≤ law a b k) : k ≤ δ := by
  have le : a*b ≤ sinh a * sinh b :=
    mul_le_mul (self_le_sinh_iff.mpr ha.le) (self_le_sinh_iff.mpr hb.le)
      hb.le (sinh_pos_iff.mpr ha).le
  have hd : 0 ≤ δ := le_trans (by positivity) he
  have g : cosh a - cosh c ≤ a*(τ*b)*exp 4 := by
    rcases le_total c a with e|e
    · have t := cosh_gap' e (by linarith) hc
      have m := mul_le_mul (show a+c ≤ 2*a by linarith) h (by linarith) (by linarith)
      linarith only [t,mul_le_mul_of_nonneg_right m (exp_pos 4).le]
    · exact (sub_nonpos.mpr (cosh_strictMonoOn.monotoneOn ha.le hc e)).trans (by positivity)
  have t : 2*(cosh b - 1) ≤ b*b*exp 2 := by
    have z := cosh_diff b 0
    rw [cosh_zero,add_zero,sub_zero] at z
    have l := sinh_bnd (show 0 ≤ b/2 by positivity)
    have m := exp_le_exp.mpr (show b/2 ≤ 1 by linarith)
    have u := pow_le_pow_left₀ (sinh_nonneg_iff.mpr (show 0 ≤ b/2 by positivity))
      (l.trans (mul_le_mul_of_nonneg_left m (by positivity))) 2
    rw [show exp 2 = exp 1 * exp 1 by rw [← exp_add]; norm_num]
    linarith only [z,u]
  have ca : cosh a ≤ exp 2 := by
    linarith [cosh_add_sinh a,sinh_pos_iff.mpr ha,exp_le_exp.mpr hB]
  have m := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs hb.le) (exp_pos 4).le
  have q : exp 2 * exp 2 = exp 4 := by rw [← exp_add]; norm_num
  have r : 2*cosh a*(cosh b-1) ≤ b*b*exp 4 := by
    rw [← q]
    linarith only [mul_le_mul ca t (show 0 ≤ 2 * (cosh b-1) by linarith [one_le_cosh b])
      (exp_pos 2).le]
  unfold law at H
  apply le_of_mul_le_mul_left _ (mul_pos (sinh_pos_iff.mpr ha) (sinh_pos_iff.mpr hb))
  linarith only [H,r,m,g,mul_le_mul_of_nonneg_right le hd,
    mul_le_mul_of_nonneg_right he (mul_pos ha hb).le,
    show 0 ≤ a*τ*b*exp 4 by positivity]

structure Model (X : Type) [MetricSpace X] (n : ℕ) (S : Set X) where
  v : X → X → V n
  N : X → V n
  unit : ∀ p ∈ S, ‖N p‖ = 1
  bound : ∀ p ∈ S, ∀ x, ‖v p x‖ ≤ 1
  half : ∀ p ∈ S, ∀ x, 0 ≤ ⟪N p,v p x⟫
  cmp : ∀ p ∈ S, ∀ x y, cosh (dist x y) ≤
    law (dist p x) (dist p y) (1 - ‖v p y - v p x‖^2/2)

variable {S : Set X}

lemma Model.ip (m : Model X n S) (p : X) (hp : p ∈ S) (x y : X) :
    cosh (dist x y) ≤ law (dist p x) (dist p y) ⟪m.v p x,m.v p y⟫ :=
  law_inner dist_nonneg dist_nonneg (m.bound p hp x) (m.bound p hp y) (m.cmp p hp x y)

def Cone (X : Type) [MetricSpace X] (S : Set X) (K : ℕ) (t : ℝ) : Prop :=
  ∀ p ∈ S, ∃ f : X → Fin K, ∀ x y, f x = f y → dist p x ≤ dist p y → dist p y ≤ 2 →
    dist x y ≤ dist p y - dist p x + t * dist p x

lemma colors (n : ℕ) {t : ℝ} (ht : 0 < t) (hl : t ≤ 1) :
    ∃ K > 0, ∀ {X : Type} [MetricSpace X] {S : Set X}, Model X n S → Cone X S K t := by
  classical
  obtain ⟨A,hA,fin,cov⟩ := (isCompact_closedBall (0:V n) 1).finite_cover_balls
    (show 0 < t / exp 2 / 2 by positivity)
  let := fin.fintype
  have choice : ∀ x ∈ closedBall (0:V n) 1, ∃ i : A, dist x i.val < t / exp 2 / 2 := by
    intro x hx
    obtain ⟨i,hi,hh⟩ := mem_iUnion₂.mp (cov hx)
    exact ⟨⟨i,hi⟩,hh⟩
  obtain ⟨i,hi⟩ := choice 0 (by simp)
  have : Nonempty A := ⟨i⟩
  choose! f hf using choice
  refine ⟨Fintype.card A,Fintype.card_pos,?_⟩
  intro X inst S m p hp
  refine ⟨fun x => Fintype.equivFin A (f (m.v p x)),?_⟩
  intro x y eq le hb
  have same := (Fintype.equivFin A).injective eq
  have e (z : X) := hf (m.v p z) (by simpa using m.bound p hp z)
  have ex := e x
  rw [same] at ex
  apply small_angle dist_nonneg le hb (by linarith [dist_triangle p x y]) ht hl (norm_nonneg _)
    _ (m.cmp p hp x y)
  rw [mul_comm, ← le_div_iff₀ (exp_pos _),← dist_eq_norm]
  linarith [e y,dist_triangle_right (m.v p y) (m.v p x) (f (m.v p y)).val]

omit [MetricSpace X] in
open Finset in
lemma big_fiber {ι : Type} [DecidableEq ι] (A : Finset X) (B : Finset ι) (f : X → ι)
    (hf : ∀ x ∈ A, f x ∈ B) {u : ℝ} (h : (B.card:ℝ)*u < A.card) :
    ∃ i ∈ B, u < ((A.filter fun x => f x = i).card : ℝ) := by
  by_contra! bad
  apply h.not_ge
  calc
    _ = ∑ i ∈ B, ((A.filter fun x => f x = i).card : ℝ) := by
      exact_mod_cast (card_eq_sum_card_fiberwise (s:=A) (t:=B) (f:=f) hf)
    _ ≤ ∑ _ ∈ B, u := sum_le_sum bad
    _ = _ := by simp

def BoundedD (A : Finset X) (D : ℝ) : Prop := ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ D

def Sep (A : Finset X) (r : ℝ) : Prop := ∀ x ∈ A, ∀ y ∈ A, x ≠ y → r ≤ dist x y

lemma BoundedD.sub {A B : Finset X} {D : ℝ} (h : BoundedD A D) (s : B ⊆ A) :
    BoundedD B D := fun x hx y hy => h x (s hx) y (s hy)

lemma Sep.sub {A B : Finset X} {r : ℝ} (h : Sep A r) (s : B ⊆ A) :
    Sep B r := fun x hx y hy => h x (s hx) y (s hy)

lemma bin_close {a b t : ℝ} (ha : 0 ≤ a) (ht : 0 < t)
    (he : ⌊a/t⌋₊ = ⌊b/t⌋₊) : b - a ≤ t := by
  have h := Nat.lt_floor_add_one (b/t)
  rw [← he] at h
  have hb := (div_lt_iff₀ ht).mp (show b/t < a/t + 1 from h.trans_le
    (add_le_add_left (Nat.floor_le (div_nonneg ha ht.le)) _))
  rw [add_mul,div_mul_cancel₀ _ ht.ne'] at hb
  linarith

lemma slice {A : Finset X} {D t u : ℝ} (p : X) (hp : ∀ x ∈ A, dist p x ≤ D)
    (ht : 0 < t) (hd : 0 < D) (hu : 0 ≤ u) (hc : (D/t+1)*u < A.card) :
    ∃ T ⊆ A, u < (T.card:ℝ) ∧ ∀ x ∈ T, ∀ y ∈ T, dist p y - dist p x ≤ t := by
  classical
  let B := Finset.range (⌊D/t⌋₊+1)
  let f (x : X) := ⌊dist p x/t⌋₊
  have hf : ∀ x ∈ A, f x ∈ B := by
    intro x hx
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le
      (Nat.floor_mono (div_le_div_of_nonneg_right (hp x hx) ht.le)))
  have hB : (B.card:ℝ) ≤ D/t + 1 := by
    simp only [B,Finset.card_range,Nat.cast_add,Nat.cast_one]
    exact add_le_add_left (Nat.floor_le (by positivity)) _
  obtain ⟨i,_,hi⟩ := big_fiber A B f hf ((mul_le_mul_of_nonneg_right hB hu).trans_lt hc)
  refine ⟨_,Finset.filter_subset _ _,hi,?_⟩
  intro x hx y hy
  exact bin_close dist_nonneg ht ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)

lemma chunk {t D u : ℝ} {K : ℕ} (cone : Cone X S K t) (ht : 0 < t) (hk : 0 < K)
    {A : Finset X} (sub : ∀ p ∈ A, p ∈ S) (b : BoundedD A D) (hd : 0 < D) (hd' : D ≤ 2)
    (hu : 0 ≤ u) (h : (K:ℝ)*(1/t+1)*u < A.card) :
    ∃ T ⊆ A, u < (T.card:ℝ) ∧ BoundedD T (2*t*D) := by
  classical
  have pos : 0 < (A.card:ℝ) := lt_of_le_of_lt (by positivity) h
  obtain ⟨p,hp⟩ := Finset.card_pos.mp (by exact_mod_cast pos)
  obtain ⟨f,hf⟩ := cone p (sub p hp)
  obtain ⟨i,_,hi⟩ := big_fiber A Finset.univ f (fun _ _ => Finset.mem_univ _)
    (u := (1/t+1)*u) (by simpa [mul_assoc] using h)
  have sm := Finset.filter_subset (fun x => f x = i) A
  obtain ⟨T,sT,hT,cl⟩ := slice (A:=A.filter fun x => f x = i) p
    (fun x hx => b p hp x (sm hx)) (mul_pos ht hd) hd hu
    (by rwa [show D / (t*D) = 1/t by field_simp])
  have le (x) (hx : x ∈ T) (y) (hy : y ∈ T) (l : dist p x ≤ dist p y) : dist x y ≤ 2*t*D := by
    have H := hf x y ((Finset.mem_filter.mp (sT hx)).2.trans (Finset.mem_filter.mp (sT hy)).2.symm)
      l ((b p hp y (sm (sT hy))).trans hd')
    linarith [cl x hx y hy,mul_le_mul_of_nonneg_left (b p hp x (sm (sT hx))) ht.le]
  refine ⟨T,sT.trans sm,hT,?_⟩
  intro x hx y hy
  rcases le_total (dist p x) (dist p y) with l|l
  · exact le x hx y hy l
  · rw [dist_comm]; exact le y hy x hx l


lemma sep_diam {A : Finset X} {r D : ℝ} (sep : Sep A r) (b : BoundedD A D)
    (h : 1 < (A.card:ℝ)) : r ≤ D := by
  obtain ⟨x,hx,y,hy,hne⟩ := Finset.one_lt_card.mp (show 1 < A.card by exact_mod_cast h)
  exact (sep x hx y hy hne).trans (b x hx y hy)

lemma cost_mono {r d D : ℝ} (hr : 0 < r) (hd : 0 ≤ d) (hle : d ≤ D) (s : ℕ) :
    (d/r)^s ≤ (D/r)^s :=
  pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hle hr.le) s

lemma cost_one {r d : ℝ} (hr : 0 < r) (hd : r ≤ d) (s : ℕ) :
    1 ≤ (d/r)^s := one_le_pow₀ ((one_le_div hr).mpr hd)

set_option maxHeartbeats 600000 in
lemma dense_core {A : Finset X} {r D C : ℝ} {s : ℕ} (hr : 0 < r) (hrD : r ≤ D)
    (sep : Sep A r) (b : BoundedD A D) (hc : 2 ≤ C) (h : C*(D/r)^s < A.card) :
    ∃ U ⊆ A, ∃ d, r ≤ d ∧ d ≤ D ∧ BoundedD U d ∧ C*(d/r)^s < U.card ∧
      ∀ p ∈ U, ∃ W ⊆ U, (∀ x ∈ W, d/4 ≤ dist p x) ∧
        W.Nonempty ∧ (s = 0 ∨ (U.card:ℝ)/2 ≤ W.card) := by
  classical
  let B := A.powerset.filter (fun T => ∃ d, r ≤ d ∧ d ≤ D ∧ BoundedD T d ∧ C*(d/r)^s < T.card)
  have mem : A ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl _),
    D,hrD,le_rfl,b,h⟩
  obtain ⟨U,hU,hmin⟩ := B.exists_min_image Finset.card ⟨A,mem⟩
  obtain ⟨sub,d₀,h₀,hD,bd,he⟩ := Finset.mem_filter.mp hU
  have su := Finset.mem_powerset.mp sub
  have big : 2 < (U.card:ℝ) := lt_of_le_of_lt
    (by nlinarith [cost_one hr h₀ s]) he
  obtain ⟨x,hx,y,hy,ne⟩ := Finset.one_lt_card.mp
    (show 1 < U.card by exact_mod_cast (show (1:ℝ) < U.card by linarith))
  obtain ⟨⟨a,b'⟩,hab,maxi⟩ := (U ×ˢ U).exists_max_image (fun z => dist z.1 z.2)
    ⟨(x,y), Finset.mem_product.mpr ⟨hx,hy⟩⟩
  obtain ⟨ha,hb⟩ := Finset.mem_product.mp hab
  let d := dist a b'
  have bu : BoundedD U d := fun q hq w hw => maxi (q,w) (Finset.mem_product.mpr ⟨hq,hw⟩)
  have hd : r ≤ d := (sep x (su hx) y (su hy) ne).trans (bu x hx y hy)
  have dd : d ≤ d₀ := bd a ha b' hb
  have hu : C*(d/r)^s < U.card :=
    (mul_le_mul_of_nonneg_left (cost_mono hr (hr.le.trans hd) dd s) (by linarith : 0 ≤ C)).trans_lt he
  refine ⟨U,su,d,hd,dd.trans hD,bu,hu,?_⟩
  intro p hp
  let P := fun x => dist p x < d/4
  let V' := U.filter P
  let W := U.filter fun x => ¬ P x
  have sw : W ⊆ U := Finset.filter_subset _ _
  have sv : V' ⊆ U := Finset.filter_subset _ _
  have nw : W.Nonempty := by
    by_cases hpa : P a
    · refine ⟨b',Finset.mem_filter.mpr ⟨hb,?_⟩⟩
      unfold P at *
      have : d ≤ dist p a + dist p b' := dist_triangle_left _ _ _
      linarith
    · exact ⟨a,Finset.mem_filter.mpr ⟨ha,hpa⟩⟩
  refine ⟨W,sw,fun x hx => le_of_not_gt (Finset.mem_filter.mp hx).2,nw,?_⟩
  by_cases hs : s = 0
  · exact Or.inl hs
  right
  by_contra! hsmall
  have sum : (V'.card:ℝ) + W.card = U.card := by
    exact_mod_cast Finset.card_filter_add_card_filter_not (s:=U) P
  have hv : (U.card:ℝ)/2 < V'.card := by linarith
  have bv : BoundedD V' (d/2) := by
    intro i hi j hj
    have hi' : dist p i < d/4 := (Finset.mem_filter.mp hi).2
    have hj' : dist p j < d/4 := (Finset.mem_filter.mp hj).2
    linarith [dist_triangle_left i j p]
  have hv' : C*(d/2/r)^s < V'.card := by
    rw [show d/2/r = (1/2)*(d/r) by ring, mul_pow]
    have le := pow_le_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) hs
    linarith only [hv,hu,mul_le_mul_of_nonneg_right le
      (show 0 ≤ C*(d/r)^s from mul_nonneg (by linarith) (pow_nonneg
        (div_nonneg (hr.le.trans hd) hr.le) _))]
  have vmem : V' ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (sv.trans su),d/2,
    sep_diam (sep.sub (sv.trans su)) bv (by linarith),by linarith,bv,hv'⟩
  have hm : (U.card:ℝ) ≤ V'.card := by exact_mod_cast hmin V' vmem
  have hw : 0 < (W.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr nw
  linarith

-- 每个选出的尺度都要提供一个点及其附近足够多的邻点。
def Rich (A : Finset X) (s : ℕ) (B r t : ℝ) (p q : X) : Prop :=
  0 < dist p q ∧ ∃ T ⊆ A, q ∈ T ∧ BoundedD T (16*t*dist p q) ∧
    (s = 0 ∨ B*(dist p q/r)^s < T.card)

-- 从稠密子集的中心向外看，抽取任意给定数目的尺度，相邻距离比至少为四。
set_option maxHeartbeats 600000 in
lemma cascade {K : ℕ} (hk : 0 < K) {t B : ℝ} (ht : 0 < t) (ht' : t ≤ 1/512)
    (hB : 0 < B) (s m : ℕ) :
    ∃ C ≥ (2:ℝ), ∀ {X : Type} [MetricSpace X] {S : Set X}, Cone X S K t →
      ∀ {A : Finset X} {r D : ℝ}, (∀ p ∈ A, p ∈ S) → 0 < r → r ≤ D → D ≤ 2 →
        Sep A r → BoundedD A D → C*(D/r)^s < A.card →
        ∃ p ∈ A, ∃ Q ⊆ A, Q.card = m ∧ (∀ q ∈ Q, Rich A s B r t p q) ∧
          ∀ q ∈ Q, ∀ y ∈ Q, q ≠ y → 4*dist p q ≤ dist p y ∨ 4*dist p y ≤ dist p q := by
  classical
  induction m with
  | zero =>
    refine ⟨2,le_rfl,?_⟩
    intro X inst S cone A r D sub hr hD _ _ _ big
    obtain ⟨p,hp⟩ := Finset.card_pos.mp (show 0 < A.card by
      exact_mod_cast (show (0:ℝ) < A.card by linarith [cost_one hr hD s]))
    exact ⟨p,hp,∅,by simp⟩
  | succ m ih =>
    obtain ⟨c,hc,ih⟩ := ih
    let M := (K:ℝ)*(1/t+1)
    have mp : 0 < M := by unfold M; positivity
    have cp : 0 < c := by linarith
    let C := 2 + M*c + 2*M*B
    have hc' : 2 ≤ C := by unfold C; nlinarith [mul_pos mp cp, mul_pos mp hB]
    refine ⟨C,hc',?_⟩
    intro X inst S cone A r D sub hr hrD hd sep b big
    obtain ⟨U,sU,d,dr,dD,bu,heavy,far⟩ := dense_core hr hrD sep b hc' big
    have dp := hr.trans_le dr
    have bs : ∀ p ∈ U, p ∈ S := fun p hp => sub p (sU hp)
    have d2 := dD.trans hd
    have lt1 : M * (c*(d/r)^s) < U.card := by
      apply lt_of_le_of_lt _ heavy
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by unfold C; nlinarith [mul_pos mp hB]) (by positivity)
    obtain ⟨P,sP,lP,bP⟩ := chunk cone ht hk bs bu dp d2 (by positivity) lt1
    have pbig : 1 < (P.card:ℝ) := by nlinarith [cost_one hr dr s]
    have rp := sep_diam (sep.sub (sP.trans sU)) bP pbig
    have dd : 2*t*d ≤ d := by nlinarith
    obtain ⟨p,hp,Q,sQ,hQ,R,ratio⟩ := ih cone (fun p hp => bs p (sP hp)) hr rp
      (dd.trans d2) (sep.sub (sP.trans sU)) bP
      ((mul_le_mul_of_nonneg_left (cost_mono hr (by positivity) dd s) cp.le).trans_lt lP)
    obtain ⟨W,sW,hW,nW,large⟩ := far p (sP hp)
    have pack : ∃ T ⊆ W, T.Nonempty ∧ BoundedD T (2*t*d) ∧
        (s = 0 ∨ B*(d/r)^s < T.card) := by
      rcases large with hs|hs
      · obtain ⟨q,hq⟩ := nW
        refine ⟨{q},Finset.singleton_subset_iff.mpr hq,by simp,?_,Or.inl hs⟩
        intro x hx y hy
        simp only [Finset.mem_singleton] at hx hy
        rw [hx,hy,dist_self]
        positivity
      · have hw : M*(B*(d/r)^s) < W.card := by
          have le : 2*M*B ≤ C := by unfold C; nlinarith [mul_pos mp cp]
          linarith only [hs,heavy,mul_le_mul_of_nonneg_right le
            (show 0 ≤ (d/r)^s by positivity)]
        obtain ⟨T,st,bt,dt⟩ := chunk cone ht hk (fun x hx => bs x (sW hx))
          (bu.sub sW) dp d2 (by positivity) hw
        have pT : 0 < (T.card:ℝ) := lt_of_le_of_lt (by positivity) bt
        exact ⟨T,st,Finset.card_pos.mp (by exact_mod_cast pT),dt,Or.inr bt⟩
    obtain ⟨T,st,⟨q,hq⟩,dt,lt⟩ := pack
    have hq' := hW q (st hq)
    have pq : 0 < dist p q := by linarith
    have small (x) (hx : x ∈ Q) : 4*dist p x ≤ dist p q := by
      nlinarith [bP p hp x (sQ hx)]
    have nq : q ∉ Q := fun h => by linarith [small q h]
    have rq : Rich A s B r t p q := by
      refine ⟨pq,T,(st.trans sW).trans sU,hq,?_,?_⟩
      · intro x hx y hy
        nlinarith [dt x hx y hy]
      · exact lt.imp_right fun h => (mul_le_mul_of_nonneg_left
          (cost_mono hr pq.le (bu p (sP hp) q (sW (st hq))) s) hB.le).trans_lt h
    refine ⟨p,sU (sP hp),insert q Q,Finset.insert_subset (sU (sW (st hq)))
      ((sQ.trans sP).trans sU),by rw [Finset.card_insert_of_notMem nq,hQ],?_,?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl|hx
      · exact rq
      obtain ⟨h1,F,ss,hx',bf,lt'⟩ := R x hx
      exact ⟨h1,F,(ss.trans sP).trans sU,hx',bf,lt'⟩
    · intro x hx y hy ne
      rcases Finset.mem_insert.mp hx with ex|hxQ <;> rcases Finset.mem_insert.mp hy with ey|hyQ
      · exact (ne (ex.trans ey.symm)).elim
      · rw [ex]; exact Or.inr (small y hyQ)
      · rw [ey]; exact Or.inl (small x hxQ)
      · exact ratio x hxQ y hyQ ne


def Fits (m : Model X n S) (δ : ℝ) (A : Finset X) (k : ℕ) : Prop :=
  ∃ a b : Fin k → X, ∀ z ∈ A,
    (∀ i, ⟪m.v z (a i),m.v z (b i)⟫ ≤ -1+δ) ∧
    (∀ i j, i < j → ⟪m.v z (a j),m.v z (a i)⟫ ≤ δ ∧ ⟪m.v z (a j),m.v z (b i)⟫ ≤ δ) ∧
    (∀ i, ∀ w ∈ A, z ≠ w → ⟪m.v z (a i),m.v z w⟫ ≤ δ)

lemma Fits.more {m : Model X n S} {δ : ℝ} {A T : Finset X} {k : ℕ}
    (f : Fits m δ A k) (st : T ⊆ A) {p y : X} (hp : p ∈ A) (hy : y ∈ A)
    (opp : ∀ z ∈ T, z ≠ p ∧ z ≠ y ∧ ⟪m.v z p,m.v z y⟫ ≤ -1+δ)
    (cross : ∀ z ∈ T, ∀ w ∈ T, z ≠ w → ⟪m.v z p,m.v z w⟫ ≤ δ) :
    Fits m δ T (k+1) := by
  obtain ⟨a,b,h⟩ := f
  refine ⟨Fin.cons p a,Fin.cons y b,?_⟩
  intro z hz
  obtain ⟨o,l,c⟩ := h z (st hz)
  obtain ⟨np,ny,op⟩ := opp z hz
  refine ⟨?_,?_,?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => exact op
    | succ i => exact o i
  · intro i j ij
    cases i using Fin.cases <;> cases j using Fin.cases <;> simp at ij ⊢
    · exact ⟨c _ p hp np,c _ y hy ny⟩
    · exact l _ _ ij
  · intro i w hw ne
    cases i using Fin.cases with
    | zero => exact cross z hz w hw ne
    | succ i => exact c i w (st hw) ne


lemma promising {A : Finset X} {r D B t : ℝ} {K s : ℕ} (cone : Cone X S K t)
    (sub : ∀ x ∈ A, x ∈ S) (b : BoundedD A D) (hd : D ≤ 2)
    {p : X} (hp : p ∈ A) {Q : Finset X} (sq : Q ⊆ A) (size : Q.card = K+1)
    (rich : ∀ q ∈ Q, Rich A s B r t p q)
    (ratio : ∀ q ∈ Q, ∀ y ∈ Q, q ≠ y → 4*dist p q ≤ dist p y ∨ 4*dist p y ≤ dist p q) :
    ∃ q ∈ A, ∃ y ∈ A, Rich A s B r t p q ∧ 4*dist p q ≤ dist p y ∧
      dist q y ≤ dist p y - dist p q + t*dist p q := by
  obtain ⟨f,hf⟩ := cone p (sub p hp)
  obtain ⟨q,hq,y,hy,ne,eq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s:=Q) (t:=Finset.univ) (f:=f) (by simp [size]) (fun x _ => Finset.mem_univ _)
  rcases ratio q hq y hy ne with h|h
  · exact ⟨q,sq hq,y,sq hy,rich _ hq,h,hf _ _ eq
      (by linarith [dist_nonneg (x:=p) (y:=q)]) ((b _ hp _ (sq hy)).trans hd)⟩
  · exact ⟨y,sq hy,q,sq hq,rich _ hy,h,hf _ _ eq.symm
      (by linarith [dist_nonneg (x:=p) (y:=y)]) ((b _ hp _ (sq hq)).trans hd)⟩

set_option maxHeartbeats 600000 in
lemma add_axis {m : Model X n S} {A T : Finset X} {p q y : X} {D δ t r : ℝ} {k : ℕ}
    (ht : 0 < t) (ht' : t ≤ 1/512) (he : 4*(64*t)*exp 4 ≤ δ)
    (sub : ∀ x ∈ A, x ∈ S) (sep : Sep A r) (b : BoundedD A D) (hd : D ≤ 2)
    (fit : Fits m δ A k) (hp : p ∈ A) (_hq : q ∈ A) (hy : y ∈ A)
    (pq : 0 < dist p q) (ratio : 4*dist p q ≤ dist p y)
    (excess : dist q y ≤ dist p y - dist p q + t*dist p q)
    (st : T ⊆ A) (near : ∀ z ∈ T, dist q z ≤ 16*t*dist p q)
    (thin : ∀ z ∈ T, ∀ w ∈ T, dist p z - dist p w ≤ t*r)
    (bt : BoundedD T (16*t*dist p q)) : Fits m δ T (k+1) := by
  have d2 : ∀ z ∈ A, ∀ w ∈ A, dist z w ≤ 2 := fun z hz w hw => (b z hz w hw).trans hd
  have close (z) (hz : z ∈ T) : dist p q ≤ 2 * dist z p := by
    have h := dist_triangle_right p q z
    rw [dist_comm p z] at h
    nlinarith only [pq,ht',h,near z hz]
  apply fit.more st hp hy
  · intro z hz
    have zp : 0 < dist z p := by linarith [close z hz]
    have zy : dist z p ≤ dist z y := by
      have e := dist_triangle_left z p q
      rw [dist_comm q p] at e
      nlinarith only [e,dist_triangle_left p y z,ratio,near z hz,pq,ht']
    refine ⟨dist_pos.mp zp,dist_pos.mp (zp.trans_le zy),?_⟩
    apply opposite zp zy (by linarith [d2 z (st hz) p hp,d2 z (st hz) y hy])
      dist_nonneg (dist_triangle_left p y z) (by positivity) he _ (m.ip z (sub _ (st hz)) p y)
    have e := dist_triangle_left z p q
    rw [dist_comm q p] at e
    linarith only [near z hz,e,dist_triangle_left z y q,excess,
      mul_le_mul_of_nonneg_left (close z hz) ht.le,mul_pos ht pq]
  · intro z hz w hw ne
    have zp : 0 < dist z p := by linarith [close z hz]
    apply transverse zp (dist_pos.mpr ne) (d2 z (st hz) p hp) (d2 z (st hz) w (st hw))
      dist_nonneg (by positivity) he _ _ (m.ip z (sub _ (st hz)) p w)
    · linarith only [bt z hz w hw,mul_le_mul_of_nonneg_left (close z hz) ht.le,mul_pos ht zp]
    · rw [dist_comm z p]
      linarith only [thin z hz w hw,mul_le_mul_of_nonneg_left (sep z (st hz) w (st hw) ne) ht.le,
        mul_pos ht (dist_pos.mpr ne)]


def Pack (n k s : ℕ) (δ t : ℝ) (K : ℕ) : Prop :=
  ∃ C ≥ (2:ℝ), ∀ {X : Type} [MetricSpace X] {S : Set X} (m : Model X n S),
    Cone X S K t → ∀ {A : Finset X} {r D : ℝ}, (∀ z ∈ A, z ∈ S) →
    0 < r → r ≤ D → D ≤ 2 → Sep A r → BoundedD A D → Fits m δ A k →
    (A.card:ℝ) ≤ C*(D/r)^s

-- k 对近乎反向的方向占去 k 维。若点过多，按距离切片后还能增加一对。
-- 当 k 达到 n 时，这与半空间内不能容纳 n 对这样的方向矛盾。
set_option maxHeartbeats 600000 in
lemma packing {δ t : ℝ} {K : ℕ} (no : ∀ (u v : Fin n → V n) N, ¬ Frame δ u v N)
    (ht : 0 < t) (ht' : t ≤ 1/512) (he : 4*(64*t)*exp 4 ≤ δ) (hk : 0 < K)
    (s : ℕ) : ∀ k, k+s+1 = n → Pack n k s δ t K := by
  classical
  induction s with
  | zero =>
    intro k e
    obtain ⟨C,hC,comb⟩ := cascade hk ht ht' (show (0:ℝ) < 1 by norm_num) 0 (K+1)
    refine ⟨C,hC,?_⟩
    intro X inst S m cone A r D sub hr hrD hd sep b fit
    by_contra! h
    obtain ⟨p,hp,Q,sq,size,rich,ratio⟩ := comb cone sub hr hrD hd sep b h
    obtain ⟨q,hq,y,hy,⟨pq,_⟩,long,ex⟩ := promising cone sub b hd hp sq size rich ratio
    have h1 : Fits m δ {q} (k+1) := by
      apply add_axis ht ht' he sub sep b hd fit hp hq hy pq long ex (Finset.singleton_subset_iff.mpr hq)
      · intro z hz
        rw [Finset.mem_singleton.mp hz,dist_self]; positivity
      · intro z hz w hw
        rw [Finset.mem_singleton.mp hz,Finset.mem_singleton.mp hw,sub_self]; positivity
      · intro z hz w hw
        rw [Finset.mem_singleton.mp hz,Finset.mem_singleton.mp hw,dist_self]; positivity
    rw [show k+1=n by omega] at h1
    obtain ⟨a,b',H⟩ := h1
    obtain ⟨op,ol,-⟩ := H q (by simp)
    have hs := sub q hq
    exact no (m.v q ∘ a) (m.v q ∘ b') (m.N q)
      ⟨m.unit q hs,fun i => ⟨m.bound q hs _,m.bound q hs _,m.half q hs _,m.half q hs _,op i⟩,ol⟩
  | succ s ih =>
    intro k e
    obtain ⟨c,hc,ih⟩ := ih (k+1) (by omega)
    have cp : 0 < c := by linarith
    let B := (2/t+1)*c
    have bp : 0 < B := by unfold B; positivity
    obtain ⟨C,hC,comb⟩ := cascade hk ht ht' bp (s+1) (K+1)
    refine ⟨C,hC,?_⟩
    intro X inst S m cone A r D sub hr hrD hd sep b fit
    by_contra! h
    obtain ⟨p,hp,Q,sq,size,rich,ratio⟩ := comb cone sub hr hrD hd sep b h
    obtain ⟨q,hq,y,hy,⟨pq,T,st,hqt,bt,htc⟩,long,ex⟩ :=
      promising cone sub b hd hp sq size rich ratio
    have big := htc.resolve_left (Nat.succ_ne_zero _)
    have ra := sep p hp q hq (dist_pos.mp pq)
    have cover : ∀ x ∈ T, dist p x ≤ 2*dist p q := by
      intro x hx
      nlinarith only [dist_triangle p q x,bt q hqt x hx,ht',pq]
    have ble : (2*dist p q/(t*r)+1)*(c*(dist p q/r)^s) < T.card := by
      apply lt_of_le_of_lt _ big
      rw [pow_succ]
      unfold B
      have al : 2*dist p q/(t*r)+1 ≤ (2/t+1)*(dist p q/r) := by
        rw [add_mul,one_mul,show 2*dist p q/(t*r) = 2/t*(dist p q/r) by ring]
        exact add_le_add_right ((one_le_div hr).mpr ra) _
      linarith only [mul_le_mul_of_nonneg_right al (show 0 ≤ c*(dist p q/r)^s by positivity)]
    obtain ⟨W,sw,hw,thin⟩ := slice p cover (mul_pos ht hr) (by positivity) (by positivity) ble
    have wA := sw.trans st
    have new := add_axis ht ht' he sub sep b hd fit hp hq hy pq long ex wA
      (fun z hz => bt q hqt z (sw hz)) (fun z hz w hw => thin w hw z hz) (bt.sub sw)
    have bw : BoundedD W (dist p q) := by
      intro z hz w hw
      nlinarith only [bt z (sw hz) w (sw hw),ht',pq]
    exact hw.not_ge (ih m cone (fun z hz => sub z (wA hz)) hr ra ((b p hp q hq).trans hd)
      (sep.sub wA) bw new)

lemma pack_bound (n : ℕ) (hn : 2 ≤ n) :
    ∃ C ≥ (2:ℝ), ∀ {X : Type} [MetricSpace X] {S : Set X}, Model X n S →
      ∀ {A : Finset X} {r D : ℝ}, (∀ z ∈ A, z ∈ S) →
      0 < r → r ≤ D → D ≤ 2 → Sep A r → BoundedD A D →
      (A.card:ℝ) ≤ C*(D/r)^(n-1) := by
  obtain ⟨δ,hδ,no⟩ := no_frame n
  let t := min (1/512) (δ/(256*exp 4))
  have ht : 0 < t := by unfold t; positivity
  have ht' : t ≤ 1/512 := min_le_left _ _
  have he : 4*(64*t)*exp 4 ≤ δ := by
    have l := (le_div_iff₀ (show 0 < 256*exp 4 by positivity)).mp
      (show t ≤ δ/(256*exp 4) from min_le_right _ _)
    linarith
  obtain ⟨K,hK,col⟩ := colors n ht (by linarith)
  obtain ⟨C,hC,pc⟩ := packing no ht ht' he hK (n-1) 0 (by omega)
  refine ⟨C,hC,?_⟩
  intro X inst S m A r D sub hr hrD hd sep b
  apply pc m (col m) sub hr hrD hd sep b
  exact ⟨Fin.elim0,Fin.elim0,fun _ _ =>
    ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩⟩


lemma net_of_bound (s : Set X) {r C : ℝ} (hr : 0 < r)
    (bound : ∀ A : Finset X, (∀ x ∈ A, x ∈ s) → Sep A r → (A.card:ℝ) ≤ C) :
    ∃ A : Finset X, (A.card:ℝ) ≤ C ∧ s ⊆ ⋃ i : A, ball (i:X) r := by
  classical
  let B : Set ℕ := {k | ∃ A : Finset X, (∀ x ∈ A, x ∈ s) ∧ Sep A r ∧ A.card = k}
  have ne : B.Nonempty := ⟨0,∅,by simp [Sep]⟩
  have bd : BddAbove B := by
    refine ⟨⌈C⌉₊,?_⟩
    rintro k ⟨A,sa,sep,rfl⟩
    exact_mod_cast (bound A sa sep).trans (Nat.le_ceil C)
  obtain ⟨A,sa,sep,ha⟩ := Nat.sSup_mem ne bd
  refine ⟨A,bound A sa sep,?_⟩
  intro x hx
  by_contra h
  have far (y) (hy : y ∈ A) : r ≤ dist x y :=
    le_of_not_gt fun lt => h (mem_iUnion.mpr ⟨⟨y,hy⟩,mem_ball.mpr lt⟩)
  by_cases e : x ∈ A
  · have : r ≤ 0 := by simpa using far x e
    exact hr.not_ge this
  have hi : (insert x A).card ∈ B := by
    refine ⟨insert x A,?_,?_,rfl⟩
    · intro y hy
      rcases Finset.mem_insert.mp hy with rfl|hm
      · exact hx
      · exact sa y hm
    · intro y hy z hz hne
      rcases Finset.mem_insert.mp hy with ey|my <;> rcases Finset.mem_insert.mp hz with ez|mz
      · exact (hne (ey.trans ez.symm)).elim
      · rw [ey]; exact far z mz
      · rw [ez,dist_comm]; exact far y my
      · exact sep y my z mz hne
  have hle := le_csSup bd hi
  rw [Finset.card_insert_of_notMem e,ha] at hle
  exact (Nat.not_succ_le_self _) hle

set_option maxHeartbeats 600000 in
lemma volume_bound [MeasurableSpace X] [BorelSpace X] (s : Set X)
    {D C : ℝ} (hd : 0 < D) (k : ℕ)
    (bound : ∀ (r : ℝ), 0 < r → r ≤ D → ∀ A : Finset X,
      (∀ x ∈ A, x ∈ s) → Sep A r → (A.card:ℝ) ≤ C * (D/r)^k) :
    Measure.hausdorffMeasure (k:ℝ) s ≤ ENNReal.ofReal (C * (2*D)^k) := by
  classical
  have nets : ∀ r : ℝ, ∃ A : Finset X, 0 < r → r ≤ D →
      (A.card:ℝ) ≤ C * (D/r)^k ∧ s ⊆ ⋃ i : A, ball (i:X) r := by
    intro r
    by_cases h : 0 < r ∧ r ≤ D
    · obtain ⟨A,hA⟩ := net_of_bound s h.1 (bound r h.1 h.2)
      exact ⟨A,fun _ _ => hA⟩
    · exact ⟨∅,fun hr hD => (h ⟨hr,hD⟩).elim⟩
  choose A hA using nets
  let t (r : ℝ) (i : A r) := ball (i:X) r
  let L := 𝓝[>] (0:ℝ)
  have good : ∀ᶠ r in L, 0 < r ∧ r ≤ D :=
    (eventually_mem_nhdsWithin).and ((eventually_lt_nhds hd).filter_mono nhdsWithin_le_nhds |>.mono
      fun _ h => h.le)
  have diam (r : ℝ) (i : A r) : Metric.ediam (t r i) ≤ ENNReal.ofReal (2*r) := by
    rw [Metric.ediam_le_iff]
    intro x hx y hy
    rw [edist_dist]
    exact ENNReal.ofReal_le_ofReal (by
      linarith [dist_triangle_right x y (i:X),mem_ball.mp hx,mem_ball.mp hy])
  have lim : Tendsto (fun r : ℝ => ENNReal.ofReal (2*r)) L (𝓝 0) := by
    have h0 : Tendsto (fun r : ℝ => r) L (𝓝 0) := nhdsWithin_le_nhds
    simpa only [mul_zero,ENNReal.ofReal_zero] using
      ENNReal.tendsto_ofReal ((tendsto_const_nhds (x:=(2:ℝ))).mul h0)
  refine (Measure.hausdorffMeasure_le_liminf_sum _ s _ lim t
    (Eventually.of_forall diam) (good.mono (fun r hr => (hA r hr.1 hr.2).2))).trans ?_
  apply liminf_le_of_frequently_le'
  apply Eventually.frequently
  filter_upwards [good] with r hr
  have pr := hr.1
  calc
    _ ≤ ∑ _ : A r, ENNReal.ofReal (2*r) ^ k := by
      apply Finset.sum_le_sum
      intro i _
      rw [ENNReal.rpow_natCast]
      exact pow_le_pow_left' (diam r i) _
    _ = ENNReal.ofReal ((A r).card * (2*r)^k) := by
      rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_coe,
        ENNReal.ofReal_mul (Nat.cast_nonneg (A r).card),ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_natCast]
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      refine (mul_le_mul_of_nonneg_right (hA r hr.1 hr.2).1 (by positivity : 0 ≤ (2*r)^k)).trans_eq ?_
      rw [mul_assoc,← mul_pow,show D/r*(2*r) = 2*D by field_simp]

lemma for_model (_m : Model X n S) {C : ℝ} (hc : 2 ≤ C)
    (bound : ∀ {A : Finset X} {r D : ℝ}, (∀ z ∈ A, z ∈ S) →
      0 < r → r ≤ D → D ≤ 2 → Sep A r → BoundedD A D →
      (A.card:ℝ) ≤ C*(D/r)^(n-1)) (x : X) {ε : ℝ} (hε : 0 < ε) (he : ε < 1) :
    hausdorffVol (inferInstance : MetricSpace X) ((n-1:ℕ):ℝ)
      ({y | dist x y < ε} ∩ S) < ENNReal.ofReal ((C*4^(n-1)+1)*ε^(n-1)) := by
  let : MeasurableSpace X := borel X
  let : BorelSpace X := ⟨rfl⟩
  let s := {y | dist x y < ε} ∩ S
  have h : Measure.hausdorffMeasure ((n-1:ℕ):ℝ) s ≤ ENNReal.ofReal (C * (2*(2*ε))^(n-1)) := by
    apply volume_bound s (by positivity)
    intro r hr hrD A sub sep
    refine bound (fun z hz => (sub z hz).2) hr hrD (by linarith) sep ?_
    intro y hy z hz
    have h1 : dist x y < ε := (sub y hy).1
    have h2 : dist x z < ε := (sub z hz).1
    linarith [dist_triangle_left y z x]
  have cp : 0 < C := by linarith
  apply h.trans_lt
  rw [ENNReal.ofReal_lt_ofReal_iff (by positivity),show 2*(2*ε) = 4*ε by ring,mul_pow]
  linarith only [pow_pos hε (n-1)]

lemma model_of_boundary [NeZero n] [CompactSpace X] [ChartedSpace (EuclideanHalfSpace n) X]
    [IsManifold (𝓡∂ n) ∞ X]
    [RiemannianBundle (fun x : X => TangentSpace (𝓡∂ n) x)] [IsRiemannianManifold (𝓡∂ n) X]
    [IsContinuousRiemannianBundle (V n) (fun x : X => TangentSpace (𝓡∂ n) x)]
    (c : CurvatureGEMinusOneAndConvexBdry (@dist X _)) :
    Nonempty (Model X n (manifoldBoundary n X)) := by
  classical
  have h (p : X) (hp : p ∈ manifoldBoundary n X) : Hinge p n :=
    make_hinge (segments_of_riem (I:=𝓡∂ n)) c (flat_boundary hp)
  unfold Hinge at h
  choose! v N hv using h
  exact ⟨⟨v,N,fun p hp => (hv p hp).1,fun p hp => (hv p hp).2.1,
    fun p hp => (hv p hp).2.2.1,fun p hp => (hv p hp).2.2.2⟩⟩

end BoundaryEstimate

open BoundaryEstimate

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_348290.main := by
  intro n inst hn
  obtain ⟨C,hC,pack⟩ := pack_bound n hn
  have cp : 0 < C := by linarith
  refine ⟨C * 4^(n-1) + 1,by positivity,?_⟩
  intro M top compact conn t2 count charts smooth g
  let : RiemannianBundle (fun x : M => TangentSpace (𝓡∂ n) x) := ⟨g.toRiemannianMetric⟩
  intro d m ht
  subst top
  intro hm
  let : MetricSpace M := m
  have ri : IsRiemannianManifold (𝓡∂ n) M := ⟨hm⟩
  have cont : IsContinuousRiemannianBundle (V n) (fun x : M => TangentSpace (𝓡∂ n) x) :=
    ⟨g.inner,g.contMDiff.continuous,fun _ _ _ => rfl⟩
  have e : d = @dist M _ := by
    funext x y
    change (riemannianEDist (𝓡∂ n) x y).toReal = dist x y
    rw [← hm]
    simp [edist_dist]
  intro c x ε hp he
  rw [e] at c ⊢
  obtain ⟨geo⟩ := model_of_boundary (n:=n) c
  exact for_model geo hC (pack geo) x hp he

end
