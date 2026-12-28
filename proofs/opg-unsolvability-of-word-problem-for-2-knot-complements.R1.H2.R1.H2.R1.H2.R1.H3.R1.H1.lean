import OMAReductions.R_opg_unsolvability_of_word_problem_for_2_knot_complements_R1_H2_R1_H2_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_opg_unsolvability_of_word_problem_for_2_knot_complements_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1

open Set
open scoped unitInterval

private abbrev PQ {X : Type} [TopologicalSpace X] (x y : X) :=
  Path.Homotopic.Quotient x y

private def restrictPath {X : Type} [TopologicalSpace X] {S : Set X}
    {x y : S} (p : Path x.val y.val) (hp : ∀ t, p t ∈ S) : Path x y where
  toFun t := ⟨p t, hp t⟩
  continuous_toFun := p.continuous.subtype_mk _
  source' := Subtype.ext p.source
  target' := Subtype.ext p.target

private def segmentPath {E : Type} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E]
    {S : Set E} (hS : Convex ℝ S) (x y : S) : Path x y :=
  restrictPath (Path.segment x.val y.val) (fun t =>
    hS.segment_subset x.property y.property
      (Path.range_segment x.val y.val ▸ Set.mem_range_self t))

private theorem convex_paths {E : Type} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E]
    {S : Set E} (hS : Convex ℝ S) {x y : S} (p q : Path x y) :
    p.Homotopic q := by
  let : ContractibleSpace S := hS.contractibleSpace ⟨x, x.property⟩
  exact SimplyConnectedSpace.paths_homotopic p q

private def subpath {X : Type} [TopologicalSpace X] {x y : X}
    (p : Path x y) (a b : I) : Path (p a) (p b) :=
  (segmentPath (convex_Icc (0 : ℝ) 1) a b).map p.continuous

private theorem subpath_mem {X : Type} [TopologicalSpace X] {x y : X}
    (p : Path x y) {a b : I} (hab : a ≤ b) (t : I) :
    ∃ u : I, a ≤ u ∧ u ≤ b ∧ subpath p a b t = p u := by
  refine ⟨segmentPath (convex_Icc (0 : ℝ) 1) a b t, ?_, ?_, rfl⟩
  · change (a : ℝ) ≤ Path.segment (a : ℝ) (b : ℝ) t
    have h : Path.segment (a : ℝ) (b : ℝ) t ∈ Set.Icc (a : ℝ) (b : ℝ) := by
      rw [← segment_eq_Icc (show (a : ℝ) ≤ b from hab), ← Path.range_segment]
      exact Set.mem_range_self t
    exact h.1
  · change Path.segment (a : ℝ) (b : ℝ) t ≤ (b : ℝ)
    have h : Path.segment (a : ℝ) (b : ℝ) t ∈ Set.Icc (a : ℝ) (b : ℝ) := by
      rw [← segment_eq_Icc (show (a : ℝ) ≤ b from hab), ← Path.range_segment]
      exact Set.mem_range_self t
    exact h.2

private theorem subpath_trans {X : Type} [TopologicalSpace X] {x y : X}
    (p : Path x y) (a b c : I) :
    ((subpath p a b).trans (subpath p b c)).Homotopic (subpath p a c) := by
  unfold subpath
  rw [← Path.map_trans]
  exact (convex_paths (convex_Icc (0 : ℝ) 1) _ _).map ⟨p, p.continuous⟩

private theorem subpath_zero_one {X : Type} [TopologicalSpace X] {x y : X} (p : Path x y) :
    subpath p 0 1 = p.cast p.source p.target := by
  apply Path.ext
  funext t
  change p (segmentPath (convex_Icc (0 : ℝ) 1) 0 1 t) = p t
  congr 1
  apply Subtype.ext
  change Path.segment (0 : ℝ) 1 t = (t : ℝ)
  simp [Path.segment, AffineMap.lineMap_apply]

private theorem subpath_self {X : Type} [TopologicalSpace X] {x y : X}
    (p : Path x y) (a : I) : subpath p a a = Path.refl (p a) := by
  apply Path.ext
  funext t
  change p (segmentPath (convex_Icc (0 : ℝ) 1) a a t) = p a
  congr 1
  apply Subtype.ext
  change Path.segment (a : ℝ) (a : ℝ) t = (a : ℝ)
  rw [Path.segment_same]
  rfl


private abbrev qmk {X : Type} [TopologicalSpace X] {x y : X} (p : Path x y) : PQ x y :=
  Path.Homotopic.Quotient.mk p

-- Quotient path concatenation runs in the opposite order to group multiplication.
private noncomputable def compare {X G : Type} [TopologicalSpace X] [Group G] {b x : X}
    (ρ : FundamentalGroup X b →* G) (a c : PQ b x) : G :=
  (ρ (FundamentalGroup.fromPath (a.trans c.symm)))⁻¹

private theorem compare_self {X G : Type} [TopologicalSpace X] [Group G] {b x : X}
    (ρ : FundamentalGroup X b →* G) (a : PQ b x) :
    compare ρ a a = 1 := by
  rw [compare, Path.Homotopic.Quotient.trans_symm]
  change (ρ 1)⁻¹ = 1
  rw [map_one, inv_one]

private theorem compare_trans {X G : Type} [TopologicalSpace X] [Group G] {b x : X}
    (ρ : FundamentalGroup X b →* G) (a c d : PQ b x) :
    compare ρ a c * compare ρ c d = compare ρ a d := by
  rw [compare, compare, compare, ← mul_inv_rev, ← map_mul, FundamentalGroup.mul_def]
  congr 2
  simp [Path.Homotopic.Quotient.trans_assoc, ← Path.Homotopic.Quotient.trans_assoc c.symm c d.symm]

private theorem compare_extend {X G : Type} [TopologicalSpace X] [Group G] {b x y : X}
    (ρ : FundamentalGroup X b →* G) (a c : PQ b x) (p : PQ x y) :
    compare ρ (a.trans p) (c.trans p) = compare ρ a c := by
  have hs : (c.trans p).symm = p.symm.trans c.symm := by
    induction c using Path.Homotopic.Quotient.ind with | mk c =>
    induction p using Path.Homotopic.Quotient.ind with | mk p =>
    rw [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_symm,
      ← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_symm,
      ← Path.Homotopic.Quotient.mk_trans, Path.trans_symm]
  rw [compare, compare, hs]
  congr 2
  simp [Path.Homotopic.Quotient.trans_assoc, ← Path.Homotopic.Quotient.trans_assoc p p.symm c.symm]

section Atlas

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {S : Set E} {b : S}

private def inConvex {B : Set E} (sub : B ⊆ S) (hB : Convex ℝ B)
    {x y : S} (hx : x.val ∈ B) (hy : y.val ∈ B) : Path x y :=
  (segmentPath hB (⟨x.val, hx⟩ : B) (⟨y.val, hy⟩ : B)).map
    (continuous_subtype_val.subtype_mk fun x : B => sub x.property)

private theorem inConvex_range {B : Set E} (sub : B ⊆ S) (hB : Convex ℝ B)
    {x y : S} (hx : x.val ∈ B) (hy : y.val ∈ B) :
    ∀ t, (inConvex sub hB hx hy t).val ∈ B := by
  intro t
  exact (segmentPath hB (⟨x.val, hx⟩ : B) (⟨y.val, hy⟩ : B) t).property

private theorem homotopy_in_convex {B : Set E} (sub : B ⊆ S) (hB : Convex ℝ B)
    {x y : S} {p q : Path x y} (hp : ∀ t, (p t).val ∈ B) (hq : ∀ t, (q t).val ∈ B) :
    p.Homotopic q := by
  let x' : B := ⟨x.val, p.source ▸ hp 0⟩
  let y' : B := ⟨y.val, p.target ▸ hp 1⟩
  let p' : Path x' y' := restrictPath (p.map continuous_subtype_val) hp
  let q' : Path x' y' := restrictPath (q.map continuous_subtype_val) hq
  have h := (convex_paths hB p' q').map
    (⟨fun z : B => (⟨z.val, sub z.property⟩ : S),
      continuous_subtype_val.subtype_mk _⟩ : C(B, S))
  have hp' : p'.map (continuous_subtype_val.subtype_mk (fun z : B => sub z.property)) = p :=
    DFunLike.ext _ _ (fun _ => rfl)
  have hq' : q'.map (continuous_subtype_val.subtype_mk (fun z : B => sub z.property)) = q :=
    DFunLike.ext _ _ (fun _ => rfl)
  exact hp' ▸ hq' ▸ h

private structure Chart (b : S) where
  center : S
  radius : ℝ
  pos : 0 < radius
  subset : Metric.ball center.val radius ⊆ S
  access : Path b center

private def Chart.ball (i : Chart b) : Set E := Metric.ball i.center.val i.radius

private def Chart.domain (i : Chart b) : Set S := Subtype.val ⁻¹' i.ball

private theorem Chart.open_domain (i : Chart b) : IsOpen i.domain :=
  Metric.isOpen_ball.preimage continuous_subtype_val

private theorem Chart.center_mem (i : Chart b) : i.center ∈ i.domain :=
  Metric.mem_ball_self i.pos

private def Chart.radial (i : Chart b) {x : S} (hx : x ∈ i.domain) : Path i.center x :=
  inConvex i.subset (convex_ball _ _) i.center_mem hx

private theorem Chart.radial_range (i : Chart b) {x : S} (hx : x ∈ i.domain) (t : I) :
    (i.radial hx t).val ∈ i.ball :=
  inConvex_range i.subset (convex_ball _ _) i.center_mem hx t

private noncomputable def Chart.sectionPath (i : Chart b) {x : S} (hx : x ∈ i.domain) : PQ b x :=
  (qmk i.access).trans (qmk (i.radial hx))

private theorem Chart.extend (i : Chart b) {x y : S} (hx : x ∈ i.domain) (hy : y ∈ i.domain)
    (p : Path x y) (hp : ∀ t, p t ∈ i.domain) :
    (i.sectionPath hx).trans (qmk p) = i.sectionPath hy := by
  have h : qmk ((i.radial hx).trans p) = qmk (i.radial hy) := by
    apply Path.Homotopic.Quotient.eq.mpr
    refine homotopy_in_convex i.subset (convex_ball _ _) (fun t => ?_) (i.radial_range hy)
    have hm := Set.mem_range_self (f := (i.radial hx).trans p) t
    rw [Path.trans_range] at hm
    rcases hm with ⟨z, hz⟩ | ⟨z, hz⟩
    · rw [← hz]
      exact i.radial_range hx z
    · rw [← hz]
      exact hp z
  rw [sectionPath, sectionPath, Path.Homotopic.Quotient.trans_assoc, ← Path.Homotopic.Quotient.mk_trans]
  exact congrArg ((qmk i.access).trans ·) h

-- A ball that meets the based path component lies in that component.
private def unreachable (b : S) : Set S := {x | ¬ Nonempty (Path b x)}

private theorem unreachable_isOpen (hs : IsOpen S) : IsOpen (unreachable b) := by
  rw [Metric.isOpen_iff]
  intro x hx
  obtain ⟨r, hr, hrS⟩ := Metric.isOpen_iff.mp hs x.val x.property
  refine ⟨r, hr, fun y hy ⟨p⟩ => hx ⟨?_⟩⟩
  exact p.trans (inConvex hrS (convex_ball _ _) hy (Metric.mem_ball_self hr))

private def cover (b : S) : Option (Chart b) → Set S
  | none => unreachable b
  | some i => i.domain

private theorem cover_isOpen (hs : IsOpen S) (i : Option (Chart b)) :
    IsOpen (cover b i) := by
  cases i with
  | none => exact unreachable_isOpen hs
  | some i => exact i.open_domain

private theorem cover_covers (hs : IsOpen S) (x : S) :
    ∃ i, x ∈ cover b i := by
  classical
  by_cases hx : Nonempty (Path b x)
  · obtain ⟨r, hr, hrS⟩ := Metric.isOpen_iff.mp hs x.val x.property
    let i : Chart b := ⟨x, r, hr, hrS, hx.some⟩
    exact ⟨some i, i.center_mem⟩
  · exact ⟨none, hx⟩

private theorem cover_some_reachable (i : Chart b) {x : S} (hx : x ∈ i.domain) :
    Nonempty (Path b x) :=
  ⟨i.access.trans (i.radial hx)⟩

variable {G : Type} [Group G]

private noncomputable def transition (ρ : FundamentalGroup S b →* G) :
    Option (Chart b) → Option (Chart b) → S → G
  | some i, some j, x => by
    classical
    exact if hi : x ∈ i.domain then
      if hj : x ∈ j.domain then compare ρ (i.sectionPath hi) (j.sectionPath hj) else 1
      else 1
  | _, _, _ => 1

private theorem transition_some (ρ : FundamentalGroup S b →* G)
    (i j : Chart b) (x : S) (hi : x ∈ i.domain) (hj : x ∈ j.domain) :
    transition ρ (some i) (some j) x = compare ρ (i.sectionPath hi) (j.sectionPath hj) := by
  simp [transition, hi, hj]

private theorem transition_self (ρ : FundamentalGroup S b →* G)
    (i : Option (Chart b)) (x : S) (hi : x ∈ cover b i) :
    transition ρ i i x = 1 := by
  cases i with
  | none => rfl
  | some i => rw [transition_some ρ i i x hi hi, compare_self]

private theorem transition_trans (ρ : FundamentalGroup S b →* G)
    (i j k : Option (Chart b)) (x : S)
    (hi : x ∈ cover b i) (hj : x ∈ cover b j) (hk : x ∈ cover b k) :
    transition ρ i j x * transition ρ j k x = transition ρ i k x := by
  cases i <;> cases j <;> cases k
  all_goals first
    | exact False.elim (hi (cover_some_reachable _ hj))
    | exact False.elim (hi (cover_some_reachable _ hk))
    | exact False.elim (hj (cover_some_reachable _ hi))
    | exact False.elim (hj (cover_some_reachable _ hk))
    | exact False.elim (hk (cover_some_reachable _ hi))
    | exact False.elim (hk (cover_some_reachable _ hj))
    | simp only [transition, one_mul, cover] at * <;>
      simp only [dif_pos hi, dif_pos hj, dif_pos hk, compare_trans]

private theorem transition_locallyConstant (ρ : FundamentalGroup S b →* G)
    (hs : IsOpen S) (i j : Option (Chart b)) (x : S)
    (hi : x ∈ cover b i) (hj : x ∈ cover b j) :
    ∃ V, IsOpen V ∧ x ∈ V ∧ ∀ y ∈ V, y ∈ cover b i → y ∈ cover b j →
      transition ρ i j y = transition ρ i j x := by
  refine ⟨cover b i ∩ cover b j, (cover_isOpen hs i).inter (cover_isOpen hs j),
    ⟨hi, hj⟩, fun y _ hyi hyj => ?_⟩
  cases i with
  | none => cases j <;> rfl
  | some i =>
    cases j with
    | none => rfl
    | some j =>
      let p : Path x y := inConvex (fun _ hz => i.subset hz.1)
        ((convex_ball i.center.val i.radius).inter (convex_ball j.center.val j.radius))
        ⟨hi, hj⟩ ⟨hyi, hyj⟩
      have hp (t : I) : (p t).val ∈ i.ball ∩ j.ball :=
        inConvex_range (fun _ hz => i.subset hz.1)
          ((convex_ball i.center.val i.radius).inter (convex_ball j.center.val j.radius))
          ⟨hi, hj⟩ ⟨hyi, hyj⟩ t
      rw [transition_some ρ i j y hyi hyj, transition_some ρ i j x hi hj,
        ← i.extend hi hyi p (fun t => (hp t).1), ← j.extend hj hyj p (fun t => (hp t).2),
        compare_extend]


private theorem chart_at (hs : IsOpen S) (x : S) (p : Path b x) :
    ∃ i : Chart b, x ∈ i.domain := by
  obtain ⟨r, hr, hrS⟩ := Metric.isOpen_iff.mp hs x.val x.property
  let i : Chart b := ⟨x, r, hr, hrS, p⟩
  exact ⟨i, i.center_mem⟩

private theorem base_chart (hs : IsOpen S) :
    ∃ (i : Chart b) (h : b ∈ i.domain), i.sectionPath h = qmk (Path.refl b) := by
  obtain ⟨r, hr, hrS⟩ := Metric.isOpen_iff.mp hs b.val b.property
  let i : Chart b := ⟨b, r, hr, hrS, Path.refl b⟩
  refine ⟨i, i.center_mem, ?_⟩
  have hrad : i.radial i.center_mem = Path.refl b := by
    ext t
    change Path.segment b.val b.val t = b.val
    rw [Path.segment_same]
    rfl
  change (qmk (Path.refl b)).trans (qmk (i.radial i.center_mem)) = qmk (Path.refl b)
  rw [hrad]
  exact Path.Homotopic.Quotient.refl_trans _

private theorem section_cast (i : Chart b) {x y : S} (h : y = x) (hx : x ∈ i.domain) :
    (i.sectionPath hx).cast rfl h = i.sectionPath (x := y) (by simpa only [h] using hx) := by
  subst y
  rfl

private def prefixPath (γ : Path b b) (t : I) : Path b (γ t) :=
  (subpath γ 0 t).cast γ.source.symm rfl

private theorem prefix_extend (γ : Path b b) (s t : I) :
    (qmk (prefixPath γ s)).trans (qmk (subpath γ s t)) = qmk (prefixPath γ t) := by
  rw [← Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.eq]
  exact (subpath_trans γ 0 s t).pathCast γ.source.symm rfl

private theorem prefix_zero (γ : Path b b) (t : I) (ht : t = 0) (hx : b = γ t) :
    (prefixPath γ t).cast rfl hx = Path.refl b := by
  subst t
  unfold prefixPath
  rw [subpath_self]
  exact DFunLike.ext _ _ (fun _ => hx.symm)

private theorem prefix_one (γ : Path b b) (t : I) (ht : t = 1) (hx : b = γ t) :
    (prefixPath γ t).cast rfl hx = γ := by
  subst t
  unfold prefixPath
  rw [subpath_zero_one]
  rfl

private theorem compare_cast (ρ : FundamentalGroup S b →* G) {x y : S} (h : y = x)
    (a c : PQ b x) : compare ρ (a.cast rfl h) (c.cast rfl h) = compare ρ a c := by
  subst y
  simp only [Path.Homotopic.Quotient.cast_rfl_rfl]

private theorem prod_steps (a d : ℕ → G) (h : ∀ k, a k * d k = a (k + 1)) (m : ℕ) :
    a 0 * ((List.finRange m).map (fun k : Fin m => d k.val)).prod = a m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.finRange_succ_last, List.map_append, List.prod_append, ← mul_assoc]
    simp only [List.map_map, List.map_singleton, List.prod_singleton, Fin.val_last]
    exact (congrArg (fun x => x * d m) ih).trans (h m)

-- Compare each chart path with the prefix of the loop and telescope the comparisons.
private theorem loopCode (hs : IsOpen S) (ρ : FundamentalGroup S b →* G)
    (i₀ : Chart b) (hb : b ∈ i₀.domain) (hbase : i₀.sectionPath hb = qmk (Path.refl b))
    (γ : Path b b) :
    ∃ (m : ℕ) (t : Fin (m + 2) → I) (α : Fin (m + 1) → Option (Chart b)),
      (t 0 = 0 ∧ t (Fin.last (m + 1)) = 1 ∧
       (∀ k : Fin (m + 1), t k.castSucc ≤ t k.succ) ∧
       (∀ k : Fin (m + 1), ∀ u : I, t k.castSucc ≤ u → u ≤ t k.succ →
         γ u ∈ cover b (α k))) ∧
      transition ρ (some i₀) (α 0) b *
        ((List.finRange m).map (fun k : Fin m =>
          transition ρ (α k.castSucc) (α k.succ) (γ (t k.succ.castSucc)))).prod *
        transition ρ (α (Fin.last m)) (some i₀) b =
        (ρ (FundamentalGroup.fromPath (qmk γ)))⁻¹ := by
  obtain ⟨t, ht0, hmono, ⟨m, hlast⟩, hpart⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval
      (c := fun i : Chart b => γ ⁻¹' i.domain)
      (fun i => i.open_domain.preimage γ.continuous)
      (fun u _ => by
        obtain ⟨i, hi⟩ := chart_at hs (γ u) (prefixPath γ u)
        exact mem_iUnion.mpr ⟨i, hi⟩)
  choose A hA using hpart
  have hstart (k : ℕ) : γ (t k) ∈ (A k).domain :=
    hA k ⟨le_rfl, hmono (Nat.le_succ k)⟩
  have hend (k : ℕ) : γ (t (k+1)) ∈ (A k).domain :=
    hA k ⟨hmono (Nat.le_succ k), le_rfl⟩
  let a (k : ℕ) := compare ρ (qmk (prefixPath γ (t k))) ((A k).sectionPath (hstart k))
  let d (k : ℕ) := transition ρ (some (A k)) (some (A (k+1))) (γ (t (k+1)))
  have heval (k : ℕ) : a k =
      compare ρ (qmk (prefixPath γ (t (k+1)))) ((A k).sectionPath (hend k)) := by
    have hpath (s : I) : subpath γ (t k) (t (k+1)) s ∈ (A k).domain := by
      obtain ⟨u, h₁, h₂, hγ⟩ := subpath_mem γ (hmono (Nat.le_succ k)) s
      rw [hγ]
      exact hA k ⟨h₁, h₂⟩
    dsimp only [a]
    rw [← prefix_extend γ (t k) (t (k+1)),
      ← (A k).extend (hstart k) (hend k) _ hpath, compare_extend]
  have hstep (k : ℕ) : a k * d k = a (k + 1) := by
    rw [heval k]
    dsimp only [d]
    rw [transition_some ρ _ _ _ (hend k) (hstart (k+1)), compare_trans]
  have hx₀ : b = γ (t 0) := by rw [ht0, γ.source]
  have hi₀ : b ∈ (A 0).domain := Eq.mpr (congrArg (fun x : S => x ∈ (A 0).domain) hx₀) (hstart 0)
  have hfirst : transition ρ (some i₀) (some (A 0)) b = a 0 := by
    dsimp only [a]
    rw [transition_some ρ _ _ _ hb hi₀, ← compare_cast ρ hx₀,
      ← Path.Homotopic.Quotient.mk_cast, prefix_zero γ _ ht0, section_cast, hbase]
  have htlast : t (m+1) = 1 := hlast _ (Nat.le_succ m)
  have hx₁ : b = γ (t (m+1)) := by rw [htlast, γ.target]
  have hi₁ : b ∈ (A m).domain := Eq.mpr (congrArg (fun x : S => x ∈ (A m).domain) hx₁) (hend m)
  have hfinal : a m * transition ρ (some (A m)) (some i₀) b =
      (ρ (FundamentalGroup.fromPath (qmk γ)))⁻¹ := by
    rw [heval m, ← compare_cast ρ hx₁, ← Path.Homotopic.Quotient.mk_cast,
      prefix_one γ _ htlast, section_cast, transition_some ρ _ _ _ hi₁ hb, compare_trans, hbase]
    change compare ρ (qmk γ) (qmk (Path.refl b)) = _
    unfold compare
    have hs : (qmk (Path.refl b)).symm = Path.Homotopic.Quotient.refl b := rfl
    rw [hs, Path.Homotopic.Quotient.trans_refl]
  refine ⟨m, fun k => t k.val, fun k => some (A k.val), ⟨ht0, htlast,
    fun k => hmono (Nat.le_succ k.val), fun k u hu hv => hA k.val ⟨hu, hv⟩⟩, ?_⟩
  change transition ρ (some i₀) (some (A 0)) b *
    ((List.finRange m).map (fun k : Fin m => d k.val)).prod *
    transition ρ (some (A m)) (some i₀) b = _
  rw [hfirst, prod_steps a d hstep, hfinal]

end Atlas

end OMA.P_opg_unsolvability_of_word_problem_for_2_knot_complements_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1

open OMA.P_opg_unsolvability_of_word_problem_for_2_knot_complements_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1 in
theorem OMA.solution : OMA.R_opg_unsolvability_of_word_problem_for_2_knot_complements_R1_H2_R1_H2_R1_H2_R1_H3_R1.H1 := by
  intro S hs x₀ G _ ρ
  obtain ⟨i, hi, he⟩ := base_chart (b := x₀) hs
  exact ⟨Option (Chart x₀), cover x₀, some i, transition ρ, hi,
    ⟨cover_isOpen hs, cover_covers hs, transition_locallyConstant ρ hs,
      transition_self ρ, transition_trans ρ⟩, loopCode hs ρ i hi he⟩
