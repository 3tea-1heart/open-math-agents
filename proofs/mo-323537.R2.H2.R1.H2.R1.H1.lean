import OMAReductions.R_mo_323537_R2_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Proof of `mo-323537.R2.H2.R1.H2.R1.H1`

1. Properization: replace the locally compact metric with the `r`-chain metric `cd r`,
   preserving uniformity and the small-displacement dense-orbit hypothesis while making
   every closed ball compact.
2. Van Dantzig-van der Waerden isometry group: endow `Y ≃ᵢ Y` with the pointwise
   convergence topology (`PtIso Y`), prove it is a locally compact, sigma-compact,
   second-countable T2 topological group acting continuously and transitively on `Y`
   with compact stabilizer, and construct the shrinking compact symmetric normal sets
   `C n = {f | ∀ z, dist z (f z) ≤ 1 / (n + 1)}`.
-/

noncomputable section

namespace OMA.P_mo_323537_R2_H2_R1_H2_R1_H1

section Properization

variable {X : Type} [MetricSpace X]

inductive Ch (r : ℝ) : X → X → ℝ → Prop
  | refl (x : X) : Ch r x x 0
  | step {x y z : X} {S : ℝ} : Ch r x y S → dist y z < r → Ch r x z (S + dist y z)

theorem Ch.dist_le {r : ℝ} {x y : X} {S : ℝ} (h : Ch r x y S) : dist x y ≤ S := by
  induction h with
  | refl => simp
  | step _ _ ih => exact (dist_triangle _ _ _).trans (by linarith)

theorem Ch.nonneg {r : ℝ} {x y : X} {S : ℝ} (h : Ch r x y S) : 0 ≤ S :=
  dist_nonneg.trans h.dist_le

theorem Ch.single {r : ℝ} {x y : X} (h : dist x y < r) : Ch r x y (dist x y) := by
  have := Ch.step (Ch.refl x) h
  simpa using this

theorem Ch.trans {r : ℝ} {x y z : X} {S T : ℝ} (h1 : Ch r x y S) (h2 : Ch r y z T) :
    Ch r x z (S + T) := by
  induction h2 with
  | refl => simpa using h1
  | step _ hs ih =>
    have := Ch.step ih hs
    rwa [add_assoc] at this

theorem Ch.symm {r : ℝ} {x y : X} {S : ℝ} (h : Ch r x y S) : Ch r y x S := by
  induction h with
  | refl => exact Ch.refl _
  | @step y z S _ hs ih =>
    have h1 : Ch r z y (dist z y) := Ch.single (by rwa [dist_comm])
    have := h1.trans ih
    rwa [dist_comm, add_comm] at this

theorem Ch.map {r : ℝ} (f : X ≃ᵢ X) {x y : X} {S : ℝ} (h : Ch r x y S) :
    Ch r (f x) (f y) S := by
  induction h with
  | refl => exact Ch.refl _
  | step _ hs ih =>
    have := Ch.step ih (by rwa [f.dist_eq])
    rwa [f.dist_eq] at this

def Conn (X : Type) [MetricSpace X] (r : ℝ) : Prop := ∀ x y : X, ∃ S, Ch r x y S

def cd (r : ℝ) (x y : X) : ℝ := sInf {S | Ch r x y S}

theorem bdd (r : ℝ) (x y : X) : BddBelow {S | Ch r x y S} := ⟨0, fun _ h => Ch.nonneg h⟩

theorem cd_le {r : ℝ} {x y : X} {S : ℝ} (h : Ch r x y S) : cd r x y ≤ S :=
  csInf_le (bdd r x y) h

theorem le_cd {r : ℝ} (hc : Conn X r) (x y : X) : dist x y ≤ cd r x y :=
  le_csInf (hc x y) fun _ h => Ch.dist_le h

theorem cd_eq_of_lt {r : ℝ} (hc : Conn X r) {x y : X} (h : dist x y < r) :
    cd r x y = dist x y :=
  le_antisymm (cd_le (Ch.single h)) (le_cd hc x y)

theorem cd_comm (r : ℝ) (x y : X) : cd r x y = cd r y x := by
  unfold cd
  congr 1
  ext S
  exact ⟨Ch.symm, Ch.symm⟩

theorem cd_triangle {r : ℝ} (hc : Conn X r) (x y z : X) : cd r x z ≤ cd r x y + cd r y z := by
  have key : ∀ S, Ch r x y S → ∀ T, Ch r y z T → cd r x z ≤ S + T :=
    fun S hS T hT => cd_le (hS.trans hT)
  have h1 : ∀ T, Ch r y z T → cd r x z - T ≤ cd r x y := by
    intro T hT
    apply le_csInf (hc x y)
    intro S hS
    have := key S hS T hT
    linarith
  have h2 : cd r x z - cd r x y ≤ cd r y z := by
    apply le_csInf (hc y z)
    intro T hT
    have := h1 T hT
    linarith
  linarith

theorem cd_map {r : ℝ} (f : X ≃ᵢ X) (x y : X) : cd r (f x) (f y) = cd r x y := by
  unfold cd
  congr 1
  ext S
  constructor
  · intro h
    have := h.map f.symm
    simpa using this
  · intro h
    exact h.map f

def Re (X : Type) (_r : ℝ) : Type := X

def toRe (r : ℝ) (x : X) : Re X r := x

def ofRe {r : ℝ} (x : Re X r) : X := x

instance instMetric (r : ℝ) [hr : Fact (Conn X r)] : MetricSpace (Re X r) where
  dist x y := cd r (ofRe x) (ofRe y)
  dist_self x := le_antisymm (cd_le (Ch.refl _)) (dist_nonneg.trans (le_cd hr.out _ _))
  dist_comm x y := cd_comm r _ _
  dist_triangle x y z := cd_triangle hr.out _ _ _
  eq_of_dist_eq_zero {x y} h := by
    have h1 := le_cd hr.out (ofRe x) (ofRe y)
    have h2 : dist (ofRe x) (ofRe y) = 0 := le_antisymm (h1.trans (le_of_eq h)) dist_nonneg
    have h3 : ofRe x = ofRe y := dist_eq_zero.mp h2
    exact h3

theorem dist_re (r : ℝ) [Fact (Conn X r)] (x y : Re X r) :
    dist x y = cd r (ofRe x) (ofRe y) := rfl

def liftIso (r : ℝ) [Fact (Conn X r)] (f : X ≃ᵢ X) : Re X r ≃ᵢ Re X r where
  toEquiv := f.toEquiv
  isometry_toFun := Isometry.of_dist_eq fun x y => by
    rw [dist_re, dist_re]
    exact cd_map f (ofRe x) (ofRe y)

def liftHom (r : ℝ) [Fact (Conn X r)] : (X ≃ᵢ X) →* (Re X r ≃ᵢ Re X r) where
  toFun := liftIso r
  map_one' := by ext; rfl
  map_mul' _ _ := by ext; rfl

theorem liftHom_apply (r : ℝ) [Fact (Conn X r)] (f : X ≃ᵢ X) (x : Re X r) :
    ofRe (liftHom r f x) = f (ofRe x) := rfl

def B (r : ℝ) (w : X) : ℕ → Set X
  | 0 => {w}
  | k + 1 => {z | ∃ y ∈ B r w k, dist y z < r}

theorem mem_B_zero (r : ℝ) (w : X) : w ∈ B r w 0 := Set.mem_singleton w

theorem mem_B_succ {r : ℝ} {w y z : X} {k : ℕ} (hy : y ∈ B r w k) (h : dist y z < r) :
    z ∈ B r w (k + 1) := ⟨y, hy, h⟩

theorem walk {r : ℝ} (hr : 0 < r) {w z : X} {S : ℝ} (h : Ch r w z S) :
    ∃ k : ℕ, ∃ y ∈ B r w k, dist y z < r / 2 ∧ (k : ℝ) * (r / 4) + dist y z ≤ S := by
  induction h with
  | refl => exact ⟨0, w, mem_B_zero r w, by rw [dist_self]; linarith, by simp⟩
  | @step z' z S _ hs ih =>
    obtain ⟨k, y, hy, hyz, hk⟩ := ih
    by_cases hc : dist y z < r / 2
    · refine ⟨k, y, hy, hc, ?_⟩
      have := dist_triangle y z' z
      linarith
    · push Not at hc
      have hz' : z' ∈ B r w (k + 1) := mem_B_succ hy (by linarith)
      have hz : z ∈ B r w (k + 1 + 1) := mem_B_succ hz' hs
      refine ⟨k + 1 + 1, z, hz, by rw [dist_self]; linarith, ?_⟩
      have := dist_triangle y z' z
      push_cast
      simp only [dist_self, add_zero]
      linarith

theorem B_compact {r : ℝ} (hr : 0 < r) (hcpt : ∀ y : X, IsCompact (Metric.closedBall y (2 * r)))
    (w : X) : ∀ k, ∃ C : Set X, IsCompact C ∧ B r w k ⊆ C := by
  intro k
  induction k with
  | zero => exact ⟨{w}, isCompact_singleton, fun z hz => hz⟩
  | succ k ih =>
    obtain ⟨C, hC, hBC⟩ := ih
    obtain ⟨t, -, htf, hcov⟩ := finite_cover_balls_of_compact hC hr
    refine ⟨⋃ p ∈ t, Metric.closedBall p (2 * r), htf.isCompact_biUnion fun p _ => hcpt p, ?_⟩
    rintro z ⟨y, hy, hyz⟩
    have hyC := hcov (hBC hy)
    simp only [Set.mem_iUnion] at hyC ⊢
    obtain ⟨p, hp, hyp⟩ := hyC
    refine ⟨p, hp, ?_⟩
    rw [Metric.mem_closedBall]
    rw [Metric.mem_ball] at hyp
    have := dist_triangle z y p
    rw [dist_comm z y] at this
    linarith

end Properization

section PointwiseIsoGroup

variable (Y : Type) [MetricSpace Y]

/-- Isometry group of `Y` endowed with the pointwise convergence topology. -/
def PtIso (Y : Type) [MetricSpace Y] : Type := Y ≃ᵢ Y

instance instGroupPtIso : Group (PtIso Y) :=
  inferInstanceAs (Group (Y ≃ᵢ Y))

instance instTopPtIso : TopologicalSpace (PtIso Y) :=
  TopologicalSpace.induced (fun f : Y ≃ᵢ Y => (f : Y → Y)) inferInstance

def ptIsoHom : PtIso Y →* (Y ≃ᵢ Y) := MonoidHom.id (Y ≃ᵢ Y)

theorem ptIso_isInducing : Topology.IsInducing (fun f : PtIso Y => (ptIsoHom Y f : Y → Y)) :=
  ⟨rfl⟩

theorem ptIso_continuous_eval (y : Y) : Continuous (fun f : PtIso Y => ptIsoHom Y f y) :=
  (continuous_apply y).comp continuous_induced_dom

instance instT2PtIso : T2Space (PtIso Y) where
  t2 f g hfg := by
    have hne : ∃ y : Y, ptIsoHom Y f y ≠ ptIsoHom Y g y := by
      by_contra hall
      push Not at hall
      exact hfg (IsometryEquiv.ext hall)
    obtain ⟨y, hy⟩ := hne
    obtain ⟨U, V, hUo, hVo, hfU, hgV, hdisj⟩ := t2_separation hy
    refine ⟨(fun h : PtIso Y => ptIsoHom Y h y) ⁻¹' U,
      (fun h : PtIso Y => ptIsoHom Y h y) ⁻¹' V,
      hUo.preimage (ptIso_continuous_eval Y y),
      hVo.preimage (ptIso_continuous_eval Y y), hfU, hgV,
      hdisj.preimage _⟩

instance instTopGroupPtIso : IsTopologicalGroup (PtIso Y) where
  continuous_mul := by
    rw [(ptIso_isInducing Y).continuous_iff]
    refine continuous_pi fun y => ?_
    rw [continuous_iff_continuousAt]
    rintro ⟨f₀, g₀⟩
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    have h1 : {p : PtIso Y × PtIso Y | dist (ptIsoHom Y p.1 (ptIsoHom Y g₀ y)) (ptIsoHom Y f₀ (ptIsoHom Y g₀ y)) < ε / 2} ∈ nhds (f₀, g₀) :=
      ((Metric.isOpen_ball.preimage ((ptIso_continuous_eval Y (ptIsoHom Y g₀ y)).comp continuous_fst))).mem_nhds
        (by simp [half_pos hε])
    have h2 : {p : PtIso Y × PtIso Y | dist (ptIsoHom Y p.2 y) (ptIsoHom Y g₀ y) < ε / 2} ∈ nhds (f₀, g₀) :=
      ((Metric.isOpen_ball.preimage ((ptIso_continuous_eval Y y).comp continuous_snd))).mem_nhds
        (by simp [half_pos hε])
    filter_upwards [h1, h2] with p hp1 hp2
    change dist (ptIsoHom Y p.1 (ptIsoHom Y p.2 y)) (ptIsoHom Y f₀ (ptIsoHom Y g₀ y)) < ε
    have ht := dist_triangle (ptIsoHom Y p.1 (ptIsoHom Y p.2 y))
      (ptIsoHom Y p.1 (ptIsoHom Y g₀ y)) (ptIsoHom Y f₀ (ptIsoHom Y g₀ y))
    rw [(ptIsoHom Y p.1).isometry.dist_eq] at ht
    linarith
  continuous_inv := by
    rw [(ptIso_isInducing Y).continuous_iff]
    refine continuous_pi fun y => ?_
    rw [continuous_iff_continuousAt]
    intro f₀
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    have h1 : {f : PtIso Y | dist (ptIsoHom Y f ((ptIsoHom Y f₀)⁻¹ y)) (ptIsoHom Y f₀ ((ptIsoHom Y f₀)⁻¹ y)) < ε} ∈ nhds f₀ :=
      (Metric.isOpen_ball.preimage (ptIso_continuous_eval Y ((ptIsoHom Y f₀)⁻¹ y))).mem_nhds
        (by simp [hε])
    filter_upwards [h1] with f hf
    change dist ((ptIsoHom Y f)⁻¹ y) ((ptIsoHom Y f₀)⁻¹ y) < ε
    rw [← (ptIsoHom Y f).isometry.dist_eq, IsometryEquiv.apply_inv_self]
    have hf' : dist (ptIsoHom Y f ((ptIsoHom Y f₀)⁻¹ y)) y < ε := by
      simpa [IsometryEquiv.apply_inv_self] using hf
    rwa [dist_comm]

theorem ptIso_isCompact_ball [ProperSpace Y] (o : Y) (R : ℝ) :
    IsCompact {f : PtIso Y | dist (ptIsoHom Y f o) o ≤ R} := by
  rw [isCompact_iff_ultrafilter_le_nhds']
  intro U hU
  have hlim_fwd : ∀ x : Y, ∃ gx : Y, Filter.Tendsto (fun f : PtIso Y => ptIsoHom Y f x) U (nhds gx) := by
    intro x
    have hmem : Metric.closedBall o (dist x o + R) ∈ U.map (fun f : PtIso Y => ptIsoHom Y f x) := by
      rw [Ultrafilter.mem_map]
      refine Filter.mem_of_superset hU fun f hf => ?_
      change dist (ptIsoHom Y f x) o ≤ dist x o + R
      have hf' : dist (ptIsoHom Y f o) o ≤ R := hf
      have ht := dist_triangle (ptIsoHom Y f x) (ptIsoHom Y f o) o
      rw [(ptIsoHom Y f).isometry.dist_eq] at ht
      linarith
    obtain ⟨gx, _, hgx⟩ := (isCompact_closedBall o (dist x o + R)).ultrafilter_le_nhds' _ hmem
    exact ⟨gx, hgx⟩
  have hlim_inv : ∀ x : Y, ∃ hx : Y, Filter.Tendsto (fun f : PtIso Y => (ptIsoHom Y f)⁻¹ x) U (nhds hx) := by
    intro x
    have hmem : Metric.closedBall o (dist x o + R) ∈ U.map (fun f : PtIso Y => (ptIsoHom Y f)⁻¹ x) := by
      rw [Ultrafilter.mem_map]
      refine Filter.mem_of_superset hU fun f hf => ?_
      change dist ((ptIsoHom Y f)⁻¹ x) o ≤ dist x o + R
      have hf' : dist (ptIsoHom Y f o) o ≤ R := hf
      have h1 : dist ((ptIsoHom Y f)⁻¹ x) o = dist x (ptIsoHom Y f o) := by
        rw [← (ptIsoHom Y f).isometry.dist_eq, IsometryEquiv.apply_inv_self]
      rw [h1]
      have ht := dist_triangle x o (ptIsoHom Y f o)
      rw [dist_comm o (ptIsoHom Y f o)] at ht
      linarith
    obtain ⟨hx, _, hhx⟩ := (isCompact_closedBall o (dist x o + R)).ultrafilter_le_nhds' _ hmem
    exact ⟨hx, hhx⟩
  choose g hg using hlim_fwd
  choose h hh using hlim_inv
  have hg_iso : ∀ x y : Y, dist (g x) (g y) = dist x y := by
    intro x y
    have h1 := (hg x).dist (hg y)
    have h2 : Filter.Tendsto (fun f : PtIso Y => dist (ptIsoHom Y f x) (ptIsoHom Y f y)) U (nhds (dist x y)) := by
      simp_rw [(ptIsoHom Y _).isometry.dist_eq]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique h1 h2
  have hhg : ∀ x : Y, h (g x) = x := by
    intro x
    have h1 := (hh (g x)).dist (tendsto_const_nhds (x := x))
    have h2 : Filter.Tendsto (fun f : PtIso Y => dist ((ptIsoHom Y f)⁻¹ (g x)) x) U (nhds 0) := by
      have heq : (fun f : PtIso Y => dist ((ptIsoHom Y f)⁻¹ (g x)) x) =
          (fun f : PtIso Y => dist (g x) (ptIsoHom Y f x)) := by
        ext f
        rw [← (ptIsoHom Y f).isometry.dist_eq, IsometryEquiv.apply_inv_self]
      rw [heq]
      have h3 := (tendsto_const_nhds (x := g x)).dist (hg x)
      simpa [dist_self] using h3
    exact dist_eq_zero.mp (tendsto_nhds_unique h1 h2)
  have hgh : ∀ x : Y, g (h x) = x := by
    intro x
    have h1 := (hg (h x)).dist (tendsto_const_nhds (x := x))
    have h2 : Filter.Tendsto (fun f : PtIso Y => dist (ptIsoHom Y f (h x)) x) U (nhds 0) := by
      have heq : (fun f : PtIso Y => dist (ptIsoHom Y f (h x)) x) =
          (fun f : PtIso Y => dist (h x) ((ptIsoHom Y f)⁻¹ x)) := by
        ext f
        rw [← (ptIsoHom Y f).symm.isometry.dist_eq, IsometryEquiv.symm_apply_apply]
        rfl
      rw [heq]
      have h3 := (tendsto_const_nhds (x := h x)).dist (hh x)
      simpa [dist_self] using h3
    exact dist_eq_zero.mp (tendsto_nhds_unique h1 h2)
  let γ : PtIso Y :=
    { toFun := g
      invFun := h
      left_inv := hhg
      right_inv := hgh
      isometry_toFun := Isometry.of_dist_eq hg_iso }
  refine ⟨γ, ?_, ?_⟩
  · change dist (g o) o ≤ R
    have h1 := (hg o).dist (tendsto_const_nhds (x := o))
    exact le_of_tendsto h1 hU
  · change Filter.Tendsto id (U : Filter (PtIso Y)) (nhds γ)
    rw [nhds_induced, Filter.tendsto_comap_iff, tendsto_pi_nhds]
    exact hg

theorem ptIso_locallyCompact [ProperSpace Y] [Nonempty Y] : LocallyCompactSpace (PtIso Y) := by
  obtain ⟨o⟩ := ‹Nonempty Y›
  refine ⟨fun f U hU => ?_⟩
  have hball : {g : PtIso Y | dist (ptIsoHom Y g o) o ≤ dist (ptIsoHom Y f o) o + 1} ∈ nhds f := by
    have hopen : IsOpen {g : PtIso Y | dist (ptIsoHom Y g o) (ptIsoHom Y f o) < 1} :=
      Metric.isOpen_ball.preimage (ptIso_continuous_eval Y o)
    refine Filter.mem_of_superset (hopen.mem_nhds (by simp)) fun g hg => ?_
    change dist (ptIsoHom Y g o) o ≤ dist (ptIsoHom Y f o) o + 1
    have hg' : dist (ptIsoHom Y g o) (ptIsoHom Y f o) < 1 := hg
    have ht := dist_triangle (ptIsoHom Y g o) (ptIsoHom Y f o) o
    linarith
  obtain ⟨V, ⟨hVnhds, hVc⟩, hVU⟩ := (closed_nhds_basis f).mem_iff.mp hU
  refine ⟨V ∩ {g : PtIso Y | dist (ptIsoHom Y g o) o ≤ dist (ptIsoHom Y f o) o + 1},
    Filter.inter_mem hVnhds hball, Set.inter_subset_left.trans hVU,
    (ptIso_isCompact_ball Y o _).inter_left hVc⟩

theorem ptIso_sigmaCompact [ProperSpace Y] [Nonempty Y] : SigmaCompactSpace (PtIso Y) := by
  obtain ⟨o⟩ := ‹Nonempty Y›
  refine ⟨⟨fun n : ℕ => {f : PtIso Y | dist (ptIsoHom Y f o) o ≤ (n : ℝ)},
    fun n => ptIso_isCompact_ball Y o n, ?_⟩⟩
  ext f
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  exact exists_nat_ge (dist (ptIsoHom Y f o) o)

theorem ptIso_secondCountable [ProperSpace Y] : SecondCountableTopology (PtIso Y) := by
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense Y
  have : Countable D := hDc.to_subtype
  let res : PtIso Y → (D → Y) := fun f d => ptIsoHom Y f d.1
  have hind : Topology.IsInducing res := by
    rw [Topology.isInducing_iff_nhds]
    intro f
    apply le_antisymm
    · rw [← Filter.tendsto_iff_comap, tendsto_pi_nhds]
      intro d
      exact (ptIso_continuous_eval Y d.1).continuousAt
    · rw [nhds_induced, ← Filter.tendsto_iff_comap, tendsto_pi_nhds]
      intro y
      rw [Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨d, hdD, hyd⟩ := Metric.mem_closure_iff.mp (hDd y) (ε / 3) (by positivity)
      have hopen : IsOpen ((fun p : D → Y => p ⟨d, hdD⟩) ⁻¹' Metric.ball (ptIsoHom Y f d) (ε / 3)) :=
        Metric.isOpen_ball.preimage (continuous_apply (⟨d, hdD⟩ : D))
      have hmem : res ⁻¹' ((fun p : D → Y => p ⟨d, hdD⟩) ⁻¹' Metric.ball (ptIsoHom Y f d) (ε / 3)) ∈
          Filter.comap res (nhds (res f)) :=
        Filter.preimage_mem_comap (hopen.mem_nhds (by simp [res, div_pos hε three_pos]))
      filter_upwards [hmem] with g hg
      have hg' : dist (ptIsoHom Y g d) (ptIsoHom Y f d) < ε / 3 := hg
      have h1 := dist_triangle4 (ptIsoHom Y g y) (ptIsoHom Y g d) (ptIsoHom Y f d) (ptIsoHom Y f y)
      rw [(ptIsoHom Y g).isometry.dist_eq, (ptIsoHom Y f).isometry.dist_eq, dist_comm d y] at h1
      change dist (ptIsoHom Y g y) (ptIsoHom Y f y) < ε
      linarith
  exact hind.secondCountableTopology

end PointwiseIsoGroup

end OMA.P_mo_323537_R2_H2_R1_H2_R1_H1

open OMA.P_mo_323537_R2_H2_R1_H2_R1_H1 in
theorem OMA.solution : OMA.R_mo_323537_R2_H2_R1_H2_R1.H1 := by
  intro X _ _ hX hyp
  obtain ⟨x0⟩ := hX
  obtain ⟨K0, hK0, hK0n⟩ := exists_compact_mem_nhds x0
  obtain ⟨ε0, hε0, hball⟩ := Metric.mem_nhds_iff.mp hK0n
  have hc0 : IsCompact (Metric.closedBall x0 (ε0 / 2)) :=
    hK0.of_isClosed_subset Metric.isClosed_closedBall
      ((Metric.closedBall_subset_ball (half_lt_self hε0)).trans hball)
  have hcpt : ∀ y : X, IsCompact (Metric.closedBall y (ε0 / 4)) := by
    intro y
    obtain ⟨f, -, hf⟩ := hyp 1 (ε0 / 4) one_pos (by positivity) x0 y
    have himg : IsCompact (f '' Metric.closedBall x0 (ε0 / 2)) := hc0.image f.continuous
    rw [f.image_closedBall] at himg
    apply himg.of_isClosed_subset Metric.isClosed_closedBall
    intro z hz
    rw [Metric.mem_closedBall] at hz ⊢
    have := dist_triangle z y (f x0)
    rw [dist_comm y (f x0)] at this
    linarith
  set r : ℝ := ε0 / 8 with hr_def
  have hr : 0 < r := by positivity
  have h2r : 2 * r = ε0 / 4 := by rw [hr_def]; ring
  have hconn : Conn X r := by
    intro x y
    obtain ⟨f, hf, hfd⟩ := hyp r r hr hr x y
    have hmove : ∀ g ∈ Subgroup.closure {f : X ≃ᵢ X | ∀ z, dist z (f z) < r},
        ∀ z, ∃ S, Ch r z (g z) S := by
      intro g hg
      induction hg using Subgroup.closure_induction with
      | mem g hg => exact fun z => ⟨_, Ch.single (hg z)⟩
      | one => exact fun z => ⟨0, Ch.refl z⟩
      | mul g h _ _ ihg ihh =>
        intro z
        obtain ⟨S, hS⟩ := ihh z
        obtain ⟨T, hT⟩ := ihg (h z)
        exact ⟨S + T, by rw [IsometryEquiv.mul_apply]; exact hS.trans hT⟩
      | inv g _ ihg =>
        intro z
        obtain ⟨S, hS⟩ := ihg (g⁻¹ z)
        rw [IsometryEquiv.apply_inv_self] at hS
        exact ⟨S, hS.symm⟩
    obtain ⟨S, hS⟩ := hmove f hf x
    exact ⟨_, Ch.step hS hfd⟩
  have : Fact (Conn X r) := ⟨hconn⟩
  have hdr : ∀ a b : Re X r, dist a b = cd r (ofRe a) (ofRe b) := dist_re r
  have huc1 : UniformContinuous (toRe r : X → Re X r) := by
    rw [Metric.uniformContinuous_iff]
    intro ε hε
    refine ⟨min ε r, lt_min hε hr, fun {a b} hab => ?_⟩
    rw [hdr]
    change cd r a b < ε
    rw [cd_eq_of_lt hconn (lt_of_lt_of_le hab (min_le_right _ _))]
    exact lt_of_lt_of_le hab (min_le_left _ _)
  have huc2 : UniformContinuous (ofRe : Re X r → X) := by
    rw [Metric.uniformContinuous_iff]
    intro ε hε
    refine ⟨ε, hε, fun {a b} hab => ?_⟩
    rw [hdr] at hab
    exact lt_of_le_of_lt (le_cd hconn _ _) hab
  have hPropY : ProperSpace (Re X r) := by
    refine ⟨fun w R => ?_⟩
    have hBc := fun k => B_compact hr (fun y => by rw [h2r]; exact hcpt y) (ofRe w) k
    choose C hCc hBC using hBc
    obtain ⟨N, hN⟩ := exists_nat_gt (4 * (R + 1) / r)
    have hK : IsCompact (⋃ k ∈ Finset.range (N + 2), C k) :=
      (Finset.range (N + 2)).isCompact_biUnion fun k _ => hCc k
    have hK' : IsCompact (toRe r '' ⋃ k ∈ Finset.range (N + 2), C k) := hK.image huc1.continuous
    apply hK'.of_isClosed_subset Metric.isClosed_closedBall
    intro z hz
    rw [Metric.mem_closedBall, hdr, cd_comm] at hz
    have hlt : sInf {S | Ch r (ofRe w) (ofRe z) S} < R + 1 := by
      change cd r (ofRe w) (ofRe z) < R + 1
      linarith
    obtain ⟨S, hS, hSlt⟩ := exists_lt_of_csInf_lt (hconn (ofRe w) (ofRe z)) hlt
    obtain ⟨k, y, hy, hyz, hk⟩ := walk hr hS
    have hyz0 := dist_nonneg (x := y) (y := ofRe z)
    have hkN : (k : ℝ) < N := by
      rw [div_lt_iff₀ hr] at hN
      by_contra hcon
      push Not at hcon
      have := mul_le_mul_of_nonneg_right hcon hr.le
      nlinarith
    have hkN' : k < N := by exact_mod_cast hkN
    refine ⟨ofRe z, ?_, rfl⟩
    simp only [Set.mem_iUnion, Finset.mem_range]
    exact ⟨k + 1, by omega, hBC (k + 1) (mem_B_succ hy (by linarith))⟩
  have hy_trans : ∀ ε δ : ℝ, 0 < ε → 0 < δ → ∀ a b : Re X r,
      ∃ f ∈ Subgroup.closure {f : Re X r ≃ᵢ Re X r | ∀ z, dist z (f z) < ε}, dist (f a) b < δ := by
    intro ε δ hε hδ a b
    obtain ⟨f, hf, hfd⟩ := hyp (min ε r) (min δ r) (lt_min hε hr) (lt_min hδ hr) (ofRe a) (ofRe b)
    refine ⟨liftHom r f, ?_, ?_⟩
    · have hmem := Subgroup.mem_map_of_mem (liftHom r) hf
      rw [MonoidHom.map_closure] at hmem
      refine Subgroup.closure_mono ?_ hmem
      rintro _ ⟨g, hg, rfl⟩ z
      rw [hdr, liftHom_apply]
      have hgz := hg (ofRe z)
      rw [cd_eq_of_lt hconn (lt_of_lt_of_le hgz (min_le_right _ _))]
      exact lt_of_lt_of_le hgz (min_le_left _ _)
    · rw [hdr, liftHom_apply, cd_eq_of_lt hconn (lt_of_lt_of_le hfd (min_le_right _ _))]
      exact lt_of_lt_of_le hfd (min_le_left _ _)
  let Y := Re X r
  let o : Y := toRe r x0
  have : Nonempty Y := ⟨o⟩
  have : LocallyCompactSpace (PtIso Y) := ptIso_locallyCompact Y
  have : SigmaCompactSpace (PtIso Y) := ptIso_sigmaCompact Y
  have : SecondCountableTopology (PtIso Y) := ptIso_secondCountable Y
  let C : ℕ → Set (PtIso Y) := fun n =>
    {f : PtIso Y | ∀ z : Y, dist z (ptIsoHom Y f z) ≤ 1 / ((n : ℝ) + 1)}
  refine ⟨Y, inferInstance, hPropY, PtIso Y, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, ptIsoHom Y, o, C,
    ⟨{ toEquiv := Equiv.refl X
       uniformContinuous_toFun := huc1
       uniformContinuous_invFun := huc2 }⟩,
    ptIso_continuous_eval Y o, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro y
    have hex : ∀ m : ℕ, ∃ f : PtIso Y, dist (ptIsoHom Y f o) y < 1 / ((m : ℝ) + 1) := by
      intro m
      obtain ⟨f, -, hf⟩ := hy_trans 1 (1 / ((m : ℝ) + 1)) one_pos (by positivity) o y
      exact ⟨f, hf⟩
    choose f hf using hex
    have hmem : ∀ m : ℕ, f m ∈ {g : PtIso Y | dist (ptIsoHom Y g o) o ≤ dist y o + 1} := by
      intro m
      change dist (ptIsoHom Y (f m) o) o ≤ dist y o + 1
      have h1 : (1 : ℝ) / ((m : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      have ht := dist_triangle (ptIsoHom Y (f m) o) y o
      linarith [hf m]
    obtain ⟨g, -, φm, hφm, hlim⟩ :=
      (ptIso_isCompact_ball Y o (dist y o + 1)).tendsto_subseq hmem
    have hlim_o : Filter.Tendsto (fun m => ptIsoHom Y (f (φm m)) o) Filter.atTop (nhds (ptIsoHom Y g o)) :=
      ((ptIso_continuous_eval Y o).tendsto g).comp hlim
    have hlim_y : Filter.Tendsto (fun m => ptIsoHom Y (f (φm m)) o) Filter.atTop (nhds y) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      filter_upwards [Filter.eventually_ge_atTop N] with m hm
      have hφge : N ≤ φm m := hm.trans (hφm.id_le m)
      have hle : (1 : ℝ) / ((φm m : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by
        gcongr
      exact (hf (φm m)).trans (hle.trans_lt hN)
    exact ⟨g, tendsto_nhds_unique hlim_o hlim_y⟩
  · have hcl : IsClosed {g : PtIso Y | ptIsoHom Y g o = o} :=
      isClosed_eq (ptIso_continuous_eval Y o) continuous_const
    refine (ptIso_isCompact_ball Y o 0).of_isClosed_subset hcl ?_
    intro g hg
    change dist (ptIsoHom Y g o) o ≤ 0
    rw [hg, dist_self]
  · intro n
    have hcl : IsClosed (C n) := by
      have heq : C n = ⋂ z : Y, {f : PtIso Y | dist z (ptIsoHom Y f z) ≤ 1 / ((n : ℝ) + 1)} := by
        ext f; simp [C]
      rw [heq]
      exact isClosed_iInter fun z =>
        isClosed_le (continuous_const.dist (ptIso_continuous_eval Y z)) continuous_const
    refine (ptIso_isCompact_ball Y o 1).of_isClosed_subset hcl ?_
    intro f hf
    change dist (ptIsoHom Y f o) o ≤ 1
    have h1 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    rw [dist_comm]
    exact (hf o).trans h1
  · intro n f hf z
    change dist z ((ptIsoHom Y f)⁻¹ z) ≤ 1 / ((n : ℝ) + 1)
    rw [← (ptIsoHom Y f).isometry.dist_eq, IsometryEquiv.apply_inv_self, dist_comm]
    exact hf z
  · intro n g h hh z
    change dist z (ptIsoHom Y g (ptIsoHom Y h ((ptIsoHom Y g)⁻¹ z))) ≤ 1 / ((n : ℝ) + 1)
    rw [← (ptIsoHom Y g).symm.isometry.dist_eq]
    have h1 : (ptIsoHom Y g).symm (ptIsoHom Y g (ptIsoHom Y h ((ptIsoHom Y g)⁻¹ z))) =
        ptIsoHom Y h ((ptIsoHom Y g)⁻¹ z) := (ptIsoHom Y g).symm_apply_apply _
    rw [h1]
    exact hh ((ptIsoHom Y g)⁻¹ z)
  · intro n f hf z
    have hle : (1 : ℝ) / (((n + 1 : ℕ) : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) := by
      gcongr
      omega
    exact (hf z).trans hle
  · ext f
    simp only [Set.mem_iInter, Set.mem_singleton_iff]
    constructor
    · intro hf
      apply IsometryEquiv.ext
      intro z
      have hd0 : dist z (ptIsoHom Y f z) = 0 := by
        refine le_antisymm ?_ dist_nonneg
        by_contra hpos
        push Not at hpos
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
        linarith [hf n z]
      exact (dist_eq_zero.mp hd0).symm
    · rintro rfl n z
      change dist z z ≤ 1 / ((n : ℝ) + 1)
      rw [dist_self]
      positivity
  · intro n g
    have hex : ∀ m : ℕ, ∃ h ∈ Subgroup.closure (C n),
        dist (ptIsoHom Y h o) (ptIsoHom Y g o) < 1 / ((m : ℝ) + 1) := by
      intro m
      obtain ⟨f, hf, hfd⟩ := hy_trans (1 / ((n : ℝ) + 1)) (1 / ((m : ℝ) + 1))
        (by positivity) (by positivity) o (ptIsoHom Y g o)
      refine ⟨f, ?_, hfd⟩
      refine Subgroup.closure_mono ?_ hf
      intro k hk z
      exact (hk z).le
    choose h hh hdist using hex
    have hmem : ∀ m : ℕ, h m ∈ {f : PtIso Y | dist (ptIsoHom Y f o) o ≤ dist (ptIsoHom Y g o) o + 1} := by
      intro m
      change dist (ptIsoHom Y (h m) o) o ≤ dist (ptIsoHom Y g o) o + 1
      have h1 : (1 : ℝ) / ((m : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      have ht := dist_triangle (ptIsoHom Y (h m) o) (ptIsoHom Y g o) o
      linarith [hdist m]
    obtain ⟨h0, -, φm, hφm, hlim⟩ :=
      (ptIso_isCompact_ball Y o (dist (ptIsoHom Y g o) o + 1)).tendsto_subseq hmem
    have hh0_cl : h0 ∈ closure (Subgroup.closure (C n) : Set (PtIso Y)) :=
      mem_closure_of_tendsto hlim (Filter.Eventually.of_forall fun m => hh (φm m))
    have hlim_o : Filter.Tendsto (fun m => ptIsoHom Y (h (φm m)) o) Filter.atTop (nhds (ptIsoHom Y h0 o)) :=
      ((ptIso_continuous_eval Y o).tendsto h0).comp hlim
    have hlim_g : Filter.Tendsto (fun m => ptIsoHom Y (h (φm m)) o) Filter.atTop (nhds (ptIsoHom Y g o)) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      filter_upwards [Filter.eventually_ge_atTop N] with m hm
      have hφge : N ≤ φm m := hm.trans (hφm.id_le m)
      have hle : (1 : ℝ) / ((φm m : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by gcongr
      exact (hdist (φm m)).trans (hle.trans_lt hN)
    have h0_eq : ptIsoHom Y h0 o = ptIsoHom Y g o := tendsto_nhds_unique hlim_o hlim_g
    refine ⟨h0, hh0_cl, h0⁻¹ * g, ?_, by simp⟩
    change ptIsoHom Y (h0⁻¹ * g) o = o
    rw [map_mul, IsometryEquiv.mul_apply, ← h0_eq, map_inv, IsometryEquiv.inv_apply_self]
