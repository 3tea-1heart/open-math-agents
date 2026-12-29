import OMAStatements.S_mo_66795
-- Problem: a little question about Heegaard splitting
-- Upstream: formal-conjectures statements/mo-66795.lean:0 (declaration OMA.S_mo_66795.main)
-- Credit: @qadmium (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
section sf
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2e08b2049145178378d55760d403c94217220c70/proofs/mo-509638.lean#L5336-L5449 (via LTS Wiki)
-- Credit: @magician-blue
-- Source: https://github.com/LeanPool/lean-pool/blob/HEAD/LeanPool/ExoticFourSphere/GeometricTopology/AmbientIsotopy/CompactSupport.lean#L30
-- Source: https://github.com/google-deepmind/formal-papers/blob/main/TauCeti/Topology/Homotopy/Isotopy/Alexander.lean#L38
-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/GraphMinor/RobertsonSeymour/Surface/Defs.lean#L81
-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/GraphMinor/RobertsonSeymour/Surface/TopologyStatements.lean#L80
-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/GraphMinor/RobertsonSeymour/Surface/PlaneLog.lean#L30
-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/GraphMinor/RobertsonSeymour/Surface/PlaneSeparation.lean#L33
-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/GraphMinor/RobertsonSeymour/Surface/JordanPlane.lean#L393
-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/GraphMinor/RobertsonSeymour/Surface/JordanPlane.lean#L547
-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/GraphMinor/RobertsonSeymour/Surface/JordanPlane.lean#L331
-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/GraphMinor/RobertsonSeymour/Surface/JordanPlane.lean#L380
-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/GraphMinor/RobertsonSeymour/Surface/JordanPlane.lean#L428
-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/GraphMinor/RobertsonSeymour/Surface/JordanPlane.lean#L335
-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/GraphMinor/RobertsonSeymour/Surface/JordanPlane.lean#L338
-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/GraphMinor/RobertsonSeymour/Surface/JordanPlane.lean#L306
-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/GraphMinor/RobertsonSeymour/Surface/JordanPlane.lean#L343
-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/GraphMinor/RobertsonSeymour/Surface/JordanPlane.lean#L364
-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/GraphMinor/RobertsonSeymour/Surface/JordanPlane.lean#L443
-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/GraphMinor/RobertsonSeymour/Surface/JordanPlane.lean#L162
-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/GraphMinor/RobertsonSeymour/Surface/JordanPlane.lean#L187
-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/GraphMinor/RobertsonSeymour/Surface/JordanPlane.lean#L240
-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/GraphMinor/RobertsonSeymour/Surface/JordanPlane.lean#L252
-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/GraphMinor/RobertsonSeymour/Surface/JordanPlane.lean#L399
-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/GraphMinor/RobertsonSeymour/Surface/JordanPlane.lean#L292
-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/GraphMinor/RobertsonSeymour/Surface/JordanPlane.lean#L350
-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/GraphMinor/RobertsonSeymour/Surface/JordanPlane.lean#L434
-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/GraphMinor/RobertsonSeymour/Surface/JordanPlane.lean#L479
-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/GraphMinor/RobertsonSeymour/Surface/JordanPlane.lean#L58
-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/GraphMinor/RobertsonSeymour/Surface/JordanPlane.lean#L45
-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/GraphMinor/RobertsonSeymour/Surface/JordanPlane.lean#L78
-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/GraphMinor/RobertsonSeymour/Surface/JordanPlane.lean#L519
-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/GraphMinor/RobertsonSeymour/Surface/JordanPlane.lean#L578
-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/GraphMinor/RobertsonSeymour/Surface/InvarianceOfDomain.lean#L40
-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/GraphMinor/RobertsonSeymour/Surface/InvarianceOfDomain.lean#L58
-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/GraphMinor/RobertsonSeymour/Surface/InvarianceOfDomain.lean#L74
-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/GraphMinor/RobertsonSeymour/Surface/ArcInPath.lean#L37
-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/GraphMinor/RobertsonSeymour/Surface/Crossing.lean#L34
-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/GraphMinor/RobertsonSeymour/Surface/JordanDomain.lean#L32
-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/GraphMinor/RobertsonSeymour/Surface/CrossCut.lean#L23
-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/GraphMinor/RobertsonSeymour/Surface/CutTree.lean#L21
-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/GraphMinor/RobertsonSeymour/Surface/MeshLine.lean#L31
-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/GraphMinor/RobertsonSeymour/Surface/Mesh.lean#L21
-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/GraphMinor/RobertsonSeymour/Surface/DomainPair.lean#L22
-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/GraphMinor/RobertsonSeymour/Surface/DomainHomeo.lean#L27
noncomputable section
namespace PaperLib.GraphMinor.Surface
section
open Set Topology unitInterval Graph
universe u v w
noncomputable def componentsIn {S : Type u} [TopologicalSpace S] (F : Set S) : Set (Set S) :=
  (connectedComponentIn F) '' F
end
section
open Set Topology
universe u
def IsJordanSplit {S : Type u} [TopologicalSpace S] (F A B : Set S) : Prop :=
  A ≠ B ∧ componentsIn (univ \ F) = {A, B} ∧ frontier A = F ∧ frontier B = F
end
section
open Set Topology Complex
universe u
def HasLogOn {T : Type u} [TopologicalSpace T] (X : Set T) (f : T → ℂ) : Prop :=
  ∃ g : T → ℂ, ContinuousOn g X ∧ ∀ x ∈ X, f x = exp (g x)
section Basic
variable {T : Type u} [TopologicalSpace T] {X Y : Set T} {f f₁ f₂ : T → ℂ}
theorem HasLogOn.mono (h : HasLogOn Y f) (hX : X ⊆ Y) : HasLogOn X f := by
  obtain ⟨g, hg, hf⟩ := h
  exact ⟨g, hg.mono hX, fun x hx => hf x (hX hx)⟩
theorem HasLogOn.congr (h : HasLogOn X f₁) (hf : ∀ x ∈ X, f₂ x = f₁ x) : HasLogOn X f₂ := by
  obtain ⟨g, hg, hf'⟩ := h
  exact ⟨g, hg, fun x hx => (hf x hx).trans (hf' x hx)⟩
theorem HasLogOn.mul (h₁ : HasLogOn X f₁) (h₂ : HasLogOn X f₂) :
    HasLogOn X fun x => f₁ x * f₂ x := by
  obtain ⟨g₁, hg₁, hf₁⟩ := h₁
  obtain ⟨g₂, hg₂, hf₂⟩ := h₂
  exact ⟨fun x => g₁ x + g₂ x, hg₁.add hg₂, fun x hx => by
    simp only [hf₁ x hx, hf₂ x hx, exp_add]⟩
theorem HasLogOn.inv (h : HasLogOn X f) : HasLogOn X fun x => (f x)⁻¹ := by
  obtain ⟨g, hg, hf⟩ := h
  exact ⟨fun x => - g x, hg.neg, fun x hx => by
    simp only [hf x hx, exp_neg]⟩
theorem HasLogOn.div (h₁ : HasLogOn X f₁) (h₂ : HasLogOn X f₂) :
    HasLogOn X fun x => f₁ x / f₂ x := by
  simpa [div_eq_mul_inv] using h₁.mul h₂.inv
theorem hasLogOn_const {c : ℂ} (hc : c ≠ 0) : HasLogOn X fun _ => c :=
  ⟨fun _ => log c, continuousOn_const, fun _ _ => (exp_log hc).symm⟩
theorem hasLogOn_of_slitPlane (hf : ContinuousOn f X) (h : ∀ x ∈ X, f x ∈ slitPlane) :
    HasLogOn X f :=
  ⟨fun x => log (f x), hf.clog h, fun x hx => (exp_log (slitPlane_ne_zero (h x hx))).symm⟩
theorem eq_of_exp_eq_one {g : T → ℂ} (hX : IsPreconnected X) (hg : ContinuousOn g X)
    (h : ∀ x ∈ X, exp (g x) = 1) {x y : T} (hx : x ∈ X) (hy : y ∈ X) : g x = g y := by
  have hpi : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have hint : ∀ x ∈ X, ∃ n : ℤ, g x = n * (2 * Real.pi * I) := fun x hx =>
    Complex.exp_eq_one_iff.mp (h x hx)
  have hre : ContinuousOn (fun x => (g x / (2 * Real.pi * I)).re) X :=
    Complex.continuous_re.comp_continuousOn (hg.div_const _)
  have himg : (fun x => (g x / (2 * Real.pi * I)).re) '' X ⊆ range ((↑) : ℤ → ℝ) := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨n, hn⟩ := hint x hx
    refine ⟨n, ?_⟩
    change _ = (g x / (2 * Real.pi * I)).re
    rw [hn, mul_div_assoc, div_self hpi, mul_one]
    simp
  have htd : IsTotallyDisconnected (range ((↑) : ℤ → ℝ)) :=
    Int.isClosedEmbedding_coe_real.isEmbedding.isTotallyDisconnected_range.mpr inferInstance
  have hsub := htd _ himg (hX.image _ hre)
  have heq := hsub (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)
  obtain ⟨n, hn⟩ := hint x hx
  obtain ⟨k, hk⟩ := hint y hy
  have hdiv : ∀ n : ℤ, ((n : ℂ) * (2 * Real.pi * I) / (2 * Real.pi * I)).re = n := fun n => by
    rw [mul_div_assoc, div_self hpi, mul_one]
    simp
  have heq' : (g x / (2 * Real.pi * I)).re = (g y / (2 * Real.pi * I)).re := heq
  rw [hn, hk, hdiv, hdiv, Int.cast_inj] at heq'
  have heq := heq'
  rw [hn, hk, heq]
theorem hasLogOn_iff_subtype {K : Set T} {f : T → ℂ} :
    HasLogOn K f ↔ ∃ g : C(K, ℂ), ∀ x : K, f x = exp (g x) := by
  classical
  constructor
  · rintro ⟨g, hg, hf⟩
    exact ⟨⟨K.domRestrict g, continuousOn_iff_continuous_domRestrict.mp hg⟩, fun x => hf x x.2⟩
  · rintro ⟨g, hf⟩
    refine ⟨fun x => if h : x ∈ K then g ⟨x, h⟩ else 0, ?_, fun x hx => ?_⟩
    · rw [continuousOn_iff_continuous_domRestrict]
      convert g.continuous using 1
      ext x
      simp [Set.domRestrict, x.2]
    · simp only [hx, dite_true]
      exact hf ⟨x, hx⟩
end Basic
section Homotopy
theorem exists_log_of_homotopy {A : Type u} [TopologicalSpace A] (H : C(unitInterval × A, ℂ))
    (h0 : ∀ a, H (0, a) = 1) (hne : ∀ p, H p ≠ 0) :
    ∃ g : C(unitInterval × A, ℂ), (∀ p, exp (g p) = H p) ∧ ∀ a, g (0, a) = 0 := by
  let H' : C(unitInterval × A, {z : ℂ // z ≠ 0}) := ⟨fun p => ⟨H p, hne p⟩, by fun_prop⟩
  have hH0 : ∀ a, H' (0, a) = (fun z : ℂ => (⟨exp z, exp_ne_zero z⟩ : {z : ℂ // z ≠ 0}))
      ((ContinuousMap.const A (0 : ℂ)) a) := by
    intro a
    apply Subtype.ext
    simp [H', h0]
  let G := isCoveringMap_exp.liftHomotopy H' (ContinuousMap.const A (0 : ℂ)) hH0
  refine ⟨G, fun p => ?_, fun a => ?_⟩
  · have := congr_fun (isCoveringMap_exp.liftHomotopy_lifts H' (ContinuousMap.const A (0 : ℂ)) hH0)
        p
    exact congr_arg Subtype.val this
  · exact isCoveringMap_exp.liftHomotopy_zero H' (ContinuousMap.const A (0 : ℂ)) hH0 a
variable {T : Type u} [TopologicalSpace T]
theorem hasLogOn_of_homotopy {K : Set T} (H : unitInterval → T → ℂ)
    (hc : ContinuousOn (fun p : unitInterval × T => H p.1 p.2) (univ ×ˢ K))
    (h0 : ∀ x ∈ K, H 0 x = 1) (hne : ∀ t, ∀ x ∈ K, H t x ≠ 0) :
    HasLogOn K (H 1) := by
  rw [hasLogOn_iff_subtype]
  let H' : C(unitInterval × K, ℂ) := ⟨fun p => H p.1 p.2.1, by
    have : Continuous (fun p : unitInterval × K => ((p.1, p.2.1) : unitInterval × T)) := by fun_prop
    exact hc.comp_continuous this fun p => ⟨mem_univ _, p.2.2⟩⟩
  obtain ⟨g, hg, -⟩ := exists_log_of_homotopy H' (fun a => h0 a a.2)
    (fun p => hne p.1 p.2 p.2.2)
  exact ⟨⟨fun x => g (1, x), by fun_prop⟩, fun x => (hg (1, x)).symm⟩
theorem hasLogOn_univ_of_ne_zero {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℂ} (hf : Continuous f) (hne : ∀ x, f x ≠ 0) : HasLogOn univ f := by
  have h := hasLogOn_of_homotopy (K := (univ : Set E))
    (fun t x => f ((t : ℝ) • x) / f 0)
    (by apply Continuous.continuousOn; fun_prop)
    (fun x _ => by simp [hne 0]) (fun t x _ => div_ne_zero (hne _) (hne 0))
  have h2 := h.mul (hasLogOn_const (hne 0))
  refine h2.congr fun x _ => ?_
  simp [hne 0]
theorem hasLogOn_image {T' : Type*} [TopologicalSpace T'] [T2Space T'] {K : Set T}
    (hK : IsCompact K)
    {g : T → T'} (hg : ContinuousOn g K) (hinj : InjOn g K) {f : T' → ℂ}
    (h : HasLogOn K fun x => f (g x)) : HasLogOn (g '' K) f := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let e₀ : K ≃ g '' K := Equiv.Set.imageOfInjOn g K hinj
  have he₀ : Continuous e₀ :=
    (continuousOn_iff_continuous_domRestrict.mp hg).subtype_mk _
  let e : K ≃ₜ g '' K := he₀.homeoOfEquivCompactToT2
  obtain ⟨l, hl⟩ := hasLogOn_iff_subtype.mp h
  rw [hasLogOn_iff_subtype]
  refine ⟨⟨fun y => l (e.symm y), by fun_prop⟩, fun y => ?_⟩
  have h1 := hl (e.symm y)
  have h2 : g (e.symm y).1 = y.1 := congr_arg Subtype.val (e.apply_symm_apply y)
  rw [← h2]
  exact h1
end Homotopy
section Circle
theorem eq_zero_of_hasLogOn_sphere {a : ℂ} {R : ℝ} (hR : 0 < R) {m : ℤ}
    (h : HasLogOn (Metric.sphere a R) fun z => (z - a) ^ m) : m = 0 := by
  obtain ⟨g, hg, hf⟩ := h
  let c : ℝ → ℂ := fun t => a + R * exp (t * I)
  have hc : Continuous c := by fun_prop
  have hmem : ∀ t, c t ∈ Metric.sphere a R := fun t => by
    simp only [Metric.mem_sphere, dist_eq_norm, c, add_sub_cancel_left, norm_mul, norm_real,
      norm_exp_ofReal_mul_I, mul_one, Real.norm_eq_abs, abs_of_pos hR]
  let k : ℝ → ℂ := fun t => g (c t) - m * (t * I) - m * log R
  have hk : Continuous k := by
    have : Continuous fun t => g (c t) := hg.comp_continuous hc hmem
    exact (this.sub (continuous_const.mul (continuous_ofReal.mul continuous_const))).sub
      continuous_const
  have hR' : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  have hexp : ∀ t ∈ (univ : Set ℝ), exp (k t) = 1 := by
    intro t _
    have h1 : (c t - a) ^ m = _ := hf (c t) (hmem t)
    have h2 : c t - a = R * exp (t * I) := by simp [c]
    rw [h2, mul_zpow] at h1
    have h3 : exp (m * (t * I)) = exp (t * I) ^ m := exp_int_mul _ _
    have h4 : exp (m * log R) = (R : ℂ) ^ m := by rw [exp_int_mul, exp_log hR']
    simp only [k]
    rw [exp_sub, exp_sub, ← h1, h3, h4]
    have h5 : exp (t * I) ≠ 0 := exp_ne_zero _
    have h6 : (R : ℂ) ^ m ≠ 0 := zpow_ne_zero _ hR'
    have h7 : exp (t * I) ^ m ≠ 0 := zpow_ne_zero _ h5
    field_simp
  have heq := eq_of_exp_eq_one isPreconnected_univ hk.continuousOn hexp
    (mem_univ (2 * Real.pi)) (mem_univ 0)
  have hc2 : c (2 * Real.pi) = c 0 := by
    simp only [c]
    push_cast
    rw [exp_two_pi_mul_I]
    simp
  simp only [k, hc2] at heq
  have hpi : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have : (m : ℂ) * (2 * Real.pi * I) = 0 := by
    push_cast at heq
    linear_combination -heq
  have hm : (m : ℂ) = 0 := (mul_eq_zero.mp this).resolve_right hpi
  exact_mod_cast hm
end Circle
end
section
open Set Topology Complex Metric
theorem isOpen_component {K : Set ℂ} (hK : IsClosed K) (a : ℂ) :
    IsOpen (connectedComponentIn Kᶜ a) :=
  hK.isOpen_compl.connectedComponentIn
theorem frontier_component_subset {K : Set ℂ} (hK : IsClosed K) (a : ℂ) :
    frontier (connectedComponentIn Kᶜ a) ⊆ K := by
  intro x hx
  by_contra hxK
  have hU := isOpen_component hK a
  rw [hU.frontier_eq] at hx
  have hV := isOpen_component hK x
  have hxV : x ∈ connectedComponentIn Kᶜ x := mem_connectedComponentIn hxK
  obtain ⟨y, hyV, hyU⟩ := mem_closure_iff.mp hx.1 _ hV hxV
  have h1 := connectedComponentIn_eq hyU
  have h2 := connectedComponentIn_eq hyV
  exact hx.2 (by rw [h1, ← h2]; exact hxV)
theorem closure_component_subset {K : Set ℂ} (hK : IsClosed K) (a : ℂ) :
    closure (connectedComponentIn Kᶜ a) ⊆ connectedComponentIn Kᶜ a ∪ K := by
  intro x hx
  by_cases h : x ∈ connectedComponentIn Kᶜ a
  · exact Or.inl h
  · refine Or.inr (frontier_component_subset hK a ⟨hx, fun hi => h ?_⟩)
    exact interior_subset hi
theorem hasLogOn_div_of_same_component {K : Set ℂ} (hK : IsClosed K) {a b : ℂ} (ha : a ∉ K)
    (hb : b ∈ connectedComponentIn Kᶜ a) :
    HasLogOn K fun z => (z - b) / (z - a) := by
  have hU := isOpen_component hK a
  have hconn : IsPathConnected (connectedComponentIn Kᶜ a) :=
    (hU.isConnected_iff_isPathConnected).mp (isConnected_connectedComponentIn_iff.mpr ha)
  obtain ⟨γ, hγ⟩ := hconn.joinedIn a (mem_connectedComponentIn ha) b hb
  have hγK : ∀ t, γ t ∉ K := fun t h => connectedComponentIn_subset _ _ (hγ t) h
  have hne : ∀ z ∈ K, z - a ≠ 0 := fun z hz h => ha (by rwa [sub_eq_zero.mp h] at hz)
  have h := hasLogOn_of_homotopy (K := K) (fun t z => (z - γ t) / (z - a))
    (by
      apply ContinuousOn.div
      · exact (continuous_snd.continuousOn).sub
          (γ.continuous.comp continuous_fst).continuousOn
      · exact (continuous_snd.continuousOn).sub continuousOn_const
      · rintro ⟨t, z⟩ ⟨-, hz⟩
        exact hne z hz)
    (fun z hz => by
      simp only [γ.source]
      exact div_self (hne z hz))
    (fun t z hz => div_ne_zero (fun h => hγK t (by rwa [sub_eq_zero.mp h] at hz)) (hne z hz))
  simpa using h
theorem eq_zero_of_hasLogOn_frontier {U : Set ℂ} {a : ℂ} {m : ℤ} {h : ℂ → ℂ}
    (hU : IsOpen U) (hb : Bornology.IsBounded U) (ha : a ∈ U)
    (hh : ContinuousOn h (closure U)) (hne : ∀ z ∈ closure U, h z ≠ 0)
    (hlog : HasLogOn (frontier U) fun z => (z - a) ^ m / h z) : m = 0 := by
  classical
  obtain ⟨g₀, hg₀⟩ := hasLogOn_iff_subtype.mp hlog
  obtain ⟨G, hG⟩ := g₀.exists_restrict_eq isClosed_frontier
  have hGeq : ∀ z (hz : z ∈ frontier U), G z = g₀ ⟨z, hz⟩ := fun z hz => by
    rw [← hG]; rfl
  let F : ℂ → ℂ := fun z => if z ∈ U then h z * exp (G z) else (z - a) ^ m
  have haU : ∀ z ∈ closure Uᶜ, z - a ≠ 0 := by
    intro z hz hza
    rw [closure_compl] at hz
    apply hz
    rw [hU.interior_eq, sub_eq_zero.mp hza]
    exact ha
  have hF : Continuous F := by
    refine continuous_if ?_ ?_ ?_
    · intro z hz
      have hz' : z ∈ frontier U := hz
      have h1 := hg₀ ⟨z, hz'⟩
      have h2 : z ∈ closure U := hz'.1
      rw [hGeq z hz']
      change _ = (z - a) ^ m
      have h3 : (z - a) ^ m / h z = exp (g₀ ⟨z, hz'⟩) := h1
      rw [← h3]
      field_simp [hne z h2]
    · exact hh.mul (G.continuous.comp continuous_id |>.cexp).continuousOn
    · refine ContinuousOn.zpow₀ (continuousOn_id.sub continuousOn_const) m ?_
      intro z hz
      exact Or.inl (haU z hz)
  have hFne : ∀ z, F z ≠ 0 := by
    intro z
    by_cases hz : z ∈ U
    · simp only [F, hz, ite_true]
      exact mul_ne_zero (hne z (subset_closure hz)) (exp_ne_zero _)
    · simp only [F, hz, ite_false]
      exact zpow_ne_zero _ (haU z (subset_closure hz))
  obtain ⟨R, hR⟩ := hb.subset_ball a
  have hRpos : 0 < R := by
    have := hR ha
    exact pos_of_mem_ball this
  refine eq_zero_of_hasLogOn_sphere (a := a) hRpos ?_
  refine ((hasLogOn_univ_of_ne_zero hF hFne).mono (subset_univ _)).congr fun z hz => ?_
  have hzU : z ∉ U := fun h' => by
    have h1 := hR h'
    rw [mem_ball] at h1
    rw [mem_sphere] at hz
    linarith
  simp [F, hzU]
theorem isPreconnected_compl_closedBall (R : ℝ) (hR : 0 ≤ R) :
    IsPreconnected (closedBall (0 : ℂ) R)ᶜ := by
  have h : (closedBall (0 : ℂ) R)ᶜ =
      (fun p : ℝ × ℝ => (p.1 : ℂ) * exp (p.2 * I)) '' (Ioi R ×ˢ univ) := by
    ext z
    simp only [mem_compl_iff, mem_closedBall, dist_zero_right, not_le, mem_image, mem_prod,
      mem_Ioi, mem_univ, and_true, Prod.exists]
    constructor
    · intro hz
      exact ⟨‖z‖, arg z, hz, norm_mul_exp_arg_mul_I z⟩
    · rintro ⟨r, θ, hr, rfl⟩
      rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_eq_abs,
        abs_of_pos (hR.trans_lt hr)]
      exact hr
  rw [h]
  refine ((isPreconnected_Ioi).prod isPreconnected_univ).image _ ?_
  apply Continuous.continuousOn
  fun_prop
theorem component_bounded_or {K : Set ℂ} (hK : IsCompact K) {a b : ℂ} (ha : a ∉ K) (hb : b ∉ K)
    (hab : connectedComponentIn Kᶜ a ≠ connectedComponentIn Kᶜ b) :
    Bornology.IsBounded (connectedComponentIn Kᶜ a) ∨
      Bornology.IsBounded (connectedComponentIn Kᶜ b) := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
  obtain ⟨R', hR'pos, hR'⟩ : ∃ R' : ℝ, 0 ≤ R' ∧ K ⊆ closedBall (0 : ℂ) R' :=
    ⟨max R 0, le_max_right _ _, hR.trans (closedBall_subset_closedBall (le_max_left _ _))⟩
  have hE := isPreconnected_compl_closedBall R' hR'pos
  have hEK : (closedBall (0 : ℂ) R')ᶜ ⊆ Kᶜ := compl_subset_compl.mpr hR'
  by_contra hcon
  push Not at hcon
  have key : ∀ c, c ∉ K → ¬ Bornology.IsBounded (connectedComponentIn Kᶜ c) →
      (closedBall (0 : ℂ) R')ᶜ ⊆ connectedComponentIn Kᶜ c := by
    intro c hc hunb
    have : ∃ x ∈ connectedComponentIn Kᶜ c, x ∈ (closedBall (0 : ℂ) R')ᶜ := by
      by_contra hno
      push Not at hno
      exact hunb ((isBounded_closedBall (x := (0 : ℂ)) (r := R')).subset fun x hx => by
        simpa using hno x hx)
    obtain ⟨x, hxc, hxE⟩ := this
    have h1 := hE.subset_connectedComponentIn hxE hEK
    rw [← connectedComponentIn_eq hxc] at h1
    exact h1
  have h1 := key a ha hcon.1
  have h2 := key b hb hcon.2
  obtain ⟨y, hy⟩ : ((closedBall (0 : ℂ) R')ᶜ).Nonempty := by
    refine ⟨((R' + 1 : ℝ) : ℂ), ?_⟩
    simp only [mem_compl_iff, mem_closedBall, dist_zero_right, norm_real, Real.norm_eq_abs,
      not_le]
    rw [abs_of_pos (by linarith)]
    linarith
  exact hab ((connectedComponentIn_eq (h1 hy)).trans (connectedComponentIn_eq (h2 hy)).symm)
theorem notMem_closure_component {K : Set ℂ} (hK : IsClosed K) {a b : ℂ} (hb : b ∉ K)
    (hab : connectedComponentIn Kᶜ a ≠ connectedComponentIn Kᶜ b) :
    b ∉ closure (connectedComponentIn Kᶜ a) := by
  intro h
  rcases closure_component_subset hK a h with h | h
  · exact hab (connectedComponentIn_eq h)
  · exact hb h
theorem component_eq_of_hasLogOn {K : Set ℂ} (hK : IsCompact K) {a b : ℂ} (ha : a ∉ K)
    (hb : b ∉ K) (hlog : HasLogOn K fun z => (z - a) / (z - b)) :
    connectedComponentIn Kᶜ a = connectedComponentIn Kᶜ b := by
  by_contra hab
  have main : ∀ {a b : ℂ}, a ∉ K → b ∉ K →
      connectedComponentIn Kᶜ a ≠ connectedComponentIn Kᶜ b →
      Bornology.IsBounded (connectedComponentIn Kᶜ a) →
      HasLogOn K (fun z => (z - a) / (z - b)) → False := by
    intro a b ha hb hab hbd hlog
    have hne : ∀ z ∈ closure (connectedComponentIn Kᶜ a), z - b ≠ 0 := fun z hz h => by
      rw [sub_eq_zero] at h
      exact notMem_closure_component hK.isClosed hb hab (h ▸ hz)
    have := eq_zero_of_hasLogOn_frontier (m := 1) (isOpen_component hK.isClosed a) hbd
      (mem_connectedComponentIn ha)
      (h := fun z => z - b) (continuousOn_id.sub continuousOn_const) hne
      ((hlog.mono (frontier_component_subset hK.isClosed a)).congr fun z _ => by simp)
    exact one_ne_zero this
  rcases component_bounded_or hK ha hb hab with h | h
  · exact main ha hb hab h hlog
  · refine main hb ha (Ne.symm hab) h (hlog.inv.congr fun z _ => ?_)
    rw [inv_div]
theorem inter_frontier_nonempty_of_isPreconnected {T : Type*} [TopologicalSpace T] {C U : Set T}
    (hC : IsPreconnected C) (hin : (C ∩ U).Nonempty) (hout : (C ∩ Uᶜ).Nonempty) :
    (C ∩ frontier U).Nonempty := by
  by_contra hcon
  rw [not_nonempty_iff_eq_empty] at hcon
  obtain ⟨x, hxC, hxU⟩ := hin
  obtain ⟨y, hyC, hyU⟩ := hout
  have hin' : x ∈ interior U := by
    by_contra h
    have : x ∈ C ∩ frontier U := ⟨hxC, subset_closure hxU, h⟩
    rw [hcon] at this
    exact this
  have hout' : y ∉ closure U := fun h => by
    have : y ∈ C ∩ frontier U := ⟨hyC, h, fun h' => hyU (interior_subset h')⟩
    rw [hcon] at this
    exact this
  have hdisj : Disjoint (interior U) (closure U)ᶜ :=
    Set.disjoint_left.mpr fun z hz hz' => hz' (subset_closure (interior_subset hz))
  have hsub : C ⊆ interior U ∪ (closure U)ᶜ := by
    intro z hz
    by_cases h : z ∈ interior U
    · exact Or.inl h
    · refine Or.inr fun h' => ?_
      have : z ∈ C ∩ frontier U := ⟨hz, h', h⟩
      rw [hcon] at this
      exact this
  have := hC.subset_left_of_subset_union isOpen_interior isClosed_closure.isOpen_compl hdisj hsub
    ⟨x, hxC, hin'⟩ hyC
  exact hout' (subset_closure (interior_subset this))
end
section
open Set Topology Complex Metric
universe u
section
variable {F : Set ℂ}
theorem isCompact_of_oArc (φ : Circle ≃ₜ F) : IsCompact F := by
  have : CompactSpace F := φ.compactSpace
  exact isCompact_iff_compactSpace.mpr this
end
section
variable {F : Set ℂ}
theorem componentsIn_eq_pair {T : Type u} [TopologicalSpace T] {X U V : Set T} (hU : IsOpen U)
    (hV : IsOpen V) (hUc : IsPreconnected U) (hVc : IsPreconnected V) (hUn : U.Nonempty)
    (hVn : V.Nonempty) (hdisj : Disjoint U V) (hX : X = U ∪ V) :
    componentsIn X = {U, V} := by
  have key : ∀ {U V : Set T}, IsOpen U → IsOpen V → IsPreconnected U → Disjoint U V →
      ∀ x ∈ U, connectedComponentIn (U ∪ V) x = U := by
    intro U V hU hV hUc hdisj x hx
    refine Subset.antisymm ?_ (hUc.subset_connectedComponentIn hx subset_union_left)
    have hC := isPreconnected_connectedComponentIn (F := U ∪ V) (x := x)
    have hsub := connectedComponentIn_subset (U ∪ V) x
    have := hC.subset_left_of_subset_union hU hV hdisj hsub
      ⟨x, mem_connectedComponentIn (Or.inl hx), hx⟩
    exact this
  subst hX
  ext C
  simp only [componentsIn, mem_image, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨x, hx | hx, rfl⟩
    · exact Or.inl (key hU hV hUc hdisj x hx)
    · right
      rw [union_comm]
      exact key hV hU hVc hdisj.symm x hx
  · rintro (rfl | rfl)
    · obtain ⟨x, hx⟩ := hUn
      exact ⟨x, Or.inl hx, key hU hV hUc hdisj x hx⟩
    · obtain ⟨x, hx⟩ := hVn
      refine ⟨x, Or.inr hx, ?_⟩
      rw [union_comm]
      exact key hV hU hVc hdisj.symm x hx
end
section
variable {F : Set ℂ}
noncomputable def upperArc (φ : Circle ≃ₜ F) : C(unitInterval, ℂ) :=
  ⟨fun t => (φ (Circle.exp (Real.pi * t))).1, by fun_prop⟩
end
section
variable {F : Set ℂ}
theorem upperArc_zero_ne_one (φ : Circle ≃ₜ F) : upperArc φ 0 ≠ upperArc φ 1 := by
  intro h
  have h1 : Circle.exp (Real.pi * ((0 : unitInterval) : ℝ)) = Circle.exp (Real.pi * ((1 : unitInterval) : ℝ)) :=
    φ.injective (Subtype.ext h)
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp h1
  simp only [Icc.coe_zero, mul_zero, Icc.coe_one, mul_one] at hm
  have hpi := Real.pi_pos
  have h2 : (2 * m + 1 : ℝ) = 0 := by
    have : Real.pi * (2 * m + 1) = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left hpi.ne'
  have h3 : (2 * m + 1 : ℤ) = 0 := by exact_mod_cast h2
  omega
end
section
variable {F : Set ℂ}
private theorem div_sub_continuousOn {K : Set ℂ} {a b : ℂ} (hb : b ∉ K) :
    ContinuousOn (fun z => (z - a) / (z - b)) K := by
  refine (continuousOn_id.sub continuousOn_const).div (continuousOn_id.sub continuousOn_const) ?_
  intro z hz h
  exact hb (by rwa [sub_eq_zero.mp h] at hz)
end
section
variable {F : Set ℂ}
noncomputable def lowerArc (φ : Circle ≃ₜ F) : C(unitInterval, ℂ) :=
  ⟨fun t => (φ (Circle.exp (-(Real.pi * t)))).1, by fun_prop⟩
end
section
variable {F : Set ℂ}
theorem lowerArc_zero (φ : Circle ≃ₜ F) : lowerArc φ 0 = upperArc φ 0 := by
  change (φ (Circle.exp (-(Real.pi * ((0 : unitInterval) : ℝ))))).1 =
      (φ (Circle.exp (Real.pi * ((0 : unitInterval) : ℝ)))).1
  simp
end
section
variable {F : Set ℂ}
private theorem semicircle_inter {s t : unitInterval} (h : Circle.exp (Real.pi * s) =
    Circle.exp (-(Real.pi * t))) :
    (s = 0 ∧ t = 0) ∨ (s = 1 ∧ t = 1) := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp h
  have hpi := Real.pi_pos
  have hs := s.2
  have ht := t.2
  have hst : (s : ℝ) + t = 2 * m := by
    have : Real.pi * ((s : ℝ) + t) = Real.pi * (2 * m) := by linarith
    exact mul_left_cancel₀ hpi.ne' this
  have hm0 : (0 : ℝ) ≤ m := by linarith [hs.1, ht.1]
  have hm1 : (m : ℝ) ≤ 1 := by linarith [hs.2, ht.2]
  have hm0' : 0 ≤ m := by exact_mod_cast hm0
  have hm1' : m ≤ 1 := by exact_mod_cast hm1
  obtain rfl | rfl : m = 0 ∨ m = 1 := by omega
  · left
    simp only [Int.cast_zero, mul_zero] at hst
    exact ⟨Subtype.ext (show (s : ℝ) = 0 by linarith [ht.1, hs.1]),
      Subtype.ext (show (t : ℝ) = 0 by linarith [ht.1, hs.1])⟩
  · right
    simp only [Int.cast_one, mul_one] at hst
    exact ⟨Subtype.ext (show (s : ℝ) = 1 by linarith [ht.2, hs.2]),
      Subtype.ext (show (t : ℝ) = 1 by linarith [ht.2, hs.2])⟩
end
section
variable {F : Set ℂ}
theorem lowerArc_one (φ : Circle ≃ₜ F) : lowerArc φ 1 = upperArc φ 1 := by
  have h3 : Circle.exp (-(Real.pi * ((1 : unitInterval) : ℝ))) = Circle.exp (Real.pi * ((1 : unitInterval) : ℝ)) :=
    Circle.exp_eq_exp.mpr ⟨-1, by push_cast; ring⟩
  change (φ (Circle.exp (-(Real.pi * ((1 : unitInterval) : ℝ))))).1 =
      (φ (Circle.exp (Real.pi * ((1 : unitInterval) : ℝ)))).1
  rw [h3]
end
section
variable {F : Set ℂ}
theorem range_upper_inter_lower (φ : Circle ≃ₜ F) :
    range (upperArc φ) ∩ range (lowerArc φ) = {upperArc φ 0, upperArc φ 1} := by
  ext x
  constructor
  · rintro ⟨⟨s, rfl⟩, ⟨t, ht⟩⟩
    have h : Circle.exp (Real.pi * s) = Circle.exp (-(Real.pi * t)) :=
      φ.injective (Subtype.ext ht.symm)
    rcases semicircle_inter h with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
  · have h1 := lowerArc_zero φ
    have h2 := lowerArc_one φ
    rintro (rfl | rfl)
    · exact ⟨⟨0, rfl⟩, ⟨0, h1⟩⟩
    · exact ⟨⟨1, rfl⟩, ⟨1, h2⟩⟩
end
section
variable {F : Set ℂ}
private theorem exponent_eq_zero (hF : IsClosed F) {a b c : ℂ} (hb : b ∉ F) (hc : c ∉ F)
    (ha : a ∉ F) (hbdd : Bornology.IsBounded (connectedComponentIn Fᶜ a))
    (hab : connectedComponentIn Fᶜ a ≠ connectedComponentIn Fᶜ b)
    (hac : connectedComponentIn Fᶜ a ≠ connectedComponentIn Fᶜ c) {m₁ m₂ : ℤ}
    (hlog : HasLogOn F fun z => ((z - a) / (z - c)) ^ m₁ * ((z - b) / (z - c)) ^ m₂) : m₁ = 0 := by
  have hbU := notMem_closure_component hF hb hab
  have hcU := notMem_closure_component hF hc hac
  have hbne : ∀ z ∈ closure (connectedComponentIn Fᶜ a), z - b ≠ 0 := fun z hz h => by
    rw [sub_eq_zero] at h
    exact hbU (h ▸ hz)
  have hcne : ∀ z ∈ closure (connectedComponentIn Fᶜ a), z - c ≠ 0 := fun z hz h => by
    rw [sub_eq_zero] at h
    exact hcU (h ▸ hz)
  refine eq_zero_of_hasLogOn_frontier (isOpen_component hF a) hbdd (mem_connectedComponentIn ha)
    (h := fun z => (z - c) ^ m₁ * (z - b) ^ (-m₂) * (z - c) ^ m₂) ?_ ?_
    ((hlog.mono (frontier_component_subset hF a)).congr fun z hz => ?_)
  · refine ((ContinuousOn.zpow₀ (continuousOn_id.sub continuousOn_const) m₁
      fun z hz => Or.inl (hcne z hz)).mul (ContinuousOn.zpow₀
      (continuousOn_id.sub continuousOn_const) (-m₂) fun z hz => Or.inl (hbne z hz))).mul
      (ContinuousOn.zpow₀ (continuousOn_id.sub continuousOn_const) m₂
      fun z hz => Or.inl (hcne z hz))
  · intro z hz
    exact mul_ne_zero (mul_ne_zero (zpow_ne_zero _ (hcne z hz)) (zpow_ne_zero _ (hbne z hz)))
      (zpow_ne_zero _ (hcne z hz))
  · have hzcl : z ∈ closure (connectedComponentIn Fᶜ a) := by
      exact (frontier_subset_closure hz)
    have h1 := hcne z hzcl
    have h2 := hbne z hzcl
    rw [div_zpow, div_zpow, zpow_neg]
    have h3 := zpow_ne_zero m₁ h1
    have h4 := zpow_ne_zero m₂ h1
    have h5 := zpow_ne_zero m₂ h2
    field_simp
end
section
theorem hasLogOn_union {T : Type u} [TopologicalSpace T] {A B : Set T} (hA : IsClosed A)
    (hB : IsClosed B) {f gA gB : T → ℂ} (hgA : ContinuousOn gA A) (hgB : ContinuousOn gB B)
    (hfA : ∀ x ∈ A, f x = exp (gA x)) (hfB : ∀ x ∈ B, f x = exp (gB x))
    (hag : ∀ x ∈ A ∩ B, gA x = gB x) : HasLogOn (A ∪ B) f := by
  classical
  let g : T → ℂ := fun x => if x ∈ A then gA x else gB x
  have h1 : ContinuousOn g A := hgA.congr fun x hx => by simp [g, hx]
  have h2 : ContinuousOn g B := hgB.congr fun x hx => by
    by_cases h : x ∈ A
    · simp only [g, h, ite_true]
      exact hag x ⟨h, hx⟩
    · simp [g, h]
  refine ⟨g, h1.union_of_isClosed h2 hA hB, ?_⟩
  rintro x (hx | hx)
  · simp only [g, hx, ite_true]
    exact hfA x hx
  · by_cases h : x ∈ A
    · simp only [g, h, ite_true]
      exact hfA x h
    · simp only [g, h, ite_false]
      exact hfB x hx
end
section
theorem exists_zpow_mul_zpow_hasLogOn {T : Type u} [TopologicalSpace T] {A B : Set T}
    (hA : IsClosed A) (hB : IsClosed B) {p q : T} (hp : p ∈ A ∩ B) (hq : q ∈ A ∩ B)
    (hinter : A ∩ B = {p, q}) {f₁ f₂ : T → ℂ}
    (h1A : HasLogOn A f₁) (h1B : HasLogOn B f₁) (h2A : HasLogOn A f₂) (h2B : HasLogOn B f₂) :
    ∃ m₁ m₂ : ℤ, (m₁ ≠ 0 ∨ m₂ ≠ 0) ∧ HasLogOn (A ∪ B) fun x => f₁ x ^ m₁ * f₂ x ^ m₂ := by
  obtain ⟨g1A, c1A, e1A⟩ := h1A
  obtain ⟨g1B, c1B, e1B⟩ := h1B
  obtain ⟨g2A, c2A, e2A⟩ := h2A
  obtain ⟨g2B, c2B, e2B⟩ := h2B
  have hint : ∀ {f gA gB : T → ℂ}, (∀ x ∈ A, f x = exp (gA x)) → (∀ x ∈ B, f x = exp (gB x)) →
      ∀ x ∈ A ∩ B, ∃ n : ℤ, gA x - gB x = n * (2 * Real.pi * I) := by
    intro f gA gB hA hB x hx
    refine Complex.exp_eq_one_iff.mp ?_
    rw [exp_sub, ← hA x hx.1, ← hB x hx.2]
    have : exp (gB x) ≠ 0 := exp_ne_zero _
    rw [← hB x hx.2] at this
    exact div_self this
  obtain ⟨n1p, h1p⟩ := hint e1A e1B p hp
  obtain ⟨n1q, h1q⟩ := hint e1A e1B q hq
  obtain ⟨n2p, h2p⟩ := hint e2A e2B p hp
  obtain ⟨n2q, h2q⟩ := hint e2A e2B q hq
  set n₁ := n1q - n1p
  set n₂ := n2q - n2p
  obtain ⟨m₁, m₂, hm, hzero⟩ : ∃ m₁ m₂ : ℤ, (m₁ ≠ 0 ∨ m₂ ≠ 0) ∧ m₁ * n₁ + m₂ * n₂ = 0 := by
    by_cases h : n₁ = 0
    · exact ⟨1, 0, Or.inl one_ne_zero, by simp [h]⟩
    · exact ⟨n₂, -n₁, Or.inr (neg_ne_zero.mpr h), by ring⟩
  let c : ℂ := ((m₁ * n1p + m₂ * n2p : ℤ) : ℂ) * (2 * Real.pi * I)
  have hexpc : exp c = 1 := Complex.exp_eq_one_iff.mpr ⟨_, rfl⟩
  have hzero' : (m₁ : ℂ) * ((n1q : ℂ) - n1p) + (m₂ : ℂ) * ((n2q : ℂ) - n2p) = 0 := by
    have : ((m₁ * n₁ + m₂ * n₂ : ℤ) : ℂ) = 0 := by rw [hzero]; simp
    simpa [n₁, n₂] using this
  refine ⟨m₁, m₂, hm, ?_⟩
  refine hasLogOn_union (gA := fun x => (m₁ : ℂ) * g1A x + (m₂ : ℂ) * g2A x)
    (gB := fun x => (m₁ : ℂ) * g1B x + (m₂ : ℂ) * g2B x + c) hA hB
    ((continuousOn_const.mul c1A).add (continuousOn_const.mul c2A))
    (((continuousOn_const.mul c1B).add (continuousOn_const.mul c2B)).add continuousOn_const)
    (fun x hx => by
      simp only [e1A x hx, e2A x hx, exp_add, exp_int_mul])
    (fun x hx => by
      simp only [e1B x hx, e2B x hx, exp_add, exp_int_mul, hexpc, mul_one]) ?_
  rw [hinter]
  rintro x (rfl | rfl)
  · simp only [c]
    push_cast
    linear_combination (m₁ : ℂ) * h1p + (m₂ : ℂ) * h2p
  · simp only [c]
    push_cast
    linear_combination (m₁ : ℂ) * h1q + (m₂ : ℂ) * h2q +
      (2 * Real.pi * I) * hzero'
end
section
theorem circle_mem_slitPlane {z : Circle} (hz : (z : ℂ) ≠ -1) : (z : ℂ) ∈ slitPlane := by
  rw [mem_slitPlane_iff]
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2⟩ := hcon
  have h3 : normSq (z : ℂ) = 1 := Circle.normSq_coe z
  rw [normSq_apply, h2] at h3
  have h4 : (z : ℂ).re = -1 := by nlinarith
  exact hz (Complex.ext (by simp [h4]) (by simp [h2]))
end
section
theorem hasLogOn_diff_point {T : Type u} [TopologicalSpace T] {F : Set T} (φ : Circle ≃ₜ F)
    {f : T → ℂ} (hf : ContinuousOn f F) (hne : ∀ x ∈ F, f x ≠ 0) {x : T} (hx : x ∈ F) :
    HasLogOn (F \ {x}) f := by
  set w : Circle := φ.symm ⟨x, hx⟩ * Circle.exp Real.pi with hw
  let u : ℝ → ℂ := fun t => f (φ (w * Circle.exp t) : T)
  have hu : Continuous u := hf.comp_continuous (by fun_prop) fun t => (φ _).2
  obtain ⟨l, hl, hul⟩ := hasLogOn_univ_of_ne_zero hu fun t => hne _ (φ _).2
  have hlc : Continuous l := continuousOn_univ.mp hl
  let c : (F \ {x} : Set T) → Circle := fun y => φ.symm ⟨y.1, y.2.1⟩ * w⁻¹
  have hc : Continuous c := by fun_prop
  have hsl : ∀ y, ((c y : Circle) : ℂ) ∈ slitPlane := by
    intro y
    refine circle_mem_slitPlane fun h => y.2.2 ?_
    have h1 : c y = Circle.exp Real.pi := by
      apply Circle.ext
      rw [h, Circle.coe_exp, exp_pi_mul_I]
    have h2 : φ.symm ⟨y.1, y.2.1⟩ = φ.symm ⟨x, hx⟩ := by
      have h3 : φ.symm ⟨y.1, y.2.1⟩ = c y * w := by simp [c]
      rw [h3, h1, hw, mul_comm, mul_assoc]
      have h4 : Circle.exp Real.pi * Circle.exp Real.pi = 1 := by
        rw [← Circle.exp_add, ← two_mul, Circle.exp_two_pi]
      rw [h4, mul_one]
    have h5 := φ.symm.injective h2
    exact congr_arg Subtype.val h5
  rw [hasLogOn_iff_subtype]
  refine ⟨⟨fun y => l (arg (c y)), ?_⟩, fun y => ?_⟩
  · refine hlc.comp (continuous_iff_continuousAt.mpr fun y => ?_)
    have hcc : Continuous fun y => ((c y : Circle) : ℂ) := by fun_prop
    exact ContinuousAt.comp (f := fun y => ((c y : Circle) : ℂ)) (g := arg)
      (continuousAt_arg (hsl y)) hcc.continuousAt
  · have h1 := hul (arg (c y)) (mem_univ _)
    have h2 : w * Circle.exp (arg (c y)) = φ.symm ⟨y.1, y.2.1⟩ := by
      rw [Circle.exp_arg]
      simp [c]
    simp only [u, h2, Homeomorph.apply_symm_apply] at h1
    exact h1
end
section
variable {F : Set ℂ}
private theorem hasLogOn_semicircles (φ : Circle ≃ₜ F) {f : ℂ → ℂ} (hf : ContinuousOn f F)
    (hne : ∀ x ∈ F, f x ≠ 0) :
    HasLogOn (range (upperArc φ)) f ∧ HasLogOn (range (lowerArc φ)) f := by
  let m : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hm0 : m ≠ 0 := fun h => by
    have := congr_arg Subtype.val h
    norm_num [m] at this
  have hm1 : m ≠ 1 := fun h => by
    have := congr_arg Subtype.val h
    norm_num [m] at this
  constructor
  · refine (hasLogOn_diff_point φ hf hne (x := lowerArc φ m) (φ _).2).mono ?_
    rintro _ ⟨t, rfl⟩
    refine ⟨(φ _).2, fun h => ?_⟩
    have h' : Circle.exp (Real.pi * t) = Circle.exp (-(Real.pi * m)) :=
      φ.injective (Subtype.ext h)
    rcases semicircle_inter h' with ⟨-, h2⟩ | ⟨-, h2⟩
    · exact hm0 h2
    · exact hm1 h2
  · refine (hasLogOn_diff_point φ hf hne (x := upperArc φ m) (φ _).2).mono ?_
    rintro _ ⟨t, rfl⟩
    refine ⟨(φ _).2, fun h => ?_⟩
    have h' : Circle.exp (Real.pi * m) = Circle.exp (-(Real.pi * t)) :=
      (φ.injective (Subtype.ext h)).symm
    rcases semicircle_inter h' with ⟨h2, -⟩ | ⟨h2, -⟩
    · exact hm0 h2
    · exact hm1 h2
end
section
variable {F : Set ℂ}
private theorem exists_semicircle (w : Circle) :
    ∃ t : unitInterval, w = Circle.exp (Real.pi * t) ∨ w = Circle.exp (-(Real.pi * t)) := by
  have hpi := Real.pi_pos
  have hdiv : ∀ {θ : ℝ}, 0 ≤ θ → θ ≤ Real.pi → θ / Real.pi ∈ unitInterval := fun h0 h1 =>
    ⟨div_nonneg h0 hpi.le, (div_le_one hpi).mpr h1⟩
  rcases le_total 0 (arg (w : ℂ)) with h | h
  · refine ⟨⟨_, hdiv h (arg_le_pi _)⟩, Or.inl ?_⟩
    simp only
    rw [mul_div_cancel₀ _ hpi.ne', Circle.exp_arg]
  · refine ⟨⟨_, hdiv (neg_nonneg.mpr h) (by linarith [neg_pi_lt_arg (w : ℂ)])⟩, Or.inr ?_⟩
    simp only
    rw [mul_div_cancel₀ _ hpi.ne', neg_neg, Circle.exp_arg]
end
section
variable {F : Set ℂ}
theorem range_upper_union_lower (φ : Circle ≃ₜ F) :
    range (upperArc φ) ∪ range (lowerArc φ) = F := by
  ext x
  constructor
  · rintro (⟨t, rfl⟩ | ⟨t, rfl⟩) <;> exact (φ _).2
  · intro hx
    obtain ⟨t, ht | ht⟩ := exists_semicircle (φ.symm ⟨x, hx⟩)
    · refine Or.inl ⟨t, ?_⟩
      change (φ (Circle.exp (Real.pi * t))).1 = x
      rw [← ht]; simp
    · refine Or.inr ⟨t, ?_⟩
      change (φ (Circle.exp (-(Real.pi * t)))).1 = x
      rw [← ht]; simp
end
section
variable {F : Set ℂ}
private theorem div_sub_ne_zero {K : Set ℂ} {a b : ℂ} (ha : a ∉ K) (hb : b ∉ K) :
    ∀ z ∈ K, (z - a) / (z - b) ≠ 0 := by
  intro z hz
  refine div_ne_zero (fun h => ha ?_) (fun h => hb ?_)
  · rwa [sub_eq_zero.mp h] at hz
  · rwa [sub_eq_zero.mp h] at hz
end
section
variable {F : Set ℂ}
theorem component_eq_or_eq (φ : Circle ≃ₜ F) {a b c : ℂ} (ha : a ∉ F) (hb : b ∉ F) (hc : c ∉ F)
    (hab : connectedComponentIn Fᶜ a ≠ connectedComponentIn Fᶜ b)
    (hac : connectedComponentIn Fᶜ a ≠ connectedComponentIn Fᶜ c)
    (hbc : connectedComponentIn Fᶜ b ≠ connectedComponentIn Fᶜ c) : False := by
  have hcomp := isCompact_of_oArc φ
  have hF := hcomp.isClosed
  have main : ∀ {a b c : ℂ}, a ∉ F → b ∉ F → c ∉ F →
      connectedComponentIn Fᶜ a ≠ connectedComponentIn Fᶜ b →
      connectedComponentIn Fᶜ a ≠ connectedComponentIn Fᶜ c →
      connectedComponentIn Fᶜ b ≠ connectedComponentIn Fᶜ c →
      Bornology.IsBounded (connectedComponentIn Fᶜ a) →
      Bornology.IsBounded (connectedComponentIn Fᶜ b) → False := by
    intro a b c ha hb hc hab hac hbc hba hbb
    obtain ⟨h1A, h1B⟩ := hasLogOn_semicircles φ (div_sub_continuousOn (a := a) hc)
      (div_sub_ne_zero ha hc)
    obtain ⟨h2A, h2B⟩ := hasLogOn_semicircles φ (div_sub_continuousOn (a := b) hc)
      (div_sub_ne_zero hb hc)
    have hA : IsClosed (range (upperArc φ)) := (isCompact_range (upperArc φ).continuous).isClosed
    have hB : IsClosed (range (lowerArc φ)) := (isCompact_range (lowerArc φ).continuous).isClosed
    have hinter := range_upper_inter_lower φ
    have hp : upperArc φ 0 ∈ range (upperArc φ) ∩ range (lowerArc φ) := by rw [hinter]; simp
    have hq : upperArc φ 1 ∈ range (upperArc φ) ∩ range (lowerArc φ) := by rw [hinter]; simp
    obtain ⟨m₁, m₂, hm, hlog⟩ := exists_zpow_mul_zpow_hasLogOn hA hB hp hq hinter h1A h1B h2A h2B
    rw [range_upper_union_lower] at hlog
    rcases hm with hm | hm
    · exact hm (exponent_eq_zero hF hb hc ha hba hab hac hlog)
    · refine hm (exponent_eq_zero (m₂ := m₁) hF ha hc hb hbb hab.symm hbc ?_)
      exact hlog.congr fun z _ => mul_comm _ _
  rcases component_bounded_or hcomp ha hb hab with h1 | h1
  · rcases component_bounded_or hcomp hb hc hbc with h2 | h2
    · exact main ha hb hc hab hac hbc h1 h2
    · exact main ha hc hb hac hab hbc.symm h1 h2
  · rcases component_bounded_or hcomp ha hc hac with h2 | h2
    · exact main ha hb hc hab hac hbc h2 h1
    · exact main hb hc ha hbc hab.symm hac.symm h1 h2
end
section
theorem hasLogOn_sub_sphere {p q : ℂ} {ρ : ℝ} (hpq : ρ < ‖p - q‖) (hρ : 0 < ρ) :
    HasLogOn (sphere p ρ) fun z => z - q := by
  have hne : p - q ≠ 0 := norm_pos_iff.mp (hρ.trans hpq)
  have h : HasLogOn (sphere p ρ) fun z => (z - q) / (p - q) := by
    refine hasLogOn_of_slitPlane (by fun_prop) fun z hz => ?_
    rw [mem_sphere, dist_eq_norm] at hz
    have h1 : (z - q) / (p - q) = 1 + (z - p) / (p - q) := by field_simp; ring
    rw [h1]
    have h2 : ‖(z - p) / (p - q)‖ < 1 := by
      rw [norm_div, hz, div_lt_one (hρ.trans hpq)]
      exact hpq
    refine mem_slitPlane_iff.mpr (Or.inl ?_)
    have h3 := abs_lt.mp ((abs_re_le_norm _).trans_lt h2)
    simp only [add_re, one_re]
    linarith [h3.1]
  refine (h.mul (hasLogOn_const hne)).congr fun z _ => ?_
  field_simp
end
section
theorem hasLogOn_compl_range (α : C(unitInterval, ℂ)) :
    HasLogOn (range α)ᶜ fun z => (z - α 1) / (z - α 0) := by
  have hne : ∀ t, ∀ z ∈ (range α)ᶜ, z - α t ≠ 0 := fun t z hz h =>
    hz ⟨t, (sub_eq_zero.mp h).symm⟩
  refine hasLogOn_of_homotopy (K := (range α)ᶜ) (fun t z => (z - α t) / (z - α 0)) ?_
    (fun z hz => div_self (hne 0 z hz)) (fun t z hz => div_ne_zero (hne t z hz) (hne 0 z hz))
  apply ContinuousOn.div
  · exact continuous_snd.continuousOn.sub (α.continuous.comp continuous_fst).continuousOn
  · exact continuous_snd.continuousOn.sub continuousOn_const
  · rintro ⟨t, z⟩ ⟨-, hz⟩
    exact hne 0 z hz
end
section
theorem not_isPreconnected_compl_union {α β : C(unitInterval, ℂ)} {p q : ℂ} (hα0 : α 0 = p) (hα1 : α 1 = q)
    (hβ0 : β 0 = p) (hβ1 : β 1 = q) (hpq : p ≠ q) (hinter : range α ∩ range β = {p, q}) :
    ¬ IsPreconnected (range α ∪ range β)ᶜ := by
  classical
  intro hconn
  have hAc : IsClosed (range α) := (isCompact_range α.continuous).isClosed
  have hBc : IsClosed (range β) := (isCompact_range β.continuous).isClosed
  obtain ⟨gA, hgA, hfA⟩ := hasLogOn_compl_range α
  obtain ⟨gB, hgB, hfB⟩ := hasLogOn_compl_range β
  simp only [hα0, hα1] at hfA
  simp only [hβ0, hβ1] at hfB
  have hbdd : Bornology.IsBounded (range α ∪ range β) :=
    (isCompact_range α.continuous).isBounded.union (isCompact_range β.continuous).isBounded
  obtain ⟨z₀, hz₀⟩ : ((range α ∪ range β)ᶜ).Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty, compl_empty_iff] at hemp
    rw [hemp] at hbdd
    exact NormedSpace.unbounded_univ ℝ ℂ hbdd
  have hsplit : ∀ {z}, z ∈ (range α ∪ range β)ᶜ → z ∈ (range α)ᶜ ∧ z ∈ (range β)ᶜ := fun hz =>
    ⟨fun h => hz (Or.inl h), fun h => hz (Or.inr h)⟩
  have hratio : ∀ z ∈ (range α ∪ range β)ᶜ, exp (gA z) = exp (gB z) := fun z hz => by
    rw [← hfA z (hsplit hz).1, ← hfB z (hsplit hz).2]
  set c := gA z₀ - gB z₀ with hc
  have hexpc : exp c = 1 := by
    rw [hc, exp_sub, hratio z₀ hz₀, div_self (exp_ne_zero _)]
  have hUo : IsOpen (range α ∪ range β)ᶜ := (hAc.union hBc).isOpen_compl
  have hdiff : ∀ z ∈ (range α ∪ range β)ᶜ, gA z = gB z + c := by
    intro z hz
    have hcontA : ContinuousOn gA (range α ∪ range β)ᶜ := hgA.mono fun w hw => (hsplit hw).1
    have hcontB : ContinuousOn gB (range α ∪ range β)ᶜ := hgB.mono fun w hw => (hsplit hw).2
    have h := eq_of_exp_eq_one (g := fun w => gA w - gB w) hconn (hcontA.sub hcontB)
      (fun w hw => by simp only [exp_sub, hratio w hw]; exact div_self (exp_ne_zero _)) hz hz₀
    rw [hc]
    linear_combination h
  let L : ℂ → ℂ := fun z => if z ∈ range α then gB z + c else gA z
  set ρ := ‖p - q‖ / 2 with hρdef
  have hpqpos : 0 < ‖p - q‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hpq)
  have hρ : 0 < ρ := by positivity
  have hρlt : ρ < ‖p - q‖ := by rw [hρdef]; linarith
  have hnotp : ∀ z ∈ sphere p ρ, z ≠ p := fun z hz h => by
    rw [mem_sphere, h, dist_self] at hz
    exact hρ.ne hz
  have hnotq : ∀ z ∈ sphere p ρ, z ≠ q := fun z hz h => by
    rw [mem_sphere, h, dist_eq_norm, norm_sub_rev] at hz
    exact hρlt.ne hz.symm
  have hLA : ∀ z ∈ (range α)ᶜ, L =ᶠ[𝓝 z] gA := fun z hz => by
    filter_upwards [hAc.isOpen_compl.mem_nhds hz] with w hw
    have hw' : w ∉ range α := hw
    simp only [L, hw', ite_false]
  have hLB : ∀ z ∈ (range β)ᶜ, L =ᶠ[𝓝 z] fun w => gB w + c := fun z hz => by
    filter_upwards [hBc.isOpen_compl.mem_nhds hz] with w hw
    by_cases h : w ∈ range α
    · simp only [L, h, ite_true]
    · simp only [L, h, ite_false]
      exact hdiff w fun h' => h'.elim h hw
  have hnotB : ∀ z ∈ sphere p ρ, z ∈ range α → z ∈ (range β)ᶜ := fun z hz hza hzb => by
    have : z ∈ ({p, q} : Set ℂ) := hinter ▸ ⟨hza, hzb⟩
    rcases this with h | h
    · exact hnotp z hz h
    · exact hnotq z hz h
  have hLcont : ContinuousOn L (sphere p ρ) := by
    intro z hz
    apply ContinuousAt.continuousWithinAt
    by_cases hza : z ∈ range α
    · have hzb := hnotB z hz hza
      exact (((hgB.continuousAt (hBc.isOpen_compl.mem_nhds hzb)).add continuousAt_const)).congr
        (hLB z hzb).symm
    · exact (hgA.continuousAt (hAc.isOpen_compl.mem_nhds hza)).congr (hLA z hza).symm
  have hlogr : HasLogOn (sphere p ρ) fun z => (z - q) / (z - p) := by
    refine ⟨L, hLcont, fun z hz => ?_⟩
    by_cases hza : z ∈ range α
    · simp only [L, hza, ite_true]
      rw [exp_add, hexpc, mul_one]
      exact hfB z (hnotB z hz hza)
    · simp only [L, hza, ite_false]
      exact hfA z hza
  have hfinal : HasLogOn (sphere p ρ) fun z => (z - p) ^ (1 : ℤ) := by
    refine ((hasLogOn_sub_sphere hρlt hρ).div hlogr).congr fun z hz => ?_
    have h1 : z - p ≠ 0 := sub_ne_zero.mpr (hnotp z hz)
    have h2 : z - q ≠ 0 := sub_ne_zero.mpr (hnotq z hz)
    field_simp
  exact one_ne_zero (eq_zero_of_hasLogOn_sphere hρ hfinal)
end
section
variable {F : Set ℂ}
theorem subset_frontier_component (φ : Circle ≃ₜ F) {a b : ℂ} (ha : a ∉ F) (hb : b ∉ F)
    (hab : connectedComponentIn Fᶜ a ≠ connectedComponentIn Fᶜ b) :
    F ⊆ frontier (connectedComponentIn Fᶜ a) := by
  intro x hx
  by_contra hxU
  have hF := (isCompact_of_oArc φ).isClosed
  set U := connectedComponentIn Fᶜ a with hUdef
  have hUo : IsOpen U := isOpen_component hF a
  have hsub : frontier U ⊆ F := frontier_component_subset hF a
  have hK : IsCompact (frontier U) := (isCompact_of_oArc φ).of_isClosed_subset isClosed_frontier
      hsub
  have haU : a ∈ U := mem_connectedComponentIn ha
  have hbU : b ∉ U := fun h => hab (connectedComponentIn_eq h)
  have hlog : HasLogOn (frontier U) fun z => (z - a) / (z - b) :=
    (hasLogOn_diff_point φ (div_sub_continuousOn hb) (div_sub_ne_zero ha hb) hx).mono
      fun y hy => ⟨hsub hy, fun h => hxU (h ▸ hy)⟩
  have haK : a ∉ frontier U := fun h => ha (hsub h)
  have hbK : b ∉ frontier U := fun h => hb (hsub h)
  have heq := component_eq_of_hasLogOn hK haK hbK hlog
  have hbC : b ∈ connectedComponentIn (frontier U)ᶜ a := by
    rw [heq]; exact mem_connectedComponentIn hbK
  have hC := isPreconnected_connectedComponentIn (F := (frontier U)ᶜ) (x := a)
  obtain ⟨y, hy1, hy2⟩ := inter_frontier_nonempty_of_isPreconnected hC
    ⟨a, mem_connectedComponentIn haK, haU⟩ ⟨b, hbC, hbU⟩
  exact connectedComponentIn_subset _ _ hy1 hy2
end
section
variable {F : Set ℂ}
theorem jordan_complex (φ : Circle ≃ₜ F) :
    ∃ A B, IsJordanSplit F A B ∧ Bornology.IsBounded A ∧ ¬ Bornology.IsBounded B := by
  have hcomp := isCompact_of_oArc φ
  have hF := hcomp.isClosed
  have hnotconn : ¬ IsPreconnected Fᶜ := by
    have h := not_isPreconnected_compl_union (α := upperArc φ) (β := lowerArc φ) rfl rfl
      (lowerArc_zero φ) (lowerArc_one φ) (upperArc_zero_ne_one φ) (range_upper_inter_lower φ)
    rwa [range_upper_union_lower] at h
  have hne : ∃ a b, a ∉ F ∧ b ∉ F ∧ connectedComponentIn Fᶜ a ≠ connectedComponentIn Fᶜ b := by
    by_contra hcon
    push Not at hcon
    apply hnotconn
    by_cases hemp : (Fᶜ).Nonempty
    · obtain ⟨x, hx⟩ := hemp
      have : Fᶜ = connectedComponentIn Fᶜ x := by
        refine Subset.antisymm (fun y hy => ?_) (connectedComponentIn_subset _ _)
        rw [hcon x y hx hy]
        exact mem_connectedComponentIn hy
      rw [this]
      exact isPreconnected_connectedComponentIn
    · rw [not_nonempty_iff_eq_empty] at hemp
      rw [hemp]
      exact isPreconnected_empty
  obtain ⟨a₀, b₀, ha₀, hb₀, hab₀⟩ := hne
  obtain ⟨a, b, ha, hb, hab, hbdd⟩ : ∃ a b, a ∉ F ∧ b ∉ F ∧
      connectedComponentIn Fᶜ a ≠ connectedComponentIn Fᶜ b ∧
      Bornology.IsBounded (connectedComponentIn Fᶜ a) := by
    rcases component_bounded_or hcomp ha₀ hb₀ hab₀ with h | h
    · exact ⟨a₀, b₀, ha₀, hb₀, hab₀, h⟩
    · exact ⟨b₀, a₀, hb₀, ha₀, hab₀.symm, h⟩
  have hcover : ∀ c, c ∉ F → c ∈ connectedComponentIn Fᶜ a ∨ c ∈ connectedComponentIn Fᶜ b := by
    intro c hc
    by_contra hcon
    push Not at hcon
    refine component_eq_or_eq φ ha hb hc hab (fun h => hcon.1 ?_) (fun h => hcon.2 ?_)
    · rw [h]; exact mem_connectedComponentIn hc
    · rw [h]; exact mem_connectedComponentIn hc
  have hunion : Fᶜ = connectedComponentIn Fᶜ a ∪ connectedComponentIn Fᶜ b := by
    refine Subset.antisymm (fun c hc => hcover c hc) (union_subset ?_ ?_) <;>
      exact connectedComponentIn_subset _ _
  have hdisj : Disjoint (connectedComponentIn Fᶜ a) (connectedComponentIn Fᶜ b) := by
    refine Set.disjoint_left.mpr fun x hxa hxb => hab ?_
    rw [connectedComponentIn_eq hxa, connectedComponentIn_eq hxb]
  refine ⟨_, _, ⟨hab, ?_, ?_, ?_⟩, hbdd, ?_⟩
  · rw [← compl_eq_univ_sdiff]
    exact componentsIn_eq_pair (isOpen_component hF a) (isOpen_component hF b)
      isPreconnected_connectedComponentIn isPreconnected_connectedComponentIn
      ⟨a, mem_connectedComponentIn ha⟩ ⟨b, mem_connectedComponentIn hb⟩ hdisj hunion
  · exact Subset.antisymm (frontier_component_subset hF a) (subset_frontier_component φ ha hb hab)
  · exact Subset.antisymm (frontier_component_subset hF b)
      (subset_frontier_component φ hb ha hab.symm)
  · intro hbddb
    have huniv : (univ : Set ℂ) = F ∪ (connectedComponentIn Fᶜ a ∪ connectedComponentIn Fᶜ b) := by
      rw [← hunion, union_compl_self]
    have : Bornology.IsBounded (univ : Set ℂ) := by
      rw [huniv]
      exact hcomp.isBounded.union (hbdd.union hbddb)
    exact NormedSpace.unbounded_univ ℝ ℂ this
end
end
section
open Set Topology Metric Complex
universe u v
section
theorem hasLogOn_closedBall {c : ℂ} {r : ℝ} (hr : 0 ≤ r) {f : ℂ → ℂ}
    (hf : ContinuousOn f (closedBall c r)) (hne : ∀ z ∈ closedBall c r, f z ≠ 0) :
    HasLogOn (closedBall c r) f := by
  have hc : c ∈ closedBall c r := mem_closedBall_self hr
  have hmem : ∀ (t : unitInterval), ∀ z ∈ closedBall c r, c + (t : ℝ) • (z - c) ∈ closedBall c r := by
    intro t z hz
    have := (convex_closedBall c r).add_smul_sub_mem hc hz t.2
    exact this
  have h := hasLogOn_of_homotopy (K := closedBall c r)
    (fun t z => f (c + (t : ℝ) • (z - c)) / f c) ?_ (fun z _ => by simp [hne c hc])
    (fun t z hz => div_ne_zero (hne _ (hmem t z hz)) (hne c hc))
  · refine (h.mul (hasLogOn_const (hne c hc))).congr fun z _ => ?_
    simp [hne c hc]
  · refine ContinuousOn.div_const (hf.comp (by fun_prop) ?_) _
    rintro ⟨t, z⟩ ⟨-, hz⟩
    exact hmem t z hz
end
section
end
section
end
end
section
open Set Topology
variable {X : Type*} [TopologicalSpace X]
def IsAdmissible (γ : unitInterval → X) (T : Set unitInterval) : Prop :=
  IsClosed T ∧ (0 : unitInterval) ∈ T ∧ (1 : unitInterval) ∈ T ∧
    ∀ a ∈ T, ∀ b ∈ T, a < b → Ioo a b ∩ T = ∅ → γ a = γ b
private theorem isAdmissible_sInter [T2Space X] {γ : unitInterval → X} (hγ : Continuous γ) {c : Set (Set unitInterval)}
    (hc : ∀ T ∈ c, IsAdmissible γ T) (hchain : IsChain (· ⊆ ·) c) (hne : c.Nonempty) :
    IsAdmissible γ (⋂₀ c) := by
  refine ⟨isClosed_sInter fun T hT => (hc T hT).1, fun T hT => (hc T hT).2.1,
    fun T hT => (hc T hT).2.2.1, fun a ha b hb hab hgap => ?_⟩
  by_contra hne'
  obtain ⟨U, V, hU, hV, haU, hbV, hUV⟩ := t2_separation hne'
  have hUn : γ ⁻¹' U ∈ 𝓝[>] a := mem_nhdsWithin_of_mem_nhds (hγ.continuousAt.preimage_mem_nhds
    (hU.mem_nhds haU))
  have hVn : γ ⁻¹' V ∈ 𝓝[<] b := mem_nhdsWithin_of_mem_nhds (hγ.continuousAt.preimage_mem_nhds
    (hV.mem_nhds hbV))
  obtain ⟨a', ha', hUsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' hab).mp hUn
  obtain ⟨b', hb', hVsub⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' hab).mp hVn
  have ha'' : a < a' := ha'
  have hb'' : b' < b := hb'
  obtain ⟨p, hp⟩ := exists_between (lt_min ha'' hab)
  have hpa' : p < a' := lt_of_lt_of_le hp.2 (min_le_left _ _)
  have hpb : p < b := lt_of_lt_of_le hp.2 (min_le_right _ _)
  obtain ⟨q, hq⟩ := exists_between (max_lt hb'' hpb)
  have hqb' : b' < q := lt_of_le_of_lt (le_max_left _ _) hq.1
  have hpq : p < q := lt_of_le_of_lt (le_max_right _ _) hq.1
  have hmiss : ∃ T ∈ c, Icc p q ∩ T = ∅ := by
    by_contra hall
    push Not at hall
    have hcomp : IsCompact (Icc p q) := isCompact_Icc
    have hnon := hcomp.inter_iInter_nonempty (fun T : c => T.1) (fun T => (hc T.1 T.2).1) ?_
    · obtain ⟨z, hz1, hz2⟩ := hnon
      have hz : z ∈ ⋂₀ c := mem_sInter.mpr fun T hT => mem_iInter.mp hz2 ⟨T, hT⟩
      have hzgap : z ∈ Ioo a b := ⟨lt_of_lt_of_le hp.1 hz1.1, lt_of_le_of_lt hz1.2 hq.2⟩
      have : z ∈ Ioo a b ∩ ⋂₀ c := ⟨hzgap, hz⟩
      rw [hgap] at this
      exact this
    · intro s
      induction s using Finset.induction_on with
      | empty =>
        obtain ⟨T, hT⟩ := hne
        obtain ⟨z, hz⟩ := hall T hT
        exact ⟨z, hz.1, by simp⟩
      | insert T s hTs ih =>
        obtain ⟨z, hz1, hz2⟩ := ih
        by_cases hs : s = ∅
        · subst hs
          obtain ⟨z', hz'⟩ := hall T.1 T.2
          exact ⟨z', hz'.1, by simpa using hz'.2⟩
        ·
          have hmin : ∃ T' ∈ c, (T' ⊆ T.1) ∧ ∀ W ∈ s, T' ⊆ W.1 := by
            have : ∀ s : Finset c, ∃ T' ∈ c, (T' ⊆ T.1) ∧ ∀ W ∈ s, T' ⊆ W.1 := by
              intro s
              induction s using Finset.induction_on with
              | empty => exact ⟨T.1, T.2, Subset.rfl, by simp⟩
              | insert W s _ ih =>
                obtain ⟨T', hT', h1, h2⟩ := ih
                rcases hchain.total hT' W.2 with h | h
                · refine ⟨T', hT', h1, ?_⟩
                  intro W' hW'
                  rcases Finset.mem_insert.mp hW' with rfl | hW'
                  · exact h
                  · exact h2 W' hW'
                · refine ⟨W.1, W.2, h.trans h1, ?_⟩
                  intro W' hW'
                  rcases Finset.mem_insert.mp hW' with rfl | hW'
                  · exact Subset.rfl
                  · exact h.trans (h2 W' hW')
            exact this s
          obtain ⟨T', hT', h1, h2⟩ := hmin
          obtain ⟨z', hz'⟩ := hall T' hT'
          refine ⟨z', hz'.1, ?_⟩
          simp only [Finset.set_biInter_insert]
          refine ⟨h1 hz'.2, ?_⟩
          simp only [mem_iInter]
          exact fun W hW => h2 W hW hz'.2
  obtain ⟨T, hT, hmissT⟩ := hmiss
  have haT : a ∈ T := mem_sInter.mp ha T hT
  have hbT : b ∈ T := mem_sInter.mp hb T hT
  have hTc : IsClosed T := (hc T hT).1
  have hL : IsCompact (T ∩ Iic p) := hTc.isCompact.inter_right isClosed_Iic
  have hR : IsCompact (T ∩ Ici q) := hTc.isCompact.inter_right isClosed_Ici
  obtain ⟨l, hl, hlmax⟩ := hL.exists_isGreatest ⟨a, haT, hp.1.le⟩
  obtain ⟨r, hr, hrmin⟩ := hR.exists_isLeast ⟨b, hbT, hq.2.le⟩
  have hal : a ≤ l := hlmax ⟨haT, hp.1.le⟩
  have hrb : r ≤ b := hrmin ⟨hbT, hq.2.le⟩
  have hlr : l < r := lt_of_le_of_lt hl.2 (lt_of_lt_of_le hpq hr.2)
  have hgapT : Ioo l r ∩ T = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    rintro z ⟨hz1, hzT⟩
    rcases le_total z p with h | h
    · exact absurd (hlmax ⟨hzT, h⟩) (not_le.mpr hz1.1)
    · rcases le_total z q with h' | h'
      · have : z ∈ Icc p q ∩ T := ⟨⟨h, h'⟩, hzT⟩
        rw [hmissT] at this
        exact this
      · exact absurd (hrmin ⟨hzT, h'⟩) (not_le.mpr hz1.2)
  have heq := (hc T hT).2.2.2 l hl.1 r hr.1 hlr hgapT
  have hlU : γ l ∈ U := by
    rcases eq_or_lt_of_le hal with h | h
    · rw [← h]; exact haU
    · exact hUsub ⟨h, lt_of_le_of_lt hl.2 hpa'⟩
  have hrV : γ r ∈ V := by
    rcases eq_or_lt_of_le hrb with h | h
    · rw [h]; exact hbV
    · exact hVsub ⟨lt_of_lt_of_le hqb' hr.2, h⟩
  exact Set.disjoint_left.mp hUV hlU (heq ▸ hrV)
theorem exists_minimal_admissible [T2Space X] {γ : unitInterval → X} (hγ : Continuous γ) :
    ∃ T, Minimal (IsAdmissible γ) T := by
  have hS : IsAdmissible γ (univ : Set unitInterval) :=
    ⟨isClosed_univ, mem_univ _, mem_univ _, fun a _ b _ hab h => by
      obtain ⟨z, hz⟩ := exists_between hab
      have : z ∈ Ioo a b ∩ univ := ⟨hz, mem_univ _⟩
      rw [h] at this
      exact absurd this (notMem_empty z)⟩
  obtain ⟨T, -, hT⟩ := zorn_superset_nonempty {T | IsAdmissible γ T}
    (fun c hc hchain hne => ⟨⋂₀ c, isAdmissible_sInter hγ hc hchain hne,
      fun T hT => sInter_subset_of_mem hT⟩) univ hS
  exact ⟨T, hT⟩
private theorem exists_collapse (Z : Set unitInterval) (hne : Z.Nonempty)
    (hdense : ∀ y ∈ Z, ∀ y' ∈ Z, y < y' → ∃ z ∈ Z, y < z ∧ z < y')
    (hmax : ∀ y ∈ Z, ∃ z ∈ Z, y < z) (hmin : ∀ y ∈ Z, ∃ z ∈ Z, z < y) :
    ∃ c : unitInterval → unitInterval, Monotone c ∧ Continuous c ∧ Dense (c '' Z) ∧ c 0 = 0 ∧ c 1 = 1 ∧
      (∀ y ∈ Z, ∀ y' ∈ Z, y < y' → c y < c y') ∧
      (∀ s t : unitInterval, s < t → Ioc s t ∩ Z = ∅ → c s = c t) := by
  obtain ⟨S, hScount, hSdense⟩ := TopologicalSpace.exists_countable_dense Z
  have hbetween : ∀ y y' : Z, y < y' → ∃ d ∈ S, y < d ∧ d < y' := by
    intro y y' hyy
    obtain ⟨z, hz, h1, h2⟩ := hdense y.1 y.2 y'.1 y'.2 hyy
    have hopen : IsOpen {w : Z | y < w ∧ w < y'} :=
      isOpen_Ioo.preimage continuous_subtype_val
    obtain ⟨d, hd1, hd2⟩ := hSdense.inter_open_nonempty _ hopen ⟨⟨z, hz⟩, h1, h2⟩
    exact ⟨d, hd2, hd1.1, hd1.2⟩
  let D := S
  have : Countable D := hScount.to_subtype
  have hDne : Nonempty D := by
    obtain ⟨y, hy⟩ := hne
    obtain ⟨z, hz, hyz⟩ := hmax y hy
    obtain ⟨d, hd, -⟩ := hbetween ⟨y, hy⟩ ⟨z, hz⟩ hyz
    exact ⟨⟨d, hd⟩⟩
  have : DenselyOrdered D := ⟨fun a b hab => by
    obtain ⟨d, hd, h1, h2⟩ := hbetween a.1 b.1 hab
    exact ⟨⟨d, hd⟩, h1, h2⟩⟩
  have : NoMaxOrder D := ⟨fun a => by
    obtain ⟨z, hz, h⟩ := hmax a.1.1 a.1.2
    obtain ⟨d, hd, h1, -⟩ := hbetween a.1 ⟨z, hz⟩ h
    exact ⟨⟨d, hd⟩, h1⟩⟩
  have : NoMinOrder D := ⟨fun a => by
    obtain ⟨z, hz, h⟩ := hmin a.1.1 a.1.2
    obtain ⟨d, hd, -, h2⟩ := hbetween ⟨z, hz⟩ a.1 h
    exact ⟨⟨d, hd⟩, h2⟩⟩
  let E := Ioo (0 : ℚ) 1
  have : Countable E := Subtype.countable
  have hEne : Nonempty E := ⟨⟨1 / 2, by norm_num, by norm_num⟩⟩
  have : DenselyOrdered E := ⟨fun a b hab => by
    obtain ⟨q, h1, h2⟩ := exists_between (show (a : ℚ) < b from hab)
    exact ⟨⟨q, a.2.1.trans h1, h2.trans b.2.2⟩, h1, h2⟩⟩
  have : NoMaxOrder E := ⟨fun a => by
    obtain ⟨q, h1, h2⟩ := exists_between a.2.2
    exact ⟨⟨q, a.2.1.trans h1, h2⟩, h1⟩⟩
  have : NoMinOrder E := ⟨fun a => by
    obtain ⟨q, h1, h2⟩ := exists_between a.2.1
    exact ⟨⟨q, h1, h2.trans a.2.2⟩, h2⟩⟩
  obtain ⟨e⟩ : Nonempty (D ≃o E) := Order.iso_of_countable_dense D E
  let v : D → ℝ := fun d => ((e d : ℚ) : ℝ)
  have hv0 : ∀ d, 0 ≤ v d := fun d => by
    have := (e d).2.1
    simp only [v]
    exact_mod_cast this.le
  have hv1 : ∀ d, v d ≤ 1 := fun d => by
    have := (e d).2.2
    simp only [v]
    exact_mod_cast this.le
  have hvmono : ∀ {a b : D}, a ≤ b → v a ≤ v b := fun {a b} h => by
    have : (e a : ℚ) ≤ e b := e.monotone h
    simp only [v]
    exact_mod_cast this
  have hvstrict : ∀ {a b : D}, a < b → v a < v b := fun {a b} h => by
    have : (e a : ℚ) < e b := e.strictMono h
    simp only [v]
    exact_mod_cast this
  let W : unitInterval → Set ℝ := fun t => insert 0 (v '' {d : D | ((d : Z) : unitInterval) ≤ t})
  have hWbdd : ∀ t, BddAbove (W t) := fun t => ⟨1, by
    rintro x (rfl | ⟨d, -, rfl⟩)
    · exact zero_le_one
    · exact hv1 d⟩
  have hWne : ∀ t, (W t).Nonempty := fun t => ⟨0, mem_insert _ _⟩
  let r : unitInterval → ℝ := fun t => sSup (W t)
  have hr0 : ∀ t, 0 ≤ r t := fun t => le_csSup (hWbdd t) (mem_insert _ _)
  have hr1 : ∀ t, r t ≤ 1 := fun t => csSup_le (hWne t) (by
    rintro x (rfl | ⟨d, -, rfl⟩)
    · exact zero_le_one
    · exact hv1 d)
  let c : unitInterval → unitInterval := fun t => ⟨r t, hr0 t, hr1 t⟩
  have hcmono : Monotone c := by
    intro s t hst
    refine csSup_le_csSup (hWbdd t) (hWne s) ?_
    rintro x (rfl | ⟨d, hd, rfl⟩)
    · exact mem_insert _ _
    · exact mem_insert_of_mem _ ⟨d, le_trans hd hst, rfl⟩
  have hcD : ∀ d : D, r ((d : Z) : unitInterval) = v d := by
    intro d
    refine le_antisymm (csSup_le (hWne _) ?_) (le_csSup (hWbdd _)
        (mem_insert_of_mem _ ⟨d, le_refl ((d : Z) : unitInterval), rfl⟩))
    rintro x (rfl | ⟨d', hd', rfl⟩)
    · exact hv0 d
    · exact hvmono hd'
  have hdenseimg : Dense (c '' Z) := by
    refine dense_of_exists_between fun a b hab => ?_
    obtain ⟨q, h1, h2⟩ := exists_rat_btwn (show (a : ℝ) < b from hab)
    have hq0 : (0 : ℝ) < q := lt_of_le_of_lt a.2.1 h1
    have hq1 : (q : ℝ) < 1 := lt_of_lt_of_le h2 b.2.2
    have hq0' : (0 : ℚ) < q := by exact_mod_cast hq0
    have hq1' : q < (1 : ℚ) := by exact_mod_cast hq1
    let d : D := e.symm ⟨q, hq0', hq1'⟩
    have hdv : v d = q := by simp [v, d]
    refine ⟨c ((d : Z) : unitInterval), ⟨_, (d : Z).2, rfl⟩, ?_, ?_⟩
    · change (a : ℝ) < r _
      rw [hcD, hdv]
      exact h1
    · change r _ < (b : ℝ)
      rw [hcD, hdv]
      exact h2
  have hcc : Continuous c := hcmono.continuous_of_denseRange
    (hdenseimg.mono (image_subset_range c Z))
  have hsurj : Function.Surjective c := by
    have hcl : IsClosed (range c) := (isCompact_range hcc).isClosed
    have : range c = univ :=
      (hdenseimg.mono (image_subset_range c Z)).closure_eq ▸ hcl.closure_eq.symm
    exact range_eq_univ.mp this
  refine ⟨c, hcmono, hcc, hdenseimg, ?_, ?_, ?_, ?_⟩
  · obtain ⟨t, ht⟩ := hsurj 0
    have h := hcmono (unitInterval.nonneg' (t := t))
    rw [ht] at h
    exact le_antisymm h unitInterval.nonneg'
  · obtain ⟨t, ht⟩ := hsurj 1
    have h := hcmono (unitInterval.le_one' (t := t))
    rw [ht] at h
    exact le_antisymm unitInterval.le_one' h
  · intro y hy y' hy' hyy
    obtain ⟨d₁, hd₁, h1, h2⟩ := hbetween ⟨y, hy⟩ ⟨y', hy'⟩ hyy
    obtain ⟨d₂, hd₂, h3, h4⟩ := hbetween d₁ ⟨y', hy'⟩ h2
    have h5 : c y ≤ c (d₁ : unitInterval) := hcmono (le_of_lt h1)
    have h6 : c (d₂ : unitInterval) ≤ c y' := hcmono (le_of_lt h4)
    have h7 : c (d₁ : unitInterval) < c (d₂ : unitInterval) := by
      change r _ < r _
      rw [hcD ⟨d₁, hd₁⟩, hcD ⟨d₂, hd₂⟩]
      exact hvstrict h3
    exact lt_of_le_of_lt h5 (lt_of_lt_of_le h7 h6)
  · intro s t hst hgap
    refine Subtype.ext ?_
    change sSup (W s) = sSup (W t)
    have : W s = W t := by
      refine congrArg (insert 0) (congrArg _ ?_)
      ext d
      constructor
      · exact fun h => le_trans h hst.le
      · intro h
        by_contra hd
        have hm : ((d : Z) : unitInterval) ∈ Ioc s t ∩ Z := ⟨⟨not_le.mp hd, h⟩, (d : Z).2⟩
        rw [hgap] at hm
        exact hm
    rw [this]
section Minimal
variable [T2Space X] {γ : unitInterval → X} {T : Set unitInterval}
omit [TopologicalSpace X] [T2Space X] in
private theorem Ioo_inter_eq_empty (hT : Minimal (IsAdmissible γ) T) {s t : unitInterval} (hs : s ∈ T)
    (ht : t ∈ T) (_hst : s < t) (heq : γ s = γ t) : Ioo s t ∩ T = ∅ := by
  have hadm : IsAdmissible γ (T \ Ioo s t) := by
    refine ⟨hT.1.1.sdiff isOpen_Ioo, ⟨hT.1.2.1, fun h =>
        absurd h.1 (unitInterval.nonneg' (t := s)).not_gt⟩,
      ⟨hT.1.2.2.1, fun h => absurd h.2 (unitInterval.le_one' (t := t)).not_gt⟩, ?_⟩
    rintro a ⟨haT, ha⟩ b ⟨hbT, hb⟩ hab hgap
    by_cases hempty : Ioo a b ∩ T = ∅
    · exact hT.1.2.2.2 a haT b hbT hab hempty
    obtain ⟨z, hz, hzT⟩ := nonempty_iff_ne_empty.mpr hempty
    have hzin : z ∈ Ioo s t := by
      by_contra hn
      have : z ∈ Ioo a b ∩ (T \ Ioo s t) := ⟨hz, hzT, hn⟩
      rw [hgap] at this
      exact this
    have has : a ≤ s := by
      by_contra hc
      exact ha ⟨not_le.mp hc, hz.1.trans hzin.2⟩
    have htb : t ≤ b := by
      by_contra hc
      exact hb ⟨hzin.1.trans hz.2, not_le.mp hc⟩
    have hab' : a = s := by
      by_contra hne
      have : s ∈ Ioo a b ∩ (T \ Ioo s t) :=
        ⟨⟨lt_of_le_of_ne has hne, hzin.1.trans hz.2⟩, hs, fun h => lt_irrefl _ h.1⟩
      rw [hgap] at this
      exact this
    have hbb : b = t := by
      by_contra hne
      have : t ∈ Ioo a b ∩ (T \ Ioo s t) :=
        ⟨⟨hz.1.trans hzin.2, lt_of_le_of_ne htb (Ne.symm hne)⟩, ht, fun h => lt_irrefl _ h.2⟩
      rw [hgap] at this
      exact this
    rw [hab', hbb]
    exact heq
  have hsub : T ⊆ T \ Ioo s t := hT.2 hadm sdiff_subset
  rw [eq_empty_iff_forall_notMem]
  rintro z ⟨hz, hzT⟩
  exact (hsub hzT).2 hz
private def IsRightEnd (T : Set unitInterval) (t : unitInterval) : Prop := ∃ a ∈ T, a < t ∧ Ioo a t ∩ T = ∅
private theorem exists_between_of_ne (hγ : Continuous γ) (hT : Minimal (IsAdmissible γ) T)
    {s t : unitInterval} (hs : s ∈ T) (ht : t ∈ T) (hst : s < t) (hne : γ s ≠ γ t) :
    ∃ z ∈ T, s < z ∧ z < t ∧ ¬ IsRightEnd T z ∧ γ z ≠ γ s ∧ γ z ≠ γ t := by
  have hTc := hT.1.1
  have hA : IsCompact (T ∩ Icc s t ∩ γ ⁻¹' {γ s}) :=
    (hTc.inter isClosed_Icc).isCompact.inter_right (isClosed_singleton.preimage hγ)
  obtain ⟨a, ha, hamax⟩ := hA.exists_isGreatest ⟨s, ⟨hs, le_rfl, hst.le⟩, rfl⟩
  have hB : IsCompact (T ∩ Icc a t ∩ γ ⁻¹' {γ t}) :=
    (hTc.inter isClosed_Icc).isCompact.inter_right (isClosed_singleton.preimage hγ)
  obtain ⟨b, hb, hbmin⟩ := hB.exists_isLeast ⟨t, ⟨ht, ha.1.2.2, le_rfl⟩, rfl⟩
  have hγa : γ a = γ s := ha.2
  have hγb : γ b = γ t := hb.2
  have hab : a < b := lt_of_le_of_ne hb.1.2.1 fun h => hne (by rw [← hγa, h, hγb])
  have hgapne : Ioo a b ∩ T ≠ ∅ := fun h => hne
      (by rw [← hγa, ← hγb]; exact hT.1.2.2.2 a ha.1.1 b hb.1.1 hab h)
  obtain ⟨p, hp, hpT⟩ := nonempty_iff_ne_empty.mpr hgapne
  have hsa : s ≤ a := ha.1.2.1
  have hbt : b ≤ t := hb.1.2.2
  have hps : γ p ≠ γ s := fun h =>
    absurd (hamax ⟨⟨hpT, hsa.trans hp.1.le, hp.2.le.trans hbt⟩, h⟩) (not_le.mpr hp.1)
  have hpt : γ p ≠ γ t := fun h =>
    absurd (hbmin ⟨⟨hpT, hp.1.le, hp.2.le.trans hbt⟩, h⟩) (not_le.mpr hp.2)
  by_cases hre : IsRightEnd T p
  · obtain ⟨q, hqT, hqp, hgap⟩ := hre
    have hγq : γ q = γ p := hT.1.2.2.2 q hqT p hpT hqp hgap
    have haq : a ≤ q := by
      by_contra hc
      have : a ∈ Ioo q p ∩ T := ⟨⟨not_le.mp hc, hp.1⟩, ha.1.1⟩
      rw [hgap] at this
      exact this
    have haq' : a < q := lt_of_le_of_ne haq fun h => hps (by rw [← hγq, ← h, hγa])
    refine ⟨q, hqT, lt_of_le_of_lt hsa haq', hqp.trans (hp.2.trans_le hbt), ?_, hγq ▸ hps, hγq ▸
        hpt⟩
    rintro ⟨q', hq'T, hq'q, hgap'⟩
    have hγq' : γ q' = γ q := hT.1.2.2.2 q' hq'T q hqT hq'q hgap'
    have := Ioo_inter_eq_empty hT hq'T hpT (hq'q.trans hqp) (hγq'.trans hγq)
    have hm : q ∈ Ioo q' p ∩ T := ⟨⟨hq'q, hqp⟩, hqT⟩
    rw [this] at hm
    exact hm
  · exact ⟨p, hpT, lt_of_le_of_lt hsa hp.1, hp.2.trans_le hbt, hre, hps, hpt⟩
private def coreSet (T : Set unitInterval) (γ : unitInterval → X) : Set unitInterval :=
  {t | t ∈ T ∧ ¬ IsRightEnd T t ∧ γ t ≠ γ 0 ∧ γ t ≠ γ 1}
private theorem exists_core_between (hγ : Continuous γ) (hT : Minimal (IsAdmissible γ) T)
    (h01 : γ 0 ≠ γ 1) {s t : unitInterval} (hs : s ∈ T) (ht : t ∈ T) (hst : s < t) (hne : γ s ≠ γ t) :
    ∃ z ∈ coreSet T γ, s < z ∧ z < t ∧ γ z ≠ γ s := by
  have hTc := hT.1.1
  have h0T := hT.1.2.1
  have h1T := hT.1.2.2.1
  have hA : IsCompact (T ∩ γ ⁻¹' {γ 0}) := hTc.isCompact.inter_right
      (isClosed_singleton.preimage hγ)
  have hB : IsCompact (T ∩ γ ⁻¹' {γ 1}) := hTc.isCompact.inter_right
      (isClosed_singleton.preimage hγ)
  obtain ⟨a, ha, hamax⟩ := hA.exists_isGreatest ⟨0, h0T, rfl⟩
  obtain ⟨b, hb, hbmin⟩ := hB.exists_isLeast ⟨1, h1T, rfl⟩
  have hγa : γ a = γ 0 := ha.2
  have hγb : γ b = γ 1 := hb.2
  have h01lt : (0 : unitInterval) < 1 := zero_lt_one
  have hend0 : ∀ z ∈ T, z < a → z = 0 := by
    intro z hz hza
    by_contra h0
    have hzpos : 0 < z := lt_of_le_of_ne unitInterval.nonneg' (Ne.symm h0)
    have := Ioo_inter_eq_empty hT h0T ha.1 (hzpos.trans hza) hγa.symm
    have hm : z ∈ Ioo 0 a ∩ T := ⟨⟨hzpos, hza⟩, hz⟩
    rw [this] at hm
    exact hm
  have hend1 : ∀ z ∈ T, b < z → z = 1 := by
    intro z hz hbz
    by_contra h1
    have hzlt : z < 1 := lt_of_le_of_ne unitInterval.le_one' h1
    have := Ioo_inter_eq_empty hT hb.1 h1T (hbz.trans hzlt) hγb
    have hm : z ∈ Ioo b 1 ∩ T := ⟨⟨hbz, hzlt⟩, hz⟩
    rw [this] at hm
    exact hm
  have hab : a < b := by
    rcases lt_trichotomy a b with h | h | h
    · exact h
    · exact absurd (by rw [← hγa, h, hγb]) h01
    · exact absurd (by rw [← hγb, hend0 b hb.1 h]) h01.symm
  have hsb : s < b := by
    by_contra hc
    rw [not_lt] at hc
    have ht1 : t = 1 := hend1 t ht (lt_of_le_of_lt hc hst)
    rcases eq_or_lt_of_le hc with h | h
    · exact hne (by rw [← h, hγb, ht1])
    · have hs1 := hend1 s hs h
      rw [hs1, ht1] at hst
      exact lt_irrefl _ hst
  have hat : a < t := by
    by_contra hc
    rw [not_lt] at hc
    have hs0 : s = 0 := hend0 s hs (lt_of_lt_of_le hst hc)
    rcases eq_or_lt_of_le hc with h | h
    · exact hne (by rw [h, hγa, hs0])
    · have ht0 := hend0 t ht h
      rw [ht0, hs0] at hst
      exact lt_irrefl _ hst
  set s₁ := max s a with hs₁
  set t₁ := min t b with ht₁
  have hs₁T : s₁ ∈ T := by
    rcases max_choice s a with h | h <;> rw [hs₁, h]
    · exact hs
    · exact ha.1
  have ht₁T : t₁ ∈ T := by
    rcases min_choice t b with h | h <;> rw [ht₁, h]
    · exact ht
    · exact hb.1
  have hst₁ : s₁ < t₁ := max_lt (lt_min hst hsb) (lt_min hat hab)
  have hne₁ : γ s₁ ≠ γ t₁ := by
    intro h
    rcases max_choice s a with h1 | h1 <;> rcases min_choice t b with h2 | h2 <;>
      rw [hs₁, ht₁, h1, h2] at h
    · exact hne h
    · exact absurd (hbmin ⟨hs, h.trans hγb⟩) (not_le.mpr hsb)
    · exact absurd (hamax ⟨ht, (h.symm.trans hγa)⟩) (not_le.mpr hat)
    · exact h01 (by rw [← hγa, h, hγb])
  obtain ⟨z, hzT, h1, h2, hre, h3, h4⟩ := exists_between_of_ne hγ hT hs₁T ht₁T hst₁ hne₁
  have hza : a < z := lt_of_le_of_lt (le_max_right _ _) h1
  have hzb : z < b := lt_of_lt_of_le h2 (min_le_right _ _)
  have hz0 : γ z ≠ γ 0 := fun h => absurd (hamax ⟨hzT, h⟩) (not_le.mpr hza)
  have hz1 : γ z ≠ γ 1 := fun h => absurd (hbmin ⟨hzT, h⟩) (not_le.mpr hzb)
  refine ⟨z, ⟨hzT, hre, hz0, hz1⟩, lt_of_le_of_lt (le_max_left _ _) h1,
    lt_of_lt_of_le h2 (min_le_left _ _), ?_⟩
  intro h
  rcases max_choice s a with h' | h'
  · rw [hs₁, h'] at h3
    exact h3 h
  ·
    rw [hs₁, h'] at h3
    have hsa : s ≤ a := max_eq_right_iff.mp h'
    rcases eq_or_lt_of_le hsa with he | hl
    · exact h3 (by rw [h, he])
    · have := Ioo_inter_eq_empty hT hs hzT (hl.trans hza) h.symm
      have hm : a ∈ Ioo s z ∩ T := ⟨⟨hl, hza⟩, ha.1⟩
      rw [this] at hm
      exact hm
end Minimal
theorem exists_arc_of_path [T2Space X] {γ : unitInterval → X} (hγ : Continuous γ) (h01 : γ 0 ≠ γ 1) :
    ∃ e : unitInterval → X, Continuous e ∧ Function.Injective e ∧ e 0 = γ 0 ∧ e 1 = γ 1 ∧
      range e ⊆ range γ := by
  classical
  obtain ⟨T, hT⟩ := exists_minimal_admissible hγ
  have h0T := hT.1.2.1
  have h1T := hT.1.2.2.1
  have h01lt : (0 : unitInterval) < 1 := zero_lt_one
  have hZsub : coreSet T γ ⊆ T := fun _ h => h.1
  have hcore := fun {s t : unitInterval} => @exists_core_between X _ _ γ T hγ hT h01 s t
  have hdist : ∀ y ∈ coreSet T γ, ∀ y' ∈ coreSet T γ, y < y' → γ y ≠ γ y' := by
    intro y hy y' hy' hyy heq
    exact hy'.2.1 ⟨y, hy.1, hyy, Ioo_inter_eq_empty hT hy.1 hy'.1 hyy heq⟩
  obtain ⟨c, hcm, hcc, hcd, hc0, hc1, hcs, hcgap⟩ := exists_collapse (coreSet T γ)
    (by
      obtain ⟨z, hz, -⟩ := hcore h0T h1T h01lt h01
      exact ⟨z, hz⟩)
    (fun y hy y' hy' hyy => by
      obtain ⟨z, hz, h1, h2, -⟩ := hcore hy.1 hy'.1 hyy (hdist y hy y' hy' hyy)
      exact ⟨z, hz, h1, h2⟩)
    (fun y hy => by
      have hy1 : y < 1 := lt_of_le_of_ne unitInterval.le_one' fun h => hy.2.2.2 (by rw [h])
      obtain ⟨z, hz, h1, -⟩ := hcore hy.1 h1T hy1 hy.2.2.2
      exact ⟨z, hz, h1⟩)
    (fun y hy => by
      have hy0 : 0 < y := lt_of_le_of_ne unitInterval.nonneg' fun h => hy.2.2.1 (by rw [← h])
      obtain ⟨z, hz, -, h2, -⟩ := hcore h0T hy.1 hy0 (Ne.symm hy.2.2.1)
      exact ⟨z, hz, h2⟩)
  have hTcl : IsClosed T := hT.1.1
  have hcT : c '' T = univ := by
    have h1 : IsClosed (c '' T) := (hTcl.isCompact.image hcc).isClosed
    have h2 : closure (c '' coreSet T γ) ⊆ c '' T :=
      h1.closure_subset_iff.mpr (image_mono hZsub)
    rw [hcd.closure_eq] at h2
    exact univ_subset_iff.mp h2
  have hlt : ∀ s ∈ T, ∀ t ∈ T, s < t → γ s ≠ γ t → c s < c t := by
    intro s hs t ht hst hne
    obtain ⟨z, hz, h1, h2, h3⟩ := hcore hs ht hst hne
    obtain ⟨z', hz', h4, h5, -⟩ := hcore hs hz.1 h1 (Ne.symm h3)
    exact lt_of_le_of_lt (hcm h4.le) (lt_of_lt_of_le (hcs z' hz' z hz h5) (hcm h2.le))
  have hfib : ∀ s ∈ T, ∀ t ∈ T, c s = c t → γ s = γ t := by
    intro s hs t ht h
    rcases lt_trichotomy s t with hst | rfl | hst
    · by_contra hne
      exact absurd h (hlt s hs t ht hst hne).ne
    · rfl
    · by_contra hne
      exact absurd h (hlt t ht s hs hst (Ne.symm hne)).ne'
  let cT : T → unitInterval := fun t => c t
  have hcTc : Continuous cT := hcc.comp continuous_subtype_val
  have hcTs : Function.Surjective cT := fun r => by
    have : r ∈ c '' T := hcT ▸ mem_univ r
    obtain ⟨t, ht, rfl⟩ := this
    exact ⟨⟨t, ht⟩, rfl⟩
  have : CompactSpace T := isCompact_iff_compactSpace.mp hTcl.isCompact
  have hq : IsQuotientMap cT := hcTc.isClosedMap.isQuotientMap hcTc hcTs
  let e : unitInterval → X := fun r => γ (Classical.choose (hcTs r)).1
  have hee : ∀ t : T, e (cT t) = γ t := fun t =>
    hfib _ (Classical.choose (hcTs (cT t))).2 _ t.2 (Classical.choose_spec (hcTs (cT t)))
  have hecont : Continuous e := by
    rw [hq.continuous_iff]
    have : e ∘ cT = fun t : T => γ t := funext hee
    rw [this]
    exact hγ.comp continuous_subtype_val
  refine ⟨e, hecont, ?_, ?_, ?_, ?_⟩
  · intro r r' h
    obtain ⟨s, rfl⟩ := hcTs r
    obtain ⟨t, rfl⟩ := hcTs r'
    rw [hee, hee] at h
    have key : ∀ s t : unitInterval, s ∈ T → t ∈ T → s < t → γ s = γ t → c s = c t := by
      intro s t hs ht hst heq
      refine hcgap s t hst ?_
      have hgap := Ioo_inter_eq_empty hT hs ht hst heq
      rw [eq_empty_iff_forall_notMem]
      rintro z ⟨hz1, hz2⟩
      rcases eq_or_lt_of_le hz1.2 with he | hl
      · exact (he ▸ hz2).2.1 ⟨s, hs, hst, hgap⟩
      · have : z ∈ Ioo s t ∩ T := ⟨⟨hz1.1, hl⟩, hz2.1⟩
        rw [hgap] at this
        exact this
    rcases lt_trichotomy s.1 t.1 with hst | hst | hst
    · exact key _ _ s.2 t.2 hst h
    · exact congrArg cT (Subtype.ext hst)
    · exact (key _ _ t.2 s.2 hst h.symm).symm
  · have := hee ⟨0, h0T⟩
    simpa [cT, hc0] using this
  · have := hee ⟨1, h1T⟩
    simpa [cT, hc1] using this
  · rintro _ ⟨r, rfl⟩
    exact ⟨_, rfl⟩
end
section
open Set Topology Metric Complex
universe u
theorem HasLogOn.union_of_isPreconnected {T : Type u} [TopologicalSpace T] {A B : Set T}
    (hA : IsClosed A) (hB : IsClosed B) (hAB : IsPreconnected (A ∩ B)) {f : T → ℂ}
    (h₁ : HasLogOn A f) (h₂ : HasLogOn B f) : HasLogOn (A ∪ B) f := by
  obtain ⟨gA, cA, eA⟩ := h₁
  obtain ⟨gB, cB, eB⟩ := h₂
  by_cases hne : (A ∩ B).Nonempty
  · obtain ⟨x₀, hx₀⟩ := hne
    let c := gA x₀ - gB x₀
    have hexp : ∀ x ∈ A ∩ B, exp (gA x - gB x) = 1 := fun x hx => by
      rw [exp_sub, ← eA x hx.1, ← eB x hx.2]
      have : exp (gB x) ≠ 0 := exp_ne_zero _
      rw [← eB x hx.2] at this
      exact div_self this
    have hc : exp c = 1 := hexp x₀ hx₀
    refine hasLogOn_union (gA := gA) (gB := fun x => gB x + c) hA hB cA
      (cB.add continuousOn_const) eA (fun x hx => ?_) fun x hx => ?_
    · simp only [exp_add, hc, mul_one]
      exact eB x hx
    · have := eq_of_exp_eq_one (g := fun x => gA x - gB x) hAB
        ((cA.mono inter_subset_left).sub (cB.mono inter_subset_right)) hexp hx hx₀
      simp only [c]
      linear_combination this
  · exact hasLogOn_union hA hB cA cB eA eB fun x hx => absurd ⟨x, hx⟩ hne
theorem janiszewski {K₁ K₂ : Set ℂ} (h₁ : IsCompact K₁) (h₂ : IsCompact K₂)
    (hK : IsPreconnected (K₁ ∩ K₂)) {a b : ℂ} (ha : a ∉ K₁ ∪ K₂) (hb : b ∉ K₁ ∪ K₂)
    (hab₁ : b ∈ connectedComponentIn K₁ᶜ a) (hab₂ : b ∈ connectedComponentIn K₂ᶜ a) :
    b ∈ connectedComponentIn (K₁ ∪ K₂)ᶜ a := by
  have l₁ := hasLogOn_div_of_same_component h₁.isClosed (fun h => ha (Or.inl h)) hab₁
  have l₂ := hasLogOn_div_of_same_component h₂.isClosed (fun h => ha (Or.inr h)) hab₂
  have l := (l₁.union_of_isPreconnected h₁.isClosed h₂.isClosed hK (h₂ := l₂)).inv
  have heq := component_eq_of_hasLogOn (h₁.union h₂) ha hb (l.congr fun z _ => by rw [inv_div])
  rw [heq]
  exact mem_connectedComponentIn hb
end
section
open Set Topology Metric Complex
noncomputable def arcPoint {F : Set ℂ} (φ : Circle ≃ₜ F) (t : Circle) (θ : ℝ) : ℂ :=
  (φ (t * Circle.exp θ)).1
theorem continuous_arcPoint {F : Set ℂ} (φ : Circle ≃ₜ F) :
    Continuous fun p : Circle × ℝ => arcPoint φ p.1 p.2 := by
  unfold arcPoint
  have : Continuous fun p : Circle × ℝ => p.1 * Circle.exp p.2 := by
    exact continuous_fst.mul (Circle.exp.continuous.comp continuous_snd)
  exact continuous_subtype_val.comp (φ.continuous.comp this)
theorem exists_angle_near (t s : Circle) (η : ℝ) (h0 : 0 ≤ η) (h1 : η ≤ Real.pi) :
    ∃ θ : ℝ, -η ≤ θ ∧ θ ≤ 2 * Real.pi - η ∧ s = t * Circle.exp θ := by
  set a := (t⁻¹ * s) with ha
  have hrep : t⁻¹ * s = Circle.exp (Complex.arg (a : ℂ)) := (Circle.exp_arg a).symm
  have hs : s = t * Circle.exp (Complex.arg (a : ℂ)) := by
    rw [← hrep]
    group
  by_cases h : -η ≤ Complex.arg (a : ℂ)
  · refine ⟨Complex.arg (a : ℂ), h, ?_, hs⟩
    linarith [Complex.arg_le_pi (a : ℂ)]
  · rw [not_le] at h
    refine ⟨Complex.arg (a : ℂ) + 2 * Real.pi, by linarith [Complex.neg_pi_lt_arg (a : ℂ)],
      by linarith, ?_⟩
    rw [Circle.exp_add, Circle.exp_two_pi, mul_one]
    exact hs
theorem exists_arc_constants {F : Set ℂ} (φ : Circle ≃ₜ F) {ε : ℝ} (hε : 0 < ε) :
    ∃ η ρ : ℝ, 0 < η ∧ η < Real.pi ∧ 0 < ρ ∧
      (∀ t θ, |θ| ≤ η → dist (arcPoint φ t θ) (arcPoint φ t 0) < ε) ∧
      (∀ t θ, θ ∈ Icc η (2 * Real.pi - η) → ρ ≤ dist (arcPoint φ t θ) (arcPoint φ t 0)) := by
  have hunif : UniformContinuous fun s : Circle => (φ s).1 :=
    CompactSpace.uniformContinuous_of_continuous (continuous_subtype_val.comp φ.continuous)
  obtain ⟨η₀, hη₀, hη⟩ := Metric.uniformContinuous_iff.mp hunif ε hε
  set η := min (η₀ / 2) 1 with hηdef
  have hηpos : 0 < η := lt_min (by positivity) one_pos
  have hηpi : η < Real.pi := lt_of_le_of_lt (min_le_right _ _) (by linarith [Real.two_le_pi])
  have hηle : η < η₀ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hcomp : IsCompact ((univ : Set Circle) ×ˢ Icc η (2 * Real.pi - η)) :=
    isCompact_univ.prod isCompact_Icc
  have hne : ((univ : Set Circle) ×ˢ Icc η (2 * Real.pi - η)).Nonempty :=
    ⟨(1, η), mem_univ _, by constructor <;> linarith [Real.two_le_pi]⟩
  let G : Circle × ℝ → ℝ := fun p => dist (arcPoint φ p.1 p.2) (arcPoint φ p.1 0)
  have hG : Continuous G := by
    have h1 := continuous_arcPoint φ
    have h2 : Continuous fun p : Circle × ℝ => arcPoint φ p.1 0 :=
      h1.comp (continuous_fst.prodMk continuous_const)
    exact h1.dist h2
  obtain ⟨p, hp, hmin⟩ := hcomp.exists_isMinOn hne hG.continuousOn
  have hpos : 0 < G p := by
    rw [dist_pos]
    intro heq
    have hinj := φ.injective (Subtype.ext heq)
    have h1 : Circle.exp p.2 = 1 := by
      have : p.1 * Circle.exp p.2 = p.1 * Circle.exp 0 := hinj
      simpa using this
    have hθ := hp.2
    have h2 : Circle.exp p.2 = Circle.exp 0 := by simpa using h1
    rw [Circle.exp_eq_exp] at h2
    obtain ⟨m, hm⟩ := h2
    have hle : ((m : ℝ)) * (2 * Real.pi) = p.2 := by linarith
    have hm0 : (0 : ℝ) < m := by
      by_contra hc
      rw [not_lt] at hc
      nlinarith [hθ.1, Real.pi_pos]
    have hm1 : (m : ℝ) < 1 := by
      by_contra hc
      rw [not_lt] at hc
      nlinarith [hθ.2, Real.pi_pos]
    have h3 : 0 < m := by exact_mod_cast hm0
    have h4 : m < 1 := by exact_mod_cast hm1
    omega
  refine ⟨η, G p, hηpos, hηpi, hpos, fun t θ hθ => ?_, fun t θ hθ => ?_⟩
  · refine hη ?_
    have : dist (t * Circle.exp θ) (t * Circle.exp 0) ≤ |θ| := by
      rw [Circle.exp_zero, mul_one]
      change dist ((t * Circle.exp θ : Circle) : ℂ) (t : ℂ) ≤ |θ|
      have h1 : ((t * Circle.exp θ : Circle) : ℂ) - (t : ℂ) = t * (exp (I * θ) - 1) := by
        rw [Circle.coe_mul, Circle.coe_exp]
        ring_nf
      rw [dist_eq_norm, h1, norm_mul, Circle.norm_coe, one_mul]
      exact Real.norm_exp_I_mul_ofReal_sub_one_le
    exact lt_of_le_of_lt this (lt_of_le_of_lt hθ hηle)
  · exact isMinOn_iff.mp hmin (t, θ) ⟨mem_univ t, hθ⟩
theorem exists_small_connector {F : Set ℂ} (φ : Circle ≃ₜ F) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x y : ℂ, x ∉ F → y ∉ F → y ∈ connectedComponentIn Fᶜ x → dist x y < δ →
      ∃ C : Set ℂ, IsPathConnected C ∧ C ⊆ Fᶜ ∧ x ∈ C ∧ y ∈ C ∧ C ⊆ ball x ε := by
  obtain ⟨η, ρ, hη, hηπ, hρ, hnear, hfar⟩ := exists_arc_constants φ (half_pos hε)
  refine ⟨min ρ (ε / 2), lt_min hρ (half_pos hε), fun x y hx hy hxy hdist => ?_⟩
  have hδρ : dist x y < ρ := lt_of_lt_of_le hdist (min_le_left _ _)
  have hδε : dist x y < ε / 2 := lt_of_lt_of_le hdist (min_le_right _ _)
  by_cases hseg : Disjoint (segment ℝ x y) F
  · refine ⟨segment ℝ x y, (convex_segment x y).isPathConnected ⟨x, left_mem_segment ℝ x y⟩, ?_,
      left_mem_segment ℝ x y, right_mem_segment ℝ x y, ?_⟩
    · exact fun z hz hzF => Set.disjoint_left.mp hseg hz hzF
    · refine (convex_ball x ε).segment_subset (mem_ball_self hε) ?_
      rw [mem_ball']
      linarith
  obtain ⟨u, huseg, huF⟩ := not_disjoint_iff.mp hseg
  have hFc : IsCompact F := isCompact_of_oArc φ
  let t : Circle := φ.symm ⟨u, huF⟩
  have hut : arcPoint φ t 0 = u := by
    simp [arcPoint, t]
  have hthetac : Continuous fun θ : ℝ => arcPoint φ t θ :=
    (continuous_arcPoint φ).comp (continuous_const.prodMk continuous_id)
  set A := (fun θ : ℝ => arcPoint φ t θ) '' Icc (-η) η with hA
  set A' := (fun θ : ℝ => arcPoint φ t θ) '' Icc η (2 * Real.pi - η) with hA'
  have hAc : IsCompact A := isCompact_Icc.image hthetac
  have hA'c : IsCompact A' := isCompact_Icc.image hthetac
  have hcover : F = A ∪ A' := by
    ext z
    constructor
    · intro hz
      obtain ⟨θ, h1, h2, h3⟩ := exists_angle_near t (φ.symm ⟨z, hz⟩) η hη.le hηπ.le
      have hzθ : arcPoint φ t θ = z := by
        simp [arcPoint, ← h3]
      by_cases hθ : θ ≤ η
      · exact Or.inl ⟨θ, ⟨h1, hθ⟩, hzθ⟩
      · exact Or.inr ⟨θ, ⟨(not_le.mp hθ).le, h2⟩, hzθ⟩
    · rintro (⟨θ, -, rfl⟩ | ⟨θ, -, rfl⟩) <;> exact (φ _).2
  have hAball : A ⊆ ball u (ε / 2) := by
    rintro _ ⟨θ, hθ, rfl⟩
    rw [mem_ball, ← hut]
    exact hnear t θ (abs_le.mpr hθ)
  have hA'far : ∀ z ∈ A', ρ ≤ dist z u := by
    rintro _ ⟨θ, hθ, rfl⟩
    rw [← hut]
    exact hfar t θ hθ
  have hxu : dist x u ≤ dist x y := by
    have h := (convex_closedBall x (dist x y)).segment_subset
      (mem_closedBall_self dist_nonneg) (mem_closedBall'.mpr le_rfl) huseg
    exact mem_closedBall'.mp h
  have hyu : dist y u ≤ dist x y := by
    have h := (convex_closedBall y (dist x y)).segment_subset
      (mem_closedBall.mpr le_rfl) (mem_closedBall_self dist_nonneg) huseg
    exact mem_closedBall'.mp h
  have hsegball : segment ℝ x y ⊆ ball u (dist x y + (min ρ (ε / 2) - dist x y) / 2) := by
    have hgap : 0 < min ρ (ε / 2) - dist x y := by linarith
    refine (convex_ball _ _).segment_subset ?_ ?_ <;> rw [mem_ball] <;> linarith
  have hsegmin : ∀ w ∈ segment ℝ x y, dist w u < min ρ (ε / 2) := by
    intro w hw
    have := mem_ball.mp (hsegball hw)
    linarith
  set E := sphere u (ε / 2) with hE
  have hEc : IsCompact E := isCompact_sphere u _
  set K := A' ∪ E with hK
  have hKc : IsCompact K := hA'c.union hEc
  have hsegK : segment ℝ x y ⊆ Kᶜ := by
    rintro w hw (h | h)
    · linarith [hA'far w h, hsegmin w hw, min_le_left ρ (ε / 2)]
    · have h' : dist w u = ε / 2 := h
      linarith [hsegmin w hw, min_le_right ρ (ε / 2)]
  have hxseg := left_mem_segment ℝ x y
  have hyseg := right_mem_segment ℝ x y
  have hyK : y ∈ connectedComponentIn Kᶜ x :=
    (convex_segment x y).isPreconnected.subset_connectedComponentIn hxseg hsegK hyseg
  obtain ⟨l₂, hl₂c, hl₂⟩ := hasLogOn_div_of_same_component hKc.isClosed (hsegK hxseg) hyK
  obtain ⟨l₁, hl₁c, hl₁⟩ := hasLogOn_div_of_same_component hFc.isClosed hx hxy
  have hA'F : A' ⊆ F := by rw [hcover]; exact subset_union_right
  have hAF : A ⊆ F := by rw [hcover]; exact subset_union_left
  have hA'pre : IsPreconnected A' := isPreconnected_Icc.image _ hthetac.continuousOn
  have hexp : ∀ z ∈ A', exp (l₂ z - l₁ z) = 1 := by
    intro z hz
    have h1 := hl₁ z (hA'F hz)
    have h2 := hl₂ z (Or.inl hz)
    rw [exp_sub, ← h1, ← h2]
    refine div_self ?_
    rw [h1]
    exact exp_ne_zero _
  have hdiff : ContinuousOn (fun z => l₂ z - l₁ z) A' :=
    (hl₂c.mono subset_union_left).sub (hl₁c.mono hA'F)
  have hp : arcPoint φ t η ∈ A' := ⟨η, ⟨le_rfl, by linarith⟩, rfl⟩
  set k := l₂ (arcPoint φ t η) - l₁ (arcPoint φ t η) with hk
  have hkexp : exp k = 1 := hexp _ hp
  have hlogU : HasLogOn (A ∪ K) fun z => (z - y) / (z - x) := by
    refine hasLogOn_union (gA := fun z => l₁ z + k) (gB := l₂) hAc.isClosed hKc.isClosed
      ((hl₁c.mono hAF).add continuousOn_const) hl₂c (fun z hz => ?_) hl₂ ?_
    · rw [exp_add, hkexp, mul_one]
      exact hl₁ z (hAF hz)
    · rintro z ⟨hzA, hzK⟩
      have hzA' : z ∈ A' := by
        rcases hzK with h | h
        · exact h
        · have h' : dist z u = ε / 2 := h
          exact absurd (mem_ball.mp (hAball hzA)) (by linarith)
      have := eq_of_exp_eq_one hA'pre hdiff hexp hzA' hp
      linear_combination -this
  have hUc : IsCompact (A ∪ K) := hAc.union hKc
  have hset : A ∪ K = F ∪ E := by rw [hK, ← union_assoc, ← hcover]
  rw [hset] at hlogU hUc
  have hxU : x ∉ F ∪ E := fun h => h.elim hx fun h' => hsegK hxseg (Or.inr h')
  have hyU : y ∉ F ∪ E := fun h => h.elim hy fun h' => hsegK hyseg (Or.inr h')
  have hcomp := component_eq_of_hasLogOn hUc hxU hyU
    (hlogU.inv.congr fun z _ => by rw [inv_div])
  have hyin : y ∈ connectedComponentIn (F ∪ E)ᶜ x := hcomp ▸ mem_connectedComponentIn hyU
  have hxin : x ∈ connectedComponentIn (F ∪ E)ᶜ x := mem_connectedComponentIn hxU
  refine ⟨connectedComponentIn (F ∪ E)ᶜ x,
    (isOpen_component hUc.isClosed x).isConnected_iff_isPathConnected.mp
      (isConnected_connectedComponentIn_iff.mpr hxU), ?_, hxin, hyin, ?_⟩
  · exact fun z hz hzF => connectedComponentIn_subset _ _ hz (Or.inl hzF)
  · intro z hz
    have hball : z ∈ ball u (ε / 2) := by
      by_contra hout
      obtain ⟨w, hw1, hw2⟩ := inter_frontier_nonempty_of_isPreconnected (U := ball u (ε / 2))
        (isPreconnected_connectedComponentIn (F := (F ∪ E)ᶜ) (x := x))
        ⟨x, hxin, by rw [mem_ball]; linarith⟩ ⟨z, hz, hout⟩
      exact connectedComponentIn_subset _ _ hw1 (Or.inr (frontier_ball_subset_sphere hw2))
    rw [mem_ball] at hball ⊢
    have := dist_triangle z u x
    rw [dist_comm u x] at this
    linarith
theorem exists_path_of_tendsto {p : ℕ → unitInterval → ℂ} (hp : ∀ n, Continuous (p n))
    (hlink : ∀ n, p n 1 = p (n + 1) 0) {L : ℂ} {r : ℕ → ℝ}
        (hr : Filter.Tendsto r Filter.atTop (𝓝 0))
    (hclose : ∀ n t, dist (p n t) L ≤ r n) :
    ∃ γ : unitInterval → ℂ, Continuous γ ∧ γ 0 = p 0 0 ∧ γ 1 = L ∧ ∀ t, t ≠ 1 → ∃ n s, γ t = p n s := by
  classical
  let p' : ℕ → ℝ → ℂ := fun n s => p n (projIcc 0 1 zero_le_one s)
  have hp'c : ∀ n, Continuous (p' n) := fun n => (hp n).comp continuous_projIcc
  have hp'0 : ∀ n, p' n 0 = p n 0 := fun n => by
    simp only [p', projIcc_left]
    rfl
  have hp'1 : ∀ n, p' n 1 = p n 1 := fun n => by
    simp only [p', projIcc_right]
    rfl
  let Γ : ℝ → ℂ := fun s => p' ⌊s⌋₊ (s - ⌊s⌋₊)
  have hstep : ∀ n : ℕ, ContinuousOn Γ (Icc (n : ℝ) (n + 1)) := by
    intro n
    have hc : ContinuousOn (fun s : ℝ => p' n (s - n)) (Icc (n : ℝ) (n + 1)) :=
      ((hp'c n).comp (continuous_id.sub continuous_const)).continuousOn
    refine hc.congr fun s hs => ?_
    rcases eq_or_lt_of_le hs.2 with h | h
    · have hfl : ⌊s⌋₊ = n + 1 := by
        rw [h]
        exact_mod_cast Nat.floor_natCast (R := ℝ) (n + 1)
      simp only [Γ, hfl]
      rw [h]
      push_cast
      rw [show (n : ℝ) + 1 - (n + 1) = 0 by ring, show (n : ℝ) + 1 - n = 1 by ring, hp'0, hp'1,
        hlink]
    · have hfl : ⌊s⌋₊ = n := (Nat.floor_eq_iff (le_trans (Nat.cast_nonneg n) hs.1)).mpr ⟨hs.1, h⟩
      simp only [Γ, hfl]
  have hIic : ∀ N : ℕ, ContinuousOn Γ (Iic (N : ℝ)) := by
    intro N
    induction N with
    | zero =>
      have hc : ContinuousOn Γ (Iic (0 : ℝ)) :=
        (continuousOn_const (c := p 0 0)).congr fun s hs => by
          have hs' : s ≤ 0 := hs
          simp only [Γ, Nat.floor_of_nonpos hs', Nat.cast_zero, sub_zero, p']
          rw [projIcc_of_le_left _ hs']
          rfl
      simpa using hc
    | succ N ih =>
      have heq : Iic ((N + 1 : ℕ) : ℝ) = Iic (N : ℝ) ∪ Icc (N : ℝ) (N + 1) := by
        push_cast
        exact (Iic_union_Icc_eq_Iic (by linarith)).symm
      rw [heq]
      exact ih.union_of_isClosed (hstep N) isClosed_Iic isClosed_Icc
  have hΓ : Continuous Γ := by
    rw [continuous_iff_continuousAt]
    intro s
    obtain ⟨N, hN⟩ := exists_nat_gt s
    exact (hIic N).continuousAt (Iic_mem_nhds hN)
  have hΓclose : ∀ s, dist (Γ s) L ≤ r ⌊s⌋₊ := fun s => hclose _ _
  let γ : unitInterval → ℂ := fun t => if (t : ℝ) < 1 then Γ ((t : ℝ) / (1 - t)) else L
  have hγlt : ∀ t : unitInterval, (t : ℝ) < 1 → γ t = Γ ((t : ℝ) / (1 - t)) := fun t ht => by
    simp only [γ, ht, ite_true]
  have hγ1 : γ 1 = L := by
    simp [γ]
  refine ⟨γ, ?_, ?_, hγ1, ?_⟩
  · rw [continuous_iff_continuousAt]
    intro t
    by_cases ht : (t : ℝ) < 1
    · have hev : ∀ᶠ u : unitInterval in 𝓝 t, γ u = Γ ((u : ℝ) / (1 - u)) := by
        have : IsOpen {u : unitInterval | (u : ℝ) < 1} := isOpen_lt continuous_subtype_val continuous_const
        filter_upwards [this.mem_nhds ht] with u hu using hγlt u hu
      refine ContinuousAt.congr ?_ (Filter.EventuallyEq.symm hev)
      have h1 : ContinuousAt (fun u : unitInterval => (u : ℝ) / (1 - u)) t :=
        continuous_subtype_val.continuousAt.div (continuous_const.sub
            continuous_subtype_val).continuousAt
          (by linarith)
      exact hΓ.continuousAt.comp h1
    · have ht1 : t = 1 := Subtype.ext (le_antisymm t.2.2 (not_lt.mp ht))
      subst ht1
      rw [Metric.continuousAt_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp hr).2 ε hε)
      have hNpos : (0 : ℝ) < N + 1 := by positivity
      refine ⟨1 / (N + 1), by positivity, fun u hu => ?_⟩
      rw [hγ1]
      by_cases hu1 : (u : ℝ) < 1
      · rw [hγlt u hu1]
        have hd : 1 - (u : ℝ) < 1 / (N + 1) := by
          have h2 : dist (u : ℝ) 1 < 1 / (N + 1) := hu
          rw [Real.dist_eq, abs_lt] at h2
          linarith [h2.1]
        have hpos : 0 < 1 - (u : ℝ) := by linarith
        have hs : (N : ℝ) ≤ (u : ℝ) / (1 - u) := by
          rw [le_div_iff₀ hpos]
          rw [lt_div_iff₀ hNpos] at hd
          nlinarith
        have hfl : N ≤ ⌊(u : ℝ) / (1 - u)⌋₊ := Nat.le_floor hs
        exact lt_of_le_of_lt (hΓclose _) (hN _ hfl)
      · have hu' : u = 1 := Subtype.ext (le_antisymm u.2.2 (not_lt.mp hu1))
        rw [hu', hγ1, dist_self]
        exact hε
  · rw [hγlt 0 (by simp)]
    simp only [Γ, Icc.coe_zero, zero_div, Nat.floor_zero, Nat.cast_zero, sub_zero, hp'0]
  · intro t ht
    have ht1 : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 fun h => ht (Subtype.ext h)
    exact ⟨_, _, hγlt t ht1⟩
theorem subset_closure_component {F : Set ℂ} (φ : Circle ≃ₜ F) {x : ℂ} (hx : x ∉ F) :
    F ⊆ closure (connectedComponentIn Fᶜ x) := by
  obtain ⟨A, B, ⟨-, hcomp, hAf, hBf⟩, -, -⟩ := jordan_complex φ
  rw [← compl_eq_univ_sdiff] at hcomp
  have hx' : connectedComponentIn Fᶜ x ∈ componentsIn Fᶜ := mem_image_of_mem _ hx
  rw [hcomp] at hx'
  rcases hx' with h | h
  · rw [h]
    exact hAf.symm.subset.trans frontier_subset_closure
  · rw [mem_singleton_iff.mp h]
    exact hBf.symm.subset.trans frontier_subset_closure
theorem exists_path_to_boundary {F : Set ℂ} (φ : Circle ≃ₜ F) {x p : ℂ} (hx : x ∉ F) (hp : p ∈ F) :
    ∃ γ : unitInterval → ℂ, Continuous γ ∧ γ 0 = x ∧ γ 1 = p ∧
      ∀ t, t ≠ 1 → γ t ∈ connectedComponentIn Fᶜ x := by
  classical
  set U := connectedComponentIn Fᶜ x with hU
  have hFc := (isCompact_of_oArc φ).isClosed
  have hε : ∀ n : ℕ, (0 : ℝ) < (1 / 2) ^ n := fun n => by positivity
  choose δ hδ hconn using fun n => exists_small_connector φ (hε n)
  let η : ℕ → ℝ := fun n => min (δ n / 2) ((1 / 2) ^ n)
  have hη : ∀ n, 0 < η n := fun n => lt_min (half_pos (hδ n)) (hε n)
  let e : ℕ → ℝ := fun n => Nat.casesOn n (η 0) fun k => min (η k) (η (k + 1))
  have he : ∀ n, 0 < e n := by
    intro n
    cases n with
    | zero => exact hη 0
    | succ k => exact lt_min (hη k) (hη (k + 1))
  have heη : ∀ n, e n ≤ η n := by
    intro n
    cases n with
    | zero => exact le_rfl
    | succ k => exact min_le_right _ _
  have heη' : ∀ n, e (n + 1) ≤ η n := fun n => min_le_left _ _
  have hclosure := subset_closure_component φ hx hp
  choose y hyU hyd using fun n => Metric.mem_closure_iff.mp hclosure (e n) (he n)
  have hUeq : ∀ n, connectedComponentIn Fᶜ (y n) = U := fun n =>
      (connectedComponentIn_eq (hyU n)).symm
  have hyF : ∀ n, y n ∉ F := fun n => connectedComponentIn_subset _ _ (hyU n)
  have hdist : ∀ n, dist (y n) (y (n + 1)) < δ n := by
    intro n
    have h1 := hyd n
    have h2 := hyd (n + 1)
    have h3 := dist_triangle_right (y n) (y (n + 1)) p
    have h4 : η n ≤ δ n / 2 := min_le_left _ _
    rw [dist_comm p] at h1 h2
    linarith [heη n, heη' n]
  have hstep : ∀ n, ∃ q : Path (y n) (y (n + 1)), (∀ t, q t ∈ U) ∧ ∀ t, dist (q t) p ≤
      2 * (1 / 2) ^ n := by
    intro n
    obtain ⟨C, hC, hCF, h1, h2, h3⟩ := hconn n (y n) (y (n + 1)) (hyF n) (hyF (n + 1))
      (by rw [hUeq]; exact hyU (n + 1)) (hdist n)
    obtain ⟨q, hq⟩ := hC.joinedIn _ h1 _ h2
    refine ⟨q, fun t => ?_, fun t => ?_⟩
    · rw [← hUeq n]
      exact hC.isConnected.isPreconnected.subset_connectedComponentIn h1 hCF (hq t)
    · have h4 : dist (q t) (y n) < (1 / 2) ^ n := h3 (hq t)
      have h5 := hyd n
      have h6 : η n ≤ (1 / 2) ^ n := min_le_right _ _
      have h7 := dist_triangle (q t) (y n) p
      rw [dist_comm p] at h5
      linarith [heη n]
  choose q hqU hqd using hstep
  have hxy : y 0 ∈ U := hyU 0
  have hUopen : IsOpen U := isOpen_component hFc x
  have hUpath : IsPathConnected U :=
    hUopen.isConnected_iff_isPathConnected.mp (isConnected_connectedComponentIn_iff.mpr hx)
  obtain ⟨q₀, hq₀⟩ := hUpath.joinedIn x (mem_connectedComponentIn hx) _ hxy
  obtain ⟨B, hB⟩ := (isCompact_range q₀.continuous).isBounded.subset_closedBall p
  let P : ℕ → unitInterval → ℂ := fun n => Nat.casesOn n q₀ fun k => q k
  let r : ℕ → ℝ := fun n => Nat.casesOn n B fun k => 2 * (1 / 2) ^ k
  have hr : Filter.Tendsto r Filter.atTop (𝓝 0) := by
    refine (Filter.tendsto_add_atTop_iff_nat 1).mp ?_
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num)).const_mul (2 : ℝ)
    rw [mul_zero] at h
    exact h
  have hPc : ∀ n, Continuous (P n) := by
    intro n
    cases n with
    | zero => exact q₀.continuous
    | succ k => exact (q k).continuous
  have hlink : ∀ n, P n 1 = P (n + 1) 0 := by
    intro n
    cases n with
    | zero => exact q₀.target.trans (q 0).source.symm
    | succ k => exact (q k).target.trans (q (k + 1)).source.symm
  have hclose : ∀ n t, dist (P n t) p ≤ r n := by
    intro n t
    cases n with
    | zero => exact mem_closedBall.mp (hB ⟨t, rfl⟩)
    | succ k => exact hqd k t
  obtain ⟨γ, hγc, hγ0, hγ1, hγU⟩ := exists_path_of_tendsto hPc hlink hr hclose
  refine ⟨γ, hγc, hγ0.trans q₀.source, hγ1, fun t ht => ?_⟩
  obtain ⟨n, s, hs⟩ := hγU t ht
  rw [hs]
  cases n with
  | zero => exact hq₀ s
  | succ k => exact hqU k s
theorem exists_crossCut {F : Set ℂ} (φ : Circle ≃ₜ F) {x p q : ℂ} (hx : x ∉ F) (hp : p ∈ F)
    (hq : q ∈ F) (hpq : p ≠ q) :
    ∃ e : unitInterval → ℂ, Continuous e ∧ Function.Injective e ∧ e 0 = p ∧ e 1 = q ∧
      ∀ t, t ≠ 0 → t ≠ 1 → e t ∈ connectedComponentIn Fᶜ x := by
  obtain ⟨γ₁, hc₁, h1₀, h1₁, h1U⟩ := exists_path_to_boundary φ hx hp
  obtain ⟨γ₂, hc₂, h2₀, h2₁, h2U⟩ := exists_path_to_boundary φ hx hq
  let P₁ : Path x p := ⟨⟨γ₁, hc₁⟩, h1₀, h1₁⟩
  let P₂ : Path x q := ⟨⟨γ₂, hc₂⟩, h2₀, h2₁⟩
  let P : Path p q := P₁.symm.trans P₂
  obtain ⟨e, hec, hei, he0, he1, her⟩ := exists_arc_of_path P.continuous
    (by rw [P.source, P.target]; exact hpq)
  rw [P.source] at he0
  rw [P.target] at he1
  refine ⟨e, hec, hei, he0, he1, fun t ht0 ht1 => ?_⟩
  have htmem : e t ∈ range P := her ⟨t, rfl⟩
  have hrange : range P = range P₁.symm ∪ range P₂ := Path.trans_range _ _
  have hne0 : e t ≠ p := fun h => ht0 (hei (h.trans he0.symm))
  have hne1 : e t ≠ q := fun h => ht1 (hei (h.trans he1.symm))
  rw [hrange] at htmem
  rcases htmem with ⟨s, hs⟩ | ⟨s, hs⟩
  · have hs' : γ₁ (unitInterval.symm s) = e t := hs
    by_cases h : unitInterval.symm s = 1
    · rw [h, h1₁] at hs'
      exact absurd hs'.symm hne0
    · rw [← hs']
      exact h1U _ h
  · have hs' : γ₂ s = e t := hs
    by_cases h : s = 1
    · rw [h, h2₁] at hs'
      exact absurd hs'.symm hne1
    · rw [← hs']
      exact h2U _ h
end
section
open Set Topology Metric
section
def inner (F : Set ℂ) : Set ℂ := {z | z ∉ F ∧ Bornology.IsBounded (connectedComponentIn Fᶜ z)}
def outer (F : Set ℂ) : Set ℂ := {z | z ∉ F ∧ ¬ Bornology.IsBounded (connectedComponentIn Fᶜ z)}
structure IsJordanParts (F : Set ℂ) : Prop where
  isOpen_inner : IsOpen (inner F)
  isOpen_outer : IsOpen (outer F)
  isConnected_inner : IsConnected (inner F)
  isConnected_outer : IsConnected (outer F)
  isBounded_inner : Bornology.IsBounded (inner F)
  not_isBounded_outer : ¬ Bornology.IsBounded (outer F)
  disjoint : Disjoint (inner F) (outer F)
  union_eq : inner F ∪ outer F = Fᶜ
  frontier_inner : frontier (inner F) = F
  frontier_outer : frontier (outer F) = F
  isCompact : IsCompact F
theorem isJordanParts {F : Set ℂ} (φ : Circle ≃ₜ F) : IsJordanParts F := by
  obtain ⟨A, B, ⟨hne, hcomp, hAf, hBf⟩, hAb, hBb⟩ := jordan_complex φ
  rw [← compl_eq_univ_sdiff] at hcomp
  have hFc := isCompact_of_oArc φ
  have hAmem : A ∈ componentsIn Fᶜ := by rw [hcomp]; simp
  have hBmem : B ∈ componentsIn Fᶜ := by rw [hcomp]; simp
  obtain ⟨a, ha, rfl⟩ := hAmem
  obtain ⟨b, hb, rfl⟩ := hBmem
  have hsplit : ∀ z, z ∉ F → connectedComponentIn Fᶜ z = connectedComponentIn Fᶜ a ∨
      connectedComponentIn Fᶜ z = connectedComponentIn Fᶜ b := by
    intro z hz
    have : connectedComponentIn Fᶜ z ∈ componentsIn Fᶜ := mem_image_of_mem _ hz
    rw [hcomp] at this
    exact this
  have hinner : inner F = connectedComponentIn Fᶜ a := by
    ext z
    constructor
    · rintro ⟨hz, hzb⟩
      rcases hsplit z hz with h | h
      · exact h ▸ mem_connectedComponentIn hz
      · exact absurd (h ▸ hzb) hBb
    · intro hz
      have hzF : z ∉ F := connectedComponentIn_subset _ _ hz
      exact ⟨hzF, by rw [← connectedComponentIn_eq hz]; exact hAb⟩
  have houter : outer F = connectedComponentIn Fᶜ b := by
    ext z
    constructor
    · rintro ⟨hz, hzb⟩
      rcases hsplit z hz with h | h
      · exact absurd (h ▸ hAb) hzb
      · exact h ▸ mem_connectedComponentIn hz
    · intro hz
      have hzF : z ∉ F := connectedComponentIn_subset _ _ hz
      exact ⟨hzF, by rw [← connectedComponentIn_eq hz]; exact hBb⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hFc⟩
  · rw [hinner]; exact isOpen_component hFc.isClosed a
  · rw [houter]; exact isOpen_component hFc.isClosed b
  · rw [hinner]; exact isConnected_connectedComponentIn_iff.mpr ha
  · rw [houter]; exact isConnected_connectedComponentIn_iff.mpr hb
  · rw [hinner]; exact hAb
  · rw [houter]; exact hBb
  · exact Set.disjoint_left.mpr fun z h1 h2 => h2.2 h1.2
  · ext z
    constructor
    · rintro (h | h) <;> exact h.1
    · intro hz
      by_cases hb' : Bornology.IsBounded (connectedComponentIn Fᶜ z)
      · exact Or.inl ⟨hz, hb'⟩
      · exact Or.inr ⟨hz, hb'⟩
  · rw [hinner]; exact hAf
  · rw [houter]; exact hBf
namespace IsJordanParts
variable {F : Set ℂ}
theorem outer_subset_compl (_h : IsJordanParts F) : outer F ⊆ Fᶜ := fun _ hz => hz.1
theorem closure_inner (h : IsJordanParts F) : closure (inner F) = inner F ∪ F := by
  rw [closure_eq_self_union_frontier, h.frontier_inner]
theorem closure_outer (h : IsJordanParts F) : closure (outer F) = outer F ∪ F := by
  rw [closure_eq_self_union_frontier, h.frontier_outer]
theorem isCompact_closure_inner (h : IsJordanParts F) : IsCompact (inner F ∪ F) :=
  h.closure_inner ▸ h.isBounded_inner.isCompact_closure
theorem subset_outer (h : IsJordanParts F) {C : Set ℂ} (hC : IsPreconnected C) (hF : Disjoint C F)
    (hne : (C ∩ outer F).Nonempty) : C ⊆ outer F := by
  have hsub : C ⊆ inner F ∪ outer F := by
    rw [h.union_eq]
    exact fun z hz hzF => Set.disjoint_left.mp hF hz hzF
  have := hC.subset_right_of_subset_union h.isOpen_inner h.isOpen_outer h.disjoint hsub hne
  exact this
theorem subset_inner (h : IsJordanParts F) {C : Set ℂ} (hC : IsPreconnected C) (hF : Disjoint C F)
    (hne : (C ∩ inner F).Nonempty) : C ⊆ inner F := by
  have hsub : C ⊆ inner F ∪ outer F := by
    rw [h.union_eq]
    exact fun z hz hzF => Set.disjoint_left.mp hF hz hzF
  exact hC.subset_left_of_subset_union h.isOpen_inner h.isOpen_outer h.disjoint hsub hne
theorem mem_outer_of_mem_closure (h : IsJordanParts F) {z : ℂ} (hz : z ∈ closure (outer F))
    (hzF : z ∉ F) : z ∈ outer F := by
  rw [h.closure_outer] at hz
  exact hz.resolve_right hzF
end IsJordanParts
structure IsTheta (F F₁ F₂ A₁ A₂ c : Set ℂ) (p q : ℂ) : Prop where
  parts : IsJordanParts F
  parts₁ : IsJordanParts F₁
  parts₂ : IsJordanParts F₂
  eq : F = A₁ ∪ A₂
  eq₁ : F₁ = A₁ ∪ c
  eq₂ : F₂ = A₂ ∪ c
  meet : A₁ ∩ A₂ ⊆ {p, q}
  ends : p ∈ c ∧ q ∈ c
  inside : c \ {p, q} ⊆ inner F
  ends₁ : p ∈ F ∧ q ∈ F
  conn : IsPreconnected c
  ne₁ : (A₁ \ {p, q}).Nonempty
  ne₂ : (A₂ \ {p, q}).Nonempty
namespace IsTheta
variable {F F₁ F₂ A₁ A₂ c : Set ℂ} {p q : ℂ}
theorem symm (h : IsTheta F F₁ F₂ A₁ A₂ c p q) : IsTheta F F₂ F₁ A₂ A₁ c p q where
  parts := h.parts
  parts₁ := h.parts₂
  parts₂ := h.parts₁
  eq := by rw [h.eq, union_comm]
  eq₁ := h.eq₂
  eq₂ := h.eq₁
  meet := by rw [inter_comm]; exact h.meet
  ends := h.ends
  inside := h.inside
  ends₁ := h.ends₁
  conn := h.conn
  ne₁ := h.ne₂
  ne₂ := h.ne₁
theorem c_disjoint_outer (h : IsTheta F F₁ F₂ A₁ A₂ c p q) : Disjoint c (outer F) := by
  refine Set.disjoint_left.mpr fun z hz hzo => ?_
  by_cases hpq : z ∈ ({p, q} : Set ℂ)
  · rcases hpq with rfl | hpq
    · exact hzo.1 h.ends₁.1
    · rw [mem_singleton_iff.mp hpq] at hzo
      exact hzo.1 h.ends₁.2
  · exact Set.disjoint_left.mp h.parts.disjoint (h.inside ⟨hz, hpq⟩) hzo
theorem outer_subset₁ (h : IsTheta F F₁ F₂ A₁ A₂ c p q) : outer F ⊆ outer F₁ := by
  have hdisj : Disjoint (outer F) F₁ := by
    rw [h.eq₁, Set.disjoint_union_right]
    refine ⟨Set.disjoint_left.mpr fun z hz hzA => hz.1 ?_, h.c_disjoint_outer.symm⟩
    rw [h.eq]
    exact Or.inl hzA
  have hsub : outer F ⊆ inner F₁ ∪ outer F₁ := by
    rw [h.parts₁.union_eq]
    exact fun z hz hzF => Set.disjoint_left.mp hdisj hz hzF
  by_contra hcon
  have hin : outer F ⊆ inner F₁ := by
    refine h.parts.isConnected_outer.isPreconnected.subset_left_of_subset_union
      h.parts₁.isOpen_inner h.parts₁.isOpen_outer h.parts₁.disjoint hsub ?_
    obtain ⟨z, hz, hzn⟩ := not_subset.mp hcon
    exact ⟨z, hz, (hsub hz).resolve_right hzn⟩
  exact h.parts.not_isBounded_outer (h.parts₁.isBounded_inner.subset hin)
theorem open_arc_subset_outer (h : IsTheta F F₁ F₂ A₁ A₂ c p q) : A₂ \ {p, q} ⊆ outer F₁ := by
  rintro z ⟨hzA, hz⟩
  have hzF : z ∈ F := by rw [h.eq]; exact Or.inr hzA
  have hcl : z ∈ closure (outer F) := h.parts.frontier_outer.symm ▸ hzF |> frontier_subset_closure
  refine h.parts₁.mem_outer_of_mem_closure (closure_mono h.outer_subset₁ hcl) ?_
  rw [h.eq₁]
  rintro (h1 | h1)
  · exact hz (h.meet ⟨h1, hzA⟩)
  · exact (Set.disjoint_left.mp h.parts.disjoint (h.inside ⟨h1, hz⟩)) (by
      exact absurd hzF ((h.inside ⟨h1, hz⟩).1))
theorem inner_disjoint_F (h : IsTheta F F₁ F₂ A₁ A₂ c p q) : Disjoint (inner F₁) F := by
  refine Set.disjoint_left.mpr fun z hz hzF => ?_
  rw [h.eq] at hzF
  have hzF₁ : z ∉ F₁ := hz.1
  rcases hzF with hzA | hzA
  · exact hzF₁ (h.eq₁ ▸ Or.inl hzA)
  · by_cases hpq : z ∈ ({p, q} : Set ℂ)
    · rcases hpq with rfl | hpq
      · exact hzF₁ (h.eq₁ ▸ Or.inr h.ends.1)
      · rw [mem_singleton_iff.mp hpq] at hzF₁
        exact hzF₁ (h.eq₁ ▸ Or.inr h.ends.2)
    · exact Set.disjoint_left.mp h.parts₁.disjoint hz (h.open_arc_subset_outer ⟨hzA, hpq⟩)
theorem inner_subset₁ (h : IsTheta F F₁ F₂ A₁ A₂ c p q) : inner F₁ ⊆ inner F := by
  intro z hz
  have hzF : z ∉ F := fun hzF => Set.disjoint_left.mp h.inner_disjoint_F hz hzF
  have hzU : z ∈ inner F ∪ outer F := by rw [h.parts.union_eq]; exact hzF
  refine hzU.resolve_right fun hzo => ?_
  exact Set.disjoint_left.mp h.parts₁.disjoint hz (h.outer_subset₁ hzo)
theorem disjoint_inner (h : IsTheta F F₁ F₂ A₁ A₂ c p q) : Disjoint (inner F₁) (inner F₂) := by
  have hsub : inner F₁ ⊆ outer F₂ := by
    obtain ⟨a, ha⟩ := h.ne₁
    have haA : a ∈ A₁ := ha.1
    have hao : a ∈ outer F₂ := h.symm.open_arc_subset_outer ha
    have hfr : a ∈ frontier (inner F₁) := by
      rw [h.parts₁.frontier_inner, h.eq₁]
      exact Or.inl haA
    have hcl : a ∈ closure (inner F₁) := frontier_subset_closure hfr
    obtain ⟨z, hz1, hz2⟩ := mem_closure_iff.mp hcl _ h.parts₂.isOpen_outer hao
    refine h.parts₂.subset_outer h.parts₁.isConnected_inner.isPreconnected ?_ ⟨z, hz2, hz1⟩
    refine Set.disjoint_left.mpr fun w hw hwF => ?_
    rw [h.eq₂] at hwF
    rcases hwF with hwA | hwc
    · exact Set.disjoint_left.mp h.inner_disjoint_F hw (h.eq ▸ Or.inr hwA)
    · exact hw.1 (h.eq₁ ▸ Or.inr hwc)
  exact Set.disjoint_left.mpr fun z h1 h2 =>
    Set.disjoint_left.mp h.parts₂.disjoint h2 (hsub h1)
theorem inter_eq (h : IsTheta F F₁ F₂ A₁ A₂ c p q) : F₁ ∩ F₂ = c := by
  ext z
  constructor
  · rintro ⟨h1, h2⟩
    rw [h.eq₁] at h1
    rw [h.eq₂] at h2
    rcases h1 with h1 | h1
    · rcases h2 with h2 | h2
      · rcases h.meet ⟨h1, h2⟩ with rfl | h3
        · exact h.ends.1
        · rw [mem_singleton_iff.mp h3]
          exact h.ends.2
      · exact h2
    · exact h1
  · intro hz
    exact ⟨h.eq₁ ▸ Or.inr hz, h.eq₂ ▸ Or.inr hz⟩
theorem inner_sdiff (h : IsTheta F F₁ F₂ A₁ A₂ c p q) : inner F \ c = inner F₁ ∪ inner F₂ := by
  ext z
  constructor
  · rintro ⟨hz, hzc⟩
    have hzF : z ∉ F := hz.1
    have hz1 : z ∉ F₁ := by
      rw [h.eq₁]
      rintro (h1 | h1)
      · exact hzF (h.eq ▸ Or.inl h1)
      · exact hzc h1
    have hz2 : z ∉ F₂ := by
      rw [h.eq₂]
      rintro (h1 | h1)
      · exact hzF (h.eq ▸ Or.inr h1)
      · exact hzc h1
    by_contra hcon
    rw [mem_union, not_or] at hcon
    have hzo1 : z ∈ outer F₁ :=
      (show z ∈ inner F₁ ∪ outer F₁ by rw [h.parts₁.union_eq]; exact hz1).resolve_left hcon.1
    have hzo2 : z ∈ outer F₂ :=
      (show z ∈ inner F₂ ∪ outer F₂ by rw [h.parts₂.union_eq]; exact hz2).resolve_left hcon.2
    obtain ⟨w, hw⟩ := h.parts.isConnected_outer.nonempty
    have hw1 := h.outer_subset₁ hw
    have hw2 := h.symm.outer_subset₁ hw
    have hcomp : ∀ {G : Set ℂ}, IsJordanParts G → z ∈ outer G → w ∈ outer G →
        w ∈ connectedComponentIn Gᶜ z := fun hG hz' hw' =>
      hG.isConnected_outer.isPreconnected.subset_connectedComponentIn hz' hG.outer_subset_compl hw'
    have hK : IsPreconnected (F₁ ∩ F₂) := by rw [h.inter_eq]; exact h.conn
    have hunion : F ⊆ F₁ ∪ F₂ := by
      rw [h.eq, h.eq₁, h.eq₂]
      exact union_subset_union subset_union_left subset_union_left
    have hmain := janiszewski h.parts₁.isCompact h.parts₂.isCompact hK
      (fun hh => hh.elim hz1 hz2) (fun hh => hh.elim hw1.1 hw2.1)
      (hcomp h.parts₁ hzo1 hw1) (hcomp h.parts₂ hzo2 hw2)
    have hC : IsPreconnected (connectedComponentIn (F₁ ∪ F₂)ᶜ z) :=
      isPreconnected_connectedComponentIn
    have hdisj : Disjoint (connectedComponentIn (F₁ ∪ F₂)ᶜ z) F :=
      Set.disjoint_left.mpr fun y hy hyF => connectedComponentIn_subset _ _ hy (hunion hyF)
    have hout := h.parts.subset_outer hC hdisj ⟨w, hmain, hw⟩
    exact Set.disjoint_left.mp h.parts.disjoint hz
      (hout (mem_connectedComponentIn fun hh => hh.elim hz1 hz2))
  · rintro (hz | hz)
    · exact ⟨h.inner_subset₁ hz, fun hc => hz.1 (h.eq₁ ▸ Or.inr hc)⟩
    · exact ⟨h.symm.inner_subset₁ hz, fun hc => hz.1 (h.eq₂ ▸ Or.inr hc)⟩
end IsTheta
def IsArcMap {X : Type*} [TopologicalSpace X] (e : unitInterval → X) : Prop :=
  Continuous e ∧ Function.Injective e
theorem oArc_of_two_arcs {X : Type*} [TopologicalSpace X] [T2Space X] {a b : unitInterval → X}
    (ha : IsArcMap a) (hb : IsArcMap b) (h0 : a 0 = b 0) (h1 : a 1 = b 1)
    (h01 : ∀ s t, a s = b t → (s = 0 ∧ t = 0) ∨ (s = 1 ∧ t = 1)) :
    Nonempty (Circle ≃ₜ (range a ∪ range b : Set X)) := by
  classical
  have hbd : ∀ w : Circle, |(w : ℂ).re| ≤ 1 := fun w => by
    have := Complex.abs_re_le_norm (w : ℂ)
    rwa [Circle.norm_coe] at this
  let τ : Circle → unitInterval := fun w => ⟨(1 - (w : ℂ).re) / 2, by
    have := abs_le.mp (hbd w)
    constructor <;> linarith [this.1, this.2]⟩
  have hτ : Continuous τ := by
    refine Continuous.subtype_mk ?_ _
    have : Continuous fun w : Circle => (w : ℂ) := continuous_subtype_val
    exact ((continuous_const.sub (Complex.continuous_re.comp this)).div_const 2)
  let g : Circle → X := fun w => if 0 ≤ (w : ℂ).im then a (τ w) else b (τ w)
  have him : Continuous fun w : Circle => (w : ℂ).im :=
    Complex.continuous_im.comp continuous_subtype_val
  have hsq : ∀ w : Circle, (w : ℂ).re * (w : ℂ).re + (w : ℂ).im * (w : ℂ).im = 1 := fun w => by
    have h := Complex.sq_norm (w : ℂ)
    rw [Circle.norm_coe, Complex.normSq_apply] at h
    linarith
  have hτ0 : ∀ w : Circle, (w : ℂ).im = 0 → τ w = 0 ∨ τ w = 1 := by
    intro w hw
    have h := hsq w
    rw [hw] at h
    have hfac : ((w : ℂ).re - 1) * ((w : ℂ).re + 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h1 | h1
    · left
      refine Subtype.ext ?_
      change (1 - (w : ℂ).re) / 2 = 0
      rw [sub_eq_zero.mp h1]
      norm_num
    · right
      refine Subtype.ext ?_
      change (1 - (w : ℂ).re) / 2 = 1
      rw [eq_neg_of_add_eq_zero_left h1]
      norm_num
  have hg : Continuous g := by
    refine Continuous.if_le (ha.1.comp hτ) (hb.1.comp hτ) continuous_const him ?_
    intro w hw
    rcases hτ0 w hw.symm with h | h
    · simp only [h, h0]
    · simp only [h, h1]
  have hre : ∀ {w w' : Circle}, τ w = τ w' → (w : ℂ).re = (w' : ℂ).re := fun {w w'} h => by
    have : (1 - (w : ℂ).re) / 2 = (1 - (w' : ℂ).re) / 2 := congrArg Subtype.val h
    linarith
  have hsame : ∀ {w w' : Circle}, τ w = τ w' → 0 ≤ (w : ℂ).im → 0 ≤ (w' : ℂ).im → w = w' := by
    intro w w' h h1 h2
    have h3 := hre h
    have h4 := hsq w
    have h5 := hsq w'
    rw [h3] at h4
    have h6 : (w : ℂ).im = (w' : ℂ).im := by nlinarith [mul_self_nonneg ((w : ℂ).im - (w' : ℂ).im)]
    exact Circle.ext (Complex.ext h3 h6)
  have hsameneg : ∀ {w w' : Circle}, τ w = τ w' → (w : ℂ).im < 0 → (w' : ℂ).im < 0 → w = w' := by
    intro w w' h h1 h2
    have h3 := hre h
    have h4 := hsq w
    have h5 := hsq w'
    rw [h3] at h4
    have h6 : (w : ℂ).im = (w' : ℂ).im := by nlinarith [mul_self_nonneg ((w : ℂ).im - (w' : ℂ).im)]
    exact Circle.ext (Complex.ext h3 h6)
  have him0 : ∀ {w : Circle}, τ w = 0 ∨ τ w = 1 → (w : ℂ).im = 0 := by
    intro w h
    have h4 := hsq w
    have hre1 : (w : ℂ).re = 1 ∨ (w : ℂ).re = -1 := by
      rcases h with h | h
      · left
        have : (1 - (w : ℂ).re) / 2 = 0 := congrArg Subtype.val h
        linarith
      · right
        have : (1 - (w : ℂ).re) / 2 = 1 := congrArg Subtype.val h
        linarith
    rcases hre1 with h1 | h1 <;> rw [h1] at h4 <;> nlinarith [mul_self_nonneg (w : ℂ).im]
  have hmixed : ∀ {w w' : Circle}, 0 ≤ (w : ℂ).im → (w' : ℂ).im < 0 → a (τ w) = b (τ w') → False :=
      by
    intro w w' h1 h2 h
    rcases h01 _ _ h with ⟨_, h3⟩ | ⟨_, h3⟩
    · exact absurd (him0 (Or.inl h3)) h2.ne
    · exact absurd (him0 (Or.inr h3)) h2.ne
  have hgi : Function.Injective g := by
    intro w w' h
    simp only [g] at h
    by_cases h1 : 0 ≤ (w : ℂ).im <;> by_cases h2 : 0 ≤ (w' : ℂ).im
    · simp only [h1, h2, ite_true] at h
      exact hsame (ha.2 h) h1 h2
    · simp only [h1, h2, ite_true, ite_false] at h
      exact (hmixed h1 (not_le.mp h2) h).elim
    · simp only [h1, h2, ite_true, ite_false] at h
      exact (hmixed h2 (not_le.mp h1) h.symm).elim
    · simp only [h1, h2, ite_false] at h
      exact hsameneg (hb.2 h) (not_le.mp h1) (not_le.mp h2)
  have hrange : range g = range a ∪ range b := by
    ext z
    constructor
    · rintro ⟨w, rfl⟩
      by_cases h1 : 0 ≤ (w : ℂ).im
      · left
        simp only [g, h1, ite_true]
        exact ⟨_, rfl⟩
      · right
        simp only [g, h1, ite_false]
        exact ⟨_, rfl⟩
    · have hpt : ∀ t : unitInterval, ∃ w : Circle, τ w = t ∧ 0 ≤ (w : ℂ).im ∧
          ∃ w' : Circle, τ w' = t ∧ (w' : ℂ).im ≤ 0 := by
        intro t
        have ht0 := t.2.1
        have ht1 := t.2.2
        set x : ℝ := 1 - 2 * t with hx
        have hx2 : 0 ≤ 1 - x * x := by rw [hx]; nlinarith
        set y := Real.sqrt (1 - x * x) with hy
        have hy2 : y * y = 1 - x * x := Real.mul_self_sqrt hx2
        have hnorm : ∀ s : ℝ, s * s = y * y → ‖(⟨x, s⟩ : ℂ)‖ = 1 := by
          intro s hs
          have h := Complex.sq_norm (⟨x, s⟩ : ℂ)
          rw [Complex.normSq_mk, hs, hy2] at h
          have h3 : ‖(⟨x, s⟩ : ℂ)‖ ^ 2 = 1 ^ 2 := by rw [h]; ring
          exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp h3
        have hτt : ∀ (s : ℝ) (hs : ‖(⟨x, s⟩ : ℂ)‖ = 1),
            τ ⟨⟨x, s⟩, mem_sphere_zero_iff_norm.mpr hs⟩ = t := by
          intro s hs
          refine Subtype.ext ?_
          change (1 - x) / 2 = t
          rw [hx]
          ring
        refine ⟨⟨⟨x, y⟩, mem_sphere_zero_iff_norm.mpr (hnorm y rfl)⟩, hτt y (hnorm y rfl),
          Real.sqrt_nonneg _, ⟨⟨x, -y⟩, mem_sphere_zero_iff_norm.mpr (hnorm (-y) (by ring))⟩,
          hτt (-y) (hnorm (-y) (by ring)), ?_⟩
        change -y ≤ 0
        linarith [Real.sqrt_nonneg (1 - x * x)]
      rintro (⟨t, rfl⟩ | ⟨t, rfl⟩)
      · obtain ⟨w, hw, h1, -⟩ := hpt t
        exact ⟨w, by simp only [g, h1, ite_true, hw]⟩
      · obtain ⟨-, -, -, w, hw, hle⟩ := hpt t
        rcases eq_or_lt_of_le hle with h2 | h2
        · refine ⟨w, ?_⟩
          simp only [g, h2, le_refl, ite_true, hw]
          rcases hτ0 w h2 with h3 | h3
          · rw [← hw, h3, h0]
          · rw [← hw, h3, h1]
        · exact ⟨w, by simp only [g, not_le.mpr h2, ite_false, hw]⟩
  have hemb := (hg.isClosedEmbedding hgi).isEmbedding
  exact ⟨hemb.toHomeomorph.trans (Homeomorph.setCongr hrange)⟩
theorem exists_two_arcs {F : Set ℂ} (φ : Circle ≃ₜ F) {p q : ℂ} (hp : p ∈ F) (hq : q ∈ F)
    (hpq : p ≠ q) : ∃ a b : unitInterval → ℂ, IsArcMap a ∧ IsArcMap b ∧ a 0 = p ∧ a 1 = q ∧ b 0 = p ∧ b 1 = q ∧
      range a ∪ range b = F ∧ (∀ s t, a s = b t → (s = 0 ∧ t = 0) ∨ (s = 1 ∧ t = 1)) := by
  have hpi := Real.pi_pos
  let t : Circle := φ.symm ⟨p, hp⟩
  let P : ℝ → ℂ := fun r => arcPoint φ t r
  have hPc : Continuous P := (continuous_arcPoint φ).comp (continuous_const.prodMk continuous_id)
  have hP0 : P 0 = p := by simp [P, arcPoint, t]
  have hP2 : P (2 * Real.pi) = p := by simp [P, arcPoint, t, Circle.exp_two_pi]
  have hexp : ∀ z (hz : z ∈ F), ∃ r, 0 ≤ r ∧ r ≤ 2 * Real.pi ∧ P r = z := by
    intro z hz
    obtain ⟨r, h1, h2, h3⟩ := exists_angle_near t (φ.symm ⟨z, hz⟩) 0 le_rfl hpi.le
    refine ⟨r, by simpa using h1, by simpa using h2, ?_⟩
    simp [P, arcPoint, ← h3]
  have hPinj : ∀ r r', 0 ≤ r → r ≤ 2 * Real.pi → 0 ≤ r' → r' ≤ 2 * Real.pi → P r = P r' →
      r = r' ∨ (r = 0 ∧ r' = 2 * Real.pi) ∨ (r = 2 * Real.pi ∧ r' = 0) := by
    intro r r' h1 h2 h3 h4 h
    have h5 : t * Circle.exp r = t * Circle.exp r' := φ.injective (Subtype.ext h)
    have h6 := mul_left_cancel h5
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp h6
    have hle : (m : ℝ) * (2 * Real.pi) = r - r' := by linarith
    have hm1 : (m : ℝ) ≤ 1 := by
      by_contra hc
      rw [not_le] at hc
      nlinarith
    have hm2 : (-1 : ℝ) ≤ m := by
      by_contra hc
      rw [not_le] at hc
      nlinarith
    have hm3 : m ≤ 1 := by exact_mod_cast hm1
    have hm4 : -1 ≤ m := by exact_mod_cast hm2
    have hcases : m = -1 ∨ m = 0 ∨ m = 1 := by omega
    rcases hcases with rfl | rfl | rfl
    · right; left
      push_cast at hle
      constructor <;> nlinarith
    · left
      push_cast at hle
      linarith
    · right; right
      push_cast at hle
      constructor <;> nlinarith
  obtain ⟨θ, hθ0, hθ1, hθ⟩ := hexp q hq
  have hθpos : 0 < θ := lt_of_le_of_ne hθ0 fun h => hpq (by rw [← hP0, h, hθ])
  have hθlt : θ < 2 * Real.pi := lt_of_le_of_ne hθ1 fun h => hpq (by rw [← hP2, ← h, hθ])
  have hgap : 0 < 2 * Real.pi - θ := by linarith
  let a : unitInterval → ℂ := fun s => P (θ * s)
  let b : unitInterval → ℂ := fun s => P (2 * Real.pi - (2 * Real.pi - θ) * s)
  have hs0 : ∀ s : unitInterval, 0 ≤ (s : ℝ) ∧ (s : ℝ) ≤ 1 := fun s => ⟨s.2.1, s.2.2⟩
  have hab : ∀ s : unitInterval, 0 ≤ θ * s ∧ θ * s ≤ θ := fun s =>
    ⟨mul_nonneg hθ0 (hs0 s).1, by nlinarith [(hs0 s).2]⟩
  have hbb : ∀ s : unitInterval, θ ≤ 2 * Real.pi - (2 * Real.pi - θ) * s ∧
      2 * Real.pi - (2 * Real.pi - θ) * s ≤ 2 * Real.pi := fun s => by
    constructor <;> nlinarith [(hs0 s).1, (hs0 s).2]
  have hac : IsArcMap a := by
    refine ⟨hPc.comp (continuous_const.mul continuous_subtype_val), fun s s' h => ?_⟩
    rcases hPinj _ _ (hab s).1 (by linarith [(hab s).2])
        (hab s').1 (by linarith [(hab s').2]) h with
      h1 | ⟨-, h1⟩ | ⟨h1, -⟩
    · exact Subtype.ext (mul_left_cancel₀ hθpos.ne' h1)
    · linarith [(hab s').2]
    · linarith [(hab s).2]
  have hbc : IsArcMap b := by
    refine ⟨hPc.comp (continuous_const.sub (continuous_const.mul continuous_subtype_val)),
      fun s s' h => ?_⟩
    rcases hPinj _ _ (by linarith [(hbb s).1]) (hbb s).2 (by linarith [(hbb s').1])
        (hbb s').2 h with
      h1 | ⟨h1, -⟩ | ⟨-, h1⟩
    · refine Subtype.ext (mul_left_cancel₀ hgap.ne' ?_)
      linarith
    · linarith [(hbb s).1]
    · linarith [(hbb s').1]
  refine ⟨a, b, hac, hbc, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [a, Icc.coe_zero, mul_zero, hP0]
  · simp only [a, Icc.coe_one, mul_one, hθ]
  · simp only [b, Icc.coe_zero, mul_zero, sub_zero, hP2]
  · simp only [b, Icc.coe_one, mul_one, sub_sub_cancel, hθ]
  · ext z
    constructor
    · rintro (⟨s, rfl⟩ | ⟨s, rfl⟩) <;> exact (φ _).2
    · intro hz
      obtain ⟨r, h1, h2, rfl⟩ := hexp z hz
      by_cases hr : r ≤ θ
      · left
        refine ⟨⟨r / θ, div_nonneg h1 hθ0, (div_le_one hθpos).mpr hr⟩, ?_⟩
        simp only [a]
        rw [mul_div_cancel₀ _ hθpos.ne']
      · right
        rw [not_le] at hr
        refine ⟨⟨(2 * Real.pi - r) / (2 * Real.pi - θ), div_nonneg (by linarith) hgap.le,
          (div_le_one hgap).mpr (by linarith)⟩, ?_⟩
        simp only [b]
        rw [mul_div_cancel₀ _ hgap.ne']
        congr 1
        ring
  · intro s s' h
    rcases hPinj _ _ (hab s).1 (by linarith [(hab s).2]) (by linarith [(hbb s').1])
        (hbb s').2 h with
      h1 | ⟨h1, h2⟩ | ⟨h1, -⟩
    · right
      have h2 := (hab s).2
      have h3 := (hbb s').1
      have h4 : θ * s = θ := by linarith
      have h5 : (2 * Real.pi - θ) * s' = 2 * Real.pi - θ := by linarith
      refine ⟨Subtype.ext ?_, Subtype.ext ?_⟩
      · exact mul_left_cancel₀ hθpos.ne' (h4.trans (mul_one θ).symm)
      · exact mul_left_cancel₀ hgap.ne' (h5.trans (mul_one _).symm)
    · left
      refine ⟨Subtype.ext ?_, Subtype.ext ?_⟩
      · exact mul_left_cancel₀ hθpos.ne' (h1.trans (mul_zero θ).symm)
      · refine mul_left_cancel₀ hgap.ne' ?_
        change (2 * Real.pi - θ) * (s' : ℝ) = (2 * Real.pi - θ) * 0
        linarith
    · linarith [(hab s).2]
end
section
def closedInner (F : Set ℂ) : Set ℂ := inner F ∪ F
structure IsCut (F : Set ℂ) (a b e : unitInterval → ℂ) : Prop where
  arc_a : IsArcMap a
  arc_b : IsArcMap b
  arc_e : IsArcMap e
  a_zero : a 0 = e 0
  a_one : a 1 = e 1
  b_zero : b 0 = e 0
  b_one : b 1 = e 1
  ne : e 0 ≠ e 1
  union : range a ∪ range b = F
  meet : ∀ s t, a s = b t → (s = 0 ∧ t = 0) ∨ (s = 1 ∧ t = 1)
  inside : ∀ t, t ≠ 0 → t ≠ 1 → e t ∈ inner F
def side (a e : unitInterval → ℂ) : Set ℂ := range a ∪ range e
namespace IsCut
variable {F : Set ℂ} {a b e : unitInterval → ℂ}
theorem symm (h : IsCut F a b e) : IsCut F b a e where
  arc_a := h.arc_b
  arc_b := h.arc_a
  arc_e := h.arc_e
  a_zero := h.b_zero
  a_one := h.b_one
  b_zero := h.a_zero
  b_one := h.a_one
  ne := h.ne
  union := by rw [union_comm]; exact h.union
  meet := fun s t hst => (h.meet t s hst.symm).imp And.symm And.symm
  inside := h.inside
theorem e_notMem (h : IsCut F a b e) {t : unitInterval} (h0 : t ≠ 0) (h1 : t ≠ 1) : e t ∉ F :=
  (h.inside t h0 h1).1
theorem a_mem (h : IsCut F a b e) (s : unitInterval) : a s ∈ F := h.union ▸ Or.inl ⟨s, rfl⟩
theorem b_mem (h : IsCut F a b e) (s : unitInterval) : b s ∈ F := h.union ▸ Or.inr ⟨s, rfl⟩
theorem a_eq_e (h : IsCut F a b e) (s t : unitInterval) (hst : a s = e t) :
    (s = 0 ∧ t = 0) ∨ (s = 1 ∧ t = 1) := by
  by_cases h0 : t = 0
  · left
    refine ⟨h.arc_a.2 ?_, h0⟩
    rw [hst, h0, h.a_zero]
  · by_cases h1 : t = 1
    · right
      refine ⟨h.arc_a.2 ?_, h1⟩
      rw [hst, h1, h.a_one]
    · exact absurd (hst ▸ h.a_mem s) (h.e_notMem h0 h1)
theorem oArc_side (h : IsCut F a b e) : Nonempty (Circle ≃ₜ side a e) :=
  oArc_of_two_arcs h.arc_a h.arc_e h.a_zero h.a_one h.a_eq_e
theorem isTheta (h : IsCut F a b e) (hF : IsJordanParts F) :
    IsTheta F (side a e) (side b e) (range a) (range b) (range e) (e 0) (e 1) := by
  obtain ⟨φ₁⟩ := h.oArc_side
  obtain ⟨φ₂⟩ := h.symm.oArc_side
  have hmid : (⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval) ≠ 0 ∧
      (⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval) ≠ 1 := by
    constructor <;> intro hh <;> have := congrArg Subtype.val hh <;> norm_num at this
  have hcase : ∀ {c : unitInterval → ℂ}, IsArcMap c → c 0 = e 0 → c 1 = e 1 →
      (range c \ {e 0, e 1}).Nonempty := by
    intro c hc h0 h1
    refine ⟨c ⟨1 / 2, by norm_num, by norm_num⟩, ⟨_, rfl⟩, ?_⟩
    rintro (hh | hh)
    · exact hmid.1 (hc.2 (hh.trans h0.symm))
    · exact hmid.2 (hc.2 (mem_singleton_iff.mp hh |>.trans h1.symm))
  refine ⟨hF, isJordanParts φ₁, isJordanParts φ₂, h.union.symm, rfl, rfl, ?_, ⟨⟨0, rfl⟩, ⟨1, rfl⟩⟩,
      ?_,
    ⟨h.a_zero ▸ h.a_mem 0, h.a_one ▸ h.a_mem 1⟩, ?_, hcase h.arc_a h.a_zero h.a_one,
    hcase h.arc_b h.b_zero h.b_one⟩
  · rintro _ ⟨⟨s, rfl⟩, ⟨t, ht⟩⟩
    rcases h.meet s t ht.symm with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact Or.inl h.a_zero
    · exact Or.inr h.a_one
  · rintro _ ⟨⟨t, rfl⟩, hn⟩
    refine h.inside t (fun h0 => hn (Or.inl (by rw [h0]))) fun h1 => hn (Or.inr (by rw [h1]; rfl))
  · exact isPreconnected_range h.arc_e.1
end IsCut
theorem exists_isCut {F : Set ℂ} (φ : Circle ≃ₜ F) {e : unitInterval → ℂ} (he : IsArcMap e) (hne : e 0 ≠ e 1)
    (h0 : e 0 ∈ F) (h1 : e 1 ∈ F) (hin : ∀ t, t ≠ 0 → t ≠ 1 → e t ∈ inner F) :
    ∃ a b, IsCut F a b e := by
  obtain ⟨a, b, ha, hb, ha0, ha1, hb0, hb1, hu, hm⟩ := exists_two_arcs φ h0 h1 hne
  exact ⟨a, b, ha, hb, he, ha0, ha1, hb0, hb1, hne, hu, hm, hin⟩
inductive CutTree (P : Set ℂ → Prop) : Set ℂ → Prop
  | leaf {F : Set ℂ} : P (inner F) → CutTree P F
  | node {F : Set ℂ} {a b e : unitInterval → ℂ} : IsCut F a b e → CutTree P (side a e) →
      CutTree P (side b e) → CutTree P F
theorem IsCut.inner_side_subset {F : Set ℂ} {a b e : unitInterval → ℂ} (h : IsCut F a b e)
    (hF : IsJordanParts F) : inner (side a e) ⊆ inner F ∧ inner (side b e) ⊆ inner F :=
  ⟨(h.isTheta hF).inner_subset₁, (h.isTheta hF).symm.inner_subset₁⟩
theorem CutTree.strengthen {P Q : Set ℂ → Prop} (hQ : ∀ {U V}, U ⊆ V → Q V → Q U) {F : Set ℂ}
    (ht : CutTree P F) (hF : Nonempty (Circle ≃ₜ F)) (hq : Q (inner F)) :
    CutTree (fun U => Q U ∧ P U) F := by
  induction ht with
  | leaf h => exact .leaf ⟨hq, h⟩
  | @node F a b e hc _ _ ih₁ ih₂ =>
    obtain ⟨φ⟩ := hF
    have hsub := hc.inner_side_subset (isJordanParts φ)
    exact .node hc (ih₁ hc.oArc_side (hQ hsub.1 hq)) (ih₂ hc.symm.oArc_side (hQ hsub.2 hq))
theorem CutTree.bind {P Q : Set ℂ → Prop} (hQ : ∀ {U V}, U ⊆ V → Q V → Q U) {F : Set ℂ}
    (ht : CutTree Q F) (hF : Nonempty (Circle ≃ₜ F))
    (hnext : ∀ G : Set ℂ, Nonempty (Circle ≃ₜ G) → CutTree P G) :
    CutTree (fun U => Q U ∧ P U) F := by
  induction ht with
  | leaf h => exact (hnext _ hF).strengthen hQ hF h
  | @node F a b e hc _ _ ih₁ ih₂ =>
    exact .node hc (ih₁ hc.oArc_side) (ih₂ hc.symm.oArc_side)
theorem CutTree.map {P Q : Set ℂ → Prop} {F : Set ℂ} (ht : CutTree P F)
    (hF : Nonempty (Circle ≃ₜ F))
    (h : ∀ G : Set ℂ, Nonempty (Circle ≃ₜ G) → P (inner G) → Q (inner G)) : CutTree Q F := by
  induction ht with
  | leaf hp => exact .leaf (h _ hF hp)
  | @node F a b e hc _ _ ih₁ ih₂ =>
    exact .node hc (ih₁ hc.oArc_side) (ih₂ hc.symm.oArc_side)
end
end
section
open Set Topology Metric Complex
section
theorem exists_small_arc {F : Set ℂ} (φ : Circle ≃ₜ F) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u ∈ F, ∀ v ∈ F, dist u v < δ →
      ∃ A ⊆ F, IsPreconnected A ∧ u ∈ A ∧ v ∈ A ∧ A ⊆ ball u ρ := by
  obtain ⟨η, δ, hη, hηπ, hδ, hnear, hfar⟩ := exists_arc_constants φ hρ
  refine ⟨δ, hδ, fun u hu v hv huv => ?_⟩
  let t : Circle := φ.symm ⟨u, hu⟩
  have hut : arcPoint φ t 0 = u := by simp [arcPoint, t]
  obtain ⟨θ, h1, h2, h3⟩ := exists_angle_near t (φ.symm ⟨v, hv⟩) η hη.le hηπ.le
  have hvθ : arcPoint φ t θ = v := by simp [arcPoint, ← h3]
  have hθ : θ ≤ η := by
    by_contra hc
    have := hfar t θ ⟨(not_le.mp hc).le, h2⟩
    rw [hvθ, hut, dist_comm] at this
    linarith
  have hthetac : Continuous fun θ : ℝ => arcPoint φ t θ :=
    (continuous_arcPoint φ).comp (continuous_const.prodMk continuous_id)
  refine ⟨(fun θ : ℝ => arcPoint φ t θ) '' Icc (-η) η, ?_,
      isPreconnected_Icc.image _ hthetac.continuousOn,
    ⟨0, ⟨by linarith, hη.le⟩, hut⟩, ⟨θ, ⟨h1, hθ⟩, hvθ⟩, ?_⟩
  · rintro _ ⟨r, -, rfl⟩
    exact (φ _).2
  · rintro _ ⟨r, hr, rfl⟩
    rw [mem_ball, ← hut]
    exact hnear t r (abs_le.mpr hr)
theorem exists_interval_of_mem {V : Set ℝ} (hV : IsOpen V) (hb : Bornology.IsBounded V) {r : ℝ}
    (hr : r ∈ V) : ∃ a b, r ∈ Ioo a b ∧ Ioo a b ⊆ V ∧ a ∉ V ∧ b ∉ V := by
  obtain ⟨R, hR⟩ := hb.subset_closedBall 0
  have hout : ∀ x, R < |x| → x ∉ V := fun x hx hxV => by
    have := hR hxV
    rw [mem_closedBall, Real.dist_eq, sub_zero] at this
    linarith
  have hA : IsClosed (Vᶜ ∩ Iic r) := hV.isClosed_compl.inter isClosed_Iic
  have hB : IsClosed (Vᶜ ∩ Ici r) := hV.isClosed_compl.inter isClosed_Ici
  have hRabs : |r| ≤ R := by
    have := hR hr
    rwa [mem_closedBall, Real.dist_eq, sub_zero] at this
  have hRnn : 0 ≤ R := (abs_nonneg r).trans hRabs
  have hneA : (Vᶜ ∩ Iic r).Nonempty := by
    refine ⟨-R - 1, hout _ ?_, ?_⟩
    · rw [abs_of_nonpos (by linarith)]
      linarith
    · have := (abs_le.mp hRabs).1
      change -R - 1 ≤ r
      linarith
  have hneB : (Vᶜ ∩ Ici r).Nonempty := by
    refine ⟨R + 1, hout _ ?_, ?_⟩
    · rw [abs_of_nonneg (by linarith)]
      linarith
    · have := (abs_le.mp hRabs).2
      change r ≤ R + 1
      linarith
  have hbddA : BddAbove (Vᶜ ∩ Iic r) := ⟨r, fun _ h => h.2⟩
  have hbddB : BddBelow (Vᶜ ∩ Ici r) := ⟨r, fun _ h => h.2⟩
  have ha := hA.csSup_mem hneA hbddA
  have hb' := hB.csInf_mem hneB hbddB
  set a := sSup (Vᶜ ∩ Iic r)
  set b := sInf (Vᶜ ∩ Ici r)
  have har : a < r := lt_of_le_of_ne ha.2 fun h => ha.1 (h ▸ hr)
  have hrb : r < b := lt_of_le_of_ne hb'.2 fun h => hb'.1 (h.symm ▸ hr)
  refine ⟨a, b, ⟨har, hrb⟩, fun x hx => ?_, ha.1, hb'.1⟩
  by_contra hn
  rcases le_total x r with h | h
  · exact absurd (le_csSup hbddA ⟨hn, h⟩) (not_le.mpr hx.1)
  · exact absurd (csInf_le hbddB ⟨hn, h⟩) (not_le.mpr hx.2)
theorem interval_unique {V : Set ℝ} {a b c d : ℝ} (h1 : Ioo a b ⊆ V) (h2 : Ioo c d ⊆ V) (ha : a ∉ V)
    (hb : b ∉ V) (hc : c ∉ V) (hd : d ∉ V) {r : ℝ} (hr : r ∈ Ioo a b) (hr' : r ∈ Ioo c d) :
    a = c ∧ b = d := by
  have hac : a = c := by
    rcases lt_trichotomy a c with h | h | h
    · exact absurd (h1 ⟨h, hr'.1.trans hr.2⟩) hc
    · exact h
    · exact absurd (h2 ⟨h, hr.1.trans hr'.2⟩) ha
  have hbd : b = d := by
    rcases lt_trichotomy b d with h | h | h
    · exact absurd (h2 ⟨hr'.1.trans hr.2, h⟩) hb
    · exact h
    · exact absurd (h1 ⟨hr.1.trans hr'.2, h⟩) hd
  exact ⟨hac, hbd⟩
private theorem exp_sub_eq_one {w u v : ℂ} (h1 : w = exp u) (h2 : w = exp v) : exp (u - v) = 1 := by
  rw [exp_sub, ← h1, ← h2]
  exact div_self (h1 ▸ exp_ne_zero u)
private theorem two_pi_le_norm {u : ℂ} (h : exp u = 1) (hne : u ≠ 0) : 2 * Real.pi ≤ ‖u‖ := by
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp h
  have hk0 : k ≠ 0 := by
    rintro rfl
    exact hne (by simpa using hk)
  have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by
    have : 1 ≤ |k| := Int.one_le_abs hk0
    exact_mod_cast this
  rw [hk, norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_intCast, Complex.norm_ofNat,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, mul_one]
  nlinarith [Real.pi_pos]
theorem no_cross {F : Set ℂ} (φ : Circle ≃ₜ F) {ρ δ : ℝ} (hρ : 0 < ρ) (hδρ : δ ≤ ρ)
    (hsmall : ∀ u ∈ F, ∀ v ∈ F, dist u v < δ →
      ∃ A ⊆ F, IsPreconnected A ∧ u ∈ A ∧ v ∈ A ∧ A ⊆ ball u ρ)
    {ι : ℝ → ℂ} (hι : Isometry ι) {ℓ : ℂ → ℝ} (hℓ : Continuous ℓ) {t : ℝ}
    (hline : ∀ z, ℓ z = t → z ∈ range ι) (hℓι : ∀ r, ℓ (ι r) = t)
    (hlip : ∀ z r, |ℓ z - t| ≤ dist z (ι r)) {G : Set ℂ} (hG : IsPreconnected G)
    (hGW : G ⊆ inner F)
    (hlong : ∀ a b, Ioo a b ⊆ ι ⁻¹' inner F → ι a ∉ inner F → ι b ∉ inner F → δ ≤ b - a →
      ∀ r ∈ Ioo a b, ι r ∉ G)
    {y₁ y₂ : ℂ} (hy₁ : y₁ ∈ G) (hy₂ : y₂ ∈ G) (h1 : ℓ y₁ < t - ρ) (h2 : t + ρ < ℓ y₂) : False := by
  classical
  have J := isJordanParts φ
  set W := inner F with hW
  have hWo : IsOpen W := J.isOpen_inner
  have hιc := hι.continuous
  have hιi := hι.injective
  obtain ⟨R, hR⟩ := J.isCompact_closure_inner.isBounded.subset_ball 0
  have hRW : ∀ z ∈ W, ‖z‖ < R := fun z hz => mem_ball_zero_iff.mp (hR (Or.inl hz))
  have hRF : ∀ z ∈ F, ‖z‖ < R := fun z hz => mem_ball_zero_iff.mp (hR (Or.inr hz))
  have hdistι : ∀ r s, dist (ι r) (ι s) = |r - s| := fun r s => by
    rw [hι.dist_eq, Real.dist_eq]
  have hnorm_le : ∀ r, ‖ι r‖ ≤ ‖ι 0‖ + |r| := fun r => by
    have h := norm_sub_norm_le (ι r) (ι 0)
    rw [← dist_eq_norm, hdistι, sub_zero] at h
    linarith
  have hnorm_ge : ∀ r, |r| ≤ ‖ι r‖ + ‖ι 0‖ := fun r => by
    have h := norm_sub_le (ι r) (ι 0)
    rw [← dist_eq_norm, hdistι, sub_zero] at h
    exact h
  have hR0 : 0 ≤ R := by
    obtain ⟨z, hz⟩ := J.isConnected_inner.nonempty
    exact (norm_nonneg z).trans (hRW z hz).le
  set N := R + ‖ι 0‖ + 1 with hN
  have hNpos : 0 < N := by positivity
  set R' := ‖ι 0‖ + N + R with hR'
  set V := ι ⁻¹' W with hV
  have hVo : IsOpen V := hWo.preimage hιc
  have hVb : Bornology.IsBounded V := by
    refine (Metric.isBounded_closedBall (x := (0 : ℝ)) (r := N)).subset fun r hr => ?_
    have h3 := hRW _ hr
    have h4 := hnorm_ge r
    rw [mem_closedBall, Real.dist_eq, sub_zero]
    linarith
  let Z : Set ℝ := {r | r ∈ V ∧ ∃ a b, r ∈ Ioo a b ∧ Ioo a b ⊆ V ∧ a ∉ V ∧ b ∉ V ∧ δ ≤ b - a}
  let E : Set ℝ := Vᶜ ∪ Z
  have hEc : IsClosed E := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro r hr
    have hrV : r ∈ V := by
      by_contra hn
      exact hr (Or.inl hn)
    have hrZ : r ∉ Z := fun h => hr (Or.inr h)
    obtain ⟨a, b, hab, hsub, ha, hb⟩ := exists_interval_of_mem hVo hVb hrV
    refine Filter.mem_of_superset (isOpen_Ioo.mem_nhds hab) fun r' hr' hE => ?_
    rcases hE with hE | ⟨hr'V, c, d, hcd, hsub', hc, hd, hl⟩
    · exact hE (hsub hr')
    · obtain ⟨rfl, rfl⟩ := interval_unique hsub hsub' ha hb hc hd hr' hcd
      exact hrZ ⟨hrV, _, _, hab, hsub, ha, hb, hl⟩
  set Q := Icc (-N) N with hQ
  set P := E ∩ Q with hP
  have hPc : IsCompact P := isCompact_Icc.inter_left hEc
  set B := closedBall (0 : ℂ) R' with hB
  set K := (Wᶜ ∩ B) ∪ ι '' P with hK
  have hKc : IsCompact K :=
    ((isCompact_closedBall (0 : ℂ) R').inter_left hWo.isClosed_compl).union (hPc.image hιc)
  have hGK : G ⊆ Kᶜ := by
    rintro z hz (h | ⟨r, hr, rfl⟩)
    · exact h.1 (hGW hz)
    · rcases hr.1 with h | ⟨hrV, a, b, hab, hsub, ha, hb, hl⟩
      · exact h (hGW hz)
      · exact hlong a b hsub ha hb hl r hab hz
  have hcomp : y₂ ∈ connectedComponentIn Kᶜ y₁ := hG.subset_connectedComponentIn hy₁ hGK hy₂
  obtain ⟨l, hlc, hl⟩ := hasLogOn_div_of_same_component hKc.isClosed (hGK hy₁) hcomp
  let f : ℂ → ℂ := fun z => (z - y₂) / (z - y₁)
  have hy₁L : ∀ r, ι r ≠ y₁ := fun r h => by
    have := hℓι r
    rw [h] at this
    linarith
  have hy₂L : ∀ r, ι r ≠ y₂ := fun r h => by
    have := hℓι r
    rw [h] at this
    linarith
  have hfι : HasLogOn (univ : Set ℝ) fun r => f (ι r) := by
    refine hasLogOn_univ_of_ne_zero ?_ fun r => ?_
    · exact (hιc.sub continuous_const).div (hιc.sub continuous_const)
        fun r => sub_ne_zero.mpr (hy₁L r)
    · exact div_ne_zero (sub_ne_zero.mpr (hy₂L r)) (sub_ne_zero.mpr (hy₁L r))
  set I := ι '' Q with hI
  have hIc : IsCompact I := isCompact_Icc.image hιc
  obtain ⟨g, hgc, hg⟩ : HasLogOn I f :=
    hasLogOn_image isCompact_Icc hιc.continuousOn hιi.injOn (hfι.mono (subset_univ _))
  have hPK : ∀ r ∈ P, ι r ∈ K := fun r hr => Or.inr ⟨r, hr, rfl⟩
  have hPI : ∀ r ∈ P, ι r ∈ I := fun r hr => ⟨r, hr.2, rfl⟩
  let n : ℝ → ℂ := fun r => l (ι r) - g (ι r)
  have hnc : ContinuousOn n P := by
    refine ContinuousOn.sub ?_ ?_
    · exact hlc.comp hιc.continuousOn hPK
    · exact hgc.comp hιc.continuousOn hPI
  have hnexp : ∀ r ∈ P, exp (n r) = 1 := fun r hr => exp_sub_eq_one (hl _ (hPK r hr))
      (hg _ (hPI r hr))
  have hstart : -N ∈ P := by
    refine ⟨Or.inl fun h => ?_, ⟨le_rfl, by linarith⟩⟩
    have h3 := hRW _ h
    have h4 := hnorm_ge (-N)
    rw [abs_neg, abs_of_pos hNpos] at h4
    linarith
  set n₀ := n (-N) with hn₀
  have hconst : ∀ r ∈ P, n r = n₀ := by
    by_contra hcon
    push Not at hcon
    obtain ⟨r₂, hr₂, hne⟩ := hcon
    let d : ℝ → ℝ := fun r => ‖n r - n₀‖
    have hdc : ContinuousOn d P := (hnc.sub continuousOn_const).norm
    have hP₁ : IsClosed (P ∩ d ⁻¹' Iic 0) := hdc.preimage_isClosed_of_isClosed hPc.isClosed
        isClosed_Iic
    have hP₂ : IsClosed (P ∩ d ⁻¹' Ici (2 * Real.pi)) :=
      hdc.preimage_isClosed_of_isClosed hPc.isClosed isClosed_Ici
    have hcase : ∀ r ∈ P, r ∈ d ⁻¹' Iic 0 ∨ r ∈ d ⁻¹' Ici (2 * Real.pi) := by
      intro r hr
      by_cases h : n r = n₀
      · left
        change ‖n r - n₀‖ ≤ 0
        rw [h, sub_self, norm_zero]
      · right
        refine two_pi_le_norm ?_ (sub_ne_zero.mpr h)
        rw [exp_sub, hnexp r hr, hnexp _ hstart, div_one]
    have hd₀ : (-N) ∈ d ⁻¹' Iic 0 := by
      change ‖n (-N) - n₀‖ ≤ 0
      rw [← hn₀, sub_self, norm_zero]
    have hd₂ : r₂ ∈ d ⁻¹' Ici (2 * Real.pi) := by
      refine (hcase r₂ hr₂).resolve_left fun h => hne ?_
      have : ‖n r₂ - n₀‖ ≤ 0 := h
      exact sub_eq_zero.mp (norm_le_zero_iff.mp this)
    have hdisj : ∀ r, r ∈ d ⁻¹' Iic 0 → r ∈ d ⁻¹' Ici (2 * Real.pi) → False := by
      intro r h1' h2'
      have h3 : d r ≤ 0 := h1'
      have h4 : 2 * Real.pi ≤ d r := h2'
      linarith [Real.pi_pos]
    obtain ⟨u, hu, humax⟩ := ((hPc.of_isClosed_subset hP₁ inter_subset_left).inter_right
      (isClosed_Iic (a := r₂))).exists_isGreatest ⟨-N, ⟨hstart, hd₀⟩, hr₂.2.1⟩
    obtain ⟨v, hv, hvmin⟩ := ((hPc.of_isClosed_subset hP₂ inter_subset_left).inter_right
      (isClosed_Ici (a := u))).exists_isLeast ⟨r₂, ⟨hr₂, hd₂⟩, hu.2⟩
    have huv : u < v := lt_of_le_of_ne hv.2 fun h => hdisj u hu.1.2 (h ▸ hv.1.2)
    have hgapP : ∀ r ∈ Ioo u v, r ∉ P := by
      intro r hr hrP
      rcases hcase r hrP with h | h
      · exact absurd (humax ⟨⟨hrP, h⟩, (hr.2.le.trans (hvmin ⟨⟨hr₂, hd₂⟩, hu.2⟩))⟩)
            (not_le.mpr hr.1)
      · exact absurd (hvmin ⟨⟨hrP, h⟩, hr.1.le⟩) (not_le.mpr hr.2)
    have huQ : u ∈ Q := hu.1.1.2
    have hvQ : v ∈ Q := hv.1.1.2
    have hgapV : ∀ r ∈ Ioo u v, r ∈ V ∧ r ∉ Z := by
      intro r hr
      have hrQ : r ∈ Q := ⟨huQ.1.trans hr.1.le, hr.2.le.trans hvQ.2⟩
      have hrE : r ∉ E := fun h => hgapP r hr ⟨h, hrQ⟩
      constructor
      · by_contra hn
        exact hrE (Or.inl hn)
      · exact fun h => hrE (Or.inr h)
    have hsub : Ioo u v ⊆ V := fun r hr => (hgapV r hr).1
    have huV : u ∉ V := by
      intro huV
      rcases hu.1.1.1 with h | ⟨-, c, e, hce, hs, hc, he, hl⟩
      · exact h huV
      · obtain ⟨r, hr⟩ := exists_between (lt_min huv hce.2)
        have hrIoo : r ∈ Ioo u v := ⟨hr.1, lt_of_lt_of_le hr.2 (min_le_left _ _)⟩
        have hrce : r ∈ Ioo c e := ⟨hce.1.trans hr.1, lt_of_lt_of_le hr.2 (min_le_right _ _)⟩
        exact (hgapV r hrIoo).2 ⟨hs hrce, c, e, hrce, hs, hc, he, hl⟩
    have hvV : v ∉ V := by
      intro hvV
      rcases hv.1.1.1 with h | ⟨-, c, e, hce, hs, hc, he, hl⟩
      · exact h hvV
      · obtain ⟨r, hr⟩ := exists_between (max_lt huv hce.1)
        have hrIoo : r ∈ Ioo u v := ⟨lt_of_le_of_lt (le_max_left _ _) hr.1, hr.2⟩
        have hrce : r ∈ Ioo c e := ⟨lt_of_le_of_lt (le_max_right _ _) hr.1, hr.2.trans hce.2⟩
        exact (hgapV r hrIoo).2 ⟨hs hrce, c, e, hrce, hs, hc, he, hl⟩
    have hshort : v - u < δ := by
      by_contra hc
      rw [not_lt] at hc
      obtain ⟨r, hr⟩ := exists_between huv
      exact (hgapV r hr).2 ⟨hsub hr, u, v, hr, hsub, huV, hvV, hc⟩
    have hend : ∀ x ∈ Icc u v, x ∉ V → ι x ∈ F := by
      intro x hx hxV
      have h3 : ι x ∈ closure (ι '' Ioo u v) := by
        have h4 : x ∈ closure (Ioo u v) := by rw [closure_Ioo huv.ne]; exact hx
        exact image_closure_subset_closure_image hιc ⟨x, h4, rfl⟩
      have h5 : ι '' Ioo u v ⊆ W := by
        rintro _ ⟨r, hr, rfl⟩
        exact hsub hr
      have h6 := closure_mono h5 h3
      rw [hW, J.closure_inner] at h6
      exact h6.resolve_left hxV
    have huF := hend u ⟨le_rfl, huv.le⟩ huV
    have hvF := hend v ⟨huv.le, le_rfl⟩ hvV
    have hduv : dist (ι u) (ι v) < δ := by
      rw [hdistι, abs_sub_comm, abs_of_pos (by linarith)]
      exact hshort
    obtain ⟨A, hAF, hApre, huA, hvA, hAball⟩ := hsmall _ huF _ hvF hduv
    set D := closedBall (ι u) ρ with hD
    have hyD : ∀ y, ρ < |ℓ y - t| → y ∉ D := by
      intro y hy hyD
      have h3 := hlip y u
      have h4 : dist y (ι u) ≤ ρ := hyD
      linarith
    have hy₁D : y₁ ∉ D := hyD _ (by rw [abs_of_neg (by linarith)]; linarith)
    have hy₂D : y₂ ∉ D := hyD _ (by rw [abs_of_pos (by linarith)]; linarith)
    obtain ⟨lD, hlDc, hlD⟩ := hasLogOn_closedBall (f := f) hρ.le
      (ContinuousOn.div (continuousOn_id.sub continuousOn_const)
        (continuousOn_id.sub continuousOn_const) fun z hz => sub_ne_zero.mpr fun e => hy₁D (e ▸ hz))
      (fun z hz => div_ne_zero (sub_ne_zero.mpr fun e => hy₂D (e ▸ hz))
        (sub_ne_zero.mpr fun e => hy₁D (e ▸ hz)))
    have hAD : A ⊆ D := fun z hz => ball_subset_closedBall (hAball hz)
    have hFK : ∀ z ∈ F, z ∈ K := fun z hz => Or.inl ⟨hz |> fun hz' hzW => hzW.1 hz', by
      refine mem_closedBall_zero_iff.mpr ?_
      have := hRF z hz
      have h0 := norm_nonneg (ι 0)
      linarith⟩
    have hAK : A ⊆ K := fun z hz => hFK z (hAF hz)
    have hval1 : l (ι v) - lD (ι v) = l (ι u) - lD (ι u) :=
      eq_of_exp_eq_one hApre ((hlc.mono hAK).sub (hlDc.mono hAD))
        (fun z hz => exp_sub_eq_one (hl z (hAK hz)) (hlD z (hAD hz))) hvA huA
    let S := ι '' Icc u v
    have hSpre : IsPreconnected S := isPreconnected_Icc.image _ hιc.continuousOn
    have hSI : S ⊆ I := by
      rintro _ ⟨r, hr, rfl⟩
      exact ⟨r, ⟨huQ.1.trans hr.1, hr.2.trans hvQ.2⟩, rfl⟩
    have hSD : S ⊆ D := by
      rintro _ ⟨r, hr, rfl⟩
      rw [hD, mem_closedBall, hdistι, abs_of_nonneg (by linarith [hr.1])]
      linarith [hr.2]
    have hval2 : g (ι v) - lD (ι v) = g (ι u) - lD (ι u) :=
      eq_of_exp_eq_one hSpre ((hgc.mono hSI).sub (hlDc.mono hSD))
        (fun z hz => exp_sub_eq_one (hg z (hSI hz)) (hlD z (hSD hz)))
        ⟨v, ⟨huv.le, le_rfl⟩, rfl⟩ ⟨u, ⟨le_rfl, huv.le⟩, rfl⟩
    have hnuv : n v = n u := by
      simp only [n]
      linear_combination hval1 - hval2
    have hdv : d v = d u := by simp only [d, hnuv]
    exact hdisj u hu.1.2 (by
      have : d u ∈ Ici (2 * Real.pi) := hdv ▸ hv.1.2
      exact this)
  have hlog : HasLogOn (K ∪ I) f := by
    refine hasLogOn_union (gA := l) (gB := fun z => g z + n₀) hKc.isClosed hIc.isClosed hlc
      (hgc.add continuousOn_const) hl (fun z hz => ?_) ?_
    · rw [exp_add, show exp n₀ = 1 from hnexp _ hstart, mul_one]
      exact hg z hz
    · rintro _ ⟨hzK, r, hrQ, rfl⟩
      have hrP : r ∈ P := by
        refine ⟨?_, hrQ⟩
        rcases hzK with h | ⟨r', hr', he⟩
        · exact Or.inl h.1
        · rw [← hιi he]
          exact hr'.1
      have := hconst r hrP
      simp only [n] at this
      linear_combination this
  have hUc : IsCompact (K ∪ I) := hKc.union hIc
  have hy₁U : y₁ ∉ K ∪ I := by
    rintro (h | ⟨r, -, h⟩)
    · exact hGK hy₁ h
    · exact hy₁L r h
  have hy₂U : y₂ ∉ K ∪ I := by
    rintro (h | ⟨r, -, h⟩)
    · exact hGK hy₂ h
    · exact hy₂L r h
  have heq := component_eq_of_hasLogOn hUc hy₁U hy₂U (hlog.inv.congr fun z _ =>
      by simp only [f, inv_div])
  have hin₂ : y₂ ∈ connectedComponentIn (K ∪ I)ᶜ y₁ := heq ▸ mem_connectedComponentIn hy₂U
  have hin₁ : y₁ ∈ connectedComponentIn (K ∪ I)ᶜ y₁ := mem_connectedComponentIn hy₁U
  have hCpre : IsPreconnected (connectedComponentIn (K ∪ I)ᶜ y₁) :=
      isPreconnected_connectedComponentIn
  have hsph : ∀ z, ‖z‖ = R → z ∈ K := fun z hz => Or.inl ⟨fun hzW => (hRW z hzW).ne hz, by
    refine mem_closedBall_zero_iff.mpr ?_
    rw [hz]
    linarith [norm_nonneg (ι 0)]⟩
  have hCball : ∀ z ∈ connectedComponentIn (K ∪ I)ᶜ y₁, ‖z‖ < R := by
    intro z hz
    by_contra hc
    obtain ⟨w, hw1, hw2⟩ := inter_frontier_nonempty_of_isPreconnected (U := ball (0 : ℂ) R) hCpre
      ⟨y₁, hin₁, mem_ball_zero_iff.mpr (hRW _ (hGW hy₁))⟩
      ⟨z, hz, fun h => hc (mem_ball_zero_iff.mp h)⟩
    have hwn : ‖w‖ = R := mem_sphere_zero_iff_norm.mp (frontier_ball_subset_sphere hw2)
    exact connectedComponentIn_subset _ _ hw1 (Or.inl (hsph w hwn))
  obtain ⟨w, hw1, hw2⟩ := inter_frontier_nonempty_of_isPreconnected (U := {z | ℓ z < t}) hCpre
    ⟨y₁, hin₁, show ℓ y₁ < t by linarith⟩ ⟨y₂, hin₂, fun h => by
      have : ℓ y₂ < t := h
      linarith⟩
  have hwt : ℓ w = t := frontier_lt_subset_eq hℓ continuous_const hw2
  obtain ⟨r, rfl⟩ := hline w hwt
  have hrN : |r| ≤ N := by
    have h3 := hCball _ hw1
    have h4 := hnorm_ge r
    linarith
  exact connectedComponentIn_subset _ _ hw1 (Or.inr ⟨r, abs_le.mp hrN, rfl⟩)
end
section
theorem tree_segments {ι : ℝ → ℂ} (hι : Isometry ι) (L : List (ℝ × ℝ)) :
    ∀ G : Set ℂ, Nonempty (Circle ≃ₜ G) → (∀ x ∈ L, x.1 < x.2) →
      L.Pairwise (fun x y => Disjoint (Ioo x.1 x.2) (Ioo y.1 y.2)) →
      (∀ x ∈ L, ι x.1 ∉ inner G ∧ ι x.2 ∉ inner G) →
      (∀ x ∈ L, ι '' Ioo x.1 x.2 ⊆ inner G ∨ Disjoint (ι '' Ioo x.1 x.2) (inner G)) →
      CutTree (fun U => ∀ x ∈ L, Disjoint (ι '' Ioo x.1 x.2) U) G := by
  induction L with
  | nil =>
    intro G _ _ _ _ _
    exact .leaf (by simp)
  | cons x L ih =>
    intro G hG hlt hpair hend hside
    obtain ⟨φ⟩ := id hG
    have J := isJordanParts φ
    have hanti : ∀ {U V : Set ℂ}, U ⊆ V → Disjoint (ι '' Ioo x.1 x.2) V →
        Disjoint (ι '' Ioo x.1 x.2) U := fun h hd => hd.mono_right h
    have hmap : ∀ {H : Set ℂ}, Nonempty (Circle ≃ₜ H) →
        CutTree (fun U => Disjoint (ι '' Ioo x.1 x.2) U ∧ ∀ y ∈ L, Disjoint (ι '' Ioo y.1 y.2) U) H
            →
        CutTree (fun U => ∀ y ∈ x :: L, Disjoint (ι '' Ioo y.1 y.2) U) H := fun hH t =>
      t.map hH fun H' _ hp y hy => by
        rcases List.mem_cons.mp hy with rfl | hy
        · exact hp.1
        · exact hp.2 y hy
    have hxlt := hlt x (List.mem_cons_self)
    have hrest : ∀ y ∈ L, y ∈ x :: L := fun y hy => List.mem_cons_of_mem _ hy
    obtain ⟨hpx, hpL⟩ := List.pairwise_cons.mp hpair
    rcases hside x List.mem_cons_self with hin | hout
    ·
      let e : unitInterval → ℂ := fun s => ι (x.1 + (x.2 - x.1) * s)
      have hgap : 0 < x.2 - x.1 := by linarith [hxlt]
      have hec : Continuous e := hι.continuous.comp (by fun_prop)
      have hei : Function.Injective e := fun s s' h => by
        have h1 := hι.injective h
        exact Subtype.ext (mul_left_cancel₀ hgap.ne' (add_left_cancel h1))
      have he0 : e 0 = ι x.1 := by simp [e]
      have he1 : e 1 = ι x.2 := by simp [e]
      have hmemIcc : ∀ s : unitInterval, x.1 + (x.2 - x.1) * s ∈ Icc x.1 x.2 := fun s => by
        have h0 : 0 ≤ (s : ℝ) := s.2.1
        have h1 : (s : ℝ) ≤ 1 := s.2.2
        constructor <;> nlinarith
      have hrange : range e = ι '' Icc x.1 x.2 := by
        ext z
        constructor
        · rintro ⟨s, rfl⟩
          exact ⟨_, hmemIcc s, rfl⟩
        · rintro ⟨r, hr, rfl⟩
          refine ⟨⟨(r - x.1) / (x.2 - x.1), div_nonneg (by linarith [hr.1]) hgap.le,
            (div_le_one hgap).mpr (by linarith [hr.2])⟩, ?_⟩
          simp only [e]
          rw [mul_div_cancel₀ _ hgap.ne']
          congr 1
          ring
      have hend' : ∀ r ∈ Icc x.1 x.2, ι r ∉ inner G → ι r ∈ G := by
        intro r hr hrn
        have h3 : ι r ∈ closure (ι '' Ioo x.1 x.2) := by
          have h4 : r ∈ closure (Ioo x.1 x.2) := by rw [closure_Ioo hxlt.ne]; exact hr
          exact image_closure_subset_closure_image hι.continuous ⟨r, h4, rfl⟩
        have h6 := closure_mono hin h3
        rw [J.closure_inner] at h6
        exact h6.resolve_left hrn
      have hx12 := hend x List.mem_cons_self
      have h0G : e 0 ∈ G := he0 ▸ hend' _ ⟨le_rfl, hxlt.le⟩ hx12.1
      have h1G : e 1 ∈ G := he1 ▸ hend' _ ⟨hxlt.le, le_rfl⟩ hx12.2
      have hne : e 0 ≠ e 1 := fun h => by
        have := hei h
        exact absurd (congrArg Subtype.val this) (by simp)
      have hinside : ∀ s, s ≠ 0 → s ≠ 1 → e s ∈ inner G := by
        intro s h0 h1
        have h0' : (0 : ℝ) < s := lt_of_le_of_ne s.2.1 fun h => h0 (Subtype.ext h.symm)
        have h1' : (s : ℝ) < 1 := lt_of_le_of_ne s.2.2 fun h => h1 (Subtype.ext h)
        refine hin ⟨_, ⟨?_, ?_⟩, rfl⟩ <;> nlinarith
      obtain ⟨a, b, hc⟩ := exists_isCut φ ⟨hec, hei⟩ hne h0G h1G hinside
      have hT := hc.isTheta J
      have hsplit : ∀ y ∈ L, ι '' Ioo y.1 y.2 ⊆ inner G →
          ι '' Ioo y.1 y.2 ⊆ inner (side a e) ∨ ι '' Ioo y.1 y.2 ⊆ inner (side b e) := by
        intro y hy hyin
        have hdisj : Disjoint (ι '' Ioo y.1 y.2) (range e) := by
          rw [hrange]
          refine Set.disjoint_left.mpr ?_
          rintro _ ⟨r, hr, rfl⟩ ⟨r', hr', he⟩
          have hrr : r' = r := hι.injective he
          subst hrr
          rcases eq_or_lt_of_le hr'.1 with h | h
          · exact hx12.1 (h ▸ hyin ⟨_, hr, rfl⟩)
          · rcases eq_or_lt_of_le hr'.2 with h' | h'
            · exact hx12.2 (h' ▸ hyin ⟨_, hr, rfl⟩)
            · exact Set.disjoint_left.mp (hpx y hy) ⟨h, h'⟩ hr
        have hsub : ι '' Ioo y.1 y.2 ⊆ inner (side a e) ∪ inner (side b e) := by
          rw [← hT.inner_sdiff]
          exact fun z hz => ⟨hyin hz, Set.disjoint_left.mp hdisj hz⟩
        have hpre : IsPreconnected (ι '' Ioo y.1 y.2) :=
          isPreconnected_Ioo.image _ hι.continuous.continuousOn
        have hJa := hT.parts₁
        have hJb := hT.parts₂
        by_cases hemp : (ι '' Ioo y.1 y.2 ∩ inner (side a e)).Nonempty
        · exact Or.inl (hpre.subset_left_of_subset_union hJa.isOpen_inner hJb.isOpen_inner
            hT.disjoint_inner hsub hemp)
        · right
          intro z hz
          exact (hsub hz).resolve_left fun hz' => hemp ⟨z, hz, hz'⟩
      have hchild : ∀ {c : unitInterval → ℂ} {d : unitInterval → ℂ}, IsCut G c d e →
          (∀ y ∈ L, ι '' Ioo y.1 y.2 ⊆ inner G → ι '' Ioo y.1 y.2 ⊆ inner (side c e) ∨
            ι '' Ioo y.1 y.2 ⊆ inner (side d e)) →
          (Disjoint (inner (side c e)) (inner (side d e))) →
          CutTree (fun U => ∀ y ∈ x :: L, Disjoint (ι '' Ioo y.1 y.2) U) (side c e) := by
        intro c d hcd hsp hdj
        have hsub' := (hcd.inner_side_subset J).1
        have hoa := hcd.oArc_side
        have ht := ih (side c e) hoa (fun y hy => hlt y (hrest y hy)) hpL
          (fun y hy => ⟨fun h => (hend y (hrest y hy)).1 (hsub' h),
            fun h => (hend y (hrest y hy)).2 (hsub' h)⟩)
          (fun y hy => by
            rcases hside y (hrest y hy) with h | h
            · rcases hsp y hy h with h' | h'
              · exact Or.inl h'
              · right
                exact (Set.disjoint_of_subset_left h' hdj.symm)
            · exact Or.inr (h.mono_right hsub'))
        refine hmap hoa (ht.strengthen hanti hoa ?_)
        refine Set.disjoint_left.mpr fun z hz hzin => ?_
        have hzr : z ∈ range e := by
          rw [hrange]
          obtain ⟨r, hr, rfl⟩ := hz
          exact ⟨r, ⟨hr.1.le, hr.2.le⟩, rfl⟩
        exact hzin.1 (Or.inr hzr)
      refine .node hc (hchild hc hsplit hT.disjoint_inner)
        (hchild hc.symm (fun y hy h => (hsplit y hy h).symm) hT.disjoint_inner.symm)
    · have ht := ih G hG (fun y hy => hlt y (hrest y hy)) hpL (fun y hy => hend y (hrest y hy))
        (fun y hy => hside y (hrest y hy))
      exact hmap hG (ht.strengthen hanti hG hout)
theorem line_tree {F : Set ℂ} (φ : Circle ≃ₜ F) {ρ : ℝ} (hρ : 0 < ρ) {ι : ℝ → ℂ} (hι : Isometry ι)
    {ℓ : ℂ → ℝ} (hℓ : Continuous ℓ) {t : ℝ} (hline : ∀ z, ℓ z = t → z ∈ range ι)
    (hℓι : ∀ r, ℓ (ι r) = t) (hlip : ∀ z r, |ℓ z - t| ≤ dist z (ι r)) :
    CutTree (fun U => ∀ y₁ ∈ U, ∀ y₂ ∈ U, ℓ y₁ < t - ρ → ℓ y₂ ≤ t + ρ) F := by
  classical
  have J := isJordanParts φ
  obtain ⟨δ₀, hδ₀, hsmall⟩ := exists_small_arc φ hρ
  set δ := min δ₀ ρ with hδ
  have hδpos : 0 < δ := lt_min hδ₀ hρ
  set V := ι ⁻¹' inner F with hV
  have hVb : Bornology.IsBounded V := by
    obtain ⟨R, hR⟩ := J.isBounded_inner.subset_ball 0
    refine (Metric.isBounded_closedBall (x := (0 : ℝ)) (r := R + ‖ι 0‖)).subset fun r hr => ?_
    have h3 : ‖ι r‖ < R := mem_ball_zero_iff.mp (hR hr)
    have h4 := norm_sub_le (ι r) (ι 0)
    rw [← dist_eq_norm, hι.dist_eq, Real.dist_eq, sub_zero] at h4
    rw [mem_closedBall, Real.dist_eq, sub_zero]
    linarith
  obtain ⟨N, hN⟩ := hVb.subset_closedBall 0
  let C : Set (ℝ × ℝ) := {x | Ioo x.1 x.2 ⊆ V ∧ x.1 ∉ V ∧ x.2 ∉ V ∧ δ ≤ x.2 - x.1}
  let κ : ℝ × ℝ → ℤ := fun x => ⌊2 * x.1 / δ⌋ + 1
  have hpoint : ∀ x ∈ C, (κ x : ℝ) * δ / 2 ∈ Ioo x.1 x.2 := by
    intro x hx
    have h1 := Int.floor_le (2 * x.1 / δ)
    have h2 := Int.lt_floor_add_one (2 * x.1 / δ)
    have h3 : (⌊2 * x.1 / δ⌋ : ℝ) * δ ≤ 2 * x.1 := by
      rwa [le_div_iff₀ hδpos] at h1
    have h4 : 2 * x.1 < ((⌊2 * x.1 / δ⌋ : ℝ) + 1) * δ := by
      rwa [div_lt_iff₀ hδpos] at h2
    have h5 := hx.2.2.2
    simp only [κ]
    push_cast
    constructor <;> nlinarith
  have hfin : C.Finite := by
    set K : ℤ := ⌈2 * N / δ⌉ + 1 with hK
    refine Set.Finite.of_injOn (f := κ) (t := Icc (-K) K) ?_ ?_ (Set.finite_Icc _ _)
    · intro x hx
      have h1 : (κ x : ℝ) * δ / 2 ∈ V := hx.1 (hpoint x hx)
      have h2 := hN h1
      rw [mem_closedBall, Real.dist_eq, sub_zero] at h2
      have h3 := abs_le.mp h2
      have h4 := Int.le_ceil (2 * N / δ)
      have h5 : 2 * N ≤ (⌈2 * N / δ⌉ : ℝ) * δ := by rwa [div_le_iff₀ hδpos] at h4
      have h6 : (κ x : ℝ) ≤ K := by
        have : (κ x : ℝ) * δ ≤ (K : ℝ) * δ := by
          rw [hK]
          push_cast
          nlinarith [h3.2]
        exact le_of_mul_le_mul_right this hδpos
      have h7 : (-K : ℝ) ≤ κ x := by
        have : (-(K : ℝ)) * δ ≤ (κ x : ℝ) * δ := by
          rw [hK]
          push_cast
          nlinarith [h3.1]
        exact le_of_mul_le_mul_right this hδpos
      exact ⟨by exact_mod_cast h7, by exact_mod_cast h6⟩
    · intro x hx y hy hxy
      have hp := hpoint x hx
      have hp' := hpoint y hy
      rw [show (κ x : ℝ) = κ y by rw [hxy]] at hp
      obtain ⟨h1, h2⟩ := interval_unique hx.1 hy.1 hx.2.1 hx.2.2.1 hy.2.1 hy.2.2.1 hp hp'
      exact Prod.ext h1 h2
  let L : List (ℝ × ℝ) := hfin.toFinset.toList
  have hL : ∀ x, x ∈ L ↔ x ∈ C := fun x => by simp [L]
  have hlt : ∀ x ∈ L, x.1 < x.2 := fun x hx => by
    have := ((hL x).mp hx).2.2.2
    linarith
  have hpair : L.Pairwise (fun x y => Disjoint (Ioo x.1 x.2) (Ioo y.1 y.2)) := by
    refine (hfin.toFinset.nodup_toList).imp_of_mem ?_
    intro x y hx hy hne
    have hx' := (hL x).mp hx
    have hy' := (hL y).mp hy
    refine Set.disjoint_left.mpr fun r h1 h2 => hne ?_
    obtain ⟨h3, h4⟩ := interval_unique hx'.1 hy'.1 hx'.2.1 hx'.2.2.1 hy'.2.1 hy'.2.2.1 h1 h2
    exact Prod.ext h3 h4
  have ht := tree_segments hι L F ⟨φ⟩ hlt hpair
    (fun x hx => ⟨((hL x).mp hx).2.1, ((hL x).mp hx).2.2.1⟩)
    (fun x hx => Or.inl (image_subset_iff.mpr ((hL x).mp hx).1))
  have hanti : ∀ {U W : Set ℂ}, U ⊆ W → W ⊆ inner F → U ⊆ inner F := fun h h' => h.trans h'
  refine (ht.strengthen hanti ⟨φ⟩ Subset.rfl).map ⟨φ⟩ fun G hG hp y₁ hy₁ y₂ hy₂ h1 => ?_
  obtain ⟨ψ⟩ := hG
  by_contra hc
  rw [not_le] at hc
  refine no_cross φ hρ (min_le_right _ _) (fun u hu v hv huv => hsmall u hu v hv
    (lt_of_lt_of_le huv (min_le_left _ _))) hι hℓ hline hℓι hlip
    (isJordanParts ψ).isConnected_inner.isPreconnected hp.1 ?_ hy₁ hy₂ h1 hc
  intro a b hsub ha hb hl r hr hrG
  have hx : (a, b) ∈ L := (hL _).mpr ⟨hsub, ha, hb, hl⟩
  exact Set.disjoint_left.mp (hp.2 _ hx) ⟨r, hr, rfl⟩ hrG
private def lineMap (b : Bool) (t r : ℝ) : ℂ := if b then ⟨t, r⟩ else ⟨r, t⟩
private def lineCoord (b : Bool) (z : ℂ) : ℝ := if b then z.re else z.im
private theorem isometry_lineMap (b : Bool) (t : ℝ) : Isometry (lineMap b t) := by
  refine Isometry.of_dist_eq fun r s => ?_
  cases b
  · simp only [lineMap, Bool.false_eq_true, ite_false]
    exact Complex.dist_of_im_eq (z := ⟨r, t⟩) (w := ⟨s, t⟩) rfl
  · simp only [lineMap, ite_true]
    exact Complex.dist_of_re_eq (z := ⟨t, r⟩) (w := ⟨t, s⟩) rfl
private theorem lineCoord_lip (b : Bool) (t : ℝ) (z : ℂ) (r : ℝ) :
    |lineCoord b z - t| ≤ dist z (lineMap b t r) := by
  rw [dist_eq_norm]
  cases b
  · simpa [lineCoord, lineMap] using Complex.abs_im_le_norm (z - ⟨r, t⟩)
  · simpa [lineCoord, lineMap] using Complex.abs_re_le_norm (z - ⟨t, r⟩)
private theorem tree_lines (ρ : ℝ) (hρ : 0 < ρ) (Ls : List (Bool × ℝ)) :
    ∀ G : Set ℂ, Nonempty (Circle ≃ₜ G) → CutTree (fun U => ∀ p ∈ Ls, ∀ y₁ ∈ U, ∀ y₂ ∈ U,
      lineCoord p.1 y₁ < p.2 - ρ → lineCoord p.1 y₂ ≤ p.2 + ρ) G := by
  induction Ls with
  | nil =>
    intro G _
    exact .leaf (by simp)
  | cons p Ls ih =>
    intro G hG
    obtain ⟨φ⟩ := id hG
    have hc : Continuous (lineCoord p.1) := by
      cases hb : p.1
      · exact Complex.continuous_im
      · exact Complex.continuous_re
    have ht := line_tree (t := p.2) φ hρ (isometry_lineMap p.1 p.2) hc
      (fun z hz => by
        cases hb : p.1
        · simp only [hb, lineCoord, Bool.false_eq_true, ite_false] at hz
          refine ⟨z.re, ?_⟩
          simp only [lineMap, Bool.false_eq_true, ite_false]
          exact Complex.ext rfl hz.symm
        · simp only [hb, lineCoord, ite_true] at hz
          refine ⟨z.im, ?_⟩
          simp only [lineMap, ite_true]
          exact Complex.ext hz.symm rfl)
      (fun r => by
        cases hb : p.1 <;> simp [lineCoord, lineMap])
      (lineCoord_lip p.1 p.2)
    have hbound := ht.bind (P := fun U => ∀ p ∈ Ls, ∀ y₁ ∈ U, ∀ y₂ ∈ U,
      lineCoord p.1 y₁ < p.2 - ρ → lineCoord p.1 y₂ ≤ p.2 + ρ)
      (fun h hq y₁ h1 y₂ h2 => hq y₁ (h h1) y₂ (h h2)) hG ih
    refine hbound.map hG fun H _ hp q hq => ?_
    rcases List.mem_cons.mp hq with rfl | hq
    · exact hp.1
    · exact hp.2 q hq
theorem cutTree_small {F : Set ℂ} (hF : Nonempty (Circle ≃ₜ F)) {ε : ℝ} (hε : 0 < ε) :
    CutTree (fun U => ∀ x ∈ U, ∀ y ∈ U, dist x y < ε) F := by
  classical
  obtain ⟨φ⟩ := id hF
  have J := isJordanParts φ
  obtain ⟨R, hR⟩ := J.isBounded_inner.subset_ball 0
  set η := ε / 8 with hη
  have hηpos : 0 < η := by positivity
  set K : ℤ := ⌈R / η⌉ + 3 with hK
  let Ls : List (Bool × ℝ) := (Finset.Icc (-K) K).toList.flatMap fun k =>
    [(true, (k : ℝ) * η), (false, (k : ℝ) * η)]
  have hLs : ∀ (b : Bool) (k : ℤ), k ∈ Icc (-K) K → (b, (k : ℝ) * η) ∈ Ls := by
    intro b k hk
    refine List.mem_flatMap.mpr ⟨k, by simpa using hk, ?_⟩
    cases b <;> simp
  have ht := tree_lines η hηpos Ls F hF
  refine ((ht.strengthen (Q := fun U => U ⊆ inner F) (fun h h' => h.trans h') hF
    Subset.rfl)).map hF fun G _ hp x hx y hy => ?_
  have hclose : ∀ (b : Bool) (x y : ℂ), x ∈ inner G → y ∈ inner G →
      lineCoord b y - lineCoord b x ≤ 3 * η := by
    intro b x y hx hy
    by_contra hc
    rw [not_le] at hc
    set A := lineCoord b x with hA
    have hxn : ‖x‖ < R := mem_ball_zero_iff.mp (hR (hp.1 hx))
    have hAabs : |A| < R := by
      refine lt_of_le_of_lt ?_ hxn
      cases b
      · exact Complex.abs_im_le_norm x
      · exact Complex.abs_re_le_norm x
    set k : ℤ := ⌊(A + η) / η⌋ + 1 with hkdef
    have h1 := Int.floor_le ((A + η) / η)
    have h2 := Int.lt_floor_add_one ((A + η) / η)
    have h3 : (⌊(A + η) / η⌋ : ℝ) * η ≤ A + η := by rwa [le_div_iff₀ hηpos] at h1
    have h4 : A + η < ((⌊(A + η) / η⌋ : ℝ) + 1) * η := by rwa [div_lt_iff₀ hηpos] at h2
    have hkc : (k : ℝ) = (⌊(A + η) / η⌋ : ℝ) + 1 := by rw [hkdef]; push_cast; ring
    have h5 : A + η < (k : ℝ) * η := by rw [hkc]; exact h4
    have h6 : (k : ℝ) * η ≤ A + 2 * η := by rw [hkc]; nlinarith
    have hRK := Int.le_ceil (R / η)
    have hRK' : R ≤ (⌈R / η⌉ : ℝ) * η := by rwa [div_le_iff₀ hηpos] at hRK
    have hKη : (K : ℝ) * η = (⌈R / η⌉ : ℝ) * η + 3 * η := by rw [hK]; push_cast; ring
    have hAb := abs_lt.mp hAabs
    have hkU : k ≤ K := by
      have : (k : ℝ) * η ≤ (K : ℝ) * η := by rw [hKη]; linarith [hAb.2]
      exact_mod_cast le_of_mul_le_mul_right this hηpos
    have hkL : -K ≤ k := by
      have : (-(K : ℝ)) * η ≤ (k : ℝ) * η := by
        have : (-(K : ℝ)) * η = -((K : ℝ) * η) := by ring
        rw [this, hKη]
        linarith [hAb.1]
      exact_mod_cast le_of_mul_le_mul_right this hηpos
    have hkey := hp.2 (b, (k : ℝ) * η) (hLs b k ⟨hkL, hkU⟩) x hx y hy (by simp only; linarith)
    simp only at hkey
    linarith
  have hre : |x.re - y.re| ≤ 3 * η := abs_le.mpr ⟨by
    have := hclose true x y hx hy
    simp only [lineCoord, ite_true] at this
    linarith, by
    have := hclose true y x hy hx
    simp only [lineCoord, ite_true] at this
    linarith⟩
  have him : |x.im - y.im| ≤ 3 * η := abs_le.mpr ⟨by
    have := hclose false x y hx hy
    simp only [lineCoord, Bool.false_eq_true, ite_false] at this
    linarith, by
    have := hclose false y x hy hx
    simp only [lineCoord, Bool.false_eq_true, ite_false] at this
    linarith⟩
  rw [dist_eq_norm]
  have hn := Complex.norm_le_abs_re_add_abs_im (x - y)
  simp only [Complex.sub_re, Complex.sub_im] at hn
  rw [hη] at hre him
  linarith
end
end
section
open Set Topology Metric
section
def BdMatch (F F' : Set ℂ) (h k : ℂ → ℂ) : Prop :=
  MapsTo h F F' ∧ MapsTo k F' F ∧ LeftInvOn k h F ∧ RightInvOn k h F' ∧
    ContinuousOn h F ∧ ContinuousOn k F'
theorem BdMatch.symm {F F' : Set ℂ} {h k : ℂ → ℂ} (m : BdMatch F F' h k) : BdMatch F' F k h :=
  ⟨m.2.1, m.1, m.2.2.2.1, m.2.2.1, m.2.2.2.2.2, m.2.2.2.2.1⟩
theorem BdMatch.congr {F F' : Set ℂ} {h k h' k' : ℂ → ℂ} (m : BdMatch F F' h k) (e : EqOn h' h F)
    (e' : EqOn k' k F') : BdMatch F F' h' k' := by
  obtain ⟨m1, m2, m3, m4, m5, m6⟩ := m
  refine ⟨fun x hx => e hx ▸ m1 hx, fun x hx => e' hx ▸ m2 hx, ?_, ?_, m5.congr e, m6.congr e'⟩
  · intro x hx
    show k' (h' x) = x
    rw [e hx, e' (m1 hx)]
    exact m3 hx
  · intro x hx
    show h' (k' x) = x
    rw [e' hx, e (m2 hx)]
    exact m4 hx
theorem IsArcMap.exists_inv {e : unitInterval → ℂ} (he : IsArcMap e) :
    ∃ ι : ℂ → unitInterval, (∀ t, ι (e t) = t) ∧ ContinuousOn ι (range e) := by
  classical
  have hemb := (he.1.isClosedEmbedding he.2).isEmbedding
  let E := hemb.toHomeomorph
  refine ⟨fun z => if hz : z ∈ range e then E.symm ⟨z, hz⟩ else 0, fun t => ?_, ?_⟩
  · have hm : e t ∈ range e := ⟨t, rfl⟩
    simp only [hm, dite_true]
    exact E.symm_apply_apply t
  · rw [continuousOn_iff_continuous_domRestrict]
    have : (range e).domRestrict (fun z => if hz : z ∈ range e then E.symm ⟨z, hz⟩ else 0) =
        fun z : range e => E.symm z := by
      ext z
      simp [Set.domRestrict, z.2]
    rw [this]
    exact E.symm.continuous
theorem bdMatch_of_arcs {c e c' e' : unitInterval → ℂ} (hc : IsArcMap c) (he : IsArcMap e) (hc' : IsArcMap c')
    (he' : IsArcMap e') {h k : ℂ → ℂ} (h1 : ∀ s, h (c s) = c' s) (h2 : ∀ s, h (e s) = e' s)
    (k1 : ∀ s, k (c' s) = c s) (k2 : ∀ s, k (e' s) = e s) :
    BdMatch (range c ∪ range e) (range c' ∪ range e') h k := by
  have hclosed : ∀ {d : unitInterval → ℂ}, IsArcMap d → IsClosed (range d) := fun hd =>
    (isCompact_range hd.1).isClosed
  have hcont : ∀ {d d' : unitInterval → ℂ} {f : ℂ → ℂ}, IsArcMap d → IsArcMap d' → (∀ s, f (d s) = d' s) →
      ContinuousOn f (range d) := by
    intro d d' f hd hd' hf
    obtain ⟨ι, hι, hιc⟩ := hd.exists_inv
    refine (hd'.1.comp_continuousOn hιc).congr ?_
    rintro _ ⟨s, rfl⟩
    change f (d s) = d' (ι (d s))
    rw [hι, hf]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ (⟨s, rfl⟩ | ⟨s, rfl⟩)
    · exact Or.inl ⟨s, (h1 s).symm⟩
    · exact Or.inr ⟨s, (h2 s).symm⟩
  · rintro _ (⟨s, rfl⟩ | ⟨s, rfl⟩)
    · exact Or.inl ⟨s, (k1 s).symm⟩
    · exact Or.inr ⟨s, (k2 s).symm⟩
  · rintro _ (⟨s, rfl⟩ | ⟨s, rfl⟩)
    · show k (h (c s)) = c s
      rw [h1, k1]
    · show k (h (e s)) = e s
      rw [h2, k2]
  · rintro _ (⟨s, rfl⟩ | ⟨s, rfl⟩)
    · show h (k (c' s)) = c' s
      rw [k1, h1]
    · show h (k (e' s)) = e' s
      rw [k2, h2]
  · exact (hcont hc hc' h1).union_of_isClosed (hcont he he' h2) (hclosed hc) (hclosed he)
  · exact (hcont hc' hc k1).union_of_isClosed (hcont he' he k2) (hclosed hc') (hclosed he')
structure IsPairing (F₀ F₀' : Set ℂ) (h₀ k₀ : ℂ → ℂ) (S : Set (Set ℂ × Set ℂ)) (h k : ℂ → ℂ) :
    Prop where
  fin : S.Finite
  oarc : ∀ q ∈ S, Nonempty (Circle ≃ₜ q.1)
  oarc' : ∀ q ∈ S, Nonempty (Circle ≃ₜ q.2)
  bd : ∀ q ∈ S, BdMatch q.1 q.2 h k
  cov : ⋃ q ∈ S, closedInner q.1 = closedInner F₀
  cov' : ⋃ q ∈ S, closedInner q.2 = closedInner F₀'
  meet : ∀ q ∈ S, ∀ q' ∈ S, q ≠ q' → closedInner q.1 ∩ closedInner q'.1 ⊆ q.1 ∩ q'.1
  meet' : ∀ q ∈ S, ∀ q' ∈ S, q ≠ q' → closedInner q.2 ∩ closedInner q'.2 ⊆ q.2 ∩ q'.2
  top : ∀ q ∈ S, closedInner q.1 ∩ F₀ ⊆ q.1
  top' : ∀ q ∈ S, closedInner q.2 ∩ F₀' ⊆ q.2
  ext : EqOn h h₀ F₀
  ext' : EqOn k k₀ F₀'
variable {F₀ F₀' : Set ℂ} {h₀ k₀ : ℂ → ℂ} {S : Set (Set ℂ × Set ℂ)} {h k : ℂ → ℂ}
theorem IsPairing.swap (P : IsPairing F₀ F₀' h₀ k₀ S h k) :
    IsPairing F₀' F₀ k₀ h₀ (Prod.swap '' S) k h := by
  refine ⟨P.fin.image _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, P.ext', P.ext⟩
  · rintro _ ⟨q, hq, rfl⟩
    exact P.oarc' q hq
  · rintro _ ⟨q, hq, rfl⟩
    exact P.oarc q hq
  · rintro _ ⟨q, hq, rfl⟩
    exact (P.bd q hq).symm
  · rw [biUnion_image]
    exact P.cov'
  · rw [biUnion_image]
    exact P.cov
  · rintro _ ⟨q, hq, rfl⟩ _ ⟨q', hq', rfl⟩ hne
    exact P.meet' q hq q' hq' fun e => hne (e ▸ rfl)
  · rintro _ ⟨q, hq, rfl⟩ _ ⟨q', hq', rfl⟩ hne
    exact P.meet q hq q' hq' fun e => hne (e ▸ rfl)
  · rintro _ ⟨q, hq, rfl⟩
    exact P.top' q hq
  · rintro _ ⟨q, hq, rfl⟩
    exact P.top q hq
theorem IsCut.closedInner_facts {F : Set ℂ} {a b e : unitInterval → ℂ} (c : IsCut F a b e)
    (J : IsJordanParts F) :
    closedInner (side a e) ∪ closedInner (side b e) = closedInner F ∧
    closedInner (side a e) ⊆ closedInner F ∧ closedInner (side b e) ⊆ closedInner F ∧
    closedInner (side a e) ∩ closedInner (side b e) ⊆ range e ∧
    closedInner (side a e) ∩ F ⊆ range a ∧ closedInner (side b e) ∩ F ⊆ range b := by
  have T := c.isTheta J
  have hrange : range e ⊆ closedInner F := by
    rintro _ ⟨t, rfl⟩
    by_cases h0 : t = 0
    · exact Or.inr (by rw [h0, ← c.a_zero]; exact c.a_mem 0)
    · by_cases h1 : t = 1
      · exact Or.inr (by rw [h1, ← c.a_one]; exact c.a_mem 1)
      · exact Or.inl (c.inside t h0 h1)
  have hsub : ∀ {d : unitInterval → ℂ}, (range d ⊆ F) → inner (side d e) ⊆ inner F →
      closedInner (side d e) ⊆ closedInner F := by
    intro d hd hin z hz
    rcases hz with hz | hz | hz
    · exact Or.inl (hin hz)
    · exact Or.inr (hd hz)
    · exact hrange hz
  have ha : range a ⊆ F := by rintro _ ⟨s, rfl⟩; exact c.a_mem s
  have hb : range b ⊆ F := by rintro _ ⟨s, rfl⟩; exact c.b_mem s
  have h1 := hsub ha T.inner_subset₁
  have h2 := hsub hb T.symm.inner_subset₁
  have hnotF : ∀ {d : unitInterval → ℂ} {z : ℂ}, z ∈ closedInner (side d e) → z ∈ F → z ∉ inner (side d e) →
      z ∈ range d ∨ z ∈ range e := fun hz _ hn => hz.resolve_left hn
  refine ⟨?_, h1, h2, ?_, ?_, ?_⟩
  · refine Subset.antisymm (union_subset h1 h2) ?_
    intro z hz
    by_cases hze : z ∈ range e
    · exact Or.inl (Or.inr (Or.inr hze))
    rcases hz with hz | hz
    · have hmem : z ∈ inner F \ range e := ⟨hz, hze⟩
      rw [T.inner_sdiff] at hmem
      rcases hmem with h' | h'
      · exact Or.inl (Or.inl h')
      · exact Or.inr (Or.inl h')
    · rw [← c.union] at hz
      rcases hz with h' | h'
      · exact Or.inl (Or.inr (Or.inl h'))
      · exact Or.inr (Or.inr (Or.inl h'))
  · rintro z ⟨hz1, hz2⟩
    rcases hz1 with hz1 | hz1 | hz1
    · rcases hz2 with hz2 | hz2 | hz2
      · exact absurd hz2 (Set.disjoint_left.mp T.disjoint_inner hz1)
      · exact absurd (hb hz2) (Set.disjoint_left.mp T.inner_disjoint_F hz1)
      · exact absurd (Or.inr hz2) hz1.1
    · rcases hz2 with hz2 | hz2 | hz2
      · exact absurd (ha hz1) (Set.disjoint_left.mp T.symm.inner_disjoint_F hz2)
      · rcases c.meet _ _ (show a (Classical.choose hz1) = b (Classical.choose hz2) by
          rw [Classical.choose_spec hz1, Classical.choose_spec hz2]) with ⟨h3, -⟩ | ⟨h3, -⟩
        · refine ⟨0, ?_⟩
          rw [← c.a_zero, ← h3, Classical.choose_spec hz1]
        · refine ⟨1, ?_⟩
          rw [← c.a_one, ← h3, Classical.choose_spec hz1]
      · exact hz2
    · exact hz1
  · rintro z ⟨hz1, hzF⟩
    rcases hz1 with hz1 | hz1 | hz1
    · exact absurd hzF (Set.disjoint_left.mp T.inner_disjoint_F hz1)
    · exact hz1
    · obtain ⟨t, rfl⟩ := hz1
      by_cases h0 : t = 0
      · exact ⟨0, by rw [h0, c.a_zero]⟩
      · by_cases h3 : t = 1
        · exact ⟨1, by rw [h3, c.a_one]⟩
        · exact absurd hzF (c.e_notMem h0 h3)
  · rintro z ⟨hz1, hzF⟩
    rcases hz1 with hz1 | hz1 | hz1
    · exact absurd hzF (Set.disjoint_left.mp T.symm.inner_disjoint_F hz1)
    · exact hz1
    · obtain ⟨t, rfl⟩ := hz1
      by_cases h0 : t = 0
      · exact ⟨0, by rw [h0, c.b_zero]⟩
      · by_cases h3 : t = 1
        · exact ⟨1, by rw [h3, c.b_one]⟩
        · exact absurd hzF (c.e_notMem h0 h3)
theorem IsCut.meet_side {F : Set ℂ} {a b e : unitInterval → ℂ} (c : IsCut F a b e) (J : IsJordanParts F)
    {G : Set ℂ} (hG : closedInner F ∩ closedInner G ⊆ F ∩ G) :
    closedInner (side a e) ∩ closedInner G ⊆ side a e ∩ G := by
  obtain ⟨-, h1, -, -, h5, -⟩ := c.closedInner_facts J
  rintro z ⟨hz1, hz2⟩
  have hz := hG ⟨h1 hz1, hz2⟩
  exact ⟨Or.inl (h5 ⟨hz1, hz.1⟩), hz.2⟩
theorem IsCut.meet_sides {F : Set ℂ} {a b e : unitInterval → ℂ} (c : IsCut F a b e) (J : IsJordanParts F) :
    closedInner (side a e) ∩ closedInner (side b e) ⊆ side a e ∩ side b e := by
  obtain ⟨-, -, -, h4, -, -⟩ := c.closedInner_facts J
  exact fun z hz => ⟨Or.inr (h4 hz), Or.inr (h4 hz)⟩
theorem IsCut.mem_range_of_mem {F : Set ℂ} {a b e : unitInterval → ℂ} (c : IsCut F a b e) {z : ℂ} (hz : z ∈ F)
    (he : z ∈ range e) : z = e 0 ∨ z = e 1 := by
  obtain ⟨t, rfl⟩ := he
  by_cases h0 : t = 0
  · left
    rw [h0]
  · by_cases h1 : t = 1
    · right
      rw [h1]
    · exact absurd hz (c.e_notMem h0 h1)
theorem IsPairing.cut (P : IsPairing F₀ F₀' h₀ k₀ S h k) {F F' : Set ℂ} (hq : (F, F') ∈ S)
    {a b e : unitInterval → ℂ} (c : IsCut F a b e) :
    ∃ (e' : unitInterval → ℂ) (h' k' : ℂ → ℂ), IsPairing F₀ F₀' h₀ k₀
      (insert (side a e, side (h ∘ a) e') (insert (side b e, side (h ∘ b) e') (S \ {(F, F')})))
      h' k' ∧
      closedInner (side (h ∘ a) e') ⊆ closedInner F' ∧ closedInner (side (h ∘ b) e') ⊆
          closedInner F' ∧
      (side a e, side (h ∘ a) e') ≠ (side b e, side (h ∘ b) e') ∧
      (side a e, side (h ∘ a) e') ∉ S \ {(F, F')} ∧ (side b e, side (h ∘ b) e') ∉ S \ {(F, F')} :=
          by
  classical
  obtain ⟨m1, m2, m3, m4, m5, m6⟩ := P.bd _ hq
  obtain ⟨φ⟩ := P.oarc _ hq
  obtain ⟨φ'⟩ := P.oarc' _ hq
  simp only at m1 m2 m3 m4 m5 m6 φ φ'
  have J := isJordanParts φ
  have J' := isJordanParts φ'
  have harc : ∀ {d : unitInterval → ℂ}, IsArcMap d → (∀ s, d s ∈ F) → IsArcMap (h ∘ d) := by
    intro d hd hmem
    refine ⟨m5.comp_continuous hd.1 hmem, fun s s' he => hd.2 ?_⟩
    have := congrArg k he
    simp only [Function.comp] at this
    rwa [m3 (hmem s), m3 (hmem s')] at this
  have hae : ∀ s, a s ∈ F := c.a_mem
  have hbe : ∀ s, b s ∈ F := c.b_mem
  have he0 : e 0 ∈ F := c.a_zero ▸ hae 0
  have he1 : e 1 ∈ F := c.a_one ▸ hae 1
  have hne' : h (e 0) ≠ h (e 1) := fun he => c.ne (by
    have := congrArg k he
    rwa [m3 he0, m3 he1] at this)
  obtain ⟨x', hx'⟩ := J'.isConnected_inner.nonempty
  have hx'F : x' ∉ F' := hx'.1
  obtain ⟨e', he'c, he'i, he'0, he'1, he'in⟩ := exists_crossCut φ' hx'F (m1 he0) (m1 he1) hne'
  have he'inner : ∀ t, t ≠ 0 → t ≠ 1 → e' t ∈ inner F' := fun t h0 h1 =>
    J'.subset_inner isPreconnected_connectedComponentIn
      (Set.disjoint_left.mpr fun z hz hzF => connectedComponentIn_subset F'ᶜ x' hz hzF)
      ⟨x', mem_connectedComponentIn hx'F, hx'⟩ (he'in t h0 h1)
  have he'arc : IsArcMap e' := ⟨he'c, he'i⟩
  have c' : IsCut F' (h ∘ a) (h ∘ b) e' := by
    refine ⟨harc c.arc_a hae, harc c.arc_b hbe, he'arc, ?_, ?_, ?_, ?_, ?_, ?_, ?_, he'inner⟩
    · simp only [Function.comp, c.a_zero, he'0]
    · simp only [Function.comp, c.a_one, he'1]
    · simp only [Function.comp, c.b_zero, he'0]
    · simp only [Function.comp, c.b_one, he'1]
    · rw [he'0, he'1]
      exact hne'
    · ext w
      constructor
      · rintro (⟨s, rfl⟩ | ⟨s, rfl⟩)
        · exact m1 (hae s)
        · exact m1 (hbe s)
      · intro hw
        have hkw : k w ∈ F := m2 hw
        rw [← c.union] at hkw
        rcases hkw with ⟨s, hs⟩ | ⟨s, hs⟩
        · exact Or.inl ⟨s, by simp only [Function.comp, hs]; exact m4 hw⟩
        · exact Or.inr ⟨s, by simp only [Function.comp, hs]; exact m4 hw⟩
    · intro s t hst
      refine c.meet s t ?_
      have := congrArg k hst
      simp only [Function.comp] at this
      rwa [m3 (hae s), m3 (hbe t)] at this
  obtain ⟨ι, hι, -⟩ := c.arc_e.exists_inv
  obtain ⟨ι', hι', -⟩ := he'arc.exists_inv
  let H : ℂ → ℂ := fun z => if z ∈ range e then e' (ι z) else h z
  let K : ℂ → ℂ := fun w => if w ∈ range e' then e (ι' w) else k w
  have Hrange : ∀ t, H (e t) = e' t := fun t => by
    have : e t ∈ range e := ⟨t, rfl⟩
    simp only [H, this, ite_true, hι]
  have Krange : ∀ t, K (e' t) = e t := fun t => by
    have : e' t ∈ range e' := ⟨t, rfl⟩
    simp only [K, this, ite_true, hι']
  have HF : EqOn H h F := by
    intro z hz
    by_cases hze : z ∈ range e
    · rcases c.mem_range_of_mem hz hze with rfl | rfl
      · rw [Hrange, he'0]
      · rw [Hrange, he'1]
    · simp only [H, hze, ite_false]
  have KF : EqOn K k F' := by
    intro w hw
    by_cases hwe : w ∈ range e'
    · rcases c'.mem_range_of_mem hw hwe with rfl | rfl
      · rw [Krange, he'0, m3 he0]
      · rw [Krange, he'1, m3 he1]
    · simp only [K, hwe, ite_false]
  have hbdside : ∀ {d d' : unitInterval → ℂ}, IsArcMap d → (∀ s, d s ∈ F) → d' = h ∘ d →
      BdMatch (side d e) (side d' e') H K := by
    rintro d _ hd hmem rfl
    refine bdMatch_of_arcs hd c.arc_e (harc hd hmem) he'arc (fun s => HF (hmem s)) Hrange
      (fun s => ?_) Krange
    change K (h (d s)) = d s
    rw [KF (m1 (hmem s))]
    exact m3 (hmem s)
  have hrangesub : range e ⊆ closedInner F := by
    obtain ⟨-, h1, -, -, -, -⟩ := c.closedInner_facts J
    exact fun z hz => h1 (Or.inr (Or.inr hz))
  have hrangesub' : range e' ⊆ closedInner F' := by
    obtain ⟨-, h1, -, -, -, -⟩ := c'.closedInner_facts J'
    exact fun z hz => h1 (Or.inr (Or.inr hz))
  have hother : ∀ {G : Set ℂ}, closedInner F ∩ G ⊆ F → EqOn H h G := by
    intro G hG z hz
    by_cases hze : z ∈ range e
    · exact HF (hG ⟨hrangesub hze, hz⟩)
    · simp only [H, hze, ite_false]
  have hother' : ∀ {G : Set ℂ}, closedInner F' ∩ G ⊆ F' → EqOn K k G := by
    intro G hG z hz
    by_cases hze : z ∈ range e'
    · exact KF (hG ⟨hrangesub' hze, hz⟩)
    · simp only [K, hze, ite_false]
  have hp1 : (F, F').1 = F := rfl
  have hsubq : ∀ q ∈ S \ {(F, F')}, closedInner F ∩ closedInner q.1 ⊆ F ∩ q.1 ∧
      closedInner F' ∩ closedInner q.2 ⊆ F' ∩ q.2 := by
    rintro q ⟨hqS, hne⟩
    have hne' : (F, F') ≠ q := fun he => hne he.symm
    exact ⟨P.meet _ hq q hqS hne', P.meet' _ hq q hqS hne'⟩
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := c.closedInner_facts J
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := c'.closedInner_facts J'
  have T := c.isTheta J
  obtain ⟨z₁, hz₁⟩ := T.parts₁.isConnected_inner.nonempty
  obtain ⟨z₂, hz₂⟩ := T.parts₂.isConnected_inner.nonempty
  refine ⟨e', H, K, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, g2, g3, ?_, ?_, ?_⟩
  · exact ((P.fin.subset sdiff_subset).insert _).insert _
  · rintro q (rfl | rfl | hq')
    · exact c.oArc_side
    · exact c.symm.oArc_side
    · exact P.oarc q hq'.1
  · rintro q (rfl | rfl | hq')
    · exact c'.oArc_side
    · exact c'.symm.oArc_side
    · exact P.oarc' q hq'.1
  · rintro q (rfl | rfl | hq')
    · exact hbdside c.arc_a hae rfl
    · exact hbdside c.arc_b hbe rfl
    · have hs := hsubq q hq'
      have hz1 : ∀ {G : Set ℂ} {Z : Set ℂ}, closedInner F ∩ closedInner Z ⊆ F ∩ Z → G ⊆ Z →
          closedInner F ∩ G ⊆ F := by
        intro G Z h1 h2 z hz
        exact (h1 ⟨hz.1, Or.inr (h2 hz.2)⟩).1
      have h3 : closedInner F ∩ q.1 ⊆ F := fun z hz => (hs.1 ⟨hz.1, Or.inr hz.2⟩).1
      have h4 : closedInner F' ∩ q.2 ⊆ F' := fun z hz => (hs.2 ⟨hz.1, Or.inr hz.2⟩).1
      exact (P.bd q hq'.1).congr (hother h3) (hother' h4)
  · refine Subset.antisymm ?_ ?_
    · refine iUnion₂_subset ?_
      rintro q (rfl | rfl | hq')
      · exact f2.trans (subset_iUnion₂_of_subset _ hq Subset.rfl |>.trans P.cov.subset)
      · exact f3.trans (subset_iUnion₂_of_subset _ hq Subset.rfl |>.trans P.cov.subset)
      · exact (subset_iUnion₂_of_subset q hq'.1 Subset.rfl).trans P.cov.subset
    · rw [← P.cov]
      refine iUnion₂_subset fun q hqS => ?_
      by_cases heq : q = (F, F')
      · subst heq
        intro z hz
        have hz' : z ∈ closedInner (side a e) ∪ closedInner (side b e) := f1 ▸ hz
        rcases hz' with h' | h'
        · exact mem_iUnion₂.mpr ⟨_, Or.inl rfl, h'⟩
        · exact mem_iUnion₂.mpr ⟨_, Or.inr (Or.inl rfl), h'⟩
      · exact subset_iUnion₂_of_subset q (Or.inr (Or.inr ⟨hqS, heq⟩)) Subset.rfl
  · refine Subset.antisymm ?_ ?_
    · refine iUnion₂_subset ?_
      rintro q (rfl | rfl | hq')
      · exact g2.trans (subset_iUnion₂_of_subset _ hq Subset.rfl |>.trans P.cov'.subset)
      · exact g3.trans (subset_iUnion₂_of_subset _ hq Subset.rfl |>.trans P.cov'.subset)
      · exact (subset_iUnion₂_of_subset q hq'.1 Subset.rfl).trans P.cov'.subset
    · rw [← P.cov']
      refine iUnion₂_subset fun q hqS => ?_
      by_cases heq : q = (F, F')
      · subst heq
        intro z hz
        have hz' : z ∈ closedInner (side (h ∘ a) e') ∪ closedInner (side (h ∘ b) e') := g1 ▸ hz
        rcases hz' with h' | h'
        · exact mem_iUnion₂.mpr ⟨_, Or.inl rfl, h'⟩
        · exact mem_iUnion₂.mpr ⟨_, Or.inr (Or.inl rfl), h'⟩
      · exact subset_iUnion₂_of_subset q (Or.inr (Or.inr ⟨hqS, heq⟩)) Subset.rfl
  · rintro q (rfl | rfl | hq1) q' (rfl | rfl | hq2) hne
    · exact absurd rfl hne
    · exact c.meet_sides J
    · exact c.meet_side J (hsubq _ hq2).1
    · rw [inter_comm, inter_comm (side b e)]
      exact c.meet_sides J
    · exact absurd rfl hne
    · exact c.symm.meet_side J (hsubq _ hq2).1
    · rw [inter_comm, inter_comm q.1]
      exact c.meet_side J (hsubq _ hq1).1
    · rw [inter_comm, inter_comm q.1]
      exact c.symm.meet_side J (hsubq _ hq1).1
    · exact P.meet q hq1.1 q' hq2.1 hne
  · rintro q (rfl | rfl | hq1) q' (rfl | rfl | hq2) hne
    · exact absurd rfl hne
    · exact c'.meet_sides J'
    · exact c'.meet_side J' (hsubq _ hq2).2
    · rw [inter_comm, inter_comm (side (h ∘ b) e')]
      exact c'.meet_sides J'
    · exact absurd rfl hne
    · exact c'.symm.meet_side J' (hsubq _ hq2).2
    · rw [inter_comm, inter_comm q.2]
      exact c'.meet_side J' (hsubq _ hq1).2
    · rw [inter_comm, inter_comm q.2]
      exact c'.symm.meet_side J' (hsubq _ hq1).2
    · exact P.meet' q hq1.1 q' hq2.1 hne
  · rintro q (rfl | rfl | hq') z ⟨hz1, hz2⟩
    · exact Or.inl (f5 ⟨hz1, P.top _ hq ⟨f2 hz1, hz2⟩⟩)
    · exact Or.inl (f6 ⟨hz1, P.top _ hq ⟨f3 hz1, hz2⟩⟩)
    · exact P.top q hq'.1 ⟨hz1, hz2⟩
  · rintro q (rfl | rfl | hq') z ⟨hz1, hz2⟩
    · exact Or.inl (g5 ⟨hz1, P.top' _ hq ⟨g2 hz1, hz2⟩⟩)
    · exact Or.inl (g6 ⟨hz1, P.top' _ hq ⟨g3 hz1, hz2⟩⟩)
    · exact P.top' q hq'.1 ⟨hz1, hz2⟩
  · refine (hother fun z hz => ?_).trans P.ext
    exact P.top _ hq ⟨hz.1, hz.2⟩
  · refine (hother' fun z hz => ?_).trans P.ext'
    exact P.top' _ hq ⟨hz.1, hz.2⟩
  · intro he
    have h1 : side a e = side b e := congrArg Prod.fst he
    have hin : z₁ ∈ inner (side b e) := h1 ▸ hz₁
    exact Set.disjoint_left.mp T.disjoint_inner hz₁ hin
  · rintro ⟨hqS, hne⟩
    have hs := hsubq _ ⟨hqS, hne⟩
    have hz := hs.1 ⟨f2 (Or.inl hz₁), Or.inl hz₁⟩
    exact Set.disjoint_left.mp T.inner_disjoint_F hz₁ hz.1
  · rintro ⟨hqS, hne⟩
    have hs := hsubq _ ⟨hqS, hne⟩
    have hz := hs.1 ⟨f3 (Or.inl hz₂), Or.inl hz₂⟩
    exact Set.disjoint_left.mp T.symm.inner_disjoint_F hz₂ hz.1
end
section
variable {F₀ F₀' : Set ℂ} {h₀ k₀ : ℂ → ℂ}
def Refines (S' S : Set (Set ℂ × Set ℂ)) : Prop :=
  ∀ q ∈ S', ∃ r ∈ S, closedInner q.1 ⊆ closedInner r.1 ∧ closedInner q.2 ⊆ closedInner r.2
theorem Refines.trans {S₁ S₂ S₃ : Set (Set ℂ × Set ℂ)} (h : Refines S₁ S₂) (h' : Refines S₂ S₃) :
    Refines S₁ S₃ := by
  intro q hq
  obtain ⟨r, hr, h1, h2⟩ := h q hq
  obtain ⟨s, hs, h3, h4⟩ := h' r hr
  exact ⟨s, hs, h1.trans h3, h2.trans h4⟩
theorem Refines.refl (S : Set (Set ℂ × Set ℂ)) : Refines S S :=
  fun q hq => ⟨q, hq, Subset.rfl, Subset.rfl⟩
theorem Refines.swap {S' S : Set (Set ℂ × Set ℂ)} (h : Refines S' S) :
    Refines (Prod.swap '' S') (Prod.swap '' S) := by
  rintro _ ⟨q, hq, rfl⟩
  obtain ⟨r, hr, h1, h2⟩ := h q hq
  exact ⟨_, ⟨r, hr, rfl⟩, h2, h1⟩
theorem IsPairing.refine {P : Set ℂ → Prop} {F : Set ℂ} (ht : CutTree P F) :
    ∀ {S : Set (Set ℂ × Set ℂ)} {h k : ℂ → ℂ}, IsPairing F₀ F₀' h₀ k₀ S h k → ∀ {F' : Set ℂ},
      (F, F') ∈ S → ∃ (S' : Set (Set ℂ × Set ℂ)) (h' k' : ℂ → ℂ), IsPairing F₀ F₀' h₀ k₀ S' h' k' ∧
        (∀ q ∈ S, q ≠ (F, F') → q ∈ S') ∧
        ∀ q ∈ S', (q ∈ S ∧ q ≠ (F, F')) ∨
          (P (inner q.1) ∧ closedInner q.1 ⊆ closedInner F ∧ closedInner q.2 ⊆ closedInner F') := by
  induction ht with
  | @leaf F hp =>
    intro S h k P' F' hq
    refine ⟨S, h, k, P', fun q hq' _ => hq', fun q hq' => ?_⟩
    by_cases he : q = (F, F')
    · subst he
      exact Or.inr ⟨hp, Subset.rfl, Subset.rfl⟩
    · exact Or.inl ⟨hq', he⟩
  | @node F a b e c _ _ ih₁ ih₂ =>
    intro S h k P' F' hq
    obtain ⟨φ⟩ := P'.oarc _ hq
    have J := isJordanParts φ
    obtain ⟨e', h₁, k₁, P₁, g2, g3, hne, hn1, hn2⟩ := P'.cut hq c
    obtain ⟨-, f2, f3, -, -, -⟩ := c.closedInner_facts J
    obtain ⟨S₂, h₂, k₂, P₂, h21, h22⟩ := ih₁ P₁ (Or.inl rfl)
    have hb₂ : (side b e, side (h ∘ b) e') ∈ S₂ := h21 _ (Or.inr (Or.inl rfl)) (Ne.symm hne)
    obtain ⟨S₃, h₃, k₃, P₃, h31, h32⟩ := ih₂ P₂ hb₂
    refine ⟨S₃, h₃, k₃, P₃, ?_, ?_⟩
    · intro q hqS hqne
      have hq1 : q ∈ S \ {(F, F')} := ⟨hqS, hqne⟩
      refine h31 q (h21 q (Or.inr (Or.inr hq1)) fun he => hn1 (he ▸ hq1)) fun he => hn2 (he ▸ hq1)
    · intro q hqS
      rcases h32 q hqS with ⟨hq2, hne2⟩ | ⟨hp, h1, h2⟩
      · rcases h22 q hq2 with ⟨hq1, hne1⟩ | ⟨hp, h1, h2⟩
        · rcases hq1 with he | he | he
          · exact absurd he hne1
          · exact absurd he hne2
          · exact Or.inl he
        · exact Or.inr ⟨hp, h1.trans f2, h2.trans g2⟩
      · exact Or.inr ⟨hp, h1.trans f3, h2.trans g3⟩
private theorem IsPairing.make_small_aux {ε : ℝ} (hε : 0 < ε) {T : Set (Set ℂ × Set ℂ)}
    (hT : T.Finite) : ∀ {S : Set (Set ℂ × Set ℂ)} {h k : ℂ → ℂ}, IsPairing F₀ F₀' h₀ k₀ S h k →
      T ⊆ S → ∃ (S' : Set (Set ℂ × Set ℂ)) (h' k' : ℂ → ℂ), IsPairing F₀ F₀' h₀ k₀ S' h' k' ∧
        Refines S' S ∧ ∀ q ∈ S', q ∈ S \ T ∨ ∀ x ∈ inner q.1, ∀ y ∈ inner q.1, dist x y < ε := by
  induction T, hT using Set.Finite.induction_on with
  | empty =>
    intro S h k P _
    exact ⟨S, h, k, P, Refines.refl S, fun q hq => Or.inl ⟨hq, fun h => h⟩⟩
  | @insert p T hpT _ ih =>
    intro S h k P hsub
    have hpS : p ∈ S := hsub (mem_insert _ _)
    have hpS' : (p.1, p.2) ∈ S := hpS
    obtain ⟨S₁, h₁, k₁, P₁, h1, h2⟩ := P.refine (cutTree_small (P.oarc p hpS) hε) hpS'
    have hTS₁ : T ⊆ S₁ := fun q hq => h1 q (hsub (mem_insert_of_mem _ hq))
      (fun he => hpT (by
        have he' : q = p := he
        exact he' ▸ hq))
    obtain ⟨S₂, h₂, k₂, P₂, h3, h4⟩ := ih P₁ hTS₁
    refine ⟨S₂, h₂, k₂, P₂, h3.trans ?_, fun q hq => ?_⟩
    · intro q hq
      rcases h2 q hq with ⟨hqS, -⟩ | ⟨-, h5, h6⟩
      · exact ⟨q, hqS, Subset.rfl, Subset.rfl⟩
      · exact ⟨p, hpS, h5, h6⟩
    · rcases h4 q hq with ⟨hq1, hq2⟩ | hsm
      · rcases h2 q hq1 with ⟨hqS, hne⟩ | ⟨hp, -, -⟩
        · left
          refine ⟨hqS, ?_⟩
          rintro (he | he)
          · exact hne he
          · exact hq2 he
        · exact Or.inr hp
      · exact Or.inr hsm
private theorem dist_le_of_closure {U : Set ℂ} {ε : ℝ} (hU : ∀ x ∈ U, ∀ y ∈ U, dist x y < ε)
    {x y : ℂ} (hx : x ∈ closure U) (hy : y ∈ closure U) : dist x y ≤ ε := by
  refine le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨x', hx', h1⟩ := Metric.mem_closure_iff.mp hx (η / 2) (half_pos hη)
  obtain ⟨y', hy', h2⟩ := Metric.mem_closure_iff.mp hy (η / 2) (half_pos hη)
  have h3 := hU x' hx' y' hy'
  have h4 := dist_triangle x x' y
  have h5 := dist_triangle x' y' y
  rw [dist_comm y' y] at h5
  linarith
def Mesh (ε : ℝ) (S : Set (Set ℂ × Set ℂ)) : Prop :=
  ∀ q ∈ S, (∀ x ∈ closedInner q.1, ∀ y ∈ closedInner q.1, dist x y ≤ ε) ∧
    ∀ x ∈ closedInner q.2, ∀ y ∈ closedInner q.2, dist x y ≤ ε
theorem IsPairing.exists_mesh {S : Set (Set ℂ × Set ℂ)} {h k : ℂ → ℂ}
    (P : IsPairing F₀ F₀' h₀ k₀ S h k) {ε : ℝ} (hε : 0 < ε) :
    ∃ (S' : Set (Set ℂ × Set ℂ)) (h' k' : ℂ → ℂ), IsPairing F₀ F₀' h₀ k₀ S' h' k' ∧
      Refines S' S ∧ Mesh ε S' := by
  have hsmall : ∀ {G : Set ℂ}, Nonempty (Circle ≃ₜ G) →
      (∀ x ∈ inner G, ∀ y ∈ inner G, dist x y < ε) →
      ∀ x ∈ closedInner G, ∀ y ∈ closedInner G, dist x y ≤ ε := by
    rintro G ⟨φ⟩ hs x hx y hy
    have h1 : closedInner G = closure (inner G) := (isJordanParts φ).closure_inner.symm
    rw [h1] at hx hy
    exact dist_le_of_closure hs hx hy
  obtain ⟨S₁, h₁, k₁, P₁, r1, s1⟩ := P.make_small_aux hε P.fin Subset.rfl
  have hs1 : ∀ q ∈ S₁, ∀ x ∈ inner q.1, ∀ y ∈ inner q.1, dist x y < ε := fun q hq => by
    rcases s1 q hq with h' | h'
    · exact absurd h'.1 h'.2
    · exact h'
  obtain ⟨S₂, h₂, k₂, P₂, r2, s2⟩ := P₁.swap.make_small_aux hε P₁.swap.fin Subset.rfl
  have hs2 : ∀ q ∈ S₂, ∀ x ∈ inner q.1, ∀ y ∈ inner q.1, dist x y < ε := fun q hq => by
    rcases s2 q hq with h' | h'
    · exact absurd h'.1 h'.2
    · exact h'
  have P₃ := P₂.swap
  refine ⟨Prod.swap '' S₂, k₂, h₂, P₃, ?_, ?_⟩
  · refine Refines.trans ?_ r1
    have hsw := r2.swap
    rwa [image_image, show (fun x : Set ℂ × Set ℂ => Prod.swap (Prod.swap x)) = id from
      funext Prod.swap_swap, image_id] at hsw
  · rintro _ ⟨q, hq, rfl⟩
    refine ⟨?_, hsmall (P₂.oarc q hq) (hs2 q hq)⟩
    obtain ⟨r, ⟨r', hr', rfl⟩, h3, h4⟩ := r2 q hq
    exact fun x hx y hy => hsmall (P₁.oarc r' hr') (hs1 r' hr') x (h4 hx) y (h4 hy)
def stateRel (S : Set (Set ℂ × Set ℂ)) : Set (ℂ × ℂ) :=
  ⋃ q ∈ S, closedInner q.1 ×ˢ closedInner q.2
theorem IsPairing.dist_le {S : Set (Set ℂ × Set ℂ)} {h k : ℂ → ℂ}
    (P : IsPairing F₀ F₀' h₀ k₀ S h k) {ε : ℝ} (hm : Mesh ε S) {x y y' : ℂ}
    (hy : (x, y) ∈ stateRel S) (hy' : (x, y') ∈ stateRel S) : dist y y' ≤ 2 * ε := by
  obtain ⟨q, hq, hxy⟩ := mem_iUnion₂.mp hy
  obtain ⟨q', hq', hxy'⟩ := mem_iUnion₂.mp hy'
  have hε : 0 ≤ ε := by
    have := (hm q hq).2 y hxy.2 y hxy.2
    rwa [dist_self] at this
  by_cases he : q = q'
  · subst he
    have := (hm q hq).2 y hxy.2 y' hxy'.2
    linarith
  · have hz := P.meet q hq q' hq' he ⟨hxy.1, hxy'.1⟩
    have h1 : h x ∈ q.2 := (P.bd q hq).1 hz.1
    have h2 : h x ∈ q'.2 := (P.bd q' hq').1 hz.2
    have h3 := (hm q hq).2 y hxy.2 (h x) (Or.inr h1)
    have h4 := (hm q' hq').2 (h x) (Or.inr h2) y' hxy'.2
    have h5 := dist_triangle y (h x) y'
    linarith
theorem stateRel_swap {S : Set (Set ℂ × Set ℂ)} {x y : ℂ} :
    (x, y) ∈ stateRel S ↔ (y, x) ∈ stateRel (Prod.swap '' S) := by
  constructor
  · intro hxy
    obtain ⟨q, hq, h1⟩ := mem_iUnion₂.mp hxy
    exact mem_iUnion₂.mpr ⟨_, ⟨q, hq, rfl⟩, h1.2, h1.1⟩
  · intro hxy
    obtain ⟨_, ⟨q, hq, rfl⟩, h1⟩ := mem_iUnion₂.mp hxy
    exact mem_iUnion₂.mpr ⟨q, hq, h1.2, h1.1⟩
theorem Mesh.swap {ε : ℝ} {S : Set (Set ℂ × Set ℂ)} (h : Mesh ε S) : Mesh ε (Prod.swap '' S) := by
  rintro _ ⟨q, hq, rfl⟩
  exact ⟨(h q hq).2, (h q hq).1⟩
private theorem IsPairing.exists_partner {S : Set (Set ℂ × Set ℂ)} {h k : ℂ → ℂ}
    (P : IsPairing F₀ F₀' h₀ k₀ S h k) {x : ℂ} (hx : x ∈ closedInner F₀) :
    ∃ y, (x, y) ∈ stateRel S := by
  rw [← P.cov] at hx
  obtain ⟨q, hq, hxq⟩ := mem_iUnion₂.mp hx
  obtain ⟨φ⟩ := P.oarc' q hq
  obtain ⟨y, hy⟩ := (isJordanParts φ).isConnected_inner.nonempty
  exact ⟨y, mem_iUnion₂.mpr ⟨q, hq, hxq, Or.inl hy⟩⟩
private theorem isCompact_closedInner {G : Set ℂ} (hG : Nonempty (Circle ≃ₜ G)) :
    IsCompact (closedInner G) := by
  obtain ⟨φ⟩ := hG
  exact (isJordanParts φ).isCompact_closure_inner
private theorem IsPairing.isCompact_stateRel {S : Set (Set ℂ × Set ℂ)} {h k : ℂ → ℂ}
    (P : IsPairing F₀ F₀' h₀ k₀ S h k) : IsCompact (stateRel S) :=
  P.fin.isCompact_biUnion fun q hq =>
    (isCompact_closedInner (P.oarc q hq)).prod (isCompact_closedInner (P.oarc' q hq))
private theorem nested_inter {R : ℕ → Set (ℂ × ℂ)} (hanti : Antitone R)
    (hc : ∀ n, IsCompact (R n)) {A : Set (ℂ × ℂ)} (hA : IsClosed A)
    (hne : ∀ n, (R n ∩ A).Nonempty) : ((⋂ n, R n) ∩ A).Nonempty := by
  have h := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun n => R n ∩ A) (fun n => inter_subset_inter_left _ (hanti (Nat.le_succ n))) hne
    ((hc 0).inter_right hA) (fun n => (hc n).isClosed.inter hA)
  obtain ⟨z, hz⟩ := h
  exact ⟨z, mem_iInter.mpr fun n => (mem_iInter.mp hz n).1, (mem_iInter.mp hz 0).2⟩
private theorem exists_state_seq {F F' : Set ℂ} (hF : Nonempty (Circle ≃ₜ F))
    (hF' : Nonempty (Circle ≃ₜ F')) {h₀ k₀ : ℂ → ℂ} (m : BdMatch F F' h₀ k₀) :
    ∃ (S : ℕ → Set (Set ℂ × Set ℂ)) (h k : ℕ → ℂ → ℂ),
      (∀ n, IsPairing F F' h₀ k₀ (S n) (h n) (k n)) ∧ (∀ n, Refines (S (n + 1)) (S n)) ∧
      ∀ n : ℕ, Mesh (1 / ((n : ℝ) + 1)) (S (n + 1)) := by
  classical
  have P₀ : IsPairing F F' h₀ k₀ {(F, F')} h₀ k₀ := by
    refine ⟨finite_singleton _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ _ => rfl, fun _ _ => rfl⟩
    · rintro _ rfl
      exact hF
    · rintro _ rfl
      exact hF'
    · rintro _ rfl
      exact m
    · simp
    · simp
    · rintro _ rfl _ rfl hne
      exact absurd rfl hne
    · rintro _ rfl _ rfl hne
      exact absurd rfl hne
    · rintro _ rfl z hz
      exact hz.2
    · rintro _ rfl z hz
      exact hz.2
  let St := {x : Set (Set ℂ × Set ℂ) × (ℂ → ℂ) × (ℂ → ℂ) // IsPairing F F' h₀ k₀ x.1 x.2.1 x.2.2}
  have hstep : ∀ (n : ℕ) (x : St), ∃ y : St, Refines y.1.1 x.1.1 ∧ Mesh (1 / ((n : ℝ) + 1)) y.1.1 :=
      by
    intro n x
    obtain ⟨S', h', k', P', r, hm⟩ := x.2.exists_mesh (ε := 1 / ((n : ℝ) + 1)) (by positivity)
    exact ⟨⟨(S', h', k'), P'⟩, r, hm⟩
  choose next hnext1 hnext2 using hstep
  let X : ℕ → St := fun n => Nat.rec ⟨({(F, F')}, h₀, k₀), P₀⟩ next n
  have hXs : ∀ n, X (n + 1) = next n (X n) := fun n => rfl
  refine ⟨fun n => (X n).1.1, fun n => (X n).1.2.1, fun n => (X n).1.2.2, fun n => (X n).2,
    fun n => ?_, fun n => ?_⟩
  · change Refines (X (n + 1)).1.1 (X n).1.1
    rw [hXs]
    exact hnext1 n (X n)
  · change Mesh _ (X (n + 1)).1.1
    rw [hXs]
    exact hnext2 n (X n)
theorem exists_homeomorph_closedInner {F F' : Set ℂ} (hF : Nonempty (Circle ≃ₜ F))
    (hF' : Nonempty (Circle ≃ₜ F')) {h₀ k₀ : ℂ → ℂ} (m : BdMatch F F' h₀ k₀) :
    ∃ Ψ : closedInner F ≃ₜ closedInner F', ∀ x : closedInner F, x.1 ∈ F → (Ψ x).1 = h₀ x.1 := by
  classical
  obtain ⟨S, hs, ks, hP, hRef, hMesh⟩ := exists_state_seq hF hF' m
  let R : ℕ → Set (ℂ × ℂ) := fun n => stateRel (S n)
  have hRanti : Antitone R := antitone_nat_of_succ_le fun n z hz => by
    obtain ⟨q, hq, h1⟩ := mem_iUnion₂.mp hz
    obtain ⟨r, hr, h2, h3⟩ := hRef n q hq
    exact mem_iUnion₂.mpr ⟨r, hr, h2 h1.1, h3 h1.2⟩
  have hRc : ∀ n, IsCompact (R n) := fun n => (hP n).isCompact_stateRel
  have hsub : ∀ n, ∀ z ∈ R n, z.1 ∈ closedInner F ∧ z.2 ∈ closedInner F' := by
    intro n z hz
    obtain ⟨q, hq, h1⟩ := mem_iUnion₂.mp hz
    exact ⟨(hP n).cov ▸ mem_iUnion₂.mpr ⟨q, hq, h1.1⟩, (hP n).cov' ▸ mem_iUnion₂.mpr ⟨q, hq, h1.2⟩⟩
  set Rinf := ⋂ n, R n with hRinf
  have hRinfc : IsCompact Rinf :=
    (hRc 0).of_isClosed_subset (isClosed_iInter fun n => (hRc n).isClosed) (iInter_subset _ 0)
  have hmemR : ∀ {z}, z ∈ Rinf → ∀ n, z ∈ R n := fun hz n => mem_iInter.mp hz n
  have hsmall : ∀ {a b : ℂ}, (∀ n : ℕ, dist a b ≤ 2 * (1 / ((n : ℝ) + 1))) → a = b := by
    intro a b hab
    refine eq_of_forall_dist_le fun ε hε => ?_
    obtain ⟨n, hn⟩ := exists_nat_gt (2 / ε)
    refine (hab n).trans ?_
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h1 : 2 / ε < (n : ℝ) + 1 := by linarith
    rw [mul_one_div, div_le_iff₀ hpos]
    rw [div_lt_iff₀ hε] at h1
    linarith
  have huniq : ∀ {x y y' : ℂ}, (x, y) ∈ Rinf → (x, y') ∈ Rinf → y = y' := fun hy hy' =>
    hsmall fun n => (hP (n + 1)).dist_le (hMesh n) (hmemR hy _) (hmemR hy' _)
  have huniq' : ∀ {x x' y : ℂ}, (x, y) ∈ Rinf → (x', y) ∈ Rinf → x = x' := fun hy hy' =>
    hsmall fun n => (hP (n + 1)).swap.dist_le (hMesh n).swap (stateRel_swap.mp (hmemR hy _))
      (stateRel_swap.mp (hmemR hy' _))
  have hex : ∀ x ∈ closedInner F, ∃ y, (x, y) ∈ Rinf := by
    intro x hx
    obtain ⟨z, hz, hzA⟩ := nested_inter hRanti hRc (A := {x} ×ˢ univ)
      (isClosed_singleton.prod isClosed_univ) (fun n => by
        obtain ⟨y, hy⟩ := (hP n).exists_partner hx
        exact ⟨(x, y), hy, rfl, mem_univ _⟩)
    obtain ⟨z1, z2⟩ := z
    have : z1 = x := hzA.1
    subst this
    exact ⟨z2, hz⟩
  have hex' : ∀ y ∈ closedInner F', ∃ x, (x, y) ∈ Rinf := by
    intro y hy
    obtain ⟨z, hz, hzA⟩ := nested_inter hRanti hRc (A := univ ×ˢ {y})
      (isClosed_univ.prod isClosed_singleton) (fun n => by
        obtain ⟨x, hx⟩ := (hP n).swap.exists_partner hy
        exact ⟨(x, y), stateRel_swap.mpr hx, mem_univ _, rfl⟩)
    obtain ⟨z1, z2⟩ := z
    have : z2 = y := hzA.2
    subst this
    exact ⟨z1, hz⟩
  have : CompactSpace Rinf := isCompact_iff_compactSpace.mp hRinfc
  have hmem₀ : ∀ z : Rinf, z.1.1 ∈ closedInner F ∧ z.1.2 ∈ closedInner F' := fun z =>
    hsub 0 z.1 (hmemR z.2 0)
  let π₁ : Rinf → closedInner F := fun z => ⟨z.1.1, (hmem₀ z).1⟩
  let π₂ : Rinf → closedInner F' := fun z => ⟨z.1.2, (hmem₀ z).2⟩
  have hπ₁c : Continuous π₁ :=
    Continuous.subtype_mk (continuous_fst.comp continuous_subtype_val) _
  have hπ₂c : Continuous π₂ :=
    Continuous.subtype_mk (continuous_snd.comp continuous_subtype_val) _
  have hπ₁b : Function.Bijective π₁ := by
    constructor
    · rintro ⟨⟨x, y⟩, hz⟩ ⟨⟨x', y'⟩, hz'⟩ he
      have h1 : x = x' := congrArg Subtype.val he
      subst h1
      have h2 := huniq hz hz'
      subst h2
      rfl
    · rintro ⟨x, hx⟩
      obtain ⟨y, hy⟩ := hex x hx
      exact ⟨⟨(x, y), hy⟩, rfl⟩
  have hπ₂b : Function.Bijective π₂ := by
    constructor
    · rintro ⟨⟨x, y⟩, hz⟩ ⟨⟨x', y'⟩, hz'⟩ he
      have h1 : y = y' := congrArg Subtype.val he
      subst h1
      have h2 := huniq' hz hz'
      subst h2
      rfl
    · rintro ⟨y, hy⟩
      obtain ⟨x, hx⟩ := hex' y hy
      exact ⟨⟨(x, y), hx⟩, rfl⟩
  have : CompactSpace (closedInner F) := isCompact_iff_compactSpace.mp (isCompact_closedInner hF)
  have : CompactSpace (closedInner F') := isCompact_iff_compactSpace.mp (isCompact_closedInner hF')
  let E₁ : Rinf ≃ₜ closedInner F :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective π₁ hπ₁b) hπ₁c
  let E₂ : Rinf ≃ₜ closedInner F' :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective π₂ hπ₂b) hπ₂c
  refine ⟨E₁.symm.trans E₂, fun x hxF => ?_⟩
  have hin : (x.1, h₀ x.1) ∈ Rinf := by
    refine mem_iInter.mpr fun n => ?_
    have hx : x.1 ∈ ⋃ q ∈ S n, closedInner q.1 := by
      rw [(hP n).cov]
      exact x.2
    obtain ⟨q, hq, hxq⟩ := mem_iUnion₂.mp hx
    have hxq1 : x.1 ∈ q.1 := (hP n).top q hq ⟨hxq, hxF⟩
    have h1 := (hP n).bd q hq |>.1 hxq1
    rw [(hP n).ext hxF] at h1
    exact mem_iUnion₂.mpr ⟨q, hq, hxq, Or.inr h1⟩
  obtain ⟨z, hz⟩ := hπ₁b.2 x
  have hzs : E₁.symm x = z := by
    apply E₁.injective
    rw [E₁.apply_symm_apply]
    exact hz.symm
  change (E₂ (E₁.symm x)).1 = h₀ x.1
  rw [hzs]
  have h1 : z.1.1 = x.1 := congrArg Subtype.val hz
  have h2 : (z.1.1, z.1.2) ∈ Rinf := z.2
  rw [h1] at h2
  exact huniq h2 hin
end
end
end PaperLib.GraphMinor.Surface
end
end sf
section
open Set Topology unitInterval
noncomputable section
namespace Tr
section m1
section
variable {M : Type*} [TopologicalSpace M] {H : Type*} [Group H]
theorem exists_pot {E ι : Type*} [TopologicalSpace E] [SimplyConnectedSpace E]
    [LocallyPathConnectedSpace E] (B : ι → Set E) (hB : ∀ i, IsOpen (B i))
    (hc : ∀ x, ∃ i, x ∈ B i) (hconn : ∀ i, IsPreconnected (B i)) (θ : ι → E → H)
    (h : ∀ i j, ∀ z ∈ B i ∩ B j, ∀ z' ∈ B i ∩ B j, (θ i z)⁻¹ * θ i z' = (θ j z)⁻¹ * θ j z') :
    ∃ Θ : E → H, ∀ i, ∀ z ∈ B i, ∀ z' ∈ B i, (Θ z)⁻¹ * Θ z' = (θ i z)⁻¹ * θ i z' := by
  classical
  choose idx hidx using hc
  let _ : TopologicalSpace H := ⊥
  have : DiscreteTopology H := ⟨rfl⟩
  let Z : FiberBundleCore ι E H :=
  { baseSet := B
    isOpen_baseSet := hB
    indexAt := idx
    mem_baseSet_at := hidx
    coordChange := fun i j z v => θ j z * (θ i z)⁻¹ * v
    coordChange_self := by intros; simp
    continuousOn_coordChange := by
      intro i j
      rcases (B i ∩ B j).eq_empty_or_nonempty with he | ⟨z0, hz0⟩
      · rw [he]; simp
      · refine ContinuousOn.congr (f := fun p : E × H => θ j z0 * (θ i z0)⁻¹ * p.2) ?_ ?_
        · exact (Continuous.comp (g := fun v : H => θ j z0 * (θ i z0)⁻¹ * v)
            continuous_of_discreteTopology continuous_snd).continuousOn
        · rintro ⟨z, v⟩ ⟨hz, -⟩
          have h1 := h i j z0 hz0 z hz
          have h2 : θ j z * (θ i z)⁻¹ = θ j z0 * (θ i z0)⁻¹ := by
            have h3 : θ j z = θ j z0 * ((θ i z0)⁻¹ * θ i z) := by rw [h1]; group
            rw [h3]; group
          simp only [h2]
    coordChange_comp := by intros; group }
  have hcov : IsCoveringMap Z.proj :=
    IsCoveringMap.mk (F := fun _ => H) (e := fun x => Z.localTrivAt x)
      (h := fun x => Z.mem_localTrivAt_baseSet x)
  obtain ⟨x0⟩ : Nonempty E := inferInstance
  obtain ⟨s, ⟨-, hs⟩, -⟩ := hcov.existsUnique_continuousMap_lifts (ContinuousMap.id E) x0
    (⟨x0, (1 : H)⟩ : Z.TotalSpace) rfl
  have hs' : ∀ x, (s x).1 = x := fun x => congrFun hs x
  let v : E → H := fun z => (s z).2
  refine ⟨fun z => (v z)⁻¹ * θ (idx (s z).1) z, fun i z hz z' hz' => ?_⟩
  have key : ∀ z ∈ B i, ∀ z' ∈ B i, ((Z.localTriv i) (s z)).2 = ((Z.localTriv i) (s z')).2 := by
    intro z hz z' hz'
    have hcont : ContinuousOn (fun z => ((Z.localTriv i) (s z)).2) (B i) := by
      refine continuous_snd.comp_continuousOn ?_
      refine (Z.localTriv i).continuousOn_toFun.comp s.continuous.continuousOn ?_
      intro z hz
      show s z ∈ (Z.localTriv i).source
      rw [Bundle.Trivialization.mem_source]
      show (s z).1 ∈ B i
      rw [hs']; exact hz
    exact (hconn i).constant hcont hz hz'
  have k1 := key z hz z' hz'
  have e1 : ∀ z, ((Z.localTriv i) (s z)).2 = θ i (s z).1 * (θ (idx (s z).1) (s z).1)⁻¹ * v z :=
    fun z => rfl
  rw [e1, e1] at k1
  have e2 : ∀ z, θ i (s z).1 = θ i z := fun z => by rw [hs']
  have e3 : ∀ z, θ (idx (s z).1) (s z).1 = θ (idx (s z).1) z := fun z => by
    conv_lhs => rw [show θ (idx (s z).1) (s z).1 = θ (idx (s z).1) (s z).1 from rfl]
    exact congrArg (θ (idx (s z).1)) (hs' z)
  rw [e2, e2, e3, e3] at k1
  have k2 : (v z')⁻¹ * θ (idx (s z').1) z' =
      (θ i z * (θ (idx (s z).1) z)⁻¹ * v z)⁻¹ * θ i z' := by
    rw [k1]; group
  show ((v z)⁻¹ * θ (idx (s z).1) z)⁻¹ * ((v z')⁻¹ * θ (idx (s z').1) z') = _
  rw [k2]; group
def seg (F : C(ℝ × ℝ, M)) (x y : ℝ × ℝ) : C(I, M) :=
  ⟨fun t => F (x + (t : ℝ) • (y - x)), by fun_prop⟩
theorem range_seg (F : C(ℝ × ℝ, M)) (x y : ℝ × ℝ) : range (seg F x y) ⊆ range F := by
  rintro _ ⟨t, rfl⟩; exact ⟨_, rfl⟩
def IsTr (O : Set M) (τ : C(I, M) → H) : Prop :=
  ∀ F : C(ℝ × ℝ, M), range F ⊆ O → ∃ θ : ℝ × ℝ → H, ∀ x y, τ (seg F x y) = (θ x)⁻¹ * θ y
def ext (γ : C(I, M)) : C(ℝ × ℝ, M) := ⟨fun p => γ (projIcc 0 1 zero_le_one p.1), by fun_prop⟩
theorem range_ext (γ : C(I, M)) : range (ext γ) ⊆ range γ := by
  rintro _ ⟨t, rfl⟩; exact ⟨_, rfl⟩
theorem seg_ext (γ : C(I, M)) : seg (ext γ) (0, 0) (1, 0) = γ := by
  ext t
  simp only [seg, ext, ContinuousMap.coe_mk]
  congr 1
  have : ((0 : ℝ × ℝ) + (t : ℝ) • ((1, 0) - (0, 0) : ℝ × ℝ)).1 = t := by simp
  rw [show ((0, 0) : ℝ × ℝ) = 0 from rfl] at *
  rw [this]; exact projIcc_val _ t
def ret (c : ℝ × ℝ) (r : ℝ) : C(ℝ × ℝ, ℝ × ℝ) :=
  ⟨fun p => (max (c.1 - r) (min (c.1 + r) p.1), max (c.2 - r) (min (c.2 + r) p.2)), by fun_prop⟩
theorem ret_mem (c : ℝ × ℝ) {r : ℝ} (hr : 0 ≤ r) (p : ℝ × ℝ) :
    ret c r p ∈ Metric.closedBall c r := by
  rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq, abs_le, abs_le]
  simp only [ret, ContinuousMap.coe_mk]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · linarith [le_max_left (c.1 - r) (min (c.1 + r) p.1)]
  · have := max_le (show c.1 - r ≤ c.1 + r by linarith) (min_le_left (c.1 + r) p.1); linarith
  · linarith [le_max_left (c.2 - r) (min (c.2 + r) p.2)]
  · have := max_le (show c.2 - r ≤ c.2 + r by linarith) (min_le_left (c.2 + r) p.2); linarith
theorem ret_eq (c : ℝ × ℝ) {r : ℝ} {p : ℝ × ℝ} (hp : p ∈ Metric.closedBall c r) :
    ret c r p = p := by
  rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq, abs_le,
    abs_le] at hp
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hp
  ext
  · simp only [ret, ContinuousMap.coe_mk]
    rw [min_eq_right (by linarith), max_eq_right (by linarith)]
  · simp only [ret, ContinuousMap.coe_mk]
    rw [min_eq_right (by linarith), max_eq_right (by linarith)]
section VK
variable {ι : Type*} (O : ι → Set M) (τ : ι → C(I, M) → H)
def RO : Prop := ∀ i, ∃ U, IsOpen U ∧ O i = (⋃ j, O j) ∩ U
def LocPot (F : C(ℝ × ℝ, M)) (Θ : ℝ × ℝ → H) : Prop :=
  ∀ i c r, 0 < r → Metric.closedBall c r ⊆ F ⁻¹' O i → ∀ z ∈ Metric.ball c r,
    ∀ z' ∈ Metric.ball c r, (Θ z)⁻¹ * Θ z' = τ i (seg F z z')
variable {O τ}
theorem RO.preim (hO : RO O) {X : Type*} [TopologicalSpace X] (F : C(X, M))
    (hF : range F ⊆ ⋃ i, O i) (i : ι) : IsOpen (F ⁻¹' O i) := by
  obtain ⟨U, hU, h⟩ := hO i
  have : F ⁻¹' O i = F ⁻¹' U := by
    ext x; rw [mem_preimage, h]; exact ⟨fun h => h.2, fun h' => ⟨hF ⟨x, rfl⟩, h'⟩⟩
  rw [this]; exact hU.preimage F.continuous
theorem RO.of_open (hO : ∀ i, IsOpen (O i)) : RO O := fun i =>
  ⟨O i, hO i, (inter_eq_right.2 (subset_iUnion O i)).symm⟩
theorem seg_mem {c z z' : ℝ × ℝ} {r : ℝ} (hz : z ∈ Metric.ball c r) (hz' : z' ∈ Metric.ball c r)
    (t : I) : z + (t : ℝ) • (z' - z) ∈ Metric.ball c r :=
  (convex_ball c r).add_smul_sub_mem hz hz' t.2
theorem exists_locPot (hO : RO O) (hτ : ∀ i, IsTr (O i) (τ i))
    (hag : ∀ i j (γ : C(I, M)), range γ ⊆ O i ∩ O j → τ i γ = τ j γ) (F : C(ℝ × ℝ, M))
    (hF : range F ⊆ ⋃ i, O i) : ∃ Θ, LocPot O τ F Θ := by
  let J := {j : ι × (ℝ × ℝ) × ℝ // 0 < j.2.2 ∧ Metric.closedBall j.2.1 j.2.2 ⊆ F ⁻¹' O j.1}
  have h1 : ∀ j : J, ∃ θ : ℝ × ℝ → H, ∀ z ∈ Metric.ball j.1.2.1 j.1.2.2,
      ∀ z' ∈ Metric.ball j.1.2.1 j.1.2.2, τ j.1.1 (seg F z z') = (θ z)⁻¹ * θ z' := by
    rintro ⟨⟨i, c, r⟩, hr, hsub⟩
    obtain ⟨θ, hθ⟩ := hτ i (F.comp (ret c r)) (by
      rintro _ ⟨p, rfl⟩; exact hsub (ret_mem c hr.le p))
    refine ⟨θ, fun z hz z' hz' => ?_⟩
    rw [← hθ]
    congr 1
    ext t
    simp only [seg, ContinuousMap.coe_mk, ContinuousMap.comp_apply]
    rw [ret_eq c (Metric.ball_subset_closedBall (seg_mem hz hz' t))]
  choose θ hθ using h1
  obtain ⟨Θ, hΘ⟩ := exists_pot (E := ℝ × ℝ) (ι := J)
    (fun j => Metric.ball j.1.2.1 j.1.2.2) (fun j => Metric.isOpen_ball)
    (by
      intro x
      obtain ⟨i, hi⟩ := mem_iUnion.1 (hF ⟨x, rfl⟩)
      obtain ⟨r, hr, hrs⟩ := Metric.nhds_basis_closedBall.mem_iff.1
        ((hO.preim F hF i).mem_nhds hi)
      exact ⟨⟨(i, x, r), hr, hrs⟩, Metric.mem_ball_self hr⟩)
    (fun j => (convex_ball _ _).isPreconnected) θ
    (by
      intro j k z hz z' hz'
      rw [← hθ j z hz.1 z' hz'.1, ← hθ k z hz.2 z' hz'.2]
      refine hag _ _ _ ?_
      rintro _ ⟨t, rfl⟩
      exact ⟨j.2.2 (Metric.ball_subset_closedBall (seg_mem hz.1 hz'.1 t)),
        k.2.2 (Metric.ball_subset_closedBall (seg_mem hz.2 hz'.2 t))⟩)
  refine ⟨Θ, fun i c r hr hs z hz z' hz' => ?_⟩
  rw [hΘ ⟨(i, c, r), hr, hs⟩ z hz z' hz', hθ ⟨(i, c, r), hr, hs⟩ z hz z' hz']
theorem locPot_transfer (hO : RO O) {F F' : C(ℝ × ℝ, M)} {Θ Θ' : ℝ × ℝ → H}
    (hF : range F ⊆ ⋃ i, O i) (hF' : range F' ⊆ ⋃ i, O i) (h : LocPot O τ F Θ) (h' : LocPot O τ F' Θ') {x y x' y' : ℝ × ℝ}
    (he : seg F x y = seg F' x' y') : (Θ x)⁻¹ * Θ y = (Θ' x')⁻¹ * Θ' y' := by
  have hpt : ∀ s : ℝ, s ∈ I → F (x + s • (y - x)) = F' (x' + s • (y' - x')) := fun s hs =>
    DFunLike.congr_fun he ⟨s, hs⟩
  have hlc : IsLocallyConstant (fun t : I => Θ (x + (t : ℝ) • (y - x)) *
      (Θ' (x' + (t : ℝ) • (y' - x')))⁻¹) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro t0
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hF ⟨x + (t0 : ℝ) • (y - x), rfl⟩)
    have hi' : F' (x' + (t0 : ℝ) • (y' - x')) ∈ O i := by rw [← hpt _ t0.2]; exact hi
    obtain ⟨r, hr, hrs⟩ := Metric.nhds_basis_closedBall.mem_iff.1
      ((hO.preim F hF i).mem_nhds hi)
    obtain ⟨r', hr', hrs'⟩ := Metric.nhds_basis_closedBall.mem_iff.1
      ((hO.preim F' hF' i).mem_nhds hi')
    have c1 : Continuous (fun t : I => x + (t : ℝ) • (y - x)) := by fun_prop
    have c2 : Continuous (fun t : I => x' + (t : ℝ) • (y' - x')) := by fun_prop
    filter_upwards [c1.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ hr),
      c2.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ hr')] with t ht ht'
    have e1 := h i _ r hr hrs _ (Metric.mem_ball_self hr) _ ht
    have e2 := h' i _ r' hr' hrs' _ (Metric.mem_ball_self hr') _ ht'
    have e3 : seg F (x + (t0 : ℝ) • (y - x)) (x + (t : ℝ) • (y - x)) =
        seg F' (x' + (t0 : ℝ) • (y' - x')) (x' + (t : ℝ) • (y' - x')) := by
      ext s
      simp only [seg, ContinuousMap.coe_mk]
      have hmem : (t0 : ℝ) + (s : ℝ) * ((t : ℝ) - t0) ∈ I := by
        have := (convex_Icc (0 : ℝ) 1).add_smul_sub_mem t0.2 t.2 s.2
        simpa using this
      have := hpt _ hmem
      convert this using 2 <;> module
    rw [e3] at e1
    have e4 := e1.trans e2.symm
    have e5 : Θ (x + (t : ℝ) • (y - x)) = Θ (x + (t0 : ℝ) • (y - x)) *
        ((Θ' (x' + (t0 : ℝ) • (y' - x')))⁻¹ * Θ' (x' + (t : ℝ) • (y' - x'))) := by
      rw [← e4]; group
    rw [e5]; group
  have := hlc.apply_eq_of_preconnectedSpace 0 1
  simp only [Icc.coe_zero, zero_smul, add_zero, Icc.coe_one, one_smul, add_sub_cancel] at this
  have e6 : Θ y = Θ x * (Θ' x')⁻¹ * Θ' y' := by rw [this]; group
  rw [e6]; group
theorem vkR (hO : RO O) (hτ : ∀ i, IsTr (O i) (τ i))
    (hag : ∀ i j (γ : C(I, M)), range γ ⊆ O i ∩ O j → τ i γ = τ j γ) :
    ∃ T : C(I, M) → H, IsTr (⋃ i, O i) T ∧ ∀ i (γ : C(I, M)), range γ ⊆ O i → T γ = τ i γ := by
  classical
  have hex : ∀ γ : C(I, M), ∃ Θ : ℝ × ℝ → H, range γ ⊆ (⋃ i, O i) → LocPot O τ (ext γ) Θ := by
    intro γ
    by_cases h : range γ ⊆ ⋃ i, O i
    · obtain ⟨Θ, hΘ⟩ := exists_locPot hO hτ hag (ext γ) ((range_ext γ).trans h)
      exact ⟨Θ, fun _ => hΘ⟩
    · exact ⟨fun _ => 1, fun h' => absurd h' h⟩
  choose Θ hΘ using hex
  refine ⟨fun γ => (Θ γ (0, 0))⁻¹ * Θ γ (1, 0), fun F hF => ?_, fun i γ hγ => ?_⟩
  · obtain ⟨θ, hθ⟩ := exists_locPot hO hτ hag F hF
    refine ⟨θ, fun x y => ?_⟩
    have hr : range (seg F x y) ⊆ ⋃ i, O i := (range_seg F x y).trans hF
    exact locPot_transfer hO ((range_ext _).trans hr) hF (hΘ _ hr) hθ (seg_ext _)
  · have hr : range γ ⊆ ⋃ i, O i := hγ.trans (subset_iUnion O i)
    obtain ⟨θ, hθ⟩ := hτ i (ext γ) ((range_ext γ).trans hγ)
    have hl : LocPot O τ (ext γ) θ := by
      intro j c r hr' hs z hz z' hz'
      rw [← hθ]
      refine hag _ _ _ ?_
      rintro _ ⟨t, rfl⟩
      exact ⟨hγ (range_ext γ ⟨_, rfl⟩), hs (Metric.ball_subset_closedBall (seg_mem hz hz' t))⟩
    have := locPot_transfer hO ((range_ext _).trans hr) ((range_ext _).trans hr) (hΘ γ hr) hl
      (x := (0, 0)) (y := (1, 0)) rfl
    show (Θ γ (0, 0))⁻¹ * Θ γ (1, 0) = _
    rw [this, ← hθ, seg_ext]
theorem vk (hO : ∀ i, IsOpen (O i)) (hτ : ∀ i, IsTr (O i) (τ i))
    (hag : ∀ i j (γ : C(I, M)), range γ ⊆ O i ∩ O j → τ i γ = τ j γ) :
    ∃ T : C(I, M) → H, IsTr (⋃ i, O i) T ∧ ∀ i (γ : C(I, M)), range γ ⊆ O i → T γ = τ i γ :=
  vkR (RO.of_open hO) hτ hag
end VK
end
section
section Basic
variable {M : Type*} [TopologicalSpace M] {H : Type*} [Group H] {O : Set M} {τ : C(I, M) → H}
theorem IsTr.mono {O' : Set M} (h : IsTr O τ) (hs : O' ⊆ O) : IsTr O' τ :=
  fun F hF => h F (hF.trans hs)
theorem IsTr.gauge (h : IsTr O τ) (g : M → H) :
    IsTr O (fun γ => (g (γ 0))⁻¹ * τ γ * g (γ 1)) := by
  intro F hF
  obtain ⟨θ, hθ⟩ := h F hF
  refine ⟨fun x => θ x * g (F x), fun x y => ?_⟩
  simp only [hθ]
  simp only [seg, ContinuousMap.coe_mk, Icc.coe_zero, zero_smul, add_zero, Icc.coe_one, one_smul,
    add_sub_cancel]
  group
theorem IsTr.hom {K : Type*} [Group K] (h : IsTr O τ) (f : H →* K) : IsTr O (fun γ => f (τ γ)) := by
  intro F hF
  obtain ⟨θ, hθ⟩ := h F hF
  exact ⟨fun x => f (θ x), fun x y => by simp [hθ]⟩
theorem IsTr.one : IsTr O (fun _ => (1 : H)) := fun _ _ => ⟨fun _ => 1, by simp⟩
theorem IsTr.comp {N : Type*} [TopologicalSpace N] (h : IsTr O τ) (r : C(N, M)) :
    IsTr (r ⁻¹' O) (fun γ : C(I, N) => τ (r.comp γ)) := by
  intro F hF
  obtain ⟨θ, hθ⟩ := h (r.comp F) (by rintro _ ⟨p, rfl⟩; exact hF ⟨p, rfl⟩)
  exact ⟨θ, fun x y => by rw [← hθ]; rfl⟩
def sub (γ : C(I, M)) (a b : ℝ) : C(I, M) := seg (ext γ) (a, 0) (b, 0)
theorem sub_zero_one (γ : C(I, M)) : sub γ 0 1 = γ := seg_ext γ
theorem range_sub (γ : C(I, M)) (a b : ℝ) : range (sub γ a b) ⊆ range γ :=
  (range_seg _ _ _).trans (range_ext γ)
theorem sub_apply (γ : C(I, M)) (a b : ℝ) (t : I) :
    sub γ a b t = γ (projIcc 0 1 zero_le_one (a + t * (b - a))) := by
  simp [sub, ext, seg]
theorem IsTr.sub_mul (h : IsTr O τ) {γ : C(I, M)} (hγ : range γ ⊆ O) (a b c : ℝ) :
    τ (sub γ a b) * τ (sub γ b c) = τ (sub γ a c) := by
  obtain ⟨θ, hθ⟩ := h (ext γ) ((range_ext γ).trans hγ)
  simp only [sub, hθ]; group
theorem IsTr.const (h : IsTr O τ) {x : M} (hx : x ∈ O) : τ (ContinuousMap.const I x) = 1 := by
  obtain ⟨θ, hθ⟩ := h (ContinuousMap.const _ x) (by rintro _ ⟨p, rfl⟩; exact hx)
  have := hθ 0 0
  rw [inv_mul_cancel] at this
  rw [← this]; rfl
theorem IsTr.sub_symm (h : IsTr O τ) {γ : C(I, M)} (hγ : range γ ⊆ O) (a b : ℝ) :
    τ (sub γ b a) = (τ (sub γ a b))⁻¹ := by
  obtain ⟨θ, hθ⟩ := h (ext γ) ((range_ext γ).trans hγ)
  simp only [sub, hθ]; group
def side₁ (G : C(I × I, M)) (s : I) : C(I, M) := ⟨fun t => G (s, t), by fun_prop⟩
def side₂ (G : C(I × I, M)) (t : I) : C(I, M) := ⟨fun s => G (s, t), by fun_prop⟩
theorem IsTr.square (h : IsTr O τ) (G : C(I × I, M)) (hG : range G ⊆ O) :
    τ (side₁ G 0) * τ (side₂ G 1) = τ (side₂ G 0) * τ (side₁ G 1) := by
  let F : C(ℝ × ℝ, M) :=
    ⟨fun p => G (projIcc 0 1 zero_le_one p.1, projIcc 0 1 zero_le_one p.2), by fun_prop⟩
  obtain ⟨θ, hθ⟩ := h F (by rintro _ ⟨p, rfl⟩; exact hG ⟨_, rfl⟩)
  have e1 : side₁ G 0 = seg F (0, 0) (0, 1) := by ext t; simp [side₁, F, seg]
  have e2 : side₁ G 1 = seg F (1, 0) (1, 1) := by ext t; simp [side₁, F, seg]
  have e3 : side₂ G 0 = seg F (0, 0) (1, 0) := by ext t; simp [side₂, F, seg]
  have e4 : side₂ G 1 = seg F (0, 1) (1, 1) := by ext t; simp [side₂, F, seg]
  rw [e1, e2, e3, e4, hθ, hθ, hθ, hθ]; group
theorem IsTr.homotopy (h : IsTr O τ) (G : C(I × I, M)) (hG : range G ⊆ O)
    (h0 : ∀ s, G (s, 0) = G (0, 0)) (h1 : ∀ s, G (s, 1) = G (0, 1)) :
    τ (side₁ G 0) = τ (side₁ G 1) := by
  have := h.square G hG
  have e3 : side₂ G 0 = ContinuousMap.const I (G (0, 0)) := by ext s; exact h0 s
  have e4 : side₂ G 1 = ContinuousMap.const I (G (0, 1)) := by ext s; exact h1 s
  rw [e3, e4, h.const (hG ⟨_, rfl⟩), h.const (hG ⟨_, rfl⟩)] at this
  simpa using this
def NullIn (O : Set M) (γ : C(I, M)) : Prop :=
  ∃ G : C(I × I, M), range G ⊆ O ∧ (∀ t, G (0, t) = γ t) ∧ (∀ t, G (1, t) = γ 0) ∧
    (∀ s, G (s, 0) = γ 0) ∧ ∀ s, G (s, 1) = γ 0
theorem NullIn.mono {O' : Set M} {γ : C(I, M)} (h : NullIn O γ) (hs : O ⊆ O') : NullIn O' γ := by
  obtain ⟨G, h0, h1⟩ := h; exact ⟨G, h0.trans hs, h1⟩
theorem IsTr.of_null (h : IsTr O τ) {γ : C(I, M)} (hn : NullIn O γ) : τ γ = 1 := by
  obtain ⟨G, h0, h1, h2, h3, h4⟩ := hn
  have e := h.homotopy G h0 (fun s => by rw [h3, h3]) (fun s => by rw [h4, h4])
  have e1 : side₁ G 0 = γ := by ext t; exact h1 t
  have e2 : side₁ G 1 = ContinuousMap.const I (γ 0) := by ext t; exact h2 t
  rw [e1, e2, h.const (by rw [← h1 0]; exact h0 ⟨_, rfl⟩)] at e
  exact e
end Basic
section Canonical
universe u
variable {M : Type u} [TopologicalSpace M]
theorem qcancel {X : Type*} [TopologicalSpace X] {a b c : X} (p : Path.Homotopic.Quotient a b)
    (q : Path.Homotopic.Quotient b c) : p.symm.trans (p.trans q) = q := by
  rw [← Path.Homotopic.Quotient.trans_assoc]; simp
theorem exists_canonical {O : Set M} (hO : IsPathConnected O) :
    ∃ (H : Type u) (_ : Group H) (τ : C(I, M) → H), IsTr O τ ∧
      ∀ γ : C(I, M), range γ ⊆ O → γ 0 = γ 1 → τ γ = 1 → NullIn O γ := by
  classical
  have : PathConnectedSpace O := isPathConnected_iff_pathConnectedSpace.1 hO
  obtain ⟨x0⟩ : Nonempty O := inferInstance
  let c : ∀ a : O, Path x0 a := fun a => PathConnectedSpace.somePath x0 a
  let Q := Path.Homotopic.Quotient x0 x0
  let L : Q → Equiv.Perm Q := fun e =>
    ⟨fun q => e.trans q, fun q => e.symm.trans q,
      fun q => by simp [← Path.Homotopic.Quotient.trans_assoc],
      fun q => by simp [← Path.Homotopic.Quotient.trans_assoc]⟩
  have hL : ∀ a b, L a * L b = L (a.trans b) := by
    intro a b; ext q; simp [L]
  let pth : ∀ (γ : C(I, M)) (h : range γ ⊆ O),
      Path (⟨γ 0, h ⟨0, rfl⟩⟩ : O) ⟨γ 1, h ⟨1, rfl⟩⟩ := fun γ h =>
    { toFun := fun t => ⟨γ t, h ⟨t, rfl⟩⟩
      continuous_toFun := by fun_prop
      source' := rfl
      target' := rfl }
  let cl : ∀ (γ : C(I, M)) (h : range γ ⊆ O), Q := fun γ h =>
    ((Path.Homotopic.Quotient.mk (c _)).trans (Path.Homotopic.Quotient.mk (pth γ h))).trans (Path.Homotopic.Quotient.mk (c _)).symm
  have hcl : ∀ (γ : C(I, M)) (h : range γ ⊆ O) (a b : O) (p : Path a b), (∀ t, (p t : M) = γ t) →
      cl γ h = ((Path.Homotopic.Quotient.mk (c a)).trans (Path.Homotopic.Quotient.mk p)).trans (Path.Homotopic.Quotient.mk (c b)).symm := by
    intro γ h a b p hp
    have ha : a = ⟨γ 0, h ⟨0, rfl⟩⟩ := Subtype.ext (by
      have := hp 0; rw [p.source] at this; exact this)
    have hb : b = ⟨γ 1, h ⟨1, rfl⟩⟩ := Subtype.ext (by
      have := hp 1; rw [p.target] at this; exact this)
    subst ha hb
    have : p = pth γ h := by ext t; exact hp t
    rw [this]
  refine ⟨Equiv.Perm Q, inferInstance, fun γ => if h : range γ ⊆ O then L (cl γ h) else 1, ?_, ?_⟩
  · intro F hF
    let F' : C(ℝ × ℝ, O) := ⟨fun p => ⟨F p, hF ⟨p, rfl⟩⟩, by fun_prop⟩
    let sp : ∀ x y : ℝ × ℝ, Path x y := fun x y =>
      { toFun := fun t => x + (t : ℝ) • (y - x)
        continuous_toFun := by fun_prop
        source' := by simp
        target' := by simp }
    let E : ∀ x y : ℝ × ℝ, Q := fun x y => ((Path.Homotopic.Quotient.mk (c (F' x))).trans
      (Path.Homotopic.Quotient.mk ((sp x y).map F'.continuous))).trans (Path.Homotopic.Quotient.mk (c (F' y))).symm
    have hE : ∀ x y, cl (seg F x y) ((range_seg F x y).trans hF) = E x y := fun x y =>
      hcl _ _ _ _ _ (fun t => rfl)
    have hEE : ∀ x y, (E 0 x).trans (E x y) = E 0 y := by
      intro x y
      have h1 : (Path.Homotopic.Quotient.mk ((sp 0 x).map F'.continuous)).trans
          (Path.Homotopic.Quotient.mk ((sp x y).map F'.continuous)) =
          Path.Homotopic.Quotient.mk ((sp 0 y).map F'.continuous) := by
        rw [← Path.Homotopic.Quotient.mk_trans, ← Path.map_trans, Path.Homotopic.Quotient.eq]
        exact (SimplyConnectedSpace.paths_homotopic _ _).map F'
      simp only [E]
      rw [← h1]
      simp only [Path.Homotopic.Quotient.trans_assoc, qcancel]
    refine ⟨fun y => L (E 0 y), fun x y => ?_⟩
    beta_reduce
    rw [dif_pos ((range_seg F x y).trans hF), hE, ← hEE x y, ← hL]
    group
  · intro γ h h01 h1
    simp only [dif_pos h] at h1
    let a : O := ⟨γ 0, h ⟨0, rfl⟩⟩
    let p : Path a a :=
      { toFun := fun t => ⟨γ t, h ⟨t, rfl⟩⟩
        continuous_toFun := by fun_prop
        source' := rfl
        target' := Subtype.ext h01.symm }
    have h2 := hcl γ h a a p (fun t => rfl)
    have h3 : cl γ h = Path.Homotopic.Quotient.refl x0 := by
      have := congrArg (fun e : Equiv.Perm Q => e (Path.Homotopic.Quotient.refl x0)) h1
      simpa [L] using this
    rw [h3] at h2
    have h4 : Path.Homotopic.Quotient.mk p = Path.Homotopic.Quotient.refl a := by
      have := congrArg (fun q => ((Path.Homotopic.Quotient.mk (c a)).symm.trans q).trans (Path.Homotopic.Quotient.mk (c a))) h2
      simpa [qcancel] using this.symm
    rw [← Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.eq] at h4
    obtain ⟨G⟩ := h4
    refine ⟨⟨fun q => (G q : M), by fun_prop⟩, ?_, ?_, ?_, ?_, ?_⟩
    · rintro _ ⟨q, rfl⟩; exact (G q).2
    · intro t; show ((G (0, t) : O) : M) = γ t; rw [G.apply_zero]; rfl
    · intro t; show ((G (1, t) : O) : M) = γ 0; rw [G.apply_one]; rfl
    · intro s; show ((G (s, 0) : O) : M) = γ 0; rw [G.source]
    · intro s; show ((G (s, 1) : O) : M) = γ 0; rw [G.target]
end Canonical
end
end m1
section d
section Cat
variable {M : Type*} [TopologicalSpace M] {H : Type*} [Group H] {O : Set M} {τ : C(I, M) → H}
def cat (γ₁ γ₂ : C(I, M)) (h : γ₁ 1 = γ₂ 0) : C(I, M) :=
  ((⟨γ₁, rfl, rfl⟩ : Path (γ₁ 0) (γ₁ 1)).trans (⟨γ₂, h.symm, rfl⟩ : Path (γ₁ 1) (γ₂ 1))).toContinuousMap
theorem cat_zero (γ₁ γ₂ : C(I, M)) (h : γ₁ 1 = γ₂ 0) : cat γ₁ γ₂ h 0 = γ₁ 0 := Path.source _
theorem cat_one (γ₁ γ₂ : C(I, M)) (h : γ₁ 1 = γ₂ 0) : cat γ₁ γ₂ h 1 = γ₂ 1 := Path.target _
theorem range_cat (γ₁ γ₂ : C(I, M)) (h : γ₁ 1 = γ₂ 0) :
    range (cat γ₁ γ₂ h) = range γ₁ ∪ range γ₂ := Path.trans_range _ _
theorem IsTr.cat (h : IsTr O τ) {γ₁ γ₂ : C(I, M)} (he : γ₁ 1 = γ₂ 0) (h1 : range γ₁ ⊆ O)
    (h2 : range γ₂ ⊆ O) : τ (cat γ₁ γ₂ he) = τ γ₁ * τ γ₂ := by
  have hr : range (Tr.cat γ₁ γ₂ he) ⊆ O := by rw [range_cat]; exact union_subset h1 h2
  have e1 : sub (Tr.cat γ₁ γ₂ he) 0 (1 / 2) = γ₁ := by
    ext t
    rw [sub_apply]
    have ht : (0 : ℝ) + t * (1 / 2 - 0) = t / 2 := by ring
    rw [ht]
    have h0 : (t : ℝ) / 2 ∈ I := ⟨by linarith [t.2.1], by linarith [t.2.2]⟩
    rw [projIcc_of_mem _ h0]
    show (Path.trans _ _) _ = _
    rw [Path.trans_apply]
    rw [dif_pos (show (t : ℝ) / 2 ≤ 1 / 2 by linarith [t.2.2])]
    show γ₁ _ = _
    congr 1; ext; show 2 * ((t : ℝ) / 2) = t; ring
  have e2 : sub (Tr.cat γ₁ γ₂ he) (1 / 2) 1 = γ₂ := by
    ext t
    rw [sub_apply]
    have ht : (1 / 2 : ℝ) + t * (1 - 1 / 2) = (1 + t) / 2 := by ring
    rw [ht]
    have h0 : (1 + (t : ℝ)) / 2 ∈ I := ⟨by linarith [t.2.1], by linarith [t.2.2]⟩
    rw [projIcc_of_mem _ h0]
    show (Path.trans _ _) _ = _
    rw [Path.trans_apply]
    split_ifs with hc
    · have ht0 : (t : ℝ) = 0 := by
        have : (1 + (t : ℝ)) / 2 ≤ 1 / 2 := hc
        linarith [t.2.1]
      have ht0' : t = 0 := Subtype.ext ht0
      subst ht0'
      show γ₁ _ = _
      rw [← he]; congr 1; ext; show 2 * ((1 + ((0 : I) : ℝ)) / 2) = 1; simp
    · show γ₂ _ = _
      congr 1; ext; show 2 * ((1 + (t : ℝ)) / 2) - 1 = t; ring
  have := h.sub_mul hr 0 (1 / 2) 1
  rw [e1, e2, sub_zero_one] at this
  exact this.symm
def rev (γ : C(I, M)) : C(I, M) := sub γ 1 0
theorem rev_zero (γ : C(I, M)) : rev γ 0 = γ 1 := by simp [rev, sub_apply]
theorem rev_one (γ : C(I, M)) : rev γ 1 = γ 0 := by simp [rev, sub_apply]
theorem range_rev (γ : C(I, M)) : range (rev γ) ⊆ range γ := range_sub _ _ _
theorem IsTr.rev (h : IsTr O τ) {γ : C(I, M)} (h1 : range γ ⊆ O) : τ (rev γ) = (τ γ)⁻¹ := by
  have := h.sub_symm h1 0 1
  rw [sub_zero_one] at this; exact this
end Cat
section Alg
universe u
theorem free_conj {Q K : Type u} [Group Q] (a b : Q →* Equiv.Perm K)
    (ha : ∀ q x, a q x = x → q = 1) (hb : ∀ q x, b q x = x → q = 1) (f g : K → K)
    (hf : ∀ x y, (∃ q, a q (f x) = f y) → x = y) (hg : ∀ x y, (∃ q, b q (g x) = g y) → x = y) :
    ∃ e : Equiv.Perm K, ∀ q, e * a q = b q * e := by
  classical
  let sa : Setoid K := ⟨fun x y => ∃ q, a q x = y, fun x => ⟨1, by simp⟩,
    fun {x y} ⟨q, h⟩ => ⟨q⁻¹, by rw [← h]; simp⟩,
    fun {x y z} ⟨q, h⟩ ⟨q', h'⟩ => ⟨q' * q, by rw [map_mul, Equiv.Perm.mul_apply, h, h']⟩⟩
  let sb : Setoid K := ⟨fun x y => ∃ q, b q x = y, fun x => ⟨1, by simp⟩,
    fun {x y} ⟨q, h⟩ => ⟨q⁻¹, by rw [← h]; simp⟩,
    fun {x y z} ⟨q, h⟩ ⟨q', h'⟩ => ⟨q' * q, by rw [map_mul, Equiv.Perm.mul_apply, h, h']⟩⟩
  have iA : Function.Injective (fun x => (Quotient.mk sa (f x))) := fun x y h =>
    hf x y (Quotient.exact h)
  have iB : Function.Injective (fun x => (Quotient.mk sb (g x))) := fun x y h =>
    hg x y (Quotient.exact h)
  have jA : Function.Injective (fun q : Quotient sa => q.out) := Quotient.out_injective
  have jB : Function.Injective (fun q : Quotient sb => q.out) := Quotient.out_injective
  obtain ⟨E1⟩ : Nonempty (Quotient sa ≃ K) := by
    obtain ⟨F, hF⟩ := Function.Embedding.schroeder_bernstein jA iA
    exact ⟨Equiv.ofBijective F hF⟩
  obtain ⟨E2⟩ : Nonempty (Quotient sb ≃ K) := by
    obtain ⟨F, hF⟩ := Function.Embedding.schroeder_bernstein jB iB
    exact ⟨Equiv.ofBijective F hF⟩
  let E : Quotient sa ≃ Quotient sb := E1.trans E2.symm
  have hqa : ∀ x : K, ∃ q, a q (Quotient.mk sa x).out = x := fun x =>
    Quotient.exact (Quotient.out_eq (Quotient.mk sa x))
  have hqb : ∀ x : K, ∃ q, b q (Quotient.mk sb x).out = x := fun x =>
    Quotient.exact (Quotient.out_eq (Quotient.mk sb x))
  choose qa hqa using hqa
  choose qb hqb using hqb
  have ua : ∀ q q' x, a q x = a q' x → q = q' := by
    intro q q' x h
    have := ha (q'⁻¹ * q) x (by rw [map_mul, Equiv.Perm.mul_apply, h]; simp)
    exact (inv_mul_eq_one.1 this).symm
  have ub : ∀ q q' x, b q x = b q' x → q = q' := by
    intro q q' x h
    have := hb (q'⁻¹ * q) x (by rw [map_mul, Equiv.Perm.mul_apply, h]; simp)
    exact (inv_mul_eq_one.1 this).symm
  let F : K → K := fun x => b (qa x) (E (Quotient.mk sa x)).out
  let G : K → K := fun y => a (qb y) (E.symm (Quotient.mk sb y)).out
  have cF : ∀ x, Quotient.mk sb (F x) = E (Quotient.mk sa x) := by
    intro x
    rw [← Quotient.out_eq (E (Quotient.mk sa x))]
    exact (Quotient.sound (⟨qa x, rfl⟩ : sb.r _ _)).symm
  have cG : ∀ y, Quotient.mk sa (G y) = E.symm (Quotient.mk sb y) := by
    intro y
    rw [← Quotient.out_eq (E.symm (Quotient.mk sb y))]
    exact (Quotient.sound (⟨qb y, rfl⟩ : sa.r _ _)).symm
  have dF : ∀ x, qb (F x) = qa x := by
    intro x
    refine ub _ _ (E (Quotient.mk sa x)).out ?_
    have := hqb (F x)
    rw [cF] at this
    exact this
  have dG : ∀ y, qa (G y) = qb y := by
    intro y
    refine ua _ _ (E.symm (Quotient.mk sb y)).out ?_
    have := hqa (G y)
    rw [cG] at this
    exact this
  have GF : ∀ x, G (F x) = x := by
    intro x
    show a (qb (F x)) (E.symm (Quotient.mk sb (F x))).out = x
    rw [dF, cF, Equiv.symm_apply_apply, hqa]
  have FG : ∀ x, F (G x) = x := by
    intro x
    show b (qa (G x)) (E (Quotient.mk sa (G x))).out = x
    rw [dG, cG, Equiv.apply_symm_apply, hqb]
  refine ⟨⟨F, G, GF, FG⟩, fun q => ?_⟩
  ext x
  show F (a q x) = b q (F x)
  have h1 : Quotient.mk sa (a q x) = Quotient.mk sa x :=
    (Quotient.sound (⟨q, rfl⟩ : sa.r _ _)).symm
  have h2 : qa (a q x) = q * qa x := by
    refine ua _ _ (Quotient.mk sa x).out ?_
    have := hqa (a q x)
    rw [h1] at this
    rw [this, map_mul, Equiv.Perm.mul_apply, hqa]
  show b (qa (a q x)) (E (Quotient.mk sa (a q x))).out = b q (b (qa x) (E (Quotient.mk sa x)).out)
  rw [h1, h2, map_mul, Equiv.Perm.mul_apply]
theorem alg (A B : Type u) [Group A] [Group B] :
    ∃ (K : Type u) (α : A →* Equiv.Perm K) (β : B →* Equiv.Perm K),
      Function.Injective α ∧ Function.Injective β ∧
      ∀ Q : Subgroup (A × B), (∀ q ∈ Q, q.1 = 1 → q = 1) → (∀ q ∈ Q, q.2 = 1 → q = 1) →
        ∃ e : Equiv.Perm K, ∀ q ∈ Q, e * α q.1 = β q.2 * e := by
  classical
  let L : Type u := ℕ × A × B
  let K : Type u := L × A × B
  let α : A →* Equiv.Perm K :=
    { toFun := fun a => ⟨fun k => (k.1, a * k.2.1, k.2.2), fun k => (k.1, a⁻¹ * k.2.1, k.2.2),
        fun k => by simp, fun k => by simp⟩
      map_one' := by ext k <;> simp
      map_mul' := fun a b => by ext k <;> simp [mul_assoc] }
  let β : B →* Equiv.Perm K :=
    { toFun := fun a => ⟨fun k => (k.1, k.2.1, a * k.2.2), fun k => (k.1, k.2.1, a⁻¹ * k.2.2),
        fun k => by simp, fun k => by simp⟩
      map_one' := by ext k <;> simp
      map_mul' := fun a b => by ext k <;> simp [mul_assoc] }
  have hcard : Cardinal.mk K = Cardinal.mk L := by
    have h1 : Cardinal.aleph0 ≤ Cardinal.mk L := by
      have : Infinite L := inferInstance
      exact Cardinal.infinite_iff.1 this
    refine le_antisymm ?_ ?_
    · calc Cardinal.mk K = Cardinal.mk L * Cardinal.mk (A × B) := by simp [K]
        _ ≤ Cardinal.mk L * Cardinal.mk L := by
            refine mul_le_mul_right ?_ _
            exact Cardinal.mk_le_of_injective (f := fun x : A × B => ((0, x) : L))
              (fun x y h => (Prod.ext_iff.1 h).2)
        _ = Cardinal.mk L := Cardinal.mul_eq_self h1
    · exact Cardinal.mk_le_of_injective (f := fun x : L => ((x, 1) : K))
        (fun x y h => (Prod.ext_iff.1 h).1)
  obtain ⟨φ⟩ : Nonempty (K ≃ L) := Cardinal.eq.1 hcard
  refine ⟨K, α, β, ?_, ?_, ?_⟩
  · intro a b h
    have := congrArg (fun e : Equiv.Perm K => (e ((0, 1, 1), 1, 1)).2.1) h
    simpa [α] using this
  · intro a b h
    have := congrArg (fun e : Equiv.Perm K => (e ((0, 1, 1), 1, 1)).2.2) h
    simpa [β] using this
  · intro Q h1 h2
    let a : Q →* Equiv.Perm K := (α.comp (MonoidHom.fst A B)).comp Q.subtype
    let b : Q →* Equiv.Perm K := (β.comp (MonoidHom.snd A B)).comp Q.subtype
    obtain ⟨e, he⟩ := free_conj a b (fun q x h => by
        have h3 : q.1.1 * x.2.1 = x.2.1 := congrArg (fun k : K => k.2.1) h
        exact Subtype.ext (h1 q.1 q.2 (by simpa using h3)))
      (fun q x h => by
        have h3 : q.1.2 * x.2.2 = x.2.2 := congrArg (fun k : K => k.2.2) h
        exact Subtype.ext (h2 q.1 q.2 (by simpa using h3)))
      (fun k => (φ k, 1, 1)) (fun k => (φ k, 1, 1))
      (fun x y ⟨q, h⟩ => φ.injective (congrArg (fun k : K => k.1) h))
      (fun x y ⟨q, h⟩ => φ.injective (congrArg (fun k : K => k.1) h))
    exact ⟨e, fun q hq => he ⟨q, hq⟩⟩
end Alg
end d
section b1
abbrev Dk := ↥(Metric.closedBall (0 : ℂ) 1)
theorem Dk.norm_le (z : Dk) : ‖z.1‖ ≤ 1 := mem_closedBall_zero_iff.mp z.2
theorem const_index {ι X : Type*} [Finite ι] [TopologicalSpace X] [PreconnectedSpace X]
    [Nonempty X] (A : ι → Set X) (hA : ∀ j, IsClosed (A j)) (hc : ∀ x, ∃ j, x ∈ A j)
    (hd : ∀ j j' x, x ∈ A j → x ∈ A j' → j = j') : ∃ j, ∀ x, x ∈ A j := by
  obtain ⟨x0⟩ := ‹Nonempty X›
  obtain ⟨j, hj⟩ := hc x0
  have hop : IsOpen (A j) := by
    have : A j = (⋃ j' : {j' // j' ≠ j}, A j'.1)ᶜ := by
      ext s
      simp only [mem_compl_iff, mem_iUnion, not_exists]
      constructor
      · intro h1 j' h2; exact j'.2 (hd _ _ s h2 h1)
      · intro h1
        obtain ⟨j', hj'⟩ := hc s
        by_cases hjj : j' = j
        · rwa [← hjj]
        · exact absurd hj' (h1 ⟨j', hjj⟩)
    rw [this]
    exact (isClosed_iUnion_of_finite fun j' : {j' // j' ≠ j} => hA j'.1).isOpen_compl
  have := IsClopen.eq_univ ⟨hA j, hop⟩ ⟨x0, hj⟩
  exact ⟨j, fun s => this ▸ mem_univ s⟩
theorem lift_inj {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    [CompactSpace Y] [T2Space Z] (f : C(Y, Z)) (hf : Function.Injective f) (γ : C(X, Z))
    (h : ∀ x, ∃ y, f y = γ x) : ∃ δ : C(X, Y), ∀ x, f (δ x) = γ x := by
  have hemb : IsClosedEmbedding f := f.continuous.isClosedEmbedding hf
  choose p hp using h
  have hpc : Continuous p := hemb.isInducing.continuous_iff.mpr
    (γ.continuous.congr fun s => (hp s).symm)
  exact ⟨⟨p, hpc⟩, hp⟩
theorem IsTr.pot {M : Type*} [TopologicalSpace M] {H : Type*} [Group H] (O : Set M) (Θ : M → H) :
    IsTr O (fun γ : C(I, M) => (Θ (γ 0))⁻¹ * Θ (γ 1)) := by
  intro F _
  refine ⟨fun x => Θ (F x), fun x y => ?_⟩
  simp [seg]
structure Body (Sg V : Type) [TopologicalSpace Sg] [TopologicalSpace V] (k : ℕ) where
  e : C(Sg × I, V)
  h : Fin k → C(I × Dk, V)
  a : Fin k × Bool → C(Dk, Sg)
  e_inj : ∀ p q, e p = e q → p = q ∨ (p.2 = 0 ∧ q.2 = 0)
  h_inj : ∀ i, Function.Injective (h i)
  h_disj : ∀ i j, i ≠ j → ∀ p q, h i p ≠ h j q
  a0 : ∀ i z, h i (0, z) = e (a (i, false) z, 1)
  a1 : ∀ i z, h i (1, z) = e (a (i, true) z, 1)
  h_e : ∀ i t z p, h i (t, z) = e p → t = 0 ∨ t = 1
  cover : ∀ v, (∃ p, e p = v) ∨ ∃ i p, h i p = v
namespace Body
variable {Sg V : Type} [TopologicalSpace Sg] [TopologicalSpace V] {k : ℕ} (b : Body Sg V k)
def q : (Sg × I) ⊕ (Fin k × (I × Dk)) → V := Sum.elim b.e (fun p => b.h p.1 p.2)
theorem q_cont : Continuous b.q := by
  refine Continuous.sumElim b.e.continuous ?_
  refine continuous_prod_of_discrete_left.mpr fun i => ?_
  exact (b.h i).continuous
theorem q_surj : Function.Surjective b.q := by
  intro v
  rcases b.cover v with ⟨p, hp⟩ | ⟨i, p, hp⟩
  · exact ⟨Sum.inl p, hp⟩
  · exact ⟨Sum.inr (i, p), hp⟩
theorem q_quot [CompactSpace Sg] [T2Space V] : IsQuotientMap b.q :=
  (b.q_cont.isClosedMap).isQuotientMap b.q_cont b.q_surj
theorem h_e' {i : Fin k} {t : I} {z : Dk} {p : Sg × I} (hp : b.h i (t, z) = b.e p) :
    (t = 0 ∧ p = (b.a (i, false) z, 1)) ∨ (t = 1 ∧ p = (b.a (i, true) z, 1)) := by
  rcases b.h_e i t z p hp with rfl | rfl
  · left
    rw [b.a0] at hp
    rcases b.e_inj _ _ hp with h1 | ⟨h1, -⟩
    · exact ⟨rfl, h1.symm⟩
    · exact absurd h1 one_ne_zero
  · right
    rw [b.a1] at hp
    rcases b.e_inj _ _ hp with h1 | ⟨h1, -⟩
    · exact ⟨rfl, h1.symm⟩
    · exact absurd h1 one_ne_zero
theorem desc' {X : Type*} (f : Sg × I → X) (g : Fin k → I × Dk → X)
    (hbot : ∀ x y, b.e (x, 0) = b.e (y, 0) → f (x, 0) = f (y, 0))
    (h0 : ∀ i z, g i (0, z) = f (b.a (i, false) z, 1))
    (h1 : ∀ i z, g i (1, z) = f (b.a (i, true) z, 1)) :
    ∃ F : V → X, (∀ p, F (b.e p) = f p) ∧ ∀ i p, F (b.h i p) = g i p := by
  let G : (Sg × I) ⊕ (Fin k × (I × Dk)) → X := Sum.elim f (fun p => g p.1 p.2)
  have hee : ∀ p p', b.e p = b.e p' → f p = f p' := by
    rintro ⟨x, s⟩ ⟨y, s'⟩ hp
    rcases b.e_inj _ _ hp with h2 | ⟨h2, h3⟩
    · rw [h2]
    · simp only at h2 h3
      subst h2 h3
      exact hbot _ _ hp
  have heh : ∀ i p p', b.h i p = b.e p' → g i p = f p' := by
    rintro i ⟨t, z⟩ p' hp
    rcases b.h_e' hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [h0]
    · rw [h1]
  have hG : ∀ s s', b.q s = b.q s' → G s = G s' := by
    rintro (p | ⟨i, p⟩) (p' | ⟨i', p'⟩) hs
    · exact hee _ _ hs
    · exact (heh _ _ _ hs.symm).symm
    · exact heh _ _ _ hs
    · by_cases hij : i = i'
      · subst hij
        have : p = p' := b.h_inj _ hs
        rw [this]
      · exact absurd hs (b.h_disj _ _ hij _ _)
  refine ⟨fun v => G (b.q_surj v).choose, fun p => ?_, fun i p => ?_⟩
  · exact hG _ (Sum.inl p) (b.q_surj (b.e p)).choose_spec
  · exact hG _ (Sum.inr (i, p)) (b.q_surj (b.h i p)).choose_spec
theorem cont_of [CompactSpace Sg] [T2Space V] {X : Type*} [TopologicalSpace X] (F : V → X)
    (he : Continuous fun p => F (b.e p)) (hh : ∀ i, Continuous fun p => F (b.h i p)) :
    Continuous F := by
  rw [b.q_quot.continuous_iff]
  refine continuous_sum_dom.mpr ⟨he, ?_⟩
  exact continuous_prod_of_discrete_left.mpr fun i => hh i
theorem desc [CompactSpace Sg] [T2Space V] {X : Type*} [TopologicalSpace X] (f : Sg × I → X)
    (g : Fin k → I × Dk → X) (hf : Continuous f) (hg : ∀ i, Continuous (g i))
    (hbot : ∀ x y, b.e (x, 0) = b.e (y, 0) → f (x, 0) = f (y, 0))
    (h0 : ∀ i z, g i (0, z) = f (b.a (i, false) z, 1))
    (h1 : ∀ i z, g i (1, z) = f (b.a (i, true) z, 1)) :
    ∃ F : C(V, X), (∀ p, F (b.e p) = f p) ∧ ∀ i p, F (b.h i p) = g i p := by
  obtain ⟨F, h2, h3⟩ := b.desc' f g hbot h0 h1
  exact ⟨⟨F, b.cont_of F (hf.congr fun p => (h2 p).symm)
    fun i => (hg i).congr fun p => (h3 i p).symm⟩, h2, h3⟩
def top : C(Sg, V) := b.e.comp ⟨fun x => (x, 1), by fun_prop⟩
theorem top_inj : Function.Injective b.top := by
  intro x y hxy
  rcases b.e_inj _ _ hxy with h1 | ⟨h1, -⟩
  · exact congrArg Prod.fst h1
  · exact absurd h1 one_ne_zero
def line (i : Fin k) (z : Dk) : C(I, V) := (b.h i).comp ⟨fun t => (t, z), by fun_prop⟩
@[simp] theorem line_apply (i : Fin k) (z : Dk) (t : I) : b.line i z t = b.h i (t, z) := rfl
def TE : Prop := ∀ (H : Type) [Group H] (τ : C(I, Sg) → H), IsTr univ τ →
  ∃ T : C(I, V) → H, IsTr (range b.e) T ∧ ∀ γ : C(I, Sg), T (b.top.comp γ) = τ γ
def kap : C(I, I) := ⟨fun t => projIcc (0 : ℝ) 1 zero_le_one (3 * t.1 - 1), by fun_prop⟩
theorem kap_lo {t : I} (ht : t.1 ≤ 1 / 3) : kap t = 0 := by
  show projIcc (0 : ℝ) 1 zero_le_one (3 * t.1 - 1) = 0
  rw [projIcc_of_le_left _ (by linarith)]; rfl
theorem kap_hi {t : I} (ht : 2 / 3 ≤ t.1) : kap t = 1 := by
  show projIcc (0 : ℝ) 1 zero_le_one (3 * t.1 - 1) = 1
  rw [projIcc_of_right_le _ (by linarith)]; rfl
theorem exists_squeeze [CompactSpace Sg] [T2Space V] :
    ∃ ρ : C(V, V), (∀ p, ρ (b.e p) = b.e p) ∧ ∀ i t z, ρ (b.h i (t, z)) = b.h i (kap t, z) := by
  obtain ⟨F, h1, h2⟩ := b.desc (X := V) b.e (fun i p => b.h i (kap p.1, p.2)) b.e.continuous
    (fun i => by fun_prop) (fun x y h => h)
    (fun i z => by simp only [kap_lo (t := 0) (by norm_num)]; exact b.a0 i z)
    (fun i z => by simp only [kap_hi (t := 1) (by norm_num)]; exact b.a1 i z)
  exact ⟨F, h1, fun i t z => h2 i (t, z)⟩
def nearEnd (j : Fin k × Bool) : Set (I × Dk) :=
  {p | if j.2 then 2 / 3 ≤ (p.1 : ℝ) else (p.1 : ℝ) ≤ 1 / 3}
theorem isClosed_nearEnd (j : Fin k × Bool) : IsClosed (nearEnd j) := by
  obtain ⟨i, c⟩ := j
  cases c
  · simp only [nearEnd, Bool.false_eq_true, if_false]
    exact isClosed_le (by fun_prop) continuous_const
  · simp only [nearEnd, if_true]
    exact isClosed_le continuous_const (by fun_prop)
def mid : Set V := ⋃ i, b.h i '' {p | 1 / 3 ≤ (p.1 : ℝ) ∧ (p.1 : ℝ) ≤ 2 / 3}
theorem isClosed_mid [T2Space V] : IsClosed b.mid := by
  refine isClosed_iUnion_of_finite fun i => ?_
  refine (IsClosed.isCompact ?_).image (b.h i).continuous |>.isClosed
  have h1 : IsClosed {p : I × Dk | 1 / 3 ≤ (p.1 : ℝ)} := isClosed_le continuous_const (by fun_prop)
  have h2 : IsClosed {p : I × Dk | (p.1 : ℝ) ≤ 2 / 3} := isClosed_le (by fun_prop) continuous_const
  exact h1.inter h2
theorem mid_disj : Disjoint b.mid (range b.e) := by
  rw [Set.disjoint_left]
  rintro v hv ⟨p, hp⟩
  obtain ⟨i, ⟨t, z⟩, ⟨h1, h2⟩, hv⟩ := mem_iUnion.mp hv
  simp only at h1 h2
  rcases b.h_e i t z p (hv.trans hp.symm) with rfl | rfl
  · norm_num at h1
  · norm_num at h2
theorem near_path [T2Space V] (γ : C(I, V)) (hγ : range γ ⊆ b.midᶜ ∩ (range b.e)ᶜ) :
    ∃ (j : Fin k × Bool) (δ : C(I, I × Dk)), ∀ s, δ s ∈ nearEnd j ∧ b.h j.1 (δ s) = γ s := by
  have hmem : ∀ s, ∃ i p, b.h i p = γ s := fun s =>
    (b.cover (γ s)).resolve_left fun ⟨p, hp⟩ => (hγ (mem_range_self s)).2 ⟨p, hp⟩
  obtain ⟨j, hj⟩ := const_index (fun j : Fin k × Bool => {s | γ s ∈ b.h j.1 '' nearEnd j})
    (fun j => (((isClosed_nearEnd j).isCompact.image (b.h j.1).continuous).isClosed).preimage
      γ.continuous)
    (by
      intro s
      obtain ⟨i, ⟨t, z⟩, hp⟩ := hmem s
      rcases le_or_gt (t : ℝ) (1 / 3) with h1 | h1
      · exact ⟨(i, false), (t, z), by simpa [nearEnd] using h1, hp⟩
      · rcases le_or_gt (2 / 3) (t : ℝ) with h2 | h2
        · exact ⟨(i, true), (t, z), by simpa [nearEnd] using h2, hp⟩
        · exact absurd (show γ s ∈ b.mid from mem_iUnion.mpr ⟨i, (t, z), ⟨h1.le, h2.le⟩, hp⟩)
            (hγ (mem_range_self s)).1)
    (by
      rintro ⟨i, c⟩ ⟨i', c'⟩ s ⟨p, hp, hp'⟩ ⟨r, hr, hr'⟩
      by_cases hii : i = i'
      · subst hii
        have := b.h_inj i (hp'.trans hr'.symm)
        subst this
        cases c <;> cases c' <;> simp [nearEnd] at hp hr ⊢ <;> linarith
      · exact absurd (hp'.trans hr'.symm) (b.h_disj _ _ hii _ _))
  obtain ⟨δ, hδ⟩ := lift_inj (b.h j.1) (b.h_inj j.1) γ
    (fun s => by obtain ⟨p, _, hp⟩ := hj s; exact ⟨p, hp⟩)
  refine ⟨j, δ, fun s => ⟨?_, hδ s⟩⟩
  obtain ⟨p, hp, hp'⟩ := hj s
  rwa [b.h_inj j.1 ((hδ s).trans hp'.symm)]
theorem extend [CompactSpace Sg] [T2Space V] (hTE : b.TE) {H : Type} [Group H]
    (τ : C(I, Sg) → H) (hτ : IsTr univ τ) (θ : Fin k × Bool → Dk → H)
    (hθ : ∀ j (γ : C(I, Dk)), τ ((b.a j).comp γ) = (θ j (γ 0))⁻¹ * θ j (γ 1)) (β : Fin k → H) :
    ∃ T : C(I, V) → H, IsTr univ T ∧ (∀ γ : C(I, Sg), T (b.top.comp γ) = τ γ) ∧
      ∀ i z, T (b.line i z) = (θ (i, false) z)⁻¹ * β i * θ (i, true) z := by
  classical
  obtain ⟨TP, hTP, hTP'⟩ := hTE H τ hτ
  obtain ⟨ρ, ρe, ρh⟩ := b.exists_squeeze
  obtain ⟨Θ, hΘ⟩ : ∃ Θ : V → H, ∀ i (t : I) z, t ≠ 0 → t ≠ 1 → Θ (b.h i (t, z)) =
      if (t : ℝ) < 1 / 2 then θ (i, false) z else β i * θ (i, true) z := by
    obtain ⟨F, -, hF⟩ := b.desc' (X := H) (fun _ => 1) (fun i p => if p.1 = 0 ∨ p.1 = 1 then 1 else
      if (p.1 : ℝ) < 1 / 2 then θ (i, false) p.2 else β i * θ (i, true) p.2)
      (fun _ _ _ => rfl) (fun i z => by simp) (fun i z => by simp)
    exact ⟨F, fun i t z h0 h1 => by rw [hF]; simp [h0, h1]⟩
  let O : Bool → Set V := fun c => if c then b.midᶜ else (range b.e)ᶜ
  let T0 : Bool → C(I, V) → H := fun c γ => if c then TP (ρ.comp γ) else (Θ (γ 0))⁻¹ * Θ (γ 1)
  have hOu : (⋃ c, O c) = univ := by
    refine eq_univ_of_forall fun v => ?_
    by_cases hv : v ∈ b.mid
    · exact mem_iUnion.mpr ⟨false, fun hE' => Set.disjoint_left.mp b.mid_disj hv hE'⟩
    · exact mem_iUnion.mpr ⟨true, hv⟩
  have hO : ∀ c, IsOpen (O c) := by
    intro c; cases c
    · exact (isCompact_range b.e.continuous).isClosed.isOpen_compl
    · exact b.isClosed_mid.isOpen_compl
  have hT0 : ∀ c, IsTr (O c) (T0 c) := by
    intro c; cases c
    · exact IsTr.pot _ Θ
    · refine (hTP.comp ρ).mono ?_
      intro v hv
      rcases b.cover v with ⟨p, rfl⟩ | ⟨i, ⟨t, z⟩, rfl⟩
      · exact ⟨p, (ρe p).symm⟩
      · show ρ _ ∈ range b.e
        rw [ρh]
        rcases le_or_gt (t : ℝ) (1 / 3) with h1 | h1
        · rw [kap_lo h1, b.a0]; exact ⟨_, rfl⟩
        · rcases le_or_gt (2 / 3) (t : ℝ) with h2 | h2
          · rw [kap_hi h2, b.a1]; exact ⟨_, rfl⟩
          · exact absurd (show b.h i (t, z) ∈ b.mid from
              mem_iUnion.mpr ⟨i, (t, z), ⟨h1.le, h2.le⟩, rfl⟩) hv
  have hov : ∀ γ : C(I, V), range γ ⊆ b.midᶜ ∩ (range b.e)ᶜ →
      TP (ρ.comp γ) = (Θ (γ 0))⁻¹ * Θ (γ 1) := by
    intro γ hγ
    obtain ⟨⟨i, c⟩, p, hp⟩ := b.near_path γ hγ
    let δ : C(I, Dk) := ⟨fun s => (p s).2, by fun_prop⟩
    have ne : ∀ s, (p s).1 ≠ 0 ∧ (p s).1 ≠ 1 := by
      intro s
      have h2 := (hp s).2
      have h3 := (hγ (mem_range_self s)).2
      constructor
      · intro h0
        apply h3
        rw [← h2]
        have : p s = (0, (p s).2) := Prod.ext h0 rfl
        rw [this]; exact ⟨_, (b.a0 i _).symm⟩
      · intro h0
        apply h3
        rw [← h2]
        have : p s = (1, (p s).2) := Prod.ext h0 rfl
        rw [this]; exact ⟨_, (b.a1 i _).symm⟩
    have e1 : ρ.comp γ = b.top.comp ((b.a (i, c)).comp δ) := by
      ext s
      show ρ (γ s) = b.e (b.a (i, c) (p s).2, 1)
      have h1 := (hp s).1
      rw [← (hp s).2]
      cases c
      · simp only [nearEnd, Bool.false_eq_true, if_false, mem_ofPred_eq] at h1
        show ρ (b.h i ((p s).1, (p s).2)) = _
        rw [ρh, kap_lo h1, b.a0]
      · simp only [nearEnd, if_true, mem_ofPred_eq] at h1
        show ρ (b.h i ((p s).1, (p s).2)) = _
        rw [ρh, kap_hi h1, b.a1]
    have e2 : ∀ s, Θ (γ s) = if ((p s).1 : ℝ) < 1 / 2 then θ (i, false) (p s).2
        else β i * θ (i, true) (p s).2 := by
      intro s; rw [← (hp s).2]; exact hΘ i _ _ (ne s).1 (ne s).2
    rw [e1, hTP', hθ, e2, e2]
    have h0 := (hp 0).1
    have h1 := (hp 1).1
    cases c
    · simp only [nearEnd, Bool.false_eq_true, if_false, mem_ofPred_eq] at h0 h1
      rw [if_pos (by linarith), if_pos (by linarith)]; rfl
    · simp only [nearEnd, if_true, mem_ofPred_eq] at h0 h1
      rw [if_neg (by linarith), if_neg (by linarith)]
      show (θ (i, true) (p 0).2)⁻¹ * θ (i, true) (p 1).2 = _
      group
  obtain ⟨T, hT, hTag⟩ := vk hO hT0 (by
    intro c c' γ hγ
    cases c <;> cases c'
    · rfl
    · exact (hov γ (fun v hv => ⟨(hγ hv).2, (hγ hv).1⟩)).symm
    · exact hov γ hγ
    · rfl)
  rw [hOu] at hT
  refine ⟨T, hT, fun γ => ?_, fun i z => ?_⟩
  · have hsub : range (b.top.comp γ) ⊆ b.midᶜ := by
      rintro v ⟨s, rfl⟩ hv
      exact Set.disjoint_left.mp b.mid_disj hv ⟨_, rfl⟩
    rw [hTag true _ hsub]
    show TP (ρ.comp (b.top.comp γ)) = _
    rw [← hTP' γ]
    congr 1
    ext s
    exact ρe _
  · have s1 : T (b.line i z) = T (sub (b.line i z) 0 (1 / 4)) *
        T (sub (b.line i z) (1 / 4) (3 / 4)) * T (sub (b.line i z) (3 / 4) 1) := by
      rw [hT.sub_mul (subset_univ _), hT.sub_mul (subset_univ _), sub_zero_one]
    have v1 : ∀ t : I, ((projIcc (0 : ℝ) 1 zero_le_one (0 + t * (1 / 4 - 0)) : I) : ℝ) = t / 4 := by
      intro t
      rw [projIcc_of_mem zero_le_one ⟨by nlinarith [t.2.1], by nlinarith [t.2.2]⟩]
      ring
    have v2 : ∀ t : I, ((projIcc (0 : ℝ) 1 zero_le_one (1 / 4 + t * (3 / 4 - 1 / 4)) : I) : ℝ)
        = 1 / 4 + t / 2 := by
      intro t
      rw [projIcc_of_mem zero_le_one ⟨by nlinarith [t.2.1], by nlinarith [t.2.2]⟩]
      ring
    have v3 : ∀ t : I, ((projIcc (0 : ℝ) 1 zero_le_one (3 / 4 + t * (1 - 3 / 4)) : I) : ℝ)
        = 3 / 4 + t / 4 := by
      intro t
      rw [projIcc_of_mem zero_le_one ⟨by nlinarith [t.2.1], by nlinarith [t.2.2]⟩]
      ring
    have p1 : T (sub (b.line i z) 0 (1 / 4)) = 1 := by
      have hr : range (sub (b.line i z) 0 (1 / 4)) ⊆ b.midᶜ := by
        rintro v ⟨t, rfl⟩ hv
        obtain ⟨i', ⟨t', z'⟩, ⟨h1, h2⟩, hv⟩ := mem_iUnion.mp hv
        rw [sub_apply, line_apply] at hv
        by_cases hii : i' = i
        · subst hii
          have := congrArg (fun p : I × Dk => (p.1 : ℝ)) (b.h_inj _ hv)
          simp only [v1] at this h1 h2
          have := t.2.2; linarith
        · exact b.h_disj _ _ hii _ _ hv
      rw [hTag true _ hr]
      show TP (ρ.comp _) = 1
      have : ρ.comp (sub (b.line i z) 0 (1 / 4)) = ContinuousMap.const I (b.h i (0, z)) := by
        ext t
        show ρ (sub (b.line i z) 0 (1 / 4) t) = _
        rw [sub_apply, line_apply, ρh, kap_lo]
        · rfl
        · rw [v1]; have := t.2.2; linarith
      rw [this]
      exact hTP.const ⟨_, (b.a0 i z).symm⟩
    have p3 : T (sub (b.line i z) (3 / 4) 1) = 1 := by
      have hr : range (sub (b.line i z) (3 / 4) 1) ⊆ b.midᶜ := by
        rintro v ⟨t, rfl⟩ hv
        obtain ⟨i', ⟨t', z'⟩, ⟨h1, h2⟩, hv⟩ := mem_iUnion.mp hv
        rw [sub_apply, line_apply] at hv
        by_cases hii : i' = i
        · subst hii
          have := congrArg (fun p : I × Dk => (p.1 : ℝ)) (b.h_inj _ hv)
          simp only [v3] at this h1 h2
          have := t.2.1; linarith
        · exact b.h_disj _ _ hii _ _ hv
      rw [hTag true _ hr]
      show TP (ρ.comp _) = 1
      have : ρ.comp (sub (b.line i z) (3 / 4) 1) = ContinuousMap.const I (b.h i (1, z)) := by
        ext t
        show ρ (sub (b.line i z) (3 / 4) 1 t) = _
        rw [sub_apply, line_apply, ρh, kap_hi]
        · rfl
        · rw [v3]; have := t.2.1; linarith
      rw [this]
      exact hTP.const ⟨_, (b.a1 i z).symm⟩
    have p2 : T (sub (b.line i z) (1 / 4) (3 / 4)) =
        (θ (i, false) z)⁻¹ * β i * θ (i, true) z := by
      have ne : ∀ t : I, (projIcc (0 : ℝ) 1 zero_le_one (1 / 4 + t * (3 / 4 - 1 / 4)) : I) ≠ 0 ∧
          (projIcc (0 : ℝ) 1 zero_le_one (1 / 4 + t * (3 / 4 - 1 / 4)) : I) ≠ 1 := by
        intro t
        have h1 := t.2.1; have h2 := t.2.2
        constructor
        · intro h
          have := congrArg (fun p : I => (p : ℝ)) h
          simp only [v2, Icc.coe_zero] at this; linarith
        · intro h
          have := congrArg (fun p : I => (p : ℝ)) h
          simp only [v2, Icc.coe_one] at this; linarith
      have hr : range (sub (b.line i z) (1 / 4) (3 / 4)) ⊆ (range b.e)ᶜ := by
        rintro v ⟨t, rfl⟩ ⟨p, hv⟩
        rw [sub_apply, line_apply] at hv
        rcases b.h_e _ _ _ _ hv.symm with h | h
        · exact (ne t).1 h
        · exact (ne t).2 h
      rw [hTag false _ hr]
      show (Θ _)⁻¹ * Θ _ = _
      rw [sub_apply, sub_apply, line_apply, line_apply, hΘ _ _ _ (ne 0).1 (ne 0).2,
        hΘ _ _ _ (ne 1).1 (ne 1).2, v2, v2, if_pos (by norm_num), if_neg (by norm_num)]
      group
    rw [s1, p1, p2, p3]; group
end Body
end b1
section b2
theorem path_induction {M ι : Type*} [TopologicalSpace M] {O : ι → Set M} (hO : RO O)
    (P : C(I, M) → Prop) (hP : ∀ i (γ : C(I, M)), range γ ⊆ O i → P γ)
    (hmul : ∀ (γ : C(I, M)) (a b c : ℝ), range γ ⊆ ⋃ i, O i → P (sub γ a b) → P (sub γ b c) →
      P (sub γ a c)) (γ : C(I, M)) (hγ : range γ ⊆ ⋃ i, O i) : P γ := by
  obtain ⟨t, ht0, htm, ⟨n, hn⟩, ht⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
    (c := fun i => γ ⁻¹' O i) (hO.preim γ hγ) (by
      intro s _
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hγ (mem_range_self s))
      exact mem_iUnion.mpr ⟨i, hi⟩)
  have key : ∀ m, P (sub γ 0 (t m)) := by
    intro m
    induction m with
    | zero =>
      obtain ⟨i, hi⟩ := ht 0
      refine hP i _ ?_
      rintro _ ⟨s, rfl⟩
      rw [sub_apply, ht0]
      apply hi
      have : (projIcc (0 : ℝ) 1 zero_le_one (0 + s * ((0 : I) - 0)) : I) = t 0 := by
        rw [ht0]; simp
      rw [this]
      exact left_mem_Icc.mpr (htm (Nat.zero_le 1))
    | succ m ih =>
      refine hmul γ _ _ _ hγ ih ?_
      obtain ⟨i, hi⟩ := ht m
      refine hP i _ ?_
      rintro _ ⟨s, rfl⟩
      rw [sub_apply]
      apply hi
      have hm : (t m : ℝ) ≤ t (m + 1) := htm (Nat.le_succ m)
      have h0 := (t m).2.1; have h1 := (t (m + 1)).2.2; have h2 := s.2.1; have h3 := s.2.2
      have hmem : (t m : ℝ) + s * (t (m + 1) - t m) ∈ Icc (0 : ℝ) 1 :=
        ⟨by nlinarith, by nlinarith⟩
      rw [projIcc_of_mem zero_le_one hmem]
      constructor
      · show (t m : ℝ) ≤ t m + s * (t (m + 1) - t m); nlinarith
      · show (t m : ℝ) + s * (t (m + 1) - t m) ≤ t (m + 1); nlinarith
  have := key n
  rw [hn n le_rfl] at this
  simpa [sub_zero_one] using this
theorem exists_perm {X Y : Type*} (f g : X → Y × ℕ) (hf : ∀ x, (f x).2 = 0)
    (hg : ∀ x, (g x).2 = 0) (h : ∀ x x', f x = f x' ↔ g x = g x') :
    ∃ e : Equiv.Perm (Y × ℕ), ∀ x, e (f x) = g x := by
  classical
  have hc : ∀ f : X → Y × ℕ, (∀ x, (f x).2 = 0) → Nonempty (↥(range f)ᶜ ≃ Y × ℕ) := by
    intro f hf
    refine Function.Embedding.antisymm ⟨fun p => p.1, Subtype.val_injective⟩
      ⟨fun p => ⟨(p.1, p.2 + 1), ?_⟩, ?_⟩
    · rintro ⟨x, hx⟩
      have := hf x
      rw [hx] at this
      simp at this
    · rintro ⟨y, n⟩ ⟨y', n'⟩ hp
      simpa using hp
  obtain ⟨c1⟩ := hc f hf
  obtain ⟨c2⟩ := hc g hg
  let r : ↥(range f) ≃ ↥(range g) := Equiv.ofBijective
    (fun p => ⟨g p.2.choose, mem_range_self _⟩) (by
      constructor
      · intro p p' hp
        have h1 : g p.2.choose = g p'.2.choose := congrArg Subtype.val hp
        have h2 := (h _ _).mpr h1
        rw [p.2.choose_spec, p'.2.choose_spec] at h2
        exact Subtype.ext h2
      · rintro ⟨_, x, rfl⟩
        refine ⟨⟨f x, mem_range_self x⟩, Subtype.ext ?_⟩
        exact (h _ _).mp (Exists.choose_spec (mem_range_self (f := f) x)))
  refine ⟨(Equiv.Set.sumCompl (range f)).symm.trans
    ((Equiv.sumCongr r (c1.trans c2.symm)).trans (Equiv.Set.sumCompl (range g))), fun x => ?_⟩
  simp only [Equiv.trans_apply]
  rw [Equiv.Set.sumCompl_symm_apply_of_mem (mem_range_self x)]
  simp only [Equiv.sumCongr_apply, Sum.map_inl, Equiv.Set.sumCompl_apply_inl]
  exact (h _ _).mp (Exists.choose_spec (mem_range_self (f := f) x))
theorem exists_iota {X H0 HS : Type} [TopologicalSpace X] [Group H0] [Group HS] (UF : Set X)
    (τ0 : C(I, X) → H0) (ts : C(I, X) → HS) (h0 : IsTr UF τ0) (hts : IsTr UF ts)
    (h1 : ∀ γ : C(I, X), range γ ⊆ UF → γ 0 = γ 1 → (τ0 γ = 1 ↔ ts γ = 1)) :
    ∃ (Q : Type) (ι : X → HS → H0 × Q),
      (∀ γ : C(I, X), range γ ⊆ UF → ∀ w, ι (γ 1) (w * ts γ) =
        ((ι (γ 0) w).1 * τ0 γ, (ι (γ 0) w).2)) ∧
      ∀ x ∈ UF, ∀ x' ∈ UF, ∀ w w', (ι x w).2 = (ι x' w').2 → ∃ γ : C(I, X), range γ ⊆ UF ∧
        γ 0 = x ∧ γ 1 = x' ∧ w' = w * ts γ ∧ (ι x' w').1 = (ι x w).1 * τ0 γ := by
  classical
  let R : X × HS → X × HS → Prop := fun p p' => ∃ γ : C(I, X), range γ ⊆ UF ∧ γ 0 = p.1 ∧
    γ 1 = p'.1 ∧ p'.2 = p.2 * ts γ
  have Rsymm : ∀ p p', R p p' → R p' p := by
    rintro p p' ⟨γ, h2, h3, h4, h5⟩
    refine ⟨rev γ, (range_rev γ).trans h2, by rw [rev_zero, h4], by rw [rev_one, h3], ?_⟩
    rw [hts.rev h2, h5]; group
  have Rtrans : ∀ p p' p'', R p p' → R p' p'' → R p p'' := by
    rintro p p' p'' ⟨γ, h2, h3, h4, h5⟩ ⟨γ', h2', h3', h4', h5'⟩
    have he : γ 1 = γ' 0 := h4.trans h3'.symm
    refine ⟨cat γ γ' he, by rw [range_cat]; exact union_subset h2 h2', by rw [cat_zero, h3],
      by rw [cat_one, h4'], ?_⟩
    rw [hts.cat he h2 h2', h5', h5, mul_assoc]
  let s : Setoid (X × HS) :=
    { r := fun p p' => p = p' ∨ R p p'
      iseqv := ⟨fun p => Or.inl rfl, by
        rintro p p' (h | h)
        · exact Or.inl h.symm
        · exact Or.inr (Rsymm _ _ h), by
        rintro p p' p'' (h | h) (h' | h')
        · exact Or.inl (h.trans h')
        · rw [h]; exact Or.inr h'
        · rw [← h']; exact Or.inr h
        · exact Or.inr (Rtrans _ _ _ h h')⟩ }
  let rep : X × HS → X × HS := fun p => (Quotient.mk s p).out
  have hrep : ∀ p, rep p = p ∨ R (rep p) p := fun p => by
    have h : s.r (rep p) p := Quotient.exact (Quotient.out_eq (Quotient.mk s p))
    exact h
  have hrepR : ∀ p, p.1 ∈ UF → R (rep p) p := by
    intro p hp
    rcases hrep p with h | h
    · rw [h]
      refine ⟨ContinuousMap.const I p.1, ?_, rfl, rfl, ?_⟩
      · rintro _ ⟨_, rfl⟩; exact hp
      · rw [hts.const hp, mul_one]
    · exact h
  let ι : X → HS → H0 × Quotient s := fun x w =>
    (if h : R (rep (x, w)) (x, w) then τ0 h.choose else 1, Quotient.mk s (x, w))
  have hι : ∀ x w (γ : C(I, X)), range γ ⊆ UF → γ 0 = (rep (x, w)).1 → γ 1 = x →
      w = (rep (x, w)).2 * ts γ → (ι x w).1 = τ0 γ := by
    intro x w γ h2 h3 h4 h5
    have h : R (rep (x, w)) (x, w) := ⟨γ, h2, h3, h4, h5⟩
    simp only [ι, dif_pos h]
    obtain ⟨g1, g2, g3, g4⟩ := h.choose_spec
    generalize h.choose = γ' at *
    simp only at g3 g4
    have he : γ' 1 = rev γ 0 := by rw [rev_zero, g3, h4]
    have hr : range (cat γ' (rev γ) he) ⊆ UF := by
      rw [range_cat]; exact union_subset g1 ((range_rev γ).trans h2)
    have hc : cat γ' (rev γ) he 0 = cat γ' (rev γ) he 1 := by
      rw [cat_zero, cat_one, rev_one, g2, h3]
    have hs : ts (cat γ' (rev γ) he) = 1 := by
      rw [hts.cat he g1 ((range_rev γ).trans h2), hts.rev h2]
      have : ts γ' = ts γ := mul_left_cancel (g4.symm.trans h5)
      rw [this, mul_inv_cancel]
    have := (h1 _ hr hc).mpr hs
    rw [h0.cat he g1 ((range_rev γ).trans h2), h0.rev h2] at this
    exact mul_inv_eq_one.mp this
  refine ⟨Quotient s, ι, ?_, ?_⟩
  · intro γ hγ w
    have hx : (γ 0, w).1 ∈ UF := hγ (mem_range_self 0)
    obtain ⟨δ, d1, d2, d3, d4⟩ := hrepR (γ 0, w) hx
    have hR : R (γ 0, w) (γ 1, w * ts γ) := ⟨γ, hγ, rfl, rfl, rfl⟩
    have hq : Quotient.mk s (γ 1, w * ts γ) = Quotient.mk s (γ 0, w) :=
      (Quotient.sound (show s.r _ _ from Or.inr hR)).symm
    have hrr : rep (γ 1, w * ts γ) = rep (γ 0, w) := by simp only [rep, hq]
    refine Prod.ext ?_ hq
    have he : δ 1 = γ 0 := d3
    have e1 := hι (γ 0) w δ d1 d2 d3 d4
    have e2 := hι (γ 1) (w * ts γ) (cat δ γ he) (by rw [range_cat]; exact union_subset d1 hγ)
      (by rw [cat_zero, hrr, d2]) (by rw [cat_one]) (by
        rw [hts.cat he d1 hγ, hrr, ← mul_assoc]; rw [← d4])
    show (ι (γ 1) (w * ts γ)).1 = (ι (γ 0) w).1 * τ0 γ
    rw [e1, e2, h0.cat he d1 hγ]
  · intro x hx x' hx' w w' hq
    have hq' : Quotient.mk s (x, w) = Quotient.mk s (x', w') := hq
    have hrr : rep (x', w') = rep (x, w) := by simp only [rep, hq']
    obtain ⟨δ, d1, d2, d3, d4⟩ := hrepR (x, w) hx
    obtain ⟨ε, e1, e2, e3, e4⟩ := hrepR (x', w') hx'
    have he : rev δ 1 = ε 0 := by rw [rev_one, d2, e2, hrr]
    have hr := (range_rev δ).trans d1
    refine ⟨cat (rev δ) ε he, by rw [range_cat]; exact union_subset hr e1,
      by rw [cat_zero, rev_zero, d3], by rw [cat_one, e3], ?_, ?_⟩
    · rw [hts.cat he hr e1, hts.rev d1]
      simp only at d4 e4
      rw [e4, hrr]
      nth_rewrite 2 [d4]
      group
    · rw [hι x w δ d1 d2 d3 d4, hι x' w' ε e1 e2 e3 e4, h0.cat he hr e1, h0.rev d1]
      group
end b2
end Tr
end
end
section
open Set Topology unitInterval Metric
noncomputable section
namespace Tr
section p1
section Cvx
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Group H] {O : Set E}
  {τ : C(I, E) → H}
def sg (x y : E) : C(I, E) := ⟨fun t => x + (t : ℝ) • (y - x), by fun_prop⟩
theorem sg_apply (x y : E) (t : I) : sg x y t = x + (t : ℝ) • (y - x) := rfl
@[simp] theorem sg_zero (x y : E) : sg x y 0 = x := by simp [sg_apply]
@[simp] theorem sg_one (x y : E) : sg x y 1 = y := by simp [sg_apply]
theorem sg_self (x : E) : sg x x = ContinuousMap.const I x := by ext t; simp [sg_apply]
theorem sg_mem (hO : Convex ℝ O) {x y : E} (hx : x ∈ O) (hy : y ∈ O) : range (sg x y) ⊆ O := by
  rintro _ ⟨t, rfl⟩
  exact hO.add_smul_sub_mem hx hy ⟨t.2.1, t.2.2⟩
theorem sg_inj {x y : E} (h : x ≠ y) : Function.Injective (sg x y) := by
  intro s t hst
  rw [sg_apply, sg_apply] at hst
  have h1 := add_left_cancel hst
  have h2 : ((s : ℝ) - t) • (y - x) = 0 := by rw [sub_smul, h1, sub_self]
  rcases smul_eq_zero.mp h2 with h3 | h3
  · exact Subtype.ext (sub_eq_zero.mp h3)
  · exact absurd (sub_eq_zero.mp h3).symm h
theorem star_pot (h : IsTr O τ) {x0 : E} (hx0 : x0 ∈ O) (hO : StarConvex ℝ x0 O) (γ : C(I, E))
    (hγ : range γ ⊆ O) : τ γ = (τ (sg x0 (γ 0)))⁻¹ * τ (sg x0 (γ 1)) := by
  let G : C(I × I, E) := ⟨fun p => x0 + (p.1 : ℝ) • (γ p.2 - x0), by fun_prop⟩
  have hG : range G ⊆ O := by
    rintro _ ⟨p, rfl⟩
    exact hO.add_smul_sub_mem (hγ (mem_range_self p.2)) p.1.2.1 p.1.2.2
  have h1 := h.square G hG
  have e0 : side₁ G 0 = ContinuousMap.const I x0 := by ext t; simp [side₁, G]
  have e1 : side₁ G 1 = γ := by ext t; simp [side₁, G]
  have e2 : ∀ t, side₂ G t = sg x0 (γ t) := fun t => by ext s; simp [side₂, G, sg_apply]
  rw [e0, e1, e2, e2, h.const hx0, one_mul] at h1
  rw [h1, inv_mul_cancel_left]
theorem convex_path (h : IsTr O τ) (hO : Convex ℝ O) (γ : C(I, E)) (hγ : range γ ⊆ O) :
    τ γ = τ (sg (γ 0) (γ 1)) := by
  have hx : γ 0 ∈ O := hγ (mem_range_self 0)
  rw [star_pot h hx (hO.starConvex hx) γ hγ, sg_self, h.const hx, inv_one, one_mul]
theorem convex_eq (h : IsTr O τ) (hO : Convex ℝ O) (γ γ' : C(I, E)) (hγ : range γ ⊆ O)
    (hγ' : range γ' ⊆ O) (h0 : γ 0 = γ' 0) (h1 : γ 1 = γ' 1) : τ γ = τ γ' := by
  rw [convex_path h hO γ hγ, convex_path h hO γ' hγ', h0, h1]
end Cvx
section SubL
variable {M : Type*} [TopologicalSpace M]
theorem sub_at (γ : C(I, M)) (a b t : I) :
    ∃ c : I, sub γ a b t = γ c ∧ (c : ℝ) = a + t * (b - a) := by
  have h0 := a.2.1; have h1 := a.2.2; have h2 := b.2.1; have h3 := b.2.2
  have h4 := t.2.1; have h5 := t.2.2
  have hm : (a : ℝ) + t * (b - a) ∈ Icc (0 : ℝ) 1 := ⟨by nlinarith, by nlinarith⟩
  exact ⟨⟨_, hm⟩, by rw [sub_apply, projIcc_of_mem zero_le_one hm], rfl⟩
@[simp] theorem sub_at0 (γ : C(I, M)) (a : I) (b : ℝ) : sub γ a b 0 = γ a := by
  simp [sub_apply]
@[simp] theorem sub_at1 (γ : C(I, M)) (a : ℝ) (b : I) : sub γ a b 1 = γ b := by
  simp [sub_apply]
theorem sub_inj {γ : C(I, M)} (hγ : Function.Injective γ) {a b : I} (hab : a ≠ b) :
    Function.Injective (sub γ a b) := by
  intro s t hst
  obtain ⟨c, hc, hc'⟩ := sub_at γ a b s
  obtain ⟨d, hd, hd'⟩ := sub_at γ a b t
  rw [hc, hd] at hst
  have h1 : (c : ℝ) = d := congrArg Subtype.val (hγ hst)
  have h2 : ((b : ℝ) - a) ≠ 0 := sub_ne_zero.mpr fun h => hab (Subtype.ext h.symm)
  have h3 : (s : ℝ) * (b - a) = t * (b - a) := by linarith
  exact Subtype.ext (mul_right_cancel₀ h2 h3)
theorem cat_cases (a b : C(I, M)) (h : a 1 = b 0) (t : I) :
    (∃ s : I, (s : ℝ) = 2 * t ∧ cat a b h t = a s) ∨
      ∃ s : I, (s : ℝ) = 2 * t - 1 ∧ (1 / 2 : ℝ) < t ∧ cat a b h t = b s := by
  have h0 := t.2.1; have h1 := t.2.2
  by_cases ht : (t : ℝ) ≤ 1 / 2
  · refine Or.inl ⟨⟨2 * t, by linarith, by linarith⟩, rfl, ?_⟩
    simp only [cat, Path.coe_toContinuousMap, Path.trans_apply]
    rw [dif_pos ht]; rfl
  · push Not at ht
    refine Or.inr ⟨⟨2 * t - 1, by linarith, by linarith⟩, rfl, ht, ?_⟩
    simp only [cat, Path.coe_toContinuousMap, Path.trans_apply]
    rw [dif_neg (not_le.mpr ht)]; rfl
theorem cat_inj {a b : C(I, M)} (ha : Function.Injective a) (hb : Function.Injective b)
    (h : a 1 = b 0) (hm : ∀ s t, a s = b t → s = 1 ∧ t = 0) : Function.Injective (cat a b h) := by
  intro s t hst
  rcases cat_cases a b h s with ⟨s', e1, e2⟩ | ⟨s', e1, e0, e2⟩ <;>
    rcases cat_cases a b h t with ⟨t', f1, f2⟩ | ⟨t', f1, f0, f2⟩ <;> rw [e2, f2] at hst
  · have := congrArg Subtype.val (ha hst); exact Subtype.ext (by linarith)
  · obtain ⟨h1, h2⟩ := hm _ _ hst
    rw [h1] at e1; rw [h2] at f1
    exact Subtype.ext (by simp at e1 f1; linarith)
  · obtain ⟨h1, h2⟩ := hm _ _ hst.symm
    rw [h1] at f1; rw [h2] at e1
    exact Subtype.ext (by simp at e1 f1; linarith)
  · have := congrArg Subtype.val (hb hst); exact Subtype.ext (by linarith)
def JC (c : C(I, M)) : Prop :=
  c 0 = c 1 ∧ ∀ s t, c s = c t → s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0)
theorem jc_cat {a b : C(I, M)} (ha : Function.Injective a) (hb : Function.Injective b)
    (h : a 1 = b 0) (h' : b 1 = a 0) (hm : ∀ s t, a s = b t → (s = 1 ∧ t = 0) ∨ (s = 0 ∧ t = 1)) :
    JC (cat a b h) := by
  refine ⟨by rw [cat_zero, cat_one, h'], fun s t hst => ?_⟩
  rcases cat_cases a b h s with ⟨s', e1, e2⟩ | ⟨s', e1, e0, e2⟩ <;>
    rcases cat_cases a b h t with ⟨t', f1, f2⟩ | ⟨t', f1, f0, f2⟩ <;> rw [e2, f2] at hst
  · have := congrArg Subtype.val (ha hst); exact Or.inl (Subtype.ext (by linarith))
  · rcases hm _ _ hst with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1] at e1 <;> rw [h2] at f1 <;>
      simp only [Icc.coe_zero, Icc.coe_one] at e1 f1
    · exact Or.inl (Subtype.ext (by linarith))
    · exact Or.inr (Or.inl ⟨Subtype.ext (show (s : ℝ) = 0 by linarith),
        Subtype.ext (show (t : ℝ) = 1 by linarith)⟩)
  · rcases hm _ _ hst.symm with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1] at f1 <;> rw [h2] at e1 <;>
      simp only [Icc.coe_zero, Icc.coe_one] at e1 f1
    · exact Or.inl (Subtype.ext (by linarith))
    · exact Or.inr (Or.inr ⟨Subtype.ext (show (s : ℝ) = 1 by linarith),
        Subtype.ext (show (t : ℝ) = 0 by linarith)⟩)
  · have := congrArg Subtype.val (hb hst); exact Or.inl (Subtype.ext (by linarith))
end SubL
section Planar
variable {H : Type*} [Group H] {O : Set ℂ} {τ : C(I, ℂ) → H}
theorem inv_near {A : C(I, ℂ)} (hA : Function.Injective A) (s : I) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ s', dist (A s') (A s) < δ → dist s' s < ε := by
  have h := (A.continuous.isClosedEmbedding hA).isEmbedding.isInducing.nhds_eq_comap s
  have h1 : ball s ε ∈ 𝓝 s := ball_mem_nhds s hε
  rw [h, Filter.mem_comap] at h1
  obtain ⟨t, ht, ht'⟩ := h1
  obtain ⟨δ, hδ, hδ'⟩ := Metric.mem_nhds_iff.mp ht
  exact ⟨δ, hδ, fun s' hs' => ht' (hδ' hs')⟩
theorem sub_ball (A : C(I, ℂ)) (s : I) {r : ℝ} (hr : 0 < r) :
    ∃ ε > 0, ∀ s' : I, dist s' s < ε → range (sub A s s') ⊆ ball (A s) r := by
  obtain ⟨ε, hε, h⟩ := Metric.continuous_iff.mp A.continuous s r hr
  refine ⟨ε, hε, fun s' hs' => ?_⟩
  rintro _ ⟨t, rfl⟩
  obtain ⟨c, hc, hc'⟩ := sub_at A s s' t
  rw [hc]
  apply h
  rw [Subtype.dist_eq, Real.dist_eq] at hs' ⊢
  rw [hc', add_sub_cancel_left, abs_mul, abs_of_nonneg t.2.1]
  calc (t : ℝ) * |(s' : ℝ) - s| ≤ 1 * |(s' : ℝ) - s| :=
        mul_le_mul_of_nonneg_right t.2.2 (abs_nonneg _)
    _ < ε := by rw [one_mul]; exact hs'
theorem arcs_eq (hO : IsOpen O) (h : IsTr O τ) (hJ : ∀ c, JC c → range c ⊆ O → τ c = 1)
    (A A' : C(I, ℂ)) (hA : Function.Injective A) (hA' : Function.Injective A')
    (hr : range A ⊆ O) (hr' : range A' ⊆ O) (h0 : A 0 = A' 0) (h1 : A 1 = A' 1) :
    τ A = τ A' := by
  have loc : ∀ t s : I, A s = A' t → ∃ δ > 0, ∀ t' s' : I, dist t' t < δ → A s' = A' t' →
      τ (sub A s s') = τ (sub A' t t') := by
    intro t s hst
    obtain ⟨r, hr0, hrO⟩ := Metric.isOpen_iff.mp hO (A s) (hr (mem_range_self s))
    obtain ⟨ε, hε, hε'⟩ := sub_ball A s hr0
    obtain ⟨ε2, hε2, hε2'⟩ := sub_ball A' t hr0
    obtain ⟨δ, hδ, hδ'⟩ := inv_near hA s hε
    obtain ⟨ε3, hε3, hε3'⟩ := Metric.continuous_iff.mp A'.continuous t δ hδ
    refine ⟨min ε2 ε3, lt_min hε2 hε3, fun t' s' ht' hs' => ?_⟩
    have h2 := hε' s' (hδ' s' (by rw [hs', hst]; exact hε3' t' (lt_of_lt_of_le ht' (min_le_right _ _))))
    have h3 := hε2' t' (lt_of_lt_of_le ht' (min_le_left _ _))
    rw [← hst] at h3
    exact convex_eq (h.mono hrO) (convex_ball _ _) _ _ h2 h3 (by simp [hst]) (by simp [hs'])
  have gap : ∀ x z s s' : I, x < z → A s = A' x → A s' = A' z →
      (∀ t, x < t → t < z → A' t ∉ range A) → τ (sub A s s') = τ (sub A' x z) := by
    intro x z s s' hxz hs hs' hg
    have hss : s' ≠ s := by
      rintro rfl
      exact hxz.ne (hA' (hs.symm.trans hs'))
    have he : sub A' x z 1 = sub A s' s 0 := by simp [hs']
    have hc : JC (cat (sub A' x z) (sub A s' s) he) := by
      refine jc_cat (sub_inj hA' hxz.ne) (sub_inj hA hss) he (by simp [hs]) fun u v huv => ?_
      obtain ⟨c, hc, hc'⟩ := sub_at A' x z u
      obtain ⟨d, hd, hd'⟩ := sub_at A s' s v
      rw [hc, hd] at huv
      have hu0 := u.2.1; have hu1 := u.2.2
      have hx' : (x : ℝ) < z := hxz
      have hz0 : ((z : ℝ) - x) ≠ 0 := by linarith [hx']
      have hs0 : ((s : ℝ) - s') ≠ 0 := sub_ne_zero.mpr fun h => hss (Subtype.ext h.symm)
      by_cases hc0 : c = x
      · right
        have : d = s := hA (by rw [← huv, hc0, hs])
        rw [hc0] at hc'; rw [this] at hd'
        have e1 : (u : ℝ) * (z - x) = 0 := by linarith
        have e2 : ((v : ℝ) - 1) * (s - s') = 0 := by linarith
        exact ⟨Subtype.ext (by simpa [hz0] using e1),
          Subtype.ext (by simpa [hs0, sub_eq_zero] using e2)⟩
      by_cases hc1 : c = z
      · left
        have : d = s' := hA (by rw [← huv, hc1, hs'])
        rw [hc1] at hc'; rw [this] at hd'
        have e1 : ((u : ℝ) - 1) * (z - x) = 0 := by linarith
        have e2 : (v : ℝ) * (s - s') = 0 := by linarith
        exact ⟨Subtype.ext (by simpa [hz0, sub_eq_zero] using e1),
          Subtype.ext (by simpa [hs0] using e2)⟩
      · refine absurd (by rw [huv]; exact mem_range_self d) (hg c ?_ ?_)
        · refine lt_of_le_of_ne ?_ (Ne.symm hc0)
          show (x : ℝ) ≤ c; rw [hc']; nlinarith
        · refine lt_of_le_of_ne ?_ hc1
          show (c : ℝ) ≤ z; rw [hc']; nlinarith
    have h2 := hJ _ hc (by
      rw [range_cat]
      exact union_subset ((range_sub _ _ _).trans hr') ((range_sub _ _ _).trans hr))
    rw [h.cat he ((range_sub _ _ _).trans hr') ((range_sub _ _ _).trans hr),
      h.sub_symm hr s s'] at h2
    exact (mul_inv_eq_one.mp h2).symm
  let W : Set I := {t | ∃ s : I, A s = A' t ∧ τ (sub A 0 s) = τ (sub A' 0 t)}
  have step : ∀ t s t' s' : I, A s = A' t → A s' = A' t' → τ (sub A 0 s) = τ (sub A' 0 t) →
      τ (sub A s s') = τ (sub A' t t') → t' ∈ W := by
    intro t s t' s' e1 e2 e3 e4
    refine ⟨s', e2, ?_⟩
    rw [← h.sub_mul hr 0 s s', ← h.sub_mul hr' 0 t t', e3, e4]
  have hZ : IsClosed (A' ⁻¹' range A) := (isCompact_range A.continuous).isClosed.preimage A'.continuous
  have hW : IsClosed W := by
    rw [← closure_subset_iff_isClosed]
    intro t ht
    have htZ : t ∈ A' ⁻¹' range A := hZ.closure_subset_iff.mpr (by
      rintro t ⟨s, hs, -⟩; exact ⟨s, hs⟩) ht
    obtain ⟨s, hs⟩ := htZ
    obtain ⟨δ, hδ, hδ'⟩ := loc t s hs
    obtain ⟨t', ⟨s', e1, e2⟩, ht'⟩ := Metric.mem_closure_iff.mp ht δ hδ
    have h2 := hδ' t' s' (by rw [dist_comm]; exact ht') e1
    refine step t' s' t s e1 hs e2 ?_
    rw [h.sub_symm hr s s', h.sub_symm hr' t t', h2]
  have key : (1 : ℝ) ∈ Subtype.val '' W := by
    have hc : IsClosed (Subtype.val '' W) := isClosed_Icc.isClosedEmbedding_subtypeVal.isClosedMap _ hW
    refine (hc.inter isClosed_Icc).mem_of_ge_of_forall_exists_gt (a := 0) (b := 1) ?_ zero_le_one ?_
    · refine ⟨0, ⟨0, h0, ?_⟩, rfl⟩
      have e1 := h.sub_mul hr 0 0 0
      have e2 := h.sub_mul hr' 0 0 0
      rw [mul_eq_left] at e1 e2
      simpa using e1.trans e2.symm
    · rintro _ ⟨⟨x, ⟨s, e1, e2⟩, rfl⟩, -, hx1⟩
      obtain ⟨δ, hδ, hδ'⟩ := loc x s e1
      by_cases hz : ∃ z : I, x < z ∧ dist z x < δ ∧ A' z ∈ range A
      · obtain ⟨z, h2, h3, s', h4⟩ := hz
        exact ⟨z, ⟨z, step x s z s' e1 h4 e2 (hδ' z s' h3 h4), rfl⟩, h2, z.2.2⟩
      · push Not at hz
        have hK : IsCompact (A' ⁻¹' range A ∩ {z : I | x < z ∧ δ ≤ dist z x}) := by
          have : A' ⁻¹' range A ∩ {z : I | x < z ∧ δ ≤ dist z x} =
              A' ⁻¹' range A ∩ {z : I | x ≤ z ∧ δ ≤ dist z x} := by
            ext z
            constructor
            · rintro ⟨a, b, c⟩; exact ⟨a, b.le, c⟩
            · rintro ⟨a, b, c⟩
              refine ⟨a, lt_of_le_of_ne b ?_, c⟩
              rintro rfl; rw [dist_self] at c; linarith
          rw [this]
          refine (hZ.inter (IsClosed.inter ?_ ?_)).isCompact
          · exact isClosed_le continuous_const continuous_subtype_val
          · exact isClosed_le continuous_const (continuous_id.dist continuous_const)
        have h1x : x < 1 := hx1
        have h1Z : A' 1 ∈ range A := ⟨1, h1⟩
        obtain ⟨z, ⟨⟨s', h4⟩, h2, h3⟩, hmin⟩ := hK.exists_isLeast ⟨1, h1Z, h1x, by
          by_contra h; exact hz 1 h1x (not_le.mp h) h1Z⟩
        refine ⟨z, ⟨z, step x s z s' e1 h4 e2 (gap x z s s' h2 e1 h4 ?_), rfl⟩, h2, z.2.2⟩
        intro t hxt htz htZ
        have := hmin ⟨htZ, hxt, by by_contra h; exact hz t hxt (not_le.mp h) htZ⟩
        exact absurd htz (not_lt.mpr this)
  obtain ⟨t, ⟨s, e1, e2⟩, ht⟩ := key
  have ht1 : t = 1 := Subtype.ext ht
  subst ht1
  have hs1 : s = 1 := hA (e1.trans h1.symm)
  subst hs1
  simpa [sub_zero_one] using e2
end Planar
end p1
section p3
abbrev ins (F : Set ℂ) : Set ℂ := PaperLib.GraphMinor.Surface.inner F
abbrev ous (F : Set ℂ) : Set ℂ := PaperLib.GraphMinor.Surface.outer F
abbrev cins (F : Set ℂ) : Set ℂ := PaperLib.GraphMinor.Surface.closedInner F
abbrev JP (F : Set ℂ) : Prop := PaperLib.GraphMinor.Surface.IsJordanParts F
theorem jc_homeo {c : C(I, ℂ)} (hc : JC c) : Nonempty (Circle ≃ₜ range c) := by
  have h2 : ((1 / 2 : ℝ)) ∈ I := ⟨by norm_num, by norm_num⟩
  let m : I := ⟨1 / 2, h2⟩
  have ha : ∀ s, ∃ u : I, sub c (0 : I) m s = c u ∧ (u : ℝ) = s / 2 := fun s => by
    obtain ⟨u, h3, h4⟩ := sub_at c 0 m s
    exact ⟨u, h3, by rw [h4]; simp [m]; ring⟩
  have hb : ∀ s, ∃ u : I, sub c (1 : I) m s = c u ∧ (u : ℝ) = 1 - s / 2 := fun s => by
    obtain ⟨u, h3, h4⟩ := sub_at c 1 m s
    exact ⟨u, h3, by rw [h4]; simp [m]; ring⟩
  have hai : Function.Injective (sub c (0 : I) m) := by
    intro s t hst
    obtain ⟨u, h3, h4⟩ := ha s
    obtain ⟨v, h5, h6⟩ := ha t
    rw [h3, h5] at hst
    have h7 := s.2.2; have h8 := t.2.2
    rcases hc.2 _ _ hst with h | ⟨h, h'⟩ | ⟨h, h'⟩
    · exact Subtype.ext (by rw [h] at h4; linarith)
    · rw [h'] at h6; simp only [Icc.coe_one] at h6; linarith
    · rw [h] at h4; simp only [Icc.coe_one] at h4; linarith
  have hbi : Function.Injective (sub c (1 : I) m) := by
    intro s t hst
    obtain ⟨u, h3, h4⟩ := hb s
    obtain ⟨v, h5, h6⟩ := hb t
    rw [h3, h5] at hst
    have h7 := s.2.2; have h8 := t.2.2
    rcases hc.2 _ _ hst with h | ⟨h, h'⟩ | ⟨h, h'⟩
    · exact Subtype.ext (by rw [h] at h4; linarith)
    · rw [h] at h4; simp only [Icc.coe_zero] at h4; linarith
    · rw [h'] at h6; simp only [Icc.coe_zero] at h6; linarith
  have key := PaperLib.GraphMinor.Surface.oArc_of_two_arcs (a := sub c (0 : I) m)
    (b := sub c (1 : I) m) ⟨(sub c (0 : I) m).continuous, hai⟩ ⟨(sub c (1 : I) m).continuous, hbi⟩
    (by rw [sub_at0, sub_at0]; exact hc.1) (by rw [sub_at1, sub_at1]) (fun s t hst => by
      obtain ⟨u, h3, h4⟩ := ha s
      obtain ⟨v, h5, h6⟩ := hb t
      rw [h3, h5] at hst
      have h7 := s.2.2; have h8 := t.2.2; have h9 := s.2.1; have h10 := t.2.1
      rcases hc.2 _ _ hst with h | ⟨h, h'⟩ | ⟨h, h'⟩
      · right
        rw [h] at h4
        exact ⟨Subtype.ext (show (s : ℝ) = 1 by linarith), Subtype.ext (show (t : ℝ) = 1 by linarith)⟩
      · left
        rw [h] at h4; rw [h'] at h6; simp only [Icc.coe_zero, Icc.coe_one] at h4 h6
        exact ⟨Subtype.ext (show (s : ℝ) = 0 by linarith), Subtype.ext (show (t : ℝ) = 0 by linarith)⟩
      · rw [h] at h4; simp only [Icc.coe_one] at h4; linarith)
  have hr : range (sub c (0 : I) m) ∪ range (sub c (1 : I) m) = range c := by
    apply subset_antisymm (union_subset (range_sub _ _ _) (range_sub _ _ _))
    rintro _ ⟨t, rfl⟩
    have h0 := t.2.1; have h1 := t.2.2
    by_cases ht : (t : ℝ) ≤ 1 / 2
    · left
      refine ⟨⟨2 * t, by linarith, by linarith⟩, ?_⟩
      obtain ⟨u, h3, h4⟩ := ha ⟨2 * t, by linarith, by linarith⟩
      rw [h3]; congr 1; exact Subtype.ext (by rw [h4]; simp)
    · right
      push Not at ht
      refine ⟨⟨2 - 2 * t, by linarith, by linarith⟩, ?_⟩
      obtain ⟨u, h3, h4⟩ := hb ⟨2 - 2 * t, by linarith, by linarith⟩
      rw [h3]; congr 1; exact Subtype.ext (by rw [h4]; ring)
  rw [hr] at key
  exact key
theorem JC.jp {c : C(I, ℂ)} (hc : JC c) : JP (range c) :=
  let ⟨φ⟩ := jc_homeo hc
  PaperLib.GraphMinor.Surface.isJordanParts φ
theorem jc_match {c c' : C(I, ℂ)} (hc : JC c) (hc' : JC c') : ∃ h k : ℂ → ℂ,
    PaperLib.GraphMinor.Surface.BdMatch (range c) (range c') h k ∧ (∀ t, h (c t) = c' t) ∧
      ∀ t, k (c' t) = c t := by
  classical
  have mk : ∀ {c c' : C(I, ℂ)}, JC c → JC c' → ∃ h : ℂ → ℂ, (∀ t, h (c t) = c' t) ∧
      ContinuousOn h (range c) := by
    intro c c' hc hc'
    have hh : ∀ s t, c s = c t → c' s = c' t := by
      intro s t hst
      rcases hc.2 s t hst with h | ⟨h, h'⟩ | ⟨h, h'⟩
      · rw [h]
      · rw [h, h', hc'.1]
      · rw [h, h', hc'.1]
    let h : ℂ → ℂ := fun z => if hz : ∃ t, c t = z then c' hz.choose else 0
    have h1 : ∀ t, h (c t) = c' t := by
      intro t
      have hz : ∃ s, c s = c t := ⟨t, rfl⟩
      simp only [h, dif_pos hz]
      exact hh _ _ hz.choose_spec
    refine ⟨h, h1, ?_⟩
    have hq : IsQuotientMap (rangeFactorization c) :=
      (c.continuous.rangeFactorization).isClosedMap.isQuotientMap
        (c.continuous.rangeFactorization) rangeFactorization_surjective
    rw [continuousOn_iff_continuous_domRestrict, hq.continuous_iff]
    refine c'.continuous.congr fun t => ?_
    exact (h1 t).symm
  obtain ⟨h, h1, h2⟩ := mk hc hc'
  obtain ⟨k, k1, k2⟩ := mk hc' hc
  refine ⟨h, k, ⟨?_, ?_, ?_, ?_, h2, k2⟩, h1, k1⟩
  · rintro _ ⟨t, rfl⟩; rw [h1]; exact mem_range_self t
  · rintro _ ⟨t, rfl⟩; rw [k1]; exact mem_range_self t
  · rintro _ ⟨t, rfl⟩; rw [h1, k1]
  · rintro _ ⟨t, rfl⟩; rw [k1, h1]
theorem sch_in {c c' : C(I, ℂ)} (hc : JC c) (hc' : JC c') : ∃ f g : ℂ → ℂ,
    PaperLib.GraphMinor.Surface.BdMatch (cins (range c)) (cins (range c')) f g ∧
      ∀ t, f (c t) = c' t := by
  classical
  obtain ⟨h, k, m, h1, -⟩ := jc_match hc hc'
  obtain ⟨Ψ, hΨ⟩ := PaperLib.GraphMinor.Surface.exists_homeomorph_closedInner (jc_homeo hc)
    (jc_homeo hc') m
  refine ⟨fun z => if hz : z ∈ cins (range c) then (Ψ ⟨z, hz⟩).1 else 0,
    fun z => if hz : z ∈ cins (range c') then (Ψ.symm ⟨z, hz⟩).1 else 0,
    ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro z hz; simp only [dif_pos hz]; exact (Ψ ⟨z, hz⟩).2
  · intro z hz; simp only [dif_pos hz]; exact (Ψ.symm ⟨z, hz⟩).2
  · intro z hz; simp only [dif_pos hz, dif_pos (Ψ ⟨z, hz⟩).2]; simp
  · intro z hz; simp only [dif_pos hz, dif_pos (Ψ.symm ⟨z, hz⟩).2]; simp
  · rw [continuousOn_iff_continuous_domRestrict]
    refine (continuous_subtype_val.comp Ψ.continuous).congr fun z => ?_
    simp
  · rw [continuousOn_iff_continuous_domRestrict]
    refine (continuous_subtype_val.comp Ψ.symm.continuous).congr fun z => ?_
    simp
  · intro t
    have hz : c t ∈ cins (range c) := Or.inr (mem_range_self t)
    simp only [dif_pos hz]
    rw [hΨ ⟨c t, hz⟩ (mem_range_self t)]
    exact h1 t
theorem exists_bump {v : ℂ} (hv : ‖v‖ < 1) :
    ∃ h : ℂ ≃ₜ ℂ, h 0 = v ∧ ∀ z, 1 ≤ ‖z‖ → h z = z := by
  let f : ℂ → ℂ := fun z => z + (max 0 (1 - ‖z‖) : ℝ) • v
  have hf : ApproximatesLinearOn f (ContinuousLinearEquiv.refl ℝ ℂ : ℂ →L[ℝ] ℂ) univ ⟨‖v‖, norm_nonneg v⟩ := by
    intro x _ y _
    have : f x - f y - (ContinuousLinearEquiv.refl ℝ ℂ : ℂ →L[ℝ] ℂ) (x - y) =
        (max 0 (1 - ‖x‖) - max 0 (1 - ‖y‖)) • v := by
      simp [f, sub_smul]; ring
    rw [this, norm_smul, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg v)
    rw [Real.norm_eq_abs]
    calc |max 0 (1 - ‖x‖) - max 0 (1 - ‖y‖)| ≤ |(1 - ‖x‖) - (1 - ‖y‖)| := by
          have := abs_max_sub_max_le_abs (1 - ‖x‖) (1 - ‖y‖) 0
          rwa [max_comm _ (0 : ℝ), max_comm _ (0 : ℝ)] at this
      _ = |‖y‖ - ‖x‖| := by congr 1; ring
      _ ≤ ‖y - x‖ := abs_norm_sub_norm_le y x
      _ = ‖x - y‖ := norm_sub_rev _ _
  have hc : Subsingleton ℂ ∨ (⟨‖v‖, norm_nonneg v⟩ : NNReal) <
      ‖((ContinuousLinearEquiv.refl ℝ ℂ).symm : ℂ →L[ℝ] ℂ)‖₊⁻¹ := by
    right
    have h1 : ‖((ContinuousLinearEquiv.refl ℝ ℂ).symm : ℂ →L[ℝ] ℂ)‖₊ = 1 := by
      have : ((ContinuousLinearEquiv.refl ℝ ℂ).symm : ℂ →L[ℝ] ℂ) = ContinuousLinearMap.id ℝ ℂ := by
        ext; simp
      rw [this]; exact ContinuousLinearMap.nnnorm_id
    rw [h1, inv_one]
    exact hv
  refine ⟨hf.toHomeomorph f hc, ?_, fun z hz => ?_⟩
  · show f 0 = v; simp [f]
  · show f z = z
    simp [f, max_eq_left (show 1 - ‖z‖ ≤ 0 by linarith)]
end p3
section p4
theorem ins_eq {F B B' : Set ℂ} (hJ : JP F) (hB : IsOpen B) (hB' : IsOpen B')
    (hd : Disjoint B B') (hu : Fᶜ = B ∪ B') (hBc : IsPreconnected B)
    (hBb : Bornology.IsBounded B) (hne : B.Nonempty) : ins F = B := by
  obtain ⟨x, hx⟩ := hne
  have hxF : x ∈ Fᶜ := by rw [hu]; exact Or.inl hx
  have hBF : B ⊆ Fᶜ := by rw [hu]; exact subset_union_left
  have hK : connectedComponentIn Fᶜ x ⊆ B :=
    isPreconnected_connectedComponentIn.subset_left_of_subset_union hB hB' hd
      ((connectedComponentIn_subset _ _).trans hu.subset) ⟨x, mem_connectedComponentIn hxF, hx⟩
  have hxi : x ∈ ins F := ⟨hxF, hBb.subset hK⟩
  apply subset_antisymm
  · exact hJ.isConnected_inner.isPreconnected.subset_left_of_subset_union hB hB' hd
      (fun z hz => hu.subset hz.1) ⟨x, hxi, hx⟩
  · exact hJ.subset_inner hBc (disjoint_left.mpr fun z hz hzF => hBF hz hzF) ⟨x, hx, hxi⟩
def circ : C(I, ℂ) := ⟨fun t => (Circle.exp (2 * Real.pi * t) : ℂ), by fun_prop⟩
theorem circ_apply (t : I) : circ t = (Circle.exp (2 * Real.pi * t) : ℂ) := rfl
theorem norm_circ (t : I) : ‖circ t‖ = 1 := Circle.norm_coe _
theorem jc_circ : JC circ := by
  refine ⟨by simp [circ_apply], fun s t hst => ?_⟩
  rw [circ_apply, circ_apply] at hst
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp (Circle.ext hst)
  have hp := Real.pi_pos
  have h1 : (s : ℝ) = t + m := by
    have : 2 * Real.pi * s = 2 * Real.pi * (t + m) := by rw [hm]; ring
    exact mul_left_cancel₀ (by positivity) this
  have hs0 := s.2.1; have hs1 := s.2.2; have ht0 := t.2.1; have ht1 := t.2.2
  have hm1 : m ≤ 1 := by
    by_contra h; push Not at h
    have : (2 : ℝ) ≤ m := by exact_mod_cast h
    linarith
  have hm0 : -1 ≤ m := by
    by_contra h; push Not at h
    have h' : m ≤ -2 := by omega
    have : (m : ℝ) ≤ -2 := by exact_mod_cast h'
    linarith
  interval_cases m
  · right; left
    push_cast at h1
    exact ⟨Subtype.ext (show (s : ℝ) = 0 by linarith), Subtype.ext (show (t : ℝ) = 1 by linarith)⟩
  · left; push_cast at h1; exact Subtype.ext (by linarith)
  · right; right
    push_cast at h1
    exact ⟨Subtype.ext (show (s : ℝ) = 1 by linarith), Subtype.ext (show (t : ℝ) = 0 by linarith)⟩
theorem exists_circ {z : ℂ} (hz : ‖z‖ = 1) : ∃ t, circ t = z := by
  let c : Circle := ⟨z, mem_sphere_zero_iff_norm.mpr hz⟩
  have hp := Real.pi_pos
  obtain ⟨x, hx⟩ : ∃ x, Circle.exp x = c := Circle.exp_surjective c
  let y := toIcoMod (show 0 < 2 * Real.pi by positivity) 0 x
  have hy := toIcoMod_mem_Ico (show 0 < 2 * Real.pi by positivity) 0 x
  have hy' : Circle.exp y = c := by
    rw [← hx, Circle.exp_eq_exp]
    refine ⟨-toIcoDiv (show 0 < 2 * Real.pi by positivity) 0 x, ?_⟩
    have := self_sub_toIcoDiv_zsmul (show 0 < 2 * Real.pi by positivity) 0 x
    simp only [y]; rw [← this, zsmul_eq_mul]; push_cast; ring
  refine ⟨⟨y / (2 * Real.pi), div_nonneg hy.1 (by positivity), ?_⟩, ?_⟩
  · rw [div_le_one (by positivity)]; have := hy.2; simp only [zero_add] at this; exact this.le
  · rw [circ_apply]
    have : 2 * Real.pi * (y / (2 * Real.pi)) = y := by field_simp
    simp only [this]; rw [hy']
theorem range_circ : range circ = sphere (0 : ℂ) 1 := by
  ext z
  rw [mem_sphere_zero_iff_norm]
  exact ⟨by rintro ⟨t, rfl⟩; exact norm_circ t, fun h => exists_circ h⟩
theorem image_ins {c : C(I, ℂ)} (hc : JC c) (Ψ : ℂ ≃ₜ ℂ) (hΨ : ∀ t, Ψ (circ t) = c t) :
    ins (range c) = Ψ '' ball 0 1 := by
  have hr : range c = Ψ '' sphere 0 1 := by
    rw [← range_circ, ← range_comp]; congr 1; ext t; exact (hΨ t).symm
  refine ins_eq hc.jp (Ψ.isOpenMap _ isOpen_ball)
    (Ψ.isOpenMap _ (isOpen_lt continuous_const continuous_norm : IsOpen {z : ℂ | 1 < ‖z‖})) ?_ ?_ ?_ ?_ ?_
  · rw [disjoint_image_iff Ψ.injective, disjoint_left]
    intro z hz hz'
    rw [mem_ball_zero_iff] at hz; exact lt_asymm hz hz'
  · rw [hr, ← image_compl_eq Ψ.bijective, ← image_union]; congr 1
    ext z; simp only [mem_compl_iff, mem_sphere_zero_iff_norm, mem_union, mem_ball_zero_iff, mem_ofPred_eq]
    exact ⟨fun h => lt_or_gt_of_ne h, fun h => h.elim (fun h => h.ne) fun h => h.ne'⟩
  · exact (convex_ball _ _).isPreconnected.image _ Ψ.continuous.continuousOn
  · exact ((isCompact_closedBall (0 : ℂ) 1).image Ψ.continuous).isBounded.subset
      (image_mono ball_subset_closedBall)
  · exact ⟨Ψ 0, 0, by simp, rfl⟩
theorem ins_circ : ins (range circ) = ball 0 1 := by
  have := image_ins jc_circ (Homeomorph.refl ℂ) fun t => rfl
  simpa using this
def invc (c : C(I, ℂ)) (w : ℂ) (h : ∀ t, c t ≠ w) : C(I, ℂ) :=
  ⟨fun t => (c t - w)⁻¹, (c.continuous.sub continuous_const).inv₀ fun t => sub_ne_zero.mpr (h t)⟩
theorem invc_apply (c : C(I, ℂ)) (w : ℂ) (h : ∀ t, c t ≠ w) (t : I) :
    invc c w h t = (c t - w)⁻¹ := rfl
theorem jc_invc {c : C(I, ℂ)} (hc : JC c) (w : ℂ) (h : ∀ t, c t ≠ w) : JC (invc c w h) := by
  refine ⟨by rw [invc_apply, invc_apply, hc.1], fun s t hst => hc.2 s t ?_⟩
  rw [invc_apply, invc_apply] at hst
  exact sub_left_injective (inv_injective hst)
theorem ex_inner {c : C(I, ℂ)} (hc : JC c) {w : ℂ} (hw : w ∈ ins (range c))
    (h : ∀ t, c t ≠ w) : 0 ∈ ins (range (invc c w h)) ∧
      ∀ z, z ≠ 0 → (z ∈ cins (range (invc c w h)) ↔ w + z⁻¹ ∉ ins (range c)) := by
  have hJ := hc.jp
  have hJ' := (jc_invc hc w h).jp
  set F := range c with hF
  set F' := range (invc c w h) with hF'
  have hou : ∀ y, y ∈ ous F ↔ y ∉ ins F ∧ y ∉ F := by
    intro y
    constructor
    · exact fun hy => ⟨fun h => disjoint_left.mp hJ.disjoint h hy, hy.1⟩
    · rintro ⟨h1, h2⟩
      have : y ∈ ins F ∪ ous F := by rw [hJ.union_eq]; exact h2
      exact this.resolve_left h1
  have hF'm : ∀ z, z ∈ F' ↔ z ≠ 0 ∧ w + z⁻¹ ∈ F := by
    intro z
    constructor
    · rintro ⟨t, rfl⟩
      rw [invc_apply]
      exact ⟨inv_ne_zero (sub_ne_zero.mpr (h t)), t, by rw [inv_inv]; ring⟩
    · rintro ⟨h0, t, ht⟩
      exact ⟨t, by rw [invc_apply, ht, add_sub_cancel_left, inv_inv]⟩
  have hcontAt : ∀ z : ℂ, z ≠ 0 → ContinuousAt (fun z => w + z⁻¹) z := fun z hz =>
    continuousAt_const.add (continuousAt_inv₀ hz)
  obtain ⟨R, hR⟩ := (hJ.isCompact_closure_inner.isBounded).subset_closedBall w
  have hfar : ∀ z : ℂ, z ≠ 0 → ‖z‖ * (|R| + 1) < 1 → w + z⁻¹ ∈ ous F := by
    intro z hz hz'
    rw [hou]
    have h1 : w + z⁻¹ ∉ ins F ∪ F := by
      intro h1
      have h2 := hR h1
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_inv] at h2
      have h3 := norm_pos_iff.mpr hz
      have h4 : 1 ≤ R * ‖z‖ := by
        have := mul_le_mul_of_nonneg_right h2 h3.le
        rwa [inv_mul_cancel₀ h3.ne'] at this
      have h5 : R * ‖z‖ ≤ ‖z‖ * (|R| + 1) := by nlinarith [le_abs_self R]
      linarith
    exact ⟨fun h2 => h1 (Or.inl h2), fun h2 => h1 (Or.inr h2)⟩
  let B : Set ℂ := {z | z = 0 ∨ w + z⁻¹ ∈ ous F}
  let B' : Set ℂ := {z | z ≠ 0 ∧ w + z⁻¹ ∈ ins F}
  have hBo : IsOpen B := by
    rw [isOpen_iff_mem_nhds]
    intro z hz
    by_cases h0 : z = 0
    · subst h0
      have hpos : 0 < 1 / (|R| + 1) := by positivity
      refine Filter.mem_of_superset (ball_mem_nhds (0 : ℂ) hpos) fun y hy => ?_
      by_cases hy0 : y = 0
      · exact Or.inl hy0
      · refine Or.inr (hfar y hy0 ?_)
        rw [mem_ball_zero_iff, lt_div_iff₀ (by positivity)] at hy
        exact hy
    · have hz' : w + z⁻¹ ∈ ous F := hz.resolve_left h0
      filter_upwards [(hcontAt z h0).preimage_mem_nhds (hJ.isOpen_outer.mem_nhds hz')] with y hy
      exact Or.inr hy
  have hB'o : IsOpen B' := by
    rw [isOpen_iff_mem_nhds]
    rintro z ⟨h0, hz⟩
    filter_upwards [(hcontAt z h0).preimage_mem_nhds (hJ.isOpen_inner.mem_nhds hz),
      isOpen_ne.mem_nhds h0] with y hy hy'
    exact ⟨hy', hy⟩
  have hd : Disjoint B B' := by
    rw [disjoint_left]
    rintro z (h1 | h1) ⟨h2, h3⟩
    · exact h2 h1
    · exact disjoint_left.mp hJ.disjoint h3 h1
  have hu : F'ᶜ = B ∪ B' := by
    ext z
    rw [mem_compl_iff, hF'm]
    constructor
    · intro hz
      by_cases h0 : z = 0
      · exact Or.inl (Or.inl h0)
      · by_cases h1 : w + z⁻¹ ∈ ins F
        · exact Or.inr ⟨h0, h1⟩
        · exact Or.inl (Or.inr ((hou _).mpr ⟨h1, fun h2 => hz ⟨h0, h2⟩⟩))
    · rintro ((h1 | h1) | ⟨h1, h2⟩) ⟨h3, h4⟩
      · exact h3 h1
      · exact ((hou _).mp h1).2 h4
      · exact h2.1 h4
  have hBb : Bornology.IsBounded B := by
    obtain ⟨ε, hε, hε'⟩ := Metric.isOpen_iff.mp hJ.isOpen_inner w hw
    refine (isBounded_closedBall (x := (0 : ℂ)) (r := ε⁻¹)).subset fun z hz => ?_
    rw [mem_closedBall_zero_iff]
    rcases hz with rfl | hz
    · simp [hε.le]
    · by_contra hlt; push Not at hlt
      have hz0 : 0 < ‖z‖ := lt_trans (by positivity) hlt
      refine ((hou _).mp hz).1 (hε' ?_)
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_inv]
      exact inv_lt_of_inv_lt₀ hε hlt
  have hBc : IsPreconnected B := by
    have h1 : IsPreconnected ((fun y => (y - w)⁻¹) '' ous F) := by
      refine hJ.isConnected_outer.isPreconnected.image _ fun y hy => ?_
      refine ContinuousAt.continuousWithinAt ?_
      refine ContinuousAt.inv₀ (by fun_prop) (sub_ne_zero.mpr ?_)
      rintro rfl
      exact disjoint_left.mp hJ.disjoint hw hy
    refine h1.subset_closure ?_ ?_
    · rintro _ ⟨y, hy, rfl⟩
      right; rw [inv_inv, add_sub_cancel]; exact hy
    · intro z hz
      rw [_root_.mem_closure_iff]
      intro U hU hzU
      obtain ⟨y, ⟨hyU, hyB⟩, hy0⟩ := (dense_compl_singleton (0 : ℂ)).inter_open_nonempty (U ∩ B)
        (hU.inter hBo) ⟨z, hzU, hz⟩
      refine ⟨y, hyU, w + y⁻¹, hyB.resolve_left hy0, ?_⟩
      show (w + y⁻¹ - w)⁻¹ = y
      rw [add_sub_cancel_left, inv_inv]
  have key : ins F' = B := ins_eq hJ' hBo hB'o hd hu hBc hBb ⟨0, Or.inl rfl⟩
  refine ⟨by rw [key]; exact Or.inl rfl, fun z hz => ?_⟩
  show z ∈ ins F' ∪ F' ↔ _
  rw [key]
  constructor
  · rintro (h1 | h1) h2
    · exact ((hou _).mp (h1.resolve_left hz)).1 h2
    · exact h2.1 ((hF'm z).mp h1).2
  · intro h1
    by_cases h2 : w + z⁻¹ ∈ F
    · exact Or.inr ((hF'm z).mpr ⟨hz, h2⟩)
    · exact Or.inl (Or.inr ((hou _).mpr ⟨h1, h2⟩))
end p4
section p2
theorem sub_z {M : Type*} [TopologicalSpace M] (γ : C(I, M)) (a b : ℝ) :
    sub γ a b 0 = γ (projIcc 0 1 zero_le_one a) := by simp [sub_apply]
theorem sub_o {M : Type*} [TopologicalSpace M] (γ : C(I, M)) (a b : ℝ) :
    sub γ a b 1 = γ (projIcc 0 1 zero_le_one b) := by simp [sub_apply]
theorem pot_of_jordan {H : Type*} [Group H] {O : Set ℂ} {τ : C(I, ℂ) → H} (hO : IsOpen O)
    (h : IsTr O τ) (hJ : ∀ c, JC c → range c ⊆ O → τ c = 1) (γ : C(I, ℂ)) (hγ : range γ ⊆ O)
    (hcl : γ 0 = γ 1) : τ γ = 1 := by
  classical
  set x0 := γ 0 with hx0def
  have hx0 : x0 ∈ O := hγ (mem_range_self 0)
  set V := connectedComponentIn O x0 with hV
  have hVo : IsOpen V := hO.connectedComponentIn
  have hVO : V ⊆ O := connectedComponentIn_subset _ _
  have hx0V : x0 ∈ V := mem_connectedComponentIn hx0
  have hVc : IsPathConnected V := (hVo.isConnected_iff_isPathConnected).mp
    ⟨⟨x0, hx0V⟩, isPreconnected_connectedComponentIn⟩
  have hγV : range γ ⊆ V :=
    (isPreconnected_range γ.continuous).subset_connectedComponentIn (mem_range_self 0) hγ
  have hh := h.mono hVO
  have hJ' : ∀ c, JC c → range c ⊆ V → τ c = 1 := fun c h1 h2 => hJ c h1 (h2.trans hVO)
  let θ : ℂ → H := fun y => if hy : ∃ A : C(I, ℂ), Function.Injective A ∧ A 0 = x0 ∧ A 1 = y ∧
    range A ⊆ V then τ hy.choose else 1
  have hθ : ∀ A : C(I, ℂ), Function.Injective A → A 0 = x0 → range A ⊆ V → θ (A 1) = τ A := by
    intro A h1 h2 h3
    have hy : ∃ B : C(I, ℂ), Function.Injective B ∧ B 0 = x0 ∧ B 1 = A 1 ∧ range B ⊆ V :=
      ⟨A, h1, h2, rfl, h3⟩
    simp only [θ, dif_pos hy]
    obtain ⟨g1, g2, g3, g4⟩ := hy.choose_spec
    exact arcs_eq hVo hh hJ' _ _ g1 h1 g4 h3 (g2.trans h2.symm) g3
  have hθ0 : θ x0 = 1 := by
    simp only [θ]
    rw [dif_neg]
    rintro ⟨A, h1, h2, h3, -⟩
    exact zero_ne_one (h1 (h2.trans h3.symm))
  have near : ∀ x ∈ V, ∃ r > 0, ball x r ⊆ V ∧ ∀ y ∈ ball x r, ∀ y' ∈ ball x r,
      τ (sg y y') = (θ y)⁻¹ * θ y' := by
    intro x hx
    obtain ⟨R0, hR0, hR0V⟩ := Metric.isOpen_iff.mp hVo x hx
    obtain ⟨R, hR, hRV, hRx⟩ : ∃ R > 0, closedBall x R ⊆ V ∧ (x0 ≠ x → R < dist x0 x) := by
      by_cases hxx : x0 = x
      · exact ⟨R0 / 2, by positivity, (closedBall_subset_ball (by linarith)).trans hR0V,
          fun h => absurd hxx h⟩
      · have hd := dist_pos.mpr hxx
        refine ⟨min (R0 / 2) (dist x0 x / 2), by positivity,
          (closedBall_subset_ball ?_).trans hR0V, fun _ => ?_⟩
        · exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
        · exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
    suffices hs : ∃ e ∈ closedBall x R, ∃ c : H, ∀ y ∈ ball x R, θ y = c * τ (sg e y) by
      obtain ⟨e, he, c, hc⟩ := hs
      refine ⟨R, hR, ball_subset_closedBall.trans hRV, fun y hy y' hy' => ?_⟩
      have h1 := star_pot (hh.mono hRV) he ((convex_closedBall x R).starConvex he) (sg y y')
        (sg_mem (convex_closedBall x R) (ball_subset_closedBall hy) (ball_subset_closedBall hy'))
      rw [h1, sg_zero, sg_one, hc y hy, hc y' hy']
      group
    by_cases hxx : x0 = x
    · refine ⟨x, mem_closedBall_self hR.le, 1, fun y hy => ?_⟩
      rw [one_mul]
      by_cases hyx : x = y
      · rw [← hyx, sg_self, hh.const hx, ← hxx, hθ0]
      · have := hθ (sg x y) (sg_inj hyx) (by rw [sg_zero, hxx])
          ((sg_mem (convex_closedBall x R) (mem_closedBall_self hR.le)
            (ball_subset_closedBall hy)).trans hRV)
        rwa [sg_one] at this
    · obtain ⟨p, hp⟩ := hVc.joinedIn x0 hx0V x hx
      obtain ⟨A0, hAc, hAi, hA0, hA1, hAr⟩ :=
        PaperLib.GraphMinor.Surface.exists_arc_of_path p.continuous
          (by rw [p.source, p.target]; exact hxx)
      rw [p.source] at hA0; rw [p.target] at hA1
      let A : C(I, ℂ) := ⟨A0, hAc⟩
      have hAi' : Function.Injective A := hAi
      have hA0' : A 0 = x0 := hA0
      have hA1' : A 1 = x := hA1
      have hAV : range A ⊆ V := by
        refine Subset.trans hAr ?_
        rintro _ ⟨t, rfl⟩; exact hp t
      have ivt : ∀ t : I, dist (A t) x ≤ R → ∃ c : I, c ≤ t ∧ dist (A c) x = R := by
        intro t ht
        have hf : Continuous fun u : I => dist (sub A (0 : I) t u) x := by fun_prop
        obtain ⟨u, hu⟩ := mem_range_of_exists_le_of_exists_ge (c := R) hf
          ⟨1, by simpa using ht⟩ ⟨0, by
            have : sub A (0 : I) t 0 = x0 := by rw [sub_at0, hA0']
            rw [this]; exact (hRx hxx).le⟩
        obtain ⟨c, hc, hc'⟩ := sub_at A 0 t u
        refine ⟨c, ?_, by rw [← hc]; exact hu⟩
        show (c : ℝ) ≤ t
        rw [hc']
        have := u.2.2; have := t.2.1; simp; nlinarith
      have hSc : IsCompact {t : I | dist (A t) x = R} :=
        (isClosed_eq (by fun_prop) continuous_const).isCompact
      obtain ⟨t1, ht1, hmin⟩ := hSc.exists_isLeast (by
        obtain ⟨c, -, hc⟩ := ivt 1 (by rw [hA1', dist_self]; exact hR.le)
        exact ⟨c, hc⟩)
      have ht1' : dist (A t1) x = R := ht1
      have hfar : ∀ t, dist (A t) x ≤ R → t1 ≤ t := by
        intro t ht
        obtain ⟨c, hc, hc'⟩ := ivt t ht
        exact (hmin hc').trans hc
      have h01 : (0 : I) ≠ t1 := by
        rintro rfl
        rw [hA0'] at ht1'; exact (hRx hxx).ne' ht1'
      have hsV := (range_sub A (0 : I) t1).trans hAV
      have hecl : A t1 ∈ closedBall x R := ht1'.le
      refine ⟨A t1, hecl, τ (sub A (0 : I) t1), fun y hy => ?_⟩
      have hey : A t1 ≠ y := by
        rintro rfl; rw [mem_ball, ht1'] at hy; exact lt_irrefl _ hy
      have hsg := sg_mem (convex_closedBall x R) hecl (ball_subset_closedBall hy)
      have he : sub A (0 : I) t1 1 = sg (A t1) y 0 := by rw [sub_at1, sg_zero]
      have hci : Function.Injective (cat _ _ he) := by
        refine cat_inj (sub_inj hAi' h01) (sg_inj hey) he fun s t hst => ?_
        obtain ⟨c, hc, hc'⟩ := sub_at A 0 t1 s
        have h2 : dist (A c) x ≤ R := by
          rw [← hc, hst]; exact hsg (mem_range_self t)
        have h3 : (t1 : ℝ) ≤ c := hfar c h2
        have h4 : (0 : ℝ) < t1 := lt_of_le_of_ne t1.2.1 fun h => h01 (Subtype.ext h)
        have h5 : s = 1 := by
          refine Subtype.ext (le_antisymm s.2.2 ?_)
          rw [hc'] at h3
          simp only [Icc.coe_zero, zero_add, sub_zero] at h3
          show (1 : ℝ) ≤ s
          by_contra hlt; push Not at hlt; nlinarith
        refine ⟨h5, ?_⟩
        rw [h5, sub_at1] at hst
        exact (sg_inj hey (by rw [sg_zero]; exact hst)).symm
      have h2 := hθ (cat _ _ he) hci (by rw [cat_zero, sub_at0, hA0'])
        (by rw [range_cat]; exact union_subset hsV (hsg.trans hRV))
      rw [cat_one, sg_one] at h2
      rw [h2, hh.cat he hsV (hsg.trans hRV)]
  choose! r hr hrV hrθ using near
  have hcov : range γ ⊆ ⋃ x : V, ball x.1 (r x.1) := by
    rintro _ ⟨t, rfl⟩
    have ht := hγV (mem_range_self t)
    exact mem_iUnion.mpr ⟨⟨_, ht⟩, mem_ball_self (hr _ ht)⟩
  have hsubV : (⋃ x : V, ball x.1 (r x.1)) ⊆ V := iUnion_subset fun x => hrV x.1 x.2
  have key := path_induction (O := fun x : V => ball x.1 (r x.1))
    (RO.of_open fun x => isOpen_ball) (fun δ => τ δ = (θ (δ 0))⁻¹ * θ (δ 1))
    (fun x δ hδ => by
      show τ δ = _
      rw [convex_path (hh.mono (hrV x.1 x.2)) (convex_ball _ _) δ hδ]
      exact hrθ x.1 x.2 _ (hδ (mem_range_self 0)) _ (hδ (mem_range_self 1)))
    (fun δ a b c hδ h1 h2 => by
      show τ (sub δ a c) = _
      rw [← hh.sub_mul (hδ.trans hsubV) a b c, h1, h2, sub_z, sub_z, sub_z, sub_o, sub_o, sub_o]
      group) γ hcov
  have key' : τ γ = (θ (γ 0))⁻¹ * θ (γ 1) := key
  rw [key', ← hcl, inv_mul_cancel]
end p2
section p5
theorem sch {c : C(I, ℂ)} (hc : JC c) : ∃ Ψ : ℂ ≃ₜ ℂ, ∀ t, Ψ (circ t) = c t := by
  classical
  obtain ⟨w, hw⟩ := hc.jp.isConnected_inner.nonempty
  have hcw : ∀ t, c t ≠ w := fun t h => hw.1 (h ▸ mem_range_self t)
  have h0w : ∀ t, circ t ≠ 0 := fun t h => by have := norm_circ t; rw [h] at this; simp at this
  obtain ⟨f, g, ⟨f1, g1, gf, fg, fc, gc⟩, fb⟩ := sch_in hc jc_circ
  obtain ⟨F, G, ⟨F1, G1, GF, FG, Fc, Gc⟩, Fb⟩ :=
    sch_in (jc_invc hc w hcw) (jc_invc jc_circ 0 h0w)
  obtain ⟨hE0, hE⟩ := ex_inner hc hw hcw
  have hri : range (invc circ 0 h0w) = sphere 0 1 := by
    ext z
    rw [mem_sphere_zero_iff_norm]
    constructor
    · rintro ⟨t, rfl⟩
      rw [invc_apply, sub_zero, norm_inv, norm_circ, inv_one]
    · intro h
      obtain ⟨t, ht⟩ := exists_circ (z := z⁻¹) (by rw [norm_inv, h, inv_one])
      exact ⟨t, by rw [invc_apply, sub_zero, ht, inv_inv]⟩
  have hci : cins (range circ) = closedBall 0 1 := by
    show ins (range circ) ∪ range circ = _
    rw [ins_circ, range_circ, ball_union_sphere]
  have hci' : cins (range (invc circ 0 h0w)) = closedBall 0 1 := by
    rw [hri, ← range_circ, hci]
  have h0in : (0 : ℂ) ∈ cins (range (invc c w hcw)) := Or.inl hE0
  have hv : ‖F 0‖ < 1 := by
    have h1 : ‖F 0‖ ≤ 1 := by
      have := F1 h0in; rw [hci', mem_closedBall_zero_iff] at this; exact this
    refine lt_of_le_of_ne h1 fun h2 => ?_
    have h3 : F 0 ∈ range (invc circ 0 h0w) := by rw [hri, mem_sphere_zero_iff_norm]; exact h2
    obtain ⟨t, ht⟩ := h3
    have h4 : invc c w hcw t = 0 := by
      rw [← GF (Or.inr (mem_range_self t)), Fb, ht, GF h0in]
    rw [invc_apply] at h4
    exact inv_ne_zero (sub_ne_zero.mpr (hcw t)) h4
  obtain ⟨h, h0, h1⟩ := exists_bump hv
  have hs1 : ∀ p, 1 ≤ ‖p‖ → h.symm p = p := fun p hp => (h.symm_apply_eq).mpr (h1 p hp).symm
  have hle : ∀ p, ‖p‖ ≤ 1 → ‖h p‖ ≤ 1 := by
    intro p hp; by_contra hlt; push Not at hlt
    have := h.injective (h1 _ hlt.le)
    rw [this] at hlt; linarith
  have hle' : ∀ p, ‖p‖ ≤ 1 → ‖h.symm p‖ ≤ 1 := by
    intro p hp; by_contra hlt; push Not at hlt
    have := h1 _ hlt.le
    rw [h.apply_symm_apply] at this
    rw [← this] at hlt; linarith
  let e1 : ℂ → ℂ := fun z => (h.symm (F (z - w)⁻¹))⁻¹
  let e2 : ℂ → ℂ := fun y => w + (G (h y⁻¹))⁻¹
  have A1 : ∀ z, z ∉ ins (range c) → z - w ≠ 0 ∧ (z - w)⁻¹ ∈ cins (range (invc c w hcw)) := by
    intro z hz
    have h2 : z - w ≠ 0 := sub_ne_zero.mpr fun h => hz (h ▸ hw)
    exact ⟨h2, (hE _ (inv_ne_zero h2)).mpr (by rw [inv_inv, add_sub_cancel]; exact hz)⟩
  have A2 : ∀ z, z ∉ ins (range c) → h.symm (F (z - w)⁻¹) ≠ 0 ∧
      ‖h.symm (F (z - w)⁻¹)‖ ≤ 1 := by
    intro z hz
    obtain ⟨h2, h3⟩ := A1 z hz
    constructor
    · intro h4
      rw [h.symm_apply_eq, h0] at h4
      exact inv_ne_zero h2 (GF.injOn h3 h0in h4)
    · apply hle'
      have := F1 h3; rw [hci', mem_closedBall_zero_iff] at this; exact this
  have A3 : ∀ z, z ∉ ins (range c) → 1 ≤ ‖e1 z‖ ∧ e2 (e1 z) = z := by
    intro z hz
    obtain ⟨h2, h3⟩ := A1 z hz
    obtain ⟨h4, h5⟩ := A2 z hz
    constructor
    · show 1 ≤ ‖(h.symm (F (z - w)⁻¹))⁻¹‖
      rw [norm_inv]; exact (one_le_inv₀ (norm_pos_iff.mpr h4)).mpr h5
    · show w + (G (h ((h.symm (F (z - w)⁻¹))⁻¹)⁻¹))⁻¹ = z
      rw [inv_inv, h.apply_symm_apply, GF h3, inv_inv, add_sub_cancel]
  have B1 : ∀ y, 1 ≤ ‖y‖ → h y⁻¹ ∈ cins (range (invc circ 0 h0w)) ∧ G (h y⁻¹) ≠ 0 := by
    intro y hy
    have hy0 : y ≠ 0 := by rintro rfl; simp at hy; linarith
    have h2 : h y⁻¹ ∈ cins (range (invc circ 0 h0w)) := by
      rw [hci', mem_closedBall_zero_iff]
      apply hle; rw [norm_inv]; exact inv_le_one_of_one_le₀ hy
    refine ⟨h2, fun h3 => ?_⟩
    have h4 : h y⁻¹ = h 0 := by rw [← FG h2, h3, h0]
    exact inv_ne_zero hy0 (h.injective h4)
  have B2 : ∀ y, 1 ≤ ‖y‖ → e2 y ∉ ins (range c) ∧ e1 (e2 y) = y := by
    intro y hy
    obtain ⟨h2, h3⟩ := B1 y hy
    constructor
    · have := (hE _ h3).mp (G1 h2); exact this
    · show (h.symm (F (w + (G (h y⁻¹))⁻¹ - w)⁻¹))⁻¹ = y
      rw [add_sub_cancel_left, inv_inv, FG h2, h.symm_apply_apply, inv_inv]
  have C1 : ∀ t, e1 (c t) = circ t := by
    intro t
    show (h.symm (F (c t - w)⁻¹))⁻¹ = circ t
    have := Fb t; rw [invc_apply, invc_apply, sub_zero] at this
    rw [this, hs1 _ (by rw [norm_inv, norm_circ, inv_one]), inv_inv]
  have hcn : ∀ t, c t ∉ ins (range c) := fun t h => h.1 (mem_range_self t)
  have C2 : ∀ t, e2 (circ t) = c t := fun t => by rw [← C1, (A3 _ (hcn t)).2]
  have C3 : ∀ t, g (circ t) = c t := fun t => by rw [← fb, gf (Or.inr (mem_range_self t))]
  let Φ : ℂ → ℂ := fun z => if z ∈ ins (range c) then f z else e1 z
  let Φ' : ℂ → ℂ := fun y => if ‖y‖ < 1 then g y else e2 y
  have hinsf : ∀ z ∈ ins (range c), ‖f z‖ < 1 := by
    intro z hz
    have h2 := f1 (Or.inl hz : z ∈ cins (range c))
    rw [hci, mem_closedBall_zero_iff] at h2
    refine lt_of_le_of_ne h2 fun h3 => ?_
    obtain ⟨t, ht⟩ := exists_circ h3
    rw [← fb] at ht
    have := gf.injOn (Or.inr (mem_range_self t)) (Or.inl hz) ht
    exact hcn t (this ▸ hz)
  have hgins : ∀ y, ‖y‖ < 1 → g y ∈ ins (range c) := by
    intro y hy
    have h2 : y ∈ cins (range circ) := by rw [hci, mem_closedBall_zero_iff]; exact hy.le
    refine (g1 h2).resolve_right ?_
    rintro ⟨t, ht⟩
    have : circ t = y := by rw [← fb, ht, fg h2]
    rw [← this, norm_circ] at hy; exact lt_irrefl _ hy
  have hl : Function.LeftInverse Φ' Φ := by
    intro z
    by_cases hz : z ∈ ins (range c)
    · simp only [Φ, Φ', if_pos hz, if_pos (hinsf z hz)]
      exact gf (Or.inl hz)
    · simp only [Φ, Φ', if_neg hz, if_neg (not_lt.mpr (A3 z hz).1)]
      exact (A3 z hz).2
  have hrr : Function.RightInverse Φ' Φ := by
    intro y
    by_cases hy : ‖y‖ < 1
    · simp only [Φ, Φ', if_pos hy, if_pos (hgins y hy)]
      exact fg (by rw [hci, mem_closedBall_zero_iff]; exact hy.le)
    · simp only [Φ, Φ', if_neg hy, if_neg (B2 y (not_lt.mp hy)).1]
      exact (B2 y (not_lt.mp hy)).2
  have hcΦ : Continuous Φ := by
    have hu : cins (range c) ∪ (ins (range c))ᶜ = univ :=
      eq_univ_of_forall fun z => by
        by_cases hz : z ∈ ins (range c)
        · exact Or.inl (Or.inl hz)
        · exact Or.inr hz
    rw [← continuousOn_univ, ← hu]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hc.jp.isCompact_closure_inner.isClosed
      hc.jp.isOpen_inner.isClosed_compl
    · refine fc.congr fun z hz => ?_
      by_cases hz' : z ∈ ins (range c)
      · simp only [Φ, if_pos hz']
      · obtain ⟨t, rfl⟩ := hz.resolve_left hz'
        simp only [Φ, if_neg hz']; rw [C1, fb]
    · refine ContinuousOn.congr (f := e1) ?_ fun z hz => by simp only [Φ, if_neg hz]
      refine ContinuousOn.inv₀ ?_ fun z hz => (A2 z hz).1
      refine h.symm.continuous.comp_continuousOn (Fc.comp ?_ fun z hz => (A1 z hz).2)
      exact ContinuousOn.inv₀ (by fun_prop) fun z hz => (A1 z hz).1
  have hcΦ' : Continuous Φ' := by
    have hu : closedBall (0 : ℂ) 1 ∪ {y | 1 ≤ ‖y‖} = univ :=
      eq_univ_of_forall fun z => by
        rcases le_total ‖z‖ 1 with hz | hz
        · exact Or.inl (mem_closedBall_zero_iff.mpr hz)
        · exact Or.inr hz
    rw [← continuousOn_univ, ← hu]
    refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_closedBall
      (isClosed_le continuous_const continuous_norm)
    · refine (hci ▸ gc).congr fun y hy => ?_
      rw [mem_closedBall_zero_iff] at hy
      by_cases hy' : ‖y‖ < 1
      · simp only [Φ', if_pos hy']
      · obtain ⟨t, rfl⟩ := exists_circ (le_antisymm hy (not_lt.mp hy'))
        simp only [Φ', if_neg hy']; rw [C2, C3]
    · refine ContinuousOn.congr (f := e2) ?_ fun y hy => by
        simp only [Φ', if_neg (not_lt.mpr (show 1 ≤ ‖y‖ from hy))]
      refine continuousOn_const.add (ContinuousOn.inv₀ ?_ fun y hy => (B1 y hy).2)
      refine Gc.comp (h.continuous.comp_continuousOn ?_) fun y hy => (B1 y hy).1
      refine ContinuousOn.inv₀ continuousOn_id fun y hy => ?_
      rintro rfl
      have : (1 : ℝ) ≤ ‖(0 : ℂ)‖ := hy
      simp at this; linarith
  refine ⟨⟨⟨Φ', Φ, hrr, hl⟩, hcΦ', hcΦ⟩, fun t => ?_⟩
  show Φ' (circ t) = c t
  simp only [Φ', norm_circ, lt_irrefl, if_false]
  exact C2 t
theorem JC.comp {c : C(I, ℂ)} (hc : JC c) (h : ℂ ≃ₜ ℂ) : JC ((h : C(ℂ, ℂ)).comp c) :=
  ⟨congrArg h hc.1, fun s t hst => hc.2 s t (h.injective hst)⟩
theorem range_hcomp (c : C(I, ℂ)) (h : ℂ ≃ₜ ℂ) : range ((h : C(ℂ, ℂ)).comp c) = h '' range c := by
  rw [← range_comp]; rfl
theorem ins_image {c : C(I, ℂ)} (hc : JC c) (h : ℂ ≃ₜ ℂ) :
    ins (h '' range c) = h '' ins (range c) := by
  have hJ := hc.jp
  have hJ' := (hc.comp h).jp
  rw [range_hcomp] at hJ'
  refine ins_eq hJ' (h.isOpenMap _ hJ.isOpen_inner) (h.isOpenMap _ hJ.isOpen_outer)
    ((disjoint_image_iff h.injective).mpr hJ.disjoint) ?_
    (hJ.isConnected_inner.isPreconnected.image _ h.continuous.continuousOn)
    ((hJ.isCompact_closure_inner.image h.continuous).isBounded.subset
      (image_mono subset_union_left)) (hJ.isConnected_inner.nonempty.image _)
  rw [← image_compl_eq h.bijective, ← hJ.union_eq, image_union]
theorem cins_image {c : C(I, ℂ)} (hc : JC c) (h : ℂ ≃ₜ ℂ) :
    cins (h '' range c) = h '' cins (range c) := by
  show ins _ ∪ _ = h '' (ins _ ∪ _)
  rw [ins_image hc h, image_union]
theorem ins_nested {F F' : Set ℂ} (hJ : JP F) (hJ' : JP F') (h : F' ⊆ ins F) :
    cins F' ⊆ ins F := by
  have h1 : IsPreconnected (closure (ous F)) := hJ.isConnected_outer.isPreconnected.closure
  have h2 : closure (ous F) = ous F ∪ F := hJ.closure_outer
  have h3 : Disjoint (closure (ous F)) F' := by
    rw [h2, disjoint_left]
    rintro z (hz | hz) hz'
    · exact disjoint_left.mp hJ.disjoint (h hz') hz
    · exact (h hz').1 hz
  have h4 : closure (ous F) ⊆ ous F' := by
    refine hJ'.subset_outer h1 h3 ?_
    by_contra hne
    refine hJ.not_isBounded_outer (hJ'.isBounded_inner.subset fun z hz => ?_)
    have h5 : z ∈ ins F' ∪ ous F' := by
      rw [hJ'.union_eq]; exact fun h6 => disjoint_left.mp h3 (subset_closure hz) h6
    exact h5.resolve_right fun h6 => hne ⟨z, subset_closure hz, h6⟩
  intro z hz
  by_contra hz'
  have h5 : z ∈ closure (ous F) := by
    rw [h2]
    by_cases h6 : z ∈ F
    · exact Or.inr h6
    · have : z ∈ ins F ∪ ous F := by rw [hJ.union_eq]; exact h6
      exact Or.inl (this.resolve_left hz')
  have h6 := h4 h5
  rcases hz with hz | hz
  · exact disjoint_left.mp hJ'.disjoint hz h6
  · exact h6.1 hz
end p5
section g1
structure Gl (Sg S : Type) [TopologicalSpace Sg] [TopologicalSpace S] (k : ℕ) where
  a : Fin k × Bool → C(ℂ, Sg)
  a_inj : ∀ j z j' z', ‖z‖ ≤ 2 → ‖z'‖ ≤ 2 → a j z = a j' z' → j = j' ∧ z = z'
  a_open : ∀ j (O : Set ℂ), IsOpen O → O ⊆ ball 0 2 → IsOpen (a j '' O)
  q : C(↥{x : Sg | ∀ j z, ‖z‖ < 1 → a j z ≠ x}, S)
  q_surj : Function.Surjective q
  q_eq : ∀ x y, q x = q y ↔ x = y ∨ ∃ i u, ‖u‖ = 1 ∧
    ((x.1 = a (i, false) u ∧ y.1 = a (i, true) u) ∨
      (x.1 = a (i, true) u ∧ y.1 = a (i, false) u))
theorem IsTr.part {M N H : Type*} [TopologicalSpace M] [TopologicalSpace N] [Group H] {O : Set M}
    (r : C(↥O, N)) {τ : C(I, N) → H} {O' : Set N} (h : IsTr O' τ) (hr : ∀ x, r x ∈ O')
    (d : C(I, M) → H) : IsTr O (fun γ : C(I, M) => open Classical in
      if hγ : ∀ t, γ t ∈ O then τ (r.comp ⟨fun t => ⟨γ t, hγ t⟩, by fun_prop⟩) else d γ) := by
  intro F hF
  have hF' : ∀ x, F x ∈ O := fun x => hF (mem_range_self x)
  obtain ⟨θ, hθ⟩ := h (r.comp ⟨fun x => ⟨F x, hF' x⟩, by fun_prop⟩)
    (by rintro _ ⟨x, rfl⟩; exact hr _)
  refine ⟨θ, fun x y => ?_⟩
  have h1 : ∀ t, seg F x y t ∈ O := fun t => hF' _
  simp only [h1, implies_true, dite_true]
  rw [← hθ]
  rfl
namespace Gl
variable {Sg S : Type} [TopologicalSpace Sg] [TopologicalSpace S] {k : ℕ} (g : Gl Sg S k)
abbrev Fm : Set Sg := {x : Sg | ∀ j z, ‖z‖ < 1 → g.a j z ≠ x}
theorem mem_Fm {j : Fin k × Bool} {z : ℂ} (h1 : 1 ≤ ‖z‖) (h2 : ‖z‖ ≤ 2) : g.a j z ∈ g.Fm := by
  intro j' z' hz' he
  obtain ⟨-, h⟩ := g.a_inj j' z' j z (by linarith) h2 he
  rw [h] at hz'; linarith
theorem isClosed_Fm : IsClosed g.Fm := by
  have h : g.Fmᶜ = ⋃ j, g.a j '' ball 0 1 := by
    ext x
    simp only [mem_compl_iff, mem_ofPred_eq, mem_iUnion, mem_image, mem_ball_zero_iff]
    push Not
    rfl
  rw [← isOpen_compl_iff, h]
  exact isOpen_iUnion fun j => g.a_open j _ isOpen_ball (ball_subset_ball (by norm_num))
instance [CompactSpace Sg] : CompactSpace ↥g.Fm := isCompact_iff_compactSpace.mp
  g.isClosed_Fm.isCompact
def nb (j : Fin k × Bool) : Set ↥g.Fm := {x | ∃ z, ‖z‖ < 2 ∧ x.1 = g.a j z}
theorem isOpen_nb (j : Fin k × Bool) : IsOpen (g.nb j) := by
  have h : g.nb j = Subtype.val ⁻¹' (g.a j '' ball 0 2) := by
    ext x
    simp only [nb, mem_ofPred_eq, mem_preimage, mem_image, mem_ball_zero_iff]
    exact ⟨fun ⟨z, h, h'⟩ => ⟨z, h, h'.symm⟩, fun ⟨z, h, h'⟩ => ⟨z, h, h'.symm⟩⟩
  rw [h]
  exact (g.a_open j _ isOpen_ball le_rfl).preimage continuous_subtype_val
theorem nb_ge {j : Fin k × Bool} {x : ↥g.Fm} {z : ℂ} (h : x.1 = g.a j z) : 1 ≤ ‖z‖ := by
  by_contra h'
  exact x.2 j z (by linarith) h.symm
theorem nb_disj {j j' : Fin k × Bool} {x : ↥g.Fm} (h : x ∈ g.nb j) (h' : x ∈ g.nb j') :
    j = j' := by
  obtain ⟨z, hz, e⟩ := h
  obtain ⟨z', hz', e'⟩ := h'
  exact (g.a_inj j z j' z' hz.le hz'.le (e ▸ e')).1
theorem a_lift [T2Space Sg] {X : Type*} [TopologicalSpace X] (j : Fin k × Bool) (γ : C(X, Sg))
    (h : ∀ t, ∃ z, ‖z‖ ≤ 2 ∧ γ t = g.a j z) :
    ∃ ζ : C(X, ℂ), ∀ t, ‖ζ t‖ ≤ 2 ∧ γ t = g.a j (ζ t) := by
  let f : C(↥(closedBall (0 : ℂ) 2), Sg) := ⟨fun z => g.a j z.1, by fun_prop⟩
  have hf : Function.Injective f := fun z z' e => Subtype.ext
    (g.a_inj j z.1 j z'.1 (mem_closedBall_zero_iff.mp z.2) (mem_closedBall_zero_iff.mp z'.2) e).2
  obtain ⟨δ, hδ⟩ := lift_inj f hf γ (fun t => by
    obtain ⟨z, hz, e⟩ := h t
    exact ⟨⟨z, mem_closedBall_zero_iff.mpr hz⟩, e.symm⟩)
  exact ⟨⟨fun t => (δ t).1, by fun_prop⟩, fun t =>
    ⟨mem_closedBall_zero_iff.mp (δ t).2, (hδ t).symm⟩⟩
theorem nb_lift [T2Space Sg] {X : Type*} [TopologicalSpace X] (j : Fin k × Bool)
    (γ : C(X, ↥g.Fm)) (h : ∀ t, γ t ∈ g.nb j) :
    ∃ ζ : C(X, ℂ), ∀ t, 1 ≤ ‖ζ t‖ ∧ ‖ζ t‖ < 2 ∧ (γ t).1 = g.a j (ζ t) := by
  obtain ⟨ζ, hζ⟩ := g.a_lift j ⟨fun t => (γ t).1, by fun_prop⟩ (fun t => by
    obtain ⟨z, hz, e⟩ := h t
    exact ⟨z, hz.le, e⟩)
  refine ⟨ζ, fun t => ⟨g.nb_ge (hζ t).2, ?_, (hζ t).2⟩⟩
  obtain ⟨z, hz, e⟩ := h t
  rw [← (g.a_inj j z j (ζ t) hz.le (hζ t).1 (e ▸ (hζ t).2)).2]
  exact hz
def O0 : Set S := {s | ∀ i b u (h : ‖u‖ = 1), g.q ⟨g.a (i, b) u, g.mem_Fm h.ge (by linarith)⟩ ≠ s}
def col (i : Fin k) : Set S := {s | ∃ b, ∃ x ∈ g.nb (i, b), g.q x = s}
variable [CompactSpace Sg] [T2Space Sg] [T2Space S]
omit [T2Space Sg] in
theorem q_quot : IsQuotientMap g.q :=
  g.q.continuous.isClosedMap.isQuotientMap g.q.continuous g.q_surj
omit [CompactSpace Sg] [T2Space Sg] [T2Space S] in
theorem mem_O0 (x : ↥g.Fm) : g.q x ∈ g.O0 ↔ ∀ j u, ‖u‖ = 1 → x.1 ≠ g.a j u := by
  constructor
  · rintro h ⟨i, b⟩ u hu e
    exact h i b u hu (congrArg g.q (Subtype.ext e.symm))
  · intro h i b u hu e
    rcases (g.q_eq _ _).mp e with e | ⟨i', u', hu', e | e⟩
    · exact h (i, b) u hu (congrArg Subtype.val e).symm
    · exact h _ u' hu' e.2
    · exact h _ u' hu' e.2
omit [CompactSpace Sg] [T2Space Sg] [T2Space S] in
theorem mem_col (x : ↥g.Fm) (i : Fin k) : g.q x ∈ g.col i ↔ ∃ b, x ∈ g.nb (i, b) := by
  constructor
  · rintro ⟨b, y, ⟨z, hz, ey⟩, e⟩
    rcases (g.q_eq _ _).mp e with e | ⟨i', u', hu', e | e⟩
    · exact ⟨b, z, hz, by rw [← e, ey]⟩
    · have := g.a_inj _ _ _ _ hz.le (by linarith) (ey ▸ e.1)
      have hi : i = i' := congrArg Prod.fst this.1
      exact ⟨true, u', by linarith, hi ▸ e.2⟩
    · have := g.a_inj _ _ _ _ hz.le (by linarith) (ey ▸ e.1)
      have hi : i = i' := congrArg Prod.fst this.1
      exact ⟨false, u', by linarith, hi ▸ e.2⟩
  · rintro ⟨b, h⟩
    exact ⟨b, x, h, rfl⟩
omit [T2Space Sg] in
theorem isOpen_col (i : Fin k) : IsOpen (g.col i) := by
  rw [← g.q_quot.isOpen_preimage]
  have : g.q ⁻¹' g.col i = ⋃ b, g.nb (i, b) := by
    ext x; rw [mem_preimage, mem_col, mem_iUnion]
  rw [this]
  exact isOpen_iUnion fun b => g.isOpen_nb _
theorem isOpen_O0 : IsOpen g.O0 := by
  rw [← g.q_quot.isOpen_preimage]
  have : (g.q ⁻¹' g.O0)ᶜ = ⋃ j, Subtype.val ⁻¹' (g.a j '' sphere 0 1) := by
    ext x
    simp only [mem_compl_iff, mem_preimage, mem_O0, mem_iUnion, mem_image, mem_sphere_zero_iff_norm]
    push Not
    exact ⟨fun ⟨j, u, h, e⟩ => ⟨j, u, h, e.symm⟩, fun ⟨j, u, h, e⟩ => ⟨j, u, h, e.symm⟩⟩
  rw [← isClosed_compl_iff, this]
  exact isClosed_iUnion_of_finite fun j => (((isCompact_sphere 0 1).image
    (g.a j).continuous).isClosed).preimage continuous_subtype_val
theorem exists_lift0 : ∃ l : C(↥g.O0, ↥g.Fm), (∀ s, g.q (l s) = s.1) ∧
    ∀ x (h : g.q x ∈ g.O0), l ⟨g.q x, h⟩ = x := by
  have hq := g.q_quot.restrictPreimage_isOpen g.isOpen_O0
  choose l hl using fun s : ↥g.O0 => g.q_surj s.1
  have hinj : ∀ x (h : g.q x ∈ g.O0), l ⟨g.q x, h⟩ = x := by
    intro x h
    rcases (g.q_eq _ _).mp (hl ⟨g.q x, h⟩) with e | ⟨i', u', hu', e | e⟩
    · exact e
    · exact absurd e.2 ((g.mem_O0 x).mp h _ _ hu')
    · exact absurd e.2 ((g.mem_O0 x).mp h _ _ hu')
  have hc : Continuous l := by
    rw [hq.continuous_iff]
    have : l ∘ (g.O0.restrictPreimage g.q) = Subtype.val := by
      ext x; exact congrArg Subtype.val (hinj x.1 x.2)
    rw [this]; fun_prop
  exact ⟨⟨l, hc⟩, hl, hinj⟩
omit [CompactSpace Sg] [T2Space Sg] [T2Space S] in
theorem cover_Fm (x : ↥g.Fm) : g.q x ∈ g.O0 ∨ ∃ j, x ∈ g.nb j := by
  by_cases h : g.q x ∈ g.O0
  · exact Or.inl h
  · rw [mem_O0] at h
    push Not at h
    obtain ⟨j, u, hu, e⟩ := h
    exact Or.inr ⟨j, u, by linarith, e⟩
def cv : Option (Fin k × Bool) → Set ↥g.Fm
  | none => g.q ⁻¹' g.O0
  | some j => g.nb j
theorem cv_open (o) : IsOpen (g.cv o) := by
  cases o with
  | none => exact g.isOpen_O0.preimage g.q.continuous
  | some j => exact g.isOpen_nb j
omit [CompactSpace Sg] [T2Space Sg] [T2Space S] in
theorem cv_univ : ⋃ o, g.cv o = univ := by
  refine eq_univ_of_forall fun x => mem_iUnion.mpr ?_
  rcases g.cover_Fm x with h | ⟨j, h⟩
  · exact ⟨none, h⟩
  · exact ⟨some j, h⟩
omit [CompactSpace Sg] [T2Space Sg] [T2Space S] in
theorem side_lift (γ : C(I, ↥g.Fm)) (i : Fin k) (h : ∀ t, ∃ b, γ t ∈ g.nb (i, b)) :
    ∃ b, ∀ t, γ t ∈ g.nb (i, b) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨t1, h1⟩ := hcon false
  obtain ⟨t2, h2⟩ := hcon true
  have key : (univ : Set I) ⊆ γ ⁻¹' g.nb (i, false) ∪ γ ⁻¹' g.nb (i, true) := by
    intro t _
    obtain ⟨b, hb⟩ := h t
    cases b
    · exact Or.inl hb
    · exact Or.inr hb
  have h1' : γ t1 ∈ g.nb (i, true) := (key (mem_univ t1)).resolve_left h1
  have h2' : γ t2 ∈ g.nb (i, false) := (key (mem_univ t2)).resolve_right h2
  obtain ⟨t, -, ht⟩ := (isPreconnected_univ : IsPreconnected (univ : Set I)) _ _
    ((g.isOpen_nb _).preimage γ.continuous) ((g.isOpen_nb _).preimage γ.continuous) key
    ⟨t2, mem_univ _, h2'⟩ ⟨t1, mem_univ _, h1'⟩
  have := g.nb_disj ht.1 ht.2
  simp at this
theorem glueT {H : Type} [Group H] (τ : C(I, Sg) → H) (hτ : IsTr univ τ)
    (θ : Fin k × Bool → ℂ → H)
    (hθ : ∀ j (ζ : C(I, ℂ)), (∀ t, ‖ζ t‖ ≤ 2) →
      τ ((g.a j).comp ζ) = (θ j (ζ 0))⁻¹ * θ j (ζ 1)) (β : Fin k → H) :
    ∃ (T : C(I, S) → H) (G : Sg → H), IsTr univ T ∧
      (∀ γ : C(I, ↥g.Fm), T (g.q.comp γ) =
        (G (γ 0).1)⁻¹ * τ ((⟨Subtype.val, continuous_subtype_val⟩ : C(↥g.Fm, Sg)).comp γ) *
          G (γ 1).1) ∧
      (∀ x, (∀ i u, ‖u‖ = 1 → x ≠ g.a (i, true) u) → G x = 1) ∧
      ∀ i u, ‖u‖ = 1 → G (g.a (i, true) u) = (θ (i, true) u)⁻¹ * β i * θ (i, false) u := by
  classical
  obtain ⟨l, hl, hl'⟩ := g.exists_lift0
  let vl : C(↥g.Fm, Sg) := ⟨Subtype.val, continuous_subtype_val⟩
  obtain ⟨G, hG1, hG2⟩ : ∃ G : Sg → H, (∀ x, (∀ i u, ‖u‖ = 1 → x ≠ g.a (i, true) u) → G x = 1) ∧
      ∀ i u, ‖u‖ = 1 → G (g.a (i, true) u) = (θ (i, true) u)⁻¹ * β i * θ (i, false) u := by
    refine ⟨fun x => if h : ∃ i u, ‖u‖ = 1 ∧ x = g.a (i, true) u then
      (θ (h.choose, true) h.choose_spec.choose)⁻¹ * β h.choose *
        θ (h.choose, false) h.choose_spec.choose else 1, ?_, ?_⟩
    · intro x hx
      dsimp only
      rw [dif_neg]
      rintro ⟨i, u, hu, e⟩
      exact hx i u hu e
    · intro i u hu
      have h : ∃ i' u', ‖u'‖ = 1 ∧ g.a (i, true) u = g.a (i', true) u' := ⟨i, u, hu, rfl⟩
      dsimp only
      rw [dif_pos h]
      obtain ⟨h1, h2⟩ := h.choose_spec.choose_spec
      obtain ⟨h3, h4⟩ := g.a_inj _ _ _ _ (by linarith) (by linarith) h2
      have h5 : i = h.choose := congrArg Prod.fst h3
      rw [← h4]
      generalize h.choose = i' at h5
      subst h5
      rfl
  have hΘ : ∀ i, ∃ Θ : S → H, (∀ x : ↥g.Fm, ∀ z, ‖z‖ < 2 → x.1 = g.a (i, false) z →
      Θ (g.q x) = θ (i, false) z) ∧ (∀ x : ↥g.Fm, ∀ z, ‖z‖ < 2 → x.1 = g.a (i, true) z →
      Θ (g.q x) = (β i)⁻¹ * θ (i, true) z * G x.1) := by
    intro i
    refine ⟨fun s => if h : ∃ x : ↥g.Fm, ∃ z, ‖z‖ < 2 ∧ x.1 = g.a (i, false) z ∧ g.q x = s then
      θ (i, false) h.choose_spec.choose else if h : ∃ x : ↥g.Fm, ∃ z, ‖z‖ < 2 ∧
      x.1 = g.a (i, true) z ∧ g.q x = s then (β i)⁻¹ * θ (i, true) h.choose_spec.choose else 1,
      ?_, ?_⟩
    · intro x z hz e
      have h : ∃ x' : ↥g.Fm, ∃ z, ‖z‖ < 2 ∧ x'.1 = g.a (i, false) z ∧ g.q x' = g.q x :=
        ⟨x, z, hz, e, rfl⟩
      dsimp only
      rw [dif_pos h]
      obtain ⟨h1, h2, h3⟩ := h.choose_spec.choose_spec
      rcases (g.q_eq _ _).mp h3 with e' | ⟨i', u', hu', e' | e'⟩
      · have := g.a_inj _ _ _ _ h1.le hz.le (by rw [← h2, e', e])
        rw [this.2]
      · have := g.a_inj _ _ _ _ hz.le (by linarith) (e ▸ e'.2)
        simp at this
      · have := g.a_inj _ _ _ _ h1.le (by linarith) (h2 ▸ e'.1)
        simp at this
    · intro x z hz e
      dsimp only
      by_cases h : ∃ x' : ↥g.Fm, ∃ z, ‖z‖ < 2 ∧ x'.1 = g.a (i, false) z ∧ g.q x' = g.q x
      · rw [dif_pos h]
        obtain ⟨h1, h2, h3⟩ := h.choose_spec.choose_spec
        rcases (g.q_eq _ _).mp h3 with e' | ⟨i', u', hu', e' | e'⟩
        · have := g.a_inj _ _ _ _ h1.le hz.le (by rw [← h2, e', e])
          simp at this
        · have h4 := g.a_inj _ _ _ _ h1.le (by linarith) (h2 ▸ e'.1)
          have h5 := g.a_inj _ _ _ _ hz.le (by linarith) (e ▸ e'.2)
          have hi : i = i' := congrArg Prod.fst h4.1
          subst hi
          rw [e'.2, hG2 i u' hu', h4.2, h5.2]
          group
        · have := g.a_inj _ _ _ _ h1.le (by linarith) (h2 ▸ e'.1)
          simp at this
      · rw [dif_neg h]
        have h' : ∃ x' : ↥g.Fm, ∃ z, ‖z‖ < 2 ∧ x'.1 = g.a (i, true) z ∧ g.q x' = g.q x :=
          ⟨x, z, hz, e, rfl⟩
        rw [dif_pos h']
        obtain ⟨h1, h2, h3⟩ := h'.choose_spec.choose_spec
        have hz1 : ‖z‖ ≠ 1 := by
          intro hz1
          refine h ⟨⟨g.a (i, false) z, g.mem_Fm hz1.ge (by linarith)⟩, z, hz, rfl, ?_⟩
          rw [g.q_eq]
          exact Or.inr ⟨i, z, hz1, Or.inl ⟨rfl, e⟩⟩
        have hGx : G x.1 = 1 := by
          refine hG1 _ fun i' u' hu' e' => hz1 ?_
          have := g.a_inj _ _ _ _ hz.le (by linarith) (e ▸ e')
          rw [this.2, hu']
        rw [hGx, mul_one]
        rcases (g.q_eq _ _).mp h3 with e' | ⟨i', u', hu', e' | e'⟩
        · have := g.a_inj _ _ _ _ h1.le hz.le (by rw [← h2, e', e])
          rw [this.2]
        · have := g.a_inj _ _ _ _ h1.le (by linarith) (h2 ▸ e'.1)
          simp at this
        · have := g.a_inj _ _ _ _ hz.le (by linarith) (e ▸ e'.2)
          simp at this
  choose Θ hΘ1 hΘ2 using hΘ
  have hring : ∀ (i : Fin k) (b : Bool) (γ : C(I, ↥g.Fm)), (∀ t, γ t ∈ g.nb (i, b)) →
      (Θ i (g.q (γ 0)))⁻¹ * Θ i (g.q (γ 1)) = (G (γ 0).1)⁻¹ * τ (vl.comp γ) * G (γ 1).1 := by
    intro i b γ hγ
    obtain ⟨ζ, hζ⟩ := g.nb_lift _ γ hγ
    have h1 : vl.comp γ = (g.a (i, b)).comp ζ := by ext t; exact (hζ t).2.2
    rw [h1, hθ _ _ fun t => (hζ t).2.1.le]
    cases b with
    | false =>
      have hG0 : ∀ t, G (γ t).1 = 1 := fun t => hG1 _ fun i' u' hu' e' => by
        have := g.a_inj _ _ _ _ (hζ t).2.1.le (by linarith) ((hζ t).2.2 ▸ e')
        simp at this
      rw [hΘ1 i _ _ (hζ 0).2.1 (hζ 0).2.2, hΘ1 i _ _ (hζ 1).2.1 (hζ 1).2.2, hG0, hG0]
      group
    | true =>
      rw [hΘ2 i _ _ (hζ 0).2.1 (hζ 0).2.2, hΘ2 i _ _ (hζ 1).2.1 (hζ 1).2.2]
      group
  have hGO : ∀ x : ↥g.Fm, g.q x ∈ g.O0 → G x.1 = 1 := fun x hx =>
    hG1 _ fun i' u' hu' => (g.mem_O0 x).mp hx _ _ hu'
  let O : Option (Fin k) → Set S := fun o => o.elim g.O0 g.col
  let τs : Option (Fin k) → C(I, S) → H := fun o => o.elim
    (fun γ => if hγ : ∀ t, γ t ∈ g.O0 then
      τ ((vl.comp l).comp ⟨fun t => ⟨γ t, hγ t⟩, by fun_prop⟩) else 1)
    (fun i γ => (Θ i (γ 0))⁻¹ * Θ i (γ 1))
  have hlow : ∀ γ : C(I, ↥g.Fm), (∀ t, g.q (γ t) ∈ g.O0) → τs none (g.q.comp γ) =
      (G (γ 0).1)⁻¹ * τ (vl.comp γ) * G (γ 1).1 := by
    intro γ hγ
    have h1 : ∀ t, (g.q.comp γ) t ∈ g.O0 := hγ
    simp only [τs, Option.elim, h1, implies_true, dite_true]
    rw [hGO _ (hγ 0), hGO _ (hγ 1)]
    simp only [inv_one, one_mul, mul_one]
    congr 1
    ext t
    exact congrArg Subtype.val (hl' (γ t) (hγ t))
  have hO : ∀ o, IsOpen (O o) := by
    rintro (_ | i)
    · exact g.isOpen_O0
    · exact g.isOpen_col i
  have hlift : ∀ γ : C(I, S), (∀ t, γ t ∈ g.O0) → ∃ γ' : C(I, ↥g.Fm), γ = g.q.comp γ' := by
    intro γ hγ
    refine ⟨l.comp ⟨fun t => ⟨γ t, hγ t⟩, by fun_prop⟩, ?_⟩
    ext t
    exact (hl ⟨γ t, hγ t⟩).symm
  have hcomm : ∀ i (γ : C(I, S)), range γ ⊆ g.O0 ∩ g.col i → τs none γ = τs (some i) γ := by
    intro i γ hγ
    obtain ⟨γ', rfl⟩ := hlift γ fun t => (hγ (mem_range_self t)).1
    rw [hlow γ' fun t => (hγ (mem_range_self t)).1]
    obtain ⟨b, hb⟩ := g.side_lift γ' i fun t =>
      (g.mem_col _ i).mp (hγ (mem_range_self t)).2
    exact (hring i b γ' hb).symm
  have hag : ∀ o o' (γ : C(I, S)), range γ ⊆ O o ∩ O o' → τs o γ = τs o' γ := by
    rintro (_ | i) (_ | i') γ hγ
    · rfl
    · exact hcomm i' γ hγ
    · exact (hcomm i γ fun x hx => (hγ hx).symm).symm
    · have h0 := hγ (mem_range_self 0)
      obtain ⟨⟨b, x, hx, e⟩, h2⟩ := h0
      rw [← e] at h2
      obtain ⟨b', hb'⟩ := (g.mem_col x i').mp h2
      have : i = i' := congrArg Prod.fst (g.nb_disj hx hb')
      rw [this]
  obtain ⟨T, hT, hTe⟩ := vk (O := O) (τ := τs) hO (by
    rintro (_ | i)
    · exact IsTr.part (vl.comp l) hτ (fun _ => mem_univ _) (fun _ => 1)
    · exact IsTr.pot _ _) hag
  have hun : ⋃ o, O o = univ := by
    refine eq_univ_of_forall fun s => ?_
    obtain ⟨x, rfl⟩ := g.q_surj s
    rcases g.cover_Fm x with h | ⟨⟨i, b⟩, h⟩
    · exact mem_iUnion.mpr ⟨none, h⟩
    · exact mem_iUnion.mpr ⟨some i, (g.mem_col x i).mpr ⟨b, h⟩⟩
  rw [hun] at hT
  refine ⟨T, G, hT, ?_, hG1, hG2⟩
  intro γ
  refine path_induction (O := g.cv) (RO.of_open g.cv_open)
    (fun γ => T (g.q.comp γ) = (G (γ 0).1)⁻¹ * τ (vl.comp γ) * G (γ 1).1) ?_ ?_ γ
    (by rw [g.cv_univ]; exact subset_univ _)
  · rintro (_ | ⟨i, b⟩) γ hγ
    · have h1 : ∀ t, g.q (γ t) ∈ g.O0 := fun t => hγ (mem_range_self t)
      rw [hTe none (g.q.comp γ) (by rintro _ ⟨t, rfl⟩; exact h1 t), hlow γ h1]
    · have h1 : ∀ t, γ t ∈ g.nb (i, b) := fun t => hγ (mem_range_self t)
      rw [hTe (some i) (g.q.comp γ) (by
        rintro _ ⟨t, rfl⟩; exact (g.mem_col _ i).mpr ⟨b, h1 t⟩)]
      exact hring i b γ h1
  · intro γ a b c _ h1 h2
    have e1 : ∀ a b, g.q.comp (sub γ a b) = sub (g.q.comp γ) a b := fun a b => by
      ext t; simp [sub_apply]
    have e2 : ∀ a b, vl.comp (sub γ a b) = sub (vl.comp γ) a b := fun a b => by
      ext t; simp [sub_apply]
    have e3 : (sub γ a b) 1 = (sub γ b c) 0 := by simp [sub_apply]
    have e4 : (sub γ a b) 0 = (sub γ a c) 0 := by simp [sub_apply]
    have e5 : (sub γ b c) 1 = (sub γ a c) 1 := by simp [sub_apply]
    rw [e1, e2] at h1 h2 ⊢
    rw [← hT.sub_mul (subset_univ _) a b c, ← hτ.sub_mul (subset_univ _) a b c, h1, h2, e3, e4,
      e5]
    group
end Gl
end g1
section g2
namespace Gl
variable {Sg S : Type} [TopologicalSpace Sg] [TopologicalSpace S] {k : ℕ} (g : Gl Sg S k)
variable [CompactSpace Sg] [T2Space Sg] [T2Space S]
def pt (j : Fin k × Bool) (z : ℂ) (h : 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 2) : ↥g.Fm := ⟨g.a j z, g.mem_Fm h.1 h.2⟩
omit [CompactSpace Sg] [T2Space S] in
theorem modif {X : Type*} [TopologicalSpace X] (m : Fin k × Bool → C(X × ℂ, ℂ))
    (hm1 : ∀ j x z, 1 ≤ ‖z‖ → ‖z‖ ≤ 2 → 1 ≤ ‖m j (x, z)‖ ∧ ‖m j (x, z)‖ ≤ 2)
    (hm2 : ∀ j x z, ‖z‖ = 2 → m j (x, z) = z) :
    ∃ f : C(X × ↥g.Fm, ↥g.Fm), (∀ j x z (h : 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 2),
      f (x, g.pt j z h) = g.pt j (m j (x, z)) (hm1 j x z h.1 h.2)) ∧
      ∀ x y, (∀ j, y ∉ g.nb j) → f (x, y) = y := by
  classical
  let R : Fin k × Bool → Set ↥g.Fm := fun j => {y | ∃ z, ‖z‖ ≤ 2 ∧ y.1 = g.a j z}
  have hRc : ∀ j, IsClosed (R j) := by
    intro j
    have : R j = Subtype.val ⁻¹' (g.a j '' closedBall 0 2) := by
      ext y
      simp only [R, mem_ofPred_eq, mem_preimage, mem_image, mem_closedBall_zero_iff]
      exact ⟨fun ⟨z, h, e⟩ => ⟨z, h, e.symm⟩, fun ⟨z, h, e⟩ => ⟨z, h, e.symm⟩⟩
    rw [this]
    exact (((isCompact_closedBall 0 2).image (g.a j).continuous).isClosed).preimage
      continuous_subtype_val
  have hζ : ∀ j, ∃ ζ : C(↥(R j), ℂ), ∀ y, ‖ζ y‖ ≤ 2 ∧ y.1.1 = g.a j (ζ y) := fun j =>
    g.a_lift j ⟨fun y : ↥(R j) => y.1.1, by fun_prop⟩ fun y => y.2
  choose ζ hζ using hζ
  let f0 : X × ↥g.Fm → Sg := fun p => if h : ∃ j, p.2 ∈ R j then
    g.a h.choose (m h.choose (p.1, ζ h.choose ⟨p.2, h.choose_spec⟩)) else p.2.1
  have hf1 : ∀ j x (y : ↥g.Fm) (hy : y ∈ R j), f0 (x, y) = g.a j (m j (x, ζ j ⟨y, hy⟩)) := by
    intro j x y hy
    have h : ∃ j, y ∈ R j := ⟨j, hy⟩
    simp only [f0]
    rw [dif_pos h]
    have e1 := (hζ h.choose ⟨y, h.choose_spec⟩)
    have e2 := (hζ j ⟨y, hy⟩)
    have : h.choose = j := (g.a_inj _ _ _ _ e1.1 e2.1 (e1.2 ▸ e2.2)).1
    have key : ∀ j' (hj' : y ∈ R j'), j' = j →
        g.a j' (m j' (x, ζ j' ⟨y, hj'⟩)) = g.a j (m j (x, ζ j ⟨y, hy⟩)) := by
      rintro _ _ rfl; rfl
    exact key _ h.choose_spec this
  have hf2 : ∀ x (y : ↥g.Fm), (∀ j, y ∉ g.nb j) → f0 (x, y) = y.1 := by
    intro x y hy
    by_cases h : ∃ j, y ∈ R j
    · obtain ⟨j, hj⟩ := h
      rw [hf1 j x y hj]
      obtain ⟨h1, h2⟩ := hζ j ⟨y, hj⟩
      have h3 : ‖ζ j ⟨y, hj⟩‖ = 2 := by
        refine le_antisymm h1 (not_lt.mp fun h => hy j ⟨_, h, h2⟩)
      rw [hm2 j x _ h3]
      exact h2.symm
    · simp only [f0]; rw [dif_neg h]
  have hmem : ∀ p, f0 p ∈ g.Fm := by
    rintro ⟨x, y⟩
    by_cases h : ∃ j, y ∈ R j
    · obtain ⟨j, hj⟩ := h
      rw [hf1 j x y hj]
      have h1 := hζ j ⟨y, hj⟩
      have h2 := hm1 j x _ (g.nb_ge h1.2) h1.1
      exact g.mem_Fm h2.1 h2.2
    · rw [hf2 x y fun j ⟨z, hz, e⟩ => h ⟨j, z, hz.le, e⟩]
      exact y.2
  have hcont : Continuous f0 := by
    let C : Option (Fin k × Bool) → Set (X × ↥g.Fm) := fun o => o.elim
      {p | ∀ j, p.2 ∉ g.nb j} fun j => {p | p.2 ∈ R j}
    refine LocallyFinite.continuous (f := C) (locallyFinite_of_finite _) ?_ ?_ ?_
    · refine eq_univ_of_forall fun p => mem_iUnion.mpr ?_
      by_cases h : ∃ j, p.2 ∈ g.nb j
      · obtain ⟨j, z, hz, e⟩ := h
        exact ⟨some j, z, hz.le, e⟩
      · push Not at h
        exact ⟨none, h⟩
    · rintro (_ | j)
      · have : C none = ⋂ j, Prod.snd ⁻¹' (g.nb j)ᶜ := by
          ext p; simp [C]
        rw [this]
        exact isClosed_iInter fun j => ((g.isOpen_nb j).isClosed_compl).preimage continuous_snd
      · exact (hRc j).preimage continuous_snd
    · rintro (_ | j)
      · have : ContinuousOn (fun p : X × ↥g.Fm => p.2.1) (C none) := by fun_prop
        exact this.congr fun p hp => hf2 p.1 p.2 hp
      · rw [continuousOn_iff_continuous_domRestrict]
        change Continuous fun p : ↥(C (some j)) => f0 p.1
        have : (fun p : ↥(C (some j)) => f0 p.1) =
            fun p => g.a j (m j (p.1.1, ζ j ⟨p.1.2, p.2⟩)) := by
          ext p; exact hf1 j p.1.1 p.1.2 p.2
        rw [this]
        fun_prop
  refine ⟨⟨fun p => ⟨f0 p, hmem p⟩, by fun_prop⟩, ?_, ?_⟩
  · intro j x z h
    have hy : g.pt j z h ∈ R j := ⟨z, h.2, rfl⟩
    refine Subtype.ext ?_
    change f0 _ = _
    rw [hf1 j x _ hy]
    have h1 := hζ j ⟨_, hy⟩
    rw [← (g.a_inj j z j _ h.2 h1.1 h1.2).2]
    rfl
  · intro x y hy
    exact Subtype.ext (hf2 x y hy)
omit [CompactSpace Sg] [T2Space Sg] [T2Space S] in
theorem q_pt (i : Fin k) (b b' : Bool) (u : ℂ) (hu : 1 ≤ ‖u‖ ∧ ‖u‖ ≤ 2) (hu' : ‖u‖ = 1) :
    g.q (g.pt (i, b) u hu) = g.q (g.pt (i, b') u hu) := by
  cases b <;> cases b'
  · rfl
  · exact (g.q_eq _ _).mpr (Or.inr ⟨i, u, hu', Or.inl ⟨rfl, rfl⟩⟩)
  · exact (g.q_eq _ _).mpr (Or.inr ⟨i, u, hu', Or.inr ⟨rfl, rfl⟩⟩)
  · rfl
theorem exists_retr : ∃ (R : C(I × S, S)) (f : C(I × ↥g.Fm, ↥g.Fm)),
    (∀ s y, R (s, g.q y) = g.q (f (s, y))) ∧ (∀ y, f (0, y) = y) ∧
    (∀ s y, (∀ j, y ∉ g.nb j) → f (s, y) = y) ∧
    (∀ j s z (h : 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 2), ∃ (r : ℝ) (h' : 1 ≤ ‖(r : ℂ) * z‖ ∧ ‖(r : ℂ) * z‖ ≤ 2), 0 < r ∧
      f (s, g.pt j z h) = g.pt j (r * z) h') ∧
    ∀ j z (h : 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 2), ‖z‖ ≤ 3 / 2 →
      ∃ (u : ℂ) (hu : 1 ≤ ‖u‖ ∧ ‖u‖ ≤ 2), ‖u‖ = 1 ∧ f (1, g.pt j z h) = g.pt j u hu := by
  let c : I × ℂ → ℝ := fun p => max 1 (‖p.2‖ - p.1 * (2 - ‖p.2‖)) / max 1 ‖p.2‖
  have hc : Continuous c := by
    refine Continuous.div (by fun_prop) (by fun_prop) fun p => ?_
    have : (1 : ℝ) ≤ max 1 ‖p.2‖ := le_max_left _ _
    linarith
  have hcp : ∀ p, 0 < c p := fun p => div_pos
    (lt_of_lt_of_le one_pos (le_max_left _ _)) (lt_of_lt_of_le one_pos (le_max_left _ _))
  have hn : ∀ (s : I) z, 1 ≤ ‖z‖ → ‖((c (s, z) : ℝ) : ℂ) * z‖ = max 1 (‖z‖ - s * (2 - ‖z‖)) := by
    intro s z hz
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hcp _).le]
    simp only [c]
    rw [max_eq_right hz, div_mul_cancel₀ _ (by linarith)]
  let m : Fin k × Bool → C(I × ℂ, ℂ) := fun _ => ⟨fun p => (c p : ℂ) * p.2, by fun_prop⟩
  have hm1 : ∀ j (x : I) z, 1 ≤ ‖z‖ → ‖z‖ ≤ 2 → 1 ≤ ‖m j (x, z)‖ ∧ ‖m j (x, z)‖ ≤ 2 := by
    intro j x z h1 h2
    change 1 ≤ ‖((c (x, z) : ℝ) : ℂ) * z‖ ∧ ‖((c (x, z) : ℝ) : ℂ) * z‖ ≤ 2
    rw [hn x z h1]
    refine ⟨le_max_left _ _, max_le (by norm_num) ?_⟩
    nlinarith [x.2.1]
  have hm2 : ∀ j (x : I) z, ‖z‖ = 2 → m j (x, z) = z := by
    intro j x z hz
    change ((c (x, z) : ℝ) : ℂ) * z = z
    have : c (x, z) = 1 := by simp [c, hz]
    rw [this]; simp
  obtain ⟨f, hf1, hf2⟩ := g.modif m hm1 hm2
  have hm3 : ∀ j (x : I) z, ‖z‖ = 1 → m j (x, z) = z := by
    intro j x z hz
    change ((c (x, z) : ℝ) : ℂ) * z = z
    have : c (x, z) = 1 := by
      simp only [c, hz]
      rw [max_eq_left (by nlinarith [x.2.1]), max_self, div_one]
    rw [this]; simp
  have hf3 : ∀ s j u (hu : ‖u‖ = 1) (h : 1 ≤ ‖u‖ ∧ ‖u‖ ≤ 2), f (s, g.pt j u h) = g.pt j u h := by
    intro s j u hu h
    rw [hf1 j s u h]
    exact Subtype.ext (congrArg (g.a j) (hm3 j s u hu))
  let p0 : C(I × ↥g.Fm, I × S) := ⟨Prod.map (id : I → I) g.q, continuous_id.prodMap g.q.continuous⟩
  have hquot : IsQuotientMap p0 := by
    have hcm : IsClosedMap (Prod.map (id : I → I) g.q) :=
      (continuous_id.prodMap g.q.continuous).isClosedMap
    exact hcm.isQuotientMap (continuous_id.prodMap g.q.continuous)
      (Function.surjective_id.prodMap g.q_surj)
  let F : C(I × ↥g.Fm, S) := g.q.comp f
  have hfac : Function.FactorsThrough F p0 := by
    rintro ⟨s, x⟩ ⟨s', y⟩ e
    have e1 : s = s' := congrArg Prod.fst e
    have e2 : g.q x = g.q y := congrArg Prod.snd e
    subst e1
    change g.q (f (s, x)) = g.q (f (s, y))
    rcases (g.q_eq _ _).mp e2 with e | ⟨i, u, hu, ⟨ex, ey⟩ | ⟨ex, ey⟩⟩
    · rw [e]
    · have hx : x = g.pt (i, false) u ⟨hu.ge, by linarith⟩ := Subtype.ext ex
      have hy : y = g.pt (i, true) u ⟨hu.ge, by linarith⟩ := Subtype.ext ey
      rw [hx, hy, hf3 s _ u hu, hf3 s _ u hu]
      exact g.q_pt i _ _ u _ hu
    · have hx : x = g.pt (i, true) u ⟨hu.ge, by linarith⟩ := Subtype.ext ex
      have hy : y = g.pt (i, false) u ⟨hu.ge, by linarith⟩ := Subtype.ext ey
      rw [hx, hy, hf3 s _ u hu, hf3 s _ u hu]
      exact g.q_pt i _ _ u _ hu
  refine ⟨hquot.lift F hfac, f, ?_, ?_, hf2, ?_, ?_⟩
  · intro s y
    exact congrFun (congrArg DFunLike.coe (hquot.lift_comp F hfac)) (s, y)
  · intro y
    by_cases h : ∃ j, y ∈ g.nb j
    · obtain ⟨j, z, hz, e⟩ := h
      have hy : y = g.pt j z ⟨g.nb_ge e, hz.le⟩ := Subtype.ext e
      rw [hy, hf1]
      refine Subtype.ext (congrArg (g.a j) ?_)
      change ((c (0, z) : ℝ) : ℂ) * z = z
      have : c (0, z) = 1 := by
        simp only [c, Icc.coe_zero, zero_mul, sub_zero]
        exact div_self (by have := g.nb_ge e; positivity)
      rw [this]; simp
    · push Not at h
      exact hf2 0 y h
  · intro j s z h
    exact ⟨c (s, z), hm1 j s z h.1 h.2, hcp _, hf1 j s z h⟩
  · intro j z h hz
    refine ⟨m j (1, z), hm1 j 1 z h.1 h.2, ?_, hf1 j 1 z h⟩
    change ‖((c (1, z) : ℝ) : ℂ) * z‖ = 1
    rw [hn 1 z h.1, Icc.coe_one]
    exact max_eq_left (by linarith)
end Gl
end g2
section g3
theorem pai {K : Type*} (f : Equiv.Perm K) (x : K) : f (f⁻¹ x) = x := Equiv.apply_symm_apply f x
theorem pia {K : Type*} (f : Equiv.Perm K) (x : K) : f⁻¹ (f x) = x := Equiv.symm_apply_apply f x
namespace Gl
variable {Sg S : Type} [TopologicalSpace Sg] [TopologicalSpace S] {k : ℕ} (g : Gl Sg S k)
def vl : C(↥g.Fm, Sg) := ⟨Subtype.val, continuous_subtype_val⟩
def belt (i : Fin k) : C(I, S) :=
  g.q.comp ⟨fun t => ⟨g.a (i, false) (circ t), g.mem_Fm (norm_circ t).ge (by rw [norm_circ t]; norm_num)⟩,
    by fun_prop⟩
variable [CompactSpace Sg] [T2Space Sg] [T2Space S]
def cpath (j : Fin k × Bool) (η : C(I, ℂ)) (h : ∀ t, ‖η t‖ = 1) : C(I, ↥g.Fm) :=
  ⟨fun t => ⟨g.a j (η t), g.mem_Fm (h t).ge (by rw [h t]; norm_num)⟩, by fun_prop⟩
theorem coreB {H0 HS : Type} [Group H0] [Group HS] (U : Set S) (hU : IsOpen U)
    (hnorm : ∀ j z (h : 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 2) (r : ℝ) (h' : 1 ≤ ‖(r : ℂ) * z‖ ∧ ‖(r : ℂ) * z‖ ≤ 2),
      0 < r → g.q (g.pt j z h) ∈ U → g.q (g.pt j (r * z) h') ∈ U)
    (τ0 : C(I, Sg) → H0) (hτ0 : IsTr univ τ0) (τS : C(I, S) → HS) (hτS : IsTr univ τS)
    (hcan : ∀ γ : C(I, S), γ 0 = γ 1 → τS γ = 1 → NullIn univ γ)
    (hS3 : ∀ γ : C(I, ↥g.Fm), (∀ t, g.q (γ t) ∈ U) → γ 0 = γ 1 → τ0 (g.vl.comp γ) = 1 →
      τS (g.q.comp γ) = 1)
    (hNW : ∀ j (γ : C(I, ↥g.Fm)) u u', ‖u‖ = 1 → ‖u'‖ = 1 → (∀ t, g.q (γ t) ∈ U) →
      (γ 0).1 = g.a j u → (γ 1).1 = g.a j u' → τ0 (g.vl.comp γ) = τ0 ((g.a j).comp (sg u u')) →
      ∃ (η : C(I, ℂ)) (h : ∀ t, ‖η t‖ = 1), (∀ t, g.q (g.cpath j η h t) ∈ U) ∧
        η 0 = u ∧ η 1 = u') :
    ∃ (K : Type) (T : C(I, S) → Equiv.Perm K), IsTr univ T ∧ (∀ i, T (g.belt i) = 1) ∧
      ∀ δ : C(I, S), range δ ⊆ U → δ 0 = δ 1 → T δ = 1 → τS δ = 1 := by
  classical
  let θ0 : Fin k × Bool → ℂ → H0 := fun j z => τ0 ((g.a j).comp (sg 0 z))
  have hθ0 : ∀ j (ζ : C(I, ℂ)), τ0 ((g.a j).comp ζ) = (θ0 j (ζ 0))⁻¹ * θ0 j (ζ 1) := fun j ζ =>
    star_pot (O := univ) (hτ0.comp (g.a j)) (mem_univ 0) (convex_univ.starConvex (mem_univ 0)) ζ
      (subset_univ _)
  let σ' : C(I, ↥g.Fm) → HS := fun γ => τS (g.q.comp γ)
  let τ' : C(I, ↥g.Fm) → H0 := fun γ => τ0 (g.vl.comp γ)
  have hσ' : IsTr univ σ' := hτS.comp g.q
  have hτ' : IsTr univ τ' := hτ0.comp g.vl
  have hS3' : ∀ γ : C(I, ↥g.Fm), γ 0 = γ 1 → σ' γ = 1 → τ' γ = 1 := by
    intro γ h01 h
    obtain ⟨T, G, hT, hTG, -, -⟩ := g.glueT τ0 hτ0 θ0 (fun j ζ _ => hθ0 j ζ) (fun _ => 1)
    have h1 := hT.of_null (hcan (g.q.comp γ) (congrArg g.q h01) h)
    rw [hTG, h01] at h1
    have h2 : (G (γ 1).1)⁻¹ * τ' γ * G (γ 1).1 = 1 := h1
    have h3 : τ' γ = G (γ 1).1 * ((G (γ 1).1)⁻¹ * τ' γ * G (γ 1).1) * (G (γ 1).1)⁻¹ := by group
    rw [h3, h2]; group
  let UF : Set ↥g.Fm := g.q ⁻¹' U
  have hS3'' : ∀ γ η : C(I, ↥g.Fm), range γ ⊆ UF → range η ⊆ UF → γ 0 = η 0 → γ 1 = η 1 →
      τ' γ = τ' η → σ' γ = σ' η := by
    intro γ η hγ hη h0 h1 h
    have hc : γ 1 = rev η 0 := by rw [rev_zero, h1]
    have e1 : σ' (cat γ (rev η) hc) = 1 := by
      refine hS3 _ ?_ ?_ ?_
      · intro t
        have : cat γ (rev η) hc t ∈ range γ ∪ range (rev η) := by
          rw [← range_cat γ (rev η) hc]; exact mem_range_self t
        rcases this with h | h
        · exact hγ h
        · exact hη (range_rev _ h)
      · rw [cat_zero, cat_one, rev_one, h0]
      · change τ' _ = 1
        rw [hτ'.cat hc (subset_univ _) (subset_univ _), hτ'.rev (subset_univ _), h]
        group
    rw [hσ'.cat hc (subset_univ _) (subset_univ _), hσ'.rev (subset_univ _)] at e1
    exact mul_inv_eq_one.mp e1
  obtain ⟨Q, ι, hι1, hι2⟩ := exists_iota UF τ' σ' (hτ'.mono (subset_univ _))
    (hσ'.mono (subset_univ _)) (fun γ hγ h01 =>
      ⟨fun h => hS3 γ (fun t => hγ (mem_range_self t)) h01 h, fun h => hS3' γ h01 h⟩)
  let ρ : H0 →* Equiv.Perm ((H0 × Q) × ℕ) :=
    { toFun := fun h => ⟨fun p => ((p.1.1 * h⁻¹, p.1.2), p.2), fun p => ((p.1.1 * h, p.1.2), p.2),
        fun p => by simp, fun p => by simp⟩
      map_one' := by ext p <;> simp
      map_mul' := fun h h' => by ext p <;> simp [mul_assoc] }
  have hρ : ∀ h p, ρ h p = ((p.1.1 * h⁻¹, p.1.2), p.2) := fun _ _ => rfl
  have hρi : ∀ h p, (ρ h)⁻¹ p = ((p.1.1 * h, p.1.2), p.2) := fun _ _ => rfl
  let κ : ↥g.Fm → HS → (H0 × Q) × ℕ := fun x w => (ι x w, 0)
  have hκ : ∀ γ : C(I, ↥g.Fm), range γ ⊆ UF → ∀ w,
      κ (γ 1) (w * σ' γ) = (ρ (τ' γ))⁻¹ (κ (γ 0) w) := by
    intro γ hγ w
    rw [hρi]
    simp only [κ]
    rw [hι1 γ hγ w]
  have hn1 : ∀ {u : ℂ}, ‖u‖ = 1 → 1 ≤ ‖u‖ ∧ ‖u‖ ≤ 2 := fun h => ⟨h.ge, by linarith⟩
  have hfib : ∀ i b (u u' : ℂ) (hu : ‖u‖ = 1) (hu' : ‖u'‖ = 1)
      (_ : g.pt (i, b) u (hn1 hu) ∈ UF) (_ : g.pt (i, b) u' (hn1 hu') ∈ UF) (w w' : HS),
      ρ (θ0 (i, b) u) (κ (g.pt (i, b) u (hn1 hu)) w) =
        ρ (θ0 (i, b) u') (κ (g.pt (i, b) u' (hn1 hu')) w') →
      ρ (θ0 (i, !b) u) (κ (g.pt (i, !b) u (hn1 hu)) w) =
        ρ (θ0 (i, !b) u') (κ (g.pt (i, !b) u' (hn1 hu')) w') := by
    intro i b u u' hu hu' hm hm' w w' he
    rw [hρ, hρ] at he
    simp only [κ, Prod.mk.injEq, and_true] at he
    obtain ⟨he1, he2⟩ := he
    obtain ⟨γ, hγ, h0, h1, hw, hτγ⟩ := hι2 _ hm _ hm' w w' he2
    rw [hτγ] at he1
    have e1 : τ' γ = (θ0 (i, b) u)⁻¹ * θ0 (i, b) u' := by
      have : (ι (g.pt (i, b) u (hn1 hu)) w).1 * (θ0 (i, b) u)⁻¹ * θ0 (i, b) u' =
        (ι (g.pt (i, b) u (hn1 hu)) w).1 * τ' γ := by rw [he1]; group
      rw [mul_assoc] at this
      exact (mul_left_cancel this).symm
    obtain ⟨η, hη, hηU, hη0, hη1⟩ := hNW (i, b) γ u u' hu hu' (fun t => hγ (mem_range_self t))
      (congrArg Subtype.val h0) (congrArg Subtype.val h1) (by
        change τ' γ = _
        rw [e1, hθ0, sg_zero, sg_one])
    have hcp : ∀ b', τ' (g.cpath (i, b') η hη) = (θ0 (i, b') u)⁻¹ * θ0 (i, b') u' := by
      intro b'
      have := hθ0 (i, b') η
      rw [hη0, hη1] at this
      exact this
    have hcU : ∀ b', range (g.cpath (i, b') η hη) ⊆ UF := by
      rintro b' _ ⟨t, rfl⟩
      have := hηU t
      change g.q (g.pt (i, b') (η t) (hn1 (hη t))) ∈ U
      rw [g.q_pt i b' b _ _ (hη t)]
      exact this
    have hσσ : σ' (g.cpath (i, b) η hη) = σ' (g.cpath (i, !b) η hη) := by
      change τS _ = τS _
      congr 1
      ext t
      exact g.q_pt i _ _ _ (hn1 (hη t)) (hη t)
    have hc0 : ∀ b', g.cpath (i, b') η hη 0 = g.pt (i, b') u (hn1 hu) := fun b' =>
      Subtype.ext (congrArg (g.a (i, b')) hη0)
    have hc1 : ∀ b', g.cpath (i, b') η hη 1 = g.pt (i, b') u' (hn1 hu') := fun b' =>
      Subtype.ext (congrArg (g.a (i, b')) hη1)
    have e2 : σ' γ = σ' (g.cpath (i, b) η hη) := hS3'' γ _ hγ (hcU b) (by rw [h0, hc0])
      (by rw [h1, hc1]) (by rw [e1, hcp])
    have e3 := hκ (g.cpath (i, !b) η hη) (hcU _) w
    rw [hc0, hc1, ← hσσ, ← e2, ← hw, hcp] at e3
    rw [e3, map_mul, map_inv]
    simp only [mul_inv_rev, inv_inv, Equiv.Perm.mul_apply]
    rw [pai]
  have hβ : ∀ i, ∃ β : Equiv.Perm ((H0 × Q) × ℕ), ∀ (u : ℂ) (hu : ‖u‖ = 1),
      g.pt (i, false) u (hn1 hu) ∈ UF → ∀ w,
      β (ρ (θ0 (i, false) u) (κ (g.pt (i, false) u (hn1 hu)) w)) =
        ρ (θ0 (i, true) u) (κ (g.pt (i, true) u (hn1 hu)) w) := by
    intro i
    let X := {u : ℂ // ∃ hu : ‖u‖ = 1, g.pt (i, false) u (hn1 hu) ∈ UF} × HS
    have hb : ∀ (x : X) b, g.pt (i, b) x.1.1 (hn1 x.1.2.choose) ∈ UF := by
      intro x b
      change g.q _ ∈ U
      rw [g.q_pt i b false _ _ x.1.2.choose]
      exact x.1.2.choose_spec
    obtain ⟨β, hβ⟩ := exists_perm
      (fun x : X => ρ (θ0 (i, false) x.1.1) (κ (g.pt (i, false) x.1.1 (hn1 x.1.2.choose)) x.2))
      (fun x : X => ρ (θ0 (i, true) x.1.1) (κ (g.pt (i, true) x.1.1 (hn1 x.1.2.choose)) x.2))
      (fun x => rfl) (fun x => rfl) (fun x x' =>
        ⟨hfib i false _ _ x.1.2.choose x'.1.2.choose (hb x false) (hb x' false) _ _,
          hfib i true _ _ x.1.2.choose x'.1.2.choose (hb x true) (hb x' true) _ _⟩)
    exact ⟨β, fun u hu h w => hβ (⟨u, hu, h⟩, w)⟩
  choose β hβ using hβ
  obtain ⟨T, G, hT, hTG, hG1, hG2⟩ := g.glueT (fun γ => ρ (τ0 γ)) (hτ0.hom ρ)
    (fun j z => ρ (θ0 j z)) (fun j ζ _ => by rw [hθ0, map_mul, map_inv]) β
  have hfree : ∀ (i : Fin k) u, ‖u‖ = 1 → G (g.a (i, false) u) = 1 := by
    intro i u hu
    refine hG1 _ fun i' u' hu' e => ?_
    have := g.a_inj _ _ _ _ (by linarith) (by linarith) e
    simp at this
  have hcomp : ∀ i (x y : ↥g.Fm) (u : ℂ), ‖u‖ = 1 → x.1 = g.a (i, false) u →
      y.1 = g.a (i, true) u → g.q x ∈ U → ∀ w, (G x.1)⁻¹ (κ x w) = (G y.1)⁻¹ (κ y w) := by
    intro i x y u hu hx hy hxU w
    have hx' : x = g.pt (i, false) u (hn1 hu) := Subtype.ext hx
    have hy' : y = g.pt (i, true) u (hn1 hu) := Subtype.ext hy
    have := hβ i u hu (hx' ▸ hxU) w
    rw [hx, hfree i u hu, hy, hG2 i u hu, hx', hy']
    simp only [mul_inv_rev, inv_inv, Equiv.Perm.mul_apply, inv_one, Equiv.Perm.coe_one, id]
    rw [← this, pia, pia]
  have hwd : ∀ x y : ↥g.Fm, g.q x = g.q y → g.q x ∈ U → ∀ w,
      (G x.1)⁻¹ (κ x w) = (G y.1)⁻¹ (κ y w) := by
    intro x y e hxU w
    rcases (g.q_eq _ _).mp e with e | ⟨i, u, hu, ⟨ex, ey⟩ | ⟨ex, ey⟩⟩
    · rw [e]
    · exact hcomp i x y u hu ex ey hxU w
    · exact (hcomp i y x u hu ey ex (e ▸ hxU) w).symm
  choose sec hsec using g.q_surj
  let J : S → HS → (H0 × Q) × ℕ := fun s w => (G (sec s).1)⁻¹ (κ (sec s) w)
  have hJ : ∀ x : ↥g.Fm, g.q x ∈ U → ∀ w, J (g.q x) w = (G x.1)⁻¹ (κ x w) := fun x hx w =>
    hwd _ _ (hsec _) (by rw [hsec]; exact hx) w
  let P : C(I, S) → Prop := fun δ => ∀ w, J (δ 1) (w * τS δ) = (T δ)⁻¹ (J (δ 0) w)
  have hPq : ∀ γ : C(I, ↥g.Fm), range γ ⊆ UF → P (g.q.comp γ) := by
    intro γ hγ w
    change J (g.q (γ 1)) (w * σ' γ) = (T (g.q.comp γ))⁻¹ (J (g.q (γ 0)) w)
    rw [hJ _ (hγ (mem_range_self 1)), hJ _ (hγ (mem_range_self 0)), hTG]
    have := hκ γ hγ w
    change _ = (((G (γ 0).1)⁻¹ * ρ (τ' γ) * G (γ 1).1)⁻¹) _
    rw [this]
    simp only [mul_inv_rev, inv_inv, Equiv.Perm.mul_apply]
    rw [pai]
  obtain ⟨R, f, hRf, hf0, hfo, hfr, hf1⟩ := g.exists_retr
  have hRU : ∀ s x, x ∈ U → R (s, x) ∈ U := by
    intro s x hx
    obtain ⟨y, rfl⟩ := g.q_surj x
    rw [hRf]
    by_cases h : ∃ j, y ∈ g.nb j
    · obtain ⟨j, z, hz, e⟩ := h
      have hy : y = g.pt j z ⟨g.nb_ge e, hz.le⟩ := Subtype.ext e
      obtain ⟨r, h', hr, e'⟩ := hfr j s z ⟨g.nb_ge e, hz.le⟩
      rw [hy, e']
      exact hnorm j z _ r h' hr (hy ▸ hx)
    · push Not at h
      rwa [hfo s y h]
  let hc : Fin k → Set S := fun i => {s | ∃ b, ∃ x : ↥g.Fm, (∃ z, ‖z‖ < 3 / 2 ∧ x.1 = g.a (i, b) z) ∧
    g.q x = s}
  have hco : ∀ i, IsOpen (hc i) := by
    intro i
    rw [← g.q_quot.isOpen_preimage]
    have : g.q ⁻¹' hc i = ⋃ b, Subtype.val ⁻¹' (g.a (i, b) '' ball 0 (3 / 2)) := by
      ext x
      simp only [hc, mem_preimage, mem_ofPred_eq, mem_iUnion, mem_image, mem_ball_zero_iff]
      constructor
      · rintro ⟨b, y, ⟨z, hz, ey⟩, e⟩
        rcases (g.q_eq _ _).mp e with e | ⟨i', u', hu', e | e⟩
        · exact ⟨b, z, hz, by rw [← ey, e]⟩
        · have := g.a_inj _ _ _ _ (by linarith) (by linarith) (ey ▸ e.1)
          have hi : i = i' := congrArg Prod.fst this.1
          exact ⟨true, u', by linarith, hi ▸ e.2.symm⟩
        · have := g.a_inj _ _ _ _ (by linarith) (by linarith) (ey ▸ e.1)
          have hi : i = i' := congrArg Prod.fst this.1
          exact ⟨false, u', by linarith, hi ▸ e.2.symm⟩
      · rintro ⟨b, z, hz, e⟩
        exact ⟨b, x, ⟨z, hz, e.symm⟩, rfl⟩
    rw [this]
    exact isOpen_iUnion fun b => (g.a_open _ _ isOpen_ball (ball_subset_ball (by norm_num))).preimage
      continuous_subtype_val
  have hPc : ∀ i (δ : C(I, S)), range δ ⊆ U → range δ ⊆ hc i → P δ := by
    intro i δ hδU hδ
    let Gq : C(I × I, S) := ⟨fun p => R (p.1, δ p.2), by fun_prop⟩
    have hGU : range Gq ⊆ U := by
      rintro _ ⟨p, rfl⟩; exact hRU _ _ (hδU (mem_range_self _))
    have hG0 : side₁ Gq 0 = δ := by
      ext t
      change R (0, δ t) = δ t
      obtain ⟨y, hy⟩ := g.q_surj (δ t)
      rw [← hy, hRf, hf0]
    have hside : ∀ t, P (side₂ Gq t) := by
      intro t
      obtain ⟨y, hy⟩ := g.q_surj (δ t)
      have : side₂ Gq t = g.q.comp ⟨fun s => f (s, y), by fun_prop⟩ := by
        ext s
        change R (s, δ t) = g.q (f (s, y))
        rw [← hy, hRf]
      rw [this]
      refine hPq _ ?_
      rintro _ ⟨s, rfl⟩
      change g.q (f (s, y)) ∈ U
      rw [← hRf]
      exact hRU _ _ (by rw [hy]; exact hδU (mem_range_self t))
    have hbot : P (side₁ Gq 1) := by
      let cf : C(↥(sphere (0 : ℂ) 1), S) := g.q.comp ⟨fun u => g.pt (i, false) u.1
        (hn1 (mem_sphere_zero_iff_norm.mp u.2)), by unfold pt; fun_prop⟩
      have hcf : Function.Injective cf := by
        intro u u' e
        have hu := mem_sphere_zero_iff_norm.mp u.2
        have hu' := mem_sphere_zero_iff_norm.mp u'.2
        refine Subtype.ext ?_
        rcases (g.q_eq _ _).mp e with e | ⟨i', u1, hu1, e | e⟩
        · exact (g.a_inj _ _ _ _ (by linarith) (by linarith) (congrArg Subtype.val e)).2
        · have := g.a_inj _ _ _ _ (by linarith) (by linarith) e.2
          simp at this
        · have := g.a_inj _ _ _ _ (by linarith) (by linarith) e.1
          simp at this
      obtain ⟨δ', hδ'⟩ := lift_inj cf hcf (side₁ Gq 1) (fun t => by
        obtain ⟨b, x, ⟨z, hz, ex⟩, e⟩ := hδ (mem_range_self t)
        have hx : x = g.pt (i, b) z ⟨g.nb_ge ex, by linarith⟩ := Subtype.ext ex
        obtain ⟨u, hu, hu1, e'⟩ := hf1 (i, b) z ⟨g.nb_ge ex, by linarith⟩ hz.le
        refine ⟨⟨u, mem_sphere_zero_iff_norm.mpr hu1⟩, ?_⟩
        change g.q (g.pt (i, false) u (hn1 hu1)) = R (1, δ t)
        rw [← e, hRf, hx, e']
        exact g.q_pt i _ _ u _ hu1)
      have : side₁ Gq 1 = g.q.comp ⟨fun t => g.pt (i, false) (δ' t).1
        (hn1 (mem_sphere_zero_iff_norm.mp (δ' t).2)), by unfold pt; fun_prop⟩ := by
        ext t; exact (hδ' t).symm
      rw [this]
      refine hPq _ ?_
      rintro _ ⟨t, rfl⟩
      change cf (δ' t) ∈ U
      rw [hδ' t]
      exact hGU (mem_range_self _)
    have e1 := hT.square Gq (subset_univ _)
    have e2 := hτS.square Gq (subset_univ _)
    rw [hG0] at e1 e2
    intro w
    have h1 := hside 0
    have h2 := hside 1
    have p1 : side₂ Gq 0 0 = δ 0 := by rw [← hG0]; rfl
    have p2 : side₂ Gq 1 0 = δ 1 := by rw [← hG0]; rfl
    have p3 : side₂ Gq 0 1 = side₁ Gq 1 0 := rfl
    have p4 : side₂ Gq 1 1 = side₁ Gq 1 1 := rfl
    have a1 := h2 (w * τS δ)
    rw [p2, p4, mul_assoc, e2, ← mul_assoc, hbot, ← p3, h1, p1] at a1
    have a2 : J (δ 1) (w * τS δ) = (T (side₂ Gq 1)) ((T (side₁ Gq 1))⁻¹ ((T (side₂ Gq 0))⁻¹
      (J (δ 0) w))) := by rw [a1, pai]
    rw [a2]
    have a3 : (T δ)⁻¹ = T (side₂ Gq 1) * ((T (side₁ Gq 1))⁻¹ * (T (side₂ Gq 0))⁻¹) := by
      have : T δ = T (side₂ Gq 0) * T (side₁ Gq 1) * (T (side₂ Gq 1))⁻¹ := by rw [← e1]; group
      rw [this]; group
    rw [a3]
    rfl
  have hP : ∀ δ : C(I, S), range δ ⊆ U → P δ := by
    intro δ hδ
    let O : Option (Fin k) → Set S := fun o => U ∩ o.elim g.O0 hc
    have hOo : ∀ o, IsOpen (O o) := by
      rintro (_ | i)
      · exact hU.inter g.isOpen_O0
      · exact hU.inter (hco i)
    have hcov : ∀ s ∈ U, s ∈ ⋃ o, O o := by
      intro s hs
      by_cases h : s ∈ g.O0
      · exact mem_iUnion.mpr ⟨none, hs, h⟩
      · obtain ⟨x, rfl⟩ := g.q_surj s
        rw [g.mem_O0] at h
        push Not at h
        obtain ⟨⟨i, b⟩, u, hu, e⟩ := h
        exact mem_iUnion.mpr ⟨some i, hs, b, x, ⟨u, by linarith, e⟩, rfl⟩
    refine path_induction (O := O) (RO.of_open hOo) (fun δ => range δ ⊆ U → P δ) ?_ ?_ δ
      (fun s hs => hcov s (hδ hs)) hδ
    · rintro (_ | i) γ hγ hγU
      · obtain ⟨l, hl, -⟩ := g.exists_lift0
        have hγ0 : ∀ t, γ t ∈ g.O0 := fun t => (hγ (mem_range_self t)).2
        have : γ = g.q.comp (l.comp ⟨fun t => ⟨γ t, hγ0 t⟩, by fun_prop⟩) := by
          ext t; exact (hl ⟨γ t, hγ0 t⟩).symm
        rw [this]
        refine hPq _ ?_
        rintro _ ⟨t, rfl⟩
        change g.q (l ⟨γ t, hγ0 t⟩) ∈ U
        rw [hl]
        exact hγU (mem_range_self t)
      · exact hPc i γ hγU fun x hx => (hγ hx).2
    · intro γ a b c hγ h1 h2 h3 w
      have hγU : range γ ⊆ U := fun x hx => by
        obtain ⟨o, ho⟩ := mem_iUnion.mp (hγ hx)
        exact ho.1
      have h1' := h1 ((range_sub γ a b).trans hγU) w
      have h2' := h2 ((range_sub γ b c).trans hγU) (w * τS (sub γ a b))
      have e3 : (sub γ a b) 1 = (sub γ b c) 0 := by simp [sub_apply]
      have e4 : (sub γ a b) 0 = (sub γ a c) 0 := by simp [sub_apply]
      have e5 : (sub γ b c) 1 = (sub γ a c) 1 := by simp [sub_apply]
      rw [mul_assoc, hτS.sub_mul (subset_univ _), ← e3, h1', e4, e5] at h2'
      rw [h2', ← hT.sub_mul (subset_univ _) a b c, mul_inv_rev]
      rfl
  refine ⟨_, T, hT, ?_, ?_⟩
  · intro i
    change T (g.q.comp _) = 1
    rw [hTG]
    have h1 := hθ0 (i, false) circ
    have h2 : circ 0 = circ 1 := jc_circ.1
    change (G (g.a (i, false) (circ 0)))⁻¹ * ρ (τ0 ((g.a (i, false)).comp circ)) *
      G (g.a (i, false) (circ 1)) = 1
    rw [h1, h2, hfree i _ (norm_circ 1)]
    simp
  · intro δ hδ h01 hT1
    have h1 := hP δ hδ 1
    obtain ⟨x, hx⟩ := g.q_surj (δ 0)
    have hxU : g.q x ∈ U := hx ▸ hδ (mem_range_self 0)
    rw [← h01, hT1, one_mul, ← hx, hJ x hxU, hJ x hxU] at h1
    simp only [inv_one, Equiv.Perm.coe_one, id] at h1
    have h2 := (G x.1)⁻¹.injective h1
    have h3 : ι x (τS δ) = ι x 1 := congrArg Prod.fst h2
    obtain ⟨γ, hγ, h0, h1', hw, hτγ⟩ := hι2 x hxU x hxU 1 (τS δ) (congrArg Prod.snd h3).symm
    rw [h3] at hτγ
    have h4 : τ' γ = 1 := by
      have := hτγ
      nth_rewrite 1 [← mul_one (ι x 1).1] at this
      exact (mul_left_cancel this).symm
    rw [hw, one_mul]
    exact hS3 γ (fun t => hγ (mem_range_self t)) (h0.trans h1'.symm) h4
end Gl
end g3
section p6
structure PD {G : Type} [Group G] (act : G →* (ℂ ≃ₜ ℂ)) : Prop where
  fin : ∀ K : Set ℂ, IsCompact K → {g : G | (act g '' K ∩ K).Nonempty}.Finite
  tf : ∀ g : G, g ≠ 1 → ∀ n : ℕ, 0 < n → g ^ n ≠ 1
variable {G : Type} [Group G] {act : G →* (ℂ ≃ₜ ℂ)}
theorem act_mul_im (g h : G) (K : Set ℂ) : act (g * h) '' K = act g '' (act h '' K) := by
  rw [map_mul, image_image]; rfl
theorem act_one_im (K : Set ℂ) : act 1 '' K = K := by
  rw [map_one]; exact image_id K
theorem act_inv_im (g : G) (K : Set ℂ) : act g⁻¹ '' (act g '' K) = K := by
  rw [← act_mul_im, inv_mul_cancel, act_one_im]
theorem PD.no_inf (hG : PD act) {K : Set ℂ} (hK : IsCompact K) {g : G} (hg : g ≠ 1)
    (h : ∀ n : ℕ, (act (g ^ n) '' K ∩ K).Nonempty) : False := by
  have hinj : Function.Injective fun n : ℕ => g ^ n := by
    have key : ∀ m n : ℕ, m < n → g ^ m ≠ g ^ n := by
      intro m n hmn e
      refine hG.tf g hg (n - m) (by omega) ?_
      have : g ^ n = g ^ m * g ^ (n - m) := by rw [← pow_add]; congr 1; omega
      rw [this] at e
      exact (mul_eq_left.mp e.symm)
    intro m n e
    rcases lt_trichotomy m n with h | h | h
    · exact absurd e (key m n h)
    · exact h
    · exact absurd e.symm (key n m h)
  exact (infinite_range_of_injective hinj) ((hG.fin K hK).subset (by rintro _ ⟨n, rfl⟩; exact h n))
theorem PD.no_self (hG : PD act) {K : Set ℂ} (hK : IsCompact K) (hne : K.Nonempty) {g : G}
    (hg : g ≠ 1) (h : act g '' K ⊆ K) : False := by
  refine hG.no_inf hK hg fun n => ?_
  have : act (g ^ n) '' K ⊆ K := by
    induction n with
    | zero => rw [pow_zero, act_one_im]
    | succ n ih => rw [pow_succ, act_mul_im]; exact (image_mono h).trans ih
  exact (hne.image _).mono (subset_inter le_rfl this)
def Fr (act : G →* (ℂ ≃ₜ ℂ)) (K : Set ℂ) : Prop := ∀ g : G, g ≠ 1 → Disjoint (act g '' K) K
theorem Fr.mono {K K' : Set ℂ} (h : Fr act K) (hs : K' ⊆ K) : Fr act K' := fun g hg =>
  (h g hg).mono (image_mono hs) hs
theorem PD.fr_cins (hG : PD act) {c : C(I, ℂ)} (hc : JC c) (h : Fr act (range c)) :
    Fr act (cins (range c)) := by
  intro g hg
  have hJ := hc.jp
  have hc' := hc.comp (act g)
  have hJ' := hc'.jp
  have e1 : range (((act g : ℂ ≃ₜ ℂ) : C(ℂ, ℂ)).comp c) = act g '' range c := range_hcomp _ _
  rw [e1] at hJ'
  have hcK : IsCompact (cins (range c)) := hJ.isCompact_closure_inner
  have hne : (cins (range c)).Nonempty := ⟨c 0, Or.inr (mem_range_self 0)⟩
  have hco : IsPreconnected (range c) := isPreconnected_range c.continuous
  have hco' : IsPreconnected (act g '' range c) := hco.image _ (act g).continuous.continuousOn
  have hd := h g hg
  by_cases h1 : (act g '' range c ∩ ous (range c)).Nonempty
  · have h1' : act g '' range c ⊆ ous (range c) := hJ.subset_outer hco' hd h1
    by_cases h2 : (range c ∩ ous (act g '' range c)).Nonempty
    · have h2' : range c ⊆ ous (act g '' range c) := hJ'.subset_outer hco hd.symm h2
      have h3 : IsPreconnected (cins (range c)) := by
        have := hJ.isConnected_inner.isPreconnected.closure
        rwa [hJ.closure_inner] at this
      have h4 : Disjoint (cins (range c)) (act g '' range c) := by
        rw [Set.disjoint_right]
        rintro x hx (hx' | hx')
        · exact hJ.disjoint.le_bot ⟨hx', h1' hx⟩
        · exact hd.le_bot ⟨hx, hx'⟩
      have h5 : cins (range c) ⊆ ous (act g '' range c) :=
        hJ'.subset_outer h3 h4 ⟨c 0, Or.inr (mem_range_self 0), h2' (mem_range_self 0)⟩
      rw [← cins_image hc (act g), Set.disjoint_right]
      rintro x hx (hx' | hx')
      · exact hJ'.disjoint.le_bot ⟨hx', h5 hx⟩
      · have : x ∈ (act g '' range c)ᶜ := by rw [← hJ'.union_eq]; exact Or.inr (h5 hx)
        exact this hx'
    · have h2' : range c ⊆ ins (act g '' range c) := by
        intro x hx
        have : x ∈ (act g '' range c)ᶜ := fun h => hd.le_bot ⟨h, hx⟩
        rw [← hJ'.union_eq] at this
        exact this.resolve_right fun h => h2 ⟨x, hx, h⟩
      have h3 := ins_nested hJ' hJ h2'
      exfalso
      refine hG.no_self hcK hne (inv_ne_one.mpr hg) ?_
      rw [ins_image hc] at h3
      have h4 := image_mono (f := act g⁻¹) h3
      rw [act_inv_im] at h4
      exact h4.trans subset_union_left
  · have h1' : act g '' range c ⊆ ins (range c) := by
      intro x hx
      have : x ∈ (range c)ᶜ := fun h => hd.le_bot ⟨hx, h⟩
      rw [← hJ.union_eq] at this
      exact this.resolve_right fun h => h1 ⟨x, hx, h⟩
    have h3 := ins_nested hJ hJ' h1'
    exfalso
    refine hG.no_self hcK hne hg ?_
    rw [← cins_image hc (act g)]
    exact h3.trans subset_union_left
theorem PD.exists_nhd (hG : PD act) {T W : Set ℂ} (hT : IsCompact T) (hF : Fr act T)
    (hW : IsOpen W) (hTW : T ⊆ W) :
    ∃ O, IsOpen O ∧ T ⊆ O ∧ O ⊆ W ∧ Bornology.IsBounded O ∧ Fr act O := by
  classical
  obtain ⟨R, hR⟩ := hT.isBounded.subset_ball 0
  have hN := hG.fin (closedBall 0 R) (isCompact_closedBall 0 R)
  have hsep : ∀ g : G, ∃ O, IsOpen O ∧ T ⊆ O ∧ (g ≠ 1 → Disjoint (act g '' O) O) := by
    intro g
    by_cases hg : g = 1
    · exact ⟨univ, isOpen_univ, subset_univ _, fun h => absurd hg h⟩
    · obtain ⟨A, B, hA, hB, hTA, hTB, hAB⟩ := SeparatedNhds.of_isCompact_isCompact
        (hT.image (act g).continuous) hT (hF g hg)
      refine ⟨act g ⁻¹' A ∩ B, (hA.preimage (act g).continuous).inter hB,
        fun x hx => ⟨hTA (mem_image_of_mem _ hx), hTB hx⟩, fun _ => ?_⟩
      exact hAB.mono (by rintro _ ⟨x, hx, rfl⟩; exact hx.1) inter_subset_right
  choose O hO hTO hOd using hsep
  refine ⟨W ∩ ball 0 R ∩ ⋂ g ∈ hN.toFinset, O g, ?_, ?_, ?_, ?_, ?_⟩
  · exact (hW.inter isOpen_ball).inter (isOpen_biInter_finset fun g _ => hO g)
  · exact subset_inter (subset_inter hTW hR) (subset_iInter₂ fun g _ => hTO g)
  · exact fun x hx => hx.1.1
  · exact isBounded_ball.subset fun x hx => hx.1.2
  · intro g hg
    by_cases h : (act g '' closedBall 0 R ∩ closedBall 0 R).Nonempty
    · have hg' : g ∈ hN.toFinset := by simpa using h
      exact (hOd g hg).mono (image_mono fun x hx => (mem_iInter₂.mp hx.2) g hg')
        fun x hx => (mem_iInter₂.mp hx.2) g hg'
    · rw [not_nonempty_iff_eq_empty, ← disjoint_iff_inter_eq_empty] at h
      exact h.mono (image_mono fun x hx => ball_subset_closedBall hx.1.2)
        fun x hx => ball_subset_closedBall hx.1.2
theorem exists_rescale {ε : ℝ} (hε : 0 < ε) : ∃ h : ℂ ≃ₜ ℂ,
    (∀ z, ‖z‖ = 1 → h z = z) ∧ (∀ z, ‖z‖ ≤ 2 → ‖h z‖ ≤ 1 + ε) ∧
    (∀ z, 1 / 2 ≤ ‖z‖ → 1 - ε ≤ ‖h z‖) ∧ (∀ z, ∃ r : ℝ, 0 < r ∧ h z = r * z) ∧
    (∀ z, 1 ≤ ‖z‖ → 1 ≤ ‖h z‖) ∧ (∀ z, ‖z‖ < 1 → ‖h z‖ < 1) ∧ ∀ z, 1 < ‖z‖ → 1 < ‖h z‖ := by
  have hcont : ∀ a : ℝ, 0 < a → Continuous fun z : ℂ => ((‖z‖ ^ (a - 1) : ℝ) : ℂ) * z := by
    intro a ha
    rw [continuous_iff_continuousAt]
    intro z
    by_cases hz : z = 0
    · subst hz
      have h0 : Filter.Tendsto (fun z : ℂ => ‖z‖ ^ a) (𝓝 0) (𝓝 0) := by
        have : Continuous fun z : ℂ => ‖z‖ ^ a := (continuous_norm).rpow_const fun _ => Or.inr ha.le
        have h := this.tendsto 0
        simpa [Real.zero_rpow ha.ne'] using h
      change Filter.Tendsto (fun z : ℂ => ((‖z‖ ^ (a - 1) : ℝ) : ℂ) * z) (𝓝 0)
        (𝓝 (((‖(0 : ℂ)‖ ^ (a - 1) : ℝ) : ℂ) * 0))
      rw [mul_zero]
      refine squeeze_zero_norm (fun z => ?_) h0
      by_cases hz : z = 0
      · subst hz; simp [Real.zero_rpow ha.ne']
      · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        have : ‖z‖ ^ a = ‖z‖ ^ (a - 1) * ‖z‖ := by
          rw [← Real.rpow_add_one (by simpa using hz)]; congr 1; ring
        rw [this]
    · have : ContinuousAt (fun z : ℂ => ‖z‖ ^ (a - 1)) z :=
        continuous_norm.continuousAt.rpow_const (Or.inl (by simpa using hz))
      exact (Complex.continuous_ofReal.continuousAt.comp this).mul continuousAt_id
  have hnorm : ∀ a : ℝ, 0 < a → ∀ z : ℂ, ‖((‖z‖ ^ (a - 1) : ℝ) : ℂ) * z‖ = ‖z‖ ^ a := by
    intro a ha z
    by_cases hz : z = 0
    · subst hz; simp [Real.zero_rpow ha.ne']
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        ← Real.rpow_add_one (by simpa using hz)]
      congr 1; ring
  have hinv : ∀ a b : ℝ, 0 < a → 0 < b → a * b = 1 → ∀ z : ℂ,
      ((‖((‖z‖ ^ (a - 1) : ℝ) : ℂ) * z‖ ^ (b - 1) : ℝ) : ℂ) * (((‖z‖ ^ (a - 1) : ℝ) : ℂ) * z) = z := by
    intro a b ha hb hab z
    by_cases hz : z = 0
    · subst hz; simp
    · have hz' : 0 < ‖z‖ := by simpa using hz
      rw [hnorm a ha, ← mul_assoc, ← Complex.ofReal_mul, ← Real.rpow_mul hz'.le,
        ← Real.rpow_add hz']
      have : a * (b - 1) + (a - 1) = 0 := by linear_combination hab
      rw [this]; simp
  obtain ⟨a, ha, ha1, ha2, ha3⟩ : ∃ a : ℝ, 0 < a ∧ a ≤ 1 ∧ (2 : ℝ) ^ a ≤ 1 + ε ∧
      1 - ε ≤ (1 / 2 : ℝ) ^ a := by
    have c1 : Continuous fun a : ℝ => (2 : ℝ) ^ a := Real.continuous_const_rpow (by norm_num)
    have c2 : Continuous fun a : ℝ => (1 / 2 : ℝ) ^ a := Real.continuous_const_rpow (by norm_num)
    have e1 : ∀ᶠ a : ℝ in 𝓝 0, (2 : ℝ) ^ a < 1 + ε :=
      c1.continuousAt.eventually_lt continuousAt_const (by simpa using hε)
    have e2 : ∀ᶠ a : ℝ in 𝓝 0, 1 - ε < (1 / 2 : ℝ) ^ a :=
      continuousAt_const.eventually_lt c2.continuousAt (by simpa using hε)
    obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.mp (e1.and e2)
    refine ⟨min 1 (δ / 2), by positivity, min_le_left _ _, ?_⟩
    have := h (y := min 1 (δ / 2)) (by
      rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
      exact lt_of_le_of_lt (min_le_right _ _) (by linarith))
    exact ⟨this.1.le, this.2.le⟩
  refine ⟨⟨⟨fun z => ((‖z‖ ^ (a - 1) : ℝ) : ℂ) * z, fun z => ((‖z‖ ^ (a⁻¹ - 1) : ℝ) : ℂ) * z,
    hinv a a⁻¹ ha (by positivity) (mul_inv_cancel₀ ha.ne'),
    hinv a⁻¹ a (by positivity) ha (inv_mul_cancel₀ ha.ne')⟩, hcont a ha,
    hcont a⁻¹ (by positivity)⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    change ((‖z‖ ^ (a - 1) : ℝ) : ℂ) * z = z
    rw [hz]; simp
  · intro z hz
    change ‖((‖z‖ ^ (a - 1) : ℝ) : ℂ) * z‖ ≤ _
    rw [hnorm a ha]
    exact (Real.rpow_le_rpow (norm_nonneg _) hz ha.le).trans ha2
  · intro z hz
    change _ ≤ ‖((‖z‖ ^ (a - 1) : ℝ) : ℂ) * z‖
    rw [hnorm a ha]
    exact ha3.trans (Real.rpow_le_rpow (by norm_num) hz ha.le)
  · intro z
    by_cases hz : z = 0
    · refine ⟨1, one_pos, ?_⟩
      subst hz
      change ((‖(0 : ℂ)‖ ^ (a - 1) : ℝ) : ℂ) * 0 = _
      simp
    · exact ⟨‖z‖ ^ (a - 1), by positivity, rfl⟩
  · intro z hz
    change _ ≤ ‖((‖z‖ ^ (a - 1) : ℝ) : ℂ) * z‖
    rw [hnorm a ha]
    exact Real.one_le_rpow hz ha.le
  · intro z hz
    change ‖((‖z‖ ^ (a - 1) : ℝ) : ℂ) * z‖ < _
    rw [hnorm a ha]
    exact Real.rpow_lt_one (norm_nonneg _) hz ha
  · intro z hz
    change _ < ‖((‖z‖ ^ (a - 1) : ℝ) : ℂ) * z‖
    rw [hnorm a ha]
    exact Real.one_lt_rpow hz ha
theorem exists_eps {A B : Set ℂ} (hA : IsOpen A) (hB : IsOpen B) (h1 : closedBall 0 1 ⊆ A)
    (h2 : sphere 0 1 ⊆ B) : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ closedBall 0 (1 + ε) ⊆ A ∧
      ∀ z : ℂ, 1 - ε ≤ ‖z‖ → ‖z‖ ≤ 1 + ε → z ∈ B := by
  obtain ⟨d1, hd1, h1'⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_cthickening_subset_open hA h1
  obtain ⟨d2, hd2, h2'⟩ := (isCompact_sphere (0 : ℂ) 1).exists_cthickening_subset_open hB h2
  have hrad : ∀ z : ℂ, z ≠ 0 → dist z ((‖z‖⁻¹ : ℝ) * z) = |‖z‖ - 1| := by
    intro z hz
    have hz' : ‖z‖ ≠ 0 := by simpa using hz
    rw [dist_eq_norm]
    have : z - (‖z‖⁻¹ : ℝ) * z = ((1 - ‖z‖⁻¹ : ℝ) : ℂ) * z := by push_cast; ring
    rw [this, norm_mul, Complex.norm_real, Real.norm_eq_abs, ← abs_of_nonneg (norm_nonneg z),
      ← abs_mul, abs_of_nonneg (norm_nonneg z)]
    congr 1; field_simp
  have hsph : ∀ z : ℂ, z ≠ 0 → ((‖z‖⁻¹ : ℝ) : ℂ) * z ∈ sphere (0 : ℂ) 1 := by
    intro z hz
    have hz' : ‖z‖ ≠ 0 := by simpa using hz
    rw [mem_sphere_zero_iff_norm, norm_mul, Complex.norm_real, norm_inv, norm_norm]
    exact inv_mul_cancel₀ hz'
  refine ⟨min (1 / 2) (min d1 d2), by positivity, lt_of_le_of_lt (min_le_left _ _) (by norm_num),
    ?_, ?_⟩
  · intro z hz
    rw [mem_closedBall_zero_iff] at hz
    by_cases h : ‖z‖ ≤ 1
    · exact h1 (mem_closedBall_zero_iff.mpr h)
    · push Not at h
      have hz0 : z ≠ 0 := by rintro rfl; simp at h; linarith
      refine h1' (mem_cthickening_of_dist_le z _ d1 _
        (sphere_subset_closedBall (hsph z hz0)) ?_)
      rw [hrad z hz0, abs_of_pos (by linarith)]
      have := min_le_right (1 / 2 : ℝ) (min d1 d2)
      have := min_le_left d1 d2
      linarith
  · intro z hz hz'
    have h0 := min_le_left (1 / 2 : ℝ) (min d1 d2)
    have h1 := min_le_right (1 / 2 : ℝ) (min d1 d2)
    have h2 := min_le_right d1 d2
    have hz0 : z ≠ 0 := by rintro rfl; simp at hz; linarith
    refine h2' (mem_cthickening_of_dist_le z _ d2 _ (hsph z hz0) ?_)
    rw [hrad z hz0, abs_le]
    constructor <;> linarith
theorem PD.disc_norm (hG : PD act) {c : C(I, ℂ)} (hc : JC c) (h : Fr act (range c)) {W : Set ℂ}
    (hW : IsOpen W) (hcW : range c ⊆ W) : ∃ Φ : ℂ ≃ₜ ℂ, (∀ t, Φ (circ t) = c t) ∧
      Fr act (Φ '' closedBall 0 2) ∧ (∀ z, 1 / 2 ≤ ‖z‖ → ‖z‖ ≤ 2 → Φ z ∈ W) ∧
      cins (range c) = Φ '' closedBall 0 1 ∧ ins (range c) = Φ '' ball 0 1 := by
  obtain ⟨Ψ, hΨ⟩ := sch hc
  have h1 := image_ins hc Ψ hΨ
  have h2 : range c = Ψ '' sphere 0 1 := by
    rw [← range_circ, ← range_comp]
    exact congrArg range (funext fun t => (hΨ t).symm)
  have h3 : cins (range c) = Ψ '' closedBall 0 1 := by
    change ins (range c) ∪ range c = _
    rw [h1, h2, ← image_union, ball_union_sphere]
  have hK : IsCompact (cins (range c)) := h3 ▸ (isCompact_closedBall 0 1).image Ψ.continuous
  obtain ⟨O, hO, hTO, -, -, hOF⟩ := hG.exists_nhd hK (hG.fr_cins hc h) isOpen_univ (subset_univ _)
  obtain ⟨ε, hε, -, e1, e2⟩ := exists_eps (hO.preimage Ψ.continuous) (hW.preimage Ψ.continuous)
    (fun z hz => hTO (h3 ▸ mem_image_of_mem _ hz))
    (fun z hz => hcW (h2 ▸ mem_image_of_mem _ hz))
  obtain ⟨r, r1, r2, r3, r4, r5, r6, r7⟩ := exists_rescale hε
  have hb : ∀ s : Set ℝ, (∀ z, ‖r z‖ ∈ s ↔ ‖z‖ ∈ s) → r '' {z | ‖z‖ ∈ s} = {z | ‖z‖ ∈ s} := by
    intro s hs
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩; exact (hs w).mpr hw
    · intro hz
      refine ⟨r.symm z, (hs _).mp ?_, r.apply_symm_apply z⟩
      rw [r.apply_symm_apply]; exact hz
  have hb1 : r '' closedBall 0 1 = closedBall 0 1 := by
    have := hb (Iic 1) fun z => ⟨fun h => not_lt.mp fun h' => (r7 z h').not_ge h, fun h => by
      rcases (show ‖z‖ ≤ 1 from h).lt_or_eq with h' | h'
      · exact (r6 z h').le
      · rw [r1 z h']; exact h⟩
    have e : closedBall (0 : ℂ) 1 = {z | ‖z‖ ∈ Iic 1} := by ext z; simp
    rw [e]; exact this
  have hb2 : r '' ball 0 1 = ball 0 1 := by
    have := hb (Iio 1) fun z => ⟨fun h => not_le.mp fun h' => (r5 z h').not_gt h, fun h => r6 z h⟩
    have e : ball (0 : ℂ) 1 = {z | ‖z‖ ∈ Iio 1} := by ext z; simp
    rw [e]; exact this
  refine ⟨r.trans Ψ, fun t => ?_, ?_, ?_, ?_, ?_⟩
  · rw [Homeomorph.trans_apply, r1 _ (norm_circ t), hΨ]
  · refine hOF.mono ?_
    rintro _ ⟨z, hz, rfl⟩
    exact e1 (mem_closedBall_zero_iff.mpr (r2 z (mem_closedBall_zero_iff.mp hz)))
  · intro z hz hz'
    exact e2 _ (r3 z hz) (r2 z hz')
  · rw [h3]
    change _ = (Ψ ∘ r) '' _
    rw [image_comp, hb1]
  · rw [h1]
    change _ = (Ψ ∘ r) '' _
    rw [image_comp, hb2]
end p6
section p7
theorem exists_potential {M H : Type*} [TopologicalSpace M] [Group H] {O : Set M}
    {τ : C(I, M) → H} (h : IsTr O τ)
    (hcl : ∀ γ : C(I, M), range γ ⊆ O → γ 0 = γ 1 → τ γ = 1) :
    ∃ θ : M → H, ∀ γ : C(I, M), range γ ⊆ O → τ γ = (θ (γ 0))⁻¹ * θ (γ 1) := by
  classical
  let r : M → M → Prop := fun x y => ∃ γ : C(I, M), range γ ⊆ O ∧ γ 0 = x ∧ γ 1 = y
  have hsymm : ∀ {x y}, r x y → r y x := by
    rintro x y ⟨γ, h1, h2, h3⟩
    exact ⟨rev γ, (range_rev γ).trans h1, by rw [rev_zero, h3], by rw [rev_one, h2]⟩
  have htrans : ∀ {x y z}, r x y → r y z → r x z := by
    rintro x y z ⟨γ, h1, h2, h3⟩ ⟨γ', h1', h2', h3'⟩
    refine ⟨cat γ γ' (h3.trans h2'.symm), ?_, by rw [cat_zero, h2], by rw [cat_one, h3']⟩
    rw [range_cat]; exact union_subset h1 h1'
  have hrep : ∃ rep : M → M, (∀ x y, r x y → rep x = rep y) ∧ ∀ x, r x x → r (rep x) x := by
    refine ⟨fun x => if hx : ∃ y, r y x then Classical.choose (p := fun y => r y x) hx else x, ?_, ?_⟩
    · intro x y hxy
      have h1 : (fun z => r z x) = fun z => r z y := by
        funext z
        exact propext ⟨fun h => htrans h hxy, fun h => htrans h (hsymm hxy)⟩
      have h2 : ∃ z, r z x := ⟨x, htrans hxy (hsymm hxy)⟩
      have h3 : ∃ z, r z y := ⟨x, hxy⟩
      dsimp only
      rw [dif_pos h2, dif_pos h3]
      congr 1
    · intro x hx
      have h2 : ∃ z, r z x := ⟨x, hx⟩
      dsimp only
      rw [dif_pos h2]
      exact Classical.choose_spec h2
  obtain ⟨rep, hr1, hr2⟩ := hrep
  refine ⟨fun x => if hx : r (rep x) x then τ hx.choose else 1, fun γ hγ => ?_⟩
  have h01 : r (γ 0) (γ 1) := ⟨γ, hγ, rfl, rfl⟩
  have h0 := hr2 _ (htrans h01 (hsymm h01))
  have h1 := hr2 _ (htrans (hsymm h01) h01)
  dsimp only
  rw [dif_pos h0, dif_pos h1]
  obtain ⟨a1, a2, a3⟩ := h0.choose_spec
  obtain ⟨b1, b2, b3⟩ := h1.choose_spec
  set A := h0.choose
  set B := h1.choose
  have e1 : A 1 = γ 0 := a3
  have hc1 : range (cat A γ e1) ⊆ O := by rw [range_cat]; exact union_subset a1 hγ
  have e2 : cat A γ e1 1 = rev B 0 := by rw [cat_one, rev_zero, b3]
  have := hcl (cat (cat A γ e1) (rev B) e2) (by
    rw [range_cat]; exact union_subset hc1 ((range_rev B).trans b1)) (by
    rw [cat_zero, cat_zero, cat_one, rev_one, a2, b2, hr1 _ _ h01])
  rw [h.cat e2 hc1 ((range_rev B).trans b1), h.cat e1 a1 hγ, h.rev b1] at this
  rw [eq_inv_mul_iff_mul_eq]
  exact mul_inv_eq_one.mp this
theorem exists_clopen {K O : Set ℂ} (hK : IsCompact K) {x : ℂ} (hx : x ∈ K) (hO : IsOpen O)
    (h : connectedComponentIn K x ⊆ O) : ∃ B, IsCompact B ∧ IsCompact (K \ B) ∧
      connectedComponentIn K x ⊆ B ∧ B ⊆ K ∩ O := by
  have : CompactSpace ↥K := isCompact_iff_compactSpace.mp hK
  let x' : ↥K := ⟨x, hx⟩
  have e1 : connectedComponentIn K x = Subtype.val '' connectedComponent x' :=
    connectedComponentIn_eq_image hx
  have e2 := connectedComponent_eq_iInter_isClopen (x := x')
  have hne : Nonempty { s : Set ↥K // IsClopen s ∧ x' ∈ s } := ⟨⟨univ, isClopen_univ, mem_univ _⟩⟩
  obtain ⟨⟨B, hB, hxB⟩, hBO⟩ := exists_subset_nhds_of_isCompact'
    (V := fun s : { s : Set ↥K // IsClopen s ∧ x' ∈ s } => s.1) (by
      rintro ⟨s, hs, hs'⟩ ⟨t, ht, ht'⟩
      exact ⟨⟨s ∩ t, hs.inter ht, hs', ht'⟩, inter_subset_left, inter_subset_right⟩)
    (fun s => s.2.1.1.isCompact) (fun s => s.2.1.1) (U := Subtype.val ⁻¹' O) (by
      intro y hy
      rw [← e2] at hy
      exact (hO.preimage continuous_subtype_val).mem_nhds (h (e1 ▸ mem_image_of_mem _ hy)))
  refine ⟨Subtype.val '' B, hB.1.isCompact.image continuous_subtype_val, ?_, ?_, ?_⟩
  · have : K \ Subtype.val '' B = Subtype.val '' Bᶜ := by
      ext y
      constructor
      · rintro ⟨hy, hy'⟩
        exact ⟨⟨y, hy⟩, fun h => hy' ⟨_, h, rfl⟩, rfl⟩
      · rintro ⟨y', hy', rfl⟩
        exact ⟨y'.2, fun ⟨z, hz, e⟩ => hy' (Subtype.ext e ▸ hz)⟩
    rw [this]
    exact hB.compl.1.isCompact.image continuous_subtype_val
  · rw [e1]
    exact image_mono (hB.connectedComponent_subset hxB)
  · rintro _ ⟨y, hy, rfl⟩
    exact ⟨y.2, hBO hy⟩
variable {G : Type} [Group G] {act : G →* (ℂ ≃ₜ ℂ)}
theorem PD.no_self' (hG : PD act) {A K : Set ℂ} (hK : IsCompact K) (hA : A ⊆ K) (hne : A.Nonempty)
    {g : G} (hg : g ≠ 1) (h : act g '' A ⊆ A) : False := by
  refine hG.no_inf hK hg fun n => ?_
  have : act (g ^ n) '' A ⊆ A := by
    induction n with
    | zero => rw [pow_zero, act_one_im]
    | succ n ih => rw [pow_succ, act_mul_im]; exact (image_mono h).trans ih
  exact (hne.image _).mono (subset_inter (image_mono hA) (this.trans hA))
theorem inv_im {V : Set ℂ} (hV : ∀ g z, z ∈ V → act g z ∈ V) (g : G) : act g '' V = V := by
  refine Subset.antisymm (by rintro _ ⟨z, hz, rfl⟩; exact hV g z hz) fun z hz => ?_
  refine ⟨act g⁻¹ z, hV _ _ hz, ?_⟩
  have := congrArg (fun f : ℂ ≃ₜ ℂ => f z) (map_mul act g g⁻¹)
  simp only [mul_inv_cancel, map_one] at this
  exact this.symm
theorem inv_im_compl {V : Set ℂ} (hV : ∀ g z, z ∈ V → act g z ∈ V) (g : G) :
    act g '' Vᶜ = Vᶜ := by
  rw [image_compl_eq (act g).bijective, inv_im hV]
theorem PD.fr_comp (hG : PD act) {V K : Set ℂ} (hV : ∀ g z, z ∈ V → act g z ∈ V) {x : ℂ}
    (hx : x ∈ Vᶜ) (hK : IsCompact K) (h : connectedComponentIn Vᶜ x ⊆ K) :
    Fr act (connectedComponentIn Vᶜ x) := by
  intro g hg
  by_contra hcon
  rw [not_disjoint_iff_nonempty_inter] at hcon
  have e1 : act g '' connectedComponentIn Vᶜ x = connectedComponentIn Vᶜ (act g x) := by
    rw [(act g).image_connectedComponentIn hx, inv_im_compl hV]
  rw [e1] at hcon
  obtain ⟨y, hy1, hy2⟩ := hcon
  have e2 : connectedComponentIn Vᶜ (act g x) = connectedComponentIn Vᶜ x :=
    (connectedComponentIn_eq hy1).trans (connectedComponentIn_eq hy2).symm
  exact hG.no_self' hK h ⟨x, mem_connectedComponentIn hx⟩ hg (by rw [e1, e2])
theorem PD.loops (hG : PD act) {H : Type*} [Group H] {V : Set ℂ} (hVo : IsOpen V)
    (hV : ∀ g z, z ∈ V → act g z ∈ V) {τ : C(I, ℂ) → H} (hτ : IsTr V τ)
    (hF : ∀ c, JC c → range c ⊆ V → Fr act (range c) → τ c = 1) (γ : C(I, ℂ)) (hγ : range γ ⊆ V)
    (hcl : γ 0 = γ 1) : τ γ = 1 := by
  classical
  refine pot_of_jordan hVo hτ (fun c hc hcV => ?_) γ hγ hcl
  have hJ := hc.jp
  have hcK : IsCompact (cins (range c)) := hJ.isCompact_closure_inner
  let K : Set ℂ := cins (range c) ∩ Vᶜ
  have hK : IsCompact K := hcK.inter_right hVo.isClosed_compl
  have hKi : K ⊆ ins (range c) := fun z hz => hz.1.resolve_right fun h => hz.2 (hcV h)
  have hcomp : ∀ x : ↥K, ∃ B O : Set ℂ, IsCompact B ∧ IsCompact (K \ B) ∧ x.1 ∈ B ∧ B ⊆ K ∩ O ∧
      IsOpen O ∧ Fr act O := by
    rintro ⟨x, hx⟩
    have h1 : connectedComponentIn Vᶜ x ⊆ ins (range c) := by
      refine hJ.subset_inner isPreconnected_connectedComponentIn ?_
        ⟨x, mem_connectedComponentIn hx.2, hKi hx⟩
      rw [Set.disjoint_left]
      intro y hy hy'
      exact connectedComponentIn_subset _ _ hy (hcV hy')
    have h2 : connectedComponentIn K x ⊆ connectedComponentIn Vᶜ x :=
      connectedComponentIn_mono _ inter_subset_right
    have h3 := (hG.fr_comp hV hx.2 hcK (h1.trans subset_union_left)).mono h2
    have h4 : IsCompact (connectedComponentIn K x) := by
      have : CompactSpace ↥K := isCompact_iff_compactSpace.mp hK
      rw [connectedComponentIn_eq_image hx]
      exact isClosed_connectedComponent.isCompact.image continuous_subtype_val
    obtain ⟨O, hO, h5, -, -, h6⟩ := hG.exists_nhd h4 h3 isOpen_univ (subset_univ _)
    obtain ⟨B, h7, h8, h9, h10⟩ := exists_clopen hK hx hO h5
    exact ⟨B, O, h7, h8, h9 (mem_connectedComponentIn hx), h10, hO, h6⟩
  choose B O hB1 hB2 hB3 hB4 hO1 hO2 using hcomp
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun x : ↥K => (K \ B x)ᶜ)
    (fun x => (hB2 x).isClosed.isOpen_compl) (fun z hz => mem_iUnion.mpr
      ⟨⟨z, hz⟩, fun h => h.2 (hB3 ⟨z, hz⟩)⟩)
  let e := t.equivFin
  let f : Fin t.card → Set ℂ := fun i => B (e.symm i).1
  let D := disjointed f
  have hDf : ∀ i, D i ⊆ f i := fun i => disjointed_subset f i
  have hDd : Pairwise (Function.onFun Disjoint D) := disjoint_disjointed f
  have hDu : ∀ z ∈ K, ∃ i, z ∈ D i := by
    intro z hz
    obtain ⟨x, hx, hz'⟩ := mem_iUnion₂.mp (ht hz)
    have h1 : z ∈ ⋃ i, f i := by
      refine mem_iUnion.mpr ⟨e ⟨x, hx⟩, ?_⟩
      simp only [f, Equiv.symm_apply_apply]
      by_contra h
      exact hz' ⟨hz, h⟩
    rw [← iUnion_disjointed] at h1
    exact mem_iUnion.mp h1
  have hDK : ∀ i, D i ⊆ K := fun i z hz => (hB4 _ (hDf i hz)).1
  have hDc : ∀ i, IsCompact (K \ D i) ∧ IsCompact (D i) := by
    intro i
    have h1 : ∀ i, IsClosed (f i) := fun i => (hB1 _).isClosed
    have h2 : ∀ i, IsClosed (K \ f i) := fun i => (hB2 _).isClosed
    have e1 : K \ D i = (K \ f i) ∪ ⋃ j ∈ Finset.Iio i, K ∩ f j := by
      ext z
      simp only [D, disjointed_apply, mem_sdiff, Finset.sup_eq_iSup, mem_union, mem_iUnion,
        mem_inter_iff, iSup_eq_iUnion, exists_prop]
      constructor
      · rintro ⟨h3, h4⟩
        by_cases h5 : z ∈ f i
        · by_contra h6
          exact h4 ⟨h5, fun ⟨j, hj, hjz⟩ => h6 (Or.inr ⟨j, hj, h3, hjz⟩)⟩
        · exact Or.inl ⟨h3, h5⟩
      · rintro (⟨h3, h4⟩ | ⟨j, hj, h3, h4⟩)
        · exact ⟨h3, fun h => h4 h.1⟩
        · exact ⟨h3, fun h => h.2 ⟨j, hj, h4⟩⟩
    have e2 : D i = f i ∩ ⋂ j ∈ Finset.Iio i, K \ f j := by
      ext z
      simp only [D, disjointed_apply, mem_sdiff, Finset.sup_eq_iSup, mem_iUnion,
        mem_inter_iff, iSup_eq_iUnion, exists_prop, mem_iInter]
      constructor
      · rintro ⟨h3, h4⟩
        exact ⟨h3, fun j hj => ⟨(hB4 _ h3).1, fun h => h4 ⟨j, hj, h⟩⟩⟩
      · rintro ⟨h3, h4⟩
        exact ⟨h3, fun ⟨j, hj, h⟩ => (h4 j hj).2 h⟩
    constructor
    · refine hK.of_isClosed_subset ?_ sdiff_subset
      rw [e1]
      exact (h2 i).union (isClosed_biUnion_finset fun j _ => hK.isClosed.inter (h1 j))
    · refine hK.of_isClosed_subset ?_ (hDK i)
      rw [e2]
      exact (h1 i).inter (isClosed_biInter fun j _ => h2 j)
  let Gs : Fin t.card → Set ℂ := fun i => O (e.symm i).1 ∩ ins (range c) ∩
    {z | infEDist z (D i) < infEDist z (K \ D i)}
  have hGo : ∀ i, IsOpen (Gs i) := fun i => ((hO1 _).inter hJ.isOpen_inner).inter
    (isOpen_lt continuous_infEDist continuous_infEDist)
  have hDG : ∀ i, D i ⊆ Gs i := by
    intro i z hz
    refine ⟨⟨(hB4 _ (hDf i hz)).2, hKi (hDK i hz)⟩, ?_⟩
    change infEDist z (D i) < infEDist z (K \ D i)
    rw [infEDist_zero_of_mem hz]
    exact infEDist_pos_iff_notMem_closure.mpr (by
      rw [(hDc i).1.isClosed.closure_eq]; exact fun h => h.2 hz)
  have hGK : ∀ i, ∀ z ∈ Gs i, z ∈ K → z ∈ D i := by
    intro i z hz hzK
    by_contra h
    have h1 : infEDist z (K \ D i) = 0 := infEDist_zero_of_mem ⟨hzK, h⟩
    have h2 : infEDist z (D i) < infEDist z (K \ D i) := hz.2
    rw [h1] at h2
    exact absurd h2 not_lt_zero
  have hGd : ∀ i j, i ≠ j → Disjoint (Gs i) (Gs j) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro z hz hz'
    have h1 : infEDist z (D i) < infEDist z (K \ D i) := hz.2
    have h2 : infEDist z (D j) < infEDist z (K \ D j) := hz'.2
    have h3 : infEDist z (K \ D i) ≤ infEDist z (D j) := infEDist_anti fun y hy =>
      ⟨hDK j hy, fun h => (hDd hij).le_bot ⟨h, hy⟩⟩
    have h4 : infEDist z (K \ D j) ≤ infEDist z (D i) := infEDist_anti fun y hy =>
      ⟨hDK i hy, fun h => (hDd hij).le_bot ⟨hy, h⟩⟩
    exact absurd (h1.trans_le (h3.trans (h2.le.trans h4))) (lt_irrefl _)
  have hGV : ∀ i, Gs i \ D i ⊆ V := by
    rintro i z ⟨hz, hz'⟩
    by_contra h
    exact hz' (hGK i z hz ⟨Or.inl hz.1.2, h⟩)
  have hθ : ∀ i, ∃ θ : ℂ → H, ∀ γ : C(I, ℂ), range γ ⊆ Gs i \ D i →
      τ γ = (θ (γ 0))⁻¹ * θ (γ 1) := by
    intro i
    have h1 := hτ.mono (hGV i)
    refine exists_potential h1 fun γ hγ h01 => pot_of_jordan
      ((hGo i).sdiff (hDc i).2.isClosed) h1 (fun c' hc' hc'V => ?_) γ hγ h01
    exact hF c' hc' (hc'V.trans (hGV i)) ((hO2 _).mono fun z hz => (hc'V hz).1.1.1)
  choose θ hθ using hθ
  let Os : Option (Fin t.card) → Set ℂ := fun o => o.elim V Gs
  let τs : Option (Fin t.card) → C(I, ℂ) → H := fun o => o.elim τ
    fun i γ => (θ i (γ 0))⁻¹ * θ i (γ 1)
  have hmix : ∀ i (γ : C(I, ℂ)), range γ ⊆ V ∩ Gs i → τ γ = (θ i (γ 0))⁻¹ * θ i (γ 1) :=
    fun i γ hγ => hθ i γ fun z hz => ⟨(hγ hz).2, fun h => (hDK i h).2 (hγ hz).1⟩
  obtain ⟨T, hT, hTe⟩ := vk (O := Os) (τ := τs) (by
      rintro (_ | i)
      · exact hVo
      · exact hGo i) (by
      rintro (_ | i)
      · exact hτ
      · exact IsTr.pot _ _) (by
      rintro (_ | i) (_ | j) γ hγ
      · rfl
      · exact hmix j γ hγ
      · exact (hmix i γ fun z hz => (hγ hz).symm).symm
      · by_cases hij : i = j
        · rw [hij]
        · have := hγ (mem_range_self 0)
          exact absurd this.2 (Set.disjoint_left.mp (hGd i j hij) this.1))
  have hcov : cins (range c) ⊆ ⋃ o, Os o := by
    intro z hz
    by_cases h : z ∈ V
    · exact mem_iUnion.mpr ⟨none, h⟩
    · obtain ⟨i, hi⟩ := hDu z ⟨hz, h⟩
      exact mem_iUnion.mpr ⟨some i, hDG i hi⟩
  have e0 : T c = τ c := hTe none c hcV
  rw [← e0]
  obtain ⟨Ψ, hΨ⟩ := sch hc
  have h1 : c = (Ψ : C(ℂ, ℂ)).comp circ := by ext t; exact (hΨ t).symm
  have h2 : closedBall (0 : ℂ) 1 ⊆ Ψ ⁻¹' ⋃ o, Os o := by
    intro z hz
    refine hcov ?_
    rw [← ball_union_sphere, ← range_circ] at hz
    rcases hz with hz | ⟨t, rfl⟩
    · left
      have e1 : ins (range c) = Ψ '' ball 0 1 := image_ins hc Ψ hΨ
      exact (e1.symm ▸ mem_image_of_mem _ hz : Ψ z ∈ ins (range c))
    · right; exact ⟨t, (hΨ t).symm⟩
  have h3 := (hT.comp (Ψ : C(ℂ, ℂ))).mono h2
  have h4 := convex_path h3 (convex_closedBall 0 1) circ (by
    rw [range_circ]; exact sphere_subset_closedBall)
  rw [jc_circ.1, sg_self, h3.const (sphere_subset_closedBall
    (mem_sphere_zero_iff_norm.mpr (norm_circ 1)))] at h4
  rw [h1]
  exact h4
end p7
section p8
theorem split_pre {X : Type*} [TopologicalSpace X] {K A B : Set X} (hK : IsPreconnected K)
    (hA : IsClosed A) (hB : IsClosed B) (hAB : K ⊆ A ∪ B) (hi : IsPreconnected (K ∩ A ∩ B)) :
    IsPreconnected (K ∩ A) := by
  rw [isPreconnected_closed_iff] at hK hi ⊢
  intro t t' ht ht' hs ⟨x, hx, hxt⟩ ⟨y, hy, hyt⟩
  have key : ∀ t t' : Set X, IsClosed t → IsClosed t' → K ∩ A ⊆ t ∪ t' → ∀ x y, x ∈ K ∩ A → x ∈ t →
      y ∈ K ∩ A → y ∈ t' → ¬ (K ∩ A ∩ B ∩ t').Nonempty → (K ∩ A ∩ (t ∩ t')).Nonempty := by
    intro t t' ht ht' hs x y hx hxt hy hyt h2
    obtain ⟨z, hzK, hz1, hz2⟩ := hK ((A ∩ t) ∪ B) (A ∩ t') ((hA.inter ht).union hB) (hA.inter ht')
      (fun z hz => by
        rcases hAB hz with h | h
        · rcases hs ⟨hz, h⟩ with h' | h'
          · exact Or.inl (Or.inl ⟨h, h'⟩)
          · exact Or.inr ⟨h, h'⟩
        · exact Or.inl (Or.inr h)) ⟨x, hx.1, Or.inl ⟨hx.2, hxt⟩⟩ ⟨y, hy.1, hy.2, hyt⟩
    rcases hz1 with hz1 | hz1
    · exact ⟨z, ⟨hzK, hz2.1⟩, hz1.2, hz2.2⟩
    · exact absurd ⟨z, ⟨⟨hzK, hz2.1⟩, hz1⟩, hz2.2⟩ h2
  by_cases h2 : (K ∩ A ∩ B ∩ t').Nonempty
  · by_cases h1 : (K ∩ A ∩ B ∩ t).Nonempty
    · obtain ⟨z, hz, hz'⟩ := hi t t' ht ht' (fun z hz => hs hz.1) h1 h2
      exact ⟨z, hz.1, hz'⟩
    · rw [inter_comm t t']
      exact key t' t ht' ht (by rw [union_comm]; exact hs) y x hy hyt hx hxt h1
  · exact key t t' ht ht' hs x y hx hxt hy hyt h2
theorem nrm {r : ℝ} (hr : 0 ≤ r) {w : ℂ} (hw : ‖w‖ = 1) : ‖(r : ℂ) * w‖ = r := by
  rw [norm_mul, hw, mul_one, Complex.norm_real, Real.norm_of_nonneg hr]
variable {G : Type} [Group G] {act : G →* (ℂ ≃ₜ ℂ)}
theorem PD.nw0 (hG : PD act) {V : Set ℂ} (hVo : IsOpen V) (hV : ∀ g z, z ∈ V → act g z ∈ V)
    (hV1 : ∀ z, ‖z‖ ≤ 1 → z ∉ V) (hD : Fr act (closedBall 0 2)) {T : Set ℂ} (hT : JP T)
    (hT1 : ∀ z ∈ T, z ∉ V → ‖z‖ ≤ 1) {b : C(I, ℂ)} (hb1 : ∀ t, ‖b t‖ = 1) (hbne : b 0 ≠ b 1)
    (hJ0 : ∀ r : ℝ, 1 < r → r ≤ 2 → (r : ℂ) * b 0 ∈ V) (hJ1 : ∀ r : ℝ, 1 < r → r ≤ 2 → (r : ℂ) * b 1 ∈ V)
    (hcon : ∀ r : ℝ, 1 < r → r < 3 / 2 → ∃ C, IsPreconnected C ∧ C ⊆ V ∧ (r : ℂ) * b 0 ∈ C ∧
      (r : ℂ) * b 1 ∈ C)
    (hs : ∀ (s : ℝ) t, 0 < s → s < 3 / 2 → t ≠ 0 → t ≠ 1 → (s : ℂ) * b t ∈ ins T)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (r : ℝ) (ts : C(I, ℂ)), 1 < r ∧ r < 1 + ε ∧ r < 3 / 2 ∧ Function.Injective ts ∧
      ts 0 = r * b 0 ∧ ts 1 = r * b 1 ∧ range ts ⊆ V ∧ (∀ t, ‖ts t‖ ≤ r → t = 0 ∨ t = 1) ∧
      Fr act (range ts ∪ closedBall 0 r) := by
  set d : Set ℂ := closedBall 0 1 with hd
  have hdV : d ⊆ Vᶜ := fun z hz => hV1 z (mem_closedBall_zero_iff.mp hz)
  have hTd : ∀ z ∈ T, z ∈ Vᶜ → z ∈ d := fun z h1 h2 => mem_closedBall_zero_iff.mpr (hT1 z h1 h2)
  set A : Set ℂ := cins T ∪ d with hA
  set B : Set ℂ := (ins T)ᶜ ∪ d with hB
  have hdA : d ⊆ A := subset_union_right
  have hdB : d ⊆ B := subset_union_right
  have hAc : IsCompact A := hT.isCompact_closure_inner.union (isCompact_closedBall 0 1)
  have hBc : IsClosed B := hT.isOpen_inner.isClosed_compl.union isClosed_closedBall
  have hAB : ∀ z, z ∈ A ∪ B := by
    intro z
    by_cases h : z ∈ ins T
    · exact Or.inl (Or.inl (Or.inl h))
    · exact Or.inr (Or.inl h)
  set Y : Set ℂ := Vᶜ ∩ A with hY
  have hYc : IsCompact Y := hAc.inter_left hVo.isClosed_compl
  have h0d : (0 : ℂ) ∈ d := mem_closedBall_self zero_le_one
  have h0Y : (0 : ℂ) ∈ Y := ⟨hdV h0d, hdA h0d⟩
  have hdc : IsPreconnected d := (convex_closedBall (0 : ℂ) 1).isPreconnected
  set Q : Set ℂ := connectedComponentIn Vᶜ 0 with hQ
  set T0 : Set ℂ := connectedComponentIn Y 0 with hT0
  have hQV : Q ⊆ Vᶜ := connectedComponentIn_subset _ _
  have hdQ : d ⊆ Q := hdc.subset_connectedComponentIn h0d hdV
  have hT0Y : T0 ⊆ Y := connectedComponentIn_subset _ _
  have h0T : (0 : ℂ) ∈ T0 := mem_connectedComponentIn h0Y
  have hT0p : IsPreconnected T0 := isPreconnected_connectedComponentIn
  have hT0Q : T0 ⊆ Q := hT0p.subset_connectedComponentIn h0T fun z hz => (hT0Y hz).1
  have hAin : ∀ z ∈ A, z ∉ d → z ∈ Vᶜ → z ∈ ins T := by
    rintro z (h | h) h1 h2
    · rcases h with h | h
      · exact h
      · exact absurd (hTd z h h2) h1
    · exact absurd h h1
  have hABd : Q ∩ A ∩ B = d := by
    ext z
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      by_contra h
      exact (h3.resolve_right h) (hAin z h2 h (hQV h1))
    · exact fun h => ⟨⟨hdQ h, hdA h⟩, hdB h⟩
  have hQp : IsPreconnected Q := isPreconnected_connectedComponentIn
  have hQA : IsPreconnected (Q ∩ A) :=
    split_pre hQp hAc.isClosed hBc (fun z _ => hAB z) (by rw [hABd]; exact hdc)
  have hQB : IsPreconnected (Q ∩ B) :=
    split_pre hQp hBc hAc.isClosed (fun z _ => (hAB z).symm)
      (by rw [inter_right_comm, hABd]; exact hdc)
  have hQAT : Q ∩ A ⊆ T0 := hQA.subset_connectedComponentIn ⟨hdQ h0d, hdA h0d⟩
    fun z hz => ⟨hQV hz.1, hz.2⟩
  have hdT : d ⊆ T0 := fun z hz => hQAT ⟨hdQ hz, hdA hz⟩
  have hinv : ∀ (g : G) (K : Set ℂ), K ⊆ Vᶜ → act g '' K ⊆ Vᶜ := fun g K hK => by
    rw [← inv_im_compl hV g]; exact image_mono hK
  have hDd : Fr act d := hD.mono (closedBall_subset_closedBall one_le_two)
  have hswap : ∀ (g : G) (K L : Set ℂ), (act g '' K ∩ L).Nonempty → (act g⁻¹ '' L ∩ K).Nonempty := by
    rintro g K L ⟨_, ⟨z, hz, rfl⟩, h⟩
    refine ⟨z, ⟨_, h, ?_⟩, hz⟩
    rw [map_inv]; exact (act g).symm_apply_apply z
  have hi : ∀ g : G, g ≠ 1 → (act g '' T0 ∩ T0).Nonempty → (act g '' T0 ∩ d).Nonempty := by
    intro g hg ⟨z, hz1, hz2⟩
    by_contra hno
    have hdis : ∀ w ∈ act g '' T0, w ∉ d := fun w hw hwd => hno ⟨w, hw, hwd⟩
    have hgV : act g '' T0 ⊆ Vᶜ := hinv g _ (hT0Q.trans hQV)
    have hpre : IsPreconnected (act g '' T0) := hT0p.image _ (act g).continuous.continuousOn
    have h1 : act g '' T0 ⊆ ins T := by
      refine hT.subset_inner hpre (Set.disjoint_left.mpr fun w hw hwT =>
        hdis w hw (hTd w hwT (hgV hw))) ⟨z, hz1, hAin z (hT0Y hz2).2 (hdis z hz1) (hgV hz1)⟩
    have h2 : act g '' T0 ⊆ Q := by
      rw [hQ, connectedComponentIn_eq (hT0Q hz2)]
      exact hpre.subset_connectedComponentIn hz1 hgV
    exact hG.no_self' hYc hT0Y ⟨0, h0T⟩ hg fun w hw =>
      hQAT ⟨h2 hw, Or.inl (Or.inl (h1 hw))⟩
  have hii : ∀ g : G, g ≠ 1 → (act g '' d ∩ T0).Nonempty → act g '' d ⊆ ins T := by
    intro g hg ⟨z, hz1, hz2⟩
    have hgV : act g '' d ⊆ Vᶜ := hinv g _ hdV
    have hdis : ∀ w ∈ act g '' d, w ∉ d := fun w hw hwd => Set.disjoint_left.mp (hDd g hg) hw hwd
    exact hT.subset_inner (hdc.image _ (act g).continuous.continuousOn)
      (Set.disjoint_left.mpr fun w hw hwT => hdis w hw (hTd w hwT (hgV hw)))
      ⟨z, hz1, hAin z (hT0Y hz2).2 (hdis z hz1) (hgV hz1)⟩
  have hF : Fr act T0 := by
    intro g hg
    by_contra hnd
    obtain ⟨z, hz1, hz2⟩ := Set.not_disjoint_iff.mp hnd
    have hg' : g⁻¹ ≠ 1 := inv_ne_one.mpr hg
    have a1 := hi g hg ⟨z, hz1, hz2⟩
    have a2 := hi g⁻¹ hg' (hswap g _ _ ⟨z, hz1, hz2⟩)
    have b1 := hii g⁻¹ hg' (hswap g _ _ a1)
    have b2 := hii g hg (by simpa using hswap g⁻¹ _ _ a2)
    have hdis : Disjoint (act g⁻¹ '' (Q ∩ B)) T := by
      refine Set.disjoint_left.mpr ?_
      rintro _ ⟨w, hw, rfl⟩ hwT
      have h1 : act g⁻¹ w ∈ d := hTd _ hwT (hinv g⁻¹ _ (inter_subset_left.trans hQV)
        (mem_image_of_mem _ hw))
      have h2 : w ∈ act g '' d := ⟨_, h1, by rw [map_inv]; exact (act g).apply_symm_apply w⟩
      rcases hw.2 with h | h
      · exact h (b2 h2)
      · exact Set.disjoint_left.mp (hDd g hg) h2 h
    have h1 : act g⁻¹ '' (Q ∩ B) ⊆ ins T := hT.subset_inner
      (hQB.image _ (act g⁻¹).continuous.continuousOn) hdis
      ⟨act g⁻¹ 0, mem_image_of_mem _ ⟨hdQ h0d, hdB h0d⟩, b1 (mem_image_of_mem _ h0d)⟩
    have h2 : Q ⊆ A ∪ act g '' cins T := by
      intro w hw
      rcases hAB w with h | h
      · exact Or.inl h
      · refine Or.inr ⟨act g⁻¹ w, Or.inl (h1 (mem_image_of_mem _ ⟨hw, h⟩)), ?_⟩
        rw [map_inv]; exact (act g).apply_symm_apply w
    have h3 := hG.fr_comp hV (hdV h0d)
      (hAc.union (hT.isCompact_closure_inner.image (act g).continuous)) h2 g hg
    exact Set.disjoint_left.mp h3 (image_mono hT0Q hz1) (hT0Q hz2)
  have hT0c : IsCompact T0 := by
    rw [hT0, connectedComponentIn_eq_image h0Y]
    have := isCompact_iff_compactSpace.mp hYc
    exact isClosed_connectedComponent.isCompact.image continuous_subtype_val
  obtain ⟨O, hO, hTO, -, hOb, hOF⟩ := hG.exists_nhd hT0c hF isOpen_univ (subset_univ _)
  obtain ⟨B0, hB0, hB0', hTB, hBO⟩ := exists_clopen hYc h0Y hO hTO
  obtain ⟨e, he0, he1, heA, -⟩ := exists_eps (hO.inter hB0'.isClosed.isOpen_compl) isOpen_univ
    (fun z hz => ⟨hTO (hdT hz), fun h => h.2 (hTB (hdT hz))⟩) (subset_univ _)
  obtain ⟨r, hr1, hre, hrε, hr2⟩ : ∃ r : ℝ, 1 < r ∧ r ≤ 1 + e ∧ r < 1 + ε ∧ r < 3 / 2 := by
    refine ⟨1 + min e (min ε (1 / 2)) / 2, ?_, ?_, ?_, ?_⟩
    · have : 0 < min e (min ε (1 / 2)) := lt_min he0 (lt_min hε (by norm_num))
      linarith
    · have := min_le_left e (min ε (1 / 2)); linarith
    · have h1 := (min_le_right e (min ε (1 / 2))).trans (min_le_left _ _); linarith
    · have h1 := (min_le_right e (min ε (1 / 2))).trans (min_le_right _ _); linarith
  have hrA : closedBall (0 : ℂ) r ⊆ O ∩ (Y \ B0)ᶜ := (closedBall_subset_closedBall hre).trans heA
  have hr0 : 0 ≤ r := by linarith
  have hrb : ∀ t, (r : ℂ) * b t ∈ closedBall (0 : ℂ) r := fun t =>
    mem_closedBall_zero_iff.mpr (nrm hr0 (hb1 t)).le
  obtain ⟨R, hR⟩ := hOb.subset_ball (0 : ℂ)
  have hB0V : B0 ⊆ Vᶜ := fun z hz => (hBO hz).1.1
  set K2 : Set ℂ := d ∪ (Y \ B0) ∪ ((Vᶜ \ ins T) ∩ closedBall 0 R) ∪ (Oᶜ ∩ closedBall 0 R) with hK2
  have hK2c : IsCompact K2 := by
    refine (((isCompact_closedBall 0 1).union hB0').union ?_).union ?_
    · exact (isCompact_closedBall 0 R).inter_left (hVo.isClosed_compl.sdiff hT.isOpen_inner)
    · exact (isCompact_closedBall 0 R).inter_left hO.isClosed_compl
  have hK12 : B0 ∩ K2 = d := by
    ext z
    constructor
    · rintro ⟨h1, ((h2 | h2) | h2) | h2⟩
      · exact h2
      · exact absurd h1 h2.2
      · by_contra h
        exact h2.1.2 (hAin z (hBO h1).1.2 h h2.1.1)
      · exact absurd (hBO h1).2 h2.1
    · exact fun h => ⟨hTB (hdT h), Or.inl (Or.inl (Or.inl h))⟩
  have hVn : ∀ z ∈ V, z ∈ O → z ∉ B0 ∪ K2 := by
    rintro z hz hzO (h | ((h | h) | h) | h)
    · exact hB0V h hz
    · exact hdV h hz
    · exact h.1.1 hz
    · exact h.1.1 hz
    · exact h.1 hzO
  have hP := hVn _ (hJ0 r hr1 (by linarith)) (hrA (hrb 0)).1
  have hP' := hVn _ (hJ1 r hr1 (by linarith)) (hrA (hrb 1)).1
  obtain ⟨C, hC1, hC2, hC3, hC4⟩ := hcon r hr1 hr2
  have hj := PaperLib.GraphMinor.Surface.janiszewski hB0 hK2c (by rw [hK12]; exact hdc) hP hP'
    (hC1.subset_connectedComponentIn hC3 (fun z hz h => hB0V h (hC2 hz)) hC4)
    ((isPreconnected_range (f := fun t => (r : ℂ) * b t) (by fun_prop)).subset_connectedComponentIn
      ⟨0, rfl⟩ (by
        rintro _ ⟨t, rfl⟩ (((h | h) | h) | h)
        · have h1 := mem_closedBall_zero_iff.mp h
          rw [nrm hr0 (hb1 t)] at h1
          linarith
        · exact (hrA (hrb t)).2 h
        · by_cases h0 : t = 0
          · exact h.1.1 (by simp only [h0]; exact hJ0 r hr1 (by linarith))
          · by_cases h1 : t = 1
            · exact h.1.1 (by simp only [h1]; exact hJ1 r hr1 (by linarith))
            · exact h.1.2 (hs r t (by linarith) hr2 h0 h1)
        · exact h.1 (hrA (hrb t)).1) ⟨1, rfl⟩)
  set C' := connectedComponentIn (B0 ∪ K2)ᶜ ((r : ℂ) * b 0) with hC'
  have hC's : C' ⊆ (B0 ∪ K2)ᶜ := connectedComponentIn_subset _ _
  have hC'o : IsOpen C' := ((hB0.union hK2c).isClosed.isOpen_compl).connectedComponentIn
  have hC'c : IsConnected C' := isConnected_connectedComponentIn_iff.mpr hP
  have hC'O : C' ⊆ O := by
    refine hC'c.isPreconnected.subset_left_of_subset_union hO
      (isClosed_closedBall (x := (0 : ℂ)) (ε := R)).isOpen_compl
      (Set.disjoint_left.mpr fun z hz h => h (ball_subset_closedBall (hR hz))) (fun z hz => ?_)
      ⟨_, mem_connectedComponentIn hP, (hrA (hrb 0)).1⟩
    by_contra h
    rw [mem_union, not_or] at h
    exact hC's hz (Or.inr (Or.inr ⟨h.1, not_not.mp h.2⟩))
  have hC'V : C' ⊆ V := by
    intro z hz
    by_contra h
    have h1 := hC's hz
    have h2 : z ∈ closedBall (0 : ℂ) R := ball_subset_closedBall (hR (hC'O hz))
    by_cases h3 : z ∈ ins T
    · have h4 : z ∈ Y := ⟨h, Or.inl (Or.inl h3)⟩
      by_cases h5 : z ∈ B0
      · exact h1 (Or.inl h5)
      · exact h1 (Or.inr (Or.inl (Or.inl (Or.inr ⟨h4, h5⟩))))
    · exact h1 (Or.inr (Or.inl (Or.inr ⟨⟨h, h3⟩, h2⟩)))
  obtain ⟨π, hπ⟩ := (hC'o.isConnected_iff_isPathConnected.mp hC'c).joinedIn _
    (mem_connectedComponentIn hP) _ hj
  obtain ⟨t0, ht0⟩ : ∃ t0, ∀ t, ‖π t0‖ ≤ ‖π t‖ := by
    obtain ⟨t0, -, h⟩ := isCompact_univ.exists_isMinOn univ_nonempty (f := fun t => ‖π t‖)
      π.continuous.norm.continuousOn
    exact ⟨t0, fun t => h (mem_univ t)⟩
  have hm1 : 1 < ‖π t0‖ := by
    by_contra h
    exact hV1 _ (not_lt.mp h) (hC'V (hπ t0))
  have hm2 : ‖π t0‖ ≤ r := by
    have := ht0 0
    rwa [π.source, nrm hr0 (hb1 0)] at this
  obtain ⟨r1, h11, h12⟩ : ∃ r1, 1 < r1 ∧ r1 < ‖π t0‖ := exists_between hm1
  have h13 : r1 < r := h12.trans_le hm2
  let πc : C(I, ℂ) := ⟨π, π.continuous⟩
  let s0 := sg ((r1 : ℂ) * b 0) (r * b 0)
  let s1 := sg ((r : ℂ) * b 1) (r1 * b 1)
  have hc1 : s0 1 = πc 0 := by simp [s0, πc]
  have hc2 : cat s0 πc hc1 1 = s1 0 := by rw [cat_one]; simp [s1, πc]
  let e2 := cat (cat s0 πc hc1) s1 hc2
  have hs0 : ∀ t, ∃ s : ℝ, r1 ≤ s ∧ s ≤ r ∧ s0 t = s * b 0 := fun t => by
    refine ⟨r1 + t * (r - r1), ?_, ?_, ?_⟩
    · nlinarith [t.2.1]
    · nlinarith [t.2.2]
    · simp only [s0, sg_apply, Complex.real_smul]; push_cast; ring
  have hs1 : ∀ t, ∃ s : ℝ, r1 ≤ s ∧ s ≤ r ∧ s1 t = s * b 1 := fun t => by
    refine ⟨r + t * (r1 - r), ?_, ?_, ?_⟩
    · nlinarith [t.2.2]
    · nlinarith [t.2.1]
    · simp only [s1, sg_apply, Complex.real_smul]; push_cast; ring
  have hran : range e2 = range s0 ∪ range πc ∪ range s1 := by rw [range_cat, range_cat]
  have hreV : range e2 ⊆ V := by
    rw [hran]
    rintro _ ((⟨t, rfl⟩ | ⟨t, rfl⟩) | ⟨t, rfl⟩)
    · obtain ⟨s, h1, h2, h3⟩ := hs0 t
      rw [h3]; exact hJ0 s (by linarith) (by linarith)
    · exact hC'V (hπ t)
    · obtain ⟨s, h1, h2, h3⟩ := hs1 t
      rw [h3]; exact hJ1 s (by linarith) (by linarith)
  have hreO : range e2 ⊆ O := by
    rw [hran]
    rintro _ ((⟨t, rfl⟩ | ⟨t, rfl⟩) | ⟨t, rfl⟩)
    · obtain ⟨s, h1, h2, h3⟩ := hs0 t
      rw [h3]
      exact (hrA (mem_closedBall_zero_iff.mpr ((nrm (by linarith) (hb1 0)).le.trans h2))).1
    · exact hC'O (hπ t)
    · obtain ⟨s, h1, h2, h3⟩ := hs1 t
      rw [h3]
      exact (hrA (mem_closedBall_zero_iff.mpr ((nrm (by linarith) (hb1 1)).le.trans h2))).1
  have hrer : ∀ z ∈ range e2, ‖z‖ ≤ r1 → z = r1 * b 0 ∨ z = r1 * b 1 := by
    rw [hran]
    rintro _ ((⟨t, rfl⟩ | ⟨t, rfl⟩) | ⟨t, rfl⟩) hn
    · obtain ⟨s, h1, h2, h3⟩ := hs0 t
      rw [h3, nrm (by linarith) (hb1 0)] at hn
      left; rw [h3, le_antisymm hn h1]
    · exact absurd (ht0 t) (not_le.mpr (lt_of_le_of_lt hn h12))
    · obtain ⟨s, h1, h2, h3⟩ := hs1 t
      rw [h3, nrm (by linarith) (hb1 1)] at hn
      right; rw [h3, le_antisymm hn h1]
  have hr10 : (r1 : ℂ) ≠ 0 := by exact_mod_cast (by linarith : (0 : ℝ) < r1).ne'
  have he20 : e2 0 = r1 * b 0 := by rw [cat_zero, cat_zero]; simp [s0]
  have he21 : e2 1 = r1 * b 1 := by rw [cat_one]; simp [s1]
  obtain ⟨f, hf, hfi, hf0, hf1, hfr⟩ := PaperLib.GraphMinor.Surface.exists_arc_of_path e2.continuous
    (by rw [he20, he21]; exact fun h => hbne (mul_left_cancel₀ hr10 h))
  have hf0' : f 0 = r1 * b 0 := hf0.trans he20
  have hf1' : f 1 = r1 * b 1 := hf1.trans he21
  refine ⟨r1, ⟨f, hf⟩, h11, by linarith, by linarith, hfi, hf0', hf1', hfr.trans hreV,
    fun t ht => ?_, hOF.mono (union_subset (hfr.trans hreO)
      ((closedBall_subset_closedBall h13.le).trans (hrA.trans inter_subset_left)))⟩
  rcases hrer _ (hfr (mem_range_self t)) ht with h | h
  · exact Or.inl (hfi (h.trans hf0'.symm))
  · exact Or.inr (hfi (h.trans hf1'.symm))
end p8
section p9
theorem sector {T : Set ℂ} (hT : JP T) {b : C(I, ℂ)} (hb1 : ∀ t, ‖b t‖ = 1)
    (hbi : Function.Injective b) (hT2 : ∀ z ∈ T, ‖z‖ < 3 / 2 → ∃ s : ℝ, 0 ≤ s ∧
      (z = s * b 0 ∨ z = s * b 1)) {s0 : ℝ} {t0 : I} (h1 : 0 < s0) (h2 : s0 < 3 / 2) (h3 : t0 ≠ 0)
    (h4 : t0 ≠ 1) (h : (s0 : ℂ) * b t0 ∈ ins T) :
    ∀ (s : ℝ) t, 0 < s → s < 3 / 2 → t ≠ 0 → t ≠ 1 → (s : ℂ) * b t ∈ ins T := by
  let f : ℝ × ℝ → ℂ := fun x => (x.1 : ℂ) * b (projIcc 0 1 zero_le_one x.2)
  have hf : Continuous f := by
    have := b.continuous
    have h' : Continuous (projIcc (0 : ℝ) 1 zero_le_one) := continuous_projIcc
    fun_prop
  have hmem : ∀ (s : ℝ) (t : I), 0 < s → s < 3 / 2 → t ≠ 0 → t ≠ 1 →
      (s : ℂ) * b t ∈ f '' (Ioo 0 (3 / 2) ×ˢ Ioo 0 1) := fun s t h1 h2 h3 h4 =>
    ⟨(s, t), ⟨⟨h1, h2⟩, unitInterval.pos_iff_ne_zero.mpr h3, unitInterval.lt_one_iff_ne_one.mpr h4⟩, by
      simp only [f, projIcc_val]⟩
  have hS : IsPreconnected (f '' (Ioo 0 (3 / 2) ×ˢ Ioo 0 1)) :=
    (isPreconnected_Ioo.prod isPreconnected_Ioo).image _ hf.continuousOn
  have hd : Disjoint (f '' (Ioo 0 (3 / 2) ×ˢ Ioo 0 1)) T := by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨⟨s, t⟩, ⟨⟨hs1, hs2⟩, ht1, ht2⟩, rfl⟩ hz
    have hs1' : 0 < s := hs1
    have hn : ‖f (s, t)‖ = s := nrm hs1'.le (hb1 _)
    have hsc : (s : ℂ) ≠ 0 := by exact_mod_cast hs1'.ne'
    have hp : projIcc (0 : ℝ) 1 zero_le_one t = ⟨t, ht1.le, ht2.le⟩ :=
      projIcc_of_mem zero_le_one ⟨ht1.le, ht2.le⟩
    obtain ⟨s', hs', h5 | h5⟩ := hT2 _ hz (by rw [hn]; exact hs2)
    · have h6 : s = s' := by rw [← hn, h5, nrm hs' (hb1 _)]
      have h7 := hbi (mul_left_cancel₀ hsc (h5.trans (by rw [h6])))
      rw [hp] at h7
      exact ht1.ne' (congrArg Subtype.val h7)
    · have h6 : s = s' := by rw [← hn, h5, nrm hs' (hb1 _)]
      have h7 := hbi (mul_left_cancel₀ hsc (h5.trans (by rw [h6])))
      rw [hp] at h7
      exact ht2.ne (congrArg Subtype.val h7)
  have := hT.subset_inner hS hd ⟨_, hmem s0 t0 h1 h2 h3 h4, h⟩
  exact fun s t h1 h2 h3 h4 => this (hmem s t h1 h2 h3 h4)
variable {G : Type} [Group G] {act : G →* (ℂ ≃ₜ ℂ)}
theorem PD.nw1 (hG : PD act) {V : Set ℂ} (hVo : IsOpen V) (hV : ∀ g z, z ∈ V → act g z ∈ V)
    (hV1 : ∀ z, ‖z‖ ≤ 1 → z ∉ V) (hD : Fr act (closedBall 0 2)) {b b' : C(I, ℂ)}
    (hbi : Function.Injective b) (hbi' : Function.Injective b') (h0 : b' 0 = b 0) (h1 : b' 1 = b 1)
    (hu : range b ∪ range b' = sphere 0 1)
    (hJ0 : ∀ r : ℝ, 1 < r → r ≤ 2 → (r : ℂ) * b 0 ∈ V) (hJ1 : ∀ r : ℝ, 1 < r → r ≤ 2 → (r : ℂ) * b 1 ∈ V)
    (γ : C(I, ℂ)) (hγ : range γ ⊆ V) (hγ2 : ∀ t, 3 / 2 ≤ ‖γ t‖) (hγ0 : γ 0 = ((3 / 2 : ℝ) : ℂ) * b 0)
    (hγ1 : γ 1 = ((3 / 2 : ℝ) : ℂ) * b 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ (r : ℝ) (ts : C(I, ℂ)), 1 < r ∧ r < 1 + ε ∧ r < 3 / 2 ∧ Function.Injective ts ∧
      ts 0 = r * b 0 ∧ ts 1 = r * b 1 ∧ range ts ⊆ V ∧ (∀ t, ‖ts t‖ ≤ r → t = 0 ∨ t = 1) ∧
      Fr act (range ts ∪ closedBall 0 r) := by
  have hb1 : ∀ t, ‖b t‖ = 1 := fun t =>
    mem_sphere_zero_iff_norm.mp (hu ▸ Or.inl (mem_range_self t))
  have hb1' : ∀ t, ‖b' t‖ = 1 := fun t =>
    mem_sphere_zero_iff_norm.mp (hu ▸ Or.inr (mem_range_self t))
  have hbne : b 0 ≠ b 1 := fun h => zero_ne_one (hbi h)
  set w : ℂ := ((3 / 2 : ℝ) : ℂ) with hw
  have hw0 : w ≠ 0 := by rw [hw]; exact_mod_cast (by norm_num : (3 / 2 : ℝ) ≠ 0)
  have hwne : ∀ t, w * b t ≠ 0 := fun t => mul_ne_zero hw0 fun h => by
    have := hb1 t; rw [h, norm_zero] at this; exact zero_ne_one this
  obtain ⟨f, hf, hfi, hf0, hf1, hfr⟩ := PaperLib.GraphMinor.Surface.exists_arc_of_path γ.continuous
    (by rw [hγ0, hγ1]; exact fun h => hbne (mul_left_cancel₀ hw0 h))
  let α : C(I, ℂ) := ⟨f, hf⟩
  have hα0 : α 0 = w * b 0 := hf0.trans hγ0
  have hα1 : α 1 = w * b 1 := hf1.trans hγ1
  have hαV : range α ⊆ V := hfr.trans hγ
  have hα2 : ∀ t, 3 / 2 ≤ ‖α t‖ := fun t => by
    obtain ⟨s, hs⟩ := hfr (mem_range_self t)
    show _ ≤ ‖f t‖
    rw [← hs]; exact hγ2 s
  have hβc : sg (w * b 1) 0 1 = sg 0 (w * b 0) 0 := by simp
  let β := cat (sg (w * b 1) 0) (sg 0 (w * b 0)) hβc
  have e1 : ∀ s : I, sg (w * b 1) 0 s = ((3 / 2 * (1 - s) : ℝ) : ℂ) * b 1 := fun s => by
    simp only [sg_apply, Complex.real_smul, hw]; push_cast; ring
  have e2 : ∀ s : I, sg 0 (w * b 0) s = ((3 / 2 * s : ℝ) : ℂ) * b 0 := fun s => by
    simp only [sg_apply, Complex.real_smul, hw]; push_cast; ring
  have hβi : Function.Injective β := by
    refine cat_inj (sg_inj (hwne 1)) (sg_inj (hwne 0).symm) _ fun s t h => ?_
    rw [e1, e2] at h
    have hs1 := s.2.2
    have ht0 := t.2.1
    have h2 := congrArg norm h
    rw [nrm (by linarith) (hb1 1), nrm (by linarith) (hb1 0)] at h2
    by_cases ht : (t : ℝ) = 0
    · exact ⟨Subtype.ext (by simp only [Icc.coe_one]; linarith), Subtype.ext ht⟩
    · rw [h2] at h
      exact absurd (mul_left_cancel₀ (by exact_mod_cast (by positivity : (3 / 2 * (t : ℝ)) ≠ 0)) h).symm
        hbne
  have hβ : ∀ t, ∃ s : ℝ, 0 ≤ s ∧ s ≤ 3 / 2 ∧ ((β t = s * b 1 ∧ (s = 3 / 2 → t = 0)) ∨
      (β t = s * b 0 ∧ (s = 3 / 2 → t = 1))) := by
    intro t
    rcases cat_cases (sg (w * b 1) 0) (sg 0 (w * b 0)) hβc t with ⟨s, hs, h⟩ | ⟨s, hs, -, h⟩
    · refine ⟨3 / 2 * (1 - s), by nlinarith [s.2.2], by nlinarith [s.2.1], Or.inl ⟨h.trans (e1 s),
        fun h' => Subtype.ext ?_⟩⟩
      simp only [Icc.coe_zero]; linarith
    · refine ⟨3 / 2 * s, by nlinarith [s.2.1], by nlinarith [s.2.2], Or.inr ⟨h.trans (e2 s),
        fun h' => Subtype.ext ?_⟩⟩
      simp only [Icc.coe_one]; linarith
  have hab : α 1 = β 0 := by rw [hα1, cat_zero]; simp
  have hba : β 1 = α 0 := by rw [hα0, cat_one]; simp
  have hJC : JC (cat α β hab) := by
    refine jc_cat hfi hβi hab hba fun s t h => ?_
    have h2 := hα2 s
    obtain ⟨x, hx0, hx1, ⟨h3, h4⟩ | ⟨h3, h4⟩⟩ := hβ t
    · rw [h, h3, nrm hx0 (hb1 1)] at h2
      have hx : x = 3 / 2 := le_antisymm hx1 h2
      left
      refine ⟨hfi ?_, h4 hx⟩
      show α s = α 1
      rw [h, h3, hα1, hx]
    · rw [h, h3, nrm hx0 (hb1 0)] at h2
      have hx : x = 3 / 2 := le_antisymm hx1 h2
      right
      refine ⟨hfi ?_, h4 hx⟩
      show α s = α 0
      rw [h, h3, hα0, hx]
  set T : Set ℂ := range (cat α β hab) with hTd
  have hTe : T = range α ∪ range β := range_cat _ _ _
  have hT : JP T := hJC.jp
  have hT1 : ∀ z ∈ T, z ∉ V → ‖z‖ ≤ 1 := by
    rw [hTe]
    rintro _ (⟨t, rfl⟩ | ⟨t, rfl⟩) hz
    · exact absurd (hαV (mem_range_self t)) hz
    · obtain ⟨x, hx0, hx1, ⟨h3, -⟩ | ⟨h3, -⟩⟩ := hβ t <;> rw [h3] at hz ⊢ <;> rw [nrm hx0 (hb1 _)] <;>
        by_contra h
      · exact hz (hJ1 x (not_le.mp h) (by linarith))
      · exact hz (hJ0 x (not_le.mp h) (by linarith))
  have hT2 : ∀ z ∈ T, ‖z‖ < 3 / 2 → ∃ s : ℝ, 0 ≤ s ∧ (z = s * b 0 ∨ z = s * b 1) := by
    rw [hTe]
    rintro _ (⟨t, rfl⟩ | ⟨t, rfl⟩) hz
    · exact absurd (hα2 t) (not_le.mpr hz)
    · obtain ⟨x, hx0, -, ⟨h3, -⟩ | ⟨h3, -⟩⟩ := hβ t
      · exact ⟨x, hx0, Or.inr h3⟩
      · exact ⟨x, hx0, Or.inl h3⟩
  have hTs : ∀ s : ℝ, 0 ≤ s → s ≤ 3 / 2 → (s : ℂ) * b 0 ∈ T ∧ (s : ℂ) * b 1 ∈ T := by
    intro s hs0 hs1
    have hr : range β = range (sg (w * b 1) 0) ∪ range (sg 0 (w * b 0)) := range_cat _ _ _
    rw [hTe, hr]
    refine ⟨Or.inr (Or.inr ⟨⟨s / (3 / 2), by positivity, by rw [div_le_one (by norm_num)]; exact hs1⟩, ?_⟩),
      Or.inr (Or.inl ⟨⟨1 - s / (3 / 2), ?_, ?_⟩, ?_⟩)⟩
    · rw [e2]; congr 2; field_simp
    · rw [sub_nonneg, div_le_one (by norm_num)]; exact hs1
    · have : 0 ≤ s / (3 / 2) := by positivity
      linarith
    · rw [e1]; congr 2; field_simp; ring
  have hcon : ∀ r : ℝ, 1 < r → r < 3 / 2 → ∃ C, IsPreconnected C ∧ C ⊆ V ∧ (r : ℂ) * b 0 ∈ C ∧
      (r : ℂ) * b 1 ∈ C := by
    intro r hr1 hr2
    have c1 : sg ((r : ℂ) * b 0) (w * b 0) 1 = α 0 := by rw [hα0]; simp
    have c2 : cat (sg ((r : ℂ) * b 0) (w * b 0)) α c1 1 = sg (w * b 1) (r * b 1) 0 := by
      rw [cat_one, hα1]; simp
    refine ⟨range (cat (cat (sg ((r : ℂ) * b 0) (w * b 0)) α c1) (sg (w * b 1) (r * b 1)) c2),
      isPreconnected_range (ContinuousMap.continuous _), ?_, ⟨0, by rw [cat_zero, cat_zero]; simp⟩,
      ⟨1, by rw [cat_one]; simp⟩⟩
    rw [range_cat, range_cat]
    rintro _ ((⟨t, rfl⟩ | ⟨t, rfl⟩) | ⟨t, rfl⟩)
    · have : sg ((r : ℂ) * b 0) (w * b 0) t = ((r + t * (3 / 2 - r) : ℝ) : ℂ) * b 0 := by
        simp only [sg_apply, Complex.real_smul, hw]; push_cast; ring
      rw [this]
      exact hJ0 _ (by nlinarith [t.2.1]) (by nlinarith [t.2.2])
    · exact hαV (mem_range_self t)
    · have : sg (w * b 1) ((r : ℂ) * b 1) t = ((3 / 2 + t * (r - 3 / 2) : ℝ) : ℂ) * b 1 := by
        simp only [sg_apply, Complex.real_smul, hw]; push_cast; ring
      rw [this]
      exact hJ1 _ (by nlinarith [t.2.2]) (by nlinarith [t.2.1])
  have h0T : (0 : ℂ) ∈ T := by simpa using (hTs 0 le_rfl (by norm_num)).1
  have h0c : (0 : ℂ) ∈ closure (ins T) := by
    have : (0 : ℂ) ∈ frontier (ins T) := by rw [hT.frontier_inner]; exact h0T
    exact frontier_subset_closure this
  obtain ⟨z, hz, hz2⟩ := Metric.mem_closure_iff.mp h0c (3 / 2) (by norm_num)
  rw [dist_zero_left] at hz2
  have hzT : z ∉ T := hz.1
  have hz0 : z ≠ 0 := fun h => hzT (h ▸ h0T)
  have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hzc : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast hzn.ne'
  have fin : ∀ c : C(I, ℂ), Function.Injective c → (∀ t, ‖c t‖ = 1) → c 0 = b 0 → c 1 = b 1 →
      (∃ t, c t = (‖z‖ : ℂ)⁻¹ * z) → ∃ (r : ℝ) (ts : C(I, ℂ)), 1 < r ∧ r < 1 + ε ∧ r < 3 / 2 ∧
      Function.Injective ts ∧ ts 0 = r * b 0 ∧ ts 1 = r * b 1 ∧ range ts ⊆ V ∧
      (∀ t, ‖ts t‖ ≤ r → t = 0 ∨ t = 1) ∧ Fr act (range ts ∪ closedBall 0 r) := by
    intro c hci hc1 hc0 hc1' ⟨t, ht⟩
    have hzt : z = (‖z‖ : ℂ) * c t := by rw [ht, mul_inv_cancel_left₀ hzc]
    have ht0 : t ≠ 0 := by
      rintro rfl
      rw [hc0] at hzt
      exact hzT (hzt ▸ (hTs ‖z‖ hzn.le hz2.le).1)
    have ht1 : t ≠ 1 := by
      rintro rfl
      rw [hc1'] at hzt
      exact hzT (hzt ▸ (hTs ‖z‖ hzn.le hz2.le).2)
    have := sector hT hc1 hci (by rw [hc0, hc1']; exact hT2) hzn hz2 ht0 ht1 (hzt ▸ hz)
    have r1 := hG.nw0 hVo hV hV1 hD hT hT1 hc1 (fun h => zero_ne_one (hci h)) (by rw [hc0]; exact hJ0)
      (by rw [hc1']; exact hJ1) (by rw [hc0, hc1']; exact hcon) this hε
    rwa [hc0, hc1'] at r1
  have hmem : (‖z‖ : ℂ)⁻¹ * z ∈ range b ∪ range b' := by
    rw [hu, mem_sphere_zero_iff_norm, norm_mul, norm_inv, Complex.norm_real, norm_norm,
      inv_mul_cancel₀ hzn.ne']
  rcases hmem with h | h
  · exact fin b hbi hb1 rfl rfl h
  · exact fin b' hbi' hb1' h0 h1 h
theorem range_rev' {M : Type*} [TopologicalSpace M] (γ : C(I, M)) : range (rev γ) = range γ := by
  refine (range_rev γ).antisymm ?_
  rintro _ ⟨t, rfl⟩
  refine ⟨σ t, ?_⟩
  obtain ⟨c, h1, h2⟩ := sub_at γ 1 0 (σ t)
  rw [rev]
  refine h1.trans ?_
  congr 1
  refine Subtype.ext ?_
  rw [h2, coe_symm_eq]; simp
def smc (r : ℝ) (b : C(I, ℂ)) : C(I, ℂ) := ⟨fun t => (r : ℂ) * b t, by fun_prop⟩
theorem smc_apply (r : ℝ) (b : C(I, ℂ)) (t : I) : smc r b t = r * b t := rfl
theorem range_smc (r : ℝ) (b : C(I, ℂ)) : range (smc r b) = (fun w => (r : ℂ) * w) '' range b := by
  rw [← range_comp]; rfl
section theta
variable {b b' ts : C(I, ℂ)} {r : ℝ}
theorem jc_wave (hbi : Function.Injective b) (hb1 : ∀ t, ‖b t‖ = 1) (hr : 0 < r)
    (hs : Function.Injective ts) (h0 : ts 0 = r * b 0) (h1 : ts 1 = r * b 1)
    (h2 : ∀ t, ‖ts t‖ ≤ r → t = 0 ∨ t = 1) :
    ∃ c : C(I, ℂ), JC c ∧ range c = range ts ∪ range (smc r b) := by
  have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hbi' : Function.Injective (smc r b) := fun s t h => hbi (mul_left_cancel₀ hrc h)
  obtain ⟨ρ, hρi, hρr, e1, e2⟩ : ∃ ρ : C(I, ℂ), Function.Injective ρ ∧ range ρ = range (smc r b) ∧
      ts 1 = ρ 0 ∧ ρ 1 = ts 0 :=
    ⟨rev (smc r b), by
      have e : rev (smc r b) = sub (smc r b) ((1 : I) : ℝ) ((0 : I) : ℝ) := by
        rw [Icc.coe_one, Icc.coe_zero]; rfl
      rw [e]; exact sub_inj hbi' one_ne_zero, range_rev' _, by rw [rev_zero, h1, smc_apply],
      by rw [rev_one, h0, smc_apply]⟩
  refine ⟨cat ts ρ e1, jc_cat hs hρi e1 e2 fun s t h => ?_, by rw [range_cat, hρr]⟩
  have h3 : ‖ts s‖ ≤ r := by
    obtain ⟨t', ht'⟩ := hρr.subset (mem_range_self t)
    rw [h, ← ht', smc_apply, nrm hr.le (hb1 _)]
  rcases h2 s h3 with rfl | rfl
  · exact Or.inr ⟨rfl, hρi (h.symm.trans e2.symm)⟩
  · exact Or.inl ⟨rfl, hρi (h.symm.trans e1)⟩
theorem theta_or (hbi : Function.Injective b) (hbi' : Function.Injective b')
    (h0' : b' 0 = b 0) (h1' : b' 1 = b 1)
    (hu : range b ∪ range b' = sphere 0 1)
    (hm : ∀ s t, b s = b' t → (s = 0 ∧ t = 0) ∨ (s = 1 ∧ t = 1)) (hr : 0 < r)
    (hs : Function.Injective ts) (h0 : ts 0 = r * b 0) (h1 : ts 1 = r * b 1)
    (h2 : ∀ t, ‖ts t‖ ≤ r → t = 0 ∨ t = 1) :
    0 ∈ ins (range ts ∪ range (smc r b)) ∨ 0 ∈ ins (range ts ∪ range (smc r b')) := by
  have hb1 : ∀ t, ‖b t‖ = 1 := fun t =>
    mem_sphere_zero_iff_norm.mp (hu ▸ Or.inl (mem_range_self t))
  have hb1' : ∀ t, ‖b' t‖ = 1 := fun t =>
    mem_sphere_zero_iff_norm.mp (hu ▸ Or.inr (mem_range_self t))
  have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  obtain ⟨c, hc, hcr⟩ := jc_wave hbi hb1 hr hs h0 h1 h2
  obtain ⟨c', hc', hcr'⟩ := jc_wave hbi' hb1' hr hs (h0.trans (by rw [h0'])) (h1.trans (by rw [h1'])) h2
  rw [← hcr, ← hcr']
  have hJ := hc.jp
  have hJ' := hc'.jp
  have hts : ∀ t, ts t ≠ 0 := fun t h => by
    rcases h2 t (by rw [h, norm_zero]; exact hr.le) with rfl | rfl
    · rw [h0] at h
      have := nrm hr.le (hb1 0); rw [h, norm_zero] at this; exact hr.ne this
    · rw [h1] at h
      have := nrm hr.le (hb1 1); rw [h, norm_zero] at this; exact hr.ne this
  have h0c : (0 : ℂ) ∉ range c := by
    rw [hcr]; rintro (⟨t, h⟩ | ⟨t, h⟩)
    · exact hts t h
    · have := nrm hr.le (hb1 t); rw [← smc_apply, h, norm_zero] at this; exact hr.ne this
  have h0c' : (0 : ℂ) ∉ range c' := by
    rw [hcr']; rintro (⟨t, h⟩ | ⟨t, h⟩)
    · exact hts t h
    · have := nrm hr.le (hb1' t); rw [← smc_apply, h, norm_zero] at this; exact hr.ne this
  by_contra hcon
  rw [not_or] at hcon
  have ho : (0 : ℂ) ∈ ous (range c) :=
    (show (0 : ℂ) ∈ ins (range c) ∪ ous (range c) by rw [hJ.union_eq]; exact h0c).resolve_left hcon.1
  have ho' : (0 : ℂ) ∈ ous (range c') :=
    (show (0 : ℂ) ∈ ins (range c') ∪ ous (range c') by
      rw [hJ'.union_eq]; exact h0c').resolve_left hcon.2
  have hbd : Bornology.IsBounded (cins (range c) ∪ cins (range c') ∪ closedBall (0 : ℂ) r) :=
    ((hJ.isCompact_closure_inner.union hJ'.isCompact_closure_inner).union
      (isCompact_closedBall 0 r)).isBounded
  obtain ⟨w, hw⟩ : ∃ w : ℂ, w ∉ cins (range c) ∪ cins (range c') ∪ closedBall (0 : ℂ) r := by
    by_contra h
    push Not at h
    exact NormedSpace.unbounded_univ ℝ ℂ (hbd.subset fun w _ => h w)
  rw [mem_union, mem_union, not_or, not_or] at hw
  have hwo : w ∈ ous (range c) := by
    have h := hw.1.1
    exact (show w ∈ ins (range c) ∪ ous (range c) by
      rw [hJ.union_eq]; exact fun h' => h (Or.inr h')).resolve_left fun h' => h (Or.inl h')
  have hwo' : w ∈ ous (range c') := by
    have h := hw.1.2
    exact (show w ∈ ins (range c') ∪ ous (range c') by
      rw [hJ'.union_eq]; exact fun h' => h (Or.inr h')).resolve_left fun h' => h (Or.inl h')
  have hint : range c ∩ range c' = range ts := by
    rw [hcr, hcr']
    ext z
    constructor
    · rintro ⟨h | ⟨s, rfl⟩, h' | ⟨t, ht⟩⟩
      · exact h
      · exact h
      · exact h'
      · rcases hm s t (mul_left_cancel₀ hrc ht).symm with ⟨rfl, -⟩ | ⟨rfl, -⟩
        · exact ⟨0, h0⟩
        · exact ⟨1, h1⟩
    · exact fun h => ⟨Or.inl h, Or.inl h⟩
  have hmain := PaperLib.GraphMinor.Surface.janiszewski hJ.isCompact hJ'.isCompact
    (by rw [hint]; exact isPreconnected_range ts.continuous)
    (fun h => h.elim h0c h0c') (fun h => h.elim (fun h => hw.1.1 (Or.inr h)) fun h => hw.1.2 (Or.inr h))
    (hJ.isConnected_outer.isPreconnected.subset_connectedComponentIn ho hJ.outer_subset_compl hwo)
    (hJ'.isConnected_outer.isPreconnected.subset_connectedComponentIn ho' hJ'.outer_subset_compl hwo')
  have hC : IsPreconnected (connectedComponentIn (range c ∪ range c')ᶜ (0 : ℂ)) :=
    isPreconnected_connectedComponentIn
  have hsub : connectedComponentIn (range c ∪ range c')ᶜ (0 : ℂ) ⊆ ball 0 r := by
    refine hC.subset_left_of_subset_union isOpen_ball
      (isClosed_closedBall (x := (0 : ℂ)) (ε := r)).isOpen_compl
      (Set.disjoint_left.mpr fun z hz h => h (ball_subset_closedBall hz)) (fun z hz => ?_)
      ⟨0, mem_connectedComponentIn fun h => h.elim h0c h0c', mem_ball_self hr⟩
    by_contra h
    rw [mem_union, not_or, mem_compl_iff, not_not] at h
    have h3 : ‖z‖ = r := le_antisymm (mem_closedBall_zero_iff.mp h.2)
      (not_lt.mp fun h' => h.1 (mem_ball_zero_iff.mpr h'))
    have h4 : (r : ℂ)⁻¹ * z ∈ range b ∪ range b' := by
      rw [hu, mem_sphere_zero_iff_norm, norm_mul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg hr.le, h3, inv_mul_cancel₀ hr.ne']
    refine connectedComponentIn_subset _ _ hz ?_
    rcases h4 with ⟨t, ht⟩ | ⟨t, ht⟩
    · exact Or.inl (hcr ▸ Or.inr ⟨t, by rw [smc_apply, ht, mul_inv_cancel_left₀ hrc]⟩)
    · exact Or.inr (hcr' ▸ Or.inr ⟨t, by rw [smc_apply, ht, mul_inv_cancel_left₀ hrc]⟩)
  exact hw.2 (ball_subset_closedBall (hsub hmain))
theorem theta_in (hbi : Function.Injective b) (hbi' : Function.Injective b')
    (h0' : b' 0 = b 0) (h1' : b' 1 = b 1)
    (hu : range b ∪ range b' = sphere 0 1)
    (hm : ∀ s t, b s = b' t → (s = 0 ∧ t = 0) ∨ (s = 1 ∧ t = 1)) (hr : 0 < r)
    (hs : Function.Injective ts) (h0 : ts 0 = r * b 0) (h1 : ts 1 = r * b 1)
    (h2 : ∀ t, ‖ts t‖ ≤ r → t = 0 ∨ t = 1) (hin : 0 ∈ ins (range ts ∪ range (smc r b))) :
    ball 0 r ⊆ ins (range ts ∪ range (smc r b)) ∧
      Disjoint (ball 0 r) (cins (range ts ∪ range (smc r b'))) ∧
      cins (range ts ∪ range (smc r b')) ⊆ cins (range ts ∪ range (smc r b)) ∧
      cins (range ts ∪ range (smc r b)) ⊆ cins (range ts ∪ range (smc r b')) ∪ closedBall 0 r := by
  have hb1 : ∀ t, ‖b t‖ = 1 := fun t =>
    mem_sphere_zero_iff_norm.mp (hu ▸ Or.inl (mem_range_self t))
  have hb1' : ∀ t, ‖b' t‖ = 1 := fun t =>
    mem_sphere_zero_iff_norm.mp (hu ▸ Or.inr (mem_range_self t))
  have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  obtain ⟨c, hc, hcr⟩ := jc_wave hbi hb1 hr hs h0 h1 h2
  have hJ : JP (range ts ∪ range (smc r b)) := hcr ▸ hc.jp
  have hns : ∀ t, r ≤ ‖ts t‖ := fun t => by
    by_contra h
    rw [not_le] at h
    rcases h2 t h.le with rfl | rfl
    · rw [h0, nrm hr.le (hb1 0)] at h; exact lt_irrefl _ h
    · rw [h1, nrm hr.le (hb1 1)] at h; exact lt_irrefl _ h
  have hbF : ∀ b₁ : C(I, ℂ), (∀ t, ‖b₁ t‖ = 1) →
      Disjoint (ball (0 : ℂ) r) (range ts ∪ range (smc r b₁)) := by
    intro b₁ hb₁
    refine Set.disjoint_left.mpr ?_
    rintro z hz (⟨t, rfl⟩ | ⟨t, rfl⟩)
    · exact absurd (hns t) (not_le.mpr (mem_ball_zero_iff.mp hz))
    · rw [smc_apply, mem_ball_zero_iff, nrm hr.le (hb₁ t)] at hz; exact lt_irrefl _ hz
  have hB : ball 0 r ⊆ ins (range ts ∪ range (smc r b)) :=
    hJ.subset_inner (convex_ball (0 : ℂ) r).isPreconnected (hbF b hb1) ⟨0, mem_ball_self hr, hin⟩
  have hcl : ∀ t, smc r b' t ∈ closure (ball (0 : ℂ) r) := fun t => by
    rw [closure_ball _ hr.ne', mem_closedBall_zero_iff, smc_apply, nrm hr.le (hb1' t)]
  have hcut : PaperLib.GraphMinor.Surface.IsCut (range ts ∪ range (smc r b)) ts (smc r b)
      (smc r b') := by
    refine ⟨⟨ts.continuous, hs⟩, ⟨(smc r b).continuous, fun s t h => hbi (mul_left_cancel₀ hrc h)⟩,
      ⟨(smc r b').continuous, fun s t h => hbi' (mul_left_cancel₀ hrc h)⟩, ?_, ?_, ?_, ?_, ?_, rfl,
      ?_, ?_⟩
    · rw [h0, smc_apply, h0']
    · rw [h1, smc_apply, h1']
    · rw [smc_apply, smc_apply, h0']
    · rw [smc_apply, smc_apply, h1']
    · exact fun h => zero_ne_one (hbi' (mul_left_cancel₀ hrc h))
    · intro s t h
      have h3 : ‖ts s‖ ≤ r := by rw [h, smc_apply, nrm hr.le (hb1 _)]
      rcases h2 s h3 with rfl | rfl
      · exact Or.inl ⟨rfl, (hbi (mul_left_cancel₀ hrc (h0.symm.trans h))).symm⟩
      · exact Or.inr ⟨rfl, (hbi (mul_left_cancel₀ hrc (h1.symm.trans h))).symm⟩
    · intro t ht0 ht1
      have h3 : smc r b' t ∈ ins (range ts ∪ range (smc r b)) ∪ (range ts ∪ range (smc r b)) := by
        rw [← hJ.closure_inner]; exact closure_mono hB (hcl t)
      refine h3.resolve_right ?_
      rintro (⟨s, h⟩ | ⟨s, h⟩)
      · have h4 : ‖ts s‖ ≤ r := by rw [h, smc_apply, nrm hr.le (hb1' _)]
        rcases h2 s h4 with rfl | rfl
        · exact ht0 (hbi' (mul_left_cancel₀ hrc (h.symm.trans (h0.trans (by rw [h0'])))))
        · exact ht1 (hbi' (mul_left_cancel₀ hrc (h.symm.trans (h1.trans (by rw [h1'])))))
      · rcases hm s t (mul_left_cancel₀ hrc h) with ⟨-, h⟩ | ⟨-, h⟩
        · exact ht0 h
        · exact ht1 h
  have hth := hcut.isTheta hJ
  have hsp : PaperLib.GraphMinor.Surface.side (smc r b) (smc r b') = sphere 0 r := by
    ext z
    constructor
    · rintro (⟨t, rfl⟩ | ⟨t, rfl⟩) <;> rw [mem_sphere_zero_iff_norm, smc_apply, nrm hr.le]
      · exact hb1 t
      · exact hb1' t
    · intro hz
      rw [mem_sphere_zero_iff_norm] at hz
      have h4 : (r : ℂ)⁻¹ * z ∈ range b ∪ range b' := by
        rw [hu, mem_sphere_zero_iff_norm, norm_mul, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg hr.le, hz, inv_mul_cancel₀ hr.ne']
      rcases h4 with ⟨t, ht⟩ | ⟨t, ht⟩
      · exact Or.inl ⟨t, by rw [smc_apply, ht, mul_inv_cancel_left₀ hrc]⟩
      · exact Or.inr ⟨t, by rw [smc_apply, ht, mul_inv_cancel_left₀ hrc]⟩
  rw [hsp] at hth
  have hsi : PaperLib.GraphMinor.Surface.inner (sphere (0 : ℂ) r) = ball 0 r := by
    refine ins_eq hth.parts₂ isOpen_ball (isClosed_closedBall (x := (0 : ℂ)) (ε := r)).isOpen_compl
      (Set.disjoint_left.mpr fun z hz h => h (ball_subset_closedBall hz)) ?_
      (convex_ball _ _).isPreconnected isBounded_ball ⟨0, mem_ball_self hr⟩
    ext z
    simp only [mem_compl_iff, mem_sphere_zero_iff_norm, mem_union, mem_ball_zero_iff,
      mem_closedBall_zero_iff, not_le]
    exact ⟨fun h => lt_or_gt_of_ne h, fun h => h.elim ne_of_lt ne_of_gt⟩
  have hd := hth.disjoint_inner
  have hsd := hth.inner_sdiff
  have hsub := hth.inner_subset₁
  rw [hsi] at hd hsd
  change Disjoint (ins (range ts ∪ range (smc r b'))) _ at hd
  change _ = ins (range ts ∪ range (smc r b')) ∪ _ at hsd
  change ins (range ts ∪ range (smc r b')) ⊆ _ at hsub
  refine ⟨hB, ?_, ?_, ?_⟩
  · refine Set.disjoint_left.mpr ?_
    rintro z hz (h | h)
    · exact Set.disjoint_left.mp hd h hz
    · exact Set.disjoint_left.mp (hbF b' hb1') hz h
  · rintro z (h | h | ⟨t, rfl⟩)
    · exact Or.inl (hsub h)
    · exact Or.inr (Or.inl h)
    · rw [show cins (range ts ∪ range (smc r b)) = closure (ins (range ts ∪ range (smc r b))) from
        hJ.closure_inner.symm]
      exact closure_mono hB (hcl t)
  · rintro z (h | h | ⟨t, rfl⟩)
    · by_cases hz : z ∈ range (smc r b')
      · obtain ⟨t, rfl⟩ := hz
        exact Or.inl (Or.inr (Or.inr (mem_range_self t)))
      · have : z ∈ ins (range ts ∪ range (smc r b')) ∪ ball 0 r := hsd ▸ ⟨h, hz⟩
        rcases this with h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inr (ball_subset_closedBall h)
    · exact Or.inl (Or.inr (Or.inl h))
    · right; rw [mem_closedBall_zero_iff, smc_apply, nrm hr.le (hb1 t)]
end theta
end p9
section p10
variable {G : Type} [Group G] {act : G →* (ℂ ≃ₜ ℂ)}
theorem PD.wave_aux (hG : PD act) {X : Set ℂ} (hX2 : ∀ z ∈ X, 2 < ‖z‖) {b b' ts : C(I, ℂ)} {r : ℝ}
    (hbi : Function.Injective b) (hbi' : Function.Injective b')
    (h0' : b' 0 = b 0) (h1' : b' 1 = b 1)
    (hu : range b ∪ range b' = sphere 0 1)
    (hm : ∀ s t, b s = b' t → (s = 0 ∧ t = 0) ∨ (s = 1 ∧ t = 1)) (hr : 1 < r) (hr2 : r < 3 / 2)
    (hs : Function.Injective ts) (h0 : ts 0 = r * b 0) (h1 : ts 1 = r * b 1)
    (h2 : ∀ t, ‖ts t‖ ≤ r → t = 0 ∨ t = 1) (hF : Fr act (range ts ∪ closedBall 0 r))
    (hin : 0 ∈ ins (range ts ∪ range (smc r b))) :
    ∃ b₁ c : C(I, ℂ), (b₁ = b ∨ b₁ = b') ∧ JC c ∧ range c = range ts ∪ range (smc r b₁) ∧
      Fr act (range c) ∧ ((closedBall 0 1 ⊆ ins (range c) ∧ Disjoint X (cins (range c))) ∨
        ((∀ g, Disjoint (act g '' closedBall 0 1) (cins (range c))) ∧
          (X ∩ cins (range c)).Nonempty)) := by
  have hr0 : 0 < r := by linarith
  have hb1 : ∀ t, ‖b t‖ = 1 := fun t =>
    mem_sphere_zero_iff_norm.mp (hu ▸ Or.inl (mem_range_self t))
  have hb1' : ∀ t, ‖b' t‖ = 1 := fun t =>
    mem_sphere_zero_iff_norm.mp (hu ▸ Or.inr (mem_range_self t))
  obtain ⟨hB, hd, hs1, hs2⟩ := theta_in hbi hbi' h0' h1' hu hm hr0 hs h0 h1 h2 hin
  have hFr : ∀ b₁ : C(I, ℂ), (∀ t, ‖b₁ t‖ = 1) → Fr act (range ts ∪ range (smc r b₁)) :=
    fun b₁ hb₁ => hF.mono (union_subset_union_right _ (by
      rintro _ ⟨t, rfl⟩
      rw [mem_closedBall_zero_iff, smc_apply, nrm hr0.le (hb₁ t)]))
  have h1B : closedBall (0 : ℂ) 1 ⊆ ball 0 r := closedBall_subset_ball hr
  obtain ⟨c, hc, hcr⟩ := jc_wave hbi hb1 hr0 hs h0 h1 h2
  by_cases hX : (X ∩ cins (range ts ∪ range (smc r b'))).Nonempty
  · obtain ⟨c', hc', hcr'⟩ := jc_wave hbi' hb1' hr0 hs (h0.trans (by rw [h0']))
      (h1.trans (by rw [h1'])) h2
    refine ⟨b', c', Or.inr rfl, hc', hcr', hcr' ▸ hFr b' hb1', Or.inr ⟨fun g => ?_, hcr' ▸ hX⟩⟩
    rw [hcr']
    by_cases hg : g = 1
    · rw [hg, act_one_im]; exact hd.mono_left h1B
    · have h3 := hG.fr_cins hc (hcr ▸ hFr b hb1) g hg
      rw [hcr] at h3
      exact h3.mono (image_mono fun z hz => Or.inl (hB (h1B hz))) hs1
  · refine ⟨b, c, Or.inl rfl, hc, hcr, hcr ▸ hFr b hb1, Or.inl ⟨hcr ▸ h1B.trans hB, ?_⟩⟩
    rw [hcr]
    refine Set.disjoint_left.mpr fun z hz hz' => ?_
    rcases hs2 hz' with h | h
    · exact hX ⟨z, hz, h⟩
    · have := hX2 z hz
      rw [mem_closedBall_zero_iff] at h
      linarith
theorem PD.wave (hG : PD act) {V : Set ℂ} (hVo : IsOpen V) (hV : ∀ g z, z ∈ V → act g z ∈ V)
    (hV1 : ∀ z, ‖z‖ ≤ 1 → z ∉ V) (hD : Fr act (closedBall 0 2)) {X : Set ℂ}
    (hX2 : ∀ z ∈ X, 2 < ‖z‖) {b b' : C(I, ℂ)}
    (hbi : Function.Injective b) (hbi' : Function.Injective b') (h0 : b' 0 = b 0) (h1 : b' 1 = b 1)
    (hu : range b ∪ range b' = sphere 0 1)
    (hm : ∀ s t, b s = b' t → (s = 0 ∧ t = 0) ∨ (s = 1 ∧ t = 1))
    (hJ0 : ∀ r : ℝ, 1 < r → r ≤ 2 → (r : ℂ) * b 0 ∈ V) (hJ1 : ∀ r : ℝ, 1 < r → r ≤ 2 → (r : ℂ) * b 1 ∈ V)
    (γ : C(I, ℂ)) (hγ : range γ ⊆ V) (hγ2 : ∀ t, 3 / 2 ≤ ‖γ t‖) (hγ0 : γ 0 = ((3 / 2 : ℝ) : ℂ) * b 0)
    (hγ1 : γ 1 = ((3 / 2 : ℝ) : ℂ) * b 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ (r : ℝ) (ts b₁ c : C(I, ℂ)), 1 < r ∧ r < 1 + ε ∧ r < 3 / 2 ∧ ts 0 = r * b 0 ∧
      ts 1 = r * b 1 ∧ range ts ⊆ V ∧ (b₁ = b ∨ b₁ = b') ∧ JC c ∧
      range c = range ts ∪ range (smc r b₁) ∧ Fr act (range c) ∧
      ((closedBall 0 1 ⊆ ins (range c) ∧ Disjoint X (cins (range c))) ∨
        ((∀ g, Disjoint (act g '' closedBall 0 1) (cins (range c))) ∧
          (X ∩ cins (range c)).Nonempty)) := by
  obtain ⟨r, ts, hr1, hr2, hr3, hs, hs0, hs1, hsV, hsr, hsF⟩ :=
    hG.nw1 hVo hV hV1 hD hbi hbi' h0 h1 hu hJ0 hJ1 γ hγ hγ2 hγ0 hγ1 hε
  rcases theta_or hbi hbi' h0 h1 hu hm (by linarith) hs hs0 hs1 hsr with h | h
  · obtain ⟨b₁, c, hb, h⟩ := hG.wave_aux hX2 hbi hbi' h0 h1 hu hm hr1 hr3 hs hs0 hs1 hsr hsF h
    exact ⟨r, ts, b₁, c, hr1, hr2, hr3, hs0, hs1, hsV, hb, h⟩
  · obtain ⟨b₁, c, hb, h⟩ := hG.wave_aux hX2 hbi' hbi h0.symm h1.symm (by rw [union_comm]; exact hu)
      (fun s t h => (hm t s h.symm).imp And.symm And.symm) hr1 hr3 hs (hs0.trans (by rw [h0]))
      (hs1.trans (by rw [h1])) hsr hsF h
    exact ⟨r, ts, b₁, c, hr1, hr2, hr3, hs0, hs1, hsV, hb.symm, h⟩
theorem arcs_cx {m : ℕ} (K : Fin (m + 1) → Set ℂ) (hKc : ∀ i, IsCompact (K i))
    (hKp : ∀ i, IsPreconnected (K i)) (hKs : ∀ i, K i ⊆ sphere 0 1) {b b' : C(I, ℂ)}
    (hu : range b ∪ range b' = sphere 0 1)
    (hm : ∀ s t, b s = b' t → (s = 0 ∧ t = 0) ∨ (s = 1 ∧ t = 1)) {i0 i1 : Fin (m + 1)}
    (h0 : b 0 ∈ K i0) (h1 : b 1 ∈ K i1) (hno : ∀ i, b 0 ∈ K i → b 1 ∉ K i) (r : ℝ) (ts : C(I, ℂ))
    (hs0 : ts 0 = r * b 0) (hs1 : ts 1 = r * b 1) :
    ∃ K' : Fin m → Set ℂ, (∀ i, IsCompact (K' i) ∧ IsPreconnected (K' i)) ∧
      ⋃ i, K' i = range ts ∪ (fun w => (r : ℂ) * w) '' (range b ∩ ⋃ i, K i) := by
  classical
  let L : Fin (m + 1) → Set ℂ := fun i => (fun w => (r : ℂ) * w) '' (K i ∩ range b)
  have hbc : IsClosed (range b) := (isCompact_range b.continuous).isClosed
  have hbc' : IsClosed (range b') := (isCompact_range b'.continuous).isClosed
  have hLc : ∀ i, IsCompact (L i) := fun i => ((hKc i).inter_right hbc).image (by fun_prop)
  have hLp : ∀ i, IsPreconnected (L i) := fun i => by
    refine (split_pre (hKp i) hbc hbc' (by rw [hu]; exact hKs i) ?_).image _
      (by fun_prop : Continuous fun w => (r : ℂ) * w).continuousOn
    refine Set.Subsingleton.isPreconnected ?_
    have hz : ∀ z ∈ K i ∩ range b ∩ range b', (z = b 0 ∨ z = b 1) ∧ z ∈ K i := by
      rintro _ ⟨⟨h, ⟨s, rfl⟩⟩, ⟨t, ht⟩⟩
      rcases hm s t ht.symm with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact ⟨Or.inl rfl, h⟩
      · exact ⟨Or.inr rfl, h⟩
    intro x hx y hy
    obtain ⟨h3 | h3, h4⟩ := hz x hx <;> obtain ⟨h5 | h5, h6⟩ := hz y hy <;> rw [h3] at h4 ⊢ <;>
      rw [h5] at h6 ⊢
    · exact absurd h6 (hno i h4)
    · exact absurd h4 (hno i h6)
  have hne : i0 ≠ i1 := fun h => hno i0 h0 (h ▸ h1)
  obtain ⟨j0, hj0⟩ := Fin.exists_succAbove_eq hne
  have e0 : ts 0 ∈ L i0 := ⟨b 0, ⟨h0, mem_range_self 0⟩, hs0.symm⟩
  have e1 : ts 1 ∈ L i1 := ⟨b 1, ⟨h1, mem_range_self 1⟩, hs1.symm⟩
  have hM : IsPreconnected (range ts ∪ L i0 ∪ L i1) :=
    ((isPreconnected_range ts.continuous).union _ (mem_range_self 0) e0 (hLp i0)).union _
      (Or.inl (mem_range_self 1)) e1 (hLp i1)
  have hMc : IsCompact (range ts ∪ L i0 ∪ L i1) :=
    ((isCompact_range ts.continuous).union (hLc i0)).union (hLc i1)
  have hL : ∀ i, L i ⊆ (fun w => (r : ℂ) * w) '' (range b ∩ ⋃ i, K i) := fun i =>
    image_mono fun w hw => ⟨hw.2, mem_iUnion.mpr ⟨i, hw.1⟩⟩
  refine ⟨fun j => if j = j0 then range ts ∪ L i0 ∪ L i1 else L (i1.succAbove j), fun j => ?_, ?_⟩
  · dsimp only
    split_ifs
    · exact ⟨hMc, hM⟩
    · exact ⟨hLc _, hLp _⟩
  · refine subset_antisymm (iUnion_subset fun j => ?_) ?_
    · split_ifs
      · exact union_subset (union_subset subset_union_left ((hL i0).trans subset_union_right))
          ((hL i1).trans subset_union_right)
      · exact (hL _).trans subset_union_right
    · rintro z (hz | ⟨w, ⟨hw, hwK⟩, rfl⟩)
      · exact mem_iUnion.mpr ⟨j0, by rw [if_pos rfl]; exact Or.inl (Or.inl hz)⟩
      · obtain ⟨i, hi⟩ := mem_iUnion.mp hwK
        have hzL : (r : ℂ) * w ∈ L i := ⟨w, ⟨hi, hw⟩, rfl⟩
        by_cases hi1 : i = i1
        · exact mem_iUnion.mpr ⟨j0, by rw [if_pos rfl]; exact Or.inr (hi1 ▸ hzL)⟩
        · obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hi1
          refine mem_iUnion.mpr ⟨j, ?_⟩
          split_ifs with h
          · exact Or.inl (Or.inr (by rw [← hj0, ← h, hj]; exact hzL))
          · rw [hj]; exact hzL
end p10
section g4
theorem glueFin {ι Z Y : Type*} [Finite ι] [TopologicalSpace Z] [TopologicalSpace Y] (C : ι → Set Z)
    (hC : ∀ i, IsClosed (C i)) (hU : ∀ z, ∃ i, z ∈ C i) (f : ∀ i, C(↥(C i), Y))
    (hf : ∀ i j z (hi : z ∈ C i) (hj : z ∈ C j), f i ⟨z, hi⟩ = f j ⟨z, hj⟩) :
    ∃ F : C(Z, Y), ∀ i z (hz : z ∈ C i), F z = f i ⟨z, hz⟩ := by
  choose s hs using hU
  have key : ∀ i z (hz : z ∈ C i), f (s z) ⟨z, hs z⟩ = f i ⟨z, hz⟩ := fun i z hz => hf _ _ _ _ _
  refine ⟨⟨fun z => f (s z) ⟨z, hs z⟩, ?_⟩, key⟩
  refine LocallyFinite.continuous (f := C) (locallyFinite_of_finite _)
    (eq_univ_of_forall fun z => mem_iUnion.mpr ⟨s z, hs z⟩) hC fun i => ?_
  rw [continuousOn_iff_continuous_domRestrict]
  change Continuous fun z : ↥(C i) => f (s z.1) ⟨z.1, hs z.1⟩
  have : (fun z : ↥(C i) => f (s z.1) ⟨z.1, hs z.1⟩) = f i := by
    ext z; exact key i z.1 z.2
  rw [this]; exact (f i).continuous
abbrev X1 := ↥(Ioo (1 : ℝ) 2)
abbrev X2 := ↥(Ioo (1 / 2 : ℝ) 2)
abbrev Wr := ↥{z : ℂ | 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 2}
namespace Gl
variable {Sg S : Type} [TopologicalSpace Sg] [TopologicalSpace S] {k : ℕ} (g : Gl Sg S k)
variable [CompactSpace Sg] [T2Space Sg] [T2Space S]
def Out (x : Sg) : Prop := ∀ j z, ‖z‖ < 2 → g.a j z ≠ x
variable {g} in
omit [CompactSpace Sg] [T2Space Sg] [T2Space S] in
theorem Out.fm {x : Sg} (h : g.Out x) : x ∈ g.Fm := fun j z hz => h j z (by linarith)
omit [CompactSpace Sg] [T2Space Sg] [T2Space S] in
theorem q_off {x y : ↥g.Fm} (h : g.q x = g.q y) (hx : ∀ j u, ‖u‖ = 1 → g.a j u ≠ x.1) : x = y := by
  rcases (g.q_eq _ _).mp h with e | ⟨i, u, hu, e | e⟩
  · exact e
  · exact absurd e.1.symm (hx _ u hu)
  · exact absurd e.1.symm (hx _ u hu)
omit [CompactSpace Sg] [T2Space S] in
theorem glueSg {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f0 : C(X × ↥{x | g.Out x}, Y)) (fc : Fin k × Bool → C(X × ↥(closedBall (0 : ℂ) 2), Y))
    (hag : ∀ x j z (h2 : ‖z‖ = 2) (ho : g.Out (g.a j z)),
      fc j (x, ⟨z, mem_closedBall_zero_iff.mpr h2.le⟩) = f0 (x, ⟨g.a j z, ho⟩)) :
    ∃ F : C(X × Sg, Y), (∀ x y (hy : g.Out y), F (x, y) = f0 (x, ⟨y, hy⟩)) ∧
      ∀ x j z (hz : z ∈ closedBall (0 : ℂ) 2), F (x, g.a j z) = fc j (x, ⟨z, hz⟩) := by
  let C : Option (Fin k × Bool) → Set (X × Sg) := fun o => o.elim {p | g.Out p.2}
    fun j => {p | ∃ z, ‖z‖ ≤ 2 ∧ p.2 = g.a j z}
  have hOc : IsClosed {x | g.Out x} := by
    have : {x | g.Out x} = ⋂ j, (g.a j '' ball 0 2)ᶜ := by
      ext x
      simp only [Out, mem_ofPred_eq, mem_iInter, mem_compl_iff, mem_image, mem_ball_zero_iff, not_exists,
        not_and]
    rw [this]
    exact isClosed_iInter fun j => (g.a_open j _ isOpen_ball le_rfl).isClosed_compl
  have hRc : ∀ j, IsClosed {x : Sg | ∃ z, ‖z‖ ≤ 2 ∧ x = g.a j z} := fun j => by
    have : {x : Sg | ∃ z, ‖z‖ ≤ 2 ∧ x = g.a j z} = g.a j '' closedBall 0 2 := by
      ext x
      simp only [mem_ofPred_eq, mem_image, mem_closedBall_zero_iff]
      exact ⟨fun ⟨z, h, e⟩ => ⟨z, h, e.symm⟩, fun ⟨z, h, e⟩ => ⟨z, h, e.symm⟩⟩
    rw [this]
    exact ((isCompact_closedBall 0 2).image (g.a j).continuous).isClosed
  have hζ : ∀ j, ∃ ζ : C(↥(C (some j)), ℂ), ∀ y, ‖ζ y‖ ≤ 2 ∧ y.1.2 = g.a j (ζ y) := fun j =>
    g.a_lift j ⟨fun y : ↥(C (some j)) => y.1.2, by fun_prop⟩ fun y => y.2
  choose ζ hζ using hζ
  let f : ∀ o, C(↥(C o), Y) := fun o => match o with
    | none => f0.comp ⟨fun p : ↥(C none) => (p.1.1, ⟨p.1.2, p.2⟩), by fun_prop⟩
    | some j => (fc j).comp ⟨fun p : ↥(C (some j)) =>
        (p.1.1, ⟨ζ j p, mem_closedBall_zero_iff.mpr (hζ j p).1⟩), by fun_prop⟩
  have hfs : ∀ j x z (hz : ‖z‖ ≤ 2), f (some j) ⟨(x, g.a j z), ⟨z, hz, rfl⟩⟩ =
      fc j (x, ⟨z, mem_closedBall_zero_iff.mpr hz⟩) := by
    intro j x z hz
    have h := hζ j ⟨(x, g.a j z), ⟨z, hz, rfl⟩⟩
    have e := (g.a_inj j z j _ hz h.1 h.2).2
    change fc j (x, _) = _
    congr 2
    exact Subtype.ext e.symm
  obtain ⟨F, hF⟩ := glueFin C (by
      rintro (_ | j)
      · exact hOc.preimage continuous_snd
      · exact (hRc j).preimage continuous_snd) (fun p => by
      by_cases h : g.Out p.2
      · exact ⟨none, h⟩
      · simp only [Out] at h
        push Not at h
        obtain ⟨j, z, hz, e⟩ := h
        exact ⟨some j, z, hz.le, e.symm⟩) f (by
      have key : ∀ j p (h1 : p ∈ C none) (h2 : p ∈ C (some j)), f none ⟨p, h1⟩ = f (some j) ⟨p, h2⟩ := by
        rintro j ⟨x, y⟩ h1 ⟨z, hz, e⟩
        change y = g.a j z at e
        subst e
        have h3 : ‖z‖ = 2 := le_antisymm hz (not_lt.mp fun h => h1 j z h rfl)
        rw [hfs j x z hz]
        exact (hag x j z h3 h1).symm
      rintro (_ | j) (_ | j') p h1 h2
      · rfl
      · exact key _ _ _ _
      · exact (key _ _ _ _).symm
      · obtain ⟨x, y⟩ := p
        obtain ⟨z, hz, e⟩ := id h1
        change y = g.a j z at e
        subst e
        obtain ⟨z', hz', e'⟩ := id h2
        have := (g.a_inj j z j' z' hz hz' e').1
        subst this
        rfl)
  exact ⟨F, fun x y hy => hF none (x, y) hy, fun x j z hz =>
    (hF (some j) (x, g.a j z) ⟨z, mem_closedBall_zero_iff.mp hz, rfl⟩).trans
      (hfs j x z (mem_closedBall_zero_iff.mp hz))⟩
end Gl
structure KH {Sg S : Type} [TopologicalSpace Sg] [TopologicalSpace S] {k : ℕ} (g : Gl Sg S k)
    (V : Type) [TopologicalSpace V] (B : Set V) where
  K : C(S × ℝ, V)
  K_inj : ∀ s s' d d', 0 ≤ d → d ≤ 1 → 0 ≤ d' → d' ≤ 1 → K (s, d) = K (s', d') → s = s' ∧ d = d'
  K_B : ∀ s d, 0 ≤ d → d ≤ 1 → K (s, d) ∉ B
  h : Fin k × Bool → C(X1 × Dk, V)
  h_inj : ∀ j j' p p', h j p = h j' p' → j = j' ∧ p = p'
  h_K : ∀ j p s d, 0 ≤ d → d ≤ 1 → h j p = K (s, d) → ‖p.2.1‖ = 1
  h_bd : ∀ j (p : X1 × Dk) (w : ℂ) (h1 : 1 ≤ ‖w‖) (h2 : ‖w‖ ≤ 2), ‖p.2.1‖ = 1 →
    w = (p.1.1 : ℂ) * p.2.1 → h j p = K (g.q ⟨g.a j w, g.mem_Fm h1 h2⟩, 1)
  h_B : ∀ j p, h j p ∉ B
namespace KH
variable {Sg S : Type} [TopologicalSpace Sg] [TopologicalSpace S] {k : ℕ} {g : Gl Sg S k}
variable [CompactSpace Sg] [T2Space Sg] [T2Space S]
variable {V : Type} [TopologicalSpace V] {B : Set V} (H : KH g V B)
theorem ring_norm {κ n : ℝ} (h1 : 1 < κ) (h2 : κ < 2) (h3 : 1 ≤ n) {z : ℂ} (hz : ‖z‖ = n) :
    ‖(((κ + (n - 1) * (2 - κ)) / n : ℝ) : ℂ) * z‖ = κ + (n - 1) * (2 - κ) := by
  have h5 : 0 ≤ (n - 1) * (2 - κ) := mul_nonneg (by linarith) (by linarith)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg (by linarith) (by linarith)), hz,
    div_mul_cancel₀ _ (by linarith)]
include H in
theorem exists_F : ∃ F : C(X1 × Sg, V), Function.Injective F ∧
    (∀ κ x (hx : g.Out x), F (κ, x) = H.K (g.q ⟨x, hx.fm⟩, κ.1 - 1)) ∧
    (∀ κ x s d, 0 ≤ d → d ≤ 1 → F (κ, x) = H.K (s, d) → κ.1 - 1 ≤ d ∧
      ((∃ hx : g.Out x, s = g.q ⟨x, hx.fm⟩) ∨ ∃ j w, ∃ (h1 : 1 ≤ ‖w‖) (h2 : ‖w‖ ≤ 2), κ.1 ≤ ‖w‖ ∧
        ‖w‖ < 2 ∧ s = g.q ⟨g.a j w, g.mem_Fm h1 h2⟩)) ∧
    (∀ κ x j p, F (κ, x) = H.h j p → κ.1 ≤ p.1.1) ∧ ∀ p, F p ∉ B := by
  have rn : ∀ (κ : X1) (z : ℂ), 1 ≤ ‖z‖ → ‖z‖ ≤ 2 →
      ‖(((κ.1 + (‖z‖ - 1) * (2 - κ.1)) / ‖z‖ : ℝ) : ℂ) * z‖ = κ.1 + (‖z‖ - 1) * (2 - κ.1) :=
    fun κ z h1 _ => ring_norm κ.2.1 κ.2.2 h1 rfl
  have rb : ∀ (κ : X1) (n : ℝ), 1 ≤ n → n ≤ 2 → κ.1 ≤ κ.1 + (n - 1) * (2 - κ.1) ∧
      κ.1 + (n - 1) * (2 - κ.1) ≤ 2 := fun κ n h1 h2 => by
    have h3 := κ.2.1
    have h4 := κ.2.2
    constructor <;> nlinarith
  let wr : X1 × Wr → ℂ := fun p => (((p.1.1 + (‖p.2.1‖ - 1) * (2 - p.1.1)) / ‖p.2.1‖ : ℝ) : ℂ) * p.2.1
  have hwr : ∀ p, 1 ≤ ‖wr p‖ ∧ ‖wr p‖ ≤ 2 := fun p => by
    have h := rb p.1 _ p.2.2.1 p.2.2.2
    have h3 := p.1.2.1
    rw [show ‖wr p‖ = _ from rn p.1 p.2.1 p.2.2.1 p.2.2.2]
    exact ⟨by linarith, h.2⟩
  have hwrc : Continuous wr := by
    have hne : ∀ p : X1 × Wr, ‖p.2.1‖ ≠ 0 := fun p => by have := p.2.2.1; linarith
    have : Continuous fun p : X1 × Wr => (p.1.1 + (‖p.2.1‖ - 1) * (2 - p.1.1)) / ‖p.2.1‖ :=
      Continuous.div (by fun_prop) (by fun_prop) hne
    fun_prop
  let rg : Fin k × Bool → C(X1 × Wr, V) := fun j => H.K.comp
    ⟨fun p => (g.q ⟨g.a j (wr p), g.mem_Fm (hwr p).1 (hwr p).2⟩, 1 - (‖p.2.1‖ - 1) * (2 - p.1.1)),
      by fun_prop⟩
  have hfc : ∀ j, ∃ fc : C(X1 × ↥(closedBall (0 : ℂ) 2), V),
      (∀ κ z hz (h1 : ‖z‖ ≤ 1), fc (κ, ⟨z, hz⟩) = H.h j (κ, ⟨z, mem_closedBall_zero_iff.mpr h1⟩)) ∧
      ∀ κ z hz (h1 : 1 ≤ ‖z‖), fc (κ, ⟨z, hz⟩) =
        rg j (κ, ⟨z, h1, mem_closedBall_zero_iff.mp hz⟩) := by
    intro j
    let C : Bool → Set (X1 × ↥(closedBall (0 : ℂ) 2)) := fun b =>
      bif b then {p | 1 ≤ ‖p.2.1‖} else {p | ‖p.2.1‖ ≤ 1}
    let f : ∀ b, C(↥(C b), V) := fun b => match b with
      | false => (H.h j).comp ⟨fun p : ↥(C false) => (p.1.1, ⟨p.1.2.1, mem_closedBall_zero_iff.mpr p.2⟩),
          by fun_prop⟩
      | true => (rg j).comp ⟨fun p : ↥(C true) =>
          (p.1.1, ⟨p.1.2.1, p.2, mem_closedBall_zero_iff.mp p.1.2.2⟩), by fun_prop⟩
    have key : ∀ p (h1 : p ∈ C false) (h2 : p ∈ C true), f false ⟨p, h1⟩ = f true ⟨p, h2⟩ := by
      intro p h1 h2
      have h3 : ‖p.2.1‖ = 1 := le_antisymm h1 h2
      change H.h j _ = H.K (_, _)
      have h4 : wr (p.1, ⟨p.2.1, h2, mem_closedBall_zero_iff.mp p.2.2⟩) = (p.1.1 : ℂ) * p.2.1 := by
        simp only [wr, h3]; norm_num
      rw [H.h_bd j _ _ (hwr _).1 (hwr _).2 h3 h4]
      congr 2
      change 1 = 1 - (‖p.2.1‖ - 1) * (2 - p.1.1)
      rw [h3]; ring
    obtain ⟨F, hF⟩ := glueFin C (by
        rintro (_ | _)
        · exact isClosed_le (by fun_prop) continuous_const
        · exact isClosed_le continuous_const (by fun_prop))
      (fun p => (le_total ‖p.2.1‖ 1).elim (fun h => ⟨false, h⟩) fun h => ⟨true, h⟩) f (by
        rintro (_ | _) (_ | _) p h1 h2
        · rfl
        · exact key _ _ _
        · exact (key _ _ _).symm
        · rfl)
    exact ⟨F, fun κ z hz h1 => hF false (κ, ⟨z, hz⟩) h1, fun κ z hz h1 => hF true (κ, ⟨z, hz⟩) h1⟩
  choose fc hfc1 hfc2 using hfc
  obtain ⟨F, hFa, hFb⟩ := g.glueSg (X := X1)
    (H.K.comp ⟨fun p => (g.q ⟨p.2.1, Gl.Out.fm p.2.2⟩, p.1.1 - 1), by fun_prop⟩) fc (by
      intro κ j z h2 ho
      rw [hfc2 j κ z _ (by linarith)]
      change H.K (_, _) = H.K (_, _)
      have h4 : wr (κ, ⟨z, by linarith, h2.le⟩) = z := by
        simp only [wr, h2]
        have : (κ.1 + (2 - 1) * (2 - κ.1)) / 2 = 1 := by ring
        rw [this]; simp
      congr 2
      · congr 1
        exact Subtype.ext (congrArg (g.a j) h4)
      · change 1 - (‖z‖ - 1) * (2 - κ.1) = κ.1 - 1
        rw [h2]; ring)
  have hA : ∀ κ x (hx : g.Out x), F (κ, x) = H.K (g.q ⟨x, hx.fm⟩, κ.1 - 1) := fun κ x hx => hFa κ x hx
  have hBr : ∀ (κ : X1) j z (h1 : 1 ≤ ‖z‖) (h2 : ‖z‖ ≤ 2), F (κ, g.a j z) =
      H.K (g.q ⟨g.a j (wr (κ, ⟨z, h1, h2⟩)), g.mem_Fm (hwr _).1 (hwr _).2⟩,
        1 - (‖z‖ - 1) * (2 - κ.1)) := fun κ j z h1 h2 =>
    (hFb κ j z (mem_closedBall_zero_iff.mpr h2)).trans (hfc2 j κ z _ h1)
  have hC : ∀ (κ : X1) j z (h1 : ‖z‖ ≤ 1), F (κ, g.a j z) =
      H.h j (κ, ⟨z, mem_closedBall_zero_iff.mpr h1⟩) := fun κ j z h1 =>
    (hFb κ j z (mem_closedBall_zero_iff.mpr (by linarith))).trans (hfc1 j κ z _ h1)
  have hcs : ∀ x, g.Out x ∨ (∃ j z, 1 ≤ ‖z‖ ∧ ‖z‖ < 2 ∧ x = g.a j z) ∨ ∃ j z, ‖z‖ < 1 ∧ x = g.a j z := by
    intro x
    by_cases h : g.Out x
    · exact Or.inl h
    · simp only [Gl.Out] at h
      push Not at h
      obtain ⟨j, z, hz, e⟩ := h
      rcases lt_or_ge ‖z‖ 1 with h1 | h1
      · exact Or.inr (Or.inr ⟨j, z, h1, e.symm⟩)
      · exact Or.inr (Or.inl ⟨j, z, h1, hz, e.symm⟩)
  have hδ : ∀ (κ : X1) (n : ℝ), 1 ≤ n → n ≤ 2 → 0 ≤ 1 - (n - 1) * (2 - κ.1) ∧
      1 - (n - 1) * (2 - κ.1) ≤ 1 ∧ κ.1 - 1 ≤ 1 - (n - 1) * (2 - κ.1) := fun κ n h1 h2 => by
    have h3 := κ.2.1
    have h4 := κ.2.2
    refine ⟨?_, ?_, ?_⟩ <;> nlinarith
  have hwl : ∀ (κ : X1) z (h1 : 1 ≤ ‖z‖) (h2 : ‖z‖ < 2), κ.1 ≤ ‖wr (κ, ⟨z, h1, h2.le⟩)‖ ∧
      ‖wr (κ, ⟨z, h1, h2.le⟩)‖ < 2 := fun κ z h1 h2 => by
    rw [show ‖wr (κ, ⟨z, h1, h2.le⟩)‖ = _ from rn κ z h1 h2.le]
    refine ⟨(rb κ _ h1 h2.le).1, ?_⟩
    have h3 := κ.2.1
    have h4 := κ.2.2
    nlinarith
  have hF3 : ∀ κ x s d, 0 ≤ d → d ≤ 1 → F (κ, x) = H.K (s, d) → κ.1 - 1 ≤ d ∧
      ((∃ hx : g.Out x, s = g.q ⟨x, hx.fm⟩) ∨ ∃ j w, ∃ (h1 : 1 ≤ ‖w‖) (h2 : ‖w‖ ≤ 2), κ.1 ≤ ‖w‖ ∧
        ‖w‖ < 2 ∧ s = g.q ⟨g.a j w, g.mem_Fm h1 h2⟩) := by
    intro κ x s d hd0 hd1 e
    have h3 := κ.2.1
    have h4 := κ.2.2
    rcases hcs x with hx | ⟨j, z, h1, h2, rfl⟩ | ⟨j, z, h1, rfl⟩
    · rw [hA κ x hx] at e
      obtain ⟨e1, e2⟩ := H.K_inj _ _ _ _ (by linarith) (by linarith) hd0 hd1 e
      exact ⟨e2.le, Or.inl ⟨hx, e1.symm⟩⟩
    · rw [hBr κ j z h1 h2.le] at e
      have h5 := hδ κ _ h1 h2.le
      obtain ⟨e1, e2⟩ := H.K_inj _ _ _ _ h5.1 h5.2.1 hd0 hd1 e
      exact ⟨e2 ▸ h5.2.2, Or.inr ⟨j, _, (hwr _).1, (hwr _).2, (hwl κ z h1 h2).1, (hwl κ z h1 h2).2,
        e1.symm⟩⟩
    · rw [hC κ j z h1.le] at e
      have := H.h_K _ _ _ _ hd0 hd1 e
      change ‖z‖ = 1 at this
      linarith
  have hin : Function.Injective F := by
    have off1 : ∀ x (hx : g.Out x), ∀ j u, ‖u‖ = 1 → g.a j u ≠ (⟨x, hx.fm⟩ : ↥g.Fm).1 :=
      fun x hx j u hu => hx j u (by linarith)
    have hab : ∀ (κ κ' : X1) x (hx : g.Out x) j z (h1 : 1 ≤ ‖z‖) (h2 : ‖z‖ < 2),
        F (κ, x) ≠ F (κ', g.a j z) := by
      intro κ κ' x hx j z h1 h2 e
      have h3 := κ.2.1
      have h4 := κ.2.2
      rw [hA κ x hx, hBr κ' j z h1 h2.le] at e
      have h5 := hδ κ' _ h1 h2.le
      obtain ⟨e1, e2⟩ := H.K_inj _ _ _ _ (by linarith) (by linarith) h5.1 h5.2.1 e
      have := congrArg Subtype.val (g.q_off e1 (off1 x hx))
      exact hx j _ (hwl κ' z h1 h2).2 this.symm
    have hkc : ∀ (κ κ' : X1) x j z, ‖z‖ < 1 → (g.Out x ∨ ∃ j z, 1 ≤ ‖z‖ ∧ ‖z‖ < 2 ∧ x = g.a j z) →
        F (κ, x) ≠ F (κ', g.a j z) := by
      intro κ κ' x j z hz hx e
      have h3 := κ.2.1
      have h4 := κ.2.2
      rw [hC κ' j z hz.le] at e
      have : ‖z‖ = 1 := by
        rcases hx with hx | ⟨j', z', h1, h2, rfl⟩
        · rw [hA κ x hx] at e
          exact H.h_K _ _ _ _ (by linarith) (by linarith) e.symm
        · rw [hBr κ j' z' h1 h2.le] at e
          have h5 := hδ κ _ h1 h2.le
          exact H.h_K _ _ _ _ h5.1 h5.2.1 e.symm
      linarith
    rintro ⟨κ, x⟩ ⟨κ', x'⟩ e
    have h3 := κ.2.1
    have h4 := κ.2.2
    have h3' := κ'.2.1
    have h4' := κ'.2.2
    rcases hcs x with hx | ⟨j, z, h1, h2, rfl⟩ | ⟨j, z, h1, rfl⟩ <;>
      rcases hcs x' with hx' | ⟨j', z', h1', h2', rfl⟩ | ⟨j', z', h1', rfl⟩
    · rw [hA κ x hx, hA κ' x' hx'] at e
      obtain ⟨e1, e2⟩ := H.K_inj _ _ _ _ (by linarith) (by linarith) (by linarith) (by linarith) e
      have := congrArg Subtype.val (g.q_off e1 (off1 x hx))
      exact Prod.ext (Subtype.ext (by linarith)) this
    · exact absurd e (hab κ κ' x hx j' z' h1' h2')
    · exact absurd e (hkc κ κ' x j' z' h1' (Or.inl hx))
    · exact absurd e.symm (hab κ' κ x' hx' j z h1 h2)
    · rw [hBr κ j z h1 h2.le, hBr κ' j' z' h1' h2'.le] at e
      have h5 := hδ κ _ h1 h2.le
      have h5' := hδ κ' _ h1' h2'.le
      obtain ⟨e1, e2⟩ := H.K_inj _ _ _ _ h5.1 h5.2.1 h5'.1 h5'.2.1 e
      have hw := hwl κ z h1 h2
      have e3 := congrArg Subtype.val (g.q_off e1 (fun i u hu e => by
        have := (g.a_inj _ _ _ _ (by linarith) hw.2.le e).2
        rw [← this, hu] at hw
        linarith [hw.1]))
      obtain ⟨rfl, e4⟩ := g.a_inj _ _ _ _ hw.2.le (hwl κ' z' h1' h2').2.le e3
      have e5 := congrArg norm e4
      rw [show ‖wr (κ, ⟨z, h1, h2.le⟩)‖ = _ from rn κ z h1 h2.le,
        show ‖wr (κ', ⟨z', h1', h2'.le⟩)‖ = _ from rn κ' z' h1' h2'.le] at e5
      have e6 : κ.1 = κ'.1 := by linarith
      have e7 : κ = κ' := Subtype.ext e6
      subst e7
      have e8 : ‖z‖ = ‖z'‖ := by
        have : (‖z‖ - 1) * (2 - κ.1) = (‖z'‖ - 1) * (2 - κ.1) := by linarith
        have := mul_right_cancel₀ (by linarith : (2 - κ.1) ≠ 0) this
        linarith
      refine Prod.ext rfl (congrArg (g.a j) ?_)
      simp only [wr, e8] at e4
      refine mul_left_cancel₀ ?_ e4
      have h6 := rb κ _ h1' h2'.le
      exact_mod_cast (div_pos (by linarith) (by linarith) :
        0 < (κ.1 + (‖z'‖ - 1) * (2 - κ.1)) / ‖z'‖).ne'
    · exact absurd e (hkc κ κ' _ j' z' h1' (Or.inr ⟨j, z, h1, h2, rfl⟩))
    · exact absurd e.symm (hkc κ' κ x' j z h1 (Or.inl hx'))
    · exact absurd e.symm (hkc κ' κ _ j z h1 (Or.inr ⟨j', z', h1', h2', rfl⟩))
    · rw [hC κ j z h1.le, hC κ' j' z' h1'.le] at e
      obtain ⟨rfl, e2⟩ := H.h_inj _ _ _ _ e
      have e3 := congrArg Prod.fst e2
      have e4 := congrArg (fun p => (Prod.snd p).1) e2
      exact Prod.ext e3 (congrArg (g.a j) e4)
  refine ⟨F, hin, hA, hF3, ?_, ?_⟩
  · intro κ x j p e
    rcases hcs x with hx | ⟨j', z, h1, h2, rfl⟩ | ⟨j', z, h1, rfl⟩
    · have h3 := κ.2.1
      have h4 := κ.2.2
      have e' := e
      rw [hA κ x hx] at e'
      have h5 := H.h_K _ _ _ _ (by linarith) (by linarith) e'.symm
      have h6 : ‖(p.1.1 : ℂ) * p.2.1‖ = p.1.1 := nrm (by linarith [p.1.2.1]) h5
      rw [H.h_bd j p _ (by rw [h6]; exact p.1.2.1.le) (by rw [h6]; exact p.1.2.2.le) h5 rfl] at e'
      have := (H.K_inj _ _ _ _ (by linarith) (by linarith) zero_le_one le_rfl e').2
      linarith
    · have h5 := hδ κ _ h1 h2.le
      have e' := e
      rw [hBr κ j' z h1 h2.le] at e'
      have h6 := H.h_K _ _ _ _ h5.1 h5.2.1 e'.symm
      have h7 : ‖(p.1.1 : ℂ) * p.2.1‖ = p.1.1 := nrm (by linarith [p.1.2.1]) h6
      rw [H.h_bd j p _ (by rw [h7]; exact p.1.2.1.le) (by rw [h7]; exact p.1.2.2.le) h6 rfl] at e'
      have e1 := (H.K_inj _ _ _ _ h5.1 h5.2.1 zero_le_one le_rfl e').1
      have hw := hwl κ z h1 h2
      have e3 := congrArg Subtype.val (g.q_off e1 (fun i u hu e => by
        have := (g.a_inj _ _ _ _ (by linarith) hw.2.le e).2
        rw [← this, hu] at hw
        linarith [hw.1, κ.2.1]))
      have e4 := (g.a_inj _ _ _ _ hw.2.le (by rw [h7]; exact p.1.2.2.le) e3).2
      rw [e4, h7] at hw
      exact hw.1
    · rw [hC κ j' z h1.le] at e
      have := (H.h_inj _ _ _ _ e).2
      exact (congrArg (fun p => (Prod.fst p).1) this).le
  · rintro ⟨κ, x⟩
    rcases hcs x with hx | ⟨j', z, h1, h2, rfl⟩ | ⟨j', z, h1, rfl⟩
    · rw [hA κ x hx]; exact H.K_B _ _ (by linarith [κ.2.1]) (by linarith [κ.2.2])
    · rw [hBr κ j' z h1 h2.le]; have h5 := hδ κ _ h1 h2.le; exact H.K_B _ _ h5.1 h5.2.1
    · rw [hC κ j' z h1.le]; exact H.h_B _ _
end KH
end g4
section g5
namespace KH
variable {Sg S : Type} [TopologicalSpace Sg] [TopologicalSpace S] {k : ℕ} {g : Gl Sg S k}
variable [CompactSpace Sg] [T2Space Sg] [T2Space S]
variable {V : Type} [TopologicalSpace V] {B : Set V} (H : KH g V B)
include H in
theorem exists_E (φ : C(ℂ, Sg)) (hφi : InjOn φ (closedBall 0 2))
    (hφa : ∀ w, 1 / 2 ≤ ‖w‖ → ‖w‖ ≤ 2 → g.Out (φ w)) {u0 : ℝ} (h0 : 0 ≤ u0) (h1 : u0 < 1) :
    ∃ E : C(X2 × Dk, V), Function.Injective E ∧
      (∀ (p : X2 × Dk) w (h1 : 1 / 2 ≤ ‖w‖) (h2 : ‖w‖ ≤ 2), ‖p.2.1‖ = 1 → w = (p.1.1 : ℂ) * p.2.1 →
        E p = H.K (g.q ⟨φ w, (hφa w h1 h2).fm⟩, u0)) ∧
      (∀ p s d, 0 ≤ d → d ≤ 1 → E p = H.K (s, d) → d ≤ u0 → ‖p.2.1‖ = 1) ∧
      (∀ p d j w (h1 : 1 ≤ ‖w‖) (h2 : ‖w‖ < 2), 0 ≤ d → d ≤ 1 → ‖w‖ ≤ 1 + u0 →
        E p ≠ H.K (g.q ⟨g.a j w, g.mem_Fm h1 h2.le⟩, d)) ∧
      (∀ p j p', E p = H.h j p' → 1 + u0 < p'.1.1) ∧ ∀ p, E p ∉ B := by
  obtain ⟨F, hFi, hFa, hF3, hF4, hFB⟩ := H.exists_F
  set c : ℝ := (1 - u0) / 2 with hc
  have hc0 : 0 < c := by rw [hc]; linarith
  let κ : X2 → X1 := fun r => ⟨1 + u0 + c * (r.1 - 1 / 2), by
    have h3 := r.2.1
    have h4 := r.2.2
    constructor
    · nlinarith
    · rw [hc]; nlinarith⟩
  have hκc : Continuous κ := by fun_prop
  let ze : X2 × Dk → ℝ := fun p => 1 / 2 + (2 * ‖p.2.1‖ - 1) * (p.1.1 - 1 / 2)
  let de : X2 × Dk → ℝ := fun p => u0 + c * (p.1.1 - 1 / 2) * (2 - 2 * ‖p.2.1‖)
  let w : X2 × Dk → ℂ := fun p => ((ze p / ‖p.2.1‖ : ℝ) : ℂ) * p.2.1
  have hz1 : ∀ p : X2 × Dk, ‖p.2.1‖ ≤ 1 := fun p => Dk.norm_le p.2
  have hze : ∀ p : X2 × Dk, 1 / 2 ≤ ‖p.2.1‖ → 1 / 2 ≤ ze p ∧ ze p ≤ 2 := fun p hp => by
    have h3 := p.1.2.1
    have h4 := p.1.2.2
    have h5 := hz1 p
    simp only [ze]
    constructor <;> nlinarith
  have hwn : ∀ p : X2 × Dk, 1 / 2 ≤ ‖p.2.1‖ → ‖w p‖ = ze p := fun p hp => by
    simp only [w]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg
      (div_nonneg (by linarith [(hze p hp).1]) (by linarith)), div_mul_cancel₀ _ (by linarith)]
  have hde : ∀ p : X2 × Dk, 1 / 2 ≤ ‖p.2.1‖ → u0 ≤ de p ∧ de p < 1 := fun p hp => by
    have h3 := p.1.2.1
    have h4 := p.1.2.2
    have h5 := hz1 p
    have h6 : 0 ≤ (p.1.1 - 1 / 2) * (2 - 2 * ‖p.2.1‖) := mul_nonneg (by linarith) (by linarith)
    have h7 : (p.1.1 - 1 / 2) * (2 - 2 * ‖p.2.1‖) ≤ 3 / 2 := by nlinarith
    simp only [de]
    rw [mul_assoc]
    constructor
    · nlinarith
    · rw [hc]; nlinarith
  have hO : ∀ p : X2 × Dk, 1 / 2 ≤ ‖p.2.1‖ → g.Out (φ (w p)) := fun p hp =>
    hφa _ (by rw [hwn p hp]; exact (hze p hp).1) (by rw [hwn p hp]; exact (hze p hp).2)
  let C : Bool → Set (X2 × Dk) := fun b => bif b then {p | 1 / 2 ≤ ‖p.2.1‖} else {p | ‖p.2.1‖ ≤ 1 / 2}
  let f : ∀ b, C(↥(C b), V) := fun b => match b with
    | false => F.comp ⟨fun p : ↥(C false) => (κ p.1.1, φ p.1.2.1), by fun_prop⟩
    | true => H.K.comp ⟨fun p : ↥(C true) => (g.q ⟨φ (w p.1), (hO p.1 p.2).fm⟩, de p.1), by
        have hne : ∀ p : ↥(C true), ‖p.1.2.1‖ ≠ 0 := fun p => by
          have h : 1 / 2 ≤ ‖p.1.2.1‖ := p.2
          linarith
        have h2 : Continuous fun p : ↥(C true) => ze p.1 / ‖p.1.2.1‖ :=
          Continuous.div (by fun_prop) (by fun_prop) hne
        have h3 : Continuous fun p : ↥(C true) => w p.1 := by
          change Continuous fun p : ↥(C true) => ((ze p.1 / ‖p.1.2.1‖ : ℝ) : ℂ) * p.1.2.1
          exact (Complex.continuous_ofReal.comp h2).mul (by fun_prop)
        exact (g.q.continuous.comp (Continuous.subtype_mk (φ.continuous.comp h3) _)).prodMk
          (by fun_prop)⟩
  have key : ∀ p (h1 : p ∈ C false) (h2 : p ∈ C true), f false ⟨p, h1⟩ = f true ⟨p, h2⟩ := by
    intro p h1 h2
    have h3 : ‖p.2.1‖ = 1 / 2 := le_antisymm h1 h2
    have h4 : w p = p.2.1 := by
      simp only [w, ze, h3]
      norm_num
    have h5 : g.Out (φ p.2.1) := h4 ▸ hO p h2
    change F (κ p.1, φ p.2.1) = H.K (_, _)
    rw [hFa _ _ h5]
    congr 2
    · congr 1
      exact Subtype.ext (congrArg φ h4.symm)
    · change 1 + u0 + c * (p.1.1 - 1 / 2) - 1 = u0 + c * (p.1.1 - 1 / 2) * (2 - 2 * ‖p.2.1‖)
      rw [h3]; ring
  obtain ⟨E, hE⟩ := glueFin C (by
      rintro (_ | _)
      · exact isClosed_le (by fun_prop) continuous_const
      · exact isClosed_le continuous_const (by fun_prop))
    (fun p => (le_total ‖p.2.1‖ (1 / 2)).elim (fun h => ⟨false, h⟩) fun h => ⟨true, h⟩) f (by
      rintro (_ | _) (_ | _) p h1 h2
      · rfl
      · exact key _ _ _
      · exact (key _ _ _).symm
      · rfl)
  have hW : ∀ p (hp : 1 / 2 ≤ ‖p.2.1‖), E p = H.K (g.q ⟨φ (w p), (hO p hp).fm⟩, de p) :=
    fun p hp => hE true p hp
  have hI : ∀ p, ‖p.2.1‖ ≤ 1 / 2 → E p = F (κ p.1, φ p.2.1) := fun p hp => hE false p hp
  have hkr : ∀ p : X2, u0 < (κ p).1 - 1 := fun p => by
    have h3 := p.2.1
    change u0 < 1 + u0 + c * (p.1 - 1 / 2) - 1
    nlinarith
  have off1 : ∀ x (hx : g.Out x), ∀ j u, ‖u‖ = 1 → g.a j u ≠ (⟨x, hx.fm⟩ : ↥g.Fm).1 :=
    fun x hx j u hu => hx j u (by linarith)
  have hWI : ∀ p p' : X2 × Dk, 1 / 2 ≤ ‖p.2.1‖ → ‖p'.2.1‖ < 1 / 2 → E p ≠ E p' := by
    intro p p' hp hp' e
    rw [hW p hp, hI p' hp'.le] at e
    obtain ⟨-, ⟨hx, e1⟩ | ⟨j, v, a1, a2, a3, a4, e1⟩⟩ := hF3 _ _ _ _ (by linarith [(hde p hp).1])
      (hde p hp).2.le e.symm
    · have e2 := congrArg Subtype.val (g.q_off e1 (off1 _ (hO p hp)))
      have e3 := hφi (mem_closedBall_zero_iff.mpr (by rw [hwn p hp]; exact (hze p hp).2))
        (mem_closedBall_zero_iff.mpr (by linarith)) e2
      have e4 := congrArg norm e3
      rw [hwn p hp] at e4
      linarith [(hze p hp).1]
    · have e2 := congrArg Subtype.val (g.q_off e1 (off1 _ (hO p hp)))
      exact hO p hp j v a4 e2.symm
  refine ⟨E, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p p' e
    rcases lt_or_ge ‖p.2.1‖ (1 / 2) with hp | hp <;> rcases lt_or_ge ‖p'.2.1‖ (1 / 2) with hp' | hp'
    · rw [hI p hp.le, hI p' hp'.le] at e
      have e1 := hFi e
      have e2 : c * (p.1.1 - 1 / 2) = c * (p'.1.1 - 1 / 2) := by
        have : (κ p.1).1 = (κ p'.1).1 := congrArg (fun q => (Prod.fst q).1) e1
        change 1 + u0 + c * (p.1.1 - 1 / 2) = 1 + u0 + c * (p'.1.1 - 1 / 2) at this
        linarith
      have e3 := mul_left_cancel₀ hc0.ne' e2
      have e4 := hφi (mem_closedBall_zero_iff.mpr (by linarith))
        (mem_closedBall_zero_iff.mpr (by linarith)) (congrArg Prod.snd e1)
      exact Prod.ext (Subtype.ext (by linarith)) (Subtype.ext e4)
    · exact absurd e.symm (hWI _ _ hp' hp)
    · exact absurd e (hWI _ _ hp hp')
    · rw [hW p hp, hW p' hp'] at e
      obtain ⟨e1, e2⟩ := H.K_inj _ _ _ _ (by linarith [(hde p hp).1]) (hde p hp).2.le
        (by linarith [(hde p' hp').1]) (hde p' hp').2.le e
      have e3 := hφi (mem_closedBall_zero_iff.mpr (by rw [hwn p hp]; exact (hze p hp).2))
        (mem_closedBall_zero_iff.mpr (by rw [hwn p' hp']; exact (hze p' hp').2))
        (congrArg Subtype.val (g.q_off e1 (off1 _ (hO p hp))))
      have e4 := congrArg norm e3
      rw [hwn p hp, hwn p' hp'] at e4
      have e5 : (p.1.1 - 1 / 2) * (2 - 2 * ‖p.2.1‖) = (p'.1.1 - 1 / 2) * (2 - 2 * ‖p'.2.1‖) := by
        refine mul_left_cancel₀ hc0.ne' ?_
        simp only [de] at e2
        linarith
      simp only [ze] at e4
      have e6 : p.1.1 = p'.1.1 := by nlinarith
      have e7 : ‖p.2.1‖ = ‖p'.2.1‖ := by
        rw [e6] at e5
        have := mul_left_cancel₀ (by linarith [p'.1.2.1] : p'.1.1 - 1 / 2 ≠ 0) e5
        linarith
      have e8 : ze p = ze p' := by simp only [ze, e6, e7]
      refine Prod.ext (Subtype.ext e6) (Subtype.ext ?_)
      simp only [w, e8, e7] at e3
      refine mul_left_cancel₀ ?_ e3
      exact_mod_cast (div_pos (by linarith [(hze p' hp').1]) (by linarith) : 0 < ze p' / ‖p'.2.1‖).ne'
  · intro p v a1 a2 hp hv
    rw [hW p (by linarith)]
    have h3 : w p = v := by
      simp only [w, ze, hp, hv]
      congr 2; ring
    congr 2
    · congr 1; exact Subtype.ext (congrArg φ h3)
    · simp only [de, hp]; ring
  · intro p s d hd0 hd1 e hdu
    rcases lt_or_ge ‖p.2.1‖ (1 / 2) with hp | hp
    · rw [hI p hp.le] at e
      have := (hF3 _ _ _ _ hd0 hd1 e).1
      linarith [hkr p.1]
    · rw [hW p hp] at e
      have e2 := (H.K_inj _ _ _ _ (by linarith [(hde p hp).1]) (hde p hp).2.le hd0 hd1 e).2
      refine le_antisymm (hz1 p) ?_
      by_contra h
      rw [not_le] at h
      have h3 := p.1.2.1
      have : 0 < c * (p.1.1 - 1 / 2) * (2 - 2 * ‖p.2.1‖) :=
        mul_pos (mul_pos hc0 (by linarith)) (by linarith)
      simp only [de] at e2
      linarith
  · intro p d j v a1 a2 hd0 hd1 hv e
    rcases lt_or_ge ‖p.2.1‖ (1 / 2) with hp | hp
    · rw [hI p hp.le] at e
      obtain ⟨-, ⟨hx, e1⟩ | ⟨j', v', b1, b2, b3, b4, e1⟩⟩ := hF3 _ _ _ _ hd0 hd1 e
      · exact hx j v a2 (congrArg Subtype.val (g.q_off e1.symm (off1 _ hx))).symm
      · have e2 := congrArg Subtype.val (g.q_off e1.symm (fun i u hu e => by
          have := (g.a_inj _ _ _ _ (by linarith) b2 e).2
          rw [← this, hu] at b3
          linarith [(κ p.1).2.1]))
        have := (g.a_inj _ _ _ _ b2 a2.le e2).2
        rw [this] at b3
        linarith [hkr p.1]
    · rw [hW p hp] at e
      have e1 := (H.K_inj _ _ _ _ (by linarith [(hde p hp).1]) (hde p hp).2.le hd0 hd1 e).1
      exact hO p hp j v a2 (congrArg Subtype.val (g.q_off e1 (off1 _ (hO p hp)))).symm
  · intro p j p' e
    rcases lt_or_ge ‖p.2.1‖ (1 / 2) with hp | hp
    · rw [hI p hp.le] at e
      linarith [hF4 _ _ _ _ e, hkr p.1]
    · exfalso
      rw [hW p hp] at e
      have h5 := H.h_K _ _ _ _ (by linarith [(hde p hp).1]) (hde p hp).2.le e.symm
      have h6 : ‖(p'.1.1 : ℂ) * p'.2.1‖ = p'.1.1 := nrm (by linarith [p'.1.2.1]) h5
      rw [H.h_bd j p' _ (by rw [h6]; exact p'.1.2.1.le) (by rw [h6]; exact p'.1.2.2.le) h5 rfl] at e
      have := (H.K_inj _ _ _ _ (by linarith [(hde p hp).1]) (hde p hp).2.le zero_le_one le_rfl e).2
      linarith [(hde p hp).2]
  · intro p
    rcases lt_or_ge ‖p.2.1‖ (1 / 2) with hp | hp
    · rw [hI p hp.le]; exact hFB _
    · rw [hW p hp]; exact H.K_B _ _ (by linarith [(hde p hp).1]) (hde p hp).2.le
include H in
theorem disc (φ : C(ℂ, Sg)) (hφi : InjOn φ (closedBall 0 2))
    (hφa : ∀ w, 1 / 2 ≤ ‖w‖ → ‖w‖ ≤ 2 → g.Out (φ w)) :
    ∃ e : C(I × Dk, V), Function.Injective e ∧ (∀ p, (∃ s, e p = H.K (s, 0)) ↔ ‖p.2.1‖ = 1) ∧
      (∀ p, e p ∉ B) ∧ ∀ (t : I) (z : Dk) (h1 : 1 / 2 ≤ ‖z.1‖) (h2 : ‖z.1‖ ≤ 2), t.1 = 1 / 2 →
        ‖z.1‖ = 1 → e (t, z) = H.K (g.q ⟨φ z.1, (hφa _ h1 h2).fm⟩, 0) := by
  obtain ⟨E, hEi, hE1, hE3, -, -, hEB⟩ := H.exists_E φ hφi hφa le_rfl zero_lt_one
  let r : I → X2 := fun t => ⟨3 / 4 + t / 2, by
    constructor
    · linarith [t.2.1]
    · linarith [t.2.2]⟩
  have hr : Continuous r := by fun_prop
  refine ⟨E.comp ⟨fun p => (r p.1, p.2), by fun_prop⟩, ?_, ?_, fun p => hEB _, ?_⟩
  · intro p p' e
    have e1 : ((r p.1, p.2) : X2 × Dk) = (r p'.1, p'.2) := hEi e
    have e2 : 3 / 4 + (p.1 : ℝ) / 2 = 3 / 4 + (p'.1 : ℝ) / 2 := congrArg (fun q => (Prod.fst q).1) e1
    exact Prod.ext (Subtype.ext (by linarith)) (Prod.mk.inj e1).2
  · intro p
    constructor
    · rintro ⟨s, e⟩
      exact hE3 _ s 0 le_rfl zero_le_one e le_rfl
    · intro hp
      have hn : ‖((r p.1).1 : ℂ) * p.2.1‖ = (r p.1).1 := nrm (by linarith [(r p.1).2.1]) hp
      exact ⟨_, hE1 (r p.1, p.2) _ (by rw [hn]; exact (r p.1).2.1.le) (by rw [hn]; exact (r p.1).2.2.le)
        hp rfl⟩
  · intro t z h1 h2 ht hz
    refine hE1 (r t, z) z.1 h1 h2 hz ?_
    have : (r t).1 = 1 := by change 3 / 4 + (t : ℝ) / 2 = 1; rw [ht]; norm_num
    change z.1 = ((r t).1 : ℂ) * z.1
    rw [this]; simp
end KH
end g5
section g6
abbrev S1 := ↥(sphere (0 : ℂ) 1)
theorem S1.nm (u : S1) : ‖u.1‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
def circS : C(I, S1) := ⟨fun t => ⟨circ t, mem_sphere_zero_iff_norm.mpr (norm_circ t)⟩, by fun_prop⟩
theorem circ_pot {H : Type*} [Group H] {τ : C(I, S1) → H} (hτ : IsTr univ τ) (h : τ circS = 1) :
    ∃ θ : ℂ → H, ∀ η : C(I, S1), τ η = (θ (η 0).1)⁻¹ * θ (η 1).1 := by
  classical
  let e : C(ℝ, S1) := ⟨fun s => ⟨(Circle.exp (2 * Real.pi * s) : ℂ),
    mem_sphere_zero_iff_norm.mpr (Circle.norm_coe _)⟩, by fun_prop⟩
  have hev : ∀ s, (e s).1 = (Circle.exp (2 * Real.pi * s) : ℂ) := fun _ => rfl
  have he1 : ∀ s, e (1 + s) = e s := fun s => Subtype.ext (by
    rw [hev, hev, mul_add, mul_one, Circle.exp_add, Circle.exp_two_pi, one_mul])
  let θ0 : ℝ → H := fun s => τ (e.comp (sg 0 s))
  have hθ0 : ∀ ζ : C(I, ℝ), τ (e.comp ζ) = (θ0 (ζ 0))⁻¹ * θ0 (ζ 1) := fun ζ =>
    star_pot (O := univ) (hτ.comp e) (mem_univ 0) (convex_univ.starConvex (mem_univ 0)) ζ
      (subset_univ _)
  have h1 : θ0 1 = 1 := by
    have : e.comp (sg 0 1) = circS := by
      ext t
      change ((e (sg 0 1 t)).1) = circ t
      rw [hev, circ_apply, sg_apply]
      simp
    change τ _ = 1
    rw [this, h]
  have hp : ∀ s, θ0 (1 + s) = θ0 s := by
    intro s
    have a := hθ0 (sg 1 (1 + s))
    have b : e.comp (sg 1 (1 + s)) = e.comp (sg 0 s) := by
      ext t
      change (e (sg 1 (1 + s) t)).1 = (e (sg 0 s t)).1
      rw [← he1 (sg 0 s t)]
      congr 2
      simp [sg_apply]
    rw [b, sg_zero, sg_one, h1, inv_one, one_mul] at a
    exact a.symm
  have hper : Function.Periodic θ0 1 := fun s => by rw [add_comm]; exact hp s
  have key : ∀ s s', (e s).1 = (e s').1 → θ0 s = θ0 s' := by
    intro s s' hs
    rw [hev, hev] at hs
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp (Circle.ext hs)
    have h2 : s = s' + m * 1 := by
      have hpi := Real.pi_pos
      have : 2 * Real.pi * s = 2 * Real.pi * (s' + m * 1) := by rw [hm]; ring
      exact mul_left_cancel₀ (by positivity) this
    rw [h2]
    exact (hper.int_mul m) s'
  refine ⟨fun z => if hz : ∃ s, (e s).1 = z then θ0 hz.choose else 1, fun η => ?_⟩
  obtain ⟨ζ, hζ⟩ : ∃ ζ : C(I, ℝ), e.comp ζ = η := by
    obtain ⟨L, hL, hL2⟩ := PaperLib.GraphMinor.Surface.hasLogOn_univ_of_ne_zero
      (f := fun x : ℝ => (η (projIcc 0 1 zero_le_one x)).1)
      (by have := continuous_projIcc (a := (0 : ℝ)) (b := 1) (h := zero_le_one); fun_prop)
      (fun x h => by have := S1.nm (η (projIcc 0 1 zero_le_one x)); rw [h, norm_zero] at this;
                     exact zero_ne_one this)
    rw [continuousOn_univ] at hL
    refine ⟨⟨fun t => (L t.1).im / (2 * Real.pi), by fun_prop⟩, ?_⟩
    ext t
    change (e _).1 = _
    have h3 : (η t).1 = Complex.exp (L t.1) := by
      rw [← hL2 t.1 (mem_univ _)]
      change _ = (η (projIcc 0 1 zero_le_one t.1)).1
      rw [projIcc_val]
    have h4 := S1.nm (η t)
    rw [h3, Complex.norm_exp, Real.exp_eq_one_iff] at h4
    have h5 : 2 * Real.pi * ((L t.1).im / (2 * Real.pi)) = (L t.1).im := by
      have hpi := Real.pi_pos
      field_simp
    rw [h3, hev, Circle.coe_exp]
    change Complex.exp (((2 * Real.pi * ((L t.1).im / (2 * Real.pi)) : ℝ) : ℂ) * Complex.I) = _
    rw [h5]
    congr 1
    refine Complex.ext ?_ ?_ <;> simp [h4]
  have hsp : ∀ s, (if hz : ∃ s', (e s').1 = (e s).1 then θ0 hz.choose else 1) = θ0 s := fun s => by
    have hz : ∃ s', (e s').1 = (e s).1 := ⟨s, rfl⟩
    rw [dif_pos hz]
    exact key _ _ hz.choose_spec
  rw [← hζ, hθ0]
  simp only [ContinuousMap.comp_apply]
  rw [hsp, hsp]
namespace Gl
variable {Sg S : Type} [TopologicalSpace Sg] [TopologicalSpace S] {k : ℕ} (g : Gl Sg S k)
def cS (j : Fin k × Bool) : C(S1, ↥g.Fm) :=
  ⟨fun u => ⟨g.a j u.1, g.mem_Fm (S1.nm u).ge (by rw [S1.nm u]; norm_num)⟩, by fun_prop⟩
variable [CompactSpace Sg] [T2Space Sg] [T2Space S]
omit [CompactSpace Sg] [T2Space S] in
theorem fill {H : Type*} [Group H] {T : C(I, ↥g.Fm) → H} (hT : IsTr univ T)
    (h1 : ∀ j, T ((g.cS j).comp circS) = 1) :
    ∃ τ : C(I, Sg) → H, IsTr univ τ ∧ ∀ γ : C(I, ↥g.Fm), τ (g.vl.comp γ) = T γ := by
  classical
  choose θ hθ using fun j => circ_pot (hT.comp (g.cS j)) (h1 j)
  let O1 : Set Sg := {x | ∀ j z, ‖z‖ ≤ 1 / 2 → g.a j z ≠ x}
  have hO1 : IsOpen O1 := by
    have : O1 = ⋂ j, (g.a j '' closedBall 0 (1 / 2))ᶜ := by
      ext x
      simp only [O1, mem_ofPred_eq, mem_iInter, mem_compl_iff, mem_image, mem_closedBall_zero_iff,
        not_exists, not_and]
    rw [this]
    exact isOpen_iInter_of_finite fun j =>
      ((isCompact_closedBall 0 _).image (g.a j).continuous).isClosed.isOpen_compl
  let C : Option (Fin k × Bool) → Set ↥O1 := fun o => o.elim {x | x.1 ∈ g.Fm}
    fun j => {x | ∃ z, ‖z‖ ≤ 1 ∧ x.1 = g.a j z}
  have hζ : ∀ j, ∃ ζ : C(↥(C (some j)), ℂ), ∀ y, ‖ζ y‖ ≤ 2 ∧ y.1.1 = g.a j (ζ y) := fun j =>
    g.a_lift j ⟨fun y : ↥(C (some j)) => y.1.1, by fun_prop⟩ fun y => by
      obtain ⟨z, hz, e⟩ := y.2
      exact ⟨z, by linarith, e⟩
  choose ζ hζ using hζ
  have hζ0 : ∀ j y, ζ j y ≠ 0 := fun j y h => by
    have := (hζ j y).2
    rw [h] at this
    exact y.1.2 j 0 (by norm_num) this.symm
  have hnu : ∀ z : ℂ, z ≠ 0 → (‖z‖ : ℂ)⁻¹ * z ∈ sphere (0 : ℂ) 1 := fun z hz => by
    rw [mem_sphere_zero_iff_norm, norm_mul, norm_inv, Complex.norm_real, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
  let f : ∀ o, C(↥(C o), ↥g.Fm) := fun o => match o with
    | none => ⟨fun x : ↥(C none) => ⟨x.1.1, x.2⟩, by fun_prop⟩
    | some j => (g.cS j).comp ⟨fun x : ↥(C (some j)) => ⟨(‖ζ j x‖ : ℂ)⁻¹ * ζ j x, hnu _ (hζ0 j x)⟩, by
        have : ∀ x : ↥(C (some j)), (‖ζ j x‖ : ℂ) ≠ 0 := fun x => by
          exact_mod_cast norm_ne_zero_iff.mpr (hζ0 j x)
        have h2 : Continuous fun x : ↥(C (some j)) => (‖ζ j x‖ : ℂ)⁻¹ :=
          Continuous.inv₀ (by fun_prop) this
        fun_prop⟩
  have hfs : ∀ j x z (hz : ‖z‖ ≤ 1) (e : x.1 = g.a j z), f (some j) ⟨x, ⟨z, hz, e⟩⟩ =
      g.cS j ⟨(‖z‖ : ℂ)⁻¹ * z, hnu z (fun h => x.2 j 0 (by norm_num) (by rw [e, h]))⟩ := by
    intro j x z hz e
    have h := hζ j ⟨x, ⟨z, hz, e⟩⟩
    have e2 := (g.a_inj j z j _ (by linarith) h.1 (e.symm.trans h.2)).2
    refine congrArg (g.cS j) (Subtype.ext ?_)
    change (‖ζ j _‖ : ℂ)⁻¹ * ζ j _ = (‖z‖ : ℂ)⁻¹ * z
    rw [← e2]
  obtain ⟨ρ, hρ⟩ := glueFin C (by
      rintro (_ | j)
      · exact g.isClosed_Fm.preimage continuous_subtype_val
      · have : C (some j) = Subtype.val ⁻¹' (g.a j '' closedBall 0 1) := by
          ext x
          simp only [C, Option.elim, mem_ofPred_eq, mem_preimage, mem_image, mem_closedBall_zero_iff]
          exact ⟨fun ⟨z, h, e⟩ => ⟨z, h, e.symm⟩, fun ⟨z, h, e⟩ => ⟨z, h, e.symm⟩⟩
        rw [this]
        exact ((isCompact_closedBall 0 1).image (g.a j).continuous).isClosed.preimage
          continuous_subtype_val) (fun x => by
      by_cases h : x.1 ∈ g.Fm
      · exact ⟨none, h⟩
      · simp only [mem_ofPred_eq] at h
        push Not at h
        obtain ⟨j, z, hz, e⟩ := h
        exact ⟨some j, z, hz.le, e.symm⟩) f (by
      have key : ∀ j x (h1 : x ∈ C none) (h2 : x ∈ C (some j)),
          f none ⟨x, h1⟩ = f (some j) ⟨x, h2⟩ := by
        rintro j x h1 ⟨z, hz, e⟩
        have h3 : ‖z‖ = 1 := le_antisymm hz (not_lt.mp fun h => h1 j z h e.symm)
        rw [hfs j x z hz e]
        refine Subtype.ext ?_
        change x.1 = g.a j ((‖z‖ : ℂ)⁻¹ * z)
        rw [h3, e]; simp
      rintro (_ | j) (_ | j') x h1 h2
      · rfl
      · exact key _ _ _ _
      · exact (key _ _ _ _).symm
      · obtain ⟨z, hz, e⟩ := id h1
        obtain ⟨z', hz', e'⟩ := id h2
        have := (g.a_inj j z j' z' (by linarith) (by linarith) (e.symm.trans e')).1
        subst this
        rfl)
  let Θ : Sg → H := fun x => if h : ∃ j z, ‖z‖ < 1 ∧ g.a j z = x then
    θ h.choose ((‖h.choose_spec.choose‖ : ℂ)⁻¹ * h.choose_spec.choose) else 1
  have hΘ : ∀ j z, ‖z‖ < 1 → Θ (g.a j z) = θ j ((‖z‖ : ℂ)⁻¹ * z) := by
    intro j z hz
    have h : ∃ j' z', ‖z'‖ < 1 ∧ g.a j' z' = g.a j z := ⟨j, z, hz, rfl⟩
    simp only [Θ]
    rw [dif_pos h]
    obtain ⟨h3, h4⟩ := h.choose_spec.choose_spec
    obtain ⟨e1, e2⟩ := g.a_inj _ _ _ _ (by linarith) (by linarith) h4
    rw [e2, e1]
  let O : Bool → Set Sg := fun b => bif b then O1 else ⋃ j, g.a j '' ball 0 1
  let τs : Bool → C(I, Sg) → H := fun b => bif b then (fun γ => if hγ : ∀ t, γ t ∈ O1 then
    T (ρ.comp ⟨fun t => ⟨γ t, hγ t⟩, by fun_prop⟩) else 1) else fun γ => (Θ (γ 0))⁻¹ * Θ (γ 1)
  have hmix : ∀ γ : C(I, Sg), range γ ⊆ O1 ∩ ⋃ j, g.a j '' ball 0 1 → τs true γ = τs false γ := by
    intro γ hγ
    have hγ1 : ∀ t, γ t ∈ O1 := fun t => (hγ (mem_range_self t)).1
    obtain ⟨j, hj⟩ := const_index (X := I) (fun j => {t | γ t ∈ g.a j '' closedBall 0 1})
      (fun j => ((isCompact_closedBall 0 1).image (g.a j).continuous).isClosed.preimage γ.continuous)
      (fun t => by
        obtain ⟨j, z, hz, e⟩ := mem_iUnion.mp (hγ (mem_range_self t)).2
        exact ⟨j, z, ball_subset_closedBall hz, e⟩)
      (fun j j' t ⟨z, hz, e⟩ ⟨z', hz', e'⟩ => (g.a_inj j z j' z'
        (by rw [mem_closedBall_zero_iff] at hz; linarith)
        (by rw [mem_closedBall_zero_iff] at hz'; linarith) (e.trans e'.symm)).1)
    obtain ⟨ξ, hξ⟩ := g.a_lift j γ (fun t => by
      obtain ⟨z, hz, e⟩ := hj t
      exact ⟨z, by rw [mem_closedBall_zero_iff] at hz; linarith, e.symm⟩)
    have hξ1 : ∀ t, ‖ξ t‖ < 1 := fun t => by
      obtain ⟨j', z, hz, e⟩ := mem_iUnion.mp (hγ (mem_range_self t)).2
      rw [mem_ball_zero_iff] at hz
      have := (g.a_inj j' z j _ (by linarith) (hξ t).1 (e.trans (hξ t).2)).2
      rw [← this]; exact hz
    have hξ0 : ∀ t, ξ t ≠ 0 := fun t h => by
      have := (hξ t).2
      rw [h] at this
      exact hγ1 t j 0 (by norm_num) this.symm
    have hξc : ∀ t, (‖ξ t‖ : ℂ) ≠ 0 := fun t => by
      exact_mod_cast norm_ne_zero_iff.mpr (hξ0 t)
    have hinv : Continuous fun t => (‖ξ t‖ : ℂ)⁻¹ := Continuous.inv₀ (by fun_prop) hξc
    let η : C(I, S1) := ⟨fun t => ⟨(‖ξ t‖ : ℂ)⁻¹ * ξ t, hnu _ (hξ0 t)⟩, by fun_prop⟩
    have e1 : ρ.comp ⟨fun t => ⟨γ t, hγ1 t⟩, by fun_prop⟩ = (g.cS j).comp η := by
      refine ContinuousMap.ext fun t => ?_
      change ρ ⟨γ t, hγ1 t⟩ = _
      have h3 : (⟨γ t, hγ1 t⟩ : ↥O1) ∈ C (some j) := ⟨ξ t, (hξ1 t).le, (hξ t).2⟩
      rw [hρ (some j) _ h3]
      exact hfs j _ (ξ t) (hξ1 t).le (hξ t).2
    change (if hγ : ∀ t, γ t ∈ O1 then T (ρ.comp ⟨fun t => ⟨γ t, hγ t⟩, by fun_prop⟩) else 1) =
      (Θ (γ 0))⁻¹ * Θ (γ 1)
    rw [dif_pos hγ1, e1, (hξ 0).2, (hξ 1).2, hΘ j _ (hξ1 0), hΘ j _ (hξ1 1)]
    exact hθ j η
  obtain ⟨τ, hτ, hτe⟩ := vk (O := O) (τ := τs) (by
      rintro (_ | _)
      · exact isOpen_iUnion fun j => g.a_open j _ isOpen_ball (ball_subset_ball (by norm_num))
      · exact hO1) (by
      rintro (_ | _)
      · exact IsTr.pot _ _
      · exact IsTr.part ρ hT (fun _ => mem_univ _) (fun _ => 1)) (by
      rintro (_ | _) (_ | _) γ hγ
      · rfl
      · exact (hmix γ fun x hx => (hγ hx).symm).symm
      · exact hmix γ hγ
      · rfl)
  refine ⟨τ, hτ.mono fun x _ => ?_, fun γ => ?_⟩
  · by_cases h : x ∈ O1
    · exact mem_iUnion.mpr ⟨true, h⟩
    · simp only [O1, mem_ofPred_eq] at h
      push Not at h
      obtain ⟨j, z, hz, e⟩ := h
      exact mem_iUnion.mpr ⟨false, mem_iUnion.mpr ⟨j, z, mem_ball_zero_iff.mpr (by linarith), e⟩⟩
  · have h3 : ∀ t, (g.vl.comp γ) t ∈ O1 := fun t j z hz e => (γ t).2 j z (by linarith) e
    rw [hτe true _ (by rintro _ ⟨t, rfl⟩; exact h3 t)]
    change (if hγ : ∀ t, (g.vl.comp γ) t ∈ O1 then
      T (ρ.comp ⟨fun t => ⟨(g.vl.comp γ) t, hγ t⟩, by fun_prop⟩) else 1) = _
    rw [dif_pos h3]
    congr 1
    refine ContinuousMap.ext fun t => ?_
    exact hρ none ⟨(γ t).1, h3 t⟩ (γ t).2
end Gl
end g6
section g7
def iv (z : ℂ) : ℂ := ((starRingEnd ℂ) z)⁻¹
theorem iv_iv (z : ℂ) : iv (iv z) = z := by simp [iv]
theorem norm_iv (z : ℂ) : ‖iv z‖ = ‖z‖⁻¹ := by simp [iv]
theorem iv_unit {z : ℂ} (h : ‖z‖ = 1) : iv z = z := by
  rw [iv, ← Complex.inv_eq_conj h, inv_inv]
theorem iv_zero : iv 0 = 0 := by simp [iv]
theorem iv_inj {z w : ℂ} (h : iv z = iv w) : z = w := by rw [← iv_iv z, h, iv_iv]
theorem iv_ne {z : ℂ} (h : z ≠ 0) : iv z ≠ 0 := fun h' => h (by rw [← iv_iv z, h', iv_zero])
theorem iv_cont : ContinuousOn iv {0}ᶜ := by
  unfold iv
  refine ContinuousOn.inv₀ (by fun_prop) fun z hz h => hz ?_
  exact (map_eq_zero _).mp h
theorem iv_conj_cont (f : ℂ ≃ₜ ℂ) (hf : f 0 = 0) : Continuous fun w => iv (f (iv w)) := by
  rw [continuous_iff_continuousAt]
  intro w
  by_cases hw : w = 0
  · subst hw
    rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨R, hR⟩ := ((isCompact_closedBall (0 : ℂ) (1 / ε)).image
      f.symm.continuous).isBounded.subset_ball (0 : ℂ)
    have hR0 : 0 < R := by
      have : (0 : ℂ) ∈ ball (0 : ℂ) R := hR ⟨0, mem_closedBall_self (by positivity), by
        have := f.symm_apply_apply 0
        rwa [hf] at this⟩
      simpa using this
    refine ⟨1 / R, by positivity, fun {w} hw => ?_⟩
    rw [dist_zero_right] at hw
    rw [iv_zero, hf, iv_zero, dist_zero_right]
    by_cases h0 : w = 0
    · rw [h0, iv_zero, hf, iv_zero, norm_zero]; exact hε
    · have hwp : 0 < ‖w‖ := norm_pos_iff.mpr h0
      have h1 : R < ‖iv w‖ := by
        rw [norm_iv, lt_inv_comm₀ hR0 hwp, ← one_div]; exact hw
      have h2 : 1 / ε < ‖f (iv w)‖ := by
        by_contra h
        have := hR ⟨f (iv w), mem_closedBall_zero_iff.mpr (not_lt.mp h), f.symm_apply_apply _⟩
        rw [mem_ball_zero_iff] at this
        linarith
      rw [norm_iv, inv_lt_comm₀ (lt_trans (by positivity) h2) hε, ← one_div]
      exact h2
  · have h1 : ContinuousAt iv w := iv_cont.continuousAt (isOpen_compl_singleton.mem_nhds hw)
    have h2 : f (iv w) ≠ 0 := fun h => iv_ne hw (f.injective (h.trans hf.symm))
    have h3 : ContinuousAt iv (f (iv w)) := iv_cont.continuousAt (isOpen_compl_singleton.mem_nhds h2)
    exact ContinuousAt.comp (f := fun w => f (iv w)) h3 (f.continuous.continuousAt.comp h1)
theorem ivconj (f : ℂ ≃ₜ ℂ) (hf : f 0 = 0) : ∃ Θ : ℂ ≃ₜ ℂ, ∀ w, Θ w = iv (f (iv w)) :=
  ⟨⟨⟨fun w => iv (f (iv w)), fun w => iv (f.symm (iv w)), fun w => by simp [iv_iv], fun w => by
    simp [iv_iv]⟩, iv_conj_cont f hf, iv_conj_cont f.symm (by
      rw [← hf, f.symm_apply_apply, hf])⟩, fun _ => rfl⟩
def rt2 : C(ℂ, ↥(closedBall (0 : ℂ) 2)) := ⟨fun z => ⟨((2 / max 2 ‖z‖ : ℝ) : ℂ) * z, by
  have h2 : (0 : ℝ) < max 2 ‖z‖ := lt_of_lt_of_le two_pos (le_max_left _ _)
  rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    div_mul_eq_mul_div, div_le_iff₀ h2]
  nlinarith [le_max_right 2 ‖z‖]⟩, by
  have : Continuous fun z : ℂ => 2 / max 2 ‖z‖ := Continuous.div (by fun_prop) (by fun_prop)
    fun z => (lt_of_lt_of_le two_pos (le_max_left _ _)).ne'
  fun_prop⟩
theorem rt2_eq {z : ℂ} (h : ‖z‖ ≤ 2) : (rt2 z).1 = z := by
  change ((2 / max 2 ‖z‖ : ℝ) : ℂ) * z = z
  rw [max_eq_left h]; norm_num
theorem rt2_le (z : ℂ) : ‖(rt2 z).1‖ ≤ 2 := mem_closedBall_zero_iff.mp (rt2 z).2
namespace Gl
variable {Sg S : Type} [TopologicalSpace Sg] [TopologicalSpace S] {k : ℕ} (g : Gl Sg S k)
variable [CompactSpace Sg] [T2Space Sg] [T2Space S]
theorem slide_aux (φ : C(ℂ, Sg)) (hφo : ∀ O : Set ℂ, IsOpen O → O ⊆ ball 0 2 → IsOpen (φ '' O))
    (hφi : InjOn φ (closedBall 0 2)) (i : Fin k) (b : Bool)
    (hdi : ∀ l, (∀ z, ‖z‖ ≤ 2 → ∃ w, ‖w‖ < 1 / 2 ∧ φ w = g.a l z) ∨
      ∀ z w, ‖z‖ ≤ 2 → ‖w‖ ≤ 2 → φ w ≠ g.a l z)
    (hj : ∀ z, ‖z‖ ≤ 2 → ∃ w, ‖w‖ < 1 / 2 ∧ φ w = g.a (i, b) z)
    (hj' : ∀ z w, ‖z‖ ≤ 2 → ‖w‖ ≤ 2 → φ w ≠ g.a (i, !b) z)
    (Ψ : ℂ ≃ₜ ℂ) (hΨ0 : Ψ 0 = 0) (hΨ1 : ∀ u, ‖u‖ = 1 → φ (Ψ u) = g.a (i, b) u)
    (hΨ2 : ∀ w, ‖w‖ < 1 → ∃ z, ‖z‖ < 1 ∧ φ (Ψ w) = g.a (i, b) z)
    (hΨ3 : ∀ z, ‖z‖ < 1 → ∃ w, ‖w‖ < 1 ∧ φ (Ψ w) = g.a (i, b) z)
    (hΨ4 : ∀ w, ‖w‖ ≤ 1 → ‖Ψ w‖ < 1 / 2) :
    ∃ g' : Gl Sg S k,
      (∀ z (h1 : 1 ≤ ‖z‖) (h2 : ‖z‖ ≤ 2) (h3 : φ z ∈ g.Fm),
        g'.q ⟨g'.a (i, b) z, g'.mem_Fm h1 h2⟩ = g.q ⟨φ z, h3⟩) ∧
      (∀ z (h1 : 1 ≤ ‖z‖) (h2 : ‖z‖ ≤ 2) (h3 : φ (iv z) ∈ g.Fm),
        g'.q ⟨g'.a (i, !b) z, g'.mem_Fm h1 h2⟩ = g.q ⟨φ (iv z), h3⟩) ∧
      (∀ l : Fin k × Bool, l.1 ≠ i → ∀ z (h1 : 1 ≤ ‖z‖) (h2 : ‖z‖ ≤ 2),
        g'.q ⟨g'.a l z, g'.mem_Fm h1 h2⟩ = g.q ⟨g.a l z, g.mem_Fm h1 h2⟩) ∧
      ∀ u (h1 : 1 ≤ ‖u‖) (h2 : ‖u‖ ≤ 2), ‖u‖ = 1 → ∃ h : g.a (i, !b) u ∈ g'.Fm,
        g'.q ⟨g.a (i, !b) u, h⟩ = g.q ⟨g.a (i, !b) u, g.mem_Fm h1 h2⟩ := by
  classical
  set j : Fin k × Bool := (i, b) with hjd
  set j' : Fin k × Bool := (i, !b) with hj'd
  have hjj : j' ≠ j := fun h => by
    have := congrArg Prod.snd h
    simp [j, j'] at this
  have hl : ∀ l : Fin k × Bool, l.1 = i → l = j ∨ l = j' := by
    rintro ⟨i', b'⟩ h
    change i' = i at h
    subst h
    cases b <;> cases b' <;> simp [j, j']
  have hl' : ∀ l : Fin k × Bool, l.1 ≠ i → l ≠ j ∧ l ≠ j' := fun l h =>
    ⟨fun e => h (by rw [e]), fun e => h (by rw [e])⟩
  have hl2 : ∀ l : Fin k × Bool, l ≠ j → l ≠ j' → l.1 ≠ i := fun l h1 h2 h =>
    (hl l h).elim h1 h2
  have hs : ∀ w, Ψ.symm (Ψ w) = w := Ψ.symm_apply_apply
  have hs' : ∀ w, Ψ (Ψ.symm w) = w := Ψ.apply_symm_apply
  have hS0 : Ψ.symm 0 = 0 := by rw [← hΨ0, hs, hΨ0]
  have hSbig : ∀ v, 1 / 2 ≤ ‖v‖ → 1 < ‖Ψ.symm v‖ := fun v hv => by
    by_contra h
    have := hΨ4 _ (not_lt.mp h)
    rw [hs'] at this; linarith
  obtain ⟨Θ, hΘ⟩ := ivconj Ψ.symm hS0
  have hΘn : ∀ z, ‖z‖ ≤ 2 → ‖Θ z‖ < 1 := fun z hz => by
    rw [hΘ]
    by_cases h0 : z = 0
    · rw [h0, iv_zero, hS0, iv_zero, norm_zero]; exact one_pos
    · rw [norm_iv]
      refine inv_lt_one_of_one_lt₀ (hSbig _ ?_)
      rw [norm_iv, one_div]
      exact inv_anti₀ (norm_pos_iff.mpr h0) hz
  have hZW : ∀ l, (∀ z, ‖z‖ ≤ 2 → ∃ w, ‖w‖ < 1 / 2 ∧ φ w = g.a l z) → l ≠ j → ∃ Z W : C(ℂ, ℂ),
      (∀ z, ‖z‖ ≤ 2 → φ (Z z) = g.a l z) ∧ (∀ z, ‖Z z‖ < 1 / 2) ∧
      (∀ z, W z = iv (Ψ.symm (Z z))) ∧ (∀ z, 1 < ‖Ψ.symm (Z z)‖) ∧
      ∀ O : Set ℂ, IsOpen O → O ⊆ ball 0 2 → IsOpen (W '' O) := by
    intro l hin hlj
    let fφ : C(↥(closedBall (0 : ℂ) 2), Sg) := ⟨fun z => φ z.1, by fun_prop⟩
    obtain ⟨δ, hδ⟩ := lift_inj fφ (fun x y h => Subtype.ext (hφi x.2 y.2 h))
      (⟨fun z => g.a l (rt2 z).1,
        (g.a l).continuous.comp (continuous_subtype_val.comp rt2.continuous)⟩ : C(ℂ, Sg)) (fun z => by
        obtain ⟨w, hw, e⟩ := hin _ (rt2_le z)
        exact ⟨⟨w, mem_closedBall_zero_iff.mpr (by linarith)⟩, e⟩)
    let Z : C(ℂ, ℂ) := ⟨fun z => (δ z).1, by fun_prop⟩
    have hZ : ∀ z, φ (Z z) = g.a l (rt2 z).1 := hδ
    have hZn : ∀ z, ‖Z z‖ < 1 / 2 := fun z => by
      obtain ⟨w, hw, e⟩ := hin _ (rt2_le z)
      have := hφi (mem_closedBall_zero_iff.mpr (by linarith)) (δ z).2 (e.trans (hZ z).symm)
      change ‖(δ z).1‖ < _
      rw [← this]; exact hw
    have hZ1 : ∀ z, 1 < ‖Ψ.symm (Z z)‖ := fun z => by
      by_contra h
      rw [not_lt] at h
      have : ∃ y, ‖y‖ ≤ 1 ∧ φ (Z z) = g.a j y := by
        rcases lt_or_eq_of_le h with h | h
        · obtain ⟨y, hy, e⟩ := hΨ2 _ h
          rw [hs'] at e
          exact ⟨y, hy.le, e⟩
        · refine ⟨_, h.le, ?_⟩
          have := hΨ1 _ h
          rwa [hs'] at this
      obtain ⟨y, hy, e⟩ := this
      exact hlj (g.a_inj _ _ _ _ (rt2_le z) (by linarith) ((hZ z).symm.trans e)).1
    have hZ0 : ∀ z, Ψ.symm (Z z) ≠ 0 := fun z h => by
      have := hZ1 z; rw [h, norm_zero] at this; linarith
    refine ⟨Z, ⟨fun z => iv (Ψ.symm (Z z)), ?_⟩, fun z hz => ?_, hZn, fun z => rfl, hZ1, ?_⟩
    · exact iv_cont.comp_continuous (by fun_prop) fun z => hZ0 z
    · rw [hZ z, rt2_eq hz]
    · intro O hO hO2
      have h1 : Z '' O = ball 0 2 ∩ φ ⁻¹' (g.a l '' O) := by
        ext w
        constructor
        · rintro ⟨z, hz, rfl⟩
          refine ⟨mem_ball_zero_iff.mpr (by linarith [hZn z]), z, hz, ?_⟩
          rw [hZ z, rt2_eq (mem_ball_zero_iff.mp (hO2 hz)).le]
        · rintro ⟨hw, z, hz, e⟩
          refine ⟨z, hz, hφi (mem_closedBall_zero_iff.mpr (by linarith [hZn z]))
            (ball_subset_closedBall hw) ?_⟩
          rw [hZ z, rt2_eq (mem_ball_zero_iff.mp (hO2 hz)).le, e]
      have h2 : IsOpen (Ψ.symm '' (Z '' O)) := by
        rw [h1]
        exact Ψ.symm.isOpenMap _ (isOpen_ball.inter ((g.a_open l O hO hO2).preimage φ.continuous))
      have h3 : (⟨fun z => iv (Ψ.symm (Z z)), iv_cont.comp_continuous (by fun_prop) fun z => hZ0 z⟩ :
          C(ℂ, ℂ)) '' O = {0}ᶜ ∩ iv ⁻¹' (Ψ.symm '' (Z '' O)) := by
        ext w
        constructor
        · rintro ⟨z, hz, rfl⟩
          exact ⟨iv_ne (hZ0 z), Z z, mem_image_of_mem _ hz, (iv_iv _).symm⟩
        · rintro ⟨-, _, ⟨z, hz, rfl⟩, e⟩
          exact ⟨z, hz, by change iv _ = w; rw [e, iv_iv]⟩
      rw [h3]
      exact iv_cont.isOpen_inter_preimage isOpen_compl_singleton h2
  choose Z W hZ hZn hW hZ1 hWo using hZW
  let In : Fin k × Bool → Prop := fun l => ∀ z, ‖z‖ ≤ 2 → ∃ w, ‖w‖ < 1 / 2 ∧ φ w = g.a l z
  let a' : Fin k × Bool → C(ℂ, Sg) := fun l => if h : l = j then φ else if l = j' then
    (g.a j').comp Θ else if hi : In l then (g.a j').comp (W l hi h) else g.a l
  have a1 : a' j = φ := dif_pos rfl
  have a2 : a' j' = (g.a j').comp Θ := (dif_neg hjj).trans (if_pos rfl)
  have hΘ2 : ∀ z, ‖z‖ ≤ 2 → ‖Θ z‖ ≤ 2 := fun z hz => (hΘn z hz).le.trans one_le_two
  have a3 : ∀ l (h : l ≠ j) (_ : l ≠ j') (hi : In l), a' l = (g.a j').comp (W l hi h) := by
    exact fun l h h' hi => (dif_neg h).trans ((if_neg h').trans (dif_pos hi))
  have a4 : ∀ l, l ≠ j → l ≠ j' → ¬ In l → a' l = g.a l := by
    exact fun l h h' hi => (dif_neg h).trans ((if_neg h').trans (dif_neg hi))
  have hout : ∀ l, ¬ In l → ∀ z w, ‖z‖ ≤ 2 → ‖w‖ ≤ 2 → φ w ≠ g.a l z := fun l h =>
    (hdi l).resolve_left h
  have hWn : ∀ l hi h z, ‖W l hi h z‖ < 1 := fun l hi h z => by
    rw [hW, norm_iv]; exact inv_lt_one_of_one_lt₀ (hZ1 l hi h z)
  let ψ : Sg → Sg := fun x => if h : ∃ y, ‖y‖ < 1 ∧ g.a j' y = x then φ (Ψ (iv h.choose)) else x
  have p0 : ∀ y, ‖y‖ < 1 → ψ (g.a j' y) = φ (Ψ (iv y)) := by
    intro y hy
    have h : ∃ y', ‖y'‖ < 1 ∧ g.a j' y' = g.a j' y := ⟨y, hy, rfl⟩
    simp only [ψ]; rw [dif_pos h]
    rw [(g.a_inj _ _ _ _ (by linarith [h.choose_spec.1]) (by linarith) h.choose_spec.2).2]
  have p0' : ∀ x, (∀ y, ‖y‖ < 1 → g.a j' y ≠ x) → ψ x = x := by
    intro x hx
    simp only [ψ]; rw [dif_neg (by rintro ⟨y, hy, e⟩; exact hx y hy e)]
  have p1 : ∀ z, ‖z‖ ≤ 2 → ψ (φ z) = φ z := fun z hz =>
    p0' _ fun y hy e => hj' y z (by linarith) hz e.symm
  have p2 : ∀ z, ‖z‖ ≤ 2 → ψ (a' j' z) = φ (iv z) := fun z hz => by
    rw [a2]; change ψ (g.a j' (Θ z)) = _
    rw [p0 _ (hΘn z hz), hΘ, iv_iv, hs']
  have p3 : ∀ l, l ≠ j → l ≠ j' → ∀ z, ‖z‖ ≤ 2 → ψ (a' l z) = g.a l z := by
    intro l h h' z hz
    by_cases hi : In l
    · rw [a3 l h h' hi]; change ψ (g.a j' (W l hi h z)) = _
      rw [p0 _ (hWn l hi h z), hW, iv_iv, hs', hZ l hi h z hz]
    · rw [a4 l h h' hi]
      exact p0' _ fun y hy e => h' (g.a_inj _ _ _ _ (by linarith) hz e).1.symm
  let Fm' : Set Sg := {x | ∀ l z, ‖z‖ < 1 → a' l z ≠ x}
  have hI : ∀ y, ‖y‖ < 1 → g.a j' y ∈ Fm' → y ≠ 0 ∧ ‖Ψ (iv y)‖ ≤ 1 := by
    intro y hy hx
    refine ⟨fun h => hx j' 0 (by simp) ?_, ?_⟩
    · rw [a2, h]; change g.a j' (Θ 0) = _
      rw [hΘ, iv_zero, hS0, iv_zero]
    · by_contra h
      rw [not_le] at h
      refine hx j' (iv (Ψ (iv y))) (by rw [norm_iv]; exact inv_lt_one_of_one_lt₀ h) ?_
      rw [a2]; change g.a j' (Θ _) = _
      rw [hΘ, iv_iv, hs, iv_iv]
  have hφc : ∀ {v w : ℂ}, ‖v‖ ≤ 2 → ‖w‖ ≤ 2 → φ v = φ w → v = w := fun h1 h2 e =>
    hφi (mem_closedBall_zero_iff.mpr h1) (mem_closedBall_zero_iff.mpr h2) e
  have m1 : ∀ x ∈ Fm', ψ x ∈ g.Fm := by
    intro x hx l z hz e
    by_cases hx1 : ∃ y, ‖y‖ < 1 ∧ g.a j' y = x
    · obtain ⟨y, hy, rfl⟩ := hx1
      obtain ⟨hy0, hv⟩ := hI y hy hx
      rw [p0 y hy] at e
      by_cases h1 : l = j
      · subst h1
        obtain ⟨w, hw, e'⟩ := hΨ3 z hz
        have := hφc (by linarith [hΨ4 w hw.le]) (by linarith) (e'.trans e)
        have := Ψ.injective this
        rw [this, norm_iv] at hw
        have : 1 < ‖y‖⁻¹ := one_lt_inv₀ (norm_pos_iff.mpr hy0) |>.mpr hy
        linarith
      · by_cases h2 : l = j'
        · subst h2; exact hj' z _ (by linarith) (by linarith) e.symm
        · by_cases hi : In l
          · have e1 := hφc (by linarith [hZn l hi h1 z]) (by linarith)
              ((hZ l hi h1 z (by linarith)).trans e)
            refine hx l z hz ?_
            rw [a3 l h1 h2 hi]; change g.a j' (W l hi h1 z) = _
            rw [hW, e1, hs, iv_iv]
          · exact hout l hi z _ (by linarith) (by linarith) e.symm
    · push Not at hx1
      rw [p0' x hx1] at e
      by_cases h1 : l = j
      · subst h1
        obtain ⟨w, hw, e'⟩ := hj z (by linarith)
        exact hx j w (by linarith) (by rw [a1, e', e])
      · by_cases h2 : l = j'
        · subst h2; exact hx1 z hz e
        · by_cases hi : In l
          · obtain ⟨w, hw, e'⟩ := hi z (by linarith)
            exact hx j w (by linarith) (by rw [a1, e', e])
          · exact hx l z hz (by rw [a4 l h1 h2 hi, e])
  have m0 : ∀ y ∈ g.Fm, (∀ v, ‖v‖ ≤ 1 → φ v ≠ y) → y ∈ Fm' ∧ ψ y = y := by
    intro y hy hv
    have e0 : ψ y = y := p0' y fun z hz e => hy j' z hz e
    refine ⟨fun l z hz e => ?_, e0⟩
    by_cases h1 : l = j
    · subst h1; rw [a1] at e; exact hv z hz.le e
    · by_cases h2 : l = j'
      · subst h2; rw [a2] at e; exact hy j' (Θ z) (hΘn z (by linarith)) e
      · have := p3 l h1 h2 z (by linarith)
        rw [e, e0] at this
        exact hy l z hz this.symm
  let C : Bool → Set ↥Fm' := fun b => bif b then {x | ∃ y, ‖y‖ ≤ 1 ∧ g.a j' y = x.1} else
    {x | ∀ y, ‖y‖ < 1 → g.a j' y ≠ x.1}
  have hu1 : ∀ {u : ℂ}, ‖u‖ = 1 → 1 ≤ ‖u‖ ∧ ‖u‖ ≤ 2 := fun h => ⟨h.ge, by linarith⟩
  have hqc : Continuous fun x : ↥Fm' => g.q ⟨ψ x.1, m1 x.1 x.2⟩ := by
    refine LocallyFinite.continuous (f := C) (locallyFinite_of_finite _) ?_ ?_ ?_
    · refine eq_univ_of_forall fun x => mem_iUnion.mpr ?_
      by_cases h : ∃ y, ‖y‖ < 1 ∧ g.a j' y = x.1
      · obtain ⟨y, hy, e⟩ := h; exact ⟨true, y, hy.le, e⟩
      · push Not at h; exact ⟨false, h⟩
    · rintro (_ | _)
      · have : C false = Subtype.val ⁻¹' (g.a j' '' ball 0 1)ᶜ := by
          ext x
          simp only [C, cond_false, mem_ofPred_eq, mem_preimage, mem_compl_iff, mem_image,
            mem_ball_zero_iff, not_exists, not_and]
        rw [this]
        exact ((g.a_open j' _ isOpen_ball (ball_subset_ball (by norm_num))).isClosed_compl).preimage
          continuous_subtype_val
      · have : C true = Subtype.val ⁻¹' (g.a j' '' closedBall 0 1) := by
          ext x
          simp only [C, cond_true, mem_ofPred_eq, mem_preimage, mem_image, mem_closedBall_zero_iff]
        rw [this]
        exact (((isCompact_closedBall 0 1).image (g.a j').continuous).isClosed).preimage
          continuous_subtype_val
    · rintro (_ | _)
      · rw [continuousOn_iff_continuous_domRestrict]
        change Continuous fun x : ↥(C false) => g.q ⟨ψ x.1.1, m1 x.1.1 x.1.2⟩
        have : (fun x : ↥(C false) => g.q ⟨ψ x.1.1, m1 x.1.1 x.1.2⟩) = fun x =>
            g.q ⟨x.1.1, p0' x.1.1 x.2 ▸ m1 x.1.1 x.1.2⟩ := by
          ext x; exact congrArg g.q (Subtype.ext (p0' x.1.1 x.2))
        rw [this]; fun_prop
      · rw [continuousOn_iff_continuous_domRestrict]
        change Continuous fun x : ↥(C true) => g.q ⟨ψ x.1.1, m1 x.1.1 x.1.2⟩
        obtain ⟨ζ, hζ⟩ := g.a_lift j' ⟨fun x : ↥(C true) => x.1.1, by fun_prop⟩ (fun x => by
          obtain ⟨y, hy, e⟩ := x.2
          exact ⟨y, by linarith, e.symm⟩)
        have hζ1 : ∀ x, ‖ζ x‖ ≤ 1 := fun x => by
          obtain ⟨y, hy, e⟩ := x.2
          rw [← (g.a_inj j' y j' _ (by linarith) (hζ x).1 (e.trans (hζ x).2)).2]; exact hy
        have hv : ∀ x, ζ x ≠ 0 ∧ φ (Ψ (iv (ζ x))) ∈ g.Fm ∧ ∀ h, g.q ⟨ψ x.1.1, m1 x.1.1 x.1.2⟩ =
            g.q ⟨φ (Ψ (iv (ζ x))), h⟩ := by
          intro x
          have e : x.1.1 = g.a j' (ζ x) := (hζ x).2
          rcases lt_or_eq_of_le (hζ1 x) with h | h
          · have h3 := hI (ζ x) h (e ▸ x.1.2)
            have h4 : ψ x.1.1 = φ (Ψ (iv (ζ x))) := by rw [e, p0 _ h]
            exact ⟨h3.1, h4 ▸ m1 x.1.1 x.1.2, fun _ => congrArg g.q (Subtype.ext h4)⟩
          · have h4 : ψ x.1.1 = g.a j' (ζ x) := by
              rw [e]; exact p0' _ fun y hy e' => by
                have := (g.a_inj _ _ _ _ (by linarith) (by linarith) e').2
                rw [this] at hy; linarith
            have h5 : φ (Ψ (iv (ζ x))) = g.a j (ζ x) := by rw [iv_unit h, hΨ1 _ h]
            refine ⟨fun h0 => by rw [h0, norm_zero] at h; exact zero_ne_one h,
              h5 ▸ g.mem_Fm (hu1 h).1 (hu1 h).2, fun _ => ?_⟩
            refine (congrArg g.q (Subtype.ext h4 : (⟨ψ x.1.1, m1 x.1.1 x.1.2⟩ : ↥g.Fm) =
              g.pt j' (ζ x) (hu1 h))).trans ((g.q_pt i (!b) b (ζ x) (hu1 h) h).trans ?_)
            exact congrArg g.q (Subtype.ext h5.symm)
        have : (fun x : ↥(C true) => g.q ⟨ψ x.1.1, m1 x.1.1 x.1.2⟩) = fun x =>
            g.q ⟨φ (Ψ (iv (ζ x))), (hv x).2.1⟩ := by
          ext x; exact (hv x).2.2 _
        rw [this]
        have hc1 : Continuous fun x => iv (ζ x) :=
          iv_cont.comp_continuous (by fun_prop) fun x => (hv x).1
        fun_prop
  have m3 : ∀ x ∈ Fm', ∀ x' ∈ Fm', ψ x = ψ x' → x = x' ∨ ∃ u, ‖u‖ = 1 ∧
      ((x = a' j u ∧ x' = a' j' u) ∨ (x = a' j' u ∧ x' = a' j u)) := by
    have key : ∀ y x', ‖y‖ < 1 → g.a j' y ∈ Fm' → x' ∈ Fm' → (∀ y, ‖y‖ < 1 → g.a j' y ≠ x') →
        φ (Ψ (iv y)) = x' → ∃ u, ‖u‖ = 1 ∧ g.a j' y = a' j' u ∧ x' = a' j u := by
      intro y x' hy hx hx' _ e
      obtain ⟨hy0, hv⟩ := hI y hy hx
      have hv1 : ‖Ψ (iv y)‖ = 1 := le_antisymm hv (not_lt.mp fun h => hx' j _ h (by rw [a1]; exact e))
      refine ⟨_, hv1, ?_, by rw [a1]; exact e.symm⟩
      rw [a2]; change _ = g.a j' (Θ _)
      rw [hΘ, iv_unit hv1, hs, iv_iv]
    intro x hx x' hx' e
    by_cases h : ∃ y, ‖y‖ < 1 ∧ g.a j' y = x <;> by_cases h' : ∃ y, ‖y‖ < 1 ∧ g.a j' y = x'
    · obtain ⟨y, hy, rfl⟩ := h
      obtain ⟨y', hy', rfl⟩ := h'
      rw [p0 y hy, p0 y' hy'] at e
      have := hφc (by linarith [(hI y hy hx).2]) (by linarith [(hI y' hy' hx').2]) e
      exact Or.inl (congrArg (g.a j') (iv_inj (Ψ.injective this)))
    · obtain ⟨y, hy, rfl⟩ := h
      push Not at h'
      rw [p0 y hy, p0' x' h'] at e
      obtain ⟨u, hu, e1, e2⟩ := key y x' hy hx hx' h' e
      exact Or.inr ⟨u, hu, Or.inr ⟨e1, e2⟩⟩
    · obtain ⟨y, hy, rfl⟩ := h'
      push Not at h
      rw [p0 y hy, p0' x h] at e
      obtain ⟨u, hu, e1, e2⟩ := key y x hy hx' hx h e.symm
      exact Or.inr ⟨u, hu, Or.inl ⟨e2, e1⟩⟩
    · push Not at h h'
      rw [p0' x h, p0' x' h'] at e
      exact Or.inl e
  have m4 : ∀ x ∈ Fm', ∀ l, l ≠ j → l ≠ j' → ∀ u, ‖u‖ = 1 → ψ x = g.a l u → x = a' l u := by
    intro x hx l h1 h2 u hu e
    by_cases h : ∃ y, ‖y‖ < 1 ∧ g.a j' y = x
    · obtain ⟨y, hy, rfl⟩ := h
      rw [p0 y hy] at e
      have hv := (hI y hy hx).2
      by_cases hi : In l
      · have e1 := hφc (by linarith) (by linarith [hZn l hi h1 u])
          (e.trans (hZ l hi h1 u (by linarith)).symm)
        rw [a3 l h1 h2 hi]; change _ = g.a j' (W l hi h1 u)
        rw [hW, ← e1, hs, iv_iv]
      · exact absurd e (hout l hi u _ (by linarith) (by linarith))
    · push Not at h
      rw [p0' x h] at e
      by_cases hi : In l
      · obtain ⟨w, hw, e'⟩ := hi u (by linarith)
        exact absurd (by rw [a1, e', e]) (hx j w (by linarith))
      · rw [a4 l h1 h2 hi, e]
  have m5 : ∀ x ∈ Fm', ∀ u, ‖u‖ = 1 → ψ x ≠ g.a j u := by
    intro x hx u hu e
    by_cases h : ∃ y, ‖y‖ < 1 ∧ g.a j' y = x
    · obtain ⟨y, hy, rfl⟩ := h
      rw [p0 y hy, ← hΨ1 u hu] at e
      have := Ψ.injective (hφc (by linarith [(hI y hy hx).2]) (by linarith [hΨ4 u hu.le]) e)
      rw [← this, norm_iv] at hu
      linarith [inv_eq_one.mp hu]
    · push Not at h
      rw [p0' x h] at e
      obtain ⟨w, hw, e'⟩ := hj u (by linarith)
      exact hx j w (by linarith) (by rw [a1, e', e])
  have hinj : ∀ l z l' z', ‖z‖ ≤ 2 → ‖z'‖ ≤ 2 → a' l z = a' l' z' → l = l' ∧ z = z' := by
    have k1 : ∀ l z z', l ≠ j → ‖z‖ ≤ 2 → ‖z'‖ ≤ 2 → φ z ≠ a' l z' := by
      intro l z z' h1 hz hz' e
      by_cases h2 : l = j'
      · subst h2; rw [a2] at e; exact hj' _ z (hΘ2 z' hz') hz e
      · by_cases hi : In l
        · rw [a3 l h1 h2 hi] at e
          exact hj' _ z (by linarith [hWn l hi h1 z']) hz e
        · rw [a4 l h1 h2 hi] at e; exact hout l hi z' z hz' hz e
    have k2 : ∀ l z z', l ≠ j → l ≠ j' → ‖z‖ ≤ 2 → ‖z'‖ ≤ 2 → a' j' z ≠ a' l z' := by
      intro l z z' h1 h2 hz hz' e
      rw [a2] at e
      by_cases hi : In l
      · rw [a3 l h1 h2 hi] at e
        have e1 : Θ z = W l hi h1 z' := (g.a_inj _ _ _ _ (hΘ2 z hz) (by linarith [hWn l hi h1 z']) e).2
        rw [hΘ, hW] at e1
        have e2 := Ψ.symm.injective (iv_inj e1)
        have h3 := hZn l hi h1 z'
        rw [← e2, norm_iv] at h3
        by_cases h0 : z = 0
        · have := hZ1 l hi h1 z'
          rw [← e2, h0, iv_zero, hS0, norm_zero] at this; linarith
        · have := inv_anti₀ (norm_pos_iff.mpr h0) hz
          linarith
      · rw [a4 l h1 h2 hi] at e
        exact h2 (g.a_inj _ _ _ _ (hΘ2 z hz) hz' e).1.symm
    intro l z l' z' hz hz' e
    by_cases h1 : l = j <;> by_cases h1' : l' = j
    · subst h1; subst h1'
      rw [a1] at e; exact ⟨rfl, hφc hz hz' e⟩
    · subst h1; rw [a1] at e; exact absurd e (k1 l' z z' h1' hz hz')
    · subst h1'; rw [a1] at e; exact absurd e.symm (k1 l z' z h1 hz' hz)
    · by_cases h2 : l = j' <;> by_cases h2' : l' = j'
      · subst h2; subst h2'
        rw [a2] at e
        exact ⟨rfl, Θ.injective (g.a_inj _ _ _ _ (hΘ2 z hz) (hΘ2 z' hz') e).2⟩
      · subst h2; exact absurd e (k2 l' z z' h1' h2' hz hz')
      · subst h2'; exact absurd e.symm (k2 l z' z h1 h2 hz' hz)
      · have e1 := congrArg ψ e
        rw [p3 l h1 h2 z hz, p3 l' h1' h2' z' hz'] at e1
        exact g.a_inj _ _ _ _ hz hz' e1
  have hopen : ∀ l (O : Set ℂ), IsOpen O → O ⊆ ball 0 2 → IsOpen (a' l '' O) := by
    intro l O hO hO2
    by_cases h1 : l = j
    · subst h1; rw [a1]; exact hφo O hO hO2
    · by_cases h2 : l = j'
      · subst h2
        have : a' j' '' O = g.a j' '' (Θ '' O) := by rw [a2, image_image]; rfl
        rw [this]
        refine g.a_open _ _ (Θ.isOpenMap O hO) ?_
        rintro _ ⟨z, hz, rfl⟩
        rw [mem_ball_zero_iff]
        linarith [hΘn z (mem_ball_zero_iff.mp (hO2 hz)).le]
      · by_cases hi : In l
        · have : a' l '' O = g.a j' '' (W l hi h1 '' O) := by rw [a3 l h1 h2 hi, image_image]; rfl
          rw [this]
          refine g.a_open _ _ (hWo l hi h1 O hO hO2) ?_
          rintro _ ⟨z, hz, rfl⟩
          rw [mem_ball_zero_iff]
          linarith [hWn l hi h1 z]
        · rw [a4 l h1 h2 hi]; exact g.a_open l O hO hO2
  have hpF : ∀ l u, 1 ≤ ‖u‖ → ‖u‖ ≤ 2 → a' l u ∈ Fm' := by
    intro l u h1 h2 l' z hz e
    have := (hinj l' z l u (by linarith) h2 e).2
    rw [this] at hz; linarith
  let qn : C(↥Fm', S) := ⟨fun x => g.q ⟨ψ x.1, m1 x.1 x.2⟩, hqc⟩
  have hqn : ∀ x (hx : x ∈ Fm') y (hy : y ∈ g.Fm), ψ x = y → qn ⟨x, hx⟩ = g.q ⟨y, hy⟩ := by
    rintro x hx _ hy rfl; rfl
  have hsurj : Function.Surjective qn := by
    intro s
    obtain ⟨⟨y, hy⟩, rfl⟩ := g.q_surj s
    by_cases h : ∃ v, ‖v‖ ≤ 1 ∧ φ v = y
    · obtain ⟨v, hv, rfl⟩ := h
      have h1 : 1 ≤ ‖Ψ.symm v‖ := by
        by_contra h
        obtain ⟨z, hz, e⟩ := hΨ2 _ (not_le.mp h)
        rw [hs'] at e
        exact hy j z hz e.symm
      rcases h1.eq_or_lt with h1 | h1
      · have h2 : φ v = g.a j (Ψ.symm v) := by have := hΨ1 _ h1.symm; rwa [hs'] at this
        have h3 := m0 (g.a j' (Ψ.symm v)) (g.mem_Fm h1.le (by linarith))
          (fun w hw => hj' _ w (by linarith) (by linarith))
        refine ⟨⟨_, h3.1⟩, ?_⟩
        rw [hqn _ h3.1 _ (g.mem_Fm h1.le (by linarith)) h3.2]
        refine (g.q_pt i (!b) b _ (hu1 h1.symm) h1.symm).trans ?_
        exact congrArg g.q (Subtype.ext h2.symm)
      · have h0 : Ψ.symm v ≠ 0 := fun h => by rw [h, norm_zero] at h1; linarith
        have hn : ‖iv (Ψ.symm v)‖ < 1 := by rw [norm_iv]; exact inv_lt_one_of_one_lt₀ h1
        have e1 : ψ (g.a j' (iv (Ψ.symm v))) = φ v := by rw [p0 _ hn, iv_iv, hs']
        have hx : g.a j' (iv (Ψ.symm v)) ∈ Fm' := by
          intro l z hz e
          by_cases h2 : l = j
          · subst h2; rw [a1] at e; exact hj' _ z (by linarith) (by linarith) e
          · by_cases h3 : l = j'
            · subst h3; rw [a2] at e
              have e2 : Θ z = iv (Ψ.symm v) :=
                (g.a_inj _ _ _ _ (hΘ2 z (by linarith)) (by linarith) e).2
              rw [hΘ] at e2
              have e3 := Ψ.symm.injective (iv_inj e2)
              by_cases hz0 : z = 0
              · rw [hz0, iv_zero] at e3
                exact h0 (by rw [← e3, hS0])
              · have : 1 < ‖z‖⁻¹ := (one_lt_inv₀ (norm_pos_iff.mpr hz0)).mpr hz
                rw [← norm_iv, e3] at this; linarith
            · have := p3 l h2 h3 z (by linarith)
              rw [e, e1] at this
              exact hy l z hz this.symm
        exact ⟨⟨_, hx⟩, hqn _ hx _ hy e1⟩
    · push Not at h
      have h3 := m0 y hy h
      exact ⟨⟨y, h3.1⟩, hqn _ h3.1 _ hy h3.2⟩
  have hqe : ∀ x y : ↥Fm', qn x = qn y ↔ x = y ∨ ∃ i' u, ‖u‖ = 1 ∧
      ((x.1 = a' (i', false) u ∧ y.1 = a' (i', true) u) ∨
        (x.1 = a' (i', true) u ∧ y.1 = a' (i', false) u)) := by
    have hpair : ∀ u, ‖u‖ = 1 → ∀ x y : ↥Fm', x.1 = a' j u → y.1 = a' j' u → qn x = qn y := by
      intro u hu x y hx hy
      have e1 : ψ x.1 = φ u := by rw [hx, a1, p1 u (by linarith)]
      have e2 : ψ y.1 = φ u := by rw [hy, p2 u (by linarith), iv_unit hu]
      exact congrArg g.q (Subtype.ext (e1.trans e2.symm))
    have hpair' : ∀ i', i' ≠ i → ∀ b1 b2 u, ‖u‖ = 1 → ∀ x y : ↥Fm', x.1 = a' (i', b1) u →
        y.1 = a' (i', b2) u → qn x = qn y := by
      intro i' hi' b1 b2 u hu x y hx hy
      have e1 : ψ x.1 = g.a (i', b1) u := by
        rw [hx, p3 _ (hl' (i', b1) hi').1 (hl' (i', b1) hi').2 u (by linarith)]
      have e2 : ψ y.1 = g.a (i', b2) u := by
        rw [hy, p3 _ (hl' (i', b2) hi').1 (hl' (i', b2) hi').2 u (by linarith)]
      have h1 : qn x = g.q (g.pt (i', b1) u (hu1 hu)) := congrArg g.q (Subtype.ext e1)
      have h2 : qn y = g.q (g.pt (i', b2) u (hu1 hu)) := congrArg g.q (Subtype.ext e2)
      rw [h1, h2]
      exact g.q_pt i' b1 b2 u (hu1 hu) hu
    have hb1 : ∀ b1 b2 : Bool, b1 ≠ b2 → (b1 = b ∧ b2 = !b) ∨ (b1 = !b ∧ b2 = b) := by
      cases b <;> decide
    intro x y
    constructor
    · intro e
      rcases (g.q_eq _ _).mp e with e | ⟨i', u, hu, e⟩
      · rcases m3 x.1 x.2 y.1 y.2 (congrArg Subtype.val e) with h | ⟨u, hu, h⟩
        · exact Or.inl (Subtype.ext h)
        · refine Or.inr ⟨i, u, hu, ?_⟩
          have hsw : ∀ P : Bool → Bool → Prop, (P b (!b) ∨ P (!b) b) → P false true ∨ P true false := by
            cases b
            · exact fun P h => h
            · exact fun P h => h.symm
          exact hsw (fun b1 b2 => x.1 = a' (i, b1) u ∧ y.1 = a' (i, b2) u) h
      · by_cases hi' : i' = i
        · exfalso
          subst hi'
          have k : ∀ b1 b2 : Bool, b1 ≠ b2 → ψ x.1 = g.a (i', b1) u → ψ y.1 = g.a (i', b2) u →
              False := by
            intro b1 b2 hb h1 h2
            rcases hb1 b1 b2 hb with ⟨e1, -⟩ | ⟨-, e1⟩
            · exact m5 _ x.2 u hu (by rw [h1, e1])
            · exact m5 _ y.2 u hu (by rw [h2, e1])
          rcases e with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact k _ _ (by decide) h1 h2
          · exact k _ _ (by decide) h1 h2
        · refine Or.inr ⟨i', u, hu, ?_⟩
          have k : ∀ b1 (w : ↥Fm'), ψ w.1 = g.a (i', b1) u → w.1 = a' (i', b1) u := fun b1 w h =>
            m4 _ w.2 _ (hl' (i', b1) hi').1 (hl' (i', b1) hi').2 u hu h
          rcases e with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨k _ x h1, k _ y h2⟩
          · exact Or.inr ⟨k _ x h1, k _ y h2⟩
    · rintro (rfl | ⟨i', u, hu, e⟩)
      · rfl
      · by_cases hi' : i' = i
        · subst hi'
          have k : ∀ b1 b2 : Bool, b1 ≠ b2 → x.1 = a' (i', b1) u → y.1 = a' (i', b2) u →
              qn x = qn y := by
            intro b1 b2 hb h1 h2
            rcases hb1 b1 b2 hb with ⟨e1, e2⟩ | ⟨e1, e2⟩
            · exact hpair u hu x y (by rw [h1, e1]) (by rw [h2, e2])
            · exact (hpair u hu y x (by rw [h2, e2]) (by rw [h1, e1])).symm
          rcases e with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact k _ _ (by decide) h1 h2
          · exact k _ _ (by decide) h1 h2
        · rcases e with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact hpair' i' hi' _ _ u hu x y h1 h2
          · exact hpair' i' hi' _ _ u hu x y h1 h2
  let g' : Gl Sg S k := ⟨a', hinj, hopen, qn, hsurj, hqe⟩
  refine ⟨g', fun z h1 h2 h3 => ?_, fun z h1 h2 h3 => ?_, fun l h z h1 h2 => ?_, fun u h1 h2 hu => ?_⟩
  · exact hqn _ (hpF _ _ h1 h2) _ h3 (by rw [a1]; exact p1 z h2)
  · exact hqn _ (hpF _ _ h1 h2) _ h3 (p2 z h2)
  · exact hqn _ (hpF _ _ h1 h2) _ (g.mem_Fm h1 h2) (p3 l (hl' l h).1 (hl' l h).2 z h2)
  · have h3 := m0 (g.a j' u) (g.mem_Fm h1 h2) (fun w hw => hj' _ w h2 (by linarith))
    exact ⟨h3.1, hqn _ h3.1 _ (g.mem_Fm h1 h2) h3.2⟩
end Gl
end g7
section g8
theorem exists_bump2 {v : ℂ} (hv : ‖v‖ < 1 / 2) : ∃ h : ℂ ≃ₜ ℂ, h 0 = v ∧
    ∀ z, 1 / 2 ≤ ‖z‖ → h z = z := by
  obtain ⟨f, hf0, hf⟩ := exists_bump (v := 2 * v) (by rw [norm_mul]; norm_num; linarith)
  have h2 : (2 : ℂ) ≠ 0 := two_ne_zero
  refine ⟨(Homeomorph.mulLeft₀ 2 h2).trans (f.trans (Homeomorph.mulLeft₀ (2 : ℂ)⁻¹ (inv_ne_zero h2))),
    ?_, fun z hz => ?_⟩
  · simp [hf0]
  · have : f (2 * z) = 2 * z := hf _ (by rw [norm_mul]; norm_num; linarith)
    simp [this]
def ms (ε : ℝ) (z : ℂ) : ℂ := (((1 + ε * (max 1 ‖z‖ - 1)) / max 1 ‖z‖ : ℝ) : ℂ) * z
theorem ms_cont (ε : ℝ) : Continuous (ms ε) := by
  unfold ms
  have : Continuous fun z : ℂ => (1 + ε * (max 1 ‖z‖ - 1)) / max 1 ‖z‖ :=
    Continuous.div (by fun_prop) (by fun_prop)
      fun z => (lt_of_lt_of_le one_pos (le_max_left _ _)).ne'
  fun_prop
theorem ms_in (ε : ℝ) {z : ℂ} (h : ‖z‖ ≤ 1) : ms ε z = z := by simp [ms, max_eq_left h]
theorem ms_out {ε : ℝ} (hε : 0 < ε) {z : ℂ} (h : 1 ≤ ‖z‖) : ‖ms ε z‖ = 1 + ε * (‖z‖ - 1) := by
  have h1 : 0 ≤ ε * (‖z‖ - 1) := mul_nonneg hε.le (by linarith)
  rw [ms, max_eq_right h, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    div_mul_cancel₀ _ (by linarith)]
theorem ms_ms {ε : ℝ} (hε : 0 < ε) (z : ℂ) : ms ε⁻¹ (ms ε z) = z := by
  rcases le_total ‖z‖ 1 with h | h
  · rw [ms_in ε h, ms_in _ h]
  · have h2 := ms_out hε h
    have h1 : 0 ≤ ε * (‖z‖ - 1) := mul_nonneg hε.le (by linarith)
    rw [ms, h2, max_eq_right (by linarith)]
    have h3 : 1 + ε⁻¹ * (1 + ε * (‖z‖ - 1) - 1) = ‖z‖ := by field_simp; ring
    rw [h3, ms, max_eq_right h, ← mul_assoc, ← Complex.ofReal_mul]
    have : ‖z‖ / (1 + ε * (‖z‖ - 1)) * ((1 + ε * (‖z‖ - 1)) / ‖z‖) = 1 := by
      have : ‖z‖ ≠ 0 := by linarith
      field_simp
    rw [this]; simp
def msH {ε : ℝ} (hε : 0 < ε) : ℂ ≃ₜ ℂ :=
  ⟨⟨ms ε, ms ε⁻¹, ms_ms hε, fun z => by
    have := ms_ms (inv_pos.mpr hε) z
    rwa [inv_inv] at this⟩, ms_cont _, ms_cont _⟩
theorem ms_le {ε : ℝ} (hε : 0 < ε) {z : ℂ} (h1 : 1 ≤ ‖z‖) (h2 : ‖z‖ ≤ 2) :
    1 ≤ ‖ms ε z‖ ∧ ‖ms ε z‖ ≤ 1 + ε := by
  rw [ms_out hε h1]
  constructor <;> nlinarith
theorem ms_lt {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) {z : ℂ} (h2 : ‖z‖ < 2) : ‖ms ε z‖ < 2 := by
  rcases le_total ‖z‖ 1 with h | h
  · rw [ms_in ε h]; exact h2
  · rw [ms_out hε h]; nlinarith
theorem ms_le2 {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) {z : ℂ} (h2 : ‖z‖ ≤ 2) : ‖ms ε z‖ ≤ 2 := by
  rcases le_total ‖z‖ 1 with h | h
  · rw [ms_in ε h]; exact h2
  · rw [ms_out hε h]; nlinarith
namespace Gl
variable {Sg S : Type} [TopologicalSpace Sg] [TopologicalSpace S] {k : ℕ} (g : Gl Sg S k)
def shr (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) : Gl Sg S k where
  a l := (g.a l).comp ⟨ms ε, ms_cont ε⟩
  a_inj j z j' z' hz hz' e := by
    have := g.a_inj _ _ _ _ (ms_le2 hε hε1 hz) (ms_le2 hε hε1 hz') e
    exact ⟨this.1, (msH hε).injective this.2⟩
  a_open j O hO hO2 := by
    have : ((g.a j).comp ⟨ms ε, ms_cont ε⟩) '' O = g.a j '' (msH hε '' O) := by
      rw [image_image]; rfl
    rw [this]
    refine g.a_open _ _ ((msH hε).isOpenMap O hO) ?_
    rintro _ ⟨z, hz, rfl⟩
    exact mem_ball_zero_iff.mpr (ms_lt hε hε1 (mem_ball_zero_iff.mp (hO2 hz)))
  q := g.q.comp ⟨fun x => ⟨x.1, fun j z hz e => x.2 j z hz (by
    change g.a j (ms ε z) = _; rw [ms_in ε hz.le]; exact e)⟩, by fun_prop⟩
  q_surj s := by
    obtain ⟨x, rfl⟩ := g.q_surj s
    exact ⟨⟨x.1, fun j z hz e => x.2 j z hz (by
      change g.a j (ms ε z) = _ at e; rwa [ms_in ε hz.le] at e)⟩, rfl⟩
  q_eq x y := by
    refine (g.q_eq _ _).trans (or_congr ⟨fun h => Subtype.ext
      (show x.1 = y.1 from congrArg (fun w : ↥g.Fm => w.1) h), fun h => by rw [h]⟩ ?_)
    refine exists_congr fun i => exists_congr fun u => and_congr_right fun hu => ?_
    have h : ∀ l, ((g.a l).comp ⟨ms ε, ms_cont ε⟩) u = g.a l u := fun l => by
      change g.a l (ms ε u) = _; rw [ms_in ε hu.le]
    rw [h, h]
    exact Iff.rfl
theorem shr_belt {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (i : Fin k) :
    (g.shr ε hε hε1).belt i = g.belt i := by
  ext t
  refine congrArg g.q (Subtype.ext ?_)
  change g.a (i, false) (ms ε (circ t)) = _
  rw [ms_in ε (norm_circ t).le]
  rfl
variable [CompactSpace Sg] [T2Space Sg] [T2Space S]
theorem slide (φ : C(ℂ, Sg)) (hφo : ∀ O : Set ℂ, IsOpen O → O ⊆ ball 0 2 → IsOpen (φ '' O))
    (hφi : InjOn φ (closedBall 0 2))
    (hφa : ∀ w, 1 / 2 ≤ ‖w‖ → ‖w‖ ≤ 2 → ∀ l z, ‖z‖ ≤ 2 → g.a l z ≠ φ w) (i : Fin k) (b : Bool)
    (hj : ∃ w, ‖w‖ ≤ 2 ∧ φ w = g.a (i, b) 0) (hj' : ∀ w, ‖w‖ ≤ 2 → φ w ≠ g.a (i, !b) 0) :
    ∃ g' : Gl Sg S k,
      (∀ z (h1 : 1 ≤ ‖z‖) (h2 : ‖z‖ ≤ 2) (h3 : φ z ∈ g.Fm),
        g'.q ⟨g'.a (i, b) z, g'.mem_Fm h1 h2⟩ = g.q ⟨φ z, h3⟩) ∧
      (∀ z (h1 : 1 ≤ ‖z‖) (h2 : ‖z‖ ≤ 2) (h3 : φ (iv z) ∈ g.Fm),
        g'.q ⟨g'.a (i, !b) z, g'.mem_Fm h1 h2⟩ = g.q ⟨φ (iv z), h3⟩) ∧
      (∀ l : Fin k × Bool, l.1 ≠ i → ∀ z (h1 : 1 ≤ ‖z‖) (h2 : ‖z‖ ≤ 2),
        g'.q ⟨g'.a l z, g'.mem_Fm h1 h2⟩ = g.q ⟨g.a l z, g.mem_Fm h1 h2⟩) ∧
      ∀ u (h1 : 1 ≤ ‖u‖) (h2 : ‖u‖ ≤ 2), ‖u‖ = 1 → ∃ h : g.a (i, !b) u ∈ g'.Fm,
        g'.q ⟨g.a (i, !b) u, h⟩ = g.q ⟨g.a (i, !b) u, g.mem_Fm h1 h2⟩ := by
  have hdi : ∀ l, (∀ z, ‖z‖ ≤ 2 → ∃ w, ‖w‖ < 1 / 2 ∧ φ w = g.a l z) ∨
      ∀ z w, ‖z‖ ≤ 2 → ‖w‖ ≤ 2 → φ w ≠ g.a l z := by
    intro l
    have h1 : IsOpen (φ '' ball 0 (1 / 2)) := hφo _ isOpen_ball (ball_subset_ball (by norm_num))
    have h2 : IsOpen (φ '' closedBall 0 2)ᶜ :=
      ((isCompact_closedBall 0 2).image φ.continuous).isClosed.isOpen_compl
    have h3 : IsPreconnected (g.a l '' closedBall 0 2) :=
      (convex_closedBall (0 : ℂ) 2).isPreconnected.image _ (g.a l).continuous.continuousOn
    have h4 : g.a l '' closedBall 0 2 ⊆ φ '' ball 0 (1 / 2) ∪ (φ '' closedBall 0 2)ᶜ := by
      rintro _ ⟨z, hz, rfl⟩
      by_cases h : g.a l z ∈ φ '' closedBall 0 2
      · obtain ⟨w, hw, e⟩ := h
        refine Or.inl ⟨w, mem_ball_zero_iff.mpr (not_le.mp fun h => ?_), e⟩
        exact hφa w h (mem_closedBall_zero_iff.mp hw) l z (mem_closedBall_zero_iff.mp hz) e.symm
      · exact Or.inr h
    have h5 : Disjoint (φ '' ball 0 (1 / 2)) (φ '' closedBall 0 2)ᶜ :=
      Set.disjoint_left.mpr fun x ⟨w, hw, e⟩ h => h ⟨w, ball_subset_closedBall
        (ball_subset_ball (by norm_num) hw), e⟩
    by_cases h : ∃ z w, ‖z‖ ≤ 2 ∧ ‖w‖ ≤ 2 ∧ φ w = g.a l z
    · obtain ⟨z, w, hz, hw, e⟩ := h
      have hz' := mem_image_of_mem (g.a l) (mem_closedBall_zero_iff.mpr hz)
      have h6 := h3.subset_left_of_subset_union h1 h2 h5 h4 ⟨g.a l z, hz',
        (h4 hz').resolve_right fun h => h ⟨w, mem_closedBall_zero_iff.mpr hw, e⟩⟩
      left
      intro z hz
      obtain ⟨w, hw, e⟩ := h6 (mem_image_of_mem _ (mem_closedBall_zero_iff.mpr hz))
      exact ⟨w, mem_ball_zero_iff.mp hw, e⟩
    · push Not at h
      exact Or.inr h
  have hin : ∀ z, ‖z‖ ≤ 2 → ∃ w, ‖w‖ < 1 / 2 ∧ φ w = g.a (i, b) z :=
    (hdi (i, b)).resolve_right fun h => by
      obtain ⟨w, hw, e⟩ := hj
      exact h 0 w (by simp) hw e
  have hout : ∀ z w, ‖z‖ ≤ 2 → ‖w‖ ≤ 2 → φ w ≠ g.a (i, !b) z :=
    (hdi (i, !b)).resolve_left fun h => by
      obtain ⟨w, hw, e⟩ := h 0 (by simp)
      exact hj' w (by linarith) e
  let fφ : C(↥(closedBall (0 : ℂ) 2), Sg) := ⟨fun z => φ z.1, by fun_prop⟩
  obtain ⟨δ, hδ⟩ := lift_inj fφ (fun x y h => Subtype.ext (hφi x.2 y.2 h))
    (⟨fun z => g.a (i, b) (rt2 z).1, (g.a (i, b)).continuous.comp
      (continuous_subtype_val.comp rt2.continuous)⟩ : C(ℂ, Sg)) (fun z => by
      obtain ⟨w, hw, e⟩ := hin _ (rt2_le z)
      exact ⟨⟨w, mem_closedBall_zero_iff.mpr (by linarith)⟩, e⟩)
  let Z : C(ℂ, ℂ) := ⟨fun z => (δ z).1, by fun_prop⟩
  have hZ : ∀ z, ‖z‖ ≤ 2 → φ (Z z) = g.a (i, b) z := fun z hz => by
    have : φ (Z z) = g.a (i, b) (rt2 z).1 := hδ z
    rw [this, rt2_eq hz]
  have hZ2 : ∀ z, ‖Z z‖ ≤ 2 := fun z => mem_closedBall_zero_iff.mp (δ z).2
  have hφc : ∀ {v w : ℂ}, ‖v‖ ≤ 2 → ‖w‖ ≤ 2 → φ v = φ w → v = w := fun h1 h2 e =>
    hφi (mem_closedBall_zero_iff.mpr h1) (mem_closedBall_zero_iff.mpr h2) e
  have hZn : ∀ z, ‖z‖ ≤ 2 → ‖Z z‖ < 1 / 2 := fun z hz => by
    obtain ⟨w, hw, e⟩ := hin z hz
    rw [← hφc (by linarith) (hZ2 z) (e.trans (hZ z hz).symm)]; exact hw
  have hZi : ∀ z z', ‖z‖ ≤ 2 → ‖z'‖ ≤ 2 → Z z = Z z' → z = z' := fun z z' hz hz' e =>
    (g.a_inj _ _ _ _ hz hz' ((hZ z hz).symm.trans ((congrArg φ e).trans (hZ z' hz')))).2
  have hc : JC (Z.comp circ) := by
    refine ⟨congrArg Z jc_circ.1, fun s t e => jc_circ.2 s t (hZi _ _ ?_ ?_ e)⟩ <;>
      rw [norm_circ] <;> norm_num
  obtain ⟨Ψ0, hΨ⟩ := sch hc
  have hΨ1 : ∀ u, ‖u‖ = 1 → Ψ0 u = Z u := fun u hu => by
    obtain ⟨t, rfl⟩ := exists_circ hu
    exact hΨ t
  have hins : Ψ0 '' ball 0 1 = Z '' ball 0 1 := by
    rw [← image_ins hc Ψ0 hΨ]
    refine ins_eq hc.jp (B' := (Z '' closedBall 0 1)ᶜ) ?_
      ((isCompact_closedBall 0 1).image Z.continuous).isClosed.isOpen_compl ?_ ?_
      ((convex_ball (0 : ℂ) 1).isPreconnected.image _ Z.continuous.continuousOn) ?_
      ⟨Z 0, mem_image_of_mem _ (mem_ball_self one_pos)⟩
    · have : Z '' ball 0 1 = ball 0 2 ∩ φ ⁻¹' (g.a (i, b) '' ball 0 1) := by
        ext w
        constructor
        · rintro ⟨z, hz, rfl⟩
          have hz' := mem_ball_zero_iff.mp hz
          exact ⟨mem_ball_zero_iff.mpr (by linarith [hZn z (by linarith)]), z, hz,
            (hZ z (by linarith)).symm⟩
        · rintro ⟨hw, z, hz, e⟩
          have hz' := mem_ball_zero_iff.mp hz
          exact ⟨z, hz, hφc (hZ2 z) (mem_ball_zero_iff.mp hw).le ((hZ z (by linarith)).trans e)⟩
      rw [this]
      exact isOpen_ball.inter ((g.a_open _ _ isOpen_ball (ball_subset_ball (by norm_num))).preimage
        φ.continuous)
    · exact Set.disjoint_left.mpr fun x hx h => h (image_mono ball_subset_closedBall hx)
    · ext w
      simp only [mem_compl_iff, mem_union]
      constructor
      · intro h
        by_cases hw : w ∈ Z '' closedBall 0 1
        · obtain ⟨z, hz, rfl⟩ := hw
          refine Or.inl ⟨z, mem_ball_zero_iff.mpr (lt_of_le_of_ne (mem_closedBall_zero_iff.mp hz)
            fun h1 => h ?_), rfl⟩
          obtain ⟨t, rfl⟩ := exists_circ h1
          exact ⟨t, rfl⟩
        · exact Or.inr hw
      · rintro (⟨z, hz, rfl⟩ | h) ⟨t, ht⟩
        · have hz' := mem_ball_zero_iff.mp hz
          have := hZi _ _ (by rw [norm_circ]; norm_num) (by linarith) ht
          rw [← this, norm_circ] at hz'; exact lt_irrefl _ hz'
        · exact h ⟨circ t, mem_closedBall_zero_iff.mpr (norm_circ t).le, ht⟩
    · exact ((isCompact_closedBall (0 : ℂ) 1).image Z.continuous).isBounded.subset
        (image_mono ball_subset_closedBall)
  have hΨn : ∀ w, ‖w‖ ≤ 1 → ‖Ψ0 w‖ < 1 / 2 := fun w hw => by
    rcases lt_or_eq_of_le hw with h | h
    · obtain ⟨z, hz, e⟩ := hins.subset (mem_image_of_mem _ (mem_ball_zero_iff.mpr h))
      rw [← e]; exact hZn z (by linarith [mem_ball_zero_iff.mp hz])
    · rw [hΨ1 w h]; exact hZn w (by linarith)
  obtain ⟨β, hβ0, hβ⟩ := exists_bump2 (hΨn 0 (by simp))
  have hβn : ∀ x, ‖x‖ < 1 / 2 → ‖β.symm x‖ < 1 / 2 := fun x hx => by
    by_contra h
    have := hβ _ (not_lt.mp h)
    rw [β.apply_symm_apply] at this
    rw [← this] at h; exact h hx
  have hβn' : ∀ x r, 1 / 2 < r → ‖x‖ < r → ‖β x‖ < r := fun x r hr hx => by
    by_cases h : 1 / 2 ≤ ‖x‖
    · rw [hβ x h]; exact hx
    · by_contra h'
      have := hβ (β x) (by linarith [not_lt.mp h'])
      have := β.injective this
      rw [this] at h'; exact h' hx
  have hβn2 : ∀ x, ‖x‖ ≤ 2 → ‖β x‖ ≤ 2 := fun x hx => by
    by_cases h : 1 / 2 ≤ ‖x‖
    · rw [hβ x h]; exact hx
    · exact (hβn' x 1 (by norm_num) (by linarith)).le.trans (by norm_num)
  let φ' : C(ℂ, Sg) := φ.comp β
  have hφ' : ∀ w, φ' w = φ (β w) := fun _ => rfl
  have hφ'e : ∀ w, 1 / 2 ≤ ‖w‖ → φ' w = φ w := fun w hw => by rw [hφ', hβ w hw]
  have hPs : ∀ w, φ' ((Ψ0.trans β.symm) w) = φ (Ψ0 w) := fun w => by
    rw [hφ']; exact congrArg φ (β.apply_symm_apply _)
  obtain ⟨g', h1, h2, h3, h4⟩ := g.slide_aux φ' (fun O hO hO2 => by
      have : φ' '' O = φ '' (β '' O) := by rw [image_image]; rfl
      rw [this]
      refine hφo _ (β.isOpenMap O hO) ?_
      rintro _ ⟨z, hz, rfl⟩
      exact mem_ball_zero_iff.mpr (hβn' z 2 (by norm_num) (mem_ball_zero_iff.mp (hO2 hz))))
    (fun x hx y hy e => β.injective (hφc (hβn2 x (mem_closedBall_zero_iff.mp hx))
      (hβn2 y (mem_closedBall_zero_iff.mp hy)) e)) i b (fun l => by
      rcases hdi l with h | h
      · left
        intro z hz
        obtain ⟨w, hw, e⟩ := h z hz
        exact ⟨β.symm w, hβn w hw, by rw [hφ', β.apply_symm_apply, e]⟩
      · exact Or.inr fun z w hz hw => h z _ hz (hβn2 w hw)) (fun z hz => by
      obtain ⟨w, hw, e⟩ := hin z hz
      exact ⟨β.symm w, hβn w hw, by rw [hφ', β.apply_symm_apply, e]⟩)
    (fun z w hz hw => hout z _ hz (hβn2 w hw)) (Ψ0.trans β.symm) (by
      change β.symm (Ψ0 0) = 0
      rw [← hβ0, β.symm_apply_apply]) (fun u hu => by
      rw [hPs, hΨ1 u hu, hZ u (by linarith)]) (fun w hw => by
      obtain ⟨z, hz, e⟩ := hins.subset (mem_image_of_mem _ (mem_ball_zero_iff.mpr hw))
      have hz' := mem_ball_zero_iff.mp hz
      exact ⟨z, hz', by rw [hPs, ← e, hZ z (by linarith)]⟩) (fun z hz => by
      obtain ⟨w, hw, e⟩ := hins.symm.subset (mem_image_of_mem _ (mem_ball_zero_iff.mpr hz))
      exact ⟨w, mem_ball_zero_iff.mp hw, by rw [hPs, e, hZ z (by linarith)]⟩)
    (fun w hw => hβn _ (hΨn w hw))
  refine ⟨g', fun z a1 a2 a3 => ?_, fun z a1 a2 a3 => ?_, h3, h4⟩
  · have e := hφ'e z (by linarith)
    rw [h1 z a1 a2 (e ▸ a3)]
    exact congrArg g.q (Subtype.ext e)
  · have e := hφ'e (iv z) (by
      rw [norm_iv, one_div]; exact inv_anti₀ (by linarith) a2)
    rw [h2 z a1 a2 (e ▸ a3)]
    exact congrArg g.q (Subtype.ext e)
omit [CompactSpace Sg] [T2Space S] in
theorem good_slide {g g' : Gl Sg S k} {i : Fin k} {b : Bool}
    (h3 : ∀ l : Fin k × Bool, l.1 ≠ i → ∀ z (h1 : 1 ≤ ‖z‖) (h2 : ‖z‖ ≤ 2),
      g'.q ⟨g'.a l z, g'.mem_Fm h1 h2⟩ = g.q ⟨g.a l z, g.mem_Fm h1 h2⟩)
    (h4 : ∀ u (h1 : 1 ≤ ‖u‖) (h2 : ‖u‖ ≤ 2), ‖u‖ = 1 → ∃ h : g.a (i, !b) u ∈ g'.Fm,
      g'.q ⟨g.a (i, !b) u, h⟩ = g.q ⟨g.a (i, !b) u, g.mem_Fm h1 h2⟩)
    {H : Type*} [Group H] {T : C(I, S) → H} (hT : IsTr univ T) (hb : ∀ i, T (g'.belt i) = 1)
    (i' : Fin k) : T (g.belt i') = 1 := by
  have hu1 : ∀ t, 1 ≤ ‖circ t‖ ∧ ‖circ t‖ ≤ 2 := fun t => by rw [norm_circ]; norm_num
  by_cases hi : i' = i
  · subst hi
    obtain ⟨τ, hτ, hτe⟩ := g'.fill (T := fun γ => T (g'.q.comp γ)) (hT.comp g'.q) (by
      rintro ⟨i, b'⟩
      rw [← hb i]
      congr 1
      ext t
      exact g'.q_pt i b' false (circ t) (hu1 t) (norm_circ t))
    choose h5 h6 using fun t => h4 (circ t) (hu1 t).1 (hu1 t).2 (norm_circ t)
    let γ : C(I, ↥g'.Fm) := ⟨fun t => ⟨g.a (i', !b) (circ t), h5 t⟩, by fun_prop⟩
    have e1 : g.belt i' = g'.q.comp γ := by
      ext t
      exact (g.q_pt i' false (!b) (circ t) (hu1 t) (norm_circ t)).trans (h6 t).symm
    rw [e1, ← hτe γ]
    have h7 : IsTr univ (fun η : C(I, ℂ) => τ ((g.a (i', !b)).comp η)) := hτ.comp (g.a (i', !b))
    have h8 := convex_path h7 convex_univ circ (subset_univ _)
    rw [jc_circ.1, sg_self, h7.const (mem_univ _)] at h8
    exact h8
  · have : g.belt i' = g'.belt i' := by
      ext t
      exact (h3 (i', false) hi (circ t) (hu1 t).1 (hu1 t).2).symm
    rw [this]; exact hb i'
end Gl
end g8
section g9
def rh (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) (r : X1) : X1 := ⟨1 + ε * (r.1 - 1), by
  have h1 := r.2.1
  have h2 := r.2.2
  constructor <;> nlinarith⟩
theorem rh_cont (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) : Continuous (rh ε hε hε1) := by
  unfold rh; fun_prop
theorem rh_inj {ε : ℝ} {hε : 0 < ε} {hε1 : ε ≤ 1} {r r' : X1} (h : rh ε hε hε1 r = rh ε hε hε1 r') :
    r = r' := by
  have : 1 + ε * (r.1 - 1) = 1 + ε * (r'.1 - 1) := congrArg Subtype.val h
  exact Subtype.ext (by linarith [mul_left_cancel₀ hε.ne' (by linarith : ε * (r.1 - 1) = ε * (r'.1 - 1))])
theorem ms_rh {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (r : X1) {z : ℂ} (hz : ‖z‖ = 1) :
    ms ε ((r.1 : ℂ) * z) = ((rh ε hε hε1 r).1 : ℂ) * z := by
  have h1 := r.2.1
  have h2 : ‖(r.1 : ℂ) * z‖ = r.1 := nrm (by linarith) hz
  rw [ms, h2, max_eq_right h1.le, ← mul_assoc, ← Complex.ofReal_mul, div_mul_cancel₀ _ (by linarith)]
  rfl
namespace KH
variable {Sg S : Type} [TopologicalSpace Sg] [TopologicalSpace S] {k : ℕ} {g : Gl Sg S k}
variable [CompactSpace Sg] [T2Space Sg] [T2Space S]
variable {V : Type} [TopologicalSpace V] {B : Set V} (H : KH g V B)
omit [CompactSpace Sg] [T2Space Sg] [T2Space S] in
theorem shr {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) : ∃ H' : KH (g.shr ε hε hε1) V B, H'.K = H.K :=
  ⟨{ K := H.K
     K_inj := H.K_inj
     K_B := H.K_B
     h := fun j => (H.h j).comp ⟨fun p => (rh ε hε hε1 p.1, p.2), by
       have := rh_cont ε hε hε1; fun_prop⟩
     h_inj := fun j j' p p' e => by
       obtain ⟨e1, e2⟩ := H.h_inj _ _ _ _ e
       exact ⟨e1, Prod.ext (rh_inj (Prod.mk.inj e2).1) (Prod.mk.inj e2).2⟩
     h_K := fun j p s d h0 h1 e => H.h_K j (rh ε hε hε1 p.1, p.2) s d h0 h1 e
     h_bd := fun j p w h1 h2 hz hw => by
       have h3 := ms_le hε h1 h2
       have h4 := H.h_bd j (rh ε hε hε1 p.1, p.2) (ms ε w) h3.1 (by linarith) hz
         (by rw [hw, ms_rh hε hε1 p.1 hz])
       exact h4
     h_B := fun j p => H.h_B j _ }, rfl⟩
include H in
omit [CompactSpace Sg] [T2Space Sg] [T2Space S] in
theorem exists_G (l : Fin k × Bool) : ∃ G : C(X1 × Dk, V),
    (∀ (p : X1 × Dk) w (h1 : 1 ≤ ‖w‖) (h2 : ‖w‖ ≤ 2), 1 / 2 ≤ ‖p.2.1‖ →
      w = ((p.1.1 / ‖p.2.1‖ : ℝ) : ℂ) * p.2.1 →
      G p = H.K (g.q ⟨g.a l w, g.mem_Fm h1 h2⟩, 3 / 2 - ‖p.2.1‖)) ∧
    ∀ (p : X1 × Dk) (z : Dk), ‖p.2.1‖ ≤ 1 / 2 → z.1 = 2 * p.2.1 → G p = H.h l (p.1, z) := by
  let w : X1 × Dk → ℂ := fun p => ((p.1.1 / ‖p.2.1‖ : ℝ) : ℂ) * p.2.1
  have hw : ∀ p : X1 × Dk, 1 / 2 ≤ ‖p.2.1‖ → ‖w p‖ = p.1.1 := fun p hp => by
    have := p.1.2.1
    simp only [w]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg (by linarith) (by linarith)),
      div_mul_cancel₀ _ (by linarith)]
  have hw1 : ∀ p : X1 × Dk, 1 / 2 ≤ ‖p.2.1‖ → 1 ≤ ‖w p‖ ∧ ‖w p‖ ≤ 2 := fun p hp => by
    rw [hw p hp]; exact ⟨p.1.2.1.le, p.1.2.2.le⟩
  let C : Bool → Set (X1 × Dk) := fun b => bif b then {p | 1 / 2 ≤ ‖p.2.1‖} else {p | ‖p.2.1‖ ≤ 1 / 2}
  let f : ∀ b, C(↥(C b), V) := fun b => match b with
    | false => (H.h l).comp ⟨fun p : ↥(C false) => (p.1.1, ⟨2 * p.1.2.1, by
        have h : ‖p.1.2.1‖ ≤ 1 / 2 := p.2
        rw [mem_closedBall_zero_iff, norm_mul]; norm_num; linarith⟩), by fun_prop⟩
    | true => H.K.comp ⟨fun p : ↥(C true) => (g.q ⟨g.a l (w p.1), g.mem_Fm (hw1 p.1 p.2).1
        (hw1 p.1 p.2).2⟩, 3 / 2 - ‖p.1.2.1‖), by
        have hne : ∀ p : ↥(C true), ‖p.1.2.1‖ ≠ 0 := fun p => by
          have h : 1 / 2 ≤ ‖p.1.2.1‖ := p.2
          linarith
        have h2 : Continuous fun p : ↥(C true) => p.1.1.1 / ‖p.1.2.1‖ :=
          Continuous.div (by fun_prop) (by fun_prop) hne
        have h3 : Continuous fun p : ↥(C true) => w p.1 :=
          (Complex.continuous_ofReal.comp h2).mul (by fun_prop)
        exact (g.q.continuous.comp (Continuous.subtype_mk ((g.a l).continuous.comp h3) _)).prodMk
          (by fun_prop)⟩
  have key : ∀ p (h1 : p ∈ C false) (h2 : p ∈ C true), f false ⟨p, h1⟩ = f true ⟨p, h2⟩ := by
    intro p h1 h2
    have h3 : ‖p.2.1‖ = 1 / 2 := le_antisymm h1 h2
    change H.h l (p.1, ⟨2 * p.2.1, _⟩) = H.K (_, 3 / 2 - ‖p.2.1‖)
    rw [H.h_bd l _ (w p) (hw1 p h2).1 (hw1 p h2).2 (by
      change ‖2 * p.2.1‖ = 1
      rw [norm_mul, h3]; norm_num) (by
      change w p = (p.1.1 : ℂ) * (2 * p.2.1)
      simp only [w, h3]
      push_cast; ring), h3]
    norm_num
  obtain ⟨G, hG⟩ := glueFin C (by
      rintro (_ | _)
      · exact isClosed_le (by fun_prop) continuous_const
      · exact isClosed_le continuous_const (by fun_prop))
    (fun p => (le_total ‖p.2.1‖ (1 / 2)).elim (fun h => ⟨false, h⟩) fun h => ⟨true, h⟩) f (by
      rintro (_ | _) (_ | _) p h1 h2
      · rfl
      · exact key _ _ _
      · exact (key _ _ _).symm
      · rfl)
  refine ⟨G, fun p v h1 h2 hp hv => ?_, fun p z hp hz => ?_⟩
  · subst hv; exact hG true p hp
  · refine (hG false p hp).trans ?_
    exact congrArg (fun x => H.h l (p.1, x)) (Subtype.ext hz.symm)
theorem slide (φ : C(ℂ, Sg)) (hφi : InjOn φ (closedBall 0 2))
    (hφa : ∀ w, 1 / 2 ≤ ‖w‖ → ‖w‖ ≤ 2 → g.Out (φ w)) {g' : Gl Sg S k} {i : Fin k} {b : Bool}
    (h1 : ∀ z (h1 : 1 ≤ ‖z‖) (h2 : ‖z‖ ≤ 2) (h3 : φ z ∈ g.Fm),
      g'.q ⟨g'.a (i, b) z, g'.mem_Fm h1 h2⟩ = g.q ⟨φ z, h3⟩)
    (h2 : ∀ z (h1 : 1 ≤ ‖z‖) (h2 : ‖z‖ ≤ 2) (h3 : φ (iv z) ∈ g.Fm),
      g'.q ⟨g'.a (i, !b) z, g'.mem_Fm h1 h2⟩ = g.q ⟨φ (iv z), h3⟩)
    (h3 : ∀ l : Fin k × Bool, l.1 ≠ i → ∀ z (h1 : 1 ≤ ‖z‖) (h2 : ‖z‖ ≤ 2),
      g'.q ⟨g'.a l z, g'.mem_Fm h1 h2⟩ = g.q ⟨g.a l z, g.mem_Fm h1 h2⟩)
    (e0 : (0 : ℝ) < 1 / 4) (e1 : (1 / 4 : ℝ) ≤ 1) :
    ∃ H' : KH (g'.shr (1 / 4) e0 e1) V B, ∀ s, H'.K (s, 0) = H.K (s, 0) := by
  classical
  obtain ⟨E, hEi, hE1, hE3, hE4, hE5, hEB⟩ := H.exists_E φ hφi hφa (u0 := 1 / 2) (by norm_num) (by norm_num)
  choose G hG1 hG2 using fun l => H.exists_G l
  let ρ : X1 → X1 := rh (1 / 4) e0 e1
  have hρ : ∀ r, (ρ r).1 = 1 + 1 / 4 * (r.1 - 1) := fun _ => rfl
  have hρ1 : ∀ r : X1, 1 < (ρ r).1 ∧ (ρ r).1 < 5 / 4 := fun r => by
    rw [hρ]; constructor <;> linarith [r.2.1, r.2.2]
  have hρc : Continuous ρ := rh_cont _ _ _
  let r1 : X1 → X2 := fun r => ⟨(ρ r).1, by linarith [(hρ1 r).1], by linarith [(hρ1 r).2]⟩
  have hi0 : ∀ r : X1, 1 / 2 < (ρ r).1⁻¹ ∧ (ρ r).1⁻¹ < 1 := fun r => by
    have h := hρ1 r
    refine ⟨?_, inv_lt_one_of_one_lt₀ h.1⟩
    rw [lt_inv_comm₀ (by norm_num) (by linarith)]; norm_num; linarith
  let r2 : X1 → X2 := fun r => ⟨(ρ r).1⁻¹, (hi0 r).1, by linarith [(hi0 r).2]⟩
  have hr1c : Continuous r1 := by fun_prop
  have hr2c : Continuous r2 := by
    have : Continuous fun r => (ρ r).1⁻¹ := Continuous.inv₀ (by fun_prop) fun r => by
      linarith [(hρ1 r).1]
    fun_prop
  let rr : Bool → X1 → X2 := fun c => if c = b then r1 else r2
  have hrrc : ∀ c, Continuous (rr c) := fun c => by
    by_cases h : c = b
    · simp only [rr, h, if_true]; exact hr1c
    · simp only [rr, h, if_false]; exact hr2c
  let h' : Fin k × Bool → C(X1 × Dk, V) := fun l => if l.1 = i then
    E.comp ⟨fun p => (rr l.2 p.1, p.2), by have := hrrc l.2; fun_prop⟩ else
    (G l).comp ⟨fun p => (ρ p.1, p.2), by fun_prop⟩
  have ha : ∀ l p, l.1 = i → h' l p = E (rr l.2 p.1, p.2) := fun l p h => by
    simp only [h', if_pos h]; rfl
  have hb : ∀ l p, l.1 ≠ i → h' l p = G l (ρ p.1, p.2) := fun l p h => by
    simp only [h', if_neg h]; rfl
  have hwn : ∀ (r : X1) (z : Dk), 1 / 2 ≤ ‖z.1‖ → ‖(((ρ r).1 / ‖z.1‖ : ℝ) : ℂ) * z.1‖ = (ρ r).1 := by
    intro r z hz
    have := (hρ1 r).1
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg (by linarith) (by linarith)),
      div_mul_cancel₀ _ (by linarith)]
  have hz1 : ∀ z : Dk, ‖z.1‖ ≤ 1 := Dk.norm_le
  let dbl : ∀ z : Dk, ‖z.1‖ ≤ 1 / 2 → Dk := fun z hz => ⟨2 * z.1, by
    rw [mem_closedBall_zero_iff, norm_mul]; norm_num; linarith⟩
  have hGK : ∀ l r z (hz : 1 / 2 ≤ ‖z.1‖), G l (ρ r, z) = H.K (g.q ⟨g.a l ((((ρ r).1 / ‖z.1‖ : ℝ) : ℂ) * z.1),
      g.mem_Fm (by rw [hwn r z hz]; exact (hρ1 r).1.le) (by rw [hwn r z hz]; linarith [(hρ1 r).2])⟩,
      3 / 2 - ‖z.1‖) := fun l r z hz => hG1 l (ρ r, z) _
        (by rw [hwn r z hz]; exact (hρ1 r).1.le) (by rw [hwn r z hz]; linarith [(hρ1 r).2]) hz rfl
  have hGh : ∀ l r z (hz : ‖z.1‖ ≤ 1 / 2), G l (ρ r, z) = H.h l (ρ r, dbl z hz) := fun l r z hz =>
    hG2 l (ρ r, z) (dbl z hz) hz rfl
  have hEG : ∀ p l r z, E p ≠ G l (ρ r, z) := by
    intro p l r z e
    rcases le_total ‖z.1‖ (1 / 2) with hz | hz
    · rw [hGh l r z hz] at e
      have := hE5 _ _ _ e
      change 1 + 1 / 2 < (ρ r).1 at this
      linarith [(hρ1 r).2]
    · rw [hGK l r z hz] at e
      refine hE4 p _ l _ (by rw [hwn r z hz]; exact (hρ1 r).1.le) (by rw [hwn r z hz]; linarith [(hρ1 r).2])
        (by linarith [hz1 z]) (by linarith) (by rw [hwn r z hz]; linarith [(hρ1 r).2]) e
  have hGKh : ∀ l r z l' r' z', 1 / 2 ≤ ‖z.1‖ → ‖z'.1‖ < 1 / 2 → G l (ρ r, z) ≠ G l' (ρ r', z') := by
    intro l r z l' r' z' hz hz' e
    rw [hGK l r z hz, hGh l' r' z' hz'.le] at e
    have := H.h_K _ _ _ _ (by linarith [hz1 z]) (by linarith) e.symm
    change ‖2 * z'.1‖ = 1 at this
    rw [norm_mul] at this; norm_num at this; linarith
  have hGi : ∀ l r z l' r' z', G l (ρ r, z) = G l' (ρ r', z') → l = l' ∧ r = r' ∧ z = z' := by
    intro l r z l' r' z' e
    rcases lt_or_ge ‖z.1‖ (1 / 2) with hz | hz <;> rcases lt_or_ge ‖z'.1‖ (1 / 2) with hz' | hz'
    · rw [hGh l r z hz.le, hGh l' r' z' hz'.le] at e
      obtain ⟨a1, a2⟩ := H.h_inj _ _ _ _ e
      have a3 : 2 * z.1 = 2 * z'.1 := congrArg Subtype.val (Prod.mk.inj a2).2
      exact ⟨a1, rh_inj (Prod.mk.inj a2).1, Subtype.ext (mul_left_cancel₀ two_ne_zero a3)⟩
    · exact absurd e.symm (hGKh _ _ _ _ _ _ hz' hz)
    · exact absurd e (hGKh _ _ _ _ _ _ hz hz')
    · rw [hGK l r z hz, hGK l' r' z' hz'] at e
      obtain ⟨a1, a2⟩ := H.K_inj _ _ _ _ (by linarith [hz1 z]) (by linarith) (by linarith [hz1 z'])
        (by linarith) e
      have a3 := congrArg Subtype.val (g.q_off a1 (fun j u hu e => by
        have := (g.a_inj _ _ _ _ (by linarith) (by rw [hwn r z hz]; linarith [(hρ1 r).2]) e).2
        rw [this, hwn r z hz] at hu
        linarith [(hρ1 r).1]))
      obtain ⟨a4, a5⟩ := g.a_inj _ _ _ _ (by rw [hwn r z hz]; linarith [(hρ1 r).2])
        (by rw [hwn r' z' hz']; linarith [(hρ1 r').2]) a3
      have a6 := congrArg norm a5
      rw [hwn r z hz, hwn r' z' hz'] at a6
      have a7 : ‖z.1‖ = ‖z'.1‖ := by linarith
      refine ⟨a4, rh_inj (Subtype.ext a6), Subtype.ext ?_⟩
      rw [a6, a7] at a5
      refine mul_left_cancel₀ ?_ a5
      exact_mod_cast (div_pos (by linarith [(hρ1 r').1]) (by linarith) : 0 < (ρ r').1 / ‖z'.1‖).ne'
  have hrr1 : ∀ r, rr b r = r1 r := fun r => by simp only [rr, if_true]
  have hrr2 : ∀ r, rr (!b) r = r2 r := fun r => by
    have : (!b) ≠ b := by cases b <;> decide
    simp only [rr, this, if_false]
  have hbb : ∀ c : Bool, c = b ∨ c = !b := by cases b <;> decide
  have hrri : ∀ c c' r r', rr c r = rr c' r' → c = c' ∧ r = r' := by
    intro c c' r r' e
    rcases hbb c with rfl | rfl <;> rcases hbb c' with rfl | rfl
    · rw [hrr1, hrr1] at e
      have : (r1 r).1 = (r1 r').1 := congrArg Subtype.val e
      exact ⟨rfl, rh_inj (hε := e0) (hε1 := e1) (Subtype.ext this)⟩
    · rw [hrr1, hrr2] at e
      have : (ρ r).1 = (ρ r').1⁻¹ := congrArg Subtype.val e
      linarith [(hρ1 r).1, (hi0 r').2]
    · rw [hrr1, hrr2] at e
      have : (ρ r).1⁻¹ = (ρ r').1 := congrArg Subtype.val e
      linarith [(hρ1 r').1, (hi0 r).2]
    · rw [hrr2, hrr2] at e
      have : (ρ r).1⁻¹ = (ρ r').1⁻¹ := congrArg Subtype.val e
      exact ⟨rfl, rh_inj (hε := e0) (hε1 := e1) (Subtype.ext (inv_injective this))⟩
  refine ⟨KH.mk (H.K.comp ⟨fun p => (p.1, p.2 / 2), by fun_prop⟩) ?_ ?_ h' ?_ ?_ ?_ ?_, fun s => ?_⟩
  · intro s s' d d' a1 a2 a3 a4 e
    obtain ⟨b1, b2⟩ := H.K_inj s s' (d / 2) (d' / 2) (by linarith) (by linarith) (by linarith)
      (by linarith) e
    exact ⟨b1, by linarith⟩
  · intro s d a1 a2
    exact H.K_B s (d / 2) (by linarith) (by linarith)
  · intro l l' p p' e
    by_cases hl : l.1 = i <;> by_cases hl' : l'.1 = i
    · rw [ha l p hl, ha l' p' hl'] at e
      obtain ⟨a1, a2⟩ := Prod.mk.inj (hEi e)
      obtain ⟨a3, a4⟩ := hrri _ _ _ _ a1
      exact ⟨Prod.ext (hl.trans hl'.symm) a3, Prod.ext a4 a2⟩
    · rw [ha l p hl, hb l' p' hl'] at e; exact absurd e (hEG _ _ _ _)
    · rw [hb l p hl, ha l' p' hl'] at e; exact absurd e.symm (hEG _ _ _ _)
    · rw [hb l p hl, hb l' p' hl'] at e
      obtain ⟨a1, a2, a3⟩ := hGi _ _ _ _ _ _ e
      exact ⟨a1, Prod.ext a2 a3⟩
  · intro l p s d a1 a2 e
    change h' l p = H.K (s, d / 2) at e
    by_cases hl : l.1 = i
    · rw [ha l p hl] at e
      exact hE3 _ _ _ (by linarith) (by linarith) e (by linarith)
    · rw [hb l p hl] at e
      rcases lt_or_ge ‖p.2.1‖ (1 / 2) with hz | hz
      · rw [hGh _ _ _ hz.le] at e
        have := H.h_K _ _ _ _ (by linarith) (by linarith) e
        change ‖2 * p.2.1‖ = 1 at this
        rw [norm_mul] at this; norm_num at this; linarith
      · rw [hGK _ _ _ hz] at e
        have := (H.K_inj _ _ _ _ (by linarith [hz1 p.2]) (by linarith) (by linarith) (by linarith) e).2
        linarith [hz1 p.2]
  · intro l p w c1 c2 hz hw
    have hms := ms_rh e0 e1 p.1 hz
    have hr0 : (0 : ℝ) ≤ (ρ p.1).1 := by linarith [(hρ1 p.1).1]
    have hn1 : ‖((ρ p.1).1 : ℂ) * p.2.1‖ = (ρ p.1).1 := nrm hr0 hz
    have hge : 1 ≤ ‖((ρ p.1).1 : ℂ) * p.2.1‖ := by rw [hn1]; exact (hρ1 p.1).1.le
    have hle : ‖((ρ p.1).1 : ℂ) * p.2.1‖ ≤ 2 := by rw [hn1]; linarith [(hρ1 p.1).2]
    have key : (g'.shr (1 / 4) e0 e1).q ⟨(g'.shr (1 / 4) e0 e1).a l w,
        (g'.shr (1 / 4) e0 e1).mem_Fm c1 c2⟩ =
        g'.q ⟨g'.a l (((ρ p.1).1 : ℂ) * p.2.1), g'.mem_Fm hge hle⟩ := by
      refine congrArg g'.q (Subtype.ext ?_)
      change g'.a l (ms (1 / 4) w) = _
      rw [hw, hms]
    change h' l p = H.K (_, 1 / 2)
    rw [key]
    by_cases hl : l.1 = i
    · rw [ha l p hl]
      obtain ⟨i', c⟩ := l
      change i' = i at hl
      subst hl
      rcases hbb c with rfl | rfl
      · have h5 := hφa (((ρ p.1).1 : ℂ) * p.2.1) (by linarith) hle
        rw [h1 _ hge hle h5.fm]
        refine (hE1 (rr c p.1, p.2) _ (by linarith) hle hz ?_).trans rfl
        rw [hrr1]
      · have hiv : iv (((ρ p.1).1 : ℂ) * p.2.1) = (((ρ p.1).1⁻¹ : ℝ) : ℂ) * p.2.1 := by
          have := iv_unit hz
          rw [iv] at this ⊢
          rw [map_mul, mul_inv, this, Complex.conj_ofReal]; push_cast; ring
        have hn2 : ‖(((ρ p.1).1⁻¹ : ℝ) : ℂ) * p.2.1‖ = (ρ p.1).1⁻¹ := nrm (inv_nonneg.mpr hr0) hz
        have h5 := hφa (iv (((ρ p.1).1 : ℂ) * p.2.1)) (by rw [hiv, hn2]; exact (hi0 p.1).1.le)
          (by rw [hiv, hn2]; linarith [(hi0 p.1).2])
        rw [h2 _ hge hle h5.fm]
        refine (hE1 (rr (!b) p.1, p.2) _ (by rw [hiv, hn2]; exact (hi0 p.1).1.le)
          (by rw [hiv, hn2]; linarith [(hi0 p.1).2]) hz ?_).trans rfl
        rw [hrr2, hiv]
    · rw [hb l p hl, h3 l hl _ hge hle]
      refine (hG1 l (ρ p.1, p.2) _ hge hle (by change 1 / 2 ≤ ‖p.2.1‖; rw [hz]; norm_num) ?_).trans ?_
      · change _ = (((ρ p.1).1 / ‖p.2.1‖ : ℝ) : ℂ) * p.2.1
        rw [hz, div_one]
      · change H.K (_, 3 / 2 - ‖p.2.1‖) = _
        rw [hz]; norm_num
  · intro l p
    by_cases hl : l.1 = i
    · rw [ha l p hl]; exact hEB _
    · rw [hb l p hl]
      rcases le_total ‖p.2.1‖ (1 / 2) with hz | hz
      · rw [hGh _ _ _ hz]; exact H.h_B _ _
      · rw [hGK _ _ _ hz]; exact H.K_B _ _ (by linarith [hz1 p.2]) (by linarith)
  · change H.K (s, 0 / 2) = _
    rw [zero_div]
end KH
end g9
section g10
structure PCh (Sg : Type) [TopologicalSpace Sg] {H0 : Type} [Group H0] (τ0 : C(I, Sg) → H0) where
  G : Type
  [gr : Group G]
  act : G →* (ℂ ≃ₜ ℂ)
  pd : PD act
  p : C(ℂ, Sg)
  po : IsOpenMap p
  pe : ∀ z w, p z = p w ↔ ∃ g, act g z = w
  free : ∀ g z, act g z = z → g = 1
  lift : ∀ f : C(ℂ, Sg), range f ⊆ range p → ∀ z, p z = f 0 →
    ∃ F : C(ℂ, ℂ), F 0 = z ∧ ∀ w, p (F w) = f w
  mono : ∀ η η' : C(I, ℂ), η 0 = η' 0 → p (η 1) = p (η' 1) →
    τ0 (p.comp η) = τ0 (p.comp η') → η 1 = η' 1
variable {Sg S : Type} [TopologicalSpace Sg] [TopologicalSpace S] {H0 HS : Type} [Group H0] [Group HS]
instance {τ0 : C(I, Sg) → H0} (P : PCh Sg τ0) : Group P.G := P.gr
theorem PCh.plift {τ0 : C(I, Sg) → H0} (P : PCh Sg τ0) (γ : C(I, Sg)) (h : range γ ⊆ range P.p)
    (z : ℂ) (hz : P.p z = γ 0) : ∃ η : C(I, ℂ), η 0 = z ∧ ∀ t, P.p (η t) = γ t := by
  have hc : Continuous fun w : ℂ => projIcc (0 : ℝ) 1 zero_le_one w.re :=
    continuous_projIcc.comp Complex.continuous_re
  obtain ⟨F, hF0, hF⟩ := P.lift ⟨fun w => γ (projIcc 0 1 zero_le_one w.re), by fun_prop⟩
    (by rintro _ ⟨w, rfl⟩; exact h (mem_range_self _)) z (by
      rw [hz]; exact congrArg γ (by simp))
  refine ⟨⟨fun t => F (t.1 : ℂ), by fun_prop⟩, by simpa using hF0, fun t => (hF _).trans ?_⟩
  change γ (projIcc 0 1 zero_le_one (t.1 : ℂ).re) = γ t
  rw [Complex.ofReal_re, projIcc_val]
def Plan (Sg : Type) [TopologicalSpace Sg] {H0 : Type} [Group H0] (τ0 : C(I, Sg) → H0) : Prop :=
  ∀ x x' : Sg, x ≠ x' → ∃ P : PCh Sg τ0, x ∈ range P.p ∧
    ∀ γ : C(I, Sg), γ 0 ∈ range P.p → (∀ t, γ t ≠ x') → range γ ⊆ range P.p
theorem PCh.inj {τ0 : C(I, Sg) → H0} (P : PCh Sg τ0) {K : Set ℂ} (h : Fr P.act K) : InjOn P.p K := by
  intro z hz w hw e
  obtain ⟨g, hg⟩ := (P.pe z w).mp e
  by_cases h1 : g = 1
  · rw [h1, map_one] at hg; exact hg
  · exact absurd hw (Set.disjoint_left.mp (h g h1) ⟨z, hz, hg⟩)
namespace Gl
variable {k : ℕ} (g : Gl Sg S k)
def Fo : Set Sg := {x | ∀ l z, ‖z‖ ≤ 1 → g.a l z ≠ x}
def Us (U : Set S) : Set Sg := {x | x ∈ g.Fo ∧ ∃ h : x ∈ g.Fm, g.q ⟨x, h⟩ ∈ U}
variable [CompactSpace Sg] [T2Space Sg] [T2Space S]
omit [CompactSpace Sg] [T2Space S] in
theorem Fo_open : IsOpen g.Fo := by
  have : g.Fo = ⋂ j, (g.a j '' closedBall 0 1)ᶜ := by
    ext x
    simp only [Fo, mem_ofPred_eq, mem_iInter, mem_compl_iff, mem_image, mem_closedBall_zero_iff,
      not_exists, not_and]
  rw [this]
  exact isOpen_iInter_of_finite fun j =>
    ((isCompact_closedBall 0 _).image (g.a j).continuous).isClosed.isOpen_compl
omit [CompactSpace Sg] [T2Space S] in
theorem Us_open {U : Set S} (hU : IsOpen U) : IsOpen (g.Us U) := by
  obtain ⟨O, hO, e⟩ := isOpen_induced_iff.mp (hU.preimage g.q.continuous)
  have : g.Us U = g.Fo ∩ O := by
    ext x
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, (e.symm.subset h3 : (⟨x, h2⟩ : ↥g.Fm) ∈ Subtype.val ⁻¹' O)⟩
    · rintro ⟨h1, h2⟩
      have h3 : x ∈ g.Fm := fun l z hz => h1 l z hz.le
      exact ⟨h1, h3, e.subset (show (⟨x, h3⟩ : ↥g.Fm) ∈ Subtype.val ⁻¹' O from h2)⟩
  rw [this]
  exact g.Fo_open.inter hO
omit [CompactSpace Sg] [T2Space S] in
theorem push : ∃ f : C(I × ↥g.Fm, ↥g.Fm), (∀ y, f (0, y) = y) ∧
    (∀ s y, (∀ j, y ∉ g.nb j) → f (s, y) = y) ∧
    (∀ s j z (h : 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 2), ∃ (r : ℝ) (h' : 1 ≤ ‖(r : ℂ) * z‖ ∧ ‖(r : ℂ) * z‖ ≤ 2),
      0 < r ∧ f (s, g.pt j z h) = g.pt j (r * z) h' ∧ ‖(r : ℂ) * z‖ = max ‖z‖ (1 + s / 2)) := by
  let c : I × ℂ → ℝ := fun p => max ‖p.2‖ (1 + p.1 / 2) / max ‖p.2‖ 1
  have h1 : ∀ p : I × ℂ, 0 < max ‖p.2‖ 1 := fun p => lt_of_lt_of_le one_pos (le_max_right _ _)
  have h2 : ∀ p : I × ℂ, 0 < max ‖p.2‖ (1 + p.1 / 2) := fun p =>
    lt_of_lt_of_le (by linarith [p.1.2.1]) (le_max_right _ _)
  have hc : Continuous c := Continuous.div (by fun_prop) (by fun_prop) fun p => (h1 p).ne'
  have hcp : ∀ p, 0 < c p := fun p => div_pos (h2 p) (h1 p)
  have hn : ∀ (s : I) z, 1 ≤ ‖z‖ → ‖((c (s, z) : ℝ) : ℂ) * z‖ = max ‖z‖ (1 + s / 2) := by
    intro s z hz
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hcp _).le]
    simp only [c]
    rw [max_eq_left hz, div_mul_cancel₀ _ (by linarith)]
  let m : Fin k × Bool → C(I × ℂ, ℂ) := fun _ => ⟨fun p => (c p : ℂ) * p.2, by fun_prop⟩
  have hm1 : ∀ j (x : I) z, 1 ≤ ‖z‖ → ‖z‖ ≤ 2 → 1 ≤ ‖m j (x, z)‖ ∧ ‖m j (x, z)‖ ≤ 2 := by
    intro j x z h1 h2
    change 1 ≤ ‖((c (x, z) : ℝ) : ℂ) * z‖ ∧ ‖((c (x, z) : ℝ) : ℂ) * z‖ ≤ 2
    rw [hn x z h1]
    exact ⟨h1.trans (le_max_left _ _), max_le h2 (by linarith [x.2.2])⟩
  obtain ⟨f, hf1, hf2⟩ := g.modif m hm1 (by
    intro j x z hz
    change ((c (x, z) : ℝ) : ℂ) * z = z
    have : c (x, z) = 1 := by
      simp only [c]; rw [hz, max_eq_left (by linarith [x.2.2]), max_eq_left (by norm_num)]; norm_num
    rw [this]; simp)
  refine ⟨f, fun y => ?_, hf2, fun s j z h => ⟨c (s, z), hm1 j s z h.1 h.2, hcp _, hf1 j s z h, hn s z h.1⟩⟩
  by_cases h : ∃ j, y ∈ g.nb j
  · obtain ⟨j, z, hz, e⟩ := h
    have hy : y = g.pt j z ⟨g.nb_ge e, hz.le⟩ := Subtype.ext e
    rw [hy, hf1]
    refine Subtype.ext (congrArg (g.a j) ?_)
    change ((c (0, z) : ℝ) : ℂ) * z = z
    have : c (0, z) = 1 := by
      have h3 := g.nb_ge e
      simp only [c, Icc.coe_zero, zero_div, add_zero]
      exact div_self (h1 (0, z)).ne'
    rw [this]; simp
  · push Not at h
    exact hf2 0 y h
def HDp (U : Set S) (τS : C(I, S) → HS) : Prop :=
  ∀ φ : C(ℂ, Sg), IsOpenMap φ → InjOn φ (closedBall 0 2) →
    (∀ w, 1 / 2 ≤ ‖w‖ → ‖w‖ ≤ 2 → φ w ∈ g.Fo) → ∀ c : C(I, ↥g.Fm), (∀ t, (c t).1 = φ (circ t)) →
    (∀ t, g.q (c t) ∈ U) → τS (g.q.comp c) = 1
theorem _root_.Tr.IsTr.free {M H : Type*} [TopologicalSpace M] [Group H] {τ : C(I, M) → H}
    (h : IsTr univ τ) (G : C(I × I, M)) (hG : ∀ s, G (s, 0) = G (s, 1)) :
    τ (side₁ G 0) = 1 ↔ τ (side₁ G 1) = 1 := by
  have h1 := h.square G (subset_univ _)
  have h2 : side₂ G 0 = side₂ G 1 := by ext s; exact hG s
  rw [h2] at h1
  constructor
  · intro h3; rw [h3, one_mul] at h1; exact left_eq_mul.mp h1
  · intro h3; rw [h3, mul_one] at h1; exact mul_eq_right.mp h1
theorem S3 {U : Set S} (hU : IsOpen U) {τ0 : C(I, Sg) → H0} (hτ0 : IsTr univ τ0)
    {τS : C(I, S) → HS} (hτS : IsTr univ τS) (hP : Plan Sg τ0) (hHD : g.HDp U τS)
    (j0 : Fin k × Bool) (γ : C(I, ↥g.Fm)) (hγ : ∀ t, g.q (γ t) ∈ U) (h01 : γ 0 = γ 1)
    (h1 : τ0 (g.vl.comp γ) = 1) : τS (g.q.comp γ) = 1 := by
  classical
  obtain ⟨f, hf0, hfo, hfr⟩ := g.push
  obtain ⟨s0, hs0, hsU⟩ : ∃ s0 : I, 0 < s0 ∧ ∀ s ≤ s0, ∀ t, g.q (f (s, γ t)) ∈ U := by
    have h2 : ∀ᶠ s : I in 𝓝 0, ∀ t ∈ (univ : Set I), g.q (f (s, γ t)) ∈ U := by
      refine isCompact_univ.eventually_forall_of_forall_eventually fun t _ => ?_
      have hc : Continuous fun p : I × I => g.q (f (p.1, γ p.2)) := by fun_prop
      exact hc.continuousAt.eventually (hU.mem_nhds (by change g.q (f (0, γ t)) ∈ U; rw [hf0]; exact hγ t))
    obtain ⟨ε, hε, h3⟩ := Metric.eventually_nhds_iff.mp h2
    refine ⟨⟨min (ε / 2) 1, by positivity, min_le_right _ _⟩, ?_, fun s hs t => h3 ?_ t (mem_univ _)⟩
    · change (0 : ℝ) < min (ε / 2) 1; positivity
    · have h4 : (s : ℝ) ≤ min (ε / 2) 1 := hs
      rw [Subtype.dist_eq, Real.dist_eq, Icc.coe_zero, sub_zero, abs_of_nonneg s.2.1]
      linarith [min_le_left (ε / 2) 1]
  let γ' : C(I, ↥g.Fm) := ⟨fun t => f (s0, γ t), by fun_prop⟩
  have hγ'o : ∀ t, (γ' t).1 ∈ g.Fo := by
    intro t l z hz e
    have hy : γ' t = f (s0, γ t) := rfl
    by_cases h : ∃ j, γ t ∈ g.nb j
    · obtain ⟨j, w, hw, e'⟩ := h
      have h3 : γ t = g.pt j w ⟨g.nb_ge e', hw.le⟩ := Subtype.ext e'
      obtain ⟨r, h', -, e2, e3⟩ := hfr s0 j w ⟨g.nb_ge e', hw.le⟩
      rw [hy, h3, e2] at e
      have := (g.a_inj _ _ _ _ (by linarith) h'.2 e).2
      rw [this, e3] at hz
      have : (0 : ℝ) < s0 := hs0
      linarith [le_max_right ‖w‖ (1 + (s0 : ℝ) / 2)]
    · push Not at h
      rw [hy, hfo s0 _ h] at e
      exact h l ⟨z, by linarith, e.symm⟩
  let F : C(I × I, ↥g.Fm) := ⟨fun p => f (s0 * p.1, γ p.2), by fun_prop⟩
  have hF : ∀ s, F (s, 0) = F (s, 1) := fun s => by change f (_, γ 0) = f (_, γ 1); rw [h01]
  have hF0 : side₁ F 0 = γ := by
    ext t; change (f (s0 * 0, γ t)).1 = _; rw [mul_zero, hf0]
  have hF1 : side₁ F 1 = γ' := by
    ext t; change (f (s0 * 1, γ t)).1 = _; rw [mul_one]; rfl
  have a1 := (hτ0.comp g.vl).free F hF
  have a2 := (hτS.comp g.q).free F hF
  rw [hF0, hF1] at a1 a2
  have h1' : τ0 (g.vl.comp γ') = 1 := a1.mp h1
  refine a2.mpr ?_
  have h01' : γ' 0 = γ' 1 := by change f (_, γ 0) = f (_, γ 1); rw [h01]
  obtain ⟨P, hPx, hPγ⟩ := hP (γ' 0).1 (g.a j0 0) (fun e => (γ' 0).2 j0 0 (by simp) e.symm)
  obtain ⟨z0, hz0⟩ := hPx
  obtain ⟨η, hη0, hη⟩ := P.plift (g.vl.comp γ') (hPγ _ ⟨z0, hz0⟩ fun t e =>
    (γ' t).2 j0 0 (by simp) e.symm) z0 hz0
  have hpη : P.p.comp η = g.vl.comp γ' := ContinuousMap.ext hη
  have hη1 : η 0 = η 1 := by
    refine (P.mono η (ContinuousMap.const I (η 0)) rfl ?_ ?_).symm
    · rw [hη]
      change (γ' 1).1 = P.p (η 0)
      rw [hη]; exact congrArg Subtype.val h01'.symm
    · rw [hpη, h1']
      exact (hτ0.const (mem_univ (P.p (η 0)))).symm
  let VV : Set ℂ := P.p ⁻¹' g.Us U
  have hVo : IsOpen VV := (g.Us_open hU).preimage P.p.continuous
  have hVi : ∀ x z, z ∈ VV → P.act x z ∈ VV := by
    intro x z hz
    change P.p (P.act x z) ∈ g.Us U
    rw [← (P.pe z (P.act x z)).mpr ⟨x, rfl⟩]; exact hz
  let r : C(↥VV, S) := ⟨fun z => g.q ⟨P.p z.1, z.2.2.choose⟩, by fun_prop⟩
  have hr : ∀ z : ↥VV, r z ∈ U := fun z => z.2.2.choose_spec
  have hT := IsTr.part r hτS (fun _ => mem_univ _) (fun _ => 1)
  have hTe : ∀ (c : C(I, ℂ)) (hc : ∀ t, c t ∈ VV) (c' : C(I, ↥g.Fm)), (∀ t, (c' t).1 = P.p (c t)) →
      (if hγ : ∀ t, c t ∈ VV then τS (r.comp ⟨fun t => ⟨c t, hγ t⟩, by fun_prop⟩) else 1) =
        τS (g.q.comp c') := by
    intro c hc c' hc'
    rw [dif_pos hc]
    congr 1
    ext t
    exact congrArg g.q (Subtype.ext (hc' t).symm)
  have hηV : ∀ t, η t ∈ VV := fun t => by
    change P.p (η t) ∈ g.Us U
    rw [hη t]
    exact ⟨hγ'o t, (γ' t).2, hsU s0 le_rfl t⟩
  have hfin := P.pd.loops hVo hVi hT ?_ η (by rintro _ ⟨t, rfl⟩; exact hηV t) hη1
  · rw [← hTe η hηV γ' fun t => (hη t).symm]; exact hfin
  · intro c hc hcV hcF
    obtain ⟨Φ, hΦ1, hΦ2, hΦ3, -, -⟩ := P.pd.disc_norm hc hcF hVo hcV
    have hcV' : ∀ t, c t ∈ VV := fun t => hcV (mem_range_self t)
    let c' : C(I, ↥g.Fm) := ⟨fun t => ⟨P.p (c t), (hcV' t).2.choose⟩, by fun_prop⟩
    refine (hTe c hcV' c' fun t => rfl).trans ?_
    refine hHD (P.p.comp Φ) (P.po.comp Φ.isOpenMap) ?_ ?_ c' ?_ ?_
    · intro x hx y hy e
      exact Φ.injective (P.inj hΦ2 (mem_image_of_mem _ hx) (mem_image_of_mem _ hy) e)
    · exact fun w h1 h2 => (hΦ3 w h1 h2).1
    · intro t; exact congrArg P.p (hΦ1 t).symm
    · exact fun t => (hcV' t).2.choose_spec
end Gl
end g10
section g11
theorem ext_homeo (A : C(ℂ, ℂ)) (hA : InjOn A (closedBall 0 1)) (hAo : IsOpen (A '' ball 0 1)) :
    ∃ H : ℂ ≃ₜ ℂ, ∀ z, ‖z‖ ≤ 1 → H z = A z := by
  have hAi : ∀ {z z' : ℂ}, ‖z‖ ≤ 1 → ‖z'‖ ≤ 1 → A z = A z' → z = z' := fun h1 h2 e =>
    hA (mem_closedBall_zero_iff.mpr h1) (mem_closedBall_zero_iff.mpr h2) e
  have hc : JC (A.comp circ) := ⟨congrArg A jc_circ.1, fun s t e =>
    jc_circ.2 s t (hAi (norm_circ _).le (norm_circ _).le e)⟩
  obtain ⟨Ψ, hΨ⟩ := sch hc
  have hΨ1 : ∀ u, ‖u‖ = 1 → Ψ u = A u := fun u hu => by
    obtain ⟨t, rfl⟩ := exists_circ hu; exact hΨ t
  have hins : Ψ '' ball 0 1 = A '' ball 0 1 := by
    rw [← image_ins hc Ψ hΨ]
    refine ins_eq hc.jp (B' := (A '' closedBall 0 1)ᶜ) hAo
      ((isCompact_closedBall 0 1).image A.continuous).isClosed.isOpen_compl ?_ ?_
      ((convex_ball (0 : ℂ) 1).isPreconnected.image _ A.continuous.continuousOn) ?_
      ⟨A 0, mem_image_of_mem _ (mem_ball_self one_pos)⟩
    · exact Set.disjoint_left.mpr fun x hx h => h (image_mono ball_subset_closedBall hx)
    · ext w
      simp only [mem_compl_iff, mem_union]
      constructor
      · intro h
        by_cases hw : w ∈ A '' closedBall 0 1
        · obtain ⟨z, hz, rfl⟩ := hw
          refine Or.inl ⟨z, mem_ball_zero_iff.mpr (lt_of_le_of_ne (mem_closedBall_zero_iff.mp hz)
            fun h1 => h ?_), rfl⟩
          obtain ⟨t, rfl⟩ := exists_circ h1
          exact ⟨t, rfl⟩
        · exact Or.inr hw
      · rintro (⟨z, hz, rfl⟩ | h) ⟨t, ht⟩
        · have hz' := mem_ball_zero_iff.mp hz
          rw [← hAi (norm_circ t).le hz'.le ht, norm_circ] at hz'; exact lt_irrefl _ hz'
        · exact h ⟨circ t, mem_closedBall_zero_iff.mpr (norm_circ t).le, ht⟩
    · exact ((isCompact_closedBall (0 : ℂ) 1).image A.continuous).isBounded.subset
        (image_mono ball_subset_closedBall)
  have hAin : ∀ z, ‖z‖ ≤ 1 → ‖Ψ.symm (A z)‖ ≤ 1 := fun z hz => by
    rcases lt_or_eq_of_le hz with h | h
    · obtain ⟨w, hw, e⟩ := hins.symm.subset (mem_image_of_mem _ (mem_ball_zero_iff.mpr h))
      rw [← e, Ψ.symm_apply_apply]; exact (mem_ball_zero_iff.mp hw).le
    · rw [← hΨ1 z h, Ψ.symm_apply_apply]; exact hz
  let C : Bool → Set ℂ := fun b => bif b then {z | 1 ≤ ‖z‖} else {z | ‖z‖ ≤ 1}
  obtain ⟨E, hE⟩ := glueFin C (by
      rintro (_ | _)
      · exact isClosed_le (by fun_prop) continuous_const
      · exact isClosed_le continuous_const (by fun_prop))
    (fun p => (le_total ‖p‖ 1).elim (fun h => ⟨false, h⟩) fun h => ⟨true, h⟩)
    (fun b => match b with
      | false => ⟨fun z : ↥(C false) => Ψ.symm (A z.1), by fun_prop⟩
      | true => ⟨fun z : ↥(C true) => z.1, by fun_prop⟩) (by
      have key : ∀ z, ‖z‖ = 1 → Ψ.symm (A z) = z := fun z hz => by rw [← hΨ1 z hz, Ψ.symm_apply_apply]
      rintro (_ | _) (_ | _) p h1 h2
      · rfl
      · exact key p (le_antisymm h1 h2)
      · exact (key p (le_antisymm h2 h1)).symm
      · rfl)
  have h1 : ∀ z, ‖z‖ ≤ 1 → E z = Ψ.symm (A z) := fun z hz => hE false z hz
  have h2 : ∀ z, 1 ≤ ‖z‖ → E z = z := fun z hz => hE true z hz
  have hEi : Function.Injective E := by
    have k : ∀ z w, ‖z‖ ≤ 1 → 1 < ‖w‖ → E z ≠ E w := fun z w hz hw e => by
      have := hAin z hz
      rw [← h1 z hz, e, h2 w hw.le] at this; linarith
    intro z w e
    rcases le_or_gt ‖z‖ 1 with hz | hz <;> rcases le_or_gt ‖w‖ 1 with hw | hw
    · rw [h1 z hz, h1 w hw] at e; exact hAi hz hw (Ψ.symm.injective e)
    · exact absurd e (k z w hz hw)
    · exact absurd e.symm (k w z hw hz)
    · rwa [h2 z hz.le, h2 w hw.le] at e
  have hEs : Function.Surjective E := fun w => by
    rcases lt_or_ge ‖w‖ 1 with hw | hw
    · obtain ⟨z, hz, e⟩ := hins.subset (mem_image_of_mem _ (mem_ball_zero_iff.mpr hw))
      exact ⟨z, by rw [h1 z (mem_ball_zero_iff.mp hz).le, e, Ψ.symm_apply_apply]⟩
    · exact ⟨w, h2 w hw⟩
  have hEc : IsClosedMap E := fun D hD => by
    have : E '' D = E '' (D ∩ closedBall 0 1) ∪ (D ∩ {z | 1 ≤ ‖z‖}) := by
      ext w
      constructor
      · rintro ⟨z, hz, rfl⟩
        rcases le_total ‖z‖ 1 with h | h
        · exact Or.inl ⟨z, ⟨hz, mem_closedBall_zero_iff.mpr h⟩, rfl⟩
        · exact Or.inr (by rw [h2 z h]; exact ⟨hz, h⟩)
      · rintro (⟨z, hz, rfl⟩ | ⟨h, h'⟩)
        · exact ⟨z, hz.1, rfl⟩
        · exact ⟨w, h, h2 w h'⟩
    rw [this]
    exact (((isCompact_closedBall 0 1).inter_left hD).image E.continuous).isClosed.union
      (hD.inter (isClosed_le continuous_const (by fun_prop)))
  have hEh := isHomeomorph_iff_continuous_isClosedMap_bijective.mpr ⟨E.continuous, hEc, hEi, hEs⟩
  refine ⟨(hEh.homeomorph E).trans Ψ, fun z hz => ?_⟩
  change Ψ (E z) = _
  rw [h1 z hz, Ψ.apply_symm_apply]
variable {G : Type} [Group G]
def cj (H : ℂ ≃ₜ ℂ) (act : G →* (ℂ ≃ₜ ℂ)) : G →* (ℂ ≃ₜ ℂ) where
  toFun g := H.trans ((act g).trans H.symm)
  map_one' := by ext z; simp
  map_mul' x y := by ext z; simp
theorem cj_apply (H : ℂ ≃ₜ ℂ) (act : G →* (ℂ ≃ₜ ℂ)) (x : G) (z : ℂ) :
    H (cj H act x z) = act x (H z) := H.apply_symm_apply _
theorem PD.cj {act : G →* (ℂ ≃ₜ ℂ)} (h : PD act) (H : ℂ ≃ₜ ℂ) : PD (Tr.cj H act) where
  fin K hK := (h.fin (H '' K) (hK.image H.continuous)).subset (by
    rintro x ⟨_, ⟨z, hz, rfl⟩, hw⟩
    exact ⟨_, mem_image_of_mem _ (mem_image_of_mem _ hz), by
      rw [← cj_apply]; exact mem_image_of_mem _ hw⟩)
  tf := h.tf
namespace Gl
variable {Sg S : Type} [TopologicalSpace Sg] [TopologicalSpace S] {H0 : Type} [Group H0]
variable {k : ℕ} (g : Gl Sg S k) [CompactSpace Sg] [T2Space Sg] [T2Space S]
omit [CompactSpace Sg] [T2Space Sg] [T2Space S] in
theorem straight {τ0 : C(I, Sg) → H0} (P : PCh Sg τ0) (j : Fin k × Bool)
    (h : ∀ z, ‖z‖ ≤ 2 → g.a j z ∈ range P.p) : ∃ H : ℂ ≃ₜ ℂ, ∀ z, ‖z‖ ≤ 2 → P.p (H z) = g.a j z := by
  obtain ⟨z0, hz0⟩ := h 0 (by simp)
  obtain ⟨A, -, hA⟩ := P.lift ⟨fun z => g.a j (rt2 z).1, (g.a j).continuous.comp
    (continuous_subtype_val.comp rt2.continuous)⟩ (by
      rintro _ ⟨z, rfl⟩; exact h _ (rt2_le z)) z0 (by
      rw [hz0]; exact congrArg (g.a j) (rt2_eq (by simp)).symm)
  have hA2 : ∀ z, ‖z‖ ≤ 2 → P.p (A z) = g.a j z := fun z hz =>
    (hA z).trans (congrArg (g.a j) (rt2_eq hz))
  have hAi : ∀ {z w : ℂ}, ‖z‖ ≤ 2 → ‖w‖ ≤ 2 → A z = A w → z = w := fun hz hw e =>
    (g.a_inj _ _ _ _ hz hw (by rw [← hA2 _ hz, ← hA2 _ hw, e])).2
  have hAo : IsOpen (A '' ball 0 2) := by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨O, hO, hO1, -, -, hO2⟩ := P.pd.exists_nhd (isCompact_singleton (x := A w))
      (fun x hx => Set.disjoint_left.mpr (by
        rintro _ ⟨z, hz, rfl⟩ hz'
        rw [mem_singleton_iff] at hz hz'
        rw [hz] at hz'; exact hx (P.free x _ hz'))) isOpen_univ (subset_univ _)
    have h1 := (g.a_open j (ball 0 2 ∩ A ⁻¹' O) (isOpen_ball.inter (hO.preimage A.continuous))
      inter_subset_left).preimage P.p.continuous
    have hw2 := (mem_ball_zero_iff.mp hw).le
    refine Filter.mem_of_superset ((h1.inter hO).mem_nhds ⟨⟨w, ⟨hw, hO1 rfl⟩, (hA2 w hw2).symm⟩,
      hO1 rfl⟩) ?_
    rintro z ⟨⟨v, ⟨hv, hv'⟩, e⟩, hz⟩
    exact ⟨v, hv, P.inj hO2 hv' hz ((hA2 v (mem_ball_zero_iff.mp hv).le).trans e)⟩
  have h2 : (2 : ℂ) ≠ 0 := two_ne_zero
  have hn2 : ∀ z : ℂ, ‖(2 : ℂ) * z‖ = 2 * ‖z‖ := fun z => by rw [norm_mul]; norm_num
  obtain ⟨H, hH⟩ := ext_homeo (A.comp ⟨fun z => 2 * z, by fun_prop⟩) (fun z hz w hw e => by
      rw [mem_closedBall_zero_iff] at hz hw
      exact mul_left_cancel₀ h2 (hAi (by rw [hn2]; linarith) (by rw [hn2]; linarith) e)) (by
      have : (A.comp ⟨fun z => 2 * z, by fun_prop⟩) '' ball 0 1 = A '' ball 0 2 := by
        ext x
        constructor
        · rintro ⟨z, hz, rfl⟩
          exact ⟨2 * z, by rw [mem_ball_zero_iff, hn2]; linarith [mem_ball_zero_iff.mp hz], rfl⟩
        · rintro ⟨z, hz, rfl⟩
          refine ⟨2⁻¹ * z, ?_, congrArg A (mul_inv_cancel_left₀ h2 z)⟩
          rw [mem_ball_zero_iff, norm_mul]; norm_num; linarith [mem_ball_zero_iff.mp hz]
      rw [this]; exact hAo)
  refine ⟨(Homeomorph.mulLeft₀ (2 : ℂ)⁻¹ (inv_ne_zero h2)).trans H, fun z hz => ?_⟩
  change P.p (H (2⁻¹ * z)) = _
  rw [hH _ (by rw [norm_mul]; norm_num; linarith)]
  change P.p (A (2 * (2⁻¹ * z))) = _
  rw [mul_inv_cancel_left₀ h2, hA2 z hz]
omit [CompactSpace Sg] [T2Space S] in
theorem nwS {U : Set S} (hU : IsOpen U)
    (hnorm : ∀ j z (h : 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 2) (r : ℝ) (h' : 1 ≤ ‖(r : ℂ) * z‖ ∧ ‖(r : ℂ) * z‖ ≤ 2),
      0 < r → g.q (g.pt j z h) ∈ U → g.q (g.pt j (r * z) h') ∈ U)
    {τ0 : C(I, Sg) → H0} (hτ0 : IsTr univ τ0) (hP : Plan Sg τ0) {m : ℕ} (i : Fin k) (b : Bool)
    (γ : C(I, ↥g.Fm)) {u u' : ℂ} (hu : ‖u‖ = 1) (hu' : ‖u'‖ = 1) (hγ : ∀ t, g.q (γ t) ∈ U)
    (h0 : (γ 0).1 = g.a (i, b) u) (h1 : (γ 1).1 = g.a (i, b) u')
    (hτ : τ0 (g.vl.comp γ) = τ0 ((g.a (i, b)).comp (sg u u'))) (K : Fin (m + 1) → Set ℂ)
    (hKc : ∀ r, IsCompact (K r)) (hKp : ∀ r, IsPreconnected (K r)) (hKs : ∀ r, K r ⊆ sphere 0 1)
    (hKU : ∀ w (h : 1 ≤ ‖w‖ ∧ ‖w‖ ≤ 2), ‖w‖ = 1 → g.q (g.pt (i, b) w h) ∈ U → ∃ r, w ∈ K r)
    (hno : ∀ r, u ∈ K r → u' ∉ K r) :
    ∃ (φ : C(ℂ, Sg)) (b' : Bool), IsOpenMap φ ∧ InjOn φ (closedBall 0 2) ∧
      (∀ w, 1 / 2 ≤ ‖w‖ → ‖w‖ ≤ 2 → φ w ∈ g.Fo) ∧ (∃ w, ‖w‖ ≤ 2 ∧ φ w = g.a (i, b') 0) ∧
      (∀ w, ‖w‖ ≤ 2 → φ w ≠ g.a (i, !b') 0) ∧ ∃ K' : Fin m → Set ℂ,
      (∀ r, IsCompact (K' r) ∧ IsPreconnected (K' r) ∧ K' r ⊆ sphere 0 1) ∧
      (∀ w, ‖w‖ = 1 → ∀ h, g.q ⟨φ w, h⟩ ∈ U → ∃ r, w ∈ K' r) ∧
      ∀ r, ∀ w ∈ K' r, (∀ h, g.q ⟨φ w, h⟩ ∈ U) ∨ ∃ (ρ : ℝ) (v : ℂ), 1 ≤ ρ ∧ ρ ≤ 2 ∧ (∃ r, v ∈ K r) ∧
        φ w = g.a (i, b) (ρ * v) := by
  classical
  set j : Fin k × Bool := (i, b) with hj
  have hjj : (i, !b) ≠ j := fun h => by
    have := congrArg Prod.snd h
    simp [j] at this
  have hu1 : ∀ {w : ℂ}, ‖w‖ = 1 → 1 ≤ ‖w‖ ∧ ‖w‖ ≤ 2 := fun h => ⟨h.ge, by linarith⟩
  have g0 : γ 0 = g.pt j u (hu1 hu) := Subtype.ext h0
  have g1 : γ 1 = g.pt j u' (hu1 hu') := Subtype.ext h1
  obtain ⟨r0, hr0⟩ := hKU u (hu1 hu) hu (g0 ▸ hγ 0)
  obtain ⟨r1, hr1⟩ := hKU u' (hu1 hu') hu' (g1 ▸ hγ 1)
  have hne : u ≠ u' := fun h => hno r0 hr0 (h ▸ hr0)
  obtain ⟨f, hf0, hfo, hfr⟩ := g.push
  have hfU : ∀ s y, g.q y ∈ U → g.q (f (s, y)) ∈ U := by
    intro s y hy
    by_cases h : ∃ l, y ∈ g.nb l
    · obtain ⟨l, z, hz, e⟩ := h
      have hy' : y = g.pt l z ⟨g.nb_ge e, hz.le⟩ := Subtype.ext e
      obtain ⟨r, h', hr, e2, -⟩ := hfr s l z ⟨g.nb_ge e, hz.le⟩
      rw [hy', e2]; exact hnorm l z _ r h' hr (hy' ▸ hy)
    · push Not at h
      rwa [hfo s y h]
  have hfc : ∀ (s : I) w (hw : ‖w‖ = 1), (f (s, g.pt j w (hu1 hw))).1 = g.a j (((1 + s / 2 : ℝ) : ℂ) * w) := by
    intro s w hw
    obtain ⟨r, h', hr, e2, e3⟩ := hfr s j w (hu1 hw)
    rw [nrm hr.le hw, hw, max_eq_right (by linarith [s.2.1])] at e3
    rw [e2, ← e3]; rfl
  let γ' : C(I, ↥g.Fm) := ⟨fun t => f (1, γ t), by fun_prop⟩
  have hγ'r : ∀ t l z, ‖z‖ < 3 / 2 → g.a l z ≠ (γ' t).1 := by
    intro t l z hz e
    have hy : γ' t = f (1, γ t) := rfl
    by_cases h : ∃ l', γ t ∈ g.nb l'
    · obtain ⟨l', w, hw, e'⟩ := h
      have h3 : γ t = g.pt l' w ⟨g.nb_ge e', hw.le⟩ := Subtype.ext e'
      obtain ⟨r, h', -, e2, e3⟩ := hfr 1 l' w ⟨g.nb_ge e', hw.le⟩
      rw [hy, h3, e2] at e
      have := (g.a_inj _ _ _ _ (by linarith) h'.2 e).2
      rw [this, e3, Icc.coe_one] at hz
      linarith [le_max_right ‖w‖ (1 + (1 : ℝ) / 2)]
    · push Not at h
      rw [hy, hfo 1 _ h] at e
      exact h l ⟨z, by linarith, e.symm⟩
  have hγ'F : ∀ t, (γ' t).1 ∈ g.Fo := fun t l z hz => hγ'r t l z (by linarith)
  set c3 : ℂ := ((3 / 2 : ℝ) : ℂ) with hc3
  have h3 : ((1 + ((1 : I) : ℝ) / 2 : ℝ) : ℂ) = c3 := by rw [hc3, Icc.coe_one]; norm_num
  have g0' : (γ' 0).1 = g.a j (c3 * u) := by
    change (f (1, γ 0)).1 = _; rw [g0, hfc 1 u hu, h3]
  have g1' : (γ' 1).1 = g.a j (c3 * u') := by
    change (f (1, γ 1)).1 = _; rw [g1, hfc 1 u' hu', h3]
  let θ : ℂ → H0 := fun z => τ0 ((g.a j).comp (sg 0 z))
  have hθ : ∀ ζ : C(I, ℂ), τ0 ((g.a j).comp ζ) = (θ (ζ 0))⁻¹ * θ (ζ 1) := fun ζ =>
    star_pot (O := univ) (hτ0.comp (g.a j)) (mem_univ 0) (convex_univ.starConvex (mem_univ 0)) ζ
      (subset_univ _)
  have hτ' : τ0 (g.vl.comp γ') = (θ (c3 * u))⁻¹ * θ (c3 * u') := by
    let F : C(I × I, ↥g.Fm) := ⟨fun p => f (p.1, γ p.2), by fun_prop⟩
    have h := (hτ0.comp g.vl).square F (subset_univ _)
    have e0 : side₁ F 0 = γ := by ext t; change (f (0, γ t)).1 = _; rw [hf0]
    have e1 : side₁ F 1 = γ' := rfl
    let ry : ℂ → C(I, ℂ) := fun w => ⟨fun s => ((1 + s / 2 : ℝ) : ℂ) * w, by fun_prop⟩
    have e2 : g.vl.comp (side₂ F 0) = (g.a j).comp (ry u) := by
      ext s; change (f (s, γ 0)).1 = _; rw [g0, hfc s u hu]; rfl
    have e3 : g.vl.comp (side₂ F 1) = (g.a j).comp (ry u') := by
      ext s; change (f (s, γ 1)).1 = _; rw [g1, hfc s u' hu']; rfl
    have ry0 : ∀ w, ry w 0 = w := fun w => by change ((1 + ((0 : I) : ℝ) / 2 : ℝ) : ℂ) * w = w; simp
    have ry1 : ∀ w, ry w 1 = c3 * w := fun w => by
      change ((1 + ((1 : I) : ℝ) / 2 : ℝ) : ℂ) * w = _; rw [h3]
    rw [e0, e1, e2, e3, hτ, hθ, hθ, hθ, ry0, ry0, ry1, ry1, sg_zero, sg_one] at h
    have h4 : (θ u)⁻¹ * θ u' * ((θ u')⁻¹ * θ (c3 * u')) = (θ u)⁻¹ * θ (c3 * u') := by group
    rw [h4, mul_assoc] at h
    have h5 := mul_left_cancel h
    rw [h5]; group
  obtain ⟨P, hPx, hPγ⟩ := hP (g.a j 0) (g.a (i, !b) 0) (fun e =>
    hjj (g.a_inj _ _ _ _ (by simp) (by simp) e).1.symm)
  have hPa : ∀ z, ‖z‖ ≤ 2 → g.a j z ∈ range P.p := by
    intro z hz
    refine hPγ ((g.a j).comp (sg 0 z)) (by simpa using hPx) (fun t e => ?_) ⟨1, by simp⟩
    have hz' : ‖sg 0 z t‖ ≤ 2 := by
      rw [sg_apply, sub_zero, zero_add, norm_smul, Real.norm_of_nonneg t.2.1]
      nlinarith [t.2.1, t.2.2, norm_nonneg z]
    exact hjj (g.a_inj _ _ _ _ hz' (by simp) e).1.symm
  obtain ⟨H, hH⟩ := g.straight P j hPa
  have hn3 : ∀ {w : ℂ}, ‖w‖ = 1 → ‖c3 * w‖ = 3 / 2 := fun hw => nrm (by norm_num) hw
  have hstart : P.p (H (c3 * u)) = (γ' 0).1 := by rw [hH _ (by rw [hn3 hu]; norm_num), g0']
  obtain ⟨η, hη0, hη⟩ := P.plift (g.vl.comp γ') (hPγ _ ⟨_, hstart⟩ fun t e =>
    (γ' t).2 _ 0 (by simp) e.symm) _ hstart
  have hη1 : η 1 = H (c3 * u') := by
    have hsn : ∀ t, ‖sg (c3 * u) (c3 * u') t‖ ≤ 2 := fun t => mem_closedBall_zero_iff.mp
      (sg_mem (convex_closedBall (0 : ℂ) 2) (mem_closedBall_zero_iff.mpr (by rw [hn3 hu]; norm_num))
        (mem_closedBall_zero_iff.mpr (by rw [hn3 hu']; norm_num)) (mem_range_self t))
    have e : P.p.comp ((H : C(ℂ, ℂ)).comp (sg (c3 * u) (c3 * u'))) =
        (g.a j).comp (sg (c3 * u) (c3 * u')) := by
      ext t; exact hH _ (hsn t)
    refine (P.mono η ((H : C(ℂ, ℂ)).comp (sg (c3 * u) (c3 * u'))) ?_ ?_ ?_).trans ?_
    · rw [hη0]; change _ = H (sg _ _ 0); rw [sg_zero]
    · rw [hη]
      change (γ' 1).1 = P.p (H (sg _ _ 1))
      rw [sg_one, hH _ (by rw [hn3 hu']; norm_num), g1']
    · rw [e, hθ, sg_zero, sg_one, ← hτ']
      congr 1; ext t; exact hη t
    · change H (sg _ _ 1) = _; rw [sg_one]
  let γt : C(I, ℂ) := ⟨fun t => H.symm (η t), by fun_prop⟩
  have hγt : ∀ t, P.p (H (γt t)) = (γ' t).1 := fun t => by
    change P.p (H (H.symm (η t))) = _
    rw [H.apply_symm_apply, hη t]; rfl
  let act' := cj H P.act
  have hpd : PD act' := P.pd.cj H
  let p' : C(ℂ, Sg) := P.p.comp H
  have hp'o : IsOpenMap p' := P.po.comp H.isOpenMap
  have hp'a : ∀ z, ‖z‖ ≤ 2 → p' z = g.a j z := hH
  have hp'i : ∀ x z, p' (act' x z) = p' z := fun x z => by
    change P.p (H (cj H P.act x z)) = P.p (H z)
    rw [cj_apply]; exact ((P.pe _ _).mpr ⟨x, rfl⟩).symm
  have hp'e : ∀ z w, p' z = p' w → ∃ x, act' x z = w := fun z w e => by
    obtain ⟨x, hx⟩ := (P.pe _ _).mp e
    exact ⟨x, H.injective ((cj_apply H P.act x z).trans hx)⟩
  have hinj : ∀ {K : Set ℂ}, Fr act' K → InjOn p' K := by
    intro K h z hz w hw e
    obtain ⟨x, hx⟩ := hp'e z w e
    by_cases h1 : x = 1
    · rw [h1, map_one] at hx; exact hx
    · exact absurd hw (Set.disjoint_left.mp (h x h1) ⟨z, hz, hx⟩)
  let VV : Set ℂ := p' ⁻¹' g.Us U
  have hVo : IsOpen VV := (g.Us_open hU).preimage p'.continuous
  have hVq : ∀ z ∈ VV, ∀ h, g.q ⟨p' z, h⟩ ∈ U := fun z hz h => hz.2.choose_spec
  have hD : Fr act' (closedBall 0 2) := by
    intro x hx
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨z, hz, rfl⟩ hw
    rw [mem_closedBall_zero_iff] at hz hw
    have e := hp'i x z
    rw [hp'a _ hw, hp'a _ hz] at e
    have e2 := (g.a_inj _ _ _ _ hw hz e).2
    exact hx (P.free x (H z) (by rw [← cj_apply]; exact congrArg H e2))
  have hrU : ∀ w, ‖w‖ = 1 → ∀ (h : 1 ≤ ‖w‖ ∧ ‖w‖ ≤ 2), g.q (g.pt j w h) ∈ U →
      ∀ r : ℝ, 1 < r → r ≤ 2 → (r : ℂ) * w ∈ VV := by
    intro w hw h hwU r hr hr2
    have hn : ‖(r : ℂ) * w‖ = r := nrm (by linarith) hw
    have hm : 1 ≤ ‖(r : ℂ) * w‖ ∧ ‖(r : ℂ) * w‖ ≤ 2 := by rw [hn]; exact ⟨hr.le, hr2⟩
    change p' _ ∈ g.Us U
    rw [hp'a _ hm.2]
    refine ⟨fun l z hz e => ?_, g.mem_Fm hm.1 hm.2, hnorm j w h r hm (by linarith) hwU⟩
    have := (g.a_inj _ _ _ _ (by linarith) hm.2 e).2
    rw [this, hn] at hz; linarith
  let X : Set ℂ := p' ⁻¹' (g.a (i, !b) '' closedBall 0 1)
  obtain ⟨Θ⟩ : Nonempty (Circle ≃ₜ ↥(sphere (0 : ℂ) 1)) := range_circ ▸ jc_homeo jc_circ
  obtain ⟨a1, a2, ⟨ha1, hi1⟩, ⟨ha2, hi2⟩, e1, e2, e3, e4, hun, hme⟩ :=
    PaperLib.GraphMinor.Surface.exists_two_arcs Θ (mem_sphere_zero_iff_norm.mpr hu)
      (mem_sphere_zero_iff_norm.mpr hu') hne
  let b1 : C(I, ℂ) := ⟨a1, ha1⟩
  let b2 : C(I, ℂ) := ⟨a2, ha2⟩
  have b10 : b1 0 = u := e1
  have b11 : b1 1 = u' := e2
  have b20 : b2 0 = u := e3
  have b21 : b2 1 = u' := e4
  obtain ⟨r, ts, b₁, c, hr1', -, hr3, hs0, hs1, htV, hb₁, hc, hcr, hcF, hcase⟩ :=
    hpd.wave hVo (fun x z hz => by change p' (act' x z) ∈ g.Us U; rw [hp'i]; exact hz) (fun z hz hzV => by
      have : p' z ∈ g.Fo := hzV.1
      rw [hp'a z (by linarith)] at this; exact this j z hz rfl) hD (X := X) (fun z hz => by
      by_contra h
      obtain ⟨w, hw, e⟩ := hz
      rw [hp'a z (not_lt.mp h)] at e
      exact hjj (g.a_inj _ _ _ _ (by linarith [mem_closedBall_zero_iff.mp hw]) (not_lt.mp h) e).1)
      (b := b1) (b' := b2) hi1 hi2 (b20.trans b10.symm) (b21.trans b11.symm) hun hme
      (by rw [b10]; exact hrU u hu _ (g0 ▸ hγ 0)) (by rw [b11]; exact hrU u' hu' _ (g1 ▸ hγ 1)) γt (by
        rintro _ ⟨t, rfl⟩
        change p' (γt t) ∈ g.Us U
        rw [show p' (γt t) = (γ' t).1 from hγt t]
        exact ⟨hγ'F t, (γ' t).2, hfU 1 _ (hγ t)⟩) (fun t => by
        by_contra h
        rw [not_le] at h
        exact hγ'r t j _ h ((hp'a _ (by linarith)).symm.trans (hγt t))) (by
        change H.symm (η 0) = _; rw [hη0, H.symm_apply_apply, b10]) (by
        change H.symm (η 1) = _; rw [hη1, H.symm_apply_apply, b11]) one_pos
  have hb₁n : ∀ t, ‖b₁ t‖ = 1 := fun t => mem_sphere_zero_iff_norm.mp (by
    rw [← hun]; rcases hb₁ with rfl | rfl
    · exact Or.inl ⟨t, rfl⟩
    · exact Or.inr ⟨t, rfl⟩)
  let WW : Set ℂ := p' ⁻¹' g.Fo
  have hcW : range c ⊆ WW := by
    rw [hcr]
    rintro z (hz | ⟨t, rfl⟩)
    · exact (htV hz).1
    · intro l z hz e
      have hn : ‖smc r b₁ t‖ = r := nrm (by linarith) (hb₁n t)
      rw [hp'a _ (by rw [hn]; linarith)] at e
      have := (g.a_inj _ _ _ _ (by linarith) (by rw [hn]; linarith) e).2
      rw [this, hn] at hz; linarith
  obtain ⟨Φ, hΦ1, hΦ2, hΦ3, hΦ4, hΦ5⟩ := hpd.disc_norm hc hcF (g.Fo_open.preimage p'.continuous) hcW
  let φ : C(ℂ, Sg) := p'.comp Φ
  have hφo : IsOpenMap φ := hp'o.comp Φ.isOpenMap
  have hKun : ∃ K' : Fin m → Set ℂ, (∀ i, IsCompact (K' i) ∧ IsPreconnected (K' i)) ∧
      ⋃ i, K' i = range ts ∪ (fun w => (r : ℂ) * w) '' (range b₁ ∩ ⋃ i, K i) := by
    rcases hb₁ with rfl | rfl
    · exact arcs_cx K hKc hKp hKs (b := b1) (b' := b2) hun hme (by rw [b10]; exact hr0) (by rw [b11]; exact hr1)
        (by rw [b10, b11]; exact hno) r ts hs0 hs1
    · exact arcs_cx K hKc hKp hKs (b := b2) (b' := b1) (by rw [union_comm]; exact hun)
        (fun s t h => (hme t s h.symm).imp And.symm And.symm) (by rw [b20]; exact hr0)
        (by rw [b21]; exact hr1) (by rw [b20, b21]; exact hno) r ts
        (by rw [hs0, b10, b20]) (by rw [hs1, b11, b21])
  obtain ⟨K1, hK1, hK1u⟩ := hKun
  have hcsph : ∀ z ∈ range c, ‖Φ.symm z‖ = 1 := by
    rintro _ ⟨t, rfl⟩; rw [← hΦ1 t, Φ.symm_apply_apply, norm_circ]
  have hK1c : ⋃ i, K1 i ⊆ range c := by
    rw [hK1u, hcr]
    refine union_subset_union_right _ ?_
    rw [range_smc]; exact image_mono inter_subset_left
  have hcase' : ∃ b' : Bool, (∃ w, ‖w‖ ≤ 2 ∧ φ w = g.a (i, b') 0) ∧
      ∀ w, ‖w‖ ≤ 2 → φ w ≠ g.a (i, !b') 0 := by
    have hann : ∀ l z w, ‖z‖ ≤ 1 → 1 ≤ ‖w‖ → ‖w‖ ≤ 2 → φ w ≠ g.a l z := fun l z w hz h1 h2 e =>
      hΦ3 w (by linarith) h2 l z hz e.symm
    rcases hcase with ⟨hin, hX⟩ | ⟨hin, hX⟩
    · refine ⟨b, ?_, fun w hw e => ?_⟩
      · have h5 := hin (mem_closedBall_self zero_le_one)
        rw [hΦ5] at h5
        obtain ⟨w, hw, e⟩ := h5
        refine ⟨w, by linarith [mem_ball_zero_iff.mp hw], ?_⟩
        change p' (Φ w) = _; rw [e, hp'a 0 (by simp)]
      · rcases le_total ‖w‖ 1 with h1 | h1
        · exact Set.disjoint_left.mp hX (show Φ w ∈ X from ⟨0, mem_closedBall_self zero_le_one, e.symm⟩)
            (by rw [hΦ4]; exact mem_image_of_mem _ (mem_closedBall_zero_iff.mpr h1))
        · exact hann _ 0 w (by simp) h1 hw e
    · refine ⟨!b, ?_, fun w hw e => ?_⟩
      · have o1 : IsOpen (φ '' ball 0 1) := hφo _ isOpen_ball
        have o2 : IsOpen (φ '' closedBall 0 1)ᶜ :=
          ((isCompact_closedBall 0 1).image φ.continuous).isClosed.isOpen_compl
        have c1 : IsPreconnected (g.a (i, !b) '' closedBall 0 1) :=
          (convex_closedBall (0 : ℂ) 1).isPreconnected.image _ (g.a (i, !b)).continuous.continuousOn
        have c2 : g.a (i, !b) '' closedBall 0 1 ⊆ φ '' ball 0 1 ∪ (φ '' closedBall 0 1)ᶜ := by
          rintro _ ⟨z, hz, rfl⟩
          by_cases h : g.a (i, !b) z ∈ φ '' closedBall 0 1
          · obtain ⟨w, hw, e⟩ := h
            rw [mem_closedBall_zero_iff] at hw hz
            exact Or.inl ⟨w, mem_ball_zero_iff.mpr (not_le.mp fun h =>
              hann _ z w hz h (by linarith) e), e⟩
          · exact Or.inr h
        obtain ⟨z, ⟨y, hy, e⟩, hz⟩ := hX
        rw [hΦ4] at hz
        obtain ⟨w, hw, rfl⟩ := hz
        have c3' : g.a (i, !b) y ∈ φ '' ball 0 1 := (c2 (mem_image_of_mem _ hy)).resolve_right
          fun h => h ⟨w, hw, e.symm⟩
        obtain ⟨w', hw', e'⟩ := c1.subset_left_of_subset_union o1 o2 (Set.disjoint_left.mpr
          fun x hx h => h (image_mono ball_subset_closedBall hx)) c2 ⟨_, mem_image_of_mem _ hy, c3'⟩
          (mem_image_of_mem _ (mem_closedBall_self zero_le_one))
        exact ⟨w', by linarith [mem_ball_zero_iff.mp hw'], e'⟩
      · rw [Bool.not_not] at e
        rcases le_total ‖w‖ 1 with h1 | h1
        · obtain ⟨x, hx⟩ := hp'e 0 (Φ w) (by rw [hp'a 0 (by simp)]; exact e.symm)
          refine Set.disjoint_left.mp (hin x) ⟨0, mem_closedBall_self zero_le_one, hx⟩ ?_
          rw [hΦ4]; exact mem_image_of_mem _ (mem_closedBall_zero_iff.mpr h1)
        · exact hann _ 0 w (by simp) h1 hw e
  obtain ⟨b', hb'1, hb'2⟩ := hcase'
  refine ⟨φ, b', hφo, fun x hx y hy e => Φ.injective (hinj hΦ2 (mem_image_of_mem _ hx)
    (mem_image_of_mem _ hy) e), hΦ3, hb'1, hb'2, fun l => Φ.symm '' K1 l, fun l => ⟨(hK1 l).1.image
    Φ.symm.continuous, (hK1 l).2.image _ Φ.symm.continuous.continuousOn, ?_⟩, ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact mem_sphere_zero_iff_norm.mpr (hcsph z (hK1c (mem_iUnion.mpr ⟨l, hz⟩)))
  · intro w hw h hwU
    suffices h6 : Φ w ∈ ⋃ i, K1 i by
      obtain ⟨l, hl⟩ := mem_iUnion.mp h6
      exact ⟨l, Φ w, hl, Φ.symm_apply_apply w⟩
    rw [hK1u]
    obtain ⟨t, rfl⟩ := exists_circ hw
    have h7 : Φ (circ t) ∈ range c := ⟨t, (hΦ1 t).symm⟩
    rw [hcr] at h7
    rcases h7 with h7 | ⟨t', h7⟩
    · exact Or.inl h7
    · refine Or.inr ⟨b₁ t', ⟨mem_range_self t', ?_⟩, h7⟩
      have hn : ‖smc r b₁ t'‖ = r := nrm (by linarith) (hb₁n t')
      have hm1 : 1 ≤ ‖smc r b₁ t'‖ ∧ ‖smc r b₁ t'‖ ≤ 2 := by rw [hn]; constructor <;> linarith
      have h8 : g.q (g.pt j (smc r b₁ t') hm1) ∈ U := by
        have : (⟨φ (circ t), h⟩ : ↥g.Fm) = g.pt j (smc r b₁ t') hm1 := Subtype.ext (by
          change p' (Φ (circ t)) = _; rw [← h7, hp'a _ hm1.2]; rfl)
        rwa [this] at hwU
      have hri : ((r⁻¹ : ℝ) : ℂ) * smc r b₁ t' = b₁ t' := by
        have hr0' : (r : ℂ) ≠ 0 := by exact_mod_cast (by linarith : r ≠ 0)
        rw [smc_apply]; push_cast; rw [inv_mul_cancel_left₀ hr0']
      have h9 := hnorm j _ hm1 r⁻¹ (by rw [hri]; exact hu1 (hb₁n t')) (by positivity) h8
      obtain ⟨l, hl⟩ := hKU (b₁ t') (hu1 (hb₁n t')) (hb₁n t') (by
        have : g.pt j (((r⁻¹ : ℝ) : ℂ) * smc r b₁ t') (by rw [hri]; exact hu1 (hb₁n t')) =
          g.pt j (b₁ t') (hu1 (hb₁n t')) := Subtype.ext (congrArg (g.a j) hri)
        rwa [this] at h9)
      exact mem_iUnion.mpr ⟨l, hl⟩
  · rintro l _ ⟨z, hz, rfl⟩
    have h6 : z ∈ ⋃ i, K1 i := mem_iUnion.mpr ⟨l, hz⟩
    have h7 : φ (Φ.symm z) = p' z := congrArg p' (Φ.apply_symm_apply z)
    rw [hK1u] at h6
    rcases h6 with h6 | ⟨v, ⟨⟨t, rfl⟩, hv⟩, rfl⟩
    · left
      intro h
      have h8 := hVq z (htV h6) (h7 ▸ h)
      have : (⟨φ (Φ.symm z), h⟩ : ↥g.Fm) = ⟨p' z, h7 ▸ h⟩ := Subtype.ext h7
      rwa [this]
    · right
      refine ⟨r, b₁ t, by linarith, by linarith, mem_iUnion.mp hv, ?_⟩
      rw [h7]; exact hp'a _ (by rw [nrm (by linarith) (hb₁n t)]; linarith)
end Gl
end g11
section g12
theorem circle_conn {K : Set ℂ} (hK : IsPreconnected K) {b b' : C(I, ℂ)}
    (hbi : Function.Injective b) (hbi' : Function.Injective b')
    (h0 : b' 0 = b 0) (h1 : b' 1 = b 1) (hKs : K ⊆ range b ∪ range b')
    (hm : ∀ s t, b s = b' t → (s = 0 ∧ t = 0) ∨ (s = 1 ∧ t = 1)) (k0 : b 0 ∈ K) (k1 : b 1 ∈ K) :
    range b ⊆ K ∨ range b' ⊆ K := by
  by_contra hcon
  rw [not_or, not_subset, not_subset] at hcon
  obtain ⟨⟨_, ⟨s, rfl⟩, hs⟩, ⟨_, ⟨s', rfl⟩, hs'⟩⟩ := hcon
  have hc : ∀ (b : C(I, ℂ)) (T : Set I), IsClosed T → IsClosed (b '' T) := fun b T hT =>
    (hT.isCompact.image b.continuous).isClosed
  obtain ⟨z, hzK, hz1, hz2⟩ := isPreconnected_closed_iff.mp hK (b '' Iic s ∪ b' '' Iic s')
    (b '' Ici s ∪ b' '' Ici s') ((hc _ _ isClosed_Iic).union (hc _ _ isClosed_Iic))
    ((hc _ _ isClosed_Ici).union (hc _ _ isClosed_Ici)) (fun z hz => by
      rcases hKs hz with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · rcases le_total t s with h | h
        · exact Or.inl (Or.inl ⟨t, h, rfl⟩)
        · exact Or.inr (Or.inl ⟨t, h, rfl⟩)
      · rcases le_total t s' with h | h
        · exact Or.inl (Or.inr ⟨t, h, rfl⟩)
        · exact Or.inr (Or.inr ⟨t, h, rfl⟩))
    ⟨b 0, k0, Or.inl ⟨0, unitInterval.nonneg s, rfl⟩⟩ ⟨b 1, k1, Or.inl ⟨1, unitInterval.le_one s, rfl⟩⟩
  have e0 : ∀ {x : I}, x ≤ 0 → x = 0 := fun h => le_antisymm h (unitInterval.nonneg _)
  have e1 : ∀ {x : I}, 1 ≤ x → x = 1 := fun h => le_antisymm (unitInterval.le_one _) h
  rcases hz1 with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩ <;> rcases hz2 with ⟨y, hy, e⟩ | ⟨y, hy, e⟩
  · have h3 : y = x := hbi e
    have h4 : x = s := le_antisymm hx (h3 ▸ (show s ≤ y from hy))
    exact hs (h4 ▸ hzK)
  · rcases hm _ _ e.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hs' (by rw [e0 hy, h0]; exact k0)
    · exact hs (by rw [e1 hx]; exact k1)
  · rcases hm _ _ e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hs (by rw [e0 hy]; exact k0)
    · exact hs' (by rw [e1 hx, h1]; exact k1)
  · have h3 : y = x := hbi' e
    have h4 : x = s' := le_antisymm hx (h3 ▸ (show s' ≤ y from hy))
    exact hs' (h4 ▸ hzK)
variable {Sg S V : Type} [TopologicalSpace Sg] [TopologicalSpace S] [TopologicalSpace V]
  {H0 HS : Type} [Group H0] [Group HS] {k : ℕ} [CompactSpace Sg] [T2Space Sg] [T2Space S]
  {B : Set V}
omit [CompactSpace Sg] [T2Space S] in
theorem Gl.sep (g : Gl Sg S k) (φ : C(ℂ, Sg)) (h : ∀ w, 1 / 2 ≤ ‖w‖ → ‖w‖ ≤ 2 → φ w ∈ g.Fo) :
    ∃ (ε : ℝ) (h0 : 0 < ε) (h1 : ε ≤ 1), ∀ w, 1 / 2 ≤ ‖w‖ → ‖w‖ ≤ 2 → ∀ l z, ‖z‖ ≤ 2 →
      (g.shr ε h0 h1).a l z ≠ φ w := by
  have hc : IsCompact {w : ℂ | 1 / 2 ≤ ‖w‖ ∧ ‖w‖ ≤ 2} := by
    refine (isCompact_closedBall (0 : ℂ) 2).of_isClosed_subset ?_ fun w hw =>
      mem_closedBall_zero_iff.mpr hw.2
    exact (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm
      continuous_const)
  have hA : IsOpen (⋂ l, (g.a l ⁻¹' (φ '' {w : ℂ | 1 / 2 ≤ ‖w‖ ∧ ‖w‖ ≤ 2}))ᶜ) :=
    isOpen_iInter_of_finite fun l =>
      ((hc.image φ.continuous).isClosed.preimage (g.a l).continuous).isOpen_compl
  obtain ⟨ε, h0, h1, h2, -⟩ := exists_eps hA isOpen_univ (fun z hz => mem_iInter.mpr fun l => by
    rintro ⟨w, hw, e⟩
    exact h w hw.1 hw.2 l z (mem_closedBall_zero_iff.mp hz) e.symm) (subset_univ _)
  refine ⟨ε, h0, h1.le, fun w a1 a2 l z hz e => ?_⟩
  have h3 : ‖ms ε z‖ ≤ 1 + ε := by
    rcases le_total ‖z‖ 1 with h | h
    · rw [ms_in ε h]; linarith
    · exact (ms_le h0 h hz).2
  exact mem_iInter.mp (h2 (mem_closedBall_zero_iff.mpr h3)) l ⟨w, ⟨a1, a2⟩, e.symm⟩
def DiscH (K0 : S → V) (B : Set V) (U : Set S) (τS : C(I, S) → HS) : Prop :=
  ∀ e : C(I × Dk, V), Function.Injective e → (∀ p, (∃ s, e p = K0 s) ↔ ‖p.2.1‖ = 1) →
    (∀ p, e p ∉ B) → ∀ (t : I) (c : C(I, S)), t.1 = 1 / 2 →
    (∀ s, K0 (c s) = e (t, ⟨circ s, mem_closedBall_zero_iff.mpr (norm_circ s).le⟩)) →
    range c ⊆ U → τS c = 1
theorem KH.hd {g : Gl Sg S k} (H : KH g V B) {K0 : S → V} (hK : ∀ s, H.K (s, 0) = K0 s)
    {U : Set S} {τS : C(I, S) → HS} (hd : DiscH K0 B U τS) : g.HDp U τS := by
  intro φ hφo hφi hφa c hc hcU
  obtain ⟨ε, h0, h1, h2⟩ := g.sep φ hφa
  obtain ⟨H', hH'⟩ := H.shr h0 h1
  obtain ⟨e, he1, he2, he3, he4⟩ := H'.disc φ hφi (fun w a1 a2 j z hz => h2 w a1 a2 j z hz.le)
  refine hd e he1 (fun p => ?_) he3 ⟨1 / 2, by norm_num, by norm_num⟩ (g.q.comp c) rfl (fun s => ?_) ?_
  · rw [← he2 p]
    refine exists_congr fun s => ?_
    rw [hH', hK]
  · rw [he4 _ _ (by change 1 / 2 ≤ ‖circ s‖; rw [norm_circ]; norm_num)
      (by change ‖circ s‖ ≤ 2; rw [norm_circ]; norm_num) rfl (norm_circ s), hH', hK]
    exact congrArg K0 (congrArg g.q (Subtype.ext (hc s)))
  · rintro _ ⟨s, rfl⟩; exact hcU s
def Cx (U : Set S) (L : C(I, S)) (g : Gl Sg S k) (A : Fin k → List (Set ℂ)) : Prop :=
  (∀ i, ∀ X ∈ A i, IsCompact X ∧ IsPreconnected X ∧ X ⊆ sphere 0 1 ∧
    ∀ w ∈ X, ∀ h, g.q ⟨g.a (i, false) w, h⟩ ∈ U) ∧
  ∃ W, IsOpen W ∧ range L ⊆ W ∧ ∀ i w, ‖w‖ = 1 → ∀ h, g.q ⟨g.a (i, false) w, h⟩ ∈ W →
    ∃ X ∈ A i, w ∈ X
omit [CompactSpace Sg] [T2Space Sg] in
theorem Cx_init {U : Set S} (hU : IsOpen U) (L : C(I, S)) (hL : range L ⊆ U) (g : Gl Sg S k) :
    ∃ A, Cx U L g A := by
  classical
  have key : ∀ i, ∃ (A : List (Set ℂ)) (W : Set S), (∀ X ∈ A, IsCompact X ∧ IsPreconnected X ∧
      X ⊆ sphere 0 1 ∧ ∀ w ∈ X, ∀ h, g.q ⟨g.a (i, false) w, h⟩ ∈ U) ∧ IsOpen W ∧ range L ⊆ W ∧
      ∀ w, ‖w‖ = 1 → ∀ h, g.q ⟨g.a (i, false) w, h⟩ ∈ W → ∃ X ∈ A, w ∈ X := by
    intro i
    have hp : Continuous (projIcc (0 : ℝ) 1 zero_le_one) := continuous_projIcc
    let f : ℝ → S := fun s => g.belt i (projIcc 0 1 zero_le_one s)
    have hf : Continuous f := by fun_prop
    have hCc : IsCompact (Icc (0 : ℝ) 1 ∩ f ⁻¹' range L) :=
      isCompact_Icc.inter_right ((isCompact_range L.continuous).isClosed.preimage hf)
    have h1 : ∀ s ∈ Icc (0 : ℝ) 1 ∩ f ⁻¹' range L, ∃ δ > 0, Icc (s - δ) (s + δ) ⊆ f ⁻¹' U := by
      intro s hs
      obtain ⟨δ, hδ, h⟩ := Metric.isOpen_iff.mp (hU.preimage hf) s (hL hs.2)
      refine ⟨δ / 2, by positivity, fun x hx => h ?_⟩
      rw [mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hx.1, hx.2]
    choose! δ hδ hδU using h1
    obtain ⟨F, hF, hFc⟩ := hCc.elim_nhds_subcover (fun s => Ioo (s - δ s) (s + δ s))
      (fun s hs => Ioo_mem_nhds (by linarith [hδ s hs]) (by linarith [hδ s hs]))
    have hv : ∀ s h, g.q ⟨g.a (i, false) (circ (projIcc 0 1 zero_le_one s)), h⟩ = f s := fun s h => rfl
    refine ⟨F.toList.map fun s => (fun x : ℝ => circ (projIcc 0 1 zero_le_one x)) ''
      Icc (s - δ s) (s + δ s), (f '' (Icc 0 1 \ ⋃ s ∈ F, Ioo (s - δ s) (s + δ s)))ᶜ, ?_, ?_, ?_, ?_⟩
    · intro X hX
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hX
      have hs' := hF s (Finset.mem_toList.mp hs)
      have hc : Continuous fun x : ℝ => circ (projIcc 0 1 zero_le_one x) := by fun_prop
      refine ⟨isCompact_Icc.image hc, isPreconnected_Icc.image _ hc.continuousOn, ?_, ?_⟩
      · rintro _ ⟨x, -, rfl⟩; exact mem_sphere_zero_iff_norm.mpr (norm_circ _)
      · rintro _ ⟨x, hx, rfl⟩ h
        rw [hv]; exact hδU s hs' hx
    · refine (((isCompact_Icc.diff ?_).image hf).isClosed).isOpen_compl
      exact isOpen_biUnion fun s _ => isOpen_Ioo
    · rintro x hx ⟨s, ⟨hs, hs'⟩, rfl⟩
      exact hs' (hFc ⟨hs, hx⟩)
    · intro w hw h hwW
      obtain ⟨t, rfl⟩ := exists_circ hw
      by_contra hcon
      refine hwW ⟨t.1, ⟨t.2, fun h' => hcon ?_⟩, by simp only [f, projIcc_val]; rfl⟩
      obtain ⟨s, hs, hst⟩ := mem_iUnion₂.mp h'
      exact ⟨_, List.mem_map.mpr ⟨s, Finset.mem_toList.mpr hs, rfl⟩, t.1, Ioo_subset_Icc_self hst, by
        simp only [projIcc_val]⟩
  choose A W h1 h2 h3 h4 using key
  exact ⟨A, h1, ⋂ i, W i, isOpen_iInter_of_finite h2, subset_iInter h3, fun i w hw h hwW =>
    h4 i w hw h (mem_iInter.mp hwW i)⟩
set_option maxHeartbeats 2000000 in
theorem LTcore {g0 : Gl Sg S k} (H00 : KH g0 V B) {K0 : S → V} (hK0 : ∀ s, H00.K (s, 0) = K0 s)
    {τ0 : C(I, Sg) → H0} (hτ0 : IsTr univ τ0) (hP : Plan Sg τ0) {τS : C(I, S) → HS}
    (hτS : IsTr univ τS) (hcan : ∀ γ : C(I, S), γ 0 = γ 1 → τS γ = 1 → NullIn univ γ)
    {U : Set S} (hU : IsOpen U) (hd : DiscH K0 B U τS) (L : C(I, S)) (hL : range L ⊆ U)
    (hcl : L 0 = L 1) (hgood : ∀ (K : Type) (T : C(I, S) → Equiv.Perm K), IsTr univ T →
      (∀ i, T (g0.belt i) = 1) → T L = 1) : τS L = 1 := by
  classical
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk
    have h1 := hgood HS (fun γ => MulAction.toPermHom HS HS (τS γ)) (hτS.hom _) fun i => i.elim0
    have h2 := congrArg (fun p : Equiv.Perm HS => p 1) h1
    simpa using h2
  let Sy : Gl Sg S k → Prop := fun g => (∃ H : KH g V B, ∀ s, H.K (s, 0) = K0 s) ∧
    ∀ (K : Type) (T : C(I, S) → Equiv.Perm K), IsTr univ T → (∀ i, T (g.belt i) = 1) →
      ∀ i, T (g0.belt i) = 1
  have hshr : ∀ g ε h0 h1, Sy g → Sy (g.shr ε h0 h1) := by
    rintro g ε h0 h1 ⟨⟨H, hH⟩, hg⟩
    obtain ⟨H', hH'⟩ := H.shr h0 h1
    exact ⟨⟨H', fun s => by rw [hH', hH]⟩, fun K T hT hb => hg K T hT fun i => by
      rw [← g.shr_belt h0 h1]; exact hb i⟩
  have hex : ∃ N, ∃ g A, Sy g ∧ Cx U L g A ∧ ∑ i, (A i).length = N := by
    obtain ⟨A, hA⟩ := Cx_init hU L hL g0
    exact ⟨_, g0, A, ⟨⟨H00, hK0⟩, fun K T hT hb => hb⟩, hA, rfl⟩
  obtain ⟨g, A, hg, ⟨hA, W, hW, hLW, hAW⟩, hN⟩ := Nat.find_spec hex
  have hmin : ∀ g' A', Sy g' → Cx U L g' A' → ∑ i, (A i).length ≤ ∑ i, (A' i).length :=
    fun g' A' h1 h2 => by rw [hN]; exact Nat.find_min' hex ⟨g', A', h1, h2, rfl⟩
  have hu1 : ∀ {w : ℂ}, ‖w‖ = 1 → 1 ≤ ‖w‖ ∧ ‖w‖ ≤ 2 := fun h => ⟨h.ge, by linarith⟩
  let KK : Fin k → Set ℂ := fun i => ⋃ X ∈ {X | X ∈ A i}, X
  have hKK : ∀ i w, w ∈ KK i ↔ ∃ X ∈ A i, w ∈ X := fun i w => by
    simp only [KK, mem_ofPred_eq, mem_iUnion, exists_prop]
  have hKKc : ∀ i, IsClosed (KK i) := fun i =>
    (List.finite_toSet (A i)).isClosed_biUnion fun X hX => (hA i X hX).1.isClosed
  let J : Fin k → Set S1 := fun i => {w | ∀ᶠ v : S1 in 𝓝 w, v.1 ∈ KK i}
  have hJo : ∀ i, IsOpen (J i) := fun i => isOpen_iff_mem_nhds.mpr fun w hw => hw.eventually_nhds
  have hJK : ∀ i w, w ∈ J i → w.1 ∈ KK i := fun i w hw => hw.self_of_nhds
  obtain ⟨f, hf0, -, hfr⟩ := g.push
  let F : Fin k × Bool → C(I × S1, S) := fun j => g.q.comp (f.comp
    ⟨fun p => (p.1, g.cS j p.2), by fun_prop⟩)
  have hFv : ∀ j (s : I) (w : S1) (h : 1 ≤ ‖((1 + s / 2 : ℝ) : ℂ) * w.1‖ ∧
      ‖((1 + s / 2 : ℝ) : ℂ) * w.1‖ ≤ 2), F j (s, w) = g.q (g.pt j (((1 + s / 2 : ℝ) : ℂ) * w.1) h) := by
    intro j s w h
    obtain ⟨r, h', hr, e2, e3⟩ := hfr s j w.1 (hu1 w.nm)
    rw [nrm hr.le w.nm, w.nm, max_eq_right (by linarith [s.2.1])] at e3
    subst e3
    exact congrArg g.q e2
  have hqb : ∀ i b w (h : 1 ≤ ‖w‖ ∧ ‖w‖ ≤ 2), ‖w‖ = 1 → g.q (g.pt (i, b) w h) =
      g.q (g.pt (i, false) w h) := fun i b w h hw => g.q_pt i b false w h hw
  have hF0 : ∀ i b (w : S1), F (i, b) (0, w) = g.q (g.pt (i, false) w.1 (hu1 w.nm)) := by
    intro i b w
    rw [← hqb i b w.1 (hu1 w.nm) w.nm]
    exact congrArg g.q (hf0 _)
  obtain ⟨s0, hs0, hsF⟩ : ∃ s0 : I, 0 < s0 ∧ ∀ s ≤ s0, ∀ (j : Fin k × Bool) (w : S1),
      (w.1 ∈ KK j.1 → F j (s, w) ∈ U) ∧ (w ∉ J j.1 → F j (s, w) ∉ range L) := by
    have h2 : ∀ᶠ s : I in 𝓝 0, ∀ j : Fin k × Bool, ∀ w ∈ (univ : Set S1),
        (w.1 ∈ KK j.1 → F j (s, w) ∈ U) ∧ (w ∉ J j.1 → F j (s, w) ∉ range L) := by
      rw [Filter.eventually_all]
      rintro ⟨i, b⟩
      refine isCompact_univ.eventually_forall_of_forall_eventually fun w _ => ?_
      refine Filter.Eventually.and ?_ ?_
      · by_cases h : w.1 ∈ KK i
        · obtain ⟨X, hX, hw⟩ := (hKK i w.1).mp h
          have h3 : F (i, b) (0, w) ∈ U := by rw [hF0]; exact (hA i X hX).2.2.2 w.1 hw _
          exact ((F (i, b)).continuous.continuousAt.eventually (hU.mem_nhds h3)).mono fun _ h _ => h
        · have h3 : ∀ᶠ p : I × S1 in 𝓝 (0, w), p.2.1 ∉ KK i :=
            (by fun_prop : Continuous fun p : I × S1 => p.2.1).continuousAt.eventually
              ((hKKc i).isOpen_compl.mem_nhds (show w.1 ∈ (KK i)ᶜ from h))
          exact h3.mono fun p h h' => absurd h' h
      · by_cases h : w ∈ J i
        · have h3 : ∀ᶠ p : I × S1 in 𝓝 (0, w), p.2 ∈ J i :=
            continuous_snd.continuousAt.eventually ((hJo i).mem_nhds h)
          exact h3.mono fun p h h' => absurd h h'
        · have h3 : F (i, b) (0, w) ∉ range L := fun h' => h (by
            have hc : Continuous fun v : S1 => F (i, b) (0, v) := by fun_prop
            refine (hc.continuousAt.eventually (hW.mem_nhds (hLW h'))).mono fun v hv => ?_
            change F (i, b) (0, v) ∈ W at hv
            rw [hF0] at hv
            exact (hKK i v.1).mpr (hAW i v.1 v.nm _ hv))
          exact ((F (i, b)).continuous.continuousAt.eventually
            ((isCompact_range L.continuous).isClosed.isOpen_compl.mem_nhds h3)).mono fun _ h _ => h
    obtain ⟨ε, hε, h3⟩ := Metric.eventually_nhds_iff.mp h2
    refine ⟨⟨min (ε / 2) 1, by positivity, min_le_right _ _⟩, ?_, fun s hs j w => h3 ?_ j w (mem_univ _)⟩
    · change (0 : ℝ) < min (ε / 2) 1; positivity
    · have h4 : (s : ℝ) ≤ min (ε / 2) 1 := hs
      rw [Subtype.dist_eq, Real.dist_eq, Icc.coe_zero, sub_zero, abs_of_nonneg s.2.1]
      linarith [min_le_left (ε / 2) 1]
  have hs0' : (0 : ℝ) < s0 := hs0
  have hε0 : (0 : ℝ) < s0 / 2 := by linarith
  have hε1 : (s0 : ℝ) / 2 ≤ 1 := by linarith [s0.2.2]
  let g1 := g.shr (s0 / 2) hε0 hε1
  let dr : ∀ z : ℂ, 1 ≤ ‖z‖ → S1 := fun z hz => ⟨((‖z‖⁻¹ : ℝ) : ℂ) * z, by
    rw [mem_sphere_zero_iff_norm, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      inv_mul_cancel₀ (by linarith)]⟩
  have hdr1 : ∀ z (hz : ‖z‖ = 1), (dr z hz.ge).1 = z := fun z hz => by
    change ((‖z‖⁻¹ : ℝ) : ℂ) * z = z; rw [hz]; simp
  have hg1F : ∀ j z (h : 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 2), ∃ s ≤ s0, g1.q (g1.pt j z h) = F j (s, dr z h.1) := by
    intro j z h
    have h3 : 0 ≤ (s0 : ℝ) * (‖z‖ - 1) := mul_nonneg hs0'.le (by linarith)
    have h4 : (s0 : ℝ) * (‖z‖ - 1) ≤ s0 := by nlinarith
    refine ⟨⟨s0 * (‖z‖ - 1), h3, h4.trans s0.2.2⟩, h4, ?_⟩
    have h5 : ms (s0 / 2) z = ((1 + (s0 * (‖z‖ - 1) : ℝ) / 2 : ℝ) : ℂ) * (dr z h.1).1 := by
      change _ = _ * (((‖z‖⁻¹ : ℝ) : ℂ) * z)
      rw [ms, max_eq_right h.1, ← mul_assoc, ← Complex.ofReal_mul]
      congr 2; field_simp
    have h6 := ms_le hε0 h.1 h.2
    have h7 : 1 ≤ ‖((1 + (s0 * (‖z‖ - 1) : ℝ) / 2 : ℝ) : ℂ) * (dr z h.1).1‖ ∧
        ‖((1 + (s0 * (‖z‖ - 1) : ℝ) / 2 : ℝ) : ℂ) * (dr z h.1).1‖ ≤ 2 := by
      rw [← h5]; exact ⟨h6.1, by linarith⟩
    rw [hFv j ⟨s0 * (‖z‖ - 1), h3, h4.trans s0.2.2⟩ (dr z h.1) h7]
    exact congrArg g.q (Subtype.ext (congrArg (g.a j) h5))
  let D : Fin k × Bool → Set S := fun j => F j '' (Iic s0 ×ˢ (J j.1)ᶜ)
  have hDc : ∀ j, IsClosed (D j) := fun j =>
    (((isClosed_Iic.prod (hJo j.1).isClosed_compl).isCompact).image (F j).continuous).isClosed
  let U1 : Set S := U \ ⋃ j, D j
  have hU1 : IsOpen U1 := hU.sdiff (isClosed_iUnion_of_finite hDc)
  have hLU : range L ⊆ U1 := by
    rintro x hx
    refine ⟨hL hx, fun h => ?_⟩
    obtain ⟨j, ⟨s, w⟩, ⟨hs, hw⟩, rfl⟩ := mem_iUnion.mp h
    exact (hsF s hs j w).2 hw hx
  have hchar : ∀ j z (h : 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 2), g1.q (g1.pt j z h) ∈ U1 ↔ dr z h.1 ∈ J j.1 := by
    intro j z h
    obtain ⟨s, hs, e⟩ := hg1F j z h
    rw [e]
    constructor
    · intro h1
      by_contra h2
      exact h1.2 (mem_iUnion.mpr ⟨j, (s, dr z h.1), ⟨(show s ∈ Iic s0 from hs), h2⟩, rfl⟩)
    · intro h1
      refine ⟨(hsF s hs j _).1 (hJK _ _ h1), fun h2 => ?_⟩
      obtain ⟨j', ⟨s', w'⟩, ⟨hs', hw'⟩, e'⟩ := mem_iUnion.mp h2
      have n1 : ∀ (s : I) (w : S1), ‖((1 + s / 2 : ℝ) : ℂ) * w.1‖ = 1 + s / 2 := fun s w =>
        nrm (by linarith [s.2.1]) w.nm
      have n2 : ∀ (s : I) (w : S1), 1 ≤ ‖((1 + s / 2 : ℝ) : ℂ) * w.1‖ ∧
          ‖((1 + s / 2 : ℝ) : ℂ) * w.1‖ ≤ 2 := fun s w => by
        rw [n1]; constructor <;> linarith [s.2.1, s.2.2]
      have n3 : ∀ (s : I) (w : S1) u, ‖u‖ = 1 → ((1 + s / 2 : ℝ) : ℂ) * w.1 = u → w.1 = u := by
        intro s w u hu e
        have := congrArg norm e
        rw [n1, hu] at this
        have h0 : (s : ℝ) = 0 := by linarith
        rw [h0] at e; simpa using e
      rw [hFv j' _ _ (n2 _ _), hFv j _ _ (n2 _ _)] at e'
      apply hw'
      change w' ∈ J j'.1
      rcases (g.q_eq _ _).mp e' with e3 | ⟨i, u, hu, ⟨a1, a2⟩ | ⟨a1, a2⟩⟩
      · obtain ⟨rfl, e4⟩ := g.a_inj _ _ _ _ (n2 _ _).2 (n2 _ _).2 (congrArg Subtype.val e3)
        have e5 := congrArg norm e4
        rw [n1, n1] at e5
        rw [e5] at e4
        have : w' = dr z h.1 := Subtype.ext (mul_left_cancel₀ (by
          exact_mod_cast (by linarith [s.2.1] : (1 + (s : ℝ) / 2) ≠ 0)) e4)
        rw [this]; exact h1
      · obtain ⟨b1, b2⟩ := g.a_inj _ _ _ _ (n2 _ _).2 (by linarith) a1
        obtain ⟨b3, b4⟩ := g.a_inj _ _ _ _ (n2 _ _).2 (by linarith) a2
        have : w' = dr z h.1 := Subtype.ext ((n3 _ _ u hu b2).trans (n3 _ _ u hu b4).symm)
        rw [this, b1]; rw [b3] at h1; exact h1
      · obtain ⟨b1, b2⟩ := g.a_inj _ _ _ _ (n2 _ _).2 (by linarith) a1
        obtain ⟨b3, b4⟩ := g.a_inj _ _ _ _ (n2 _ _).2 (by linarith) a2
        have : w' = dr z h.1 := Subtype.ext ((n3 _ _ u hu b2).trans (n3 _ _ u hu b4).symm)
        rw [this, b1]; rw [b3] at h1; exact h1
  have hnorm : ∀ j z (h : 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 2) (r : ℝ) (h' : 1 ≤ ‖(r : ℂ) * z‖ ∧ ‖(r : ℂ) * z‖ ≤ 2),
      0 < r → g1.q (g1.pt j z h) ∈ U1 → g1.q (g1.pt j (r * z) h') ∈ U1 := by
    intro j z h r h' hr h1
    rw [hchar] at h1 ⊢
    have : dr (r * z) h'.1 = dr z h.1 := Subtype.ext (by
      change ((‖(r : ℂ) * z‖⁻¹ : ℝ) : ℂ) * (r * z) = ((‖z‖⁻¹ : ℝ) : ℂ) * z
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, ← mul_assoc, ← Complex.ofReal_mul]
      congr 2; field_simp)
    rw [this]; exact h1
  have hg1 : Sy g1 := hshr g _ _ _ hg
  have hHD : ∀ g', Sy g' → g'.HDp U1 τS := by
    rintro g' ⟨⟨H, hH⟩, -⟩ φ a1 a2 a3 c a4 a5
    exact H.hd hH hd φ a1 a2 a3 c a4 fun t => (a5 t).1
  obtain ⟨K, T, hT, hTb, hTU⟩ := g1.coreB U1 hU1 hnorm τ0 hτ0 τS hτS hcan
    (fun γ h1 h2 h3 => g1.S3 hU1 hτ0 hτS hP (hHD g1 hg1) (⟨0, hk⟩, false) γ h1 h2 h3) (by
    rintro ⟨i, b⟩ γ u u' hu hu' hγ h0 h1 hτ
    have g0' : γ 0 = g1.pt (i, b) u (hu1 hu) := Subtype.ext h0
    have g1' : γ 1 = g1.pt (i, b) u' (hu1 hu') := Subtype.ext h1
    have j0 : (⟨u, mem_sphere_zero_iff_norm.mpr hu⟩ : S1) ∈ J i := by
      have := (hchar (i, b) u (hu1 hu)).mp (g0' ▸ hγ 0)
      rwa [show dr u (hu1 hu).1 = ⟨u, mem_sphere_zero_iff_norm.mpr hu⟩ from
        Subtype.ext (hdr1 u hu)] at this
    have j1 : (⟨u', mem_sphere_zero_iff_norm.mpr hu'⟩ : S1) ∈ J i := by
      have := (hchar (i, b) u' (hu1 hu')).mp (g1' ▸ hγ 1)
      rwa [show dr u' (hu1 hu').1 = ⟨u', mem_sphere_zero_iff_norm.mpr hu'⟩ from
        Subtype.ext (hdr1 u' hu')] at this
    have hfin : ∀ η : C(I, ℂ), ∀ h : ∀ t, ‖η t‖ = 1, (∀ t, (⟨η t, mem_sphere_zero_iff_norm.mpr (h t)⟩ : S1) ∈ J i) →
        ∀ t, g1.q (g1.cpath (i, b) η h t) ∈ U1 := by
      intro η h hη t
      refine (hchar (i, b) (η t) (hu1 (h t))).mpr ?_
      rw [show dr (η t) (hu1 (h t)).1 = ⟨η t, mem_sphere_zero_iff_norm.mpr (h t)⟩ from
        Subtype.ext (hdr1 _ (h t))]
      exact hη t
    by_cases hne : u = u'
    · subst hne
      exact ⟨ContinuousMap.const I u, fun _ => hu, hfin _ _ fun _ => j0, rfl, rfl⟩
    by_cases hsame : ∃ X ∈ A i, u ∈ X ∧ u' ∈ X
    · obtain ⟨X, hX, hx0, hx1⟩ := hsame
      obtain ⟨Θ⟩ : Nonempty (Circle ≃ₜ ↥(sphere (0 : ℂ) 1)) := range_circ ▸ jc_homeo jc_circ
      obtain ⟨a1, a2, ⟨ha1, hi1⟩, ⟨ha2, hi2⟩, e1, e2, e3, e4, hun, hme⟩ :=
        PaperLib.GraphMinor.Surface.exists_two_arcs Θ (mem_sphere_zero_iff_norm.mpr hu)
          (mem_sphere_zero_iff_norm.mpr hu') hne
      have key : ∀ b1 b2 : C(I, ℂ), Function.Injective b1 → b1 0 = u → b1 1 = u' →
          range b1 ∪ range b2 = sphere 0 1 →
          (∀ s t, b1 s = b2 t → (s = 0 ∧ t = 0) ∨ (s = 1 ∧ t = 1)) → range b1 ⊆ X →
          ∃ (η : C(I, ℂ)) (h : ∀ t, ‖η t‖ = 1), (∀ t, g1.q (g1.cpath (i, b) η h t) ∈ U1) ∧
            η 0 = u ∧ η 1 = u' := by
        intro b1 b2 hb1 h0 h1 hun hme hb1X
        have hn : ∀ t, ‖b1 t‖ = 1 := fun t =>
          mem_sphere_zero_iff_norm.mp (hun ▸ Or.inl (mem_range_self t))
        refine ⟨b1, hn, hfin b1 hn fun t => ?_, h0, h1⟩
        by_cases ht0 : t = 0
        · subst ht0
          rwa [show (⟨b1 0, mem_sphere_zero_iff_norm.mpr (hn 0)⟩ : S1) =
            ⟨u, mem_sphere_zero_iff_norm.mpr hu⟩ from Subtype.ext h0]
        by_cases ht1 : t = 1
        · subst ht1
          rwa [show (⟨b1 1, mem_sphere_zero_iff_norm.mpr (hn 1)⟩ : S1) =
            ⟨u', mem_sphere_zero_iff_norm.mpr hu'⟩ from Subtype.ext h1]
        have ho : IsOpen {v : S1 | v.1 ∉ range b2} :=
          ((isCompact_range b2.continuous).isClosed.preimage continuous_subtype_val).isOpen_compl
        refine Filter.mem_of_superset (ho.mem_nhds (x := ⟨b1 t, _⟩) ?_) fun v hv => ?_
        · rintro ⟨t', ht'⟩
          rcases hme t t' ht'.symm with ⟨h, -⟩ | ⟨h, -⟩
          · exact ht0 h
          · exact ht1 h
        · have hv2 : v.1 ∈ range b1 ∪ range b2 := by rw [hun]; exact v.2
          exact (hKK i v.1).mpr ⟨X, hX, hb1X (hv2.resolve_right hv)⟩
      have hXs : X ⊆ range a1 ∪ range a2 := by rw [hun]; exact (hA i X hX).2.2.1
      rcases circle_conn (b := ⟨a1, ha1⟩) (b' := ⟨a2, ha2⟩) (hA i X hX).2.1 hi1 hi2 (e3.trans e1.symm)
        (e4.trans e2.symm) hXs hme (by change a1 0 ∈ X; rw [e1]; exact hx0)
        (by change a1 1 ∈ X; rw [e2]; exact hx1) with h | h
      · exact key ⟨a1, ha1⟩ ⟨a2, ha2⟩ hi1 e1 e2 hun hme h
      · exact key ⟨a2, ha2⟩ ⟨a1, ha1⟩ hi2 e3 e4 (by rw [union_comm]; exact hun)
          (fun s t h => (hme t s h.symm).imp And.symm And.symm) h
    · exfalso
      push Not at hsame
      obtain ⟨X0, hX0, hu0⟩ := (hKK i u).mp (hJK i _ j0)
      obtain ⟨m, hm⟩ : ∃ m, (A i).length = m + 1 :=
        Nat.exists_eq_succ_of_ne_zero (List.length_pos_of_mem hX0).ne'
      let K1 : Fin (m + 1) → Set ℂ := fun r => (A i).get (Fin.cast hm.symm r)
      have hK1 : ∀ r, K1 r ∈ A i := fun r => List.get_mem _ _
      have hK1s : ∀ X ∈ A i, ∃ r, K1 r = X := fun X hX => by
        obtain ⟨n, hn⟩ := List.get_of_mem hX
        exact ⟨Fin.cast hm n, hn⟩
      obtain ⟨φ, b', p1, p2, p3, p4, p5, K2, q1, q2, q3⟩ := g1.nwS hU1 hnorm hτ0 hP i b γ hu hu' hγ h0 h1 hτ K1
        (fun r => (hA i _ (hK1 r)).1) (fun r => (hA i _ (hK1 r)).2.1) (fun r => (hA i _ (hK1 r)).2.2.1)
        (fun w h hw hwU => by
          have h2 := (hchar (i, b) w h).mp hwU
          obtain ⟨X, hX, hwX⟩ := (hKK i _).mp (hJK i _ h2)
          rw [hdr1 w hw] at hwX
          obtain ⟨r, hr⟩ := hK1s X hX
          exact ⟨r, hr ▸ hwX⟩) (fun r h => hsame _ (hK1 r) h)
      obtain ⟨ε, h0', h1', hsep⟩ := g1.sep φ p3
      let g2 := g1.shr ε h0' h1'
      have hg2 : Sy g2 := hshr g1 _ _ _ hg1
      have h20 : ∀ l, g2.a l 0 = g1.a l 0 := fun l => by
        change g1.a l (ms ε 0) = _; rw [ms_in ε (by simp)]
      obtain ⟨g3, r1, r2, r3, r4⟩ := g2.slide φ (fun O hO _ => p1 O hO) p2 hsep i b'
        (by rw [h20]; exact p4) (by rw [h20]; exact p5)
      have e0 : (0 : ℝ) < 1 / 4 := by norm_num
      have e1 : (1 / 4 : ℝ) ≤ 1 := by norm_num
      let g4 := g3.shr (1 / 4) e0 e1
      have hg4 : Sy g4 := by
        obtain ⟨⟨H, hH⟩, hgd⟩ := hg2
        obtain ⟨H', hH'⟩ := H.slide φ p2 (fun w a1 a2 l z hz => hsep w a1 a2 l z hz.le) r1 r2 r3 e0 e1
        refine ⟨⟨H', fun s => by rw [hH', hH]⟩, fun K T hT hb => hgd K T hT ?_⟩
        exact Gl.good_slide r3 r4 hT fun i => by rw [← g3.shr_belt e0 e1]; exact hb i
      have hq4 : ∀ l w (hw : ‖w‖ = 1) h, g4.q ⟨g4.a l w, h⟩ = g3.q (g3.pt l w (hu1 hw)) := fun l w hw h =>
        congrArg g3.q (Subtype.ext (by change g3.a l (ms (1 / 4) w) = _; rw [ms_in _ hw.le]; rfl))
      have hq4l : ∀ l, l ≠ i → ∀ w (hw : ‖w‖ = 1) h, g4.q ⟨g4.a (l, false) w, h⟩ =
          g.q (g.pt (l, false) w (hu1 hw)) := fun l hl w hw h => by
        rw [hq4 _ w hw h]
        refine (r3 (l, false) hl w (hu1 hw).1 (hu1 hw).2).trans ?_
        refine congrArg g.q (Subtype.ext ?_)
        change g.a (l, false) (ms (s0 / 2) (ms ε w)) = _
        rw [ms_in ε hw.le, ms_in _ hw.le]; rfl
      have hFo2 : ∀ w, ‖w‖ = 1 → φ w ∈ g2.Fm := fun w hw l z hz e =>
        hsep w (by linarith) (by linarith) l z (by linarith) e
      have hFo1 : ∀ w, ‖w‖ = 1 → φ w ∈ g1.Fm := fun w hw l z hz e =>
        p3 w (by linarith) (by linarith) l z hz.le e
      have hq4i : ∀ w (hw : ‖w‖ = 1) h, g4.q ⟨g4.a (i, false) w, h⟩ = g1.q ⟨φ w, hFo1 w hw⟩ :=
        fun w hw h => by
        rw [hq4 _ w hw h, g3.q_pt i false b' w (hu1 hw) hw]
        exact (r1 w (hu1 hw).1 (hu1 hw).2 (hFo2 w hw)).trans rfl
      have hlt : ∑ l, (Function.update A i (List.ofFn K2) l).length < ∑ l, (A l).length := by
        refine Finset.sum_lt_sum (fun l _ => ?_) ⟨i, Finset.mem_univ i, ?_⟩
        · by_cases hl : l = i
          · subst hl; rw [Function.update_self, List.length_ofFn, hm]; exact Nat.le_succ m
          · rw [Function.update_of_ne hl]
        · rw [Function.update_self, List.length_ofFn, hm]; exact Nat.lt_succ_self m
      refine absurd (hmin g4 (Function.update A i (List.ofFn K2)) hg4 ⟨fun l X hX => ?_, W ∩ U1,
        hW.inter hU1, subset_inter hLW hLU, fun l w hw h hwW => ?_⟩) (not_le.mpr hlt)
      · by_cases hl : l = i
        · subst hl
          rw [Function.update_self] at hX
          obtain ⟨r, rfl⟩ := (List.mem_ofFn' K2 X).mp hX
          refine ⟨(q1 r).1, (q1 r).2.1, (q1 r).2.2, fun w hw h => ?_⟩
          have hw1 := mem_sphere_zero_iff_norm.mp ((q1 r).2.2 hw)
          rw [hq4i w hw1 h]
          rcases q3 r w hw with h5 | ⟨ρ, v, c1, c2, ⟨r', hv⟩, c3⟩
          · exact (h5 _).1
          · have hv1 := mem_sphere_zero_iff_norm.mp ((hA _ _ (hK1 r')).2.2.1 hv)
            have hρ : ‖(ρ : ℂ) * v‖ = ρ := nrm (by linarith) hv1
            have hρ' : 1 ≤ ‖(ρ : ℂ) * v‖ ∧ ‖(ρ : ℂ) * v‖ ≤ 2 := by rw [hρ]; exact ⟨c1, c2⟩
            have h6 : (⟨φ w, hFo1 w hw1⟩ : ↥g1.Fm) = g1.pt (l, b) (ρ * v) hρ' := Subtype.ext c3
            rw [h6]
            obtain ⟨s, hs, e⟩ := hg1F (l, b) _ hρ'
            rw [e]
            refine (hsF s hs (l, b) _).1 ((hKK l _).mpr ⟨_, hK1 r', ?_⟩)
            have : (dr ((ρ : ℂ) * v) hρ'.1).1 = v := by
              change ((‖(ρ : ℂ) * v‖⁻¹ : ℝ) : ℂ) * (ρ * v) = v
              rw [hρ, ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ (by linarith)]; simp
            rw [this]; exact hv
        · rw [Function.update_of_ne hl] at hX
          obtain ⟨c1, c2, c3, c4⟩ := hA l X hX
          refine ⟨c1, c2, c3, fun w hw h => ?_⟩
          rw [hq4l l hl w (mem_sphere_zero_iff_norm.mp (c3 hw)) h]
          exact c4 w hw _
      · by_cases hl : l = i
        · subst hl
          rw [Function.update_self]
          rw [hq4i w hw h] at hwW
          obtain ⟨r, hr⟩ := q2 w hw _ hwW.2
          exact ⟨K2 r, (List.mem_ofFn' K2 _).mpr ⟨r, rfl⟩, hr⟩
        · rw [Function.update_of_ne hl]
          rw [hq4l l hl w hw h] at hwW
          exact hAW l w hw _ hwW.1)
  exact hTU L hLU hcl (hgood K T hT (hg1.2 K T hT hTb))
end g12
section g13
theorem disc_open (A : C(ℂ, ℂ)) (hA : InjOn A (closedBall 0 1)) : IsOpen (A '' ball 0 1) := by
  have hAi : ∀ {z z' : ℂ}, ‖z‖ ≤ 1 → ‖z'‖ ≤ 1 → A z = A z' → z = z' := fun h1 h2 e =>
    hA (mem_closedBall_zero_iff.mpr h1) (mem_closedBall_zero_iff.mpr h2) e
  have hc : JC (A.comp circ) := ⟨congrArg A jc_circ.1, fun s t e =>
    jc_circ.2 s t (hAi (norm_circ _).le (norm_circ _).le e)⟩
  have hJ := hc.jp
  set F := range (A.comp circ) with hF
  set Kc := A '' closedBall 0 1 with hK
  have hKc : IsCompact Kc := (isCompact_closedBall 0 1).image A.continuous
  have hFK : F ⊆ Kc := by
    rintro _ ⟨t, rfl⟩; exact mem_image_of_mem _ (mem_closedBall_zero_iff.mpr (norm_circ t).le)
  have h1 : ins F ⊆ Kc := by
    intro x hx
    by_contra hxK
    obtain ⟨y, hy⟩ : ∃ y : ℂ, y ∉ Kc ∪ cins F := by
      by_contra h
      push Not at h
      exact NormedSpace.unbounded_univ ℝ ℂ (((hKc.union hJ.isCompact_closure_inner).isBounded).subset
        fun w _ => h w)
    rw [mem_union, not_or] at hy
    have hlog : PaperLib.GraphMinor.Surface.HasLogOn Kc fun z => (z - x) / (z - y) := by
      refine PaperLib.GraphMinor.Surface.hasLogOn_image (isCompact_closedBall 0 1)
        A.continuous.continuousOn hA (PaperLib.GraphMinor.Surface.hasLogOn_closedBall zero_le_one ?_ ?_)
      · refine ContinuousOn.div (by fun_prop) (by fun_prop) fun z hz h => hy.1 ?_
        rw [← sub_eq_zero.mp h]; exact mem_image_of_mem _ hz
      · intro z hz
        refine div_ne_zero (fun h => hxK ?_) fun h => hy.1 ?_
        · rw [← sub_eq_zero.mp h]; exact mem_image_of_mem _ hz
        · rw [← sub_eq_zero.mp h]; exact mem_image_of_mem _ hz
    have h2 := PaperLib.GraphMinor.Surface.component_eq_of_hasLogOn hKc hxK hy.1 hlog
    have h3 : connectedComponentIn Kcᶜ x ⊆ ins F := hJ.subset_inner isPreconnected_connectedComponentIn
      (Set.disjoint_left.mpr fun z hz hz' => connectedComponentIn_subset _ _ hz (hFK hz'))
      ⟨x, mem_connectedComponentIn hxK, hx⟩
    exact hy.2 (Or.inl (h3 (h2 ▸ mem_connectedComponentIn hy.1)))
  have h4 : ins F ⊆ A '' ball 0 1 := by
    intro x hx
    obtain ⟨z, hz, rfl⟩ := h1 hx
    refine ⟨z, mem_ball_zero_iff.mpr (lt_of_le_of_ne (mem_closedBall_zero_iff.mp hz) fun h => ?_), rfl⟩
    obtain ⟨t, rfl⟩ := exists_circ h
    exact hx.1 ⟨t, rfl⟩
  have h5 : A '' ball 0 1 ⊆ ins F := by
    obtain ⟨x, hx⟩ := hJ.isConnected_inner.nonempty
    refine hJ.subset_inner ((convex_ball (0 : ℂ) 1).isPreconnected.image _ A.continuous.continuousOn)
      (Set.disjoint_left.mpr ?_) ⟨x, h4 hx, hx⟩
    rintro _ ⟨z, hz, rfl⟩ ⟨t, ht⟩
    have hz' := mem_ball_zero_iff.mp hz
    rw [← hAi (norm_circ t).le hz'.le ht, norm_circ] at hz'
    exact lt_irrefl _ hz'
  rw [h5.antisymm h4]; exact hJ.isOpen_inner
theorem surf_open {Sg H0 : Type} [TopologicalSpace Sg] [T2Space Sg] [Group H0] {τ0 : C(I, Sg) → H0}
    (hP : Plan Sg τ0) (hne : ∀ x : Sg, ∃ x', x ≠ x') (f : C(ℂ, Sg)) (hf : InjOn f (closedBall 0 1))
    {O : Set ℂ} (hO : IsOpen O) (hO1 : O ⊆ closedBall 0 1) : IsOpen (f '' O) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨w, hw, rfl⟩
  obtain ⟨x', hx'⟩ := hne (f w)
  obtain ⟨P, ⟨z0, hz0⟩, hPγ⟩ := hP _ x' hx'
  have h1 : IsOpen (O ∩ f ⁻¹' {x'}ᶜ) := hO.inter (isOpen_compl_singleton.preimage f.continuous)
  obtain ⟨r, hr, hrO⟩ := Metric.isOpen_iff.mp h1 w ⟨hw, hx'⟩
  let sc : C(ℂ, ℂ) := ⟨fun z => w + ((r / 4 : ℝ) : ℂ) * (rt2 z).1, by
    have : Continuous fun z => (rt2 z).1 := continuous_subtype_val.comp rt2.continuous
    fun_prop⟩
  have hsc : ∀ z, sc z ∈ ball w r := fun z => by
    rw [mem_ball, dist_eq_norm]
    change ‖w + ((r / 4 : ℝ) : ℂ) * (rt2 z).1 - w‖ < r
    rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    nlinarith [rt2_le z]
  have hsc1 : ∀ z, ‖z‖ ≤ 1 → sc z = w + ((r / 4 : ℝ) : ℂ) * z := fun z hz => by
    change w + _ * (rt2 z).1 = _; rw [rt2_eq (by linarith)]
  have hsc0 : sc 0 = w := by rw [hsc1 0 (by simp)]; simp
  have hrc : ((r / 4 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : r / 4 ≠ 0)
  have hran : range (f.comp sc) ⊆ range P.p := by
    rintro _ ⟨z, rfl⟩
    refine hPγ ((f.comp sc).comp (sg 0 z)) ?_ (fun t => (hrO (hsc _)).2) ⟨1, by simp⟩
    exact ⟨z0, by rw [hz0]; simp [hsc0]⟩
  obtain ⟨A, hA0, hA⟩ := P.lift (f.comp sc) hran z0 (by
    rw [hz0]; exact congrArg f hsc0.symm)
  have hAi : InjOn A (closedBall 0 1) := by
    intro z hz z' hz' e
    rw [mem_closedBall_zero_iff] at hz hz'
    have h2 : f (sc z) = f (sc z') := by
      have := congrArg P.p e; rwa [hA, hA] at this
    have h3 := hf (hO1 (hrO (hsc z)).1) (hO1 (hrO (hsc z')).1) h2
    rw [hsc1 z hz, hsc1 z' hz'] at h3
    exact mul_left_cancel₀ hrc (add_left_cancel h3)
  have h2 := P.po _ (disc_open A hAi)
  refine Filter.mem_of_superset (h2.mem_nhds ⟨A 0, mem_image_of_mem _ (mem_ball_self one_pos), by
    rw [hA]; exact congrArg f hsc0⟩) ?_
  rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
  rw [hA]
  exact mem_image_of_mem _ (hrO (hsc z)).1
namespace Gl
variable {Sg S : Type} [TopologicalSpace Sg] [TopologicalSpace S] {k : ℕ} (g : Gl Sg S k)
variable [CompactSpace Sg] [T2Space Sg] [T2Space S]
theorem uniq {H : Type*} [Group H] {T T' : C(I, S) → H} (hT : IsTr univ T) (hT' : IsTr univ T')
    (h : ∀ γ : C(I, ↥g.Fm), T (g.q.comp γ) = T' (g.q.comp γ)) (δ : C(I, S)) : T δ = T' δ := by
  obtain ⟨R, f, hRf, hf0, hfo, hfr, hf1⟩ := g.exists_retr
  let hc : Fin k → Set S := fun i => {s | ∃ b, ∃ x : ↥g.Fm, (∃ z, ‖z‖ < 3 / 2 ∧ x.1 = g.a (i, b) z) ∧
    g.q x = s}
  have hco : ∀ i, IsOpen (hc i) := by
    intro i
    rw [← g.q_quot.isOpen_preimage]
    have : g.q ⁻¹' hc i = ⋃ b, Subtype.val ⁻¹' (g.a (i, b) '' ball 0 (3 / 2)) := by
      ext x
      simp only [hc, mem_preimage, mem_ofPred_eq, mem_iUnion, mem_image, mem_ball_zero_iff]
      constructor
      · rintro ⟨b, y, ⟨z, hz, ey⟩, e⟩
        rcases (g.q_eq _ _).mp e with e | ⟨i', u', hu', e | e⟩
        · exact ⟨b, z, hz, by rw [← ey, e]⟩
        · have := g.a_inj _ _ _ _ (by linarith) (by linarith) (ey ▸ e.1)
          have hi : i = i' := congrArg Prod.fst this.1
          exact ⟨true, u', by linarith, hi ▸ e.2.symm⟩
        · have := g.a_inj _ _ _ _ (by linarith) (by linarith) (ey ▸ e.1)
          have hi : i = i' := congrArg Prod.fst this.1
          exact ⟨false, u', by linarith, hi ▸ e.2.symm⟩
      · rintro ⟨b, z, hz, e⟩
        exact ⟨b, x, ⟨z, hz, e.symm⟩, rfl⟩
    rw [this]
    exact isOpen_iUnion fun b => (g.a_open _ _ isOpen_ball (ball_subset_ball (by norm_num))).preimage
      continuous_subtype_val
  have hn1 : ∀ {u : ℂ}, ‖u‖ = 1 → 1 ≤ ‖u‖ ∧ ‖u‖ ≤ 2 := fun h => ⟨h.ge, by linarith⟩
  have hPc : ∀ i (δ : C(I, S)), range δ ⊆ hc i → T δ = T' δ := by
    intro i δ hδ
    let Gq : C(I × I, S) := ⟨fun p => R (p.1, δ p.2), by fun_prop⟩
    have hG0 : side₁ Gq 0 = δ := by
      ext t
      change R (0, δ t) = δ t
      obtain ⟨y, hy⟩ := g.q_surj (δ t)
      rw [← hy, hRf, hf0]
    have hside : ∀ t, T (side₂ Gq t) = T' (side₂ Gq t) := by
      intro t
      obtain ⟨y, hy⟩ := g.q_surj (δ t)
      have : side₂ Gq t = g.q.comp ⟨fun s => f (s, y), by fun_prop⟩ := by
        ext s
        change R (s, δ t) = g.q (f (s, y))
        rw [← hy, hRf]
      rw [this]; exact h _
    have hbot : T (side₁ Gq 1) = T' (side₁ Gq 1) := by
      let cf : C(S1, S) := g.q.comp (g.cS (i, false))
      have hcf : Function.Injective cf := by
        intro u u' e
        have hu := u.nm
        have hu' := u'.nm
        refine Subtype.ext ?_
        rcases (g.q_eq _ _).mp e with e | ⟨i', u1, hu1, e | e⟩
        · exact (g.a_inj _ _ _ _ (by linarith) (by linarith) (congrArg Subtype.val e)).2
        · have := g.a_inj _ _ _ _ (by linarith) (by linarith) e.2
          simp at this
        · have := g.a_inj _ _ _ _ (by linarith) (by linarith) e.1
          simp at this
      obtain ⟨δ', hδ'⟩ := lift_inj cf hcf (side₁ Gq 1) (fun t => by
        obtain ⟨b, x, ⟨z, hz, ex⟩, e⟩ := hδ (mem_range_self t)
        have hx : x = g.pt (i, b) z ⟨g.nb_ge ex, by linarith⟩ := Subtype.ext ex
        obtain ⟨u, hu, hu1, e'⟩ := hf1 (i, b) z ⟨g.nb_ge ex, by linarith⟩ hz.le
        refine ⟨⟨u, mem_sphere_zero_iff_norm.mpr hu1⟩, ?_⟩
        change g.q (g.pt (i, false) u (hn1 hu1)) = R (1, δ t)
        rw [← e, hRf, hx, e']
        exact g.q_pt i _ _ u _ hu1)
      have : side₁ Gq 1 = g.q.comp ((g.cS (i, false)).comp δ') := by ext t; exact (hδ' t).symm
      rw [this]; exact h _
    have e1 := hT.square Gq (subset_univ _)
    have e2 := hT'.square Gq (subset_univ _)
    rw [hG0] at e1 e2
    rw [← eq_mul_inv_iff_mul_eq] at e1 e2
    rw [e1, e2, hside, hside, hbot]
  let O : Option (Fin k) → Set S := fun o => o.elim g.O0 hc
  have hOo : ∀ o, IsOpen (O o) := by
    rintro (_ | i)
    · exact g.isOpen_O0
    · exact hco i
  refine path_induction (O := O) (RO.of_open hOo) (fun δ => T δ = T' δ) ?_ ?_ δ (fun s _ => ?_)
  · rintro (_ | i) γ hγ
    · obtain ⟨l, hl, -⟩ := g.exists_lift0
      have hγ0 : ∀ t, γ t ∈ g.O0 := fun t => hγ (mem_range_self t)
      have : γ = g.q.comp (l.comp ⟨fun t => ⟨γ t, hγ0 t⟩, by fun_prop⟩) := by
        ext t; exact (hl ⟨γ t, hγ0 t⟩).symm
      rw [this]; exact h _
    · exact hPc i γ hγ
  · intro γ a b c _ h1 h2
    rw [← hT.sub_mul (subset_univ _) a b c, ← hT'.sub_mul (subset_univ _) a b c, h1, h2]
  · by_cases h : s ∈ g.O0
    · exact mem_iUnion.mpr ⟨none, h⟩
    · obtain ⟨x, rfl⟩ := g.q_surj s
      rw [g.mem_O0] at h
      push Not at h
      obtain ⟨⟨i, b⟩, u, hu, e⟩ := h
      exact mem_iUnion.mpr ⟨some i, b, x, ⟨u, by linarith, e⟩, rfl⟩
end Gl
end g13
section g14
abbrev Rg := ↥{w : Dk | 2 / 3 ≤ ‖w.1‖}
def sd (b : Bool) (t : ℝ) : ℝ := bif b then 1 - t else t
theorem sd_mem (b : Bool) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : sd b t ∈ I := by
  cases b
  · exact ⟨h0, h1⟩
  · exact ⟨by change 0 ≤ 1 - t; linarith, by change 1 - t ≤ 1; linarith⟩
def yy (w : Rg) : ℝ := 3 / 2 * (1 - ‖w.1.1‖)
def mu (w : Rg) : ℝ := min 1 (4 * yy w)
def rr (p : I × Rg) : ℝ := 1 - p.1 / 2 * mu p.2
def hh (p : I × Rg) : ℝ := yy p.2 - p.1 / 2 * (1 - mu p.2)
theorem yy_mem (w : Rg) : 0 ≤ yy w ∧ yy w ≤ 1 / 2 := by
  have h1 : 2 / 3 ≤ ‖w.1.1‖ := w.2
  have h2 := Dk.norm_le w.1
  unfold yy; constructor <;> linarith
theorem mu_mem (w : Rg) : 0 ≤ mu w ∧ mu w ≤ 1 :=
  ⟨le_min zero_le_one (by linarith [(yy_mem w).1]), min_le_left _ _⟩
theorem rr_mem (p : I × Rg) : 1 / 2 ≤ rr p ∧ rr p ≤ 1 := by
  have h1 := mu_mem p.2
  have h2 := p.1.2.1
  have h3 := p.1.2.2
  unfold rr; constructor <;> nlinarith
theorem hh_mem (p : I × Rg) : -(1 / 2) ≤ hh p ∧ hh p ≤ yy p.2 := by
  have h1 := mu_mem p.2
  have h2 := p.1.2.1
  have h3 := p.1.2.2
  have h4 := yy_mem p.2
  unfold hh; constructor <;> nlinarith
theorem bend_inj {p p' : I × Rg} (h1 : rr p = rr p') (h2 : hh p = hh p') :
    yy p.2 = yy p'.2 ∧ p.1 = p'.1 := by
  have a1 := yy_mem p.2
  have a2 := yy_mem p'.2
  have b1 := p.1.2.1
  have b2 := p'.1.2.1
  unfold rr at h1
  unfold hh at h2
  have key : ∀ {y y' d d' : ℝ}, 0 ≤ y → 0 ≤ y' → 0 ≤ d → 0 ≤ d' → d * y = d' * y' →
      y - d / 2 = y' - d' / 2 → y = y' := by
    intro y y' d d' h1 h2 h3 h4 h5 h6
    rcases lt_trichotomy y y' with h | h | h
    · have : d < d' := by linarith
      nlinarith
    · exact h
    · have : d' < d := by linarith
      nlinarith
  suffices h : yy p.2 = yy p'.2 ∧ (p.1 : ℝ) = p'.1 from ⟨h.1, Subtype.ext h.2⟩
  unfold mu at h1 h2
  rcases le_total (4 * yy p.2) 1 with c | c <;> rcases le_total (4 * yy p'.2) 1 with c' | c'
  · rw [min_eq_right c, min_eq_right c'] at h1 h2
    have e := key a1.1 a2.1 b1 b2 (by linarith) (by linarith)
    exact ⟨e, by linarith⟩
  · rw [min_eq_right c, min_eq_left c'] at h1 h2
    have : yy p'.2 ≤ yy p.2 := by nlinarith
    have e1 : yy p.2 = 1 / 4 := by linarith
    have e2 : yy p'.2 = 1 / 4 := by linarith
    rw [e1] at h1
    exact ⟨by linarith, by linarith⟩
  · rw [min_eq_left c, min_eq_right c'] at h1 h2
    have : yy p.2 ≤ yy p'.2 := by nlinarith
    have e1 : yy p.2 = 1 / 4 := by linarith
    have e2 : yy p'.2 = 1 / 4 := by linarith
    rw [e2] at h1
    exact ⟨by linarith, by linarith⟩
  · rw [min_eq_left c, min_eq_left c'] at h1 h2
    exact ⟨by linarith, by linarith⟩
theorem Rg.pos (w : Rg) : 0 < ‖w.1.1‖ := lt_of_lt_of_le (by norm_num) (w.2 : 2 / 3 ≤ ‖w.1.1‖)
def scl (r : ℝ) (w : Rg) (h0 : 0 ≤ r) (h1 : r ≤ 1) : Dk := ⟨((r / ‖w.1.1‖ : ℝ) : ℂ) * w.1.1, by
  rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg
    (div_nonneg h0 w.pos.le), div_mul_cancel₀ _ w.pos.ne']; exact h1⟩
theorem scl_norm (r : ℝ) (w : Rg) (h0 : 0 ≤ r) (h1 : r ≤ 1) : ‖(scl r w h0 h1).1‖ = r := by
  change ‖((r / ‖w.1.1‖ : ℝ) : ℂ) * w.1.1‖ = r
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg h0 w.pos.le),
    div_mul_cancel₀ _ w.pos.ne']
theorem scl_inj {r : ℝ} {w w' : Rg} {h0 h1 h0' h1'} (hr : 0 < r) (h : scl r w h0 h1 = scl r w' h0' h1')
    (hn : ‖w.1.1‖ = ‖w'.1.1‖) : w = w' := by
  have e : ((r / ‖w.1.1‖ : ℝ) : ℂ) * w.1.1 = ((r / ‖w'.1.1‖ : ℝ) : ℂ) * w'.1.1 := congrArg Subtype.val h
  rw [hn] at e
  refine Subtype.ext (Subtype.ext (mul_left_cancel₀ ?_ e))
  exact_mod_cast (div_pos hr w'.pos).ne'
theorem yy_norm {w w' : Rg} (h : yy w = yy w') : ‖w.1.1‖ = ‖w'.1.1‖ := by
  unfold yy at h; linarith
theorem scl_cont {X : Type*} [TopologicalSpace X] {r : X → ℝ} {w : X → Rg} (hr : Continuous r)
    (hw : Continuous w) (h0 : ∀ x, 0 ≤ r x) (h1 : ∀ x, r x ≤ 1) :
    Continuous fun x => scl (r x) (w x) (h0 x) (h1 x) := by
  refine Continuous.subtype_mk ?_ _
  have : Continuous fun x => r x / ‖(w x).1.1‖ := hr.div (by fun_prop) fun x => (w x).pos.ne'
  exact (Complex.continuous_ofReal.comp this).mul (by fun_prop)
theorem yy_cont : Continuous yy := by unfold yy; fun_prop
theorem mu_cont : Continuous mu := by have := yy_cont; unfold mu; fun_prop
theorem rr_cont : Continuous rr := by have := mu_cont; unfold rr; fun_prop
theorem hh_cont : Continuous hh := by have := mu_cont; have := yy_cont; unfold hh; fun_prop
def dl (A h : ℝ) : ℝ := √((min h (1 / 4) - A) ^ 2 + A) - (min h (1 / 4) - A)
theorem dl_cont : Continuous fun p : ℝ × ℝ => dl p.1 p.2 := by unfold dl; fun_prop
theorem dl_ge {A h : ℝ} (hA : 0 ≤ A) (hh : h ≤ -(1 / 2)) : 1 ≤ dl A h := by
  unfold dl
  rw [min_eq_left (by linarith)]
  have h1 : |h - A| ≤ √((h - A) ^ 2 + A) := Real.abs_le_sqrt (by linarith)
  rw [abs_of_neg (by linarith)] at h1
  linarith
theorem dl_flat {d : ℝ} (hd : 0 ≤ d) : dl 0 (-(d / 2)) = d := by
  unfold dl
  rw [min_eq_left (by linarith), sub_zero, add_zero, Real.sqrt_sq_eq_abs, abs_neg,
    abs_of_nonneg (by linarith)]; ring
theorem dl_bend (p : I × Rg) : dl (1 - rr p) (hh p) = p.1 := by
  have a1 := yy_mem p.2
  have b1 := p.1.2.1
  have a3 := (hh_mem p).2
  have key : ∀ {m A y v : ℝ}, 0 ≤ y → 0 ≤ v → m - A = y - v → A = 4 * v * y →
      √((m - A) ^ 2 + A) - (m - A) = 2 * v := by
    intro m A y v h1 h2 h3 h4
    have : (m - A) ^ 2 + A = (y + v) ^ 2 := by rw [h3, h4]; ring
    rw [this, Real.sqrt_sq (by linarith), h3]; ring
  unfold dl
  rcases le_total (4 * yy p.2) 1 with c | c
  · have hm : mu p.2 = 4 * yy p.2 := min_eq_right c
    rw [min_eq_left (by linarith), key a1.1 (by linarith : 0 ≤ (p.1 : ℝ) / 2)]
    · ring
    · unfold rr hh; rw [hm]; ring
    · unfold rr; rw [hm]; ring
  · have hm : mu p.2 = 1 := min_eq_left c
    have h1 : hh p = yy p.2 := by unfold hh; rw [hm]; ring
    rw [min_eq_right (by linarith), key (y := 1 / 4) (by norm_num) (by linarith : 0 ≤ (p.1 : ℝ) / 2)]
    · ring
    · unfold rr; rw [hm]; ring
    · unfold rr; rw [hm]; ring
theorem bend_surj {w : Dk} {h : ℝ} (h2 : h ≤ 1 / 2) (hd : dl (1 - ‖w.1‖) h < 1) :
    ∃ (d : I) (w' : Rg), d.1 = dl (1 - ‖w.1‖) h ∧ rr (d, w') = ‖w.1‖ ∧ hh (d, w') = h ∧
      ∀ h0 h1, scl ‖w.1‖ w' h0 h1 = w := by
  set A := 1 - ‖w.1‖ with hA
  have hA0 : 0 ≤ A := by linarith [Dk.norm_le w]
  have hd0 : 0 ≤ dl A h := by
    unfold dl
    have := Real.abs_le_sqrt (show (min h (1 / 4) - A) ^ 2 ≤ (min h (1 / 4) - A) ^ 2 + A by linarith)
    linarith [le_abs_self (min h (1 / 4) - A)]
  obtain ⟨y, hy0, hy1, e1, e2⟩ : ∃ y, 0 ≤ y ∧ y ≤ 1 / 2 ∧ dl A h / 2 * min 1 (4 * y) = A ∧
      y - dl A h / 2 * (1 - min 1 (4 * y)) = h := by
    rcases le_total h (1 / 4) with c | c
    · set s0 := √((h - A) ^ 2 + A) with hs0
      have hsq : s0 ^ 2 = (h - A) ^ 2 + A := Real.sq_sqrt (by positivity)
      have hs1 : |h - A| ≤ s0 := Real.abs_le_sqrt (by linarith)
      have hs2 := neg_abs_le (h - A)
      have hD : dl A h = s0 - (h - A) := by unfold dl; rw [min_eq_left c]
      rw [hD] at hd hd0 ⊢
      have k1 : (s0 - (h - A)) * (s0 + (h - A)) = A := by linarith [mul_comm s0 (h - A), hsq, sq (h - A), sq s0, show (s0 - (h - A)) * (s0 + (h - A)) = s0 ^ 2 - (h - A) ^ 2 by ring]
      have h4 : 4 * ((s0 + (h - A)) / 2) ≤ 1 := by nlinarith
      refine ⟨(s0 + (h - A)) / 2, by linarith, by linarith, ?_, ?_⟩
      · rw [min_eq_right h4]; linarith
      · rw [min_eq_right h4]; linarith
    · have hD : dl A h = 2 * A := by
        unfold dl
        rw [min_eq_right c, show (1 / 4 - A) ^ 2 + A = (1 / 4 + A) ^ 2 by ring, Real.sqrt_sq (by linarith)]
        ring
      have h4 : (1 : ℝ) ≤ 4 * h := by linarith
      exact ⟨h, by linarith, h2, by rw [min_eq_left h4, hD]; ring, by rw [min_eq_left h4]; ring⟩
  have hw : 1 / 2 < ‖w.1‖ := by
    have : dl A h / 2 * min 1 (4 * y) ≤ dl A h / 2 := by
      have := min_le_left 1 (4 * y); nlinarith
    linarith
  have hn : ‖(((1 - 2 / 3 * y) / ‖w.1‖ : ℝ) : ℂ) * w.1‖ = 1 - 2 / 3 * y := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg (by linarith) (by linarith)),
      div_mul_cancel₀ _ (by linarith)]
  let w' : Rg := ⟨⟨(((1 - 2 / 3 * y) / ‖w.1‖ : ℝ) : ℂ) * w.1, mem_closedBall_zero_iff.mpr (by
    rw [hn]; linarith)⟩, by
      change 2 / 3 ≤ ‖(((1 - 2 / 3 * y) / ‖w.1‖ : ℝ) : ℂ) * w.1‖; rw [hn]; linarith⟩
  have hw' : ‖w'.1.1‖ = 1 - 2 / 3 * y := hn
  have hyw : yy w' = y := by unfold yy; rw [hw']; ring
  refine ⟨⟨dl A h, hd0, hd.le⟩, w', rfl, ?_, ?_, fun h0 h1 => Subtype.ext ?_⟩
  · unfold rr mu; rw [hyw]; change 1 - dl A h / 2 * _ = _; rw [e1]; linarith
  · unfold hh mu; rw [hyw]; exact e2
  · change ((‖w.1‖ / ‖w'.1.1‖ : ℝ) : ℂ) * ((((1 - 2 / 3 * y) / ‖w.1‖ : ℝ) : ℂ) * w.1) = w.1
    rw [hw', ← mul_assoc, ← Complex.ofReal_mul, div_mul_div_cancel₀ (by linarith), div_self (by linarith)]
    simp
namespace Body
variable {Sg V : Type} [TopologicalSpace Sg] [TopologicalSpace V] {k : ℕ} (b : Body Sg V k)
theorem end_eq (j : Fin k × Bool) (w : Dk) : b.h j.1 (⟨sd j.2 0, sd_mem _ le_rfl zero_le_one⟩, w) =
    b.e (b.a j w, 1) := by
  obtain ⟨i, c⟩ := j
  cases c
  · rw [← b.a0]; congr 1
  · rw [← b.a1]; congr 2; exact Subtype.ext (by simp [sd])
theorem a_inj' {j j' : Fin k × Bool} {w w' : Dk} (h : b.a j w = b.a j' w') : j = j' ∧ w = w' := by
  have h1 : b.h j.1 (⟨sd j.2 0, sd_mem _ le_rfl zero_le_one⟩, w) =
      b.h j'.1 (⟨sd j'.2 0, sd_mem _ le_rfl zero_le_one⟩, w') := by rw [end_eq, end_eq, h]
  by_cases hi : j.1 = j'.1
  · obtain ⟨i, c⟩ := j
    obtain ⟨i', c'⟩ := j'
    change i = i' at hi
    subst hi
    have h2 := b.h_inj i h1
    have h3 : sd c 0 = sd c' 0 := congrArg (fun p => (Prod.fst p).1) h2
    refine ⟨?_, (Prod.mk.inj h2).2⟩
    cases c <;> cases c' <;> simp [sd] at h3 ⊢
  · exact absurd h1 (b.h_disj _ _ hi _ _)
def Fl : Set Sg := {x | ∀ j (w : Dk), ‖w.1‖ < 1 → b.a j w ≠ x}
def F3 : Set Sg := {x | ∀ j (w : Dk), ‖w.1‖ < 2 / 3 → b.a j w ≠ x}
theorem Fl_sub : b.Fl ⊆ b.F3 := fun _ hx j w hw => hx j w (by linarith)
theorem F3_cases (x : ↥b.F3) : x.1 ∈ b.Fl ∨ ∃ j, ∃ w : Rg, ‖w.1.1‖ < 1 ∧ b.a j w.1 = x.1 := by
  by_cases h : x.1 ∈ b.Fl
  · exact Or.inl h
  · simp only [Fl, mem_ofPred_eq] at h
    push Not at h
    obtain ⟨j, w, hw, e⟩ := h
    exact Or.inr ⟨j, ⟨w, not_lt.mp fun h' => x.2 j w h' e⟩, hw, e⟩
theorem a_F3 (j : Fin k × Bool) (w : Rg) : b.a j w.1 ∈ b.F3 := fun j' w' h' e => by
  rw [(b.a_inj' e).2] at h'
  exact absurd (w.2 : 2 / 3 ≤ ‖w.1.1‖) (not_le.mpr h')
theorem a_Fl {j : Fin k × Bool} {w : Dk} (h : ‖w.1‖ = 1) : b.a j w ∈ b.Fl := fun j' w' h' e => by
  rw [(b.a_inj' e).2, h] at h'; exact lt_irrefl _ h'
variable [T2Space Sg] (hop : ∀ j (O : Set Dk), IsOpen O → (∀ w ∈ O, ‖w.1‖ < 1) → IsOpen (b.a j '' O))
include hop in
theorem glueF {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (f0 : C(X × ↥b.Fl, Y))
    (fw : Fin k × Bool → C(X × Rg, Y)) (hag : ∀ x j (w : Rg) (h : ‖w.1.1‖ = 1),
      fw j (x, w) = f0 (x, ⟨b.a j w.1, b.a_Fl h⟩)) :
    ∃ F : C(X × ↥b.F3, Y), (∀ x (y : ↥b.F3) (hy : y.1 ∈ b.Fl), F (x, y) = f0 (x, ⟨y.1, hy⟩)) ∧
      ∀ x j (w : Rg), F (x, ⟨b.a j w.1, b.a_F3 j w⟩) = fw j (x, w) := by
  let C : Option (Fin k × Bool) → Set (X × ↥b.F3) := fun o => o.elim {p | p.2.1 ∈ b.Fl}
    fun j => {p | ∃ w, b.a j w = p.2.1}
  have hFl : IsClosed b.Fl := by
    have : b.Fl = ⋂ j, (b.a j '' {w | ‖w.1‖ < 1})ᶜ := by
      ext x
      simp only [Fl, mem_ofPred_eq, mem_iInter, mem_compl_iff, mem_image, not_exists, not_and]
    rw [this]
    exact isClosed_iInter fun j => (hop j {w | ‖w.1‖ < 1} (isOpen_lt (by fun_prop) continuous_const)
      fun w hw => hw).isClosed_compl
  have hai : ∀ j, Function.Injective (b.a j) := fun j w w' e => (b.a_inj' e).2
  have hζ : ∀ j, ∃ ζ : C(↥(C (some j)), Dk), ∀ p, b.a j (ζ p) = p.1.2.1 := fun j =>
    lift_inj (b.a j) (hai j) ⟨fun p : ↥(C (some j)) => p.1.2.1, by fun_prop⟩ fun p => p.2
  choose ζ hζ using hζ
  have hζr : ∀ j p, 2 / 3 ≤ ‖(ζ j p).1‖ := fun j p => not_lt.mp fun h => p.1.2.2 j _ h (hζ j p)
  let f : ∀ o, C(↥(C o), Y) := fun o => match o with
    | none => f0.comp ⟨fun p : ↥(C none) => (p.1.1, ⟨p.1.2.1, p.2⟩), by fun_prop⟩
    | some j => (fw j).comp ⟨fun p : ↥(C (some j)) => (p.1.1, ⟨ζ j p, hζr j p⟩), by fun_prop⟩
  have hfs : ∀ j x (w : Rg), f (some j) ⟨(x, ⟨b.a j w.1, b.a_F3 j w⟩), ⟨w.1, rfl⟩⟩ = fw j (x, w) := by
    intro j x w
    refine congrArg (fun v => fw j (x, v)) (Subtype.ext ?_)
    exact hai j (hζ j ⟨(x, ⟨b.a j w.1, b.a_F3 j w⟩), ⟨w.1, rfl⟩⟩)
  obtain ⟨F, hF⟩ := glueFin C (by
      rintro (_ | j)
      · exact (hFl.preimage continuous_subtype_val).preimage continuous_snd
      · exact (((isCompact_range (b.a j).continuous).isClosed).preimage
          continuous_subtype_val).preimage continuous_snd) (fun p => by
      rcases b.F3_cases p.2 with h | ⟨j, w, -, e⟩
      · exact ⟨none, h⟩
      · exact ⟨some j, w.1, e⟩) f (by
      have key : ∀ j p (h1 : p ∈ C none) (h2 : p ∈ C (some j)), f none ⟨p, h1⟩ = f (some j) ⟨p, h2⟩ := by
        intro j p h1 h2
        have h3 := hζ j ⟨p, h2⟩
        have h4 : ‖(ζ j ⟨p, h2⟩).1‖ = 1 := le_antisymm (Dk.norm_le _) (not_lt.mp fun h => h1 j _ h h3)
        refine Eq.symm ((hag p.1 j ⟨ζ j ⟨p, h2⟩, hζr j ⟨p, h2⟩⟩ h4).trans ?_)
        exact congrArg (fun v => f0 (p.1, v)) (Subtype.ext h3)
      rintro (_ | j) (_ | j') p h1 h2
      · rfl
      · exact key _ _ _ _
      · exact (key _ _ _ _).symm
      · obtain ⟨w, e⟩ := id h1
        obtain ⟨w', e'⟩ := id h2
        have := (b.a_inj' (e.trans e'.symm)).1
        subst this
        rfl)
  exact ⟨F, fun x y hy => hF none (x, y) hy, fun x j w =>
    (hF (some j) (x, ⟨b.a j w.1, b.a_F3 j w⟩) ⟨w.1, rfl⟩).trans (hfs j x w)⟩
omit [T2Space Sg] in
theorem exists_W (j : Fin k × Bool) : ∃ W : C(I × Rg, V),
    (∀ p, 0 ≤ hh p → ∀ (h' : sd j.2 (hh p) ∈ I), W p = b.h j.1 (⟨sd j.2 (hh p), h'⟩,
      scl (rr p) p.2 (by linarith [(rr_mem p).1]) (rr_mem p).2)) ∧
    ∀ p, hh p ≤ 0 → ∀ (h' : 1 + hh p ∈ I), W p = b.e (b.a j (scl (rr p) p.2
      (by linarith [(rr_mem p).1]) (rr_mem p).2), ⟨1 + hh p, h'⟩) := by
  have hs := scl_cont rr_cont (continuous_snd : Continuous fun p : I × Rg => p.2)
    (fun p => by linarith [(rr_mem p).1]) (fun p => (rr_mem p).2)
  have hhc := hh_cont
  have h1 : ∀ p : I × Rg, 0 ≤ hh p → sd j.2 (hh p) ∈ I := fun p h =>
    sd_mem _ h (by linarith [(hh_mem p).2, (yy_mem p.2).2])
  have h2 : ∀ p : I × Rg, hh p ≤ 0 → 1 + hh p ∈ I := fun p h =>
    ⟨by linarith [(hh_mem p).1], by linarith⟩
  have hsd : Continuous (sd j.2) := by unfold sd; cases j.2 <;> simp <;> fun_prop
  let C : Bool → Set (I × Rg) := fun c => bif c then {p | 0 ≤ hh p} else {p | hh p ≤ 0}
  obtain ⟨F, hF⟩ := glueFin C (by
      rintro (_ | _)
      · exact isClosed_le hhc continuous_const
      · exact isClosed_le continuous_const hhc)
    (fun p => (le_total (hh p) 0).elim (fun h => ⟨false, h⟩) fun h => ⟨true, h⟩)
    (fun c => match c with
      | false => b.e.comp ⟨fun p : ↥(C false) => (b.a j (scl (rr p.1) p.1.2
          (by linarith [(rr_mem p.1).1]) (rr_mem p.1).2), ⟨1 + hh p.1, h2 p.1 p.2⟩),
          ((b.a j).continuous.comp (hs.comp continuous_subtype_val)).prodMk (Continuous.subtype_mk
            (continuous_const.add (hhc.comp continuous_subtype_val)) _)⟩
      | true => (b.h j.1).comp ⟨fun p : ↥(C true) => (⟨sd j.2 (hh p.1), h1 p.1 p.2⟩, scl (rr p.1) p.1.2
          (by linarith [(rr_mem p.1).1]) (rr_mem p.1).2), (Continuous.subtype_mk (hsd.comp
            (hhc.comp continuous_subtype_val)) _).prodMk (hs.comp continuous_subtype_val)⟩) (by
      have key : ∀ p (h1 : p ∈ C false) (h2' : p ∈ C true),
          b.e (b.a j (scl (rr p) p.2 (by linarith [(rr_mem p).1]) (rr_mem p).2), ⟨1 + hh p, h2 p h1⟩) =
          b.h j.1 (⟨sd j.2 (hh p), sd_mem _ h2' (by linarith [(hh_mem p).2, (yy_mem p.2).2])⟩,
            scl (rr p) p.2 (by linarith [(rr_mem p).1]) (rr_mem p).2) := by
        intro p h1 h2'
        have h0 : hh p = 0 := le_antisymm h1 h2'
        have := b.end_eq j (scl (rr p) p.2 (by linarith [(rr_mem p).1]) (rr_mem p).2)
        refine Eq.trans ?_ (this.symm.trans ?_)
        · refine congrArg (fun v => b.e (b.a j _, v)) (Subtype.ext ?_)
          change 1 + hh p = 1; rw [h0, add_zero]
        · refine congrArg (fun v => b.h j.1 (v, _)) (Subtype.ext ?_)
          change sd j.2 0 = sd j.2 (hh p); rw [h0]
      rintro (_ | _) (_ | _) p h1 h2'
      · rfl
      · exact key p h1 h2'
      · exact (key p h2' h1).symm
      · rfl)
  exact ⟨F, fun p h _ => hF true p h, fun p h _ => hF false p h⟩
def Pr (x x' : Sg) : Prop := ∃ (i : Fin k) (w : Dk), ‖w.1‖ = 2 / 3 ∧
  ((x = b.a (i, false) w ∧ x' = b.a (i, true) w) ∨ (x = b.a (i, true) w ∧ x' = b.a (i, false) w))
include hop in
theorem exists_Kt [CompactSpace Sg] [T2Space V] : ∃ F : C(I × ↥b.F3, V),
    (∀ d x x' (_ : b.Pr x.1 x'.1), F (d, x) = F (d, x')) ∧
    (∀ d x d' x', F (d, x) = F (d', x') → d = d' ∧ (x = x' ∨ b.Pr x.1 x'.1)) ∧
    (∀ d x y, F (d, x) ≠ b.e (y, 0)) ∧
    (∀ (x : ↥b.F3), x.1 ∈ b.Fl → F (0, x) = b.e (x.1, 1)) ∧
    (∀ j (w : Rg) (h : sd j.2 (yy w) ∈ I), F (0, ⟨b.a j w.1, b.a_F3 j w⟩) =
      b.h j.1 (⟨sd j.2 (yy w), h⟩, scl 1 w zero_le_one le_rfl)) ∧
    (∀ j (w : Rg) (h : sd j.2 (yy w) ∈ I), 1 / 4 ≤ yy w → F (1, ⟨b.a j w.1, b.a_F3 j w⟩) =
      b.h j.1 (⟨sd j.2 (yy w), h⟩, scl (1 / 2) w (by norm_num) (by norm_num))) ∧
    (∀ d x i (t : I) (z : Dk), 1 / 4 < t.1 → t.1 < 3 / 4 → F (d, x) = b.h i (t, z) → 1 / 2 ≤ ‖z.1‖) ∧
    ∃ δ : C(V, ℝ), (∀ d x, δ (F (d, x)) = d) ∧ ∀ v, δ v < 1 → ∃ d x, F (d, x) = v := by
  choose W hW1 hW2 using b.exists_W
  have hd : ∀ d : I, (1 : ℝ) - d / 2 ∈ I := fun d =>
    ⟨by linarith [d.2.2], by linarith [d.2.1]⟩
  obtain ⟨F, hFa, hFb⟩ := b.glueF hop (X := I)
    (b.e.comp ⟨fun p => (p.2.1, ⟨1 - p.1 / 2, hd p.1⟩), by fun_prop⟩) W (by
      intro d j w h
      have hy : yy w = 0 := by unfold yy; rw [h]; ring
      have hm : mu w = 0 := by unfold mu; rw [hy]; simp
      have h1 : hh (d, w) = -(d / 2) := by unfold hh; rw [hy, hm]; ring
      have h2 : rr (d, w) = 1 := by unfold rr; rw [hm]; ring
      have h3 : hh (d, w) ≤ 0 := by rw [h1]; linarith [d.2.1]
      rw [hW2 j (d, w) h3 ⟨by linarith [(hh_mem (d, w)).1], by linarith⟩]
      change b.e _ = b.e _
      refine congrArg b.e (Prod.ext (congrArg (b.a j) (Subtype.ext ?_)) (Subtype.ext ?_))
      · change ((rr (d, w) / ‖w.1.1‖ : ℝ) : ℂ) * w.1.1 = w.1.1
        rw [h2, h]; simp
      · change 1 + hh (d, w) = 1 - d / 2; rw [h1]; ring)
  have hFa' : ∀ d (x : ↥b.F3) (hx : x.1 ∈ b.Fl), F (d, x) = b.e (x.1, ⟨1 - d / 2, hd d⟩) :=
    fun d x hx => hFa d x hx
  have hsI : ∀ j : Fin k × Bool, ∀ p : I × Rg, 0 ≤ hh p → sd j.2 (hh p) ∈ I := fun j p h =>
    sd_mem _ h (by linarith [(hh_mem p).2, (yy_mem p.2).2])
  have hsJ : ∀ p : I × Rg, hh p ≤ 0 → 1 + hh p ∈ I := fun p h =>
    ⟨by linarith [(hh_mem p).1], by linarith⟩
  have hsd01 : ∀ c {t : ℝ} (h : sd c t ∈ I), 0 < t → t ≤ 1 / 2 → (⟨sd c t, h⟩ : I) ≠ 0 ∧
      (⟨sd c t, h⟩ : I) ≠ 1 := by
    intro c t h h0 h1
    constructor <;> intro e <;> have := congrArg Subtype.val e <;> cases c <;>
      simp only [sd, cond_true, cond_false, Icc.coe_zero, Icc.coe_one] at this <;> linarith
  have hsdi : ∀ {c c' : Bool} {t t' : ℝ}, t ≤ 1 / 2 → t' ≤ 1 / 2 → sd c t = sd c' t' →
      t = t' ∧ (c = c' ∨ t = 1 / 2) := by
    intro c c' t t' h1 h2 e
    cases c <;> cases c' <;> simp only [sd, cond_true, cond_false] at e
    · exact ⟨e, Or.inl rfl⟩
    · exact ⟨by linarith, Or.inr (by linarith)⟩
    · exact ⟨by linarith, Or.inr (by linarith)⟩
    · exact ⟨by linarith, Or.inl rfl⟩
  have hhalf : ∀ p : I × Rg, hh p = 1 / 2 → yy p.2 = 1 / 2 ∧ rr p = 1 - p.1 / 2 := by
    intro p h
    have h1 := (hh_mem p).2
    have h2 := (yy_mem p.2).2
    have h3 : yy p.2 = 1 / 2 := by linarith
    refine ⟨h3, ?_⟩
    unfold rr mu; rw [h3]; norm_num
  have hy23 : ∀ w : Rg, yy w = 1 / 2 → ‖w.1.1‖ = 2 / 3 := fun w h => by unfold yy at h; linarith
  have hpr : ∀ d (w : Rg) i, ‖w.1.1‖ = 2 / 3 → W (i, false) (d, w) = W (i, true) (d, w) := by
    intro d w i h
    have h1 : yy w = 1 / 2 := by unfold yy; rw [h]; norm_num
    have h2 : hh (d, w) = 1 / 2 := by unfold hh mu; rw [h1]; norm_num
    rw [hW1 (i, false) (d, w) (by rw [h2]; norm_num) (hsI (i, false) _ (by rw [h2]; norm_num)),
      hW1 (i, true) (d, w) (by rw [h2]; norm_num) (hsI (i, true) _ (by rw [h2]; norm_num))]
    refine congrArg (fun v => b.h i (v, _)) (Subtype.ext ?_)
    change hh (d, w) = 1 - hh (d, w); rw [h2]; norm_num
  have hWW : ∀ j w j' w' d d', yy w > 0 → yy w' > 0 → W j (d, w) = W j' (d', w') →
      d = d' ∧ ((j = j' ∧ w = w') ∨ (j.1 = j'.1 ∧ j ≠ j' ∧ w = w' ∧ ‖w.1.1‖ = 2 / 3)) := by
    intro j w j' w' d d' hy hy' e
    have fin : rr (d, w) = rr (d', w') → hh (d, w) = hh (d', w') →
        scl (rr (d, w)) w (by linarith [(rr_mem (d, w)).1]) (rr_mem (d, w)).2 =
          scl (rr (d', w')) w' (by linarith [(rr_mem (d', w')).1]) (rr_mem (d', w')).2 →
        d = d' ∧ w = w' := by
      intro h1 h2 h3
      obtain ⟨h4, h5⟩ := bend_inj h1 h2
      have a1 : 0 ≤ rr (d, w) := by linarith [(rr_mem (d, w)).1]
      have h6 : scl (rr (d, w)) w a1 (rr_mem (d, w)).2 = scl (rr (d, w)) w' a1 (rr_mem (d, w)).2 := by
        refine h3.trans (Subtype.ext ?_)
        change ((rr (d', w') / ‖w'.1.1‖ : ℝ) : ℂ) * w'.1.1 = ((rr (d, w) / ‖w'.1.1‖ : ℝ) : ℂ) * w'.1.1
        rw [h1]
      exact ⟨h5, scl_inj (by linarith [(rr_mem (d, w)).1]) h6 (yy_norm h4)⟩
    rcases lt_or_ge 0 (hh (d, w)) with h | h <;> rcases lt_or_ge 0 (hh (d', w')) with h' | h'
    · rw [hW1 j _ h.le (hsI j _ h.le), hW1 j' _ h'.le (hsI j' _ h'.le)] at e
      have hi : j.1 = j'.1 := by
        by_contra hi; exact b.h_disj _ _ hi _ _ e
      obtain ⟨i, c⟩ := j
      obtain ⟨i', c'⟩ := j'
      change i = i' at hi
      subst hi
      obtain ⟨e1, e2⟩ := Prod.mk.inj (b.h_inj _ e)
      have e3 : sd c (hh (d, w)) = sd c' (hh (d', w')) := congrArg Subtype.val e1
      have hle : ∀ p : I × Rg, hh p ≤ 1 / 2 := fun p => (hh_mem p).2.trans (yy_mem p.2).2
      obtain ⟨e4, e5⟩ := hsdi (hle _) (hle _) e3
      have e6 : rr (d, w) = rr (d', w') := by
        have := congrArg (fun v : Dk => ‖v.1‖) e2
        simpa only [scl_norm] using this
      obtain ⟨e7, e8⟩ := fin e6 e4 e2
      refine ⟨e7, ?_⟩
      by_cases hc : c = c'
      · exact Or.inl ⟨by rw [hc], e8⟩
      · refine Or.inr ⟨rfl, fun h => hc (congrArg Prod.snd h), e8, ?_⟩
        exact hy23 _ (hhalf (d, w) (e5.resolve_left hc)).1
    · rw [hW1 j _ h.le (hsI j _ h.le), hW2 j' _ h' (hsJ _ h')] at e
      have hne := hsd01 j.2 (hsI j _ h.le) h ((hh_mem _).2.trans (yy_mem _).2)
      exact absurd (b.h_e _ _ _ _ e) (not_or.mpr hne)
    · rw [hW2 j _ h (hsJ _ h), hW1 j' _ h'.le (hsI j' _ h'.le)] at e
      have hne := hsd01 j'.2 (hsI j' _ h'.le) h' ((hh_mem _).2.trans (yy_mem _).2)
      exact absurd (b.h_e _ _ _ _ e.symm) (not_or.mpr hne)
    · rw [hW2 j _ h (hsJ _ h), hW2 j' _ h' (hsJ _ h')] at e
      rcases b.e_inj _ _ e with e | ⟨e, -⟩
      · obtain ⟨e1, e2⟩ := Prod.mk.inj e
        obtain ⟨rfl, e3⟩ := b.a_inj' e1
        have e4 : 1 + hh (d, w) = 1 + hh (d', w') := congrArg Subtype.val e2
        have e6 : rr (d, w) = rr (d', w') := by
          have := congrArg (fun v : Dk => ‖v.1‖) e3
          simpa only [scl_norm] using this
        obtain ⟨e7, e8⟩ := fin e6 (by linarith) e3
        exact ⟨e7, Or.inl ⟨rfl, e8⟩⟩
      · have : 1 + hh (d, w) = 0 := congrArg Subtype.val e
        linarith [(hh_mem (d, w)).1]
  have hEW : ∀ d (x : ↥b.F3) (_ : x.1 ∈ b.Fl) j d' w, yy w > 0 → F (d, x) ≠ W j (d', w) := by
    intro d x hx j d' w hy e
    rw [hFa' d x hx] at e
    rcases lt_or_ge 0 (hh (d', w)) with h | h
    · rw [hW1 j _ h.le (hsI j _ h.le)] at e
      have hne := hsd01 j.2 (hsI j _ h.le) h ((hh_mem _).2.trans (yy_mem _).2)
      exact absurd (b.h_e _ _ _ _ e.symm) (not_or.mpr hne)
    · rw [hW2 j _ h (hsJ _ h)] at e
      rcases b.e_inj _ _ e with e | ⟨e, -⟩
      · have h1 := (Prod.mk.inj e).1
        have h2 : ¬ rr (d', w) < 1 := fun h' => hx j _ (by rw [scl_norm]; exact h') h1.symm
        have h3 : rr (d', w) = 1 := le_antisymm (rr_mem _).2 (not_lt.mp h2)
        have hm : 0 < mu w := lt_min one_pos (by linarith)
        have h4 : (d' : ℝ) = 0 := by
          unfold rr at h3
          have : (d' : ℝ) / 2 * mu w = 0 := by linarith
          rcases mul_eq_zero.mp this with h | h <;> linarith
        unfold hh at h; rw [h4] at h; linarith
      · have : 1 - (d : ℝ) / 2 = 0 := congrArg Subtype.val e
        linarith [d.2.2]
  have hc3 : ∀ x : ↥b.F3, x.1 ∈ b.Fl ∨ ∃ j, ∃ w : Rg, 0 < yy w ∧ x = ⟨b.a j w.1, b.a_F3 j w⟩ := by
    intro x
    rcases b.F3_cases x with h | ⟨j, w, hw, e⟩
    · exact Or.inl h
    · exact Or.inr ⟨j, w, by unfold yy; linarith, Subtype.ext e.symm⟩
  refine ⟨F, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro d ⟨x, hx⟩ ⟨x', hx'⟩ ⟨i, w, hw, ⟨e1, e2⟩ | ⟨e1, e2⟩⟩
    · subst e1; subst e2
      exact (hFb d (i, false) ⟨w, hw.ge⟩).trans ((hpr d ⟨w, hw.ge⟩ i hw).trans
        (hFb d (i, true) ⟨w, hw.ge⟩).symm)
    · subst e1; subst e2
      exact (hFb d (i, true) ⟨w, hw.ge⟩).trans ((hpr d ⟨w, hw.ge⟩ i hw).symm.trans
        (hFb d (i, false) ⟨w, hw.ge⟩).symm)
  · intro d x d' x' e
    rcases hc3 x with h | ⟨j, w, hy, rfl⟩ <;> rcases hc3 x' with h' | ⟨j', w', hy', rfl⟩
    · rw [hFa' d x h, hFa' d' x' h'] at e
      rcases b.e_inj _ _ e with e | ⟨e, -⟩
      · have h1 : 1 - (d : ℝ) / 2 = 1 - (d' : ℝ) / 2 := congrArg Subtype.val (Prod.mk.inj e).2
        exact ⟨Subtype.ext (by linarith), Or.inl (Subtype.ext (Prod.mk.inj e).1)⟩
      · have : 1 - (d : ℝ) / 2 = 0 := congrArg Subtype.val e
        linarith [d.2.2]
    · rw [hFb] at e; exact absurd e (hEW _ _ h _ _ _ hy')
    · rw [hFb] at e; exact absurd e.symm (hEW _ _ h' _ _ _ hy)
    · rw [hFb, hFb] at e
      obtain ⟨h1, ⟨rfl, rfl⟩ | ⟨h2, h3, rfl, h4⟩⟩ := hWW _ _ _ _ _ _ hy hy' e
      · exact ⟨h1, Or.inl rfl⟩
      · refine ⟨h1, Or.inr ⟨j.1, w.1, h4, ?_⟩⟩
        obtain ⟨i, c⟩ := j
        obtain ⟨i', c'⟩ := j'
        change i = i' at h2
        subst h2
        cases c <;> cases c'
        · exact absurd rfl h3
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
        · exact absurd rfl h3
  · intro d x y e
    rcases hc3 x with h | ⟨j, w, hy, rfl⟩
    · rw [hFa' d x h] at e
      rcases b.e_inj _ _ e with e | ⟨e, -⟩
      · have : 1 - (d : ℝ) / 2 = 0 := congrArg (fun p => (Prod.snd p).1) e
        linarith [d.2.2]
      · have : 1 - (d : ℝ) / 2 = 0 := congrArg Subtype.val e
        linarith [d.2.2]
    · rw [hFb] at e
      rcases le_total 0 (hh (d, w)) with h | h
      · rw [hW1 j _ h (hsI j _ h)] at e
        have := b.h_e' e
        rcases this with ⟨-, h1⟩ | ⟨-, h1⟩ <;> exact absurd (Prod.mk.inj h1).2 zero_ne_one
      · rw [hW2 j _ h (hsJ _ h)] at e
        have h1 : 1 + hh (d, w) = 0 := by
          rcases b.e_inj _ _ e with e | ⟨e, -⟩
          · exact congrArg (fun p => (Prod.snd p).1) e
          · exact congrArg Subtype.val e
        linarith [(hh_mem (d, w)).1]
  · intro x hx
    rw [hFa' 0 x hx]
    refine congrArg (fun v => b.e (x.1, v)) (Subtype.ext ?_)
    simp
  · intro j w h
    have h1 : hh (0, w) = yy w := by unfold hh; simp
    have h2 : rr (0, w) = 1 := by unfold rr; simp
    have h3 : 0 ≤ hh (0, w) := h1 ▸ (yy_mem w).1
    rw [hFb, hW1 j _ h3 (hsI j _ h3)]
    refine congrArg (b.h j.1) (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))
    · change sd j.2 (hh (0, w)) = _; rw [h1]
    · change ((_ / _ : ℝ) : ℂ) * _ = ((_ / _ : ℝ) : ℂ) * _; rw [h2]
  · intro j w h hy
    have hm : mu w = 1 := min_eq_left (by linarith)
    have h1 : hh (1, w) = yy w := by unfold hh; rw [hm]; ring
    have h2 : rr (1, w) = 1 / 2 := by unfold rr; rw [hm]; norm_num
    have h3 : 0 ≤ hh (1, w) := h1 ▸ (yy_mem w).1
    rw [hFb, hW1 j _ h3 (hsI j _ h3)]
    refine congrArg (b.h j.1) (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))
    · change sd j.2 (hh (1, w)) = _; rw [h1]
    · change ((_ / _ : ℝ) : ℂ) * _ = ((_ / _ : ℝ) : ℂ) * _; rw [h2]
  · intro d x i t z ht0 ht1 e
    have hne : ¬ (t = 0 ∨ t = 1) := by
      rintro (rfl | rfl)
      · simp at ht0; linarith
      · simp at ht1; linarith
    rcases hc3 x with h | ⟨j, w, hy, rfl⟩
    · rw [hFa' d x h] at e; exact absurd (b.h_e _ _ _ _ e.symm) hne
    · rw [hFb] at e
      rcases le_total 0 (hh (d, w)) with h | h
      · rw [hW1 j _ h (hsI j _ h)] at e
        have hi : j.1 = i := by by_contra hi; exact b.h_disj _ _ hi _ _ e
        subst hi
        rw [← (Prod.mk.inj (b.h_inj _ e)).2, scl_norm]; exact (rr_mem _).1
      · rw [hW2 j _ h (hsJ _ h)] at e; exact absurd (b.h_e _ _ _ _ e.symm) hne
  ·
    have hai : ∀ j, Function.Injective (b.a j) := fun j w w' e => (b.a_inj' e).2
    have hFl : IsClosed b.Fl := by
      have : b.Fl = ⋂ j, (b.a j '' {w | ‖w.1‖ < 1})ᶜ := by
        ext x
        simp only [Fl, mem_ofPred_eq, mem_iInter, mem_compl_iff, mem_image, not_exists, not_and]
      rw [this]
      exact isClosed_iInter fun j => (hop j {w | ‖w.1‖ < 1} (isOpen_lt (by fun_prop) continuous_const)
        fun w hw => hw).isClosed_compl
    let C : Option (Fin k × Bool) → Set Sg := fun o => o.elim b.Fl fun j => range (b.a j)
    choose ζ hζ using fun j => lift_inj (b.a j) (hai j) ⟨fun p : ↥(C (some j)) => p.1, by fun_prop⟩ fun p => p.2
    obtain ⟨A, hA⟩ := glueFin C (by
        rintro (_ | j)
        · exact hFl
        · exact (isCompact_range (b.a j).continuous).isClosed) (fun x => by
        by_cases h : x ∈ b.Fl
        · exact ⟨none, h⟩
        · simp only [Fl, mem_ofPred_eq] at h
          push Not at h
          obtain ⟨j, w, -, e⟩ := h
          exact ⟨some j, w, e⟩) (fun o => match o with
        | none => ContinuousMap.const _ (0 : ℝ)
        | some j => ⟨fun p => 1 - ‖(ζ j p).1‖, by fun_prop⟩) (by
        have key : ∀ j x (h1 : x ∈ C none) (h2 : x ∈ C (some j)), (0 : ℝ) = 1 - ‖(ζ j ⟨x, h2⟩).1‖ := by
          intro j x h1 h2
          have := not_lt.mp fun h => h1 j _ h (hζ j ⟨x, h2⟩)
          linarith [Dk.norm_le (ζ j ⟨x, h2⟩)]
        rintro (_ | j) (_ | j') x h1 h2
        · rfl
        · exact key _ _ h1 h2
        · exact (key _ _ h2 h1).symm
        · obtain ⟨w, e⟩ := id h1
          obtain ⟨w', e'⟩ := id h2
          have := (b.a_inj' (e.trans e'.symm)).1
          subst this; rfl)
    have hA0 : ∀ x ∈ b.Fl, A x = 0 := fun x hx => hA none x hx
    have hAj : ∀ j w, A (b.a j w) = 1 - ‖w.1‖ := fun j w => by
      refine (hA (some j) _ ⟨w, rfl⟩).trans ?_
      change 1 - ‖(ζ j ⟨b.a j w, ⟨w, rfl⟩⟩).1‖ = _
      rw [hai j (hζ j ⟨b.a j w, ⟨w, rfl⟩⟩)]
    have hdc := dl_cont
    let f1 : Sg × I → ℝ := fun p => dl (A p.1 * min 1 (2 * (p.2 : ℝ))) ((p.2 : ℝ) - 1)
    let f2 : Fin k → I × Dk → ℝ := fun _ p => dl (1 - ‖p.2.1‖) (min (p.1 : ℝ) (1 - (p.1 : ℝ)))
    have c1 : Continuous f1 := hdc.comp (f := fun p : Sg × I => (A p.1 * min 1 (2 * (p.2 : ℝ)),
      (p.2 : ℝ) - 1)) (by fun_prop)
    have c2 : ∀ i, Continuous (f2 i) := fun _ => hdc.comp (f := fun p : I × Dk =>
      (1 - ‖p.2.1‖, min (p.1 : ℝ) (1 - (p.1 : ℝ)))) (by fun_prop)
    obtain ⟨δ, hδ1, hδ2⟩ := b.desc f1 f2 c1 c2 (fun x y _ => by simp [f1])
      (fun i z => by simp [f1, f2, hAj]) (fun i z => by simp [f1, f2, hAj])
    have hmin : ∀ c {t : ℝ}, t ≤ 1 / 2 → min (sd c t) (1 - sd c t) = t := by
      intro c t h
      cases c
      · exact min_eq_left (by change t ≤ 1 - t; linarith)
      · change min (1 - t) (1 - (1 - t)) = t; rw [sub_sub_cancel]; exact min_eq_right (by linarith)
    refine ⟨δ, ?_, ?_⟩
    · intro d x
      rcases hc3 x with h | ⟨j, w, hy, rfl⟩
      · rw [hFa' d x h, hδ1]
        change dl (A x.1 * _) (1 - (d : ℝ) / 2 - 1) = d
        rw [hA0 _ h, zero_mul, show 1 - (d : ℝ) / 2 - 1 = -(d / 2) by ring]; exact dl_flat d.2.1
      · rw [hFb]
        rcases le_total 0 (hh (d, w)) with h | h
        · rw [hW1 j _ h (hsI j _ h), hδ2]
          change dl (1 - ‖(scl (rr (d, w)) w (by linarith [(rr_mem (d, w)).1]) (rr_mem (d, w)).2).1‖) (min (sd j.2 (hh (d, w))) (1 - sd j.2 (hh (d, w)))) = d
          rw [scl_norm, hmin _ ((hh_mem (d, w)).2.trans (yy_mem w).2)]; exact dl_bend (d, w)
        · rw [hW2 j _ h (hsJ _ h), hδ1]
          change dl (A (b.a j _) * min 1 (2 * (1 + hh (d, w)))) (1 + hh (d, w) - 1) = d
          rw [hAj, scl_norm, min_eq_left (by linarith [(hh_mem (d, w)).1]), mul_one, add_sub_cancel_left]
          exact dl_bend (d, w)
    · intro v hv
      rcases b.cover v with ⟨⟨x, s⟩, rfl⟩ | ⟨i, ⟨t, w⟩, rfl⟩
      · rw [hδ1] at hv
        change dl (A x * min 1 (2 * (s : ℝ))) (s - 1) < 1 at hv
        have hAx : 0 ≤ A x := by
          by_cases h : x ∈ b.Fl
          · rw [hA0 x h]
          · simp only [Fl, mem_ofPred_eq] at h
            push Not at h
            obtain ⟨j, w, -, rfl⟩ := h
            rw [hAj]; linarith [Dk.norm_le w]
        have hs : 1 / 2 < (s : ℝ) := by
          by_contra h
          have := dl_ge (mul_nonneg hAx (le_min zero_le_one (by linarith [s.2.1]) : (0 : ℝ) ≤ min 1 (2 * (s : ℝ))))
            (show (s : ℝ) - 1 ≤ -(1 / 2) by linarith)
          linarith
        rw [min_eq_left (by linarith), mul_one] at hv
        by_cases h : x ∈ b.Fl
        · refine ⟨⟨2 * (1 - s), by linarith [s.2.2], by linarith⟩, ⟨x, b.Fl_sub h⟩, ?_⟩
          rw [hFa' _ _ h]
          exact congrArg (fun r => b.e (x, r)) (Subtype.ext (by change 1 - 2 * (1 - (s : ℝ)) / 2 = s; ring))
        · simp only [Fl, mem_ofPred_eq] at h
          push Not at h
          obtain ⟨j, w, -, rfl⟩ := h
          rw [hAj] at hv
          obtain ⟨d, w', -, h2, h3, h4⟩ := bend_surj (by linarith [s.2.2]) hv
          refine ⟨d, ⟨b.a j w'.1, b.a_F3 j w'⟩, ?_⟩
          have h5 : hh (d, w') ≤ 0 := by rw [h3]; linarith [s.2.2]
          rw [hFb, hW2 j _ h5 (hsJ _ h5)]
          refine congrArg b.e (Prod.ext (congrArg (b.a j) ?_) (Subtype.ext ?_))
          · refine Eq.trans (Subtype.ext ?_) (h4 (norm_nonneg _) (Dk.norm_le _))
            change ((_ / _ : ℝ) : ℂ) * _ = ((_ / _ : ℝ) : ℂ) * _; rw [h2]
          · change 1 + hh (d, w') = s; rw [h3]; ring
      · rw [hδ2] at hv
        change dl (1 - ‖w.1‖) (min (t : ℝ) (1 - t)) < 1 at hv
        have key : ∀ c : Bool, ∀ y : ℝ, 0 ≤ y → y ≤ 1 / 2 → sd c y = t → min (t : ℝ) (1 - t) = y →
            ∃ d x, F (d, x) = b.h i (t, w) := by
          intro c y hy0 hy1 hy2 hy3
          rw [hy3] at hv
          obtain ⟨d, w', -, h2, h3, h4⟩ := bend_surj hy1 hv
          refine ⟨d, ⟨b.a (i, c) w'.1, b.a_F3 _ w'⟩, ?_⟩
          have h5 : 0 ≤ hh (d, w') := by rw [h3]; exact hy0
          rw [hFb, hW1 (i, c) _ h5 (hsI (i, c) _ h5)]
          refine congrArg (b.h i) (Prod.ext (Subtype.ext ?_) ?_)
          · change sd c (hh (d, w')) = t; rw [h3, hy2]
          · refine Eq.trans (Subtype.ext ?_) (h4 (norm_nonneg _) (Dk.norm_le _))
            change ((_ / _ : ℝ) : ℂ) * _ = ((_ / _ : ℝ) : ℂ) * _; rw [h2]
        rcases le_total (t : ℝ) (1 / 2) with h | h
        · exact key false t t.2.1 h rfl (min_eq_left (by linarith))
        · exact key true (1 - t) (by linarith [t.2.2]) (by linarith) (by simp [sd]) (min_eq_right (by linarith))
end Body
end g14
section g15
def mDn (z : ℂ) : ℝ := min (5 / 6) ((3 + max 1 ‖z‖) / 6) / max 1 ‖z‖
theorem mDn_in {z : ℂ} (h : ‖z‖ ≤ 1) : mDn z = 2 / 3 := by
  unfold mDn; rw [max_eq_left h, min_eq_right (by norm_num)]; norm_num
theorem mDn_out {z : ℂ} (h : 1 ≤ ‖z‖) (h2 : ‖z‖ ≤ 2) : mDn z = (3 + ‖z‖) / 6 / ‖z‖ := by
  unfold mDn; rw [max_eq_right h, min_eq_right (by linarith)]
theorem mDn_nn (z : ℂ) : 0 ≤ mDn z := by
  have : (1 : ℝ) ≤ max 1 ‖z‖ := le_max_left _ _
  unfold mDn; positivity
theorem mDn_norm (z : ℂ) : ‖((mDn z : ℝ) : ℂ) * z‖ ≤ 5 / 6 := by
  have h : (1 : ℝ) ≤ max 1 ‖z‖ := le_max_left _ _
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (mDn_nn z)]
  unfold mDn
  rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
  exact mul_le_mul (min_le_left _ _) (le_max_right _ _) (norm_nonneg _) (by norm_num)
def mD : C(ℂ, Dk) := ⟨fun z => ⟨((mDn z : ℝ) : ℂ) * z, mem_closedBall_zero_iff.mpr
  ((mDn_norm z).trans (by norm_num))⟩, by
  have : Continuous mDn := by
    unfold mDn
    exact Continuous.div (by fun_prop) (by fun_prop) fun z => (lt_of_lt_of_le one_pos (le_max_left _ _)).ne'
  fun_prop⟩
theorem mD_in {z : ℂ} (h : ‖z‖ ≤ 1) : (mD z).1 = ((2 / 3 : ℝ) : ℂ) * z := by
  change ((mDn z : ℝ) : ℂ) * z = _; rw [mDn_in h]
theorem mD_nin {z : ℂ} (h : ‖z‖ ≤ 1) : ‖(mD z).1‖ = 2 / 3 * ‖z‖ := by
  rw [mD_in h, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
theorem mD_nout {z : ℂ} (h : 1 ≤ ‖z‖) (h2 : ‖z‖ ≤ 2) : ‖(mD z).1‖ = (3 + ‖z‖) / 6 := by
  change ‖((mDn z : ℝ) : ℂ) * z‖ = _
  rw [mDn_out h h2, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    div_mul_cancel₀ _ (by linarith)]
def nD (w : Dk) : ℂ := (((6 * max (2 / 3) ‖w.1‖ - 3) / max (2 / 3) ‖w.1‖ : ℝ) : ℂ) * w.1
theorem nD_cont : Continuous nD := by
  unfold nD
  have : Continuous fun w : Dk => (6 * max (2 / 3) ‖w.1‖ - 3) / max (2 / 3) ‖w.1‖ :=
    Continuous.div (by fun_prop) (by fun_prop) fun w =>
      (lt_of_lt_of_le (by norm_num) (le_max_left _ _)).ne'
  fun_prop
theorem nD_mD {z : ℂ} (h : ‖z‖ ≤ 2) : nD (mD z) = z := by
  rcases le_total ‖z‖ 1 with h1 | h1
  · unfold nD
    rw [max_eq_left (by rw [mD_nin h1]; linarith), mD_in h1, ← mul_assoc, ← Complex.ofReal_mul]
    norm_num
  · have h2 := mD_nout h1 h
    unfold nD
    rw [h2, max_eq_right (by linarith)]
    change _ * (((mDn z : ℝ) : ℂ) * z) = z
    rw [mDn_out h1 h, ← mul_assoc, ← Complex.ofReal_mul]
    have : (6 * ((3 + ‖z‖) / 6) - 3) / ((3 + ‖z‖) / 6) * ((3 + ‖z‖) / 6 / ‖z‖) = 1 := by
      field_simp; ring
    rw [this]; simp
theorem mD_nD {w : Dk} (h : ‖w.1‖ < 5 / 6) : mD (nD w) = w := by
  have hn : ‖nD w‖ = (6 * max (2 / 3) ‖w.1‖ - 3) / max (2 / 3) ‖w.1‖ * ‖w.1‖ := by
    have : (2 / 3 : ℝ) ≤ max (2 / 3) ‖w.1‖ := le_max_left _ _
    unfold nD
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg (by linarith) (by linarith))]
  refine Subtype.ext ?_
  rcases le_total ‖w.1‖ (2 / 3) with h1 | h1
  · rw [max_eq_left h1] at hn
    rw [mD_in (by rw [hn]; norm_num; linarith)]
    unfold nD
    rw [max_eq_left h1, ← mul_assoc, ← Complex.ofReal_mul]; norm_num
  · have h0 : 0 < ‖w.1‖ := by linarith
    rw [max_eq_right h1, div_mul_cancel₀ _ h0.ne'] at hn
    change ((mDn (nD w) : ℝ) : ℂ) * nD w = w.1
    rw [mDn_out (by rw [hn]; linarith) (by rw [hn]; linarith), hn]
    unfold nD
    rw [max_eq_right h1, ← mul_assoc, ← Complex.ofReal_mul]
    have : (3 + (6 * ‖w.1‖ - 3)) / 6 / (6 * ‖w.1‖ - 3) * ((6 * ‖w.1‖ - 3) / ‖w.1‖) = 1 := by
      have : 6 * ‖w.1‖ - 3 ≠ 0 := by linarith
      field_simp; ring
    rw [this]; simp
theorem mD_open {O : Set ℂ} (hO : IsOpen O) (h2 : O ⊆ ball 0 2) : IsOpen (mD '' O) ∧
    ∀ w ∈ mD '' O, ‖w.1‖ < 1 := by
  have hlt : ∀ z ∈ O, ‖(mD z).1‖ < 5 / 6 := fun z hz => by
    have hz2 := mem_ball_zero_iff.mp (h2 hz)
    rcases le_total ‖z‖ 1 with h1 | h1
    · rw [mD_nin h1]; linarith
    · rw [mD_nout h1 hz2.le]; linarith
  refine ⟨?_, ?_⟩
  · have : mD '' O = {w : Dk | ‖w.1‖ < 5 / 6} ∩ nD ⁻¹' O := by
      ext w
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨hlt z hz, by rw [mem_preimage, nD_mD (mem_ball_zero_iff.mp (h2 hz)).le]; exact hz⟩
      · rintro ⟨h, h'⟩
        exact ⟨_, h', mD_nD h⟩
    rw [this]
    exact (isOpen_lt (by fun_prop) continuous_const).inter (hO.preimage nD_cont)
  · rintro _ ⟨z, hz, rfl⟩; exact (hlt z hz).trans (by norm_num)
theorem conv_pot {E D M H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace D]
    [TopologicalSpace M] [Group H] (r : C(E, D)) (i : C(D, E)) (hri : ∀ x, r (i x) = x)
    {T : C(I, M) → H} (hT : IsTr univ T) (f : C(D, M)) :
    ∃ θ : D → H, ∀ γ : C(I, D), T (f.comp γ) = (θ (γ 0))⁻¹ * θ (γ 1) := by
  refine ⟨fun x => T ((f.comp r).comp (sg 0 (i x))), fun γ => ?_⟩
  have h := star_pot (O := univ) (hT.comp (f.comp r)) (mem_univ 0) (convex_univ.starConvex (mem_univ 0))
    (i.comp γ) (subset_univ _)
  have e : (f.comp r).comp (i.comp γ) = f.comp γ := by
    ext t; exact congrArg f (hri _)
  rw [e] at h; exact h
def rD : C(ℂ, Dk) := ⟨fun z => ⟨((1 / max 1 ‖z‖ : ℝ) : ℂ) * z, by
  have h : (0 : ℝ) < max 1 ‖z‖ := lt_of_lt_of_le one_pos (le_max_left _ _)
  rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    div_mul_eq_mul_div, one_mul, div_le_one h]
  exact le_max_right _ _⟩, by
  have : Continuous fun z : ℂ => 1 / max 1 ‖z‖ := Continuous.div (by fun_prop) (by fun_prop)
    fun z => (lt_of_lt_of_le one_pos (le_max_left _ _)).ne'
  fun_prop⟩
theorem rD_eq (w : Dk) : rD w.1 = w := Subtype.ext (by
  change ((1 / max 1 ‖w.1‖ : ℝ) : ℂ) * w.1 = w.1
  rw [max_eq_left (Dk.norm_le w)]; simp)
def hf : I := ⟨1 / 2, by norm_num, by norm_num⟩
def cD : C(I, Dk) := ⟨fun t => ⟨circ t, mem_closedBall_zero_iff.mpr (norm_circ t).le⟩, by fun_prop⟩
namespace Body
variable {Sg S V : Type} [TopologicalSpace Sg] [TopologicalSpace S] [TopologicalSpace V] {k : ℕ}
  (b : Body Sg V k) [CompactSpace Sg] [T2Space Sg] [CompactSpace S] [T2Space S] [T2Space V]
  {B : Set V}
theorem initial (hop : ∀ j (O : Set Dk), IsOpen O → (∀ w ∈ O, ‖w.1‖ < 1) → IsOpen (b.a j '' O))
    (hB : ∀ v ∈ B, ∃ y, v = b.e (y, 0)) (K0 : C(S, V)) (hK0 : Function.Injective K0)
    (hS : ∀ v, v ∈ range K0 ↔ (∃ x ∈ b.Fl, v = b.e (x, 1)) ∨ ∃ i t, ∃ z : Dk, ‖z.1‖ = 1 ∧
      v = b.h i (t, z)) :
    ∃ g : Gl Sg S k, (∃ H : KH g V B, (∀ s, H.K (s, 0) = K0 s) ∧ ∀ A : Set S, IsOpen A →
      IsOpen {v | ∃ s ∈ A, ∃ d, 0 ≤ d ∧ d < 1 ∧ v = H.K (s, d)}) ∧
      (∀ i t, K0 (g.belt i t) = b.h i (hf, cD t)) ∧
      (∀ j z, g.a j z = b.a j (mD z)) ∧
      ∀ (H : Type) [Group H] (Y : C(I, V) → H), IsTr univ Y → ∃ G : Sg → H,
        (∀ γ : C(I, ↥g.Fm), Y (K0.comp (g.q.comp γ)) = (G (γ 0).1)⁻¹ * Y (b.top.comp (g.vl.comp γ)) *
          G (γ 1).1) ∧ ∀ i u, ‖u‖ = 1 →
          G (g.a (i, false) u) * (G (g.a (i, true) u))⁻¹ = Y (b.line i (mD u)) := by
  classical
  obtain ⟨F, hF1, hF2, hF3, hF4, hF5, hF6, hF7, δ, hδ1, hδ2⟩ := b.exists_Kt hop
  have hyI : ∀ (j : Fin k × Bool) (w : Rg), sd j.2 (yy w) ∈ I := fun j w =>
    sd_mem _ (yy_mem w).1 (by linarith [(yy_mem w).2])
  have hF3c : IsClosed b.F3 := by
    have : b.F3 = ⋂ j, (b.a j '' {w | ‖w.1‖ < 2 / 3})ᶜ := by
      ext x
      simp only [F3, mem_ofPred_eq, mem_iInter, mem_compl_iff, mem_image, not_exists, not_and]
    rw [this]
    exact isClosed_iInter fun j => (hop j {w | ‖w.1‖ < 2 / 3} (isOpen_lt (by fun_prop) continuous_const)
      fun w hw => lt_trans hw (by norm_num)).isClosed_compl
  have : CompactSpace ↥b.F3 := isCompact_iff_compactSpace.mp hF3c.isCompact
  obtain ⟨q, hq⟩ := lift_inj K0 hK0 (F.comp ⟨fun x : ↥b.F3 => ((0 : I), x), by fun_prop⟩) (fun x => by
    change F (0, x) ∈ range K0
    rw [hS]
    rcases b.F3_cases x with h | ⟨j, w, hw, e⟩
    · exact Or.inl ⟨x.1, h, hF4 x h⟩
    · right
      have : x = ⟨b.a j w.1, b.a_F3 j w⟩ := Subtype.ext e.symm
      rw [this, hF5 j w (hyI j w)]
      exact ⟨_, _, _, scl_norm _ _ _ _, rfl⟩)
  have hq' : ∀ x, K0 (q x) = F (0, x) := hq
  have hqe : ∀ x y, q x = q y ↔ x = y ∨ b.Pr x.1 y.1 := by
    intro x y
    constructor
    · intro e
      exact (hF2 0 x 0 y (by rw [← hq', ← hq', e])).2
    · rintro (rfl | h)
      · rfl
      · exact hK0 (by rw [hq', hq', hF1 0 x y h])
  have hqs : Function.Surjective q := by
    intro s
    rcases (hS (K0 s)).mp (mem_range_self s) with ⟨x, hx, e⟩ | ⟨i, t, z, hz, e⟩
    · exact ⟨⟨x, b.Fl_sub hx⟩, hK0 (by rw [hq', hF4 _ hx, e])⟩
    · have key : ∀ (c : Bool) (y : ℝ) (h0 : 0 ≤ y) (h1 : y ≤ 1 / 2), sd c y = t.1 → ∃ x, q x = s := by
        intro c y h0 h1 hy
        have hn : ‖((1 - 2 / 3 * y : ℝ) : ℂ) * z.1‖ = 1 - 2 / 3 * y := nrm (by linarith) hz
        let w : Rg := ⟨⟨((1 - 2 / 3 * y : ℝ) : ℂ) * z.1, mem_closedBall_zero_iff.mpr (by
          rw [hn]; linarith)⟩, by change 2 / 3 ≤ ‖((1 - 2 / 3 * y : ℝ) : ℂ) * z.1‖; rw [hn]; linarith⟩
        have hyw : yy w = y := by
          unfold yy
          change 3 / 2 * (1 - ‖((1 - 2 / 3 * y : ℝ) : ℂ) * z.1‖) = y
          rw [hn]; ring
        refine ⟨⟨b.a (i, c) w.1, b.a_F3 _ w⟩, hK0 ?_⟩
        rw [hq', hF5 (i, c) w (hyI _ w), e]
        refine congrArg (b.h i) (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))
        · change sd c (yy w) = t.1; rw [hyw, hy]
        · change ((1 / ‖((1 - 2 / 3 * y : ℝ) : ℂ) * z.1‖ : ℝ) : ℂ) * (((1 - 2 / 3 * y : ℝ) : ℂ) * z.1) = z.1
          rw [hn, ← mul_assoc, ← Complex.ofReal_mul, one_div, inv_mul_cancel₀ (by linarith)]; simp
      rcases le_total t.1 (1 / 2) with h | h
      · exact key false t.1 t.2.1 h rfl
      · exact key true (1 - t.1) (by linarith [t.2.2]) (by linarith) (by simp [sd])
  have hFe : ∀ x : Sg, (∀ j z, ‖z‖ < 1 → ((b.a j).comp mD) z ≠ x) ↔ x ∈ b.F3 := by
    intro x
    constructor
    · intro h j w hw e
      refine h j (nD w) ?_ (by change b.a j (mD (nD w)) = x; rw [mD_nD (by linarith), e])
      unfold nD
      rw [norm_mul, Complex.norm_real, max_eq_left hw.le]; norm_num; linarith
    · intro h j z hz e
      exact h j (mD z) (by rw [mD_nin hz.le]; linarith) e
  let g : Gl Sg S k :=
    { a := fun j => (b.a j).comp mD
      a_inj := fun j z j' z' hz hz' e => by
        obtain ⟨h1, h2⟩ := b.a_inj' (show b.a j (mD z) = b.a j' (mD z') from e)
        exact ⟨h1, by rw [← nD_mD hz, h2, nD_mD hz']⟩
      a_open := fun j O hO hO2 => by
        have : ((b.a j).comp mD) '' O = b.a j '' (mD '' O) := by rw [image_image]; rfl
        rw [this]
        exact hop j _ (mD_open hO hO2).1 (mD_open hO hO2).2
      q := q.comp ⟨fun x => ⟨x.1, (hFe x.1).mp x.2⟩, by fun_prop⟩
      q_surj := fun s => by
        obtain ⟨x, hx⟩ := hqs s
        exact ⟨⟨x.1, (hFe x.1).mpr x.2⟩, hx⟩
      q_eq := fun x y => by
        refine (hqe _ _).trans (or_congr ⟨fun h => Subtype.ext
          (show x.1 = y.1 from congrArg (fun w : ↥b.F3 => w.1) h), fun h => by rw [h]⟩ ?_)
        have hu : ∀ {u : ℂ}, ‖u‖ = 1 → ‖(mD u).1‖ = 2 / 3 := fun h => by
          rw [mD_nin h.le, h]; norm_num
        constructor
        · rintro ⟨i, w, hw, h⟩
          refine ⟨i, nD w, ?_, ?_⟩
          · unfold nD; rw [norm_mul, Complex.norm_real, max_eq_left hw.le, hw]; norm_num
          · have : mD (nD w) = w := mD_nD (by rw [hw]; norm_num)
            change (x.1 = b.a (i, false) (mD (nD w)) ∧ y.1 = b.a (i, true) (mD (nD w))) ∨
              (x.1 = b.a (i, true) (mD (nD w)) ∧ y.1 = b.a (i, false) (mD (nD w)))
            rw [this]; exact h
        · rintro ⟨i, u, hu', h⟩
          exact ⟨i, mD u, hu hu', h⟩ }
  have hgq : ∀ (x : Sg) (h : x ∈ g.Fm), g.q ⟨x, h⟩ = q ⟨x, (hFe x).mp h⟩ := fun x h => rfl
  let p0 : C(I × ↥b.F3, I × S) := ⟨Prod.map (id : I → I) q, continuous_id.prodMap q.continuous⟩
  have hquot : IsQuotientMap p0 := (p0.continuous.isClosedMap).isQuotientMap p0.continuous
    (Function.surjective_id.prodMap hqs)
  have hfac : Function.FactorsThrough F p0 := by
    rintro ⟨d, x⟩ ⟨d', x'⟩ e
    obtain ⟨e1, e2⟩ := Prod.mk.inj (show (d, q x) = (d', q x') from e)
    subst e1
    rcases (hqe _ _).mp e2 with rfl | h
    · rfl
    · exact hF1 d x x' h
  let KI : C(I × S, V) := hquot.lift F hfac
  have hKI : ∀ d x, KI (d, q x) = F (d, x) := fun d x =>
    congrFun (congrArg DFunLike.coe (hquot.lift_comp F hfac)) (d, x)
  have hpr : Continuous (projIcc (0 : ℝ) 1 zero_le_one) := continuous_projIcc
  let K : C(S × ℝ, V) := ⟨fun p => KI (projIcc 0 1 zero_le_one p.2, p.1), by fun_prop⟩
  have hK : ∀ x d (h0 : 0 ≤ d) (h1 : d ≤ 1), K (q x, d) = F (⟨d, h0, h1⟩, x) := fun x d h0 h1 => by
    change KI (projIcc 0 1 zero_le_one d, q x) = _
    rw [projIcc_of_mem zero_le_one ⟨h0, h1⟩, hKI]
  have hX1 : ∀ ρ : X1, 1 / 4 < 3 / 4 - ρ.1 / 4 ∧ 3 / 4 - ρ.1 / 4 < 1 / 2 := fun ρ =>
    ⟨by linarith [ρ.2.2], by linarith [ρ.2.1]⟩
  have hsI : ∀ (c : Bool) (ρ : X1), sd c (3 / 4 - ρ.1 / 4) ∈ I := fun c ρ =>
    sd_mem _ (by linarith [(hX1 ρ).1]) (by linarith [(hX1 ρ).2])
  have hsdc : ∀ c, Continuous (sd c) := fun c => by unfold sd; cases c <;> simp <;> fun_prop
  let hv : Dk → Dk := fun z => ⟨((1 / 2 : ℝ) : ℂ) * z.1, by
    rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
    linarith [Dk.norm_le z]⟩
  have hvn : ∀ z, ‖(hv z).1‖ = ‖z.1‖ / 2 := fun z => by
    change ‖((1 / 2 : ℝ) : ℂ) * z.1‖ = _
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]; ring
  have hBn : ∀ i t z, b.h i (t, z) ∉ B := fun i t z h => by
    obtain ⟨y, hy⟩ := hB _ h
    rcases b.h_e' hy with ⟨-, h⟩ | ⟨-, h⟩ <;> exact zero_ne_one (Prod.mk.inj h).2
  have hKinj : ∀ s s' d d', 0 ≤ d → d ≤ 1 → 0 ≤ d' → d' ≤ 1 → K (s, d) = K (s', d') → s = s' ∧ d = d' := by
    intro s s' d d' a1 a2 a3 a4 e
    obtain ⟨x, rfl⟩ := hqs s
    obtain ⟨x', rfl⟩ := hqs s'
    rw [hK x d a1 a2, hK x' d' a3 a4] at e
    obtain ⟨e1, e2⟩ := hF2 _ _ _ _ e
    exact ⟨(hqe _ _).mpr e2, congrArg Subtype.val e1⟩
  refine ⟨g, ⟨KH.mk K hKinj ?_ (fun l => (b.h l.1).comp ⟨fun p => (⟨sd l.2 (3 / 4 - p.1.1 / 4), hsI l.2 p.1⟩,
    hv p.2), ?_⟩) ?_ ?_ ?_ ?_, fun s => ?_, fun A hA => ?_⟩, fun i t => ?_, fun _ _ => rfl, ?_⟩
  · intro s d a1 a2 h
    obtain ⟨x, rfl⟩ := hqs s
    rw [hK x d a1 a2] at h
    obtain ⟨y, hy⟩ := hB _ h
    exact hF3 _ _ _ hy
  · have h1 := hsdc l.2
    refine (Continuous.subtype_mk (h1.comp (by fun_prop)) _).prodMk ?_
    exact Continuous.subtype_mk (by fun_prop) _
  · rintro ⟨i, c⟩ ⟨i', c'⟩ ⟨ρ, z⟩ ⟨ρ', z'⟩ e
    change b.h i (⟨sd c (3 / 4 - ρ.1 / 4), hsI c ρ⟩, hv z) =
      b.h i' (⟨sd c' (3 / 4 - ρ'.1 / 4), hsI c' ρ'⟩, hv z') at e
    have hi : i = i' := by by_contra hi; exact b.h_disj _ _ hi _ _ e
    subst hi
    obtain ⟨e1, e2⟩ := Prod.mk.inj (b.h_inj _ e)
    have e3 : sd c (3 / 4 - ρ.1 / 4) = sd c' (3 / 4 - ρ'.1 / 4) := congrArg Subtype.val e1
    have h1 := hX1 ρ
    have h2 := hX1 ρ'
    have e4 : c = c' ∧ ρ.1 = ρ'.1 := by
      cases c <;> cases c' <;> simp only [sd, cond_true, cond_false] at e3
      · exact ⟨rfl, by linarith⟩
      · exfalso; linarith
      · exfalso; linarith
      · exact ⟨rfl, by linarith⟩
    have e5 : ((1 / 2 : ℝ) : ℂ) * z.1 = ((1 / 2 : ℝ) : ℂ) * z'.1 := congrArg Subtype.val e2
    exact ⟨by rw [e4.1], Prod.ext (Subtype.ext e4.2) (Subtype.ext (mul_left_cancel₀ (by norm_num) e5))⟩
  · rintro ⟨i, c⟩ ⟨ρ, z⟩ s d a1 a2 e
    obtain ⟨x, rfl⟩ := hqs s
    rw [hK x d a1 a2] at e
    have h1 := hX1 ρ
    have h2 := hF7 _ x i ⟨sd c (3 / 4 - ρ.1 / 4), hsI c ρ⟩ (hv z)
      (by change 1 / 4 < sd c _; cases c <;> simp only [sd, cond_true, cond_false] <;> linarith)
      (by change sd c _ < 3 / 4; cases c <;> simp only [sd, cond_true, cond_false] <;> linarith) e.symm
    rw [hvn] at h2
    exact le_antisymm (Dk.norm_le z) (by linarith)
  · rintro ⟨i, c⟩ ⟨ρ, z⟩ w h1 h2 hz hw
    change ‖z.1‖ = 1 at hz
    have hρ := ρ.2.1
    have hn : ‖w‖ = ρ.1 := by rw [hw]; exact nrm (by linarith) hz
    have hm := mD_nout h1 h2
    let w' : Rg := ⟨mD w, by change 2 / 3 ≤ ‖(mD w).1‖; rw [hm]; linarith⟩
    have hyw : yy w' = 3 / 4 - ρ.1 / 4 := by
      unfold yy; change 3 / 2 * (1 - ‖(mD w).1‖) = _; rw [hm, hn]; ring
    rw [hgq]
    refine Eq.trans ?_ (hK _ 1 zero_le_one le_rfl).symm
    refine Eq.trans ?_ (hF6 (i, c) w' (hyI _ w') (by rw [hyw]; exact (hX1 ρ).1.le)).symm
    refine congrArg (b.h i) (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))
    · change sd c _ = sd c (yy w'); rw [hyw]
    · change ((1 / 2 : ℝ) : ℂ) * z.1 = ((1 / 2 / ‖(mD w).1‖ : ℝ) : ℂ) * (((mDn w : ℝ) : ℂ) * w)
      rw [hm, mDn_out h1 h2, hn, hw]
      change _ = _ * (_ * ((ρ.1 : ℂ) * z.1))
      rw [← mul_assoc, ← mul_assoc, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
      congr 2
      have : ρ.1 ≠ 0 := by linarith
      field_simp
  · rintro l p; exact hBn _ _ _
  · obtain ⟨x, rfl⟩ := hqs s
    exact (hK x 0 le_rfl zero_le_one).trans (hq' x).symm
  · have e : {v | ∃ s ∈ A, ∃ d, 0 ≤ d ∧ d < 1 ∧ v = K (s, d)} = {v | δ v < 1} \ K '' (Aᶜ ×ˢ Icc 0 1) := by
      ext v
      constructor
      · rintro ⟨s, hs, d, h0, h1, rfl⟩
        refine ⟨?_, ?_⟩
        · obtain ⟨x, rfl⟩ := hqs s
          change δ _ < 1; rw [hK x d h0 h1.le, hδ1]; exact h1
        · rintro ⟨⟨s', d'⟩, ⟨hs', hd'⟩, e⟩
          exact hs' ((hKinj _ _ _ _ hd'.1 hd'.2 h0 h1.le e).1 ▸ hs)
      · rintro ⟨h1, h2⟩
        obtain ⟨d, x, rfl⟩ := hδ2 v h1
        have h3 : K (q x, d) = F (d, x) := hK x d d.2.1 d.2.2
        refine ⟨q x, by_contra fun h => h2 ⟨(q x, d), ⟨h, d.2⟩, h3⟩, d, d.2.1, ?_, h3.symm⟩
        have h4 : δ (F (d, x)) < 1 := h1
        rwa [hδ1] at h4
    change IsOpen {v | ∃ s ∈ A, ∃ d, 0 ≤ d ∧ d < 1 ∧ v = K (s, d)}
    rw [e]
    exact (isOpen_lt δ.continuous continuous_const).sdiff
      (((hA.isClosed_compl.isCompact).prod isCompact_Icc).image K.continuous).isClosed
  · have hn := norm_circ t
    let w : Rg := ⟨mD (circ t), by change 2 / 3 ≤ ‖(mD (circ t)).1‖; rw [mD_nin hn.le, hn]; norm_num⟩
    have hy : yy w = 1 / 2 := by
      unfold yy; change 3 / 2 * (1 - ‖(mD (circ t)).1‖) = _; rw [mD_nin hn.le, hn]; norm_num
    refine (hq' _).trans ((hF5 (i, false) w (hyI _ w)).trans ?_)
    refine congrArg (b.h i) (Prod.ext (Subtype.ext hy) (Subtype.ext ?_))
    change ((1 / ‖(mD (circ t)).1‖ : ℝ) : ℂ) * (mD (circ t)).1 = circ t
    rw [mD_nin hn.le, hn, mD_in hn.le, ← mul_assoc, ← Complex.ofReal_mul]; norm_num
  · intro H _ Y hY
    let rI : C(ℝ × ℂ, I × Dk) := ⟨fun p => (projIcc 0 1 zero_le_one p.1, rD p.2), by fun_prop⟩
    choose Ξ hΞ using fun i => conv_pot rI ⟨fun p : I × Dk => (p.1.1, p.2.1), by fun_prop⟩ (fun p =>
      Prod.ext (projIcc_val zero_le_one p.1) (rD_eq p.2)) hY (b.h i)
    have hsy : ∀ (c : Bool) (ς : I) (w : Rg), sd c (ς * yy w) ∈ I := fun c ς w => by
      have h1 := yy_mem w
      refine sd_mem _ (mul_nonneg ς.2.1 h1.1) ?_
      nlinarith [ς.2.1, ς.2.2]
    have hsr : ∀ (ς : I) (w : Rg), 0 ≤ ‖w.1.1‖ + ς * (1 - ‖w.1.1‖) ∧ ‖w.1.1‖ + ς * (1 - ‖w.1.1‖) ≤ 1 :=
      fun ς w => by
      have h1 := Dk.norm_le w.1
      have h2 := ς.2.1
      have h3 := ς.2.2
      constructor <;> nlinarith [norm_nonneg w.1.1]
    let Pw : Fin k × Bool → C(I × Rg, V) := fun j => (b.h j.1).comp ⟨fun p =>
      (⟨sd j.2 (p.1 * yy p.2), hsy j.2 p.1 p.2⟩, scl _ p.2 (hsr p.1 p.2).1 (hsr p.1 p.2).2), by
        have h1 := yy_cont
        refine (Continuous.subtype_mk ((hsdc j.2).comp (by fun_prop)) _).prodMk ?_
        exact scl_cont (by fun_prop) continuous_snd _ _⟩
    have hends : ∀ j (w : Rg), b.h j.1 (⟨sd j.2 0, sd_mem _ le_rfl zero_le_one⟩, w.1) =
        b.e (b.a j w.1, 1) := fun j w => b.end_eq j w.1
    have hscl1 : ∀ (w : Rg) h0 h1, scl ‖w.1.1‖ w h0 h1 = w.1 := fun w h0 h1 => Subtype.ext (by
      change ((‖w.1.1‖ / ‖w.1.1‖ : ℝ) : ℂ) * w.1.1 = w.1.1
      rw [div_self w.pos.ne']; simp)
    obtain ⟨P, hP1, hP2⟩ := b.glueF hop (X := I) (b.e.comp ⟨fun p => (p.2.1, 1), by fun_prop⟩) Pw (by
      intro ς j w h
      have hy : yy w = 0 := by unfold yy; rw [h]; ring
      refine Eq.trans ?_ (hends j w)
      refine congrArg (b.h j.1) (Prod.ext (Subtype.ext ?_) ?_)
      · change sd j.2 (ς * yy w) = _; rw [hy, mul_zero]
      · refine Eq.trans (Subtype.ext ?_) (hscl1 w (norm_nonneg _) h.le)
        change ((_ / _ : ℝ) : ℂ) * _ = ((_ / _ : ℝ) : ℂ) * _
        congr 3; rw [h]; ring)
    have hP0 : ∀ x, P (0, x) = b.e (x.1, 1) := by
      intro x
      rcases b.F3_cases x with h | ⟨j, w, hw, e⟩
      · exact hP1 0 x h
      · have : x = ⟨b.a j w.1, b.a_F3 j w⟩ := Subtype.ext e.symm
        rw [this, hP2]
        refine Eq.trans ?_ (hends j w)
        refine congrArg (b.h j.1) (Prod.ext (Subtype.ext ?_) ?_)
        · change sd j.2 (((0 : I) : ℝ) * yy w) = _; rw [Icc.coe_zero, zero_mul]
        · refine Eq.trans (Subtype.ext ?_) (hscl1 w (norm_nonneg _) (Dk.norm_le _))
          change ((_ / _ : ℝ) : ℂ) * _ = ((_ / _ : ℝ) : ℂ) * _
          congr 3; rw [Icc.coe_zero]; ring
    have hP3 : ∀ x, P (1, x) = K0 (q x) := by
      intro x
      rw [hq']
      rcases b.F3_cases x with h | ⟨j, w, hw, e⟩
      · rw [hF4 x h]; exact hP1 1 x h
      · have : x = ⟨b.a j w.1, b.a_F3 j w⟩ := Subtype.ext e.symm
        rw [this, hP2, hF5 j w (hyI j w)]
        refine congrArg (b.h j.1) (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))
        · change sd j.2 (((1 : I) : ℝ) * yy w) = _; rw [Icc.coe_one, one_mul]
        · change ((_ / _ : ℝ) : ℂ) * _ = ((_ / _ : ℝ) : ℂ) * _
          congr 3; rw [Icc.coe_one]; ring
    let G : ↥b.F3 → H := fun x => Y (P.comp ⟨fun ς : I => (ς, x), by fun_prop⟩)
    have hsq : ∀ γ : C(I, ↥b.F3), Y (K0.comp (q.comp γ)) =
        (G (γ 0))⁻¹ * Y (b.top.comp ⟨fun t => (γ t).1, by fun_prop⟩) * G (γ 1) := by
      intro γ
      have h := hY.square (P.comp ⟨fun p : I × I => (p.1, γ p.2), by fun_prop⟩) (subset_univ _)
      have e0 : side₁ (P.comp ⟨fun p : I × I => (p.1, γ p.2), by fun_prop⟩) 0 =
          b.top.comp ⟨fun t => (γ t).1, by fun_prop⟩ := by ext t; exact hP0 (γ t)
      have e1 : side₁ (P.comp ⟨fun p : I × I => (p.1, γ p.2), by fun_prop⟩) 1 =
          K0.comp (q.comp γ) := by ext t; exact hP3 (γ t)
      rw [e0, e1] at h
      change _ * G (γ 1) = G (γ 0) * _ at h
      rw [mul_assoc, h]; group
    refine ⟨fun x => if h : x ∈ b.F3 then G ⟨x, h⟩ else 1, fun γ => ?_, fun i u hu => ?_⟩
    · dsimp only
      rw [dif_pos ((hFe _).mp (γ 0).2), dif_pos ((hFe _).mp (γ 1).2)]
      exact hsq ⟨fun t => ⟨(γ t).1, (hFe _).mp (γ t).2⟩, by fun_prop⟩
    · have hw : ‖(mD u).1‖ = 2 / 3 := by rw [mD_nin hu.le, hu]; norm_num
      let w : Rg := ⟨mD u, hw.ge⟩
      have hy : yy w = 1 / 2 := by unfold yy; change 3 / 2 * (1 - ‖(mD u).1‖) = _; rw [hw]; norm_num
      have h1 : ∀ c, G ⟨b.a (i, c) w.1, b.a_F3 _ w⟩ = (Ξ i (⟨sd c 0, sd_mem _ le_rfl zero_le_one⟩, w.1))⁻¹ *
          Ξ i (⟨1 / 2, by norm_num, by norm_num⟩, scl 1 w zero_le_one le_rfl) := by
        intro c
        let ζ : C(I, I × Dk) := ⟨fun ς => (⟨sd c (ς * yy w), hsy c ς w⟩, scl _ w (hsr ς w).1 (hsr ς w).2), by
          refine (Continuous.subtype_mk ((hsdc c).comp (by fun_prop)) _).prodMk ?_
          exact scl_cont (by fun_prop) continuous_const _ _⟩
        have e : P.comp ⟨fun ς : I => (ς, (⟨b.a (i, c) w.1, b.a_F3 _ w⟩ : ↥b.F3)), by fun_prop⟩ =
            (b.h i).comp ζ := by ext ς; exact hP2 ς (i, c) w
        change Y _ = _
        rw [e, hΞ]
        have z0 : ζ 0 = (⟨sd c 0, sd_mem _ le_rfl zero_le_one⟩, w.1) := by
          refine Prod.ext (Subtype.ext ?_) ?_
          · change sd c (((0 : I) : ℝ) * yy w) = _; rw [Icc.coe_zero, zero_mul]
          · refine Eq.trans (Subtype.ext ?_) (hscl1 w (norm_nonneg _) (Dk.norm_le _))
            change ((_ / _ : ℝ) : ℂ) * _ = ((_ / _ : ℝ) : ℂ) * _
            congr 3; rw [Icc.coe_zero]; ring
        have z1 : ζ 1 = (⟨1 / 2, by norm_num, by norm_num⟩, scl 1 w zero_le_one le_rfl) := by
          refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
          · change sd c (((1 : I) : ℝ) * yy w) = 1 / 2
            rw [Icc.coe_one, one_mul, hy]; cases c <;> norm_num [sd]
          · change ((_ / _ : ℝ) : ℂ) * _ = ((_ / _ : ℝ) : ℂ) * _
            congr 3; rw [Icc.coe_one]; ring
        rw [z0, z1]
      have h2 : Y (b.line i w.1) = (Ξ i (0, w.1))⁻¹ * Ξ i (1, w.1) :=
        hΞ i ⟨fun t => (t, w.1), by fun_prop⟩
      have e0 : (⟨sd false 0, sd_mem _ le_rfl zero_le_one⟩ : I) = 0 := Subtype.ext rfl
      have e1 : (⟨sd true 0, sd_mem _ le_rfl zero_le_one⟩ : I) = 1 := Subtype.ext (by simp [sd])
      change (if h : b.a (i, false) w.1 ∈ b.F3 then G ⟨_, h⟩ else 1) *
        (if h : b.a (i, true) w.1 ∈ b.F3 then G ⟨_, h⟩ else 1)⁻¹ = Y (b.line i w.1)
      rw [dif_pos (b.a_F3 _ w), dif_pos (b.a_F3 _ w), h1 false, h1 true, e0, e1, h2]
      group
def Cmp (b : Body Sg V k) (g : Gl Sg S k) (K0 : C(S, V)) : Prop := (∀ j z, g.a j z = b.a j (mD z)) ∧
  ∀ (H : Type) [Group H] (Y : C(I, V) → H), IsTr univ Y → ∃ G : Sg → H,
    (∀ γ : C(I, ↥g.Fm), Y (K0.comp (g.q.comp γ)) = (G (γ 0).1)⁻¹ * Y (b.top.comp (g.vl.comp γ)) *
      G (γ 1).1) ∧ ∀ i u, ‖u‖ = 1 → G (g.a (i, false) u) * (G (g.a (i, true) u))⁻¹ = Y (b.line i (mD u))
omit [CompactSpace S] in
theorem extS {b : Body Sg V k} {g : Gl Sg S k} {K0 : C(S, V)} (hc : Cmp b g K0) (hTE : b.TE)
    {H : Type} [Group H] {T : C(I, S) → H} (hT : IsTr univ T) (hTb : ∀ i, T (g.belt i) = 1) :
    ∃ (Y : C(I, V) → H) (G : S → H), IsTr univ Y ∧
      ∀ δ : C(I, S), T δ = G (δ 0) * Y (K0.comp δ) * (G (δ 1))⁻¹ := by
  obtain ⟨τ, hτ, hτe⟩ := g.fill (hT.comp g.q) (by
    rintro ⟨i, c⟩
    rw [← hTb i]
    congr 1
    ext t
    exact g.q_pt i c false (circ t) ⟨(norm_circ t).ge, by rw [norm_circ]; norm_num⟩ (norm_circ t))
  choose θ hθ using fun j => conv_pot rD ⟨Subtype.val, continuous_subtype_val⟩ rD_eq hτ (b.a j)
  let w0 : Dk := mD 1
  obtain ⟨Y, hY, hY1, hY2⟩ := b.extend hTE τ hτ θ hθ fun i => θ (i, false) w0 * (θ (i, true) w0)⁻¹
  obtain ⟨G, hG1, hG2⟩ := hc.2 H Y hY
  have hln : ∀ i u, ‖u‖ = 1 → Y (b.line i (mD u)) = 1 := by
    intro i u hu
    obtain ⟨t, rfl⟩ := exists_circ hu
    have hs : ∀ s : I, ‖circ (s * t)‖ = 1 := fun s => norm_circ _
    let ζ : C(I, Dk) := ⟨fun s => mD (circ (s * t)), by fun_prop⟩
    have hζ0 : ζ 0 = w0 := by change mD (circ (0 * t)) = mD 1; rw [zero_mul, circ_apply]; simp
    have hζ1 : ζ 1 = mD (circ t) := by change mD (circ (1 * t)) = _; rw [one_mul]
    let γ : Bool → C(I, ↥g.Fm) := fun c => ⟨fun s => g.pt (i, c) (circ (s * t))
      ⟨(hs s).ge, by rw [hs s]; norm_num⟩, by unfold Gl.pt; fun_prop⟩
    have h1 : ∀ c, T (g.q.comp (γ c)) = (θ (i, c) w0)⁻¹ * θ (i, c) (mD (circ t)) := by
      intro c
      refine (hτe (γ c)).symm.trans ?_
      rw [← hζ0, ← hζ1, ← hθ (i, c) ζ]
      congr 1; ext s; exact hc.1 _ _
    have h2 : g.q.comp (γ false) = g.q.comp (γ true) := by
      ext s; exact g.q_pt i false true (circ (s * t)) ⟨(hs s).ge, by rw [hs s]; norm_num⟩ (hs s)
    have h3 := h1 false
    rw [h2, h1 true] at h3
    have h4 : θ (i, true) (mD (circ t)) = θ (i, true) w0 * ((θ (i, false) w0)⁻¹ * θ (i, false) (mD (circ t))) := by
      rw [← h3]; group
    rw [hY2, h4]; group
  choose sec hsec using g.q_surj
  have key : ∀ x y : ↥g.Fm, g.q x = g.q y → G x.1 = G y.1 := by
    have k : ∀ i u, ‖u‖ = 1 → G (g.a (i, false) u) = G (g.a (i, true) u) := fun i u hu =>
      mul_inv_eq_one.mp ((hG2 i u hu).trans (hln i u hu))
    intro x y e
    rcases (g.q_eq _ _).mp e with rfl | ⟨i, u, hu, ⟨a, b⟩ | ⟨a, b⟩⟩
    · rfl
    · rw [a, b]; exact k i u hu
    · rw [a, b]; exact (k i u hu).symm
  refine ⟨Y, fun s => G (sec s).1, hY, fun δ => ?_⟩
  have h5 := g.uniq hT ((hY.comp K0).gauge fun s => (G (sec s).1)⁻¹) (fun γ => ?_) δ
  · rw [h5]
    change ((G (sec (δ 0)).1)⁻¹)⁻¹ * Y (K0.comp δ) * (G (sec (δ 1)).1)⁻¹ = _
    rw [inv_inv]
  · change _ = ((G (sec (g.q (γ 0))).1)⁻¹)⁻¹ * Y (K0.comp (g.q.comp γ)) * (G (sec (g.q (γ 1))).1)⁻¹
    rw [key _ _ (hsec (g.q (γ 0))), key _ _ (hsec (g.q (γ 1))), hG1, hY1, hτe γ]; group
end Body
end g15
section g15r
def xp (u : I) (w : Dk) : Dk := ⟨(((1 + u) / max 1 ((1 + u) * ‖w.1‖) : ℝ) : ℂ) * w.1, by
  have h1 : (0 : ℝ) ≤ 1 + u := by linarith [u.2.1]
  have h2 : (0 : ℝ) < max 1 ((1 + u) * ‖w.1‖) := lt_of_lt_of_le one_pos (le_max_left _ _)
  rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    div_mul_eq_mul_div, div_le_one h2]
  exact le_max_right _ _⟩
theorem xp_cont : Continuous fun p : I × Dk => xp p.1 p.2 := by
  unfold xp
  refine Continuous.subtype_mk ?_ _
  have : Continuous fun p : I × Dk => (1 + (p.1 : ℝ)) / max 1 ((1 + p.1) * ‖p.2.1‖) :=
    Continuous.div (by fun_prop) (by fun_prop) fun p => (lt_of_lt_of_le one_pos (le_max_left _ _)).ne'
  fun_prop
theorem xp_one (u : I) {w : Dk} (h : ‖w.1‖ = 1) : xp u w = w := Subtype.ext (by
  change (((1 + u) / max 1 ((1 + u) * ‖w.1‖) : ℝ) : ℂ) * w.1 = w.1
  have h1 : (1 : ℝ) ≤ 1 + u := by linarith [u.2.1]
  rw [h, mul_one, max_eq_right h1, div_self (by linarith)]; simp)
theorem xp_zero (w : Dk) : xp 0 w = w := Subtype.ext (by
  change (((1 + ((0 : I) : ℝ)) / max 1 ((1 + ((0 : I) : ℝ)) * ‖w.1‖) : ℝ) : ℂ) * w.1 = w.1
  rw [Icc.coe_zero, add_zero, one_mul, max_eq_left (Dk.norm_le w)]; simp)
theorem xp_norm {u : I} {w : Dk} (h : 1 ≤ (1 + (u : ℝ)) * ‖w.1‖) : ‖(xp u w).1‖ = 1 := by
  change ‖(((1 + u) / max 1 ((1 + u) * ‖w.1‖) : ℝ) : ℂ) * w.1‖ = 1
  have h1 : (0 : ℝ) ≤ 1 + u := by linarith [u.2.1]
  rw [max_eq_right h, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div,
    div_self (by linarith)]
namespace Body
variable {Sg V : Type} [TopologicalSpace Sg] [TopologicalSpace V] {k : ℕ} (b : Body Sg V k)
theorem Fl_cases (x : Sg) : x ∈ b.Fl ∨ ∃ j w, b.a j w = x := by
  by_cases h : x ∈ b.Fl
  · exact Or.inl h
  · simp only [Fl, mem_ofPred_eq] at h
    push Not at h
    obtain ⟨j, w, -, e⟩ := h
    exact Or.inr ⟨j, w, e⟩
theorem glueD [T2Space Sg] (hop : ∀ j (O : Set Dk), IsOpen O → (∀ w ∈ O, ‖w.1‖ < 1) → IsOpen (b.a j '' O))
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (f0 : C(X × ↥b.Fl, Y))
    (fw : Fin k × Bool → C(X × Dk, Y)) (hag : ∀ x j w (h : ‖w.1‖ = 1),
      fw j (x, w) = f0 (x, ⟨b.a j w, b.a_Fl h⟩)) :
    ∃ F : C(X × Sg, Y), (∀ x y (hy : y ∈ b.Fl), F (x, y) = f0 (x, ⟨y, hy⟩)) ∧
      ∀ x j w, F (x, b.a j w) = fw j (x, w) := by
  have hFl : IsClosed b.Fl := by
    have : b.Fl = ⋂ j, (b.a j '' {w | ‖w.1‖ < 1})ᶜ := by
      ext x
      simp only [Fl, mem_ofPred_eq, mem_iInter, mem_compl_iff, mem_image, not_exists, not_and]
    rw [this]
    exact isClosed_iInter fun j => (hop j {w | ‖w.1‖ < 1} (isOpen_lt (by fun_prop) continuous_const)
      fun w hw => hw).isClosed_compl
  have hai : ∀ j, Function.Injective (b.a j) := fun j w w' e => (b.a_inj' e).2
  let C : Option (Fin k × Bool) → Set (X × Sg) := fun o => o.elim {p | p.2 ∈ b.Fl} fun j => {p | p.2 ∈ range (b.a j)}
  choose ζ hζ using fun j => lift_inj (b.a j) (hai j) ⟨fun p : ↥(C (some j)) => p.1.2, by fun_prop⟩ fun p => p.2
  have hfs : ∀ j x w, ζ j ⟨(x, b.a j w), ⟨w, rfl⟩⟩ = w := fun j x w => hai j (hζ j ⟨(x, b.a j w), ⟨w, rfl⟩⟩)
  obtain ⟨F, hF⟩ := glueFin C (by
      rintro (_ | j)
      · exact hFl.preimage continuous_snd
      · exact (isCompact_range (b.a j).continuous).isClosed.preimage continuous_snd) (fun p => by
      rcases b.Fl_cases p.2 with h | ⟨j, w, e⟩
      · exact ⟨none, h⟩
      · exact ⟨some j, w, e⟩) (fun o => match o with
      | none => f0.comp ⟨fun p : ↥(C none) => (p.1.1, ⟨p.1.2, p.2⟩), by fun_prop⟩
      | some j => (fw j).comp ⟨fun p : ↥(C (some j)) => (p.1.1, ζ j p), by fun_prop⟩) (by
      have key : ∀ j p (h1 : p ∈ C none) (h2 : p ∈ C (some j)), f0 (p.1, ⟨p.2, h1⟩) = fw j (p.1, ζ j ⟨p, h2⟩) := by
        rintro j ⟨x, y⟩ h1 ⟨w, e⟩
        change b.a j w = y at e
        subst e
        rw [hfs]
        exact (hag x j w (le_antisymm (Dk.norm_le _) (not_lt.mp fun h => h1 j w h rfl))).symm
      rintro (_ | j) (_ | j') p h1 h2
      · rfl
      · exact key _ _ h1 h2
      · exact (key _ _ h2 h1).symm
      · obtain ⟨w, e⟩ := id h1
        obtain ⟨w', e'⟩ := id h2
        have := (b.a_inj' (e.trans e'.symm)).1
        subst this; rfl)
  refine ⟨F, fun x y hy => hF none (x, y) hy, fun x j w => (hF (some j) (x, b.a j w) ⟨w, rfl⟩).trans ?_⟩
  exact congrArg (fun v => fw j (x, v)) (hfs j x w)
theorem retr [CompactSpace Sg] [T2Space Sg] [T2Space V]
    (hop : ∀ j (O : Set Dk), IsOpen O → (∀ w ∈ O, ‖w.1‖ < 1) → IsOpen (b.a j '' O)) {S : Set V}
    (hS : ∀ v, v ∈ S ↔ (∃ x ∈ b.Fl, v = b.e (x, 1)) ∨ ∃ i t, ∃ z : Dk, ‖z.1‖ = 1 ∧ v = b.h i (t, z)) :
    ∃ r : C(I × V, V), (∀ v, r (0, v) = v) ∧ (∀ u, ∀ v ∈ S, r (u, v) = v) ∧
      ∀ u : I, 0 < u → ∃ O, IsOpen O ∧ S ⊆ O ∧ ∀ v ∈ O, r (u, v) ∈ S := by
  have hxc := xp_cont
  obtain ⟨ex, hex1, hex2⟩ := b.glueD hop (X := I) ⟨fun p => p.2.1, by fun_prop⟩
    (fun j => (b.a j).comp ⟨fun p => xp p.1 p.2, hxc⟩) (fun u j w h => congrArg (b.a j) (xp_one u h))
  have hm : ∀ (u s : I), min 1 ((1 + (u : ℝ)) * s) ∈ I := fun u s =>
    ⟨le_min zero_le_one (mul_nonneg (by linarith [u.2.1]) s.2.1), min_le_left _ _⟩
  let f : C((Sg × I) × I, V) := ⟨fun p => b.e (ex (p.2 * p.1.2, p.1.1), ⟨_, hm p.2 p.1.2⟩), by fun_prop⟩
  let g : Fin k → C((I × Dk) × I, V) := fun i => (b.h i).comp ⟨fun p => (p.1.1, xp p.2 p.1.2),
    (by fun_prop : Continuous fun p : (I × Dk) × I => p.1.1).prodMk
      (hxc.comp (by fun_prop : Continuous fun p : (I × Dk) × I => (p.2, p.1.2)))⟩
  have h01 : ∀ u : I, (⟨_, hm u 1⟩ : I) = 1 := fun u => Subtype.ext (by
    change min 1 ((1 + (u : ℝ)) * ((1 : I) : ℝ)) = 1
    rw [Icc.coe_one, mul_one]; exact min_eq_left (by linarith [u.2.1]))
  have hj : ∀ j w u, b.e (ex (u * 1, b.a j w), ⟨_, hm u 1⟩) = b.e (b.a j (xp u w), 1) := fun j w u => by
    rw [mul_one, hex2, h01]; rfl
  obtain ⟨R, hR1, hR2⟩ := b.desc (X := C(I, V)) f.curry (fun i => (g i).curry) f.curry.continuous
    (fun i => (g i).curry.continuous) (fun x y e => by
      ext u
      change b.e (ex (u * 0, x), ⟨_, hm u 0⟩) = b.e (ex (u * 0, y), ⟨_, hm u 0⟩)
      have h0 : ∀ x, ex (0, x) = x := fun x => by
        rcases b.Fl_cases x with h | ⟨j, w, rfl⟩
        · exact hex1 0 x h
        · rw [hex2]; exact congrArg (b.a j) (xp_zero w)
      have h2 : (⟨_, hm u 0⟩ : I) = 0 := Subtype.ext (by
        change min 1 ((1 + (u : ℝ)) * ((0 : I) : ℝ)) = 0; rw [Icc.coe_zero, mul_zero]; exact min_eq_right zero_le_one)
      rw [mul_zero, h0, h0, h2, e]) (fun i z => by
      ext u; exact (b.a0 i (xp u z)).trans (hj (i, false) z u).symm) (fun i z => by
      ext u; exact (b.a1 i (xp u z)).trans (hj (i, true) z u).symm)
  have h0 : ∀ x, ex (0, x) = x := fun x => by
    rcases b.Fl_cases x with h | ⟨j, w, rfl⟩
    · exact hex1 0 x h
    · rw [hex2]; exact congrArg (b.a j) (xp_zero w)
  let r : C(I × V, V) := ⟨fun p => R p.2 p.1, by fun_prop⟩
  have r1 : ∀ u x s, r (u, b.e (x, s)) = b.e (ex (u * s, x), ⟨_, hm u s⟩) := fun u x s =>
    congrFun (congrArg DFunLike.coe (hR1 (x, s))) u
  have r2 : ∀ u i t w, r (u, b.h i (t, w)) = b.h i (t, xp u w) := fun u i t w =>
    congrFun (congrArg DFunLike.coe (hR2 i (t, w))) u
  refine ⟨r, fun v => ?_, fun u v hv => ?_, fun u hu => ?_⟩
  · rcases b.cover v with ⟨⟨x, s⟩, rfl⟩ | ⟨i, ⟨t, w⟩, rfl⟩
    · rw [r1, zero_mul, h0]
      refine congrArg (fun s => b.e (x, s)) (Subtype.ext ?_)
      change min 1 ((1 + ((0 : I) : ℝ)) * (s : ℝ)) = s
      rw [Icc.coe_zero, add_zero, one_mul]; exact min_eq_right s.2.2
    · rw [r2, xp_zero]
  · rcases (hS v).mp hv with ⟨x, hx, rfl⟩ | ⟨i, t, z, hz, rfl⟩
    · rw [r1, hex1 _ _ hx, h01]; rfl
    · rw [r2, xp_one u hz]
  · have hu0 : (0 : ℝ) < u := hu
    let C1 : Set V := b.e '' {p | (1 + (u : ℝ)) * p.2 ≤ 1}
    let C2 : Set V := ⋃ j, (fun p : Dk × I => b.e (b.a j p.1, p.2)) '' {p | (1 + (u : ℝ) * p.2) * ‖p.1.1‖ ≤ 1}
    let C3 : Set V := ⋃ i, b.h i '' {p | (1 + (u : ℝ)) * ‖p.2.1‖ ≤ 1}
    have hC1 : IsClosed C1 := ((isClosed_le (by fun_prop) continuous_const).isCompact.image b.e.continuous).isClosed
    have hC2 : IsClosed C2 := isClosed_iUnion_of_finite fun j =>
      ((isClosed_le (by fun_prop) continuous_const).isCompact.image (by fun_prop)).isClosed
    have hC3 : IsClosed C3 := isClosed_iUnion_of_finite fun i =>
      ((isClosed_le (by fun_prop) continuous_const).isCompact.image (b.h i).continuous).isClosed
    refine ⟨(C1 ∪ C2 ∪ C3)ᶜ, ((hC1.union hC2).union hC3).isOpen_compl, ?_, ?_⟩
    · intro v hv hvC
      have key1 : ∀ x s, b.e (x, s) ∈ S → s = 1 ∧ ∀ j w, b.a j w = x → ‖w.1‖ = 1 := by
        intro x s h
        rcases (hS _).mp h with ⟨x', hx', e⟩ | ⟨i, t, z, hz, e⟩
        · rcases b.e_inj _ _ e with e | ⟨-, e⟩
          · obtain ⟨e1, e2⟩ := Prod.mk.inj e
            refine ⟨e2, fun j w hw => le_antisymm (Dk.norm_le w) (not_lt.mp fun h => ?_)⟩
            exact hx' j w h (hw.trans e1)
          · exact absurd e one_ne_zero
        · rcases b.h_e' e.symm with ⟨-, e⟩ | ⟨-, e⟩ <;> obtain ⟨e1, e2⟩ := Prod.mk.inj e <;>
            exact ⟨e2, fun j w hw => by rw [(b.a_inj' (hw.trans e1)).2]; exact hz⟩
      rcases hvC with (⟨⟨x, s⟩, hs, rfl⟩ | hv2) | hv3
      · have h1 := (key1 x s hv).1
        change (1 + (u : ℝ)) * (s : ℝ) ≤ 1 at hs
        rw [h1, Icc.coe_one] at hs; linarith
      · obtain ⟨j, ⟨w, s⟩, hs, rfl⟩ := mem_iUnion.mp hv2
        obtain ⟨h1, h2⟩ := key1 (b.a j w) s hv
        change (1 + (u : ℝ) * (s : ℝ)) * ‖w.1‖ ≤ 1 at hs
        rw [h1, Icc.coe_one, h2 j w rfl] at hs; linarith
      · obtain ⟨i, ⟨t, w⟩, hs, rfl⟩ := mem_iUnion.mp hv3
        change (1 + (u : ℝ)) * ‖w.1‖ ≤ 1 at hs
        have hw : ‖w.1‖ = 1 := by
          rcases (hS _).mp hv with ⟨x', hx', e⟩ | ⟨i', t', z, hz, e⟩
          · refine le_antisymm (Dk.norm_le w) (not_lt.mp fun h => ?_)
            rcases b.h_e' e with ⟨-, e⟩ | ⟨-, e⟩ <;> exact hx' _ w h (Prod.mk.inj e).1.symm
          · have hii : i = i' := by by_contra h; exact b.h_disj _ _ h _ _ e
            subst hii
            rw [(Prod.mk.inj (b.h_inj i e)).2]; exact hz
        rw [hw] at hs; linarith
    · intro v hv
      rw [mem_compl_iff, mem_union, mem_union, not_or, not_or] at hv
      rw [hS]
      rcases b.cover v with ⟨⟨x, s⟩, rfl⟩ | ⟨i, ⟨t, w⟩, rfl⟩
      · have hs : 1 < (1 + (u : ℝ)) * s := not_le.mp fun h => hv.1.1 ⟨(x, s), h, rfl⟩
        have hs1 : (⟨_, hm u s⟩ : I) = 1 := Subtype.ext (min_eq_left hs.le)
        left
        refine ⟨ex (u * s, x), ?_, by rw [r1, hs1]⟩
        rcases b.Fl_cases x with h | ⟨j, w, rfl⟩
        · rw [hex1 _ _ h]; exact h
        · rw [hex2]
          refine b.a_Fl (xp_norm (u := u * s) ?_)
          exact (not_le.mp fun h => hv.1.2 (mem_iUnion.mpr ⟨j, (w, s), h, rfl⟩)).le
      · right
        rw [r2]
        exact ⟨i, t, _, xp_norm (not_le.mp fun h => hv.2 (mem_iUnion.mpr ⟨i, (t, w), h, rfl⟩)).le, rfl⟩
end Body
end g15r
section g15s
def rIc : C(ℝ × ℂ, I × Dk) := ⟨fun p => (projIcc 0 1 zero_le_one p.1, rD p.2), by fun_prop⟩
def iIc : C(I × Dk, ℝ × ℂ) := ⟨fun p => (p.1.1, p.2.1), by fun_prop⟩
theorem rIc_i (p : I × Dk) : rIc (iIc p) = p := Prod.ext (projIcc_val zero_le_one p.1) (rD_eq p.2)
namespace Body
variable {Sg V : Type} [TopologicalSpace Sg] [TopologicalSpace V] {k : ℕ} (b : Body Sg V k)
  [CompactSpace Sg] [T2Space V]
omit [CompactSpace Sg] in
theorem in_handle (γ : C(I, V)) (hγ : range γ ⊆ (range b.e)ᶜ) : ∃ i, ∃ ζ : C(I, I × Dk), (b.h i).comp ζ = γ ∧
    ∀ s, (ζ s).1 ≠ 0 ∧ (ζ s).1 ≠ 1 := by
  have hm : ∀ s, ∃ i p, b.h i p = γ s := fun s =>
    (b.cover (γ s)).resolve_left fun ⟨p, hp⟩ => hγ (mem_range_self s) ⟨p, hp⟩
  obtain ⟨i, hi⟩ := const_index (fun i : Fin k => {s | γ s ∈ range (b.h i)}) (fun i =>
    ((isCompact_range (b.h i).continuous).isClosed).preimage γ.continuous) (fun s => by
      obtain ⟨i, p, h⟩ := hm s; exact ⟨i, p, h⟩) (fun i j s ⟨p, hp⟩ ⟨q, hq⟩ => by
      by_contra h; exact b.h_disj i j h p q (hp.trans hq.symm))
  obtain ⟨ζ, hζ⟩ := lift_inj (b.h i) (b.h_inj i) γ hi
  refine ⟨i, ζ, ContinuousMap.ext hζ, fun s => ⟨fun h0 => ?_, fun h1 => ?_⟩⟩
  · exact hγ (mem_range_self s) ⟨_, by rw [← hζ s, show ζ s = (0, (ζ s).2) from Prod.ext h0 rfl, b.a0]⟩
  · exact hγ (mem_range_self s) ⟨_, by rw [← hζ s, show ζ s = (1, (ζ s).2) from Prod.ext h1 rfl, b.a1]⟩
theorem lift {H F : Type} [Group H] [Group F] (f : H →* F) (hf : Function.Surjective f) {R : C(I, V) → F}
    (hR : IsTr univ R) {TP : C(I, V) → H} (hTP : IsTr (range b.e) TP)
    (hfP : ∀ γ : C(I, V), range γ ⊆ range b.e → f (TP γ) = R γ) : ∃ T : C(I, V) → H, IsTr univ T ∧
      (∀ γ, f (T γ) = R γ) ∧ ∀ γ : C(I, V), range γ ⊆ range b.e → T γ = TP γ := by
  classical
  have hmx : ∀ u t : I, (1 - (u : ℝ)) * t + u * kap t ∈ I := fun u t => by
    have := u.2.1; have := u.2.2; have := t.2.1; have := t.2.2; have := (kap t).2.1; have := (kap t).2.2
    constructor <;> nlinarith
  let g1 : Fin k → C((I × Dk) × I, V) := fun i => ⟨fun p => b.h i (⟨_, hmx p.2 p.1.1⟩, p.1.2), by fun_prop⟩
  obtain ⟨Q, hQ1, hQ2⟩ := b.desc (X := C(I, V)) (⟨fun p : (Sg × I) × I => b.e p.1, by fun_prop⟩ : C((Sg × I) × I, V)).curry
    (fun i => (g1 i).curry) (ContinuousMap.continuous _) (fun i => (g1 i).curry.continuous)
    (fun x y h => by ext u; exact h) (fun i z => by
      ext u
      refine Eq.trans (congrArg (fun t => b.h i (t, z)) (Subtype.ext ?_)) (b.a0 i z)
      change (1 - (u : ℝ)) * ((0 : I) : ℝ) + u * kap 0 = ((0 : I) : ℝ)
      rw [kap_lo (t := 0) (by norm_num)]; simp) (fun i z => by
      ext u
      refine Eq.trans (congrArg (fun t => b.h i (t, z)) (Subtype.ext ?_)) (b.a1 i z)
      change (1 - (u : ℝ)) * ((1 : I) : ℝ) + u * kap 1 = ((1 : I) : ℝ)
      rw [kap_hi (t := 1) (by norm_num)]; simp)
  let ρH : C(I × V, V) := ⟨fun p => Q p.2 p.1, by fun_prop⟩
  have r1 : ∀ u p, ρH (u, b.e p) = b.e p := fun u p => congrFun (congrArg DFunLike.coe (hQ1 p)) u
  have r2 : ∀ u i t z, ρH (u, b.h i (t, z)) = b.h i (⟨_, hmx u t⟩, z) := fun u i t z =>
    congrFun (congrArg DFunLike.coe (hQ2 i (t, z))) u
  have r0 : ∀ v, ρH (0, v) = v := fun v => by
    rcases b.cover v with ⟨p, rfl⟩ | ⟨i, ⟨t, z⟩, rfl⟩
    · exact r1 _ _
    · rw [r2]; exact congrArg (fun t => b.h i (t, z)) (Subtype.ext (by simp))
  let ρ : C(V, V) := ⟨fun v => ρH (1, v), by fun_prop⟩
  have ρh : ∀ i t z, ρ (b.h i (t, z)) = b.h i (kap t, z) := fun i t z => (r2 1 i t z).trans
    (congrArg (fun t => b.h i (t, z)) (Subtype.ext (by simp)))
  have ρlo : ∀ i (t : I) z, (t : ℝ) ≤ 1 / 3 → ρ (b.h i (t, z)) ∈ range b.e := fun i t z ht => by
    rw [ρh, kap_lo ht, b.a0]; exact ⟨_, rfl⟩
  have ρhi : ∀ i (t : I) z, 2 / 3 ≤ (t : ℝ) → ρ (b.h i (t, z)) ∈ range b.e := fun i t z ht => by
    rw [ρh, kap_hi ht, b.a1]; exact ⟨_, rfl⟩
  let pt : V → C(I, V) := fun v => ⟨fun u => ρH (u, v), by fun_prop⟩
  obtain ⟨lm, hl1, hl2⟩ : ∃ lm : V → H, (∀ v, f (lm v) = R (pt v)) ∧ ∀ p, lm (b.e p) = 1 := by
    choose sc hsc using hf
    refine ⟨fun v => if v ∈ range b.e then 1 else sc (R (pt v)), fun v => ?_, fun p => if_pos ⟨p, rfl⟩⟩
    dsimp only
    split_ifs with h
    · obtain ⟨p, rfl⟩ := h
      have : pt (b.e p) = ContinuousMap.const I (b.e p) := by ext u; exact r1 u p
      rw [this, hR.const (mem_univ _), map_one]
    · exact hsc _
  let T1 : C(I, V) → H := fun γ => lm (γ 0) * TP (ρ.comp γ) * (lm (γ 1))⁻¹
  have hT1 : IsTr (ρ ⁻¹' range b.e) T1 := by
    have := (hTP.comp ρ).gauge fun v => (lm v)⁻¹
    simpa only [inv_inv] using this
  have hfT1 : ∀ γ : C(I, V), range γ ⊆ ρ ⁻¹' range b.e → f (T1 γ) = R γ := by
    intro γ hγ
    change f (lm (γ 0) * TP (ρ.comp γ) * (lm (γ 1))⁻¹) = R γ
    rw [map_mul, map_mul, map_inv, hl1, hl1, hfP _ (by rintro _ ⟨t, rfl⟩; exact hγ (mem_range_self t))]
    have h := hR.square (⟨fun p => ρH (p.1, γ p.2), by fun_prop⟩ : C(I × I, V)) (subset_univ _)
    have e0 : side₁ (⟨fun p => ρH (p.1, γ p.2), by fun_prop⟩ : C(I × I, V)) 0 = γ := by ext t; exact r0 _
    rw [e0] at h
    change R γ * R (pt (γ 1)) = R (pt (γ 0)) * R (ρ.comp γ) at h
    rw [← h]; group
  choose Ξ hΞ using fun i => conv_pot rIc iIc rIc_i hR (b.h i)
  have hen : ∀ (c : Bool) (t : I), sd c ((t : ℝ) / 3) ∈ I := fun c t => sd_mem c (by linarith [t.2.1]) (by linarith [t.2.2])
  have hsdc : ∀ c, Continuous (sd c) := fun c => by unfold sd; cases c <;> simp <;> fun_prop
  let sj : Fin k × Bool → C(I × Dk, I × Dk) := fun j => ⟨fun p => (⟨_, hen j.2 p.1⟩, p.2),
    (Continuous.subtype_mk ((hsdc j.2).comp (by fun_prop)) _).prodMk continuous_snd⟩
  have hsj : ∀ j p, ρ (b.h j.1 (sj j p)) ∈ range b.e := by
    rintro ⟨i, c⟩ ⟨t, z⟩
    cases c
    · exact ρlo i _ z (by change (t : ℝ) / 3 ≤ 1 / 3; linarith [t.2.2])
    · exact ρhi i _ z (by change 2 / 3 ≤ 1 - (t : ℝ) / 3; linarith [t.2.2])
  choose θ hθ using fun j => conv_pot rIc iIc rIc_i (M := I × Dk) (T := fun ζ => T1 (((b.h j.1).comp (sj j)).comp ζ))
    ((hT1.comp ((b.h j.1).comp (sj j))).mono fun p _ => hsj j p) (ContinuousMap.id _)
  have hk : ∀ j, ∃ κ : H, ∀ p, f (κ * θ j p) = Ξ j.1 (sj j p) := by
    intro j
    obtain ⟨κ, hκ⟩ := hf (Ξ j.1 (sj j (0, mD 0)) * (f (θ j (0, mD 0)))⁻¹)
    refine ⟨κ, fun p => ?_⟩
    let ζ : C(I, I × Dk) := rIc.comp (sg (iIc (0, mD 0)) (iIc p))
    have z0 : ζ 0 = (0, mD 0) := by change rIc (sg _ _ 0) = _; rw [sg_zero, rIc_i]
    have z1 : ζ 1 = p := by change rIc (sg _ _ 1) = _; rw [sg_one, rIc_i]
    have h1 := hfT1 (((b.h j.1).comp (sj j)).comp ζ) (by rintro _ ⟨t, rfl⟩; exact hsj j _)
    have h2 := hθ j ζ
    have h3 := hΞ j.1 ((sj j).comp ζ)
    change T1 (((b.h j.1).comp (sj j)).comp ζ) = _ at h2
    rw [h2, z0, z1, map_mul, map_inv] at h1
    change R (((b.h j.1).comp (sj j)).comp ζ) = (Ξ j.1 (sj j (ζ 0)))⁻¹ * Ξ j.1 (sj j (ζ 1)) at h3
    rw [h3, z0, z1] at h1
    rw [map_mul, hκ, mul_assoc, h1]; group
  choose κ hκ using hk
  choose sc hsc using hf
  have h3I : ∀ t : I, (t : ℝ) ≤ 1 / 3 → 3 * (t : ℝ) ∈ I := fun t h => ⟨by linarith [t.2.1], by linarith⟩
  have h3J : ∀ t : I, 2 / 3 ≤ (t : ℝ) → 3 * (1 - (t : ℝ)) ∈ I := fun t h => ⟨by linarith [t.2.2], by linarith⟩
  obtain ⟨Θ, hΘ⟩ : ∃ Θ : V → H, ∀ i (t : I) z, t ≠ 0 → t ≠ 1 → Θ (b.h i (t, z)) =
      if h : (t : ℝ) ≤ 1 / 3 then κ (i, false) * θ (i, false) (⟨_, h3I t h⟩, z) else
        if h : 2 / 3 ≤ (t : ℝ) then κ (i, true) * θ (i, true) (⟨_, h3J t h⟩, z) else sc (Ξ i (t, z)) := by
    obtain ⟨F, -, hF⟩ := b.desc' (X := H) (fun _ => 1) (fun i p => if p.1 = 0 ∨ p.1 = 1 then 1 else
      if h : (p.1 : ℝ) ≤ 1 / 3 then κ (i, false) * θ (i, false) (⟨_, h3I p.1 h⟩, p.2) else
        if h : 2 / 3 ≤ (p.1 : ℝ) then κ (i, true) * θ (i, true) (⟨_, h3J p.1 h⟩, p.2) else sc (Ξ i p))
      (fun _ _ _ => rfl) (fun i z => by simp) (fun i z => by simp)
    exact ⟨F, fun i t z h0 h1 => by rw [hF]; dsimp only; rw [if_neg (not_or.mpr ⟨h0, h1⟩)]⟩
  have hsj1 : ∀ i (t : I) (h : (t : ℝ) ≤ 1 / 3) z, sj (i, false) (⟨_, h3I t h⟩, z) = (t, z) := fun i t h z =>
    Prod.ext (Subtype.ext (by change 3 * (t : ℝ) / 3 = t; ring)) rfl
  have hsj2 : ∀ i (t : I) (h : 2 / 3 ≤ (t : ℝ)) z, sj (i, true) (⟨_, h3J t h⟩, z) = (t, z) := fun i t h z =>
    Prod.ext (Subtype.ext (by change 1 - 3 * (1 - (t : ℝ)) / 3 = t; ring)) rfl
  have hfΘ : ∀ i (t : I) z, t ≠ 0 → t ≠ 1 → f (Θ (b.h i (t, z))) = Ξ i (t, z) := by
    intro i t z h0 h1
    rw [hΘ i t z h0 h1]
    split_ifs with h h'
    · rw [hκ (i, false), hsj1 i t h z]
    · rw [hκ (i, true), hsj2 i t h' z]
    · exact hsc _
  let O : Bool → Set V := fun c => bif c then b.midᶜ else (range b.e)ᶜ
  let T0 : Bool → C(I, V) → H := fun c => bif c then T1 else fun γ => (Θ (γ 0))⁻¹ * Θ (γ 1)
  have hO : ∀ c, IsOpen (O c) := by
    rintro (_ | _)
    · exact (isCompact_range b.e.continuous).isClosed.isOpen_compl
    · exact b.isClosed_mid.isOpen_compl
  have hsubm : b.midᶜ ⊆ ρ ⁻¹' range b.e := by
    intro v hv
    rcases b.cover v with ⟨p, rfl⟩ | ⟨i, ⟨t, z⟩, rfl⟩
    · exact ⟨p, (r1 1 p).symm⟩
    · by_cases h : (t : ℝ) ≤ 1 / 3
      · exact ρlo i t z h
      · by_cases h' : 2 / 3 ≤ (t : ℝ)
        · exact ρhi i t z h'
        · exact absurd (show b.h i (t, z) ∈ b.mid from
            mem_iUnion.mpr ⟨i, (t, z), ⟨(not_le.mp h).le, (not_le.mp h').le⟩, rfl⟩) hv
  have hmix : ∀ γ : C(I, V), range γ ⊆ b.midᶜ ∩ (range b.e)ᶜ → T1 γ = (Θ (γ 0))⁻¹ * Θ (γ 1) := by
    intro γ hγ
    obtain ⟨⟨i, c⟩, δ, hδ⟩ := b.near_path γ hγ
    have ne : ∀ s, (δ s).1 ≠ 0 ∧ (δ s).1 ≠ 1 := fun s => by
      have h3 := (hγ (mem_range_self s)).2
      rw [← (hδ s).2] at h3
      constructor
      · intro h0; exact h3 ⟨_, by rw [show δ s = (0, (δ s).2) from Prod.ext h0 rfl, b.a0]⟩
      · intro h1; exact h3 ⟨_, by rw [show δ s = (1, (δ s).2) from Prod.ext h1 rfl, b.a1]⟩
    have key : ∀ ζ : C(I, I × Dk), (∀ s, sj (i, c) (ζ s) = δ s) → (∀ s, Θ (γ s) = κ (i, c) * θ (i, c) (ζ s)) →
        T1 γ = (Θ (γ 0))⁻¹ * Θ (γ 1) := by
      intro ζ h1 h2
      have e : ((b.h i).comp (sj (i, c))).comp ζ = γ := by
        ext s; change b.h i (sj (i, c) (ζ s)) = γ s; rw [h1]; exact (hδ s).2
      have h3 := hθ (i, c) ζ
      change T1 (((b.h i).comp (sj (i, c))).comp ζ) = _ at h3
      rw [e] at h3
      rw [h3, h2, h2]; group
    cases c
    · have hlo : ∀ s, ((δ s).1 : ℝ) ≤ 1 / 3 := fun s => (hδ s).1
      refine key ⟨fun s => (⟨_, h3I _ (hlo s)⟩, (δ s).2), by fun_prop⟩ (fun s => hsj1 i _ (hlo s) _) fun s => ?_
      rw [← (hδ s).2]
      exact (hΘ i (δ s).1 (δ s).2 (ne s).1 (ne s).2).trans (dif_pos (hlo s))
    · have hhi : ∀ s, 2 / 3 ≤ ((δ s).1 : ℝ) := fun s => (hδ s).1
      refine key ⟨fun s => (⟨_, h3J _ (hhi s)⟩, (δ s).2), by fun_prop⟩ (fun s => hsj2 i _ (hhi s) _) fun s => ?_
      rw [← (hδ s).2]
      refine (hΘ i (δ s).1 (δ s).2 (ne s).1 (ne s).2).trans ((dif_neg ?_).trans (dif_pos (hhi s)))
      linarith [hhi s]
  obtain ⟨T, hT, hTe⟩ := vk (O := O) (τ := T0) hO (by
      rintro (_ | _)
      · exact IsTr.pot _ _
      · exact hT1.mono hsubm) (by
      rintro (_ | _) (_ | _) γ hγ
      · rfl
      · exact (hmix γ fun x hx => (hγ hx).symm).symm
      · exact hmix γ hγ
      · rfl)
  have hun : ∀ v, v ∈ ⋃ c, O c := fun v => mem_iUnion.mpr (by
    by_cases h : v ∈ range b.e
    · exact ⟨true, fun h' => Set.disjoint_left.mp b.mid_disj h' h⟩
    · exact ⟨false, h⟩)
  refine ⟨T, hT.mono fun v _ => hun v, fun γ => ?_, fun γ hγ => ?_⟩
  · refine path_induction (O := O) (RO.of_open hO) (fun γ => f (T γ) = R γ) ?_ ?_ γ fun v _ => hun v
    · rintro (_ | _) γ hγ
      · obtain ⟨i, ζ, rfl, hζ⟩ := b.in_handle γ hγ
        rw [hTe false _ hγ, hΞ]
        change f ((Θ (b.h i (ζ 0)))⁻¹ * Θ (b.h i (ζ 1))) = _
        rw [map_mul, map_inv]
        congr 1
        · exact congrArg _ (hfΘ i (ζ 0).1 (ζ 0).2 (hζ 0).1 (hζ 0).2)
        · exact hfΘ i (ζ 1).1 (ζ 1).2 (hζ 1).1 (hζ 1).2
      · rw [hTe true _ hγ]; exact hfT1 γ (hγ.trans hsubm)
    · intro γ a b' c hγ h1 h2
      rw [← hR.sub_mul (subset_univ _) a b' c, ← hT.sub_mul (fun x hx => hun x) a b' c, map_mul, h1, h2]
  · have hs : range γ ⊆ O true := fun x hx => fun h' => Set.disjoint_left.mp b.mid_disj h' (hγ hx)
    rw [hTe true γ hs]
    change lm (γ 0) * TP (ρ.comp γ) * (lm (γ 1))⁻¹ = TP γ
    have e : ρ.comp γ = γ := by
      ext t; obtain ⟨p, hp⟩ := hγ (mem_range_self t)
      change ρH (1, γ t) = γ t; rw [← hp, r1]
    obtain ⟨p, hp⟩ := hγ (mem_range_self 0)
    obtain ⟨q, hq⟩ := hγ (mem_range_self 1)
    rw [e, ← hp, ← hq, hl2, hl2]; simp
theorem lift_bot (hi : Function.Injective b.e) {H F : Type} [Group H] [Group F] (f : H →* F)
    (hf : Function.Surjective f) {R : C(I, V) → F} (hR : IsTr univ R) {t : C(I, Sg) → H} (ht : IsTr univ t)
    (hft : ∀ γ : C(I, Sg), f (t γ) = R ⟨fun s => b.e (γ s, 0), by fun_prop⟩) :
    ∃ T : C(I, V) → H, IsTr univ T ∧ (∀ γ, f (T γ) = R γ) ∧
      ∀ γ : C(I, Sg), T ⟨fun s => b.e (γ s, 0), by fun_prop⟩ = t γ := by
  classical
  obtain ⟨r, hr⟩ := lift_inj b.e hi ⟨fun v : ↥(range b.e) => v.1, continuous_subtype_val⟩ fun v => v.2
  have hre : ∀ p h, r ⟨b.e p, h⟩ = p := fun p h => hi (hr ⟨b.e p, h⟩)
  have hmI : ∀ u s : I, (1 - (u : ℝ)) * s ∈ I := fun u s =>
    ⟨mul_nonneg (by linarith [u.2.2]) s.2.1, by nlinarith [u.2.1, u.2.2, s.2.1, s.2.2]⟩
  let pt : Sg × I → C(I, V) := fun p => ⟨fun u => b.e (p.1, ⟨_, hmI u p.2⟩), by fun_prop⟩
  choose sc hsc using hf
  let lm : V → H := fun v => if h : ∃ p, b.e p = v then (if h.choose.2 = 0 then 1 else sc (R (pt h.choose))) else 1
  have hl0 : ∀ x, lm (b.e (x, 0)) = 1 := fun x => by
    have h : ∃ p, b.e p = b.e (x, 0) := ⟨_, rfl⟩
    have e : h.choose = (x, 0) := hi h.choose_spec
    simp only [lm]
    rw [dif_pos h, e, if_pos rfl]
  have hl1 : ∀ p, f (lm (b.e p)) = R (pt p) := fun p => by
    have h : ∃ q, b.e q = b.e p := ⟨_, rfl⟩
    have e : h.choose = p := hi h.choose_spec
    simp only [lm]
    rw [dif_pos h, e]
    split_ifs with h
    · have : pt p = ContinuousMap.const I (b.e p) := by
        ext u; refine congrArg (fun s => b.e (p.1, s)) (Subtype.ext ?_)
        change (1 - (u : ℝ)) * (p.2 : ℝ) = p.2; rw [h]; simp
      rw [this, hR.const (mem_univ _), map_one]
    · exact hsc _
  let r1 : C(↥(range b.e), Sg) := ⟨fun v => (r v).1, by fun_prop⟩
  let TP : C(I, V) → H := fun γ => ((lm (γ 0))⁻¹)⁻¹ * (if hγ : ∀ t, γ t ∈ range b.e then
    t (r1.comp ⟨fun s => ⟨γ s, hγ s⟩, by fun_prop⟩) else 1) * (lm (γ 1))⁻¹
  have hTP : IsTr (range b.e) TP := (IsTr.part r1 ht (fun _ => mem_univ _) fun _ => 1).gauge fun v => (lm v)⁻¹
  have hTPe : ∀ ζ : C(I, Sg × I), TP (b.e.comp ζ) = lm (b.e (ζ 0)) * t ⟨fun s => (ζ s).1, by fun_prop⟩ *
      (lm (b.e (ζ 1)))⁻¹ := by
    intro ζ
    have h : ∀ s, (b.e.comp ζ) s ∈ range b.e := fun s => ⟨_, rfl⟩
    change ((lm (b.e (ζ 0)))⁻¹)⁻¹ * (if hγ : ∀ s, (b.e.comp ζ) s ∈ range b.e then
      t (r1.comp ⟨fun s => ⟨(b.e.comp ζ) s, hγ s⟩, by fun_prop⟩) else 1) * (lm (b.e (ζ 1)))⁻¹ = _
    rw [dif_pos h, inv_inv]
    congr 3
    ext s; exact congrArg Prod.fst (hre (ζ s) (h s))
  obtain ⟨T, hT, hTf, hTe⟩ := b.lift f (fun y => ⟨sc y, hsc y⟩) hR hTP (fun γ hγ => by
    obtain ⟨ζ, hζ⟩ := lift_inj b.e hi γ fun s => hγ (mem_range_self s)
    have e : γ = b.e.comp ζ := (ContinuousMap.ext hζ).symm
    rw [e, hTPe, map_mul, map_mul, map_inv, hl1, hl1, hft]
    let G : C(I × I, V) := ⟨fun p => b.e ((ζ p.2).1, ⟨_, hmI p.1 (ζ p.2).2⟩), by fun_prop⟩
    have h := hR.square G (subset_univ _)
    have e0 : side₁ G 0 = b.e.comp ζ := by
      ext s; exact congrArg (fun r => b.e ((ζ s).1, r)) (Subtype.ext (by simp))
    have e1 : side₁ G 1 = ⟨fun s => b.e ((ζ s).1, 0), by fun_prop⟩ := by
      ext s; exact congrArg (fun r => b.e ((ζ s).1, r)) (Subtype.ext (by simp))
    rw [e0, e1] at h
    change R (b.e.comp ζ) * R (pt (ζ 1)) = R (pt (ζ 0)) * _ at h
    change R (pt (ζ 0)) * R (⟨fun s => b.e ((ζ s).1, 0), by fun_prop⟩ : C(I, V)) * (R (pt (ζ 1)))⁻¹ = R (b.e.comp ζ)
    rw [← h]; group)
  refine ⟨T, hT, hTf, fun γ => ?_⟩
  rw [hTe _ (by rintro _ ⟨s, rfl⟩; exact ⟨_, rfl⟩)]
  have := hTPe ⟨fun s => (γ s, 0), by fun_prop⟩
  refine this.trans ?_
  change lm (b.e (γ 0, 0)) * t γ * (lm (b.e (γ 1, 0)))⁻¹ = t γ
  rw [hl0, hl0]; simp
omit [CompactSpace Sg] [T2Space V] in
theorem top_triv [T2Space Sg] (hop : ∀ j (O : Set Dk), IsOpen O → (∀ w ∈ O, ‖w.1‖ < 1) → IsOpen (b.a j '' O))
    {H : Type} [Group H] {t : C(I, Sg) → H} (ht : IsTr univ t) (hF : ∀ γ : C(I, Sg), range γ ⊆ b.Fl → γ 0 = γ 1 → t γ = 1)
    (γ : C(I, Sg)) (h01 : γ 0 = γ 1) : t γ = 1 := by
  classical
  have hxc := xp_cont
  obtain ⟨ex, hex1, hex2⟩ := b.glueD hop (X := I) ⟨fun p => p.2.1, by fun_prop⟩
    (fun j => (b.a j).comp ⟨fun p => xp p.1 p.2, hxc⟩) (fun u j w h => congrArg (b.a j) (xp_one u h))
  obtain ⟨θF, hθF⟩ := exists_potential (ht.mono (subset_univ b.Fl)) hF
  choose θ hθ using fun j => conv_pot rD ⟨Subtype.val, continuous_subtype_val⟩ rD_eq ht (b.a j)
  let w1 : Dk := ⟨1, by simp⟩
  let κ : Fin k × Bool → H := fun j => θF (b.a j w1) * (θ j w1)⁻¹
  have hκ : ∀ j w, ‖w.1‖ = 1 → κ j * θ j w = θF (b.a j w) := by
    intro j w hw
    obtain ⟨s, hs⟩ := exists_circ hw
    let ζ : C(I, Dk) := ⟨fun u => cD (u * s), by fun_prop⟩
    have z0 : ζ 0 = w1 := Subtype.ext (by change circ (0 * s) = 1; rw [zero_mul, circ_apply]; simp)
    have z1 : ζ 1 = w := Subtype.ext (by change circ (1 * s) = w.1; rw [one_mul, hs])
    have h1 := hθ j ζ
    have h2 := hθF ((b.a j).comp ζ) (by rintro _ ⟨u, rfl⟩; exact b.a_Fl (norm_circ _))
    rw [h1] at h2
    change (θ j (ζ 0))⁻¹ * θ j (ζ 1) = (θF (b.a j (ζ 0)))⁻¹ * θF (b.a j (ζ 1)) at h2
    rw [z0, z1] at h2
    change θF (b.a j w1) * (θ j w1)⁻¹ * θ j w = _
    rw [mul_assoc, h2]; group
  let Θ : Sg → H := fun x => if h : ∃ j w, b.a j w = x then κ h.choose * θ h.choose h.choose_spec.choose else θF x
  have hΘa : ∀ j w, Θ (b.a j w) = κ j * θ j w := fun j w => by
    have h : ∃ j' w', b.a j' w' = b.a j w := ⟨j, w, rfl⟩
    simp only [Θ]
    rw [dif_pos h]
    obtain ⟨e1, e2⟩ := b.a_inj' h.choose_spec.choose_spec
    rw [e2, e1]
  have hΘF : ∀ x ∈ b.Fl, Θ x = θF x := fun x hx => by
    by_cases h : ∃ j w, b.a j w = x
    · obtain ⟨j, w, rfl⟩ := h
      rw [hΘa, hκ j w (le_antisymm (Dk.norm_le w) (not_lt.mp fun h => hx j w h rfl))]
    · simp only [Θ, dif_neg h]
  let O : Bool → Set Sg := fun c => bif c then (⋃ j, b.a j '' {w | ‖w.1‖ ≤ 1 / 2})ᶜ else ⋃ j, b.a j '' {w | ‖w.1‖ < 1}
  have hO : ∀ c, IsOpen (O c) := by
    rintro (_ | _)
    · exact isOpen_iUnion fun j => hop j {w | ‖w.1‖ < 1} (isOpen_lt (by fun_prop) continuous_const) fun w hw => hw
    · exact (isClosed_iUnion_of_finite fun j => ((isClosed_le (by fun_prop) continuous_const).isCompact.image
        (b.a j).continuous).isClosed).isOpen_compl
  have key := path_induction (O := O) (RO.of_open hO) (fun γ => t γ = (Θ (γ 0))⁻¹ * Θ (γ 1)) (by
      rintro (_ | _) γ hγ
      · obtain ⟨j, hj⟩ := const_index (fun j => {s | γ s ∈ range (b.a j)}) (fun j =>
          ((isCompact_range (b.a j).continuous).isClosed).preimage γ.continuous) (fun s => by
            obtain ⟨j, w, -, e⟩ := mem_iUnion.mp (hγ (mem_range_self s)); exact ⟨j, w, e⟩)
          (fun j j' s ⟨w, e⟩ ⟨w', e'⟩ => (b.a_inj' (e.trans e'.symm)).1)
        obtain ⟨ζ, hζ⟩ := lift_inj (b.a j) (fun w w' e => (b.a_inj' e).2) γ hj
        have e : γ = (b.a j).comp ζ := (ContinuousMap.ext hζ).symm
        rw [e, hθ]
        change _ = (Θ (b.a j (ζ 0)))⁻¹ * Θ (b.a j (ζ 1))
        rw [hΘa, hΘa]; group
      · let G : C(I × I, Sg) := ⟨fun p => ex (p.1, γ p.2), by fun_prop⟩
        have h := ht.square G (subset_univ _)
        have e0 : side₁ G 0 = γ := by
          ext s
          change ex (0, γ s) = γ s
          rcases b.Fl_cases (γ s) with h | ⟨j, w, e⟩
          · exact hex1 _ _ h
          · rw [← e, hex2]; exact congrArg (b.a j) (xp_zero w)
        have hfl : range (side₁ G 1) ⊆ b.Fl := by
          rintro _ ⟨s, rfl⟩
          change ex (1, γ s) ∈ b.Fl
          rcases b.Fl_cases (γ s) with h | ⟨j, w, e⟩
          · rw [hex1 _ _ h]; exact h
          · rw [← e, hex2]
            refine b.a_Fl (xp_norm ?_)
            have : ¬ ‖w.1‖ ≤ 1 / 2 := fun h' => hγ (mem_range_self s) (mem_iUnion.mpr ⟨j, w, h', e⟩)
            rw [Icc.coe_one]; linarith
        have hsd : ∀ s, t (side₂ G s) = (Θ (γ s))⁻¹ * Θ (side₁ G 1 s) := by
          intro s
          rcases b.Fl_cases (γ s) with h | ⟨j, w, e⟩
          · have e1 : side₂ G s = ContinuousMap.const I (γ s) := by ext u; exact hex1 _ _ h
            have e2 : side₁ G 1 s = γ s := hex1 _ _ h
            rw [e1, e2, ht.const (mem_univ _), inv_mul_cancel]
          · have e1 : side₂ G s = (b.a j).comp ⟨fun u => xp u w, by fun_prop⟩ := by
              ext u; change ex (u, γ s) = _; rw [← e, hex2]; rfl
            have e2 : side₁ G 1 s = b.a j (xp 1 w) := by change ex (1, γ s) = _; rw [← e, hex2]; rfl
            rw [e1, e2, hθ, ← e, hΘa, hΘa]
            change (θ j (xp 0 w))⁻¹ * θ j (xp 1 w) = _
            rw [xp_zero]; group
        have hb := hθF (side₁ G 1) hfl
        rw [e0, hsd, hsd, hb, ← hΘF _ (hfl (mem_range_self 0)), ← hΘF _ (hfl (mem_range_self 1))] at h
        have h' : t γ = (Θ (γ 0))⁻¹ * Θ (side₁ G 1 0) * ((Θ (side₁ G 1 0))⁻¹ * Θ (side₁ G 1 1)) *
            ((Θ (γ 1))⁻¹ * Θ (side₁ G 1 1))⁻¹ := by rw [← h]; group
        rw [h']; group) (by
      intro γ a b' c _ h1 h2
      change t _ = _ at h1 h2 ⊢
      rw [← ht.sub_mul (subset_univ _) a b' c, h1, h2]
      have e1 : (sub γ a b') 1 = (sub γ b' c) 0 := by simp [sub_apply]
      have e2 : (sub γ a c) 0 = (sub γ a b') 0 := by simp [sub_apply]
      have e3 : (sub γ a c) 1 = (sub γ b' c) 1 := by simp [sub_apply]
      rw [e1, e2, e3]; group) γ (fun x _ => mem_iUnion.mpr (by
      by_cases h : x ∈ ⋃ j, b.a j '' {w | ‖w.1‖ ≤ 1 / 2}
      · obtain ⟨j, w, hw, e⟩ := mem_iUnion.mp h
        have hw' : ‖w.1‖ ≤ 1 / 2 := hw
        exact ⟨false, mem_iUnion.mpr ⟨j, w, (by linarith : ‖w.1‖ < 1), e⟩⟩
      · exact ⟨true, h⟩))
  rw [key, h01, inv_mul_cancel]
end Body
end g15s
end Tr
end
end
section
open Set Topology unitInterval Metric OMA.S_mo_66795
noncomputable section
namespace Tr
section g16
instance pcI : PathConnectedSpace I := isPathConnected_iff_pathConnectedSpace.mp
  ((convex_Icc (0 : ℝ) 1).isPathConnected ⟨0, by simp⟩)
theorem exists_canonical' (X : Type) [TopologicalSpace X] : ∃ (H : Type) (_ : Group H)
    (τ : C(I, X) → H), IsTr univ τ ∧ ∀ γ : C(I, X), γ 0 = γ 1 → τ γ = 1 → NullIn univ γ := by
  classical
  choose H gH τ hτ hn using fun x : X => exists_canonical (isPathConnected_pathComponent (x := x))
  have hr : ∀ x (Y : Type) [TopologicalSpace Y] [PathConnectedSpace Y] (F : C(Y, X)) y,
      F y ∈ pathComponent x → range F ⊆ pathComponent x := by
    rintro x Y _ _ F y h _ ⟨z, rfl⟩
    have h1 : Joined (F y) (F z) := ((PathConnectedSpace.joined y z).map F.continuous)
    exact h.trans h1
  refine ⟨∀ x, H x, inferInstance, fun γ x => if range γ ⊆ pathComponent x then τ x γ else 1, ?_, ?_⟩
  · intro F _
    choose θ hθ using fun x => show ∃ θ : ℝ × ℝ → H x, ∀ a b,
        (if range (seg F a b) ⊆ pathComponent x then τ x (seg F a b) else 1) = (θ a)⁻¹ * θ b from by
      by_cases h : range F ⊆ pathComponent x
      · obtain ⟨θ, hθ⟩ := hτ x F h
        exact ⟨θ, fun a b => by rw [if_pos ((range_seg F a b).trans h), hθ]⟩
      · refine ⟨fun _ => 1, fun a b => ?_⟩
        rw [if_neg fun h' => h (hr x (ℝ × ℝ) F _ (h' (mem_range_self 0)))]; simp
    exact ⟨fun a x => θ x a, fun a b => funext fun x => hθ x a b⟩
  · intro γ h01 h
    have h1 := congrFun h (γ 0)
    have h2 : range γ ⊆ pathComponent (γ 0) := hr _ I γ 0 (mem_pathComponent_self _)
    have h3 : τ (γ 0) γ = 1 := (if_pos h2).symm.trans h1
    exact (hn _ γ h2 h01 h3).mono (subset_univ _)
abbrev E2 := EuclideanSpace ℝ (Fin 2)
abbrev E3 := EuclideanSpace ℝ (Fin 3)
def cE : ℂ ≃ₗᵢ[ℝ] E2 := Complex.orthonormalBasisOneI.repr
def bDf (z : Dk) : Ball 2 := ⟨cE z.1, by rw [mem_closedBall_zero_iff, cE.norm_map]; exact Dk.norm_le z⟩
def bDg (z : Ball 2) : Dk := ⟨cE.symm z.1, by
  rw [mem_closedBall_zero_iff, cE.symm.norm_map]; exact mem_closedBall_zero_iff.mp z.2⟩
theorem bDf_cont : Continuous bDf := by
  unfold bDf; exact Continuous.subtype_mk (cE.continuous.comp continuous_subtype_val) _
theorem bDg_cont : Continuous bDg := by
  unfold bDg; exact Continuous.subtype_mk (cE.symm.continuous.comp continuous_subtype_val) _
def bD : Dk ≃ₜ Ball 2 := ⟨⟨bDf, bDg, fun z => Subtype.ext (cE.symm_apply_apply z.1),
  fun z => Subtype.ext (cE.apply_symm_apply z.1)⟩, bDf_cont, bDg_cont⟩
theorem bD_norm (z : Dk) : ‖(bD z).1‖ = ‖z.1‖ := by
  change ‖cE z.1‖ = _; exact cE.norm_map _
theorem mkBody {M : Type} [TopologicalSpace M] [T2Space M] {Sg : Type} [TopologicalSpace Sg]
    [CompactSpace Sg] (E : C(Sg × I, M))
    (hE : ∀ p q, E p = E q → p = q ∨ (p.2 = 0 ∧ q.2 = 0)) {P F V S : Set M} (hP : P = range E)
    (hF : F = range fun x => E (x, 1)) {k : ℕ} {h : Fin k → Handle → M}
    (h1 : ∀ i, IsEmbedding (h i)) (h2 : Pairwise fun i j => Disjoint (range (h i)) (range (h j)))
    (h3 : ∀ i p, h i p ∈ P ↔ EndDisk p) (h4 : ∀ i p, EndDisk p → h i p ∈ F)
    (hV : V = P ∪ ⋃ i, range (h i))
    (hS : S = (F \ ⋃ i, h i '' {p | EndDisk p ∧ ‖p.2.val‖ < 1}) ∪ ⋃ i, h i '' {p | ‖p.2.val‖ = 1}) :
    ∃ b : Body Sg ↥V k, (∀ p, (b.e p).1 = E p) ∧ (∀ i p, (b.h i p).1 = h i (p.1, bD p.2)) ∧
      ∀ v : ↥V, v.1 ∈ S ↔ (∃ x ∈ b.Fl, v = b.e (x, 1)) ∨ ∃ i t, ∃ z : Dk, ‖z.1‖ = 1 ∧
        v = b.h i (t, z) := by
  have hEV : ∀ p, E p ∈ V := fun p => by rw [hV, hP]; exact Or.inl ⟨p, rfl⟩
  have hhV : ∀ i p, h i p ∈ V := fun i p => by rw [hV]; exact Or.inr (mem_iUnion.mpr ⟨i, p, rfl⟩)
  let E1 : C(Sg, M) := E.comp ⟨fun x => (x, 1), by fun_prop⟩
  have hE1 : Function.Injective E1 := fun x y e => by
    rcases hE _ _ e with e | ⟨e, -⟩
    · exact (Prod.mk.inj e).1
    · exact absurd e one_ne_zero
  let en : Bool → I := fun c => bif c then 1 else 0
  have hen : ∀ c z, EndDisk ((en c, z) : Handle) := fun c z => by cases c; exact Or.inl rfl; exact Or.inr rfl
  have ha : ∀ j : Fin k × Bool, ∃ a : C(Dk, Sg), ∀ z, E1 (a z) = h j.1 (en j.2, bD z) := fun j => by
    refine lift_inj E1 hE1 ⟨fun z => h j.1 (en j.2, bD z), (h1 j.1).continuous.comp
      (continuous_const.prodMk bD.continuous)⟩ fun z => ?_
    have := h4 j.1 _ (hen j.2 (bD z))
    rw [hF] at this; exact this
  choose a ha using ha
  let b : Body Sg ↥V k :=
    { e := ⟨fun p => ⟨E p, hEV p⟩, by fun_prop⟩
      h := fun i => ⟨fun p => ⟨h i (p.1, bD p.2), hhV i _⟩, Continuous.subtype_mk
        ((h1 i).continuous.comp (continuous_fst.prodMk (bD.continuous.comp continuous_snd))) _⟩
      a := a
      e_inj := fun p q e => hE p q (congrArg Subtype.val e)
      h_inj := fun i p q e => by
        have := (h1 i).injective (congrArg Subtype.val e)
        exact Prod.ext (Prod.mk.inj this).1 (bD.injective (Prod.mk.inj this).2)
      h_disj := fun i j hij p q e => Set.disjoint_left.mp (h2 hij) ⟨_, rfl⟩ ⟨_, (congrArg Subtype.val e).symm⟩
      a0 := fun i z => Subtype.ext (ha (i, false) z).symm
      a1 := fun i z => Subtype.ext (ha (i, true) z).symm
      h_e := fun i t z p e => (h3 i (t, bD z)).mp (by
        rw [hP]; exact ⟨p, (congrArg Subtype.val e).symm⟩)
      cover := fun v => by
        rcases hV.subset v.2 with hp | hv
        · obtain ⟨p, hp⟩ := hP.subset hp
          exact Or.inl ⟨p, Subtype.ext hp⟩
        · obtain ⟨i, ⟨t, z⟩, hp⟩ := mem_iUnion.mp hv
          exact Or.inr ⟨i, (t, bD.symm z), Subtype.ext (by
            change h i (t, bD (bD.symm z)) = _; rw [bD.apply_symm_apply]; exact hp)⟩ }
  have hba : ∀ j z, E (b.a j z, 1) = h j.1 (en j.2, bD z) := ha
  refine ⟨b, fun p => rfl, fun i p => rfl, fun v => ?_⟩
  rw [hS]
  constructor
  · rintro (⟨hv, hv'⟩ | hv)
    · rw [hF] at hv
      obtain ⟨x, hx⟩ := hv
      refine Or.inl ⟨x, fun j w hw e => hv' (mem_iUnion.mpr ⟨j.1, (en j.2, bD w), ⟨hen _ _, ?_⟩, ?_⟩),
        Subtype.ext hx.symm⟩
      · change ‖(bD w).1‖ < 1; rw [bD_norm]; exact hw
      · rw [← hba, e]; exact hx
    · obtain ⟨i, ⟨t, z⟩, hz, hp⟩ := mem_iUnion.mp hv
      refine Or.inr ⟨i, t, bD.symm z, ?_, Subtype.ext ?_⟩
      · rw [← bD_norm, bD.apply_symm_apply]; exact hz
      · change v.1 = h i (t, bD (bD.symm z)); rw [bD.apply_symm_apply]; exact hp.symm
  · rintro (⟨x, hx, rfl⟩ | ⟨i, t, z, hz, rfl⟩)
    · refine Or.inl ⟨by rw [hF]; exact ⟨x, rfl⟩, fun hv => ?_⟩
      obtain ⟨i, ⟨t, z⟩, ⟨hz1, hz2⟩, hp⟩ := mem_iUnion.mp hv
      have key : ∀ c, t = en c → False := by
        rintro c rfl
        refine hx (i, c) (bD.symm z) (by rw [← bD_norm, bD.apply_symm_apply]; exact hz2) (hE1 ?_)
        change E (b.a (i, c) _, 1) = E (x, 1)
        rw [hba, bD.apply_symm_apply]; exact hp
      rcases hz1 with h | h
      · exact key false h
      · exact key true h
    · exact Or.inr (mem_iUnion.mpr ⟨i, (t, bD z), by change ‖(bD z).1‖ = 1; rw [bD_norm]; exact hz, rfl⟩)
theorem Body.TE_of_inj {Sg V : Type} [TopologicalSpace Sg] [CompactSpace Sg] [TopologicalSpace V]
    [T2Space V] {k : ℕ} (b : Body Sg V k) (hi : Function.Injective b.e) : b.TE := by
  classical
  intro H _ τ hτ
  obtain ⟨r, hr⟩ := lift_inj b.e hi ⟨fun v : ↥(range b.e) => v.1, continuous_subtype_val⟩ fun v => v.2
  let r1 : C(↥(range b.e), Sg) := ⟨fun v => (r v).1, by fun_prop⟩
  refine ⟨_, IsTr.part r1 hτ (fun _ => mem_univ _) (fun _ => 1), fun γ => ?_⟩
  have h : ∀ t, (b.top.comp γ) t ∈ range b.e := fun t => ⟨(γ t, 1), rfl⟩
  change (if hγ : ∀ t, (b.top.comp γ) t ∈ range b.e then
    τ (r1.comp ⟨fun t => ⟨(b.top.comp γ) t, hγ t⟩, by fun_prop⟩) else 1) = _
  rw [dif_pos h]
  congr 1
  ext t
  have : r ⟨b.e (γ t, 1), h t⟩ = (γ t, 1) := hi (hr ⟨b.e (γ t, 1), h t⟩)
  exact congrArg Prod.fst this
theorem Body.TE_of_pot {Sg V : Type} [TopologicalSpace Sg] [TopologicalSpace V] {k : ℕ}
    (b : Body Sg V k) (hp : ∀ (H : Type) [Group H] (τ : C(I, Sg) → H), IsTr univ τ →
      ∃ θ : Sg → H, ∀ γ : C(I, Sg), τ γ = (θ (γ 0))⁻¹ * θ (γ 1)) : b.TE := by
  classical
  intro H _ τ hτ
  obtain ⟨θ, hθ⟩ := hp H τ hτ
  refine ⟨_, IsTr.pot _ (fun v => if h : ∃ x, b.top x = v then θ h.choose else 1), fun γ => ?_⟩
  have h1 : ∀ x, (if h : ∃ y, b.top y = b.top x then θ h.choose else 1) = θ x := fun x => by
    have h : ∃ y, b.top y = b.top x := ⟨x, rfl⟩
    rw [dif_pos h, b.top_inj h.choose_spec]
  rw [hθ]
  change (if h : ∃ y, b.top y = b.top (γ 0) then θ h.choose else 1)⁻¹ *
    (if h : ∃ y, b.top y = b.top (γ 1) then θ h.choose else 1) = _
  rw [h1, h1]
abbrev S2 := ↥(sphere (0 : E3) 1)
theorem stereo (v : S2) : ∃ (p : C(ℂ, S2)) (r : S2 → ℂ), IsOpenMap p ∧ range p = {v}ᶜ ∧
    ContinuousOn r {v}ᶜ ∧ (∀ z, r (p z) = z) ∧ ∀ x, x ≠ v → p (r x) = x := by
  have : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨by simp⟩
  let e := stereographic' 2 v
  have hs : e.source = {v}ᶜ := stereographic'_source v
  have ht : e.target = univ := stereographic'_target v
  have hc : Continuous e.symm := by
    have := e.symm.continuousOn
    rwa [e.symm_source, ht, continuousOn_univ] at this
  refine ⟨⟨fun z => e.symm (cE z), hc.comp cE.continuous⟩, fun x => cE.symm (e x), ?_, ?_, ?_, ?_, ?_⟩
  · intro O hO
    have h1 : IsOpen (cE '' O) := cE.toHomeomorph.isOpenMap O hO
    have h2 := e.symm.isOpen_image_of_subset_source h1 (by rw [e.symm_source, ht]; exact subset_univ _)
    rwa [image_image] at h2
  · ext x
    constructor
    · rintro ⟨z, rfl⟩
      rw [← hs]; exact e.map_target (by rw [ht]; exact mem_univ _)
    · intro hx
      exact ⟨cE.symm (e x), by
        change e.symm (cE (cE.symm (e x))) = x
        rw [cE.apply_symm_apply, e.left_inv (hs ▸ hx)]⟩
  · rw [← hs]; exact cE.symm.continuous.comp_continuousOn e.continuousOn
  · intro z
    change cE.symm (e (e.symm (cE z))) = z
    rw [e.right_inv (by rw [ht]; exact mem_univ _), cE.symm_apply_apply]
  · intro x hx
    change e.symm (cE (cE.symm (e x))) = x
    rw [cE.apply_symm_apply, e.left_inv (hs ▸ hx)]
theorem S2_ne (x : S2) : ∃ x', x ≠ x' := by
  refine ⟨-x, fun h => ?_⟩
  have h1 : x.1 = -x.1 := congrArg Subtype.val h
  have h2 : x.1 = 0 := by
    have h4 : (2 : ℝ) • x.1 = 0 := by rw [two_smul]; nth_rewrite 2 [h1]; simp
    exact (smul_eq_zero.mp h4).resolve_left two_ne_zero
  have h3 := mem_sphere_zero_iff_norm.mp x.2
  rw [h2, norm_zero] at h3; exact zero_ne_one h3
theorem S2_plan {H0 : Type} [Group H0] (τ0 : C(I, S2) → H0) : Plan S2 τ0 := by
  intro x x' hx
  obtain ⟨p, r, h1, h2, h3, h4, h5⟩ := stereo x'
  have hpi : Function.Injective p := fun z w e => by rw [← h4 z, e, h4]
  refine ⟨{ G := Unit, act := 1, pd := ⟨fun _ _ => toFinite _, fun g hg => absurd rfl hg⟩, p := p, po := h1
            pe := fun z w => ⟨fun e => ⟨(), hpi e⟩, fun ⟨_, e⟩ => congrArg p e⟩
            free := fun _ _ _ => rfl
            lift := fun f hf z hz => ?_
            mono := fun η η' _ h _ => hpi h }, ?_, ?_⟩
  · have hfv : ∀ w, f w ≠ x' := fun w => by
      have := hf (mem_range_self w); rw [h2] at this; exact this
    refine ⟨⟨fun w => r (f w), h3.comp_continuous f.continuous hfv⟩, ?_, fun w => h5 _ (hfv w)⟩
    change r (f 0) = z; rw [← hz, h4]
  · change x ∈ range p; rw [h2]; exact hx
  · rintro γ - hγ _ ⟨t, rfl⟩
    change γ t ∈ range p; rw [h2]; exact hγ t
theorem S2_pot (H : Type) [Group H] (τ : C(I, S2) → H) (hτ : IsTr univ τ) :
    ∃ θ : S2 → H, ∀ γ : C(I, S2), τ γ = (θ (γ 0))⁻¹ * θ (γ 1) := by
  classical
  obtain ⟨v, -⟩ : ∃ v : S2, True := ⟨⟨EuclideanSpace.single 0 1, by simp⟩, trivial⟩
  obtain ⟨v', hv⟩ := S2_ne v
  have key : ∀ w : S2, ∃ θ : S2 → H, ∀ γ : C(I, S2), range γ ⊆ {w}ᶜ → τ γ = (θ (γ 0))⁻¹ * θ (γ 1) := by
    intro w
    obtain ⟨p, r, -, h2, h3, h4, h5⟩ := stereo w
    obtain ⟨θ, hθ⟩ := conv_pot (ContinuousMap.id ℂ) (ContinuousMap.id ℂ) (fun _ => rfl) hτ p
    refine ⟨fun x => θ (r x), fun γ hγ => ?_⟩
    have hγ' : ∀ t, γ t ≠ w := fun t => hγ (mem_range_self t)
    have e : γ = p.comp ⟨fun t => r (γ t), h3.comp_continuous γ.continuous hγ'⟩ := by
      refine ContinuousMap.ext fun t => ?_; exact (h5 _ (hγ' t)).symm
    conv_lhs => rw [e]
    exact hθ _
  obtain ⟨θ, hθ⟩ := key v
  obtain ⟨θ', hθ'⟩ := key v'
  obtain ⟨u, hu1, hu2⟩ : ∃ u : S2, u ≠ v ∧ u ≠ v' := by
    obtain ⟨p, r, -, h2, -, h4, h5⟩ := stereo v
    refine ⟨p (r v' + 1), ?_, fun h => ?_⟩
    · have : p (r v' + 1) ∈ ({v}ᶜ : Set S2) := h2 ▸ mem_range_self _
      exact this
    · have := h4 (r v' + 1)
      rw [h] at this; simp at this
  have hov : ∀ x : S2, x ≠ v → x ≠ v' → θ x * (θ' x)⁻¹ = θ u * (θ' u)⁻¹ := by
    intro x hx hx'
    obtain ⟨p, r, -, h2, -, h4, h5⟩ := stereo v
    have hpc : IsPathConnected ({r v'}ᶜ : Set ℂ) := by
      refine isPathConnected_compl_singleton_of_one_lt_rank ?_ _
      rw [Complex.rank_real_complex]; norm_num
    have hrn : ∀ y : S2, y ≠ v → y ≠ v' → r y ∈ ({r v'}ᶜ : Set ℂ) := fun y h h' e => h' (by
      rw [← h5 y h, show r y = r v' from e, h5 v' hv.symm])
    obtain ⟨π, hπ⟩ := hpc.joinedIn _ (hrn u hu1 hu2) _ (hrn x hx hx')
    let γ : C(I, S2) := p.comp ⟨π, π.continuous⟩
    have g0 : γ 0 = u := by change p (π 0) = u; rw [π.source, h5 u hu1]
    have g1 : γ 1 = x := by change p (π 1) = x; rw [π.target, h5 x hx]
    have a1 := hθ γ (by rintro _ ⟨t, rfl⟩; exact h2 ▸ mem_range_self (π t))
    have a2 := hθ' γ (by
      rintro _ ⟨t, rfl⟩ (e : p (π t) = v')
      exact hπ t (by rw [mem_singleton_iff, ← e, h4]))
    rw [g0, g1] at a1 a2
    rw [a1] at a2
    have : θ x = θ u * ((θ' u)⁻¹ * θ' x) := by rw [← a2]; group
    rw [this]; group
  let c := θ u * (θ' u)⁻¹
  let Θ : S2 → H := fun x => if x = v then c * θ' x else θ x
  have hΘ' : ∀ x, x ≠ v' → Θ x = c * θ' x := fun x hx => by
    by_cases h : x = v
    · simp only [Θ, if_pos h]
    · simp only [Θ, if_neg h]
      rw [show c = θ x * (θ' x)⁻¹ from (hov x h hx).symm]; group
  have hΘ : ∀ x, x ≠ v → Θ x = θ x := fun x hx => by simp only [Θ, if_neg hx]
  refine ⟨Θ, fun γ => ?_⟩
  let O : Bool → Set S2 := fun b => bif b then {v}ᶜ else {v'}ᶜ
  refine path_induction (O := O) (RO.of_open (by rintro (_ | _) <;> exact isOpen_compl_singleton))
    (fun γ => τ γ = (Θ (γ 0))⁻¹ * Θ (γ 1)) ?_ ?_ γ (fun x _ => ?_)
  · rintro (_ | _) γ hγ
    · have h0 : ∀ t, γ t ≠ v' := fun t => hγ (mem_range_self t)
      change τ γ = _
      rw [hθ' γ hγ, hΘ' _ (h0 0), hΘ' _ (h0 1)]; group
    · have h0 : ∀ t, γ t ≠ v := fun t => hγ (mem_range_self t)
      change τ γ = _
      rw [hθ γ hγ, hΘ _ (h0 0), hΘ _ (h0 1)]
  · intro γ a b c _ h1 h2
    change τ _ = _ at h1 h2 ⊢
    rw [← hτ.sub_mul (subset_univ _) a b c, h1, h2]
    have e1 : (sub γ a b) 1 = (sub γ b c) 0 := by simp [sub_apply]
    have e2 : (sub γ a c) 0 = (sub γ a b) 0 := by simp [sub_apply]
    have e3 : (sub γ a c) 1 = (sub γ b c) 1 := by simp [sub_apply]
    rw [e1, e2, e3]; group
  · by_cases h : x = v
    · exact mem_iUnion.mpr ⟨false, fun h' => hv (h.symm.trans h')⟩
    · exact mem_iUnion.mpr ⟨true, h⟩
end g16
section g17
variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] {B V S : Set M}
  {H0 : Type} [Group H0] {τ0 : C(I, ↥B) → H0}
theorem PCh.ne {X : Type} [TopologicalSpace X] {τ : C(I, X) → H0} (P : PCh X τ) (x : X) : ∃ x', x ≠ x' := by
  by_contra h
  push Not at h
  have h1 : ∀ z, ∃ g, P.act g 0 = z := fun z => (P.pe 0 z).mp ((h _).symm.trans (h _))
  choose f hf using h1
  have h2 := P.pd.fin (closedBall 0 1) (isCompact_closedBall 0 1)
  have h3 : (closedBall (0 : ℂ) 1).Finite := by
    refine (h2.image fun g => P.act g 0).subset fun z hz => ⟨f z, ⟨z, ⟨0, by simp, hf z⟩, hz⟩, hf z⟩
  exact ((infinite_range_of_injective (jc_circ_inj)).mono (by
    rintro _ ⟨t, rfl⟩; exact mem_closedBall_zero_iff.mpr (norm_circ _).le)) h3
where
  jc_circ_inj : Function.Injective fun n : ℕ => circ ⟨1 / (n + 2 : ℝ), by positivity, by
      rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]⟩ := by
    intro n m e
    have hp : ∀ n : ℕ, (0 : ℝ) < 1 / (n + 2) ∧ (1 : ℝ) / (n + 2) < 1 := fun n => ⟨by positivity, by
      rw [div_lt_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]⟩
    rcases jc_circ.2 _ _ e with h | ⟨h, -⟩ | ⟨h, -⟩
    · have h1 : (1 : ℝ) / (n + 2) = 1 / (m + 2) := congrArg Subtype.val h
      rw [div_eq_div_iff (by positivity) (by positivity)] at h1
      exact_mod_cast (by linarith : (n : ℝ) = m)
    · exact absurd (congrArg Subtype.val h) (hp n).1.ne'
    · exact absurd (congrArg Subtype.val h) (hp n).2.ne
def inV {B V : Set M} (γ : C(I, ↥B)) (h : ∀ t, (γ t).1 ∈ V) : C(I, ↥V) := ⟨fun t => ⟨(γ t).1, h t⟩, by fun_prop⟩
def TLf (B V : Set M) : Prop := ∀ (F H : Type) [Group F] [Group H] (f : H →* F), Function.Surjective f →
  ∀ R : C(I, ↥V) → F, IsTr univ R → ∀ tB : C(I, ↥B) → H, IsTr univ tB →
  (∀ (γ : C(I, ↥B)) (h : ∀ t, (γ t).1 ∈ V), f (tB γ) = R (inV γ h)) → ∃ Y : C(I, ↥V) → H, IsTr univ Y ∧
  (∀ γ, f (Y γ) = R γ) ∧ ∀ (γ : C(I, ↥B)) (h : ∀ t, (γ t).1 ∈ V), Y (inV γ h) = tB γ
def rB3 : C(E3, Ball 3) := ⟨fun z => ⟨(1 / max 1 ‖z‖) • z, by
  have h : (0 : ℝ) < max 1 ‖z‖ := lt_of_lt_of_le one_pos (le_max_left _ _)
  rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div, one_mul,
    div_le_one h]
  exact le_max_right _ _⟩, by
  have : Continuous fun z : E3 => 1 / max 1 ‖z‖ := Continuous.div (by fun_prop) (by fun_prop)
    fun z => (lt_of_lt_of_le one_pos (le_max_left _ _)).ne'
  fun_prop⟩
theorem rB3_eq (w : Ball 3) : rB3 w.1 = w := Subtype.ext (by
  change (1 / max 1 ‖w.1‖) • w.1 = w.1
  rw [max_eq_left (mem_closedBall_zero_iff.mp w.2)]; simp)
theorem exists_body (hBc : IsClosed B) (hCB : CompressionBody B V S) (hτ0 : IsTr univ τ0)
    (hPB : ∀ x : ↥B, ∃ P : PCh ↥B τ0, x ∈ range P.p ∧ IsClosed (range P.p)) :
    ∃ (Sg : Type) (_ : TopologicalSpace Sg) (_ : CompactSpace Sg) (_ : T2Space Sg) (k : ℕ)
      (b : Body Sg ↥V k), b.TE ∧ (∀ v : ↥V, v.1 ∈ B → ∃ y, v = b.e (y, 0)) ∧
      (∀ v : ↥V, v.1 ∈ S ↔ (∃ x ∈ b.Fl, v = b.e (x, 1)) ∨ ∃ i t, ∃ z : Dk, ‖z.1‖ = 1 ∧
        v = b.h i (t, z)) ∧ S ⊆ V ∧ ∃ (K0 : Type) (_ : Group K0) (τ : C(I, Sg) → K0),
      IsTr univ τ ∧ Plan Sg τ ∧ (∀ x : Sg, ∃ x', x ≠ x') ∧ TLf B V ∧
      ∀ (γ : C(I, ↥B)) (h : ∀ t, (γ t).1 ∈ V), ∃ δ : C(I, Sg), (∀ t, b.e (δ t, 0) = inV γ h t) ∧
        (γ 0 = γ 1 → δ 0 = δ 1) := by
  obtain ⟨-, hclo, P, F, hSt, k, h, h1, h2, h3, h4, hV, hS⟩ := hCB
  have hFP : F ⊆ P := by
    rcases hSt with ⟨-, e, -, rfl, rfl⟩ | ⟨-, e, -, -, rfl, rfl⟩
    · exact image_subset_range _ _
    · rintro _ ⟨x, rfl⟩; exact ⟨_, rfl⟩
  have hSV : S ⊆ V := by
    rw [hS, hV]
    refine union_subset_union (sdiff_subset.trans hFP) (iUnion_mono fun i => image_subset_range _ _)
  rcases hSt with ⟨hN, e, he, hP, hF⟩ | ⟨hN, e, he, he0, hP, hF⟩
  · let E : C(S2 × I, M) := ⟨fun p => e ⟨(p.2 : ℝ) • p.1.1, by
      rw [mem_closedBall_zero_iff, norm_smul, mem_sphere_zero_iff_norm.mp p.1.2, mul_one,
        Real.norm_of_nonneg p.2.2.1]; exact p.2.2.2⟩, he.continuous.comp (by fun_prop)⟩
    have hEv : ∀ (x : S2) (s : I) h, E (x, s) = e ⟨(s : ℝ) • x.1, h⟩ := fun _ _ _ => rfl
    have hn : ∀ (x : S2) (s : I), ‖(s : ℝ) • x.1‖ = s := fun x s => by
      rw [norm_smul, mem_sphere_zero_iff_norm.mp x.2, mul_one, Real.norm_of_nonneg s.2.1]
    have hE : ∀ p q, E p = E q → p = q ∨ (p.2 = 0 ∧ q.2 = 0) := by
      rintro ⟨x, s⟩ ⟨y, t⟩ hpq
      have h5 : (s : ℝ) • x.1 = (t : ℝ) • y.1 := congrArg Subtype.val (he.injective hpq)
      have h6 : (s : ℝ) = t := by rw [← hn x s, h5, hn]
      by_cases h0 : (s : ℝ) = 0
      · exact Or.inr ⟨Subtype.ext h0, Subtype.ext (h6 ▸ h0)⟩
      · rw [h6] at h5
        exact Or.inl (Prod.ext (Subtype.ext (smul_right_injective _ (h6 ▸ h0) h5)) (Subtype.ext h6))
    have hPE : P = range E := by
      rw [hP]
      ext v
      constructor
      · rintro ⟨y, rfl⟩
        by_cases hy : y.1 = 0
        · obtain ⟨x0, -⟩ : ∃ v : S2, True := ⟨⟨EuclideanSpace.single 0 1, by simp⟩, trivial⟩
          refine ⟨(x0, 0), congrArg e (Subtype.ext ?_)⟩
          change ((0 : I) : ℝ) • x0.1 = y.1; rw [hy]; simp
        · have hy' : ‖y.1‖ ≠ 0 := norm_ne_zero_iff.mpr hy
          refine ⟨(⟨‖y.1‖⁻¹ • y.1, by
            rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hy']⟩,
            ⟨‖y.1‖, norm_nonneg _, mem_closedBall_zero_iff.mp y.2⟩), congrArg e (Subtype.ext ?_)⟩
          change ‖y.1‖ • ‖y.1‖⁻¹ • y.1 = y.1
          rw [smul_smul, mul_inv_cancel₀ hy', one_smul]
      · rintro ⟨p, rfl⟩; exact ⟨_, rfl⟩
    have hFE : F = range fun x => E (x, 1) := by
      rw [hF]
      ext v
      constructor
      · rintro ⟨y, hy, rfl⟩
        refine ⟨⟨y.1, mem_sphere_zero_iff_norm.mpr hy⟩, congrArg e (Subtype.ext ?_)⟩
        change ((1 : I) : ℝ) • y.1 = y.1; simp
      · rintro ⟨x, rfl⟩
        exact ⟨_, by change ‖((1 : I) : ℝ) • x.1‖ = 1; rw [hn]; simp, rfl⟩
    obtain ⟨b, hb1, hb2, hb3⟩ := mkBody E hE hPE hFE h1 h2 h3 h4 hV hS
    refine ⟨S2, inferInstance, inferInstance, inferInstance, k, b, b.TE_of_pot S2_pot, ?_, hb3, hSV,
      Unit, inferInstance, fun _ => 1, IsTr.one, S2_plan _, S2_ne, ?_, fun γ h => absurd (show (γ 0).1 ∈ B ∩ V from
        ⟨(γ 0).2, h 0⟩) (by rw [hN]; exact fun h => h)⟩
    · intro v hv
      exact absurd (show v.1 ∈ B ∩ V from ⟨hv, v.2⟩) (by rw [hN]; exact fun h => h)
    · intro F' H' _ _ f hf R hR tB htB _
      classical
      have heV : ∀ y, e y ∈ V := fun y => by rw [hV, hP]; exact Or.inl ⟨y, rfl⟩
      let eV : C(Ball 3, ↥V) := ⟨fun y => ⟨e y, heV y⟩, Continuous.subtype_mk he.continuous _⟩
      have heVi : Function.Injective eV := fun x y h => he.injective (congrArg Subtype.val h)
      have : CompactSpace (Ball 3) := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
      obtain ⟨ξ, hξ⟩ := conv_pot rB3 ⟨Subtype.val, continuous_subtype_val⟩ rB3_eq hR eV
      choose sc hsc using id hf
      let Θ : ↥V → H' := fun v => if h : ∃ y, eV y = v then sc (ξ h.choose) else 1
      have hΘ : ∀ y, f (Θ (eV y)) = ξ y := fun y => by
        have h : ∃ z, eV z = eV y := ⟨y, rfl⟩
        have e1 : h.choose = y := heVi h.choose_spec
        simp only [Θ]
        rw [dif_pos h, e1, hsc]
      obtain ⟨Y, hY, hYf, -⟩ := b.lift f hf hR (IsTr.pot (range b.e) Θ) (fun γ hγ => by
        obtain ⟨ζ, hζ⟩ := lift_inj eV heVi γ (fun t => by
          obtain ⟨p, hp⟩ := hγ (mem_range_self t)
          have h5 : (γ t).1 ∈ P := by rw [← hp, hb1, hPE]; exact ⟨p, rfl⟩
          rw [hP] at h5
          obtain ⟨y, hy⟩ := h5
          exact ⟨y, Subtype.ext hy⟩)
        have e1 : γ = eV.comp ζ := (ContinuousMap.ext hζ).symm
        rw [e1, hξ, map_mul, map_inv]
        exact congrArg₂ (fun a b => a⁻¹ * b) (hΘ _) (hΘ _))
      exact ⟨Y, hY, hYf, fun γ h => absurd (show (γ 0).1 ∈ B ∩ V from ⟨(γ 0).2, h 0⟩) (by rw [hN]; exact fun h => h)⟩
  · have hNc : IsClosed (B ∩ V) := by
      have : B ∩ V = Subtype.val '' ((Subtype.val : ↥B → M) ⁻¹' V) := by
        rw [Subtype.image_preimage_coe]
      rw [this]; exact hBc.isClosedMap_subtype_val _ hclo.1
    have : CompactSpace ↥(B ∩ V) := isCompact_iff_compactSpace.mp hNc.isCompact
    obtain ⟨b, hb1, hb2, hb3⟩ := mkBody ⟨e, he.continuous⟩ (fun p q hpq => Or.inl (he.injective hpq))
      hP hF h1 h2 h3 h4 hV hS
    have hbi : Function.Injective b.e := by
      intro p q hpq
      refine he.injective ?_
      have := congrArg Subtype.val hpq
      rwa [hb1, hb1] at this
    let inc : C(↥(B ∩ V), ↥B) := ⟨fun x => ⟨x.1, x.2.1⟩, by fun_prop⟩
    have hci : ∀ (X : Type) [TopologicalSpace X] [ConnectedSpace X] (f : C(X, ↥B)) (A : Set ↥B),
        IsClopen A → ∀ x0, f x0 ∈ A → ∀ x, f x ∈ A := by
      intro X _ _ f A hA x0 h0 x
      have := (hA.preimage f.continuous).eq_univ ⟨x0, h0⟩
      exact this.symm.subset (mem_univ x)
    have hch : ∀ x : ↥(B ∩ V), ∃ Q : PCh ↥(B ∩ V) (fun γ => τ0 (inc.comp γ)), x ∈ range Q.p ∧
        ∀ γ : C(I, ↥(B ∩ V)), γ 0 ∈ range Q.p → range γ ⊆ range Q.p := by
      intro x
      obtain ⟨Q, ⟨z0, hz0⟩, hcl⟩ := hPB (inc x)
      have hQV : ∀ z, (Q.p z).1 ∈ V := hci ℂ Q.p _ hclo z0 (by rw [hz0]; exact x.2.2)
      let p' : C(ℂ, ↥(B ∩ V)) := ⟨fun z => ⟨(Q.p z).1, (Q.p z).2, hQV z⟩, by fun_prop⟩
      have hp' : ∀ z, inc (p' z) = Q.p z := fun z => rfl
      have hinc : Function.Injective inc := fun x y e => Subtype.ext
        (show x.1 = y.1 from congrArg (fun w : ↥B => w.1) e)
      have hpr : ∀ y : ↥(B ∩ V), inc y ∈ range Q.p → y ∈ range p' := by
        rintro y ⟨z, hz⟩; exact ⟨z, hinc hz⟩
      refine ⟨{ G := Q.G, act := Q.act, pd := Q.pd, p := p'
                po := fun O hO => ?_
                pe := fun z w => ⟨fun e => (Q.pe z w).mp (congrArg inc e), fun h =>
                  hinc ((Q.pe z w).mpr h)⟩
                free := Q.free
                lift := fun f hf z hz => ?_
                mono := fun η η' h h' h'' => Q.mono η η' h (congrArg inc h') h'' }, ⟨z0, hinc hz0⟩, ?_⟩
      · have : p' '' O = inc ⁻¹' (Q.p '' O) := by
          ext y
          constructor
          · rintro ⟨z, hz, rfl⟩; exact ⟨z, hz, rfl⟩
          · rintro ⟨z, hz, h⟩; exact ⟨z, hz, hinc h⟩
        rw [this]; exact (Q.po O hO).preimage inc.continuous
      · obtain ⟨G, hG0, hG⟩ := Q.lift (inc.comp f) (by
          rintro _ ⟨w, rfl⟩
          obtain ⟨z, hz⟩ := hf (mem_range_self w)
          exact ⟨z, congrArg inc hz⟩) z (congrArg inc hz)
        exact ⟨G, hG0, fun w => hinc (hG w)⟩
      · rintro γ ⟨z, hz⟩ _ ⟨t, rfl⟩
        refine hpr _ (hci I (inc.comp γ) (range Q.p) ⟨hcl, ?_⟩ 0 ⟨z, congrArg inc hz⟩ t)
        rw [← image_univ]; exact Q.po _ isOpen_univ
    refine ⟨↥(B ∩ V), inferInstance, inferInstance, inferInstance, k, b, b.TE_of_inj ?_, ?_, hb3, hSV,
      H0, inferInstance, _, hτ0.comp inc, ?_, ?_, ?_, fun γ h => ⟨⟨fun t => ⟨(γ t).1, (γ t).2, h t⟩, by fun_prop⟩,
        fun t => Subtype.ext ((hb1 _).trans (he0 _)), fun h01 => Subtype.ext
          (show (γ 0).1 = (γ 1).1 from congrArg (fun w : ↥B => w.1) h01)⟩⟩
    · exact hbi
    · intro v hv
      refine ⟨⟨v.1, hv, v.2⟩, Subtype.ext ?_⟩
      rw [hb1]; exact (he0 ⟨v.1, hv, v.2⟩).symm
    · intro x x' _
      obtain ⟨Q, hQ1, hQ2⟩ := hch x
      exact ⟨Q, hQ1, fun γ h _ => hQ2 γ h⟩
    · intro x
      obtain ⟨Q, -, -⟩ := hch x
      exact Q.ne x
    · intro F' H' _ _ f hf R hR tB htB hft
      obtain ⟨Y, hY, hYf, hYb⟩ := b.lift_bot hbi f hf hR (htB.comp inc) (fun γ => by
        refine (hft (inc.comp γ) fun t => (γ t).2.2).trans (congrArg R ?_)
        ext t; exact ((hb1 _).trans (he0 (γ t))).symm)
      refine ⟨Y, hY, hYf, fun γ h => ?_⟩
      refine Eq.trans (congrArg Y ?_) (hYb ⟨fun t => ⟨(γ t).1, (γ t).2, h t⟩, by fun_prop⟩)
      refine ContinuousMap.ext fun t => Subtype.ext ?_
      exact ((hb1 _).trans (he0 ⟨(γ t).1, (γ t).2, h t⟩)).symm
structure Rt (V S : Set M) (r : C(I × ↥V, ↥V)) : Prop where
  r0 : ∀ v, r (0, v) = v
  rS : ∀ u (v : ↥V), v.1 ∈ S → r (u, v) = v
  nb : ∀ u : I, 0 < u → ∃ O, IsOpen O ∧ S ⊆ O ∧ ∀ v : ↥V, v.1 ∈ O → (r (u, v)).1 ∈ S
theorem prep (hBc : IsClosed B) (hCB : CompressionBody B V S) (hSc : IsCompact S) (hτ0 : IsTr univ τ0)
    (hPB : ∀ x : ↥B, ∃ P : PCh ↥B τ0, x ∈ range P.p ∧ IsClosed (range P.p)) :
    ∃ (Sg : Type) (_ : TopologicalSpace Sg) (_ : CompactSpace Sg) (_ : T2Space Sg) (k : ℕ)
      (b : Body Sg ↥V k) (hSV : S ⊆ V) (g : Gl Sg ↥S k) (H : KH g ↥V (Subtype.val ⁻¹' B)) (K1 : Type)
      (_ : Group K1) (τ : C(I, Sg) → K1), IsTr univ τ ∧ Plan Sg τ ∧ (∀ s, H.K (s, 0) = ⟨s.1, hSV s.2⟩) ∧
      (∀ A : Set ↥S, IsOpen A → IsOpen {v | ∃ s ∈ A, ∃ d, 0 ≤ d ∧ d < 1 ∧ v = H.K (s, d)}) ∧
      (∀ i t, (g.belt i t).1 = (b.h i (hf, cD t)).1) ∧
      (∀ v : ↥V, v.1 ∈ S ↔ (∃ x ∈ b.Fl, v = b.e (x, 1)) ∨ ∃ i t, ∃ z : Dk, ‖z.1‖ = 1 ∧ v = b.h i (t, z)) ∧
      (∀ v : ↥V, v.1 ∈ B → ∃ y, v = b.e (y, 0)) ∧ b.TE ∧
      b.Cmp g ⟨fun s : ↥S => ⟨s.1, hSV s.2⟩, by fun_prop⟩ ∧ (∃ r, Rt V S r) ∧ TLf B V ∧
      ∀ (H : Type) [Group H] (Y : C(I, ↥V) → H), IsTr univ Y → (∀ (L : C(I, ↥S)), L 0 = L 1 →
        Y ⟨fun t => ⟨(L t).1, hSV (L t).2⟩, by fun_prop⟩ = 1) → ∀ (γ : C(I, ↥B)) (h : ∀ t, (γ t).1 ∈ V),
        γ 0 = γ 1 → Y (inV γ h) = 1 := by
  classical
  obtain ⟨Sg, i1, i2, i3, k, b, hTE, hbB, hbS, hSV, K1, i4, τ, hτ, hPl, hne, hTL, hBL⟩ := exists_body hBc hCB hτ0 hPB
  have : CompactSpace ↥S := isCompact_iff_compactSpace.mp hSc
  let K0 : C(↥S, ↥V) := ⟨fun s => ⟨s.1, hSV s.2⟩, by fun_prop⟩
  have hK0 : Function.Injective K0 := fun s t e => Subtype.ext
    (show s.1 = t.1 from congrArg (fun w : ↥V => w.1) e)
  have hop : ∀ j (O : Set Dk), IsOpen O → (∀ w ∈ O, ‖w.1‖ < 1) → IsOpen (b.a j '' O) := by
    intro j O hO hO1
    have h1 := surf_open hPl hne ((b.a j).comp rD) (fun x hx y hy e => by
      have h2 := (b.a_inj' (show b.a j (rD x) = b.a j (rD y) from e)).2
      have h3 := congrArg Subtype.val h2
      rwa [show (rD x).1 = x from congrArg Subtype.val (rD_eq ⟨x, hx⟩),
        show (rD y).1 = y from congrArg Subtype.val (rD_eq ⟨y, hy⟩)] at h3)
      (O := {z | ‖z‖ < 1} ∩ rD ⁻¹' O) ((isOpen_lt continuous_norm continuous_const).inter
        (hO.preimage rD.continuous)) (fun z hz => mem_closedBall_zero_iff.mpr (le_of_lt hz.1))
    have h2 : ((b.a j).comp rD) '' ({z | ‖z‖ < 1} ∩ rD ⁻¹' O) = b.a j '' O := by
      ext x
      constructor
      · rintro ⟨z, ⟨-, hz⟩, rfl⟩; exact ⟨rD z, hz, rfl⟩
      · rintro ⟨w, hw, rfl⟩
        exact ⟨w.1, ⟨hO1 w hw, by rw [mem_preimage, rD_eq]; exact hw⟩, congrArg (b.a j) (rD_eq w)⟩
    rwa [h2] at h1
  obtain ⟨g, ⟨H, hH, hHo⟩, hbel, hga, hcmp⟩ := b.initial (B := Subtype.val ⁻¹' B) hop (fun v hv => hbB v hv) K0 hK0
    (fun v => by
      rw [← hbS v]
      constructor
      · rintro ⟨s, rfl⟩; exact s.2
      · intro hv; exact ⟨⟨v.1, hv⟩, Subtype.ext rfl⟩)
  refine ⟨Sg, i1, i2, i3, k, b, hSV, g, H, K1, i4, τ, hτ, hPl, hH, hHo, fun i t => congrArg Subtype.val (hbel i t),
    hbS, hbB, hTE, ⟨hga, hcmp⟩, ?_, hTL, fun H _ Y hY hYS γ h h01 => ?_⟩
  rotate_left
  · obtain ⟨δ, hδ, hδ01⟩ := hBL γ h
    have h1 := b.top_triv hop (t := fun γ => Y (b.top.comp γ)) (hY.comp b.top) (fun γ' hγ' h' => by
      have hS' : ∀ t, (b.e (γ' t, 1)).1 ∈ S := fun t => (hbS _).mpr (Or.inl ⟨γ' t, hγ' (mem_range_self t), rfl⟩)
      exact hYS ⟨fun t => ⟨(b.e (γ' t, 1)).1, hS' t⟩, by fun_prop⟩ (Subtype.ext
        (congrArg (fun x => (b.e (x, 1)).1) h'))) δ (hδ01 h01)
    let G : C(I × I, ↥V) := ⟨fun p => b.e (δ p.2, p.1), by fun_prop⟩
    have h2 := hY.free G (fun u => congrArg (fun x => b.e (x, u)) (hδ01 h01))
    have e0 : side₁ G 0 = inV γ h := ContinuousMap.ext hδ
    rw [← e0]; exact h2.mpr h1
  obtain ⟨r, r0, r1, r2⟩ := b.retr hop (S := Subtype.val ⁻¹' S) hbS
  refine ⟨r, r0, r1, fun u hu => ?_⟩
  obtain ⟨O, hO, h1, h2⟩ := r2 u hu
  obtain ⟨O', hO', e⟩ := isOpen_induced_iff.mp hO
  exact ⟨O', hO', fun x hx => (e.symm.subset (h1 (show (⟨x, hSV hx⟩ : ↥V) ∈ Subtype.val ⁻¹' S from hx)) :),
    fun v hv => h2 v (e.subset hv)⟩
omit [CompactSpace M] [T2Space M] in
theorem null_sub {V : Set M} {L : C(I, ↥V)} (hn : NullIn V (⟨fun t => (L t).1, by fun_prop⟩ : C(I, M))) :
    NullIn univ L := by
  obtain ⟨G, hG, g1, g2, g3, g4⟩ := hn
  exact ⟨⟨fun p => ⟨G p, hG (mem_range_self p)⟩, by fun_prop⟩, subset_univ _, fun t => Subtype.ext (g1 t),
    fun t => Subtype.ext (g2 t), fun t => Subtype.ext (g3 t), fun t => Subtype.ext (g4 t)⟩
omit [T2Space M] [CompactSpace M] in
theorem null_val {L : C(I, ↥S)} (h : NullIn univ L) : NullIn S (⟨fun t => (L t).1, by fun_prop⟩ : C(I, M)) := by
  obtain ⟨G, -, g1, g2, g3, g4⟩ := h
  refine ⟨⟨fun p => (G p).1, by fun_prop⟩, ?_, fun t => congrArg Subtype.val (g1 t),
    fun t => congrArg Subtype.val (g2 t), fun t => congrArg Subtype.val (g3 t),
    fun t => congrArg Subtype.val (g4 t)⟩
  rintro _ ⟨p, rfl⟩; exact (G p).2
omit [T2Space M] [CompactSpace M] in
theorem disc_triv {HS : Type} [Group HS] {τS : C(I, ↥S) → HS} (hτS : IsTr univ τS) {f : Ball 2 → M}
    (hf1 : Continuous f) (hf2 : range f ⊆ S) (c : C(I, ↥S)) (hc : ∀ s, (c s).1 = f (bD (cD s))) :
    τS c = 1 := by
  let f1 : C(Dk, ↥S) := ⟨fun z => ⟨f (bD z), hf2 (mem_range_self _)⟩,
    Continuous.subtype_mk (hf1.comp bD.continuous) _⟩
  obtain ⟨θ, hθ⟩ := conv_pot rD ⟨Subtype.val, continuous_subtype_val⟩ rD_eq hτS f1
  have h1 : c = f1.comp cD := by ext s; exact hc s
  rw [h1, hθ, show cD 0 = cD 1 from Subtype.ext jc_circ.1]; group
theorem LT (hBc : IsClosed B) (hCB : CompressionBody B V S) (hSc : IsCompact S)
    (hVS : IsOpen (V \ S)) (hτ0 : IsTr univ τ0)
    (hPB : ∀ x : ↥B, ∃ P : PCh ↥B τ0, x ∈ range P.p ∧ IsClosed (range P.p))
    {U : Set M} (hU : IsOpen U)
    (hd : ∀ e : Handle → M, IsEmbedding e → range e ⊆ V → Disjoint (range e) B →
      (∀ p, e p ∈ S ↔ ‖p.2.val‖ = 1) →
      (∀ p, ¬ EndDisk p → ‖p.2.val‖ < 1 → e p ∈ interior V) → ∀ t : I, 0 < t → t < 1 →
      (∀ z : Ball 2, ‖z.val‖ = 1 → e (t, z) ∈ U) →
      ∃ f : Ball 2 → M, Continuous f ∧ range f ⊆ S ∧ ∀ z, ‖z.val‖ = 1 → f z = e (t, z))
    (γ : C(I, M)) (h01 : γ 0 = γ 1) (hγ : range γ ⊆ S ∩ U) (hn : NullIn V γ) : NullIn S γ := by
  classical
  have : CompactSpace ↥S := isCompact_iff_compactSpace.mp hSc
  obtain ⟨Sg, _, _, _, k, b, hSV, g, H, K1, _, τ, hτ, hPl, hH, -, -, -, -, hTE, hcmp, -⟩ := prep hBc hCB hSc hτ0 hPB
  obtain ⟨HS, _, τS, hτS, hcan⟩ := exists_canonical' ↥S
  have hγS : ∀ t, γ t ∈ S := fun t => (hγ (mem_range_self t)).1
  let L : C(I, ↥S) := ⟨fun t => ⟨γ t, hγS t⟩, by fun_prop⟩
  have hL01 : L 0 = L 1 := Subtype.ext h01
  have key : τS L = 1 := by
    refine LTcore H (K0 := fun s => ⟨s.1, hSV s.2⟩) hH hτ hPl hτS hcan (U := Subtype.val ⁻¹' U) (hU.preimage
      continuous_subtype_val) ?_ L (by rintro _ ⟨t, rfl⟩; exact (hγ (mem_range_self t)).2) hL01
      (fun K T hT hb => by
        obtain ⟨Y, G, hY, h⟩ := Body.extS hcmp hTE hT hb
        rw [h L, hY.of_null (null_sub (L := (⟨fun s : ↥S => ⟨s.1, hSV s.2⟩, by fun_prop⟩ : C(↥S, ↥V)).comp L) hn),
          hL01]; group)
    intro e he1 he2 he3 t c ht hc hcU
    let e' : Handle → M := fun p => (e (p.1, bD.symm p.2)).1
    have he'c : Continuous e' := continuous_subtype_val.comp (e.continuous.comp
      (continuous_fst.prodMk (bD.symm.continuous.comp continuous_snd)))
    have he'i : Function.Injective e' := fun p q h => by
      have h1 := he1 (Subtype.ext h)
      exact Prod.ext (Prod.mk.inj h1).1 (bD.symm.injective (Prod.mk.inj h1).2)
    have hbn : ∀ z : Ball 2, ‖(bD.symm z).1‖ = ‖z.1‖ := fun z => by
      rw [← bD_norm, bD.apply_symm_apply]
    have hSe : ∀ p, e' p ∈ S ↔ ‖p.2.val‖ = 1 := fun p => by
      rw [← hbn, ← he2 (p.1, bD.symm p.2)]
      constructor
      · intro h; exact ⟨⟨_, h⟩, Subtype.ext rfl⟩
      · rintro ⟨s, hs⟩; change (e _).1 ∈ S; rw [hs]; exact s.2
    have : CompactSpace (Ball 2) := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    obtain ⟨f, hf1, hf2, hf3⟩ := hd e' (he'c.isClosedEmbedding he'i).isEmbedding (by
        rintro _ ⟨p, rfl⟩; exact (e _).2) (Set.disjoint_left.mpr (by rintro _ ⟨p, rfl⟩ h; exact he3 _ h))
      hSe (fun p _ hp => interior_maximal sdiff_subset hVS ⟨(e _).2, fun h => hp.ne ((hSe p).mp h)⟩) t
      (by change (0 : ℝ) < t; rw [ht]; norm_num) (by change (t : ℝ) < 1; rw [ht]; norm_num) (fun z hz => by
        obtain ⟨s, hs⟩ := exists_circ (z := (bD.symm z).1) (by rw [hbn]; exact hz)
        have h1 := hc s
        have h2 : (⟨circ s, mem_closedBall_zero_iff.mpr (norm_circ s).le⟩ : Dk) = bD.symm z := Subtype.ext hs
        rw [h2] at h1
        change (e (t, bD.symm z)).1 ∈ U
        rw [← h1]; exact hcU (mem_range_self s))
    refine disc_triv hτS hf1 hf2 c fun s => ?_
    rw [hf3 _ (by rw [bD_norm]; exact norm_circ s)]
    change _ = (e (t, bD.symm (bD (cD s)))).1
    rw [bD.symm_apply_apply]; exact congrArg (fun w : ↥V => w.1) (hc s)
  exact null_val (hcan L hL01 key)
end g17
section g18
variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] {B V W S : Set M}
  {H0 : Type} [Group H0] {τ0 : C(I, ↥B) → H0}
theorem Body.h_open {Sg V : Type} [TopologicalSpace Sg] [CompactSpace Sg] [TopologicalSpace V] [T2Space V]
    {k : ℕ} (b : Body Sg V k) (i : Fin k) {T : Set (I × Dk)} (hT : IsOpen T)
    (h : ∀ p ∈ T, p.1 ≠ 0 ∧ p.1 ≠ 1) : IsOpen (b.h i '' T) := by
  have e : b.h i '' T = (range b.e ∪ (⋃ j ∈ {j | j ≠ i}, range (b.h j)) ∪ b.h i '' Tᶜ)ᶜ := by
    ext v
    constructor
    · rintro ⟨⟨t, z⟩, hp, rfl⟩ ((⟨p, e⟩ | hv) | ⟨p, hp', e⟩)
      · exact absurd (b.h_e _ _ _ _ e.symm) (not_or.mpr (h _ hp))
      · simp only [mem_ofPred_eq, mem_iUnion, exists_prop] at hv
        obtain ⟨j, hj, p, e⟩ := hv
        exact b.h_disj _ _ hj _ _ e
      · exact hp' (b.h_inj i e ▸ hp)
    · intro hv
      rw [mem_compl_iff, mem_union, mem_union, not_or, not_or] at hv
      rcases b.cover v with ⟨p, e⟩ | ⟨j, p, e⟩
      · exact absurd ⟨p, e⟩ hv.1.1
      · by_cases hj : j = i
        · subst hj
          exact ⟨p, by_contra fun h => hv.2 ⟨p, h, e⟩, e⟩
        · refine absurd ?_ hv.1.2
          simp only [mem_ofPred_eq, mem_iUnion, exists_prop]
          exact ⟨j, hj, p, e⟩
  rw [e]
  refine ((((isCompact_range b.e.continuous).isClosed).union ?_).union
    ((hT.isClosed_compl.isCompact).image (b.h i).continuous).isClosed).isOpen_compl
  exact (toFinite _).isClosed_biUnion fun j _ => (isCompact_range (b.h j).continuous).isClosed
def oD : Dk := ⟨0, by simp⟩
structure ED (B V S F0 : Set M) (h : C(I × Dk, M)) : Prop where
  inj : Function.Injective h
  hV : ∀ p, h p ∈ V
  hS : ∀ p, h p ∈ S ↔ ‖p.2.1‖ = 1
  hB : ∀ p, h p ∉ B
  op : ∃ O, IsOpen O ∧ {x | ∃ t z, (0 < t ∧ t < 1) ∧ x = h (t, z)} = V ∩ O
  off : h (hf, oD) ∉ F0
  ess : ∀ f : Ball 2 → M, Continuous f → range f ⊆ S → ¬ ∀ s, f (bD (cD s)) = h (hf, cD s)
structure Co (V S B : Set M) (K : C(↥S × ℝ, M)) : Prop where
  hV : ∀ s d, 0 ≤ d → d ≤ 1 → K (s, d) ∈ V
  hB : ∀ s d, 0 ≤ d → d ≤ 1 → K (s, d) ∉ B
  h0 : ∀ s, K (s, 0) = s.1
  inj : ∀ s s' d d', 0 ≤ d → d ≤ 1 → 0 ≤ d' → d' ≤ 1 → K (s, d) = K (s', d') → s = s' ∧ d = d'
  op : ∀ A : Set ↥S, IsOpen A → ∃ O, IsOpen O ∧ {v | ∃ s ∈ A, ∃ d, 0 ≤ d ∧ d < 1 ∧ v = K (s, d)} = V ∩ O
def ExtP (V S : Set M) : Prop := ∀ (H : Type) [Group H] (T : C(I, ↥S) → H), IsTr univ T →
  ∃ (Y : C(I, ↥V) → H) (G : ↥S → H) (j : C(↥S, ↥V)), (∀ s, (j s).1 = s.1) ∧ IsTr univ Y ∧
    ∀ δ : C(I, ↥S), T δ = G (δ 0) * Y (j.comp δ) * (G (δ 1))⁻¹
theorem bodyA (hBc : IsClosed B) (hCB : CompressionBody B V S) (hSc : IsCompact S) (hτ0 : IsTr univ τ0)
    (hPB : ∀ x : ↥B, ∃ P : PCh ↥B τ0, x ∈ range P.p ∧ IsClosed (range P.p)) {F0 : Set M}
    (hF0 : ∀ O : Set M, IsOpen O → O.Nonempty → ∃ x ∈ O, x ∉ F0) (hVS : IsOpen (V \ S)) :
    (∃ K, Co V S B K) ∧ (ExtP V S ∨ ∃ h, ED B V S F0 h) := by
  classical
  have : CompactSpace ↥S := isCompact_iff_compactSpace.mp hSc
  obtain ⟨Sg, _, _, _, k, b, hSV, g, H, K1, _, τ, -, -, hH, hHo, hbel, hbS, hbB, hTE, hcmp, -⟩ :=
    prep hBc hCB hSc hτ0 hPB
  have hsub : ∀ (Q : Set ↥V), IsOpen Q → ∃ O : Set M, IsOpen O ∧ Subtype.val '' Q = V ∩ O := by
    intro Q hQ
    obtain ⟨O, hO, e⟩ := isOpen_induced_iff.mp hQ
    refine ⟨O, hO, ?_⟩
    rw [← e, Subtype.image_preimage_coe]
  refine ⟨⟨⟨fun p => (H.K p).1, by fun_prop⟩, fun s d _ _ => (H.K (s, d)).2, fun s d h0 h1 =>
    H.K_B s d h0 h1, fun s => congrArg Subtype.val
    (hH s), fun s s' d d' a1 a2 a3 a4 e => H.K_inj s s' d d' a1 a2 a3 a4 (Subtype.ext e), fun A hA => ?_⟩, ?_⟩
  · obtain ⟨O, hO, e⟩ := hsub _ (hHo A hA)
    refine ⟨O, hO, ?_⟩
    rw [← e]
    ext v
    constructor
    · rintro ⟨s, hs, d, h1, h2, rfl⟩; exact ⟨H.K (s, d), ⟨s, hs, d, h1, h2, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨s, hs, d, h1, h2, rfl⟩, rfl⟩; exact ⟨s, hs, d, h1, h2, rfl⟩
  obtain ⟨HS, _, τS, hτS, hcan⟩ := exists_canonical' ↥S
  by_cases hb : ∀ i, τS (g.belt i) = 1
  · left
    intro H _ T hT
    obtain ⟨Y, G, hY, h⟩ := Body.extS hcmp hTE hT fun i => hT.of_null (hcan _ (congrArg g.q (Subtype.ext
      (congrArg (g.a (i, false)) jc_circ.1))) (hb i))
    exact ⟨Y, G, _, fun _ => rfl, hY, h⟩
  right
  push Not at hb
  obtain ⟨i, hi⟩ := hb
  have hSi : ∀ t z, t ≠ 0 → t ≠ 1 → ((b.h i (t, z)).1 ∈ S ↔ ‖z.1‖ = 1) := by
    intro t z h0 h1
    rw [hbS]
    constructor
    · rintro (⟨x, -, e⟩ | ⟨i', t', z', hz', e⟩)
      · exact absurd (b.h_e _ _ _ _ e) (not_or.mpr ⟨h0, h1⟩)
      · have hii : i = i' := by by_contra h; exact b.h_disj _ _ h _ _ e
        subst hii
        rw [(Prod.mk.inj (b.h_inj i e)).2]; exact hz'
    · exact fun hz => Or.inr ⟨i, t, z, hz, rfl⟩
  obtain ⟨t0, z0, ht0, ht1, hz0, hoff⟩ : ∃ (t0 : I) (z0 : Dk), 0 < t0 ∧ t0 < 1 ∧ ‖z0.1‖ < 1 ∧
      (b.h i (t0, z0)).1 ∉ F0 := by
    let T0 : Set (I × Dk) := {p | (0 < p.1 ∧ p.1 < 1) ∧ ‖p.2.1‖ < 1}
    have hT0 : IsOpen T0 := ((isOpen_lt continuous_const continuous_fst).inter
      (isOpen_lt continuous_fst continuous_const)).inter (isOpen_lt (f := fun p : I × Dk => ‖p.2.1‖)
        (by fun_prop) continuous_const)
    obtain ⟨O, hO, e⟩ := hsub _ (b.h_open i hT0 fun p hp => ⟨hp.1.1.ne', hp.1.2.ne⟩)
    have hO2 : IsOpen (Subtype.val '' (b.h i '' T0)) := by
      have : Subtype.val '' (b.h i '' T0) = (V \ S) ∩ O := by
        ext v
        constructor
        · intro hv
          refine ⟨⟨(e.subset hv).1, ?_⟩, (e.subset hv).2⟩
          obtain ⟨_, ⟨⟨t, z⟩, hp, rfl⟩, rfl⟩ := hv
          exact fun h => hp.2.ne ((hSi t z hp.1.1.ne' hp.1.2.ne).mp h)
        · exact fun hv => e.symm.subset ⟨hv.1.1, hv.2⟩
      rw [this]; exact hVS.inter hO
    obtain ⟨_, ⟨_, ⟨⟨t, z⟩, hp, rfl⟩, rfl⟩, hx⟩ := hF0 _ hO2 ⟨_, _, ⟨(hf, oD), ⟨⟨by
      change (0 : ℝ) < 1 / 2; norm_num, by change (1 / 2 : ℝ) < 1; norm_num⟩, by simp [oD]⟩, rfl⟩, rfl⟩
    exact ⟨t, z, hp.1.1, hp.1.2, hp.2, hx⟩
  have h0 : (0 : ℝ) < t0 := ht0
  have h1 : (t0 : ℝ) < 1 := ht1
  obtain ⟨hv, hv0, hv1⟩ := exists_bump hz0
  have hvn : ∀ z, 1 ≤ ‖hv z‖ → hv z = z := fun z h => hv.injective (hv1 _ h)
  have hvle : ∀ z, ‖z‖ ≤ 1 → ‖hv z‖ ≤ 1 := fun z h => by
    by_contra h'; rw [hvn z (by linarith)] at h'; exact h' h
  have hvle' : ∀ z, ‖hv z‖ ≤ 1 → ‖z‖ ≤ 1 := fun z h => by
    by_contra h'; rw [hv1 z (by linarith)] at h; exact h' h
  let hD : Dk → Dk := fun z => ⟨hv z.1, mem_closedBall_zero_iff.mpr (hvle _ (Dk.norm_le z))⟩
  have hD1 : ∀ z, ‖(hD z).1‖ = 1 ↔ ‖z.1‖ = 1 := fun z =>
    ⟨fun h => by rw [show (hD z).1 = z.1 from hvn _ (le_of_eq h.symm)] at h; exact h,
      fun h => by change ‖hv z.1‖ = 1; rw [hv1 _ h.ge]; exact h⟩
  obtain ⟨η, hη0, hη1, hη2⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ t0 ∧ η ≤ 1 - t0 :=
    ⟨min t0 (1 - t0), lt_min h0 (by linarith), min_le_left _ _, min_le_right _ _⟩
  let ψ : I → I := fun t => ⟨t0 + (t - 1 / 2) * η, by
    have := t.2.1; have := t.2.2; constructor <;> nlinarith⟩
  have hψ0 : ∀ t, ψ t ≠ 0 ∧ ψ t ≠ 1 := fun t => by
    have := t.2.1; have := t.2.2
    constructor <;> intro h <;> have h := congrArg Subtype.val h
    · change t0 + ((t : ℝ) - 1 / 2) * η = 0 at h; nlinarith
    · change t0 + ((t : ℝ) - 1 / 2) * η = 1 at h; nlinarith
  have hψh : ψ hf = t0 := Subtype.ext (by change t0 + ((1 / 2 : ℝ) - 1 / 2) * η = t0; ring)
  let h : C(I × Dk, M) := ⟨fun p => (b.h i (ψ p.1, hD p.2)).1, by fun_prop⟩
  refine ⟨h, ?_, fun p => (b.h i _).2, fun p => ?_, fun p hp => ?_, ?_, ?_, ?_⟩
  · intro p q e
    obtain ⟨e1, e2⟩ := Prod.mk.inj (b.h_inj i (Subtype.ext e))
    have e3 : t0 + ((p.1 : ℝ) - 1 / 2) * η = t0 + ((q.1 : ℝ) - 1 / 2) * η := congrArg Subtype.val e1
    have e4 : (p.1 : ℝ) - 1 / 2 = q.1 - 1 / 2 := mul_right_cancel₀ hη0.ne' (by linarith)
    exact Prod.ext (Subtype.ext (by linarith)) (Subtype.ext (hv.injective (congrArg Subtype.val e2)))
  · exact (hSi _ _ (hψ0 _).1 (hψ0 _).2).trans (hD1 p.2)
  · obtain ⟨y, hy⟩ := hbB _ hp
    rcases b.h_e' hy with ⟨-, h⟩ | ⟨-, h⟩ <;> exact zero_ne_one (Prod.mk.inj h).2
  · let T1 : Set (I × Dk) := {p | (t0 : ℝ) - η / 2 < p.1 ∧ (p.1 : ℝ) < t0 + η / 2}
    have hT1 : IsOpen T1 := (isOpen_lt (f := fun _ => (t0 : ℝ) - η / 2) (g := fun p : I × Dk => (p.1 : ℝ))
      continuous_const (by fun_prop)).inter (isOpen_lt (f := fun p : I × Dk => (p.1 : ℝ))
      (g := fun _ => (t0 : ℝ) + η / 2) (by fun_prop) continuous_const)
    obtain ⟨O, hO, e⟩ := hsub _ (b.h_open i hT1 fun p hp => by
      constructor <;> intro h <;> have h := congrArg Subtype.val h
      · have := hp.1; rw [h] at this; simp at this; linarith
      · have := hp.2; rw [h] at this; simp at this; linarith)
    refine ⟨O, hO, ?_⟩
    rw [← e]
    ext x
    constructor
    · rintro ⟨t, z, ⟨a1, a2⟩, rfl⟩
      have a1' : (0 : ℝ) < t := a1
      have a2' : (t : ℝ) < 1 := a2
      exact ⟨_, ⟨(ψ t, hD z), ⟨by change _ < t0 + ((t : ℝ) - 1 / 2) * η; nlinarith,
        by change t0 + ((t : ℝ) - 1 / 2) * η < _; nlinarith⟩, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨⟨t, z⟩, ⟨a1, a2⟩, rfl⟩, rfl⟩
      have a1' : (t0 : ℝ) - η / 2 < t := a1
      have a2' : (t : ℝ) < t0 + η / 2 := a2
      have b1 : -(1 / 2) < ((t : ℝ) - t0) / η := by rw [lt_div_iff₀ hη0]; linarith
      have b2 : ((t : ℝ) - t0) / η < 1 / 2 := by rw [div_lt_iff₀ hη0]; linarith
      refine ⟨⟨((t : ℝ) - t0) / η + 1 / 2, by linarith, by linarith⟩, ⟨hv.symm z.1,
        mem_closedBall_zero_iff.mpr (hvle' _ (by rw [hv.apply_symm_apply]; exact Dk.norm_le z))⟩, ⟨?_, ?_⟩, ?_⟩
      · change (0 : ℝ) < ((t : ℝ) - t0) / η + 1 / 2; linarith
      · change ((t : ℝ) - t0) / η + 1 / 2 < (1 : ℝ); linarith
      · refine congrArg (fun p => (b.h i p).1) (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))
        · change (t : ℝ) = t0 + (((t : ℝ) - t0) / η + 1 / 2 - 1 / 2) * η
          rw [add_sub_cancel_right, div_mul_cancel₀ _ hη0.ne']; ring
        · exact (hv.apply_symm_apply _).symm
  · change (b.h i (ψ hf, hD oD)).1 ∉ F0
    rw [hψh, show hD oD = z0 from Subtype.ext hv0]; exact hoff
  · intro f hf1 hf2 hfe
    refine hi ?_
    have hmid : ∀ u : I, (1 - (u : ℝ)) * t0 + u / 2 ∈ I ∧ 0 < (1 - (u : ℝ)) * t0 + u / 2 ∧
        (1 - (u : ℝ)) * t0 + u / 2 < 1 := fun u => by
      have := u.2.1; have := u.2.2
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith
    let G : C(I × I, ↥S) := ⟨fun p => ⟨(b.h i (⟨_, (hmid p.1).1⟩, cD p.2)).1, (hSi _ _
      (fun h => (hmid p.1).2.1.ne' (congrArg Subtype.val h)) fun h => (hmid p.1).2.2.ne
      (congrArg Subtype.val h)).mpr (norm_circ _)⟩, by fun_prop⟩
    have a := hτS.free G (fun u => Subtype.ext (congrArg (fun w => (b.h i (_, w)).1)
      (Subtype.ext jc_circ.1 : cD 0 = cD 1)))
    have e1 : side₁ G 1 = g.belt i := by
      ext t
      rw [hbel]
      refine congrArg (fun w => (b.h i (w, cD t)).1) (Subtype.ext ?_)
      change (1 - ((1 : I) : ℝ)) * t0 + ((1 : I) : ℝ) / 2 = 1 / 2; simp
    rw [← e1]
    refine a.mp (disc_triv hτS hf1 hf2 _ fun s => ?_)
    rw [hfe s]
    change _ = (b.h i (ψ hf, hD (cD s))).1
    rw [hψh, show hD (cD s) = cD s from Subtype.ext (hv1 _ (norm_circ s).ge)]
    refine congrArg (fun w => (b.h i (w, cD s)).1) (Subtype.ext ?_)
    change (1 - ((0 : I) : ℝ)) * t0 + ((0 : I) : ℝ) / 2 = t0; simp
end g18
section g19
def rc (κ : ℝ) (z : ℂ) : ℝ := 1 + κ - 2 * κ / max 1 ‖z‖
def rR (κ : ℝ) (z : ℂ) : ℂ := ((rc κ z : ℝ) : ℂ) * z
theorem rR_cont : Continuous fun p : ℝ × ℂ => rR p.1 p.2 := by
  unfold rR rc
  have : Continuous fun p : ℝ × ℂ => 2 * p.1 / max 1 ‖p.2‖ := Continuous.div (by fun_prop) (by fun_prop)
    fun p => (lt_of_lt_of_le one_pos (le_max_left _ _)).ne'
  fun_prop
theorem rc_in {κ : ℝ} {z : ℂ} (h : ‖z‖ ≤ 1) : rc κ z = 1 - κ := by
  unfold rc; rw [max_eq_left h]; ring
theorem rc_out {κ : ℝ} {z : ℂ} (h : 1 ≤ ‖z‖) : rc κ z * ‖z‖ = (1 + κ) * ‖z‖ - 2 * κ := by
  unfold rc; rw [max_eq_right h]
  have : ‖z‖ ≠ 0 := by linarith
  field_simp
theorem rc_pos {κ : ℝ} (h0 : 0 ≤ κ) (h1 : κ < 1) (z : ℂ) : 0 < rc κ z := by
  have h : (1 : ℝ) ≤ max 1 ‖z‖ := le_max_left _ _
  have : 2 * κ / max 1 ‖z‖ ≤ 2 * κ := div_le_self (by linarith) h
  unfold rc; linarith
theorem rR_norm {κ : ℝ} (h0 : 0 ≤ κ) (h1 : κ < 1) (z : ℂ) : ‖rR κ z‖ = rc κ z * ‖z‖ := by
  rw [rR, norm_mul, Complex.norm_real, Real.norm_of_nonneg (rc_pos h0 h1 z).le]
theorem rR_lt {κ : ℝ} (h0 : 0 ≤ κ) (h1 : κ < 1) {z : ℂ} : (‖z‖ < 2 → ‖rR κ z‖ < 2) ∧
    (‖z‖ ≤ 2 → ‖rR κ z‖ ≤ 2) := by
  rw [rR_norm h0 h1]
  rcases le_total ‖z‖ 1 with h | h
  · rw [rc_in h]; constructor <;> intro <;> nlinarith [norm_nonneg z]
  · rw [rc_out h]; constructor <;> intro <;> nlinarith
theorem rR_two {κ : ℝ} {z : ℂ} (h : ‖z‖ = 2 ∨ κ = 0) : rR κ z = z := by
  have : rc κ z = 1 := by
    unfold rc
    rcases h with h | h
    · rw [h, max_eq_right (by norm_num)]; ring
    · rw [h]; simp
  rw [rR, this]; simp
theorem rR_inj {κ : ℝ} (h0 : 0 ≤ κ) (h1 : κ < 1) : Function.Injective (rR κ) := by
  intro z w e
  have e1 := congrArg norm e
  rw [rR_norm h0 h1, rR_norm h0 h1] at e1
  have hn : ‖z‖ = ‖w‖ := by
    rcases le_total ‖z‖ 1 with h | h <;> rcases le_total ‖w‖ 1 with h' | h'
    · rw [rc_in h, rc_in h'] at e1; exact mul_left_cancel₀ (by linarith) e1
    · rw [rc_in h, rc_out h'] at e1; nlinarith
    · rw [rc_out h, rc_in h'] at e1; nlinarith
    · rw [rc_out h, rc_out h'] at e1
      exact mul_left_cancel₀ (by linarith : (1 + κ) ≠ 0) (by linarith)
  have hc : rc κ z = rc κ w := by unfold rc; rw [hn]
  unfold rR at e
  rw [hc] at e
  exact mul_left_cancel₀ (by exact_mod_cast (rc_pos h0 h1 w).ne') e
theorem rR_surj {κ : ℝ} (h0 : 0 ≤ κ) (h1 : κ < 1) {z : ℂ} (hz : ‖z‖ ≤ 2) : ∃ w, ‖w‖ ≤ 2 ∧ rR κ w = z := by
  rcases le_total ‖z‖ (1 - κ) with h | h
  · have hn : ‖(((1 - κ)⁻¹ : ℝ) : ℂ) * z‖ ≤ 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith)),
        inv_mul_le_iff₀ (by linarith)]; linarith
    refine ⟨_, hn.trans one_le_two, ?_⟩
    rw [rR, rc_in hn, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ (by linarith)]; simp
  · have hz0 : 0 < ‖z‖ := by linarith
    have hr1 : 1 ≤ (‖z‖ + 2 * κ) / (1 + κ) := by rw [le_div_iff₀ (by linarith)]; linarith
    have hr2 : (‖z‖ + 2 * κ) / (1 + κ) ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
    have hn : ‖(((‖z‖ + 2 * κ) / (1 + κ) / ‖z‖ : ℝ) : ℂ) * z‖ = (‖z‖ + 2 * κ) / (1 + κ) := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hz0.ne']
    refine ⟨_, hn.le.trans hr2, ?_⟩
    have h3 := rc_out (κ := κ) (z := (((‖z‖ + 2 * κ) / (1 + κ) / ‖z‖ : ℝ) : ℂ) * z) (by rw [hn]; exact hr1)
    rw [hn] at h3
    rw [rR, ← mul_assoc, ← Complex.ofReal_mul]
    have h4 : rc κ ((((‖z‖ + 2 * κ) / (1 + κ) / ‖z‖ : ℝ) : ℂ) * z) * ((‖z‖ + 2 * κ) / (1 + κ) / ‖z‖) = 1 := by
      rw [← mul_div_assoc, h3, mul_div_cancel₀ _ (by linarith)]
      rw [add_sub_cancel_right, div_self hz0.ne']
    rw [h4]; simp
variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] {B V W S F0 : Set M}
abbrev D2 := ↥(closedBall (0 : ℂ) 2)
omit [CompactSpace M] in
theorem isot (hVW : V ∪ W = univ) (hVWS : V ∩ W = S) (hVc : IsClosed V) (hWc : IsClosed W)
    {K : C(↥S × ℝ, M)} (hK : Co W S B K) {h : C(I × Dk, M)} (hh : ED B V S F0 h) {O' : Set M}
    (hO' : IsOpen O') (hm : h (hf, oD) ∈ O') : ∃ Φ : C(I × M, M), (∀ x, Φ (0, x) = x) ∧
      (∀ u, Function.Bijective fun x => Φ (u, x)) ∧ (∀ s, Φ (1, h (hf, cD s)) ∈ O') ∧
      ∀ u, ∀ x ∈ B, Φ (u, x) = x := by
  classical
  have hun : ∀ z : ℂ, 1 ≤ ‖z‖ → ‖((‖z‖⁻¹ : ℝ) : ℂ) * z‖ = 1 := fun z hz => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ (by linarith)]
  let un : ∀ z : ℂ, 1 ≤ ‖z‖ → Dk := fun z hz => ⟨((‖z‖⁻¹ : ℝ) : ℂ) * z, mem_closedBall_zero_iff.mpr (hun z hz).le⟩
  have hd2 : ∀ z : D2, ‖z.1‖ ≤ 2 := fun z => mem_closedBall_zero_iff.mp z.2
  let C : Bool → Set (I × D2) := fun c => bif c then {p | 1 ≤ ‖p.2.1‖} else {p | ‖p.2.1‖ ≤ 1}
  obtain ⟨ep, hep⟩ := glueFin C (by
      rintro (_ | _)
      · exact isClosed_le (by fun_prop) continuous_const
      · exact isClosed_le continuous_const (by fun_prop))
    (fun p => (le_total ‖p.2.1‖ 1).elim (fun h => ⟨false, h⟩) fun h => ⟨true, h⟩)
    (fun c => match c with
      | false => h.comp ⟨fun p : ↥(C false) => (p.1.1, ⟨p.1.2.1, mem_closedBall_zero_iff.mpr p.2⟩), by fun_prop⟩
      | true => K.comp ⟨fun p : ↥(C true) => (⟨h (p.1.1, un p.1.2.1 p.2), (hh.hS _).mpr (hun _ p.2)⟩,
          ‖p.1.2.1‖ - 1), by
          have h1 : Continuous fun p : ↥(C true) => ‖p.1.2.1‖⁻¹ := Continuous.inv₀ (by fun_prop) fun p => by
            have : 1 ≤ ‖p.1.2.1‖ := p.2
            linarith
          have h2 : Continuous fun p : ↥(C true) => un p.1.2.1 p.2 :=
            Continuous.subtype_mk ((Complex.continuous_ofReal.comp h1).mul (by fun_prop)) _
          fun_prop⟩) (by
      have key : ∀ (p : I × D2) (h1 : ‖p.2.1‖ ≤ 1) (h2 : 1 ≤ ‖p.2.1‖), h (p.1, ⟨p.2.1, mem_closedBall_zero_iff.mpr h1⟩) =
          K (⟨h (p.1, un p.2.1 h2), (hh.hS _).mpr (hun _ h2)⟩, ‖p.2.1‖ - 1) := by
        intro p h1 h2
        have h3 : ‖p.2.1‖ = 1 := le_antisymm h1 h2
        have h4 : ‖p.2.1‖ - 1 = 0 := by rw [h3, sub_self]
        rw [h4, hK.h0]
        refine congrArg h (Prod.ext rfl (Subtype.ext ?_))
        change p.2.1 = ((‖p.2.1‖⁻¹ : ℝ) : ℂ) * p.2.1
        rw [h3]; simp
      rintro (_ | _) (_ | _) p h1 h2
      · rfl
      · exact key p h1 h2
      · exact (key p h2 h1).symm
      · rfl)
  have e1 : ∀ t (z : D2) (hz : ‖z.1‖ ≤ 1), ep (t, z) = h (t, ⟨z.1, mem_closedBall_zero_iff.mpr hz⟩) :=
    fun t z hz => hep false (t, z) hz
  have e2 : ∀ t (z : D2) (hz : 1 ≤ ‖z.1‖), ep (t, z) = K (⟨h (t, un z.1 hz), (hh.hS _).mpr (hun _ hz)⟩, ‖z.1‖ - 1) :=
    fun t z hz => hep true (t, z) hz
  have hKS : ∀ s d, 0 ≤ d → d ≤ 1 → K (s, d) ∈ V → d = 0 := by
    intro s d h0 h1 hv
    have : K (s, d) ∈ S := hVWS.subset ⟨hv, hK.hV s d h0 h1⟩
    exact (hK.inj s ⟨_, this⟩ d 0 h0 h1 le_rfl zero_le_one (hK.h0 ⟨_, this⟩).symm).2
  have hinj : Function.Injective ep := by
    have k : ∀ t z t' z', ‖z.1‖ < 1 → 1 ≤ ‖z'.1‖ → ep (t, z) ≠ ep (t', z') := by
      intro t z t' z' hz hz' e
      rw [e1 t z hz.le, e2 t' z' hz'] at e
      have h1 := hKS _ _ (by linarith) (by linarith [hd2 z']) (e ▸ hh.hV _)
      rw [h1, hK.h0] at e
      have := (hh.hS (t, ⟨z.1, mem_closedBall_zero_iff.mpr hz.le⟩)).mp (by rw [e]; exact (hh.hS _).mpr (hun _ hz'))
      exact hz.ne this
    rintro ⟨t, z⟩ ⟨t', z'⟩ e
    rcases lt_or_ge ‖z.1‖ 1 with hz | hz <;> rcases lt_or_ge ‖z'.1‖ 1 with hz' | hz'
    · rw [e1 t z hz.le, e1 t' z' hz'.le] at e
      obtain ⟨a1, a2⟩ := Prod.mk.inj (hh.inj e)
      exact Prod.ext a1 (Subtype.ext (show z.1 = z'.1 from congrArg (fun w : Dk => w.1) a2))
    · exact absurd e (k _ _ _ _ hz hz')
    · exact absurd e.symm (k _ _ _ _ hz' hz)
    · rw [e2 t z hz, e2 t' z' hz'] at e
      obtain ⟨a1, a2⟩ := hK.inj _ _ _ _ (by linarith) (by linarith [hd2 z]) (by linarith)
        (by linarith [hd2 z']) e
      obtain ⟨a3, a4⟩ := Prod.mk.inj (hh.inj (congrArg Subtype.val a1))
      have a5 : ((‖z.1‖⁻¹ : ℝ) : ℂ) * z.1 = ((‖z'.1‖⁻¹ : ℝ) : ℂ) * z'.1 := congrArg Subtype.val a4
      have a6 : ‖z.1‖ = ‖z'.1‖ := by linarith
      rw [a6] at a5
      exact Prod.ext a3 (Subtype.ext (mul_left_cancel₀ (by
        exact_mod_cast (inv_pos.mpr (by linarith : 0 < ‖z'.1‖)).ne') a5))
  let Op : Set M := {x | ∃ t, ∃ z : D2, (0 < t ∧ t < 1) ∧ ‖z.1‖ < 2 ∧ x = ep (t, z)}
  have hOp : IsOpen Op := by
    obtain ⟨O1, hO1, h1⟩ := hh.op
    let A : Set ↥S := Subtype.val ⁻¹' O1
    obtain ⟨O2, hO2, h2⟩ := hK.op A (hO1.preimage continuous_subtype_val)
    have hA : ∀ s : ↥S, s ∈ A → ∃ t z, (0 < t ∧ t < 1) ∧ ‖z.1‖ = 1 ∧ s.1 = h (t, z) := by
      intro s hs
      have hsV : s.1 ∈ V := (hVWS.symm.subset s.2).1
      obtain ⟨t, z, ht, e⟩ := h1.symm.subset ⟨hsV, hs⟩
      exact ⟨t, z, ht, (hh.hS (t, z)).mp (e ▸ s.2), e⟩
    have hA' : ∀ t z (_ : 0 < t ∧ t < 1) (hz : ‖z.1‖ = 1), (⟨h (t, z), (hh.hS _).mpr hz⟩ : ↥S) ∈ A :=
      fun t z ht _ => (h1.subset ⟨t, z, ht, rfl⟩).2
    have : Op = ((V \ O1) ∪ (W \ O2))ᶜ := by
      ext x
      rw [mem_compl_iff, mem_union, not_or]
      constructor
      · rintro ⟨t, z, ht, hz, rfl⟩
        rcases le_total ‖z.1‖ 1 with hz1 | hz1
        · rw [e1 t z hz1]
          have hx : h (t, ⟨z.1, mem_closedBall_zero_iff.mpr hz1⟩) ∈ V ∩ O1 := h1.subset ⟨t, _, ht, rfl⟩
          refine ⟨fun h' => h'.2 hx.2, fun h' => h'.2 ?_⟩
          have hxS : h (t, ⟨z.1, mem_closedBall_zero_iff.mpr hz1⟩) ∈ S := hVWS.subset ⟨hx.1, h'.1⟩
          exact (h2.subset ⟨⟨_, hxS⟩, hx.2, 0, le_rfl, one_pos, (hK.h0 ⟨_, hxS⟩).symm⟩).2
        · rw [e2 t z hz1]
          have hx := h2.subset ⟨_, hA' t (un z.1 hz1) ht (hun _ hz1), ‖z.1‖ - 1, by linarith, by linarith, rfl⟩
          refine ⟨fun h' => h'.2 ?_, fun h' => h'.2 hx.2⟩
          have hd := hKS _ _ (by linarith) (by linarith) h'.1
          rw [hd, hK.h0]; exact hA' t (un z.1 hz1) ht (hun _ hz1)
      · rintro ⟨hx1, hx2⟩
        have hxu : x ∈ V ∪ W := hVW ▸ mem_univ x
        rcases hxu with hxV | hxW
        · obtain ⟨t, z, ht, rfl⟩ := h1.symm.subset ⟨hxV, by_contra fun h => hx1 ⟨hxV, h⟩⟩
          have hz := Dk.norm_le z
          exact ⟨t, ⟨z.1, mem_closedBall_zero_iff.mpr (by linarith)⟩, ht, by change ‖z.1‖ < 2; linarith,
            (e1 t ⟨z.1, _⟩ hz).symm⟩
        · obtain ⟨s, hs, d, hd0, hd1, rfl⟩ := h2.symm.subset ⟨hxW, by_contra fun h => hx2 ⟨hxW, h⟩⟩
          obtain ⟨t, z, ht, hz, e⟩ := hA s hs
          have hn : ‖((1 + d : ℝ) : ℂ) * z.1‖ = 1 + d := nrm (by linarith) hz
          refine ⟨t, ⟨((1 + d : ℝ) : ℂ) * z.1, mem_closedBall_zero_iff.mpr (by rw [hn]; linarith)⟩, ht,
            by change ‖((1 + d : ℝ) : ℂ) * z.1‖ < 2; rw [hn]; linarith, ?_⟩
          rw [e2 t _ (by change 1 ≤ ‖((1 + d : ℝ) : ℂ) * z.1‖; rw [hn]; linarith)]
          refine congrArg K (Prod.ext (Subtype.ext (e.trans (congrArg h (Prod.ext rfl (Subtype.ext ?_))))) ?_)
          · change z.1 = ((‖((1 + d : ℝ) : ℂ) * z.1‖⁻¹ : ℝ) : ℂ) * (((1 + d : ℝ) : ℂ) * z.1)
            rw [hn, ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ (by linarith)]; simp
          · change d = ‖((1 + d : ℝ) : ℂ) * z.1‖ - 1; rw [hn]; ring
    rw [this]
    exact ((hVc.sdiff hO1).union (hWc.sdiff hO2)).isOpen_compl
  obtain ⟨k0, hk0, hk1, hkO⟩ : ∃ k0 : ℝ, 0 ≤ k0 ∧ k0 < 1 ∧ ∀ z : Dk, ‖z.1‖ ≤ 1 - k0 → h (hf, z) ∈ O' := by
    have h1 : IsOpen {z : Dk | h (hf, z) ∈ O'} := hO'.preimage (by fun_prop)
    obtain ⟨δ, hδ, h2⟩ := Metric.isOpen_iff.mp h1 oD hm
    refine ⟨1 - min (δ / 2) 1, by linarith [min_le_right (δ / 2) 1], ?_, fun z hz => h2 ?_⟩
    · have : 0 < min (δ / 2) 1 := by positivity
      linarith
    · rw [mem_ball, Subtype.dist_eq, dist_eq_norm]
      change ‖z.1 - 0‖ < δ
      rw [sub_zero]; linarith [min_le_left (δ / 2) 1]
  let ka : I × I → ℝ := fun p => p.1 * k0 * (1 - |2 * (p.2 : ℝ) - 1|)
  have hab : ∀ t : I, 0 ≤ 1 - |2 * (t : ℝ) - 1| ∧ 1 - |2 * (t : ℝ) - 1| ≤ 1 := fun t => by
    have : |2 * (t : ℝ) - 1| ≤ 1 := abs_le.mpr ⟨by linarith [t.2.1], by linarith [t.2.2]⟩
    exact ⟨by linarith, by linarith [abs_nonneg (2 * (t : ℝ) - 1)]⟩
  have hka : ∀ p, 0 ≤ ka p ∧ ka p < 1 := fun p => by
    have h1 := hab p.2
    have h2 := p.1.2.1
    have h3 : (p.1 : ℝ) * k0 ≤ k0 := by nlinarith [p.1.2.2]
    have h4 : 0 ≤ (p.1 : ℝ) * k0 := mul_nonneg h2 hk0
    exact ⟨mul_nonneg h4 h1.1, by change _ * _ < 1; nlinarith⟩
  have hkac : Continuous ka := by fun_prop
  have hrRc := rR_cont
  let mv : I × (I × D2) → I × D2 := fun p => (p.2.1, ⟨rR (ka (p.1, p.2.1)) p.2.2.1,
    mem_closedBall_zero_iff.mpr ((rR_lt (hka _).1 (hka _).2).2 (hd2 _))⟩)
  have hmv : Continuous mv := by
    refine (by fun_prop : Continuous fun p : I × (I × D2) => p.2.1).prodMk (Continuous.subtype_mk ?_ _)
    exact hrRc.comp (f := fun p : I × (I × D2) => (ka (p.1, p.2.1), p.2.2.1)) (by fun_prop)
  obtain ⟨ι, hι⟩ := lift_inj ep hinj ⟨fun x : ↥(range ep) => x.1, continuous_subtype_val⟩ fun x => x.2
  have hOr : Op ⊆ range ep := by rintro _ ⟨t, z, -, -, rfl⟩; exact ⟨_, rfl⟩
  have hfix : ∀ u t z, ep (t, z) ∉ Op → mv (u, (t, z)) = (t, z) := by
    intro u t z hx
    refine Prod.ext rfl (Subtype.ext (rR_two ?_))
    by_contra hcon
    rw [not_or] at hcon
    refine hx ⟨t, z, ⟨unitInterval.pos_iff_ne_zero.mpr fun h0 => hcon.2 ?_,
      unitInterval.lt_one_iff_ne_one.mpr fun h1 => hcon.2 ?_⟩, lt_of_le_of_ne (hd2 z) hcon.1, rfl⟩
    · change (u : ℝ) * k0 * (1 - |2 * (t : ℝ) - 1|) = 0; rw [h0]; simp
    · change (u : ℝ) * k0 * (1 - |2 * (t : ℝ) - 1|) = 0; rw [h1]; norm_num
  let C' : Bool → Set (I × M) := fun c => bif c then {p | p.2 ∈ range ep} else {p | p.2 ∈ Opᶜ}
  obtain ⟨Φ, hΦ⟩ := glueFin C' (by
      rintro (_ | _)
      · exact hOp.isClosed_compl.preimage continuous_snd
      · exact ((isCompact_range ep.continuous).isClosed).preimage continuous_snd)
    (fun p => by
      by_cases hp : p.2 ∈ range ep
      · exact ⟨true, hp⟩
      · exact ⟨false, fun h => hp (hOr h)⟩)
    (fun c => match c with
      | false => ⟨fun p : ↥(C' false) => p.1.2, by fun_prop⟩
      | true => ep.comp ⟨fun p : ↥(C' true) => mv (p.1.1, ι ⟨p.1.2, p.2⟩), by fun_prop⟩) (by
      have key : ∀ p (h1 : p ∈ C' false) (h2 : p ∈ C' true), p.2 = ep (mv (p.1, ι ⟨p.2, h2⟩)) := by
        intro p h1 h2
        have h3 : ep (ι ⟨p.2, h2⟩) = p.2 := hι ⟨p.2, h2⟩
        have h4 := hfix p.1 (ι ⟨p.2, h2⟩).1 (ι ⟨p.2, h2⟩).2 (by rw [Prod.mk.eta, h3]; exact h1)
        rw [Prod.mk.eta] at h4
        rw [h4, h3]
      rintro (_ | _) (_ | _) p h1 h2
      · rfl
      · exact key p h1 h2
      · exact (key p h2 h1).symm
      · rfl)
  have f1 : ∀ u q, Φ (u, ep q) = ep (mv (u, q)) := by
    intro u q
    rw [hΦ true (u, ep q) ⟨q, rfl⟩]
    change ep (mv (u, ι ⟨ep q, _⟩)) = _
    rw [hinj (hι ⟨ep q, ⟨q, rfl⟩⟩)]
  have f2 : ∀ u x, x ∉ range ep → Φ (u, x) = x := fun u x hx => hΦ false (u, x) fun h => hx (hOr h)
  refine ⟨Φ, fun x => ?_, fun u => ⟨fun x y e => ?_, fun y => ?_⟩, fun s => ?_, fun u x hx => f2 u x ?_⟩
  · by_cases hx : x ∈ range ep
    · obtain ⟨⟨t, z⟩, rfl⟩ := hx
      rw [f1]
      refine congrArg ep (Prod.ext rfl (Subtype.ext (rR_two (Or.inr ?_))))
      change ((0 : I) : ℝ) * k0 * _ = 0; simp
    · exact f2 0 x hx
  · change Φ (u, x) = Φ (u, y) at e
    by_cases hx : x ∈ range ep <;> by_cases hy : y ∈ range ep
    · obtain ⟨⟨t, z⟩, rfl⟩ := hx
      obtain ⟨⟨t', z'⟩, rfl⟩ := hy
      rw [f1, f1] at e
      obtain ⟨a1, a2⟩ := Prod.mk.inj (hinj e)
      change t = t' at a1
      subst a1
      exact congrArg ep (Prod.ext rfl (Subtype.ext (rR_inj (hka _).1 (hka _).2 (congrArg Subtype.val a2))))
    · obtain ⟨q, rfl⟩ := hx
      rw [f1, f2 u y hy] at e; exact absurd ⟨_, e⟩ hy
    · obtain ⟨q, rfl⟩ := hy
      rw [f1, f2 u x hx] at e; exact absurd ⟨_, e.symm⟩ hx
    · rwa [f2 u x hx, f2 u y hy] at e
  · by_cases hy : y ∈ range ep
    · obtain ⟨⟨t, z⟩, rfl⟩ := hy
      obtain ⟨w, hw1, hw2⟩ := rR_surj (hka (u, t)).1 (hka (u, t)).2 (hd2 z)
      refine ⟨ep (t, ⟨w, mem_closedBall_zero_iff.mpr hw1⟩), (f1 _ _).trans ?_⟩
      exact congrArg ep (Prod.ext rfl (Subtype.ext hw2))
    · exact ⟨y, f2 u y hy⟩
  · have hn := norm_circ s
    have h1 : h (hf, cD s) = ep (hf, ⟨circ s, mem_closedBall_zero_iff.mpr (by rw [hn]; norm_num)⟩) :=
      (e1 hf ⟨circ s, _⟩ hn.le).symm
    have hk : ka (1, hf) = k0 := by
      change ((1 : I) : ℝ) * k0 * (1 - |2 * (1 / 2 : ℝ) - 1|) = k0; norm_num
    have h2 : ‖rR (ka (1, hf)) (circ s)‖ = 1 - k0 := by
      rw [rR_norm (hka _).1 (hka _).2, rc_in hn.le, hk, hn, mul_one]
    rw [h1, f1]
    change ep (hf, ⟨rR (ka (1, hf)) (circ s), _⟩) ∈ O'
    rw [e1 hf _ (by change ‖rR (ka (1, hf)) (circ s)‖ ≤ 1; rw [h2]; linarith)]
    exact hkO _ (by change ‖rR (ka (1, hf)) (circ s)‖ ≤ 1 - k0; rw [h2])
  · rintro ⟨⟨t, z⟩, rfl⟩
    rcases le_total ‖z.1‖ 1 with hz | hz
    · rw [e1 t z hz] at hx; exact hh.hB _ hx
    · rw [e2 t z hz] at hx; exact hK.hB _ _ (by linarith) (by linarith [hd2 z]) hx
end g19
section g20
variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] {B V W S : Set M}
  {H0 : Type} [Group H0] {τ0 : C(I, ↥B) → H0}
def Lb (B V S O : Set M) : Prop := ∃ e : Handle → M, IsEmbedding e ∧ range e ⊆ V ∧ Disjoint (range e) B ∧
  (∀ p, e p ∈ S ↔ ‖p.2.val‖ = 1) ∧ (∀ p, ¬ EndDisk p → ‖p.2.val‖ < 1 → e p ∈ interior V) ∧
  ∃ t : I, 0 < t ∧ t < 1 ∧ (∀ z : Ball 2, ‖z.val‖ = 1 → e (t, z) ∈ O) ∧
    ¬ ∃ f : Ball 2 → M, Continuous f ∧ range f ⊆ S ∧ ∀ z, ‖z.val‖ = 1 → f z = e (t, z)
def LTp (V S U : Set M) : Prop := ∀ γ : C(I, M), γ 0 = γ 1 → range γ ⊆ S ∩ U → NullIn V γ → NullIn S γ
theorem LT' (hBc : IsClosed B) (hCB : CompressionBody B V S) (hSc : IsCompact S) (hVS : IsOpen (V \ S))
    (hτ0 : IsTr univ τ0) (hPB : ∀ x : ↥B, ∃ P : PCh ↥B τ0, x ∈ range P.p ∧ IsClosed (range P.p))
    {U : Set M} (hU : IsOpen U) (hL : ¬ Lb B V S U) : LTp V S U := fun γ h1 h2 h3 =>
  LT hBc hCB hSc hVS hτ0 hPB hU (fun e a1 a2 a3 a4 a5 t a6 a7 a8 => by
    by_contra h; exact hL ⟨e, a1, a2, a3, a4, a5, t, a6, a7, a8, h⟩) γ h1 h2 h3
instance : CompactSpace (Ball 2) := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
omit [CompactSpace M] in
theorem Lb_of_ED {F0 O : Set M} {h : C(I × Dk, M)} (hh : ED B V S F0 h) (hVS : IsOpen (V \ S))
    (hO : ∀ s, h (hf, cD s) ∈ O) : Lb B V S O := by
  let e : Handle → M := fun p => h (p.1, bD.symm p.2)
  have hbn : ∀ z : Ball 2, ‖(bD.symm z).1‖ = ‖z.1‖ := fun z => by rw [← bD_norm, bD.apply_symm_apply]
  have hSe : ∀ p, e p ∈ S ↔ ‖p.2.val‖ = 1 := fun p => by rw [← hbn]; exact hh.hS _
  have hci : ∀ z : Ball 2, ‖z.val‖ = 1 → ∃ s, cD s = bD.symm z := fun z hz => by
    obtain ⟨s, hs⟩ := exists_circ (z := (bD.symm z).1) (by rw [hbn]; exact hz)
    exact ⟨s, Subtype.ext hs⟩
  refine ⟨e, ((h.continuous.comp (continuous_fst.prodMk (bD.symm.continuous.comp
    continuous_snd))).isClosedEmbedding fun p q h => ?_).isEmbedding, by rintro _ ⟨p, rfl⟩; exact hh.hV _,
    Set.disjoint_left.mpr (by rintro _ ⟨p, rfl⟩; exact hh.hB _), hSe, fun p _ hp => interior_maximal
    sdiff_subset hVS ⟨hh.hV _, fun h => hp.ne ((hSe p).mp h)⟩, hf, by change (0 : ℝ) < 1 / 2; norm_num,
    by change (1 / 2 : ℝ) < 1; norm_num, fun z hz => ?_, ?_⟩
  · have h1 := hh.inj h
    exact Prod.ext (Prod.mk.inj h1).1 (bD.symm.injective (Prod.mk.inj h1).2)
  · obtain ⟨s, hs⟩ := hci z hz
    change h (hf, bD.symm z) ∈ O; rw [← hs]; exact hO s
  · rintro ⟨f, hf1, hf2, hf3⟩
    refine hh.ess f hf1 hf2 fun s => ?_
    rw [hf3 _ (by rw [bD_norm]; exact norm_circ s)]
    change h (hf, bD.symm (bD (cD s))) = _; rw [bD.symm_apply_apply]
omit [T2Space M] [CompactSpace M] in
theorem Lb_irr (hVWS : V ∩ W = S)
    (hirr : ∀ D E, CompressingDisk B V S D → CompressingDisk B W S E → (D ∩ E).Nonempty)
    {O1 O2 : Set M} (hd : Disjoint O1 O2) (h1 : Lb B V S O1) : ¬ Lb B W S O2 := by
  obtain ⟨e, c1, c2, c3, c4, c5, t, c6, c7, c8, c9⟩ := h1
  rintro ⟨e', d1, d2, d3, d4, d5, t', d6, d7, d8, d9⟩
  have hD : CompressingDisk B V S (range fun z => e (t, z)) := by
    unfold CompressingDisk; exact ⟨e, c1, c2, c3, c4, c5, t, c6, c7, rfl, c9⟩
  have hE : CompressingDisk B W S (range fun z => e' (t', z)) := by
    unfold CompressingDisk; exact ⟨e', d1, d2, d3, d4, d5, t', d6, d7, rfl, d9⟩
  obtain ⟨x, ⟨z, hz⟩, ⟨z', hz'⟩⟩ := hirr _ _ hD hE
  have hz1 : e (t, z) = x := hz
  have hz2 : e' (t', z') = x := hz'
  have hxS : x ∈ S := hVWS.subset ⟨by rw [← hz1]; exact c2 ⟨_, rfl⟩, by rw [← hz2]; exact d2 ⟨_, rfl⟩⟩
  have h1 : x ∈ O1 := by rw [← hz1]; exact c8 z ((c4 (t, z)).mp (by rw [hz1]; exact hxS))
  have h2 : x ∈ O2 := by rw [← hz2]; exact d8 z' ((d4 (t', z')).mp (by rw [hz2]; exact hxS))
  exact Set.disjoint_left.mp hd h1 h2
set_option maxHeartbeats 1000000 in
theorem stepA (hBc : IsClosed B) (hVW : V ∪ W = univ) (hVWS : V ∩ W = S) (hCV : CompressionBody B V S)
    (hCW : CompressionBody B W S) (hVc : IsClosed V) (hWc : IsClosed W) (hτ0 : IsTr univ τ0)
    (hPB : ∀ x : ↥B, ∃ P : PCh ↥B τ0, x ∈ range P.p ∧ IsClosed (range P.p))
    (hirr : ∀ D E, CompressingDisk B V S D → CompressingDisk B W S E → (D ∩ E).Nonempty)
    {X : Bool → Set M} (hX : ∀ c, IsOpen (X c)) (hXd : Disjoint (X false) (X true))
    (hXn : ∀ O : Set M, IsOpen O → O.Nonempty → ∃ x ∈ O, x ∈ X false ∪ X true) :
    ExtP V S ∨ ExtP W S ∨ ∃ (φ : M ≃ₜ M) (Hm : C(I × M, M)) (c : Bool), (∀ x, Hm (0, x) = x) ∧
      (∀ x, Hm (1, x) = φ x) ∧ (∀ u, ∀ x ∈ B, Hm (u, x) = x) ∧ LTp V S (φ ⁻¹' X c) ∧ LTp W S (φ ⁻¹' X c) := by
  classical
  have hSc : IsCompact S := hVWS ▸ (hVc.inter hWc).isCompact
  have hVS : IsOpen (V \ S) := by
    have : V \ S = Wᶜ := by
      ext x
      constructor
      · rintro ⟨h1, h2⟩ h3; exact h2 (hVWS.subset ⟨h1, h3⟩)
      · intro h; exact ⟨(hVW.symm.subset (mem_univ x)).resolve_right h, fun h' => h (hVWS.symm.subset h').2⟩
    rw [this]; exact hWc.isOpen_compl
  have hWS : IsOpen (W \ S) := by
    have : W \ S = Vᶜ := by
      ext x
      constructor
      · rintro ⟨h1, h2⟩ h3; exact h2 (hVWS.subset ⟨h3, h1⟩)
      · intro h; exact ⟨(hVW.symm.subset (mem_univ x)).resolve_left h, fun h' => h (hVWS.symm.subset h').1⟩
    rw [this]; exact hVc.isOpen_compl
  have hF : ∀ O : Set M, IsOpen O → O.Nonempty → ∃ x ∈ O, x ∉ (X false ∪ X true)ᶜ := fun O h1 h2 => by
    obtain ⟨x, hx, h⟩ := hXn O h1 h2; exact ⟨x, hx, fun h' => h' h⟩
  obtain ⟨⟨KV, hKV⟩, hV⟩ := bodyA hBc hCV hSc hτ0 hPB hF hVS
  obtain ⟨⟨KW, hKW⟩, hW⟩ := bodyA hBc hCW hSc hτ0 hPB hF hWS
  rcases hV with hV | ⟨h, hh⟩
  · exact Or.inl hV
  rcases hW with hW | ⟨h', hh'⟩
  · exact Or.inr (Or.inl hW)
  right; right
  have hoff : ∀ x, x ∉ (X false ∪ X true)ᶜ → ∃ c, x ∈ X c := fun x hx => by
    rcases not_not.mp hx with h | h
    · exact ⟨_, h⟩
    · exact ⟨_, h⟩
  obtain ⟨cv, hcv⟩ := hoff _ hh.off
  obtain ⟨cw, hcw⟩ := hoff _ hh'.off
  obtain ⟨Φ, a1, a2, a3, a4⟩ := isot hVW hVWS hVc hWc hKW hh (hX cv) hcv
  obtain ⟨Φ', b1, b2, b3, b4⟩ := isot (by rw [union_comm]; exact hVW) (by rw [inter_comm]; exact hVWS) hWc hVc
    hKV hh' (hX cw) hcw
  have hpr : Continuous (projIcc (0 : ℝ) 1 zero_le_one) := continuous_projIcc
  let Ψ : C(I × M, M) := ⟨fun p => Φ (projIcc 0 1 zero_le_one (1 - 2 * p.1),
    Φ' (projIcc 0 1 zero_le_one (2 * p.1 - 1), p.2)), by fun_prop⟩
  have hΨb : ∀ s, Function.Bijective fun x => Ψ (s, x) := fun s =>
    (a2 (projIcc 0 1 zero_le_one (1 - 2 * (s : ℝ)))).comp (b2 (projIcc 0 1 zero_le_one (2 * (s : ℝ) - 1)))
  have pj0 : ∀ r : ℝ, r ≤ 0 → projIcc 0 1 zero_le_one r = (0 : I) := fun r h => projIcc_of_le_left _ h
  have pj1 : ∀ r : ℝ, 1 ≤ r → projIcc 0 1 zero_le_one r = (1 : I) := fun r h => projIcc_of_right_le _ h
  have hΨ0 : ∀ x, Ψ (0, x) = Φ (1, x) := fun x => by
    change Φ (projIcc 0 1 zero_le_one (1 - 2 * ((0 : I) : ℝ)), Φ' (projIcc 0 1 zero_le_one (2 * ((0 : I) : ℝ) - 1), x)) = _
    rw [pj1 _ (by simp), pj0 _ (by simp), b1]
  have hΨ1 : ∀ x, Ψ (1, x) = Φ' (1, x) := fun x => by
    change Φ (projIcc 0 1 zero_le_one (1 - 2 * ((1 : I) : ℝ)), Φ' (projIcc 0 1 zero_le_one (2 * ((1 : I) : ℝ) - 1), x)) = _
    rw [pj0 _ (by norm_num), pj1 _ (by norm_num), a1]
  have hΨh : ∀ x, Ψ (hf, x) = x := fun x => by
    change Φ (projIcc 0 1 zero_le_one (1 - 2 * (1 / 2 : ℝ)), Φ' (projIcc 0 1 zero_le_one (2 * (1 / 2 : ℝ) - 1), x)) = _
    rw [pj0 _ (by norm_num), pj0 _ (by norm_num), a1, b1]
  let Y : I → Bool → Set M := fun s c => (fun x => Ψ (s, x)) ⁻¹' X c
  have hY : ∀ s c, IsOpen (Y s c) := fun s c => (hX c).preimage (by fun_prop)
  have hexc : ∀ s c, Lb B V S (Y s c) → ¬ Lb B W S (Y s (!c)) := by
    intro s c h1
    refine Lb_irr hVWS hirr (Set.disjoint_left.mpr fun x h2 h3 => ?_) h1
    cases c
    · exact Set.disjoint_left.mp hXd h2 h3
    · exact Set.disjoint_left.mp hXd h3 h2
  have hopen : ∀ (V : Set M) c, IsOpen {s | Lb B V S (Y s c)} := by
    intro V c
    rw [isOpen_iff_mem_nhds]
    rintro s0 ⟨e, c1, c2, c3, c4, c5, t, c6, c7, c8, c9⟩
    have hK : IsCompact {z : Ball 2 | ‖z.val‖ = 1} := (isClosed_eq (by fun_prop) continuous_const).isCompact
    have hec := c1.continuous
    have := hK.eventually_forall_of_forall_eventually (x₀ := s0) (P := fun s z => Ψ (s, e (t, z)) ∈ X c)
      fun z hz => by
      have hc : Continuous fun p : I × Ball 2 => Ψ (p.1, e (t, p.2)) := by fun_prop
      exact hc.continuousAt.eventually ((hX c).mem_nhds (c8 z hz))
    exact this.mono fun s hs => ⟨e, c1, c2, c3, c4, c5, t, c6, c7, hs, c9⟩
  obtain ⟨s, c, hs1, hs2⟩ : ∃ s c, ¬ Lb B V S (Y s c) ∧ ¬ Lb B W S (Y s c) := by
    by_contra hcon
    push Not at hcon
    have hcov : ∀ s, (∀ c, Lb B V S (Y s c)) ∨ ∀ c, Lb B W S (Y s c) := by
      intro s
      by_cases h1 : Lb B V S (Y s false)
      · left
        rintro (_ | _)
        · exact h1
        · by_contra h2; exact hexc s false h1 (hcon s true h2)
      · right
        have h2 := hcon s false h1
        rintro (_ | _)
        · exact h2
        · exact hcon s true fun h3 => hexc s true h3 h2
    have hv0 : ∀ c, Lb B V S (Y 0 c) := (hcov 0).resolve_right fun h => hexc 0 cv
      (Lb_of_ED hh hVS fun s => by change Ψ (0, _) ∈ X cv; rw [hΨ0]; exact a3 s) (h _)
    have hw1 : ∀ c, Lb B W S (Y 1 c) := (hcov 1).resolve_left fun h => hexc 1 (!cw) (h _) (by
      rw [Bool.not_not]
      exact Lb_of_ED hh' hWS fun s => by change Ψ (1, _) ∈ X cw; rw [hΨ1]; exact b3 s)
    obtain ⟨s, -, h1, h2⟩ := (isPreconnected_univ : IsPreconnected (univ : Set I))
      {s | Lb B V S (Y s false)} {s | Lb B W S (Y s true)} (hopen V false) (hopen W true)
      (fun s _ => (hcov s).elim (fun h => Or.inl (h _)) fun h => Or.inr (h _)) ⟨0, mem_univ _, hv0 _⟩
      ⟨1, mem_univ _, hw1 _⟩
    exact hexc s false h1 h2
  have hcs : Continuous fun x => Ψ (s, x) := by fun_prop
  let φ : M ≃ₜ M := (Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ (hΨb s)) hcs)
  have hm : ∀ u : I, (1 - (u : ℝ)) / 2 + u * s ∈ I := fun u => by
    have := u.2.1; have := u.2.2; have := s.2.1; have := s.2.2
    constructor <;> nlinarith
  refine ⟨φ, ⟨fun p => Ψ (⟨_, hm p.1⟩, p.2), by fun_prop⟩, c, fun x => ?_, fun x => ?_, fun u x hx => by
    change Φ (_, Φ' (_, x)) = x; rw [b4 _ x hx, a4 _ x hx],
    LT' hBc hCV hSc hVS hτ0 hPB (hY s c) hs1, LT' hBc hCW hSc hWS hτ0 hPB (hY s c) hs2⟩
  · refine Eq.trans (congrArg (fun r => Ψ (r, x)) (Subtype.ext ?_)) (hΨh x)
    change (1 - ((0 : I) : ℝ)) / 2 + ((0 : I) : ℝ) * s = 1 / 2; simp
  · refine congrArg (fun r => Ψ (r, x)) (Subtype.ext ?_)
    change (1 - ((1 : I) : ℝ)) / 2 + ((1 : I) : ℝ) * s = s; simp
end g20
section g21
theorem match_tr {X A B : Type} [TopologicalSpace X] [Group A] [Group B] {P : Set X} {t1 : C(I, X) → A}
    {t2 : C(I, X) → B} (h1 : IsTr P t1) (h2 : IsTr P t2)
    (h : ∀ γ : C(I, X), range γ ⊆ P → γ 0 = γ 1 → (t1 γ = 1 ↔ t2 γ = 1)) :
    ∃ (K : Type) (α : A →* Equiv.Perm K) (β : B →* Equiv.Perm K) (θ : X → Equiv.Perm K),
      Function.Injective α ∧ Function.Injective β ∧ ∀ γ : C(I, X), range γ ⊆ P →
        α (t1 γ) = (θ (γ 0))⁻¹ * β (t2 γ) * θ (γ 1) := by
  classical
  obtain ⟨K, α, β, hα, hβ, hQ⟩ := alg A B
  let R : X → X → Prop := fun x y => ∃ γ : C(I, X), range γ ⊆ P ∧ γ 0 = x ∧ γ 1 = y
  let Q : X → Subgroup (A × B) := fun x =>
    { carrier := {q | ∃ γ : C(I, X), (x ∈ P → range γ ⊆ P) ∧ γ 0 = x ∧ γ 1 = x ∧ (x ∈ P → q = (t1 γ, t2 γ)) ∧
        (x ∉ P → q = 1)}
      one_mem' := ⟨ContinuousMap.const I x, fun hx => by rintro _ ⟨t, rfl⟩; exact hx, rfl, rfl, fun hx => by
        rw [h1.const hx, h2.const hx]; rfl, fun _ => rfl⟩
      mul_mem' := by
        rintro _ _ ⟨γ, a1, a2, a3, a4, a5⟩ ⟨γ', b1, b2, b3, b4, b5⟩
        have hc : γ 1 = γ' 0 := a3.trans b2.symm
        refine ⟨cat γ γ' hc, fun hx => by rw [range_cat]; exact union_subset (a1 hx) (b1 hx), by rw [cat_zero, a2],
          by rw [cat_one, b3], fun hx => ?_, fun hx => by rw [a5 hx, b5 hx, one_mul]⟩
        rw [a4 hx, b4 hx, h1.cat hc (a1 hx) (b1 hx), h2.cat hc (a1 hx) (b1 hx)]; rfl
      inv_mem' := by
        rintro _ ⟨γ, a1, a2, a3, a4, a5⟩
        refine ⟨rev γ, fun hx => (range_rev γ).trans (a1 hx), by rw [rev_zero, a3], by rw [rev_one, a2], fun hx => ?_,
          fun hx => by rw [a5 hx, inv_one]⟩
        rw [a4 hx, h1.rev (a1 hx), h2.rev (a1 hx)]; rfl }
  have hg1 : ∀ x, ∀ q ∈ Q x, q.1 = 1 → q = 1 := by
    rintro x q ⟨γ, a1, a2, a3, a4, a5⟩ e
    by_cases hx : x ∈ P
    · rw [a4 hx] at e ⊢
      exact Prod.ext e ((h γ (a1 hx) (a2.trans a3.symm)).mp e)
    · exact a5 hx
  have hg2 : ∀ x, ∀ q ∈ Q x, q.2 = 1 → q = 1 := by
    rintro x q ⟨γ, a1, a2, a3, a4, a5⟩ e
    by_cases hx : x ∈ P
    · rw [a4 hx] at e ⊢
      exact Prod.ext ((h γ (a1 hx) (a2.trans a3.symm)).mpr e) e
    · exact a5 hx
  choose ee hee using fun x => hQ (Q x) (hg1 x) (hg2 x)
  have hRs : ∀ x y, R x y → R y x := fun x y ⟨γ, a, b, c⟩ =>
    ⟨rev γ, (range_rev γ).trans a, by rw [rev_zero, c], by rw [rev_one, b]⟩
  have hRt : ∀ x y z, R x y → R y z → R x z := fun x y z ⟨γ, a, b, c⟩ ⟨γ', a', b', c'⟩ =>
    ⟨cat γ γ' (c.trans b'.symm), by rw [range_cat]; exact union_subset a a', by rw [cat_zero, b], by
      rw [cat_one, c']⟩
  obtain ⟨bs, hb1, hb2⟩ : ∃ bs : X → X, (∀ x, x ∈ P → R (bs x) x) ∧ ∀ x y, R x y → bs x = bs y := by
    refine ⟨fun x => @Classical.epsilon X ⟨x⟩ fun y => R y x, fun x hx => ?_, fun x y hxy => ?_⟩
    · have hx' : ∃ y, R y x := ⟨x, ContinuousMap.const I x, by rintro _ ⟨t, rfl⟩; exact hx, rfl, rfl⟩
      exact @Classical.epsilon_spec X (fun y => R y x) hx'
    · have e : (fun z => R z x) = fun z => R z y := funext fun z => propext
        ⟨fun h => hRt _ _ _ h hxy, fun h => hRt _ _ _ h (hRs _ _ hxy)⟩
      change @Classical.epsilon X ⟨x⟩ (fun z => R z x) = @Classical.epsilon X ⟨y⟩ fun z => R z y
      rw [e]
  have hb1' : ∀ x, ∃ γ : C(I, X), x ∈ P → range γ ⊆ P ∧ γ 0 = bs x ∧ γ 1 = x := fun x => by
    by_cases hx : x ∈ P
    · obtain ⟨γ, h⟩ := hb1 x hx; exact ⟨γ, fun _ => h⟩
    · exact ⟨ContinuousMap.const I x, fun h => absurd h hx⟩
  choose π hπ using hb1'
  have hπ1 := fun x hx => (hπ x hx).1
  have hπ2 := fun x hx => (hπ x hx).2.1
  have hπ3 := fun x hx => (hπ x hx).2.2
  refine ⟨K, α, β, fun x => (β (t2 (π x)))⁻¹ * ee (bs x) * α (t1 (π x)), hα, hβ, fun γ hγ => ?_⟩
  have p0 : γ 0 ∈ P := hγ (mem_range_self 0)
  have p1 : γ 1 ∈ P := hγ (mem_range_self 1)
  have hbb : bs (γ 0) = bs (γ 1) := hb2 _ _ ⟨γ, hγ, rfl, rfl⟩
  have pb : bs (γ 0) ∈ P := hπ1 _ p0 ⟨0, hπ2 _ p0⟩
  have c1 : π (γ 0) 1 = γ 0 := hπ3 _ p0
  have c2 : cat (π (γ 0)) γ c1 1 = rev (π (γ 1)) 0 := by rw [cat_one, rev_zero, hπ3 _ p1]
  have r1 : range (cat (π (γ 0)) γ c1) ⊆ P := by rw [range_cat]; exact union_subset (hπ1 _ p0) hγ
  have r2 : range (rev (π (γ 1))) ⊆ P := (range_rev _).trans (hπ1 _ p1)
  have hq : (t1 (cat (cat (π (γ 0)) γ c1) (rev (π (γ 1))) c2), t2 (cat (cat (π (γ 0)) γ c1) (rev (π (γ 1))) c2)) ∈
      Q (bs (γ 0)) := ⟨_, fun _ => by rw [range_cat]; exact union_subset r1 r2, by
        rw [cat_zero, cat_zero, hπ2 _ p0], by rw [cat_one, rev_one, hπ2 _ p1, hbb], fun _ => rfl, fun h => absurd pb h⟩
  have he := hee _ _ hq
  dsimp only at he
  rw [h1.cat c2 r1 r2, h1.cat c1 (hπ1 _ p0) hγ, h1.rev (hπ1 _ p1), h2.cat c2 r1 r2, h2.cat c1 (hπ1 _ p0) hγ,
    h2.rev (hπ1 _ p1)] at he
  simp only [map_mul, map_inv] at he
  dsimp only
  rw [← hbb]
  have he2 : α (t1 γ) = (α (t1 (π (γ 0))))⁻¹ * ((ee (bs (γ 0)))⁻¹ * (ee (bs (γ 0)) * (α (t1 (π (γ 0))) * α (t1 γ) *
      (α (t1 (π (γ 1))))⁻¹))) * α (t1 (π (γ 1))) := by group
  rw [he2, he]; group
variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] {V W S : Set M}
theorem glu (hVW : V ∪ W = univ) (hVWS : V ∩ W = S) (hVc : IsClosed V) (hWc : IsClosed W)
    {rV : C(I × ↥V, ↥V)} (hrV : Rt V S rV) {rW : C(I × ↥W, ↥W)} (hrW : Rt W S rW) {U Kc : Set M}
    (hU : IsOpen U) (hKc : IsCompact Kc) (hKU : Kc ⊆ U) {H : Type} [Group H] {YV : C(I, ↥V) → H}
    (hYV : IsTr univ YV) {YW : C(I, ↥W) → H} (hYW : IsTr univ YW) {θ : ↥S → H} {jV : C(↥S, ↥V)}
    {jW : C(↥S, ↥W)} (hjV : ∀ s, (jV s).1 = s.1) (hjW : ∀ s, (jW s).1 = s.1)
    (hm : ∀ δ : C(I, ↥S), (∀ t, (δ t).1 ∈ U) → YV (jV.comp δ) = (θ (δ 0))⁻¹ * YW (jW.comp δ) * θ (δ 1)) :
    ∃ (X' : Set M) (T : C(I, M) → H), IsOpen X' ∧ Kc ⊆ X' ∧ IsTr X' T ∧
      (∃ g : ↥V → H, ∀ γ : C(I, ↥V), (∀ t, (γ t).1 ∈ X') →
        T (⟨fun t => (γ t).1, by fun_prop⟩ : C(I, M)) = (g (γ 0))⁻¹ * YV γ * g (γ 1)) ∧
      ∃ g : ↥W → H, ∀ γ : C(I, ↥W), (∀ t, (γ t).1 ∈ X') →
        T (⟨fun t => (γ t).1, by fun_prop⟩ : C(I, M)) = (g (γ 0))⁻¹ * YW γ * g (γ 1) := by
  classical
  let C : Bool → Set (I × M) := fun c => bif c then {p | p.2 ∈ V} else {p | p.2 ∈ W}
  obtain ⟨r, hr⟩ := glueFin C (by
      rintro (_ | _)
      · exact hWc.preimage continuous_snd
      · exact hVc.preimage continuous_snd) (fun p => by
      rcases (hVW.symm.subset (mem_univ p.2) : p.2 ∈ V ∪ W) with h | h
      · exact ⟨true, h⟩
      · exact ⟨false, h⟩) (fun c => match c with
      | false => ⟨fun p : ↥(C false) => (rW (p.1.1, ⟨p.1.2, p.2⟩)).1, by fun_prop⟩
      | true => ⟨fun p : ↥(C true) => (rV (p.1.1, ⟨p.1.2, p.2⟩)).1, by fun_prop⟩) (by
      have key : ∀ (p : I × M) (h1 : p.2 ∈ W) (h2 : p.2 ∈ V), (rW (p.1, ⟨p.2, h1⟩)).1 = (rV (p.1, ⟨p.2, h2⟩)).1 := by
        intro p h1 h2
        have hs : p.2 ∈ S := hVWS.subset ⟨h2, h1⟩
        rw [hrV.rS _ ⟨p.2, h2⟩ hs, hrW.rS _ ⟨p.2, h1⟩ hs]
      rintro (_ | _) (_ | _) p h1 h2
      · rfl
      · exact key p h1 h2
      · exact (key p h2 h1).symm
      · rfl)
  have hr1 : ∀ u x (h : x ∈ V), r (u, x) = (rV (u, ⟨x, h⟩)).1 := fun u x h => hr true (u, x) h
  have hr2 : ∀ u x (h : x ∈ W), r (u, x) = (rW (u, ⟨x, h⟩)).1 := fun u x h => hr false (u, x) h
  have hr0 : ∀ x, r (0, x) = x := fun x => by
    rcases (hVW.symm.subset (mem_univ x) : x ∈ V ∪ W) with h | h
    · rw [hr1 0 x h, hrV.r0]
    · rw [hr2 0 x h, hrW.r0]
  obtain ⟨u, hu, huU⟩ : ∃ u : I, 0 < u ∧ ∀ x ∈ Kc, r (u, x) ∈ U := by
    have h2 : ∀ᶠ u : I in 𝓝 0, ∀ x ∈ Kc, r (u, x) ∈ U := by
      refine hKc.eventually_forall_of_forall_eventually fun x hx => ?_
      have hc : Continuous fun p : I × M => r (p.1, p.2) := by fun_prop
      exact hc.continuousAt.eventually (hU.mem_nhds (by change r (0, x) ∈ U; rw [hr0]; exact hKU hx))
    obtain ⟨ε, hε, h3⟩ := Metric.eventually_nhds_iff.mp h2
    refine ⟨⟨min (ε / 2) 1, by positivity, min_le_right _ _⟩, ?_, h3 ?_⟩
    · change (0 : ℝ) < min (ε / 2) 1; positivity
    · rw [Subtype.dist_eq, Real.dist_eq, Icc.coe_zero, sub_zero, abs_of_nonneg (by positivity)]
      linarith [min_le_left (ε / 2) 1]
  obtain ⟨OV, hOV, hSV, hOV2⟩ := hrV.nb u hu
  obtain ⟨OW, hOW, hSW, hOW2⟩ := hrW.nb u hu
  let ρ : C(M, M) := ⟨fun x => r (u, x), by fun_prop⟩
  have hSVs : S ⊆ V := fun x hx => (hVWS.symm.subset hx).1
  have hSWs : S ⊆ W := fun x hx => (hVWS.symm.subset hx).2
  have k1 : ∀ x ∉ W \ OW, ρ x ∈ V := by
    intro x hx
    by_cases h : x ∈ V
    · change r (u, x) ∈ V; rw [hr1 u x h]; exact (rV _).2
    · have hw := (hVW.symm.subset (mem_univ x)).resolve_left h
      change r (u, x) ∈ V; rw [hr2 u x hw]
      exact hSVs (hOW2 _ (by_contra fun h' => hx ⟨hw, h'⟩))
  have k2 : ∀ x ∉ V \ OV, ρ x ∈ W := by
    intro x hx
    by_cases h : x ∈ W
    · change r (u, x) ∈ W; rw [hr2 u x h]; exact (rW _).2
    · have hv := (hVW.symm.subset (mem_univ x)).resolve_right h
      change r (u, x) ∈ W; rw [hr1 u x hv]
      exact hSWs (hOV2 _ (by_contra fun h' => hx ⟨hv, h'⟩))
  let X' : Set M := U ∩ ρ ⁻¹' U
  let A : Bool → Set M := fun c => bif c then (W \ OW)ᶜ else (V \ OV)ᶜ
  have hA : ∀ c, IsOpen (A c) := by
    rintro (_ | _)
    · exact (hVc.sdiff hOV).isOpen_compl
    · exact (hWc.sdiff hOW).isOpen_compl
  let ρ1 : C(↥(A true ∩ X'), ↥V) := ⟨fun x => ⟨ρ x.1, k1 _ x.2.1⟩, by fun_prop⟩
  let ρ2 : C(↥(A false ∩ X'), ↥W) := ⟨fun x => ⟨ρ x.1, k2 _ x.2.1⟩, by fun_prop⟩
  let θ' : M → H := fun x => if h : x ∈ S then θ ⟨x, h⟩ else 1
  let p1 : C(I, M) → H := fun γ => if hγ : ∀ t, γ t ∈ A true ∩ X' then
    YV (ρ1.comp ⟨fun t => ⟨γ t, hγ t⟩, by fun_prop⟩) else 1
  let p2 : C(I, M) → H := fun γ => if hγ : ∀ t, γ t ∈ A false ∩ X' then
    YW (ρ2.comp ⟨fun t => ⟨γ t, hγ t⟩, by fun_prop⟩) else 1
  let τs : Bool → C(I, M) → H := fun c => match c with
    | true => p1
    | false => fun γ => (θ' (ρ (γ 0)))⁻¹ * p2 γ * θ' (ρ (γ 1))
  have hmix : ∀ γ : C(I, M), range γ ⊆ (A true ∩ X') ∩ (A false ∩ X') → τs true γ = τs false γ := by
    intro γ hγ
    have g1 : ∀ t, γ t ∈ A true ∩ X' := fun t => (hγ (mem_range_self t)).1
    have g2 : ∀ t, γ t ∈ A false ∩ X' := fun t => (hγ (mem_range_self t)).2
    let δ : C(I, ↥S) := ⟨fun t => ⟨ρ (γ t), hVWS.subset ⟨k1 _ (g1 t).1, k2 _ (g2 t).1⟩⟩, by fun_prop⟩
    have e1 : p1 γ = YV (jV.comp δ) := by
      change (if hγ : ∀ t, γ t ∈ A true ∩ X' then _ else _) = _
      rw [dif_pos g1]; congr 1; ext t; exact (hjV (δ t)).symm
    have e2 : p2 γ = YW (jW.comp δ) := by
      change (if hγ : ∀ t, γ t ∈ A false ∩ X' then _ else _) = _
      rw [dif_pos g2]; congr 1; ext t; exact (hjW (δ t)).symm
    change p1 γ = (θ' (δ 0).1)⁻¹ * p2 γ * θ' (δ 1).1
    rw [e1, e2, hm δ fun t => (g1 t).2.2]
    simp only [θ', dif_pos (δ 0).2, dif_pos (δ 1).2]
  have hX' : IsOpen X' := hU.inter (hU.preimage ρ.continuous)
  obtain ⟨T, hT, hTe⟩ := vk (O := fun c => A c ∩ X') (τ := τs) (fun c => (hA c).inter hX') (by
      rintro (_ | _)
      · exact (IsTr.part ρ2 hYW (fun _ => mem_univ _) (fun _ => 1)).gauge fun x => θ' (ρ x)
      · exact IsTr.part ρ1 hYV (fun _ => mem_univ _) (fun _ => 1)) (by
      rintro (_ | _) (_ | _) γ hγ
      · rfl
      · exact (hmix γ fun x hx => (hγ hx).symm).symm
      · exact hmix γ hγ
      · rfl)
  have push : ∀ {Q : Set M} {rQ : C(I × ↥Q, ↥Q)} (_ : ∀ v, rQ (0, v) = v) {Y : C(I, ↥Q) → H} (_ : IsTr univ Y)
      (γ : C(I, ↥Q)), Y ⟨fun t => rQ (u, γ t), by fun_prop⟩ =
        (Y ⟨fun s : I => rQ (s * u, γ 0), by fun_prop⟩)⁻¹ * Y γ * Y ⟨fun s : I => rQ (s * u, γ 1), by fun_prop⟩ := by
    intro Q rQ h0 Y hY γ
    have h := hY.square ⟨fun p : I × I => rQ (p.1 * u, γ p.2), by fun_prop⟩ (subset_univ _)
    have e0 : side₁ (⟨fun p : I × I => rQ (p.1 * u, γ p.2), by fun_prop⟩ : C(I × I, ↥Q)) 0 = γ := by
      ext t; change (rQ (0 * u, γ t)).1 = _; rw [zero_mul, h0]
    have e1 : side₁ (⟨fun p : I × I => rQ (p.1 * u, γ p.2), by fun_prop⟩ : C(I × I, ↥Q)) 1 =
        ⟨fun t => rQ (u, γ t), by fun_prop⟩ := by
      ext t; change (rQ (1 * u, γ t)).1 = _; rw [one_mul]; rfl
    rw [e0, e1] at h
    change _ * Y ⟨fun s : I => rQ (s * u, γ 1), by fun_prop⟩ = Y ⟨fun s : I => rQ (s * u, γ 0), by fun_prop⟩ * _ at h
    rw [mul_assoc, h]; group
  have hun : X' ⊆ ⋃ c, A c ∩ X' := fun x hx => by
    by_cases h : x ∈ W \ OW
    · refine mem_iUnion.mpr ⟨false, fun h' => ?_, hx⟩
      exact h.2 (hSW (hVWS.subset ⟨h'.1, h.1⟩))
    · exact mem_iUnion.mpr ⟨true, h, hx⟩
  refine ⟨X', T, hX', fun x hx => ⟨hKU hx, huU x hx⟩, hT.mono hun, ⟨fun v =>
    YV ⟨fun s : I => rV (s * u, v), by fun_prop⟩, fun γ hγ => ?_⟩, ⟨fun w =>
    YW ⟨fun s : I => rW (s * u, w), by fun_prop⟩ * θ' (ρ w.1), fun γ hγ => ?_⟩⟩
  · have g1 : ∀ t, (γ t).1 ∈ A true ∩ X' := fun t => ⟨fun h => h.2 (hSW (hVWS.subset ⟨(γ t).2, h.1⟩)), hγ t⟩
    rw [hTe true _ (by rintro _ ⟨t, rfl⟩; exact g1 t)]
    change (if hγ : ∀ t, (γ t).1 ∈ A true ∩ X' then YV (ρ1.comp ⟨fun t => ⟨(γ t).1, hγ t⟩, by fun_prop⟩) else 1) = _
    rw [dif_pos g1]
    refine Eq.trans (congrArg YV ?_) (push hrV.r0 hYV γ)
    ext t; exact hr1 u _ (γ t).2
  · have g2 : ∀ t, (γ t).1 ∈ A false ∩ X' := fun t => ⟨fun h => h.2 (hSV (hVWS.subset ⟨h.1, (γ t).2⟩)), hγ t⟩
    rw [hTe false _ (by rintro _ ⟨t, rfl⟩; exact g2 t)]
    change (θ' (ρ (γ 0).1))⁻¹ * (if hγ : ∀ t, (γ t).1 ∈ A false ∩ X' then
      YW (ρ2.comp ⟨fun t => ⟨(γ t).1, hγ t⟩, by fun_prop⟩) else 1) * θ' (ρ (γ 1).1) = _
    rw [dif_pos g2, show ρ2.comp ⟨fun t => ⟨(γ t).1, g2 t⟩, by fun_prop⟩ = ⟨fun t => rW (u, γ t), by fun_prop⟩ from
      ContinuousMap.ext fun t => Subtype.ext (hr2 u _ (γ t).2), push hrW.r0 hYW γ]
    group
theorem stepD (hVW : V ∪ W = univ) (hVWS : V ∩ W = S) (hVc : IsClosed V) (hWc : IsClosed W)
    {rV : C(I × ↥V, ↥V)} (hrV : Rt V S rV) {rW : C(I × ↥W, ↥W)} (hrW : Rt W S rW) {U : Set M}
    (hU : IsOpen U) (hL1 : LTp V S U) (hL2 : LTp W S U) (γ : C(I, ↥V)) (h01 : γ 0 = γ 1)
    (hn : NullIn U (⟨fun t => (γ t).1, by fun_prop⟩ : C(I, M))) : NullIn univ γ := by
  obtain ⟨HV, _, tV, htV, hcV⟩ := exists_canonical' ↥V
  obtain ⟨HW, _, tW, htW, hcW⟩ := exists_canonical' ↥W
  have hSVs : S ⊆ V := fun x hx => (hVWS.symm.subset hx).1
  have hSWs : S ⊆ W := fun x hx => (hVWS.symm.subset hx).2
  let jV : C(↥S, ↥V) := ⟨fun s => ⟨s.1, hSVs s.2⟩, by fun_prop⟩
  let jW : C(↥S, ↥W) := ⟨fun s => ⟨s.1, hSWs s.2⟩, by fun_prop⟩
  have ker : ∀ {Q Q' : Set M} (_ : S ⊆ Q') {j : C(↥S, ↥Q)} {j' : C(↥S, ↥Q')} (_ : ∀ s, (j s).1 = s.1)
      (_ : ∀ s, (j' s).1 = s.1) (_ : LTp Q S U) (δ : C(I, ↥S)), (∀ t, (δ t).1 ∈ U) → δ 0 = δ 1 →
      NullIn univ (j.comp δ) → NullIn univ (j'.comp δ) := by
    intro Q Q' hS' j j' hj hj' hL δ hδ h01 h
    obtain ⟨G, -, g1, g2, g3, g4⟩ := h
    have a := hL (⟨fun t => (δ t).1, by fun_prop⟩ : C(I, M)) (congrArg Subtype.val h01)
      (by rintro _ ⟨t, rfl⟩; exact ⟨(δ t).2, hδ t⟩) ⟨⟨fun p => (G p).1, by fun_prop⟩, by
        rintro _ ⟨p, rfl⟩; exact (G p).2, fun t => (congrArg Subtype.val (g1 t)).trans (hj _),
        fun t => (congrArg Subtype.val (g2 t)).trans (hj _), fun t => (congrArg Subtype.val (g3 t)).trans (hj _),
        fun t => (congrArg Subtype.val (g4 t)).trans (hj _)⟩
    refine null_sub ?_
    have e : (⟨fun t => ((j'.comp δ) t).1, by fun_prop⟩ : C(I, M)) = ⟨fun t => (δ t).1, by fun_prop⟩ :=
      ContinuousMap.ext fun t => hj' _
    rw [e]; exact a.mono hS'
  obtain ⟨K, α, β, θ, hα, hβ, hθ⟩ := match_tr (P := Subtype.val ⁻¹' U) ((htV.comp jV).mono (subset_univ _))
    ((htW.comp jW).mono (subset_univ _)) (fun δ hδ h0 => by
      have hδ' : ∀ t, (δ t).1 ∈ U := fun t => hδ (mem_range_self t)
      constructor
      · intro h
        exact htW.of_null (ker hSWs (fun _ => rfl) (fun _ => rfl) hL1 δ hδ' h0 (hcV (jV.comp δ) (congrArg jV h0) h))
      · intro h
        exact htV.of_null (ker hSVs (fun _ => rfl) (fun _ => rfl) hL2 δ hδ' h0 (hcW (jW.comp δ) (congrArg jW h0) h)))
  obtain ⟨G, hG, g1, g2, g3, g4⟩ := hn
  obtain ⟨X', T, -, hKX, hT, ⟨g, hg⟩, -⟩ := glu hVW hVWS hVc hWc hrV hrW hU (isCompact_range G.continuous) hG
    (htV.hom α) (htW.hom β) (θ := θ) (jV := jV) (jW := jW) (fun _ => rfl) (fun _ => rfl)
    (fun δ hδ => hθ δ (by rintro _ ⟨t, rfl⟩; exact hδ t))
  have h1 := hg γ fun t => hKX ⟨(0, t), g1 t⟩
  rw [hT.of_null ⟨G, hKX, g1, g2, g3, g4⟩, h01] at h1
  have h2 : α (tV γ) = 1 := by
    have : α (tV γ) = g (γ 1) * ((g (γ 1))⁻¹ * α (tV γ) * g (γ 1)) * (g (γ 1))⁻¹ := by group
    rw [this, ← h1]; group
  exact hcV γ h01 (hα (h2.trans (map_one α).symm))
end g21
end Tr
end
end
section
open Set Topology unitInterval Metric
noncomputable section
namespace Tr
section g22
theorem u3 : ∀ a b c : ℤˣ, a ≠ b → c ≠ b → c = a := by decide
theorem u4 : ∀ a b c d : ℤˣ, a⁻¹ * b = c⁻¹ * d → a = b → c = d := by decide
theorem u5 : ∀ a b c d : ℤˣ, a⁻¹ * b = c⁻¹ * d → (a = b ↔ c = d) := by decide
def mj (a b c : ℤˣ) : ℤˣ := if a = b then a else c
theorem mj1 : ∀ a b c, mj a b c = mj b a c := by decide
theorem mj2 : ∀ a b c, mj a b c = mj a c b := by decide
variable {E : Type} [TopologicalSpace E]
theorem JoinedIn.of_path {F : Set E} (γ : C(I, E)) {a b : I} (h : ∀ t, a ≤ t → t ≤ b → γ t ∈ F) (hab : a ≤ b) :
    JoinedIn F (γ a) (γ b) := by
  have hm : ∀ t : I, (a : ℝ) + t * (b - a) ∈ I ∧ (a : ℝ) ≤ a + t * (b - a) ∧ (a : ℝ) + t * (b - a) ≤ b := fun t => by
    have h1 : (a : ℝ) ≤ b := hab
    have h2 : 0 ≤ (t : ℝ) * (b - a) := mul_nonneg t.2.1 (by linarith)
    have h3 : (t : ℝ) * (b - a) ≤ b - a := by nlinarith [t.2.2]
    exact ⟨⟨by linarith [a.2.1], by linarith [b.2.2]⟩, by linarith, by linarith⟩
  refine ⟨⟨⟨fun t => γ ⟨_, (hm t).1⟩, by fun_prop⟩, ?_, ?_⟩, fun t => h _ (hm t).2.1 (hm t).2.2⟩
  · exact congrArg γ (Subtype.ext (by simp))
  · exact congrArg γ (Subtype.ext (by simp))
theorem null_sc [SimplyConnectedSpace E] (γ : C(I, E)) (h : γ 0 = γ 1) : NullIn univ γ := by
  let p : Path (γ 0) (γ 0) := ⟨γ, rfl, h.symm⟩
  obtain ⟨F⟩ := SimplyConnectedSpace.paths_homotopic p (Path.refl _)
  refine ⟨F.toContinuousMap, subset_univ _, fun t => F.apply_zero t, fun t => F.apply_one t, fun s => ?_, fun s => ?_⟩
  · exact F.source s
  · exact F.target s
structure Cut (D : Bool → Set E) (S : Set E) : Prop where
  cl : ∀ c, IsClosed (D c)
  un : ∀ x, x ∈ D true ∨ x ∈ D false
  eq : S = D true ∩ D false
  lc : ∀ z ∈ S, ∃ Q ∈ 𝓝 z, ∀ y ∈ Q, y ∈ S → JoinedIn S z y
def chi (D : Bool → Set E) (x : E) : ℤˣ := open Classical in if x ∈ D true then 1 else -1
abbrev Wl (S : Set E) := {A : Set E // ∃ a ∈ S, A = {y | JoinedIn S a y}}
namespace Cut
variable {D : Bool → Set E} {S : Set E} (h : Cut D S)
include h
theorem clS : IsClosed S := h.eq ▸ (h.cl _).inter (h.cl _)
theorem side {x y : E} (hxy : JoinedIn Sᶜ x y) (c : Bool) (hx : x ∈ D c) : y ∈ D c := by
  obtain ⟨p, hp⟩ := hxy
  have h1 : IsPreconnected (range p) := isPreconnected_range p.continuous
  have h2 : range p ⊆ (D true)ᶜ ∪ (D false)ᶜ := by
    rintro _ ⟨t, rfl⟩
    by_contra hc
    rw [mem_union, not_or] at hc
    exact hp t (by rw [h.eq]; exact ⟨not_not.mp hc.1, not_not.mp hc.2⟩)
  have h3 : Disjoint (range p ∩ (D true)ᶜ) (range p ∩ (D false)ᶜ) := Set.disjoint_left.mpr fun z a b =>
    (h.un z).elim a.2 b.2
  have key : ∀ c, x ∈ D c → y ∈ D c := by
    intro c hx
    by_contra hy
    have hx' : x ∉ D (!c) := fun h' => hp 0 (by
      rw [p.source, h.eq]; cases c
      · exact ⟨h', hx⟩
      · exact ⟨hx, h'⟩)
    obtain ⟨z, hz, h4, h5⟩ := h1 (D true)ᶜ (D false)ᶜ (h.cl _).isOpen_compl (h.cl _).isOpen_compl h2 (by
      cases c
      · exact ⟨x, ⟨0, p.source⟩, hx'⟩
      · exact ⟨y, ⟨1, p.target⟩, hy⟩) (by
      cases c
      · exact ⟨y, ⟨1, p.target⟩, hy⟩
      · exact ⟨x, ⟨0, p.source⟩, hx'⟩)
    exact (h.un z).elim h4 h5
  exact key c hx
theorem chi_eq {x y : E} (hxy : JoinedIn Sᶜ x y) : chi D x = chi D y := by
  unfold chi
  by_cases hx : x ∈ D true
  · rw [if_pos hx, if_pos (h.side hxy _ hx)]
  · rw [if_neg hx, if_neg fun hy => hx (h.side hxy.symm _ hy)]
omit h in
theorem wl_sub (A : Wl S) : A.1 ⊆ S := by
  obtain ⟨_, a, ha, rfl⟩ := A; exact fun y hy => hy.target_mem
omit h in
theorem wl_jn (A : Wl S) {x y : E} (hx : x ∈ A.1) (hy : y ∈ A.1) : JoinedIn A.1 x y := by
  obtain ⟨_, a, ha, rfl⟩ := A
  have h1 : JoinedIn S x y := (show JoinedIn S a x from hx).symm.trans hy
  obtain ⟨p, hp⟩ := h1
  refine ⟨p, fun t => (show JoinedIn S a x from hx).trans ?_⟩
  have := JoinedIn.of_path (F := S) ⟨p, p.continuous⟩ (a := 0) (b := t) (fun s _ _ => hp s) t.2.1
  simpa using this
omit h in
theorem wl_eq {A B : Wl S} {x : E} (hx : x ∈ A.1) (hx' : x ∈ B.1) : A = B := by
  obtain ⟨_, a, ha, rfl⟩ := A
  obtain ⟨_, b, hb, rfl⟩ := B
  refine Subtype.ext (Set.ext fun y => ⟨fun hy => ?_, fun hy => ?_⟩)
  · exact (show JoinedIn S b x from hx').trans ((show JoinedIn S a x from hx).symm.trans hy)
  · exact (show JoinedIn S a x from hx).trans ((show JoinedIn S b x from hx').symm.trans hy)
omit h in
def wl (x : E) (hx : x ∈ S) : Wl S := ⟨{y | JoinedIn S x y}, x, hx, rfl⟩
omit h in
theorem wl_mem (x : E) (hx : x ∈ S) : x ∈ (wl x hx).1 := JoinedIn.refl hx
theorem rest_cl (A : Wl S) : IsClosed (S \ A.1) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro z hz
  by_cases hzS : z ∈ S
  · have hzA : z ∈ A.1 := by_contra fun h' => hz ⟨hzS, h'⟩
    obtain ⟨Q, hQ, h1⟩ := h.lc z hzS
    refine Filter.mem_of_superset hQ fun y hy hyS => hyS.2 ?_
    have h2 := h1 y hy hyS.1
    have : (wl z hzS) = A := wl_eq (wl_mem z hzS) hzA
    rw [← this]; exact h2
  · exact Filter.mem_of_superset (h.clS.isOpen_compl.mem_nhds hzS) fun y hy hyS => hy hyS.1
theorem wl_cl (A : Wl S) : IsClosed A.1 := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro z hz
  by_cases hzS : z ∈ S
  · obtain ⟨Q, hQ, h1⟩ := h.lc z hzS
    refine Filter.mem_of_superset hQ fun y hy hyA => hz ?_
    have h2 := h1 y hy (wl_sub A hyA)
    have : (wl z hzS) = A := wl_eq (show y ∈ (wl z hzS).1 from h2) hyA
    rw [← this]; exact wl_mem z hzS
  · exact Filter.mem_of_superset (h.clS.isOpen_compl.mem_nhds hzS) fun y hy hyA => hy (wl_sub A hyA)
theorem exists_sg [SimplyConnectedSpace E] (A : Wl S) : ∃ s : E → ℤˣ, (∀ x y, JoinedIn A.1ᶜ x y → s x = s y) ∧
    ∀ x y, JoinedIn (S \ A.1)ᶜ x y → (s x)⁻¹ * s y = (chi D x)⁻¹ * chi D y := by
  let O : Bool → Set E := fun c => bif c then A.1ᶜ else (S \ A.1)ᶜ
  let τs : Bool → C(I, E) → ℤˣ := fun c => bif c then fun _ => 1 else fun γ => (chi D (γ 0))⁻¹ * chi D (γ 1)
  have hmix : ∀ γ : C(I, E), range γ ⊆ A.1ᶜ ∩ (S \ A.1)ᶜ → τs true γ = τs false γ := by
    intro γ hγ
    have : JoinedIn Sᶜ (γ 0) (γ 1) := JoinedIn.of_path γ (fun t _ _ hS => by
      have := hγ (mem_range_self t)
      exact this.2 ⟨hS, this.1⟩) zero_le_one
    change 1 = (chi D (γ 0))⁻¹ * chi D (γ 1)
    rw [h.chi_eq this, inv_mul_cancel]
  obtain ⟨T, hT, hTe⟩ := vk (O := O) (τ := τs) (by
      rintro (_ | _)
      · exact (h.rest_cl A).isOpen_compl
      · exact (h.wl_cl A).isOpen_compl) (by
      rintro (_ | _)
      · exact IsTr.pot _ _
      · exact IsTr.one) (by
      rintro (_ | _) (_ | _) γ hγ
      · rfl
      · exact (hmix γ fun x hx => (hγ hx).symm).symm
      · exact hmix γ hγ
      · rfl)
  have hun : ⋃ c, O c = univ := eq_univ_of_forall fun x => mem_iUnion.mpr (by
    by_cases hx : x ∈ A.1
    · exact ⟨false, fun h' => h'.2 hx⟩
    · exact ⟨true, hx⟩)
  rw [hun] at hT
  obtain ⟨s, hs⟩ := exists_potential hT fun γ _ h01 => hT.of_null (null_sc γ h01)
  refine ⟨s, fun x y ⟨p, hp⟩ => ?_, fun x y ⟨p, hp⟩ => ?_⟩
  · have h1 := hs ⟨p, p.continuous⟩ (subset_univ _)
    rw [hTe true _ (by rintro _ ⟨t, rfl⟩; exact hp t)] at h1
    change 1 = (s (p 0))⁻¹ * s (p 1) at h1
    rw [p.source, p.target] at h1
    exact inv_mul_eq_one.mp h1.symm
  · have h1 := hs ⟨p, p.continuous⟩ (subset_univ _)
    rw [hTe false _ (by rintro _ ⟨t, rfl⟩; exact hp t)] at h1
    change (chi D (p 0))⁻¹ * chi D (p 1) = (s (p 0))⁻¹ * s (p 1) at h1
    rw [p.source, p.target] at h1; exact h1.symm
omit h in
def Sd (D : Bool → Set E) (S : Set E) (A : Wl S) (s : E → ℤˣ) : Prop := (∀ x y, JoinedIn A.1ᶜ x y → s x = s y) ∧
    ∀ x y, JoinedIn (S \ A.1)ᶜ x y → (s x)⁻¹ * s y = (chi D x)⁻¹ * chi D y
theorem sg_uniq [PathConnectedSpace E] {A : Wl S} {s s' : E → ℤˣ} (hs : Sd D S A s) (hs' : Sd D S A s') (x y : E) :
    s x = s y ↔ s' x = s' y := by
  obtain ⟨p⟩ := PathConnectedSpace.joined x y
  let O : Bool → Set E := fun c => bif c then A.1ᶜ else (S \ A.1)ᶜ
  have key := path_induction (O := O) (RO.of_open (by
      rintro (_ | _)
      · exact (h.rest_cl A).isOpen_compl
      · exact (h.wl_cl A).isOpen_compl)) (fun γ => (s (γ 0))⁻¹ * s (γ 1) = (s' (γ 0))⁻¹ * s' (γ 1)) (by
      rintro (_ | _) γ hγ
      · have hj : JoinedIn (S \ A.1)ᶜ (γ 0) (γ 1) := JoinedIn.of_path γ (fun t _ _ => hγ (mem_range_self t)) zero_le_one
        rw [hs.2 _ _ hj, hs'.2 _ _ hj]
      · have hj : JoinedIn A.1ᶜ (γ 0) (γ 1) := JoinedIn.of_path γ (fun t _ _ => hγ (mem_range_self t)) zero_le_one
        rw [hs.1 _ _ hj, hs'.1 _ _ hj]; simp) (by
      intro γ a b c _ h1 h2
      have e1 : (sub γ a b) 1 = (sub γ b c) 0 := by simp [sub_apply]
      have e2 : (sub γ a c) 0 = (sub γ a b) 0 := by simp [sub_apply]
      have e3 : (sub γ a c) 1 = (sub γ b c) 1 := by simp [sub_apply]
      rw [e2, e3]
      rw [e1] at h1
      have k : ∀ u v w : ℤˣ, u⁻¹ * w = (u⁻¹ * v) * (v⁻¹ * w) := fun u v w => by group
      rw [k _ (s ((sub γ b c) 0)), h1, h2, ← k]) ⟨p, p.continuous⟩ (fun x _ => mem_iUnion.mpr (by
      by_cases hx : x ∈ A.1
      · exact ⟨false, fun h' => h'.2 hx⟩
      · exact ⟨true, hx⟩))
  change (s (p 0))⁻¹ * s (p 1) = (s' (p 0))⁻¹ * s' (p 1) at key
  rw [p.source, p.target] at key
  exact u5 _ _ _ _ key
theorem visits (γ : C(I, E)) (A : Wl S) : (∀ t, γ t ∉ A.1) ∨ ∃ t1 t2, γ t1 ∈ A.1 ∧ γ t2 ∈ A.1 ∧ (∀ t < t1, γ t ∉ A.1) ∧
    ∀ t, t2 < t → γ t ∉ A.1 := by
  by_cases hne : ∃ t, γ t ∈ A.1
  · right
    have hc : IsCompact (γ ⁻¹' A.1) := ((h.wl_cl A).preimage γ.continuous).isCompact
    obtain ⟨t1, h1, h2⟩ := hc.exists_isLeast hne
    obtain ⟨t2, h3, h4⟩ := hc.exists_isGreatest hne
    exact ⟨t1, t2, h1, h3, fun t ht h' => absurd (h2 h') (not_le.mpr ht), fun t ht h' => absurd (h4 h') (not_le.mpr ht)⟩
  · push Not at hne; exact Or.inl hne
theorem nest [PathConnectedSpace E] {ς : Wl S → E → ℤˣ} (hς : ∀ A, Sd D S A (ς A)) {A A' : Wl S} (hne : A ≠ A') {b x y : E}
    (hb : b ∈ A'.1) (hxy : ς A x = ς A y) (hxb : ς A x ≠ ς A b) :
    ς A' x = ς A' y := by
  obtain ⟨p⟩ := PathConnectedSpace.joined x y
  let γ : C(I, E) := ⟨p, p.continuous⟩
  have g0 : γ 0 = x := p.source
  have g1 : γ 1 = y := p.target
  have hdis : ∀ z ∈ A'.1, z ∉ A.1 := fun z h1 h2 => hne (wl_eq h2 h1)
  have hav : ∀ z, ς A z = ς A x → z ∉ A'.1 := by
    intro z hz hz'
    have := (hς A).1 z b ((wl_jn A' hz' hb).mono hdis)
    exact hxb (hz.symm.trans this)
  rcases h.visits γ A with hv | ⟨t1, t2, a1, a2, a3, a4⟩
  · refine (hς A').1 x y ?_
    rw [← g0, ← g1]
    refine JoinedIn.of_path γ (fun t _ _ => hav _ ?_) zero_le_one
    rw [← g0]
    exact ((hς A).1 _ _ (JoinedIn.of_path γ (fun s _ _ => hv s) t.2.1)).symm
  · refine (hς A').1 x y ?_
    have h1 : JoinedIn A'.1ᶜ (γ 0) (γ t1) := JoinedIn.of_path γ (fun t _ ht => by
      rcases eq_or_lt_of_le ht with rfl | ht
      · exact fun h' => hdis _ h' a1
      · refine hav _ ?_
        rw [← g0]
        exact ((hς A).1 _ _ (JoinedIn.of_path γ (fun s _ hs => a3 s (lt_of_le_of_lt hs ht)) t.2.1)).symm) t1.2.1
    have h2 : JoinedIn A'.1ᶜ (γ t1) (γ t2) := (wl_jn A a1 a2).mono fun z hz h' => hdis z h' hz
    have h3 : JoinedIn A'.1ᶜ (γ t2) (γ 1) := JoinedIn.of_path γ (fun t ht _ => by
      rcases eq_or_lt_of_le ht with rfl | ht
      · exact fun h' => hdis _ h' a2
      · refine hav _ ?_
        rw [hxy, ← g1]
        exact (hς A).1 _ _ (JoinedIn.of_path γ (fun s hs _ => a4 s (lt_of_lt_of_le ht hs)) t.2.2)) t2.2.2
    rw [← g0, ← g1]; exact h1.trans (h2.trans h3)
theorem fin_hit (γ : C(I, E)) : ∃ F : Finset (Wl S), ∀ t, ∀ A : Wl S, γ t ∈ A.1 → A ∈ F := by
  classical
  have hc : IsCompact (γ ⁻¹' S) := (h.clS.preimage γ.continuous).isCompact
  have h1 : ∀ t ∈ γ ⁻¹' S, ∃ Q ∈ 𝓝 t, ∀ s ∈ Q, ∀ A : Wl S, γ s ∈ A.1 → γ t ∈ A.1 := by
    intro t ht
    have := (h.rest_cl (wl (γ t) ht)).isOpen_compl.preimage γ.continuous
    refine ⟨_, this.mem_nhds fun h' => h'.2 (wl_mem _ _), fun s hs A hA => ?_⟩
    have h2 : γ s ∈ (wl (γ t) ht).1 := by_contra fun h' => hs ⟨wl_sub A hA, h'⟩
    rw [← wl_eq h2 hA]; exact wl_mem _ _
  choose! Q hQ hQ2 using h1
  obtain ⟨F, hF, hFc⟩ := hc.elim_nhds_subcover Q hQ
  refine ⟨F.attach.image fun t => wl (γ t.1) (hF t.1 t.2), fun t A hA => ?_⟩
  obtain ⟨s, hs, hts⟩ := mem_iUnion₂.mp (hFc (wl_sub A hA : γ t ∈ S))
  refine Finset.mem_image.mpr ⟨⟨s, hs⟩, Finset.mem_attach _ _, ?_⟩
  exact wl_eq (wl_mem _ _) (hQ2 s (hF s hs) t hts A hA)
theorem leave (γ : C(I, E)) {A : Wl S} {t : I} (ht : γ t ∈ A.1) (ht1 : t < 1) (hl : ∀ s, t < s → γ s ∉ A.1) :
    ∃ t', t < t' ∧ ∀ s, t < s → s ≤ t' → γ s ∉ S := by
  have hO := (h.rest_cl A).isOpen_compl.preimage γ.continuous
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp hO t fun h' => h'.2 ht
  have h1 : (t : ℝ) < 1 := ht1
  have hm : 0 < min (ε / 2) (1 - (t : ℝ)) := lt_min (by positivity) (by linarith)
  refine ⟨⟨t + min (ε / 2) (1 - t), by linarith [t.2.1], by linarith [min_le_right (ε / 2) (1 - (t : ℝ))]⟩, ?_, ?_⟩
  · change (t : ℝ) < t + min (ε / 2) (1 - t)
    linarith
  · intro s hs hs' hS
    refine hb (show s ∈ ball t ε from ?_) ⟨hS, hl s hs⟩
    have h2 : (t : ℝ) < s := hs
    have h3 : (s : ℝ) ≤ t + min (ε / 2) (1 - t) := hs'
    rw [mem_ball, Subtype.dist_eq, Real.dist_eq, abs_of_pos (by linarith)]
    linarith [min_le_left (ε / 2) (1 - (t : ℝ))]
theorem join {ς : Wl S → E → ℤˣ} (hς : ∀ A, Sd D S A (ς A)) : ∀ (n : ℕ) (γ : C(I, E)) (F : Finset (Wl S)), F.card ≤ n →
    (∀ t, ∀ A : Wl S, γ t ∈ A.1 → A ∈ F) → γ 0 ∉ S → γ 1 ∉ S → (∀ A, ς A (γ 0) = ς A (γ 1)) → ∀ c, γ 0 ∈ D c →
    JoinedIn (D c) (γ 0) (γ 1) := by
  classical
  intro n
  induction n with
  | zero =>
    intro γ F hF hh h0 h1 _ c hc
    have hF0 : F = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hF)
    have hS : ∀ t, γ t ∉ S := fun t ht => by have := hh t _ (wl_mem _ ht); rw [hF0] at this; simp at this
    exact JoinedIn.of_path γ (fun t _ _ => h.side (JoinedIn.of_path γ (fun s _ _ => hS s) t.2.1) c hc) zero_le_one
  | succ n ih =>
    intro γ F hF hh h0 h1 heq c hc
    have hScomp : IsCompact (γ ⁻¹' S) := (h.clS.preimage γ.continuous).isCompact
    by_cases hne : (γ ⁻¹' S).Nonempty
    swap
    · have hS : ∀ t, γ t ∉ S := fun t ht => hne ⟨t, ht⟩
      exact JoinedIn.of_path γ (fun t _ _ => h.side (JoinedIn.of_path γ (fun s _ _ => hS s) t.2.1) c hc) zero_le_one
    obtain ⟨t1, ht1, hleast⟩ := hScomp.exists_isLeast hne
    let A := wl (γ t1) ht1
    have hb : ∀ t < t1, γ t ∉ S := fun t ht h' => absurd (hleast h') (not_le.mpr ht)
    obtain hv | ⟨-, t2, -, a2, -, a4⟩ := h.visits γ A
    · exact absurd (wl_mem _ _) (hv t1)
    have ht2 : t2 < 1 := lt_of_le_of_ne t2.2.2 fun e => h1 (e ▸ wl_sub A a2)
    obtain ⟨t3, h23, hl⟩ := h.leave γ a2 ht2 a4
    have hSD : ∀ c, S ⊆ D c := fun c => by rw [h.eq]; cases c; exact inter_subset_right; exact inter_subset_left
    have h01 : ∀ t < t1, γ t ∈ D c := fun t ht =>
      h.side (JoinedIn.of_path γ (fun s _ hs => hb s (lt_of_le_of_lt hs ht)) t.2.1) c hc
    have j1 : ∀ {Z : Set E}, (∀ t < t1, γ t ∈ Z) → γ t1 ∈ Z → JoinedIn Z (γ 0) (γ t1) := fun hZ hZ1 =>
      JoinedIn.of_path γ (fun t _ ht => (eq_or_lt_of_le ht).elim (fun e => e ▸ hZ1) (hZ t)) t1.2.1
    have j2 := wl_jn A (wl_mem _ _) a2
    have j3 : ∀ {Z : Set E}, (∀ t, t2 < t → t ≤ t3 → γ t ∈ Z) → γ t2 ∈ Z → JoinedIn Z (γ t2) (γ t3) := fun hZ hZ1 =>
      JoinedIn.of_path γ (fun t ht ht' => (eq_or_lt_of_le ht).elim (fun e => e ▸ hZ1) fun e => hZ t e ht') h23.le
    have hs1 : ∀ B : Wl S, ς B (γ t3) = ς B (γ 0) := by
      intro B
      by_cases hAB : B = A
      · rw [hAB, heq]
        exact (hς A).1 _ _ (JoinedIn.of_path γ (fun t ht _ => a4 t (lt_of_lt_of_le h23 ht)) t3.2.2)
      · have hd : ∀ z ∈ A.1, z ∉ B.1 := fun z h1 h2 => hAB (wl_eq h2 h1)
        refine ((hς B).1 _ _ ?_).symm
        exact (j1 (Z := B.1ᶜ) (fun t ht h' => hb t ht (wl_sub B h')) (hd _ (wl_mem _ _))).trans ((j2.mono hd).trans
          (j3 (Z := B.1ᶜ) (fun t ht ht' h' => hl t ht ht' (wl_sub B h')) (hd _ a2)))
    have hc3 : chi D (γ 0) = chi D (γ t3) := by
      refine u4 _ _ _ _ ((hς A).2 (γ 0) (γ t3) ?_) (hs1 A).symm
      have hsb : A.1 ⊆ (S \ A.1)ᶜ := fun z hz h' => h'.2 hz
      exact (j1 (Z := (S \ A.1)ᶜ) (fun t ht h' => hb t ht h'.1) (fun h' => h'.2 (wl_mem _ _))).trans ((j2.mono hsb).trans
        (j3 (Z := (S \ A.1)ᶜ) (fun t ht ht' h' => hl t ht ht' h'.1) fun h' => h'.2 a2))
    have h3S : γ t3 ∉ S := hl t3 h23 le_rfl
    have hDc : γ t3 ∈ D c := by
      have e : ∀ x, x ∉ S → (x ∈ D true ↔ chi D x = 1) := fun x _ => by
        unfold chi; by_cases hx : x ∈ D true
        · simp [hx]
        · simp only [hx, if_false, false_iff]; decide
      cases c
      · refine (h.un _).resolve_left fun h' => h0 ?_
        rw [h.eq]; exact ⟨(e _ h0).mpr (hc3.trans ((e _ h3S).mp h')), hc⟩
      · exact (e _ h3S).mpr (hc3.symm.trans ((e _ h0).mp hc))
    have g1 : JoinedIn (D c) (γ 0) (γ t3) := (j1 h01 (hSD c ht1)).trans (((j2.mono (wl_sub A)).mono (hSD c)).trans
      (j3 (fun t ht ht' => h.side (JoinedIn.of_path γ (fun s hs hs' => hl s (lt_of_lt_of_le ht hs) hs') ht').symm c hDc)
        (hSD c (wl_sub A a2))))
    have hsv : ∀ t : I, ∃ s : I, t3 ≤ s ∧ sub γ t3 1 t = γ s := fun t => by
      obtain ⟨s, e1, e2⟩ := sub_at γ t3 1 t
      refine ⟨s, ?_, by rw [← e1]; simp⟩
      change (t3 : ℝ) ≤ s
      rw [e2, Icc.coe_one]
      nlinarith [t.2.1, t3.2.2]
    have e0 : sub γ t3 1 0 = γ t3 := by rw [sub_z, projIcc_val]
    have e1 : sub γ t3 1 1 = γ 1 := by rw [sub_o]; exact congrArg γ (by simp)
    have g2 := ih (sub γ t3 1) (F.erase A) (by
      rw [Finset.card_erase_of_mem (hh t1 A (wl_mem _ _))]; omega) (fun t B hB => by
      obtain ⟨s, hs, e⟩ := hsv t
      rw [e] at hB
      exact Finset.mem_erase.mpr ⟨fun hAB => a4 s (lt_of_lt_of_le h23 hs) (hAB ▸ hB), hh s B hB⟩)
      (by rw [e0]; exact h3S) (by rw [e1]; exact h1) (fun B => by rw [e0, e1, hs1, heq]) c (by rw [e0]; exact hDc)
    rw [e0, e1] at g2
    exact g1.trans g2
theorem med [PathConnectedSpace E] {ς : Wl S → E → ℤˣ} (hς : ∀ A, Sd D S A (ς A)) {x1 x2 x3 : E} (h1 : x1 ∉ S) (h2 : x2 ∉ S)
    (h3 : x3 ∉ S) : ∃ y ∉ S, ∀ A, ς A y = mj (ς A x1) (ς A x2) (ς A x3) := by
  classical
  obtain ⟨p⟩ := PathConnectedSpace.joined x1 x2
  let γ : C(I, E) := ⟨p, p.continuous⟩
  have g0 : γ 0 = x1 := p.source
  have g1 : γ 1 = x2 := p.target
  obtain ⟨F, hF⟩ := h.fin_hit γ
  let P : Wl S → Prop := fun A => ς A x1 ≠ ς A x2 ∧ ς A x2 = ς A x3
  have hav : ∀ A : Wl S, x1 ∉ A.1 ∧ x2 ∉ A.1 ∧ x3 ∉ A.1 := fun A =>
    ⟨fun h' => h1 (wl_sub A h'), fun h' => h2 (wl_sub A h'), fun h' => h3 (wl_sub A h')⟩
  let Z : Set I := ⋃ A ∈ F.filter P, γ ⁻¹' A.1
  have hZ : IsCompact Z := ((F.filter P).finite_toSet.isClosed_biUnion fun A _ =>
    (h.wl_cl A).preimage γ.continuous).isCompact
  have hZm : ∀ t A, P A → γ t ∈ A.1 → t ∈ Z := fun t A hA ht =>
    mem_iUnion₂.mpr ⟨A, Finset.mem_filter.mpr ⟨hF t A ht, hA⟩, ht⟩
  by_cases hne : Z.Nonempty
  · obtain ⟨t, ht, hg⟩ := hZ.exists_isGreatest hne
    obtain ⟨A, hA, htA⟩ := mem_iUnion₂.mp ht
    have hPA : P A := (Finset.mem_filter.mp hA).2
    have hlt : ∀ s, t < s → ∀ B, P B → γ s ∉ B.1 := fun s hs B hB h' => absurd (hg (hZm s B hB h')) (not_le.mpr hs)
    have ht1 : t < 1 := lt_of_le_of_ne t.2.2 fun e => (hav A).2.1 (by rw [← g1, ← e]; exact htA)
    obtain ⟨t', htt, hl⟩ := h.leave γ htA ht1 fun s hs => hlt s hs A hPA
    refine ⟨γ t', hl t' htt le_rfl, fun B => ?_⟩
    by_cases hB : P B
    · have e := (hς B).1 _ _ (JoinedIn.of_path γ (b := 1) (fun s hs _ => hlt s (lt_of_lt_of_le htt hs) B hB) t'.2.2)
      rw [e, g1, mj, if_neg hB.1, hB.2]
    · have hAB : B ≠ A := fun e => hB (e ▸ hPA)
      have hd : γ t ∉ B.1 := fun h' => hAB (wl_eq h' htA)
      have e : ς B (γ t) = ς B (γ t') := (hς B).1 _ _ (JoinedIn.of_path γ (fun s hs hs' =>
        (eq_or_lt_of_le hs).elim (fun e => e ▸ hd) fun hs h' => hl s hs hs' (wl_sub B h')) htt.le)
      rw [← e]
      by_cases h12 : ς B x1 = ς B x2
      · rw [mj, if_pos h12]
        by_contra hc
        exact hPA.1 (h.nest hς hAB htA h12 (Ne.symm hc))
      · have h23 : ς B x2 ≠ ς B x3 := fun h' => hB ⟨h12, h'⟩
        have h13 : ς B x1 = ς B x3 := u3 _ _ _ h23.symm h12
        rw [mj, if_neg h12]
        by_contra hc
        have := h.nest hς hAB htA h13 (fun e => hc (e.symm.trans h13))
        exact hPA.1 (this.trans hPA.2.symm)
  · refine ⟨x1, h1, fun B => ?_⟩
    by_cases h12 : ς B x1 = ς B x2
    · rw [mj, if_pos h12]
    · rw [mj, if_neg h12]
      by_contra h13
      have hB : P B := ⟨h12, u3 _ _ _ (Ne.symm h13) (Ne.symm h12) ▸ rfl⟩
      refine h12 ?_
      rw [← g0, ← g1]
      exact (hς B).1 _ _ (JoinedIn.of_path γ (fun s _ _ h' => hne ⟨s, hZm s B hB h'⟩) zero_le_one)
end Cut
end g22
section g23
theorem mj_iff : ∀ y a b c, y = mj a b c ↔ (y = a ∧ y = b) ∨ (y = a ∧ y = c) ∨ (y = b ∧ y = c) := by decide
theorem mj_same : ∀ a b, mj a b b = b := by decide
variable {E : Type} [TopologicalSpace E] {D : Bool → Set E} {S : Set E}
namespace Cut
variable (h : Cut D S) {ς : Wl S → E → ℤˣ} (hς : ∀ A, Sd D S A (ς A))
def Sep (ς : Wl S → E → ℤˣ) (x y : E) : Set (Wl S) := {A | ς A x ≠ ς A y}
include h hς
theorem sep_fin [PathConnectedSpace E] (x y : E) : (Sep ς x y).Finite := by
  obtain ⟨p⟩ := PathConnectedSpace.joined x y
  obtain ⟨F, hF⟩ := h.fin_hit ⟨p, p.continuous⟩
  refine F.finite_toSet.subset fun A hA => ?_
  by_contra hAF
  refine hA ((hς A).1 x y ⟨p, fun t ht => hAF (hF t A ht)⟩)
theorem cnt [PathConnectedSpace E] {x x' y z : E}
    (h1 : (Sep ς x y).ncard = (Sep ς x' y).ncard) (h2 : (Sep ς x z).ncard = (Sep ς x' z).ncard) (A : Wl S) :
    mj (ς A x) (ς A y) (ς A z) = mj (ς A x') (ς A y) (ς A z) := by
  classical
  let J : E → Set (Wl S) := fun u => {A | A ∈ Sep ς y z ∧ ς A u = ς A y}
  have hJf : ∀ u, (J u).Finite := fun u => (h.sep_fin hς y z).subset fun A hA => hA.1
  have hcard : ∀ u, 2 * (J u).ncard + (Sep ς u y).ncard = (Sep ς u z).ncard + (Sep ς y z).ncard := by
    intro u
    let R : Set (Wl S) := {A | ς A y = ς A z ∧ ς A u ≠ ς A y}
    have hRf : R.Finite := (h.sep_fin hς u y).subset fun A hA => hA.2
    have e1 : Sep ς u z = J u ∪ R := by
      ext A
      constructor
      · intro hA
        by_cases hyz : ς A y = ς A z
        · exact Or.inr ⟨hyz, fun e => hA (e.trans hyz)⟩
        · exact Or.inl ⟨hyz, u3 _ _ _ hyz hA⟩
      · rintro (⟨a, b⟩ | ⟨a, b⟩)
        · exact fun e => a (b.symm.trans e)
        · exact fun e => b (e.trans a.symm)
    have e2 : Sep ς u y = (Sep ς y z \ J u) ∪ R := by
      ext A
      constructor
      · intro hA
        by_cases hyz : ς A y = ς A z
        · exact Or.inr ⟨hyz, hA⟩
        · exact Or.inl ⟨hyz, fun hJ => hA hJ.2⟩
      · rintro (⟨a, b⟩ | ⟨a, b⟩)
        · exact fun e => b ⟨a, e⟩
        · exact b
    have c1 : (Sep ς u z).ncard = (J u).ncard + R.ncard := by
      rw [e1]; exact Set.ncard_union_eq (Set.disjoint_left.mpr fun A a b => a.1 b.1) (hJf u) hRf
    have c2 : (Sep ς u y).ncard = (Sep ς y z \ J u).ncard + R.ncard := by
      rw [e2]; exact Set.ncard_union_eq (Set.disjoint_left.mpr fun A a b => a.1 b.1)
        ((h.sep_fin hς y z).subset sdiff_subset) hRf
    have c3 := Set.ncard_sdiff_add_ncard_of_subset (fun A hA => hA.1 : J u ⊆ Sep ς y z) (h.sep_fin hς y z)
    omega
  have hJe : (J x).ncard = (J x').ncard := by have := hcard x; have := hcard x'; omega
  have hJ : J x = J x' := by
    by_cases hs : J x ⊆ J x'
    · exact Set.eq_of_subset_of_ncard_le hs hJe.ge (hJf x')
    · refine (Set.eq_of_subset_of_ncard_le (fun A' hA' => ?_) hJe.le (hJf x)).symm
      obtain ⟨A, hA, hA2⟩ := not_subset.mp hs
      by_contra hc
      have q1 : ς A x' ≠ ς A y := fun e => hA2 ⟨hA.1, e⟩
      have q2 : ς A' x ≠ ς A' y := fun e => hc ⟨hA'.1, e⟩
      have hne : A ≠ A' := fun e => hc (e ▸ hA)
      obtain ⟨b, hb⟩ : A'.1.Nonempty := by
        obtain ⟨_, a, ha, rfl⟩ := A'; exact ⟨a, JoinedIn.refl ha⟩
      by_cases hb' : ς A b = ς A y
      · have e1 : ς A z = ς A x' := u3 _ _ _ q1 (Ne.symm hA.1) |>.symm ▸ rfl
        have := h.nest hς hne hb e1 (fun e => hA.1 (hb'.symm.trans e.symm))
        exact hA'.1 (this.trans hA'.2).symm
      · exact q2 (h.nest hς hne hb hA.2 (fun e => hb' (e.symm.trans hA.2)))
  by_cases hyz : ς A y = ς A z
  · rw [← hyz, mj_same, mj_same]
  · have hiff : ς A x = ς A y ↔ ς A x' = ς A y := by
      have : A ∈ J x ↔ A ∈ J x' := by rw [hJ]
      exact ⟨fun e => (this.mp ⟨hyz, e⟩).2, fun e => (this.mpr ⟨hyz, e⟩).2⟩
    by_cases e : ς A x = ς A y
    · rw [mj, mj, if_pos e, if_pos (hiff.mp e), e, hiff.mp e]
    · rw [mj, mj, if_neg e, if_neg fun e' => e (hiff.mpr e')]
omit hς in
theorem equiv [PathConnectedSpace E] (hς : ∀ A, Sd D S A (ς A)) (f : E ≃ₜ E) (hf : ∀ c z, f z ∈ D c ↔ z ∈ D c) :
    ∃ T : Wl S → Wl S, Function.Bijective T ∧ ∀ A x y, ς A x = ς A y ↔ ς (T A) (f x) = ς (T A) (f y) := by
  have hfS : ∀ z, f z ∈ S ↔ z ∈ S := fun z => by rw [h.eq]; exact and_congr (hf _ _) (hf _ _)
  have him : ∀ {f : E ≃ₜ E}, (∀ z, f z ∈ S ↔ z ∈ S) → ∀ A : Wl S, ∃ a ∈ S, f '' A.1 = {y | JoinedIn S a y} := by
    rintro f hfS ⟨_, a, ha, rfl⟩
    refine ⟨f a, (hfS a).mpr ha, Set.ext fun y => ⟨?_, fun hy => ?_⟩⟩
    · rintro ⟨z, ⟨p, hp⟩, rfl⟩
      exact ⟨p.map f.continuous, fun t => (hfS _).mpr (hp t)⟩
    · obtain ⟨p, hp⟩ := hy
      refine ⟨f.symm y, ⟨(p.map f.symm.continuous).cast (f.symm_apply_apply a).symm rfl, fun t => ?_⟩, f.apply_symm_apply y⟩
      have : f (f.symm (p t)) ∈ S := by rw [f.apply_symm_apply]; exact hp t
      exact (hfS _).mp this
  have hfS' : ∀ z, f.symm z ∈ S ↔ z ∈ S := fun z => by rw [← hfS, f.apply_symm_apply]
  let T : Wl S → Wl S := fun A => ⟨f '' A.1, him hfS A⟩
  refine ⟨T, ⟨fun A B e => Subtype.ext (f.injective.image_injective (congrArg Subtype.val e)), fun A =>
    ⟨⟨f.symm '' A.1, him hfS' A⟩, Subtype.ext ?_⟩⟩, fun A x y => ?_⟩
  · change f '' (f.symm '' A.1) = A.1
    rw [image_image]; simp
  · have hj : ∀ {Z Z' : Set E}, (∀ z ∈ Z, f z ∈ Z') → ∀ x y, JoinedIn Z x y → JoinedIn Z' (f x) (f y) :=
      fun hZ x y ⟨p, hp⟩ => ⟨p.map f.continuous, fun t => hZ _ (hp t)⟩
    have hA : ∀ z, f z ∈ (T A).1 → z ∈ A.1 := fun z ⟨w, hw, e⟩ => f.injective e ▸ hw
    have hc : ∀ z, chi D (f z) = chi D z := fun z => by
      unfold chi
      by_cases hz : z ∈ D true
      · rw [if_pos hz, if_pos ((hf _ _).mpr hz)]
      · rw [if_neg hz, if_neg fun h' => hz ((hf _ _).mp h')]
    refine h.sg_uniq (hς A) (s' := fun z => ς (T A) (f z)) ⟨fun x y hxy => (hς (T A)).1 _ _ (hj (Z := A.1ᶜ)
      (Z' := (T A).1ᶜ) (fun z hz h' => hz (hA z h')) x y hxy),
      fun x y hxy => ?_⟩ x y
    rw [← hc x, ← hc y]
    refine (hς (T A)).2 _ _ (hj (Z := (S \ A.1)ᶜ) (Z' := (S \ (T A).1)ᶜ) (fun z hz h' => hz ⟨(hfS z).mp h'.1, fun h'' => h'.2 (mem_image_of_mem _ h'')⟩) x y hxy)
end Cut
theorem stepC [SimplyConnectedSpace E] (h : Cut D S) {G : Type} [Group G] (Γ : Subgroup G) (act : Γ → E ≃ₜ E)
    (hD : ∀ γ c z, act γ z ∈ D c ↔ z ∈ D c) (x : Fin 3 → G → E) (hx : ∀ i g, x i g ∉ S) (r : Fin 4 → G)
    (hr : ∀ (i : Fin 3) (k : Fin 4), k ≠ i.succ → ∀ g, JoinedIn Sᶜ (x i g) (x i (g * r k)))
    (hγ : ∀ (γ : Γ) i g, JoinedIn Sᶜ (act γ (x i g)) (x i (γ * g)))
    (hgen : ∀ k l : Fin 4, k ≠ l → ∀ f : G → ℕ, (∀ (γ : Γ) g, f (γ * g) = f g) → (∀ g, f (g * r k) = f g) →
      (∀ g, f (g * r l) = f g) → ∀ g g', f g = f g') (htop : Subgroup.closure (range r) = ⊤) :
    ∃ y0 c, y0 ∈ D c ∧ ∀ γ : Γ, JoinedIn (D c) y0 (act γ y0) := by
  classical
  choose ς hς using fun A : Wl S => h.exists_sg A
  have hς' : ∀ A, Cut.Sd D S A (ς A) := hς
  have hJ : ∀ {u v}, JoinedIn Sᶜ u v → ∀ A, ς A u = ς A v := fun huv A =>
    (hς A).1 _ _ (huv.mono (compl_subset_compl.mpr (Cut.wl_sub A)))
  have hSe : ∀ {u u' v v'}, (∀ A, ς A u = ς A u') → (∀ A, ς A v = ς A v') → Cut.Sep ς u v = Cut.Sep ς u' v' :=
    fun h1 h2 => Set.ext fun A => by change _ ≠ _ ↔ _ ≠ _; rw [h1, h2]
  have hd : ∀ i j : Fin 3, i ≠ j → ∀ g g', (Cut.Sep ς (x i g) (x j g)).ncard = (Cut.Sep ς (x i g') (x j g')).ncard := by
    intro i j hij
    obtain ⟨l, hl0, hli, hlj⟩ : ∃ l : Fin 4, l ≠ 0 ∧ l ≠ i.succ ∧ l ≠ j.succ := by revert i j; decide
    refine hgen 0 l hl0.symm (fun g => (Cut.Sep ς (x i g) (x j g)).ncard) (fun γ g => ?_) (fun g => ?_) fun g => ?_
    · obtain ⟨T, hT, hTe⟩ := h.equiv hς' (act γ) (hD γ)
      rw [← hSe (hJ (hγ γ i g)) (hJ (hγ γ j g))]
      have : Cut.Sep ς (act γ (x i g)) (act γ (x j g)) = T '' Cut.Sep ς (x i g) (x j g) := by
        ext B
        obtain ⟨A, rfl⟩ := hT.2 B
        rw [hT.1.mem_set_image]; exact not_congr (hTe A _ _).symm
      rw [this, Set.ncard_image_of_injective _ hT.1]
    · exact congrArg Set.ncard (hSe (hJ (hr i 0 (Fin.succ_ne_zero i).symm g)) (hJ (hr j 0 (Fin.succ_ne_zero j).symm g))).symm
    · exact congrArg Set.ncard (hSe (hJ (hr i l hli g)) (hJ (hr j l hlj g))).symm
  let m : G → Wl S → ℤˣ := fun g A => mj (ς A (x 0 g)) (ς A (x 1 g)) (ς A (x 2 g))
  have hsw : ∀ u v, (Cut.Sep ς u v).ncard = (Cut.Sep ς v u).ncard := fun u v => congrArg Set.ncard
    (Set.ext fun A => ne_comm)
  have hm : ∀ g k, m (g * r k) = m g := by
    intro g k
    funext A
    have e : ∀ i : Fin 3, k ≠ i.succ → ∀ A, ς A (x i (g * r k)) = ς A (x i g) := fun i hk A => (hJ (hr i k hk g) A).symm
    by_cases h0 : k = (0 : Fin 3).succ
    · have a1 := e 1 (by rw [h0]; decide)
      have a2 := e 2 (by rw [h0]; decide)
      change mj _ (ς A (x 1 (g * r k))) (ς A (x 2 (g * r k))) = mj _ (ς A (x 1 g)) (ς A (x 2 g))
      rw [a1, a2]
      refine h.cnt hς' ?_ ?_ A
      · rw [← hSe (fun _ => rfl) a1]; exact hd 0 1 (by decide) _ _
      · rw [← hSe (fun _ => rfl) a2]; exact hd 0 2 (by decide) _ _
    by_cases h1 : k = (1 : Fin 3).succ
    · have a1 := e 0 (by rw [h1]; decide)
      have a2 := e 2 (by rw [h1]; decide)
      change mj (ς A (x 0 (g * r k))) _ (ς A (x 2 (g * r k))) = mj (ς A (x 0 g)) _ (ς A (x 2 g))
      rw [a1, a2, mj1, mj1 (ς A (x 0 g))]
      refine h.cnt hς' ?_ ?_ A
      · rw [← hSe (fun _ => rfl) a1]; exact hd 1 0 (by decide) _ _
      · rw [← hSe (fun _ => rfl) a2]; exact hd 1 2 (by decide) _ _
    by_cases h2 : k = (2 : Fin 3).succ
    · have a1 := e 0 (by rw [h2]; decide)
      have a2 := e 1 (by rw [h2]; decide)
      change mj (ς A (x 0 (g * r k))) (ς A (x 1 (g * r k))) _ = mj (ς A (x 0 g)) (ς A (x 1 g)) _
      rw [a1, a2, mj2, mj1, mj2 (ς A (x 0 g)), mj1 (ς A (x 0 g))]
      refine h.cnt hς' ?_ ?_ A
      · rw [← hSe (fun _ => rfl) a1]; exact hd 2 0 (by decide) _ _
      · rw [← hSe (fun _ => rfl) a2]; exact hd 2 1 (by decide) _ _
    change mj (ς A (x 0 (g * r k))) (ς A (x 1 (g * r k))) (ς A (x 2 (g * r k))) = _
    rw [e 0 h0, e 1 h1, e 2 h2]
  have hmc : ∀ g, m g = m 1 := by
    have hrel : ∀ g ∈ Subgroup.closure (range r), ∀ g', m (g' * g) = m g' := by
      intro g hg
      induction hg using Subgroup.closure_induction with
      | mem y hy => obtain ⟨k, rfl⟩ := hy; exact fun g' => hm g' k
      | one => intro g'; rw [mul_one]
      | mul a b _ _ ha hb => intro g'; rw [← mul_assoc, hb, ha]
      | inv a _ ha => intro g'; have := ha (g' * a⁻¹); rw [inv_mul_cancel_right] at this; exact this.symm
    intro g
    have := hrel g (htop ▸ Subgroup.mem_top g) 1
    rwa [one_mul] at this
  obtain ⟨y0, hy0, hmed⟩ := h.med hς' (hx 0 1) (hx 1 1) (hx 2 1)
  obtain ⟨c, hc⟩ : ∃ c, y0 ∈ D c := (h.un y0).elim (fun h => ⟨_, h⟩) fun h => ⟨_, h⟩
  refine ⟨y0, c, hc, fun γ => ?_⟩
  have hSγ : act γ y0 ∉ S := fun h' => hy0 (by
    rw [h.eq] at h' ⊢; exact ⟨(hD γ _ _).mp h'.1, (hD γ _ _).mp h'.2⟩)
  have heq : ∀ A, ς A y0 = ς A (act γ y0) := by
    obtain ⟨T, hT, hTe⟩ := h.equiv hς' (act γ) (hD γ)
    intro B
    obtain ⟨A, rfl⟩ := hT.2 B
    have h1 : ς (T A) (act γ y0) = m (γ * 1) (T A) := by
      rw [show m (γ * 1) (T A) = mj (ς (T A) (act γ (x 0 1))) (ς (T A) (act γ (x 1 1))) (ς (T A) (act γ (x 2 1))) by
        rw [hJ (hγ γ 0 1), hJ (hγ γ 1 1), hJ (hγ γ 2 1)], mj_iff, ← hTe, ← hTe, ← hTe, ← mj_iff]
      exact hmed A
    rw [h1, hmc, hmed]
  obtain ⟨p⟩ := PathConnectedSpace.joined y0 (act γ y0)
  obtain ⟨F, hF⟩ := h.fin_hit ⟨p, p.continuous⟩
  have := h.join hς' F.card ⟨p, p.continuous⟩ F le_rfl hF (by change p 0 ∉ S; rw [p.source]; exact hy0)
    (by change p 1 ∉ S; rw [p.target]; exact hSγ) (fun A => by
      change ς A (p 0) = ς A (p 1); rw [p.source, p.target]; exact heq A) c (by change p 0 ∈ D c; rw [p.source]; exact hc)
  change JoinedIn (D c) (p 0) (p 1) at this
  rwa [p.source, p.target] at this
end g23
end Tr
end
end
section
open Set Topology unitInterval Metric OMA.S_mo_66795
noncomputable section
namespace Tr
section g25
variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] {B V W S : Set M}
omit [T2Space M] [CompactSpace M] in
theorem exists_rho (hVW : V ∪ W = univ) (hVWS : V ∩ W = S) (hVc : IsClosed V) (hWc : IsClosed W)
    {rV : C(I × ↥V, ↥V)} (hrV : Rt V S rV) {rW : C(I × ↥W, ↥W)} (hrW : Rt W S rW) :
    ∃ (ρ : C(M, M)) (O : Set M), IsOpen O ∧ S ⊆ O ∧ (∀ x ∈ S, ρ x = x) ∧ ∀ x ∈ O, ρ x ∈ S := by
  let C : Bool → Set M := fun c => bif c then V else W
  have hSV : S ⊆ V := fun x hx => (hVWS.symm.subset hx).1
  have hSW : S ⊆ W := fun x hx => (hVWS.symm.subset hx).2
  obtain ⟨ρ, hρ⟩ := glueFin C (by rintro (_ | _); exact hWc; exact hVc) (fun x => by
      rcases (hVW.symm.subset (mem_univ x) : x ∈ V ∪ W) with h | h
      · exact ⟨true, h⟩
      · exact ⟨false, h⟩) (fun c => match c with
      | false => ⟨fun x : ↥(C false) => (rW (1, ⟨x.1, x.2⟩)).1, by fun_prop⟩
      | true => ⟨fun x : ↥(C true) => (rV (1, ⟨x.1, x.2⟩)).1, by fun_prop⟩) (by
      have key : ∀ x (h1 : x ∈ W) (h2 : x ∈ V), (rW (1, ⟨x, h1⟩)).1 = (rV (1, ⟨x, h2⟩)).1 := fun x h1 h2 => by
        have hs : x ∈ S := hVWS.subset ⟨h2, h1⟩
        rw [hrV.rS _ ⟨x, h2⟩ hs, hrW.rS _ ⟨x, h1⟩ hs]
      rintro (_ | _) (_ | _) x h1 h2
      · rfl
      · exact key x h1 h2
      · exact (key x h2 h1).symm
      · rfl)
  have r1 : ∀ x (h : x ∈ V), ρ x = (rV (1, ⟨x, h⟩)).1 := fun x h => hρ true x h
  have r2 : ∀ x (h : x ∈ W), ρ x = (rW (1, ⟨x, h⟩)).1 := fun x h => hρ false x h
  obtain ⟨OV, hOV, hSV', hOV2⟩ := hrV.nb 1 one_pos
  obtain ⟨OW, hOW, hSW', hOW2⟩ := hrW.nb 1 one_pos
  refine ⟨ρ, OV ∩ OW, hOV.inter hOW, subset_inter hSV' hSW', fun x hx => ?_, fun x hx => ?_⟩
  · rw [r1 x (hSV hx)]; exact congrArg Subtype.val (hrV.rS 1 ⟨x, hSV hx⟩ hx)
  · rcases (hVW.symm.subset (mem_univ x) : x ∈ V ∪ W) with h | h
    · rw [r1 x h]; exact hOV2 _ hx.1
    · rw [r2 x h]; exact hOW2 _ hx.2
structure Hv (M : Type) [TopologicalSpace M] (B : Set M) (E : Type) [TopologicalSpace E] {G : Type} [Group G]
    (Γ : Subgroup G) (act : Γ →* (E ≃ₜ E)) (q : Bool → C(E, M)) (x : Fin 3 → G → E) (r : Fin 4 → G) : Prop where
  inv : ∀ c γ z, q c (act γ z) = q c z
  op : ∀ c, IsOpenMap (q c)
  loc : ∀ c z, ∃ Z, IsOpen Z ∧ z ∈ Z ∧ InjOn (q c) Z
  dis : Disjoint (range (q false)) (range (q true))
  dn : ∀ O : Set M, IsOpen O → O.Nonempty → ∃ y ∈ O, y ∈ range (q false) ∪ range (q true)
  bd : ∀ c i (k : Fin 4), k ≠ i.succ → ∀ g, JoinedIn (q c ⁻¹' B) (x i g) (x i (g * r k))
  bg : ∀ c γ i g, JoinedIn (q c ⁻¹' B) (act γ (x i g)) (x i (γ * g))
  gen : ∀ k l : Fin 4, k ≠ l → ∀ f : G → ℕ, (∀ (γ : Γ) g, f (γ * g) = f g) → (∀ g, f (g * r k) = f g) →
      (∀ g, f (g * r l) = f g) → ∀ g g', f g = f g'
  top : Subgroup.closure (range r) = ⊤
variable {E : Type} [TopologicalSpace E] [SimplyConnectedSpace E]
theorem R_act {N F : Type} [TopologicalSpace N] [CommGroup F] {R : C(I, N) → F} (hR : IsTr univ R) (p : C(E, N))
    {a : E ≃ₜ E} (hp : ∀ z, p (a z) = p z) (π π' : C(I, E)) (h : π 1 = a (π 0)) (h' : π' 1 = a (π' 0)) :
    R (p.comp π) = R (p.comp π') := by
  obtain ⟨θ, hθ⟩ := exists_potential (hR.comp p) fun γ _ h01 => (hR.comp p).of_null (null_sc γ h01)
  obtain ⟨δ⟩ := PathConnectedSpace.joined (π 0) (π' 0)
  have h1 := hθ ⟨δ, δ.continuous⟩ (subset_univ _)
  have h2 := hθ ((a : C(E, E)).comp ⟨δ, δ.continuous⟩) (subset_univ _)
  have e : p.comp ((a : C(E, E)).comp ⟨δ, δ.continuous⟩) = p.comp ⟨δ, δ.continuous⟩ := by ext t; exact hp _
  rw [e, h1] at h2
  change (θ (δ 0))⁻¹ * θ (δ 1) = (θ (a (δ 0)))⁻¹ * θ (a (δ 1)) at h2
  rw [δ.source, δ.target, ← h, ← h'] at h2
  rw [hθ π (subset_univ _), hθ π' (subset_univ _)]
  have h3 : θ (π' 0) = θ (π 0) * ((θ (π 1))⁻¹ * θ (π' 1)) := by rw [← h2]; group
  rw [h3, mul_inv, mul_inv, inv_inv, mul_comm (θ (π 1)), mul_assoc, mul_assoc, mul_comm (θ (π 1)), ← mul_assoc _ (θ (π' 1)),
    inv_mul_cancel, one_mul]
variable {G : Type} [Group G] {Γ : Subgroup G} {act : Γ →* (E ≃ₜ E)} {q : Bool → C(E, M)} {x : Fin 3 → G → E}
  {r : Fin 4 → G}
omit [T2Space M] [CompactSpace M] in
theorem region {Q : Set M} {p : C(E, M)} (hp : ∀ γ z, p (act γ z) = p z)
    (hDc : ∀ γ : C(I, ↥Q), γ 0 = γ 1 → NullIn (range p) (⟨fun t => (γ t).1, by fun_prop⟩ : C(I, M)) → NullIn univ γ)
    {H : Type} [Group H] {Y : C(I, ↥Q) → H} (hY : IsTr univ Y) {y0 : E}
    (hj : ∀ γ, JoinedIn (p ⁻¹' Q) y0 (act γ y0)) : ∃ χ : Γ →* H, ∀ γ, ∃ (π : C(I, E)) (h : ∀ t, p (π t) ∈ Q),
      π 0 = y0 ∧ π 1 = act γ y0 ∧ χ γ = Y ⟨fun t => ⟨p (π t), h t⟩, by fun_prop⟩ := by
  choose π hπ using hj
  let π' : Γ → C(I, E) := fun γ => ⟨π γ, (π γ).continuous⟩
  let pY : ∀ η : C(I, E), (∀ t, p (η t) ∈ Q) → C(I, ↥Q) := fun η h => ⟨fun t => ⟨p (η t), h t⟩, by fun_prop⟩
  have hu : ∀ (η η' : C(I, E)) (h : ∀ t, p (η t) ∈ Q) (h' : ∀ t, p (η' t) ∈ Q), η 0 = η' 0 → η 1 = η' 1 →
      Y (pY η h) = Y (pY η' h') := by
    intro η η' h h' h0 h1
    have hc : η 1 = rev η' 0 := by rw [rev_zero, h1]
    have hQ : ∀ t, p (cat η (rev η') hc t) ∈ Q := fun t => by
      have : cat η (rev η') hc t ∈ range η ∪ range (rev η') := range_cat η (rev η') hc ▸ mem_range_self t
      rcases this with ⟨s, hs⟩ | hs
      · rw [← hs]; exact h s
      · obtain ⟨s, hs⟩ := range_rev _ hs; rw [← hs]; exact h' s
    obtain ⟨N, -, n1, n2, n3, n4⟩ := null_sc (cat η (rev η') hc) (by rw [cat_zero, cat_one, rev_one, h0])
    have h2 := hY.of_null (hDc (pY _ hQ) (Subtype.ext (congrArg p (by rw [cat_zero, cat_one, rev_one, h0])))
      ⟨p.comp N, by rintro _ ⟨s, rfl⟩; exact ⟨_, rfl⟩, fun t => congrArg p (n1 t), fun t => congrArg p (n2 t),
        fun t => congrArg p (n3 t), fun t => congrArg p (n4 t)⟩)
    have hc' : pY η h 1 = rev (pY η' h') 0 := by rw [rev_zero]; exact Subtype.ext (congrArg p h1)
    have e : pY _ hQ = cat (pY η h) (rev (pY η' h')) hc' := by
      ext t
      change p (cat η (rev η') hc t) = _
      rcases cat_cases η (rev η') hc t with ⟨s, hs, e⟩ | ⟨s, hs, hs', e⟩
      · rcases cat_cases (pY η h) (rev (pY η' h')) hc' t with ⟨s', hs1, e'⟩ | ⟨s', hs1, hs2, e'⟩
        · rw [e, e', show s = s' from Subtype.ext (hs.trans hs1.symm)]; rfl
        · exfalso; linarith [s.2.2]
      · rcases cat_cases (pY η h) (rev (pY η' h')) hc' t with ⟨s', hs1, e'⟩ | ⟨s', hs1, hs2, e'⟩
        · exfalso; linarith [s'.2.2]
        · rw [e, e', show s = s' from Subtype.ext (hs.trans hs1.symm)]; rfl
    rw [e, hY.cat hc' (subset_univ _) (subset_univ _), hY.rev (subset_univ _)] at h2
    exact mul_inv_eq_one.mp h2
  have hπQ : ∀ γ t, p (π' γ t) ∈ Q := fun γ t => hπ γ t
  have p0 : ∀ γ, π' γ 0 = y0 := fun γ => (π γ).source
  have p1 : ∀ γ, π' γ 1 = act γ y0 := fun γ => (π γ).target
  have hmul : ∀ γ γ', Y (pY (π' (γ * γ')) (hπQ _)) = Y (pY (π' γ) (hπQ _)) * Y (pY (π' γ') (hπQ _)) := by
    intro γ γ'
    let η : C(I, E) := (act γ : C(E, E)).comp (π' γ')
    have hη : ∀ t, p (η t) = p (π' γ' t) := fun t => hp γ _
    have hηQ : ∀ t, p (η t) ∈ Q := fun t => by rw [hη]; exact hπQ γ' t
    have hc : π' γ 1 = η 0 := by rw [p1]; change _ = act γ (π' γ' 0); rw [p0]
    have hQ : ∀ t, p (cat (π' γ) η hc t) ∈ Q := fun t => by
      have : cat (π' γ) η hc t ∈ range (π' γ) ∪ range η := range_cat (π' γ) η hc ▸ mem_range_self t
      rcases this with ⟨s, hs⟩ | ⟨s, hs⟩ <;> rw [← hs]
      · exact hπQ γ s
      · exact hηQ s
    rw [hu (π' (γ * γ')) (cat (π' γ) η hc) (hπQ _) hQ (by rw [cat_zero, p0, p0]) (by
      rw [cat_one, p1, map_mul]; change act γ (act γ' y0) = act γ (π' γ' 1); rw [p1])]
    have hc' : pY (π' γ) (hπQ γ) 1 = pY (π' γ') (hπQ γ') 0 := Subtype.ext (by
      change p (π' γ 1) = p (π' γ' 0); rw [hc, hη])
    have e : pY _ hQ = cat (pY (π' γ) (hπQ γ)) (pY (π' γ') (hπQ γ')) hc' := by
      ext t
      change p (cat (π' γ) η hc t) = _
      rcases cat_cases (π' γ) η hc t with ⟨s, hs, e⟩ | ⟨s, hs, hs', e⟩
      · rcases cat_cases _ _ hc' t with ⟨s', hs1, e'⟩ | ⟨s', hs1, hs2, e'⟩
        · rw [e, e', show s = s' from Subtype.ext (hs.trans hs1.symm)]; rfl
        · exfalso; linarith [s.2.2]
      · rcases cat_cases _ _ hc' t with ⟨s', hs1, e'⟩ | ⟨s', hs1, hs2, e'⟩
        · exfalso; linarith [s'.2.2]
        · rw [e, e', show s = s' from Subtype.ext (hs.trans hs1.symm)]; exact hη s'
    rw [e, hY.cat hc' (subset_univ _) (subset_univ _)]
  exact ⟨MonoidHom.mk' (fun γ => Y (pY (π' γ) (hπQ γ))) hmul, fun γ => ⟨π' γ, hπQ γ, p0 γ, p1 γ, rfl⟩⟩
theorem prep' {H0 : Type} [Group H0] {τ0 : C(I, ↥B) → H0} (hBc : IsClosed B) (hCB : CompressionBody B V S)
    (hSc : IsCompact S) (hτ0 : IsTr univ τ0)
    (hPB : ∀ x : ↥B, ∃ P : PCh ↥B τ0, x ∈ range P.p ∧ IsClosed (range P.p)) : ∃ (hSV : S ⊆ V), (∃ r, Rt V S r) ∧ TLf B V ∧
      ∀ (H : Type) [Group H] (Y : C(I, ↥V) → H), IsTr univ Y → (∀ (L : C(I, ↥S)), L 0 = L 1 →
        Y ⟨fun t => ⟨(L t).1, hSV (L t).2⟩, by fun_prop⟩ = 1) → ∀ (γ : C(I, ↥B)) (h : ∀ t, (γ t).1 ∈ V),
        γ 0 = γ 1 → Y (inV γ h) = 1 := by
  obtain ⟨Sg, _, _, _, k, b, hSV, g, H, K1, _, τ, -, -, -, -, -, -, -, -, -, h1, h2, h3⟩ := prep hBc hCB hSc hτ0 hPB
  exact ⟨hSV, h1, h2, h3⟩
end g25
section g26
variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] {B V W S : Set M}
theorem CB_cl (hBc : IsClosed B) (hCB : CompressionBody B V S) : IsClosed V := by
  obtain ⟨-, hclo, P, F, hSt, k, h, h1, -, -, -, hV, -⟩ := hCB
  have : CompactSpace (Ball 3) := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have hP : IsClosed P := by
    rcases hSt with ⟨-, e, he, rfl, -⟩ | ⟨-, e, he, -, rfl, -⟩
    · exact (isCompact_range he.continuous).isClosed
    · have hNc : IsClosed (B ∩ V) := by
        have : B ∩ V = Subtype.val '' ((Subtype.val : ↥B → M) ⁻¹' V) := by rw [Subtype.image_preimage_coe]
        rw [this]; exact hBc.isClosedMap_subtype_val _ hclo.1
      have : CompactSpace ↥(B ∩ V) := isCompact_iff_compactSpace.mp hNc.isCompact
      exact (isCompact_range he.continuous).isClosed
  rw [hV]
  exact hP.union (isClosed_iUnion_of_finite fun i => (isCompact_range (h1 i).continuous).isClosed)
theorem IsTr.cdiv {X F : Type} [TopologicalSpace X] [CommGroup F] {T T' : C(I, X) → F} (h : IsTr univ T)
    (h' : IsTr univ T') : IsTr univ fun γ => T γ * (T' γ)⁻¹ := by
  intro Q hQ
  obtain ⟨θ, hθ⟩ := h Q hQ
  obtain ⟨θ', hθ'⟩ := h' Q hQ
  refine ⟨fun a => θ a * (θ' a)⁻¹, fun a b => ?_⟩
  dsimp only
  rw [hθ, hθ']
  simp only [mul_inv, inv_inv]
  exact mul_mul_mul_comm _ _ _ _
variable {E : Type} [TopologicalSpace E] [SimplyConnectedSpace E] {G : Type} [Group G] {Γ : Subgroup G}
  {act : Γ →* (E ≃ₜ E)} {q : Bool → C(E, M)} {x : Fin 3 → G → E} {r : Fin 4 → G}
  {F H : Type} [CommGroup F] [Group H]
theorem caseExt (hVW : V ∪ W = univ) (hVWS : V ∩ W = S) (hVc : IsClosed V) (hWc : IsClosed W)
    (hcl : IsClopen ((Subtype.val : ↥B → M) ⁻¹' V)) {rV : C(I × ↥V, ↥V)} (hrV : Rt V S rV) {rW : C(I × ↥W, ↥W)}
    (hrW : Rt W S rW) (hExt : ExtP V S) (hTL : TLf B W) (hSV : S ⊆ V)
    (hSN : ∀ (H : Type) [Group H] (Y : C(I, ↥V) → H), IsTr univ Y → (∀ (L : C(I, ↥S)), L 0 = L 1 →
        Y ⟨fun t => ⟨(L t).1, hSV (L t).2⟩, by fun_prop⟩ = 1) → ∀ (γ : C(I, ↥B)) (h : ∀ t, (γ t).1 ∈ V),
        γ 0 = γ 1 → Y (inV γ h) = 1) (hv : Hv M B E Γ act q x r) (f : H →* F) (hf : Function.Surjective f)
    {R : C(I, M) → F} (hR : IsTr univ R) {tB : C(I, ↥B) → H} (htB : IsTr univ tB)
    (hft : ∀ γ : C(I, ↥B), f (tB γ) = R ⟨fun t => (γ t).1, by fun_prop⟩)
    (hbd : ∀ c, ∀ d : Γ →* F, (∀ γ, ∀ π : C(I, E), (∀ t, q c (π t) ∈ B) → π 1 = act γ (π 0) → d γ = 1) → d = 1) :
    ∃ c, ∃ χ : Γ →* H, ∀ γ, ∀ π : C(I, E), π 1 = act γ (π 0) → f (χ γ) = R ((q c).comp π) := by
  have hSW : S ⊆ W := fun x hx => (hVWS.symm.subset hx).2
  let vW : C(↥W, M) := ⟨Subtype.val, continuous_subtype_val⟩
  let vV : C(↥V, M) := ⟨Subtype.val, continuous_subtype_val⟩
  let jW : C(↥S, ↥W) := ⟨fun s => ⟨s.1, hSW s.2⟩, by fun_prop⟩
  obtain ⟨Y, hY, hYf, -⟩ := hTL F H f hf (fun γ => R (vW.comp γ)) (hR.comp vW) tB htB fun γ h => hft γ
  obtain ⟨YV, G', j, hj, hYV, hG⟩ := hExt H (fun δ => Y (jW.comp δ)) (hY.comp jW)
  obtain ⟨X', T, -, hX, hT, -, ⟨g, hg⟩⟩ := glu hVW hVWS hVc hWc hrV hrW (U := univ) isOpen_univ isCompact_univ
    (subset_univ _) hYV hY (θ := G') (jV := j) (jW := jW) hj (fun _ => rfl) (fun δ _ => by rw [hG δ]; group)
  have hTu : IsTr univ T := hT.mono hX
  have hW : ∀ γ : C(I, ↥W), γ 0 = γ 1 → f (T (vW.comp γ)) = R (vW.comp γ) := by
    intro γ h01
    have h1 := hg γ fun t => hX (mem_univ _)
    change T (vW.comp γ) = _ at h1
    rw [h1, map_mul, map_mul, map_inv, h01, mul_comm (f (g (γ 1)))⁻¹, mul_assoc, inv_mul_cancel, mul_one, hYf]
  let p := q false
  have hp : ∀ γ z, p (act γ z) = p z := hv.inv false
  let vU : C(↥(univ : Set M), M) := ⟨Subtype.val, continuous_subtype_val⟩
  have hDc : ∀ γ : C(I, ↥(univ : Set M)), γ 0 = γ 1 → NullIn (range p) (⟨fun t => (γ t).1, by fun_prop⟩ : C(I, M)) →
      NullIn univ γ := fun γ _ h => null_sub (h.mono (subset_univ _))
  obtain ⟨z0⟩ : Nonempty E := ⟨x 0 1⟩
  have hjn : ∀ γ, JoinedIn (p ⁻¹' univ) z0 (act γ z0) := fun γ => by
    rw [preimage_univ, joinedIn_univ]; exact PathConnectedSpace.joined _ _
  obtain ⟨χ, hχ⟩ := region hp hDc (hTu.comp vU) hjn
  obtain ⟨ρ, hρ⟩ := region hp hDc (hR.comp vU) hjn
  have hfT := hTu.hom f
  refine ⟨false, χ, fun γ π hπ => ?_⟩
  have hd : (f.comp χ) * ρ⁻¹ = 1 := by
    refine hbd false _ fun γ π hπB hπ => ?_
    obtain ⟨π1, h1, a0, a1, a2⟩ := hχ γ
    obtain ⟨π2, h2, b0, b1, b2⟩ := hρ γ
    have c1 : f (χ γ) = f (T (p.comp π)) := by
      rw [a2]; exact R_act hfT p (hp γ) π1 π (by rw [a1, a0]) hπ
    have c2 : ρ γ = R (p.comp π) := by rw [b2]; exact R_act hR p (hp γ) π2 π (by rw [b1, b0]) hπ
    change f (χ γ) * (ρ γ)⁻¹ = 1
    rw [c1, c2, mul_inv_eq_one]
    let δ : C(I, ↥B) := ⟨fun t => ⟨p (π t), hπB t⟩, by fun_prop⟩
    have hδ : δ 0 = δ 1 := Subtype.ext (by change p (π 0) = p (π 1); rw [hπ, hp])
    by_cases h0 : (δ 0).1 ∈ V
    · have hδV : ∀ t, (δ t).1 ∈ V := fun t => ((hcl.preimage δ.continuous).eq_univ ⟨0, h0⟩).symm.subset (mem_univ t)
      have := hSN F (fun γ => f (T (vV.comp γ)) * (R (vV.comp γ))⁻¹) ((hfT.comp vV).cdiv (hR.comp vV)) (fun L hL =>
        mul_inv_eq_one.mpr (hW (jW.comp L) (congrArg jW hL))) δ hδV hδ
      exact mul_inv_eq_one.mp this
    · have hδW : ∀ t, (δ t).1 ∈ W := fun t => by
        have h1 := ((hcl.compl.preimage δ.continuous).eq_univ ⟨0, h0⟩).symm.subset (mem_univ t)
        exact (hVW.symm.subset (mem_univ _)).resolve_left h1
      exact hW ⟨fun t => ⟨(δ t).1, hδW t⟩, by fun_prop⟩ (Subtype.ext
        (show (δ 0).1 = (δ 1).1 from congrArg (fun w : ↥B => w.1) hδ))
  obtain ⟨π2, h2, b0, b1, b2⟩ := hρ γ
  have c2 : ρ γ = R (p.comp π) := by rw [b2]; exact R_act hR p (hp γ) π2 π (by rw [b1, b0]) hπ
  have := congrArg (fun d : Γ →* F => d γ) hd
  change f (χ γ) * (ρ γ)⁻¹ = 1 at this
  rw [mul_inv_eq_one.mp this, c2]
omit [T2Space M] [CompactSpace M] [SimplyConnectedSpace E] in
theorem cut_of [LocallyPathConnectedSpace E] (hVW : V ∪ W = univ) (hVWS : V ∩ W = S) (hVc : IsClosed V) (hWc : IsClosed W)
    {ρ : C(M, M)} {O : Set M} (hO : IsOpen O) (hSO : S ⊆ O) (hρ1 : ∀ x ∈ S, ρ x = x) (hρ2 : ∀ x ∈ O, ρ x ∈ S)
    (p : C(E, M)) (hpo : IsOpenMap p) (hpl : ∀ z, ∃ Z, IsOpen Z ∧ z ∈ Z ∧ InjOn p Z) :
    Cut (fun c => p ⁻¹' (bif c then V else W)) (p ⁻¹' S) where
  cl := by rintro (_ | _); exact hWc.preimage p.continuous; exact hVc.preimage p.continuous
  un z := hVW.symm.subset (mem_univ (p z))
  eq := by rw [← hVWS]; rfl
  lc z hz := by
    obtain ⟨Z, hZ, hzZ, hinj⟩ := hpl z
    have hpZ : IsOpen (p '' Z) := hpo Z hZ
    let N1 : Set E := Z ∩ p ⁻¹' (O ∩ ρ ⁻¹' (p '' Z))
    have hN1 : IsOpen N1 := hZ.inter ((hO.inter (hpZ.preimage ρ.continuous)).preimage p.continuous)
    have hzN : z ∈ N1 := ⟨hzZ, hSO hz, by rw [mem_preimage, hρ1 _ hz]; exact ⟨z, hzZ, rfl⟩⟩
    refine ⟨pathComponentIn N1 z, (hN1.pathComponentIn z).mem_nhds (mem_pathComponentIn_self hzN), fun y hy hyS => ?_⟩
    obtain ⟨π, hπ⟩ : JoinedIn N1 z y := hy
    have hyN : y ∈ N1 := π.target ▸ hπ 1
    choose s hs1 hs2 using fun t => (hπ t).2.2
    have hemb : IsOpenEmbedding (Z.domRestrict p) := by
      refine IsOpenEmbedding.of_continuous_injective_isOpenMap (p.continuous.comp continuous_subtype_val)
        (fun a b h => Subtype.ext (hinj a.2 b.2 h)) fun A hA => ?_
      have : Z.domRestrict p '' A = p '' (Subtype.val '' A) := by rw [image_image]; rfl
      rw [this]; exact hpo _ (hZ.isOpenMap_subtype_val A hA)
    have hsc : Continuous fun t => (⟨s t, hs1 t⟩ : ↥Z) := by
      rw [hemb.isInducing.continuous_iff]
      have : Z.domRestrict p ∘ (fun t => (⟨s t, hs1 t⟩ : ↥Z)) = fun t => ρ (p (π t)) := funext hs2
      rw [this]; fun_prop
    refine ⟨⟨⟨s, continuous_subtype_val.comp hsc⟩, ?_, ?_⟩, fun t => ?_⟩
    · exact hinj (hs1 0) hzZ ((hs2 0).trans (by rw [π.source]; exact hρ1 _ hz))
    · exact hinj (hs1 1) hyN.1 ((hs2 1).trans (by rw [π.target]; exact hρ1 _ hyS))
    · change p (s t) ∈ S; rw [hs2]; exact hρ2 _ (hπ t).2.1
end g26
section g27
variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] {B V W S : Set M}
theorem IsTr.cfree {X F : Type} [TopologicalSpace X] [CommGroup F] {R : C(I, X) → F} (h : IsTr univ R)
    (K : C(I × I, X)) (hK : ∀ s, K (s, 0) = K (s, 1)) : R (side₁ K 0) = R (side₁ K 1) := by
  have h1 := h.square K (subset_univ _)
  have h2 : side₂ K 0 = side₂ K 1 := by ext s; exact hK s
  rw [h2, mul_comm] at h1
  exact mul_left_cancel h1
variable {E : Type} [TopologicalSpace E] [SimplyConnectedSpace E] {G : Type} [Group G] {Γ : Subgroup G}
  {act : Γ →* (E ≃ₜ E)} {q : Bool → C(E, M)} {x : Fin 3 → G → E} {r : Fin 4 → G}
  {F H : Type} [CommGroup F] [Group H]
theorem TOP [LocallyPathConnectedSpace E] (hBc : IsClosed B) (hSB : Disjoint S B) (hVW : V ∪ W = univ)
    (hVWS : V ∩ W = S) (hCV : CompressionBody B V S) (hCW : CompressionBody B W S) {H0 : Type} [Group H0]
    {τ0 : C(I, ↥B) → H0} (hτ0 : IsTr univ τ0)
    (hPB : ∀ x : ↥B, ∃ P : PCh ↥B τ0, x ∈ range P.p ∧ IsClosed (range P.p))
    (hirr : ∀ D E, CompressingDisk B V S D → CompressingDisk B W S E → (D ∩ E).Nonempty)
    (hv : Hv M B E Γ act q x r) (f : H →* F) (hf : Function.Surjective f)
    {R : C(I, M) → F} (hR : IsTr univ R) {tB : C(I, ↥B) → H} (htB : IsTr univ tB)
    (hft : ∀ γ : C(I, ↥B), f (tB γ) = R ⟨fun t => (γ t).1, by fun_prop⟩)
    (hbd : ∀ c, ∀ d : Γ →* F, (∀ γ, ∀ π : C(I, E), (∀ t, q c (π t) ∈ B) → π 1 = act γ (π 0) → d γ = 1) → d = 1) :
    ∃ c, ∃ χ : Γ →* H, ∀ γ, ∀ π : C(I, E), π 1 = act γ (π 0) → f (χ γ) = R ((q c).comp π) := by
  have hVc := CB_cl hBc hCV
  have hWc := CB_cl hBc hCW
  have hSc : IsCompact S := hVWS ▸ (hVc.inter hWc).isCompact
  have hWV : W ∪ V = univ := by rw [union_comm]; exact hVW
  have hWVS : W ∩ V = S := by rw [inter_comm]; exact hVWS
  obtain ⟨hSV, ⟨rV, hrV⟩, hTV, hNV⟩ := prep' hBc hCV hSc hτ0 hPB
  obtain ⟨hSW, ⟨rW, hrW⟩, hTW, hNW⟩ := prep' hBc hCW hSc hτ0 hPB
  rcases stepA (X := fun c => range (q c)) hBc hVW hVWS hCV hCW hVc hWc hτ0 hPB hirr (fun c => by
      rw [← image_univ]; exact hv.op c _ isOpen_univ) hv.dis hv.dn with
    h | h | ⟨φ, Hm, c, h0, h1, hB, hL1, hL2⟩
  · exact caseExt hVW hVWS hVc hWc hCV.2.1 hrV hrW h hTW hSV hNV hv f hf hR htB hft hbd
  · exact caseExt hWV hWVS hWc hVc hCW.2.1 hrW hrV h hTV hSW hNW hv f hf hR htB hft hbd
  obtain ⟨ρ, O, hO, hSO, hρ1, hρ2⟩ := exists_rho hVW hVWS hVc hWc hrV hrW
  let p : C(E, M) := (φ.symm : C(M, M)).comp (q c)
  have hp : ∀ γ z, p (act γ z) = p z := fun γ z => congrArg φ.symm (hv.inv c γ z)
  have hpo : IsOpenMap p := φ.symm.isOpenMap.comp (hv.op c)
  have hcut := cut_of hVW hVWS hVc hWc hO hSO hρ1 hρ2 p hpo fun z => by
    obtain ⟨Z, a, b, d⟩ := hv.loc c z
    exact ⟨Z, a, b, fun u hu w hw e => d hu hw (φ.symm.injective e)⟩
  have hpB : ∀ z, q c z ∈ B → p z ∉ S := fun z hz h => by
    have e : φ (q c z) = q c z := (h1 _).symm.trans (hB 1 _ hz)
    have e2 : p z = q c z := by change φ.symm (q c z) = _; rw [φ.symm_apply_eq]; exact e.symm
    exact Set.disjoint_left.mp hSB h (e2 ▸ hz)
  have hsub : q c ⁻¹' B ⊆ (p ⁻¹' S)ᶜ := fun z hz => hpB z hz
  obtain ⟨y0, b, hb, hj⟩ := stepC hcut Γ (fun γ => act γ) (fun γ b z => by
      change p (act γ z) ∈ (bif b then V else W) ↔ p z ∈ (bif b then V else W); rw [hp]) x (fun i g => hpB _ (hv.bd c i 0 (Fin.succ_ne_zero i).symm g).source_mem) r
    (fun i k hk g => (hv.bd c i k hk g).mono hsub) (fun γ i g => (hv.bg c γ i g).mono hsub) hv.gen hv.top
  have hU : range p = φ ⁻¹' range (q c) := by
    ext y
    constructor
    · rintro ⟨z, rfl⟩; exact ⟨z, (φ.apply_symm_apply _).symm⟩
    · rintro ⟨z, hz⟩; exact ⟨z, by change φ.symm (q c z) = y; rw [hz, φ.symm_apply_apply]⟩
  have hUo : IsOpen (range p) := by rw [← image_univ]; exact hpo _ isOpen_univ
  rw [← hU] at hL1 hL2
  have fin : ∀ Q : Set M, TLf B Q → (∀ γ : C(I, ↥Q), γ 0 = γ 1 → NullIn (range p) (⟨fun t => (γ t).1, by fun_prop⟩ : C(I, M)) →
      NullIn univ γ) → (∀ γ, JoinedIn (p ⁻¹' Q) y0 (act γ y0)) →
      ∃ c, ∃ χ : Γ →* H, ∀ γ, ∀ π : C(I, E), π 1 = act γ (π 0) → f (χ γ) = R ((q c).comp π) := by
    intro Q hTL hDc hj
    let vQ : C(↥Q, M) := ⟨Subtype.val, continuous_subtype_val⟩
    obtain ⟨Y, hY, hYf, -⟩ := hTL F H f hf (fun γ => R (vQ.comp γ)) (hR.comp vQ) tB htB fun γ h => hft γ
    obtain ⟨χ, hχ⟩ := region hp hDc hY hj
    refine ⟨c, χ, fun γ π hπ => ?_⟩
    obtain ⟨π1, hQ, a0, a1, a2⟩ := hχ γ
    have hπ1 : π1 1 = act γ (π1 0) := by rw [a1, a0]
    rw [a2, hYf]
    let K : C(I × I, M) := ⟨fun u => Hm (u.1, φ.symm (q c (π1 u.2))), by fun_prop⟩
    have hK := hR.cfree K fun s => by
      change Hm (s, φ.symm (q c (π1 0))) = Hm (s, φ.symm (q c (π1 1))); rw [hπ1, hv.inv]
    have k0 : side₁ K 0 = vQ.comp ⟨fun t => ⟨p (π1 t), hQ t⟩, by fun_prop⟩ := by ext t; exact h0 _
    have k1 : side₁ K 1 = (q c).comp π1 := by
      ext t; exact (h1 _).trans (φ.apply_symm_apply _)
    rw [k0, k1] at hK
    rw [hK]
    exact R_act hR (q c) (hv.inv c γ) π1 π hπ1 hπ
  cases b
  · exact fin W hTW (stepD hWV hWVS hWc hVc hrW hrV hUo hL2 hL1) hj
  · exact fin V hTV (stepD hVW hVWS hVc hWc hrV hrW hUo hL1 hL2) hj
end g27
end Tr
end
end
section
open Set Topology unitInterval Metric
namespace Tr
section u1
theorem tits {B W V : Type} {M : CoxeterMatrix B} [Group W] (cs : CoxeterSystem M W) [AddCommGroup V] [Module ℝ V]
    (L : W →* Module.End ℝ V) {a : B → V} {c : B → B → ℝ} {P : Set V} {f : ℝ} (hf : f * f = f + 1) (f0 : 0 < f)
    (h0 : ∀ i, L (cs.simple i) (a i) = - a i) (h1 : ∀ i j, i ≠ j → L (cs.simple j) (a i) = a i + c i j • a j)
    (hP : ∀ x ∈ P, ∀ y ∈ P, ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → s • x + t • y ∈ P) (hPa : ∀ i, a i ∈ P)
    (hc : ∀ i j, i ≠ j → (M i j = 5 ∧ c i j = f ∧ c j i = f) ∨ (M i j = 2 ∧ c i j = 0) ∨ (2 ≤ c i j ∧ 2 ≤ c j i))
    (w : W) : (∀ i, cs.length w < cs.length (w * cs.simple i) → L w (a i) ∈ P) ∧
      ∀ i j (x y : ℝ), i ≠ j → 2 ≤ c i j → 2 ≤ c j i → cs.length w < cs.length (w * cs.simple j) → 0 ≤ x → x ≤ y →
        L w (x • a i + y • a j) ∈ P := by
  induction' h : cs.length w using Nat.strong_induction_on with n ih generalizing w
  have hs : ∀ (w : W) i v, L w v = L (w * cs.simple i) (L (cs.simple i) v) := fun w i v => by
    rw [← Module.End.mul_apply, ← map_mul]; simp
  have hl : ∀ (w : W) i, ¬ cs.length w < cs.length (w * cs.simple i) →
      cs.length (w * cs.simple i) + 1 = cs.length w := fun w i h => by
    rcases cs.length_mul_simple w i with h1 | h1 <;> omega
  have hr : ∀ (w : W) i, cs.length (w * cs.simple i * cs.simple i) = cs.length w := fun w i => by simp
  have hu : ∀ (w : W) i, cs.length (w * cs.simple i) ≤ cs.length w + 1 := fun w i => by
    rcases cs.length_mul_simple w i with h1 | h1 <;> omega
  subst h
  have A : ∀ i, cs.length w < cs.length (w * cs.simple i) → L w (a i) ∈ P := by
    intro i hi
    by_cases h1w : w = 1
    · subst h1w; simpa using hPa i
    obtain ⟨j, hj⟩ := cs.exists_rightDescent_of_ne_one h1w
    have hj : cs.length (w * cs.simple j) < cs.length w := hj
    have hij : i ≠ j := by rintro rfl; omega
    have e1 := hr w j
    rw [hs w j, h1 i j hij]
    rcases hc i j hij with ⟨m, c1, c2⟩ | ⟨m, c1⟩ | ⟨c1, c2⟩
    · have hm := cs.simple_mul_simple_pow i j
      have hP' : ∀ (w : W) (x y : ℝ), 0 ≤ x → 0 ≤ y → L w (a i) ∈ P → L w (a j) ∈ P → L w (x • a i + y • a j) ∈ P :=
        fun w x y hx hy p q => by rw [map_add, map_smul, map_smul]; exact hP _ p _ q _ _ hx hy
      rw [c1]
      set w1 := w * cs.simple j
      have k1 := (ih _ hj w1 rfl).1
      by_cases l1 : cs.length w1 < cs.length (w1 * cs.simple i)
      · have := hP' w1 1 f zero_le_one f0.le (k1 i l1) (k1 j (by omega))
        rwa [one_smul] at this
      have l1' := hl _ _ l1
      have e2 := hr w1 i
      set w2 := w1 * cs.simple i
      have k2 := (ih _ (by omega) w2 rfl).1
      have r2 : L w1 (a i + f • a j) = L w2 (f • a i + f • a j) := by
        rw [hs w1 i, map_add, map_smul, h0, h1 j i hij.symm, c2]
        congr 1
        rw [smul_add, smul_smul, hf]; module
      rw [r2]
      by_cases l2 : cs.length w2 < cs.length (w2 * cs.simple j)
      · exact hP' w2 f f f0.le f0.le (k2 i (by omega)) (k2 j l2)
      have l2' := hl _ _ l2
      have e3 := hr w2 j
      set w3 := w2 * cs.simple j
      have k3 := (ih _ (by omega) w3 rfl).1
      have r3 : L w2 (f • a i + f • a j) = L w3 (f • a i + (1 : ℝ) • a j) := by
        rw [hs w2 j, map_add, map_smul, map_smul, h0, h1 i j hij, c1]
        congr 1
        rw [smul_add, smul_smul, hf]; module
      rw [r3]
      by_cases l3 : cs.length w3 < cs.length (w3 * cs.simple i)
      · exact hP' w3 f 1 f0.le zero_le_one (k3 i l3) (k3 j (by omega))
      have l3' := hl _ _ l3
      set w4 := w3 * cs.simple i with hw4
      have k4 := (ih _ (by omega) w4 rfl).1
      have r4 : L w3 (f • a i + (1 : ℝ) • a j) = L w4 (a j) := by
        rw [hs w3 i, map_add, map_smul, map_smul, h0, h1 j i hij.symm, c2]
        congr 1
        module
      rw [r4]
      apply k4
      have hh : w * cs.simple i = w4 * cs.simple j * cs.simple i * cs.simple j * cs.simple i * cs.simple j := by
        have hm' : cs.simple i * cs.simple j * cs.simple i * cs.simple j * cs.simple i =
            cs.simple j * cs.simple i * cs.simple j * cs.simple i * cs.simple j := by
          rw [m] at hm
          rw [← mul_inv_eq_one, ← hm]
          simp [pow_succ, mul_assoc]
        have : w = w4 * cs.simple i * cs.simple j * cs.simple i * cs.simple j := by
          simp [hw4, w3, w2, w1]
        rw [this]
        simpa [mul_assoc] using congrArg (w4 * ·) hm'
      have q1 := hu (w4 * cs.simple j) i
      have q2 := hu (w4 * cs.simple j * cs.simple i) j
      have q3 := hu (w4 * cs.simple j * cs.simple i * cs.simple j) i
      have q4 := hu (w4 * cs.simple j * cs.simple i * cs.simple j * cs.simple i) j
      rw [← hh] at q4
      omega
    · rw [c1, zero_smul, add_zero]
      apply (ih _ hj _ rfl).1
      have hm := cs.simple_mul_simple_pow i j
      have q := hu (w * cs.simple j * cs.simple i) j
      have : w * cs.simple j * cs.simple i * cs.simple j = w * cs.simple i := by
        rw [m] at hm
        have : cs.simple j * cs.simple i * cs.simple j = cs.simple i := by
          rw [← mul_left_cancel_iff (a := cs.simple i), cs.simple_mul_simple_self, ← hm]; simp [pow_succ, mul_assoc]
        simpa [mul_assoc] using congrArg (w * ·) this
      rw [this] at q
      rcases cs.length_mul_simple w j with h1 | h1 <;> omega
    · have := (ih _ hj _ rfl).2 i j 1 (c i j) hij c1 c2 (by omega) zero_le_one (by linarith)
      rwa [one_smul] at this
  refine ⟨A, fun i j x y hij c1 c2 hj hx hy => ?_⟩
  by_cases hi : cs.length w < cs.length (w * cs.simple i)
  · rw [map_add, map_smul, map_smul]
    exact hP _ (A i hi) _ (A j hj) _ _ hx (hx.trans hy)
  have hi' := hl _ _ hi
  have := (ih _ (by omega) (w * cs.simple i) rfl).2 j i y (y * c j i - x) hij.symm c2 c1 (by rw [hr]; omega)
    (hx.trans hy) (by nlinarith)
  convert this using 1
  rw [hs w i, map_add, map_smul, map_smul, h0, h1 j i hij.symm]
  congr 1
  module
end u1
end Tr
end
section
open Set Topology unitInterval Metric OMA.S_mo_66795
noncomputable section
namespace Tr
section u2
abbrev V4 := Minkowski
def bf : V4 →ₗ[ℝ] V4 →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ (fun x y => x 1 * y 1 + x 2 * y 2 + x 3 * y 3 - x 0 * y 0)
  (by intros; simp; ring) (by intros; simp; ring) (by intros; simp; ring) (by intros; simp; ring)
theorem bf_d (x y : V4) : bf x y = x 1 * y 1 + x 2 * y 2 + x 3 * y 3 - x 0 * y 0 := rfl
theorem bf_c (x y : V4) : bf x y = bf y x := by rw [bf_d, bf_d]; ring
def rf (a : V4) : Module.End ℝ V4 := LinearMap.id - (2 / bf a a) • (bf.flip a).smulRight a
theorem rf_d (a x : V4) : rf a x = x - (2 / bf a a * bf x a) • a := by
  simp [rf, smul_smul]
theorem rf_b {a : V4} (h : bf a a ≠ 0) (x y : V4) : bf (rf a x) (rf a y) = bf x y := by
  simp only [rf_d, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, bf_c a y]
  field_simp; ring
theorem rf_1 {a : V4} (h : bf a a ≠ 0) : rf a (rf a a) = a ∧ rf a a = -a ∧ rf a * rf a = 1 := by
  have h1 : rf a a = -a := by rw [rf_d, div_mul_cancel₀ _ h]; module
  refine ⟨by rw [h1, map_neg, h1, neg_neg], h1, LinearMap.ext fun x => ?_⟩
  rw [Module.End.mul_apply, rf_d a x, map_sub, map_smul, h1, rf_d]
  simp
theorem rf_5 {a b : V4} {f : ℝ} (ha : bf a a ≠ 0) (hb : bf b b ≠ 0) (h1 : 2 / bf a a * bf b a = -f)
    (h2 : 2 / bf b b * bf a b = -f) (hf : f * f = f + 1) : (rf a * rf b) ^ 5 = 1 := by
  refine LinearMap.ext fun x => ?_
  set p := 2 / bf a a * bf x a with hp
  set q := 2 / bf b b * bf x b with hq
  have k0 : ∀ u v : ℝ, rf a (rf b (x + u • a + v • b)) =
      x + (f * u - f * v - f * q - p) • a + (f * u - v - q) • b := fun u v => by
    have e1 : rf b (x + u • a + v • b) = x + u • a + (f * u - v - q) • b := by
      have : rf b b = -b := (rf_1 hb).2.1
      rw [map_add, map_add, map_smul, map_smul, this, rf_d b x, rf_d b a, h2, ← hq]; module
    have : rf a a = -a := (rf_1 ha).2.1
    rw [e1, map_add, map_add, map_smul, map_smul, this, rf_d a x, rf_d a b, h1, ← hp,
      show f * u - f * v - f * q - p = -u + f * (f * u - v - q) - p by linear_combination (-u) * hf]; module
  have k2 : ∀ u v : ℝ, rf a (rf b (rf a (rf b (x + u • a + v • b)))) =
      x + (-v - (f + 1) * (q + p)) • a + (u - f * v - (f + 1) * q - f * p) • b := fun u v => by
    rw [k0, k0]; congr 2; · congr 1; linear_combination (-(v + q)) * hf
    linear_combination (u - v - q) * hf
  have : x = x + (0 : ℝ) • a + (0 : ℝ) • b := by simp
  simp only [pow_succ, pow_zero, one_mul, Module.End.mul_apply, Module.End.one_apply]
  conv_lhs => rw [this]
  rw [k0, k2, k2]
  conv_rhs => rw [this]
  congr 2
  · congr 1; ring
  · linear_combination (p + q) * hf
theorem rf_2 {a b : V4} (h : bf a b = 0) (ha : bf a a ≠ 0) (hb : bf b b ≠ 0) : (rf a * rf b) ^ 2 = 1 := by
  have h' : bf b a = 0 := by rw [bf_c, h]
  refine LinearMap.ext fun x => ?_
  simp only [pow_two, Module.End.mul_apply, Module.End.one_apply, rf_d, map_sub, map_smul, h, h', mul_zero, div_mul_cancel₀ _ ha, div_mul_cancel₀ _ hb]
  field_simp
  module
def gs : ℝ := (√5)⁻¹
theorem gs_f : 0 < gs ∧ gs * gs = 1 / 5 ∧ 2 / 5 < gs ∧ gs < 1 / 2 := by
  have h : 0 < gs := by unfold gs; positivity
  have h2 : gs * gs = 1 / 5 := by unfold gs; rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
  exact ⟨h, h2, by nlinarith, by nlinarith⟩
def tt : ℝ := √(4 * gs - 1)
theorem tt_f : 0 < tt ∧ tt * tt = 4 * gs - 1 ∧ tt < 1 := by
  have := gs_f
  have h : 0 < tt := Real.sqrt_pos.2 (by linarith)
  have h2 : tt * tt = 4 * gs - 1 := Real.mul_self_sqrt (by linarith)
  exact ⟨h, h2, by nlinarith⟩
def al : Fin 5 → V4 := ![![tt, 1, 1, 1], ![tt, 1, -1, -1], ![tt, -1, 1, -1], ![tt, -1, -1, 1], ![1, -tt, -tt, -tt]]
def be : Fin 3 → V4 := ![![1, -tt, tt, tt], ![1, tt, -tt, tt], ![1, tt, tt, -tt]]
theorem bf_al (i : Fin 5) : bf (al i) (al i) = if i = 4 then 12 * gs - 4 else 4 - 4 * gs := by
  have := tt_f.2.1
  fin_cases i <;> simp [bf_d, al] <;> linarith
theorem bf_al0 (i : Fin 5) : 0 < bf (al i) (al i) := by
  have := gs_f
  rw [bf_al]; split_ifs <;> linarith
theorem bf_aa (i j : Fin 5) (h : i ≠ j) : bf (al i) (al j) = if i = 4 ∨ j = 4 then (if i = 0 ∨ j = 0 then - 4 * tt else 0) else - 4 * gs := by
  have := tt_f.2.1
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | (simp [bf_d, al] <;> linarith)
theorem bf_ab (i : Fin 5) (j : Fin 3) : bf (al i) (be j) = if i = 4 then - 4 * gs else if i.1 = j.1 + 1 then - 4 * tt else 0 := by
  have := tt_f.2.1
  fin_cases i <;> fin_cases j <;> (simp [bf_d, al, be] <;> linarith)
def m5 (i j : Fin 5) : ℕ := if i = j then 1 else if i = 4 ∨ j = 4 then (if i = 0 ∨ j = 0 then 0 else 2) else 5
def M5 : CoxeterMatrix (Fin 5) where
  M := m5
  isSymm := by ext i j; change m5 j i = m5 i j; revert i j; decide
  diagonal := by decide
  off_diagonal := by decide
abbrev c5 := M5.toCoxeterSystem
abbrev s5 := c5.simple
theorem lf5 : M5.IsLiftable (fun i => rf (al i)) := fun i j => by
  change (rf (al i) * rf (al j)) ^ m5 i j = 1
  have h := fun i => (bf_al0 i).ne'
  by_cases hij : i = j
  · subst hij; rw [(rf_1 (h i)).2.2, one_pow]
  have a1 := bf_aa i j hij
  have a2 := bf_aa j i (Ne.symm hij)
  rw [m5, if_neg hij]
  by_cases h1 : i = 4 ∨ j = 4
  · by_cases h2 : i = 0 ∨ j = 0
    · simp [h1, h2]
    rw [if_pos h1, if_neg h2] at a1 ⊢
    exact rf_2 a1 (h i) (h j)
  rw [if_neg h1] at a1 ⊢
  rw [if_neg (by tauto)] at a2
  push Not at h1
  have := gs_f
  have k : 2 / (4 - 4 * gs) * (-4 * gs) = -((1 + 5 * gs) / 2) := by
    rw [div_mul_eq_mul_div, div_eq_iff (by linarith)]; linarith
  refine rf_5 (f := (1 + 5 * gs) / 2) (h i) (h j) ?_ ?_ (by nlinarith)
  · rw [bf_al, a2, if_neg h1.1, k]
  · rw [bf_al, a1, if_neg h1.2, k]
def L5 : M5.Group →* Module.End ℝ V4 := c5.lift ⟨_, lf5⟩
@[simp] theorem L5_s (i : Fin 5) : L5 (s5 i) = rf (al i) := c5.lift_apply_simple lf5 _
end u2
section u3
def CC : Set V4 := {y | 0 < y 0 ∧ (∀ i, bf y (al i) ≤ 0) ∧ ∀ j, bf y (be j) ≤ 0}
theorem CC_l {y : V4} (h : y ∈ CC) : ∃ (b : Fin 4 → ℝ) (u : ℝ), 2 / 5 * y 0 < u ∧ u < 1 / 2 * y 0 ∧
    b 0 + b 1 + b 2 + b 3 = 4 * y 0 ∧ (∀ k, 0 ≤ b k ∧ b k ≤ 4 * u) ∧
    (∀ k : Fin 4, tt * bf y (al k.castSucc) = b k - 4 * u) ∧ bf y (al 4) = - b 0 ∧
    (∀ j : Fin 3, bf y (be j) = - b j.succ) ∧
    (4 * (tt * tt)) * bf y y = (b 0 - 4 * u) * b 0 + (b 1 - 4 * u) * b 1 + (b 2 - 4 * u) * b 2 + (b 3 - 4 * u) * b 3 := by
  obtain ⟨t0, t2, -⟩ := tt_f
  obtain ⟨g0, -, g3, g4⟩ := gs_f
  obtain ⟨h0, ha, hb⟩ := h
  have hk : ∀ k : Fin 4, tt * bf y (al k.castSucc) = (![- bf y (al 4), - bf y (be 0), - bf y (be 1), - bf y (be 2)] : Fin 4 → ℝ) k - 4 * (gs * y 0) := by
    intro k; fin_cases k <;> simp [bf_d, al, be] <;> linear_combination (-y 0) * t2
  refine ⟨![- bf y (al 4), - bf y (be 0), - bf y (be 1), - bf y (be 2)], gs * y 0, by nlinarith, by nlinarith, ?_, fun k => ⟨?_, ?_⟩, hk, ?_, ?_, ?_⟩
  · simp [bf_d, al, be]; ring
  · have := ha 4; have := hb 0; have := hb 1; have := hb 2
    fin_cases k <;> simp_all
  · have := hk k; have := ha k.castSucc; nlinarith
  · simp
  · intro j; fin_cases j <;> simp
  · simp [bf_d, al, be]; linear_combination (-(4 * (y 0 * y 0))) * t2
theorem CC_t {y : V4} (h : y ∈ CC) : bf y y < 0 := by
  obtain ⟨b, u, h1, h2, h3, h4, -, -, -, h5⟩ := CC_l h
  have h0 := h.1
  have := h4 0; have := h4 1; have := h4 2; have := h4 3
  have k : ∀ i, (b i - 4 * u) * b i ≤ 0 := fun i => mul_nonpos_of_nonpos_of_nonneg (by linarith [h4 i]) (h4 i).1
  have := k 0; have := k 1; have := k 2; have := k 3
  by_contra hc
  have : 0 ≤ (4 * (tt * tt)) * bf y y := mul_nonneg (by nlinarith) (not_lt.1 hc)
  rcases mul_eq_zero.1 (by linarith : (b 0 - 4 * u) * b 0 = 0) with e0 | e0 <;>
  rcases mul_eq_zero.1 (by linarith : (b 1 - 4 * u) * b 1 = 0) with e1 | e1 <;>
  rcases mul_eq_zero.1 (by linarith : (b 2 - 4 * u) * b 2 = 0) with e2 | e2 <;>
  rcases mul_eq_zero.1 (by linarith : (b 3 - 4 * u) * b 3 = 0) with e3 | e3 <;> linarith
theorem L5_b (g : M5.Group) (x y : V4) : bf (L5 g x) (L5 g y) = bf x y := by
  induction g using c5.simple_induction_left with
  | one => simp
  | mul_simple_left g i h => rw [map_mul, L5_s, Module.End.mul_apply, Module.End.mul_apply, rf_b (bf_al0 i).ne', h]
theorem L5_i (g : M5.Group) (x : V4) : L5 g (L5 g⁻¹ x) = x ∧ L5 g⁻¹ (L5 g x) = x := by
  simp [← Module.End.mul_apply, ← map_mul]
theorem L5_c (g : M5.Group) (x y : V4) : bf (L5 g x) y = bf x (L5 g⁻¹ y) := by
  rw [← L5_b g⁻¹, (L5_i g x).2]
section
variable {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) {L : W →* Module.End ℝ V4}
  {h : W →* M5.Group} (hL : ∀ g, L g = L5 (h g)) {e : B → Fin 5} (he : Function.Injective e)
  (hs : ∀ i, h (cs.simple i) = s5 (e i)) (hM : ∀ i j, M i j = m5 (e i) (e j))
include hL he hs hM
theorem Tg (g : W) (i : B) {y : V4} (hy : ∀ i, bf y (al i) ≤ 0) (hg : ¬ cs.length (cs.simple i * g) < cs.length g) :
    bf (L g y) (al (e i)) ≤ 0 := by
  have hr : ∀ i, L (cs.simple i) = rf (al (e i)) := fun i => by rw [hL, hs, L5_s]
  obtain ⟨t0, t2, t1⟩ := tt_f
  have gg := gs_f
  have := (tits cs L (a := fun i => al (e i)) (c := fun i j => - (2 / bf (al (e j)) (al (e j)) * bf (al (e i)) (al (e j))))
    (P := {v | ∀ y : V4, (∀ i, bf y (al i) ≤ 0) → bf y v ≤ 0}) (f := (1 + 5 * gs) / 2) (by nlinarith) (by linarith)
    (fun i => by rw [hr]; exact (rf_1 (bf_al0 _).ne').2.1) (fun i j _ => by rw [hr, rf_d]; module)
    (fun x hx y hy s t hs ht z hz => by
      have := hx z hz; have := hy z hz
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; nlinarith) (fun i y hy => hy _)
    (fun i j hij => by
      have hij' := he.ne hij
      rw [hM, bf_aa _ _ hij', bf_aa _ _ hij'.symm, m5, if_neg hij', bf_al, bf_al]
      by_cases h1 : e i = 4 ∨ e j = 4
      · rw [if_pos h1, if_pos h1, if_pos h1.symm]
        by_cases h2 : e i = 0 ∨ e j = 0
        · right; right
          rw [if_pos h2, if_pos h2.symm]
          have k1 : 2 ≤ -(2 / (12 * gs - 4) * (-4 * tt)) := by
            rw [div_mul_eq_mul_div, ← neg_div, le_div_iff₀ (by linarith)]; nlinarith
          have k2 : 2 ≤ -(2 / (4 - 4 * gs) * (-4 * tt)) := by
            rw [div_mul_eq_mul_div, ← neg_div, le_div_iff₀ (by linarith)]; nlinarith
          split_ifs <;> exact ⟨by assumption, by assumption⟩
        · right; left; rw [if_neg h2, if_neg h2]; simp
      · left
        have k : -(2 / (4 - 4 * gs) * (-4 * gs)) = (1 + 5 * gs) / 2 := by
          rw [div_mul_eq_mul_div, ← neg_div, div_eq_iff (by linarith)]; linarith
        push Not at h1
        simpa [h1] using k) g⁻¹).1 i (by
      rw [cs.length_inv, ← cs.length_inv (g⁻¹ * _), mul_inv_rev, inv_inv, cs.inv_simple]
      rcases cs.length_simple_mul g i with h | h <;> omega) y hy
  rwa [hL, map_inv, ← L5_c, ← hL] at this
theorem Tw {w : V4} (hw : ∀ i, bf (al (e i)) w ≤ 0) (g : W) {y : V4} (hy : y ∈ CC) : bf (L g y) w ≤ bf y w := by
  induction' h' : cs.length g using Nat.strong_induction_on with n ih generalizing g
  by_cases h1 : g = 1
  · simp [h1]
  obtain ⟨i, hi⟩ := cs.exists_leftDescent_of_ne_one h1
  have hi : cs.length (cs.simple i * g) < cs.length g := hi
  have a := ih _ (h' ▸ hi) _ rfl
  have b := Tg cs hL he hs hM (cs.simple i * g) i hy.2.1 (by simpa using hi.le)
  have c : L g y = rf (al (e i)) (L (cs.simple i * g) y) := by
    rw [← L5_s, ← hs, ← hL, ← Module.End.mul_apply, ← map_mul]; simp
  rw [c, rf_d, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
  have := mul_nonneg (div_nonneg zero_le_two (bf_al0 (e i)).le) (mul_nonneg_of_nonpos_of_nonpos b (hw i))
  nlinarith
end
def WW (y : V4) : Subgroup M5.Group := Subgroup.closure (s5 '' {i | bf y (al i) = 0})
theorem T5 (g : M5.Group) (i : Fin 5) {y : V4} (hy : ∀ i, bf y (al i) ≤ 0) (hg : ¬ c5.length (s5 i * g) < c5.length g) :
    bf (L5 g y) (al i) ≤ 0 :=
  Tg (h := .id _) (e := id) c5 (fun _ => rfl) (fun _ _ h => h) (fun _ => rfl) (fun _ _ => rfl) g i hy hg
theorem T2 {w : V4} (hw : ∀ i, bf (al i) w ≤ 0) (g : M5.Group) {y : V4} (hy : y ∈ CC) : bf (L5 g y) w ≤ bf y w :=
  Tw (h := .id _) (e := id) c5 (fun _ => rfl) (fun _ _ h => h) (fun _ => rfl) (fun _ _ => rfl) hw g hy
theorem rf_z {a x : V4} (h : bf x a = 0) : rf a x = x := by rw [rf_d, h]; simp
theorem T1 (g : M5.Group) {y : V4} (hy : ∀ i, bf y (al i) ≤ 0) (h : ∀ i, bf (L5 g y) (al i) ≤ 0) : L5 g y = y ∧ g ∈ WW y := by
  induction' h' : c5.length g using Nat.strong_induction_on with n ih generalizing g
  by_cases h1 : g = 1
  · subst h1; exact ⟨by simp, one_mem _⟩
  obtain ⟨i, hi⟩ := c5.exists_leftDescent_of_ne_one h1
  have hi : c5.length (s5 i * g) < c5.length g := hi
  have b := T5 (s5 i * g) i hy (by rw [c5.simple_mul_simple_cancel_left]; exact hi.le.not_gt)
  rw [map_mul, Module.End.mul_apply, L5_s] at b
  have b' : bf (L5 g y) (al i) = 0 := by
    refine le_antisymm (h i) ?_
    have := rf_b (bf_al0 i).ne' (L5 g y) (al i)
    rw [(rf_1 (bf_al0 i).ne').2.1, map_neg] at this
    linarith
  have c : L5 (s5 i * g) y = L5 g y := by rw [map_mul, Module.End.mul_apply, L5_s, rf_z b']
  obtain ⟨e1, e2⟩ := ih _ (h' ▸ hi) _ (c ▸ h) rfl
  rw [c] at e1
  refine ⟨e1, ?_⟩
  rw [← c5.simple_mul_simple_cancel_left (w := g) i]
  exact mul_mem (Subgroup.subset_closure ⟨i, by simpa [e1] using b', rfl⟩) e2
end u3
section u4
theorem dih {G : Type} [Group G] {a b t : G} (ha : a * a = 1) (hb : b * b = 1) (ht : t * t = 1) (h5 : (a * b) ^ 5 = 1)
    (h1 : Commute t a) (h2 : Commute t b) {g : G} (hg : g ∈ Subgroup.closure {a, b, t}) :
    ∃ x : Fin 5 × Fin 2 × Fin 2, g = (a * b) ^ x.1.1 * a ^ x.2.1.1 * t ^ x.2.2.1 := by
  have ia := inv_eq_of_mul_eq_one_right ha
  have ib := inv_eq_of_mul_eq_one_right hb
  have it := inv_eq_of_mul_eq_one_right ht
  have ca : ∀ k : ℤ, a * (a * b) ^ k = (a * b) ^ (-k) * a := fun k => by
    rw [zpow_neg, ← inv_zpow, ← mul_inv_eq_iff_eq_mul, ← conj_zpow]
    congr 1; rw [mul_inv_rev, ia, ib, ← mul_assoc, ha, one_mul]
  have key : ∃ k e f : ℤ, g = (a * b) ^ k * a ^ e * t ^ f := by
    have main : ∀ x ∈ ({a, b, t} : Set G), ∀ y, (∃ k e f : ℤ, y = (a * b) ^ k * a ^ e * t ^ f) →
        ∃ k e f : ℤ, x * y = (a * b) ^ k * a ^ e * t ^ f := by
      rintro x (rfl | rfl | rfl) y ⟨k, e, f, rfl⟩
      · exact ⟨-k, 1 + e, f, by rw [zpow_add, zpow_one, ← mul_assoc, ← mul_assoc, ca, mul_assoc _ x]⟩
      · refine ⟨-(1 + k), 1 + e, f, ?_⟩
        rw [zpow_add a, zpow_one, ← mul_assoc _ a, ← ca, zpow_add, zpow_one]
        simp only [← mul_assoc, ha, one_mul]
      · refine ⟨k, e, 1 + f, ?_⟩
        rw [zpow_add, zpow_one, ← mul_assoc, ← mul_assoc, ((h1.mul_right h2).zpow_right k).eq,
          mul_assoc _ x, (h1.zpow_right e).eq]
        simp only [mul_assoc]
    induction hg using Subgroup.closure_induction_left with
    | one => exact ⟨0, 0, 0, by simp⟩
    | mul_left x hx y _ h => exact main x hx y h
    | inv_mul_cancel x hx y _ h =>
      have : x⁻¹ = x := by rcases hx with rfl | rfl | rfl <;> assumption
      rw [this]; exact main x hx y h
  obtain ⟨k, e, f, rfl⟩ := key
  have q : ∀ (n : ℕ) [NeZero n] (x : G) (k : ℤ), x ^ n = 1 → x ^ k = x ^ (k % n).toNat ∧ (k % n).toNat < n := by
    intro n hn x k h
    have h0 := Int.emod_nonneg k (Int.natCast_ne_zero.2 (NeZero.ne n))
    have h1 := Int.emod_lt_of_pos k (Int.natCast_pos.2 (NeZero.pos n))
    refine ⟨?_, by omega⟩
    rw [← zpow_natCast, Int.toNat_of_nonneg h0, ← zpow_eq_zpow_emod _ (by exact_mod_cast h)]
  obtain ⟨a1, a2⟩ := q 5 (a * b) k h5
  obtain ⟨b1, b2⟩ := q 2 a e (by rw [pow_two, ha])
  obtain ⟨c1, c2⟩ := q 2 t f (by rw [pow_two, ht])
  exact ⟨⟨⟨_, a2⟩, ⟨_, b2⟩, ⟨_, c2⟩⟩, by rw [a1, b1, c1]⟩
abbrev DD := DihedralGroup 5 × Multiplicative (ZMod 2)
def r5 : Fin 5 → DD := ![(.sr 0, 1), (.sr 1, 1), (.sr 2, 1), (.sr 3, 1), (1, .ofAdd 1)]
theorem r5_l : M5.IsLiftable r5 := by
  have : ∀ i j, (r5 i * r5 j) ^ m5 i j = 1 := by decide +kernel
  exact this
def R5 : M5.Group →* DD := c5.lift ⟨_, r5_l⟩
@[simp] theorem R5_s (i : Fin 5) : R5 (s5 i) = r5 i := c5.lift_apply_simple r5_l _
theorem r5_d : ∀ i j : Fin 5, i ≠ j → i ≠ 4 → j ≠ 4 → ∀ x : Fin 5 × Fin 2 × Fin 2,
    (r5 i * r5 j) ^ x.1.1 * r5 i ^ x.2.1.1 * r5 4 ^ x.2.2.1 = 1 → x = 0 := by
  intro i; fin_cases i <;> decide +kernel
theorem WW_c {y : V4} (hy : y ∈ CC) : ∃ i j : Fin 5, i ≠ j ∧ i ≠ 4 ∧ j ≠ 4 ∧
    (∀ k, bf y (al k) = 0 → k = i ∨ k = j ∨ k = 4) ∧ (bf y (al 4) = 0 → i ≠ 0 ∧ j ≠ 0) := by
  obtain ⟨b, u, h1, h2, h3, h4, h5, h6, -, -⟩ := CC_l hy
  have h0 := hy.1
  have := h4 0; have := h4 1; have := h4 2; have := h4 3
  have e : ∀ k : Fin 4, bf y (al k.castSucc) = 0 → b k = 4 * u := fun k hk => by
    have := h5 k; rw [hk] at this; linarith
  have e0 := e 0; have e1 := e 1; have e2 := e 2; have e3 := e 3
  by_cases k0 : bf y (al 0) = 0
  · have k0' := e 0 k0
    by_cases k1 : bf y (al 1) = 0
    · have := e 1 k1
      refine ⟨0, 1, by decide, by decide, by decide, fun k hk => ?_, fun h => by rw [h6] at h; linarith⟩
      fin_cases k <;> simp
      · have := e 2 hk; linarith
      · have := e 3 hk; linarith
    by_cases k2 : bf y (al 2) = 0
    · have := e 2 k2
      refine ⟨0, 2, by decide, by decide, by decide, fun k hk => ?_, fun h => by rw [h6] at h; linarith⟩
      fin_cases k <;> simp
      · exact k1 hk
      · have := e 3 hk; linarith
    · refine ⟨0, 3, by decide, by decide, by decide, fun k hk => ?_, fun h => by rw [h6] at h; linarith⟩
      fin_cases k <;> simp
      · exact k1 hk
      · exact k2 hk
  · by_cases k1 : bf y (al 1) = 0
    · have := e 1 k1
      by_cases k2 : bf y (al 2) = 0
      · have := e 2 k2
        refine ⟨1, 2, by decide, by decide, by decide, fun k hk => ?_, fun _ => by decide⟩
        fin_cases k <;> simp
        · exact k0 hk
        · have := e 3 hk; linarith
      · refine ⟨1, 3, by decide, by decide, by decide, fun k hk => ?_, fun _ => by decide⟩
        fin_cases k <;> simp
        · exact k0 hk
        · exact k2 hk
    · refine ⟨2, 3, by decide, by decide, by decide, fun k hk => ?_, fun _ => by decide⟩
      fin_cases k <;> simp
      · exact k0 hk
      · exact k1 hk
theorem WW_i {y : V4} (hy : y ∈ CC) : (WW y : Set M5.Group).Finite ∧ ∀ g ∈ WW y, R5 g = 1 → g = 1 := by
  obtain ⟨i, j, hij, hi, hj, h1, h2⟩ := WW_c hy
  have hs := fun i => c5.simple_mul_simple_self i
  have h5 : (s5 i * s5 j) ^ 5 = 1 := by
    have := c5.simple_mul_simple_pow i j
    rwa [show M5 i j = 5 from by change m5 i j = 5; simp [m5, *]] at this
  have hc : ∀ k, k ≠ 4 → k ≠ 0 → Commute (s5 4) (s5 k) := fun k h4 h0 => by
    have := c5.simple_mul_simple_pow 4 k
    rw [show M5 4 k = 2 from by change m5 4 k = 2; simp [m5, h0, h4.symm]] at this
    rw [Commute, SemiconjBy, ← mul_inv_eq_one, mul_inv_rev, c5.inv_simple, c5.inv_simple]
    simpa [pow_two, mul_assoc] using this
  have key : ∀ g ∈ WW y, ∃ x : Fin 5 × Fin 2 × Fin 2, g = (s5 i * s5 j) ^ x.1.1 * s5 i ^ x.2.1.1 * s5 4 ^ x.2.2.1 := by
    intro g hg
    by_cases h4 : bf y (al 4) = 0
    · refine dih (hs i) (hs j) (hs 4) h5 (hc i hi (h2 h4).1) (hc j hj (h2 h4).2) (Subgroup.closure_mono ?_ hg)
      rintro _ ⟨k, hk, rfl⟩
      rcases h1 k hk with rfl | rfl | rfl <;> simp
    · obtain ⟨x, hx⟩ := dih (hs i) (hs j) (one_mul 1) h5 (.one_left _) (.one_left _) (Subgroup.closure_mono (by
        rintro _ ⟨k, hk, rfl⟩
        rcases h1 k hk with rfl | rfl | rfl <;> simp
        exact absurd hk h4) hg)
      exact ⟨⟨x.1, x.2.1, 0⟩, by simpa using hx⟩
  constructor
  · refine (Set.finite_range fun x : Fin 5 × Fin 2 × Fin 2 => (s5 i * s5 j) ^ x.1.1 * s5 i ^ x.2.1.1 * s5 4 ^ x.2.2.1).subset ?_
    intro g hg
    obtain ⟨x, rfl⟩ := key g hg
    exact ⟨x, rfl⟩
  · intro g hg h
    obtain ⟨x, rfl⟩ := key g hg
    simp only [map_mul, map_pow, R5_s] at h
    simp [r5_d i j hij hi hj x h]
theorem WW_f {x y : V4} (h : ∀ i, bf y (al i) = 0 → bf x (al i) = 0) {w : M5.Group} (hw : w ∈ WW y) : L5 w x = x := by
  induction hw using Subgroup.closure_induction with
  | mem w hw => obtain ⟨i, hi, rfl⟩ := hw; rw [L5_s, rf_z (h i hi)]
  | one => simp
  | mul a b _ _ ha hb => rw [map_mul, Module.End.mul_apply, hb, ha]
  | inv a _ ha => nth_rw 1 [← ha]; rw [(L5_i a x).2]
theorem CC_z {y : V4} (hy : y ∈ CC) {i : Fin 5} {j : Fin 3} (hj : bf y (be j) = 0) (hi : bf y (al i) = 0) :
    bf (be j) (al i) = 0 := by
  obtain ⟨b, u, h1, h2, h3, h4, h5, h6, h7, -⟩ := CC_l hy
  have h0 := hy.1
  have := h4 0; have := h4 1; have := h4 2; have := h4 3
  rw [h7] at hj
  rw [bf_c, bf_ab]
  split_ifs with e1 e2
  · subst e1; rw [h6] at hi
    fin_cases j <;> simp at hj <;> linarith
  · have := h5 j.succ
    rw [show (j.succ).castSucc = i from Fin.ext (by simp [e2]), hi] at this
    linarith
  · rfl
theorem L5_n (g : M5.Group) : Continuous (L5 g) := (L5 g).continuous_of_finiteDimensional
theorem bf_n (a : V4) : Continuous fun x : V4 => bf x a := (bf.flip a).continuous_of_finiteDimensional
theorem LC {p : V4} (hp : p ∈ CC) {O : Set V4} (hO : O ∈ 𝓝 p) :
    ∀ᶠ v in 𝓝 p, (∀ j, bf p (be j) = 0 → bf v (be j) ≤ 0) → ∃ w ∈ WW p, L5 w v ∈ O ∧ L5 w v ∈ CC := by
  have ht := tt_f.1
  have h1 : ∀ᶠ z in 𝓝 p, z ∈ O ∧ 0 < z 0 ∧ (∀ i, bf p (al i) ≠ 0 → bf z (al i) ≤ 0) ∧ ∀ j, bf p (be j) ≠ 0 → bf z (be j) ≤ 0 := by
    have k : ∀ a, bf p a ≤ 0 → ∀ᶠ z in 𝓝 p, bf p a ≠ 0 → bf z a ≤ 0 := fun a h => by
      by_cases h0 : bf p a = 0
      · simp [h0]
      · filter_upwards [(bf_n a).continuousAt.eventually_lt continuousAt_const (lt_of_le_of_ne h h0)] with z hz _ using hz.le
    exact .and hO (.and ((continuous_apply 0).continuousAt.eventually_const_lt hp.1)
      (.and (Filter.eventually_all.2 fun i => k _ (hp.2.1 i)) (Filter.eventually_all.2 fun i => k _ (hp.2.2 i))))
  have fp : ∀ w ∈ WW p, L5 w p = p := fun w hw => WW_f (fun _ h => h) hw
  have h2 : ∀ᶠ v in 𝓝 p, ∀ w ∈ (WW p : Set M5.Group), _ := (Filter.eventually_all_finite (WW_i hp).1).2 fun w hw =>
    (show Filter.Tendsto (L5 w) (𝓝 p) (𝓝 p) by simpa only [fp w hw] using (L5_n w).tendsto p).eventually h1
  filter_upwards [h2] with v hv hb
  obtain ⟨w, hw, hm⟩ := Set.exists_min_image _ (fun w => (L5 w v) 0) (WW_i hp).1 ⟨1, one_mem _⟩
  obtain ⟨q1, q2, q3, q4⟩ := hv w hw
  refine ⟨w, hw, q1, q2, fun i => ?_, fun j => ?_⟩
  · by_cases hi : bf p (al i) = 0
    · have h := hm (s5 i * w) (mul_mem (Subgroup.subset_closure ⟨i, hi, rfl⟩) hw)
      simp only [map_mul, L5_s, Module.End.mul_apply, rf_d, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h
      by_contra hc
      have h3 : 0 < al i 0 := by fin_cases i <;> simp [al, ht]
      have := mul_pos (mul_pos (div_pos zero_lt_two (bf_al0 i)) (not_le.1 hc)) h3
      linarith
    · exact q3 i hi
  · by_cases hj : bf p (be j) = 0
    · rw [L5_c, WW_f (fun i hi => CC_z hp hj hi) (inv_mem hw)]
      exact hb j hj
    · exact q4 j hj
theorem al_be (i : Fin 5) (j : Fin 3) : bf (al i) (be j) ≤ 0 := by
  have := tt_f.1; have := gs_f.1
  rw [bf_ab]; split_ifs <;> linarith
theorem T3 (g : M5.Group) {y : V4} (hy : y ∈ CC) {j : Fin 3} (h : bf (L5 g y) (be j) = 0) :
    bf y (be j) = 0 ∧ L5 g⁻¹ (be j) = be j := by
  have a0 : bf y (be j) = 0 := le_antisymm (hy.2.2 j) (h ▸ T2 (fun i => al_be i j) g hy)
  refine ⟨a0, ?_⟩
  induction' h' : c5.length g using Nat.strong_induction_on with n ih generalizing g
  by_cases h1 : g = 1
  · simp [h1]
  obtain ⟨i, hi⟩ := c5.exists_leftDescent_of_ne_one h1
  have hi : c5.length (s5 i * g) < c5.length g := hi
  set k := s5 i * g with hk
  have e : g = s5 i * k := (c5.simple_mul_simple_cancel_left i).symm
  have b := T5 k i hy.2.1 (by rw [← e]; exact hi.le.not_gt)
  have c := T2 (fun i => al_be i j) k hy
  rw [e, map_mul, Module.End.mul_apply, L5_s, rf_d, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] at h
  have d := mul_nonneg (div_nonneg zero_le_two (bf_al0 i).le) (mul_nonneg_of_nonpos_of_nonpos b (al_be i j))
  rw [← mul_assoc] at d
  have f := ih _ (h' ▸ hi) k (by linarith) rfl
  rw [e, mul_inv_rev, c5.inv_simple, map_mul, Module.End.mul_apply, L5_s]
  have : 2 / bf (al i) (al i) * bf (L5 k y) (al i) * bf (al i) (be j) = 0 := by linarith
  have hz := bf_al0 i
  rcases mul_eq_zero.1 this with h3 | h3
  · have h3 : bf (L5 k y) (al i) = 0 := by
      rcases mul_eq_zero.1 h3 with h4 | h4
      · exact absurd h4 (by positivity)
      · exact h4
    have h4 : L5 (k⁻¹ * s5 i * k) y = y := by
      rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, L5_s, rf_z h3, (L5_i k y).2]
    have := WW_f (fun i hi => CC_z hy a0 hi) (T1 _ hy.2.1 (h4.symm ▸ hy.2.1)).2
    rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, L5_s] at this
    nth_rw 1 [← f] at this
    rwa [(L5_i k _).1] at this
  · rw [rf_z (by rw [bf_c]; exact h3), f]
def XX : Set V4 := {x | ∃ g, ∃ y ∈ CC, x = L5 g y}
def EE : Set V4 := {x | x ∈ XX ∧ bf x x = -1}
theorem XX_g {x : V4} (h : x ∈ XX) (g : M5.Group) : L5 g x ∈ XX := by
  obtain ⟨k, y, hy, rfl⟩ := h
  exact ⟨g * k, y, hy, by simp⟩
theorem EE_g {x : V4} (h : x ∈ EE) (g : M5.Group) : L5 g x ∈ EE := ⟨XX_g h.1 g, by rw [L5_b, h.2]⟩
theorem XX_b {x : V4} (h : x ∈ XX) (g : M5.Group) (j : Fin 3) : bf x (L5 g (be j)) ≤ 0 := by
  obtain ⟨k, y, hy, e⟩ := XX_g h g⁻¹
  rw [← inv_inv g, ← L5_c, e]
  exact (T2 (fun i => al_be i j) k hy).trans (hy.2.2 j)
theorem fre {x : V4} (h : x ∈ XX) {g : M5.Group} (hg : R5 g = 1) (h1 : L5 g x = x) : g = 1 := by
  obtain ⟨k, y, hy, rfl⟩ := h
  have : L5 (k⁻¹ * g * k) y = y := by
    rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, h1, (L5_i k y).2]
  have := (WW_i hy).2 _ (T1 _ hy.2.1 (this.symm ▸ hy.2.1)).2 (by simp [hg])
  rwa [mul_assoc, inv_mul_eq_one, right_eq_mul] at this
theorem NN {x y : V4} (hx : x ∈ XX) (hy : y ∈ XX) : ∃ U ∈ 𝓝 x, ∃ V ∈ 𝓝 y, ∀ g, ∀ z ∈ U, z ∈ XX → L5 g z ∈ V → L5 g x = y := by
  obtain ⟨g1, p1, h1, rfl⟩ := hx
  obtain ⟨g2, p2, h2, rfl⟩ := hy
  obtain ⟨O1, k1, O2, k2, hO⟩ : ∃ O1 ∈ 𝓝 p1, ∃ O2 ∈ 𝓝 p2, (O1 ∩ O2).Nonempty → p1 = p2 := by
    by_cases h : p1 = p2
    · exact ⟨univ, Filter.univ_mem, univ, Filter.univ_mem, fun _ => h⟩
    · obtain ⟨u, v, hu, hv, huv⟩ := t2_separation_nhds h
      exact ⟨u, hu, v, hv, fun hn => absurd hn (not_nonempty_iff_eq_empty.2 huv.inter_eq)⟩
  have k3 : ∀ᶠ z in 𝓝 p1, ∀ i, bf p1 (al i) ≠ 0 → bf z (al i) ≠ 0 := Filter.eventually_all.2 fun i => by
    by_cases h0 : bf p1 (al i) = 0
    · simp [h0]
    · filter_upwards [(bf_n (al i)).continuousAt.eventually_ne h0] with z hz _ using hz
  have t : ∀ g (p : V4), Filter.Tendsto (L5 g⁻¹) (𝓝 (L5 g p)) (𝓝 p) := fun g p => by
    simpa only [(L5_i g p).2] using (L5_n g⁻¹).tendsto (L5 g p)
  refine ⟨_, (t g1 p1).eventually (LC h1 (Filter.inter_mem k1 k3)), _, (t g2 p2).eventually (LC h2 k2), fun g z hz hzX hz' => ?_⟩
  obtain ⟨w1, hw1, ⟨a1, a2⟩, a3⟩ := hz fun j _ => by simpa using XX_b (XX_g hzX g1⁻¹) 1 j
  obtain ⟨w2, hw2, b1, b3⟩ := hz' fun j _ => by simpa using XX_b (XX_g (XX_g hzX g) g2⁻¹) 1 j
  have e : L5 (w2 * g2⁻¹ * g * g1 * w1⁻¹) (L5 w1 (L5 g1⁻¹ z)) = L5 w2 (L5 g2⁻¹ (L5 g z)) := by
    simp [← Module.End.mul_apply, ← map_mul, mul_assoc]
  obtain ⟨c1, c2⟩ := T1 _ a3.2.1 (e.symm ▸ b3.2.1)
  rw [e] at c1
  obtain rfl := hO ⟨_, a1, c1 ▸ b1⟩
  have c3 := WW_f (x := p1) (fun i hi => by by_contra hc; exact a2 i hc hi) c2
  have fp : ∀ w ∈ WW p1, L5 w p1 = p1 := fun w hw => WW_f (fun _ h => h) hw
  have : L5 (g2 * w2⁻¹) (L5 (w2 * g2⁻¹ * g * g1 * w1⁻¹) (L5 w1 p1)) = L5 g (L5 g1 p1) := by
    simp [← Module.End.mul_apply, ← map_mul, mul_assoc]
  rw [← this, fp _ hw1, c3, map_mul, Module.End.mul_apply, fp _ (inv_mem hw2)]
end u4
section u5
section
variable {B W : Type} [Finite B] [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
  {L : W →* Module.End ℝ V4} {h : W →* M5.Group} (hL : ∀ g, L g = L5 (h g)) {e : B → Fin 5}
  (he : Function.Injective e) (hs : ∀ i, h (cs.simple i) = s5 (e i)) (hM : ∀ i j, M i j = m5 (e i) (e j))
include hL he hs hM in
lemma conv {P N : Set V4} (hPC : P ⊆ CC) (hNc : Convex ℝ N) (hN : ∀ g, ∀ y ∈ P, L g y ∈ N)
    (hNP : ∀ y ∈ N, (∀ i, bf y (al (e i)) ≤ 0) → y ∈ P) :
    Convex ℝ {x | ∃ g, ∃ y ∈ P, x = L g y} := by
  have key : ∀ n, ∀ g, cs.length g = n → ∀ p ∈ P, ∀ y ∈ P, ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
      ∃ g', ∃ y' ∈ P, (1 - s) • p + s • L g y = L g' y' := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro g hg p hp y hy s h0 h1
    have hx := hN g y hy
    have hpN : p ∈ N := by simpa using hN 1 p hp
    have hb : ∀ (s : ℝ) i, bf ((1 - s) • p + s • L g y) (al (e i)) =
        (1 - s) * bf p (al (e i)) + s * bf (L g y) (al (e i)) := by
      intro s i; simp
    have hn : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → (1 - s) • p + s • L g y ∈ N := fun s h0 h1 =>
      hNc hpN hx (by linarith) h0 (by ring)
    by_cases hJ : ∀ i, bf ((1 - s) • p + s • L g y) (al (e i)) ≤ 0
    · exact ⟨1, _, hNP _ (hn s h0 h1) hJ, by simp⟩
    have hp0 := fun k => (hPC hp).2.1 (e k)
    obtain ⟨i', hi'⟩ := not_forall.1 hJ
    rw [hb] at hi'
    obtain ⟨i, hi, hm⟩ := Set.exists_min_image {i | 0 < bf (L g y) (al (e i))}
      (fun i => bf p (al (e i)) / (bf p (al (e i)) - bf (L g y) (al (e i)))) (Set.toFinite _)
      ⟨i', by have := hp0 i'; simp only [mem_ofPred_eq]; by_contra h; nlinarith⟩
    simp only [mem_ofPred_eq] at hi hm
    have hpi := hp0 i
    set t := bf p (al (e i)) / (bf p (al (e i)) - bf (L g y) (al (e i))) with ht
    have hd : bf p (al (e i)) - bf (L g y) (al (e i)) < 0 := by linarith
    have ht0 : 0 ≤ t := div_nonneg_of_nonpos hpi hd.le
    have ht1 : t < 1 := by rw [ht, div_lt_one_of_neg hd]; linarith
    have hle : ∀ s', 0 ≤ s' → s' ≤ t → ∀ k, bf ((1 - s') • p + s' • L g y) (al (e k)) ≤ 0 := by
      intro s' h0 h1 k
      rw [hb]
      have h2 := hp0 k
      rcases le_or_gt (bf (L g y) (al (e k))) 0 with h | h
      · nlinarith
      · have h3 := h1.trans (hm k h)
        rw [le_div_iff_of_neg (by linarith)] at h3
        linarith
    have hts : t < s := by
      by_contra h
      exact hJ (hle s h0 (not_lt.1 h))
    have hp' := hNP _ (hn t ht0 ht1.le) (hle t ht0 le_rfl)
    have hz : L (cs.simple i) ((1 - t) • p + t • L g y) = (1 - t) • p + t • L g y := by
      rw [hL, hs, L5_s]
      apply rf_z
      have := hd.ne
      rw [hb, ht]
      field_simp
      ring
    have hl : cs.length (cs.simple i * g) < cs.length g := by
      by_contra h
      exact absurd (Tg cs hL he hs hM g i (hPC hy).2.1 h) (not_le.2 hi)
    have h1t : 0 < 1 - t := by linarith
    obtain ⟨g', y', hy', h⟩ := ih _ (hg ▸ hl) _ rfl _ hp' y hy ((s - t) / (1 - t))
      (div_nonneg (by linarith) h1t.le) (by rw [div_le_one h1t]; linarith)
    refine ⟨cs.simple i * g', y', hy', ?_⟩
    rw [map_mul, Module.End.mul_apply, ← h, map_add, map_smul, map_smul, hz, map_mul,
      Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, cs.simple_mul_simple_self, map_one,
      Module.End.one_apply, smul_add, smul_smul, smul_smul, add_assoc, ← add_smul]
    congr 2 <;> field_simp <;> ring
  rintro _ ⟨g, y, hy, rfl⟩ _ ⟨g', y', hy', rfl⟩ a b ha hb hab
  obtain ⟨g₁, y₁, hy₁, h⟩ := key _ (g⁻¹ * g') rfl y hy y' hy' b hb (by linarith)
  refine ⟨g * g₁, y₁, hy₁, ?_⟩
  rw [map_mul, Module.End.mul_apply, ← h, map_add, map_smul, map_smul, ← Module.End.mul_apply,
    ← map_mul, mul_inv_cancel_left, ← hab, add_sub_cancel_right]
end
lemma T0 (g) {y : V4} (hy : y ∈ CC) : 0 < L5 g y 0 := by
  have := T2 (w := ![1, 0, 0, 0]) (fun i => by
    have := tt_f
    fin_cases i <;> simp [bf_d, al] <;> linarith) g hy
  have := hy.1
  simp [bf_d] at *
  linarith
lemma XX_c : Convex ℝ XX := by
  have := conv c5 (L := L5) (h := MonoidHom.id _) (fun _ => rfl) (e := id) Function.injective_id
    (fun _ => rfl) (fun _ _ => rfl) (P := CC) (N := {y | 0 < y 0 ∧ ∀ j, bf y (be j) ≤ 0}) le_rfl
    (by
      rintro x ⟨h1, h2⟩ y ⟨h3, h4⟩ a b ha hb hab
      refine ⟨?_, fun j => ?_⟩
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rcases ha.eq_or_lt with rfl | ha
        · simp at hab; subst hab; simpa
        · positivity
      · have := h2 j
        have := h4 j
        simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
        nlinarith)
    (fun g y hy => ⟨T0 g hy, fun j => (T2 (fun i => al_be i j) g hy).trans (hy.2.2 j)⟩)
    (fun y hy h => ⟨hy.1, h, hy.2⟩)
  exact this
lemma hyp {X : Set V4} (hX : Convex ℝ X) (h1 : ∀ x ∈ X, 0 < x 0 ∧ bf x x < 0)
    (h2 : ∀ x ∈ X, ∀ c : ℝ, 0 < c → c • x ∈ X) (hn : X.Nonempty) :
    SimplyConnectedSpace {x | x ∈ X ∧ bf x x = -1} ∧
      LocallyPathConnectedSpace {x | x ∈ X ∧ bf x x = -1} := by
  have hbc : Continuous fun v : V4 => bf v v := by simp only [bf_d]; fun_prop
  have h3 : ∀ x ∈ X, 0 < √(-bf x x) := fun x hx => Real.sqrt_pos.2 (by linarith [(h1 x hx).2])
  let Φ : {x | x ∈ X ∧ bf x x = -1} ≃ₜ {x | x ∈ X ∧ x 0 = 1} :=
    { toFun := fun x => ⟨(x.1 0)⁻¹ • x.1, h2 _ x.2.1 _ (inv_pos.2 (h1 _ x.2.1).1), by
        simp [(h1 _ x.2.1).1.ne']⟩
      invFun := fun x => ⟨(√(-bf x.1 x.1))⁻¹ • x.1, h2 _ x.2.1 _ (inv_pos.2 (h3 _ x.2.1)), by
        have h4 := h3 _ x.2.1
        have h5 : √(-bf x.1 x.1) * √(-bf x.1 x.1) = -bf x.1 x.1 :=
          Real.mul_self_sqrt (by linarith [(h1 _ x.2.1).2])
        simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
        field_simp
        linarith⟩
      left_inv := fun x => by
        have h4 := (h1 _ x.2.1).1
        have h5 : √(-bf ((x.1 0)⁻¹ • x.1) ((x.1 0)⁻¹ • x.1)) = (x.1 0)⁻¹ := by
          rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (inv_pos.2 h4)]
          have := x.2.2
          simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
          rw [this]; ring
        ext1
        simp only
        rw [h5, smul_smul, inv_inv, mul_inv_cancel₀ h4.ne', one_smul]
      right_inv := fun x => by
        have h4 := h3 _ x.2.1
        have h5 : x.1 0 = 1 := x.2.2
        ext1
        simp only [Pi.smul_apply, smul_eq_mul, h5, mul_one, inv_inv]
        rw [smul_smul, mul_inv_cancel₀ h4.ne', one_smul]
      continuous_toFun := by
        refine Continuous.subtype_mk (Continuous.smul (Continuous.inv₀ ((continuous_apply 0).comp continuous_subtype_val) fun x => (h1 _ x.2.1).1.ne') continuous_subtype_val) _
      continuous_invFun := by
        refine Continuous.subtype_mk (Continuous.smul (Continuous.inv₀ ?_ fun x => (h3 _ x.2.1).ne') continuous_subtype_val) _
        exact (Real.continuous_sqrt.comp (hbc.neg)).comp continuous_subtype_val }
  have hc : Convex ℝ {x | x ∈ X ∧ x 0 = 1} := by
    rintro x ⟨h1, h2⟩ y ⟨h3, h4⟩ a b ha hb hab
    exact ⟨hX h1 h3 ha hb hab, by simp [h2, h4, hab]⟩
  obtain ⟨x, hx⟩ := hn
  have := hc.contractibleSpace ⟨_, h2 x hx (x 0)⁻¹ (inv_pos.2 (h1 _ hx).1), by simp [(h1 _ hx).1.ne']⟩
  have := hc.locallyPathConnectedSpace
  have := Φ.contractibleSpace
  exact ⟨inferInstance, Φ.symm.isQuotientMap.locallyPathConnectedSpace⟩
def m4 (i j : Fin 4) : ℕ := if i = j then 1 else 5
def M4 : CoxeterMatrix (Fin 4) where
  M := m4
  isSymm := by ext i j; change m4 j i = m4 i j; revert i j; decide
  diagonal := by decide
  off_diagonal := by decide
lemma m45 : ∀ i j : Fin 4, m4 i j = m5 i.castSucc j.castSucc := by decide
abbrev c4 := M4.toCoxeterSystem
abbrev s4 := c4.simple
lemma lf4 : M4.IsLiftable fun i => s5 i.castSucc := by
  intro i j
  have := c5.simple_mul_simple_pow i.castSucc j.castSucc
  convert this using 2
  exact m45 i j
def j4 : M4.Group →* M5.Group := c4.lift ⟨_, lf4⟩
@[simp] lemma j4_s (i) : j4 (s4 i) = s5 i.castSucc := c4.lift_apply_simple lf4 i
lemma lk4 : M5.IsLiftable (fun i => if h : i.1 < 4 then s4 ⟨i, h⟩ else 1) := by
  intro i j
  have h := c4.simple_mul_simple_pow
  change _ ^ m5 i j = 1
  by_cases h1 : i.1 < 4 <;> by_cases h2 : j.1 < 4
  · simp only [h1, h2, dite_true]
    convert h ⟨i, h1⟩ ⟨j, h2⟩ using 2
    exact (m45 ⟨i, h1⟩ ⟨j, h2⟩).symm
  · have : j = 4 := by omega
    subst this
    simp only [h1, h2, dite_true, dite_false, mul_one]
    rw [m5, if_neg (by rintro rfl; exact h2 h1), if_pos (Or.inr rfl)]
    split_ifs
    · rfl
    · rw [pow_two, c4.simple_mul_simple_self]
  · have : i = 4 := by omega
    subst this
    simp only [h1, h2, dite_true, dite_false, one_mul]
    rw [m5, if_neg (by rintro rfl; exact h1 h2), if_pos (Or.inl rfl)]
    split_ifs
    · rfl
    · rw [pow_two, c4.simple_mul_simple_self]
  · simp [h1, h2]
def k4 : M5.Group →* M4.Group := c5.lift ⟨_, lk4⟩
lemma k4_s (i) : k4 (s5 i) = if h : i.1 < 4 then s4 ⟨i, h⟩ else 1 := c5.lift_apply_simple lk4 i
lemma kj (g) : k4 (j4 g) = g := by
  have : k4.comp j4 = MonoidHom.id _ := c4.ext_simple fun i => by
    rw [MonoidHom.comp_apply, j4_s, k4_s]; simp
  exact DFunLike.congr_fun this g
def UU : Set V4 := {x | ∃ g, ∃ y ∈ {y | y ∈ CC ∧ bf y (al 4) < 0}, x = (L5.comp j4) g y}
def E4 : Set V4 := {x | x ∈ UU ∧ bf x x = -1}
lemma UU_c : Convex ℝ UU := by
  have hw : ∀ i : Fin 4, bf (al i.castSucc) (al 4) ≤ 0 := fun i => by
    have := tt_f
    rw [bf_aa _ _ (by revert i; decide)]
    split_ifs <;> first | linarith | simp_all
  refine conv c4 (L := L5.comp j4) (h := j4) (fun _ => rfl) (e := Fin.castSucc)
    (Fin.castSucc_injective 4) j4_s m45 (N := {y | 0 < y 0 ∧ (∀ j, bf y (be j) ≤ 0) ∧ bf y (al 4) < 0})
    (fun _ h => h.1) ?_ (fun g y hy => ⟨T0 _ hy.1, fun j => (T2 (fun i => al_be i j) _ hy.1).trans (hy.1.2.2 j),
      (Tw c4 (L := L5.comp j4) (h := j4) (fun _ => rfl) (e := Fin.castSucc)
    (Fin.castSucc_injective 4) j4_s m45 hw g hy.1).trans_lt hy.2⟩) ?_
  · rintro x ⟨h1, h2, h5⟩ y ⟨h3, h4, h6⟩ a b ha hb hab
    rcases ha.eq_or_lt with rfl | ha
    · simp at hab; subst hab; simpa using ⟨h3, h4, h6⟩
    refine ⟨?_, fun j => ?_, ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      positivity
    · have := h2 j
      have := h4 j
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
      nlinarith
    · simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
      nlinarith
  · rintro y ⟨h1, h2, h3⟩ h4
    exact ⟨⟨h1, fun i => by
      rcases Fin.eq_castSucc_or_eq_last i with ⟨i, rfl⟩ | rfl
      exacts [h4 i, h3.le], h2⟩, h3⟩
end u5
section u6
instance actE : MulAction M5.Group EE where
  smul g x := ⟨L5 g x.1, EE_g x.2 g⟩
  one_smul x := Subtype.ext (by change L5 1 x.1 = x.1; simp)
  mul_smul g g' x := Subtype.ext (by change L5 (g * g') x.1 = L5 g (L5 g' x.1); simp)
abbrev GG : Subgroup M5.Group := R5.ker
abbrev M0 : Type := MulAction.orbitRel.Quotient GG EE
def pr (x : EE) : M0 := Quotient.mk _ x
lemma pr_e {x y : EE} : pr x = pr y ↔ ∃ g, R5 g = 1 ∧ L5 g x.1 = y.1 := by
  rw [eq_comm]
  refine Quotient.eq.trans ⟨?_, ?_⟩
  · rintro ⟨g, h⟩
    exact ⟨g.1, g.2, congrArg Subtype.val h⟩
  · rintro ⟨g, h, h1⟩
    exact ⟨⟨g, h⟩, Subtype.ext h1⟩
instance : ContinuousConstSMul GG EE :=
  ⟨fun g => Continuous.subtype_mk ((L5_n g.1).comp continuous_subtype_val) _⟩
lemma pr_v : IsQuotientCoveringMap pr GG where
  toIsQuotientMap := isQuotientMap_quotient_mk'
  apply_eq_iff_mem_orbit := Quotient.eq
  disjoint e := by
    obtain ⟨U, hU, V, hV, h⟩ := NN e.2.1 e.2.1
    refine ⟨Subtype.val ⁻¹' (U ∩ V), continuous_subtype_val.continuousAt (Filter.inter_mem hU hV), ?_⟩
    rintro g ⟨_, ⟨z, hz, rfl⟩, h1⟩
    exact Subtype.ext (fre e.2.1 g.2 (h g z hz.1 z.2.1 h1.2))
lemma pr_o : IsOpenMap pr := pr_v.isOpenQuotientMap.isOpenMap
lemma pr_n : Continuous pr := pr_v.continuous
lemma pr_s : Function.Surjective pr := pr_v.surjective
instance : T2Space M0 := by
  refine ⟨fun a b hab => ?_⟩
  obtain ⟨x, rfl⟩ := pr_s a
  obtain ⟨y, rfl⟩ := pr_s b
  obtain ⟨U, hU, V, hV, h⟩ := NN x.2.1 y.2.1
  obtain ⟨U', h1, h2, h3⟩ := _root_.mem_nhds_iff.1 hU
  obtain ⟨V', h4, h5, h6⟩ := _root_.mem_nhds_iff.1 hV
  refine ⟨pr '' (Subtype.val ⁻¹' U'), pr '' (Subtype.val ⁻¹' V'), pr_o _ (h2.preimage continuous_subtype_val),
    pr_o _ (h5.preimage continuous_subtype_val), ⟨x, h3, rfl⟩, ⟨y, h6, rfl⟩, ?_⟩
  rw [Set.disjoint_left]
  rintro _ ⟨z, hz, rfl⟩ ⟨z', hz', h7⟩
  obtain ⟨g, h8, h9⟩ := pr_e.1 h7.symm
  exact hab (pr_e.2 ⟨g, h8, h g z (h1 hz) z.2.1 (h9 ▸ h4 hz')⟩)
lemma bf_nn : Continuous fun v : V4 => bf v v := by simp only [bf_d]; fun_prop
def nz (v : V4) : V4 := (√(-bf v v))⁻¹ • v
lemma nz_f {v : V4} (h : bf v v < 0) : bf (nz v) (nz v) = -1 := by
  have h4 : 0 < √(-bf v v) := Real.sqrt_pos.2 (by linarith)
  have h5 : √(-bf v v) * √(-bf v v) = -bf v v := Real.mul_self_sqrt (by linarith)
  simp only [nz, map_smul, LinearMap.smul_apply, smul_eq_mul]
  field_simp
  linarith
lemma CC_s {y : V4} (h : y ∈ CC) {c : ℝ} (hc : 0 < c) : c • y ∈ CC := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by simpa using mul_pos hc h1, fun i => ?_, fun j => ?_⟩ <;>
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  · exact mul_nonpos_of_nonneg_of_nonpos hc.le (h2 i)
  · exact mul_nonpos_of_nonneg_of_nonpos hc.le (h3 j)
lemma CC_k : IsCompact {v | v ∈ CC ∧ v 0 = 1} := by
  have ht := tt_f
  refine IsCompact.of_isClosed_subset (isCompact_Icc (a := fun _ => -(3 / tt)) (b := fun _ => 3 / tt)) ?_ ?_
  · have : {v : V4 | v ∈ CC ∧ v 0 = 1} = {v | v 0 = 1} ∩ ((⋂ i, {v | bf v (al i) ≤ 0}) ∩ ⋂ j, {v | bf v (be j) ≤ 0}) := by
      ext v
      simp only [CC, mem_ofPred_eq, mem_inter_iff, mem_iInter]
      constructor
      · rintro ⟨⟨h1, h2, h3⟩, h4⟩
        exact ⟨h4, h2, h3⟩
      · rintro ⟨h4, h2, h3⟩
        exact ⟨⟨by rw [h4]; norm_num, h2, h3⟩, h4⟩
    rw [this]
    exact (isClosed_eq (continuous_apply 0) continuous_const).inter
      ((isClosed_iInter fun i => isClosed_le (bf_n _) continuous_const).inter
        (isClosed_iInter fun i => isClosed_le (bf_n _) continuous_const))
  · rintro v ⟨h, h1⟩
    obtain ⟨b, u, h2, h3, h4, h5, h6, h7, h8, -⟩ := CC_l h
    have a0 := h5 0
    have a1 := h5 1
    have a2 := h5 2
    have a3 := h5 3
    have b1 := h8 0
    have b2 := h8 1
    have b3 := h8 2
    simp [bf_d, al, be, h1] at h7 b1 b2 b3
    rw [h1] at h2 h3 h4
    have key : ∀ k, -(3 / tt) ≤ v k ∧ v k ≤ 3 / tt := by
      have h9 : ∀ r : ℝ, (-3 ≤ tt * r ∧ tt * r ≤ 3) → -(3 / tt) ≤ r ∧ r ≤ 3 / tt := by
        rintro r ⟨h, h'⟩
        rw [neg_le, le_div_iff₀ ht.1, le_div_iff₀ ht.1]
        constructor <;> linarith
      intro k
      apply h9
      fin_cases k
      · simp [h1]; constructor <;> linarith
      · simp; constructor <;> linarith
      · simp; constructor <;> linarith
      · simp; constructor <;> linarith
    exact ⟨fun k => (key k).1, fun k => (key k).2⟩
lemma XX_t {x : V4} (h : x ∈ XX) : 0 < x 0 ∧ bf x x < 0 := by
  obtain ⟨g, y, hy, rfl⟩ := h
  exact ⟨T0 g hy, by rw [L5_b]; exact CC_t hy⟩
lemma XX_s {x : V4} (h : x ∈ XX) {c : ℝ} (hc : 0 < c) : c • x ∈ XX := by
  obtain ⟨g, y, hy, rfl⟩ := h
  exact ⟨g, _, CC_s hy hc, by simp⟩
lemma nz_X {x : V4} (h : x ∈ XX) : nz x ∈ EE :=
  ⟨XX_s h (inv_pos.2 (Real.sqrt_pos.2 (by linarith [(XX_t h).2]))), nz_f (XX_t h).2⟩
lemma nz_n {X : Set V4} (h : ∀ x ∈ X, bf x x < 0) : ContinuousOn nz X := by
  refine ContinuousOn.smul (ContinuousOn.inv₀ ?_ fun x hx => (Real.sqrt_pos.2 (by linarith [h x hx])).ne') continuousOn_id
  exact (Real.continuous_sqrt.comp bf_nn.neg).continuousOn
lemma CC_X {y : V4} (h : y ∈ CC) : y ∈ XX := ⟨1, y, h, by simp⟩
lemma nz_e {x : V4} (h : x ∈ EE) {c : ℝ} (hc : 0 < c) : nz (c • x) = x := by
  have h5 : √(-bf (c • x) (c • x)) = c := by
    rw [Real.sqrt_eq_iff_mul_self_eq_of_pos hc]
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    rw [h.2]; ring
  rw [nz, h5, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
instance : CompactSpace M0 := by
  have h1 : ∀ v : {v | v ∈ CC ∧ v 0 = 1}, nz v.1 ∈ EE := fun v => nz_X (CC_X v.2.1)
  let F : M5.Group → {v | v ∈ CC ∧ v 0 = 1} → M0 := fun g v => pr (g • ⟨nz v.1, h1 v⟩)
  have hF : ∀ g, Continuous (F g) := fun g => pr_n.comp <| Continuous.subtype_mk
    ((L5_n g).comp ((nz_n fun x (hx : x ∈ {v | v ∈ CC ∧ v 0 = 1}) => CC_t hx.1).comp_continuous continuous_subtype_val fun v => v.2)) _
  have := isCompact_iff_compactSpace.1 CC_k
  have h2 : (univ : Set M0) = ⋃ d : DD, range (F (Function.invFun R5 d)) := by
    refine (eq_univ_of_forall fun m => ?_).symm
    obtain ⟨⟨_, ⟨g, y, hy, rfl⟩, hx⟩, rfl⟩ := pr_s m
    have h3 : R5 (Function.invFun R5 (R5 g)) = R5 g := Function.invFun_eq ⟨g, rfl⟩
    have h4 := inv_pos.2 hy.1
    refine mem_iUnion.2 ⟨R5 g, ⟨(y 0)⁻¹ • y, CC_s hy h4, by simp [hy.1.ne']⟩, pr_e.2 ⟨g * (Function.invFun R5 (R5 g))⁻¹, by simp [h3], ?_⟩⟩
    change L5 _ (L5 _ (nz _)) = _
    rw [nz_e ⟨CC_X hy, by rwa [L5_b] at hx⟩ h4, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel_right]
  refine ⟨h2 ▸ isCompact_iUnion fun d => isCompact_range (hF _)⟩
def p0 : V4 := ![1, 0, 0, 0]
lemma p0_f : p0 ∈ CC ∧ (∀ i, bf p0 (al i) < 0) ∧ (∀ j, bf p0 (be j) < 0) ∧ bf p0 p0 = -1 := by
  have := tt_f
  have h1 : ∀ i, bf p0 (al i) < 0 := fun i => by fin_cases i <;> simp [bf_d, al, p0] <;> linarith
  have h2 : ∀ j, bf p0 (be j) < 0 := fun i => by fin_cases i <;> simp [bf_d, be, p0]
  exact ⟨⟨by simp [p0], fun i => (h1 i).le, fun i => (h2 i).le⟩, h1, h2, by simp [bf_d, p0]⟩
lemma EE_h : SimplyConnectedSpace EE ∧ LocallyPathConnectedSpace EE :=
  hyp XX_c (fun _ => XX_t) (fun _ h _ hc => XX_s h hc) ⟨_, CC_X p0_f.1⟩
instance : ConnectedSpace M0 := by
  have := EE_h.1
  exact pr_s.connectedSpace pr_n
def BB : Set V4 := {x | ∃ g j, bf x (L5 g (be j)) = 0}
lemma BB_g (g) {x : V4} : L5 g x ∈ BB ↔ x ∈ BB := by
  have : ∀ g x, x ∈ BB → L5 g x ∈ BB := by
    rintro g x ⟨g', j, h⟩
    exact ⟨g * g', j, by rw [map_mul, Module.End.mul_apply, L5_b, h]⟩
  exact ⟨fun h => by simpa [(L5_i g x).2] using this g⁻¹ _ h, this g x⟩
def B0 : Set M0 := pr '' {x | x.1 ∈ BB}
lemma B0_i {x : EE} : pr x ∈ B0 ↔ x.1 ∈ BB := by
  refine ⟨?_, fun h => ⟨x, h, rfl⟩⟩
  rintro ⟨y, hy, h⟩
  obtain ⟨g, -, h1⟩ := pr_e.1 h
  rw [← h1]
  exact (BB_g g).2 hy
lemma CC_u {y : V4} (h : y ∈ CC) : ∃ j, ∀ j', bf y (be j') = 0 → j' = j := by
  by_contra hc
  push Not at hc
  obtain ⟨j, h1, -⟩ := hc 0
  obtain ⟨j', h2, h3⟩ := hc j
  obtain ⟨b, u, h4, h5, h6, h7, -, -, h8, -⟩ := CC_l h
  rw [h8] at h1 h2
  have a0 := h7 0
  have a1 := h7 1
  have a2 := h7 2
  have a3 := h7 3
  fin_cases j <;> fin_cases j' <;> simp at h1 h2 h3 <;> linarith
lemma loc0 {p : V4} (hp : p ∈ CC) : ∃ j, ∀ᶠ v in 𝓝 p, (v ∈ XX ↔ bf v (be j) ≤ 0) ∧
    (v ∈ XX → (v ∈ BB ↔ bf v (be j) = 0)) := by
  obtain ⟨j, hj⟩ := CC_u hp
  refine ⟨j, ?_⟩
  have hO : {y | ∀ j', bf p (be j') ≠ 0 → bf y (be j') ≠ 0} ∈ 𝓝 p := by
    refine Filter.eventually_all.2 fun j' => ?_
    by_cases h : bf p (be j') = 0
    · simp [h]
    · filter_upwards [(isOpen_ne_fun (bf_n (be j')) continuous_const).mem_nhds h] with y hy _ using hy
  have h0 : ∀ v ∈ XX, bf v (be j) ≤ 0 := fun v hv => by simpa using XX_b hv 1 j
  filter_upwards [LC hp hO] with v hv
  refine ⟨⟨h0 v, fun h => ?_⟩, fun h => ⟨?_, fun h => ⟨1, j, by simpa⟩⟩⟩
  · obtain ⟨w, -, -, h2⟩ := hv fun j' h' => by rwa [hj j' h']
    exact ⟨w⁻¹, _, h2, ((L5_i w v).2).symm⟩
  · intro h1
    obtain ⟨w, h2, h3, h4⟩ := hv fun j' h' => by rw [hj j' h']; exact h0 v h
    obtain ⟨g, j', h5⟩ := (BB_g w).2 h1
    have h6 := (T3 g⁻¹ h4 (by rwa [L5_c, inv_inv])).1
    have h7 : bf p (be j') = 0 := not_not.1 fun h => h3 j' h h6
    obtain rfl := hj j' h7
    rw [← L5_b w, WW_f (fun i => CC_z hp h7) h2, h6]
lemma loc1 {x : V4} (hx : x ∈ XX) : ∃ g j, ∀ᶠ v in 𝓝 x, (v ∈ XX ↔ bf v (L5 g (be j)) ≤ 0) ∧
    (v ∈ XX → (v ∈ BB ↔ bf v (L5 g (be j)) = 0)) := by
  obtain ⟨g, y, hy, rfl⟩ := hx
  obtain ⟨j, hj⟩ := loc0 hy
  refine ⟨g, j, ?_⟩
  have h1 : Filter.Tendsto (L5 g⁻¹) (𝓝 (L5 g y)) (𝓝 y) := by
    simpa [(L5_i g y).2] using (L5_n g⁻¹).tendsto (L5 g y)
  have h2 : ∀ v, L5 g⁻¹ v ∈ XX ↔ v ∈ XX := fun v =>
    ⟨fun h => by simpa [(L5_i g v).1] using XX_g h g, fun h => XX_g h g⁻¹⟩
  filter_upwards [h1.eventually hj] with v hv
  rwa [h2, BB_g, L5_c, inv_inv] at hv
lemma ftr {x y : V4} (hx : bf x x < 0) (hy : bf y y < 0) (h0 : 0 < y 0) : 0 < x 0 ↔ bf x y < 0 := by
  rw [bf_d] at *
  have h1 : (x 1 * y 1 + x 2 * y 2 + x 3 * y 3) ^ 2 < (x 0 * y 0) ^ 2 := by
    have a1 : (x 1 * y 1 + x 2 * y 2 + x 3 * y 3) ^ 2 ≤
        (x 1 * x 1 + x 2 * x 2 + x 3 * x 3) * (y 1 * y 1 + y 2 * y 2 + y 3 * y 3) := by
      nlinarith [sq_nonneg (x 1 * y 2 - x 2 * y 1), sq_nonneg (x 1 * y 3 - x 3 * y 1), sq_nonneg (x 2 * y 3 - x 3 * y 2)]
    have a2 := mul_lt_mul'' (sub_neg.1 hx) (sub_neg.1 hy) (by nlinarith [mul_self_nonneg (x 1), mul_self_nonneg (x 2), mul_self_nonneg (x 3)])
      (by nlinarith [mul_self_nonneg (y 1), mul_self_nonneg (y 2), mul_self_nonneg (y 3)])
    nlinarith
  constructor
  · intro h
    have := abs_lt_of_sq_lt_sq h1 (by positivity)
    linarith [le_abs_self (x 1 * y 1 + x 2 * y 2 + x 3 * y 3)]
  · intro h
    by_contra h2
    have h3 : x 0 * y 0 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h2) h0.le
    nlinarith
lemma det_rf {a : V4} (h : bf a a ≠ 0) : LinearMap.det (rf a) = -1 := by
  rw [← LinearMap.det_toMatrix']
  have : LinearMap.toMatrix' (rf a) = 1 + Matrix.replicateCol Unit (-(2 / bf a a) • a) *
      Matrix.replicateRow Unit ![-a 0, a 1, a 2, a 3] := by
    ext i j
    rw [LinearMap.toMatrix'_apply, rf_d, bf_d (Pi.single j 1)]
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply] <;> ring
  rw [this, Matrix.det_one_add_replicateCol_mul_replicateRow]
  have h1 : ![-a 0, a 1, a 2, a 3] ⬝ᵥ (-(2 / bf a a) • a) = -(2 / bf a a) * bf a a := by
    rw [bf_d a a]
    simp [dotProduct, Fin.sum_univ_succ]
    ring
  rw [h1]
  field_simp
  ring
def Gd (A : Module.End ℝ V4) : Prop := (∃ A', A' * A = 1) ∧ (∀ x y, bf (A x) (A y) = bf x y) ∧
  (LinearMap.det A = 1 ∨ LinearMap.det A = -1) ∧ 0 < A p0 0
lemma Gd.ft {A} (h : Gd A) {x : V4} (hx : bf x x < 0) : 0 < A x 0 ↔ 0 < x 0 := by
  have h0 := p0_f.2.2.2
  rw [ftr (by rwa [h.2.1]) (by rw [h.2.1, h0]; norm_num) h.2.2.2, h.2.1, ← ftr hx (by rw [h0]; norm_num) (by simp [p0])]
lemma Gd.mul {A C} (h : Gd A) (h' : Gd C) : Gd (A * C) := by
  obtain ⟨A', hA⟩ := h.1
  obtain ⟨C', hC⟩ := h'.1
  refine ⟨⟨C' * A', by rw [mul_assoc, ← mul_assoc A', hA, one_mul, hC]⟩, fun x y => ?_, ?_, ?_⟩
  · rw [Module.End.mul_apply, Module.End.mul_apply, h.2.1, h'.2.1]
  · rw [map_mul]
    rcases h.2.2.1 with h | h <;> rcases h'.2.2.1 with h' | h' <;> simp [h, h']
  · rw [Module.End.mul_apply, h.ft (by rw [h'.2.1, p0_f.2.2.2]; norm_num)]
    exact h'.2.2.2
lemma Gd_rf {a : V4} (h : 0 < bf a a) : Gd (rf a) := by
  refine ⟨⟨_, (rf_1 h.ne').2.2⟩, rf_b h.ne', Or.inr (det_rf h.ne'), ?_⟩
  have h1 : bf p0 a = - a 0 := by simp [bf_d, p0]
  have h2 : (p0 - (2 / bf a a * -a 0) • a) 0 = 1 + 2 / bf a a * (a 0 * a 0) := by
    simp [p0]; ring
  rw [rf_d, h1, h2]
  have := mul_self_nonneg (a 0)
  positivity
lemma Gd_L (g) : Gd (L5 g) := by
  induction g using c5.simple_induction_left with
  | one => exact ⟨⟨1, by simp⟩, by simp, by simp, by simp [p0]⟩
  | mul_simple_left g i h =>
    rw [map_mul, L5_s]
    exact (Gd_rf (bf_al0 i)).mul h
lemma det_L {g} (h : R5 g = 1) : LinearMap.det (L5 g) = 1 := by
  let χ : DD → ℤ := fun d => (match d.1 with | .r _ => 1 | .sr _ => -1) * if d.2 = 1 then 1 else -1
  have h1 : ∀ i d, χ (r5 i * d) = - χ d := by decide
  have h0 : χ 1 = 1 := by decide
  have h2 : ∀ g, LinearMap.det (L5 g) = χ (R5 g) := fun g => by
    induction g using c5.simple_induction_left with
    | one => rw [map_one, map_one, map_one, h0]; simp
    | mul_simple_left g i h =>
      rw [map_mul, map_mul, map_mul, L5_s, det_rf (bf_al0 i).ne', h, R5_s, h1]
      push_cast; ring
  rw [h2, h, h0]; simp
lemma chA (g j) : ∃ A : Module.End ℝ V4, Gd A ∧ LinearMap.det A = 1 ∧ ∃ c > 0, ∀ x, A x 3 = - c * bf x (L5 g (be j)) := by
  have ht := tt_f
  have hs := gs_f
  have h0 : bf (be j) (be j) = 3 * (tt * tt) - 1 := by fin_cases j <;> simp [bf_d, be] <;> ring
  have h3 : tt < √(bf (be j) (be j)) := by
    rw [h0]; exact Real.lt_sqrt_of_sq_lt (by nlinarith)
  set ν := √(bf (be j) (be j)) with hν
  have h4 : ν * ν = bf (be j) (be j) := Real.mul_self_sqrt (by rw [h0]; nlinarith)
  let a : V4 := be j + ν • ![0, 0, 0, 1]
  have h5 : bf (be j) ![0, 0, 0, 1] = be j 3 := by simp [bf_d]
  have h6 : -tt ≤ be j 3 := by fin_cases j <;> simp [be] <;> linarith
  have h7 : bf a a = 2 * (ν * (ν + be j 3)) := by
    simp only [a, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, ← h4, bf_c ![0, 0, 0, 1] (be j), h5]
    simp [bf_d]
    ring
  have h8 : bf (be j) a = ν * (ν + be j 3) := by
    simp only [a, map_add, map_smul, smul_eq_mul, ← h4, h5]
    ring
  have h9 : 0 < bf a a := by
    rw [h7]
    have : 0 < ν + be j 3 := by linarith
    have : 0 < ν := by linarith
    positivity
  have h10 : rf a (be j) = - ν • ![0, 0, 0, 1] := by
    rw [rf_d, h8, h7]
    have : 2 / (2 * (ν * (ν + be j 3))) * (ν * (ν + be j 3)) = 1 := by
      rw [div_mul_eq_mul_div, div_self (by linarith)]
    rw [this]
    simp only [a]
    module
  have hν : 0 < ν := by linarith
  have h11 : ∀ x, rf a (L5 g⁻¹ x) 3 = - (1 / ν) * bf x (L5 g (be j)) := by
    intro x
    have h1 := rf_b h9.ne' (L5 g⁻¹ x) (be j)
    rw [h10, L5_c, inv_inv] at h1
    rw [← h1]
    simp [bf_d]
    field_simp
  have hG := (Gd_rf h9).mul (Gd_L g⁻¹)
  by_cases hd : LinearMap.det (rf a * L5 g⁻¹) = 1
  · exact ⟨_, hG, hd, _, one_div_pos.2 hν, h11⟩
  · have h1 : 0 < bf ![0, 1, 0, 0] ![0, 1, 0, 0] := by simp [bf_d]
    refine ⟨_, (Gd_rf h1).mul hG, ?_, _, one_div_pos.2 hν, fun x => ?_⟩
    · rw [map_mul, det_rf h1.ne', hG.2.2.1.resolve_left hd]; norm_num
    · rw [← h11, Module.End.mul_apply, rf_d]
      simp
lemma bf_l (x : V4) : bf x x = lorentz x := by rw [bf_d, lorentz]; ring
def yj (j : Fin 3) : V4 := p0 + (1 / bf (be j) (be j)) • be j
lemma yj_f (j) : yj j ∈ CC ∧ (∀ i, bf (yj j) (al i) < 0) ∧ bf (yj j) (be j) = 0 := by
  have ht := tt_f
  have hs := gs_f
  have h0 : ∀ j, bf (be j) (be j) = 3 * (tt * tt) - 1 := fun j => by fin_cases j <;> simp [bf_d, be] <;> ring
  have h1 : 0 < bf (be j) (be j) := by rw [h0]; nlinarith
  have h2 := one_div_pos.2 h1
  have h3 : ∀ x, bf (yj j) x = bf p0 x + (1 / bf (be j) (be j)) * bf (be j) x := fun x => by simp [yj]
  have h4 : bf (yj j) (be j) = 0 := by
    rw [h3, one_div_mul_cancel h1.ne']
    fin_cases j <;> simp [bf_d, be, p0]
  have h5 : ∀ i, bf (yj j) (al i) < 0 := fun i => by
    have := p0_f.2.1 i
    have := al_be i j
    rw [h3, bf_c (be j) (al i)]
    nlinarith
  refine ⟨⟨?_, fun i => (h5 i).le, fun k => ?_⟩, h5, h4⟩
  · have : (be j) 0 = 1 := by fin_cases j <;> rfl
    simp only [yj, Pi.add_apply, Pi.smul_apply, smul_eq_mul, this, p0]
    simp; positivity
  · by_cases h : k = j
    · rw [h, h4]
    · have := p0_f.2.2.1 k
      have : bf (be j) (be k) ≤ 0 := by
        fin_cases j <;> fin_cases k <;> simp [bf_d, be] at h ⊢ <;> nlinarith
      rw [h3]
      nlinarith
def IsCh (a : OpenPartialHomeomorph M0 Half) : Prop := ∃ (A : Module.End ℝ V4) (Z : Set EE), IsOpen Z ∧ Gd A ∧
  LinearMap.det A = 1 ∧ a.source = pr '' Z ∧ ∀ x ∈ Z, (a (pr x)).val = A x.1 ∧ (x.1 ∈ BB ↔ A x.1 3 = 0)
lemma chart (x0 : EE) : ∃ a, IsCh a ∧ pr x0 ∈ a.source := by
  obtain ⟨g, j, hl⟩ := loc1 x0.2.1
  obtain ⟨O, hO, hOo, hxO⟩ := _root_.mem_nhds_iff.1 hl
  obtain ⟨U, hU, hUd⟩ := pr_v.disjoint x0
  obtain ⟨U', h1, h2, h4⟩ := _root_.mem_nhds_iff.1 hU
  obtain ⟨O', hO', rfl⟩ := isOpen_induced_iff.1 h2
  obtain ⟨A, hA, hd, c, hc, h3⟩ := chA g j
  obtain ⟨A', hA'⟩ := hA.1
  have hAA : ∀ x, A (A' x) = x := fun x => by
    rw [← Module.End.mul_apply, mul_eq_one_comm.1 hA']; rfl
  have hAB : ∀ x, A' (A x) = x := fun x => by
    rw [← Module.End.mul_apply, hA']; rfl
  have hn : ∀ T : Module.End ℝ V4, Continuous T := fun T => T.continuous_of_finiteDimensional
  let Z : Set EE := {x | x.1 ∈ O ∩ O'}
  have hZ : IsOpen Z := (hOo.inter hO').preimage continuous_subtype_val
  have hψ : IsOpenEmbedding (fun z : Z => pr z.1) := by
    refine .of_continuous_injective_isOpenMap (pr_n.comp continuous_subtype_val) (fun a b h => ?_)
      (pr_o.comp hZ.isOpenMap_subtype_val)
    obtain ⟨g, hg, h5⟩ := pr_e.1 h
    have := hUd ⟨g, hg⟩ ⟨b.1, ⟨a.1, h1 a.2.2, Subtype.ext h5⟩, h1 b.2.2⟩
    obtain rfl : g = 1 := congrArg Subtype.val this
    exact Subtype.ext (Subtype.ext (by simpa using h5))
  have hf : ∀ x : V4, bf x x = -1 → (0 < A x 0 ↔ 0 < x 0) := fun x h => hA.ft (by rw [h]; norm_num)
  have hz : ∀ z : Z, lorentz (A z.1.1) = -1 ∧ 0 < A z.1.1 0 ∧ 0 ≤ A z.1.1 3 := fun z => by
    refine ⟨by rw [← bf_l, hA.2.1, z.1.2.2], (hf _ z.1.2.2).2 (XX_t z.1.2.1).1, ?_⟩
    rw [h3]
    have := (hO z.2.1).1.1 z.1.2.1
    nlinarith
  let φ : Z → Half := fun z => ⟨A z.1.1, hz z⟩
  have hφ : IsOpenEmbedding φ := by
    have h5 : Continuous φ := Continuous.subtype_mk ((hn A).comp (continuous_subtype_val.comp continuous_subtype_val)) _
    have h6 : Continuous fun y : Half => A' y.1 := (hn A').comp continuous_subtype_val
    refine ⟨.of_comp h5 h6 ?_, ?_⟩
    · convert IsEmbedding.subtypeVal.comp (IsEmbedding.subtypeVal (p := (· ∈ Z))) using 1
      ext1 z
      exact hAB _
    · have : range φ = (fun y : Half => A' y.1) ⁻¹' (O ∩ O') := by
        ext y
        constructor
        · rintro ⟨z, rfl⟩
          change A' (A z.1.1) ∈ O ∩ O'
          rw [hAB]
          exact z.2
        · intro hy
          have h7 : bf (A' y.1) (A' y.1) = -1 := by
            rw [← hA.2.1, hAA, bf_l]; exact y.2.1
          have h8 : bf (A' y.1) (L5 g (be j)) ≤ 0 := by
            have h9 := h3 (A' y.1)
            rw [hAA] at h9
            have := y.2.2.2
            by_contra h
            nlinarith [not_le.1 h]
          exact ⟨⟨⟨A' y.1, (hO hy.1).1.2 h8, h7⟩, hy⟩, Subtype.ext (hAA _)⟩
      rw [this]
      exact (hOo.inter hO').preimage h6
  have hx : x0 ∈ Z := ⟨hxO, h4⟩
  have : Nonempty Z := ⟨⟨x0, hx⟩⟩
  have hs : ((hψ.toOpenPartialHomeomorph _).symm.trans (hφ.toOpenPartialHomeomorph _)).source = pr '' Z := by
    simp [image_eq_range]
  refine ⟨_, ⟨A, Z, hZ, hA, hd, hs, fun x hx => ⟨?_, ?_⟩⟩, hs ▸ ⟨x0, hx, rfl⟩⟩
  · have := hψ.toOpenPartialHomeomorph_left_inv (x := ⟨x, hx⟩)
    simp only [OpenPartialHomeomorph.coe_trans, Function.comp_apply]
    erw [this]
    rfl
  · rw [(hO hx.1).2 x.2.1, h3]
    simp [hc.ne']
theorem hypM : HyperbolicWithBoundary B0 := by
  have h1 := yj_f 0
  refine ⟨⟨pr ⟨nz (yj 0), nz_X (CC_X h1.1)⟩, B0_i.2 ⟨1, 0, ?_⟩⟩, {a | IsCh a}, fun m => ?_, ?_, ?_⟩
  · simp [nz, h1.2.2]
  · obtain ⟨x, rfl⟩ := pr_s m
    exact chart x
  · rintro a ⟨A, Z, hZ, hA, hd, h2, h3⟩ m hm
    rw [h2] at hm
    obtain ⟨x, hx, rfl⟩ := hm
    rw [B0_i, (h3 x hx).2, (h3 x hx).1]
  · rintro a ⟨A, Z, hZ, hA, hd, h2, h3⟩ b ⟨A₁, Z₁, hZ₁, hA₁, hd₁, h4, h5⟩ m ⟨hm, hm'⟩
    rw [h2] at hm
    rw [h4] at hm'
    obtain ⟨x, hx, rfl⟩ := hm
    obtain ⟨x', hx', h⟩ := hm'
    obtain ⟨g, hg, h6⟩ := pr_e.1 h.symm
    obtain ⟨A', hA'⟩ := hA.1
    have hAB : ∀ x, A' (A x) = x := fun x => by
      rw [← Module.End.mul_apply, hA']; rfl
    have hAA : ∀ x, A (A' x) = x := fun x => by
      rw [← Module.End.mul_apply, mul_eq_one_comm.1 hA']; rfl
    let γ : GG := ⟨g, hg⟩
    refine ⟨pr '' (Z ∩ (γ • ·) ⁻¹' Z₁), pr_o _ (hZ.inter (hZ₁.preimage (continuous_const_smul γ))),
      ⟨x, ⟨hx, ?_⟩, rfl⟩, ?_, A₁ * L5 g * A', ?_, fun v => ?_, ?_⟩
    · change _ ∈ Z₁
      convert hx'
      exact Subtype.ext h6
    · rintro _ ⟨z, ⟨hz, hz'⟩, rfl⟩
      rw [h2, h4]
      exact ⟨⟨z, hz, rfl⟩, ⟨_, hz', pr_v.map_smul γ⟩⟩
    · have := congrArg LinearMap.det hA'
      rw [map_mul, hd, map_one, mul_one] at this
      rw [map_mul, map_mul, hd₁, det_L hg, this]; norm_num
    · rw [← bf_l, ← bf_l, Module.End.mul_apply, Module.End.mul_apply, hA₁.2.1, L5_b, ← hA.2.1, hAA]
    · rintro _ ⟨z, ⟨hz, hz'⟩, rfl⟩
      rw [(h3 z hz).1, Module.End.mul_apply, Module.End.mul_apply, hAB, ← pr_v.map_smul γ, (h5 _ hz').1]
      rfl
end u6
section u7
section
variable {X Y N K H : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace N] [Group K]
  [MulAction K X] [Group H] {q : X → Y}
lemma lft (hq : IsQuotientCoveringMap q K) {A : Type} [TopologicalSpace A] [SimplyConnectedSpace A]
    [LocallyPathConnectedSpace A] (f : C(A, Y)) (a : A) (x : X) (h : q x = f a) :
    ∃ F : C(A, X), F a = x ∧ ∀ t, q (F t) = f t := by
  obtain ⟨F, ⟨h1, h2⟩, -⟩ := hq.isCoveringMap.existsUnique_continuousMap_lifts f a x h
  exact ⟨F, h1, congrFun h2⟩
lemma trq (hq : IsQuotientCoveringMap q K) (r : C(N, Y)) (h : X → H)
    (hh : ∀ (k : K) (γ : C(I, N)) (π : C(I, X)), (∀ t, r (γ t) = q (π t)) →
      (h (k • π 0))⁻¹ * h (k • π 1) = (h (π 0))⁻¹ * h (π 1)) :
    ∃ T : C(I, N) → H, IsTr univ T ∧ ∀ (γ : C(I, N)) (π : C(I, X)), (∀ t, r (γ t) = q (π t)) →
      T γ = (h (π 0))⁻¹ * h (π 1) := by
  have h1 : ∀ γ : C(I, N), ∃ π : C(I, X), ∀ t, r (γ t) = q (π t) := fun γ => by
    obtain ⟨x, hx⟩ := hq.surjective (r (γ 0))
    obtain ⟨F, hF, -⟩ := hq.isCoveringMap.exists_path_lifts (r.comp γ) x hx.symm
    exact ⟨F, fun t => (congrFun hF t).symm⟩
  choose L hL using h1
  have h2 : ∀ (γ : C(I, N)) (π : C(I, X)), (∀ t, r (γ t) = q (π t)) →
      (h (L γ 0))⁻¹ * h (L γ 1) = (h (π 0))⁻¹ * h (π 1) := by
    intro γ π hπ
    obtain ⟨k, hk⟩ := hq.apply_eq_iff_mem_orbit.1 ((hL γ 0).symm.trans (hπ 0))
    have := hq.toContinuousConstSMul
    have : ∀ t, L γ t = k • π t := congrFun (hq.isCoveringMap.eq_of_comp_eq (L γ).continuous
      ((continuous_const_smul k).comp π.continuous) (funext fun t => by
        simp only [Function.comp_apply]
        rw [hq.map_smul, ← hL, hπ]) 0 hk.symm)
    rw [this, this]; exact hh k γ π hπ
  refine ⟨fun γ => (h (L γ 0))⁻¹ * h (L γ 1), fun F _ => ?_, h2⟩
  obtain ⟨x, hx⟩ := hq.surjective (r (F 0))
  obtain ⟨F', -, hF'⟩ := lft hq (r.comp F) 0 x hx
  refine ⟨fun x => h (F' x), fun x y => ?_⟩
  simp only
  rw [h2 (seg F x y) (seg F' x y) fun t => (hF' _).symm]
  simp [seg]
end
lemma smE (g : M5.Group) (x : EE) : (g • x).1 = L5 g x.1 := rfl
lemma pl_u {x : V4} (hx : x ∈ XX) {g g' j j'} (h : bf x (L5 g (be j)) = 0)
    (h' : bf x (L5 g' (be j')) = 0) : j = j' ∧ L5 g (be j) = L5 g' (be j') := by
  obtain ⟨k, y, hy, rfl⟩ := hx
  have h1 : ∀ g j, bf (L5 k y) (L5 g (be j)) = 0 → bf y (be j) = 0 ∧ L5 g (be j) = L5 k (be j) := by
    intro g j h
    rw [← L5_b g⁻¹, (L5_i g _).2, ← Module.End.mul_apply, ← map_mul] at h
    obtain ⟨h2, h3⟩ := T3 _ hy h
    rw [mul_inv_rev, inv_inv, map_mul, Module.End.mul_apply] at h3
    exact ⟨h2, by rw [← (L5_i k (L5 g (be j))).1, h3]⟩
  obtain ⟨j0, hj⟩ := CC_u hy
  obtain ⟨h2, h3⟩ := h1 g j h
  obtain ⟨h4, h5⟩ := h1 g' j' h'
  obtain rfl := hj j h2
  obtain rfl := hj j' h4
  exact ⟨rfl, h3.trans h5.symm⟩
lemma pl_c {A : Type} [TopologicalSpace A] [PreconnectedSpace A] (F : C(A, EE)) (hF : ∀ a, (F a).1 ∈ BB)
    {a0 g j} (h : bf (F a0).1 (L5 g (be j)) = 0) (a) : bf (F a).1 (L5 g (be j)) = 0 := by
  have hc : Continuous fun a => (F a).1 := continuous_subtype_val.comp F.continuous
  have : IsClopen {a | bf (F a).1 (L5 g (be j)) = 0} := by
    refine ⟨isClosed_eq ((bf_n _).comp hc) continuous_const, isOpen_iff_mem_nhds.2 fun a ha => ?_⟩
    obtain ⟨g', j', h1⟩ := loc1 (F a).2.1
    have h2 := (h1.self_of_nhds.2 (F a).2.1).1 (hF a)
    filter_upwards [hc.continuousAt.eventually h1] with b hb
    exact (pl_u (F a).2.1 ha h2).2 ▸ (hb.2 (F b).2.1).1 (hF b)
  exact Set.eq_univ_iff_forall.1 (this.eq_univ ⟨a0, h⟩) a
abbrev D5 := DihedralGroup 5
def R4 : M4.Group →* D5 := (MonoidHom.fst _ _).comp (R5.comp j4)
def r4 (i : Fin 4) : D5 := .sr (i.1 : ZMod 5)
@[simp] lemma R4_s (i) : R4 (s4 i) = r4 i := by
  change (R5 (j4 (s4 i))).1 = _
  rw [j4_s, R5_s]
  revert i; decide
lemma R4_k (g) : R4 (k4 g) = (R5 g).1 := by
  have : R4.comp k4 = (MonoidHom.fst _ _).comp R5 := c5.ext_simple fun i => by
    rw [MonoidHom.comp_apply, k4_s, MonoidHom.comp_apply, R5_s]
    split_ifs with h
    · rw [R4_s]
      revert i; decide
    · rw [map_one]
      revert i; decide
  exact DFunLike.congr_fun this g
lemma sj {k l : Fin 4} (h : k ≠ l) (d : D5) : ∃ g ∈ Subgroup.closure {s4 k, s4 l}, R4 g = d := by
  have : ∀ k l : Fin 4, k ≠ l → ∀ d, ∃ m : Fin 5, ∃ e : Fin 2, (r4 k * r4 l) ^ m.1 * r4 k ^ e.1 = d := by
    intro k; fin_cases k <;> decide +kernel
  obtain ⟨m, e, rfl⟩ := this k l h d
  have h1 : s4 k ∈ Subgroup.closure {s4 k, s4 l} := Subgroup.subset_closure (by simp)
  have h2 : s4 l ∈ Subgroup.closure {s4 k, s4 l} := Subgroup.subset_closure (by simp)
  exact ⟨(s4 k * s4 l) ^ m.1 * s4 k ^ e.1, mul_mem (pow_mem (mul_mem h1 h2) _) (pow_mem h1 _), by
    rw [map_mul, map_pow, map_mul, map_pow, R4_s, R4_s]⟩
def WJ (j : Fin 3) : Subgroup M4.Group := Subgroup.closure (s4 '' {i | i ≠ j.succ})
lemma WJ_1 {j g} (h : g ∈ WJ j) : L5 (j4 g) (be j) = be j := by
  induction h using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i, hi, rfl⟩ := hx
    rw [j4_s, L5_s]
    apply rf_z
    rw [bf_c, bf_ab, if_neg (show ¬ i.castSucc = (4 : Fin 5) from (Fin.castSucc_lt_last i).ne), if_neg]
    intro h
    exact hi (Fin.ext (by simpa using h))
  | one => simp
  | mul x y _ _ h1 h2 => rw [map_mul, map_mul, Module.End.mul_apply, h2, h1]
  | inv x _ h => conv_lhs => rw [← h, map_inv, (L5_i _ _).2]
lemma WJ_2 {j g} (h : L5 g (be j) = be j) : k4 g ∈ WJ j := by
  have h1 : ∀ i, bf (be j) (al i) ≤ 0 := fun i => bf_c (be j) _ ▸ al_be i j
  have h2 := (T1 g h1 (h.symm ▸ h1)).2
  refine (Subgroup.closure_le ((WJ j).comap k4)).2 ?_ h2
  rintro _ ⟨i, hi, rfl⟩
  have ht := tt_f
  have hs := gs_f
  have hi : bf (be j) (al i) = 0 := hi
  rw [bf_c, bf_ab] at hi
  change k4 (s5 i) ∈ WJ j
  rw [k4_s]
  split_ifs with h3
  · refine Subgroup.subset_closure ⟨_, fun h4 => ?_, rfl⟩
    rw [if_neg (by rintro rfl; exact absurd h3 (by decide)), if_pos (by simpa using congrArg Fin.val h4)] at hi
    linarith
  · exact one_mem _
lemma WJ_3 (j) (d : D5) : ∃ g ∈ WJ j, R4 g = d := by
  have : ∀ j : Fin 3, ∃ k l : Fin 4, k ≠ l ∧ k ≠ j.succ ∧ l ≠ j.succ := by decide
  obtain ⟨k, l, h, h1, h2⟩ := this j
  obtain ⟨g, hg, h3⟩ := sj h d
  refine ⟨g, Subgroup.closure_mono ?_ hg, h3⟩
  rintro _ (rfl | rfl)
  exacts [⟨k, h1, rfl⟩, ⟨l, h2, rfl⟩]
lemma gm_e : ∃ gm : EE → M5.Group, (∀ k x, R5 k = 1 → gm (k • x) = k * gm x) ∧ (∀ x, R4 (k4 (gm x)) = 1) ∧
    ∀ (x : EE) g j, bf x.1 (L5 g (be j)) = 0 → L5 (gm x) (be j) = L5 g (be j) := by
  have h1 : ∀ m : M0, ∃ e : M5.Group, ∃ y : EE, (R5 e).1 = 1 ∧ pr (e • y) = m ∧
      ∀ g j, bf y.1 (L5 g (be j)) = 0 → L5 g (be j) = be j := by
    intro m
    obtain ⟨x, rfl⟩ := pr_s m
    by_cases hx : x.1 ∈ BB
    · obtain ⟨g, j, h⟩ := hx
      obtain ⟨s, hs, h2⟩ := WJ_3 j (R5 g).1
      refine ⟨g * j4 s⁻¹, (g * j4 s⁻¹)⁻¹ • x, ?_, by rw [smul_inv_smul], fun g' j' h' => ?_⟩
      · rw [map_mul, Prod.fst_mul, ← h2]
        change R4 s * R4 s⁻¹ = 1
        rw [← map_mul, mul_inv_cancel, map_one]
      · obtain ⟨rfl, h3⟩ := pl_u (g := 1) ((g * j4 s⁻¹)⁻¹ • x).2.1 (j := j) (by
          rw [smE, L5_c, inv_inv, map_mul, Module.End.mul_apply, map_one, Module.End.one_apply, WJ_1 (inv_mem hs), h]) h'
        rw [← h3]; simp
    · exact ⟨1, x, by simp, by simp, fun g j h => absurd ⟨g, j, h⟩ hx⟩
  choose e y he hy hu using h1
  have h2 : ∀ x : EE, ∃ k, R5 k = 1 ∧ k • e (pr x) • y (pr x) = x := fun x => by
    obtain ⟨k, hk, h⟩ := pr_e.1 (hy (pr x))
    exact ⟨k, hk, Subtype.ext h⟩
  choose κ hκ hk using h2
  refine ⟨fun x => κ x * e (pr x), fun k x h => ?_, fun x => ?_, fun x g j h => ?_⟩
  · have h3 : pr (k • x) = pr x := (pr_e.2 ⟨k, h, rfl⟩).symm
    have h4 := hk (k • x)
    simp only
    rw [h3] at h4 ⊢
    have h6 : ((κ (k • x))⁻¹ * (k * κ x)) • e (pr x) • y (pr x) = e (pr x) • y (pr x) := by
      rw [mul_smul, mul_smul, hk x, inv_smul_eq_iff, h4]
    have h5 := inv_mul_eq_one.1 (fre (e (pr x) • y (pr x)).2.1 (by simp [hκ, h]) (congrArg Subtype.val h6))
    rw [h5, mul_assoc]
  · rw [R4_k, map_mul, hκ, Prod.fst_mul, he]; simp
  · have h3 := hk x
    have h4 := hu (pr x) ((κ x * e (pr x))⁻¹ * g) j (by
      rw [map_mul, Module.End.mul_apply, ← L5_c, ← smE, mul_smul, h3, h])
    rw [map_mul, Module.End.mul_apply] at h4
    conv_lhs => rw [← h4, (L5_i _ _).1]
end u7
section u8
lemma be_f (j : Fin 3) : be j 0 = 1 ∧ be j 3 ≠ 0 := by
  have := tt_f.1.ne'
  fin_cases j <;> simp [be, this]
def lf (j : Fin 3) (u : ℂ) : V4 := ![1, u.re, u.im, (1 - be j 1 * u.re - be j 2 * u.im) / be j 3]
lemma lf_b (j u) : bf (lf j u) (be j) = 0 := by
  obtain ⟨h1, h2⟩ := be_f j
  simp [bf_d, lf, h1]
  field_simp
  ring
lemma lf_e {j} {y : V4} (hy : 0 < y 0) (h : bf y (be j) = 0) : lf j ⟨y 1 / y 0, y 2 / y 0⟩ = (y 0)⁻¹ • y := by
  obtain ⟨h1, h2⟩ := be_f j
  rw [bf_d, h1] at h
  ext k
  fin_cases k <;> simp [lf]
  · field_simp
  · field_simp
  · field_simp
  · field_simp
    linarith
lemma lf_n (j) : Continuous (lf j) := by
  refine continuous_pi fun k => ?_
  fin_cases k <;> simp [lf] <;> fun_prop
lemma hC {K : Set ℂ} (h1 : Convex ℝ K) (h2 : IsOpen K) (h3 : Bornology.IsBounded K) (h4 : K.Nonempty) :
    Nonempty (ℂ ≃ₜ K) := by
  obtain ⟨h, h5, -⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall h1 (h2.interior_eq.symm ▸ h4) h3
  rw [h2.interior_eq] at h5
  exact ⟨Homeomorph.unitBall.trans ((Homeomorph.setCongr h5.symm).trans (h.image K).symm)⟩
lemma XX_a {x y : V4} (hx : x ∈ XX) (hy : y ∈ XX) : x + y ∈ XX := by
  have := XX_s (XX_c hx hy (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)) (c := 2) (by norm_num)
  convert this using 1
  module
lemma hP0 (j : Fin 3) : Nonempty (ℂ ≃ₜ {x : EE | bf x.1 (be j) = 0}) := by
  have hK : Convex ℝ {u : ℂ | lf j u ∈ XX} := by
    intro u hu v hv a b ha hb hab
    have : lf j (a • u + b • v) = a • lf j u + b • lf j v := by
      have h2 := (be_f j).2
      ext k
      fin_cases k <;> simp [lf]
      · exact hab.symm
      · field_simp
        linear_combination (-1 : ℝ) * hab
    rw [mem_ofPred_eq, this]
    exact XX_c hu hv ha hb hab
  have hn := lf_n j
  have h1 : IsOpen {u : ℂ | lf j u ∈ XX} := by
    refine isOpen_iff_mem_nhds.2 fun u hu => ?_
    obtain ⟨g', j', h1⟩ := loc1 (show lf j u ∈ XX from hu)
    have h2 := (h1.self_of_nhds.2 hu).1 ⟨1, j, by simpa using lf_b j u⟩
    have h3 := (pl_u (g := 1) hu (by simpa using lf_b j u) h2).2
    rw [map_one, Module.End.one_apply] at h3
    filter_upwards [hn.continuousAt.eventually h1] with v hv
    exact hv.1.2 (by rw [← h3, lf_b])
  have h2 : Bornology.IsBounded {u : ℂ | lf j u ∈ XX} := by
    refine (isBounded_ball (x := (0 : ℂ)) (r := 1)).subset fun u hu => ?_
    have h3 := (XX_t hu).2
    rw [bf_d] at h3
    rw [mem_ball_zero_iff, ← sq_lt_one_iff₀ (norm_nonneg _), ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [lf, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h3
    nlinarith [mul_self_nonneg ((1 - be j 1 * u.re - be j 2 * u.im) / be j 3)]
  have h3 : ∀ y ∈ XX, bf y (be j) = 0 → lf j ⟨y 1 / y 0, y 2 / y 0⟩ ∈ XX := fun y hy h => by
    rw [lf_e (XX_t hy).1 h]
    exact XX_s hy (inv_pos.2 (XX_t hy).1)
  obtain ⟨y1, -, y3⟩ := yj_f j
  obtain ⟨Φ⟩ := hC hK h1 h2 ⟨_, h3 _ (CC_X y1) y3⟩
  refine ⟨Φ.trans
    { toFun := fun u => ⟨⟨nz (lf j u.1), nz_X u.2⟩, by simp [nz, lf_b]⟩
      invFun := fun x => ⟨_, h3 x.1.1 x.1.2.1 x.2⟩
      left_inv := fun u => ?_
      right_inv := fun x => ?_
      continuous_toFun := ?_
      continuous_invFun := ?_ }⟩
  · have h4 : 0 < √(-bf (lf j u.1) (lf j u.1)) := Real.sqrt_pos.2 (by linarith [(XX_t u.2).2])
    have h5 : lf j u.1 0 = 1 := rfl
    have h6 : lf j u.1 1 = u.1.re := rfl
    have h7 : lf j u.1 2 = u.1.im := rfl
    ext1
    apply Complex.ext <;> simp only [nz, Pi.smul_apply, smul_eq_mul, h5, h6, h7] <;> field_simp
  · ext1; ext1
    change nz (lf j ⟨_, _⟩) = x.1.1
    rw [lf_e (XX_t x.1.2.1).1 x.2, nz_e x.1.2 (inv_pos.2 (XX_t x.1.2.1).1)]
  · exact Continuous.subtype_mk (Continuous.subtype_mk ((nz_n fun x hx => (XX_t hx).2).comp_continuous
      (hn.comp continuous_subtype_val) fun u => u.2) _) _
  · refine Continuous.subtype_mk ?_ _
    have hc : ∀ k, Continuous fun x : {x : EE | bf x.1 (be j) = 0} => x.1.1 k := fun k =>
      (continuous_apply k).comp (continuous_subtype_val.comp continuous_subtype_val)
    have h5 := fun k => (hc k).div (hc 0) fun x => (XX_t x.1.2.1).1.ne'
    exact Complex.equivRealProdCLM.symm.continuous.comp ((h5 1).prodMk (h5 2))
lemma hP (g j) : Nonempty (ℂ ≃ₜ {x : EE | bf x.1 (L5 g (be j)) = 0}) := by
  obtain ⟨Φ⟩ := hP0 j
  have hc : ∀ g, Continuous fun x : EE => g • x := fun g => Continuous.subtype_mk ((L5_n g).comp continuous_subtype_val) _
  refine ⟨Φ.trans
    { toFun := fun x => ⟨g • x.1, by rw [mem_ofPred_eq, smE, L5_b]; exact x.2⟩
      invFun := fun x => ⟨g⁻¹ • x.1, by rw [mem_ofPred_eq, smE, L5_c, inv_inv]; exact x.2⟩
      left_inv := fun x => by simp
      right_inv := fun x => by simp
      continuous_toFun := continuous_induced_rng.2 ((hc g).comp continuous_subtype_val)
      continuous_invFun := continuous_induced_rng.2 ((hc g⁻¹).comp continuous_subtype_val) }⟩
def SW (w : V4) : Subgroup M5.Group where
  carrier := {k | R5 k = 1 ∧ L5 k w = w}
  one_mem' := by simp
  mul_mem' := by rintro a b ⟨h1, h2⟩ ⟨h3, h4⟩; simp [h1, h3, h2, h4]
  inv_mem' := by
    rintro a ⟨h1, h2⟩
    exact ⟨by simp [h1], by conv_lhs => rw [← h2, (L5_i _ _).2]⟩
lemma pw_o (g j) {O : Set EE} (hO : IsOpen O) :
    IsOpen {m : ↥B0 | ∃ x ∈ O, bf x.1 (L5 g (be j)) = 0 ∧ pr x = m.1} := by
  refine isOpen_iff_mem_nhds.2 fun m ⟨x, hx, h, hm⟩ => ?_
  obtain ⟨g', j', h1⟩ := loc1 x.2.1
  have h2 := (pl_u x.2.1 h ((h1.self_of_nhds.2 x.2.1).1 ⟨g, j, h⟩)).2
  have h3 := pr_o.image_mem_nhds (Filter.inter_mem (hO.mem_nhds hx)
    (continuous_subtype_val.continuousAt.eventually h1))
  rw [hm] at h3
  filter_upwards [continuous_subtype_val.continuousAt.eventually h3] with m' ⟨v, ⟨h4, h5⟩, h6⟩
  exact ⟨v, h4, h2 ▸ (h5.2 v.2.1).1 (B0_i.1 (h6 ▸ m'.2)), h6⟩
theorem pch {gm : EE → M5.Group} (h1 : ∀ k x, R5 k = 1 → gm (k • x) = k * gm x) {τ0 : C(I, ↥B0) → M5.Group}
    (hτ : ∀ (γ : C(I, ↥B0)) (π : C(I, EE)), (∀ t, (γ t).1 = pr (π t)) → τ0 γ = (gm (π 0))⁻¹ * gm (π 1))
    (m : ↥B0) : ∃ P : PCh ↥B0 τ0, m ∈ range P.p ∧ IsClosed (range P.p) := by
  obtain ⟨x, hx, hxm⟩ := m.2
  obtain ⟨g, j, h2⟩ := hx
  obtain ⟨Φ⟩ := hP g j
  set w := L5 g (be j) with hw
  have h3 : ∀ {k} {x : EE}, R5 k = 1 → bf x.1 w = 0 → bf (k • x).1 w = 0 → k ∈ SW w := by
    intro k x hk h4 h5
    refine ⟨hk, ?_⟩
    rw [hw, ← Module.End.mul_apply, ← map_mul]
    exact (pl_u (k • x).2.1 (by rw [map_mul, Module.End.mul_apply, smE, L5_b, h4]) h5).2
  have h4 : ∀ k ∈ SW w, ∀ x : EE, bf x.1 w = 0 → bf (k • x).1 w = 0 := fun k hk x h => by
    rw [← hk.2, smE, L5_b, h]
  have hc : ∀ g, Continuous fun x : EE => g • x := fun g =>
    Continuous.subtype_mk ((L5_n g).comp continuous_subtype_val) _
  let ac : SW w → ℂ → ℂ := fun k z => Φ.symm ⟨k.1 • (Φ z).1, h4 _ k.2 _ (Φ z).2⟩
  have hac : ∀ k z, (Φ (ac k z)).1 = k.1 • (Φ z).1 := fun k z => by simp [ac]
  have hi : ∀ {z z'}, (Φ z).1 = (Φ z').1 → z = z' := fun h => Φ.injective (Subtype.ext h)
  have hm : ∀ k k' z, ac (k * k') z = ac k (ac k' z) := fun k k' z => hi (by
    rw [hac, hac, hac, Subgroup.coe_mul, mul_smul])
  have h1' : ∀ z, ac 1 z = z := fun z => hi (by rw [hac, Subgroup.coe_one, one_smul])
  have hac' : ∀ k, Continuous (ac k) := fun k => Φ.symm.continuous.comp
    (continuous_induced_rng.2 ((hc k.1).comp (continuous_subtype_val.comp Φ.continuous)))
  let act : SW w →* (ℂ ≃ₜ ℂ) :=
    { toFun := fun k => ⟨⟨ac k, ac k⁻¹, fun z => by rw [← hm, inv_mul_cancel, h1'],
        fun z => by rw [← hm, mul_inv_cancel, h1']⟩, hac' k, hac' k⁻¹⟩
      map_one' := Homeomorph.ext h1'
      map_mul' := fun k k' => Homeomorph.ext (hm k k') }
  have hf : ∀ (k : SW w) z, ac k z = z → k = 1 := fun k z h =>
    Subtype.ext (fre (Φ z).1.2.1 k.2.1 (by rw [← smE, ← hac, h]))
  let p : C(ℂ, ↥B0) := ⟨fun z => ⟨pr (Φ z).1, B0_i.2 ⟨g, j, (Φ z).2⟩⟩,
    Continuous.subtype_mk (pr_n.comp (continuous_subtype_val.comp Φ.continuous)) _⟩
  have hp : ∀ z z', p z = p z' → ∃ k, ac k z = z' := fun z z' h => by
    obtain ⟨k, hk, h5⟩ := pr_e.1 (congrArg Subtype.val h)
    have h6 : k • (Φ z).1 = (Φ z').1 := Subtype.ext h5
    exact ⟨⟨k, h3 hk (Φ z).2 (h6 ▸ (Φ z').2)⟩, hi (by rw [hac, h6])⟩
  have h6 : Continuous fun z => (Φ z).1.1 := continuous_subtype_val.comp (continuous_subtype_val.comp Φ.continuous)
  have pf : PD act := by
    refine ⟨fun K hK => ?_, fun k hk n hn h => ?_⟩
    · have := (hK.prod hK).induction_on (p := fun S => {k : SW w | ∃ a, (a, ac k a) ∈ S}.Finite) (by simp)
        (fun s t hst ht => ht.subset fun k ⟨a, h⟩ => ⟨a, hst h⟩)
        (fun s t hs ht => (hs.union ht).subset fun k ⟨a, h⟩ => h.elim (fun h => .inl ⟨a, h⟩) fun h => .inr ⟨a, h⟩)
        fun ⟨z, z'⟩ _ => by
          obtain ⟨U, hU, V, hV, h5⟩ := NN (Φ z).1.2.1 (Φ z').1.2.1
          refine ⟨_, mem_nhdsWithin_of_mem_nhds (prod_mem_nhds (h6.continuousAt hU) (h6.continuousAt hV)), ?_⟩
          have h7 : ∀ k ∈ {k : SW w | ∃ a, (a, ac k a) ∈ ((fun z => (Φ z).1.1) ⁻¹' U) ×ˢ ((fun z => (Φ z).1.1) ⁻¹' V)},
              ac k z = z' := by
            rintro k ⟨a, h, h'⟩
            refine hi (Subtype.ext ?_)
            rw [hac]
            refine h5 k.1 _ h (Φ a).1.2.1 ?_
            rw [← smE, ← hac]
            exact h'
          refine Set.Subsingleton.finite fun k hk k' hk' => ?_
          rw [← inv_mul_eq_one]
          exact hf _ z (by rw [hm, h7 k' hk', ← h7 k hk, ← hm, inv_mul_cancel, h1'])
      refine this.subset ?_
      rintro k ⟨_, ⟨a, ha, rfl⟩, h⟩
      exact ⟨a, ha, h⟩
    · obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have h5 : ∀ m, ∑ i ∈ Finset.range (m + 1), L5 (k.1 ^ i) (Φ 0).1.1 ∈ XX := fun m => by
        induction m with
        | zero => simpa using (Φ 0).1.2.1
        | succ m ih => rw [Finset.sum_range_succ]; exact XX_a ih (XX_g (Φ 0).1.2.1 _)
      refine hk (Subtype.ext (fre (h5 n) k.2.1 ?_))
      have h7 : k.1 ^ (n + 1) = 1 := congrArg Subtype.val h
      have h8 := Finset.sum_range_succ (fun i => L5 (k.1 ^ i) (Φ 0).1.1) (n + 1)
      rw [Finset.sum_range_succ', h7, pow_zero, add_left_inj] at h8
      conv_rhs => rw [← h8]
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [pow_succ', map_mul, Module.End.mul_apply]
  have po : IsOpenMap p := fun O hO => by
    obtain ⟨O1, hO1, h5⟩ := isOpen_induced_iff.1 (Φ.isOpenMap O hO)
    convert pw_o g j hO1 using 1
    ext m; constructor
    · rintro ⟨z, hz, rfl⟩
      have : Φ z ∈ Subtype.val ⁻¹' O1 := h5 ▸ mem_image_of_mem _ hz
      exact ⟨(Φ z).1, this, (Φ z).2, rfl⟩
    · rintro ⟨x, hx, h6, h7⟩
      have : (⟨x, h6⟩ : {x : EE | bf x.1 w = 0}) ∈ Φ '' O := h5 ▸ hx
      obtain ⟨z, hz, h8⟩ := this
      exact ⟨z, hz, Subtype.ext (by change pr (Φ z).1 = m.1; rw [h8, h7])⟩
  refine ⟨{ G := SW w, act := act, pd := pf, p := p, po := po, pe := fun z z' => ⟨hp z z', ?_⟩, free := hf, lift := ?_, mono := ?_ }, ?_, ?_⟩
  · rintro ⟨k, rfl⟩
    exact Subtype.ext (pr_e.2 ⟨k.1, k.2.1, congrArg Subtype.val (hac k z).symm⟩)
  · intro f hf z hz
    obtain ⟨F, h5, h7⟩ := lft pr_v ((⟨Subtype.val, continuous_subtype_val⟩ : C(↥B0, M0)).comp f) 0 (Φ z).1 (congrArg Subtype.val hz)
    have h8 := pl_c F (fun t => B0_i.1 (h7 t ▸ (f t).2)) (a0 := 0) (g := g) (j := j) (by rw [h5]; exact (Φ z).2)
    refine ⟨⟨fun t => Φ.symm ⟨F t, h8 t⟩, Φ.symm.continuous.comp (continuous_induced_rng.2 F.continuous)⟩, hi (by simp [h5]), fun t => Subtype.ext ?_⟩
    simp [p, h7]
  · intro η η' h h' h''
    have h5 : Continuous fun z => (Φ z).1 := continuous_subtype_val.comp Φ.continuous
    rw [hτ _ ⟨fun t => (Φ (η t)).1, h5.comp η.continuous⟩ (fun t => rfl), hτ _ ⟨fun t => (Φ (η' t)).1, h5.comp η'.continuous⟩ (fun t => rfl)] at h''
    simp only [ContinuousMap.coe_mk, h] at h''
    obtain ⟨k, hk⟩ := hp _ _ h'
    have h9 := h1 k.1 (Φ (η 1)).1 k.2.1
    rw [← hac, hk, mul_left_cancel h''] at h9
    have h10 : k = 1 := Subtype.ext (by simpa using h9)
    rw [← hk, h10, h1']
  · exact ⟨Φ.symm ⟨x, h2⟩, Subtype.ext (by simp [p, hxm])⟩
  · refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun m' hm' => ?_)
    obtain ⟨x', ⟨g', j', h5⟩, h7⟩ := m'.2
    refine Filter.mem_of_superset ((pw_o g' j' isOpen_univ).mem_nhds ⟨x', trivial, h5, h7⟩) ?_
    rintro _ ⟨v, -, h8, h9⟩ ⟨z, rfl⟩
    obtain ⟨k, hk, h10⟩ := pr_e.1 h9.symm
    refine hm' ⟨Φ.symm ⟨k⁻¹ • x', ?_⟩, Subtype.ext ?_⟩
    · rw [mem_ofPred_eq, smE, L5_c, inv_inv, hw, ← Module.End.mul_apply, ← map_mul, ← (pl_u v.2.1 h8 (by
        rw [← h10, map_mul, Module.End.mul_apply, L5_b]; exact (Φ z).2)).2, h5]
    · change pr (Φ _).1 = _
      rw [Homeomorph.apply_symm_apply, ← h7]
      exact pr_e.2 ⟨k, hk, by rw [smE, (L5_i _ _).1]⟩
end u8
section u10
structure Hz where
  a : ZMod 2
  b : ZMod 2
  c : ZMod 2
  deriving DecidableEq, Fintype
instance : Mul Hz := ⟨fun u v => ⟨u.a + v.a, u.b + v.b, u.c + v.c + u.a * v.b⟩⟩
instance : One Hz := ⟨⟨0, 0, 0⟩⟩
instance : Inv Hz := ⟨fun u => ⟨u.a, u.b, u.c + u.a * u.b⟩⟩
instance : Group Hz where
  mul_assoc u v w := by
    change Hz.mk _ _ _ = Hz.mk _ _ _
    congr 1
    · exact add_assoc u.a v.a w.a
    · exact add_assoc u.b v.b w.b
    · change u.c + v.c + u.a * v.b + w.c + (u.a + v.a) * w.b =
        u.c + (v.c + w.c + v.a * w.b) + u.a * (v.b + w.b)
      ring
  one_mul := by decide +kernel
  mul_one := by decide +kernel
  inv_mul_cancel := by decide +kernel
abbrev F3 := Multiplicative (ZMod 2 × ZMod 2 × ZMod 2)
abbrev H2 := Hz × Hz
def f3 : H2 →* F3 where
  toFun h := .ofAdd (h.1.a + h.2.a, h.1.b, h.2.b)
  map_one' := rfl
  map_mul' u v := by
    rw [← ofAdd_add]
    refine congrArg _ (Prod.ext ?_ rfl)
    change (u.1.a + v.1.a) + (u.2.a + v.2.a) = (u.1.a + u.2.a) + (v.1.a + v.2.a)
    ring
lemma noH (A B : Fin 5 → H2)
    (hA : ∀ k, f3 (A k) = .ofAdd (![0, 0, 0, 1, 1] k, ![1, 0, 0, 1, 0] k, 0))
    (hB : ∀ k, f3 (B k) = .ofAdd (0, ![0, 1, 0, 1, 0] k, ![1, 0, 0, 0, 1] k))
    (h1 : A 0 * A 3 * A 1 * A 4 * A 2 = 1) (h2 : A 0 * A 4 * A 3 * A 2 * A 1 = 1)
    (h3 : B 0 * B 2 * B 4 * B 1 * B 3 = 1) (h4 : B 0 * B 3 * B 1 * B 4 * B 2 = 1)
    (h5 : A 0 * (B 1)⁻¹ * A 1 * (B 2)⁻¹ * A 2 * (B 3)⁻¹ * A 3 * (B 4)⁻¹ * A 4 * (B 0)⁻¹ = 1) : False := by
  have eA : ∀ k, (A k).2.a = ![0, 0, 0, 1, 1] k + (A k).1.a ∧ (A k).1.b = ![1, 0, 0, 1, 0] k ∧ (A k).2.b = 0 := fun k => by
    have h := congrArg Multiplicative.toAdd (hA k)
    have h' : (A k).1.a + (A k).2.a = ![0, 0, 0, 1, 1] k := congrArg Prod.fst h
    refine ⟨?_, congrArg (fun t => t.2.1) h, congrArg (fun t => t.2.2) h⟩
    rw [← h', add_comm (A k).1.a, add_assoc, CharTwo.add_self_eq_zero, add_zero]
  have eB : ∀ k, (B k).2.a = (B k).1.a ∧ (B k).1.b = ![0, 1, 0, 1, 0] k ∧ (B k).2.b = ![1, 0, 0, 0, 1] k := fun k => by
    have h := congrArg Multiplicative.toAdd (hB k)
    have h' : (B k).1.a + (B k).2.a = 0 := congrArg Prod.fst h
    refine ⟨?_, congrArg (fun t => t.2.1) h, congrArg (fun t => t.2.2) h⟩
    rw [CharTwo.add_eq_zero] at h'
    exact h'.symm
  have a1 := congrArg (fun u : H2 => u.1.c) h1
  have a2 := congrArg (fun u : H2 => u.1.c) h2
  have a3 := congrArg (fun u : H2 => u.1.c) h3
  have a4 := congrArg (fun u : H2 => u.1.c) h4
  have b2 := congrArg (fun u : H2 => u.2.c) h2
  have b4 := congrArg (fun u : H2 => u.2.c) h4
  have b5 := congrArg (fun u : H2 => u.2.c) h5
  have p1 := congrArg (fun u : H2 => u.1.a) h1
  have p3 := congrArg (fun u : H2 => u.1.a) h3
  have Hz_m (u v : Hz) : u * v = ⟨u.a + v.a, u.b + v.b, u.c + v.c + u.a * v.b⟩ := rfl
  have Hz_i (u : Hz) : u⁻¹ = ⟨u.a, u.b, u.c + u.a * u.b⟩ := rfl
  have Hz_1 : (1 : Hz) = ⟨0, 0, 0⟩ := rfl
  simp only [Prod.fst_mul, Prod.snd_mul, Prod.snd_inv, Prod.fst_one, Prod.snd_one, Hz_m, Hz_i, Hz_1,
    (eA _).1, (eA _).2.1, (eA _).2.2, (eB _).1, (eB _).2.1, (eB _).2.2] at a1 a2 a3 a4 b2 b4 b5 p1 p3
  simp at a1 a2 a3 a4 b2 b4 b5 p1 p3
  grind
open scoped RegularWreathProduct
def cv (i : Fin 4) (k : ZMod 5) : ZMod 2 × ZMod 2 × ZMod 2 :=
  if i = 2 then ((![0, 0, 0, 1, 1] : Fin 5 → ZMod 2) k, (![1, 0, 0, 1, 0] : Fin 5 → ZMod 2) k, 0)
  else if i = 3 then (0, (![0, 1, 0, 1, 0] : Fin 5 → ZMod 2) k, (![1, 0, 0, 0, 1] : Fin 5 → ZMod 2) k) else 0
def wv {A : Type} [Group A] (s : ZMod 2 × ZMod 2 × ZMod 2 → A) (i : Fin 4) : A ≀ᵣ D5 :=
  ⟨fun | .r k => s (cv i (-k)) | .sr m => (s (cv i ((i.1 : ZMod 5) - m)))⁻¹, r4 i⟩
def sc (j : Fin 3) (t : ZMod 2 × ZMod 2 × ZMod 2) : H2 :=
  if j = 2 then (⟨0, t.2.1, 0⟩, ⟨t.1, t.2.2, 0⟩) else (⟨t.1, t.2.1, 0⟩, ⟨0, t.2.2, 0⟩)
def uH (j : Fin 3) (i : Fin 4) : H2 ≀ᵣ D5 := wv (sc j) (if i = j.succ then 0 else i)
def uF (i : Fin 4) : F3 ≀ᵣ D5 := wv Multiplicative.ofAdd i
lemma uF_l : ∀ i i' : Fin 4, (uF i * uF i') ^ m4 i i' = 1 := by
  have : ∀ i i' : Fin 4, (∀ x, ((uF i * uF i') ^ m4 i i').left x = 1) ∧
      ((uF i * uF i') ^ m4 i i').right = 1 := by
    intro i i'; fin_cases i <;> fin_cases i' <;> decide +kernel
  exact fun i i' => RegularWreathProduct.ext (funext (this i i').1) (this i i').2
lemma uH_l : ∀ j, ∀ i i' : Fin 4, (uH j i * uH j i') ^ m4 i i' = 1 := by
  have : ∀ j, ∀ i i' : Fin 4, (∀ x, ((uH j i * uH j i') ^ m4 i i').left x = 1) ∧
      ((uH j i * uH j i') ^ m4 i i').right = 1 := by
    intro j i i'; fin_cases j <;> fin_cases i <;> fin_cases i' <;> decide +kernel
  exact fun j i i' => RegularWreathProduct.ext (funext (this j i i').1) (this j i i').2
def VF : M4.Group →* F3 ≀ᵣ D5 := c4.lift ⟨_, uF_l⟩
def VH (j : Fin 3) : M4.Group →* H2 ≀ᵣ D5 := c4.lift ⟨_, uH_l j⟩
lemma VF_s (i) : VF (s4 i) = uF i := c4.lift_apply_simple uF_l i
lemma VH_s (j i) : VH j (s4 i) = uH j i := c4.lift_apply_simple (uH_l j) i
lemma VF_r (g) : (VF g).right = R4 g := by
  have : RegularWreathProduct.rightHom.comp VF = R4 := c4.ext_simple fun i => by
    rw [MonoidHom.comp_apply, VF_s, R4_s]; rfl
  exact DFunLike.congr_fun this g
def ps (g : M4.Group) : F3 := (VF g).left 1
lemma ps_m {g} (h : R4 g = 1) (g') : ps (g * g') = ps g * ps g' := by
  rw [ps, map_mul, RegularWreathProduct.mul_left, Pi.mul_apply, VF_r, h]
  simp [ps]
lemma VH_f {j g} (h : g ∈ WJ j) : (∀ x, f3 ((VH j g).left x) = (VF g).left x) ∧ (VH j g).right = R4 g := by
  induction h using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i, hi, rfl⟩ := hx
    rw [VH_s, VF_s, R4_s]
    have : ∀ (j : Fin 3) (i : Fin 4), i ≠ j.succ → (∀ x, f3 ((uH j i).left x) = (uF i).left x) ∧
      (uH j i).right = r4 i := by decide +kernel
    exact this j i hi
  | one => simp
  | mul x y _ _ h1 h2 =>
    refine ⟨fun t => ?_, by rw [map_mul, RegularWreathProduct.mul_right, h1.2, h2.2, map_mul]⟩
    rw [map_mul, map_mul, RegularWreathProduct.mul_left, RegularWreathProduct.mul_left, Pi.mul_apply, Pi.mul_apply,
      map_mul, h1.1, h2.1, h1.2, VF_r]
  | inv x _ h =>
    refine ⟨fun t => ?_, by rw [map_inv, RegularWreathProduct.inv_right, h.2, map_inv]⟩
    rw [map_inv, map_inv, RegularWreathProduct.inv_left, RegularWreathProduct.inv_left, h.2, VF_r]
    simp [h.1]
lemma lft_b (j) : ∃ v : M4.Group → H2, (∀ g s k, R4 k = 1 → R4 s = 1 → s ∈ WJ j →
    (v (k * g))⁻¹ * v (k * g * s) = (v g)⁻¹ * v (g * s)) ∧ ∀ g, R4 g = 1 → f3 (v g) = ps g := by
  let K : Subgroup M4.Group := R4.ker ⊓ WJ j
  let c : M4.Group → M4.Group := fun g => (QuotientGroup.mk g : M4.Group ⧸ K).out
  have hc : ∀ g, (c g)⁻¹ * g ∈ K := fun g => by
    obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul K g
    have : c g = g * h := hh
    rw [this]; simp
  have hc' : ∀ g, ∀ s ∈ K, c (g * s) = c g := fun g s hs => by
    simp only [c]
    rw [QuotientGroup.mk_mul_of_mem g hs]
  let e : F3 → H2 := fun t => (⟨t.toAdd.1, t.toAdd.2.1, 0⟩, ⟨0, t.toAdd.2.2, 0⟩)
  have he : ∀ t, f3 (e t) = t := by decide +kernel
  have hm : ∀ s ∈ K, ∀ s', (VH j (s * s')).left 1 = (VH j s).left 1 * (VH j s').left 1 := fun s hs s' => by
    rw [map_mul, RegularWreathProduct.mul_left, Pi.mul_apply, (VH_f hs.2).2, show R4 s = 1 from hs.1]
    simp
  have hv : ∀ g, ∀ s ∈ K, e (ps (c (g * s))) * (VH j ((c (g * s))⁻¹ * (g * s))).left 1 =
      e (ps (c g)) * (VH j ((c g)⁻¹ * g)).left 1 * (VH j s).left 1 := fun g s hs => by
    rw [hc' g s hs, ← mul_assoc, hm _ (hc g), mul_assoc]
  refine ⟨fun g => e (ps (c g)) * (VH j ((c g)⁻¹ * g)).left 1, fun g s k _ h1 h2 => ?_, fun g hg => ?_⟩
  · simp only
    rw [hv _ s ⟨h1, h2⟩, hv _ s ⟨h1, h2⟩, inv_mul_cancel_left, inv_mul_cancel_left]
  · have h3 : R4 (c g) = 1 := by
      have : R4 ((c g)⁻¹ * g) = 1 := (hc g).1
      rw [map_mul, hg, mul_one, map_inv, inv_eq_one] at this
      exact this
    simp only
    rw [map_mul, he, (VH_f (hc g).2).1]
    change ps (c g) * ps _ = _
    rw [← ps_m h3, mul_inv_cancel_left]
lemma rel5 {G : Type} [Group G] {T u v : G} (h : T ^ 5 = 1) (h1 : u ^ 5 = 1) (h2 : (u * T) ^ 5 = 1) (h3 : v ^ 5 = 1)
    (h4 : (v * T) ^ 5 = 1) (h5 : (u * v⁻¹) ^ 5 = 1) (A B : Fin 5 → G) (hA : ∀ k, A k = T ^ k.1 * (u * T ^ 2) * (T ^ k.1)⁻¹)
    (hB : ∀ k, B k = T ^ k.1 * (v * T ^ 3) * (T ^ k.1)⁻¹) :
    A 0 * A 3 * A 1 * A 4 * A 2 = 1 ∧ A 0 * A 4 * A 3 * A 2 * A 1 = 1 ∧ B 0 * B 2 * B 4 * B 1 * B 3 = 1 ∧
      B 0 * B 3 * B 1 * B 4 * B 2 = 1 ∧
      A 0 * (B 1)⁻¹ * A 1 * (B 2)⁻¹ * A 2 * (B 3)⁻¹ * A 3 * (B 4)⁻¹ * A 4 * (B 0)⁻¹ = 1 := by
  have hT : ∀ x, T * (T * (T * (T * (T * x)))) = x := fun x => by
    have : T * (T * (T * (T * (T * x)))) = T ^ 5 * x := by simp only [pow_succ, pow_zero, one_mul, mul_assoc]
    rw [this, h, one_mul]
  have hT' : ∀ x, T⁻¹ * (T⁻¹ * (T⁻¹ * (T⁻¹ * (T⁻¹ * x)))) = x := fun x => by
    have := hT (T⁻¹ * (T⁻¹ * (T⁻¹ * (T⁻¹ * (T⁻¹ * x)))))
    simp only [mul_inv_cancel_left] at this
    exact this.symm
  simp only [pow_succ, pow_zero, one_mul, mul_assoc] at h1 h2 h3 h4 h5
  simp only [hA, hB, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 5).1 = 3 from rfl,
    show (4 : Fin 5).1 = 4 from rfl, pow_succ, pow_zero, one_mul, mul_assoc, mul_inv_rev, inv_one, mul_one,
    mul_inv_cancel_left, inv_mul_cancel_left, inv_inv, mul_inv_cancel, hT, hT', h1, h2, h3, h4, h5, true_and]
lemma no_l : ¬ ∃ χ : R4.ker →* H2, ∀ γ, f3 (χ γ) = ps γ.1 := by
  rintro ⟨χ, hχ⟩
  have hp : ∀ i j : Fin 4, i ≠ j → (s4 i * s4 j) ^ 5 = 1 := fun i j h => by
    have := c4.simple_mul_simple_pow i j
    rwa [show M4 i j = 5 from if_neg h] at this
  have hs : ∀ i, s4 i * s4 i = 1 := c4.simple_mul_simple_self
  let T := s4 0 * s4 1
  have k1 : ∀ k : Fin 5, R4 (T ^ k.1 * (s4 2 * s4 0 * T ^ 2) * (T ^ k.1)⁻¹) = 1 := by
    simp only [T, map_mul, map_pow, map_inv, R4_s]
    decide
  have k2 : ∀ k : Fin 5, R4 (T ^ k.1 * (s4 3 * s4 0 * T ^ 3) * (T ^ k.1)⁻¹) = 1 := by
    simp only [T, map_mul, map_pow, map_inv, R4_s]
    decide
  obtain ⟨r1, r2, r3, r4, r5⟩ := rel5 (T := T) (u := s4 2 * s4 0) (v := s4 3 * s4 0) (hp 0 1 (by decide)) (hp 2 0 (by decide))
    (by rw [mul_assoc, ← mul_assoc (s4 0), hs, one_mul]; exact hp 2 1 (by decide)) (hp 3 0 (by decide))
    (by rw [mul_assoc, ← mul_assoc (s4 0), hs, one_mul]; exact hp 3 1 (by decide))
    (by rw [mul_inv_rev, c4.inv_simple, c4.inv_simple, mul_assoc, ← mul_assoc (s4 0), hs, one_mul]; exact hp 2 3 (by decide)) _ _
    (fun _ => rfl) (fun _ => rfl)
  have e : ∀ {x : R4.ker}, x.1 = 1 → χ x = 1 := fun {x} h => by rw [show x = 1 from Subtype.ext h, map_one]
  refine noH (fun k => χ ⟨_, k1 k⟩) (fun k => χ ⟨_, k2 k⟩) (fun k => ?_) (fun k => ?_) ?_ ?_ ?_ ?_ ?_
  · rw [hχ]
    simp only [ps, T, map_mul, map_pow, map_inv, VF_s]
    revert k; decide
  · rw [hχ]
    simp only [ps, T, map_mul, map_pow, map_inv, VF_s]
    revert k; decide
  all_goals simp only [← map_mul, ← map_inv]
  exacts [e r1, e r2, e r3, e r4, e r5]
end u10
section u9
abbrev G4 : Subgroup M4.Group := R4.ker
lemma R5_j (g : M4.Group) : R5 (j4 g) = (R4 g, 1) := by
  have : R5.comp j4 = (MonoidHom.inl D5 (Multiplicative (ZMod 2))).comp R4 := c4.ext_simple fun i => by
    rw [MonoidHom.comp_apply, j4_s, R5_s, MonoidHom.comp_apply, R4_s]
    revert i; decide
  exact DFunLike.congr_fun this g
lemma UU_X {x : V4} (h : x ∈ UU) : x ∈ XX := by
  obtain ⟨g, y, hy, rfl⟩ := h
  exact ⟨j4 g, y, hy.1, rfl⟩
lemma UU_s {x : V4} (h : x ∈ UU) {c : ℝ} (hc : 0 < c) : c • x ∈ UU := by
  obtain ⟨g, y, hy, rfl⟩ := h
  refine ⟨g, c • y, ⟨CC_s hy.1 hc, ?_⟩, by simp⟩
  have := hy.2
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  nlinarith
lemma UU_g {x : V4} (h : x ∈ UU) (g) : L5 (j4 g) x ∈ UU := by
  obtain ⟨g', y, hy, rfl⟩ := h
  exact ⟨g * g', y, hy, by simp⟩
lemma nz_U {x : V4} (h : x ∈ UU) : nz x ∈ E4 :=
  ⟨UU_s h (inv_pos.2 (Real.sqrt_pos.2 (by linarith [(XX_t (UU_X h)).2]))), nz_f (XX_t (UU_X h)).2⟩
lemma UU_1 {y : V4} (h : y ∈ CC) (h1 : bf y (al 4) < 0) : y ∈ UU := ⟨1, y, ⟨h, h1⟩, by simp⟩
lemma E4_h : SimplyConnectedSpace E4 ∧ LocallyPathConnectedSpace E4 :=
  hyp UU_c (fun _ h => XX_t (UU_X h)) (fun _ h _ hc => UU_s h hc) ⟨_, UU_1 p0_f.1 (p0_f.2.1 4)⟩
lemma WW_j {y : V4} (h : bf y (al 4) ≠ 0) {w} (hw : w ∈ WW y) : ∃ w', j4 w' = w := by
  refine (Subgroup.closure_le j4.range).2 ?_ hw
  rintro _ ⟨i, hi, rfl⟩
  rcases Fin.eq_castSucc_or_eq_last i with ⟨i, rfl⟩ | rfl
  exacts [⟨s4 i, j4_s i⟩, absurd hi h]
lemma UU_o {x : V4} (h : x ∈ UU) : ∀ᶠ v in 𝓝 x, v ∈ XX → v ∈ UU := by
  obtain ⟨g, y, hy, rfl⟩ := h
  have h1 : Filter.Tendsto (L5 (j4 g)⁻¹) (𝓝 (L5 (j4 g) y)) (𝓝 y) := by
    simpa [(L5_i (j4 g) y).2] using (L5_n (j4 g)⁻¹).tendsto (L5 (j4 g) y)
  filter_upwards [h1.eventually (LC hy.1 ((isOpen_lt (bf_n (al 4)) continuous_const).mem_nhds hy.2))] with v hv hx
  obtain ⟨w, h2, h3, h4⟩ := hv fun j _ => by simpa using XX_b (XX_g hx (j4 g)⁻¹) 1 j
  obtain ⟨w, rfl⟩ := WW_j hy.2.ne h2
  have := UU_g (UU_1 h4 h3) (g * w⁻¹)
  rwa [map_mul, map_mul, Module.End.mul_apply, map_inv, (L5_i _ _).2, (L5_i _ _).1] at this
def ie (x : E4) : EE := ⟨x.1, UU_X x.2.1, x.2.2⟩
lemma ie_o : IsOpenMap ie := by
  intro O hO
  obtain ⟨O1, hO1, rfl⟩ := isOpen_induced_iff.1 hO
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨x, hx, rfl⟩
  have hx : x.1 ∈ O1 := hx
  filter_upwards [(continuous_subtype_val (p := (· ∈ EE))).continuousAt (x := ie x) (hO1.mem_nhds hx),
    (continuous_subtype_val (p := (· ∈ EE))).continuousAt.eventually (UU_o x.2.1)] with v h1 h2
  exact ⟨⟨v.1, h2 v.2.1, v.2.2⟩, h1, rfl⟩
lemma ie_n : Continuous ie := Continuous.subtype_mk continuous_subtype_val _
lemma sm_n (g : M5.Group) : Continuous fun x : EE => g • x :=
  Continuous.subtype_mk ((L5_n g).comp continuous_subtype_val) _
lemma sm_o (g : M5.Group) : IsOpenMap fun x : EE => g • x :=
  (Homeomorph.mk ⟨fun x => g • x, fun x => g⁻¹ • x, fun x => by simp, fun x => by simp⟩ (sm_n g) (sm_n g⁻¹)).isOpenMap
def sw (c : Bool) : M5.Group := if c then s5 4 else 1
lemma sw_1 (c) : k4 (sw c) = 1 := by
  cases c
  · exact map_one _
  · exact (k4_s 4).trans (dif_neg (by decide))
lemma sw_2 (c) : R5 (sw c) = (1, if c then .ofAdd 1 else 1) := by
  cases c
  · exact map_one _
  · exact R5_s 4
def q4 (c : Bool) : C(E4, M0) := ⟨fun x => pr (sw c • ie x), pr_n.comp ((sm_n _).comp ie_n)⟩
lemma q4_o (c) : IsOpenMap (q4 c) := pr_o.comp ((sm_o _).comp ie_o)
lemma q4_B {c x} : q4 c x ∈ B0 ↔ x.1 ∈ BB := B0_i.trans (BB_g _)
def a4 : G4 →* (E4 ≃ₜ E4) where
  toFun γ := ⟨⟨fun x => ⟨L5 (j4 γ) x.1, UU_g x.2.1 _, by rw [L5_b, x.2.2]⟩,
    fun x => ⟨L5 (j4 γ)⁻¹ x.1, by rw [← map_inv]; exact UU_g x.2.1 _, by rw [L5_b, x.2.2]⟩,
    fun x => Subtype.ext (L5_i _ _).2, fun x => Subtype.ext (L5_i _ _).1⟩,
    Continuous.subtype_mk ((L5_n _).comp continuous_subtype_val) _,
    Continuous.subtype_mk ((L5_n _).comp continuous_subtype_val) _⟩
  map_one' := Homeomorph.ext fun x => Subtype.ext (by simp)
  map_mul' a b := Homeomorph.ext fun x => Subtype.ext (by simp)
lemma a4_v (γ x) : (a4 γ x).1 = L5 (j4 γ) x.1 := rfl
def x4 (i : Fin 3) (g : M4.Group) : E4 :=
  ⟨L5 (j4 g) (nz (yj i)), UU_g (nz_U (UU_1 (yj_f i).1 ((yj_f i).2.1 4))).1 _,
    by rw [L5_b, (nz_U (UU_1 (yj_f i).1 ((yj_f i).2.1 4))).2]⟩
lemma x4_b (i g) : bf (x4 i g).1 (L5 (j4 g) (be i)) = 0 := by
  change bf (L5 _ _) _ = 0
  rw [L5_b]
  simp [nz, (yj_f i).2.2]
lemma jn {a b : E4} {g j} (ha : bf a.1 (L5 g (be j)) = 0) (hb : bf b.1 (L5 g (be j)) = 0) :
    ∃ π : C(I, E4), π 0 = a ∧ π 1 = b ∧ ∀ t, bf (π t).1 (L5 g (be j)) = 0 := by
  have h1 : ∀ t : I, (1 - t.1) • a.1 + t.1 • b.1 ∈ UU := fun t =>
    UU_c a.2.1 b.2.1 (by linarith [t.2.2]) t.2.1 (by ring)
  have h2 : ∀ x : E4, nz x.1 = x.1 := fun x => by
    have := nz_e ⟨UU_X x.2.1, x.2.2⟩ one_pos
    rwa [one_smul] at this
  refine ⟨⟨fun t => ⟨nz ((1 - t.1) • a.1 + t.1 • b.1), nz_U (h1 t)⟩, Continuous.subtype_mk
    ((nz_n fun x hx => (XX_t (UU_X hx)).2).comp_continuous (by fun_prop) h1) _⟩, Subtype.ext (by simp [h2]),
    Subtype.ext (by simp [h2]), fun t => ?_⟩
  simp [nz, ha, hb]
lemma jn' {a b : E4} {g j} (ha : bf a.1 (L5 g (be j)) = 0) (hb : bf b.1 (L5 g (be j)) = 0) (c) :
    JoinedIn (q4 c ⁻¹' B0) a b := by
  obtain ⟨π, h0, h1, h⟩ := jn ha hb
  exact ⟨⟨π, h0, h1⟩, fun t => q4_B.2 ⟨g, j, h t⟩⟩
lemma q4_dis : Disjoint (range (q4 false)) (range (q4 true)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨a, rfl⟩ ⟨b, h⟩
  obtain ⟨k, hk, h1⟩ := pr_e.1 h
  obtain ⟨g, y, hy, h2⟩ := a.2.1
  obtain ⟨g', y', hy', h3⟩ := b.2.1
  have h4 : L5 (sw false) a.1 = a.1 := by simp [sw]
  change L5 k (L5 (sw true) b.1) = L5 (sw false) a.1 at h1
  rw [h4, h2, h3] at h1
  have h5 : L5 ((j4 g)⁻¹ * k * sw true * j4 g') y' = y := by
    rw [map_mul, map_mul, map_mul]
    simp only [Module.End.mul_apply]
    change L5 k (L5 (sw true) (L5 (j4 g') y')) = L5 (j4 g) y at h1
    rw [h1, (L5_i _ _).2]
  obtain ⟨w, hw⟩ := WW_j hy'.2.ne (T1 _ hy'.1.2.1 (h5.symm ▸ hy.1.2.1)).2
  have h6 := congrArg (fun x => (R5 x).2) hw
  simp only [map_mul, map_inv, R5_j, hk, sw_2] at h6
  revert h6
  simp only [Prod.snd_mul, Prod.snd_inv, Prod.snd_one, if_true]
  decide
lemma sR (d : D5) : ∃ g, R4 g = d := by
  obtain ⟨g, -, h⟩ := sj (k := 0) (l := 1) (by decide) d
  exact ⟨g, h⟩
lemma q4_r {y : V4} (h : y ∈ CC) (h1 : bf y (al 4) < 0) (g : M5.Group) :
    ∃ c, pr (g • (⟨nz y, nz_X (CC_X h)⟩ : EE)) ∈ range (q4 c) := by
  obtain ⟨s, hs⟩ := sR (R5 g).1
  obtain ⟨c, hc⟩ : ∃ c : Bool, (if c then .ofAdd 1 else 1 : Multiplicative (ZMod 2)) = (R5 g).2 := by
    generalize (R5 g).2 = e
    revert e; decide
  refine ⟨c, ⟨L5 (j4 s) (nz y), UU_g (nz_U (UU_1 h h1)).1 _, by rw [L5_b, (nz_U (UU_1 h h1)).2]⟩, ?_⟩
  refine pr_e.2 ⟨g * (j4 s)⁻¹ * (sw c)⁻¹, ?_, ?_⟩
  · rw [map_mul, map_mul, map_inv, map_inv, R5_j, sw_2, hs, hc]
    ext <;> simp
  · change L5 _ (L5 _ (L5 _ _)) = L5 _ _
    simp [← Module.End.mul_apply, ← map_mul]
lemma q4_dn (O : Set M0) (hO : IsOpen O) (hn : O.Nonempty) : ∃ y ∈ O, y ∈ range (q4 false) ∪ range (q4 true) := by
  obtain ⟨m, hm⟩ := hn
  obtain ⟨⟨_, ⟨g, y, hy, rfl⟩, hx⟩, rfl⟩ := pr_s m
  obtain ⟨p1, p2, p3, -⟩ := p0_f
  have h1 : ∀ t : ℝ, y + |t| • p0 ∈ CC := fun t => by
    have := hy.1
    have ht := abs_nonneg t
    refine ⟨by simp [p0]; linarith, fun i => ?_, fun j => ?_⟩ <;>
    rw [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    · nlinarith [hy.2.1 i, p2 i]
    · nlinarith [hy.2.2 j, p3 j]
  let F : ℝ → M0 := fun t => pr (g • ⟨nz (y + |t| • p0), nz_X (CC_X (h1 t))⟩)
  have hF : Continuous F := pr_n.comp ((sm_n g).comp (Continuous.subtype_mk
    ((nz_n fun x (hx : x ∈ CC) => CC_t hx).comp_continuous (by fun_prop) h1) _))
  have h2 : F 0 ∈ O := by
    have h0 := nz_e ⟨CC_X hy, by rwa [L5_b] at hx⟩ one_pos
    have h3 : y + |(0 : ℝ)| • p0 = (1 : ℝ) • y := by simp
    exact (congrArg (fun e => pr e ∈ O) (Subtype.ext (congrArg (L5 g) ((congrArg nz h3).trans h0)))).mpr hm
  have h4 : ∀ᶠ t in 𝓝[>] (0 : ℝ), F t ∈ O := nhdsWithin_le_nhds (hF.continuousAt (hO.mem_nhds h2))
  obtain ⟨t, h3, ht⟩ := (h4.and self_mem_nhdsWithin).exists
  have ht : 0 < |t| := abs_pos.2 (ne_of_gt ht)
  obtain ⟨c, hc⟩ := q4_r (h1 t) (by
    rw [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    nlinarith [hy.2.1 4, p2 4]) g
  refine ⟨_, h3, ?_⟩
  cases c
  exacts [.inl hc, .inr hc]
theorem hv4 : Hv M0 B0 E4 G4 a4 q4 x4 s4 where
  inv c γ z := by
    refine (pr_e.2 ⟨sw c * j4 γ * (sw c)⁻¹, ?_, ?_⟩).symm
    · have : R4 γ = 1 := γ.2
      rw [map_mul, map_mul, R5_j, this, map_inv]
      change _ * 1 * _ = _
      rw [mul_one, mul_inv_cancel]
    · change L5 _ (L5 _ _) = L5 _ (L5 _ _)
      simp [← Module.End.mul_apply, ← map_mul, ie, mul_assoc]
  op := q4_o
  loc c z := by
    obtain ⟨U, hU, h⟩ := pr_v.disjoint (sw c • ie z)
    obtain ⟨U', h1, h2, h3⟩ := _root_.mem_nhds_iff.1 hU
    refine ⟨_, h2.preimage ((sm_n (sw c)).comp ie_n), h3, fun a ha b hb hab => ?_⟩
    obtain ⟨g, hg, h5⟩ := pr_e.1 hab
    have := h ⟨g, hg⟩ ⟨sw c • ie b, ⟨sw c • ie a, h1 ha, Subtype.ext h5⟩, h1 hb⟩
    obtain rfl : g = 1 := congrArg Subtype.val this
    rw [map_one, Module.End.one_apply] at h5
    have h7 := smul_left_cancel (sw c) (Subtype.ext h5 : sw c • ie a = sw c • ie b)
    exact Subtype.ext (congrArg (fun x : EE => x.1) h7)
  dis := q4_dis
  dn := q4_dn
  bd c i k hk g := by
    refine jn' (x4_b i g) ?_ c
    have := x4_b i (g * s4 k)
    rwa [map_mul, map_mul, Module.End.mul_apply, WJ_1 (Subgroup.subset_closure ⟨k, hk, rfl⟩)] at this
  bg c γ i g := by
    refine jn' ?_ (x4_b i (γ * g)) c
    rw [a4_v, map_mul, map_mul, Module.End.mul_apply, L5_b, x4_b]
  gen k l h f h1 h2 h3 := by
    have h4 : ∀ w ∈ Subgroup.closure {s4 k, s4 l}, ∀ g, f (g * w) = f g := fun w hw => by
      induction hw using Subgroup.closure_induction with
      | mem x hx => rcases hx with rfl | rfl; exacts [h2, h3]
      | one => simp
      | mul x y _ _ h1 h2 => intro g; rw [← mul_assoc, h2, h1]
      | inv x _ h => intro g; rw [← h (g * x⁻¹), inv_mul_cancel_right]
    have h5 : ∀ g, f g = f 1 := fun g => by
      obtain ⟨w, hw, h6⟩ := sj h (R4 g)
      have := h1 ⟨g * w⁻¹, by simp [MonoidHom.mem_ker, h6]⟩ 1
      rwa [mul_one, h4 _ (inv_mem hw)] at this
    intro g g'
    rw [h5, h5 g']
  top := c4.subgroup_closure_range_simple
lemma gK {N : Subgroup M4.Group} (h2 : ∀ i : Fin 4, i = 2 ∨ i = 3 → ∀ k : ℤ,
    (s4 0 * s4 1) ^ k * (s4 i * s4 0 * (s4 0 * s4 1) ^ i.1) * ((s4 0 * s4 1) ^ k)⁻¹ ∈ N) (hN : N ≤ G4) {g} (hg : R4 g = 1) :
    g ∈ N := by
  have hs : ∀ i, M4.simple i * M4.simple i = 1 := c4.simple_mul_simple_self
  have hv : ∀ i, (M4.simple i)⁻¹ = M4.simple i := c4.inv_simple
  have key : ∀ g, ∃ n ∈ N, ∃ k : ℤ, g = n * (s4 0 * s4 1) ^ k ∨ g = n * (s4 0 * s4 1) ^ k * s4 0 := fun g => by
    induction g using c4.simple_induction_right with
    | one => exact ⟨1, one_mem _, 0, by simp⟩
    | mul_simple_right g i h =>
      obtain ⟨n, hn, k, h⟩ := h
      by_cases hi : i = 2 ∨ i = 3
      · rcases h with rfl | rfl
        · refine ⟨_, mul_mem hn (h2 i hi k), k - i.1, .inr ?_⟩
          rw [zpow_sub, zpow_natCast]
          simp [mul_assoc, hs]
        · refine ⟨_, mul_mem hn (inv_mem (h2 i hi (k + i.1))), k + i.1, .inl ?_⟩
          rw [zpow_add, zpow_natCast]
          simp [mul_assoc, hv]
      · obtain rfl | rfl : i = 0 ∨ i = 1 := by revert i; decide
        · rcases h with rfl | rfl
          exacts [⟨n, hn, k, .inr rfl⟩, ⟨n, hn, k, .inl (by simp [mul_assoc, hs])⟩]
        · rcases h with rfl | rfl
          · exact ⟨n, hn, k - 1, .inr (by rw [zpow_sub, zpow_one]; simp [mul_assoc, hv, hs])⟩
          · exact ⟨n, hn, k + 1, .inl (by rw [zpow_add, zpow_one]; simp [mul_assoc])⟩
  have hT : ∀ k : ℤ, R4 ((s4 0 * s4 1) ^ k) = .r k := fun k => by
    rw [map_zpow, map_mul, R4_s, R4_s, show r4 0 * r4 1 = .r 1 by decide, DihedralGroup.r_one_zpow]
  obtain ⟨n, hn, k, rfl | rfl⟩ := key g <;> rw [map_mul] at hg
  · rw [show R4 n = 1 from hN hn, one_mul, hT, DihedralGroup.one_def, DihedralGroup.r.injEq] at hg
    obtain ⟨m, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd k 5).1 hg
    have h5 : (s4 0 * s4 1) ^ ((5 : ℕ) : ℤ) = 1 := (zpow_natCast _ _).trans (c4.simple_mul_simple_pow 0 1)
    rwa [zpow_mul, h5, one_zpow, mul_one]
  · rw [map_mul, show R4 n = 1 from hN hn, one_mul, hT, R4_s] at hg
    exact absurd hg nofun
lemma q4_bd (c) (d : G4 →* F3) (h : ∀ γ, ∀ π : C(I, E4), (∀ t, q4 c (π t) ∈ B0) → π 1 = a4 γ (π 0) → d γ = 1) : d = 1 := by
  have h1 : ∀ j, ∀ γ : G4, γ.1 ∈ WJ j → d γ = 1 := fun j γ hγ => by
    obtain ⟨π, hπ⟩ := jn' (x4_b j 1) (b := a4 γ (x4 j 1)) (by
      have := x4_b j 1
      rw [map_one, map_one, Module.End.one_apply] at this ⊢
      rw [a4_v, ← WJ_1 hγ, L5_b, this]) c
    exact h γ π hπ (π.target.trans (congrArg (a4 γ) π.source.symm))
  refine MonoidHom.ext fun γ => ?_
  obtain ⟨x, hx, h3⟩ := gK (N := d.ker.map G4.subtype) (fun i hi k => by
    obtain ⟨j, j0, j1, j2⟩ : ∃ j : Fin 3, 0 ≠ j.succ ∧ 1 ≠ j.succ ∧ i ≠ j.succ := by revert hi; revert i; decide
    have h4 : R4 ((s4 0 * s4 1) ^ k * (s4 i * s4 0 * (s4 0 * s4 1) ^ i.1) * ((s4 0 * s4 1) ^ k)⁻¹) = 1 := by
      have : R4 (s4 i * s4 0 * (s4 0 * s4 1) ^ i.1) = 1 := by
        simp only [map_mul, map_pow, R4_s]
        clear j2; revert hi; revert i; decide
      rw [map_mul, map_mul, this]; simp
    refine ⟨⟨_, h4⟩, ?_, rfl⟩
    have m := fun {i} (h : i ≠ j.succ) => (Subgroup.subset_closure ⟨i, h, rfl⟩ : s4 i ∈ WJ j)
    have mT := mul_mem (m j0) (m j1)
    exact h1 j _ (mul_mem (mul_mem (zpow_mem mT k) (mul_mem (mul_mem (m j2) (m j0)) (pow_mem mT _))) (inv_mem (zpow_mem mT k))))
    (Subgroup.map_subtype_le _) γ.2
  exact Subtype.ext h3 ▸ hx
end u9
section u11
def ty (x : EE) : Fin 3 := by
  classical
  exact if h : ∃ j g, bf x.1 (L5 g (be j)) = 0 then h.choose else 0
lemma ty_e {x : EE} {g j} (h : bf x.1 (L5 g (be j)) = 0) : ty x = j := by
  have h1 : ∃ j g, bf x.1 (L5 g (be j)) = 0 := ⟨j, g, h⟩
  obtain ⟨g', h2⟩ := h1.choose_spec
  rw [ty, dif_pos h1]
  exact (pl_u x.2.1 h2 h).1
theorem fin4 [SimplyConnectedSpace E4] [LocallyPathConnectedSpace E4] {act : R4.ker →* (E4 ≃ₜ E4)}
    {q : Bool → C(E4, M0)} {x : Fin 3 → M4.Group → E4}
    (ha : ∀ γ y, (act γ y).1 = L5 (j4 γ.1) y.1) (hj : ∀ γ : R4.ker, R5 (j4 γ.1) = 1)
    (hq : ∀ c, ∃ s : M5.Group, k4 s = 1 ∧ ∃ i : C(E4, EE), (∀ y, (i y).1 = L5 s y.1) ∧ ∀ y, q c y = pr (i y))
    (hv : Hv M0 B0 E4 R4.ker act q x s4)
    (hbd : ∀ c, ∀ d : R4.ker →* F3, (∀ γ, ∀ π : C(I, E4), (∀ t, q c (π t) ∈ B0) → π 1 = act γ (π 0) → d γ = 1) → d = 1)
    {V W S : Set M0} (hBc : IsClosed B0) (hSB : Disjoint S B0) (hVW : V ∪ W = univ) (hVWS : V ∩ W = S)
    (hCV : CompressionBody B0 V S) (hCW : CompressionBody B0 W S)
    (hirr : ∀ D E, CompressingDisk B0 V S D → CompressingDisk B0 W S E → (D ∩ E).Nonempty) : False := by
  obtain ⟨gm, g1, g2, g3⟩ := gm_e
  have g1' : ∀ (k : GG) (x : EE), gm (k • x) = k.1 * gm x := fun k x => g1 k.1 x k.2
  have k1 : ∀ k : GG, R4 (k4 k.1) = 1 := fun k => by rw [R4_k, show R5 k.1 = 1 from k.2]; rfl
  let vl : C(↥B0, M0) := ⟨Subtype.val, continuous_subtype_val⟩
  obtain ⟨τ0, ht, ht'⟩ := trq pr_v vl gm (fun k γ π _ => by rw [g1', g1']; group)
  obtain ⟨R, hR, hR'⟩ := trq pr_v (ContinuousMap.id M0) (fun x => ps (k4 (gm x))) (fun k γ π _ => by
    rw [g1', g1', map_mul, map_mul, ps_m (k1 k), ps_m (k1 k)]; group)
  choose v v1 v2 using lft_b
  obtain ⟨tB, htB, htB'⟩ := trq pr_v vl (fun x => v (ty x) (k4 (gm x))) (fun k γ π hπ => by
    have hB : ∀ t, (π t).1 ∈ BB := fun t => B0_i.1 (hπ t ▸ (γ t).2)
    obtain ⟨g, j, h0⟩ := hB 0
    have h1 := pl_c π hB h0 1
    have hk : ∀ y : EE, bf y.1 (L5 g (be j)) = 0 → ty (k • y) = j := fun y h =>
      ty_e (g := k.1 * g) (by
        change bf (L5 k.1 y.1) _ = 0
        rw [map_mul, Module.End.mul_apply, L5_b, h])
    rw [ty_e h0, ty_e h1, hk _ h0, hk _ h1, g1', g1', map_mul, map_mul]
    have h2 : k4 ((gm (π 0))⁻¹ * gm (π 1)) ∈ WJ j := WJ_2 (by
      rw [map_mul, Module.End.mul_apply, g3 _ _ _ h1, ← g3 _ _ _ h0, (L5_i _ _).2])
    rw [map_mul, map_inv] at h2
    have h3 := v1 j (k4 (gm (π 0))) _ (k4 k.1) (k1 k) (by rw [map_mul, map_inv, g2, g2]; simp) h2
    simpa [mul_assoc] using h3)
  have hft : ∀ γ : C(I, ↥B0), f3 (tB γ) = R ⟨fun t => (γ t).1, by fun_prop⟩ := fun γ => by
    obtain ⟨y, hy⟩ := pr_s (γ 0).1
    obtain ⟨π, h1, -⟩ := pr_v.isCoveringMap.exists_path_lifts (vl.comp γ) y hy.symm
    have h2 : ∀ t, (γ t).1 = pr (π t) := fun t => (congrFun h1 t).symm
    rw [htB' γ π h2, hR' ⟨fun t => (γ t).1, by fun_prop⟩ π h2, map_mul, map_inv, v2 _ _ (g2 _), v2 _ _ (g2 _)]
  have hf : Function.Surjective f3 := fun t =>
    ⟨(⟨t.toAdd.1, t.toAdd.2.1, 0⟩, ⟨0, t.toAdd.2.2, 0⟩), by revert t; decide⟩
  obtain ⟨c, χ, hχ⟩ := TOP hBc hSB hVW hVWS hCV hCW ht (pch g1 ht') hirr hv f3 hf hR htB hft hbd
  refine no_l ⟨χ, fun γ => ?_⟩
  obtain ⟨y⟩ : Nonempty E4 := inferInstance
  let π := PathConnectedSpace.somePath y (act γ y)
  obtain ⟨s, hs, i, h1, h2⟩ := hq c
  rw [hχ γ π.toContinuousMap (by simp), hR' _ (i.comp π.toContinuousMap) (fun t => h2 _)]
  have h3 : i (act γ y) = (s * j4 γ.1 * s⁻¹) • i y := Subtype.ext (by
    rw [h1, ha, smE, h1, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, (L5_i s _).2])
  have h4 : R5 (s * j4 γ.1 * s⁻¹) = 1 := by rw [map_mul, map_mul, hj, map_inv]; simp
  change (ps (k4 (gm (i (π 0)))))⁻¹ * ps (k4 (gm (i (π 1)))) = _
  rw [π.source, π.target, h3, g1 _ _ h4, map_mul, map_mul, map_mul, map_inv, hs, kj, one_mul, inv_one, mul_one,
    ps_m γ.2, mul_comm (ps γ.1), inv_mul_cancel_left]
end u11
section u12
lemma B0_c : IsClosed B0 := by
  have h1 : IsOpen {x : EE | x.1 ∉ BB} := by
    refine isOpen_iff_mem_nhds.2 fun x hx => ?_
    obtain ⟨g, j, h⟩ := loc1 x.2.1
    have h2 : bf x.1 (L5 g (be j)) ≠ 0 := fun h3 => hx ⟨g, j, h3⟩
    filter_upwards [continuous_subtype_val.continuousAt.eventually h,
      continuous_subtype_val.continuousAt.eventually
        ((isOpen_ne_fun (bf_n (L5 g (be j))) continuous_const).mem_nhds h2)] with v h3 h4 h5
    exact h4 ((h3.2 v.2.1).1 h5)
  have h2 : B0ᶜ = pr '' {x | x.1 ∉ BB} := by
    ext m
    obtain ⟨x, rfl⟩ := pr_s m
    constructor
    · exact fun h => ⟨x, fun h' => h (B0_i.2 h'), rfl⟩
    · rintro ⟨y, hy, h⟩ h'
      exact hy (B0_i.1 (by rwa [h]))
  exact isOpen_compl_iff.1 (by rw [h2]; exact pr_o _ h1)
theorem dis_of [SimplyConnectedSpace E4] [LocallyPathConnectedSpace E4] {act : R4.ker →* (E4 ≃ₜ E4)}
    {q : Bool → C(E4, M0)} {x : Fin 3 → M4.Group → E4}
    (ha : ∀ γ y, (act γ y).1 = L5 (j4 γ.1) y.1) (hj : ∀ γ : R4.ker, R5 (j4 γ.1) = 1)
    (hq : ∀ c, ∃ s : M5.Group, k4 s = 1 ∧ ∃ i : C(E4, EE), (∀ y, (i y).1 = L5 s y.1) ∧ ∀ y, q c y = pr (i y))
    (hv : Hv M0 B0 E4 R4.ker act q x s4)
    (hbd : ∀ c, ∀ d : R4.ker →* F3, (∀ γ, ∀ π : C(I, E4), (∀ t, q c (π t) ∈ B0) → π 1 = act γ (π 0) → d γ = 1) → d = 1) :
    ¬ (type_of% @OMA.S_mo_66795.main) := fun h => by
  obtain ⟨V, W, S, hVW, hVWS, hSB, -, hCV, hCW, hirr⟩ := h M0 B0 hypM
  exact fin4 ha hj hq hv hbd B0_c hSB hVW hVWS hCV hCW hirr
end u12
section u13
theorem dis_f : ¬ (type_of% @OMA.S_mo_66795.main) := by
  have := E4_h.1
  have := E4_h.2
  refine dis_of a4_v (fun γ => by rw [R5_j, show R4 γ.1 = 1 from γ.2]; rfl) (fun c => ⟨sw c, sw_1 c,
    ⟨fun y => sw c • ie y, (sm_n _).comp ie_n⟩, fun _ => rfl, fun _ => rfl⟩) hv4 q4_bd
end u13
end Tr
end
end
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_66795.main) := by
  exact Tr.dis_f
