import OMAStatements.S_mo_483282

namespace OMA.R_mo_483282_R2

open OMA.S_mo_483282 (Point Coefficients Atlas SmoothAtlas IndexOne LorentzMetric
  VectorField pairing normSq GloballyHyperbolic RicciFlat Killing partialAt christoffel)
open Set Filter
open scoped ContDiff Topology BigOperators

-- Credit: @bigdegenenergy

/-- Analytic rigidity on a connected coordinate domain. No vacuum or Killing
assumption is needed for this special case. -/
def H1 : Prop :=
  ∀ (n : ℕ) (S : Set (Point n)) (g : Coefficients n) (v : Point n → Point n),
    IsPreconnected S →
    (∀ i j, AnalyticOnNhd ℝ (fun x => g x i j) S) →
    (∀ i, AnalyticOnNhd ℝ (fun x => v x i) S) →
    (∃ U : Set (Point n), IsOpen U ∧ U.Nonempty ∧ U ⊆ S ∧
      ∀ x ∈ U, pairing (g x) (v x) (v x) = 0) →
    ∀ x ∈ S, pairing (g x) (v x) (v x) = 0

/-- The open PDE step. On a ball the zero `s`-derivative is coordinate
independence along each `s`-fiber. On the analytic side it suffices to find
one null seed, not a null patch in every neighborhood of the interface. -/
def H2 : Prop :=
  ∃ (d : ℕ) (_ : 0 < d) (r : ℝ) (_ : 0 < r) (g : Coefficients (d + 1)),
    let B := Metric.ball (0 : Point (d + 1)) r
    (∀ i j, ContDiffOn ℝ ∞ (fun x => g x i j) B) ∧
    (∀ x ∈ B, IndexOne d (g x)) ∧
    (∀ x ∈ B, ∀ i j, partialAt (fun y => g y i j) x 0 = 0) ∧
    (∀ x ∈ B, ∀ i j,
      let Γ := christoffel g
      (∑ k, (partialAt (fun y => Γ y k i j) x k -
        partialAt (fun y => Γ y k k j) x i +
        ∑ l, (Γ x k k l * Γ x l i j - Γ x k i l * Γ x l k j))) = 0) ∧
    (∃ S : Set (Point (d + 1)), IsOpen S ∧ IsPreconnected S ∧ S ⊆ B ∧
      (0 : Point (d + 1)) ∈ closure S ∧
      (∀ i j, AnalyticOnNhd ℝ (fun x => g x i j) S) ∧
      ∃ U : Set (Point (d + 1)), IsOpen U ∧ U.Nonempty ∧ U ⊆ S ∧
        ∀ x ∈ U, g x 0 0 = 0) ∧
    ∀ N : Set (Point (d + 1)), IsOpen N → (0 : Point (d + 1)) ∈ N →
      ∃ W : Set (Point (d + 1)), IsOpen W ∧ W.Nonempty ∧ W ⊆ N ∩ B ∧
        ((∀ x ∈ W, g x 0 0 < 0) ∨ (∀ x ∈ W, 0 < g x 0 0))

/-- The open formalization of causal localization, requiring neither the
vacuum equation nor a symmetry. Use the inclusion chart on the neighborhood. -/
def H3 : Prop :=
  ∀ (d : ℕ) (r : ℝ), 0 < r → ∀ (g : Coefficients (d + 1)),
    (∀ i j, ContDiffOn ℝ ∞ (fun x => g x i j) (Metric.ball 0 r)) →
    (∀ x ∈ Metric.ball 0 r, IndexOne d (g x)) →
    ∃ (D : TopologicalSpace.Opens (Point (d + 1))) (h : (0 : Point (d + 1)) ∈ D),
      IsPreconnected (D : Set (Point (d + 1))) ∧
      (D : Set (Point (d + 1))) ⊆ Metric.ball 0 r ∧
      GloballyHyperbolic (fun _ => D.openPartialHomeomorphSubtypeCoe ⟨⟨0, h⟩⟩)
        (fun _ => g)

lemma analytic_rigidity : H1 := by
  intro n S g v hS hg hv U0
  obtain ⟨U, hU, ⟨a, ha⟩, hUS, hzero⟩ := U0
  have han : AnalyticOnNhd ℝ (fun x => pairing (g x) (v x) (v x)) S := by
    unfold pairing
    apply Finset.analyticOnNhd_fun_sum
    intro i _
    apply Finset.analyticOnNhd_fun_sum
    intro j _
    exact ((hg i j).mul (hv i)).mul (hv j)
  exact han.eqOn_zero_of_preconnected_of_eventuallyEq_zero hS (hUS ha)
    (Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hU.mem_nhds ha, hzero⟩)

private lemma pairing_axis {d : ℕ} (g : Coefficients (d + 1)) (x : Point (d + 1)) :
    pairing (g x) (Pi.single (0 : Fin (d + 1)) 1) (Pi.single (0 : Fin (d + 1)) 1) =
      g x 0 0 := by
  simp [pairing, Pi.single_apply, mul_ite, Finset.sum_ite_eq', Finset.sum_ite_eq]

private lemma partial_coord {n : ℕ} (x : Point n) (i k : Fin n) :
    partialAt (fun u : Point n => u k) x i = if i = k then 1 else 0 := by
  let L : Point n →L[ℝ] ℝ := ContinuousLinearMap.proj k
  change fderiv ℝ L x (Pi.single i 1) = _
  rw [L.hasFDerivAt.fderiv]
  change (Pi.single i 1 : Point n) k = _
  simp [Pi.single_apply, eq_comm]

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_483282.main := by
  intro h₁ h₂ h₃
  obtain ⟨d, hd, r, hr, g, hsmooth, hind, hindep, hRic, hside, hsign⟩ := h₂
  obtain ⟨S, hS, hSconn, _, hcl, han, U₀, hU₀, hU₀ne, hU₀S, hU₀zero⟩ := hside
  let e₀ : Point (d + 1) := Pi.single 0 1
  have hzero : ∀ x ∈ S, g x 0 0 = 0 := by
    have hz := h₁ (d + 1) S g (fun _ => e₀) hSconn han
      (fun i => analyticOnNhd_const)
      ⟨U₀, hU₀, hU₀ne, hU₀S, fun x hx => (pairing_axis g x).trans (hU₀zero x hx)⟩
    intro x hx
    exact (pairing_axis g x).symm.trans (hz x hx)
  obtain ⟨D, hD, hDconn, hDB, hGH⟩ := h₃ d r hr g hsmooth hind
  letI : Nonempty D := ⟨⟨0, hD⟩⟩
  have hcD : ConnectedSpace D := Subtype.connectedSpace ⟨⟨0, hD⟩, hDconn⟩
  let e := D.openPartialHomeomorphSubtypeCoe (inferInstance : Nonempty D)
  let A : Atlas (d + 1) D := fun _ => e
  have hsrc : e.source = univ := D.openPartialHomeomorphSubtypeCoe_source _
  have htgt : e.target = (D : Set (Point (d + 1))) :=
    D.openPartialHomeomorphSubtypeCoe_target _
  have he (x : D) : e x = x.val := congrFun (D.openPartialHomeomorphSubtypeCoe_coe _) x
  have hevent (x : D) : (fun u => e (e.symm u)) =ᶠ[𝓝 (e x)] id := by
    have hx : e x ∈ e.target := e.map_source (by simp [hsrc])
    filter_upwards [e.open_target.mem_nhds hx] with u hu
    exact e.right_inv hu
  have hpartial (x : D) (i k : Fin (d + 1)) :
      partialAt (fun u => e (e.symm u) k) (e x) i = if i = k then 1 else 0 := by
    have h : (fun u => e (e.symm u) k) =ᶠ[𝓝 (e x)] (fun u : Point (d + 1) => u k) :=
      (hevent x).mono (fun u hu => congrArg (fun v : Point (d + 1) => v k) hu)
    unfold partialAt
    rw [h.fderiv_eq]
    exact partial_coord (e x) i k
  refine ⟨d, hd, D, inferInstance, inferInstance, inferInstance, inferInstance,
    A, (fun _ => g), (fun _ _ => e₀), ?_, ?_, ?_, hGH, ?_, ?_⟩
  · refine ⟨fun a => ?_, fun a b x _ _ => ?_⟩
    · change a ∈ e.source
      simp [hsrc]
    · change ContDiffAt ℝ ∞ (fun u => e (e.symm u)) (e x)
      exact contDiff_id.contDiffAt.congr_of_eventuallyEq (hevent x)
  · refine ⟨fun a i j => ?_, fun a x hx => ?_, fun a b x _ _ i j => ?_⟩
    · exact (hsmooth i j).mono (htgt ▸ hDB)
    · exact hind x (hDB (htgt ▸ hx))
    · change g (e x) i j = ∑ k, ∑ l, g (e x) k l *
          partialAt (fun u => e (e.symm u) k) (e x) i *
          partialAt (fun u => e (e.symm u) l) (e x) j
      simp [hpartial, mul_ite, ite_mul, Finset.sum_ite_eq', Finset.sum_ite_eq, eq_comm]
  · intro a x hx i j
    exact hRic x (hDB (htgt ▸ hx)) i j
  · refine ⟨⟨fun _ => contDiff_const.contDiffOn, fun a b x _ _ => ?_⟩, ?_⟩
    · change e₀ = fderiv ℝ (fun u => e (e.symm u)) (e x) e₀
      rw [(hevent x).fderiv_eq, fderiv_id]
      rfl
    · intro a x hx i j
      have hconst (k i : Fin (d + 1)) : partialAt (fun _ => e₀ k) x i = 0 := by
        simp [partialAt]
      simp only [hconst, mul_zero, add_zero]
      simpa [e₀, Pi.single_apply, ite_mul, Finset.sum_ite_eq', Finset.sum_ite_eq]
        using hindep x (hDB (htgt ▸ hx)) i j
  · obtain ⟨W, hW, ⟨w, hw⟩, hWN, hwsgn⟩ := hsign D D.isOpen hD
    have hmeet : ((D : Set (Point (d + 1))) ∩ S).Nonempty :=
      mem_closure_iff_nhds.mp hcl _ (D.isOpen.mem_nhds hD)
    obtain ⟨u, huD, huS⟩ := hmeet
    have hn (p : D) : normSq A (fun _ => g) (fun _ _ => e₀) p = g p.val 0 0 := by
      change pairing (g (e p)) e₀ e₀ = _
      rw [he]
      exact pairing_axis g p.val
    refine ⟨Subtype.val ⁻¹' S, Subtype.val ⁻¹' W, hS.preimage continuous_subtype_val,
      ⟨⟨u, huD⟩, huS⟩, hW.preimage continuous_subtype_val, ⟨⟨w, (hWN hw).1⟩, hw⟩,
      ?_, ?_⟩
    · intro p hp
      refine ⟨?_, (hn p).trans (hzero p.val hp)⟩
      intro hz
      have hz' := congrFun hz (0 : Fin (d + 1))
      simpa [e₀] using hz'
    · rcases hwsgn with hneg | hpos
      · exact Or.inl (fun p hp => (hn p).symm ▸ hneg p.val hp)
      · exact Or.inr (fun p hp => (hn p).symm ▸ hpos p.val hp)

end OMA.R_mo_483282_R2
