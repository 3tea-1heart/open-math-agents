import OMAStatements.S_mo_235694_c2

namespace OMA.P_mo_235694_c2
open OMA.S_mo_235694_c2

/-- A copy of the reals with the discrete topology. -/
def D : Type := ℝ
instance : TopologicalSpace D := ⊥
instance : DiscreteTopology D := ⟨rfl⟩

/-- The shift as an element of the discrete copy. -/
def sh (f : Aff) : D := f.shift

def e : Aff ≃ Set.Ioi (0 : ℝ) × D where
  toFun f := (⟨f.slope, f.slope_pos⟩, sh f)
  invFun p := ⟨p.1.1, p.2, p.1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

lemma cont_slope : Continuous Aff.slope := continuous_iff_le_induced.mpr inf_le_left

lemma cont_shift : Continuous sh := continuous_iff_le_induced.mpr inf_le_right

lemma cont_mk {X : Type} [TopologicalSpace X] {h : X → Aff}
    (h1 : Continuous fun x => (h x).slope) (h2 : Continuous fun x => sh (h x)) :
    Continuous h :=
  continuous_inf_rng.mpr ⟨continuous_induced_rng.mpr h1,
    (continuous_induced_rng (f := sh)).mpr h2⟩

def eh : Aff ≃ₜ Set.Ioi (0 : ℝ) × D where
  toEquiv := e
  continuous_toFun := (cont_slope.subtype_mk _).prodMk cont_shift
  continuous_invFun := cont_mk (continuous_subtype_val.comp continuous_fst)
    (continuous_snd (X := Set.Ioi (0 : ℝ)) (Y := D))

/-- The slice of maps with a given shift. -/
def slice (b : ℝ) (a : Set.Ioi (0 : ℝ)) : Aff := ⟨a.1, b, a.2⟩

lemma cont_slice (b : ℝ) : Continuous (slice b) :=
  cont_mk continuous_subtype_val (@continuous_const _ D _ _ b)

/-- A continuous map from the half-line to a discrete space is constant. -/
lemma const_of_cont {h : Set.Ioi (0 : ℝ) → D} (hh : Continuous h) (a b : Set.Ioi (0 : ℝ)) :
    h a = h b := by
  have : PreconnectedSpace (Set.Ioi (0 : ℝ)) := Subtype.preconnectedSpace isPreconnected_Ioi
  exact PreconnectedSpace.constant inferInstance hh

/-- Left translation by `g` on the shift coordinate. -/
def act (g : Aff) (b : D) : D := (g.slope * (show ℝ from b) + g.shift : ℝ)

end OMA.P_mo_235694_c2

open OMA.S_mo_235694_c2 OMA.P_mo_235694_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_235694_c2.main := by
  have : LocallyCompactSpace (Set.Ioi (0 : ℝ)) := isOpen_Ioi.locallyCompactSpace
  have two : (2 : ℝ) ∈ Set.Ioi (0 : ℝ) := by norm_num
  have one : (1 : ℝ) ∈ Set.Ioi (0 : ℝ) := by norm_num
  refine ⟨eh.isClosedEmbedding.locallyCompactSpace, eh.isEmbedding.t2Space,
    eh.isEmbedding.metrizableSpace, fun g => ?_, ⟨⟨1, 1, one_pos⟩, fun hc => ?_⟩, fun hc => ?_⟩
  · refine cont_mk (continuous_const.mul cont_slope) ?_
    exact (continuous_of_discreteTopology (f := act g)).comp cont_shift
  · have h := const_of_cont (cont_shift.comp (hc.comp (cont_slice 0))) ⟨1, one⟩ ⟨2, two⟩
    have h' : (1 : ℝ) * 1 + 0 = 2 * 1 + 0 := h
    norm_num at h'
  · have h := const_of_cont (cont_shift.comp (hc.comp (cont_slice 1))) ⟨1, one⟩ ⟨2, two⟩
    have h' : -((1 : ℝ)⁻¹ * 1) = -((2 : ℝ)⁻¹ * 1) := h
    norm_num at h'
