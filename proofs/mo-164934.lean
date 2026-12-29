import OMAStatements.S_mo_164934
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Projection

namespace OMA.P_mo_164934

lemma exists_proj_near {B X : Type*} [CStarAlgebra B] [TopologicalSpace X] {s : Set X}
    (hs : Dense s) (a : X) {h : X → B} (hh : Continuous h) (hsa : ∀ x, IsSelfAdjoint (h x))
    {E : B} (hE : IsIdempotentElem E) (he : IsIdempotentElem (h a)) (P : B → Prop)
    (hP : ∀ x ∈ s, ∀ F G, P ((1 - E) * (h x - E) * F + E * (h x - E) * G))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ e, IsIdempotentElem e ∧ IsSelfAdjoint e ∧ ‖e - h a‖ < ε ∧ P (e - E) := by
  let χ : ℝ → ℝ := fun t => max 0 (min 1 (3 * t - 1))
  let f : ℝ → ℝ := fun t => χ t / max (1 / 3) t
  have hχ : Continuous χ := by fun_prop
  have hf : Continuous f := hχ.div (by fun_prop) fun t => ne_of_gt (lt_max_of_lt_left (by norm_num))
  have h0 : ∀ t < (1 / 3 : ℝ), χ t = 0 := fun t ht => max_eq_left (min_le_of_right_le (by linarith))
  have h1 : ∀ t > (2 / 3 : ℝ), χ t = 1 := fun t ht => by
    simp only [χ, min_eq_left (show (1 : ℝ) ≤ 3 * t - 1 by linarith), max_eq_right zero_le_one]
  have f0 : ∀ t < (1 / 3 : ℝ), f t = 0 := fun t ht => by simp [f, h0 t ht]
  have f1 : ∀ t > (2 / 3 : ℝ), t * f t = 1 := fun t ht => by
    simp only [f, h1 t ht, max_eq_right (show (1 : ℝ) / 3 ≤ t by linarith)]
    exact mul_one_div_cancel (by linarith)
  let U : Set ℝ := .Iio (1 / 3) ∪ .Ioi (2 / 3)
  have hU : IsOpen U := isOpen_Iio.union isOpen_Ioi
  have key : ∀ t ∈ U, χ t * χ t = χ t ∧ t * f t = χ t ∧ (1 - t) * f (1 - t) = 1 - χ t := by
    rintro t (ht | ht) <;> simp only [Set.mem_Iio, Set.mem_Ioi] at ht
    · simp [h0 t ht, f0 t ht, f1 (1 - t) (by linarith)]
    · simp [h1 t ht, f1 t ht, f0 (1 - t) (by linarith)]
  have hsp := (isIdempotentElem_iff_spectrum_subset ℝ (h a) (hsa a)).1 he
  have hχa : cfc χ (h a) = h a := by
    conv_rhs => rw [← cfc_id' ℝ (h a) (hsa a)]
    exact cfc_congr fun t ht => by rcases hsp ht with rfl | rfl <;> norm_num [χ]
  have hc : Continuous fun x => cfc χ (h x) :=
    .cfc_of_mem_nhdsSet χ (s := .univ) Filter.univ_mem hh hsa hχ.continuousOn
  obtain ⟨x, hx, hxU, hxε⟩ := hs.exists_mem_open
    (((upperHemicontinuous_iff_isOpen_preimage_Iic.1 (upperHemicontinuous_spectrum ℝ B) U hU).preimage
      hh).inter (isOpen_lt (hc.sub (continuous_const (y := h a))).norm (continuous_const (y := ε))))
    ⟨a, show spectrum ℝ (h a) ⊆ U from fun t ht => by
      rcases hsp ht with rfl | rfl <;> norm_num [U], show ‖cfc χ (h a) - h a‖ < ε by simpa [hχa]⟩
  have hP' := hP x hx
  have hy := hsa x
  change spectrum ℝ (h x) ⊆ U at hxU
  change ‖cfc χ (h x) - h a‖ < ε at hxε
  generalize h x = y at hxU hxε hP' hy
  have hF : y * cfc f y = cfc χ y := by
    nth_rw 1 [← cfc_id' ℝ y]
    rw [← cfc_mul _ f y]
    exact cfc_congr fun t ht => (key t (hxU ht)).2.1
  have hG : (1 - y) * cfc (fun t => f (1 - t)) y = 1 - cfc χ y := by
    have h1y : cfc (fun t : ℝ => 1 - t) y = 1 - y := by
      rw [cfc_sub (fun _ => 1) (fun t => t) y, cfc_const_one ℝ y, cfc_id' ℝ y]
    have hg : Continuous fun t => f (1 - t) := hf.comp (continuous_sub_left 1)
    rw [← h1y, ← cfc_mul (fun t => 1 - t) _ y (hg := hg.continuousOn), ← cfc_const_one ℝ y,
      ← cfc_sub (fun _ => 1) χ y]
    exact cfc_congr fun t ht => (key t (hxU ht)).2.2
  refine ⟨cfc χ y, ?_, cfc_predicate χ y, hxε, ?_⟩
  · rw [IsIdempotentElem, ← cfc_mul χ χ y]
    exact cfc_congr fun t ht => (key t (hxU ht)).1
  · have hZ : cfc χ y - E =
        (1 - E) * (y - E) * cfc f y + E * (y - E) * cfc (fun t => f (1 - t)) y := by
      rw [show (1 - E) * (y - E) = (1 - E) * y by rw [mul_sub, hE.one_sub_mul_self, sub_zero],
        show E * (y - E) = -(E * (1 - y)) by rw [mul_sub, mul_sub, hE.eq, mul_one, neg_sub],
        neg_mul, mul_assoc, mul_assoc, hF, hG]
      noncomm_ring
    rw [hZ]
    exact hP' _ _

end OMA.P_mo_164934

theorem OMA.solution : type_of% @OMA.S_mo_164934.main := by
  intro A _ I hsmul hstar hdense n _ _ a e₀ he₀ he ε hε
  let φ := CStarMatrix.mapₙₐ (n := n) (Unitization.inrNonUnitalStarAlgHom ℂ A)
  let ψ := CStarMatrix.mapₙₐ (n := n) (StarAlgHom.ofId ℂ (Unitization ℂ A)).toNonUnitalStarAlgHom
  let E := ψ e₀
  have hE : IsIdempotentElem E := he₀.1.map ψ
  have hEs : IsSelfAdjoint E := he₀.2.map ψ
  -- entries in the image of `I` are stable under two-sided multiplication
  let S := (AddSubmonoid.ofClass I).map (Unitization.inrNonUnitalStarAlgHom ℂ A)
  have hS : ∀ u v, ∀ z ∈ S, u * z * v ∈ S := by
    rintro u v _ ⟨y, hy, rfl⟩
    have h := I.add_mem (hsmul u.fst hy) (I.mul_mem_left u.snd _ hy)
    exact ⟨_, I.add_mem (hsmul v.fst h) (I.mul_mem_right _ v.snd h), by ext <;> simp⟩
  have hJ : ∀ L R z : CStarMatrix n n (Unitization ℂ A), (∀ i j, z i j ∈ S) →
      ∀ i j, (L * z * R) i j ∈ S := by
    intro L R z hz i j
    rw [CStarMatrix.mul_apply]
    refine sum_mem fun k _ => ?_
    rw [CStarMatrix.mul_apply, Finset.sum_mul]
    exact sum_mem fun l _ => hS _ _ _ (hz l k)
  have hφ : ∀ x : CStarMatrix n n A, (∀ i j, x i j ∈ I) → ∀ i j, φ x i j ∈ S :=
    fun x hx i j => ⟨_, hx i j, rfl⟩
  have hφc : Continuous φ := continuous_pi fun i => continuous_pi fun j =>
    Unitization.continuous_inr.comp ((continuous_apply j).comp (continuous_apply i))
  let h := fun x => (φ x + E) * star (φ x + E)
  have he1 : IsIdempotentElem (φ a + E) := he.1
  have ha : h a = φ a + E := by
    have he2 : IsSelfAdjoint (φ a + E) := he.2
    change (φ a + E) * star (φ a + E) = φ a + E
    rw [he2.star_eq, he1.eq]
  obtain ⟨e, h1, h2, h3, h4⟩ := OMA.P_mo_164934.exists_proj_near
    (s := {x : CStarMatrix n n A | ∀ i j, x i j ∈ I})
    ((dense_pi .univ fun _ _ => dense_pi .univ fun _ _ => hdense).mono
      fun _ hx i j => by exact hx i trivial j trivial)
    a (h := h) (by fun_prop) (fun _ => .mul_star_self _) hE (by rwa [ha])
    (fun z => ∀ i j, z i j ∈ S) (fun x hx F G => by
      have : h x - E = 1 * φ x * star (φ x + E) + E * φ (star x) * 1 := by
        rw [one_mul, mul_one, map_star, show h x = (φ x + E) * star (φ x + E) from rfl, add_mul,
          star_add, hEs.star_eq, mul_add E, hE.eq]
        abel
      have hy : ∀ i j, (h x - E) i j ∈ S := by
        rw [this]
        exact fun i j => add_mem (hJ _ _ _ (hφ x hx) i j)
          (hJ _ _ _ (hφ _ fun i j => hstar (hx j i)) i j)
      exact fun i j => add_mem (hJ _ _ _ hy i j) (hJ _ _ _ hy i j)) ε hε
  choose z hz hzφ using h4
  refine ⟨CStarMatrix.ofMatrix z, hz, ?_⟩
  have : φ (CStarMatrix.ofMatrix z) + E = e := by
    rw [show φ (CStarMatrix.ofMatrix z) = e - E from CStarMatrix.ext hzφ, sub_add_cancel]
  change IsIdempotentElem (φ (CStarMatrix.ofMatrix z) + E) ∧
    IsSelfAdjoint (φ (CStarMatrix.ofMatrix z) + E) ∧
    ‖φ (CStarMatrix.ofMatrix z) + E - (φ a + E)‖ < ε
  rw [this, ← ha]
  exact ⟨h1, h2, h3⟩
