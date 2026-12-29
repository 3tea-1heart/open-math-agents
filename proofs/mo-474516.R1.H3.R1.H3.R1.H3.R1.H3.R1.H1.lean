import OMAReductions.R_mo_474516_R1_H3_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_474516_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1

private lemma coeff_mul_single_sub_two {G : Type} [Group G] (r : MonoidAlgebra ℤ G) (x g : G) :
    (r * (MonoidAlgebra.single x (1 : ℤ) - 2)).coeff g = r.coeff (g * x⁻¹) - 2 * r.coeff g := by
  rw [mul_sub, mul_two, two_mul]
  simp

private lemma right_nzd {G : Type} [Group G] (x : G)
    (r : MonoidAlgebra ℤ G) (hr : r * (MonoidAlgebra.single x (1 : ℤ) - 2) = 0) :
    r = 0 := by
  have h : ∀ g, r.coeff (g * x⁻¹) = 2 * r.coeff g := fun g =>
    sub_eq_zero.mp (by rw [← coeff_mul_single_sub_two, hr]; rfl)
  ext g
  by_contra hg
  obtain ⟨m, hm, hmax⟩ := r.coeff.support.exists_max_image (fun g => (r.coeff g).natAbs)
    ⟨g, Finsupp.mem_support_iff.mpr hg⟩
  rw [Finsupp.mem_support_iff] at hm
  have := hmax (m * x⁻¹) (by simpa [h] using hm)
  rw [h] at this
  omega

private lemma toWord_mul_mk (u : FreeGroup Bool) (p : Bool × Bool)
    (h : u.toWord.getLast? ≠ some (p.1, !p.2)) :
    (u * FreeGroup.mk [p]).toWord = u.toWord ++ [p] := by
  rw [FreeGroup.toWord_mul, FreeGroup.toWord_mk, FreeGroup.reduce_singleton]
  refine FreeGroup.IsReduced.reduce_eq <|
    FreeGroup.isReduced_toWord.append (List.isChain_singleton p) fun a ha b hb hab => ?_
  obtain rfl : p = b := by simpa using hb
  by_contra hne
  exact h <| ha.trans <| congrArg some <| Prod.ext hab <| Bool.eq_not.mpr hne

end OMA.P_mo_474516_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1

open OMA.P_mo_474516_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1 in
theorem OMA.solution : OMA.R_mo_474516_R1_H3_R1_H3_R1_H3_R1_H3_R1.H1 := by
  intro G _ I hore x y hφ
  classical
  have hb : MonoidAlgebra.single y (1 : ℤ) - 2 ∉ I := fun h => by
    have := Ideal.span_le (I := RingHom.ker (MonoidAlgebra.lift ℤ ℤ G 1)).mpr
      (by rintro z ⟨g, rfl⟩; simp) h
    simp [map_ofNat] at this
  obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot <|
    hore (MonoidAlgebra.single x 1 - 2) _ (right_nzd x) hb
  simp only [Submodule.mem_inf, Ideal.mem_span_singleton'] at hz
  choose q hq using show ∀ i : Bool, ∃ q, q * (MonoidAlgebra.single (if i then x else y) (1 : ℤ) - 2) = z from
    Bool.forall_bool.mpr hz.symm
  obtain ⟨g₀, hg₀⟩ : ∃ g, z.coeff g ≠ 0 := by
    by_contra! h
    exact hz0 (by ext g; exact h g)
  have hinj := (mul_right_injective g₀).comp hφ
  let t := fun i => (q i).coeff.comapDomain _ hinj.injOn
  have heq : ∀ w i, t i (w * FreeGroup.mk [(i, false)]) - 2 * t i w =
      z.coeff (g₀ * FreeGroup.lift (fun b : Bool => if b then x else y) w) := by
    intro w i
    rw [← hq i, coeff_mul_single_sub_two]
    simp [t, FreeGroup.lift_mk, mul_assoc]
  let S := Finset.univ.biUnion fun i => (t i).support
  have hS : ∀ i w, t i w ≠ 0 → w ∈ S := fun i w h =>
    Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finsupp.mem_support_iff.mpr h⟩
  obtain ⟨w, hwS, hwmax⟩ := S.exists_max_image (fun w => w.toWord.length) <| by
    by_contra h
    have h0 : ∀ i w, t i w = 0 := fun i w => by_contra fun hw => h ⟨w, hS i w hw⟩
    exact hg₀ (by simpa [h0] using (heq 1 true).symm)
  have hlong : ∀ u p, u.toWord.getLast? ≠ some (p.1, !p.2) →
      w.toWord.length ≤ u.toWord.length → ∀ i, t i (u * FreeGroup.mk [p]) = 0 := by
    intro u p hu hlen i
    by_contra h
    have := hwmax _ (hS i _ h)
    rw [toWord_mul_mk u p hu, List.length_append, List.length_singleton] at this
    omega
  have key : ∀ i, t i w ≠ 0 → w.toWord.getLast? = some (i, false) := by
    intro i hi
    by_contra h
    have hu := toWord_mul_mk w (i, true) h
    have h1 := hlong w (i, true) h le_rfl
    have h2 := hlong (w * FreeGroup.mk [(i, true)]) (!i, false) (by simp [hu]) (by simp [hu]) (!i)
    have h3 := heq (w * FreeGroup.mk [(i, true)])
    have h4 : w * FreeGroup.mk [(i, true)] * FreeGroup.mk [(i, false)] = w := mul_inv_cancel_right _ _
    have h5 := h3 i
    have h6 := h3 (!i)
    rw [h4, h1] at h5
    rw [h2, h1] at h6
    omega
  simp only [S, Finset.mem_biUnion, Finsupp.mem_support_iff] at hwS
  obtain ⟨i, -, hi⟩ := hwS
  have hlast := key i hi
  have hj : t (!i) w = 0 := by
    by_contra h
    simpa [hlast] using key _ h
  have h1 := heq w i
  have h2 := heq w (!i)
  rw [hlong w (i, false) (by simp [hlast]) le_rfl] at h1
  rw [hlong w (!i, false) (by simp [hlast]) le_rfl, hj] at h2
  omega
