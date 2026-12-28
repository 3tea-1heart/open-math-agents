import OMAStatements.S_mo_315481
import Mathlib

/-! Same curve as the previous proof: the latitude circle of radius `r` at height `y = √(1 - r²)`. The two intersection points with the great circle of
`n = (a, b, z)` are written down explicitly as `q s` and `q (-s)`, with `s = √(r² - z²)` and `r` times the tangential component of `q w` equal to `w` (`t`).
The finite set is `{q s, q (-s)}` restricted to the parameter circle, so no subtype elements have to be built. `K` is Lagrange's identity:
on an intersection point the square of `r` times the tangential component is `r² - z²`; it gives the membership and the empty case `r² < z²`. -/

open OMA.S_mo_315481 Topology Finset
theorem OMA.solution : type_of% @OMA.S_mo_315481.main := by
  classical
  intro r c f i j k F
  obtain ⟨y, H, h⟩ : ∃ y > 0, y ^ 2 = 1 - r ^ 2 := ⟨√(1 - r ^ 2), Real.sqrt_pos.2 (by nlinarith), Real.sq_sqrt (by nlinarith)⟩
  refine ⟨y, H, .of_comp (g := fun x ↦ (x.1 / r, x.2.1 / r)) (by unfold latitude; fun_prop) (by fun_prop) ?_, fun p ↦ ?_, ?_⟩
  · convert IsEmbedding.subtypeVal using 1
    ext p <;> simp [latitude, i.ne']
  · grind [p.2, dot, latitude]
  rintro ⟨⟨a, b, z⟩, N⟩
  have F := F ⟨_, N⟩
  have : a * a + b * b + z * z = 1 := N
  simp only [dot, latitude, latitudeTangent] at *
  have K (p : ParameterCircle) (g : a * (r * p.1.1) + b * (r * p.1.2) + z * y = 0) : (r * (b * p.1.1 - a * p.1.2)) ^ 2 = r ^ 2 - z ^ 2 := by grind [p.2]
  by_cases l : r ^ 2 < z ^ 2
  · exact ⟨∅, fun p ↦ ⟨by simp, fun g ↦ by nlinarith [K p g]⟩, fun g ↦ ⟨by simp, by simp; grind⟩⟩
  have m := Real.sq_sqrt (show 0 ≤ r ^ 2 - z ^ 2 by grind)
  set s := √(r ^ 2 - z ^ 2)
  have D : 0 < 1 - z ^ 2 := by nlinarith
  let q t := ((b * t - a * y * z) / (r * (1 - z ^ 2)), (-a * t - b * y * z) / (r * (1 - z ^ 2)))
  have t w : a * -(q w).2 + b * (q w).1 + z * 0 = w / r := by simp [q]; field_simp; grind
  refine ⟨({q s, q (-s)} : Finset (ℝ × ℝ)).subtype _, fun p ↦ ?_, fun g ↦ ?_⟩
  · have := p.2
    simp [q, Prod.ext_iff, eq_div_iff (show r * (1 - z ^ 2) ≠ 0 by positivity)]
    refine ⟨fun h ↦ mul_left_cancel₀ D.ne' ?_, fun g ↦ (sq_eq_sq_iff_eq_or_eq_neg.1 (K p g ▸ m.symm)).imp ?_ ?_⟩ <;> clear K <;> grind
  have : 0 < s := by simp [s]; grind
  refine ⟨fun p h ↦ ?_, ?_⟩
  · obtain h | h : p.1 = q s ∨ p.1 = q (-s) := by simpa using h
    all_goals grind [t s, t (-s)]
  · refine .trans ?_ (sum_subtype_of_mem (fun x : ℝ × ℝ ↦ c / |a * -x.2 + b * x.1 + z * 0|) ?_).symm
    · rw [sum_pair fun h ↦ by grind [t s, t (-s)], t, t, F g, if_pos (by grind)]
      simp [abs_div, abs_of_pos, *]
      grind
    · simp [q]; field_simp; grind
