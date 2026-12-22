import OMAReductions.R_wp_atiyah_conjecture_on_configurations_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_wp_atiyah_conjecture_on_configurations_R1_H2_R1.H1 := by
  intro n hn p hinj hncol
  let e0 : Fin 3 → ℝ := fun k => if k = 0 then 1 else 0
  have he0 : e0 ≠ 0 := by
    intro h
    have h0 := congrFun h 0
    norm_num [e0] at h0
  interval_cases n
  · exact False.elim (hncol ⟨0, e0, Fin.elim0, he0, fun j => Fin.elim0 j⟩)
  · exact False.elim (hncol ⟨p 0, e0, fun _ => 0, he0, fun j => by fin_cases j; simp⟩)
  · have hne01 : p 0 ≠ p 1 := by
      intro h
      have hidx := hinj h
      exact absurd (congrArg Fin.val hidx) (by decide)
    have hu : p 1 - p 0 ≠ 0 := sub_ne_zero.mpr hne01.symm
    refine False.elim (hncol ⟨p 0, p 1 - p 0, fun j => if j = 0 then 0 else 1, hu, ?_⟩)
    intro j
    fin_cases j <;> simp
