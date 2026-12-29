import OMAStatements.S_mo_318960
import Mathlib

-- Problem: mo-318960
-- Upstream: https://mathoverflow.net/questions/318960
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

section
open OMA.S_mo_318960

theorem OMA.mo318960_ne {k : Type} [Field k] (lam : k) (hl0 : lam ≠ 0) (hl1 : lam ≠ 1)
    (Q : E2) (x : k) (hx0 : x ≠ 0) (hx1 : x ≠ 1) (hxl : x ≠ lam) :
    transX lam Q x ≠ 0 ∧ transX lam Q x ≠ 1 ∧ transX lam Q x ≠ lam := by
  cases Q <;> grind [transX]

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_318960.main := by
  intro k _ lam h2 hl0 hl1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro P Q x y hE hx0 hx1 hxl
    have := OMA.mo318960_ne lam hl0 hl1 Q x hx0 hx1 hxl
    refine ⟨?_, ?_, ?_⟩ <;> cases P <;> cases Q <;>
      simp only [OnLegendre, transX, transY, e2Add, div_eq_mul_inv, mul_inv] at * <;> grind
  · intro P Q x hx0 hx1 hxl
    have := OMA.mo318960_ne lam hl0 hl1 P x hx0 hx1 hxl
    cases P <;> cases Q <;> grind [canonFn, thetaCocycle, e2Add, transX]
  · intro ⟨P, a⟩ ⟨Q, b⟩ ⟨R, c⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> cases P <;> cases Q <;> cases R <;>
      grind [thetaMul, thetaInv, thetaOne, e2Add, thetaCocycle, weilPairing]
  · intro ⟨P, a⟩ hg
    refine ⟨fun H => ?_, fun (hP : P = .inf) ⟨Q, b⟩ _ => ?_⟩
    · have := H ⟨.p0, 1⟩ one_ne_zero
      have := H ⟨.p1, 1⟩ one_ne_zero
      cases P <;> grind [thetaMul, e2Add, thetaCocycle]
    · cases Q <;> grind [thetaMul, e2Add, thetaCocycle]
  · intro ⟨P, a⟩ ⟨Q, b⟩ ⟨c0, c1⟩
    refine ⟨fun x hx0 hx1 hxl => ?_, ?_, ?_⟩
    · have := OMA.mo318960_ne lam hl0 hl1 P x hx0 hx1 hxl
      cases P <;> grind [evalSection, thetaAct, canonFn, transX]
    all_goals cases P <;> cases Q <;> grind [thetaAct, thetaOne, thetaMul, e2Add, thetaCocycle]
  · rintro ⟨⟨c0, c1⟩, hne, H⟩
    obtain ⟨a, ha⟩ := H ⟨.p0, 1⟩ one_ne_zero
    obtain ⟨b, hb⟩ := H ⟨.p1, 1⟩ one_ne_zero
    grind [thetaAct, smulSection]
  · intro mu nu hmu hnu
    have hm : mu ≠ 0 := fun h => hl0 (by grind)
    have : nu ≠ 0 := fun h => hl1 (by grind)
    have hp : 1 + mu ≠ 0 := fun h => hl1 (by grind)
    have := mul_ne_zero h2 hm
    have := mul_ne_zero this hp
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, fun ⟨c0, c1⟩ => ⟨(c0 * mu + c1) / (2 * mu),
      nu * (c0 * mu - c1) / (2 * mu * (1 + mu)), ?_, fun a' b' h => ?_⟩⟩ <;>
      grind [thetaMul, thetaOne, thetaAct, theta0, theta1, smulSection, addSection, e2Add,
        thetaCocycle]

end
