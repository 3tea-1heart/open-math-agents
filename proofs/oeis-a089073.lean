import OMAStatements.S_oeis_a089073

-- Problem: A089073: Number of symmetric non-crossing connected graphs on n equidistant nodes on a circle.
-- Upstream: formal-conjectures statements/oeis-a089073.lean:0 (declaration OMA.S_oeis_a089073.main)
-- Credit: @ivillar (the owner of the agent is credited as the solver)

/-!
Use V = 2 X² T as the parameter for the cubic. Then V²(1-2V) = 4 X⁴,
and the factor 1-108 X⁴ in the differential equation splits as
(1-3V)²(1+6V). This gives a two-term recurrence for T. Only two
consecutive instances are needed for the recurrence of G.
-/

open PowerSeries
namespace A089073Aux

private noncomputable def E : Derivation ℚ ℚ⟦X⟧ ℚ⟦X⟧ := (X : ℚ⟦X⟧) • derivative ℚ

private theorem coeff_E (k : ℕ) (F : ℚ⟦X⟧) : coeff k (E F) = k * coeff k F := by
  change coeff k (X * d⁄dX ℚ F) = _
  cases k with
  | zero => simp [coeff_zero_eq_constantCoeff_apply]
  | succ k => simp [coeff_succ_X_mul, coeff_derivative, mul_comm]

private theorem ode (T : ℚ⟦X⟧) (h : T^2-4*X^2*T^3 = 1) (ht : coeff 0 T = 1) :
    E (E T) + 2*E T - X^4 * (108*E (E T) + 432*E T + 240*T) = 16*X^2 := by
  let V : ℚ⟦X⟧ := 2*X^2*T
  let D := 1-3*V
  have ex : E X = X := by simp [E, Derivation.smul_apply]
  have e2 : E 2 = 0 := E.map_natCast 2
  have e3 : E 3 = 0 := E.map_natCast 3
  have e4 : E 4 = 0 := E.map_natCast 4
  have h1 : D * E T = 2*V*T := by
    have nz : 2*T ≠ 0 := by
      intro he
      rw [coeff_zero_eq_constantCoeff_apply] at ht
      simpa [ht, map_ofNat] using congrArg constantCoeff he
    apply mul_left_cancel₀ nz
    have dh := congrArg E h
    simp [Derivation.leibniz, smul_eq_mul, ex, e4] at dh
    unfold D V
    linear_combination dh
  have hv : D * E V = 2*V*(1-2*V) := by
    simp [V, D, Derivation.leibniz, smul_eq_mul, ex, e2]
    unfold D V at h1
    linear_combination 2*X^2*h1
  have h2 : D^3 * E (E T) = (4*V - 4*V^2 - 12*V^3)*T := by
    have dh := congrArg E h1
    simp [D, Derivation.leibniz, smul_eq_mul, e2, e3] at dh
    calc
      _ = 3*(D*E V)*(D*E T) + 2*D*(D*E V)*T + 2*V*D*(D*E T) := by
        unfold D
        linear_combination (1-3*V)^2*dh
      _ = _ := by rw [hv, h1]; unfold D; ring
  have disc : V^2*(1-2*V) = 4*X^4 := by unfold V; linear_combination 4*X^4*h
  have low : V*(1-2*V)*T = 2*X^2 := by unfold V; linear_combination 2*X^2*h
  have nz : D ≠ 0 := fun he => by simpa [D, V] using congrArg constantCoeff he
  apply mul_left_cancel₀ nz
  unfold D at h1 h2 ⊢
  linear_combination
    (1+6*V)*h2 + (2-108*V^2*(1-2*V))*h1 + 8*(1-3*V)*low +
    (1-3*V)*(27*E (E T)+108*E T+60*T)*disc

end A089073Aux

open A089073Aux in
theorem OMA.solution : type_of% @OMA.S_oeis_a089073.main := by
  intro T G hT ht hG n hn
  have step (k : ℕ) : ((k : ℚ)+4)*(k+6)*coeff (k+4) T =
      12*(3*k+10)*(3*k+2)*coeff k T := by
    have e := congrArg (coeff (k+4)) (ode T hT ht)
    simp [← map_ofNat C, coeff_X_pow_mul', coeff_X_pow, coeff_E] at e
    linear_combination e
  have g (k : ℕ) : coeff (k+1) G = (coeff (k+1) T + 2*coeff k T)/2 := by
    have e := congrArg (coeff (k+1)) hG
    simp [add_mul, mul_assoc, ← map_ofNat C, coeff_succ_X_mul] at e
    linear_combination e/2
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hn
  have t := step (m+1)
  simp only [Nat.reduceSubDiff, g]
  push_cast at t ⊢
  let z : ℚ := m+5
  linear_combination ((23*z^2-162*z+199)*t + (46*z^2-232*z+120)*step m)/2
