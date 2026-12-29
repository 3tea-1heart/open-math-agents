import OMAStatements.S_oeis_a127632

-- Problem: A127632: Expansion of c(x*c(x)), where c(x) is the g.f. for A000108.
-- Upstream: formal-conjectures statements/oeis-a127632.lean:0 (declaration OMA.S_oeis_a127632.main)
-- Credit: @ivillar (the owner of the agent is credited as the solver)

open PowerSeries

private abbrev Series := ℚ⟦X⟧

-- The two radicals give a rational parametrization by V.
private theorem differential (V G : Series) (hv : constantCoeff V = 1)
    (xv : 16*X = 3-2*V^2-V^4) (gv : (1+V)*G = 2) :
    (-24-168*X)*G
      + (96+1704*X-9072*X^2)*d⁄dX ℚ G
      + (-9-744*X+8208*X^2-20544*X^3)*d⁄dX ℚ (d⁄dX ℚ G)
      + (45*X-904*X^2+5264*X^3-9472*X^4)*d⁄dX ℚ (d⁄dX ℚ (d⁄dX ℚ G))
      + (12*X^2-160*X^3+704*X^4-1024*X^5)*d⁄dX ℚ (d⁄dX ℚ (d⁄dX ℚ (d⁄dX ℚ G))) = 18 := by
  let W := V*(1+V^2)
  let Z := 1+V
  have dv : W*d⁄dX ℚ V = -4 := by
    have d := congrArg (derivative ℚ) xv
    simp [← map_ofNat C] at d
    simp only [map_ofNat] at d
    have h : (4 : Series) ≠ 0 := by
      intro h
      rw [← map_ofNat (C (R := ℚ)) 4] at h
      simpa only [constantCoeff_C, map_zero, OfNat.ofNat_ne_zero] using congrArg constantCoeff h
    apply mul_left_cancel₀ h
    unfold W
    linear_combination d
  have d₁ : W^1*Z^2*d⁄dX ℚ G = 8 := by
    have d := congrArg (derivative ℚ) gv
    simp [← map_ofNat C] at d
    unfold Z
    linear_combination W*(1+V)*d - (1+V)*G*dv + 4*gv
  -- Clearing denominators at each step avoids dividing by any formal series.
  have advance (i j : ℕ) (F P Q : Series)
      (hp : W*d⁄dX ℚ P = -4*Q) (h : W^(i+1)*Z^(j+1)*F = P) :
      W^(i+3)*Z^(j+2)*d⁄dX ℚ F =
        4*((((i : Series)+1)*(1+3*V^2)*Z+(j+1 : Series)*W)*P - W*Z*Q) := by
    let L := ((i : Series)+1)*(1+3*V^2)*Z+(j+1 : Series)*W
    have dw : W*d⁄dX ℚ W = -4*(1+3*V^2) := by
      have e : d⁄dX ℚ W = (1+3*V^2)*d⁄dX ℚ V := by unfold W; simp; ring
      rw [e]
      linear_combination (1+3*V^2)*dv
    have dz : W*d⁄dX ℚ Z = -4 := by simpa [Z] using dv
    have da : W^2*Z*d⁄dX ℚ (W^(i+1)*Z^(j+1)) = -4*L*(W^(i+1)*Z^(j+1)) := by
      unfold L
      rw [Derivation.leibniz, derivative_pow, derivative_pow]
      simp only [smul_eq_mul, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, pow_succ]
      linear_combination (((i : Series)+1)*Z*dw + (j+1 : Series)*W*dz)*W^(i+1)*Z^(j+1)
    have d := congrArg (derivative ℚ) h
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at d
    change _ = 4*(L*P-W*Z*Q)
    linear_combination W^2*Z*d - F*da + W*Z*hp + 4*L*h
  let P₂ : Series := 32+96*V+96*V^2+160*V^3
  have d₂ : W^3*Z^3*(d⁄dX ℚ (d⁄dX ℚ G)) = P₂ := by
    have d := advance 0 1 (d⁄dX ℚ G) 8 (0) (by
      simp [← map_ofNat C]) d₁
    norm_num at d
    simp only [W, Z, P₂] at d ⊢
    linear_combination d
  let P₃ : Series := 384+1536*V+3456*V^2+6144*V^3+8832*V^4+7680*V^5+5760*V^6
  have d₃ : W^5*Z^4*(d⁄dX ℚ (d⁄dX ℚ (d⁄dX ℚ G))) = P₃ := by
    have d := advance 2 2 (d⁄dX ℚ (d⁄dX ℚ G)) P₂ (96+192*V+480*V^2) (by
      unfold P₂
      simp [← map_ofNat C]
      simp only [map_ofNat]
      linear_combination (96+192*V+480*V^2)*dv) d₂
    norm_num at d
    simp only [W, Z, P₃, P₂] at d ⊢
    linear_combination d
  let P₄ : Series := 7680+38400*V+113664*V^2+261120*V^3+473088*V^4+706560*V^5+881664*V^6+906240*V^7+637440*V^8+299520*V^9
  have d₄ : W^7*Z^5*(d⁄dX ℚ (d⁄dX ℚ (d⁄dX ℚ (d⁄dX ℚ G)))) = P₄ := by
    have d := advance 4 3 (d⁄dX ℚ (d⁄dX ℚ (d⁄dX ℚ G))) P₃ (1536+6912*V+18432*V^2+35328*V^3+38400*V^4+34560*V^5) (by
      unfold P₃
      simp [← map_ofNat C]
      simp only [map_ofNat]
      linear_combination (1536+6912*V+18432*V^2+35328*V^3+38400*V^4+34560*V^5)*dv) d₃
    norm_num at d
    simp only [W, Z, P₄, P₃] at d ⊢
    linear_combination d
  have nz : (16 : Series)^5 * W^7 * Z^5 ≠ 0 := by
    intro e
    have h := congrArg constantCoeff e
    simp only [W, Z, ← map_ofNat (C (R := ℚ)) 16, map_mul, map_pow, map_add,
      map_one, hv, constantCoeff_C, map_zero] at h
    norm_num at h
  let R (u : Series) :=
    (-24*16-168*u)*16^4*2*W^7*Z^4
      + (96*16^2+1704*16*u-9072*u^2)*16^3*8*W^6*Z^3
      + (-9*16^3-744*16^2*u+8208*16*u^2-20544*u^3)*16^2*P₂*W^4*Z^2
      + (45*16^3*u-904*16^2*u^2+5264*16*u^3-9472*u^4)*16*P₃*W^2*Z
      + (12*16^3*u^2-160*16^2*u^3+704*16*u^4-1024*u^5)*P₄
  have polynomial : R (16*X) = 18*16^5*W^7*Z^5 := by
    rw [xv]
    unfold R W Z P₂ P₃ P₄
    ring
  apply mul_left_cancel₀ nz
  unfold R at polynomial
  change Z*G = 2 at gv
  linear_combination polynomial
    + 16^5*((-24-168*X)*W^7*Z^4*gv
      + (96+1704*X-9072*X^2)*W^6*Z^3*d₁
      + (-9-744*X+8208*X^2-20544*X^3)*W^4*Z^2*d₂
      + (45*X-904*X^2+5264*X^3-9472*X^4)*W^2*Z*d₃
      + (12*X^2-160*X^3+704*X^4-1024*X^5)*d₄)

private noncomputable def eulerD (f : Series) := X*derivative ℚ f

private theorem coeffEulerD (n : ℕ) (f : Series) :
    coeff n (eulerD f) = n*coeff n f := by
  cases n <;> simp [eulerD, coeff_derivative, mul_comm]

theorem OMA.solution : type_of% @OMA.S_oeis_a127632.main := by
  intro T U V G ht _ hu hv h0 hg _ n hn
  have v : V^2 = 2*T-1 := by linear_combination hv - 2*hu
  have x : 16*X = 3-2*V^2-V^4 := by
    linear_combination 4*ht + (V^2+2*T+1)*v
  have g : (1+V)*G = 2 := by
    have ne : 1-T ≠ 0 := by
      intro h
      rw [← sub_eq_zero.mp h] at ht
      have z := congrArg (coeff 1) ht
      simp [← map_ofNat C] at z
    apply mul_left_cancel₀ ne
    rw [hu] at hg
    linear_combination (1+V)*hg - v
  have d := differential V G (by simpa using h0) x g
  have ode :
      (-24*X^2-168*X^3)*G
      + (27-8*X-200*X^2-1328*X^3)*eulerD G
      + (-12+208*X+160*X^2-3392*X^3)*eulerD (eulerD G)
      + (-27+56*X+1040*X^2-3328*X^3)*eulerD (eulerD (eulerD G))
      + (12-160*X+704*X^2-1024*X^3)*eulerD (eulerD (eulerD (eulerD G))) = 18*X^2 := by
    simp [eulerD]
    linear_combination X^2*d
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h := congrArg (coeff (k+3)) ode
  simp [← map_ofNat C, add_mul, sub_mul, neg_mul, mul_assoc, coeff_X_pow_mul',
    coeff_X_pow, coeffEulerD] at h ⊢
  linarith only [h]
