import OMAReductions.R_mo_445309_R1

/-
Crux. For all s, v, w, A in ℂ[m]⟦t⟧ with constant terms 0, 1, 0, 1,
respectively, writing D = ∂/∂t, if D s = v, D v = -(1+m)*s+2*m*s^3, D w = -m*s^2,
and D A = w*A, then, writing δ = 4*m*(1-m)*∂/∂m and B = A*s,
D² A + δ A + 2*m*t*D A + m*t²*A = 0 and
D² B + δ B + 2*m*t*D B + (1-m+m*t²)*B = 0.
Existence is by Picard iteration, uniqueness by gaining one power of t at each step.
-/

namespace OMA.MO445309

open PowerSeries (coeff X_pow_dvd_iff)
open OMA.S_mo_445309

abbrev R := Polynomial ℂ
abbrev P := PowerSeries R
noncomputable abbrev D := PowerSeries.derivative R
noncomputable abbrev m : P := PowerSeries.C Polynomial.X
noncomputable abbrev t : P := PowerSeries.X
noncomputable abbrev cc : P →+* R := PowerSeries.constantCoeff

theorem coeff_D (f : P) (n : ℕ) : coeff n (D f) = coeff (n+1) f * (↑(n+1) : R) := by
  simp [PowerSeries.coeff_derivative]

theorem integ {n : ℕ} {u : P} (h0 : cc u = 0) (h : t^n ∣ D u) : t^(n+1) ∣ u := by
  rw [X_pow_dvd_iff] at h ⊢
  rintro (_ | i) hi
  · simpa using h0
  · have := h i (by omega)
    rw [coeff_D] at this
    exact (mul_eq_zero.1 this).resolve_right (Nat.cast_ne_zero.2 i.succ_ne_zero)

theorem zero_of_dvd {u : P} (h : ∀ n, t^n ∣ u) : u = 0 :=
  PowerSeries.ext fun n => by simpa using X_pow_dvd_iff.1 (h (n+1)) n (by omega)

noncomputable def integrate (c : R) (f : P) : P :=
  PowerSeries.mk fun
    | 0 => c
    | n+1 => coeff n f * Polynomial.C ((↑(n+1) : ℂ)⁻¹)

theorem D_integrate (c : R) (f : P) : D (integrate c f) = f := by
  ext n : 1
  simp only [coeff_D, integrate, PowerSeries.coeff_mk, mul_assoc]
  rw [← Polynomial.C_eq_natCast, ← map_mul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 n.succ_ne_zero),
    map_one, mul_one]

theorem system_exists {ι : Type} (rhs : (ι → P) → ι → P) (init : ι → R)
    (hr : ∀ n f g, (∀ i, t^n ∣ f i - g i) → ∀ i, t^n ∣ rhs f i - rhs g i) :
    ∃ y : ι → P, (∀ i, cc (y i) = init i) ∧ (∀ i, D (y i) = rhs y i) := by
  let step : (ι → P) → ι → P := fun f i => integrate (init i) (rhs f i)
  let pic : ℕ → ι → P := fun n => (step^[n]) 0
  have hp (n : ℕ) : pic (n+1) = step (pic n) := Function.iterate_succ_apply' _ _ _
  have hi (n : ℕ) (f g : ι → P) (h : ∀ i, t^n ∣ f i - g i) (i : ι) :
      t^(n+1) ∣ step f i - step g i :=
    integ (by simp [step, integrate]) (by simpa [step, D_integrate] using hr n f g h i)
  have hs (n : ℕ) : ∀ i, t^n ∣ pic (n+1) i - pic n i := by
    induction n with
    | zero => simp
    | succ n ih => exact fun i => by simpa only [← hp] using hi n _ _ ih i
  let y : ι → P := fun i => PowerSeries.mk fun j => coeff j (pic (j+1) i)
  have hy (n : ℕ) (i : ι) : t^n ∣ y i - pic n i := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [X_pow_dvd_iff]
      intro j hj
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hl | rfl
      · have := dvd_sub ih (hs n i)
        rw [sub_sub_sub_cancel_right] at this
        exact X_pow_dvd_iff.1 this j hl
      · simp [y]
  have hy' (i : ι) : y i = step y i := by
    ext n : 1
    have := dvd_sub (hy (n+1) i) (show t^(n+1) ∣ step y i - pic (n+1) i by
      rw [hp]; exact hi n _ _ (hy n) i)
    rw [sub_sub_sub_cancel_right] at this
    simpa [sub_eq_zero] using X_pow_dvd_iff.1 this n (by omega)
  exact ⟨y, fun i => congrArg cc (hy' i), fun i => (congrArg D (hy' i)).trans (D_integrate _ _)⟩

noncomputable def dc : Derivation ℂ R R :=
  (4*Polynomial.X*(1-Polynomial.X) : R) • Polynomial.derivative'

theorem dc_apply (f : R) : dc f = 4*Polynomial.X*(1-Polynomial.X)*Polynomial.derivative f := rfl

noncomputable def dl (f : P) : P := PowerSeries.mk fun n => dc (coeff n f)

noncomputable def delta : Derivation ℤ P P :=
  .mk' (AddMonoidHom.mk' dl fun _ _ => by ext : 1; simp [dl]).toIntLinearMap fun f g =>
    show dl (f*g) = f * dl g + g * dl f by
      ext n : 1
      rw [mul_comm g]
      simp [dl, PowerSeries.coeff_mul, ← Finset.sum_add_distrib, mul_comm (dc _)]

theorem coeff_delta (f : P) (n : ℕ) : coeff n (delta f) = dc (coeff n f) :=
  show coeff n (dl f) = _ from PowerSeries.coeff_mk _ _

theorem cc_delta (f : P) : cc (delta f) = dc (cc f) := by simpa using coeff_delta f 0

theorem D_delta (f : P) : D (delta f) = delta (D f) := by
  ext n : 1
  simp [coeff_D, coeff_delta, mul_comm]

theorem delta_m : delta m = 4*m*(1-m) := by
  have h : delta m = PowerSeries.C (dc Polynomial.X) := by
    ext n : 1
    simp [coeff_delta, PowerSeries.coeff_C, apply_ite dc]
  simp [h, dc_apply, map_ofNat]

theorem two0 : D 2 = 0 ∧ delta 2 = 0 := by simp [← one_add_one_eq_two]

noncomputable def jet (n : ℕ) (f : P) : R := (n.factorial : R) * coeff n f

theorem jet_zero (f : P) : jet 0 f = cc f := by simp [jet]

theorem jet_D (n : ℕ) (f : P) : jet n (D f) = jet (n+1) f := by
  rw [jet, coeff_D, jet, Nat.factorial_succ, Nat.cast_mul]
  ring

def SatisfiesPDE (c : R) (f : P) : Prop :=
  D (D f) + delta f + PowerSeries.C (2*Polynomial.X)*(t*D f) +
    m*(t^2*f) + PowerSeries.C c*f = 0

noncomputable def nextJet (c : R) (n : ℕ) (u v : R) : R :=
  -dc v - (2*Polynomial.X*((n+2 : ℕ) : R)+c)*v -
    Polynomial.X*((n+2 : ℕ) : R)*((n+1 : ℕ) : R)*u

theorem jet_rec {f : P} {c : R} (h : SatisfiesPDE c f) (n : ℕ) :
    jet (n+4) f = nextJet c n (jet n f) (jet (n+2) f) := by
  have hh := congrArg (coeff (n+1+1)) h
  simp only [map_add, map_zero, coeff_D, coeff_delta, PowerSeries.coeff_C_mul, pow_two,
    mul_assoc, PowerSeries.coeff_succ_X_mul, Nat.cast_add, Nat.cast_one] at hh
  simp [jet, nextJet, Nat.factorial_succ]
  linear_combination (((n:R)+2)*((n:R)+1)*(n.factorial:R)) * hh

theorem matchJets {f : P} {c : R} (h : SatisfiesPDE c f) (even odd : ℕ → R)
    (h0 : cc f = even 0) (h1 : cc (D f) = odd 0)
    (h2 : cc (D (D f)) = even 1) (h3 : cc (D (D (D f))) = odd 1)
    (he : ∀ n, even (n+2) = nextJet c (2*n) (even n) (even (n+1)))
    (ho : ∀ n, odd (n+2) = nextJet c (2*n+1) (odd n) (odd (n+1)))
    (n : ℕ) : jet (2*n) f = even n ∧ jet (2*n+1) f = odd n := by
  simp only [← jet_zero, jet_D] at h0 h1 h2 h3
  induction n using Nat.twoStepInduction with
  | zero => exact ⟨h0, h1⟩
  | one => exact ⟨h2, h3⟩
  | more n ih ih' =>
    rw [he, ho, ← ih.1, ← ih.2, ← ih'.1, ← ih'.2]
    exact ⟨jet_rec h (2*n), jet_rec h (2*n+1)⟩

noncomputable def aJet (n : ℕ) : R := -(-1 : R)^n * (a n).map (Int.castRingHom ℂ)
noncomputable def bJet (n : ℕ) : R := (-1 : R)^n * (b n).map (Int.castRingHom ℂ)

noncomputable def specialize (k : ℂ) : P →+* PowerSeries ℂ :=
  PowerSeries.map (Polynomial.evalRingHom (k^2))

theorem specialize_D (k : ℂ) (f : P) :
    specialize k (D f) = PowerSeries.derivative ℂ (specialize k f) := by
  ext n : 1
  simp [specialize, PowerSeries.coeff_derivative]

theorem specialize_m (k : ℂ) : specialize k m = PowerSeries.C (k^2) := by simp [specialize]

theorem coeff_specialize (k : ℂ) (f : P) (n : ℕ) :
    coeff n (specialize k f) = (jet n f).eval (k^2) / n.factorial := by
  simp [specialize, jet, n.factorial_ne_zero]

theorem h3 : OMA.R_mo_445309_R1.H3 := by
  intro k _
  obtain ⟨y, hy, hd⟩ := system_exists
    (fun y : Fin 4 → P => ![y 1, -(1+m)*y 0+2*m*y 0^3, -m*y 0^2, y 2*y 3]) ![0,1,0,1] (by
    intro n f g h i
    simp only [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq] at h ⊢
    fin_cases i <;> simp [h])
  simp [Fin.forall_fin_succ] at hy hd
  obtain ⟨hs0, hv0, hw0, hA0⟩ := hy
  obtain ⟨hs, hv, hw, hA⟩ := hd
  generalize y 0 = s, y 1 = v, y 2 = w, y 3 = A at *
  -- the Jacobi first integral
  have he : v^2 = 1-(1+m)*s^2+m*s^4 := by
    apply PowerSeries.derivative.ext
    · simp [hs, hv]; ring
    · simp [hs0, hv0]
  let W := w+m*t
  have hW : D W = m*(1-s^2) := by simp [W, hw]; ring
  have hW0 : cc W = 0 := by simp [W, hw0]
  let p := 2*m*s*(1-s^2)-2*W*v
  -- the modulus derivative and p solve the same linearized equation
  have hds : delta s = p := by
    have h (n : ℕ) : t^n ∣ delta s - p ∧ t^n ∣ D (delta s - p) := by
      induction n with
      | zero => simp
      | succ n ih =>
        refine ⟨integ (by simp [cc_delta, hs0, p, hW0]) ih.2,
          integ (by simp [D_delta, hs, cc_delta, hv0, p, hW, hs0, hW0, two0]) ?_⟩
        rw [show D (D (delta s - p)) = (-(1+m)+6*m*s^2)*(delta s - p) by
          simp [D_delta, hs, hv, hW, delta_m, two0, p]
          linear_combination 8*m*s*he]
        exact ih.1.mul_left _
    exact sub_eq_zero.1 (zero_of_dvd fun n => (h n).1)
  let F := m*s^2-W^2-m*(1-m)*t^2
  have hdw : delta w = D F := by
    apply PowerSeries.derivative.ext
    · simp [D_delta, hw, F, hs, hv, hW, delta_m, hds, p, two0]
      linear_combination -2*m*he
    · simp [cc_delta, hw0, F, hs, hW, hs0, hW0]
  have hdA : delta A = A*F := by
    have h (n : ℕ) : t^n ∣ delta A - A*F := by
      induction n with
      | zero => simp
      | succ n ih =>
        refine integ (by simp [cc_delta, hA0, F, hs0, hW0]) ?_
        rw [show D (delta A - A*F) = w*(delta A - A*F) by simp [D_delta, hA, hdw]; ring]
        exact ih.mul_left w
    exact sub_eq_zero.1 (zero_of_dvd h)
  have jA := matchJets (c := 0) (f := A)
    (by simp [SatisfiesPDE, hA, hdA, hw, F, W, map_ofNat]; ring) aJet 0
    (by simp [hA0, aJet, a]) (by simp [hA, hw0]) (by simp [hA, hw, hs0, hw0, aJet, a])
    (by simp [hA, hw, hs, hs0, hw0])
    (fun n => by simp [aJet, nextJet, a, dc_apply, Polynomial.derivative_map, pow_succ]; ring)
    (fun n => by simp [nextJet])
  have jB := matchJets (c := 1-Polynomial.X) (f := A*s)
    (by simp [SatisfiesPDE, hA, hdA, hw, hs, hv, hds, F, p, W, map_ofNat]; ring) 0 bJet
    (by simp [hs0]) (by simp [hs, hA, hA0, hv0, hs0, bJet, b])
    (by simp [hs, hv, hw, hA, hA0, hv0, hs0, hw0])
    (by simp [hs, hv, hw, hA, hA0, hv0, hs0, hw0, two0, bJet, b])
    (fun n => by simp [nextJet])
    (fun n => by
      simp [bJet, nextJet, b, dc_apply, Polynomial.derivative_map, Polynomial.derivative_pow, pow_succ]
      ring)
  have hA' : specialize k A = denominator k := by
    ext n : 1
    rw [coeff_specialize, denominator, PowerSeries.coeff_mk]
    obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' n
    · simp [(jA j).1, aJet, Polynomial.eval_map]
    · simp [(jA j).2, Nat.add_mod]
  have hB' : specialize k (A*s) = numerator k := by
    ext n : 1
    rw [coeff_specialize, numerator, PowerSeries.coeff_mk]
    obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' n
    · simp [(jB j).1]
    · simp [(jB j).2, bJet, Polynomial.eval_map, Nat.add_mod, Nat.mul_add_div]
  rw [← hA', ← hB']
  have := congrArg (specialize k) (show A*D (D A)-(D A)^2 = -m*(A*s)^2 by simp [hA, hw]; ring)
  simpa [specialize_D, specialize_m] using this

end OMA.MO445309

theorem OMA.solution : OMA.R_mo_445309_R1.H3 := by
  exact OMA.MO445309.h3
