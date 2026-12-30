import OMAStatements.S_mo_435493
open OMA.S_mo_435493

noncomputable def OMA.t : ℝ := (1 + Real.sqrt 5) / 2

theorem OMA.t_sq : OMA.t ^ 2 = OMA.t + 1 := by
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)
  unfold OMA.t
  linear_combination (1/4 : ℝ) * h

theorem OMA.t_lo : (1.618 : ℝ) < OMA.t := by
  have h : (2.236 : ℝ) < Real.sqrt 5 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  unfold OMA.t; linarith

theorem OMA.t_hi : OMA.t < (1.6181 : ℝ) := by
  have h : Real.sqrt 5 < (2.2362 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  unfold OMA.t; linarith

theorem OMA.sub2 (a b c d e f : ℝ) :
    (!₂[a, b, c] : EuclideanSpace ℝ (Fin 3)) - !₂[d, e, f] = !₂[a - d, b - e, c - f] := by
  ext i; fin_cases i <;> simp

theorem OMA.smul2 (r a b c : ℝ) :
    r • (!₂[a, b, c] : EuclideanSpace ℝ (Fin 3)) = !₂[r * a, r * b, r * c] := by
  ext i; fin_cases i <;> simp

theorem OMA.nsq (a b c : ℝ) : ‖(!₂[a, b, c] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = a^2 + b^2 + c^2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_three]

theorem OMA.inn (a b c d e f : ℝ) :
    inner ℝ (!₂[a, b, c] : EuclideanSpace ℝ (Fin 3)) (!₂[d, e, f]) = a * d + b * e + c * f := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]; ring

theorem OMA.eq2 {a b c d e f : ℝ} (h1 : a = d) (h2 : b = e) (h3 : c = f) :
    (!₂[a, b, c] : EuclideanSpace ℝ (Fin 3)) = !₂[d, e, f] := by
  subst h1 h2 h3; rfl

theorem OMA.inj2 {a b c d e f : ℝ} (h : (!₂[a, b, c] : EuclideanSpace ℝ (Fin 3)) = !₂[d, e, f]) :
    a = d ∧ b = e ∧ c = f := by
  have h1 := congrArg (λ v : EuclideanSpace ℝ (Fin 3) => v 0) h
  have h2 := congrArg (λ v : EuclideanSpace ℝ (Fin 3) => v 1) h
  have h3 := congrArg (λ v : EuclideanSpace ℝ (Fin 3) => v 2) h
  simp at h1 h2 h3
  exact ⟨h1, h2, h3⟩

theorem OMA.norm2 (a b c : ℝ) :
    ‖(!₂[a, b, c] : EuclideanSpace ℝ (Fin 3))‖ = Real.sqrt (a^2 + b^2 + c^2) := by
  rw [← OMA.nsq, Real.sqrt_sq (norm_nonneg _)]

noncomputable def OMA.X : Fin 10 → EuclideanSpace ℝ (Fin 3) :=
  ![!₂[1, -OMA.t, 0], !₂[OMA.t, 0, 1], !₂[0, 1, -OMA.t], !₂[-1, OMA.t, 0], !₂[-1, -OMA.t, 0],
    !₂[0, -1, OMA.t], !₂[OMA.t, 0, -1], !₂[1, OMA.t, 0], !₂[-OMA.t, 0, -1], !₂[-OMA.t, 0, 1]]

def OMA.sg : Equiv.Perm (Fin 10) := Equiv.swap 1 5 * Equiv.swap 2 8 * Equiv.swap 4 6 * Equiv.swap 7 9

theorem OMA.hX0 : OMA.X 0 = !₂[1, -OMA.t, 0] := rfl
theorem OMA.hX1 : OMA.X 1 = !₂[OMA.t, 0, 1] := rfl
theorem OMA.hX2 : OMA.X 2 = !₂[0, 1, -OMA.t] := rfl
theorem OMA.hX3 : OMA.X 3 = !₂[-1, OMA.t, 0] := rfl
theorem OMA.hX4 : OMA.X 4 = !₂[-1, -OMA.t, 0] := rfl
theorem OMA.hX5 : OMA.X 5 = !₂[0, -1, OMA.t] := rfl
theorem OMA.hX6 : OMA.X 6 = !₂[OMA.t, 0, -1] := rfl
theorem OMA.hX7 : OMA.X 7 = !₂[1, OMA.t, 0] := rfl
theorem OMA.hX8 : OMA.X 8 = !₂[-OMA.t, 0, -1] := rfl
theorem OMA.hX9 : OMA.X 9 = !₂[-OMA.t, 0, 1] := rfl

theorem OMA.vel {k : ℕ} (Z : Fin k → EuclideanSpace ℝ (Fin 3)) (j : Fin k) (c : ℝ) (hc : 0 < c)
    (hn : ‖Z (next j) - Z j‖ ^ 2 * c ^ 2 = 1) :
    velocity Z j = c • (Z (next j) - Z j) := by
  unfold velocity
  congr 1
  have h0 : 0 ≤ ‖Z (next j) - Z j‖ * c := mul_nonneg (norm_nonneg _) hc.le
  have h1 : (‖Z (next j) - Z j‖ * c) ^ 2 = 1 := by rw [mul_pow]; exact hn
  have h2 : ‖Z (next j) - Z j‖ * c = 1 := by
    rwa [pow_eq_one_iff_of_nonneg h0 two_ne_zero] at h1
  exact inv_eq_of_mul_eq_one_right h2

theorem OMA.seg (Z : Fin 10 → EuclideanSpace ℝ (Fin 3)) (hZ : Function.Injective Z) (R : ℝ)
    (hR : ∀ m, ‖Z m‖ = R) :
    ∀ j m : Fin 10, Z m ∉ openSegment ℝ (Z j) (Z (next j)) := by
  have hj : ∀ j : Fin 10, j ≠ next j := by decide
  intro j m hm
  obtain ⟨a, b, ha, hb, hab, h⟩ := hm
  have hne : Z j ≠ Z (next j) := λ h' => hj j (hZ h')
  have := norm_combo_lt_of_ne (le_of_eq (hR j)) (le_of_eq (hR (next j))) hne ha hb hab
  rw [h, hR m] at this
  exact lt_irrefl _ this

-- Both cycles use the same ten points. Certify a velocity from the two
-- endpoints, the inverse length, and three scalar equalities.
lemma OMA.edgeVelocity (Z : Fin 10 → EuclideanSpace ℝ (Fin 3)) (j : Fin 10)
    (a b c d e f r : ℝ) {x y z : ℝ} (hp : 0 < r)
    (hn : ((a-d)^2 + (b-e)^2 + (c-f)^2) * r^2 = 1)
    (hu : Z (next j) = !₂[a,b,c] := by rfl)
    (hv : Z j = !₂[d,e,f] := by rfl)
    (hx : r * (a-d) = x := by nlinarith [OMA.t_sq])
    (hy : r * (b-e) = y := by nlinarith [OMA.t_sq])
    (hz : r * (c-f) = z := by nlinarith [OMA.t_sq]) :
    velocity Z j = !₂[x,y,z] := by
  rw [OMA.vel Z j r hp (by rw [hu,hv,OMA.sub2,OMA.nsq]; exact hn),
    hu,hv,OMA.sub2,OMA.smul2]
  exact OMA.eq2 hx hy hz

lemma OMA.vX0 : velocity OMA.X 0 = !₂[(-1/2 : ℝ) + (1/2 : ℝ) * OMA.t, (1/2 : ℝ) * OMA.t, (1/2 : ℝ)] :=
  OMA.edgeVelocity OMA.X 0 OMA.t 0 1 1 (-OMA.t) 0 (1/2 : ℝ)
    (by norm_num) (by linear_combination (1/2 : ℝ) * OMA.t_sq)

lemma OMA.vX1 : velocity OMA.X 1 = !₂[(-1/2 : ℝ), (-1/2 : ℝ) + (1/2 : ℝ) * OMA.t, (-1/2 : ℝ) * OMA.t] :=
  OMA.edgeVelocity OMA.X 1 0 1 (-OMA.t) OMA.t 0 1 ((OMA.t - 1)/2)
    (by linarith [OMA.t_lo]) (by linear_combination ((1 + OMA.t^2)/2) * OMA.t_sq)

lemma OMA.vX2 : velocity OMA.X 2 = !₂[(-1/2 : ℝ), (-1/2 : ℝ) + (1/2 : ℝ) * OMA.t, (1/2 : ℝ) * OMA.t] :=
  OMA.edgeVelocity OMA.X 2 (-1) OMA.t 0 0 1 (-OMA.t) (1/2 : ℝ)
    (by norm_num) (by linear_combination (1/2 : ℝ) * OMA.t_sq)

lemma OMA.vX3 : velocity OMA.X 3 = !₂[(0 : ℝ), (-1 : ℝ), (0 : ℝ)] :=
  OMA.edgeVelocity OMA.X 3 (-1) (-OMA.t) 0 (-1) OMA.t 0 ((OMA.t - 1)/2)
    (by linarith [OMA.t_lo]) (by linear_combination (1 - OMA.t + OMA.t^2) * OMA.t_sq)

lemma OMA.vX4 : velocity OMA.X 4 = !₂[(1/2 : ℝ), (-1/2 : ℝ) + (1/2 : ℝ) * OMA.t, (1/2 : ℝ) * OMA.t] :=
  OMA.edgeVelocity OMA.X 4 0 (-1) OMA.t (-1) (-OMA.t) 0 (1/2 : ℝ)
    (by norm_num) (by linear_combination (1/2 : ℝ) * OMA.t_sq)

lemma OMA.vX5 : velocity OMA.X 5 = !₂[(1/2 : ℝ), (-1/2 : ℝ) + (1/2 : ℝ) * OMA.t, (-1/2 : ℝ) * OMA.t] :=
  OMA.edgeVelocity OMA.X 5 OMA.t 0 (-1) 0 (-1) OMA.t ((OMA.t - 1)/2)
    (by linarith [OMA.t_lo]) (by linear_combination ((1 + OMA.t^2)/2) * OMA.t_sq)

lemma OMA.vX6 : velocity OMA.X 6 = !₂[(1/2 : ℝ) + (-1/2 : ℝ) * OMA.t, (1/2 : ℝ) * OMA.t, (1/2 : ℝ)] :=
  OMA.edgeVelocity OMA.X 6 1 OMA.t 0 OMA.t 0 (-1) (1/2 : ℝ)
    (by norm_num) (by linear_combination (1/2 : ℝ) * OMA.t_sq)

lemma OMA.vX7 : velocity OMA.X 7 = !₂[(-1/2 : ℝ) * OMA.t, (-1/2 : ℝ), (1/2 : ℝ) + (-1/2 : ℝ) * OMA.t] :=
  OMA.edgeVelocity OMA.X 7 (-OMA.t) 0 (-1) 1 OMA.t 0 ((OMA.t - 1)/2)
    (by linarith [OMA.t_lo]) (by linear_combination ((1 + OMA.t^2)/2) * OMA.t_sq)

lemma OMA.vX8 : velocity OMA.X 8 = !₂[(0 : ℝ), (0 : ℝ), (1 : ℝ)] :=
  OMA.edgeVelocity OMA.X 8 (-OMA.t) 0 1 (-OMA.t) 0 (-1) (1/2 : ℝ)
    (by norm_num) (by ring)

lemma OMA.vX9 : velocity OMA.X 9 = !₂[(1/2 : ℝ) * OMA.t, (-1/2 : ℝ), (1/2 : ℝ) + (-1/2 : ℝ) * OMA.t] :=
  OMA.edgeVelocity OMA.X 9 1 (-OMA.t) 0 (-OMA.t) 0 1 ((OMA.t - 1)/2)
    (by linarith [OMA.t_lo]) (by linear_combination ((1 + OMA.t^2)/2) * OMA.t_sq)

lemma OMA.vY0 : velocity (OMA.X ∘ OMA.sg) 0 = !₂[(-1/2 : ℝ), (-1/2 : ℝ) + (1/2 : ℝ) * OMA.t, (1/2 : ℝ) * OMA.t] :=
  OMA.edgeVelocity (OMA.X ∘ OMA.sg) 0 0 (-1) OMA.t 1 (-OMA.t) 0 (1/2 : ℝ)
    (by norm_num) (by linear_combination (1/2 : ℝ) * OMA.t_sq)

lemma OMA.vY1 : velocity (OMA.X ∘ OMA.sg) 1 = !₂[(-1/2 : ℝ), (-1/2 : ℝ) + (1/2 : ℝ) * OMA.t, (-1/2 : ℝ) * OMA.t] :=
  OMA.edgeVelocity (OMA.X ∘ OMA.sg) 1 (-OMA.t) 0 (-1) 0 (-1) OMA.t ((OMA.t - 1)/2)
    (by linarith [OMA.t_lo]) (by linear_combination ((1 + OMA.t^2)/2) * OMA.t_sq)

lemma OMA.vY2 : velocity (OMA.X ∘ OMA.sg) 2 = !₂[(-1/2 : ℝ) + (1/2 : ℝ) * OMA.t, (1/2 : ℝ) * OMA.t, (1/2 : ℝ)] :=
  OMA.edgeVelocity (OMA.X ∘ OMA.sg) 2 (-1) OMA.t 0 (-OMA.t) 0 (-1) (1/2 : ℝ)
    (by norm_num) (by linear_combination (1/2 : ℝ) * OMA.t_sq)

lemma OMA.vY3 : velocity (OMA.X ∘ OMA.sg) 3 = !₂[(1/2 : ℝ) * OMA.t, (-1/2 : ℝ), (1/2 : ℝ) + (-1/2 : ℝ) * OMA.t] :=
  OMA.edgeVelocity (OMA.X ∘ OMA.sg) 3 OMA.t 0 (-1) (-1) OMA.t 0 ((OMA.t - 1)/2)
    (by linarith [OMA.t_lo]) (by linear_combination ((1 + OMA.t^2)/2) * OMA.t_sq)

lemma OMA.vY4 : velocity (OMA.X ∘ OMA.sg) 4 = !₂[(0 : ℝ), (0 : ℝ), (1 : ℝ)] :=
  OMA.edgeVelocity (OMA.X ∘ OMA.sg) 4 OMA.t 0 1 OMA.t 0 (-1) (1/2 : ℝ)
    (by norm_num) (by ring)

lemma OMA.vY5 : velocity (OMA.X ∘ OMA.sg) 5 = !₂[(-1/2 : ℝ) * OMA.t, (-1/2 : ℝ), (1/2 : ℝ) + (-1/2 : ℝ) * OMA.t] :=
  OMA.edgeVelocity (OMA.X ∘ OMA.sg) 5 (-1) (-OMA.t) 0 OMA.t 0 1 ((OMA.t - 1)/2)
    (by linarith [OMA.t_lo]) (by linear_combination ((1 + OMA.t^2)/2) * OMA.t_sq)

lemma OMA.vY6 : velocity (OMA.X ∘ OMA.sg) 6 = !₂[(1/2 : ℝ) + (-1/2 : ℝ) * OMA.t, (1/2 : ℝ) * OMA.t, (1/2 : ℝ)] :=
  OMA.edgeVelocity (OMA.X ∘ OMA.sg) 6 (-OMA.t) 0 1 (-1) (-OMA.t) 0 (1/2 : ℝ)
    (by norm_num) (by linear_combination (1/2 : ℝ) * OMA.t_sq)

lemma OMA.vY7 : velocity (OMA.X ∘ OMA.sg) 7 = !₂[(1/2 : ℝ), (-1/2 : ℝ) + (1/2 : ℝ) * OMA.t, (-1/2 : ℝ) * OMA.t] :=
  OMA.edgeVelocity (OMA.X ∘ OMA.sg) 7 0 1 (-OMA.t) (-OMA.t) 0 1 ((OMA.t - 1)/2)
    (by linarith [OMA.t_lo]) (by linear_combination ((1 + OMA.t^2)/2) * OMA.t_sq)

lemma OMA.vY8 : velocity (OMA.X ∘ OMA.sg) 8 = !₂[(1/2 : ℝ), (-1/2 : ℝ) + (1/2 : ℝ) * OMA.t, (1/2 : ℝ) * OMA.t] :=
  OMA.edgeVelocity (OMA.X ∘ OMA.sg) 8 1 OMA.t 0 0 1 (-OMA.t) (1/2 : ℝ)
    (by norm_num) (by linear_combination (1/2 : ℝ) * OMA.t_sq)

lemma OMA.vY9 : velocity (OMA.X ∘ OMA.sg) 9 = !₂[(0 : ℝ), (-1 : ℝ), (0 : ℝ)] :=
  OMA.edgeVelocity (OMA.X ∘ OMA.sg) 9 1 (-OMA.t) 0 1 OMA.t 0 ((OMA.t - 1)/2)
    (by linarith [OMA.t_lo]) (by linear_combination (1 - OMA.t + OMA.t^2) * OMA.t_sq)

theorem OMA.ten : ∀ m : Fin 10, m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 := by decide

theorem OMA.nXall : ∀ m : Fin 10, ‖OMA.X m‖ = Real.sqrt (1 + OMA.t ^ 2) := by
  intro m
  rcases OMA.ten m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [OMA.hX0, OMA.hX1, OMA.hX2, OMA.hX3, OMA.hX4, OMA.hX5, OMA.hX6, OMA.hX7, OMA.hX8, OMA.hX9, OMA.norm2] <;> congr 1 <;> ring

theorem OMA.injX : Function.Injective OMA.X := by
  let digit (x : ℝ) : ℕ := if 0 < x then 1 else if x < 0 then 2 else 0
  let tag (p : EuclideanSpace ℝ (Fin 3)) := digit (p 0) + 3 * digit (p 1) + 9 * digit (p 2)
  let codes : Fin 10 → ℕ := ![7,10,21,5,8,15,19,4,20,11]
  have distinct : Function.Injective codes := by unfold Function.Injective; decide
  have key (m) : tag (OMA.X m) = codes m := by
    have ht : 0 < OMA.t := by linarith [OMA.t_lo]
    have hu : ¬ OMA.t < 0 := not_lt.mpr ht.le
    have third (a b c : ℝ) : ![a,b,c] 2 = c := rfl
    fin_cases m <;> norm_num [tag,digit,codes,OMA.X,third,ht,hu]
  intro i j h
  apply distinct
  rw [← key, ← key, h]

set_option maxHeartbeats 3400000 in
theorem OMA.turns (i : Fin 10) :
    velocity OMA.X i ≠ velocity OMA.X (prev i) ∧
    velocity (OMA.X ∘ OMA.sg) i ≠ velocity (OMA.X ∘ OMA.sg) (prev i) ∧
    normal (OMA.X ∘ OMA.sg) i = normal OMA.X (OMA.sg i) ∧
    reflectionAngle (OMA.X ∘ OMA.sg) i = reflectionAngle OMA.X (OMA.sg i) := by
  unfold normal reflectionAngle
  rcases OMA.ten i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [
    show prev (0 : Fin 10) = 9 by decide,
    show prev (1 : Fin 10) = 0 by decide,
    show prev (2 : Fin 10) = 1 by decide,
    show prev (3 : Fin 10) = 2 by decide,
    show prev (4 : Fin 10) = 3 by decide,
    show prev (5 : Fin 10) = 4 by decide,
    show prev (6 : Fin 10) = 5 by decide,
    show prev (7 : Fin 10) = 6 by decide,
    show prev (8 : Fin 10) = 7 by decide,
    show prev (9 : Fin 10) = 8 by decide,
    show OMA.sg 0 = 0 by decide,
    show OMA.sg 1 = 5 by decide,
    show OMA.sg 2 = 8 by decide,
    show OMA.sg 3 = 3 by decide,
    show OMA.sg 4 = 6 by decide,
    show OMA.sg 5 = 1 by decide,
    show OMA.sg 6 = 4 by decide,
    show OMA.sg 7 = 9 by decide,
    show OMA.sg 8 = 2 by decide,
    show OMA.sg 9 = 7 by decide,
    OMA.vX0, OMA.vX1, OMA.vX2, OMA.vX3, OMA.vX4, OMA.vX5, OMA.vX6, OMA.vX7, OMA.vX8, OMA.vX9,
    OMA.vY0, OMA.vY1, OMA.vY2, OMA.vY3, OMA.vY4, OMA.vY5, OMA.vY6, OMA.vY7, OMA.vY8, OMA.vY9]
  all_goals
    refine ⟨?_,?_,?_,?_⟩
    · intro h; obtain ⟨ha,hb,hc⟩ := OMA.inj2 h; linarith [OMA.t_lo,OMA.t_hi]
    · intro h; obtain ⟨ha,hb,hc⟩ := OMA.inj2 h; linarith [OMA.t_lo,OMA.t_hi]
    · apply congrArg (λ v : EuclideanSpace ℝ (Fin 3) => ‖v‖⁻¹ • v)
      rw [OMA.sub2,OMA.sub2]
      refine OMA.eq2 ?_ ?_ ?_ <;> ring
    · rw [OMA.inn,OMA.inn]; congr 1; nlinarith [OMA.t_sq]

theorem OMA.ntriv : ¬ IsTrivialPerm OMA.sg := by
  unfold IsTrivialPerm; decide

theorem OMA.solution : type_of% @OMA.S_mo_435493.main := by
  refine ⟨10, OMA.X, OMA.sg, ⟨OMA.injX, λ i ↦ (OMA.turns i).1, OMA.seg OMA.X OMA.injX _ OMA.nXall⟩,
    ⟨OMA.injX.comp OMA.sg.injective, λ i ↦ (OMA.turns i).2.1,
      OMA.seg (OMA.X ∘ OMA.sg) (OMA.injX.comp OMA.sg.injective) _ (λ m ↦ OMA.nXall (OMA.sg m))⟩,
    OMA.ntriv, λ i ↦ (OMA.turns i).2.2.1, λ i ↦ (OMA.turns i).2.2.2⟩
