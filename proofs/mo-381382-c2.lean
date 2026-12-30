import OMAStatements.S_mo_381382_c2

/-!
Counterexample: the unit circle `x² + y² = 1` in the plane `z = 0` and the unit circle
`(x-3)² + z² = 1` in the plane `y = 0`. A tangent line of the first circle at a point with
`1/4 < x < 1/2` meets the second plane inside the second circle, so no plane through it is tangent
to the second circle.
-/

namespace OMA.P_mo_381382_c2

open OMA.S_mo_381382_c2
open scoped RealInnerProductSpace

/-- The coordinate plane `x_i = 0`. -/
noncomputable def pl (i : Fin 3) : AffineSubspace ℝ E3 :=
  AffineSubspace.mk' 0 (LinearMap.ker (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).toLinearMap)

lemma mem_pl (i : Fin 3) (p : E3) : p ∈ pl i ↔ p i = 0 := by
  simp [pl, AffineSubspace.mem_mk']

lemma mem_dir (i : Fin 3) (p : E3) : p ∈ (pl i).direction ↔ p i = 0 := by
  simp [pl]

lemma finrank_pl (i : Fin 3) : Module.finrank ℝ (pl i).direction = 2 := by
  have h := LinearMap.finrank_range_add_finrank_ker
    (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).toLinearMap
  have hs : LinearMap.range
      (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).toLinearMap = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro x
    exact ⟨EuclideanSpace.single i x, by simp⟩
  rw [hs] at h
  have h1 : Module.finrank ℝ (⊤ : Submodule ℝ ℝ) = 1 := by simp
  have h3 : Module.finrank ℝ E3 = 3 := by simp
  have h4 := h1 ▸ h3 ▸ h
  rw [pl, AffineSubspace.direction_mk']
  refine Nat.add_left_cancel (n := 1) ?_
  exact h4

lemma not_par : ¬ (pl 2).Parallel (pl 1) := by
  intro h
  have h1 := h.direction_eq
  have h2 : (EuclideanSpace.single 1 1 : E3) ∈ (pl 2).direction := by
    rw [mem_dir]; simp
  rw [h1, mem_dir] at h2
  simp at h2

lemma half_sq : (√2 / 2) ^ 2 = (1 / 2 : ℝ) := by
  rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num

lemma half_lt : √2 / 2 < (1 : ℝ) := by
  have := half_sq
  nlinarith [Real.sqrt_nonneg 2]

/-- The two circles. -/
def K₁ : Set E3 := {p | p 2 = 0 ∧ p 0 ^ 2 + p 1 ^ 2 = 1}
def K₂ : Set E3 := {p | p 1 = 0 ∧ (p 0 - 3) ^ 2 + p 2 ^ 2 = 1}

lemma conic₁ : IsConicSection K₁ (pl 2) := by
  refine ⟨finrank_pl 2, !₂[0, 0, 1], !₂[0, 0, 1], √2 / 2, ?_, ?_, by positivity, half_lt, ?_⟩
  · rw [mem_pl]; simp
  · simp [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  · ext p
    simp only [K₁, Set.mem_ofPred_eq, mem_pl, half_sq, EuclideanSpace.norm_sq_eq,
      PiLp.inner_apply, Fin.sum_univ_three]
    refine and_congr_right fun h => ?_
    simp [h]
    constructor <;> intro h <;> linarith

lemma conic₂ : IsConicSection K₂ (pl 1) := by
  refine ⟨finrank_pl 1, !₂[3, 1, 0], !₂[0, 1, 0], √2 / 2, ?_, ?_, by positivity, half_lt, ?_⟩
  · rw [mem_pl]; simp
  · simp [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  · ext p
    simp only [K₂, Set.mem_ofPred_eq, mem_pl, half_sq, EuclideanSpace.norm_sq_eq,
      PiLp.inner_apply, Fin.sum_univ_three]
    refine and_congr_right fun h => ?_
    simp [h]
    constructor <;> intro h <;> linarith

lemma coord {P : ℝ → E3} {t : ℝ} (h : DifferentiableAt ℝ P t) (i : Fin 3) :
    HasDerivAt (fun x => P x i) (deriv P t i) t :=
  (hasDerivAt_pi.1 ((PiLp.hasFDerivAt_ofLp (𝕜 := ℝ) 2 (P t)).comp_hasDerivAt t h.hasDerivAt)) i

lemma const_deriv {f : ℝ → ℝ} {f' c t : ℝ} {U : Set ℝ} (hU : IsOpen U) (ht : t ∈ U)
    (h : HasDerivAt f f' t) (hc : ∀ x ∈ U, f x = c) : f' = 0 := by
  have h2 : HasDerivAt f 0 t :=
    (hasDerivAt_const t c).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hU.mem_nhds ht) hc)
  exact h.unique h2

lemma bad_infinite : {p : E3 | p ∈ K₁ ∧ 1 / 4 < p 0 ∧ p 0 < 1 / 2}.Infinite := by
  have hI : (Set.Ioo (1 / 4 : ℝ) (1 / 2)).Infinite := Set.Ioo_infinite (by norm_num)
  refine Set.infinite_of_injOn_mapsTo (f := fun x : ℝ => (!₂[x, √(1 - x ^ 2), 0] : E3)) ?_ ?_ hI
  · intro x _ y _ h
    have := congrArg (fun p : E3 => p 0) h
    simpa using this
  · intro x hx
    have h1 : (0 : ℝ) ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    refine ⟨⟨by simp, ?_⟩, by simpa using hx.1, by simpa using hx.2⟩
    simp [Real.sq_sqrt h1]

lemma alg {a b u v c e m n α β γ : ℝ} (h1 : a ^ 2 + b ^ 2 = 1) (h2 : a * u + b * v = 0)
    (huv : u ≠ 0 ∨ v ≠ 0) (h3 : (c - 3) ^ 2 + e ^ 2 = 1) (h4 : (c - 3) * m + e * n = 0)
    (hmn : m ≠ 0 ∨ n ≠ 0) (ha : 1 / 4 < a) (ha' : a < 1 / 2)
    (hne : α ≠ 0 ∨ β ≠ 0 ∨ γ ≠ 0)
    (e0 : α * u + β * m + γ * (c - a) = 0) (e1 : α * v + γ * (-b) = 0)
    (e2 : β * n + γ * e = 0) : False := by
  have hD : u * b * n - v * m * e + v * n * (c - a) = 0 := by
    rcases hne with h | h | h
    · apply (mul_eq_zero.1 (?_ : α * _ = 0)).resolve_left h
      grind
    · apply (mul_eq_zero.1 (?_ : β * _ = 0)).resolve_left h
      grind
    · apply (mul_eq_zero.1 (?_ : γ * _ = 0)).resolve_left h
      grind
  obtain ⟨k, hku, hkv⟩ : ∃ k, u = k * (-b) ∧ v = k * a :=
    ⟨a * v - b * u, by grind, by grind⟩
  obtain ⟨l, hlm, hln⟩ : ∃ l, m = l * (-e) ∧ n = l * (c - 3) :=
    ⟨(c - 3) * n - e * m, by grind, by grind⟩
  have hk : k ≠ 0 := by rintro rfl; simp_all
  have hl : l ≠ 0 := by rintro rfl; simp_all
  have hE : k * l * (a * (1 + 3 * (c - 3)) - (c - 3)) = 0 := by
    subst hku hkv hlm hln
    linear_combination hD + k * l * (c - 3) * h1 - k * l * a * h3
  have hF := (mul_eq_zero.1 hE).resolve_left (mul_ne_zero hk hl)
  have g1 : c - 3 ≤ 1 := by nlinarith
  have g2 : -1 ≤ c - 3 := by nlinarith
  rcases le_total (3 * a) 1 with h | h
  · nlinarith [mul_nonneg (sub_nonneg.2 g1) (sub_nonneg.2 h)]
  · nlinarith [mul_nonneg (sub_nonneg.2 g2) (sub_nonneg.2 h)]

end OMA.P_mo_381382_c2

open OMA.S_mo_381382_c2 OMA.P_mo_381382_c2 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_381382_c2.main) := by
  intro H
  obtain ⟨U, P, Q, hU, ⟨hP, hPi, hPf⟩, ⟨hQ, hQi, -⟩, hD⟩ :=
    H (pl 2) (pl 1) K₁ K₂ conic₁ conic₂ not_par
  -- a parameter value at a bad point of the first circle
  obtain ⟨p, ⟨hpK, hp1, hp2⟩, hpn⟩ := (bad_infinite.sdiff hPf).nonempty
  have hpI : p ∈ P '' U := by
    by_contra h
    exact hpn ⟨hpK, h⟩
  obtain ⟨t, ht, rfl⟩ := hpI
  have hPt := hP t ht
  have hQt := hQ t ht
  have hPK : ∀ x ∈ U, P x ∈ K₁ := fun x hx => hPi ⟨x, hx, rfl⟩
  have hQK : ∀ x ∈ U, Q x ∈ K₂ := fun x hx => hQi ⟨x, hx, rfl⟩
  have p2 : deriv P t 2 = 0 := const_deriv hU ht (coord hPt.1 2) fun x hx => (hPK x hx).1
  have q1 : deriv Q t 1 = 0 := const_deriv hU ht (coord hQt.1 1) fun x hx => (hQK x hx).1
  have p01 := const_deriv hU ht (((coord hPt.1 0).pow 2).add ((coord hPt.1 1).pow 2))
    fun x hx => (hPK x hx).2
  have q02 := const_deriv hU ht ((((coord hQt.1 0).sub_const 3).pow 2).add ((coord hQt.1 2).pow 2))
    fun x hx => (hQK x hx).2
  have pne : deriv P t 0 ≠ 0 ∨ deriv P t 1 ≠ 0 := by
    by_contra h
    push Not at h
    apply hPt.2
    ext i
    fin_cases i
    · simpa using h.1
    · simpa using h.2
    · simpa using p2
  have qne : deriv Q t 0 ≠ 0 ∨ deriv Q t 2 ≠ 0 := by
    by_contra h
    push Not at h
    apply hQt.2
    ext i
    fin_cases i
    · simpa using h.1
    · simpa using q1
    · simpa using h.2
  obtain ⟨T, hT, hTs⟩ := hD t ht
  have m1 : deriv P t ∈ T := by
    have := (hTs 0).2
    simpa [ruled] using this
  have m2 : deriv Q t ∈ T := by
    have := (hTs 1).2
    simpa [ruled] using this
  have m3 : Q t - P t ∈ T := by
    have h := (hTs 0).1
    have h2 : HasDerivAt (fun s' : ℝ => ruled P Q s' t) (Q t - P t) 0 := by
      have h3 := (((hasDerivAt_id (0 : ℝ)).const_sub 1).smul_const (P t)).add
        ((hasDerivAt_id (0 : ℝ)).smul_const (Q t))
      refine HasDerivAt.congr_deriv (f' := (-1 : ℝ) • P t + (1 : ℝ) • Q t) h3 ?_
      rw [neg_one_smul, one_smul]
      abel
    rwa [h2.deriv] at h
  have hdep : ¬ LinearIndependent ℝ (![⟨_, m1⟩, ⟨_, m2⟩, ⟨_, m3⟩] : Fin 3 → T) := by
    intro h
    have := h.fintype_card_le_finrank
    simp [hT] at this
  rw [Fintype.not_linearIndependent_iff] at hdep
  obtain ⟨g, hg, i, hi⟩ := hdep
  have hg' := congrArg (Subtype.val) hg
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Submodule.coe_add, Submodule.coe_smul, Submodule.coe_zero] at hg'
  have c0 := congrArg (fun p : E3 => p 0) hg'
  have c1 := congrArg (fun p : E3 => p 1) hg'
  have c2 := congrArg (fun p : E3 => p 2) hg'
  have kP := hPK t ht
  have kQ := hQK t ht
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, PiLp.zero_apply, smul_eq_mul,
    p2, q1, kP.1, kQ.1] at c0 c1 c2
  refine alg (α := g 0) (β := g 1) (γ := g 2) kP.2 (by simp at p01; linarith) pne kQ.2
    (by simp at q02; linarith) qne hp1 hp2 ?_ c0 (by linarith) (by linarith)
  fin_cases i
  · exact Or.inl hi
  · exact Or.inr (Or.inl hi)
  · exact Or.inr (Or.inr hi)
