import OMAStatements.S_mo_4672_c2

namespace OMA.P_mo_4672_c2
open OMA.S_mo_4672_c2 MvPolynomial MeasureTheory

noncomputable def P {n : ℕ} (m : ℕ) (i : Fin n) : MvPolynomial (Fin n) ℝ :=
  ∏ k ∈ Finset.range m, ((C (4 * m : ℝ) * X i - C (2 * k : ℝ)) *
    (C (4 * m - 2 * k : ℝ) - C (4 * m : ℝ) * X i))

noncomputable def g (m : ℕ) (t : ℝ) : ℝ :=
  ∏ k ∈ Finset.range m, ((4 * m * t - 2 * k) * (4 * m - 2 * k - 4 * m * t))

noncomputable def p {n : ℕ} (m : ℕ) (a b : Fin n) : MvPolynomial (Fin n) ℝ :=
  (P m a ^ 2 + P m b ^ 2) * (X a - C (1 / 2 : ℝ))

lemma eval_P {n : ℕ} (m : ℕ) (i : Fin n) (x : Fin n → ℝ) : eval x (P m i) = g m (x i) := by
  simp [P, g, map_prod]

lemma eval_p {n : ℕ} (m : ℕ) (a b : Fin n) (x : Fin n → ℝ) :
    eval x (p m a b) = (g m (x a) ^ 2 + g m (x b) ^ 2) * (x a - 1 / 2) := by
  simp [p, eval_P]

lemma deg_P {n : ℕ} (m : ℕ) (i : Fin n) : (P m i).totalDegree ≤ 2 * m := by
  have hX : (C (4 * m : ℝ) * X i : MvPolynomial (Fin n) ℝ).totalDegree ≤ 1 := by
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, totalDegree_X]
  refine (totalDegree_finsetProd _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ 2 ?_).trans (by simp [mul_comm])
  intro k _
  refine (totalDegree_mul _ _).trans ?_
  have h1 := totalDegree_sub (C (4 * m : ℝ) * X i) (C (2 * k : ℝ) : MvPolynomial (Fin n) ℝ)
  have h2 := totalDegree_sub (C (4 * m - 2 * k : ℝ) : MvPolynomial (Fin n) ℝ) (C (4 * m : ℝ) * X i)
  rw [totalDegree_C] at h1 h2
  omega

lemma deg_p {n : ℕ} (m : ℕ) (a b : Fin n) : (p m a b).totalDegree ≤ 4 * m + 1 := by
  refine (totalDegree_mul _ _).trans ?_
  have h1 := totalDegree_add (P m a ^ 2) (P m b ^ 2)
  have h2 := totalDegree_pow (P m a) 2
  have h3 := totalDegree_pow (P m b) 2
  have h4 := totalDegree_sub (X a : MvPolynomial (Fin n) ℝ) (C (1 / 2 : ℝ))
  rw [totalDegree_C, totalDegree_X] at h4
  have := deg_P m a
  have := deg_P m b
  omega

lemma g_symm (m : ℕ) (t : ℝ) : g m (1 - t) = g m t := by
  unfold g
  refine Finset.prod_congr rfl fun k _ => ?_
  ring

lemma g_root {m k : ℕ} (hk : k < m) : g m (2 * k / (4 * m)) = 0 := by
  have : (m : ℝ) ≠ 0 := by
    have : 0 < m := by omega
    positivity
  refine Finset.prod_eq_zero (Finset.mem_range.2 hk) ?_
  field_simp
  ring

lemma g_sep {m : ℕ} (hm : 0 < m) (j : ℕ) : 1 ≤ g m ((2 * j + 1) / (4 * m)) ^ 2 := by
  have h0 : (m : ℝ) ≠ 0 := by positivity
  have : g m ((2 * j + 1) / (4 * m)) =
      ((∏ k ∈ Finset.range m, ((2 * j + 1 - 2 * k) * (4 * m - 2 * k - (2 * j + 1))) : ℤ) : ℝ) := by
    unfold g
    push_cast
    refine Finset.prod_congr rfl fun k _ => ?_
    field_simp
  rw [this]
  have h : (∏ k ∈ Finset.range m, ((2 * j + 1 - 2 * k) * (4 * m - 2 * k - (2 * j + 1))) : ℤ) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.2 fun k _ => mul_ne_zero ?_ ?_ <;> omega
  have h' := sq_pos_of_ne_zero h
  exact_mod_cast h'

lemma mean_zero {n : ℕ} (m : ℕ) (a b : Fin n) :
    ∫ x in unitCube n, eval x (p m a b) = 0 := by
  have hmeas : MeasurableSet (unitCube n) := by
    have : unitCube n = Set.Icc 0 1 := by
      ext x; simp [unitCube, Pi.le_def, forall_and]
    rw [this]; exact measurableSet_Icc
  rw [← integral_indicator hmeas]
  have h := integral_sub_left_eq_self
    ((unitCube n).indicator fun x => eval x (p m a b)) volume (1 : Fin n → ℝ)
  have h2 : ∀ x, (unitCube n).indicator (fun x => eval x (p m a b)) (1 - x)
      = - (unitCube n).indicator (fun x => eval x (p m a b)) x := by
    intro x
    have hx : (1 - x) ∈ unitCube n ↔ x ∈ unitCube n := by
      refine forall_congr' fun i => ?_
      simp only [Pi.sub_apply, Pi.one_apply]
      constructor <;> rintro ⟨h, h'⟩ <;> constructor <;> linarith
    by_cases hc : x ∈ unitCube n
    · rw [Set.indicator_of_mem hc, Set.indicator_of_mem (hx.2 hc), eval_p, eval_p]
      simp only [Pi.sub_apply, Pi.one_apply, g_symm]
      ring
    · rw [Set.indicator_of_notMem hc, Set.indicator_of_notMem (fun h => hc (hx.1 h)), neg_zero]
  simp only [h2, integral_neg] at h
  linarith

/-- Points of the sublevel set to the left of the last separating line avoid all separating lines. -/
lemma avoid {n m : ℕ} (hm : 0 < m) (a b : Fin n) (x : Fin n → ℝ)
    (hx : x ∈ sublevel (p m a b) (1 / (8 * m))) (hl : x a ≤ (2 * (m - 1 : ℕ) + 1) / (4 * m))
    (j : ℕ) (hj : x a = (2 * j + 1) / (4 * m) ∨ x b = (2 * j + 1) / (4 * m)) : False := by
  have h0 : (0 : ℝ) < m := by positivity
  have h := hx.2
  rw [eval_p, abs_mul] at h
  have h1 : 1 ≤ g m (x a) ^ 2 + g m (x b) ^ 2 := by
    rcases hj with hj | hj
    · have := g_sep hm j
      rw [hj]; nlinarith [sq_nonneg (g m (x b))]
    · have := g_sep hm j
      rw [hj]; nlinarith [sq_nonneg (g m (x a))]
  have h2 : 1 / (4 * m : ℝ) ≤ |x a - 1 / 2| := by
    rw [abs_sub_comm]
    refine le_trans ?_ (le_abs_self _)
    have : ((2 * (m - 1 : ℕ) + 1) / (4 * m) : ℝ) = 1 / 2 - 1 / (4 * m) := by
      rw [Nat.cast_sub hm]; field_simp; push_cast; ring
    linarith
  have h3 : 1 / (8 * m : ℝ) < 1 / (4 * m) := by
    apply one_div_lt_one_div_of_lt <;> linarith
  have h4 := le_abs_self (g m (x a) ^ 2 + g m (x b) ^ 2)
  have h5 : (0:ℝ) < 1 / (4 * m) := by positivity
  nlinarith [abs_nonneg (x a - 1 / 2)]

lemma sep {m i j : ℕ} (hm : 0 < m) (h : i < j) :
    ((2 * i + 1) / (4 * m) : ℝ) ∈ Set.Icc (2 * i / (4 * m) : ℝ) (2 * j / (4 * m)) := by
  have h0 : (0 : ℝ) < m := by positivity
  have : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
  constructor <;> apply div_le_div_of_nonneg_right _ (by positivity) <;> linarith

/-- Two grid points in one preconnected subset of the sublevel set are equal. -/
lemma same {n m : ℕ} (hm : 0 < m) (a b : Fin n)
    (K : Set (sublevel (p m a b) (1 / (8 * m)))) (hK : IsPreconnected K)
    (u v : sublevel (p m a b) (1 / (8 * m))) (hu : u ∈ K) (hv : v ∈ K) (i j i' j' : ℕ)
    (hi : i < m) (hi' : i' < m)
    (ua : u.1 a = 2 * i / (4 * m)) (ub : u.1 b = 2 * j / (4 * m))
    (va : v.1 a = 2 * i' / (4 * m)) (vb : v.1 b = 2 * j' / (4 * m)) :
    ¬ i < i' ∧ ¬ j < j' := by
  have h0 : (0 : ℝ) < m := by positivity
  have ca : ContinuousOn (fun z : sublevel (p m a b) (1 / (8 * m)) => z.1 a) K :=
    ((continuous_apply a).comp continuous_subtype_val).continuousOn
  have cb : ContinuousOn (fun z : sublevel (p m a b) (1 / (8 * m)) => z.1 b) K :=
    ((continuous_apply b).comp continuous_subtype_val).continuousOn
  have mono : ∀ k : ℕ, k < m →
      ((2 * k + 1) / (4 * m) : ℝ) ≤ (2 * (m - 1 : ℕ) + 1) / (4 * m) := by
    intro k hk
    have : (k : ℝ) ≤ (m - 1 : ℕ) := by exact_mod_cast (by omega : k ≤ m - 1)
    apply div_le_div_of_nonneg_right _ (by positivity); linarith
  constructor
  · intro h
    have hs := sep hm h
    rw [← ua, ← va] at hs
    obtain ⟨z, _, hz⟩ := hK.intermediate_value hu hv ca hs
    exact avoid hm a b z.1 z.2 (hz.trans_le (mono i hi)) i (Or.inl hz)
  · intro h
    have hs := sep hm h
    rw [← ub, ← vb] at hs
    obtain ⟨z, hzK, hz⟩ := hK.intermediate_value hu hv cb hs
    by_cases hl : z.1 a ≤ (2 * (m - 1 : ℕ) + 1) / (4 * m)
    · exact avoid hm a b z.1 z.2 hl j (Or.inr hz)
    · have hul : u.1 a ≤ (2 * (m - 1 : ℕ) + 1) / (4 * m) := by
        rw [ua]
        refine le_trans ?_ (mono i hi)
        apply div_le_div_of_nonneg_right _ (by positivity); linarith
      obtain ⟨w, _, hw⟩ := hK.intermediate_value hu hzK ca ⟨hul, (not_le.1 hl).le⟩
      exact avoid hm a b w.1 w.2 hw.le (m - 1) (Or.inl hw)

theorem many {n m : ℕ} (hm : 0 < m) (a b : Fin n) (hab : a ≠ b) :
    ((m * m : ℕ) : ℕ∞) ≤ ENat.card (ConnectedComponents (sublevel (p m a b) (1 / (8 * m)))) := by
  have h0 : (0 : ℝ) < m := by positivity
  let pt : Fin m × Fin m → Fin n → ℝ := fun q k =>
    if k = a then 2 * (q.1 : ℕ) / (4 * m) else if k = b then 2 * (q.2 : ℕ) / (4 * m) else 0
  have pa : ∀ q, pt q a = 2 * (q.1 : ℕ) / (4 * m) := fun q => by simp [pt]
  have pb : ∀ q, pt q b = 2 * (q.2 : ℕ) / (4 * m) := fun q => by simp [pt, hab.symm]
  have rng : ∀ k : Fin m, (0 : ℝ) ≤ 2 * (k : ℕ) / (4 * m) ∧ 2 * (k : ℕ) / (4 * m) ≤ (1 : ℝ) := by
    intro k
    refine ⟨by positivity, ?_⟩
    rw [div_le_one (by positivity)]
    have : ((k : ℕ) : ℝ) ≤ m := by exact_mod_cast k.2.le
    linarith
  have mem : ∀ q, pt q ∈ sublevel (p m a b) (1 / (8 * m)) := by
    intro q
    refine ⟨fun k => ?_, ?_⟩
    · simp only [pt]
      split_ifs
      · exact rng _
      · exact rng _
      · simp
    · rw [eval_p, pa, pb, g_root q.1.2, g_root q.2.2]
      simp
  let F : Fin m × Fin m → ConnectedComponents (sublevel (p m a b) (1 / (8 * m))) :=
    fun q => ConnectedComponents.mk ⟨pt q, mem q⟩
  have hF : Function.Injective F := by
    intro q r h
    have h' : connectedComponent (⟨pt q, mem q⟩ : sublevel (p m a b) (1 / (8 * m)))
        = connectedComponent ⟨pt r, mem r⟩ := ConnectedComponents.coe_eq_coe.1 h
    have hq := mem_connectedComponent (x := (⟨pt q, mem q⟩ : sublevel (p m a b) (1 / (8 * m))))
    have hr := mem_connectedComponent (x := (⟨pt r, mem r⟩ : sublevel (p m a b) (1 / (8 * m))))
    rw [← h'] at hr
    have h1 := same hm a b _ isPreconnected_connectedComponent _ _ hq hr q.1 q.2 r.1 r.2
      q.1.2 r.1.2 (pa q) (pb q) (pa r) (pb r)
    have h2 := same hm a b _ isPreconnected_connectedComponent _ _ hr hq r.1 r.2 q.1 q.2
      r.1.2 q.1.2 (pa r) (pb r) (pa q) (pb q)
    ext <;> omega
  have := ENat.card_le_card_of_injective hF
  simpa [ENat.card_eq_coe_fintype_card] using this

end OMA.P_mo_4672_c2

open OMA.P_mo_4672_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_4672_c2.main := by
  rintro n hn ⟨C, hC⟩
  have hm : 0 < 5 * C + 1 := by omega
  have h := hC (5 * (5 * C + 1)) (p (5 * C + 1) (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩)
    (1 / (8 * (5 * C + 1 : ℕ))) (by omega) ((deg_p _ _ _).trans (by omega)) (mean_zero _ _ _)
    (by positivity)
  have h2 := (many hm (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩ (by simp)).trans h
  have h3 : (5 * C + 1) * (5 * C + 1) ≤ C * (5 * (5 * C + 1)) := by exact_mod_cast h2
  nlinarith
