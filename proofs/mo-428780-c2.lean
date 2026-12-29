import OMAStatements.S_mo_428780_c2
import Mathlib

namespace OMA.P_mo_428780_c2

open OMA.S_mo_428780_c2
open MvPolynomial hiding pderiv

/-- The basic function. -/
noncomputable def G (t : ℝ) : ℝ := Real.cos (t ^ 2)

lemma G_analytic : AnalyticOnNhd ℝ G Set.univ := by
  intro t _
  unfold G
  fun_prop

lemma G_contDiff : ContDiff ℝ ⊤ G := by unfold G; fun_prop

lemma iterG_analytic (r : ℕ) : AnalyticOnNhd ℝ (iteratedDeriv r G) Set.univ := by
  rw [iteratedDeriv_eq_iterate]
  exact G_analytic.iterated_deriv r

lemma iterG_diff (r : ℕ) : Differentiable ℝ (iteratedDeriv r G) :=
  fun t => (iterG_analytic r t trivial).differentiableAt

/-- The family of functions. -/
noncomputable def F {k : ℕ} (a : ℝ) : (Fin (k + 1) → ℝ) → ℝ := fun x => G (x 0 + a)

lemma F_analytic {k : ℕ} (a : ℝ) (s : Set (Fin (k + 1) → ℝ)) : AnalyticOnNhd ℝ (F a) s := by
  intro x _
  have h : AnalyticAt ℝ (fun x : Fin (k + 1) → ℝ => x 0) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (k + 1) => ℝ) 0).analyticAt x
  exact AnalyticAt.comp' (f := fun x : Fin (k + 1) → ℝ => x 0 + a) (G_analytic _ trivial)
    (h.add analyticAt_const)

lemma pderiv_comp {k : ℕ} (a : ℝ) (H : ℝ → ℝ) (hH : Differentiable ℝ H) (i : Fin (k + 1)) :
    pderiv i (fun x : Fin (k + 1) → ℝ => H (x 0 + a)) =
      fun x => if i = 0 then deriv H (x 0 + a) else 0 := by
  funext x
  unfold pderiv
  have h1 : HasFDerivAt (fun x : Fin (k + 1) → ℝ => x 0 + a)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (k + 1) => ℝ) 0) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (k + 1) => ℝ) 0).hasFDerivAt.add_const a
  have h2 := (hH (x 0 + a)).hasDerivAt.comp_hasFDerivAt x h1
  have h3 : fderiv ℝ (fun x : Fin (k + 1) → ℝ => H (x 0 + a)) x = _ := h2.fderiv
  rw [h3]
  by_cases hi : i = 0
  · subst hi; simp
  · simp [hi, Pi.single_apply, Ne.symm hi]

lemma pderiv_zero {k : ℕ} (i : Fin (k + 1)) :
    pderiv i (fun _ : Fin (k + 1) → ℝ => (0 : ℝ)) = fun _ => 0 := by
  funext x; simp [pderiv]

lemma pderiv_iter_zero {k : ℕ} (i : Fin (k + 1)) (r : ℕ) :
    (pderiv i)^[r] (fun _ : Fin (k + 1) → ℝ => (0 : ℝ)) = fun _ => 0 := by
  induction r with
  | zero => rfl
  | succ r ih => rw [Function.iterate_succ_apply', ih, pderiv_zero]

lemma pderiv_iter_ne {k : ℕ} (a : ℝ) (i : Fin (k + 1)) (hi : i ≠ 0) (r : ℕ) (hr : r ≠ 0) :
    (pderiv i)^[r] (F (k := k) a) = fun _ => 0 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr
  rw [Function.iterate_succ_apply]
  have : pderiv i (F (k := k) a) = fun _ => 0 := by
    have := pderiv_comp (k := k) a G (by simpa using iterG_diff 0) i
    simp only [hi, if_false] at this
    exact this
  rw [this, pderiv_iter_zero]

lemma pderiv_iter_F {k : ℕ} (a : ℝ) (r : ℕ) :
    (pderiv 0)^[r] (F (k := k) a) = fun x => iteratedDeriv r G (x 0 + a) := by
  induction r with
  | zero => simp [F]; rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih, pderiv_comp a _ (iterG_diff r)]
    simp [iteratedDeriv_succ]

lemma foldr_F {k : ℕ} (a : ℝ) (θ : Fin (k + 1) →₀ ℕ) (l : List (Fin (k + 1))) (hl : (0 : Fin (k + 1)) ∉ l) :
    l.foldr (fun i g => (pderiv i)^[θ i] g) (F (k := k) a) =
      if ∀ i ∈ l, θ i = 0 then F a else fun _ => 0 := by
  induction l with
  | nil => simp
  | cons j l ih =>
    simp only [List.mem_cons, not_or] at hl
    rw [List.foldr_cons, ih hl.2]
    by_cases h : ∀ i ∈ l, θ i = 0
    · rw [if_pos h]
      by_cases hj : θ j = 0
      · rw [if_pos (by simpa [hj] using h), hj]; rfl
      · rw [if_neg (by simp [hj]), pderiv_iter_ne a j (Ne.symm hl.1) _ hj]
    · rw [if_neg h, pderiv_iter_zero, if_neg]
      intro h'
      exact h fun i hi => h' i (List.mem_cons_of_mem _ hi)

open Classical in
/-- The values of the derivatives. -/
noncomputable def val {k : ℕ} (θ : Fin (k + 1) →₀ ℕ) (t : ℝ) : ℝ :=
  if ∀ i, i ≠ 0 → θ i = 0 then iteratedDeriv (θ 0) G t else 0

lemma iterPderiv_F {k : ℕ} (a : ℝ) (θ : Fin (k + 1) →₀ ℕ) (x : Fin (k + 1) → ℝ) :
    iterPderiv θ (F a) x = val θ (x 0 + a) := by
  unfold iterPderiv val
  rw [List.finRange_succ, List.foldr_cons, foldr_F a θ _ (by simp [Fin.succ_ne_zero])]
  have e : (∀ i ∈ List.map Fin.succ (List.finRange k), θ i = 0) ↔ ∀ i, i ≠ 0 → θ i = 0 := by
    simp only [List.mem_map, List.mem_finRange, true_and]
    constructor
    · intro h i hi
      obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 hi
      exact h _ ⟨j, rfl⟩
    · rintro h _ ⟨j, rfl⟩
      exact h _ (Fin.succ_ne_zero j)
  by_cases h : ∀ i, i ≠ 0 → θ i = 0
  · rw [if_pos (e.2 h), if_pos h, pderiv_iter_F]
  · rw [if_neg (fun h' => h (e.1 h')), if_neg h, pderiv_iter_zero]

lemma val_analytic {k : ℕ} (θ : Fin (k + 1) →₀ ℕ) : AnalyticOnNhd ℝ (val θ) Set.univ := by
  unfold val
  by_cases h : ∀ i, i ≠ 0 → θ i = 0
  · simp only [if_pos h]; exact iterG_analytic _
  · simp only [if_neg h]; exact analyticOnNhd_const

/-- The common vanishing set. -/
def J (k : ℕ) : Set (DiffPoly (k + 1)) := {P | ∀ t : ℝ, aeval (fun θ => val θ t) P = 0}

lemma vanishing_F {k : ℕ} (a : ℝ) : vanishing (F (k := k) a) = J k := by
  ext P
  simp only [vanishing, J, Set.mem_setOf_eq, iterPderiv_F]
  constructor
  · intro h
    have hA : AnalyticOnNhd ℝ (fun t : ℝ => aeval (fun θ => val θ t) P) Set.univ :=
      fun t _ => AnalyticAt.aeval_mvPolynomial (fun θ => val_analytic θ t trivial) P
    have h0 : (fun t : ℝ => aeval (fun θ => val θ t) P) =ᶠ[nhds (a + 1 / 2)] 0 := by
      filter_upwards [Ioo_mem_nhds (show a < a + 1 / 2 by linarith)
        (show a + 1 / 2 < a + 1 by linarith)] with t ht
      have := h (fun _ => t - a) ⟨fun _ => by simp; linarith [ht.1], fun _ => by
        simp; linarith [ht.2]⟩
      simpa using this
    intro t
    exact hA.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
      (Set.mem_univ _) h0 (Set.mem_univ t)
  · intro h x _
    exact h _

/-! ### A nonzero element of `J` -/

/-- The variable for the `r`-th derivative along the first coordinate. -/
noncomputable abbrev ax {k : ℕ} (r : ℕ) : Fin (k + 1) →₀ ℕ := Finsupp.single 0 r

lemma val_ax {k : ℕ} (r : ℕ) (t : ℝ) : val (k := k) (ax r) t = iteratedDeriv r G t := by
  unfold val
  rw [if_pos (fun i hi => by simp [Finsupp.single_apply, Ne.symm hi])]
  simp

lemma dG1 : iteratedDeriv 1 G = fun t => -Real.sin (t ^ 2) * (2 * t) := by
  funext t
  rw [iteratedDeriv_one]
  have h : HasDerivAt (fun t : ℝ => t ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
  exact h.cos.deriv

lemma dG2 : iteratedDeriv 2 G =
    fun t => -(Real.cos (t ^ 2) * (2 * t)) * (2 * t) + -Real.sin (t ^ 2) * 2 := by
  funext t
  rw [iteratedDeriv_succ, dG1]
  have h : HasDerivAt (fun t : ℝ => t ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
  have h2 : HasDerivAt (fun t : ℝ => 2 * t) 2 t := by simpa using (hasDerivAt_id t).const_mul 2
  exact (h.sin.neg.mul h2).deriv

/-- An explicit equation in three variables. -/
noncomputable def p3 : MvPolynomial (Fin 3) ℝ :=
  (X 2 * (1 - X 0 ^ 2) + X 0 * X 1 ^ 2) ^ 2 - 4 * (1 - X 0 ^ 2) ^ 3

lemma exists_mem_J (k : ℕ) : ∃ P ∈ J k, P ≠ 0 ∧ ∀ v ∈ P.vars, v ≤ ax 2 := by
  classical
  refine ⟨rename (fun i : Fin 3 => ax (i : ℕ)) p3, ?_, ?_, ?_⟩
  · intro t
    rw [aeval_rename]
    simp only [p3, map_sub, map_mul, map_pow, map_add, aeval_X, map_one, Function.comp, val_ax,
      map_ofNat]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, iteratedDeriv_zero, dG1, dG2, G]
    have h := Real.sin_sq_add_cos_sq (t ^ 2)
    have e : Real.cos (t ^ 2) ^ 2 = 1 - Real.sin (t ^ 2) ^ 2 := by linarith
    set s := Real.sin (t ^ 2)
    set c := Real.cos (t ^ 2)
    have e1 : (-(c * (2 * t)) * (2 * t) + -s * 2) * (1 - c ^ 2) + c * (-s * (2 * t)) ^ 2
        = -2 * s ^ 3 := by rw [e]; ring
    rw [e1, e]; ring
  · intro h
    have := congrArg (aeval (fun _ => (0 : ℝ))) h
    rw [aeval_rename] at this
    simp [p3] at this
  · intro v hv
    have := vars_rename (fun i : Fin 3 => ax (k := k) (i : ℕ)) p3 hv
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 this
    exact Finsupp.single_mono (by omega)

/-! ### No equation of order zero -/

lemma G_range : (Set.range G).Infinite := by
  refine (Set.Icc_infinite (show (-1 : ℝ) < 1 by norm_num)).mono ?_
  intro y hy
  refine ⟨Real.sqrt (Real.arccos y), ?_⟩
  unfold G
  rw [Real.sq_sqrt (Real.arccos_nonneg y), Real.cos_arccos hy.1 hy.2]

lemma order_pos {k : ℕ} (P : DiffPoly (k + 1)) (hP : P ∈ J k) (hv : ∀ v ∈ P.vars, v ≤ ax 0) :
    P = 0 := by
  have h1 : P ∈ supported ℝ ({ax 0} : Set (Fin (k + 1) →₀ ℕ)) := by
    rw [mem_supported]
    intro v hv'
    have := hv v hv'
    simpa using this
  rw [supported_eq_adjoin_X, Set.image_singleton, Algebra.adjoin_singleton_eq_range_aeval] at h1
  obtain ⟨p, rfl⟩ := h1
  have h2 : p = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine G_range.mono ?_
    rintro _ ⟨t, rfl⟩
    have := hP t
    change aeval (fun θ => val θ t) (Polynomial.aeval (X (ax 0)) p) = 0 at this
    rw [← Polynomial.aeval_algHom_apply, aeval_X, val_ax] at this
    simpa [Polynomial.IsRoot, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using this
  simp [h2]

/-! ### The characteristic set -/

lemma exists_min (k : ℕ) : ∃ (r : ℕ) (A : DiffPoly (k + 1)), 1 ≤ r ∧ A ∈ J k ∧ A ≠ 0 ∧
    (∀ v ∈ A.vars, v ≤ ax r) ∧ ax r ∈ A.vars ∧
    ∀ Q ∈ J k, (∀ v ∈ Q.vars, v ≤ ax r) → Q.degreeOf (ax r) < A.degreeOf (ax r) → Q = 0 := by
  classical
  have hex : ∃ r : ℕ, ∃ P ∈ J k, P ≠ 0 ∧ ∀ v ∈ P.vars, v ≤ ax r := ⟨2, exists_mem_J k⟩
  obtain ⟨P1, hP1⟩ := Nat.find_spec hex
  have hmin := fun s hs => Nat.find_min hex (m := s) hs
  set r := Nat.find hex
  have hex2 : ∃ d : ℕ, ∃ P ∈ J k, (P ≠ 0 ∧ ∀ v ∈ P.vars, v ≤ ax r) ∧ P.degreeOf (ax r) = d :=
    ⟨_, P1, hP1.1, hP1.2, rfl⟩
  obtain ⟨A, hA, ⟨hA0, hAv⟩, hAd⟩ := Nat.find_spec hex2
  have hmin2 := fun s hs => Nat.find_min hex2 (m := s) hs
  have hr : 1 ≤ r := by
    rcases Nat.eq_zero_or_pos r with h | h
    · exact absurd (order_pos A hA (by rw [h] at hAv; exact hAv)) hA0
    · exact h
  refine ⟨r, A, hr, hA, hA0, hAv, ?_, ?_⟩
  · by_contra hn
    refine hmin (r - 1) (by omega) ⟨A, hA, hA0, fun v hv => ?_⟩
    have h1 := hAv v hv
    have h2 : v ≠ ax r := fun h => hn (h ▸ hv)
    intro i
    have h3 := h1 i
    by_cases hi : i = 0
    · subst hi
      simp only [Finsupp.single_eq_same] at h3 ⊢
      rcases Nat.lt_or_ge (v 0) r with h4 | h4
      · omega
      · exfalso
        apply h2
        ext j
        by_cases hj : j = 0
        · subst hj; simp; omega
        · have := h1 j
          simp [Finsupp.single_apply, Ne.symm hj] at this ⊢
          exact this
    · simp [Finsupp.single_apply, Ne.symm hi] at h3 ⊢
      exact h3
  · intro Q hQ hQv hQd
    by_contra hQ0
    exact hmin2 _ (hAd ▸ hQd) ⟨Q, hQ, ⟨hQ0, hQv⟩, rfl⟩

/-- The variable for the first derivative along coordinate `j`. -/
noncomputable abbrev ej {k : ℕ} (j : Fin k) : Fin (k + 1) →₀ ℕ := Finsupp.single j.succ 1

lemma isLeader_X {k : ℕ} (m : MonomialOrder (Fin (k + 1))) (w u : Fin (k + 1) →₀ ℕ)
    (h : IsLeader m (X w) u) : u = w := by
  have := h.1
  simpa [vars_X] using this

lemma degreeOf_zero_of_not_mem {k : ℕ} (P : DiffPoly (k + 1)) (u : Fin (k + 1) →₀ ℕ)
    (h : u ∉ P.vars) : P.degreeOf u = 0 := by
  classical
  rw [degreeOf_def, Multiset.count_eq_zero]
  rwa [vars_def, Multiset.mem_toFinset] at h

lemma degreeOf_pos_of_mem {k : ℕ} (P : DiffPoly (k + 1)) (u : Fin (k + 1) →₀ ℕ)
    (h : u ∈ P.vars) : 0 < P.degreeOf u := by
  classical
  rw [degreeOf_def, Multiset.count_pos]
  rwa [vars_def, Multiset.mem_toFinset] at h

lemma exists_charSet (k : ℕ) (m : MonomialOrder (Fin (k + 1))) :
    ∃ C : Finset (DiffPoly (k + 1)), ∀ a : ℝ, IsCharacteristicSet m (F a) C := by
  classical
  obtain ⟨r, A, hr, hA, hA0, hAv, hAr, hmin⟩ := exists_min k
  have hlead : ∀ u, IsLeader m A u → u = ax r := by
    intro u hu
    apply m.toSyn.injective
    exact le_antisymm (m.toSyn_monotone (hAv u hu.1)) (hu.2 _ hAr)
  have hleadA : IsLeader m A (ax r) := ⟨hAr, fun v hv => m.toSyn_monotone (hAv v hv)⟩
  have hleadX : ∀ j : Fin k, IsLeader m (X (ej j)) (ej j) := fun j => by
    simp [IsLeader, vars_X]
  refine ⟨insert A (Finset.univ.image fun j : Fin k => (X (ej j) : DiffPoly (k + 1))), ?_⟩
  intro a
  unfold IsCharacteristicSet
  rw [vanishing_F]
  have hsucc : ∀ v ∈ A.vars, ∀ j : Fin k, v j.succ = 0 := by
    intro v hv j
    have := hAv v hv j.succ
    simpa [Finsupp.single_apply, (Fin.succ_ne_zero j).symm] using this
  refine ⟨?_, ?_, ?_⟩
  · intro B hB
    rcases Finset.mem_insert.1 hB with rfl | hB
    · exact ⟨hA, ⟨_, hAr⟩⟩
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hB
      refine ⟨fun t => ?_, ⟨ej j, (hleadX j).1⟩⟩
      rw [aeval_X]
      unfold val
      rw [if_neg]
      intro h
      have := h j.succ (Fin.succ_ne_zero j)
      simp at this
  · intro B hB B' hB' hne
    rcases Finset.mem_insert.1 hB with rfl | hB1 <;>
      rcases Finset.mem_insert.1 hB' with rfl | hB1'
    · exact absurd rfl hne
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hB1'
      intro u hu
      rw [isLeader_X m _ _ hu]
      refine ⟨fun v hv h => ?_, ?_⟩
      · have h1 := h.le j.succ
        rw [hsucc v hv j] at h1
        simp at h1
      · rw [degreeOf_zero_of_not_mem]
        · exact degreeOf_pos_of_mem _ _ (hleadX j).1
        · intro h
          have := hsucc _ h j
          simp at this
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hB1
      intro u hu
      rw [hlead u hu]
      have h0 : ∀ v ∈ (X (ej j) : DiffPoly (k + 1)).vars, v 0 = 0 := by
        intro v hv
        have : v = ej j := by simpa [vars_X] using hv
        rw [this]
        simp [Finsupp.single_apply, Fin.succ_ne_zero]
      refine ⟨fun v hv h => ?_, ?_⟩
      · have h1 := h.le 0
        rw [h0 v hv] at h1
        simp at h1
        omega
      · rw [degreeOf_zero_of_not_mem]
        · exact degreeOf_pos_of_mem _ _ hAr
        · intro h
          have := h0 _ h
          simp at this
          omega
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hB1
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hB1'
      have hij : i ≠ j := fun h => hne (by rw [h])
      intro u hu
      rw [isLeader_X m _ _ hu]
      have h0 : ∀ v ∈ (X (ej i) : DiffPoly (k + 1)).vars, v j.succ = 0 := by
        intro v hv
        have : v = ej i := by simpa [vars_X] using hv
        rw [this]
        simp [Finsupp.single_apply, hij]
      refine ⟨fun v hv h => ?_, ?_⟩
      · have h1 := h.le j.succ
        rw [h0 v hv] at h1
        simp at h1
      · rw [degreeOf_zero_of_not_mem]
        · exact degreeOf_pos_of_mem _ _ (hleadX j).1
        · intro h
          have := h0 _ h
          simp at this
  · intro Q hQ hred
    have hredA := hred A (Finset.mem_insert_self _ _) _ hleadA
    have hz : ∀ v ∈ Q.vars, ∀ i, i ≠ 0 → v i = 0 := by
      intro v hv i hi
      obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 hi
      have h1 := hred (X (ej j)) (Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem _ (Finset.mem_univ j))) _ (hleadX j)
      by_contra hne
      have hle : ej j ≤ v := by
        rw [Finsupp.single_le_iff]; omega
      rcases hle.lt_or_eq with h | h
      · exact h1.1 v hv h
      · have h2 := h1.2
        have h3 := degreeOf_pos_of_mem Q (ej j) (h ▸ hv)
        rw [degreeOf_X, if_pos rfl] at h2
        omega
    refine hmin Q hQ (fun v hv => ?_) hredA.2
    have hv' : v = ax (v 0) := by
      ext i
      by_cases hi : i = 0
      · subst hi; simp
      · simp [Finsupp.single_apply, Ne.symm hi, hz v hv i hi]
    rcases Nat.lt_or_ge r (v 0) with h | h
    · exfalso
      refine hredA.1 v hv ?_
      rw [hv']
      refine lt_of_le_of_ne (Finsupp.single_mono h.le) fun h' => ?_
      have := DFunLike.congr_fun h' 0
      simp at this
      omega
    · rw [hv']
      exact Finsupp.single_mono h

/-! ### Counting components -/

lemma count_components {k : ℕ} (S : Set (Fin (k + 1) → ℝ)) (N : ℕ) (p : ℕ → ℝ) (q : ℕ → ℝ)
    (hp : ∀ i < N, (fun _ => p i) ∈ S) (hpq : ∀ i, p i ≤ q i) (hqp : ∀ i, q i ≤ p (i + 1))
    (hq : ∀ i < N, ∀ x ∈ S, x 0 ≠ q i) : (N : ℕ∞) ≤ numComponents S := by
  have hmono : Monotone p := monotone_nat_of_le_succ fun i => (hpq i).trans (hqp i)
  let φ : Fin N → ConnectedComponents S := fun i => ConnectedComponents.mk ⟨_, hp i i.2⟩
  have key : ∀ i j : Fin N, i < j → φ i ≠ φ j := by
    intro i j hij h
    rw [ConnectedComponents.coe_eq_coe'] at h
    have hc : IsPreconnected ((fun x : S => (x : Fin (k + 1) → ℝ) 0) ''
        connectedComponent (⟨_, hp j j.2⟩ : S)) :=
      isPreconnected_connectedComponent.image _
        ((continuous_apply 0).comp continuous_subtype_val).continuousOn
    have h1 := hc.Icc_subset ⟨_, h, rfl⟩ ⟨_, mem_connectedComponent, rfl⟩
    have h2 : q i ∈ Set.Icc (p i) (p j) :=
      ⟨hpq i, (hqp i).trans (hmono (by exact_mod_cast hij))⟩
    obtain ⟨x, _, hx⟩ := h1 h2
    exact hq i i.2 x x.2 hx
  have hinj : Function.Injective φ := by
    intro i j h
    rcases lt_trichotomy i j with h' | h' | h'
    · exact absurd h (key i j h')
    · exact h'
    · exact absurd h.symm (key j i h')
  have := ENat.card_le_card_of_injective hinj
  simpa [numComponents] using this

/-- Many points in a short interval. -/
lemma points (N : ℕ) : ∃ (a : ℝ) (K : ℕ), 0 ≤ a ∧ a ^ 2 = 2 * Real.pi * K ∧
    2 * Real.pi * (K + N + 1) ≤ (a + 1) ^ 2 := by
  refine ⟨Real.sqrt (2 * Real.pi * (2 * (N + 1) ^ 2 : ℕ)), 2 * (N + 1) ^ 2, Real.sqrt_nonneg _,
    Real.sq_sqrt (by positivity), ?_⟩
  have h1 := Real.sq_sqrt (show 0 ≤ 2 * Real.pi * ((2 * (N + 1) ^ 2 : ℕ) : ℝ) by positivity)
  have h2 : Real.pi * (N + 1) ≤ Real.sqrt (2 * Real.pi * (2 * (N + 1) ^ 2 : ℕ)) := by
    apply Real.le_sqrt_of_sq_le
    push_cast
    have := Real.pi_le_four
    have := Real.pi_pos
    have h3 : 0 ≤ Real.pi * ((N : ℝ) + 1) ^ 2 * (4 - Real.pi) := by
      apply mul_nonneg <;> [positivity; linarith]
    nlinarith
  nlinarith

lemma many (k N : ℕ) : ∃ a : ℝ,
    (N : ℕ∞) ≤ numComponents {x : Fin (k + 1) → ℝ | x ∈ Set.Icc 0 1 ∧ F a x = 0} ∧
    (N : ℕ∞) ≤ numComponents {x : Fin (k + 1) → ℝ | x ∈ Set.Icc 0 1 ∧ 0 < F a x} := by
  obtain ⟨a, K, ha, haK, hN⟩ := points N
  have hpi := Real.pi_pos
  refine ⟨a, ?_⟩
  -- the points
  have hsq : ∀ (i : ℕ) (c : ℝ), 0 ≤ c → (Real.sqrt (2 * Real.pi * (K + i) + c)) ^ 2 =
      2 * Real.pi * (K + i) + c := fun i c hc => Real.sq_sqrt (by positivity)
  have hmem : ∀ i < N, ∀ c : ℝ, 0 ≤ c → c ≤ Real.pi →
      (fun _ => Real.sqrt (2 * Real.pi * (K + i) + c) - a : Fin (k + 1) → ℝ) ∈
        Set.Icc (0 : Fin (k + 1) → ℝ) 1 := by
    intro i hi c hc hc'
    have h1 : a ≤ Real.sqrt (2 * Real.pi * (K + i) + c) := by
      apply Real.le_sqrt_of_sq_le
      rw [haK]
      have : 0 ≤ 2 * Real.pi * i := by positivity
      linarith
    have h2 : Real.sqrt (2 * Real.pi * (K + i) + c) ≤ a + 1 := by
      apply Real.sqrt_le_iff.2 ⟨by linarith, ?_⟩
      have : (i : ℝ) ≤ N := by exact_mod_cast hi.le
      have : 2 * Real.pi * i ≤ 2 * Real.pi * N := by gcongr
      linarith
    exact ⟨fun _ => by simp; exact h1, fun _ => by simp; linarith⟩
  have hF : ∀ (i : ℕ) (c : ℝ), 0 ≤ c → ∀ x : Fin (k + 1) → ℝ,
      x 0 = Real.sqrt (2 * Real.pi * (K + i) + c) - a → F a x = Real.cos c := by
    intro i c hc x hx
    unfold F G
    rw [hx, sub_add_cancel, hsq i c hc]
    have : 2 * Real.pi * (K + i) + c = c + ((K + i : ℕ) : ℝ) * (2 * Real.pi) := by push_cast; ring
    rw [this, Real.cos_add_nat_mul_two_pi]
  have hle : ∀ (c : ℝ), c ≤ Real.pi → ∀ i : ℕ, Real.sqrt (2 * Real.pi * (K + i) + c) - a ≤
      Real.sqrt (2 * Real.pi * (K + i) + Real.pi) - a := by
    intro c hc i
    gcongr
  have hle' : ∀ (c : ℝ), 0 ≤ c → ∀ i : ℕ, Real.sqrt (2 * Real.pi * (K + i) + Real.pi) - a ≤
      Real.sqrt (2 * Real.pi * (K + (i + 1 : ℕ)) + c) - a := by
    intro c hc i
    have : 2 * Real.pi * (K + i) + Real.pi ≤ 2 * Real.pi * (K + (i + 1 : ℕ)) + c := by
      push_cast; linarith
    gcongr
  constructor
  · refine count_components _ N (fun i => Real.sqrt (2 * Real.pi * (K + i) + Real.pi / 2) - a)
      (fun i => Real.sqrt (2 * Real.pi * (K + i) + Real.pi) - a) ?_ (hle _ (by linarith))
      (hle' _ (by linarith)) ?_
    · intro i hi
      refine ⟨hmem i hi _ (by linarith) (by linarith), ?_⟩
      rw [hF i (Real.pi / 2) (by linarith) _ rfl, Real.cos_pi_div_two]
    · intro i _ x hx h
      have := hF i Real.pi hpi.le x h
      rw [hx.2, Real.cos_pi] at this
      norm_num at this
  · refine count_components _ N (fun i => Real.sqrt (2 * Real.pi * (K + i) + 0) - a)
      (fun i => Real.sqrt (2 * Real.pi * (K + i) + Real.pi) - a) ?_ (hle _ hpi.le)
      (hle' _ le_rfl) ?_
    · intro i hi
      refine ⟨hmem i hi _ le_rfl hpi.le, ?_⟩
      rw [hF i 0 le_rfl _ rfl, Real.cos_zero]
      norm_num
    · intro i _ x hx h
      have := hF i Real.pi hpi.le x h
      have h2 := hx.2
      rw [this, Real.cos_pi] at h2
      norm_num at h2

lemma diffTrdeg_F {k : ℕ} (a : ℝ) : diffTrdeg (F (k := k) a) = 0 := by
  unfold diffTrdeg
  rw [if_pos]
  rw [vanishing_F]
  obtain ⟨P, h1, h2, _⟩ := exists_mem_J k
  exact ⟨P, h1, h2⟩

end OMA.P_mo_428780_c2

open OMA.S_mo_428780_c2 OMA.P_mo_428780_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_428780_c2.main := by
  intro n hn m
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.1 hn)
  obtain ⟨C, hC⟩ := exists_charSet k m
  constructor
  · rintro ⟨B, hB⟩
    obtain ⟨a, h, _⟩ := many k (B 0 C + 1)
    have h2 := h.trans (hB (F a) C (F_analytic a _) (hC a))
    rw [diffTrdeg_F] at h2
    have h3 : B 0 C + 1 ≤ B 0 C := by exact_mod_cast h2
    omega
  · rintro ⟨B, hB⟩
    obtain ⟨a, _, h⟩ := many k (B 0 C + 1)
    have h2 := h.trans (hB (F a) C (F_analytic a _) (hC a))
    rw [diffTrdeg_F] at h2
    have h3 : B 0 C + 1 ≤ B 0 C := by exact_mod_cast h2
    omega
