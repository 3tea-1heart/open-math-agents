import OMAStatements.S_mo_11349_c2

namespace OMA.P_mo_11349_c2

open MvPolynomial OMA.S_mo_11349_c2

lemma finiteE : Finite CubicExponent := (Finsupp.finite_of_degree_eq (σ := Fin 3) 3).to_subtype

/-- the cubic form with prescribed coefficients -/
noncomputable def form {R : Type} [CommRing R] (p : CubicExponent → R) : MvPolynomial (Fin 3) R :=
  haveI := finiteE
  letI := Fintype.ofFinite CubicExponent
  ∑ e : CubicExponent, monomial e.1 (p e)

lemma form_hom {R : Type} [CommRing R] (p : CubicExponent → R) : (form p).IsHomogeneous 3 :=
  IsHomogeneous.sum _ _ _ fun e _ => isHomogeneous_monomial _ e.2

lemma form_coeff {R : Type} [CommRing R] (p : CubicExponent → R) (e : CubicExponent) :
    (form p).coeff e.1 = p e := by
  classical
  unfold form
  simp only [coeff_sum, coeff_monomial]
  rw [Finset.sum_eq_single e]
  · simp
  · intro b _ hb
    rw [if_neg]
    exact fun h => hb (Subtype.ext h)
  · simp

lemma eval_scale {R : Type} [CommRing R] {F : MvPolynomial (Fin 3) R} {n : ℕ}
    (hF : F.IsHomogeneous n) (c : R) (v : Fin 3 → R) :
    eval (fun i => c * v i) F = c ^ n * eval v F := by
  rw [eval_eq', eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have h : d.degree = n := by
    rw [Finsupp.degree_eq_weight_one]
    exact hF (mem_support_iff.mp hd)
  have h2 : ∑ i, d i = n := by rw [← h, Finsupp.degree_eq_sum]
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, h2]
  ring

/-- the base cubic -/
noncomputable def base : MvPolynomial (Fin 3) ℤ := X 0 ^ 3 + 2 * X 1 ^ 3 + 4 * X 2 ^ 3

lemma base_hom : base.IsHomogeneous 3 := by
  have h2 : (2 : MvPolynomial (Fin 3) ℤ) = C 2 := by simp
  have h4 : (4 : MvPolynomial (Fin 3) ℤ) = C 4 := by simp
  unfold base
  rw [h2, h4]
  refine ((isHomogeneous_X_pow _ _).add ?_).add ?_
  · simpa using (isHomogeneous_C (Fin 3) (2 : ℤ)).mul (isHomogeneous_X_pow (R := ℤ) (1 : Fin 3) 3)
  · simpa using (isHomogeneous_C (Fin 3) (4 : ℤ)).mul (isHomogeneous_X_pow (R := ℤ) (2 : Fin 3) 3)

noncomputable def intCubic (k : CubicExponent → ℤ) : MvPolynomial (Fin 3) ℤ := base + C 8 * form k

lemma intCubic_hom (k : CubicExponent → ℤ) : (intCubic k).IsHomogeneous 3 :=
  base_hom.add (by simpa using (isHomogeneous_C (Fin 3) (8 : ℤ)).mul (form_hom k))

lemma intCubic_coeff (k : CubicExponent → ℤ) (e : CubicExponent) :
    (intCubic k).coeff e.1 = base.coeff e.1 + 8 * k e := by
  rw [intCubic, coeff_add, coeff_C_mul, form_coeff]

lemma intCubic_eval (k : CubicExponent → ℤ) (w : Fin 3 → ℤ) :
    eval w (intCubic k) = w 0 ^ 3 + 2 * w 1 ^ 3 + 4 * w 2 ^ 3 + 8 * eval w (form k) := by
  simp [intCubic, base]

lemma two_dvd (x y z h : ℤ) (H : x ^ 3 + 2 * y ^ 3 + 4 * z ^ 3 + 8 * h = 0) :
    2 ∣ x ∧ 2 ∣ y ∧ 2 ∣ z := by
  have hx : 2 ∣ x := Int.prime_two.dvd_of_dvd_pow (n := 3) (by omega)
  obtain ⟨x, rfl⟩ := hx
  have e1 : (2 * x) ^ 3 = 8 * x ^ 3 := by ring
  have hy : 2 ∣ y := Int.prime_two.dvd_of_dvd_pow (n := 3) (by omega)
  obtain ⟨y, rfl⟩ := hy
  have e2 : (2 * y) ^ 3 = 8 * y ^ 3 := by ring
  have hz : 2 ∣ z := Int.prime_two.dvd_of_dvd_pow (n := 3) (by omega)
  exact ⟨⟨x, rfl⟩, ⟨y, rfl⟩, hz⟩

lemma pow_dvd (k : CubicExponent → ℤ) (n : ℕ) :
    ∀ w : Fin 3 → ℤ, eval w (intCubic k) = 0 → ∀ i, (2 : ℤ) ^ n ∣ w i := by
  induction n with
  | zero => simp
  | succ n ih =>
    intro w hw
    have h := two_dvd _ _ _ _ ((intCubic_eval k w).symm.trans hw)
    have h' : ∀ i, 2 ∣ w i := by
      intro i; fin_cases i
      exacts [h.1, h.2.1, h.2.2]
    choose u hu using h'
    have hwu : w = fun i => 2 * u i := funext hu
    rw [hwu, eval_scale (intCubic_hom k)] at hw
    have hu0 : eval u (intCubic k) = 0 := by simpa using hw
    intro i
    rw [hu i, pow_succ']
    exact mul_dvd_mul_left 2 (ih u hu0 i)

lemma int_root (k : CubicExponent → ℤ) (w : Fin 3 → ℤ) (hw : eval w (intCubic k) = 0) : w = 0 := by
  funext i
  by_contra h
  have h1 := Int.le_of_dvd (abs_pos.mpr h) ((dvd_abs _ _).mpr (pow_dvd k (w i).natAbs w hw i))
  have h2 : (w i).natAbs < 2 ^ (w i).natAbs := Nat.lt_two_pow_self
  have h3 : (((w i).natAbs : ℕ) : ℤ) < 2 ^ (w i).natAbs := by exact_mod_cast h2
  rw [Int.natCast_natAbs] at h3
  exact absurd h1 (not_le.mpr h3)

lemma no_point (k : CubicExponent → ℤ) :
    ¬ HasRationalPoint (map (Int.castRingHom ℚ) (intCubic k)) := by
  rintro ⟨v, hv, h⟩
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors ℤ)
    (Finset.univ.image v)
  have hb0 : ((b : ℤ) : ℚ) ≠ 0 := by exact_mod_cast nonZeroDivisors.ne_zero b.2
  have hb' : ∀ i, ∃ w : ℤ, (w : ℚ) = (b : ℤ) * v i := by
    intro i
    obtain ⟨w, hw⟩ := hb (v i) (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    exact ⟨w, by simpa using hw⟩
  choose w hw using hb'
  have h1 : eval (fun i => ((w i : ℤ) : ℚ)) (map (Int.castRingHom ℚ) (intCubic k)) = 0 := by
    simp only [hw]
    rw [eval_scale ((intCubic_hom k).map _), h, mul_zero]
  have h2 : eval w (intCubic k) = 0 := by
    have h3 : eval (fun i => ((w i : ℤ) : ℚ)) (map (Int.castRingHom ℚ) (intCubic k))
        = Int.castRingHom ℚ (eval w (intCubic k)) := by
      rw [eval_map, ← eval₂_id, hom_eval₂]
      rfl
    rw [h3] at h1
    simpa using h1
  have h3 := int_root k w h2
  apply hv
  funext i
  have h4 := hw i
  rw [h3] at h4
  simpa [hb0] using h4

lemma cubic_no_point (k : CubicExponent → ℤ) :
    IsPlaneCubic (map (Int.castRingHom ℚ) (intCubic k)) := by
  refine ⟨fun h => no_point k ⟨1, one_ne_zero, by simp [h]⟩, (intCubic_hom k).map _⟩

lemma dense_no (K : Type) [Field K] [Algebra ℚ K] :
    ZariskiDense K {F | IsPlaneCubic F ∧ ¬ HasRationalPoint F} := by
  intro d G _ hG
  have : CharZero K := algebraRat.charZero K
  apply funext_set (fun e => Set.range fun k : ℤ => ((base.coeff e.1 + 8 * k : ℤ) : K))
  · intro e
    apply Set.infinite_range_of_injective
    intro a b hab
    dsimp only at hab
    have : base.coeff e.1 + 8 * a = base.coeff e.1 + 8 * b := by exact_mod_cast hab
    omega
  · intro x hx
    choose k hk using fun e => hx e (Set.mem_univ e)
    have := hG _ ⟨cubic_no_point k, no_point k⟩
    rw [map_zero, ← this]
    congr 2
    funext e
    rw [← hk e]
    simp [coeffVector, coeff_map, intCubic_coeff]

/-- exponent of `x^3` and of `y^3` -/
noncomputable def ex (i : Fin 3) : CubicExponent := ⟨Finsupp.single i 3, by simp⟩

lemma ex_ne : ex 0 ≠ ex 1 := by
  intro h
  have := DFunLike.congr_fun (congrArg Subtype.val h) (0 : Fin 3)
  simp [ex] at this

noncomputable def pt (t : ℕ) : Fin 3 → ℚ := ![1, t, t]

noncomputable def val (p : CubicExponent → ℕ) (t : ℕ) : ℚ := eval (pt t) (form fun e => (p e : ℚ))

lemma val_strictMono (p : CubicExponent → ℕ) (hp : ∀ e, 0 < p e) : StrictMono (val p) := by
  intro s t hst
  have hst' : (s : ℚ) < t := by exact_mod_cast hst
  have hs : (0 : ℚ) ≤ s := by positivity
  unfold val form
  simp only [map_sum, eval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _),
    Fin.prod_univ_three]
  apply Finset.sum_lt_sum
  · intro e _
    simp only [pt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    gcongr
  · refine ⟨ex 1, @Finset.mem_univ _ (_) _, ?_⟩
    have : (0 : ℚ) < p (ex 1) := by exact_mod_cast hp _
    have h3 : (s : ℚ) ^ 3 < (t : ℚ) ^ 3 := by gcongr
    simpa [pt, ex] using mul_lt_mul_of_pos_left h3 this

noncomputable def yes (p : CubicExponent → ℕ) (t : ℕ) : MvPolynomial (Fin 3) ℚ :=
  form (fun e => (p e : ℚ)) - C (val p t) * X 0 ^ 3

lemma yes_coeff (p : CubicExponent → ℕ) (t : ℕ) (e : CubicExponent) :
    (yes p t).coeff e.1 = if e = ex 0 then (p e : ℚ) - val p t else p e := by
  classical
  unfold yes
  rw [coeff_sub, form_coeff, coeff_C_mul, coeff_X_pow]
  by_cases h : e = ex 0
  · subst h; simp [ex]
  · have : Finsupp.single 0 3 ≠ e.1 := fun h' => h (Subtype.ext h'.symm)
    simp [h, this]

lemma yes_mem (p : CubicExponent → ℕ) (hp : ∀ e, 0 < p e) (t : ℕ) :
    IsPlaneCubic (yes p t) ∧ HasRationalPoint (yes p t) := by
  refine ⟨⟨?_, ?_⟩, pt t, ?_, ?_⟩
  · intro h
    have := yes_coeff p t (ex 1)
    rw [h, if_neg ex_ne.symm] at this
    have h1 := hp (ex 1)
    have h2 : (p (ex 1) : ℚ) = 0 := by simpa using this.symm
    have h3 : p (ex 1) = 0 := by exact_mod_cast h2
    omega
  · exact (form_hom _).sub (by
      simpa using (isHomogeneous_C (Fin 3) (val p t)).mul (isHomogeneous_X_pow (R := ℚ) (0 : Fin 3) 3))
  · intro h
    have := congrFun h 0
    simp [pt] at this
  · simp [yes, val, pt]

lemma dense_yes (K : Type) [Field K] [Algebra ℚ K] :
    ZariskiDense K {F | IsPlaneCubic F ∧ HasRationalPoint F} := by
  classical
  intro d G _ hG
  have : CharZero K := algebraRat.charZero K
  apply funext_set (fun _ => Set.range fun k : ℕ => ((k + 1 : ℕ) : K))
  · intro e
    apply Set.infinite_range_of_injective
    intro a b hab
    dsimp only at hab
    have : a + 1 = b + 1 := by exact_mod_cast hab
    omega
  · intro x hx
    choose k hk using fun e => hx e (Set.mem_univ e)
    set p : CubicExponent → ℕ := fun e => k e + 1 with hpdef
    have hp : ∀ e, 0 < p e := fun e => Nat.succ_pos _
    let g : Polynomial K := eval₂ Polynomial.C
      (fun e => if e = ex 0 then Polynomial.X else Polynomial.C (p e : K)) G
    have hg : ∀ s : K, g.eval s = eval (fun e => if e = ex 0 then s else (p e : K)) G := by
      intro s
      change Polynomial.evalRingHom s (eval₂ _ _ G) = _
      rw [hom_eval₂, ← eval₂_id]
      congr 1
      · ext; simp
      · funext e
        by_cases h : e = ex 0 <;> simp [h]
    have hg0 : g = 0 := by
      apply Polynomial.eq_zero_of_infinite_isRoot
      have hinj : Function.Injective
          (fun t : ℕ => algebraMap ℚ K ((p (ex 0) : ℚ) - val p t)) := by
        intro a b hab
        have := (algebraMap ℚ K).injective hab
        exact (val_strictMono p hp).injective (by linarith)
      refine (Set.infinite_range_of_injective hinj).mono ?_
      rintro _ ⟨t, rfl⟩
      have := hG _ (yes_mem p hp t)
      change g.eval _ = 0
      rw [hg, ← this]
      congr 2
      funext e
      rw [coeffVector, yes_coeff]
      by_cases h : e = ex 0
      · subst h; simp
      · simp [h]
    have h := hg (p (ex 0) : K)
    rw [hg0, Polynomial.eval_zero] at h
    rw [map_zero, h]
    congr 2
    funext e
    rw [← hk e]
    by_cases h : e = ex 0
    · subst h; simp [hpdef]
    · simp [h, hpdef]

end OMA.P_mo_11349_c2

theorem OMA.solution : type_of% @OMA.S_mo_11349_c2.main := by
  intro K _ _
  exact ⟨OMA.P_mo_11349_c2.dense_no K, OMA.P_mo_11349_c2.dense_yes K⟩
