import OMAStatements.S_mo_194603

section

open MvPolynomial Filter
open scoped Topology
open OMA.S_mo_194603 OMA.S_mo_194603.WhitneyAlgebra OMA.S_mo_194603.WhitneyGeometry
  OMA.S_mo_194603.WhitneyCounterexample

namespace OMA.X_mo_194603

theorem pdn {σ : Type} (i : σ) (n : ℕ) [n.AtLeastTwo] :
    pderiv i (ofNat(n) : MvPolynomial σ ℂ) = 0 := (pderiv i).map_natCast n

/-! ### the coefficient ideal -/

theorem K (i j : Fin 3) :
    onContact shifted = a ^ 4 * (-5 - 216 * b * a ^ 2) ∧
    onContact (pderiv i shifted) = a ^ 2 * ![a * (-20 - 1296 * b * a ^ 2), openFactor, -216 * a ^ 4] i ∧
    onContact (pderiv i (pderiv j shifted)) = a * ![![-60 * a - 6480 * b * a ^ 3, 2 + 432 * b * a ^ 2,
      -1296 * a ^ 4], ![2 + 432 * b * a ^ 2, -36 * b * a, 108 * a ^ 3],
      ![-1296 * a ^ 4, 108 * a ^ 3, 0]] i j := by
  refine ⟨?_, ?_, ?_⟩ <;> fin_cases i <;> fin_cases j <;>
    simp [shifted, onContact, x, z, t, a, b, pdn, pderiv_X, openFactor, map_ofNat] <;> ring

theorem D0le : derivatives₀ ≤ Ideal.span {localX ^ 4} := by
  simp [derivatives₀, Ideal.mem_span_singleton, r, (K 0 0).1, localX]

theorem D1eq : derivatives₁ = Ideal.span {localX ^ 2} := by
  refine le_antisymm (sup_le (D0le.trans <| Ideal.span_singleton_le_span_singleton.2 <|
    pow_dvd_pow _ <| by norm_num) <| Ideal.span_le.2 ?_) <| (Ideal.span_singleton_le_iff_mem _).2 <|
    (Ideal.mul_unit_mem_iff_mem _ (IsLocalization.Away.algebraMap_isUnit openFactor)).1 <|
    Ideal.mem_sup_right <| Ideal.subset_span ⟨1, by simp [r, (K 1 0).2.1, localX, loc]⟩
  rintro _ ⟨i, rfl⟩
  simp [r, (K i 0).2.1, localX, Ideal.mem_span_singleton]

theorem D2eq : derivatives₂ = Ideal.span {localX} := by
  refine le_antisymm (sup_le (D1eq.le.trans <| Ideal.span_singleton_le_span_singleton.2 <|
    dvd_pow_self _ two_ne_zero) <| Ideal.span_le.2 ?_) <| (Ideal.span_singleton_le_iff_mem _).2 <|
    (Ideal.mul_unit_mem_iff_mem _ (((IsUnit.mk0 (2 : ℂ) two_ne_zero).map C).map loc)).1 ?_
  · rintro _ ⟨ij, rfl⟩
    simp [r, (K ij.1 ij.2).2.2, localX, Ideal.mem_span_singleton]
  · have h : localX ^ 2 ∈ derivatives₂ := Ideal.mem_sup_left (D1eq ▸ Ideal.mem_span_singleton_self _)
    rw [show localX * loc (C 2) = r (pderiv 0 (pderiv 1 shifted)) - loc (432 * b * a) * localX ^ 2 by
      simp [r, (K 0 1).2.2, localX, map_ofNat]; ring]
    exact Ideal.sub_mem _ (Ideal.mem_sup_right (Ideal.subset_span ⟨(0, 1), rfl⟩)) (Ideal.mul_mem_left _ _ h)

theorem c9 (s : ℂ) : Ideal.map (restrictionToGerm s) coefficientIdeal =
    Ideal.span {algebraMap Contact (Germ s) (a ^ 6)} := by
  have e : coefficientIdeal = Ideal.span {localX ^ 6} := by
    rw [coefficientIdeal, D1eq, D2eq, Ideal.span_singleton_pow, Ideal.span_singleton_pow, ← pow_mul]
    refine le_antisymm (sup_le (sup_le ((Ideal.pow_right_mono D0le 2).trans ?_) le_rfl) le_rfl) le_sup_right
    rw [Ideal.span_singleton_pow, ← pow_mul]
    exact Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow _ (by norm_num))
  simp [e, Ideal.map_span, restrictionToGerm, localX, loc]

/-! ### jets of a^6 -/

theorem jet_dvd : ∀ l : List (Fin 2), a ^ (6 - l.length) ∣ jet l (a ^ 6)
  | [] => dvd_rfl
  | i :: l => by
    obtain ⟨c, hc⟩ := jet_dvd l
    show a ^ (6 - l.length - 1) ∣ pderiv i (jet l (a ^ 6))
    rw [hc, pderiv_mul, pderiv_pow]
    exact dvd_add (((dvd_mul_left _ _).mul_right _).mul_right _)
      ((pow_dvd_pow a (Nat.sub_le _ _)).mul_right _)

theorem jet_a (l : List (Fin 2)) (hl : l.length < 6) : a ∣ jet l (a ^ 6) :=
  (dvd_pow_self a (by omega : 6 - l.length ≠ 0)).trans (jet_dvd l)

theorem c11 : terminalIdeal = ⊥ := by
  refine Ideal.span_eq_bot.2 ?_
  rintro _ ⟨⟨l, hl⟩, rfl⟩
  simpa [terminalRestriction, a] using map_dvd terminalRestriction (jet_a l hl)

theorem c10 : jet (List.replicate 5 (0 : Fin 2)) (a ^ 6) = 720 * a := by
  simp [jet, List.replicate, a, pderiv_X, pdn]
  ring

theorem order_a6 (s : ℂ) : orderAt ![0, s] (a ^ 6) 6 := by
  refine ⟨fun l hl => by simpa [a] using map_dvd (eval ![0, s]) (jet_a l hl),
    List.replicate 6 0, by simp, ?_⟩
  show eval _ (pderiv 0 (jet (List.replicate 5 0) _)) ≠ 0
  rw [c10]
  simp [a, pdn, map_ofNat]

theorem orderAt_unique {ι : Type} {u : ι → ℂ} {f : MvPolynomial ι ℂ} {k k' : ℕ}
    (h : orderAt u f k) (h' : orderAt u f k') : k = k' := by
  obtain ⟨h1, l, hl, hne⟩ := h
  obtain ⟨h1', l', hl', hne'⟩ := h'
  exact le_antisymm (not_lt.1 fun g => hne' (h1 l' (hl' ▸ g))) (not_lt.1 fun g => hne (h1' l (hl ▸ g)))

/-! ### orders of the hypersurface -/

theorem order3 (p : Point) (hp : p ∈ axis) : orderAt (coordinates p) original 3 := by
  refine ⟨fun l hl => ?_, [0, 0, 1], rfl, ?_⟩
  rcases l with _ | ⟨i, _ | ⟨j, _ | ⟨k, l⟩⟩⟩
  all_goals try (simp at hl; omega)
  all_goals try fin_cases i
  all_goals try fin_cases j
  all_goals simp [jet, original, x, z, t, coordinates, hp.1, hp.2, pderiv_X, pdn]

theorem order1 (p : Point) (he : equation p = 0) (hp : p ∉ axis) :
    orderAt (coordinates p) original 1 := by
  refine ⟨fun l hl => ?_, [if p.2.1 = 0 then 1 else 2], rfl, ?_⟩
  · rw [List.length_eq_zero_iff.1 (Nat.lt_one_iff.1 hl)]
    simpa [jet, coordinates, original, equation, x, z, t] using he
  · split_ifs with hz <;> simp [jet, original, x, z, t, coordinates, hz, pderiv_X]
    exact fun h => hp ⟨h, hz⟩

theorem U (p : Point) (v : Invariant) : yearZeroValue p v ↔
    equation p = 0 ∧ (p ∈ axis ∧ v = [3, 0, 1, 0, ⊤] ∨ v = regularValue ∧ p ∉ axis) := by
  constructor
  · rintro (⟨⟨he, ho⟩, -, hv⟩ | ⟨⟨he, ho⟩, -, -, m, hm, rfl⟩) <;> refine ⟨he, ?_⟩
    · exact .inr ⟨hv, fun hp => by cases orderAt_unique ho (order3 p hp)⟩
    · by_cases hp : p ∈ axis
      · exact .inl ⟨hp, by norm_num [residualValue, orderAt_unique hm (order_a6 _)]⟩
      · cases orderAt_unique ho (order1 p he hp)
  · rintro ⟨he, ⟨hp, rfl⟩ | ⟨rfl, hp⟩⟩
    · exact .inr ⟨⟨he, order3 p hp⟩, c9 _, c11, 6, order_a6 _, by norm_num [residualValue]⟩
    · exact .inl ⟨⟨he, order1 p he hp⟩,
        Ideal.span_singleton_eq_bot.2 (Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span rfl)), rfl⟩

end OMA.X_mo_194603

theorem OMA.solution : type_of% @OMA.S_mo_194603.main :=
  by
  refine ⟨?_, fun p => ?_, algHom_ext fun i => ?_, algHom_ext fun i => ?_, ?_, ?_, fun p => ?_,
    fun q u s => ?_, OMA.X_mo_194603.c9, OMA.X_mo_194603.c10, OMA.X_mo_194603.c11,
    fun p he => ?_, ?_, ?_, ?_⟩
  · refine (MulEquiv.irreducible_iff ((renameEquiv ℂ (finRotate 3)).trans (finSuccEquiv ℂ 2))).1
      ((congrArg Irreducible (?_ : _ = Polynomial.C ((X 1 : MvPolynomial (Fin 2) ℂ) ^ 3) * Polynomial.X +
        Polynomial.C (X 0 ^ 2 * X 1 + X 0 ^ 4))).mpr (Polynomial.irreducible_C_mul_X_add_C (by simp) ?_))
    · simp [original, x, z, t, finRotate_apply, finSuccEquiv_X_zero,
        show finSuccEquiv ℂ 2 (X 1) = .C (X 0) from finSuccEquiv_X_succ (j := 0),
        show finSuccEquiv ℂ 2 (X 2) = .C (X 1) from finSuccEquiv_X_succ (j := 1)]
      ring
    · refine IsRelPrime.pow_left (X_prime.irreducible.isRelPrime_iff_not_dvd.2 fun h => ?_)
      obtain ⟨c, hc⟩ := (dvd_add_right (dvd_mul_left _ _)).1 h
      simpa using congrArg (eval ![(1 : ℂ), 0]) hc
  · simp [coordinates, original, equation, x, z, t]
  iterate 2 fin_cases i <;> simp [toNewCoordinates, fromNewCoordinates, x, z, t, map_ofNat]
  · simp [original, x, z, t, pderiv_X, OMA.X_mo_194603.pdn]
    ring
  · simp [toNewCoordinates, original, shifted, x, z, t, map_ofNat]
    ring
  · simp [shifted, equation, x, z, t]
    ring
  · refine (aeval_bind₁ _ _ q).trans (congrArg (fun g => eval g q) (funext fun i => ?_))
    fin_cases i <;> simp [a, b]
  · by_cases hp : p ∈ axis <;> simp [OMA.X_mo_194603.U, he, hp]
  · ext p
    simp [OMA.X_mo_194603.U, regularValue]
  · ext p
    simp [OMA.X_mo_194603.U, regularValue]
    exact fun h => by simp [equation, h.1, h.2]
  · intro h
    let c : ℕ → ℂ := fun n => 2⁻¹ ^ n
    have hc n : c n ≠ 0 := pow_ne_zero n (by norm_num)
    have ht : Tendsto c atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by norm_num)
    have k : Tendsto (fun _ : ℕ => (0 : ℂ)) atTop (𝓝 0) := tendsto_const_nhds
    let p : ℕ → Point := fun n => (0, c n, 0)
    let q : ℕ → Point := fun n => (0, 0, c n)
    refine zero_lt_one.not_ge (ge_of_tendsto' (h p q
      (fun n => (OMA.X_mo_194603.U _ _).2 ⟨by simp [p, equation], .inr ⟨rfl, fun g => hc n g.2⟩⟩)
      (fun n => (OMA.X_mo_194603.U _ _).2 ⟨by simp [q, equation], .inl ⟨⟨rfl, rfl⟩, rfl⟩⟩)
      (fun n g => hc n (congrArg (·.2.1) g)) (k.prodMk_nhds (ht.prodMk_nhds k))
      (k.prodMk_nhds (k.prodMk_nhds ht))) fun n => ?_)
    rw [show ‖p n - q n‖ = ‖c n‖ by simp [p, q, Prod.norm_def], le_div_iff₀ (norm_pos_iff.2 (hc n)),
      one_mul]
    refine (Metric.le_infDist (s := curveTangent (p n))
      ⟨0, fun _ => p n, rfl, hasDerivAt_const _ _, .of_forall fun _ => by simp [p, equation]⟩).2 ?_
    rintro v ⟨g, hg0, hgd, hev⟩
    have h1 := hgd.hasFDerivAt.fst.hasDerivAt
    have h2 := hgd.hasFDerivAt.snd.fst.hasDerivAt
    have := ((((h1.pow 2).mul h2).add (hgd.hasFDerivAt.snd.snd.hasDerivAt.mul (h2.pow 3))).add
      (h1.pow 4)).unique ((hasDerivAt_const 0 (0 : ℂ)).congr_of_eventuallyEq hev)
    simp [hg0, p, hc] at this
    rw [dist_eq_norm]
    exact ((norm_snd_le _).trans (norm_snd_le (p n - q n - v))).trans' (by simp [p, q, this])

end
