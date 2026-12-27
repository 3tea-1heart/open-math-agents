import OMAStatements.S_mo_440300

namespace OMA.S_mo_440300

open scoped LinearAlgebra.Projectivization
open Polynomial

theorem coeff_taylor_top (p : ℚ[X]) (n : ℕ) (hp : p.natDegree ≤ n + 1) (r : ℚ) :
    (taylor r p).coeff n = p.coeff n + (n + 1) * p.coeff (n + 1) * r := by
  rw [taylor_coeff, hasseDeriv_apply, sum_over_range' _ (by simp) (n + 2) (by omega)]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_eq_zero]
  · simp [eval_monomial, Nat.choose_succ_self_right]
  · intro i hi
    rw [Nat.choose_eq_zero_of_lt (Finset.mem_range.1 hi)]; simp

theorem alt_sum {ι : Type} [DecidableEq ι] (d : ι → ℚ) (s : Finset ι) :
    ∀ (p : ℚ[X]), p.natDegree ≤ s.card → ∀ x : ℚ,
      ∑ S ∈ s.powerset, (-1) ^ S.card * p.eval (x - ∑ i ∈ S, d i) =
        s.card.factorial * p.coeff s.card * ∏ i ∈ s, d i := by
  induction s using Finset.induction_on with
  | empty =>
    intro p hp x
    have := eq_C_of_natDegree_le_zero (by simpa using hp)
    rw [this]; simp
  | insert a s ha ih =>
    intro p hp x
    rw [Finset.card_insert_of_notMem ha] at hp ⊢
    rw [Finset.sum_powerset_insert ha, ← Finset.sum_add_distrib]
    let q := p - taylor (-d a) p
    have hq : q.natDegree ≤ s.card := by
      rw [natDegree_le_iff_coeff_eq_zero]
      intro N hN
      rcases Nat.lt_or_ge (s.card + 1) N with h | h
      · rw [coeff_sub, coeff_eq_zero_of_natDegree_lt (by omega),
          coeff_eq_zero_of_natDegree_lt (by rw [natDegree_taylor]; omega), sub_zero]
      · obtain rfl : N = s.card + 1 := by omega
        rw [coeff_sub, coeff_taylor_top p _ (by omega),
          coeff_eq_zero_of_natDegree_lt (n := s.card + 1 + 1) (by omega)]
        simp
    have h1 := ih q hq x
    rw [coeff_sub, coeff_taylor_top p _ hp] at h1
    rw [Finset.prod_insert ha, Nat.factorial_succ]
    push_cast
    rw [show ((s.card : ℚ) + 1) * s.card.factorial * p.coeff (s.card + 1) * (d a * ∏ i ∈ s, d i)
      = s.card.factorial * (p.coeff s.card - (p.coeff s.card +
        (s.card + 1) * p.coeff (s.card + 1) * -d a)) * ∏ i ∈ s, d i by ring, ← h1]
    refine Finset.sum_congr rfl fun S hS => ?_
    have haS : a ∉ S := fun h => ha (Finset.mem_powerset.1 hS h)
    rw [Finset.card_insert_of_notMem haS, Finset.sum_insert haS, eval_sub, taylor_eval, pow_succ]
    rw [show x - ∑ i ∈ S, d i + -d a = x - (d a + ∑ i ∈ S, d i) by ring]
    ring

noncomputable def chiPoly (n : ℕ) : ℚ[X] :=
  ∏ i ∈ Finset.range n, C (((i : ℚ) + 1)⁻¹) * (X + C ((i : ℚ) + 1))

theorem chiPoly_eval (n : ℕ) (m : ℤ) : (chiPoly n).eval (m : ℚ) = chi n m := by
  unfold chiPoly chi
  rw [eval_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [eval_mul, eval_C, eval_add, eval_X]
  field_simp
  ring

theorem chiPoly_deg (n : ℕ) : (chiPoly n).natDegree ≤ n ∧
    (n.factorial : ℚ) * (chiPoly n).coeff n = 1 := by
  induction n with
  | zero => simp [chiPoly]
  | succ n ih =>
    have e : chiPoly (n + 1) = chiPoly n * (C (((n : ℚ) + 1)⁻¹) * (X + C ((n : ℚ) + 1))) :=
      Finset.prod_range_succ _ _
    have hl : (C (((n : ℚ) + 1)⁻¹) * (X + C ((n : ℚ) + 1))).natDegree ≤ 1 := by
      compute_degree
    constructor
    · rw [e]; exact natDegree_mul_le.trans (Nat.add_le_add ih.1 hl)
    · rw [e, coeff_mul_add_eq_of_natDegree_le ih.1 hl, Nat.factorial_succ]
      have : (C (((n : ℚ) + 1)⁻¹) * (X + C ((n : ℚ) + 1))).coeff 1 = ((n : ℚ) + 1)⁻¹ := by
        rw [coeff_C_mul, coeff_add, coeff_X_one, coeff_C_succ, add_zero, mul_one]
      rw [this]
      push_cast
      have h0 : ((n : ℚ) + 1) ≠ 0 := by positivity
      field_simp
      linarith [ih.2]

theorem koszul (n : ℕ) (d : Fin n → ℤ) : koszulChi n d = ∏ i, (d i : ℚ) := by
  have h := alt_sum (fun i => (d i : ℚ)) Finset.univ (chiPoly n) (by simpa using (chiPoly_deg n).1) 0
  rw [Finset.card_univ, Fintype.card_fin, (chiPoly_deg n).2, one_mul] at h
  rw [← h, koszulChi, Finset.powerset_univ]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [← chiPoly_eval]
  push_cast
  rw [zero_sub]

/-- The four cubes of the slope of a tangent plane. -/
noncomputable def val : Fin 4 → ℂ := ![81 / 784, 81 / 676, 49 / 784, 49 / 676]

/-- The member of the pencil with slope u. -/
noncomputable def pl (u : ℂ) : Fin 4 → ℂ := ![1, 4, u, 9 * u]

theorem pl_ne (u : ℂ) : pl u ≠ 0 := fun h => by simpa [pl] using congrFun h 0

theorem contains_iff (a : Fin 4 → ℂ) : ContainsLine a ↔ a 1 = 4 * a 0 ∧ a 3 = 9 * a 2 := by
  unfold ContainsLine
  constructor
  · intro h
    have h1 := h ![4, -1, 0, 0] (by simp) (by simp)
    have h2 := h ![0, 0, 9, -1] (by simp) (by simp)
    simp [Fin.sum_univ_four] at h1 h2
    exact ⟨by linear_combination -h1, by linear_combination -h2⟩
  · rintro ⟨h1, h2⟩ p hp hq
    rw [Fin.sum_univ_four, h1, h2]
    linear_combination a 0 * hp + a 2 * hq

theorem contains_smul {a : Fin 4 → ℂ} (h : ContainsLine a) (c : ℂ) : ContainsLine (c • a) := by
  rw [contains_iff] at h ⊢
  simp only [Pi.smul_apply, smul_eq_mul, h.1, h.2]
  exact ⟨by ring, by ring⟩

theorem tangent_smul {a : Fin 4 → ℂ} (h : TangentToFermat a) (c : ℂ) : TangentToFermat (c • a) := by
  obtain ⟨p, h0, h1, k, h2⟩ := h
  exact ⟨p, h0, h1, c * k, fun i => by simp only [Pi.smul_apply, smul_eq_mul, h2]; ring⟩

theorem mem_mk (a : Fin 4 → ℂ) (ha : a ≠ 0) :
    Projectivization.mk ℂ a ha ∈ tangentPlanes ↔ ContainsLine a ∧ TangentToFermat a := by
  obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep ℂ a ha
  change ContainsLine _ ∧ TangentToFermat _ ↔ _
  rw [← hc]
  constructor
  · rintro ⟨h1, h2⟩
    rw [← inv_smul_smul c a]
    exact ⟨contains_smul h1 _, tangent_smul h2 _⟩
  · rintro ⟨h1, h2⟩
    exact ⟨contains_smul h1 _, tangent_smul h2 _⟩

theorem tangent_pl (u : ℂ) : TangentToFermat (pl u) ↔ ∃ i, u ^ 3 = val i := by
  constructor
  · rintro ⟨p, -, h1, c, h2⟩
    have e0 : 1 = c * (3 * p 0 ^ 2) := h2 0
    have e1 : 4 = c * (3 * p 1 ^ 2) := h2 1
    have e2 : u = c * (3 * p 2 ^ 2) := h2 2
    have e3 : 9 * u = c * (3 * p 3 ^ 2) := h2 3
    have hc : c ≠ 0 := by rintro rfl; simp at e0
    have key : ∀ i (A B : ℂ), A ^ 2 / B ^ 2 = val i → B ≠ 0 → p 0 ^ 3 * A + p 2 ^ 3 * B = 0 →
        ∃ i, u ^ 3 = val i := fun i A B hv hB h => ⟨i, by
      rw [← hv, eq_div_iff (pow_ne_zero _ hB)]
      linear_combination B ^ 2 * (u ^ 2 + 3 * c * u * p 2 ^ 2 + 9 * c ^ 2 * p 2 ^ 4) * e2 +
        27 * c ^ 3 * (B * p 2 ^ 3 - A * p 0 ^ 3) * h -
        A ^ 2 * (1 + 3 * c * p 0 ^ 2 + 9 * c ^ 2 * p 0 ^ 4) * e0⟩
    rw [Fin.sum_univ_four] at h1
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 (mul_left_cancel₀ hc
      (by linear_combination (4 * e0 - e1) / 3 : c * p 1 ^ 2 = c * (2 * p 0) ^ 2)) with g | g <;>
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 (mul_left_cancel₀ hc
      (by linear_combination (9 * e2 - e3) / 3 : c * p 3 ^ 2 = c * (3 * p 2) ^ 2)) with k | k <;>
    rw [g, k] at h1 <;>
    [refine key 0 9 28 ?_ ?_ ?_; refine key 1 9 (-26) ?_ ?_ ?_; refine key 2 (-7) 28 ?_ ?_ ?_;
      refine key 3 (-7) (-26) ?_ ?_ ?_] <;>
    first | linear_combination h1 | (simp [val] <;> norm_num)
  · rintro ⟨i, hi⟩
    have build : ∀ τ e f : ℂ, τ ≠ 0 → e ^ 2 = 4 → f ^ 2 = 9 → 1 + e ^ 3 + τ * (1 + f ^ 3) = 0 →
        u ^ 3 = τ ^ 2 → TangentToFermat (pl u) := by
      intro τ e f hτ he hf hs h
      obtain ⟨t, h2, h3⟩ : ∃ t, t ^ 2 = u ∧ t ^ 3 = τ := ⟨u ^ 2 / τ,
        by rw [div_pow, div_eq_iff (pow_ne_zero 2 hτ)]; linear_combination u * h,
        by rw [div_pow, div_eq_iff (pow_ne_zero 3 hτ)]; linear_combination (u ^ 3 + τ ^ 2) * h⟩
      exact ⟨![1, e, t, f * t], fun h => by simpa using congrFun h 0,
        by simp [Fin.sum_univ_four]; linear_combination hs + (1 + f ^ 3) * h3, 3⁻¹,
        fun j => by fin_cases j <;> simp [pl, he, hf, mul_pow, h2]⟩
    fin_cases i <;> [apply build (-9 / 28) 2 3; apply build (9 / 26) 2 (-3);
      apply build (1 / 4) (-2) 3; apply build (-7 / 26) (-2) (-3)] <;> norm_num [hi, val]

theorem val_inj : Function.Injective val := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; norm_num [val] at h)

theorem val_ne (i : Fin 4) : val i ≠ 0 := by
  fin_cases i <;> norm_num [val]

theorem count : tangentPlanes.ncard = 12 := by
  choose r hr using fun i => IsAlgClosed.exists_pow_nat_eq (val i) three_pos
  obtain ⟨w, hw⟩ : ∃ w : ℂ, IsPrimitiveRoot w 3 := ⟨_, Complex.isPrimitiveRoot_exp 3 (by norm_num)⟩
  let g : Fin 4 × Fin 3 → ℙ ℂ (Fin 4 → ℂ) := fun x =>
    Projectivization.mk ℂ (pl (r x.1 * w ^ (x.2 : ℕ))) (pl_ne _)
  have hcube : ∀ x : Fin 4 × Fin 3, (r x.1 * w ^ (x.2 : ℕ)) ^ 3 = val x.1 := by
    intro x
    rw [mul_pow, hr, ← pow_mul, mul_comm (x.2 : ℕ) 3, pow_mul, hw.pow_eq_one, one_pow, mul_one]
  have hg : Function.Injective g := by
    intro x y h
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).1 h
    have h0 := congrFun hc 0
    have h2 := congrFun hc 2
    simp only [pl, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val, mul_one] at h0 h2
    rw [h0, one_mul] at h2
    have h1 : x.1 = y.1 := val_inj (by rw [← hcube x, ← hcube y, h2])
    have hrn : r x.1 ≠ 0 := fun e => val_ne x.1 (by rw [← hr, e]; norm_num)
    rw [← h1] at h2
    have h3 := hw.pow_inj y.2.2 x.2.2 (mul_left_cancel₀ hrn h2)
    exact Prod.ext h1 (Fin.ext h3.symm)
  have hrange : tangentPlanes = Set.range g := by
    ext H
    constructor
    · intro hH
      have ha : ContainsLine H.rep ∧ TangentToFermat H.rep := hH
      obtain ⟨h1, h2⟩ := (contains_iff _).1 ha.1
      have hne : H.rep 0 ≠ 0 := by
        intro h0
        obtain ⟨p, hp, hs, c, hc⟩ := ha.2
        have hcn : c ≠ 0 := by
          rintro rfl
          exact H.rep_nonzero (funext fun i => by simp [hc i])
        have k : ∀ i, H.rep i = 0 → p i = 0 := fun i hi => by simpa [hcn, hi] using hc i
        have p0 := k 0 h0
        have p1 := k 1 (by rw [h1, h0]; ring)
        rw [Fin.sum_univ_four, p0, p1] at hs
        have f3 := mul_left_cancel₀ hcn
          (by linear_combination (h2 - hc 3 + 9 * hc 2) / 3 : c * p 3 ^ 2 = c * (3 * p 2) ^ 2)
        have p2 : p 2 = 0 := by
          simpa using (by linear_combination ((p 3 ^ 3 - p 2 ^ 3) * hs -
            (p 3 ^ 4 + p 3 ^ 2 * (3 * p 2) ^ 2 + (3 * p 2) ^ 4) * f3) / 728 : p 2 ^ 6 = 0)
        exact hp (funext fun i => by fin_cases i <;> simp [p0, p1, p2]; simpa [p2] using f3)
      let u := H.rep 2 / H.rep 0
      have hpl : H.rep = H.rep 0 • pl u := by
        funext i
        fin_cases i
        · simp [pl]
        · simp [pl, h1]; ring
        · simp only [pl, u, Pi.smul_apply, smul_eq_mul]; simp; field_simp
        · simp only [pl, u, Pi.smul_apply, smul_eq_mul]; simp [h2]; field_simp
      have hH2 : H = Projectivization.mk ℂ (pl u) (pl_ne u) := by
        conv_lhs => rw [← H.mk_rep]
        rw [Projectivization.mk_eq_mk_iff' ℂ]
        exact ⟨H.rep 0, hpl.symm⟩
      rw [hH2, mem_mk] at hH
      obtain ⟨i, hi⟩ := (tangent_pl u).1 hH.2
      have hrn : r i ≠ 0 := fun e => val_ne i (by rw [← hr, e]; norm_num)
      have : (u / r i) ^ 3 = 1 := by rw [div_pow, hi, hr, div_self (val_ne i)]
      obtain ⟨j, hj, hj2⟩ := hw.eq_pow_of_pow_eq_one this
      refine ⟨(i, ⟨j, hj⟩), ?_⟩
      have : r i * w ^ j = u := by rw [hj2]; field_simp
      rw [hH2]
      simp only [g, this]
    · rintro ⟨x, rfl⟩
      rw [mem_mk]
      exact ⟨(contains_iff _).2 (by simp [pl]), (tangent_pl _).2 ⟨x.1, hcube x⟩⟩
  rw [hrange, Set.ncard_range_of_injective hg]
  simp
end OMA.S_mo_440300

open OMA.S_mo_440300 in
theorem OMA.solution : type_of% @OMA.S_mo_440300.main := by
  exact ⟨koszul, by rw [koszul, count]; simp [Fin.prod_univ_three]; norm_num, count⟩
