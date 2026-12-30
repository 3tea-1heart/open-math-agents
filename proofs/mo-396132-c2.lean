import OMAStatements.S_mo_396132_c2

namespace OMA.P_mo_396132_c2

open LaurentPolynomial OMA.S_mo_396132_c2

universe u

section ring
variable {R : Type u} [CommRing R]

theorem norm_mul {f g : R[T;T⁻¹]} (hf : IsNorm f) (hg : IsNorm g) : IsNorm (f * g) := by
  obtain ⟨p, rfl⟩ := hf
  obtain ⟨q, rfl⟩ := hg
  exact ⟨p * q, by rw [map_mul]; ring⟩

theorem inv_inv (f : R[T;T⁻¹]) : invert (invert f) = f := involutive_invert f

theorem norm_inv (p : R[T;T⁻¹]) : invert (p * invert p) = p * invert p := by
  rw [map_mul, inv_inv, mul_comm]

theorem coeff_CT (r : R) (m z : ℤ) : (C r * T m).coeff z = if m = z then r else 0 := by
  rw [← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]

theorem sym_inv (n : ℕ) (a : ℕ → R) : invert (sym n a) = sym n a := by
  simp only [sym, map_add, map_sum, map_mul, invert_C, invert_T, neg_neg]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by rw [add_comm (T (-(j : ℤ)))]

theorem sym_coeff (n : ℕ) (a : ℕ → R) (j : ℕ) :
    (sym n a).coeff (j : ℤ) = if j ≤ n then a j else 0 := by
  simp only [sym, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_sum, Finsupp.add_apply,
    Finsupp.finsetSum_apply, mul_add, coeff_CT, C_apply]
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [Finset.sum_eq_zero]
    · simp
    · intro x hx
      have := (Finset.mem_Icc.1 hx).1
      rw [if_neg (by omega), if_neg (by omega), add_zero]
  · rw [if_neg (by omega), zero_add]
    have : ∀ x ∈ Finset.Icc 1 n, ((if (x : ℤ) = j then a x else 0) +
        (if -(x : ℤ) = j then a x else 0)) = if x = j then a x else 0 := by
      intro x hx
      rw [if_neg (show ¬ (-(x : ℤ) = j) by omega), add_zero]
      simp only [Nat.cast_inj]
    rw [Finset.sum_congr rfl this, Finset.sum_ite_eq']
    simp only [Finset.mem_Icc]
    congr 1
    exact propext ⟨fun h => h.2, fun h => ⟨hj, h⟩⟩

theorem ext_inv {f g : R[T;T⁻¹]} (hf : invert f = f) (hg : invert g = g)
    (h : ∀ j : ℕ, f.coeff (j : ℤ) = g.coeff (j : ℤ)) : f = g := by
  apply LaurentPolynomial.ext
  intro z
  rcases Int.natAbs_eq z with hz | hz
  · rw [hz]; exact h _
  · rw [← hf, ← hg, invert_apply, invert_apply]
    have : -z = (z.natAbs : ℤ) := by omega
    rw [this]; exact h _

theorem exists_sym (f : R[T;T⁻¹]) (hf : invert f = f) : ∃ n a, f = sym n a := by
  refine ⟨f.coeff.support.sup Int.natAbs, fun j => f.coeff (j : ℤ), ?_⟩
  refine ext_inv hf (sym_inv _ _) fun j => ?_
  rw [sym_coeff]
  split_ifs with h
  · rfl
  · by_contra h0
    exact h (Finset.le_sup (f := Int.natAbs) (Finsupp.mem_support_iff.2 h0))

theorem coeff_norm (c : ℕ → R) (n j : ℕ) :
    ((∑ i ∈ Finset.range (n + 1), C (c i) * T (i : ℤ)) *
      invert (∑ i ∈ Finset.range (n + 1), C (c i) * T (i : ℤ))).coeff (j : ℤ) =
    ∑ i ∈ Finset.range (n + 1 - j), c i * c (i + j) := by
  have h : ((∑ i ∈ Finset.range (n + 1), C (c i) * T (i : ℤ)) *
      invert (∑ i ∈ Finset.range (n + 1), C (c i) * T (i : ℤ)) : R[T;T⁻¹]) =
      ∑ k ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (n + 1),
        C (c k * c i) * T ((i : ℤ) - k) := by
    rw [map_sum, Finset.sum_mul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, invert_C, invert_T, map_mul, sub_eq_add_neg, T_add]
    ring
  rw [h]
  simp only [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, coeff_CT]
  have h2 : ∀ k ∈ Finset.range (n + 1), (∑ i ∈ Finset.range (n + 1),
      if (i : ℤ) - k = j then c k * c i else 0) =
      if k < n + 1 - j then c k * c (k + j) else 0 := by
    intro k hk
    have : ∀ i ∈ Finset.range (n + 1), (if (i : ℤ) - k = j then c k * c i else 0) =
        if i = k + j then c k * c i else 0 := by
      intro i _
      congr 1
      exact propext (by omega)
    rw [Finset.sum_congr rfl this, Finset.sum_ite_eq']
    congr 1
    rw [Finset.mem_range]
    exact propext (by omega)
  rw [Finset.sum_congr rfl h2, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext k
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

theorem norm_of_solvable (n : ℕ) (a : ℕ → R) (h : Solvable n a) : IsNorm (sym n a) := by
  obtain ⟨c, hc⟩ := h
  refine ⟨∑ i ∈ Finset.range (n + 1), C (c i) * T (i : ℤ), ?_⟩
  refine ext_inv (sym_inv _ _) (norm_inv _) fun j => ?_
  rw [coeff_norm, sym_coeff]
  split_ifs with hj
  · exact (hc j hj).symm
  · rw [show n + 1 - j = 0 by omega]; simp

theorem toLaurent_sum (Q : Polynomial R) (n : ℕ) (hn : Q.natDegree ≤ n) :
    Polynomial.toLaurent Q = ∑ i ∈ Finset.range (n + 1), C (Q.coeff i) * T (i : ℤ) := by
  conv_lhs => rw [Q.as_sum_range' (n + 1) (by omega)]
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => Polynomial.toLaurent_C_mul_T i _

theorem TT (n : ℤ) : (T n * T (-n) : R[T;T⁻¹]) = 1 := by
  rw [← T_add, add_neg_cancel, T_zero]

theorem solvable_of_norm [IsDomain R] (n : ℕ) (a : ℕ → R) (h : IsNorm (sym n a)) :
    Solvable n a := by
  obtain ⟨p, hp⟩ := h
  by_cases p0 : p = 0
  · refine ⟨fun _ => 0, fun j hj => ?_⟩
    have := sym_coeff n a j
    rw [hp, p0, if_pos hj] at this
    simpa using this
  obtain ⟨m, P, hP⟩ := p.exists_T_pow
  have P0 : P ≠ 0 := by
    rintro rfl
    rw [map_zero] at hP
    exact p0 ((isUnit_T (m : ℤ)).mul_left_eq_zero.1 hP.symm)
  set Q := P.reverse with hQ
  have Q0 : Q.coeff 0 ≠ 0 := by
    rw [hQ, Polynomial.coeff_zero_reverse]; exact Polynomial.leadingCoeff_ne_zero.2 P0
  have hQn : sym n a = Polynomial.toLaurent Q * invert (Polynomial.toLaurent Q) := by
    rw [hQ, toLaurent_reverse, hP, hp]
    simp only [map_mul, invert_T, inv_inv, neg_neg]
    linear_combination (-(p * invert p) * (T (P.natDegree : ℤ) * T (-(P.natDegree : ℤ)))) *
      TT (R := R) (m : ℤ) - (p * invert p) * TT (R := R) (P.natDegree : ℤ)
  have hd : Q.natDegree ≤ n := by
    by_contra hlt
    have h1 := sym_coeff n a Q.natDegree
    rw [if_neg hlt, hQn, toLaurent_sum Q _ le_rfl, coeff_norm,
      show Q.natDegree + 1 - Q.natDegree = 1 by omega] at h1
    simp only [Finset.range_one, Finset.sum_singleton, zero_add] at h1
    rcases mul_eq_zero.1 h1 with h2 | h2
    · exact Q0 h2
    · have : Q = 0 := Polynomial.leadingCoeff_eq_zero.1 h2
      rw [this] at Q0; simp at Q0
  refine ⟨Q.coeff, fun j hj => ?_⟩
  have h1 := sym_coeff n a j
  rw [if_pos hj, hQn, toLaurent_sum Q n hd, coeff_norm] at h1
  exact h1

theorem t_mem (n : ℕ) : (T (n : ℤ) + T (-(n : ℤ)) : R[T;T⁻¹]) ∈
    (Polynomial.aeval (R := R) (T 1 + T (-1) : R[T;T⁻¹])).range := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp only [Nat.cast_zero, neg_zero, T_zero]
      exact add_mem (one_mem _) (one_mem _)
    | 1 => exact ⟨Polynomial.X, by simp⟩
    | k + 2 =>
      have h1 := ih (k + 1) (by omega)
      have h0 := ih k (by omega)
      have hS := ih 1 (by omega)
      have := sub_mem (mul_mem hS h1) h0
      convert this using 1
      have e1 : (T ((k + 2 : ℕ) : ℤ) : R[T;T⁻¹]) = T 1 * T ((k + 1 : ℕ) : ℤ) := by
        rw [← T_add]; congr 1; push_cast; ring
      have e2 : (T (-((k + 2 : ℕ) : ℤ)) : R[T;T⁻¹]) = T (-1) * T (-((k + 1 : ℕ) : ℤ)) := by
        rw [← T_add]; congr 1; push_cast; ring
      have e3 : (T (k : ℤ) : R[T;T⁻¹]) = T (-1) * T ((k + 1 : ℕ) : ℤ) := by
        rw [← T_add]; congr 1; push_cast; ring
      have e4 : (T (-(k : ℤ)) : R[T;T⁻¹]) = T 1 * T (-((k + 1 : ℕ) : ℤ)) := by
        rw [← T_add]; congr 1; push_cast; ring
      rw [e1, e2, e3, e4]
      simp only [Nat.cast_one]
      ring

theorem sym_mem (n : ℕ) (a : ℕ → R) : ∃ g : Polynomial R,
    Polynomial.aeval (R := R) (T 1 + T (-1) : R[T;T⁻¹]) g = sym n a := by
  have : sym n a ∈ (Polynomial.aeval (R := R) (T 1 + T (-1) : R[T;T⁻¹])).range := by
    have hC : ∀ r : R, (C r : R[T;T⁻¹]) ∈
        (Polynomial.aeval (R := R) (T 1 + T (-1) : R[T;T⁻¹])).range :=
      fun r => ⟨Polynomial.C r, Polynomial.aeval_C _ r⟩
    exact add_mem (hC _) (sum_mem fun j _ => mul_mem (hC _) (t_mem j))
  exact this

end ring

section closed
variable {K : Type u} [Field K] [IsAlgClosed K]

theorem norm_C (u : K) : IsNorm (C u : K[T;T⁻¹]) := by
  obtain ⟨v, hv⟩ := IsAlgClosed.exists_pow_nat_eq u (n := 2) (by norm_num)
  exact ⟨C v, by rw [invert_C, ← map_mul, ← hv, sq]⟩

theorem norm_lin (s : K) : IsNorm (T 1 + T (-1) - C s : K[T;T⁻¹]) := by
  obtain ⟨r, hr⟩ : ∃ r : K, r ^ 2 - s * r + 1 = 0 := by
    have hd : (Polynomial.X ^ 2 - Polynomial.C s * Polynomial.X + 1 : Polynomial K).degree = 2 := by
      compute_degree!
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root
      (Polynomial.X ^ 2 - Polynomial.C s * Polynomial.X + 1 : Polynomial K) (by rw [hd]; decide)
    exact ⟨r, by simpa [Polynomial.IsRoot] using hr⟩
  have r0 : r ≠ 0 := by rintro rfl; simp at hr
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq (-r⁻¹) (n := 2) (by norm_num)
  have h1 : t ^ 2 * r = -1 := by rw [ht]; field_simp
  have h2 : t ^ 2 * (1 + r ^ 2) = -s := by
    linear_combination t ^ 2 * hr + s * h1
  have h1' : (C t ^ 2 * C r : K[T;T⁻¹]) = -1 := by
    rw [← map_pow, ← map_mul, h1]; simp
  have h2' : (C t ^ 2 * (1 + C r ^ 2) : K[T;T⁻¹]) = -C s := by
    rw [← map_pow, ← map_pow, ← map_one (C (R := K)), ← map_add, ← map_mul, h2, map_neg]
  refine ⟨C t * (T 1 - C r), ?_⟩
  simp only [map_mul, map_sub, invert_C, invert_T]
  linear_combination (T 1 + T (-1)) * h1' - h2' - C t ^ 2 * TT (R := K) 1

theorem norm_aeval (g : Polynomial K) :
    IsNorm (Polynomial.aeval (R := K) (T 1 + T (-1) : K[T;T⁻¹]) g) := by
  have hs := (IsAlgClosed.splits g).eq_prod_roots
  rw [hs, map_mul]
  refine norm_mul ?_ ?_
  · rw [Polynomial.aeval_C, ← C_eq_algebraMap]; exact norm_C _
  · induction g.roots using Multiset.induction_on with
    | empty => simpa using norm_C (1 : K)
    | cons s m ih =>
      rw [Multiset.map_cons, Multiset.prod_cons, map_mul]
      refine norm_mul ?_ ih
      rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, ← C_eq_algebraMap]
      exact norm_lin s

theorem norm_sym (n : ℕ) (a : ℕ → K) : IsNorm (sym n a) := by
  obtain ⟨g, hg⟩ := sym_mem n a
  rw [← hg]; exact norm_aeval g

end closed

section int

instance : UniqueFactorizationMonoid ℤ[T;T⁻¹] :=
  UniqueFactorizationMonoid.of_isLocalization
    (Submonoid.powers (Polynomial.X : Polynomial ℤ)) ℤ[T;T⁻¹]

theorem coeff_zero_pos (p : ℤ[T;T⁻¹]) (h : p * invert p ≠ 0) :
    0 < (p * invert p).coeff 0 := by
  obtain ⟨n, a, hf⟩ := exists_sym _ (norm_inv p)
  obtain ⟨c, hc⟩ := solvable_of_norm n a ⟨p, hf.symm⟩
  have h0 := sym_coeff n a 0
  rw [if_pos (Nat.zero_le _), ← hc 0 (Nat.zero_le _), ← hf] at h0
  simp only [Nat.cast_zero, add_zero, Nat.sub_zero] at h0
  rw [h0]
  refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg _) fun h1 => h ?_
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_self_nonneg (c i))).1 h1.symm
  rw [hf]
  refine ext_inv (sym_inv _ _) (map_zero _) fun j => ?_
  rw [sym_coeff]
  split_ifs with hj
  · rw [← hc j hj]
    rw [Finset.sum_eq_zero]
    · simp
    · intro i hi
      have := h2 i (by rw [Finset.mem_range] at *; omega)
      rw [mul_self_eq_zero.1 this, zero_mul]
  · simp

theorem mult_inv {q : ℤ[T;T⁻¹]} (hq : Associated (invert q) q) (p : ℤ[T;T⁻¹]) :
    multiplicity q (invert p) = multiplicity q p := by
  rw [multiplicity_eq_of_associated_left hq]
  exact multiplicity_map_eq (invert (R := ℤ))

theorem mult_norm_mul {q p g : ℤ[T;T⁻¹]} (hi : Irreducible q) (hq : Associated (invert q) q)
    (h : p * invert p * g ≠ 0) :
    multiplicity q (p * invert p * g) = 2 * multiplicity q p + multiplicity q g := by
  have hp : Prime q := hi.prime
  rw [multiplicity_mul hp (FiniteMultiplicity.of_prime_left hp h),
    multiplicity_mul hp (FiniteMultiplicity.of_prime_left hp (left_ne_zero_of_mul h)),
    mult_inv hq]
  ring

theorem assoc_norm (f : ℤ[T;T⁻¹]) : f ≠ 0 → Associated (invert f) f →
    (∀ q : ℤ[T;T⁻¹], Irreducible q → Associated (invert q) q → Even (multiplicity q f)) →
    ∃ p : ℤ[T;T⁻¹], Associated (p * invert p) f := by
  induction f using WellFounded.induction
    (wellFounded_dvdNotUnit (α := ℤ[T;T⁻¹])) with
  | _ f ih =>
  intro f0 hinv hev
  by_cases hu : IsUnit f
  · exact ⟨1, by simpa using (associated_one_iff_isUnit.2 hu).symm⟩
  obtain ⟨q, hq, hqf⟩ := WfDvdMonoid.exists_irreducible_factor hu f0
  have hq' : Irreducible (invert q) := (MulEquiv.irreducible_iff (invert (R := ℤ))).2 hq
  have key : q * invert q ∣ f := by
    by_cases has : Associated (invert q) q
    · have hfin := FiniteMultiplicity.of_prime_left hq.prime f0
      have h1 : multiplicity q f ≠ 0 := by
        intro h
        exact (multiplicity_eq_zero.1 h) hqf
      have h2 : 2 ≤ multiplicity q f := by
        obtain ⟨k, hk⟩ := hev q hq has
        omega
      have h3 : q ^ 2 ∣ f := pow_dvd_of_le_multiplicity h2
      rw [sq] at h3
      exact ((Associated.refl q).mul_mul has).dvd.trans h3
    · obtain ⟨g, hg⟩ := hqf
      have h1 : invert q ∣ f := by
        refine dvd_trans ?_ hinv.dvd
        rw [hg, map_mul]; exact dvd_mul_right _ _
      rw [hg] at h1 ⊢
      rcases hq'.prime.dvd_or_dvd h1 with h2 | h2
      · exact absurd (hq'.associated_of_dvd hq h2) has
      · exact mul_dvd_mul_left q h2
  obtain ⟨g, hg⟩ := key
  have g0 : g ≠ 0 := by rintro rfl; exact f0 (by rw [hg, mul_zero])
  have q0 : q * invert q ≠ 0 := mul_ne_zero hq.ne_zero hq'.ne_zero
  have hgi : Associated (invert g) g := by
    rw [hg, map_mul, norm_inv] at hinv
    exact Associated.of_mul_left hinv (Associated.refl _) q0
  obtain ⟨p, hp⟩ := ih g ⟨g0, q * invert q, fun h => hq.not_isUnit (isUnit_of_mul_isUnit_left h),
    by rw [hg, mul_comm]⟩ g0 hgi (by
      intro r hr hra
      have := hev r hr hra
      rw [hg, mult_norm_mul hr hra (by rw [← hg]; exact f0)] at this
      exact (Nat.even_add.1 this).1 (even_two_mul _))
  refine ⟨q * p, ?_⟩
  rw [hg, map_mul, show q * p * (invert q * invert p) = q * invert q * (p * invert p) by ring]
  exact (Associated.refl _).mul_mul hp

theorem unit_inv (u : ℤ[T;T⁻¹]) (hu : IsUnit u) (hi : invert u = u) : u = 1 ∨ u = -1 := by
  obtain ⟨v, hv⟩ := hu.exists_right_inv
  obtain ⟨m, P, hP⟩ := u.exists_T_pow
  obtain ⟨n, Q, hQ⟩ := v.exists_T_pow
  have h1 : P * Q = Polynomial.X ^ (m + n) := by
    apply Polynomial.toLaurent_injective
    rw [map_mul, hP, hQ, Polynomial.toLaurent_X_pow, Nat.cast_add, T_add]
    linear_combination (T (m : ℤ) * T (n : ℤ)) * hv
  obtain ⟨k, -, w, hw⟩ := (dvd_prime_pow Polynomial.prime_X (m + n)).1 (Dvd.intro _ h1)
  obtain ⟨e, he, hwe⟩ := Polynomial.isUnit_iff.1 w.isUnit
  have h2 : ∃ e : ℤ, (e = 1 ∨ e = -1) ∧ u = C e * T ((k : ℤ) - m) := by
    obtain ⟨e', he'⟩ := he.exists_right_inv
    refine ⟨e', ?_, ?_⟩
    · exact Int.isUnit_iff.1 (IsUnit.of_mul_eq_one e (by rw [mul_comm]; exact he'))
    · have h3 : Polynomial.toLaurent P * C e = T (k : ℤ) := by
        rw [← Polynomial.toLaurent_C, ← map_mul, hwe, hw, Polynomial.toLaurent_X_pow]
      have h4 : (C e * C e' : ℤ[T;T⁻¹]) = 1 := by rw [← map_mul, he', map_one]
      rw [hP] at h3
      rw [sub_eq_add_neg, T_add]
      linear_combination (C e' * T (-(m : ℤ))) * h3 - u * (C e * C e') * TT (R := ℤ) (m : ℤ)
        - u * h4
  obtain ⟨e, he, rfl⟩ := h2
  have h5 : (k : ℤ) - m = 0 := by
    have h6 := congrArg (fun f : ℤ[T;T⁻¹] => f.coeff ((k : ℤ) - m)) hi
    simp only [invert_apply, coeff_CT, if_true] at h6
    by_contra h7
    rw [if_neg (by omega)] at h6
    omega
  rw [h5]
  rcases he with rfl | rfl <;> simp

theorem int_iff (f : ℤ[T;T⁻¹]) (hf : invert f = f) : IsNorm f ↔ IntCondition f := by
  constructor
  · rintro ⟨p, rfl⟩
    by_cases h0 : p * invert p = 0
    · exact Or.inl h0
    refine Or.inr ⟨coeff_zero_pos p h0, fun q hq ha => ?_⟩
    have := mult_norm_mul (g := 1) hq ha (by rwa [mul_one])
    rw [mul_one] at this
    rw [this, multiplicity_eq_zero.2 (fun h => hq.not_isUnit (isUnit_of_dvd_one h)), add_zero]
    exact even_two_mul _
  · rintro (rfl | ⟨hpos, hev⟩)
    · exact ⟨0, by simp⟩
    have f0 : f ≠ 0 := by rintro rfl; simp at hpos
    obtain ⟨p, w, hw⟩ := assoc_norm f f0 (by rw [hf]) hev
    have hp0 : p * invert p ≠ 0 := by
      intro h; rw [h, zero_mul] at hw; exact f0 hw.symm
    have hwi : invert (w : ℤ[T;T⁻¹]) = w := by
      have h1 := hf
      rw [← hw, map_mul, norm_inv] at h1
      exact mul_left_cancel₀ hp0 h1
    rcases unit_inv w w.isUnit hwi with h | h
    · exact ⟨p, by rw [← hw, h, mul_one]⟩
    · exfalso
      have h1 := coeff_zero_pos p hp0
      rw [← hw, h, mul_neg, mul_one, AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply] at hpos
      omega

end int

end OMA.P_mo_396132_c2

open OMA.P_mo_396132_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_396132_c2.main := by
  refine ⟨fun K _ _ => ⟨fun f hf => ?_, fun n a => solvable_of_norm n a (norm_sym n a)⟩,
    int_iff, fun n a => ?_⟩
  · obtain ⟨n, a, rfl⟩ := exists_sym f hf
    exact norm_sym n a
  · rw [← int_iff _ (sym_inv n a)]
    exact ⟨norm_of_solvable n a, solvable_of_norm n a⟩
