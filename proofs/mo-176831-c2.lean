import OMAStatements.S_mo_176831_c2

namespace OMA.P_mo_176831_c2
open Polynomial OMA.S_mo_176831_c2 IntermediateField

lemma pow_gcd {t x y : ℚ} (ht : 0 < t) (hx : 0 < x) (hy : 0 < y) {p q L : ℕ}
    (h1 : t ^ p = x ^ L) (h2 : t ^ q = y ^ L) :
    ∃ z : ℚ, 0 < z ∧ t ^ (Nat.gcd p q) = z ^ L := by
  refine ⟨x ^ (Nat.gcdA p q) * y ^ (Nat.gcdB p q), by positivity, ?_⟩
  have h := Nat.gcd_eq_gcd_ab p q
  have e1 : ∀ (w : ℚ) (k : ℤ), (w ^ L) ^ k = (w ^ k) ^ L := by
    intro w k
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm]
  rw [← zpow_natCast t, h, zpow_add₀ ht.ne', zpow_mul, zpow_mul, zpow_natCast, zpow_natCast,
    h1, h2, mul_pow, e1, e1]

lemma exists_greatest {n : ℕ} (hn : 0 < n) (a : ℚ) : ∃ m, IsGreatest (powerDivisors n a) m := by
  have hb : BddAbove (powerDivisors n a) := ⟨n, fun k hk => Nat.le_of_dvd hn hk.1⟩
  have hne : (powerDivisors n a).Nonempty := ⟨1, one_dvd _, |a|, by simp⟩
  exact ⟨sSup (powerDivisors n a), Nat.sSup_mem hne hb, fun k hk => le_csSup hb hk⟩

lemma exists_pos_base {n m : ℕ} {a : ℚ} (hn : 0 < n) (ha : a ≠ 0) (hm : m ∈ powerDivisors n a) :
    0 < m ∧ ∃ b : ℚ, 0 < b ∧ |a| = b ^ m := by
  obtain ⟨hmn, b, hb⟩ := hm
  have hm0 : 0 < m := Nat.pos_of_dvd_of_pos hmn hn
  refine ⟨hm0, |b|, ?_, ?_⟩
  · rw [abs_pos]
    rintro rfl
    rw [zero_pow hm0.ne'] at hb
    exact ha (abs_eq_zero.mp hb)
  · rw [← abs_pow, ← hb, abs_abs]

lemma key {n m : ℕ} {a : ℚ} (hn : 0 < n) (ha : a ≠ 0) (hm : IsGreatest (powerDivisors n a) m)
    {d : ℕ} {c : ℚ} (hc : 0 < c) (h : |a| ^ d = c ^ n) : n / m ∣ d := by
  obtain ⟨hm0, b, hb0, hb⟩ := exists_pos_base hn ha hm.1
  have hmn := hm.1.1
  have h1 : |a| ^ (n / m) = b ^ n := by
    rw [hb, ← pow_mul, Nat.mul_div_cancel' hmn]
  have hs : 0 < n / m := Nat.div_pos (Nat.le_of_dvd hn hmn) hm0
  obtain ⟨z, hz, h2⟩ := pow_gcd (abs_pos.mpr ha) hb0 hc h1 h
  set g := Nat.gcd (n / m) d with hg
  have hg0 : 0 < g := Nat.gcd_pos_of_pos_left _ hs
  have hgs : g ∣ n / m := Nat.gcd_dvd_left _ _
  have hgn : g ∣ n := hgs.trans (Nat.div_dvd_of_dvd hmn)
  have h3 : |a| = z ^ (n / g) := by
    apply (pow_left_inj₀ (abs_nonneg a) (by positivity) hg0.ne').mp
    rw [h2, ← pow_mul, Nat.div_mul_cancel hgn]
  have h4 : n / g ≤ m := hm.2 ⟨Nat.div_dvd_of_dvd hgn, z, h3⟩
  have h5 : n / m ≤ g := by
    apply Nat.div_le_of_le_mul
    calc n = n / g * g := (Nat.div_mul_cancel hgn).symm
      _ ≤ m * g := Nat.mul_le_mul_right _ h4
  have h6 : g = n / m := le_antisymm (Nat.le_of_dvd hs hgs) h5
  rw [← h6]
  exact Nat.gcd_dvd_right _ _

lemma coeff_zero_pow {K : Type*} [Field K] [Algebra K ℂ] {P : K[X]} (hP : P.Monic) {n : ℕ} {A : ℂ}
    (h : ∀ z : ℂ, aeval z P = 0 → z ^ n = A) :
    (algebraMap K ℂ (P.coeff 0)) ^ n = ((-1) ^ P.natDegree) ^ n * A ^ P.natDegree := by
  have hs : (P.map (algebraMap K ℂ)).Splits := IsAlgClosed.splits _
  have h0 := hs.coeff_zero_eq_prod_roots_of_monic (hP.map _)
  rw [coeff_map, natDegree_map] at h0
  have h2 : ∀ R : Multiset ℂ, R.prod ^ n = (R.map (fun x => x ^ n)).prod := by
    intro R
    rw [Multiset.prod_map_pow, Multiset.map_id']
  rw [h0, mul_pow, h2]
  congr 1
  have h1 : (P.map (algebraMap K ℂ)).roots.map (fun x => x ^ n)
      = (P.map (algebraMap K ℂ)).roots.map (fun _ => A) := by
    apply Multiset.map_congr rfl
    intro x hx
    apply h
    have := (mem_roots'.mp hx).2
    rwa [IsRoot.def, eval_map_algebraMap] at this
  rw [h1, Multiset.map_const', Multiset.prod_replicate, ← hs.natDegree_eq_card_roots,
    natDegree_map]

lemma dvd_natDegree {n m : ℕ} {a : ℚ} (hn : 0 < n) (ha : a ≠ 0)
    (hm : IsGreatest (powerDivisors n a) m) {f : ℚ[X]} (hf0 : f ≠ 0) (hf : f ∣ X ^ n - C a) :
    n / m ∣ f.natDegree := by
  have hmon : (normalize f).Monic := monic_normalize hf0
  have hdeg : (normalize f).natDegree = f.natDegree :=
    natDegree_eq_of_degree_eq (degree_normalize)
  have hdv : normalize f ∣ X ^ n - C a := normalize_dvd_iff.mpr hf
  have h := coeff_zero_pow (n := n) (A := (a : ℂ)) hmon (by
    intro z hz
    have := aeval_eq_zero_of_dvd_aeval_eq_zero hdv hz
    simp only [map_sub, map_pow, aeval_X, aeval_C] at this
    simpa using sub_eq_zero.mp this)
  rw [hdeg] at h
  have h' : ((normalize f).coeff 0) ^ n = ((-1) ^ f.natDegree) ^ n * a ^ f.natDegree := by
    have h2 : (algebraMap ℚ ℂ ((normalize f).coeff 0)) = (((normalize f).coeff 0 : ℚ) : ℂ) := rfl
    rw [h2] at h
    exact_mod_cast h
  have h3 : |a| ^ f.natDegree = |(normalize f).coeff 0| ^ n := by
    rw [← abs_pow, ← abs_pow, h', abs_mul]
    simp
  refine key hn ha hm (c := |(normalize f).coeff 0|) ?_ h3
  rcases (abs_nonneg ((normalize f).coeff 0)).lt_or_eq with h4 | h4
  · exact h4
  · rw [← h4, zero_pow hn.ne'] at h3
    exact absurd h3 (pow_ne_zero _ (abs_ne_zero.mpr ha))

lemma sq_rational (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K] [IsAbelianGalois ℚ K]
    {x : ℝ} (hx : (x : ℂ) ∈ K) {n : ℕ} (hn : 0 < n) {A : ℚ} (h : x ^ n = A) :
    ∃ c : ℚ, x ^ 2 = c := by
  let τ : K ≃ₐ[ℚ] K := (Complex.conjAe.restrictScalars ℚ).restrictNormal K
  have hτ : ∀ k : K, ((τ k : K) : ℂ) = (starRingEnd ℂ) (k : ℂ) := fun k =>
    AlgEquiv.restrictNormal_commutes (Complex.conjAe.restrictScalars ℚ) K k
  let y : K := ⟨(x : ℂ), hx⟩
  have hy : τ y = y := by
    apply Subtype.ext
    rw [hτ]
    exact Complex.conj_ofReal x
  have hyn : y ^ n = algebraMap ℚ K A := by
    apply Subtype.ext
    have : ((x : ℂ)) ^ n = (A : ℂ) := by exact_mod_cast congrArg (fun t : ℝ => (t : ℂ)) h
    simpa [y] using this
  have hfix : ∀ σ : K ≃ₐ[ℚ] K, σ (y ^ 2) = y ^ 2 := by
    intro σ
    have h1 : τ (σ y) = σ y := by
      have : τ * σ = σ * τ := mul_comm' τ σ
      have h2 := congrArg (fun ρ : K ≃ₐ[ℚ] K => ρ y) this
      simp only [AlgEquiv.mul_apply] at h2
      rw [h2, hy]
    have h2 : (starRingEnd ℂ) ((σ y : K) : ℂ) = ((σ y : K) : ℂ) := by rw [← hτ, h1]
    obtain ⟨r, hr⟩ := Complex.conj_eq_iff_real.mp h2
    have h3 : (σ y) ^ n = y ^ n := by rw [← map_pow, hyn, AlgEquiv.commutes]
    have h4 : (r : ℂ) ^ n = (x : ℂ) ^ n := by
      rw [← hr]
      exact congrArg (fun t : K => (t : ℂ)) h3
    have h5 : r ^ n = x ^ n := by exact_mod_cast h4
    have h6 : |r| = |x| := by
      apply (pow_left_inj₀ (abs_nonneg r) (abs_nonneg x) hn.ne').mp
      rw [← abs_pow, ← abs_pow, h5]
    have h7 : r ^ 2 = x ^ 2 := sq_eq_sq_iff_abs_eq_abs _ _ |>.mpr h6
    rw [map_pow]
    apply Subtype.ext
    change ((σ y : K) : ℂ) ^ 2 = (x : ℂ) ^ 2
    rw [hr]
    exact_mod_cast h7
  have := (IsGalois.mem_bot_iff_fixed (F := ℚ) (E := K) (y ^ 2)).mpr hfix
  obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp this
  refine ⟨c, ?_⟩
  have h8 : (c : ℂ) = (x : ℂ) ^ 2 := by
    have := congrArg (fun t : K => (t : ℂ)) hc
    simpa [y] using this
  exact_mod_cast h8.symm

lemma degree_over_cyclo (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    [IsAbelianGalois ℚ K] {n m : ℕ} {a : ℚ} (hn : 0 < n) (ha : a ≠ 0)
    (hm : IsGreatest (powerDivisors n a) m) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (2 * n)) (hζK : ζ ∈ K)
    {r : ℝ} (hr0 : 0 < r) (hr : r ^ n = |(a : ℝ)|) {β : ℂ} (hβ : β ^ n = a) :
    n / m ≤ 2 * (minpoly K β).natDegree := by
  have : NeZero (2 * n) := ⟨by omega⟩
  have hint : IsIntegral K β := by
    refine ⟨X ^ n - C (algebraMap ℚ K a), monic_X_pow_sub_C _ hn.ne', ?_⟩
    simp [hβ]
  set d := (minpoly K β).natDegree with hd
  have hd0 : 0 < d := minpoly.natDegree_pos hint
  have hdv : minpoly K β ∣ X ^ n - C (algebraMap ℚ K a) := by
    apply minpoly.dvd
    simp [hβ]
  have h1 := coeff_zero_pow (n := n) (A := (a : ℂ)) (minpoly.monic hint) (by
    intro z hz
    have := aeval_eq_zero_of_dvd_aeval_eq_zero hdv hz
    simp only [map_sub, map_pow, aeval_X, aeval_C] at this
    simpa using sub_eq_zero.mp this)
  rw [← hd] at h1
  set q : K := (minpoly K β).coeff 0 with hq
  have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
  have hr2 : ((r : ℂ) ^ n) ^ 2 = (a : ℂ) ^ 2 := by
    have : (r ^ n) ^ 2 = (a : ℝ) ^ 2 := by rw [hr, sq_abs]
    exact_mod_cast congrArg (fun t : ℝ => (t : ℂ)) this
  have h2 : ((q : ℂ)) ^ (2 * n) = ((r : ℂ) ^ d) ^ (2 * n) := by
    calc ((q : ℂ)) ^ (2 * n) = ((q : ℂ) ^ n) ^ 2 := by rw [← pow_mul, mul_comm]
      _ = (((-1) ^ d) ^ n * (a : ℂ) ^ d) ^ 2 := by rw [← h1]; rfl
      _ = ((a : ℂ) ^ 2) ^ d := by
        have h9 : (((-1 : ℂ) ^ d) ^ n) ^ 2 = 1 := by
          rw [← pow_mul (-1 : ℂ) d n]
          rcases neg_one_pow_eq_or ℂ (d * n) with h | h <;> rw [h] <;> norm_num
        rw [mul_pow, h9, one_mul]; ring
      _ = ((r : ℂ) ^ d) ^ (2 * n) := by rw [← hr2]; ring
  have h3 : ((q : ℂ) / (r : ℂ) ^ d) ^ (2 * n) = 1 := by
    rw [div_pow, h2, div_self (by positivity)]
  obtain ⟨i, -, hi⟩ := hζ.eq_pow_of_pow_eq_one h3
  have hζ0 : ζ ≠ 0 := hζ.ne_zero (by omega)
  have h4 : (((r ^ d : ℝ)) : ℂ) = (q : ℂ) / ζ ^ i := by
    rw [hi]
    have hq0 : (q : ℂ) ≠ 0 := by
      intro h0
      rw [h0, zero_pow (by omega)] at h2
      exact pow_ne_zero _ (pow_ne_zero _ hrC) h2.symm
    push_cast
    field_simp
  have h5 : (((r ^ d : ℝ)) : ℂ) ∈ K := by
    rw [h4]
    exact K.div_mem q.2 (K.pow_mem hζK i)
  obtain ⟨c, hc⟩ := sq_rational K h5 hn (A := |a| ^ d) (by
    push_cast
    rw [← hr]; ring)
  have hc0 : 0 < c := by
    have : (0 : ℝ) < c := by rw [← hc]; positivity
    exact_mod_cast this
  have h6 : |a| ^ (2 * d) = c ^ n := by
    have : |(a : ℝ)| ^ (2 * d) = (c : ℝ) ^ n := by rw [← hc, ← hr]; ring
    exact_mod_cast this
  exact Nat.le_of_dvd (by omega) (key hn ha hm hc0 h6)

lemma finrank_root {M : ℕ} (hM : 0 < M) {ω : ℂ} (hω : IsPrimitiveRoot ω M) {b : ℚ} (hb : b ≠ 0) :
    Module.finrank ℚ ℚ⟮(b : ℂ) * ω⟯ = Nat.totient M := by
  have h1 : ℚ⟮(b : ℂ) * ω⟯ = ℚ⟮ω⟯ := by
    apply le_antisymm
    · rw [adjoin_simple_le_iff]
      exact mul_mem (IntermediateField.algebraMap_mem _ b) (mem_adjoin_simple_self ℚ ω)
    · rw [adjoin_simple_le_iff]
      have h2 : ω = ((b⁻¹ : ℚ) : ℂ) * ((b : ℂ) * ω) := by
        have : (b : ℂ) ≠ 0 := by exact_mod_cast hb
        push_cast
        field_simp
      have h3 : ((b⁻¹ : ℚ) : ℂ) * ((b : ℂ) * ω) ∈ ℚ⟮(b : ℂ) * ω⟯ :=
        mul_mem (IntermediateField.algebraMap_mem _ (b⁻¹)) (mem_adjoin_simple_self ℚ _)
      rwa [← h2] at h3
  rw [h1, adjoin.finrank (hω.isIntegral hM).tower_top, ← cyclotomic_eq_minpoly_rat hω hM,
    natDegree_cyclotomic]

lemma big_factor {n m : ℕ} {a : ℚ} (hn : 0 < n) (ha : a ≠ 0)
    (hm : IsGreatest (powerDivisors n a) m) :
    ∃ f : ℚ[X], Irreducible f ∧ f ∣ X ^ n - C a ∧ n / m * Nat.totient m ≤ 2 * f.natDegree ∧
      (a < 0 → n / m * Nat.totient (2 * m) ≤ 2 * f.natDegree) := by
  obtain ⟨hm0, b, hb0, hb⟩ := exists_pos_base hn ha hm.1
  have hmn := hm.1.1
  set s := n / m with hs
  have hsm : s * m = n := Nat.div_mul_cancel hmn
  have hs0 : 0 < s := Nat.pos_of_mul_pos_right (by rw [hsm]; exact hn)
  have : NeZero (2 * n) := ⟨by omega⟩
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / ((2 * n : ℕ) : ℂ)) with hζd
  have hζ : IsPrimitiveRoot ζ (2 * n) := Complex.isPrimitiveRoot_exp _ (by omega)
  have habs : (0 : ℝ) < |(a : ℝ)| := by
    rw [abs_pos]; exact_mod_cast ha
  obtain ⟨r, hr0, hr⟩ : ∃ r : ℝ, 0 < r ∧ r ^ n = |(a : ℝ)| :=
    ⟨|(a : ℝ)| ^ ((n : ℝ)⁻¹), Real.rpow_pos_of_pos habs _,
      Real.rpow_inv_natCast_pow habs.le hn.ne'⟩
  have hrs : r ^ s = b := by
    apply (pow_left_inj₀ (by positivity) (by exact_mod_cast hb0.le) hm0.ne').mp
    rw [← pow_mul, hsm, hr]
    exact_mod_cast hb
  have hrsC : (r : ℂ) ^ s = (b : ℂ) := by
    exact_mod_cast congrArg (fun t : ℝ => (t : ℂ)) hrs
  -- the root and the order of its `s`-th power
  obtain ⟨e, M, hM0, hmM, hmM2, hprim, hroot⟩ : ∃ e M : ℕ, 0 < M ∧ m ∣ M ∧ (a < 0 → 2 * m ∣ M) ∧
      IsPrimitiveRoot ((ζ ^ e) ^ s) M ∧ ((r : ℂ) * ζ ^ e) ^ n = a := by
    have hrC : (r : ℂ) ^ n = ((|(a : ℝ)| : ℝ) : ℂ) := by
      exact_mod_cast congrArg (fun t : ℝ => (t : ℂ)) hr
    rcases lt_or_gt_of_ne ha with h | h
    · refine ⟨1, 2 * m, by omega, ⟨2, by ring⟩, fun _ => dvd_rfl, ?_, ?_⟩
      · rw [pow_one]
        exact hζ.pow (by omega) (by rw [← hsm]; ring)
      · have h2 : ζ ^ n = -1 :=
          (hζ.pow (by omega) (by ring : 2 * n = n * 2)).eq_neg_one_of_two_right
        rw [pow_one, mul_pow, h2, hrC, abs_of_neg (by exact_mod_cast h)]
        push_cast; ring
    · refine ⟨2, m, hm0, dvd_rfl, fun h9 => absurd h (not_lt.mpr h9.le), ?_, ?_⟩
      · rw [← pow_mul]
        exact hζ.pow (by omega) (by rw [← hsm]; ring)
      · rw [mul_pow, ← pow_mul, hζ.pow_eq_one, hrC, abs_of_pos (by exact_mod_cast h)]
        push_cast; ring
  set β : ℂ := (r : ℂ) * ζ ^ e with hβ
  have hint : IsIntegral ℚ β := by
    refine ⟨X ^ n - C a, monic_X_pow_sub_C _ hn.ne', ?_⟩
    simp [hroot]
  refine ⟨minpoly ℚ β, minpoly.irreducible hint, ?_, ?_⟩
  · apply minpoly.dvd
    simp [hroot]
  have hβs : β ^ s = (b : ℂ) * (ζ ^ e) ^ s := by rw [hβ, mul_pow, hrsC]
  let K : IntermediateField ℚ ℂ := ℚ⟮ζ⟯
  let E : IntermediateField ℚ ℂ := ℚ⟮β ^ s⟯
  have hζK : ζ ∈ K := mem_adjoin_simple_self ℚ ζ
  have hcyc : IsCyclotomicExtension {2 * n} ℚ K :=
    (IntermediateField.isCyclotomicExtension_singleton_iff_eq_adjoin _ _ _ _ hζ).mpr rfl
  have : FiniteDimensional ℚ K := IsCyclotomicExtension.finiteDimensional {2 * n} ℚ K
  have : IsAbelianGalois ℚ K := IsCyclotomicExtension.isAbelianGalois {2 * n} ℚ K
  have hEK : E ≤ K := by
    rw [adjoin_simple_le_iff, hβs]
    exact mul_mem (IntermediateField.algebraMap_mem _ b) (pow_mem (pow_mem hζK _) _)
  have hE : Module.finrank ℚ E = Nat.totient M := by
    change Module.finrank ℚ ℚ⟮β ^ s⟯ = _
    rw [hβs]
    exact finrank_root hM0 hprim hb0.ne'
  have h1 := degree_over_cyclo K hn ha hm hζ hζK hr0 hr hroot
  have hintE : IsIntegral E β := hint.tower_top
  have h2 : (minpoly K β).natDegree ≤ (minpoly E β).natDegree := by
    let φ : E →+* K := (IntermediateField.inclusion hEK).toRingHom
    have h3 : minpoly K β ∣ (minpoly E β).map φ := by
      apply minpoly.dvd
      rw [aeval_def, eval₂_map]
      exact minpoly.aeval E β
    have h4 := natDegree_le_of_dvd h3 ((minpoly.monic hintE).map φ).ne_zero
    rwa [natDegree_map] at h4
  have h5 : (minpoly ℚ β).natDegree = Nat.totient M * (minpoly E β).natDegree := by
    rw [← adjoin.finrank hint, ← adjoin.finrank hintE, ← hE]
    have h6 : (E⟮β⟯).restrictScalars ℚ = ℚ⟮β⟯ := by
      refine (adjoin_simple_adjoin_simple ℚ (β ^ s) β).trans ?_
      apply le_antisymm
      · rw [adjoin_le_iff]
        rintro x (rfl | rfl)
        · exact pow_mem (mem_adjoin_simple_self ℚ β) s
        · exact mem_adjoin_simple_self ℚ _
      · rw [adjoin_simple_le_iff]
        exact subset_adjoin _ _ (by simp)
    rw [← h6]
    exact (Module.finrank_mul_finrank ℚ E E⟮β⟯).symm
  have h7 : ∀ l : ℕ, l ∣ M → s * Nat.totient l ≤ 2 * (minpoly ℚ β).natDegree := by
    intro l hl
    have h8 : Nat.totient l ≤ Nat.totient M :=
      Nat.le_of_dvd (Nat.totient_pos.mpr hM0) (Nat.totient_dvd_of_dvd hl)
    rw [h5]
    calc s * Nat.totient l ≤ (2 * (minpoly E β).natDegree) * Nat.totient M :=
          Nat.mul_le_mul (h1.trans (by omega)) h8
      _ = _ := by ring
  exact ⟨h7 m hmM, fun h => h7 _ (hmM2 h)⟩

lemma exact_of_dvd {n m : ℕ} {a : ℚ} (hn : 0 < n) (ha : a ≠ 0)
    (hm : IsGreatest (powerDivisors n a) m) {g : ℚ[X]} (hg : g ∣ X ^ n - C a)
    (hgd : g.natDegree = n / m) {f : ℚ[X]} (hf : Irreducible f) (hfg : f ∣ g) :
    f.natDegree = n / m := by
  have h0 : (X ^ n - C a : ℚ[X]) ≠ 0 := (monic_X_pow_sub_C _ hn.ne').ne_zero
  have hg0 : g ≠ 0 := ne_zero_of_dvd_ne_zero h0 hg
  apply le_antisymm
  · rw [← hgd]; exact natDegree_le_of_dvd hfg hg0
  · exact Nat.le_of_dvd hf.natDegree_pos (dvd_natDegree hn ha hm hf.ne_zero (hfg.trans hg))

lemma small_factor {n m : ℕ} {a : ℚ} (hn : 0 < n) (ha : a ≠ 0)
    (hm : IsGreatest (powerDivisors n a) m) (h : 0 < a ∨ Odd m) :
    ∃ f : ℚ[X], Irreducible f ∧ f ∣ X ^ n - C a ∧ f.natDegree = n / m := by
  obtain ⟨hm0, b, -, hb⟩ := exists_pos_base hn ha hm.1
  have hmn := hm.1.1
  have hsm : n / m * m = n := Nat.div_mul_cancel hmn
  have hs0 : 0 < n / m := Nat.div_pos (Nat.le_of_dvd hn hmn) hm0
  obtain ⟨c, hc⟩ : ∃ c : ℚ, a = c ^ m := by
    rcases lt_or_gt_of_ne ha with h' | h'
    · rcases h with h | h
      · exact absurd h (not_lt.mpr h'.le)
      · exact ⟨-b, by rw [h.neg_pow, ← hb, abs_of_neg h']; ring⟩
    · exact ⟨b, by rw [← hb, abs_of_pos h']⟩
  have hdv : (X ^ (n / m) - C c : ℚ[X]) ∣ X ^ n - C a := by
    have := sub_dvd_pow_sub_pow (X ^ (n / m) : ℚ[X]) (C c) m
    rwa [← pow_mul, hsm, ← C_pow, ← hc] at this
  have hdeg : (X ^ (n / m) - C c : ℚ[X]).natDegree = n / m := natDegree_X_pow_sub_C
  obtain ⟨f, hf, hfd⟩ := WfDvdMonoid.exists_irreducible_factor
    (a := (X ^ (n / m) - C c : ℚ[X]))
    (fun hu => by have := natDegree_eq_zero_of_isUnit hu; omega)
    (monic_X_pow_sub_C _ hs0.ne').ne_zero
  exact ⟨f, hf, hfd.trans hdv, exact_of_dvd hn ha hm hdv hdeg hf hfd⟩

lemma greatest_p {p k : ℕ} (hp : p.Prime) :
    IsGreatest (powerDivisors (k * p) ((p : ℚ) ^ p)) p := by
  have hp0 : (0 : ℚ) < p := by exact_mod_cast hp.pos
  refine ⟨⟨⟨k, by ring⟩, p, abs_of_pos (by positivity)⟩, ?_⟩
  rintro q ⟨-, b, hb⟩
  have : Fact p.Prime := ⟨hp⟩
  rw [abs_of_pos (by positivity)] at hb
  have h1 := congrArg (padicValRat p) hb
  rw [padicValRat.pow, padicValRat.pow, padicValRat.self hp.one_lt] at h1
  have h2 : (q : ℤ) ∣ p := ⟨padicValRat p b, by linarith⟩
  exact Nat.le_of_dvd hp.pos (by exact_mod_cast h2)

lemma sqrt_mem {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1) (K : IntermediateField ℚ ℂ) {ζ : K}
    (hζ : IsPrimitiveRoot ζ p) : ∃ g : K, g ^ 2 = (p : K) := by
  have hp2 : p ≠ 2 := by rintro rfl; omega
  have hch : ringChar (ZMod p) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hψ := AddChar.zmodChar_primitive_of_primitive_root p hζ
  let χ : MulChar (ZMod p) K := (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom K)
  have hq : χ.IsQuadratic := (quadraticChar_isQuadratic (ZMod p)).comp _
  have h1 : χ ≠ 1 := by
    obtain ⟨a, ha⟩ := quadraticChar_exists_neg_one' hch
    intro h
    have h2 := congrArg (fun x : MulChar (ZMod p) K => x (a : ZMod p)) h
    simp [χ, MulChar.ringHomComp_apply, ha] at h2
    norm_num at h2
  refine ⟨gaussSum χ _, (gaussSum_sq h1 hq hψ).trans ?_⟩
  have h3 : quadraticChar (ZMod p) (-1) = 1 := by
    rw [quadraticChar_neg_one hch, ZMod.card, ZMod.χ₄_nat_one_mod_four hp4]
  simp [χ, MulChar.ringHomComp_apply, h3, ZMod.card]

lemma deg_le {p t : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) (ht : 0 < t) {f : ℚ[X]}
    (hf : Irreducible f) (hd : f ∣ X ^ (2 * t * p) - C ((p : ℚ) ^ p)) :
    f.natDegree ≤ t * (p - 1) := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨β, hβ⟩ := IsAlgClosed.exists_aeval_eq_zero ℂ f
    (by rw [degree_eq_natDegree hf.ne_zero]; exact_mod_cast hf.natDegree_pos.ne')
  have hroot : β ^ (2 * t * p) = (p : ℂ) ^ p := by
    have := aeval_eq_zero_of_dvd_aeval_eq_zero hd hβ
    simp only [map_sub, map_pow, aeval_X, aeval_C] at this
    simpa using sub_eq_zero.mp this
  have hfd : f.natDegree = (minpoly ℚ β).natDegree := by
    rw [← minpoly.eq_of_irreducible hf hβ,
      natDegree_mul_C (inv_ne_zero (leadingCoeff_ne_zero.mpr hf.ne_zero))]
  have hint : IsIntegral ℚ β := ⟨X ^ (2 * t * p) - C ((p : ℚ) ^ p),
    monic_X_pow_sub_C _ (by have := hp.pos; positivity), by simp [hroot]⟩
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (p : ℂ)) with hζd
  have hζ : IsPrimitiveRoot ζ p := Complex.isPrimitiveRoot_exp _ hp.ne_zero
  let K : IntermediateField ℚ ℂ := ℚ⟮ζ⟯
  have hζK : ζ ∈ K := mem_adjoin_simple_self ℚ ζ
  have hζ' : IsPrimitiveRoot (⟨ζ, hζK⟩ : K) p :=
    IsPrimitiveRoot.of_map_of_injective (f := algebraMap K ℂ) hζ (algebraMap K ℂ).injective
  obtain ⟨g, hg⟩ := sqrt_mem hp4 K hζ'
  have hgC : ((g : K) : ℂ) ^ 2 = (p : ℂ) := by
    have := congrArg (fun x : K => (x : ℂ)) hg
    simpa using this
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have h1 : ((β ^ t) ^ 2 / (p : ℂ)) ^ p = 1 := by
    rw [div_pow, ← pow_mul, ← pow_mul, show t * (2 * p) = 2 * t * p by ring, hroot,
      div_self (pow_ne_zero _ hp0)]
  obtain ⟨i, -, hi⟩ := hζ.eq_pow_of_pow_eq_one h1
  have hγ : β ^ t ∈ K := by
    have h2 : (β ^ t) ^ 2 = ((g : ℂ) * ζ ^ (i * ((p + 1) / 2))) ^ 2 := by
      have h3 : i * ((p + 1) / 2) * 2 = p * i + i := by
        have : (p + 1) / 2 * 2 = p + 1 := by omega
        rw [mul_assoc, this]; ring
      rw [mul_pow, hgC, ← pow_mul ζ, h3, pow_add, pow_mul, hζ.pow_eq_one, one_pow, one_mul, hi]
      field_simp
    have h4 : (g : ℂ) * ζ ^ (i * ((p + 1) / 2)) ∈ K := mul_mem g.2 (pow_mem hζK _)
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h2 with h | h
    · rw [h]; exact h4
    · rw [h]; exact neg_mem h4
  have hK : Module.finrank ℚ K = p - 1 := by
    change Module.finrank ℚ ℚ⟮ζ⟯ = _
    rw [adjoin.finrank (hζ.isIntegral hp.pos).tower_top, ← cyclotomic_eq_minpoly_rat hζ hp.pos,
      natDegree_cyclotomic, Nat.totient_prime hp]
  have : FiniteDimensional ℚ K :=
    adjoin.finiteDimensional (hζ.isIntegral hp.pos).tower_top
  have hintK : IsIntegral K β := hint.tower_top
  have : FiniteDimensional K K⟮β⟯ := adjoin.finiteDimensional hintK
  have : FiniteDimensional ℚ K⟮β⟯ := FiniteDimensional.trans ℚ K K⟮β⟯
  have h5 : Module.finrank K K⟮β⟯ ≤ t := by
    rw [adjoin.finrank hintK]
    have h6 : minpoly K β ∣ X ^ t - C (⟨β ^ t, hγ⟩ : K) := by
      apply minpoly.dvd
      simp
    have := natDegree_le_of_dvd h6 (monic_X_pow_sub_C _ ht.ne').ne_zero
    rwa [natDegree_X_pow_sub_C] at this
  have h7 : ℚ⟮β⟯ ≤ (K⟮β⟯).restrictScalars ℚ := by
    rw [adjoin_simple_le_iff]
    exact mem_adjoin_simple_self K β
  have : FiniteDimensional ℚ ((K⟮β⟯).restrictScalars ℚ) := ‹FiniteDimensional ℚ K⟮β⟯›
  calc f.natDegree = Module.finrank ℚ ℚ⟮β⟯ := by rw [hfd, adjoin.finrank hint]
    _ ≤ Module.finrank ℚ ((K⟮β⟯).restrictScalars ℚ) :=
        Submodule.finrank_mono (s := Subalgebra.toSubmodule ℚ⟮β⟯.toSubalgebra)
          (t := Subalgebra.toSubmodule ((K⟮β⟯).restrictScalars ℚ).toSubalgebra) h7
    _ = Module.finrank ℚ K * Module.finrank K K⟮β⟯ := (Module.finrank_mul_finrank ℚ K K⟮β⟯).symm
    _ ≤ t * (p - 1) := by rw [hK, mul_comm]; exact Nat.mul_le_mul_right _ h5

lemma not_irr {n : ℕ} {a : ℚ} (hn : 0 < n) {g : ℚ[X]} (hg : g ∣ X ^ n - C a)
    (h0 : 0 < g.natDegree) (h1 : g.natDegree < n) : ¬ Irreducible (X ^ n - C a : ℚ[X]) := by
  intro hi
  rcases hi.dvd_iff.mp hg with h | h
  · have := natDegree_eq_zero_of_isUnit h; omega
  · have := natDegree_eq_of_degree_eq (degree_eq_degree_of_associated h)
    rw [natDegree_X_pow_sub_C] at this
    omega

end OMA.P_mo_176831_c2

open Polynomial OMA.S_mo_176831_c2 OMA.P_mo_176831_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_176831_c2.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hn a ha
    obtain ⟨m, hm⟩ := exists_greatest hn a
    refine ⟨m, hm, ?_, small_factor hn ha hm, ?_, ?_⟩
    · intro f hf hd
      have h := dvd_natDegree hn ha hm hf.ne_zero hd
      exact ⟨h, Nat.le_of_dvd hf.natDegree_pos h⟩
    · obtain ⟨f, hf, hd, h, -⟩ := big_factor hn ha hm
      refine ⟨f, hf, hd, ?_⟩
      have h' : ((n / m : ℕ) : ℝ) * (Nat.totient m : ℝ) ≤ 2 * (f.natDegree : ℝ) := by
        exact_mod_cast h
      linarith
    · intro h0 he
      obtain ⟨f, hf, hd, -, h⟩ := big_factor hn ha hm
      refine ⟨f, hf, hd, ?_⟩
      have h' := h h0
      rw [Nat.totient_two_mul_of_even he] at h'
      have h2 : n / m * (2 * Nat.totient m) = 2 * (n / m * Nat.totient m) := by ring
      omega
  · intro N
    obtain ⟨p, hp, hpN, hp4⟩ := Nat.exists_prime_gt_modEq_one (k := 4) N (by norm_num)
    have hp4' : p % 4 = 1 := hp4
    have hdiv : 2 * (N + 1) * p / p = 2 * (N + 1) := Nat.mul_div_cancel _ hp.pos
    refine ⟨2 * (N + 1) * p, by have := hp.pos; positivity, (p : ℚ) ^ p,
      pow_ne_zero _ (by exact_mod_cast hp.ne_zero), p, greatest_p hp, hpN.le,
      by rw [hdiv]; omega, ?_⟩
    intro f hf hd
    have h := deg_le hp hp4' (Nat.succ_pos N) hf hd
    rw [hdiv, Nat.totient_prime hp]
    have h' : (f.natDegree : ℝ) ≤ ((N + 1 : ℕ) : ℝ) * ((p - 1 : ℕ) : ℝ) := by exact_mod_cast h
    calc (f.natDegree : ℝ) ≤ _ := h'
      _ = _ := by push_cast; ring
  · rintro n hn a ha (⟨p, hp, ⟨k, rfl⟩, c, rfl⟩ | ⟨⟨k, rfl⟩, c, rfl⟩)
    · have hk : 0 < k := Nat.pos_of_mul_pos_left hn
      refine not_irr hn (g := X ^ k - C c) ?_ ?_ ?_
      · have := sub_dvd_pow_sub_pow (X ^ k : ℚ[X]) (C c) p
        rwa [← pow_mul, ← C_pow, mul_comm k p] at this
      · rw [natDegree_X_pow_sub_C]; exact hk
      · rw [natDegree_X_pow_sub_C]
        nlinarith [hp.two_le]
    · have hk : 0 < k := by omega
      have hdeg : (X ^ (2 * k) + C (2 * c) * X ^ k + C (2 * c ^ 2) : ℚ[X]).natDegree = 2 * k := by
        compute_degree!
        all_goals first | omega | simp [show ¬ 2 * k = k by omega, show ¬ k = 0 by omega]
      refine not_irr hn (g := X ^ (2 * k) + C (2 * c) * X ^ k + C (2 * c ^ 2)) ?_ ?_ ?_
      · refine ⟨X ^ (2 * k) - C (2 * c) * X ^ k + C (2 * c ^ 2), ?_⟩
        simp only [map_mul, map_pow, map_neg, show (C (4 : ℚ) : ℚ[X]) = 4 from rfl,
          show (C (2 : ℚ) : ℚ[X]) = 2 from rfl]
        ring
      · rw [hdeg]; omega
      · rw [hdeg]; omega
