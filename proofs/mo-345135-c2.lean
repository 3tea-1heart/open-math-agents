import OMAStatements.S_mo_345135_c2

namespace OMA.P_mo_345135_c2
open OMA.S_mo_345135_c2 MvPolynomial Module

lemma x_ne {n : ℕ} (i : Fin n) : (x i : K n) ≠ 0 := by
  unfold x
  intro h
  have := (IsFractionRing.injective (MvPolynomial (Fin n) ℂ) (K n)) (h.trans (map_zero _).symm)
  exact X_ne_zero i this

lemma mon_zero {n : ℕ} : (mon (0 : Fin n → ℤ) : K n) = 1 := by simp [mon]

lemma mon_add {n : ℕ} (k l : Fin n → ℤ) : (mon (k + l) : K n) = mon k * mon l := by
  simp only [mon, Pi.add_apply, zpow_add₀ (x_ne _), Finset.prod_mul_distrib]

lemma mon_ne {n : ℕ} (k : Fin n → ℤ) : (mon k : K n) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (x_ne i)

lemma mon_neg {n : ℕ} (k : Fin n → ℤ) : (mon (-k) : K n) = (mon k)⁻¹ := by
  simp only [mon, Pi.neg_apply, zpow_neg, Finset.prod_inv_distrib]

lemma mon_smul {n : ℕ} (c : ℤ) (k : Fin n → ℤ) : (mon (c • k) : K n) = mon k ^ c := by
  simp only [mon, Pi.smul_apply, smul_eq_mul, mul_comm c, zpow_mul, Finset.prod_zpow]

lemma mon_sum {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Fin n → ℤ) :
    (mon (∑ j ∈ s, f j) : K n) = ∏ j ∈ s, mon (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mon_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, mon_add, ih]

/-- exponent vector of a polynomial monomial -/
def ex {n : ℕ} (m : Fin n →₀ ℕ) : Fin n → ℤ := fun i => (m i : ℤ)

lemma alg_monomial {n : ℕ} (m : Fin n →₀ ℕ) (c : ℂ) :
    algebraMap (MvPolynomial (Fin n) ℂ) (K n) (monomial m c) = c • mon (ex m) := by
  have h1 : algebraMap (MvPolynomial (Fin n) ℂ) (K n) (C c) = algebraMap ℂ (K n) c := rfl
  have h2 : (mon (ex m) : K n) =
      ∏ i, algebraMap (MvPolynomial (Fin n) ℂ) (K n) (X i ^ m i) := by
    unfold mon ex x
    exact Finset.prod_congr rfl fun i _ => by rw [map_pow, zpow_natCast]
  rw [monomial_eq, map_mul, Algebra.smul_def, Finsupp.prod_fintype _ _ (fun i => pow_zero _),
    map_prod, h1, h2]

lemma alg_sum {n : ℕ} (p : MvPolynomial (Fin n) ℂ) (U : Finset (Fin n →₀ ℕ))
    (hU : p.support ⊆ U) :
    algebraMap (MvPolynomial (Fin n) ℂ) (K n) p = ∑ m ∈ U, coeff m p • mon (ex m) := by
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  simp only [alg_monomial]
  exact Finset.sum_subset hU fun m _ hm => by rw [notMem_support_iff.mp hm, zero_smul]

lemma act_x {n : ℕ} (a : Fin n → ℤ) (t : ℂˣ) (i : Fin n) :
    act a t (x i) = ((t ^ a i : ℂˣ) : ℂ) • x i := by
  have h1 : scale a t (X i) = C ((t ^ a i : ℂˣ) : ℂ) * X i := aeval_X _ i
  have h2 : act a t (x i) = algebraMap (MvPolynomial (Fin n) ℂ) (K n) (scale a t (X i)) :=
    IsFractionRing.fieldEquivOfAlgEquiv_algebraMap ℂ (K n) (K n) (scale a t) (X i)
  have h3 : ∀ c : ℂ, algebraMap (MvPolynomial (Fin n) ℂ) (K n) (C c) = algebraMap ℂ (K n) c :=
    fun _ => rfl
  rw [h2, h1, map_mul, h3, Algebra.smul_def, x]

lemma act_smul {n : ℕ} (a : Fin n → ℤ) (t : ℂˣ) (c : ℂ) (f : K n) :
    act a t (c • f) = c • act a t f := by
  rw [Algebra.smul_def, map_mul, AlgEquiv.commutes, ← Algebra.smul_def]

lemma units_zpow_sum {ι : Type*} (t : ℂˣ) (s : Finset ι) (f : ι → ℤ) :
    t ^ (∑ i ∈ s, f i) = ∏ i ∈ s, t ^ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, zpow_add, ih]

lemma act_mon {n : ℕ} (a : Fin n → ℤ) (t : ℂˣ) (k : Fin n → ℤ) :
    act a t (mon k) = ((t ^ (∑ i, a i * k i) : ℂˣ) : ℂ) • mon k := by
  simp only [mon, map_prod, map_zpow₀, act_x, Algebra.smul_def, mul_zpow,
    Finset.prod_mul_distrib]
  congr 1
  rw [units_zpow_sum, Units.coe_prod, map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [zpow_mul, Units.val_zpow_eq_zpow_val (t ^ a i), map_zpow₀]

lemma mon_mem_inv {n : ℕ} (a : Fin n → ℤ) (k : Fin n → ℤ) (hk : k ∈ lattice a) :
    mon k ∈ invariants a := by
  intro t
  have : ∑ i, a i * k i = 0 := hk
  rw [act_mon, this, zpow_zero, Units.val_one, one_smul]

lemma inv_le {n : ℕ} (a : Fin n → ℤ) (L : IntermediateField ℂ (K n))
    (hL : ∀ k ∈ lattice a, mon k ∈ L) : invariants a ≤ L := by
  classical
  intro f hf
  obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin n) ℂ) f
  set f : K n := algebraMap _ (K n) p / algebraMap _ (K n) q with hfdef
  have hq0 : algebraMap (MvPolynomial (Fin n) ℂ) (K n) q ≠ 0 := by
    simpa using nonZeroDivisors.ne_zero hq
  have hpq : algebraMap _ (K n) p = f * algebraMap _ (K n) q := by
    rw [hfdef, div_mul_cancel₀ _ hq0]
  let U := p.support ∪ q.support
  have hp := alg_sum p U Finset.subset_union_left
  have hq' := alg_sum q U Finset.subset_union_right
  let wt : (Fin n →₀ ℕ) → ℤ := fun m => ∑ i, a i * ex m i
  let P : ℤ → K n := fun w => ∑ m ∈ U with wt m = w, coeff m p • mon (ex m)
  let Q : ℤ → K n := fun w => ∑ m ∈ U with wt m = w, coeff m q • mon (ex m)
  have hP : ∑ w ∈ U.image wt, P w = algebraMap _ (K n) p := by
    rw [hp]; exact Finset.sum_fiberwise_of_maps_to (fun m hm => Finset.mem_image_of_mem wt hm) _
  have hQ : ∑ w ∈ U.image wt, Q w = algebraMap _ (K n) q := by
    rw [hq']; exact Finset.sum_fiberwise_of_maps_to (fun m hm => Finset.mem_image_of_mem wt hm) _
  let two : ℂˣ := Units.mk0 2 two_ne_zero
  have hact : ∀ (r : MvPolynomial (Fin n) ℂ) (w : ℤ),
      act a two (∑ m ∈ U with wt m = w, coeff m r • mon (ex m)) =
        ((two ^ w : ℂˣ) : ℂ) • ∑ m ∈ U with wt m = w, coeff m r • mon (ex m) := by
    intro r w
    rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [act_smul, act_mon, smul_comm]
    have : ∑ i, a i * ex m i = w := (Finset.mem_filter.mp hm).2
    rw [this]
  let V : ℤ → K n := fun w => P w - f * Q w
  have hV : ∀ w, act a two (V w) = ((two ^ w : ℂˣ) : ℂ) • V w := by
    intro w
    simp only [V, map_sub, map_mul, P, Q, hact, hf two, smul_sub, mul_smul_comm]
  have hsum : ∑ w ∈ U.image wt, V w = 0 := by
    simp only [V, Finset.sum_sub_distrib, ← Finset.mul_sum, hP, hQ, hpq, sub_self]
  have hzero : ∀ w ∈ U.image wt, V w = 0 := by
    have hinj : Function.Injective fun w : ℤ => ((two ^ w : ℂˣ) : ℂ) := by
      intro v w hvw
      simp only [Units.val_zpow_eq_zpow_val, two, Units.val_mk0] at hvw
      have h2 := congrArg norm hvw
      simp only [norm_zpow, Complex.norm_ofNat] at h2
      exact zpow_right_injective₀ (by norm_num) (by norm_num) h2
    have hind := (Module.End.eigenspaces_iSupIndep
      ((act a two).toLinearMap : Module.End ℂ (K n))).comp hinj
    rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero] at hind
    exact hind _ _ (fun w _ => Module.End.mem_eigenspace_iff.mpr (hV w)) hsum
  obtain ⟨w, hw, hQw⟩ : ∃ w ∈ U.image wt, Q w ≠ 0 := by
    by_contra! h
    exact hq0 (hQ ▸ Finset.sum_eq_zero h)
  have hfPQ : f = P w / Q w := by
    rw [eq_div_iff hQw]; exact (sub_eq_zero.mp (hzero w hw)).symm
  obtain ⟨m0, hm0, rfl⟩ := Finset.mem_image.mp hw
  have key : ∀ r : MvPolynomial (Fin n) ℂ,
      (∑ m ∈ U with wt m = wt m0, coeff m r • mon (ex m)) / mon (ex m0) ∈ L := by
    intro r
    rw [Finset.sum_div]
    refine sum_mem fun m hm => ?_
    rw [smul_div_assoc, div_eq_mul_inv, ← mon_neg, ← mon_add]
    refine L.smul_mem (hL _ ?_)
    have h1 : ∑ i, a i * ex m i = ∑ i, a i * ex m0 i := (Finset.mem_filter.mp hm).2
    change ∑ i, a i * (ex m + -ex m0) i = 0
    simp only [Pi.add_apply, Pi.neg_apply, mul_add, mul_neg, Finset.sum_add_distrib,
      Finset.sum_neg_distrib, h1, add_neg_cancel]
  rw [hfPQ, ← div_div_div_cancel_right₀ (mon_ne (ex m0))]
  exact div_mem (key p) (key q)

lemma inv_eq {n : ℕ} (a : Fin n → ℤ) (B : Set (Fin n → ℤ))
    (hB : B ⊆ lattice a) (hs : ∀ k ∈ lattice a, k ∈ Submodule.span ℤ B) :
    invariants a = IntermediateField.adjoin ℂ (mon '' B) := by
  apply le_antisymm
  · refine inv_le a _ fun k hk => ?_
    have hk' := hs k hk
    clear hk
    induction hk' using Submodule.span_induction with
    | mem y hy => exact IntermediateField.subset_adjoin _ _ (Set.mem_image_of_mem _ hy)
    | zero => rw [mon_zero]; exact one_mem _
    | add y z _ _ h1 h2 => rw [mon_add]; exact mul_mem h1 h2
    | smul c y _ h => rw [mon_smul]; exact zpow_mem h c
  · rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨k, hk, rfl⟩
    exact mon_mem_inv a k (hB hk)

lemma mon_li {n : ℕ} : LinearIndependent ℂ (fun k : Fin n → ℤ => (mon k : K n)) := by
  classical
  rw [linearIndependent_iff']
  intro s g hg k0 hk0
  let N : Fin n → ℤ := fun i => ∑ k ∈ s, |k i|
  have hN : ∀ k ∈ s, ∀ i, 0 ≤ k i + N i := by
    intro k hk i
    have : |k i| ≤ N i := Finset.single_le_sum (f := fun k : Fin n → ℤ => |k i|)
      (fun _ _ => abs_nonneg _) hk
    have := neg_abs_le (k i)
    linarith
  let e : (Fin n → ℤ) → (Fin n →₀ ℕ) := fun k => Finsupp.equivFunOnFinite.symm
    fun i => (k i + N i).toNat
  have he : ∀ k ∈ s, ex (e k) = k + N := by
    intro k hk
    funext i
    simp [ex, e, Int.toNat_of_nonneg (hN k hk i)]
  have h0 : algebraMap (MvPolynomial (Fin n) ℂ) (K n) (∑ k ∈ s, monomial (e k) (g k)) = 0 := by
    rw [map_sum]
    calc _ = (∑ k ∈ s, g k • (mon k : K n)) * mon N := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k hk => ?_
          rw [alg_monomial, he k hk, mon_add, smul_mul_assoc]
      _ = 0 := by rw [hg, zero_mul]
  have h1 := (IsFractionRing.injective (MvPolynomial (Fin n) ℂ) (K n)) (h0.trans (map_zero _).symm)
  have h2 := congrArg (coeff (e k0)) h1
  rw [coeff_sum, Finset.sum_eq_single k0] at h2
  · simpa using h2
  · intro k hk hne
    rw [coeff_monomial, if_neg]
    intro h
    apply hne
    have := (he k hk).symm.trans ((congrArg ex h).trans (he k0 hk0))
    exact add_right_cancel this
  · exact fun h => absurd hk0 h

lemma mon_ai {n r : ℕ} (b : Fin r → Fin n → ℤ) (hb : LinearIndependent ℤ b) :
    AlgebraicIndependent ℂ (fun j => (mon (b j) : K n)) := by
  classical
  rw [algebraicIndependent_iff]
  intro P hP
  let φ : (Fin r →₀ ℕ) → (Fin n → ℤ) := fun e => ∑ j, (e j : ℤ) • b j
  have hφ : Function.Injective φ := by
    intro e e' h
    have h' := Fintype.linearIndependent_iff.mp hb (fun j => (e j : ℤ) - e' j) (by
      simp only [sub_smul, Finset.sum_sub_distrib]; exact sub_eq_zero.mpr h)
    ext j
    have := h' j
    omega
  have hli := (mon_li (n := n)).comp φ hφ
  rw [linearIndependent_iff'] at hli
  have := hli P.support (fun e => coeff e P) (by
    rw [← hP, aeval_def, eval₂_eq']
    refine Finset.sum_congr rfl fun e _ => ?_
    have h : (mon (φ e) : K n) = ∏ j, mon (b j) ^ e j := by
      simp only [φ, mon_sum, mon_smul, zpow_natCast]
    simp only [Function.comp, h]
    exact Algebra.smul_def _ _)
  ext e
  by_cases he : e ∈ P.support
  · simpa using this e he
  · simpa using he

lemma card_le {n r : ℕ} (y : Fin r → K n) (hy : AlgebraicIndependent ℂ y) (S : Finset (K n))
    (hS : ∀ j, y j ∈ IntermediateField.adjoin ℂ (S : Set (K n))) : r ≤ S.card := by
  let A := IntermediateField.adjoin ℂ (S : Set (K n))
  let s : Set A := {z | (z : K n) ∈ S}
  have halg : ∀ (z : K n) (hz : z ∈ A), IsAlgebraic (Algebra.adjoin ℂ s) (⟨z, hz⟩ : A) := by
    intro z hz
    induction hz using IntermediateField.adjoin_induction with
    | mem z h =>
      exact isAlgebraic_algebraMap (⟨_, Algebra.subset_adjoin h⟩ : Algebra.adjoin ℂ s)
    | algebraMap c => exact isAlgebraic_algebraMap (algebraMap ℂ (Algebra.adjoin ℂ s) c)
    | add u v hu hv h1 h2 => exact h1.add h2
    | inv u hu h => exact h.inv
    | mul u v hu hv h1 h2 => exact h1.mul h2
  have : Algebra.IsAlgebraic (Algebra.adjoin ℂ s) A := ⟨fun z => halg z.1 z.2⟩
  have h1 := Algebra.IsAlgebraic.trdeg_le_cardinalMk ℂ s
  let y' : Fin r → A := fun j => ⟨y j, hS j⟩
  have hy' : AlgebraicIndependent ℂ y' := AlgebraicIndependent.of_comp A.val hy
  have h2 := hy'.lift_cardinalMk_le_trdeg
  have h3 : Cardinal.mk s ≤ Cardinal.mk (S : Set (K n)) :=
    Cardinal.mk_le_of_injective (f := fun z => ⟨z.1.1, z.2⟩) (by
      intro u v h
      exact Subtype.ext (Subtype.ext (congrArg (fun q => q.1) h)))
  have h4 := h1.trans h3
  simp at h2 h4
  exact_mod_cast h2.trans h4

lemma rank {n r : ℕ} (a : Fin n → ℤ) (b : Basis (Fin r) ℤ (lattice a)) (ha : a ≠ 0) :
    r + 1 = n := by
  have hk : lattice a = LinearMap.ker (Fintype.linearCombination ℤ a) := by
    ext k
    simp only [LinearMap.mem_ker, Fintype.linearCombination_apply, smul_eq_mul, mul_comm (k _)]
    rfl
  have h1 := (LinearMap.ker (Fintype.linearCombination ℤ a)).finrank_quotient_add_finrank
  rw [(Fintype.linearCombination ℤ a).quotKerEquivRange.finrank_eq, ← hk, Module.finrank_eq_card_basis b, Module.finrank_fin_fun, Fintype.card_fin] at h1
  have h2 : finrank ℤ (LinearMap.range (Fintype.linearCombination ℤ a)) = 1 := by
    apply le_antisymm
    · simpa using Submodule.finrank_le (LinearMap.range (Fintype.linearCombination ℤ a))
    · obtain ⟨i, hi⟩ := Function.ne_iff.mp ha
      rw [Nat.succ_le_iff, Module.finrank_pos_iff]
      refine ⟨⟨⟨a i, ⟨Pi.single i 1, by simp⟩⟩, 0, ?_⟩⟩
      intro h
      exact hi (congrArg Subtype.val h)
  omega

end OMA.P_mo_345135_c2

open OMA.S_mo_345135_c2 OMA.P_mo_345135_c2 MvPolynomial Module in
theorem OMA.solution : type_of% @OMA.S_mo_345135_c2.main := by
  refine ⟨?_, fun n a => ⟨⟨_, ⟨Module.finBasis ℤ (lattice a)⟩⟩, fun r b => ?_⟩⟩
  · rw [inv_eq ![1, 1, -2] {![1, -1, 0], ![1, 1, 1]}]
    · rw [Set.image_pair]
      congr 2
      · simp [mon, Fin.prod_univ_three, div_eq_mul_inv]
      · simp [mon, Fin.prod_univ_three]
    · rintro k (rfl | rfl)
      · change ∑ i, _ = (0 : ℤ)
        simp [Fin.sum_univ_three]
      · change ∑ i, _ = (0 : ℤ)
        simp [Fin.sum_univ_three]
    · intro k hk
      have hk' : ∑ i, (![1, 1, -2] : Fin 3 → ℤ) i * k i = 0 := hk
      simp [Fin.sum_univ_three] at hk'
      rw [Submodule.mem_span_pair]
      refine ⟨k 0 - k 2, k 2, ?_⟩
      funext i
      fin_cases i <;> simp <;> linarith
  · have hgen : invariants a =
        IntermediateField.adjoin ℂ (Set.range fun j => (mon (b j : Fin n → ℤ) : K n)) := by
      have := inv_eq a (Set.range fun j => (b j : Fin n → ℤ))
        (by rintro _ ⟨j, rfl⟩; exact (b j).2) (by
          intro k hk
          have h := b.sum_repr ⟨k, hk⟩
          have h' := congrArg Subtype.val h
          simp only [AddSubmonoidClass.coe_finsetSum, Submodule.coe_smul] at h'
          rw [← h']
          exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
            (Submodule.subset_span ⟨j, rfl⟩))
      rw [this, ← Set.range_comp]
      rfl
    have hli : LinearIndependent ℤ (fun j => (b j : Fin n → ℤ)) :=
      b.linearIndependent.map' (lattice a).subtype (Submodule.ker_subtype _)
    have hai := mon_ai _ hli
    refine ⟨hgen, hai, fun S hS => ?_, rank a b⟩
    refine card_le _ hai S fun j => ?_
    rw [← hS]
    exact mon_mem_inv a _ (b j).2
