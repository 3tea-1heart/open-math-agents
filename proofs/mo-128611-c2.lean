import OMAStatements.S_mo_128611_c2

namespace OMA.P_mo_128611_c2
open OMA.S_mo_128611_c2

/-- raising `1 + a` with `‖a‖ < 1` to a power prime to `l` does not change the distance to `1`. -/
lemma pow_aux {A : Type*} [NormedRing A] [IsUltrametricDist A] (l : ℕ) [Fact l.Prime]
    [NormedAlgebra ℚ_[l] A] (a : A) (ha : ‖a‖ < 1) (k : ℕ) :
    ∃ Y : A, ‖Y‖ ≤ ‖a‖ ∧ (1 + a) ^ k = 1 + (k : ℚ_[l]) • a + a * Y := by
  induction k with
  | zero => exact ⟨0, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨Y, hY, h⟩ := ih
    refine ⟨(k : ℚ_[l]) • a + (Y + Y * a), ?_, ?_⟩
    · refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
      · rw [norm_smul]
        have : ‖(k : ℚ_[l])‖ ≤ 1 := by
          simpa using Padic.norm_int_le_one (p := l) (k : ℤ)
        nlinarith [norm_nonneg a]
      · refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hY ?_)
        refine (norm_mul_le _ _).trans ?_
        nlinarith [norm_nonneg a, norm_nonneg Y]
    · rw [pow_succ, h]
      push_cast
      simp only [add_smul, mul_add, add_mul, one_smul, mul_one, one_mul, mul_smul_comm,
        smul_mul_assoc, mul_assoc]
      abel

lemma norm_pow_prime {A : Type*} [NormedRing A] [IsUltrametricDist A] (p l : ℕ) [Fact p.Prime]
    [Fact l.Prime] (hpl : p ≠ l) [NormedAlgebra ℚ_[l] A] (x : A) (hx : ‖x - 1‖ < 1) :
    ‖x ^ p - 1‖ = ‖x - 1‖ := by
  obtain ⟨Y, hY, h⟩ := pow_aux l (x - 1) hx p
  rw [add_sub_cancel] at h
  rw [h, add_assoc, add_sub_cancel_left]
  have hp : ‖(p : ℚ_[l])‖ = 1 := by
    rw [Padic.norm_natCast_eq_one_iff]
    exact (Nat.coprime_primes Fact.out Fact.out).2 hpl.symm
  have h1 : ‖(p : ℚ_[l]) • (x - 1)‖ = ‖x - 1‖ := by rw [norm_smul, hp, one_mul]
  by_cases h0 : x - 1 = 0
  · simp [h0]
  have hpos : 0 < ‖x - 1‖ := norm_pos_iff.2 h0
  have h2 : ‖(x - 1) * Y‖ < ‖x - 1‖ := by
    refine (norm_mul_le _ _).trans_lt ?_
    nlinarith [norm_nonneg Y]
  rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [h1]; exact h2.ne'), h1,
    max_eq_left h2.le]

lemma norm_pow_prime_pow {A : Type*} [NormedRing A] [IsUltrametricDist A] (p l : ℕ)
    [Fact p.Prime] [Fact l.Prime] (hpl : p ≠ l) [NormedAlgebra ℚ_[l] A] (x : A)
    (hx : ‖x - 1‖ < 1) (n : ℕ) : ‖x ^ p ^ n - 1‖ = ‖x - 1‖ := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_mul, norm_pow_prime p l hpl _ (by rwa [ih]), ih]

lemma ultra_clm (l : ℕ) [Fact l.Prime] (n : ℕ) :
    IsUltrametricDist ((Fin n → ℚ_[l]) →L[ℚ_[l]] (Fin n → ℚ_[l])) := by
  refine IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun f g => ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (le_max_of_le_left (norm_nonneg _)) fun x => ?_
  refine (IsUltrametricDist.norm_add_le_max (f x) (g x)).trans (max_le ?_ ?_)
  · exact (f.le_opNorm x).trans (by gcongr; exact le_max_left _ _)
  · exact (g.le_opNorm x).trans (by gcongr; exact le_max_right _ _)

section
variable {p l : ℕ} [Fact p.Prime] [Fact l.Prime]
  {P : Type*} [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P]
  [T2Space P] [TotallyDisconnectedSpace P]

/-- the kernel of an l-adic representation of a pro-p group contains a neighbourhood of 1 -/
lemma exists_open (hpl : p ≠ l) (hP : IsProP p P)
    {V : Type*} [AddCommGroup V] [Module ℚ_[l] V] [FiniteDimensional ℚ_[l] V]
    [TopologicalSpace V] [T2Space V] [IsTopologicalAddGroup V] [ContinuousSMul ℚ_[l] V]
    (ρ : Representation ℚ_[l] P V) (hρ : Continuous (fun x : P × V => ρ x.1 x.2)) :
    ∃ U : Set P, IsOpen U ∧ (1 : P) ∈ U ∧ ∀ g ∈ U, ρ g = 1 := by
  let n := Module.finrank ℚ_[l] V
  let e : V ≃L[ℚ_[l]] (Fin n → ℚ_[l]) := ContinuousLinearEquiv.ofFinrankEq (by simp [n])
  haveI := ultra_clm l n
  let σ : P →* ((Fin n → ℚ_[l]) →L[ℚ_[l]] (Fin n → ℚ_[l])) :=
    { toFun := fun g => LinearMap.toContinuousLinearMap
        (e.toLinearEquiv.toLinearMap ∘ₗ ρ g ∘ₗ e.symm.toLinearEquiv.toLinearMap)
      map_one' := by ext; simp
      map_mul' := fun g h => by ext; simp }
  have hσ : ∀ g x, σ g x = e (ρ g (e.symm x)) := fun g x => rfl
  have hc : Continuous σ := by
    rw [continuous_clm_apply]
    intro x
    simp only [hσ]
    exact e.continuous.comp (hρ.comp (Continuous.prodMk continuous_id continuous_const))
  have hc1 : Continuous fun g => ‖σ g - 1‖ := (hc.sub continuous_const).norm
  refine ⟨{g | ‖σ g - 1‖ < 1}, isOpen_lt hc1 continuous_const, by simp, fun g hg => ?_⟩
  have key : σ g = 1 := by
    by_contra hne
    have hpos : 0 < ‖σ g - 1‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
    obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
      (isOpen_lt hc1 (continuous_const (y := ‖σ g - 1‖))) (by simpa using hpos)
    obtain ⟨k, hk⟩ := hP N (QuotientGroup.mk g)
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at hk
    have h2 := hN hk
    simp only [Set.mem_setOf_eq, map_pow] at h2
    rw [norm_pow_prime_pow p l hpl _ hg k] at h2
    exact lt_irrefl _ h2
  ext v
  have := hσ g (e v)
  rw [key] at this
  simpa using this.symm
end

/-- relative invariant complements -/
lemma exists_compl {K P V : Type*} [Field K] [CharZero K] [Group P] [AddCommGroup V] [Module K V]
    (ρ : Representation K P V) [Finite (P ⧸ ρ.ker)] (A B : Submodule K V) (hAB : A ≤ B)
    (hA : ∀ g : P, ∀ v ∈ A, ρ g v ∈ A) (hB : ∀ g : P, ∀ v ∈ B, ρ g v ∈ B) :
    ∃ C : Submodule K V, (∀ g : P, ∀ v ∈ C, ρ g v ∈ C) ∧ A ⊓ C = ⊥ ∧ A ⊔ C = B := by
  let τ : Representation K (P ⧸ ρ.ker) V := QuotientGroup.lift ρ.ker ρ (fun g hg => hg)
  have hτ : ∀ g : P, τ (QuotientGroup.mk g) = ρ g := fun g => rfl
  haveI : NeZero (Nat.card (P ⧸ ρ.ker) : K) := ⟨Nat.cast_ne_zero.2 Nat.card_pos.ne'⟩
  haveI : Representation.IsSemisimpleRepresentation τ := inferInstance
  let A' : Subrepresentation τ := ⟨A, fun g v hv => by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective g
    exact hA g v hv⟩
  obtain ⟨C, hC⟩ := exists_isCompl A'
  have h1 : A ⊓ C.toSubmodule = ⊥ := congrArg Subrepresentation.toSubmodule hC.inf_eq_bot
  have h2 : A ⊔ C.toSubmodule = ⊤ := congrArg Subrepresentation.toSubmodule hC.sup_eq_top
  refine ⟨C.toSubmodule ⊓ B, ?_, ?_, ?_⟩
  · rintro g v ⟨hv, hv'⟩
    exact ⟨C.apply_mem_toSubmodule (QuotientGroup.mk g) hv, hB g v hv'⟩
  · rw [← inf_assoc, h1, bot_inf_eq]
  · rw [← sup_inf_assoc_of_le _ hAB, h2, top_inf_eq]

/-- splitting an exhausting increasing sequence of submodules -/
lemma decomp {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (M W : ℕ → Submodule K V) (h0 : W 0 = M 0) (hd : ∀ i, M i ⊓ W (i + 1) = ⊥)
    (hs : ∀ i, M i ⊔ W (i + 1) = M (i + 1)) (r : ℕ) (hr : M r = ⊤) :
    DirectSum.IsInternal W ∧ ∀ r, M r = ⨆ i ≤ r, W i := by
  have hmono : Monotone M := monotone_nat_of_le_succ fun i => (hs i) ▸ le_sup_left
  have hW : ∀ i, W i ≤ M i := by
    rintro (_ | i)
    · exact h0.le
    · exact (hs i) ▸ le_sup_right
  have hsum : ∀ r, M r = ⨆ i ≤ r, W i := by
    intro r
    apply le_antisymm
    · induction r with
      | zero => rw [← h0]; exact le_iSup₂_of_le 0 le_rfl le_rfl
      | succ r ih =>
        rw [← hs r]
        refine sup_le (ih.trans ?_) (le_iSup₂_of_le (r + 1) le_rfl le_rfl)
        exact iSup₂_le fun i hi => le_iSup₂_of_le i (by omega) le_rfl
    · exact iSup₂_le fun i hi => (hW i).trans (hmono hi)
  refine ⟨DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_ ?_, hsum⟩
  · classical
    rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
    intro s v hv hv0
    by_contra hcon
    push Not at hcon
    obtain ⟨j, hj, hvj⟩ := hcon
    let t := s.filter fun i => v i ≠ 0
    have ht : t.Nonempty := ⟨j, by simp [t, hj, hvj]⟩
    have hm := t.max'_mem ht
    set m := t.max' ht with hmdef
    have hle : ∀ i ∈ t, i ≤ m := fun i hi => t.le_max' i hi
    have hms : m ∈ s ∧ v m ≠ 0 := by simpa [t] using hm
    have hsum0 : ∑ i ∈ t, v i = 0 := by
      rw [← hv0]
      exact Finset.sum_filter_ne_zero s
    rw [← Finset.add_sum_erase _ _ hm] at hsum0
    have hvm : v m = -∑ i ∈ t.erase m, v i := eq_neg_of_add_eq_zero_left hsum0
    clear_value m
    cases m with
    | zero =>
      apply hms.2
      rw [hvm, Finset.sum_eq_zero, neg_zero]
      intro i hi
      have h1 := Finset.ne_of_mem_erase hi
      have h2 := hle i (Finset.mem_of_mem_erase hi)
      omega
    | succ k =>
      apply hms.2
      have h1 : v (k + 1) ∈ M k := by
        rw [hvm]
        refine (M k).neg_mem ((M k).sum_mem fun i hi => ?_)
        have h1 := Finset.ne_of_mem_erase hi
        have h2 := hle i (Finset.mem_of_mem_erase hi)
        have h3 : i ∈ s := (Finset.mem_filter.1 (Finset.mem_of_mem_erase hi)).1
        exact hmono (by omega) (hW i (hv i h3))
      have h2 : v (k + 1) ∈ M k ⊓ W (k + 1) := ⟨h1, hv _ hms.1⟩
      rwa [hd k, Submodule.mem_bot] at h2
  · rw [eq_top_iff, ← hr, hsum r]
    exact iSup₂_le fun i _ => le_iSup W i

end OMA.P_mo_128611_c2

open OMA.S_mo_128611_c2 OMA.P_mo_128611_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_128611_c2.main := by
  intro p l _ _ hpl P _ _ _ _ _ _ hP F hF0 hFn hFle hFc hFi V _ _ _ _ _ _ _ ρ hρ
  obtain ⟨U, hUo, hU1, hU⟩ := exists_open hpl hP ρ hρ
  have hanti : Antitone F := antitone_nat_of_succ_le hFle
  have hmem : ∀ (r : ℕ) (v : V), v ∈ fixedPart ρ (F r) ↔ ∀ g ∈ F r, ρ g v = v := by
    intro r v
    simp [fixedPart, Representation.mem_invariants]
  -- the kernel is open, so the quotient by it is finite
  have hker : IsOpen (ρ.ker : Set P) := by
    apply Subgroup.isOpen_of_mem_nhds (g := 1)
    exact Filter.mem_of_superset (hUo.mem_nhds hU1) fun g hg => hU g hg
  haveI : Finite (P ⧸ ρ.ker) := Subgroup.quotient_finite_of_isOpen _ hker
  -- some member of the filtration acts trivially
  obtain ⟨r, hr⟩ : ∃ r, (F r : Set P) ⊆ U := by
    refine exists_subset_nhds_of_isCompact (V := fun i => (F i : Set P))
      (fun i j => ⟨max i j, hanti (le_max_left _ _), hanti (le_max_right _ _)⟩)
      (fun i => (hFc i).isCompact) ?_
    intro x hx
    have hx1 : x ∈ ⨅ i, F i := by simpa [Subgroup.mem_iInf] using hx
    rw [hFi, Subgroup.mem_bot] at hx1
    rw [hx1]
    exact hUo.mem_nhds hU1
  have hstab : ∀ i, ∀ g : P, ∀ v ∈ fixedPart ρ (F i), ρ g v ∈ fixedPart ρ (F i) := by
    intro i g v hv
    rw [hmem] at hv ⊢
    intro h hh
    have h1 := hv (g⁻¹ * h * g) (by simpa using (hFn i).conj_mem h hh g⁻¹)
    calc ρ h (ρ g v) = ρ g (ρ (g⁻¹ * h * g) v) := by
          simp only [← Module.End.mul_apply, ← map_mul]
          congr 2; group
      _ = ρ g v := by rw [h1]
  have hstep : ∀ i, fixedPart ρ (F i) ≤ fixedPart ρ (F (i + 1)) := by
    intro i v hv
    rw [hmem] at hv ⊢
    exact fun g hg => hv g (hFle i hg)
  choose C hC1 hC2 hC3 using fun i =>
    exists_compl ρ _ _ (hstep i) (hstab i) (hstab (i + 1))
  let W : ℕ → Submodule ℚ_[l] V := fun i => Nat.casesOn i (fixedPart ρ (F 0)) C
  obtain ⟨h1, h2⟩ := decomp (fun i => fixedPart ρ (F i)) W rfl hC2 hC3 r (by
    rw [eq_top_iff]
    intro v _
    rw [hmem]
    intro g hg
    rw [hU g (hr hg)]
    rfl)
  refine ⟨W, ?_, h1, h2⟩
  rintro (_ | i)
  · exact hstab 0
  · exact hC1 i
