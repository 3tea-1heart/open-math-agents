import OMAStatements.S_mo_426396_c2

open Filter Asymptotics OMA.S_mo_426396_c2

namespace OMA.P_mo_426396_c2

lemma exists_seq {k : ℕ} (m : Multiset ℕ) (h : Multiset.card m = k) :
    ∃ s : Fin k → ℕ, Monotone s ∧ Multiset.map s Finset.univ.val = m := by
  obtain ⟨l, rfl⟩ := Quot.exists_rep m
  change l.length = k at h
  subst h
  refine ⟨l.get ∘ Tuple.sort l.get, Tuple.monotone_sort _, ?_⟩
  rw [← Multiset.map_map]
  have : Multiset.map (Tuple.sort l.get) (Finset.univ : Finset (Fin l.length)).val
      = Finset.univ.val := by
    have := congrArg Finset.val (Finset.map_univ_equiv (Tuple.sort l.get))
    simpa using this
  rw [this, Fin.univ_val_map, List.ofFn_get]
  rfl

lemma seq_unique {k : ℕ} {s t : Fin k → ℕ} (hs : Monotone s) (ht : Monotone t)
    (h : Multiset.map s Finset.univ.val = Multiset.map t Finset.univ.val) : s = t := by
  rw [Fin.univ_val_map, Fin.univ_val_map, Multiset.coe_eq_coe] at h
  exact List.ofFn_injective (h.eq_of_sortedLE hs.sortedLE_ofFn ht.sortedLE_ofFn)

abbrev T (k n : ℕ) := {π : Nat.Partition n // 1 ∉ π.parts ∧ Multiset.card π.parts = k}

noncomputable def sq {k n : ℕ} (π : T k n) : Fin k → ℕ :=
  (exists_seq π.1.parts π.2.2).choose

lemma sq_mono {k n : ℕ} (π : T k n) : Monotone (sq π) :=
  (exists_seq π.1.parts π.2.2).choose_spec.1

lemma sq_map {k n : ℕ} (π : T k n) : Multiset.map (sq π) Finset.univ.val = π.1.parts :=
  (exists_seq π.1.parts π.2.2).choose_spec.2

lemma sq_sum {k n : ℕ} (π : T k n) : ∑ i, sq π i = n := by
  have := π.1.parts_sum
  rw [← sq_map] at this
  exact this

lemma sq_inj {k n : ℕ} {π ρ : T k n} (h : sq π = sq ρ) : π = ρ := by
  apply Subtype.ext
  apply Nat.Partition.ext
  rw [← sq_map, ← sq_map, h]

lemma card_sums (k m : ℕ) (hk : 1 ≤ k) :
    ((Finset.univ : Finset (Fin k)).finsuppAntidiag m).card = (m + k - 1).choose (k - 1) := by
  rw [Finset.card_finsuppAntidiag_nat_eq_choose]
  simp only [Finset.card_univ, Fintype.card_fin]
  rw [show m + k - 1 = m + (k - 1) by omega, show k + m - 1 = m + (k - 1) by omega]
  exact Nat.choose_symm_add

lemma upper (k n : ℕ) (hk : 1 ≤ k) :
    count k n * k.factorial ≤ (n + (∑ i : Fin k, (i : ℕ)) + k - 1).choose (k - 1) := by
  rw [← card_sums k _ hk]
  have e : count k n * k.factorial = (Finset.univ : Finset (T k n × Equiv.Perm (Fin k))).card := by
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_perm, Fintype.card_fin]
    rfl
  rw [e]
  have key : ∀ π : T k n, StrictMono (fun i : Fin k => sq π i + (i : ℕ)) := fun π i j hij =>
    add_lt_add_of_le_of_lt (sq_mono π hij.le) hij
  refine Finset.card_le_card_of_injOn (fun p => Finsupp.equivFunOnFinite.symm
    (fun i => sq p.1 (p.2 i) + ((p.2 i : Fin k) : ℕ))) ?_ ?_
  · intro p _
    simp only [Finset.mem_coe, Finset.mem_finsuppAntidiag]
    refine ⟨?_, by simp⟩
    have := Equiv.sum_comp p.2 (fun i => sq p.1 i + (i : ℕ))
    rw [Finset.sum_add_distrib (f := fun i => sq p.1 i), sq_sum] at this
    exact this
  · rintro ⟨π, σ⟩ _ ⟨ρ, τ⟩ _ h
    have h := Finsupp.equivFunOnFinite.symm.injective h
    have h1 : (fun i : Fin k => sq π i + (i : ℕ)) = (fun i : Fin k => sq ρ i + (i : ℕ)) := by
      rw [← StrictMono.range_inj (key π) (key ρ),
        ← σ.surjective.range_comp (fun i : Fin k => sq π i + (i : ℕ)),
        ← τ.surjective.range_comp (fun i : Fin k => sq ρ i + (i : ℕ))]
      exact congrArg Set.range h
    have h2 : π = ρ := by
      apply sq_inj
      funext i
      have := congrFun h1 i
      simpa using this
    subst h2
    have h3 : σ = τ := by
      ext i
      have := (key π).injective (congrFun h i)
      exact congrArg _ this
    rw [h3]

lemma lower (k n : ℕ) (hk : 1 ≤ k) (hn : 2 * k ≤ n) :
    (n - k - 1).choose (k - 1) ≤ count k n * k.factorial := by
  have e : count k n * k.factorial = (Finset.univ : Finset (T k n × Equiv.Perm (Fin k))).card := by
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_perm, Fintype.card_fin]
    rfl
  have e2 : n - k - 1 = (n - 2 * k) + k - 1 := by omega
  rw [e, e2, ← card_sums k _ hk]
  refine Finset.card_le_card_of_surjOn (fun p => Finsupp.equivFunOnFinite.symm
    (fun i => sq p.1 (p.2 i) - 2)) ?_
  intro f hf
  simp only [Finset.mem_coe, Finset.mem_finsuppAntidiag] at hf
  have hs : ∑ i, (f i + 2) = n := by
    rw [Finset.sum_add_distrib, hf.1]
    simp
    omega
  let g : Fin k → ℕ := fun i => f i + 2
  let π : T k n := ⟨⟨Multiset.map g Finset.univ.val, by
      intro i hi
      obtain ⟨j, -, rfl⟩ := Multiset.mem_map.1 hi
      simp [g], hs⟩, by
      constructor
      · intro hi
        change 1 ∈ Multiset.map g Finset.univ.val at hi
        obtain ⟨j, -, h⟩ := Multiset.mem_map.1 hi
        simp [g] at h
      · simp⟩
  have hu : sq π = g ∘ Tuple.sort g := by
    apply seq_unique (sq_mono π) (Tuple.monotone_sort g)
    rw [sq_map, ← Multiset.map_map]
    have : Multiset.map (Tuple.sort g) (Finset.univ : Finset (Fin k)).val = Finset.univ.val := by
      have := congrArg Finset.val (Finset.map_univ_equiv (Tuple.sort g))
      simpa using this
    rw [this]
  refine ⟨(π, (Tuple.sort g)⁻¹), by simp, ?_⟩
  ext i
  simp [hu, g]

lemma asym (j k : ℕ) (u : ℕ → ℕ) (hu : IsEquivalent atTop (fun n => (u n : ℝ)) (fun n => (n : ℝ))) :
    IsEquivalent atTop (fun n : ℕ => ((u n).choose j : ℝ) / k.factorial)
      (fun n : ℕ => (n : ℝ) ^ j / ((k.factorial : ℝ) * (j.factorial : ℝ))) := by
  have ht : Tendsto u atTop atTop := by
    rw [← tendsto_natCast_atTop_iff (R := ℝ)]
    exact hu.symm.tendsto_atTop tendsto_natCast_atTop_atTop
  have h := ((isEquivalent_choose j).comp_tendsto ht).trans
    ((hu.pow j).div (IsEquivalent.refl (u := fun _ : ℕ => (j.factorial : ℝ))))
  have h2 := h.div (IsEquivalent.refl (u := fun _ : ℕ => (k.factorial : ℝ)))
  convert h2 using 1
  · rfl
  · funext n
    simp only [Pi.div_apply, Pi.pow_apply]
    rw [div_div, mul_comm]

lemma shift_add (c : ℕ) :
    IsEquivalent atTop (fun n : ℕ => ((n + c : ℕ) : ℝ)) (fun n => (n : ℝ)) := by
  have : (fun n : ℕ => ((n + c : ℕ) : ℝ)) = (fun n : ℕ => (n : ℝ)) + fun _ => (c : ℝ) := by
    funext n; simp
  rw [this]
  refine IsEquivalent.refl.add_isLittleO ?_
  exact isLittleO_const_left.2 (Or.inr
    (tendsto_norm_atTop_atTop.comp tendsto_natCast_atTop_atTop))

lemma shift_sub (c : ℕ) :
    IsEquivalent atTop (fun n : ℕ => ((n - c : ℕ) : ℝ)) (fun n => (n : ℝ)) := by
  have : (fun n : ℕ => ((n - c : ℕ) : ℝ)) =ᶠ[atTop] (fun n : ℕ => (n : ℝ)) - fun _ => (c : ℝ) := by
    filter_upwards [eventually_ge_atTop c] with n hn
    simp [Nat.cast_sub hn]
  refine IsEquivalent.congr_left ?_ this.symm
  refine IsEquivalent.refl.sub_isLittleO ?_
  exact isLittleO_const_left.2 (Or.inr
    (tendsto_norm_atTop_atTop.comp tendsto_natCast_atTop_atTop))

end OMA.P_mo_426396_c2

open OMA.P_mo_426396_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_426396_c2.main := by
  intro k hk
  have hv : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ (k - 1) / ((k.factorial : ℝ) * ((k - 1).factorial : ℝ)) ≠ 0 := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    positivity
  have hf : (0 : ℝ) < k.factorial := by positivity
  have h1 := asym (k - 1) k _ (shift_sub (k + 1))
  have h2 := asym (k - 1) k _ (shift_add ((∑ i : Fin k, (i : ℕ)) + (k - 1)))
  rw [isEquivalent_iff_tendsto_one hv] at h1 h2 ⊢
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 h2 ?_ ?_
  · filter_upwards [eventually_ge_atTop (2 * k)] with n hn
    simp only [Pi.div_apply]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    rw [div_le_iff₀ hf]
    have := lower k n hk hn
    rw [Nat.sub_sub] at this
    exact_mod_cast this
  · filter_upwards with n
    simp only [Pi.div_apply]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    rw [le_div_iff₀ hf]
    have := upper k n hk
    rw [show n + (∑ i : Fin k, (i : ℕ)) + k - 1 = n + ((∑ i : Fin k, (i : ℕ)) + (k - 1)) by omega]
      at this
    exact_mod_cast this
