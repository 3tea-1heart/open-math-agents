import OMAStatements.S_mo_337658_c2

namespace OMA.P_mo_337658_c2

open OMA.S_mo_337658_c2 Matrix Finset

/-- Ryser's formula. -/
lemma ryser {k : ℕ} (M : Fin k → Fin k → ℝ) :
    ∑ U : Finset (Fin k), (-1 : ℝ) ^ U.card * ∏ s, ∑ t ∈ Uᶜ, M s t =
      ∑ σ : Equiv.Perm (Fin k), ∏ s, M s (σ s) := by
  classical
  have h1 : ∀ U : Finset (Fin k), (-1 : ℝ) ^ U.card * ∏ s, ∑ t ∈ Uᶜ, M s t =
      ∑ g : Fin k → Fin k, if U ⊆ (univ.image g)ᶜ then (-1 : ℝ) ^ U.card * ∏ s, M s (g s) else 0 := by
    intro U
    rw [Finset.prod_univ_sum, Finset.mul_sum, ← Finset.sum_filter]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext g
    simp only [Fintype.mem_piFinset, mem_compl, mem_filter, mem_univ, true_and, subset_iff, mem_image,
      not_exists]
    constructor
    · rintro h x hx s rfl
      exact h s hx
    · intro h s hs
      exact h hs s rfl
  have h2 : ∀ g : Fin k → Fin k,
      (∑ U : Finset (Fin k), if U ⊆ (univ.image g)ᶜ then (-1 : ℝ) ^ U.card * ∏ s, M s (g s) else 0) =
      if Function.Surjective g then ∏ s, M s (g s) else 0 := by
    intro g
    rw [← Finset.sum_filter, ← Finset.sum_mul]
    have e : (univ.filter fun U : Finset (Fin k) => U ⊆ (univ.image g)ᶜ) = ((univ.image g)ᶜ).powerset := by
      ext U; simp
    have h3 : (∑ U ∈ ((univ.image g)ᶜ).powerset, (-1 : ℝ) ^ U.card) =
        if (univ.image g)ᶜ = ∅ then 1 else 0 := by
      have := congrArg (Int.cast : ℤ → ℝ)
        (Finset.sum_powerset_neg_one_pow_card (x := (univ.image g)ᶜ))
      push_cast at this
      exact this
    rw [e, h3]
    have h4 : (univ.image g)ᶜ = ∅ ↔ Function.Surjective g := by
      rw [Finset.compl_eq_empty_iff]
      simp [Finset.eq_univ_iff_forall, Function.Surjective]
    simp [h4]
  rw [Finset.sum_congr rfl (fun U _ => h1 U), Finset.sum_comm, Finset.sum_congr rfl (fun g _ => h2 g),
    ← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun σ _ => (σ : Fin k → Fin k)) ?_ ?_ ?_ ?_
  · intro σ _; simpa using σ.surjective
  · intro σ _ τ _ h; exact DFunLike.coe_injective h
  · intro g hg
    have hg' : Function.Surjective g := by simpa using hg
    exact ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.1 (Finite.injective_iff_surjective.2 hg')),
      mem_univ _, rfl⟩
  · intro σ _; rfl

/-- Second part: a power sum with sufficiently many terms. -/
lemma part2 (n k : ℕ) (A : (Fin k → Fin n) → ℝ) :
    ∃ (N : ℕ) (a : Fin N → ℝ) (L : Matrix (Fin N) (Fin n) ℝ), IsPowerSum A N k a L := by
  classical
  let J := (Fin k → Fin n) × Finset (Fin k)
  let e : J ≃ Fin (Fintype.card J) := Fintype.equivFin J
  refine ⟨Fintype.card J, fun j => A (e.symm j).1 * ((k.factorial : ℝ)⁻¹ * (-1) ^ (e.symm j).2.card),
    fun j p => ∑ t ∈ (e.symm j).2ᶜ, if (e.symm j).1 t = p then 1 else 0, fun x => ?_⟩
  rw [← e.sum_comp]
  simp only [Equiv.symm_apply_apply, mulVec, dotProduct]
  rw [Fintype.sum_prod_type]
  unfold Q
  refine Finset.sum_congr rfl fun i _ => ?_
  have hr := ryser (fun _ t => x (i t))
  have hp : ∀ σ : Equiv.Perm (Fin k), ∏ s, x (i (σ s)) = ∏ s, x (i s) := fun σ =>
    Equiv.prod_comp σ (fun s => x (i s))
  simp only [hp, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, prod_const] at hr
  have hf : (k.factorial : ℝ) ≠ 0 := by positivity
  have hx : ∀ U : Finset (Fin k), ∑ p, (∑ t ∈ Uᶜ, if i t = p then (1:ℝ) else 0) * x p = ∑ t ∈ Uᶜ, x (i t) := by
    intro U
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    simp
  simp only [hx]
  have : ∏ s, x (i s) = (k.factorial : ℝ)⁻¹ * ∑ U : Finset (Fin k), (-1 : ℝ) ^ U.card * (∑ t ∈ Uᶜ, x (i t)) ^ k := by
    rw [hr]; field_simp
  rw [this, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun U _ => by ring

/-- Polarization. -/
lemma polar {n k N : ℕ} (A : (Fin k → Fin n) → ℝ)
    (hA : ∀ (i : Fin k → Fin n) (π : Equiv.Perm (Fin k)), A (i ∘ π) = A i)
    (a : Fin N → ℝ) (L : Matrix (Fin N) (Fin n) ℝ) (h : IsPowerSum A N k a L)
    (y : Fin k → Fin n → ℝ) :
    ∑ i, A i * ∏ s, y s (i s) = ∑ j, a j * ∏ s, (L *ᵥ y s) j := by
  classical
  have hf : (k.factorial : ℝ) ≠ 0 := by positivity
  apply mul_left_cancel₀ hf
  have key : ∑ U : Finset (Fin k), (-1 : ℝ) ^ U.card * Q A (∑ t ∈ Uᶜ, y t) =
      ∑ U : Finset (Fin k), (-1 : ℝ) ^ U.card * ∑ j, a j * (L *ᵥ (∑ t ∈ Uᶜ, y t)) j ^ k :=
    Finset.sum_congr rfl fun U _ => by rw [h]
  have hl : ∑ U : Finset (Fin k), (-1 : ℝ) ^ U.card * Q A (∑ t ∈ Uᶜ, y t) =
      k.factorial * ∑ i, A i * ∏ s, y s (i s) := by
    unfold Q
    simp only [Finset.mul_sum, Finset.sum_apply]
    rw [Finset.sum_comm]
    have : ∀ i : Fin k → Fin n, ∑ U : Finset (Fin k), (-1 : ℝ) ^ U.card * (A i * ∏ s, ∑ t ∈ Uᶜ, y t (i s)) =
        ∑ σ : Equiv.Perm (Fin k), A i * ∏ s, y (σ s) (i s) := by
      intro i
      rw [← Finset.mul_sum, ← ryser (fun s t => y t (i s)), Finset.mul_sum]
      exact Finset.sum_congr rfl fun U _ => by ring
    rw [Finset.sum_congr rfl fun i _ => this i, Finset.sum_comm]
    have : ∀ σ : Equiv.Perm (Fin k), ∑ i, A i * ∏ s, y (σ s) (i s) = ∑ i, A i * ∏ s, y s (i s) := by
      intro σ
      rw [← (Equiv.arrowCongr σ (Equiv.refl (Fin n))).sum_comp (fun i => A i * ∏ s, y s (i s))]
      refine Finset.sum_congr rfl fun i _ => ?_
      have e1 : (Equiv.arrowCongr σ (Equiv.refl (Fin n))) i = i ∘ σ.symm := by ext s; simp
      rw [e1, hA, ← Equiv.prod_comp σ (fun s => y s ((i ∘ σ.symm) s))]
      simp
    rw [Finset.sum_congr rfl fun σ _ => this σ]
    simp [Fintype.card_perm, Finset.mul_sum]
  have hr : ∑ U : Finset (Fin k), (-1 : ℝ) ^ U.card * ∑ j, a j * (L *ᵥ (∑ t ∈ Uᶜ, y t)) j ^ k =
      k.factorial * ∑ j, a j * ∏ s, (L *ᵥ y s) j := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hr := ryser (fun _ t => (L *ᵥ y t) j)
    have hp : ∀ σ : Equiv.Perm (Fin k), ∏ s, (L *ᵥ y (σ s)) j = ∏ s, (L *ᵥ y s) j := fun σ =>
      Equiv.prod_comp σ (fun s => (L *ᵥ y s) j)
    simp only [hp, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, prod_const] at hr
    have hm : ∀ U : Finset (Fin k), (L *ᵥ (∑ t ∈ Uᶜ, y t)) j = ∑ t ∈ Uᶜ, (L *ᵥ y t) j := by
      intro U
      rw [Matrix.mulVec_sum, Finset.sum_apply]
    simp only [hm]
    rw [mul_left_comm, ← hr, Finset.mul_sum]
    exact Finset.sum_congr rfl fun U _ => by ring
  rw [← hl, key, hr]

/-- `k = 1`. -/
lemma case1 (n : ℕ) (A : (Fin 1 → Fin n) → ℝ) :
    ∃ (m : ℕ) (a : Fin n → ℝ) (L : Matrix (Fin n) (Fin n) ℝ), IsPowerSum A n m a L := by
  refine ⟨1, fun j => A (fun _ => j), 1, fun x => ?_⟩
  unfold Q
  rw [← (Equiv.funUnique (Fin 1) (Fin n)).symm.sum_comp]
  simp only [univ_unique, prod_singleton, one_mulVec, pow_one]
  rfl

/-- `k = 2`: the spectral theorem. -/
lemma case2 (n : ℕ) (A : (Fin 2 → Fin n) → ℝ) :
    ∃ (m : ℕ) (a : Fin n → ℝ) (L : Matrix (Fin n) (Fin n) ℝ), IsPowerSum A n m a L := by
  let B : LinearMap.BilinForm ℝ (Fin n → ℝ) := Matrix.toLinearMap₂' ℝ (Matrix.of fun p q => A ![p, q])
  have hw := QuadraticForm.equivalent_weightedSumSquares (K := ℝ) (LinearMap.BilinMap.toQuadraticMap B)
  rw [Module.finrank_fin_fun] at hw
  obtain ⟨w, ⟨e⟩⟩ := hw
  refine ⟨2, w, LinearMap.toMatrix' e.toLinearEquiv.toLinearMap, fun x => ?_⟩
  have h := e.map_app x
  rw [QuadraticMap.weightedSumSquares_apply] at h
  have hB : LinearMap.BilinMap.toQuadraticMap B x = Q A x := by
    unfold Q
    rw [LinearMap.BilinMap.toQuadraticMap_apply, Matrix.toLinearMap₂'_apply,
      ← (finTwoArrowEquiv (Fin n)).symm.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    simp [finTwoArrowEquiv]
    ring
  rw [← hB, ← h]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [LinearMap.toMatrix'_mulVec, sq, smul_eq_mul]
  rfl

/-- The witness: `1` at injective index tuples, `0` elsewhere. -/
noncomputable def W (n k : ℕ) (i : Fin k → Fin n) : ℝ := by
  classical exact if Function.Injective i then 1 else 0

lemma W_symm (n k : ℕ) : IsSymmZeroDiag (W n k) := by
  classical
  constructor
  · intro i π
    have : Function.Injective (i ∘ π) ↔ Function.Injective i := π.injective_comp i
    simp [W, this]
  · intro i s t hst h
    have : ¬ Function.Injective i := fun hi => hst.ne (hi h)
    simp [W, this]

lemma W_inj {n k : ℕ} {i : Fin k → Fin n} (h : Function.Injective i) : W n k i = 1 := by
  classical
  simp [W, h]

lemma W_not {n k : ℕ} {i : Fin k → Fin n} (h : ¬ Function.Injective i) : W n k i = 0 := by
  classical
  simp [W, h]

/-- The witness form with `k - 1` arguments equal to unit vectors. -/
lemma W_units {n K : ℕ} (v : Fin n → ℝ) (T : Finset (Fin n)) (hT : T.card = K) :
    ∑ i, W n (K + 1) i * ∏ s, (Fin.cons v (fun s => Pi.single (T.orderEmbOfFin hT s) 1) :
      Fin (K + 1) → Fin n → ℝ) s (i s) = ∑ p, v p - ∑ p ∈ T, v p := by
  classical
  set f := T.orderEmbOfFin hT with hf
  rw [← (Fin.consEquiv (fun _ : Fin (K + 1) => Fin n)).sum_comp, Fintype.sum_prod_type]
  have hin : ∀ p : Fin n, ∑ g : Fin K → Fin n,
      W n (K + 1) (Fin.cons p g) * ∏ s, (Fin.cons v (fun s => Pi.single (f s) 1) :
      Fin (K + 1) → Fin n → ℝ) s ((Fin.cons p g : Fin (K + 1) → Fin n) s) = if p ∈ T then 0 else v p := by
    intro p
    rw [Finset.sum_eq_single (fun s => f s)]
    · rw [Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, Pi.single_eq_same, prod_const_one, mul_one]
      have hr : p ∈ Set.range (fun s => f s) ↔ p ∈ T := by
        rw [show Set.range (fun s => f s) = (T : Set (Fin n)) from Finset.range_orderEmbOfFin T hT]
        simp
      by_cases hp : p ∈ T
      · rw [W_not, if_pos hp, zero_mul]
        rw [Fin.cons_injective_iff]
        exact fun h => h.1 (hr.2 hp)
      · rw [W_inj, if_neg hp, one_mul]
        rw [Fin.cons_injective_iff]
        exact ⟨fun h => hp (hr.1 h), f.injective⟩
    · intro g _ hg
      obtain ⟨s, hs⟩ := Function.ne_iff.1 hg
      rw [Finset.prod_eq_zero (mem_univ s.succ), mul_zero]
      simp [hs]
    · intro h; exact absurd (mem_univ _) h
  refine (Finset.sum_congr rfl fun p _ => hin p).trans ?_
  rw [eq_sub_iff_add_eq, ← Finset.sum_ite_mem_eq T, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  split_ifs <;> simp

/-- The witness form depends on all `n` variables. -/
lemma W_nondeg {n K : ℕ} (hK : 1 ≤ K) (hn : K + 1 ≤ n) (v : Fin n → ℝ)
    (h : ∀ y : Fin (K + 1) → Fin n → ℝ, y 0 = v → ∑ i, W n (K + 1) i * ∏ s, y s (i s) = 0) :
    v = 0 := by
  classical
  have h1 : ∀ T : Finset (Fin n), T.card = K → ∑ p ∈ T, v p = ∑ p, v p := by
    intro T hT
    have := h (Fin.cons v (fun s => Pi.single (T.orderEmbOfFin hT s) 1)) (Fin.cons_zero _ _)
    rw [W_units v T hT] at this
    linarith
  have h2 : ∀ p q, v p = v q := by
    intro p q
    by_cases hpq : p = q
    · rw [hpq]
    obtain ⟨T, hT, hc⟩ := Finset.exists_subset_card_eq (s := ({p, q} : Finset (Fin n))ᶜ) (n := K - 1)
      (by rw [card_compl, card_pair hpq, Fintype.card_fin]; omega)
    have hp : p ∉ T := fun h => by have := hT h; simp at this
    have hq : q ∉ T := fun h => by have := hT h; simp at this
    have a1 := h1 (insert p T) (by rw [card_insert_of_notMem hp]; omega)
    have a2 := h1 (insert q T) (by rw [card_insert_of_notMem hq]; omega)
    rw [sum_insert hp] at a1
    rw [sum_insert hq] at a2
    linarith
  obtain ⟨T, -, hc⟩ := Finset.exists_subset_card_eq (s := (univ : Finset (Fin n))) (n := K)
    (by rw [card_univ, Fintype.card_fin]; omega)
  funext p
  have a := h1 T hc
  rw [sum_congr rfl fun q _ => h2 q p, sum_congr (rfl : (univ : Finset (Fin n)) = univ) fun q _ => h2 q p] at a
  simp only [sum_const, card_univ, Fintype.card_fin, hc, nsmul_eq_mul] at a
  have hlt : (K : ℝ) < n := by exact_mod_cast hn
  have : ((n : ℝ) - K) * v p = 0 := by linarith
  rcases mul_eq_zero.1 this with h | h
  · linarith
  · simpa using h

/-- For `3 ≤ k ≤ n` the witness is not a weighted sum of `n` powers of linear forms. -/
lemma refute {n K : ℕ} (hn : K + 3 ≤ n) (m : ℕ) (a : Fin n → ℝ) (L : Matrix (Fin n) (Fin n) ℝ)
    (h : IsPowerSum (W n (K + 3)) n m a L) : False := by
  classical
  -- the exponent is `k`
  have hm : m = K + 3 := by
    have hpos : 0 < Q (W n (K + 3)) (fun _ => 1) := by
      unfold Q
      simp only [prod_const_one, mul_one]
      refine Finset.sum_pos' (fun i _ => ?_) ⟨Fin.castLE hn, mem_univ _, ?_⟩
      · by_cases hi : Function.Injective i
        · rw [W_inj hi]; exact zero_le_one
        · rw [W_not hi]
      · rw [W_inj (Fin.castLE_injective hn)]; exact one_pos
    have h2 : Q (W n (K + 3)) (fun _ => 2) = 2 ^ (K + 3) * Q (W n (K + 3)) (fun _ => 1) := by
      unfold Q
      simp only [prod_const_one, mul_one, prod_const, card_univ, Fintype.card_fin, Finset.mul_sum]
      exact sum_congr rfl fun i _ => by ring
    have h3 : Q (W n (K + 3)) (fun _ => 2) = 2 ^ m * Q (W n (K + 3)) (fun _ => 1) := by
      rw [h, h, Finset.mul_sum]
      refine sum_congr rfl fun j _ => ?_
      have : (fun _ : Fin n => (2 : ℝ)) = (2 : ℝ) • (fun _ => 1) := by ext; simp
      rw [this, mulVec_smul, Pi.smul_apply, smul_eq_mul, mul_pow]
      ring
    have h4 : (2 : ℝ) ^ (K + 3) = 2 ^ m := mul_right_cancel₀ hpos.ne' (h2.symm.trans h3)
    exact (pow_right_injective₀ (by norm_num : (0 : ℝ) < 2) (by norm_num) h4).symm
  subst hm
  have hp := polar (W n (K + 3)) (W_symm n (K + 3)).1 a L h
  -- no direction is killed by all weighted linear forms
  have hker : ∀ v : Fin n → ℝ, (∀ j, a j * (L *ᵥ v) j = 0) → v = 0 := by
    intro v hv
    refine W_nondeg (K := K + 2) (by omega) hn v fun y hy => ?_
    rw [hp y]
    refine sum_eq_zero fun j _ => ?_
    rw [Fin.prod_univ_succ, hy, ← mul_assoc, hv, zero_mul]
  have hinj : Function.Injective (Matrix.mulVecLin L) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    refine hker v fun j => ?_
    have : (L *ᵥ v) j = 0 := congrFun hv j
    rw [this, mul_zero]
  have hsurj := LinearMap.injective_iff_surjective.1 hinj
  obtain ⟨o, ho⟩ := hsurj (fun _ => 1)
  have p : Fin n := ⟨0, by omega⟩
  have hcol : ∀ j, L j p = 0 := by
    intro j
    obtain ⟨u, hu⟩ := hsurj (Pi.single j 1)
    have haj : a j ≠ 0 := by
      intro h0
      have : u = 0 := hker u fun j' => by
        have e : (L *ᵥ u) j' = (Pi.single j 1 : Fin n → ℝ) j' := congrFun hu j'
        rw [e]
        by_cases hj : j' = j
        · subst hj; rw [h0, zero_mul]
        · rw [Pi.single_eq_of_ne hj, mul_zero]
      rw [this, map_zero] at hu
      have := congrFun hu j
      simp at this
    have hy := hp (Fin.cons (Pi.single p 1) (Fin.cons (Pi.single p 1) (Fin.cons u fun _ => o)))
    have hl : ∑ i, W n (K + 3) i * ∏ s, (Fin.cons (Pi.single p 1) (Fin.cons (Pi.single p 1)
        (Fin.cons u fun _ => o)) : Fin (K + 3) → Fin n → ℝ) s (i s) = 0 := by
      refine sum_eq_zero fun i _ => ?_
      by_cases hi : Function.Injective i
      · have h01 : i 0 ≠ i (Fin.succ 0) := fun e => Fin.succ_ne_zero _ (hi e).symm
        rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        by_cases h0 : i 0 = p
        · rw [Pi.single_eq_of_ne (i := p) (i' := i (Fin.succ 0)) (fun e => h01 (h0.trans e.symm))]
          simp
        · rw [Pi.single_eq_of_ne h0]
          simp
      · rw [W_not hi, zero_mul]
    rw [hl] at hy
    have eo : ∀ j', (L *ᵥ o) j' = 1 := fun j' => congrFun ho j'
    have eu : ∀ j', (L *ᵥ u) j' = (Pi.single j 1 : Fin n → ℝ) j' := fun j' => congrFun hu j'
    simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, eo, eu, prod_const_one, mul_one,
      mulVec_single_one, Matrix.col_apply] at hy
    rw [Finset.sum_eq_single j] at hy
    · rw [Pi.single_eq_same, mul_one] at hy
      have := hy.symm
      simpa [haj] using this
    · intro j' _ hj
      rw [Pi.single_eq_of_ne hj]; simp
    · intro h; exact absurd (mem_univ _) h
  have : (Pi.single p 1 : Fin n → ℝ) = 0 := hker _ fun j => by
    rw [mulVec_single_one, Matrix.col_apply, hcol, mul_zero]
  have := congrFun this p
  simp at this

/-- `n < k`: the form is zero. -/
lemma case_big {n k : ℕ} (hk : n < k) (A : (Fin k → Fin n) → ℝ) (hA : IsSymmZeroDiag A) :
    ∃ (m : ℕ) (a : Fin n → ℝ) (L : Matrix (Fin n) (Fin n) ℝ), IsPowerSum A n m a L := by
  refine ⟨0, 0, 0, fun x => ?_⟩
  unfold Q
  simp only [Pi.zero_apply, zero_mul, sum_const_zero]
  refine sum_eq_zero fun i _ => ?_
  obtain ⟨s, t, hst, he⟩ := Fintype.exists_ne_map_eq_of_card_lt i (by simpa using hk)
  rcases lt_or_gt_of_ne hst with h | h
  · rw [hA.2 i s t h he, zero_mul]
  · rw [hA.2 i t s h he.symm, zero_mul]

end OMA.P_mo_337658_c2

open OMA.S_mo_337658_c2 OMA.P_mo_337658_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_337658_c2.main := by
  refine ⟨fun n k hk => ⟨fun h => ?_, fun h A hA => ?_⟩, fun n k A _ => part2 n k A⟩
  · by_contra hc
    push Not at hc
    obtain ⟨K, rfl⟩ : ∃ K, k = K + 3 := ⟨k - 3, by omega⟩
    obtain ⟨m, a, L, hL⟩ := h (W n (K + 3)) (W_symm n (K + 3))
    exact refute hc.2 m a L hL
  · rcases h with h | h
    · obtain rfl | rfl : k = 1 ∨ k = 2 := by omega
      · exact case1 n A
      · exact case2 n A
    · exact case_big h A hA
