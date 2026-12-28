import OMAReductions.R_mo_242896_R1_H2_R1

-- Proof of mo-242896.R1.H2.R1.H2
-- Shift by a basepoint x0 to obtain a pointwise limit kernel K(x, y) whose
-- finite Gram matrices are positive semidefinite, then build an isometric
-- realization on an enumeration of X by finite-dimensional Gram-Schmidt
-- (Riesz representation on the span of previous vectors plus a new coordinate).

open Filter Finset
open scoped Topology BigOperators

private lemma disc_nonneg {a b p : ℝ} (ha_nn : 0 ≤ a)
    (h : ∀ t : ℝ, 0 ≤ p + 2 * t * b + t ^ 2 * a) : b ^ 2 ≤ p * a := by
  by_cases ha : a = 0
  · subst ha
    have hb : b = 0 := by
      by_contra hne
      have ht := h (-(p + 1) / (2 * b))
      have hne2 : 2 * b ≠ 0 := mul_ne_zero (by norm_num) hne
      have hsimp : p + 2 * (-(p + 1) / (2 * b)) * b + (-(p + 1) / (2 * b)) ^ 2 * 0 = -1 := by
        field_simp [hne2]
        ring
      linarith
    simp [hb]
  · have ha_pos : 0 < a := lt_of_le_of_ne ha_nn (Ne.symm ha)
    have ht := h (-b / a)
    have hmul : 0 ≤ a * (p + 2 * (-b / a) * b + (-b / a) ^ 2 * a) :=
      mul_nonneg ha_pos.le ht
    have hsimp : a * (p + 2 * (-b / a) * b + (-b / a) ^ 2 * a) = p * a - b ^ 2 := by
      field_simp [ha]
      ring
    linarith

private lemma ip_range_add (u v : ℕ → ℝ) (m : ℕ) :
    (∑ k ∈ range (m + 1), u k * v k) = (∑ k ∈ range m, u k * v k) + u m * v m :=
  Finset.sum_range_succ (fun k => u k * v k) m

private lemma step_gram (m : ℕ) (K : Fin (m + 1) → Fin (m + 1) → ℝ)
    (hK_symm : ∀ i j, K i j = K j i)
    (hK_nn : ∀ i, 0 ≤ K i i)
    (hK_psd : ∀ c : Fin m → ℝ, 0 ≤ ∑ i : Fin m, ∑ j : Fin m, c i * c j * K i.castSucc j.castSucc)
    (hK_cs : ∀ c : Fin m → ℝ,
      (∑ i : Fin m, c i * K (Fin.last m) i.castSucc) ^ 2 ≤
        K (Fin.last m) (Fin.last m) * (∑ i : Fin m, ∑ j : Fin m, c i * c j * K i.castSucc j.castSucc))
    (F : Fin m → (ℕ → ℝ))
    (hsupp : ∀ i : Fin m, ∀ k : ℕ, i.val < k → F i k = 0)
    (hgram : ∀ i j : Fin m, (∑ k ∈ range m, F i k * F j k) = K i.castSucc j.castSucc) :
    ∃ w : ℕ → ℝ, (∀ k : ℕ, m < k → w k = 0) ∧
      (∀ j : Fin m, (∑ k ∈ range (m + 1), w k * F j k) = K (Fin.last m) j.castSucc) ∧
      (∑ k ∈ range (m + 1), w k * w k) = K (Fin.last m) (Fin.last m) := by
  let E := EuclideanSpace ℝ (Fin m)
  let u : Fin m → E := fun i => WithLp.toLp 2 (fun k : Fin m => F i k.val)
  have hu_ip : ∀ i j : Fin m, @inner ℝ E _ (u i) (u j) = K i.castSucc j.castSucc := by
    intro i j
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    change (∑ k : Fin m, F j k.val * F i k.val) = K i.castSucc j.castSucc
    rw [Fin.sum_univ_eq_sum_range (fun k => F j k * F i k)]
    have := hgram j i
    rw [hK_symm j.castSucc i.castSucc] at this
    exact this
  let T : (Fin m → ℝ) →ₗ[ℝ] E :=
    { toFun := fun c => ∑ i : Fin m, c i • u i
      map_add' := fun c d => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r c => by simp [mul_smul, Finset.smul_sum] }
  let L : (Fin m → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun c => ∑ i : Fin m, c i * K (Fin.last m) i.castSucc
      map_add' := fun c d => by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun r c => by simp [mul_assoc, Finset.mul_sum] }
  have hT_norm : ∀ c : Fin m → ℝ,
      @inner ℝ E _ (T c) (T c) =
        ∑ i : Fin m, ∑ j : Fin m, c i * c j * K i.castSucc j.castSucc := by
    intro c
    change @inner ℝ E _ (∑ i : Fin m, c i • u i) (∑ j : Fin m, c j • u j) = _
    rw [sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [real_inner_smul_left, real_inner_smul_right, hu_ip i j]
    ring
  have hker : LinearMap.ker T ≤ LinearMap.ker L := by
    intro c hc
    rw [LinearMap.mem_ker] at hc ⊢
    have h0 : ∑ i : Fin m, ∑ j : Fin m, c i * c j * K i.castSucc j.castSucc = 0 := by
      rw [← hT_norm c, hc, inner_zero_left]
    have hcs := hK_cs c
    rw [h0, mul_zero] at hcs
    have hsq0 : (L c) ^ 2 = 0 := le_antisymm hcs (sq_nonneg _)
    exact sq_eq_zero_iff.mp hsq0
  let S : Submodule ℝ E := LinearMap.range T
  have hrange_eq : LinearMap.range T = S := rfl
  let phi_q : ((Fin m → ℝ) ⧸ LinearMap.ker T) →ₗ[ℝ] ℝ := Submodule.liftQ (LinearMap.ker T) L hker
  let e_iso : ((Fin m → ℝ) ⧸ LinearMap.ker T) ≃ₗ[ℝ] S := T.quotKerEquivRange
  let phi : S →ₗ[ℝ] ℝ := phi_q.comp e_iso.symm.toLinearMap
  have hphi_apply : ∀ c : Fin m → ℝ, phi ⟨T c, ⟨c, rfl⟩⟩ = L c := by
    intro c
    have he : e_iso (Submodule.Quotient.mk c) = ⟨T c, ⟨c, rfl⟩⟩ := rfl
    have hsym : e_iso.symm ⟨T c, ⟨c, rfl⟩⟩ = Submodule.Quotient.mk c := by
      rw [← he]; exact e_iso.symm_apply_apply _
    simp [phi, hsym, phi_q]
  let phiC : S →L[ℝ] ℝ := phi.toContinuousLinearMap
  let v : S := (InnerProductSpace.toDual ℝ S).symm phiC
  have hv_ip : ∀ z : S, @inner ℝ E _ v.val z.val = phi z := by
    intro z
    change @inner ℝ S _ v z = phiC z
    exact InnerProductSpace.toDual_symm_apply
  have hv_u : ∀ j : Fin m, @inner ℝ E _ v.val (u j) = K (Fin.last m) j.castSucc := by
    intro j
    let cj : Fin m → ℝ := fun i => if i = j then 1 else 0
    have hTj : T cj = u j := by simp [T, cj]
    have hLj : L cj = K (Fin.last m) j.castSucc := by simp [L, cj]
    have hmem : u j ∈ S := ⟨cj, hTj⟩
    have h := hv_ip ⟨u j, hmem⟩
    have hsub : (⟨u j, hmem⟩ : S) = ⟨T cj, ⟨cj, rfl⟩⟩ := Subtype.ext hTj.symm
    rw [hsub, hphi_apply cj, hLj] at h
    simpa [hTj] using h
  have hv_le : @inner ℝ E _ v.val v.val ≤ K (Fin.last m) (Fin.last m) := by
    obtain ⟨cv, hcv⟩ := v.property
    have hv_eq : @inner ℝ E _ v.val v.val = L cv := by
      have h := hv_ip v
      have hsub : v = ⟨T cv, ⟨cv, rfl⟩⟩ := Subtype.ext hcv.symm
      rw [h]
      conv_lhs => rw [hsub]
      exact hphi_apply cv
    have hcs := hK_cs cv
    change (L cv) ^ 2 ≤ K (Fin.last m) (Fin.last m) * (∑ i : Fin m, ∑ j : Fin m, cv i * cv j * K i.castSucc j.castSucc) at hcs
    rw [← hT_norm cv, hcv, hv_eq] at hcs
    have hL_nn : 0 ≤ L cv := by rw [← hv_eq]; exact real_inner_self_nonneg
    rw [hv_eq]
    by_cases hz : L cv = 0
    · rw [hz]; exact hK_nn (Fin.last m)
    · have hp : 0 < L cv := lt_of_le_of_ne hL_nn (Ne.symm hz)
      have hdiv : L cv * L cv ≤ K (Fin.last m) (Fin.last m) * L cv := by simpa [sq] using hcs
      exact le_of_mul_le_mul_right hdiv hp
  let alpha : ℝ := Real.sqrt (K (Fin.last m) (Fin.last m) - @inner ℝ E _ v.val v.val)
  let w : ℕ → ℝ := fun k =>
    if hk : k < m then v.val.ofLp ⟨k, hk⟩ else if k = m then alpha else 0
  refine ⟨w, ?_, ?_, ?_⟩
  · intro k hk
    have h1 : ¬ k < m := by omega
    have h2 : k ≠ m := by omega
    simp [w, h1, h2]
  · intro j
    rw [ip_range_add]
    have hFj_m : F j m = 0 := hsupp j m j.isLt
    rw [hFj_m, mul_zero, add_zero]
    rw [← Fin.sum_univ_eq_sum_range (fun k => w k * F j k)]
    have heq : (∑ k : Fin m, w k.val * F j k.val) = @inner ℝ E _ v.val (u j) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      change (∑ k : Fin m, w k.val * F j k.val) = ∑ k : Fin m, F j k.val * v.val.ofLp k
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [w, k.isLt, mul_comm]
    rw [heq, hv_u j]
  · rw [ip_range_add]
    have hwm : w m = alpha := by simp [w]
    rw [hwm]
    have hfirst : (∑ k ∈ range m, w k * w k) = @inner ℝ E _ v.val v.val := by
      rw [← Fin.sum_univ_eq_sum_range (fun k => w k * w k)]
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      change (∑ k : Fin m, w k.val * w k.val) = ∑ k : Fin m, v.val.ofLp k * v.val.ofLp k
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [w, k.isLt]
    rw [hfirst]
    have halpha : alpha * alpha = K (Fin.last m) (Fin.last m) - @inner ℝ E _ v.val v.val :=
      Real.mul_self_sqrt (sub_nonneg.mpr hv_le)
    rw [halpha]
    ring

private lemma build_seq (K : ℕ → ℕ → ℝ)
    (hK_symm : ∀ i j, K i j = K j i)
    (hK_nn : ∀ i, 0 ≤ K i i)
    (hK_psd : ∀ (m : ℕ) (c : Fin m → ℝ),
      0 ≤ ∑ i : Fin m, ∑ j : Fin m, c i * c j * K i.val j.val)
    (hK_cs : ∀ (m : ℕ) (c : Fin m → ℝ),
      (∑ i : Fin m, c i * K m i.val) ^ 2 ≤
        K m m * (∑ i : Fin m, ∑ j : Fin m, c i * c j * K i.val j.val)) :
    ∃ G : ℕ → (ℕ → ℝ),
      (∀ i k : ℕ, i < k → G i k = 0) ∧
      (∀ i j : ℕ, (∑ k ∈ range (max i j + 1), G i k * G j k) = K i j) := by
  let P (m : ℕ) :=
    { F : Fin m → (ℕ → ℝ) //
      (∀ i : Fin m, ∀ k : ℕ, i.val < k → F i k = 0) ∧
      (∀ i j : Fin m, (∑ k ∈ range m, F i k * F j k) = K i.val j.val) }
  have step : ∀ m : ℕ, (prev : P m) →
      { next : P (m + 1) // ∀ i : Fin m, next.val i.castSucc = prev.val i } := by
    intro m prev
    let Km : Fin (m + 1) → Fin (m + 1) → ℝ := fun a b => K a.val b.val
    have hex := step_gram m Km (fun a b => hK_symm a.val b.val) (fun a => hK_nn a.val)
      (fun c => hK_psd m c) (fun c => hK_cs m c) prev.val prev.property.1 prev.property.2
    let w := Classical.choose hex
    have hw := Classical.choose_spec hex
    let F' : Fin (m + 1) → (ℕ → ℝ) := Fin.snoc prev.val w
    refine ⟨⟨F', ?_, ?_⟩, fun i => by simp [F']⟩
    · intro i
      refine Fin.lastCases ?_ ?_ i
      · intro k hk
        simp only [F', Fin.snoc_last]
        exact hw.1 k hk
      · intro j k hk
        simp only [F', Fin.snoc_castSucc]
        exact prev.property.1 j k hk
    · intro i j
      refine Fin.lastCases ?_ ?_ i
      · refine Fin.lastCases ?_ ?_ j
        · simp only [F', Fin.snoc_last]
          exact hw.2.2
        · intro b
          simp only [F', Fin.snoc_last, Fin.snoc_castSucc]
          exact hw.2.1 b
      · intro a
        refine Fin.lastCases ?_ ?_ j
        · simp only [F', Fin.snoc_last, Fin.snoc_castSucc]
          have h := hw.2.1 a
          change (∑ k ∈ range (m + 1), w k * prev.val a k) = K m a.val at h
          rw [hK_symm m a.val] at h
          change (∑ x ∈ range (m + 1), prev.val a x * w x) = K a.val m
          rw [show (∑ x ∈ range (m + 1), prev.val a x * w x) =
            ∑ k ∈ range (m + 1), w k * prev.val a k from Finset.sum_congr rfl fun _ _ => mul_comm _ _]
          exact h
        · intro b
          simp only [F', Fin.snoc_castSucc]
          rw [ip_range_add, prev.property.1 a m a.isLt, zero_mul, add_zero]
          exact prev.property.2 a b
  let seq : ∀ m : ℕ, P m := Nat.rec
    ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
    (fun m prev => (step m prev).val)
  have hcompat : ∀ {m n : ℕ} (hmn : m ≤ n) (i : Fin m),
      (seq n).val ⟨i.val, lt_of_lt_of_le i.isLt hmn⟩ = (seq m).val i := by
    intro m n hmn
    induction n, hmn using Nat.le_induction with
    | base => intro i; rfl
    | succ n hmn ih =>
      intro i
      have hs := (step n (seq n)).property ⟨i.val, lt_of_lt_of_le i.isLt hmn⟩
      exact hs.trans (ih i)
  let G : ℕ → (ℕ → ℝ) := fun i => (seq (i + 1)).val ⟨i, Nat.lt_succ_self i⟩
  refine ⟨G, ?_, ?_⟩
  · intro i k hk
    exact (seq (i + 1)).property.1 ⟨i, Nat.lt_succ_self i⟩ k hk
  · intro i j
    let m := max i j + 1
    have hi : i < m := by omega
    have hj : j < m := by omega
    have hGi : (seq m).val ⟨i, hi⟩ = G i := hcompat (Nat.succ_le_of_lt hi) ⟨i, Nat.lt_succ_self i⟩
    have hGj : (seq m).val ⟨j, hj⟩ = G j := hcompat (Nat.succ_le_of_lt hj) ⟨j, Nat.lt_succ_self j⟩
    have hg := (seq m).property.2 ⟨i, hi⟩ ⟨j, hj⟩
    rw [hGi, hGj] at hg
    exact hg

theorem OMA.solution : OMA.R_mo_242896_R1_H2_R1.H2 := by
  intro X hcnt f d hlim
  by_cases hne : IsEmpty X
  · exact ⟨fun x => isEmptyElim x, fun x => isEmptyElim x⟩
  have : Nonempty X := not_isEmpty_iff.mp hne
  let x0 : X := Classical.arbitrary X
  obtain ⟨s, hs⟩ := exists_surjective_nat X
  let g : ℕ → X → lp (fun _ : ℕ => ℝ) 2 := fun n x => f n x - f n x0
  let K : X → X → ℝ := fun x y => (d (x, x0) ^ 2 + d (y, x0) ^ 2 - d (x, y) ^ 2) / 2
  have hd_nn : ∀ x y : X, 0 ≤ d (x, y) := fun x y =>
    ge_of_tendsto (hlim x y) (Eventually.of_forall fun n => norm_nonneg _)
  have hd_symm : ∀ x y : X, d (x, y) = d (y, x) := by
    intro x y
    have h1 := hlim x y
    have h2 : Tendsto (fun n => ‖f n x - f n y‖) atTop (𝓝 (d (y, x))) := by
      simpa only [norm_sub_rev] using hlim y x
    exact tendsto_nhds_unique h1 h2
  have hd_self : ∀ x : X, d (x, x) = 0 := by
    intro x
    have h0 : Tendsto (fun n => ‖f n x - f n x‖) atTop (𝓝 0) := by
      simp
    exact tendsto_nhds_unique (hlim x x) h0
  have hK_symm : ∀ x y : X, K x y = K y x := by
    intro x y; simp only [K, hd_symm x y]; ring
  have hK_self : ∀ x : X, K x x = d (x, x0) ^ 2 := by
    intro x; simp [K, hd_self x]
  have hK_nn : ∀ x : X, 0 ≤ K x x := fun x => by rw [hK_self]; positivity
  have hK_lim : ∀ x y : X,
      Tendsto (fun n => @inner ℝ _ _ (g n x) (g n y)) atTop (𝓝 (K x y)) := by
    intro x y
    have heq : ∀ n : ℕ, @inner ℝ _ _ (g n x) (g n y) =
        (‖f n x - f n x0‖ ^ 2 + ‖f n y - f n x0‖ ^ 2 - ‖f n x - f n y‖ ^ 2) / 2 := by
      intro n
      have hsub : g n x - g n y = f n x - f n y := by simp [g]
      have hnsq := norm_sub_sq_real (g n x) (g n y)
      rw [hsub] at hnsq
      linarith
    simp_rw [heq]
    exact ((((hlim x x0).pow 2).add ((hlim y x0).pow 2)).sub ((hlim x y).pow 2)).div_const 2
  have hgram_lim : ∀ (m : ℕ) (c : Fin m → ℝ),
      Tendsto (fun n => ∑ i : Fin m, ∑ j : Fin m, c i * c j * @inner ℝ _ _ (g n (s i.val)) (g n (s j.val)))
        atTop (𝓝 (∑ i : Fin m, ∑ j : Fin m, c i * c j * K (s i.val) (s j.val))) := by
    intro m c
    refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
    exact (hK_lim (s i.val) (s j.val)).const_mul (c i * c j)
  have hgram_eq : ∀ (m : ℕ) (c : Fin m → ℝ) (n : ℕ),
      (∑ i : Fin m, ∑ j : Fin m, c i * c j * @inner ℝ _ _ (g n (s i.val)) (g n (s j.val))) =
        ‖∑ i : Fin m, c i • g n (s i.val)‖ ^ 2 := by
    intro m c n
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [real_inner_smul_left, real_inner_smul_right]
    ring
  have hK_psd : ∀ (m : ℕ) (c : Fin m → ℝ),
      0 ≤ ∑ i : Fin m, ∑ j : Fin m, c i * c j * K (s i.val) (s j.val) := by
    intro m c
    refine ge_of_tendsto (hgram_lim m c) (Eventually.of_forall fun n => ?_)
    rw [hgram_eq m c n]
    positivity
  have hK_cs : ∀ (m : ℕ) (c : Fin m → ℝ),
      (∑ i : Fin m, c i * K (s m) (s i.val)) ^ 2 ≤
        K (s m) (s m) * (∑ i : Fin m, ∑ j : Fin m, c i * c j * K (s i.val) (s j.val)) := by
    intro m c
    refine disc_nonneg (hK_psd m c) fun t => ?_
    have hl : Tendsto (fun n =>
        @inner ℝ _ _ (g n (s m)) (g n (s m)) +
          2 * t * (∑ i : Fin m, c i * @inner ℝ _ _ (g n (s m)) (g n (s i.val))) +
          t ^ 2 * (∑ i : Fin m, ∑ j : Fin m, c i * c j * @inner ℝ _ _ (g n (s i.val)) (g n (s j.val))))
        atTop (𝓝 (K (s m) (s m) +
          2 * t * (∑ i : Fin m, c i * K (s m) (s i.val)) +
          t ^ 2 * (∑ i : Fin m, ∑ j : Fin m, c i * c j * K (s i.val) (s j.val)))) := by
      refine ((hK_lim (s m) (s m)).add ?_).add ((hgram_lim m c).const_mul (t ^ 2))
      exact (tendsto_finsetSum _ fun i _ => (hK_lim (s m) (s i.val)).const_mul (c i)).const_mul (2 * t)
    refine ge_of_tendsto hl (Eventually.of_forall fun n => ?_)
    have hnn : 0 ≤ ‖g n (s m) + t • ∑ i : Fin m, c i • g n (s i.val)‖ ^ 2 := sq_nonneg _
    rw [norm_add_sq_real, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      real_inner_smul_right, inner_sum, ← real_inner_self_eq_norm_sq,
      ← hgram_eq m c n] at hnn
    have hmid : (∑ i : Fin m, @inner ℝ _ _ (g n (s m)) (c i • g n (s i.val))) =
        ∑ i : Fin m, c i * @inner ℝ _ _ (g n (s m)) (g n (s i.val)) :=
      Finset.sum_congr rfl fun i _ => real_inner_smul_right _ _ _
    rw [hmid] at hnn
    linarith
  obtain ⟨G, hG_supp, hG_gram⟩ := build_seq (fun i j => K (s i) (s j))
    (fun i j => hK_symm (s i) (s j))
    (fun i => hK_nn (s i))
    hK_psd hK_cs
  have hmem : ∀ i : ℕ, Memℓp (G i) 2 := by
    intro i
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
    refine summable_of_ne_finset_zero (s := range (i + 1)) fun k hk => ?_
    have hgt : i < k := by rw [Finset.mem_range] at hk; omega
    simp [hG_supp i k hgt]
  let H : ℕ → lp (fun _ : ℕ => ℝ) 2 := fun i => ⟨G i, hmem i⟩
  have hH_ip : ∀ i j : ℕ, @inner ℝ _ _ (H i) (H j) = K (s i) (s j) := by
    intro i j
    rw [lp.inner_eq_tsum]
    have hsum : (∑' k : ℕ, @inner ℝ ℝ _ ((H i) k) ((H j) k)) =
        ∑ k ∈ range (max i j + 1), G i k * G j k := by
      rw [tsum_eq_sum (s := range (max i j + 1))]
      · refine Finset.sum_congr rfl fun k _ => ?_
        change G j k * G i k = G i k * G j k
        ring
      · intro k hk
        have hgt : max i j < k := by rw [Finset.mem_range] at hk; omega
        have hi_lt : i < k := lt_of_le_of_lt (le_max_left i j) hgt
        change G j k * G i k = 0
        rw [hG_supp i k hi_lt, mul_zero]
    rw [hsum, hG_gram i j]
  let F : X → lp (fun _ : ℕ => ℝ) 2 := fun x => H (Classical.choose (hs x))
  refine ⟨F, fun x y => ?_⟩
  let ix := Classical.choose (hs x)
  let iy := Classical.choose (hs y)
  have hx : s ix = x := Classical.choose_spec (hs x)
  have hy : s iy = y := Classical.choose_spec (hs y)
  have hsq : ‖F x - F y‖ ^ 2 = d (x, y) ^ 2 := by
    rw [norm_sub_sq_real, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    change @inner ℝ _ _ (H ix) (H ix) - 2 * @inner ℝ _ _ (H ix) (H iy) + @inner ℝ _ _ (H iy) (H iy) = d (x, y) ^ 2
    rw [hH_ip ix ix, hH_ip ix iy, hH_ip iy iy, hx, hy, hK_self x, hK_self y]
    simp only [K]
    ring
  nlinarith [norm_nonneg (F x - F y), hd_nn x y]
