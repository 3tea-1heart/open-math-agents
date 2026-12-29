import OMAStatements.S_mo_447673_c2
namespace OMA.P_mo_447673_c2
open Finset

/-- One Rolle step. -/
lemma step {ι : Type*} [DecidableEq ι] (s : Finset ι) (k c : ι → ℝ) (p : ℝ) (i0 : ι)
    (hp : p ≠ 0) (u v : ℝ) (huv : u < v)
    (hu0 : 0 < u + c i0) (hu : ∀ i ∈ s, 0 ≤ u + c i) (hcase : 0 ≤ p ∨ ∀ i ∈ s, 0 < u + c i)
    (h1 : ∑ i ∈ s, k i * (u + c i) ^ p = 0) (h2 : ∑ i ∈ s, k i * (v + c i) ^ p = 0) :
    ∃ y, u < y ∧ y < v ∧ ∑ i ∈ s.erase i0, k i * (c i0 - c i) * (y + c i) ^ (p - 1) = 0 := by
  have hd : ∀ y ∈ Set.Ioo u v, HasDerivAt
      (fun x => (x + c i0) ^ (-p) * ∑ i ∈ s, k i * (x + c i) ^ p)
      ((1 * (-p) * (y + c i0) ^ (-p - 1)) * (∑ i ∈ s, k i * (y + c i) ^ p)
        + (y + c i0) ^ (-p) * ∑ i ∈ s, k i * (1 * p * (y + c i) ^ (p - 1))) y := by
    intro y hy
    refine HasDerivAt.mul ?_ ?_
    · exact ((hasDerivAt_id' y).add_const _).rpow_const (Or.inl (by linarith [hy.1]))
    · refine HasDerivAt.fun_sum fun i hi => HasDerivAt.const_mul _ ?_
      exact ((hasDerivAt_id' y).add_const _).rpow_const
        (Or.inl (by linarith [hy.1, hu i hi]))
  obtain ⟨y, hy, hy0⟩ := exists_hasDerivAt_eq_zero huv (f := fun x => (x + c i0) ^ (-p) * ∑ i ∈ s, k i * (x + c i) ^ p) (by
    refine ContinuousOn.mul ?_ ?_
    · refine ContinuousOn.rpow_const (by fun_prop) fun x hx => Or.inl (by linarith [hx.1])
    · refine continuousOn_finsetSum _ fun i hi => ContinuousOn.mul continuousOn_const ?_
      refine ContinuousOn.rpow_const (by fun_prop) fun x hx => ?_
      rcases hcase with h | h
      · exact Or.inr h
      · exact Or.inl (by linarith [hx.1, h i hi])) (by simp only [h1, h2, mul_zero]) hd
  refine ⟨y, hy.1, hy.2, ?_⟩
  have hpos : 0 < y + c i0 := by linarith [hy.1]
  have e1 : (y + c i0) ^ (-p) = (y + c i0) ^ (-p - 1) * (y + c i0) := by
    rw [← Real.rpow_add_one hpos.ne']; congr 1; ring
  have key : (y + c i0) ^ (-p - 1) * p * ∑ i ∈ s, k i * (c i0 - c i) * (y + c i) ^ (p - 1) = 0 := by
    rw [← hy0, e1, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : 0 < y + c i := by linarith [hy.1, hu i hi]
    have e2 : (y + c i) ^ p = (y + c i) ^ (p - 1) * (y + c i) := by
      rw [← Real.rpow_add_one hi'.ne']; congr 1; ring
    rw [e2]; ring
  have h3 := (mul_eq_zero.1 key).resolve_left (mul_ne_zero (Real.rpow_pos_of_pos hpos _).ne' hp)
  by_cases h : i0 ∈ s
  · rw [← Finset.add_sum_erase _ _ h] at h3; simpa using h3
  · rwa [Finset.erase_eq_of_notMem h]

/-- Rolle step for a whole strictly increasing family. -/
lemma steps {ι : Type*} [DecidableEq ι] (s : Finset ι) (k c : ι → ℝ) (p : ℝ) (i0 : ι)
    (hp : p ≠ 0) (m : ℕ) (x : Fin (m + 1) → ℝ) (hx : StrictMono x)
    (hu0 : ∀ j, 0 < x j + c i0) (hu : ∀ j, ∀ i ∈ s, 0 ≤ x j + c i)
    (hcase : 0 ≤ p ∨ ∀ j, ∀ i ∈ s, 0 < x j + c i)
    (h : ∀ j, ∑ i ∈ s, k i * (x j + c i) ^ p = 0) :
    ∃ y : Fin m → ℝ, StrictMono y ∧ (∀ j, ∀ i ∈ s, 0 < y j + c i) ∧
      ∀ j, ∑ i ∈ s.erase i0, k i * (c i0 - c i) * (y j + c i) ^ (p - 1) = 0 := by
  have := fun j : Fin m => step s k c p i0 hp (x j.castSucc) (x j.succ)
    (hx Fin.castSucc_lt_succ) (hu0 _) (hu _) (hcase.imp id fun h => h _) (h _) (h _)
  choose y h1 h2 h3 using this
  refine ⟨y, fun i j hij => ?_, fun j i hi => by linarith [h1 j, hu j.castSucc i hi], h3⟩
  have : x i.succ ≤ x j.castSucc := hx.monotone (by
    rw [Fin.le_def]; simp only [Fin.val_succ, Fin.val_castSucc]; exact hij)
  linarith [h1 j, h2 i]

lemma core {ι : Type*} [DecidableEq ι] (c : ι → ℝ) : ∀ (m : ℕ) (s : Finset ι) (k : ι → ℝ) (p : ℝ)
    (x : Fin m → ℝ), Set.InjOn c s → (∀ q : ℕ, p ≠ q) → StrictMono x →
    (∀ j, ∀ i ∈ s, 0 < x j + c i) → (∃ i ∈ s, k i ≠ 0) →
    (∀ j, ∑ i ∈ s, k i * (x j + c i) ^ p = 0) → m < s.card := by
  intro m
  induction m with
  | zero => rintro s k p x - - - - ⟨i, hi, -⟩ -; exact Finset.card_pos.2 ⟨i, hi⟩
  | succ m ih =>
    rintro s k p x hc hp hx hpos ⟨i0, hi0, hk0⟩ h
    obtain ⟨y, hy, hy1, hy2⟩ := steps s k c p i0 (by simpa using hp 0) m x hx
      (fun j => hpos j i0 hi0) (fun j i hi => (hpos j i hi).le) (Or.inr hpos) h
    by_cases hex : ∃ i ∈ s.erase i0, k i ≠ 0
    · obtain ⟨i, hi, hki⟩ := hex
      have := ih (s.erase i0) (fun i => k i * (c i0 - c i)) (p - 1) y
        (hc.mono (by simp)) (fun q hq => hp (q + 1) (by push_cast; linarith)) hy
        (fun j i hi => hy1 j i (Finset.mem_of_mem_erase hi))
        ⟨i, hi, mul_ne_zero hki (sub_ne_zero.2 fun e =>
          (Finset.ne_of_mem_erase hi) (hc (Finset.mem_of_mem_erase hi) hi0 e.symm))⟩ hy2
      rw [Finset.card_erase_of_mem hi0] at this
      omega
    · push Not at hex
      have h0 := h 0
      rw [← Finset.add_sum_erase _ _ hi0, Finset.sum_eq_zero (fun i hi => by rw [hex i hi, zero_mul]),
        add_zero] at h0
      exact absurd h0 (mul_ne_zero hk0 (Real.rpow_pos_of_pos (hpos 0 i0 hi0) _).ne')

lemma core' {ι : Type*} [DecidableEq ι] (c : ι → ℝ) (Z : Finset ℝ) (s : Finset ι) (k : ι → ℝ) (p : ℝ)
    (hc : Set.InjOn c s) (hp : ∀ q : ℕ, p ≠ q) (hpos : ∀ x ∈ Z, ∀ i ∈ s, 0 < x + c i)
    (hk : ∃ i ∈ s, k i ≠ 0) (h : ∀ x ∈ Z, ∑ i ∈ s, k i * (x + c i) ^ p = 0) : Z.card < s.card :=
  core c Z.card s k p (Z.orderEmbOfFin rfl) hc hp (Z.orderEmbOfFin rfl).strictMono
    (fun j => hpos _ (Z.orderEmbOfFin_mem rfl j)) hk (fun j => h _ (Z.orderEmbOfFin_mem rfl j))

lemma half_ne (q : ℕ) : (1 / 2 : ℝ) ≠ q := by
  intro h
  have : (1 : ℝ) = ((2 * q : ℕ) : ℝ) := by push_cast; linarith
  have := Nat.cast_injective (R := ℝ) (by simpa using this : ((1 : ℕ) : ℝ) = ((2 * q : ℕ) : ℝ))
  omega

lemma neghalf_ne (q : ℕ) : (1 / 2 - 1 : ℝ) ≠ q := by
  have : (0 : ℝ) ≤ q := q.cast_nonneg
  intro h; linarith

/-- Upper bound for f; the endpoint is allowed. -/
lemma boundF {ι : Type*} [DecidableEq ι] (a : ι → ℝ) (ha : Function.Injective a) (Z : Finset ℝ)
    (s : Finset ι) (k : ι → ℝ) (i0 : ι) (hi0 : i0 ∈ s) (h0 : ∀ x ∈ Z, a i0 < x)
    (hZ : ∀ x ∈ Z, ∀ i ∈ s, a i ≤ x) (hk : ∃ i ∈ s, k i ≠ 0)
    (h : ∀ x ∈ Z, ∑ i ∈ s, k i * √(x - a i) = 0) : Z.card < s.card := by
  obtain hm | ⟨m, hm⟩ : Z.card = 0 ∨ ∃ m, Z.card = m + 1 := by
    rcases Z.card with _ | m
    · exact Or.inl rfl
    · exact Or.inr ⟨m, rfl⟩
  · rw [hm]; exact Finset.card_pos.2 ⟨i0, hi0⟩
  have hmem := Z.orderEmbOfFin_mem hm
  have h' : ∀ j, ∑ i ∈ s, k i * (Z.orderEmbOfFin hm j + -a i) ^ (1 / 2 : ℝ) = 0 := fun j => by
    rw [← h _ (hmem j)]
    exact Finset.sum_congr rfl fun i _ => by rw [Real.sqrt_eq_rpow, sub_eq_add_neg]
  obtain ⟨y, hy, hy1, hy2⟩ := steps s k (fun i => -a i) (1 / 2) i0 (by norm_num) m
    (Z.orderEmbOfFin hm) (Z.orderEmbOfFin hm).strictMono
    (fun j => by linarith [h0 _ (hmem j)]) (fun j i hi => by linarith [hZ _ (hmem j) i hi])
    (Or.inl (by norm_num)) h'
  by_cases hex : ∃ i ∈ s.erase i0, k i ≠ 0
  · obtain ⟨i, hi, hki⟩ := hex
    have := core (fun i => -a i) m (s.erase i0) (fun i => k i * (-a i0 - -a i)) (1 / 2 - 1) y
      (fun i _ j _ hij => ha (neg_injective hij)) neghalf_ne hy
      (fun j i hi => hy1 j i (Finset.mem_of_mem_erase hi))
      ⟨i, hi, mul_ne_zero hki (sub_ne_zero.2 fun e =>
          (Finset.ne_of_mem_erase hi) (ha (neg_injective e.symm)))⟩ hy2
    rw [Finset.card_erase_of_mem hi0] at this
    omega
  · push Not at hex
    exfalso
    have hk0 : k i0 ≠ 0 := by
      obtain ⟨i, hi, hki⟩ := hk
      rcases eq_or_ne i i0 with rfl | hne
      · exact hki
      · exact absurd (hex i (Finset.mem_erase.2 ⟨hne, hi⟩)) hki
    have h1 := h _ (hmem 0)
    rw [← Finset.add_sum_erase _ _ hi0, Finset.sum_eq_zero (fun i hi => by rw [hex i hi, zero_mul]),
      add_zero] at h1
    exact absurd h1 (mul_ne_zero hk0 (Real.sqrt_pos.2 (by linarith [h0 _ (hmem 0)])).ne')

/-- Upper bound for g. -/
lemma boundG {ι : Type*} [DecidableEq ι] (a b : ι → ℝ) (hab : ∀ i, a i < b i)
    (hdis : ∀ i j, i ≠ j → b i < a j ∨ b j < a i) (Z : Finset ℝ)
    (s : Finset ι) (k : ι → ℝ)
    (hZ : ∀ x ∈ Z, ∀ i ∈ s, b i ≤ x) (hk : ∃ i ∈ s, k i ≠ 0)
    (h : ∀ x ∈ Z, ∑ i ∈ s, k i * (√(x - a i) - √(x - b i)) = 0) : Z.card < s.card := by
  by_contra hlt
  push Not at hlt
  obtain ⟨Y, hYZ, hY⟩ := Finset.exists_subset_card_eq hlt
  let e : Y ≃ s := Finset.equivOfCardEq hY
  let M : Matrix Y Y ℝ := fun y l => √((y : ℝ) - a (e l)) - √((y : ℝ) - b (e l))
  have hM : M.det = 0 := by
    refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨fun l => k (e l), ?_, ?_⟩
    · obtain ⟨i, hi, hki⟩ := hk
      intro h0
      have := congrFun h0 (e.symm ⟨i, hi⟩)
      simp only [Equiv.apply_symm_apply, Pi.zero_apply] at this
      exact hki this
    · funext y
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, M]
      rw [← h y (hYZ y.2), ← Finset.sum_coe_sort s,
        ← Equiv.sum_comp e (fun i : s => k i * (√((y : ℝ) - a i) - √((y : ℝ) - b i)))]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  obtain ⟨w, hw0, hw⟩ := Matrix.exists_vecMul_eq_zero_iff.2 hM
  have hR : ∀ i : s, ∃ t, a i < t ∧ t < b i ∧
      ∑ y : Y, w y * (-t + (y : ℝ)) ^ (1 / 2 - 1 : ℝ) = 0 := by
    intro i
    have hi := congrFun hw (e.symm i)
    simp only [Matrix.vecMul, dotProduct, Pi.zero_apply, M, Equiv.apply_symm_apply, mul_sub,
      Finset.sum_sub_distrib] at hi
    obtain ⟨t, ht, ht0⟩ := exists_hasDerivAt_eq_zero (hab i)
      (f := fun t => ∑ y : Y, w y * √((y : ℝ) - t))
      (f' := fun t => ∑ y : Y, w y * ((-1) * (1 / 2) * ((y : ℝ) - t) ^ (1 / 2 - 1 : ℝ)))
      (by fun_prop) (by linarith) (by
        intro t ht
        refine HasDerivAt.fun_sum fun y _ => HasDerivAt.const_mul _ ?_
        simp only [Real.sqrt_eq_rpow]
        exact ((hasDerivAt_id' t).const_sub _).rpow_const
          (Or.inl (by linarith [ht.2, hZ y (hYZ y.2) i i.2])))
    refine ⟨t, ht.1, ht.2, ?_⟩
    have : (-(1 / 2) : ℝ) * ∑ y : Y, w y * (-t + (y : ℝ)) ^ (1 / 2 - 1 : ℝ) = 0 := by
      rw [← ht0, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [show -t + (y : ℝ) = y - t by ring]; ring
    exact (mul_eq_zero.1 this).resolve_left (by norm_num)
  choose t h1 h2 h3 using hR
  have hinj : Function.Injective (fun i : s => -t i) := by
    intro i j hij
    by_contra hne
    have hij' : t i = t j := neg_injective hij
    rcases hdis i j (fun e => hne (Subtype.ext e)) with h | h
    · linarith [h2 i, h1 j]
    · linarith [h2 j, h1 i]
  have := core' (fun y : Y => (y : ℝ)) (Finset.univ.image fun i : s => -t i) Finset.univ w
    (1 / 2 - 1) (fun _ _ _ _ h => Subtype.ext h) neghalf_ne
    (by
      intro x hx y _
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
      linarith [h2 i, hZ y (hYZ y.2) i i.2])
    (by
      obtain ⟨y, hy⟩ := Function.ne_iff.1 hw0
      exact ⟨y, Finset.mem_univ _, hy⟩)
    (by
      intro x hx
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
      exact h3 i)
  rw [Finset.card_image_of_injective _ hinj] at this
  simp [hY] at this

/-- Interpolation: fewer points than functions. -/
lemma interp {ι : Type*} [Fintype ι] [DecidableEq ι] (φ : ι → ℝ → ℝ) (s : Finset ι) (Z : Finset ℝ)
    (h : Z.card < s.card) :
    ∃ k : ι → ℝ, (∃ i ∈ s, k i ≠ 0) ∧ (∀ i ∉ s, k i = 0) ∧ ∀ x ∈ Z, ∑ i ∈ s, k i * φ i x = 0 := by
  let L : (s → ℝ) →ₗ[ℝ] (Z → ℝ) := Matrix.mulVecLin (fun x i => φ i x)
  have hL : LinearMap.ker L ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by simpa using h)
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hL
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hv0
  refine ⟨fun i => if h : i ∈ s then v ⟨i, h⟩ else 0, ⟨i, i.2, by simpa using hi⟩,
    fun i hi => by simp [hi], fun x hx => ?_⟩
  have := congrFun (LinearMap.mem_ker.1 hv) ⟨x, hx⟩
  simp only [L, Pi.zero_apply] at this
  rw [← this, ← Finset.sum_coe_sort s]
  exact Finset.sum_congr rfl fun i _ => by simp [mul_comm]

/-- From finite sets of roots to the cardinality of the root set. -/
lemma encard_le_of (R : Set ℝ) (N : ℕ) (h : ∀ Z : Finset ℝ, (Z : Set ℝ) ⊆ R → Z.card ≤ N) :
    R.encard ≤ N := by
  by_contra hlt
  push Not at hlt
  obtain ⟨T, hT, hTc⟩ := Set.exists_subset_encard_eq (Order.add_one_le_of_lt hlt)
  have hfin : T.Finite := Set.finite_of_encard_eq_coe (k := N + 1) (by simpa using hTc)
  have := h hfin.toFinset (by simpa using hT)
  rw [hfin.encard_eq_coe_toFinset_card] at hTc
  have h2 : hfin.toFinset.card = N + 1 := by exact_mod_cast hTc
  omega

/-- The common part of the two problems. -/
lemma common {n : ℕ} (φ : Fin (n + 1) → ℝ → ℝ) (A : ℝ) (D : Set ℝ) (hD : Set.Ioi A ⊆ D)
    (hb : ∀ (s : Finset (Fin (n + 1))) (k : Fin (n + 1) → ℝ) (Z : Finset ℝ), 0 ∈ s →
      (∃ i ∈ s, k i ≠ 0) → (∀ x ∈ Z, x ∈ D) → (∀ x ∈ Z, ∑ i ∈ s, k i * φ i x = 0) →
      Z.card < s.card)
    (hb' : ∀ (s : Finset (Fin (n + 1))) (k : Fin (n + 1) → ℝ) (Z : Finset ℝ),
      (∃ i ∈ s, k i ≠ 0) → (∀ x ∈ Z, A < x) → (∀ x ∈ Z, ∑ i ∈ s, k i * φ i x = 0) →
      Z.card < s.card) :
    (∀ k : Fin (n + 1) → ℝ, k ≠ 0 → {x | x ∈ D ∧ ∑ i, k i * φ i x = 0}.encard ≤ n) ∧
    (∀ m : ℕ, m ≤ n → ∃ k : Fin (n + 1) → ℝ, k ≠ 0 ∧
      {x | x ∈ D ∧ ∑ i, k i * φ i x = 0}.encard = m) ∧
    (∃ k : Fin (n + 1) → ℝ, (∀ i, k i ≠ 0) ∧ {x | x ∈ D ∧ ∑ i, k i * φ i x = 0}.encard = n) := by
  have up : ∀ (s : Finset (Fin (n + 1))) (k : Fin (n + 1) → ℝ), 0 ∈ s → (∃ i ∈ s, k i ≠ 0) →
      (∀ i ∉ s, k i = 0) → {x | x ∈ D ∧ ∑ i, k i * φ i x = 0}.encard ≤ (s.card - 1 : ℕ) := by
    intro s k h0 hk hs
    refine encard_le_of _ _ fun Z hZ => ?_
    have := hb s k Z h0 hk (fun x hx => (hZ hx).1) (fun x hx => by
      rw [← (hZ hx).2]
      exact Finset.sum_subset (Finset.subset_univ s) fun i _ hi => by rw [hs i hi, zero_mul])
    omega
  have pts : ∀ m : ℕ, ∃ Z : Finset ℝ, Z.card = m ∧ ∀ x ∈ Z, A < x := fun m => by
    obtain ⟨Z, hZ, hc⟩ := (Set.Ioi_infinite A).exists_subset_card_eq m
    exact ⟨Z, hc, fun x hx => hZ hx⟩
  have ex : ∀ m : ℕ, m ≤ n → ∃ (s : Finset (Fin (n + 1))) (Z : Finset ℝ) (k : Fin (n + 1) → ℝ),
      s.card = m + 1 ∧ Z.card = m ∧ (∀ x ∈ Z, A < x) ∧ (∃ i ∈ s, k i ≠ 0) ∧
      (∀ x ∈ Z, ∑ i, k i * φ i x = 0) ∧ {x | x ∈ D ∧ ∑ i, k i * φ i x = 0}.encard = m := by
    intro m hm
    obtain ⟨s, h0, -, hs⟩ := Finset.exists_subsuperset_card_eq
      (Finset.subset_univ ({0} : Finset (Fin (n + 1)))) (n := m + 1) (by simp) (by simpa using hm)
    obtain ⟨Z, hZ, hZA⟩ := pts m
    obtain ⟨k, hk, hks, hkZ⟩ := interp φ s Z (by omega)
    have hkZ' : ∀ x ∈ Z, ∑ i, k i * φ i x = 0 := fun x hx => by
      rw [← hkZ x hx]
      exact (Finset.sum_subset (Finset.subset_univ s) fun i _ hi => by rw [hks i hi, zero_mul]).symm
    refine ⟨s, Z, k, hs, hZ, hZA, hk, hkZ', le_antisymm ?_ ?_⟩
    · simpa [hs] using up s k (h0 (by simp)) hk hks
    · rw [← hZ, ← Set.encard_coe_eq_coe_finsetCard]
      exact Set.encard_le_encard fun x hx => ⟨hD (hZA x hx), hkZ' x hx⟩
  refine ⟨fun k hk => ?_, fun m hm => ?_, ?_⟩
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 hk
    simpa using up Finset.univ k (Finset.mem_univ _) ⟨i, Finset.mem_univ _, hi⟩ (by simp)
  · obtain ⟨s, Z, k, -, -, -, ⟨i, -, hi⟩, -, h⟩ := ex m hm
    exact ⟨k, fun e => hi (by simp [e]), h⟩
  · obtain ⟨s, Z, k, -, hZ, hZA, ⟨i, -, hi⟩, hkZ, h⟩ := ex n le_rfl
    refine ⟨k, fun j hj => ?_, h⟩
    have hij : i ≠ j := fun e => hi (e ▸ hj)
    have := hb' (Finset.univ.erase j) k Z ⟨i, by simp [hij], hi⟩ hZA (fun x hx => by
      rw [← hkZ x hx, ← Finset.add_sum_erase _ _ (Finset.mem_univ j), hj, zero_mul, zero_add])
    simp [hZ] at this

end OMA.P_mo_447673_c2

open OMA.S_mo_447673_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_447673_c2.main := by
  intro n a b hn hab hba
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hmono : StrictMono a := fun i j hij => (hab i).trans (hba i j hij)
  have hbmono : StrictMono b := fun i j hij => (hba i j hij).trans (hab j)
  refine ⟨?_, ?_, ?_⟩
  · intro h1 k hk
    obtain rfl : n = 0 := by omega
    have hk0 : k 0 ≠ 0 := by
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hk
      rwa [show i = 0 from Fin.ext (by have := i.2; simp only [Fin.val_zero]; omega)] at hi
    have : rootsF a k = {a 0} := by
      ext x
      simp only [rootsF, Set.mem_ofPred_eq, Set.mem_singleton_iff, Fin.sum_univ_succ,
        Finset.univ_eq_empty, Finset.sum_empty, add_zero, mul_eq_zero, hk0, false_or]
      constructor
      · rintro ⟨h1, h2⟩
        have := (Real.sqrt_eq_zero (sub_nonneg.2 (h1 0))).1 h2
        linarith
      · rintro rfl
        exact ⟨fun i => by rw [show i = 0 from Fin.ext (by have := i.2; simp only [Fin.val_zero]; omega)], by simp⟩
    rw [this, Set.encard_singleton]
  · intro h2
    refine OMA.P_mo_447673_c2.common (fun i x => √(x - a i)) (a (Fin.last n)) {x | ∀ i, a i ≤ x}
      (fun x hx i => (hmono.monotone (Fin.le_last i)).trans (le_of_lt hx)) ?_ ?_
    · intro s k Z h0 hk hD h
      refine OMA.P_mo_447673_c2.boundF a hmono.injective Z s k 0 h0 (fun x hx => ?_)
        (fun x hx i _ => hD x hx i) hk h
      exact (hmono (show (0 : Fin (n + 1)) < Fin.last n by
        rw [Fin.lt_def]; simp only [Fin.val_zero, Fin.val_last]; omega)).trans_le (hD x hx _)
    · intro s k Z hk hA h
      obtain ⟨i, hi, hki⟩ := hk
      exact OMA.P_mo_447673_c2.boundF a hmono.injective Z s k i hi
        (fun x hx => (hmono.monotone (Fin.le_last i)).trans_lt (hA x hx))
        (fun x hx i _ => (hmono.monotone (Fin.le_last i)).trans (hA x hx).le) ⟨i, hi, hki⟩ h
  · have hdis : ∀ i j, i ≠ j → b i < a j ∨ b j < a i := fun i j hij =>
      (lt_or_gt_of_ne hij).imp (hba i j) (hba j i)
    refine OMA.P_mo_447673_c2.common (fun i x => √(x - a i) - √(x - b i)) (b (Fin.last n))
      {x | ∀ i, b i ≤ x}
      (fun x hx i => (hbmono.monotone (Fin.le_last i)).trans (le_of_lt hx)) ?_ ?_
    · intro s k Z _ hk hD h
      exact OMA.P_mo_447673_c2.boundG a b hab hdis Z s k (fun x hx i _ => hD x hx i) hk h
    · intro s k Z hk hA h
      exact OMA.P_mo_447673_c2.boundG a b hab hdis Z s k
        (fun x hx i _ => (hbmono.monotone (Fin.le_last i)).trans (hA x hx).le) hk h
