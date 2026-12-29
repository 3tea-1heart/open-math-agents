import OMAStatements.S_mo_152194_c2
import Mathlib
namespace OMA.P_mo_152194_c2
open Matrix

/-- integer vector as a real vector -/
def ic {n : ℕ} (z : Fin n → ℤ) : Fin n → ℝ := fun i => (z i : ℝ)

/-- Euclidean norm of a coordinate vector -/
noncomputable def nrm {n : ℕ} (x : Fin n → ℝ) : ℝ := ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n))‖

def Good {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  B.det ≠ 0 ∧ ∀ z : Fin n → ℤ, z ≠ 0 → 1 ≤ nrm (B *ᵥ ic z)

/-- integer matrix as a real matrix -/
def im {n : ℕ} (Z : Matrix (Fin n) (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℝ := Z.map (Int.cast)

lemma im_mul {n : ℕ} (Z W : Matrix (Fin n) (Fin n) ℤ) : im (Z * W) = im Z * im W :=
  Matrix.map_mul (f := Int.castRingHom ℝ)

lemma im_det {n : ℕ} (Z : Matrix (Fin n) (Fin n) ℤ) : (im Z).det = (Z.det : ℝ) :=
  ((Int.castRingHom ℝ).map_det Z).symm

lemma im_one {n : ℕ} : im (1 : Matrix (Fin n) (Fin n) ℤ) = 1 :=
  Matrix.map_one _ Int.cast_zero Int.cast_one

lemma im_mulVec {n : ℕ} (Z : Matrix (Fin n) (Fin n) ℤ) (z : Fin n → ℤ) :
    im Z *ᵥ ic z = ic (Z *ᵥ z) := by
  ext i; simp [im, ic, Matrix.mulVec, dotProduct]

lemma abs_le_nrm {n : ℕ} (x : Fin n → ℝ) (i : Fin n) : |x i| ≤ nrm x := by
  have := PiLp.norm_apply_le (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n)) i
  simpa [nrm] using this

lemma same_class {n : ℕ} (k : ℤ) (A Z A' : Matrix (Fin n) (Fin n) ℤ)
    (h : A * Z = k • (1 : Matrix (Fin n) (Fin n) ℤ))
    (hr : Set.range (fun z : Fin n → ℤ => fun i => (((A' *ᵥ z) i : ℤ) : ZMod k.natAbs)) ⊆
      Set.range (fun z : Fin n → ℤ => fun i => (((A *ᵥ z) i : ℤ) : ZMod k.natAbs))) :
    ∃ U, A' = A * U := by
  have key : ∀ j, ∃ u : Fin n → ℤ, ∀ i, A' i j = (A *ᵥ u) i := by
    intro j
    obtain ⟨z, hz⟩ := hr ⟨Pi.single j 1, rfl⟩
    have h1 : ∀ i, ∃ w : ℤ, A' i j = (A *ᵥ z) i + k * w := by
      intro i
      have := congrFun hz i
      simp only [mulVec_single_one, col_apply] at this
      rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at this
      have h2 : k ∣ A' i j - (A *ᵥ z) i := by
        simpa using this
      obtain ⟨w, hw⟩ := h2
      exact ⟨w, by linarith⟩
    choose w hw using h1
    refine ⟨z + Z *ᵥ w, fun i => ?_⟩
    rw [mulVec_add, mulVec_mulVec, h, hw i]
    simp
  choose u hu using key
  refine ⟨Matrix.of (fun i j => u j i), ?_⟩
  ext i j
  rw [hu j i]
  rfl

lemma finite_classes_k (n : ℕ) (k : ℤ) (hk : k ≠ 0) : ∃ M : ℝ, 0 ≤ M ∧
    ∀ A Z : Matrix (Fin n) (Fin n) ℤ, A * Z = k • (1 : Matrix (Fin n) (Fin n) ℤ) →
      ∃ U W : Matrix (Fin n) (Fin n) ℤ, U * W = 1 ∧ W * U = 1 ∧
        ∀ i j, |(im (A * U)) i j| ≤ M := by
  have : NeZero k.natAbs := ⟨by simpa using hk⟩
  have hT : ∀ T : Set (Fin n → ZMod k.natAbs), ∃ M : ℝ,
      ∀ A Z : Matrix (Fin n) (Fin n) ℤ, A * Z = k • (1 : Matrix (Fin n) (Fin n) ℤ) →
      Set.range (fun z : Fin n → ℤ => fun i => (((A *ᵥ z) i : ℤ) : ZMod k.natAbs)) = T →
      ∃ U W : Matrix (Fin n) (Fin n) ℤ, U * W = 1 ∧ W * U = 1 ∧
        ∀ i j, |(im (A * U)) i j| ≤ M := by
    intro T
    by_cases hex : ∃ A Z : Matrix (Fin n) (Fin n) ℤ, A * Z = k • (1 : Matrix (Fin n) (Fin n) ℤ) ∧
      Set.range (fun z : Fin n → ℤ => fun i => (((A *ᵥ z) i : ℤ) : ZMod k.natAbs)) = T
    · obtain ⟨A₀, Z₀, h₀, hT₀⟩ := hex
      obtain ⟨M, hM⟩ := (Set.finite_range (fun p : Fin n × Fin n => |(im A₀) p.1 p.2|)).bddAbove
      refine ⟨M, fun A Z h hA => ?_⟩
      obtain ⟨U, hU⟩ := same_class k A Z A₀ h (by rw [hA, hT₀])
      obtain ⟨W, hW⟩ := same_class k A₀ Z₀ A h₀ (by rw [hA, hT₀])
      have hdet : A.det ≠ 0 := by
        intro h0
        have := congrArg Matrix.det h
        rw [det_mul, h0, zero_mul, det_smul, det_one, mul_one] at this
        exact pow_ne_zero _ hk this.symm
      have h1 : U * W = 1 := by
        have h2 : A * (U * W - 1) = 0 := by
          rw [mul_sub, ← mul_assoc, ← hU, ← hW, mul_one, sub_self]
        have h3 := congrArg (fun X => adjugate A * X) h2
        simp only [← mul_assoc, adjugate_mul, mul_zero, smul_mul_assoc, one_mul] at h3
        exact sub_eq_zero.mp ((smul_eq_zero.mp h3).resolve_left hdet)
      refine ⟨U, W, h1, _root_.mul_eq_one_comm.mp h1, fun i j => ?_⟩
      rw [← hU]
      exact hM ⟨(i, j), rfl⟩
    · exact ⟨0, fun A Z h hA => absurd ⟨A, Z, h, hA⟩ hex⟩
  choose f hf using hT
  obtain ⟨M, hM⟩ := (Set.finite_range f).bddAbove
  refine ⟨max M 0, le_max_right _ _, fun A Z h => ?_⟩
  obtain ⟨U, W, h1, h2, h3⟩ := hf _ A Z h rfl
  exact ⟨U, W, h1, h2, fun i j => (h3 i j).trans ((hM ⟨_, rfl⟩).trans (le_max_left _ _))⟩

lemma finite_classes (n : ℕ) (K : ℤ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ k : ℤ, k ≠ 0 → |k| ≤ K →
    ∀ A Z : Matrix (Fin n) (Fin n) ℤ, A * Z = k • (1 : Matrix (Fin n) (Fin n) ℤ) →
      ∃ U W : Matrix (Fin n) (Fin n) ℤ, U * W = 1 ∧ W * U = 1 ∧
        ∀ i j, |(im (A * U)) i j| ≤ M := by
  have h : ∀ k : ℤ, ∃ M : ℝ, 0 ≤ M ∧ (k ≠ 0 → 
    ∀ A Z : Matrix (Fin n) (Fin n) ℤ, A * Z = k • (1 : Matrix (Fin n) (Fin n) ℤ) →
      ∃ U W : Matrix (Fin n) (Fin n) ℤ, U * W = 1 ∧ W * U = 1 ∧
        ∀ i j, |(im (A * U)) i j| ≤ M) := by
    intro k
    by_cases hk : k = 0
    · exact ⟨0, le_rfl, fun h => absurd hk h⟩
    · obtain ⟨M, h0, hM⟩ := finite_classes_k n k hk
      exact ⟨M, h0, fun _ => hM⟩
  choose f hf0 hf using h
  refine ⟨∑ k ∈ Finset.Icc (-K) K, f k, Finset.sum_nonneg fun k _ => hf0 k, ?_⟩
  intro k hk hkK A Z hAZ
  obtain ⟨U, W, h1, h2, h3⟩ := hf k hk A Z hAZ
  refine ⟨U, W, h1, h2, fun i j => (h3 i j).trans ?_⟩
  exact Finset.single_le_sum (f := f) (fun k _ => hf0 k)
    (Finset.mem_Icc.mpr (abs_le.mp hkK))

/-- Compressing in one direction: vectors of norm at most `2` span the space. -/
lemma short_span {n : ℕ} (m : ℝ) (hm : ∀ B : Matrix (Fin n) (Fin n) ℝ, Good B → m ≤ |B.det|)
    (B : Matrix (Fin n) (Fin n) ℝ) (hB : Good B) (hlt : |B.det| < 2 * m) :
    Submodule.span ℝ {x : EuclideanSpace ℝ (Fin n) |
      ∃ z : Fin n → ℤ, x = WithLp.toLp 2 (B *ᵥ ic z) ∧ ‖x‖ ≤ 2} = ⊤ := by
  by_contra hW
  set W := Submodule.span ℝ {x : EuclideanSpace ℝ (Fin n) |
      ∃ z : Fin n → ℤ, x = WithLp.toLp 2 (B *ᵥ ic z) ∧ ‖x‖ ≤ 2} with hWdef
  have h1 : Wᗮ ≠ ⊥ := fun h => hW (Submodule.orthogonal_eq_bot_iff.mp h)
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h1
  obtain ⟨u, hu, hu1⟩ : ∃ u ∈ Wᗮ, ‖u‖ = 1 :=
    ⟨(‖v‖⁻¹ : ℝ) • v, Wᗮ.smul_mem _ hv, by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv0)]⟩
  set u' : Fin n → ℝ := WithLp.ofLp u with hu'
  have huu : u' ⬝ᵥ u' = 1 := by
    have := EuclideanSpace.real_norm_sq_eq u
    rw [hu1] at this
    simp only [dotProduct, hu']
    rw [show (1:ℝ) = 1 ^ 2 by norm_num, this]
    exact Finset.sum_congr rfl fun i _ => by ring
  set T : Matrix (Fin n) (Fin n) ℝ :=
    1 + replicateCol Unit ((-1/2 : ℝ) • u') * replicateRow Unit u' with hT
  have hTdet : T.det = 1 / 2 := by
    rw [hT, det_one_add_replicateCol_mul_replicateRow, dotProduct_smul, huu]; norm_num
  have hTx : ∀ x : Fin n → ℝ, (WithLp.toLp 2 (T *ᵥ x) : EuclideanSpace ℝ (Fin n)) =
      WithLp.toLp 2 x - ((1/2 : ℝ) * inner ℝ u (WithLp.toLp 2 x)) • u := by
    intro x
    ext i
    have : inner ℝ u (WithLp.toLp 2 x) = u' ⬝ᵥ x := by
      simp [PiLp.inner_apply, dotProduct, hu', mul_comm]
    rw [this]
    have h2 : (replicateCol Unit ((-1/2 : ℝ) • u') * replicateRow Unit u') *ᵥ x =
        (u' ⬝ᵥ x) • ((-1/2 : ℝ) • u') := by
      ext i
      simp only [mulVec, dotProduct, mul_apply, replicateCol_apply, replicateRow_apply,
        Finset.univ_unique, Finset.sum_singleton, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hT, add_mulVec, one_mulVec, h2]
    simp only [WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, ← hu']
    ring
  have hG : Good (T * B) := by
    refine ⟨by rw [det_mul, hTdet]; exact mul_ne_zero (by norm_num) hB.1, fun z hz => ?_⟩
    have hBz := hB.2 z hz
    unfold nrm at hBz ⊢
    rw [← mulVec_mulVec, hTx]
    set x : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (B *ᵥ ic z) with hx
    by_cases hs : ‖x‖ ≤ 2
    · have hxW : x ∈ W := Submodule.subset_span ⟨z, hx, hs⟩
      have : inner ℝ u x = 0 := Submodule.inner_left_of_mem_orthogonal hxW hu
      rw [this]; simpa using hBz
    · push Not at hs
      have h2 := abs_real_inner_le_norm u x
      rw [hu1, one_mul] at h2
      have h3 := norm_sub_norm_le x (((1/2 : ℝ) * inner ℝ u x) • u)
      rw [norm_smul, hu1, mul_one, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1/2)] at h3
      linarith
  have := hm _ hG
  rw [det_mul, hTdet, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1/2)] at this
  linarith

lemma short_vectors {n : ℕ} (m : ℝ) (hm : ∀ B : Matrix (Fin n) (Fin n) ℝ, Good B → m ≤ |B.det|)
    (B : Matrix (Fin n) (Fin n) ℝ) (hB : Good B) (hlt : |B.det| < 2 * m) :
    ∃ Z : Matrix (Fin n) (Fin n) ℤ, Z.det ≠ 0 ∧ ∀ i j, |(B * im Z) i j| ≤ 2 := by
  have h := short_span m hm B hB hlt
  obtain ⟨b, hb, hbs, hbl⟩ := exists_linearIndependent ℝ {x : EuclideanSpace ℝ (Fin n) |
      ∃ z : Fin n → ℤ, x = WithLp.toLp 2 (B *ᵥ ic z) ∧ ‖x‖ ≤ 2}
  rw [h] at hbs
  let bb : Module.Basis b ℝ (EuclideanSpace ℝ (Fin n)) :=
    Module.Basis.mk hbl (by rw [Subtype.range_coe, hbs])
  have : Finite b := Module.Finite.finite_basis bb
  let _ := Fintype.ofFinite b
  have hc : Fintype.card b = Fintype.card (Fin n) := by
    rw [← Module.finrank_eq_card_basis bb]; simp
  let e : Fin n ≃ b := (Fintype.equivOfCardEq hc).symm
  have hz : ∀ j, ∃ z : Fin n → ℤ, ((e j : b) : EuclideanSpace ℝ (Fin n)) =
      WithLp.toLp 2 (B *ᵥ ic z) ∧ ‖((e j : b) : EuclideanSpace ℝ (Fin n))‖ ≤ 2 :=
    fun j => hb (e j).2
  choose z hz1 hz2 using hz
  have hent : ∀ i j, (B * im (Matrix.of fun i j => z j i)) i j = (B *ᵥ ic (z j)) i := by
    intro i j; rfl
  refine ⟨Matrix.of fun i j => z j i, ?_, fun i j => ?_⟩
  · intro h0
    have h1 : (B * im (Matrix.of fun i j => z j i)).det = 0 := by
      rw [det_mul, im_det, h0]; simp
    obtain ⟨v, hv0, hv⟩ := exists_mulVec_eq_zero_iff.mpr h1
    have hl := hbl.comp e e.injective
    rw [Fintype.linearIndependent_iff] at hl
    apply hv0
    ext j
    refine hl v ?_ j
    ext i
    have := congrFun hv i
    simp only [mulVec, dotProduct, hent, Pi.zero_apply] at this
    simp only [Function.comp, hz1]
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      WithLp.ofLp_zero, Pi.zero_apply]
    rw [← this]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  · rw [hent]
    refine (abs_le_nrm _ i).trans ?_
    unfold nrm
    rw [← hz1]; exact hz2 j

lemma good_mul {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (hB : Good B)
    (U W : Matrix (Fin n) (Fin n) ℤ) (h : W * U = 1) :
    Good (B * im U) ∧ |(B * im U).det| = |B.det| := by
  have hu : IsUnit U.det := IsUnit.of_mul_eq_one W.det (by rw [mul_comm, ← det_mul, h, det_one])
  have hd : |(B * im U).det| = |B.det| := by
    rw [det_mul, abs_mul, im_det, ← Int.cast_abs, Int.isUnit_iff_abs_eq.mp hu]; simp
  refine ⟨⟨?_, fun z hz => ?_⟩, hd⟩
  · rw [← abs_pos, hd, abs_pos]; exact hB.1
  · rw [← mulVec_mulVec, im_mulVec]
    refine hB.2 _ fun h0 => hz ?_
    have := congrArg (fun v => W *ᵥ v) h0
    simpa [mulVec_mulVec, h] using this

lemma bounded_rep (n : ℕ) (c : ℝ) (hc : 0 < c)
    (hmin : ∀ B : Matrix (Fin n) (Fin n) ℝ, Good B → c ≤ |B.det|) :
    ∃ C : ℝ, ∀ m : ℝ, (∀ B : Matrix (Fin n) (Fin n) ℝ, Good B → m ≤ |B.det|) →
      ∀ B : Matrix (Fin n) (Fin n) ℝ, Good B → |B.det| < 2 * m →
      ∃ B' : Matrix (Fin n) (Fin n) ℝ, Good B' ∧ |B'.det| = |B.det| ∧ ∀ i j, |B' i j| ≤ C := by
  obtain ⟨M, hM0, hM⟩ := finite_classes n ⌈((n.factorial : ℝ) * 2 ^ n) / c⌉
  refine ⟨n * (2 * M), fun m hm B hB hlt => ?_⟩
  obtain ⟨Z, hZ0, hZ⟩ := short_vectors m hm B hB hlt
  have hk : |Z.det| ≤ ⌈((n.factorial : ℝ) * 2 ^ n) / c⌉ := by
    have h1 : |(B * im Z).det| ≤ (n.factorial : ℝ) * 2 ^ n := by
      have := Matrix.det_le (A := B * im Z) (abv := AbsoluteValue.abs) (x := (2:ℝ)) hZ
      simpa using this
    rw [det_mul, abs_mul, im_det] at h1
    have h2 : c * |(Z.det : ℝ)| ≤ (n.factorial : ℝ) * 2 ^ n :=
      (mul_le_mul_of_nonneg_right (hmin B hB) (abs_nonneg _)).trans h1
    have h3 : |(Z.det : ℝ)| ≤ ((n.factorial : ℝ) * 2 ^ n) / c := by
      rw [le_div_iff₀ hc]; linarith
    have := h3.trans (Int.le_ceil _)
    exact_mod_cast this
  obtain ⟨U, W, h1, h2, h3⟩ := hM Z.det hZ0 hk (adjugate Z) Z (adjugate_mul Z)
  obtain ⟨hg, hd⟩ := good_mul B hB U W h2
  refine ⟨B * im U, hg, hd, fun i j => ?_⟩
  have h4 : (B * im Z) * im (adjugate Z * U) = (Z.det : ℝ) • (B * im U) := by
    have h5 : im (Z.det • U) = (Z.det : ℝ) • im U := by
      ext i j
      change (((Z.det * U i j : ℤ)) : ℝ) = (Z.det : ℝ) * (U i j : ℝ)
      push_cast; rfl
    rw [mul_assoc, ← im_mul, ← mul_assoc, mul_adjugate, smul_mul_assoc, one_mul, h5,
      mul_smul_comm]
  have h5 : |((B * im Z) * im (adjugate Z * U)) i j| ≤ n * (2 * M) := by
    rw [mul_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ (2 * M) fun l _ => ?_).trans (by simp)
    rw [abs_mul]
    exact mul_le_mul (hZ _ _) (h3 _ _) (abs_nonneg _) (by norm_num)
  rw [h4, Matrix.smul_apply, smul_eq_mul, abs_mul] at h5
  have h6 : (1:ℝ) ≤ |(Z.det : ℝ)| := by
    exact_mod_cast Int.one_le_abs hZ0
  calc |(B * im U) i j| ≤ |(Z.det : ℝ)| * |(B * im U) i j| :=
        le_mul_of_one_le_left (abs_nonneg _) h6
    _ ≤ _ := h5

lemma good_one (n : ℕ) : Good (1 : Matrix (Fin n) (Fin n) ℝ) := by
  refine ⟨by simp, fun z hz => ?_⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hz
  rw [one_mulVec]
  refine le_trans ?_ (abs_le_nrm _ i)
  have := Int.one_le_abs hi
  unfold ic
  exact_mod_cast this

lemma exists_min (n : ℕ) (c : ℝ) (hc : 0 < c)
    (hmin : ∀ B : Matrix (Fin n) (Fin n) ℝ, Good B → c ≤ |B.det|) :
    ∃ B₀ : Matrix (Fin n) (Fin n) ℝ, Good B₀ ∧
      ∀ B : Matrix (Fin n) (Fin n) ℝ, Good B → |B₀.det| ≤ |B.det| := by
  obtain ⟨C, hC⟩ := bounded_rep n c hc hmin
  let D : Set ℝ := {d | ∃ B : Matrix (Fin n) (Fin n) ℝ, Good B ∧ d = |B.det|}
  have hDn : D.Nonempty := ⟨_, 1, good_one n, rfl⟩
  have hDb : BddBelow D := ⟨c, by rintro _ ⟨B, hB, rfl⟩; exact hmin B hB⟩
  have hm : ∀ B : Matrix (Fin n) (Fin n) ℝ, Good B → sInf D ≤ |B.det| :=
    fun B hB => csInf_le hDb ⟨B, hB, rfl⟩
  have hm0 : 0 < sInf D := hc.trans_le (le_csInf hDn (by rintro _ ⟨B, hB, rfl⟩; exact hmin B hB))
  let K : Set (Matrix (Fin n) (Fin n) ℝ) := {B | Good B ∧ ∀ i j, |B i j| ≤ C}
  have hKeq : K = (Set.univ.pi fun _ : Fin n => Set.univ.pi fun _ : Fin n => Set.Icc (-C) C) ∩
      ({B : Matrix (Fin n) (Fin n) ℝ | c ≤ |B.det|} ∩
        ⋂ z : Fin n → ℤ, ⋂ _ : z ≠ 0, {B : Matrix (Fin n) (Fin n) ℝ | 1 ≤ nrm (B *ᵥ ic z)}) := by
    ext B
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨fun i _ j _ => abs_le.mp (h2 i j), hmin B h1,
        Set.mem_iInter.mpr fun z => Set.mem_iInter.mpr fun hz => h1.2 z hz⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨abs_pos.mp (hc.trans_le h2),
        fun z hz => Set.mem_iInter.mp (Set.mem_iInter.mp h3 z) hz⟩,
        fun i j => abs_le.mpr (h1 i trivial j trivial)⟩
  have hKc : IsCompact K := by
    rw [hKeq]
    refine IsCompact.inter_right
      (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc) ?_
    refine IsClosed.inter (isClosed_le continuous_const (by fun_prop)) ?_
    refine isClosed_iInter fun z => isClosed_iInter fun _ => ?_
    refine isClosed_le continuous_const ?_
    unfold nrm
    exact continuous_norm.comp ((PiLp.continuous_toLp 2 _).comp (by fun_prop))
  obtain ⟨_, ⟨B₁, hB₁, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hDn (by linarith : sInf D < 2 * sInf D)
  obtain ⟨B₂, hB₂, hB₂d, hB₂C⟩ := hC _ hm B₁ hB₁ hlt
  obtain ⟨B₀, hB₀, hB₀m⟩ := hKc.exists_isMinOn ⟨B₂, hB₂, hB₂C⟩
    (f := fun B => |B.det|) (Continuous.continuousOn (by fun_prop))
  refine ⟨B₀, hB₀.1, fun B hB => ?_⟩
  by_cases h : |B.det| < 2 * sInf D
  · obtain ⟨B', hB', hd, hB'C⟩ := hC _ hm B hB h
    rw [← hd]
    exact hB₀m ⟨hB', hB'C⟩
  · have : |B₀.det| ≤ |B₂.det| := hB₀m ⟨hB₂, hB₂C⟩
    linarith

/-- the matrix whose columns are the vectors of a basis -/
noncomputable def bm {n : ℕ} (b : Module.Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) :
    Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => (b j) i

lemma bm_det {n : ℕ} (b : Module.Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) :
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.det b = (bm b).det := by
  rw [Module.Basis.det_apply]
  congr 1

lemma cov {n : ℕ} (b : Module.Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) :
    ZLattice.covolume (Submodule.span ℤ (Set.range b)) = |(bm b).det| := by
  rw [ZLattice.covolume_eq_det_mul_measureReal _ MeasureTheory.volume (b.restrictScalars ℤ)
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis]
  have h1 : MeasureTheory.volume.real
      (ZSpan.fundamentalDomain (EuclideanSpace.basisFun (Fin n) ℝ).toBasis) = 1 := by
    rw [MeasureTheory.measureReal_def,
      MeasureTheory.measure_congr (ZSpan.fundamentalDomain_ae_parallelepiped _ _),
      OrthonormalBasis.coe_toBasis, OrthonormalBasis.volume_parallelepiped]
    rfl
  have h2 : (Subtype.val ∘ ⇑(b.restrictScalars ℤ)) = b := by
    ext1 i; simp
  rw [h1, mul_one, h2, bm_det]

lemma bm_det_ne {n : ℕ} (b : Module.Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) :
    (bm b).det ≠ 0 := by
  rw [← bm_det]
  exact ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.isUnit_det b).ne_zero

lemma mem_lat {n : ℕ} (b : Module.Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) : x ∈ Submodule.span ℤ (Set.range b) ↔
      ∃ z : Fin n → ℤ, x = WithLp.toLp 2 (bm b *ᵥ ic z) := by
  rw [Submodule.mem_span_range_iff_exists_fun]
  refine exists_congr fun z => ?_
  have : ∑ i, z i • b i = WithLp.toLp 2 (bm b *ᵥ ic z) := by
    ext i
    simp only [WithLp.ofLp_sum, Finset.sum_apply, mulVec, dotProduct, bm, ic, of_apply]
    exact Finset.sum_congr rfl fun j _ => by
      rw [← Int.cast_smul_eq_zsmul ℝ]; simp [mul_comm]
  rw [this, eq_comm]

lemma exists_basis {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.det ≠ 0) :
    ∃ b : Module.Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)), bm b = B := by
  let v : Fin n → EuclideanSpace ℝ (Fin n) := fun j => WithLp.toLp 2 (fun i => B i j)
  have hu : IsUnit ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.det v) := by
    have : (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.det v = B.det := by
      rw [Module.Basis.det_apply]; congr 1
    rw [this]; exact hB.isUnit
  obtain ⟨h1, h2⟩ := (Module.Basis.is_basis_iff_det _).mpr hu
  refine ⟨Module.Basis.mk h1 h2.ge, ?_⟩
  ext i j
  simp [bm, v]

lemma exists_span {n : ℕ} (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology L]
    [IsZLattice ℝ L] :
    ∃ b : Module.Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)),
      L = Submodule.span ℤ (Set.range b) := by
  have := ZLattice.module_free ℝ L
  have := ZLattice.module_finite ℝ L
  have hr : Module.finrank ℤ L = n := by rw [ZLattice.rank ℝ L]; simp
  exact ⟨(Module.finBasisOfFinrankEq ℤ L hr).ofZLatticeBasis ℝ L,
    (Module.Basis.ofZLatticeBasis_span ℝ L _).symm⟩

lemma mulVec_ne {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.det ≠ 0) (z : Fin n → ℤ)
    (hz : z ≠ 0) : B *ᵥ ic z ≠ 0 := by
  intro h
  refine hB (exists_mulVec_eq_zero_iff.mp ⟨ic z, fun h0 => hz ?_, h⟩)
  ext i
  have := congrFun h0 i
  simpa [ic] using this

/-- Minkowski's convex body theorem bounds the determinant from below. -/
lemma mink (n : ℕ) (hn : 1 ≤ n) : ∃ c : ℝ, 0 < c ∧
    ∀ B : Matrix (Fin n) (Fin n) ℝ, Good B → c ≤ |B.det| := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let V := (MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1))
  have hV0 : V ≠ 0 := (Metric.measure_ball_pos _ _ one_pos).ne'
  have hVt : V ≠ ⊤ := MeasureTheory.measure_ball_lt_top.ne
  refine ⟨V.toReal / 2 ^ n, div_pos (ENNReal.toReal_pos hV0 hVt) (by positivity), fun B hB => ?_⟩
  by_contra hlt
  push Not at hlt
  obtain ⟨b, rfl⟩ := exists_basis B hB.1
  have hF := ZSpan.isAddFundamentalDomain b MeasureTheory.volume
  have : Countable (Submodule.span ℤ (Set.range b)).toAddSubgroup :=
    inferInstanceAs (Countable (Submodule.span ℤ (Set.range b)))
  have hF' := ZSpan.isAddFundamentalDomain' b MeasureTheory.volume
  have hc := ZLattice.covolume_eq_measure_fundamentalDomain _ MeasureTheory.volume hF
  rw [cov] at hc
  have hFt : MeasureTheory.volume (ZSpan.fundamentalDomain b) ≠ ⊤ :=
    (ZSpan.fundamentalDomain_isBounded b).measure_lt_top.ne
  obtain ⟨x, hx0, hx⟩ := MeasureTheory.exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
    (s := Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) hF' (by simp) (convex_ball _ _) (by
      rw [← ENNReal.toReal_lt_toReal (ENNReal.mul_ne_top hFt (by simp)) hVt, ENNReal.toReal_mul]
      rw [MeasureTheory.measureReal_def] at hc
      rw [← hc, lt_div_iff₀ (by positivity)] at *
      simpa using hlt)
  obtain ⟨z, hz⟩ := (mem_lat b x).mp x.2
  have hz0 : z ≠ 0 := by
    rintro rfl
    apply hx0
    ext1
    rw [hz]
    ext i
    simp [ic, mulVec, dotProduct]
  have := hB.2 z hz0
  unfold nrm at this
  rw [← hz] at this
  rw [mem_ball_zero_iff] at hx
  linarith

open OMA.S_mo_152194_c2

/-- Scaling a lattice to a normalised one. -/
lemma dens_le {n : ℕ} (hn : 1 ≤ n) (d : ℝ) (hd0 : 0 < d)
    (hd : ∀ B : Matrix (Fin n) (Fin n) ℝ, Good B → d ≤ |B.det|)
    (b : Module.Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) :
    centerDensity (Submodule.span ℤ (Set.range b)) ≤ (1 / 2) ^ n / d := by
  unfold centerDensity packingRadius
  rw [cov]
  set S := {r : ℝ | ∃ x ∈ Submodule.span ℤ (Set.range b), x ≠ 0 ∧ r = ‖x‖} with hS
  have hSb : BddBelow S := ⟨0, by rintro _ ⟨x, _, _, rfl⟩; exact norm_nonneg _⟩
  have hdet := bm_det_ne b
  have hmem : ∀ z : Fin n → ℤ, z ≠ 0 → nrm (bm b *ᵥ ic z) ∈ S := fun z hz =>
    ⟨_, (mem_lat b _).mpr ⟨z, rfl⟩, fun h => mulVec_ne _ hdet z hz (by
      simpa using congrArg WithLp.ofLp h), rfl⟩
  have hSn : S.Nonempty := ⟨_, hmem (fun _ => 1) (fun h => by
    simpa using congrFun h ⟨0, hn⟩)⟩
  have hpos : 0 < sInf S := by
    obtain ⟨ε, hε, h⟩ := Metric.isOpen_singleton_iff.mp
      (isOpen_discrete ({0} : Set (Submodule.span ℤ (Set.range b))))
    refine hε.trans_le (le_csInf hSn ?_)
    rintro _ ⟨x, hx, hx0, rfl⟩
    by_contra hlt
    push Not at hlt
    have := h ⟨x, hx⟩ (by rw [dist_zero_right]; exact hlt)
    exact hx0 (congrArg Subtype.val this)
  set μ := sInf S with hμ
  have hG : Good (μ⁻¹ • bm b) := by
    refine ⟨by rw [det_smul]; exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hpos.ne')) hdet,
      fun z hz => ?_⟩
    have h1 : μ ≤ nrm (bm b *ᵥ ic z) := csInf_le hSb (hmem z hz)
    unfold nrm at h1 ⊢
    rw [smul_mulVec, WithLp.toLp_smul, norm_smul, norm_inv, Real.norm_of_nonneg hpos.le,
      ← div_eq_inv_mul, le_div_iff₀ hpos, one_mul]
    exact h1
  have h2 := hd _ hG
  rw [det_smul, abs_mul, Fintype.card_fin, abs_of_pos (by positivity), inv_pow,
    ← div_eq_inv_mul, le_div_iff₀ (by positivity)] at h2
  rw [mul_pow, div_le_div_iff₀ (abs_pos.mpr hdet) hd0]
  have : (0:ℝ) < (1/2)^n := by positivity
  nlinarith

lemma dens_ge {n : ℕ} (hn : 1 ≤ n) (b : Module.Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (hG : Good (bm b)) :
    (1 / 2) ^ n / |(bm b).det| ≤ centerDensity (Submodule.span ℤ (Set.range b)) := by
  unfold centerDensity packingRadius
  rw [cov]
  have hdet := bm_det_ne b
  have h1 : (1:ℝ) ≤ sInf {r : ℝ | ∃ x ∈ Submodule.span ℤ (Set.range b), x ≠ 0 ∧ r = ‖x‖} := by
    refine le_csInf ⟨_, b ⟨0, hn⟩, Submodule.subset_span ⟨_, rfl⟩, b.ne_zero _, rfl⟩ ?_
    rintro _ ⟨x, hx, hx0, rfl⟩
    obtain ⟨z, rfl⟩ := (mem_lat b x).mp hx
    refine hG.2 z fun h => hx0 ?_
    subst h
    ext i
    simp [ic, mulVec, dotProduct]
  gcongr
  linarith

end OMA.P_mo_152194_c2

open OMA.P_mo_152194_c2 OMA.S_mo_152194_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_152194_c2.main := by
  intro n hn
  obtain ⟨c, hc, hmin⟩ := mink n hn
  obtain ⟨B₀, hB₀, hB₀m⟩ := exists_min n c hc hmin
  have hd : 0 < |B₀.det| := abs_pos.mpr hB₀.1
  have hub : ∀ d ∈ latticeDensities n, d ≤ (1 / 2) ^ n / |B₀.det| := by
    rintro _ ⟨L, hL, hZ, rfl⟩
    obtain ⟨b, rfl⟩ := exists_span L
    exact dens_le hn _ hd hB₀m b
  have hbdd : BddAbove (latticeDensities n) := ⟨_, hub⟩
  obtain ⟨b, rfl⟩ := exists_basis B₀ hB₀.1
  have hmem : centerDensity (Submodule.span ℤ (Set.range b)) ∈ latticeDensities n :=
    ⟨_, inferInstance, inferInstance, rfl⟩
  exact ⟨hbdd, _, inferInstance, inferInstance, le_antisymm (le_csSup hbdd hmem)
    ((csSup_le ⟨_, hmem⟩ hub).trans (dens_ge hn b hB₀))⟩
