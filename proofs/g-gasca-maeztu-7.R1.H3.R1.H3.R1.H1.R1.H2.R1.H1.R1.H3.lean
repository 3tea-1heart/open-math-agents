import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1

/-!
# Bounded integer realization via tight subsystem, Cramer's rule, and Hadamard's inequality

Shifts each of the four coordinate lists so index `0` vanishes, yielding a 24-dimensional
rational vector whose relevant equalities and strict inequalities are all encoded by
integer rows of squared Euclidean norm at most `4`. Moves to a full-rank tight subsystem,
applies Cramer's rule to clear denominators, bounds each integer coordinate by `5^12` via
Hadamard's inequality (using Gram-Schmidt orthonormalization), and shifts by `+5^12` into
`Fin (2 * 5^12 + 1)`.
-/

namespace GascaMaeztuH3Bound
open Finset
open scoped Classical RealInnerProductSpace Matrix

private abbrev toIdx (b : Fin 4) (m : Fin 6) : Fin 24 := finProdFinEquiv (b, m)

private abbrev fromIdx (k : Fin 24) : Fin 4 × Fin 6 :=
  (finProdFinEquiv : Fin 4 × Fin 6 ≃ Fin 24).symm k

private abbrev intToRat (r : Fin 24 → ℤ) : Fin 24 → ℚ := fun k => (r k : ℚ)

private def dotQ (r : Fin 24 → ℤ) (v : Fin 24 → ℚ) : ℚ := dotProduct (intToRat r) v

private lemma dotQ_add_right (r : Fin 24 → ℤ) (v w : Fin 24 → ℚ) :
    dotQ r (v + w) = dotQ r v + dotQ r w :=
  dotProduct_add (intToRat r) v w

private lemma dotQ_smul_right (r : Fin 24 → ℤ) (c : ℚ) (v : Fin 24 → ℚ) :
    dotQ r (c • v) = c * dotQ r v :=
  dotProduct_smul c (intToRat r) v

private lemma dotQ_neg_right (r : Fin 24 → ℤ) (v : Fin 24 → ℚ) :
    dotQ r (-v) = -dotQ r v :=
  dotProduct_neg (intToRat r) v

private lemma dotQ_single (k : Fin 24) (c : ℤ) (v : Fin 24 → ℚ) :
    dotQ (Pi.single k c) v = (c : ℚ) * v k := by
  unfold dotQ intToRat dotProduct
  have hterm : ∀ j : Fin 24, (((Pi.single k c : Fin 24 → ℤ) j : ℤ) : ℚ) * v j =
      if j = k then (c : ℚ) * v k else 0 := by
    intro j
    by_cases h : j = k
    · subst h; simp
    · simp [h]
  simp_rw [hterm]
  simp

private def unitVec (b : Fin 4) (i : Fin 7) : Fin 24 → ℤ :=
  if h : 0 < i.val then Pi.single (toIdx b ⟨i.val - 1, by have := i.isLt; omega⟩) 1 else 0

private def diffVec (b : Fin 4) (i j : Fin 7) : Fin 24 → ℤ := unitVec b i - unitVec b j

private def coord (v : Fin 24 → ℚ) (b : Fin 4) (i : Fin 7) : ℚ :=
  if h : 0 < i.val then v (toIdx b ⟨i.val - 1, by have := i.isLt; omega⟩) else 0

private lemma dotQ_unitVec (b : Fin 4) (i : Fin 7) (v : Fin 24 → ℚ) :
    dotQ (unitVec b i) v = coord v b i := by
  unfold unitVec coord
  split_ifs with h
  · rw [dotQ_single, Int.cast_one, one_mul]
  · simp [dotQ, intToRat, dotProduct]

private lemma dotQ_diffVec (b : Fin 4) (i j : Fin 7) (v : Fin 24 → ℚ) :
    dotQ (diffVec b i j) v = coord v b i - coord v b j := by
  have h : intToRat (diffVec b i j) = intToRat (unitVec b i) - intToRat (unitVec b j) := by
    funext k; simp [intToRat, diffVec]
  unfold dotQ
  rw [h, sub_dotProduct]
  exact congrArg₂ (· - ·) (dotQ_unitVec b i v) (dotQ_unitVec b j v)

private lemma dotQ_add_left (r₁ r₂ : Fin 24 → ℤ) (v : Fin 24 → ℚ) :
    dotQ (r₁ + r₂) v = dotQ r₁ v + dotQ r₂ v := by
  have h : intToRat (r₁ + r₂) = intToRat r₁ + intToRat r₂ := by
    funext k; simp [intToRat]
  unfold dotQ
  rw [h, add_dotProduct]

private lemma unitVec_support_block (b : Fin 4) (i : Fin 7) (k : Fin 24)
    (hk : (fromIdx k).1 ≠ b) : unitVec b i k = 0 := by
  unfold unitVec
  split_ifs with h
  · apply Pi.single_eq_of_ne
    intro heq
    apply hk
    have hs : fromIdx k = (b, ⟨i.val - 1, by have := i.isLt; omega⟩) := by
      rw [heq]; exact Equiv.symm_apply_apply (finProdFinEquiv : Fin 4 × Fin 6 ≃ Fin 24) _
    rw [hs]
  · rfl

private lemma diffVec_support_block (b : Fin 4) (i j : Fin 7) (k : Fin 24)
    (hk : (fromIdx k).1 ≠ b) : diffVec b i j k = 0 := by
  simp [diffVec, unitVec_support_block b i k hk, unitVec_support_block b j k hk]

private lemma unitVec_normSq_le_one (b : Fin 4) (i : Fin 7) :
    ∑ k : Fin 24, (unitVec b i k) ^ 2 ≤ 1 := by
  unfold unitVec
  split_ifs with h
  · let k₀ := toIdx b ⟨i.val - 1, by have := i.isLt; omega⟩
    have hterm : ∀ k : Fin 24, ((Pi.single k₀ (1 : ℤ) : Fin 24 → ℤ) k) ^ 2 =
        if k = k₀ then 1 else 0 := by
      intro k
      by_cases hk : k = k₀
      · subst hk; simp
      · simp [hk]
    change ∑ k : Fin 24, ((Pi.single k₀ (1 : ℤ) : Fin 24 → ℤ) k) ^ 2 ≤ 1
    simp_rw [hterm]
    simp
  · simp

private lemma diffVec_normSq_le_two (b : Fin 4) (i j : Fin 7) :
    ∑ k : Fin 24, (diffVec b i j k) ^ 2 ≤ 2 := by
  by_cases hij : i = j
  · subst hij
    have : diffVec b i i = 0 := sub_self _
    simp [this]
  · have hdisj : ∀ k : Fin 24, unitVec b i k * unitVec b j k = 0 := by
      intro k
      unfold unitVec
      split_ifs with hi hj
      · let ki := toIdx b ⟨i.val - 1, by have := i.isLt; omega⟩
        let kj := toIdx b ⟨j.val - 1, by have := j.isLt; omega⟩
        by_cases hk : k = ki
        · subst hk
          have hne : ki ≠ kj := by
            intro heq
            have hp := (finProdFinEquiv : Fin 4 × Fin 6 ≃ Fin 24).injective heq
            have hval : i.val - 1 = j.val - 1 := congrArg (fun x => x.2.val) hp
            exact hij (Fin.ext (by omega))
          rw [Pi.single_eq_of_ne hne, mul_zero]
        · rw [Pi.single_eq_of_ne hk, zero_mul]
      · simp
      · simp
      · simp
    have hpt : ∀ k : Fin 24, (diffVec b i j k) ^ 2 =
        (unitVec b i k) ^ 2 + (unitVec b j k) ^ 2 := by
      intro k
      dsimp only [diffVec, Pi.sub_apply]
      have hz := hdisj k
      nlinarith
    simp_rw [hpt, Finset.sum_add_distrib]
    linarith [unitVec_normSq_le_one b i, unitVec_normSq_le_one b j]

private lemma add_diffVec_normSq_le_four {b₁ b₂ : Fin 4} (hb : b₁ ≠ b₂) (i₁ j₁ i₂ j₂ : Fin 7) :
    ∑ k : Fin 24, ((diffVec b₁ i₁ j₁ + diffVec b₂ i₂ j₂) k) ^ 2 ≤ 4 := by
  have hpt : ∀ k : Fin 24, ((diffVec b₁ i₁ j₁ + diffVec b₂ i₂ j₂) k) ^ 2 =
      (diffVec b₁ i₁ j₁ k) ^ 2 + (diffVec b₂ i₂ j₂ k) ^ 2 := by
    intro k
    dsimp only [Pi.add_apply]
    by_cases h1 : (fromIdx k).1 = b₁
    · have h2 : (fromIdx k).1 ≠ b₂ := h1.symm ▸ hb
      rw [diffVec_support_block b₂ i₂ j₂ k h2]; ring
    · rw [diffVec_support_block b₁ i₁ j₁ k h1]; ring
  simp_rw [hpt, Finset.sum_add_distrib]
  linarith [diffVec_normSq_le_two b₁ i₁ j₁, diffVec_normSq_le_two b₂ i₂ j₂]

private lemma hadamard_det_sq_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    A.det ^ 2 ≤ ∏ i : Fin n, ∑ j : Fin n, (A i j) ^ 2 := by
  let E := EuclideanSpace ℝ (Fin n)
  let e : OrthonormalBasis (Fin n) ℝ E := EuclideanSpace.basisFun (Fin n) ℝ
  let f : Fin n → E := fun i => WithLp.toLp 2 (A i)
  have hdim : Module.finrank ℝ E = Fintype.card (Fin n) := finrank_euclideanSpace
  let b : OrthonormalBasis (Fin n) ℝ E := InnerProductSpace.gramSchmidtOrthonormalBasis hdim f
  have hmat_e : e.toBasis.toMatrix f = Aᵀ := by
    ext j i
    rw [Module.Basis.toMatrix_apply]
    rfl
  have hdet_e : e.toBasis.det f = A.det := by
    rw [Module.Basis.det_apply, hmat_e, Matrix.det_transpose]
  have hmul : b.toBasis.toMatrix e.toBasis * e.toBasis.toMatrix f = b.toBasis.toMatrix f := by
    ext i j
    rw [Matrix.mul_apply, Module.Basis.toMatrix_apply]
    simp_rw [Module.Basis.toMatrix_apply]
    have hsum : ∑ k : Fin n, e.toBasis.repr (f j) k • e.toBasis k = f j :=
      e.toBasis.sum_repr (f j)
    have hmap := congrArg (fun x => b.toBasis.repr x i) hsum
    rw [map_sum] at hmap
    simp only [Finsupp.coe_finsetSum, Finset.sum_apply, map_smul, Finsupp.coe_smul,
      Pi.smul_apply, smul_eq_mul] at hmap
    rw [← hmap]
    exact Finset.sum_congr rfl (fun k _ => mul_comm _ _)
  have hQ_orth : (b.toBasis.toMatrix e.toBasis)ᵀ * (b.toBasis.toMatrix e.toBasis) = 1 := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      OrthonormalBasis.toMatrix_orthonormalBasis_conjTranspose_mul_self b e
  have hQ_det_sq : (b.toBasis.toMatrix e.toBasis).det ^ 2 = 1 := by
    have h := congrArg Matrix.det hQ_orth
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
    nlinarith
  have hdet_sq : A.det ^ 2 = (b.toBasis.det f) ^ 2 := by
    rw [← hdet_e, Module.Basis.det_apply, Module.Basis.det_apply, ← hmul, Matrix.det_mul]
    calc (e.toBasis.toMatrix f).det ^ 2
        = 1 * (e.toBasis.toMatrix f).det ^ 2 := by ring
      _ = (b.toBasis.toMatrix e.toBasis).det ^ 2 * (e.toBasis.toMatrix f).det ^ 2 := by
            rw [hQ_det_sq]
      _ = ((b.toBasis.toMatrix e.toBasis).det * (e.toBasis.toMatrix f).det) ^ 2 := by ring
  rw [hdet_sq, InnerProductSpace.gramSchmidtOrthonormalBasis_det hdim f, ← Finset.prod_pow]
  apply Finset.prod_le_prod
  · intro i _; positivity
  · intro i _
    have hcs : |⟪b i, f i⟫| ≤ ‖b i‖ * ‖f i‖ := abs_real_inner_le_norm (b i) (f i)
    have hbi : ‖b i‖ = 1 := b.orthonormal.1 i
    rw [hbi, one_mul] at hcs
    have hsq : ⟪b i, f i⟫ ^ 2 ≤ ‖f i‖ ^ 2 := by
      have h1 : |⟪b i, f i⟫| ^ 2 ≤ ‖f i‖ ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hcs 2
      simpa only [sq_abs] using h1
    have hnorm : ‖f i‖ ^ 2 = ∑ j : Fin n, (A i j) ^ 2 :=
      EuclideanSpace.real_norm_sq_eq (f i)
    exact hnorm ▸ hsq

private lemma exists_tight_full_rank (E I : Finset (Fin 24 → ℤ))
    (hunit : ∀ k : Fin 24, Pi.single k (1 : ℤ) ∈ I ∨ Pi.single k (-1 : ℤ) ∈ I)
    (v₀ : Fin 24 → ℚ) (hv₀E : ∀ r ∈ E, dotQ r v₀ = 0) (hv₀I : ∀ r ∈ I, 1 ≤ dotQ r v₀) :
    ∃ (v : Fin 24 → ℚ) (rows : Fin 24 → (Fin 24 → ℤ)) (b : Fin 24 → ℤ),
      (∀ r ∈ E, dotQ r v = 0) ∧
      (∀ r ∈ I, 1 ≤ dotQ r v) ∧
      (∀ j : Fin 24, (rows j ∈ E ∧ b j = 0) ∨ (rows j ∈ I ∧ b j = 1)) ∧
      (Matrix.of rows).det ≠ 0 ∧
      (∀ j : Fin 24, dotQ (rows j) v = (b j : ℚ)) := by
  let tight : (Fin 24 → ℚ) → Finset (Fin 24 → ℤ) :=
    fun v => E ∪ I.filter (fun r => dotQ r v = 1)
  let W : (Fin 24 → ℚ) → Submodule ℚ (Fin 24 → ℚ) :=
    fun v => Submodule.span ℚ ((tight v).image intToRat : Set (Fin 24 → ℚ))
  have hfin_top : Module.finrank ℚ (Fin 24 → ℚ) = 24 := by simp
  have hstep : ∀ d : ℕ, ∀ v : Fin 24 → ℚ,
      (∀ r ∈ E, dotQ r v = 0) → (∀ r ∈ I, 1 ≤ dotQ r v) →
      24 - Module.finrank ℚ (W v) ≤ d →
      ∃ v' : Fin 24 → ℚ, (∀ r ∈ E, dotQ r v' = 0) ∧ (∀ r ∈ I, 1 ≤ dotQ r v') ∧ W v' = ⊤ := by
    intro d
    induction d with
    | zero =>
      intro v hvE hvI hd
      have hle : Module.finrank ℚ (W v) ≤ 24 := by
        simpa [hfin_top] using Submodule.finrank_le (W v)
      have heq : Module.finrank ℚ (W v) = 24 := by omega
      exact ⟨v, hvE, hvI, Submodule.eq_top_of_finrank_eq (heq.trans hfin_top.symm)⟩
    | succ d ih =>
      intro v hvE hvI hd
      by_cases htop : W v = ⊤
      · exact ⟨v, hvE, hvI, htop⟩
      · obtain ⟨W', hcompl⟩ := Submodule.exists_isCompl (W v)
        have hW'_ne : W' ≠ ⊥ := by
          intro hbot
          have hs := hcompl.sup_eq_top
          rw [hbot, sup_bot_eq] at hs
          exact htop hs
        obtain ⟨u, huW', hu_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW'_ne
        let m := Module.finrank ℚ W'
        let b' : Module.Basis (Fin m) ℚ W' := Module.finBasis ℚ W'
        have hex_coord : ∃ i₀ : Fin m, b'.repr ⟨u, huW'⟩ i₀ ≠ 0 := by
          by_contra hall
          push Not at hall
          have hrepr : b'.repr ⟨u, huW'⟩ = 0 := by
            ext i; exact hall i
          have hu0 : (⟨u, huW'⟩ : W') = 0 := b'.repr.injective (hrepr.trans (map_zero _).symm)
          exact hu_ne (congrArg Subtype.val hu0)
        obtain ⟨i₀, hi₀⟩ := hex_coord
        let proj : (Fin 24 → ℚ) →ₗ[ℚ] W' := W'.projectionOnto (W v) hcompl.symm
        let ψ : (Fin 24 → ℚ) →ₗ[ℚ] ℚ := (b'.coord i₀).comp proj
        have hψ_W : ∀ w ∈ W v, ψ w = 0 := by
          intro w hw
          change b'.repr (proj w) i₀ = 0
          have hp : proj w = 0 := Submodule.projectionOnto_apply_right hcompl.symm ⟨w, hw⟩
          rw [hp, map_zero, Finsupp.zero_apply]
        have hψ_u : ψ u ≠ 0 := by
          change b'.repr (proj u) i₀ ≠ 0
          have hp : proj u = ⟨u, huW'⟩ := Submodule.projectionOnto_apply_left hcompl.symm ⟨u, huW'⟩
          rw [hp]; exact hi₀
        let dir : Fin 24 → ℚ := fun k => ψ (Pi.single k 1)
        have hdot_ψ : ∀ x : Fin 24 → ℚ, dotProduct x dir = ψ x := by
          intro x
          have hx : ∑ k : Fin 24, x k • Pi.single k (1 : ℚ) = x := by
            funext j
            rw [Finset.sum_apply]
            have hpt : ∀ k : Fin 24, (x k • Pi.single k (1 : ℚ)) j = if j = k then x j else 0 := by
              intro k
              by_cases hjk : j = k
              · subst hjk; simp
              · simp [hjk]
            simp_rw [hpt]
            simp
          have h1 := congrArg ψ hx
          rw [map_sum] at h1
          simp_rw [map_smul, smul_eq_mul] at h1
          exact h1
        have hdir_ne : dir ≠ 0 := by
          intro h0
          apply hψ_u
          rw [← hdot_ψ u, h0, dotProduct_zero]
        have hex_k : ∃ k : Fin 24, dir k ≠ 0 := by
          by_contra hall
          push Not at hall
          exact hdir_ne (funext hall)
        obtain ⟨k₀, hk₀⟩ := hex_k
        have hex_r0 : ∃ r₀ ∈ I, dotQ r₀ dir ≠ 0 := by
          rcases hunit k₀ with h1 | hm1
          · refine ⟨Pi.single k₀ 1, h1, ?_⟩
            rw [dotQ_single, Int.cast_one, one_mul]; exact hk₀
          · refine ⟨Pi.single k₀ (-1), hm1, ?_⟩
            rw [dotQ_single, Int.cast_neg, Int.cast_one, neg_one_mul]
            exact neg_ne_zero.mpr hk₀
        obtain ⟨r₀, hr₀I, hr₀_ne⟩ := hex_r0
        let dir' : Fin 24 → ℚ := if dotQ r₀ dir < 0 then dir else -dir
        have hdir'_W : ∀ w ∈ W v, dotProduct w dir' = 0 := by
          intro w hw
          dsimp only [dir']
          split_ifs
          · rw [hdot_ψ w, hψ_W w hw]
          · rw [dotProduct_neg, hdot_ψ w, hψ_W w hw, neg_zero]
        have hdir'_tight : ∀ r ∈ tight v, dotQ r dir' = 0 := by
          intro r hr
          exact hdir'_W (intToRat r) (Submodule.subset_span (Finset.mem_image_of_mem intToRat hr))
        have hr₀_neg : dotQ r₀ dir' < 0 := by
          dsimp only [dir']
          split_ifs with hlt
          · exact hlt
          · rw [dotQ_neg_right]
            have hpos : 0 < dotQ r₀ dir := lt_of_le_of_ne (not_lt.mp hlt) hr₀_ne.symm
            linarith
        let S : Finset (Fin 24 → ℤ) := I.filter (fun r => dotQ r dir' < 0)
        have hS_ne : S.Nonempty := ⟨r₀, Finset.mem_filter.mpr ⟨hr₀I, hr₀_neg⟩⟩
        let stepFn : (Fin 24 → ℤ) → ℚ := fun r => (dotQ r v - 1) / (-dotQ r dir')
        obtain ⟨rstar, hrstarS, hrstar_min⟩ := Finset.exists_min_image S stepFn hS_ne
        have hrstarI : rstar ∈ I := (Finset.mem_filter.mp hrstarS).1
        have hrstar_neg : dotQ rstar dir' < 0 := (Finset.mem_filter.mp hrstarS).2
        have hrstar_gt : 1 < dotQ rstar v := by
          have hge := hvI rstar hrstarI
          have hne : dotQ rstar v ≠ 1 := by
            intro heq
            have hmem : rstar ∈ tight v :=
              Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hrstarI, heq⟩)
            have hz := hdir'_tight rstar hmem
            linarith
          exact lt_of_le_of_ne hge hne.symm
        let lam : ℚ := stepFn rstar
        have hlam_pos : 0 < lam := div_pos (by linarith) (by linarith)
        let v' : Fin 24 → ℚ := v + lam • dir'
        have hv'E : ∀ r ∈ E, dotQ r v' = 0 := by
          intro r hr
          rw [dotQ_add_right, dotQ_smul_right, hvE r hr,
            hdir'_tight r (Finset.mem_union_left _ hr), mul_zero, add_zero]
        have hv'I : ∀ r ∈ I, 1 ≤ dotQ r v' := by
          intro r hr
          rw [dotQ_add_right, dotQ_smul_right]
          by_cases hneg : dotQ r dir' < 0
          · have hrS : r ∈ S := Finset.mem_filter.mpr ⟨hr, hneg⟩
            have hle : lam ≤ stepFn r := hrstar_min r hrS
            have hden_pos : 0 < -dotQ r dir' := by linarith
            have hmul : lam * (-dotQ r dir') ≤ dotQ r v - 1 := (le_div_iff₀ hden_pos).mp hle
            linarith
          · have hnn : 0 ≤ dotQ r dir' := not_lt.mp hneg
            have h1 := hvI r hr
            have h2 : 0 ≤ lam * dotQ r dir' := mul_nonneg hlam_pos.le hnn
            linarith
        have htight_sub : tight v ⊆ tight v' := by
          intro r hr
          rcases Finset.mem_union.mp hr with hrE | hrIf
          · exact Finset.mem_union_left _ hrE
          · obtain ⟨hrI, hr1⟩ := Finset.mem_filter.mp hrIf
            refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hrI, ?_⟩)
            rw [dotQ_add_right, dotQ_smul_right, hr1, hdir'_tight r hr, mul_zero, add_zero]
        have hrstar_tight : rstar ∈ tight v' := by
          refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hrstarI, ?_⟩)
          rw [dotQ_add_right, dotQ_smul_right]
          have hdir_ne' : dotQ rstar dir' ≠ 0 := by linarith
          dsimp only [lam, stepFn]
          have hcalc : (dotQ rstar v - 1) / (-dotQ rstar dir') * dotQ rstar dir' = -(dotQ rstar v - 1) := by
            field_simp [hdir_ne']
          linarith
        have hW_le : W v ≤ W v' := Submodule.span_mono (Finset.image_subset_image htight_sub)
        have hrstar_notW : intToRat rstar ∉ W v := by
          intro hmem
          have hz := hdir'_W (intToRat rstar) hmem
          change dotQ rstar dir' = 0 at hz
          linarith
        have hW_lt : W v < W v' := lt_of_le_of_ne hW_le (fun heq =>
          hrstar_notW (heq ▸ Submodule.subset_span (Finset.mem_image_of_mem intToRat hrstar_tight)))
        have hrank_lt : Module.finrank ℚ (W v) < Module.finrank ℚ (W v') :=
          Submodule.finrank_lt_finrank_of_lt hW_lt
        have hrank_le : Module.finrank ℚ (W v') ≤ 24 := by
          simpa [hfin_top] using Submodule.finrank_le (W v')
        exact ih v' hv'E hv'I (by omega)
  obtain ⟨v, hvE, hvI, hWtop⟩ := hstep 24 v₀ hv₀E hv₀I (by omega)
  let s : Finset (Fin 24 → ℚ) := (tight v).image intToRat
  have hspan_s : Submodule.span ℚ (s : Set (Fin 24 → ℚ)) = ⊤ := hWtop
  obtain ⟨B, hBs, hBspan, hBli⟩ := exists_linearIndependent ℚ (s : Set (Fin 24 → ℚ))
  have hBspan_top : Submodule.span ℚ B = ⊤ := hBspan.trans hspan_s
  have hBfin : B.Finite := s.finite_toSet.subset hBs
  let _ : Fintype B := hBfin.fintype
  let basisB : Module.Basis B ℚ (Fin 24 → ℚ) :=
    Module.Basis.mk hBli (by rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, hBspan_top])
  have hBcard : Fintype.card B = 24 := by
    have h := Module.finrank_eq_card_basis basisB
    rw [hfin_top] at h
    exact h.symm
  let eB : Fin 24 ≃ B := (Fintype.equivFinOfCardEq hBcard).symm
  have hrow_ex : ∀ j : Fin 24, ∃ r ∈ tight v, intToRat r = (eB j : Fin 24 → ℚ) := by
    intro j
    have hmem : (eB j : Fin 24 → ℚ) ∈ s := hBs (eB j).2
    exact Finset.mem_image.mp hmem
  let rows : Fin 24 → (Fin 24 → ℤ) := fun j => Classical.choose (hrow_ex j)
  have hrows_tight (j : Fin 24) : rows j ∈ tight v := (Classical.choose_spec (hrow_ex j)).1
  have hrows_eq (j : Fin 24) : intToRat (rows j) = (eB j : Fin 24 → ℚ) :=
    (Classical.choose_spec (hrow_ex j)).2
  let b : Fin 24 → ℤ := fun j => if rows j ∈ E then 0 else 1
  have hrows_b (j : Fin 24) : (rows j ∈ E ∧ b j = 0) ∨ (rows j ∈ I ∧ b j = 1) := by
    by_cases hE : rows j ∈ E
    · exact Or.inl ⟨hE, if_pos hE⟩
    · rcases Finset.mem_union.mp (hrows_tight j) with hE' | hIf
      · exact absurd hE' hE
      · exact Or.inr ⟨(Finset.mem_filter.mp hIf).1, if_neg hE⟩
  have hrows_dot (j : Fin 24) : dotQ (rows j) v = (b j : ℚ) := by
    by_cases hE : rows j ∈ E
    · simp only [b, if_pos hE, Int.cast_zero]
      exact hvE (rows j) hE
    · simp only [b, if_neg hE, Int.cast_one]
      rcases Finset.mem_union.mp (hrows_tight j) with hE' | hIf
      · exact absurd hE' hE
      · exact (Finset.mem_filter.mp hIf).2
  have hli_rows : LinearIndependent ℚ (fun j : Fin 24 => intToRat (rows j)) := by
    have h1 : (fun j : Fin 24 => intToRat (rows j)) = (fun x : B => (x : Fin 24 → ℚ)) ∘ eB := by
      funext j; exact hrows_eq j
    rw [h1]
    exact hBli.comp eB eB.injective
  have hdetQ : (Matrix.of (fun j : Fin 24 => intToRat (rows j))).det ≠ 0 := by
    let Mq : Matrix (Fin 24) (Fin 24) ℚ := Matrix.of (fun j => intToRat (rows j))
    intro h0
    have h0T : Mqᵀ.det = 0 := by rw [Matrix.det_transpose]; exact h0
    obtain ⟨c, hc_ne, hc_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0T
    have hsum0 : ∑ j : Fin 24, c j • intToRat (rows j) = 0 := by
      funext k
      have hk := congrFun hc_mul k
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hk ⊢
      rw [← hk]
      exact Finset.sum_congr rfl (fun j _ => mul_comm _ _)
    have hc0 : ∀ j : Fin 24, c j = 0 := fun j =>
      linearIndependent_iff'.mp hli_rows Finset.univ c hsum0 j (Finset.mem_univ j)
    exact hc_ne (funext hc0)
  have hdetZ : (Matrix.of rows).det ≠ 0 := by
    intro h0
    apply hdetQ
    have hmap : (Matrix.of rows).map (Int.castRingHom ℚ) =
        Matrix.of (fun j => intToRat (rows j)) := by
      ext i j; rfl
    rw [← hmap]
    have hdet_cast : ((Matrix.of rows).map (Int.castRingHom ℚ)).det = ((Matrix.of rows).det : ℚ) :=
      (RingHom.map_det (Int.castRingHom ℚ) (Matrix.of rows)).symm
    rw [hdet_cast, h0, Int.cast_zero]
  exact ⟨v, rows, b, hvE, hvI, hrows_b, hdetZ, hrows_dot⟩

private lemma exists_bounded_int_solution (E I : Finset (Fin 24 → ℤ))
    (hnormE : ∀ r ∈ E, ∑ k : Fin 24, (r k) ^ 2 ≤ 4)
    (hnormI : ∀ r ∈ I, ∑ k : Fin 24, (r k) ^ 2 ≤ 4)
    (hunit : ∀ k : Fin 24, Pi.single k (1 : ℤ) ∈ I ∨ Pi.single k (-1 : ℤ) ∈ I)
    (v_raw : Fin 24 → ℚ) (hE0 : ∀ r ∈ E, dotQ r v_raw = 0) (hI0 : ∀ r ∈ I, 0 < dotQ r v_raw) :
    ∃ v_int : Fin 24 → ℤ,
      (∀ r ∈ E, dotQ r (intToRat v_int) = 0) ∧
      (∀ r ∈ I, 0 < dotQ r (intToRat v_int)) ∧
      (∀ k : Fin 24, -(5 ^ 12 : ℤ) ≤ v_int k ∧ v_int k ≤ (5 ^ 12 : ℤ)) := by
  have hI_ne : I.Nonempty := by
    rcases hunit 0 with h1 | hm1
    · exact ⟨_, h1⟩
    · exact ⟨_, hm1⟩
  obtain ⟨r_min, hr_minI, hr_min_le⟩ := Finset.exists_min_image I (fun r => dotQ r v_raw) hI_ne
  let m : ℚ := dotQ r_min v_raw
  have hm_pos : 0 < m := hI0 r_min hr_minI
  let v₀ : Fin 24 → ℚ := m⁻¹ • v_raw
  have hv₀E : ∀ r ∈ E, dotQ r v₀ = 0 := by
    intro r hr; rw [dotQ_smul_right, hE0 r hr, mul_zero]
  have hv₀I : ∀ r ∈ I, 1 ≤ dotQ r v₀ := by
    intro r hr
    rw [dotQ_smul_right]
    have hle : m ≤ dotQ r v_raw := hr_min_le r hr
    have h1 : m⁻¹ * m ≤ m⁻¹ * dotQ r v_raw :=
      mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hm_pos.le)
    rwa [inv_mul_cancel₀ hm_pos.ne'] at h1
  obtain ⟨v, rows, b, hvE, hvI, hrows_b, hdetZ, hrows_dot⟩ :=
    exists_tight_full_rank E I hunit v₀ hv₀E hv₀I
  let M : Matrix (Fin 24) (Fin 24) ℤ := Matrix.of rows
  let Mq : Matrix (Fin 24) (Fin 24) ℚ := M.map (Int.castRingHom ℚ)
  have hMq_mul : Mq *ᵥ v = intToRat b := by
    funext j
    exact hrows_dot j
  have hMq_det : Mq.det = (M.det : ℚ) := (RingHom.map_det (Int.castRingHom ℚ) M).symm
  have hcramer_eq : ∀ k : Fin 24, (M.det : ℚ) * v k = (M.cramer b k : ℚ) := by
    intro k
    have h1 : Mq.adjugate *ᵥ (Mq *ᵥ v) = Mq.det • v := by
      rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
    rw [hMq_mul, ← Matrix.cramer_eq_adjugate_mulVec] at h1
    have hk := congrFun h1 k
    simp only [Pi.smul_apply, smul_eq_mul, hMq_det, Matrix.cramer_apply] at hk ⊢
    rw [← hk]
    have hupd : Mq.updateCol k (intToRat b) = (M.updateCol k b).map (Int.castRingHom ℚ) := by
      ext i j
      by_cases hjk : j = k
      · subst hjk; simp [Matrix.updateCol_self, intToRat]
      · simp [Matrix.updateCol_ne hjk, Mq]
    rw [hupd]
    exact (RingHom.map_det (Int.castRingHom ℚ) (M.updateCol k b)).symm
  let D : ℤ := M.det
  let v_int : Fin 24 → ℤ := fun k => if 0 < D then M.cramer b k else -M.cramer b k
  have hv_int_scale : intToRat v_int = ((|D| : ℤ) : ℚ) • v := by
    funext k
    dsimp only [intToRat, v_int, Pi.smul_apply, smul_eq_mul]
    split_ifs with hpos
    · rw [abs_of_pos hpos, ← hcramer_eq k]
    · have hneg : D < 0 := lt_of_le_of_ne (not_lt.mp hpos) hdetZ
      rw [abs_of_neg hneg, Int.cast_neg, Int.cast_neg, ← hcramer_eq k]
      ring
  have hD_abs_pos : (0 : ℚ) < ((|D| : ℤ) : ℚ) := by
    exact_mod_cast abs_pos.mpr hdetZ
  refine ⟨v_int, ?_, ?_, ?_⟩
  · intro r hr
    rw [hv_int_scale, dotQ_smul_right, hvE r hr, mul_zero]
  · intro r hr
    rw [hv_int_scale, dotQ_smul_right]
    have h1 := hvI r hr
    nlinarith
  · intro k
    have habs_eq : |v_int k| = |(M.updateCol k b).det| := by
      dsimp only [v_int]
      rw [Matrix.cramer_apply]
      split_ifs
      · rfl
      · exact abs_neg _
    let A : Matrix (Fin 24) (Fin 24) ℝ := (M.updateCol k b).map (Int.castRingHom ℝ)
    have hAdet : A.det = ((M.updateCol k b).det : ℝ) :=
      (RingHom.map_det (Int.castRingHom ℝ) (M.updateCol k b)).symm
    have hrow_sq : ∀ j : Fin 24, ∑ l : Fin 24, (A j l) ^ 2 ≤ 5 := by
      intro j
      have hnorm_row : ∑ l : Fin 24, (rows j l) ^ 2 ≤ 4 := by
        rcases hrows_b j with ⟨hE, _⟩ | ⟨hI, _⟩
        · exact hnormE (rows j) hE
        · exact hnormI (rows j) hI
      have hb_sq : (b j) ^ 2 ≤ 1 := by
        rcases hrows_b j with ⟨_, hb0⟩ | ⟨_, hb1⟩
        · rw [hb0]; norm_num
        · rw [hb1]; norm_num
      have hsum_int : ∑ l : Fin 24, ((M.updateCol k b) j l) ^ 2 ≤ 5 := by
        have h1 := (Finset.add_sum_erase Finset.univ (fun l : Fin 24 => ((M.updateCol k b) j l) ^ 2)
          (Finset.mem_univ k)).symm
        have h2 := (Finset.add_sum_erase Finset.univ (fun l : Fin 24 => (rows j l) ^ 2)
          (Finset.mem_univ k)).symm
        have herase : ∑ l ∈ Finset.univ.erase k, ((M.updateCol k b) j l) ^ 2 =
            ∑ l ∈ Finset.univ.erase k, (rows j l) ^ 2 := by
          apply Finset.sum_congr rfl
          intro l hl
          have hlk : l ≠ k := Finset.ne_of_mem_erase hl
          simp [Matrix.updateCol_ne hlk, M]
        have hk_self : ((M.updateCol k b) j k) ^ 2 = (b j) ^ 2 := by
          simp [Matrix.updateCol_self]
        have hk_nn : 0 ≤ (rows j k) ^ 2 := sq_nonneg _
        linarith
      have hcast : ∑ l : Fin 24, (A j l) ^ 2 =
          ((∑ l : Fin 24, ((M.updateCol k b) j l) ^ 2 : ℤ) : ℝ) := by
        push_cast
        rfl
      rw [hcast]
      exact_mod_cast hsum_int
    have hhad := hadamard_det_sq_le A
    have hprod_le : ∏ j : Fin 24, ∑ l : Fin 24, (A j l) ^ 2 ≤ ∏ _j : Fin 24, (5 : ℝ) := by
      apply Finset.prod_le_prod
      · intro j _; exact Finset.sum_nonneg (fun l _ => sq_nonneg _)
      · intro j _; exact hrow_sq j
    have hsq_R : (|(M.updateCol k b).det| : ℝ) ^ 2 ≤ ((5 ^ 12 : ℤ) : ℝ) ^ 2 := by
      have h5 : ∏ _j : Fin 24, (5 : ℝ) = ((5 ^ 12 : ℤ) : ℝ) ^ 2 := by norm_num
      have hsq' : (|(M.updateCol k b).det| : ℝ) ^ 2 = A.det ^ 2 := by
        rw [hAdet]; simp [sq_abs]
      linarith
    have hle_R : (|(M.updateCol k b).det| : ℝ) ≤ ((5 ^ 12 : ℤ) : ℝ) :=
      le_of_sq_le_sq hsq_R (by positivity)
    have hle_Z : |v_int k| ≤ (5 ^ 12 : ℤ) := by
      rw [habs_eq]
      exact_mod_cast hle_R
    exact abs_le.mp hle_Z

private theorem main_impl : OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1.H3 := by
  rintro ⟨X, Y, Z, W, c, P, S, pos, hX, hY, hc, hXZ, htwinXZ, htwinYW, htwinXYZW,
    hP0, hS0, hcard6, hS_XY, hS_ZW, hmiss, hnofix, hextra⟩
  have hZ : Function.Injective Z := fun i j hij => hX ((htwinXZ i j).1.mpr hij)
  have hW : Function.Injective W := fun i j hij => hY ((htwinYW i j).1.mpr hij)
  have hpc_ex : ∀ j : Fin 6, ∃ p : Fin 7 × Fin 7, Z p.1 + Y p.2 = c j := by
    intro j
    let h_j : Fin 6 := if j = 0 then 1 else 0
    have hne : j ≠ h_j := by
      dsimp only [h_j]
      split_ifs with hj0
      · rw [hj0]; decide
      · exact hj0
    obtain ⟨i, hi⟩ := (hmiss h_j j).mpr hne
    exact ⟨(i, P h_j i), hi⟩
  let pc : Fin 6 → Fin 7 × Fin 7 := fun j => Classical.choose (hpc_ex j)
  have hpc_eq (j : Fin 6) : Z (pc j).1 + Y (pc j).2 = c j := Classical.choose_spec (hpc_ex j)
  let origF : Fin 4 → Fin 7 → ℚ := fun b =>
    match b with
    | ⟨0, _⟩ => X
    | ⟨1, _⟩ => Y
    | ⟨2, _⟩ => Z
    | ⟨3, _⟩ => W
  let v_raw : Fin 24 → ℚ := fun k =>
    let p : Fin 4 × Fin 6 := fromIdx k
    origF p.1 ⟨p.2.val + 1, by have := p.2.isLt; omega⟩ - origF p.1 0
  have hcoord_raw (b : Fin 4) (i : Fin 7) : coord v_raw b i = origF b i - origF b 0 := by
    unfold coord
    split_ifs with hi
    · have hp : fromIdx (toIdx b ⟨i.val - 1, by have := i.isLt; omega⟩) =
          (b, ⟨i.val - 1, by have := i.isLt; omega⟩) :=
        Equiv.symm_apply_apply (finProdFinEquiv : Fin 4 × Fin 6 ≃ Fin 24) _
      dsimp only [v_raw]
      simp only [hp]
      have hidx : (⟨i.val - 1 + 1, by have := i.isLt; omega⟩ : Fin 7) = i :=
        Fin.ext (by dsimp; omega)
      rw [hidx]
    · have hi0 : i = 0 := Fin.ext (by omega)
      subst hi0; simp
  let AllRows : Finset (Fin 24 → ℤ) :=
    ((Finset.univ : Finset (Fin 4 × Fin 7 × Fin 7)).image
      fun p => diffVec p.1 p.2.1 p.2.2) ∪
    (((Finset.univ : Finset (Fin 4 × Fin 4)).filter fun p => p.1 ≠ p.2) ×ˢ
      (Finset.univ : Finset (Fin 7 × Fin 7 × Fin 7 × Fin 7))).image
      fun q => diffVec q.1.1 q.2.1 q.2.2.1 + diffVec q.1.2 q.2.2.2.1 q.2.2.2.2
  have hmem_diff (b : Fin 4) (i j : Fin 7) : diffVec b i j ∈ AllRows :=
    Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(b, i, j), Finset.mem_univ _, rfl⟩)
  have hmem_add {b₁ b₂ : Fin 4} (hb : b₁ ≠ b₂) (i₁ j₁ i₂ j₂ : Fin 7) :
      diffVec b₁ i₁ j₁ + diffVec b₂ i₂ j₂ ∈ AllRows :=
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨((b₁, b₂), (i₁, j₁, i₂, j₂)),
      Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩, Finset.mem_univ _⟩, rfl⟩)
  have hnorm_all : ∀ r ∈ AllRows, ∑ k : Fin 24, (r k) ^ 2 ≤ 4 := by
    intro r hr
    rcases Finset.mem_union.mp hr with h1 | h2
    · obtain ⟨⟨b, i, j⟩, _, rfl⟩ := Finset.mem_image.mp h1
      linarith [diffVec_normSq_le_two b i j]
    · obtain ⟨⟨⟨b₁, b₂⟩, ⟨i₁, j₁, i₂, j₂⟩⟩, hmem, rfl⟩ := Finset.mem_image.mp h2
      have hb : b₁ ≠ b₂ := (Finset.mem_filter.mp (Finset.mem_product.mp hmem).1).2
      exact add_diffVec_normSq_le_four hb i₁ j₁ i₂ j₂
  let E : Finset (Fin 24 → ℤ) := AllRows.filter (fun r => dotQ r v_raw = 0)
  let I : Finset (Fin 24 → ℤ) := AllRows.filter (fun r => 0 < dotQ r v_raw)
  have hunit : ∀ k : Fin 24, Pi.single k (1 : ℤ) ∈ I ∨ Pi.single k (-1 : ℤ) ∈ I := by
    intro k
    let p : Fin 4 × Fin 6 := fromIdx k
    let b : Fin 4 := p.1
    let i : Fin 7 := ⟨p.2.val + 1, by have := p.2.isLt; omega⟩
    have hi_ne : i ≠ 0 := by intro h; have := congrArg Fin.val h; dsimp [i] at this; omega
    have heq_pos : diffVec b i 0 = Pi.single k (1 : ℤ) := by
      unfold diffVec unitVec
      have hi_pos : 0 < i.val := by dsimp [i]; omega
      have h0_not : ¬ (0 < (0 : Fin 7).val) := by decide
      simp only [dif_pos hi_pos, dif_neg h0_not, sub_zero]
      have hp_eq : toIdx b ⟨i.val - 1, by have := i.isLt; omega⟩ = k := by
        have h2 : (⟨i.val - 1, by have := i.isLt; omega⟩ : Fin 6) = p.2 := Fin.ext (by simp [i])
        rw [h2]; exact (finProdFinEquiv : Fin 4 × Fin 6 ≃ Fin 24).apply_symm_apply k
      rw [hp_eq]
    have heq_neg : diffVec b 0 i = Pi.single k (-1 : ℤ) := by
      have hsub : diffVec b 0 i = -diffVec b i 0 := by
        unfold diffVec; abel
      rw [hsub, heq_pos]
      funext j
      by_cases hjk : j = k
      · subst hjk; simp
      · simp [Pi.single_eq_of_ne hjk]
    have horig_inj : ∀ b' : Fin 4, Function.Injective (origF b') := by
      intro b'
      fin_cases b'
      · exact hX
      · exact hY
      · exact hZ
      · exact hW
    have hval_ne : v_raw k ≠ 0 := by
      dsimp only [v_raw]
      exact sub_ne_zero.mpr (fun heq => hi_ne (horig_inj b heq))
    rcases lt_or_gt_of_ne hval_ne with hlt | hgt
    · refine Or.inr (Finset.mem_filter.mpr ⟨heq_neg ▸ hmem_diff b 0 i, ?_⟩)
      rw [dotQ_single, Int.cast_neg, Int.cast_one, neg_one_mul]; linarith
    · refine Or.inl (Finset.mem_filter.mpr ⟨heq_pos ▸ hmem_diff b i 0, ?_⟩)
      rw [dotQ_single, Int.cast_one, one_mul]; exact hgt
  obtain ⟨v_int, hvE, hvI, hvB⟩ := exists_bounded_int_solution E I
    (fun r hr => hnorm_all r (Finset.mem_filter.mp hr).1)
    (fun r hr => hnorm_all r (Finset.mem_filter.mp hr).1)
    hunit v_raw
    (fun r hr => (Finset.mem_filter.mp hr).2)
    (fun r hr => (Finset.mem_filter.mp hr).2)
  let rawInt : Fin 4 → Fin 7 → ℤ := fun b i =>
    if h : 0 < i.val then v_int (toIdx b ⟨i.val - 1, by have := i.isLt; omega⟩) else 0
  have hraw_bound (b : Fin 4) (i : Fin 7) : -(5 ^ 12 : ℤ) ≤ rawInt b i ∧ rawInt b i ≤ (5 ^ 12 : ℤ) := by
    dsimp only [rawInt]
    split_ifs with hi
    · exact hvB _
    · constructor <;> norm_num
  let a : Fin 4 → Fin 7 → Fin (2 * 5 ^ 12 + 1) := fun b i =>
    ⟨(rawInt b i + (5 ^ 12 : ℤ)).toNat, by
      have hb := hraw_bound b i
      omega⟩
  have ha_cast (b : Fin 4) (i : Fin 7) :
      ((a b i).val : ℚ) = coord (intToRat v_int) b i + ((5 ^ 12 : ℤ) : ℚ) := by
    have hb := hraw_bound b i
    have hnat : ((a b i).val : ℤ) = rawInt b i + (5 ^ 12 : ℤ) := by
      change (((rawInt b i + (5 ^ 12 : ℤ)).toNat : ℤ)) = rawInt b i + (5 ^ 12 : ℤ)
      omega
    have hq : ((a b i).val : ℚ) = (rawInt b i : ℚ) + ((5 ^ 12 : ℤ) : ℚ) := by
      exact_mod_cast hnat
    rw [hq]
    congr 1
    dsimp only [rawInt, coord, intToRat]
    split_ifs <;> simp
  have hdiff_pres (b : Fin 4) (i j : Fin 7) :
      (origF b i = origF b j ↔ ((a b i).val : ℚ) = ((a b j).val : ℚ)) ∧
      (origF b i < origF b j ↔ ((a b i).val : ℚ) < ((a b j).val : ℚ)) := by
    have hraw_eq : dotQ (diffVec b j i) v_raw = origF b j - origF b i := by
      rw [dotQ_diffVec, hcoord_raw, hcoord_raw]; ring
    have hnew_eq : dotQ (diffVec b j i) (intToRat v_int) =
        ((a b j).val : ℚ) - ((a b i).val : ℚ) := by
      rw [dotQ_diffVec, ha_cast, ha_cast]; ring
    have hraw_rev : dotQ (diffVec b i j) v_raw = origF b i - origF b j := by
      rw [dotQ_diffVec, hcoord_raw, hcoord_raw]; ring
    have hnew_rev : dotQ (diffVec b i j) (intToRat v_int) =
        ((a b i).val : ℚ) - ((a b j).val : ℚ) := by
      rw [dotQ_diffVec, ha_cast, ha_cast]; ring
    have heq_imp : origF b i = origF b j → ((a b i).val : ℚ) = ((a b j).val : ℚ) := by
      intro h
      have h0 := hvE (diffVec b j i) (Finset.mem_filter.mpr ⟨hmem_diff b j i, by rw [hraw_eq, h, sub_self]⟩)
      rw [hnew_eq] at h0; linarith
    have hlt_imp : origF b i < origF b j → ((a b i).val : ℚ) < ((a b j).val : ℚ) := by
      intro h
      have hp := hvI (diffVec b j i) (Finset.mem_filter.mpr ⟨hmem_diff b j i, by rw [hraw_eq]; linarith⟩)
      rw [hnew_eq] at hp; linarith
    have hgt_imp : origF b j < origF b i → ((a b j).val : ℚ) < ((a b i).val : ℚ) := by
      intro h
      have hp := hvI (diffVec b i j) (Finset.mem_filter.mpr ⟨hmem_diff b i j, by rw [hraw_rev]; linarith⟩)
      rw [hnew_rev] at hp; linarith
    constructor
    · constructor
      · exact heq_imp
      · intro h
        rcases lt_trichotomy (origF b i) (origF b j) with hlt | heq | hgt
        · exact absurd h (hlt_imp hlt).ne
        · exact heq
        · exact absurd h.symm (hgt_imp hgt).ne
    · constructor
      · exact hlt_imp
      · intro h
        rcases lt_trichotomy (origF b i) (origF b j) with hlt | heq | hgt
        · exact hlt
        · exact absurd h (by rw [heq_imp heq]; exact lt_irrefl _)
        · exact absurd (lt_trans h (hgt_imp hgt)) (lt_irrefl _)
  have h2_pres {b₁ b₂ : Fin 4} (hb : b₁ ≠ b₂) (i₁ j₁ i₂ j₂ : Fin 7) :
      ((origF b₁ i₁ - origF b₁ j₁) + (origF b₂ i₂ - origF b₂ j₂) = 0 ↔
        (((a b₁ i₁).val : ℚ) - ((a b₁ j₁).val : ℚ)) +
        (((a b₂ i₂).val : ℚ) - ((a b₂ j₂).val : ℚ)) = 0) ∧
      (0 < (origF b₁ i₁ - origF b₁ j₁) + (origF b₂ i₂ - origF b₂ j₂) ↔
        0 < (((a b₁ i₁).val : ℚ) - ((a b₁ j₁).val : ℚ)) +
        (((a b₂ i₂).val : ℚ) - ((a b₂ j₂).val : ℚ))) := by
    let r := diffVec b₁ i₁ j₁ + diffVec b₂ i₂ j₂
    let r' := diffVec b₁ j₁ i₁ + diffVec b₂ j₂ i₂
    have hr_raw : dotQ r v_raw = (origF b₁ i₁ - origF b₁ j₁) + (origF b₂ i₂ - origF b₂ j₂) := by
      dsimp only [r]; rw [dotQ_add_left, dotQ_diffVec, dotQ_diffVec,
        hcoord_raw, hcoord_raw, hcoord_raw, hcoord_raw]; ring
    have hr_new : dotQ r (intToRat v_int) =
        (((a b₁ i₁).val : ℚ) - ((a b₁ j₁).val : ℚ)) +
        (((a b₂ i₂).val : ℚ) - ((a b₂ j₂).val : ℚ)) := by
      dsimp only [r]; rw [dotQ_add_left, dotQ_diffVec, dotQ_diffVec,
        ha_cast, ha_cast, ha_cast, ha_cast]; ring
    have hr'_raw : dotQ r' v_raw = -((origF b₁ i₁ - origF b₁ j₁) + (origF b₂ i₂ - origF b₂ j₂)) := by
      dsimp only [r']; rw [dotQ_add_left, dotQ_diffVec, dotQ_diffVec,
        hcoord_raw, hcoord_raw, hcoord_raw, hcoord_raw]; ring
    have hr'_new : dotQ r' (intToRat v_int) =
        -((((a b₁ i₁).val : ℚ) - ((a b₁ j₁).val : ℚ)) +
        (((a b₂ i₂).val : ℚ) - ((a b₂ j₂).val : ℚ))) := by
      dsimp only [r']; rw [dotQ_add_left, dotQ_diffVec, dotQ_diffVec,
        ha_cast, ha_cast, ha_cast, ha_cast]; ring
    have h0_imp : dotQ r v_raw = 0 → dotQ r (intToRat v_int) = 0 := fun h =>
      hvE r (Finset.mem_filter.mpr ⟨hmem_add hb i₁ j₁ i₂ j₂, h⟩)
    have hp_imp : 0 < dotQ r v_raw → 0 < dotQ r (intToRat v_int) := fun h =>
      hvI r (Finset.mem_filter.mpr ⟨hmem_add hb i₁ j₁ i₂ j₂, h⟩)
    have hn_imp : dotQ r v_raw < 0 → dotQ r (intToRat v_int) < 0 := by
      intro h
      have hp' := hvI r' (Finset.mem_filter.mpr ⟨hmem_add hb j₁ i₁ j₂ i₂, by linarith⟩)
      linarith
    rw [← hr_raw, ← hr_new]
    constructor
    · constructor
      · exact h0_imp
      · intro h
        rcases lt_trichotomy (dotQ r v_raw) 0 with hlt | heq | hgt
        · exact absurd h (hn_imp hlt).ne
        · exact heq
        · exact absurd h (hp_imp hgt).ne'
    · constructor
      · exact hp_imp
      · intro h
        rcases lt_trichotomy (dotQ r v_raw) 0 with hlt | heq | hgt
        · exact absurd (lt_trans h (hn_imp hlt)) (lt_irrefl _)
        · rw [h0_imp heq] at h; exact absurd h (lt_irrefl _)
        · exact hgt
  refine ⟨a, pc, P, S, pos, ?_⟩
  dsimp only
  let X' : Fin 7 → ℚ := fun i => ((a 0 i).val : ℚ)
  let Y' : Fin 7 → ℚ := fun i => ((a 1 i).val : ℚ)
  let Z' : Fin 7 → ℚ := fun i => ((a 2 i).val : ℚ)
  let W' : Fin 7 → ℚ := fun i => ((a 3 i).val : ℚ)
  let c' : Fin 6 → ℚ := fun j => Z' (pc j).1 + Y' (pc j).2
  let u' : Fin 6 → Fin 7 → ℚ := fun h i => Z' i + Y' (P h i)
  have hX'_inj : Function.Injective X' := fun i j hij => hX ((hdiff_pres 0 i j).1.mpr hij)
  have hY'_inj : Function.Injective Y' := fun i j hij => hY ((hdiff_pres 1 i j).1.mpr hij)
  have hc'_inj : Function.Injective c' := by
    intro j₁ j₂ hij
    apply hc
    have h0 := (h2_pres (by decide : (2 : Fin 4) ≠ 1) (pc j₁).1 (pc j₂).1 (pc j₁).2 (pc j₂).2).1.mpr
      (by dsimp only [c', Z', Y'] at hij; linarith)
    change (Z (pc j₁).1 - Z (pc j₂).1) + (Y (pc j₁).2 - Y (pc j₂).2) = 0 at h0
    rw [← hpc_eq j₁, ← hpc_eq j₂]; linarith
  have hXZ'_inj : Function.Injective (fun i => X' i - Z' i) := by
    intro i j hij
    apply hXZ
    have h0 := (h2_pres (by decide : (0 : Fin 4) ≠ 2) i j j i).1.mpr
      (by dsimp only [X', Z'] at hij; linarith)
    change (X i - X j) + (Z j - Z i) = 0 at h0
    linarith
  have htwinXZ' : ∀ i j, (X' i = X' j ↔ Z' i = Z' j) ∧
      (X' i < X' j → (pos = true → Z' i < Z' j) ∧ (pos = false → Z' j < Z' i)) := by
    intro i j
    constructor
    · rw [← (hdiff_pres 0 i j).1, ← (hdiff_pres 2 i j).1]; exact (htwinXZ i j).1
    · intro hlt
      have hlt0 := (hdiff_pres 0 i j).2.mpr hlt
      exact ⟨fun hp => (hdiff_pres 2 i j).2.mp (((htwinXZ i j).2 hlt0).1 hp),
             fun hf => (hdiff_pres 2 j i).2.mp (((htwinXZ i j).2 hlt0).2 hf)⟩
  have htwinYW' : ∀ i j, (Y' i = Y' j ↔ W' i = W' j) ∧
      (Y' i < Y' j → (pos = true → W' i < W' j) ∧ (pos = false → W' j < W' i)) := by
    intro i j
    constructor
    · rw [← (hdiff_pres 1 i j).1, ← (hdiff_pres 3 i j).1]; exact (htwinYW i j).1
    · intro hlt
      have hlt0 := (hdiff_pres 1 i j).2.mpr hlt
      exact ⟨fun hp => (hdiff_pres 3 i j).2.mp (((htwinYW i j).2 hlt0).1 hp),
             fun hf => (hdiff_pres 3 j i).2.mp (((htwinYW i j).2 hlt0).2 hf)⟩
  have hXY_eq (i j : Fin 7) : X i + Y i = X j + Y j ↔ X' i + Y' i = X' j + Y' j := by
    have h := (h2_pres (by decide : (0 : Fin 4) ≠ 1) i j i j).1
    change (X i - X j) + (Y i - Y j) = 0 ↔ (X' i - X' j) + (Y' i - Y' j) = 0 at h
    constructor <;> intro heq <;> [have := h.mp (by linarith); have := h.mpr (by linarith)] <;> linarith
  have hXY_lt (i j : Fin 7) : X i + Y i < X j + Y j ↔ X' i + Y' i < X' j + Y' j := by
    have h := (h2_pres (by decide : (0 : Fin 4) ≠ 1) j i j i).2
    change 0 < (X j - X i) + (Y j - Y i) ↔ 0 < (X' j - X' i) + (Y' j - Y' i) at h
    constructor <;> intro hlt <;> [have := h.mp (by linarith); have := h.mpr (by linarith)] <;> linarith
  have hZW_eq (i j : Fin 7) : Z i + W i = Z j + W j ↔ Z' i + W' i = Z' j + W' j := by
    have h := (h2_pres (by decide : (2 : Fin 4) ≠ 3) i j i j).1
    change (Z i - Z j) + (W i - W j) = 0 ↔ (Z' i - Z' j) + (W' i - W' j) = 0 at h
    constructor <;> intro heq <;> [have := h.mp (by linarith); have := h.mpr (by linarith)] <;> linarith
  have hZW_lt (i j : Fin 7) : Z i + W i < Z j + W j ↔ Z' i + W' i < Z' j + W' j := by
    have h := (h2_pres (by decide : (2 : Fin 4) ≠ 3) j i j i).2
    change 0 < (Z j - Z i) + (W j - W i) ↔ 0 < (Z' j - Z' i) + (W' j - W' i) at h
    constructor <;> intro hlt <;> [have := h.mp (by linarith); have := h.mpr (by linarith)] <;> linarith
  have htwinXYZW' : ∀ i j, (X' i + Y' i = X' j + Y' j ↔ Z' i + W' i = Z' j + W' j) ∧
      (X' i + Y' i < X' j + Y' j →
        (pos = true → Z' i + W' i < Z' j + W' j) ∧ (pos = false → Z' j + W' j < Z' i + W' i)) := by
    intro i j
    constructor
    · rw [← hXY_eq i j, ← hZW_eq i j]; exact (htwinXYZW i j).1
    · intro hlt
      have hlt0 := (hXY_lt i j).mpr hlt
      exact ⟨fun hp => (hZW_lt i j).mp (((htwinXYZW i j).2 hlt0).1 hp),
             fun hf => (hZW_lt j i).mp (((htwinXYZW i j).2 hlt0).2 hf)⟩
  have hcard6' : 6 ≤ (Finset.univ.image (fun i : Fin 7 => X' i + Y' i)).card := by
    have hbij : (Finset.univ.image (fun i : Fin 7 => X i + Y i)).card =
        (Finset.univ.image (fun i : Fin 7 => X' i + Y' i)).card := by
      refine Finset.card_bij (fun x hx => let i := Classical.choose (Finset.mem_image.mp hx); X' i + Y' i) ?_ ?_ ?_
      · intro x hx
        exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
      · intro x₁ hx₁ x₂ hx₂ heq
        let i₁ := Classical.choose (Finset.mem_image.mp hx₁)
        let i₂ := Classical.choose (Finset.mem_image.mp hx₂)
        have hi₁ : X i₁ + Y i₁ = x₁ := (Classical.choose_spec (Finset.mem_image.mp hx₁)).2
        have hi₂ : X i₂ + Y i₂ = x₂ := (Classical.choose_spec (Finset.mem_image.mp hx₂)).2
        rw [← hi₁, ← hi₂]
        exact (hXY_eq i₁ i₂).mpr heq
      · intro y hy
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
        refine ⟨X i + Y i, Finset.mem_image_of_mem _ (Finset.mem_univ i), ?_⟩
        let i₁ := Classical.choose (Finset.mem_image.mp (Finset.mem_image_of_mem (fun k : Fin 7 => X k + Y k) (Finset.mem_univ i)))
        have hi₁ : X i₁ + Y i₁ = X i + Y i :=
          (Classical.choose_spec (Finset.mem_image.mp (Finset.mem_image_of_mem (fun k : Fin 7 => X k + Y k) (Finset.mem_univ i)))).2
        exact (hXY_eq i₁ i).mp hi₁
    omega
  have hS_XY' (h : Fin 6) (i : Fin 7) : X' i + Y' (P h i) = X' (S h i) + Y' (S h i) := by
    have h0 := (h2_pres (by decide : (0 : Fin 4) ≠ 1) i (S h i) (P h i) (S h i)).1.mp
      (by change (X i - X (S h i)) + (Y (P h i) - Y (S h i)) = 0; linarith [hS_XY h i])
    change (X' i - X' (S h i)) + (Y' (P h i) - Y' (S h i)) = 0 at h0
    linarith
  have hS_ZW' (h : Fin 6) (i : Fin 7) : Z' i + W' (P h i) = Z' (S h i) + W' (S h i) := by
    have h0 := (h2_pres (by decide : (2 : Fin 4) ≠ 3) i (S h i) (P h i) (S h i)).1.mp
      (by change (Z i - Z (S h i)) + (W (P h i) - W (S h i)) = 0; linarith [hS_ZW h i])
    change (Z' i - Z' (S h i)) + (W' (P h i) - W' (S h i)) = 0 at h0
    linarith
  have hu_c_eq (h : Fin 6) (i : Fin 7) (j : Fin 6) :
      Z i + Y (P h i) = c j ↔ u' h i = c' j := by
    have h0 := (h2_pres (by decide : (2 : Fin 4) ≠ 1) i (pc j).1 (P h i) (pc j).2).1
    change (Z i - Z (pc j).1) + (Y (P h i) - Y (pc j).2) = 0 ↔
      (Z' i - Z' (pc j).1) + (Y' (P h i) - Y' (pc j).2) = 0 at h0
    rw [← hpc_eq j]
    dsimp only [u', c']
    constructor <;> intro heq <;> [have := h0.mp (by linarith); have := h0.mpr (by linarith)] <;> linarith
  have hu_u_eq (h₁ h₂ : Fin 6) (i₁ i₂ : Fin 7) :
      Z i₁ + Y (P h₁ i₁) = Z i₂ + Y (P h₂ i₂) ↔ u' h₁ i₁ = u' h₂ i₂ := by
    have h0 := (h2_pres (by decide : (2 : Fin 4) ≠ 1) i₁ i₂ (P h₁ i₁) (P h₂ i₂)).1
    change (Z i₁ - Z i₂) + (Y (P h₁ i₁) - Y (P h₂ i₂)) = 0 ↔
      (Z' i₁ - Z' i₂) + (Y' (P h₁ i₁) - Y' (P h₂ i₂)) = 0 at h0
    dsimp only [u']
    constructor <;> intro heq <;> [have := h0.mp (by linarith); have := h0.mpr (by linarith)] <;> linarith
  have hmiss' (h j : Fin 6) : (∃ i : Fin 7, u' h i = c' j) ↔ j ≠ h := by
    rw [← hmiss h j]
    exact exists_congr (fun i => (hu_c_eq h i j).symm)
  have hextra' : ∀ h k : Fin 6, h ≠ k → ∀ i : Fin 7,
      ((∃ i', u' h i' = u' h i) ∧
        ((∀ j, c' j ≠ u' h i) ∨ ∃ i₁ i₂, i₁ ≠ i₂ ∧ u' h i₁ = u' h i ∧ u' h i₂ = u' h i)) →
      ((∃ i', u' k i' = u' h i) ∧
        ((∀ j, c' j ≠ u' h i) ∨ ∃ i₁ i₂, i₁ ≠ i₂ ∧ u' k i₁ = u' h i ∧ u' k i₂ = u' h i)) → False := by
    intro h k hhk i heh hek
    have hback (m : Fin 6)
        (hm : (∃ i', u' m i' = u' h i) ∧
          ((∀ j, c' j ≠ u' h i) ∨ ∃ i₁ i₂, i₁ ≠ i₂ ∧ u' m i₁ = u' h i ∧ u' m i₂ = u' h i)) :
        (∃ i', Z i' + Y (P m i') = Z i + Y (P h i)) ∧
          ((∀ j, c j ≠ Z i + Y (P h i)) ∨
            ∃ i₁ i₂, i₁ ≠ i₂ ∧ Z i₁ + Y (P m i₁) = Z i + Y (P h i) ∧
              Z i₂ + Y (P m i₂) = Z i + Y (P h i)) := by
      rcases hm with ⟨⟨i', hi'⟩, hnc | ⟨i₁, i₂, hne, h1, h2⟩⟩
      · refine ⟨⟨i', (hu_u_eq m h i' i).mpr hi'⟩, Or.inl fun j hj => ?_⟩
        exact hnc j ((hu_c_eq h i j).mp hj.symm).symm
      · exact ⟨⟨i', (hu_u_eq m h i' i).mpr hi'⟩,
          Or.inr ⟨i₁, i₂, hne, (hu_u_eq m h i₁ i).mpr h1, (hu_u_eq m h i₂ i).mpr h2⟩⟩
    exact hextra h k hhk i (hback h heh) (hback k hek)
  exact ⟨hX'_inj, hY'_inj, hc'_inj, hXZ'_inj, htwinXZ', htwinYW', htwinXYZW',
    hP0, hS0, hcard6', hS_XY', hS_ZW', hmiss', hnofix, hextra'⟩

end GascaMaeztuH3Bound

theorem OMA.solution : OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1.H3 :=
  GascaMaeztuH3Bound.main_impl
