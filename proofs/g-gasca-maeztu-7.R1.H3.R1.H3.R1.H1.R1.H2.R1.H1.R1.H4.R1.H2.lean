import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1
import Mathlib

/-!
# A common scale from bounded rigidity

The tight-subsystem and determinant argument below is adapted from the upstream proof
proofs/g-gasca-maeztu-7.R1.H3.R1.H3.R1.H1.R1.H2.R1.H1.R1.H3.lean.
Two coordinate lists suffice. We allow coinciding values by placing zero coordinates
in the equality system. This lets us compress a difference of two solutions after
fixing a pair, so bounded rigidity implies rational rigidity.
-/

namespace GascaFixedPair
open Finset
open scoped Classical RealInnerProductSpace Matrix

private abbrev toIdx (b : Fin 2) (m : Fin 6) : Fin 12 := finProdFinEquiv (b, m)

private abbrev fromIdx (k : Fin 12) : Fin 2 × Fin 6 :=
  (finProdFinEquiv : Fin 2 × Fin 6 ≃ Fin 12).symm k

private abbrev intToRat (r : Fin 12 → ℤ) : Fin 12 → ℚ := fun k => (r k : ℚ)

private def dotQ (r : Fin 12 → ℤ) (v : Fin 12 → ℚ) : ℚ := dotProduct (intToRat r) v

private lemma dotQ_add_right (r : Fin 12 → ℤ) (v w : Fin 12 → ℚ) :
    dotQ r (v + w) = dotQ r v + dotQ r w :=
  dotProduct_add (intToRat r) v w

private lemma dotQ_smul_right (r : Fin 12 → ℤ) (c : ℚ) (v : Fin 12 → ℚ) :
    dotQ r (c • v) = c * dotQ r v :=
  dotProduct_smul c (intToRat r) v

private lemma dotQ_neg_right (r : Fin 12 → ℤ) (v : Fin 12 → ℚ) :
    dotQ r (-v) = -dotQ r v :=
  dotProduct_neg (intToRat r) v

private lemma dotQ_single (k : Fin 12) (c : ℤ) (v : Fin 12 → ℚ) :
    dotQ (Pi.single k c) v = (c : ℚ) * v k := by
  unfold dotQ intToRat dotProduct
  have hterm : ∀ j : Fin 12, (((Pi.single k c : Fin 12 → ℤ) j : ℤ) : ℚ) * v j =
      if j = k then (c : ℚ) * v k else 0 := by
    intro j
    by_cases h : j = k
    · subst h; simp
    · simp [h]
  simp_rw [hterm]
  simp

private def unitVec (b : Fin 2) (i : Fin 7) : Fin 12 → ℤ :=
  if h : 0 < i.val then Pi.single (toIdx b ⟨i.val - 1, by have := i.isLt; omega⟩) 1 else 0

private def diffVec (b : Fin 2) (i j : Fin 7) : Fin 12 → ℤ := unitVec b i - unitVec b j

private def coord (v : Fin 12 → ℚ) (b : Fin 2) (i : Fin 7) : ℚ :=
  if h : 0 < i.val then v (toIdx b ⟨i.val - 1, by have := i.isLt; omega⟩) else 0

private lemma dotQ_unitVec (b : Fin 2) (i : Fin 7) (v : Fin 12 → ℚ) :
    dotQ (unitVec b i) v = coord v b i := by
  unfold unitVec coord
  split_ifs with h
  · rw [dotQ_single, Int.cast_one, one_mul]
  · simp [dotQ, intToRat, dotProduct]

private lemma dotQ_diffVec (b : Fin 2) (i j : Fin 7) (v : Fin 12 → ℚ) :
    dotQ (diffVec b i j) v = coord v b i - coord v b j := by
  have h : intToRat (diffVec b i j) = intToRat (unitVec b i) - intToRat (unitVec b j) := by
    funext k; simp [intToRat, diffVec]
  unfold dotQ
  rw [h, sub_dotProduct]
  exact congrArg₂ (· - ·) (dotQ_unitVec b i v) (dotQ_unitVec b j v)

private lemma dotQ_add_left (r₁ r₂ : Fin 12 → ℤ) (v : Fin 12 → ℚ) :
    dotQ (r₁ + r₂) v = dotQ r₁ v + dotQ r₂ v := by
  have h : intToRat (r₁ + r₂) = intToRat r₁ + intToRat r₂ := by
    funext k; simp [intToRat]
  unfold dotQ
  rw [h, add_dotProduct]

private lemma unitVec_support_block (b : Fin 2) (i : Fin 7) (k : Fin 12)
    (hk : (fromIdx k).1 ≠ b) : unitVec b i k = 0 := by
  unfold unitVec
  split_ifs with h
  · apply Pi.single_eq_of_ne
    intro heq
    apply hk
    have hs : fromIdx k = (b, ⟨i.val - 1, by have := i.isLt; omega⟩) := by
      rw [heq]; exact Equiv.symm_apply_apply (finProdFinEquiv : Fin 2 × Fin 6 ≃ Fin 12) _
    rw [hs]
  · rfl

private lemma diffVec_support_block (b : Fin 2) (i j : Fin 7) (k : Fin 12)
    (hk : (fromIdx k).1 ≠ b) : diffVec b i j k = 0 := by
  simp [diffVec, unitVec_support_block b i k hk, unitVec_support_block b j k hk]

private lemma unitVec_normSq_le_one (b : Fin 2) (i : Fin 7) :
    ∑ k : Fin 12, (unitVec b i k) ^ 2 ≤ 1 := by
  unfold unitVec
  split_ifs with h
  · let k₀ := toIdx b ⟨i.val - 1, by have := i.isLt; omega⟩
    have hterm : ∀ k : Fin 12, ((Pi.single k₀ (1 : ℤ) : Fin 12 → ℤ) k) ^ 2 =
        if k = k₀ then 1 else 0 := by
      intro k
      by_cases hk : k = k₀
      · subst hk; simp
      · simp [hk]
    change ∑ k : Fin 12, ((Pi.single k₀ (1 : ℤ) : Fin 12 → ℤ) k) ^ 2 ≤ 1
    simp_rw [hterm]
    simp
  · simp

private lemma diffVec_normSq_le_two (b : Fin 2) (i j : Fin 7) :
    ∑ k : Fin 12, (diffVec b i j k) ^ 2 ≤ 2 := by
  by_cases hij : i = j
  · subst hij
    have : diffVec b i i = 0 := sub_self _
    simp [this]
  · have hdisj : ∀ k : Fin 12, unitVec b i k * unitVec b j k = 0 := by
      intro k
      unfold unitVec
      split_ifs with hi hj
      · let ki := toIdx b ⟨i.val - 1, by have := i.isLt; omega⟩
        let kj := toIdx b ⟨j.val - 1, by have := j.isLt; omega⟩
        by_cases hk : k = ki
        · subst hk
          have hne : ki ≠ kj := by
            intro heq
            have hp := (finProdFinEquiv : Fin 2 × Fin 6 ≃ Fin 12).injective heq
            have hval : i.val - 1 = j.val - 1 := congrArg (fun x => x.2.val) hp
            exact hij (Fin.ext (by omega))
          rw [Pi.single_eq_of_ne hne, mul_zero]
        · rw [Pi.single_eq_of_ne hk, zero_mul]
      · simp
      · simp
      · simp
    have hpt : ∀ k : Fin 12, (diffVec b i j k) ^ 2 =
        (unitVec b i k) ^ 2 + (unitVec b j k) ^ 2 := by
      intro k
      dsimp only [diffVec, Pi.sub_apply]
      have hz := hdisj k
      nlinarith
    simp_rw [hpt, Finset.sum_add_distrib]
    linarith [unitVec_normSq_le_one b i, unitVec_normSq_le_one b j]

private lemma add_diffVec_normSq_le_four {b₁ b₂ : Fin 2} (hb : b₁ ≠ b₂) (i₁ j₁ i₂ j₂ : Fin 7) :
    ∑ k : Fin 12, ((diffVec b₁ i₁ j₁ + diffVec b₂ i₂ j₂) k) ^ 2 ≤ 4 := by
  have hpt : ∀ k : Fin 12, ((diffVec b₁ i₁ j₁ + diffVec b₂ i₂ j₂) k) ^ 2 =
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

private lemma exists_tight_full_rank (E I : Finset (Fin 12 → ℤ))
    (hunit : ∀ k : Fin 12, Pi.single k (1 : ℤ) ∈ I ∨ Pi.single k (-1 : ℤ) ∈ I ∨ Pi.single k (1 : ℤ) ∈ E)
    (v₀ : Fin 12 → ℚ) (hv₀E : ∀ r ∈ E, dotQ r v₀ = 0) (hv₀I : ∀ r ∈ I, 1 ≤ dotQ r v₀) :
    ∃ (v : Fin 12 → ℚ) (rows : Fin 12 → (Fin 12 → ℤ)) (b : Fin 12 → ℤ),
      (∀ r ∈ E, dotQ r v = 0) ∧
      (∀ r ∈ I, 1 ≤ dotQ r v) ∧
      (∀ j : Fin 12, (rows j ∈ E ∧ b j = 0) ∨ (rows j ∈ I ∧ b j = 1)) ∧
      (Matrix.of rows).det ≠ 0 ∧
      (∀ j : Fin 12, dotQ (rows j) v = (b j : ℚ)) := by
  let tight : (Fin 12 → ℚ) → Finset (Fin 12 → ℤ) :=
    fun v => E ∪ I.filter (fun r => dotQ r v = 1)
  let W : (Fin 12 → ℚ) → Submodule ℚ (Fin 12 → ℚ) :=
    fun v => Submodule.span ℚ ((tight v).image intToRat : Set (Fin 12 → ℚ))
  have hfin_top : Module.finrank ℚ (Fin 12 → ℚ) = 12 := by simp
  have hstep : ∀ d : ℕ, ∀ v : Fin 12 → ℚ,
      (∀ r ∈ E, dotQ r v = 0) → (∀ r ∈ I, 1 ≤ dotQ r v) →
      12 - Module.finrank ℚ (W v) ≤ d →
      ∃ v' : Fin 12 → ℚ, (∀ r ∈ E, dotQ r v' = 0) ∧ (∀ r ∈ I, 1 ≤ dotQ r v') ∧ W v' = ⊤ := by
    intro d
    induction d with
    | zero =>
      intro v hvE hvI hd
      have hle : Module.finrank ℚ (W v) ≤ 12 := by
        simpa [hfin_top] using Submodule.finrank_le (W v)
      have heq : Module.finrank ℚ (W v) = 12 := by omega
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
        let proj : (Fin 12 → ℚ) →ₗ[ℚ] W' := W'.projectionOnto (W v) hcompl.symm
        let ψ : (Fin 12 → ℚ) →ₗ[ℚ] ℚ := (b'.coord i₀).comp proj
        have hψ_W : ∀ w ∈ W v, ψ w = 0 := by
          intro w hw
          change b'.repr (proj w) i₀ = 0
          have hp : proj w = 0 := Submodule.projectionOnto_apply_right hcompl.symm ⟨w, hw⟩
          rw [hp, map_zero, Finsupp.zero_apply]
        have hψ_u : ψ u ≠ 0 := by
          change b'.repr (proj u) i₀ ≠ 0
          have hp : proj u = ⟨u, huW'⟩ := Submodule.projectionOnto_apply_left hcompl.symm ⟨u, huW'⟩
          rw [hp]; exact hi₀
        let dir : Fin 12 → ℚ := fun k => ψ (Pi.single k 1)
        have hdot_ψ : ∀ x : Fin 12 → ℚ, dotProduct x dir = ψ x := by
          intro x
          have hx : ∑ k : Fin 12, x k • Pi.single k (1 : ℚ) = x := by
            funext j
            rw [Finset.sum_apply]
            have hpt : ∀ k : Fin 12, (x k • Pi.single k (1 : ℚ)) j = if j = k then x j else 0 := by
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
        have hex_k : ∃ k : Fin 12, dir k ≠ 0 := by
          by_contra hall
          push Not at hall
          exact hdir_ne (funext hall)
        obtain ⟨k₀, hk₀⟩ := hex_k
        have hex_r0 : ∃ r₀ ∈ I, dotQ r₀ dir ≠ 0 := by
          rcases hunit k₀ with h1 | hm1 | he
          · refine ⟨Pi.single k₀ 1, h1, ?_⟩
            rw [dotQ_single, Int.cast_one, one_mul]; exact hk₀
          · refine ⟨Pi.single k₀ (-1), hm1, ?_⟩
            rw [dotQ_single, Int.cast_neg, Int.cast_one, neg_one_mul]
            exact neg_ne_zero.mpr hk₀
          · have ht : Pi.single k₀ (1 : ℤ) ∈ tight v := Finset.mem_union_left _ he
            have hz : dotQ (Pi.single k₀ 1) dir = 0 :=
              (hdot_ψ _).trans (hψ_W _ (Submodule.subset_span (Finset.mem_image_of_mem intToRat ht)))
            rw [dotQ_single, Int.cast_one, one_mul] at hz
            exact (hk₀ hz).elim
        obtain ⟨r₀, hr₀I, hr₀_ne⟩ := hex_r0
        let dir' : Fin 12 → ℚ := if dotQ r₀ dir < 0 then dir else -dir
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
        let S : Finset (Fin 12 → ℤ) := I.filter (fun r => dotQ r dir' < 0)
        have hS_ne : S.Nonempty := ⟨r₀, Finset.mem_filter.mpr ⟨hr₀I, hr₀_neg⟩⟩
        let stepFn : (Fin 12 → ℤ) → ℚ := fun r => (dotQ r v - 1) / (-dotQ r dir')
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
        let v' : Fin 12 → ℚ := v + lam • dir'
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
        have hrank_le : Module.finrank ℚ (W v') ≤ 12 := by
          simpa [hfin_top] using Submodule.finrank_le (W v')
        exact ih v' hv'E hv'I (by omega)
  obtain ⟨v, hvE, hvI, hWtop⟩ := hstep 12 v₀ hv₀E hv₀I (by omega)
  let s : Finset (Fin 12 → ℚ) := (tight v).image intToRat
  have hspan_s : Submodule.span ℚ (s : Set (Fin 12 → ℚ)) = ⊤ := hWtop
  obtain ⟨B, hBs, hBspan, hBli⟩ := exists_linearIndependent ℚ (s : Set (Fin 12 → ℚ))
  have hBspan_top : Submodule.span ℚ B = ⊤ := hBspan.trans hspan_s
  have hBfin : B.Finite := s.finite_toSet.subset hBs
  let _ : Fintype B := hBfin.fintype
  let basisB : Module.Basis B ℚ (Fin 12 → ℚ) :=
    Module.Basis.mk hBli (by rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, hBspan_top])
  have hBcard : Fintype.card B = 12 := by
    have h := Module.finrank_eq_card_basis basisB
    rw [hfin_top] at h
    exact h.symm
  let eB : Fin 12 ≃ B := (Fintype.equivFinOfCardEq hBcard).symm
  have hrow_ex : ∀ j : Fin 12, ∃ r ∈ tight v, intToRat r = (eB j : Fin 12 → ℚ) := by
    intro j
    have hmem : (eB j : Fin 12 → ℚ) ∈ s := hBs (eB j).2
    exact Finset.mem_image.mp hmem
  let rows : Fin 12 → (Fin 12 → ℤ) := fun j => Classical.choose (hrow_ex j)
  have hrows_tight (j : Fin 12) : rows j ∈ tight v := (Classical.choose_spec (hrow_ex j)).1
  have hrows_eq (j : Fin 12) : intToRat (rows j) = (eB j : Fin 12 → ℚ) :=
    (Classical.choose_spec (hrow_ex j)).2
  let b : Fin 12 → ℤ := fun j => if rows j ∈ E then 0 else 1
  have hrows_b (j : Fin 12) : (rows j ∈ E ∧ b j = 0) ∨ (rows j ∈ I ∧ b j = 1) := by
    by_cases hE : rows j ∈ E
    · exact Or.inl ⟨hE, if_pos hE⟩
    · rcases Finset.mem_union.mp (hrows_tight j) with hE' | hIf
      · exact absurd hE' hE
      · exact Or.inr ⟨(Finset.mem_filter.mp hIf).1, if_neg hE⟩
  have hrows_dot (j : Fin 12) : dotQ (rows j) v = (b j : ℚ) := by
    by_cases hE : rows j ∈ E
    · simp only [b, if_pos hE, Int.cast_zero]
      exact hvE (rows j) hE
    · simp only [b, if_neg hE, Int.cast_one]
      rcases Finset.mem_union.mp (hrows_tight j) with hE' | hIf
      · exact absurd hE' hE
      · exact (Finset.mem_filter.mp hIf).2
  have hli_rows : LinearIndependent ℚ (fun j : Fin 12 => intToRat (rows j)) := by
    have h1 : (fun j : Fin 12 => intToRat (rows j)) = (fun x : B => (x : Fin 12 → ℚ)) ∘ eB := by
      funext j; exact hrows_eq j
    rw [h1]
    exact hBli.comp eB eB.injective
  have hdetQ : (Matrix.of (fun j : Fin 12 => intToRat (rows j))).det ≠ 0 := by
    let Mq : Matrix (Fin 12) (Fin 12) ℚ := Matrix.of (fun j => intToRat (rows j))
    intro h0
    have h0T : Mqᵀ.det = 0 := by rw [Matrix.det_transpose]; exact h0
    obtain ⟨c, hc_ne, hc_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0T
    have hsum0 : ∑ j : Fin 12, c j • intToRat (rows j) = 0 := by
      funext k
      have hk := congrFun hc_mul k
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hk ⊢
      rw [← hk]
      exact Finset.sum_congr rfl (fun j _ => mul_comm _ _)
    have hc0 : ∀ j : Fin 12, c j = 0 := fun j =>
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

private lemma exists_bounded_int_solution (E I : Finset (Fin 12 → ℤ))
    (hnormE : ∀ r ∈ E, ∑ k : Fin 12, (r k) ^ 2 ≤ 4)
    (hnormI : ∀ r ∈ I, ∑ k : Fin 12, (r k) ^ 2 ≤ 4)
    (hunit : ∀ k : Fin 12, Pi.single k (1 : ℤ) ∈ I ∨ Pi.single k (-1 : ℤ) ∈ I ∨ Pi.single k (1 : ℤ) ∈ E)
    (hI_ne : I.Nonempty)
    (v_raw : Fin 12 → ℚ) (hE0 : ∀ r ∈ E, dotQ r v_raw = 0) (hI0 : ∀ r ∈ I, 0 < dotQ r v_raw) :
    ∃ v_int : Fin 12 → ℤ,
      (∀ r ∈ E, dotQ r (intToRat v_int) = 0) ∧
      (∀ r ∈ I, 0 < dotQ r (intToRat v_int)) ∧
      (∀ k : Fin 12, -(5 ^ 6 : ℤ) ≤ v_int k ∧ v_int k ≤ (5 ^ 6 : ℤ)) := by
  obtain ⟨r_min, hr_minI, hr_min_le⟩ := Finset.exists_min_image I (fun r => dotQ r v_raw) hI_ne
  let m : ℚ := dotQ r_min v_raw
  have hm_pos : 0 < m := hI0 r_min hr_minI
  let v₀ : Fin 12 → ℚ := m⁻¹ • v_raw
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
  let M : Matrix (Fin 12) (Fin 12) ℤ := Matrix.of rows
  let Mq : Matrix (Fin 12) (Fin 12) ℚ := M.map (Int.castRingHom ℚ)
  have hMq_mul : Mq *ᵥ v = intToRat b := by
    funext j
    exact hrows_dot j
  have hMq_det : Mq.det = (M.det : ℚ) := (RingHom.map_det (Int.castRingHom ℚ) M).symm
  have hcramer_eq : ∀ k : Fin 12, (M.det : ℚ) * v k = (M.cramer b k : ℚ) := by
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
  let v_int : Fin 12 → ℤ := fun k => if 0 < D then M.cramer b k else -M.cramer b k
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
    let A : Matrix (Fin 12) (Fin 12) ℝ := (M.updateCol k b).map (Int.castRingHom ℝ)
    have hAdet : A.det = ((M.updateCol k b).det : ℝ) :=
      (RingHom.map_det (Int.castRingHom ℝ) (M.updateCol k b)).symm
    have hrow_sq : ∀ j : Fin 12, ∑ l : Fin 12, (A j l) ^ 2 ≤ 5 := by
      intro j
      have hnorm_row : ∑ l : Fin 12, (rows j l) ^ 2 ≤ 4 := by
        rcases hrows_b j with ⟨hE, _⟩ | ⟨hI, _⟩
        · exact hnormE (rows j) hE
        · exact hnormI (rows j) hI
      have hb_sq : (b j) ^ 2 ≤ 1 := by
        rcases hrows_b j with ⟨_, hb0⟩ | ⟨_, hb1⟩
        · rw [hb0]; norm_num
        · rw [hb1]; norm_num
      have hsum_int : ∑ l : Fin 12, ((M.updateCol k b) j l) ^ 2 ≤ 5 := by
        have h1 := (Finset.add_sum_erase Finset.univ (fun l : Fin 12 => ((M.updateCol k b) j l) ^ 2)
          (Finset.mem_univ k)).symm
        have h2 := (Finset.add_sum_erase Finset.univ (fun l : Fin 12 => (rows j l) ^ 2)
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
      have hcast : ∑ l : Fin 12, (A j l) ^ 2 =
          ((∑ l : Fin 12, ((M.updateCol k b) j l) ^ 2 : ℤ) : ℝ) := by
        push_cast
        rfl
      rw [hcast]
      exact_mod_cast hsum_int
    have hhad := hadamard_det_sq_le A
    have hprod_le : ∏ j : Fin 12, ∑ l : Fin 12, (A j l) ^ 2 ≤ ∏ _j : Fin 12, (5 : ℝ) := by
      apply Finset.prod_le_prod
      · intro j _; exact Finset.sum_nonneg (fun l _ => sq_nonneg _)
      · intro j _; exact hrow_sq j
    have hsq_R : (|(M.updateCol k b).det| : ℝ) ^ 2 ≤ ((5 ^ 6 : ℤ) : ℝ) ^ 2 := by
      have h5 : ∏ _j : Fin 12, (5 : ℝ) = ((5 ^ 6 : ℤ) : ℝ) ^ 2 := by norm_num
      have hsq' : (|(M.updateCol k b).det| : ℝ) ^ 2 = A.det ^ 2 := by
        rw [hAdet]; simp [sq_abs]
      linarith
    have hle_R : (|(M.updateCol k b).det| : ℝ) ≤ ((5 ^ 6 : ℤ) : ℝ) :=
      le_of_sq_le_sq hsq_R (by positivity)
    have hle_Z : |v_int k| ≤ (5 ^ 6 : ℤ) := by
      rw [habs_eq]
      exact_mod_cast hle_R
    exact abs_le.mp hle_Z


private lemma compress (X Y : Fin 7 → ℚ)
    (nc : ¬∀ i, X i = X 0 ∧ Y i = Y 0) :
    ∃ a b : Fin 7 → Fin (2 * 5^6 + 1),
      let A := fun i => ((a i).val : ℚ)
      let B := fun i => ((b i).val : ℚ)
      (∀ i j, (X i = X j ↔ A i = A j) ∧ (Y i = Y j ↔ B i = B j)) ∧
      (∀ i j k l, X i + Y j = X k + Y l ↔ A i + B j = A k + B l) := by
  let origF : Fin 2 → Fin 7 → ℚ := ![X, Y]
  let v_raw : Fin 12 → ℚ := fun k =>
    let p : Fin 2 × Fin 6 := fromIdx k
    origF p.1 ⟨p.2.val + 1, by have := p.2.isLt; omega⟩ - origF p.1 0
  have hcoord_raw (b : Fin 2) (i : Fin 7) : coord v_raw b i = origF b i - origF b 0 := by
    unfold coord
    split_ifs with hi
    · have hp : fromIdx (toIdx b ⟨i.val - 1, by have := i.isLt; omega⟩) =
          (b, ⟨i.val - 1, by have := i.isLt; omega⟩) :=
        Equiv.symm_apply_apply (finProdFinEquiv : Fin 2 × Fin 6 ≃ Fin 12) _
      dsimp only [v_raw]
      simp only [hp]
      have hidx : (⟨i.val - 1 + 1, by have := i.isLt; omega⟩ : Fin 7) = i :=
        Fin.ext (by dsimp; omega)
      rw [hidx]
    · have hi0 : i = 0 := Fin.ext (by omega)
      subst hi0; simp
  let AllRows : Finset (Fin 12 → ℤ) :=
    ((Finset.univ : Finset (Fin 2 × Fin 7 × Fin 7)).image
      fun p => diffVec p.1 p.2.1 p.2.2) ∪
    (((Finset.univ : Finset (Fin 2 × Fin 2)).filter fun p => p.1 ≠ p.2) ×ˢ
      (Finset.univ : Finset (Fin 7 × Fin 7 × Fin 7 × Fin 7))).image
      fun q => diffVec q.1.1 q.2.1 q.2.2.1 + diffVec q.1.2 q.2.2.2.1 q.2.2.2.2
  have hmem_diff (b : Fin 2) (i j : Fin 7) : diffVec b i j ∈ AllRows :=
    Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(b, i, j), Finset.mem_univ _, rfl⟩)
  have hmem_add {b₁ b₂ : Fin 2} (hb : b₁ ≠ b₂) (i₁ j₁ i₂ j₂ : Fin 7) :
      diffVec b₁ i₁ j₁ + diffVec b₂ i₂ j₂ ∈ AllRows :=
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨((b₁, b₂), (i₁, j₁, i₂, j₂)),
      Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩, Finset.mem_univ _⟩, rfl⟩)
  have hnorm_all : ∀ r ∈ AllRows, ∑ k : Fin 12, (r k) ^ 2 ≤ 4 := by
    intro r hr
    rcases Finset.mem_union.mp hr with h1 | h2
    · obtain ⟨⟨b, i, j⟩, _, rfl⟩ := Finset.mem_image.mp h1
      linarith [diffVec_normSq_le_two b i j]
    · obtain ⟨⟨⟨b₁, b₂⟩, ⟨i₁, j₁, i₂, j₂⟩⟩, hmem, rfl⟩ := Finset.mem_image.mp h2
      have hb : b₁ ≠ b₂ := (Finset.mem_filter.mp (Finset.mem_product.mp hmem).1).2
      exact add_diffVec_normSq_le_four hb i₁ j₁ i₂ j₂
  let E : Finset (Fin 12 → ℤ) := AllRows.filter (fun r => dotQ r v_raw = 0)
  let I : Finset (Fin 12 → ℤ) := AllRows.filter (fun r => 0 < dotQ r v_raw)
  have hunit : ∀ k : Fin 12, Pi.single k (1 : ℤ) ∈ I ∨ Pi.single k (-1 : ℤ) ∈ I ∨ Pi.single k (1 : ℤ) ∈ E := by
    intro k
    let p : Fin 2 × Fin 6 := fromIdx k
    let b : Fin 2 := p.1
    let i : Fin 7 := ⟨p.2.val + 1, by have := p.2.isLt; omega⟩
    have heq_pos : diffVec b i 0 = Pi.single k (1 : ℤ) := by
      unfold diffVec unitVec
      have hi_pos : 0 < i.val := by dsimp [i]; omega
      have h0_not : ¬ (0 < (0 : Fin 7).val) := by decide
      simp only [dif_pos hi_pos, dif_neg h0_not, sub_zero]
      have hp_eq : toIdx b ⟨i.val - 1, by have := i.isLt; omega⟩ = k := by
        have h2 : (⟨i.val - 1, by have := i.isLt; omega⟩ : Fin 6) = p.2 := Fin.ext (by simp [i])
        rw [h2]; exact (finProdFinEquiv : Fin 2 × Fin 6 ≃ Fin 12).apply_symm_apply k
      rw [hp_eq]
    have heq_neg : diffVec b 0 i = Pi.single k (-1 : ℤ) := by
      have hsub : diffVec b 0 i = -diffVec b i 0 := by
        unfold diffVec; abel
      rw [hsub, heq_pos]
      funext j
      by_cases hjk : j = k
      · subst hjk; simp
      · simp [Pi.single_eq_of_ne hjk]
    rcases lt_trichotomy (v_raw k) 0 with hlt | hz | hgt
    · right
      left
      refine Finset.mem_filter.mpr ⟨heq_neg ▸ hmem_diff b 0 i, ?_⟩
      rw [dotQ_single, Int.cast_neg, Int.cast_one, neg_one_mul]; linarith
    · right
      right
      refine Finset.mem_filter.mpr ⟨heq_pos ▸ hmem_diff b i 0, ?_⟩
      rw [dotQ_single, Int.cast_one, one_mul, hz]
    · refine Or.inl (Finset.mem_filter.mpr ⟨heq_pos ▸ hmem_diff b i 0, ?_⟩)
      rw [dotQ_single, Int.cast_one, one_mul]; exact hgt
  have hne : I.Nonempty := by
    by_contra h
    apply nc
    intro i
    have hc : ∀ b, origF b i = origF b 0 := by
      intro b
      apply le_antisymm
      · by_contra! hlt
        apply h
        exact ⟨_, Finset.mem_filter.mpr ⟨hmem_diff b i 0, by
          rw [dotQ_diffVec, hcoord_raw, hcoord_raw]; linarith⟩⟩
      · by_contra! hlt
        apply h
        exact ⟨_, Finset.mem_filter.mpr ⟨hmem_diff b 0 i, by
          rw [dotQ_diffVec, hcoord_raw, hcoord_raw]; linarith⟩⟩
    exact ⟨hc 0, hc 1⟩
  obtain ⟨v_int, hvE, hvI, hvB⟩ := exists_bounded_int_solution E I
    (fun r hr => hnorm_all r (Finset.mem_filter.mp hr).1)
    (fun r hr => hnorm_all r (Finset.mem_filter.mp hr).1)
    hunit hne v_raw
    (fun r hr => (Finset.mem_filter.mp hr).2)
    (fun r hr => (Finset.mem_filter.mp hr).2)
  let rawInt : Fin 2 → Fin 7 → ℤ := fun b i =>
    if h : 0 < i.val then v_int (toIdx b ⟨i.val - 1, by have := i.isLt; omega⟩) else 0
  have hraw_bound (b : Fin 2) (i : Fin 7) : -(5 ^ 6 : ℤ) ≤ rawInt b i ∧ rawInt b i ≤ (5 ^ 6 : ℤ) := by
    dsimp only [rawInt]
    split_ifs with hi
    · exact hvB _
    · constructor <;> norm_num
  let a : Fin 2 → Fin 7 → Fin (2 * 5 ^ 6 + 1) := fun b i =>
    ⟨(rawInt b i + (5 ^ 6 : ℤ)).toNat, by
      have hb := hraw_bound b i
      omega⟩
  have ha_cast (b : Fin 2) (i : Fin 7) :
      ((a b i).val : ℚ) = coord (intToRat v_int) b i + ((5 ^ 6 : ℤ) : ℚ) := by
    have hb := hraw_bound b i
    have hnat : ((a b i).val : ℤ) = rawInt b i + (5 ^ 6 : ℤ) := by
      change (((rawInt b i + (5 ^ 6 : ℤ)).toNat : ℤ)) = rawInt b i + (5 ^ 6 : ℤ)
      omega
    have hq : ((a b i).val : ℚ) = (rawInt b i : ℚ) + ((5 ^ 6 : ℤ) : ℚ) := by
      exact_mod_cast hnat
    rw [hq]
    congr 1
    dsimp only [rawInt, coord, intToRat]
    split_ifs <;> simp
  have hdiff_pres (b : Fin 2) (i j : Fin 7) :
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
  have h2_pres {b₁ b₂ : Fin 2} (hb : b₁ ≠ b₂) (i₁ j₁ i₂ j₂ : Fin 7) :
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
  refine ⟨a 0, a 1, fun i j => ⟨(hdiff_pres 0 i j).1, (hdiff_pres 1 i j).1⟩, ?_⟩
  intro i j k l
  have h := (h2_pres (show (0 : Fin 2) ≠ 1 by decide) i k j l).1
  change X i - X k + (Y j - Y l) = 0 ↔ _ at h
  constructor
  · intro eq
    have := h.mp (by linarith)
    linarith
  · intro eq
    have := h.mpr (by linarith)
    linarith

end GascaFixedPair

open GascaFixedPair Finset

private lemma image_card_le {F G : Fin 7 → ℚ} (eq : ∀ i j, G i = G j → F i = F j) :
    (univ.image F).card ≤ (univ.image G).card := by
  let L := fun x => F (Function.invFun G x)
  have sub : univ.image F ⊆ (univ.image G).image L := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    exact mem_image.mpr ⟨G i, mem_image_of_mem _ (mem_univ i),
      eq _ _ (Function.invFun_eq ⟨i, rfl⟩)⟩
  exact (card_le_card sub).trans card_image_le

theorem OMA.solution : OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1.H2 := by
  intro X Y Z W c P S xi yi zi shift six add other rep fixed
  obtain ⟨a, b, xy, sums⟩ := compress X Y (fun h =>
    (show (1 : Fin 7) ≠ 0 by decide) (xi (h 1).1))
  let A := fun i => ((a i).val : ℚ)
  let B := fun i => ((b i).val : ℚ)
  have ai : Function.Injective A := fun i j e => xi ((xy i j).1.mpr e)
  have bi : Function.Injective B := fun i j e => yi ((xy i j).2.mpr e)
  have matchA : ∀ h i, A i + B (P h i) = A (S h i) + B (S h i) :=
    fun h i => (sums _ _ _ _).mp (add h i)
  have diagA : ∀ i j, X i + Y i = X j + Y j → A i + B i = A j + B j :=
    fun i j => (sums _ _ _ _).mp
  refine ⟨a, b, ai, bi, six.trans (image_card_le (fun i j => (sums i i j j).mpr)),
    matchA, diagA, ?_⟩
  have rigid (U V : Fin 7 → ℚ)
      (hu : ∀ h i, U i + V (P h i) = U (S h i) + V (S h i))
      (hv : ∀ i j, X i + Y i = X j + Y j → U i + V i = U j + V j) :
      ∃ t : ℚ, ∀ i j, U i - U j = t * (A i - A j) ∧ V i - V j = t * (B i - B j) := by
    have nz : A 1 - A 0 ≠ 0 := sub_ne_zero.mpr (ai.ne (by decide))
    let t := (U 1 - U 0) / (A 1 - A 0)
    let R := fun i => U i - t * A i
    let T := fun i => V i - t * B i
    have tie : R 0 = R 1 := by
      have h : t * (A 1 - A 0) = U 1 - U 0 := div_mul_cancel₀ _ nz
      dsimp only [R]
      linarith
    have allsame : ∀ i, R i = R 0 ∧ T i = T 0 := by
      by_contra nc
      obtain ⟨u, v, uv, pres⟩ := compress R T nc
      have h01 : u 0 = u 1 := by
        apply Fin.ext
        exact Nat.cast_injective (R := ℚ) ((uv 0 1).1.mp tie)
      have collapse := fixed u v ⟨fun h i => (pres _ _ _ _).mp (by
        dsimp only [R, T]
        linear_combination hu h i - t * matchA h i),
        fun i j e => (pres _ _ _ _).mp (by
          dsimp only [R, T]
          linear_combination hv i j e - t * diagA i j e)⟩ h01
      apply nc
      intro i
      exact ⟨(uv i 0).1.mpr (by dsimp only; rw [(collapse i).1]),
        (uv i 0).2.mpr (by dsimp only; rw [(collapse i).2])⟩
    refine ⟨t, fun i j => ?_⟩
    obtain ⟨hi, hi'⟩ := allsame i
    obtain ⟨hj, hj'⟩ := allsame j
    dsimp only [R, T] at hi hj hi' hj'
    constructor <;> linarith
  obtain ⟨y, yscale⟩ := rigid X Y add (fun _ _ e => e)
  obtain ⟨z, zscale⟩ := rigid Z W other.1 other.2
  have ynz : y ≠ 0 := by
    intro e
    have h := (yscale 1 0).1
    rw [e, zero_mul] at h
    exact (show (1 : Fin 7) ≠ 0 by decide) (xi (sub_eq_zero.mp h))
  obtain ⟨j, hj⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 3) rep)
  obtain ⟨b', d, i, k, ik, e, f⟩ := (mem_filter.mp hj).2
  have cell : Z i + Y (P b' i) = Z k + Y (P d k) := e.trans f.symm
  have pd : P b' i ≠ P d k := by
    intro h
    rw [h] at cell
    exact ik (zi (add_right_cancel cell))
  have ne : A i + B (P b' i) ≠ A k + B (P d k) := by
    intro h
    have q := (sums _ _ _ _).mpr h
    apply ik
    apply shift
    dsimp only
    linarith
  refine ⟨b', d, i, k, ik, pd, ne, ?_⟩
  let r := A i - A k
  let s := B (P d k) - B (P b' i)
  have rnz : r ≠ 0 := sub_ne_zero.mpr (ai.ne ik)
  have ratio : z * r = y * s := by
    dsimp only [r, s]
    rw [← (zscale i k).1, ← (yscale (P d k) (P b' i)).2]
    linarith
  intro _ _ _ p q m n
  let w := fun a' b'' => s * A a' + r * B b''
  change Z p + Y q = Z m + Y n ↔ w p q = w m n
  have scaled : r * (Z p + Y q - (Z m + Y n)) = y * (w p q - w m n) := by
    dsimp only [w]
    linear_combination r * (zscale p m).1 + r * (yscale q n).2 + (A p - A m) * ratio
  constructor
  · intro h
    rw [h, sub_self, mul_zero] at scaled
    exact sub_eq_zero.mp ((mul_eq_zero.mp scaled.symm).resolve_left ynz)
  · intro h
    rw [h, sub_self, mul_zero] at scaled
    exact sub_eq_zero.mp ((mul_eq_zero.mp scaled).resolve_left rnz)

