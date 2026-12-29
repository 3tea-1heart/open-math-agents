import OMAStatements.S_mo_200925_c2

open MeasureTheory ProbabilityTheory

namespace OMA.P_mo_200925_c2

lemma scalar_ineq {l d q w T s η θ : ℝ} (hT : 0 ≤ T) (hs : 0 < s) (hη : 0 < η) (hθ : 0 < θ)
    (hq : d ^ 2 ≤ q) (hw : q ^ 2 ≤ w) :
    l * d ≤ T * (s / 2 + q / (2 * s)) + η / 2 * l ^ 2
      + (θ / (4 * η) * w + (if T < |l| then 1 else 0) * (1 / (4 * η * θ))) := by
  have hq0 : 0 ≤ q := le_trans (sq_nonneg d) hq
  have hw0 : 0 ≤ w := le_trans (sq_nonneg q) hw
  have h1 : |d| ≤ s / 2 + q / (2 * s) := by
    have : 2 * s * |d| ≤ s ^ 2 + q := by nlinarith [sq_nonneg (s - |d|), sq_abs d]
    have e : s / 2 + q / (2 * s) = (s ^ 2 + q) / (2 * s) := by field_simp
    rw [e, le_div_iff₀ (by positivity)]; linarith
  have ha : 0 ≤ s / 2 + q / (2 * s) := by positivity
  have hb : 0 ≤ θ / (4 * η) * w := by positivity
  have hc : 0 ≤ η / 2 * l ^ 2 := by positivity
  split_ifs with h
  · have h2 : l * d ≤ η / 2 * l ^ 2 + q / (2 * η) := by
      have e : η / 2 * l ^ 2 + q / (2 * η) - l * d = ((η * l - d) ^ 2 + (q - d ^ 2)) / (2 * η) := by
        field_simp; ring
      have : 0 ≤ ((η * l - d) ^ 2 + (q - d ^ 2)) / (2 * η) := by
        apply div_nonneg _ (by positivity); nlinarith [sq_nonneg (η * l - d)]
      linarith
    have h3 : q / (2 * η) ≤ θ / (4 * η) * w + 1 * (1 / (4 * η * θ)) := by
      have e : θ / (4 * η) * w + 1 * (1 / (4 * η * θ)) - q / (2 * η)
          = ((θ * q - 1) ^ 2 + θ ^ 2 * (w - q ^ 2)) / (4 * η * θ) := by
        field_simp; ring
      have : 0 ≤ ((θ * q - 1) ^ 2 + θ ^ 2 * (w - q ^ 2)) / (4 * η * θ) := by
        apply div_nonneg _ (by positivity)
        have := mul_nonneg (sq_nonneg θ) (sub_nonneg.2 hw)
        nlinarith [sq_nonneg (θ * q - 1)]
      linarith
    have := mul_nonneg hT ha
    linarith
  · have h2 : l * d ≤ T * (s / 2 + q / (2 * s)) := by
      calc l * d ≤ |l * d| := le_abs_self _
        _ = |l| * |d| := abs_mul _ _
        _ ≤ _ := mul_le_mul (not_lt.1 h) h1 (abs_nonneg _) hT
    linarith

lemma sq_diag_le {N : ℕ} (C : Matrix (Fin N) (Fin N) ℝ) (hC : C.transpose = C) (i : Fin N) :
    C i i ^ 2 ≤ (C * C) i i := by
  have e : (C * C) i i = ∑ j, C i j ^ 2 := by
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    have : C j i = C i j := congrFun (congrFun hC i) j
    rw [this, sq]
  rw [e]
  exact Finset.single_le_sum (f := fun j => C i j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)

lemma det_ineq {N : ℕ} (A B U V : Matrix (Fin N) (Fin N) ℝ) (l : Fin N → ℝ)
    (hUV : U * V = 1) (hV : V = U.transpose) (hA : A = U * Matrix.diagonal l * V)
    (hB : B.transpose = B) {T s η θ : ℝ} (hT : 0 ≤ T) (hs : 0 < s) (hη : 0 < η) (hθ : 0 < θ) :
    (A * B).trace ≤ T * (s / 2 * N + (B * B).trace / (2 * s)) + η / 2 * (A * A).trace
      + (θ / (4 * η) * (B * B * (B * B)).trace
        + ((Finset.univ.filter fun i => T < |l i|).card : ℝ) * (1 / (4 * η * θ))) := by
  have hVU : V * U = 1 := by rw [mul_eq_one_comm]; exact hUV
  set C := V * B * U with hC
  have hCs : C.transpose = C := by
    rw [hC, hV]; simp [Matrix.transpose_mul, hB, Matrix.mul_assoc]
  have hCC : C * C = V * (B * B) * U := by
    calc C * C = V * B * (U * V) * B * U := by rw [hC]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [hUV]; simp only [Matrix.mul_assoc, Matrix.mul_one]
  have hCCs : (C * C).transpose = C * C := by rw [Matrix.transpose_mul, hCs]
  have hC4 : C * C * (C * C) = V * (B * B * (B * B)) * U := by
    calc C * C * (C * C) = V * (B * B) * (U * V) * (B * B) * U := by
          rw [hCC]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [hUV]; simp only [Matrix.mul_assoc, Matrix.mul_one]
  have conj (X : Matrix (Fin N) (Fin N) ℝ) : (V * X * U).trace = X.trace := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUV, Matrix.one_mul]
  have t1 : (A * B).trace = ∑ i, l i * C i i := by
    have : (A * B).trace = (Matrix.diagonal l * C).trace := by
      rw [hA, hC, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm]
      simp only [Matrix.mul_assoc]
    rw [this]; simp [Matrix.trace, Matrix.diagonal_mul]
  have t2 : (A * A).trace = ∑ i, l i ^ 2 := by
    have : A * A = U * (Matrix.diagonal l * Matrix.diagonal l) * V := by
      calc A * A = U * Matrix.diagonal l * (V * U) * Matrix.diagonal l * V := by
            rw [hA]; simp only [Matrix.mul_assoc]
        _ = _ := by rw [hVU]; simp only [Matrix.mul_assoc, Matrix.mul_one]
    rw [this, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hVU, Matrix.one_mul,
      Matrix.diagonal_mul_diagonal]
    simp [Matrix.trace, sq]
  have t3 : (B * B).trace = ∑ i, (C * C) i i := by rw [← conj (B * B), ← hCC]; rfl
  have t4 : (B * B * (B * B)).trace = ∑ i, (C * C * (C * C)) i i := by
    rw [← conj (B * B * (B * B)), ← hC4]; rfl
  have key := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin N))) =>
    scalar_ineq (l := l i) hT hs hη hθ (sq_diag_le C hCs i) (sq_diag_le (C * C) hCCs i)
  rw [t1, t2, t3, t4]
  refine key.trans (le_of_eq ?_)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_div]
  simp [Finset.sum_boole]
  left; ring

lemma eigs_facts {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) (hH : H.transpose = H) :
    ∃ (U : Matrix (Fin N) (Fin N) ℝ) (m : Fin N → ℝ), U * U.transpose = 1 ∧
      H = U * Matrix.diagonal m * U.transpose ∧
      H.charpoly.roots = Multiset.map m Finset.univ.val := by
  have h : H.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]; exact hH
  refine ⟨(h.eigenvectorUnitary : Matrix _ _ ℝ), h.eigenvalues, ?_, ?_, ?_⟩
  · have := Matrix.mem_unitaryGroup_iff.1 h.eigenvectorUnitary.2
    rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at this
  · have := h.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] at this
    exact this
  · exact h.roots_charpoly_eq_eigenvalues

lemma sum_sq_roots {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) (hH : H.transpose = H) :
    (H.charpoly.roots.map (fun x => x ^ 2)).sum = (H * H).trace := by
  obtain ⟨U, m, hU, hHU, hr⟩ := eigs_facts H hH
  have hVU : U.transpose * U = 1 := by rw [mul_eq_one_comm]; exact hU
  have : H * H = U * (Matrix.diagonal m * Matrix.diagonal m) * U.transpose := by
    calc H * H = U * Matrix.diagonal m * (U.transpose * U) * Matrix.diagonal m * U.transpose := by
          conv_lhs => rw [hHU]
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [hVU]; simp only [Matrix.mul_assoc, Matrix.mul_one]
  rw [this, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hVU, Matrix.one_mul,
      Matrix.diagonal_mul_diagonal, hr, Multiset.map_map]
  change ∑ i, m i ^ 2 = _
  simp [Matrix.trace, sq]

lemma card_roots {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) (m : Fin N → ℝ) (K : ℝ)
    (hr : H.charpoly.roots = Multiset.map m Finset.univ.val) :
    (H.charpoly.roots.filter (fun x => K < |x|)).card
      = (Finset.univ.filter fun i => K < |m i|).card := by
  rw [hr, Multiset.filter_map, Multiset.card_map]; rfl

/-- few large eigenvalues of `c • A` forces an inequality between traces -/
lemma det_main {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℝ) (hAs : A.transpose = A)
    (hB : B.transpose = B) {c K T s η θ : ℝ} (hK : K ≤ |c| * T) (hc : c ≠ 0)
    (hT : 0 ≤ T) (hs : 0 < s) (hη : 0 < η) (hθ : 0 < θ) :
    (A * B).trace ≤ T * (s / 2 * N + (B * B).trace / (2 * s)) + η / 2 * (A * A).trace
      + (θ / (4 * η) * (B * B * (B * B)).trace
        + (((c • A).charpoly.roots.filter (fun x => K < |x|)).card : ℝ) * (1 / (4 * η * θ))) := by
  obtain ⟨U, m, hU, hHU, hr⟩ := eigs_facts (c • A) (by rw [Matrix.transpose_smul, hAs])
  have hA : A = U * Matrix.diagonal (fun i => c⁻¹ * m i) * U.transpose := by
    have e : Matrix.diagonal (fun i => c⁻¹ * m i) = c⁻¹ • Matrix.diagonal m := by
      rw [← Matrix.diagonal_smul]; rfl
    rw [e, Matrix.mul_smul, Matrix.smul_mul, ← hHU, smul_smul, inv_mul_cancel₀ hc, one_smul]
  have h := det_ineq A B U U.transpose _ hU rfl hA hB hT hs hη hθ
  rw [card_roots _ m K hr]
  refine h.trans ?_
  have : (Finset.univ.filter fun i => T < |c⁻¹ * m i|).card
      ≤ (Finset.univ.filter fun i => K < |m i|).card := by
    apply Finset.card_le_card
    intro i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro hi
    rw [abs_mul, abs_inv] at hi
    have hc' : 0 < |c| := abs_pos.2 hc
    rw [inv_mul_eq_div, lt_div_iff₀ hc'] at hi
    nlinarith
  have h2 : ((Finset.univ.filter fun i => T < |c⁻¹ * m i|).card : ℝ)
      ≤ (Finset.univ.filter fun i => K < |m i|).card := by exact_mod_cast this
  gcongr

/-- Markov -/
lemma card_le {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) (hH : H.transpose = H) {K : ℝ} (hK : 0 < K) :
    ((H.charpoly.roots.filter (fun x => K < |x|)).card : ℝ) ≤ (H * H).trace / K ^ 2 := by
  rw [← sum_sq_roots H hH]
  obtain ⟨U, m, hU, hHU, hr⟩ := eigs_facts H hH
  rw [card_roots _ m K hr, hr, Multiset.map_map, le_div_iff₀ (by positivity)]
  change _ ≤ ∑ i, m i ^ 2
  rw [← nsmul_eq_mul]
  calc _ ≤ ∑ i ∈ Finset.univ.filter fun i => K < |m i|, m i ^ 2 := by
        apply Finset.card_nsmul_le_sum
        intro i hi
        have := (Finset.mem_filter.1 hi).2
        rw [← sq_abs (m i)]; gcongr
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun i _ _ => sq_nonneg _

end OMA.P_mo_200925_c2

open OMA.S_mo_200925_c2
namespace OMA.P_mo_200925_c2

lemma trunc {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX : MemLp X 2 P) (h0 : ∫ ω, X ω ∂P = 0) (hpos : 0 < ∫ ω, X ω ^ 2 ∂P) :
    ∃ (φ : ℝ → ℝ) (M : ℝ), Measurable φ ∧ 0 ≤ M ∧ (∀ x, |φ x| ≤ M) ∧ ∫ ω, φ (X ω) ∂P = 0 ∧
      0 < ∫ ω, X ω * φ (X ω) ∂P := by
  have hm (n : ℕ) : Measurable (fun x : ℝ => if |x| ≤ n then x else 0) :=
    Measurable.ite (measurableSet_le measurable_norm measurable_const) measurable_id measurable_const
  have hb (n : ℕ) (x : ℝ) : |(if |x| ≤ n then x else 0 : ℝ)| ≤ n := by
    split_ifs with h
    · exact h
    · simp
  have lim : Filter.Tendsto (fun n : ℕ => ∫ ω, X ω * (if |X ω| ≤ n then X ω else 0) ∂P)
      Filter.atTop (nhds (∫ ω, X ω ^ 2 ∂P)) := by
    apply tendsto_integral_of_dominated_convergence (fun ω => X ω ^ 2)
    · intro n
      exact (hX.1.aemeasurable.mul ((hm n).comp_aemeasurable hX.1.aemeasurable)).aestronglyMeasurable
    · exact hX.integrable_sq
    · intro n
      refine Filter.Eventually.of_forall fun ω => ?_
      split_ifs
      · rw [Real.norm_eq_abs, ← sq, abs_of_nonneg (sq_nonneg _)]
      · simp [sq_nonneg]
    · refine Filter.Eventually.of_forall fun ω => ?_
      apply tendsto_const_nhds.congr'
      obtain ⟨n0, hn0⟩ := exists_nat_ge |X ω|
      filter_upwards [Filter.eventually_ge_atTop n0] with n hn
      rw [if_pos (hn0.trans (by exact_mod_cast hn)), sq]
  obtain ⟨n, hn⟩ := (lim.eventually (lt_mem_nhds hpos)).exists
  set g : ℝ → ℝ := fun x => if |x| ≤ n then x else 0 with hg
  have hgi : Integrable (fun ω => g (X ω)) P :=
    Integrable.of_bound ((hm n).comp_aemeasurable hX.1.aemeasurable).aestronglyMeasurable n
      (Filter.Eventually.of_forall fun ω => hb n (X ω))
  have hXi : Integrable X P := hX.integrable one_le_two
  have hXg : Integrable (fun ω => X ω * g (X ω)) P :=
    hXi.mul_bdd (c := n) ((hm n).comp_aemeasurable hX.1.aemeasurable).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => hb n (X ω))
  set a := ∫ ω, g (X ω) ∂P with ha
  refine ⟨fun x => g x - a, n + |a|, (hm n).sub_const a, by positivity, ?_, ?_, ?_⟩
  · intro x
    exact (abs_sub _ _).trans (by have := hb n x; gcongr)
  · rw [integral_sub hgi (integrable_const _)]; simp [ha]
  · have : ∫ ω, X ω * (g (X ω) - a) ∂P = ∫ ω, X ω * g (X ω) ∂P := by
      simp only [mul_sub]
      rw [integral_sub hXg (hXi.mul_const _), integral_mul_const, h0]; simp
    rw [this]; exact hn

/-- truncated matrix -/
def bmat {Ω : Type} (Z : ℕ → ℕ → Ω → ℝ) (φ : ℝ → ℝ) (N : ℕ) (ω : Ω) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j => if i = j then 0 else φ (Z (min i j : ℕ) (max i j : ℕ) ω)

/-- the unordered pair -/
def pr (i j : ℕ) (h : i ≠ j) : {p : ℕ × ℕ // p.1 < p.2} := ⟨(min i j, max i j), by simp; omega⟩

lemma four {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : ℕ → ℕ → Ω → ℝ} {φ : ℝ → ℝ} {M : ℝ}
    (hind : iIndepFun (fun p : {p : ℕ × ℕ // p.1 < p.2} => Z p.1.1 p.1.2) P)
    (hZm : ∀ i j, i < j → AEMeasurable (Z i j) P)
    (hφ : Measurable φ) (hM : 0 ≤ M) (hb : ∀ x, |φ x| ≤ M)
    (h0 : ∀ i j, i < j → ∫ ω, φ (Z i j ω) ∂P = 0) {N : ℕ} (i j k l : Fin N) :
    ∫ ω, bmat Z φ N ω i j * bmat Z φ N ω j k * (bmat Z φ N ω k l * bmat Z φ N ω l i) ∂P
      ≤ (if i = k then M ^ 4 else 0) + (if j = l then M ^ 4 else 0) := by
  have hbb (ω : Ω) (i j : Fin N) : |bmat Z φ N ω i j| ≤ M := by
    unfold bmat; simp only [Matrix.of_apply]
    split_ifs
    · simpa using hM
    · exact hb _
  by_cases hd : i = k ∨ j = l
  · have h1 : ∫ ω, bmat Z φ N ω i j * bmat Z φ N ω j k * (bmat Z φ N ω k l * bmat Z φ N ω l i) ∂P
        ≤ M ^ 4 := by
      have := norm_integral_le_of_norm_le_const (μ := P) (C := M ^ 4)
        (f := fun ω => bmat Z φ N ω i j * bmat Z φ N ω j k * (bmat Z φ N ω k l * bmat Z φ N ω l i))
        (Filter.Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
          calc _ ≤ M * M * (M * M) := by
                gcongr <;> exact hbb _ _ _
            _ = _ := by ring)
      rw [probReal_univ, mul_one] at this
      exact (le_abs_self _).trans this
    have : 0 ≤ M ^ 4 := by positivity
    rcases hd with h | h
    · rw [if_pos h]; split_ifs <;> linarith
    · rw [if_pos h]; split_ifs <;> linarith
  · push Not at hd
    obtain ⟨hik, hjl⟩ := hd
    rw [if_neg hik, if_neg hjl, add_zero]
    apply le_of_eq
    by_cases hij : i = j
    · simp [bmat, hij]
    by_cases hjk : j = k
    · simp [bmat, hjk]
    by_cases hkl : k = l
    · simp [bmat, hkl]
    by_cases hli : l = i
    · simp [bmat, hli]
    have nij : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
    have njk : (j : ℕ) ≠ k := fun h => hjk (Fin.ext h)
    have nkl : (k : ℕ) ≠ l := fun h => hkl (Fin.ext h)
    have nli : (l : ℕ) ≠ i := fun h => hli (Fin.ext h)
    have nik : (i : ℕ) ≠ k := fun h => hik (Fin.ext h)
    have njl : (j : ℕ) ≠ l := fun h => hjl (Fin.ext h)
    let g : Fin 4 → {p : ℕ × ℕ // p.1 < p.2} := ![pr i j nij, pr j k njk, pr k l nkl, pr l i nli]
    have hg : Function.Injective g := by
      intro a b hab
      fin_cases a <;> fin_cases b <;>
        first
        | rfl
        | (exfalso
           simp [g, pr] at hab
           omega)
    have h2 := (hind.precomp hg).integral_fun_prod_comp (f := fun _ => φ)
      (fun a => hZm _ _ (g a).2) (fun a => hφ.aestronglyMeasurable)
    simp only [Fin.prod_univ_four] at h2
    have hz : ∫ ω, φ (Z (g 0).1.1 (g 0).1.2 ω) ∂P = 0 := h0 _ _ (g 0).2
    rw [hz, zero_mul, zero_mul, zero_mul] at h2
    rw [← h2]
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun ω => ?_
    simp [bmat, hij, hjk, hkl, hli, g, pr, mul_assoc]

lemma wig_ne {Ω : Type} (Z : ℕ → ℕ → Ω → ℝ) (Y : ℕ → Ω → ℝ) {N : ℕ} {i j : Fin N} (h : i ≠ j)
    (ω : Ω) : wigner Z Y N ω i j = Z (min i j : ℕ) (max i j : ℕ) ω := by
  have h' : (i : ℕ) ≠ j := fun e => h (Fin.ext e)
  unfold wigner; simp only [Matrix.of_apply, Fin.lt_def]
  rcases lt_or_gt_of_ne h' with h1 | h1
  · rw [if_pos h1, min_eq_left h1.le, max_eq_right h1.le]
  · rw [if_neg h1.not_gt, if_pos h1, min_eq_right h1.le, max_eq_left h1.le]

lemma wig_diag {Ω : Type} (Z : ℕ → ℕ → Ω → ℝ) (Y : ℕ → Ω → ℝ) {N : ℕ} (i : Fin N)
    (ω : Ω) : wigner Z Y N ω i i = Y i ω := by
  simp [wigner]

lemma wig_symm {Ω : Type} (Z : ℕ → ℕ → Ω → ℝ) (Y : ℕ → Ω → ℝ) (N : ℕ) (ω : Ω) :
    (wigner Z Y N ω).transpose = wigner Z Y N ω := by
  ext i j
  rw [Matrix.transpose_apply]
  by_cases h : i = j
  · rw [h]
  · rw [wig_ne Z Y h, wig_ne Z Y (Ne.symm h), min_comm, max_comm]

lemma bmat_symm {Ω : Type} (Z : ℕ → ℕ → Ω → ℝ) (φ : ℝ → ℝ) (N : ℕ) (ω : Ω) :
    (bmat Z φ N ω).transpose = bmat Z φ N ω := by
  ext i j
  simp only [bmat, Matrix.transpose_apply, Matrix.of_apply, min_comm (i : ℕ), max_comm (i : ℕ),
    eq_comm (a := i)]

lemma dsum {N : ℕ} (a b : ℝ) :
    ∑ i : Fin N, ∑ j : Fin N, (if i = j then a else b) = N * ((N - 1) * b + a) := by
  have (i : Fin N) : ∑ j : Fin N, (if i = j then a else b) = (N - 1) * b + a := by
    have : ∀ j : Fin N, (if i = j then a else b) = b + (if i = j then a - b else 0) := by
      intro j; split_ifs <;> ring
    simp only [this, Finset.sum_add_distrib]
    simp; ring
  simp only [this]; simp; ring

section
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : ℕ → ℕ → Ω → ℝ} {Y : ℕ → Ω → ℝ}

lemma pair_lt {N : ℕ} {i j : Fin N} (h : i ≠ j) : min (i : ℕ) j < max (i : ℕ) j := by
  have h' : (i : ℕ) ≠ j := fun e => h (Fin.ext e)
  simp; omega

lemma wig_memLp (hZ : ∀ i j, i < j → IdentDistrib (Z i j) (Z 0 1) P P)
    (hY : ∀ i, IdentDistrib (Y i) (Y 0) P P) (hZ2 : MemLp (Z 0 1) 2 P) (hY2 : MemLp (Y 0) 2 P)
    {N : ℕ} (i j : Fin N) : MemLp (fun ω => wigner Z Y N ω i j) 2 P := by
  by_cases h : i = j
  · subst h; simp only [wig_diag]; exact (hY i).symm.memLp_snd hY2
  · simp only [wig_ne Z Y h]; exact (hZ _ _ (pair_lt h)).symm.memLp_snd hZ2

lemma tr_sq (hZ : ∀ i j, i < j → IdentDistrib (Z i j) (Z 0 1) P P)
    (hY : ∀ i, IdentDistrib (Y i) (Y 0) P P) (hZ2 : MemLp (Z 0 1) 2 P) (hY2 : MemLp (Y 0) 2 P)
    (N : ℕ) : Integrable (fun ω => (wigner Z Y N ω * wigner Z Y N ω).trace) P ∧
    ∫ ω, (wigner Z Y N ω * wigner Z Y N ω).trace ∂P
      = N * ((N - 1) * ∫ ω, Z 0 1 ω ^ 2 ∂P + ∫ ω, Y 0 ω ^ 2 ∂P) := by
  have e (ω : Ω) : (wigner Z Y N ω * wigner Z Y N ω).trace
      = ∑ i, ∑ j, wigner Z Y N ω i j ^ 2 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have : wigner Z Y N ω j i = wigner Z Y N ω i j := congrFun (congrFun (wig_symm Z Y N ω) i) j
    rw [this, sq]
  have hi (i j : Fin N) : Integrable (fun ω => wigner Z Y N ω i j ^ 2) P :=
    (wig_memLp hZ hY hZ2 hY2 i j).integrable_sq
  simp only [e]
  refine ⟨integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j, ?_⟩
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j, ← dsum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => hi i j]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs with h
  · subst h; simp only [wig_diag]
    exact ((hY i).comp (measurable_id.pow_const 2)).integral_eq
  · simp only [wig_ne Z Y h]
    exact ((hZ _ _ (pair_lt h)).comp (measurable_id.pow_const 2)).integral_eq

lemma bmat_bd {φ : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M) (hb : ∀ x, |φ x| ≤ M) {N : ℕ} (ω : Ω)
    (i j : Fin N) : |bmat Z φ N ω i j| ≤ M := by
  unfold bmat; simp only [Matrix.of_apply]
  split_ifs
  · simpa using hM
  · exact hb _

lemma bmat_meas (hZ : ∀ i j, i < j → IdentDistrib (Z i j) (Z 0 1) P P) {φ : ℝ → ℝ}
    (hφ : Measurable φ) {N : ℕ} (i j : Fin N) :
    AEStronglyMeasurable (fun ω => bmat Z φ N ω i j) P := by
  by_cases h : i = j
  · simp only [bmat, Matrix.of_apply, if_pos h]; exact aestronglyMeasurable_const
  · simp only [bmat, Matrix.of_apply, if_neg h]
    exact (hφ.comp_aemeasurable (hZ _ _ (pair_lt h)).aemeasurable_fst).aestronglyMeasurable

lemma tr_ab (hZ : ∀ i j, i < j → IdentDistrib (Z i j) (Z 0 1) P P)
    (hY : ∀ i, IdentDistrib (Y i) (Y 0) P P) (hZ2 : MemLp (Z 0 1) 2 P) (hY2 : MemLp (Y 0) 2 P)
    {φ : ℝ → ℝ} {M : ℝ} (hφ : Measurable φ) (hM : 0 ≤ M) (hb : ∀ x, |φ x| ≤ M)
    (N : ℕ) : Integrable (fun ω => (wigner Z Y N ω * bmat Z φ N ω).trace) P ∧
    ∫ ω, (wigner Z Y N ω * bmat Z φ N ω).trace ∂P
      = N * ((N - 1) * ∫ ω, Z 0 1 ω * φ (Z 0 1 ω) ∂P) := by
  have e (ω : Ω) : (wigner Z Y N ω * bmat Z φ N ω).trace
      = ∑ i, ∑ j, wigner Z Y N ω i j * bmat Z φ N ω j i := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  have hi (i j : Fin N) : Integrable (fun ω => wigner Z Y N ω i j * bmat Z φ N ω j i) P :=
    ((wig_memLp hZ hY hZ2 hY2 i j).integrable one_le_two).mul_bdd (c := M) (bmat_meas hZ hφ j i)
      (Filter.Eventually.of_forall fun ω => bmat_bd hM hb ω j i)
  simp only [e]
  refine ⟨integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j, ?_⟩
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j]
  have := dsum (N := N) 0 (∫ ω, Z 0 1 ω * φ (Z 0 1 ω) ∂P)
  rw [add_zero] at this
  rw [← this]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => hi i j]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs with h
  · subst h; simp [bmat]
  · simp only [wig_ne Z Y h, bmat, Matrix.of_apply, if_neg (Ne.symm h), min_comm (j : ℕ),
      max_comm (j : ℕ)]
    exact ((hZ _ _ (pair_lt h)).comp (u := fun x => x * φ x) (measurable_id.mul hφ)).integral_eq

lemma tr_bb (hZ : ∀ i j, i < j → IdentDistrib (Z i j) (Z 0 1) P P)
    {φ : ℝ → ℝ} {M : ℝ} (hφ : Measurable φ) (hM : 0 ≤ M) (hb : ∀ x, |φ x| ≤ M)
    (N : ℕ) : Integrable (fun ω => (bmat Z φ N ω * bmat Z φ N ω).trace) P ∧
    ∫ ω, (bmat Z φ N ω * bmat Z φ N ω).trace ∂P ≤ (N : ℝ) ^ 2 * M ^ 2 := by
  have bd (ω : Ω) : |(bmat Z φ N ω * bmat Z φ N ω).trace| ≤ (N : ℝ) ^ 2 * M ^ 2 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    calc _ ≤ ∑ i : Fin N, ∑ j : Fin N, M ^ 2 := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
          rw [abs_mul, sq]
          exact mul_le_mul (bmat_bd hM hb _ _ _) (bmat_bd hM hb _ _ _) (abs_nonneg _) hM
      _ = _ := by simp; ring
  have hi : Integrable (fun ω => (bmat Z φ N ω * bmat Z φ N ω).trace) P := by
    refine Integrable.of_bound ?_ _ (Filter.Eventually.of_forall bd)
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    exact Finset.aestronglyMeasurable_fun_sum _ fun i _ =>
      Finset.aestronglyMeasurable_fun_sum _ fun j _ =>
        (bmat_meas hZ hφ i j).mul (bmat_meas hZ hφ j i)
  refine ⟨hi, ?_⟩
  calc _ ≤ ∫ ω, (N : ℝ) ^ 2 * M ^ 2 ∂P :=
        integral_mono hi (integrable_const _) fun ω => (le_abs_self _).trans (bd ω)
    _ = _ := by simp

lemma tr_b4 (hind : iIndepFun (fun p : {p : ℕ × ℕ // p.1 < p.2} => Z p.1.1 p.1.2) P)
    (hZ : ∀ i j, i < j → IdentDistrib (Z i j) (Z 0 1) P P)
    {φ : ℝ → ℝ} {M : ℝ} (hφ : Measurable φ) (hM : 0 ≤ M) (hb : ∀ x, |φ x| ≤ M)
    (h0 : ∫ ω, φ (Z 0 1 ω) ∂P = 0) (N : ℕ) :
    Integrable (fun ω => (bmat Z φ N ω * bmat Z φ N ω * (bmat Z φ N ω * bmat Z φ N ω)).trace) P ∧
    ∫ ω, (bmat Z φ N ω * bmat Z φ N ω * (bmat Z φ N ω * bmat Z φ N ω)).trace ∂P
      ≤ 2 * (N : ℝ) ^ 3 * M ^ 4 := by
  have e (ω : Ω) : (bmat Z φ N ω * bmat Z φ N ω * (bmat Z φ N ω * bmat Z φ N ω)).trace
      = ∑ i, ∑ k, ∑ j, ∑ l, bmat Z φ N ω i j * bmat Z φ N ω j k *
          (bmat Z φ N ω k l * bmat Z φ N ω l i) := by
    simp only [Matrix.trace, Matrix.diag_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_mul_sum]
  have hi (i k j l : Fin N) : Integrable (fun ω => bmat Z φ N ω i j * bmat Z φ N ω j k *
          (bmat Z φ N ω k l * bmat Z φ N ω l i)) P := by
    refine Integrable.of_bound (((bmat_meas hZ hφ i j).mul (bmat_meas hZ hφ j k)).mul
      ((bmat_meas hZ hφ k l).mul (bmat_meas hZ hφ l i))) (M * M * (M * M))
      (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
    gcongr <;> exact bmat_bd hM hb _ _ _
  have h0' : ∀ i j, i < j → ∫ ω, φ (Z i j ω) ∂P = 0 := fun i j h => by
    rw [← h0]; exact ((hZ i j h).comp hφ).integral_eq
  simp only [e]
  refine ⟨integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ =>
    integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun l _ => hi i k j l, ?_⟩
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ =>
    integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun l _ => hi i k j l]
  calc _ ≤ ∑ i : Fin N, ∑ k : Fin N, ∑ j : Fin N, ∑ l : Fin N,
        ((if i = k then M ^ 4 else 0) + (if j = l then M ^ 4 else 0)) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [integral_finsetSum _ fun k _ =>
          integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun l _ => hi i k j l]
        refine Finset.sum_le_sum fun k _ => ?_
        rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun l _ => hi i k j l]
        refine Finset.sum_le_sum fun j _ => ?_
        rw [integral_finsetSum _ fun l _ => hi i k j l]
        refine Finset.sum_le_sum fun l _ => ?_
        exact four hind (fun i j h => (hZ i j h).aemeasurable_fst) hφ hM hb h0' i j k l
    _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          Finset.sum_ite_eq, Finset.mem_univ, if_true, nsmul_eq_mul, ← Finset.mul_sum]
        ring

end

end OMA.P_mo_200925_c2

namespace OMA.P_mo_200925_c2

lemma bdd_of_sq {c : ℕ → ℝ} {D : ℝ} (h : ∀ N : ℕ, 2 ≤ N → c N ^ 2 * N ≤ D) :
    ∃ C : ℝ, ∀ N : ℕ, |c N| * Real.sqrt N ≤ C := by
  refine ⟨Real.sqrt D + |c 1|, fun N => ?_⟩
  have h1 := Real.sqrt_nonneg D
  have h2 := abs_nonneg (c 1)
  rcases Nat.lt_or_ge N 2 with hN | hN
  · interval_cases N
    · simp; linarith
    · simp
  · have : |c N| * Real.sqrt N = Real.sqrt (c N ^ 2 * N) := by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
    rw [this]
    have := Real.sqrt_le_sqrt (h N hN)
    linarith

lemma sq_of_bdd {c : ℕ → ℝ} {C : ℝ} (h : ∀ N : ℕ, |c N| * Real.sqrt N ≤ C) (N : ℕ) :
    c N ^ 2 * N ≤ C ^ 2 := by
  have e : c N ^ 2 * N = (|c N| * Real.sqrt N) ^ 2 := by
    rw [mul_pow, sq_abs, Real.sq_sqrt (Nat.cast_nonneg N)]
  rw [e]
  exact pow_le_pow_left₀ (by positivity) (h N) 2

lemma lin_int {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {f g1 g2 g3 : Ω → ℝ} (hf : Integrable f P) (h1 : Integrable g1 P) (h2 : Integrable g2 P)
    (h3 : Integrable g3 P) (q k a b d : ℝ) :
    ∫ ω, q * (f ω - k - a * g1 ω - b * g2 ω - d * g3 ω) ∂P
      = q * (∫ ω, f ω ∂P - k - a * ∫ ω, g1 ω ∂P - b * ∫ ω, g2 ω ∂P - d * ∫ ω, g3 ω ∂P) := by
  have i0 : Integrable (fun ω => f ω - k) P := hf.sub (integrable_const k)
  have i1 : Integrable (fun ω => f ω - k - a * g1 ω) P := i0.sub (h1.const_mul a)
  have i2 : Integrable (fun ω => f ω - k - a * g1 ω - b * g2 ω) P := i1.sub (h2.const_mul b)
  have e3 := integral_sub i2 (h3.const_mul d)
  have e2 := integral_sub i1 (h2.const_mul b)
  have e1 := integral_sub i0 (h1.const_mul a)
  have e0 := integral_sub hf (integrable_const (μ := P) k)
  have ek : ∫ _, k ∂P = k := by simp
  rw [integral_const_mul] at e1 e2 e3
  rw [integral_const_mul, e3, e2, e1, e0, ek]

lemma num {N β σ τ M η t δ θ q IB I4 : ℝ} (hN2 : 2 ≤ N) (hβ : 0 < β) (hσ : 0 < σ) (hτ : 0 ≤ τ)
    (hη0 : 0 < η) (ht0 : 0 < t) (hδ0 : 0 < δ) (c1 : η * (σ + τ) ≤ β / 4)
    (c2 : t * M ^ 4 ≤ η * β / 4) (c3 : δ * (1 + M ^ 2) = β / 4) (hθ : θ = t / N)
    (hq : q = 4 * η * θ) (ebb : IB ≤ N ^ 2 * M ^ 2) (eb4 : I4 ≤ 2 * N ^ 3 * M ^ 4)
    (hup : q * ((N * ((N - 1) * β)) - δ / 2 * N * N - δ / 2 * IB - η / 2 * (N * ((N - 1) * σ + τ))
      - θ / (4 * η) * I4) ≤ β * η * t / 4 * N) : False := by
  have hN0 : 0 < N := by linarith
  have hθ0 : 0 < θ := by rw [hθ]; positivity
  have hq0 : 0 < q := by rw [hq]; positivity
  have b1 : δ / 2 * N * N + δ / 2 * IB ≤ β / 8 * N ^ 2 := by
    calc _ ≤ δ / 2 * N * N + δ / 2 * (N ^ 2 * M ^ 2) := by gcongr
      _ = (δ * (1 + M ^ 2)) / 2 * N ^ 2 := by ring
      _ = _ := by rw [c3]; ring
  have b2 : η / 2 * (N * ((N - 1) * σ + τ)) ≤ β / 8 * N ^ 2 := by
    have h1 : (N - 1) * σ + τ ≤ N * (σ + τ) := by nlinarith
    calc _ ≤ η / 2 * (N * (N * (σ + τ))) := by gcongr
      _ = (η * (σ + τ)) / 2 * N ^ 2 := by ring
      _ ≤ (β / 4) / 2 * N ^ 2 := by gcongr
      _ = _ := by ring
  have b3 : θ / (4 * η) * I4 ≤ β / 8 * N ^ 2 := by
    calc _ ≤ θ / (4 * η) * (2 * N ^ 3 * M ^ 4) := by gcongr
      _ = (t * M ^ 4) / (2 * η) * N ^ 2 := by rw [hθ]; field_simp; ring
      _ ≤ (η * β / 4) / (2 * η) * N ^ 2 := by gcongr
      _ = _ := by field_simp; ring
  have b4 : β / 2 * N ^ 2 ≤ N * ((N - 1) * β) := by nlinarith [mul_pos hN0 hβ]
  have hqN : q * N = 4 * η * t := by rw [hq, hθ]; field_simp
  have b5 : q * (β / 8 * N ^ 2) ≤ β * η * t / 4 * N := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hq0.le) hup
    linarith
  have e5 : q * (β / 8 * N ^ 2) = β * η * t / 2 * N := by
    calc _ = (q * N) * (β / 8 * N) := by ring
      _ = _ := by rw [hqN]; ring
  rw [e5] at b5
  have : 0 < β * η * t * N := by positivity
  linarith

lemma smul_tr {N : ℕ} (c : ℝ) (A : Matrix (Fin N) (Fin N) ℝ) :
    ((c • A) * (c • A)).trace = c ^ 2 * (A * A).trace := by
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, smul_eq_mul, sq]

section
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : ℕ → ℕ → Ω → ℝ} {Y : ℕ → Ω → ℝ}

lemma mean_sq (hZ : ∀ i j, i < j → IdentDistrib (Z i j) (Z 0 1) P P)
    (hY : ∀ i, IdentDistrib (Y i) (Y 0) P P) (hZ2 : MemLp (Z 0 1) 2 P) (hY2 : MemLp (Y 0) 2 P)
    (c : ℝ) (N : ℕ) :
    ∫ ω, ((eigs (c • wigner Z Y N ω)).map (fun x => x ^ 2)).sum ∂P
      = c ^ 2 * (N * ((N - 1) * ∫ ω, Z 0 1 ω ^ 2 ∂P + ∫ ω, Y 0 ω ^ 2 ∂P)) := by
  rw [← (tr_sq hZ hY hZ2 hY2 N).2, ← integral_const_mul]
  congr 1; ext ω
  unfold eigs
  rw [sum_sq_roots _ (by rw [Matrix.transpose_smul, wig_symm]), smul_tr]

set_option maxHeartbeats 1000000 in
/-- a constant proportion of the eigenvalues is large when the scaling factor is large -/
lemma lower (hind : iIndepFun (fun p : {p : ℕ × ℕ // p.1 < p.2} => Z p.1.1 p.1.2) P)
    (hZ : ∀ i j, i < j → IdentDistrib (Z i j) (Z 0 1) P P)
    (hY : ∀ i, IdentDistrib (Y i) (Y 0) P P) (hZ2 : MemLp (Z 0 1) 2 P) (hY2 : MemLp (Y 0) 2 P)
    (hZ0 : ∫ ω, Z 0 1 ω ∂P = 0) (hpos : 0 < ∫ ω, (Z 0 1 ω) ^ 2 ∂P) :
    ∃ δ ε : ℝ, 0 < δ ∧ 0 < ε ∧ ∀ (N : ℕ) (c K : ℝ), 2 ≤ N → c ≠ 0 → K ≤ |c| * (δ * Real.sqrt N) →
      ¬ (∫⁻ ω, (((eigs (c • wigner Z Y N ω)).filter (fun x => K < |x|)).card : ENNReal) ∂P
            ≤ ENNReal.ofReal (ε * N)) := by
  obtain ⟨φ, M, hφ, hM, hb, h0, hβ⟩ := trunc hZ2 hZ0 hpos
  set β := ∫ ω, Z 0 1 ω * φ (Z 0 1 ω) ∂P with hβd
  set σ := ∫ ω, Z 0 1 ω ^ 2 ∂P with hσ
  set τ := ∫ ω, Y 0 ω ^ 2 ∂P with hτ
  have hτ0 : 0 ≤ τ := integral_nonneg fun ω => sq_nonneg _
  set V := σ + τ with hV
  have hV0 : 0 ≤ V := by positivity
  set η := β / (4 * (V + 1)) with hη
  have hη0 : 0 < η := by positivity
  set t := η * β / (4 * (M ^ 4 + 1)) with ht
  have ht0 : 0 < t := by positivity
  set δ := β / (4 * (1 + M ^ 2)) with hδ
  have hδ0 : 0 < δ := by positivity
  have c1 : η * V ≤ β / 4 := by
    have : η * (V + 1) = β / 4 := by rw [hη]; field_simp
    nlinarith
  have c2 : t * M ^ 4 ≤ η * β / 4 := by
    have : t * (M ^ 4 + 1) = η * β / 4 := by rw [ht]; field_simp
    nlinarith
  have c3 : δ * (1 + M ^ 2) = β / 4 := by rw [hδ]; field_simp
  refine ⟨δ, β * η * t / 4, hδ0, by positivity, fun N c K hN hc hK hle => ?_⟩
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  set s := Real.sqrt N with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 hN0
  have hss : s * s = N := Real.mul_self_sqrt hN0.le
  set θ := t / N with hθ
  have hθ0 : 0 < θ := by positivity
  obtain ⟨iab, eab⟩ := tr_ab hZ hY hZ2 hY2 hφ hM hb N
  obtain ⟨iaa, eaa⟩ := tr_sq hZ hY hZ2 hY2 N
  obtain ⟨ibb, ebb⟩ := tr_bb hZ hφ hM hb N
  obtain ⟨ib4, eb4⟩ := tr_b4 hind hZ hφ hM hb h0 N
  rw [← hβd] at eab
  rw [← hσ, ← hτ] at eaa
  set A := fun ω => wigner Z Y N ω with hAd
  set B := fun ω => bmat Z φ N ω with hBd
  set q := 4 * η * θ with hq
  have hq0 : 0 < q := by positivity
  set h : Ω → ℝ := fun ω => q * ((A ω * B ω).trace - δ / 2 * (s * s) * N
      - δ / 2 * (B ω * B ω).trace - η / 2 * (A ω * A ω).trace
      - θ / (4 * η) * (B ω * B ω * (B ω * B ω)).trace) with hh
  have hhi : Integrable h P :=
    ((((iab.sub (integrable_const _)).sub (ibb.const_mul _)).sub (iaa.const_mul _)).sub
      (ib4.const_mul _)).const_mul _
  have hpt (ω : Ω) : h ω ≤ (((eigs (c • A ω)).filter (fun x => K < |x|)).card : ℝ) := by
    have := det_main (A ω) (B ω) (wig_symm Z Y N ω) (bmat_symm Z φ N ω) hK hc
      (by positivity) hs0 hη0 hθ0
    have e : δ * s * (s / 2 * N + (B ω * B ω).trace / (2 * s))
        = δ / 2 * (s * s) * N + δ / 2 * (B ω * B ω).trace := by field_simp
    rw [e] at this
    change q * _ ≤ _
    rw [← le_div_iff₀' hq0]
    unfold eigs
    rw [div_eq_mul_one_div _ q, hq]
    linarith
  have hint : ∫ ω, h ω ∂P = q * ((N * ((N - 1) * β)) - δ / 2 * (s * s) * N
      - δ / 2 * ∫ ω, (B ω * B ω).trace ∂P - η / 2 * (N * ((N - 1) * σ + τ))
      - θ / (4 * η) * ∫ ω, (B ω * B ω * (B ω * B ω)).trace ∂P) := by
    have h9 := lin_int iab ibb iaa ib4 q (δ / 2 * (s * s) * N) (δ / 2) (η / 2) (θ / (4 * η))
    rw [eab, eaa] at h9
    exact h9
  have hup : ∫ ω, h ω ∂P ≤ β * η * t / 4 * N := by
    have h1 : ENNReal.ofReal (∫ ω, max (h ω) 0 ∂P) ≤ ENNReal.ofReal (β * η * t / 4 * N) := by
      rw [ofReal_integral_eq_lintegral_ofReal hhi.pos_part
        (Filter.Eventually.of_forall fun ω => le_max_right _ _)]
      refine le_trans (lintegral_mono fun ω => ?_) hle
      rw [← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal (max_le (hpt ω) (Nat.cast_nonneg _))
    rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
    exact (integral_mono hhi hhi.pos_part fun ω => le_max_left _ _).trans h1
  rw [hint, hss] at hup
  exact num hN2 hβ hpos hτ0 hη0 ht0 hδ0 c1 c2 c3 hθ hq ebb eb4 hup

end

end OMA.P_mo_200925_c2

open OMA.P_mo_200925_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_200925_c2.main := by
  intro Ω _ P _ Z Y hind hZ hY hZ2 hY2 hZ0 _ hpos c
  have hind' : iIndepFun (fun p : {p : ℕ × ℕ // p.1 < p.2} => Z p.1.1 p.1.2) P :=
    hind.precomp (g := Sum.inl) Sum.inl_injective
  have hτ0 : 0 ≤ ∫ ω, Y 0 ω ^ 2 ∂P := integral_nonneg fun ω => sq_nonneg _
  have hms := fun N => mean_sq hZ hY hZ2 hY2 (c N) N
  have up : (∃ C : ℝ, ∀ N : ℕ, |c N| * Real.sqrt N ≤ C) → ∃ D : ℝ, 0 ≤ D ∧ ∀ N : ℕ,
      c N ^ 2 * (N * ((N - 1) * ∫ ω, Z 0 1 ω ^ 2 ∂P + ∫ ω, Y 0 ω ^ 2 ∂P)) ≤ D * N := by
    rintro ⟨C, hC⟩
    refine ⟨C ^ 2 * (∫ ω, Z 0 1 ω ^ 2 ∂P + ∫ ω, Y 0 ω ^ 2 ∂P), by positivity, fun N => ?_⟩
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have h1 := sq_of_bdd hC N
    have h2 : 0 ≤ (N - 1) * ∫ ω, Z 0 1 ω ^ 2 ∂P + ∫ ω, Y 0 ω ^ 2 ∂P :=
      add_nonneg (mul_nonneg (by linarith) hpos.le) hτ0
    calc _ = (c N ^ 2 * N) * ((N - 1) * ∫ ω, Z 0 1 ω ^ 2 ∂P + ∫ ω, Y 0 ω ^ 2 ∂P) := by ring
      _ ≤ C ^ 2 * ((N - 1) * ∫ ω, Z 0 1 ω ^ 2 ∂P + ∫ ω, Y 0 ω ^ 2 ∂P) := by gcongr
      _ ≤ C ^ 2 * ((∫ ω, Z 0 1 ω ^ 2 ∂P + ∫ ω, Y 0 ω ^ 2 ∂P) * N) := by
          gcongr; nlinarith
      _ = _ := by ring
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨C, hC⟩
    apply bdd_of_sq (D := 2 * C / ∫ ω, Z 0 1 ω ^ 2 ∂P)
    intro N hN
    have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
    have h := hC N
    rw [hms N] at h
    rw [le_div_iff₀ hpos]
    have h3 : c N ^ 2 * ((N - 1) * ∫ ω, Z 0 1 ω ^ 2 ∂P + ∫ ω, Y 0 ω ^ 2 ∂P) ≤ C := by
      refine le_of_mul_le_mul_right ?_ (by linarith : (0 : ℝ) < N)
      linarith
    have h4 : 0 ≤ c N ^ 2 * ∫ ω, Y 0 ω ^ 2 ∂P := by positivity
    have h5 : 0 ≤ c N ^ 2 * ∫ ω, Z 0 1 ω ^ 2 ∂P := by positivity
    nlinarith
  · intro h
    obtain ⟨D, _, hD⟩ := up h
    exact ⟨D, fun N => by rw [hms N]; exact hD N⟩
  · intro h
    obtain ⟨δ, ε, hδ, hε, hlow⟩ := lower hind' hZ hY hZ2 hY2 hZ0 hpos
    obtain ⟨K, hK⟩ := h ε hε
    apply bdd_of_sq (D := (K / δ) ^ 2)
    intro N hN
    by_cases hc : c N = 0
    · rw [hc]; simp; positivity
    by_contra hcon
    apply hlow N (c N) K hN hc _ (hK N)
    have e : c N ^ 2 * N = (|c N| * Real.sqrt N) ^ 2 := by
      rw [mul_pow, sq_abs, Real.sq_sqrt (Nat.cast_nonneg N)]
    rw [e, not_le] at hcon
    have := lt_of_pow_lt_pow_left₀ 2 (by positivity) hcon
    rw [div_lt_iff₀ hδ] at this
    linarith
  · intro h ε hε
    obtain ⟨D, hD0, hD⟩ := up h
    have hK0 : 0 < Real.sqrt (D / ε) + 1 := by positivity
    refine ⟨Real.sqrt (D / ε) + 1, fun N => ?_⟩
    set K := Real.sqrt (D / ε) + 1 with hK
    have hDK : D / K ^ 2 ≤ ε := by
      have h1 : D / ε ≤ K ^ 2 := by
        rw [hK, ← Real.sq_sqrt (show 0 ≤ D / ε by positivity)]
        have := Real.sqrt_nonneg (D / ε)
        rw [Real.sqrt_sq this]
        gcongr; linarith
      rw [div_le_iff₀ (by positivity)]
      rw [div_le_iff₀ hε] at h1
      linarith
    obtain ⟨iaa, eaa⟩ := tr_sq hZ hY hZ2 hY2 N
    have hnn (ω : Ω) : 0 ≤ c N ^ 2 / K ^ 2 * (wigner Z Y N ω * wigner Z Y N ω).trace := by
      rw [← sum_sq_roots _ (wig_symm Z Y N ω)]
      refine mul_nonneg (by positivity) (Multiset.sum_nonneg ?_)
      intro x hx
      obtain ⟨y, _, rfl⟩ := Multiset.mem_map.1 hx
      positivity
    calc _ ≤ ∫⁻ ω, ENNReal.ofReal
          (c N ^ 2 / K ^ 2 * (wigner Z Y N ω * wigner Z Y N ω).trace) ∂P := by
          refine lintegral_mono fun ω => ?_
          rw [← ENNReal.ofReal_natCast]
          apply ENNReal.ofReal_le_ofReal
          have := card_le (c N • wigner Z Y N ω) (by rw [Matrix.transpose_smul, wig_symm]) hK0
          rw [smul_tr] at this
          unfold eigs
          rw [div_mul_eq_mul_div]; exact this
      _ = ENNReal.ofReal (∫ ω, c N ^ 2 / K ^ 2 *
            (wigner Z Y N ω * wigner Z Y N ω).trace ∂P) :=
          (ofReal_integral_eq_lintegral_ofReal (iaa.const_mul _)
            (Filter.Eventually.of_forall hnn)).symm
      _ ≤ _ := by
          apply ENNReal.ofReal_le_ofReal
          rw [integral_const_mul, eaa, div_mul_eq_mul_div]
          calc _ ≤ D * N / K ^ 2 := div_le_div_of_nonneg_right (hD N) (by positivity)
            _ = D / K ^ 2 * N := by ring
            _ ≤ _ := by gcongr
