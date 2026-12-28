import OMAReductions.R_arxiv_2503_01665_R1

/-!
Proof of H1 for arXiv:2503.01665 (R1): Universal Rado-Hall upper bound for generic k-volume rigidity.
Credit: @bigdegenenergy
-/

namespace OMA.R_arxiv_2503_01665_R1_H1

private lemma exists_rows {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) {r : ℕ}
    (hr : A.rank = r) : ∃ f : Fin r → m, LinearIndependent ℝ (A.row ∘ f) := by
  subst hr
  rw [A.rank_eq_finrank_span_row]
  obtain ⟨g, hg, -, hli⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ (Set.range A.row)
  choose f hf using hg
  exact ⟨f, (funext hf : A.row ∘ f = g) ▸ hli⟩

private lemma exists_det_ne_zero {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    ∃ (f : Fin A.rank → m) (g : Fin A.rank → n), f.Injective ∧ (A.submatrix f g).det ≠ 0 := by
  obtain ⟨f, hf⟩ := exists_rows A rfl
  obtain ⟨g, hg⟩ := exists_rows (A.submatrix f id).transpose (r := A.rank) (by
    rw [Matrix.rank_transpose,
      (show LinearIndependent ℝ (A.submatrix f id).row from hf).rank_matrix, Fintype.card_fin])
  refine ⟨f, g, hf.injective.of_comp, ?_⟩
  rw [← Matrix.nonsingular_iff_det_ne_zero, ← Matrix.linearIndependent_col_iff]
  exact hg

private lemma exists_of_det_mul_ne_zero {r : ℕ} {e : Type*} [Fintype e]
    (A : Matrix (Fin r) e ℝ) (B : Matrix e (Fin r) ℝ) (h : (A * B).det ≠ 0) :
    ∃ f : Fin r → e, (∀ i, A i (f i) ≠ 0) ∧ (B.submatrix f id).det ≠ 0 := by
  classical
  have hAB : (A * B : Fin r → Fin r → ℝ) = fun i => ∑ x, A i x • B x :=
    funext fun i => by ext j; simp [Matrix.mul_apply]
  change Matrix.detRowAlternating.toMultilinearMap (A * B : Fin r → Fin r → ℝ) ≠ 0 at h
  rw [hAB, MultilinearMap.map_sum] at h
  obtain ⟨f, -, hf⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [MultilinearMap.map_smul_univ, smul_ne_zero_iff, Finset.prod_ne_zero_iff] at hf
  exact ⟨f, fun i => hf.1 i (Finset.mem_univ i), hf.2⟩

private lemma pair_sum {n d : ℕ} (p : Fin n → Fin d → ℝ) {u v : Fin n} (h : u ≠ v) :
    (∑ a ∈ ({u, v} : Finset (Fin n)), ∑ b ∈ ({u, v} : Finset (Fin n)),
      if a < b then ∑ j, (p a j - p b j) ^ 2 else 0) = ∑ j, (p u j - p v j) ^ 2 := by
  rcases h.lt_or_gt with h' | h' <;> simp [Finset.sum_pair h, h', h'.not_gt, sub_sq_comm]

end OMA.R_arxiv_2503_01665_R1_H1

open OMA.R_arxiv_2503_01665_R1_H1 in
theorem OMA.solution : OMA.R_arxiv_2503_01665_R1.H1 := by
  intro d k n _ _ _ _ X _ hdown _ _
    squaredDistance squaredEdgeLength cayleyMenger genericRank edges faces independentMatchingRank
  refine csSup_le ⟨_, 0, rfl⟩ ?_
  rintro _ ⟨p, rfl⟩
  let Fcm : Finset (Fin n) → (Finset (Fin n) → ℝ) → ℝ := fun f x =>
    Matrix.det (Matrix.of (fun
      | none, none => 0
      | none, some _ => 1
      | some _, none => 1
      | some u, some v => if u.val = v.val then 0 else x {u.val, v.val} :
      Option ↥f → Option ↥f → ℝ))
  have hFcm_eq : ∀ q f, cayleyMenger q f = Fcm f (squaredEdgeLength q) := fun q f => by
    dsimp only [cayleyMenger, Fcm]
    congr 1
    ext (_ | u) (_ | v) <;> try rfl
    dsimp only [Matrix.of_apply]
    split_ifs with h
    · simp [squaredDistance, h]
    · exact (pair_sum q h).symm
  have hFcm : ∀ f, Differentiable ℝ (Fcm f) := fun f => by
    refine ContDiff.differentiable (n := 1) ?_ one_ne_zero
    simp_rw [Fcm, Matrix.det_apply']
    refine .sum fun σ _ => .mul contDiff_const (contDiff_prod fun i _ => ?_)
    rcases σ i with _ | u <;> rcases i with _ | v <;> dsimp only [Matrix.of_apply] <;> (try split_ifs) <;> fun_prop
  have hE : ∀ s, Differentiable ℝ (squaredEdgeLength · s) := fun s => by
    refine .fun_sum fun u _ => .fun_sum fun v _ => ?_
    dsimp only [squaredDistance]
    split_ifs <;> fun_prop
  let M : Matrix ↥faces (Finset (Fin n)) ℝ := fun f s =>
    fderiv ℝ (Fcm f.val) (squaredEdgeLength p) (Pi.single s 1)
  let J : Matrix (Finset (Fin n)) (Fin n × Fin d) ℝ := fun s c =>
    fderiv ℝ (squaredEdgeLength · s) p (Pi.single c.1 (Pi.single c.2 1))
  refine (congrArg Matrix.rank (show _ = M * J by
    ext f c
    rw [Matrix.mul_apply]
    simp only [hFcm_eq, M, J]
    rw [fderiv_fun_comp p (hFcm _ _) (differentiable_pi.2 hE p), fderiv_pi fun s => hE s p,
      ContinuousLinearMap.comp_apply]
    conv_lhs => rw [pi_eq_sum_univ' (ContinuousLinearMap.pi _ _)]
    simp [mul_comm])).trans_le ?_
  have hM : ∀ f s, M f s ≠ 0 → s ⊆ f.val ∧ s.card = 2 := fun f s h => by
    by_contra hs
    have ht : ∀ t : ℝ, Fcm f.val (squaredEdgeLength p + t • Pi.single s 1) =
        Fcm f.val (squaredEdgeLength p) := fun t => by
      dsimp only [Fcm]
      congr 1
      ext (_ | u) (_ | v) <;> try rfl
      dsimp only [Matrix.of_apply]
      split_ifs with huv
      · rfl
      have : {u.val, v.val} ≠ s := fun e =>
        hs (e ▸ ⟨by simp [Finset.insert_subset_iff], Finset.card_pair huv⟩)
      simp [this]
    refine h ((hFcm _ _).lineDeriv_eq_fderiv.symm.trans ?_)
    rw [lineDeriv, funext ht, deriv_const]
  obtain ⟨g, c, hg, hdet⟩ := exists_det_ne_zero (M * J)
  rw [Matrix.submatrix_mul M J g id c Function.bijective_id] at hdet
  obtain ⟨f, hfM, hfJ⟩ := exists_of_det_mul_ne_zero _ _ hdet
  have hf : f.Injective := .of_comp (f := fun s j => J s (c j))
    (Matrix.linearIndependent_rows_of_det_ne_zero hfJ).injective
  have hsub := fun i => hM _ _ (hfM i)
  let chosen := Finset.univ.image f
  have hcard : chosen.card = (M * J).rank := by
    rw [Finset.card_image_of_injective _ hf, Finset.card_fin]
  have hle : ∀ q, Matrix.rank (fun (row : ↥chosen) (col : Fin n × Fin d) =>
      fderiv ℝ (squaredEdgeLength · row.val) q (Pi.single col.1 (Pi.single col.2 1))) ≤
      (M * J).rank :=
    fun q => (Matrix.rank_le_card_height _).trans_eq ((Fintype.card_coe _).trans hcard)
  have hi : ∀ e : ↥chosen, ∃ i, f i = e.val := fun e => by simpa using Finset.mem_image.1 e.2
  choose i hi using hi
  refine le_csSup ⟨edges.card, fun m ⟨s, hs, h, _⟩ => h ▸ Finset.card_le_card hs⟩
    ⟨chosen, Finset.image_subset_iff.2 fun j _ => Finset.mem_filter.2
        ⟨hdown _ (Finset.mem_filter.1 (g j).2).1 _ (hsub j).1, (hsub j).2⟩, hcard, ?_,
      g ∘ i, hg.comp fun a b h => Subtype.ext (by rw [← hi a, ← hi b, h]),
      fun e => hi e ▸ (hsub (i e)).1⟩
  refine le_antisymm (csSup_le ⟨_, p, rfl⟩ (Set.forall_mem_range.2 hle))
    (le_csSup_of_le ⟨_, Set.forall_mem_range.2 hle⟩ ⟨p, rfl⟩ (le_trans ?_
      (Matrix.rank_submatrix_le (fun (row : ↥chosen) col => J row.val col)
        (fun j => ⟨f j, Finset.mem_image_of_mem f (Finset.mem_univ j)⟩) c)))
  exact ((Matrix.rank_of_det_ne_zero hfJ).trans (Fintype.card_fin _)).ge
