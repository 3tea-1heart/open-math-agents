import OMAStatements.S_mo_514424

namespace OMA.P_mo_514424
open MO514424 MO514424Hex Set

lemma affine_bary (t : Fin 3 → P) (p : P) (i : Fin 3) :
    bary t p i = intercept t i + gradientX t i * p.1 + gradientY t i * p.2 := by
  fin_cases i <;> simp [intercept, gradientX, gradientY, bary, orient, div_eq_mul_inv] <;> ring

lemma bary_sum (t : Fin 3 → P) (h : orient (t 0) (t 1) (t 2) ≠ 0) (p : P) :
    ∑ i, bary t p i = 1 := by
  simp [Fin.sum_univ_three, bary]
  field_simp
  simp [orient]
  ring

lemma bary_reconstruct (t : Fin 3 → P) (h : orient (t 0) (t 1) (t 2) ≠ 0) (p : P) :
    ∑ i, bary t p i • t i = p := by
  apply Prod.ext <;> simp [Fin.sum_univ_three, bary] <;> field_simp <;> simp [orient] <;> ring

lemma bary_vertex (t : Fin 3 → P) (h : orient (t 0) (t 1) (t 2) ≠ 0) (i j : Fin 3) :
    bary t (t j) i = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> simp [bary, h] <;> (try field_simp) <;> unfold orient <;> ring

lemma hull_nonneg {S : Set P} {t : Fin 3 → P} {i : Fin 3} {p : P} (H : ∀ q ∈ S, 0 ≤ bary t q i)
    (hp : p ∈ convexHull ℝ S) : 0 ≤ bary t p i := by
  refine convexHull_min H (fun x hx y hy u v hu hv huv => ?_) hp
  have : bary t (u • x + v • y) i = u * bary t x i + v * bary t y i := by
    simp [affine_bary t _ i]
    linear_combination -intercept t i * huv
  exact (add_nonneg (mul_nonneg hu hx) (mul_nonneg hv hy)).trans this.ge

lemma sum_eq_eval {ι : Type*} (F : Finset ι) (T : ι → Fin 3 → P) (p : P) :
    sumSteiner F T p = (3/2 : ℝ) * (moments F T).eval p := by
  simp only [sumSteiner, moments, Moments.eval, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [steiner, affine_bary, Fin.sum_univ_three]
  ring

lemma moment_unique (A B : Moments) (h : ∀ p, A.eval p = B.eval p) : A = B := by
  have H (x y) := h (x,y)
  cases A; cases B
  simp [Moments.eval] at H
  congr <;> linarith [H 0 0, H 1 0, H (-1) 0, H 0 1, H 0 (-1), H 1 1]

noncomputable def hex (e k : ℝ) (j : Fin 6) : P :=
  (e*![1,1/2,-1/2,-1,-1/2,1/2] j, k*![0,1,1,0,-1,-1] j)
def idx : Fin 4 → Fin 3 → Fin 6 := ![![1,3,5],![5,0,1],![1,2,3],![3,4,5]]
noncomputable def tri (e k : ℝ) (i : Fin 4) : Fin 3 → P := hex e k ∘ idx i
noncomputable def weights (x y : ℝ) : Fin 4 → Fin 3 → ℝ :=
  ![![(x+1)/3+y/2,(1-2*x)/3,(x+1)/3-y/2],
    ![1-x-y/2,2*x-1,1-x+y/2],
    ![x+1-y/2,3*y/2-x-1,1-y],
    ![1+y,-3*y/2-x-1,x+1+y/2]]

lemma tri_weights (e k : ℝ) (he : e ≠ 0) (hk : k ≠ 0) (p : P) (i : Fin 4) (j : Fin 3) :
    bary (tri e k i) p j = weights (p.1/e) (p.2/k) i j := by
  fin_cases i <;> fin_cases j <;> simp [bary, orient, tri, idx, hex, weights] <;>
    field_simp <;> ring

lemma hex_norm (e k : ℝ) (he2 : e^2=1) (hk2 : k^2=3/4) (j : Fin 6) :
    (hex e k j).1^2+(hex e k j).2^2=1 := by
  fin_cases j <;> simp [hex, mul_pow, he2, hk2] <;> norm_num

lemma tri_delaunay (e k : ℝ) (he : e ≠ 0) (hk : k ≠ 0) (he2 : e^2=1) (hk2 : k^2=3/4) :
    IsDelaunay (range (hex e k)) (tri e k) := by
  have hn (i : Fin 4) : orient (tri e k i 0) (tri e k i 1) (tri e k i 2) ≠ 0 := fun h => by
    have := tri_weights e k he hk 0 i 0
    simp [bary, h] at this
    fin_cases i <;> norm_num [weights] at this
  have hV : (⋃ i, range (tri e k i)) = range (hex e k) := by
    refine Subset.antisymm (iUnion_subset fun i => range_comp_subset_range _ _) ?_
    rintro _ ⟨n,rfl⟩
    obtain ⟨i,j,h⟩ : ∃ i j, idx i j = n := by revert n; decide
    exact mem_iUnion.2 ⟨i,j,congrArg _ h⟩
  refine ⟨hV, Subset.antisymm (iUnion_subset fun i => convexHull_mono (range_comp_subset_range _ _)) fun p hp => ?_,
    fun i j _ => Subset.antisymm (fun p hp => ?_) ((convexHull ℝ).monotone.map_inf_le _ _), hn,
    fun i => ⟨0,1,one_pos,fun j => by simp; exact hex_norm e k he2 hk2 _,
      by rintro _ ⟨j,rfl⟩; simp; exact (hex_norm e k he2 hk2 j).ge⟩⟩
  · have H (i : Fin 4) (j : Fin 3) (hi : i ≠ 0) (hj : j ≠ 1) : 0 ≤ weights (p.1/e) (p.2/k) i j := by
      rw [← tri_weights e k he hk]
      refine hull_nonneg ?_ hp
      rintro q ⟨n,rfl⟩
      rw [tri_weights e k he hk]
      fin_cases i <;> fin_cases j <;> simp at hi hj <;> fin_cases n <;> norm_num [weights, hex, he, hk, neg_div]
    obtain ⟨i,h⟩ : ∃ i, ∀ j, 0 ≤ weights (p.1/e) (p.2/k) i j := by
      by_cases h : ∃ i ≠ 0, 0 ≤ weights (p.1/e) (p.2/k) i 1
      · obtain ⟨i,hi,h⟩ := h
        exact ⟨i, fun j => if hj : j = 1 then hj ▸ h else H i j hi hj⟩
      · push Not at h
        refine ⟨0, fun j => ?_⟩
        have := h 1 (by decide)
        have := h 2 (by decide)
        have := h 3 (by decide)
        fin_cases j <;> simp [weights] at * <;> linarith
    simp_rw [← tri_weights e k he hk] at h
    exact mem_iUnion.2 ⟨i, mem_convexHull_of_exists_fintype _ _ h (bary_sum _ (hn i) p) mem_range_self (bary_reconstruct _ (hn i) p)⟩
  · have A (m : Fin 4) (hm : p ∈ convexHull ℝ (range (tri e k m))) (z : Fin 3) : 0 ≤ bary (tri e k m) p z := by
      refine hull_nonneg ?_ hm
      rintro q ⟨w,rfl⟩
      rw [bary_vertex _ (hn m)]
      split_ifs <;> norm_num
    rw [← bary_reconstruct _ (hn i) p, ← Finset.centerMass_eq_of_sum_1 _ _ (bary_sum _ (hn i) p), ← Finset.centerMass_filter_ne_zero]
    refine Finset.centerMass_mem_convexHull _ (fun z _ => A i hp.1 z) (by rw [Finset.sum_filter_ne_zero, bary_sum _ (hn i)]; norm_num)
      fun z hz => ⟨mem_range_self z, ?_⟩
    by_cases H : ∃ w, idx j w = idx i z
    · obtain ⟨w,hw⟩ := H
      exact ⟨w, congrArg _ hw⟩
    · refine absurd ?_ (Finset.mem_filter.1 hz).2
      have hi := A i hp.1
      have hj := A j hp.2
      simp only [tri_weights e k he hk] at hi hj ⊢
      fin_cases i <;> fin_cases j <;> fin_cases z <;> simp [idx, Fin.exists_fin_succ] at H <;>
        simp [weights, Fin.forall_fin_succ] at hi hj ⊢ <;> casesm* _ ∧ _ <;> linarith

lemma tri_sum (e k : ℝ) (he : e ≠ 0) (hk : k ≠ 0) (he2 : e^2=1) (hk2 : k^2=3/4) (p : P) :
    sumSteiner Finset.univ (tri e k) p = 16*(p.1^2+p.2^2)+8 := by
  simp [sumSteiner, Fin.sum_univ_four, steiner, tri_weights e k he hk, weights]
  ring_nf
  simp [he2, hk2]
  ring

end OMA.P_mo_514424

open MO514424 Set OMA.P_mo_514424 in
theorem OMA.solution : type_of% @OMA.S_mo_514424.main := by
  refine ⟨fun t h => ⟨⟨3/2 * ∑ i, gradientX t i ^ 2, 3 * ∑ i, gradientX t i * gradientY t i,
    3/2 * ∑ i, gradientY t i ^ 2, fun v hv => ?_, fun p => ?_⟩,
    fun i => by fin_cases i <;> simp [steiner, bary_vertex t h], fun f ⟨a,b,c,_,hf⟩ hz => funext fun p => ?_⟩,
    fun m n T U => ⟨fun h => moment_unique _ _ fun p => by simpa [sum_eq_eval] using h p,
    fun h p => by simp [sum_eq_eval, h]⟩, ?_⟩
  · have : 0 < ∑ i, (gradientX t i * v.1 + gradientY t i * v.2)^2 := by
      refine Finset.sum_pos' (fun i _ => sq_nonneg _) ?_
      by_contra! hn
      apply hv
      have e : bary t v = bary t 0 := funext fun i => by
        simp [affine_bary t _ i]
        linear_combination (sq_nonpos_iff _).1 (hn i (Finset.mem_univ i))
      rw [← bary_reconstruct t h v, e]
      exact bary_reconstruct t h _
    simp [quad, Fin.sum_univ_three] at this ⊢
    linarith
  · have b (i : Fin 3) : bary t p i = 1/3 + gradientX t i * (p.1 - (centroid t).1) +
        gradientY t i * (p.2 - (centroid t).2) := by
      have : bary t (centroid t) i = 1/3 := by
        fin_cases i <;> simp [bary, centroid] <;> field_simp <;> simp [orient] <;> ring
      rw [← this, affine_bary, affine_bary t (centroid t)]
      ring
    have hs := bary_sum t h p
    simp only [steiner, quad, Fin.sum_univ_three, b] at hs ⊢
    linear_combination hs
  · have e : p - centroid t = ∑ i, bary t p i • (t i - centroid t) := by
      simp [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, bary_reconstruct t h, bary_sum t h]
    have hs := bary_sum t h p
    rw [hf, show (p.1 - (centroid t).1, p.2 - (centroid t).2) = _ from e]
    simp [Fin.forall_fin_succ, hf, quad, centroid] at hz
    obtain ⟨h0,h1,h2⟩ := hz
    unfold steiner
    generalize bary t p = l at hs ⊢
    simp [quad, centroid, Fin.sum_univ_three] at hs ⊢
    linear_combination (l 0-l 1)*(l 0-l 2)*h0 + (l 1-l 0)*(l 1-l 2)*h1 + (l 2-l 0)*(l 2-l 1)*h2 -
      (l 0+l 1+l 2+1)/2*hs
  obtain ⟨k,hk2⟩ : ∃ k : ℝ, k^2 = 3/4 := ⟨Real.sqrt 3 / 2, by rw [div_pow, Real.sq_sqrt] <;> norm_num⟩
  have hk : k ≠ 0 := by rintro rfl; norm_num at hk2
  have hs : hex (-1) k = hex 1 k ∘ (3 - ·) := by
    funext n; fin_cases n <;> simp [hex] <;> norm_num
  have inj : Function.Injective (hex 1 k) := fun i j h => by
    simp [hex, hk] at h
    revert h
    fin_cases i <;> fin_cases j <;> norm_num
  have S := tri_sum 1 k one_ne_zero hk (one_pow 2) hk2
  have hU := tri_delaunay (-1) k (by norm_num) hk neg_one_sq hk2
  rw [hs, Function.Surjective.range_comp (by decide)] at hU
  refine ⟨hex 1 k, tri 1 k, tri (-1) k, inj, tri_delaunay 1 k one_ne_zero hk (one_pow 2) hk2, hU,
    fun hh => ?_, fun p => ⟨S p, (S p).trans (tri_sum (-1) k (by norm_num) hk neg_one_sq hk2 p).symm⟩, fun r => ?_⟩
  · obtain ⟨i,hi⟩ : range (tri 1 k 0) ∈ range (fun i => range (tri (-1) k i)) := hh ▸ mem_range_self 0
    obtain ⟨z,hz⟩ := (by decide : ∀ i, ∃ z, ∀ w, idx 0 z ≠ 3 - idx i w) i
    obtain ⟨w,hw⟩ := hi.ge (mem_range_self z)
    exact hz w (inj (hw.symm.trans (congrFun hs _)))
  · simp_rw [S, hex_norm 1 k (one_pow 2) hk2]
    norm_num
