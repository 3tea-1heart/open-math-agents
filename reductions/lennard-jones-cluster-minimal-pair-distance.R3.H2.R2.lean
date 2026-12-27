import OMAReductions.R_lennard_jones_cluster_minimal_pair_distance_R3

-- Reduction lennard-jones-cluster-minimal-pair-distance.R3.H2.R2 of step lennard-jones-cluster-minimal-pair-distance.R3.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_lennard_jones_cluster_minimal_pair_distance_R3_H2_R2

/-!
## Strict binding of two fragments and axial pressure at a shortest bond

Fix q > 0 and write V(r) = q/r⁶ − 1/r¹². Its maximum q²/4 occurs at
R⁶ = 2/q. We prove the following comparison in Euclidean three-space.

Given any two nonempty finite fragments with at least four points in
total, there is an injective configuration with total V strictly greater
than the sum of the two internal V totals plus q²/2. The shapes of the
two fragments may be chosen independently, even with coincident points
between fragments.

First contract both fragments if necessary, stopping when the smallest
internal distance reaches R. This preserves or increases each internal
contribution. For a relative translation z, the cross distances are
distances from z to a finite collection of difference vectors. Two
distinct vectors are now within 2R of each other. Among the nonisolated
centers choose one farthest from a fixed nonisolated center. Its sphere
of radius R contains an exposed point and a point within R of another
center. Continuity of the minimum of the other distances gives a point
with two contacts and all other distances at least R. At least one
further cross term is strictly positive.

At a maximum of B²/A the total V for q = 2A/B cannot increase, by
completing the square. Thus every partition passes the strict comparison
above. In particular each individual site contributes strictly more
than q²/2, improving the q²/4 condition in the parent step.

The remaining estimates concern the force along a unit bond. H1 asks
for a bound of 1/10 on the positive tail beyond radius three, including
the boundary. H2 asks for one oriented contact with near contribution
at most 9/10 under the fragment and bounded displacement tests. Both
estimates are open. Force balance would require a combined contribution
of 2−q > 1 from all the other sites.

The site summation adapts the endpoint test in the parent reduction
by @drdedge. Source for the separation question: Kiessling and Wales,
https://arxiv.org/abs/2511.15008.
-/

open Finset Metric
open OMA.R_lennard_jones_cluster_minimal_pair_distance_R3 (pair_sum)
open scoped RealInnerProductSpace

/-- Move a signed radial distance from one point toward another. -/
lemma radial {a b : (EuclideanSpace ℝ (Fin 3))} (ne : a ≠ b) (r : ℝ) :
    ∃ z, dist z a = |r| ∧ dist z b = |r - dist a b| := by
  have h : 0 < ‖b-a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr ne.symm)
  let t := r/‖b-a‖
  refine ⟨a + t • (b-a),?_,?_⟩
  · rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs]
    unfold t
    rw [abs_div,abs_of_pos h,div_mul_cancel₀ _ h.ne']
  · have e : a+t • (b-a)-b = (t-1) • (b-a) := by rw [sub_smul,one_smul];abel
    rw [dist_eq_norm,e,norm_smul,Real.norm_eq_abs,dist_comm a b,dist_eq_norm,
      ←abs_of_pos h,←abs_mul,abs_of_pos h]
    unfold t
    rw [sub_mul,div_mul_cancel₀ _ h.ne',one_mul]

/-- Touch two centers at radius R and avoid every open ball of that radius. -/
lemma two_contacts {ι : Type*} (s : Finset ι) (x : ι → (EuclideanSpace ℝ (Fin 3))) {R : ℝ} (hr : 0 < R)
    (pair : ∃ a ∈ s, ∃ b ∈ s, x a ≠ x b ∧ dist (x a) (x b) ≤ 2*R) :
    ∃ z : (EuclideanSpace ℝ (Fin 3)), (∀ i ∈ s, R ≤ dist z (x i)) ∧
      ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ dist z (x i) = R ∧ dist z (x j) = R := by
  classical
  obtain ⟨a,ha,b,hb,ne,close⟩ := pair
  let T := s.filter fun i => ∃ j ∈ s, x i ≠ x j ∧ dist (x i) (x j) ≤ 2*R
  have bt : b ∈ T := mem_filter.mpr ⟨hb,a,ha,ne.symm,by rwa [dist_comm]⟩
  obtain ⟨i,hi,far⟩ := exists_max_image T (fun i => dist (x i) (x a)) ⟨b,bt⟩
  have dif : x i ≠ x a := dist_pos.mp ((dist_pos.mpr ne.symm).trans_le (far _ bt))
  obtain ⟨si,j,sj,dij,hij⟩ := mem_filter.mp hi
  have ji : j ∈ s.erase i := mem_erase.mpr ⟨fun e => dij (congrArg x e.symm),sj⟩
  have nz : (s.erase i).Nonempty := ⟨j,ji⟩
  obtain ⟨u,ui,uj⟩ := radial dij R
  obtain ⟨v,vi,va⟩ := radial dif (-R)
  rw [abs_of_pos hr] at ui
  rw [abs_neg,abs_of_pos hr] at vi
  have dc : 0 ≤ dist (x i) (x a) := dist_nonneg
  rw [abs_of_nonpos (by linarith : -R-dist (x i) (x a) ≤ 0)] at va
  let f (z : (EuclideanSpace ℝ (Fin 3))) := (s.erase i).inf' nz (fun k => dist z (x k))
  have fc : Continuous f := by
    unfold f
    exact Continuous.finset_inf'_apply nz (fun k _ => continuous_id.dist continuous_const)
  have low : f u ≤ R := by
    apply le_trans (inf'_le (fun k => dist u (x k)) ji)
    rw [uj,abs_le]
    constructor <;> linarith [(dist_nonneg : 0 ≤ dist (x i) (x j))]
  have high : R ≤ f v := by
    apply (le_inf'_iff nz _).mpr
    intro k hk
    by_cases same : x k = x i
    · rw [same,vi]
    by_cases near : dist (x k) (x i) ≤ 2*R
    · have kt : k ∈ T := mem_filter.mpr ⟨(mem_erase.mp hk).2,i,si,same,near⟩
      have e : dist (x k) (x a) ≤ dist (x i) (x a) := far k kt
      linarith [dist_triangle v (x k) (x a)]
    · linarith [dist_triangle (x k) v (x i),dist_comm (x k) v]
  have rk : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 3)) :=
    Module.one_lt_rank_of_one_lt_finrank (by simp [finrank_euclideanSpace])
  obtain ⟨z,hz,w⟩ := (isPreconnected_sphere rk (x i) R).intermediate_value
    (mem_sphere.mpr ui) (mem_sphere.mpr vi) fc.continuousOn (Set.mem_Icc.mpr ⟨low,high⟩)
  obtain ⟨k,hk,ek⟩ := exists_mem_eq_inf' nz (fun k => dist z (x k))
  refine ⟨z,?_,i,si,k,(mem_erase.mp hk).2,(mem_erase.mp hk).1.symm,
    mem_sphere.mp hz,ek.symm.trans w⟩
  intro l hl
  by_cases e : l = i
  · rw [e,mem_sphere.mp hz]
  · exact w.ge.trans (inf'_le (fun k => dist z (x k)) (mem_erase.mpr ⟨e,hl⟩))

/-- The optimum radius exists at any positive q. -/
lemma radius {q : ℝ} (hq : 0 < q) : ∃ R : ℝ, 0 < R ∧ R^6 = 2/q :=
  ⟨(2/q)^((↑(6:ℕ) : ℝ)⁻¹),by positivity,
    Real.rpow_inv_natCast_pow (by positivity) (by decide)⟩

/-- An optimal bond contributes a quarter of q squared. -/
lemma contact_value {q R : ℝ} (hq : 0 < q) (hr : R^6 = 2/q) :
    q*(R^6)⁻¹-(R^12)⁻¹=q^2/4 := by
  rw [show R^12=(R^6)^2 by ring,hr]
  field_simp
  ring

/-- Every finite distance at or beyond the optimum gives a positive contribution. -/
lemma contact_pos {q R r : ℝ} (hq : 0 < q) (pos : 0 < R) (hr : R^6 = 2/q)
    (far : R ≤ r) : 0 < q*(r^6)⁻¹-(r^12)⁻¹ := by
  have h := pow_le_pow_left₀ pos.le far 6
  rw [hr,div_le_iff₀ hq] at h
  have pr := pos.trans_le far
  rw [show r^12=(r^6)^2 by ring]
  field_simp
  nlinarith

/-- Two contacts and a third positive term give a strict gain. -/
lemma two_bonds {ι : Type*} (s : Finset ι) (size : 2 < s.card)
    (x : ι → (EuclideanSpace ℝ (Fin 3))) {q R : ℝ} (hq : 0 < q) (pos : 0 < R) (hr : R^6=2/q)
    (pair : ∃ a ∈ s, ∃ b ∈ s, x a ≠ x b ∧ dist (x a) (x b) ≤ 2*R) :
    ∃ z : (EuclideanSpace ℝ (Fin 3)), (∀ i ∈ s, R ≤ dist z (x i)) ∧
      q^2/2 < ∑ i ∈ s, (q*(dist z (x i)^6)⁻¹-(dist z (x i)^12)⁻¹) := by
  classical
  obtain ⟨z,h,i,hi,j,hj,ne,zi,zj⟩ := two_contacts s x pos pair
  let V (i : ι) := q*(dist z (x i)^6)⁻¹-(dist z (x i)^12)⁻¹
  have sub : ({i,j} : Finset ι) ⊆ s := by
    intro k hk
    simp at hk
    rcases hk with rfl|rfl <;> assumption
  have rest : (s \ {i,j}).Nonempty := by
    apply card_pos.mp
    rw [card_sdiff_of_subset sub]
    simp [ne,size]
  have gain : 0 < ∑ a ∈ s \ {i,j}, V a :=
    Finset.sum_pos (fun k hk => contact_pos hq pos hr (h _ (mem_sdiff.mp hk).1)) rest
  have exact_two : ∑ a ∈ ({i,j} : Finset ι), V a = q^2/2 := by
    rw [sum_pair ne]
    unfold V
    rw [zi,zj,contact_value hq hr]
    ring
  refine ⟨z,h,?_⟩
  change q^2/2 < ∑ a ∈ s, V a
  rw [←sum_sdiff sub,exact_two]
  linarith

/-- Express the ordered-index sum as a single sum on the strict upper triangle. -/
lemma pairs {N : ℕ} (f : Fin N → Fin N → ℝ) :
    (∑ a, ∑ b ∈ Ioi a, f a b) =
      ∑ p ∈ univ.filter (fun p : Fin N × Fin N => p.1 < p.2), f p.1 p.2 := by
  rw [sum_filter,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  have hi : Ioi i = univ.filter fun j => i < j := by ext; simp
  rw [hi,sum_filter]

/-- Cross distances are distances to difference vectors in translation space. -/
lemma translated {N : ℕ} (x : Fin N → (EuclideanSpace ℝ (Fin 3))) (c : Fin N → Bool) (z : (EuclideanSpace ℝ (Fin 3))) (i j : Fin N) :
    let w := fun a => if c a then z+x a else x a
    let d := if c i then x j-x i else x i-x j
    dist (w i) (w j) = if c i ≠ c j then dist z d else dist (x i) (x j) := by
  intro w d
  unfold w d
  cases h : c i <;> cases k : c j <;> simp [dist_eq_norm]
  · rw [←norm_neg (x i-(z+x j))];congr 1;abel
  · congr 1;abel

/-- Translate the two fragments using a pair of nearby difference vectors. -/
lemma glue {N : ℕ} (x : Fin N → (EuclideanSpace ℝ (Fin 3))) (c : Fin N → Bool)
    (inside : ∀ i j, i ≠ j → c i = c j → x i ≠ x j)
    {q R : ℝ} (hq : 0 < q) (pos : 0 < R) (hr : R^6=2/q) :
    let P := univ.filter (fun p : Fin N × Fin N => p.1 < p.2)
    let S := P.filter (fun p => c p.1 ≠ c p.2)
    let d := fun p : Fin N × Fin N => if c p.1 then x p.2-x p.1 else x p.1-x p.2
    let V := fun r : ℝ => q*(r^6)⁻¹ - (r^12)⁻¹
    2 < S.card →
    (∃ a ∈ S, ∃ b ∈ S, d a ≠ d b ∧ dist (d a) (d b) ≤ 2*R) →
    ∃ w : Fin N → (EuclideanSpace ℝ (Fin 3)), Function.Injective w ∧
      q^2/2 + (∑ p ∈ P with ¬ c p.1 ≠ c p.2, V (dist (x p.1) (x p.2))) <
        ∑ i, ∑ j ∈ Ioi i, V (dist (w i) (w j)) := by
  intro P S d V size pair
  obtain ⟨z,far,gain⟩ := two_bonds S size d hq pos hr pair
  let w := fun i => if c i then z+x i else x i
  have cross (i j : Fin N) (ne : c i ≠ c j) :
      dist (w i) (w j) = dist z (d (i,j)) := by
    have eq := translated x c z i j
    exact eq.trans (if_pos ne)
  have keep (i j : Fin N) (same : c i = c j) : dist (w i) (w j) = dist (x i) (x j) :=
    (translated x c z i j).trans (if_neg (not_not.mpr same))
  have fresh (i j : Fin N) (lt : i < j) : w i ≠ w j := by
    apply dist_pos.mp
    by_cases h : c i = c j
    · rw [keep i j h]
      exact dist_pos.mpr (inside i j lt.ne h)
    · rw [cross i j h]
      exact pos.trans_le (far (i,j) (mem_filter.mpr
        ⟨mem_filter.mpr ⟨mem_univ _,lt⟩,h⟩))
  refine ⟨w,?_,?_⟩
  · intro i j eq
    rcases lt_trichotomy i j with h|h|h
    · exact (fresh i j h eq).elim
    · exact h
    · exact (fresh j i h eq.symm).elim
  · let F := fun p : Fin N × Fin N => V (dist (w p.1) (w p.2))
    rw [pairs (fun i j => V (dist (w i) (w j)))]
    change _ < ∑ p ∈ P, F p
    rw [←sum_filter_add_sum_filter_not P (fun p => c p.1 ≠ c p.2) F]
    apply add_lt_add_of_lt_of_le
    · have e : ∑ p ∈ S, F p = ∑ p ∈ S, V (dist z (d p)) := by
        apply sum_congr rfl
        intro p hp
        unfold F
        rw [cross p.1 p.2 (mem_filter.mp hp).2]
      exact gain.trans_eq e.symm
    · apply le_of_eq
      apply sum_congr rfl
      intro p hp
      unfold F
      rw [keep p.1 p.2 (not_not.mp (mem_filter.mp hp).2)]

/-- Contraction that stops at or above the optimum can only improve a long bond. -/
lemma bond_mono {q R r t' : ℝ} (_hq : 0 < q) (pos : 0 < R) (hr : R^6=2/q)
    (hl : 0 < t') (hu : t' ≤ 1) (h : t' = 1 ∨ R ≤ t'*r) :
    q*(r^6)⁻¹ - (r^12)⁻¹ ≤ q*((t'*r)^6)⁻¹ - ((t'*r)^12)⁻¹ := by
  rcases h with h|h
  · simp [h]
  have w := pos.trans_le h
  have rp := pos_of_mul_pos_right w hl.le
  have t : t'*r ≤ r := mul_le_of_le_one_left rp.le hu
  have a := one_div_le_one_div_of_le (pow_pos w 6) (pow_le_pow_left₀ w.le t 6)
  have b := one_div_le_one_div_of_le (pow_pos pos 6) (pow_le_pow_left₀ pos.le h 6)
  rw [hr,one_div_div] at b
  simp only [one_div] at a b
  rw [show r^12=(r^6)^2 by ring,show (t'*r)^12=((t'*r)^6)^2 by ring,
    ←inv_pow (r^6) 2,←inv_pow ((t'*r)^6) 2]
  nlinarith only [mul_nonneg (sub_nonneg.mpr a)
    (show 0 ≤ q-((t'*r)^6)⁻¹-(r^6)⁻¹ by linarith)]

/-- Get an internal bond of length at most R without losing any internal score. -/
lemma normalize_parts {N : ℕ} (x : Fin N → (EuclideanSpace ℝ (Fin 3))) (c : Fin N → Bool)
    (inside : ∀ i j, i ≠ j → c i = c j → x i ≠ x j)
    (many : ∃ i j : Fin N, i ≠ j ∧ c i = c j)
    {q R : ℝ} (hq : 0 < q) (pos : 0 < R) (hr : R^6=2/q) :
    let V := fun r : ℝ => q*(r^6)⁻¹ - (r^12)⁻¹
    ∃ u : Fin N → (EuclideanSpace ℝ (Fin 3)),
      (∀ i j, i ≠ j → c i = c j → u i ≠ u j) ∧
      (∀ i j, i ≠ j → c i = c j → V (dist (x i) (x j)) ≤ V (dist (u i) (u j))) ∧
      ∃ i j, i ≠ j ∧ c i = c j ∧ dist (u i) (u j) ≤ R := by
  intro V
  let T := univ.filter fun p : Fin N × Fin N => p.1 ≠ p.2 ∧ c p.1 = c p.2
  obtain ⟨i,j,hij,eq⟩ := many
  have ne : T.Nonempty := ⟨(i,j),mem_filter.mpr ⟨mem_univ _,hij,eq⟩⟩
  obtain ⟨⟨a,b⟩,hab,minimal⟩ := exists_min_image T (fun p => dist (x p.1) (x p.2)) ne
  obtain ⟨nab,eab⟩ := (mem_filter.mp hab).2
  have dab : 0 < dist (x a) (x b) := dist_pos.mpr (inside a b nab eab)
  by_cases d : dist (x a) (x b) ≤ R
  · exact ⟨x,inside,fun _ _ _ _ => le_rfl,a,b,nab,eab,d⟩
  let t := R / dist (x a) (x b)
  have tp : 0 < t := div_pos pos dab
  have tu : t ≤ 1 := (div_le_one dab).mpr (le_of_not_ge d)
  let u := fun k => t • x k
  have scale (i j) : dist (u i) (u j) = t*dist (x i) (x j) := by
    rw [show u i = t • x i from rfl,show u j = t • x j from rfl,
      dist_smul₀,Real.norm_eq_abs,abs_of_pos tp]
  have contact : t*dist (x a) (x b) = R := div_mul_cancel₀ _ dab.ne'
  refine ⟨u,?_,?_,a,b,nab,eab,by rw [scale,contact]⟩
  · intro i j ne same
    exact dist_pos.mp ((mul_pos tp (dist_pos.mpr (inside i j ne same))).trans_eq (scale i j).symm)
  · intro i j ne same
    rw [scale]
    apply bond_mono hq pos hr tp tu
    exact Or.inr (contact.ge.trans (mul_le_mul_of_nonneg_left
      (minimal (i,j) (mem_filter.mpr ⟨mem_univ _,ne,same⟩)) tp.le))

/-- Pair both ends of a short internal bond with the same point of the other fragment. -/
lemma near_centers {N : ℕ} (x : Fin N → (EuclideanSpace ℝ (Fin 3))) (c : Fin N → Bool)
    (inside : ∀ i j, i ≠ j → c i = c j → x i ≠ x j) {R : ℝ} (pos : 0 < R)
    (two : ∃ i j, i ≠ j ∧ c i = c j ∧ dist (x i) (x j) ≤ R)
    (both : ∃ i j, c i ≠ c j) :
    let P := univ.filter (fun p : Fin N × Fin N => p.1 < p.2)
    let S := P.filter (fun p => c p.1 ≠ c p.2)
    let d := fun p : Fin N × Fin N => if c p.1 then x p.2-x p.1 else x p.1-x p.2
    ∃ a ∈ S, ∃ b ∈ S, d a ≠ d b ∧ dist (d a) (d b) ≤ 2*R := by
  intro P S d
  obtain ⟨i,j,ne,eq,le⟩ := two
  obtain ⟨u,v,uv⟩ := both
  obtain ⟨k,hk⟩ : ∃ k, c i ≠ c k := by
    by_cases z : c i = c u
    · exact ⟨v,by rwa [z]⟩
    · exact ⟨u,z⟩
  have h (l : Fin N) (e : c l = c i) :
      ∃ a ∈ S, d a = if c i then x k-x l else x l-x k := by
    have diff : c l ≠ c k := e.symm ▸ hk
    rcases lt_or_gt_of_ne (show l ≠ k from fun r => diff (congrArg c r)) with t|t
    · refine ⟨(l,k),mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,t⟩,diff⟩,?_⟩
      simp [d,e]
    · refine ⟨(k,l),mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,t⟩,diff.symm⟩,?_⟩
      dsimp only [d]
      cases a : c i <;> cases b : c k <;> simp [a,b] at hk ⊢
  obtain ⟨a,ha,ea⟩ := h i rfl
  obtain ⟨b,hb,eb⟩ := h j eq.symm
  have p : dist (d a) (d b) = dist (x i) (x j) := by
    rw [ea,eb]
    split
    · rw [dist_comm (x i) (x j),dist_eq_norm,dist_eq_norm];congr 1;abel
    · rw [dist_eq_norm,dist_eq_norm];congr 1;abel
  refine ⟨a,ha,b,hb,dist_pos.mp ?_,by linarith⟩
  rw [p]
  exact dist_pos.mpr (inside i j ne eq)

/-- Join each vertex but one to an opposite color to get at least N−1 cross pairs. -/
lemma crossing_size {N : ℕ} (hN : 4 ≤ N) (c : Fin N → Bool)
    (both : ∃ i j, c i ≠ c j) :
    let P := univ.filter (fun p : Fin N × Fin N => p.1 < p.2)
    let S := P.filter (fun p => c p.1 ≠ c p.2)
    2 < S.card := by
  intro P S
  obtain ⟨a,b,ne⟩ := both
  let f := fun i : Fin N => if c i = c a then b else a
  let T := univ.erase b
  have diff (i) : c i ≠ c (f i) := by
    unfold f
    split <;> grind
  let g := fun i => if i < f i then (i,f i) else (f i,i)
  have le : T.card ≤ S.card := by
    apply card_le_card_of_injOn g
    · intro i _
      have t : i ≠ f i := fun h => diff i (congrArg c h)
      change g i ∈ S
      rcases lt_or_gt_of_ne t with lt|lt
      · simpa [S,P,g,lt] using diff i
      · simpa [S,P,g,lt.not_gt,lt] using (diff i).symm
    · intro i hi j hj eq
      have ib := (mem_erase.mp hi).1
      have jb := (mem_erase.mp hj).1
      have swap : i = f j → f i = j → i = j := by
        unfold f
        split_ifs <;> grind
      unfold g at eq
      split_ifs at eq <;> simp only [Prod.mk.injEq] at eq <;> grind
  have tc : T.card = N-1 := by simp [T]
  omega

/-- Strict two-bond binding for any two fragments with at least four sites in total. -/
lemma join_parts {N : ℕ} (hn : 4 ≤ N) {q : ℝ} (hq : 0 < q)
    (x : Fin N → (EuclideanSpace ℝ (Fin 3))) (c : Fin N → Bool)
    (inside : ∀ i j, i ≠ j → c i = c j → x i ≠ x j)
    (both : ∃ i j, c i ≠ c j) :
    let P := univ.filter (fun p : Fin N × Fin N => p.1 < p.2)
    let V := fun r : ℝ => q*(r^6)⁻¹ - (r^12)⁻¹
    ∃ w : Fin N → (EuclideanSpace ℝ (Fin 3)), Function.Injective w ∧
      q^2/2 + (∑ p ∈ P with c p.1 = c p.2, V (dist (x p.1) (x p.2))) <
        ∑ i, ∑ j ∈ Ioi i, V (dist (w i) (w j)) := by
  intro P V
  have many : ∃ i j : Fin N, i ≠ j ∧ c i = c j := by
    by_contra! no
    have inj : Function.Injective c := fun i j h => by by_contra ne;exact no i j ne h
    have h := Fintype.card_le_of_injective c inj
    simp at h
    omega
  obtain ⟨R,pos,hr⟩ := radius hq
  obtain ⟨u,interior,inc,edge⟩ := normalize_parts x c inside many hq pos hr
  obtain ⟨w,hw,better⟩ := glue u c interior hq pos hr (crossing_size hn c both)
    (near_centers u c interior pos edge both)
  simp only [not_not] at better
  refine ⟨w,hw,lt_of_le_of_lt (add_le_add_right ?_ _) better⟩
  apply sum_le_sum
  intro p hp
  obtain ⟨h,same⟩ := mem_filter.mp hp
  exact inc p.1 p.2 (ne_of_lt (mem_filter.mp h).2) same

/-- A shape score bound implies a fixed-q interaction bound by completing a square. -/
lemma fixed_bound {N : ℕ} (hN : 2 ≤ N) (w : Fin N → (EuclideanSpace ℝ (Fin 3)))
    (hw : Function.Injective w) {A B q : ℝ} (ha : 0 < A) (hb : 0 < B) (eq : q=2*A/B)
    (score : (∑ a, ∑ b ∈ Ioi a, (dist (w a) (w b)^6)⁻¹)^2 /
        (∑ a, ∑ b ∈ Ioi a, (dist (w a) (w b)^12)⁻¹) ≤ B^2/A) :
    (∑ a, ∑ b ∈ Ioi a, (q*(dist (w a) (w b)^6)⁻¹ - (dist (w a) (w b)^12)⁻¹)) ≤ A := by
  let U := ∑ a, ∑ b ∈ Ioi a, (dist (w a) (w b)^6)⁻¹
  let V := ∑ a, ∑ b ∈ Ioi a, (dist (w a) (w b)^12)⁻¹
  have hv : 0 < V := OMA.R_lennard_jones_cluster_minimal_pair_distance_R3.sum_pos hN w hw 12
  have sc : U^2/V ≤ B^2/A := score
  rw [div_le_div_iff₀ hv ha] at sc
  simp only [sum_sub_distrib,←mul_sum]
  change q*U-V ≤ A
  rw [eq]
  apply sub_le_iff_le_add.mpr
  rw [div_mul_eq_mul_div,div_le_iff₀ hb]
  apply le_of_mul_le_mul_right _ hb
  nlinarith only [sc,mul_nonneg ha.le (sq_nonneg (B-U))]

/-- Separate out a single site to obtain the strict two-bond bound at every site. -/
lemma all_sites {N : ℕ} (hn : 4 ≤ N) (y : Fin N → (EuclideanSpace ℝ (Fin 3)))
    (inj : Function.Injective y) {A q : ℝ}
    (total : (∑ a, ∑ b ∈ Ioi a, (q*(dist (y a) (y b)^6)⁻¹ - (dist (y a) (y b)^12)⁻¹)) = A)
    (locked : ∀ (x : Fin N → (EuclideanSpace ℝ (Fin 3))) (c : Fin N → Bool),
      (∀ i j, i ≠ j → c i = c j → x i ≠ x j) →
      (∃ i j, c i ≠ c j) →
      let P := univ.filter (fun p : Fin N × Fin N => p.1 < p.2)
      let V := fun r : ℝ => q*(r^6)⁻¹ - (r^12)⁻¹
      q^2/2 + (∑ p ∈ P with c p.1 = c p.2, V (dist (x p.1) (x p.2))) < A) (a : Fin N) :
    q^2/2 < ∑ b ∈ univ.erase a, (q*(dist (y a) (y b)^6)⁻¹ - (dist (y a) (y b)^12)⁻¹) := by
  let c (i : Fin N) := decide (i = a)
  have diff : ∃ i j, c i ≠ c j := by
    have h : (univ.erase a).Nonempty := by
      apply card_pos.mp
      simp
      omega
    obtain ⟨i,hi⟩ := h
    exact ⟨i,a,by simp [c,(mem_erase.mp hi).1]⟩
  let V := fun r : ℝ => q*(r^6)⁻¹ - (r^12)⁻¹
  let F := fun i j => if i=a then V (dist (y i) (y j)) else 0
  have hd : ∀ i, F i i = 0 := by simp [F,V]
  have ps := pair_sum F hd
  rw [sum_comm] at ps
  have er : ∑ j, V (dist (y a) (y j)) = ∑ j ∈ univ.erase a, V (dist (y a) (y j)) := by
    rw [←sum_erase_add _ _ (mem_univ a)]
    simp [V]
  have cross : (∑ i, ∑ j ∈ Ioi i, (F i j + F j i)) =
      ∑ j ∈ univ.erase a, V (dist (y a) (y j)) := by
    rw [ps,←er]
    simp [F]
  let P := univ.filter (fun p : Fin N × Fin N => p.1 < p.2)
  have balance : (∑ p ∈ P with c p.1 = c p.2, V (dist (y p.1) (y p.2))) +
      (∑ j ∈ univ.erase a, V (dist (y a) (y j))) = A := by
    rw [←cross,pairs (fun i j => F i j + F j i),←total,
      pairs (fun i j => q*(dist (y i) (y j)^6)⁻¹ - (dist (y i) (y j)^12)⁻¹),sum_filter,
      ←sum_add_distrib]
    refine sum_congr rfl fun p hp => ?_
    have ne : p.1 ≠ p.2 := (mem_filter.mp hp).2.ne
    by_cases h : p.1 = a
    · have w : p.2 ≠ a := by exact h ▸ ne.symm
      simp [c,F,V,h,w]
    by_cases w : p.2 = a
    · simp [c,F,V,h,w,dist_comm (y a)]
    · simp [c,F,V,h,w]
  have limit := locked y c (fun _ _ h _ => inj.ne h) diff
  change q^2/2 + (∑ p ∈ P with c p.1 = c p.2, V (dist (y p.1) (y p.2))) < A at limit
  change q^2/2 < ∑ j ∈ univ.erase a, V (dist (y a) (y j))
  linarith

/-- Test stationarity with a velocity supported at a single endpoint. -/
lemma endpoint_balance {N : ℕ} (y : Fin N → (EuclideanSpace ℝ (Fin 3))) {A B q : ℝ}
    (hb : 0 < B) (e : q=2*A/B)
    (force : ∀ u : Fin N → (EuclideanSpace ℝ (Fin 3)), (∑ a, ∑ b ∈ Ioi a,
      (A * dist (y a) (y b)^6 - B) * ⟪y a - y b, u a - u b⟫ / dist (y a) (y b)^14) = 0)
    (i : Fin N) (v : (EuclideanSpace ℝ (Fin 3))) :
    ∑ b, (q*dist (y i) (y b)^6-2)*⟪y i-y b,v⟫ / dist (y i) (y b)^14 = 0 := by
  let u := fun k => if k=i then v else 0
  let F := fun a b => if a=i then
    (A*dist (y a) (y b)^6-B)*⟪y a-y b,v⟫ / dist (y a) (y b)^14 else 0
  have hd : ∀ a, F a a = 0 := by simp [F]
  have hs : (∑ a, ∑ b, F a b) = 0 := by
    rw [←pair_sum F hd,←force u]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b h => ?_
    have ab := (mem_Ioi.mp h).ne
    by_cases p : a=i
    · have d : b ≠ i := p ▸ ab.symm
      simp [u,F,p,d]
    by_cases d : b=i
    · simp only [u,F,if_pos d,if_neg p,zero_add,zero_sub,inner_neg_right]
      rw [←inner_neg_left,neg_sub,dist_comm]
    · simp [u,F,p,d]
  rw [sum_comm] at hs
  simp [F] at hs
  rw [←mul_zero (2/B),←hs,mul_sum]
  apply sum_congr rfl
  intro b _
  rw [e,←mul_div_assoc]
  congr 1
  field_simp

/-- A one-sided radial majorant for distant axial interactions. -/
lemma tail_term {q r s : ℝ} (hq : (22/25:ℝ)^6 < q) (hu : q < 1) (hr : 3 ≤ r) :
    (q*r^6-2)*s/r^14 ≤ max 0 s/r^8 := by
  have h : 0 < r := by linarith
  have u : (3:ℝ)^6 ≤ r^6 := pow_le_pow_left₀ (by norm_num) hr 6
  have v : 0 ≤ q*r^6-2 := by
    nlinarith [mul_le_mul_of_nonneg_right hq.le (pow_nonneg h.le 6)]
  rcases le_total 0 s with a|a
  · rw [max_eq_right a,div_le_div_iff₀ (by positivity) (by positivity)]
    have w : q*r^6-2 ≤ r^6 := by nlinarith [mul_le_mul_of_nonneg_right hu.le (pow_nonneg h.le 6)]
    calc
      _ ≤ (r^6*s)*r^8 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right w a) (by positivity)
      _ = _ := by ring
  · rw [max_eq_left a,zero_div]
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos v a) (by positivity)

/-- Directional packing estimate for a unit-separated set outside radius three. -/
def H1 : Prop :=
  ∀ (N : ℕ) (y : Fin N → (EuclideanSpace ℝ (Fin 3))),
    (∀ a b, a ≠ b → 1 ≤ dist (y a) (y b)) →
    ∀ i j, dist (y i) (y j) = 1 →
      (∑ b ∈ (univ.erase j) with 3 ≤ dist (y i) (y b),
        max 0 ⟪y i-y b,y i-y j⟫ / dist (y i) (y b)^8) ≤ (1:ℝ)/10

/-- A unit bond requires more than nine tenths from the near field under H1. -/
lemma pressure (tail : H1) {N : ℕ} (y : Fin N → (EuclideanSpace ℝ (Fin 3)))
    (sep : ∀ a b, a ≠ b → 1 ≤ dist (y a) (y b)) {q : ℝ}
    (hq : (22/25:ℝ)^6 < q) (hu : q < 1) (i j : Fin N) (d : dist (y i) (y j) = 1)
    (bal : (∑ b, (q*dist (y i) (y b)^6-2)*⟪y i-y b,y i-y j⟫ / dist (y i) (y b)^14)=0) :
    (9:ℝ)/10 < (∑ b ∈ (univ.erase j) with ¬ 3 ≤ dist (y i) (y b),
      (q*dist (y i) (y b)^6-2)*⟪y i-y b,y i-y j⟫ / dist (y i) (y b)^14) := by
  let f := fun b => (q*dist (y i) (y b)^6-2)*⟪y i-y b,y i-y j⟫ / dist (y i) (y b)^14
  let s := univ.erase j
  let p := fun b => 3 ≤ dist (y i) (y b)
  have e : f j = q-2 := by
    unfold f
    rw [real_inner_self_eq_norm_sq,←dist_eq_norm,d]
    ring
  have far : (∑ b ∈ s with p b, f b) ≤ (1:ℝ)/10 := by
    refine le_trans (sum_le_sum ?_) (tail _ y sep i j d)
    intro b hb
    exact tail_term hq hu (mem_filter.mp hb).2
  have total : (∑ b ∈ s, f b) + f j = 0 :=
    (sum_erase_add _ _ (mem_univ j)).trans bal
  rw [←sum_filter_add_sum_filter_not s p f,e] at total
  change (9:ℝ)/10 < ∑ b ∈ s with ¬ p b, f b
  linarith

/-- A near-field pressure cap under local displacement and strict fragment comparisons. -/
def H2 : Prop :=
  ∀ N : ℕ, 10 ≤ N → ∀ y : Fin N → EuclideanSpace ℝ (Fin 3),
    (∀ a b, a ≠ b → 1 ≤ dist (y a) (y b)) →
    (∃ i j, y i = 0 ∧ dist (y i) (y j) = 1) →
    let A := ∑ a, ∑ b ∈ Finset.Ioi a, (dist (y a) (y b)^12)⁻¹
    let B := ∑ a, ∑ b ∈ Finset.Ioi a, (dist (y a) (y b)^6)⁻¹
    let q := 2*A / B
    (22/25:ℝ)^6 < q → q < 1 →
    (25*(N:ℝ)-98)/6 ≤ B^2 / A →
    (∀ a b, A*dist (y a) (y b)^6 ≤ B*(N-1:ℝ)^6) →
    (∀ a, q^2/2 < ∑ b ∈ Finset.univ.erase a,
      (q*(dist (y a) (y b)^6)⁻¹ - (dist (y a) (y b)^12)⁻¹)) →
    (∀ w : Fin N → (EuclideanSpace ℝ (Fin 3)), Function.Injective w →
      (∀ a, dist (w a) (y a) ≤ 1) →
      (∑ a, ∑ b ∈ Ioi a,
        (q*(dist (w a) (w b)^6)⁻¹ - (dist (w a) (w b)^12)⁻¹)) ≤ A) →
    (∀ (x : Fin N → (EuclideanSpace ℝ (Fin 3))) (c : Fin N → Bool),
      (∀ i j, i ≠ j → c i = c j → x i ≠ x j) →
      (∃ i j, c i ≠ c j) →
      let P := univ.filter (fun p : Fin N × Fin N => p.1 < p.2)
      let V := fun r : ℝ => q*(r^6)⁻¹ - (r^12)⁻¹
      q^2/2 + (∑ p ∈ P with c p.1 = c p.2, V (dist (x p.1) (x p.2))) < A) →
    ∃ i j, dist (y i) (y j) = 1 ∧
      (∑ b ∈ (univ.erase j) with ¬ 3 ≤ dist (y i) (y b),
        (q*dist (y i) (y b)^6-2)*⟪y i-y b,y i-y j⟫ / dist (y i) (y b)^14) ≤ (9:ℝ)/10

theorem main : H1 → H2 → OMA.R_lennard_jones_cluster_minimal_pair_distance_R3.H2 := by
  intro tail localBound N hn y sep contact A B q lo hi lower diam _sites force
  have inj : Function.Injective y := by
    intro i j eq
    by_contra ne
    have d := sep i j ne
    rw [eq,dist_self] at d
    norm_num at d
  have ha : 0 < A := OMA.R_lennard_jones_cluster_minimal_pair_distance_R3.sum_pos (by omega) y inj 12
  have hb : 0 < B := OMA.R_lennard_jones_cluster_minimal_pair_distance_R3.sum_pos (by omega) y inj 6
  have hq : 0 < q := (by positivity : (0:ℝ) < (22/25)^6).trans lo
  by_contra! no
  have best (w : Fin N → (EuclideanSpace ℝ (Fin 3))) (hw : Function.Injective w) :=
    fixed_bound (by omega : 2 ≤ N) w hw ha hb (show q=2*A/B from rfl) (no w hw)
  have locked : (∀ (x : Fin N → (EuclideanSpace ℝ (Fin 3))) (c : Fin N → Bool),
      (∀ i j, i ≠ j → c i = c j → x i ≠ x j) →
      (∃ i j, c i ≠ c j) →
      let P := univ.filter (fun p : Fin N × Fin N => p.1 < p.2)
      let V := fun r : ℝ => q*(r^6)⁻¹ - (r^12)⁻¹
      q^2/2 + (∑ p ∈ P with c p.1 = c p.2, V (dist (x p.1) (x p.2))) < A) := by
    intro x c inside both
    obtain ⟨w,hw,gain⟩ := join_parts (by omega) hq x c inside both
    exact gain.trans_le (best w hw)
  have total : (∑ a, ∑ b ∈ Ioi a, (q*(dist (y a) (y b)^6)⁻¹ - (dist (y a) (y b)^12)⁻¹)) = A := by
    simp only [sum_sub_distrib,←mul_sum]
    change 2*A/B*B-A = A
    rw [div_mul_cancel₀ _ hb.ne']
    ring
  have sites := all_sites (by omega) y inj total locked
  obtain ⟨i,j,d,h⟩ := localBound N hn y sep contact lo hi lower diam sites
    (fun w hw _ => best w hw) locked
  exact (not_lt_of_ge h) (pressure tail y sep lo hi i j d
    (endpoint_balance y hb (show q=2*A/B from rfl) force i (y i-y j)))
end OMA.R_lennard_jones_cluster_minimal_pair_distance_R3_H2_R2
