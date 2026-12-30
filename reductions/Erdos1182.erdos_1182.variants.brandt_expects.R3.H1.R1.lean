import OMAReductions.R_Erdos1182_erdos_1182_variants_brandt_expects_R3

-- Reduction Erdos1182.erdos_1182.variants.brandt_expects.R3.H1.R1
-- Credit: @yaosio
-- Independently derived two-clique embedding criterion; ordinary external proof references above.

open Finset SimpleGraph

namespace BrandtFrontierEmbedding

/-- A path-decomposition cut can be embedded into two overlapping cliques.
This formulation directly uses the left cut, live frontier, and right remainder. -/
theorem embed_of_three_cut {n m : ℕ} (G : SimpleGraph (Fin n)) (B : SimpleGraph (Fin m))
    (A S D : Finset (Fin n)) (L R : Finset (Fin m))
    (_hAS : Disjoint A S) (_hAD : Disjoint A D) (_hSD : Disjoint S D)
    (hcov : A ∪ S ∪ D = univ)
    (hA : A.card ≤ (L \ R).card)
    (hS : S.card ≤ (L ∩ R).card)
    (hR : S.card + D.card ≤ R.card)
    (hLclique : ∀ x ∈ L, ∀ y ∈ L, x ≠ y → B.Adj x y)
    (hRclique : ∀ x ∈ R, ∀ y ∈ R, x ≠ y → B.Adj x y)
    (hno : ∀ x ∈ A, ∀ y ∈ D, ¬ G.Adj x y) :
    G.IsContained B := by
  classical
  let fA : {x // x ∈ A} ↪ Fin m :=
    A.equivFin.toEmbedding.trans ((L \ R).orderEmbOfCardLe hA).toEmbedding
  let fS : {x // x ∈ S} ↪ Fin m :=
    S.equivFin.toEmbedding.trans ((L ∩ R).orderEmbOfCardLe hS).toEmbedding
  have hfA (x : {x // x ∈ A}) : fA x ∈ L \ R :=
    (L \ R).orderEmbOfCardLe_mem hA (A.equivFin x)
  have hfS (x : {x // x ∈ S}) : fS x ∈ L ∩ R :=
    (L ∩ R).orderEmbOfCardLe_mem hS (S.equivFin x)
  let T : Finset (Fin m) := S.attach.map fS
  have hTR : T ⊆ R := by
    intro x hx
    obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hx
    exact (Finset.mem_inter.mp (hfS y)).2
  have hT : T.card = S.card := by simp [T]
  have hD : D.card ≤ (R \ T).card := by
    rw [Finset.card_sdiff_of_subset hTR, hT]
    omega
  let fD : {x // x ∈ D} ↪ Fin m :=
    D.equivFin.toEmbedding.trans ((R \ T).orderEmbOfCardLe hD).toEmbedding
  have hfD (x : {x // x ∈ D}) : fD x ∈ R \ T :=
    (R \ T).orderEmbOfCardLe_mem hD (D.equivFin x)
  have hfST (x : {x // x ∈ S}) : fS x ∈ T :=
    Finset.mem_map.mpr ⟨x, Finset.mem_attach _ _, rfl⟩
  have hmemD (x : Fin n) (hxA : x ∉ A) (hxS : x ∉ S) : x ∈ D := by
    have hx : x ∈ A ∪ S ∪ D := by rw [hcov]; exact mem_univ x
    rcases mem_union.mp hx with hx | hx
    · rcases mem_union.mp hx with hx | hx
      · exact (hxA hx).elim
      · exact (hxS hx).elim
    · exact hx
  let f (x : Fin n) : Fin m :=
    if hxA : x ∈ A then fA ⟨x,hxA⟩
    else if hxS : x ∈ S then fS ⟨x,hxS⟩
    else fD ⟨x,hmemD x hxA hxS⟩
  have hAf (x : Fin n) (hx : x ∈ A) : f x ∈ L \ R := by
    simpa only [f, dif_pos hx] using hfA ⟨x,hx⟩
  have hSf (x : Fin n) (hxa : x ∉ A) (hx : x ∈ S) : f x ∈ L ∩ R := by
    simpa only [f,dif_neg hxa,dif_pos hx] using hfS ⟨x,hx⟩
  have hDf (x : Fin n) (hxa : x ∉ A) (hxs : x ∉ S) : f x ∈ R \ T := by
    simpa only [f,dif_neg hxa,dif_neg hxs] using hfD ⟨x,hmemD x hxa hxs⟩
  have hSTf (x : Fin n) (hxa : x ∉ A) (hx : x ∈ S) : f x ∈ T := by
    simpa only [f,dif_neg hxa,dif_pos hx] using hfST ⟨x,hx⟩
  have hinj : Function.Injective f := by
    intro x y hxy
    by_cases hxA : x ∈ A <;> by_cases hyA : y ∈ A
    · simp only [f,dif_pos hxA,dif_pos hyA] at hxy
      exact congrArg Subtype.val (fA.injective hxy)
    · have hx := (mem_sdiff.mp (hAf x hxA)).2
      by_cases hyS : y ∈ S
      · exact (hx (hxy ▸ (mem_inter.mp (hSf y hyA hyS)).2)).elim
      · exact (hx (hxy ▸ (mem_sdiff.mp (hDf y hyA hyS)).1)).elim
    · have hy := (mem_sdiff.mp (hAf y hyA)).2
      by_cases hxS : x ∈ S
      · exact (hy (hxy ▸ (mem_inter.mp (hSf x hxA hxS)).2)).elim
      · exact (hy (hxy ▸ (mem_sdiff.mp (hDf x hxA hxS)).1)).elim
    · by_cases hxS : x ∈ S <;> by_cases hyS : y ∈ S
      · simp only [f,dif_neg hxA,dif_neg hyA,dif_pos hxS,dif_pos hyS] at hxy
        exact congrArg Subtype.val (fS.injective hxy)
      · exact ((mem_sdiff.mp (hDf y hyA hyS)).2 (hxy ▸ hSTf x hxA hxS)).elim
      · exact ((mem_sdiff.mp (hDf x hxA hxS)).2 (hxy ▸ hSTf y hyA hyS)).elim
      · simp only [f,dif_neg hxA,dif_neg hyA,dif_neg hxS,dif_neg hyS] at hxy
        exact congrArg Subtype.val (fD.injective hxy)
  refine isContained_iff_exists_le_comap.mpr ⟨⟨f,hinj⟩,?_⟩
  intro x y hxy
  change B.Adj (f x) (f y)
  have hne := hinj.ne (G.ne_of_adj hxy)
  by_cases hxA : x ∈ A <;> by_cases hyA : y ∈ A
  · exact hLclique _ (mem_sdiff.mp (hAf x hxA)).1 _ (mem_sdiff.mp (hAf y hyA)).1 hne
  · by_cases hyS : y ∈ S
    · exact hLclique _ (mem_sdiff.mp (hAf x hxA)).1 _ (mem_inter.mp (hSf y hyA hyS)).1 hne
    · exact (hno x hxA y (hmemD y hyA hyS) hxy).elim
  · by_cases hxS : x ∈ S
    · exact hLclique _ (mem_inter.mp (hSf x hxA hxS)).1 _ (mem_sdiff.mp (hAf y hyA)).1 hne
    · exact (hno y hyA x (hmemD x hxA hxS) hxy.symm).elim
  · have hxr : f x ∈ R := by
      by_cases hxS : x ∈ S
      · exact (mem_inter.mp (hSf x hxA hxS)).2
      · exact (mem_sdiff.mp (hDf x hxA hxS)).1
    have hyr : f y ∈ R := by
      by_cases hyS : y ∈ S
      · exact (mem_inter.mp (hSf y hyA hyS)).2
      · exact (mem_sdiff.mp (hDf y hyA hyS)).1
    exact hRclique _ hxr _ hyr hne

/-- Any ordering of vertex separation at most w supplies the cardinality-indexed
cuts needed here. The pathwidth equivalence is a separate combinatorial fact. -/
theorem embed_of_frontier_profile {n m w : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (B : SimpleGraph (Fin m))
    (L R : Finset (Fin m))
    (hU : n ≤ (L ∪ R).card)
    (hI : w ≤ (L ∩ R).card)
    (hLclique : ∀ x ∈ L, ∀ y ∈ L, x ≠ y → B.Adj x y)
    (hRclique : ∀ x ∈ R, ∀ y ∈ R, x ≠ y → B.Adj x y)
    (hprofile : ∀ q ≤ n, ∃ A : Finset (Fin n), A.card = q ∧ (((Finset.univ \ A).filter fun y => ∃ x ∈ A, G.Adj x y)).card ≤ w) :
    G.IsContained B := by
  classical
  let q := min n (L \ R).card
  obtain ⟨A,hAq,hfront⟩ := hprofile q (Nat.min_le_left _ _)
  let S := ((Finset.univ \ A).filter fun y => ∃ x ∈ A, G.Adj x y)
  let D := (univ \ A) \ S
  have hSsub : S ⊆ univ \ A := Finset.filter_subset _ _
  have hDsub : D ⊆ univ \ A := sdiff_subset
  have hAS : Disjoint A S := Disjoint.mono_right hSsub disjoint_sdiff_self_right
  have hAD : Disjoint A D := Disjoint.mono_right hDsub disjoint_sdiff_self_right
  have hSD : Disjoint S D := disjoint_sdiff_self_right
  have hcov : A ∪ S ∪ D = univ := by
    rw [Finset.union_assoc, Finset.union_sdiff_of_subset hSsub, Finset.union_sdiff_self_eq_union]
    simp
  have hAcap : A.card ≤ (L \ R).card := by rw [hAq]; exact Nat.min_le_right _ _
  have hScap : S.card ≤ (L ∩ R).card := le_trans hfront hI
  have hsum : S.card + D.card = n - A.card := by
    dsimp [D]
    rw [Finset.card_sdiff_of_subset hSsub, Finset.card_sdiff_of_subset (subset_univ A), card_univ, Fintype.card_fin]
    have h := card_le_card hSsub
    rw [Finset.card_sdiff_of_subset (subset_univ A),card_univ,Fintype.card_fin] at h
    omega
  have hunion : (L ∪ R).card = (L \ R).card + R.card := by
    rw [← Finset.sdiff_union_self_eq_union, Finset.card_union_of_disjoint disjoint_sdiff_self_left]
  have hRcap : S.card + D.card ≤ R.card := by
    rw [hsum,hAq]; rw [hunion] at hU
    dsimp [q]
    omega
  have hno : ∀ x ∈ A, ∀ y ∈ D, ¬ G.Adj x y := by
    intro x hx y hy hxy
    have hys := mem_sdiff.mp hy
    apply hys.2
    exact mem_filter.mpr ⟨hys.1,⟨x,hx,hxy⟩⟩
  exact embed_of_three_cut G B A S D L R hAS hAD hSD hcov hAcap hScap hRcap hLclique hRclique hno

end BrandtFrontierEmbedding
namespace OMA.R_Erdos1182_erdos_1182_variants_brandt_expects_R3_H1_R1

open Filter Finset SimpleGraph
open scoped Classical

/-- Sparse connected graphs have a small frontier at each cut size.
Ordinary proof: pathwidth bound of Gaspers, arXiv:2611.05146, Corollary 9.15,
on the 2-core; tree attachments add O(log n). -/
def H1 : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n), G.Connected →
    G.edgeSet.ncard ≤ 2 * n + 1 →
    ∀ q ≤ n, ∃ A : Finset (Fin n), A.card = q ∧
      (((Finset.univ \ A).filter fun y => ∃ x ∈ A, G.Adj x y)).card ≤ (251*n)/1000

/-- Weighted dense maximal triangle-free hosts supply two overlapping blue cliques.
Ordinary proof via Brandt–Thomassé classification, weighted circle argument
for Andrasfai graphs, and exact Vega weight polytope certificates. -/
def H2 : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ C : SimpleGraph (Fin (2 * n - 1)), C.CliqueFree 3 →
    (∀ u v, u ≠ v → ¬ C.Adj u v → ∃ w, C.Adj u w ∧ C.Adj v w) →
    50 * C.indepNum < 49 * n → 2 * n - 1 < 3 * C.minDegree →
    ∃ L R : Finset (Fin (2*n-1)), n ≤ (L ∪ R).card ∧
      (251*n)/1000 ≤ (L ∩ R).card ∧
      (∀ x ∈ L, ∀ y ∈ L, x ≠ y → Cᶜ.Adj x y) ∧
      (∀ x ∈ R, ∀ y ∈ R, x ≠ y → Cᶜ.Adj x y)

theorem main : H1 → H2 → OMA.R_Erdos1182_erdos_1182_variants_brandt_expects_R3.H1 := by
  classical
  intro h1 h2
  unfold H1 at h1
  unfold H2 at h2
  unfold OMA.R_Erdos1182_erdos_1182_variants_brandt_expects_R3.H1
  filter_upwards [h1,h2] with n hg hc
  intro G hconn hedge C htri hmax _hnc5 _hcycle _hdmax hind hmin _hdsmall
  obtain ⟨L,R,hU,hI,hL,hR⟩ := hc C htri hmax hind hmin
  exact BrandtFrontierEmbedding.embed_of_frontier_profile G Cᶜ L R hU hI hL hR
    (hg G hconn hedge)

end OMA.R_Erdos1182_erdos_1182_variants_brandt_expects_R3_H1_R1
