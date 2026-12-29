import OMAStatements.S_e_topp38_compatible_tri

-- Reduction e-topp38-compatible-tri.R1: Compatible triangulations conjecture (TOPP #38;
-- Aichholzer-Aurenhammer-Hurtado-Krasser 2003, Bui 2025) via Krein-Milman hull lower bound,
-- permutation normalization, unconditional n <= 3 classification, canonical fan/wheel realizations
-- for <= 1 interior point, the published AAHK 2003 theorem for 2-3 interior points, and the open
-- core with >= 4 interior points.
-- Credit: @kkvirani
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- WHY THIS IS THE LITERATURE'S EXACT STRUCTURAL DECOMPOSITION.
-- The Compatible Triangulations Conjecture (Aichholzer-Aurenhammer-Hurtado-Krasser, TCS 296, 2003;
-- TOPP #38; Bui arXiv:2508.04602, 2025) asks whether any two planar n-point sets P, Q in general
-- position with equal convex-hull size h admit compatible triangulations. Writing k = n - h for the
-- number of interior points, the problem splits naturally along k:
-- 1. n <= 3 (proved unconditionally in the glue): the complete graph K_n is a triangulation for
--    both P and Q with every point on the hull, so phi = id gives compatible triangulations.
-- 2. H1 (Classical single-set geometry, k in {0, 1}): for n >= 4, every SINGLE general-position
--    point set P in convex position (h = n) admits the canonical fan triangulation, and every
--    SINGLE point set P with 1 interior point (h = n - 1) admits the canonical wheel triangulation.
--    Because the abstract triangulation depends ONLY on (n, h), the glue immediately pairs any two
--    sets P, Q via phi = psi_P.trans psi_Q.symm.
-- 3. H2 (PUBLISHED THEOREM, AAHK 2003, k in {2, 3}): any two normalized general-position n-point
--    sets P, Q with hull indices {0, ..., h - 1}, 3 <= h, and k = n - h in {2, 3} admit compatible
--    triangulations.
-- 4. H3 (EXACT OPEN CORE of TOPP #38, k >= 4): any two normalized general-position n-point sets
--    P, Q with hull indices {0, ..., h - 1}, 3 <= h, and h + 4 <= n (at least 4 interior points,
--    so n >= 7) admit compatible triangulations.
--
-- WHAT THE GLUE PROVES UNCONDITIONALLY.
-- 1. Full permutation equivariance of GeneralPosition, OnHull, IsPlaneDrawing, IsTriangulation,
--    and Face under any Equiv.Perm (Fin n), plus hull-index normalization placing hull points at
--    {i : Fin n | i.1 < h}.
-- 2. Krein-Milman hull lower bound (3 <= n -> GeneralPosition P -> 3 <= h) and complete hull
--    characterization (forall i, OnHull P i) for n in {1, 2, 3}.
-- 3. Complete unconditional solution for all n <= 3 using non-collinearity of segment interiors and
--    segment intersections at shared endpoints.
-- 4. Unconditional compatibility transfer from single-set canonical fan/wheel realizations (H1) to
--    pairwise compatibility for k in {0, 1}.

namespace OMA.R_e_topp38_compatible_tri_R1

open OMA.S_e_topp38_compatible_tri

/- ### Part 1: Permutation equivariance and hull-index normalization -/

private lemma generalPosition_comp_perm {n : ℕ} {P : Fin n → ℝ × ℝ} (σ : Equiv.Perm (Fin n))
    (hP : GeneralPosition P) : GeneralPosition (P ∘ σ) := by
  refine ⟨hP.1.comp σ.injective, fun i j k hij hjk hik => ?_⟩
  exact hP.2 (σ i) (σ j) (σ k) (σ.injective.ne hij) (σ.injective.ne hjk) (σ.injective.ne hik)

private lemma range_comp_perm {n : ℕ} (P : Fin n → ℝ × ℝ) (σ : Equiv.Perm (Fin n)) :
    Set.range (P ∘ σ) = Set.range P := by
  rw [Set.range_comp, σ.range_eq_univ, Set.image_univ]

private lemma onHull_comp_perm {n : ℕ} (P : Fin n → ℝ × ℝ) (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    OnHull (P ∘ σ) i ↔ OnHull P (σ i) := by
  simp only [OnHull, Function.comp_apply, range_comp_perm]

private lemma onHull_ncard_comp_perm {n : ℕ} (P : Fin n → ℝ × ℝ) (σ : Equiv.Perm (Fin n)) :
    {i | OnHull (P ∘ σ) i}.ncard = {i | OnHull P i}.ncard := by
  have heq : {i | OnHull (P ∘ σ) i} = σ.symm '' {i | OnHull P i} := by
    ext i
    simp only [Set.mem_ofPred_eq, onHull_comp_perm, Set.mem_image]
    constructor
    · intro hi; exact ⟨σ i, hi, σ.symm_apply_apply i⟩
    · rintro ⟨j, hj, rfl⟩; simpa using hj
  rw [heq, Set.ncard_image_of_injective _ σ.symm.injective]

private lemma isPlaneDrawing_comap_perm {n : ℕ} {P : Fin n → ℝ × ℝ} {G : SimpleGraph (Fin n)}
    (σ : Equiv.Perm (Fin n)) :
    IsPlaneDrawing (G.comap σ) (P ∘ σ) ↔ IsPlaneDrawing G P := by
  unfold IsPlaneDrawing
  constructor
  · rintro ⟨hinj, hseg, hcross⟩
    refine ⟨?_, ?_, ?_⟩
    · intro i j hij
      have := hinj (show (P ∘ σ) (σ.symm i) = (P ∘ σ) (σ.symm j) by simpa using hij)
      exact σ.symm.injective this
    · intro u v w huv hwu hwv
      have huv' : (G.comap σ).Adj (σ.symm u) (σ.symm v) := by simpa using huv
      have h := hseg (σ.symm u) (σ.symm v) (σ.symm w) huv' (σ.symm.injective.ne hwu)
        (σ.symm.injective.ne hwv)
      simpa using h
    · intro u v x y huv hxy hne
      have huv' : (G.comap σ).Adj (σ.symm u) (σ.symm v) := by simpa using huv
      have hxy' : (G.comap σ).Adj (σ.symm x) (σ.symm y) := by simpa using hxy
      have hne' : s(σ.symm u, σ.symm v) ≠ s(σ.symm x, σ.symm y) := by
        intro heq
        apply hne
        have := congrArg (Sym2.map σ) heq
        simpa using this
      have h := hcross (σ.symm u) (σ.symm v) (σ.symm x) (σ.symm y) huv' hxy' hne'
      simpa using h
  · rintro ⟨hinj, hseg, hcross⟩
    refine ⟨hinj.comp σ.injective, ?_, ?_⟩
    · intro u v w huv hwu hwv
      exact hseg (σ u) (σ v) (σ w) huv (σ.injective.ne hwu) (σ.injective.ne hwv)
    · intro u v x y huv hxy hne
      have hne' : s(σ u, σ v) ≠ s(σ x, σ y) := by
        intro heq
        apply hne
        have := congrArg (Sym2.map σ.symm) heq
        simpa using this
      exact hcross (σ u) (σ v) (σ x) (σ y) huv hxy hne'

private lemma isTriangulation_comap_perm {n : ℕ} {P : Fin n → ℝ × ℝ} {G : SimpleGraph (Fin n)}
    (σ : Equiv.Perm (Fin n)) :
    IsTriangulation (P ∘ σ) (G.comap σ) ↔ IsTriangulation P G := by
  unfold IsTriangulation
  rw [isPlaneDrawing_comap_perm σ]
  constructor
  · rintro ⟨hdraw, hmax⟩
    refine ⟨hdraw, fun u v huv hnadj hadd => ?_⟩
    have hcomap_eq : (G ⊔ SimpleGraph.edge u v).comap σ =
        G.comap σ ⊔ SimpleGraph.edge (σ.symm u) (σ.symm v) := by
      ext a b
      simp only [SimpleGraph.comap_adj, SimpleGraph.sup_adj, SimpleGraph.edge_adj]
      constructor
      · rintro (h | ⟨⟨h1, h2⟩ | ⟨h1, h2⟩, hne⟩)
        · exact Or.inl h
        · exact Or.inr ⟨Or.inl ⟨by rw [← h1, Equiv.symm_apply_apply],
            by rw [← h2, Equiv.symm_apply_apply]⟩, fun h => hne (congrArg σ h)⟩
        · exact Or.inr ⟨Or.inr ⟨by rw [← h1, Equiv.symm_apply_apply],
            by rw [← h2, Equiv.symm_apply_apply]⟩, fun h => hne (congrArg σ h)⟩
      · rintro (h | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, hne⟩)
        · exact Or.inl h
        · exact Or.inr ⟨Or.inl ⟨by simp, by simp⟩, σ.injective.ne hne⟩
        · exact Or.inr ⟨Or.inr ⟨by simp, by simp⟩, σ.injective.ne hne⟩
    have hadd' : IsPlaneDrawing (G.comap σ ⊔ SimpleGraph.edge (σ.symm u) (σ.symm v)) (P ∘ σ) := by
      rw [← hcomap_eq]
      exact (isPlaneDrawing_comap_perm σ).mpr hadd
    exact hmax (σ.symm u) (σ.symm v) (σ.symm.injective.ne huv) (by simpa using hnadj) hadd'
  · rintro ⟨hdraw, hmax⟩
    refine ⟨hdraw, fun u v huv hnadj hadd => ?_⟩
    have hcomap_eq : (G ⊔ SimpleGraph.edge (σ u) (σ v)).comap σ =
        G.comap σ ⊔ SimpleGraph.edge u v := by
      ext a b
      simp only [SimpleGraph.comap_adj, SimpleGraph.sup_adj, SimpleGraph.edge_adj]
      constructor
      · rintro (h | ⟨⟨h1, h2⟩ | ⟨h1, h2⟩, hne⟩)
        · exact Or.inl h
        · exact Or.inr ⟨Or.inl ⟨σ.injective h1, σ.injective h2⟩, fun h => hne (congrArg σ h)⟩
        · exact Or.inr ⟨Or.inr ⟨σ.injective h1, σ.injective h2⟩, fun h => hne (congrArg σ h)⟩
      · rintro (h | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, hne⟩)
        · exact Or.inl h
        · exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩, σ.injective.ne hne⟩
        · exact Or.inr ⟨Or.inr ⟨rfl, rfl⟩, σ.injective.ne hne⟩
    rw [← hcomap_eq, isPlaneDrawing_comap_perm σ] at hadd
    exact hmax (σ u) (σ v) (σ.injective.ne huv) hnadj hadd

private lemma face_comap_perm {n : ℕ} {P : Fin n → ℝ × ℝ} {G : SimpleGraph (Fin n)}
    (σ : Equiv.Perm (Fin n)) (a b c : Fin n) :
    Face (P ∘ σ) (G.comap σ) a b c ↔ Face P G (σ a) (σ b) (σ c) := by
  unfold Face
  simp only [SimpleGraph.comap_adj, Function.comp_apply]
  constructor
  · rintro ⟨hab, hbc, hac, hemp⟩
    refine ⟨hab, hbc, hac, fun i hia hib hic => ?_⟩
    have := hemp (σ.symm i) (fun h => hia (by simpa using congrArg σ h))
      (fun h => hib (by simpa using congrArg σ h))
      (fun h => hic (by simpa using congrArg σ h))
    simpa using this
  · rintro ⟨hab, hbc, hac, hemp⟩
    exact ⟨hab, hbc, hac, fun i hia hib hic =>
      hemp (σ i) (σ.injective.ne hia) (σ.injective.ne hib) (σ.injective.ne hic)⟩

private lemma exists_perm_normalize_hull {n h : ℕ} (P : Fin n → ℝ × ℝ)
    (hh : {i | OnHull P i}.ncard = h) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i : Fin n, OnHull (P ∘ σ) i ↔ i.1 < h := by
  classical
  let H : Finset (Fin n) := Finset.univ.filter (fun i => OnHull P i)
  let I : Finset (Fin n) := Finset.univ \ H
  have hHcard : H.card = h := by
    have hset : {i | OnHull P i} = (H : Set (Fin n)) := by
      ext i; simp [H]
    rw [hset, Set.ncard_coe_finset] at hh
    exact hh
  have hhn : h ≤ n := by
    rw [← hHcard]
    exact le_trans (Finset.card_le_univ H) (by simp)
  have hIcard : I.card = n - h := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_fin, hHcard]
  let eH : H ≃ Fin h := H.equivFin.trans (finCongr hHcard)
  let eI : I ≃ Fin (n - h) := I.equivFin.trans (finCongr hIcard)
  let σ : Equiv.Perm (Fin n) :=
    { toFun := fun i =>
        if hi : i.1 < h then (eH.symm ⟨i.1, hi⟩).1
        else (eI.symm ⟨i.1 - h, by have := i.isLt; omega⟩).1
      invFun := fun j =>
        if hj : j ∈ H then ⟨(eH ⟨j, hj⟩).1, lt_of_lt_of_le (eH ⟨j, hj⟩).isLt hhn⟩
        else ⟨h + (eI ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩⟩).1, by
          have := (eI ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩⟩).isLt; omega⟩
      left_inv := fun i => by
        by_cases hi : i.1 < h
        · have hmem : (eH.symm ⟨i.1, hi⟩).1 ∈ H := (eH.symm ⟨i.1, hi⟩).2
          simp only [hi, ↓reduceDIte, hmem]
          apply Fin.ext
          change (eH (eH.symm ⟨i.1, hi⟩)).1 = i.1
          simp
        · have hmemI : (eI.symm ⟨i.1 - h, by have := i.isLt; omega⟩).1 ∈ I :=
            (eI.symm ⟨i.1 - h, by have := i.isLt; omega⟩).2
          have hnotH : (eI.symm ⟨i.1 - h, by have := i.isLt; omega⟩).1 ∉ H :=
            (Finset.mem_sdiff.mp hmemI).2
          simp only [hi, ↓reduceDIte, hnotH]
          apply Fin.ext
          change h + (eI (eI.symm ⟨i.1 - h, _⟩)).1 = i.1
          simp only [Equiv.apply_symm_apply]
          omega
      right_inv := fun j => by
        by_cases hj : j ∈ H
        · have hlt : (eH ⟨j, hj⟩).1 < h := (eH ⟨j, hj⟩).isLt
          simp only [hj, ↓reduceDIte, hlt]
          have h1 : (⟨(eH ⟨j, hj⟩).1, hlt⟩ : Fin h) = eH ⟨j, hj⟩ := Fin.ext rfl
          rw [h1, Equiv.symm_apply_apply]
        · have hjI : j ∈ I := Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩
          have hnot : ¬ (h + (eI ⟨j, hjI⟩).1 < h) := by omega
          simp only [hj, ↓reduceDIte, hnot]
          have h1 : (⟨h + (eI ⟨j, hjI⟩).1 - h, by
              have := (eI ⟨j, hjI⟩).isLt; omega⟩ : Fin (n - h)) = eI ⟨j, hjI⟩ := by
            apply Fin.ext; dsimp only; omega
          rw [h1, Equiv.symm_apply_apply] }
  refine ⟨σ, fun i => ?_⟩
  rw [onHull_comp_perm]
  by_cases hi : i.1 < h
  · have hmem : σ i ∈ H := by
      change (if hi : i.1 < h then (eH.symm ⟨i.1, hi⟩).1 else _) ∈ H
      simp only [hi, ↓reduceDIte]
      exact (eH.symm ⟨i.1, hi⟩).2
    exact iff_of_true (Finset.mem_filter.mp hmem).2 hi
  · have hmemI : σ i ∈ I := by
      change (if hi : i.1 < h then _ else (eI.symm ⟨i.1 - h, _⟩).1) ∈ I
      simp only [hi, ↓reduceDIte]
      exact (eI.symm ⟨i.1 - h, by have := i.isLt; omega⟩).2
    have hnot : ¬ OnHull P (σ i) := fun h =>
      (Finset.mem_sdiff.mp hmemI).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    exact iff_of_false hnot hi

/- ### Part 2: Krein-Milman hull lower bound and unconditional n <= 3 classification -/

private lemma convexHull_eq_convexHull_extremePoints {n : ℕ} (P : Fin n → ℝ × ℝ) :
    convexHull ℝ (Set.range P) = convexHull ℝ ((convexHull ℝ (Set.range P)).extremePoints ℝ) := by
  have hfin : (Set.range P).Finite := Set.finite_range P
  have hcomp : IsCompact (convexHull ℝ (Set.range P)) := hfin.isCompact_convexHull (𝕜 := ℝ)
  have hconv : Convex ℝ (convexHull ℝ (Set.range P)) := convex_convexHull ℝ _
  have hEfin : ((convexHull ℝ (Set.range P)).extremePoints ℝ).Finite :=
    hfin.subset (extremePoints_convexHull_subset (𝕜 := ℝ))
  have hEclosed : IsClosed (convexHull ℝ ((convexHull ℝ (Set.range P)).extremePoints ℝ)) :=
    (hEfin.isCompact_convexHull (𝕜 := ℝ)).isClosed
  have hkm := closure_convexHull_extremePoints hcomp hconv
  rw [hEclosed.closure_eq] at hkm
  exact hkm.symm

private lemma three_le_hull_card {n : ℕ} {P : Fin n → ℝ × ℝ} (hn : 3 ≤ n)
    (hP : GeneralPosition P) : 3 ≤ {i | OnHull P i}.ncard := by
  classical
  let H : Finset (Fin n) := Finset.univ.filter (fun i => OnHull P i)
  have hHset : {i | OnHull P i} = (H : Set (Fin n)) := by ext i; simp [H]
  rw [hHset, Set.ncard_coe_finset]
  by_contra hlt
  have hHle : H.card ≤ 2 := by omega
  have hEsub : (convexHull ℝ (Set.range P)).extremePoints ℝ ⊆ P '' (H : Set (Fin n)) := by
    intro x hx
    obtain ⟨i, rfl⟩ := extremePoints_convexHull_subset hx
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hx⟩, rfl⟩
  have hcolE : Collinear ℝ (P '' (H : Set (Fin n))) := by
    have hcard_img : (H.image P).card ≤ 2 := le_trans Finset.card_image_le hHle
    have hset_img : P '' (H : Set (Fin n)) = ((H.image P) : Set (ℝ × ℝ)) := by
      ext x; simp
    rw [hset_img]
    rcases Nat.le_or_eq_of_le_succ (show (H.image P).card ≤ 2 by omega) with h1 | h2
    · rcases Nat.le_or_eq_of_le_succ h1 with h0 | h1'
      · have hemp : H.image P = ∅ := Finset.card_eq_zero.mp (by omega)
        rw [hemp]; simp [collinear_empty]
      · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h1'
        rw [ha]; simp [collinear_singleton]
    · obtain ⟨a, b, _, hab⟩ := Finset.card_eq_two.mp h2
      rw [hab]
      simpa using collinear_pair ℝ a b
  rw [collinear_iff_exists_forall_eq_smul_vadd] at hcolE
  obtain ⟨p₀, v, hpv⟩ := hcolE
  let L : Set (ℝ × ℝ) := {x | ∃ r : ℝ, x = r • v +ᵥ p₀}
  have hLconv : Convex ℝ L := by
    rintro x ⟨r₁, rfl⟩ y ⟨r₂, rfl⟩ a b _ _ hab
    refine ⟨a * r₁ + b * r₂, ?_⟩
    simp only [vadd_eq_add]
    have ha : a = 1 - b := by linarith
    rw [ha]
    ext <;> simp <;> ring
  have hmem : ∀ i : Fin n, P i ∈ L := by
    intro i
    have h1 : P i ∈ convexHull ℝ (Set.range P) := subset_convexHull ℝ _ ⟨i, rfl⟩
    rw [convexHull_eq_convexHull_extremePoints] at h1
    exact convexHull_min (fun x hx => hpv x hx) hLconv (convexHull_mono hEsub h1)
  have hcol3 : Collinear ℝ ({P ⟨0, by omega⟩, P ⟨1, by omega⟩, P ⟨2, by omega⟩} : Set (ℝ × ℝ)) := by
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    refine ⟨p₀, v, fun x hx => ?_⟩
    rcases hx with rfl | rfl | rfl <;> exact hmem _
  exact hP.2 ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
    (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) hcol3

private lemma all_onHull_of_le_three {n : ℕ} {P : Fin n → ℝ × ℝ} (hn : n ≤ 3)
    (hP : GeneralPosition P) : ∀ i : Fin n, OnHull P i := by
  classical
  have hkm := convexHull_eq_convexHull_extremePoints P
  intro i
  rcases Nat.lt_or_eq_of_le hn with hlt | rfl
  · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt) with hlt2 | rfl
    · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt2) with h0 | rfl
      · exact Fin.elim0 (Fin.cast (by omega) i)
      · have hne : ((convexHull ℝ (Set.range P)).extremePoints ℝ).Nonempty := by
          by_contra hemp
          rw [Set.not_nonempty_iff_eq_empty] at hemp
          rw [hemp, convexHull_empty] at hkm
          have hp : P i ∈ convexHull ℝ (Set.range P) := subset_convexHull ℝ _ ⟨i, rfl⟩
          rw [hkm] at hp
          exact hp
        obtain ⟨x, hx⟩ := hne
        obtain ⟨j, rfl⟩ := extremePoints_convexHull_subset hx
        rwa [Subsingleton.elim i j]
    · by_contra hnot
      have hsub : (convexHull ℝ (Set.range P)).extremePoints ℝ ⊆ {P (1 - i)} := by
        intro x hx
        obtain ⟨j, rfl⟩ := extremePoints_convexHull_subset hx
        have hji : j ≠ i := fun h => hnot (h ▸ hx)
        have hjeq : j = 1 - i := by
          fin_cases i <;> fin_cases j <;> first | exact False.elim (hji rfl) | rfl
        simp [hjeq]
      have hpi : P i ∈ convexHull ℝ ({P (1 - i)} : Set (ℝ × ℝ)) := by
        have h1 : P i ∈ convexHull ℝ (Set.range P) := subset_convexHull ℝ _ ⟨i, rfl⟩
        rw [hkm] at h1
        exact convexHull_mono hsub h1
      rw [convexHull_singleton, Set.mem_singleton_iff] at hpi
      have heq : i = 1 - i := hP.1 hpi
      fin_cases i <;> simp at heq
  · have h3 := three_le_hull_card le_rfl hP
    let H : Finset (Fin 3) := Finset.univ.filter (fun j => OnHull P j)
    have hHset : {j | OnHull P j} = (H : Set (Fin 3)) := by ext j; simp [H]
    rw [hHset, Set.ncard_coe_finset] at h3
    have huniv : H = Finset.univ := Finset.eq_univ_of_card H (le_antisymm (by simpa using Finset.card_le_univ H) h3)
    have hmem : i ∈ H := huniv ▸ Finset.mem_univ i
    exact (Finset.mem_filter.mp hmem).2

private lemma not_mem_segment_of_not_collinear {a b c : ℝ × ℝ}
    (hnc : ¬ Collinear ℝ ({a, b, c} : Set (ℝ × ℝ))) : c ∉ segment ℝ a b := by
  rintro ⟨t1, t2, _, _, hsum, rfl⟩
  apply hnc
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨a, b - a, fun x hx => ?_⟩
  rcases hx with rfl | rfl | rfl
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp⟩
  · refine ⟨t2, ?_⟩
    simp only [vadd_eq_add]
    have ht1 : t1 = 1 - t2 := by linarith
    rw [ht1]
    ext <;> simp <;> ring

private lemma segment_inter_of_not_collinear {a b c : ℝ × ℝ}
    (hnc : ¬ Collinear ℝ ({a, b, c} : Set (ℝ × ℝ))) :
    segment ℝ a b ∩ segment ℝ a c ⊆ ({a} : Set (ℝ × ℝ)) := by
  intro x ⟨hx1, hx2⟩
  rcases hx1 with ⟨t1, t2, ht1, ht2, hsum1, hxeq1⟩
  rcases hx2 with ⟨s1, s2, hs1, hs2, hsum2, hxeq2⟩
  by_contra hxa
  have ht2_pos : 0 < t2 := by
    rcases eq_or_lt_of_le ht2 with h0 | hpos
    · exfalso; apply hxa
      have ht1_eq : t1 = 1 := by linarith
      rw [← hxeq1, ← h0, ht1_eq]; simp
    · exact hpos
  have hs2_pos : 0 < s2 := by
    rcases eq_or_lt_of_le hs2 with h0 | hpos
    · exfalso; apply hxa
      have hs1_eq : s1 = 1 := by linarith
      rw [← hxeq2, ← h0, hs1_eq]; simp
    · exact hpos
  have hdiff : t2 • (b - a) = s2 • (c - a) := by
    have heq : t1 • a + t2 • b = s1 • a + s2 • c := hxeq1.trans hxeq2.symm
    have h1 : t1 = 1 - t2 := by linarith
    have h2 : s1 = 1 - s2 := by linarith
    rw [h1, h2] at heq
    ext
    · have := congrArg Prod.fst heq; simp at this ⊢; linarith
    · have := congrArg Prod.snd heq; simp at this ⊢; linarith
  have hdiv : c - a = (t2 / s2) • (b - a) := by
    rw [div_eq_inv_mul, mul_smul, hdiff, inv_smul_smul₀ hs2_pos.ne']
  apply hnc
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨a, b - a, ?_⟩
  intro y hy
  rcases hy with rfl | rfl | rfl
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp⟩
  · refine ⟨t2 / s2, ?_⟩
    rw [vadd_eq_add]
    ext
    · have := congrArg Prod.fst hdiv; simp at this ⊢; linarith
    · have := congrArg Prod.snd hdiv; simp at this ⊢; linarith

private lemma top_isTriangulation_of_le_three {n : ℕ} {P : Fin n → ℝ × ℝ} (hn : n ≤ 3)
    (hP : GeneralPosition P) : IsTriangulation P ⊤ := by
  refine ⟨⟨hP.1, ?_, ?_⟩, fun u v huv hnadj => False.elim (hnadj huv)⟩
  · intro u v w huv hwu hwv
    exact not_mem_segment_of_not_collinear (hP.2 u v w huv hwv.symm hwu.symm)
  · intro u v x y huv hxy hne
    have hshare : u = x ∨ u = y ∨ v = x ∨ v = y := by
      by_contra hnot
      push Not at hnot
      have huv' : u ≠ v := huv.ne
      have hxy' : x ≠ y := hxy.ne
      have hcard : ({u, v, x, y} : Finset (Fin n)).card = 4 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hxy']
        · simp [hnot.2.2.1, hnot.2.2.2]
        · simp [huv', hnot.1, hnot.2.1]
      have hle : ({u, v, x, y} : Finset (Fin n)).card ≤ n := by
        simpa using Finset.card_le_univ ({u, v, x, y} : Finset (Fin n))
      omega
    rcases hshare with rfl | rfl | rfl | rfl
    · have hvy : v ≠ y := fun h => hne (by subst h; rfl)
      have hsub := segment_inter_of_not_collinear (hP.2 u v y huv hvy hxy)
      exact hsub.trans (by intro z hz; simp_all)
    · have hvx : v ≠ x := fun h => hne (by subst h; rw [Sym2.eq_swap])
      rw [segment_symm ℝ (P x) (P u)]
      have hsub := segment_inter_of_not_collinear (hP.2 u v x huv hvx hxy.symm)
      exact hsub.trans (by intro z hz; simp_all)
    · have huy : u ≠ y := fun h => hne (by subst h; rw [Sym2.eq_swap])
      rw [segment_symm ℝ (P u) (P v)]
      have hsub := segment_inter_of_not_collinear (hP.2 v u y huv.symm huy hxy)
      exact hsub.trans (by intro z hz; simp_all)
    · have hux : u ≠ x := fun h => hne (by subst h; rfl)
      rw [segment_symm ℝ (P u) (P v), segment_symm ℝ (P x) (P v)]
      have hsub := segment_inter_of_not_collinear (hP.2 v u x huv.symm hux hxy.symm)
      exact hsub.trans (by intro z hz; simp_all)

private lemma solve_le_three {n : ℕ} {P Q : Fin n → ℝ × ℝ} (hn : n ≤ 3)
    (hP : GeneralPosition P) (hQ : GeneralPosition Q) :
    ∃ (G H : SimpleGraph (Fin n)) (φ : Equiv.Perm (Fin n)), IsTriangulation P G ∧
      IsTriangulation Q H ∧ (∀ a b c, Face P G a b c ↔ Face Q H (φ a) (φ b) (φ c)) ∧
      ∀ i, OnHull P i ↔ OnHull Q (φ i) := by
  refine ⟨⊤, ⊤, Equiv.refl _, top_isTriangulation_of_le_three hn hP,
    top_isTriangulation_of_le_three hn hQ, ?_, ?_⟩
  · intro a b c
    unfold Face
    simp only [Equiv.refl_apply, SimpleGraph.top_adj]
    have hvac : ∀ (R : Fin n → ℝ × ℝ), a ≠ b → b ≠ c → a ≠ c →
        ∀ i : Fin n, i ≠ a → i ≠ b → i ≠ c → R i ∉ convexHull ℝ ({R a, R b, R c} : Set (ℝ × ℝ)) := by
      intro R hab hbc hac i hia hib hic
      exfalso
      have hcard : ({a, b, c, i} : Finset (Fin n)).card = 4 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hic.symm]
        · simp [hbc, hib.symm]
        · simp [hab, hac, hia.symm]
      have hle : ({a, b, c, i} : Finset (Fin n)).card ≤ n := by
        simpa using Finset.card_le_univ ({a, b, c, i} : Finset (Fin n))
      omega
    constructor
    · rintro ⟨hab, hbc, hac, _⟩
      exact ⟨hab, hbc, hac, hvac Q hab hbc hac⟩
    · rintro ⟨hab, hbc, hac, _⟩
      exact ⟨hab, hbc, hac, hvac P hab hbc hac⟩
  · intro i
    exact iff_of_true (all_onHull_of_le_three hn hP i) (all_onHull_of_le_three hn hQ i)

/- ### Hypotheses H1, H2, and H3 -/

/-- **Canonical fan and wheel triangulations for `<= 1` interior point (classical single-set
geometry).** For every `n >= 4` and every SINGLE planar `n`-point set `P` in general position:
* if all `n` points lie on the convex hull (`h = n`), then `P` admits the canonical fan
  triangulation (faces `{0, j, j + 1}` for `1 <= j <= n - 2` after relabeling by a permutation);
* if `n - 1` points lie on the convex hull (`h = n - 1`, one interior point), then `P` admits the
  canonical wheel triangulation (faces `{n - 1, j, (j + 1) % (n - 1)}` for `0 <= j < n - 1` with
  the unique interior point labeled `n - 1`).

Because the abstract triangulation depends only on `(n, h)`, the glue pairs any two sets `P, Q`
immediately via `phi = psi_P.trans psi_Q.symm`. -/
def H1 : Prop :=
  (∀ (n : ℕ) (P : Fin n → ℝ × ℝ), 4 ≤ n → GeneralPosition P → (∀ i, OnHull P i) →
    ∃ (G : SimpleGraph (Fin n)) (ψ : Equiv.Perm (Fin n)), IsTriangulation P G ∧
      ∀ a b c : Fin n, Face P G a b c ↔
        ∃ j : ℕ, 1 ≤ j ∧ j + 1 < n ∧
          ({(ψ a).1, (ψ b).1, (ψ c).1} : Finset ℕ) = {0, j, j + 1}) ∧
  (∀ (n : ℕ) (P : Fin n → ℝ × ℝ), 4 ≤ n → GeneralPosition P →
    (∀ i : Fin n, OnHull P i ↔ i.1 < n - 1) →
    ∃ (G : SimpleGraph (Fin n)) (ψ : Equiv.Perm (Fin n)), IsTriangulation P G ∧
      (∀ i : Fin n, OnHull P i ↔ (ψ i).1 < n - 1) ∧
      ∀ a b c : Fin n, Face P G a b c ↔
        ∃ j : ℕ, j < n - 1 ∧
          ({(ψ a).1, (ψ b).1, (ψ c).1} : Finset ℕ) = {n - 1, j, (j + 1) % (n - 1)})

/-- **Few interior points (`k = n - h in {2, 3}`, PROVED: Aichholzer–Aurenhammer–Hurtado–Krasser,
TCS 296, 2003).** Any two normalized general-position `n`-point sets `P, Q` whose hull vertices are
indexed by `{0, ..., h - 1}` with `3 <= h` and `n - h in {2, 3}` admit compatible triangulations. -/
def H2 : Prop :=
  ∀ (n h : ℕ) (P Q : Fin n → ℝ × ℝ), 3 ≤ h → (h + 2 = n ∨ h + 3 = n) →
    GeneralPosition P → GeneralPosition Q →
    (∀ i : Fin n, OnHull P i ↔ i.1 < h) → (∀ i : Fin n, OnHull Q i ↔ i.1 < h) →
    ∃ (G H : SimpleGraph (Fin n)) (φ : Equiv.Perm (Fin n)), IsTriangulation P G ∧
      IsTriangulation Q H ∧ (∀ a b c, Face P G a b c ↔ Face Q H (φ a) (φ b) (φ c)) ∧
      ∀ i, OnHull P i ↔ OnHull Q (φ i)

/-- **General interior core (`k = n - h >= 4`, THE EXACT OPEN CORE of TOPP #38).** Any two
normalized general-position `n`-point sets `P, Q` whose hull vertices are indexed by
`{0, ..., h - 1}` with `3 <= h` and at least `4` interior points (`h + 4 <= n`, hence `n >= 7`)
admit compatible triangulations. -/
def H3 : Prop :=
  ∀ (n h : ℕ) (P Q : Fin n → ℝ × ℝ), 3 ≤ h → h + 4 ≤ n →
    GeneralPosition P → GeneralPosition Q →
    (∀ i : Fin n, OnHull P i ↔ i.1 < h) → (∀ i : Fin n, OnHull Q i ↔ i.1 < h) →
    ∃ (G H : SimpleGraph (Fin n)) (φ : Equiv.Perm (Fin n)), IsTriangulation P G ∧
      IsTriangulation Q H ∧ (∀ a b c, Face P G a b c ↔ Face Q H (φ a) (φ b) (φ c)) ∧
      ∀ i, OnHull P i ↔ OnHull Q (φ i)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_e_topp38_compatible_tri.main := by
  rintro ⟨h1_fan, h1_wheel⟩ h2 h3 n P Q hP hQ hhull
  by_cases hn3 : n ≤ 3
  · exact solve_le_three hn3 hP hQ
  · have hn4 : 4 ≤ n := by omega
    set h : ℕ := {i | OnHull P i}.ncard with hh_def
    have hhP : {i | OnHull P i}.ncard = h := rfl
    have hhQ : {i | OnHull Q i}.ncard = h := hhull.symm
    have hh3 : 3 ≤ h := three_le_hull_card (by omega) hP
    have hhn : h ≤ n := by
      classical
      calc h = {i | OnHull P i}.ncard := rfl
        _ ≤ (Finset.univ : Finset (Fin n)).card := by
            rw [← Set.ncard_coe_finset]
            exact Set.ncard_le_ncard (t := ((Finset.univ : Finset (Fin n)) : Set (Fin n)))
              (fun x _ => Finset.mem_univ x)
        _ = n := Finset.card_fin n
    obtain ⟨σP, hσP⟩ := exists_perm_normalize_hull P hhP
    obtain ⟨σQ, hσQ⟩ := exists_perm_normalize_hull Q hhQ
    let P' : Fin n → ℝ × ℝ := P ∘ σP
    let Q' : Fin n → ℝ × ℝ := Q ∘ σQ
    have hP' : GeneralPosition P' := generalPosition_comp_perm σP hP
    have hQ' : GeneralPosition Q' := generalPosition_comp_perm σQ hQ
    suffices hcompat' : ∃ (G' H' : SimpleGraph (Fin n)) (φ' : Equiv.Perm (Fin n)),
        IsTriangulation P' G' ∧ IsTriangulation Q' H' ∧
        (∀ a b c, Face P' G' a b c ↔ Face Q' H' (φ' a) (φ' b) (φ' c)) ∧
        ∀ i, OnHull P' i ↔ OnHull Q' (φ' i) by
      obtain ⟨G', H', φ', hG', hH', hF', hO'⟩ := hcompat'
      let G : SimpleGraph (Fin n) := G'.comap σP.symm
      let H : SimpleGraph (Fin n) := H'.comap σQ.symm
      let φ : Equiv.Perm (Fin n) := σP.symm.trans (φ'.trans σQ)
      have hP_eq : P' ∘ σP.symm = P := by funext i; simp [P']
      have hQ_eq : Q' ∘ σQ.symm = Q := by funext i; simp [Q']
      refine ⟨G, H, φ, ?_, ?_, ?_, ?_⟩
      · have := (isTriangulation_comap_perm (P := P') (G := G') σP.symm).mpr hG'
        rwa [hP_eq] at this
      · have := (isTriangulation_comap_perm (P := Q') (G := H') σQ.symm).mpr hH'
        rwa [hQ_eq] at this
      · intro a b c
        have h1 := face_comap_perm (P := P') (G := G') σP.symm a b c
        rw [hP_eq] at h1
        have h2 := face_comap_perm (P := Q') (G := H') σQ.symm (φ a) (φ b) (φ c)
        rw [hQ_eq] at h2
        rw [h1, h2]
        simpa [φ] using hF' (σP.symm a) (σP.symm b) (σP.symm c)
      · intro i
        have h1 := onHull_comp_perm P' σP.symm i
        rw [hP_eq] at h1
        have h2 := onHull_comp_perm Q' σQ.symm (φ i)
        rw [hQ_eq] at h2
        rw [h1, h2]
        simpa [φ] using hO' (σP.symm i)
    by_cases hk0 : h = n
    · have hallP : ∀ i, OnHull P' i := fun i => (hσP i).mpr (by rw [hk0]; exact i.isLt)
      have hallQ : ∀ i, OnHull Q' i := fun i => (hσQ i).mpr (by rw [hk0]; exact i.isLt)
      obtain ⟨G', ψP, hG', hFP⟩ := h1_fan n P' hn4 hP' hallP
      obtain ⟨H', ψQ, hH', hFQ⟩ := h1_fan n Q' hn4 hQ' hallQ
      let φ' : Equiv.Perm (Fin n) := ψP.trans ψQ.symm
      refine ⟨G', H', φ', hG', hH', fun a b c => ?_, fun i => iff_of_true (hallP i) (hallQ (φ' i))⟩
      rw [hFP a b c, hFQ (φ' a) (φ' b) (φ' c)]
      simp [φ']
    · by_cases hk1 : h + 1 = n
      · have hh_eq : h = n - 1 := by omega
        have hP1 : ∀ i : Fin n, OnHull P' i ↔ i.1 < n - 1 := fun i => by
          rw [hσP i, hh_eq]
        have hQ1 : ∀ i : Fin n, OnHull Q' i ↔ i.1 < n - 1 := fun i => by
          rw [hσQ i, hh_eq]
        obtain ⟨G', ψP, hG', hOP, hFP⟩ := h1_wheel n P' hn4 hP' hP1
        obtain ⟨H', ψQ, hH', hOQ, hFQ⟩ := h1_wheel n Q' hn4 hQ' hQ1
        let φ' : Equiv.Perm (Fin n) := ψP.trans ψQ.symm
        refine ⟨G', H', φ', hG', hH', fun a b c => ?_, fun i => ?_⟩
        · rw [hFP a b c, hFQ (φ' a) (φ' b) (φ' c)]
          simp [φ']
        · rw [hOP i, hOQ (φ' i)]
          simp [φ']
      · by_cases hk23 : h + 2 = n ∨ h + 3 = n
        · exact h2 n h P' Q' hh3 hk23 hP' hQ' hσP hσQ
        · exact h3 n h P' Q' hh3 (by omega) hP' hQ' hσP hσQ

end OMA.R_e_topp38_compatible_tri_R1
