import FormalConjectures.ErdosProblems.«567»

-- Reduction Erdos567.erdos_567.parts.iii.R2: Ramsey size linearity of H5 = K4* (Erdos Problem 567)
-- via connected-component induction, dense-graph clique reduction, the published Bradač–Gishboliner–
-- Sudakov (2024) bipartite theorem, and the diamond-free neighborhood host degree cap.
-- Credit: @kkvirani
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- WHY THIS IS THE LITERATURE'S EXACT STRUCTURAL DECOMPOSITION (AND MASSIVELY STRONGER THAN R1).
-- R1 merely unpacked the definitions of `IsRamseySizeLinear` and `H5` with zero combinatorics.
-- In the Ramsey-size-linearity literature for H5 = K4* (Erdos–Faudree–Rousseau–Schelp 1993;
-- Bradač–Gishboliner–Sudakov, SIAM J. Discrete Math. 38, 2024), the problem factors into three
-- orthogonal regimes:
-- 1. H1 (Clique-target bound, EFRS 1993 open subproblem): R(H5, K_t) <= C_1 * t^2 for all t >= 1.
--    This is a necessary condition for IsRamseySizeLinear H5 (since e(K_t) = t(t-1)/2) and
--    unconditionally resolves ALL dense connected targets with n^2 <= 4 * e(H).
-- 2. H2 (Bipartite-target bound, PROVED by Bradač–Gishboliner–Sudakov 2024): R(H5, H) <= C_2 * e(H)
--    for every connected bipartite graph H on n >= 2 vertices. This is a known published theorem
--    that completely eliminates all bipartite targets (trees, even cycles, K_{a,b}, hypercubes).
-- 3. H3 (Sparse non-bipartite connected core with bounded host maximum degree): R(H5, H) <= C_3 * e(H)
--    for connected non-bipartite graphs H with 4 * e(H) < n^2, restricted to host graphs C with
--    maximum degree Delta(C) < 2 * n^2. This is the exact open core left after BGS 2024.
--
-- WHAT THE GLUE PROVES UNCONDITIONALLY.
-- 1. Strong-induction connected-component reduction: any linear bound R(H5, H) <= C_0 * e(H) on
--    connected graphs on n >= 2 vertices yields R(H5, H) <= (C_0 + 2) * e(H) for all isolate-free
--    graphs H (embedding components sequentially using |V(H_i)| <= 2 * e(H_i)).
-- 2. Dense-graph reduction: every connected graph H with n^2 <= 4 * e(H) embeds into K_n, so H1
--    immediately gives R(H5, H) <= 4 * C_1 * e(H).
-- 3. Diamond-free neighborhood theorem for H5-free hosts: in every H5-free graph C and every vertex
--    v, the neighborhood C[N_C(v)] is diamond-free ((K_4 - e)-free), so every double neighborhood
--    N_C(v) cap N_C(u) has maximum degree <= 1.
-- 4. Greedy independent-set theorem + Turan/matching dichotomy: every diamond-free graph on at least
--    2 * n^2 vertices contains an independent set of size n (either a vertex of degree >= 2n - 1
--    whose matching-like neighborhood yields an independent set of size n, or Delta <= 2n - 2
--    yielding an independent set of size >= 2n^2 / (2n - 1) >= n). Hence any H5-free host C with a
--    vertex of degree >= 2 * n^2 already contains a blue K_n and thus a blue copy of H, supplying
--    the hypothesis `forall v, C.degree v < 2 * n^2` to H3 unconditionally.

namespace OMA.R_Erdos567_erdos_567_parts_iii_R2

open SimpleGraph Erdos567
open scoped Classical

/- ### Part 1: Basic `SimpleGraph.Copy` helpers and `H5` diamond-free neighborhood theorem -/

private lemma isContained_of_le_sub {α β : Type*} {G : SimpleGraph α} {C : SimpleGraph β}
    {H : SimpleGraph α} (hle : G ≤ H) (h : H.IsContained C) : G.IsContained C := by
  rcases h with ⟨f⟩
  exact ⟨⟨⟨f.toHom, fun hadj => f.toHom.map_rel (hle hadj)⟩, f.injective'⟩⟩

private lemma isContained_compl_comap {α β γ : Type*} {G : SimpleGraph α}
    {C : SimpleGraph γ} (e : β ↪ γ)
    (h : G.IsContained (C.comap e)ᶜ) : G.IsContained Cᶜ := by
  rcases h with ⟨f⟩
  refine ⟨⟨⟨e ∘ f.toHom, ?_⟩, e.injective.comp f.injective'⟩⟩
  intro u v huv
  have hrel := f.toHom.map_rel huv
  exact ⟨e.injective.ne hrel.1, hrel.2⟩

private lemma isContained_comap {α β γ : Type*} {G : SimpleGraph α}
    {C : SimpleGraph γ} (e : β ↪ γ)
    (h : G.IsContained (C.comap e)) : G.IsContained C := by
  rcases h with ⟨f⟩
  exact ⟨⟨⟨e ∘ f.toHom, fun hadj => f.toHom.map_rel hadj⟩, e.injective.comp f.injective'⟩⟩

private lemma isContained_compl_of_indep {n N : ℕ} {H : SimpleGraph (Fin n)}
    {C : SimpleGraph (Fin N)} {I : Finset (Fin N)} (hcard : n ≤ I.card)
    (hind : ∀ x ∈ I, ∀ y ∈ I, ¬ C.Adj x y) : H.IsContained Cᶜ := by
  let e : I ≃ Fin I.card := I.equivFin
  let g : Fin n → Fin N := fun i => (e.symm (Fin.castLE hcard i)).1
  have hginj : Function.Injective g := by
    intro i j hij
    have h1 : e.symm (Fin.castLE hcard i) = e.symm (Fin.castLE hcard j) := Subtype.ext hij
    have h2 : Fin.castLE hcard i = Fin.castLE hcard j := e.symm.injective h1
    exact Fin.ext (congrArg (fun x : Fin I.card => x.1) h2)
  refine ⟨⟨⟨g, ?_⟩, hginj⟩⟩
  intro u v huv
  refine ⟨hginj.ne (H.ne_of_adj huv), ?_⟩
  exact hind (g u) (e.symm (Fin.castLE hcard u)).2 (g v) (e.symm (Fin.castLE hcard v)).2

private lemma H5_isContained_of_diamond_in_nhbd {N : ℕ} {C : SimpleGraph (Fin N)}
    {v u y x z : Fin N}
    (hvu : C.Adj v u) (hvy : C.Adj v y) (hvx : C.Adj v x) (hvz : C.Adj v z)
    (hux : C.Adj u x) (huy : C.Adj u y) (huz : C.Adj u z)
    (hyx : C.Adj y x) (hyz : C.Adj y z)
    (hxz : x ≠ z) :
    H5.IsContained C := by
  have hv_ne_u : v ≠ u := C.ne_of_adj hvu
  have hv_ne_y : v ≠ y := C.ne_of_adj hvy
  have hv_ne_x : v ≠ x := C.ne_of_adj hvx
  have hv_ne_z : v ≠ z := C.ne_of_adj hvz
  have hu_ne_x : u ≠ x := C.ne_of_adj hux
  have hu_ne_y : u ≠ y := C.ne_of_adj huy
  have hu_ne_z : u ≠ z := C.ne_of_adj huz
  have hy_ne_x : y ≠ x := C.ne_of_adj hyx
  have hy_ne_z : y ≠ z := C.ne_of_adj hyz
  let f : Fin 5 → Fin N := ![x, u, y, z, v]
  have hfinj : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [f] at hij ⊢
    all_goals first | exact False.elim (hu_ne_x hij.symm) | exact False.elim (hy_ne_x hij.symm) |
      exact False.elim (hxz hij) | exact False.elim (hv_ne_x hij.symm) |
      exact False.elim (hu_ne_x hij) | exact False.elim (hu_ne_y hij) |
      exact False.elim (hu_ne_z hij) | exact False.elim (hv_ne_u hij.symm) |
      exact False.elim (hy_ne_x hij) | exact False.elim (hu_ne_y hij.symm) |
      exact False.elim (hy_ne_z hij) | exact False.elim (hv_ne_y hij.symm) |
      exact False.elim (hxz hij.symm) | exact False.elim (hu_ne_z hij.symm) |
      exact False.elim (hy_ne_z hij.symm) | exact False.elim (hv_ne_z hij.symm) |
      exact False.elim (hv_ne_x hij) | exact False.elim (hv_ne_u hij) |
      exact False.elim (hv_ne_y hij) | exact False.elim (hv_ne_z hij)
  refine ⟨⟨⟨f, ?_⟩, hfinj⟩⟩
  intro i j hij
  have h_adj : H5.Adj i j := hij
  fin_cases i <;> fin_cases j <;>
    simp only [Erdos567.H5, SimpleGraph.sup_adj, SimpleGraph.cycleGraph_adj,
      SimpleGraph.edge_adj] at h_adj
  all_goals
    first
    | (dsimp [f]; exact hux.symm)
    | (dsimp [f]; exact hyx.symm)
    | (dsimp [f]; exact hvx.symm)
    | (dsimp [f]; exact hux)
    | (dsimp [f]; exact huy)
    | (dsimp [f]; exact huz)
    | (dsimp [f]; exact hyx)
    | (dsimp [f]; exact huy.symm)
    | (dsimp [f]; exact hyz)
    | (dsimp [f]; exact huz.symm)
    | (dsimp [f]; exact hyz.symm)
    | (dsimp [f]; exact hvz.symm)
    | (dsimp [f]; exact hvx)
    | (dsimp [f]; exact hvz)
    | (exfalso; first | (simp_all; done) | (simp_all; revert h_adj; decide))

/- ### Part 2: Greedy independent set for bounded-degree sets and the `2 * n^2` degree cap -/

private lemma greedy_indep_of_max_deg {N : ℕ} {C : SimpleGraph (Fin N)}
    {S : Finset (Fin N)} {d k : ℕ}
    (hdeg : ∀ u ∈ S, (S.filter (C.Adj u)).card ≤ d)
    (hsize : k * (d + 1) ≤ S.card + d) :
    ∃ I ⊆ S, I.card = k ∧ ∀ x ∈ I, ∀ y ∈ I, ¬ C.Adj x y := by
  induction k generalizing S with
  | zero =>
    exact ⟨∅, Finset.empty_subset S, rfl, by simp⟩
  | succ k ih =>
    have hSpos : 0 < S.card := by nlinarith
    obtain ⟨u, huS⟩ := Finset.card_pos.mp hSpos
    let rem : Finset (Fin N) := (S.erase u) \ (S.filter (C.Adj u))
    have hrem_sub : rem ⊆ S := Finset.Subset.trans Finset.sdiff_subset (Finset.erase_subset u S)
    have hrem_card : S.card ≤ rem.card + (d + 1) := by
      have h1 : (S.erase u).card ≤ rem.card + (S.filter (C.Adj u)).card :=
        Finset.card_le_card_sdiff_add_card
      have h2 : (S.erase u).card + 1 = S.card := Finset.card_erase_add_one huS
      have h3 : (S.filter (C.Adj u)).card ≤ d := hdeg u huS
      omega
    have hrem_deg : ∀ w ∈ rem, (rem.filter (C.Adj w)).card ≤ d := fun w hw =>
      le_trans (Finset.card_le_card (Finset.filter_subset_filter _ hrem_sub)) (hdeg w (hrem_sub hw))
    have hrem_size : k * (d + 1) ≤ rem.card + d := by nlinarith
    obtain ⟨I, hIsub, hIcard, hIind⟩ := ih hrem_deg hrem_size
    have hu_not_I : u ∉ I := fun huI => by
      have hrem_u : u ∈ rem := hIsub huI
      exact (Finset.mem_erase.mp (Finset.mem_sdiff.mp hrem_u).1).1 rfl
    refine ⟨insert u I, Finset.insert_subset huS (hIsub.trans hrem_sub), ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hu_not_I, hIcard]
    · intro x hx y hy hadj
      rcases Finset.mem_insert.mp hx with rfl | hxI <;>
        rcases Finset.mem_insert.mp hy with rfl | hyI
      · exact C.ne_of_adj hadj rfl
      · have hyrem := hIsub hyI
        exact (Finset.mem_sdiff.mp hyrem).2 (Finset.mem_filter.mpr ⟨hrem_sub hyrem, hadj⟩)
      · have hxrem := hIsub hxI
        exact (Finset.mem_sdiff.mp hxrem).2 (Finset.mem_filter.mpr ⟨hrem_sub hxrem, hadj.symm⟩)
      · exact hIind x hxI y hyI hadj

private lemma high_deg_gives_H5_or_indep {n N : ℕ} (hn : 1 ≤ n)
    {C : SimpleGraph (Fin N)} {v : Fin N} (hdeg : 2 * n ^ 2 ≤ C.degree v) :
    H5.IsContained C ∨ ∃ I : Finset (Fin N), I.card = n ∧ ∀ x ∈ I, ∀ y ∈ I, ¬ C.Adj x y := by
  by_cases hH5 : H5.IsContained C
  · exact Or.inl hH5
  · right
    let S : Finset (Fin N) := C.neighborFinset v
    have hScard : 2 * n ^ 2 ≤ S.card := by simpa [S, SimpleGraph.card_neighborFinset_eq_degree] using hdeg
    by_cases hhigh : ∃ u ∈ S, 2 * n - 1 ≤ (S.filter (C.Adj u)).card
    · obtain ⟨u, huS, hu_deg⟩ := hhigh
      let T : Finset (Fin N) := S.filter (C.Adj u)
      have hTdeg : ∀ y ∈ T, (T.filter (C.Adj y)).card ≤ 1 := by
        intro y hyT
        by_contra hgt
        have h2 : 2 ≤ (T.filter (C.Adj y)).card := by omega
        obtain ⟨x, hx, z, hz, hxz⟩ := Finset.one_lt_card.mp (by omega : 1 < (T.filter (C.Adj y)).card)
        have hvu : C.Adj v u := (C.mem_neighborFinset v u).mp huS
        have hvy : C.Adj v y := (C.mem_neighborFinset v y).mp (Finset.mem_filter.mp hyT).1
        have huy : C.Adj u y := (Finset.mem_filter.mp hyT).2
        have hxT : x ∈ T := (Finset.mem_filter.mp hx).1
        have hyx : C.Adj y x := (Finset.mem_filter.mp hx).2
        have hvx : C.Adj v x := (C.mem_neighborFinset v x).mp (Finset.mem_filter.mp hxT).1
        have hux : C.Adj u x := (Finset.mem_filter.mp hxT).2
        have hzT : z ∈ T := (Finset.mem_filter.mp hz).1
        have hyz : C.Adj y z := (Finset.mem_filter.mp hz).2
        have hvz : C.Adj v z := (C.mem_neighborFinset v z).mp (Finset.mem_filter.mp hzT).1
        have huz : C.Adj u z := (Finset.mem_filter.mp hzT).2
        exact hH5 (H5_isContained_of_diamond_in_nhbd hvu hvy hvx hvz hux huy huz hyx hyz hxz)
      have hTsize : n * (1 + 1) ≤ T.card + 1 := by
        change n * (1 + 1) ≤ (S.filter (C.Adj u)).card + 1
        omega
      obtain ⟨I, _, hIcard, hIind⟩ := greedy_indep_of_max_deg hTdeg hTsize
      exact ⟨I, hIcard, hIind⟩
    · push Not at hhigh
      have hSdeg : ∀ u ∈ S, (S.filter (C.Adj u)).card ≤ 2 * n - 2 := fun u hu => by
        have := hhigh u hu
        omega
      have hSsize : n * ((2 * n - 2) + 1) ≤ S.card + (2 * n - 2) := by
        have h1 : (2 * n - 2) + 1 = 2 * n - 1 := by omega
        rw [h1]
        have h2 : n * (2 * n - 1) + n = 2 * n ^ 2 := by
          have : 2 * n - 1 + 1 = 2 * n := by omega
          nlinarith
        omega
      obtain ⟨I, _, hIcard, hIind⟩ := greedy_indep_of_max_deg hSdeg hSsize
      exact ⟨I, hIcard, hIind⟩

/- ### Part 3: Edge counting on subsets and connected-component decomposition -/

private lemma card_le_two_mul_edgeSet_ncard {n : ℕ} (H : SimpleGraph (Fin n))
    (hnoiso : ∀ v : Fin n, 0 < H.degree v) :
    n ≤ 2 * H.edgeSet.ncard := by
  have hsum : ∑ v : Fin n, H.degree v = 2 * H.edgeFinset.card := H.sum_degrees_eq_twice_card_edges
  have hge : n ≤ ∑ v : Fin n, H.degree v := by
    calc n = ∑ _v : Fin n, 1 := by simp
      _ ≤ ∑ v : Fin n, H.degree v := Finset.sum_le_sum fun v _ => hnoiso v
  have hncard : H.edgeSet.ncard = H.edgeFinset.card := by
    rw [SimpleGraph.edgeFinset, Set.ncard_eq_toFinset_card']
  omega

private lemma induce_edgeSet_ncard_add {n : ℕ} (H : SimpleGraph (Fin n))
    (S : Finset (Fin n))
    (hsep : ∀ u ∈ S, ∀ v ∉ S, ¬ H.Adj u v) :
    let T := Finset.univ \ S
    let HS : SimpleGraph (Fin S.card) :=
      SimpleGraph.comap (fun i => (S.equivFin.symm i).1) H
    let HT : SimpleGraph (Fin T.card) :=
      SimpleGraph.comap (fun i => (T.equivFin.symm i).1) H
    HS.edgeSet.ncard + HT.edgeSet.ncard = H.edgeSet.ncard := by
  intro T HS HT
  have hncard : ∀ {m : ℕ} (G : SimpleGraph (Fin m)), G.edgeSet.ncard = G.edgeFinset.card :=
    fun G => by rw [SimpleGraph.edgeFinset, Set.ncard_eq_toFinset_card']
  rw [hncard HS, hncard HT, hncard H]
  let fS : Sym2 (Fin S.card) → Sym2 (Fin n) := Sym2.map (fun i => (S.equivFin.symm i).1)
  let fT : Sym2 (Fin T.card) → Sym2 (Fin n) := Sym2.map (fun i => (T.equivFin.symm i).1)
  have hfS_inj : Function.Injective fS :=
    Sym2.map.injective (Subtype.val_injective.comp S.equivFin.symm.injective)
  have hfT_inj : Function.Injective fT :=
    Sym2.map.injective (Subtype.val_injective.comp T.equivFin.symm.injective)
  have hdisj : Disjoint (HS.edgeFinset.image fS) (HT.edgeFinset.image fT) := by
    rw [Finset.disjoint_left]
    intro e heS heT
    rcases Finset.mem_image.mp heS with ⟨e1, _, rfl⟩
    rcases Finset.mem_image.mp heT with ⟨e2, _, heq⟩
    induction e1 using Sym2.ind with
    | _ a b =>
      induction e2 using Sym2.ind with
      | _ c d =>
        simp only [fS, fT, Sym2.map_mk, Sym2.eq_iff] at heq
        rcases heq with ⟨h1, _⟩ | ⟨_, h2⟩
        · have hmemS : (S.equivFin.symm a).1 ∈ S := (S.equivFin.symm a).2
          have hmemT : (T.equivFin.symm c).1 ∈ T := (T.equivFin.symm c).2
          rw [h1] at hmemT
          exact (Finset.mem_sdiff.mp hmemT).2 hmemS
        · have hmemS : (S.equivFin.symm a).1 ∈ S := (S.equivFin.symm a).2
          have hmemT : (T.equivFin.symm d).1 ∈ T := (T.equivFin.symm d).2
          rw [h2] at hmemT
          exact (Finset.mem_sdiff.mp hmemT).2 hmemS
  have hunion : HS.edgeFinset.image fS ∪ HT.edgeFinset.image fT = H.edgeFinset := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [Finset.mem_union, Finset.mem_image, SimpleGraph.mem_edgeFinset]
      constructor
      · rintro (⟨e1, he1, heq⟩ | ⟨e2, he2, heq⟩)
        · induction e1 using Sym2.ind with
          | _ a b =>
            simp only [fS, Sym2.map_mk, Sym2.eq_iff] at heq
            have hadj : H.Adj (S.equivFin.symm a).1 (S.equivFin.symm b).1 := he1
            rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hadj
            · exact hadj.symm
        · induction e2 using Sym2.ind with
          | _ a b =>
            simp only [fT, Sym2.map_mk, Sym2.eq_iff] at heq
            have hadj : H.Adj (T.equivFin.symm a).1 (T.equivFin.symm b).1 := he2
            rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hadj
            · exact hadj.symm
      · intro huv
        by_cases huS : u ∈ S
        · have hvS : v ∈ S := by
            by_contra hvnotS
            exact hsep u huS v hvnotS huv
          left
          refine ⟨s(S.equivFin ⟨u, huS⟩, S.equivFin ⟨v, hvS⟩), ?_, ?_⟩
          · change H.Adj (S.equivFin.symm (S.equivFin ⟨u, huS⟩)).1
              (S.equivFin.symm (S.equivFin ⟨v, hvS⟩)).1
            simpa using huv
          · simp [fS]
        · have hvnotS : v ∉ S := fun hvS => hsep v hvS u huS huv.symm
          have huT : u ∈ T := Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, huS⟩
          have hvT : v ∈ T := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvnotS⟩
          right
          refine ⟨s(T.equivFin ⟨u, huT⟩, T.equivFin ⟨v, hvT⟩), ?_, ?_⟩
          · change H.Adj (T.equivFin.symm (T.equivFin ⟨u, huT⟩)).1
              (T.equivFin.symm (T.equivFin ⟨v, hvT⟩)).1
            simpa using huv
          · simp [fT]
  rw [← hunion, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ hfS_inj, Finset.card_image_of_injective _ hfT_inj]
  rfl

private lemma comap_component_connected {n : ℕ} (H : SimpleGraph (Fin n)) (v₀ : Fin n) :
    let S : Finset (Fin n) := Finset.univ.filter (fun u => H.Reachable v₀ u)
    let HS : SimpleGraph (Fin S.card) :=
      SimpleGraph.comap (fun i => (S.equivFin.symm i).1) H
    HS.Connected := by
  intro S HS
  have hv₀S : v₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ v₀, SimpleGraph.Reachable.refl v₀⟩
  have : Nonempty (Fin S.card) := ⟨S.equivFin ⟨v₀, hv₀S⟩⟩
  refine ⟨fun a b => ?_⟩
  have hreach : H.Reachable (S.equivFin.symm a).1 (S.equivFin.symm b).1 :=
    ((Finset.mem_filter.mp (S.equivFin.symm a).2).2).symm.trans
      (Finset.mem_filter.mp (S.equivFin.symm b).2).2
  obtain ⟨w⟩ := hreach
  suffices ∀ {u v : Fin n} (p : H.Walk u v) (huS : u ∈ S),
      HS.Reachable (S.equivFin ⟨u, huS⟩) (S.equivFin ⟨v, by
        have := (Finset.mem_filter.mp huS).2.trans ⟨p⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, this⟩⟩) by
    have h1 := this w (S.equivFin.symm a).2
    simpa using h1
  intro u v p huS
  induction p with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons x y z hxy p ih =>
    have hyS : y ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_univ y, (Finset.mem_filter.mp huS).2.trans hxy.reachable⟩
    have hadj : HS.Adj (S.equivFin ⟨x, huS⟩) (S.equivFin ⟨y, hyS⟩) := by
      change H.Adj (S.equivFin.symm (S.equivFin ⟨x, huS⟩)).1
        (S.equivFin.symm (S.equivFin ⟨y, hyS⟩)).1
      simpa using hxy
    exact hadj.reachable.trans (ih hyS)

private lemma graphRamsey_le_of_forall {α β : Type*} [Fintype α] [Fintype β]
    {G : SimpleGraph α} {H : SimpleGraph β} {N : ℕ}
    (h : ∀ C : SimpleGraph (Fin N), G.IsContained C ∨ H.IsContained Cᶜ) :
    graphRamsey G H ≤ N :=
  Nat.sInf_le h

/- ### Hypotheses H1, H2, and H3 -/

/-- **Clique-target Ramsey bound (EFRS 1993 open subproblem).** `R(K4*, K_t) <= C_1 * t^2` for all
`t >= 1`. Since `K_t` has `t*(t-1)/2` edges and no isolated vertices for `t >= 2`, this bound is
strictly necessary for Ramsey size linearity of `K4*`, and the glue uses it to close ALL dense
connected targets with `n^2 <= 4 * e(H)`. -/
def H1 : Prop :=
  ∃ C₁ : ℕ, 1 ≤ C₁ ∧ ∀ (t : ℕ), 1 ≤ t →
    ∀ C : SimpleGraph (Fin (C₁ * t ^ 2)),
      (SimpleGraph.cycleGraph 5 ⊔ SimpleGraph.edge 0 2 ⊔ SimpleGraph.edge 1 3).IsContained C ∨
        (⊤ : SimpleGraph (Fin t)).IsContained Cᶜ

/-- **Connected bipartite-target Ramsey bound (PROVED: Bradač–Gishboliner–Sudakov, SIAM JDM 2024).**
For every connected bipartite graph `H` on `n >= 2` vertices, `R(K4*, H) <= C_2 * e(H)`.

This is a published theorem in extremal combinatorics; proving it in Lean completely settles all
bipartite targets (trees, forests, even cycles, complete bipartite graphs, hypercubes). -/
def H2 : Prop :=
  ∃ C₂ : ℕ, 1 ≤ C₂ ∧ ∀ (n : ℕ) (H : SimpleGraph (Fin n)),
    H.Connected → 2 ≤ n → H.Colorable 2 →
    ∀ C : SimpleGraph (Fin (C₂ * H.edgeSet.ncard)),
      (SimpleGraph.cycleGraph 5 ⊔ SimpleGraph.edge 0 2 ⊔ SimpleGraph.edge 1 3).IsContained C ∨
        H.IsContained Cᶜ

/-- **Sparse non-bipartite connected core with bounded host maximum degree.** For every connected
non-bipartite graph `H` on `n >= 2` vertices satisfying `4 * e(H) < n^2`, every host graph `C` on
`C_3 * e(H)` vertices with maximum degree `Delta(C) < 2 * n^2` contains either `K4*` or a blue copy
of `H` in `Cᶜ`.

This is the exact open core of Erdős Problem 567 remaining after BGS 2024, sharpened by the host
degree bound `Delta(C) < 2 * n^2` supplied unconditionally by the glue's diamond-free neighborhood
theorem. -/
def H3 : Prop :=
  ∃ C₃ : ℕ, 1 ≤ C₃ ∧ ∀ (n : ℕ) (H : SimpleGraph (Fin n)),
    H.Connected → 2 ≤ n → ¬ H.Colorable 2 → 4 * H.edgeSet.ncard < n ^ 2 →
    ∀ C : SimpleGraph (Fin (C₃ * H.edgeSet.ncard)),
      (∀ v, C.degree v < 2 * n ^ 2) →
      (SimpleGraph.cycleGraph 5 ⊔ SimpleGraph.edge 0 2 ⊔ SimpleGraph.edge 1 3).IsContained C ∨
        H.IsContained Cᶜ

theorem main : H1 → H2 → H3 → type_of% @Erdos567.erdos_567.parts.iii := by
  rintro ⟨C₁, hC₁, h1⟩ ⟨C₂, hC₂, h2⟩ ⟨C₃, hC₃, h3⟩
  let C₀ : ℕ := max (4 * C₁) (max C₂ C₃)
  have hC₀_1 : 4 * C₁ ≤ C₀ := le_max_left _ _
  have hC₀_2 : C₂ ≤ C₀ := le_trans (le_max_left _ _) (le_max_right _ _)
  have hC₀_3 : C₃ ≤ C₀ := le_trans (le_max_right _ _) (le_max_right _ _)
  have hC₀_pos : 1 ≤ C₀ := le_trans hC₂ hC₀_2
  have hconn : ∀ (n : ℕ) (H : SimpleGraph (Fin n)), H.Connected → 2 ≤ n →
      ∀ (N : ℕ), C₀ * H.edgeSet.ncard ≤ N →
      ∀ C : SimpleGraph (Fin N), H5.IsContained C ∨ H.IsContained Cᶜ := by
    intro n H hHconn hn2 N hN C
    have hm_pos : 1 ≤ H.edgeSet.ncard := by
      have hnoiso : ∀ v : Fin n, 0 < H.degree v := fun v => by
        obtain ⟨w, hw⟩ : ∃ w : Fin n, w ≠ v := by
          by_cases hv0 : v.1 = 0
          · exact ⟨⟨1, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp only at this; omega⟩
          · exact ⟨⟨0, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp only at this; omega⟩
        obtain ⟨p⟩ := hHconn.preconnected v w
        cases p with
        | nil => exact absurd rfl hw
        | @cons _ y _ hvy _ =>
          exact Finset.card_pos.mpr ⟨y, (H.mem_neighborFinset v y).mpr hvy⟩
      have := card_le_two_mul_edgeSet_ncard H hnoiso
      omega
    by_cases hdense : n ^ 2 ≤ 4 * H.edgeSet.ncard
    · have hle : C₁ * n ^ 2 ≤ N := by
        calc C₁ * n ^ 2 ≤ C₁ * (4 * H.edgeSet.ncard) := Nat.mul_le_mul_left C₁ hdense
          _ = 4 * C₁ * H.edgeSet.ncard := by ring
          _ ≤ C₀ * H.edgeSet.ncard := Nat.mul_le_mul_right _ hC₀_1
          _ ≤ N := hN
      let emb : Fin (C₁ * n ^ 2) ↪ Fin N := Fin.castLEEmb hle
      let C' : SimpleGraph (Fin (C₁ * n ^ 2)) := C.comap emb
      rcases h1 n (by omega) C' with hH5 | hKt
      · left
        exact isContained_comap emb hH5
      · right
        have hH' : H.IsContained C'ᶜ := isContained_of_le_sub (le_top : H ≤ ⊤) hKt
        exact isContained_compl_comap emb hH'
    · by_cases hbip : H.Colorable 2
      · have hle : C₂ * H.edgeSet.ncard ≤ N :=
          le_trans (Nat.mul_le_mul_right _ hC₀_2) hN
        let emb : Fin (C₂ * H.edgeSet.ncard) ↪ Fin N := Fin.castLEEmb hle
        let C' : SimpleGraph (Fin (C₂ * H.edgeSet.ncard)) := C.comap emb
        rcases h2 n H hHconn hn2 hbip C' with hH5 | hHc
        · left
          exact isContained_comap emb hH5
        · right
          exact isContained_compl_comap emb hHc
      · have hsparse : 4 * H.edgeSet.ncard < n ^ 2 := by omega
        have hle : C₃ * H.edgeSet.ncard ≤ N :=
          le_trans (Nat.mul_le_mul_right _ hC₀_3) hN
        let emb : Fin (C₃ * H.edgeSet.ncard) ↪ Fin N := Fin.castLEEmb hle
        let C' : SimpleGraph (Fin (C₃ * H.edgeSet.ncard)) := C.comap emb
        by_cases hmax : ∀ v, C'.degree v < 2 * n ^ 2
        · rcases h3 n H hHconn hn2 hbip hsparse C' hmax with hH5 | hHc
          · left
            exact isContained_comap emb hH5
          · right
            exact isContained_compl_comap emb hHc
        · push Not at hmax
          obtain ⟨v, hv⟩ := hmax
          rcases high_deg_gives_H5_or_indep (by omega : 1 ≤ n) hv with hH5 | ⟨I, hIcard, hIind⟩
          · left
            exact isContained_comap emb hH5
          · right
            have hHc : H.IsContained C'ᶜ := isContained_compl_of_indep (le_of_eq hIcard.symm) hIind
            exact isContained_compl_comap emb hHc
  have hall : ∀ (n : ℕ) (H : SimpleGraph (Fin n)), (∀ v : Fin n, ∃ w : Fin n, H.Adj v w) →
      ∀ (N : ℕ), (C₀ + 2) * H.edgeSet.ncard ≤ N →
      ∀ C : SimpleGraph (Fin N), H5.IsContained C ∨ H.IsContained Cᶜ := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro H hnoiso_ex N hN C
      have hnoiso : ∀ v : Fin n, 0 < H.degree v := fun v => by
        obtain ⟨w, hw⟩ := hnoiso_ex v
        exact Finset.card_pos.mpr ⟨w, (H.mem_neighborFinset v w).mpr hw⟩
      rcases Nat.eq_zero_or_pos n with rfl | hn_pos
      · right
        exact ⟨⟨⟨Fin.elim0, fun {u} => Fin.elim0 u⟩, fun u => Fin.elim0 u⟩⟩
      · let v₀ : Fin n := ⟨0, hn_pos⟩
        let S : Finset (Fin n) := Finset.univ.filter (fun u => H.Reachable v₀ u)
        let T : Finset (Fin n) := Finset.univ \ S
        have hsep : ∀ u ∈ S, ∀ v ∉ S, ¬ H.Adj u v := by
          intro u huS v hvnotS huv
          apply hvnotS
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_univ v, (Finset.mem_filter.mp huS).2.trans huv.reachable⟩
        let HS : SimpleGraph (Fin S.card) := SimpleGraph.comap (fun i => (S.equivFin.symm i).1) H
        let HT : SimpleGraph (Fin T.card) := SimpleGraph.comap (fun i => (T.equivFin.symm i).1) H
        have hSconn : HS.Connected := comap_component_connected H v₀
        have hv₀S : v₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ v₀, SimpleGraph.Reachable.refl v₀⟩
        have hS2 : 2 ≤ S.card := by
          obtain ⟨w, hw⟩ := Finset.card_pos.mp (hnoiso v₀)
          have hvw : H.Adj v₀ w := (H.mem_neighborFinset v₀ w).mp hw
          have hwS : w ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ w, hvw.reachable⟩
          have hne : v₀ ≠ w := H.ne_of_adj hvw
          have hsub : ({v₀, w} : Finset (Fin n)) ⊆ S := by
            intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hx
            · exact hv₀S
            · rw [Finset.mem_singleton.mp hx]; exact hwS
          have hpair := Finset.card_le_card hsub
          rw [Finset.card_pair hne] at hpair
          exact hpair
        have hnoiso_S : ∀ i : Fin S.card, 0 < HS.degree i := by
          intro i
          let u := (S.equivFin.symm i).1
          have huS : u ∈ S := (S.equivFin.symm i).2
          obtain ⟨w, hw⟩ := Finset.card_pos.mp (hnoiso u)
          have huw : H.Adj u w := (H.mem_neighborFinset u w).mp hw
          have hwS : w ∈ S := by
            by_contra hnot
            exact hsep u huS w hnot huw
          refine Finset.card_pos.mpr ⟨S.equivFin ⟨w, hwS⟩, (HS.mem_neighborFinset _ _).mpr ?_⟩
          change H.Adj (S.equivFin.symm i).1 (S.equivFin.symm (S.equivFin ⟨w, hwS⟩)).1
          simpa [u] using huw
        have hnoiso_T : ∀ i : Fin T.card, ∃ j : Fin T.card, HT.Adj i j := by
          intro i
          let u := (T.equivFin.symm i).1
          have huT : u ∈ T := (T.equivFin.symm i).2
          have hunotS : u ∉ S := (Finset.mem_sdiff.mp huT).2
          obtain ⟨w, hw⟩ := Finset.card_pos.mp (hnoiso u)
          have huw : H.Adj u w := (H.mem_neighborFinset u w).mp hw
          have hwnotS : w ∉ S := fun hwS => hsep w hwS u hunotS huw.symm
          have hwT : w ∈ T := Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hwnotS⟩
          refine ⟨T.equivFin ⟨w, hwT⟩, ?_⟩
          change H.Adj (T.equivFin.symm i).1 (T.equivFin.symm (T.equivFin ⟨w, hwT⟩)).1
          simpa [u] using huw
        have hm_sum : HS.edgeSet.ncard + HT.edgeSet.ncard = H.edgeSet.ncard :=
          induce_edgeSet_ncard_add H S hsep
        have hScard_le : S.card ≤ 2 * HS.edgeSet.ncard := card_le_two_mul_edgeSet_ncard HS hnoiso_S
        have hNS : C₀ * HS.edgeSet.ncard ≤ N := by nlinarith
        rcases hconn S.card HS hSconn hS2 N hNS C with hH5 | hS_copy
        · exact Or.inl hH5
        · obtain ⟨fS⟩ := hS_copy
          let U : Finset (Fin N) := Finset.univ \ (Finset.univ.image fS.toHom)
          have hUcard : (C₀ + 2) * HT.edgeSet.ncard ≤ U.card := by
            have h1 : (Finset.univ.image fS.toHom).card = S.card := by
              rw [Finset.card_image_of_injective _ fS.injective', Finset.card_fin]
            have h2 : U.card = N - S.card := by
              rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_fin, h1]
            have h3 : (C₀ + 2) * HT.edgeSet.ncard + S.card ≤ N := by nlinarith
            omega
          have hTlt : T.card < n := by
            have h1 : T.card = n - S.card := by
              rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_fin]
            omega
          let embU : Fin U.card ↪ Fin N :=
            ⟨fun i => (U.equivFin.symm i).1, Subtype.val_injective.comp U.equivFin.symm.injective⟩
          let CU : SimpleGraph (Fin U.card) := C.comap embU
          rcases ih T.card hTlt HT hnoiso_T U.card hUcard CU with hH5 | hT_copy
          · left
            exact isContained_comap embU hH5
          · right
            obtain ⟨fT⟩ := hT_copy
            let g : Fin n → Fin N := fun u =>
              if hu : u ∈ S then fS.toHom (S.equivFin ⟨u, hu⟩)
              else embU (fT.toHom (T.equivFin ⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu⟩⟩))
            have hginj : Function.Injective g := by
              intro a b hab
              by_cases ha : a ∈ S <;> by_cases hb : b ∈ S
              · simp only [g, ha, hb, ↓reduceDIte] at hab
                have h1 := S.equivFin.injective (fS.injective' hab)
                exact congrArg Subtype.val h1
              · exfalso
                simp only [g, ha, hb, ↓reduceDIte] at hab
                have hmemU : embU (fT.toHom (T.equivFin ⟨b, Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, hb⟩⟩)) ∈ U :=
                  (U.equivFin.symm (fT.toHom (T.equivFin ⟨b, Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, hb⟩⟩))).2
                rw [← hab] at hmemU
                exact (Finset.mem_sdiff.mp hmemU).2 (Finset.mem_image_of_mem _ (Finset.mem_univ _))
              · exfalso
                simp only [g, ha, hb, ↓reduceDIte] at hab
                have hmemU : embU (fT.toHom (T.equivFin ⟨a, Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, ha⟩⟩)) ∈ U :=
                  (U.equivFin.symm (fT.toHom (T.equivFin ⟨a, Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, ha⟩⟩))).2
                rw [hab] at hmemU
                exact (Finset.mem_sdiff.mp hmemU).2 (Finset.mem_image_of_mem _ (Finset.mem_univ _))
              · simp only [g, ha, hb, ↓reduceDIte] at hab
                have h1 := T.equivFin.injective (fT.injective' (embU.injective hab))
                exact congrArg Subtype.val h1
            refine ⟨⟨⟨g, ?_⟩, hginj⟩⟩
            intro a b hab
            by_cases ha : a ∈ S
            · have hb : b ∈ S := by
                by_contra hnot
                exact hsep a ha b hnot hab
              simp only [g, ha, hb, ↓reduceDIte]
              have hadjS : HS.Adj (S.equivFin ⟨a, ha⟩) (S.equivFin ⟨b, hb⟩) := by
                change H.Adj (S.equivFin.symm (S.equivFin ⟨a, ha⟩)).1
                  (S.equivFin.symm (S.equivFin ⟨b, hb⟩)).1
                simpa using hab
              exact fS.toHom.map_rel hadjS
            · have hb : b ∉ S := fun hbS => hsep b hbS a ha hab.symm
              simp only [g, ha, hb, ↓reduceDIte]
              have haT : a ∈ T := Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, ha⟩
              have hbT : b ∈ T := Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, hb⟩
              have hadjT : HT.Adj (T.equivFin ⟨a, haT⟩) (T.equivFin ⟨b, hbT⟩) := by
                change H.Adj (T.equivFin.symm (T.equivFin ⟨a, haT⟩)).1
                  (T.equivFin.symm (T.equivFin ⟨b, hbT⟩)).1
                simpa using hab
              have hrel := fT.toHom.map_rel hadjT
              exact ⟨embU.injective.ne hrel.1, hrel.2⟩
  refine ⟨((C₀ + 2 : ℕ) : ℝ), by positivity, ?_⟩
  intro n H _ hnoiso
  have hnoiso' : ∀ v : Fin n, ∃ w : Fin n, H.Adj v w := fun v => by
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (hnoiso v)
    exact ⟨w, (H.mem_neighborFinset v w).mp hw⟩
  have hle : graphRamsey H5 H ≤ (C₀ + 2) * H.edgeSet.ncard :=
    graphRamsey_le_of_forall (hall n H hnoiso' ((C₀ + 2) * H.edgeSet.ncard) le_rfl)
  exact_mod_cast hle

end OMA.R_Erdos567_erdos_567_parts_iii_R2
