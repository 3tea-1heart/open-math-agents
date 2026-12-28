import OMAReductions.R_wp_1_factorization_conjecture_R1_H2_R1_H2_R1_H2_R1

-- Credit: @bigdegenenergy
-- Remove perfect matchings down to a single degree per order. Deletion can
-- create an exceptional graph, so we handle those graphs at the boundary.
-- H3 retains the original exclusions, has just one degree per order, and
-- when n is even also excludes every balanced cut that is a matching.
-- The Tutte argument and degree induction are adapted from @PandaWill,
-- wp-1-factorization-conjecture.R2. Use the R1 pair coloring lemma.

namespace OMA.R_wp_1_factorization_conjecture_R1_H2_R1_H2_R1_H2_R1_H1_R1

open SimpleGraph
open OMA.R_wp_1_factorization_conjecture_R1 (coloring_of_pair)

/-- the odd components of a finite graph have total size at most the number of vertices -/
lemma sum_components_le {W : Type*} [Fintype W] (H : SimpleGraph W) [Fintype H.ConnectedComponent]
    (S : Finset H.ConnectedComponent) :
    ∑ c ∈ S, c.supp.ncard ≤ Fintype.card W := by
  classical
  have h1 : ∑ c ∈ S, c.supp.ncard ≤
      ∑ c : H.ConnectedComponent, c.supp.ncard :=
    Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have h2 : ∑ c : H.ConnectedComponent, c.supp.ncard = Fintype.card W := by
    rw [← (set_fintype_card_eq_univ_iff _).mpr H.iUnion_connectedComponentSupp,
      ← Set.toFinset_card, Set.toFinset_iUnion ConnectedComponent.supp]
    rw [Finset.card_biUnion
      (fun x _ y _ hxy ↦ Set.disjoint_toFinset.mpr (pairwise_disjoint_supp_connectedComponent _ hxy))]
    simp_rw [← Set.ncard_eq_toFinset_card']
  omega

theorem exists_isPerfectMatching_of_minDegree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hev : Even (Fintype.card V))
    (hδ : ∀ v, Fintype.card V ≤ 2 * G.degree v) :
    ∃ M : G.Subgraph, M.IsPerfectMatching := by
  classical
  rw [tutte]
  intro u hu
  unfold IsTutteViolator at hu
  set N := Fintype.card V
  set H := ((⊤ : G.Subgraph).deleteVerts u).coe
  set s := u.ncard
  set z := H.oddComponents.ncard
  -- vertex type of H
  have hverts : ((⊤ : G.Subgraph).deleteVerts u).verts = Set.univ \ u := by
    simp [Subgraph.verts_top]
  have hcardW : Fintype.card ((⊤ : G.Subgraph).deleteVerts u).verts = N - s := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, hverts, Set.ncard_sdiff (Set.subset_univ _),
      Set.ncard_univ, Nat.card_eq_fintype_card]
  have hsN : s ≤ N := by
    have := Set.ncard_le_ncard (Set.subset_univ u)
    rwa [Set.ncard_univ, Nat.card_eq_fintype_card] at this
  obtain ⟨D, hD⟩ := id hev
  have hδ' : ∀ v, D ≤ G.degree v := fun v => by have := hδ v; omega
  -- each component has size ≥ δ + 1 - s
  have hcomp : ∀ c : H.ConnectedComponent, D + 1 ≤ c.supp.ncard + s := by
    intro c
    obtain ⟨x, hx⟩ := c.nonempty_supp
    have hxu : x.val ∉ u := by
      have := x.prop; simp only [Subgraph.deleteVerts_verts] at this; exact this.2
    -- the closed neighbourhood of x outside u lies in c
    let S : Finset V := (insert x.val (G.neighborFinset x.val)) \ u.toFinset
    have hS : D + 1 ≤ S.card + s := by
      have h1 := Finset.card_le_card_sdiff_add_card (s := insert x.val (G.neighborFinset x.val)) (t := u.toFinset)
      have h2 : (insert x.val (G.neighborFinset x.val)).card = G.degree x.val + 1 := by
        rw [Finset.card_insert_of_notMem (by simp), card_neighborFinset_eq_degree]
      have h3 : u.toFinset.card = s := by simp only [s, Set.ncard_eq_toFinset_card']
      have h4 := hδ' x.val
      simp only [S]; omega
    have hinj : S.card ≤ c.supp.ncard := by
      let f : ∀ y ∈ S, ((⊤ : G.Subgraph).deleteVerts u).verts := fun y hy =>
        ⟨y, by
          rw [hverts]
          have hy' := (Finset.mem_sdiff.1 hy).2
          rw [Set.mem_toFinset] at hy'
          exact ⟨trivial, hy'⟩⟩
      rw [← Set.ncard_coe_finset S]
      refine Set.ncard_le_ncard_of_injOn (fun y => if hy : y ∈ S then (f y hy) else x) ?_ ?_
      · intro y hy
        have hy' : y ∈ S := hy
        simp only [dif_pos hy']
        simp only [S, Finset.mem_sdiff, Finset.mem_insert, mem_neighborFinset] at hy'
        rcases hy'.1 with rfl | hadj
        · exact hx
        · rw [ConnectedComponent.mem_supp_iff] at hx ⊢
          rw [← hx]
          apply ConnectedComponent.connectedComponentMk_eq_of_adj
          simp only [H, Subgraph.coe_adj, Subgraph.deleteVerts_adj, Subgraph.top_adj, f]
          refine ⟨trivial, ?_, trivial, hxu, hadj.symm⟩
          have hy2 := (Finset.mem_sdiff.1 hy).2
          rwa [Set.mem_toFinset] at hy2
      · intro a ha b hb hab
        have ha' : a ∈ S := ha
        have hb' : b ∈ S := hb
        simp only [dif_pos ha', dif_pos hb', f, Subtype.mk.injEq] at hab
        exact hab
    omega
  have hsum := sum_components_le H H.oddComponents.toFinset
  rw [hcardW] at hsum
  have hz' : z = H.oddComponents.toFinset.card := by
    simp [z, Set.ncard_eq_toFinset_card']
  -- lower bound for the sum
  have hlow : ∀ m, (∀ c ∈ H.oddComponents.toFinset, m ≤ c.supp.ncard) →
      z * m ≤ N - s := by
    intro m hm
    have := Finset.card_nsmul_le_sum _ _ m hm
    rw [smul_eq_mul, ← hz'] at this
    omega
  have hone : z * 1 ≤ N - s := hlow 1 (fun c hc => by
    simp only [Set.mem_toFinset, Set.mem_ofPred_eq] at hc; exact hc.pos)
  have hbig : z * (D + 1 - s) ≤ N - s := hlow _ (fun c _ => by have := hcomp c; omega)
  -- parity when s = 0
  by_cases hs0 : s = 0
  · have hpar : Even z := by
      rw [← Nat.not_odd_iff_even, odd_ncard_oddComponents, Nat.card_eq_fintype_card, hcardW,
        hs0, Nat.sub_zero, Nat.not_odd_iff_even]
      exact hev
    have hz2 : 2 ≤ z := by
      obtain ⟨r, hr⟩ := hpar; omega
    have : 2 * (D + 1) ≤ z * (D + 1 - s) := by
      rw [hs0, Nat.sub_zero]; exact Nat.mul_le_mul_right _ hz2
    omega
  · by_cases hsd : D < s
    · omega
    · have hz1 : s + 1 ≤ z := hu
      have : (s + 1) * (D + 1 - s) ≤ z * (D + 1 - s) := Nat.mul_le_mul_right _ hz1
      obtain ⟨t, ht⟩ : ∃ t, D = s + t := ⟨D - s, by omega⟩
      have e : D + 1 - s = t + 1 := by omega
      rw [e] at this hbig
      have : (s + 1) * (t + 1) ≤ N - s := le_trans this hbig
      have e2 : N - s = s + 2 * t := by omega
      have hst : t ≤ s * t := Nat.le_mul_of_pos_left t (by omega)
      nlinarith


theorem coloring_succ_of_perfectMatching {V : Type*} (G : SimpleGraph V) (M : G.Subgraph)
    (hM : M.IsPerfectMatching) {k : ℕ}
    (C : (G \ M.spanningCoe).lineGraph.Coloring (Fin k)) :
    Nonempty (G.lineGraph.Coloring (Fin (k + 1))) := by
  classical
  let c : V → V → Fin (k + 1) := fun v w =>
    if M.Adj v w then Fin.last k else
      if h : (G \ M.spanningCoe).Adj v w then (C ⟨s(v, w), h⟩).castSucc else 0
  refine coloring_of_pair G c ?_ ?_
  · intro x y
    simp only [c]
    by_cases hm : M.Adj x y
    · simp [hm, hm.symm]
    · have hm' : ¬ M.Adj y x := fun h => hm h.symm
      simp only [hm, hm', if_false]
      by_cases h : (G \ M.spanningCoe).Adj x y
      · rw [dif_pos h, dif_pos h.symm]; simp [Sym2.eq_swap]
      · rw [dif_neg h, dif_neg (fun h' => h h'.symm)]
  · intro v y z hy hz e
    have hpm := Subgraph.isPerfectMatching_iff.1 hM v
    by_cases my : M.Adj v y <;> by_cases mz : M.Adj v z
    · obtain ⟨w, -, hw⟩ := hpm
      exact (hw y my).trans (hw z mz).symm
    · have hz' : (G \ M.spanningCoe).Adj v z := by
        rw [sdiff_adj]; exact ⟨hz, by simpa using mz⟩
      simp only [c, my, mz, if_true, if_false, dif_pos hz'] at e
      exact absurd e.symm (Fin.castSucc_lt_last _).ne
    · have hy' : (G \ M.spanningCoe).Adj v y := by
        rw [sdiff_adj]; exact ⟨hy, by simpa using my⟩
      simp only [c, my, mz, if_true, if_false, dif_pos hy'] at e
      exact absurd e (Fin.castSucc_lt_last _).ne
    · have hy' : (G \ M.spanningCoe).Adj v y := by
        rw [sdiff_adj]; exact ⟨hy, by simpa using my⟩
      have hz' : (G \ M.spanningCoe).Adj v z := by
        rw [sdiff_adj]; exact ⟨hz, by simpa using mz⟩
      simp only [c, my, mz, if_false, dif_pos hy', dif_pos hz', Fin.castSucc_inj] at e
      by_contra hne
      have hadj : (G \ M.spanningCoe).lineGraph.Adj ⟨s(v, y), hy'⟩ ⟨s(v, z), hz'⟩ := by
        rw [lineGraph_adj_iff_exists]
        refine ⟨?_, v, Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩
        intro heq
        have := congrArg Subtype.val heq
        simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at this
        rcases this with ⟨-, h2⟩ | ⟨h1, h2⟩
        · exact hne h2
        · exact hne (h2.trans h1)
      exact C.valid hadj e

theorem isRegularOfDegree_sdiff {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (M : G.Subgraph) [DecidableRel (G \ M.spanningCoe).Adj]
    (hM : M.IsPerfectMatching) {k : ℕ}
    (hG : G.IsRegularOfDegree k) :
    (G \ M.spanningCoe).IsRegularOfDegree (k - 1) := by
  intro v
  obtain ⟨w, hw, hu⟩ := Subgraph.isPerfectMatching_iff.1 hM v
  have : (G \ M.spanningCoe).neighborFinset v = (G.neighborFinset v).erase w := by
    ext x
    simp only [mem_neighborFinset, sdiff_adj, Subgraph.spanningCoe_adj, Finset.mem_erase]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨fun h => h2 (h ▸ hw), h1⟩
    · rintro ⟨h1, h2⟩; exact ⟨h2, fun h => h1 (hu x h)⟩
  rw [← card_neighborFinset_eq_degree, this, Finset.card_erase_of_mem
    ((mem_neighborFinset _ _ _).2 (M.adj_sub hw)), card_neighborFinset_eq_degree, hG v]


lemma stair {V : Type*} [Fintype V] [DecidableEq V] (N k0 : ℕ) (hV : Fintype.card V = 2 * N)
    (hk0 : N ≤ k0 + 1)
    (base : ∀ (G : SimpleGraph V) [DecidableRel G.Adj], G.IsRegularOfDegree k0 →
      Nonempty (G.lineGraph.Coloring (Fin k0))) :
    ∀ k, k0 ≤ k → ∀ (G : SimpleGraph V) [DecidableRel G.Adj], G.IsRegularOfDegree k →
      Nonempty (G.lineGraph.Coloring (Fin k)) := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => exact base
  | succ k hk ih =>
    intro G _ hG
    classical
    obtain ⟨M, hM⟩ := exists_isPerfectMatching_of_minDegree G (by rw [hV]; exact even_two_mul N)
      (fun v => by rw [hV, hG v]; omega)
    have hG' := isRegularOfDegree_sdiff G M hM hG
    simp only [Nat.add_sub_cancel] at hG'
    exact coloring_succ_of_perfectMatching G M hM (ih _ hG').some

def H1 : Prop :=
  ∀ n k : ℕ, n ≤ 300 → 4 ≤ n → ((Odd n ∧ k = n) ∨ (Even n ∧ k = n - 1)) →
    ∀ (G : SimpleGraph (Fin (2 * n))) [DecidableRel G.Adj],
      G.IsRegularOfDegree k → ¬ (G.Connected ∧ ¬ G.Colorable 2 ∧
      ¬ (∃ A : Finset (Fin (2 * n)), ∃ σ : Equiv.Perm (Fin (2 * n)),
          (∀ x, σ (σ x) = x) ∧ (∀ x, x ∈ A ↔ σ x ∉ A) ∧
          (∀ x y, G.Adj (σ x) (σ y) ↔ G.Adj x y) ∧
          (∀ x, G.Adj x (σ x)) ∧ (∀ x ∈ A, ∀ y ∉ A, G.Adj x y → y = σ x)) ∧
      ¬ (∃ (A : Type) (_ : AddCommGroup A) (e : Fin (2 * n) ≃ A),
          ∀ (a : A) (x y : Fin (2 * n)),
            G.Adj (e.symm (e x + a)) (e.symm (e y + a)) ↔ G.Adj x y)) →
      Nonempty (G.lineGraph.Coloring (Fin k))

def H2 : Prop :=
  ∀ n : ℕ, Even n → 4 ≤ n →
    ∀ (G : SimpleGraph (Fin (2 * n))) [DecidableRel G.Adj],
      G.IsRegularOfDegree (n - 1) →
      (∃ A : Finset (Fin (2 * n)), A.card = n ∧
        ∀ x, ((G.neighborFinset x).filter (fun y => ¬ (x ∈ A ↔ y ∈ A))).card ≤ 1) →
      Nonempty (G.lineGraph.Coloring (Fin (n - 1)))

def H3 : Prop :=
  ∀ n k : ℕ, n ≤ 300 → 4 ≤ n → ((Odd n ∧ k = n) ∨ (Even n ∧ k = n - 1)) →
    ∀ (G : SimpleGraph (Fin (2 * n))) [DecidableRel G.Adj],
      G.IsRegularOfDegree k → G.Connected → ¬ G.Colorable 2 →
      ¬ (∃ A : Finset (Fin (2 * n)), ∃ σ : Equiv.Perm (Fin (2 * n)),
          (∀ x, σ (σ x) = x) ∧ (∀ x, x ∈ A ↔ σ x ∉ A) ∧
          (∀ x y, G.Adj (σ x) (σ y) ↔ G.Adj x y) ∧
          (∀ x, G.Adj x (σ x)) ∧ (∀ x ∈ A, ∀ y ∉ A, G.Adj x y → y = σ x)) →
      ¬ (∃ (A : Type) (_ : AddCommGroup A) (e : Fin (2 * n) ≃ A),
          ∀ (a : A) (x y : Fin (2 * n)),
            G.Adj (e.symm (e x + a)) (e.symm (e y + a)) ↔ G.Adj x y) →
      ¬ (Even n ∧ k = n - 1 ∧ ∃ A : Finset (Fin (2 * n)), A.card = n ∧
        ∀ x, ((G.neighborFinset x).filter (fun y => ¬ (x ∈ A ↔ y ∈ A))).card ≤ 1) →
      Nonempty (G.lineGraph.Coloring (Fin k))

theorem main : H1 → H2 → H3 → OMA.R_wp_1_factorization_conjecture_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 h3 n k hn hn4 hk _ _ _ G _ hG _ _ _ _
  obtain ⟨d, hd, hdn, hdk⟩ :
      ∃ d, ((Odd n ∧ d = n) ∨ (Even n ∧ d = n - 1)) ∧ n ≤ d + 1 ∧ d ≤ k := by
    rcases hk with h | h
    · exact ⟨n, Or.inl ⟨h.1, rfl⟩, by omega, h.2⟩
    · exact ⟨n - 1, Or.inr ⟨h.1, rfl⟩, by omega, h.2⟩
  refine stair n d (Fintype.card_fin _) hdn ?_ k hdk G hG
  intro F _ hF
  by_cases h : F.Connected ∧ ¬ F.Colorable 2 ∧
      ¬ (∃ A : Finset (Fin (2 * n)), ∃ σ : Equiv.Perm (Fin (2 * n)),
          (∀ x, σ (σ x) = x) ∧ (∀ x, x ∈ A ↔ σ x ∉ A) ∧
          (∀ x y, F.Adj (σ x) (σ y) ↔ F.Adj x y) ∧
          (∀ x, F.Adj x (σ x)) ∧ (∀ x ∈ A, ∀ y ∉ A, F.Adj x y → y = σ x)) ∧
      ¬ (∃ (A : Type) (_ : AddCommGroup A) (e : Fin (2 * n) ≃ A),
          ∀ (a : A) (x y : Fin (2 * n)),
            F.Adj (e.symm (e x + a)) (e.symm (e y + a)) ↔ F.Adj x y)
  · obtain ⟨hc, hb, hp, ha⟩ := h
    by_cases hcut : Even n ∧ d = n - 1 ∧ ∃ A : Finset (Fin (2 * n)), A.card = n ∧
        ∀ x, ((F.neighborFinset x).filter (fun y => ¬ (x ∈ A ↔ y ∈ A))).card ≤ 1
    · obtain ⟨he, rfl, hm⟩ := hcut
      exact h2 n he hn4 F hF hm
    exact h3 n d hn hn4 hd F hF hc hb hp ha hcut
  exact h1 n d hn hn4 hd F hF h

end OMA.R_wp_1_factorization_conjecture_R1_H2_R1_H2_R1_H2_R1_H1_R1
