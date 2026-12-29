import OMAReductions.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R2_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1

/-
# Proof of `Erdos151.erdos_151.variants.cliqueFree_four.R2.H2.R2.H2.R1.H2.R2.H2.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1`

Credit: `@bdolan02` (this proof).
Mathematical credits:
- J. E. Graver and J. Yackel (1968), *Some graph theoretic results associated with Ramsey's theorem*,
  *J. Combin. Theory* 4, 125–175 (double-counting edge-lower-bound recurrence for `R(3, k)`).
- Reduction PR `#396571` by `@liwenbo92`, building on `@Exten298` and `@volcase`.

We prove via the pure-`Nat` Graver–Yackel double-counting recurrence starting from `k = 2`
that every triangle-free graph on `148` vertices contains an independent set of size `20`
(i.e. `R(3, 20) ≤ 148 < 156`). Consequently `20 ≤ Erdos151.H 156`, contradicting the
antecedent `Erdos151.H 156 = 19` and closing `H1` vacuously.
-/

namespace OMA.Erdos151_H156_GraverYackel

open Finset SimpleGraph
open scoped Classical

private noncomputable def deg {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) : ℕ :=
  (Finset.univ.filter (G.Adj v)).card

private noncomputable def adjCount {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  ∑ v : Fin n, deg G v

private lemma deg_eq_degree {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) :
    deg G v = G.degree v := by
  unfold deg SimpleGraph.degree
  congr 1
  ext w
  simp [SimpleGraph.mem_neighborFinset]

private lemma adjCount_eq_twice_edges {n : ℕ} (G : SimpleGraph (Fin n)) :
    adjCount G = 2 * G.edgeFinset.card := by
  unfold adjCount
  simp_rw [deg_eq_degree]
  exact G.sum_degrees_eq_twice_card_edges

private lemma deg_lt_n {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) :
    deg G v < n := by
  have hsub : Finset.univ.filter (G.Adj v) ⊂ (Finset.univ : Finset (Fin n)) := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.filter_subset _ _, fun h => ?_⟩
    have hv : v ∈ Finset.univ.filter (G.Adj v) := by rw [h]; exact Finset.mem_univ v
    exact G.loopless.irrefl v (Finset.mem_filter.mp hv).2
  simpa [deg] using Finset.card_lt_card hsub

private lemma nbrs_indep {n : ℕ} (G : SimpleGraph (Fin n)) (htri : G.CliqueFree 3) (v : Fin n) :
    G.IsIndepSet (Finset.univ.filter (G.Adj v) : Set (Fin n)) := by
  intro a ha b hb hne hab
  have ha' : G.Adj v a := (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2
  have hb' : G.Adj v b := (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2
  have hva : v ≠ a := G.ne_of_adj ha'
  have hvb : v ≠ b := G.ne_of_adj hb'
  have hcl : G.IsNClique 3 ({v, a, b} : Finset (Fin n)) := by
    refine ⟨?_, ?_⟩
    · intro x hx y hy hxy
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · exact absurd rfl hxy
      · exact ha'
      · exact hb'
      · exact ha'.symm
      · exact absurd rfl hxy
      · exact hab
      · exact hb'.symm
      · exact hab.symm
      · exact absurd rfl hxy
    · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hne]
      · simp [hva, hvb]
  exact htri {v, a, b} hcl

private lemma deg_le_pred {n k : ℕ} (G : SimpleGraph (Fin n)) (htri : G.CliqueFree 3)
    (hno : ∀ s, ¬ G.IsNIndepSet k s) (v : Fin n) :
    deg G v ≤ k - 1 := by
  by_contra hgt
  have hle : k ≤ (Finset.univ.filter (G.Adj v)).card := by unfold deg at hgt; omega
  obtain ⟨s, hs_sub, hs_card⟩ := Finset.exists_subset_card_eq hle
  have hind : G.IsIndepSet (s : Set (Fin n)) :=
    (nbrs_indep G htri v).mono (Finset.coe_subset.mpr hs_sub)
  exact hno s ⟨hind, hs_card⟩

private lemma adjCount_le_maxDeg {n k : ℕ} (G : SimpleGraph (Fin n)) (htri : G.CliqueFree 3)
    (hno : ∀ s, ¬ G.IsNIndepSet k s) :
    adjCount G ≤ n * (k - 1) := by
  unfold adjCount
  calc
    ∑ v : Fin n, deg G v ≤ ∑ _v : Fin n, (k - 1) :=
      Finset.sum_le_sum fun v _ => deg_le_pred G htri hno v
    _ = n * (k - 1) := by simp

private lemma castLE_no_indep {m n k : ℕ} (hmn : m ≤ n) (G : SimpleGraph (Fin n))
    (htri : G.CliqueFree 3) (hno : ∀ s, ¬ G.IsNIndepSet k s) :
    let G' : SimpleGraph (Fin m) := G.comap (Fin.castLE hmn)
    G'.CliqueFree 3 ∧ ∀ s, ¬ G'.IsNIndepSet k s := by
  intro G'
  have hinj : Function.Injective (Fin.castLE hmn) := Fin.castLE_injective hmn
  refine ⟨?_, ?_⟩
  · intro t ht
    apply htri (t.map ⟨Fin.castLE hmn, hinj⟩)
    refine ⟨?_, by rw [Finset.card_map]; exact ht.2⟩
    intro x hx y hy hxy
    simp only [Finset.mem_coe, Finset.mem_map, Function.Embedding.coeFn_mk] at hx hy
    rcases hx with ⟨a, ha, rfl⟩
    rcases hy with ⟨b, hb, rfl⟩
    have hab : a ≠ b := fun h => hxy (congrArg _ h)
    exact ht.1 ha hb hab
  · intro s hs
    apply hno (s.map ⟨Fin.castLE hmn, hinj⟩)
    refine ⟨?_, by rw [Finset.card_map]; exact hs.2⟩
    intro x hx y hy hxy
    simp only [Finset.mem_coe, Finset.mem_map, Function.Embedding.coeFn_mk] at hx hy
    rcases hx with ⟨a, ha, rfl⟩
    rcases hy with ⟨b, hb, rfl⟩
    have hab : a ≠ b := fun h => hxy (congrArg _ h)
    exact hs.1 ha hb hab

private lemma sum_nbr_deg_eq_sum_sq {n : ℕ} (G : SimpleGraph (Fin n)) :
    ∑ v : Fin n, ∑ u ∈ Finset.univ.filter (G.Adj v), deg G u =
      ∑ u : Fin n, deg G u * deg G u := by
  calc
    ∑ v : Fin n, ∑ u ∈ Finset.univ.filter (G.Adj v), deg G u
        = ∑ v : Fin n, ∑ u : Fin n, if G.Adj v u then deg G u else 0 := by
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [Finset.sum_filter]
    _ = ∑ u : Fin n, ∑ v : Fin n, if G.Adj v u then deg G u else 0 := Finset.sum_comm
    _ = ∑ u : Fin n, ∑ v ∈ Finset.univ.filter (G.Adj u), deg G u := by
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun v _ => ?_
          have : G.Adj v u ↔ G.Adj u v := G.adj_comm v u
          simp [this]
    _ = ∑ u : Fin n, deg G u * deg G u := by
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.sum_const, smul_eq_mul]; rfl

private lemma nonNbr_subgraph {n k : ℕ} (hk : 1 ≤ k) (G : SimpleGraph (Fin n))
    (htri : G.CliqueFree 3) (hno : ∀ s, ¬ G.IsNIndepSet k s) (v : Fin n) :
    ∃ (G' : SimpleGraph (Fin (n - 1 - deg G v))),
      G'.CliqueFree 3 ∧ (∀ s, ¬ G'.IsNIndepSet (k - 1) s) ∧
      adjCount G' + 2 * (∑ u ∈ Finset.univ.filter (G.Adj v), deg G u) = adjCount G := by
  let N : Finset (Fin n) := Finset.univ.filter (G.Adj v)
  let S : Finset (Fin n) := Finset.univ.filter fun w => w ≠ v ∧ ¬ G.Adj v w
  have hvN : v ∉ N := by simp [N, G.loopless.irrefl v]
  have hvS : v ∉ S := by simp [S]
  have hNS : Disjoint N S := by
    rw [Finset.disjoint_left]
    intro x hxN hxS
    exact (Finset.mem_filter.mp hxS).2.2 (Finset.mem_filter.mp hxN).2
  have huniv : Finset.univ = insert v (N ∪ S) := by
    ext w
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, N, S, Finset.mem_filter,
      true_and, true_iff]
    by_cases hwv : w = v
    · exact Or.inl hwv
    · by_cases hadj : G.Adj v w
      · exact Or.inr (Or.inl hadj)
      · exact Or.inr (Or.inr ⟨hwv, hadj⟩)
  have hScard : S.card = n - 1 - deg G v := by
    have htot := congrArg Finset.card huniv
    rw [Finset.card_univ, Fintype.card_fin, Finset.card_insert_of_notMem (by simp [hvN, hvS]),
        Finset.card_union_of_disjoint hNS] at htot
    change n = N.card + S.card + 1 at htot
    change S.card = n - 1 - N.card
    omega
  let e : Fin (n - 1 - deg G v) ≃ S := (S.equivFin.trans (finCongr hScard)).symm
  let f : Fin (n - 1 - deg G v) → Fin n := fun i => (e i).1
  have hf_inj : Function.Injective f := fun i j hij => e.injective (Subtype.ext hij)
  let G' : SimpleGraph (Fin (n - 1 - deg G v)) := G.comap f
  refine ⟨G', ?_, ?_, ?_⟩
  · intro t ht
    apply htri (t.map ⟨f, hf_inj⟩)
    refine ⟨?_, by rw [Finset.card_map]; exact ht.2⟩
    intro x hx y hy hxy
    simp only [Finset.mem_coe, Finset.mem_map, Function.Embedding.coeFn_mk] at hx hy
    rcases hx with ⟨a, ha, rfl⟩
    rcases hy with ⟨b, hb, rfl⟩
    exact ht.1 ha hb (fun h => hxy (congrArg f h))
  · intro s hs
    let t : Finset (Fin n) := s.map ⟨f, hf_inj⟩
    have hvt : v ∉ t := by
      simp only [t, Finset.mem_map, Function.Embedding.coeFn_mk, not_exists, not_and]
      intro a _ ha
      have hmem : f a ∈ S := (e a).2
      exact hvS (ha ▸ hmem)
    apply hno (insert v t)
    refine ⟨?_, ?_⟩
    · intro x hx y hy hxy
      simp only [Finset.mem_coe, Finset.mem_insert, t, Finset.mem_map,
        Function.Embedding.coeFn_mk] at hx hy
      rcases hx with rfl | ⟨a, ha, rfl⟩ <;> rcases hy with rfl | ⟨b, hb, rfl⟩
      · exact absurd rfl hxy
      · exact (Finset.mem_filter.mp (e b).2).2.2
      · intro h; exact (Finset.mem_filter.mp (e a).2).2.2 h.symm
      · exact hs.1 ha hb (fun h => hxy (congrArg f h))
    · rw [Finset.card_insert_of_notMem hvt, Finset.card_map, hs.2]
      omega
  · -- Exact directed-edge decomposition
    have hadjG' : adjCount G' = ∑ w ∈ S, (S.filter (G.Adj w)).card := by
      unfold adjCount deg
      rw [← Finset.sum_attach (s := S)]
      refine Fintype.sum_equiv e _ _ fun i => ?_
      refine Finset.card_bij (fun j _ => f j) ?_ ?_ ?_
      · intro j hj
        exact Finset.mem_filter.mpr ⟨(e j).2, (Finset.mem_filter.mp hj).2⟩
      · intro j₁ _ j₂ _ h; exact hf_inj h
      · intro w hw
        obtain ⟨hwS, hfw⟩ := Finset.mem_filter.mp hw
        refine ⟨e.symm ⟨w, hwS⟩, ?_, ?_⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [G', f] using hfw⟩
        · simp [f]
    have hdeg_split : ∀ w ∈ S,
        deg G w = (S.filter (G.Adj w)).card + (N.filter (G.Adj w)).card := by
      intro w hw
      have hw' := Finset.mem_filter.mp hw
      have hsub : Finset.univ.filter (G.Adj w) = S.filter (G.Adj w) ∪ N.filter (G.Adj w) := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
        constructor
        · intro hwz
          have hzv : z ≠ v := fun h => hw'.2.2 (h ▸ hwz.symm)
          by_cases hN : G.Adj v z
          · exact Or.inr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hN⟩, hwz⟩
          · exact Or.inl ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzv, hN⟩, hwz⟩
        · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
      unfold deg
      rw [hsub, Finset.card_union_of_disjoint]
      exact Finset.disjoint_filter_filter hNS.symm
    have hcross : ∑ w ∈ S, (N.filter (G.Adj w)).card =
        ∑ u ∈ N, (S.filter (G.Adj u)).card := by
      calc
        ∑ w ∈ S, (N.filter (G.Adj w)).card
            = ∑ w ∈ S, ∑ u ∈ N, if G.Adj w u then 1 else 0 := by
              refine Finset.sum_congr rfl fun w _ => ?_; rw [Finset.card_filter]
        _ = ∑ u ∈ N, ∑ w ∈ S, if G.Adj w u then 1 else 0 := Finset.sum_comm
        _ = ∑ u ∈ N, (S.filter (G.Adj u)).card := by
              refine Finset.sum_congr rfl fun u _ => ?_
              rw [Finset.card_filter]
              refine Finset.sum_congr rfl fun w _ => ?_
              have : G.Adj w u ↔ G.Adj u w := G.adj_comm w u
              simp [this]
    have hdegN : ∀ u ∈ N, deg G u = 1 + (S.filter (G.Adj u)).card := by
      intro u hu
      have huv : G.Adj v u := (Finset.mem_filter.mp hu).2
      have hsub : Finset.univ.filter (G.Adj u) = insert v (S.filter (G.Adj u)) := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · intro huz
          by_cases hzv : z = v
          · exact Or.inl hzv
          · right
            refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzv, ?_⟩, huz⟩
            intro hvz
            exact nbrs_indep G htri v (Finset.mem_coe.mpr hu)
              (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvz⟩))
              (G.ne_of_adj huz) huz
        · rintro (rfl | ⟨_, h⟩)
          · exact huv.symm
          · exact h
      unfold deg
      rw [hsub, Finset.card_insert_of_notMem (fun h => hvS (Finset.mem_filter.mp h).1)]
      omega
    have hsumN : ∑ u ∈ N, deg G u = deg G v + ∑ w ∈ S, (N.filter (G.Adj w)).card := by
      rw [hcross, Finset.sum_congr rfl hdegN, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
          mul_one]
      rfl
    have htot : adjCount G = deg G v + (∑ u ∈ N, deg G u) + ∑ w ∈ S, deg G w := by
      unfold adjCount
      conv_lhs => rw [huniv]
      rw [Finset.sum_insert (by simp [hvN, hvS]), Finset.sum_union hNS]
      omega
    have hsumS : ∑ w ∈ S, deg G w =
        (∑ w ∈ S, (S.filter (G.Adj w)).card) + ∑ w ∈ S, (N.filter (G.Adj w)).card := by
      rw [Finset.sum_congr rfl hdeg_split, Finset.sum_add_distrib]
    rw [hadjG', htot, hsumS]
    change (∑ w ∈ S, (S.filter (G.Adj w)).card) + 2 * ∑ u ∈ N, deg G u = _
    omega

private def RowSound (k : ℕ) (prev : List ℕ) : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.CliqueFree 3 →
    (∀ s, ¬ G.IsNIndepSet k s) →
    n < prev.length ∧ 2 * prev.getD n 0 ≤ adjCount G

private lemma rowSound_two : RowSound 2 [0, 0, 1] := by
  intro n G htri hno
  have hlt : n < 3 := by
    by_contra hge
    have h3 : 3 ≤ n := by omega
    let v0 : Fin n := ⟨0, by omega⟩
    let v1 : Fin n := ⟨1, by omega⟩
    let v2 : Fin n := ⟨2, by omega⟩
    have h01 : v0 ≠ v1 := by intro h; simp [v0, v1, Fin.ext_iff] at h
    have h02 : v0 ≠ v2 := by intro h; simp [v0, v2, Fin.ext_iff] at h
    have h12 : v1 ≠ v2 := by intro h; simp [v1, v2, Fin.ext_iff] at h
    have adj_of_ne : ∀ a b : Fin n, a ≠ b → G.Adj a b := by
      intro a b hab
      by_contra hna
      apply hno {a, b}
      refine ⟨?_, by rw [Finset.card_pair hab]⟩
      intro x hx y hy hxy
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact absurd rfl hxy
      · exact hna
      · exact fun h => hna h.symm
      · exact absurd rfl hxy
    have hcl : G.IsNClique 3 ({v0, v1, v2} : Finset (Fin n)) := by
      refine ⟨?_, ?_⟩
      · intro x hx y hy hxy
        simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
        · exact absurd rfl hxy
        · exact adj_of_ne _ _ h01
        · exact adj_of_ne _ _ h02
        · exact adj_of_ne _ _ h01.symm
        · exact absurd rfl hxy
        · exact adj_of_ne _ _ h12
        · exact adj_of_ne _ _ h02.symm
        · exact adj_of_ne _ _ h12.symm
        · exact absurd rfl hxy
      · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [h12]
        · simp [h01, h02]
    exact htri {v0, v1, v2} hcl
  refine ⟨hlt, ?_⟩
  rcases (show n = 0 ∨ n = 1 ∨ n = 2 by omega) with rfl | rfl | rfl
  · simp
  · simp
  · have h01 : (0 : Fin 2) ≠ 1 := by decide
    have hadj : G.Adj 0 1 := by
      by_contra hna
      apply hno {0, 1}
      refine ⟨?_, by decide⟩
      intro x hx y hy hxy
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact absurd rfl hxy
      · exact hna
      · exact fun h => hna h.symm
      · exact absurd rfl hxy
    have h1 : 1 ≤ deg G 0 := Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩⟩
    have h2 : 1 ≤ deg G 1 := Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj.symm⟩⟩
    have hsum : adjCount G = deg G 0 + deg G 1 := by
      unfold adjCount; rw [Fin.sum_univ_two]
    simp only [List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
    omega

private lemma graver_yackel_linear {k n a b : ℕ} (hk : 2 ≤ k) (prev : List ℕ)
    (hprev : RowSound (k - 1) prev) (G : SimpleGraph (Fin n))
    (htri : G.CliqueFree 3) (hno : ∀ s, ¬ G.IsNIndepSet k s)
    (ha : 2 * a < n)
    (hline : ∀ d, n - prev.length ≤ d → d ≤ min (k - 1) (n - 1) →
      b + a * d ≤ d * d + prev.getD (n - 1 - d) 0) :
    n * b ≤ (n - 2 * a) * G.edgeFinset.card := by
  have hpoint : ∀ v : Fin n,
      2 * prev.getD (n - 1 - deg G v) 0 +
        2 * (∑ u ∈ Finset.univ.filter (G.Adj v), deg G u) ≤ adjCount G ∧
      n - prev.length ≤ deg G v ∧ deg G v ≤ min (k - 1) (n - 1) := by
    intro v
    obtain ⟨G', htri', hno', hdecomp⟩ := nonNbr_subgraph (by omega) G htri hno v
    obtain ⟨hlen', hedge'⟩ := hprev (n - 1 - deg G v) G' htri' hno'
    have hd1 : deg G v ≤ k - 1 := deg_le_pred G htri hno v
    have hd2 : deg G v ≤ n - 1 := Nat.le_sub_one_of_lt (deg_lt_n G v)
    refine ⟨by omega, by omega, Nat.le_min.mpr ⟨hd1, hd2⟩⟩
  have hsum_ineq :
      2 * (∑ v : Fin n, (deg G v * deg G v + prev.getD (n - 1 - deg G v) 0)) ≤
        n * adjCount G := by
    have h1 : ∑ v : Fin n,
        (2 * prev.getD (n - 1 - deg G v) 0 +
          2 * (∑ u ∈ Finset.univ.filter (G.Adj v), deg G u)) ≤
        ∑ _v : Fin n, adjCount G :=
      Finset.sum_le_sum fun v _ => (hpoint v).1
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        sum_nbr_deg_eq_sum_sq, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul] at h1
    rw [Finset.sum_add_distrib, Nat.mul_add]
    omega
  have hlin_sum : n * b + a * adjCount G ≤
      ∑ v : Fin n, (deg G v * deg G v + prev.getD (n - 1 - deg G v) 0) := by
    have h1 : ∑ v : Fin n, (b + a * deg G v) ≤
        ∑ v : Fin n, (deg G v * deg G v + prev.getD (n - 1 - deg G v) 0) :=
      Finset.sum_le_sum fun v _ => hline (deg G v) (hpoint v).2.1 (hpoint v).2.2
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, ← Finset.mul_sum] at h1
    exact h1
  have hm := adjCount_eq_twice_edges G
  have hcomb : 2 * (n * b) + (2 * a) * adjCount G ≤ n * adjCount G := by
    have h2 : 2 * (a * adjCount G) = (2 * a) * adjCount G := by ring
    omega
  rw [hm] at hcomb
  have hfinal : n * b + 2 * a * G.edgeFinset.card ≤ n * G.edgeFinset.card := by
    have h1 : (2 * a) * (2 * G.edgeFinset.card) = 2 * ((2 * a) * G.edgeFinset.card) := by ring
    have h2 : n * (2 * G.edgeFinset.card) = 2 * (n * G.edgeFinset.card) := by ring
    omega
  have hsub : n * G.edgeFinset.card = (n - 2 * a) * G.edgeFinset.card + 2 * a * G.edgeFinset.card := by
    rw [← Nat.add_mul, Nat.sub_add_cancel ha.le]
  omega

private def checkRangeGo (prev : List ℕ) (n a b : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel + 1, d =>
    (b + a * d ≤ d * d + prev.getD (n - 1 - d) 0) && checkRangeGo prev n a b fuel (d + 1)

private def checkRange (prev : List ℕ) (n dLo dHi a b : ℕ) : Bool :=
  if dHi < dLo then true
  else checkRangeGo prev n a b (dHi - dLo + 1) dLo

private lemma checkRangeGo_sound (prev : List ℕ) (n a b : ℕ) :
    ∀ fuel d0, checkRangeGo prev n a b fuel d0 = true →
      ∀ d, d0 ≤ d → d < d0 + fuel → b + a * d ≤ d * d + prev.getD (n - 1 - d) 0
  | 0, _, _, _, hd1, hd2 => by omega
  | fuel + 1, d0, h, d, hd1, hd2 => by
    simp only [checkRangeGo, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases eq_or_lt_of_le hd1 with rfl | hlt
    · exact h.1
    · exact checkRangeGo_sound prev n a b fuel (d0 + 1) h.2 d (by omega) (by omega)

private lemma checkRange_sound {prev : List ℕ} {n dLo dHi a b : ℕ}
    (h : checkRange prev n dLo dHi a b = true) :
    ∀ d, dLo ≤ d → d ≤ dHi → b + a * d ≤ d * d + prev.getD (n - 1 - d) 0 := by
  unfold checkRange at h
  split at h
  · intro d h1 h2; omega
  · intro d h1 h2
    exact checkRangeGo_sound prev n a b (dHi - dLo + 1) dLo h d h1 (by omega)

private def checkEntry (k : ℕ) (prev : List ℕ) (n a b val : ℕ) : Bool :=
  decide (2 * a < n) &&
  checkRange prev n (n - prev.length) (min (k - 1) (n - 1)) a b &&
  (decide (val = 0) || decide ((n - 2 * a) * (val - 1) < n * b))

private def checkEntries (k : ℕ) (prev : List ℕ) : ℕ → List (ℕ × ℕ × ℕ) → Bool
  | _, [] => true
  | n, (a, b, val) :: rest =>
    checkEntry k prev n a b val && checkEntries k prev (n + 1) rest

private def checkStop (k : ℕ) (prev : List ℕ) (n a b : ℕ) : Bool :=
  let dLo := n - prev.length
  let dHi := min (k - 1) (n - 1)
  decide (dHi < dLo) ||
    (decide (2 * a < n) &&
     checkRange prev n dLo dHi a b &&
     decide ((n - 2 * a) * (n * (k - 1) / 2) < n * b))

private def checkRow (k : ℕ) (prev : List ℕ) (entries : List (ℕ × ℕ × ℕ)) (stop : ℕ × ℕ) : Bool :=
  checkEntries k prev 1 entries && checkStop k prev (entries.length + 1) stop.1 stop.2

private lemma checkEntries_sound {k : ℕ} {prev : List ℕ} :
    ∀ (n0 : ℕ) (entries : List (ℕ × ℕ × ℕ)),
      checkEntries k prev n0 entries = true →
      ∀ (i : ℕ), i < entries.length →
        let e := entries.getD i (0, 0, 0)
        checkEntry k prev (n0 + i) e.1 e.2.1 e.2.2 = true
  | _, [], _, _, hi => by simp at hi
  | n0, (a, b, val) :: rest, h, 0, _ => by
    simp only [checkEntries, Bool.and_eq_true] at h
    simpa using h.1
  | n0, (a, b, val) :: rest, h, i + 1, hi => by
    simp only [checkEntries, Bool.and_eq_true] at h
    have ih := checkEntries_sound (n0 + 1) rest h.2 i (by simp at hi; omega)
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih

private lemma rowSound_step {k : ℕ} (hk : 2 ≤ k) {prev : List ℕ} (hprev : RowSound (k - 1) prev)
    {entries : List (ℕ × ℕ × ℕ)} {stop : ℕ × ℕ}
    (hrow : checkRow k prev entries stop = true) :
    RowSound k (0 :: entries.map (fun x => x.2.2)) := by
  simp only [checkRow, Bool.and_eq_true] at hrow
  obtain ⟨hent, hstop⟩ := hrow
  let R := entries.length + 1
  have hnoR : ∀ (G : SimpleGraph (Fin R)), G.CliqueFree 3 → (∀ s, ¬ G.IsNIndepSet k s) → False := by
    intro G htri hno
    simp only [checkStop, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hstop
    have hv0 : (⟨0, by omega⟩ : Fin R) ∈ (Finset.univ : Finset (Fin R)) := Finset.mem_univ _
    rcases hstop with hgap | ⟨⟨ha, hrange⟩, hbig⟩
    · let v0 : Fin R := ⟨0, by omega⟩
      obtain ⟨G', htri', hno', _⟩ := nonNbr_subgraph (by omega) G htri hno v0
      have hlen' := (hprev (R - 1 - deg G v0) G' htri' hno').1
      have hd1 := deg_le_pred G htri hno v0
      have hd2 := Nat.le_sub_one_of_lt (deg_lt_n G v0)
      omega
    · have hlin := graver_yackel_linear hk prev hprev G htri hno ha (checkRange_sound hrange)
      have hm_le : G.edgeFinset.card ≤ R * (k - 1) / 2 := by
        have h1 := adjCount_le_maxDeg G htri hno
        rw [adjCount_eq_twice_edges] at h1
        omega
      have hmul := Nat.mul_le_mul_left (R - 2 * stop.1) hm_le
      dsimp only [R] at hlin hmul
      omega
  intro n G htri hno
  have hlt : n < (0 :: entries.map (fun x => x.2.2)).length := by
    simp only [List.length_cons, List.length_map]
    by_contra hge
    have hRn : R ≤ n := by omega
    have hsub := castLE_no_indep hRn G htri hno
    exact hnoR _ hsub.1 hsub.2
  refine ⟨hlt, ?_⟩
  cases n with
  | zero => simp
  | succ m =>
    have hm_lt : m < entries.length := by simp at hlt; omega
    have hent_m := checkEntries_sound 1 entries hent m hm_lt
    simp only [checkEntry, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hent_m
    obtain ⟨⟨ha, hrange⟩, hval⟩ := hent_m
    have hget : (0 :: entries.map (fun x => x.2.2)).getD (m + 1) 0 =
        (entries.getD m (0, 0, 0)).2.2 := by
      simp [List.getD, hm_lt]
    rw [hget]
    rcases hval with hz | hpos
    · rw [hz]; simp
    · have hlin := graver_yackel_linear (a := (entries.getD m (0, 0, 0)).1)
        (b := (entries.getD m (0, 0, 0)).2.1) hk prev hprev G htri hno
        (by omega) (fun d hd1 hd2 => by
          simpa [Nat.add_comm] using checkRange_sound hrange d (by omega) (by omega))
      rw [adjCount_eq_twice_edges]
      have hlt_mul : (m + 1 - 2 * (entries.getD m (0, 0, 0)).1) *
          ((entries.getD m (0, 0, 0)).2.2 - 1) <
          (m + 1 - 2 * (entries.getD m (0, 0, 0)).1) * G.edgeFinset.card :=
        lt_of_lt_of_le (by simpa [Nat.add_comm] using hpos) hlin
      have hlt_m : (entries.getD m (0, 0, 0)).2.2 - 1 < G.edgeFinset.card :=
        Nat.lt_of_mul_lt_mul_left hlt_mul
      omega

private def verifyAll : ℕ → List ℕ → List (List (ℕ × ℕ × ℕ) × (ℕ × ℕ)) → Bool
  | _, _, [] => true
  | k, prev, (entries, stop) :: rest =>
    checkRow k prev entries stop && verifyAll (k + 1) (0 :: entries.map (fun x => x.2.2)) rest

private def runRows : List ℕ → List (List (ℕ × ℕ × ℕ) × (ℕ × ℕ)) → List ℕ
  | prev, [] => prev
  | _, (entries, _) :: rest => runRows (0 :: entries.map (fun x => x.2.2)) rest

private lemma verifyAll_sound :
    ∀ (k : ℕ) (prev : List ℕ) (rows : List (List (ℕ × ℕ × ℕ) × (ℕ × ℕ))),
      2 ≤ k → RowSound (k - 1) prev → verifyAll k prev rows = true →
      RowSound (k - 1 + rows.length) (runRows prev rows)
  | _, _, [], _, hprev, _ => by simpa [runRows] using hprev
  | k, prev, (entries, stop) :: rest, hk, hprev, h => by
    simp only [verifyAll, Bool.and_eq_true] at h
    have hstep := rowSound_step hk hprev h.1
    have ih := verifyAll_sound (k + 1) (0 :: entries.map (fun x => x.2.2)) rest
      (by omega) (by simpa using hstep) h.2
    have hidx : k - 1 + ((entries, stop) :: rest).length = k + rest.length := by
      simp; omega
    rw [hidx]
    simpa [runRows] using ih

set_option maxRecDepth 8192 in
private def gyRows : List (List (Nat × Nat × Nat) × (Nat × Nat)) := [
  ([(0,0,0),(0,0,0),(0,1,1),(0,2,2),(0,5,5)], (0, 0)),
  ([(0,0,0),(0,0,0),(0,0,0),(0,1,1),(0,2,2),(0,3,3),(0,6,6),(2,5,10)], (0, 14)),
  ([(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,1,1),(0,2,2),(0,3,3),(0,4,4),(0,7,7),(0,10,10),(1,12,15),(3,10,20),(0,26,26)], (0, 0)),
  ([(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,1,1),(0,2,2),(0,3,3),(0,4,4),(0,5,5),(0,8,8),(0,11,11),(2,10,15),(0,19,19),(2,18,25),(2,23,31),(4,20,38),(3,30,45)], (0, 51)),
  ([(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,1,1),(0,2,2),(0,3,3),(0,4,4),(0,5,5),(0,6,6),(0,9,9),(0,12,12),(0,15,15),(1,17,20),(1,21,24),(3,19,29),(1,31,35),(1,37,42),(3,35,49),(2,46,57),(4,43,66)], (4, 50)),
  ([(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,1,1),(0,2,2),(0,3,3),(0,4,4),(0,5,5),(0,6,6),(0,7,7),(0,10,10),(0,13,13),(0,16,16),(2,15,20),(0,24,24),(1,26,29),(3,24,34),(2,32,40),(1,41,45),(3,39,52),(2,50,60),(2,57,68),(4,54,77),(3,67,86),(5,63,97)], (4, 78)),
  ([(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,1,1),(0,2,2),(0,3,3),(0,4,4),(0,5,5),(0,6,6),(0,7,7),(0,8,8),(0,11,11),(0,14,14),(0,17,17),(0,20,20),(1,22,25),(1,26,29),(0,33,33),(2,32,39),(2,37,45),(1,46,50),(2,48,57),(4,45,63),(2,60,70),(1,72,78),(3,70,87),(3,78,96),(5,74,107),(4,89,117),(4,98,128),(6,93,140)], (4, 118)),
  ([(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,1,1),(0,2,2),(0,3,3),(0,4,4),(0,5,5),(0,6,6),(0,7,7),(0,8,8),(0,9,9),(0,12,12),(0,15,15),(0,18,18),(0,21,21),(2,20,25),(0,29,29),(1,31,34),(1,35,38),(3,33,43),(1,45,49),(1,51,55),(2,53,62),(4,50,68),(2,65,75),(3,67,82),(5,63,90),(4,75,98),(3,88,106),(5,84,116),(4,99,126),(4,108,136),(6,103,148),(4,128,160),(6,123,173),(7,125,186),(6,144,198)], (5, 164)),
  ([(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,1,1),(0,2,2),(0,3,3),(0,4,4),(0,5,5),(0,6,6),(0,7,7),(0,8,8),(0,9,9),(0,10,10),(0,13,13),(0,16,16),(0,19,19),(0,22,22),(0,25,25),(1,27,30),(1,31,34),(0,38,38),(1,40,43),(3,38,48),(2,46,53),(1,55,59),(1,61,65),(3,59,72),(2,70,80),(3,72,87),(2,83,94),(4,80,102),(4,87,110),(3,100,118),(3,108,127),(5,104,137),(5,112,146),(3,134,156),(5,130,168),(5,140,179),(5,150,191),(7,144,204),(5,172,217),(7,166,231),(7,178,246),(6,200,260)], (6, 213)),
  ([(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,1,1),(0,2,2),(0,3,3),(0,4,4),(0,5,5),(0,6,6),(0,7,7),(0,8,8),(0,9,9),(0,10,10),(0,11,11),(0,14,14),(0,17,17),(0,20,20),(0,23,23),(0,26,26),(2,25,30),(0,34,34),(1,36,39),(1,40,43),(0,47,47),(2,46,53),(2,51,58),(2,56,64),(1,65,69),(1,71,76),(3,69,82),(2,80,90),(1,92,97),(2,95,106),(4,92,114),(4,99,122),(3,112,130),(3,120,139),(5,116,149),(5,124,158),(4,139,167),(6,134,178),(4,158,189),(6,153,201),(5,170,211),(7,164,223),(5,192,236),(6,195,250),(8,188,264),(7,209,278),(6,231,292),(8,224,308),(8,237,324)], (7, 261)),
  ([(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,1,1),(0,2,2),(0,3,3),(0,4,4),(0,5,5),(0,6,6),(0,7,7),(0,8,8),(0,9,9),(0,10,10),(0,11,11),(0,12,12),(0,15,15),(0,18,18),(0,21,21),(0,24,24),(0,27,27),(0,30,30),(1,32,35),(1,36,39),(0,43,43),(1,45,48),(1,49,52),(3,47,57),(1,59,63),(2,61,69),(1,70,74),(2,72,80),(4,69,86),(1,88,93),(3,86,100),(1,102,107),(2,105,116),(4,102,124),(2,121,133),(3,124,142),(3,132,151),(3,140,160),(5,136,170),(4,151,179),(3,167,189),(5,163,201),(6,165,212),(6,174,222),(8,167,233),(6,194,245),(6,205,258),(5,225,270),(7,219,285),(9,211,298),(7,241,310),(9,233,325),(8,256,340),(7,280,356),(7,294,372),(9,286,389),(9,300,406)], (9, 314)),
  ([(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,1,1),(0,2,2),(0,3,3),(0,4,4),(0,5,5),(0,6,6),(0,7,7),(0,8,8),(0,9,9),(0,10,10),(0,11,11),(0,12,12),(0,13,13),(0,16,16),(0,19,19),(0,22,22),(0,25,25),(0,28,28),(0,31,31),(2,30,35),(0,39,39),(1,41,44),(1,45,48),(0,52,52),(1,54,57),(3,52,62),(2,60,67),(1,69,73),(1,75,79),(2,77,85),(1,86,91),(1,92,97),(3,90,104),(2,101,111),(2,108,118),(2,115,126),(4,112,134),(2,131,143),(3,134,152),(2,148,161),(4,145,171),(4,154,181),(4,163,191),(4,172,201),(6,167,211),(5,184,222),(6,186,233),(5,203,243),(7,197,255),(5,225,268),(6,228,281),(7,230,294),(9,222,306),(8,242,318),(7,263,332),(6,285,345),(8,278,361),(9,280,376),(6,325,390),(8,318,408),(10,309,424),(11,310,439),(8,358,454),(10,349,472),(10,364,490),(9,392,508)], (9, 408)),
  ([(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,1,1),(0,2,2),(0,3,3),(0,4,4),(0,5,5),(0,6,6),(0,7,7),(0,8,8),(0,9,9),(0,10,10),(0,11,11),(0,12,12),(0,13,13),(0,14,14),(0,17,17),(0,20,20),(0,23,23),(0,26,26),(0,29,29),(0,32,32),(0,35,35),(1,37,40),(1,41,44),(0,48,48),(1,50,53),(1,54,57),(0,61,61),(2,60,67),(2,65,72),(2,70,77),(1,79,83),(1,85,89),(1,91,96),(1,97,102),(3,95,109),(3,101,115),(2,112,122),(2,119,129),(2,126,137),(4,123,145),(3,136,153),(3,144,162),(2,158,170),(2,167,180),(4,164,190),(4,173,200),(3,189,210),(3,199,221),(5,195,232),(5,205,243),(5,215,255),(5,225,266),(7,219,277),(6,238,289),(6,249,302),(7,251,314),(9,243,326),(7,273,339),(6,295,354),(6,308,368),(6,321,383),(7,324,398),(9,316,413),(9,328,427),(11,318,441),(8,365,457),(10,356,473),(7,405,489),(8,409,507),(9,412,525),(11,402,543),(7,468,559),(9,460,580),(10,463,600),(12,452,619)], (12, 467)),
  ([(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,1,1),(0,2,2),(0,3,3),(0,4,4),(0,5,5),(0,6,6),(0,7,7),(0,8,8),(0,9,9),(0,10,10),(0,11,11),(0,12,12),(0,13,13),(0,14,14),(0,15,15),(0,18,18),(0,21,21),(0,24,24),(0,27,27),(0,30,30),(0,33,33),(0,36,36),(2,35,40),(0,44,44),(1,46,49),(1,50,53),(0,57,57),(1,59,62),(1,63,66),(3,61,71),(1,73,77),(2,75,82),(2,80,88),(1,89,93),(1,95,99),(3,93,106),(1,108,113),(3,106,120),(2,117,127),(3,119,134),(2,130,140),(2,137,148),(4,134,156),(3,147,164),(3,155,173),(3,163,181),(2,177,190),(4,174,200),(5,176,209),(3,198,219),(3,208,229),(3,218,240),(3,228,251),(5,224,262),(4,242,274),(4,253,286),(6,248,298),(6,259,310),(5,279,323),(6,282,336),(8,275,349),(8,286,362),(7,307,375),(6,329,388),(7,332,403),(9,324,417),(9,336,431),(8,359,445),(6,394,460),(7,398,477),(9,390,494),(8,416,510),(8,431,527),(10,422,545),(9,449,562),(11,439,579),(11,453,596),(13,441,613),(11,483,631),(11,499,650),(11,515,669),(13,503,688),(11,549,708),(11,567,729),(11,585,750)], (13, 573)),
  ([(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,1,1),(0,2,2),(0,3,3),(0,4,4),(0,5,5),(0,6,6),(0,7,7),(0,8,8),(0,9,9),(0,10,10),(0,11,11),(0,12,12),(0,13,13),(0,14,14),(0,15,15),(0,16,16),(0,19,19),(0,22,22),(0,25,25),(0,28,28),(0,31,31),(0,34,34),(0,37,37),(0,40,40),(1,42,45),(1,46,49),(0,53,53),(1,55,58),(1,59,62),(0,66,66),(1,68,72),(3,66,76),(2,74,81),(1,83,87),(2,85,93),(1,94,98),(2,96,104),(1,105,110),(3,103,116),(2,114,123),(2,121,131),(2,128,138),(2,135,145),(2,142,153),(3,144,160),(5,140,167),(3,158,175),(3,166,184),(3,174,192),(2,188,201),(4,185,211),(5,187,220),(4,202,229),(3,218,239),(4,221,250),(6,216,260),(3,247,270),(5,243,281),(4,261,293),(4,272,304),(6,267,317),(6,278,329),(5,298,342),(5,310,355),(5,322,368),(7,316,382),(7,328,395),(6,350,409),(6,363,423),(8,356,438),(8,369,453),(8,382,467),(8,395,482),(8,408,497),(10,399,512),(7,447,528),(9,439,545),(9,453,561),(9,467,577),(11,457,593),(10,484,610),(8,525,628),(8,542,647),(10,533,667),(11,536,686),(10,566,705),(9,597,724),(10,601,745),(12,590,765),(12,607,785),(12,624,805),(12,641,825),(14,628,846),(13,661,866),(12,695,887)], (12, 714)),
  ([(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,1,1),(0,2,2),(0,3,3),(0,4,4),(0,5,5),(0,6,6),(0,7,7),(0,8,8),(0,9,9),(0,10,10),(0,11,11),(0,12,12),(0,13,13),(0,14,14),(0,15,15),(0,16,16),(0,17,17),(0,20,20),(0,23,23),(0,26,26),(0,29,29),(0,32,32),(0,35,35),(0,38,38),(0,41,41),(2,40,45),(0,49,49),(1,51,54),(1,55,58),(0,62,62),(1,64,67),(1,68,71),(0,75,75),(1,78,82),(3,76,86),(2,84,91),(1,93,97),(1,99,103),(2,101,109),(1,110,114),(1,116,121),(1,122,127),(3,120,134),(2,131,141),(1,143,148),(2,146,156),(2,153,164),(4,150,172),(3,163,180),(4,165,188),(4,172,195),(3,185,203),(2,199,212),(3,202,221),(5,198,230),(4,213,240),(3,229,250),(4,232,260),(4,241,270),(6,236,280),(5,253,291),(4,271,302),(5,274,314),(5,284,324),(7,278,336),(6,297,348),(4,325,360),(6,320,373),(4,349,385),(6,344,400),(7,347,413),(6,369,427),(6,382,441),(6,395,455),(8,388,470),(7,412,486),(8,415,501),(7,439,515),(7,453,531),(9,445,547),(8,471,563),(8,486,580),(9,489,597),(11,479,613),(10,506,630),(10,521,647),(10,536,664),(9,564,681),(11,554,700),(10,584,719),(11,587,738),(11,603,756),(11,619,774),(13,607,793),(12,638,812),(11,670,832),(10,703,853),(12,692,875),(11,727,898),(12,731,920),(12,750,942),(12,769,964),(14,756,987),(12,809,1010),(13,813,1034)], (13, 833)),
  ([(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,1,1),(0,2,2),(0,3,3),(0,4,4),(0,5,5),(0,6,6),(0,7,7),(0,8,8),(0,9,9),(0,10,10),(0,11,11),(0,12,12),(0,13,13),(0,14,14),(0,15,15),(0,16,16),(0,17,17),(0,18,18),(0,21,21),(0,24,24),(0,27,27),(0,30,30),(0,33,33),(0,36,36),(0,39,39),(0,42,42),(0,45,45),(1,47,50),(1,51,54),(0,58,58),(1,60,63),(1,64,67),(0,71,71),(1,73,76),(1,77,81),(3,75,85),(1,87,91),(3,85,96),(2,94,102),(1,103,107),(1,109,113),(1,115,119),(2,117,126),(4,114,131),(1,133,138),(3,131,145),(2,142,152),(2,149,159),(2,156,166),(1,168,174),(1,176,182),(3,174,191),(3,182,199),(3,190,208),(3,198,216),(4,200,225),(6,195,233),(5,209,241),(4,224,250),(4,233,260),(4,242,270),(3,258,279),(3,268,290),(5,264,301),(5,274,312),(5,284,323),(5,294,334),(4,312,344),(6,307,357),(6,318,369),(5,338,381),(7,332,394),(5,360,405),(5,372,418),(5,384,431),(7,378,445),(5,409,458),(7,403,472),(4,445,485),(6,440,502),(8,433,517),(7,457,532),(7,471,547),(7,485,563),(9,477,579),(8,503,595),(7,530,612),(8,534,629),(9,537,646),(11,527,662),(9,567,680),(9,583,698),(9,599,715),(8,628,733),(10,619,753),(10,636,772),(11,639,791),(10,669,809),(10,686,828),(12,675,848),(12,692,867),(12,709,887),(10,756,906),(12,745,928),(12,764,950),(11,798,971),(13,786,993),(13,804,1014),(15,790,1035),(14,825,1056),(14,844,1078),(13,880,1100),(15,866,1124),(14,904,1148),(13,943,1173),(12,983,1198)], (13, 988)),
  ([(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,1,1),(0,2,2),(0,3,3),(0,4,4),(0,5,5),(0,6,6),(0,7,7),(0,8,8),(0,9,9),(0,10,10),(0,11,11),(0,12,12),(0,13,13),(0,14,14),(0,15,15),(0,16,16),(0,17,17),(0,18,18),(0,19,19),(0,22,22),(0,25,25),(0,28,28),(0,31,31),(0,34,34),(0,37,37),(0,40,40),(0,43,43),(0,46,46),(2,45,50),(0,54,54),(1,56,59),(1,60,63),(0,67,67),(1,69,72),(1,73,76),(0,80,80),(2,79,86),(1,87,91),(3,85,95),(1,97,101),(2,99,107),(1,108,112),(2,110,118),(1,119,123),(1,125,130),(3,123,136),(2,134,143),(4,131,149),(2,146,156),(2,153,163),(2,160,170),(2,167,177),(2,174,185),(4,171,193),(3,184,201),(3,192,209),(2,206,218),(3,209,227),(2,223,236),(3,226,245),(5,222,254),(3,243,263),(5,239,273),(5,247,281),(4,262,290),(3,278,300),(5,274,311),(4,291,321),(6,286,332),(4,311,342),(4,322,354),(4,333,366),(6,328,378),(6,339,390),(6,350,402),(7,352,413),(4,389,425),(5,393,439),(5,405,452),(7,399,465),(6,421,479),(8,414,492),(6,445,505),(6,458,519),(5,481,533),(7,475,549),(8,478,563),(7,502,578),(8,505,593),(10,496,608),(6,557,626),(8,550,643),(8,565,660),(8,580,676),(10,571,693),(9,599,711),(9,615,728),(9,631,746),(8,660,764),(8,677,783),(10,668,802),(10,685,821),(11,688,840),(9,732,858),(9,750,878),(11,740,899),(12,743,918),(11,775,938),(9,823,958),(11,813,981),(12,817,1002),(12,836,1024),(13,839,1045),(12,873,1066),(14,860,1088),(12,912,1110),(14,899,1133),(13,935,1155),(14,938,1177),(16,923,1200),(13,996,1224),(13,1018,1249),(14,1022,1274),(16,1007,1298),(14,1065,1323),(16,1050,1348),(16,1071,1372),(16,1092,1396)], (15, 1132)),
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem gy_verified : verifyAll 3 [0, 0, 1] gyRows = true := by decide

set_option maxRecDepth 8192 in
private theorem gy_final_len : (runRows [0, 0, 1] gyRows).length = 148 := by decide

private theorem gy_rows_len : gyRows.length = 18 := by decide

private theorem ramsey_3_20 :
    ∀ (G : SimpleGraph (Fin 156)), G.CliqueFree 3 → ∃ s, G.IsNIndepSet 20 s := by
  have h20 : RowSound 20 (runRows [0, 0, 1] gyRows) := by
    have h := verifyAll_sound 3 [0, 0, 1] gyRows (by decide) rowSound_two gy_verified
    rwa [gy_rows_len] at h
  intro G htri
  by_contra hno
  push Not at hno
  have hlt := (h20 156 G htri hno).1
  rw [gy_final_len] at hlt
  omega

theorem H_156_ge_20 : 20 ≤ Erdos151.H 156 := by
  unfold Erdos151.H
  apply le_csSup
  · refine ⟨156, fun k hk => ?_⟩
    obtain ⟨s, hs⟩ := hk ⊥ (SimpleGraph.cliqueFree_bot (by decide))
    have hcard : s.card ≤ 156 := by
      simpa using Finset.card_le_univ s
    have hkeq : s.card = k := hs.card_eq
    omega
  · exact ramsey_3_20

end OMA.Erdos151_H156_GraverYackel

theorem OMA.solution : OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R2_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro n hH hn
  subst hn
  have hge := OMA.Erdos151_H156_GraverYackel.H_156_ge_20
  omega
