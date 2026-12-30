import OMAReductions.R_arxiv_2507_10266_R2_H1_R1

-- Step arxiv-2507.10266.R2.H1.R1.H2
-- Credit: @PythonProgrammer77

open SimpleGraph OMA.S_arxiv_2507_10266

namespace OMA.P_DirBK_H2

-- 1. Basic triangle helper and Mantel's theorem (2 * ∑ deg(u) ≤ |V|^2 for triangle-free graphs)
private lemma isNClique3_triple {α : Type} [DecidableEq α] {G : SimpleGraph α} {a b c : α}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hac : G.Adj a c) :
    G.IsNClique 3 ({a, b, c} : Finset α) := by
  have h1 : a ≠ b := G.ne_of_adj hab
  have h2 : b ≠ c := G.ne_of_adj hbc
  have h3 : a ≠ c := G.ne_of_adj hac
  refine ⟨?_, ?_⟩
  · intro x hx y hy hxy
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact absurd rfl hxy
    · exact hab
    · exact hac
    · exact hab.symm
    · exact absurd rfl hxy
    · exact hbc
    · exact hac.symm
    · exact hbc.symm
    · exact absurd rfl hxy
  · rw [Finset.card_insert_of_notMem (by simp [h1, h3]),
      Finset.card_insert_of_notMem (by simp [h2]), Finset.card_singleton]

private lemma mantel_sum_deg {α : Type} [Fintype α] [DecidableEq α] (H : SimpleGraph α)
    [DecidableRel H.Adj] (htf : H.CliqueFree 3) :
    2 * (∑ u : α, H.degree u) ≤ (Fintype.card α) ^ 2 := by
  by_cases hne : (Finset.univ : Finset α).Nonempty
  · obtain ⟨v, _, hvmax⟩ := Finset.exists_max_image Finset.univ (fun u => H.degree u) hne
    set N := H.neighborFinset v
    have hsplit : (∑ u : α, H.degree u) = (∑ u ∈ N, H.degree u) + (∑ u ∈ Nᶜ, H.degree u) :=
      (Finset.sum_add_sum_compl N (fun u => H.degree u)).symm
    have hdisj : ∀ u ∈ N, Disjoint (H.neighborFinset u) N := by
      intro u hu
      rw [Finset.disjoint_left]
      intro w hwu hwv
      rw [SimpleGraph.mem_neighborFinset] at hu hwu hwv
      exact htf {v, u, w} (isNClique3_triple hu hwu hwv)
    have hle1 : ∀ u ∈ N, H.degree u ≤ Fintype.card α - N.card := by
      intro u hu
      have hsub : H.neighborFinset u ⊆ Nᶜ := Finset.subset_compl_iff_disjoint_right.mpr (hdisj u hu)
      calc H.degree u = (H.neighborFinset u).card := (H.card_neighborFinset_eq_degree u).symm
        _ ≤ Nᶜ.card := Finset.card_le_card hsub
        _ = Fintype.card α - N.card := Finset.card_compl N
    have hsum1 : (∑ u ∈ N, H.degree u) ≤ N.card * (Fintype.card α - N.card) := by
      calc (∑ u ∈ N, H.degree u) ≤ ∑ _u ∈ N, (Fintype.card α - N.card) := Finset.sum_le_sum hle1
        _ = N.card * (Fintype.card α - N.card) := by simp
    have hsum2 : (∑ u ∈ Nᶜ, H.degree u) ≤ (Fintype.card α - N.card) * N.card := by
      calc (∑ u ∈ Nᶜ, H.degree u) ≤ ∑ _u ∈ Nᶜ, N.card := Finset.sum_le_sum fun u _ => by
            rw [H.card_neighborFinset_eq_degree]; exact hvmax u (Finset.mem_univ u)
        _ = Nᶜ.card * N.card := by simp
        _ = (Fintype.card α - N.card) * N.card := by rw [Finset.card_compl]
    have hNle : N.card ≤ Fintype.card α := Finset.card_le_univ N
    have hbound : 2 * (∑ u : α, H.degree u) ≤ 4 * (N.card * (Fintype.card α - N.card)) := by
      rw [hsplit]
      have hcomm : (Fintype.card α - N.card) * N.card = N.card * (Fintype.card α - N.card) := Nat.mul_comm _ _
      omega
    have hquad : 4 * (N.card * (Fintype.card α - N.card)) ≤ (Fintype.card α) ^ 2 := by
      zify [hNle]
      nlinarith [sq_nonneg ((2 : ℤ) * (N.card : ℤ) - (Fintype.card α : ℤ))]
    exact hbound.trans hquad
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    have h0 : Fintype.card α = 0 := by rw [← Finset.card_univ, hne, Finset.card_empty]
    have hs : (∑ u : α, H.degree u) = 0 := by rw [hne, Finset.sum_empty]
    omega

-- 2. Andrásfai–Erdős–Sós Theorem (1974):
--    Every triangle-free graph on n vertices with 5 * δ > 2 * n is bipartite (hence has an
--    independent set of size ≥ ⌈n / 2⌉)!
private def HasOddCycleSeq {α : Type} (G : SimpleGraph α) (m : ℕ) : Prop :=
  Odd m ∧ 1 ≤ m ∧ ∃ c : Fin m → α, ∀ i : Fin m, G.Adj (c i) (c ⟨(i.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)

private lemma exists_odd_cycle_seq_of_walk {α : Type} {G : SimpleGraph α} {v : α}
    (w : G.Walk v v) (hodd : Odd w.length) : HasOddCycleSeq G w.length := by
  have hm1 : 1 ≤ w.length := by rcases hodd with ⟨k, hk⟩; omega
  refine ⟨hodd, hm1, fun i => w.getVert i.val, fun i => ?_⟩
  by_cases hlast : i.val + 1 < w.length
  · have hmod : (i.val + 1) % w.length = i.val + 1 := Nat.mod_eq_of_lt hlast
    simp only [hmod]
    exact w.adj_getVert_succ (by omega)
  · have heq : i.val + 1 = w.length := by omega
    have hmod : (i.val + 1) % w.length = 0 := by rw [heq, Nat.mod_self]
    simp only [hmod, SimpleGraph.Walk.getVert_zero]
    have h1 := w.adj_getVert_succ (show i.val < w.length by omega)
    rw [heq, SimpleGraph.Walk.getVert_length] at h1
    exact h1

private lemma bipartite_of_no_odd_cycle_seq {α : Type} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (hno : ∀ m : ℕ, ¬ HasOddCycleSeq G m) :
    ∃ A B : Finset α, Disjoint A B ∧ A ∪ B = Finset.univ ∧
      (∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y) ∧ (∀ x ∈ B, ∀ y ∈ B, ¬ G.Adj x y) := by
  classical
  let A : Finset α := Finset.univ.filter fun v =>
    ∃ p : G.Walk (G.connectedComponentMk v).out v, Even p.length
  let B : Finset α := Aᶜ
  refine ⟨A, B, disjoint_compl_right, Finset.union_compl A, ?_, ?_⟩
  · intro x hx y hy hxy
    obtain ⟨px, hpx⟩ := (Finset.mem_filter.mp hx).2
    obtain ⟨py, hpy⟩ := (Finset.mem_filter.mp hy).2
    have hcc : G.connectedComponentMk x = G.connectedComponentMk y :=
      SimpleGraph.ConnectedComponent.eq.mpr hxy.reachable
    have hpy_ex : ∃ py' : G.Walk (G.connectedComponentMk x).out y, Even py'.length := by
      rw [hcc]; exact ⟨py, hpy⟩
    obtain ⟨py', hpy'⟩ := hpy_ex
    let w : G.Walk (G.connectedComponentMk x).out (G.connectedComponentMk x).out :=
      px.append (SimpleGraph.Walk.cons hxy py'.reverse)
    have hodd : Odd w.length := by
      simp only [w, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_reverse]
      rcases hpx with ⟨a, ha⟩; rcases hpy' with ⟨b, hb⟩
      exact ⟨a + b, by omega⟩
    exact hno w.length (exists_odd_cycle_seq_of_walk w hodd)
  · intro x hx y hy hxy
    have hx_not : ¬ ∃ p : G.Walk (G.connectedComponentMk x).out x, Even p.length := by
      intro h; exact (Finset.mem_compl.mp hx) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have hy_not : ¬ ∃ p : G.Walk (G.connectedComponentMk y).out y, Even p.length := by
      intro h; exact (Finset.mem_compl.mp hy) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have hrx : G.Reachable (G.connectedComponentMk x).out x :=
      SimpleGraph.ConnectedComponent.exact (G.connectedComponentMk x).out_eq
    have hry : G.Reachable (G.connectedComponentMk y).out y :=
      SimpleGraph.ConnectedComponent.exact (G.connectedComponentMk y).out_eq
    obtain ⟨px⟩ := hrx
    obtain ⟨py⟩ := hry
    have hpx_odd : Odd px.length := Nat.not_even_iff_odd.mp fun he => hx_not ⟨px, he⟩
    have hpy_odd : Odd py.length := Nat.not_even_iff_odd.mp fun he => hy_not ⟨py, he⟩
    have hcc : G.connectedComponentMk x = G.connectedComponentMk y :=
      SimpleGraph.ConnectedComponent.eq.mpr hxy.reachable
    have hpy_ex : ∃ py' : G.Walk (G.connectedComponentMk x).out y, Odd py'.length := by
      rw [hcc]; exact ⟨py, hpy_odd⟩
    obtain ⟨py', hpy'_odd⟩ := hpy_ex
    let w : G.Walk (G.connectedComponentMk x).out (G.connectedComponentMk x).out :=
      px.append (SimpleGraph.Walk.cons hxy py'.reverse)
    have hodd : Odd w.length := by
      simp only [w, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_reverse]
      rcases hpx_odd with ⟨a, ha⟩; rcases hpy'_odd with ⟨b, hb⟩
      exact ⟨a + b + 1, by omega⟩
    exact hno w.length (exists_odd_cycle_seq_of_walk w hodd)

private lemma andrasfai_erdos_sos {α : Type} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj]
    (htf : G.CliqueFree 3) (δ : ℕ) (hmin : ∀ v : α, δ ≤ G.degree v)
    (hd : 2 * Fintype.card α < 5 * δ) :
    ∃ A B : Finset α, Disjoint A B ∧ A ∪ B = Finset.univ ∧
      (∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y) ∧ (∀ x ∈ B, ∀ y ∈ B, ¬ G.Adj x y) := by
  classical
  apply bipartite_of_no_odd_cycle_seq G
  by_contra hhas
  push Not at hhas
  -- Take minimum length m with HasOddCycleSeq G m!
  let m := Nat.find hhas
  have hm_spec : HasOddCycleSeq G m := Nat.find_spec hhas
  have hm_min : ∀ k < m, ¬ HasOddCycleSeq G k := fun k hk => Nat.find_min hhas hk
  obtain ⟨hm_odd, hm_pos, c, hc_adj⟩ := hm_spec
  -- Helper: modular index into c
  let idx (k : ℕ) : Fin m := ⟨k % m, Nat.mod_lt _ (by omega)⟩
  have hstep : ∀ k : ℕ, G.Adj (c (idx k)) (c (idx (k + 1))) := by
    intro k
    have h1 := hc_adj (idx k)
    have hidx_eq : (⟨((idx k).val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt (idx k).isLt)⟩ : Fin m) = idx (k + 1) := by
      apply Fin.ext; dsimp only [idx]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rwa [hidx_eq] at h1
  -- m ≠ 1 (loopless) and m ≠ 3 (triangle-free), so m ≥ 5!
  have hm_ge5 : 5 ≤ m := by
    rcases hm_odd with ⟨t, ht⟩
    by_cases ht0 : t = 0
    · have hm1 : m = 1 := by omega
      have h0 : G.Adj (c (idx 0)) (c (idx 1)) := hstep 0
      have heq : idx 0 = idx 1 := Fin.ext (by simp [idx, hm1])
      rw [heq] at h0; exact False.elim (G.loopless.irrefl _ h0)
    · by_cases ht1 : t = 1
      · have hm3 : m = 3 := by omega
        have h01 := hstep 0
        have h12 := hstep 1
        have h23 := hstep 2
        have h30 : idx 3 = idx 0 := Fin.ext (by simp [idx, hm3])
        rw [h30] at h23
        exact False.elim (htf {c (idx 0), c (idx 1), c (idx 2)} (isNClique3_triple h01 h12 h23.symm))
      · omega
  -- Key lemma: if G.Adj v (c (idx a)) and G.Adj v (c (idx (a + d))) with d odd and d + 2 < m,
  -- then HasOddCycleSeq G (d + 2), contradicting minimality!
  have hshortcut : ∀ (v : α) (a d : ℕ), Odd d → d + 2 < m →
      G.Adj v (c (idx a)) → G.Adj v (c (idx (a + d))) → False := by
    intro v a d hd_odd hlt hv1 hv2
    apply hm_min (d + 2) hlt
    refine ⟨by rcases hd_odd with ⟨r, hr⟩; exact ⟨r + 1, by omega⟩, by omega,
      fun j : Fin (d + 2) => if j.val = 0 then v else c (idx (a + (j.val - 1))), ?_⟩
    intro j
    by_cases hj0 : j.val = 0
    · have hmod : (0 + 1) % (d + 2) = 1 := Nat.mod_eq_of_lt (by omega)
      simp only [hj0, ↓reduceIte, hmod, Nat.one_ne_zero, Nat.sub_self, Nat.add_zero]
      exact hv1
    · by_cases hjlast : j.val = d + 1
      · have hmod : (d + 1 + 1) % (d + 2) = 0 := Nat.mod_self (d + 2)
        simp only [hjlast, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, hmod,
          Nat.add_sub_cancel]
        exact hv2.symm
      · have hlt' : j.val + 1 < d + 2 := by omega
        have hmod : (j.val + 1) % (d + 2) = j.val + 1 := Nat.mod_eq_of_lt hlt'
        have hnz : j.val + 1 ≠ 0 := by omega
        simp only [hj0, hmod, hnz, ↓reduceIte]
        have heq : a + (j.val + 1 - 1) = a + (j.val - 1) + 1 := by omega
        rw [heq]
        exact hstep (a + (j.val - 1))
  -- Every v : α is adjacent to AT MOST 2 indices i : Fin m!
  have hdeg_on_c : ∀ v : α, (Finset.univ.filter fun i : Fin m => G.Adj v (c i)).card ≤ 2 := by
    intro v
    by_contra hgt2
    have hge3 : 3 ≤ (Finset.univ.filter fun i : Fin m => G.Adj v (c i)).card := by omega
    obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hge3
    obtain ⟨i0, i1, i2, h01, h02, h12, hSeq⟩ := Finset.card_eq_three.mp hScard
    -- Sort i0, i1, i2 into strictly increasing order a < b < e in Fin m!
    have hex_ord : ∃ a b e : Fin m, a.val < b.val ∧ b.val < e.val ∧
        G.Adj v (c a) ∧ G.Adj v (c b) ∧ G.Adj v (c e) := by
      have ha : G.Adj v (c i0) := (Finset.mem_filter.mp (hSsub (by rw [hSeq]; simp))).2
      have hb : G.Adj v (c i1) := (Finset.mem_filter.mp (hSsub (by rw [hSeq]; simp))).2
      have he : G.Adj v (c i2) := (Finset.mem_filter.mp (hSsub (by rw [hSeq]; simp))).2
      have h01' : i0.val ≠ i1.val := fun h => h01 (Fin.ext h)
      have h02' : i0.val ≠ i2.val := fun h => h02 (Fin.ext h)
      have h12' : i1.val ≠ i2.val := fun h => h12 (Fin.ext h)
      rcases lt_or_gt_of_ne h01' with h | h
      · rcases lt_or_gt_of_ne h12' with h' | h'
        · exact ⟨i0, i1, i2, h, h', ha, hb, he⟩
        · rcases lt_or_gt_of_ne h02' with h'' | h''
          · exact ⟨i0, i2, i1, h'', h', ha, he, hb⟩
          · exact ⟨i2, i0, i1, h'', h, he, ha, hb⟩
      · rcases lt_or_gt_of_ne h02' with h' | h'
        · exact ⟨i1, i0, i2, h, h', hb, ha, he⟩
        · rcases lt_or_gt_of_ne h12' with h'' | h''
          · exact ⟨i1, i2, i0, h'', h', hb, he, ha⟩
          · exact ⟨i2, i1, i0, h'', h, he, hb, ha⟩
    obtain ⟨a, b, e, hab, hbe, hva, hvb, hve⟩ := hex_ord
    let d1 := b.val - a.val
    let d2 := e.val - b.val
    let d3 := m + a.val - e.val
    have hsum : d1 + d2 + d3 = m := by have := e.isLt; omega
    -- Each gap d_k ≥ 2 (else triangle {v, c_x, c_{x+1}}!)
    have hidx_fin : ∀ x : Fin m, idx x.val = x := fun x => Fin.ext (Nat.mod_eq_of_lt x.isLt)
    have hga : G.Adj v (c (idx a.val)) := by rwa [hidx_fin]
    have hgb : G.Adj v (c (idx b.val)) := by rwa [hidx_fin]
    have hge : G.Adj v (c (idx e.val)) := by rwa [hidx_fin]
    have hd1_ge2 : 2 ≤ d1 := by
      by_contra hlt; have h1 : b.val = a.val + 1 := by omega
      rw [h1] at hgb
      exact htf {v, c (idx a.val), c (idx (a.val + 1))} (isNClique3_triple hga (hstep a.val) hgb)
    have hd2_ge2 : 2 ≤ d2 := by
      by_contra hlt; have h1 : e.val = b.val + 1 := by omega
      rw [h1] at hge
      exact htf {v, c (idx b.val), c (idx (b.val + 1))} (isNClique3_triple hgb (hstep b.val) hge)
    have hd3_ge2 : 2 ≤ d3 := by
      by_contra hlt; have h1 : e.val + 1 = m + a.val := by omega
      have hmod : idx (e.val + 1) = idx a.val := Fin.ext (by simp [idx, h1])
      have hs := hstep e.val; rw [hmod] at hs
      exact htf {v, c (idx e.val), c (idx a.val)} (isNClique3_triple hge hs hga)
    -- Since d1 + d2 + d3 = m is odd, at least one of d1, d2, d3 is odd!
    by_cases o1 : Odd d1
    · have hb_eq : a.val + d1 = b.val := by omega
      exact hshortcut v a.val d1 o1 (by omega) hga (by rwa [hb_eq])
    · by_cases o2 : Odd d2
      · have he_eq : b.val + d2 = e.val := by omega
        exact hshortcut v b.val d2 o2 (by omega) hgb (by rwa [he_eq])
      · have o3 : Odd d3 := by
          have e1 : Even d1 := Nat.not_odd_iff_even.mp o1
          have e2 : Even d2 := Nat.not_odd_iff_even.mp o2
          rcases e1 with ⟨r1, hr1⟩; rcases e2 with ⟨r2, hr2⟩; rcases hm_odd with ⟨rm, hrm⟩
          exact ⟨rm - r1 - r2, by omega⟩
        have ha_eq : idx (e.val + d3) = idx a.val := Fin.ext (by
          have : e.val + d3 = m + a.val := by omega
          simp [idx, this])
        exact hshortcut v e.val d3 o3 (by omega) hge (by rwa [ha_eq])
  -- Double count edges between Fin m (via c) and α!
  have hdouble : (∑ i : Fin m, G.degree (c i)) =
      ∑ v : α, (Finset.univ.filter fun i : Fin m => G.Adj v (c i)).card := by
    have h1 : ∀ i : Fin m, G.degree (c i) = ∑ v : α, if G.Adj v (c i) then 1 else 0 := by
      intro i
      rw [← G.card_neighborFinset_eq_degree, Finset.card_eq_sum_ones]
      have hf : G.neighborFinset (c i) = Finset.univ.filter (fun v => G.Adj v (c i)) := by
        ext v; simp [SimpleGraph.mem_neighborFinset, G.adj_comm]
      rw [hf, ← Finset.card_eq_sum_ones, Finset.card_filter]
    simp_rw [h1, Finset.card_filter]
    rw [Finset.sum_comm]
  have hlb : 5 * δ ≤ ∑ i : Fin m, G.degree (c i) := by
    calc 5 * δ ≤ m * δ := Nat.mul_le_mul_right δ hm_ge5
      _ = ∑ _i : Fin m, δ := by simp
      _ ≤ ∑ i : Fin m, G.degree (c i) := Finset.sum_le_sum fun i _ => hmin (c i)
  have hub : (∑ v : α, (Finset.univ.filter fun i : Fin m => G.Adj v (c i)).card) ≤ 2 * Fintype.card α := by
    calc (∑ v : α, (Finset.univ.filter fun i : Fin m => G.Adj v (c i)).card)
        ≤ ∑ _v : α, 2 := Finset.sum_le_sum fun v _ => hdeg_on_c v
      _ = 2 * Fintype.card α := by simp [Nat.mul_comm]
  omega

-- 3. Main proof of arxiv-2507.10266.R2.H1.R1.H2: the hypotheses are contradictory!
theorem main_proof : OMA.R_arxiv_2507_10266_R2_H1_R1.H2 := by
  classical
  intro n Δ D hirr hΔ9 hn_lb hno_biclique _ hdeg_prod hno_match hno_tri
  exfalso
  -- Define the weak-pair graph W on Fin n!
  let W : SimpleGraph (Fin n) := {
    Adj := fun u v => u ≠ v ∧ ¬ (D u v ∧ D v u)
    symm := ⟨fun _ _ ⟨hne, h⟩ => ⟨hne.symm, fun ⟨h1, h2⟩ => h ⟨h2, h1⟩⟩⟩
    loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩
  }
  -- (P1) W is triangle-free!
  have hW_tf : W.CliqueFree 3 := by
    intro t ht
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp ht.2
    have h1 : W.Adj a b := ht.1 (by simp) (by simp) hab
    have h2 : W.Adj a c := ht.1 (by simp) (by simp) hac
    have h3 : W.Adj b c := ht.1 (by simp) (by simp) hbc
    exact hno_tri ⟨a, b, c, hab, hac, hbc, h1.2, h2.2, h3.2⟩
  -- (P2) α(W) ≤ Δ - 1 (no independent set of size Δ)!
  have hW_alpha : ∀ I : Finset (Fin n), (∀ x ∈ I, ∀ y ∈ I, ¬ W.Adj x y) → I.card ≤ Δ - 1 := by
    intro I hIind
    by_contra hgt
    have hge : Δ ≤ I.card := by omega
    obtain ⟨T, hTI, hTcard⟩ := Finset.exists_subset_card_eq hge
    let g : Fin Δ ≃ ↥T := (Fintype.equivFinOfCardEq (show Fintype.card ↥T = Δ by rw [Fintype.card_coe, hTcard])).symm
    let e : Fin Δ ↪ Fin n := ⟨fun i => (g i).val, fun _ _ h => g.injective (Subtype.ext h)⟩
    apply hno_biclique e
    intro i j hij
    have hne : e i ≠ e j := e.injective.ne hij
    have hnotW : ¬ W.Adj (e i) (e j) := hIind (e i) (hTI (g i).2) (e j) (hTI (g j).2)
    have hboth : D (e i) (e j) ∧ D (e j) (e i) := by
      by_contra hnot; exact hnotW ⟨hne, hnot⟩
    exact hboth.1
  -- (P3) δ(W) ≥ n - Δ - 1 and Δ(W) ≤ Δ - 1, hence n ≤ 2 * Δ!
  have hW_deg_lb : ∀ v : Fin n, n - Δ - 1 ≤ W.degree v := by
    intro v
    let B : Finset (Fin n) := (Finset.univ.erase v) \ W.neighborFinset v
    have hB_card : B.card = n - 1 - W.degree v := by
      have hsub : W.neighborFinset v ⊆ Finset.univ.erase v := fun w hw =>
        Finset.mem_erase.mpr ⟨(W.ne_of_adj ((SimpleGraph.mem_neighborFinset _ _ _).mp hw)).symm, Finset.mem_univ _⟩
      rw [Finset.card_sdiff_of_subset hsub, Finset.card_erase_of_mem (Finset.mem_univ v),
        Finset.card_univ, Fintype.card_fin, W.card_neighborFinset_eq_degree]
    have hB_out : (B : Set (Fin n)) ⊆ {w | D v w} := by
      intro w hw
      obtain ⟨hwe, hwn⟩ := Finset.mem_sdiff.mp (Finset.mem_coe.mp hw)
      have hne : v ≠ w := (Finset.mem_erase.mp hwe).1.symm
      have hnotW : ¬ W.Adj v w := fun h => hwn ((SimpleGraph.mem_neighborFinset _ _ _).mpr h)
      have hboth : D v w ∧ D w v := by by_contra h; exact hnotW ⟨hne, h⟩
      exact hboth.1
    have hB_in : (B : Set (Fin n)) ⊆ {w | D w v} := by
      intro w hw
      obtain ⟨hwe, hwn⟩ := Finset.mem_sdiff.mp (Finset.mem_coe.mp hw)
      have hne : v ≠ w := (Finset.mem_erase.mp hwe).1.symm
      have hnotW : ¬ W.Adj v w := fun h => hwn ((SimpleGraph.mem_neighborFinset _ _ _).mpr h)
      have hboth : D v w ∧ D w v := by by_contra h; exact hnotW ⟨hne, h⟩
      exact hboth.2
    have hle_out : B.card ≤ outDegree D v := by
      rw [outDegree, ← Set.ncard_coe_finset B]
      exact Set.ncard_le_ncard hB_out (Set.toFinite _)
    have hle_in : B.card ≤ inDegree D v := by
      rw [inDegree, ← Set.ncard_coe_finset B]
      exact Set.ncard_le_ncard hB_in (Set.toFinite _)
    have hsq : B.card * B.card ≤ Δ * Δ := by
      have h1 := Nat.mul_le_mul hle_in hle_out
      have h2 := hdeg_prod v
      rw [sq] at h2
      exact h1.trans h2
    have hBle : B.card ≤ Δ := by nlinarith
    omega
  have hW_deg_ub : ∀ v : Fin n, W.degree v ≤ Δ - 1 := by
    intro v
    rw [← W.card_neighborFinset_eq_degree]
    apply hW_alpha (W.neighborFinset v)
    intro x hx y hy hxy
    exact hW_tf {v, x, y} (isNClique3_triple ((SimpleGraph.mem_neighborFinset _ _ _).mp hx) hxy ((SimpleGraph.mem_neighborFinset _ _ _).mp hy))
  have hn_le : n ≤ 2 * Δ := by
    let v0 : Fin n := ⟨0, by omega⟩
    have h1 := hW_deg_lb v0
    have h2 := hW_deg_ub v0
    omega
  -- Split: Case I (n ∈ {2*Δ - 1, 2*Δ}) -> Andrásfai–Erdős–Sós gives α(W) ≥ Δ immediately!
  by_cases hhigh : 2 * Δ - 1 ≤ n
  · have h5d : 2 * Fintype.card (Fin n) < 5 * (n - Δ - 1) := by
      rw [Fintype.card_fin]; omega
    obtain ⟨A, B, hdisj, hunion, hAind, hBind⟩ := andrasfai_erdos_sos W hW_tf (n - Δ - 1) hW_deg_lb h5d
    have hsum : A.card + B.card = n := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
    have hA := hW_alpha A hAind
    have hB := hW_alpha B hBind
    omega
  -- Case II: Δ + 2 ≤ n ≤ 2 * Δ - 2! Join W with K_t where t = 2 * Δ - n - 2!
  have hn_le2 : n ≤ 2 * Δ - 2 := by omega
  let t : ℕ := 2 * Δ - n - 2
  have hnt_eq : n + t = 2 * Δ - 2 := by omega
  let Wstar : SimpleGraph (Fin n ⊕ Fin t) := {
    Adj := fun a b => match a, b with
      | Sum.inl u, Sum.inl v => W.Adj u v
      | Sum.inl _, Sum.inr _ => True
      | Sum.inr _, Sum.inl _ => True
      | Sum.inr i, Sum.inr j => i ≠ j
    symm := ⟨fun a b h => by
      rcases a with u | i <;> rcases b with v | j
      · exact h.symm
      · trivial
      · trivial
      · exact h.symm⟩
    loopless := ⟨fun a h => by
      rcases a with u | i
      · exact W.loopless.irrefl u h
      · exact h rfl⟩
  }
  -- Show Wstar has NO perfect matching!
  have hno_pm : ∀ M : Wstar.Subgraph, ¬ M.IsPerfectMatching := by
    intro M hM
    -- For every a : Fin n ⊕ Fin t, get its unique M-partner!
    have hpartner : ∀ a : Fin n ⊕ Fin t, ∃! b, M.Adj a b := fun a => hM.1 (hM.2 a)
    let partner (a : Fin n ⊕ Fin t) : Fin n ⊕ Fin t := Classical.choose (hpartner a)
    have hpadj : ∀ a, M.Adj a (partner a) := fun a => (Classical.choose_spec (hpartner a)).1
    have hpuniq : ∀ a b, M.Adj a b → b = partner a := fun a b h => (Classical.choose_spec (hpartner a)).2 b h
    have hpinv : ∀ a, partner (partner a) = a := fun a => (hpuniq (partner a) a (M.adj_symm (hpadj a))).symm
    have hpinj : Function.Injective partner := Function.LeftInverse.injective hpinv
    -- Vertices u : Fin n whose partner is in Fin t: at most t of them!
    let Cross : Finset (Fin n) := Finset.univ.filter fun u => (partner (Sum.inl u)).isRight
    have hCross_le : Cross.card ≤ t := by
      have himg : Cross.image (fun u => partner (Sum.inl u)) ⊆ (Finset.univ : Finset (Fin t)).image Sum.inr := by
        intro b hb
        obtain ⟨u, huC, rfl⟩ := Finset.mem_image.mp hb
        have hr : (partner (Sum.inl u)).isRight = true := (Finset.mem_filter.mp huC).2
        cases h : partner (Sum.inl u) with
        | inl _ => simp [h] at hr
        | inr j => exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
      have hinj_c : Function.Injective (fun u : Fin n => partner (Sum.inl u)) :=
        fun _ _ h => Sum.inl.inj (hpinj h)
      calc Cross.card = (Cross.image (fun u => partner (Sum.inl u))).card := (Finset.card_image_of_injective _ hinj_c).symm
        _ ≤ ((Finset.univ : Finset (Fin t)).image Sum.inr).card := Finset.card_le_card himg
        _ = t := by rw [Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ, Fintype.card_fin]
    -- Internal matched vertices: u : Fin n with partner (Sum.inl u) = Sum.inl v!
    let IntV : Finset (Fin n) := Crossᶜ
    have hInt_card : n - t ≤ IntV.card := by
      have := Finset.card_add_card_compl Cross
      rw [Fintype.card_fin] at this
      change Cross.card + IntV.card = n at this
      omega
    -- For u ∈ IntV, let q u be the Fin n vertex with partner (Sum.inl u) = Sum.inl (q u)!
    have hInt_ex : ∀ u ∈ IntV, ∃ v : Fin n, partner (Sum.inl u) = Sum.inl v := by
      intro u hu
      have hnotR : ¬ (partner (Sum.inl u)).isRight = true := by
        intro h; exact (Finset.mem_compl.mp hu) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      cases h : partner (Sum.inl u) with
      | inl v => exact ⟨v, rfl⟩
      | inr j => simp [h] at hnotR
    let p : Fin n → Fin n := fun u =>
      match partner (Sum.inl u) with
      | Sum.inl v => v
      | Sum.inr _ => u
    have hp_eq : ∀ u ∈ IntV, partner (Sum.inl u) = Sum.inl (p u) := by
      intro u hu; obtain ⟨v, hv⟩ := hInt_ex u hu; simp [p, hv]
    have hp_inv : ∀ u ∈ IntV, p u ∈ IntV ∧ p (p u) = u ∧ W.Adj u (p u) := by
      intro u hu
      have heq := hp_eq u hu
      have hback : partner (Sum.inl (p u)) = Sum.inl u := by rw [← heq, hpinv]
      have hpu_in : p u ∈ IntV := by
        rw [Finset.mem_compl, Finset.mem_filter]; intro ⟨_, hr⟩; simp [hback] at hr
      have hpp : p (p u) = u := by simp [p, hback]
      have hadj_star : Wstar.Adj (Sum.inl u) (Sum.inl (p u)) := M.adj_sub (heq ▸ hpadj (Sum.inl u))
      exact ⟨hpu_in, hpp, hadj_star⟩
    -- Take S = {u ∈ IntV | u < p u}! Then IntV = S ∪ S.image p, so 2 * S.card = IntV.card ≥ n - t = 2*(n - Δ + 1)!
    let S : Finset (Fin n) := IntV.filter fun u => u < p u
    have hInt_cov : IntV ⊆ S ∪ S.image p := by
      intro u hu
      obtain ⟨hpu_in, hpp, hadj⟩ := hp_inv u hu
      have hne : u ≠ p u := W.ne_of_adj hadj
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hu, hlt⟩)
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p u, Finset.mem_filter.mpr ⟨hpu_in, by rw [hpp]; exact hgt⟩, hpp⟩)
    have h2S : IntV.card ≤ 2 * S.card := by
      calc IntV.card ≤ (S ∪ S.image p).card := Finset.card_le_card hInt_cov
        _ ≤ S.card + (S.image p).card := Finset.card_union_le _ _
        _ ≤ S.card + S.card := Nat.add_le_add_left Finset.card_image_le S.card
        _ = 2 * S.card := by omega
    have hS_inj : Set.InjOn p (S : Set (Fin n)) := by
      intro x hx y hy hxy
      have hxI := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).1
      have hyI := (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).1
      have h1 := (hp_inv x hxI).2.1
      have h2 := (hp_inv y hyI).2.1
      rw [← h1, hxy, h2]
    have hS_prop : ∀ x ∈ S, p x ∉ S ∧ ¬ (D x (p x) ∧ D (p x) x) := by
      intro x hx
      obtain ⟨hxI, hxlt⟩ := Finset.mem_filter.mp hx
      obtain ⟨_, hpp, hadj⟩ := hp_inv x hxI
      refine ⟨?_, hadj.2⟩
      intro hpxS
      have hlt2 : p x < p (p x) := (Finset.mem_filter.mp hpxS).2
      rw [hpp] at hlt2
      exact lt_asymm hxlt hlt2
    have hcompl_gt := hno_match S p hS_inj hS_prop
    have hScard_sum := Finset.card_add_card_compl S
    rw [Fintype.card_fin] at hScard_sum
    omega
  -- Apply Mathlib's SimpleGraph.exists_isTutteViolator to Wstar!
  have hvEven : Even (Nat.card (Fin n ⊕ Fin t)) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, hnt_eq]
    exact ⟨Δ - 1, by omega⟩
  obtain ⟨Ustar, hviol⟩ := SimpleGraph.exists_isTutteViolator hno_pm hvEven
  -- Show ALL of Fin t lies inside Ustar!
  have hRight_in : ∀ j : Fin t, Sum.inr j ∈ Ustar := by
    intro j0; by_contra hj0
    -- Then ((⊤ : Wstar.Subgraph).deleteVerts Ustar).coe is CONNECTED (every vertex adj to inr j0)!
    set H := ((⊤ : Wstar.Subgraph).deleteVerts Ustar).coe
    have hv_def : ∀ a : Fin n ⊕ Fin t, a ∈ ((⊤ : Wstar.Subgraph).deleteVerts Ustar).verts ↔ a ∉ Ustar := by
      intro a; simp
    let z0 : ((⊤ : Wstar.Subgraph).deleteVerts Ustar).verts := ⟨Sum.inr j0, (hv_def _).mpr hj0⟩
    have hall_reach : ∀ x : ((⊤ : Wstar.Subgraph).deleteVerts Ustar).verts, H.Reachable z0 x := by
      intro x
      by_cases hxz : x = z0
      · rw [hxz]
      · apply SimpleGraph.Adj.reachable
        have hne : x.1 ≠ Sum.inr j0 := fun h => hxz (Subtype.ext h)
        change ((⊤ : Wstar.Subgraph).deleteVerts Ustar).Adj z0.1 x.1
        rw [SimpleGraph.Subgraph.deleteVerts_adj]
        refine ⟨trivial, (hv_def _).mp z0.2, trivial, (hv_def _).mp x.2, ?_⟩
        show Wstar.Adj (Sum.inr j0) x.1
        cases hx : x.1 with
        | inl _ => trivial
        | inr j => exact fun h => hne (by rw [hx, h])
    -- Therefore H has AT MOST 1 connected component!
    have hsubsing : Subsingleton H.ConnectedComponent := by
      constructor; intro c1 c2
      obtain ⟨x1, rfl⟩ := c1.exists_rep
      obtain ⟨x2, rfl⟩ := c2.exists_rep
      exact SimpleGraph.ConnectedComponent.eq.mpr ((hall_reach x1).symm.trans (hall_reach x2))
    have hodd_le1 : H.oddComponents.ncard ≤ 1 := by
      calc H.oddComponents.ncard ≤ (Set.univ : Set H.ConnectedComponent).ncard :=
            Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
        _ = Nat.card H.ConnectedComponent := Set.ncard_univ _
        _ ≤ 1 := by rw [Nat.card_eq_fintype_card]; exact Fintype.card_le_one_iff_subsingleton.mpr hsubsing
    have hU0 : Ustar.ncard = 0 := by
      have : Ustar.ncard < H.oddComponents.ncard := hviol
      omega
    have hUempty : Ustar = ∅ := (Set.ncard_eq_zero (Set.toFinite _)).mp hU0
    -- Then Nat.card H.verts = Nat.card (Fin n ⊕ Fin t) is EVEN, so H.oddComponents.ncard is EVEN -> 0!
    have hH_even : Even (Nat.card ((⊤ : Wstar.Subgraph).deleteVerts Ustar).verts) := by
      have hveq : ((⊤ : Wstar.Subgraph).deleteVerts Ustar).verts = Set.univ := by
        ext a; simp [hUempty]
      rw [hveq, Nat.card_coe_set_eq, Set.ncard_univ]; exact hvEven
    have hodd_even : Even H.oddComponents.ncard :=
      Nat.not_odd_iff_even.mp fun ho =>
        (Nat.not_odd_iff_even.mpr hH_even) ((SimpleGraph.odd_ncard_oddComponents H).mp ho)
    rcases hodd_even with ⟨q, hq⟩
    have : Ustar.ncard < H.oddComponents.ncard := hviol
    omega
  -- Extract X : Finset (Fin n) = {u | inl u ∈ Ustar}!
  let X : Finset (Fin n) := Finset.univ.filter fun u => Sum.inl u ∈ Ustar
  have hUstar_card : Ustar.ncard = X.card + t := by
    have hUfin : Ustar.toFinset = X.image Sum.inl ∪ (Finset.univ : Finset (Fin t)).image Sum.inr := by
      ext a; simp only [X, Set.mem_toFinset, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and]
      cases a with
      | inl u =>
        constructor
        · intro h; exact Or.inl ⟨u, h, rfl⟩
        · rintro (⟨v, hv, h⟩ | ⟨j, h⟩)
          · exact Sum.inl.inj h ▸ hv
          · exact absurd h (by simp)
      | inr j =>
        exact ⟨fun _ => Or.inr ⟨j, rfl⟩, fun _ => hRight_in j⟩
    have hdisj : Disjoint (X.image Sum.inl) ((Finset.univ : Finset (Fin t)).image Sum.inr) := by
      rw [Finset.disjoint_left]; intro a h1 h2
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨j, _, h⟩ := Finset.mem_image.mp h2
      exact absurd h (by simp)
    rw [Set.ncard_eq_toFinset_card', hUfin, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ Sum.inl_injective,
      Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ, Fintype.card_fin]
  -- Identify H = ((⊤ : Wstar.Subgraph).deleteVerts Ustar).coe with W' = W.induce (Xᶜ : Set (Fin n))!
  set H := ((⊤ : Wstar.Subgraph).deleteVerts Ustar).coe
  let W' : SimpleGraph {u : Fin n // u ∉ X} := {
    Adj := fun u v => W.Adj u.1 v.1
    symm := ⟨fun _ _ h => h.symm⟩
    loopless := ⟨fun u h => W.loopless.irrefl u.1 h⟩
  }
  have hmem_H : ∀ a : Fin n ⊕ Fin t, a ∈ ((⊤ : Wstar.Subgraph).deleteVerts Ustar).verts ↔
      ∃ u : Fin n, a = Sum.inl u ∧ u ∉ X := by
    intro a; simp only [SimpleGraph.Subgraph.deleteVerts_verts, SimpleGraph.Subgraph.verts_top,
      Set.mem_sdiff, Set.mem_univ, true_and, X, Finset.mem_filter, Finset.mem_univ, true_and]
    cases a with
    | inl u => exact ⟨fun h => ⟨u, rfl, h⟩, fun ⟨v, h, hv⟩ => Sum.inl.inj h ▸ hv⟩
    | inr j => exact ⟨fun h => absurd (hRight_in j) h, fun ⟨_, h, _⟩ => absurd h (by simp)⟩
  let iso : W' ≃g H := {
    toFun := fun u => ⟨Sum.inl u.1, (hmem_H _).mpr ⟨u.1, rfl, u.2⟩⟩
    invFun := fun a =>
      ⟨Classical.choose ((hmem_H a.1).mp a.2), (Classical.choose_spec ((hmem_H a.1).mp a.2)).2⟩
    left_inv := fun u => by
      apply Subtype.ext
      have hspec := (Classical.choose_spec ((hmem_H (Sum.inl u.1)).mp ((hmem_H _).mpr ⟨u.1, rfl, u.2⟩))).1
      exact (Sum.inl.inj hspec).symm
    right_inv := fun a => by
      apply Subtype.ext
      exact ((Classical.choose_spec ((hmem_H a.1).mp a.2)).1).symm
    map_rel_iff' := by
      intro u v
      change ((⊤ : Wstar.Subgraph).deleteVerts Ustar).Adj (Sum.inl u.1) (Sum.inl v.1) ↔ W.Adj u.1 v.1
      rw [SimpleGraph.Subgraph.deleteVerts_adj]
      have hu : Sum.inl u.1 ∉ Ustar := fun h => u.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      have hv : Sum.inl v.1 ∉ Ustar := fun h => v.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      simp [Wstar, hu, hv]
  }
  -- Transport oddComponents.ncard across iso : W' ≃g H!
  have hodd_iso : W'.oddComponents.ncard = H.oddComponents.ncard := by
    let eCC : W'.ConnectedComponent ≃ H.ConnectedComponent := {
      toFun := fun c => c.map iso.toHom
      invFun := fun c => c.map iso.symm.toHom
      left_inv := fun c => by
        obtain ⟨u, rfl⟩ := c.exists_rep
        show W'.connectedComponentMk (iso.symm (iso u)) = W'.connectedComponentMk u
        rw [iso.symm_apply_apply]
      right_inv := fun c => by
        obtain ⟨a, rfl⟩ := c.exists_rep
        show H.connectedComponentMk (iso (iso.symm a)) = H.connectedComponentMk a
        rw [iso.apply_symm_apply]
    }
    have hsupp_card : ∀ c : W'.ConnectedComponent, (eCC c).supp.ncard = c.supp.ncard := by
      intro c
      have himg : (eCC c).supp = iso '' c.supp := by
        ext a; simp only [SimpleGraph.ConnectedComponent.mem_supp_iff, Set.mem_image]
        obtain ⟨u, rfl⟩ := c.exists_rep
        constructor
        · intro h
          refine ⟨iso.symm a, ?_, iso.apply_symm_apply a⟩
          have h1 : H.connectedComponentMk a = H.connectedComponentMk (iso u) := h
          have h2 : H.Reachable a (iso u) := SimpleGraph.ConnectedComponent.exact h1
          have h3 : W'.Reachable (iso.symm a) (iso.symm (iso u)) := h2.map iso.symm.toHom
          rw [iso.symm_apply_apply] at h3
          exact SimpleGraph.ConnectedComponent.eq.mpr h3
        · rintro ⟨w, hw, rfl⟩
          have h1 : W'.Reachable w u := SimpleGraph.ConnectedComponent.exact hw
          exact SimpleGraph.ConnectedComponent.eq.mpr (h1.map iso.toHom)
      rw [himg, Set.ncard_image_of_injective _ iso.injective]
    have hbij : Set.BijOn eCC W'.oddComponents H.oddComponents := by
      refine ⟨fun c hc => ?_, eCC.injective.injOn, fun c' hc' => ?_⟩
      · show Odd (eCC c).supp.ncard; rw [hsupp_card]; exact hc
      · refine ⟨eCC.symm c', ?_, eCC.apply_symm_apply c'⟩
        show Odd (eCC.symm c').supp.ncard
        rw [← hsupp_card, eCC.apply_symm_apply]; exact hc'
    exact hbij.ncard_eq
  -- Now work purely with W' on {u : Fin n // u ∉ X}!
  let oddC : Finset W'.ConnectedComponent := W'.oddComponents.toFinset
  let r := oddC.card
  let k := n - Δ
  have hk_bounds : 2 ≤ k ∧ k ≤ Δ - 2 := by omega
  have hr_gt : X.card + t < r := by
    have h1 : X.card + t < W'.oddComponents.ncard := by rw [← hUstar_card, hodd_iso]; exact hviol
    rwa [Set.ncard_eq_toFinset_card'] at h1
  -- Parity: r ≡ n - X.card ≡ X.card + 2*Δ - n (mod 2), so r ≥ X.card + Δ - k!
  have hpar_r : Odd r ↔ Odd (n - X.card) := by
    have h1 := SimpleGraph.odd_ncard_oddComponents W'
    rw [Set.ncard_eq_toFinset_card', Nat.card_eq_fintype_card, Fintype.card_subtype_compl,
      Fintype.card_fin, Fintype.card_coe] at h1
    exact h1
  have hr_ge : X.card + Δ - k ≤ r := by
    have ht_def : t = 2 * Δ - n - 2 := rfl
    have hk_def : k = n - Δ := rfl
    have hdiff_even : ¬ (r = X.card + t + 1) := by
      intro heq
      have hXle : X.card ≤ n := by have := Finset.card_le_univ X; rwa [Fintype.card_fin] at this
      have ho1 : Odd r ↔ Odd (X.card + t + 1) := by rw [heq]
      rw [hpar_r] at ho1
      rcases Nat.even_or_odd (n - X.card) with ⟨a, ha⟩ | ⟨a, ha⟩
      · have : Odd (X.card + t + 1) := ⟨Δ - 1 - a, by omega⟩
        have hbad := ho1.mpr this
        rcases hbad with ⟨b, hb⟩; omega
      · have : Even (X.card + t + 1) := ⟨Δ - 1 - a, by omega⟩
        have hbad := ho1.mp ⟨a, ha⟩
        rcases hbad with ⟨b, hb⟩; rcases this with ⟨c, hc⟩; omega
    omega
  -- Support finset of each connected component of W', projected to Fin n!
  let suppF (C : W'.ConnectedComponent) : Finset (Fin n) :=
    C.supp.toFinset.image Subtype.val
  have hsupp_card_eq : ∀ C : W'.ConnectedComponent, (suppF C).card = C.supp.ncard := by
    intro C
    rw [Finset.card_image_of_injective _ Subtype.val_injective, ← Set.ncard_eq_toFinset_card']
  have hsupp_sub_compl : ∀ C : W'.ConnectedComponent, suppF C ⊆ Xᶜ := by
    intro C u hu
    obtain ⟨⟨v, hv⟩, _, rfl⟩ := Finset.mem_image.mp hu
    exact Finset.mem_compl.mpr hv
  have hsupp_disj : ∀ C1 C2 : W'.ConnectedComponent, C1 ≠ C2 → Disjoint (suppF C1) (suppF C2) := by
    intro C1 C2 hne
    rw [Finset.disjoint_left]; intro u h1 h2
    obtain ⟨⟨v1, hv1⟩, hm1, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨⟨v2, hv2⟩, hm2, heq⟩ := Finset.mem_image.mp h2
    have hv_eq : (⟨v1, hv1⟩ : {u : Fin n // u ∉ X}) = ⟨v2, hv2⟩ := Subtype.ext heq.symm
    rw [Set.mem_toFinset, SimpleGraph.ConnectedComponent.mem_supp_iff] at hm1 hm2
    rw [← hv_eq] at hm2
    exact hne (hm1.symm.trans hm2)
  have hsupp_no_edge : ∀ C1 C2 : W'.ConnectedComponent, C1 ≠ C2 →
      ∀ u ∈ suppF C1, ∀ v ∈ suppF C2, ¬ W.Adj u v := by
    intro C1 C2 hne u hu v hv huv
    obtain ⟨⟨u', hu'⟩, hm1, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨⟨v', hv'⟩, hm2, rfl⟩ := Finset.mem_image.mp hv
    rw [Set.mem_toFinset, SimpleGraph.ConnectedComponent.mem_supp_iff] at hm1 hm2
    have hreach : W'.Reachable ⟨u', hu'⟩ ⟨v', hv'⟩ := SimpleGraph.Adj.reachable huv
    exact hne (hm1.symm.trans ((SimpleGraph.ConnectedComponent.eq.mpr hreach).trans hm2))
  -- Total vertices in odd components + even components = n - X.card!
  let oddVerts : Finset (Fin n) := oddC.biUnion suppF
  have hoddVerts_card : oddVerts.card = ∑ C ∈ oddC, (suppF C).card :=
    Finset.card_biUnion (fun C1 _ C2 _ h => hsupp_disj C1 C2 h)
  have hoddVerts_sub : oddVerts ⊆ Xᶜ := by
    intro u hu; obtain ⟨C, _, hC⟩ := Finset.mem_biUnion.mp hu; exact hsupp_sub_compl C hC
  let M0 : ℕ := (Xᶜ \ oddVerts).card
  have hM0_eq : X.card + (∑ C ∈ oddC, (suppF C).card) + M0 = n := by
    have h1 := Finset.card_sdiff_of_subset hoddVerts_sub
    have h2 := Finset.card_add_card_compl X
    rw [Fintype.card_fin] at h2
    have hle := Finset.card_le_card hoddVerts_sub
    omega
  -- Every odd component C ∈ oddC has Odd (suppF C).card and ≥ 1!
  have hodd_odd : ∀ C ∈ oddC, Odd (suppF C).card := by
    intro C hC; rw [hsupp_card_eq]
    have hC' : C ∈ W'.oddComponents := Set.mem_toFinset.mp hC
    exact hC'
  have hodd_pos : ∀ C ∈ oddC, 1 ≤ (suppF C).card := by
    intro C hC; rcases hodd_odd C hC with ⟨a, ha⟩; omega
  -- Key master inequality (⋆): 2 * X.card + ∑_{C ∈ oddC} (|C| - 1) + M0 ≤ 2 * k!
  have hstar : 2 * X.card + (∑ C ∈ oddC, ((suppF C).card - 1)) + M0 ≤ 2 * k := by
    have hsum_sub : (∑ C ∈ oddC, ((suppF C).card - 1)) + r = ∑ C ∈ oddC, (suppF C).card := by
      have h1 : ∀ C ∈ oddC, ((suppF C).card - 1) + 1 = (suppF C).card := fun C hC => by
        have := hodd_pos C hC; omega
      calc (∑ C ∈ oddC, ((suppF C).card - 1)) + r
          = (∑ C ∈ oddC, ((suppF C).card - 1)) + ∑ _C ∈ oddC, 1 := by simp [r]
        _ = ∑ C ∈ oddC, (((suppF C).card - 1) + 1) := (Finset.sum_add_distrib).symm
        _ = ∑ C ∈ oddC, (suppF C).card := Finset.sum_congr rfl h1
    omega
  -- Also M0 is EVEN!
  have hM0_even : Even M0 := by
    have hpar_sum : Odd (∑ C ∈ oddC, (suppF C).card) ↔ Odd r := by
      have hdiff_even : Even (∑ C ∈ oddC, ((suppF C).card - 1)) := by
        have hev : ∀ C ∈ oddC, Even ((suppF C).card - 1) := fun C hC => by
          rcases hodd_odd C hC with ⟨a, ha⟩; exact ⟨a, by omega⟩
        exact Finset.even_sum (s := oddC) (f := fun C => (suppF C).card - 1) hev
      have hsum_sub : (∑ C ∈ oddC, ((suppF C).card - 1)) + r = ∑ C ∈ oddC, (suppF C).card := by
        have h1 : ∀ C ∈ oddC, ((suppF C).card - 1) + 1 = (suppF C).card := fun C hC => by
          have := hodd_pos C hC; omega
        calc (∑ C ∈ oddC, ((suppF C).card - 1)) + r
            = (∑ C ∈ oddC, ((suppF C).card - 1)) + ∑ _C ∈ oddC, 1 := by simp [r]
          _ = ∑ C ∈ oddC, (((suppF C).card - 1) + 1) := (Finset.sum_add_distrib).symm
          _ = ∑ C ∈ oddC, (suppF C).card := Finset.sum_congr rfl h1
      rcases hdiff_even with ⟨d, hd⟩
      constructor <;> rintro ⟨a, ha⟩
      · exact ⟨a - d, by omega⟩
      · exact ⟨a + d, by omega⟩
    have hsame : Odd (∑ C ∈ oddC, (suppF C).card) ↔ Odd (n - X.card) := hpar_sum.trans hpar_r
    rcases Nat.even_or_odd (n - X.card) with ⟨a, ha⟩ | ⟨a, ha⟩
    · have h2 : Even (∑ C ∈ oddC, (suppF C).card) := Nat.not_odd_iff_even.mp fun ho => by
        rcases hsame.mp ho with ⟨b, hb⟩; omega
      rcases h2 with ⟨b, hb⟩
      exact ⟨a - b, by omega⟩
    · rcases hsame.mpr ⟨a, ha⟩ with ⟨b, hb⟩
      exact ⟨a - b, by omega⟩
  -- Helper: pick one vertex from each singleton odd component (all mutually non-adjacent!)
  -- Case 1: Some odd component C0 ∈ oddC has (suppF C0).card = 1!
  by_cases hhas1 : ∃ C0 ∈ oddC, (suppF C0).card = 1
  · obtain ⟨C0, hC0, hC0_1⟩ := hhas1
    obtain ⟨v0, hv0_eq⟩ := Finset.card_eq_one.mp hC0_1
    have hv0_mem : v0 ∈ suppF C0 := by rw [hv0_eq]; simp
    -- All W-neighbors of v0 lie in X (since C0 = {v0} is a component of W - X)!
    have hv0_N_sub : W.neighborFinset v0 ⊆ X := by
      intro w hw
      by_contra hwX
      have hv0_notX : v0 ∉ X := Finset.mem_compl.mp (hsupp_sub_compl C0 hv0_mem)
      have hv0w : W.Adj v0 w := (SimpleGraph.mem_neighborFinset W v0 w).mp hw
      have hreach : W'.Reachable ⟨v0, hv0_notX⟩ ⟨w, hwX⟩ :=
        SimpleGraph.Adj.reachable (G := W') hv0w
      have hv0_cc : W'.connectedComponentMk ⟨v0, hv0_notX⟩ = C0 := by
        obtain ⟨⟨v', hv'⟩, hm, heq⟩ := Finset.mem_image.mp hv0_mem
        have : (⟨v', hv'⟩ : {u : Fin n // u ∉ X}) = ⟨v0, hv0_notX⟩ := Subtype.ext heq
        rw [← this]; exact (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mp (Set.mem_toFinset.mp hm)
      have hw_in_C0 : w ∈ suppF C0 := Finset.mem_image.mpr ⟨⟨w, hwX⟩,
        Set.mem_toFinset.mpr ((SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr
          ((SimpleGraph.ConnectedComponent.eq.mpr hreach.symm).trans hv0_cc)), rfl⟩
      rw [hv0_eq, Finset.mem_singleton] at hw_in_C0
      rw [hw_in_C0] at hv0w
      exact W.loopless.irrefl v0 hv0w
    have hX_ge : k - 1 ≤ X.card := by
      have h1 := hW_deg_lb v0
      have h2 := Finset.card_le_card hv0_N_sub
      rw [W.card_neighborFinset_eq_degree] at h2
      omega
    -- From hstar: (∑ C ∈ oddC, (|C| - 1)) + M0 ≤ 2!
    have hsum_le2 : (∑ C ∈ oddC, ((suppF C).card - 1)) + M0 ≤ 2 := by omega
    -- Subcase 1a: Every C ∈ oddC has (suppF C).card = 1!
    by_cases hall1 : ∀ C ∈ oddC, (suppF C).card = 1
    · have hodd_ind : ∀ x ∈ oddVerts, ∀ y ∈ oddVerts, ¬ W.Adj x y := by
        intro x hx y hy hxy
        obtain ⟨C1, hC1, hx1⟩ := Finset.mem_biUnion.mp hx
        obtain ⟨C2, hC2, hy2⟩ := Finset.mem_biUnion.mp hy
        by_cases h12 : C1 = C2
        · subst h12
          obtain ⟨z, hz⟩ := Finset.card_eq_one.mp (hall1 C1 hC1)
          rw [hz, Finset.mem_singleton] at hx1 hy2
          rw [hx1, hy2] at hxy; exact W.loopless.irrefl z hxy
        · exact hsupp_no_edge C1 C2 h12 x hx1 y hy2 hxy
      have hodd_card_eq_r : oddVerts.card = r := by
        rw [hoddVerts_card]; calc (∑ C ∈ oddC, (suppF C).card) = ∑ _C ∈ oddC, 1 := Finset.sum_congr rfl hall1
          _ = r := by simp [r]
      by_cases hM0_0 : M0 = 0
      · -- oddVerts has card = n - X.card ≥ n - k = Δ!
        have hX_le_k : X.card ≤ k := by omega
        have hcard_ge : Δ ≤ oddVerts.card := by
          have : ∑ C ∈ oddC, (suppF C).card = r := by rw [← hoddVerts_card, hodd_card_eq_r]
          omega
        have := hW_alpha oddVerts hodd_ind; omega
      · -- M0 ≥ 1 (so M0 = 2, X.card = k - 1, r = Δ - 1); pick y ∈ Xᶜ \ oddVerts!
        obtain ⟨y, hy⟩ := Finset.card_pos.mp (by omega : 0 < (Xᶜ \ oddVerts).card)
        obtain ⟨hyXc, hynot⟩ := Finset.mem_sdiff.mp hy
        have hy_notX : y ∉ X := Finset.mem_compl.mp hyXc
        -- y has NO W-edge to oddVerts (since y is in a different component of W - X from every C ∈ oddC)!
        have hy_no_edge : ∀ z ∈ oddVerts, ¬ W.Adj y z := by
          intro z hz hyz
          obtain ⟨C, hC, hzC⟩ := Finset.mem_biUnion.mp hz
          obtain ⟨⟨z', hz'⟩, hm, rfl⟩ := Finset.mem_image.mp hzC
          have hzcc : W'.connectedComponentMk ⟨z', hz'⟩ = C :=
            (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mp (Set.mem_toFinset.mp hm)
          have hycc : W'.connectedComponentMk ⟨y, hy_notX⟩ = C :=
            (SimpleGraph.ConnectedComponent.eq.mpr (SimpleGraph.Adj.reachable (G := W') hyz)).trans hzcc
          have hy_in_C : y ∈ suppF C := Finset.mem_image.mpr ⟨⟨y, hy_notX⟩,
            Set.mem_toFinset.mpr ((SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr hycc), rfl⟩
          exact hynot (Finset.mem_biUnion.mpr ⟨C, hC, hy_in_C⟩)
        have hins_ind : ∀ a ∈ insert y oddVerts, ∀ b ∈ insert y oddVerts, ¬ W.Adj a b := by
          intro a ha b hb hab
          simp only [Finset.mem_insert] at ha hb
          rcases ha with ha | ha <;> rcases hb with hb | hb
          · rw [ha, hb] at hab; exact W.loopless.irrefl y hab
          · rw [ha] at hab; exact hy_no_edge b hb hab
          · rw [hb] at hab; exact hy_no_edge a ha hab.symm
          · exact hodd_ind a ha b hb hab
        have hcard_ins : (insert y oddVerts).card = r + 1 := by
          rw [Finset.card_insert_of_notMem hynot, hodd_card_eq_r]
        have hsum_r : ∑ C ∈ oddC, (suppF C).card = r := by rw [← hoddVerts_card, hodd_card_eq_r]
        have := hW_alpha (insert y oddVerts) hins_ind
        rcases hM0_even with ⟨q, hq⟩
        omega
    · -- Subcase 1b: Some C1 ∈ oddC has (suppF C1).card ≥ 3!
      push Not at hall1
      obtain ⟨C1, hC1, hC1_ne1⟩ := hall1
      have hC1_ge3 : 3 ≤ (suppF C1).card := by rcases hodd_odd C1 hC1 with ⟨a, ha⟩; omega
      have hle_single : (suppF C1).card - 1 ≤ ∑ C ∈ oddC, ((suppF C).card - 1) :=
        Finset.single_le_sum (f := fun C => (suppF C).card - 1) (fun _ _ => Nat.zero_le _) hC1
      have hC1_3 : (suppF C1).card = 3 := by omega
      have hM0_0 : M0 = 0 := by omega
      have hX_eq : X.card = k - 1 := by omega
      -- Every C ∈ oddC.erase C1 has (suppF C).card = 1!
      have hrest_sum : ∑ C ∈ oddC.erase C1, ((suppF C).card - 1) = 0 := by
        have hsplit := Finset.add_sum_erase oddC (fun C => (suppF C).card - 1) hC1
        omega
      have hrest1 : ∀ C ∈ oddC.erase C1, (suppF C).card = 1 := by
        intro C hC
        have h0 : (suppF C).card - 1 = 0 := (Finset.sum_eq_zero_iff.mp hrest_sum) C hC
        have h1 := hodd_pos C (Finset.mem_of_mem_erase hC)
        omega
      -- Inside C1 (size 3), since W is triangle-free, there exist 2 distinct NON-ADJACENT vertices a, b!
      obtain ⟨u1, u2, u3, h12, h13, h23, hC1_eq⟩ := Finset.card_eq_three.mp hC1_3
      have hex_nonadj : ∃ a b : Fin n, a ∈ suppF C1 ∧ b ∈ suppF C1 ∧ a ≠ b ∧ ¬ W.Adj a b := by
        by_cases e12 : W.Adj u1 u2
        · by_cases e13 : W.Adj u1 u3
          · by_cases e23 : W.Adj u2 u3
            · exact absurd (isNClique3_triple e12 e23 e13) (hW_tf {u1, u2, u3})
            · exact ⟨u2, u3, by rw [hC1_eq]; simp, by rw [hC1_eq]; simp, h23, e23⟩
          · exact ⟨u1, u3, by rw [hC1_eq]; simp, by rw [hC1_eq]; simp, h13, e13⟩
        · exact ⟨u1, u2, by rw [hC1_eq]; simp, by rw [hC1_eq]; simp, h12, e12⟩
      obtain ⟨a, b, haC1, hbC1, hab_ne, hab_nadj⟩ := hex_nonadj
      let restV : Finset (Fin n) := (oddC.erase C1).biUnion suppF
      let I : Finset (Fin n) := insert a (insert b restV)
      have ha_not : a ∉ restV := by
        intro h; obtain ⟨C, hC, haC⟩ := Finset.mem_biUnion.mp h
        exact Finset.disjoint_left.mp (hsupp_disj C1 C (Finset.mem_erase.mp hC).1.symm) haC1 haC
      have hb_not : b ∉ restV := by
        intro h; obtain ⟨C, hC, hbC⟩ := Finset.mem_biUnion.mp h
        exact Finset.disjoint_left.mp (hsupp_disj C1 C (Finset.mem_erase.mp hC).1.symm) hbC1 hbC
      have hI_ind : ∀ x ∈ I, ∀ y ∈ I, ¬ W.Adj x y := by
        intro x hx y hy hxy
        simp only [I, Finset.mem_insert] at hx hy
        rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy
        · rw [hx, hy] at hxy; exact W.loopless.irrefl a hxy
        · rw [hx, hy] at hxy; exact hab_nadj hxy
        · rw [hx] at hxy; obtain ⟨C, hC, hyC⟩ := Finset.mem_biUnion.mp hy
          exact hsupp_no_edge C1 C (Finset.mem_erase.mp hC).1.symm a haC1 y hyC hxy
        · rw [hx, hy] at hxy; exact hab_nadj hxy.symm
        · rw [hx, hy] at hxy; exact W.loopless.irrefl b hxy
        · rw [hx] at hxy; obtain ⟨C, hC, hyC⟩ := Finset.mem_biUnion.mp hy
          exact hsupp_no_edge C1 C (Finset.mem_erase.mp hC).1.symm b hbC1 y hyC hxy
        · rw [hy] at hxy; obtain ⟨C, hC, hxC⟩ := Finset.mem_biUnion.mp hx
          exact hsupp_no_edge C C1 (Finset.mem_erase.mp hC).1 x hxC a haC1 hxy
        · rw [hy] at hxy; obtain ⟨C, hC, hxC⟩ := Finset.mem_biUnion.mp hx
          exact hsupp_no_edge C C1 (Finset.mem_erase.mp hC).1 x hxC b hbC1 hxy
        · obtain ⟨C, hC, hxC⟩ := Finset.mem_biUnion.mp hx
          obtain ⟨C', hC', hyC'⟩ := Finset.mem_biUnion.mp hy
          by_cases heq : C = C'
          · subst heq
            obtain ⟨z, hz⟩ := Finset.card_eq_one.mp (hrest1 C hC)
            rw [hz, Finset.mem_singleton] at hxC hyC'
            rw [hxC, hyC'] at hxy; exact W.loopless.irrefl z hxy
          · exact hsupp_no_edge C C' heq x hxC y hyC' hxy
      have hrestV_card : restV.card = r - 1 := by
        rw [Finset.card_biUnion (fun C _ C' _ h => hsupp_disj C C' h)]
        calc (∑ C ∈ oddC.erase C1, (suppF C).card) = ∑ _C ∈ oddC.erase C1, 1 := Finset.sum_congr rfl hrest1
          _ = (oddC.erase C1).card := by simp
          _ = r - 1 := Finset.card_erase_of_mem hC1
      have hI_card : I.card = r + 1 := by
        rw [Finset.card_insert_of_notMem (by simp [hab_ne, ha_not]),
          Finset.card_insert_of_notMem hb_not, hrestV_card]
        have : 1 ≤ r := Finset.card_pos.mpr ⟨C1, hC1⟩
        omega
      have hsum_all : (∑ C ∈ oddC, (suppF C).card) = r + 2 := by
        rw [← Finset.add_sum_erase oddC (fun C => (suppF C).card) hC1, hC1_3]
        have : (∑ C ∈ oddC.erase C1, (suppF C).card) = r - 1 := by
          rw [← Finset.card_biUnion (fun C _ C' _ h => hsupp_disj C C' h)]; exact hrestV_card
        have : 1 ≤ r := Finset.card_pos.mpr ⟨C1, hC1⟩
        omega
      have := hW_alpha I hI_ind
      omega
  · -- Case 2 & Case 3: NO odd component of size 1 (every C ∈ oddC has |C| ≥ 3)!
    push Not at hhas1
    have hall_ge3 : ∀ C ∈ oddC, 3 ≤ (suppF C).card := by
      intro C hC; rcases hodd_odd C hC with ⟨a, ha⟩
      have hne1 := hhas1 C hC; omega
    -- Notice r ≥ 2 ALWAYS (since k ≤ Δ - 2 => r ≥ X.card + Δ - k ≥ 2)!
    have hr_ge2 : 2 ≤ r := by omega
    have hoddC_ne : oddC.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨Cmin, hCmin, hCmin_le⟩ := Finset.exists_min_image oddC (fun C => (suppF C).card) hoddC_ne
    set c := (suppF Cmin).card
    have hc_ge3 : 3 ≤ c := hall_ge3 Cmin hCmin
    have hc_odd : Odd c := hodd_odd Cmin hCmin
    -- By Mantel on W[suppF Cmin], some v ∈ suppF Cmin has 2 * deg_{Cmin}(v) ≤ c - 1!
    let HC : SimpleGraph {u : Fin n // u ∈ suppF Cmin} := {
      Adj := fun u v => W.Adj u.1 v.1
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun u h => W.loopless.irrefl u.1 h⟩
    }
    have hHC_tf : HC.CliqueFree 3 := by
      intro t ht
      obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp ht.2
      exact hW_tf {x.1, y.1, z.1} (isNClique3_triple (ht.1 (by simp) (by simp) hxy)
        (ht.1 (by simp) (by simp) hyz) (ht.1 (by simp) (by simp) hxz))
    have hmantel := mantel_sum_deg HC hHC_tf
    rw [Fintype.card_coe] at hmantel
    have hHC_ne : (Finset.univ : Finset {u : Fin n // u ∈ suppF Cmin}).Nonempty := by
      obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < (suppF Cmin).card)
      exact ⟨⟨u, hu⟩, Finset.mem_univ _⟩
    obtain ⟨vmin, _, hvmin_le⟩ := Finset.exists_min_image Finset.univ (fun u => HC.degree u) hHC_ne
    have hsum_ge : c * HC.degree vmin ≤ ∑ u : {u : Fin n // u ∈ suppF Cmin}, HC.degree u := by
      calc c * HC.degree vmin = ∑ _u : {u : Fin n // u ∈ suppF Cmin}, HC.degree vmin := by
            simp [c]
        _ ≤ ∑ u : {u : Fin n // u ∈ suppF Cmin}, HC.degree u := Finset.sum_le_sum fun u _ => hvmin_le u (Finset.mem_univ u)
    have hdeg_le_half : 2 * HC.degree vmin ≤ c - 1 := by
      have h1 : 2 * (c * HC.degree vmin) ≤ c * c := by
        have := (Nat.mul_le_mul_left 2 hsum_ge).trans hmantel
        rwa [sq] at this
      have h2 : 2 * HC.degree vmin ≤ c := by nlinarith
      rcases hc_odd with ⟨a, ha⟩
      omega
    -- Every W-neighbor of vmin.1 lies in suppF Cmin ∪ X!
    have hvmin_sub : W.neighborFinset vmin.1 ⊆ (HC.neighborFinset vmin).image Subtype.val ∪ X := by
      intro w hw
      by_cases hwX : w ∈ X
      · exact Finset.mem_union_right _ hwX
      · apply Finset.mem_union_left
        have hvw : W.Adj vmin.1 w := (SimpleGraph.mem_neighborFinset _ _ _).mp hw
        have hv_notX : vmin.1 ∉ X := Finset.mem_compl.mp (hsupp_sub_compl Cmin vmin.2)
        have hv_cc : W'.connectedComponentMk ⟨vmin.1, hv_notX⟩ = Cmin := by
          obtain ⟨⟨u', hu'⟩, hm, heq⟩ := Finset.mem_image.mp vmin.2
          have : (⟨u', hu'⟩ : {u : Fin n // u ∉ X}) = ⟨vmin.1, hv_notX⟩ := Subtype.ext heq
          rw [← this]; exact (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mp (Set.mem_toFinset.mp hm)
        have hw_cc : W'.connectedComponentMk ⟨w, hwX⟩ = Cmin :=
          (SimpleGraph.ConnectedComponent.eq.mpr (SimpleGraph.Adj.reachable (G := W') hvw.symm)).trans hv_cc
        have hw_in : w ∈ suppF Cmin := Finset.mem_image.mpr ⟨⟨w, hwX⟩,
          Set.mem_toFinset.mpr ((SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr hw_cc), rfl⟩
        exact Finset.mem_image.mpr ⟨⟨w, hw_in⟩, (SimpleGraph.mem_neighborFinset _ _ _).mpr hvw, rfl⟩
    have hdeg_split : W.degree vmin.1 ≤ HC.degree vmin + X.card := by
      rw [← W.card_neighborFinset_eq_degree]
      calc (W.neighborFinset vmin.1).card
          ≤ ((HC.neighborFinset vmin).image Subtype.val ∪ X).card := Finset.card_le_card hvmin_sub
        _ ≤ ((HC.neighborFinset vmin).image Subtype.val).card + X.card := Finset.card_union_le _ _
        _ = HC.degree vmin + X.card := by rw [Finset.card_image_of_injective _ Subtype.val_injective, HC.card_neighborFinset_eq_degree]
    have h2X_lb : 2 * k - 2 ≤ 2 * X.card + (c - 1) := by
      have := hW_deg_lb vmin.1
      have hk_def : k = n - Δ := rfl
      omega
    -- Meanwhile from hstar: 2 * X.card + r * (c - 1) ≤ 2 * k!
    have hsum_rc : r * (c - 1) ≤ ∑ C ∈ oddC, ((suppF C).card - 1) := by
      calc r * (c - 1) = ∑ _C ∈ oddC, (c - 1) := by simp [r]
        _ ≤ ∑ C ∈ oddC, ((suppF C).card - 1) := Finset.sum_le_sum fun C hC => by
            have := hCmin_le C hC; omega
    have hprod_le2 : (r - 1) * (c - 1) ≤ 2 := by
      have h1 : 2 * X.card + r * (c - 1) ≤ 2 * k := by omega
      have hmul_sub : ∀ p q : ℕ, 1 ≤ p → (p - 1) * q + q = p * q := by
        intro p q hp; rcases p with _ | p'
        · omega
        · simp [Nat.add_mul]
      have h2 := hmul_sub r (c - 1) (by omega)
      omega
    -- Since r ≥ 2 and c ≥ 3, MUST have r = 2 and c = 3!
    have hrc_vals : r = 2 ∧ c = 3 := by
      have haux : ∀ a b : ℕ, 2 ≤ a → 3 ≤ b → (a - 1) * (b - 1) ≤ 2 → a = 2 ∧ b = 3 := by
        intro a b ha hb hprod
        have h1 : (a - 1) * 2 ≤ (a - 1) * (b - 1) := Nat.mul_le_mul_left _ (by omega)
        have h2 : 1 * (b - 1) ≤ (a - 1) * (b - 1) := Nat.mul_le_mul_right _ (by omega)
        omega
      exact haux r c hr_ge2 hc_ge3 hprod_le2
    have hfinal : ∀ Δ_ k_ x_ r_ c_ : ℕ, 9 ≤ Δ_ → r_ = 2 → c_ = 3 →
        2 * k_ - 2 ≤ 2 * x_ + (c_ - 1) → x_ + Δ_ - k_ ≤ r_ → False := by
      intro Δ_ k_ x_ r_ c_ h1 h2 h3 h4 h5; omega
    exact hfinal Δ k X.card r c hΔ9 hrc_vals.1 hrc_vals.2 h2X_lb hr_ge

end OMA.P_DirBK_H2

theorem OMA.solution : OMA.R_arxiv_2507_10266_R2_H1_R1.H2 :=
  OMA.P_DirBK_H2.main_proof

