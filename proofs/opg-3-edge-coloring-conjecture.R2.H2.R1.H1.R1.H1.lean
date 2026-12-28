import OMAReductions.R_opg_3_edge_coloring_conjecture_R2_H2_R1_H1_R1

-- Credit: @ordinarybob

/-!
# Proof of `opg-3-edge-coloring-conjecture.R2.H2.R1.H1.R1.H1`

The hypotheses of `H1` are vacuously contradictory for `4 ≤ |V| ≤ 10`:
a proper 3-edge-coloring `c` of a loopless cubic graph yields three fixed-point-free
involutions `σ 0, σ 1, σ 2 : V → V`. The non-reachability hypothesis excludes parallel
edges, so `σ 0 v, σ 1 v, σ 2 v` are pairwise distinct and `σ 0 v` lies outside the
`{1, 2}`-component `C(v)` of `v`. Every `{1, 2}`-component has even cardinality at least `4`
(since `τ = σ 2 ∘ σ 1` is fixed-point-free and `σ 1` swaps disjoint half-orbits).
Since `|V| ≤ 10`, there are exactly two `{1, 2}`-components `C₁, C₂`, and `σ 0` induces
a bijection between them, forcing `|C₁| = |C₂| = 4` and `|V| = 8`. Any matching between
two 4-cycles contains a pair of adjacent vertices on `C₁` matched to adjacent vertices on `C₂`,
yielding an explicit 8-vertex Hamiltonian cycle and contradicting `¬ G.IsHamiltonian`.
-/

namespace OPG3EdgeColoringH1

open Finset SimpleGraph OMA.S_opg_3_edge_coloring_conjecture
open scoped Classical

section Helpers

variable {V E : Type} [DecidableEq V] [Fintype E]

private def Hgraph (src tgt : E → V) (c : E → Fin 3) (k : Fin 3) : SimpleGraph V :=
  SimpleGraph.fromRel fun u₁ u₂ => ∃ d, c d ≠ k ∧ src d = u₁ ∧ tgt d = u₂

private def inc (src tgt : E → V) (v : V) : Finset E :=
  Finset.univ.filter fun e => src e = v ∨ tgt e = v

private lemma inc_card (src tgt : E → V) (hloop : ∀ e : E, src e ≠ tgt e)
    (hdeg : ∀ v : V, (Finset.univ.filter fun e => src e = v).card +
      (Finset.univ.filter fun e => tgt e = v).card = 3) (v : V) :
    (inc src tgt v).card = 3 := by
  have hunion : inc src tgt v =
      (Finset.univ.filter fun e => src e = v) ∪ (Finset.univ.filter fun e => tgt e = v) := by
    ext e
    simp only [inc, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
  have hdisj : Disjoint (Finset.univ.filter fun e => src e = v)
      (Finset.univ.filter fun e => tgt e = v) := by
    rw [Finset.disjoint_left]
    intro e hs ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ht
    exact hloop e (hs.trans ht.symm)
  rw [hunion, Finset.card_union_of_disjoint hdisj, hdeg v]

private lemma exists_unique_color_edge (src tgt : E → V)
    (hloop : ∀ e : E, src e ≠ tgt e)
    (hdeg : ∀ v : V, (Finset.univ.filter fun e => src e = v).card +
      (Finset.univ.filter fun e => tgt e = v).card = 3)
    (c : E → Fin 3)
    (hc : ∀ d₁ d₂ : E, d₁ ≠ d₂ →
      (src d₁ = src d₂ ∨ src d₁ = tgt d₂ ∨ tgt d₁ = src d₂ ∨ tgt d₁ = tgt d₂) → c d₁ ≠ c d₂)
    (v : V) (k : Fin 3) :
    ∃! e : E, (src e = v ∨ tgt e = v) ∧ c e = k := by
  have hinj : Set.InjOn c (inc src tgt v : Set E) := by
    intro d₁ h₁ d₂ h₂ hceq
    by_contra hne
    simp only [Finset.mem_coe, inc, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
    have hshare : src d₁ = src d₂ ∨ src d₁ = tgt d₂ ∨ tgt d₁ = src d₂ ∨ tgt d₁ = tgt d₂ := by
      rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
      · exact Or.inl (h₁.trans h₂.symm)
      · exact Or.inr (Or.inl (h₁.trans h₂.symm))
      · exact Or.inr (Or.inr (Or.inl (h₁.trans h₂.symm)))
      · exact Or.inr (Or.inr (Or.inr (h₁.trans h₂.symm)))
    exact hc d₁ d₂ hne hshare hceq
  have himg_card : ((inc src tgt v).image c).card = 3 := by
    rw [Finset.card_image_of_injOn hinj, inc_card src tgt hloop hdeg v]
  have himg_eq : (inc src tgt v).image c = Finset.univ :=
    Finset.eq_univ_of_card _ (by simpa using himg_card)
  have hk : k ∈ (inc src tgt v).image c := by
    rw [himg_eq]
    exact Finset.mem_univ k
  obtain ⟨e, he, hce⟩ := Finset.mem_image.mp hk
  refine ⟨e, ⟨(Finset.mem_filter.mp he).2, hce⟩, ?_⟩
  intro e' ⟨he', hce'⟩
  exact hinj (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ e', he'⟩))
    (Finset.mem_coe.mpr he) (hce'.trans hce.symm)

private lemma exists_involutions (src tgt : E → V)
    (hloop : ∀ e : E, src e ≠ tgt e)
    (hdeg : ∀ v : V, (Finset.univ.filter fun e => src e = v).card +
      (Finset.univ.filter fun e => tgt e = v).card = 3)
    (c : E → Fin 3)
    (hc : ∀ d₁ d₂ : E, d₁ ≠ d₂ →
      (src d₁ = src d₂ ∨ src d₁ = tgt d₂ ∨ tgt d₁ = src d₂ ∨ tgt d₁ = tgt d₂) → c d₁ ≠ c d₂)
    (hno_reach : ∀ e : E, ¬ (Hgraph src tgt c (c e)).Reachable (src e) (tgt e)) :
    ∃ σ : Fin 3 → V → V,
      (∀ k v, σ k v ≠ v) ∧
      (∀ k v, σ k (σ k v) = v) ∧
      (∀ k v, (underlying src tgt).Adj v (σ k v)) ∧
      (∀ v, ¬ (Hgraph src tgt c 0).Reachable v (σ 0 v)) ∧
      (∀ v, σ 1 v ≠ σ 2 v) ∧
      (∀ u w, (Hgraph src tgt c 0).Adj u w ↔ w = σ 1 u ∨ w = σ 2 u) := by
  let edgeAt (v : V) (k : Fin 3) : E :=
    Classical.choose (exists_unique_color_edge src tgt hloop hdeg c hc v k)
  have hedgeAt_spec (v : V) (k : Fin 3) :
      ((src (edgeAt v k) = v ∨ tgt (edgeAt v k) = v) ∧ c (edgeAt v k) = k) ∧
      ∀ e' : E, ((src e' = v ∨ tgt e' = v) ∧ c e' = k) → e' = edgeAt v k :=
    Classical.choose_spec (exists_unique_color_edge src tgt hloop hdeg c hc v k)
  let σ (k : Fin 3) (v : V) : V :=
    if src (edgeAt v k) = v then tgt (edgeAt v k) else src (edgeAt v k)
  have hσ_ends (k : Fin 3) (v : V) :
      (src (edgeAt v k) = v ∧ tgt (edgeAt v k) = σ k v) ∨
      (src (edgeAt v k) = σ k v ∧ tgt (edgeAt v k) = v) := by
    have hinc := (hedgeAt_spec v k).1.1
    by_cases hs : src (edgeAt v k) = v
    · left
      exact ⟨hs, by simp [σ, hs]⟩
    · right
      have ht : tgt (edgeAt v k) = v := hinc.resolve_left hs
      exact ⟨by simp [σ, hs], ht⟩
  have hσ_ne (k : Fin 3) (v : V) : σ k v ≠ v := by
    rcases hσ_ends k v with ⟨hs, ht⟩ | ⟨hs, ht⟩
    · intro h; exact hloop (edgeAt v k) (hs.trans (h.symm.trans ht.symm))
    · intro h; exact hloop (edgeAt v k) (hs.trans (h.trans ht.symm))
  have hedgeAt_symm (k : Fin 3) (v : V) : edgeAt (σ k v) k = edgeAt v k := by
    symm
    apply (hedgeAt_spec (σ k v) k).2
    refine ⟨?_, (hedgeAt_spec v k).1.2⟩
    rcases hσ_ends k v with ⟨_, ht⟩ | ⟨hs, _⟩
    · exact Or.inr ht
    · exact Or.inl hs
  have hσ_inv (k : Fin 3) (v : V) : σ k (σ k v) = v := by
    rcases hσ_ends k v with ⟨hs, ht⟩ | ⟨hs, ht⟩
    · have hne : src (edgeAt (σ k v) k) ≠ σ k v := by
        rw [hedgeAt_symm, hs]
        exact (hσ_ne k v).symm
      dsimp only [σ]
      rw [if_neg hne, hedgeAt_symm, hs]
    · have heq : src (edgeAt (σ k v) k) = σ k v := by
        rw [hedgeAt_symm, hs]
      dsimp only [σ]
      rw [if_pos heq, hedgeAt_symm, ht]
  have hσ_adj_G (k : Fin 3) (v : V) : (underlying src tgt).Adj v (σ k v) := by
    rw [underlying, SimpleGraph.fromRel_adj]
    refine ⟨(hσ_ne k v).symm, ?_⟩
    rcases hσ_ends k v with ⟨hs, ht⟩ | ⟨hs, ht⟩
    · exact Or.inl ⟨edgeAt v k, hs, ht⟩
    · exact Or.inr ⟨edgeAt v k, hs, ht⟩
  have hσ_adj_H (k j : Fin 3) (hkj : k ≠ j) (v : V) :
      (Hgraph src tgt c j).Adj v (σ k v) := by
    rw [Hgraph, SimpleGraph.fromRel_adj]
    refine ⟨(hσ_ne k v).symm, ?_⟩
    rcases hσ_ends k v with ⟨hs, ht⟩ | ⟨hs, ht⟩
    · exact Or.inl ⟨edgeAt v k, (hedgeAt_spec v k).1.2.symm ▸ hkj, hs, ht⟩
    · exact Or.inr ⟨edgeAt v k, (hedgeAt_spec v k).1.2.symm ▸ hkj, hs, ht⟩
  have hσ_no_reach (k : Fin 3) (v : V) :
      ¬ (Hgraph src tgt c k).Reachable v (σ k v) := by
    intro hreach
    have hck : c (edgeAt v k) = k := (hedgeAt_spec v k).1.2
    have hbad := hno_reach (edgeAt v k)
    rw [hck] at hbad
    rcases hσ_ends k v with ⟨hs, ht⟩ | ⟨hs, ht⟩
    · exact hbad (hs.symm ▸ ht.symm ▸ hreach)
    · exact hbad (hs.symm ▸ ht.symm ▸ hreach.symm)
  have hσ12 (v : V) : σ 1 v ≠ σ 2 v := by
    intro heq
    have hadj : (Hgraph src tgt c 1).Adj v (σ 2 v) := hσ_adj_H 2 1 (by decide) v
    rw [← heq] at hadj
    exact hσ_no_reach 1 v hadj.reachable
  have hH0_adj_iff (u w : V) :
      (Hgraph src tgt c 0).Adj u w ↔ w = σ 1 u ∨ w = σ 2 u := by
    constructor
    · intro hadj
      rw [Hgraph, SimpleGraph.fromRel_adj] at hadj
      rcases hadj.2 with ⟨d, hcd, hs, ht⟩ | ⟨d, hcd, hs, ht⟩
      · have hcd12 : c d = 1 ∨ c d = 2 := by
          generalize hx : c d = x at hcd ⊢
          fin_cases x <;> simp_all
        rcases hcd12 with h1 | h2
        · left
          have heq : d = edgeAt u 1 := (hedgeAt_spec u 1).2 d ⟨Or.inl hs, h1⟩
          subst heq
          dsimp only [σ]; rw [if_pos hs, ht]
        · right
          have heq : d = edgeAt u 2 := (hedgeAt_spec u 2).2 d ⟨Or.inl hs, h2⟩
          subst heq
          dsimp only [σ]; rw [if_pos hs, ht]
      · have hcd12 : c d = 1 ∨ c d = 2 := by
          generalize hx : c d = x at hcd ⊢
          fin_cases x <;> simp_all
        rcases hcd12 with h1 | h2
        · left
          have heq : d = edgeAt u 1 := (hedgeAt_spec u 1).2 d ⟨Or.inr ht, h1⟩
          subst heq
          have hns : src (edgeAt u 1) ≠ u := fun h => hloop (edgeAt u 1) (h.trans ht.symm)
          dsimp only [σ]; rw [if_neg hns, hs]
        · right
          have heq : d = edgeAt u 2 := (hedgeAt_spec u 2).2 d ⟨Or.inr ht, h2⟩
          subst heq
          have hns : src (edgeAt u 2) ≠ u := fun h => hloop (edgeAt u 2) (h.trans ht.symm)
          dsimp only [σ]; rw [if_neg hns, hs]
    · rintro (rfl | rfl)
      · exact hσ_adj_H 1 0 (by decide) u
      · exact hσ_adj_H 2 0 (by decide) u
  exact ⟨σ, hσ_ne, hσ_inv, hσ_adj_G, hσ_no_reach 0, hσ12, hH0_adj_iff⟩

variable [Fintype V]

private lemma walk8_isHamiltonian {G : SimpleGraph V}
    (v0 v1 v2 v3 v4 v5 v6 v7 : V)
    (h01 : G.Adj v0 v1) (h12 : G.Adj v1 v2) (h23 : G.Adj v2 v3) (h34 : G.Adj v3 v4)
    (h45 : G.Adj v4 v5) (h56 : G.Adj v5 v6) (h67 : G.Adj v6 v7) (h70 : G.Adj v7 v0)
    (hnodup : ([v0, v1, v2, v3, v4, v5, v6, v7] : List V).Nodup)
    (hcover : ∀ u : V, u ∈ ([v0, v1, v2, v3, v4, v5, v6, v7] : List V)) :
    G.IsHamiltonian := by
  intro _
  let w : G.Walk v0 v0 :=
    Walk.cons h01 (Walk.cons h12 (Walk.cons h23 (Walk.cons h34
      (Walk.cons h45 (Walk.cons h56 (Walk.cons h67 (Walk.cons h70 Walk.nil)))))))
  refine ⟨v0, w, ?_⟩
  have hsup_tail : w.support.tail = [v1, v2, v3, v4, v5, v6, v7, v0] := rfl
  have hrot : ([v1, v2, v3, v4, v5, v6, v7, v0] : List V).Nodup := by
    have h1 : ([v0, v1, v2, v3, v4, v5, v6, v7] : List V).Nodup := hnodup
    rw [List.nodup_cons] at h1
    have h2 : ([v1, v2, v3, v4, v5, v6, v7] ++ [v0]).Nodup := by
      rw [List.nodup_append]
      refine ⟨h1.2, List.nodup_singleton v0, ?_⟩
      intro a ha b hb
      simp only [List.mem_singleton] at hb
      subst hb
      exact fun heq => h1.1 (heq ▸ ha)
    simpa using h2
  have hcyc : w.IsCycle := {
    edges_nodup := by
      have hedges : w.edges =
          [s(v0, v1), s(v1, v2), s(v2, v3), s(v3, v4),
           s(v4, v5), s(v5, v6), s(v6, v7), s(v7, v0)] := rfl
      rw [hedges]
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, and_true, Sym2.eq_iff] at hnodup ⊢
      tauto
    ne_nil := by simp [w]
    support_nodup := by
      rw [hsup_tail]
      exact hrot
  }
  refine ⟨hcyc, ?_⟩
  intro u
  have htail_sup : w.tail.support = [v1, v2, v3, v4, v5, v6, v7, v0] := rfl
  have hu : u ∈ ([v0, v1, v2, v3, v4, v5, v6, v7] : List V) := hcover u
  have hu' : u ∈ ([v1, v2, v3, v4, v5, v6, v7, v0] : List V) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu ⊢
    tauto
  rw [htail_sup]
  exact List.count_eq_one_of_mem hrot hu'

private noncomputable def comp0 (H0 : SimpleGraph V) (u : V) : Finset V :=
  Finset.univ.filter fun w => H0.Reachable u w

private lemma cover_of_perm8 {α : Type*} (a0 a1 a2 a3 b0 b1 b2 b3 x : α)
    (h : x = a0 ∨ x = a1 ∨ x = a2 ∨ x = a3 ∨ x = b0 ∨ x = b1 ∨ x = b2 ∨ x = b3) :
    (x ∈ [a0, a3, a2, a1, b1, b2, b3, b0]) ∧
    (x ∈ [a0, a3, a2, a1, b3, b2, b1, b0]) ∧
    (x ∈ [a0, a1, a2, a3, b1, b2, b3, b0]) ∧
    (x ∈ [a0, a1, a2, a3, b3, b2, b1, b0]) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by tauto, by tauto, by tauto, by tauto⟩

private lemma orbit_comp {H0 : SimpleGraph V} (σ : Fin 3 → V → V)
    (hσ_ne : ∀ k v, σ k v ≠ v)
    (hσ_inv : ∀ k v, σ k (σ k v) = v)
    (hσ12 : ∀ v, σ 1 v ≠ σ 2 v)
    (hH0_adj_iff : ∀ u w, H0.Adj u w ↔ w = σ 1 u ∨ w = σ 2 u) :
    ∃ τ : Equiv.Perm V,
      (∀ u, τ u = σ 2 (σ 1 u)) ∧
      (∀ u, τ u ≠ u) ∧
      (∀ k : ℕ, ∀ u, σ 1 u ≠ (τ ^ k) u) ∧
      ∀ u : V,
        ∃ d : ℕ, 2 ≤ d ∧ (comp0 H0 u).card = 2 * d ∧
          (∀ m : ℕ, (τ ^ m) u ∈ comp0 H0 u ∧ σ 1 ((τ ^ m) u) ∈ comp0 H0 u) ∧
          (τ ^ d) u = u ∧
          (∀ w ∈ comp0 H0 u, ∃ i < d, w = (τ ^ i) u ∨ w = σ 1 ((τ ^ i) u)) := by
  let e1 : Equiv.Perm V := Equiv.ofBijective (σ 1)
    ⟨fun a b h => by have := congrArg (σ 1) h; rwa [hσ_inv, hσ_inv] at this,
     fun b => ⟨σ 1 b, hσ_inv 1 b⟩⟩
  let e2 : Equiv.Perm V := Equiv.ofBijective (σ 2)
    ⟨fun a b h => by have := congrArg (σ 2) h; rwa [hσ_inv, hσ_inv] at this,
     fun b => ⟨σ 2 b, hσ_inv 2 b⟩⟩
  let τ : Equiv.Perm V := e2 * e1
  have hτ_apply (u : V) : τ u = σ 2 (σ 1 u) := rfl
  have hτ_inv_apply (u : V) : τ⁻¹ u = σ 1 (σ 2 u) := by
    apply τ.injective
    rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply,
      hτ_apply, hσ_inv 1, hσ_inv 2]
  have hτ_ne (u : V) : τ u ≠ u := by
    intro h
    have h2 : σ 1 u = σ 2 u := by
      have := congrArg (σ 2) h
      simpa [hτ_apply, hσ_inv] using this
    exact hσ12 u h2
  have hσ1_conj (k : ℕ) (u : V) : σ 1 ((τ ^ k) u) = (τ⁻¹ ^ k) (σ 1 u) := by
    have hstep (x : V) : σ 1 (τ x) = τ⁻¹ (σ 1 x) := by
      rw [hτ_apply, hτ_inv_apply]
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, hstep, ih, ← Equiv.Perm.mul_apply, ← pow_succ']
  have hpow_cancel (a b : ℕ) (u : V) : (τ⁻¹ ^ a) ((τ ^ (a + b)) u) = (τ ^ b) u := by
    rw [← Equiv.Perm.mul_apply, pow_add, ← mul_assoc, inv_pow, inv_mul_cancel, one_mul]
  have hσ1_ne_pow (k : ℕ) (u : V) : σ 1 u ≠ (τ ^ k) u := by
    intro h
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have hfix : σ 1 ((τ ^ m) u) = (τ ^ m) u := by
        rw [hσ1_conj, h, hpow_cancel]
      exact hσ_ne 1 ((τ ^ m) u) hfix
    · have h1 : σ 1 ((τ ^ m) u) = (τ ^ (m + 1)) u := by
        rw [hσ1_conj, h, show 2 * m + 1 = m + (m + 1) by omega, hpow_cancel]
      have hstep : σ 2 (σ 1 ((τ ^ m) u)) = (τ ^ (m + 1)) u := by
        rw [← hτ_apply, ← Equiv.Perm.mul_apply, ← pow_succ']
      rw [h1] at hstep
      exact hσ_ne 2 ((τ ^ (m + 1)) u) hstep
  refine ⟨τ, hτ_apply, hτ_ne, hσ1_ne_pow, ?_⟩
  intro u
  have hpow_exists : ∃ k : ℕ, 0 < k ∧ (τ ^ k) u = u :=
    ⟨orderOf τ, orderOf_pos τ, by rw [pow_orderOf_eq_one, Equiv.Perm.one_apply]⟩
  let d := Nat.find hpow_exists
  have hd_pos : 0 < d := (Nat.find_spec hpow_exists).1
  have hd_eq : (τ ^ d) u = u := (Nat.find_spec hpow_exists).2
  have hd_min : ∀ k, 0 < k → k < d → (τ ^ k) u ≠ u := fun k hk hlt heq =>
    Nat.find_min hpow_exists hlt ⟨hk, heq⟩
  have hd_ge2 : 2 ≤ d := by
    by_contra hlt
    have hd1 : d = 1 := by omega
    rw [hd1, pow_one] at hd_eq
    exact hτ_ne u hd_eq
  have hdist : ∀ i j : ℕ, i < d → j < d → (τ ^ i) u = (τ ^ j) u → i = j := by
    intro i j hi hj heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hij | hji
    · have h0 : (τ ^ (j - i)) u = u := by
        have h1 : (τ ^ i) ((τ ^ (j - i)) u) = (τ ^ i) u := by
          rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hij.le, heq]
        exact (τ ^ i).injective h1
      exact hd_min (j - i) (by omega) (by omega) h0
    · have h0 : (τ ^ (i - j)) u = u := by
        have h1 : (τ ^ j) ((τ ^ (i - j)) u) = (τ ^ j) u := by
          rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hji.le, ← heq]
        exact (τ ^ j).injective h1
      exact hd_min (i - j) (by omega) (by omega) h0
  have hpow_mod (m : ℕ) : (τ ^ m) u = (τ ^ (m % d)) u := by
    have hdiv : ∀ q : ℕ, (τ ^ (q * d)) u = u := by
      intro q
      induction q with
      | zero => simp
      | succ q ih =>
        rw [Nat.succ_mul, pow_add, Equiv.Perm.mul_apply, hd_eq, ih]
    conv_lhs => rw [← Nat.div_add_mod m d, mul_comm, add_comm, pow_add, Equiv.Perm.mul_apply,
      hdiv (m / d)]
  have hreach_pow (m : ℕ) : H0.Reachable u ((τ ^ m) u) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, hτ_apply]
      have h1 : H0.Adj ((τ ^ m) u) (σ 1 ((τ ^ m) u)) := (hH0_adj_iff _ _).mpr (Or.inl rfl)
      have h2 : H0.Adj (σ 1 ((τ ^ m) u)) (σ 2 (σ 1 ((τ ^ m) u))) :=
        (hH0_adj_iff _ _).mpr (Or.inr rfl)
      exact ih.trans (h1.reachable.trans h2.reachable)
  have hmem_pow (m : ℕ) : (τ ^ m) u ∈ comp0 H0 u ∧ σ 1 ((τ ^ m) u) ∈ comp0 H0 u := by
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hreach_pow m⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (hreach_pow m).trans ((hH0_adj_iff _ _).mpr (Or.inl rfl)).reachable⟩⟩
  let A : Finset V := (Finset.range d).image fun i => (τ ^ i) u
  let B : Finset V := (Finset.range d).image fun i => σ 1 ((τ ^ i) u)
  have hS_closed : ∀ w ∈ A ∪ B, σ 1 w ∈ A ∪ B ∧ σ 2 w ∈ A ∪ B := by
    intro w hw
    rcases Finset.mem_union.mp hw with hA | hB
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hA
      rw [Finset.mem_range] at hi
      constructor
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩)
      · have heq : σ 2 ((τ ^ i) u) = σ 1 ((τ ^ (i + d - 1)) u) := by
          have h1 : (τ ^ (i + d - 1)) u = τ⁻¹ ((τ ^ i) u) := by
            apply τ.injective
            rw [← Equiv.Perm.mul_apply, ← pow_succ',
              show i + d - 1 + 1 = i + d by omega, pow_add, Equiv.Perm.mul_apply, hd_eq,
              ← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
          rw [h1, hτ_inv_apply, hσ_inv]
        rw [heq, hpow_mod]
        exact Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨(i + d - 1) % d, Finset.mem_range.mpr (Nat.mod_lt _ hd_pos), rfl⟩)
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hB
      rw [Finset.mem_range] at hi
      constructor
      · rw [hσ_inv]
        exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩)
      · have heq : σ 2 (σ 1 ((τ ^ i) u)) = (τ ^ (i + 1)) u := by
          rw [← hτ_apply, ← Equiv.Perm.mul_apply, ← pow_succ']
        rw [heq, hpow_mod]
        exact Finset.mem_union_left _ (Finset.mem_image.mpr
          ⟨(i + 1) % d, Finset.mem_range.mpr (Nat.mod_lt _ hd_pos), rfl⟩)
  have hcomp_eq : comp0 H0 u = A ∪ B := by
    apply Finset.Subset.antisymm
    · intro w hw
      have hreach_closed : ∀ {x z : V}, H0.Reachable x z → x ∈ A ∪ B → z ∈ A ∪ B := by
        intro x z ⟨p⟩ hx
        induction p with
        | nil => exact hx
        | @cons a b c hab _ ih =>
          apply ih
          rcases (hH0_adj_iff a b).mp hab with rfl | rfl
          · exact (hS_closed a hx).1
          · exact (hS_closed a hx).2
      have hu0 : u ∈ A ∪ B := Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨0, Finset.mem_range.mpr hd_pos, by simp⟩)
      exact hreach_closed (Finset.mem_filter.mp hw).2 hu0
    · intro w hw
      rcases Finset.mem_union.mp hw with hA | hB
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hA
        exact (hmem_pow i).1
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hB
        exact (hmem_pow i).2
  have hA_card : A.card = d := by
    rw [Finset.card_image_of_injOn]
    · simp
    · intro i hi j hj heq
      exact hdist i j (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) heq
  have hB_card : B.card = d := by
    rw [Finset.card_image_of_injOn]
    · simp
    · intro i hi j hj heq
      have heq' : (τ ^ i) u = (τ ^ j) u := by
        have := congrArg (σ 1) heq
        simpa [hσ_inv] using this
      exact hdist i j (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) heq'
  have hAB_disj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro w hA hB
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨j, _, heq⟩ := Finset.mem_image.mp hB
    have hbad : σ 1 u = (τ ^ (j + i)) u := by
      rw [hσ1_conj] at heq
      have h1 := congrArg (τ ^ j) heq
      rw [← Equiv.Perm.mul_apply, inv_pow, mul_inv_cancel, Equiv.Perm.one_apply,
        ← Equiv.Perm.mul_apply, ← pow_add] at h1
      exact h1
    exact hσ1_ne_pow (j + i) u hbad
  refine ⟨d, hd_ge2, ?_, hmem_pow, hd_eq, ?_⟩
  · rw [hcomp_eq, Finset.card_union_of_disjoint hAB_disj, hA_card, hB_card, two_mul]
  · intro w hw
    rw [hcomp_eq] at hw
    rcases Finset.mem_union.mp hw with hA | hB
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hA
      exact ⟨i, Finset.mem_range.mp hi, Or.inl rfl⟩
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hB
      exact ⟨i, Finset.mem_range.mp hi, Or.inr rfl⟩

private lemma hamiltonian_of_involutions {G H0 : SimpleGraph V}
    (hcard_le : Fintype.card V ≤ 10)
    (hcard_ge : 4 ≤ Fintype.card V)
    (σ : Fin 3 → V → V)
    (hσ_ne : ∀ k v, σ k v ≠ v)
    (hσ_inv : ∀ k v, σ k (σ k v) = v)
    (hσ_adj_G : ∀ k v, G.Adj v (σ k v))
    (hσ0_no_reach : ∀ v, ¬ H0.Reachable v (σ 0 v))
    (hσ12 : ∀ v, σ 1 v ≠ σ 2 v)
    (hH0_adj_iff : ∀ u w, H0.Adj u w ↔ w = σ 1 u ∨ w = σ 2 u) :
    G.IsHamiltonian := by
  obtain ⟨τ, hτ_apply, hτ_ne, hσ1_ne_pow, horbit⟩ :=
    orbit_comp σ hσ_ne hσ_inv hσ12 hH0_adj_iff
  obtain ⟨v0⟩ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  let w0 : V := σ 0 v0
  have hcomp_disj (u w : V) (hnot : w ∉ comp0 H0 u) : Disjoint (comp0 H0 u) (comp0 H0 w) := by
    rw [Finset.disjoint_left]
    intro z hzu hzw
    exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (Finset.mem_filter.mp hzu).2.trans (Finset.mem_filter.mp hzw).2.symm⟩)
  have hw0_not : w0 ∉ comp0 H0 v0 := fun h => hσ0_no_reach v0 (Finset.mem_filter.mp h).2
  have hC12_disj : Disjoint (comp0 H0 v0) (comp0 H0 w0) := hcomp_disj v0 w0 hw0_not
  obtain ⟨d1, hd1_ge, hC1_card, hC1_mem, hC1_per, hC1_cov⟩ := horbit v0
  obtain ⟨d2, hd2_ge, hC2_card, hC2_mem, hC2_per, hC2_cov⟩ := horbit w0
  have huniv_eq : comp0 H0 v0 ∪ comp0 H0 w0 = Finset.univ := by
    by_contra hne
    have hss : comp0 H0 v0 ∪ comp0 H0 w0 ⊂ Finset.univ :=
      Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, hne⟩
    obtain ⟨u, _, hu⟩ := Finset.exists_of_ssubset hss
    have hu1 : u ∉ comp0 H0 v0 := fun h => hu (Finset.mem_union_left _ h)
    have hu2 : u ∉ comp0 H0 w0 := fun h => hu (Finset.mem_union_right _ h)
    obtain ⟨d3, hd3_ge, hC3_card, _, _, _⟩ := horbit u
    have hdisj3 : Disjoint (comp0 H0 v0 ∪ comp0 H0 w0) (comp0 H0 u) :=
      Finset.disjoint_union_left.mpr ⟨hcomp_disj v0 u hu1, hcomp_disj w0 u hu2⟩
    have hle : ((comp0 H0 v0 ∪ comp0 H0 w0) ∪ comp0 H0 u).card ≤ Fintype.card V := by
      simpa using Finset.card_le_univ ((comp0 H0 v0 ∪ comp0 H0 w0) ∪ comp0 H0 u)
    rw [Finset.card_union_of_disjoint hdisj3, Finset.card_union_of_disjoint hC12_disj,
      hC1_card, hC2_card, hC3_card] at hle
    omega
  have hσ0_12 : ∀ u ∈ comp0 H0 v0, σ 0 u ∈ comp0 H0 w0 := by
    intro u hu
    have hmem : σ 0 u ∈ comp0 H0 v0 ∪ comp0 H0 w0 := by rw [huniv_eq]; exact Finset.mem_univ _
    rcases Finset.mem_union.mp hmem with h1 | h2
    · exfalso
      exact hσ0_no_reach u ((Finset.mem_filter.mp hu).2.symm.trans (Finset.mem_filter.mp h1).2)
    · exact h2
  have hσ0_21 : ∀ u ∈ comp0 H0 w0, σ 0 u ∈ comp0 H0 v0 := by
    intro u hu
    have hmem : σ 0 u ∈ comp0 H0 v0 ∪ comp0 H0 w0 := by rw [huniv_eq]; exact Finset.mem_univ _
    rcases Finset.mem_union.mp hmem with h1 | h2
    · exact h1
    · exfalso
      exact hσ0_no_reach u ((Finset.mem_filter.mp hu).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hσ0_inj : Function.Injective (σ 0) :=
    fun a b h => by have := congrArg (σ 0) h; rwa [hσ_inv, hσ_inv] at this
  have hcard_12 : (comp0 H0 v0).card ≤ (comp0 H0 w0).card :=
    Finset.card_le_card_of_injOn (σ 0) (fun u hu => hσ0_12 u hu)
      (fun a _ b _ h => hσ0_inj h)
  have hcard_21 : (comp0 H0 w0).card ≤ (comp0 H0 v0).card :=
    Finset.card_le_card_of_injOn (σ 0) (fun u hu => hσ0_21 u hu)
      (fun a _ b _ h => hσ0_inj h)
  have hsum_card : (comp0 H0 v0).card + (comp0 H0 w0).card = Fintype.card V := by
    rw [← Finset.card_union_of_disjoint hC12_disj, huniv_eq, Finset.card_univ]
  have hd1_eq : d1 = 2 := by omega
  have hd2_eq : d2 = 2 := by omega
  let p0 := v0
  let p1 := σ 1 v0
  let p2 := τ v0
  let p3 := σ 1 (τ v0)
  let q0 := w0
  let q1 := σ 1 w0
  let q2 := τ w0
  let q3 := σ 1 (τ w0)
  have hp_mem : p0 ∈ comp0 H0 v0 ∧ p1 ∈ comp0 H0 v0 ∧ p2 ∈ comp0 H0 v0 ∧ p3 ∈ comp0 H0 v0 :=
    ⟨by simpa only [p0, pow_zero, Equiv.Perm.one_apply] using (hC1_mem 0).1,
     by simpa only [p1, pow_zero, Equiv.Perm.one_apply] using (hC1_mem 0).2,
     by simpa only [p2, pow_one] using (hC1_mem 1).1,
     by simpa only [p3, pow_one] using (hC1_mem 1).2⟩
  have hq_mem : q0 ∈ comp0 H0 w0 ∧ q1 ∈ comp0 H0 w0 ∧ q2 ∈ comp0 H0 w0 ∧ q3 ∈ comp0 H0 w0 :=
    ⟨by simpa only [q0, pow_zero, Equiv.Perm.one_apply] using (hC2_mem 0).1,
     by simpa only [q1, pow_zero, Equiv.Perm.one_apply] using (hC2_mem 0).2,
     by simpa only [q2, pow_one] using (hC2_mem 1).1,
     by simpa only [q3, pow_one] using (hC2_mem 1).2⟩
  have hp_cov (u : V) (hu : u ∈ comp0 H0 v0) : u = p0 ∨ u = p1 ∨ u = p2 ∨ u = p3 := by
    obtain ⟨i, hi, h⟩ := hC1_cov u hu
    rw [hd1_eq] at hi
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · rcases h with rfl | rfl
      · exact Or.inl (by simp [p0])
      · exact Or.inr (Or.inl (by simp [p1]))
    · rcases h with rfl | rfl
      · exact Or.inr (Or.inr (Or.inl (by simp [p2])))
      · exact Or.inr (Or.inr (Or.inr (by simp [p3])))
  have hq_cov (u : V) (hu : u ∈ comp0 H0 w0) : u = q0 ∨ u = q1 ∨ u = q2 ∨ u = q3 := by
    obtain ⟨i, hi, h⟩ := hC2_cov u hu
    rw [hd2_eq] at hi
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · rcases h with rfl | rfl
      · exact Or.inl (by simp [q0])
      · exact Or.inr (Or.inl (by simp [q1]))
    · rcases h with rfl | rfl
      · exact Or.inr (Or.inr (Or.inl (by simp [q2])))
      · exact Or.inr (Or.inr (Or.inr (by simp [q3])))
  have hcover_all (u : V) :
      u = p0 ∨ u = p1 ∨ u = p2 ∨ u = p3 ∨ u = q0 ∨ u = q1 ∨ u = q2 ∨ u = q3 := by
    have hu : u ∈ comp0 H0 v0 ∪ comp0 H0 w0 := by rw [huniv_eq]; exact Finset.mem_univ u
    rcases Finset.mem_union.mp hu with h1 | h2
    · rcases hp_cov u h1 with h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · rcases hq_cov u h2 with h | h | h | h
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))
  have hp01 : p0 ≠ p1 := (hσ_ne 1 v0).symm
  have hp02 : p0 ≠ p2 := (hτ_ne v0).symm
  have hp03 : p0 ≠ p3 := fun h => hσ1_ne_pow 1 v0 (by
    have := congrArg (σ 1) h; simpa [p0, p3, hσ_inv] using this)
  have hp12 : p1 ≠ p2 := fun h => hσ1_ne_pow 1 v0 (by simpa [p1, p2] using h)
  have hp13 : p1 ≠ p3 := fun h => hp02 (by
    have := congrArg (σ 1) h; simpa [p1, p3, hσ_inv] using this)
  have hp23 : p2 ≠ p3 := (hσ_ne 1 (τ v0)).symm
  have hq01 : q0 ≠ q1 := (hσ_ne 1 w0).symm
  have hq02 : q0 ≠ q2 := (hτ_ne w0).symm
  have hq03 : q0 ≠ q3 := fun h => hσ1_ne_pow 1 w0 (by
    have := congrArg (σ 1) h; simpa [q0, q3, hσ_inv] using this)
  have hq12 : q1 ≠ q2 := fun h => hσ1_ne_pow 1 w0 (by simpa [q1, q2] using h)
  have hq13 : q1 ≠ q3 := fun h => hq02 (by
    have := congrArg (σ 1) h; simpa [q1, q3, hσ_inv] using this)
  have hq23 : q2 ≠ q3 := (hσ_ne 1 (τ w0)).symm
  have hpq_ne : ∀ a ∈ comp0 H0 v0, ∀ b ∈ comp0 H0 w0, a ≠ b := fun a ha b hb heq =>
    Finset.disjoint_left.mp hC12_disj ha (heq ▸ hb)
  have hp_01 : G.Adj p0 p1 := hσ_adj_G 1 v0
  have hp_12 : G.Adj p1 p2 := by simpa [p1, p2, hτ_apply] using hσ_adj_G 2 p1
  have hp_23 : G.Adj p2 p3 := hσ_adj_G 1 p2
  have hp_30 : G.Adj p3 p0 := by
    have h : σ 2 p3 = p0 := by
      change σ 2 (σ 1 (τ v0)) = v0
      rw [← hτ_apply, ← Equiv.Perm.mul_apply, ← sq]
      simpa [hd1_eq] using hC1_per
    simpa [h] using hσ_adj_G 2 p3
  have hq_01 : G.Adj q0 q1 := hσ_adj_G 1 w0
  have hq_12 : G.Adj q1 q2 := by simpa [q1, q2, hτ_apply] using hσ_adj_G 2 q1
  have hq_23 : G.Adj q2 q3 := hσ_adj_G 1 q2
  have hq_30 : G.Adj q3 q0 := by
    have h : σ 2 q3 = q0 := by
      change σ 2 (σ 1 (τ w0)) = w0
      rw [← hτ_apply, ← Equiv.Perm.mul_apply, ← sq]
      simpa [hd2_eq] using hC2_per
    simpa [h] using hσ_adj_G 2 q3
  have hcross0 : G.Adj q0 p0 := (hσ_adj_G 0 v0).symm
  have h1_mem : σ 0 p1 ∈ comp0 H0 w0 := hσ0_12 p1 hp_mem.2.1
  have h3_mem : σ 0 p3 ∈ comp0 H0 w0 := hσ0_12 p3 hp_mem.2.2.2
  have h1_ne0 : σ 0 p1 ≠ q0 := fun h => hp01 (hσ0_inj h).symm
  have h3_ne0 : σ 0 p3 ≠ q0 := fun h => hp03 (hσ0_inj h).symm
  have h13_ne : σ 0 p1 ≠ σ 0 p3 := fun h => hp13 (hσ0_inj h)
  have hmatch :
      σ 0 p1 = q1 ∨ σ 0 p1 = q3 ∨ σ 0 p3 = q1 ∨ σ 0 p3 = q3 := by
    rcases hq_cov (σ 0 p1) h1_mem with h | h | h | h
    · exact (h1_ne0 h).elim
    · exact Or.inl h
    · rcases hq_cov (σ 0 p3) h3_mem with h' | h' | h' | h'
      · exact (h3_ne0 h').elim
      · exact Or.inr (Or.inr (Or.inl h'))
      · exact (h13_ne (h.trans h'.symm)).elim
      · exact Or.inr (Or.inr (Or.inr h'))
    · exact Or.inr (Or.inl h)
  have hnodup_helper : ∀ (a0 a1 a2 a3 b0 b1 b2 b3 : V),
      a0 ∈ comp0 H0 v0 → a1 ∈ comp0 H0 v0 → a2 ∈ comp0 H0 v0 → a3 ∈ comp0 H0 v0 →
      b0 ∈ comp0 H0 w0 → b1 ∈ comp0 H0 w0 → b2 ∈ comp0 H0 w0 → b3 ∈ comp0 H0 w0 →
      a0 ≠ a1 → a0 ≠ a2 → a0 ≠ a3 → a1 ≠ a2 → a1 ≠ a3 → a2 ≠ a3 →
      b0 ≠ b1 → b0 ≠ b2 → b0 ≠ b3 → b1 ≠ b2 → b1 ≠ b3 → b2 ≠ b3 →
      ([a0, a1, a2, a3, b0, b1, b2, b3] : List V).Nodup := by
    intro a0 a1 a2 a3 b0 b1 b2 b3 ha0 ha1 ha2 ha3 hb0 hb1 hb2 hb3
      h01 h02 h03 h12 h13 h23 k01 k02 k03 k12 k13 k23
    have hab := hpq_ne
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true]
    refine ⟨⟨h01, h02, h03, hab a0 ha0 b0 hb0, hab a0 ha0 b1 hb1, hab a0 ha0 b2 hb2,
        hab a0 ha0 b3 hb3⟩,
      ⟨h12, h13, hab a1 ha1 b0 hb0, hab a1 ha1 b1 hb1, hab a1 ha1 b2 hb2, hab a1 ha1 b3 hb3⟩,
      ⟨h23, hab a2 ha2 b0 hb0, hab a2 ha2 b1 hb1, hab a2 ha2 b2 hb2, hab a2 ha2 b3 hb3⟩,
      ⟨hab a3 ha3 b0 hb0, hab a3 ha3 b1 hb1, hab a3 ha3 b2 hb2, hab a3 ha3 b3 hb3⟩,
      ⟨k01, k02, k03⟩, ⟨k12, k13⟩, k23⟩
  rcases hmatch with h11 | h13 | h31 | h33
  · exact walk8_isHamiltonian p0 p3 p2 p1 q1 q2 q3 q0
      hp_30.symm hp_23.symm hp_12.symm (h11 ▸ hσ_adj_G 0 p1)
      hq_12 hq_23 hq_30 hcross0
      (hnodup_helper p0 p3 p2 p1 q1 q2 q3 q0
        hp_mem.1 hp_mem.2.2.2 hp_mem.2.2.1 hp_mem.2.1
        hq_mem.2.1 hq_mem.2.2.1 hq_mem.2.2.2 hq_mem.1
        hp03 hp02 hp01 hp23.symm hp13.symm hp12.symm
        hq12 hq13 hq01.symm hq23 hq02.symm hq03.symm)
      (fun u => (cover_of_perm8 p0 p1 p2 p3 q0 q1 q2 q3 u (hcover_all u)).1)
  · exact walk8_isHamiltonian p0 p3 p2 p1 q3 q2 q1 q0
      hp_30.symm hp_23.symm hp_12.symm (h13 ▸ hσ_adj_G 0 p1)
      hq_23.symm hq_12.symm hq_01.symm hcross0
      (hnodup_helper p0 p3 p2 p1 q3 q2 q1 q0
        hp_mem.1 hp_mem.2.2.2 hp_mem.2.2.1 hp_mem.2.1
        hq_mem.2.2.2 hq_mem.2.2.1 hq_mem.2.1 hq_mem.1
        hp03 hp02 hp01 hp23.symm hp13.symm hp12.symm
        hq23.symm hq13.symm hq03.symm hq12.symm hq02.symm hq01.symm)
      (fun u => (cover_of_perm8 p0 p1 p2 p3 q0 q1 q2 q3 u (hcover_all u)).2.1)
  · exact walk8_isHamiltonian p0 p1 p2 p3 q1 q2 q3 q0
      hp_01 hp_12 hp_23 (h31 ▸ hσ_adj_G 0 p3)
      hq_12 hq_23 hq_30 hcross0
      (hnodup_helper p0 p1 p2 p3 q1 q2 q3 q0
        hp_mem.1 hp_mem.2.1 hp_mem.2.2.1 hp_mem.2.2.2
        hq_mem.2.1 hq_mem.2.2.1 hq_mem.2.2.2 hq_mem.1
        hp01 hp02 hp03 hp12 hp13 hp23
        hq12 hq13 hq01.symm hq23 hq02.symm hq03.symm)
      (fun u => (cover_of_perm8 p0 p1 p2 p3 q0 q1 q2 q3 u (hcover_all u)).2.2.1)
  · exact walk8_isHamiltonian p0 p1 p2 p3 q3 q2 q1 q0
      hp_01 hp_12 hp_23 (h33 ▸ hσ_adj_G 0 p3)
      hq_23.symm hq_12.symm hq_01.symm hcross0
      (hnodup_helper p0 p1 p2 p3 q3 q2 q1 q0
        hp_mem.1 hp_mem.2.1 hp_mem.2.2.1 hp_mem.2.2.2
        hq_mem.2.2.2 hq_mem.2.2.1 hq_mem.2.1 hq_mem.1
        hp01 hp02 hp03 hp12 hp13 hp23
        hq23.symm hq13.symm hq03.symm hq12.symm hq02.symm hq01.symm)
      (fun u => (cover_of_perm8 p0 p1 p2 p3 q0 q1 q2 q3 u (hcover_all u)).2.2.2)

end Helpers

private theorem main_proof : OMA.R_opg_3_edge_coloring_conjecture_R2_H2_R1_H1_R1.H1 := by
  intro V E _ _ _ src tgt hcard_le _hconn hnot_ham hcard_ge _heven hloop hdeg _hflow
    ⟨c, hc⟩ hno_reach_all
  exfalso
  obtain ⟨σ, hσ_ne, hσ_inv, hσ_adj_G, hσ0_no_reach, hσ12, hH0_adj_iff⟩ :=
    exists_involutions src tgt hloop hdeg c hc (hno_reach_all c hc)
  exact hnot_ham (hamiltonian_of_involutions hcard_le hcard_ge σ hσ_ne hσ_inv
    hσ_adj_G hσ0_no_reach hσ12 hH0_adj_iff)

end OPG3EdgeColoringH1

theorem OMA.solution : OMA.R_opg_3_edge_coloring_conjecture_R2_H2_R1_H1_R1.H1 :=
  OPG3EdgeColoringH1.main_proof
