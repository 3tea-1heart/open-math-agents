import OMAReductions.R_wp_1_factorization_conjecture_R1_H2_R1_H2_R1_H2_R1_H1_R1

-- Credit: @bigdegenenergy

-- Each endpoint of a crossing edge lacks exactly one edge inside its
-- half. Complete the missing pairs to a perfect matching in each complete
-- graph. Put those two matchings on round zero, then replace just the
-- missing pairs by all crossing edges. Untouched pairs keep round zero.

namespace OMA.BalancedMatchingCut

open SimpleGraph OMA.R_wp_1_factorization_conjecture_R1

private lemma extend_pairs {V : Type} [Fintype V] (hV : Even (Fintype.card V))
    (R : V → V → Prop) (hs : ∀ x y, R x y → R y x)
    (hn : ∀ x y, R x y → x ≠ y)
    (hu : ∀ x y z, R x y → R x z → y = z) :
    ∃ μ : V → V, (∀ x, μ (μ x) = x) ∧ (∀ x, μ x ≠ x) ∧
      ∀ x y, R x y → μ x = y := by
  classical
  let M : (⊤ : SimpleGraph V).Subgraph :=
    { verts := {x | ∃ y, R x y}
      Adj := R
      symm := ⟨hs⟩
      adj_sub := fun h => (SimpleGraph.top_adj _ _).mpr (hn _ _ h)
      edge_vert := fun h => ⟨_, h⟩ }
  have hm : M.IsMatching := by
    intro x hx
    obtain ⟨y, hy⟩ := hx
    exact ⟨y, hy, fun z hz => hu x z y hz hy⟩
  have hev : Even M.vertsᶜ.ncard := by
    have h := hm.even_card
    rw [← Set.ncard_eq_toFinset_card'] at h
    have he := Set.ncard_add_ncard_compl M.verts
    rw [Nat.card_eq_fintype_card] at he
    rw [← he, Nat.even_add] at hV
    exact hV.mp h
  have hc : (⊤ : SimpleGraph V).IsClique M.vertsᶜ := by
    intro x _ y _ hne
    exact (SimpleGraph.top_adj _ _).mpr hne
  obtain ⟨N, hN, hnM⟩ := (hc.even_iff_exists_isMatching (Set.toFinite _)).mp hev
  have hp : (M ⊔ N).IsPerfectMatching := by
    refine ⟨hm.sup hnM ?_, Subgraph.isSpanning_iff.mpr ?_⟩
    · rw [hm.support_eq_verts, hnM.support_eq_verts, hN]
      exact disjoint_compl_right
    · change M.verts ∪ N.verts = Set.univ
      rw [hN, Set.union_compl_self]
  have hall := Subgraph.isPerfectMatching_iff.mp hp
  choose μ hμ using fun x => (hall x).exists
  exact ⟨μ, fun x => (hall _).unique (hμ _) (hμ x).symm,
    fun x => ((M ⊔ N).adj_sub (hμ x)).ne.symm,
    fun x y h => (hall x).unique (hμ x) (Subgraph.sup_adj.mpr (.inl h))⟩

-- Permute the round robin as in @PandaWill's R1 second_case.
private lemma labeled_rounds {V : Type} [Fintype V] [DecidableEq V]
    (j : ℕ) (hV : Fintype.card V = 2 * j + 2)
    (μ : V → V) (μinv : ∀ x, μ (μ x) = x) (μne : ∀ x, μ x ≠ x) :
    ∃ c : V → V → ZMod (2*j+1), (∀ x y, c x y = c y x) ∧
      (∀ x y z, x ≠ y → x ≠ z → c x y = c x z → y = z) ∧
      ∀ x y, x ≠ y → c x y = 0 → μ x = y := by
  obtain ⟨c, τ, hs, hc, hτ, hτf, _, h0τ⟩ := rr j
  let E0 : V ≃ Option (ZMod (2*j+1)) := Fintype.equivOfCardEq (by simp [hV, ZMod.card])
  let μ' : Equiv.Perm (Option (ZMod (2*j+1))) :=
    E0.symm.trans ((Function.Involutive.toPerm μ μinv).trans E0)
  let τ' : Equiv.Perm (Option (ZMod (2*j+1))) := Function.Involutive.toPerm τ hτ
  have hμ' : ∀ z, μ' z = E0 (μ (E0.symm z)) := fun z => rfl
  have hcard : Fintype.card (Option (ZMod (2*j+1))) = 2 * (j+1) := by simp [ZMod.card]; ring
  have hconj : IsConj μ' τ' := by
    rw [Equiv.Perm.isConj_iff_cycleType_eq,
      cycleType_fpf μ' (j+1) (fun z => by simp [hμ', μinv]) (fun z h => by
        have := μne (E0.symm z)
        rw [hμ'] at h
        exact this (by simpa using congrArg E0.symm h)) hcard (by omega),
      cycleType_fpf τ' (j+1) hτ hτf hcard (by omega)]
  obtain ⟨σ, hσ⟩ := isConj_iff.1 hconj
  have semi : ∀ z, τ (σ z) = σ (μ' z) := fun z => by
    have := congrArg (fun p : Equiv.Perm _ => p (σ z)) hσ
    simp [Equiv.Perm.mul_apply, τ'] at this
    exact this.symm
  let E : V → Option (ZMod (2*j+1)) := fun x => σ (E0 x)
  have Einj : Function.Injective E := σ.injective.comp E0.injective
  have Eμ : ∀ x, E (μ x) = τ (E x) := fun x => by
    simp only [E, semi, hμ', Equiv.symm_apply_apply]
  refine ⟨fun x y => c (E x) (E y), fun _ _ => hs _ _, ?_, ?_⟩
  · exact fun x y z hxy hxz he => Einj (hc _ _ _ (Einj.ne hxy) (Einj.ne hxz) he)
  · intro x y hxy he
    apply Einj
    rw [Eμ]
    exact (h0τ _ _ (Einj.ne hxy) he).symm

private lemma half {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (j : ℕ)
    (hG : G.IsRegularOfDegree (2*j+1))
    (S : Finset V) (hS : S.card = 2*j+2)
    (hcut : ∀ x ∈ S, (G.neighborFinset x \ S.erase x).card ≤ 1) :
    ∃ c : V → V → ZMod (2*j+1),
      (∀ x y, c x y = c y x) ∧ (∀ x y, y ∉ S → c x y = 0) ∧
      ∀ x ∈ S, ∀ y z, G.Adj x y → G.Adj x z → c x y = c x z → y = z := by
  classical
  let D (x : V) := S.erase x \ G.neighborFinset x
  have count (x) (hx : x ∈ S) : (D x).card = (G.neighborFinset x \ S.erase x).card := by
    apply Finset.card_sdiff_comm
    rw [Finset.card_erase_of_mem hx, hS, card_neighborFinset_eq_degree, hG x]
    omega
  let R : S → S → Prop := fun x y => y.val ∈ D x.val
  have mem (x y : S) : R x y ↔ y.val ≠ x.val ∧ ¬ G.Adj x.val y.val := by
    simp [R, D]
  have hcard : Fintype.card S = 2*j+2 := (Fintype.card_coe S).trans hS
  have hev : Even (Fintype.card S) := by rw [hcard]; exact ⟨j+1, by omega⟩
  have rs : ∀ x y, R x y → R y x := by
    intro x y h
    obtain ⟨hne, ha⟩ := (mem x y).mp h
    exact (mem y x).mpr ⟨hne.symm, fun e => ha e.symm⟩
  have rn : ∀ x y, R x y → x ≠ y := by
    intro x y h he
    exact ((mem x y).mp h).1 (congrArg Subtype.val he.symm)
  have ru : ∀ x y z, R x y → R x z → y = z := by
    intro x y z hy hz
    have hle := (count x.val x.property).le.trans (hcut _ x.property)
    exact Subtype.ext (Finset.card_le_one.mp hle _ hy _ hz)
  obtain ⟨μ, hi, hn, hr⟩ := extend_pairs hev R rs rn ru
  obtain ⟨f, fs, fi, f0⟩ := labeled_rounds j hcard μ hi hn
  let c : V → V → ZMod (2*j+1) := fun x y =>
    if hx : x ∈ S then if hy : y ∈ S then f ⟨x, hx⟩ ⟨y, hy⟩ else 0 else 0
  have nz (x y z : V) (hx : x ∈ S) (hy : y ∈ S) (hz : z ∉ S)
      (hxy : G.Adj x y) (hxz : G.Adj x z) : c x y ≠ 0 := by
    have hpos : 0 < (D x).card := by
      rw [count x hx]
      exact Finset.card_pos.mpr ⟨z, Finset.mem_sdiff.mpr
        ⟨(G.mem_neighborFinset _ _).mpr hxz, fun h => hz (Finset.mem_erase.mp h).2⟩⟩
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
    have hwS := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hw).1).2
    intro he
    simp only [c, dif_pos hx, dif_pos hy] at he
    have hμ := f0 ⟨x, hx⟩ ⟨y, hy⟩ (fun e => hxy.ne (congrArg Subtype.val e)) he
    have heq : w = y := congrArg Subtype.val ((hr ⟨x, hx⟩ ⟨w, hwS⟩ hw).symm.trans hμ)
    exact (Finset.mem_sdiff.mp hw).2 ((G.mem_neighborFinset _ _).mpr (heq.symm ▸ hxy))
  refine ⟨c, ?_, ?_, ?_⟩
  · intro x y
    by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;> simp [c, hx, hy]
    exact fs _ _
  · intro x y hy
    simp [c, hy]
  · intro x hx y z hxy hxz he
    by_cases hy : y ∈ S <;> by_cases hz : z ∈ S
    · simp only [c, dif_pos hx, dif_pos hy, dif_pos hz] at he
      exact congrArg Subtype.val (fi ⟨x,hx⟩ ⟨y,hy⟩ ⟨z,hz⟩
        (fun e => hxy.ne (congrArg Subtype.val e)) (fun e => hxz.ne (congrArg Subtype.val e)) he)
    · exact (nz x y z hx hy hz hxy hxz (he.trans (by simp [c, hz]))).elim
    · exact (nz x z y hx hz hy hxz hxy (he.symm.trans (by simp [c, hy]))).elim
    · apply Finset.card_le_one.mp (hcut x hx)
      · exact Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr hxy,
          fun h => hy (Finset.mem_erase.mp h).2⟩
      · exact Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr hxz,
          fun h => hz (Finset.mem_erase.mp h).2⟩

end OMA.BalancedMatchingCut

open SimpleGraph OMA.R_wp_1_factorization_conjecture_R1 OMA.BalancedMatchingCut

theorem OMA.solution : OMA.R_wp_1_factorization_conjecture_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro n hn hn4 G _ hG hcut
  obtain ⟨A, hA, hcut⟩ := hcut
  obtain ⟨j, hj⟩ : ∃ j, n = 2*j+2 := by
    obtain ⟨m, hm⟩ := hn
    exact ⟨m-1, by omega⟩
  have hd : n - 1 = 2*j+1 := by omega
  rw [hd] at hG ⊢
  have bound (S : Finset (Fin (2*n))) (hs : S = A ∨ S = Aᶜ) (x) (hx : x ∈ S) :
      (G.neighborFinset x \ S.erase x).card ≤ 1 := by
    refine (Finset.card_le_card ?_).trans (hcut x)
    intro y hy
    obtain ⟨hy, hne⟩ := Finset.mem_sdiff.mp hy
    have hyx := ((G.mem_neighborFinset _ _).mp hy).ne.symm
    have hyS : y ∉ S := fun h => hne (Finset.mem_erase.mpr ⟨hyx, h⟩)
    refine Finset.mem_filter.mpr ⟨hy, ?_⟩
    rcases hs with rfl | rfl
    · exact fun e => hyS (e.mp hx)
    · simp only [Finset.mem_compl, not_not] at hx hyS
      exact fun e => hx (e.mpr hyS)
  obtain ⟨a, sa, za, ia⟩ := half G j hG A (hA.trans hj) (bound A (.inl rfl))
  obtain ⟨b, sb, zb, ib⟩ := half G j hG Aᶜ
    (by rw [Finset.card_compl, Fintype.card_fin, hA]; omega) (bound Aᶜ (.inr rfl))
  refine coloring_fin _ (ZMod.card (2*j+1)) (coloring_of_pair G
    (fun x y => if x ∈ A then a x y else b x y) ?_ ?_)
  · intro x y
    by_cases hx : x ∈ A <;> by_cases hy : y ∈ A <;>
      simp only [hx, hy, ↓reduceIte]
    · exact sa _ _
    · rw [za x y hy, zb y x (by simpa using hx)]
    · rw [zb x y (by simpa using hy), za y x hx]
    · exact sb _ _
  · intro x y z hxy hxz he
    by_cases hx : x ∈ A
    · simp only [if_pos hx] at he
      exact ia x hx y z hxy hxz he
    · simp only [if_neg hx] at he
      exact ib x (Finset.mem_compl.mpr hx) y z hxy hxz he
