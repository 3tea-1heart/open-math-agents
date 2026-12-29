import OMAReductions.R_Erdos151_erdos_151_variants_cliqueFree_four_R3_H2_R1_H2_R1_H2_R1_H2_R1

/-!
# Clique transversals on 73 vertices

Split the case `H 73 = 14` by triangle colorability. A common neighborhood
bound restricts the remaining graphs and gives upper bounds on `H 63` and `H 72`.
-/

-- Reduction Erdos151.erdos_151.variants.cliqueFree_four.R3.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1 of step Erdos151.erdos_151.variants.cliqueFree_four.R3.H2.R1.H2.R1.H2.R1.H2.R1.H1
-- Credit: @nesserandrade

namespace OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R3_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1

open Finset SimpleGraph
open scoped Classical BigOperators

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/6661
-- The next two lemmas are from @FelixDou's R3, using the coloring argument by @dk8827.
private theorem H_attained {n : ℕ} (F : SimpleGraph (Fin n)) (hF : F.CliqueFree 3) :
    ∃ s, F.IsNIndepSet (Erdos151.H n) s := by
  let sizes : Set ℕ :=
    {k | ∀ G : SimpleGraph (Fin n), G.CliqueFree 3 → ∃ s, G.IsNIndepSet k s}
  have hnonempty : sizes.Nonempty := by
    refine ⟨0, ?_⟩
    intro G _
    exact ⟨∅,by simp [SimpleGraph.isNIndepSet_iff]⟩
  have hfinite : sizes.Finite := by
    refine (Set.finite_Iic n).subset ?_
    intro k hk
    obtain ⟨s,hs⟩ := hk F hF
    simpa [hs.card_eq] using Finset.card_le_univ s
  have hmem : Erdos151.H n ∈ sizes := hnonempty.csSup_mem hfinite
  exact hmem F hF

private theorem transversal_of_edge_coloring {n : ℕ} (G : SimpleGraph (Fin n))
    (c : Fin n → Fin n → Bool) (hs : ∀ x y, c x y = c y x)
    (hc : ∀ x y z, G.Adj x y → G.Adj x z → G.Adj y z →
      ∀ b, ¬ (c x y = b ∧ c x z = b ∧ c y z = b)) :
    cliqueTransversalNumber G ≤ n - Erdos151.H n := by
  let F : SimpleGraph (Fin n) := {
    Adj := fun x y => G.Adj x y ∧ (c x y = true ∨ ¬ ∃ w, G.Adj x w ∧ G.Adj y w)
    symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.elim (fun h => Or.inl ((hs _ _).trans h))
      (fun h => Or.inr (fun ⟨w,hw,hw'⟩ => h ⟨w,hw',hw⟩))⟩⟩
    loopless := ⟨fun _ h => G.irrefl h.1⟩ }
  have hF : F.CliqueFree 3 := by
    intro t h
    obtain ⟨x,y,z,hxy,hxz,hyz,-⟩ := is3Clique_iff.mp h
    exact hc x y z hxy.1 hxz.1 hyz.1 true
      ⟨hxy.2.resolve_right (fun h => h ⟨z,hxz.1,hyz.1⟩),
        hxz.2.resolve_right (fun h => h ⟨y,hxy.1,hyz.1.symm⟩),
        hyz.2.resolve_right (fun h => h ⟨x,hxy.1.symm,hxz.1.symm⟩)⟩
  obtain ⟨I,hI⟩ := H_attained F hF
  have hhit : G.IsCliqueTransversal Iᶜ := by
    intro t ht
    by_contra! h
    have hIn {x : Fin n} (hx : x ∈ t) : x ∈ I := by simpa using h x hx
    have hNo {x y : Fin n} (hx : x ∈ t) (hy : y ∈ t) (hxy : G.Adj x y) :
        c x y = false := by
      cases hb : c x y
      · rfl
      · exact (hI.isIndepSet (hIn hx) (hIn hy) hxy.ne ⟨hxy,Or.inl hb⟩).elim
    have hNotThree : t.card < 3 := by
      by_contra! hLarge
      obtain ⟨u,hu,huC⟩ := exists_subset_card_eq hLarge
      have hClique : G.IsNClique 3 u :=
        ⟨fun _ hx _ hy hxy => ht.1.1 (hu hx) (hu hy) hxy,huC⟩
      obtain ⟨x,y,z,hxy,hxz,hyz,rfl⟩ := is3Clique_iff.mp hClique
      have hx : x ∈ t := hu (by simp)
      have hy : y ∈ t := hu (by simp)
      have hz : z ∈ t := hu (by simp)
      exact hc x y z hxy hxz hyz false ⟨hNo hx hy hxy,hNo hx hz hxz,hNo hy hz hyz⟩
    have hTwo : t.card = 2 := by have := ht.2; omega
    obtain ⟨x,y,hxy,htxy⟩ := card_eq_two.mp hTwo
    have hx : x ∈ t := by simp [htxy]
    have hy : y ∈ t := by simp [htxy]
    have hAdj := ht.1.1 hx hy hxy
    have hN : ¬ ∃ w, G.Adj x w ∧ G.Adj y w := by
      rintro ⟨w,hwx,hwy⟩
      have hSub : G.IsClique (↑(insert w t) : Set (Fin n)) := by
        rw [coe_insert]
        apply ht.1.1.insert
        intro u hu _
        have : u = x ∨ u = y := by simpa [htxy] using hu
        exact this.elim (fun h => h ▸ hwx.symm) (fun h => h ▸ hwy.symm)
      have hwMem : w ∈ t := ht.1.2 hSub (subset_insert _ _) (mem_insert_self _ _)
      have : w = x ∨ w = y := by simpa [htxy] using hwMem
      exact this.elim hwx.ne.symm hwy.ne.symm
    exact hI.isIndepSet (hIn hx) (hIn hy) hxy ⟨hAdj,Or.inr hN⟩
  apply csInf_le'
  exact ⟨Iᶜ,hhit,by rw [card_compl,Fintype.card_fin,hI.card_eq]⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/249481
-- Padding lemma from @pRizz, Erdos151Boundary.pad_to_card (via LTS Wiki).
private theorem pad_to_card {n : ℕ} (W : Finset (Fin n)) {b : ℕ}
    (hw : W.card ≤ b) (hb : b ≤ n) : ∃ B, W ⊆ B ∧ B.card = b := by
  have hroom : b - W.card ≤ (univ \ W).card := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
    omega
  obtain ⟨X,hX,hXc⟩ := exists_subset_card_eq hroom
  have hdis : Disjoint W X := Disjoint.mono_right hX disjoint_sdiff_self_right
  refine ⟨W ∪ X, subset_union_left, ?_⟩
  rw [card_union_of_disjoint hdis, hXc]
  omega

/-- Delete u and its neighbors outside the common neighborhood of u and v.
A maximal clique through u contains some vertex not adjacent to v, since
otherwise v extends that clique. The argument does not require K4-freeness. -/
private theorem page_bound {G : SimpleGraph (Fin 73)}
    (hH : Erdos151.H 73 = 14)
    (hblock : ∀ A B : Finset (Fin 73), B.Nonempty → 2 * B.card ≤ 73 → A ⊆ B →
      (∀ t, G.IsBigMaximalClique t → (∃ x ∈ t, x ∈ A) → ∃ y ∈ t, y ∈ B \ A) →
      A.card + Erdos151.H (73 - B.card) < Erdos151.H 73)
    {u v : Fin 73} (huv : G.Adj u v) {b : ℕ} (hb : 2 * b ≤ 73)
    (hsize : (univ.filter (G.Adj u)).card + 1 ≤ b + (univ.filter fun w => G.Adj u w ∧ G.Adj v w).card) :
    Erdos151.H (73 - b) ≤ 12 := by
  let N := univ.filter (G.Adj u)
  let P := univ.filter fun w => G.Adj u w ∧ G.Adj v w
  have hPN : P ⊆ N := by
    intro w hw
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hw).2.1⟩
  have hsmall : (insert u (N \ P)).card ≤ b := by
    have hu : u ∉ N := by simp [N]
    rw [card_insert_of_notMem (fun h => hu (mem_sdiff.mp h).1), card_sdiff_of_subset hPN]
    change N.card + 1 ≤ b + P.card at hsize
    have := card_le_card hPN
    omega
  obtain ⟨B, hB, hcard⟩ := pad_to_card _ hsmall (by omega)
  have huB := hB (mem_insert_self _ _)
  have guard : ∀ t, G.IsBigMaximalClique t → (∃ x ∈ t, x ∈ ({u} : Finset (Fin 73))) →
      ∃ y ∈ t, y ∈ B \ {u} := by
    rintro t ht ⟨x, hxt, hx⟩
    have hut : u ∈ t := (mem_singleton.mp hx) ▸ hxt
    have hw : ∃ w ∈ t, ¬ G.Adj v w := by
      by_contra! hall
      have he : G.IsClique (↑(insert v t) : Set (Fin 73)) := by
        rw [coe_insert]
        apply ht.1.1.insert
        intro w hw _
        exact hall w hw
      have hv := ht.1.2 he (subset_insert _ _) (mem_insert_self _ _)
      exact G.irrefl (hall v hv)
    obtain ⟨w, hwt, hvw⟩ := hw
    have hwu : w ≠ u := fun e => hvw (e.symm ▸ huv.symm)
    have hwN : w ∈ N := mem_filter.mpr ⟨mem_univ _, ht.1.1 hut hwt hwu.symm⟩
    have hwP : w ∉ P := fun h => hvw (mem_filter.mp h).2.2
    exact ⟨w, hwt, mem_sdiff.mpr ⟨hB (mem_insert_of_mem (mem_sdiff.mpr ⟨hwN, hwP⟩)),
      by simp [hwu]⟩⟩
  have h := hblock {u} B ⟨u,huB⟩ (by rwa [hcard]) (singleton_subset_iff.mpr huB) guard
  rw [card_singleton, hcard, hH] at h
  omega

/-- Split all triangles by an edge coloring when each edge lies in at most three.
This branch involves no clique transversal or Ramsey threshold. -/
def H1 : Prop :=
  ∀ G : SimpleGraph (Fin 73), G.CliqueFree 4 →
    (∀ u v, G.Adj u v → (univ.filter fun w => G.Adj u w ∧ G.Adj v w).card ≤ 3) →
    ∃ c : Fin 73 → Fin 73 → Bool, (∀ x y, c x y = c y x) ∧
      ∀ x y z, G.Adj x y → G.Adj x z → G.Adj y z →
        ∀ b, ¬ (c x y = b ∧ c x z = b ∧ c y z = b)

/-- A remaining graph must force a monochromatic triangle in every coloring.
It has a four-page edge. If H(64) is at least 13, every such edge has exactly
four pages and both endpoints have degree 13. -/
def H2 : Prop :=
  Erdos151.H 73 = 14 → Erdos151.H 72 ≤ 13 → Erdos151.H 63 ≤ 12 →
  ∀ G : SimpleGraph (Fin 73), G.CliqueFree 4 →
    (∀ v, (univ.filter (G.Adj v)).card < Erdos151.H 73) →
    (∀ A B : Finset (Fin 73), B.Nonempty → 2 * B.card ≤ 73 → A ⊆ B →
      (∀ t, G.IsBigMaximalClique t → (∃ x ∈ t, x ∈ A) → ∃ y ∈ t, y ∈ B \ A) →
      A.card + Erdos151.H (73 - B.card) < Erdos151.H 73) →
    (∃ S : Finset (Fin 73), S.Nonempty ∧ ∀ v ∈ S,
      8 ≤ (S.filter (G.Adj v)).card ∧
      20 ≤ ∑ u ∈ S.filter (G.Adj v), ((S.filter (G.Adj v)).filter (G.Adj u)).card) →
    (∀ C : Finset (Fin 73),
      (∀ u v, G.Adj u v → (¬ ∃ z, G.Adj z u ∧ G.Adj z v) → u ∈ C ∨ v ∈ C) →
      73 - 66 ≤ C.card) →
    (∃ u v, G.Adj u v ∧ 4 ≤ (univ.filter fun w => G.Adj u w ∧ G.Adj v w).card) →
    (13 ≤ Erdos151.H 64 → ∀ u v, G.Adj u v →
      (univ.filter fun w => G.Adj u w ∧ G.Adj v w).card + 9 ≤ (univ.filter (G.Adj u)).card) →
    (¬ ∃ c : Fin 73 → Fin 73 → Bool, (∀ x y, c x y = c y x) ∧
      ∀ x y z, G.Adj x y → G.Adj x z → G.Adj y z →
        ∀ b, ¬ (c x y = b ∧ c x z = b ∧ c y z = b)) →
    G.cliqueTransversalNumber ≤ 59

theorem main : H1 → H2 → OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R3_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro hsplit hres n G h4 hH hn hdeg hblock hcore hcov
  subst n
  by_cases color : ∃ c : Fin 73 → Fin 73 → Bool, (∀ x y, c x y = c y x) ∧
      ∀ x y z, G.Adj x y → G.Adj x z → G.Adj y z →
        ∀ b, ¬ (c x y = b ∧ c x z = b ∧ c y z = b)
  · obtain ⟨c, hs, hc⟩ := color
    exact transversal_of_edge_coloring G c hs hc
  have many : ∃ u v, G.Adj u v ∧ 4 ≤ (univ.filter fun w => G.Adj u w ∧ G.Adj v w).card := by
    by_contra! hfew
    exact color (hsplit G h4 fun u v huv => Nat.le_of_lt_succ (hfew u v huv))
  obtain ⟨u, v, huv, hp⟩ := many
  have h63 : Erdos151.H 63 ≤ 12 := by
    apply page_bound hH hblock huv (b := 10) (by decide)
    have := hdeg u
    omega
  have h72 : Erdos151.H 72 ≤ 13 := by
    have h := hblock ∅ {u} (singleton_nonempty _) (by simp) (empty_subset _)
      (by simp)
    rw [card_empty, card_singleton, hH] at h
    change 0 + Erdos151.H 72 < 14 at h
    omega
  have sharp : 13 ≤ Erdos151.H 64 → ∀ u v, G.Adj u v →
      (univ.filter fun w => G.Adj u w ∧ G.Adj v w).card + 9 ≤ (univ.filter (G.Adj u)).card := by
    intro h64 a b hab
    by_contra! hbad
    have h := page_bound hH hblock hab (b := 9) (by decide) (by omega)
    change Erdos151.H 64 ≤ 12 at h
    omega
  rw [hH]
  exact hres hH h72 h63 G h4 hdeg hblock hcore hcov ⟨u, v, huv, hp⟩ sharp color

end OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R3_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
