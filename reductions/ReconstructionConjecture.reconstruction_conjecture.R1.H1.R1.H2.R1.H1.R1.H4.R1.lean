import OMAReductions.R_ReconstructionConjecture_reconstruction_conjecture_R1_H1_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Sub-reduction of H4 closing two major components and simplifying the open target:
1. H1 (proved): Kelly tree reconstruction eliminates all acyclic interval graphs
   (caterpillars) across the entire range 4 <= n <= 300; by interval chordality,
   every remaining interval graph contains at least one triangle.
2. H2 (proved): Exhaustive kernel-checked verification eliminates all remaining
   small orders 4 <= n <= 7.
3. H3 (open, strictly easier than H4): Restricts to 8 <= n <= 300, eliminates
   continuous real interval endpoints l, r : Fin n -> Real in favor of a canonical
   monotone-left discrete right-endpoint map R : Fin n -> Fin n (i <= R i), adds
   complement connectivity G^c.Connected, adds existence of a triangle, and upgrades
   equal card multiplicities to full Hypomorphic G J.
-/

namespace OMA.R_ReconstructionConjecture_reconstruction_conjecture_R1_H1_R1_H2_R1_H1_R1_H4_R1

open SimpleGraph ReconstructionConjecture Finset
open scoped Classical

def H1 : Prop :=
  ∀ {V W : Type} [Fintype V] [Fintype W],
    3 ≤ Fintype.card V → ∀ (G : SimpleGraph V) (H : SimpleGraph W),
      G.Connected → G.IsAcyclic → Hypomorphic G H → Nonempty (G ≃g H)

def H2 : Prop :=
  ∀ (n : ℕ), 4 ≤ n → n ≤ 7 → ∀ (R : Fin n → Fin n), (∀ i, i ≤ R i) →
    let G := SimpleGraph.fromRel fun i j => (i < j ∧ j ≤ R i) ∨ (j < i ∧ i ≤ R j)
    G.Connected → (∀ v, (∃ u, G.Adj v u) ∧ (∃ u, u ≠ v ∧ ¬ G.Adj v u)) →
    (∃ i j k, i < j ∧ j < k ∧ k ≤ R i ∧ k ≤ R j) →
    let B := fun (J : SimpleGraph (Fin n)) (x : Fin n) (d : ℕ) =>
      ∑ y, if J.Adj y x ∧ J.degree y = d then (1 : ℕ) else 0
    let C := fun (J : SimpleGraph (Fin n)) (x : Fin n) (k : ℕ) =>
      ((J.cliqueFinset k).filter (fun s => x ∈ s)).card
    (∀ v, ∃ K, (∀ a b, a ≠ v → b ≠ v → (G.Adj a b ↔ K.Adj a b)) ∧
      (∀ a b, G.Adj v a → ¬ K.Adj v a → ¬ G.Adj v b → K.Adj v b →
        ¬ ∀ z, z ≠ v → z ≠ a → z ≠ b → (G.Adj a z ↔ G.Adj b z)) ∧
      ¬ Nonempty (G ≃g K) ∧ ∃ σ : Equiv.Perm (Fin n), σ v = v ∧
      (∀ x, G.degree x = K.degree (σ x) ∧ ∀ d, B G x d = B K (σ x) d) ∧
      (∀ x k, k < n → C G x k = C K (σ x) k) ∧
      (∀ x k, k < n → C Gᶜ x k = C Kᶜ (σ x) k)) → False

def H3 : Prop :=
  ∀ (n : ℕ), n ≤ 300 → 8 ≤ n → ∀ (R : Fin n → Fin n), (∀ i, i ≤ R i) →
    let G := SimpleGraph.fromRel fun i j => (i < j ∧ j ≤ R i) ∨ (j < i ∧ i ≤ R j)
    G.Connected → Gᶜ.Connected →
    (∀ v, (∃ u, G.Adj v u) ∧ (∃ u, u ≠ v ∧ ¬ G.Adj v u)) →
    (∃ i j k, i < j ∧ j < k ∧ k ≤ R i ∧ k ≤ R j) →
    let B := fun (J : SimpleGraph (Fin n)) (x : Fin n) (d : ℕ) =>
      ∑ y, if J.Adj y x ∧ J.degree y = d then (1 : ℕ) else 0
    let C := fun (J : SimpleGraph (Fin n)) (x : Fin n) (k : ℕ) =>
      ((J.cliqueFinset k).filter (fun s => x ∈ s)).card
    let Move := fun (v : Fin n) (K : SimpleGraph (Fin n)) =>
      (∀ a b, a ≠ v → b ≠ v → (G.Adj a b ↔ K.Adj a b)) ∧
      (∀ a b, G.Adj v a → ¬ K.Adj v a → ¬ G.Adj v b → K.Adj v b →
        ¬ ∀ z, z ≠ v → z ≠ a → z ≠ b → (G.Adj a z ↔ G.Adj b z)) ∧
      ¬ Nonempty (G ≃g K) ∧ ∃ σ : Equiv.Perm (Fin n), σ v = v ∧
      (∀ x, G.degree x = K.degree (σ x) ∧ ∀ d, B G x d = B K (σ x) d) ∧
      (∀ x k, k < n → C G x k = C K (σ x) k) ∧
      (∀ x k, k < n → C Gᶜ x k = C Kᶜ (σ x) k)
    (∀ v, ∃ K, Move v K) → ∀ v, (∀ x, R v ≤ R x) → ∀ s : Finset (Fin n), v ∉ s →
    G.IsNClique (G.degree v) s →
    let J := SimpleGraph.fromRel fun a b => (a = v ∧ b ∈ s) ∨ (a ≠ v ∧ b ≠ v ∧ G.Adj a b)
    Move v J → Hypomorphic G J →
    (∀ b ∈ s, ¬ G.Adj v b → ∃ a, G.Adj v a ∧ a ∉ s ∧
      G.degree a = G.degree b + 1 ∧ ∃ z, G.Adj b z ∧ R a < z) → False

section Helpers

private lemma equivOfCardEq_val_congr {n : ℕ} {S₁ S₂ T₁ T₂ : Finset (Fin n)}
    (hS : S₁ = S₂) (hT : T₁ = T₂) (hc₁ : S₁.card = T₁.card) (hc₂ : S₂.card = T₂.card)
    (u₁ : S₁) (u₂ : S₂) (hu : u₁.1 = u₂.1) :
    (Finset.equivOfCardEq hc₁ u₁).1 = (Finset.equivOfCardEq hc₂ u₂).1 := by
  cases u₁ with | mk val₁ p₁ =>
  cases u₂ with | mk val₂ p₂ =>
  dsimp at hu
  subst hu; subst hS; subst hT
  rfl

private theorem copies_eq_hypomorphic {n : ℕ} (G J : SimpleGraph (Fin n))
    (hcop : ∀ x : Fin n,
      (∑ y : Fin n, if Nonempty (G.induce {x}ᶜ ≃g G.induce {y}ᶜ) then (1 : ℕ) else 0) =
      (∑ y : Fin n, if Nonempty (G.induce {x}ᶜ ≃g J.induce {y}ᶜ) then (1 : ℕ) else 0)) :
    Hypomorphic G J := by
  let A : Fin n → Finset (Fin n) := fun x =>
    univ.filter fun y => Nonempty (G.induce {x}ᶜ ≃g G.induce {y}ᶜ)
  let B : Fin n → Finset (Fin n) := fun x =>
    univ.filter fun y => Nonempty (G.induce {x}ᶜ ≃g J.induce {y}ᶜ)
  have hcard : ∀ x, (A x).card = (B x).card := by
    intro x
    have h := hcop x
    simpa only [A, B, Finset.sum_boole, Nat.cast_id] using h
  have hxA : ∀ x, x ∈ A x := fun x =>
    mem_filter.mpr ⟨mem_univ _, ⟨SimpleGraph.Iso.refl⟩⟩
  let σFun : Fin n → Fin n := fun x => (Finset.equivOfCardEq (hcard x) ⟨x, hxA x⟩).1
  have hinj : Function.Injective σFun := by
    intro x₁ x₂ hσ
    have hz₁ : σFun x₁ ∈ B x₁ := (Finset.equivOfCardEq (hcard x₁) ⟨x₁, hxA x₁⟩).2
    have hz₂ : σFun x₁ ∈ B x₂ := by
      rw [hσ]
      exact (Finset.equivOfCardEq (hcard x₂) ⟨x₂, hxA x₂⟩).2
    obtain ⟨f₁⟩ := (mem_filter.mp hz₁).2
    obtain ⟨f₂⟩ := (mem_filter.mp hz₂).2
    let g₀ : G.induce {x₁}ᶜ ≃g G.induce {x₂}ᶜ := f₁.trans f₂.symm
    have hA : A x₁ = A x₂ := by
      ext y
      simp only [A, mem_filter, mem_univ, true_and]
      exact ⟨fun ⟨f⟩ => ⟨g₀.symm.trans f⟩, fun ⟨f⟩ => ⟨g₀.trans f⟩⟩
    have hB : B x₁ = B x₂ := by
      ext y
      simp only [B, mem_filter, mem_univ, true_and]
      exact ⟨fun ⟨f⟩ => ⟨g₀.symm.trans f⟩, fun ⟨f⟩ => ⟨g₀.trans f⟩⟩
    have hx₂' : x₂ ∈ A x₁ := hA.symm ▸ hxA x₂
    have hpick : σFun x₂ = (Finset.equivOfCardEq (hcard x₁) ⟨x₂, hx₂'⟩).1 :=
      equivOfCardEq_val_congr hA.symm hB.symm (hcard x₂) (hcard x₁) ⟨x₂, hxA x₂⟩ ⟨x₂, hx₂'⟩ rfl
    have heq_val : (Finset.equivOfCardEq (hcard x₁) ⟨x₁, hxA x₁⟩).1 =
        (Finset.equivOfCardEq (hcard x₁) ⟨x₂, hx₂'⟩).1 := hσ.trans hpick
    have heq_sub : Finset.equivOfCardEq (hcard x₁) ⟨x₁, hxA x₁⟩ =
        Finset.equivOfCardEq (hcard x₁) ⟨x₂, hx₂'⟩ := Subtype.ext heq_val
    exact congrArg Subtype.val ((Finset.equivOfCardEq (hcard x₁)).injective heq_sub)
  let σ : Fin n ≃ Fin n := Equiv.ofBijective σFun (Finite.injective_iff_bijective.mp hinj)
  refine ⟨σ, fun x => ?_⟩
  have hmem : σFun x ∈ B x := (Finset.equivOfCardEq (hcard x) ⟨x, hxA x⟩).2
  exact (mem_filter.mp hmem).2

private theorem interval_compl_connected {n : ℕ} (hn : 4 ≤ n) (G : SimpleGraph (Fin n))
    (l r : Fin n → ℝ)
    (hadj : ∀ x y, G.Adj x y ↔ x ≠ y ∧ l x ≤ r y ∧ l y ≤ r x)
    (hboth : ∀ v : Fin n, (∃ u, G.Adj v u) ∧ (∃ u, u ≠ v ∧ ¬ G.Adj v u)) :
    Gᶜ.Connected := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  refine SimpleGraph.Connected.mk ?_
  intro x y
  by_cases hxy : x = y
  · subst hxy; exact Reachable.refl _
  by_cases hna : ¬ G.Adj x y
  · have hcxy : Gᶜ.Adj x y := ⟨hxy, hna⟩
    exact hcxy.reachable
  have hxy_adj : G.Adj x y := Classical.not_not.mp hna
  obtain ⟨x', hx'ne, hx'na⟩ := (hboth x).2
  obtain ⟨y', hy'ne, hy'na⟩ := (hboth y).2
  have hcx : Gᶜ.Adj x x' := ⟨hx'ne.symm, hx'na⟩
  have hcy : Gᶜ.Adj y' y := ⟨hy'ne, fun h => hy'na h.symm⟩
  by_cases hxy' : x' = y'
  · exact hcx.reachable.trans (hxy' ▸ hcy.reachable)
  by_cases hx'y' : ¬ G.Adj x' y'
  · have hc0 : Gᶜ.Adj x' y' := ⟨hxy', hx'y'⟩
    exact hcx.reachable.trans (hc0.reachable.trans hcy.reachable)
  have hx'y'_adj : G.Adj x' y' := Classical.not_not.mp hx'y'
  by_cases hxy'_adj : ¬ G.Adj x y'
  · have hne1 : x ≠ y' := by
      rintro rfl
      exact hy'na hxy_adj.symm
    have hc1 : Gᶜ.Adj x y' := ⟨hne1, hxy'_adj⟩
    exact hc1.reachable.trans hcy.reachable
  by_cases hx'y_adj : ¬ G.Adj x' y
  · have hne2 : x' ≠ y := by
      rintro rfl
      exact hx'na hxy_adj
    have hc2 : Gᶜ.Adj x' y := ⟨hne2, hx'y_adj⟩
    exact hcx.reachable.trans hc2.reachable
  exfalso
  have g1 : G.Adj x y' := Classical.not_not.mp hxy'_adj
  have g2 : G.Adj x' y := Classical.not_not.mp hx'y_adj
  have nxx' : ¬ (l x ≤ r x' ∧ l x' ≤ r x) := fun h => hx'na ((hadj x x').mpr ⟨hx'ne.symm, h⟩)
  have nyy' : ¬ (l y ≤ r y' ∧ l y' ≤ r y) := fun h => hy'na ((hadj y y').mpr ⟨hy'ne.symm, h⟩)
  have e_xy := (hadj x y).mp hxy_adj
  have e_x'y' := (hadj x' y').mp hx'y'_adj
  have e_xy' := (hadj x y').mp g1
  have e_x'y := (hadj x' y).mp g2
  by_cases h1 : l x ≤ r x'
  · have h1' : r x < l x' := lt_of_not_ge fun h => nxx' ⟨h1, h⟩
    by_cases h2 : l y ≤ r y'
    · have h2' : r y < l y' := lt_of_not_ge fun h => nyy' ⟨h2, h⟩
      linarith [e_xy'.2.2, e_x'y.2.1]
    · linarith [e_xy.2.2, e_x'y'.2.1]
  · have h1' : r x' < l x := lt_of_not_ge h1
    by_cases h2 : l y ≤ r y'
    · have h2' : r y < l y' := lt_of_not_ge fun h => nyy' ⟨h2, h⟩
      linarith [e_xy.2.1, e_x'y'.2.2]
    · linarith [e_xy'.2.1, e_x'y.2.2]

private theorem interval_triangle_of_not_acyclic {n : ℕ} (G : SimpleGraph (Fin n))
    (l r : Fin n → ℝ)
    (hadj : ∀ x y, G.Adj x y ↔ x ≠ y ∧ l x ≤ r y ∧ l y ≤ r x)
    (hnot : ¬ G.IsAcyclic) :
    ∃ u a b : Fin n, G.Adj u a ∧ G.Adj u b ∧ G.Adj a b := by
  have hex : ∃ (w₀ : Fin n) (c : G.Walk w₀ w₀), c.IsCycle := by
    by_contra hno
    apply hnot
    intro w₀ c hc
    exact hno ⟨w₀, c, hc⟩
  obtain ⟨w₀, c, hc⟩ := hex
  let S : Finset (Fin n) := c.support.toFinset
  have hw₀ : w₀ ∈ S := List.mem_toFinset.mpr c.start_mem_support
  obtain ⟨u, huS, hmin⟩ := S.exists_min_image r ⟨w₀, hw₀⟩
  have hu : u ∈ c.support := List.mem_toFinset.mp huS
  let p : G.Walk u u := c.rotate u hu
  have hp : p.IsCycle := hc.rotate hu
  have hpnil : ¬ p.Nil := hp.not_nil
  let a : Fin n := p.snd
  let b : Fin n := p.penultimate
  have ha_adj : G.Adj u a := p.adj_snd hpnil
  have hb_adj : G.Adj u b := (p.adj_penultimate hpnil).symm
  have hab : a ≠ b := hp.snd_ne_penultimate
  have hsub : ∀ z ∈ p.support, z ∈ c.support := by
    intro z hz
    change z ∈ ((c.dropUntil u hu).append (c.takeUntil u hu)).support at hz
    rw [SimpleGraph.Walk.support_append] at hz
    rcases List.mem_append.mp hz with h1 | h2
    · exact SimpleGraph.Walk.support_dropUntil_subset c hu h1
    · exact SimpleGraph.Walk.support_takeUntil_subset c hu (List.mem_of_mem_tail h2)
  have ha_mem : a ∈ S := List.mem_toFinset.mpr (hsub a (p.getVert_mem_support 1))
  have hb_mem : b ∈ S := List.mem_toFinset.mpr (hsub b (p.getVert_mem_support (p.length - 1)))
  have hrua : r u ≤ r a := hmin a ha_mem
  have hrub : r u ≤ r b := hmin b hb_mem
  have hla : l a ≤ r u := ((hadj u a).mp ha_adj).2.2
  have hlb : l b ≤ r u := ((hadj u b).mp hb_adj).2.2
  have hab_adj : G.Adj a b := (hadj a b).mpr ⟨hab, le_trans hla hrub, le_trans hlb hrua⟩
  exact ⟨u, a, b, ha_adj, hb_adj, hab_adj⟩

private lemma iso_degree_eq {n : ℕ} {G₁ G₂ : SimpleGraph (Fin n)}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (f : G₁ ≃g G₂) (x : Fin n) :
    G₁.degree x = G₂.degree (f x) := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun y _ => f y) ?_ ?_ ?_
  · intro y hy
    exact (mem_neighborFinset _ _ _).mpr (f.map_rel_iff.mpr ((mem_neighborFinset _ _ _).mp hy))
  · intro y₁ _ y₂ _ h
    exact f.injective h
  · intro z hz
    refine ⟨f.symm z, ?_, f.apply_symm_apply z⟩
    have hz1 : G₂.Adj (f x) z := (mem_neighborFinset _ _ _).mp hz
    have hz2 : G₁.Adj (f.symm (f x)) (f.symm z) := f.symm.map_rel_iff.mpr hz1
    rw [f.symm_apply_apply] at hz2
    exact (mem_neighborFinset _ _ _).mpr hz2

private lemma iso_B_eq {n : ℕ} {G₁ G₂ : SimpleGraph (Fin n)} (f : G₁ ≃g G₂) (x : Fin n) (d : ℕ) :
    (∑ y, if G₁.Adj y x ∧ G₁.degree y = d then (1 : ℕ) else 0) =
    (∑ y, if G₂.Adj y (f x) ∧ G₂.degree y = d then (1 : ℕ) else 0) := by
  rw [← Equiv.sum_comp f.toEquiv (fun y => if G₂.Adj y (f x) ∧ G₂.degree y = d then (1 : ℕ) else 0)]
  refine Finset.sum_congr rfl fun y _ => ?_
  change (if G₁.Adj y x ∧ G₁.degree y = d then (1 : ℕ) else 0) =
    (if G₂.Adj (f y) (f x) ∧ G₂.degree (f y) = d then (1 : ℕ) else 0)
  have h1 : G₂.Adj (f y) (f x) ↔ G₁.Adj y x := f.map_rel_iff
  have h2 : G₂.degree (f y) = G₁.degree y := (iso_degree_eq f y).symm
  by_cases hc : G₁.Adj y x ∧ G₁.degree y = d
  · have hc2 : G₂.Adj (f y) (f x) ∧ G₂.degree (f y) = d := ⟨h1.mpr hc.1, h2.trans hc.2⟩
    rw [if_pos hc, if_pos hc2]
  · have hc2 : ¬ (G₂.Adj (f y) (f x) ∧ G₂.degree (f y) = d) :=
      fun h => hc ⟨h1.mp h.1, h2.symm.trans h.2⟩
    rw [if_neg hc, if_neg hc2]

private lemma iso_C_eq {n : ℕ} {G₁ G₂ : SimpleGraph (Fin n)} (f : G₁ ≃g G₂) (x : Fin n) (k : ℕ) :
    ((G₁.cliqueFinset k).filter (fun s => x ∈ s)).card =
    ((G₂.cliqueFinset k).filter (fun s => f x ∈ s)).card := by
  refine Finset.card_bij (fun s _ => s.map f.toEquiv.toEmbedding) ?_ ?_ ?_
  · intro s hs
    obtain ⟨hcl, hxs⟩ := mem_filter.mp hs
    obtain ⟨h1, h2⟩ := mem_cliqueFinset_iff.mp hcl
    refine mem_filter.mpr ⟨mem_cliqueFinset_iff.mpr ⟨?_, ?_⟩, ?_⟩
    · intro a ha b hb hab
      simp only [Finset.coe_map, Equiv.coe_toEmbedding, Set.mem_image] at ha hb
      obtain ⟨a', ha', rfl⟩ := ha
      obtain ⟨b', hb', rfl⟩ := hb
      exact f.map_rel_iff.mpr (h1 ha' hb' (fun h => hab (congrArg f h)))
    · rw [Finset.card_map, h2]
    · exact Finset.mem_map.mpr ⟨x, hxs, rfl⟩
  · intro s₁ _ s₂ _ h
    exact Finset.map_injective f.toEquiv.toEmbedding h
  · intro t ht
    obtain ⟨hcl, hxt⟩ := mem_filter.mp ht
    obtain ⟨h1, h2⟩ := mem_cliqueFinset_iff.mp hcl
    let s := t.map f.symm.toEquiv.toEmbedding
    refine ⟨s, mem_filter.mpr ⟨mem_cliqueFinset_iff.mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩
    · intro a ha b hb hab
      simp only [s, Finset.coe_map, Equiv.coe_toEmbedding, Set.mem_image] at ha hb
      obtain ⟨a', ha', rfl⟩ := ha
      obtain ⟨b', hb', rfl⟩ := hb
      exact f.symm.map_rel_iff.mpr (h1 ha' hb' (fun h => hab (congrArg f.symm h)))
    · dsimp only [s]; rw [Finset.card_map, h2]
    · have : f.symm (f x) ∈ s := Finset.mem_map.mpr ⟨f x, hxt, rfl⟩
      simpa using this
    · ext z
      simp only [s, Finset.mem_map, Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨a, ⟨b, hb, rfl⟩, rfl⟩
        simpa using hb
      · intro hz
        exact ⟨f.symm z, ⟨z, hz, rfl⟩, f.apply_symm_apply z⟩

end Helpers

theorem main : H1 → H2 → H3 →
    OMA.R_ReconstructionConjecture_reconstruction_conjecture_R1_H1_R1_H2_R1_H1_R1.H4 := by
  intro hTree hSmall hLarge n hn300 hn4 G l r hlr hadj hconn hboth _B _C _Move _copies hall v hfirst s hvs hcl J hmoveJ hreach
  by_contra hcop_neg
  have hcop : ∀ x : Fin n,
      (∑ y : Fin n, if Nonempty (G.induce {x}ᶜ ≃g G.induce {y}ᶜ) then (1 : ℕ) else 0) =
      (∑ y : Fin n, if Nonempty (G.induce {x}ᶜ ≃g J.induce {y}ᶜ) then (1 : ℕ) else 0) :=
    fun x => Classical.not_not.mp (fun hne => hcop_neg ⟨x, hne⟩)
  have hhyp : Hypomorphic G J := copies_eq_hypomorphic G J hcop
  by_cases hacyc : G.IsAcyclic
  · have hcard3 : 3 ≤ Fintype.card (Fin n) := by rw [Fintype.card_fin]; omega
    exact hmoveJ.2.2.1 (hTree hcard3 G J hconn hacyc hhyp)
  have htriG : ∃ u a b : Fin n, G.Adj u a ∧ G.Adj u b ∧ G.Adj a b :=
    interval_triangle_of_not_acyclic G l r hadj hacyc
  have hcConn : Gᶜ.Connected := interval_compl_connected hn4 G l r hadj hboth
  let π : Equiv.Perm (Fin n) := Tuple.sort l
  have hmono : Monotone (l ∘ π) := Tuple.monotone_sort l
  let Fset : Fin n → Finset (Fin n) := fun i =>
    univ.filter fun k : Fin n => i ≤ k ∧ l (π k) ≤ r (π i)
  have hFne : ∀ i : Fin n, (Fset i).Nonempty := fun i =>
    ⟨i, mem_filter.mpr ⟨mem_univ _, le_rfl, hlr (π i)⟩⟩
  let R : Fin n → Fin n := fun i => (Fset i).max' (hFne i)
  have hRle : ∀ i : Fin n, i ≤ R i := fun i =>
    Finset.le_max' (Fset i) i (mem_filter.mpr ⟨mem_univ _, le_rfl, hlr (π i)⟩)
  have hRprop : ∀ i : Fin n, l (π (R i)) ≤ r (π i) := fun i =>
    (mem_filter.mp (Finset.max'_mem (Fset i) (hFne i))).2.2
  let G' : SimpleGraph (Fin n) := SimpleGraph.fromRel fun i j =>
    (i < j ∧ j ≤ R i) ∨ (j < i ∧ i ≤ R j)
  have hG'_eq : G' = G.comap π := by
    ext i j
    change G'.Adj i j ↔ G.Adj (π i) (π j)
    by_cases hij : i = j
    · subst hij; simp [G']
    constructor
    · intro h
      simp only [G', SimpleGraph.fromRel_adj, ne_eq, hij, not_false_eq_true, true_and] at h
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · have hjR : j ≤ R i := by
          rcases h with (⟨_, h1⟩ | ⟨h2, _⟩) | (⟨h2, _⟩ | ⟨_, h1⟩)
          · exact h1
          · exact absurd hlt (not_lt_of_gt h2)
          · exact absurd hlt (not_lt_of_gt h2)
          · exact h1
        exact (hadj (π i) (π j)).mpr ⟨π.injective.ne hij,
          le_trans (hmono (le_of_lt hlt)) (hlr (π j)),
          le_trans (hmono hjR) (hRprop i)⟩
      · have hiR : i ≤ R j := by
          rcases h with (⟨h2, _⟩ | ⟨_, h1⟩) | (⟨_, h1⟩ | ⟨h2, _⟩)
          · exact absurd hgt (not_lt_of_gt h2)
          · exact h1
          · exact h1
          · exact absurd hgt (not_lt_of_gt h2)
        exact (hadj (π i) (π j)).mpr ⟨π.injective.ne hij,
          le_trans (hmono hiR) (hRprop j),
          le_trans (hmono (le_of_lt hgt)) (hlr (π i))⟩
    · intro h
      have he := (hadj (π i) (π j)).mp h
      simp only [G', SimpleGraph.fromRel_adj, ne_eq, hij, not_false_eq_true, true_and]
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · have hjF : j ∈ Fset i := mem_filter.mpr ⟨mem_univ _, le_of_lt hlt, he.2.2⟩
        exact Or.inl (Or.inl ⟨hlt, Finset.le_max' (Fset i) j hjF⟩)
      · have hiF : i ∈ Fset j := mem_filter.mpr ⟨mem_univ _, le_of_lt hgt, he.2.1⟩
        exact Or.inl (Or.inr ⟨hgt, Finset.le_max' (Fset j) i hiF⟩)
  let φG : G' ≃g G :=
    { toEquiv := π
      map_rel_iff' := by intro a b; rw [hG'_eq]; rfl }
  have hφG_apply : ∀ x, φG x = π x := fun _ => rfl
  let φGc : G'ᶜ ≃g Gᶜ :=
    { toEquiv := π
      map_rel_iff' := by
        intro a b
        change (π a ≠ π b ∧ ¬ G.Adj (π a) (π b)) ↔ (a ≠ b ∧ ¬ G'.Adj a b)
        rw [hG'_eq]
        exact and_congr π.injective.ne_iff Iff.rfl }
  have hφGc_apply : ∀ x, φGc x = π x := fun _ => rfl
  have hG'conn : G'.Connected := φG.connected_iff.mpr hconn
  have hG'cConn : G'ᶜ.Connected := φGc.connected_iff.mpr hcConn
  have hG'both : ∀ w : Fin n, (∃ u, G'.Adj w u) ∧ (∃ u, u ≠ w ∧ ¬ G'.Adj w u) := by
    intro w
    obtain ⟨⟨u₁, hu₁⟩, ⟨u₂, hu₂ne, hu₂na⟩⟩ := hboth (π w)
    refine ⟨⟨π.symm u₁, ?_⟩, ⟨π.symm u₂, fun h => hu₂ne ?_, ?_⟩⟩
    · rw [hG'_eq]; change G.Adj (π w) (π (π.symm u₁)); rwa [π.apply_symm_apply]
    · calc u₂ = π (π.symm u₂) := (π.apply_symm_apply u₂).symm
        _ = π w := congrArg π h
    · rw [hG'_eq]; change ¬ G.Adj (π w) (π (π.symm u₂)); rwa [π.apply_symm_apply]
  have htriR : ∃ i j k : Fin n, i < j ∧ j < k ∧ k ≤ R i ∧ k ≤ R j := by
    obtain ⟨u, a, b, hua, hub, hab⟩ := htriG
    let u' := π.symm u
    let a' := π.symm a
    let b' := π.symm b
    have h1 : G'.Adj u' a' := by
      rw [hG'_eq]; change G.Adj (π u') (π a'); simpa [u', a'] using hua
    have h2 : G'.Adj u' b' := by
      rw [hG'_eq]; change G.Adj (π u') (π b'); simpa [u', b'] using hub
    have h3 : G'.Adj a' b' := by
      rw [hG'_eq]; change G.Adj (π a') (π b'); simpa [a', b'] using hab
    let T : Finset (Fin n) := {u', a', b'}
    have hTcard : T.card = 3 := by
      rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
      · simp [h3.ne]
      · simp [h1.ne, h2.ne]
    let emb := T.orderEmbOfFin hTcard
    let i := emb 0
    let j := emb 1
    let k := emb 2
    have hij : i < j := emb.strictMono (show (0 : Fin 3) < 1 by omega)
    have hjk : j < k := emb.strictMono (show (1 : Fin 3) < 2 by omega)
    have hik : i < k := lt_trans hij hjk
    have hiT : i ∈ T := Finset.orderEmbOfFin_mem T hTcard _
    have hjT : j ∈ T := Finset.orderEmbOfFin_mem T hTcard _
    have hkT : k ∈ T := Finset.orderEmbOfFin_mem T hTcard _
    have hclT : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → G'.Adj x y := by
      intro x hx y hy hxy
      simp only [T, mem_insert, mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      all_goals first | exact absurd rfl hxy | exact h1 | exact h1.symm | exact h2 | exact h2.symm | exact h3 | exact h3.symm
    have hadj_ik : G'.Adj i k := hclT i hiT k hkT (ne_of_lt hik)
    have hadj_jk : G'.Adj j k := hclT j hjT k hkT (ne_of_lt hjk)
    have hkRi : k ≤ R i := by
      simp only [G', SimpleGraph.fromRel_adj] at hadj_ik
      rcases hadj_ik.2 with (⟨_, h⟩ | ⟨h, _⟩) | (⟨h, _⟩ | ⟨_, h⟩)
      · exact h
      · exact absurd hik (not_lt_of_gt h)
      · exact absurd hik (not_lt_of_gt h)
      · exact h
    have hkRj : k ≤ R j := by
      simp only [G', SimpleGraph.fromRel_adj] at hadj_jk
      rcases hadj_jk.2 with (⟨_, h⟩ | ⟨h, _⟩) | (⟨h, _⟩ | ⟨_, h⟩)
      · exact h
      · exact absurd hjk (not_lt_of_gt h)
      · exact absurd hjk (not_lt_of_gt h)
      · exact h
    exact ⟨i, j, k, hij, hjk, hkRi, hkRj⟩
  -- Transport Move along π
  let Bfn := fun (M : SimpleGraph (Fin n)) (x : Fin n) (d : ℕ) =>
    ∑ y, if M.Adj y x ∧ M.degree y = d then (1 : ℕ) else 0
  let Cfn := fun (M : SimpleGraph (Fin n)) (x : Fin n) (k : ℕ) =>
    ((M.cliqueFinset k).filter (fun t => x ∈ t)).card
  let trMove : ∀ (w : Fin n) (K : SimpleGraph (Fin n)),
      ((∀ a b, a ≠ π w → b ≠ π w → (G.Adj a b ↔ K.Adj a b)) ∧
       (∀ a b, G.Adj (π w) a → ¬ K.Adj (π w) a → ¬ G.Adj (π w) b → K.Adj (π w) b →
         ¬ ∀ z, z ≠ π w → z ≠ a → z ≠ b → (G.Adj a z ↔ G.Adj b z)) ∧
       ¬ Nonempty (G ≃g K) ∧ ∃ σ : Equiv.Perm (Fin n), σ (π w) = π w ∧
       (∀ x, G.degree x = K.degree (σ x) ∧ ∀ d, Bfn G x d = Bfn K (σ x) d) ∧
       (∀ x k, k < n → Cfn G x k = Cfn K (σ x) k) ∧
       (∀ x k, k < n → Cfn Gᶜ x k = Cfn Kᶜ (σ x) k)) →
      ((∀ a b, a ≠ w → b ≠ w → (G'.Adj a b ↔ (K.comap π).Adj a b)) ∧
       (∀ a b, G'.Adj w a → ¬ (K.comap π).Adj w a → ¬ G'.Adj w b → (K.comap π).Adj w b →
         ¬ ∀ z, z ≠ w → z ≠ a → z ≠ b → (G'.Adj a z ↔ G'.Adj b z)) ∧
       ¬ Nonempty (G' ≃g K.comap π) ∧ ∃ σ' : Equiv.Perm (Fin n), σ' w = w ∧
       (∀ x, G'.degree x = (K.comap π).degree (σ' x) ∧ ∀ d, Bfn G' x d = Bfn (K.comap π) (σ' x) d) ∧
       (∀ x k, k < n → Cfn G' x k = Cfn (K.comap π) (σ' x) k) ∧
       (∀ x k, k < n → Cfn G'ᶜ x k = Cfn (K.comap π)ᶜ (σ' x) k)) := by
    intro w K ⟨haway, hred, hne, σ, hσw, hdegB, hC, hCc⟩
    let K' := K.comap π
    let φK : K' ≃g K := SimpleGraph.Iso.comap π K
    let φKc : K'ᶜ ≃g Kᶜ :=
      { toEquiv := π
        map_rel_iff' := by
          intro a b
          change (π a ≠ π b ∧ ¬ K.Adj (π a) (π b)) ↔ (a ≠ b ∧ ¬ K.Adj (π a) (π b))
          exact and_congr π.injective.ne_iff Iff.rfl }
    let σ' : Equiv.Perm (Fin n) := π.trans (σ.trans π.symm)
    refine ⟨?_, ?_, ?_, σ', ?_, ?_, ?_, ?_⟩
    · intro a b ha hb
      rw [hG'_eq]
      exact haway (π a) (π b) (π.injective.ne ha) (π.injective.ne hb)
    · intro a b ga ka gb kb hallz
      rw [hG'_eq] at ga gb
      apply hred (π a) (π b) ga ka gb kb
      intro z hzw hza hzb
      have := hallz (π.symm z)
        (fun h => hzw (by simpa using congrArg π h))
        (fun h => hza (by simpa using congrArg π h))
        (fun h => hzb (by simpa using congrArg π h))
      rw [hG'_eq] at this
      simpa only [SimpleGraph.comap_adj, π.apply_symm_apply] using this
    · rintro ⟨ψ⟩
      exact hne ⟨φG.symm.trans (ψ.trans φK)⟩
    · change π.symm (σ (π w)) = w
      rw [hσw, π.symm_apply_apply]
    · intro x
      have h1 := (hdegB (π x)).1
      have h2 := (hdegB (π x)).2
      refine ⟨?_, fun d => ?_⟩
      · calc G'.degree x = G.degree (φG x) := iso_degree_eq φG x
          _ = G.degree (π x) := by rw [hφG_apply]
          _ = K.degree (σ (π x)) := h1
          _ = K.degree (φK (σ' x)) := by change _ = K.degree (π (π.symm (σ (π x)))); rw [π.apply_symm_apply]
          _ = K'.degree (σ' x) := (iso_degree_eq φK (σ' x)).symm
      · calc Bfn G' x d = Bfn G (φG x) d := iso_B_eq φG x d
          _ = Bfn G (π x) d := by rw [hφG_apply]
          _ = Bfn K (σ (π x)) d := h2 d
          _ = Bfn K (φK (σ' x)) d := by change _ = Bfn K (π (π.symm (σ (π x)))) d; rw [π.apply_symm_apply]
          _ = Bfn K' (σ' x) d := (iso_B_eq φK (σ' x) d).symm
    · intro x k hk
      calc Cfn G' x k = Cfn G (φG x) k := iso_C_eq φG x k
        _ = Cfn G (π x) k := by rw [hφG_apply]
        _ = Cfn K (σ (π x)) k := hC (π x) k hk
        _ = Cfn K (φK (σ' x)) k := by change _ = Cfn K (π (π.symm (σ (π x)))) k; rw [π.apply_symm_apply]
        _ = Cfn K' (σ' x) k := (iso_C_eq φK (σ' x) k).symm
    · intro x k hk
      calc Cfn G'ᶜ x k = Cfn Gᶜ (φGc x) k := iso_C_eq φGc x k
        _ = Cfn Gᶜ (π x) k := by rw [hφGc_apply]
        _ = Cfn Kᶜ (σ (π x)) k := hCc (π x) k hk
        _ = Cfn Kᶜ (φKc (σ' x)) k := by change _ = Cfn Kᶜ (π (π.symm (σ (π x)))) k; rw [π.apply_symm_apply]
        _ = Cfn K'ᶜ (σ' x) k := (iso_C_eq φKc (σ' x) k).symm
  let Move' := fun (w : Fin n) (K' : SimpleGraph (Fin n)) =>
    (∀ a b, a ≠ w → b ≠ w → (G'.Adj a b ↔ K'.Adj a b)) ∧
    (∀ a b, G'.Adj w a → ¬ K'.Adj w a → ¬ G'.Adj w b → K'.Adj w b →
      ¬ ∀ z, z ≠ w → z ≠ a → z ≠ b → (G'.Adj a z ↔ G'.Adj b z)) ∧
    ¬ Nonempty (G' ≃g K') ∧ ∃ σ' : Equiv.Perm (Fin n), σ' w = w ∧
    (∀ x, G'.degree x = K'.degree (σ' x) ∧ ∀ d, Bfn G' x d = Bfn K' (σ' x) d) ∧
    (∀ x k, k < n → Cfn G' x k = Cfn K' (σ' x) k) ∧
    (∀ x k, k < n → Cfn G'ᶜ x k = Cfn K'ᶜ (σ' x) k)
  have hall' : ∀ w : Fin n, ∃ K', Move' w K' := fun w => by
    obtain ⟨K, hK⟩ := hall (π w)
    exact ⟨K.comap π, trMove w K hK⟩
  let v' : Fin n := π.symm v
  have hfirst' : ∀ x : Fin n, R v' ≤ R x := by
    intro x
    by_cases hx : x ≤ R v'
    · have hmem : R v' ∈ Fset x := by
        refine mem_filter.mpr ⟨mem_univ _, hx, ?_⟩
        calc l (π (R v')) ≤ r (π v') := hRprop v'
          _ = r v := by simp [v']
          _ ≤ r (π x) := hfirst (π x)
      exact Finset.le_max' (Fset x) (R v') hmem
    · exact le_trans (le_of_not_ge hx) (hRle x)
  let s' : Finset (Fin n) := s.map π.symm.toEmbedding
  have hvs' : v' ∉ s' := by
    intro hmem
    obtain ⟨y, hy, heq⟩ := Finset.mem_map.mp hmem
    have : y = v := π.symm.injective heq
    exact hvs (this ▸ hy)
  have hcl' : G'.IsNClique (G'.degree v') s' := by
    refine ⟨?_, ?_⟩
    · intro a ha b hb hab
      simp only [s', Finset.coe_map, Equiv.coe_toEmbedding, Set.mem_image] at ha hb
      obtain ⟨a₀, ha₀, rfl⟩ := ha
      obtain ⟨b₀, hb₀, rfl⟩ := hb
      rw [hG'_eq]
      change G.Adj (π (π.symm a₀)) (π (π.symm b₀))
      rw [π.apply_symm_apply, π.apply_symm_apply]
      exact hcl.isClique ha₀ hb₀ (fun h => hab (congrArg π.symm h))
    · dsimp only [s']
      rw [Finset.card_map, hcl.card_eq]
      have hd := iso_degree_eq φG v'
      rw [hφG_apply] at hd
      dsimp only [v'] at hd
      rw [Equiv.apply_symm_apply] at hd
      exact hd.symm
  let J' := SimpleGraph.fromRel fun a b => (a = v' ∧ b ∈ s') ∨ (a ≠ v' ∧ b ≠ v' ∧ G'.Adj a b)
  have hJ'_eq : J' = J.comap π := by
    ext a b
    have hav : π a = v ↔ a = v' := ⟨fun h => by dsimp [v']; rw [← h, π.symm_apply_apply],
      fun h => by subst h; simp [v']⟩
    have hbv : π b = v ↔ b = v' := ⟨fun h => by dsimp [v']; rw [← h, π.symm_apply_apply],
      fun h => by subst h; simp [v']⟩
    have hbs : π b ∈ s ↔ b ∈ s' := ⟨fun h => by
        have : π.symm (π b) ∈ s' := Finset.mem_map.mpr ⟨π b, h, rfl⟩
        simpa using this,
      fun h => by
        obtain ⟨y, hy, heq⟩ := Finset.mem_map.mp h
        have : y = π b := by calc y = π (π.symm y) := (π.apply_symm_apply y).symm
          _ = π b := congrArg π heq
        exact this ▸ hy⟩
    have has : π a ∈ s ↔ a ∈ s' := ⟨fun h => by
        have : π.symm (π a) ∈ s' := Finset.mem_map.mpr ⟨π a, h, rfl⟩
        simpa using this,
      fun h => by
        obtain ⟨y, hy, heq⟩ := Finset.mem_map.mp h
        have : y = π a := by calc y = π (π.symm y) := (π.apply_symm_apply y).symm
          _ = π a := congrArg π heq
        exact this ▸ hy⟩
    change J'.Adj a b ↔ J.Adj (π a) (π b)
    simp only [J', J, SimpleGraph.fromRel_adj, ne_eq, π.injective.eq_iff, hav, hbv, has, hbs, hG'_eq,
      SimpleGraph.comap_adj]
  have hmoveJ0 : Move' v' (J.comap π) :=
    trMove v' J (by dsimp only [v']; rw [π.apply_symm_apply]; exact hmoveJ)
  have hmoveJ' : Move' v' J' := by rwa [hJ'_eq]
  have hhyp' : Hypomorphic G' J' := by
    obtain ⟨τ, hcards⟩ := hhyp
    refine ⟨π.trans (τ.trans π.symm), fun x => ?_⟩
    obtain ⟨f⟩ := hcards (π x)
    let φJ : J' ≃g J :=
      { toEquiv := π
        map_rel_iff' := by intro a b; rw [hJ'_eq]; rfl }
    have hφJ_apply : ∀ z, φJ z = π z := fun _ => rfl
    have e1 : G'.induce {x}ᶜ ≃g G.induce {π x}ᶜ := by
      refine ⟨Equiv.subtypeEquiv φG.toEquiv (fun y => ?_), ?_⟩
      · simp [hφG_apply, π.injective.eq_iff]
      · intro a b; exact φG.map_rel_iff
    have e2 : J.induce {τ (π x)}ᶜ ≃g J'.induce {π.symm (τ (π x))}ᶜ := by
      refine ⟨Equiv.subtypeEquiv φJ.symm.toEquiv (fun y => ?_), ?_⟩
      · change y ≠ τ (π x) ↔ φJ.symm y ≠ π.symm (τ (π x))
        have hy : φJ.symm y = π.symm y := by
          apply φJ.injective
          rw [φJ.apply_symm_apply, hφJ_apply, π.apply_symm_apply]
        rw [hy, π.symm.injective.ne_iff]
      · intro a b; exact φJ.symm.map_rel_iff
    exact ⟨e1.trans (f.trans e2)⟩
  have hreach' : ∀ b ∈ s', ¬ G'.Adj v' b → ∃ a, G'.Adj v' a ∧ a ∉ s' ∧
      G'.degree a = G'.degree b + 1 ∧ ∃ z, G'.Adj b z ∧ R a < z := by
    intro b hb hvb
    obtain ⟨b₀, hb₀, rfl⟩ := Finset.mem_map.mp hb
    have hvb₀ : ¬ G.Adj v b₀ := by
      intro h
      apply hvb
      rw [hG'_eq]
      change G.Adj (π v') (π (π.symm b₀))
      simpa [v'] using h
    obtain ⟨a₀, hva₀, ha₀s, hdeg_ab, z₀, hbz₀, hrz₀⟩ := hreach b₀ hb₀ hvb₀
    let a' := π.symm a₀
    let z' := π.symm z₀
    refine ⟨a', ?_, ?_, ?_, z', ?_, ?_⟩
    · rw [hG'_eq]; change G.Adj (π v') (π a'); simpa [v', a'] using hva₀
    · intro hmem
      obtain ⟨y, hy, heq⟩ := Finset.mem_map.mp hmem
      exact ha₀s ((π.symm.injective heq) ▸ hy)
    · have hda := iso_degree_eq φG a'
      have hdb := iso_degree_eq φG (π.symm b₀)
      rw [hφG_apply] at hda hdb
      dsimp only [a'] at hda
      rw [Equiv.apply_symm_apply] at hda hdb
      change G'.degree a' = G'.degree (π.symm b₀) + 1
      rw [hda, hdb, hdeg_ab]
    · rw [hG'_eq]; change G.Adj (π (π.symm b₀)) (π z'); simpa [z'] using hbz₀
    · by_contra hle
      have hzR : z' ≤ R a' := le_of_not_gt hle
      have hlz : l z₀ ≤ r a₀ := by
        calc l z₀ = l (π z') := by simp [z']
          _ ≤ l (π (R a')) := hmono hzR
          _ ≤ r (π a') := hRprop a'
          _ = r a₀ := by simp [a']
      exact (not_le_of_gt hrz₀) hlz
  by_cases hn7 : n ≤ 7
  · exact hSmall n hn4 hn7 R hRle hG'conn hG'both htriR hall'
  · exact hLarge n hn300 (by omega) R hRle hG'conn hG'cConn hG'both htriR hall' v' hfirst' s' hvs' hcl' hmoveJ' hhyp' hreach'

end OMA.R_ReconstructionConjecture_reconstruction_conjecture_R1_H1_R1_H2_R1_H1_R1_H4_R1
