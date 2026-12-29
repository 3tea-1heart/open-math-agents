import OMAReductions.R_maximal_ef1_allocation_three_agents_conflict_graphs_R2
import Mathlib

-- Credit: @thesky1231 with OpenAI Codex assistance.
-- SPDX-License-Identifier: Apache-2.0

/-!
# A cycle obstruction to maximal EF1 for common additive utilities

For any finite set of agents and any common nonnegative real utility,
a counterexample must contain an induced claw or an induced even cycle
of length at least six. One shore of that cycle stays strictly heavier
than the other after deletion of any one of its goods.

The potential in minimum_bins is minimized over partial allocations.
It ensures maximality and rules out improving a poor bundle if its
exchange partner would still be better off than the original poor
bundle. In a violating pair, isolate a minimal subset with positive
surplus over its neighbors and at most one point of contact with the
rest. Removing that point still leaves a positive subset, by swap_bound.
Minimality forces two distinct links back to the point. Claw-freeness
makes this structure close up into a single alternating cycle.
round_utility preserves strict comparisons and breaks ties in favor of
larger cardinality, so the strict cycle inequality survives rounding.

The target is the common-valuation branch of @Qwert-ly's reduction
https://github.com/lefttosolve2/open-math-agents/pull/374770 .
Compare @justinehler's leximin Kempe exchanges for degree at most two
https://github.com/lefttosolve2/open-math-agents/pull/376541 .
Here the ambient degree is unrestricted and allocations may be partial.
-/

namespace FairExchange
open Finset
open scoped Classical
variable {V : Type} [DecidableEq V]

/-- Select a subset of positive surplus that is isolated inside T.
If S was already isolated and has a positive surplus, some connected
part of S still has positive surplus. No graph library is needed here. -/
lemma isolated_piece (G : SimpleGraph V) (w : V → ℕ) (A T : Finset V)
    (N : Finset V → Finset V)
    (hn : ∀ S a, a ∈ N S ↔ a ∈ A ∧ ∃ b ∈ S, G.Adj b a)
    (ht : ∑ a ∈ N T, w a < ∑ b ∈ T, w b) :
    ∃ R : Finset V, R ⊆ T ∧ (∑ a ∈ N R, w a < ∑ b ∈ R, w b) ∧
      (∀ x ∈ R, ∀ y ∈ T, ∀ a ∈ A, G.Adj x a → G.Adj y a → y ∈ R) ∧
      ∀ U : Finset V, U ⊆ R → U.Nonempty → U ≠ R →
        ∃ x ∈ U, ∃ y ∈ R, y ∉ U ∧ ∃ a ∈ A, G.Adj x a ∧ G.Adj y a := by
  classical
  let ok (R : Finset V) := (∑ a ∈ N R, w a < ∑ b ∈ R, w b) ∧
    (∀ x ∈ R, ∀ y ∈ T, ∀ a ∈ A, G.Adj x a → G.Adj y a → y ∈ R)
  have ht' : T ∈ T.powerset.filter ok :=
    mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),ht,fun _ _ _ hy _ _ _ _ => hy⟩
  obtain ⟨R,hR,hm⟩ := exists_min_image _ Finset.card ⟨T,ht'⟩
  obtain ⟨hsub,hpos,hclose⟩ := mem_filter.mp hR
  have hr : R ⊆ T := mem_powerset.mp hsub
  refine ⟨R,hr,hpos,hclose,?_⟩
  intro U hu hne hlt
  by_contra! hnone
  let W := R \ U
  have hWU : W ⊆ R := sdiff_subset
  have cle (x) (hx : x ∈ U) (y) (hy : y ∈ T) (a) (ha : a ∈ A)
      (h₁ : G.Adj x a) (h₂ : G.Adj y a) : y ∈ U := by
    by_contra h
    exact hnone x hx y (hclose _ (hu hx) _ hy _ ha h₁ h₂) h a ha h₁ h₂
  have clo (x) (hx : x ∈ W) (y) (hy : y ∈ T) (a) (ha : a ∈ A)
      (h₁ : G.Adj x a) (h₂ : G.Adj y a) : y ∈ W := by
    obtain ⟨hx',hx''⟩ := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨hclose x hx' y hy a ha h₁ h₂,
      fun h => hx'' (cle y h x (hr hx') a ha h₂ h₁)⟩
  have split : R = U ∪ W := by
    ext x
    simp only [W,mem_sdiff,mem_union]
    by_cases h : x ∈ U
    · exact iff_of_true (hu h) (Or.inl h)
    · simp [h]
  have splitN : N R = N U ∪ N W := by
    ext a
    rw [hn,mem_union,hn,hn]
    conv_lhs => rw [split]
    simp only [mem_union]
    constructor
    · rintro ⟨ha,b,hb,he⟩
      exact hb.elim (fun h => Or.inl ⟨ha,b,h,he⟩) (fun h => Or.inr ⟨ha,b,h,he⟩)
    · rintro (⟨ha,b,hb,he⟩|⟨ha,b,hb,he⟩)
      · exact ⟨ha,b,Or.inl hb,he⟩
      · exact ⟨ha,b,Or.inr hb,he⟩
  have dis : Disjoint (N U) (N W) := by
    rw [disjoint_left]
    intro a ha hb
    obtain ⟨ha,x,hx,h1⟩ := (hn _ _).mp ha
    obtain ⟨_,y,hy,h2⟩ := (hn _ _).mp hb
    exact (mem_sdiff.mp hy).2 (cle x hx y (hr (hWU hy)) a ha h1 h2)
  have d : Disjoint U W := disjoint_sdiff
  have l₁ : U.card < R.card := card_lt_card ⟨hu,fun h => hlt (Subset.antisymm hu h)⟩
  have l₂ : W.card < R.card := by
    apply card_lt_card
    refine ⟨hWU,?_⟩
    intro h
    obtain ⟨a,ha⟩ := hne
    exact (mem_sdiff.mp (h (hu ha))).2 ha
  have h1 : ∑ b ∈ U, w b ≤ ∑ a ∈ N U, w a := by
    by_contra! h
    exact (not_le.mpr l₁) (hm U (mem_filter.mpr ⟨mem_powerset.mpr (hu.trans hr),h,cle⟩))
  have h2 : ∑ b ∈ W, w b ≤ ∑ a ∈ N W, w a := by
    by_contra! h
    exact (not_le.mpr l₂) (hm W (mem_filter.mpr ⟨mem_powerset.mpr (hWU.trans hr),h,clo⟩))
  rw [splitN,sum_union dis,split,sum_union d] at hpos
  omega

end FairExchange

namespace FairExchange
open Finset
open scoped Classical
variable {V : Type} [DecidableEq V]

/-- A positive piece whose only possible contact with the rest is through
one vertex has a smaller positive piece on removal of that vertex. This
forces two distinct return contacts to the deleted vertex. -/
lemma two_links (G : SimpleGraph V) (w : V → ℕ) (A B : Finset V)
    (N : Finset V → Finset V)
    (hn : ∀ S a, a ∈ N S ↔ a ∈ A ∧ ∃ b ∈ S, G.Adj b a)
    (close : Finset V → V → Prop)
    (hc : ∀ S z, close S z ↔ ∀ x ∈ S, x ≠ z → ∀ y ∈ B,
      ∀ a ∈ A, G.Adj x a → G.Adj y a → y ∈ S)
    (S : Finset V) (hs : S ⊆ B)
    (hmin : ∀ R : Finset V, R ⊆ B → ∑ a ∈ N R, w a < ∑ b ∈ R, w b →
      ∀ x ∈ R, close R x → S.card ≤ R.card)
    (v : V) (hv : v ∈ S) (hcl : close S v)
    (hpos : ∑ a ∈ N (S.erase v), w a < ∑ b ∈ S.erase v, w b) :
    ∃ x ∈ S, ∃ y ∈ S, v ≠ x ∧ v ≠ y ∧ x ≠ y ∧
      (∃ a ∈ A, G.Adj x a ∧ G.Adj v a) ∧
      (∃ b ∈ A, G.Adj y b ∧ G.Adj v b) := by
  obtain ⟨R,hR,hp,hinside,_⟩ := isolated_piece G w A _ N hn hpos
  have hsmall : R.card < S.card := (card_le_card hR).trans_lt (card_erase_lt_of_mem hv)
  have hRS : R ⊆ S := hR.trans (erase_subset v S)
  have hne : R.Nonempty := by
    by_contra! he
    rw [he,sum_empty] at hp
    omega
  have other (x) (hx : x ∈ R) :
      ∃ y ∈ R, y ≠ x ∧ ∃ a ∈ A, G.Adj y a ∧ G.Adj v a := by
    by_contra! h
    apply (not_le.mpr hsmall)
    refine hmin R (hRS.trans hs) hp x hx ((hc R x).mpr ?_)
    intro y hy hyx z hz a ha hya hza
    have hyv := (mem_erase.mp (hR hy)).1
    have hzS := (hc S v).mp hcl y (hRS hy) hyv z hz a ha hya hza
    by_cases he : z=v
    · subst z
      exact (h y hy hyx a ha hya hza).elim
    exact hinside y hy z (mem_erase.mpr ⟨he,hzS⟩) a ha hya hza
  obtain ⟨u,hu⟩ := hne
  obtain ⟨x,hx,_,ax⟩ := other u hu
  obtain ⟨y,hy,hyx,ay⟩ := other x hx
  exact ⟨x,hRS hx,y,hRS hy,(mem_erase.mp (hR hx)).1.symm,(mem_erase.mp (hR hy)).1.symm,
    hyx.symm,ax,ay⟩

end FairExchange

namespace FairExchange
open Finset
open scoped Classical
variable {V : Type} [DecidableEq V]

lemma force_core (G : SimpleGraph V) (w : V → ℕ) (A B : Finset V)
    (N : Finset V → Finset V)
    (hn : ∀ S a, a ∈ N S ↔ a ∈ A ∧ ∃ b ∈ S, G.Adj b a)
    (ht : ∑ a ∈ A, w a < ∑ b ∈ B, w b)
    (hd : ∀ v ∈ B, (∑ a ∈ A, w a) + w v < ∑ b ∈ B, w b)
    (hswap : ∀ S, S ⊆ B → ∀ R, R ⊆ N S →
      (∀ a ∈ R, ∀ b ∈ B, b ∉ S → ¬G.Adj b a) →
      ∑ a ∈ N S, w a < ∑ b ∈ S, w b →
      (∑ b ∈ B, w b) + (∑ a ∈ R, w a) ≤ (∑ a ∈ A, w a) + ∑ b ∈ S, w b)
    (hdeg : ∀ v ∈ B, ∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B,
      x ≠ v → y ≠ v → z ≠ v → x ≠ y → x ≠ z → y ≠ z →
      (∃ a ∈ A, G.Adj x a ∧ G.Adj v a) → (∃ a ∈ A, G.Adj y a ∧ G.Adj v a) →
      (∃ a ∈ A, G.Adj z a ∧ G.Adj v a) → False) :
    ∃ S : Finset V, S ⊆ B ∧ S.Nonempty ∧
      (∀ v ∈ S, (∑ a ∈ N S, w a) + w v < ∑ b ∈ S, w b) ∧
      (∀ U : Finset V, U ⊆ S → U.Nonempty → U ≠ S →
        ∃ x ∈ U, ∃ y ∈ S, y ∉ U ∧ ∃ a ∈ N S, G.Adj x a ∧ G.Adj y a) ∧
      ∀ v ∈ S, ∃ x ∈ S, ∃ y ∈ S, v ≠ x ∧ v ≠ y ∧ x ≠ y ∧
      (∃ a ∈ N S, G.Adj x a ∧ G.Adj v a) ∧
      (∃ b ∈ N S, G.Adj y b ∧ G.Adj v b) := by
  classical
  let closed := fun (S : Finset V) (z : V) => ∀ x ∈ S, x ≠ z → ∀ y ∈ B,
    ∀ a ∈ A, G.Adj x a → G.Adj y a → y ∈ S
  let prop := fun S => (∑ a ∈ N S, w a < ∑ b ∈ S, w b) ∧ ∃ v ∈ S, closed S v
  have hex : B.Nonempty := by
    by_contra! h
    rw [h,sum_empty] at ht
    omega
  obtain ⟨v₀,hv₀⟩ := hex
  have hsub : N B ⊆ A := fun a h => ((hn _ _).mp h).1
  have hpos := (sum_le_sum_of_subset hsub (f := w)).trans_lt ht
  have hex' : B ∈ B.powerset.filter prop := mem_filter.mpr
    ⟨mem_powerset.mpr (Subset.refl _),hpos,v₀,hv₀,fun _ _ _ _ h _ _ _ _ => h⟩
  obtain ⟨S,hS,small⟩ := exists_min_image _ Finset.card ⟨B,hex'⟩
  obtain ⟨hs,hgood,v,hv,hcl⟩ := mem_filter.mp hS
  have hsB := mem_powerset.mp hs
  have links (b : V) (hb : b ∈ S) (hc : closed S b) :
      ∃ x ∈ S, ∃ y ∈ S, b ≠ x ∧ b ≠ y ∧ x ≠ y ∧
        (∃ a ∈ A, G.Adj x a ∧ G.Adj b a) ∧ (∃ a ∈ A, G.Adj y a ∧ G.Adj b a) := by
    have he : N (S.erase b) ⊆ N S := by
      intro a ha
      obtain ⟨h,t,ht,h'⟩ := (hn _ _).mp ha
      exact (hn _ _).mpr ⟨h,t,(mem_erase.mp ht).2,h'⟩
    have hinc : ∀ a ∈ N (S.erase b), ∀ u ∈ B, u ∉ S → ¬G.Adj u a := by
      intro a ha u hu hns hu'
      obtain ⟨h,t,ht,h'⟩ := (hn _ _).mp ha
      exact hns (hc t (mem_erase.mp ht).2 (mem_erase.mp ht).1 u hu a h h' hu')
    have h := hswap S hsB _ he hinc hgood
    have hb' := hd b (hsB hb)
    have hp : ∑ a ∈ N (S.erase b), w a < ∑ x ∈ S.erase b, w x := by
      have hsum := add_sum_erase S w hb
      omega
    exact two_links G w A B N hn closed (fun _ _ => Iff.rfl) S hsB
      (fun R hr hr' x hx hxx => small R (mem_filter.mpr
        ⟨mem_powerset.mpr hr, hr',x,hx,hxx⟩)) b hb hc hp
  have entire (b : V) (hb : b ∈ S) (z) (hz : z ∈ B)
      (a) (ha : a ∈ A) (hba : G.Adj b a) (hza : G.Adj z a) : z ∈ S := by
    by_cases e : b = v
    · subst b
      by_contra hzo
      obtain ⟨x,hx,y,hy,hvx,hvy,hxy,ha',hb'⟩ := links v hv hcl
      exact hdeg v (hsB hv) x (hsB hx) y (hsB hy) z hz hvx.symm hvy.symm
        (fun h => hzo (h.symm ▸ hv)) hxy (fun h => hzo (h ▸ hx)) (fun h => hzo (h ▸ hy))
        ha' hb' ⟨a,ha,hza,hba⟩
    exact hcl b hb e z hz a ha hba hza
  have hinc : ∀ a ∈ N S, ∀ z ∈ B, z ∉ S → ¬G.Adj z a := by
    intro a ha z hz hz' hza
    obtain ⟨ha',b,hb,hba⟩ := (hn _ _).mp ha
    exact hz' (entire b hb z hz a ha' hba hza)
  have h := hswap S hsB _ (Subset.refl _) hinc hgood
  refine ⟨S,hsB,⟨v,hv⟩,?_,?_,?_⟩
  · intro b hb
    have := hd b (hsB hb)
    omega
  · obtain ⟨R,hR,hp,hr,hcut⟩ := isolated_piece G w A S N hn hgood
    have hne : R.Nonempty := by
      by_contra! he
      rw [he,sum_empty] at hp
      omega
    obtain ⟨z,hz⟩ := hne
    have hcz : closed R z := by
      intro t ht _ u hu a ha hta hua
      exact hr t ht u (entire t (hR ht) u hu a ha hta hua) a ha hta hua
    have he := eq_of_subset_of_card_le hR (small R
      (mem_filter.mpr ⟨mem_powerset.mpr (hR.trans hsB),hp,z,hz,hcz⟩))
    subst R
    intro U hu hne hU
    obtain ⟨x,hx,y,hy,hyu,a,ha,hxa,hya⟩ := hcut U hu hne hU
    exact ⟨x,hx,y,hy,hyu,a,(hn _ _).mpr ⟨ha,y,hy,hya⟩,hxa,hya⟩
  · intro b hb
    obtain ⟨x,hx,y,hy,hbx,hby,hxy,⟨u,hu,h1,h2⟩,⟨t,ht,h3,h4⟩⟩ :=
      links b hb (fun x h _ => entire x h)
    exact ⟨x,hx,y,hy,hbx,hby,hxy,⟨u,(hn _ _).mpr ⟨hu,x,hx,h1⟩,h1,h2⟩,
      ⟨t,(hn _ _).mpr ⟨ht,y,hy,h3⟩,h3,h4⟩⟩
end FairExchange

namespace FairExchange
open Finset
open scoped Classical
variable {V I : Type} [DecidableEq V] [DecidableEq I] [Fintype V] [Fintype I]

/-- The potential gives priority to the smallest bundles. Reducing two
terms below a third of the previous worst term improves it strictly. -/
lemma minimum_bins (G : SimpleGraph V) (w : V → ℕ) (hw : ∀ x, 0 < w x)
    (good : (I → Finset V) → Prop)
    (hgood : ∀ A, good A ↔ (∀ i j, i ≠ j → Disjoint (A i) (A j)) ∧
      ∀ i, ∀ u ∈ A i, ∀ v ∈ A i, ¬ G.Adj u v) :
    ∃ A, good A ∧ (∀ u, (∀ i, u ∉ A i) → ∀ i, ∃ v ∈ A i, G.Adj u v) ∧
    ∀ i j, i ≠ j → ∀ C, good C → (∀ k, k ≠ i → k ≠ j → C k = A k) →
       ∑ u ∈ A i, w u < ∑ u ∈ C i, w u → ∑ u ∈ C j, w u ≤ ∑ u ∈ A i, w u := by
  classical
  let W := ∑ v, w v
  let score := fun (A : I → Finset V) (i : I) => (3:ℕ)^(W - ∑ x ∈ A i, w x)
  have hw' (S : Finset V) : ∑ x ∈ S, w x ≤ W :=
    sum_le_sum_of_subset (subset_univ _)
  let pool := univ.filter good
  have h0 : (fun _ => ∅) ∈ pool := by
    apply mem_filter.mpr
    exact ⟨mem_univ _, (hgood _).mpr (by simp)⟩
  obtain ⟨A,hA,hm⟩ := exists_min_image pool (fun C => ∑ i, score C i) ⟨_,h0⟩
  have hvalid := (mem_filter.mp hA).2
  obtain ⟨hd,hind⟩ := (hgood _).mp hvalid
  have better (C : I → Finset V) (i j : I) (h : ∑ x ∈ A i, w x < ∑ x ∈ C j, w x) :
      3 * score C j ≤ score A i := by
    unfold score
    rw [←pow_succ']
    apply Nat.pow_le_pow_right (by decide)
    have := hw' (C j)
    omega
  refine ⟨A,hvalid,?_,?_⟩
  · intro u hu i
    by_contra! h
    let C := fun j => if j=i then insert u (A i) else A j
    have hi : C i = insert u (A i) := if_pos rfl
    have he (j) (hj : j ≠ i) : C j = A j := if_neg hj
    have hv : good C := by
      apply (hgood C).mpr
      constructor
      · intro j k hjk
        by_cases a : j=i
        · subst j
          rw [hi,he _ hjk.symm,disjoint_insert_left]
          exact ⟨hu k,hd _ _ hjk⟩
        by_cases b : k=i
        · subst k
          rw [hi,he _ a,disjoint_insert_right]
          exact ⟨hu j,hd _ _ hjk⟩
        rw [he _ a,he _ b]
        exact hd _ _ hjk
      · intro j x hx y hy
        by_cases a : j=i
        · subst j
          rw [hi,mem_insert] at hx hy
          rcases hx with rfl|hx <;> rcases hy with rfl|hy
          · exact G.loopless.irrefl _
          · exact h _ hy
          · exact fun e => h _ hx e.symm
          · exact hind i x hx y hy
        rw [he _ a] at hx hy
        exact hind j x hx y hy
    have hsum : ∑ x ∈ A i, w x < ∑ x ∈ C i, w x := by
      rw [hi,sum_insert (hu i)]
      have := hw u
      omega
    have hb := better C i i hsum
    have ht := hm C (mem_filter.mpr ⟨mem_univ C,hv⟩)
    rw [← add_sum_erase univ (score C) (mem_univ i),
        ← add_sum_erase univ (score A) (mem_univ i)] at ht
    have hh : ∑ j ∈ univ.erase i, score C j = ∑ j ∈ univ.erase i, score A j := by
      apply sum_congr rfl
      intro j hj
      unfold score
      rw [he j (mem_erase.mp hj).1]
    rw [hh] at ht
    have hpos : 0 < score C i := by unfold score;positivity
    omega
  · intro i j hij C hv he hsum
    by_contra! hbad
    have h1 := better C i i hsum
    have h2 := better C i j hbad
    have ht := hm C (mem_filter.mpr ⟨mem_univ C,hv⟩)
    have hj : j ∈ (univ : Finset I).erase i := mem_erase.mpr ⟨hij.symm,mem_univ _⟩
    rw [← add_sum_erase univ (score C) (mem_univ i),← add_sum_erase _ (score C) hj,
        ← add_sum_erase univ (score A) (mem_univ i),← add_sum_erase _ (score A) hj] at ht
    have hh : ∑ k ∈ (univ.erase i).erase j, score C k =
        ∑ k ∈ (univ.erase i).erase j, score A k := by
      apply sum_congr rfl
      intro k hk
      unfold score
      rw [he k (mem_erase.mp (mem_erase.mp hk).2).1 (mem_erase.mp hk).1]
    rw [hh] at ht
    have hpos : 0 < score A i := by unfold score;positivity
    omega

end FairExchange

namespace FairExchange
open Finset
open scoped Classical
variable {V I : Type} [DecidableEq V] [DecidableEq I]

lemma exchange_valid (G : SimpleGraph V) (A : I → Finset V)
    (hd : ∀ i j, i ≠ j → Disjoint (A i) (A j))
    (hind : ∀ i, ∀ u ∈ A i, ∀ v ∈ A i, ¬ G.Adj u v)
    (i j : I) (hij : i ≠ j)
    (S Y R : Finset V) (hs : S ⊆ A j) (hy : Y ⊆ A i) (hr : R ⊆ Y)
    (hn : ∀ u ∈ A i, ∀ v ∈ S, G.Adj u v → u ∈ Y)
    (hn' : ∀ u ∈ R, ∀ v ∈ A j, v ∉ S → ¬G.Adj v u) :
    ∃ C : I → Finset V, (∀ a b, a ≠ b → Disjoint (C a) (C b)) ∧
      (∀ a, ∀ u ∈ C a, ∀ v ∈ C a, ¬G.Adj u v) ∧
      (∀ k, k ≠ i → k ≠ j → C k = A k) ∧
      C i = A i \ Y ∪ S ∧ C j = A j \ S ∪ R := by
  classical
  let C := fun k => if k=i then A i \ Y ∪ S else if k=j then A j \ S ∪ R else A k
  have hi : C i = A i \ Y ∪ S := by simp [C]
  have hj : C j = A j \ S ∪ R := by simp [C,hij.symm]
  have he (k) (a : k ≠ i) (b : k ≠ j) : C k = A k := by simp [C,a,b]
  have sep : Disjoint (C i) (C j) := by
    rw [hi,hj,disjoint_union_left,disjoint_union_right,disjoint_union_right]
    exact ⟨⟨(hd i j hij).mono sdiff_subset sdiff_subset,
      Disjoint.mono_right hr (Disjoint.symm disjoint_sdiff)⟩,
      ⟨disjoint_sdiff,(hd j i hij.symm).mono hs (hr.trans hy)⟩⟩
  have sei (k) (a : k ≠ i) (b : k ≠ j) : Disjoint (C i) (C k) := by
    rw [hi,he k a b,disjoint_union_left]
    exact ⟨(hd i k a.symm).mono_left sdiff_subset,(hd j k b.symm).mono_left hs⟩
  have sej (k) (a : k ≠ i) (b : k ≠ j) : Disjoint (C j) (C k) := by
    rw [hj,he k a b,disjoint_union_left]
    exact ⟨(hd j k b.symm).mono_left sdiff_subset,(hd i k a.symm).mono_left (hr.trans hy)⟩
  refine ⟨C,?_,?_,he,hi,hj⟩
  · intro k l hkl
    by_cases a : k=i
    · subst k
      by_cases b : l=j
      · subst l;exact sep
      exact sei l hkl.symm b
    by_cases b : k=j
    · subst k
      by_cases c : l=i
      · subst l;exact sep.symm
      exact sej l c hkl.symm
    by_cases c : l=i
    · subst l;exact (sei k a b).symm
    by_cases d : l=j
    · subst l;exact (sej k a b).symm
    rw [he k a b,he l c d]
    exact hd _ _ hkl
  · intro k x hx y hy'
    by_cases a : k=i
    · subst k
      simp only [hi,mem_union,mem_sdiff] at hx hy'
      rcases hx with ⟨hx,hx'⟩|hx <;> rcases hy' with ⟨h,h'⟩|h
      · exact hind _ _ hx _ h
      · exact fun e => hx' (hn x hx y h e)
      · exact fun e => h' (hn y h x hx e.symm)
      · exact hind _ _ (hs hx) _ (hs h)
    by_cases b : k=j
    · subst k
      simp only [hj,mem_union,mem_sdiff] at hx hy'
      rcases hx with ⟨hx,hx'⟩|hx <;> rcases hy' with ⟨h,h'⟩|h
      · exact hind _ _ hx _ h
      · exact hn' y h x hx hx'
      · exact fun e => hn' x hx y h h' e.symm
      · exact hind _ _ (hy (hr hx)) _ (hy (hr h))
    rw [he k a b] at hx hy'
    exact hind _ _ hx _ hy'

lemma swap_bound (G : SimpleGraph V) (w : V → ℕ) (A : I → Finset V)
    (hd : ∀ i j, i ≠ j → Disjoint (A i) (A j))
    (hind : ∀ i, ∀ u ∈ A i, ∀ v ∈ A i, ¬ G.Adj u v)
    (i j : I) (hij : i ≠ j)
    (opt : ∀ C : I → Finset V, (∀ a b, a ≠ b → Disjoint (C a) (C b)) →
      (∀ a, ∀ u ∈ C a, ∀ v ∈ C a, ¬ G.Adj u v) →
      (∀ k, k ≠ i → k ≠ j → C k = A k) →
      ∑ u ∈ A i, w u < ∑ u ∈ C i, w u → ∑ u ∈ C j, w u ≤ ∑ u ∈ A i, w u)
    (S Y R : Finset V) (hs : S ⊆ A j) (hy : Y ⊆ A i) (hr : R ⊆ Y)
    (hn : ∀ u ∈ A i, ∀ v ∈ S, G.Adj u v → u ∈ Y)
    (hn' : ∀ u ∈ R, ∀ v ∈ A j, v ∉ S → ¬G.Adj v u)
    (hh : ∑ a ∈ Y, w a < ∑ b ∈ S, w b) :
    (∑ b ∈ A j, w b) + (∑ a ∈ R, w a) ≤ (∑ a ∈ A i, w a) + ∑ b ∈ S, w b := by
  obtain ⟨C,hd',hs',he,hi,hj⟩ := exchange_valid G A hd hind i j hij S Y R hs hy hr hn hn'
  have hb := sum_sdiff hy (f:=w)
  have hb' := sum_sdiff hs (f:=w)
  have h1 := opt C hd' hs' he
  rw [hi,hj,sum_union ((hd i j hij).mono sdiff_subset hs),
    sum_union ((hd j i hij.symm).mono sdiff_subset (hr.trans hy))] at h1
  omega

end FairExchange

namespace FairExchange
open Finset
open scoped Classical
variable {V : Type} [DecidableEq V]

omit [DecidableEq V] in
lemma links_of_limits (G : SimpleGraph V) (A B : Finset V)
    (hA : ∀ a ∈ A, ∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B,
      x ≠ y → x ≠ z → y ≠ z → G.Adj x a → G.Adj y a → G.Adj z a → False)
    (hB : ∀ b ∈ B, ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A,
      x ≠ y → x ≠ z → y ≠ z → G.Adj b x → G.Adj b y → G.Adj b z → False) :
    ∀ v ∈ B, ∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B,
      x ≠ v → y ≠ v → z ≠ v → x ≠ y → x ≠ z → y ≠ z →
      (∃ a ∈ A, G.Adj x a ∧ G.Adj v a) → (∃ a ∈ A, G.Adj y a ∧ G.Adj v a) →
      (∃ a ∈ A, G.Adj z a ∧ G.Adj v a) → False := by
  rintro v hv x hx y hy z hz hxv hyv hzv hxy hxz hyz
    ⟨a,ha,hxa,hva⟩ ⟨b,hb,hyb,hvb⟩ ⟨c,hc,hzc,hvc⟩
  have hab : a ≠ b := fun e => hA a ha x hx y hy v hv hxy hxv hyv hxa (e.symm ▸ hyb) hva
  have hac : a ≠ c := fun e => hA a ha x hx z hz v hv hxz hxv hzv hxa (e.symm ▸ hzc) hva
  have hbc : b ≠ c := fun e => hA b hb y hy z hz v hv hyz hyv hzv hyb (e.symm ▸ hzc) hvb
  exact hB v hv a ha b hb c hc hab hac hbc hva hvb hvc

lemma card_two (C : Finset V) (p : V → Prop) [DecidablePred p]
    (a : V) (ha : a ∈ C) (b : V) (hb : b ∈ C) (hne : a ≠ b)
    (pa : p a) (pb : p b)
    (small : ∀ z ∈ C, a ≠ z → b ≠ z → p z → False) :
    #(C.filter p) = 2 := by
  have e : C.filter p = {a,b} := by
    ext z
    simp only [mem_filter,mem_insert,mem_singleton]
    constructor
    · rintro ⟨hz,hz'⟩
      by_contra! h
      exact small z hz h.1.symm h.2.symm hz'
    · rintro (rfl|rfl)
      · exact ⟨ha,pa⟩
      exact ⟨hb,pb⟩
  rw [e]
  simp [hne]

lemma ring_of_links (G : SimpleGraph V) (S T : Finset V)
    (hA : ∀ a ∈ T, ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S,
      x ≠ y → x ≠ z → y ≠ z → G.Adj x a → G.Adj y a → G.Adj z a → False)
    (hB : ∀ b ∈ S, ∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T,
      x ≠ y → x ≠ z → y ≠ z → G.Adj b x → G.Adj b y → G.Adj b z → False)
    (hinge : ∀ a ∈ T, ∃ b ∈ S, G.Adj b a)
    (hne : S.Nonempty)
    (link : ∀ v ∈ S, ∃ x ∈ S, ∃ y ∈ S, v ≠ x ∧ v ≠ y ∧ x ≠ y ∧
      (∃ a ∈ T, G.Adj x a ∧ G.Adj v a) ∧
      (∃ b ∈ T, G.Adj y b ∧ G.Adj v b)) :
    3 ≤ S.card ∧
      (∀ v ∈ S, (T.filter (G.Adj v)).card = 2) ∧
      (∀ a ∈ T, (S.filter fun b => G.Adj b a).card = 2) ∧ S.card = T.card := by
  classical
  have hs : 3 ≤ S.card := by
    obtain ⟨b,hb⟩ := hne
    obtain ⟨u,hu,v,hv,hbu,hbv,huv,_⟩ := link b hb
    have h : ({b,u,v} : Finset V) ⊆ S := by simp [insert_subset_iff,hb,hu,hv]
    simpa [hbu,hbv,huv] using card_le_card h
  have h₁ (v) (hv : v ∈ S) : (T.filter (G.Adj v)).card = 2 := by
    obtain ⟨x,hx,y,hy,hvx,hvy,hxy,⟨a,ha,hxa,hva⟩,⟨b,hb,hyb,hvb⟩⟩ := link v hv
    have hab : a ≠ b := fun e => hA a ha v hv x hx y hy hvx hvy hxy hva hxa (e.symm ▸ hyb)
    exact card_two T _ a ha b hb hab hva hvb
      (fun z hz haz hbz => hB v hv a ha b hb z hz hab haz hbz hva hvb)
  have h₂ (a) (ha : a ∈ T) : (S.filter fun b => G.Adj b a).card = 2 := by
    obtain ⟨v,hv,hva⟩ := hinge a ha
    obtain ⟨x,hx,y,hy,hvx,hvy,hxy,⟨b,hb,hxb,hvb⟩,⟨c,hc,hyc,hvc⟩⟩ := link v hv
    have hbc : b ≠ c := fun e => hA b hb v hv x hx y hy hvx hvy hxy hvb hxb (e.symm ▸ hyc)
    have h : a=b ∨ a=c := by
      by_contra! h
      exact hB v hv a ha b hb c hc h.1 h.2 hbc hva hvb hvc
    rcases h with rfl|rfl
    · exact card_two S _ v hv x hx hvx hva hxb
        (fun z hz hvz hxz => hA a ha v hv x hx z hz hvx hvz hxz hva hxb)
    · exact card_two S _ v hv y hy hvy hva hyc
        (fun z hz hvz hyz => hA a ha v hv y hy z hz hvy hvz hyz hva hyc)
  refine ⟨hs,h₁,h₂,?_⟩
  have h : S.card * 2 = T.card * 2 := by
    calc
      _ = ∑ v ∈ S, ∑ a ∈ T, if G.Adj v a then 1 else 0 := by
        rw [← Nat.nsmul_eq_mul,← sum_const]
        apply sum_congr rfl
        intro v hv
        rw [← sum_filter,sum_const,smul_eq_mul,mul_one,h₁ v hv]
      _ = ∑ a ∈ T, ∑ v ∈ S, if G.Adj v a then 1 else 0 := sum_comm
      _ = T.card * 2 := by
        rw [← Nat.nsmul_eq_mul,← sum_const]
        apply sum_congr rfl
        intro a ha
        rw [← sum_filter,sum_const,smul_eq_mul,mul_one,h₂ a ha]
  omega
end FairExchange

namespace FairExchange
open Finset
open scoped Classical

/-- Structural certificate for identical positive additive weights, for any
finite number of agents. With no induced claw, an EF1 failure of a minimum
potential allocation produces a weight-imbalanced induced two-regular graph
on two independent sets, each of size at least three. -/
theorem weighted_obstruction {V I : Type} [Fintype V] [Fintype I] [DecidableEq V]
    [DecidableEq I] (G : SimpleGraph V) (w : V → ℕ) (hw : ∀ x, 0 < w x)
    (good : (I → Finset V) → Prop)
    (hgood : ∀ A, good A ↔ (∀ i j, i ≠ j → Disjoint (A i) (A j)) ∧
      ∀ i, ∀ u ∈ A i, ∀ v ∈ A i, ¬ G.Adj u v)
    (unfair : ∀ A, good A → (∀ u, (∀ i, u ∉ A i) → ∀ i, ∃ v ∈ A i, G.Adj u v) →
      ∃ i j, (A j).Nonempty ∧ ∀ v ∈ A j, (∑ a ∈ A i, w a) + w v < ∑ b ∈ A j, w b)
    (claw : ∀ a x y z : V, x ≠ y → x ≠ z → y ≠ z → G.Adj a x → G.Adj a y → G.Adj a z →
      ¬ G.Adj x y → ¬ G.Adj x z → ¬ G.Adj y z → False) :
    ∃ S T : Finset V, Disjoint S T ∧ 3 ≤ S.card ∧ S.card = T.card ∧
      (∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y) ∧ (∀ x ∈ T, ∀ y ∈ T, ¬ G.Adj x y) ∧
      (∀ x ∈ S, (T.filter (G.Adj x)).card = 2) ∧
      (∀ y ∈ T, (S.filter fun x => G.Adj x y).card = 2) ∧
      (∀ x ∈ S, (∑ y ∈ T, w y) + w x < ∑ y ∈ S, w y) ∧
      (∀ U : Finset V, U ⊆ S → U.Nonempty → U ≠ S →
        ∃ x ∈ U, ∃ y ∈ S, y ∉ U ∧ ∃ a ∈ T, G.Adj x a ∧ G.Adj y a) ∧
      ∀ v ∈ S, ∃ x ∈ S, ∃ y ∈ S, v ≠ x ∧ v ≠ y ∧ x ≠ y ∧
        (∃ a ∈ T, G.Adj x a ∧ G.Adj v a) ∧ (∃ b ∈ T, G.Adj y b ∧ G.Adj v b) := by
  classical
  obtain ⟨A,hA,hm,ho⟩ := minimum_bins G w hw good hgood
  obtain ⟨hd,hi⟩ := (hgood A).mp hA
  obtain ⟨i,j,hj,hgap⟩ := unfair A hA hm
  obtain ⟨b,hb⟩ := hj
  have lt : ∑ a ∈ A i, w a < ∑ x ∈ A j, w x := by have h := hgap b hb;omega
  have hij : i ≠ j := by rintro rfl;exact lt_irrefl _ lt
  let N := fun S : Finset V => (A i).filter fun a => ∃ u ∈ S, G.Adj u a
  have hn (S : Finset V) (a) : a ∈ N S ↔ a ∈ A i ∧ ∃ u ∈ S, G.Adj u a := mem_filter
  have htt (S : Finset V) : N S ⊆ A i := filter_subset _ _
  have hass (S : Finset V) (hs : S ⊆ A j) (R) (hr : R ⊆ N S)
      (hc : ∀ a ∈ R, ∀ b ∈ A j, b ∉ S → ¬G.Adj b a)
      (hp : ∑ a ∈ N S, w a < ∑ b ∈ S, w b) :
      (∑ b ∈ A j, w b) + (∑ a ∈ R, w a) ≤ (∑ a ∈ A i, w a) + ∑ b ∈ S, w b := by
    exact swap_bound G w A hd hi i j hij (fun C h₁ h₂ => ho i j hij C ((hgood _).mpr ⟨h₁,h₂⟩))
      S (N S) R hs (htt _) hr
      (fun a ha x hx h => (hn _ _).mpr ⟨ha,x,hx,h.symm⟩) hc hp
  have limit (j : I) (a : V) (x) (hx : x ∈ A j) (y) (hy : y ∈ A j) (z) (hz : z ∈ A j)
      (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (e : G.Adj a x) (f : G.Adj a y) (g : G.Adj a z) :
      False :=
    claw a x y z hxy hxz hyz e f g (hi _ _ hx _ hy) (hi _ _ hx _ hz) (hi _ _ hy _ hz)
  have h₁ (a) (_ : a ∈ A i) (x) (hx : x ∈ A j) (y) (hy : y ∈ A j) (z) (hz : z ∈ A j)
      (p : x ≠ y) (q : x ≠ z) (r : y ≠ z) (e : G.Adj x a) (f : G.Adj y a) (g : G.Adj z a) :=
    limit j a x hx y hy z hz p q r e.symm f.symm g.symm
  obtain ⟨S,hs,hne,hwS,hcut,hcS⟩ := force_core G w (A i) (A j) N hn lt hgap hass
    (links_of_limits G _ _ h₁ (fun b _ => limit i b))
  have hT := htt S
  obtain ⟨hc,hr,ht,he⟩ := ring_of_links G S (N S)
    (fun a ha x hx y hy z hz => h₁ a (hT ha) x (hs hx) y (hs hy) z (hs hz))
    (fun b _ x hx y hy z hz => limit i b x (hT hx) y (hT hy) z (hT hz))
    (fun a ha => ((hn _ _).mp ha).2) hne hcS
  exact ⟨S,N S,(hd j i hij.symm).mono hs hT,hc,he,
    fun x hx y hy => hi j x (hs hx) y (hs hy),fun x hx y hy => hi i x (hT hx) y (hT hy),
    hr,ht,hwS,hcut,hcS⟩

end FairExchange

namespace FairExchange
open Finset
open scoped Classical

/-- An order-preserving discretization with a one-sided convention for
ties. If the first set has fewer elements, a tie becomes a strict loss.
This allows zero weights without perturbing the cycle obstruction. -/
lemma round_utility {V : Type} [Fintype V] [DecidableEq V] (f : V → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∃ w : V → ℕ, (∀ x, 0 < w x) ∧
      (∀ S T : Finset V, (∑ x ∈ S, f x) < ∑ x ∈ T, f x →
        (∑ x ∈ S, w x) < ∑ x ∈ T, w x) ∧
      (∀ S T : Finset V, S.card < T.card → (∑ x ∈ S, f x) ≤ ∑ x ∈ T, f x →
        (∑ x ∈ S, w x) < ∑ x ∈ T, w x) := by
  classical
  let b : ℝ := Fintype.card V + (1:ℝ)
  have hb : 0 < b := by unfold b; positivity
  let gaps := ((univ : Finset (Finset V × Finset V)).image
    (fun p => (∑ x ∈ p.2, f x) - ∑ x ∈ p.1, f x)).filter (0 < ·)
  obtain ⟨M,hM,hl⟩ : ∃ M : ℝ, 0 < M ∧ ∀ q ∈ gaps, b*b < M*q := by
    rcases gaps.eq_empty_or_nonempty with e|h
    · exact ⟨1,zero_lt_one,by simp [e]⟩
    have hp := (mem_filter.mp (show gaps.min' h ∈ gaps from min'_mem _ _)).2
    refine ⟨(b*b+1)/gaps.min' h, by positivity, ?_⟩
    intro q hq
    have he := mul_le_mul_of_nonneg_left (min'_le gaps q hq)
      (by positivity : (0:ℝ) ≤ (b*b+1)/gaps.min' h)
    rw [div_mul_cancel₀ _ hp.ne'] at he
    linarith
  let w := fun x => ⌊M*f x⌋₊ + (Fintype.card V + 1)
  have hsum (S : Finset V) : M*(∑ x ∈ S, f x) + S.card*b - (S.card:ℝ)
      ≤ (↑(∑ x ∈ S, w x) : ℝ) ∧
      (↑(∑ x ∈ S, w x) : ℝ) ≤ M*(∑ x ∈ S, f x) + S.card*b := by
    have e : (S.card : ℝ)*b = ∑ _x ∈ S, b := by rw [sum_const,nsmul_eq_mul]
    have e' : (S.card : ℝ) = ∑ _x ∈ S, (1:ℝ) := by rw [sum_const,nsmul_eq_mul,mul_one]
    rw [mul_sum,e,←sum_add_distrib, Nat.cast_sum, show (∑ x ∈ S, (M*f x+b)) - (S.card:ℝ) =
      ∑ x ∈ S, (M*f x+b-1) by rw [sum_sub_distrib,←e']]
    constructor
    · refine sum_le_sum (fun x _ => ?_)
      simp only [w,b,Nat.cast_add,Nat.cast_one]
      linarith [Nat.lt_floor_add_one (M*f x)]
    · refine sum_le_sum (fun x _ => ?_)
      simp only [w,b,Nat.cast_add,Nat.cast_one]
      linarith [Nat.floor_le (mul_nonneg hM.le (hf x))]
  refine ⟨w, fun x => by unfold w; omega, ?_, ?_⟩
  · intro S T h
    have hg := hl ((∑ x ∈ T, f x) - ∑ x ∈ S, f x)
      (mem_filter.mpr ⟨mem_image.mpr ⟨(S,T),mem_univ _,rfl⟩, sub_pos.mpr h⟩)
    have hc : (S.card:ℝ) ≤ b := by
      unfold b
      exact (show (S.card:ℝ) ≤ Fintype.card V by exact_mod_cast card_le_univ S).trans
        (le_add_of_nonneg_right zero_le_one)
    have hb' : 1 ≤ b := by unfold b; simp
    apply (Nat.cast_lt (α:=ℝ)).mp
    linarith only [hg,(hsum S).2,(hsum T).1,mul_le_mul_of_nonneg_right hc hb.le,
      mul_le_mul_of_nonneg_left hb' (Nat.cast_nonneg (α:=ℝ) T.card)]
  · intro S T hs hv
    have hc : (S.card:ℝ)+1 ≤ T.card := by exact_mod_cast hs
    have ht : (T.card:ℝ) < b := by
      unfold b
      exact lt_of_le_of_lt (by exact_mod_cast card_le_univ T : (T.card:ℝ) ≤ Fintype.card V)
        (lt_add_one _)
    apply (Nat.cast_lt (α:=ℝ)).mp
    linarith only [(hsum S).2,(hsum T).1,mul_le_mul_of_nonneg_left hv hM.le,
      mul_le_mul_of_nonneg_right hc hb.le,ht]

end FairExchange

namespace FairExchange
open Finset
open scoped Classical

/-- For any number of agents with a common nonnegative additive utility,
a counterexample free of induced claws contains a connected alternating
cycle whose heavier shore remains heavier after any one deletion. -/
theorem cycle_obstruction {V I : Type} [Fintype V] [Fintype I] [DecidableEq V]
    [DecidableEq I] (G : SimpleGraph V) (f : V → ℝ) (hf : ∀ x, 0 ≤ f x)
    (bad : ¬∃ A : I → Finset V,
      (∀ i j, i ≠ j → Disjoint (A i) (A j)) ∧
      (∀ i, ∀ u ∈ A i, ∀ v ∈ A i, ¬ G.Adj u v) ∧
      (∀ u, (∀ i, u ∉ A i) → ∀ i, ∃ v ∈ A i, G.Adj u v) ∧
      ∀ i j, A j = ∅ ∨ ∃ g ∈ A j, ∑ h ∈ (A j).erase g, f h ≤ ∑ h ∈ A i, f h)
    (claw : ∀ a x y z : V, x ≠ y → x ≠ z → y ≠ z → G.Adj a x → G.Adj a y → G.Adj a z →
      ¬ G.Adj x y → ¬ G.Adj x z → ¬ G.Adj y z → False) :
    ∃ S T : Finset V, Disjoint S T ∧ 3 ≤ S.card ∧ S.card = T.card ∧
      (∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y) ∧ (∀ x ∈ T, ∀ y ∈ T, ¬ G.Adj x y) ∧
      (∀ x ∈ S, (T.filter (G.Adj x)).card = 2) ∧
      (∀ y ∈ T, (S.filter fun x => G.Adj x y).card = 2) ∧
      (∀ x ∈ S, (∑ y ∈ T, f y) < ∑ y ∈ S.erase x, f y) ∧
      (∀ U : Finset V, U ⊆ S → U.Nonempty → U ≠ S →
        ∃ x ∈ U, ∃ y ∈ S, y ∉ U ∧ ∃ a ∈ T, G.Adj x a ∧ G.Adj y a) ∧
      ∀ v ∈ S, ∃ x ∈ S, ∃ y ∈ S, v ≠ x ∧ v ≠ y ∧ x ≠ y ∧
        (∃ a ∈ T, G.Adj x a ∧ G.Adj v a) ∧ (∃ b ∈ T, G.Adj y b ∧ G.Adj v b) := by
  classical
  obtain ⟨w,hw,hsep,hsmall⟩ := round_utility f hf
  let good (A : I → Finset V) := (∀ i j, i ≠ j → Disjoint (A i) (A j)) ∧
      ∀ i, ∀ u ∈ A i, ∀ v ∈ A i, ¬ G.Adj u v
  have hbad (A : I → Finset V) (ha : good A)
      (hm : ∀ u, (∀ i, u ∉ A i) → ∀ i, ∃ v ∈ A i, G.Adj u v) :
      ∃ i j, (A j).Nonempty ∧ ∀ v ∈ A j, (∑ a ∈ A i, w a) + w v < ∑ b ∈ A j, w b := by
    have ev : ¬(∀ i j, A j = ∅ ∨ ∃ g ∈ A j, ∑ x ∈ (A j).erase g, f x ≤ ∑ x ∈ A i, f x) :=
      fun he => bad ⟨A,ha.1,ha.2,hm,he⟩
    push Not at ev
    obtain ⟨i,j,hne,h⟩ := ev
    refine ⟨i,j,hne,?_⟩
    intro v hv
    have ht := hsep _ _ (h v hv)
    have hu := add_sum_erase (A j) w hv
    omega
  obtain ⟨S,T,hdis,hS,he,h₁,h₂,dx,dy,heavy,conn,link⟩ :=
    weighted_obstruction G w hw good (fun _ => Iff.rfl) hbad claw
  refine ⟨S,T,hdis,hS,he,h₁,h₂,dx,dy,?_,conn,link⟩
  intro x hx
  by_contra! h
  have hsize : (S.erase x).card < T.card := (card_erase_lt_of_mem hx).trans_eq he
  have hl := hsmall _ _ hsize h
  have hsum := add_sum_erase S w hx
  have := heavy x hx
  omega

end FairExchange

namespace OMA.R_maximal_ef1_allocation_three_agents_conflict_graphs_R2_H1_R2
open OMA.S_maximal_ef1_allocation_three_agents_conflict_graphs Finset
open scoped Classical

/-- The case with an induced three-leaf star. -/
def H1 : Prop :=
  ∀ (m : ℕ), 1 ≤ m → ∀ (G : SimpleGraph (Fin m)) (w : Fin m → ℕ),
    (∀ g, 0 < w g) →
    (¬ ∃ U : Finset (Fin m), ∀ P : Fin 3 → Finset (Fin m),
      (∀ i, P i ⊆ U ∧ (P i).card ≤ 1) →
      (∀ i j, i ≠ j → Disjoint (P i) (P j)) →
      ∃ A : Fin 3 → Finset (Fin m), IsFeasible G A ∧ IsMaximal G A ∧
        ∀ i, P i ⊆ A i ∧ A i ⊆ U ∧ (A i).card ≤ 2) →
    (¬ ∃ B : Fin 3 → Fin 3 → Finset (Fin m), ∀ r : Fin 3,
      IsFeasible G (B r) ∧ IsMaximal G (B r) ∧
      (∀ j, ∃ g ∈ B j j, (B j j).erase g ⊆ B r j ∧ (j ≠ r → g ∉ B r j)) ∧
      ∀ (_i j k : Fin 3), j ≠ r →
        B r j = ∅ ∨ ∃ g ∈ B r j,
          (∑ h ∈ (B r j).erase g, (w h : ℝ)) ≤ ∑ h ∈ B r k, (w h : ℝ)) →
    (∃ a x y z, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ G.Adj a x ∧ G.Adj a y ∧ G.Adj a z ∧
      ¬ G.Adj x y ∧ ¬ G.Adj x z ∧ ¬ G.Adj y z) →
    ∃ A : Fin 3 → Finset (Fin m), IsFeasible G A ∧ IsMaximal G A ∧
      IsEF1 (fun _ g => (w g : ℝ)) A

/-- In the claw-free case only a severely unbalanced induced even cycle
of length at least six needs to be considered. Its two shores are S and T. -/
def H2 : Prop :=
  ∀ (m : ℕ), 1 ≤ m → ∀ (G : SimpleGraph (Fin m)) (w : Fin m → ℕ),
    (∀ g, 0 < w g) →
    (¬ ∃ U : Finset (Fin m), ∀ P : Fin 3 → Finset (Fin m),
      (∀ i, P i ⊆ U ∧ (P i).card ≤ 1) →
      (∀ i j, i ≠ j → Disjoint (P i) (P j)) →
      ∃ A : Fin 3 → Finset (Fin m), IsFeasible G A ∧ IsMaximal G A ∧
        ∀ i, P i ⊆ A i ∧ A i ⊆ U ∧ (A i).card ≤ 2) →
    (¬ ∃ B : Fin 3 → Fin 3 → Finset (Fin m), ∀ r : Fin 3,
      IsFeasible G (B r) ∧ IsMaximal G (B r) ∧
      (∀ j, ∃ g ∈ B j j, (B j j).erase g ⊆ B r j ∧ (j ≠ r → g ∉ B r j)) ∧
      ∀ (_i j k : Fin 3), j ≠ r →
        B r j = ∅ ∨ ∃ g ∈ B r j,
          (∑ h ∈ (B r j).erase g, (w h : ℝ)) ≤ ∑ h ∈ B r k, (w h : ℝ)) →
    (∀ a x y z, x ≠ y → x ≠ z → y ≠ z → G.Adj a x → G.Adj a y → G.Adj a z →
      ¬ G.Adj x y → ¬ G.Adj x z → ¬ G.Adj y z → False) →
    (∃ S T : Finset (Fin m), Disjoint S T ∧ 3 ≤ S.card ∧ S.card = T.card ∧
      (∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y) ∧ (∀ x ∈ T, ∀ y ∈ T, ¬ G.Adj x y) ∧
      (∀ x ∈ S, (T.filter (G.Adj x)).card = 2) ∧
      (∀ y ∈ T, (S.filter fun x => G.Adj x y).card = 2) ∧
      (∀ x ∈ S, (∑ y ∈ T, (w y : ℝ)) < ∑ y ∈ S.erase x, (w y : ℝ)) ∧
      ∀ U : Finset (Fin m), U ⊆ S → U.Nonempty → U ≠ S →
        ∃ x ∈ U, ∃ y ∈ S, y ∉ U ∧ ∃ a ∈ T, G.Adj x a ∧ G.Adj y a) →
    ∃ A : Fin 3 → Finset (Fin m), IsFeasible G A ∧ IsMaximal G A ∧
      IsEF1 (fun _ g => (w g : ℝ)) A

theorem main : H1 → H2 → OMA.R_maximal_ef1_allocation_three_agents_conflict_graphs_R2.H1 := by
  intro star_case cycle_case m hm G w hw hsub hsp
  by_contra bad
  have hc : ∀ a x y z, x ≠ y → x ≠ z → y ≠ z → G.Adj a x → G.Adj a y → G.Adj a z →
      ¬ G.Adj x y → ¬ G.Adj x z → ¬ G.Adj y z → False :=
    fun a x y z hxy hxz hyz ex ey ez nx ny nz =>
      bad (star_case m hm G w hw hsub hsp ⟨a,x,y,z,hxy,hxz,hyz,ex,ey,ez,nx,ny,nz⟩)
  have hf : ∀ x, (0:ℝ) ≤ (w x : ℝ) := fun x => by positivity
  have hf' : ¬∃ A : Fin 3 → Finset (Fin m),
      (∀ i j, i ≠ j → Disjoint (A i) (A j)) ∧
      (∀ i, ∀ u ∈ A i, ∀ v ∈ A i, ¬ G.Adj u v) ∧
      (∀ u, (∀ i, u ∉ A i) → ∀ i, ∃ v ∈ A i, G.Adj u v) ∧
      ∀ i j, A j = ∅ ∨ ∃ g ∈ A j, ∑ h ∈ (A j).erase g, (w h:ℝ) ≤ ∑ h ∈ A i, (w h:ℝ) := by
    rintro ⟨A,hdis,hind,hmax,hfair⟩
    exact bad ⟨A,⟨hdis,hind⟩,hmax,hfair⟩
  obtain ⟨S,T,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,_⟩ :=
    FairExchange.cycle_obstruction (I := Fin 3) G (fun x => (w x:ℝ)) hf hf' hc
  exact bad (cycle_case m hm G w hw hsub hsp hc ⟨S,T,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉⟩)

end OMA.R_maximal_ef1_allocation_three_agents_conflict_graphs_R2_H1_R2
