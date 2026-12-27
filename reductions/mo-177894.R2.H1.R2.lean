import OMAReductions.R_mo_177894_R2

-- Reduction mo-177894.R2.H1.R2 of step mo-177894.R2.H1
-- Credit: @czm111111
-- Source: https://mathoverflow.net/questions/177894
-- The replacement and predecessor arguments build on the mathematical
-- observations in desk notes 2968960 and 2969435 on mo-177894.R2.H1.

/-!
Remove the three vertices of a cyclic module. In the remaining tournament E
write X for the vertices that beat the module.

The two tasks below are a common predecessor estimate and an extremal
problem on the exterior alone. For the latter, a cover of X may use vertices
anywhere in E. The last condition constrains its missed vertices using
minimum dominating sets of E. We obtain it by adding just one new vertex
with an orientation determined by all the short dominating sets of E.

The arguments below do not assume a bound on the order of an extremal
tournament, or that a minimum dominating set is unique.
-/

namespace OMA.R_mo_177894_R2_H1_R2

open OMA.S_mo_177894
open OMA.R_mo_177894_R2 (smaller_tournament)
open Finset

/-- A local degree bound to be iterated inside common predecessor sets.
Positivity of b keeps the intermediate sets nonempty. -/
def H1 : Prop :=
  ∀ (n t b : ℕ) (e : Fin n → Fin n → Prop) [DecidableRel e],
    IsTournament e → 0 < t → 0 < b → ∀ X : Finset (Fin n), X.Nonempty →
    (∀ S ⊆ X, S.Nonempty → S.card ≤ t →
      b ≤ (X.filter fun z => ∀ s ∈ S, e z s).card) →
    (b + 1) * 2 ^ t ≤ X.card + 1

/-- An exterior with these cover properties should admit a tournament of
domination number at least k on at most two more vertices. Only the edges
inside E occur in the tests. The output may reorganize them completely. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ k ≥ K, ∀ (n : ℕ) (e : Fin n → Fin n → Prop), IsTournament e →
    ∀ E X : Finset (Fin n), X ⊆ E →
    (k + 1) * 2 ^ (k - 3) ≤ X.card + 1 →
    let covers := fun (D U : Finset (Fin n)) => ∀ u ∈ U, u ∈ D ∨ ∃ v ∈ D, e v u
    let inMinDom := fun v => ∃ D ⊆ E, v ∈ D ∧ D.card + 1 = k ∧ covers D E
    (∀ D ⊆ E, D.card < k → covers D E → D.card + 1 = k ∧ Disjoint D X) →
    (∀ F ⊆ E, F.card + 2 ≤ k → covers F X → F.card + 2 = k ∧ Disjoint F X) →
    (∃ F ⊆ E, F.card + 2 = k ∧ Disjoint F X ∧ covers F X ∧
      (∀ x ∈ X, ∃ p ∈ E, (∀ f ∈ F, e p f) ∧ e p x) ∧
      (∀ p ∈ E, (∀ f ∈ F, e p f) → inMinDom p)) →
    ∃ m < E.card + 3, ∃ r : Fin m → Fin m → Prop,
      IsTournament r ∧ ∀ D, Dominates r D → k ≤ D.card

variable {n k : ℕ} {e : Fin n → Fin n → Prop}

/-- Relabel an arbitrary proper set of vertices, allowing a new orientation. -/
private theorem smallOn (hm : IsMinimumOrder (n := n) k) (hk : 0 < k)
    (U : Finset (Fin n)) (hU : U.card < n)
    (r : Fin n → Fin n → Prop) (hr : IsTournament r) :
    ∃ D ⊆ U, D.card < k ∧ ∀ x ∈ U, x ∈ D ∨ ∃ v ∈ D, r v x := by
  classical
  let l : Fin U.card ≃ ↥U := (Fintype.equivFinOfCardEq (Fintype.card_coe U)).symm
  let f : Fin U.card ↪ Fin n := l.toEmbedding.trans (Function.Embedding.subtype _)
  have ht : IsTournament (fun i j => r (f i) (f j)) :=
    ⟨fun _ => hr.1 _, fun _ _ h => hr.2 _ _ (f.injective.ne h)⟩
  obtain ⟨S, hS, hs⟩ := smaller_tournament hm hk _ hU _ ht
  refine ⟨S.map f, ?_, by simpa using hS, ?_⟩
  · intro x hx
    obtain ⟨i, _, rfl⟩ := mem_map.mp hx
    exact (l i).property
  · intro x hx
    obtain ⟨i, hi⟩ := l.surjective ⟨x, hx⟩
    have hf : f i = x := congrArg Subtype.val hi
    rw [← hf]
    rcases hs i with hi' | ⟨j, hj, hji⟩
    · exact Or.inl (mem_map_of_mem f hi')
    · exact Or.inr ⟨f j, mem_map_of_mem f hj, hji⟩

/-- Forbid every old short dominator from beating a new vertex. A new
short dominator must use that vertex, so removing it gives a cover which
can miss only vertices in old short dominators. -/
private theorem apexCover (ht : IsTournament e) (hm : IsMinimumOrder (n := n) k)
    (hk : 0 < k) (E : Finset (Fin n)) (hs : E.card + 1 < n)
    (a : Fin n) (ha : a ∉ E) :
    ∃ F ⊆ E, F.card + 2 ≤ k ∧ ∀ p ∈ E, (∀ f ∈ F, e p f) →
      ∃ D ⊆ E, p ∈ D ∧ D.card < k ∧ ∀ u ∈ E, u ∈ D ∨ ∃ v ∈ D, e v u := by
  classical
  let M := fun p => ∃ D ⊆ E, p ∈ D ∧ D.card < k ∧ ∀ u ∈ E, u ∈ D ∨ ∃ v ∈ D, e v u
  let r := fun i j => if i = a then j ≠ a ∧ M j else if j = a then ¬ M i else e i j
  have hr : IsTournament r := by
    constructor
    · intro i
      by_cases h : i = a <;> simp [r, h, ht.1]
    · intro i j hij
      by_cases hi : i = a
      · subst i
        simp [r, hij.symm]
      by_cases hj : j = a
      · subst j
        simp [r, hi]
      simpa [r, hi, hj] using ht.2 i j hij
  have ne : ∀ i ∈ E, i ≠ a := by
    rintro _ h rfl
    exact ha h
  have agree : ∀ i ∈ E, ∀ j ∈ E, r i j → e i j := by
    intro i hi j hj
    simp [r, ne i hi, ne j hj]
  obtain ⟨D, hD, hd, hcov⟩ := smallOn hm hk (insert a E)
    (by rwa [card_insert_of_notMem ha]) r hr
  have had : a ∈ D := by
    by_contra h
    have sub : D ⊆ E := fun i hi => (mem_insert.mp (hD hi)).resolve_left
      (by rintro rfl; exact h hi)
    have old : ∀ u ∈ E, u ∈ D ∨ ∃ v ∈ D, e v u := by
      intro u hu
      rcases hcov u (mem_insert_of_mem hu) with hu' | ⟨v, hv, he⟩
      · exact Or.inl hu'
      · exact Or.inr ⟨v, hv, agree v (sub hv) u hu he⟩
    obtain ⟨v, hv, hva⟩ := (hcov a (mem_insert_self _ _)).resolve_left h
    have hnot : ¬ M v := by simpa [r, ne v (sub hv)] using hva
    exact hnot ⟨D, sub, hv, hd, old⟩
  refine ⟨D.erase a, ?_, ?_, ?_⟩
  · intro v hv
    exact (mem_insert.mp (hD (mem_erase.mp hv).2)).resolve_left (mem_erase.mp hv).1
  · rw [card_erase_of_mem had]
    have hpos := Finset.card_pos.mpr (show D.Nonempty from ⟨a, had⟩)
    omega
  · intro p hp hall
    rcases hcov p (mem_insert_of_mem hp) with h | ⟨v, hv, hvp⟩
    · exact (ht.1 p (hall p (mem_erase.mpr ⟨ne p hp, h⟩))).elim
    · by_cases h : v = a
      · subst v
        simpa [r, ne p hp, M] using hvp
      · have he := agree v ((mem_insert.mp (hD hv)).resolve_left h) p hp hvp
        have hpv := hall v (mem_erase.mpr ⟨h, hv⟩)
        have hne : p ≠ v := by rintro rfl; exact ht.1 _ he
        exact ((ht.2 _ _ hne).mp hpv he).elim

/-- On inserting a vertex and the module pivot into S, any missed vertex
must lie in X. When S meets X, this works for every inserted vertex, so
the common predecessors of S inside X dominate the original tournament. -/
private theorem localBound (ht : IsTournament e) (hg : HasDominationNumber e k)
    (A X : Finset (Fin n)) (a : Fin n)
    (hx : ∀ x ∈ X, ∀ y ∈ A, e x y)
    (hout : ∀ z ∉ A, z ∉ X → e a z) [DecidableRel e] :
    ∀ S ⊆ X, S.Nonempty → S.card ≤ k - 3 → 3 ≤ k →
      k ≤ (X.filter fun z => ∀ s ∈ S, e z s).card := by
  intro S hS hne hs hk
  obtain ⟨s, hs'⟩ := hne
  apply hg.2
  intro v
  let U := insert v (insert a S)
  have hu : U.card < k := by
    have h₁ := card_insert_le a S
    have h₂ := card_insert_le v (insert a S)
    dsimp [U]
    omega
  have hbad : ¬ Dominates e U := fun h => (Nat.not_le_of_lt hu) (hg.2 U h)
  unfold Dominates at hbad
  push Not at hbad
  obtain ⟨z, hz, hmiss⟩ := hbad
  have sub : S ⊆ U := fun i hi => mem_insert_of_mem (mem_insert_of_mem hi)
  have hzA : z ∉ A := fun h => hmiss s (sub hs') (hx s (hS hs') z h)
  have hzX : z ∈ X := by
    by_contra h
    exact hmiss a (mem_insert_of_mem (mem_insert_self _ _)) (hout z hzA h)
  have pred : ∀ u ∈ U, e z u := by
    intro u hu'
    exact (ht.2 z u (by rintro rfl; contradiction)).mpr (hmiss u hu')
  exact Or.inr ⟨z, mem_filter.mpr ⟨hzX, fun i hi => pred i (sub hi)⟩,
    pred v (mem_insert_self _ _)⟩

theorem main : H1 → H2 → OMA.R_mo_177894_R2.H1 := by
  classical
  rintro count ⟨K, gap⟩
  refine ⟨max K 4, 0, ?_⟩
  rintro k n hk _ e ht hg hm A _hproper hmod ⟨a, b, c, rfl, hab, hbc, hca⟩
  have hk4 : 4 ≤ k := le_trans (le_max_right _ _) hk
  have ab : a ≠ b := by rintro rfl; exact ht.1 _ hab
  have bc : b ≠ c := by rintro rfl; exact ht.1 _ hbc
  have ac : a ≠ c := by rintro rfl; exact ht.1 _ hca
  let A : Finset (Fin n) := {a, b, c}
  let E := Aᶜ
  let X := E.filter fun x => e x a
  have hA : A.card = 3 := by simp [A, ab, ac, bc]
  have hE : E.card + 3 = n := by
    have h := card_add_card_compl A
    rw [Fintype.card_fin, hA] at h
    exact (Nat.add_comm _ _).trans h
  have haA : a ∈ A := by simp [A]
  have ha : a ∉ E := fun h => mem_compl.mp h haA
  have hsub : X ⊆ E := filter_subset _ _
  have hx : ∀ x ∈ X, ∀ y ∈ A, e x y := by
    intro x hxx y hy
    obtain ⟨hxe, hxa⟩ := mem_filter.mp hxx
    exact (hmod x (mem_compl.mp hxe) a haA y hy).mp hxa
  have out : ∀ z ∉ A, z ∉ X → e a z := by
    intro z hz h
    exact (ht.2 a z (by rintro rfl; contradiction)).mpr
      (fun he => h (mem_filter.mpr ⟨mem_compl.mpr hz, he⟩))
  have hne : X.Nonempty := by
    by_contra h
    have low := hg.2 A (by
      intro v
      by_cases hv : v ∈ A
      · exact Or.inl hv
      · exact Or.inr ⟨a, haA, out v hv (fun hh => h ⟨v, hh⟩)⟩)
    omega
  have bound := count n (k - 3) k e ht (by omega) (by omega) X hne
    (fun S hS hse hc => localBound ht hg A X a hx out S hS hse hc (by omega))
  let covers := fun (D U : Finset (Fin n)) => ∀ u ∈ U, u ∈ D ∨ ∃ v ∈ D, e v u
  have full : ∀ D ⊆ E, D.card < k → covers D E →
      D.card + 1 = k ∧ Disjoint D X := by
    intro D _ hD hc
    obtain ⟨x, hxx⟩ := hne
    have hlow := hg.2 (insert x D) (by
      intro u
      by_cases hu : u ∈ A
      · exact Or.inr ⟨x, mem_insert_self _ _, hx x hxx u hu⟩
      rcases hc u (mem_compl.mpr hu) with h | ⟨v, hv, hvu⟩
      · exact Or.inl (mem_insert_of_mem h)
      · exact Or.inr ⟨v, mem_insert_of_mem hv, hvu⟩)
    refine ⟨by have := card_insert_le x D; omega, disjoint_left.mpr ?_⟩
    intro y hy hyx
    apply (Nat.not_le_of_lt hD) (hg.2 D ?_)
    intro u
    by_cases hu : u ∈ A
    · exact Or.inr ⟨y, hy, hx y hyx u hu⟩
    · exact hc u (mem_compl.mpr hu)
  have short : ∀ F ⊆ E, F.card + 2 ≤ k → covers F X →
      F.card + 2 = k ∧ Disjoint F X := by
    intro F _ hF hc
    have hext : ∀ U : Finset (Fin n), F ⊆ U → a ∈ U →
        ∀ v ∉ A, v ∈ U ∨ ∃ u ∈ U, e u v := by
      intro U hu hau v hv
      by_cases hvx : v ∈ X
      · rcases hc v hvx with h | ⟨u, h, he⟩
        · exact Or.inl (hu h)
        · exact Or.inr ⟨u, hu h, he⟩
      exact Or.inr ⟨a, hau, out v hv hvx⟩
    have hlow := hg.2 (insert a (insert b F)) (by
      intro v
      by_cases hv : v ∈ A
      · simp only [A, mem_insert, mem_singleton] at hv
        rcases hv with rfl | rfl | rfl
        · exact Or.inl (mem_insert_self _ _)
        · exact Or.inl (mem_insert_of_mem (mem_insert_self _ _))
        · exact Or.inr ⟨b, mem_insert_of_mem (mem_insert_self _ _), hbc⟩
      exact hext _ (fun _ h => mem_insert_of_mem (mem_insert_of_mem h)) (mem_insert_self _ _) v hv)
    have h₁ := card_insert_le a (insert b F)
    have h₂ := card_insert_le b F
    refine ⟨by omega, disjoint_left.mpr ?_⟩
    intro x hxf hxx
    have hbad := hg.2 (insert a F) (by
      intro u
      by_cases hu : u ∈ A
      · exact Or.inr ⟨x, mem_insert_of_mem hxf, hx x hxx u hu⟩
      · exact hext _ (fun _ h => mem_insert_of_mem h) (mem_insert_self _ _) u hu)
    have := card_insert_le a F
    omega
  obtain ⟨F, hF, hc, htest⟩ := apexCover ht hm (by omega) E (by omega) a ha
  have misses : ∀ p ∈ E, (∀ f ∈ F, e p f) → p ∉ X := by
    intro p hp hpred
    obtain ⟨D, sub, hd, hdc, hcov⟩ := htest p hp hpred
    exact disjoint_left.mp (full D sub hdc hcov).2 hd
  have hcov : covers F X := by
    intro x hxx
    by_contra! bad
    apply misses x (hsub hxx) _ hxx
    intro f hf
    exact (ht.2 _ _ (by rintro rfl; exact bad.1 hf)).mpr (bad.2 f hf)
  obtain ⟨hcard, hdis⟩ := short F hF hc hcov
  have hit : ∀ x ∈ X, ∃ p ∈ E, (∀ f ∈ F, e p f) ∧ e p x := by
    intro x hxx
    have hsmall : (insert x F).card < k := by have := card_insert_le x F; omega
    have bad : ¬ Dominates e (insert x F) :=
      fun h => (Nat.not_le_of_lt hsmall) (hg.2 _ h)
    unfold Dominates at bad
    push Not at bad
    obtain ⟨p, hp, hno⟩ := bad
    have hpE : p ∈ E := mem_compl.mpr
      (fun h => hno x (mem_insert_self _ _) (hx x hxx p h))
    have hall : ∀ f ∈ insert x F, e p f := by
      intro f hf
      exact (ht.2 p f (by rintro rfl; contradiction)).mpr (hno f hf)
    exact ⟨p, hpE, fun f hf => hall f (mem_insert_of_mem hf), hall x (mem_insert_self _ _)⟩
  obtain ⟨m, hm', r, hr, hlarge⟩ :=
    gap k (le_trans (le_max_left _ _) hk) n e ht E X hsub bound full short
      ⟨F, hF, hcard, hdis, hcov, hit, fun p hp h => by
        obtain ⟨D, sub, hd, hdc, hh⟩ := htest p hp h
        exact ⟨D, sub, hd, (full D sub hdc hh).1, hh⟩⟩
  obtain ⟨D, hd, hh⟩ := smaller_tournament hm (by omega) m (by omega) r hr
  exact (Nat.not_le_of_lt hd) (hlarge D hh)

end OMA.R_mo_177894_R2_H1_R2
